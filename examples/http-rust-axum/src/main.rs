#![forbid(unsafe_code)]

use axum::{Router, extract::Path, http::StatusCode, routing::get};
use clarity_axum_orders::{lookup_order_text, message_for_error, status_for_error};

fn app() -> Router {
    Router::new()
        .route("/health", get(health))
        .route("/orders/{id}", get(get_order))
}

async fn health() -> (StatusCode, &'static str) {
    (StatusCode::OK, "ok")
}

async fn get_order(Path(raw_id): Path<String>) -> (StatusCode, String) {
    match lookup_order_text(raw_id) {
        Ok(body) => (StatusCode::OK, body),
        Err(err) => {
            let status = StatusCode::from_u16(status_for_error(err.clone()) as u16)
                .unwrap_or(StatusCode::INTERNAL_SERVER_ERROR);
            (status, message_for_error(err))
        }
    }
}

#[tokio::main]
async fn main() {
    let listener = tokio::net::TcpListener::bind("127.0.0.1:8083")
        .await
        .expect("bind 127.0.0.1:8083");
    println!("Axum server listening on http://127.0.0.1:8083");
    axum::serve(listener, app()).await.expect("serve axum");
}

#[cfg(test)]
mod tests {
    use super::*;
    use tokio::io::{AsyncReadExt, AsyncWriteExt};
    use tokio::net::TcpStream;

    async fn http_get(addr: std::net::SocketAddr, path: &str) -> (u16, String) {
        let mut stream = TcpStream::connect(addr).await.expect("connect");
        let req = format!(
            "GET {} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n",
            path
        );
        stream.write_all(req.as_bytes()).await.expect("write");
        let mut raw = String::new();
        stream.read_to_string(&mut raw).await.expect("read");
        let (head, body) = raw.split_once("\r\n\r\n").expect("http response");
        let status: u16 = head
            .lines()
            .next()
            .expect("status line")
            .split_whitespace()
            .nth(1)
            .expect("status code")
            .parse()
            .expect("u16");
        (status, body.to_string())
    }

    #[tokio::test]
    async fn serves_clarity_order_routes() {
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0")
            .await
            .expect("bind ephemeral port");
        let addr = listener.local_addr().expect("local addr");
        tokio::spawn(async move {
            let _ = axum::serve(listener, app()).await;
        });

        assert_eq!(http_get(addr, "/health").await, (200, "ok".to_string()));
        assert_eq!(
            http_get(addr, "/orders/42").await,
            (200, "order#42: Espresso Grinder (24900 cents)".to_string())
        );
        assert_eq!(
            http_get(addr, "/orders/999").await,
            (404, "Order 999 not found".to_string())
        );
        assert_eq!(
            http_get(addr, "/orders/abc").await,
            (400, "Invalid order id: abc".to_string())
        );
    }
}
