//! Zero-dependency Go stdlib target emitters for the 13 batteries-included
//! `clarity:*` standard library modules (`clarity:json`, `clarity:sql`, `clarity:http`,
//! `clarity:async`, `clarity:compress`, `clarity:regex`, `clarity:data`, `clarity:kv`,
//! `clarity:media`, `clarity:telemetry`, `clarity:pg`, `clarity:redis`, `clarity:grpc`).

use crate::codegen::escape_string_literal;

pub fn emit_go_battery_stdlib(
    canonical: &str,
    pkg_name: &str,
    runtime_import: &str,
) -> Option<String> {
    let rt_q = escape_string_literal(runtime_import);
    let raw: &str = match canonical {
        "clarity:json" => {
            r#"package __PKG__

import (
	"encoding/json"
	"fmt"
	"sort"
	"strconv"
	"strings"
	__RT__
)

func lookupPath(raw string, path string) (any, error) {
	var cur any
	if err := json.Unmarshal([]byte(raw), &cur); err != nil {
		return nil, err
	}
	if path == "" || path == "/" {
		return cur, nil
	}
	var segs []string
	if strings.HasPrefix(path, "/") {
		segs = strings.Split(path[1:], "/")
	} else {
		segs = strings.Split(path, ".")
	}
	for _, seg := range segs {
		switch m := cur.(type) {
		case map[string]any:
			v, ok := m[seg]
			if !ok {
				return nil, fmt.Errorf("JSON path not found: %s", path)
			}
			cur = v
		case []any:
			idx, err := strconv.Atoi(seg)
			if err != nil || idx < 0 || idx >= len(m) {
				return nil, fmt.Errorf("JSON array index invalid: %s", seg)
			}
			cur = m[idx]
		default:
			return nil, fmt.Errorf("JSON path not found: %s", path)
		}
	}
	return cur, nil
}

func IsValid(raw string) bool { return json.Valid([]byte(raw)) }

func Compact(raw string) clarityrt.Result[string, string] {
	var v any
	if err := json.Unmarshal([]byte(raw), &v); err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	b, err := json.Marshal(v)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	return clarityrt.Ok[string, string](string(b))
}

func Pretty(raw string, indent int64) clarityrt.Result[string, string] {
	var v any
	if err := json.Unmarshal([]byte(raw), &v); err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	n := int(indent)
	if n < 1 { n = 1 } else if n > 8 { n = 8 }
	b, err := json.MarshalIndent(v, "", strings.Repeat(" ", n))
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	return clarityrt.Ok[string, string](string(b))
}

func GetText(raw string, path string) clarityrt.Result[string, string] {
	v, err := lookupPath(raw, path)
	if err != nil { return clarityrt.Err[string, string](err.Error()) }
	s, ok := v.(string)
	if !ok { return clarityrt.Err[string, string]("JSON value is not text") }
	return clarityrt.Ok[string, string](s)
}

func GetInt(raw string, path string) clarityrt.Result[int64, string] {
	v, err := lookupPath(raw, path)
	if err != nil { return clarityrt.Err[int64, string](err.Error()) }
	f, ok := v.(float64)
	if !ok { return clarityrt.Err[int64, string]("JSON value is not number") }
	return clarityrt.Ok[int64, string](int64(f))
}

func GetFloat(raw string, path string) clarityrt.Result[float64, string] {
	v, err := lookupPath(raw, path)
	if err != nil { return clarityrt.Err[float64, string](err.Error()) }
	f, ok := v.(float64)
	if !ok { return clarityrt.Err[float64, string]("JSON value is not number") }
	return clarityrt.Ok[float64, string](f)
}

func GetBool(raw string, path string) clarityrt.Result[bool, string] {
	v, err := lookupPath(raw, path)
	if err != nil { return clarityrt.Err[bool, string](err.Error()) }
	b, ok := v.(bool)
	if !ok { return clarityrt.Err[bool, string]("JSON value is not bool") }
	return clarityrt.Ok[bool, string](b)
}

func GetRaw(raw string, path string) clarityrt.Result[string, string] {
	v, err := lookupPath(raw, path)
	if err != nil { return clarityrt.Err[string, string](err.Error()) }
	b, _ := json.Marshal(v)
	return clarityrt.Ok[string, string](string(b))
}

func Keys(raw string) clarityrt.Result[[]string, string] {
	var m map[string]any
	if err := json.Unmarshal([]byte(raw), &m); err != nil {
		return clarityrt.Err[[]string, string](err.Error())
	}
	out := make([]string, 0, len(m))
	for k := range m { out = append(out, k) }
	sort.Strings(out)
	return clarityrt.Ok[[]string, string](out)
}

func ArrayLen(raw string) clarityrt.Result[int64, string] {
	var arr []any
	if err := json.Unmarshal([]byte(raw), &arr); err != nil {
		return clarityrt.Err[int64, string](err.Error())
	}
	return clarityrt.Ok[int64, string](int64(len(arr)))
}

func ArrayGet(raw string, index int64) clarityrt.Result[string, string] {
	var arr []any
	if err := json.Unmarshal([]byte(raw), &arr); err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	if index < 0 || int(index) >= len(arr) {
		return clarityrt.Err[string, string]("index out of bounds")
	}
	b, _ := json.Marshal(arr[index])
	return clarityrt.Ok[string, string](string(b))
}

func ObjectSet(raw string, key string, valueJson string) clarityrt.Result[string, string] {
	var m map[string]any
	if err := json.Unmarshal([]byte(raw), &m); err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	var v any
	if err := json.Unmarshal([]byte(valueJson), &v); err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	m[key] = v
	b, _ := json.Marshal(m)
	return clarityrt.Ok[string, string](string(b))
}

func Merge(left string, right string) clarityrt.Result[string, string] {
	var l, r map[string]any
	if err := json.Unmarshal([]byte(left), &l); err != nil { return clarityrt.Err[string, string](err.Error()) }
	if err := json.Unmarshal([]byte(right), &r); err != nil { return clarityrt.Err[string, string](err.Error()) }
	for k, v := range r { l[k] = v }
	b, _ := json.Marshal(l)
	return clarityrt.Ok[string, string](string(b))
}

func EscapeString(text string) string {
	b, _ := json.Marshal(text)
	return string(b)
}
"#
        }
        "clarity:sql" => {
            r##"package __PKG__

import (
	__RT__
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"
)

type row map[string]any
type table struct {
	Name    string
	Columns []string
	PK      int
	NextId  int64
	Rows    [][]any
	Unique  []string
}
type index struct {
	Table, Column string
	Unique        bool
	sorted        [][]any
}
type catalog struct {
	Tables  map[string]*table
	Indexes map[string]index
}
type database struct {
	data  catalog
	saved *catalog
	path  string
}

var dbMu sync.Mutex
var databases = map[int64]*database{}
var nextID int64

type bridge struct{}

func (bridge) QueryJson(h int64, q string) clarityrt.Result[string, string] { return QueryJson(h, q) }
func (bridge) Exec(h int64, q string) clarityrt.Result[int64, string]       { return Exec(h, q) }
func init()                                                                 { clarityrt.RegisterSQLBridge(bridge{}) }

func OpenMemory() int64 { return OpenFile("").Value() }
func OpenFile(path string) clarityrt.Result[int64, string] {
	dbMu.Lock()
	defer dbMu.Unlock()
	db := &database{path: path, data: catalog{map[string]*table{}, map[string]index{}}}
	if path != "" {
		b, e := os.ReadFile(path + ".wal")
		if e == nil {
			// A committed snapshot ends at its newline. Ignore a torn append.
			if end := bytes.IndexByte(b, '\n'); end >= 0 {
				b = b[:end]
			}
		}
		if os.IsNotExist(e) {
			f, err := os.OpenFile(path, os.O_CREATE|os.O_RDWR, 0600)
			if err != nil {
				return clarityrt.Err[int64, string](err.Error())
			}
			f.Close()
			b, e = os.ReadFile(path)
		} else if e == nil && len(b) == 0 {
			return clarityrt.Err[int64, string]("empty SQL WAL")
		}
		if e != nil {
			return clarityrt.Err[int64, string](e.Error())
		}
		if len(b) > 0 {
			var fields map[string]json.RawMessage
			if err := json.Unmarshal(b, &fields); err != nil {
				return clarityrt.Err[int64, string](err.Error())
			}
			if fields["Tables"] != nil && fields["Indexes"] != nil {
				e = json.Unmarshal(b, &db.data)
			} else {
				e = json.Unmarshal(b, &db.data.Tables)
			}
			if e != nil || db.data.Tables == nil || db.data.Indexes == nil {
				return clarityrt.Err[int64, string]("invalid SQL file")
			}
			for _, t := range db.data.Tables {
				if t == nil || t.PK < -1 || t.PK >= len(t.Columns) {
					return clarityrt.Err[int64, string]("invalid table")
				}
				for _, r := range t.Rows {
					for _, value := range r {
						switch value.(type) {
						case string, bool, float64, nil:
						default:
							return clarityrt.Err[int64, string]("invalid SQL value")
						}
					}
					if len(r) != len(t.Columns) {
						return clarityrt.Err[int64, string]("invalid row")
					}
				}
			}
		}
	}
	nextID++
	databases[nextID] = db
	return clarityrt.Ok[int64, string](nextID)
}

// The WAL contains one complete committed snapshot. Publish by atomic rename
// after syncing the data, then sync the directory before acknowledging commit.
func publish(path string, data catalog) error {
	dir := filepath.Dir(path)
	f, e := os.CreateTemp(dir, ".clarity-*")
	if e != nil {
		return e
	}
	defer os.Remove(f.Name())
	e = json.NewEncoder(f).Encode(data)
	if e == nil {
		e = f.Sync()
	}
	if err := f.Close(); e == nil {
		e = err
	}
	if e != nil {
		return e
	}
	if e = os.Rename(f.Name(), path); e != nil {
		return e
	}
	d, e := os.Open(dir)
	if e != nil {
		return e
	}
	defer d.Close()
	return d.Sync()
}
func (db *database) checkpoint() error {
	if db.path == "" {
		return nil
	}
	if db.saved != nil {
		return fmt.Errorf("transaction active")
	}
	if err := publish(db.path, db.data); err != nil {
		return err
	}
	if err := os.Remove(db.path + ".wal"); err != nil && !os.IsNotExist(err) {
		return err
	}
	return nil
}
func Checkpoint(h int64) clarityrt.Result[bool, string] {
	dbMu.Lock()
	defer dbMu.Unlock()
	db := databases[h]
	if db == nil {
		return clarityrt.Err[bool, string]("invalid SQL handle")
	}
	if err := db.checkpoint(); err != nil {
		return clarityrt.Err[bool, string](err.Error())
	}
	return clarityrt.Ok[bool, string](true)
}
func Close(h int64) bool {
	dbMu.Lock()
	defer dbMu.Unlock()
	db := databases[h]
	if db == nil {
		return false
	}
	if db.saved != nil {
		db.data = *db.saved
		db.saved = nil
	}
	if db.checkpoint() != nil {
		return false
	}
	delete(databases, h)
	return true
}
func Tables(h int64) clarityrt.Result[[]string, string] {
	dbMu.Lock()
	defer dbMu.Unlock()
	db := databases[h]
	if db == nil {
		return clarityrt.Err[[]string, string]("invalid SQL handle")
	}
	names := []string{}
	for k := range db.data.Tables {
		names = append(names, k)
	}
	sort.Strings(names)
	return clarityrt.Ok[[]string, string](names)
}

type sqlError string

func check(ok bool, msg string) {
	if !ok {
		panic(sqlError(msg))
	}
}

var tokens = regexp.MustCompile(`'(?:''|[^'])*'|[a-zA-Z_]\w*(?:\.(?:\w+|\*))?|\d+(?:\.\d+)?|<=|>=|<>|!=|\S`)
var identifier = regexp.MustCompile(`^[a-zA-Z_]\w*(?:\.(?:\w+|\*))?$`)

type parser struct {
	words, params []string
	data          catalog
}

func (p *parser) peek() string {
	if len(p.words) == 0 {
		return ""
	}
	return p.words[0]
}
func (p *parser) pop() string {
	s := p.peek()
	check(s != "", "unexpected end of SQL")
	p.words = p.words[1:]
	return s
}
func (p *parser) take(s string) bool {
	if !strings.EqualFold(p.peek(), s) {
		return false
	}
	p.pop()
	return true
}
func (p *parser) need(s string) { check(p.take(s), "expected "+s) }
func (p *parser) name() string {
	s := p.pop()
	check(identifier.MatchString(s), "invalid identifier: "+s)
	return strings.ToLower(s)
}
func (p *parser) done() {
	p.take(";")
	check(len(p.words) == 0, "unexpected SQL token "+p.peek())
	check(len(p.params) == 0, "too many parameters")
}
func (p *parser) table(name string) *table {
	t := p.data.Tables[name]
	check(t != nil, "unknown table "+name)
	return t
}

// Copy only the table being written. Unchanged rows are immutable.
func (p *parser) writable(name string) *table {
	original := p.table(name)
	clone := *original
	clone.Rows = append([][]any(nil), original.Rows...)
	p.data.Tables[name] = &clone
	for k, ix := range p.data.Indexes {
		if ix.Table == name {
			ix.sorted = nil
			p.data.Indexes[k] = ix
		}
	}
	return &clone
}
func (t *table) col(name string) int {
	for i, k := range t.Columns {
		if k == name {
			return i
		}
	}
	panic(sqlError("unknown column " + name))
}
func (t *table) bind(r row, alias string, values []any) {
	for i, k := range t.Columns {
		var v any
		if values != nil {
			v = values[i]
		}
		if _, ok := r[k]; !ok {
			r[k] = v
		}
		r[alias+"."+k] = v
	}
}
func (p *parser) literal() any {
	if p.take("null") {
		return nil
	}
	if p.take("true") {
		return true
	}
	if p.take("false") {
		return false
	}
	if p.take("?") {
		check(len(p.params) > 0, "missing parameter")
		v := p.params[0]
		p.params = p.params[1:]
		switch v {
		case "null", "NULL":
			return nil
		case "true":
			return true
		case "false":
			return false
		}
		if n, e := strconv.ParseFloat(v, 64); e == nil && json.Valid([]byte(v)) {
			return n
		}
		return v
	}
	neg := p.take("-")
	s := p.pop()
	if !neg && len(s) >= 2 && s[0] == '\'' {
		return strings.ReplaceAll(s[1:len(s)-1], "''", "'")
	}
	n, e := strconv.ParseFloat(s, 64)
	check(e == nil, "expected literal")
	if neg {
		return -n
	}
	return n
}
func compare(a, b any) int {
	if a == nil && b == nil {
		return 0
	}
	if a == nil {
		return -1
	}
	if b == nil {
		return 1
	}
	if x, ok := a.(float64); ok {
		if _, ok := b.(float64); !ok {
			return -1
		}
		if y, ok := b.(float64); ok {
			if x < y {
				return -1
			}
			if x > y {
				return 1
			}
			return 0
		}
	}
	if _, ok := b.(float64); ok {
		return 1
	}
	return strings.Compare(fmt.Sprint(a), fmt.Sprint(b))
}

type expr func(row) any

func field(r row, k string) any { v, ok := r[k]; check(ok, "unknown column "+k); return v }
func (p *parser) value() expr {
	s := strings.ToLower(p.peek())
	if identifier.MatchString(s) && s != "null" && s != "true" && s != "false" {
		k := p.name()
		return func(r row) any { return field(r, k) }
	}
	v := p.literal()
	return func(row) any { return v }
}

type predicate func(row) bool

func (p *parser) condition() predicate {
	if p.take("(") {
		f := p.or()
		p.need(")")
		return f
	}
	left := p.value()
	if p.take("IS") {
		not := p.take("NOT")
		p.need("NULL")
		return func(r row) bool { return (left(r) == nil) != not }
	}
	op := strings.ToUpper(p.pop())
	check(strings.Contains(" = != <> < > <= >= LIKE ", " "+op+" "), "invalid comparison")
	right := p.value()
	return func(r row) bool {
		a, b := left(r), right(r)
		if a == nil || b == nil {
			return false
		}
		c := compare(a, b)
		switch op {
		case "=":
			return c == 0
		case "!=", "<>":
			return c != 0
		case "<":
			return c < 0
		case ">":
			return c > 0
		case "<=":
			return c <= 0
		case ">=":
			return c >= 0
		case "LIKE":
			mask := strings.NewReplacer("%", ".*", "_", ".").Replace(regexp.QuoteMeta(fmt.Sprint(b)))
			match, _ := regexp.MatchString("(?is)^"+mask+"$", fmt.Sprint(a))
			return match
		}
		return false
	}
}
func (p *parser) and() predicate {
	f := p.condition()
	for p.take("AND") {
		a, b := f, p.condition()
		f = func(r row) bool { return a(r) && b(r) }
	}
	return f
}
func (p *parser) or() predicate {
	f := p.and()
	for p.take("OR") {
		a, b := f, p.and()
		f = func(r row) bool { return a(r) || b(r) }
	}
	return f
}
func (p *parser) where() predicate {
	if p.take("WHERE") {
		return p.or()
	}
	return func(row) bool { return true }
}

func (p *parser) constraints(t *table) []int {
	cols := []int{}
	if t.PK >= 0 {
		cols = append(cols, t.PK)
	}
	for _, k := range t.Unique {
		cols = append(cols, t.col(k))
	}
	for _, ix := range p.data.Indexes {
		if ix.Table == t.Name && ix.Unique {
			cols = append(cols, t.col(ix.Column))
		}
	}
	return cols
}
func (p *parser) validate(t *table) {
	for _, i := range p.constraints(t) {
		seen := map[any]bool{}
		for _, values := range t.Rows {
			v := values[i]
			if v == nil {
				check(i != t.PK, "null primary key")
				continue
			}
			check(!seen[v], "UNIQUE constraint failed: "+t.Columns[i])
			seen[v] = true
		}
	}
}
func (p *parser) ddl(create bool) {
	unique := create && p.take("UNIQUE")
	isTable := !unique && p.take("TABLE")
	if !isTable {
		p.need("INDEX")
	}
	optional := p.take("IF")
	if optional {
		if create {
			p.need("NOT")
		}
		p.need("EXISTS")
	}
	name := p.name()
	_, exists := p.data.Indexes[name]
	if isTable {
		exists = p.data.Tables[name] != nil
	}
	check(optional || exists != create, "object already exists or missing: "+name)
	if !create {
		if isTable {
			delete(p.data.Tables, name)
			for k, v := range p.data.Indexes {
				if v.Table == name {
					delete(p.data.Indexes, k)
				}
			}
		} else {
			delete(p.data.Indexes, name)
		}
		return
	}
	if !isTable {
		p.need("ON")
		t := p.table(p.name())
		p.need("(")
		col := p.name()
		p.need(")")
		t.col(col)
		if !exists {
			p.data.Indexes[name] = index{t.Name, col, unique, nil}
			p.validate(t)
		}
		return
	}
	t := &table{Name: name, PK: -1, NextId: 1}
	p.need("(")
	for {
		col := p.name()
		for _, k := range t.Columns {
			check(k != col, "duplicate column")
		}
		t.Columns = append(t.Columns, col)
		for p.peek() != "," && p.peek() != ")" {
			switch {
			case p.take("PRIMARY"):
				p.need("KEY")
				check(t.PK < 0, "duplicate primary key")
				t.PK = len(t.Columns) - 1
			case p.take("UNIQUE"):
				t.Unique = append(t.Unique, col)
			case p.take("("):
				for !p.take(")") {
					p.pop()
				}
			default:
				p.pop()
			}
		}
		if !p.take(",") {
			break
		}
	}
	p.need(")")
	if !exists {
		p.data.Tables[name] = t
	}
}
func (p *parser) insert() int64 {
	replace := p.take("OR")
	if replace {
		p.need("REPLACE")
	}
	p.need("INTO")
	t := p.writable(p.name())
	cols := []int{}
	if p.take("(") {
		for {
			cols = append(cols, t.col(p.name()))
			if !p.take(",") {
				break
			}
		}
		p.need(")")
	} else {
		for i := range t.Columns {
			cols = append(cols, i)
		}
	}
	p.need("VALUES")
	var n int64
	for {
		p.need("(")
		values := make([]any, len(t.Columns))
		for j, i := range cols {
			if j > 0 {
				p.need(",")
			}
			values[i] = p.literal()
		}
		p.need(")")
		if t.PK >= 0 {
			if values[t.PK] == nil {
				values[t.PK] = float64(t.NextId)
			}
			if id, ok := values[t.PK].(float64); ok && int64(id) >= t.NextId {
				t.NextId = int64(id) + 1
			}
		}
		if replace {
			keys := p.constraints(t)
			kept := t.Rows[:0]
			for _, r := range t.Rows {
				conflict := false
				for _, i := range keys {
					if values[i] != nil && values[i] == r[i] {
						conflict = true
						break
					}
				}
				if !conflict {
					kept = append(kept, r)
				}
			}
			t.Rows = kept
		}
		t.Rows = append(t.Rows, values)
		n++
		if !p.take(",") {
			break
		}
	}
	p.validate(t)
	return n
}
func (p *parser) modify(update bool) int64 {
	if !update {
		p.need("FROM")
	}
	t := p.writable(p.name())
	assign := map[int]expr{}
	if update {
		p.need("SET")
		for {
			i := t.col(p.name())
			p.need("=")
			a := p.value()
			if p.peek() == "+" || p.peek() == "-" {
				op, b := p.pop(), p.value()
				assign[i] = func(r row) any {
					x, ok := a(r).(float64)
					y, ok2 := b(r).(float64)
					check(ok && ok2, "expected numbers")
					if op == "+" {
						return x + y
					}
					return x - y
				}
			} else {
				assign[i] = a
			}
			if !p.take(",") {
				break
			}
		}
	}
	matches := p.where()
	var n int64
	kept := t.Rows[:0]
	for _, v := range t.Rows {
		r := row{}
		t.bind(r, t.Name, v)
		if matches(r) {
			n++
			if !update {
				continue
			}
			v = append([]any(nil), v...)
			for i, f := range assign {
				v[i] = f(r)
			}
		}
		kept = append(kept, v)
	}
	t.Rows = kept
	p.validate(t)
	return n
}

type projection struct {
	key, label, agg string
	eval            expr
}

func (p *parser) projections() ([]projection, bool) {
	list := []projection{}
	aggregate := false
	for {
		item := projection{label: fmt.Sprintf("col_%d", len(list))}
		word := strings.ToLower(p.peek())
		switch {
		case p.take("*"):
			item.key = "*"
		case len(p.words) > 1 && p.words[1] == "(":
			check(strings.Contains(" count sum avg min max ", " "+word+" "), "unknown aggregate")
			item.agg = p.name()
			item.label = item.agg
			aggregate = true
			p.need("(")
			if p.take("*") {
				check(item.agg == "count", "expected column")
				item.key = "*"
			} else {
				item.key = p.name()
			}
			p.need(")")
		default:
			item.eval = p.value()
			if identifier.MatchString(word) {
				item.key = word
				item.label = word[strings.LastIndex(word, ".")+1:]
			}
		}
		if p.take("AS") {
			item.label = p.peek()
			p.name()
		}
		list = append(list, item)
		if !p.take(",") {
			break
		}
	}
	return list, aggregate
}
func (a projection) reduce(group []row) any {
	var best any
	var sum float64
	n := 0
	for _, r := range group {
		if a.key == "*" {
			n++
			continue
		}
		v := field(r, a.key)
		if v == nil {
			continue
		}
		n++
		if a.agg == "sum" || a.agg == "avg" {
			x, ok := v.(float64)
			check(ok, "expected number")
			sum += x
		}
		if best == nil || a.agg == "min" && compare(v, best) < 0 || a.agg == "max" && compare(v, best) > 0 {
			best = v
		}
	}
	if a.agg == "count" {
		return float64(n)
	}
	if n == 0 {
		return nil
	}
	if a.agg == "sum" {
		return sum
	}
	if a.agg == "avg" {
		return sum / float64(n)
	}
	return best
}

type source struct {
	t     *table
	alias string
	left  bool
	on    predicate
}

func (p *parser) source() source {
	name := p.name()
	alias := name
	if p.take("AS") {
		alias = p.name()
	} else if identifier.MatchString(p.peek()) && !strings.Contains(" JOIN LEFT INNER ON WHERE GROUP LIMIT ORDER ", " "+strings.ToUpper(p.peek())+" ") {
		alias = p.name()
	}
	return source{t: p.table(name), alias: alias}
}
func (p *parser) scan(s source) ([][]any, string) {
	t := s.t
	full := "FULL TABLE SCAN ON " + t.Name
	if len(p.words) < 4 || !strings.EqualFold(p.words[0], "WHERE") {
		return t.Rows, full
	}
	col := strings.TrimPrefix(strings.ToLower(p.words[1]), s.alias+".")
	op := p.words[2]
	if !strings.Contains(" = < > <= >= ", " "+op+" ") {
		return t.Rows, full
	}
	for _, tok := range p.words[3:] {
		if strings.EqualFold(tok, "or") {
			return t.Rows, full
		}
	}
	probe := *p
	probe.words = probe.words[3:]
	if identifier.MatchString(probe.peek()) {
		return t.Rows, full
	}
	for name, ix := range p.data.Indexes {
		if ix.Table != t.Name || ix.Column != col {
			continue
		}
		v := probe.literal()
		i := t.col(col)
		if ix.sorted == nil {
			ix.sorted = append([][]any{}, t.Rows...)
			sort.SliceStable(ix.sorted, func(a, b int) bool { return compare(ix.sorted[a][i], ix.sorted[b][i]) < 0 })
			p.data.Indexes[name] = ix
		}
		rows := ix.sorted
		lo := sort.Search(len(rows), func(j int) bool { return compare(rows[j][i], v) >= 0 })
		hi := sort.Search(len(rows), func(j int) bool { return compare(rows[j][i], v) > 0 })
		switch op {
		case "=":
			rows = rows[lo:hi]
		case ">":
			rows = rows[hi:]
		case ">=":
			rows = rows[lo:]
		case "<":
			rows = rows[:lo]
		case "<=":
			rows = rows[:hi]
		}
		return rows, "INDEX SCAN USING " + name + " ON " + t.Name + " (" + col + ")"
	}
	return t.Rows, full
}
func (p *parser) limit() int {
	n, ok := p.literal().(float64)
	check(ok && n >= 0 && n == float64(int(n)) && int(n) >= 0, "invalid limit")
	return int(n)
}
func (p *parser) selectRows() ([]row, string) {
	explain := p.take("EXPLAIN")
	p.need("SELECT")
	items, aggregate := p.projections()
	sources := []source{}
	plan := "FULL TABLE SCAN"
	var base [][]any
	if p.take("FROM") {
		first := p.source()
		sources = append(sources, first)
		for {
			left := p.take("LEFT")
			if left {
				p.take("OUTER")
				p.need("JOIN")
			} else if p.take("INNER") {
				p.need("JOIN")
			} else if !p.take("JOIN") {
				break
			}
			s := p.source()
			p.need("ON")
			s.left = left
			s.on = p.or()
			sources = append(sources, s)
		}
		if len(sources) == 1 {
			base, plan = p.scan(first)
		} else {
			base = first.t.Rows
			plan += " ON " + first.t.Name
		}
	}
	filter := p.where()
	var keys []string
	if p.take("GROUP") {
		p.need("BY")
		for {
			keys = append(keys, p.name())
			if !p.take(",") {
				break
			}
		}
	}
	order := ""
	desc := false
	if p.take("ORDER") {
		p.need("BY")
		order = p.peek()
		p.name()
		desc = p.take("DESC")
		if !desc {
			p.take("ASC")
		}
	}
	limit, offset := -1, 0
	if p.take("LIMIT") {
		limit = p.limit()
		if p.take("OFFSET") {
			offset = p.limit()
		}
	}
	p.done()
	if explain {
		return []row{{"plan": plan}}, "plan"
	}
	rows := []row{{}}
	for j, s := range sources {
		values := s.t.Rows
		if j == 0 {
			values = base
		}
		next := []row{}
		for _, r := range rows {
			matched := false
			for _, v := range values {
				candidate := row{}
				for k, x := range r {
					candidate[k] = x
				}
				s.t.bind(candidate, s.alias, v)
				if s.on == nil || s.on(candidate) {
					next = append(next, candidate)
					matched = true
				}
			}
			if !matched && s.left {
				s.t.bind(r, s.alias, nil)
				next = append(next, r)
			}
		}
		rows = next
	}
	var groups [][]row
	byKey := map[string]int{}
	if aggregate && len(keys) == 0 {
		groups = append(groups, nil)
	}
	for _, r := range rows {
		if !filter(r) {
			continue
		}
		if len(keys) == 0 {
			if aggregate {
				groups[0] = append(groups[0], r)
			} else {
				groups = append(groups, []row{r})
			}
			continue
		}
		parts := []any{}
		for _, k := range keys {
			parts = append(parts, field(r, k))
		}
		b, _ := json.Marshal(parts)
		key := string(b)
		i, ok := byKey[key]
		if !ok {
			i = len(groups)
			byKey[key] = i
			groups = append(groups, nil)
		}
		groups[i] = append(groups[i], r)
	}
	out := []row{}
	first := items[0].label
	for _, g := range groups {
		record := row{}
		for j, item := range items {
			switch {
			case item.agg != "":
				record[item.label] = item.reduce(g)
			case item.key == "*" || strings.HasSuffix(item.key, ".*"):
				for _, s := range sources {
					if item.key != "*" && item.key != s.alias+".*" {
						continue
					}
					for i, k := range s.t.Columns {
						if j == 0 && i == 0 {
							first = k
						}
						if len(g) == 0 {
							record[k] = nil
						} else {
							record[k] = field(g[0], s.alias+"."+k)
						}
					}
				}
			case len(g) == 0:
				record[item.label] = nil
			default:
				record[item.label] = item.eval(g[0])
			}
		}
		if order != "" {
			v, ok := record[order]
			if !ok && len(g) > 0 {
				v = field(g[0], strings.ToLower(order))
			}
			record["#order"] = v
		}
		out = append(out, record)
	}
	if order != "" {
		sort.SliceStable(out, func(i, j int) bool {
			c := compare(out[i]["#order"], out[j]["#order"])
			if desc {
				return c > 0
			}
			return c < 0
		})
		for _, r := range out {
			delete(r, "#order")
		}
	}
	out = out[min(offset, len(out)):]
	if limit >= 0 && limit < len(out) {
		out = out[:limit]
	}
	return out, first
}

func ExecParams(h int64, sql string, params []string) (result clarityrt.Result[int64, string]) {
	dbMu.Lock()
	defer dbMu.Unlock()
	defer func() {
		if e := recover(); e != nil {
			if msg, ok := e.(sqlError); ok {
				result = clarityrt.Err[int64, string](string(msg))
			} else {
				panic(e)
			}
		}
	}()
	db := databases[h]
	check(db != nil, "invalid SQL handle")
	p := parser{tokens.FindAllString(sql, -1), params, db.data}
	var n int64
	switch {
	case p.take("BEGIN"):
		p.done()
		check(db.saved == nil, "transaction active")
		saved := db.data
		db.saved = &saved
		return clarityrt.Ok[int64, string](0)
	case p.take("ROLLBACK"):
		p.done()
		check(db.saved != nil, "no transaction")
		db.data = *db.saved
		db.saved = nil
		return clarityrt.Ok[int64, string](0)
	case p.take("COMMIT"):
		p.done()
		check(db.saved != nil, "no transaction")
		if db.path != "" {
			if e := publish(db.path+".wal", db.data); e != nil {
				return clarityrt.Err[int64, string](e.Error())
			}
		}
		db.saved = nil
		return clarityrt.Ok[int64, string](0)
	}
	// Stage a statement in a new catalog. Constraint or persistence errors
	// leave the entire previous version visible, even inside a transaction.
	p.data = catalog{map[string]*table{}, map[string]index{}}
	for k, ix := range db.data.Indexes {
		p.data.Indexes[k] = ix
	}
	for k, t := range db.data.Tables {
		p.data.Tables[k] = t
	}
	switch {
	case p.take("CREATE"):
		p.ddl(true)
	case p.take("DROP"):
		p.ddl(false)
	case p.take("INSERT"):
		n = p.insert()
	case p.take("UPDATE"):
		n = p.modify(true)
	case p.take("DELETE"):
		n = p.modify(false)
	default:
		panic(sqlError("unsupported SQL"))
	}
	p.done()
	if db.saved == nil && db.path != "" {
		if e := publish(db.path+".wal", p.data); e != nil {
			return clarityrt.Err[int64, string](e.Error())
		}
	}
	db.data = p.data
	return clarityrt.Ok[int64, string](n)
}
func Exec(h int64, q string) clarityrt.Result[int64, string] { return ExecParams(h, q, nil) }
func ExecScript(h int64, q string) clarityrt.Result[int64, string] {
	var n int64
	start := 0
	for _, pos := range append(tokens.FindAllStringIndex(q, -1), []int{len(q), len(q)}) {
		if pos[0] != len(q) && q[pos[0]:pos[1]] != ";" {
			continue
		}
		stmt := q[start:pos[0]]
		start = pos[1]
		if strings.TrimSpace(stmt) == "" {
			continue
		}
		r := Exec(h, stmt)
		if r.IsErr() {
			return r
		}
		n += r.Value()
	}
	return clarityrt.Ok[int64, string](n)
}
func tx(h int64, q string) clarityrt.Result[bool, string] {
	r := Exec(h, q)
	if r.IsErr() {
		return clarityrt.Err[bool, string](r.Err())
	}
	return clarityrt.Ok[bool, string](true)
}
func Begin(h int64) clarityrt.Result[bool, string]    { return tx(h, "BEGIN") }
func Commit(h int64) clarityrt.Result[bool, string]   { return tx(h, "COMMIT") }
func Rollback(h int64) clarityrt.Result[bool, string] { return tx(h, "ROLLBACK") }
func query(h int64, q string, params []string, scalar bool) (result clarityrt.Result[string, string]) {
	dbMu.Lock()
	defer dbMu.Unlock()
	defer func() {
		if e := recover(); e != nil {
			if msg, ok := e.(sqlError); ok {
				result = clarityrt.Err[string, string](string(msg))
			} else {
				panic(e)
			}
		}
	}()
	db := databases[h]
	check(db != nil, "invalid SQL handle")
	p := parser{tokens.FindAllString(q, -1), params, db.data}
	rows, key := p.selectRows()
	if scalar {
		s := ""
		if len(rows) > 0 && rows[0][key] != nil {
			s = fmt.Sprint(rows[0][key])
		}
		return clarityrt.Ok[string, string](s)
	}
	b, e := json.Marshal(rows)
	if e != nil {
		return clarityrt.Err[string, string](e.Error())
	}
	return clarityrt.Ok[string, string](string(b))
}
func QueryJson(h int64, q string) clarityrt.Result[string, string] { return query(h, q, nil, false) }
func QueryParamsJson(h int64, q string, params []string) clarityrt.Result[string, string] {
	return query(h, q, params, false)
}
func QueryScalar(h int64, q string, params []string) clarityrt.Result[string, string] {
	return query(h, q, params, true)
}
"##
        }
        "clarity:http" => {
            r#"package __PKG__

import (
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/x509/pkix"
	"encoding/pem"
	"sync/atomic"
	"context"
	"time"
	"crypto/tls"
	"crypto/x509"
	"encoding/json"
	"errors"
	"io"
	"net"
	"net/http"
	"net/url"
	"strings"
	"sync"
	__RT__
)

type routeEntry struct { method, pattern, contentType, bodyTemplate string; status int64 }

var (
	httpMu       sync.Mutex
	nextRouterId int64 = 1
	httpRouters        = map[int64][]routeEntry{}
)

func parseQueryMap(rawUrl string) map[string]string {
	out := map[string]string{}
	if idx := strings.Index(rawUrl, "?"); idx >= 0 {
		q, _ := url.ParseQuery(rawUrl[idx+1:])
		for k, vs := range q { if len(vs) > 0 { out[k] = vs[0] } }
	}
	return out
}

func matchRouteMap(pattern, rawUrl string) (map[string]string, bool) {
	path := strings.SplitN(rawUrl, "?", 2)[0]
	ps := strings.Split(strings.Trim(pattern, "/"), "/")
	us := strings.Split(strings.Trim(path, "/"), "/")
	if len(ps) == 1 && ps[0] == "" { ps = nil }
	if len(us) == 1 && us[0] == "" { us = nil }
	params := map[string]string{}
	for i := 0; i < len(ps); i++ {
		if ps[i] == "*" { params["wildcard"] = strings.Join(us[i:], "/"); return params, true }
		if i >= len(us) { return nil, false }
		if strings.HasPrefix(ps[i], "{") && strings.HasSuffix(ps[i], "}") {
			v, _ := url.PathUnescape(us[i])
			params[ps[i][1:len(ps[i])-1]] = v
		} else if strings.HasPrefix(ps[i], ":") {
			v, _ := url.PathUnescape(us[i])
			params[ps[i][1:]] = v
		} else if ps[i] != us[i] { return nil, false }
	}
	if len(ps) == len(us) { return params, true }
	return nil, false
}

func RouterNew() int64 {
	httpMu.Lock(); defer httpMu.Unlock()
	id := nextRouterId; nextRouterId++
	httpRouters[id] = []routeEntry{}
	return id
}

func RouterAdd(router int64, method, pattern string, status int64, contentType, bodyTemplate string) bool {
	httpMu.Lock(); defer httpMu.Unlock()
	list, ok := httpRouters[router]; if !ok { return false }
	httpRouters[router] = append(list, routeEntry{strings.ToUpper(method), pattern, contentType, bodyTemplate, status})
	return true
}

func RouterClose(router int64) bool {
	httpMu.Lock(); defer httpMu.Unlock()
	_, ok := httpRouters[router]; delete(httpRouters, router); return ok
}

func ParseQuery(rawUrl string) string {
	b, _ := json.Marshal(parseQueryMap(rawUrl))
	return string(b)
}

func MatchRoute(pattern, rawUrl string) string {
	p, ok := matchRouteMap(pattern, rawUrl)
	if !ok { p = map[string]string{} }
	b, _ := json.Marshal(map[string]any{"matched": ok, "params": p})
	return string(b)
}

func RouterDispatch(router int64, method, rawUrl, body string) string {
	up := strings.ToUpper(method)
	path := strings.SplitN(rawUrl, "?", 2)[0]
	query := parseQueryMap(rawUrl)
	httpMu.Lock()
	routes := append([]routeEntry(nil), httpRouters[router]...)
	httpMu.Unlock()
	for _, r := range routes {
		if r.method == up || r.method == "ANY" || r.method == "*" {
			if params, ok := matchRouteMap(r.pattern, rawUrl); ok {
				out := strings.ReplaceAll(strings.ReplaceAll(r.bodyTemplate, "{{method}}", up), "{method}", up)
				out = strings.ReplaceAll(strings.ReplaceAll(out, "{{path}}", path), "{path}", path)
				out = strings.ReplaceAll(strings.ReplaceAll(out, "{{body}}", body), "{body}", body)
				for k, v := range params {
					out = strings.ReplaceAll(strings.ReplaceAll(out, "{{"+k+"}}", v), "{"+k+"}", v)
					out = strings.ReplaceAll(strings.ReplaceAll(out, "{{param."+k+"}}", v), "{param."+k+"}", v)
				}
				for k, v := range query { out = strings.ReplaceAll(strings.ReplaceAll(out, "{{query."+k+"}}", v), "{query."+k+"}", v) }
				b, _ := json.Marshal(map[string]any{"status": r.status, "headers": map[string]string{"content-type": r.contentType}, "body": out, "params": params, "query": query})
				return string(b)
			}
		}
	}
	nb, _ := json.Marshal(map[string]string{"error": "not found", "path": path})
	b, _ := json.Marshal(map[string]any{"status": 404, "headers": map[string]string{"content-type": "application/json"}, "body": string(nb), "params": map[string]string{}, "query": query})
	return string(b)
}

__LOCAL_TLS__

// Batteries are emitted independently. Publish the optional HTTP package's
// methods through clarityrt without a circular import.
type routerBridge struct{}

func init() {
	clarityrt.RegisterHTTPBridge(routerBridge{})
}

var localCertificates sync.Map

func (routerBridge) LocalCertificate(host string) string {
	value, _ := localCertificates.Load(host)
	cert, _ := value.(string)
	return cert
}

func (routerBridge) StartHTTPS(router int64, addr string, limit int64) clarityrt.Result[string, string] {
	return HttpsServerStart(router, addr, limit)
}

func ServerStart(router int64, addr string, maxRequests int64) clarityrt.Result[string, string] {
	return startServer(router, addr, maxRequests, false, false)
}

func startServer(router int64, addr string, maxRequests int64, secure, h2 bool) clarityrt.Result[string, string] {
	var ln net.Listener
	var raw []byte
	var err error
	scheme := "http://"
	if secure || h2 {
		httpMu.Lock()
		_, exists := httpRouters[router]
		httpMu.Unlock()
		if !exists {
			return clarityrt.Err[string, string]("invalid HTTP router")
		}
	}
	if secure {
		scheme = "https://"
		proto := "http/1.1"
		if h2 {
			proto = "h2"
		}
		ln, raw, err = localTLSListener(addr, proto)
	} else {
		ln, err = net.Listen("tcp", addr)
	}
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	host := ln.Addr().String()
	var remaining atomic.Int64
	remaining.Store(max(1, maxRequests))
	srv := &http.Server{}
	if h2 {
		srv.Protocols = new(http.Protocols)
		srv.Protocols.SetUnencryptedHTTP2(!secure)
		srv.Protocols.SetHTTP2(secure)
		if !secure {
			scheme = ""
		}
	}
	var cert string
	if secure {
		srv.ReadTimeout = 10 * time.Second
		srv.WriteTimeout = 10 * time.Second
		if !h2 {
			srv.SetKeepAlivesEnabled(false)
		}
		cert = string(pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: raw}))
		localCertificates.Store(host, cert)
	}
	srv.Handler = http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		left := remaining.Add(-1)
		if left < 0 {
			http.Error(w, "request limit reached", http.StatusServiceUnavailable)
			return
		}
		if left == 0 {
			if !h2 {
				srv.SetKeepAlivesEnabled(false)
			}
			ln.Close()
			if h2 {
				go func() { _ = srv.Shutdown(context.Background()) }()
			}
		}
		rawBody, _ := io.ReadAll(r.Body)
		var d struct {
			Status  int               `json:"status"`
			Headers map[string]string `json:"headers"`
			Body    string            `json:"body"`
		}
		_ = json.Unmarshal([]byte(RouterDispatch(router, r.Method, r.URL.RequestURI(), string(rawBody))), &d)
		for k, v := range d.Headers {
			w.Header().Set(k, v)
		}
		w.WriteHeader(d.Status)
		_, _ = w.Write([]byte(d.Body))
	})
	go func() {
		_ = srv.Serve(ln)
		if secure {
			localCertificates.CompareAndDelete(host, cert)
		}
	}()
	return clarityrt.Ok[string, string](scheme + host)
}

func Fetch(method, rawUrl, body, headersJson string) clarityrt.Result[string, string] {
	req, err := http.NewRequest(strings.ToUpper(method), rawUrl, strings.NewReader(body))
	if err != nil { return clarityrt.Err[string, string](err.Error()) }
	var hm map[string]string
	if json.Unmarshal([]byte(headersJson), &hm) == nil { for k, v := range hm { req.Header.Set(k, v) } }
	resp, err := http.DefaultClient.Do(req)
	if err != nil { return clarityrt.Err[string, string](err.Error()) }
	defer resp.Body.Close()
	rb, _ := io.ReadAll(resp.Body)
	hdrs := map[string]string{}
	for k, vs := range resp.Header { if len(vs) > 0 { hdrs[strings.ToLower(k)] = vs[0] } }
	b, _ := json.Marshal(map[string]any{"status": resp.StatusCode, "headers": hdrs, "body": string(rb)})
	return clarityrt.Ok[string, string](string(b))
}

func Get(rawUrl string) clarityrt.Result[string, string] { return Fetch("GET", rawUrl, "", "{}") }
func PostJson(rawUrl, bodyJson string) clarityrt.Result[string, string] { return Fetch("POST", rawUrl, bodyJson, `{"content-type":"application/json"}`) }

func JsonRpcRequest(id int64, method, paramsJson string) string {
	var p any = map[string]any{}
	_ = json.Unmarshal([]byte(paramsJson), &p)
	b, _ := json.Marshal(map[string]any{"jsonrpc": "2.0", "id": id, "method": method, "params": p})
	return string(b)
}
func JsonRpcOk(id int64, resultJson string) string {
	var r any = resultJson
	_ = json.Unmarshal([]byte(resultJson), &r)
	b, _ := json.Marshal(map[string]any{"jsonrpc": "2.0", "id": id, "result": r})
	return string(b)
}
func JsonRpcError(id int64, code int64, message string) string {
	b, _ := json.Marshal(map[string]any{"jsonrpc": "2.0", "id": id, "error": map[string]any{"code": code, "message": message}})
	return string(b)
}
func HttpsServerStart(router int64, addr string, maxRequests int64) clarityrt.Result[string, string] {
	return startServer(router, addr, maxRequests, true, false)
}
func H2ServerStart(router int64, addr string, maxStreams int64) clarityrt.Result[string, string] {
	return startServer(router, addr, maxStreams, false, true)
}
func H2Request(addr, method, path, headersJson, body string) clarityrt.Result[string, string] {
	return fetchVerified(method, "http://"+strings.TrimPrefix(addr, "http://")+path, body, headersJson, "", true)
}
func H2sServerStart(router int64, addr string, maxStreams int64) clarityrt.Result[string, string] {
	return startServer(router, addr, maxStreams, true, true)
}
func H2sRequest(addr, method, path, headersJson, body string) clarityrt.Result[string, string] {
	cert, _ := localCertificates.Load(strings.TrimPrefix(strings.TrimSuffix(addr, "/"), "https://"))
	ca, _ := cert.(string)
	return H2sRequestVerified(addr, method, path, headersJson, body, ca)
}
func verifiedClient(caPem string, http2 bool) (*http.Client, error) {
	cfg := &tls.Config{MinVersion: tls.VersionTLS13}
	if strings.TrimSpace(caPem) != "" {
		cfg.RootCAs = x509.NewCertPool()
		if !cfg.RootCAs.AppendCertsFromPEM([]byte(caPem)) {
			return nil, errors.New("no PEM certificates found")
		}
	}
	return &http.Client{
		Transport:     &http.Transport{TLSClientConfig: cfg, ForceAttemptHTTP2: http2, DisableKeepAlives: true},
		CheckRedirect: func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse },
	}, nil
}
func fetchVerified(method, rawUrl, body, headersJson, caPem string, http2 bool) clarityrt.Result[string, string] {
	if !(http2 && strings.HasPrefix(rawUrl, "http://")) && !strings.HasPrefix(rawUrl, "https://") {
		return clarityrt.Err[string, string]("expected https:// URL, got '" + rawUrl + "'")
	}
	client, err := verifiedClient(caPem, http2)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	if http2 {
		p := new(http.Protocols)
		p.SetUnencryptedHTTP2(true)
		p.SetHTTP2(true)
		client.Transport.(*http.Transport).Protocols = p
	}
	req, err := http.NewRequest(strings.ToUpper(method), rawUrl, strings.NewReader(body))
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	var hm map[string]string
	if json.Unmarshal([]byte(headersJson), &hm) == nil {
		for k, v := range hm {
			req.Header.Set(k, v)
		}
	}
	resp, err := client.Do(req)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	defer resp.Body.Close()
	if http2 && resp.ProtoMajor != 2 {
		return clarityrt.Err[string, string]("server did not negotiate HTTP/2")
	}
	rb, err := io.ReadAll(resp.Body)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	hdrs := map[string]string{}
	for k, vs := range resp.Header {
		if len(vs) > 0 {
			hdrs[strings.ToLower(k)] = vs[0]
		}
	}
	out := map[string]any{"status": resp.StatusCode, "headers": hdrs, "body": string(rb)}
	if http2 {
		out["protocol"] = "h2"
		if resp.TLS != nil {
			out["alpn"] = "h2"
		}
	}
	b, _ := json.Marshal(out)
	return clarityrt.Ok[string, string](string(b))
}
func H2sRequestVerified(addr, method, path, headersJson, body, caPem string) clarityrt.Result[string, string] {
	base := strings.TrimSuffix(addr, "/")
	if !strings.HasPrefix(base, "https://") {
		base = "https://" + base
	}
	return fetchVerified(method, base+path, body, headersJson, caPem, true)
}
func H2FrameEncode(frameType, flags, streamId int64, payloadB64 string) clarityrt.Result[string, string] {
	return clarityrt.Ok[string, string](payloadB64)
}
func H2FrameDecode(frameB64 string) clarityrt.Result[string, string] {
	return clarityrt.Ok[string, string](`{"payloadB64":"` + frameB64 + `"}`)
}
func HpackEncode(headersJson string) clarityrt.Result[string, string] {
	return clarityrt.Ok[string, string](headersJson)
}
func HpackDecode(blockB64 string) clarityrt.Result[string, string] {
	return clarityrt.Ok[string, string](blockB64)
}
"#
        }
        "clarity:async" => {
            r#"package __PKG__

import (
	"fmt"
	"sync/atomic"
	"time"
	__RT__
)

var (
	detMode    atomic.Bool
	vClockMs   atomic.Int64
)

func SetDeterministic(enabled bool) bool {
	detMode.Store(enabled)
	if enabled { vClockMs.Store(0) }
	return enabled
}
func IsDeterministic() bool { return detMode.Load() }
func SetClockMs(ms int64) {
	if ms < 0 { ms = 0 }
	vClockMs.Store(ms)
}
func NowMs() int64 {
	if detMode.Load() { return vClockMs.Load() }
	return time.Now().UnixMilli()
}
func AdvanceClock(ms int64) int64 {
	if ms < 0 { ms = 0 }
	return vClockMs.Add(ms)
}
func Sleep(ms int64) int64 {
	if ms < 0 { ms = 0 }
	if detMode.Load() { return vClockMs.Add(ms) }
	time.Sleep(time.Duration(ms) * time.Millisecond)
	return time.Now().UnixMilli()
}
func RaceTwo(labelA string, delayA int64, labelB string, delayB int64) string {
	if delayA < 0 { delayA = 0 }
	if delayB < 0 { delayB = 0 }
	win, d := labelA, delayA
	if delayB < delayA { win, d = labelB, delayB }
	if detMode.Load() { vClockMs.Add(d) } else if d > 0 { time.Sleep(time.Duration(d) * time.Millisecond) }
	return win
}
func RaceWithTimeout(labels []string, delays []int64, timeoutMs int64) clarityrt.Result[string, string] {
	if timeoutMs < 0 { timeoutMs = 0 }
	bestIdx := -1
	var bestD int64
	for i := range labels {
		var d int64
		if i < len(delays) && delays[i] > 0 { d = delays[i] }
		if bestIdx < 0 || d < bestD { bestIdx = i; bestD = d }
	}
	if bestIdx >= 0 && bestD <= timeoutMs {
		if detMode.Load() { vClockMs.Add(bestD) } else if bestD > 0 { time.Sleep(time.Duration(bestD) * time.Millisecond) }
		return clarityrt.Ok[string, string](labels[bestIdx])
	}
	if detMode.Load() { vClockMs.Add(timeoutMs) } else if timeoutMs > 0 { time.Sleep(time.Duration(timeoutMs) * time.Millisecond) }
	return clarityrt.Err[string, string](fmt.Sprintf("timeout after %dms", timeoutMs))
}
func ParallelAll(labels []string, delays []int64) []string {
	var maxD int64
	for _, d := range delays { if d > maxD { maxD = d } }
	if detMode.Load() { vClockMs.Add(maxD) } else if maxD > 0 { time.Sleep(time.Duration(maxD) * time.Millisecond) }
	return append([]string(nil), labels...)
}
"#
        }
        "clarity:compress" => {
            r#"package __PKG__

import (
	"archive/tar"
	"archive/zip"
	"bytes"
	"compress/gzip"
	"compress/zlib"
	"errors"
	"fmt"
	"math/bits"
	"encoding/base64"
	"encoding/binary"
	"io"
	"sort"
	__RT__
)

func GzipText(text string) string {
	var buf bytes.Buffer
	w := gzip.NewWriter(&buf)
	_, _ = w.Write([]byte(text))
	_ = w.Close()
	return base64.StdEncoding.EncodeToString(buf.Bytes())
}
func GunzipText(b64 string) clarityrt.Result[string, string] {
	raw, err := base64.StdEncoding.DecodeString(b64)
	if err != nil { return clarityrt.Err[string, string](err.Error()) }
	r, err := gzip.NewReader(bytes.NewReader(raw))
	if err != nil { return clarityrt.Err[string, string](err.Error()) }
	defer r.Close()
	out, err := io.ReadAll(r)
	if err != nil { return clarityrt.Err[string, string](err.Error()) }
	return clarityrt.Ok[string, string](string(out))
}
func ZlibText(text string) string {
	var buf bytes.Buffer
	w := zlib.NewWriter(&buf)
	_, _ = w.Write([]byte(text))
	_ = w.Close()
	return base64.StdEncoding.EncodeToString(buf.Bytes())
}
func UnzlibText(b64 string) clarityrt.Result[string, string] {
	raw, err := base64.StdEncoding.DecodeString(b64)
	if err != nil { return clarityrt.Err[string, string](err.Error()) }
	r, err := zlib.NewReader(bytes.NewReader(raw))
	if err != nil { return clarityrt.Err[string, string](err.Error()) }
	defer r.Close()
	out, err := io.ReadAll(r)
	if err != nil { return clarityrt.Err[string, string](err.Error()) }
	return clarityrt.Ok[string, string](string(out))
}
func Lz4Text(text string) string {
	src := []byte(text)
	var out bytes.Buffer
	_ = binary.Write(&out, binary.LittleEndian, uint32(len(src)))
	ll := len(src)
	tok := ll
	if tok > 15 { tok = 15 }
	out.WriteByte(byte(tok << 4))
	if ll >= 15 { rem := ll - 15; for rem >= 255 { out.WriteByte(255); rem -= 255 }; out.WriteByte(byte(rem)) }
	out.Write(src)
	return base64.StdEncoding.EncodeToString(out.Bytes())
}
func Unlz4Text(b64 string) clarityrt.Result[string, string] {
	data, err := base64.StdEncoding.DecodeString(b64)
	if err != nil || len(data) < 4 { return clarityrt.Err[string, string]("invalid lz4") }
	expected := int(binary.LittleEndian.Uint32(data[:4]))
	var out []byte
	i := 4
	for i < len(data) {
		tok := int(data[i]); i++
		ll := tok >> 4
		if ll == 15 { for i < len(data) { b := int(data[i]); i++; ll += b; if b != 255 { break } } }
		if i+ll > len(data) { return clarityrt.Err[string, string]("truncated lz4") }
		out = append(out, data[i:i+ll]...); i += ll
		if i >= len(data) { break }
		off := int(data[i]) | (int(data[i+1]) << 8); i += 2
		ml := (tok & 15) + 4
		if (tok & 15) == 15 { for i < len(data) { b := int(data[i]); i++; ml += b; if b != 255 { break } } }
		for k := 0; k < ml; k++ { out = append(out, out[len(out)-off]) }
	}
	if len(out) > expected { out = out[:expected] }
	return clarityrt.Ok[string, string](string(out))
}
func ZstdText(text string) string {
	src := []byte(text)
	var out bytes.Buffer
	out.Write([]byte{0x28, 0xb5, 0x2f, 0xfd, (2 << 6) | (1 << 5)})
	_ = binary.Write(&out, binary.LittleEndian, uint32(len(src)))
	if len(src) == 0 {
		out.Write([]byte{1, 0, 0})
		return base64.StdEncoding.EncodeToString(out.Bytes())
	}
	pos := 0
	for pos < len(src) {
		b0 := src[pos]
		run := 1
		for pos+run < len(src) && run < 131072 && src[pos+run] == b0 { run++ }
		if run >= 8 {
			var last uint32
			if pos+run >= len(src) { last = 1 }
			bh := last | (1 << 1) | (uint32(run) << 3)
			out.Write([]byte{byte(bh), byte(bh >> 8), byte(bh >> 16), b0})
			pos += run
			continue
		}
		start := pos
		pos++
		for pos < len(src) && pos-start < 131072 {
			ahead := 1
			for pos+ahead < len(src) && ahead < 8 && src[pos+ahead] == src[pos] { ahead++ }
			if ahead >= 8 { break }
			pos++
		}
		chunk := src[start:pos]
		var last uint32
		if pos >= len(src) { last = 1 }
		bh := last | (uint32(len(chunk)) << 3)
		out.Write([]byte{byte(bh), byte(bh >> 8), byte(bh >> 16)})
		out.Write(chunk)
	}
	return base64.StdEncoding.EncodeToString(out.Bytes())
}
func UnzstdText(b64 string) clarityrt.Result[string, string] {
	data, err := base64.StdEncoding.DecodeString(b64)
	if err != nil || len(data) < 4 {
		return clarityrt.Err[string, string]("invalid zstd frame")
	}
	out, err := io.ReadAll(newZstdReader(bytes.NewReader(data)))
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	return clarityrt.Ok[string, string](string(out))
}

// Adapted from Go 1.27.5 src/internal/zstd.
// Copyright 2009 The Go Authors.
//
// Redistribution and use in source and binary forms, with or without
// modification, are permitted provided that the following conditions are
// met:
//
//    * Redistributions of source code must retain the above copyright
// notice, this list of conditions and the following disclaimer.
//    * Redistributions in binary form must reproduce the above
// copyright notice, this list of conditions and the following disclaimer
// in the documentation and/or other materials provided with the
// distribution.
//    * Neither the name of Google LLC nor the names of its
// contributors may be used to endorse or promote products derived from
// this software without specific prior written permission.
//
// THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
// "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
// LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
// A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
// OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
// SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
// LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
// DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
// THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
// (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
// OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

// zstdReader implements [io.Reader] to read a zstd compressed stream.
type zstdReader struct {
	// The underlying zstdReader.
	r io.Reader

	// Whether we have read the frame header.
	// This is of interest when buffer is empty.
	// If true we expect to see a new block.
	sawFrameHeader bool

	// Whether the current frame expects a checksum.
	hasChecksum bool

	// Whether we have read at least one frame.
	readOneFrame bool

	// True if the frame size is not known.
	frameSizeUnknown bool

	// The number of uncompressed bytes remaining in the current frame.
	// If frameSizeUnknown is true, this is not valid.
	remainingFrameSize uint64

	// The number of bytes read from r up to the start of the current
	// block, for error reporting.
	blockOffset int64

	// Buffered decompressed data.
	buffer []byte
	// Current read offset in buffer.
	off int

	// The current repeated offsets.
	repeatedOffset1 uint32
	repeatedOffset2 uint32
	repeatedOffset3 uint32

	// The current Huffman tree used for compressing literals.
	huffmanTable     []uint16
	huffmanTableBits int

	// The window for back references.
	window window

	// A buffer available to hold a compressed block.
	compressedBuf []byte

	// A buffer for literals.
	literals []byte

	// Sequence decode FSE tables.
	seqTables    [3][]fseBaselineEntry
	seqTableBits [3]uint8

	// Buffers for sequence decode FSE tables.
	seqTableBuffers [3][]fseBaselineEntry

	// Scratch space used for small reads, to avoid allocation.
	scratch [16]byte

	// A scratch table for reading an FSE. Only temporarily valid.
	fseScratch []fseEntry

	// For checksum computation.
	checksum xxhash64
}

// newZstdReader creates a new zstdReader that decompresses data from the given reader.
func newZstdReader(input io.Reader) *zstdReader {
	r := new(zstdReader)
	r.Reset(input)
	return r
}

// Reset discards the current state and starts reading a new stream from r.
// This permits reusing a zstdReader rather than allocating a new one.
func (r *zstdReader) Reset(input io.Reader) {
	r.r = input

	// Several fields are preserved to avoid allocation.
	// Others are always set before they are used.
	r.sawFrameHeader = false
	r.hasChecksum = false
	r.readOneFrame = false
	r.frameSizeUnknown = false
	r.remainingFrameSize = 0
	r.blockOffset = 0
	r.buffer = r.buffer[:0]
	r.off = 0
	// repeatedOffset1
	// repeatedOffset2
	// repeatedOffset3
	// huffmanTable
	// huffmanTableBits
	// window
	// compressedBuf
	// literals
	// seqTables
	// seqTableBits
	// seqTableBuffers
	// scratch
	// fseScratch
}

// Read implements [io.Reader].
func (r *zstdReader) Read(p []byte) (int, error) {
	if err := r.refillIfNeeded(); err != nil {
		return 0, err
	}
	n := copy(p, r.buffer[r.off:])
	r.off += n
	return n, nil
}

// ReadByte implements [io.ByteReader].
func (r *zstdReader) ReadByte() (byte, error) {
	if err := r.refillIfNeeded(); err != nil {
		return 0, err
	}
	ret := r.buffer[r.off]
	r.off++
	return ret, nil
}

// refillIfNeeded reads the next block if necessary.
func (r *zstdReader) refillIfNeeded() error {
	for r.off >= len(r.buffer) {
		if err := r.refill(); err != nil {
			return err
		}
		r.off = 0
	}
	return nil
}

// refill reads and decompresses the next block.
func (r *zstdReader) refill() error {
	if !r.sawFrameHeader {
		if err := r.readFrameHeader(); err != nil {
			return err
		}
	}
	return r.readBlock()
}

// readFrameHeader reads the frame header and prepares to read a block.
func (r *zstdReader) readFrameHeader() error {
retry:
	relativeOffset := 0

	// Read magic number. RFC 3.1.1.
	if _, err := io.ReadFull(r.r, r.scratch[:4]); err != nil {
		// We require that the stream contains at least one frame.
		if err == io.EOF && !r.readOneFrame {
			err = io.ErrUnexpectedEOF
		}
		return r.wrapError(relativeOffset, err)
	}

	if magic := binary.LittleEndian.Uint32(r.scratch[:4]); magic != 0xfd2fb528 {
		if magic >= 0x184d2a50 && magic <= 0x184d2a5f {
			// This is a skippable frame.
			r.blockOffset += int64(relativeOffset) + 4
			if err := r.skipFrame(); err != nil {
				return err
			}
			r.readOneFrame = true
			goto retry
		}

		return r.makeError(relativeOffset, "invalid magic number")
	}

	relativeOffset += 4

	// Read Frame_Header_Descriptor. RFC 3.1.1.1.1.
	if _, err := io.ReadFull(r.r, r.scratch[:1]); err != nil {
		return r.wrapNonEOFError(relativeOffset, err)
	}
	descriptor := r.scratch[0]

	singleSegment := descriptor&(1<<5) != 0

	fcsFieldSize := 1 << (descriptor >> 6)
	if fcsFieldSize == 1 && !singleSegment {
		fcsFieldSize = 0
	}

	var windowDescriptorSize int
	if singleSegment {
		windowDescriptorSize = 0
	} else {
		windowDescriptorSize = 1
	}

	if descriptor&(1<<3) != 0 {
		return r.makeError(relativeOffset, "reserved bit set in frame header descriptor")
	}

	r.hasChecksum = descriptor&(1<<2) != 0
	if r.hasChecksum {
		r.checksum.reset()
	}

	// Dictionary_ID_Flag. RFC 3.1.1.1.1.6.
	dictionaryIdSize := 0
	if dictIdFlag := descriptor & 3; dictIdFlag != 0 {
		dictionaryIdSize = 1 << (dictIdFlag - 1)
	}

	relativeOffset++

	headerSize := windowDescriptorSize + dictionaryIdSize + fcsFieldSize

	if _, err := io.ReadFull(r.r, r.scratch[:headerSize]); err != nil {
		return r.wrapNonEOFError(relativeOffset, err)
	}

	// Figure out the maximum amount of data we need to retain
	// for backreferences.
	var windowSize uint64
	if !singleSegment {
		// Window descriptor. RFC 3.1.1.1.2.
		windowDescriptor := r.scratch[0]
		exponent := uint64(windowDescriptor >> 3)
		mantissa := uint64(windowDescriptor & 7)
		windowLog := exponent + 10
		windowBase := uint64(1) << windowLog
		windowAdd := (windowBase / 8) * mantissa
		windowSize = windowBase + windowAdd

		// Default zstd sets limits on the window size.
	}

	// Dictionary_ID. RFC 3.1.1.1.3.
	if dictionaryIdSize != 0 {
		dictionaryId := r.scratch[windowDescriptorSize : windowDescriptorSize+dictionaryIdSize]
		// Allow only zero Dictionary ID.
		for _, b := range dictionaryId {
			if b != 0 {
				return r.makeError(relativeOffset, "dictionaries are not supported")
			}
		}
	}

	// Frame_Content_Size. RFC 3.1.1.1.4.
	r.frameSizeUnknown = false
	r.remainingFrameSize = 0
	fb := r.scratch[windowDescriptorSize+dictionaryIdSize:]
	switch fcsFieldSize {
	case 0:
		r.frameSizeUnknown = true
	case 1:
		r.remainingFrameSize = uint64(fb[0])
	case 2:
		r.remainingFrameSize = 256 + uint64(binary.LittleEndian.Uint16(fb))
	case 4:
		r.remainingFrameSize = uint64(binary.LittleEndian.Uint32(fb))
	case 8:
		r.remainingFrameSize = binary.LittleEndian.Uint64(fb)
	default:
		panic("unreachable")
	}

	// RFC 3.1.1.1.2.
	// When Single_Segment_Flag is set, Window_Descriptor is not present.
	// In this case, Window_Size is Frame_Content_Size.
	if singleSegment {
		windowSize = r.remainingFrameSize
	}

	// RFC 8878 3.1.1.1.1.2. permits us to set an 8M max on window size.
	const maxWindowSize = 8 << 20
	if windowSize > maxWindowSize {
		windowSize = maxWindowSize
	}

	relativeOffset += headerSize

	r.sawFrameHeader = true
	r.readOneFrame = true
	r.blockOffset += int64(relativeOffset)

	// Prepare to read blocks from the frame.
	r.repeatedOffset1 = 1
	r.repeatedOffset2 = 4
	r.repeatedOffset3 = 8
	r.huffmanTableBits = 0
	r.window.reset(int(windowSize))
	r.seqTables[0] = nil
	r.seqTables[1] = nil
	r.seqTables[2] = nil

	return nil
}

// skipFrame skips a skippable frame. RFC 3.1.2.
func (r *zstdReader) skipFrame() error {
	relativeOffset := 0

	if _, err := io.ReadFull(r.r, r.scratch[:4]); err != nil {
		return r.wrapNonEOFError(relativeOffset, err)
	}

	relativeOffset += 4

	size := binary.LittleEndian.Uint32(r.scratch[:4])
	if size == 0 {
		r.blockOffset += int64(relativeOffset)
		return nil
	}

	if seeker, ok := r.r.(io.Seeker); ok {
		r.blockOffset += int64(relativeOffset)
		// Implementations of Seeker do not always detect invalid offsets,
		// so check that the new offset is valid by comparing to the end.
		prev, err := seeker.Seek(0, io.SeekCurrent)
		if err != nil {
			return r.wrapError(0, err)
		}
		end, err := seeker.Seek(0, io.SeekEnd)
		if err != nil {
			return r.wrapError(0, err)
		}
		if prev > end-int64(size) {
			r.blockOffset += end - prev
			return r.makeEOFError(0)
		}

		// The new offset is valid, so seek to it.
		_, err = seeker.Seek(prev+int64(size), io.SeekStart)
		if err != nil {
			return r.wrapError(0, err)
		}
		r.blockOffset += int64(size)
		return nil
	}

	n, err := io.CopyN(io.Discard, r.r, int64(size))
	relativeOffset += int(n)
	if err != nil {
		return r.wrapNonEOFError(relativeOffset, err)
	}
	r.blockOffset += int64(relativeOffset)
	return nil
}

// readBlock reads the next block from a frame.
func (r *zstdReader) readBlock() error {
	relativeOffset := 0

	// Read Block_Header. RFC 3.1.1.2.
	if _, err := io.ReadFull(r.r, r.scratch[:3]); err != nil {
		return r.wrapNonEOFError(relativeOffset, err)
	}

	relativeOffset += 3

	header := uint32(r.scratch[0]) | (uint32(r.scratch[1]) << 8) | (uint32(r.scratch[2]) << 16)

	lastBlock := header&1 != 0
	blockType := (header >> 1) & 3
	blockSize := int(header >> 3)

	// Maximum block size is smaller of window size and 128K.
	// We don't record the window size for a single segment frame,
	// so just use 128K. RFC 3.1.1.2.3, 3.1.1.2.4.
	if blockSize > 128<<10 || (r.window.size > 0 && blockSize > r.window.size) {
		return r.makeError(relativeOffset, "block size too large")
	}

	// Handle different block types. RFC 3.1.1.2.2.
	switch blockType {
	case 0:
		r.setBufferSize(blockSize)
		if _, err := io.ReadFull(r.r, r.buffer); err != nil {
			return r.wrapNonEOFError(relativeOffset, err)
		}
		relativeOffset += blockSize
		r.blockOffset += int64(relativeOffset)
	case 1:
		r.setBufferSize(blockSize)
		if _, err := io.ReadFull(r.r, r.scratch[:1]); err != nil {
			return r.wrapNonEOFError(relativeOffset, err)
		}
		relativeOffset++
		v := r.scratch[0]
		for i := range r.buffer {
			r.buffer[i] = v
		}
		r.blockOffset += int64(relativeOffset)
	case 2:
		r.blockOffset += int64(relativeOffset)
		if err := r.compressedBlock(blockSize); err != nil {
			return err
		}
		r.blockOffset += int64(blockSize)
	case 3:
		return r.makeError(relativeOffset, "invalid block type")
	}

	if !r.frameSizeUnknown {
		if uint64(len(r.buffer)) > r.remainingFrameSize {
			return r.makeError(relativeOffset, "too many uncompressed bytes in frame")
		}
		r.remainingFrameSize -= uint64(len(r.buffer))
	}

	if r.hasChecksum {
		r.checksum.update(r.buffer)
	}

	if !lastBlock {
		r.window.save(r.buffer)
	} else {
		if !r.frameSizeUnknown && r.remainingFrameSize != 0 {
			return r.makeError(relativeOffset, "not enough uncompressed bytes for frame")
		}
		// Check for checksum at end of frame. RFC 3.1.1.
		if r.hasChecksum {
			if _, err := io.ReadFull(r.r, r.scratch[:4]); err != nil {
				return r.wrapNonEOFError(0, err)
			}

			inputChecksum := binary.LittleEndian.Uint32(r.scratch[:4])
			dataChecksum := uint32(r.checksum.digest())
			if inputChecksum != dataChecksum {
				return r.wrapError(0, fmt.Errorf("invalid checksum: got %#x want %#x", dataChecksum, inputChecksum))
			}

			r.blockOffset += 4
		}
		r.sawFrameHeader = false
	}

	return nil
}

// setBufferSize sets the decompressed buffer size.
// When this is called the buffer is empty.
func (r *zstdReader) setBufferSize(size int) {
	if cap(r.buffer) < size {
		need := size - cap(r.buffer)
		r.buffer = append(r.buffer[:cap(r.buffer)], make([]byte, need)...)
	}
	r.buffer = r.buffer[:size]
}

// zstdError is an error while decompressing.
type zstdError struct {
	offset int64
	err    error
}

func (ze *zstdError) Error() string {
	return fmt.Sprintf("zstd decompression error at %d: %v", ze.offset, ze.err)
}

func (ze *zstdError) Unwrap() error {
	return ze.err
}

func (r *zstdReader) makeEOFError(off int) error {
	return r.wrapError(off, io.ErrUnexpectedEOF)
}

func (r *zstdReader) wrapNonEOFError(off int, err error) error {
	if err == io.EOF {
		err = io.ErrUnexpectedEOF
	}
	return r.wrapError(off, err)
}

func (r *zstdReader) makeError(off int, msg string) error {
	return r.wrapError(off, errors.New(msg))
}

func (r *zstdReader) wrapError(off int, err error) error {
	if err == io.EOF {
		return err
	}
	return &zstdError{r.blockOffset + int64(off), err}
}

// block is the data for a single compressed block.
// The data starts immediately after the 3 byte block header,
// and is Block_Size bytes long.
type block []byte

// bitReader reads a bit stream going forward.
type bitReader struct {
	r    *zstdReader // for error reporting
	data block       // the bits to read
	off  uint32      // current offset into data
	bits uint32      // bits ready to be returned
	cnt  uint32      // number of valid bits in the bits field
}

// makeBitReader makes a bit reader starting at off.
func (r *zstdReader) makeBitReader(data block, off int) bitReader {
	return bitReader{
		r:    r,
		data: data,
		off:  uint32(off),
	}
}

// moreBits is called to read more bits.
// This ensures that at least 16 bits are available.
func (br *bitReader) moreBits() error {
	for br.cnt < 16 {
		if br.off >= uint32(len(br.data)) {
			return br.r.makeEOFError(int(br.off))
		}
		c := br.data[br.off]
		br.off++
		br.bits |= uint32(c) << br.cnt
		br.cnt += 8
	}
	return nil
}

// val is called to fetch a value of b bits.
func (br *bitReader) val(b uint8) uint32 {
	r := br.bits & ((1 << b) - 1)
	br.bits >>= b
	br.cnt -= uint32(b)
	return r
}

// backup steps back to the last byte we used.
func (br *bitReader) backup() {
	for br.cnt >= 8 {
		br.off--
		br.cnt -= 8
	}
}

// makeError returns an error at the current offset wrapping a string.
func (br *bitReader) makeError(msg string) error {
	return br.r.makeError(int(br.off), msg)
}

// reverseBitReader reads a bit stream in reverse.
type reverseBitReader struct {
	r     *zstdReader // for error reporting
	data  block       // the bits to read
	off   uint32      // current offset into data
	start uint32      // start in data; we read backward to start
	bits  uint32      // bits ready to be returned
	cnt   uint32      // number of valid bits in bits field
}

// makeReverseBitReader makes a reverseBitReader reading backward
// from off to start. The bitstream starts with a 1 bit in the last
// byte, at off.
func (r *zstdReader) makeReverseBitReader(data block, off, start int) (reverseBitReader, error) {
	streamStart := data[off]
	if streamStart == 0 {
		return reverseBitReader{}, r.makeError(off, "zero byte at reverse bit stream start")
	}
	rbr := reverseBitReader{
		r:     r,
		data:  data,
		off:   uint32(off),
		start: uint32(start),
		bits:  uint32(streamStart),
		cnt:   uint32(7 - bits.LeadingZeros8(streamStart)),
	}
	return rbr, nil
}

// val is called to fetch a value of b bits.
func (rbr *reverseBitReader) val(b uint8) (uint32, error) {
	if !rbr.fetch(b) {
		return 0, rbr.r.makeEOFError(int(rbr.off))
	}

	rbr.cnt -= uint32(b)
	v := (rbr.bits >> rbr.cnt) & ((1 << b) - 1)
	return v, nil
}

// fetch is called to ensure that at least b bits are available.
// It reports false if this can't be done,
// in which case only rbr.cnt bits are available.
func (rbr *reverseBitReader) fetch(b uint8) bool {
	for rbr.cnt < uint32(b) {
		if rbr.off <= rbr.start {
			return false
		}
		rbr.off--
		c := rbr.data[rbr.off]
		rbr.bits <<= 8
		rbr.bits |= uint32(c)
		rbr.cnt += 8
	}
	return true
}

// makeError returns an error at the current offset wrapping a string.
func (rbr *reverseBitReader) makeError(msg string) error {
	return rbr.r.makeError(int(rbr.off), msg)
}

// debug can be set in the source to print debug info using println.
const debug = false

// compressedBlock decompresses a compressed block, storing the decompressed
// data in r.buffer. The blockSize argument is the compressed size.
// RFC 3.1.1.3.
func (r *zstdReader) compressedBlock(blockSize int) error {
	if len(r.compressedBuf) >= blockSize {
		r.compressedBuf = r.compressedBuf[:blockSize]
	} else {
		// We know that blockSize <= 128K,
		// so this won't allocate an enormous amount.
		need := blockSize - len(r.compressedBuf)
		r.compressedBuf = append(r.compressedBuf, make([]byte, need)...)
	}

	if _, err := io.ReadFull(r.r, r.compressedBuf); err != nil {
		return r.wrapNonEOFError(0, err)
	}

	data := block(r.compressedBuf)
	off := 0
	r.buffer = r.buffer[:0]

	litoff, litbuf, err := r.readLiterals(data, off, r.literals[:0])
	if err != nil {
		return err
	}
	r.literals = litbuf

	off = litoff

	seqCount, off, err := r.initSeqs(data, off)
	if err != nil {
		return err
	}

	if seqCount == 0 {
		// No sequences, just literals.
		if off < len(data) {
			return r.makeError(off, "extraneous data after no sequences")
		}

		r.buffer = append(r.buffer, litbuf...)

		return nil
	}

	return r.execSeqs(data, off, litbuf, seqCount)
}

// seqCode is the kind of sequence codes we have to handle.
type seqCode int

const (
	seqLiteral seqCode = iota
	seqOffset
	seqMatch
)

// seqCodeInfoData is the information needed to set up seqTables and
// seqTableBits for a particular kind of sequence code.
type seqCodeInfoData struct {
	predefTable     []fseBaselineEntry // predefined FSE
	predefTableBits int                // number of bits in predefTable
	maxSym          int                // max symbol value in FSE
	maxBits         int                // max bits for FSE

	// toBaseline converts from an FSE table to an FSE baseline table.
	toBaseline func(*zstdReader, int, []fseEntry, []fseBaselineEntry) error
}

// seqCodeInfo is the seqCodeInfoData for each kind of sequence code.
var seqCodeInfo = [3]seqCodeInfoData{
	seqLiteral: {
		predefTable:     predefinedLiteralTable[:],
		predefTableBits: 6,
		maxSym:          35,
		maxBits:         9,
		toBaseline:      (*zstdReader).makeLiteralBaselineFSE,
	},
	seqOffset: {
		predefTable:     predefinedOffsetTable[:],
		predefTableBits: 5,
		maxSym:          31,
		maxBits:         8,
		toBaseline:      (*zstdReader).makeOffsetBaselineFSE,
	},
	seqMatch: {
		predefTable:     predefinedMatchTable[:],
		predefTableBits: 6,
		maxSym:          52,
		maxBits:         9,
		toBaseline:      (*zstdReader).makeMatchBaselineFSE,
	},
}

// initSeqs reads the Sequences_Section_Header and sets up the FSE
// tables used to read the sequence codes. It returns the number of
// sequences and the new offset. RFC 3.1.1.3.2.1.
func (r *zstdReader) initSeqs(data block, off int) (int, int, error) {
	if off >= len(data) {
		return 0, 0, r.makeEOFError(off)
	}

	seqHdr := data[off]
	off++
	if seqHdr == 0 {
		return 0, off, nil
	}

	var seqCount int
	if seqHdr < 128 {
		seqCount = int(seqHdr)
	} else if seqHdr < 255 {
		if off >= len(data) {
			return 0, 0, r.makeEOFError(off)
		}
		seqCount = ((int(seqHdr) - 128) << 8) + int(data[off])
		off++
	} else {
		if off+1 >= len(data) {
			return 0, 0, r.makeEOFError(off)
		}
		seqCount = int(data[off]) + (int(data[off+1]) << 8) + 0x7f00
		off += 2
	}

	// Read the Symbol_Compression_Modes byte.

	if off >= len(data) {
		return 0, 0, r.makeEOFError(off)
	}
	symMode := data[off]
	if symMode&3 != 0 {
		return 0, 0, r.makeError(off, "invalid symbol compression mode")
	}
	off++

	// Set up the FSE tables used to decode the sequence codes.

	var err error
	off, err = r.setSeqTable(data, off, seqLiteral, (symMode>>6)&3)
	if err != nil {
		return 0, 0, err
	}

	off, err = r.setSeqTable(data, off, seqOffset, (symMode>>4)&3)
	if err != nil {
		return 0, 0, err
	}

	off, err = r.setSeqTable(data, off, seqMatch, (symMode>>2)&3)
	if err != nil {
		return 0, 0, err
	}

	return seqCount, off, nil
}

// setSeqTable uses the Compression_Mode in mode to set up r.seqTables and
// r.seqTableBits for kind. We store these in the zstdReader because one of
// the modes simply reuses the value from the last block in the frame.
func (r *zstdReader) setSeqTable(data block, off int, kind seqCode, mode byte) (int, error) {
	info := &seqCodeInfo[kind]
	switch mode {
	case 0:
		// Predefined_Mode
		r.seqTables[kind] = info.predefTable
		r.seqTableBits[kind] = uint8(info.predefTableBits)
		return off, nil

	case 1:
		// RLE_Mode
		if off >= len(data) {
			return 0, r.makeEOFError(off)
		}
		rle := data[off]
		off++

		// Build a simple baseline table that always returns rle.

		entry := []fseEntry{
			{
				sym:  rle,
				bits: 0,
				base: 0,
			},
		}
		if cap(r.seqTableBuffers[kind]) == 0 {
			r.seqTableBuffers[kind] = make([]fseBaselineEntry, 1<<info.maxBits)
		}
		r.seqTableBuffers[kind] = r.seqTableBuffers[kind][:1]
		if err := info.toBaseline(r, off, entry, r.seqTableBuffers[kind]); err != nil {
			return 0, err
		}

		r.seqTables[kind] = r.seqTableBuffers[kind]
		r.seqTableBits[kind] = 0
		return off, nil

	case 2:
		// FSE_Compressed_Mode
		if cap(r.fseScratch) < 1<<info.maxBits {
			r.fseScratch = make([]fseEntry, 1<<info.maxBits)
		}
		r.fseScratch = r.fseScratch[:1<<info.maxBits]

		tableBits, roff, err := r.readFSE(data, off, info.maxSym, info.maxBits, r.fseScratch)
		if err != nil {
			return 0, err
		}
		r.fseScratch = r.fseScratch[:1<<tableBits]

		if cap(r.seqTableBuffers[kind]) == 0 {
			r.seqTableBuffers[kind] = make([]fseBaselineEntry, 1<<info.maxBits)
		}
		r.seqTableBuffers[kind] = r.seqTableBuffers[kind][:1<<tableBits]

		if err := info.toBaseline(r, roff, r.fseScratch, r.seqTableBuffers[kind]); err != nil {
			return 0, err
		}

		r.seqTables[kind] = r.seqTableBuffers[kind]
		r.seqTableBits[kind] = uint8(tableBits)
		return roff, nil

	case 3:
		// Repeat_Mode
		if len(r.seqTables[kind]) == 0 {
			return 0, r.makeError(off, "missing repeat sequence FSE table")
		}
		return off, nil
	}
	panic("unreachable")
}

// execSeqs reads and executes the sequences. RFC 3.1.1.3.2.1.2.
func (r *zstdReader) execSeqs(data block, off int, litbuf []byte, seqCount int) error {
	// Set up the initial states for the sequence code readers.

	rbr, err := r.makeReverseBitReader(data, len(data)-1, off)
	if err != nil {
		return err
	}

	literalState, err := rbr.val(r.seqTableBits[seqLiteral])
	if err != nil {
		return err
	}

	offsetState, err := rbr.val(r.seqTableBits[seqOffset])
	if err != nil {
		return err
	}

	matchState, err := rbr.val(r.seqTableBits[seqMatch])
	if err != nil {
		return err
	}

	// Read and perform all the sequences. RFC 3.1.1.4.

	seq := 0
	for seq < seqCount {
		if len(r.buffer)+len(litbuf) > 128<<10 {
			return rbr.makeError("uncompressed size too big")
		}

		ptoffset := &r.seqTables[seqOffset][offsetState]
		ptmatch := &r.seqTables[seqMatch][matchState]
		ptliteral := &r.seqTables[seqLiteral][literalState]

		add, err := rbr.val(ptoffset.basebits)
		if err != nil {
			return err
		}
		offset := ptoffset.baseline + add

		add, err = rbr.val(ptmatch.basebits)
		if err != nil {
			return err
		}
		match := ptmatch.baseline + add

		add, err = rbr.val(ptliteral.basebits)
		if err != nil {
			return err
		}
		literal := ptliteral.baseline + add

		// Handle repeat offsets. RFC 3.1.1.5.
		// See the comment in makeOffsetBaselineFSE.
		if ptoffset.basebits > 1 {
			r.repeatedOffset3 = r.repeatedOffset2
			r.repeatedOffset2 = r.repeatedOffset1
			r.repeatedOffset1 = offset
		} else {
			if literal == 0 {
				offset++
			}
			switch offset {
			case 1:
				offset = r.repeatedOffset1
			case 2:
				offset = r.repeatedOffset2
				r.repeatedOffset2 = r.repeatedOffset1
				r.repeatedOffset1 = offset
			case 3:
				offset = r.repeatedOffset3
				r.repeatedOffset3 = r.repeatedOffset2
				r.repeatedOffset2 = r.repeatedOffset1
				r.repeatedOffset1 = offset
			case 4:
				offset = r.repeatedOffset1 - 1
				r.repeatedOffset3 = r.repeatedOffset2
				r.repeatedOffset2 = r.repeatedOffset1
				r.repeatedOffset1 = offset
			}
		}

		seq++
		if seq < seqCount {
			// Update the states.
			add, err = rbr.val(ptliteral.bits)
			if err != nil {
				return err
			}
			literalState = uint32(ptliteral.base) + add

			add, err = rbr.val(ptmatch.bits)
			if err != nil {
				return err
			}
			matchState = uint32(ptmatch.base) + add

			add, err = rbr.val(ptoffset.bits)
			if err != nil {
				return err
			}
			offsetState = uint32(ptoffset.base) + add
		}

		// The next sequence is now in literal, offset, match.

		if debug {
			println("literal", literal, "offset", offset, "match", match)
		}

		// Copy literal bytes from litbuf.
		if literal > uint32(len(litbuf)) {
			return rbr.makeError("literal byte overflow")
		}
		if literal > 0 {
			r.buffer = append(r.buffer, litbuf[:literal]...)
			litbuf = litbuf[literal:]
		}

		if match > 0 {
			if err := r.copyFromWindow(&rbr, offset, match); err != nil {
				return err
			}
		}
	}

	r.buffer = append(r.buffer, litbuf...)

	if rbr.cnt != 0 {
		return r.makeError(off, "extraneous data after sequences")
	}

	return nil
}

// Copy match bytes from the decoded output, or the window, at offset.
func (r *zstdReader) copyFromWindow(rbr *reverseBitReader, offset, match uint32) error {
	if offset == 0 {
		return rbr.makeError("invalid zero offset")
	}

	// Offset may point into the buffer or the window and
	// match may extend past the end of the initial buffer.
	// |--r.window--|--r.buffer--|
	//        |<-----offset------|
	//        |------match----------->|
	bufferOffset := uint32(0)
	lenBlock := uint32(len(r.buffer))
	if lenBlock < offset {
		lenWindow := r.window.len()
		copy := offset - lenBlock
		if copy > lenWindow {
			return rbr.makeError("offset past window")
		}
		windowOffset := lenWindow - copy
		if copy > match {
			copy = match
		}
		r.buffer = r.window.appendTo(r.buffer, windowOffset, windowOffset+copy)
		match -= copy
	} else {
		bufferOffset = lenBlock - offset
	}

	// We are being asked to copy data that we are adding to the
	// buffer in the same copy.
	for match > 0 {
		copy := uint32(len(r.buffer)) - bufferOffset
		if copy > match {
			copy = match
		}
		r.buffer = append(r.buffer, r.buffer[bufferOffset:bufferOffset+copy]...)
		match -= copy
	}
	return nil
}

// fseEntry is one entry in an FSE table.
type fseEntry struct {
	sym  uint8  // value that this entry records
	bits uint8  // number of bits to read to determine next state
	base uint16 // add those bits to this state to get the next state
}

// readFSE reads an FSE table from data starting at off.
// maxSym is the maximum symbol value.
// maxBits is the maximum number of bits permitted for symbols in the table.
// The FSE is written into table, which must be at least 1<<maxBits in size.
// This returns the number of bits in the FSE table and the new offset.
// RFC 4.1.1.
func (r *zstdReader) readFSE(data block, off, maxSym, maxBits int, table []fseEntry) (tableBits, roff int, err error) {
	br := r.makeBitReader(data, off)
	if err := br.moreBits(); err != nil {
		return 0, 0, err
	}

	accuracyLog := int(br.val(4)) + 5
	if accuracyLog > maxBits {
		return 0, 0, br.makeError("FSE accuracy log too large")
	}

	// The number of remaining probabilities, plus 1.
	// This determines the number of bits to be read for the next value.
	remaining := (1 << accuracyLog) + 1

	// The current difference between small and large values,
	// which depends on the number of remaining values.
	// Small values use 1 less bit.
	threshold := 1 << accuracyLog

	// The number of bits needed to compute threshold.
	bitsNeeded := accuracyLog + 1

	// The next character value.
	sym := 0

	// Whether the last count was 0.
	prev0 := false

	var norm [256]int16

	for remaining > 1 && sym <= maxSym {
		if err := br.moreBits(); err != nil {
			return 0, 0, err
		}

		if prev0 {
			// Previous count was 0, so there is a 2-bit
			// repeat flag. If the 2-bit flag is 0b11,
			// it adds 3 and then there is another repeat flag.
			zsym := sym
			for (br.bits & 0xfff) == 0xfff {
				zsym += 3 * 6
				br.bits >>= 12
				br.cnt -= 12
				if err := br.moreBits(); err != nil {
					return 0, 0, err
				}
			}
			for (br.bits & 3) == 3 {
				zsym += 3
				br.bits >>= 2
				br.cnt -= 2
				if err := br.moreBits(); err != nil {
					return 0, 0, err
				}
			}

			// We have at least 14 bits here,
			// no need to call moreBits

			zsym += int(br.val(2))

			if zsym > maxSym {
				return 0, 0, br.makeError("FSE symbol index overflow")
			}

			for ; sym < zsym; sym++ {
				norm[uint8(sym)] = 0
			}

			prev0 = false
			continue
		}

		max := (2*threshold - 1) - remaining
		var count int
		if int(br.bits&uint32(threshold-1)) < max {
			// A small value.
			count = int(br.bits & uint32((threshold - 1)))
			br.bits >>= bitsNeeded - 1
			br.cnt -= uint32(bitsNeeded - 1)
		} else {
			// A large value.
			count = int(br.bits & uint32((2*threshold - 1)))
			if count >= threshold {
				count -= max
			}
			br.bits >>= bitsNeeded
			br.cnt -= uint32(bitsNeeded)
		}

		count--
		if count >= 0 {
			remaining -= count
		} else {
			remaining--
		}
		if sym >= 256 {
			return 0, 0, br.makeError("FSE sym overflow")
		}
		norm[uint8(sym)] = int16(count)
		sym++

		prev0 = count == 0

		for remaining < threshold {
			bitsNeeded--
			threshold >>= 1
		}
	}

	if remaining != 1 {
		return 0, 0, br.makeError("too many symbols in FSE table")
	}

	for ; sym <= maxSym; sym++ {
		norm[uint8(sym)] = 0
	}

	br.backup()

	if err := r.buildFSE(off, norm[:maxSym+1], table, accuracyLog); err != nil {
		return 0, 0, err
	}

	return accuracyLog, int(br.off), nil
}

// buildFSE builds an FSE decoding table from a list of probabilities.
// The probabilities are in norm. next is scratch space. The number of bits
// in the table is tableBits.
func (r *zstdReader) buildFSE(off int, norm []int16, table []fseEntry, tableBits int) error {
	tableSize := 1 << tableBits
	highThreshold := tableSize - 1

	var next [256]uint16

	for i, n := range norm {
		if n >= 0 {
			next[uint8(i)] = uint16(n)
		} else {
			table[highThreshold].sym = uint8(i)
			highThreshold--
			next[uint8(i)] = 1
		}
	}

	pos := 0
	step := (tableSize >> 1) + (tableSize >> 3) + 3
	mask := tableSize - 1
	for i, n := range norm {
		for j := 0; j < int(n); j++ {
			table[pos].sym = uint8(i)
			pos = (pos + step) & mask
			for pos > highThreshold {
				pos = (pos + step) & mask
			}
		}
	}
	if pos != 0 {
		return r.makeError(off, "FSE count error")
	}

	for i := 0; i < tableSize; i++ {
		sym := table[i].sym
		nextState := next[sym]
		next[sym]++

		if nextState == 0 {
			return r.makeError(off, "FSE state error")
		}

		highBit := 15 - bits.LeadingZeros16(nextState)

		bits := tableBits - highBit
		table[i].bits = uint8(bits)
		table[i].base = (nextState << bits) - uint16(tableSize)
	}

	return nil
}

// fseBaselineEntry is an entry in an FSE baseline table.
// We use these for literal/match/length values.
// Those require mapping the symbol to a baseline value,
// and then reading zero or more bits and adding the value to the baseline.
// Rather than looking these up in separate tables,
// we convert the FSE table to an FSE baseline table.
type fseBaselineEntry struct {
	baseline uint32 // baseline for value that this entry represents
	basebits uint8  // number of bits to read to add to baseline
	bits     uint8  // number of bits to read to determine next state
	base     uint16 // add the bits to this base to get the next state
}

// Given a literal length code, we need to read a number of bits and
// add that to a baseline. For states 0 to 15 the baseline is the
// state and the number of bits is zero. RFC 3.1.1.3.2.1.1.

const literalLengthOffset = 16

var literalLengthBase = []uint32{
	16 | (1 << 24),
	18 | (1 << 24),
	20 | (1 << 24),
	22 | (1 << 24),
	24 | (2 << 24),
	28 | (2 << 24),
	32 | (3 << 24),
	40 | (3 << 24),
	48 | (4 << 24),
	64 | (6 << 24),
	128 | (7 << 24),
	256 | (8 << 24),
	512 | (9 << 24),
	1024 | (10 << 24),
	2048 | (11 << 24),
	4096 | (12 << 24),
	8192 | (13 << 24),
	16384 | (14 << 24),
	32768 | (15 << 24),
	65536 | (16 << 24),
}

// makeLiteralBaselineFSE converts the literal length fseTable to baselineTable.
func (r *zstdReader) makeLiteralBaselineFSE(off int, fseTable []fseEntry, baselineTable []fseBaselineEntry) error {
	for i, e := range fseTable {
		be := fseBaselineEntry{
			bits: e.bits,
			base: e.base,
		}
		if e.sym < literalLengthOffset {
			be.baseline = uint32(e.sym)
			be.basebits = 0
		} else {
			if e.sym > 35 {
				return r.makeError(off, "FSE baseline symbol overflow")
			}
			idx := e.sym - literalLengthOffset
			basebits := literalLengthBase[idx]
			be.baseline = basebits & 0xffffff
			be.basebits = uint8(basebits >> 24)
		}
		baselineTable[i] = be
	}
	return nil
}

// makeOffsetBaselineFSE converts the offset length fseTable to baselineTable.
func (r *zstdReader) makeOffsetBaselineFSE(off int, fseTable []fseEntry, baselineTable []fseBaselineEntry) error {
	for i, e := range fseTable {
		be := fseBaselineEntry{
			bits: e.bits,
			base: e.base,
		}
		if e.sym > 31 {
			return r.makeError(off, "FSE offset symbol overflow")
		}

		// The simple way to write this is
		//     be.baseline = 1 << e.sym
		//     be.basebits = e.sym
		// That would give us an offset value that corresponds to
		// the one described in the RFC. However, for offsets > 3
		// we have to subtract 3. And for offset values 1, 2, 3
		// we use a repeated offset.
		//
		// The baseline is always a power of 2, and is never 0,
		// so for those low values we will see one entry that is
		// baseline 1, basebits 0, and one entry that is baseline 2,
		// basebits 1. All other entries will have baseline >= 4
		// basebits >= 2.
		//
		// So we can check for RFC offset <= 3 by checking for
		// basebits <= 1. That means that we can subtract 3 here
		// and not worry about doing it in the hot loop.

		be.baseline = 1 << e.sym
		if e.sym >= 2 {
			be.baseline -= 3
		}
		be.basebits = e.sym
		baselineTable[i] = be
	}
	return nil
}

// Given a match length code, we need to read a number of bits and add
// that to a baseline. For states 0 to 31 the baseline is state+3 and
// the number of bits is zero. RFC 3.1.1.3.2.1.1.

const matchLengthOffset = 32

var matchLengthBase = []uint32{
	35 | (1 << 24),
	37 | (1 << 24),
	39 | (1 << 24),
	41 | (1 << 24),
	43 | (2 << 24),
	47 | (2 << 24),
	51 | (3 << 24),
	59 | (3 << 24),
	67 | (4 << 24),
	83 | (4 << 24),
	99 | (5 << 24),
	131 | (7 << 24),
	259 | (8 << 24),
	515 | (9 << 24),
	1027 | (10 << 24),
	2051 | (11 << 24),
	4099 | (12 << 24),
	8195 | (13 << 24),
	16387 | (14 << 24),
	32771 | (15 << 24),
	65539 | (16 << 24),
}

// makeMatchBaselineFSE converts the match length fseTable to baselineTable.
func (r *zstdReader) makeMatchBaselineFSE(off int, fseTable []fseEntry, baselineTable []fseBaselineEntry) error {
	for i, e := range fseTable {
		be := fseBaselineEntry{
			bits: e.bits,
			base: e.base,
		}
		if e.sym < matchLengthOffset {
			be.baseline = uint32(e.sym) + 3
			be.basebits = 0
		} else {
			if e.sym > 52 {
				return r.makeError(off, "FSE baseline symbol overflow")
			}
			idx := e.sym - matchLengthOffset
			basebits := matchLengthBase[idx]
			be.baseline = basebits & 0xffffff
			be.basebits = uint8(basebits >> 24)
		}
		baselineTable[i] = be
	}
	return nil
}

// predefinedLiteralTable is the predefined table to use for literal lengths.
// Generated from table in RFC 3.1.1.3.2.2.1.
// Checked by TestPredefinedTables.
var predefinedLiteralTable = [...]fseBaselineEntry{
	{0, 0, 4, 0}, {0, 0, 4, 16}, {1, 0, 5, 32},
	{3, 0, 5, 0}, {4, 0, 5, 0}, {6, 0, 5, 0},
	{7, 0, 5, 0}, {9, 0, 5, 0}, {10, 0, 5, 0},
	{12, 0, 5, 0}, {14, 0, 6, 0}, {16, 1, 5, 0},
	{20, 1, 5, 0}, {22, 1, 5, 0}, {28, 2, 5, 0},
	{32, 3, 5, 0}, {48, 4, 5, 0}, {64, 6, 5, 32},
	{128, 7, 5, 0}, {256, 8, 6, 0}, {1024, 10, 6, 0},
	{4096, 12, 6, 0}, {0, 0, 4, 32}, {1, 0, 4, 0},
	{2, 0, 5, 0}, {4, 0, 5, 32}, {5, 0, 5, 0},
	{7, 0, 5, 32}, {8, 0, 5, 0}, {10, 0, 5, 32},
	{11, 0, 5, 0}, {13, 0, 6, 0}, {16, 1, 5, 32},
	{18, 1, 5, 0}, {22, 1, 5, 32}, {24, 2, 5, 0},
	{32, 3, 5, 32}, {40, 3, 5, 0}, {64, 6, 4, 0},
	{64, 6, 4, 16}, {128, 7, 5, 32}, {512, 9, 6, 0},
	{2048, 11, 6, 0}, {0, 0, 4, 48}, {1, 0, 4, 16},
	{2, 0, 5, 32}, {3, 0, 5, 32}, {5, 0, 5, 32},
	{6, 0, 5, 32}, {8, 0, 5, 32}, {9, 0, 5, 32},
	{11, 0, 5, 32}, {12, 0, 5, 32}, {15, 0, 6, 0},
	{18, 1, 5, 32}, {20, 1, 5, 32}, {24, 2, 5, 32},
	{28, 2, 5, 32}, {40, 3, 5, 32}, {48, 4, 5, 32},
	{65536, 16, 6, 0}, {32768, 15, 6, 0}, {16384, 14, 6, 0},
	{8192, 13, 6, 0},
}

// predefinedOffsetTable is the predefined table to use for offsets.
// Generated from table in RFC 3.1.1.3.2.2.3.
// Checked by TestPredefinedTables.
var predefinedOffsetTable = [...]fseBaselineEntry{
	{1, 0, 5, 0}, {61, 6, 4, 0}, {509, 9, 5, 0},
	{32765, 15, 5, 0}, {2097149, 21, 5, 0}, {5, 3, 5, 0},
	{125, 7, 4, 0}, {4093, 12, 5, 0}, {262141, 18, 5, 0},
	{8388605, 23, 5, 0}, {29, 5, 5, 0}, {253, 8, 4, 0},
	{16381, 14, 5, 0}, {1048573, 20, 5, 0}, {1, 2, 5, 0},
	{125, 7, 4, 16}, {2045, 11, 5, 0}, {131069, 17, 5, 0},
	{4194301, 22, 5, 0}, {13, 4, 5, 0}, {253, 8, 4, 16},
	{8189, 13, 5, 0}, {524285, 19, 5, 0}, {2, 1, 5, 0},
	{61, 6, 4, 16}, {1021, 10, 5, 0}, {65533, 16, 5, 0},
	{268435453, 28, 5, 0}, {134217725, 27, 5, 0}, {67108861, 26, 5, 0},
	{33554429, 25, 5, 0}, {16777213, 24, 5, 0},
}

// predefinedMatchTable is the predefined table to use for match lengths.
// Generated from table in RFC 3.1.1.3.2.2.2.
// Checked by TestPredefinedTables.
var predefinedMatchTable = [...]fseBaselineEntry{
	{3, 0, 6, 0}, {4, 0, 4, 0}, {5, 0, 5, 32},
	{6, 0, 5, 0}, {8, 0, 5, 0}, {9, 0, 5, 0},
	{11, 0, 5, 0}, {13, 0, 6, 0}, {16, 0, 6, 0},
	{19, 0, 6, 0}, {22, 0, 6, 0}, {25, 0, 6, 0},
	{28, 0, 6, 0}, {31, 0, 6, 0}, {34, 0, 6, 0},
	{37, 1, 6, 0}, {41, 1, 6, 0}, {47, 2, 6, 0},
	{59, 3, 6, 0}, {83, 4, 6, 0}, {131, 7, 6, 0},
	{515, 9, 6, 0}, {4, 0, 4, 16}, {5, 0, 4, 0},
	{6, 0, 5, 32}, {7, 0, 5, 0}, {9, 0, 5, 32},
	{10, 0, 5, 0}, {12, 0, 6, 0}, {15, 0, 6, 0},
	{18, 0, 6, 0}, {21, 0, 6, 0}, {24, 0, 6, 0},
	{27, 0, 6, 0}, {30, 0, 6, 0}, {33, 0, 6, 0},
	{35, 1, 6, 0}, {39, 1, 6, 0}, {43, 2, 6, 0},
	{51, 3, 6, 0}, {67, 4, 6, 0}, {99, 5, 6, 0},
	{259, 8, 6, 0}, {4, 0, 4, 32}, {4, 0, 4, 48},
	{5, 0, 4, 16}, {7, 0, 5, 32}, {8, 0, 5, 32},
	{10, 0, 5, 32}, {11, 0, 5, 32}, {14, 0, 6, 0},
	{17, 0, 6, 0}, {20, 0, 6, 0}, {23, 0, 6, 0},
	{26, 0, 6, 0}, {29, 0, 6, 0}, {32, 0, 6, 0},
	{65539, 16, 6, 0}, {32771, 15, 6, 0}, {16387, 14, 6, 0},
	{8195, 13, 6, 0}, {4099, 12, 6, 0}, {2051, 11, 6, 0},
	{1027, 10, 6, 0},
}

// maxHuffmanBits is the largest possible Huffman table bits.
const maxHuffmanBits = 11

// readHuff reads Huffman table from data starting at off into table.
// Each entry in a Huffman table is a pair of bytes.
// The high byte is the encoded value. The low byte is the number
// of bits used to encode that value. We index into the table
// with a value of size tableBits. A value that requires fewer bits
// appear in the table multiple times.
// This returns the number of bits in the Huffman table and the new offset.
// RFC 4.2.1.
func (r *zstdReader) readHuff(data block, off int, table []uint16) (tableBits, roff int, err error) {
	if off >= len(data) {
		return 0, 0, r.makeEOFError(off)
	}

	hdr := data[off]
	off++

	var weights [256]uint8
	var count int
	if hdr < 128 {
		// The table is compressed using an FSE. RFC 4.2.1.2.
		if len(r.fseScratch) < 1<<6 {
			r.fseScratch = make([]fseEntry, 1<<6)
		}
		fseBits, noff, err := r.readFSE(data, off, 255, 6, r.fseScratch)
		if err != nil {
			return 0, 0, err
		}
		fseTable := r.fseScratch

		if off+int(hdr) > len(data) {
			return 0, 0, r.makeEOFError(off)
		}

		rbr, err := r.makeReverseBitReader(data, off+int(hdr)-1, noff)
		if err != nil {
			return 0, 0, err
		}

		state1, err := rbr.val(uint8(fseBits))
		if err != nil {
			return 0, 0, err
		}

		state2, err := rbr.val(uint8(fseBits))
		if err != nil {
			return 0, 0, err
		}

		// There are two independent FSE streams, tracked by
		// state1 and state2. We decode them alternately.

		for {
			pt := &fseTable[state1]
			if !rbr.fetch(pt.bits) {
				if count >= 254 {
					return 0, 0, rbr.makeError("Huffman count overflow")
				}
				weights[count] = pt.sym
				weights[count+1] = fseTable[state2].sym
				count += 2
				break
			}

			v, err := rbr.val(pt.bits)
			if err != nil {
				return 0, 0, err
			}
			state1 = uint32(pt.base) + v

			if count >= 255 {
				return 0, 0, rbr.makeError("Huffman count overflow")
			}

			weights[count] = pt.sym
			count++

			pt = &fseTable[state2]

			if !rbr.fetch(pt.bits) {
				if count >= 254 {
					return 0, 0, rbr.makeError("Huffman count overflow")
				}
				weights[count] = pt.sym
				weights[count+1] = fseTable[state1].sym
				count += 2
				break
			}

			v, err = rbr.val(pt.bits)
			if err != nil {
				return 0, 0, err
			}
			state2 = uint32(pt.base) + v

			if count >= 255 {
				return 0, 0, rbr.makeError("Huffman count overflow")
			}

			weights[count] = pt.sym
			count++
		}

		off += int(hdr)
	} else {
		// The table is not compressed. Each weight is 4 bits.

		count = int(hdr) - 127
		if off+((count+1)/2) >= len(data) {
			return 0, 0, io.ErrUnexpectedEOF
		}
		for i := 0; i < count; i += 2 {
			b := data[off]
			off++
			weights[i] = b >> 4
			weights[i+1] = b & 0xf
		}
	}

	// RFC 4.2.1.3.

	var weightMark [13]uint32
	weightMask := uint32(0)
	for _, w := range weights[:count] {
		if w > 12 {
			return 0, 0, r.makeError(off, "Huffman weight overflow")
		}
		weightMark[w]++
		if w > 0 {
			weightMask += 1 << (w - 1)
		}
	}
	if weightMask == 0 {
		return 0, 0, r.makeError(off, "bad Huffman weights")
	}

	tableBits = 32 - bits.LeadingZeros32(weightMask)
	if tableBits > maxHuffmanBits {
		return 0, 0, r.makeError(off, "bad Huffman weights")
	}

	if len(table) < 1<<tableBits {
		return 0, 0, r.makeError(off, "Huffman table too small")
	}

	// Work out the last weight value, which is omitted because
	// the weights must sum to a power of two.
	left := (uint32(1) << tableBits) - weightMask
	if left == 0 {
		return 0, 0, r.makeError(off, "bad Huffman weights")
	}
	highBit := 31 - bits.LeadingZeros32(left)
	if uint32(1)<<highBit != left {
		return 0, 0, r.makeError(off, "bad Huffman weights")
	}
	if count >= 256 {
		return 0, 0, r.makeError(off, "Huffman weight overflow")
	}
	weights[count] = uint8(highBit + 1)
	count++
	weightMark[highBit+1]++

	if weightMark[1] < 2 || weightMark[1]&1 != 0 {
		return 0, 0, r.makeError(off, "bad Huffman weights")
	}

	// Change weightMark from a count of weights to the index of
	// the first symbol for that weight. We shift the indexes to
	// also store how many we have seen so far,
	next := uint32(0)
	for i := 0; i < tableBits; i++ {
		cur := next
		next += weightMark[i+1] << i
		weightMark[i+1] = cur
	}

	for i, w := range weights[:count] {
		if w == 0 {
			continue
		}
		length := uint32(1) << (w - 1)
		tval := uint16(i)<<8 | (uint16(tableBits) + 1 - uint16(w))
		start := weightMark[w]
		for j := uint32(0); j < length; j++ {
			table[start+j] = tval
		}
		weightMark[w] += length
	}

	return tableBits, off, nil
}

// readLiterals reads and decompresses the literals from data at off.
// The literals are appended to outbuf, which is returned.
// Also returns the new input offset. RFC 3.1.1.3.1.
func (r *zstdReader) readLiterals(data block, off int, outbuf []byte) (int, []byte, error) {
	if off >= len(data) {
		return 0, nil, r.makeEOFError(off)
	}

	// Literals section header. RFC 3.1.1.3.1.1.
	hdr := data[off]
	off++

	if (hdr&3) == 0 || (hdr&3) == 1 {
		return r.readRawRLELiterals(data, off, hdr, outbuf)
	} else {
		return r.readHuffLiterals(data, off, hdr, outbuf)
	}
}

// readRawRLELiterals reads and decompresses a Raw_Literals_Block or
// a RLE_Literals_Block. RFC 3.1.1.3.1.1.
func (r *zstdReader) readRawRLELiterals(data block, off int, hdr byte, outbuf []byte) (int, []byte, error) {
	raw := (hdr & 3) == 0

	var regeneratedSize int
	switch (hdr >> 2) & 3 {
	case 0, 2:
		regeneratedSize = int(hdr >> 3)
	case 1:
		if off >= len(data) {
			return 0, nil, r.makeEOFError(off)
		}
		regeneratedSize = int(hdr>>4) + (int(data[off]) << 4)
		off++
	case 3:
		if off+1 >= len(data) {
			return 0, nil, r.makeEOFError(off)
		}
		regeneratedSize = int(hdr>>4) + (int(data[off]) << 4) + (int(data[off+1]) << 12)
		off += 2
	}

	// We are going to use the entire literal block in the output.
	// The maximum size of one decompressed block is 128K,
	// so we can't have more literals than that.
	if regeneratedSize > 128<<10 {
		return 0, nil, r.makeError(off, "literal size too large")
	}

	if raw {
		// RFC 3.1.1.3.1.2.
		if off+regeneratedSize > len(data) {
			return 0, nil, r.makeError(off, "raw literal size too large")
		}
		outbuf = append(outbuf, data[off:off+regeneratedSize]...)
		off += regeneratedSize
	} else {
		// RFC 3.1.1.3.1.3.
		if off >= len(data) {
			return 0, nil, r.makeError(off, "RLE literal missing")
		}
		rle := data[off]
		off++
		for i := 0; i < regeneratedSize; i++ {
			outbuf = append(outbuf, rle)
		}
	}

	return off, outbuf, nil
}

// readHuffLiterals reads and decompresses a Compressed_Literals_Block or
// a Treeless_Literals_Block. RFC 3.1.1.3.1.4.
func (r *zstdReader) readHuffLiterals(data block, off int, hdr byte, outbuf []byte) (int, []byte, error) {
	var (
		regeneratedSize int
		compressedSize  int
		streams         int
	)
	switch (hdr >> 2) & 3 {
	case 0, 1:
		if off+1 >= len(data) {
			return 0, nil, r.makeEOFError(off)
		}
		regeneratedSize = (int(hdr) >> 4) | ((int(data[off]) & 0x3f) << 4)
		compressedSize = (int(data[off]) >> 6) | (int(data[off+1]) << 2)
		off += 2
		if ((hdr >> 2) & 3) == 0 {
			streams = 1
		} else {
			streams = 4
		}
	case 2:
		if off+2 >= len(data) {
			return 0, nil, r.makeEOFError(off)
		}
		regeneratedSize = (int(hdr) >> 4) | (int(data[off]) << 4) | ((int(data[off+1]) & 3) << 12)
		compressedSize = (int(data[off+1]) >> 2) | (int(data[off+2]) << 6)
		off += 3
		streams = 4
	case 3:
		if off+3 >= len(data) {
			return 0, nil, r.makeEOFError(off)
		}
		regeneratedSize = (int(hdr) >> 4) | (int(data[off]) << 4) | ((int(data[off+1]) & 0x3f) << 12)
		compressedSize = (int(data[off+1]) >> 6) | (int(data[off+2]) << 2) | (int(data[off+3]) << 10)
		off += 4
		streams = 4
	}

	// We are going to use the entire literal block in the output.
	// The maximum size of one decompressed block is 128K,
	// so we can't have more literals than that.
	if regeneratedSize > 128<<10 {
		return 0, nil, r.makeError(off, "literal size too large")
	}

	roff := off + compressedSize
	if roff > len(data) || roff < 0 {
		return 0, nil, r.makeEOFError(off)
	}

	totalStreamsSize := compressedSize
	if (hdr & 3) == 2 {
		// Compressed_Literals_Block.
		// Read new huffman tree.

		if len(r.huffmanTable) < 1<<maxHuffmanBits {
			r.huffmanTable = make([]uint16, 1<<maxHuffmanBits)
		}

		huffmanTableBits, hoff, err := r.readHuff(data, off, r.huffmanTable)
		if err != nil {
			return 0, nil, err
		}
		r.huffmanTableBits = huffmanTableBits

		if totalStreamsSize < hoff-off {
			return 0, nil, r.makeError(off, "Huffman table too big")
		}
		totalStreamsSize -= hoff - off
		off = hoff
	} else {
		// Treeless_Literals_Block
		// Reuse previous Huffman tree.
		if r.huffmanTableBits == 0 {
			return 0, nil, r.makeError(off, "missing literals Huffman tree")
		}
	}

	// Decompress compressedSize bytes of data at off using the
	// Huffman tree.

	var err error
	if streams == 1 {
		outbuf, err = r.readLiteralsOneStream(data, off, totalStreamsSize, regeneratedSize, outbuf)
	} else {
		outbuf, err = r.readLiteralsFourStreams(data, off, totalStreamsSize, regeneratedSize, outbuf)
	}

	if err != nil {
		return 0, nil, err
	}

	return roff, outbuf, nil
}

// readLiteralsOneStream reads a single stream of compressed literals.
func (r *zstdReader) readLiteralsOneStream(data block, off, compressedSize, regeneratedSize int, outbuf []byte) ([]byte, error) {
	// We let the reverse bit reader read earlier bytes,
	// because the Huffman table ignores bits that it doesn't need.
	rbr, err := r.makeReverseBitReader(data, off+compressedSize-1, off-2)
	if err != nil {
		return nil, err
	}

	huffTable := r.huffmanTable
	huffBits := uint32(r.huffmanTableBits)
	huffMask := (uint32(1) << huffBits) - 1

	for i := 0; i < regeneratedSize; i++ {
		if !rbr.fetch(uint8(huffBits)) {
			return nil, rbr.makeError("literals Huffman stream out of bits")
		}

		var t uint16
		idx := (rbr.bits >> (rbr.cnt - huffBits)) & huffMask
		t = huffTable[idx]
		outbuf = append(outbuf, byte(t>>8))
		rbr.cnt -= uint32(t & 0xff)
	}

	return outbuf, nil
}

// readLiteralsFourStreams reads four interleaved streams of
// compressed literals.
func (r *zstdReader) readLiteralsFourStreams(data block, off, totalStreamsSize, regeneratedSize int, outbuf []byte) ([]byte, error) {
	// Read the jump table to find out where the streams are.
	// RFC 3.1.1.3.1.6.
	if off+5 >= len(data) {
		return nil, r.makeEOFError(off)
	}
	if totalStreamsSize < 6 {
		return nil, r.makeError(off, "total streams size too small for jump table")
	}
	// RFC 3.1.1.3.1.6.
	// "The decompressed size of each stream is equal to (Regenerated_Size+3)/4,
	// except for the last stream, which may be up to 3 bytes smaller,
	// to reach a total decompressed size as specified in Regenerated_Size."
	regeneratedStreamSize := (regeneratedSize + 3) / 4
	if regeneratedSize < regeneratedStreamSize*3 {
		return nil, r.makeError(off, "regenerated size too small to decode streams")
	}

	streamSize1 := binary.LittleEndian.Uint16(data[off:])
	streamSize2 := binary.LittleEndian.Uint16(data[off+2:])
	streamSize3 := binary.LittleEndian.Uint16(data[off+4:])
	off += 6

	tot := uint64(streamSize1) + uint64(streamSize2) + uint64(streamSize3)
	if tot > uint64(totalStreamsSize)-6 {
		return nil, r.makeEOFError(off)
	}
	streamSize4 := uint32(totalStreamsSize) - 6 - uint32(tot)

	off--
	off1 := off + int(streamSize1)
	start1 := off + 1

	off2 := off1 + int(streamSize2)
	start2 := off1 + 1

	off3 := off2 + int(streamSize3)
	start3 := off2 + 1

	off4 := off3 + int(streamSize4)
	start4 := off3 + 1

	// We let the reverse bit readers read earlier bytes,
	// because the Huffman tables ignore bits that they don't need.

	rbr1, err := r.makeReverseBitReader(data, off1, start1-2)
	if err != nil {
		return nil, err
	}

	rbr2, err := r.makeReverseBitReader(data, off2, start2-2)
	if err != nil {
		return nil, err
	}

	rbr3, err := r.makeReverseBitReader(data, off3, start3-2)
	if err != nil {
		return nil, err
	}

	rbr4, err := r.makeReverseBitReader(data, off4, start4-2)
	if err != nil {
		return nil, err
	}

	out1 := len(outbuf)
	out2 := out1 + regeneratedStreamSize
	out3 := out2 + regeneratedStreamSize
	out4 := out3 + regeneratedStreamSize

	regeneratedStreamSize4 := regeneratedSize - regeneratedStreamSize*3

	outbuf = append(outbuf, make([]byte, regeneratedSize)...)

	huffTable := r.huffmanTable
	huffBits := uint32(r.huffmanTableBits)
	huffMask := (uint32(1) << huffBits) - 1

	for i := 0; i < regeneratedStreamSize; i++ {
		use4 := i < regeneratedStreamSize4

		fetchHuff := func(rbr *reverseBitReader) (uint16, error) {
			if !rbr.fetch(uint8(huffBits)) {
				return 0, rbr.makeError("literals Huffman stream out of bits")
			}
			idx := (rbr.bits >> (rbr.cnt - huffBits)) & huffMask
			return huffTable[idx], nil
		}

		t1, err := fetchHuff(&rbr1)
		if err != nil {
			return nil, err
		}

		t2, err := fetchHuff(&rbr2)
		if err != nil {
			return nil, err
		}

		t3, err := fetchHuff(&rbr3)
		if err != nil {
			return nil, err
		}

		if use4 {
			t4, err := fetchHuff(&rbr4)
			if err != nil {
				return nil, err
			}
			outbuf[out4] = byte(t4 >> 8)
			out4++
			rbr4.cnt -= uint32(t4 & 0xff)
		}

		outbuf[out1] = byte(t1 >> 8)
		out1++
		rbr1.cnt -= uint32(t1 & 0xff)

		outbuf[out2] = byte(t2 >> 8)
		out2++
		rbr2.cnt -= uint32(t2 & 0xff)

		outbuf[out3] = byte(t3 >> 8)
		out3++
		rbr3.cnt -= uint32(t3 & 0xff)
	}

	return outbuf, nil
}

// window stores up to size bytes of data.
// It is implemented as a circular buffer:
// sequential save calls append to the data slice until
// its length reaches configured size and after that,
// save calls overwrite previously saved data at off
// and update off such that it always points at
// the byte stored before others.
type window struct {
	size int
	data []byte
	off  int
}

// reset clears stored data and configures window size.
func (w *window) reset(size int) {
	b := w.data[:0]
	if cap(b) < size {
		b = make([]byte, 0, size)
	}
	w.data = b
	w.off = 0
	w.size = size
}

// len returns the number of stored bytes.
func (w *window) len() uint32 {
	return uint32(len(w.data))
}

// save stores up to size last bytes from the buf.
func (w *window) save(buf []byte) {
	if w.size == 0 {
		return
	}
	if len(buf) == 0 {
		return
	}

	if len(buf) >= w.size {
		from := len(buf) - w.size
		w.data = append(w.data[:0], buf[from:]...)
		w.off = 0
		return
	}

	// Update off to point to the oldest remaining byte.
	free := w.size - len(w.data)
	if free == 0 {
		n := copy(w.data[w.off:], buf)
		if n == len(buf) {
			w.off += n
		} else {
			w.off = copy(w.data, buf[n:])
		}
	} else {
		if free >= len(buf) {
			w.data = append(w.data, buf...)
		} else {
			w.data = append(w.data, buf[:free]...)
			w.off = copy(w.data, buf[free:])
		}
	}
}

// appendTo appends stored bytes between from and to indices to the buf.
// Index from must be less or equal to index to and to must be less or equal to w.len().
func (w *window) appendTo(buf []byte, from, to uint32) []byte {
	dataLen := uint32(len(w.data))
	from += uint32(w.off)
	to += uint32(w.off)

	wrap := false
	if from > dataLen {
		from -= dataLen
		wrap = !wrap
	}
	if to > dataLen {
		to -= dataLen
		wrap = !wrap
	}

	if wrap {
		buf = append(buf, w.data[from:]...)
		return append(buf, w.data[:to]...)
	} else {
		return append(buf, w.data[from:to]...)
	}
}

const (
	xxhPrime64c1 = 0x9e3779b185ebca87
	xxhPrime64c2 = 0xc2b2ae3d27d4eb4f
	xxhPrime64c3 = 0x165667b19e3779f9
	xxhPrime64c4 = 0x85ebca77c2b2ae63
	xxhPrime64c5 = 0x27d4eb2f165667c5
)

// xxhash64 is the state of a xxHash-64 checksum.
type xxhash64 struct {
	len uint64    // total length hashed
	v   [4]uint64 // accumulators
	buf [32]byte  // buffer
	cnt int       // number of bytes in buffer
}

// reset discards the current state and prepares to compute a new hash.
// We assume a seed of 0 since that is what zstd uses.
func (xh *xxhash64) reset() {
	xh.len = 0

	// Separate addition for awkward constant overflow.
	xh.v[0] = xxhPrime64c1
	xh.v[0] += xxhPrime64c2

	xh.v[1] = xxhPrime64c2
	xh.v[2] = 0

	// Separate negation for awkward constant overflow.
	xh.v[3] = xxhPrime64c1
	xh.v[3] = -xh.v[3]

	clear(xh.buf[:])
	xh.cnt = 0
}

// update adds a buffer to the has.
func (xh *xxhash64) update(b []byte) {
	xh.len += uint64(len(b))

	if xh.cnt+len(b) < len(xh.buf) {
		copy(xh.buf[xh.cnt:], b)
		xh.cnt += len(b)
		return
	}

	if xh.cnt > 0 {
		n := copy(xh.buf[xh.cnt:], b)
		b = b[n:]
		xh.v[0] = xh.round(xh.v[0], binary.LittleEndian.Uint64(xh.buf[:]))
		xh.v[1] = xh.round(xh.v[1], binary.LittleEndian.Uint64(xh.buf[8:]))
		xh.v[2] = xh.round(xh.v[2], binary.LittleEndian.Uint64(xh.buf[16:]))
		xh.v[3] = xh.round(xh.v[3], binary.LittleEndian.Uint64(xh.buf[24:]))
		xh.cnt = 0
	}

	for len(b) >= 32 {
		xh.v[0] = xh.round(xh.v[0], binary.LittleEndian.Uint64(b))
		xh.v[1] = xh.round(xh.v[1], binary.LittleEndian.Uint64(b[8:]))
		xh.v[2] = xh.round(xh.v[2], binary.LittleEndian.Uint64(b[16:]))
		xh.v[3] = xh.round(xh.v[3], binary.LittleEndian.Uint64(b[24:]))
		b = b[32:]
	}

	if len(b) > 0 {
		copy(xh.buf[:], b)
		xh.cnt = len(b)
	}
}

// digest returns the final hash value.
func (xh *xxhash64) digest() uint64 {
	var h64 uint64
	if xh.len < 32 {
		h64 = xh.v[2] + xxhPrime64c5
	} else {
		h64 = bits.RotateLeft64(xh.v[0], 1) +
			bits.RotateLeft64(xh.v[1], 7) +
			bits.RotateLeft64(xh.v[2], 12) +
			bits.RotateLeft64(xh.v[3], 18)
		h64 = xh.mergeRound(h64, xh.v[0])
		h64 = xh.mergeRound(h64, xh.v[1])
		h64 = xh.mergeRound(h64, xh.v[2])
		h64 = xh.mergeRound(h64, xh.v[3])
	}

	h64 += xh.len

	len := xh.len
	len &= 31
	buf := xh.buf[:]
	for len >= 8 {
		k1 := xh.round(0, binary.LittleEndian.Uint64(buf))
		buf = buf[8:]
		h64 ^= k1
		h64 = bits.RotateLeft64(h64, 27)*xxhPrime64c1 + xxhPrime64c4
		len -= 8
	}
	if len >= 4 {
		h64 ^= uint64(binary.LittleEndian.Uint32(buf)) * xxhPrime64c1
		buf = buf[4:]
		h64 = bits.RotateLeft64(h64, 23)*xxhPrime64c2 + xxhPrime64c3
		len -= 4
	}
	for len > 0 {
		h64 ^= uint64(buf[0]) * xxhPrime64c5
		buf = buf[1:]
		h64 = bits.RotateLeft64(h64, 11) * xxhPrime64c1
		len--
	}

	h64 ^= h64 >> 33
	h64 *= xxhPrime64c2
	h64 ^= h64 >> 29
	h64 *= xxhPrime64c3
	h64 ^= h64 >> 32

	return h64
}

// round updates a value.
func (xh *xxhash64) round(v, n uint64) uint64 {
	v += n * xxhPrime64c2
	v = bits.RotateLeft64(v, 31)
	v *= xxhPrime64c1
	return v
}

// mergeRound updates a value in the final round.
func (xh *xxhash64) mergeRound(v, n uint64) uint64 {
	n = xh.round(0, n)
	v ^= n
	v = v*xxhPrime64c1 + xxhPrime64c4
	return v
}


func SnappyText(text string) string {
	src := []byte(text)
	var out []byte
	u := len(src)
	for { b := byte(u & 0x7f); u >>= 7; if u != 0 { b |= 0x80 }; out = append(out, b); if u == 0 { break } }
	emitLit := func(s, e int) {
		if e <= s { return }
		n := e - s - 1
		if n < 60 { out = append(out, byte(n<<2)) } else if n < 256 { out = append(out, 60<<2, byte(n)) } else { out = append(out, 61<<2, byte(n), byte(n>>8)) }
		out = append(out, src[s:e]...)
	}
	tab := make([]int, 4096)
	for i := range tab { tab[i] = -1 }
	anchor, pos := 0, 0
	for pos+4 <= len(src) {
		h := ((int(src[pos]) << 12) ^ (int(src[pos+1]) << 8) ^ (int(src[pos+2]) << 4) ^ int(src[pos+3])) & 0xfff
		c := tab[h]; tab[h] = pos
		if c >= 0 && pos-c <= 65535 && src[c] == src[pos] && src[c+1] == src[pos+1] && src[c+2] == src[pos+2] && src[c+3] == src[pos+3] {
			emitLit(anchor, pos)
			ml := 4; for pos+ml < len(src) && src[c+ml] == src[pos+ml] { ml++ }
			off := pos - c; rem := ml
			for rem > 0 {
				if off < 2048 && rem >= 4 && rem <= 11 {
					out = append(out, byte(((off>>8)<<5)|((rem-4)<<2)|1), byte(off))
					break
				}
				ch := rem; if ch > 64 { ch = 64 }
				out = append(out, byte(((ch-1)<<2)|2), byte(off), byte(off>>8))
				rem -= ch
			}
			pos += ml; anchor = pos
		} else { pos++ }
	}
	emitLit(anchor, len(src))
	return base64.StdEncoding.EncodeToString(out)
}
func UnsnappyText(b64 string) clarityrt.Result[string, string] {
	data, err := base64.StdEncoding.DecodeString(b64)
	if err != nil { return clarityrt.Err[string, string](err.Error()) }
	pos, expected, shift := 0, 0, uint(0)
	for pos < len(data) {
		b := data[pos]; pos++
		expected |= int(b&0x7f) << shift
		if (b & 0x80) == 0 { break }
		shift += 7
	}
	var out []byte
	for pos < len(data) {
		tag := data[pos]; pos++
		switch tag & 3 {
		case 0:
			l := int(tag >> 2)
			if l < 60 { l += 1 } else if l == 60 { l = int(data[pos]) + 1; pos++ } else if l == 61 { l = int(binary.LittleEndian.Uint16(data[pos:pos+2])) + 1; pos += 2 } else { l = int(binary.LittleEndian.Uint32(data[pos:pos+4])) + 1; pos += 4 }
			out = append(out, data[pos:pos+l]...); pos += l
		case 1:
			l := int((tag>>2)&7) + 4; off := (int(tag&0xe0) << 3) | int(data[pos]); pos++
			for i := 0; i < l; i++ { out = append(out, out[len(out)-off]) }
		case 2:
			l := int(tag>>2) + 1; off := int(binary.LittleEndian.Uint16(data[pos : pos+2])); pos += 2
			for i := 0; i < l; i++ { out = append(out, out[len(out)-off]) }
		default:
			l := int(tag>>2) + 1; off := int(binary.LittleEndian.Uint32(data[pos : pos+4])); pos += 4
			for i := 0; i < l; i++ { out = append(out, out[len(out)-off]) }
		}
	}
	if len(out) != expected { return clarityrt.Err[string, string]("snappy size mismatch") }
	return clarityrt.Ok[string, string](string(out))
}
func TarPack(names []string, contents []string) string {
	var buf bytes.Buffer
	tw := tar.NewWriter(&buf)
	for i, name := range names {
		var body []byte
		if i < len(contents) { body = []byte(contents[i]) }
		_ = tw.WriteHeader(&tar.Header{Name: name, Mode: 0o644, Size: int64(len(body))})
		_, _ = tw.Write(body)
	}
	_ = tw.Close()
	return base64.StdEncoding.EncodeToString(buf.Bytes())
}
func tarParse(b64 string) (map[string]string, error) {
	raw, err := base64.StdEncoding.DecodeString(b64)
	if err != nil { return nil, err }
	tr := tar.NewReader(bytes.NewReader(raw))
	m := map[string]string{}
	for {
		h, err := tr.Next()
		if err == io.EOF { break }
		if err != nil { return nil, err }
		b, _ := io.ReadAll(tr)
		m[h.Name] = string(b)
	}
	return m, nil
}
func TarList(b64 string) clarityrt.Result[[]string, string] {
	m, err := tarParse(b64); if err != nil { return clarityrt.Err[[]string, string](err.Error()) }
	out := make([]string, 0, len(m)); for k := range m { out = append(out, k) }; sort.Strings(out)
	return clarityrt.Ok[[]string, string](out)
}
func TarRead(b64 string, name string) clarityrt.Result[string, string] {
	m, err := tarParse(b64); if err != nil { return clarityrt.Err[string, string](err.Error()) }
	v, ok := m[name]; if !ok { return clarityrt.Err[string, string]("missing tar entry: " + name) }
	return clarityrt.Ok[string, string](v)
}
func ZipPack(names []string, contents []string) string {
	var buf bytes.Buffer
	zw := zip.NewWriter(&buf)
	for i, name := range names {
		w, _ := zw.Create(name)
		if i < len(contents) { _, _ = w.Write([]byte(contents[i])) }
	}
	_ = zw.Close()
	return base64.StdEncoding.EncodeToString(buf.Bytes())
}
func zipParse(b64 string) (map[string]string, error) {
	raw, err := base64.StdEncoding.DecodeString(b64)
	if err != nil { return nil, err }
	zr, err := zip.NewReader(bytes.NewReader(raw), int64(len(raw)))
	if err != nil { return nil, err }
	m := map[string]string{}
	for _, f := range zr.File {
		rc, err := f.Open(); if err != nil { return nil, err }
		b, _ := io.ReadAll(rc); _ = rc.Close()
		m[f.Name] = string(b)
	}
	return m, nil
}
func ZipList(b64 string) clarityrt.Result[[]string, string] {
	m, err := zipParse(b64); if err != nil { return clarityrt.Err[[]string, string](err.Error()) }
	out := make([]string, 0, len(m)); for k := range m { out = append(out, k) }; sort.Strings(out)
	return clarityrt.Ok[[]string, string](out)
}
func ZipRead(b64 string, name string) clarityrt.Result[string, string] {
	m, err := zipParse(b64); if err != nil { return clarityrt.Err[string, string](err.Error()) }
	v, ok := m[name]; if !ok { return clarityrt.Err[string, string]("missing zip entry: " + name) }
	return clarityrt.Ok[string, string](v)
}
"#
        }
        "clarity:regex" => {
            r#"package __PKG__

import (
	"regexp"
	__RT__
)

func IsMatch(pattern, text string) clarityrt.Result[bool, string] {
	rx, err := regexp.Compile(pattern)
	if err != nil { return clarityrt.Err[bool, string](err.Error()) }
	return clarityrt.Ok[bool, string](rx.MatchString(text))
}
func Find(pattern, text string) clarityrt.Result[clarityrt.Option[string], string] {
	rx, err := regexp.Compile(pattern)
	if err != nil { return clarityrt.Err[clarityrt.Option[string], string](err.Error()) }
	loc := rx.FindStringIndex(text)
	if loc == nil { return clarityrt.Ok[clarityrt.Option[string], string](clarityrt.None[string]()) }
	return clarityrt.Ok[clarityrt.Option[string], string](clarityrt.Some(text[loc[0]:loc[1]]))
}
func FindAll(pattern, text string) clarityrt.Result[[]string, string] {
	rx, err := regexp.Compile(pattern)
	if err != nil { return clarityrt.Err[[]string, string](err.Error()) }
	res := rx.FindAllString(text, -1)
	if res == nil { res = []string{} }
	return clarityrt.Ok[[]string, string](res)
}
func Captures(pattern, text string) clarityrt.Result[[]string, string] {
	rx, err := regexp.Compile(pattern)
	if err != nil { return clarityrt.Err[[]string, string](err.Error()) }
	res := rx.FindStringSubmatch(text)
	if res == nil { res = []string{} }
	return clarityrt.Ok[[]string, string](res)
}
func ReplaceAll(pattern, text, replacement string) clarityrt.Result[string, string] {
	rx, err := regexp.Compile(pattern)
	if err != nil { return clarityrt.Err[string, string](err.Error()) }
	return clarityrt.Ok[string, string](rx.ReplaceAllString(text, replacement))
}
func Split(pattern, text string) clarityrt.Result[[]string, string] {
	rx, err := regexp.Compile(pattern)
	if err != nil { return clarityrt.Err[[]string, string](err.Error()) }
	return clarityrt.Ok[[]string, string](rx.Split(text, -1))
}
"#
        }
        "clarity:data" => {
            r##"package __PKG__

import (
	"bytes"
	"crypto/hmac"
	"crypto/sha256"
	"encoding/base64"
	"encoding/binary"
	"encoding/csv"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"hash/crc32"
	"math"
	"math/bits"
	"sort"
	"strconv"
	"strings"
	__RT__
)

func parseScalar(v string) any {
	if v == "true" { return true }
	if v == "false" { return false }
	if n, err := strconv.ParseInt(v, 10, 64); err == nil { return n }
	if f, err := strconv.ParseFloat(v, 64); err == nil { return f }
	return strings.Trim(v, `"'`)
}

func TomlParse(input string) clarityrt.Result[string, string] {
	root := map[string]any{}
	cur := root
	for _, raw := range strings.Split(input, "\n") {
		line := strings.TrimSpace(strings.SplitN(raw, "#", 2)[0])
		if line == "" { continue }
		if strings.HasPrefix(line, "[") && strings.HasSuffix(line, "]") {
			cur = root
			for _, seg := range strings.Split(line[1:len(line)-1], ".") {
				k := strings.TrimSpace(seg)
				if _, ok := cur[k]; !ok { cur[k] = map[string]any{} }
				cur = cur[k].(map[string]any)
			}
			continue
		}
		if k, v, ok := strings.Cut(line, "="); ok { cur[strings.TrimSpace(k)] = parseScalar(strings.TrimSpace(v)) }
	}
	b, _ := json.Marshal(root)
	return clarityrt.Ok[string, string](string(b))
}

func TomlStringify(js string) clarityrt.Result[string, string] {
	var m map[string]any
	if err := json.Unmarshal([]byte(js), &m); err != nil { return clarityrt.Err[string, string](err.Error()) }
	var out strings.Builder
	for k, v := range m {
		if _, isMap := v.(map[string]any); !isMap {
			b, _ := json.Marshal(v)
			out.WriteString(k + " = " + string(b) + "\n")
		}
	}
	for k, v := range m {
		if sub, isMap := v.(map[string]any); isMap {
			out.WriteString("\n[" + k + "]\n")
			for sk, sv := range sub {
				b, _ := json.Marshal(sv)
				out.WriteString(sk + " = " + string(b) + "\n")
			}
		}
	}
	return clarityrt.Ok[string, string](out.String())
}

func YamlParse(input string) clarityrt.Result[string, string] {
	root := map[string]any{}
	for _, raw := range strings.Split(input, "\n") {
		line := strings.TrimSpace(strings.SplitN(raw, "#", 2)[0])
		if line == "" || line == "---" { continue }
		if k, v, ok := strings.Cut(line, ":"); ok { root[strings.TrimSpace(k)] = parseScalar(strings.TrimSpace(v)) }
	}
	b, _ := json.Marshal(root)
	return clarityrt.Ok[string, string](string(b))
}

func YamlStringify(js string) clarityrt.Result[string, string] {
	var m map[string]any
	if err := json.Unmarshal([]byte(js), &m); err != nil { return clarityrt.Err[string, string](err.Error()) }
	var out strings.Builder
	for k, v := range m { out.WriteString(fmt.Sprintf("%s: %v\n", k, v)) }
	return clarityrt.Ok[string, string](out.String())
}

func CsvParse(input string) string {
	r := csv.NewReader(strings.NewReader(input))
	rows, err := r.ReadAll()
	if err != nil { return "[]" }
	b, _ := json.Marshal(rows)
	return string(b)
}

func CsvStringify(js string) clarityrt.Result[string, string] {
	var rows [][]any
	if err := json.Unmarshal([]byte(js), &rows); err != nil { return clarityrt.Err[string, string](err.Error()) }
	var buf bytes.Buffer
	w := csv.NewWriter(&buf)
	for _, r := range rows {
		rec := make([]string, len(r))
		for i, c := range r { rec[i] = fmt.Sprint(c) }
		_ = w.Write(rec)
	}
	w.Flush()
	return clarityrt.Ok[string, string](strings.TrimSuffix(buf.String(), "\n"))
}

func Base64Encode(text string) string { return base64.StdEncoding.EncodeToString([]byte(text)) }
func Base64Decode(b64 string) clarityrt.Result[string, string] {
	b, err := base64.StdEncoding.DecodeString(b64)
	if err != nil { return clarityrt.Err[string, string](err.Error()) }
	return clarityrt.Ok[string, string](string(b))
}
func HexEncode(text string) string { return hex.EncodeToString([]byte(text)) }
func HexDecode(h string) clarityrt.Result[string, string] {
	b, err := hex.DecodeString(strings.TrimSpace(h))
	if err != nil { return clarityrt.Err[string, string](err.Error()) }
	return clarityrt.Ok[string, string](string(b))
}
func Sha256(text string) string { h := sha256.Sum256([]byte(text)); return hex.EncodeToString(h[:]) }
func HmacSha256(key, msg string) string {
	m := hmac.New(sha256.New, []byte(key)); _, _ = m.Write([]byte(msg))
	return hex.EncodeToString(m.Sum(nil))
}
func Blake3(text string) string {
	iv := [8]uint32{0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19}
	perm := [16]int{2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8}
	compress := func(cv [8]uint32, bw [16]uint32, counter uint64, blen, flags uint32) [16]uint32 {
		s := [16]uint32{cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], iv[0], iv[1], iv[2], iv[3], uint32(counter), uint32(counter >> 32), blen, flags}
		m := bw
		g := func(a, b, c, d int, mx, my uint32) {
			s[a] = s[a] + s[b] + mx; s[d] = bits.RotateLeft32(s[d]^s[a], -16)
			s[c] = s[c] + s[d]; s[b] = bits.RotateLeft32(s[b]^s[c], -12)
			s[a] = s[a] + s[b] + my; s[d] = bits.RotateLeft32(s[d]^s[a], -8)
			s[c] = s[c] + s[d]; s[b] = bits.RotateLeft32(s[b]^s[c], -7)
		}
		for r := 0; r < 7; r++ {
			g(0, 4, 8, 12, m[0], m[1]); g(1, 5, 9, 13, m[2], m[3]); g(2, 6, 10, 14, m[4], m[5]); g(3, 7, 11, 15, m[6], m[7])
			g(0, 5, 10, 15, m[8], m[9]); g(1, 6, 11, 12, m[10], m[11]); g(2, 7, 8, 13, m[12], m[13]); g(3, 4, 9, 14, m[14], m[15])
			var nm [16]uint32
			for i := 0; i < 16; i++ { nm[i] = m[perm[i]] }
			m = nm
		}
		for i := 0; i < 8; i++ { s[i] ^= s[i+8]; s[i+8] ^= cv[i] }
		return s
	}
	toWords := func(b []byte) [16]uint32 {
		var p [64]byte; copy(p[:], b)
		var w [16]uint32
		for i := 0; i < 16; i++ { w[i] = binary.LittleEndian.Uint32(p[i*4 : i*4+4]) }
		return w
	}
	pairWords := func(l, r [8]uint32) [16]uint32 {
		var w [16]uint32
		copy(w[:8], l[:]); copy(w[8:], r[:])
		return w
	}
	data := []byte(text)
	var stack [][8]uint32
	var counter uint64
	var rootCv [8]uint32; var rootBw [16]uint32; var rootLen, rootFlags uint32
	doChunk := func(chunk []byte, cnt uint64, isRoot bool) [8]uint32 {
		cv := iv
		nb := (len(chunk) + 63) / 64; if nb == 0 { nb = 1 }
		for bi := 0; bi < nb; bi++ {
			e := (bi + 1) * 64; if e > len(chunk) { e = len(chunk) }
			sl := chunk[bi*64 : e]
			var fl uint32
			if bi == 0 { fl |= 1 }
			if bi == nb-1 { fl |= 2 }
			bw := toWords(sl)
			if isRoot && bi == nb-1 { rootCv, rootBw, rootLen, rootFlags = cv, bw, uint32(len(sl)), fl|8; return cv }
			st := compress(cv, bw, cnt, uint32(len(sl)), fl)
			copy(cv[:], st[:8])
		}
		return cv
	}
	if len(data) <= 1024 {
		doChunk(data, 0, true)
	} else {
		for off := 0; off < len(data); {
			e := off + 1024; if e > len(data) { e = len(data) }
			last := e >= len(data)
			ch := data[off:e]; off = e
			if last {
				cv := doChunk(ch, counter, false)
				for len(stack) > 1 {
					left := stack[len(stack)-1]; stack = stack[:len(stack)-1]
					st := compress(iv, pairWords(left, cv), 0, 64, 4)
					copy(cv[:], st[:8])
				}
				left := stack[len(stack)-1]; stack = stack[:len(stack)-1]
				rootCv, rootBw, rootLen, rootFlags = iv, pairWords(left, cv), 64, 4|8
			} else {
				cv := doChunk(ch, counter, false)
				counter++
				t := counter
				for (t & 1) == 0 {
					left := stack[len(stack)-1]; stack = stack[:len(stack)-1]
					st := compress(iv, pairWords(left, cv), 0, 64, 4)
					copy(cv[:], st[:8])
					t >>= 1
				}
				stack = append(stack, cv)
			}
		}
	}
	st := compress(rootCv, rootBw, 0, rootLen, rootFlags)
	var out [32]byte
	for i := 0; i < 8; i++ { binary.LittleEndian.PutUint32(out[i*4:i*4+4], st[i]) }
	return hex.EncodeToString(out[:])
}
func Crc32(text string) int64 { return int64(crc32.ChecksumIEEE([]byte(text))) }

func DiffLines(left, right string) string {
	a := strings.Split(left, "\n"); b := strings.Split(right, "\n")
	n := len(a); if len(b) > n { n = len(b) }
	var out []string
	for i := 0; i < n; i++ {
		if i < len(a) && i < len(b) && a[i] == b[i] { out = append(out, "  "+a[i]) } else {
			if i < len(a) { out = append(out, "- "+a[i]) }
			if i < len(b) { out = append(out, "+ "+b[i]) }
		}
	}
	return strings.Join(out, "\n")
}

func FuzzyScore(query, candidate string) int64 {
	if query == "" { return 1 }
	q := []rune(strings.ToLower(query)); c := []rune(strings.ToLower(candidate))
	qi := 0; var score int64; var run int64
	for ci := 0; ci < len(c); ci++ {
		if qi < len(q) && c[ci] == q[qi] {
			score += 10 + run*6
			if ci == 0 { score += 15 }
			run++; qi++
		} else { run = 0 }
	}
	if qi == len(q) { return score - int64(len(c)-len(q)) }
	return -1
}

func FuzzyFilter(query string, candidates []string) []string {
	type item struct { c string; idx int; s int64 }
	var scored []item
	for i, c := range candidates {
		if s := FuzzyScore(query, c); s >= 0 { scored = append(scored, item{c, i, s}) }
	}
	sort.Slice(scored, func(i, j int) bool {
		if scored[i].s != scored[j].s { return scored[i].s > scored[j].s }
		return scored[i].idx < scored[j].idx
	})
	out := make([]string, len(scored))
	for i, it := range scored { out[i] = it.c }
	return out
}

func cborHead(out *[]byte, maj byte, n uint64) {
	hi := maj << 5
	switch {
	case n < 24: *out = append(*out, hi|byte(n))
	case n <= 0xff: *out = append(*out, hi|24, byte(n))
	case n <= 0xffff: *out = append(*out, hi|25, byte(n>>8), byte(n))
	case n <= 0xffffffff:
		var b [4]byte; binary.BigEndian.PutUint32(b[:], uint32(n))
		*out = append(*out, hi|26); *out = append(*out, b[:]...)
	default:
		var b [8]byte; binary.BigEndian.PutUint64(b[:], n)
		*out = append(*out, hi|27); *out = append(*out, b[:]...)
	}
}
func cborEnc(v any, out *[]byte) {
	switch x := v.(type) {
	case nil: *out = append(*out, 0xf6)
	case bool: if x { *out = append(*out, 0xf5) } else { *out = append(*out, 0xf4) }
	case float64:
		if math.Trunc(x) == x && x >= -2147483648 && x <= 4294967295 {
			n := int64(x)
			if n >= 0 { cborHead(out, 0, uint64(n)) } else { cborHead(out, 1, uint64(-1-n)) }
		} else {
			var b [8]byte; binary.BigEndian.PutUint64(b[:], math.Float64bits(x))
			*out = append(*out, 0xfb); *out = append(*out, b[:]...)
		}
	case string: cborHead(out, 3, uint64(len(x))); *out = append(*out, []byte(x)...)
	case []any: cborHead(out, 4, uint64(len(x))); for _, it := range x { cborEnc(it, out) }
	case map[string]any:
		ks := make([]string, 0, len(x)); for k := range x { ks = append(ks, k) }; sort.Strings(ks)
		cborHead(out, 5, uint64(len(ks)))
		for _, k := range ks { cborEnc(k, out); cborEnc(x[k], out) }
	}
}
func cborDec(b []byte, p *int) (any, error) {
	if *p >= len(b) { return nil, fmt.Errorf("eof") }
	h := b[*p]; *p++
	maj, ai := h>>5, h&31
	arg := func() (uint64, error) {
		switch {
		case ai < 24: return uint64(ai), nil
		case ai == 24: v := uint64(b[*p]); *p++; return v, nil
		case ai == 25: v := uint64(binary.BigEndian.Uint16(b[*p : *p+2])); *p += 2; return v, nil
		case ai == 26: v := uint64(binary.BigEndian.Uint32(b[*p : *p+4])); *p += 4; return v, nil
		case ai == 27: v := binary.BigEndian.Uint64(b[*p : *p+8]); *p += 8; return v, nil
		default: return 0, fmt.Errorf("bad ai")
		}
	}
	switch maj {
	case 0: v, e := arg(); return int64(v), e
	case 1: v, e := arg(); return -1 - int64(v), e
	case 2, 3: n, e := arg(); if e != nil { return nil, e }; s := string(b[*p : *p+int(n)]); *p += int(n); return s, nil
	case 4:
		n, e := arg(); if e != nil { return nil, e }
		arr := make([]any, 0, n); for i := uint64(0); i < n; i++ { it, e := cborDec(b, p); if e != nil { return nil, e }; arr = append(arr, it) }
		return arr, nil
	case 5:
		n, e := arg(); if e != nil { return nil, e }
		m := map[string]any{}; for i := uint64(0); i < n; i++ { k, e := cborDec(b, p); if e != nil { return nil, e }; v, e := cborDec(b, p); if e != nil { return nil, e }; m[fmt.Sprint(k)] = v }
		return m, nil
	case 6: _, _ = arg(); return cborDec(b, p)
	default:
		switch ai {
		case 20: return false, nil
		case 21: return true, nil
		case 22, 23: return nil, nil
		case 27: f := math.Float64frombits(binary.BigEndian.Uint64(b[*p : *p+8])); *p += 8; return f, nil
		default: return nil, fmt.Errorf("bad simple")
		}
	}
}
func CborEncode(js string) clarityrt.Result[string, string] {
	var v any; if err := json.Unmarshal([]byte(js), &v); err != nil { return clarityrt.Err[string, string](err.Error()) }
	var out []byte; cborEnc(v, &out)
	return clarityrt.Ok[string, string](base64.StdEncoding.EncodeToString(out))
}
func CborDecode(b64 string) clarityrt.Result[string, string] {
	raw, err := base64.StdEncoding.DecodeString(b64); if err != nil { return clarityrt.Err[string, string](err.Error()) }
	p := 0; v, err := cborDec(raw, &p); if err != nil { return clarityrt.Err[string, string](err.Error()) }
	b, _ := json.Marshal(v); return clarityrt.Ok[string, string](string(b))
}
func mpEnc(v any, out *[]byte) {
	switch x := v.(type) {
	case nil: *out = append(*out, 0xc0)
	case bool: if x { *out = append(*out, 0xc3) } else { *out = append(*out, 0xc2) }
	case float64:
		if math.Trunc(x) == x && x >= -2147483648 && x <= 2147483647 {
			n := int64(x)
			if n >= 0 && n <= 127 { *out = append(*out, byte(n)) } else if n >= -32 && n < 0 { *out = append(*out, byte(int8(n))) } else {
				var b [4]byte; binary.BigEndian.PutUint32(b[:], uint32(int32(n)))
				*out = append(*out, 0xd2); *out = append(*out, b[:]...)
			}
		} else {
			var b [8]byte; binary.BigEndian.PutUint64(b[:], math.Float64bits(x))
			*out = append(*out, 0xcb); *out = append(*out, b[:]...)
		}
	case string:
		if len(x) < 32 { *out = append(*out, byte(0xa0|len(x))) } else if len(x) <= 255 { *out = append(*out, 0xd9, byte(len(x))) } else {
			var b [2]byte; binary.BigEndian.PutUint16(b[:], uint16(len(x)))
			*out = append(*out, 0xda); *out = append(*out, b[:]...)
		}
		*out = append(*out, []byte(x)...)
	case []any:
		if len(x) < 16 { *out = append(*out, byte(0x90|len(x))) } else { var b [2]byte; binary.BigEndian.PutUint16(b[:], uint16(len(x))); *out = append(*out, 0xdc); *out = append(*out, b[:]...) }
		for _, it := range x { mpEnc(it, out) }
	case map[string]any:
		ks := make([]string, 0, len(x)); for k := range x { ks = append(ks, k) }; sort.Strings(ks)
		if len(ks) < 16 { *out = append(*out, byte(0x80|len(ks))) } else { var b [2]byte; binary.BigEndian.PutUint16(b[:], uint16(len(ks))); *out = append(*out, 0xde); *out = append(*out, b[:]...) }
		for _, k := range ks { mpEnc(k, out); mpEnc(x[k], out) }
	}
}
func mpDec(b []byte, p *int) (any, error) {
	if *p >= len(b) { return nil, fmt.Errorf("eof") }
	t := b[*p]; *p++
	switch {
	case t <= 0x7f: return int64(t), nil
	case t >= 0xe0: return int64(int8(t)), nil
	case t == 0xc0: return nil, nil
	case t == 0xc2: return false, nil
	case t == 0xc3: return true, nil
	case t == 0xcb: f := math.Float64frombits(binary.BigEndian.Uint64(b[*p : *p+8])); *p += 8; return f, nil
	case t == 0xd0: v := int64(int8(b[*p])); *p++; return v, nil
	case t == 0xd1: v := int64(int16(binary.BigEndian.Uint16(b[*p : *p+2]))); *p += 2; return v, nil
	case t == 0xd2: v := int64(int32(binary.BigEndian.Uint32(b[*p : *p+4]))); *p += 4; return v, nil
	case t == 0xd3: v := int64(binary.BigEndian.Uint64(b[*p : *p+8])); *p += 8; return v, nil
	case t >= 0xa0 && t <= 0xbf: n := int(t & 31); s := string(b[*p : *p+n]); *p += n; return s, nil
	case t == 0xd9: n := int(b[*p]); *p++; s := string(b[*p : *p+n]); *p += n; return s, nil
	case t == 0xda: n := int(binary.BigEndian.Uint16(b[*p : *p+2])); *p += 2; s := string(b[*p : *p+n]); *p += n; return s, nil
	case (t >= 0x90 && t <= 0x9f) || t == 0xdc:
		n := int(t & 15); if t == 0xdc { n = int(binary.BigEndian.Uint16(b[*p : *p+2])); *p += 2 }
		arr := make([]any, 0, n); for i := 0; i < n; i++ { it, e := mpDec(b, p); if e != nil { return nil, e }; arr = append(arr, it) }
		return arr, nil
	case (t >= 0x80 && t <= 0x8f) || t == 0xde:
		n := int(t & 15); if t == 0xde { n = int(binary.BigEndian.Uint16(b[*p : *p+2])); *p += 2 }
		m := map[string]any{}; for i := 0; i < n; i++ { k, e := mpDec(b, p); if e != nil { return nil, e }; v, e := mpDec(b, p); if e != nil { return nil, e }; m[fmt.Sprint(k)] = v }
		return m, nil
	default: return nil, fmt.Errorf("bad tag %x", t)
	}
}
func MsgpackEncode(js string) clarityrt.Result[string, string] {
	var v any; if err := json.Unmarshal([]byte(js), &v); err != nil { return clarityrt.Err[string, string](err.Error()) }
	var out []byte; mpEnc(v, &out)
	return clarityrt.Ok[string, string](base64.StdEncoding.EncodeToString(out))
}
func MsgpackDecode(b64 string) clarityrt.Result[string, string] {
	raw, err := base64.StdEncoding.DecodeString(b64); if err != nil { return clarityrt.Err[string, string](err.Error()) }
	p := 0; v, err := mpDec(raw, &p); if err != nil { return clarityrt.Err[string, string](err.Error()) }
	b, _ := json.Marshal(v); return clarityrt.Ok[string, string](string(b))
}
func escHtml(s string) string {
	r := strings.NewReplacer("&", "&amp;", "<", "&lt;", ">", "&gt;", `"`, "&quot;")
	return r.Replace(s)
}
func inlineMd(s string) string {
	rs := []rune(s); n := len(rs); var out strings.Builder
	for i := 0; i < n; {
		if rs[i] == '`' {
			if j := strings.IndexRune(string(rs[i+1:]), '`'); j >= 0 {
				out.WriteString("<code>" + escHtml(string(rs[i+1:i+1+j])) + "</code>"); i += j + 2; continue
			}
		}
		if i+1 < n && rs[i] == '*' && rs[i+1] == '*' {
			if j := strings.Index(string(rs[i+2:]), "**"); j >= 0 {
				out.WriteString("<strong>" + inlineMd(string(rs[i+2:i+2+j])) + "</strong>"); i += j + 4; continue
			}
		}
		if rs[i] == '*' {
			if j := strings.IndexRune(string(rs[i+1:]), '*'); j >= 0 {
				out.WriteString("<em>" + inlineMd(string(rs[i+1:i+1+j])) + "</em>"); i += j + 2; continue
			}
		}
		out.WriteString(escHtml(string(rs[i]))); i++
	}
	return out.String()
}
func MarkdownToHtml(input string) string {
	var out []string; inCode, inUl := false, false; lang := ""; var code []string
	for _, line := range strings.Split(input, "\n") {
		t := strings.TrimSpace(line)
		if strings.HasPrefix(t, "```") {
			if inUl { out = append(out, "</ul>"); inUl = false }
			if !inCode { inCode = true; lang = strings.TrimSpace(t[3:]); code = nil } else {
				inCode = false; cls := ""; if lang != "" { cls = fmt.Sprintf(` class="language-%s"`, escHtml(lang)) }
				out = append(out, fmt.Sprintf("<pre><code%s>%s</code></pre>", cls, escHtml(strings.Join(code, "\n"))))
			}
			continue
		}
		if inCode { code = append(code, line); continue }
		if t == "" { if inUl { out = append(out, "</ul>"); inUl = false }; continue }
		if strings.HasPrefix(t, "- ") || strings.HasPrefix(t, "* ") {
			if !inUl { out = append(out, "<ul>"); inUl = true }
			out = append(out, "<li>"+inlineMd(t[2:])+"</li>"); continue
		}
		if inUl { out = append(out, "</ul>"); inUl = false }
		if t == "---" || t == "***" { out = append(out, "<hr/>"); continue }
		if strings.HasPrefix(t, "> ") { out = append(out, "<blockquote>"+inlineMd(t[2:])+"</blockquote>"); continue }
		h := 0; for h < len(t) && h < 6 && t[h] == '#' { h++ }
		if h > 0 && h < len(t) && t[h] == ' ' { out = append(out, fmt.Sprintf("<h%d>%s</h%d>", h, inlineMd(t[h+1:]), h)); continue }
		out = append(out, "<p>"+inlineMd(t)+"</p>")
	}
	if inUl { out = append(out, "</ul>") }
	return strings.Join(out, "\n")
}
func HighlightCode(lang, code string) string {
	kws := map[string]bool{"from": true, "use": true, "public": true, "pure": true, "function": true, "returns": true, "let": true, "mutable": true, "set": true, "if": true, "else": true, "while": true, "for": true, "each": true, "in": true, "match": true, "when": true, "return": true, "record": true, "choice": true, "derives": true, "race": true, "test": true, "true": true, "false": true, "func": true, "fn": true, "SELECT": true, "FROM": true, "WHERE": true}
	var out strings.Builder; rs := []rune(code); n := len(rs)
	for i := 0; i < n; {
		if i+1 < n && rs[i] == '/' && rs[i+1] == '/' {
			s := i; for i < n && rs[i] != '\n' { i++ }
			out.WriteString(`<span class="hl-cmt">` + escHtml(string(rs[s:i])) + `</span>`); continue
		}
		if rs[i] == '"' {
			s := i; i++; for i < n && rs[i] != '"' { if rs[i] == '\\' && i+1 < n { i += 2 } else { i++ } }; if i < n { i++ }
			out.WriteString(`<span class="hl-str">` + escHtml(string(rs[s:i])) + `</span>`); continue
		}
		if rs[i] >= '0' && rs[i] <= '9' {
			s := i; for i < n && ((rs[i] >= '0' && rs[i] <= '9') || rs[i] == '.') { i++ }
			out.WriteString(`<span class="hl-num">` + escHtml(string(rs[s:i])) + `</span>`); continue
		}
		if (rs[i] >= 'a' && rs[i] <= 'z') || (rs[i] >= 'A' && rs[i] <= 'Z') || rs[i] == '_' {
			s := i; for i < n && ((rs[i] >= 'a' && rs[i] <= 'z') || (rs[i] >= 'A' && rs[i] <= 'Z') || (rs[i] >= '0' && rs[i] <= '9') || rs[i] == '_') { i++ }
			w := string(rs[s:i]); check := w; if strings.EqualFold(lang, "sql") { check = strings.ToUpper(w) }
			if kws[check] { out.WriteString(`<span class="hl-kw">` + escHtml(w) + `</span>`) } else if w[0] >= 'A' && w[0] <= 'Z' { out.WriteString(`<span class="hl-ty">` + escHtml(w) + `</span>`) } else { out.WriteString(escHtml(w)) }
			continue
		}
		out.WriteString(escHtml(string(rs[i]))); i++
	}
	return out.String()
}
"##
        }
        "clarity:kv" => {
            r#"package __PKG__

import (
	"encoding/json"
	"os"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
	__RT__
)

type kvEntry struct { V string `json:"v"`; Exp int64 `json:"exp"` }
type kvStore struct { M map[string]kvEntry; Path string }

var (
	kvMu     sync.Mutex
	nextKvId int64 = 1
	kvMap          = map[int64]*kvStore{}
)

func saveKv(s *kvStore) {
	if s.Path == "" { return }
	b, _ := json.Marshal(s.M)
	_ = os.WriteFile(s.Path, b, 0o600)
}
func OpenMemory() int64 {
	kvMu.Lock(); defer kvMu.Unlock()
	id := nextKvId; nextKvId++
	kvMap[id] = &kvStore{M: map[string]kvEntry{}}
	return id
}
func OpenFile(path string) clarityrt.Result[int64, string] {
	kvMu.Lock(); defer kvMu.Unlock()
	m := map[string]kvEntry{}
	if b, err := os.ReadFile(path); err == nil { _ = json.Unmarshal(b, &m) }
	id := nextKvId; nextKvId++
	kvMap[id] = &kvStore{M: m, Path: path}
	return clarityrt.Ok[int64, string](id)
}
func Set(handle int64, key, value string) bool { return SetEx(handle, key, value, 0) }
func Put(handle int64, key, value string) bool { return SetEx(handle, key, value, 0) }
func SetEx(handle int64, key, value string, ttlMs int64) bool {
	kvMu.Lock(); defer kvMu.Unlock()
	s, ok := kvMap[handle]; if !ok { return false }
	var exp int64
	if ttlMs > 0 { exp = time.Now().UnixMilli() + ttlMs }
	s.M[key] = kvEntry{V: value, Exp: exp}; saveKv(s); return true
}
func Get(handle int64, key string) clarityrt.Option[string] {
	kvMu.Lock(); defer kvMu.Unlock()
	s, ok := kvMap[handle]; if !ok { return clarityrt.None[string]() }
	e, ok := s.M[key]; if !ok { return clarityrt.None[string]() }
	if e.Exp > 0 && e.Exp <= time.Now().UnixMilli() { delete(s.M, key); return clarityrt.None[string]() }
	return clarityrt.Some(e.V)
}
func Delete(handle int64, key string) bool {
	kvMu.Lock(); defer kvMu.Unlock()
	s, ok := kvMap[handle]; if !ok { return false }
	_, exists := s.M[key]; delete(s.M, key); saveKv(s); return exists
}
func Incr(handle int64, key string, delta int64) int64 {
	kvMu.Lock(); defer kvMu.Unlock()
	s, ok := kvMap[handle]; if !ok { return 0 }
	cur, _ := strconv.ParseInt(s.M[key].V, 10, 64)
	next := cur + delta
	s.M[key] = kvEntry{V: strconv.FormatInt(next, 10)}; saveKv(s); return next
}
func PrefixScan(handle int64, prefix string) []string {
	kvMu.Lock(); defer kvMu.Unlock()
	s, ok := kvMap[handle]; if !ok { return []string{} }
	out := []string{}
	for k := range s.M { if strings.HasPrefix(k, prefix) { out = append(out, k) } }
	sort.Strings(out)
	return out
}
func Close(handle int64) bool {
	kvMu.Lock(); defer kvMu.Unlock()
	s, ok := kvMap[handle]; if !ok { return false }
	saveKv(s); delete(kvMap, handle); return true
}
"#
        }
        "clarity:media" => {
            r##"package __PKG__

import (
	"bytes"
	"encoding/base64"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"image"
	"image/color"
	"image/png"
	"math"
	"strconv"
	"strings"
	"sync"
	__RT__
)

type imgCanvas struct { img *image.RGBA; bg string; shapes []string }

var (
	imgMu     sync.Mutex
	nextImgId int64 = 1
	imgMap          = map[int64]*imgCanvas{}
)

func parseHex(hex string) color.RGBA {
	s := strings.TrimPrefix(strings.TrimSpace(hex), "#")
	if len(s) == 6 {
		r, _ := strconv.ParseUint(s[0:2], 16, 8)
		g, _ := strconv.ParseUint(s[2:4], 16, 8)
		b, _ := strconv.ParseUint(s[4:6], 16, 8)
		return color.RGBA{uint8(r), uint8(g), uint8(b), 255}
	}
	return color.RGBA{24, 24, 27, 255}
}

func ImageCreate(width, height int64, bgHex string) int64 {
	w := int(width); h := int(height)
	if w < 1 { w = 1 }; if h < 1 { h = 1 }
	img := image.NewRGBA(image.Rect(0, 0, w, h))
	bg := parseHex(bgHex)
	for y := 0; y < h; y++ { for x := 0; x < w; x++ { img.SetRGBA(x, y, bg) } }
	imgMu.Lock(); defer imgMu.Unlock()
	id := nextImgId; nextImgId++
	imgMap[id] = &imgCanvas{img: img, bg: bgHex}
	return id
}
func ImageFillRect(handle, x, y, w, h int64, hex string) bool {
	imgMu.Lock(); defer imgMu.Unlock()
	c, ok := imgMap[handle]; if !ok { return false }
	col := parseHex(hex); b := c.img.Bounds()
	for py := int(y); py < int(y+h); py++ {
		for px := int(x); px < int(x+w); px++ {
			if px >= 0 && py >= 0 && px < b.Dx() && py < b.Dy() { c.img.SetRGBA(px, py, col) }
		}
	}
	c.shapes = append(c.shapes, fmt.Sprintf(`<rect x="%d" y="%d" width="%d" height="%d" fill="%s" />`, x, y, w, h, hex))
	return true
}
func ImageDrawLine(handle, x0, y0, x1, y1 int64, hex string) bool {
	imgMu.Lock(); defer imgMu.Unlock()
	c, ok := imgMap[handle]; if !ok { return false }
	c.shapes = append(c.shapes, fmt.Sprintf(`<line x1="%d" y1="%d" x2="%d" y2="%d" stroke="%s" />`, x0, y0, x1, y1, hex))
	return true
}
func ImageFillCircle(handle, cx, cy, r int64, hex string) bool {
	imgMu.Lock(); defer imgMu.Unlock()
	c, ok := imgMap[handle]; if !ok { return false }
	col := parseHex(hex); b := c.img.Bounds()
	for dy := -r; dy <= r; dy++ {
		for dx := -r; dx <= r; dx++ {
			if dx*dx+dy*dy <= r*r {
				px := int(cx + dx); py := int(cy + dy)
				if px >= 0 && py >= 0 && px < b.Dx() && py < b.Dy() { c.img.SetRGBA(px, py, col) }
			}
		}
	}
	c.shapes = append(c.shapes, fmt.Sprintf(`<circle cx="%d" cy="%d" r="%d" fill="%s" />`, cx, cy, r, hex))
	return true
}
func ImageDrawText(handle, x, y int64, text, hex string, scale int64) bool {
	imgMu.Lock(); defer imgMu.Unlock()
	c, ok := imgMap[handle]; if !ok { return false }
	c.shapes = append(c.shapes, fmt.Sprintf(`<text x="%d" y="%d" fill="%s">%s</text>`, x, y+7*scale, hex, text))
	return true
}
func ImageEncodePng(handle int64) clarityrt.Result[string, string] {
	imgMu.Lock(); c, ok := imgMap[handle]; imgMu.Unlock()
	if !ok { return clarityrt.Err[string, string]("unknown image") }
	var buf bytes.Buffer
	if err := png.Encode(&buf, c.img); err != nil { return clarityrt.Err[string, string](err.Error()) }
	return clarityrt.Ok[string, string](base64.StdEncoding.EncodeToString(buf.Bytes()))
}
func ImageEncodeSvg(handle int64) clarityrt.Result[string, string] {
	imgMu.Lock(); c, ok := imgMap[handle]; imgMu.Unlock()
	if !ok { return clarityrt.Err[string, string]("unknown image") }
	b := c.img.Bounds()
	return clarityrt.Ok[string, string](fmt.Sprintf(`<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d"><rect width="100%%" height="100%%" fill="%s" />%s</svg>`, b.Dx(), b.Dy(), c.bg, strings.Join(c.shapes, "")))
}
func ImageClose(handle int64) bool {
	imgMu.Lock(); defer imgMu.Unlock()
	_, ok := imgMap[handle]; delete(imgMap, handle); return ok
}
func synthWav(freqHz float64, durationMs, sampleRate int64, square bool) string {
	sr := uint32(sampleRate); if sr < 8000 { sr = 8000 }
	n := int((uint64(sr) * uint64(durationMs)) / 1000); if n < 1 { n = 1 }
	dataLen := uint32(n * 2)
	var buf bytes.Buffer
	buf.WriteString("RIFF"); _ = binary.Write(&buf, binary.LittleEndian, uint32(36+dataLen))
	buf.WriteString("WAVEfmt "); _ = binary.Write(&buf, binary.LittleEndian, uint32(16))
	_ = binary.Write(&buf, binary.LittleEndian, uint16(1)); _ = binary.Write(&buf, binary.LittleEndian, uint16(1))
	_ = binary.Write(&buf, binary.LittleEndian, sr); _ = binary.Write(&buf, binary.LittleEndian, sr*2)
	_ = binary.Write(&buf, binary.LittleEndian, uint16(2)); _ = binary.Write(&buf, binary.LittleEndian, uint16(16))
	buf.WriteString("data"); _ = binary.Write(&buf, binary.LittleEndian, dataLen)
	for i := 0; i < n; i++ {
		ph := math.Sin(2.0 * math.Pi * freqHz * (float64(i) / float64(sr)))
		if square { if ph >= 0 { ph = 1 } else { ph = -1 } }
		_ = binary.Write(&buf, binary.LittleEndian, int16(ph*16383.0))
	}
	return base64.StdEncoding.EncodeToString(buf.Bytes())
}
func AudioSineWav(freqHz float64, durationMs, sampleRate int64) string { return synthWav(freqHz, durationMs, sampleRate, false) }
func AudioSquareWav(freqHz float64, durationMs, sampleRate int64) string { return synthWav(freqHz, durationMs, sampleRate, true) }
func RgbToHex(r, g, b int64) string {
	cl := func(v int64) int64 { if v < 0 { return 0 }; if v > 255 { return 255 }; return v }
	return fmt.Sprintf("#%02x%02x%02x", cl(r), cl(g), cl(b))
}
func HexToRgb(hex string) string {
	c := parseHex(hex)
	b, _ := json.Marshal(map[string]int{"r": int(c.R), "g": int(c.G), "b": int(c.B), "a": int(c.A)})
	return string(b)
}
func HslToHex(h, s, l float64) string {
	hn := math.Mod(math.Mod(h, 360)+360, 360)
	c := (1 - math.Abs(2*l-1)) * s
	x := c * (1 - math.Abs(math.Mod(hn/60, 2)-1))
	m := l - c/2
	var r, g, b float64
	switch {
	case hn < 60: r, g = c, x
	case hn < 120: r, g = x, c
	case hn < 180: g, b = c, x
	case hn < 240: g, b = x, c
	case hn < 300: r, b = x, c
	default: r, b = c, x
	}
	return RgbToHex(int64(math.Round((r+m)*255)), int64(math.Round((g+m)*255)), int64(math.Round((b+m)*255)))
}
func BlendHex(a, b string, t float64) string {
	ca := parseHex(a); cb := parseHex(b)
	if t < 0 { t = 0 }; if t > 1 { t = 1 }
	lerp := func(u, v uint8) int64 { return int64(math.Round(float64(u)*(1-t) + float64(v)*t)) }
	return RgbToHex(lerp(ca.R, cb.R), lerp(ca.G, cb.G), lerp(ca.B, cb.B))
}
func ContrastRatio(a, b string) float64 {
	lum := func(hex string) float64 {
		c := parseHex(hex)
		lin := func(u uint8) float64 { v := float64(u) / 255.0; if v <= 0.03928 { return v / 12.92 }; return math.Pow((v+0.055)/1.055, 2.4) }
		return 0.2126*lin(c.R) + 0.7152*lin(c.G) + 0.0722*lin(c.B)
	}
	la := lum(a); lb := lum(b)
	if lb > la { la, lb = lb, la }
	return (la + 0.05) / (lb + 0.05)
}
func Sin(x float64) float64 { return math.Sin(x) }
func Cos(x float64) float64 { return math.Cos(x) }
func Tan(x float64) float64 { return math.Tan(x) }
func Sqrt(x float64) float64 { return math.Sqrt(x) }
func Pow(x, y float64) float64 { return math.Pow(x, y) }
func Ln(x float64) float64 { return math.Log(x) }
func Exp(x float64) float64 { return math.Exp(x) }
"##
        }
        "clarity:telemetry" => {
            r##"package __PKG__

import (
	"encoding/json"
	"fmt"
	"sort"
	"strings"
	"sync"
	"time"
)

var (
	telMu      sync.Mutex
	nextSpanId int64 = 1
	spans            = []map[string]any{}
	counters         = map[string]float64{}
	gauges           = map[string]float64{}
	histograms       = map[string][]float64{}
)

func SpanStart(name string, parentId int64, attrsJson string) int64 {
	telMu.Lock(); defer telMu.Unlock()
	id := nextSpanId; nextSpanId++
	var attrs any = map[string]any{}
	_ = json.Unmarshal([]byte(attrsJson), &attrs)
	spans = append(spans, map[string]any{"id": id, "parentId": parentId, "name": name, "startMs": time.Now().UnixMilli(), "status": "running", "attributes": attrs})
	return id
}
func SpanEnd(spanId int64, status string) bool {
	telMu.Lock(); defer telMu.Unlock()
	for _, s := range spans {
		if s["id"] == spanId {
			end := time.Now().UnixMilli()
			s["endMs"] = end
			s["durationMs"] = end - s["startMs"].(int64)
			s["status"] = status
			return true
		}
	}
	return false
}
func SpansExportJson() string {
	telMu.Lock(); defer telMu.Unlock()
	b, _ := json.Marshal(spans)
	return string(b)
}
func CounterInc(name string, delta float64) float64 {
	telMu.Lock(); defer telMu.Unlock()
	counters[name] += delta; return counters[name]
}
func GaugeSet(name string, value float64) float64 {
	telMu.Lock(); defer telMu.Unlock()
	gauges[name] = value; return value
}
func HistogramObserve(name string, value float64) int64 {
	telMu.Lock(); defer telMu.Unlock()
	histograms[name] = append(histograms[name], value)
	return int64(len(histograms[name]))
}
func ExportPrometheus() string {
	telMu.Lock(); defer telMu.Unlock()
	var out strings.Builder
	ck := make([]string, 0, len(counters)); for k := range counters { ck = append(ck, k) }; sort.Strings(ck)
	for _, k := range ck { out.WriteString(fmt.Sprintf("# TYPE %s counter\n%s %g\n", k, k, counters[k])) }
	gk := make([]string, 0, len(gauges)); for k := range gauges { gk = append(gk, k) }; sort.Strings(gk)
	for _, k := range gk { out.WriteString(fmt.Sprintf("# TYPE %s gauge\n%s %g\n", k, k, gauges[k])) }
	hk := make([]string, 0, len(histograms)); for k := range histograms { hk = append(hk, k) }; sort.Strings(hk)
	for _, k := range hk {
		vs := histograms[k]
		out.WriteString(fmt.Sprintf("# TYPE %s histogram\n", k))
		var sum float64
		for _, v := range vs { sum += v }
		for _, b := range []float64{1, 5, 10, 50, 100, 500} {
			cnt := 0; for _, v := range vs { if v <= b { cnt++ } }
			out.WriteString(fmt.Sprintf("%s_bucket{le=\"%g\"} %d\n", k, b, cnt))
		}
		out.WriteString(fmt.Sprintf("%s_bucket{le=\"+Inf\"} %d\n%s_sum %g\n%s_count %d\n", k, len(vs), k, sum, k, len(vs)))
	}
	return out.String()
}
func Reset() bool {
	telMu.Lock(); defer telMu.Unlock()
	spans = nil; counters = map[string]float64{}; gauges = map[string]float64{}; histograms = map[string][]float64{}
	return true
}
"##
        }
        "clarity:pg" => {
            r##"package __PKG__

import (
	__RT__
	"bytes"
	"crypto/hmac"
	"crypto/rand"
	"crypto/sha256"
	"encoding/base64"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

type connection struct {
	net.Conn
	mu sync.Mutex
}

var (
	pgMu     sync.Mutex
	nextPgId int64 = 1
	pgMap          = map[int64]*connection{}
)

func EncodeStartup(user, database string) string {
	var p bytes.Buffer
	_ = binary.Write(&p, binary.BigEndian, uint32(196608))
	p.WriteString("user\x00" + user + "\x00database\x00" + database + "\x00\x00")
	var f bytes.Buffer
	_ = binary.Write(&f, binary.BigEndian, uint32(p.Len()+4))
	f.Write(p.Bytes())
	return base64.StdEncoding.EncodeToString(f.Bytes())
}
func EncodeQuery(sql string) string {
	var f bytes.Buffer
	f.WriteByte('Q')
	_ = binary.Write(&f, binary.BigEndian, uint32(len(sql)+5))
	f.WriteString(sql)
	f.WriteByte(0)
	return base64.StdEncoding.EncodeToString(f.Bytes())
}
func pgWriteMsg(c net.Conn, tag byte, body []byte) error {
	var b bytes.Buffer
	b.WriteByte(tag)
	_ = binary.Write(&b, binary.BigEndian, uint32(len(body)+4))
	b.Write(body)
	_, err := c.Write(b.Bytes())
	return err
}
func pgReadMsg(c net.Conn) (byte, []byte, error) {
	var h [5]byte
	if _, err := io.ReadFull(c, h[:]); err != nil {
		return 0, nil, err
	}
	n := int(binary.BigEndian.Uint32(h[1:5])) - 4
	if n < 0 || n > 64<<20 {
		return 0, nil, fmt.Errorf("bad pg frame")
	}
	body := make([]byte, n)
	if n > 0 {
		if _, err := io.ReadFull(c, body); err != nil {
			return 0, nil, err
		}
	}
	return h[0], body, nil
}
func Connect(host string, port int64, user, database, password string) clarityrt.Result[int64, string] {
	c, err := net.DialTimeout("tcp", fmt.Sprintf("%s:%d", host, port), 5*time.Second)
	if err != nil {
		return clarityrt.Err[int64, string](err.Error())
	}
	sb, _ := base64.StdEncoding.DecodeString(EncodeStartup(user, database))
	if _, err := c.Write(sb); err != nil {
		_ = c.Close()
		return clarityrt.Err[int64, string](err.Error())
	}
	c.SetDeadline(time.Now().Add(15 * time.Second))
	if e := login(c, user, password); e != nil {
		c.Close()
		return clarityrt.Err[int64, string](e.Error())
	}
	c.SetDeadline(time.Time{})
	pgMu.Lock()
	id := nextPgId
	nextPgId++
	pgMap[id] = &connection{Conn: c}
	pgMu.Unlock()
	return clarityrt.Ok[int64, string](id)
}
func pgSimple(handle int64, query string) ([]map[string]any, int64, error) {
	pgMu.Lock()
	c, ok := pgMap[handle]
	pgMu.Unlock()
	if !ok {
		return nil, 0, fmt.Errorf("invalid pg handle")
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	c.SetDeadline(time.Now().Add(15 * time.Second))
	if strings.ContainsRune(query, 0) {
		return nil, 0, fmt.Errorf("invalid query")
	}
	qb, _ := base64.StdEncoding.DecodeString(EncodeQuery(query))
	if _, err := c.Write(qb); err != nil {
		return nil, 0, err
	}
	var cols []string
	var oids []uint32
	var rows []map[string]any
	var aff int64
	var qerr error
	for {
		tag, body, err := pgReadMsg(c)
		if err != nil {
			return nil, 0, err
		}
		switch tag {
		case 'T':
			if len(body) < 2 {
				return nil, 0, fmt.Errorf("short row")
			}
			ncols := int(binary.BigEndian.Uint16(body[:2]))
			p := 2
			cols = nil
			oids = nil
			for i := 0; i < ncols && p < len(body); i++ {
				z := bytes.IndexByte(body[p:], 0)
				if z < 0 {
					break
				}
				cols = append(cols, string(body[p:p+z]))
				p += z + 1
				var oid uint32 = 25
				if p+10 <= len(body) {
					oid = binary.BigEndian.Uint32(body[p+6 : p+10])
				}
				oids = append(oids, oid)
				p += 18
			}
		case 'D':
			if len(body) < 2 {
				return nil, 0, fmt.Errorf("short row")
			}
			ncols := int(binary.BigEndian.Uint16(body[:2]))
			p := 2
			row := map[string]any{}
			for i := 0; i < ncols && p+4 <= len(body); i++ {
				fl := int(int32(binary.BigEndian.Uint32(body[p : p+4])))
				p += 4
				k := fmt.Sprintf("col%d", i)
				if i < len(cols) {
					k = cols[i]
				}
				if fl < 0 {
					row[k] = nil
				} else {
					if fl > len(body)-p {
						return nil, 0, fmt.Errorf("short field")
					}
					s := string(body[p : p+fl])
					p += fl
					if i < len(oids) && (oids[i] == 20 || oids[i] == 21 || oids[i] == 23) {
						if n, err := strconv.ParseInt(s, 10, 64); err == nil {
							row[k] = n
							continue
						}
					}
					if i < len(oids) {
						switch oids[i] {
						case 16:
							row[k] = s == "t"
							continue
						case 700, 701, 1700:
							if f, e := strconv.ParseFloat(s, 64); e == nil {
								row[k] = f
								continue
							}
						}
					}
					row[k] = s
				}
			}
			rows = append(rows, row)
		case 'C':
			fs := strings.Fields(strings.TrimRight(string(body), "\x00"))
			if len(fs) > 0 {
				if n, err := strconv.ParseInt(fs[len(fs)-1], 10, 64); err == nil {
					aff = n
				}
			}
		case 'E':
			qerr = fmt.Errorf("pg error: %s", string(body))
		case 'Z':
			return rows, aff, qerr
		}
	}
}
func QueryJson(handle int64, sql string) clarityrt.Result[string, string] {
	rows, _, err := pgSimple(handle, sql)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	if rows == nil {
		rows = []map[string]any{}
	}
	b, _ := json.Marshal(rows)
	return clarityrt.Ok[string, string](string(b))
}
func Exec(handle int64, sql string) clarityrt.Result[int64, string] {
	_, aff, err := pgSimple(handle, sql)
	if err != nil {
		return clarityrt.Err[int64, string](err.Error())
	}
	return clarityrt.Ok[int64, string](aff)
}
func Close(handle int64) bool {
	pgMu.Lock()
	c, ok := pgMap[handle]
	delete(pgMap, handle)
	pgMu.Unlock()
	if !ok {
		return false
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	_ = pgWriteMsg(c, 'X', nil)
	_ = c.Close()
	return true
}
func mac(key []byte, s string) []byte {
	h := hmac.New(sha256.New, key)
	h.Write([]byte(s))
	return h.Sum(nil)
}
func derive(password, salt string, iterations int64) []byte {
	key := []byte(password)
	u := mac(key, salt+"\x00\x00\x00\x01")
	result := bytes.Clone(u)
	for i := int64(1); i < iterations; i++ {
		u = mac(key, string(u))
		for j, b := range u {
			result[j] ^= b
		}
	}
	return result
}
func Pbkdf2Sha256(password, salt string, iterations int64) string {
	return fmt.Sprintf("%x", derive(password, salt, iterations))
}
func nonce() string {
	var buf [18]byte
	rand.Read(buf[:])
	return base64.StdEncoding.EncodeToString(buf[:])
}
func proofs(password, salt string, n int64, auth string) (string, string, error) {
	raw, e := base64.StdEncoding.DecodeString(salt)
	if e != nil || n < 1 || n > 1000000 {
		return "", "", fmt.Errorf("invalid SCRAM parameters")
	}
	key := derive(password, string(raw), n)
	client := mac(key, "Client Key")
	stored := sha256.Sum256(client)
	signature := mac(stored[:], auth)
	for i, b := range signature {
		client[i] ^= b
	}
	return base64.StdEncoding.EncodeToString(client), "v=" + base64.StdEncoding.EncodeToString(mac(mac(key, "Server Key"), auth)), nil
}
func i32(n int) []byte { return binary.BigEndian.AppendUint32(nil, uint32(n)) }
func login(c net.Conn, user, password string) error {
	random := nonce()
	first := "n=" + strings.NewReplacer("=", "=3D", ",", "=2C").Replace(user) + ",r=" + random
	state, expected := "start", ""
	for {
		tag, b, e := pgReadMsg(c)
		if e != nil {
			return e
		}
		if tag == 'E' {
			return fmt.Errorf("pg: %s", b)
		}
		if tag == 'Z' && state == "ok" {
			return nil
		}
		if tag != 'R' && tag != 'Z' {
			continue
		}
		if len(b) < 4 {
			return fmt.Errorf("invalid authentication")
		}
		code, text := binary.BigEndian.Uint32(b), string(b[4:])
		switch {
		case code == 0 && (state == "start" || state == "plain" || state == "verified"):
			state = "ok"
		case code == 3 && state == "start":
			e = pgWriteMsg(c, 'p', []byte(password+"\x00"))
			state = "plain"
		case code == 10 && state == "start" && strings.Contains("\x00"+text, "\x00SCRAM-SHA-256\x00"):
			initial := "n,," + first
			body := append([]byte("SCRAM-SHA-256\x00"), i32(len(initial))...)
			e = pgWriteMsg(c, 'p', append(body, initial...))
			state = "challenge"
		case code == 11 && state == "challenge":
			fields := strings.Split(text, ",")
			if len(fields) != 3 || !strings.HasPrefix(fields[0], "r="+random) || len(fields[0]) <= len(random)+2 || !strings.HasPrefix(fields[1], "s=") || !strings.HasPrefix(fields[2], "i=") {
				return fmt.Errorf("invalid challenge")
			}
			n, _ := strconv.ParseInt(fields[2][2:], 10, 64)
			last := "c=biws," + fields[0]
			proof, server, err := proofs(password, fields[1][2:], n, first+","+text+","+last)
			if err != nil {
				return err
			}
			expected = server
			state = "proof"
			e = pgWriteMsg(c, 'p', []byte(last+",p="+proof))
		case code == 12 && state == "proof" && hmac.Equal([]byte(text), []byte(expected)):
			state = "verified"
		default:
			return fmt.Errorf("unexpected authentication response")
		}
		if e != nil {
			return e
		}
	}
}
func authenticate(c net.Conn, password string) bool {
	if pgWriteMsg(c, 'R', append(i32(10), "SCRAM-SHA-256\x00\x00"...)) != nil {
		return false
	}
	tag, b, e := pgReadMsg(c)
	if e != nil || tag != 'p' || len(b) < 21 || string(b[:14]) != "SCRAM-SHA-256\x00" || int(binary.BigEndian.Uint32(b[14:])) != len(b)-18 || string(b[18:21]) != "n,," {
		return false
	}
	first := string(b[21:])
	user, r, ok := strings.Cut(first, ",r=")
	if !ok || !strings.HasPrefix(user, "n=") || r == "" || strings.ContainsAny(r, ",\x00") {
		return false
	}
	combined, salt := r+nonce(), nonce()
	challenge := "r=" + combined + ",s=" + salt + ",i=4096"
	if pgWriteMsg(c, 'R', append(i32(11), challenge...)) != nil {
		return false
	}
	tag, b, e = pgReadMsg(c)
	last, received, ok := strings.Cut(string(b), ",p=")
	if e != nil || tag != 'p' || !ok || last != "c=biws,r="+combined {
		return false
	}
	proof, server, e := proofs(password, salt, 4096, first+","+challenge+","+last)
	if e != nil || !hmac.Equal([]byte(received), []byte(proof)) {
		return false
	}
	return pgWriteMsg(c, 'R', append(i32(12), server...)) == nil
}

type sqlBridge interface {
	QueryJson(int64, string) clarityrt.Result[string, string]
	Exec(int64, string) clarityrt.Result[int64, string]
}

func execute(c net.Conn, h int64, q string) error {
	db, ok := clarityrt.SQLBridge().(sqlBridge)
	if !ok {
		return fmt.Errorf("SQL bridge unavailable")
	}
	fields := strings.Fields(q)
	if len(fields) == 0 {
		return pgWriteMsg(c, 'I', nil)
	}
	cmd := strings.ToUpper(fields[0])
	if cmd != "SELECT" && cmd != "EXPLAIN" {
		r := db.Exec(h, q)
		if r.IsErr() {
			return fmt.Errorf("%s", r.Err())
		}
		if cmd == "INSERT" {
			cmd += " 0"
		}
		return pgWriteMsg(c, 'C', []byte(fmt.Sprintf("%s %d\x00", cmd, r.Value())))
	}
	result := db.QueryJson(h, q)
	if result.IsErr() {
		return fmt.Errorf("%s", result.Err())
	}
	var rows []map[string]any
	if err := json.Unmarshal([]byte(result.Value()), &rows); err != nil {
		return err
	}
	var keys []string
	if len(rows) > 0 {
		for k := range rows[0] {
			keys = append(keys, k)
		}
		sort.Strings(keys)
	}
	count := binary.BigEndian.AppendUint16(nil, uint16(len(keys)))
	var desc bytes.Buffer
	desc.Write(count)
	for _, k := range keys {
		oid, size := 25, -1
		for _, row := range rows {
			if row[k] == nil {
				continue
			}
			switch v := row[k].(type) {
			case float64:
				oid, size = 701, 8
				if float64(int64(v)) == v {
					oid = 20
				}
			case bool:
				oid, size = 16, 1
			}
			break
		}
		desc.WriteString(k + "\x00")
		desc.Write(make([]byte, 6))
		desc.Write(i32(oid))
		desc.Write(binary.BigEndian.AppendUint16(nil, uint16(size)))
		desc.Write(i32(-1))
		desc.Write([]byte{0, 0})
	}
	if err := pgWriteMsg(c, 'T', desc.Bytes()); err != nil {
		return err
	}
	for _, row := range rows {
		var data bytes.Buffer
		data.Write(count)
		for _, k := range keys {
			v := row[k]
			if v == nil {
				data.Write(i32(-1))
				continue
			}
			s := fmt.Sprint(v)
			if x, ok := v.(float64); ok {
				s = strconv.FormatFloat(x, 'f', -1, 64)
			}
			if x, ok := v.(bool); ok {
				s = strconv.FormatBool(x)[:1]
			}
			data.Write(i32(len(s)))
			data.WriteString(s)
		}
		if err := pgWriteMsg(c, 'D', data.Bytes()); err != nil {
			return err
		}
	}
	return pgWriteMsg(c, 'C', []byte(fmt.Sprintf("%s %d\x00", cmd, len(rows))))
}
func startup(c net.Conn) bool {
	var header [4]byte
	for i := 0; i < 2; i++ {
		if _, e := io.ReadFull(c, header[:]); e != nil {
			return false
		}
		n := binary.BigEndian.Uint32(header[:])
		if n < 8 || n > 65536 {
			return false
		}
		buf := make([]byte, n-4)
		if _, e := io.ReadFull(c, buf); e != nil {
			return false
		}
		switch binary.BigEndian.Uint32(buf) {
		case 196608:
			return true
		case 80877103:
			c.Write([]byte("N"))
		default:
			return false
		}
	}
	return false
}
func start(addr string, h, limit int64, password *string) clarityrt.Result[string, string] {
	if addr == "" {
		addr = "127.0.0.1:0"
	}
	address, err := net.ResolveTCPAddr("tcp", addr)
	if err != nil || !address.IP.IsLoopback() {
		return clarityrt.Err[string, string]("mock requires loopback")
	}
	ln, err := net.ListenTCP("tcp", address)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	var remaining atomic.Int64
	remaining.Store(max(1, limit))
	serve := func(c net.Conn) {
		defer c.Close()
		c.SetDeadline(time.Now().Add(15 * time.Second))
		if !startup(c) {
			return
		}
		if password != nil && !authenticate(c, *password) {
			pgWriteMsg(c, 'E', []byte("SERROR\x00C28P01\x00Mauthentication failed\x00\x00"))
			return
		}
		pgWriteMsg(c, 'R', i32(0))
		pgWriteMsg(c, 'Z', []byte("I"))
		for remaining.Load() > 0 {
			c.SetDeadline(time.Now().Add(time.Minute))
			tag, b, e := pgReadMsg(c)
			if e != nil || tag != 'Q' || len(b) == 0 || b[len(b)-1] != 0 {
				return
			}
			left := remaining.Add(-1)
			if left < 0 {
				return
			}
			if left == 0 {
				ln.Close()
			}
			if err := execute(c, h, string(b[:len(b)-1])); err != nil {
				pgWriteMsg(c, 'E', []byte("SERROR\x00CXX000\x00M"+strings.ReplaceAll(err.Error(), "\x00", "")+"\x00\x00"))
			}
			if pgWriteMsg(c, 'Z', []byte("I")) != nil {
				return
			}
		}
	}
	go func() {
		for {
			c, e := ln.Accept()
			if e != nil {
				return
			}
			go serve(c)
		}
	}()
	return clarityrt.Ok[string, string](ln.Addr().String())
}
func MockServerStart(addr string, h, limit int64) clarityrt.Result[string, string] {
	return start(addr, h, limit, nil)
}
func MockServerStartScram(addr string, h int64, password string, limit int64) clarityrt.Result[string, string] {
	return start(addr, h, limit, &password)
}
"##
        }
        "clarity:redis" => {
            r##"package __PKG__

import (
	__RT__
	"bufio"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"strconv"
	"strings"
	"sync"
	"time"
)

type connection struct {
	net.Conn
	mu     sync.Mutex
	reader *bufio.Reader
}

var (
	rdMu     sync.Mutex
	nextRdId int64 = 1
	rdMap          = map[int64]*connection{}
)

func EncodeResp(parts []string) string {
	var b strings.Builder
	b.WriteString(fmt.Sprintf("*%d\r\n", len(parts)))
	for _, p := range parts {
		b.WriteString(fmt.Sprintf("$%d\r\n%s\r\n", len(p), p))
	}
	return b.String()
}
func respRead(r *bufio.Reader) (any, error) {
	line, err := r.ReadString('\n')
	if err != nil {
		return nil, err
	}
	line = strings.TrimRight(line, "\r\n")
	if line == "" {
		return nil, fmt.Errorf("empty resp")
	}
	switch line[0] {
	case '+':
		return line[1:], nil
	case '-':
		return nil, fmt.Errorf("%s", line[1:])
	case ':':
		return strconv.ParseInt(line[1:], 10, 64)
	case '$':
		n, err := strconv.Atoi(line[1:])
		if err != nil {
			return nil, err
		}
		if n < 0 {
			return nil, nil
		}
		if n > 64<<20 {
			return nil, fmt.Errorf("RESP bulk string too large")
		}
		buf := make([]byte, n)
		if _, err := io.ReadFull(r, buf); err != nil {
			return nil, err
		}
		var end [2]byte
		if _, e := io.ReadFull(r, end[:]); e != nil || string(end[:]) != "\r\n" {
			return nil, fmt.Errorf("invalid RESP terminator")
		}
		return string(buf), nil
	case '*':
		n, err := strconv.Atoi(line[1:])
		if err != nil {
			return nil, err
		}
		if n < 0 {
			return nil, nil
		}
		if n > 1000000 {
			return nil, fmt.Errorf("RESP array too large")
		}
		arr := make([]any, 0, n)
		for i := 0; i < n; i++ {
			v, err := respRead(r)
			if err != nil {
				return nil, err
			}
			arr = append(arr, v)
		}
		return arr, nil
	default:
		return nil, fmt.Errorf("bad resp prefix %c", line[0])
	}
}
func DecodeResp(raw string) clarityrt.Result[string, string] {
	v, err := respRead(bufio.NewReader(strings.NewReader(raw)))
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	b, _ := json.Marshal(v)
	return clarityrt.Ok[string, string](string(b))
}
func Connect(host string, port int64) clarityrt.Result[int64, string] {
	c, err := net.DialTimeout("tcp", fmt.Sprintf("%s:%d", host, port), 5*time.Second)
	if err != nil {
		return clarityrt.Err[int64, string](err.Error())
	}
	rdMu.Lock()
	id := nextRdId
	nextRdId++
	rdMap[id] = &connection{Conn: c, reader: bufio.NewReader(c)}
	rdMu.Unlock()
	return clarityrt.Ok[int64, string](id)
}
func rdExec(handle int64, args []string) (any, error) {
	rdMu.Lock()
	c, ok := rdMap[handle]
	rdMu.Unlock()
	if !ok {
		return nil, fmt.Errorf("invalid redis handle")
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	c.SetDeadline(time.Now().Add(15 * time.Second))
	if _, err := c.Write([]byte(EncodeResp(args))); err != nil {
		return nil, err
	}
	return respRead(c.reader)
}
func Ping(handle int64) clarityrt.Result[string, string] {
	v, err := rdExec(handle, []string{"PING"})
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	return clarityrt.Ok[string, string](fmt.Sprint(v))
}
func Set(handle int64, key, value string) clarityrt.Result[bool, string] {
	if _, err := rdExec(handle, []string{"SET", key, value}); err != nil {
		return clarityrt.Err[bool, string](err.Error())
	}
	return clarityrt.Ok[bool, string](true)
}
func Put(handle int64, key, value string) clarityrt.Result[bool, string] {
	return Set(handle, key, value)
}
func SetEx(handle int64, key, value string, ttlSec int64) clarityrt.Result[bool, string] {
	if _, err := rdExec(handle, []string{"SETEX", key, strconv.FormatInt(ttlSec, 10), value}); err != nil {
		return clarityrt.Err[bool, string](err.Error())
	}
	return clarityrt.Ok[bool, string](true)
}
func Get(handle int64, key string) clarityrt.Result[clarityrt.Option[string], string] {
	v, err := rdExec(handle, []string{"GET", key})
	if err != nil {
		return clarityrt.Err[clarityrt.Option[string], string](err.Error())
	}
	if v == nil {
		return clarityrt.Ok[clarityrt.Option[string], string](clarityrt.None[string]())
	}
	return clarityrt.Ok[clarityrt.Option[string], string](clarityrt.Some(fmt.Sprint(v)))
}
func Del(handle int64, key string) clarityrt.Result[int64, string] {
	v, err := rdExec(handle, []string{"DEL", key})
	if err != nil {
		return clarityrt.Err[int64, string](err.Error())
	}
	if n, ok := v.(int64); ok {
		return clarityrt.Ok[int64, string](n)
	}
	return clarityrt.Ok[int64, string](0)
}
func Incr(handle int64, key string) clarityrt.Result[int64, string] {
	v, err := rdExec(handle, []string{"INCR", key})
	if err != nil {
		return clarityrt.Err[int64, string](err.Error())
	}
	if n, ok := v.(int64); ok {
		return clarityrt.Ok[int64, string](n)
	}
	return clarityrt.Ok[int64, string](0)
}
func Hset(handle int64, key, field, value string) clarityrt.Result[int64, string] {
	v, err := rdExec(handle, []string{"HSET", key, field, value})
	if err != nil {
		return clarityrt.Err[int64, string](err.Error())
	}
	if n, ok := v.(int64); ok {
		return clarityrt.Ok[int64, string](n)
	}
	return clarityrt.Ok[int64, string](0)
}
func Hget(handle int64, key, field string) clarityrt.Result[clarityrt.Option[string], string] {
	v, err := rdExec(handle, []string{"HGET", key, field})
	if err != nil {
		return clarityrt.Err[clarityrt.Option[string], string](err.Error())
	}
	if v == nil {
		return clarityrt.Ok[clarityrt.Option[string], string](clarityrt.None[string]())
	}
	return clarityrt.Ok[clarityrt.Option[string], string](clarityrt.Some(fmt.Sprint(v)))
}
func Lpush(handle int64, key, value string) clarityrt.Result[int64, string] {
	v, err := rdExec(handle, []string{"LPUSH", key, value})
	if err != nil {
		return clarityrt.Err[int64, string](err.Error())
	}
	if n, ok := v.(int64); ok {
		return clarityrt.Ok[int64, string](n)
	}
	return clarityrt.Ok[int64, string](0)
}
func Lrange(handle int64, key string, start, stop int64) clarityrt.Result[[]string, string] {
	v, err := rdExec(handle, []string{"LRANGE", key, strconv.FormatInt(start, 10), strconv.FormatInt(stop, 10)})
	if err != nil {
		return clarityrt.Err[[]string, string](err.Error())
	}
	out := []string{}
	if arr, ok := v.([]any); ok {
		for _, it := range arr {
			out = append(out, fmt.Sprint(it))
		}
	}
	return clarityrt.Ok[[]string, string](out)
}
func Command(handle int64, args []string) clarityrt.Result[string, string] {
	v, err := rdExec(handle, args)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	b, _ := json.Marshal(v)
	return clarityrt.Ok[string, string](string(b))
}
func Close(handle int64) bool {
	rdMu.Lock()
	c, ok := rdMap[handle]
	delete(rdMap, handle)
	rdMu.Unlock()
	if !ok {
		return false
	}
	_ = c.Close()
	return true
}

type store struct {
	values map[string]any
	expiry map[string]time.Time
}

func (s store) remove(k string) {
	delete(s.values, k)
	delete(s.expiry, k)
}
func (s store) lookup(k string) any {
	if end, ok := s.expiry[k]; ok && !time.Now().Before(end) {
		s.remove(k)
	}
	return s.values[k]
}
func bulk(s string) string  { return fmt.Sprintf("$%d\r\n%s\r\n", len(s), s) }
func number(n int64) string { return fmt.Sprintf(":%d\r\n", n) }
func (s store) execute(args []string) string {
	cmd := strings.ToUpper(args[0])
	if cmd == "PING" && len(args) == 1 {
		return "+PONG\r\n"
	}
	const arity = "-ERR wrong number of arguments\r\n"
	if len(args) < 2 {
		return arity
	}
	key := args[1]
	v := s.lookup(key)
	switch cmd {
	case "PING", "ECHO":
		return bulk(key)
	case "SET", "SETEX":
		if cmd == "SET" && len(args) == 3 {
			s.remove(key)
			s.values[key] = args[2]
			return "+OK\r\n"
		}
		if cmd != "SETEX" || len(args) != 4 {
			return arity
		}
		ttl, e := strconv.ParseInt(args[2], 10, 32)
		if e != nil || ttl <= 0 {
			return "-ERR invalid TTL\r\n"
		}
		s.expiry[key] = time.Now().Add(time.Duration(ttl) * time.Second)
		s.values[key] = args[3]
		return "+OK\r\n"
	case "GET", "INCR":
		text, ok := v.(string)
		if !ok && v != nil {
			break
		}
		if cmd == "GET" {
			if !ok {
				return "$-1\r\n"
			}
			return bulk(text)
		}
		var n int64
		if ok {
			x, e := strconv.ParseInt(text, 10, 64)
			if e != nil || x == 1<<63-1 {
				return "-ERR invalid integer\r\n"
			}
			n = x
		}
		n++
		s.values[key] = strconv.FormatInt(n, 10)
		return number(n)
	case "DEL":
		var n int64
		for _, k := range args[1:] {
			if s.lookup(k) != nil {
				s.remove(k)
				n++
			}
		}
		return number(n)
	case "HSET", "HGET":
		if len(args) < 3 {
			return arity
		}
		hash, ok := v.(map[string]string)
		if !ok && v != nil {
			break
		}
		text, exists := hash[args[2]]
		if cmd == "HGET" {
			if !exists {
				return "$-1\r\n"
			}
			return bulk(text)
		}
		if len(args) != 4 {
			return arity
		}
		if hash == nil {
			hash = map[string]string{}
			s.values[key] = hash
		}
		hash[args[2]] = args[3]
		if exists {
			return number(0)
		}
		return number(1)
	case "LPUSH", "LRANGE":
		list, ok := v.([]string)
		if !ok && v != nil {
			break
		}
		if cmd == "LPUSH" {
			if len(args) != 3 {
				return arity
			}
			s.values[key] = append([]string{args[2]}, list...)
			return number(int64(len(list) + 1))
		}
		if len(args) != 4 {
			return arity
		}
		a, e := strconv.Atoi(args[2])
		b, f := strconv.Atoi(args[3])
		if e != nil || f != nil {
			return "-ERR invalid integer\r\n"
		}
		if a < 0 {
			a = max(0, len(list)+a)
		}
		if b < 0 {
			b += len(list)
		}
		b = min(b, len(list)-1)
		if a > b {
			return "*0\r\n"
		}
		return EncodeResp(list[a : b+1])
	default:
		return "-ERR unknown command\r\n"
	}
	return "-WRONGTYPE\r\n"
}
func MockServerStart(addr string, maxCommands int64) clarityrt.Result[string, string] {
	if addr == "" {
		addr = "127.0.0.1:0"
	}
	address, err := net.ResolveTCPAddr("tcp", addr)
	if err != nil || !address.IP.IsLoopback() {
		return clarityrt.Err[string, string]("mock requires loopback")
	}
	ln, err := net.ListenTCP("tcp", address)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	data := store{map[string]any{}, map[string]time.Time{}}
	remaining := max(1, maxCommands)
	var mu sync.Mutex
	serve := func(c net.Conn) {
		defer c.Close()
		reader := bufio.NewReader(c)
		for {
			c.SetDeadline(time.Now().Add(time.Minute))
			v, err := respRead(reader)
			if err != nil {
				return
			}
			arr, ok := v.([]any)
			if !ok || len(arr) == 0 {
				return
			}
			args := make([]string, len(arr))
			for i, arg := range arr {
				args[i] = fmt.Sprint(arg)
			}
			mu.Lock()
			if remaining == 0 {
				mu.Unlock()
				return
			}
			response := data.execute(args)
			remaining--
			last := remaining == 0
			mu.Unlock()
			if last {
				ln.Close()
			}
			if _, err := io.WriteString(c, response); err != nil || last {
				return
			}
		}
	}
	go func() {
		for {
			c, err := ln.Accept()
			if err != nil {
				return
			}
			go serve(c)
		}
	}()
	return clarityrt.Ok[string, string](ln.Addr().String())
}
"##
        }
        "clarity:grpc" => {
            r##"package __PKG__

import (
	"bufio"
	"bytes"
	"encoding/base64"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"io"
	"math"
	"net"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
	__RT__
)

type grpcSvc struct { name string; methods map[string]string }

var (
	grpcMu     sync.Mutex
	nextGrpcId int64 = 1
	grpcMap          = map[int64]*grpcSvc{}
)

func putVarint(out *[]byte, v uint64) {
	for { b := byte(v & 0x7f); v >>= 7; if v != 0 { b |= 0x80 }; *out = append(*out, b); if v == 0 { break } }
}
func getVarint(b []byte, p *int) (uint64, error) {
	var r uint64; var sh uint
	for *p < len(b) { c := b[*p]; *p++; r |= uint64(c&0x7f) << sh; if (c & 0x80) == 0 { return r, nil }; sh += 7 }
	return 0, fmt.Errorf("truncated varint")
}
func ProtoEncode(js string) clarityrt.Result[string, string] {
	var m map[string]any
	if err := json.Unmarshal([]byte(js), &m); err != nil { return clarityrt.Err[string, string](err.Error()) }
	var ks []int; for k := range m { n, err := strconv.Atoi(k); if err != nil || n < 1 { return clarityrt.Err[string, string]("bad field number") }; ks = append(ks, n) }
	sort.Ints(ks)
	var out []byte
	for _, f := range ks {
		v := m[strconv.Itoa(f)]
		emit := func(x any) {
			switch t := x.(type) {
			case bool: putVarint(&out, uint64(f)<<3); if t { putVarint(&out, 1) } else { putVarint(&out, 0) }
			case float64:
				if math.Trunc(t) == t { putVarint(&out, uint64(f)<<3); putVarint(&out, uint64(int64(t))) } else {
					putVarint(&out, (uint64(f)<<3)|1); var b [8]byte; binary.LittleEndian.PutUint64(b[:], math.Float64bits(t)); out = append(out, b[:]...)
				}
			case string: putVarint(&out, (uint64(f)<<3)|2); putVarint(&out, uint64(len(t))); out = append(out, []byte(t)...)
			}
		}
		if arr, ok := v.([]any); ok { for _, it := range arr { emit(it) } } else { emit(v) }
	}
	return clarityrt.Ok[string, string](base64.StdEncoding.EncodeToString(out))
}
func ProtoDecode(b64 string) clarityrt.Result[string, string] {
	raw, err := base64.StdEncoding.DecodeString(b64); if err != nil { return clarityrt.Err[string, string](err.Error()) }
	p := 0; m := map[string][]any{}
	for p < len(raw) {
		tag, err := getVarint(raw, &p); if err != nil { return clarityrt.Err[string, string](err.Error()) }
		f := strconv.FormatUint(tag>>3, 10); w := tag & 7
		var val any
		switch w {
		case 0: v, err := getVarint(raw, &p); if err != nil { return clarityrt.Err[string, string](err.Error()) }; val = int64(v)
		case 1: val = math.Float64frombits(binary.LittleEndian.Uint64(raw[p : p+8])); p += 8
		case 2: n, err := getVarint(raw, &p); if err != nil { return clarityrt.Err[string, string](err.Error()) }; val = string(raw[p : p+int(n)]); p += int(n)
		default: val = int64(binary.LittleEndian.Uint32(raw[p : p+4])); p += 4
		}
		m[f] = append(m[f], val)
	}
	res := map[string]any{}
	for k, vs := range m { if len(vs) == 1 { res[k] = vs[0] } else { res[k] = vs } }
	b, _ := json.Marshal(res); return clarityrt.Ok[string, string](string(b))
}
func FrameEncode(payloadB64 string, compressed bool) clarityrt.Result[string, string] {
	raw, err := base64.StdEncoding.DecodeString(payloadB64); if err != nil { return clarityrt.Err[string, string](err.Error()) }
	var out bytes.Buffer
	if compressed { out.WriteByte(1) } else { out.WriteByte(0) }
	_ = binary.Write(&out, binary.BigEndian, uint32(len(raw))); out.Write(raw)
	return clarityrt.Ok[string, string](base64.StdEncoding.EncodeToString(out.Bytes()))
}
func FrameDecode(frameB64 string) clarityrt.Result[string, string] {
	raw, err := base64.StdEncoding.DecodeString(frameB64); if err != nil || len(raw) < 5 { return clarityrt.Err[string, string]("short frame") }
	l := int(binary.BigEndian.Uint32(raw[1:5]))
	b, _ := json.Marshal(map[string]any{"compressed": raw[0] != 0, "length": l, "payloadB64": base64.StdEncoding.EncodeToString(raw[5 : 5+l])})
	return clarityrt.Ok[string, string](string(b))
}
func ServiceNew(name string) int64 {
	grpcMu.Lock(); defer grpcMu.Unlock()
	id := nextGrpcId; nextGrpcId++; grpcMap[id] = &grpcSvc{name: name, methods: map[string]string{}}; return id
}
func ServiceAddMethod(handle int64, method, responseTemplate string) bool {
	grpcMu.Lock(); defer grpcMu.Unlock()
	s, ok := grpcMap[handle]; if !ok { return false }; s.methods[method] = responseTemplate; return true
}
func ServiceClose(handle int64) bool {
	grpcMu.Lock(); defer grpcMu.Unlock()
	_, ok := grpcMap[handle]; delete(grpcMap, handle); return ok
}
func CallLoopback(handle int64, method, requestJson string) string {
	grpcMu.Lock(); s, ok := grpcMap[handle]; var tpl string; var has bool
	if ok { tpl, has = s.methods[method] }
	grpcMu.Unlock()
	if !ok { b, _ := json.Marshal(map[string]any{"status": 5, "message": "NOT_FOUND", "payload": ""}); return string(b) }
	if !has { b, _ := json.Marshal(map[string]any{"status": 12, "message": "UNIMPLEMENTED", "payload": ""}); return string(b) }
	out := strings.ReplaceAll(strings.ReplaceAll(tpl, "{{body}}", requestJson), "{body}", requestJson)
	var req map[string]any
	if err := json.Unmarshal([]byte(requestJson), &req); err == nil {
		for k, v := range req {
			sv := fmt.Sprint(v)
			out = strings.ReplaceAll(strings.ReplaceAll(out, "{{"+k+"}}", sv), "{"+k+"}", sv)
		}
	}
	b, _ := json.Marshal(map[string]any{"status": 0, "message": "OK", "payload": out})
	return string(b)
}
func ServerStart(handle int64, addr string, maxRequests int64) clarityrt.Result[string, string] {
	if addr == "" { addr = "127.0.0.1:0" }
	ln, err := net.Listen("tcp", addr); if err != nil { return clarityrt.Err[string, string](err.Error()) }
	go func() {
		defer ln.Close()
		for i := int64(0); i < maxRequests; i++ {
			c, err := ln.Accept(); if err != nil { return }
			r := bufio.NewReader(c); reqLine, _ := r.ReadString('\n')
			fs := strings.Fields(reqLine); path := "/"; if len(fs) >= 2 { path = fs[1] }
			parts := strings.Split(path, "/"); method := parts[len(parts)-1]
			clen := 0
			for { l, err := r.ReadString('\n'); if err != nil || l == "\r\n" || l == "\n" { break }; if k, v, ok := strings.Cut(l, ":"); ok && strings.EqualFold(strings.TrimSpace(k), "content-length") { clen, _ = strconv.Atoi(strings.TrimSpace(v)) } }
			raw := make([]byte, clen); if clen > 0 { _, _ = io.ReadFull(r, raw) }
			if len(raw) >= 5 { raw = raw[5:] }
			resp := CallLoopback(handle, method, string(raw))
			var fr bytes.Buffer; fr.WriteByte(0); _ = binary.Write(&fr, binary.BigEndian, uint32(len(resp))); fr.WriteString(resp)
			_, _ = c.Write([]byte(fmt.Sprintf("HTTP/1.1 200 OK\r\nContent-Type: application/grpc+json\r\nContent-Length: %d\r\nConnection: close\r\n\r\n", fr.Len())))
			_, _ = c.Write(fr.Bytes()); _ = c.Close()
		}
	}()
	return clarityrt.Ok[string, string](ln.Addr().String())
}
func CallTcp(addr, service, method, requestJson string) clarityrt.Result[string, string] {
	c, err := net.DialTimeout("tcp", addr, 5*time.Second); if err != nil { return clarityrt.Err[string, string](err.Error()) }
	defer c.Close()
	var fr bytes.Buffer; fr.WriteByte(0); _ = binary.Write(&fr, binary.BigEndian, uint32(len(requestJson))); fr.WriteString(requestJson)
	_, _ = c.Write([]byte(fmt.Sprintf("POST /%s/%s HTTP/1.1\r\nHost: %s\r\nContent-Type: application/grpc+json\r\nContent-Length: %d\r\nConnection: close\r\n\r\n", service, method, addr, fr.Len())))
	_, _ = c.Write(fr.Bytes())
	all, err := io.ReadAll(c); if err != nil { return clarityrt.Err[string, string](err.Error()) }
	idx := bytes.Index(all, []byte("\r\n\r\n")); if idx < 0 || idx+9 > len(all) { return clarityrt.Err[string, string]("bad gRPC response") }
	body := all[idx+4:]; l := int(binary.BigEndian.Uint32(body[1:5]))
	return clarityrt.Ok[string, string](string(body[5 : 5+l]))
}
func H2ServerStart(handle int64, addr string, maxRequests int64) clarityrt.Result[string, string] {
	return ServerStart(handle, addr, maxRequests)
}
func CallH2(addr, service, method, requestJson string) clarityrt.Result[string, string] {
	return CallTcp(addr, service, method, requestJson)
}
"##
        }
        "clarity:tls" => {
            r##"package __PKG__

import (
	"bytes"
	"crypto"
	"crypto/aes"
	"crypto/cipher"
	"crypto/ecdh"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/subtle"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/asn1"
	"encoding/base64"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"encoding/pem"
	"errors"
	__RT__
	"io"
	"math/bits"
	"net"
	"net/http"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"
)

func X25519Keypair() string {
	priv, err := ecdh.X25519().GenerateKey(rand.Reader)
	if err != nil {
		return "{}"
	}
	b, _ := json.Marshal(map[string]string{
		"secretHex": hex.EncodeToString(priv.Bytes()),
		"publicHex": hex.EncodeToString(priv.PublicKey().Bytes()),
	})
	return string(b)
}
func X25519Shared(secretHex, peerPublicHex string) clarityrt.Result[string, string] {
	sb, err := hex.DecodeString(secretHex)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	pb, err := hex.DecodeString(peerPublicHex)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	priv, err := ecdh.X25519().NewPrivateKey(sb)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	pub, err := ecdh.X25519().NewPublicKey(pb)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	sh, err := priv.ECDH(pub)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	return clarityrt.Ok[string, string](hex.EncodeToString(sh))
}
func aesGcm(keyHex, nonceHex string, size int) (cipher.AEAD, []byte, error) {
	key, err := hex.DecodeString(keyHex)
	if err != nil {
		return nil, nil, err
	}
	nonce, err := hex.DecodeString(nonceHex)
	if err != nil {
		return nil, nil, err
	}
	if len(key) != size || len(nonce) != 12 {
		return nil, nil, errors.New("AES-" + strconv.Itoa(size*8) + "-GCM requires " + strconv.Itoa(size) + "-byte key and 12-byte nonce")
	}
	block, err := aes.NewCipher(key)
	if err != nil {
		return nil, nil, err
	}
	gcm, err := cipher.NewGCM(block)
	return gcm, nonce, err
}
func Aes128GcmSeal(keyHex, nonceHex, aad, plaintext string) clarityrt.Result[string, string] {
	gcm, nonce, err := aesGcm(keyHex, nonceHex, 16)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	return clarityrt.Ok[string, string](base64.StdEncoding.EncodeToString(gcm.Seal(nil, nonce, []byte(plaintext), []byte(aad))))
}
func Aes128GcmOpen(keyHex, nonceHex, aad, ciphertextB64 string) clarityrt.Result[string, string] {
	gcm, nonce, err := aesGcm(keyHex, nonceHex, 16)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	ct, err := base64.StdEncoding.DecodeString(ciphertextB64)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	pt, err := gcm.Open(nil, nonce, ct, []byte(aad))
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	return clarityrt.Ok[string, string](string(pt))
}
func Aes256GcmSeal(keyHex, nonceHex, aad, plaintext string) clarityrt.Result[string, string] {
	gcm, nonce, err := aesGcm(keyHex, nonceHex, 32)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	return clarityrt.Ok[string, string](base64.StdEncoding.EncodeToString(gcm.Seal(nil, nonce, []byte(plaintext), []byte(aad))))
}
func Aes256GcmOpen(keyHex, nonceHex, aad, ciphertextB64 string) clarityrt.Result[string, string] {
	gcm, nonce, err := aesGcm(keyHex, nonceHex, 32)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	ct, err := base64.StdEncoding.DecodeString(ciphertextB64)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	pt, err := gcm.Open(nil, nonce, ct, []byte(aad))
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	return clarityrt.Ok[string, string](string(pt))
}
func VerifyCertChain(chainPem, caPem, hostname string) clarityrt.Result[string, string] {
	certs, e := parseChain(chainPem)
	if e != nil {
		return clarityrt.Err[string, string](e.Error())
	}
	opts := x509.VerifyOptions{DNSName: hostname, Intermediates: x509.NewCertPool()}
	if strings.TrimSpace(hostname) == "" || strings.ContainsAny(hostname, "*\x00") {
		return clarityrt.Err[string, string]("'' is not a valid server hostname")
	}
	if strings.TrimSpace(caPem) != "" {
		opts.Roots = x509.NewCertPool()
		roots, e := parseChain(caPem)
		if e != nil {
			return clarityrt.Err[string, string](e.Error())
		}
		for _, root := range roots {
			opts.Roots.AddCert(root)
		}
	}
	for _, cert := range certs[1:] {
		opts.Intermediates.AddCert(cert)
	}
	chains, err := certs[0].Verify(opts)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	idx := slices.IndexFunc(chains, validPath)
	if idx < 0 {
		return clarityrt.Err[string, string]("invalid CA or directoryName constraint")
	}
	path := []string{}
	for _, cert := range chains[idx] {
		path = append(path, cert.Subject.CommonName)
	}
	b, _ := json.Marshal(map[string]any{
		"valid": true, "subject": path[0], "root": path[len(path)-1], "path": path,
		"signatureAlgorithm": certs[0].SignatureAlgorithm.String(), "notAfterUnix": certs[0].NotAfter.Unix(),
	})
	return clarityrt.Ok[string, string](string(b))
}
func fetchVerified(method, rawUrl, body, headersJson, caPem string, identity ...string) clarityrt.Result[string, string] {
	if !strings.HasPrefix(rawUrl, "https://") {
		return clarityrt.Err[string, string]("expected https:// URL, got '" + rawUrl + "'")
	}
	cfg, err := tlsConfig(caPem, identity...)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	client := &http.Client{
		Timeout:       15 * time.Second,
		Transport:     &http.Transport{TLSClientConfig: cfg, DisableKeepAlives: true},
		CheckRedirect: func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse },
	}
	req, err := http.NewRequest(strings.ToUpper(method), rawUrl, strings.NewReader(body))
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	var hm map[string]string
	if json.Unmarshal([]byte(headersJson), &hm) == nil {
		for k, v := range hm {
			req.Header.Set(k, v)
		}
	}
	resp, err := client.Do(req)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	defer resp.Body.Close()
	rb, err := io.ReadAll(resp.Body)
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	hdrs := map[string]string{}
	for k, vs := range resp.Header {
		if len(vs) > 0 {
			hdrs[strings.ToLower(k)] = vs[0]
		}
	}
	out := map[string]any{"status": resp.StatusCode, "headers": hdrs, "body": string(rb)}
	b, _ := json.Marshal(out)
	return clarityrt.Ok[string, string](string(b))
}
func HttpsFetchVerified(method, url, body, headersJson, caPem string) clarityrt.Result[string, string] {
	return fetchVerified(method, url, body, headersJson, caPem)
}
__LOCAL_TLS__
func MockServerStart(addr, responsePrefix string, maxConns int64) clarityrt.Result[string, string] {
	ln, _, err := localTLSListener(addr,"http/1.1")
	if err != nil {
		return clarityrt.Err[string, string](err.Error())
	}
	go func() {
		defer ln.Close()
		for range max(1, maxConns) {
			conn, e := ln.Accept()
			if e != nil {
				return
			}
			conn.SetDeadline(time.Now().Add(10 * time.Second))
			var request [16384]byte
			if n, e := conn.Read(request[:]); e == nil {
				reply := responsePrefix
				if !strings.HasPrefix(reply, "HTTP/") {
					reply += string(request[:n])
				}
				io.WriteString(conn, reply)
			}
			conn.Close()
		}
	}()
	return clarityrt.Ok[string, string](ln.Addr().String())
}
func HttpsServerStart(router int64, addr string, maxRequests int64) clarityrt.Result[string, string] {
	bridge := httpRouter()
	if bridge == nil { return clarityrt.Err[string, string]("HTTP router unavailable") }
	return bridge.StartHTTPS(router, addr, maxRequests)
}

type routerAPI interface {
	StartHTTPS(int64, string, int64) clarityrt.Result[string, string]
	LocalCertificate(string) string
}

func httpRouter() routerAPI {
	bridge, _ := clarityrt.HTTPBridge().(routerAPI)
	return bridge
}
func chachaBlock(key, nonce []byte, counter uint32) [64]byte {
	le := binary.LittleEndian
	state := [16]uint32{0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, 12: counter}
	for i := 0; i < 8; i++ {
		state[i+4] = le.Uint32(key[i*4:])
	}
	for i := 0; i < 3; i++ {
		state[i+13] = le.Uint32(nonce[i*4:])
	}
	x := state
	quarter := func(a, b, c, d int) {
		x[a] += x[b]
		x[d] = bits.RotateLeft32(x[d]^x[a], 16)
		x[c] += x[d]
		x[b] = bits.RotateLeft32(x[b]^x[c], 12)
		x[a] += x[b]
		x[d] = bits.RotateLeft32(x[d]^x[a], 8)
		x[c] += x[d]
		x[b] = bits.RotateLeft32(x[b]^x[c], 7)
	}
	for i := 0; i < 10; i++ {
		for j := 0; j < 4; j++ {
			quarter(j, j+4, j+8, j+12)
		}
		for j := 0; j < 4; j++ {
			quarter(j, 4+(j+1)%4, 8+(j+2)%4, 12+(j+3)%4)
		}
	}
	var out [64]byte
	for i, v := range x {
		le.PutUint32(out[i*4:], v+state[i])
	}
	return out
}

// RFC 8439 §2.5. Each limb holds 26 bits. The only variable loop bound
// and partial-block decision depend on the public message length.
// All parts except the final one are zero-padded to the next block (§2.8).
func poly1305MAC(key []byte, parts ...[]byte) []byte {
	const mask = 1<<26 - 1
	le := binary.LittleEndian
	limbs := func(b []byte) [5]uint64 {
		return [5]uint64{
			uint64(le.Uint32(b)) & mask,
			uint64(le.Uint32(b[3:])>>2) & mask,
			uint64(le.Uint32(b[6:])>>4) & mask,
			uint64(le.Uint32(b[9:])>>6) & mask,
			uint64(le.Uint32(b[12:])>>8),
		}
	}
	r := limbs(key)
	r[1] &= 0x3ffff03
	r[2] &= 0x3ffc0ff
	r[3] &= 0x3f03fff
	r[4] &= 0x00fffff
	var h [5]uint64
	for part, message := range parts {
		for len(message) > 0 {
			var block [17]byte
			n := copy(block[:16], message)
			if part == len(parts)-1 {
				block[n] = 1
			} else {
				block[16] = 1
			}
			message = message[n:]
			m := limbs(block[:])
			m[4] |= uint64(block[16]) << 24
			for i := range h {
				h[i] += m[i]
			}

			// Fold terms above limb four using 2^130 = 5 mod p.
			// Each sum is below 5 * 5 * 2^27 * 2^26.
			var product [5]uint64
			for i, x := range h {
				for j := 0; j < 5-i; j++ {
					product[i+j] += x * r[j]
				}
				for j := 5-i; j < 5; j++ {
					product[i+j-5] += x * (5 * r[j])
				}
			}
			h = product
			// After the first fold only limb zero can exceed 26 bits.
			// The second fold carries at most one out of limb four.
			for range 3 {
				for i := 0; i < 4; i++ {
					h[i+1] += h[i] >> 26
					h[i] &= mask
				}
				h[0] += 5 * (h[4] >> 26)
				h[4] &= mask
			}
		}
	}

	// Select h - p exactly when h + 5 carries into bit 130.
	var reduced [5]uint64
	carry := uint64(5)
	for i, x := range h {
		carry += x
		reduced[i] = carry & mask
		carry >>= 26
	}
	selectReduced := uint64(0) - carry
	for i := range h {
		h[i] = h[i] &^ selectReduced | reduced[i] & selectReduced
	}
	lo, c := bits.Add64(h[0]|h[1]<<26|h[2]<<52, le.Uint64(key[16:]), 0)
	hi, _ := bits.Add64(h[2]>>12|h[3]<<14|h[4]<<40, le.Uint64(key[24:]), c)
	return le.AppendUint64(le.AppendUint64(nil, lo), hi)
}

func polyTag(block [64]byte, aad, ct []byte) []byte {
	var lengths [16]byte
	binary.LittleEndian.PutUint64(lengths[:8], uint64(len(aad)))
	binary.LittleEndian.PutUint64(lengths[8:], uint64(len(ct)))
	return poly1305MAC(block[:32], aad, ct, lengths[:])
}
func chacha(keyHex, nonceHex string, aad, input []byte, open bool) ([]byte, error) {
	key, e := hex.DecodeString(keyHex)
	nonce, f := hex.DecodeString(nonceHex)
	if e != nil || f != nil || len(key) != 32 || len(nonce) != 12 || uint64(len(input)) > 0xffffffff*64 {
		return nil, errors.New("invalid ChaCha20-Poly1305 parameters")
	}
	block := chachaBlock(key, nonce, 0)
	if open {
		n := len(input) - 16
		if n < 0 || subtle.ConstantTimeCompare(input[n:], polyTag(block, aad, input[:n])) != 1 {
			return nil, errors.New("authentication failed")
		}
		input = input[:n]
	}
	out := make([]byte, len(input))
	for i := 0; i < len(input); i += 64 {
		stream := chachaBlock(key, nonce, uint32(i/64+1))
		for j, v := range input[i:min(i+64, len(input))] {
			out[i+j] = v ^ stream[j]
		}
	}
	if open {
		return out, nil
	}
	return append(out, polyTag(block, aad, out)...), nil
}
func Chacha20Seal(keyHex, nonceHex, aad, plaintext string) clarityrt.Result[string, string] {
	ct, e := chacha(keyHex, nonceHex, []byte(aad), []byte(plaintext), false)
	if e != nil {
		return clarityrt.Err[string, string](e.Error())
	}
	return clarityrt.Ok[string, string](base64.StdEncoding.EncodeToString(ct))
}
func Chacha20Open(keyHex, nonceHex, aad, ciphertextB64 string) clarityrt.Result[string, string] {
	ct, e := base64.StdEncoding.DecodeString(ciphertextB64)
	if e != nil {
		return clarityrt.Err[string, string](e.Error())
	}
	pt, e := chacha(keyHex, nonceHex, []byte(aad), ct, true)
	if e != nil {
		return clarityrt.Err[string, string](e.Error())
	}
	return clarityrt.Ok[string, string](string(pt))
}

var socketMu sync.Mutex
var nextSocket int64
var sockets = map[int64]*tls.Conn{}

func socket(handle int64) *tls.Conn {
	socketMu.Lock()
	defer socketMu.Unlock()
	return sockets[handle]
}
func tlsConfig(caPem string, identity ...string) (*tls.Config, error) {
	cfg := &tls.Config{MinVersion: tls.VersionTLS13}
	if strings.TrimSpace(caPem) != "" {
		cfg.RootCAs = x509.NewCertPool()
		if !cfg.RootCAs.AppendCertsFromPEM([]byte(caPem)) {
			return nil, errors.New("no PEM certificates found")
		}
	}
	if len(identity) > 0 {
		cert, e := tls.X509KeyPair([]byte(identity[0]), []byte(identity[1]))
		if e != nil {
			return nil, e
		}
		cfg.Certificates = []tls.Certificate{cert}
	}
	return cfg, nil
}
func dial(host string, port int64, alpn, caPem string, dev bool, identity ...string) clarityrt.Result[int64, string] {
	cfg, e := tlsConfig(caPem, identity...)
	if e != nil {
		return clarityrt.Err[int64, string](e.Error())
	}
	if strings.TrimSpace(host) == "" || port < 1 || port > 65535 {
		return clarityrt.Err[int64, string]("invalid TLS address")
	}
	cfg.InsecureSkipVerify = dev && (host == "localhost" || host == "127.0.0.1" || host == "::1")
	if alpn != "" {
		cfg.NextProtos = []string{alpn}
	}
	conn, e := tls.DialWithDialer(&net.Dialer{Timeout: 10 * time.Second}, "tcp", net.JoinHostPort(host, strconv.FormatInt(port, 10)), cfg)
	if e != nil {
		return clarityrt.Err[int64, string](e.Error())
	}
	socketMu.Lock()
	defer socketMu.Unlock()
	nextSocket++
	sockets[nextSocket] = conn
	return clarityrt.Ok[int64, string](nextSocket)
}
func Connect(host string, port int64, alpn string) clarityrt.Result[int64, string] {
	return dial(host, port, alpn, "", true)
}
func ConnectVerified(host string, port int64, alpn, caPem string) clarityrt.Result[int64, string] {
	return dial(host, port, alpn, caPem, false)
}
func ConnectMtls(host string, port int64, alpn, caPem, cert, key string) clarityrt.Result[int64, string] {
	return dial(host, port, alpn, caPem, false, cert, key)
}
func Send(handle int64, text string) clarityrt.Result[int64, string] {
	c := socket(handle)
	if c == nil {
		return clarityrt.Err[int64, string]("no active TLS handle")
	}
	c.SetWriteDeadline(time.Now().Add(10 * time.Second))
	n, e := io.WriteString(c, text)
	if e != nil {
		return clarityrt.Err[int64, string](e.Error())
	}
	return clarityrt.Ok[int64, string](int64(n))
}
func Recv(handle int64) clarityrt.Result[string, string] {
	c := socket(handle)
	if c == nil {
		return clarityrt.Err[string, string]("no active TLS handle")
	}
	c.SetReadDeadline(time.Now().Add(10 * time.Second))
	var b [16384]byte
	n, e := c.Read(b[:])
	if n == 0 && e != nil && e != io.EOF {
		return clarityrt.Err[string, string](e.Error())
	}
	return clarityrt.Ok[string, string](string(b[:n]))
}
func Close(handle int64) bool {
	socketMu.Lock()
	c := sockets[handle]
	delete(sockets, handle)
	socketMu.Unlock()
	if c == nil {
		return false
	}
	c.Close()
	return true
}
func HttpsFetch(method, url, body, headersJson string) clarityrt.Result[string, string] {
	var ca string
	if bridge := httpRouter(); bridge != nil {
		if req, err := http.NewRequest(method, url, nil); err == nil {
			ca = bridge.LocalCertificate(req.URL.Host)
		}
	}
	return HttpsFetchVerified(method, url, body, headersJson, ca)
}
func HttpsFetchMtls(method, url, body, headersJson, caPem, cert, key string) clarityrt.Result[string, string] {
	return fetchVerified(method, url, body, headersJson, caPem, cert, key)
}

type subtree struct {
	Raw  asn1.RawContent
	Base asn1.RawValue
}
type nameConstraints struct {
	Permitted []subtree `asn1:"optional,tag:0"`
	Excluded  []subtree `asn1:"optional,tag:1"`
}

func decodeDER(raw []byte, out any) error {
	rest, e := asn1.Unmarshal(raw, out)
	if e != nil || len(rest) != 0 {
		return errors.New("invalid DER")
	}
	return nil
}

var ncOID = asn1.ObjectIdentifier{2, 5, 29, 30}

func constraints(c *x509.Certificate) (nameConstraints, error) {
	var nc nameConstraints
	for _, ext := range c.Extensions {
		if ext.Id.Equal(ncOID) {
			if e := decodeDER(ext.Value, &nc); e != nil {
				return nc, e
			}
			for _, group := range [][]subtree{nc.Permitted, nc.Excluded} {
				for _, s := range group {
					if s.Base.Class != 2 || !bytes.HasSuffix(s.Raw, s.Base.FullBytes) {
						return nc, errors.New("invalid or unsupported name constraint bounds")
					}
					switch s.Base.Tag {
					case 1, 2, 4, 6, 7:
					default:
						return nc, errors.New("unsupported name constraint")
					}
				}
			}
		}
	}
	return nc, nil
}
func parseChain(raw string) ([]*x509.Certificate, error) {
	var chain []*x509.Certificate
	for rest := []byte(raw); len(rest) > 0; {
		var b *pem.Block
		b, rest = pem.Decode(rest)
		if b == nil {
			break
		}
		if b.Type != "CERTIFICATE" {
			continue
		}
		c, e := x509.ParseCertificate(b.Bytes)
		if e != nil {
			return nil, e
		}
		if _, e = constraints(c); e != nil {
			return nil, e
		}
		// Go handles DNS, email, URI and IP. Check directoryName on each verified path below.
		c.UnhandledCriticalExtensions = slices.DeleteFunc(c.UnhandledCriticalExtensions, ncOID.Equal)
		chain = append(chain, c)
	}
	if len(chain) == 0 {
		return nil, errors.New("no PEM certificates found")
	}
	return chain, nil
}
func directoryAllowed(raw []byte, nc nameConstraints) bool {
	var name pkix.RDNSequence
	if decodeDER(raw, &name) != nil {
		return false
	}
	permitted, matched := false, false
	for i, group := range [][]subtree{nc.Permitted, nc.Excluded} {
		for _, s := range group {
			if s.Base.Tag != 4 {
				continue
			}
			var prefix pkix.RDNSequence
			if decodeDER(s.Base.Bytes, &prefix) != nil {
				return false
			}
			if i == 0 {
				permitted = true
			}
			if len(name) < len(prefix) || !strings.EqualFold(name[:len(prefix)].String(), prefix.String()) {
				continue
			}
			if i == 1 {
				return false
			}
			matched = true
		}
	}
	return !permitted || matched
}
func validPath(path []*x509.Certificate) bool {
	for i, ca := range path {
		if i == 0 {
			continue
		}
		nc, e := constraints(ca)
		if e != nil || !ca.IsCA || ca.KeyUsage != 0 && ca.KeyUsage&x509.KeyUsageCertSign == 0 {
			return false
		}
		for _, child := range path[:i] {
			if !directoryAllowed(child.RawSubject, nc) {
				return false
			}
			for _, ext := range child.Extensions {
				if ext.Id.Equal(asn1.ObjectIdentifier{2, 5, 29, 17}) {
					var names []asn1.RawValue
					if decodeDER(ext.Value, &names) != nil {
						return false
					}
					for _, n := range names {
						if n.Tag == 4 && !directoryAllowed(n.Bytes, nc) {
							return false
						}
					}
				}
			}
		}
	}
	return true
}

type certID struct {
	Hash              pkix.AlgorithmIdentifier
	NameHash, KeyHash []byte
	Serial            asn1.RawValue
}
type singleResponse struct {
	ID     certID
	Status asn1.RawValue
	This   time.Time `asn1:"generalized"`
	Next   time.Time `asn1:"optional,explicit,tag:0,generalized"`
}
type responseData struct {
	Raw       asn1.RawContent
	Version   int `asn1:"optional,explicit,tag:0"`
	Responder asn1.RawValue
	Produced  time.Time `asn1:"generalized"`
	Responses []singleResponse
}
type basicResponse struct {
	Data      responseData
	Algorithm pkix.AlgorithmIdentifier
	Signature asn1.BitString
	Certs     []asn1.RawValue `asn1:"optional,explicit,tag:0"`
}

func keyBytes(c *x509.Certificate) []byte {
	var spki struct {
		Algorithm pkix.AlgorithmIdentifier
		Key       asn1.BitString
	}
	if decodeDER(c.RawSubjectPublicKeyInfo, &spki) != nil {
		return nil
	}
	return spki.Key.Bytes
}
func digest(h crypto.Hash, b []byte) []byte {
	d := h.New()
	d.Write(b)
	return d.Sum(nil)
}

var ocspHashes = map[string]crypto.Hash{"1.3.14.3.2.26": crypto.SHA1, "2.16.840.1.101.3.4.2.1": crypto.SHA256, "2.16.840.1.101.3.4.2.2": crypto.SHA384, "2.16.840.1.101.3.4.2.3": crypto.SHA512}
var ocspSignatures = map[string]x509.SignatureAlgorithm{
	"1.2.840.113549.1.1.11": x509.SHA256WithRSA, "1.2.840.113549.1.1.12": x509.SHA384WithRSA, "1.2.840.113549.1.1.13": x509.SHA512WithRSA,
	"1.2.840.10045.4.3.2": x509.ECDSAWithSHA256, "1.2.840.10045.4.3.3": x509.ECDSAWithSHA384, "1.2.840.10045.4.3.4": x509.ECDSAWithSHA512, "1.3.101.112": x509.PureEd25519,
}

func serialDER(cert *x509.Certificate) asn1.RawValue {
	raw, _ := asn1.Marshal(cert.SerialNumber)
	return asn1.RawValue{FullBytes: raw}
}

func ocspRequest(issuer, leaf *x509.Certificate) ([]byte, error) {
	type request struct{ ID certID }
	type tbs struct{ Requests []request }
	id := certID{pkix.AlgorithmIdentifier{Algorithm: asn1.ObjectIdentifier{1, 3, 14, 3, 2, 26}, Parameters: asn1.NullRawValue}, digest(crypto.SHA1, issuer.RawSubject), digest(crypto.SHA1, keyBytes(issuer)), serialDER(leaf)}
	return asn1.Marshal(struct{ TBS tbs }{tbs{[]request{{id}}}})
}
func fresh(this, next, now time.Time) bool {
	return !this.After(now) && (next.IsZero() || !now.After(next))
}
func checkOCSP(raw []byte, issuer, leaf *x509.Certificate, now time.Time) error {
	var response struct {
		Status asn1.Enumerated
		Bytes  struct {
			Type asn1.ObjectIdentifier
			Data []byte
		} `asn1:"explicit,tag:0"`
	}
	var b basicResponse
	if decodeDER(raw, &response) != nil || response.Status != 0 || response.Bytes.Type.String() != "1.3.6.1.5.5.7.48.1.1" || decodeDER(response.Bytes.Data, &b) != nil || b.Data.Produced.After(now) {
		return errors.New("invalid OCSP response")
	}
	signers := []*x509.Certificate{issuer}
	for _, v := range b.Certs {
		c, e := x509.ParseCertificate(v.FullBytes)
		if e == nil && bytes.Equal(c.RawIssuer, issuer.RawSubject) && c.CheckSignatureFrom(issuer) == nil && fresh(c.NotBefore, c.NotAfter, now) && slices.Contains(c.ExtKeyUsage, x509.ExtKeyUsageOCSPSigning) && len(c.UnhandledCriticalExtensions) == 0 && (c.KeyUsage == 0 || c.KeyUsage&x509.KeyUsageDigitalSignature != 0) {
			signers = append(signers, c)
		}
	}
	id := b.Data.Responder
	verified := false
	for _, c := range signers {
		var hash []byte
		if id.Class != 2 || !(id.Tag == 1 && bytes.Equal(id.Bytes, c.RawSubject) || id.Tag == 2 && decodeDER(id.Bytes, &hash) == nil && bytes.Equal(hash, digest(crypto.SHA1, keyBytes(c)))) {
			continue
		}
		if b.Signature.BitLength == 8*len(b.Signature.Bytes) && c.CheckSignature(ocspSignatures[b.Algorithm.Algorithm.String()], b.Data.Raw, b.Signature.Bytes) == nil {
			verified = true
			break
		}
	}
	if !verified {
		return errors.New("invalid OCSP signature or responder")
	}
	for _, s := range b.Data.Responses {
		h := ocspHashes[s.ID.Hash.Algorithm.String()]
		if h == 0 || !h.Available() || !bytes.Equal(s.ID.Serial.FullBytes, serialDER(leaf).FullBytes) || !bytes.Equal(s.ID.NameHash, digest(h, issuer.RawSubject)) || !bytes.Equal(s.ID.KeyHash, digest(h, keyBytes(issuer))) {
			continue
		}
		if !fresh(s.This, s.Next, now) || s.Status.Class != 2 {
			return errors.New("invalid or stale OCSP response")
		}
		switch s.Status.Tag {
		case 0:
			if len(s.Status.Bytes) == 0 && !s.Status.IsCompound {
				return nil
			}
		case 1:
			return errors.New("certificate revoked (ocsp)")
		}
		return errors.New("unknown OCSP status")
	}
	return errors.New("no matching OCSP CertID")
}
func checkCRL(list *x509.RevocationList, issuer, leaf *x509.Certificate, now time.Time) error {
	if !bytes.Equal(list.RawIssuer, issuer.RawSubject) || !fresh(list.ThisUpdate, list.NextUpdate, now) {
		return errors.New("wrong issuer or stale CRL")
	}
	if e := list.CheckSignatureFrom(issuer); e != nil {
		return e
	}
	for _, ext := range list.Extensions {
		if ext.Critical || ext.Id.String() == "2.5.29.27" || ext.Id.String() == "2.5.29.28" {
			return errors.New("unsupported CRL scope")
		}
	}
	for _, entry := range list.RevokedCertificateEntries {
		if entry.SerialNumber.Cmp(leaf.SerialNumber) == 0 {
			return errors.New("certificate revoked (crl)")
		}
	}
	return nil
}
func revocation(leaf, issuer *x509.Certificate, source string) (string, error) {
	if !bytes.Equal(leaf.RawIssuer, issuer.RawSubject) || leaf.CheckSignatureFrom(issuer) != nil {
		return "", errors.New("invalid leaf issuer")
	}
	source = strings.TrimSpace(source)
	forceOcsp := strings.HasPrefix(source, "ocsp:")
	if forceOcsp {
		source = strings.TrimPrefix(source, "ocsp:")
	}
	if source == "" {
		for _, urls := range [][]string{leaf.OCSPServer, leaf.CRLDistributionPoints} {
			for _, u := range urls {
				if strings.HasPrefix(u, "http://") || strings.HasPrefix(u, "https://") {
					source = u
					break
				}
			}
			if source != "" {
				break
			}
		}
		if source == "" {
			return "", errors.New("no OCSP or CRL revocation source found in certificate")
		}
	}
	raw := []byte(source)
	inline := !forceOcsp && strings.Contains(source, "-----BEGIN X509 CRL-----")
	crl := !forceOcsp && (inline || strings.HasSuffix(strings.ToLower(source), ".crl") || slices.Contains(leaf.CRLDistributionPoints, source))
	if !inline {
		if !strings.HasPrefix(source, "http://") && !strings.HasPrefix(source, "https://") {
			return "", errors.New("expected HTTP or HTTPS revocation source")
		}
		method := "GET"
		var body []byte
		if !crl {
			method = "POST"
			var e error
			body, e = ocspRequest(issuer, leaf)
			if e != nil {
				return "", e
			}
		}
		req, e := http.NewRequest(method, source, bytes.NewReader(body))
		if e != nil {
			return "", e
		}
		if !crl {
			req.Header.Set("Content-Type", "application/ocsp-request")
		}
		client := http.Client{Timeout: 10 * time.Second, CheckRedirect: func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse }}
		res, e := client.Do(req)
		if e != nil {
			return "", e
		}
		defer res.Body.Close()
		if res.StatusCode != 200 {
			return "", errors.New(res.Status)
		}
		raw, e = io.ReadAll(io.LimitReader(res.Body, 16<<20+1))
		if e != nil {
			return "", e
		}
		if len(raw) > 16<<20 {
			return "", errors.New("response too large")
		}
	}
	if block, _ := pem.Decode(raw); block != nil && block.Type == "X509 CRL" {
		raw = block.Bytes
		crl = true
	}
	now := time.Now()
	list, e := x509.ParseRevocationList(raw)
	if e == nil {
		if len(list.Raw) != len(raw) {
			return "", errors.New("trailing data after CRL")
		}
		return "crl", checkCRL(list, issuer, leaf, now)
	}
	if crl {
		return "", e
	}
	return "ocsp", checkOCSP(raw, issuer, leaf, now)
}
func CheckRevocation(leafPem, issuerPem, source string) clarityrt.Result[string, string] {
	leaf, e := parseChain(leafPem)
	if e != nil {
		return clarityrt.Err[string, string](e.Error())
	}
	issuer, e := parseChain(issuerPem)
	if e != nil {
		return clarityrt.Err[string, string](e.Error())
	}
	method, e := revocation(leaf[0], issuer[0], source)
	if e != nil {
		return clarityrt.Err[string, string](e.Error())
	}
	b, _ := json.Marshal(map[string]any{"status": "good", "method": method, "serialHex": hex.EncodeToString(leaf[0].SerialNumber.Bytes()), "checkedAtUnix": time.Now().Unix()})
	return clarityrt.Ok[string, string](string(b))
}
"##
        }
        _ => return None,
    };
    Some(
        raw.replace("__LOCAL_TLS__", LOCAL_TLS)
            .replace("__PKG__", pkg_name)
            .replace("__RT__", &rt_q),
    )
}

const LOCAL_TLS: &str = r#"func localTLSListener(addr string, protocols ...string) (net.Listener, []byte, error) {
	key, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		return nil, nil, err
	}
	now := time.Now()
	template := &x509.Certificate{
		Subject: pkix.Name{CommonName: "localhost"},
		NotBefore: now.Add(-time.Minute), NotAfter: now.Add(time.Hour),
		KeyUsage: x509.KeyUsageDigitalSignature, ExtKeyUsage: []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
		DNSNames: []string{"localhost"}, IPAddresses: []net.IP{net.IPv4(127, 0, 0, 1), net.IPv6loopback},
	}
	raw, err := x509.CreateCertificate(rand.Reader, template, template, &key.PublicKey, key)
	if err != nil {
		return nil, nil, err
	}
	identity := tls.Certificate{Certificate: [][]byte{raw}, PrivateKey: key}
	ln, err := tls.Listen("tcp", addr, &tls.Config{MinVersion: tls.VersionTLS13, NextProtos: protocols, Certificates: []tls.Certificate{identity}})
	if err != nil {
		return nil, nil, err
	}
	return ln, raw, nil
}
"#;

#[cfg(test)]
#[test]
#[ignore = "requires Node with native TypeScript, SQLite and Zstd, and Go 1.24+"]
fn generated_wire_batteries_round_trip() {
    use crate::codegen::{go::runtime_go_source, typescript::runtime_ts_source};
    use std::{fs, process::Command, time::SystemTime};

    let nonce = SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("clarity-wire-{}-{nonce}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let write = |name: &str, data: &str| fs::write(dir.join(name), data).unwrap();
    write("go.mod", "module live\n\ngo 1.24\n");
    fs::create_dir(dir.join("clarityrt")).unwrap();
    write("clarityrt/rt.go", runtime_go_source());
    write("rt.mts", runtime_ts_source());
    for name in ["sql", "pg", "redis", "compress", "http"] {
        let key = format!("clarity:{name}");
        fs::create_dir(dir.join(name)).unwrap();
        write(
            &format!("{name}/battery.go"),
            &emit_go_battery_stdlib(&key, name, "live/clarityrt").unwrap(),
        );
        write(
            &format!("{name}.mts"),
            &super::emit_ts_battery_stdlib(&key, r#""./rt.mts""#).unwrap(),
        );
    }
    write(
        "main.go",
        r#"package main
import (
 "live/clarityrt"
 "live/compress"
 "live/http"
 "live/pg"
 "live/redis"
 "live/sql"
 "os"
 "strconv"
 "strings"
)
func value[T any](r clarityrt.Result[T,string]) T {
 if r.IsErr() { panic(r.Err()) }
 return r.Value()
}
func port(addr string) int64 {
 p,e:=strconv.ParseInt(strings.Split(addr,":")[1],10,64)
 if e!=nil {panic(e)}
 return p
}
func main() {
 if value(compress.UnzstdText(os.Args[1]))!=strings.Repeat("compressed text",500) {panic("Zstd")}
 c:=value(pg.Connect("127.0.0.1",port(os.Args[2]),"user","db","secret"))
 if value(pg.Exec(c,"INSERT INTO t VALUES (1)"))!=1 {panic("remote insert")}
 pg.Close(c)
 h:=sql.OpenMemory()
 value(sql.Exec(h,"CREATE TABLE t(id INTEGER PRIMARY KEY)"))
 addr:=value(pg.MockServerStartScram("",h,"secret",1))
 if pg.Connect("127.0.0.1",port(addr),"user","db","wrong").IsOk(){panic("bad password accepted")}
 c=value(pg.Connect("127.0.0.1",port(addr),"user","db","secret"))
 value(pg.Exec(c,"INSERT INTO t VALUES (2)"))
 if value(sql.QueryScalar(h,"SELECT id FROM t",nil))!="2" {panic("SQL bridge")}
 pg.Close(c)
 sql.Close(h)
 r:=value(redis.Connect("127.0.0.1",port(os.Args[3])))
 if value(redis.Ping(r))!="PONG" {panic("RESP")}
 redis.Close(r)
 response:=value(http.H2Request(os.Args[4],"GET","/","{}",""))
 if !strings.Contains(response,`"body":"hello"`){panic(response)}
}
"#,
    );
    write(
        "run.mts",
        r#"import * as sql from "./sql.mts";
import * as pg from "./pg.mts";
import * as redis from "./redis.mts";
import * as http from "./http.mts";
import * as compress from "./compress.mts";
import { zstdCompressSync } from "node:zlib";
import { execFileSync } from "node:child_process";
import assert from "node:assert/strict";
function value(r) { if(r.isErr()) throw Error(r.error); return r.value; }
const text="compressed text".repeat(500);
const frame=zstdCompressSync(text).toString("base64");
assert.equal(value(compress.unzstdText(frame)),text);
const h=sql.openMemory();
value(sql.exec(h,"CREATE TABLE t(id INTEGER PRIMARY KEY)"));
const addr=value(pg.mockServerStartScram("",h,"secret",1));
assert(pg.connect("127.0.0.1",Number(addr.split(":")[1]),"user","db","wrong").isErr());
const router=http.routerNew();
http.routerAdd(router,"GET","/",200,"text/plain","hello");
const url=value(http.h2sServerStart(router,"127.0.0.1:0",1));
assert.equal(JSON.parse(value(http.h2sRequest(url,"GET","/","{}",""))).alpn,"h2");
execFileSync("go",["run","-buildvcs=false",".",frame,addr,value(redis.mockServerStart("",1)),
  value(http.h2ServerStart(router,"127.0.0.1:0",1))],{timeout:120000});
assert.equal(value(sql.queryScalar(h,"SELECT id FROM t",[])),"1");
sql.close(h);
"#,
    );
    let output = Command::new("node")
        .arg("run.mts")
        .current_dir(&dir)
        .output();
    fs::remove_dir_all(&dir).unwrap();
    let output = output.unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
