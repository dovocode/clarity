package billing

import (
	"errors"
	"fmt"
)

type ShipmentItem struct {
	SKU        string `json:"sku"`
	WeightGram int64  `json:"weight_gram"`
	Quantity   int64  `json:"quantity"`
	Fragile    bool   `json:"fragile"`
}

func TotalWeight(items []ShipmentItem) (int64, error) {
	if len(items) == 0 {
		return 0, errors.New("cannot ship an empty order")
	}
	var total int64 = 0
	for _, item := range items {
		if item.WeightGram <= 0 || item.Quantity <= 0 {
			return 0, errors.New("item weight and quantity must be positive")
		}
		total += item.WeightGram * item.Quantity
	}
	return total, nil
}

func EstimateShippingCents(items []ShipmentItem, express bool) (int64, error) {
	weight, err := TotalWeight(items)
	if err != nil {
		return 0, err
	}
	if weight > 30000 {
		return 0, errors.New("shipment exceeds 30kg limit")
	}
	base := 500 + (weight/500)*150
	if express {
		return base + 1200, nil
	}
	return base, nil
}

func PrintEstimate(items []ShipmentItem) {
	cents, err := EstimateShippingCents(items, true)
	if err != nil {
		fmt.Println(err)
		return
	}
	fmt.Println(cents)
}
