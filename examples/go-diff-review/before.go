package billing

import (
	"errors"
	"fmt"
)

type ShipmentItem struct {
	SKU        string `json:"sku"`
	WeightGram int64  `json:"weight_gram"`
	Quantity   int64  `json:"quantity"`
}

func TotalWeight(items []ShipmentItem) (int64, error) {
	if len(items) == 0 {
		return 0, errors.New("shipment has no items")
	}
	var total int64 = 0
	for _, item := range items {
		total += item.WeightGram * item.Quantity
	}
	return total, nil
}

func EstimateShippingCents(items []ShipmentItem, express bool) (int64, error) {
	weight, err := TotalWeight(items)
	if err != nil {
		return 0, err
	}
	base := 500 + (weight/500)*150
	if express {
		return base + 900, nil
	}
	return base, nil
}

func PrintEstimate(items []ShipmentItem) {
	cents, err := EstimateShippingCents(items, false)
	if err != nil {
		fmt.Println(err)
		return
	}
	fmt.Println(cents)
}
