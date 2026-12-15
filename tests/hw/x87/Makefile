CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra
BUILD ?= ../../../.lake/hw

$(BUILD)/x87-hw: driver.c ops.S arith.S
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ driver.c ops.S arith.S -lm

clean:
	rm -f $(BUILD)/x87-hw
