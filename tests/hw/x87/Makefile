CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra
BUILD ?= ../../../.lake/hw

$(BUILD)/x87-hw: driver.c ops.S arith.S exec.S
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ driver.c ops.S arith.S exec.S -lm

# The milestone 20d observation driver (obs.c, obs.S): `make observe`.
observe: $(BUILD)/x87-obs

$(BUILD)/x87-obs: obs.c obs.S
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ obs.c obs.S

clean:
	rm -f $(BUILD)/x87-hw $(BUILD)/x87-obs

.PHONY: observe clean
