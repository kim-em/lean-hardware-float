CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra
BUILD ?= ../../../.lake/hw

$(BUILD)/x87-hw: driver.c ops.S
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ driver.c ops.S

clean:
	rm -f $(BUILD)/x87-hw
