CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra
BUILD ?= ../../.lake/hw

$(BUILD)/x86float-hw: driver.c ops.S seq.S
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ driver.c ops.S seq.S

clean:
	rm -f $(BUILD)/x86float-hw
