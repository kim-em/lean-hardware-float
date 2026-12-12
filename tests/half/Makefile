CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra
BUILD ?= ../../.lake/half

# The F16C and AVX512-BF16 instructions are written in inline assembly and
# used only after a CPUID check, so no -m flags are needed.
$(BUILD)/half-oracle: half_oracle.c
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ half_oracle.c -lpthread

clean:
	rm -f $(BUILD)/half-oracle
