# Black-box oracles over the host's C library (tests/ORACLES.md), each run
# in the rounding mode set with fesetround: round_oracle.c for the
# rounding-to-integral functions and exact_oracle.c for the exactly
# specified functions. Each driver is built when its source is present.
CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra -frounding-math -fno-builtin
BUILD ?= ../.lake/libm

DRIVERS := $(if $(wildcard round_oracle.c),$(BUILD)/round-oracle) \
           $(if $(wildcard exact_oracle.c),$(BUILD)/exact-oracle)

all: $(DRIVERS)

$(BUILD)/round-oracle: round_oracle.c
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ round_oracle.c -lm

$(BUILD)/exact-oracle: exact_oracle.c
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ exact_oracle.c -lm

clean:
	rm -f $(BUILD)/round-oracle $(BUILD)/exact-oracle
