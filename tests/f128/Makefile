# The binary128 oracle (f128_oracle.c): `long double` on AArch64, where it
# is binary128; `__float128` on x86-64.  The runtime must honour fesetround
# and raise the IEEE flags; the driver checks this at startup and exits 4
# if not.
CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra
BUILD ?= ../../.lake/f128

$(BUILD)/f128-oracle: f128_oracle.c
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -frounding-math -fno-builtin -o $@ f128_oracle.c -lm

clean:
	rm -f $(BUILD)/f128-oracle
