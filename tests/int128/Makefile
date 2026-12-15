# The runtime must honour fesetround and raise the IEEE flags (libgcc does,
# compiler-rt does not); the oracle checks this at startup and exits 4 if not.
CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra
BUILD ?= ../../.lake/int128

$(BUILD)/int128-oracle: int128_oracle.c
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -frounding-math -o $@ int128_oracle.c -lm

clean:
	rm -f $(BUILD)/int128-oracle
