CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra -frounding-math
BUILD ?= ../.lake/literals

all: $(BUILD)/strtod-oracle $(BUILD)/strtold-oracle $(BUILD)/strtof128-oracle $(BUILD)/shortest-oracle $(BUILD)/printf-oracle

$(BUILD)/strtod-oracle: strtod_oracle.c
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ strtod_oracle.c -lm

# strtold at the x87 format (exits 5 where long double is not x87).
$(BUILD)/strtold-oracle: strtold_oracle.c
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ strtold_oracle.c -lm

# binary128: strtold where long double is binary128 (AArch64), strtof128
# elsewhere (exits 5 where neither exists).
$(BUILD)/strtof128-oracle: strtof128_oracle.c
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ strtof128_oracle.c -lm

$(BUILD)/shortest-oracle: shortest_oracle.c
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ shortest_oracle.c -lm

# snprintf of double, float, long double (x87 or binary128) and binary128
# (strfromf128 where long double is not binary128).
$(BUILD)/printf-oracle: printf_oracle.c
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -Wno-format-nonliteral -o $@ printf_oracle.c -lm

clean:
	rm -f $(BUILD)/strtod-oracle $(BUILD)/strtold-oracle $(BUILD)/strtof128-oracle $(BUILD)/shortest-oracle $(BUILD)/printf-oracle
