CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra -frounding-math
BUILD ?= ../../.lake/literals

all: $(BUILD)/strtod-oracle $(BUILD)/strtold-oracle $(BUILD)/shortest-oracle

$(BUILD)/strtod-oracle: strtod_oracle.c
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ strtod_oracle.c -lm

# strtold at the x87 format (exits 5 where long double is not x87).
$(BUILD)/strtold-oracle: strtold_oracle.c
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ strtold_oracle.c -lm

$(BUILD)/shortest-oracle: shortest_oracle.c
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ shortest_oracle.c -lm

clean:
	rm -f $(BUILD)/strtod-oracle $(BUILD)/strtold-oracle $(BUILD)/shortest-oracle
