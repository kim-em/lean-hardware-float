CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra -frounding-math
BUILD ?= ../../.lake/literals

all: $(BUILD)/strtod-oracle $(BUILD)/shortest-oracle

$(BUILD)/strtod-oracle: strtod_oracle.c
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ strtod_oracle.c -lm

$(BUILD)/shortest-oracle: shortest_oracle.c
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ shortest_oracle.c -lm

clean:
	rm -f $(BUILD)/strtod-oracle $(BUILD)/shortest-oracle
