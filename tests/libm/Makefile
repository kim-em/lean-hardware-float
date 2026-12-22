CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra -frounding-math -fno-builtin
BUILD ?= ../.lake/libm

all: $(BUILD)/round-oracle

$(BUILD)/round-oracle: round_oracle.c
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@ round_oracle.c -lm

clean:
	rm -f $(BUILD)/round-oracle
