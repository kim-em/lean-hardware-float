# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The AArch64 hardware driver.  Needs only an ARMv8.0 assembler: the
# FEAT_FP16 and FEAT_BF16 encodings in ops.S are written with .inst.
CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra
OBJDUMP ?= objdump
BUILD ?= ../../../.lake/hw

$(BUILD)/a64float-hw: driver.c ops.S check-encodings.sh
	mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -o $@.tmp driver.c ops.S
	./check-encodings.sh $@.tmp $(OBJDUMP)
	mv $@.tmp $@

clean:
	rm -f $(BUILD)/a64float-hw $(BUILD)/a64float-hw.tmp

.PHONY: clean
