# Compile with plain `lean`:   make -j4        (Lean 4.37.1; LEAN_PATH must contain Mathlib v4.37.1 and its dependencies)
# With an ordinary Lean installation use `lake exe cache get` and then `lake build` instead.
OUT ?= build
M := $(OUT)/NinePoint
export LEAN_PATH := $(LEAN_PATH):$(abspath $(OUT))
all: $(OUT)/NinePoint.olean
$(OUT)/NinePoint.olean: NinePoint.lean $(M)/Statement.olean
	lean -o $@ $<
$(M)/%.olean: NinePoint/%.lean
	@mkdir -p $(M)
	lean -o $@ $<
$(M)/Orders123.olean $(M)/Order4.olean: $(M)/Defs.olean
$(M)/Lower.olean: $(M)/Pairs.olean $(M)/Orders123.olean $(M)/Order4.olean
$(M)/Coord.olean: $(M)/Lower.olean
$(M)/Scale.olean: $(M)/Coord.olean
$(M)/Local.olean: $(M)/Scale.olean
$(M)/LocalMain.olean: $(M)/Local.olean
$(M)/Energy.olean: $(M)/Scale.olean $(M)/Gauge.olean
$(M)/Main.olean: $(M)/LocalMain.olean $(M)/Energy.olean
$(M)/Statement.olean: $(M)/Main.olean
.PHONY: all
