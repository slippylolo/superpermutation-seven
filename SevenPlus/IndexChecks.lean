import SevenPlus.IndexRules
namespace Seven.Index

def verified (start n : Nat) := ∀ i, start ≤ i → i < start+n → test i = true
theorem unpackBatch (s n : Nat) (h : batch s n = true) : verified s n := by
  induction n with
  | zero => unfold verified; omega
  | succ n ih =>
    rw [batch, Bool.and_eq_true] at h
    intro i lo hi
    by_cases eq : i = s+n
    · rw [eq]; exact h.1
    · exact ih h.2 i lo (by omega)

theorem join (s n m : Nat) (a : verified s n) (b : verified (s+n) m) :
    verified s (n+m) := by
  intro i lo hi
  by_cases h : i < s+n
  · exact a i lo h
  · exact b i (by omega) (by omega)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem b0_78 : verified 0 78 := unpackBatch 0 78 (by decide +kernel)
private theorem b78_79 : verified 78 79 := unpackBatch 78 79 (by decide +kernel)
private theorem b0_157 : verified 0 157 := join 0 78 79 b0_78 b78_79
private theorem b157_79 : verified 157 79 := unpackBatch 157 79 (by decide +kernel)
private theorem b236_79 : verified 236 79 := unpackBatch 236 79 (by decide +kernel)
private theorem b157_158 : verified 157 158 := join 157 79 79 b157_79 b236_79
private theorem b0_315 : verified 0 315 := join 0 157 158 b0_157 b157_158
private theorem b315_78 : verified 315 78 := unpackBatch 315 78 (by decide +kernel)
private theorem b393_79 : verified 393 79 := unpackBatch 393 79 (by decide +kernel)
private theorem b315_157 : verified 315 157 := join 315 78 79 b315_78 b393_79
private theorem b472_79 : verified 472 79 := unpackBatch 472 79 (by decide +kernel)
private theorem b551_79 : verified 551 79 := unpackBatch 551 79 (by decide +kernel)
private theorem b472_158 : verified 472 158 := join 472 79 79 b472_79 b551_79
private theorem b315_315 : verified 315 315 := join 315 157 158 b315_157 b472_158
private theorem b0_630 : verified 0 630 := join 0 315 315 b0_315 b315_315
private theorem b630_78 : verified 630 78 := unpackBatch 630 78 (by decide +kernel)
private theorem b708_79 : verified 708 79 := unpackBatch 708 79 (by decide +kernel)
private theorem b630_157 : verified 630 157 := join 630 78 79 b630_78 b708_79
private theorem b787_79 : verified 787 79 := unpackBatch 787 79 (by decide +kernel)
private theorem b866_79 : verified 866 79 := unpackBatch 866 79 (by decide +kernel)
private theorem b787_158 : verified 787 158 := join 787 79 79 b787_79 b866_79
private theorem b630_315 : verified 630 315 := join 630 157 158 b630_157 b787_158
private theorem b945_78 : verified 945 78 := unpackBatch 945 78 (by decide +kernel)
private theorem b1023_79 : verified 1023 79 := unpackBatch 1023 79 (by decide +kernel)
private theorem b945_157 : verified 945 157 := join 945 78 79 b945_78 b1023_79
private theorem b1102_79 : verified 1102 79 := unpackBatch 1102 79 (by decide +kernel)
private theorem b1181_79 : verified 1181 79 := unpackBatch 1181 79 (by decide +kernel)
private theorem b1102_158 : verified 1102 158 := join 1102 79 79 b1102_79 b1181_79
private theorem b945_315 : verified 945 315 := join 945 157 158 b945_157 b1102_158
private theorem b630_630 : verified 630 630 := join 630 315 315 b630_315 b945_315
private theorem b0_1260 : verified 0 1260 := join 0 630 630 b0_630 b630_630
private theorem b1260_78 : verified 1260 78 := unpackBatch 1260 78 (by decide +kernel)
private theorem b1338_79 : verified 1338 79 := unpackBatch 1338 79 (by decide +kernel)
private theorem b1260_157 : verified 1260 157 := join 1260 78 79 b1260_78 b1338_79
private theorem b1417_79 : verified 1417 79 := unpackBatch 1417 79 (by decide +kernel)
private theorem b1496_79 : verified 1496 79 := unpackBatch 1496 79 (by decide +kernel)
private theorem b1417_158 : verified 1417 158 := join 1417 79 79 b1417_79 b1496_79
private theorem b1260_315 : verified 1260 315 := join 1260 157 158 b1260_157 b1417_158
private theorem b1575_78 : verified 1575 78 := unpackBatch 1575 78 (by decide +kernel)
private theorem b1653_79 : verified 1653 79 := unpackBatch 1653 79 (by decide +kernel)
private theorem b1575_157 : verified 1575 157 := join 1575 78 79 b1575_78 b1653_79
private theorem b1732_79 : verified 1732 79 := unpackBatch 1732 79 (by decide +kernel)
private theorem b1811_79 : verified 1811 79 := unpackBatch 1811 79 (by decide +kernel)
private theorem b1732_158 : verified 1732 158 := join 1732 79 79 b1732_79 b1811_79
private theorem b1575_315 : verified 1575 315 := join 1575 157 158 b1575_157 b1732_158
private theorem b1260_630 : verified 1260 630 := join 1260 315 315 b1260_315 b1575_315
private theorem b1890_78 : verified 1890 78 := unpackBatch 1890 78 (by decide +kernel)
private theorem b1968_79 : verified 1968 79 := unpackBatch 1968 79 (by decide +kernel)
private theorem b1890_157 : verified 1890 157 := join 1890 78 79 b1890_78 b1968_79
private theorem b2047_79 : verified 2047 79 := unpackBatch 2047 79 (by decide +kernel)
private theorem b2126_79 : verified 2126 79 := unpackBatch 2126 79 (by decide +kernel)
private theorem b2047_158 : verified 2047 158 := join 2047 79 79 b2047_79 b2126_79
private theorem b1890_315 : verified 1890 315 := join 1890 157 158 b1890_157 b2047_158
private theorem b2205_78 : verified 2205 78 := unpackBatch 2205 78 (by decide +kernel)
private theorem b2283_79 : verified 2283 79 := unpackBatch 2283 79 (by decide +kernel)
private theorem b2205_157 : verified 2205 157 := join 2205 78 79 b2205_78 b2283_79
private theorem b2362_79 : verified 2362 79 := unpackBatch 2362 79 (by decide +kernel)
private theorem b2441_79 : verified 2441 79 := unpackBatch 2441 79 (by decide +kernel)
private theorem b2362_158 : verified 2362 158 := join 2362 79 79 b2362_79 b2441_79
private theorem b2205_315 : verified 2205 315 := join 2205 157 158 b2205_157 b2362_158
private theorem b1890_630 : verified 1890 630 := join 1890 315 315 b1890_315 b2205_315
private theorem b1260_1260 : verified 1260 1260 := join 1260 630 630 b1260_630 b1890_630
private theorem b0_2520 : verified 0 2520 := join 0 1260 1260 b0_1260 b1260_1260
private theorem b2520_78 : verified 2520 78 := unpackBatch 2520 78 (by decide +kernel)
private theorem b2598_79 : verified 2598 79 := unpackBatch 2598 79 (by decide +kernel)
private theorem b2520_157 : verified 2520 157 := join 2520 78 79 b2520_78 b2598_79
private theorem b2677_79 : verified 2677 79 := unpackBatch 2677 79 (by decide +kernel)
private theorem b2756_79 : verified 2756 79 := unpackBatch 2756 79 (by decide +kernel)
private theorem b2677_158 : verified 2677 158 := join 2677 79 79 b2677_79 b2756_79
private theorem b2520_315 : verified 2520 315 := join 2520 157 158 b2520_157 b2677_158
private theorem b2835_78 : verified 2835 78 := unpackBatch 2835 78 (by decide +kernel)
private theorem b2913_79 : verified 2913 79 := unpackBatch 2913 79 (by decide +kernel)
private theorem b2835_157 : verified 2835 157 := join 2835 78 79 b2835_78 b2913_79
private theorem b2992_79 : verified 2992 79 := unpackBatch 2992 79 (by decide +kernel)
private theorem b3071_79 : verified 3071 79 := unpackBatch 3071 79 (by decide +kernel)
private theorem b2992_158 : verified 2992 158 := join 2992 79 79 b2992_79 b3071_79
private theorem b2835_315 : verified 2835 315 := join 2835 157 158 b2835_157 b2992_158
private theorem b2520_630 : verified 2520 630 := join 2520 315 315 b2520_315 b2835_315
private theorem b3150_78 : verified 3150 78 := unpackBatch 3150 78 (by decide +kernel)
private theorem b3228_79 : verified 3228 79 := unpackBatch 3228 79 (by decide +kernel)
private theorem b3150_157 : verified 3150 157 := join 3150 78 79 b3150_78 b3228_79
private theorem b3307_79 : verified 3307 79 := unpackBatch 3307 79 (by decide +kernel)
private theorem b3386_79 : verified 3386 79 := unpackBatch 3386 79 (by decide +kernel)
private theorem b3307_158 : verified 3307 158 := join 3307 79 79 b3307_79 b3386_79
private theorem b3150_315 : verified 3150 315 := join 3150 157 158 b3150_157 b3307_158
private theorem b3465_78 : verified 3465 78 := unpackBatch 3465 78 (by decide +kernel)
private theorem b3543_79 : verified 3543 79 := unpackBatch 3543 79 (by decide +kernel)
private theorem b3465_157 : verified 3465 157 := join 3465 78 79 b3465_78 b3543_79
private theorem b3622_79 : verified 3622 79 := unpackBatch 3622 79 (by decide +kernel)
private theorem b3701_79 : verified 3701 79 := unpackBatch 3701 79 (by decide +kernel)
private theorem b3622_158 : verified 3622 158 := join 3622 79 79 b3622_79 b3701_79
private theorem b3465_315 : verified 3465 315 := join 3465 157 158 b3465_157 b3622_158
private theorem b3150_630 : verified 3150 630 := join 3150 315 315 b3150_315 b3465_315
private theorem b2520_1260 : verified 2520 1260 := join 2520 630 630 b2520_630 b3150_630
private theorem b3780_78 : verified 3780 78 := unpackBatch 3780 78 (by decide +kernel)
private theorem b3858_79 : verified 3858 79 := unpackBatch 3858 79 (by decide +kernel)
private theorem b3780_157 : verified 3780 157 := join 3780 78 79 b3780_78 b3858_79
private theorem b3937_79 : verified 3937 79 := unpackBatch 3937 79 (by decide +kernel)
private theorem b4016_79 : verified 4016 79 := unpackBatch 4016 79 (by decide +kernel)
private theorem b3937_158 : verified 3937 158 := join 3937 79 79 b3937_79 b4016_79
private theorem b3780_315 : verified 3780 315 := join 3780 157 158 b3780_157 b3937_158
private theorem b4095_78 : verified 4095 78 := unpackBatch 4095 78 (by decide +kernel)
private theorem b4173_79 : verified 4173 79 := unpackBatch 4173 79 (by decide +kernel)
private theorem b4095_157 : verified 4095 157 := join 4095 78 79 b4095_78 b4173_79
private theorem b4252_79 : verified 4252 79 := unpackBatch 4252 79 (by decide +kernel)
private theorem b4331_79 : verified 4331 79 := unpackBatch 4331 79 (by decide +kernel)
private theorem b4252_158 : verified 4252 158 := join 4252 79 79 b4252_79 b4331_79
private theorem b4095_315 : verified 4095 315 := join 4095 157 158 b4095_157 b4252_158
private theorem b3780_630 : verified 3780 630 := join 3780 315 315 b3780_315 b4095_315
private theorem b4410_78 : verified 4410 78 := unpackBatch 4410 78 (by decide +kernel)
private theorem b4488_79 : verified 4488 79 := unpackBatch 4488 79 (by decide +kernel)
private theorem b4410_157 : verified 4410 157 := join 4410 78 79 b4410_78 b4488_79
private theorem b4567_79 : verified 4567 79 := unpackBatch 4567 79 (by decide +kernel)
private theorem b4646_79 : verified 4646 79 := unpackBatch 4646 79 (by decide +kernel)
private theorem b4567_158 : verified 4567 158 := join 4567 79 79 b4567_79 b4646_79
private theorem b4410_315 : verified 4410 315 := join 4410 157 158 b4410_157 b4567_158
private theorem b4725_78 : verified 4725 78 := unpackBatch 4725 78 (by decide +kernel)
private theorem b4803_79 : verified 4803 79 := unpackBatch 4803 79 (by decide +kernel)
private theorem b4725_157 : verified 4725 157 := join 4725 78 79 b4725_78 b4803_79
private theorem b4882_79 : verified 4882 79 := unpackBatch 4882 79 (by decide +kernel)
private theorem b4961_79 : verified 4961 79 := unpackBatch 4961 79 (by decide +kernel)
private theorem b4882_158 : verified 4882 158 := join 4882 79 79 b4882_79 b4961_79
private theorem b4725_315 : verified 4725 315 := join 4725 157 158 b4725_157 b4882_158
private theorem b4410_630 : verified 4410 630 := join 4410 315 315 b4410_315 b4725_315
private theorem b3780_1260 : verified 3780 1260 := join 3780 630 630 b3780_630 b4410_630
private theorem b2520_2520 : verified 2520 2520 := join 2520 1260 1260 b2520_1260 b3780_1260
private theorem b0_5040 : verified 0 5040 := join 0 2520 2520 b0_2520 b2520_2520
theorem checked (i : Nat) (h : i < 5040) : test i = true := b0_5040 i (Nat.zero_le _) h
end Seven.Index
