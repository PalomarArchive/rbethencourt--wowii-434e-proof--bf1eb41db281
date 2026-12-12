module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Range

/-!
# Decidable Finite Footprint Certificate for `e ∈ {4, 5, 6, 7}`

For `e ∈ {4, 5, 6, 7}`, we encode the intersection of `N_G[v]` with `Q[0..e]` and `R[0..e]`
as two bitmasks `xq, xr : Nat` (bits `0..e`). Every valid footprint satisfies:
1. Bit `0` agrees (`(xq &&& 1 == 1) == (xr &&& 1 == 1)`), since `q_0 = r_0 = c`.
2. `xq` has span `≤ 2` (all set bits lie in `{a, a+1, a+2}` for some `a`).
3. `xr` has span `≤ 2`.
4. Cross-distance constraint: for every `i ≥ 1` in `xq` and `j ≥ 0` in `xr`, `j ≤ i ∧ i ≤ j + 2`.

We verify purely by kernel reduction (`decide`, zero `native_decide`, zero extra axioms) that for
every valid footprint `(xq, xr)` with `e ∈ {4, 5, 6, 7}`, our explicit witness generator produces
a guaranteed-independent subset `(iq, ir)` of `(Q[1..e] ∪ R[0..e]) \ N_G[v]` such that either:
- its guaranteed neighborhood inside `S₀` has size `≥ e - 1`, or
- its guaranteed neighborhood inside `S₀` has size `≥ e - 2`, `r_e ∉ ir`, `xq` contains some
  `i ≥ 2`, and every vertex of `Q[1..e] ∪ R[0..e-1]` has path distance `≤ e - 1` from `v`
  (allowing us to add a vertex `s` with `dist(v, s) ≥ r + 1` and its `c`-geodesic predecessor).
-/

@[expose] public section

namespace WOWII434e.Footprint

/-- Bit test `i ∈ mask`. -/
@[inline] def hasBit (mask i : ℕ) : Bool := (mask >>> i) &&& 1 == 1

/-- Whether `mask` is supported on `0..e` and has span `≤ 2`. -/
def isSpanLe2 (e mask : ℕ) : Bool :=
  (List.range (e + 1)).all fun i =>
    !hasBit mask i ||
      (List.range (e + 1)).all fun j =>
        !hasBit mask j || (i ≤ j + 2 && j ≤ i + 2)

/-- List of all bitmasks on `0..e` with span `≤ 2`. -/
def validSpans (e : ℕ) : List ℕ :=
  0 :: ((List.range (e + 1)).flatMap fun a =>
    let b0 := 1 <<< a
    let l1 := if a + 1 ≤ e then [b0 ||| (1 <<< (a + 1))] else []
    let l2 := if a + 2 ≤ e then
      [b0 ||| (1 <<< (a + 2)), b0 ||| (1 <<< (a + 1)) ||| (1 <<< (a + 2))]
    else []
    b0 :: (l1 ++ l2))

/-- Cross-distance compatibility between `xq` and `xr` on `0..e`. -/
def validPair (e xq xr : ℕ) : Bool :=
  (hasBit xq 0 == hasBit xr 0) &&
  (List.range e).all fun i' =>
    let i := i' + 1
    !hasBit xq i ||
      (List.range (e + 1)).all fun j =>
        !hasBit xr j || (j ≤ i && i ≤ j + 2)

/-- Whether `(iq, ir)` is a guaranteed-independent subset of `(Q[1..e] ∪ R[0..e]) \ (xq, xr)`. -/
def isSafeIndep (e xq xr iq ir : ℕ) : Bool :=
  !hasBit iq 0 &&
  (List.range (e + 1)).all (fun i =>
    !hasBit iq i || (!hasBit xq i && !hasBit iq (i + 1) && (i == 0 || !hasBit ir (i - 1)))) &&
  (List.range (e + 1)).all (fun j =>
    !hasBit ir j || (!hasBit xr j && !hasBit ir (j + 1))) &&
  -- ensure no bits above `e`
  (iq >>> (e + 1) == 0) && (ir >>> (e + 1) == 0)

/-- Whether `q_i` (`1 ≤ i ≤ e`) is a guaranteed neighbor in `S₀` of `(iq, ir)`. -/
def isQNbhd (e xq iq ir i : ℕ) : Bool :=
  1 ≤ i && i ≤ e && !hasBit xq i && !hasBit iq i &&
  ((1 < i && hasBit iq (i - 1)) || (i < e && hasBit iq (i + 1)) || (i == 1 && hasBit ir 0))

/-- Whether `r_j` (`0 ≤ j ≤ e`) is a guaranteed neighbor in `S₀` of `(iq, ir)`. -/
def isRNbhd (e xr iq ir j : ℕ) : Bool :=
  j ≤ e && !hasBit xr j && !hasBit ir j &&
  ((0 < j && hasBit ir (j - 1)) || (j < e && hasBit ir (j + 1)) || (j == 0 && hasBit iq 1))

/-- Count of guaranteed neighbors of `(iq, ir)` in `S₀`. -/
def guarNbhdCount (e xq xr iq ir : ℕ) : ℕ :=
  ((List.range (e + 1)).filter (isQNbhd e xq iq ir)).length +
  ((List.range (e + 1)).filter (isRNbhd e xr iq ir)).length

/-- Distance upper bound along the path `q_e - ... - q_1 - r_0 - ... - r_e` from `N[v]`. -/
def distQRLe (e xq xr : ℕ) (isQ : Bool) (idx bound : ℕ) : Bool :=
  let pos : ℤ := if isQ then -(idx : ℤ) else (idx : ℤ)
  (List.range e).any (fun i' =>
    let i := i' + 1
    hasBit xq i && (1 + Int.natAbs (pos - (-(i : ℤ))) ≤ bound)) ||
  (List.range (e + 1)).any (fun j =>
    hasBit xr j && (1 + Int.natAbs (pos - (j : ℤ)) ≤ bound))

/-- Fallback condition: `v` hits some `q_i` (`i ≥ 2`), every vertex of `Q[1..e] ∪ R[0..e-1]` has
path distance `≤ e - 1` from `v`, and `r_e ∉ ir`. -/
def fallbackOK (e xq xr ir : ℕ) : Bool :=
  !hasBit ir e &&
  (List.range (e + 1)).any (fun i => 2 ≤ i && hasBit xq i) &&
  (List.range e).all (fun i' => distQRLe e xq xr true (i' + 1) (e - 1)) &&
  (List.range e).all (fun j => distQRLe e xq xr false j (e - 1))

/-- Check whether candidate `(iq, ir)` succeeds (either direct `e - 1` or fallback `e - 2`). -/
def candSucceeds (e xq xr iq ir : ℕ) : Bool :=
  isSafeIndep e xq xr iq ir &&
  (e - 1 ≤ guarNbhdCount e xq xr iq ir ||
    (e - 2 ≤ guarNbhdCount e xq xr iq ir && fallbackOK e xq xr ir))

/-- Extract contiguous runs `[a, b]` of set bits in `mask` within `[lo, hi]`. -/
def getRuns (mask lo hi : ℕ) : List (ℕ × ℕ) :=
  let rec go (i fuel : ℕ) (cur : Option (ℕ × ℕ)) (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
    match fuel with
    | 0 => match cur with | none => acc | some r => r :: acc
    | fuel' + 1 =>
      if hasBit mask i then
        match cur with
        | none => go (i + 1) fuel' (some (i, i)) acc
        | some (a, _) => go (i + 1) fuel' (some (a, i)) acc
      else
        match cur with
        | none => go (i + 1) fuel' none acc
        | some r => go (i + 1) fuel' none (r :: acc)
  go lo (hi + 1 - lo) none []

/-- Build mod-3 bitmask on `[a, b]` starting at `a + off`. -/
def stride3Mask (a b off : ℕ) : ℕ :=
  let m := (List.range (b + 1 - a)).foldl (fun acc d =>
    if d ≥ off && (d - off) % 3 == 0 then acc ||| (1 <<< (a + d)) else acc) 0
  if m == 0 && a ≤ b then 1 <<< a else m

/-- Generate candidate independent masks for `Q[1..e]` or `R[0..e]`. -/
def segMasks (mask lo hi : ℕ) : List ℕ :=
  (getRuns mask lo hi).foldl (fun acc (a, b) =>
    let m0 := stride3Mask a b 0
    let m1 := stride3Mask a b 1
    acc.flatMap fun x => if m0 == m1 then [x ||| m0] else [x ||| m0, x ||| m1]) [0]

/-- Deterministic candidate generator for `(iq, ir)`. -/
def candidates (e xq xr : ℕ) : List (ℕ × ℕ) :=
  let sq := (((1 <<< (e + 1)) - 1) ^^^ 1) &&& ((((1 <<< (e + 1)) - 1) ^^^ xq))
  let sr := ((1 <<< (e + 1)) - 1) &&& ((((1 <<< (e + 1)) - 1) ^^^ xr))
  let mod3Q := [0, 1, 2].map fun r =>
    (List.range e).foldl (fun acc i' =>
      let i := i' + 1
      if hasBit sq i && i % 3 == r then acc ||| (1 <<< i) else acc) 0
  let mod3R := [0, 1, 2].map fun r =>
    (List.range (e + 1)).foldl (fun acc j =>
      if hasBit sr j && j % 3 == r then acc ||| (1 <<< j) else acc) 0
  let segQ := segMasks sq 1 e
  let segR := segMasks sr 0 e
  let allQ := mod3Q ++ segQ
  let allR := mod3R ++ segR
  allQ.flatMap fun iq0 =>
    allR.flatMap fun ir0 =>
      let dropQ := iq0 &&& ((((1 <<< (e + 2)) - 1) ^^^ (ir0 <<< 1)))
      let dropR := ir0 &&& ((((1 <<< (e + 2)) - 1) ^^^ (iq0 >>> 1)))
      [(dropQ, ir0), (iq0, dropR)]

/-- Check that a valid pair `(xq, xr)` has a succeeding candidate. -/
def pairOK (e xq xr : ℕ) : Bool :=
  !validPair e xq xr || (candidates e xq xr).any fun (iq, ir) => candSucceeds e xq xr iq ir

/-- Check ALL valid footprint pairs for a given `e`. -/
def checkAll (e : ℕ) : Bool :=
  (validSpans e).all fun xq =>
    (validSpans e).all fun xr =>
      pairOK e xq xr

theorem checkAll_4 : checkAll 4 = true := by decide
theorem checkAll_5 : checkAll 5 = true := by decide
theorem checkAll_6 : checkAll 6 = true := by decide
theorem checkAll_7 : checkAll 7 = true := by decide

/-- Pure algebraic completeness: every bitmask `m < 2^(e+1)` with `isSpanLe2 e m = true`
belongs to `validSpans e`. -/
lemma mem_validSpans_of_isSpanLe2 {e m : ℕ} (hm_lt : m < 1 <<< (e + 1))
    (hspan : isSpanLe2 e m = true) : m ∈ validSpans e := by
  by_cases hm0 : m = 0
  · subst hm0; exact List.mem_cons_self ..
  · -- Collect the nonempty finset of set bits of `m` in `0..e`
    have hbit_eq : ∀ i, hasBit m i = m.testBit i := by
      intro i
      unfold hasBit Nat.testBit
      rw [Nat.and_one_is_mod]
      have hmod : (m >>> i) % 2 = 0 ∨ (m >>> i) % 2 = 1 := by omega
      rcases hmod with h | h <;> simp [h]
    have hgt_false : ∀ i, e + 1 ≤ i → m.testBit i = false := by
      intro i hi
      apply Nat.testBit_lt_two_pow
      have hpow : 1 <<< (e + 1) = 2 ^ (e + 1) := by simp [Nat.shiftLeft_eq]
      have hle : 2 ^ (e + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
      omega
    let S : Finset ℕ := (Finset.range (e + 1)).filter fun i => m.testBit i = true
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hm0
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      by_cases hi : i < e + 1
      · by_contra htrue
        have ht : m.testBit i = true := by cases h : m.testBit i <;> simp_all
        have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ht⟩
        rw [hempty] at hmem; simp at hmem
      · exact hgt_false i (by omega)
    let a := S.min' hSne
    have haS : a ∈ S := Finset.min'_mem S hSne
    have ha_le : a ≤ e := by
      have := (Finset.mem_filter.mp haS).1
      rw [Finset.mem_range] at this; omega
    have ha_bit : m.testBit a = true := (Finset.mem_filter.mp haS).2
    have hle_a : ∀ i, m.testBit i = true → a ≤ i ∧ i ≤ a + 2 ∧ i ≤ e := by
      intro i hi
      have hi_le : i ≤ e := by
        by_contra hgt
        have := hgt_false i (by omega)
        simp [this] at hi
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi⟩
      have h1 : a ≤ i := Finset.min'_le S i hiS
      unfold isSpanLe2 at hspan
      rw [List.all_eq_true] at hspan
      have hsp1 := hspan a (List.mem_range.mpr (by omega))
      rw [hbit_eq a, ha_bit] at hsp1
      simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at hsp1
      have hsp2 := hsp1 i (List.mem_range.mpr (by omega))
      rw [hbit_eq i, hi] at hsp2
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hsp2
      exact ⟨h1, hsp2.2, hi_le⟩
    have hmem_inner : ∀ x, x ∈ (if a + 1 ≤ e then [(1 <<< a) ||| (1 <<< (a + 1))] else []) ++
        (if a + 2 ≤ e then [(1 <<< a) ||| (1 <<< (a + 2)),
          (1 <<< a) ||| (1 <<< (a + 1)) ||| (1 <<< (a + 2))] else []) →
        x ∈ validSpans e := by
      intro x hx
      unfold validSpans
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩)
      exact List.mem_cons_of_mem _ hx
    have hbit_shift : ∀ k i : ℕ, (1 <<< k).testBit i = decide (i = k) := by
      intro k i
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases h : k = i <;> simp [h, eq_comm]
    cases hb1 : m.testBit (a + 1) <;> cases hb2 : m.testBit (a + 2)
    · -- Only bit `a` is set: `m = 1 <<< a`
      have hm_eq : m = 1 <<< a := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [hbit_shift]
        by_cases hia : i = a
        · subst hia; simp [ha_bit]
        · simp only [hia, decide_false]
          cases hmi : m.testBit i with
          | false => rfl
          | true =>
            obtain ⟨h1, h2, _⟩ := hle_a i hmi
            have : i = a + 1 ∨ i = a + 2 := by omega
            rcases this with rfl | rfl <;> simp_all
      rw [hm_eq]
      unfold validSpans
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega),
        List.mem_cons_self ..⟩)
    · -- Bits `a` and `a + 2` are set
      have ha2 : a + 2 ≤ e := (hle_a (a + 2) hb2).2.2
      have hm_eq : m = (1 <<< a) ||| (1 <<< (a + 2)) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_or, hbit_shift, hbit_shift]
        by_cases hia : i = a
        · subst hia; simp [ha_bit]
        · by_cases hi2 : i = a + 2
          · subst hi2; simp [hb2]
          · simp only [hia, hi2, decide_false, Bool.or_self]
            cases hmi : m.testBit i with
            | false => rfl
            | true =>
              obtain ⟨h1, h2, _⟩ := hle_a i hmi
              have : i = a + 1 := by omega
              subst this; simp_all
      rw [hm_eq]
      apply hmem_inner
      exact List.mem_append_right _ (by simp [ha2])
    · -- Bits `a` and `a + 1` are set
      have ha1 : a + 1 ≤ e := (hle_a (a + 1) hb1).2.2
      have hm_eq : m = (1 <<< a) ||| (1 <<< (a + 1)) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_or, hbit_shift, hbit_shift]
        by_cases hia : i = a
        · subst hia; simp [ha_bit]
        · by_cases hi1 : i = a + 1
          · subst hi1; simp [hb1]
          · simp only [hia, hi1, decide_false, Bool.or_self]
            cases hmi : m.testBit i with
            | false => rfl
            | true =>
              obtain ⟨h1, h2, _⟩ := hle_a i hmi
              have : i = a + 2 := by omega
              subst this; simp_all
      rw [hm_eq]
      apply hmem_inner
      exact List.mem_append_left _ (by simp [ha1])
    · -- Bits `a`, `a + 1`, `a + 2` are set
      have ha2 : a + 2 ≤ e := (hle_a (a + 2) hb2).2.2
      have hm_eq : m = (1 <<< a) ||| (1 <<< (a + 1)) ||| (1 <<< (a + 2)) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_or, Nat.testBit_or, hbit_shift, hbit_shift, hbit_shift]
        by_cases hia : i = a
        · subst hia; simp [ha_bit]
        · by_cases hi1 : i = a + 1
          · subst hi1; simp [hb1]
          · by_cases hi2 : i = a + 2
            · subst hi2; simp [hb2]
            · simp only [hia, hi1, hi2, decide_false, Bool.or_self]
              cases hmi : m.testBit i with
              | false => rfl
              | true =>
                obtain ⟨h1, h2, _⟩ := hle_a i hmi
                omega
      rw [hm_eq]
      apply hmem_inner
      exact List.mem_append_right _ (by simp [ha2])

/-- Master decidable certificate for `e ∈ {4, 5, 6, 7}`:
for ANY `xq, xr < 2^(e+1)` satisfying `isSpanLe2` and `validPair`, there exist `(iq, ir)` with
`candSucceeds e xq xr iq ir = true`. -/
lemma exists_candSucceeds_of_mem_4567 {e xq xr : ℕ}
    (he : e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7)
    (hxq_lt : xq < 1 <<< (e + 1)) (hxr_lt : xr < 1 <<< (e + 1))
    (hxq_span : isSpanLe2 e xq = true) (hxr_span : isSpanLe2 e xr = true)
    (hvp : validPair e xq xr = true) :
    ∃ iq ir : ℕ, candSucceeds e xq xr iq ir = true := by
  have hall : checkAll e = true := by
    rcases he with rfl | rfl | rfl | rfl
    · exact checkAll_4
    · exact checkAll_5
    · exact checkAll_6
    · exact checkAll_7
  have hmem_xq : xq ∈ validSpans e := mem_validSpans_of_isSpanLe2 hxq_lt hxq_span
  have hmem_xr : xr ∈ validSpans e := mem_validSpans_of_isSpanLe2 hxr_lt hxr_span
  unfold checkAll at hall
  rw [List.all_eq_true] at hall
  have h2 := hall xq hmem_xq
  rw [List.all_eq_true] at h2
  have h3 := h2 xr hmem_xr
  unfold pairOK at h3
  simp only [hvp, Bool.not_true, Bool.false_or, List.any_eq_true] at h3
  obtain ⟨⟨iq, ir⟩, _, hs⟩ := h3
  exact ⟨iq, ir, hs⟩

end WOWII434e.Footprint
