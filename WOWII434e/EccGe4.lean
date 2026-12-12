module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import WOWII434e.Common
public import WOWII434e.Footprint

/-!
# Case `ecc(C) ≥ 4`

We prove that for every finite simple connected graph `G` with `e := ecc G G.center ≥ 4` and every
vertex `v`, there exist an independent set `A ⊆ W_v` and a neighborhood `N ⊆ W_v` of `A` with
`|N| ≥ e - 1`. Choosing `v` with `|W_v| ≤ SW(Gᶜ)` yields
$$i(G) \le \mathrm{SW}(G^c) - e + 2.$$
-/

@[expose] public section

namespace WOWII434e

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma sum_pow2_lt (n : ℕ) (f : ℕ → Bool) :
    ((Finset.range n).sum fun k => if f k then 2 ^ k else 0) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ]
    have h1 : (if f m then 2 ^ m else 0) ≤ 2 ^ m := by split_ifs <;> omega
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
    omega

private lemma testBit_add_two_pow_lt {s n i : ℕ} (hs : s < 2 ^ n) :
    (s + 2 ^ n).testBit i = if i = n then true else s.testBit i := by
  by_cases hin : i = n
  · subst hin
    simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : (s + 2 ^ i) / 2 ^ i = 1 := by
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hs]
    simp [hdiv]
  · simp only [hin, ↓reduceIte]
    by_cases hlt : i < n
    · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdvd : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      have heven : 2 ∣ 2 ^ (n - i) := by
        obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
        rw [hk, Nat.pow_succ]; exact dvd_mul_left 2 _
      have hdiv : (s + 2 ^ n) / 2 ^ i = s / 2 ^ i + 2 ^ (n - i) := by
        rw [hdvd, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      rw [hdiv]
      obtain ⟨k, hk⟩ := heven
      rw [hk]
      have hmod : (s / 2 ^ i + 2 * k) % 2 = (s / 2 ^ i) % 2 := by omega
      simp [hmod]
    · have hgt : n + 1 ≤ i := by omega
      have hpow : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hgt
      have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- Helper: bit test on a sum of distinct powers of `2` over `Fin (e + 1)`. -/
private lemma hasBit_sum_mask {e : ℕ} (P : Fin (e + 1) → Bool) (i : ℕ) :
    Footprint.hasBit (∑ k : Fin (e + 1), if P k then 1 <<< k.1 else 0) i =
      if h : i < e + 1 then P ⟨i, h⟩ else false := by
  have hbit_eq : ∀ m k, Footprint.hasBit m k = m.testBit k := by
    intro m k
    unfold Footprint.hasBit Nat.testBit
    rw [Nat.and_one_is_mod]
    have hmod : (m >>> k) % 2 = 0 ∨ (m >>> k) % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h]
  rw [hbit_eq]
  have hsum_eq : ∀ n : ℕ, ∀ f : ℕ → Bool,
      ((Finset.range n).sum fun k => if f k then 2 ^ k else 0).testBit i =
        if i < n then f i else false := by
    intro n f
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hlt := sum_pow2_lt n f
      by_cases hfn : f n = true
      · simp only [hfn, ↓reduceIte]
        rw [testBit_add_two_pow_lt hlt]
        by_cases hin : i = n
        · subst hin; simp [hfn]
        · simp only [hin, ↓reduceIte, ih]
          by_cases hlt' : i < n
          · have : i < n + 1 := by omega
            simp [hlt', this]
          · have : ¬(i < n + 1) := by omega
            simp [hlt', this]
      · have hfn' : f n = false := by cases h : f n <;> simp_all
        simp only [hfn', Bool.false_eq_true, ↓reduceIte, add_zero, ih]
        by_cases hin : i = n
        · subst hin; simp [hfn']
        · by_cases hlt' : i < n
          · have : i < n + 1 := by omega
            simp [hlt', this]
          · have : ¬(i < n + 1) := by omega
            simp [hlt', this]
  let g : ℕ → Bool := fun k => if hk : k < e + 1 then P ⟨k, hk⟩ else false
  have hfin_eq : (∑ k : Fin (e + 1), if P k then 1 <<< k.1 else 0) =
      (Finset.range (e + 1)).sum fun k => if g k then 2 ^ k else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => if g k then 2 ^ k else 0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.1 ≤ e := Nat.lt_succ_iff.mp k.2
    simp [g, hk, Nat.shiftLeft_eq]
  rw [hfin_eq, hsum_eq (e + 1) g]
  dsimp only [g]
  split_ifs with h <;> simp

private lemma sum_mask_lt {e : ℕ} (P : Fin (e + 1) → Bool) :
    (∑ k : Fin (e + 1), if P k then 1 <<< k.1 else 0) < 1 <<< (e + 1) := by
  have hpow : 1 <<< (e + 1) = 2 ^ (e + 1) := by simp [Nat.shiftLeft_eq]
  rw [hpow]
  let g : ℕ → Bool := fun k => if hk : k < e + 1 then P ⟨k, hk⟩ else false
  have hfin_eq : (∑ k : Fin (e + 1), if P k then 1 <<< k.1 else 0) =
      (Finset.range (e + 1)).sum fun k => if g k then 2 ^ k else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => if g k then 2 ^ k else 0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.1 ≤ e := Nat.lt_succ_iff.mp k.2
    simp [g, hk, Nat.shiftLeft_eq]
  rw [hfin_eq]
  exact sum_pow2_lt (e + 1) g

/-- Bundled pair of geodesics `q[0..e]` and `rp[0..e]` rooted at `c ∈ G.center` with the
Golden Cross-Distance Inequality. -/
private structure QRPaths (G : SimpleGraph α) (e : ℕ) where
  c : α
  u₀ : α
  q : Fin (e + 1) → α
  rp : Fin (e + 1) → α
  hcC : c ∈ G.center
  hu₀_ecc : distToSet G u₀ G.center = e
  hq_0 : q ⟨0, by omega⟩ = c
  hq_e : q ⟨e, by omega⟩ = u₀
  hrp_0 : rp ⟨0, by omega⟩ = c
  hq_adj : ∀ (i : ℕ) (hi : i < e), G.Adj (q ⟨i, by omega⟩) (q ⟨i + 1, by omega⟩)
  hrp_adj : ∀ (j : ℕ) (hj : j < e), G.Adj (rp ⟨j, by omega⟩) (rp ⟨j + 1, by omega⟩)
  hq_dist : ∀ i j : Fin (e + 1), G.dist (q i) (q j) = Int.natAbs ((i : ℤ) - (j : ℤ))
  hrp_dist : ∀ i j : Fin (e + 1), G.dist (rp i) (rp j) = Int.natAbs ((i : ℤ) - (j : ℤ))
  hcross_a : ∀ i j : Fin (e + 1), 1 ≤ i.1 → j.1 + 2 ≤ G.dist (q i) (rp j) + i.1
  hcross_b : ∀ i j : Fin (e + 1), i.1 ≤ G.dist (q i) (rp j) + j.1

private lemma QRPaths.disj {G : SimpleGraph α} {e : ℕ} (P : QRPaths G e)
    (i j : Fin (e + 1)) (hi1 : 1 ≤ i.1) : P.q i ≠ P.rp j := by
  intro heq
  have hd0 : G.dist (P.q i) (P.rp j) = 0 := by rw [heq, SimpleGraph.dist_self]
  have ha := P.hcross_a i j hi1
  have hb := P.hcross_b i j
  omega

private lemma QRPaths.cross_adj {G : SimpleGraph α} {e : ℕ} (P : QRPaths G e)
    (i j : Fin (e + 1)) (hi1 : 1 ≤ i.1) (hadj : G.Adj (P.q i) (P.rp j)) : i.1 = j.1 + 1 := by
  have hd1 : G.dist (P.q i) (P.rp j) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have ha := P.hcross_a i j hi1
  have hb := P.hcross_b i j
  omega

private lemma QRPaths.cross_dist2 {G : SimpleGraph α} {e : ℕ} (P : QRPaths G e)
    (i j : Fin (e + 1)) (hi1 : 1 ≤ i.1) (hd2 : G.dist (P.q i) (P.rp j) ≤ 2) :
    j.1 ≤ i.1 ∧ i.1 ≤ j.1 + 2 := by
  have ha := P.hcross_a i j hi1
  have hb := P.hcross_b i j
  omega

private lemma QRPaths.q_inj {G : SimpleGraph α} {e : ℕ} (P : QRPaths G e) :
    Function.Injective P.q := by
  intro i j heq
  have hd := P.hq_dist i j
  rw [heq, SimpleGraph.dist_self] at hd
  exact Fin.ext (by omega)

private lemma QRPaths.rp_inj {G : SimpleGraph α} {e : ℕ} (P : QRPaths G e) :
    Function.Injective P.rp := by
  intro i j heq
  have hd := P.hrp_dist i j
  rw [heq, SimpleGraph.dist_self] at hd
  exact Fin.ext (by omega)

private lemma exists_QRPaths {G : SimpleGraph α} (h : G.Connected)
    (he4 : 4 ≤ ecc G G.center) : Nonempty (QRPaths G (ecc G G.center)) := by
  classical
  have : Nonempty α := h.nonempty
  set e := ecc G G.center
  set r := natRadius G
  have her : e ≤ r := ecc_center_le_natRadius h
  obtain ⟨u₀, _, hu₀_ecc⟩ := exists_distToSet_eq_ecc (G := G) (S := G.center) (by omega)
  obtain ⟨c, hcC, hc_dist⟩ :=
    exists_mem_dist_eq_distToSet (G := G) (SimpleGraph.center_nonempty (G := G)) u₀
  have hdist_cu₀ : G.dist c u₀ = e := by rw [SimpleGraph.dist_comm]; omega
  obtain ⟨q0, hq0_0, hq0_last, hq0_adj, hq0_dist⟩ := exists_shortest_path_fun h c u₀
  let q : Fin (e + 1) → α := fun i => q0 ⟨i.1, by omega⟩
  have hq_0 : q ⟨0, by omega⟩ = c := hq0_0
  have hq_e : q ⟨e, by omega⟩ = u₀ := by
    change q0 ⟨e, _⟩ = u₀
    convert hq0_last using 2
    exact Fin.ext hdist_cu₀.symm
  have hq_adj : ∀ (i : ℕ) (hi : i < e), G.Adj (q ⟨i, by omega⟩) (q ⟨i + 1, by omega⟩) :=
    fun i hi => hq0_adj i (by omega)
  have hq_dist : ∀ i j : Fin (e + 1), G.dist (q i) (q j) = Int.natAbs ((i : ℤ) - (j : ℤ)) :=
    fun i j => hq0_dist ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  have hq1_notC : q ⟨1, by omega⟩ ∉ G.center := by
    intro hC
    have h1 := distToSet_le_dist_of_mem (G := G) hC u₀
    have h2 : G.dist u₀ (q ⟨1, by omega⟩) = e - 1 := by
      have hd := hq_dist ⟨1, by omega⟩ ⟨e, by omega⟩
      rw [hq_e, SimpleGraph.dist_comm] at hd
      simp only [Fin.val_mk] at hd
      omega
    omega
  obtain ⟨y, hy_dist⟩ := exists_dist_ge_succ_natRadius_of_not_mem_center h hq1_notC
  have hdist_cy_le : G.dist c y ≤ r := by
    have h1 := dist_le_natEccent (G := G) c y
    have h2 := (mem_center_iff_natEccent h c).mp hcC
    omega
  have hdist_cq1 : G.dist c (q ⟨1, by omega⟩) = 1 := by
    have hd := hq_dist ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [hq_0] at hd
    simp only [Fin.val_mk] at hd
    omega
  have hdist_cy : G.dist c y = r := by
    have htri := dist_triangle_connected h (q ⟨1, by omega⟩) c y
    rw [SimpleGraph.dist_comm (u := q ⟨1, by omega⟩) (v := c)] at htri
    omega
  obtain ⟨R0, hR0_0, hR0_last, hR0_adj, hR0_dist⟩ := exists_shortest_path_fun h c y
  let rp : Fin (e + 1) → α := fun j => R0 ⟨j.1, by omega⟩
  have hrp_0 : rp ⟨0, by omega⟩ = c := hR0_0
  have hrp_adj : ∀ (j : ℕ) (hj : j < e), G.Adj (rp ⟨j, by omega⟩) (rp ⟨j + 1, by omega⟩) :=
    fun j hj => hR0_adj j (by omega)
  have hrp_dist : ∀ i j : Fin (e + 1), G.dist (rp i) (rp j) = Int.natAbs ((i : ℤ) - (j : ℤ)) :=
    fun i j => hR0_dist ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  refine ⟨⟨c, u₀, q, rp, hcC, hu₀_ecc, hq_0, hq_e, hrp_0, hq_adj, hrp_adj, hq_dist, hrp_dist, ?_, ?_⟩⟩
  · intro i j hi1
    have h1 : G.dist (q ⟨1, by omega⟩) (q i) = i.1 - 1 := by
      have hd := hq_dist ⟨1, by omega⟩ i
      simp only [Fin.val_mk] at hd
      omega
    have h2 : G.dist (rp j) y = r - j.1 := by
      have hd := hR0_dist ⟨j.1, by omega⟩ ⟨G.dist c y, by omega⟩
      rw [hR0_last] at hd
      simp only [Fin.val_mk] at hd
      change G.dist (rp j) y = _ at hd
      omega
    have htri1 := dist_triangle_connected h (q ⟨1, by omega⟩) (q i) y
    have htri2 := dist_triangle_connected h (q i) (rp j) y
    omega
  · intro i j
    have h1 : G.dist c (q i) = i.1 := by
      have hd := hq_dist ⟨0, by omega⟩ i
      rw [hq_0] at hd
      simp only [Fin.val_mk] at hd
      omega
    have h2 : G.dist c (rp j) = j.1 := by
      have hd := hrp_dist ⟨0, by omega⟩ j
      rw [hrp_0] at hd
      simp only [Fin.val_mk] at hd
      omega
    have htri := dist_triangle_connected h c (rp j) (q i)
    rw [SimpleGraph.dist_comm (u := rp j) (v := q i)] at htri
    omega

/-- Branch 1: `e ≥ 8`, proved by mod-3 double counting on `q_e - ... - q_1 - r_0 - ... - r_e`. -/
private lemma drop_of_ge_eight {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected)
    {e : ℕ} (he8 : 8 ≤ e) (P : QRPaths G e) (v : α) :
    ∃ A N : Finset α, A ⊆ nonClosedNbhd G v ∧ G.IsIndepSet (A : Set α) ∧
      N ⊆ nonClosedNbhd G v ∧ (∀ u ∈ N, ∃ a ∈ A, G.Adj a u) ∧ e - 1 ≤ N.card := by
  classical
  let W := nonClosedNbhd G v
  have hnotW_dist : ∀ x : α, x ∉ W → G.dist v x ≤ 1 := by
    intro x hx
    by_cases hxv : x = v
    · subst hxv; simp
    · have hadj : G.Adj v x := by
        by_contra hn
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv, hn⟩)
      have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      omega
  have hnotW_dist2 : ∀ x y : α, x ∉ W → y ∉ W → G.dist x y ≤ 2 := by
    intro x y hx hy
    have h1 := hnotW_dist x hx
    have h2 := hnotW_dist y hy
    have htri := dist_triangle_connected h x v y
    rw [SimpleGraph.dist_comm (u := x) (v := v)] at htri
    omega
  let phi : Fin (2 * e + 1) → α := fun k =>
    if hk : k.1 < e then P.q ⟨e - k.1, by omega⟩ else P.rp ⟨k.1 - e, by omega⟩
  have hphi_inj : Function.Injective phi := by
    intro k₁ k₂ heq
    dsimp only [phi] at heq
    split_ifs at heq with h1 h2 h2
    · have := congrArg Fin.val (P.q_inj heq)
      simp only [Fin.val_mk] at this
      exact Fin.ext (by omega)
    · exact (P.disj ⟨e - k₁.1, by omega⟩ ⟨k₂.1 - e, by omega⟩ (show 1 ≤ e - k₁.1 by omega) heq).elim
    · exact (P.disj ⟨e - k₂.1, by omega⟩ ⟨k₁.1 - e, by omega⟩ (show 1 ≤ e - k₂.1 by omega) heq.symm).elim
    · have := congrArg Fin.val (P.rp_inj heq)
      simp only [Fin.val_mk] at this
      exact Fin.ext (by omega)
  have hphi_adj : ∀ (k : ℕ) (hk : k < 2 * e),
      G.Adj (phi ⟨k, by omega⟩) (phi ⟨k + 1, by omega⟩) := by
    intro k hk
    dsimp only [phi]
    by_cases hke1 : k + 1 < e
    · have hke : k < e := by omega
      simp only [hke, hke1, ↓reduceDIte]
      have := (P.hq_adj (e - (k + 1)) (by omega)).symm
      convert this using 2
      exact Fin.ext (by dsimp; omega)
    · by_cases hke : k < e
      · simp only [hke, hke1, ↓reduceDIte]
        have h1 : e - k = 1 := by omega
        have h2 : k + 1 - e = 0 := by omega
        have hadj0 : G.Adj (P.q ⟨1, by omega⟩) (P.rp ⟨0, by omega⟩) := by
          rw [P.hrp_0, ← P.hq_0]
          exact (P.hq_adj 0 (by omega)).symm
        convert hadj0 using 2
        · exact Fin.ext h1
        · exact Fin.ext h2
      · simp only [hke, hke1, ↓reduceDIte]
        have := P.hrp_adj (k - e) (by omega)
        convert this using 2
        exact Fin.ext (by dsimp; omega)
  let col : Fin (2 * e + 1) → Fin 3 := fun k =>
    if k.1 < e then ⟨(e - k.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩
    else ⟨(k.1 - e) % 3, Nat.mod_lt _ (by omega)⟩
  have hcol_ne_two : ∀ (k : ℕ) (hk1 : 0 < k) (hk2 : k < 2 * e), k ≠ e - 1 →
      col ⟨k - 1, by omega⟩ ≠ col ⟨k + 1, by omega⟩ := by
    intro k hk1 hk2 hne heq
    have hval := congrArg Fin.val heq
    dsimp only [col] at hval
    split_ifs at hval <;> simp only [Fin.val_mk] at hval <;> omega
  let K_A (t : Fin 3) : Finset (Fin (2 * e + 1)) :=
    Finset.univ.filter fun k => phi k ∈ W ∧ col k = t
  let A (t : Fin 3) : Finset α := (K_A t).image phi
  have hA_ind : ∀ t : Fin 3, G.IsIndepSet ((A t) : Set α) := by
    intro t x hx y hy hxy hadj
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hce : (col k₁).1 = (col k₂).1 :=
      congrArg Fin.val ((Finset.mem_filter.mp hk₁).2.2.trans (Finset.mem_filter.mp hk₂).2.2.symm)
    by_cases h1 : k₁.1 < e <;> by_cases h2 : k₂.1 < e
    · have hce' : (e - k₁.1 + 1) % 3 = (e - k₂.1 + 1) % 3 := by
        simpa [col, h1, h2] using hce
      have hadj' : G.Adj (P.q ⟨e - k₁.1, by omega⟩) (P.q ⟨e - k₂.1, by omega⟩) := by
        simpa [phi, h1, h2] using hadj
      have hd := P.hq_dist ⟨e - k₁.1, by omega⟩ ⟨e - k₂.1, by omega⟩
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj'] at hd
      simp only [Fin.val_mk] at hd
      omega
    · have hce' : (e - k₁.1 + 1) % 3 = (k₂.1 - e) % 3 := by
        simpa [col, h1, h2] using hce
      have hadj' : G.Adj (P.q ⟨e - k₁.1, by omega⟩) (P.rp ⟨k₂.1 - e, by omega⟩) := by
        simpa [phi, h1, h2] using hadj
      have hcr := P.cross_adj ⟨e - k₁.1, by omega⟩ ⟨k₂.1 - e, by omega⟩ (show 1 ≤ e - k₁.1 by omega) hadj'
      simp only [Fin.val_mk] at hcr
      omega
    · have hce' : (k₁.1 - e) % 3 = (e - k₂.1 + 1) % 3 := by
        simpa [col, h1, h2] using hce
      have hadj' : G.Adj (P.q ⟨e - k₂.1, by omega⟩) (P.rp ⟨k₁.1 - e, by omega⟩) := by
        simpa [phi, h1, h2] using hadj.symm
      have hcr := P.cross_adj ⟨e - k₂.1, by omega⟩ ⟨k₁.1 - e, by omega⟩ (show 1 ≤ e - k₂.1 by omega) hadj'
      simp only [Fin.val_mk] at hcr
      omega
    · have hce' : (k₁.1 - e) % 3 = (k₂.1 - e) % 3 := by
        simpa [col, h1, h2] using hce
      have hadj' : G.Adj (P.rp ⟨k₁.1 - e, by omega⟩) (P.rp ⟨k₂.1 - e, by omega⟩) := by
        simpa [phi, h1, h2] using hadj
      have hd := P.hrp_dist ⟨k₁.1 - e, by omega⟩ ⟨k₂.1 - e, by omega⟩
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj'] at hd
      simp only [Fin.val_mk] at hd
      omega
  let K_N (t : Fin 3) : Finset (Fin (2 * e + 1)) :=
    Finset.univ.filter fun k =>
      phi k ∈ W ∧
      ((∃ hk : 0 < k.1, phi ⟨k.1 - 1, by omega⟩ ∈ W ∧ col ⟨k.1 - 1, by omega⟩ = t) ∨
       (∃ hk : k.1 < 2 * e, phi ⟨k.1 + 1, by omega⟩ ∈ W ∧ col ⟨k.1 + 1, by omega⟩ = t))
  let N (t : Fin 3) : Finset α := (K_N t).image phi
  have hN_card : ∀ t : Fin 3, (N t).card = (K_N t).card :=
    fun t => Finset.card_image_of_injective _ hphi_inj
  have hN_props : ∀ t : Fin 3, N t ⊆ W ∧ ∀ u ∈ N t, ∃ a ∈ A t, G.Adj a u := by
    intro t
    refine ⟨?_, ?_⟩
    · intro u hu
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
      exact (Finset.mem_filter.mp hk).2.1
    · intro u hu
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
      rcases (Finset.mem_filter.mp hk).2.2 with ⟨hk0, hW1, hc1⟩ | ⟨hk2, hW2, hc2⟩
      · refine ⟨phi ⟨k.1 - 1, by omega⟩,
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW1, hc1⟩), ?_⟩
        have := hphi_adj (k.1 - 1) (by omega)
        convert this using 2
        exact Fin.ext (by dsimp; omega)
      · refine ⟨phi ⟨k.1 + 1, by omega⟩,
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW2, hc2⟩), ?_⟩
        exact (hphi_adj k.1 hk2).symm
  let E_surv : Finset ℕ :=
    (Finset.range (2 * e)).filter fun k =>
      ∃ hk : k < 2 * e, phi ⟨k, by omega⟩ ∈ W ∧ phi ⟨k + 1, by omega⟩ ∈ W
  have hsum_ge : 2 * E_surv.card ≤ (∑ t : Fin 3, (K_N t).card) + 1 := by
    have hswap : ∑ t : Fin 3, (K_N t).card =
        ∑ k : Fin (2 * e + 1), ((Finset.univ : Finset (Fin 3)).filter fun t => k ∈ K_N t).card := by
      have h1 : ∀ t : Fin 3, (K_N t).card = ∑ k : Fin (2 * e + 1), if k ∈ K_N t then 1 else 0 :=
        fun t => by simp [Finset.sum_ite_mem]
      have h2 : ∀ k : Fin (2 * e + 1),
          ((Finset.univ : Finset (Fin 3)).filter fun t => k ∈ K_N t).card =
            ∑ t : Fin 3, if k ∈ K_N t then 1 else 0 :=
        fun k => by simp [Finset.card_filter]
      simp_rw [h1, h2]
      exact Finset.sum_comm
    rw [hswap]
    let leftHit (k : Fin (2 * e + 1)) : ℕ := if 0 < k.1 ∧ (k.1 - 1) ∈ E_surv then 1 else 0
    let rightHit (k : Fin (2 * e + 1)) : ℕ := if k.1 ∈ E_surv then 1 else 0
    let pen (k : Fin (2 * e + 1)) : ℕ := if k.1 = e - 1 then 1 else 0
    have hpt : ∀ k : Fin (2 * e + 1),
        leftHit k + rightHit k ≤
          ((Finset.univ : Finset (Fin 3)).filter fun t => k ∈ K_N t).card + pen k := by
      intro k
      by_cases hL : 0 < k.1 ∧ (k.1 - 1) ∈ E_surv
      · obtain ⟨_, hW_l, hW_k⟩ := (Finset.mem_filter.mp hL.2).2
        have hW_k' : phi k ∈ W := by
          have hk_eq : (⟨k.1 - 1 + 1, by omega⟩ : Fin (2 * e + 1)) = k := Fin.ext (by dsimp; omega)
          rwa [hk_eq] at hW_k
        have htl : col ⟨k.1 - 1, by omega⟩ ∈
            (Finset.univ : Finset (Fin 3)).filter fun t => k ∈ K_N t :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_k', Or.inl ⟨hL.1, hW_l, rfl⟩⟩⟩
        by_cases hR : k.1 ∈ E_surv
        · obtain ⟨hkr_lt, _, hW_r⟩ := (Finset.mem_filter.mp hR).2
          have htr : col ⟨k.1 + 1, by omega⟩ ∈
              (Finset.univ : Finset (Fin 3)).filter fun t => k ∈ K_N t :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_k', Or.inr ⟨hkr_lt, hW_r, rfl⟩⟩⟩
          by_cases hke : k.1 = e - 1
          · have hpos : 1 ≤ ((Finset.univ : Finset (Fin 3)).filter fun t => k ∈ K_N t).card :=
              Finset.card_pos.mpr ⟨_, htl⟩
            have h1 : leftHit k = 1 := if_pos hL
            have h2 : rightHit k = 1 := if_pos hR
            have h3 : pen k = 1 := if_pos hke
            omega
          · have hne_col := hcol_ne_two k.1 hL.1 hkr_lt hke
            have h2c : 2 ≤ ((Finset.univ : Finset (Fin 3)).filter fun t => k ∈ K_N t).card := by
              have := Finset.card_le_card
                (Finset.insert_subset htl (Finset.singleton_subset_iff.mpr htr))
              rwa [Finset.card_pair hne_col] at this
            have h1 : leftHit k = 1 := if_pos hL
            have h2 : rightHit k = 1 := if_pos hR
            have h3 : pen k = 0 := if_neg hke
            omega
        · have hpos : 1 ≤ ((Finset.univ : Finset (Fin 3)).filter fun t => k ∈ K_N t).card :=
            Finset.card_pos.mpr ⟨_, htl⟩
          have h1 : leftHit k = 1 := if_pos hL
          have h2 : rightHit k = 0 := if_neg hR
          omega
      · by_cases hR : k.1 ∈ E_surv
        · obtain ⟨hkr_lt, hW_k, hW_r⟩ := (Finset.mem_filter.mp hR).2
          have htr : col ⟨k.1 + 1, by omega⟩ ∈
              (Finset.univ : Finset (Fin 3)).filter fun t => k ∈ K_N t :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_k, Or.inr ⟨hkr_lt, hW_r, rfl⟩⟩⟩
          have hpos : 1 ≤ ((Finset.univ : Finset (Fin 3)).filter fun t => k ∈ K_N t).card :=
            Finset.card_pos.mpr ⟨_, htr⟩
          have h1 : leftHit k = 0 := if_neg hL
          have h2 : rightHit k = 1 := if_pos hR
          omega
        · have h1 : leftHit k = 0 := if_neg hL
          have h2 : rightHit k = 0 := if_neg hR
          omega
    have hsum_pt := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_pt
    have hsum_pen : ∑ k : Fin (2 * e + 1), pen k = 1 := by
      have : ∑ x : Fin (2 * e + 1), pen x =
          ∑ x : Fin (2 * e + 1), (if x = ⟨e - 1, by omega⟩ then 1 else 0) :=
        Finset.sum_congr rfl fun x _ => by simp [pen, Fin.ext_iff]
      rw [this]; simp
    have hsum_right : ∑ k : Fin (2 * e + 1), rightHit k = E_surv.card := by
      dsimp only [rightHit]
      rw [Fin.sum_univ_eq_sum_range (fun k => if k ∈ E_surv then 1 else 0)]
      rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      refine Finset.inter_eq_right.mpr fun k hk => ?_
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_range.mpr (by omega)
    have hsum_left : ∑ k : Fin (2 * e + 1), leftHit k = E_surv.card := by
      dsimp only [leftHit]
      rw [Fin.sum_univ_eq_sum_range (fun k => if 0 < k ∧ k - 1 ∈ E_surv then 1 else 0)]
      rw [Finset.sum_range_succ']
      simp only [Nat.lt_irrefl, false_and, ↓reduceIte, add_zero, Nat.succ_pos, true_and,
        Nat.add_sub_cancel]
      rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      exact Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    omega
  -- Edge-loss bound: at most 6 edges destroyed!
  have hE_surv_ge : 2 * e - 6 ≤ E_surv.card := by
    let badV : Finset ℕ := (Finset.range (2 * e + 1)).filter fun k =>
      ∃ hk : k < 2 * e + 1, phi ⟨k, hk⟩ ∉ W
    let badE : Finset ℕ := (Finset.range (2 * e)).filter fun k => k ∉ E_surv
    have hbadE_sub : badE ⊆ badV ∪ badV.image (· - 1) := by
      intro k hk
      obtain ⟨hkr, hnotE⟩ := Finset.mem_filter.mp hk
      have hkl : k < 2 * e := Finset.mem_range.mp hkr
      have hnotBoth : ¬(phi ⟨k, by omega⟩ ∈ W ∧ phi ⟨k + 1, by omega⟩ ∈ W) :=
        fun hb => hnotE (Finset.mem_filter.mpr ⟨hkr, hkl, hb⟩)
      by_cases h1 : phi ⟨k, by omega⟩ ∉ W
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, h1⟩)
      · push Not at h1
        have h2 : phi ⟨k + 1, by omega⟩ ∉ W := fun hw => hnotBoth ⟨h1, hw⟩
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k + 1, ?_, by omega⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, h2⟩
    let DQ : Finset ℕ := (Finset.range (e + 1)).filter fun i =>
      1 ≤ i ∧ ∃ hi : i < e + 1, P.q ⟨i, hi⟩ ∉ W
    let DR : Finset ℕ := (Finset.range (e + 1)).filter fun j =>
      ∃ hj : j < e + 1, P.rp ⟨j, hj⟩ ∉ W
    have hDQ_span : ∀ i₁ ∈ DQ, ∀ i₂ ∈ DQ, i₁ ≤ i₂ + 2 ∧ i₂ ≤ i₁ + 2 := by
      intro i₁ hi₁ i₂ hi₂
      obtain ⟨_, _, h1, hW1⟩ := Finset.mem_filter.mp hi₁
      obtain ⟨_, _, h2, hW2⟩ := Finset.mem_filter.mp hi₂
      have hd := hnotW_dist2 _ _ hW1 hW2
      rw [P.hq_dist] at hd; simp only [Fin.val_mk] at hd; omega
    have hDR_span : ∀ j₁ ∈ DR, ∀ j₂ ∈ DR, j₁ ≤ j₂ + 2 ∧ j₂ ≤ j₁ + 2 := by
      intro j₁ hj₁ j₂ hj₂
      obtain ⟨_, h1, hW1⟩ := Finset.mem_filter.mp hj₁
      obtain ⟨_, h2, hW2⟩ := Finset.mem_filter.mp hj₂
      have hd := hnotW_dist2 _ _ hW1 hW2
      rw [P.hrp_dist] at hd; simp only [Fin.val_mk] at hd; omega
    have hcross_D : ∀ i ∈ DQ, ∀ j ∈ DR, j ≤ i ∧ i ≤ j + 2 := by
      intro i hi j hj
      obtain ⟨_, hi1, h1, hW1⟩ := Finset.mem_filter.mp hi
      obtain ⟨_, h2, hW2⟩ := Finset.mem_filter.mp hj
      exact P.cross_dist2 ⟨i, h1⟩ ⟨j, h2⟩ hi1 (hnotW_dist2 _ _ hW1 hW2)
    let inc (S : Finset ℕ) : Finset ℕ := S ∪ S.image (· - 1)
    have hinc_card : ∀ a d : ℕ, ∀ S : Finset ℕ, (∀ x ∈ S, a ≤ x ∧ x ≤ a + d) →
        (inc S).card ≤ d + 2 := by
      intro a d S hS
      by_cases ha0 : a = 0
      · subst ha0
        have hsub : inc S ⊆ Finset.range (d + 1) := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · have := hS x hx; rw [Finset.mem_range]; omega
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
            have := hS y hy; rw [Finset.mem_range]; omega
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range]; omega)
      · have hsub : inc S ⊆ Finset.Icc (a - 1) (a + d) := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · have := hS x hx; rw [Finset.mem_Icc]; omega
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
            have := hS y hy; rw [Finset.mem_Icc]; omega
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    let VQ : Finset ℕ := DQ.image fun i => e - i
    let VR : Finset ℕ := DR.image fun j => e + j
    have hbadV_sub : badV ⊆ VQ ∪ VR := by
      intro k hk
      obtain ⟨_, hkl, hnotW⟩ := Finset.mem_filter.mp hk
      dsimp only [phi] at hnotW
      split_ifs at hnotW with hke
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e - k, ?_, by omega⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega, hnotW⟩
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k - e, ?_, by omega⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hnotW⟩
    have hbadE_sub2 : badE ⊆ inc VQ ∪ inc VR := by
      intro k hk
      rcases Finset.mem_union.mp (hbadE_sub hk) with h1 | h2
      · rcases Finset.mem_union.mp (hbadV_sub h1) with hq | hr
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hq)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hr)
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h2
        rcases Finset.mem_union.mp (hbadV_sub hm) with hq | hr
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))
    have hbadE_le6 : badE.card ≤ 6 := by
      refine (Finset.card_le_card hbadE_sub2).trans ?_
      by_cases hDQne : DQ.Nonempty
      · by_cases hDRne : DR.Nonempty
        · let iMin := DQ.min' hDQne
          let iMax := DQ.max' hDQne
          let jMin := DR.min' hDRne
          let jMax := DR.max' hDRne
          have hiMin : iMin ∈ DQ := Finset.min'_mem DQ hDQne
          have hiMax : iMax ∈ DQ := Finset.max'_mem DQ hDQne
          have hjMin : jMin ∈ DR := Finset.min'_mem DR hDRne
          have hjMax : jMax ∈ DR := Finset.max'_mem DR hDRne
          have hc1 := hcross_D iMin hiMin jMax hjMax
          have hc2 := hcross_D iMax hiMax jMin hjMin
          have hVQ_box : ∀ x ∈ VQ, e - iMax ≤ x ∧ x ≤ (e - iMax) + (iMax - iMin) := by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            have h1 := Finset.min'_le DQ i hi
            have h2 := Finset.le_max' DQ i hi
            have h3 : iMax ≤ e := by
              have := Finset.mem_range.mp (Finset.mem_filter.mp hiMax).1; omega
            omega
          have hVR_box : ∀ x ∈ VR, e + jMin ≤ x ∧ x ≤ (e + jMin) + (jMax - jMin) := by
            intro x hx
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
            have h1 := Finset.min'_le DR j hj
            have h2 := Finset.le_max' DR j hj
            omega
          have hi_le : iMin ≤ iMax := Finset.min'_le DQ iMax hiMax
          have hj_le : jMin ≤ jMax := Finset.min'_le DR jMax hjMax
          have hcQ := hinc_card (e - iMax) (iMax - iMin) VQ hVQ_box
          have hcR := hinc_card (e + jMin) (jMax - jMin) VR hVR_box
          have hun := Finset.card_union_le (inc VQ) (inc VR)
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hDRne
          have hVR0 : inc VR = ∅ := by simp [inc, VR, hDRne]
          rw [hVR0, Finset.union_empty]
          let iMin := DQ.min' hDQne
          let iMax := DQ.max' hDQne
          have hspanQ : iMax ≤ iMin + 2 :=
            (hDQ_span iMax (Finset.max'_mem _ _) iMin (Finset.min'_mem _ _)).1
          have hVQ_box : ∀ x ∈ VQ, e - iMax ≤ x ∧ x ≤ (e - iMax) + 2 := by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            have h1 := Finset.min'_le DQ i hi
            have h2 := Finset.le_max' DQ i hi
            have h3 : iMax ≤ e := by
              have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem DQ hDQne)).1; omega
            omega
          exact (hinc_card (e - iMax) 2 VQ hVQ_box).trans (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty] at hDQne
        have hVQ0 : inc VQ = ∅ := by simp [inc, VQ, hDQne]
        rw [hVQ0, Finset.empty_union]
        by_cases hDRne : DR.Nonempty
        · let jMin := DR.min' hDRne
          let jMax := DR.max' hDRne
          have hspanR : jMax ≤ jMin + 2 :=
            (hDR_span jMax (Finset.max'_mem _ _) jMin (Finset.min'_mem _ _)).1
          have hVR_box : ∀ x ∈ VR, e + jMin ≤ x ∧ x ≤ (e + jMin) + 2 := by
            intro x hx
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
            have h1 := Finset.min'_le DR j hj
            have h2 := Finset.le_max' DR j hj
            omega
          exact (hinc_card (e + jMin) 2 VR hVR_box).trans (by omega)
        · rw [Finset.not_nonempty_iff_eq_empty] at hDRne
          simp [inc, VR, hDRne]
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * e))
      (p := fun k => k ∈ E_surv)
    have hE_eq : ((Finset.range (2 * e)).filter fun k => k ∈ E_surv) = E_surv := by
      ext k; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hk; exact (Finset.mem_filter.mp hk).1
    rw [hE_eq, Finset.card_range] at hpart
    change E_surv.card + badE.card = 2 * e at hpart
    omega
  have hsum_big : 3 * (e - 1) - 2 ≤ ∑ t : Fin 3, (K_N t).card := by omega
  have hex_t : ∃ t : Fin 3, e - 1 ≤ (K_N t).card := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ t : Fin 3, (K_N t).card ≤ 3 * (e - 2) := by
      have h1 : ∀ t : Fin 3, (K_N t).card ≤ e - 2 := fun t => by have := hall t; omega
      calc ∑ t : Fin 3, (K_N t).card
          ≤ ∑ _ : Fin 3, (e - 2) := Finset.sum_le_sum fun t _ => h1 t
        _ = 3 * (e - 2) := by simp
    omega
  obtain ⟨t, ht⟩ := hex_t
  have hAW : A t ⊆ W := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp hk).2.1
  exact ⟨A t, N t, hAW, hA_ind t, (hN_props t).1, (hN_props t).2, by rw [hN_card t]; exact ht⟩

/-- Branch 2: `e ∈ {4, 5, 6, 7}`, proved via our kernel-verified `Footprint.lean` certificate
plus the `c`-geodesic predecessor `t` on a shortest path to a far vertex `s`. -/
private lemma drop_of_4567 {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected)
    {e : ℕ} (he4567 : e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7)
    (he_eq : e = ecc G G.center) (P : QRPaths G e) (v : α) :
    ∃ A N : Finset α, A ⊆ nonClosedNbhd G v ∧ G.IsIndepSet (A : Set α) ∧
      N ⊆ nonClosedNbhd G v ∧ (∀ u ∈ N, ∃ a ∈ A, G.Adj a u) ∧ e - 1 ≤ N.card := by
  classical
  have : Nonempty α := h.nonempty
  set r := natRadius G
  have her : e ≤ r := by rw [he_eq]; exact ecc_center_le_natRadius h
  have he4 : 4 ≤ e := by rcases he4567 with rfl | rfl | rfl | rfl <;> omega
  let W := nonClosedNbhd G v
  have hnotW_dist : ∀ x : α, x ∉ W → G.dist v x ≤ 1 := by
    intro x hx
    by_cases hxv : x = v
    · subst hxv; simp
    · have hadj : G.Adj v x := by
        by_contra hn
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv, hn⟩)
      have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      omega
  have hnotW_dist2 : ∀ x y : α, x ∉ W → y ∉ W → G.dist x y ≤ 2 := by
    intro x y hx hy
    have h1 := hnotW_dist x hx
    have h2 := hnotW_dist y hy
    have htri := dist_triangle_connected h x v y
    rw [SimpleGraph.dist_comm (u := x) (v := v)] at htri
    omega
  let xq : ℕ := ∑ i : Fin (e + 1), if decide (P.q i ∉ W) then 1 <<< i.1 else 0
  let xr : ℕ := ∑ j : Fin (e + 1), if decide (P.rp j ∉ W) then 1 <<< j.1 else 0
  have hxq_bit : ∀ i : ℕ, Footprint.hasBit xq i =
      if hi : i < e + 1 then decide (P.q ⟨i, hi⟩ ∉ W) else false :=
    hasBit_sum_mask (fun i => decide (P.q i ∉ W))
  have hxr_bit : ∀ j : ℕ, Footprint.hasBit xr j =
      if hj : j < e + 1 then decide (P.rp ⟨j, hj⟩ ∉ W) else false :=
    hasBit_sum_mask (fun j => decide (P.rp j ∉ W))
  have hxq_lt : xq < 1 <<< (e + 1) := sum_mask_lt _
  have hxr_lt : xr < 1 <<< (e + 1) := sum_mask_lt _
  have hxq_span : Footprint.isSpanLe2 e xq = true := by
    unfold Footprint.isSpanLe2
    rw [List.all_eq_true]
    intro i hi
    have hil : i < e + 1 := List.mem_range.mp hi
    rw [hxq_bit i, dite_eq_left hil]
    by_cases hqi : P.q ⟨i, hil⟩ ∉ W
    · rw [decide_eq_true hqi]
      simp only [Bool.not_true, Bool.false_or, List.all_eq_true]
      intro j hj
      have hjl : j < e + 1 := List.mem_range.mp hj
      rw [hxq_bit j, dite_eq_left hjl]
      by_cases hqj : P.q ⟨j, hjl⟩ ∉ W
      · rw [decide_eq_true hqj]
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
        have hd := hnotW_dist2 _ _ hqi hqj
        rw [P.hq_dist] at hd; dsimp only at hd; omega
      · rw [decide_eq_false hqj]; simp
    · rw [decide_eq_false hqi]; simp
  have hxr_span : Footprint.isSpanLe2 e xr = true := by
    unfold Footprint.isSpanLe2
    rw [List.all_eq_true]
    intro i hi
    have hil : i < e + 1 := List.mem_range.mp hi
    rw [hxr_bit i, dite_eq_left hil]
    by_cases hri : P.rp ⟨i, hil⟩ ∉ W
    · rw [decide_eq_true hri]
      simp only [Bool.not_true, Bool.false_or, List.all_eq_true]
      intro j hj
      have hjl : j < e + 1 := List.mem_range.mp hj
      rw [hxr_bit j, dite_eq_left hjl]
      by_cases hrj : P.rp ⟨j, hjl⟩ ∉ W
      · rw [decide_eq_true hrj]
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
        have hd := hnotW_dist2 _ _ hri hrj
        rw [P.hrp_dist] at hd; dsimp only at hd; omega
      · rw [decide_eq_false hrj]; simp
    · rw [decide_eq_false hri]; simp
  have hvp : Footprint.validPair e xq xr = true := by
    unfold Footprint.validPair
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [hxq_bit 0, hxr_bit 0, dite_eq_left (by omega), dite_eq_left (by omega)]
      have h0eq : P.q ⟨0, by omega⟩ = P.rp ⟨0, by omega⟩ := P.hq_0.trans P.hrp_0.symm
      rw [h0eq]; simp
    · rw [List.all_eq_true]
      intro i' hi'
      have hil : i' + 1 < e + 1 := by have := List.mem_range.mp hi'; omega
      dsimp only
      rw [hxq_bit (i' + 1), dite_eq_left hil]
      by_cases hqi : P.q ⟨i' + 1, hil⟩ ∉ W
      · rw [decide_eq_true hqi]
        simp only [Bool.not_true, Bool.false_or, List.all_eq_true]
        intro j hj
        have hjl : j < e + 1 := List.mem_range.mp hj
        rw [hxr_bit j, dite_eq_left hjl]
        by_cases hrj : P.rp ⟨j, hjl⟩ ∉ W
        · rw [decide_eq_true hrj]
          simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
          exact P.cross_dist2 ⟨i' + 1, hil⟩ ⟨j, hjl⟩ (show 1 ≤ i' + 1 by omega)
            (hnotW_dist2 _ _ hqi hrj)
        · rw [decide_eq_false hrj]; simp
      · rw [decide_eq_false hqi]; simp
  obtain ⟨iq, ir, hsuc⟩ := Footprint.exists_candSucceeds_of_mem_4567
    he4567 hxq_lt hxr_lt hxq_span hxr_span hvp
  unfold Footprint.candSucceeds at hsuc
  rw [Bool.and_eq_true] at hsuc
  obtain ⟨hsafe, hbranch⟩ := hsuc
  unfold Footprint.isSafeIndep at hsafe
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hsafe
  obtain ⟨⟨⟨⟨hiq0, hiq_all⟩, hir_all⟩, _⟩, _⟩ := hsafe
  have hiq_prop : ∀ i : Fin (e + 1), Footprint.hasBit iq i.1 = true →
      1 ≤ i.1 ∧ P.q i ∈ W ∧ Footprint.hasBit iq (i.1 + 1) = false ∧
      Footprint.hasBit ir (i.1 - 1) = false := by
    intro i hi
    have hi_ne0 : i.1 ≠ 0 := by rintro h0; rw [h0] at hi; simp [hiq0] at hi
    have h1 := hiq_all i.1 (List.mem_range.mpr i.2)
    simp only [hi, Bool.true_eq_false, false_or] at h1
    obtain ⟨⟨hnxq, hniq⟩, hnir⟩ := h1
    have hqW : P.q i ∈ W := by
      rw [hxq_bit i.1, dite_eq_left i.2] at hnxq
      simpa using hnxq
    have hnir' : Footprint.hasBit ir (i.1 - 1) = false := by
      rcases hnir with h0 | hf
      · exact (hi_ne0 h0).elim
      · exact hf
    exact ⟨by omega, hqW, hniq, hnir'⟩
  have hir_prop : ∀ j : Fin (e + 1), Footprint.hasBit ir j.1 = true →
      P.rp j ∈ W ∧ Footprint.hasBit ir (j.1 + 1) = false := by
    intro j hj
    have h1 := hir_all j.1 (List.mem_range.mpr j.2)
    simp only [hj, Bool.true_eq_false, false_or] at h1
    obtain ⟨hnxr, hnir⟩ := h1
    have hrW : P.rp j ∈ W := by
      rw [hxr_bit j.1, dite_eq_left j.2] at hnxr
      simpa using hnxr
    exact ⟨hrW, hnir⟩
  let IQ : Finset (Fin (e + 1)) := Finset.univ.filter fun i => Footprint.hasBit iq i.1 = true
  let IR : Finset (Fin (e + 1)) := Finset.univ.filter fun j => Footprint.hasBit ir j.1 = true
  let A : Finset α := IQ.image P.q ∪ IR.image P.rp
  have hAW : A ⊆ W := by
    intro u hu
    rcases Finset.mem_union.mp hu with hq' | hr'
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq'
      exact (hiq_prop i (Finset.mem_filter.mp hi).2).2.1
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr'
      exact (hir_prop j (Finset.mem_filter.mp hj).2).1
  have hA_ind : G.IsIndepSet (A : Set α) := by
    intro x hx y hy hxy hadj
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxQ | hxR <;>
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyQ | hyR
    · obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hxQ
      obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hyQ
      have hb1 := (Finset.mem_filter.mp hi₁).2
      have hb2 := (Finset.mem_filter.mp hi₂).2
      have hd := P.hq_dist i₁ i₂
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hd
      have hcase : i₂.1 = i₁.1 + 1 ∨ i₁.1 = i₂.1 + 1 := by omega
      rcases hcase with h12 | h21
      · have := (hiq_prop i₁ hb1).2.2.1; rw [← h12] at this; simp [hb2] at this
      · have := (hiq_prop i₂ hb2).2.2.1; rw [← h21] at this; simp [hb1] at this
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxQ
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hyR
      have hbi := (Finset.mem_filter.mp hi).2
      have hbj := (Finset.mem_filter.mp hj).2
      have heq := P.cross_adj i j (hiq_prop i hbi).1 hadj
      have := (hiq_prop i hbi).2.2.2
      have hsub : i.1 - 1 = j.1 := by omega
      rw [hsub] at this; simp [hbj] at this
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxR
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hyQ
      have hbi := (Finset.mem_filter.mp hi).2
      have hbj := (Finset.mem_filter.mp hj).2
      have heq := P.cross_adj i j (hiq_prop i hbi).1 hadj.symm
      have := (hiq_prop i hbi).2.2.2
      have hsub : i.1 - 1 = j.1 := by omega
      rw [hsub] at this; simp [hbj] at this
    · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hxR
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hyR
      have hb1 := (Finset.mem_filter.mp hj₁).2
      have hb2 := (Finset.mem_filter.mp hj₂).2
      have hd := P.hrp_dist j₁ j₂
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hd
      have hcase : j₂.1 = j₁.1 + 1 ∨ j₁.1 = j₂.1 + 1 := by omega
      rcases hcase with h12 | h21
      · have := (hir_prop j₁ hb1).2; rw [← h12] at this; simp [hb2] at this
      · have := (hir_prop j₂ hb2).2; rw [← h21] at this; simp [hb1] at this
  let NQ_idx : Finset (Fin (e + 1)) :=
    Finset.univ.filter fun i => Footprint.isQNbhd e xq iq ir i.1 = true
  let NR_idx : Finset (Fin (e + 1)) :=
    Finset.univ.filter fun j => Footprint.isRNbhd e xr iq ir j.1 = true
  let N : Finset α := NQ_idx.image P.q ∪ NR_idx.image P.rp
  have hdisj_N : Disjoint (NQ_idx.image P.q) (NR_idx.image P.rp) := by
    rw [Finset.disjoint_left]
    intro u huQ huR
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp huQ
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp huR
    have hi_pred := (Finset.mem_filter.mp hi).2
    unfold Footprint.isQNbhd at hi_pred
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi_pred
    exact P.disj i j hi_pred.1.1.1.1 heq.symm
  have hN_card_eq : N.card = Footprint.guarNbhdCount e xq xr iq ir := by
    rw [Finset.card_union_of_disjoint hdisj_N,
        Finset.card_image_of_injective _ P.q_inj,
        Finset.card_image_of_injective _ P.rp_inj]
    unfold Footprint.guarNbhdCount
    have hcard_filter : ∀ (Pred : ℕ → Bool),
        (Finset.univ.filter fun i : Fin (e + 1) => Pred i.1 = true).card =
          ((List.range (e + 1)).filter Pred).length := by
      intro Pred
      rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter Pred)]
      refine Finset.card_bij (fun (i : Fin (e + 1)) _ => i.1) ?_ ?_ ?_
      · intro i hi
        rw [List.mem_toFinset, List.mem_filter, List.mem_range]
        exact ⟨i.2, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro k hk
        rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hk
        exact ⟨⟨k, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, rfl⟩
    rw [hcard_filter, hcard_filter]
  have hNW : N ⊆ W := by
    intro u hu
    rcases Finset.mem_union.mp hu with hq' | hr'
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq'
      have hp := (Finset.mem_filter.mp hi).2
      unfold Footprint.isQNbhd at hp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      have hnx := hp.1.1.2
      rw [hxq_bit i.1, dite_eq_left i.2] at hnx
      simpa using hnx
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr'
      have hp := (Finset.mem_filter.mp hj).2
      unfold Footprint.isRNbhd at hp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      have hnx := hp.1.1.2
      rw [hxr_bit j.1, dite_eq_left j.2] at hnx
      simpa using hnx
  have hNA : ∀ u ∈ N, ∃ a ∈ A, G.Adj a u := by
    intro u hu
    rcases Finset.mem_union.mp hu with hq' | hr'
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq'
      have hp := (Finset.mem_filter.mp hi).2
      unfold Footprint.isQNbhd at hp
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
      rcases hp.2 with (⟨hi1, hbit⟩ | ⟨hie, hbit⟩) | ⟨hi1, hbit⟩
      · refine ⟨P.q ⟨i.1 - 1, by omega⟩,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩)), ?_⟩
        have := P.hq_adj (i.1 - 1) (by omega)
        convert this using 2; exact Fin.ext (by dsimp; omega)
      · refine ⟨P.q ⟨i.1 + 1, by omega⟩,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩)), ?_⟩
        exact (P.hq_adj i.1 hie).symm
      · refine ⟨P.rp ⟨0, by omega⟩,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩)), ?_⟩
        rw [P.hrp_0, ← P.hq_0]
        have := P.hq_adj 0 (by omega)
        convert this using 2; exact Fin.ext (by dsimp; omega)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr'
      have hp := (Finset.mem_filter.mp hj).2
      unfold Footprint.isRNbhd at hp
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
      rcases hp.2 with (⟨hj0, hbit⟩ | ⟨hje, hbit⟩) | ⟨hj0, hbit⟩
      · refine ⟨P.rp ⟨j.1 - 1, by omega⟩,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩)), ?_⟩
        have := P.hrp_adj (j.1 - 1) (by omega)
        convert this using 2; exact Fin.ext (by dsimp; omega)
      · refine ⟨P.rp ⟨j.1 + 1, by omega⟩,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩)), ?_⟩
        exact (P.hrp_adj j.1 hje).symm
      · refine ⟨P.q ⟨1, by omega⟩,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩)), ?_⟩
        have := (P.hq_adj 0 (by omega)).symm
        rw [P.hq_0, ← P.hrp_0] at this
        convert this using 2; exact Fin.ext (by dsimp; omega)
  rw [Bool.or_eq_true] at hbranch
  rcases hbranch with hdirect | hfall
  · rw [decide_eq_true_eq] at hdirect
    exact ⟨A, N, hAW, hA_ind, hNW, hNA, by rw [hN_card_eq]; exact hdirect⟩
  · rw [Bool.and_eq_true, decide_eq_true_eq] at hfall
    obtain ⟨hN_ge2, hfb⟩ := hfall
    unfold Footprint.fallbackOK at hfb
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hfb
    obtain ⟨⟨⟨hnir_e, ⟨i₀, hi₀_mem, hi₀_ge2, hi₀_bit⟩⟩, hdistQ⟩, hdistR⟩ := hfb
    have hdist_of_QRLe : ∀ (isQ : Bool) (idx bound : ℕ) (hidx : idx < e + 1),
        Footprint.distQRLe e xq xr isQ idx bound = true →
        G.dist v (if isQ then P.q ⟨idx, hidx⟩ else P.rp ⟨idx, hidx⟩) ≤ bound := by
      intro isQ idx bound hidx hle
      unfold Footprint.distQRLe at hle
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hle
      have hqr_le : ∀ a b : Fin (e + 1), G.dist (P.q a) (P.rp b) ≤ a.1 + b.1 := by
        intro a b
        have h1 : G.dist (P.q a) P.c = a.1 := by
          have hd := P.hq_dist a ⟨0, by omega⟩
          rw [P.hq_0] at hd; dsimp only at hd; omega
        have h2 : G.dist P.c (P.rp b) = b.1 := by
          have hd := P.hrp_dist ⟨0, by omega⟩ b
          rw [P.hrp_0] at hd; dsimp only at hd; omega
        have htri := dist_triangle_connected h (P.q a) P.c (P.rp b)
        omega
      rcases hle with ⟨i', hi', hbit, hbd⟩ | ⟨j, hj, hbit, hbd⟩
      · have hil : i' + 1 < e + 1 := by have := List.mem_range.mp hi'; omega
        rw [hxq_bit (i' + 1), dite_eq_left hil, decide_eq_true_eq] at hbit
        have hv1 := hnotW_dist _ hbit
        cases isQ
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbd ⊢
          have htri := dist_triangle_connected h v (P.q ⟨i' + 1, hil⟩) (P.rp ⟨idx, hidx⟩)
          have h2 := hqr_le ⟨i' + 1, hil⟩ ⟨idx, hidx⟩
          have habs : Int.natAbs ((idx : ℤ) - -((i' + 1 : ℕ) : ℤ)) = idx + (i' + 1) := by omega
          rw [habs] at hbd
          dsimp only at h2
          omega
        · simp only [↓reduceIte] at hbd ⊢
          have htri := dist_triangle_connected h v (P.q ⟨i' + 1, hil⟩) (P.q ⟨idx, hidx⟩)
          have h2 := P.hq_dist ⟨i' + 1, hil⟩ ⟨idx, hidx⟩
          dsimp only at h2
          have habs : Int.natAbs (-(idx : ℤ) - -((i' + 1 : ℕ) : ℤ)) = Int.natAbs (((i' + 1 : ℕ) : ℤ) - (idx : ℤ)) := by omega
          rw [habs] at hbd
          omega
      · have hjl : j < e + 1 := List.mem_range.mp hj
        rw [hxr_bit j, dite_eq_left hjl, decide_eq_true_eq] at hbit
        have hv1 := hnotW_dist _ hbit
        cases isQ
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbd ⊢
          have htri := dist_triangle_connected h v (P.rp ⟨j, hjl⟩) (P.rp ⟨idx, hidx⟩)
          have h2 := P.hrp_dist ⟨j, hjl⟩ ⟨idx, hidx⟩
          dsimp only at h2
          have habs : Int.natAbs ((idx : ℤ) - (j : ℤ)) = Int.natAbs ((j : ℤ) - (idx : ℤ)) := by omega
          rw [habs] at hbd
          omega
        · simp only [↓reduceIte] at hbd ⊢
          have htri := dist_triangle_connected h v (P.rp ⟨j, hjl⟩) (P.q ⟨idx, hidx⟩)
          have h2 := hqr_le ⟨idx, hidx⟩ ⟨j, hjl⟩
          rw [SimpleGraph.dist_comm (u := P.rp ⟨j, hjl⟩)] at htri
          have habs : Int.natAbs (-(idx : ℤ) - (j : ℤ)) = idx + j := by omega
          rw [habs] at hbd
          dsimp only at h2
          omega
    have hdist_q_le : ∀ i : Fin (e + 1), 1 ≤ i.1 → G.dist v (P.q i) ≤ e - 1 := by
      intro i hi1
      have h1 := hdistQ (i.1 - 1) (List.mem_range.mpr (by omega))
      have h2 := hdist_of_QRLe true i.1 (e - 1) i.2 (by simpa [Nat.sub_add_cancel hi1] using h1)
      simpa using h2
    have hdist_rp_le : ∀ j : Fin (e + 1), j.1 < e → G.dist v (P.rp j) ≤ e - 1 := by
      intro j hje
      have h1 := hdistR j.1 (List.mem_range.mpr hje)
      have h2 := hdist_of_QRLe false j.1 (e - 1) j.2 h1
      simpa using h2
    have hv_notC : v ∉ G.center := by
      intro hvC
      have hi₀_lt : i₀ < e + 1 := List.mem_range.mp hi₀_mem
      rw [hxq_bit i₀, dite_eq_left hi₀_lt, decide_eq_true_eq] at hi₀_bit
      have hv1 := hnotW_dist _ hi₀_bit
      have hqu : G.dist (P.q ⟨i₀, hi₀_lt⟩) P.u₀ = e - i₀ := by
        have hd := P.hq_dist ⟨i₀, hi₀_lt⟩ ⟨e, by omega⟩
        rw [P.hq_e] at hd; dsimp only at hd; omega
      have htri := dist_triangle_connected h v (P.q ⟨i₀, hi₀_lt⟩) P.u₀
      have hd_le := distToSet_le_dist_of_mem (G := G) hvC P.u₀
      rw [SimpleGraph.dist_comm] at hd_le
      have := P.hu₀_ecc
      omega
    obtain ⟨s, hs_dist⟩ := exists_dist_ge_succ_natRadius_of_not_mem_center h hv_notC
    have hdist_cs_le : G.dist P.c s ≤ r := by
      have h1 := dist_le_natEccent (G := G) P.c s
      have h2 := (mem_center_iff_natEccent h P.c).mp P.hcC
      omega
    have hdist_vc : G.dist v P.c ≤ e - 1 := by
      rw [← P.hrp_0]; exact hdist_rp_le ⟨0, by omega⟩ (show 0 < e by omega)
    have hdist_cs_pos : 1 ≤ G.dist P.c s := by
      have htri := dist_triangle_connected h v P.c s
      omega
    obtain ⟨T, hT0, hTlast, hTadj, hTdist⟩ := exists_shortest_path_fun h P.c s
    let t : α := T ⟨G.dist P.c s - 1, by omega⟩
    have hts : G.Adj t s := by
      have hT := hTadj (G.dist P.c s - 1) (by omega)
      have hlast : T ⟨G.dist P.c s - 1 + 1, by omega⟩ = s :=
        (congrArg T (Fin.ext (by dsimp; omega))).trans hTlast
      rwa [hlast] at hT
    have hdist_vt : r ≤ G.dist v t := by
      have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hts
      have htri := dist_triangle_connected h v t s
      omega
    have hdist_ct : G.dist P.c t ≤ r - 1 := by
      have hd := hTdist ⟨0, by omega⟩ ⟨G.dist P.c s - 1, by omega⟩
      rw [hT0] at hd
      dsimp only at hd
      change G.dist P.c t = _ at hd
      omega
    have hsW : s ∈ W := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_, ?_⟩
      · rintro rfl; simp at hs_dist
      · intro hadj; have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj; omega
    have htW : t ∈ W := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_, ?_⟩
      · intro htv; rw [htv] at hdist_vt; simp at hdist_vt; omega
      · intro hadj; have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj; omega
    have hA_dist_le : ∀ a ∈ A, G.dist v a ≤ e - 1 := by
      intro a ha
      rcases Finset.mem_union.mp ha with haQ | haR
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp haQ
        exact hdist_q_le i (hiq_prop i (Finset.mem_filter.mp hi).2).1
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp haR
        have hbj := (Finset.mem_filter.mp hj).2
        have hj_lt : j.1 < e := by
          by_contra hge
          have hje : j.1 = e := by omega
          rw [hje] at hbj; simp [hnir_e] at hbj
        exact hdist_rp_le j hj_lt
    have hs_nadj_A : ∀ a ∈ A, ¬G.Adj s a := by
      intro a ha hadj
      have h1 := hA_dist_le a ha
      have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
      have htri := dist_triangle_connected h v a s
      omega
    have hA'_ind : G.IsIndepSet ((insert s A : Finset α) : Set α) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact hs_nadj_A y hy
      · exact fun hadj => hs_nadj_A x hx hadj.symm
      · exact hA_ind hx hy hxy
    have ht_notN : t ∉ N := by
      intro htN
      rcases Finset.mem_union.mp htN with htQ | htR
      · obtain ⟨i, hi, hqi_eq⟩ := Finset.mem_image.mp htQ
        have hp := (Finset.mem_filter.mp hi).2
        unfold Footprint.isQNbhd at hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        have h1 := hdist_q_le i hp.1.1.1.1
        rw [hqi_eq] at h1
        omega
      · obtain ⟨j, hj, hrj_eq⟩ := Finset.mem_image.mp htR
        by_cases hje : j.1 < e
        · have h1 := hdist_rp_le j hje
          rw [hrj_eq] at h1
          omega
        · have hjeq : j.1 = e := by omega
          by_cases hre : e = r
          · have hdc : G.dist P.c (P.rp j) = e := by
              have hd := P.hrp_dist ⟨0, by omega⟩ j
              rw [P.hrp_0] at hd; dsimp only at hd; omega
            rw [hrj_eq] at hdc
            omega
          · have h1 := hdist_rp_le ⟨e - 1, by omega⟩ (show e - 1 < e by omega)
            have hadj_e : G.Adj (P.rp ⟨e - 1, by omega⟩) (P.rp j) := by
              have hstep := P.hrp_adj (e - 1) (by omega)
              have hj_eq : (⟨e - 1 + 1, by omega⟩ : Fin (e + 1)) = j := Fin.ext (by dsimp; omega)
              rwa [hj_eq] at hstep
            have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_e
            have htri := dist_triangle_connected h v (P.rp ⟨e - 1, by omega⟩) (P.rp j)
            rw [hrj_eq] at h2 htri
            omega
    refine ⟨insert s A, insert t N,
      Finset.insert_subset hsW hAW, hA'_ind,
      Finset.insert_subset htW hNW, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huN
      · exact ⟨s, Finset.mem_insert_self s A, hts.symm⟩
      · obtain ⟨a, haA, hau⟩ := hNA u huN
        exact ⟨a, Finset.mem_insert_of_mem haA, hau⟩
    · rw [Finset.card_insert_of_notMem ht_notN, hN_card_eq]
      omega

/-- **Main Theorem for `ecc(C) ≥ 4`.** -/
theorem indepDominationNumber_le_sw_sub_ecc_add_two_of_ge_four
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (he4 : 4 ≤ ecc G G.center) :
    (indepDominationNumber G : ℤ) ≤ szekeresWilfNumber Gᶜ - ecc G G.center + 2 := by
  have : Nonempty α := h.nonempty
  obtain ⟨v, hv_sw⟩ := exists_vertex_card_nonClosedNbhd_le_sw G
  obtain ⟨P⟩ := exists_QRPaths h he4
  have hgoal : ∃ A N : Finset α, A ⊆ nonClosedNbhd G v ∧ G.IsIndepSet (A : Set α) ∧
      N ⊆ nonClosedNbhd G v ∧ (∀ u ∈ N, ∃ a ∈ A, G.Adj a u) ∧ ecc G G.center - 1 ≤ N.card := by
    by_cases he8 : 8 ≤ ecc G G.center
    · exact drop_of_ge_eight h he8 P v
    · exact drop_of_4567 h (by omega) rfl P v
  obtain ⟨A, N, hAW, hAind, hNW, hNA, hNcard⟩ := hgoal
  have hdrop := indepDominationNumber_add_le_card_nonClosedNbhd G v hAW hAind hNW hNA
  omega

end WOWII434e
