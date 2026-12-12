module

public import WOWII434e.Common

/-!
# Case `ecc(C) ≥ 2` when `i(G) = SW(Gᶜ) + 1` (Impossible)

We prove via a clean infinite descent on `|V \ N_{Gᶜ}[u]|` that for every finite simple connected
graph `G` with `|V| > 3`, if `ecc G G.center ≥ 2`, then
$$i(G) \le \mathrm{SW}(G^c).$$
In particular, this immediately resolves the `ecc(C) = 2` case of Conjecture 434e.
-/

@[expose] public section

namespace WOWII434e

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A `k`-degeneracy ordering of `H`: an injective `ord : α → ℕ` such that every vertex has at most
`k` neighbors with larger `ord` value. -/
private lemma exists_degeneracy_order (H : SimpleGraph α) [DecidableRel H.Adj] :
    ∃ ord : α → ℕ, Function.Injective ord ∧
      ∀ v : α, (Finset.univ.filter fun w => H.Adj v w ∧ ord v < ord w).card ≤
        szekeresWilfNumber H := by
  classical
  let k := szekeresWilfNumber H
  have hsub : ∀ n : ℕ, ∀ S : Finset α, S.card = n →
      ∃ ord : α → ℕ, (∀ x ∈ S, ∀ y ∈ S, ord x = ord y → x = y) ∧
        ∀ v ∈ S, (S.filter fun w => H.Adj v w ∧ ord v < ord w).card ≤ k := by
    intro n
    induction n with
    | zero =>
      intro S hS
      have hSe : S = ∅ := Finset.card_eq_zero.mp hS
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro x hx; simp [hSe] at hx
      · intro v hv; simp [hSe] at hv
    | succ n ih =>
      intro S hS
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v₀, hv₀S, hv₀_min⟩ := Finset.exists_min_image S
        (fun u => (S.filter (H.Adj u)).card) hSne
      have hv₀_deg : (S.filter (H.Adj v₀)).card ≤ k := by
        have hinf : (S.filter (H.Adj v₀)).card ≤
            S.inf' hSne fun u => (S.filter (H.Adj u)).card := by
          rw [Finset.le_inf'_iff]
          intro u hu
          exact hv₀_min u hu
        calc (S.filter (H.Adj v₀)).card
            ≤ S.inf' hSne fun u => (S.filter (H.Adj u)).card := hinf
          _ = if h : S.Nonempty then S.inf' h fun u => (S.filter (H.Adj u)).card else 0 := by
              simp [hSne]
          _ ≤ k := by
              unfold k szekeresWilfNumber
              exact Finset.le_sup (f := fun T : Finset α =>
                if h : T.Nonempty then T.inf' h fun u => (T.filter (H.Adj u)).card else 0)
                (Finset.mem_powerset.mpr (Finset.subset_univ S))
      have hcard_erase : (S.erase v₀).card = n := by
        rw [Finset.card_erase_of_mem hv₀S]; omega
      obtain ⟨ord', hinj', hdeg'⟩ := ih (S.erase v₀) hcard_erase
      let ord : α → ℕ := fun x => if x = v₀ then 0 else ord' x + 1
      refine ⟨ord, ?_, ?_⟩
      · intro x hx y hy hxy
        by_cases h1 : x = v₀ <;> by_cases h2 : y = v₀
        · rw [h1, h2]
        · simp [ord, h1, h2] at hxy
        · simp [ord, h1, h2] at hxy
        · simp [ord, h1, h2] at hxy
          exact hinj' x (Finset.mem_erase.mpr ⟨h1, hx⟩) y (Finset.mem_erase.mpr ⟨h2, hy⟩) hxy
      · intro v hv
        by_cases hvv₀ : v = v₀
        · subst hvv₀
          calc (S.filter fun w => H.Adj v w ∧ ord v < ord w).card
              ≤ (S.filter (H.Adj v)).card :=
                Finset.card_le_card fun w hw =>
                  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.1⟩
            _ ≤ k := hv₀_deg
        · have hv' : v ∈ S.erase v₀ := Finset.mem_erase.mpr ⟨hvv₀, hv⟩
          have hsub_f : (S.filter fun w => H.Adj v w ∧ ord v < ord w) ⊆
              ((S.erase v₀).filter fun w => H.Adj v w ∧ ord' v < ord' w) := by
            intro w hw
            obtain ⟨hwS, hadj, hlt⟩ := Finset.mem_filter.mp hw
            have hwne : w ≠ v₀ := by
              rintro rfl
              simp [ord, hvv₀] at hlt
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwne, hwS⟩, hadj, ?_⟩
            simp [ord, hvv₀, hwne] at hlt
            omega
          exact (Finset.card_le_card hsub_f).trans (hdeg' v hv')
  obtain ⟨ord, hinj, hdeg⟩ := hsub (Fintype.card α) Finset.univ rfl
  exact ⟨ord, fun x y hxy => hinj x (Finset.mem_univ x) y (Finset.mem_univ y) hxy,
    fun v => hdeg v (Finset.mem_univ v)⟩

/-- In a graph `H` with `k`-degeneracy ordering `ord`, every clique has size at most `k + 1`. -/
private lemma card_clique_le_succ_of_degeneracy (H : SimpleGraph α) [DecidableRel H.Adj] {k : ℕ}
    {ord : α → ℕ} (hinj : Function.Injective ord)
    (hdeg : ∀ v : α, (Finset.univ.filter fun w => H.Adj v w ∧ ord v < ord w).card ≤ k)
    {K : Finset α} (hK : H.IsClique (K : Set α)) : K.card ≤ k + 1 := by
  classical
  by_cases hKne : K.Nonempty
  · obtain ⟨q, hqK, hq_min⟩ := Finset.exists_min_image K ord hKne
    have hsub : K.erase q ⊆ Finset.univ.filter fun w => H.Adj q w ∧ ord q < ord w := by
      intro w hw
      obtain ⟨hwne, hwK⟩ := Finset.mem_erase.mp hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, hK hqK hwK hwne.symm, ?_⟩
      have hle : ord q ≤ ord w := hq_min w hwK
      have hne_ord : ord q ≠ ord w := fun heq => hwne (hinj heq).symm
      omega
    have hle := (Finset.card_le_card hsub).trans (hdeg q)
    rw [Finset.card_erase_of_mem hqK] at hle
    have hpos : 0 < K.card := Finset.card_pos.mpr hKne
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hKne]; simp

/-- If `K` is a `(k + 1)`-clique in `H` and `q ∈ K` minimizes `ord`, then `K.erase q` equals
the forward neighborhood `N^+(q)` of `q`. -/
private lemma clique_erase_eq_fwdNbhd (H : SimpleGraph α) [DecidableRel H.Adj] {k : ℕ}
    {ord : α → ℕ} (hinj : Function.Injective ord)
    (hdeg : ∀ v : α, (Finset.univ.filter fun w => H.Adj v w ∧ ord v < ord w).card ≤ k)
    {K : Finset α} (hK : H.IsClique (K : Set α)) (hKcard : K.card = k + 1)
    {q : α} (hqK : q ∈ K) (hq_min : ∀ x ∈ K, ord q ≤ ord x) :
    K.erase q = Finset.univ.filter fun w => H.Adj q w ∧ ord q < ord w := by
  classical
  have hsub : K.erase q ⊆ Finset.univ.filter fun w => H.Adj q w ∧ ord q < ord w := by
    intro w hw
    obtain ⟨hwne, hwK⟩ := Finset.mem_erase.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, hK hqK hwK hwne.symm, ?_⟩
    have hle : ord q ≤ ord w := hq_min w hwK
    have hne_ord : ord q ≠ ord w := fun heq => hwne (hinj heq).symm
    omega
  have hcard_eq : (K.erase q).card = k := by rw [Finset.card_erase_of_mem hqK]; omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq]; exact hdeg q)

/-- A vertex `w` is "bad" in `H` (corresponding to `ecc_G(w) ≥ 3` in `G = Hᶜ`) if there exists
a neighbor `z` of `w` in `H` such that `N_H[w] ∪ N_H[z] = V`. -/
private def IsBad (H : SimpleGraph α) (w : α) : Prop :=
  ∃ z : α, H.Adj w z ∧ ∀ x : α, x = w ∨ x = z ∨ H.Adj w x ∨ H.Adj z x

/-- **Core Complement Descent Theorem.**
If `H` is `k`-degenerate, has no dominating vertex, and every vertex and edge of `H` lies in a
`(k + 1)`-clique, then there is NO vertex `u` whose non-neighborhood `U(u) = {y | y ≠ u ∧ ¬H.Adj u y}`
consists solely of bad vertices. -/
private lemma not_exists_all_nonneighbors_bad (H : SimpleGraph α) [DecidableRel H.Adj]
    {k : ℕ} {ord : α → ℕ} (hinj : Function.Injective ord)
    (hdeg : ∀ v : α, (Finset.univ.filter fun w => H.Adj v w ∧ ord v < ord w).card ≤ k)
    (hnodom : ∀ v : α, ∃ w : α, w ≠ v ∧ ¬H.Adj v w)
    (hv_clq : ∀ v : α, ∃ K : Finset α, v ∈ K ∧ K.card = k + 1 ∧ H.IsClique (K : Set α))
    (he_clq : ∀ u v : α, H.Adj u v →
      ∃ K : Finset α, u ∈ K ∧ v ∈ K ∧ K.card = k + 1 ∧ H.IsClique (K : Set α)) :
    ¬∃ u : α, ∀ y : α, y ≠ u → ¬H.Adj u y → IsBad H y := by
  classical
  -- Step 1: No bad vertex has degree ≤ k.
  have hbad_deg : ∀ w : α, IsBad H w → k < (Finset.univ.filter (H.Adj w)).card := by
    intro w ⟨z, hwz, hcov⟩
    by_contra hle
    push Not at hle
    obtain ⟨K, hwK, hKcard, hKclq⟩ := hv_clq w
    have hKsub : K.erase w ⊆ Finset.univ.filter (H.Adj w) := by
      intro x hx
      obtain ⟨hxne, hxK⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hKclq hwK hxK hxne.symm⟩
    have hKeq : K.erase w = Finset.univ.filter (H.Adj w) :=
      Finset.eq_of_subset_of_card_le hKsub (by rw [Finset.card_erase_of_mem hwK]; omega)
    have hzK : z ∈ K := by
      have : z ∈ K.erase w := by rw [hKeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hwz⟩
      exact Finset.mem_of_mem_erase this
    obtain ⟨t, htz, hnt⟩ := hnodom z
    rcases hcov t with rfl | rfl | hwt | hzt
    · exact hnt hwz.symm
    · exact htz rfl
    · have htK : t ∈ K := by
        have : t ∈ K.erase w := by rw [hKeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, hwt⟩
        exact Finset.mem_of_mem_erase this
      exact hnt (hKclq hzK htK htz.symm)
    · exact hnt hzt
  -- Step 2: Strong descent on `|U(u)|`
  let U : α → Finset α := fun u => Finset.univ.filter fun y => y ≠ u ∧ ¬H.Adj u y
  intro hex
  let good : Finset α := Finset.univ.filter fun u => ∀ y ∈ U u, IsBad H y
  have hgood_ne : good.Nonempty := by
    obtain ⟨u, hu⟩ := hex
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun y hy => ?_⟩⟩
    obtain ⟨_, hne, hnadj⟩ := Finset.mem_filter.mp hy
    exact hu y hne hnadj
  obtain ⟨u, hu_good, hu_min⟩ := Finset.exists_min_image good (fun x => (U x).card) hgood_ne
  have hu_all_bad : ∀ y ∈ U u, IsBad H y := (Finset.mem_filter.mp hu_good).2
  have hU_ne : (U u).Nonempty := by
    obtain ⟨y, hyne, hynadj⟩ := hnodom u
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyne, hynadj⟩⟩
  let B : Finset α := Finset.univ.filter fun b => b ∉ U u ∧ ∃ y ∈ U u, H.Adj b y
  have hB_adj_u : ∀ b ∈ B, H.Adj u b := by
    intro b hb
    obtain ⟨_, hbnotU, y, hyU, hby⟩ := Finset.mem_filter.mp hb
    have hbu : b ≠ u := by
      rintro rfl
      exact (Finset.mem_filter.mp hyU).2.2 hby
    by_contra hnadj
    exact hbnotU (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbu, hnadj⟩)
  let S : Finset α := U u ∪ B
  have hS_ne : S.Nonempty := hU_ne.mono Finset.subset_union_left
  obtain ⟨m, hmS, hm_min⟩ := Finset.exists_min_image S ord hS_ne
  -- Show `m ∉ U u`
  have hm_notU : m ∉ U u := by
    intro hmU
    have hNsub : Finset.univ.filter (H.Adj m) ⊆
        Finset.univ.filter fun w => H.Adj m w ∧ ord m < ord w := by
      intro w hw
      have hmw : H.Adj m w := (Finset.mem_filter.mp hw).2
      have hwS : w ∈ S := by
        by_cases hwU : w ∈ U u
        · exact Finset.mem_union_left B hwU
        · exact Finset.mem_union_right (U u)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwU, m, hmU, hmw.symm⟩)
      have hle : ord m ≤ ord w := hm_min w hwS
      have hne_ord : ord m ≠ ord w := fun heq => hmw.ne (hinj heq)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hmw, by omega⟩
    have hle : (Finset.univ.filter (H.Adj m)).card ≤ k :=
      (Finset.card_le_card hNsub).trans (hdeg m)
    have hgt := hbad_deg m (hu_all_bad m hmU)
    omega
  have hmB : m ∈ B := by
    rcases Finset.mem_union.mp hmS with hmU | hmB
    · exact (hm_notU hmU).elim
    · exact hmB
  -- Show `ord u < ord m`
  have hu_lt_m : ord u < ord m := by
    obtain ⟨_, _, y₀, hy₀U, hmy₀⟩ := Finset.mem_filter.mp hmB
    obtain ⟨K, hmK, hy₀K, hKcard, hKclq⟩ := he_clq m y₀ hmy₀
    have hKsubS : K ⊆ S := by
      intro x hxK
      by_cases hxy : x = y₀
      · subst hxy; exact Finset.mem_union_left B hy₀U
      · by_cases hxU : x ∈ U u
        · exact Finset.mem_union_left B hxU
        · exact Finset.mem_union_right (U u)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxU, y₀, hy₀U, hKclq hxK hy₀K hxy⟩)
    have hm_minK : ∀ x ∈ K, ord m ≤ ord x := fun x hxK => hm_min x (hKsubS hxK)
    have hfwd := clique_erase_eq_fwdNbhd H hinj hdeg hKclq hKcard hmK hm_minK
    have hu_notK : u ∉ K := by
      intro huK
      have huy_ne : u ≠ y₀ := (Finset.mem_filter.mp hy₀U).2.1.symm
      exact (Finset.mem_filter.mp hy₀U).2.2 (hKclq huK hy₀K huy_ne)
    have hmu : H.Adj m u := (hB_adj_u m hmB).symm
    have hnot_lt : ¬(ord m < ord u) := by
      intro hlt
      have hu_fwd : u ∈ Finset.univ.filter fun w => H.Adj m w ∧ ord m < ord w :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hmu, hlt⟩
      rw [← hfwd] at hu_fwd
      exact hu_notK (Finset.mem_of_mem_erase hu_fwd)
    have hne_ord : ord u ≠ ord m := fun heq => hmu.ne' (hinj heq)
    omega
  -- Therefore `ord u < ord s` for ALL `s ∈ S = U u ∪ B`
  have hu_lt_S : ∀ s ∈ S, ord u < ord s := fun s hs => lt_of_lt_of_le hu_lt_m (hm_min s hs)
  -- Step 3: Pick any `y ∈ U u` and its badness partner `z`
  obtain ⟨y, hyU⟩ := hU_ne
  obtain ⟨z, hyz, hcov⟩ := hu_all_bad y hyU
  have hzB : z ∈ B := by
    have hu_ne_y : u ≠ y := (Finset.mem_filter.mp hyU).2.1.symm
    have hu_nadj_y : ¬H.Adj y u := fun hadj => (Finset.mem_filter.mp hyU).2.2 hadj.symm
    have huz : H.Adj z u := by
      rcases hcov u with rfl | rfl | hyu | hzu
      · exact (hu_ne_y rfl).elim
      · exact ((Finset.mem_filter.mp hyU).2.2 hyz.symm).elim
      · exact (hu_nadj_y hyu).elim
      · exact hzu
    have hznotU : z ∉ U u := fun hzU => (Finset.mem_filter.mp hzU).2.2 huz.symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hznotU, y, hyU, hyz.symm⟩
  have hu_lt_z : ord u < ord z := hu_lt_S z (Finset.mem_union_right (U u) hzB)
  -- Show `U z ⊆ U u` (i.e. every `x ∉ U u` with `x ≠ z` is adjacent to `z`)
  have hUz_sub : U z ⊆ U u := by
    intro x hxUz
    by_contra hxnotU
    obtain ⟨_, hxz, hnzx⟩ := Finset.mem_filter.mp hxUz
    by_cases hxB : x ∈ B
    · have hux : H.Adj u x := hB_adj_u x hxB
      obtain ⟨Kx, huKx, hxKx, hKxcard, hKxclq⟩ := he_clq u x hux
      obtain ⟨q, hqKx, hq_min⟩ := Finset.exists_min_image Kx ord ⟨u, huKx⟩
      have hfwd_q := clique_erase_eq_fwdNbhd H hinj hdeg hKxclq hKxcard hqKx hq_min
      have hq_le_u : ord q ≤ ord u := hq_min u huKx
      have hz_in_Kx : z ∈ Kx := by
        by_cases hqu : q = u
        · subst hqu
          have hz_fwd : z ∈ Finset.univ.filter fun w => H.Adj q w ∧ ord q < ord w :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, hB_adj_u z hzB, hu_lt_z⟩
          rw [← hfwd_q] at hz_fwd
          exact Finset.mem_of_mem_erase hz_fwd
        · have hq_lt_u : ord q < ord u := by
            have hne_ord : ord q ≠ ord u := fun heq => hqu (hinj heq)
            omega
          have hq_notS : q ∉ S := fun hqS => by have := hu_lt_S q hqS; omega
          have hq_ne_y : q ≠ y := fun h => hq_notS (h ▸ Finset.mem_union_left B hyU)
          have hq_ne_z : q ≠ z := fun h => hq_notS (h ▸ Finset.mem_union_right (U u) hzB)
          have hynadj_q : ¬H.Adj y q := by
            intro hyq
            have hqnotU : q ∉ U u := fun h => hq_notS (Finset.mem_union_left B h)
            exact hq_notS (Finset.mem_union_right (U u)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqnotU, y, hyU, hyq.symm⟩))
          have hzq : H.Adj z q := by
            rcases hcov q with rfl | rfl | hyq | hzq
            · exact (hq_ne_y rfl).elim
            · exact (hq_ne_z rfl).elim
            · exact (hynadj_q hyq).elim
            · exact hzq
          have hz_fwd : z ∈ Finset.univ.filter fun w => H.Adj q w ∧ ord q < ord w :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzq.symm, lt_trans hq_lt_u hu_lt_z⟩
          rw [← hfwd_q] at hz_fwd
          exact Finset.mem_of_mem_erase hz_fwd
      exact hnzx (hKxclq hz_in_Kx hxKx hxz.symm)
    · -- `x ∉ U u` and `x ∉ B`, so `x ≠ y` and `¬H.Adj y x`
      have hxy : x ≠ y := fun h => hxnotU (h ▸ hyU)
      have hynadj_x : ¬H.Adj y x := fun hyx =>
        hxB (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxnotU, y, hyU, hyx.symm⟩)
      rcases hcov x with rfl | rfl | hyx | hzx
      · exact (hxy rfl).elim
      · exact (hxz rfl).elim
      · exact (hynadj_x hyx).elim
      · exact hnzx hzx
  -- Step 4: `z ∈ good` and `|U z| < |U u|`, contradicting minimality of `u`!
  have hz_good : z ∈ good :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun w hw => hu_all_bad w (hUz_sub hw)⟩
  have hy_not_Uz : y ∉ U z := fun hyUz => (Finset.mem_filter.mp hyUz).2.2 hyz.symm
  have hlt_card : (U z).card < (U u).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUz_sub, fun heq => hy_not_Uz (heq ▸ hyU)⟩)
  have hle := hu_min z hz_good
  omega

/-- **Main Theorem for `ecc(C) ≥ 2`:**
If `G` is a finite connected graph with `|V| > 3` and `ecc G G.center ≥ 2`, then
`i(G) ≤ SW(Gᶜ)`. -/
theorem indepDominationNumber_le_sw_of_ecc_ge_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hn : 3 < Fintype.card α) (hecc : 2 ≤ ecc G G.center) :
    indepDominationNumber G ≤ szekeresWilfNumber Gᶜ := by
  classical
  have : Nonempty α := h.nonempty
  have hle_succ : indepDominationNumber G ≤ szekeresWilfNumber Gᶜ + 1 :=
    indepDominationNumber_le_sw_add_one G
  by_contra hgt
  push Not at hgt
  set k := szekeresWilfNumber Gᶜ
  have hi_eq : indepDominationNumber G = k + 1 := by omega
  obtain ⟨ord, hinj, hdeg⟩ := exists_degeneracy_order Gᶜ
  -- Every vertex lies in a `(k + 1)`-clique of `Gᶜ`
  have hv_clq : ∀ v : α, ∃ K : Finset α, v ∈ K ∧ K.card = k + 1 ∧ Gᶜ.IsClique (K : Set α) := by
    intro v
    obtain ⟨I, hvI, _, hI_ind, hI_dom⟩ := exists_max_indep_subset G (R := Finset.univ)
      (A := {v}) (Finset.subset_univ _) (by simp)
    have hI_dom' : IsDominating G (I : Set α) := fun u => hI_dom u (Finset.mem_univ u)
    have hI_ge : k + 1 ≤ I.card := by
      rw [← hi_eq]
      exact Nat.sInf_le ⟨I, ⟨hI_ind, hI_dom', rfl⟩⟩
    have hI_clq : Gᶜ.IsClique (I : Set α) := by
      intro x hx y hy hxy
      exact ⟨hxy, hI_ind hx hy hxy⟩
    have hI_le : I.card ≤ k + 1 := card_clique_le_succ_of_degeneracy Gᶜ hinj hdeg hI_clq
    exact ⟨I, hvI (Finset.mem_singleton_self v), by omega, hI_clq⟩
  -- Every edge of `Gᶜ` lies in a `(k + 1)`-clique of `Gᶜ`
  have he_clq : ∀ u v : α, Gᶜ.Adj u v →
      ∃ K : Finset α, u ∈ K ∧ v ∈ K ∧ K.card = k + 1 ∧ Gᶜ.IsClique (K : Set α) := by
    intro u v huv
    have huv_ind : G.IsIndepSet (({u, v} : Finset α) : Set α) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact huv.2
      · exact fun hadj => huv.2 hadj.symm
      · exact (hxy rfl).elim
    obtain ⟨I, huvI, _, hI_ind, hI_dom⟩ := exists_max_indep_subset G (R := Finset.univ)
      (A := {u, v}) (Finset.subset_univ _) huv_ind
    have hI_dom' : IsDominating G (I : Set α) := fun w => hI_dom w (Finset.mem_univ w)
    have hI_ge : k + 1 ≤ I.card := by
      rw [← hi_eq]
      exact Nat.sInf_le ⟨I, ⟨hI_ind, hI_dom', rfl⟩⟩
    have hI_clq : Gᶜ.IsClique (I : Set α) := by
      intro x hx y hy hxy
      exact ⟨hxy, hI_ind hx hy hxy⟩
    have hI_le : I.card ≤ k + 1 := card_clique_le_succ_of_degeneracy Gᶜ hinj hdeg hI_clq
    exact ⟨I, huvI (by simp), huvI (by simp), by omega, hI_clq⟩
  -- No dominating vertex in `Gᶜ` (since `G` is connected and `|V| > 1`)
  have hnodom : ∀ v : α, ∃ w : α, w ≠ v ∧ ¬Gᶜ.Adj v w := by
    intro v
    obtain ⟨w, hvw⟩ := exists_adj_of_connected h (by omega) v
    exact ⟨w, hvw.ne', fun hc => hc.2 hvw⟩
  -- Show `natRadius G = 2`:
  -- First, any vertex `v` with `deg_{Gᶜ}(v) ≤ k` has `natEccent G v ≤ 2`.
  have hrad_le_two : natRadius G ≤ 2 := by
    obtain ⟨v, hv⟩ := exists_vertex_card_nonClosedNbhd_le_sw G
    rw [card_nonClosedNbhd_eq_deg_compl] at hv
    obtain ⟨K, hvK, hKcard, hKclq⟩ := hv_clq v
    have hKsub : K.erase v ⊆ Finset.univ.filter (Gᶜ.Adj v) := by
      intro x hx
      obtain ⟨hxne, hxK⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hKclq hvK hxK hxne.symm⟩
    have hKeq : K.erase v = Finset.univ.filter (Gᶜ.Adj v) :=
      Finset.eq_of_subset_of_card_le hKsub (by rw [Finset.card_erase_of_mem hvK]; omega)
    have hecc_v : natEccent G v ≤ 2 := by
      unfold natEccent
      refine Finset.sup_le fun u _ => ?_
      by_cases huv : u = v
      · subst huv; simp
      · by_cases hadj : G.Adj v u
        · have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj; omega
        · have huK : u ∈ K := by
            have : u ∈ K.erase v := by
              rw [hKeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, Ne.symm huv, hadj⟩
            exact Finset.mem_of_mem_erase this
          obtain ⟨w, huw⟩ := exists_adj_of_connected h (by omega) u
          have hw_notK : w ∉ K := fun hwK => (hKclq huK hwK huw.ne).2 huw
          have hwv_ne : w ≠ v := fun hwv => hw_notK (hwv ▸ hvK)
          have hvw : G.Adj v w := by
            by_contra hnvw
            have hw_mem : w ∈ K.erase v := by
              rw [hKeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, Ne.symm hwv_ne, hnvw⟩
            exact hw_notK (Finset.mem_of_mem_erase hw_mem)
          have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvw
          have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr huw.symm
          have htri := dist_triangle_connected h v w u
          omega
    exact (natRadius_le_natEccent v).trans hecc_v
  have hrad_ge_two : 2 ≤ natRadius G := le_trans hecc (ecc_center_le_natRadius h)
  have hrad_eq_two : natRadius G = 2 := by omega
  -- If `y ∉ G.center`, then `IsBad Gᶜ y`
  have hbad_of_not_center : ∀ y : α, y ∉ G.center → IsBad Gᶜ y := by
    intro y hy
    obtain ⟨z, hz⟩ := exists_dist_ge_succ_natRadius_of_not_mem_center h hy
    rw [hrad_eq_two] at hz
    have hyz_ne : y ≠ z := by
      rintro rfl; simp at hz
    have hynadj_z : ¬G.Adj y z := by
      intro hadj; have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj; omega
    refine ⟨z, ⟨hyz_ne, hynadj_z⟩, ?_⟩
    intro x
    by_cases hxy : x = y
    · exact Or.inl hxy
    · by_cases hxz : x = z
      · exact Or.inr (Or.inl hxz)
      · by_cases hGyx : G.Adj y x
        · by_cases hGzx : G.Adj z x
          · have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hGyx
            have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr hGzx.symm
            have htri := dist_triangle_connected h y x z
            omega
          · exact Or.inr (Or.inr (Or.inr ⟨Ne.symm hxz, hGzx⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨Ne.symm hxy, hGyx⟩))
  -- From `ecc G G.center ≥ 2`, obtain `u` with `distToSet G u G.center ≥ 2`.
  -- Then every `y` with `y ≠ u ∧ ¬Gᶜ.Adj u y` (i.e. `G.Adj u y`) satisfies `y ∉ G.center`, hence `IsBad Gᶜ y`!
  obtain ⟨u, _, hu_ecc⟩ := exists_distToSet_eq_ecc (G := G) (S := G.center) (by omega)
  apply not_exists_all_nonneighbors_bad Gᶜ hinj hdeg hnodom hv_clq he_clq
  refine ⟨u, fun y hyne hynadj => ?_⟩
  have huy : G.Adj u y := by
    by_contra hnu
    exact hynadj ⟨Ne.symm hyne, hnu⟩
  have hy_notC : y ∉ G.center := by
    intro hyC
    have h1 := distToSet_le_dist_of_mem (G := G) hyC u
    have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr huy
    omega
  exact hbad_of_not_center y hy_notC

end WOWII434e
