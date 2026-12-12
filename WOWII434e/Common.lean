module

public import WOWII434e.Defs

@[expose] public section

namespace WOWII434e

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- Any independent subset `A ⊆ R` extends to an independent subset `I ⊆ R` containing `A`
that dominates every vertex of `R`. -/
lemma exists_max_indep_subset (G : SimpleGraph α) {R A : Finset α}
    (hAR : A ⊆ R) (hA : G.IsIndepSet (A : Set α)) :
    ∃ I : Finset α, A ⊆ I ∧ I ⊆ R ∧ G.IsIndepSet (I : Set α) ∧
      ∀ u ∈ R, u ∈ I ∨ ∃ w ∈ I, G.Adj u w := by
  classical
  let cands := R.powerset.filter fun I => A ⊆ I ∧ G.IsIndepSet (I : Set α)
  have hA_mem : A ∈ cands :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAR, Finset.Subset.refl _, hA⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image cands Finset.card ⟨A, hA_mem⟩
  obtain ⟨hIR_pow, hAI, hI_ind⟩ := Finset.mem_filter.mp hI_mem
  have hIR : I ⊆ R := Finset.mem_powerset.mp hIR_pow
  refine ⟨I, hAI, hIR, hI_ind, ?_⟩
  intro u huR
  by_cases huI : u ∈ I
  · exact Or.inl huI
  · by_contra hno
    push Not at hno
    have hI'_ind : G.IsIndepSet ((insert u I : Finset α) : Set α) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact hno.2 y hy
      · exact fun hadj => hno.2 x hx hadj.symm
      · exact hI_ind hx hy hxy
    have hI'_mem : insert u I ∈ cands :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset huR hIR),
        hAI.trans (Finset.subset_insert u I), hI'_ind⟩
    have hle := hI_max (insert u I) hI'_mem
    rw [Finset.card_insert_of_notMem huI] at hle
    omega

/-- The non-closed-neighborhood `W_v = V \ N_G[v]` of a vertex `v`. -/
def nonClosedNbhd (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) : Finset α :=
  Finset.univ.filter fun u => u ≠ v ∧ ¬G.Adj v u

lemma card_nonClosedNbhd_eq_deg_compl (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    (nonClosedNbhd G v).card = (Finset.univ.filter (Gᶜ.Adj v)).card := by
  unfold nonClosedNbhd
  congr 1
  ext u
  simp [SimpleGraph.compl_adj, eq_comm]

/-- There exists a vertex `v` whose complement degree `|V \ N_G[v]|` is at most `SW(Gᶜ)`. -/
lemma exists_vertex_card_nonClosedNbhd_le_sw (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α] :
    ∃ v : α, (nonClosedNbhd G v).card ≤ szekeresWilfNumber Gᶜ := by
  obtain ⟨v, _, hv_min⟩ := Finset.exists_min_image Finset.univ
    (fun u => (Finset.univ.filter (Gᶜ.Adj u)).card) Finset.univ_nonempty
  refine ⟨v, ?_⟩
  rw [card_nonClosedNbhd_eq_deg_compl]
  have hinf : (Finset.univ.filter (Gᶜ.Adj v)).card ≤
      Finset.univ.inf' Finset.univ_nonempty fun u => (Finset.univ.filter (Gᶜ.Adj u)).card := by
    rw [Finset.le_inf'_iff]
    intro u hu
    exact hv_min u hu
  calc (Finset.univ.filter (Gᶜ.Adj v)).card
      ≤ Finset.univ.inf' Finset.univ_nonempty fun u => (Finset.univ.filter (Gᶜ.Adj u)).card := hinf
    _ = if h : (Finset.univ : Finset α).Nonempty then
          Finset.univ.inf' h fun u => (Finset.univ.filter (Gᶜ.Adj u)).card else 0 := by
        simp [Finset.univ_nonempty]
    _ ≤ szekeresWilfNumber Gᶜ := by
        unfold szekeresWilfNumber
        exact Finset.le_sup (f := fun T : Finset α =>
          if h : T.Nonempty then T.inf' h fun u => (T.filter (Gᶜ.Adj u)).card else 0)
          (Finset.mem_powerset.mpr (Finset.subset_univ _))

/-- **Golden Drop Lemma.** For any vertex `v`, any independent set `A ⊆ W_v`, and any set `N ⊆ W_v`
of vertices outside `A` each having a neighbor in `A`, we have
`i(G) + |N| ≤ |W_v| + 1`. -/
lemma indepDominationNumber_add_le_card_nonClosedNbhd (G : SimpleGraph α) [DecidableRel G.Adj]
    (v : α) {A N : Finset α}
    (hAW : A ⊆ nonClosedNbhd G v) (hA : G.IsIndepSet (A : Set α))
    (hNW : N ⊆ nonClosedNbhd G v) (hNA : ∀ u ∈ N, ∃ a ∈ A, G.Adj a u) :
    indepDominationNumber G + N.card ≤ (nonClosedNbhd G v).card + 1 := by
  classical
  obtain ⟨I_W, hAI_W, hI_WW, hI_W_ind, hI_W_dom⟩ := exists_max_indep_subset G hAW hA
  let I : Finset α := insert v I_W
  have hv_not_IW : v ∉ I_W := fun h => (Finset.mem_filter.mp (hI_WW h)).2.1 rfl
  have hI_ind : G.IsIndepSet (I : Set α) := by
    intro x hx y hy hxy
    simp only [I, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · exact (Finset.mem_filter.mp (hI_WW hy)).2.2
    · exact fun hadj => (Finset.mem_filter.mp (hI_WW hx)).2.2 hadj.symm
    · exact hI_W_ind hx hy hxy
  have hI_dom : IsDominating G (I : Set α) := by
    intro u
    by_cases huv : u = v
    · exact Or.inl (by simp [I, huv])
    · by_cases hadj : G.Adj v u
      · exact Or.inr ⟨v, by simp [I], hadj.symm⟩
      · have huW : u ∈ nonClosedNbhd G v := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv, hadj⟩
        rcases hI_W_dom u huW with huIW | ⟨w, hwIW, huw⟩
        · exact Or.inl (by simp [I, huIW])
        · exact Or.inr ⟨w, by simp [I, hwIW], huw⟩
  have hdisj : Disjoint N I_W := by
    rw [Finset.disjoint_left]
    intro u huN huIW
    obtain ⟨a, haA, hau⟩ := hNA u huN
    exact hI_W_ind (hAI_W haA) huIW hau.ne hau
  have hsum : N.card + I_W.card ≤ (nonClosedNbhd G v).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hNW hI_WW)
  have hi_le : indepDominationNumber G ≤ I.card :=
    Nat.sInf_le ⟨I, ⟨hI_ind, hI_dom, rfl⟩⟩
  have hI_card : I.card = I_W.card + 1 := Finset.card_insert_of_notMem hv_not_IW
  omega

/-- Baseline bound: `i(G) ≤ SW(Gᶜ) + 1` for every nonempty finite graph `G`. -/
lemma indepDominationNumber_le_sw_add_one (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α] :
    indepDominationNumber G ≤ szekeresWilfNumber Gᶜ + 1 := by
  obtain ⟨v, hv⟩ := exists_vertex_card_nonClosedNbhd_le_sw G
  have hdrop := indepDominationNumber_add_le_card_nonClosedNbhd G v (A := ∅) (N := ∅)
    (Finset.empty_subset _) (by simp) (Finset.empty_subset _) (by simp)
  simp only [Finset.card_empty, add_zero] at hdrop
  omega

omit [Fintype α] [DecidableEq α] in
/-- In a connected graph, `edist u v = (G.dist u v : ℕ∞)`. -/
lemma edist_eq_coe_dist {G : SimpleGraph α} (h : G.Connected) (u v : α) :
    G.edist u v = (G.dist u v : ℕ∞) := by
  have hr : G.Reachable u v := h.preconnected u v
  have hne : G.edist u v ≠ ⊤ := SimpleGraph.edist_ne_top_iff_reachable.mpr hr
  exact (ENat.natCast_toNat hne).symm

omit [Fintype α] [DecidableEq α] in
/-- In a finite connected graph, `G.dist u v ≤ G.dist u w + G.dist w v`. -/
lemma dist_triangle_connected {G : SimpleGraph α} (h : G.Connected) (u w v : α) :
    G.dist u v ≤ G.dist u w + G.dist w v :=
  h.dist_triangle

omit [DecidableEq α] in
/-- For a finite connected graph, `G.eccent u` is finite and equals the max `G.dist u w`. -/
lemma eccent_eq_coe_sup_dist {G : SimpleGraph α} (h : G.Connected) (u : α) :
    G.eccent u = ((Finset.univ.sup (fun w => G.dist u w) : ℕ) : ℕ∞) := by
  unfold SimpleGraph.eccent
  apply le_antisymm
  · refine iSup_le fun w => ?_
    rw [edist_eq_coe_dist h u w]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun w => G.dist u w) (Finset.mem_univ w))
  · have : Nonempty α := h.nonempty
    obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ (fun w => G.dist u w) Finset.univ_nonempty
    have hsup : Finset.univ.sup (fun x => G.dist u x) ≤ G.dist u w :=
      Finset.sup_le fun x hx => hw x hx
    calc ((Finset.univ.sup (fun x => G.dist u x) : ℕ) : ℕ∞)
        ≤ (G.dist u w : ℕ∞) := Nat.cast_le.mpr hsup
      _ = G.edist u w := (edist_eq_coe_dist h u w).symm
      _ ≤ ⨆ x, G.edist u x := le_iSup (fun x => G.edist u x) w

/-- Natural-valued eccentricity of a vertex `u` in a finite connected graph. -/
noncomputable def natEccent (G : SimpleGraph α) (u : α) : ℕ :=
  Finset.univ.sup fun w => G.dist u w

/-- Natural-valued radius of a finite connected graph. -/
noncomputable def natRadius (G : SimpleGraph α) [Nonempty α] : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun u => natEccent G u

omit [DecidableEq α] in
lemma dist_le_natEccent {G : SimpleGraph α} (u w : α) :
    G.dist u w ≤ natEccent G u :=
  Finset.le_sup (f := fun x => G.dist u x) (Finset.mem_univ w)

omit [DecidableEq α] in
lemma exists_dist_eq_natEccent {G : SimpleGraph α} [Nonempty α] (u : α) :
    ∃ w : α, G.dist u w = natEccent G u := by
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ (fun x => G.dist u x) Finset.univ_nonempty
  refine ⟨w, le_antisymm (dist_le_natEccent u w) ?_⟩
  exact Finset.sup_le fun x hx => hw x hx

omit [DecidableEq α] in
lemma natRadius_le_natEccent {G : SimpleGraph α} [Nonempty α] (u : α) :
    natRadius G ≤ natEccent G u :=
  Finset.inf'_le (fun x => natEccent G x) (Finset.mem_univ u)

omit [DecidableEq α] in
lemma radius_eq_coe_natRadius {G : SimpleGraph α} (h : G.Connected) :
    have : Nonempty α := h.nonempty
    G.radius = (natRadius G : ℕ∞) := by
  have : Nonempty α := h.nonempty
  unfold SimpleGraph.radius
  apply le_antisymm
  · obtain ⟨u, _, hu⟩ := Finset.exists_min_image Finset.univ (fun x => natEccent G x) Finset.univ_nonempty
    have hinf : natEccent G u ≤ natRadius G := by
      unfold natRadius
      have : Finset.univ.inf' Finset.univ_nonempty (fun x => natEccent G x) = natEccent G u :=
        le_antisymm (Finset.inf'_le _ (Finset.mem_univ u))
          (Finset.le_inf' _ _ fun x hx => hu x hx)
      omega
    calc ⨅ x, G.eccent x ≤ G.eccent u := iInf_le _ u
      _ = (natEccent G u : ℕ∞) := eccent_eq_coe_sup_dist h u
      _ ≤ (natRadius G : ℕ∞) := Nat.cast_le.mpr hinf
  · refine le_iInf fun u => ?_
    rw [eccent_eq_coe_sup_dist h u]
    exact Nat.cast_le.mpr (natRadius_le_natEccent u)

omit [DecidableEq α] in
lemma mem_center_iff_natEccent {G : SimpleGraph α} (h : G.Connected) (u : α) :
    have : Nonempty α := h.nonempty
    u ∈ G.center ↔ natEccent G u = natRadius G := by
  have : Nonempty α := h.nonempty
  rw [SimpleGraph.mem_center_iff, eccent_eq_coe_sup_dist h u, radius_eq_coe_natRadius h]
  exact Nat.cast_inj

omit [DecidableEq α] in
/-- If `u ∉ G.center`, then `natEccent G u ≥ natRadius G + 1`, so there is `w` with `dist u w ≥ natRadius G + 1`. -/
lemma exists_dist_ge_succ_natRadius_of_not_mem_center {G : SimpleGraph α} (h : G.Connected)
    {u : α} (hu : u ∉ G.center) :
    have : Nonempty α := h.nonempty
    ∃ w : α, natRadius G + 1 ≤ G.dist u w := by
  have : Nonempty α := h.nonempty
  have hne : natEccent G u ≠ natRadius G := fun heq => hu ((mem_center_iff_natEccent h u).mpr heq)
  have hle : natRadius G ≤ natEccent G u := natRadius_le_natEccent u
  obtain ⟨w, hw⟩ := exists_dist_eq_natEccent (G := G) u
  exact ⟨w, by omega⟩

omit [Fintype α] [DecidableEq α] in
/-- Extract a shortest path as a function `Fin (G.dist u v + 1) → α`. -/
lemma exists_shortest_path_fun {G : SimpleGraph α} (h : G.Connected) (u v : α) :
    ∃ p : Fin (G.dist u v + 1) → α,
      p ⟨0, Nat.zero_lt_succ _⟩ = u ∧
      p ⟨G.dist u v, Nat.lt_succ_self _⟩ = v ∧
      (∀ (i : ℕ) (hi : i < G.dist u v),
        G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩)) ∧
      (∀ i j : Fin (G.dist u v + 1), G.dist (p i) (p j) = Int.natAbs ((i : ℤ) - (j : ℤ))) := by
  obtain ⟨w, hw⟩ := (h.preconnected u v).exists_walk_length_eq_dist
  refine ⟨fun i => w.getVert i.1, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [← hw]; exact w.getVert_length
  · intro i hi
    exact w.adj_getVert_succ (show i < w.length by omega)
  · intro i j
    have hle_ij : ∀ a b : Fin (G.dist u v + 1), a.1 ≤ b.1 → G.dist (w.getVert a.1) (w.getVert b.1) = b.1 - a.1 := by
      intro a b hab
      have hwalk_le : ∀ x y : ℕ, x ≤ y → y ≤ w.length →
          G.dist (w.getVert x) (w.getVert y) ≤ y - x := by
        intro x y hxy hy
        induction y with
        | zero =>
          have hx0 : x = 0 := by omega
          subst hx0; simp
        | succ y ih =>
          by_cases hxe : x = y + 1
          · subst hxe; simp
          · have hxy' : x ≤ y := by omega
            have h1 := ih hxy' (by omega)
            have hadj : G.Adj (w.getVert y) (w.getVert (y + 1)) := w.adj_getVert_succ (by omega)
            have h2 : G.dist (w.getVert y) (w.getVert (y + 1)) = 1 :=
              SimpleGraph.dist_eq_one_iff_adj.mpr hadj
            have htri := dist_triangle_connected h (w.getVert x) (w.getVert y) (w.getVert (y + 1))
            omega
      have h1 := hwalk_le 0 a.1 (Nat.zero_le _) (by omega)
      have h2 := hwalk_le a.1 b.1 hab (by omega)
      have h3 := hwalk_le b.1 w.length (by omega) le_rfl
      have htri1 := dist_triangle_connected h (w.getVert 0) (w.getVert a.1) (w.getVert b.1)
      have htri2 := dist_triangle_connected h (w.getVert 0) (w.getVert b.1) (w.getVert w.length)
      simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] at h1 h3 htri1 htri2
      omega
    rcases le_total i.1 j.1 with hij | hji
    · rw [hle_ij i j hij]; omega
    · rw [SimpleGraph.dist_comm, hle_ij j i hji]; omega

omit [DecidableEq α] in
/-- Basic properties of `distToSet` and `ecc` for `G.center`. -/
lemma distToSet_le_dist_of_mem {G : SimpleGraph α} {S : Set α} {c : α} (hc : c ∈ S) (v : α) :
    distToSet G v S ≤ G.dist v c := by
  classical
  unfold distToSet
  have hne : S.toFinset.Nonempty := ⟨c, Set.mem_toFinset.mpr hc⟩
  rw [dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hc))

omit [DecidableEq α] in
lemma exists_mem_dist_eq_distToSet {G : SimpleGraph α} {S : Set α} (hS : S.Nonempty) (v : α) :
    ∃ c ∈ S, G.dist v c = distToSet G v S := by
  classical
  unfold distToSet
  have hne : S.toFinset.Nonempty := by
    obtain ⟨c, hc⟩ := hS
    exact ⟨c, Set.mem_toFinset.mpr hc⟩
  rw [dite_eq_left hne]
  have hmem := Finset.min'_mem (S.toFinset.image fun s => G.dist v s) (Finset.Nonempty.image hne _)
  obtain ⟨c, hc, hceq⟩ := Finset.mem_image.mp hmem
  exact ⟨c, Set.mem_toFinset.mp hc, hceq⟩

omit [DecidableEq α] in
lemma distToSet_le_ecc {G : SimpleGraph α} {S : Set α} (v : α) :
    distToSet G v S ≤ ecc G S := by
  classical
  by_cases hv : v ∈ S
  · have h0 : distToSet G v S ≤ G.dist v v := distToSet_le_dist_of_mem hv v
    simp only [SimpleGraph.dist_self] at h0
    omega
  · unfold ecc
    have hne : (Finset.univ.filter fun x => x ∉ S).Nonempty :=
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    rw [dite_eq_left hne]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun v => distToSet G v S)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩))

omit [DecidableEq α] in
lemma exists_distToSet_eq_ecc {G : SimpleGraph α} {S : Set α} (hecc : 0 < ecc G S) :
    ∃ u : α, u ∉ S ∧ distToSet G u S = ecc G S := by
  classical
  unfold ecc at hecc ⊢
  by_cases hne : (Finset.univ.filter fun x => x ∉ S).Nonempty
  · rw [dite_eq_left hne] at hecc ⊢
    have hmem := Finset.max'_mem ((Finset.univ.filter fun x => x ∉ S).image fun v => distToSet G v S)
      (Finset.Nonempty.image hne _)
    obtain ⟨u, hu, hueq⟩ := Finset.mem_image.mp hmem
    exact ⟨u, (Finset.mem_filter.mp hu).2, hueq⟩
  · rw [dite_eq_right hne] at hecc
    omega

omit [DecidableEq α] in
/-- `ecc G G.center ≤ natRadius G` for any finite connected graph. -/
lemma ecc_center_le_natRadius {G : SimpleGraph α} (h : G.Connected) :
    have : Nonempty α := h.nonempty
    ecc G G.center ≤ natRadius G := by
  have : Nonempty α := h.nonempty
  by_cases h0 : ecc G G.center = 0
  · omega
  · obtain ⟨u, _, hu⟩ := exists_distToSet_eq_ecc (G := G) (S := G.center) (by omega)
    obtain ⟨c, hc⟩ := SimpleGraph.center_nonempty (G := G)
    have h1 : distToSet G u G.center ≤ G.dist u c := distToSet_le_dist_of_mem hc u
    have h2 : G.dist u c = G.dist c u := SimpleGraph.dist_comm
    have h3 : G.dist c u ≤ natEccent G c := dist_le_natEccent c u
    have h4 : natEccent G c = natRadius G := (mem_center_iff_natEccent h c).mp hc
    omega

omit [DecidableEq α] in
/-- In a connected graph with `Fintype.card α > 1`, every vertex has a neighbor. -/
lemma exists_adj_of_connected {G : SimpleGraph α} (h : G.Connected) (hn : 1 < Fintype.card α) (v : α) :
    ∃ w : α, G.Adj v w := by
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card hn v
  obtain ⟨p⟩ := h.preconnected v w
  cases p with
  | nil => exact (hw rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩

end WOWII434e
