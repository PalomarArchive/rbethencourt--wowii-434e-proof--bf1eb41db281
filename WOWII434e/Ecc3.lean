module

public import WOWII434e.Common

/-!
# Case `ecc(C) = 3`

If `G` is connected and `ecc G G.center = 3`, we prove that for every vertex `v`,
`i(G) + 2 ≤ |V \ N_G[v]| + 1`, and in particular picking `v` with `|V \ N_G[v]| ≤ SW(Gᶜ)` gives
$$i(G) \le \mathrm{SW}(G^c) - 1 = \mathrm{SW}(G^c) - \operatorname{ecc}(C) + 2.$$
-/

@[expose] public section

namespace WOWII434e

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem indepDominationNumber_le_sw_sub_one_of_ecc_eq_three (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hecc : ecc G G.center = 3) :
    (indepDominationNumber G : ℤ) ≤ szekeresWilfNumber Gᶜ - 1 := by
  classical
  have : Nonempty α := h.nonempty
  obtain ⟨v, hv_sw⟩ := exists_vertex_card_nonClosedNbhd_le_sw G
  let W := nonClosedNbhd G v
  -- Either there exists an independent set `A ⊆ W` with ≥ 2 neighbors in `W`, or `G[W]` has ≤ 1 edge.
  by_cases hgood : ∃ A N : Finset α, A ⊆ W ∧ G.IsIndepSet (A : Set α) ∧
      N ⊆ W ∧ (∀ u ∈ N, ∃ a ∈ A, G.Adj a u) ∧ 2 ≤ N.card
  · obtain ⟨A, N, hAW, hAind, hNW, hNA, hNcard⟩ := hgood
    have hdrop := indepDominationNumber_add_le_card_nonClosedNbhd G v hAW hAind hNW hNA
    change indepDominationNumber G + N.card ≤ W.card + 1 at hdrop
    change W.card ≤ szekeresWilfNumber Gᶜ at hv_sw
    omega
  · -- Derive a contradiction from `¬hgood`: `G[W]` has at most one unordered edge!
    exfalso
    have hrad_ge3 : 3 ≤ natRadius G := by
      have := ecc_center_le_natRadius h; omega
    have hecc_v_ge3 : 3 ≤ natEccent G v := le_trans hrad_ge3 (natRadius_le_natEccent v)
    obtain ⟨z₀, hz₀⟩ := exists_dist_eq_natEccent (G := G) v
    obtain ⟨p, hp0, hplast, hpadj, hpdist⟩ := exists_shortest_path_fun h v z₀
    have hd_ge3 : 3 ≤ G.dist v z₀ := by omega
    let y : α := p ⟨1, by omega⟩
    let w : α := p ⟨2, by omega⟩
    let x : α := p ⟨3, by omega⟩
    have hvy : G.Adj v y := by
      have := hpadj 0 (by omega)
      rwa [hp0] at this
    have hyw : G.Adj y w := hpadj 1 (by omega)
    have hwx : G.Adj w x := hpadj 2 (by omega)
    have hdw : G.dist v w = 2 := by
      have := hpdist ⟨0, by omega⟩ ⟨2, by omega⟩
      rw [hp0] at this
      simpa [w] using this
    have hdx : G.dist v x = 3 := by
      have := hpdist ⟨0, by omega⟩ ⟨3, by omega⟩
      rw [hp0] at this
      simpa [x] using this
    have hmemW_of_dist_ge2 : ∀ u : α, 2 ≤ G.dist v u → u ∈ W := by
      intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_, ?_⟩
      · rintro rfl; simp at hu
      · intro hadj; have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj; omega
    have hwW : w ∈ W := hmemW_of_dist_ge2 w (by omega)
    have hxW : x ∈ W := hmemW_of_dist_ge2 x (by omega)
    -- Every edge in `W` must be `{w, x}`!
    have honly_edge : ∀ a ∈ W, ∀ b ∈ W, G.Adj a b → (a = w ∧ b = x) ∨ (a = x ∧ b = w) := by
      intro a haW b hbW hab
      -- First: no vertex in `W` has two distinct neighbors in `W`
      have hdeg_le1 : ∀ u ∈ W, ∀ b₁ ∈ W, ∀ b₂ ∈ W, G.Adj u b₁ → G.Adj u b₂ → b₁ = b₂ := by
        intro u huW b₁ hb₁W b₂ hb₂W hub₁ hub₂
        by_contra hne
        apply hgood
        refine ⟨{u}, {b₁, b₂}, Finset.singleton_subset_iff.mpr huW, by simp,
          Finset.insert_subset hb₁W (Finset.singleton_subset_iff.mpr hb₂W), ?_, ?_⟩
        · intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact ⟨u, Finset.mem_singleton_self u, hub₁⟩
          · exact ⟨u, Finset.mem_singleton_self u, hub₂⟩
        · rw [Finset.card_pair hne]
      by_cases haw : a = w
      · exact Or.inl ⟨haw, hdeg_le1 w hwW b hbW x hxW (haw ▸ hab) hwx⟩
      · by_cases hax : a = x
        · exact Or.inr ⟨hax, hdeg_le1 x hxW b hbW w hwW (hax ▸ hab) hwx.symm⟩
        · by_cases hbw : b = w
          · exact (hax (hdeg_le1 w hwW a haW x hxW (hbw ▸ hab.symm) hwx)).elim
          · by_cases hbx : b = x
            · exact (haw (hdeg_le1 x hxW a haW w hwW (hbx ▸ hab.symm) hwx.symm)).elim
            · -- `{a, b}` and `{w, x}` are vertex-disjoint edges in `W`
              have haw_nadj : ¬G.Adj a w := fun h => hbw (hdeg_le1 a haW b hbW w hwW hab h)
              have hax_nadj : ¬G.Adj a x := fun h => hbx (hdeg_le1 a haW b hbW x hxW hab h)
              exfalso
              apply hgood
              refine ⟨{a, w}, {b, x},
                Finset.insert_subset haW (Finset.singleton_subset_iff.mpr hwW),
                ?_,
                Finset.insert_subset hbW (Finset.singleton_subset_iff.mpr hxW),
                ?_, ?_⟩
              · intro u₁ hu₁ u₂ hu₂ hne
                simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                  Set.mem_singleton_iff] at hu₁ hu₂
                rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
                · exact (hne rfl).elim
                · exact haw_nadj
                · exact fun h => haw_nadj h.symm
                · exact (hne rfl).elim
              · intro t ht
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact ⟨a, by simp, hab⟩
                · exact ⟨w, by simp, hwx⟩
              · rw [Finset.card_pair hbx]
    -- Every vertex `z ≠ x` has `G.dist v z ≤ 2`!
    have hdist_v_le2 : ∀ z : α, z ≠ x → G.dist v z ≤ 2 := by
      intro z hzx
      by_contra hgt
      push Not at hgt
      obtain ⟨q, hq0, hqlast, hqadj, hqdist⟩ := exists_shortest_path_fun h v z
      have hqd : 3 ≤ G.dist v z := by omega
      let q2 := q ⟨2, by omega⟩
      let q3 := q ⟨3, by omega⟩
      have hq23 : G.Adj q2 q3 := by simpa [q2, q3] using hqadj 2 (by omega)
      have hdq2 : G.dist v q2 = 2 := by
        have := hqdist ⟨0, by omega⟩ ⟨2, by omega⟩
        rw [hq0] at this
        simpa [q2] using this
      have hdq3 : G.dist v q3 = 3 := by
        have := hqdist ⟨0, by omega⟩ ⟨3, by omega⟩
        rw [hq0] at this
        simpa [q3] using this
      have hq2W : q2 ∈ W := hmemW_of_dist_ge2 q2 (by omega)
      have hq3W : q3 ∈ W := hmemW_of_dist_ge2 q3 (by omega)
      rcases honly_edge q2 hq2W q3 hq3W hq23 with ⟨hq2w, hq3x⟩ | ⟨hq2x, hq3w⟩
      · -- `q3 = x`. If `G.dist v z ≥ 4`, `q3 - q4` is another edge in `W`!
        by_cases hgt3 : 4 ≤ G.dist v z
        · let q4 := q ⟨4, by omega⟩
          have hq34 : G.Adj q3 q4 := hqadj 3 (by omega)
          have hdq4 : G.dist v q4 = 4 := by
            have := hqdist ⟨0, by omega⟩ ⟨4, by omega⟩
            rw [hq0] at this
            simpa [q4] using this
          have hq4W : q4 ∈ W := hmemW_of_dist_ge2 q4 (by omega)
          rcases honly_edge q3 hq3W q4 hq4W hq34 with ⟨_, h4x⟩ | ⟨_, h4w⟩
          · rw [h4x] at hdq4; omega
          · rw [h4w] at hdq4; omega
        · have heq3 : G.dist v z = 3 := by omega
          have hzx_eq : q3 = z := by
            change q ⟨3, _⟩ = z
            convert hqlast using 2
            exact Fin.ext heq3.symm
          exact hzx (hq3x.symm.trans hzx_eq).symm
      · rw [hq2x] at hdq2; omega
    -- Hence `natEccent G v ≤ 3`, so `natRadius G = 3` and `v ∈ G.center`!
    have hecc_v_le3 : natEccent G v ≤ 3 := by
      unfold natEccent
      refine Finset.sup_le fun z _ => ?_
      by_cases hzx : z = x
      · subst hzx; omega
      · exact le_trans (hdist_v_le2 z hzx) (by omega)
    have hrad_eq3 : natRadius G = 3 := by
      have := natRadius_le_natEccent (G := G) v
      omega
    have hvC : v ∈ G.center := (mem_center_iff_natEccent h v).mpr (by omega)
    -- Also `natEccent G y ≤ 3`, so `y ∈ G.center`!
    have hecc_y_le3 : natEccent G y ≤ 3 := by
      unfold natEccent
      refine Finset.sup_le fun z _ => ?_
      by_cases hzx : z = x
      · subst hzx
        have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hyw
        have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr hwx
        have htri := dist_triangle_connected h y w x
        omega
      · have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvy.symm
        have h2 := hdist_v_le2 z hzx
        have htri := dist_triangle_connected h y v z
        omega
    have hyC : y ∈ G.center := (mem_center_iff_natEccent h y).mpr (by
      have := natRadius_le_natEccent (G := G) y; omega)
    -- Now EVERY vertex `z` has `distToSet G z G.center ≤ 2`, contradicting `ecc G G.center = 3`!
    obtain ⟨u, _, hu_ecc⟩ := exists_distToSet_eq_ecc (G := G) (S := G.center) (by omega)
    by_cases hux : u = x
    · subst hux
      have h1 := distToSet_le_dist_of_mem (G := G) hyC x
      have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr hyw
      have h3 := SimpleGraph.dist_eq_one_iff_adj.mpr hwx
      have htri := dist_triangle_connected h y w x
      rw [SimpleGraph.dist_comm] at h1
      omega
    · have h1 := distToSet_le_dist_of_mem (G := G) hvC u
      have h2 := hdist_v_le2 u hux
      rw [SimpleGraph.dist_comm] at h1
      omega

end WOWII434e
