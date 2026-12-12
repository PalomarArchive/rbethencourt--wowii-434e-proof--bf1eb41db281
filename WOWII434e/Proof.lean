module

public import WOWII434e.Ecc2
public import WOWII434e.Ecc3
public import WOWII434e.EccGe4

/-!
# Full Proof of Written on the Wall II, Conjecture 434e

Combines the four cases of `e := ecc G G.center`:
- `e ≤ 1`: immediate from `i(G) ≤ SW(Gᶜ) + 1` (`Common.lean`).
- `e = 2`: proved via the complement-graph infinite descent theorem (`Ecc2.lean`).
- `e = 3`: proved via the unique-edge center-collapse argument (`Ecc3.lean`).
- `e ≥ 4`: proved via the 2-path mod-3 double-counting bound (`e ≥ 8`) and kernel-verified
  finite footprint certificate + 3rd-branch geodesic predecessor (`e ∈ {4, 5, 6, 7}`) (`EccGe4.lean`).
-/

@[expose] public section

namespace WOWII434e

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem conjecture434e_proof (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    (WOWII434e.indepDominationNumber G : ℤ) ≤
      WOWII434e.szekeresWilfNumber Gᶜ - WOWII434e.ecc G G.center + 2 := by
  have : Nonempty α := h.nonempty
  by_cases h1 : ecc G G.center ≤ 1
  · have hbase := indepDominationNumber_le_sw_add_one G
    omega
  · by_cases h2 : ecc G G.center = 2
    · have hle := indepDominationNumber_le_sw_of_ecc_ge_two G h hn (by omega)
      omega
    · by_cases h3 : ecc G G.center = 3
      · have hle := indepDominationNumber_le_sw_sub_one_of_ecc_eq_three G h h3
        omega
      · exact indepDominationNumber_le_sw_sub_ecc_add_two_of_ge_four G h (by omega)

end WOWII434e
