module

public import WOWII434e

@[expose] public section

/-!
# Proved Solution: Written on the Wall II, Conjecture 434e

This module connects `WOWII434e.conjecture434e` to its kernel-verified proof in `WOWII434e.Proof`.
-/

open SimpleGraph

theorem WOWII434e.conjecture434e {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    (WOWII434e.indepDominationNumber G : ℤ) ≤
      WOWII434e.szekeresWilfNumber Gᶜ - WOWII434e.ecc G G.center + 2 :=
  WOWII434e.conjecture434e_proof G h hn
