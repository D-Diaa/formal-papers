/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Range
public import Mathlib.Order.CompleteLattice.Defs

import TauCeti.Order.CompleteLattice.Basic

/-!
# Suprema and infima decompositions in complete lattices

This module extends `TauCeti.Order.CompleteLattice.Basic` with dual infimum identities and
indexed-family splitting, interval-reversal, ray-truncation, and prefix-stabilization lemmas in
complete lattices. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- `Order.iInf_fin_succ`: splits an infimum over `Fin (n + 1)` into `f 0` and the infimum over
  `Fin.succ`.
- `Order.iSup_fin_castSucc`: splits a supremum over `Fin (n + 1)` into the supremum over
  `Fin.castSucc` and `f (Fin.last n)`.
- `Order.iInf_fin_castSucc`: splits an infimum over `Fin (n + 1)` into the infimum over
  `Fin.castSucc` and `f (Fin.last n)`.
- `Order.iInf_int_eq_sInf_pos_mul_inf_zero_inf_sInf_pos_mul_neg`: splits an integer-indexed
  infimum by the sign of `n * c` for `c ≠ 0`.
- `Order.biInf_Iic_ite_tsub_eq_biInf_Icc`: reverses indices `k ↦ m - k` to rewrite a bounded
  infimum over `Set.Iic (m - n)` as one over `Set.Icc n m`.
- `Order.biInf_Ici_eq_biInf_Icc`: truncates an infimum over `Set.Ici k` to `Set.Icc k m` when the
  family equals `⊤` strictly above `m`.
- `Order.biSup_Iic_eq_biSup_Icc`: truncates a supremum over `Set.Iic m` to `Set.Icc k m` when the
  family equals `⊥` strictly below `k`.
- `Order.biInf_Iic_eq_biInf_Icc`: truncates an infimum over `Set.Iic m` to `Set.Icc k m` when the
  family equals `⊤` strictly below `k`.
- `Order.iSup_mem_range_succ_eq_iSup`: reduces a `ℕ`-indexed supremum to `Finset.range (j₀ + 1)`
  when `S j ≤ S j₀` for all `j ≥ j₀`.

## References

- Garrett Birkhoff, *Lattice Theory*, American Mathematical Society Colloquium Publications,
  Vol. 25, 1940.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002. doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4, MR1902334.
- Gerhard Gierz, Karl Heinrich Hofmann, Klaus Keimel, Jimmie D. Lawson, Michael W. Mislove, and
  Dana S. Scott, *A Compendium of Continuous Lattices*, Springer-Verlag, 1980.
  doi:10.1007/978-3-642-67678-9, ISBN 3-540-10111-X, MR614752.
- George Grätzer, *Lattice Theory: Foundation*, Springer, 2011.
  doi:10.1007/978-3-0348-0018-1, ISBN 978-3-0348-0018-1, MR2768581.
-/

public section

namespace Order

section

variable {α : Type*} [CompleteLattice α]

/-- Splitting the infimum of a family indexed by `Fin (n + 1)` off its first member `f 0`. -/
theorem iInf_fin_succ {n : ℕ} (f : Fin (n + 1) → α) :
    (⨅ i, f i) = f 0 ⊓ ⨅ i : Fin n, f i.succ :=
  TauCeti.iSup_fin_succ (α := αᵒᵈ) f

/-- Splitting the supremum of a family indexed by `Fin (n + 1)` off its last member
`f (Fin.last n)`. -/
theorem iSup_fin_castSucc {n : ℕ} (f : Fin (n + 1) → α) :
    (⨆ i, f i) = (⨆ i : Fin n, f i.castSucc) ⊔ f (Fin.last n) :=
  le_antisymm
    (iSup_le <| Fin.lastCases le_sup_right fun i ↦
      le_sup_of_le_left (le_iSup (fun j : Fin n ↦ f j.castSucc) i))
    (sup_le (iSup_le fun i ↦ le_iSup f i.castSucc) (le_iSup f (Fin.last n)))

/-- Splitting the infimum of a family indexed by `Fin (n + 1)` off its last member
`f (Fin.last n)`. -/
theorem iInf_fin_castSucc {n : ℕ} (f : Fin (n + 1) → α) :
    (⨅ i, f i) = (⨅ i : Fin n, f i.castSucc) ⊓ f (Fin.last n) :=
  iSup_fin_castSucc (α := αᵒᵈ) f

/-- For `c ≠ 0`, the infimum of `f n` over all integers `n` equals the meet of the infima of the
images of `{n : ℤ | 0 < n * c}` and `{n : ℤ | 0 < n * -c}` under `f` with the middle term
`f 0`. -/
theorem iInf_int_eq_sInf_pos_mul_inf_zero_inf_sInf_pos_mul_neg (f : ℤ → α) {c : ℤ} (hc : c ≠ 0) :
    (⨅ n : ℤ, f n) =
      sInf (f '' {n : ℤ | 0 < n * c}) ⊓ f 0 ⊓ sInf (f '' {n : ℤ | 0 < n * -c}) := by
  rw [sInf_image, sInf_image]
  exact TauCeti.iSup_int_eq_sup_pos_mul_sup_zero_sup_pos_mul_neg (α := αᵒᵈ) f hc

/-- For `n ≤ m`, the infimum over `k ∈ Set.Iic (m - n)` of the index-reversed family
`k ↦ f (m - k)`, extended by `⊤` above `m`, equals the infimum of `f` over `Set.Icc n m`. -/
theorem biInf_Iic_ite_tsub_eq_biInf_Icc (f : ℕ → α) {n m : ℕ} (hnm : n ≤ m) :
    ⨅ (k ∈ Set.Iic (m - n)), (if k ≤ m then f (m - k) else ⊤) = ⨅ (i ∈ Set.Icc n m), f i :=
  TauCeti.biSup_Iic_ite_tsub_eq_biSup_Icc (α := αᵒᵈ) f hnm

/-- If `S j ≤ S j₀` for all `j ≥ j₀`, then the supremum of `S` over `Finset.range (j₀ + 1)`
equals the supremum of `S` over all `j : ℕ`. -/
theorem iSup_mem_range_succ_eq_iSup (S : ℕ → α) {j₀ : ℕ}
    (hS : ∀ j, j₀ ≤ j → S j ≤ S j₀) :
    ⨆ (j ∈ Finset.range (j₀ + 1)), S j = ⨆ j, S j :=
  TauCeti.iInf_mem_range_succ_eq_iInf (α := αᵒᵈ) S j₀ hS

end

section

variable {ι α : Type*} [LinearOrder ι] [CompleteLattice α]

/-- If a family indexed by a linear order equals `⊤` strictly above `m`, its infimum over
`Set.Ici k` equals its infimum over `Set.Icc k m`. -/
theorem biInf_Ici_eq_biInf_Icc (f : ι → α) {k m : ι} (hf : ∀ i, m < i → f i = ⊤) :
    ⨅ (i ∈ Set.Ici k), f i = ⨅ (i ∈ Set.Icc k m), f i :=
  TauCeti.biSup_Ici_eq_biSup_Icc (α := αᵒᵈ) f hf

/-- If a family indexed by a linear order equals `⊥` strictly below `k`, its supremum over
`Set.Iic m` equals its supremum over `Set.Icc k m`. -/
theorem biSup_Iic_eq_biSup_Icc (f : ι → α) {k m : ι} (hf : ∀ i, i < k → f i = ⊥) :
    ⨆ (i ∈ Set.Iic m), f i = ⨆ (i ∈ Set.Icc k m), f i := by
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (biSup_mono fun i hi ↦ hi.2)
  rcases le_or_gt k i with hki | hik
  · exact le_biSup f ⟨hki, hi⟩
  · rw [hf i hik]
    exact bot_le

/-- If a family indexed by a linear order equals `⊤` strictly below `k`, its infimum over
`Set.Iic m` equals its infimum over `Set.Icc k m`. -/
theorem biInf_Iic_eq_biInf_Icc (f : ι → α) {k m : ι} (hf : ∀ i, i < k → f i = ⊤) :
    ⨅ (i ∈ Set.Iic m), f i = ⨅ (i ∈ Set.Icc k m), f i :=
  biSup_Iic_eq_biSup_Icc (α := αᵒᵈ) f hf

end

end Order
