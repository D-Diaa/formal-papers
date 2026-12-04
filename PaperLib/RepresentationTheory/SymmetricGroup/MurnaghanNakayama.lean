/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import PaperLib.Combinatorics.Young.SkewRibbonTableau
public import PaperLib.RepresentationTheory.Symmetric.Branching
public import PaperLib.RepresentationTheory.Symmetric.SkewCharacter
public import PaperLib.RepresentationTheory.SymmetricGroup.Plethysm.RectangularKronecker
public import PaperLib.RepresentationTheory.WreathProduct.RibbonTableau
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Hook-Length Degree Formulas, Skew Murnaghan–Nakayama Rule, and Character-Ratio Expansion

This module develops Frame–Robinson–Thrall hook-length degree formulas for irreducible characters
of the symmetric group $\mathfrak{S}_n$, Specht character orthogonality, the partial-peeling and
skew Murnaghan–Nakayama evaluation rules via skew border-strip tableaux, skew-character conjugate
sign-twists, and the support-peeling normalized character-ratio expansion and triangle bounds.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.RepresentationTheory.SymmetricGroup.supportPartition`: the partition of
  `σ.support.card` formed by the nontrivial cycle lengths `σ.cycleType` of `σ : Equiv.Perm (Fin n)`.

## Main results

In `namespace PaperLib.RepresentationTheory.SymmetricGroup`:

* `spechtChar_one_eq_standardCount`, `spechtChar_one_mul_prod_hookLength`,
  `cast_spechtChar_one_eq_factorial_div_prod_hookLength`, `spechtChar_one_conjugate`,
  `finrank_spechtModule_conjugate`: Frame–Robinson–Thrall hook-length character-degree formulas
  and conjugation invariance.
* `cast_spechtChar_one_erase_div`, `spechtChar_one_eq_sum_skewStandardCount_mul`:
  corner-removal character-degree ratio and skew standard-tableau degree branching.
* `sum_spechtChar_mul_spechtChar`, `eq_of_sum_mul_spechtCharValue_eq`:
  row orthogonality and linear independence of Specht characters.
* `spechtCharValue_add_eq_sum_skewRibbonTableau`, `skewSpechtCharValue_eq_sum_skewRibbonTableau`,
  `skewSpechtCharValue_eq_sum_rimHook`, `skewSpechtCharValue_transpose`:
  partial-peeling and skew Murnaghan–Nakayama rules and skew conjugate sign-twist.
* `spechtChar_eq_sum_ribbonTableau`, `spechtChar_eq_sum_skewSpechtCharValue_mul_degree`,
  `spechtChar_eq_sum_skewRibbonTableau_mul_degree`, `spechtChar_div_one_eq_sum_skewRibbonTableau`,
  `abs_spechtChar_le_sum_card_skewRibbonTableau`,
  `abs_spechtChar_div_one_le_sum_card_skewRibbonTableau`:
  straight-shape, support-peeling, and normalized character-ratio Murnaghan–Nakayama formulas and
  triangle-inequality bounds.

## References

* J. S. Frame, G. de B. Robinson, and R. M. Thrall, *The Hook Graphs of the Symmetric Group*,
  Canad. J. Math. **6** (1954), 316–324. DOI: `10.4153/cjm-1954-030-1`.
* G. James and A. Kerber, *The Representation Theory of the Symmetric Group*, Encyclopedia of
  Mathematics and its Applications **16**, Cambridge University Press, 1984.
  DOI: `10.1017/cbo9781107340732`.
* Y. Roichman, *Upper bound on the characters of the symmetric groups*, Invent. Math. **125**
  (1996), 451–485. DOI: `10.1007/s002220050083`.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999.
  DOI: `10.1017/cbo9780511609589`.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Graduate Texts in Mathematics **203**, Springer, New York, 2001.
  DOI: `10.1007/978-1-4757-6804-6`.
-/

public section

open scoped BigOperators

namespace PaperLib.RepresentationTheory.SymmetricGroup

/-! ### Private partition and character-value utilities -/

private theorem parts_cast_partition {m n : ℕ} (h : m = n) (μ : m.Partition) :
    (Equiv.cast (congrArg Nat.Partition h) μ).parts = μ.parts := by
  subst h; rfl

private theorem ofPartition_cast_partition {m n : ℕ} (h : m = n) (μ : m.Partition) :
    YoungDiagram.ofPartition (Equiv.cast (congrArg Nat.Partition h) μ) =
      YoungDiagram.ofPartition μ := by
  subst h; rfl

private theorem spechtCharValue_cast_ones {m n : ℕ} (h : m = n) (μ : m.Partition) :
    TauCeti.spechtCharValue (Equiv.cast (congrArg Nat.Partition h) μ)
        (TauCeti.Nat.Partition.ones n) =
      TauCeti.spechtCharValue μ (TauCeti.Nat.Partition.ones m) := by
  subst h; rfl

private theorem partition_parts_eq_of_mk {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk σ)).parts = σ.partition.parts := by
  rw [TauCeti.partitionEquivConjClasses_symm_mk]
  change (Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n)) σ.partition).parts = _
  exact parts_cast_partition (Fintype.card_fin n) σ.partition

private theorem mk_eq_partitionEquivConjClasses_of_parts_eq {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {ρ : n.Partition} (hσ : σ.partition.parts = ρ.parts) :
    ConjClasses.mk σ = TauCeti.partitionEquivConjClasses n ρ := by
  apply (TauCeti.partitionEquivConjClasses n).symm.injective
  rw [Equiv.symm_apply_apply]
  exact Nat.Partition.ext ((partition_parts_eq_of_mk σ).trans hσ)

private theorem spechtChar_eq_spechtCharValue_of_parts {n : ℕ} (μ ρ : n.Partition)
    {σ : Equiv.Perm (Fin n)} (hσ : σ.partition.parts = ρ.parts) :
    TauCeti.spechtChar μ σ = TauCeti.spechtCharValue μ ρ :=
  (TauCeti.spechtCharValue_eq_spechtChar μ ρ
    (mk_eq_partitionEquivConjClasses_of_parts_eq hσ)).symm

private theorem spechtChar_eq_spechtCharValue_symm_mk {n : ℕ} (μ : n.Partition)
    (σ : Equiv.Perm (Fin n)) :
    TauCeti.spechtChar μ σ =
      TauCeti.spechtCharValue μ
        ((TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk σ)) :=
  spechtChar_eq_spechtCharValue_of_parts μ _ (partition_parts_eq_of_mk σ).symm

private theorem spechtCharValue_at_ones {n : ℕ} (μ : n.Partition) :
    TauCeti.spechtCharValue μ (TauCeti.Nat.Partition.ones n) = TauCeti.spechtChar μ 1 := by
  refine TauCeti.spechtCharValue_eq_spechtChar μ (TauCeti.Nat.Partition.ones n) ?_
  apply mk_eq_partitionEquivConjClasses_of_parts_eq
  rw [Equiv.Perm.parts_partition, TauCeti.Nat.Partition.ones_parts]
  simp

private theorem ones_add (p q : ℕ) :
    PaperLib.Nat.Partition.add (TauCeti.Nat.Partition.ones p) (TauCeti.Nat.Partition.ones q) =
      TauCeti.Nat.Partition.ones (p + q) := by
  apply Nat.Partition.ext
  rw [PaperLib.Nat.Partition.add_parts, TauCeti.Nat.Partition.ones_parts,
    TauCeti.Nat.Partition.ones_parts, TauCeti.Nat.Partition.ones_parts, Multiset.replicate_add]

private theorem multiset_ofList_ofFn_succ_last {t : ℕ} (α : Fin (t + 1) → ℕ) :
    Multiset.ofList (List.ofFn α) =
      α (Fin.last t) ::ₘ Multiset.ofList (List.ofFn fun j : Fin t ↦ α j.castSucc) := by
  rw [List.ofFn_succ_last]
  change (List.ofFn (fun j : Fin t ↦ α j.castSucc) ++ [α (Fin.last t)] : Multiset ℕ) = _
  rw [← Multiset.coe_add]
  simp [add_comm]

/-! ### Frame–Robinson–Thrall Hook-Length Formula and Character Degree API -/

/-- The degree `χ^λ(1)` of the irreducible Specht character equals the number `f^λ` of standard
Young tableaux of shape `λ`. -/
theorem spechtChar_one_eq_standardCount {n : ℕ} (lam : n.Partition) :
    TauCeti.spechtChar lam 1 = (TauCeti.standardCount (YoungDiagram.ofPartition lam) : ℤ) := by
  rw [TauCeti.spechtChar_one, TauCeti.finrank_spechtModule]

/-- **Frame–Robinson–Thrall hook-length formula** in `ℤ`:
`χ^λ(1) · ∏_{c ∈ λ} h_λ(c) = n!`. -/
theorem spechtChar_one_mul_prod_hookLength {n : ℕ} (lam : n.Partition) :
    TauCeti.spechtChar lam 1 *
        (∏ c ∈ (YoungDiagram.ofPartition lam).cells,
          (YoungDiagram.ofPartition lam).hookLength c : ℤ) =
      (n.factorial : ℤ) := by
  rw [spechtChar_one_eq_standardCount]
  have h := TauCeti.standardCount_mul_prod_hookLength (YoungDiagram.ofPartition lam)
  rw [YoungDiagram.card_ofPartition] at h
  exact_mod_cast h

/-- **Frame–Robinson–Thrall hook-length formula** over any field `K` of characteristic zero:
`χ^λ(1) = n! / ∏_{c ∈ λ} h_λ(c)`. -/
theorem cast_spechtChar_one_eq_factorial_div_prod_hookLength {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (lam : n.Partition) :
    (TauCeti.spechtChar lam 1 : K) =
      (n.factorial : K) /
        ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
          ((YoungDiagram.ofPartition lam).hookLength c : K) := by
  have hne :
      ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
          ((YoungDiagram.ofPartition lam).hookLength c : K) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c _ ↦
      Nat.cast_ne_zero.mpr (YoungDiagram.hookLength_pos (YoungDiagram.ofPartition lam) c).ne'
  rw [eq_div_iff hne]
  have h := congrArg (Int.cast (R := K)) (spechtChar_one_mul_prod_hookLength lam)
  simpa using h

/-- Conjugate partitions have equal irreducible character degrees: `χ^{λ'}(1) = χ^λ(1)`. -/
theorem spechtChar_one_conjugate {n : ℕ} (lam : n.Partition) :
    TauCeti.spechtChar lam.conjugate 1 = TauCeti.spechtChar lam 1 := by
  simp

/-- Conjugate partitions have equal rational Specht-module dimensions:
`dim_ℚ S^{λ'} = dim_ℚ S^λ`. -/
theorem finrank_spechtModule_conjugate {n : ℕ} (lam : n.Partition) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam.conjugate) =
      Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) := by
  have h := spechtChar_one_conjugate lam
  rw [TauCeti.spechtChar_one, TauCeti.spechtChar_one] at h
  exact Int.ofNat.inj h

/-- **Corner-removal character-degree ratio formula**: over any characteristic-zero field `K`,
removing a corner `c` from `λ ⊢ n + 1` rescales the character degree by
`(n + 1)⁻¹ · (∏_{j < c.2} h_λ(c.1, j) / (h_λ(c.1, j) - 1)) ·
(∏_{i < c.1} h_λ(i, c.2) / (h_λ(i, c.2) - 1))`. -/
theorem cast_spechtChar_one_erase_div {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {lam : (n + 1).Partition} {c : ℕ × ℕ} (hc : (YoungDiagram.ofPartition lam).IsCorner c) :
    (TauCeti.spechtChar hc.erasePartition 1 : K) / (TauCeti.spechtChar lam 1 : K) =
      ((n + 1 : ℕ) : K)⁻¹ *
        (∏ j ∈ Finset.range c.2,
          ((YoungDiagram.ofPartition lam).hookLength (c.1, j) : K) /
            (((YoungDiagram.ofPartition lam).hookLength (c.1, j) - 1 : ℕ) : K)) *
        (∏ i ∈ Finset.range c.1,
          ((YoungDiagram.ofPartition lam).hookLength (i, c.2) : K) /
            (((YoungDiagram.ofPartition lam).hookLength (i, c.2) - 1 : ℕ) : K)) := by
  rw [spechtChar_one_eq_standardCount, spechtChar_one_eq_standardCount,
    YoungDiagram.ofPartition_erasePartition]
  push_cast
  simpa [YoungDiagram.card_ofPartition] using
    PaperLib.YoungDiagram.cast_standardCount_erase_div (K := K) hc

/-- **Skew standard-tableau degree branching**: for every `λ ⊢ p + q`,
`χ^λ(1) = ∑_{μ ⊢ p} |SYT(λ / μ)| · χ^μ(1)`. -/
theorem spechtChar_one_eq_sum_skewStandardCount_mul {p q : ℕ} (lam : (p + q).Partition) :
    TauCeti.spechtChar lam 1 =
      ∑ mu : p.Partition,
        (Fintype.card (TauCeti.SkewStandardYoungTableau (YoungDiagram.ofPartition mu)
          (YoungDiagram.ofPartition lam)) : ℤ) * TauCeti.spechtChar mu 1 := by
  rw [← spechtCharValue_at_ones, ← ones_add p q, spechtCharValue_add]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [spechtCharValue_at_ones]
  have hcard : (YoungDiagram.ofPartition lam).card - (YoungDiagram.ofPartition mu).card = q := by
    simp [YoungDiagram.card_ofPartition]
  have hskew :
      (Fintype.card (TauCeti.SkewStandardYoungTableau (YoungDiagram.ofPartition mu)
          (YoungDiagram.ofPartition lam)) : ℤ) =
        ∑ nu : q.Partition,
          (Nat.card (TauCeti.LRTableau (YoungDiagram.ofPartition mu)
            (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition nu)) : ℤ) *
            TauCeti.spechtCharValue nu (TauCeti.Nat.Partition.ones q) := by
    rw [← YoungDiagram.skewSpechtChar_one, ← YoungDiagram.skewSpechtCharValue_ones,
      YoungDiagram.skewSpechtCharValue_eq_sum]
    let e : ((YoungDiagram.ofPartition lam).card - (YoungDiagram.ofPartition mu).card).Partition ≃
        q.Partition := Equiv.cast (congrArg Nat.Partition hcard)
    refine Fintype.sum_equiv e _ _ fun ν ↦ ?_
    rw [ofPartition_cast_partition hcard ν, spechtCharValue_cast_ones hcard ν]
  rw [hskew, Finset.sum_mul]
  refine Finset.sum_congr rfl fun nu _ ↦ by ring

/-! ### Specht Character Orthogonality and Linear Independence -/

/-- **Row orthogonality of Specht characters** over `ℤ`:
`∑_{σ ∈ S_n} χ^μ(σ) χ^ν(σ) = n!` if `μ = ν` and `0` otherwise. -/
theorem sum_spechtChar_mul_spechtChar {n : ℕ} (μ ν : n.Partition) :
    ∑ σ : Equiv.Perm (Fin n), TauCeti.spechtChar μ σ * TauCeti.spechtChar ν σ =
      if μ = ν then (n.factorial : ℤ) else 0 := by
  let f : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin n)) :=
    TauCeti.ClassFunction.ofCharacter (TauCeti.spechtModuleℂ μ).ρ
  let g : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin n)) :=
    TauCeti.ClassFunction.ofCharacter (TauCeti.spechtModuleℂ ν).ρ
  have hn : n ≤ Fintype.card (Fin n) := by simp
  have hfrob := TauCeti.hallInner_frobeniusCharacteristic hn f g
  have hlhs :
      TauCeti.hallInner (Fin n) ℂ n
          (TauCeti.frobeniusCharacteristic (Fin n) n hn f)
          (TauCeti.frobeniusCharacteristic (Fin n) n hn g) =
        if μ = ν then (1 : ℂ) else 0 := by
    have hf :
        TauCeti.frobeniusCharacteristic (Fin n) n hn f =
          ⟨TauCeti.schurPoly (Fin n) ℂ μ,
            TauCeti.schurPoly_mem_symmetricHomogeneousSubmodule μ⟩ :=
      Subtype.ext (TauCeti.frobeniusCharacteristic_spechtCharacter (Fin n) hn μ)
    have hg :
        TauCeti.frobeniusCharacteristic (Fin n) n hn g =
          ⟨TauCeti.schurPoly (Fin n) ℂ ν,
            TauCeti.schurPoly_mem_symmetricHomogeneousSubmodule ν⟩ :=
      Subtype.ext (TauCeti.frobeniusCharacteristic_spechtCharacter (Fin n) hn ν)
    rw [hf, hg]
    exact TauCeti.hallInner_schurPoly μ ν (by simpa using ν.card_parts_le)
  have hpair :
      TauCeti.ClassFunction.characterPairing f g =
        ((n.factorial : ℂ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin n),
            (TauCeti.spechtChar μ σ : ℂ) * (TauCeti.spechtChar ν σ : ℂ) := by
    rw [TauCeti.ClassFunction.characterPairing_apply]
    have hcard : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rw [hcard]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hval : ∀ (α : n.Partition) (τ : Equiv.Perm (Fin n)),
        (TauCeti.ClassFunction.ofCharacter (TauCeti.spechtModuleℂ α).ρ).1 τ =
          (TauCeti.spechtChar α τ : ℂ) := fun α τ ↦ by
      rw [TauCeti.ClassFunction.ofCharacter_apply]
      change (TauCeti.spechtModuleℂ α).character τ = _
      rw [TauCeti.character_spechtModuleℂ,
        ← FDRep.intCharacter_cast (TauCeti.spechtModule (R := ℚ) α) τ,
        ← TauCeti.spechtChar_def, eq_ratCast, Rat.cast_intCast]
    have hinv : TauCeti.spechtChar ν σ⁻¹ = TauCeti.spechtChar ν σ :=
      TauCeti.spechtChar_eq_of_isConj ν
        (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv σ))
    rw [hval μ σ, hval ν σ⁻¹, hinv]
  have hC :
      ((n.factorial : ℂ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin n),
            (TauCeti.spechtChar μ σ : ℂ) * (TauCeti.spechtChar ν σ : ℂ) =
        if μ = ν then (1 : ℂ) else 0 := by
    rw [← hpair, ← hfrob, hlhs]
  have hfact_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hC' :
      ∑ σ : Equiv.Perm (Fin n),
          (TauCeti.spechtChar μ σ : ℂ) * (TauCeti.spechtChar ν σ : ℂ) =
        if μ = ν then (n.factorial : ℂ) else 0 := by
    have hmul := congrArg (fun x : ℂ ↦ (n.factorial : ℂ) * x) hC
    rw [← mul_assoc, mul_inv_cancel₀ hfact_ne, one_mul] at hmul
    rw [hmul]
    split_ifs <;> simp
  exact Int.cast_injective (α := ℂ) (by push_cast; simpa [apply_ite] using hC')

/-- **Linear independence of Specht characters over `ℤ`**: if two integer linear combinations of
Specht characters agree on every conjugacy class `ρ ⊢ n`, then their coefficients coincide. -/
theorem eq_of_sum_mul_spechtCharValue_eq {n : ℕ} {a b : n.Partition → ℤ}
    (h : ∀ ρ : n.Partition,
      ∑ α : n.Partition, a α * TauCeti.spechtCharValue α ρ =
        ∑ α : n.Partition, b α * TauCeti.spechtCharValue α ρ) :
    a = b := by
  funext μ
  have hσ : ∀ σ : Equiv.Perm (Fin n),
      ∑ α : n.Partition, a α * TauCeti.spechtChar α σ =
        ∑ α : n.Partition, b α * TauCeti.spechtChar α σ := fun σ ↦ by
    simpa only [spechtChar_eq_spechtCharValue_symm_mk] using
      h ((TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk σ))
  have hsum :
      ∑ σ : Equiv.Perm (Fin n),
          (∑ α : n.Partition, a α * TauCeti.spechtChar α σ) * TauCeti.spechtChar μ σ =
        ∑ σ : Equiv.Perm (Fin n),
          (∑ α : n.Partition, b α * TauCeti.spechtChar α σ) * TauCeti.spechtChar μ σ :=
    Finset.sum_congr rfl fun σ _ ↦ congrArg (· * TauCeti.spechtChar μ σ) (hσ σ)
  have eval_side : ∀ c : n.Partition → ℤ,
      ∑ σ : Equiv.Perm (Fin n),
          (∑ α : n.Partition, c α * TauCeti.spechtChar α σ) * TauCeti.spechtChar μ σ =
        c μ * (n.factorial : ℤ) := fun c ↦ by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_spechtChar_mul_spechtChar]
    simp
  rw [eval_side a, eval_side b] at hsum
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hsum

/-! ### Step-Peeling Bijection for Step-Length-Filtered Skew Border-Strip Tableaux -/

private theorem sign_skewRibbonTableauSuccEquiv_symm (inner outer : YoungDiagram) (t : ℕ)
    (p : Σ ν : {ν : outer.rimHookSubdiagrams // inner ≤ ν.1},
      PaperLib.YoungDiagram.SkewRibbonTableau inner ν.1.1 t) :
    ((PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t).symm p).sign =
      (-1 : ℤ) ^ (outer.rimHookHeight p.1.1.1) * p.2.sign := by
  rw [PaperLib.YoungDiagram.SkewRibbonTableau.sign_def,
    PaperLib.YoungDiagram.SkewRibbonTableau.sign_def,
    PaperLib.YoungDiagram.SkewRibbonTableau.height_def,
    PaperLib.YoungDiagram.SkewRibbonTableau.height_def,
    Fin.sum_univ_castSucc]
  simp_rw [PaperLib.YoungDiagram.stepHeight_skewRibbonTableauSuccEquiv_symm_castSucc,
    PaperLib.YoungDiagram.stepHeight_skewRibbonTableauSuccEquiv_symm_last]
  rw [pow_add, mul_comm]

private def skewRibbonTableauStepLenSuccEquiv (inner outer : YoungDiagram) (t : ℕ)
    (α : Fin (t + 1) → ℕ) :
    {T : PaperLib.YoungDiagram.SkewRibbonTableau inner outer (t + 1) // T.stepLen = α} ≃
      Σ κ : {κ : outer.rimHookSubdiagrams //
          inner ≤ κ.1 ∧ κ.1.card + α (Fin.last t) = outer.card},
        {T' : PaperLib.YoungDiagram.SkewRibbonTableau inner κ.1.1 t //
          T'.stepLen = fun j ↦ α j.castSucc} where
  toFun T :=
    let e := PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t T.1
    have hcard : e.1.1.1.card + α (Fin.last t) = outer.card := by
      have hlast : T.1.stepLen (Fin.last t) = α (Fin.last t) := congrFun T.2 (Fin.last t)
      have hcc := T.1.card_chain_succ (Fin.last t)
      rw [Fin.succ_last, T.1.chain_last, hlast] at hcc
      rw [show (e.1.1 : YoungDiagram) = T.1.chain (Fin.last t).castSucc from
        PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv_fst_coe inner outer t T.1]
      exact hcc.symm
    ⟨⟨e.1.1, e.1.2, hcard⟩, ⟨e.2, funext fun j ↦ by
      rw [PaperLib.YoungDiagram.stepLen_skewRibbonTableauSuccEquiv_snd]
      exact congrFun T.2 j.castSucc⟩⟩
  invFun p :=
    let T := (PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t).symm
      ⟨⟨p.1.1, p.1.2.1⟩, p.2.1⟩
    ⟨T, funext fun i ↦ Fin.lastCases
      (by
        rw [PaperLib.YoungDiagram.stepLen_skewRibbonTableauSuccEquiv_symm_last]
        dsimp only
        have hcard := p.1.2.2
        omega)
      (fun j ↦ by
        rw [PaperLib.YoungDiagram.stepLen_skewRibbonTableauSuccEquiv_symm_castSucc]
        exact congrFun p.2.2 j)
      i⟩
  left_inv T := by
    apply Subtype.ext
    exact (PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t).symm_apply_apply T.1
  right_inv p := by
    rcases p with ⟨⟨κ, hle, hcard⟩, ⟨T', hlen'⟩⟩
    dsimp only
    have h := (PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t).apply_symm_apply
      ⟨⟨κ, hle⟩, T'⟩
    have h1 :
        ((PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t
          ((PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t).symm
            ⟨⟨κ, hle⟩, T'⟩)).1.1) = κ := by
      rw [h]
    have hsnd :
        HEq (PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t
          ((PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t).symm
            ⟨⟨κ, hle⟩, T'⟩)).2 T' := by
      rw [h]
    refine Sigma.ext (Subtype.ext h1) ?_
    have h2 : ∀ {κ' : outer.rimHookSubdiagrams} (hκ : κ' = κ)
        (S : PaperLib.YoungDiagram.SkewRibbonTableau inner κ'.1 t)
        (hS : S.stepLen = fun j ↦ α j.castSucc),
        HEq S T' →
          HEq (⟨S, hS⟩ : {S : PaperLib.YoungDiagram.SkewRibbonTableau inner κ'.1 t //
            S.stepLen = fun j ↦ α j.castSucc})
            (⟨T', hlen'⟩ : {T' : PaperLib.YoungDiagram.SkewRibbonTableau inner κ.1 t //
              T'.stepLen = fun j ↦ α j.castSucc}) := by
      intro κ' hκ S hS hST
      subst hκ
      cases eq_of_heq hST
      exact HEq.rfl
    exact h2 h1 _ _ hsnd

private theorem sign_skewRibbonTableauStepLenSuccEquiv (inner outer : YoungDiagram) (t : ℕ)
    (α : Fin (t + 1) → ℕ)
    (p : Σ κ : {κ : outer.rimHookSubdiagrams //
          inner ≤ κ.1 ∧ κ.1.card + α (Fin.last t) = outer.card},
      {T' : PaperLib.YoungDiagram.SkewRibbonTableau inner κ.1.1 t //
        T'.stepLen = fun j ↦ α j.castSucc}) :
    ((skewRibbonTableauStepLenSuccEquiv inner outer t α).symm p).1.sign =
      (-1 : ℤ) ^ (outer.rimHookHeight p.1.1.1) * p.2.1.sign :=
  sign_skewRibbonTableauSuccEquiv_symm inner outer t ⟨⟨p.1.1, p.1.2.1⟩, p.2.1⟩

/-! ### Partial-Peeling and Skew Murnaghan–Nakayama Rules -/

/-- **Partial-peeling Murnaghan–Nakayama rule**: peeling the parts of `τ ⊢ q` in any order
`α : Fin t → ℕ` expresses `χ^λ_{ρ ∪ τ}` as a sum over `μ ⊢ p` of signed skew border-strip tableau
counts of shape `λ / μ` and step lengths `α`, weighted by `χ^μ_ρ`. -/
theorem spechtCharValue_add_eq_sum_skewRibbonTableau {p q t : ℕ}
    (lam : (p + q).Partition) (ρ : p.Partition) (τ : q.Partition)
    (α : Fin t → ℕ) (hα : Multiset.ofList (List.ofFn α) = τ.parts) :
    TauCeti.spechtCharValue lam (PaperLib.Nat.Partition.add ρ τ) =
      ∑ mu : p.Partition,
        (∑ T : {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
            (YoungDiagram.ofPartition lam) t // T.stepLen = α}, T.1.sign) *
          TauCeti.spechtCharValue mu ρ := by
  induction t generalizing q lam τ with
  | zero =>
    have hτ0 : τ.parts = 0 := by rw [← hα]; rfl
    have hq0 : q = 0 := by rw [← τ.parts_sum, hτ0]; rfl
    subst hq0
    have hadd : PaperLib.Nat.Partition.add ρ τ = ρ := by
      apply Nat.Partition.ext
      rw [PaperLib.Nat.Partition.add_parts, hτ0, add_zero]
    rw [hadd]
    let lam' : p.Partition := lam
    change TauCeti.spechtCharValue lam' ρ =
      ∑ mu : p.Partition,
        (∑ T : {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
            (YoungDiagram.ofPartition lam') 0 // T.stepLen = α}, T.1.sign) *
          TauCeti.spechtCharValue mu ρ
    rw [Finset.sum_eq_single lam']
    · let T0 : {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition lam')
          (YoungDiagram.ofPartition lam') 0 // T.stepLen = α} :=
        ⟨(PaperLib.YoungDiagram.skewRibbonTableauZeroEquiv _ _).symm ⟨rfl⟩,
          funext fun i ↦ Fin.elim0 i⟩
      rw [Finset.sum_eq_single T0]
      · simp [T0, PaperLib.YoungDiagram.SkewRibbonTableau.sign_def,
          PaperLib.YoungDiagram.SkewRibbonTableau.height_def]
      · intro T _ hne
        exact absurd (Subtype.ext <|
          (PaperLib.YoungDiagram.skewRibbonTableauZeroEquiv _ _).injective
            (Subsingleton.elim _ _)) hne
      · intro hmem; exact absurd (Finset.mem_univ T0) hmem
    · intro mu _ hne
      have :
          IsEmpty {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
            (YoungDiagram.ofPartition lam') 0 // T.stepLen = α} :=
        ⟨fun T ↦ hne (YoungDiagram.ofPartition_injective
          (PaperLib.YoungDiagram.skewRibbonTableauZeroEquiv _ _ T.1).down)⟩
      simp
    · intro hmem; exact absurd (Finset.mem_univ lam') hmem
  | succ t ih =>
    classical
    let r : ℕ := α (Fin.last t)
    let α' : Fin t → ℕ := fun j ↦ α j.castSucc
    have hcons : τ.parts = r ::ₘ Multiset.ofList (List.ofFn α') := by
      rw [← hα, multiset_ofList_ofFn_succ_last]
    have hsum : r + (Multiset.ofList (List.ofFn α')).sum = q := by
      have hs := congrArg Multiset.sum hcons
      rw [τ.parts_sum, Multiset.sum_cons] at hs
      exact hs.symm
    let q' : ℕ := q - r
    have hq' : q' + r = q := by omega
    let τ' : q'.Partition :=
      { parts := Multiset.ofList (List.ofFn α')
        parts_pos := fun hx ↦ τ.parts_pos (by rw [hcons]; exact Multiset.mem_cons_of_mem hx)
        parts_sum := by omega }
    have hparts_add :
        (PaperLib.Nat.Partition.add ρ τ).parts =
          r ::ₘ (PaperLib.Nat.Partition.add ρ τ').parts := by
      rw [PaperLib.Nat.Partition.add_parts, PaperLib.Nat.Partition.add_parts, hcons]
      exact Multiset.add_cons _ _ _
    rw [TauCeti.spechtCharValue_eq_sum_rimHook lam (PaperLib.Nat.Partition.add ρ τ)
      (PaperLib.Nat.Partition.add ρ τ') hparts_add]
    have hstep_ih :
        ∀ ν : (p + q').Partition,
          TauCeti.spechtCharValue ν (PaperLib.Nat.Partition.add ρ τ') =
            ∑ mu : p.Partition,
              (∑ T' : {T' : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
                  (YoungDiagram.ofPartition ν) t // T'.stepLen = α'}, T'.1.sign) *
                TauCeti.spechtCharValue mu ρ :=
      fun ν ↦ ih ν τ' α' rfl
    simp_rw [hstep_ih, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [← Fintype.sum_equiv (skewRibbonTableauStepLenSuccEquiv (YoungDiagram.ofPartition mu)
      (YoungDiagram.ofPartition lam) t α).symm
      (fun p ↦ (-1 : ℤ) ^ ((YoungDiagram.ofPartition lam).rimHookHeight p.1.1.1) * p.2.1.sign)
      _
      (fun p ↦ (sign_skewRibbonTableauStepLenSuccEquiv _ _ t α p).symm)]
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    have hcard_lam : (YoungDiagram.ofPartition lam).card = p + q :=
      YoungDiagram.card_ofPartition lam
    rw [← Finset.sum_filter_add_sum_filter_not _
      (fun ν : {ν : (p + q').Partition //
        (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition ν)} ↦
          YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition ν.1)]
    have hzero :
        ∑ ν ∈ Finset.univ.filter (fun ν : {ν : (p + q').Partition //
            (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition ν)} ↦
            ¬ YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition ν.1),
          (-1 : ℤ) ^ ((YoungDiagram.ofPartition lam).rimHookHeight (YoungDiagram.ofPartition ν.1)) *
            ∑ T' : {T' : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
                (YoungDiagram.ofPartition ν.1) t // T'.stepLen = α'}, T'.1.sign = 0 := by
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      have hnot : ¬ YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition ν.1 :=
        (Finset.mem_filter.mp hν).2
      have : IsEmpty (PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
          (YoungDiagram.ofPartition ν.1) t) :=
        PaperLib.YoungDiagram.SkewRibbonTableau.isEmpty_of_not_le hnot
      have : IsEmpty {T' : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
          (YoungDiagram.ofPartition ν.1) t // T'.stepLen = α'} :=
        ⟨fun T' ↦ IsEmpty.false T'.1⟩
      simp
    rw [hzero, add_zero, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    let eIdx :
        {ν : {ν : (p + q').Partition //
            (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition ν)} //
          YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition ν.1} ≃
        {κ : (YoungDiagram.ofPartition lam).rimHookSubdiagrams //
          YoungDiagram.ofPartition mu ≤ κ.1 ∧ κ.1.card + r = (YoungDiagram.ofPartition lam).card} :=
      { toFun := fun ν ↦
          ⟨⟨YoungDiagram.ofPartition ν.1.1,
              YoungDiagram.mem_rimHookSubdiagrams.mpr ν.1.2⟩,
            ν.2, by rw [YoungDiagram.card_ofPartition, hcard_lam]; omega⟩
        invFun := fun κ ↦
          have hκcard : κ.1.1.card = p + q' := by have := κ.2.2; omega
          ⟨⟨κ.1.1.toPartition hκcard, by
              rw [YoungDiagram.ofPartition_toPartition]
              exact YoungDiagram.mem_rimHookSubdiagrams.mp κ.1.2⟩, by
            rw [YoungDiagram.ofPartition_toPartition]
            exact κ.2.1⟩
        left_inv := fun ν ↦ Subtype.ext <| Subtype.ext <| YoungDiagram.toPartition_ofPartition
        right_inv := fun κ ↦
          Subtype.ext <| Subtype.ext <|
            YoungDiagram.ofPartition_toPartition (by have := κ.2.2; omega) }
    exact Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl

/-- **Skew Murnaghan–Nakayama rule**: for all Young diagrams `inner` and `outer`, every partition
`τ ⊢ |outer| - |inner|`, and every ordering `α : Fin t → ℕ` of the parts of `τ`,
`χ^{outer / inner}_τ = ∑_{T ∈ BST(outer / inner, t), len(T) = α} sgn(T)`. -/
theorem skewSpechtCharValue_eq_sum_skewRibbonTableau {t : ℕ}
    (inner outer : YoungDiagram) (τ : (outer.card - inner.card).Partition)
    (α : Fin t → ℕ) (hα : Multiset.ofList (List.ofFn α) = τ.parts) :
    YoungDiagram.skewSpechtCharValue inner outer τ =
      ∑ T : {T : PaperLib.YoungDiagram.SkewRibbonTableau inner outer t // T.stepLen = α},
        T.1.sign := by
  by_cases hle : inner ≤ outer
  · let p : ℕ := inner.card
    let q : ℕ := outer.card - inner.card
    have hcard_le : inner.card ≤ outer.card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle)
    have hpq : outer.card = p + q := by omega
    let lam : (p + q).Partition := outer.toPartition hpq
    have hlam : YoungDiagram.ofPartition lam = outer := YoungDiagram.ofPartition_toPartition hpq
    let a : p.Partition → ℤ := fun γ ↦
      ∑ ν : q.Partition,
        (Nat.card (TauCeti.LRTableau (YoungDiagram.ofPartition γ)
          (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition ν)) : ℤ) *
          TauCeti.spechtCharValue ν τ
    let b : p.Partition → ℤ := fun γ ↦
      ∑ T : {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition γ)
          (YoungDiagram.ofPartition lam) t // T.stepLen = α}, T.1.sign
    have hab : a = b := eq_of_sum_mul_spechtCharValue_eq fun ρ ↦ by
      have ha :
          ∑ γ : p.Partition, a γ * TauCeti.spechtCharValue γ ρ =
            TauCeti.spechtCharValue lam (PaperLib.Nat.Partition.add ρ τ) := by
        rw [spechtCharValue_add lam ρ τ]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        dsimp only [a]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ν _ ↦ by ring
      rw [ha, spechtCharValue_add_eq_sum_skewRibbonTableau lam ρ τ α hα]
    have hinner : YoungDiagram.ofPartition (inner.toPartition (rfl : inner.card = p)) = inner :=
      YoungDiagram.ofPartition_toPartition rfl
    have hpt := congrFun hab (inner.toPartition rfl)
    dsimp only [a, b] at hpt
    rw [hinner, hlam] at hpt
    rw [YoungDiagram.skewSpechtCharValue_eq_sum]
    exact hpt
  · rw [YoungDiagram.skewSpechtCharValue_eq_zero_of_not_le hle]
    have : IsEmpty (PaperLib.YoungDiagram.SkewRibbonTableau inner outer t) :=
      PaperLib.YoungDiagram.SkewRibbonTableau.isEmpty_of_not_le hle
    have : IsEmpty {T : PaperLib.YoungDiagram.SkewRibbonTableau inner outer t // T.stepLen = α} :=
      ⟨fun T ↦ IsEmpty.false T.1⟩
    simp

/-- **Single-step skew Murnaghan–Nakayama recurrence**: if `τ.parts = r ::ₘ ν.parts`, then
`χ^{outer / inner}_τ = ∑_{κ} (-1)^{ht(outer / κ)} χ^{κ / inner}_ν` over rim-hook subdiagrams `κ`
of `outer` with `inner ≤ κ` and `|κ| + r = |outer|`. -/
theorem skewSpechtCharValue_eq_sum_rimHook {m r : ℕ} (inner outer : YoungDiagram)
    (τ : (outer.card - inner.card).Partition) (ν : m.Partition)
    (hτ : τ.parts = r ::ₘ ν.parts) :
    YoungDiagram.skewSpechtCharValue inner outer τ =
      ∑ κ : {κ : outer.rimHookSubdiagrams // inner ≤ κ.1 ∧ κ.1.card + r = outer.card},
        (-1 : ℤ) ^ (outer.rimHookHeight κ.1.1) *
          YoungDiagram.skewSpechtCharValue inner κ.1.1
            (Equiv.cast (congrArg Nat.Partition (by
              have : κ.1.1.card + r = outer.card := κ.2.2
              have : inner.card ≤ κ.1.1.card :=
                Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr κ.2.1)
              have h2 := congrArg Multiset.sum hτ
              simp only [Multiset.sum_cons, τ.parts_sum, ν.parts_sum] at h2
              omega)) ν) := by
  let l : List ℕ := ν.parts.toList
  let t : ℕ := l.length
  let β : Fin t → ℕ := l.get
  have hβ : Multiset.ofList (List.ofFn β) = ν.parts := by
    simp [β, l, List.ofFn_get]
  let α : Fin (t + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) β r
  have hα_last : α (Fin.last t) = r := Fin.snoc_last (α := fun _ ↦ ℕ) r β
  have hα_cast : (fun j : Fin t ↦ α j.castSucc) = β :=
    funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ ℕ) r β j
  have hα : Multiset.ofList (List.ofFn α) = τ.parts := by
    rw [multiset_ofList_ofFn_succ_last, hα_last, hα_cast, hβ, hτ]
  rw [skewSpechtCharValue_eq_sum_skewRibbonTableau inner outer τ α hα]
  rw [← Fintype.sum_equiv (skewRibbonTableauStepLenSuccEquiv inner outer t α).symm
    (fun p ↦ (-1 : ℤ) ^ (outer.rimHookHeight p.1.1.1) * p.2.1.sign)
    _
    (fun p ↦ (sign_skewRibbonTableauStepLenSuccEquiv inner outer t α p).symm)]
  rw [Fintype.sum_sigma]
  simp_rw [← Finset.mul_sum]
  let eκ :
      {κ : outer.rimHookSubdiagrams // inner ≤ κ.1 ∧ κ.1.card + α (Fin.last t) = outer.card} ≃
      {κ : outer.rimHookSubdiagrams // inner ≤ κ.1 ∧ κ.1.card + r = outer.card} :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [hα_last]
  refine Fintype.sum_equiv eκ _ _ fun κ ↦ ?_
  congr 1
  have hm : m = κ.1.1.card - inner.card := by
    have : κ.1.1.card + r = outer.card := by simpa [hα_last] using κ.2.2
    have : inner.card ≤ κ.1.1.card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr κ.2.1)
    have h2 := congrArg Multiset.sum hτ
    simp only [Multiset.sum_cons, τ.parts_sum, ν.parts_sum] at h2
    omega
  change _ = YoungDiagram.skewSpechtCharValue inner κ.1.1
    (Equiv.cast (congrArg Nat.Partition hm) ν)
  rw [skewSpechtCharValue_eq_sum_skewRibbonTableau inner κ.1.1
    (Equiv.cast (congrArg Nat.Partition hm) ν) (fun j ↦ α j.castSucc)
    (by rw [hα_cast, hβ, parts_cast_partition hm])]

/-- **Skew conjugate sign-twist**: transposing both inner and outer shapes multiplies the skew
character value at `τ` by `(-1) ^ (|outer| - |inner| - |τ|)`. -/
theorem skewSpechtCharValue_transpose (inner outer : YoungDiagram)
    (τ : (outer.card - inner.card).Partition) :
    YoungDiagram.skewSpechtCharValue inner.transpose outer.transpose
        (Equiv.cast (congrArg Nat.Partition (by simp [YoungDiagram.card_transpose])) τ) =
      (-1 : ℤ) ^ (outer.card - inner.card - τ.parts.card) *
        YoungDiagram.skewSpechtCharValue inner outer τ := by
  let l : List ℕ := τ.parts.toList
  let t : ℕ := l.length
  have ht : t = τ.parts.card := Multiset.length_toList τ.parts
  let α : Fin t → ℕ := l.get
  have hα : Multiset.ofList (List.ofFn α) = τ.parts := by
    simp [α, l, List.ofFn_get]
  have hcard_tr : outer.card - inner.card = outer.transpose.card - inner.transpose.card := by
    simp [YoungDiagram.card_transpose]
  have hα' :
      Multiset.ofList (List.ofFn α) =
        (Equiv.cast (congrArg Nat.Partition hcard_tr) τ).parts := by
    rw [parts_cast_partition hcard_tr]; exact hα
  rw [skewSpechtCharValue_eq_sum_skewRibbonTableau inner.transpose outer.transpose _ α hα',
    skewSpechtCharValue_eq_sum_skewRibbonTableau inner outer τ α hα, Finset.mul_sum]
  let e :
      {T : PaperLib.YoungDiagram.SkewRibbonTableau inner outer t // T.stepLen = α} ≃
      {S : PaperLib.YoungDiagram.SkewRibbonTableau inner.transpose outer.transpose t //
        S.stepLen = α} :=
    Equiv.subtypeEquiv (PaperLib.YoungDiagram.skewRibbonTableauTransposeEquiv inner outer t)
      fun T ↦
        ⟨fun h ↦ funext fun i ↦
          (PaperLib.YoungDiagram.stepLen_skewRibbonTableauTransposeEquiv _ _ _ T i).trans
            (congrFun h i),
        fun h ↦ funext fun i ↦
          (PaperLib.YoungDiagram.stepLen_skewRibbonTableauTransposeEquiv _ _ _ T i).symm.trans
            (congrFun h i)⟩
  refine (Fintype.sum_equiv e _ _ fun T ↦ ?_).symm
  change (-1 : ℤ) ^ (outer.card - inner.card - τ.parts.card) * T.1.sign =
    (PaperLib.YoungDiagram.skewRibbonTableauTransposeEquiv inner outer t T.1).sign
  rw [PaperLib.YoungDiagram.sign_skewRibbonTableauTransposeEquiv]
  congr 3
  exact ht.symm

/-! ### Support-Peeling Character Ratio Formula and Bounds -/

/-- The partition of `σ.support.card` formed by the nontrivial cycle lengths `σ.cycleType` of a
permutation `σ : Equiv.Perm (Fin n)`. -/
def supportPartition {n : ℕ} (σ : Equiv.Perm (Fin n)) : σ.support.card.Partition where
  parts := σ.cycleType
  parts_pos hi := lt_of_lt_of_le (by omega) (Equiv.Perm.two_le_of_mem_cycleType hi)
  parts_sum := Equiv.Perm.sum_cycleType σ

/-- The parts multiset of `supportPartition σ` is `σ.cycleType`. -/
@[simp, grind =]
theorem supportPartition_parts {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (supportPartition σ).parts = σ.cycleType := (rfl)

/-- **Straight-shape Murnaghan–Nakayama rule** at a permutation `σ : Equiv.Perm (Fin n)`: for any
ordering `β : Fin t → ℕ` of the full cycle partition of `σ`, `χ^λ(σ)` equals the signed sum over
straight-shape ribbon tableaux of shape `λ` and step lengths `β`. -/
theorem spechtChar_eq_sum_ribbonTableau {n t : ℕ} (lam : n.Partition) (σ : Equiv.Perm (Fin n))
    (β : Fin t → ℕ) (hβ : Multiset.ofList (List.ofFn β) = σ.partition.parts) :
    TauCeti.spechtChar lam σ =
      ∑ T : {T : (YoungDiagram.ofPartition lam).RibbonTableau t // T.stepLen = β},
        ∏ i : Fin t, (-1 : ℤ) ^ T.1.stepHeight i := by
  rw [spechtChar_eq_spechtCharValue_symm_mk]
  exact YoungDiagram.spechtCharValue_eq_sum_ribbonTableau lam _ β
    (hβ.trans (partition_parts_eq_of_mk σ).symm)

private theorem spechtChar_eq_sum_skewRibbonTableau_mul_degree_aux {k s n t : ℕ}
    (hn : k + s = n) (lam : n.Partition) (σ : Equiv.Perm (Fin n))
    (hs : σ.support.card = s) (α : Fin t → ℕ)
    (hα : Multiset.ofList (List.ofFn α) = σ.cycleType) :
    TauCeti.spechtChar lam σ =
      ∑ mu : k.Partition,
        (∑ T : {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
            (YoungDiagram.ofPartition lam) t // T.stepLen = α}, T.1.sign) *
          TauCeti.spechtChar mu 1 := by
  subst hn
  let τ : s.Partition := Equiv.cast (congrArg Nat.Partition hs) (supportPartition σ)
  have hτ_parts : τ.parts = σ.cycleType := parts_cast_partition hs (supportPartition σ)
  have hpart :
      σ.partition.parts = (PaperLib.Nat.Partition.add (TauCeti.Nat.Partition.ones k) τ).parts := by
    rw [Equiv.Perm.parts_partition, PaperLib.Nat.Partition.add_parts,
      TauCeti.Nat.Partition.ones_parts, hτ_parts, Fintype.card_fin, hs]
    have hsub : k + s - s = k := Nat.add_sub_cancel k s
    rw [hsub, add_comm]
  rw [spechtChar_eq_spechtCharValue_of_parts lam _ hpart,
    spechtCharValue_add_eq_sum_skewRibbonTableau lam (TauCeti.Nat.Partition.ones k) τ α
      (hα.trans hτ_parts.symm)]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [spechtCharValue_at_ones]

/-- **Support-peeling border-strip tableau expansion**: peeling only the nontrivial cycles of `σ`
in any order `α : Fin t → ℕ` expresses `χ^λ(σ)` as a sum over `μ ⊢ n - |supp(σ)|` of signed skew
border-strip tableau sums weighted by `χ^μ(1)`. -/
theorem spechtChar_eq_sum_skewRibbonTableau_mul_degree {n t : ℕ} (lam : n.Partition)
    (σ : Equiv.Perm (Fin n)) (α : Fin t → ℕ)
    (hα : Multiset.ofList (List.ofFn α) = σ.cycleType) :
    TauCeti.spechtChar lam σ =
      ∑ mu : (n - σ.support.card).Partition,
        (∑ T : {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
            (YoungDiagram.ofPartition lam) t // T.stepLen = α}, T.1.sign) *
          TauCeti.spechtChar mu 1 := by
  have hle : σ.support.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ σ.support
  exact spechtChar_eq_sum_skewRibbonTableau_mul_degree_aux (Nat.sub_add_cancel hle) lam σ rfl α hα

/-- **Support-peeling skew-character expansion**: separating the `n - |supp(σ)|` fixed points of
`σ` from its nontrivial cycles gives
`χ^λ(σ) = ∑_{μ ⊢ n - |supp(σ)|} χ^{λ / μ}_{suppPart(σ)} · χ^μ(1)`. -/
theorem spechtChar_eq_sum_skewSpechtCharValue_mul_degree {n : ℕ} (lam : n.Partition)
    (σ : Equiv.Perm (Fin n)) :
    TauCeti.spechtChar lam σ =
      ∑ mu : (n - σ.support.card).Partition,
        YoungDiagram.skewSpechtCharValue (YoungDiagram.ofPartition mu)
          (YoungDiagram.ofPartition lam)
          (Equiv.cast (congrArg Nat.Partition (by
            have hle : σ.support.card ≤ n := by
              simpa [Fintype.card_fin] using Finset.card_le_univ σ.support
            simp only [YoungDiagram.card_ofPartition]
            omega)) (supportPartition σ)) *
          TauCeti.spechtChar mu 1 := by
  let l : List ℕ := σ.cycleType.toList
  let t : ℕ := l.length
  let α : Fin t → ℕ := l.get
  have hα : Multiset.ofList (List.ofFn α) = σ.cycleType := by
    simp [α, l, List.ofFn_get]
  rw [spechtChar_eq_sum_skewRibbonTableau_mul_degree lam σ α hα]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  congr 1
  have hcast :
      σ.support.card =
        (YoungDiagram.ofPartition lam).card - (YoungDiagram.ofPartition mu).card := by
    have hle : σ.support.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ σ.support
    simp only [YoungDiagram.card_ofPartition]
    omega
  exact (skewSpechtCharValue_eq_sum_skewRibbonTableau (YoungDiagram.ofPartition mu)
    (YoungDiagram.ofPartition lam)
    (Equiv.cast (congrArg Nat.Partition hcast) (supportPartition σ)) α
    (by rw [parts_cast_partition hcast, supportPartition_parts]; exact hα)).symm

/-- **Normalized character-ratio expansion** over `ℝ`:
`χ^λ(σ) / χ^λ(1) = ∑_{μ ⊢ n - |supp(σ)|} (∑_{T} sgn(T)) · (χ^μ(1) / χ^λ(1))`. -/
theorem spechtChar_div_one_eq_sum_skewRibbonTableau {n t : ℕ} (lam : n.Partition)
    (σ : Equiv.Perm (Fin n)) (α : Fin t → ℕ)
    (hα : Multiset.ofList (List.ofFn α) = σ.cycleType) :
    (TauCeti.spechtChar lam σ : ℝ) / (TauCeti.spechtChar lam 1 : ℝ) =
      ∑ mu : (n - σ.support.card).Partition,
        (∑ T : {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
            (YoungDiagram.ofPartition lam) t // T.stepLen = α}, (T.1.sign : ℝ)) *
          ((TauCeti.spechtChar mu 1 : ℝ) / (TauCeti.spechtChar lam 1 : ℝ)) := by
  rw [spechtChar_eq_sum_skewRibbonTableau_mul_degree lam σ α hα]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [mul_div_assoc]

/-- **Integer triangle-inequality character bound**:
`|χ^λ(σ)| ≤ ∑_{μ ⊢ n - |supp(σ)|} |{T ∈ BST(λ / μ, t) | len(T) = α}| · χ^μ(1)`. -/
theorem abs_spechtChar_le_sum_card_skewRibbonTableau {n t : ℕ} (lam : n.Partition)
    (σ : Equiv.Perm (Fin n)) (α : Fin t → ℕ)
    (hα : Multiset.ofList (List.ofFn α) = σ.cycleType) :
    |TauCeti.spechtChar lam σ| ≤
      ∑ mu : (n - σ.support.card).Partition,
        (Fintype.card {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
          (YoungDiagram.ofPartition lam) t // T.stepLen = α} : ℤ) *
          TauCeti.spechtChar mu 1 := by
  rw [spechtChar_eq_sum_skewRibbonTableau_mul_degree lam σ α hα]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun mu _ ↦ ?_)
  have hpos : 0 ≤ TauCeti.spechtChar mu 1 := (TauCeti.spechtChar_one_pos mu).le
  rw [abs_mul, abs_of_nonneg hpos]
  refine mul_le_mul_of_nonneg_right ?_ hpos
  calc
    |∑ T : {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
        (YoungDiagram.ofPartition lam) t // T.stepLen = α}, T.1.sign|
      ≤ ∑ T : {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
          (YoungDiagram.ofPartition lam) t // T.stepLen = α}, |T.1.sign| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _T : {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
          (YoungDiagram.ofPartition lam) t // T.stepLen = α}, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [PaperLib.YoungDiagram.SkewRibbonTableau.sign_def, abs_pow, abs_neg, abs_one, one_pow]
    _ = (Fintype.card {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
          (YoungDiagram.ofPartition lam) t // T.stepLen = α} : ℤ) := by
        simp

/-- **Normalized character-ratio triangle bound** over `ℝ`:
`|χ^λ(σ) / χ^λ(1)| ≤ ∑_{μ ⊢ n - |supp(σ)|} |{T ∈ BST(λ / μ, t) | len(T) = α}| ·
(χ^μ(1) / χ^λ(1))`. -/
theorem abs_spechtChar_div_one_le_sum_card_skewRibbonTableau {n t : ℕ} (lam : n.Partition)
    (σ : Equiv.Perm (Fin n)) (α : Fin t → ℕ)
    (hα : Multiset.ofList (List.ofFn α) = σ.cycleType) :
    |(TauCeti.spechtChar lam σ : ℝ) / (TauCeti.spechtChar lam 1 : ℝ)| ≤
      ∑ mu : (n - σ.support.card).Partition,
        (Fintype.card {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
          (YoungDiagram.ofPartition lam) t // T.stepLen = α} : ℝ) *
          ((TauCeti.spechtChar mu 1 : ℝ) / (TauCeti.spechtChar lam 1 : ℝ)) := by
  have hpos : (0 : ℝ) < (TauCeti.spechtChar lam 1 : ℝ) :=
    Int.cast_pos.mpr (TauCeti.spechtChar_one_pos lam)
  rw [abs_div, abs_of_pos hpos]
  have hle :
      |(TauCeti.spechtChar lam σ : ℝ)| ≤
        ∑ mu : (n - σ.support.card).Partition,
          (Fintype.card {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
            (YoungDiagram.ofPartition lam) t // T.stepLen = α} : ℝ) *
            (TauCeti.spechtChar mu 1 : ℝ) := by
    exact_mod_cast abs_spechtChar_le_sum_card_skewRibbonTableau lam σ α hα
  calc
    |(TauCeti.spechtChar lam σ : ℝ)| / (TauCeti.spechtChar lam 1 : ℝ)
      ≤ (∑ mu : (n - σ.support.card).Partition,
          (Fintype.card {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
            (YoungDiagram.ofPartition lam) t // T.stepLen = α} : ℝ) *
            (TauCeti.spechtChar mu 1 : ℝ)) / (TauCeti.spechtChar lam 1 : ℝ) :=
        div_le_div_of_nonneg_right hle hpos.le
    _ = ∑ mu : (n - σ.support.card).Partition,
          (Fintype.card {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
            (YoungDiagram.ofPartition lam) t // T.stepLen = α} : ℝ) *
            ((TauCeti.spechtChar mu 1 : ℝ) / (TauCeti.spechtChar lam 1 : ℝ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun mu _ ↦ mul_div_assoc _ _ _

/-! ### Non-degenerate concrete witnesses on `S_5` and `(2, 1) / (1)` -/

private def diagram32 : YoungDiagram := YoungDiagram.ofRowLens [3, 2] (by decide)

private theorem cells_diagram32 :
    diagram32.cells = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, diagram32, YoungDiagram.mem_ofRowLens,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hi, hj⟩
    rcases i with _ | _ | i
    · simp only [List.getElem_cons_zero] at hj; omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hj; omega
    · simp only [List.length_cons, List.length_nil] at hi; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

private theorem card_diagram32 : diagram32.card = 5 := by
  change diagram32.cells.card = 5
  rw [cells_diagram32]
  decide

private def part32 : Nat.Partition 5 := diagram32.toPartition card_diagram32

private theorem ofPartition_part32 : YoungDiagram.ofPartition part32 = diagram32 :=
  YoungDiagram.ofPartition_toPartition card_diagram32

private theorem colLen_diagram32_eq {j k : ℕ}
    (h1 : ∀ i < k, (i, j) ∈ diagram32) (h2 : (k, j) ∉ diagram32) :
    diagram32.colLen j = k := by
  apply le_antisymm
  · by_contra hlt
    exact h2 (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  · by_contra hlt
    exact (YoungDiagram.mem_iff_lt_colLen.mp (h1 (diagram32.colLen j) (by omega))).false

private theorem prod_hookLength_part32 :
    ∏ c ∈ (YoungDiagram.ofPartition part32).cells,
      (YoungDiagram.ofPartition part32).hookLength c = 24 := by
  rw [ofPartition_part32, cells_diagram32]
  have hr0 : diagram32.rowLen 0 = 3 :=
    YoungDiagram.rowLen_ofRowLens (hw := by decide) (⟨0, by decide⟩ : Fin ([3, 2] : List ℕ).length)
  have hr1 : diagram32.rowLen 1 = 2 :=
    YoungDiagram.rowLen_ofRowLens (hw := by decide) (⟨1, by decide⟩ : Fin ([3, 2] : List ℕ).length)
  have hc0 : diagram32.colLen 0 = 2 :=
    colLen_diagram32_eq
      (fun i hi ↦ by interval_cases i <;> simp [diagram32, YoungDiagram.mem_ofRowLens])
      (by simp [diagram32, YoungDiagram.mem_ofRowLens])
  have hc1 : diagram32.colLen 1 = 2 :=
    colLen_diagram32_eq
      (fun i hi ↦ by interval_cases i <;> simp [diagram32, YoungDiagram.mem_ofRowLens])
      (by simp [diagram32, YoungDiagram.mem_ofRowLens])
  have hc2 : diagram32.colLen 2 = 1 :=
    colLen_diagram32_eq
      (fun i hi ↦ by interval_cases i; simp [diagram32, YoungDiagram.mem_ofRowLens])
      (by simp [diagram32, YoungDiagram.mem_ofRowLens])
  simp [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    hr0, hr1, hc0, hc1, hc2]

private theorem spechtChar_part32_one : TauCeti.spechtChar part32 1 = 5 := by
  have h := spechtChar_one_mul_prod_hookLength part32
  have hp :
      (∏ c ∈ (YoungDiagram.ofPartition part32).cells,
        (YoungDiagram.ofPartition part32).hookLength c : ℤ) = 24 := by
    exact_mod_cast prod_hookLength_part32
  rw [hp] at h
  have h5 : (5 : ℕ).factorial = 120 := by decide
  rw [h5] at h
  omega

example : TauCeti.spechtChar part32 1 = 5 := spechtChar_part32_one

example : TauCeti.spechtChar part32.conjugate 1 = 5 := by
  rw [spechtChar_one_conjugate, spechtChar_part32_one]

example :
    ∑ T : {T : PaperLib.YoungDiagram.SkewRibbonTableau
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1))
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) 1 //
        T.stepLen = fun _ ↦ 2}, T.1.sign = 0 := by
  have hcard :
      2 = (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).card -
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)).card := by
    simp [YoungDiagram.card_ofPartition]
  have h := skewSpechtCharValue_eq_sum_skewRibbonTableau
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1))
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1))
    (Equiv.cast (congrArg Nat.Partition hcard) (_root_.Nat.Partition.indiscrete 2))
    (fun _ : Fin 1 ↦ 2)
    (by
      rw [parts_cast_partition hcard]
      change ({2} : Multiset ℕ) = (_root_.Nat.Partition.indiscrete 2).parts
      rfl)
  rw [← h]
  exact YoungDiagram.skewSpechtCharValue_ones_one_singletonSecondRow_one_indiscrete_two

example :
    let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 1
    (TauCeti.spechtChar part32 σ : ℝ) / (TauCeti.spechtChar part32 1 : ℝ) =
      ∑ mu : (5 - σ.support.card).Partition,
        (∑ T : {T : PaperLib.YoungDiagram.SkewRibbonTableau (YoungDiagram.ofPartition mu)
            (YoungDiagram.ofPartition part32) 1 // T.stepLen = fun _ ↦ 2}, (T.1.sign : ℝ)) *
          ((TauCeti.spechtChar mu 1 : ℝ) / (TauCeti.spechtChar part32 1 : ℝ)) := by
  intro σ
  refine spechtChar_div_one_eq_sum_skewRibbonTableau part32 σ (fun _ ↦ 2) ?_
  have hne : (0 : Fin 5) ≠ 1 := by decide
  have hcyc : σ.cycleType = {2} := by
    rw [(Equiv.Perm.isCycle_swap hne).cycleType, Equiv.Perm.support_swap hne]
    simp [hne]
  rw [hcyc]
  simp

end PaperLib.RepresentationTheory.SymmetricGroup
