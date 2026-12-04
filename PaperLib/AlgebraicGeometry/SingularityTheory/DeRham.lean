/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.CohenMacaulay.Basic
public import TauCeti.RingTheory.KoszulComplex.Basic

import PaperLib.RingTheory.KrullDimension.PowerSeries
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.KoszulComplex.Regular
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Algebraic de Rham Complex and Koszul Division

For a commutative `k`-algebra `O` equipped with a tuple `δ = (δ₀, …, δ_{m - 1})` of `k`-derivations
(not assumed pairwise commuting), we construct the algebraic exterior differential `deRhamDiff δ` on
`ExteriorAlgebra O (Fin m → O)` and prove its graded Leibniz rule and polynomial/power-series chain
rules; when the derivations `δ_i` pairwise commute, we establish the square-zero identity
`d ∘ d = 0`. In `m = n + 1` variables, we establish the Cohen–Macaulay regular-sequence bridge for
isolated formal power-series singularities and prove de Rham's Koszul division lemma via the
`O`-linear Hodge star equivalence.

## Main declarations

- `Brieskorn.dz`, `Brieskorn.extBasis`, `Brieskorn.deRhamDiff`, `Brieskorn.df`
- `RingTheory.Sequence.isRegular_ofFn_of_maximalIdeal_pow_le`,
  `IsLocalRing.exists_maximalIdeal_pow_le_of_length_lt_top`,
  `MvPowerSeries.isRegular_pderiv_of_length_lt_top`
- `Brieskorn.hodgeStar`, `Brieskorn.eq_zero_of_df_mul_eq_zero`,
  `Brieskorn.exists_df_mul_eq_of_df_mul_eq_zero`, `Brieskorn.cubicWitness`
-/

@[expose] public section

open scoped BigOperators Polynomial
open CliffordAlgebra

/-! ### 1. Algebraic de Rham Complex -/

namespace Brieskorn

section DeRham

variable {k O : Type*} [CommRing k] [CommRing O] [Algebra k O] {m : ℕ}

/-- The `i`-th standard coordinate `1`-form `dz_i` in `ExteriorAlgebra O (Fin m → O)`. -/
noncomputable def dz (i : Fin m) : ExteriorAlgebra O (Fin m → O) :=
  ExteriorAlgebra.ι O (Pi.single i 1)

/-- Definitional formula for `dz i`. -/
theorem dz_def (i : Fin m) : (dz i : ExteriorAlgebra O _) = ExteriorAlgebra.ι O (Pi.single i 1) :=
  rfl

/-- Every coordinate `1`-form `dz i` squares to zero in the exterior algebra. -/
@[simp, grind =]
theorem dz_mul_self (i : Fin m) : (dz i : ExteriorAlgebra O (Fin m → O)) * dz i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

/-- Coordinate `1`-forms anticommute: `dz i * dz j + dz j * dz i = 0`. -/
theorem dz_add_mul_swap (i j : Fin m) :
    (dz i : ExteriorAlgebra O (Fin m → O)) * dz j + dz j * dz i = 0 :=
  ExteriorAlgebra.ι_add_mul_swap _ _

/-- Each coordinate `1`-form `dz i` lies in the first exterior power `⋀[O]^1 (Fin m → O)`. -/
theorem dz_mem_exteriorPower_one (i : Fin m) : (dz i : ExteriorAlgebra O _) ∈ ⋀[O]^1 (Fin m → O) :=
  TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _

/-- The ordered standard exterior basis `dz_S` of `ExteriorAlgebra O (Fin m → O)`. -/
noncomputable def extBasis : Module.Basis (Finset (Fin m)) O (ExteriorAlgebra O (Fin m → O)) :=
  (Pi.basisFun O (Fin m)).ExteriorAlgebra

/-- Definitional formula for `extBasis`. -/
theorem extBasis_def : (extBasis (O := O) (m := m)) = (Pi.basisFun O (Fin m)).ExteriorAlgebra := rfl

/-- The empty-set basis element `extBasis ∅` equals `1`. -/
@[simp, grind =]
theorem extBasis_empty : (extBasis (∅ : Finset (Fin m)) : ExteriorAlgebra O (Fin m → O)) = 1 := by
  rw [extBasis_def, Module.Basis.exteriorAlgebra_eq_prod_map_sort]; simp

/-- The singleton basis element `extBasis {i}` equals `dz i`. -/
@[simp, grind =] theorem extBasis_singleton (i : Fin m) :
    (extBasis ({i} : Finset (Fin m)) : ExteriorAlgebra O (Fin m → O)) = dz i := by
  rw [extBasis_def, TauCeti.ExteriorAlgebra.basis_singleton, Pi.basisFun_apply, dz_def]

/-- The basis element `extBasis S` has exterior degree `S.card`. -/
theorem extBasis_mem_exteriorPower (S : Finset (Fin m)) :
    (extBasis S : ExteriorAlgebra O (Fin m → O)) ∈ ⋀[O]^S.card (Fin m → O) := by
  let s : Set.powersetCard (Fin m) S.card := ⟨S, rfl⟩
  have h : (extBasis S : ExteriorAlgebra O (Fin m → O)) =
      ((Pi.basisFun O (Fin m)).exteriorPower S.card s : ExteriorAlgebra O (Fin m → O)) := by
    rw [extBasis_def, ← ExteriorAlgebra.basis_eq_coe_basis]
  exact h ▸ ((Pi.basisFun O (Fin m)).exteriorPower S.card s).2

/-- The `k`-linear algebraic exterior differential `d` associated to `δ`. -/
noncomputable def deRhamDiff (δ : Fin m → Derivation k O O) :
    ExteriorAlgebra O (Fin m → O) →ₗ[k] ExteriorAlgebra O (Fin m → O) where
  toFun ω := ∑ S : Finset (Fin m), ∑ i : Fin m, dz i * (δ i (extBasis.repr ω S) • extBasis S)
  map_add' _ _ := by
    simp only [map_add, Finsupp.add_apply, add_smul, mul_add, Finset.sum_add_distrib]
  map_smul' c ω := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hrepr : extBasis.repr (c • ω) S = c • extBasis.repr ω S := by
      rw [← algebraMap_smul O c ω, map_smul, Finsupp.smul_apply, smul_eq_mul, Algebra.smul_def]
    rw [hrepr, Derivation.map_smul, ← algebraMap_smul O c (δ i _), smul_assoc,
      mul_smul_comm, algebraMap_smul]

/-- Definitional expansion of `deRhamDiff δ ω` in the standard exterior basis. -/
theorem deRhamDiff_def (δ : Fin m → Derivation k O O) (ω : ExteriorAlgebra O (Fin m → O)) :
    deRhamDiff δ ω =
      ∑ S : Finset (Fin m), ∑ i : Fin m, dz i * (δ i (extBasis.repr ω S) • extBasis S) := rfl

/-- The exterior `1`-form `df = d(algebraMap O _ f) = ∑_i (δ_i f) dz_i` of `f : O`. -/
noncomputable def df (δ : Fin m → Derivation k O O) (f : O) : ExteriorAlgebra O (Fin m → O) :=
  deRhamDiff δ (algebraMap O _ f)

/-- Definitional formula for `df δ f`. -/
theorem df_def (δ : Fin m → Derivation k O O) (f : O) :
    df δ f = deRhamDiff δ (algebraMap O _ f) := rfl

/-- Action of `deRhamDiff δ` on a scalar multiple `g • extBasis S` of an exterior basis form. -/
theorem deRhamDiff_smul_extBasis (δ : Fin m → Derivation k O O) (g : O) (S : Finset (Fin m)) :
    deRhamDiff δ (g • extBasis S) = ∑ i : Fin m, δ i g • (dz i * extBasis S) := by
  simp only [deRhamDiff_def, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one]
  rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [Finsupp.single_eq_of_ne hTS])
    (fun hS ↦ absurd (Finset.mem_univ S) hS)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.single_eq_same, mul_smul_comm]

/-- Standard basis forms `extBasis S` are closed under `deRhamDiff δ`. -/
@[simp, grind =] theorem deRhamDiff_extBasis (δ : Fin m → Derivation k O O) (S : Finset (Fin m)) :
    deRhamDiff δ (extBasis S) = 0 := by simpa using deRhamDiff_smul_extBasis δ (1 : O) S

/-- Coordinate `1`-forms `dz i` are closed under `deRhamDiff δ`. -/
@[simp, grind =] theorem deRhamDiff_dz (δ : Fin m → Derivation k O O) (i : Fin m) :
    deRhamDiff δ (dz i) = 0 := by rw [← extBasis_singleton, deRhamDiff_extBasis]

/-- Action of `deRhamDiff δ` on `0`-forms `algebraMap O _ g`. -/
@[simp, grind =] theorem deRhamDiff_algebraMap (δ : Fin m → Derivation k O O) (g : O) :
    deRhamDiff δ (algebraMap O (ExteriorAlgebra O (Fin m → O)) g) = ∑ i : Fin m, δ i g • dz i := by
  have hg : algebraMap O (ExteriorAlgebra O (Fin m → O)) g = g • extBasis ∅ := by
    rw [extBasis_empty, Algebra.algebraMap_eq_smul_one]
  rw [hg, deRhamDiff_smul_extBasis]; simp

/-- Coordinate expansion `df δ f = ∑ i, δ i f • dz i`. -/
theorem df_eq_sum (δ : Fin m → Derivation k O O) (f : O) :
    df δ f = ∑ i : Fin m, δ i f • dz i := deRhamDiff_algebraMap δ f

/-- Representation of `df δ f` as the canonical embedding `ExteriorAlgebra.ι O (fun i ↦ δ i f)`. -/
@[grind =] theorem df_eq_ι (δ : Fin m → Derivation k O O) (f : O) :
    df δ f = ExteriorAlgebra.ι O (fun i ↦ δ i f) := by
  have hf : (fun i : Fin m ↦ δ i f) = ∑ i : Fin m, δ i f • Pi.single i 1 := by
    ext j; simp [Pi.single_apply]
  rw [df_eq_sum, hf, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, dz_def]

/-- The exterior square `df δ f * df δ f` vanishes identically. -/
@[simp, grind =]
theorem df_mul_df (δ : Fin m → Derivation k O O) (f : O) : df δ f * df δ f = 0 := by
  rw [df_eq_ι]; exact ExteriorAlgebra.ι_sq_zero _

/-- The `1`-form `df δ f` lies in `⋀[O]^1 (Fin m → O)`. -/
theorem df_mem_exteriorPower_one (δ : Fin m → Derivation k O O) (f : O) :
    df δ f ∈ ⋀[O]^1 (Fin m → O) := by
  rw [df_eq_ι]; exact TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _

/-- Degree-zero Leibniz rule: `d(g • ω) = dg ∧ ω + g • dω`. -/
theorem deRhamDiff_smul (δ : Fin m → Derivation k O O) (g : O) (ω : ExteriorAlgebra O (Fin m → O)) :
    deRhamDiff δ (g • ω) = df δ g * ω + g • deRhamDiff δ ω := by
  conv_lhs => rw [← extBasis.sum_repr ω, Finset.smul_sum]
  conv_rhs => rw [df_eq_sum, ← extBasis.sum_repr ω]
  rw [map_sum, map_sum, Finset.smul_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [smul_smul, deRhamDiff_smul_extBasis, deRhamDiff_smul_extBasis, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul, mul_comm (δ i g), add_comm]

private theorem deRhamDiff_dz_mul_extBasis (δ : Fin m → Derivation k O O) (i : Fin m)
    (S : Finset (Fin m)) : deRhamDiff δ (dz i * extBasis S) = 0 := by
  rw [dz_def, extBasis_def, ← Pi.basisFun_apply O (Fin m) i, TauCeti.ExteriorAlgebra.ι_mul_basis]
  split_ifs
  · exact map_zero _
  · rw [← extBasis_def, Units.smul_def, map_zsmul, deRhamDiff_extBasis, zsmul_zero]

private theorem deRhamDiff_dz_mul (δ : Fin m → Derivation k O O) (j : Fin m)
    (ω : ExteriorAlgebra O (Fin m → O)) : deRhamDiff δ (dz j * ω) = -(dz j * deRhamDiff δ ω) := by
  conv_lhs => rw [← extBasis.sum_repr ω, Finset.mul_sum]
  conv_rhs => rw [← extBasis.sum_repr ω]
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_smul_comm, deRhamDiff_smul, deRhamDiff_dz_mul_extBasis, smul_zero, add_zero, df_eq_sum,
    Finset.sum_mul, deRhamDiff_smul_extBasis, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc (dz i), ← mul_assoc (dz j),
    eq_neg_of_add_eq_zero_left (dz_add_mul_swap (O := O) i j), neg_mul, smul_neg]

private theorem deRhamDiff_ι_mul (δ : Fin m → Derivation k O O) (v : Fin m → O)
    (ω : ExteriorAlgebra O (Fin m → O)) : deRhamDiff δ (ExteriorAlgebra.ι O v * ω) =
      deRhamDiff δ (ExteriorAlgebra.ι O v) * ω - ExteriorAlgebra.ι O v * deRhamDiff δ ω := by
  have hv : ExteriorAlgebra.ι O v = ∑ j : Fin m, v j • dz j := by
    conv_lhs => rw [show v = ∑ j : Fin m, v j • Pi.single j 1 by ext r; simp [Pi.single_apply]]
    simp [map_sum, map_smul, dz_def]
  rw [hv, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, sub_eq_add_neg,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_assoc, smul_mul_assoc, deRhamDiff_smul, deRhamDiff_smul, deRhamDiff_dz, smul_zero,
    add_zero, deRhamDiff_dz_mul, mul_assoc, smul_neg]

/-- The algebraic exterior differential maps `⋀[O]^p (Fin m → O)` into
`⋀[O]^(p + 1) (Fin m → O)`. -/
theorem deRhamDiff_mem_exteriorPower (δ : Fin m → Derivation k O O) {p : ℕ}
    {ω : ExteriorAlgebra O (Fin m → O)} (hω : ω ∈ ⋀[O]^p (Fin m → O)) :
    deRhamDiff δ ω ∈ ⋀[O]^(p + 1) (Fin m → O) := by
  induction hω using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [deRhamDiff_algebraMap, zero_add]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (dz_mem_exteriorPower_one i)
  | add x y _ _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | mem_mul u hu i x hx ih =>
    obtain ⟨v, rfl⟩ := hu; rw [deRhamDiff_ι_mul]
    have hv1 : deRhamDiff δ (ExteriorAlgebra.ι O v) ∈ ⋀[O]^2 (Fin m → O) := by
      have hv : ExteriorAlgebra.ι O v = ∑ j : Fin m, v j • dz j := by
        conv_lhs => rw [show v = ∑ j : Fin m, v j • Pi.single j 1 by ext r; simp [Pi.single_apply]]
        simp [map_sum, map_smul, dz_def]
      rw [hv, map_sum]; refine sum_mem fun j _ ↦ ?_
      rw [deRhamDiff_smul, deRhamDiff_dz, smul_zero, add_zero, df_eq_ι]
      exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _ (dz_mem_exteriorPower_one j)
    have h1 : deRhamDiff δ (ExteriorAlgebra.ι O v) * x ∈ ⋀[O]^(i + 2) (Fin m → O) := by
      simpa [Nat.add_comm 2 i] using SetLike.mul_mem_graded hv1 hx
    exact sub_mem h1 (TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower v ih)

/-- The `k`-linear restriction of `deRhamDiff δ` from `⋀[O]^p` to `⋀[O]^(p + 1)`. -/
noncomputable def deRhamDiffPow (δ : Fin m → Derivation k O O) (p : ℕ) :
    ⋀[O]^p (Fin m → O) →ₗ[k] ⋀[O]^(p + 1) (Fin m → O) where
  toFun ω := ⟨deRhamDiff δ ω.1, deRhamDiff_mem_exteriorPower δ ω.2⟩
  map_add' ω₁ ω₂ := Subtype.ext (map_add (deRhamDiff δ) ω₁.1 ω₂.1)
  map_smul' c ω := Subtype.ext (map_smul (deRhamDiff δ) c ω.1)

/-- Definitional formula for `deRhamDiffPow δ p ω`. -/
theorem deRhamDiffPow_def (δ : Fin m → Derivation k O O) (p : ℕ) (ω : ⋀[O]^p (Fin m → O)) :
    deRhamDiffPow δ p ω = ⟨deRhamDiff δ ω.1, deRhamDiff_mem_exteriorPower δ ω.2⟩ := rfl

/-- Underlying exterior-algebra element of `deRhamDiffPow δ p ω`. -/
@[simp, grind =] theorem coe_deRhamDiffPow_apply (δ : Fin m → Derivation k O O) (p : ℕ)
    (ω : ⋀[O]^p (Fin m → O)) :
    (deRhamDiffPow δ p ω : ExteriorAlgebra O (Fin m → O)) = deRhamDiff δ ω.1 := rfl

/-- Graded Leibniz rule: for `α ∈ ⋀[O]^p (Fin m → O)` and `β`,
`d(α ∧ β) = dα ∧ β + (-1)^p • (α ∧ dβ)`. -/
theorem deRhamDiff_mul_of_mem_exteriorPower (δ : Fin m → Derivation k O O) {p : ℕ}
    {α : ExteriorAlgebra O (Fin m → O)} (hα : α ∈ ⋀[O]^p (Fin m → O))
    (β : ExteriorAlgebra O (Fin m → O)) :
    deRhamDiff δ (α * β) = deRhamDiff δ α * β + (-1 : O) ^ p • (α * deRhamDiff δ β) := by
  induction hα using Submodule.pow_induction_on_left' generalizing β with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, deRhamDiff_smul, pow_zero,
      one_smul, smul_mul_assoc, one_mul, ← Algebra.algebraMap_eq_smul_one, df_def]
  | add x y _ _ _ ihx ihy =>
    rw [add_mul, map_add, map_add, add_mul, ihx, ihy, add_mul, smul_add]; abel
  | mem_mul u hu i x _ ih =>
    obtain ⟨v, rfl⟩ := hu
    rw [mul_assoc, deRhamDiff_ι_mul, ih β, mul_add, mul_smul_comm, sub_add_eq_sub_sub,
      ← mul_assoc, ← mul_assoc, ← sub_mul, ← deRhamDiff_ι_mul, pow_succ', neg_one_mul, neg_smul,
      sub_eq_add_neg, mul_assoc]

/-- If the derivations `δ_i` pairwise commute, then `d ∘ d = 0` elementwise. -/
@[simp, grind =] theorem deRhamDiff_deRhamDiff {δ : Fin m → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) (ω : ExteriorAlgebra O (Fin m → O)) :
    deRhamDiff δ (deRhamDiff δ ω) = 0 := by
  conv_lhs => rw [← extBasis.sum_repr ω]
  rw [map_sum, map_sum]; refine Finset.sum_eq_zero fun S _ ↦ ?_
  rw [deRhamDiff_smul_extBasis, map_sum]
  have hterm (i : Fin m) : deRhamDiff δ (δ i (extBasis.repr ω S) • (dz i * extBasis S)) =
      ∑ j : Fin m, δ j (δ i (extBasis.repr ω S)) • (dz j * (dz i * extBasis S)) := by
    rw [deRhamDiff_smul, deRhamDiff_dz_mul_extBasis, smul_zero, add_zero, df_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ smul_mul_assoc _ _ _
  simp_rw [hterm]
  set F : Fin m → Fin m → ExteriorAlgebra O (Fin m → O) :=
    fun i j ↦ δ j (δ i (extBasis.repr ω S)) • (dz j * (dz i * extBasis S))
  have hdiag (i : Fin m) : F i i = 0 := by
    simp only [F, ← mul_assoc, dz_mul_self, zero_mul, smul_zero]
  have hanti (i j : Fin m) : F i j + F j i = 0 := by
    simp only [F, hcomm j i, ← smul_add, ← mul_assoc, ← add_mul, dz_add_mul_swap,
      zero_mul, smul_zero]
  have hsplit (i : Fin m) : ∑ j : Fin m, F i j =
      ∑ j ∈ Finset.univ.filter (· < i), F i j + ∑ j ∈ Finset.univ.filter (i < ·), F i j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]; congr 1
    have hnot : Finset.univ.filter (fun j : Fin m ↦ ¬j < i) =
        insert i (Finset.univ.filter (i < ·)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
      exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
    rw [hnot, Finset.sum_insert (fun hi ↦ lt_irrefl i (Finset.mem_filter.mp hi).2), hdiag, zero_add]
  have hsum : ∑ i : Fin m, ∑ j : Fin m, F i j =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (· < i), F i j +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), F i j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hsplit i
  have hswap_sum : ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), F i j =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (· < i), F j i := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  rw [hsum, hswap_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun j _ ↦ hanti i j

/-- If the derivations `δ_i` pairwise commute, then `d ∘ₗ d = 0`. -/
theorem deRhamDiff_comp_deRhamDiff {δ : Fin m → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) : deRhamDiff δ ∘ₗ deRhamDiff δ = 0 := by
  refine LinearMap.ext fun ω ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply]; exact deRhamDiff_deRhamDiff hcomm ω

/-- Polynomial chain rule for the exterior differential: `d(P(f)) = P'(f) • df`. -/
theorem deRhamDiff_aeval (δ : Fin m → Derivation k O O) (f : O) (P : k[X]) :
    deRhamDiff δ (algebraMap O (ExteriorAlgebra O (Fin m → O)) (Polynomial.aeval f P)) =
      Polynomial.aeval f (Polynomial.derivative P) • df δ f := by
  rw [deRhamDiff_algebraMap, df_eq_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(δ i).map_aeval, smul_eq_mul, mul_smul]

/-- Formal power-series chain rule for the exterior differential on `MvPowerSeries (Fin m) k`. -/
theorem deRhamDiff_subst {f : MvPowerSeries (Fin m) k} (hf : PowerSeries.HasSubst f)
    (g : PowerSeries k) :
    deRhamDiff (fun i ↦ MvPowerSeries.pderiv i) (algebraMap _ _ (PowerSeries.subst f g)) =
      PowerSeries.subst f (PowerSeries.derivative g) • df (fun i ↦ MvPowerSeries.pderiv i) f := by
  rw [deRhamDiff_algebraMap, df_eq_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [PowerSeries.pderiv_subst hf g i, mul_smul]

end DeRham

end Brieskorn

/-! ### 2. Cohen–Macaulay Power-Series Regularity and De Rham Koszul Division -/

/-- In a Cohen–Macaulay Noetherian local ring `(R, 𝔪)` of Krull dimension `d`, any `g : Fin d → R`
in `𝔪` whose ideal span contains `𝔪 ^ N` forms an `R`-regular sequence. -/
theorem RingTheory.Sequence.isRegular_ofFn_of_maximalIdeal_pow_le {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {d N : ℕ} (hCM : Module.IsCohenMacaulay R R)
    (hdim : ringKrullDim R = d) {g : Fin d → R} (hg : ∀ i, g i ∈ IsLocalRing.maximalIdeal R)
    (hpow : IsLocalRing.maximalIdeal R ^ N ≤ Ideal.span (Set.range g)) :
    RingTheory.Sequence.IsRegular R (List.ofFn g) := by
  refine hCM.isRegular_of_le_radical ?_ ?_ ?_
  · intro r hr; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact hg i
  · intro x hx
    exact ⟨N, Ideal.mem_sup_left (by rw [Ideal.ofList_ofFn]; exact hpow (Ideal.pow_mem_pow hx N))⟩
  · rw [List.length_ofFn, Module.supportDim_self_eq_ringKrullDim, hdim]

/-- Over a Noetherian local `k`-algebra `(R, 𝔪)`, any ideal `J` with `Module.length k (R ⧸ J) < ⊤`
contains `𝔪 ^ N` for some `1 ≤ N`. -/
theorem IsLocalRing.exists_maximalIdeal_pow_le_of_length_lt_top {k R : Type*} [CommRing k]
    [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R] {J : Ideal R}
    (hlen : Module.length k (R ⧸ J) < ⊤) : ∃ N : ℕ, 1 ≤ N ∧ IsLocalRing.maximalIdeal R ^ N ≤ J := by
  have hfinR : IsFiniteLength R (R ⧸ J) :=
    TauCeti.isFiniteLength_of_tower k (Module.length_ne_top_iff.mp hlen.ne)
  have : IsArtinian R (R ⧸ J) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinR).2
  set W : ℕ →o (Submodule R (R ⧸ J))ᵒᵈ :=
    { toFun := fun r ↦ OrderDual.toDual
        (((IsLocalRing.maximalIdeal R ^ (r + 1)).map (Ideal.Quotient.mk J)).restrictScalars R)
      monotone' := fun _ _ hab ↦ Ideal.map_mono (Ideal.pow_le_pow_right (by omega)) }
  obtain ⟨r, hr⟩ := IsArtinian.monotone_stabilizes W
  have hstab : (IsLocalRing.maximalIdeal R ^ (r + 1)).map (Ideal.Quotient.mk J) =
      (IsLocalRing.maximalIdeal R ^ (r + 2)).map (Ideal.Quotient.mk J) := by
    ext x; exact SetLike.ext_iff.mp (congrArg OrderDual.ofDual (hr (r + 1) (Nat.le_succ r))) x
  refine ⟨r + 1, by omega, ?_⟩
  let N : Submodule R (R ⧸ J) :=
    ((IsLocalRing.maximalIdeal R ^ (r + 1)).map (Ideal.Quotient.mk J)).restrictScalars R
  have hNbot : N = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal R) N
      (IsNoetherian.noetherian N) ?_ (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
    intro y hy
    change y ∈ (IsLocalRing.maximalIdeal R ^ (r + 1)).map (Ideal.Quotient.mk J) at hy
    rw [hstab, pow_succ', Ideal.map_mul] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb ↦ ?_) (fun _ _ hu hv ↦ add_mem hu hv)
    obtain ⟨a₀, ha₀, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp ha
    change Ideal.Quotient.mk J a₀ • b ∈ IsLocalRing.maximalIdeal R • N
    rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
    exact Submodule.smul_mem_smul ha₀ hb
  intro x hx
  have hx0 : Ideal.Quotient.mk J x ∈ N := Ideal.mem_map_of_mem _ hx
  rwa [hNbot, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx0

/-- If `f ∈ 𝔪²` in `MvPowerSeries (Fin (n + 1)) k` over a field `k` has finite Milnor number
`Module.length k (O ⧸ (∂₀f, …, ∂ₙf)) < ⊤`, then `(∂₀f, …, ∂ₙf)` is an `O`-regular sequence. -/
theorem MvPowerSeries.isRegular_pderiv_of_length_lt_top {k : Type*} [Field k] {n : ℕ}
    {f : MvPowerSeries (Fin (n + 1)) k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin (n + 1)) k) ^ 2) (hμ : Module.length k
      (MvPowerSeries (Fin (n + 1)) k ⧸
        Ideal.span (Set.range fun i ↦ MvPowerSeries.pderiv i f)) < ⊤) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin (n + 1)) k)
      (List.ofFn fun i ↦ MvPowerSeries.pderiv i f) := by
  obtain ⟨N, -, hN⟩ := IsLocalRing.exists_maximalIdeal_pow_le_of_length_lt_top hμ
  exact RingTheory.Sequence.isRegular_ofFn_of_maximalIdeal_pow_le
    TauCeti.IsRegularLocalRing.isCohenMacaulay
    (by simp [Nat.card_eq_fintype_card])
    (fun i ↦ (MvPowerSeries.pderiv i).apply_mem_of_mem_sq hf) hN

namespace Brieskorn

section KoszulDivision

variable {k O : Type*} [CommRing k] [CommRing O] [Algebra k O] {n : ℕ}

/-- The shuffle sign `(-1) ^ (∑_{j ∈ s} j + (#s).choose 2)` of `(s, sᶜ)` on `Fin m`. -/
def hodgeSign {m : ℕ} (s : Finset (Fin m)) : ℤˣ :=
  (-1 : ℤˣ) ^ ((∑ j ∈ s, (j : ℕ)) + s.card.choose 2)

/-- Definitional formula for `hodgeSign s`. -/
theorem hodgeSign_def {m : ℕ} (s : Finset (Fin m)) :
    hodgeSign s = (-1 : ℤˣ) ^ ((∑ j ∈ s, (j : ℕ)) + s.card.choose 2) := rfl

/-- The Hodge sign `hodgeSign s` squares to `1`. -/
@[grind =]
theorem hodgeSign_mul_self {m : ℕ} (s : Finset (Fin m)) : hodgeSign s * hodgeSign s = 1 :=
  Int.units_mul_self _

private theorem hodgeSign_insert_mul_eraseSign {m : ℕ} (i : Fin m) (s : Finset (Fin m))
    (hi : i ∉ s) : TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) * hodgeSign (insert i s) =
      (-1 : ℤˣ) ^ s.card * (hodgeSign s * TauCeti.ExteriorAlgebra.basisEraseSign i sᶜ) := by
  rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
    TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  have hlt : (insert i s).filter (· < i) = s.filter (· < i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (ne_of_lt h2), h2⟩, fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
  have hpart : (s.filter (· < i)).card + (sᶜ.filter (· < i)).card = (i : ℕ) := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right)]
    have hunion : s.filter (· < i) ∪ sᶜ.filter (· < i) = Finset.Iio i := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_Iio]
      by_cases hjs : j ∈ s <;> simp [hjs]
    rw [hunion, Fin.card_Iio]
  have hchoose : (insert i s).card.choose 2 = s.card.choose 2 + s.card := by
    rw [Finset.card_insert_of_notMem hi, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [hlt, hodgeSign_def, hodgeSign_def, Finset.sum_insert hi, hchoose,
    ← pow_add, ← pow_add, ← pow_add]
  have hexp : (s.filter (· < i)).card + ((i : ℕ) + ∑ j ∈ s, (j : ℕ) + (s.card.choose 2 + s.card)) =
        2 * (s.filter (· < i)).card +
          (s.card + ((∑ j ∈ s, (j : ℕ)) + s.card.choose 2 + (sᶜ.filter (· < i)).card)) := by
    omega
  rw [hexp, pow_add, pow_mul]; norm_num

/-- The `O`-linear Hodge–star operator on `ExteriorAlgebra O (Fin (n + 1) → O)`. -/
noncomputable def hodgeStarAlg :
    ExteriorAlgebra O (Fin (n + 1) → O) →ₗ[O] ExteriorAlgebra O (Fin (n + 1) → O) :=
  extBasis.constr O fun s ↦ hodgeSign s • extBasis sᶜ

/-- Action of `hodgeStarAlg` on the standard exterior basis `extBasis s`. -/
@[simp, grind =] theorem hodgeStarAlg_extBasis (s : Finset (Fin (n + 1))) :
    (hodgeStarAlg (extBasis s) : ExteriorAlgebra O (Fin (n + 1) → O)) =
      hodgeSign s • extBasis sᶜ := extBasis.constr_basis O _ s

/-- The `O`-linear inverse Hodge–star operator on `ExteriorAlgebra O (Fin (n + 1) → O)`. -/
noncomputable def hodgeStarAlgInv :
    ExteriorAlgebra O (Fin (n + 1) → O) →ₗ[O] ExteriorAlgebra O (Fin (n + 1) → O) :=
  extBasis.constr O fun t ↦ hodgeSign tᶜ • extBasis tᶜ

/-- Action of `hodgeStarAlgInv` on the standard exterior basis `extBasis t`. -/
@[simp, grind =] theorem hodgeStarAlgInv_extBasis (t : Finset (Fin (n + 1))) :
    (hodgeStarAlgInv (extBasis t) : ExteriorAlgebra O (Fin (n + 1) → O)) =
      hodgeSign tᶜ • extBasis tᶜ := extBasis.constr_basis O _ t

/-- Left-inverse identity `⋆⁻¹ ∘ ⋆ = id` on `ExteriorAlgebra O (Fin (n + 1) → O)`. -/
theorem hodgeStarAlgInv_comp_hodgeStarAlg :
    (hodgeStarAlgInv (O := O) (n := n)).comp hodgeStarAlg = LinearMap.id :=
  extBasis.ext fun s ↦ by simp [compl_compl, smul_smul]

/-- Right-inverse identity `⋆ ∘ ⋆⁻¹ = id` on `ExteriorAlgebra O (Fin (n + 1) → O)`. -/
theorem hodgeStarAlg_comp_hodgeStarAlgInv :
    (hodgeStarAlg (O := O) (n := n)).comp hodgeStarAlgInv = LinearMap.id :=
  extBasis.ext fun t ↦ by simp [compl_compl, smul_smul]

private theorem hodgeStar_basis_mem {q : ℕ} (f : Finset (Fin (n + 1)) → ℤˣ)
    {s : Finset (Fin (n + 1))} (hcard : sᶜ.card = q) :
    (f s • extBasis sᶜ : ExteriorAlgebra O (Fin (n + 1) → O)) ∈ ⋀[O]^q (Fin (n + 1) → O) := by
  rw [Units.smul_def]; exact zsmul_mem (hcard ▸ extBasis_mem_exteriorPower sᶜ) _

private theorem exteriorPower_repr_sum {p : ℕ} {ω : ExteriorAlgebra O (Fin (n + 1) → O)}
    (hω : ω ∈ ⋀[O]^p (Fin (n + 1) → O)) : ω = ∑ s : Set.powersetCard (Fin (n + 1)) p,
      ((Pi.basisFun O (Fin (n + 1))).exteriorPower p).repr ⟨ω, hω⟩ s •
        (extBasis s.1 : ExteriorAlgebra O (Fin (n + 1) → O)) := by
  have hsum := congrArg Subtype.val
    (((Pi.basisFun O (Fin (n + 1))).exteriorPower p).sum_repr ⟨ω, hω⟩)
  rw [Submodule.coe_sum] at hsum
  exact hsum.symm.trans (Finset.sum_congr rfl fun s _ ↦ by
    rw [Submodule.coe_smul, extBasis_def, ExteriorAlgebra.basis_eq_coe_basis])

/-- `hodgeStarAlg` sends degree-`p` exterior forms to degree `q` when `p + q = n + 1`. -/
theorem hodgeStarAlg_mem_exteriorPower {p q : ℕ} (hpq : p + q = n + 1)
    {ω : ExteriorAlgebra O (Fin (n + 1) → O)} (hω : ω ∈ ⋀[O]^p (Fin (n + 1) → O)) :
    hodgeStarAlg ω ∈ ⋀[O]^q (Fin (n + 1) → O) := by
  rw [exteriorPower_repr_sum hω, map_sum]; refine sum_mem fun s _ ↦ ?_
  rw [map_smul, hodgeStarAlg_extBasis]
  refine Submodule.smul_mem _ _ (hodgeStar_basis_mem hodgeSign ?_)
  have hs : s.1.card = p := s.2
  have hle : s.1.card ≤ n + 1 := by simpa using s.1.card_le_univ
  rw [Finset.card_compl, Fintype.card_fin]; omega

/-- `hodgeStarAlgInv` sends degree-`q` exterior forms to degree `p` when `p + q = n + 1`. -/
theorem hodgeStarAlgInv_mem_exteriorPower {p q : ℕ} (hpq : p + q = n + 1)
    {ω : ExteriorAlgebra O (Fin (n + 1) → O)} (hω : ω ∈ ⋀[O]^q (Fin (n + 1) → O)) :
    hodgeStarAlgInv ω ∈ ⋀[O]^p (Fin (n + 1) → O) := by
  rw [exteriorPower_repr_sum hω, map_sum]; refine sum_mem fun t _ ↦ ?_
  rw [map_smul, hodgeStarAlgInv_extBasis]
  refine Submodule.smul_mem _ _ (hodgeStar_basis_mem (fun u ↦ hodgeSign uᶜ) ?_)
  have ht : t.1.card = q := t.2
  have hle : t.1.card ≤ n + 1 := by simpa using t.1.card_le_univ
  rw [Finset.card_compl, Fintype.card_fin]; omega

/-- The `O`-linear Hodge–star equivalence `⋀[O]^p ≃ₗ[O] ⋀[O]^q` for `p + q = n + 1`. -/
noncomputable def hodgeStarOfAdd {p q : ℕ} (hpq : p + q = n + 1) :
    ⋀[O]^p (Fin (n + 1) → O) ≃ₗ[O] ⋀[O]^q (Fin (n + 1) → O) where
  toFun ω := ⟨hodgeStarAlg ω.1, hodgeStarAlg_mem_exteriorPower hpq ω.2⟩
  map_add' ω₁ ω₂ := Subtype.ext (map_add hodgeStarAlg ω₁.1 ω₂.1)
  map_smul' c ω := Subtype.ext (map_smul hodgeStarAlg c ω.1)
  invFun η := ⟨hodgeStarAlgInv η.1, hodgeStarAlgInv_mem_exteriorPower hpq η.2⟩
  left_inv ω := Subtype.ext (LinearMap.congr_fun hodgeStarAlgInv_comp_hodgeStarAlg ω.1)
  right_inv η := Subtype.ext (LinearMap.congr_fun hodgeStarAlg_comp_hodgeStarAlgInv η.1)

/-- Underlying exterior-algebra element of `hodgeStarOfAdd hpq ω`. -/
@[simp, grind =] theorem coe_hodgeStarOfAdd_apply {p q : ℕ} (hpq : p + q = n + 1)
    (ω : ⋀[O]^p (Fin (n + 1) → O)) :
    (hodgeStarOfAdd hpq ω : ExteriorAlgebra O (Fin (n + 1) → O)) = hodgeStarAlg ω.1 := rfl

/-- The `O`-linear Hodge–star isomorphism `⋀[O]^p ≃ₗ[O] ⋀[O]^(n + 1 - p)` (`0 ≤ p ≤ n + 1`). -/
noncomputable def hodgeStar {p : ℕ} (hp : p ≤ n + 1) :
    ⋀[O]^p (Fin (n + 1) → O) ≃ₗ[O] ⋀[O]^(n + 1 - p) (Fin (n + 1) → O) :=
  hodgeStarOfAdd (Nat.add_sub_of_le hp)

/-- Definitional formula for `hodgeStar hp`. -/
theorem hodgeStar_def {p : ℕ} (hp : p ≤ n + 1) :
    (hodgeStar hp : ⋀[O]^p (Fin (n + 1) → O) ≃ₗ[O] ⋀[O]^(n + 1 - p) (Fin (n + 1) → O)) =
      hodgeStarOfAdd (Nat.add_sub_of_le hp) := rfl

/-- Underlying exterior-algebra element of `hodgeStar hp ω`. -/
@[simp, grind =]
theorem coe_hodgeStar_apply {p : ℕ} (hp : p ≤ n + 1) (ω : ⋀[O]^p (Fin (n + 1) → O)) :
    (hodgeStar hp ω : ExteriorAlgebra O (Fin (n + 1) → O)) = hodgeStarAlg ω.1 := rfl

/-- Underlying exterior-algebra element of `(hodgeStar hp).symm η`. -/
@[simp, grind =] theorem coe_hodgeStar_symm_apply {p : ℕ} (hp : p ≤ n + 1)
    (η : ⋀[O]^(n + 1 - p) (Fin (n + 1) → O)) :
    ((hodgeStar hp).symm η : ExteriorAlgebra O (Fin (n + 1) → O)) = hodgeStarAlgInv η.1 := rfl

/-- Left exterior multiplication `df ∧ - : ⋀[O]^p →ₗ[O] ⋀[O]^(p + 1)` by `df δ f`. -/
noncomputable def dfWedge (δ : Fin (n + 1) → Derivation k O O) (f : O) (p : ℕ) :
    ⋀[O]^p (Fin (n + 1) → O) →ₗ[O] ⋀[O]^(p + 1) (Fin (n + 1) → O) :=
  TauCeti.ExteriorAlgebra.wedgeLeft (fun i ↦ δ i f) p

/-- Definitional formula for `dfWedge δ f p`. -/
theorem dfWedge_def (δ : Fin (n + 1) → Derivation k O O) (f : O) (p : ℕ) :
    dfWedge δ f p = TauCeti.ExteriorAlgebra.wedgeLeft (fun i ↦ δ i f) p := rfl

/-- Underlying exterior-algebra product `df δ f * ω` of `dfWedge δ f p ω`. -/
@[simp, grind =] theorem coe_dfWedge_apply (δ : Fin (n + 1) → Derivation k O O) (f : O) (p : ℕ)
    (ω : ⋀[O]^p (Fin (n + 1) → O)) :
    (dfWedge δ f p ω : ExteriorAlgebra O (Fin (n + 1) → O)) = df δ f * ω.1 := by
  rw [dfWedge_def, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, df_eq_ι]

private theorem hodgeStarAlg_dz_mul_extBasis (i : Fin (n + 1)) (s : Finset (Fin (n + 1))) :
    hodgeStarAlg (dz i * (extBasis s : ExteriorAlgebra O (Fin (n + 1) → O))) = (-1 : O) ^ s.card •
        contractLeft (Q := (0 : QuadraticForm O (Fin (n + 1) → O)))
          ((Pi.basisFun O (Fin (n + 1))).coord i) (hodgeStarAlg (extBasis s)) := by
  rw [dz_def, extBasis_def, ← Pi.basisFun_apply O (Fin (n + 1)) i,
    TauCeti.ExteriorAlgebra.ι_mul_basis, ← extBasis_def, hodgeStarAlg_extBasis]
  by_cases hi : i ∈ s
  · have hnic : i ∉ sᶜ := by simp [hi]
    rw [ite_eq_left hi, map_zero, Units.smul_def, map_zsmul, extBasis_def,
      TauCeti.ExteriorAlgebra.contractLeft_coord_basis, ite_eq_right hnic, zsmul_zero, smul_zero]
  · have hic : i ∈ sᶜ := Finset.mem_compl.mpr hi
    rw [ite_eq_right hi, Units.smul_def, map_zsmul, hodgeStarAlg_extBasis, ← Units.smul_def,
      smul_smul, hodgeSign_insert_mul_eraseSign i s hi, Units.smul_def (hodgeSign s), map_zsmul,
      extBasis_def, TauCeti.ExteriorAlgebra.contractLeft_coord_basis, ite_eq_left hic,
      ← extBasis_def, ← Units.smul_def, smul_smul]
    have hcompl : (insert i s)ᶜ = sᶜ.erase i := by ext j; simp [Finset.mem_erase]
    have hpow : ∀ (x : ExteriorAlgebra O (Fin (n + 1) → O)),
        ((-1 : ℤˣ) ^ s.card) • x = (-1 : O) ^ s.card • x := fun x ↦ by
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul O]; norm_num
    rw [hcompl, mul_smul, hpow]

private theorem hodgeStarAlg_df_mul {p : ℕ} (δ : Fin (n + 1) → Derivation k O O) (f : O)
    {ω : ExteriorAlgebra O (Fin (n + 1) → O)} (hω : ω ∈ ⋀[O]^p (Fin (n + 1) → O)) :
    hodgeStarAlg (df δ f * ω) = (-1 : O) ^ p •
        contractLeft (Q := (0 : QuadraticForm O (Fin (n + 1) → O)))
          (Fintype.linearCombination O fun i ↦ δ i f) (hodgeStarAlg ω) := by
  have hfunc : Fintype.linearCombination O (fun i : Fin (n + 1) ↦ δ i f) =
      ∑ i : Fin (n + 1), δ i f • (Pi.basisFun O (Fin (n + 1))).coord i := by
    ext v; simp [Fintype.linearCombination_apply, Module.Basis.coord_apply, Pi.basisFun_repr,
      mul_comm]
  let C : ExteriorAlgebra O (Fin (n + 1) → O) →ₗ[O] ExteriorAlgebra O (Fin (n + 1) → O) :=
    contractLeft (Q := (0 : QuadraticForm O (Fin (n + 1) → O)))
      (Fintype.linearCombination O fun i ↦ δ i f)
  change hodgeStarAlg (df δ f * ω) = (-1 : O) ^ p • C (hodgeStarAlg ω)
  rw [exteriorPower_repr_sum hω, Finset.mul_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_smul_comm, map_smul, map_smul, map_smul, smul_comm ((-1 : O) ^ p), df_eq_sum,
    Finset.sum_mul, map_sum]
  have hC : C (hodgeStarAlg (extBasis s.1)) = ∑ i : Fin (n + 1), δ i f •
      contractLeft (Q := (0 : QuadraticForm O (Fin (n + 1) → O)))
        ((Pi.basisFun O (Fin (n + 1))).coord i) (hodgeStarAlg (extBasis s.1)) := by
    simp only [C, hfunc, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [hC]
  refine congrArg (fun z : ExteriorAlgebra O (Fin (n + 1) → O) ↦
      ((Pi.basisFun O (Fin (n + 1))).exteriorPower p).repr ⟨ω, hω⟩ s • z) ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul_assoc, map_smul, hodgeStarAlg_dz_mul_extBasis, s.2, smul_comm (δ i f)]

/-- Hodge–star intertwines `df ∧ -` on `⋀[O]^p` with `(-1)^p` times `TauCeti.koszulDifferential`
of `(δ₀f, …, δₙf)` in degree `n - p`. -/
theorem hodgeStarOfAdd_dfWedge (δ : Fin (n + 1) → Derivation k O O) (f : O) {p : ℕ} (hp : p ≤ n)
    (ω : ⋀[O]^p (Fin (n + 1) → O)) :
    hodgeStarOfAdd (by omega : (p + 1) + (n - p) = n + 1) (dfWedge δ f p ω) = (-1 : O) ^ p •
        TauCeti.koszulDifferential (Fintype.linearCombination O fun i ↦ δ i f) (n - p)
          (hodgeStarOfAdd (by omega : p + (n - p + 1) = n + 1) ω) := by
  apply Subtype.ext
  rw [coe_hodgeStarOfAdd_apply, coe_dfWedge_apply, Submodule.coe_smul,
    TauCeti.coe_koszulDifferential_apply, coe_hodgeStarOfAdd_apply]
  exact hodgeStarAlg_df_mul δ f ω.2

/-- Transported along `hodgeStar`, `df ∧ -` on `⋀[O]^p` (`p ≤ n`) corresponds up to `(-1)^p` to
`TauCeti.koszulDifferential` in degree `n - p`. -/
theorem hodgeStar_dfWedge (δ : Fin (n + 1) → Derivation k O O) (f : O) {p : ℕ} (hp : p ≤ n)
    (ω : ⋀[O]^p (Fin (n + 1) → O)) : LinearEquiv.ofEq _ _
        (congrArg (⋀[O]^· (Fin (n + 1) → O)) (by omega : n + 1 - (p + 1) = n - p))
        (hodgeStar (by omega : p + 1 ≤ n + 1) (dfWedge δ f p ω)) = (-1 : O) ^ p •
        TauCeti.koszulDifferential (Fintype.linearCombination O fun i ↦ δ i f) (n - p)
          (LinearEquiv.ofEq _ _
            (congrArg (⋀[O]^· (Fin (n + 1) → O)) (by omega : n + 1 - p = n - p + 1))
            (hodgeStar (by omega : p ≤ n + 1) ω)) := by
  have coe_ofEq : ∀ {a b : ℕ} (hab : a = b) (x : ⋀[O]^a (Fin (n + 1) → O)),
      (LinearEquiv.ofEq _ _ (congrArg (⋀[O]^· (Fin (n + 1) → O)) hab) x :
        ExteriorAlgebra O (Fin (n + 1) → O)) = x.1 := by rintro a _ rfl _; rfl
  apply Subtype.ext
  rw [coe_ofEq (by omega), coe_hodgeStar_apply, coe_dfWedge_apply, Submodule.coe_smul,
    TauCeti.coe_koszulDifferential_apply, coe_ofEq (by omega), coe_hodgeStar_apply]
  exact hodgeStarAlg_df_mul δ f ω.2

private theorem exteriorPower_pi_eq_zero_of_lt {d : ℕ} (hd : n + 1 < d)
    (y : ⋀[O]^d (Fin (n + 1) → O)) : y = 0 := by
  rcases subsingleton_or_nontrivial O with _ | _
  · exact (Module.subsingleton O _).elim y 0
  · exact exteriorPower.eq_zero_of_finrank_lt d
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega) y

/-- **De Rham Koszul division in degree `0`**: if `(δ₀f, …, δₙf)` is weakly `O`-regular and
`η : ⋀[O]^0 (Fin (n + 1) → O)` satisfies `df ∧ η = 0`, then `η = 0`. -/
theorem eq_zero_of_df_mul_eq_zero {δ : Fin (n + 1) → Derivation k O O} {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f))
    {η : ⋀[O]^0 (Fin (n + 1) → O)} (hη : df δ f * η.1 = 0) : η = 0 := by
  set φ := Fintype.linearCombination O (fun i ↦ δ i f)
  have hex := (TauCeti.koszulComplex.exactAt_succ_iff φ n).mp
    (TauCeti.koszulComplex.exactAt_of_isWeaklyRegular (fun i ↦ δ i f) hreg n)
  have hw : dfWedge δ f 0 η = 0 := Subtype.ext (by simpa using hη)
  have hk0 : TauCeti.koszulDifferential φ n
      (hodgeStarOfAdd (by omega : 0 + (n - 0 + 1) = n + 1) η) = 0 := by
    have h := hodgeStarOfAdd_dfWedge δ f (Nat.zero_le n) η
    rw [hw, map_zero, pow_zero, one_smul] at h; exact h.symm
  obtain ⟨y, hy⟩ := (hex _).mp hk0
  rw [exteriorPower_pi_eq_zero_of_lt (by omega) y, map_zero] at hy
  exact (hodgeStarOfAdd (by omega : 0 + (n - 0 + 1) = n + 1)).injective
    (hy.symm.trans (map_zero _).symm)

/-- **De Rham Koszul division in degrees `1 ≤ p ≤ n`**: if `(δ₀f, …, δₙf)` is weakly `O`-regular
and `η : ⋀[O]^p (Fin (n + 1) → O)` satisfies `df ∧ η = 0`, then `η = df ∧ α` for some
`α : ⋀[O]^(p - 1) (Fin (n + 1) → O)`. -/
theorem exists_df_mul_eq_of_df_mul_eq_zero {δ : Fin (n + 1) → Derivation k O O} {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f))
    {p : ℕ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ n) {η : ⋀[O]^p (Fin (n + 1) → O)}
    (hη : df δ f * η.1 = 0) : ∃ α : ⋀[O]^(p - 1) (Fin (n + 1) → O), η.1 = df δ f * α.1 := by
  set φ := Fintype.linearCombination O (fun i ↦ δ i f)
  have hex := (TauCeti.koszulComplex.exactAt_succ_iff φ (n - p)).mp
    (TauCeti.koszulComplex.exactAt_of_isWeaklyRegular (fun i ↦ δ i f) hreg (n - p))
  have hw : dfWedge δ f p η = 0 := Subtype.ext (by simpa using hη)
  have hsign_sq : ((-1 : O) ^ p) * ((-1 : O) ^ p) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hk0 : TauCeti.koszulDifferential φ (n - p)
      (hodgeStarOfAdd (by omega : p + (n - p + 1) = n + 1) η) = 0 := by
    have h := congrArg ((-1 : O) ^ p • ·) (hodgeStarOfAdd_dfWedge δ f hp₂ η)
    simpa [hw, smul_smul, hsign_sq] using h.symm
  obtain ⟨y, hy⟩ := (hex _).mp hk0
  let α₀ : ⋀[O]^(p - 1) (Fin (n + 1) → O) :=
    (hodgeStarOfAdd (by omega : (p - 1) + (n - p + 2) = n + 1)).symm y
  refine ⟨(-1 : O) ^ (p - 1) • α₀, ?_⟩
  have hsign_sq' : ((-1 : O) ^ (p - 1)) * ((-1 : O) ^ (p - 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hα₀ : hodgeStarAlg α₀.1 = y.1 := LinearMap.congr_fun hodgeStarAlg_comp_hodgeStarAlgInv y.1
  have hstar : hodgeStarAlg (df δ f * ((-1 : O) ^ (p - 1) • α₀).1) = hodgeStarAlg η.1 := by
    rw [Submodule.coe_smul, mul_smul_comm, map_smul, hodgeStarAlg_df_mul δ f α₀.2, smul_smul,
      hsign_sq', one_smul, hα₀]
    simpa only [TauCeti.coe_koszulDifferential_apply, coe_hodgeStarOfAdd_apply, φ] using
      congrArg Subtype.val hy
  have hinj : Function.Injective (hodgeStarAlg (O := O) (n := n)) := fun a b hab ↦ by
    have ha := LinearMap.congr_fun hodgeStarAlgInv_comp_hodgeStarAlg a
    have hb := LinearMap.congr_fun hodgeStarAlgInv_comp_hodgeStarAlg b
    exact ha.symm.trans ((congrArg hodgeStarAlgInv hab).trans hb)
  exact (hinj hstar).symm

end KoszulDivision


/-! ### 3. Nontrivial Weakly Regular Witness over `ℚ` -/

section Witness

/-- Concrete Fermat cubic polynomial `z₀³ + z₁³ ∈ MvPolynomial (Fin 2) ℚ`. -/
noncomputable def cubicWitness : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3

/-- Definitional formula for `cubicWitness`. -/
theorem cubicWitness_def :
    cubicWitness = (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 : MvPolynomial (Fin 2) ℚ) := rfl

/-- Partial derivatives of `cubicWitness`: `∂_i (z₀³ + z₁³) = 3 z_i²`. -/
theorem cubicWitness_pderiv (i : Fin 2) :
    MvPolynomial.pderiv i cubicWitness = 3 * MvPolynomial.X i ^ 2 := by
  fin_cases i
  · change MvPolynomial.pderiv (0 : Fin 2) cubicWitness = 3 * MvPolynomial.X (0 : Fin 2) ^ 2
    rw [cubicWitness_def, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide)]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, mul_zero, add_zero, mul_one]
  · change MvPolynomial.pderiv (1 : Fin 2) cubicWitness = 3 * MvPolynomial.X (1 : Fin 2) ^ 2
    rw [cubicWitness_def, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow,
      MvPolynomial.pderiv_X_of_ne (by decide), MvPolynomial.pderiv_X_self]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, mul_zero, zero_add, mul_one]

/-- The partial derivatives `(3 z₀², 3 z₁²)` of `cubicWitness` form a weakly regular sequence in
`MvPolynomial (Fin 2) ℚ`. -/
theorem cubicWitness_isWeaklyRegular : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) ℚ)
      (List.ofFn fun i : Fin 2 ↦ MvPolynomial.pderiv i cubicWitness) := by
  have hX : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) ℚ)
      [MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)] :=
    MvPolynomial.isWeaklyRegular_map_X (R := ℚ) [(0 : Fin 2), 1] (by decide)
  have hu : IsUnit (3 : MvPolynomial (Fin 2) ℚ) := by
    refine isUnit_iff_exists_inv.mpr ⟨algebraMap ℚ _ (1 / 3), ?_⟩
    rw [← map_ofNat (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) 3, ← map_mul]; norm_num
  have hlist : (List.ofFn fun i : Fin 2 ↦ MvPolynomial.pderiv i cubicWitness) =
      [3 * MvPolynomial.X 0 ^ 2, 3 * MvPolynomial.X 1 ^ 2] := by
    simp [List.ofFn_succ, cubicWitness_pderiv]
  rw [hlist, RingTheory.Sequence.isWeaklyRegular_cons_iff]
  have h0reg : IsSMulRegular (MvPolynomial (Fin 2) ℚ) (3 * MvPolynomial.X (0 : Fin 2) ^ 2) :=
    isSMulRegular_iff_right_eq_zero_of_smul.mpr fun g hg ↦ by
      rw [smul_eq_mul, mul_assoc] at hg
      have hx0 := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp hX).1.pow 2
      exact hx0.right_eq_zero_of_smul (hu.mul_right_inj.mp (by simpa [smul_eq_mul] using hg))
  refine ⟨h0reg, ?_⟩
  rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  have hpow := TauCeti.isSMulRegular_quotSMulTop_iff.mp (hX.isSMulRegular_quotSMulTop_pow 2 2)
  refine TauCeti.isSMulRegular_quotSMulTop_iff.mpr fun m c hmc ↦ ?_
  have hmc' : (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ) • (3 * c) =
      (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ) • (3 * m) := by
    rw [smul_eq_mul] at hmc ⊢; rw [smul_eq_mul]; linear_combination hmc
  obtain ⟨d, -, hd⟩ :=
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hpow (3 * m) (3 * c) hmc')
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨algebraMap ℚ _ (1 / 9) * d, Submodule.mem_top, ?_⟩
  have h9 : (3 : MvPolynomial (Fin 2) ℚ) * (3 * algebraMap ℚ _ (1 / 9)) = 1 := by
    rw [← mul_assoc, ← map_ofNat (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) 3, ← map_mul, ← map_mul]
    norm_num
  apply hu.mul_left_cancel
  rw [smul_eq_mul] at hd ⊢
  calc
    3 * ((3 * MvPolynomial.X (0 : Fin 2) ^ 2) * (algebraMap ℚ _ (1 / 9) * d))
      = (3 * (3 * algebraMap ℚ _ (1 / 9))) * (MvPolynomial.X (0 : Fin 2) ^ 2 * d) := by ring
    _ = 3 * m := by rw [h9, one_mul, hd]


end Witness

end Brieskorn
