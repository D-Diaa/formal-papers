/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GaussSum
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassMellin
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.GaussSum
public import TauCeti.Algebra.Module.ZLattice.Level
public import TauCeti.Algebra.Module.ZLattice.Scaling
public import TauCeti.Algebra.Module.ZLattice.SignedDiscriminant
public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation
public import TauCeti.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Weight

import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.FractionalIdeal.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.RingTheory.DedekindDomain.Ideal.Away
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Scaled Ideal-Ray Lattices and Twisted Ideal-Coset Exponential Sums

For an imaginary quadratic number field `F`, a fractional ideal `𝔞`, and an integral modulus `𝔣`,
this module constructs the scaled Euclidean lattice `idealRayLattice F I s`, establishes its
evenness, level divisibility, covolume, and signed discriminant, constructs coset lifts in the dual
lattice, and proves the character-orthogonality vanishing of twisted ideal-coset exponential sums
modulo `(c) * 𝔞 * 𝔣` for non-quadratic primitive ray-class characters.

## Main definitions

- `PaperLib.ModularForm.idealRayLattice`: scaled Euclidean lattice associated to a fractional ideal.
- `PaperLib.ModularForm.rayLatt`: `idealRayLattice` specialized to `𝔞 * 𝔣` scaled by `√(2 / N(𝔞))`.
- `PaperLib.ModularForm.cosetLiftElem`, `PaperLib.ModularForm.cosetLiftVec`: coset representatives
  in `𝔞` modulo `𝔣` and their dual-lattice embeddings.
- `PaperLib.ModularForm.cosetIdealSum`: twisted ideal-coset exponential sum modulo `(c) * 𝔞 * 𝔣`.

## Main results

- `PaperLib.ModularForm.isEven_rayLatt`, `PaperLib.ModularForm.level_rayLatt_dvd`,
  `PaperLib.ModularForm.covolume_rayLatt`, `PaperLib.ModularForm.signedDiscr_rayLatt`: invariants of
  the scaled ideal-ray lattice.
- `PaperLib.ModularForm.sum_cosetIdealSum_eq_zero`: vanishing of the class-averaged twisted
  ideal-coset exponential sum when `ψ.character ^ 2 ≠ 1`.
- `PaperLib.ModularForm.sum_q_theta_limit_eq_cosetIdealSum`: identification of twisted theta-series
  cusp limits with `cosetIdealSum`.

## References

- E. Hecke (1927), *Zur Theorie der elliptischen Modulfunktionen*, Math. Ann. 97, 210–242.
- T. Miyake (1989), *Modular Forms*, Springer, §4.8.
-/

public section

namespace PaperLib.ModularForm

open Complex NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open TauCeti.NumberField.mixedEmbedding TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped ComplexConjugate nonZeroDivisors Pointwise Real RealInnerProductSpace

attribute [local instance 10] Classical.propDecidable

/-- Scaled Euclidean lattice associated to a fractional ideal `I` of a number field `F`. -/
noncomputable def idealRayLattice (F : Type*) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (s : ℝ) : Submodule ℤ (euclidean.mixedSpace F) :=
  s • ZLattice.comap ℝ (idealLattice F I) (euclidean.toMixed F).toLinearMap

/-- Defining formula for `idealRayLattice`. -/
theorem idealRayLattice_def (F : Type*) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (s : ℝ) :
    idealRayLattice F I s =
      s • ZLattice.comap ℝ (idealLattice F I) (euclidean.toMixed F).toLinearMap := (rfl)

/-- Membership criterion for `idealRayLattice`. -/
theorem mem_idealRayLattice (F : Type*) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (s : ℝ) (x : euclidean.mixedSpace F) :
    x ∈ idealRayLattice F I s ↔
      ∃ y ∈ (I : Set F), s • mixedEmbedding F y = euclidean.toMixed F x := by
  classical
  rw [idealRayLattice_def, Submodule.mem_smul_pointwise_iff_exists]; refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩; obtain ⟨y, hy, hyz⟩ := (mem_idealLattice F I).mp hz
    change mixedEmbedding F y = euclidean.toMixed F z at hyz
    exact ⟨y, hy, by rw [map_smul, hyz]⟩
  · rintro ⟨y, hy, hxy⟩
    refine ⟨(euclidean.toMixed F).symm (mixedEmbedding F y), ?_, ?_⟩
    · rw [ZLattice.mem_comap, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
        ContinuousLinearEquiv.apply_symm_apply]; exact (mem_idealLattice F I).mpr ⟨y, hy, rfl⟩
    · apply (euclidean.toMixed F).injective
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, hxy]

/-- Discreteness of `idealRayLattice F I s` whenever `s ≠ 0`. -/
theorem discreteTopology_idealRayLattice (F : Type*) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {s : ℝ} (hs : s ≠ 0) :
    DiscreteTopology (idealRayLattice F I s) := by
  classical
  let _ : NeZero s := ⟨hs⟩; rw [idealRayLattice_def]; infer_instance

/-- `idealRayLattice F I s` is a full-rank `ℤ`-lattice in `euclidean.mixedSpace F` for `s ≠ 0`. -/
theorem isZLattice_idealRayLattice (F : Type*) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {s : ℝ} (hs : s ≠ 0) :
    let _ : DiscreteTopology (idealRayLattice F I s) := discreteTopology_idealRayLattice F I hs
    IsZLattice ℝ (idealRayLattice F I s) := by
  classical
  let _ := discreteTopology_idealRayLattice F I hs; let _ : NeZero s := ⟨hs⟩
  refine ⟨?_⟩; rw [idealRayLattice_def]; exact IsZLattice.span_top

scoped instance instDiscreteTopologyIdealRayLattice (F : Type*) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (s : ℝ) [hs : NeZero s] :
    DiscreteTopology (idealRayLattice F I s) := discreteTopology_idealRayLattice F I hs.out

scoped instance instIsZLatticeIdealRayLattice (F : Type*) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (s : ℝ) [hs : NeZero s] :
    IsZLattice ℝ (idealRayLattice F I s) := isZLattice_idealRayLattice F I hs.out

section Helpers

variable {F : Type*} [Field F] [NumberField F]

/-! ### Section A: Imaginary quadratic invariants, norms, and ray-character helpers -/

/-- An imaginary quadratic field has no real infinite places. -/
theorem isEmpty_realPlaces_of_imagQuad (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) : IsEmpty {w : InfinitePlace F // IsReal w} := by
  classical
  have hcx := nrComplexPlaces_eq_one_of_discr_lt_zero hFdisc (by omega)
  have hcard := card_add_two_mul_card_eq_rank F
  have hreal : nrRealPlaces F = 0 := by omega
  rw [nrRealPlaces] at hreal; exact Fintype.card_eq_zero_iff.mp hreal

private lemma exists_unique_complexPlace_of_imagQuad (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) :
    ∃ _ : {w : InfinitePlace F // IsComplex w}, Subsingleton (InfinitePlace F) := by
  classical
  let _ := isEmpty_realPlaces_of_imagQuad hFdeg hFdisc
  have hcx := nrComplexPlaces_eq_one_of_discr_lt_zero hFdisc (by omega); rw [nrComplexPlaces] at hcx
  obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp
    (by omega : 0 < Fintype.card {w : InfinitePlace F // IsComplex w})
  have hcard1 : Fintype.card (InfinitePlace F) = 1 := by
    have hsub := Fintype.card_subtype_compl (fun w : InfinitePlace F => IsReal w)
    have hcc : {w : InfinitePlace F // IsComplex w} ≃ {w : InfinitePlace F // ¬ IsReal w} :=
      ⟨fun w => ⟨w.1, not_isReal_iff_isComplex.mpr w.2⟩,
        fun w => ⟨w.1, not_isReal_iff_isComplex.mp w.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr hcc] at hcx
    have hr0 : Fintype.card {w : InfinitePlace F // IsReal w} = 0 := Fintype.card_eq_zero; omega
  exact ⟨w₀, Fintype.card_le_one_iff_subsingleton.mp hcard1.le⟩

private lemma algebraNorm_eq_norm_embedding_sq (hFdeg : Module.finrank ℚ F = 2)
    (w₀ : {w : InfinitePlace F // IsComplex w}) (α : F) :
    (Algebra.norm ℚ α : ℝ) = ‖w₀.1.embedding α‖ ^ 2 := by
  classical
  let σ₁ := w₀.1.embedding; let σ₂ := ComplexEmbedding.conjugate σ₁
  have hne : σ₁ ≠ σ₂ := fun heq =>
    (not_isReal_iff_isComplex.mpr w₀.2) ((InfinitePlace.isReal_iff).mpr heq.symm)
  have huniv : ({σ₁, σ₂} : Finset (F →+* ℂ)) = Finset.univ := Finset.eq_univ_of_card _ <| by
    rw [Finset.card_pair hne, Embeddings.card F ℂ, hFdeg]
  have hprod : ((Algebra.norm ℚ α : ℚ) : ℂ) = ∏ σ : F →+* ℂ, σ α := by
    have h := Algebra.norm_eq_prod_embeddings (K := ℚ) (L := F) (E :=
      ℂ) α; rw [eq_ratCast] at h; rw [h]
    exact Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ).symm _ _ fun _ => rfl
  rw [← huniv, Finset.prod_pair hne] at hprod
  have hconj : σ₂ α = starRingEnd ℂ (σ₁ α) := rfl
  rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hprod
  exact Complex.ofReal_injective (by simpa using hprod)

/-- Every element of an imaginary quadratic field has non-negative rational norm. -/
theorem algebraNorm_nonneg_of_imagQuad (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (α : F) : 0 ≤ Algebra.norm ℚ α := by
  obtain ⟨w₀, _⟩ := exists_unique_complexPlace_of_imagQuad hFdeg hFdisc
  exact_mod_cast (algebraNorm_eq_norm_embedding_sq hFdeg w₀ α ▸ sq_nonneg _)

/-- Every algebraic integer of an imaginary quadratic field has non-negative integer norm. -/
theorem algebraNorm_nonneg_int (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (z : 𝓞 F) : 0 ≤ Algebra.norm ℤ z := by
  have := algebraNorm_nonneg_of_imagQuad hFdeg hFdisc (algebraMap (𝓞 F) F z)
  rw [← Algebra.coe_norm_int] at this; exact_mod_cast this

/-- Every unit of the ring of integers of an imaginary quadratic field has norm `1`. -/
theorem algebraNorm_unit_eq_one (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (u : (𝓞 F)ˣ) : Algebra.norm ℤ (u : 𝓞 F) = 1 := by
  have hunit : IsUnit (Algebra.norm ℤ (u : 𝓞 F)) := isUnit_iff_exists_inv.mpr
    ⟨Algebra.norm ℤ ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F), by rw [← map_mul]; simp⟩
  have hnn := algebraNorm_nonneg_int hFdeg hFdisc (u : 𝓞 F)
  rcases Int.isUnit_iff.mp hunit with h | h <;> omega

private lemma euclidean_norm_sq_symm_mixedEmbedding (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (α : F) :
    ‖(euclidean.toMixed F).symm (mixedEmbedding F α)‖ ^ 2 = (Algebra.norm ℚ α : ℝ) := by
  classical
  obtain ⟨w₀, _⟩ := exists_unique_complexPlace_of_imagQuad hFdeg hFdisc
  rw [← real_inner_self_eq_norm_sq, ← mixedInner_toMixed, ContinuousLinearEquiv.apply_symm_apply,
    mixedInner_self_eq_sum, Fintype.sum_subsingleton _ w₀.1, normAtPlace_apply,
    ← norm_embedding_eq w₀.1 α, algebraNorm_eq_norm_embedding_sq hFdeg w₀ α]

private lemma euclidean_norm_sq_symm_traceToEuclidean (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (y : F) :
    ‖(euclidean.toMixed F).symm (traceToEuclidean F (mixedEmbedding F y))‖ ^ 2 =
      4 * (Algebra.norm ℚ y : ℝ) := by
  classical
  obtain ⟨w₀, _⟩ := exists_unique_complexPlace_of_imagQuad hFdeg hFdisc
  rw [← real_inner_self_eq_norm_sq, ← mixedInner_toMixed, ContinuousLinearEquiv.apply_symm_apply,
    mixedInner_self_eq_sum, Fintype.sum_subsingleton _ w₀.1, normAtPlace_traceToEuclidean,
    mult_isComplex w₀, normAtPlace_apply, ← norm_embedding_eq w₀.1 y,
    algebraNorm_eq_norm_embedding_sq hFdeg w₀ y]; ring

/-- The unit group `(𝓞 F)ˣ` of an imaginary quadratic field is finite. -/
theorem finite_units_of_imagQuad (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) : Finite (𝓞 F)ˣ := by
  have hcx := nrComplexPlaces_eq_one_of_discr_lt_zero hFdisc (by omega)
  have hcard := card_add_two_mul_card_eq_rank F
  let _ : IsTotallyComplex F := nrRealPlaces_eq_zero_iff.mp (by omega)
  have hrank := NumberField.Units.rank_eq_zero_of_isTotallyComplex_of_finrank_eq_two F hFdeg
  have hequiv := NumberField.unitsMulEquivTorsionProdMultiplicative F
  rw [hrank] at hequiv; exact Finite.of_equiv _ hequiv.toEquiv.symm

/-- Every modulus on an imaginary quadratic field has empty infinite part. -/
theorem infPart_empty (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (𝔪 : Modulus F) : 𝔪.infinitePart = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun w _ =>
    (isEmpty_realPlaces_of_imagQuad hFdeg hFdisc).false ⟨w.1, w.2⟩

/-- The infinite sign character of any ray-class character on an imaginary quadratic field is `1`.
-/
theorem infiniteSignChar_eq_one (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) {𝔪 : Modulus F} (χ : RayClassCharacter 𝔪) (u : Fˣ) :
    infiniteSignChar χ (modulusSignHom 𝔪 u) = 1 := by
  have h1 : modulusSignHom 𝔪 u = 1 := by
    ext w; exact False.elim (Finset.notMem_empty w.1 (infPart_empty hFdeg hFdisc 𝔪 ▸ w.2))
  rw [h1, map_one]

/-- An ideal coprime to `𝔪` is prime to `𝔪.support`. -/
theorem isPrimeTo_support_of_isCoprimeTo {𝔪 : Modulus F} {I : Ideal (𝓞 F)}
    (h : 𝔪.IsCoprimeTo I) : Ideal.IsPrimeTo I 𝔪.support := by
  obtain ⟨hI0, hsup⟩ := Modulus.isCoprimeTo_iff_sup_eq_top.mp h
  rw [Ideal.isPrimeTo_iff]; refine ⟨hI0, fun 𝔭 h𝔭 hdvd => ?_⟩
  have hle : I ⊔ 𝔪.finitePart ≤ 𝔭.asIdeal :=
    sup_le (Ideal.dvd_iff_le.mp hdvd) (Ideal.dvd_iff_le.mp ((Modulus.mem_support_iff 𝔪 𝔭).mp h𝔭))
  exact 𝔭.isPrime.ne_top (top_le_iff.mp (hsup ▸ hle))

/-- On an imaginary quadratic field, `χ.onIdeals` on principal ideals `(z)` agrees with
`finiteMulChar χ (z mod 𝔪.finitePart)`. -/
theorem onIdeals_span_singleton (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) {𝔪 : Modulus F} (χ : RayClassCharacter 𝔪) {z : 𝓞 F}
    (hz0 : z ≠ 0) (hz : Ideal.span {z} ∈ integralIdealsPrimeTo 𝔪) :
    ((χ.onIdeals ⟨Ideal.span {z}, hz⟩ : ℂˣ) : ℂ) =
      finiteMulChar χ (Ideal.Quotient.mk 𝔪.finitePart z) := by
  have hzF : (algebraMap (𝓞 F) F z) ≠ 0 := fun h =>
    hz0 (IsFractionRing.injective (𝓞 F) F (by simpa using h))
  have hval := toUnitaryIdealWeight_span_singleton χ hz0
  rw [RayClassCharacter.val_toUnitaryIdealWeight,
    RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _
      (isPrimeTo_support_of_isCoprimeTo (Modulus.mem_integralIdealsPrimeTo.mp hz)),
    infiniteSignChar_eq_one hFdeg hFdisc χ (Units.mk0 _ hzF)] at hval
  simp only [Units.val_one, mul_one] at hval
  convert hval

/-- If `IsCoprime d (Ideal.absNorm 𝔣 : ℤ)`, then `(d : 𝓞 F ⧸ 𝔣)` is a unit. -/
theorem isUnit_intCast_of_isCoprime_absNorm {𝔣 : Ideal (𝓞 F)} {d : ℤ}
    (hd : IsCoprime d (Ideal.absNorm 𝔣 : ℤ)) : IsUnit ((d : ℤ) : 𝓞 F ⧸ 𝔣) := by
  obtain ⟨u, v, huv⟩ := hd
  have hnorm0 : ((Ideal.absNorm 𝔣 : ℕ) : 𝓞 F ⧸ 𝔣) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk 𝔣)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem 𝔣)
  have hcast := congrArg (Int.cast : ℤ → 𝓞 F ⧸ 𝔣) huv
  push_cast at hcast; rw [hnorm0, mul_zero, add_zero, mul_comm] at hcast
  exact isUnit_iff_exists_inv.mpr ⟨(u : 𝓞 F ⧸ 𝔣), hcast⟩

/-- Left cancellation for nonzero ideals in the ring of integers of a number field. -/
theorem ideal_mul_cancel {I J₁ J₂ : Ideal (𝓞 F)} (hI : I ≠ ⊥) (h : I * J₁ = I * J₂) :
    J₁ = J₂ := by
  let Iu : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F
    ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  have hF : (Iu : FractionalIdeal (𝓞 F)⁰ F) * (J₁ : FractionalIdeal (𝓞 F)⁰ F) =
      (Iu : FractionalIdeal (𝓞 F)⁰ F) * (J₂ : FractionalIdeal (𝓞 F)⁰ F) := by
    change ((I : FractionalIdeal (𝓞 F)⁰ F) * (J₁ : FractionalIdeal (𝓞 F)⁰ F)) =
      (I : FractionalIdeal (𝓞 F)⁰ F) * (J₂ : FractionalIdeal (𝓞 F)⁰ F)
    rw [← FractionalIdeal.coeIdeal_mul, h, FractionalIdeal.coeIdeal_mul]
  exact FractionalIdeal.coeIdeal_injective (mul_left_cancel₀ Iu.ne_zero hF)

/-! ### Section B: Scaled ideal-ray lattices, level, discriminant, and coset lifts -/

private noncomputable def rayScale (𝔞 : Ideal (𝓞 F)) : ℝ := √(2 / (Ideal.absNorm 𝔞 : ℝ))

private lemma rayScale_pos {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) : 0 < rayScale 𝔞 :=
  Real.sqrt_pos.mpr (div_pos two_pos (Nat.cast_pos.mpr
    (Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero h𝔞))))

private noncomputable def rayFracIdeal (𝔞 𝔣 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  FractionalIdeal.mk0 F ⟨𝔞 * 𝔣, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero h𝔞 h𝔣)⟩

/-- Scaled Euclidean lattice associated to `𝔞 * 𝔣` with scale factor `√(2 / N(𝔞))`. -/
noncomputable def rayLatt (𝔞 𝔣 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥) :
    Submodule ℤ (euclidean.mixedSpace F) :=
  idealRayLattice F (rayFracIdeal 𝔞 𝔣 h𝔞 h𝔣) (rayScale 𝔞)

/-- Defining equality for `rayLatt`. -/
theorem rayLatt_def (𝔞 𝔣 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥) :
    rayLatt 𝔞 𝔣 h𝔞 h𝔣 =
      idealRayLattice F (FractionalIdeal.mk0 F ⟨𝔞 * 𝔣, mem_nonZeroDivisors_of_ne_zero
        (mul_ne_zero h𝔞 h𝔣)⟩) √(2 / (Ideal.absNorm 𝔞 : ℝ)) := (rfl)

/-- Discreteness of `rayLatt 𝔞 𝔣 h𝔞 h𝔣`. -/
theorem discreteTopology_rayLatt {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥) :
    DiscreteTopology (rayLatt 𝔞 𝔣 h𝔞 h𝔣) :=
  discreteTopology_idealRayLattice F _ (rayScale_pos h𝔞).ne'

/-- `rayLatt 𝔞 𝔣 h𝔞 h𝔣` is a full-rank `ℤ`-lattice in `euclidean.mixedSpace F`. -/
theorem isZLattice_rayLatt {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥) :
    let _ : DiscreteTopology (rayLatt 𝔞 𝔣 h𝔞 h𝔣) := discreteTopology_rayLatt h𝔞 h𝔣
    IsZLattice ℝ (rayLatt 𝔞 𝔣 h𝔞 h𝔣) := isZLattice_idealRayLattice F _ (rayScale_pos h𝔞).ne'

/-- Embedded vector `(√(2 / N(𝔞))) • toMixed⁻¹(mixedEmbedding z)` for `z : 𝓞 F`. -/
noncomputable def rayVec (𝔞 : Ideal (𝓞 F)) (z : 𝓞 F) : euclidean.mixedSpace F :=
  (rayScale 𝔞) • (euclidean.toMixed F).symm (mixedEmbedding F (algebraMap (𝓞 F) F z))

/-- Injectivity of `rayVec 𝔞` when `𝔞 ≠ ⊥`. -/
theorem rayVec_injective {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) : Function.Injective (rayVec 𝔞) := by
  intro _ _ h
  exact IsFractionRing.injective (𝓞 F) F (mixedEmbedding_injective F
    ((euclidean.toMixed F).symm.injective
      (smul_right_injective (euclidean.mixedSpace F) (rayScale_pos h𝔞).ne' h)))

/-- Additivity of `rayVec 𝔞`. -/
theorem rayVec_add (𝔞 : Ideal (𝓞 F)) (x y : 𝓞 F) :
    rayVec 𝔞 (x + y) = rayVec 𝔞 x + rayVec 𝔞 y := by
  simp [rayVec, map_add, smul_add]

private lemma rayVec_sub (𝔞 : Ideal (𝓞 F)) (x y : 𝓞 F) :
    rayVec 𝔞 (x - y) = rayVec 𝔞 x - rayVec 𝔞 y := by
  simp [rayVec, map_sub, smul_sub]

private lemma rayVec_zsmul (𝔞 : Ideal (𝓞 F)) (a : ℤ) (x : 𝓞 F) :
    rayVec 𝔞 (a • x) = a • rayVec 𝔞 x := by
  simp only [rayVec, map_zsmul, smul_comm (rayScale 𝔞) a]

private lemma rayVec_nsmul (𝔞 : Ideal (𝓞 F)) (c : ℕ) (x : 𝓞 F) :
    rayVec 𝔞 (c • x) = c • rayVec 𝔞 x := by
  simp only [rayVec, map_nsmul, smul_comm (rayScale 𝔞) c]

/-- Membership criterion for `rayLatt 𝔞 𝔣 h𝔞 h𝔣`. -/
theorem mem_rayLatt_iff {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥)
    {v : euclidean.mixedSpace F} : v ∈ rayLatt 𝔞 𝔣 h𝔞 h𝔣 ↔ ∃ x ∈ 𝔞 * 𝔣, rayVec 𝔞 x = v := by
  classical
  rw [rayLatt_def, mem_idealRayLattice]; constructor
  · rintro ⟨y, hy, hvy⟩
    obtain ⟨x, hx, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp
      (hy : y ∈ ((𝔞 * 𝔣 : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F))
    refine ⟨x, hx, (euclidean.toMixed F).injective ?_⟩
    rw [rayVec, rayScale, map_smul, ContinuousLinearEquiv.apply_symm_apply, hvy]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨algebraMap (𝓞 F) F x, (FractionalIdeal.mem_coeIdeal _).mpr ⟨x, hx, rfl⟩,
      by rw [rayVec, rayScale, map_smul, ContinuousLinearEquiv.apply_symm_apply]⟩

/-- Additive equivalence `(𝔞 * 𝔣 : Ideal (𝓞 F)) ≃+ rayLatt 𝔞 𝔣 h𝔞 h𝔣`. -/
noncomputable def rayLattEquiv {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥) :
    (𝔞 * 𝔣 : Ideal (𝓞 F)) ≃+ rayLatt 𝔞 𝔣 h𝔞 h𝔣 where
  toFun x := ⟨rayVec 𝔞 x.1, (mem_rayLatt_iff h𝔞 h𝔣).mpr ⟨x.1, x.2, rfl⟩⟩
  invFun v := by
    classical
    exact ⟨((mem_rayLatt_iff h𝔞 h𝔣).mp v.2).choose,
      ((mem_rayLatt_iff h𝔞 h𝔣).mp v.2).choose_spec.1⟩
  left_inv x := Subtype.ext <| by
    classical
    exact rayVec_injective h𝔞
      ((mem_rayLatt_iff h𝔞 h𝔣).mp ((mem_rayLatt_iff h𝔞 h𝔣).mpr ⟨x.1, x.2, rfl⟩)).choose_spec.2
  right_inv v := Subtype.ext <| by
    classical
    exact ((mem_rayLatt_iff h𝔞 h𝔣).mp v.2).choose_spec.2
  map_add' x y := Subtype.ext <| rayVec_add 𝔞 x.1 y.1

/-- Application of `rayLattEquiv` sends `x` to `rayVec 𝔞 x.1`. -/
@[simp]
theorem coe_rayLattEquiv {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥)
    (x : (𝔞 * 𝔣 : Ideal (𝓞 F))) :
    ((rayLattEquiv h𝔞 h𝔣 x : rayLatt 𝔞 𝔣 h𝔞 h𝔣) : euclidean.mixedSpace F) = rayVec 𝔞 x.1 := by
  have h : ((rayLattEquiv h𝔞 h𝔣 x : rayLatt 𝔞 𝔣 h𝔞 h𝔣) : euclidean.mixedSpace F) =
      rayVec 𝔞 x.1 := rfl
  exact h

/-- Inverse compatibility of `rayVec` with `rayLattEquiv.symm`. -/
theorem rayVec_symm_rayLattEquiv {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥)
    (v : rayLatt 𝔞 𝔣 h𝔞 h𝔣) :
    rayVec 𝔞 ((rayLattEquiv h𝔞 h𝔣).symm v).1 = (v : euclidean.mixedSpace F) :=
  congrArg Subtype.val ((rayLattEquiv h𝔞 h𝔣).apply_symm_apply v)

private lemma norm_int_dvd_of_mem_ideal {𝔞 : Ideal (𝓞 F)} {x : 𝓞 F} (hx : x ∈ 𝔞) :
    (Ideal.absNorm 𝔞 : ℤ) ∣ Algebra.norm ℤ x := by
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  rw [Ideal.absNorm_span_singleton] at hdvd; exact Int.ofNat_dvd_left.mpr hdvd

/-- Squared norm identity `‖rayVec 𝔞 z‖^2 = 2 * N(z) / N(𝔞)`. -/
theorem rayVec_norm_sq (hFdeg : Module.finrank ℚ F = 2) (hFdisc : NumberField.discr F < 0)
    (𝔞 : Ideal (𝓞 F)) (z : 𝓞 F) :
    ‖rayVec 𝔞 z‖ ^ 2 = 2 * (Algebra.norm ℤ z : ℝ) / (Ideal.absNorm 𝔞 : ℝ) := by
  rw [rayVec, _root_.norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, rayScale,
    Real.sq_sqrt (by positivity), euclidean_norm_sq_symm_mixedEmbedding hFdeg hFdisc,
    ← Algebra.coe_norm_int, Rat.cast_intCast]; ring

private lemma two_mul_inner_mem_ideal_absNorm (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) {𝔞 : Ideal (𝓞 F)} {z y : 𝓞 F} (hz : z ∈ 𝔞) (hy : y ∈ 𝔞) :
    ∃ k : ℤ, 2 * ⟪(euclidean.toMixed F).symm (mixedEmbedding F (algebraMap (𝓞 F) F z)),
      (euclidean.toMixed F).symm (mixedEmbedding F (algebraMap (𝓞 F) F y))⟫ =
      (Ideal.absNorm 𝔞 : ℝ) * k := by
  obtain ⟨m₁, hm₁⟩ := norm_int_dvd_of_mem_ideal hz; obtain ⟨m₂, hm₂⟩ := norm_int_dvd_of_mem_ideal hy
  obtain ⟨m₁₂, hm₁₂⟩ := norm_int_dvd_of_mem_ideal (Ideal.add_mem 𝔞 hz hy)
  refine ⟨m₁₂ - m₁ - m₂, ?_⟩
  have hn (a : 𝓞 F) (m : ℤ) (hm : Algebra.norm ℤ a = (Ideal.absNorm 𝔞 : ℤ) * m) :
      ‖(euclidean.toMixed F).symm (mixedEmbedding F (algebraMap (𝓞 F) F a))‖ ^ 2 =
        (Ideal.absNorm 𝔞 : ℝ) * m := by
    rw [euclidean_norm_sq_symm_mixedEmbedding hFdeg hFdisc, ← Algebra.coe_norm_int,
      Rat.cast_intCast]; exact_mod_cast hm
  have h12 : ‖(euclidean.toMixed F).symm (mixedEmbedding F (algebraMap (𝓞 F) F z)) +
      (euclidean.toMixed F).symm (mixedEmbedding F (algebraMap (𝓞 F) F y))‖ ^ 2 =
      (Ideal.absNorm 𝔞 : ℝ) * m₁₂ := by
    rw [← map_add, ← map_add, ← map_add]; exact hn (z + y) m₁₂ hm₁₂
  have hadd := norm_add_sq_real
    ((euclidean.toMixed F).symm (mixedEmbedding F (algebraMap (𝓞 F) F z)))
    ((euclidean.toMixed F).symm (mixedEmbedding F (algebraMap (𝓞 F) F y)))
  rw [h12, hn z m₁ hm₁, hn y m₂ hm₂] at hadd; push_cast; linarith

/-- `rayLatt 𝔞 𝔣 h𝔞 h𝔣` is an even integral lattice. -/
theorem isEven_rayLatt (hFdeg : Module.finrank ℚ F = 2) (hFdisc : NumberField.discr F < 0)
    {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥) : ZLattice.IsEven (rayLatt 𝔞 𝔣 h𝔞 h𝔣) := by
  rw [ZLattice.isEven_iff]; intro v hv
  obtain ⟨x, hx, rfl⟩ := (mem_rayLatt_iff h𝔞 h𝔣).mp hv
  obtain ⟨m, hm⟩ := norm_int_dvd_of_mem_ideal (Ideal.mul_le_left hx); refine ⟨m, ?_⟩
  rw [rayVec_norm_sq hFdeg hFdisc]
  have ha0 : (Ideal.absNorm 𝔞 : ℝ) ≠ 0 := by exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞)
  have hmR : (Algebra.norm ℤ x : ℝ) = (Ideal.absNorm 𝔞 : ℝ) * (m : ℝ) := by exact_mod_cast hm
  rw [hmR, mul_left_comm, mul_div_cancel_left₀ _ ha0]

private lemma mem_dual_rayLatt_iff {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥)
    {u : euclidean.mixedSpace F} :
    u ∈ ZLattice.dual (rayLatt 𝔞 𝔣 h𝔞 h𝔣) ↔
      ∃ y ∈ FractionalIdeal.dual ℤ ℚ (rayFracIdeal 𝔞 𝔣 h𝔞 h𝔣 : FractionalIdeal (𝓞 F)⁰ F),
        (rayScale 𝔞)⁻¹ • (euclidean.toMixed F).symm
          (traceToEuclidean F (mixedEmbedding F y)) = u := by
  classical
  let I := rayFracIdeal 𝔞 𝔣 h𝔞 h𝔣
  let J0 : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)
  let J : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 J0 ((FractionalIdeal.dual_eq_zero_iff (A := ℤ) (K := ℚ)).not.mpr I.ne_zero)
  have hJ : (J : FractionalIdeal (𝓞 F)⁰ F) = J0 := rfl
  have hdual : ZLattice.dual (rayLatt 𝔞 𝔣 h𝔞 h𝔣) =
      (rayScale 𝔞)⁻¹ • ZLattice.comap ℝ (mixedDual F (idealLattice F I))
        (euclidean.toMixed F).toLinearMap := by
    rw [rayLatt, idealRayLattice_def, ZLattice.dual_smul _ (rayScale_pos h𝔞).ne', comap_mixedDual]
  rw [hdual, Submodule.mem_smul_pointwise_iff_exists]; constructor
  · rintro ⟨z, hz, rfl⟩
    rw [ZLattice.mem_comap, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
      mixedDual_idealLattice hJ, Submodule.mem_map] at hz
    obtain ⟨w, hw, hwz⟩ := hz; obtain ⟨y, hy, rfl⟩ := (mem_idealLattice F J).mp hw
    refine ⟨y, hy, ?_⟩; congr 1; apply (euclidean.toMixed F).injective
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(euclidean.toMixed F).symm (traceToEuclidean F (mixedEmbedding F y)), ?_, rfl⟩
    rw [ZLattice.mem_comap, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.apply_symm_apply, mixedDual_idealLattice hJ, Submodule.mem_map]
    exact ⟨mixedEmbedding F y, (mem_idealLattice F J).mpr ⟨y, hy, rfl⟩, rfl⟩

/-- The level of `rayLatt 𝔞 𝔣 h𝔞 h𝔣` divides `|discr F| * N(𝔣)`. -/
theorem level_rayLatt_dvd (hFdeg : Module.finrank ℚ F = 2) (hFdisc : NumberField.discr F < 0)
    {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥) :
    ZLattice.level (rayLatt 𝔞 𝔣 h𝔞 h𝔣) ∣ (NumberField.discr F).natAbs * Ideal.absNorm 𝔣 := by
  classical
  let _ := discreteTopology_rayLatt h𝔞 h𝔣; let _ := isZLattice_rayLatt h𝔞 h𝔣
  rw [ZLattice.level_dvd_iff]; intro u hu
  obtain ⟨y, hy, rfl⟩ := (mem_dual_rayLatt_iff h𝔞 h𝔣).mp hu; let I := rayFracIdeal 𝔞 𝔣 h𝔞 h𝔣
  have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ y * (I : FractionalIdeal (𝓞 F)⁰ F) *
      (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
    rw [coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (B := 𝓞 F) (L := F)]
    rw [FractionalIdeal.dual_eq_mul_inv] at hy
    calc FractionalIdeal.spanSingleton (𝓞 F)⁰ y * (I : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹
        ≤ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
            (I : FractionalIdeal (𝓞 F)⁰ F)⁻¹) * (I : FractionalIdeal (𝓞 F)⁰ F) *
            (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
          gcongr; exact FractionalIdeal.spanSingleton_le_iff_mem.mpr hy
      _ = (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
            (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) *
            ((I : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (I : FractionalIdeal (𝓞 F)⁰ F)) := by ring
      _ = 1 := by
          rw [mul_inv_cancel₀ ((FractionalIdeal.dual_eq_zero_iff (A := ℤ) (K := ℚ)).not.mpr
            one_ne_zero), inv_mul_cancel₀ I.ne_zero, one_mul]
  obtain ⟨K₀, hK₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  have hnorm_eq : (Ideal.absNorm K₀ : ℚ) = Algebra.norm ℚ y * (Ideal.absNorm 𝔞 : ℚ) *
      (Ideal.absNorm 𝔣 : ℚ) * ((NumberField.discr F).natAbs : ℚ) := by
    have h := congrArg FractionalIdeal.absNorm hK₀
    have hIcoe : (I : FractionalIdeal (𝓞 F)⁰ F) =
        ((𝔞 * 𝔣 : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := rfl
    rw [FractionalIdeal.coeIdeal_absNorm, map_mul, map_mul,
      FractionalIdeal.absNorm_span_singleton (𝓞 F), hIcoe, FractionalIdeal.coeIdeal_absNorm,
      map_mul Ideal.absNorm, FractionalIdeal.coeIdeal_absNorm,
      NumberField.absNorm_differentIdeal (K := F),
      abs_of_nonneg (algebraNorm_nonneg_of_imagQuad hFdeg hFdisc y)] at h
    push_cast at h; linear_combination h
  refine ⟨(Ideal.absNorm K₀ : ℤ), ?_⟩
  rw [_root_.norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, rayScale,
    Real.sq_sqrt (by positivity), inv_div, euclidean_norm_sq_symm_traceToEuclidean hFdeg hFdisc]
  have hnorm_R : (Ideal.absNorm K₀ : ℝ) = (Algebra.norm ℚ y : ℝ) * (Ideal.absNorm 𝔞 : ℝ) *
      (Ideal.absNorm 𝔣 : ℝ) * ((NumberField.discr F).natAbs : ℝ) := by exact_mod_cast hnorm_eq
  push_cast; rw [hnorm_R]; ring

/-- Covolume formula `covolume (rayLatt 𝔞 𝔣) = N(𝔣) * √|discr F|`. -/
theorem covolume_rayLatt (hFdeg : Module.finrank ℚ F = 2) (hFdisc : NumberField.discr F < 0)
    {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥) : ZLattice.covolume (rayLatt 𝔞 𝔣 h𝔞 h𝔣) =
      (Ideal.absNorm 𝔣 : ℝ) * √((NumberField.discr F).natAbs : ℝ) := by
  classical
  let _ := discreteTopology_rayLatt h𝔞 h𝔣; let _ := isZLattice_rayLatt h𝔞 h𝔣
  let M := ZLattice.comap ℝ (idealLattice F (rayFracIdeal 𝔞 𝔣 h𝔞 h𝔣))
    (euclidean.toMixed F).toLinearMap
  have _ : DiscreteTopology M := inferInstance; have _ : IsZLattice ℝ M := inferInstance
  rw [show rayLatt 𝔞 𝔣 h𝔞 h𝔣 = rayScale 𝔞 • M from by rw [rayLatt, idealRayLattice_def],
    ZLattice.covolume_smul M MeasureTheory.volume,
    ZLattice.covolume_comap _ _ _ (euclidean.volumePreserving_toMixed F),
    NumberField.mixedEmbedding.covolume_idealLattice, euclidean.finrank, hFdeg,
    nrComplexPlaces_eq_one_of_discr_lt_zero hFdisc (by omega), abs_of_pos (rayScale_pos h𝔞),
    rayScale, Real.sq_sqrt (by positivity), pow_one,
    show (rayFracIdeal 𝔞 𝔣 h𝔞 h𝔣 : FractionalIdeal (𝓞 F)⁰ F) =
      ((𝔞 * 𝔣 : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) from rfl,
    FractionalIdeal.coeIdeal_absNorm, map_mul Ideal.absNorm]
  have ha0 : (Ideal.absNorm 𝔞 : ℝ) ≠ 0 := by exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞)
  have habs : |(NumberField.discr F : ℝ)| = ((NumberField.discr F).natAbs : ℝ) := by
    rw [abs_of_neg (by exact_mod_cast hFdisc), ← Int.cast_neg,
      ← Int.ofNat_natAbs_of_nonpos hFdisc.le, Int.cast_natCast]
  rw [Rat.cast_natCast, Nat.cast_mul, habs]; field_simp [ha0]

/-- Signed discriminant formula `signedDiscr (rayLatt 𝔞 𝔣) = discr F * N(𝔣)^2`. -/
theorem signedDiscr_rayLatt (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥) :
    ZLattice.signedDiscr (rayLatt 𝔞 𝔣 h𝔞 h𝔣) = NumberField.discr F * (Ideal.absNorm 𝔣 : ℤ) ^ 2 := by
  classical
  let _ := discreteTopology_rayLatt h𝔞 h𝔣; let _ := isZLattice_rayLatt h𝔞 h𝔣
  have hcast := (isEven_rayLatt hFdeg hFdisc h𝔞 h𝔣).isIntegral.signedDiscr_cast
  rw [ZLattice.det_def, covolume_rayLatt hFdeg hFdisc h𝔞 h𝔣, euclidean.finrank, hFdeg] at hcast
  have hdiscR : ((NumberField.discr F : ℤ) : ℝ) = -((NumberField.discr F).natAbs : ℝ) := by
    exact_mod_cast (by linarith [Int.ofNat_natAbs_of_nonpos hFdisc.le] :
      NumberField.discr F = -((NumberField.discr F).natAbs : ℤ))
  have hsq : (√((NumberField.discr F).natAbs : ℝ)) ^ 2 = ((NumberField.discr F).natAbs : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  apply Int.cast_injective (α := ℝ); rw [hcast]
  simp only [Nat.reduceDiv, pow_one, mul_pow, hsq, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [hdiscR]; ring

omit [NumberField F] in
private lemma exists_mem_ideal_mk_eq {𝔞 𝔣 : Ideal (𝓞 F)} (hcop : 𝔞 ⊔ 𝔣 = ⊤) (q : 𝓞 F ⧸ 𝔣) :
    ∃ a : 𝓞 F, a ∈ 𝔞 ∧ Ideal.Quotient.mk 𝔣 a = q := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hcop ▸ Submodule.mem_top : (1 : 𝓞 F) ∈ 𝔞 ⊔ 𝔣)
  refine ⟨r * u, Ideal.mul_mem_left 𝔞 r hu, Ideal.Quotient.eq.mpr ?_⟩
  rw [show r * u - r = -(r * v) by linear_combination r * huv]
  exact Submodule.neg_mem _ (Ideal.mul_mem_left 𝔣 r hv)

/-- Chosen representative in `𝔞` mapping to `q : 𝓞 F ⧸ 𝔣` when `𝔞 ⊔ 𝔣 = ⊤`. -/
noncomputable def cosetLiftElem {𝔞 𝔣 : Ideal (𝓞 F)} (hcop : 𝔞 ⊔ 𝔣 = ⊤)
    (q : 𝓞 F ⧸ 𝔣) : 𝓞 F := (exists_mem_ideal_mk_eq hcop q).choose

omit [NumberField F] in
/-- `cosetLiftElem hcop q` lies in `𝔞`. -/
theorem cosetLiftElem_mem {𝔞 𝔣 : Ideal (𝓞 F)} (hcop : 𝔞 ⊔ 𝔣 = ⊤) (q : 𝓞 F ⧸ 𝔣) :
    cosetLiftElem hcop q ∈ 𝔞 := (exists_mem_ideal_mk_eq hcop q).choose_spec.1

omit [NumberField F] in
/-- `cosetLiftElem hcop q` reduces to `q` modulo `𝔣`. -/
@[simp]
theorem cosetLiftElem_mk {𝔞 𝔣 : Ideal (𝓞 F)} (hcop : 𝔞 ⊔ 𝔣 = ⊤) (q : 𝓞 F ⧸ 𝔣) :
    Ideal.Quotient.mk 𝔣 (cosetLiftElem hcop q) = q := (exists_mem_ideal_mk_eq hcop q).choose_spec.2

/-- Embedded coset representative vector `rayVec 𝔞 (cosetLiftElem hcop q)`. -/
noncomputable abbrev cosetLiftVec {𝔞 𝔣 : Ideal (𝓞 F)} (hcop : 𝔞 ⊔ 𝔣 = ⊤)
    (q : 𝓞 F ⧸ 𝔣) : euclidean.mixedSpace F := rayVec 𝔞 (cosetLiftElem hcop q)

/-- Defining formula for `cosetLiftVec`. -/
theorem cosetLiftVec_def {𝔞 𝔣 : Ideal (𝓞 F)} (hcop : 𝔞 ⊔ 𝔣 = ⊤)
    (q : 𝓞 F ⧸ 𝔣) : cosetLiftVec hcop q = rayVec 𝔞 (cosetLiftElem hcop q) := (rfl)

/-- Every `cosetLiftVec hcop q` lies in the dual lattice of `rayLatt 𝔞 𝔣`. -/
theorem cosetLiftVec_mem_dual (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥)
    (hcop : 𝔞 ⊔ 𝔣 = ⊤) (q : 𝓞 F ⧸ 𝔣) : cosetLiftVec hcop q ∈ ZLattice.dual (rayLatt 𝔞 𝔣 h𝔞 h𝔣) := by
  classical
  rw [ZLattice.mem_dual]; intro v hv; obtain ⟨y, hy, rfl⟩ := (mem_rayLatt_iff h𝔞 h𝔣).mp hv
  obtain ⟨k, hk⟩ := two_mul_inner_mem_ideal_absNorm hFdeg hFdisc
    (cosetLiftElem_mem hcop q) (Ideal.mul_le_left hy)
  refine ⟨k, ?_⟩
  have ha0 : (Ideal.absNorm 𝔞 : ℝ) ≠ 0 := by exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞)
  rw [cosetLiftVec, rayVec, rayVec, inner_smul_left, inner_smul_right, conj_trivial]
  calc rayScale 𝔞 * (rayScale 𝔞 * ⟪_, _⟫) = (rayScale 𝔞 ^ 2 / 2) * (2 * ⟪_, _⟫) := by ring
    _ = (k : ℝ) := by rw [rayScale, Real.sq_sqrt (by positivity), hk]; field_simp [ha0]

/-- `‖cosetLiftVec hcop q‖^2` is an even integer. -/
theorem cosetLiftVec_norm_sq_even (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (hcop : 𝔞 ⊔ 𝔣 = ⊤)
    (q : 𝓞 F ⧸ 𝔣) : ∃ m : ℤ, ‖cosetLiftVec hcop q‖ ^ 2 = 2 * m := by
  obtain ⟨m, hm⟩ := norm_int_dvd_of_mem_ideal (cosetLiftElem_mem hcop q); refine ⟨m, ?_⟩
  dsimp only [cosetLiftVec]; rw [rayVec_norm_sq hFdeg hFdisc]
  have ha0 : (Ideal.absNorm 𝔞 : ℝ) ≠ 0 := by exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞)
  have hmR : (Algebra.norm ℤ (cosetLiftElem hcop q) : ℝ) = (Ideal.absNorm 𝔞 : ℝ) * (m : ℝ) := by
    exact_mod_cast hm
  rw [hmR, mul_left_comm, mul_div_cancel_left₀ _ ha0]

/-- `cosetLiftVec hcop q` lies in `rayLatt 𝔞 𝔣` iff `q = 0`. -/
theorem cosetLiftVec_mem_rayLatt_iff {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥)
    (hcop : 𝔞 ⊔ 𝔣 = ⊤) (q : 𝓞 F ⧸ 𝔣) : cosetLiftVec hcop q ∈ rayLatt 𝔞 𝔣 h𝔞 h𝔣 ↔ q = 0 := by
  rw [mem_rayLatt_iff h𝔞 h𝔣]; constructor
  · rintro ⟨x, hx, hEq⟩; rw [← cosetLiftElem_mk hcop q, ← rayVec_injective h𝔞 hEq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_right hx)
  · rintro rfl; refine ⟨cosetLiftElem hcop 0, ?_, rfl⟩
    rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hcop)]
    exact ⟨cosetLiftElem_mem hcop 0, Ideal.Quotient.eq_zero_iff_mem.mp (cosetLiftElem_mk hcop 0)⟩

/-- Scaling compatibility modulo `rayLatt 𝔞 𝔣` for `cosetLiftVec`. -/
theorem intCast_smul_cosetLiftVec_sub_mem {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥)
    (hcop : 𝔞 ⊔ 𝔣 = ⊤) (a : ℤ) (q : 𝓞 F ⧸ 𝔣) :
    a • cosetLiftVec hcop q - cosetLiftVec hcop ((a : 𝓞 F ⧸ 𝔣) * q) ∈ rayLatt 𝔞 𝔣 h𝔞 h𝔣 := by
  rw [mem_rayLatt_iff h𝔞 h𝔣]
  refine ⟨(a : 𝓞 F) * cosetLiftElem hcop q - cosetLiftElem hcop ((a : 𝓞 F ⧸ 𝔣) * q), ?_, ?_⟩
  · rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hcop)]
    refine ⟨Submodule.sub_mem _ (Ideal.mul_mem_left 𝔞 _ (cosetLiftElem_mem hcop q))
      (cosetLiftElem_mem hcop _), ?_⟩
    change (a : 𝓞 F) * cosetLiftElem hcop q - cosetLiftElem hcop ((a : 𝓞 F ⧸ 𝔣) * q) ∈ 𝔣
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_intCast,
      cosetLiftElem_mk, cosetLiftElem_mk, sub_self]
  · rw [← zsmul_eq_mul, cosetLiftVec, rayVec_sub, rayVec_zsmul]

/-! ### Section C: Class-group representatives and twisted ideal-coset exponential sums -/

/-- Chosen integral ideal representative coprime to `ψ.conductor` in ideal class `C⁻¹`. -/
noncomputable def rayRep (ψ : PrimitiveRayClassCharacter F) (C : ClassGroup (𝓞 F)) :
    integralIdealsPrimeTo ψ.conductor :=
  rayClassIdealRep ψ.conductor (oneEquivClassGroup.symm C)

/-- Defining equality for `rayRep`. -/
theorem rayRep_def (ψ : PrimitiveRayClassCharacter F) (C : ClassGroup (𝓞 F)) :
    rayRep ψ C = rayClassIdealRep ψ.conductor (oneEquivClassGroup.symm C) := by
  rw [rayRep]

/-- `rayRep ψ C` is nonzero as an ideal. -/
theorem rayRep_ne_bot (ψ : PrimitiveRayClassCharacter F) (C : ClassGroup (𝓞 F)) :
    (rayRep ψ C : Ideal (𝓞 F)) ≠ ⊥ :=
  (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp (rayRep ψ C).2)).1

/-- `rayRep ψ C` is coprime to `ψ.conductor.finitePart`. -/
theorem rayRep_sup_eq_top (ψ : PrimitiveRayClassCharacter F) (C : ClassGroup (𝓞 F)) :
    (rayRep ψ C : Ideal (𝓞 F)) ⊔ ψ.conductor.finitePart = ⊤ :=
  (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp (rayRep ψ C).2)).2

/-- `ClassGroup.mk0` of `rayRep ψ C` equals `C⁻¹`. -/
theorem classGroup_mk0_rayRep (ψ : PrimitiveRayClassCharacter F) (C : ClassGroup (𝓞 F)) :
    ClassGroup.mk0
        ⟨(rayRep ψ C : Ideal (𝓞 F)), mem_nonZeroDivisors_of_ne_zero (rayRep_ne_bot ψ C)⟩ =
      C⁻¹ := by
  have hfrac : TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F (Modulus.one F).support
      (integralIdealsPrimeToInclusion (Modulus.one_dvd ψ.conductor) (rayRep ψ C)) =
      FractionalIdeal.mk0 F ⟨(rayRep ψ C : Ideal (𝓞 F)),
        mem_nonZeroDivisors_of_ne_zero (rayRep_ne_bot ψ C)⟩ :=
    Units.ext ((TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom (K := F)
      (Modulus.one F).support
      (integralIdealsPrimeToInclusion (Modulus.one_dvd ψ.conductor) (rayRep ψ C))).trans
      (congrArg ((↑) : Ideal (𝓞 F) → FractionalIdeal (𝓞 F)⁰ F)
        (coe_integralIdealsPrimeToInclusion (Modulus.one_dvd ψ.conductor) (rayRep ψ C))))
  have h := congrArg oneEquivClassGroup
    (rayClassIdealRep_spec ψ.conductor (oneEquivClassGroup.symm C))
  rw [map_inv, MulEquiv.apply_symm_apply] at h
  dsimp only [rayRep] at hfrac ⊢
  rw [← h, idealClass_apply, oneEquivClassGroup_rayClassMk, hfrac, ClassGroup.mk_mk0]

/-- Scaled ideal-ray lattice attached to the class representative `rayRep ψ C`. -/
noncomputable abbrev rayLattC (ψ : PrimitiveRayClassCharacter F)
    (C : ClassGroup (𝓞 F)) : Submodule ℤ (euclidean.mixedSpace F) :=
  rayLatt (rayRep ψ C : Ideal (𝓞 F)) ψ.conductor.finitePart
    (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot

private def raySetoid (c : ℕ) (𝔞 𝔣 : Ideal (𝓞 F)) : Setoid ↥𝔞 where
  r z₁ z₂ := z₁.1 - z₂.1 ∈ Ideal.span {(c : 𝓞 F)} * 𝔞 * 𝔣
  iseqv :=
    { refl := fun z => by simp
      symm := fun {z₁ z₂} h => by
        rw [show z₂.1 - z₁.1 = -(z₁.1 - z₂.1) by ring]; exact Submodule.neg_mem _ h
      trans := fun {z₁ z₂ z₃} h₁ h₂ => by
        rw [show z₁.1 - z₃.1 = (z₁.1 - z₂.1) + (z₂.1 - z₃.1) by ring]
        exact Submodule.add_mem _ h₁ h₂ }

private abbrev rayQuot (c : ℕ) (𝔞 𝔣 : Ideal (𝓞 F)) := Quotient (raySetoid c 𝔞 𝔣)

private def rayQuotMk (c : ℕ) {𝔞 𝔣 : Ideal (𝓞 F)} (z : 𝓞 F) (hz : z ∈ 𝔞) : rayQuot c 𝔞 𝔣 :=
  Quotient.mk (raySetoid c 𝔞 𝔣) ⟨z, hz⟩

omit [NumberField F] in
private lemma rayQuotMk_eq_iff (c : ℕ) {𝔞 𝔣 : Ideal (𝓞 F)} {z₁ z₂ : 𝓞 F}
    (hz₁ : z₁ ∈ 𝔞) (hz₂ : z₂ ∈ 𝔞) :
    rayQuotMk c (𝔣 := 𝔣) z₁ hz₁ = rayQuotMk c (𝔣 := 𝔣) z₂ hz₂ ↔
      z₁ - z₂ ∈ Ideal.span {(c : 𝓞 F)} * 𝔞 * 𝔣 := Quotient.eq (r := raySetoid c 𝔞 𝔣)

private lemma rayQuot_finite {c : ℕ} (hc : c ≠ 0) {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥)
    (h𝔣 : 𝔣 ≠ ⊥) : Finite (rayQuot c 𝔞 𝔣) := by
  let B := Ideal.span {(c : 𝓞 F)} * 𝔞 * 𝔣
  have hBne : B ≠ ⊥ := mul_ne_zero (mul_ne_zero
    (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hc)) h𝔞) h𝔣
  let _ : Finite (𝓞 F ⧸ B) := Ideal.finiteQuotientOfFreeOfNeBot B hBne
  refine Finite.of_injective
    (Quotient.lift (fun z : ↥𝔞 => Ideal.Quotient.mk B z.1) fun _ _ h => Ideal.Quotient.eq.mpr h) ?_
  intro q₁ q₂ h; induction q₁ using Quotient.inductionOn with | _ z₁ =>
  induction q₂ using Quotient.inductionOn with | _ z₂ =>
  exact (rayQuotMk_eq_iff c z₁.2 z₂.2).mpr (Ideal.Quotient.eq.mp h)

private lemma norm_int_sub_mem_mul_absNorm (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) {𝔞 : Ideal (𝓞 F)} {c : ℕ} {z₁ z₂ : 𝓞 F} (hz₁ : z₁ ∈ 𝔞)
    (hsub : z₁ - z₂ ∈ Ideal.span {(c : 𝓞 F)} * 𝔞) :
    ((c : ℤ) * Ideal.absNorm 𝔞) ∣ (Algebra.norm ℤ z₁ - Algebra.norm ℤ z₂) := by
  classical
  obtain ⟨t, ht, htz⟩ := Ideal.mem_span_singleton_mul.mp hsub
  have hz₂ : z₂ ∈ 𝔞 := by
    rw [show z₂ = z₁ - (z₁ - z₂) by ring]; exact Submodule.sub_mem _ hz₁ (Ideal.mul_le_right hsub)
  have h₁₂ : z₁ = z₂ + (c : 𝓞 F) * t := by linear_combination -htz
  obtain ⟨k₁, hk₁⟩ := norm_int_dvd_of_mem_ideal ht
  obtain ⟨k, hk⟩ := two_mul_inner_mem_ideal_absNorm hFdeg hFdisc hz₂ ht
  set u := (euclidean.toMixed F).symm (mixedEmbedding F (algebraMap (𝓞 F) F z₂))
  set w := (euclidean.toMixed F).symm (mixedEmbedding F (algebraMap (𝓞 F) F t))
  have hnorm (a : 𝓞 F) :
      ‖(euclidean.toMixed F).symm (mixedEmbedding F (algebraMap (𝓞 F) F a))‖ ^ 2 =
        (Algebra.norm ℤ a : ℝ) := by
    rw [euclidean_norm_sq_symm_mixedEmbedding hFdeg hFdisc, ← Algebra.coe_norm_int,
      Rat.cast_intCast]
  have hsmul : (euclidean.toMixed F).symm (mixedEmbedding F (algebraMap (𝓞 F) F ((c : 𝓞 F) * t))) =
      (c : ℝ) • w := by
    rw [map_mul, map_natCast, ← nsmul_eq_mul, map_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]
  have hnz₁ : (Algebra.norm ℤ z₁ : ℝ) = ‖u + (c : ℝ) • w‖ ^ 2 := by
    rw [h₁₂, ← hnorm]; dsimp only [u]; rw [map_add, map_add, map_add, hsmul]
  refine ⟨k + (c : ℤ) * k₁, Int.cast_injective (α := ℝ) ?_⟩; push_cast
  rw [hnz₁, norm_add_sq_real, _root_.norm_smul, Real.norm_natCast, mul_pow, inner_smul_right,
    show ‖u‖ ^ 2 = (Algebra.norm ℤ z₂ : ℝ) from hnorm z₂,
    show ‖w‖ ^ 2 = (Algebra.norm ℤ t : ℝ) from hnorm t,
    show (Algebra.norm ℤ t : ℝ) = Ideal.absNorm 𝔞 * k₁ by exact_mod_cast hk₁]
  linear_combination (c : ℝ) * hk

private noncomputable def cosetIdealSumTerm (ψ : PrimitiveRayClassCharacter F) (a : ℤ) (c : ℕ)
    (𝔞 : Ideal (𝓞 F)) (z : 𝔞) : ℂ :=
  finiteMulChar ψ.character (Ideal.Quotient.mk ψ.conductor.finitePart z.1) *
    cexp (2 * π * I *
      (((a : ℝ) * (Algebra.norm ℤ z.1 : ℝ) / ((c : ℝ) * (Ideal.absNorm 𝔞 : ℝ))) : ℂ))

private lemma cosetIdealSumTerm_congr (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F) (a : ℤ) {c : ℕ}
    (hc : c ≠ 0) {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) {z₁ z₂ : 𝔞}
    (h : (raySetoid c 𝔞 ψ.conductor.finitePart).r z₁ z₂) :
    cosetIdealSumTerm ψ a c 𝔞 z₁ = cosetIdealSumTerm ψ a c 𝔞 z₂ := by
  classical
  have hmem : z₁.1 - z₂.1 ∈ Ideal.span {(c : 𝓞 F)} * 𝔞 * ψ.conductor.finitePart := h
  have hmod : Ideal.Quotient.mk ψ.conductor.finitePart z₁.1 =
      Ideal.Quotient.mk ψ.conductor.finitePart z₂.1 :=
    Ideal.Quotient.eq.mpr (Ideal.mul_le_right hmem)
  obtain ⟨k, hk⟩ := norm_int_sub_mem_mul_absNorm hFdeg hFdisc z₁.2 (Ideal.mul_le_left hmem)
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have ha0 : (Ideal.absNorm 𝔞 : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞)
  have hkC : (Algebra.norm ℤ z₁.1 : ℂ) = (Algebra.norm ℤ z₂.1 : ℂ) +
      ((c : ℂ) * Ideal.absNorm 𝔞) * (k : ℂ) := by
    exact_mod_cast (by linear_combination hk :
      Algebra.norm ℤ z₁.1 = Algebra.norm ℤ z₂.1 + ((c : ℤ) * Ideal.absNorm 𝔞) * k)
  simp only [cosetIdealSumTerm, hmod]; congr 1
  rw [show 2 * π * I * (((a : ℝ) * (Algebra.norm ℤ z₁.1 : ℝ) /
      ((c : ℝ) * (Ideal.absNorm 𝔞 : ℝ))) : ℂ) =
    2 * π * I * (((a : ℝ) * (Algebra.norm ℤ z₂.1 : ℝ) /
      ((c : ℝ) * (Ideal.absNorm 𝔞 : ℝ))) : ℂ) + ((a * k : ℤ) : ℂ) * (2 * π * I) by
    push_cast; rw [hkC]; field_simp]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Finite character-twisted ideal-coset exponential sum over `𝔞 ⧸ (c) * 𝔞 * 𝔣`. -/
noncomputable def cosetIdealSum (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F) (a : ℤ) {c : ℕ}
    (hc : c ≠ 0) {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) : ℂ := by
  classical
  let _ := rayQuot_finite hc h𝔞 ψ.conductor.finitePart_ne_bot
  let _ : Fintype (rayQuot c 𝔞 ψ.conductor.finitePart) := Fintype.ofFinite _
  exact ∑ q : rayQuot c 𝔞 ψ.conductor.finitePart,
    Quotient.liftOn q (cosetIdealSumTerm ψ a c 𝔞) fun _ _ h =>
      cosetIdealSumTerm_congr hFdeg hFdisc ψ a hc h𝔞 h

private lemma cosetIdealSum_congr_ideal (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F) (a : ℤ) {c : ℕ}
    (hc : c ≠ 0) {𝔞₁ 𝔞₂ : Ideal (𝓞 F)} (h₁ : 𝔞₁ ≠ ⊥) (h₂ : 𝔞₂ ≠ ⊥) (h : 𝔞₁ = 𝔞₂) :
    cosetIdealSum hFdeg hFdisc ψ a hc h₁ = cosetIdealSum hFdeg hFdisc ψ a hc h₂ := by
  subst h; rfl

private noncomputable def divSpan {x : 𝓞 F} {𝔞 : Ideal (𝓞 F)}
    (w : ↥(Ideal.span {x} * 𝔞)) : ↥𝔞 := by
  classical
  exact ⟨(Ideal.mem_span_singleton_mul.mp w.2).choose,
    (Ideal.mem_span_singleton_mul.mp w.2).choose_spec.1⟩

omit [NumberField F] in
private lemma mul_divSpan {x : 𝓞 F} {𝔞 : Ideal (𝓞 F)} (w : ↥(Ideal.span {x} * 𝔞)) :
    x * (divSpan w).1 = w.1 := by
  classical
  exact (Ideal.mem_span_singleton_mul.mp w.2).choose_spec.2

private noncomputable def equivSpanMul {c : ℕ} {x : 𝓞 F} (hx : x ≠ 0) (𝔞 𝔣 : Ideal (𝓞 F)) :
    rayQuot c 𝔞 𝔣 ≃ rayQuot c (Ideal.span {x} * 𝔞) 𝔣 where
  toFun := Quotient.map (fun z => ⟨x * z.1, Ideal.mul_mem_mul (Ideal.subset_span rfl) z.2⟩)
    fun z₁ z₂ (h : z₁.1 - z₂.1 ∈ Ideal.span {(c : 𝓞 F)} * 𝔞 * 𝔣) => by
      change x * z₁.1 - x * z₂.1 ∈ Ideal.span {(c : 𝓞 F)} * (Ideal.span {x} * 𝔞) * 𝔣
      rw [← mul_sub, mul_left_comm (Ideal.span {(c : 𝓞 F)}) (Ideal.span {x}) 𝔞, mul_assoc]
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl) h
  invFun := Quotient.lift (fun w => rayQuotMk c (divSpan w).1 (divSpan w).2) fun w₁ w₂
      (h : w₁.1 - w₂.1 ∈ Ideal.span {(c : 𝓞 F)} * (Ideal.span {x} * 𝔞) * 𝔣) => by
    rw [rayQuotMk_eq_iff]
    have hdiff : x * ((divSpan w₁).1 - (divSpan w₂).1) ∈
        Ideal.span {x} * (Ideal.span {(c : 𝓞 F)} * 𝔞 * 𝔣) := by
      rw [mul_sub, mul_divSpan, mul_divSpan]
      rwa [mul_left_comm (Ideal.span {(c : 𝓞 F)}) (Ideal.span {x}) 𝔞, mul_assoc] at h
    obtain ⟨u, hu, hu_eq⟩ := Ideal.mem_span_singleton_mul.mp hdiff
    exact mul_left_cancel₀ hx hu_eq ▸ hu
  left_inv q := by
    induction q using Quotient.inductionOn with | _ z =>
    change rayQuotMk c (divSpan ⟨x * z.1, _⟩).1 _ = rayQuotMk c z.1 z.2
    rw [rayQuotMk_eq_iff, show (divSpan ⟨x * z.1, _⟩).1 = z.1 from
      mul_left_cancel₀ hx (mul_divSpan ⟨x * z.1, _⟩), sub_self]; exact Submodule.zero_mem _
  right_inv q := by
    induction q using Quotient.inductionOn with | _ w =>
    change rayQuotMk c (x * (divSpan w).1) _ = rayQuotMk c w.1 w.2
    rw [rayQuotMk_eq_iff, mul_divSpan, sub_self]; exact Submodule.zero_mem _

private lemma cosetIdealSum_span_mul (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F) (a : ℤ) {c : ℕ}
    (hc : c ≠ 0) {x : 𝓞 F} (hx : x ≠ 0) {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) :
    cosetIdealSum hFdeg hFdisc ψ a hc (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hx) h𝔞) =
      finiteMulChar ψ.character (Ideal.Quotient.mk ψ.conductor.finitePart x) *
        cosetIdealSum hFdeg hFdisc ψ a hc h𝔞 := by
  classical
  let 𝔣 := ψ.conductor.finitePart; let e := equivSpanMul (c := c) hx 𝔞 𝔣
  let _ := rayQuot_finite hc h𝔞 ψ.conductor.finitePart_ne_bot
  let _ := rayQuot_finite hc (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hx) h𝔞)
    ψ.conductor.finitePart_ne_bot
  let _ : Fintype (rayQuot c 𝔞 𝔣) := Fintype.ofFinite _
  let _ : Fintype (rayQuot c (Ideal.span {x} * 𝔞) 𝔣) := Fintype.ofFinite _
  have hnxpos : 0 < Algebra.norm ℤ x := by
    have hne0 : algebraMap (𝓞 F) F x ≠ 0 := fun h =>
      hx (IsFractionRing.injective (𝓞 F) F (by simpa using h))
    have h0 : Algebra.norm ℤ x ≠ 0 := fun h0 => by
      have := congrArg ((↑) : ℤ → ℝ) h0
      rw [← Rat.cast_intCast, Algebra.coe_norm_int,
        ← euclidean_norm_sq_symm_mixedEmbedding hFdeg hFdisc] at this
      simp only [Int.cast_zero, sq_eq_zero_iff] at this
      exact hne0 (mixedEmbedding_injective F (by simpa using this))
    exact lt_of_le_of_ne (algebraNorm_nonneg_int hFdeg hFdisc x) h0.symm
  rw [cosetIdealSum, cosetIdealSum, Finset.mul_sum]
  symm; convert Fintype.sum_equiv e _ _ fun q => ?_
  have hnorm_ab : Ideal.absNorm (Ideal.span {x} * 𝔞) =
      (Algebra.norm ℤ x).natAbs * Ideal.absNorm 𝔞 := by
    rw [map_mul Ideal.absNorm, Ideal.absNorm_span_singleton]
  have hnxR : ((Algebra.norm ℤ x).natAbs : ℝ) = (Algebra.norm ℤ x : ℝ) :=
    congrArg Int.cast (Int.natAbs_of_nonneg hnxpos.le)
  induction q using Quotient.inductionOn with | _ z =>
  change finiteMulChar ψ.character (Ideal.Quotient.mk 𝔣 x) *
      cosetIdealSumTerm ψ a c 𝔞 z =
    cosetIdealSumTerm ψ a c (Ideal.span {x} * 𝔞) ⟨x * z.1, _⟩
  have hnx0 : (Algebra.norm ℤ x : ℝ) ≠ 0 := by exact_mod_cast hnxpos.ne'
  have ha0 : (Ideal.absNorm 𝔞 : ℝ) ≠ 0 := by exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞)
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hre : (a : ℝ) * (Algebra.norm ℤ (x * z.1) : ℝ) /
      ((c : ℝ) * (Ideal.absNorm (Ideal.span {x} * 𝔞) : ℝ)) =
      (a : ℝ) * (Algebra.norm ℤ z.1 : ℝ) / ((c : ℝ) * (Ideal.absNorm 𝔞 : ℝ)) := by
    rw [map_mul (Algebra.norm ℤ), hnorm_ab, Int.cast_mul, Nat.cast_mul, hnxR]
    field_simp [hc0, ha0, hnx0]
  have hreC := congrArg Complex.ofReal hre
  dsimp only [𝔣]
  simp only [cosetIdealSumTerm, map_mul (Ideal.Quotient.mk ψ.conductor.finitePart),
    map_mul (finiteMulChar ψ.character), mul_assoc]
  push_cast at hreC ⊢
  rw [hreC]

private lemma inv_onIdeals_mul_cosetIdealSum_span (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F) (a : ℤ) {c : ℕ}
    (hc : c ≠ 0) (z : 𝓞 F) (hz0 : z ≠ 0) (hz : Ideal.span {z} ∈ integralIdealsPrimeTo ψ.conductor)
    (𝔠 : integralIdealsPrimeTo ψ.conductor) (h𝔠 : (𝔠 : Ideal (𝓞 F)) ≠ ⊥) :
    ((ψ.character.onIdeals (⟨Ideal.span {z}, hz⟩ * 𝔠) : ℂˣ) : ℂ)⁻¹ *
      cosetIdealSum hFdeg hFdisc ψ a hc (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hz0) h𝔠) =
    ((ψ.character.onIdeals 𝔠 : ℂˣ) : ℂ)⁻¹ * cosetIdealSum hFdeg hFdisc ψ a hc h𝔠 := by
  rw [map_mul ψ.character.onIdeals, Units.val_mul, mul_inv,
    cosetIdealSum_span_mul hFdeg hFdisc ψ a hc hz0 h𝔠,
    ← onIdeals_span_singleton hFdeg hFdisc ψ.character hz0 hz,
    mul_assoc, mul_left_comm (((ψ.character.onIdeals 𝔠 : ℂˣ) : ℂ)⁻¹),
    ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]

private lemma inv_onIdeals_mul_cosetIdealSum_eq_of_mk0_eq (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F) (a : ℤ) {c : ℕ}
    (hc : c ≠ 0) {𝔞 𝔟 : integralIdealsPrimeTo ψ.conductor}
    (h𝔞 : (𝔞 : Ideal (𝓞 F)) ≠ ⊥) (h𝔟 : (𝔟 : Ideal (𝓞 F)) ≠ ⊥)
    (hmk : ClassGroup.mk0 ⟨(𝔞 : Ideal (𝓞 F)), mem_nonZeroDivisors_of_ne_zero h𝔞⟩ =
      ClassGroup.mk0 ⟨(𝔟 : Ideal (𝓞 F)), mem_nonZeroDivisors_of_ne_zero h𝔟⟩) :
    ((ψ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ * cosetIdealSum hFdeg hFdisc ψ a hc h𝔞 =
      ((ψ.character.onIdeals 𝔟 : ℂˣ) : ℂ)⁻¹ * cosetIdealSum hFdeg hFdisc ψ a hc h𝔟 := by
  classical
  obtain ⟨𝔧, x, ux, hux, _, hx_eq⟩ := exists_isCongrOne_span_eq_mul (𝔪 := ψ.conductor) 𝔞
  have hx0 : x ≠ 0 := fun h => by
    have := congrArg ((↑) : 𝓞 F → F) h; rw [← hux] at this; exact ux.ne_zero this
  have h𝔧0 := (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔧.2)).1
  have hmk_bj : ClassGroup.mk0
      ⟨((𝔟 * 𝔧 : integralIdealsPrimeTo ψ.conductor) : Ideal (𝓞 F)),
        mem_nonZeroDivisors_of_ne_zero (mul_ne_zero h𝔟 h𝔧0)⟩ = 1 := by
    rw [show (⟨((𝔟 * 𝔧 : integralIdealsPrimeTo ψ.conductor) : Ideal (𝓞 F)),
        mem_nonZeroDivisors_of_ne_zero (mul_ne_zero h𝔟 h𝔧0)⟩ : (Ideal (𝓞 F))⁰) =
      ⟨(𝔟 : Ideal (𝓞 F)), mem_nonZeroDivisors_of_ne_zero h𝔟⟩ *
        ⟨(𝔧 : Ideal (𝓞 F)), mem_nonZeroDivisors_of_ne_zero h𝔧0⟩ from rfl,
      map_mul, ← hmk, ← map_mul]
    have hsp : (⟨(𝔞 : Ideal (𝓞 F)), mem_nonZeroDivisors_of_ne_zero h𝔞⟩ *
        ⟨(𝔧 : Ideal (𝓞 F)), mem_nonZeroDivisors_of_ne_zero h𝔧0⟩ : (Ideal (𝓞 F))⁰) =
        ⟨Ideal.span {x},
          mem_nonZeroDivisors_of_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hx0)⟩ :=
      Subtype.ext hx_eq.symm
    rw [hsp]; exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := ((ClassGroup.mk0_eq_one_iff _).mp hmk_bj).principal
  have hy_eq : (𝔟 : Ideal (𝓞 F)) * (𝔧 : Ideal (𝓞 F)) = Ideal.span {y} := hy
  have hy0 : y ≠ 0 := fun h => mul_ne_zero h𝔟 h𝔧0 (by simpa [h] using hy_eq)
  have hx_mem : Ideal.span {x} ∈ integralIdealsPrimeTo ψ.conductor := hx_eq ▸ (𝔞 * 𝔧).2
  have hy_mem : Ideal.span {y} ∈ integralIdealsPrimeTo ψ.conductor := hy_eq ▸ (𝔟 * 𝔧).2
  have hideal : Ideal.span {x} * (𝔟 : Ideal (𝓞 F)) = Ideal.span {y} * (𝔞 : Ideal (𝓞 F)) := by
    rw [hx_eq, mul_assoc, mul_comm (𝔧 : Ideal (𝓞 F)) (𝔟 : Ideal (𝓞 F)), ← hy_eq, mul_comm]
  rw [← inv_onIdeals_mul_cosetIdealSum_span hFdeg hFdisc ψ a hc x hx0 hx_mem 𝔟 h𝔟,
    ← inv_onIdeals_mul_cosetIdealSum_span hFdeg hFdisc ψ a hc y hy0 hy_mem 𝔞 h𝔞]
  exact congrArg₂ (· * ·)
    (congrArg (fun I : integralIdealsPrimeTo ψ.conductor =>
      ((ψ.character.onIdeals I : ℂˣ) : ℂ)⁻¹) (Subtype.ext hideal.symm))
    (cosetIdealSum_congr_ideal hFdeg hFdisc ψ a hc _ _ hideal.symm)

private noncomputable def rayQuotSqEquiv {c : ℕ} {𝔞 𝔣 𝔯 : Ideal (𝓞 F)}
    (hm_cop : (Ideal.absNorm 𝔯).Coprime (c * Ideal.absNorm 𝔣))
    {r0 b0 : 𝓞 F} (hr0 : r0 ∈ 𝔯 ^ 2) (hb0 : b0 ∈ Ideal.span {(c : 𝓞 F)} * 𝔣) (hr0b0 : r0 + b0 = 1) :
    rayQuot c 𝔞 𝔣 ≃ rayQuot c (𝔯 ^ 2 * 𝔞) 𝔣 :=
  let m : ℕ := Ideal.absNorm 𝔯
  let B : Ideal (𝓞 F) := Ideal.span {(c : 𝓞 F)} * 𝔣
  let inc : rayQuot c (𝔯 ^ 2 * 𝔞) 𝔣 ≃ rayQuot c 𝔞 𝔣 :=
    { toFun := Quotient.map (fun w => ⟨w.1, Ideal.mul_le_right w.2⟩)
        fun _ _ (h : _ ∈ _) => Ideal.mul_mono_left (Ideal.mul_mono_right Ideal.mul_le_right) h
      invFun := Quotient.map (fun z => ⟨r0 * z.1, Ideal.mul_mem_mul hr0 z.2⟩)
        fun z₁ z₂ (h : z₁.1 - z₂.1 ∈ Ideal.span {(c : 𝓞 F)} * 𝔞 * 𝔣) => by
          change r0 * z₁.1 - r0 * z₂.1 ∈ Ideal.span {(c : 𝓞 F)} * (𝔯 ^ 2 * 𝔞) * 𝔣
          rw [← mul_sub, mul_left_comm (Ideal.span {(c : 𝓞 F)}) (𝔯 ^ 2) 𝔞, mul_assoc]
          exact Ideal.mul_mem_mul hr0 h
      left_inv q := by
        induction q using Quotient.inductionOn with | _ w =>
        change rayQuotMk c (r0 * w.1) _ = rayQuotMk c w.1 w.2
        rw [rayQuotMk_eq_iff, mul_right_comm (Ideal.span {(c : 𝓞 F)}) _ 𝔣,
          show r0 * w.1 - w.1 = -(b0 * w.1) by linear_combination w.1 * hr0b0]
        exact Submodule.neg_mem _ (Ideal.mul_mem_mul hb0 w.2)
      right_inv q := by
        induction q using Quotient.inductionOn with | _ z =>
        change rayQuotMk c (r0 * z.1) _ = rayQuotMk c z.1 z.2
        rw [rayQuotMk_eq_iff, mul_right_comm (Ideal.span {(c : 𝓞 F)}) _ 𝔣,
          show r0 * z.1 - z.1 = -(b0 * z.1) by linear_combination z.1 * hr0b0]
        exact Submodule.neg_mem _ (Ideal.mul_mem_mul hb0 z.2) }
  have hm_cop_nat : ((m : ℤ).natAbs).Coprime (((c * Ideal.absNorm 𝔣 : ℕ) : ℤ).natAbs) := by
    simpa only [Int.natAbs_natCast] using hm_cop
  let uv := Int.isCoprime_iff_nat_coprime.mpr hm_cop_nat
  let u : ℤ := uv.choose; let v : ℤ := uv.choose_spec.choose
  have huv : u * (m : ℤ) + v * ((c * Ideal.absNorm 𝔣 : ℕ) : ℤ) = 1 := uv.choose_spec.choose_spec
  have hcf : ((c * Ideal.absNorm 𝔣 : ℕ) : 𝓞 F) ∈ B := by
    rw [Nat.cast_mul]; exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.absNorm_mem 𝔣)
  let mulM : rayQuot c 𝔞 𝔣 ≃ rayQuot c 𝔞 𝔣 :=
    { toFun := Quotient.map (fun z => ⟨(m : 𝓞 F) * z.1, Ideal.mul_mem_left 𝔞 _ z.2⟩)
        fun z₁ z₂ (h : z₁.1 - z₂.1 ∈ Ideal.span {(c : 𝓞 F)} * 𝔞 * 𝔣) => by
          change (m : 𝓞 F) * z₁.1 - (m : 𝓞 F) * z₂.1 ∈ Ideal.span {(c : 𝓞 F)} * 𝔞 * 𝔣
          rw [← mul_sub]; exact Ideal.mul_mem_left _ _ h
      invFun := Quotient.map (fun z => ⟨(u : 𝓞 F) * z.1, Ideal.mul_mem_left 𝔞 _ z.2⟩)
        fun z₁ z₂ (h : z₁.1 - z₂.1 ∈ Ideal.span {(c : 𝓞 F)} * 𝔞 * 𝔣) => by
          change (u : 𝓞 F) * z₁.1 - (u : 𝓞 F) * z₂.1 ∈ Ideal.span {(c : 𝓞 F)} * 𝔞 * 𝔣
          rw [← mul_sub]; exact Ideal.mul_mem_left _ _ h
      left_inv q := by
        induction q using Quotient.inductionOn with | _ z =>
        change rayQuotMk c ((u : 𝓞 F) * ((m : 𝓞 F) * z.1)) _ = rayQuotMk c z.1 z.2
        rw [rayQuotMk_eq_iff, mul_right_comm (Ideal.span {(c : 𝓞 F)}) 𝔞 𝔣,
          show (u : 𝓞 F) * ((m : 𝓞 F) * z.1) - z.1 =
            (-v : 𝓞 F) * (((c * Ideal.absNorm 𝔣 : ℕ) : 𝓞 F) * z.1) by
            have hc := congrArg (Int.cast : ℤ → 𝓞 F) huv; push_cast at hc ⊢
            linear_combination z.1 * hc]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hcf z.2)
      right_inv q := by
        induction q using Quotient.inductionOn with | _ z =>
        change rayQuotMk c ((m : 𝓞 F) * ((u : 𝓞 F) * z.1)) _ = rayQuotMk c z.1 z.2
        rw [rayQuotMk_eq_iff, mul_right_comm (Ideal.span {(c : 𝓞 F)}) 𝔞 𝔣,
          show (m : 𝓞 F) * ((u : 𝓞 F) * z.1) - z.1 =
            (-v : 𝓞 F) * (((c * Ideal.absNorm 𝔣 : ℕ) : 𝓞 F) * z.1) by
            have hc := congrArg (Int.cast : ℤ → 𝓞 F) huv; push_cast at hc ⊢
            linear_combination z.1 * hc]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hcf z.2) }
  mulM.trans inc.symm

private lemma cosetIdealSum_sq_mul (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F)
    (hψ_int : ∀ d : ℤ, IsCoprime d (Ideal.absNorm ψ.conductor.finitePart : ℤ) →
      finiteMulChar ψ.character (Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F)) = 1)
    (a : ℤ) {c : ℕ} (hc : c ≠ 0) {𝔞 𝔯 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔯 : 𝔯 ≠ ⊥)
    (hcop : IsCoprime 𝔯 (Ideal.span {((c * Ideal.absNorm ψ.conductor.finitePart : ℕ) : 𝓞 F)})) :
    cosetIdealSum hFdeg hFdisc ψ a hc (mul_ne_zero (pow_ne_zero 2 h𝔯) h𝔞) =
      cosetIdealSum hFdeg hFdisc ψ a hc h𝔞 := by
  classical
  let 𝔣 := ψ.conductor.finitePart; let m : ℕ := Ideal.absNorm 𝔯
  let B : Ideal (𝓞 F) := Ideal.span {(c : 𝓞 F)} * 𝔣
  have hm_cop : m.Coprime (c * Ideal.absNorm 𝔣) :=
    Ideal.absNorm_coprime_of_isCoprime_span_natCast hcop
  have hm_cop_f : IsCoprime (m : ℤ) (Ideal.absNorm 𝔣 : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr
      (by simpa [Int.natAbs_natCast] using hm_cop.coprime_dvd_right (dvd_mul_left _ _))
  have hle_B : Ideal.span {((c * Ideal.absNorm 𝔣 : ℕ) : 𝓞 F)} ≤ B := by
    rw [Ideal.span_le, Set.singleton_subset_iff, Nat.cast_mul]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.absNorm_mem 𝔣)
  have hR₂B : 𝔯 ^ 2 ⊔ B = ⊤ :=
    top_le_iff.mp ((Ideal.isCoprime_iff_sup_eq.mp hcop.pow_left).symm ▸ sup_le_sup_left hle_B _)
  obtain ⟨r0, hr0, b0, hb0, hr0b0⟩ := Submodule.mem_sup.mp
    (hR₂B ▸ Submodule.mem_top : (1 : 𝓞 F) ∈ 𝔯 ^ 2 ⊔ B)
  let e := rayQuotSqEquiv hm_cop hr0 hb0 hr0b0 (𝔞 := 𝔞)
  let _ := rayQuot_finite hc h𝔞 ψ.conductor.finitePart_ne_bot
  let _ := rayQuot_finite hc (mul_ne_zero (pow_ne_zero 2 h𝔯) h𝔞) ψ.conductor.finitePart_ne_bot
  let _ : Fintype (rayQuot c 𝔞 𝔣) := Fintype.ofFinite _
  let _ : Fintype (rayQuot c (𝔯 ^ 2 * 𝔞) 𝔣) := Fintype.ofFinite _
  rw [cosetIdealSum, cosetIdealSum]
  symm; convert Fintype.sum_equiv e _ _ fun q => ?_
  induction q using Quotient.inductionOn with | _ z =>
  let w : ↥(𝔯 ^ 2 * 𝔞) :=
    ⟨r0 * ((m : 𝓞 F) * z.1), Ideal.mul_mem_mul hr0 (Ideal.mul_mem_left 𝔞 _ z.2)⟩
  change cosetIdealSumTerm ψ a c 𝔞 z = cosetIdealSumTerm ψ a c (𝔯 ^ 2 * 𝔞) w
  have hw_sub : w.1 - (m : 𝓞 F) * z.1 ∈ B * 𝔞 := by
    rw [show w.1 - (m : 𝓞 F) * z.1 = -(b0 * ((m : 𝓞 F) * z.1)) by
      dsimp [w]; linear_combination ((m : 𝓞 F) * z.1) * hr0b0]
    exact Submodule.neg_mem _ (Ideal.mul_mem_mul hb0 (Ideal.mul_mem_left 𝔞 _ z.2))
  have hψw : finiteMulChar ψ.character (Ideal.Quotient.mk ψ.conductor.finitePart w.1) =
      finiteMulChar ψ.character (Ideal.Quotient.mk ψ.conductor.finitePart z.1) := by
    have hwf : Ideal.Quotient.mk 𝔣 w.1 = (m : 𝓞 F ⧸ 𝔣) * Ideal.Quotient.mk 𝔣 z.1 := by
      rw [← map_natCast (Ideal.Quotient.mk 𝔣), ← map_mul]
      exact Ideal.Quotient.eq.mpr
        (Ideal.mul_le_left (Ideal.mul_mono_left Ideal.mul_le_right hw_sub))
    change finiteMulChar ψ.character (Ideal.Quotient.mk 𝔣 w.1) =
      finiteMulChar ψ.character (Ideal.Quotient.mk 𝔣 z.1)
    rw [hwf, map_mul, ← map_natCast (Ideal.Quotient.mk 𝔣),
      ← Int.cast_natCast m, hψ_int m hm_cop_f, one_mul]
  obtain ⟨Kw, hKw⟩ := norm_int_dvd_of_mem_ideal w.2; obtain ⟨Kz, hKz⟩ :=
    norm_int_dvd_of_mem_ideal z.2
  have hw_sub' : w.1 - (m : 𝓞 F) * z.1 ∈ Ideal.span {(c : 𝓞 F)} * 𝔞 := by
    have h1 : B * 𝔞 = Ideal.span {(c : 𝓞 F)} * 𝔞 * 𝔣 := by dsimp [B]; rw [mul_right_comm]
    exact Ideal.mul_le_left (h1 ▸ hw_sub)
  obtain ⟨L, hL⟩ := norm_int_sub_mem_mul_absNorm hFdeg hFdisc (Ideal.mul_le_right w.2) hw_sub'
  have hab_R₂ : Ideal.absNorm (𝔯 ^ 2 * 𝔞) = m ^ 2 * Ideal.absNorm 𝔞 := by
    rw [map_mul Ideal.absNorm, map_pow Ideal.absNorm]
  have hab_R₂Z : (Ideal.absNorm (𝔯 ^ 2 * 𝔞) : ℤ) = (m : ℤ) ^ 2 * Ideal.absNorm 𝔞 := by
    exact_mod_cast hab_R₂
  have ha_ne : (Ideal.absNorm 𝔞 : ℤ) ≠ 0 := by exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞)
  obtain ⟨j, hj⟩ : (c : ℤ) ∣ Kw - Kz := by
    have hnm : Algebra.norm ℤ ((m : 𝓞 F) * z.1) = (m : ℤ) ^ 2 * Algebra.norm ℤ z.1 := by
      rw [map_mul, show (m : 𝓞 F) = algebraMap ℤ (𝓞 F) (m : ℤ) by simp, Algebra.norm_algebraMap,
        NumberField.RingOfIntegers.rank F, hFdeg]
    have hmul : (m : ℤ) ^ 2 * (Kw - Kz) = (c : ℤ) * L := mul_left_cancel₀ ha_ne <| by
      calc (Ideal.absNorm 𝔞 : ℤ) * ((m : ℤ) ^ 2 * (Kw - Kz))
          = ((m : ℤ) ^ 2 * Ideal.absNorm 𝔞) * Kw - (m : ℤ) ^ 2 * (Ideal.absNorm 𝔞 * Kz) := by ring
        _ = Algebra.norm ℤ w.1 - Algebra.norm ℤ ((m : 𝓞 F) * z.1) := by
            rw [← hab_R₂Z, ← hKw, ← hKz, hnm]
        _ = (Ideal.absNorm 𝔞 : ℤ) * ((c : ℤ) * L) := by rw [hL]; ring
    exact (Int.isCoprime_iff_nat_coprime.mpr
      (by simpa [Int.natAbs_natCast] using (hm_cop.coprime_dvd_right
        (dvd_mul_right _ _)).symm.pow_right 2)).dvd_of_dvd_mul_left ⟨L, hmul⟩
  simp only [cosetIdealSumTerm, hψw]
  congr 1
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have haR : (Ideal.absNorm 𝔞 : ℝ) ≠ 0 := by exact_mod_cast ha_ne
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr h𝔯)
  have hnwR : (Algebra.norm ℤ w.1 : ℝ) = ((m : ℝ) ^ 2 * Ideal.absNorm 𝔞) * Kw := by
    rw [hKw, hab_R₂]; push_cast; ring
  have hnzR : (Algebra.norm ℤ z.1 : ℝ) = (Ideal.absNorm 𝔞 : ℝ) * Kz := by
    rw [hKz]; push_cast; ring
  have hjR : (Kw : ℝ) = Kz + (c : ℝ) * j := by exact_mod_cast (by linear_combination hj)
  have hexpR : (a : ℝ) * (Algebra.norm ℤ z.1 : ℝ) / ((c : ℝ) * (Ideal.absNorm 𝔞 : ℝ)) +
      (a * j : ℤ) = (a : ℝ) * (Algebra.norm ℤ w.1 : ℝ) /
        ((c : ℝ) * (Ideal.absNorm (𝔯 ^ 2 * 𝔞) : ℝ)) := by
    rw [hnwR, hnzR, hab_R₂, hjR]; push_cast; field_simp [hcR, haR, hmR]
  have hexpC := congrArg (fun r : ℝ => 2 * π * I * (r : ℂ)) hexpR
  push_cast at hexpC ⊢
  rw [mul_add] at hexpC
  rw [← hexpC, Complex.exp_add, show 2 * π * I * ((a : ℂ) * (j : ℂ)) =
    ((a * j : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Vanishing of the class-averaged twisted ideal-coset exponential sum when
`ψ.character ^ 2 ≠ 1` and `finiteMulChar ψ.character` is trivial on integers coprime to
`Ideal.absNorm ψ.conductor.finitePart`. -/
theorem sum_cosetIdealSum_eq_zero (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F)
    (hψ2 : ψ.character ^ 2 ≠ 1)
    (hψ_int : ∀ d : ℤ, IsCoprime d (Ideal.absNorm ψ.conductor.finitePart : ℤ) →
      finiteMulChar ψ.character (Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F)) = 1)
    (a : ℤ) {c : ℕ} (hc : c ≠ 0) :
    let _ : Fintype (ClassGroup (𝓞 F)) := Fintype.ofFinite _
    ∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
      cosetIdealSum hFdeg hFdisc ψ a hc (rayRep_ne_bot ψ C) = 0 := by
  classical
  intro _
  let 𝔣 := ψ.conductor.finitePart
  have hcf_ne : ((c * Ideal.absNorm 𝔣 : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr
    (mul_ne_zero hc (Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot))
  let 𝔐₀ : Modulus F := ⟨Ideal.span {((c * Ideal.absNorm 𝔣 : ℕ) : 𝓞 F)},
    Ideal.span_singleton_eq_bot.not.mpr hcf_ne, ∅⟩
  have hdvd : ψ.conductor ∣ 𝔐₀ := by
    rw [Modulus.dvd_iff]; refine ⟨?_, by simp [infPart_empty hFdeg hFdisc]⟩
    rw [Ideal.dvd_span_singleton, Nat.cast_mul]; exact Ideal.mul_mem_left 𝔣 _ (Ideal.absNorm_mem 𝔣)
  let χ' : RayClassCharacter 𝔐₀ := ψ.character.induced hdvd
  have hχ'2 : χ' ^ 2 ≠ 1 := fun h => hψ2 <| MonoidHom.ext fun g => by
    obtain ⟨g', rfl⟩ := classMap_surjective hdvd g
    simpa [χ', RayClassCharacter.induced_apply] using congrFun (congrArg DFunLike.coe h) g'
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : RayClassGroup 𝔐₀, χ' g₀ ^ 2 ≠ 1 := by
    by_contra hc'; push Not at hc'; exact hχ'2 (MonoidHom.ext fun g => by simpa using hc' g)
  obtain ⟨𝔯, h𝔯⟩ := idealClass_surjective 𝔐₀ g₀; let 𝔯' := integralIdealsPrimeToInclusion hdvd 𝔯
  have h𝔯2 : ψ.character.onIdeals 𝔯' ^ 2 ≠ 1 := by
    rwa [← RayClassCharacter.onIdeals_induced hdvd ψ.character 𝔯, RayClassCharacter.onIdeals_apply,
      h𝔯]
  have h𝔯0 : (𝔯 : Ideal (𝓞 F)) ≠ ⊥ :=
    (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔯.2)).1
  have h𝔯'0 : ((𝔯' ^ 2 : integralIdealsPrimeTo ψ.conductor) : Ideal (𝓞 F)) ≠ ⊥ :=
    (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp (𝔯' ^ 2).2)).1
  have hcop : IsCoprime (𝔯 : Ideal (𝓞 F)) 𝔐₀.finitePart := Ideal.isCoprime_iff_sup_eq.mpr
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔯.2)).2
  let c_𝔯 : ClassGroup (𝓞 F) := ClassGroup.mk0
    ⟨(𝔯 : Ideal (𝓞 F)), mem_nonZeroDivisors_of_ne_zero h𝔯0⟩
  let S := ∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
    cosetIdealSum hFdeg hFdisc ψ a hc (rayRep_ne_bot ψ C)
  have hmul : (((ψ.character.onIdeals 𝔯')⁻¹ ^ 2 : ℂˣ) : ℂ) * S = S := by
    rw [Finset.mul_sum]
    calc ∑ C : ClassGroup (𝓞 F), (((ψ.character.onIdeals 𝔯')⁻¹ ^ 2 : ℂˣ) : ℂ) *
          (((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
            cosetIdealSum hFdeg hFdisc ψ a hc (rayRep_ne_bot ψ C))
        = ∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (𝔯' ^ 2 * rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
            cosetIdealSum hFdeg hFdisc ψ a hc (mul_ne_zero h𝔯'0 (rayRep_ne_bot ψ C)) := by
          refine Finset.sum_congr rfl fun C _ => ?_
          have hco : ((𝔯' ^ 2 * rayRep ψ C : integralIdealsPrimeTo ψ.conductor) : Ideal (𝓞 F)) =
              (𝔯 : Ideal (𝓞 F)) ^ 2 * (rayRep ψ C : Ideal (𝓞 F)) := by
            rw [Submonoid.coe_mul, SubmonoidClass.coe_pow]
            exact congrArg (· ^ 2 * (rayRep ψ C : Ideal (𝓞 F)))
              (coe_integralIdealsPrimeToInclusion hdvd 𝔯)
          rw [cosetIdealSum_congr_ideal hFdeg hFdisc ψ a hc _
              (mul_ne_zero (pow_ne_zero 2 h𝔯0) (rayRep_ne_bot ψ C)) hco,
            cosetIdealSum_sq_mul hFdeg hFdisc ψ hψ_int a hc (rayRep_ne_bot ψ C) h𝔯0 hcop]
          simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
            Units.val_inv_eq_inv_val, mul_inv, inv_pow, mul_assoc]
      _ = ∑ C : ClassGroup (𝓞 F),
            ((ψ.character.onIdeals (rayRep ψ ((c_𝔯 ^ 2)⁻¹ * C)) : ℂˣ) : ℂ)⁻¹ *
              cosetIdealSum hFdeg hFdisc ψ a hc (rayRep_ne_bot ψ ((c_𝔯 ^ 2)⁻¹ * C)) := by
          refine Finset.sum_congr rfl fun C _ => ?_
          refine inv_onIdeals_mul_cosetIdealSum_eq_of_mk0_eq hFdeg hFdisc ψ a hc
            (mul_ne_zero h𝔯'0 (rayRep_ne_bot ψ C)) (rayRep_ne_bot ψ ((c_𝔯 ^ 2)⁻¹ * C)) ?_
          rw [classGroup_mk0_rayRep, mul_inv_rev, inv_inv]
          have hsp : (⟨((𝔯' ^ 2 * rayRep ψ C : integralIdealsPrimeTo ψ.conductor) : Ideal (𝓞 F)),
              mem_nonZeroDivisors_of_ne_zero (mul_ne_zero h𝔯'0 (rayRep_ne_bot ψ C))⟩ :
              (Ideal (𝓞 F))⁰) =
              ⟨(𝔯 : Ideal (𝓞 F)), mem_nonZeroDivisors_of_ne_zero h𝔯0⟩ ^ 2 *
                ⟨(rayRep ψ C : Ideal (𝓞 F)), mem_nonZeroDivisors_of_ne_zero (rayRep_ne_bot ψ C)⟩ :=
            Subtype.ext (by
              rw [Submonoid.coe_mul, SubmonoidClass.coe_pow, coe_integralIdealsPrimeToInclusion]
              rfl)
          rw [hsp, map_mul, map_pow, classGroup_mk0_rayRep, mul_comm C⁻¹ (c_𝔯 ^ 2)]
      _ = _ := Fintype.sum_equiv (Equiv.mulLeft (c_𝔯 ^ 2)⁻¹) _ _ fun _ => rfl
  have hne1 : (((ψ.character.onIdeals 𝔯')⁻¹ ^ 2 : ℂˣ) : ℂ) - 1 ≠ 0 := by
    refine sub_ne_zero.mpr fun heq => h𝔯2 ?_
    have hu : (ψ.character.onIdeals 𝔯')⁻¹ ^ 2 = 1 := Units.val_injective (by simpa using heq)
    rw [inv_pow, inv_eq_one] at hu; exact hu
  exact mul_left_cancel₀ hne1 (by linear_combination hmul)

omit [NumberField F] in
private noncomputable def cosetRemainder {𝔞 𝔣 : Ideal (𝓞 F)} (hcop : 𝔞 ⊔ 𝔣 = ⊤)
    (z : ↥𝔞) : ↥(𝔞 * 𝔣) :=
  ⟨z.1 - cosetLiftElem hcop (Ideal.Quotient.mk 𝔣 z.1), by
    rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hcop)]
    refine ⟨Submodule.sub_mem _ z.2 (cosetLiftElem_mem hcop _), ?_⟩
    change z.1 - cosetLiftElem hcop (Ideal.Quotient.mk 𝔣 z.1) ∈ 𝔣
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, cosetLiftElem_mk, sub_self]⟩

omit [NumberField F] in
private lemma coe_cosetRemainder {𝔞 𝔣 : Ideal (𝓞 F)} (hcop : 𝔞 ⊔ 𝔣 = ⊤) (z : ↥𝔞) :
    (cosetRemainder hcop z).1 = z.1 - cosetLiftElem hcop (Ideal.Quotient.mk 𝔣 z.1) := rfl

private noncomputable def rayProdEquiv {c : ℕ} {𝔞 𝔣 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔣 : 𝔣 ≠ ⊥)
    (hcop : 𝔞 ⊔ 𝔣 = ⊤) :
    (𝓞 F ⧸ 𝔣) × (rayLatt 𝔞 𝔣 h𝔞 h𝔣 ⧸ ((c : ℝ) • rayLatt 𝔞 𝔣 h𝔞 h𝔣).submoduleOf
      (rayLatt 𝔞 𝔣 h𝔞 h𝔣)) ≃ rayQuot c 𝔞 𝔣 := by
  classical
  exact
    { toFun := fun ⟨q, y⟩ => Quotient.liftOn' y
        (fun v =>
          let u : ↥(𝔞 * 𝔣) := (rayLattEquiv h𝔞 h𝔣).symm v
          rayQuotMk c (cosetLiftElem hcop q + u.1)
            (Ideal.add_mem 𝔞 (cosetLiftElem_mem hcop q) (Ideal.mul_le_left u.2)))
        fun v₁ v₂ hv => by
          obtain ⟨w, hw⟩ :=
            ZLattice.mem_smul_submoduleOf_iff.mp ((Submodule.quotientRel_def _).mp hv)
          have hsub1 : (rayLattEquiv h𝔞 h𝔣).symm v₁ - (rayLattEquiv h𝔞 h𝔣).symm v₂ =
              c • (rayLattEquiv h𝔞 h𝔣).symm w := by
            let e' := (rayLattEquiv h𝔞 h𝔣).symm.toAddMonoidHom
            change e' v₁ - e' v₂ = c • e' w
            rw [← e'.map_sub, ← hw, e'.map_nsmul]
          have hsub : ((rayLattEquiv h𝔞 h𝔣).symm v₁).1 - ((rayLattEquiv h𝔞 h𝔣).symm v₂).1 =
              (c : 𝓞 F) * ((rayLattEquiv h𝔞 h𝔣).symm w).1 := by
            simpa [nsmul_eq_mul] using congrArg Subtype.val hsub1
          rw [rayQuotMk_eq_iff, show (cosetLiftElem hcop q + _) - (cosetLiftElem hcop q + _) =
            ((rayLattEquiv h𝔞 h𝔣).symm v₁).1 - ((rayLattEquiv h𝔞 h𝔣).symm v₂).1 by ring, hsub,
            mul_assoc]
          exact Ideal.mul_mem_mul (Ideal.subset_span rfl) ((rayLattEquiv h𝔞 h𝔣).symm w).2
      invFun := Quotient.lift
        (fun z : ↥𝔞 => (Ideal.Quotient.mk 𝔣 z.1,
          Submodule.Quotient.mk (rayLattEquiv h𝔞 h𝔣 (cosetRemainder hcop z))))
        fun z₁ z₂ (hmem : z₁.1 - z₂.1 ∈ Ideal.span {(c : 𝓞 F)} * 𝔞 * 𝔣) => by
          have hmk : Ideal.Quotient.mk 𝔣 z₁.1 = Ideal.Quotient.mk 𝔣 z₂.1 :=
            Ideal.Quotient.eq.mpr (Ideal.mul_le_right hmem)
          ext1; · exact hmk
          · rw [Submodule.Quotient.eq, ZLattice.mem_smul_submoduleOf_iff]
            obtain ⟨t, ht, htz⟩ := Ideal.mem_span_singleton_mul.mp (by rwa [← mul_assoc] :
              z₁.1 - z₂.1 ∈ Ideal.span {(c : 𝓞 F)} * (𝔞 * 𝔣))
            refine ⟨rayLattEquiv h𝔞 h𝔣 ⟨t, ht⟩, Subtype.ext ?_⟩
            simp only [AddSubmonoidClass.coe_nsmul, Submodule.coe_sub, coe_rayLattEquiv,
              coe_cosetRemainder, hmk]
            rw [← rayVec_sub, ← rayVec_nsmul]
            have hdiff : (z₁.1 - cosetLiftElem hcop (Ideal.Quotient.mk 𝔣 z₂.1)) -
                (z₂.1 - cosetLiftElem hcop (Ideal.Quotient.mk 𝔣 z₂.1)) = (c : 𝓞 F) * t := by
              linear_combination -htz
            rw [hdiff, show c • t = (c : 𝓞 F) * t from nsmul_eq_mul _ _]
      left_inv := fun ⟨q, y⟩ => by
        induction y using Submodule.Quotient.induction_on with | _ v =>
        let u := (rayLattEquiv h𝔞 h𝔣).symm v
        have hmk : Ideal.Quotient.mk 𝔣 (cosetLiftElem hcop q + u.1) = q := by
          rw [map_add, cosetLiftElem_mk, Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mul_le_right u.2), add_zero]
        refine Prod.ext hmk (congrArg Submodule.Quotient.mk ?_)
        have hrem : cosetRemainder hcop
            ⟨cosetLiftElem hcop q + ((rayLattEquiv h𝔞 h𝔣).symm v).1,
              Ideal.add_mem 𝔞 (cosetLiftElem_mem hcop q)
                (Ideal.mul_le_left ((rayLattEquiv h𝔞 h𝔣).symm v).2)⟩ =
            (rayLattEquiv h𝔞 h𝔣).symm v := by
          apply Subtype.ext
          change (cosetLiftElem hcop q + u.1) -
            cosetLiftElem hcop (Ideal.Quotient.mk 𝔣 (cosetLiftElem hcop q + u.1)) = u.1
          rw [hmk, add_sub_cancel_left]
        exact (congrArg (rayLattEquiv h𝔞 h𝔣) hrem).trans ((rayLattEquiv h𝔞 h𝔣).apply_symm_apply v)
      right_inv := fun r => by
        induction r using Quotient.inductionOn with | _ z =>
        change rayQuotMk c (cosetLiftElem hcop (Ideal.Quotient.mk 𝔣 z.1) +
          ((rayLattEquiv h𝔞 h𝔣).symm (rayLattEquiv h𝔞 h𝔣 (cosetRemainder hcop z))).1) _ =
          rayQuotMk c z.1 z.2
        rw [(rayLattEquiv h𝔞 h𝔣).symm_apply_apply, rayQuotMk_eq_iff]
        change cosetLiftElem hcop (Ideal.Quotient.mk 𝔣 z.1) +
          (z.1 - cosetLiftElem hcop (Ideal.Quotient.mk 𝔣 z.1)) -
            z.1 ∈ Ideal.span {(c : 𝓞 F)} * 𝔞 * 𝔣
        rw [add_sub_cancel, sub_self]; exact Submodule.zero_mem _ }

/-- Identification of the twisted Gauss-sum cusp limit over `q : 𝓞 F ⧸ 𝔣` with `cosetIdealSum`. -/
theorem sum_q_theta_limit_eq_cosetIdealSum (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F) (C : ClassGroup (𝓞 F))
    (a : ℤ) {c : ℕ} (hc0 : c ≠ 0) [Fintype (𝓞 F ⧸ ψ.conductor.finitePart)]
    [DiscreteTopology (rayLattC ψ C)] [IsZLattice ℝ (rayLattC ψ C)] [NeZero c]
    (hEven : ZLattice.IsEven (rayLattC ψ C)) :
    ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, finiteMulChar ψ.character q *
      (cexp (2 * π * I * (((a * ‖cosetLiftVec (rayRep_sup_eq_top ψ C) q‖ ^ 2 / 2) / c : ℝ) :
        ℂ)) *
        ZLattice.gaussSumTwisted (rayLattC ψ C) hEven a c
          (a • ⟨cosetLiftVec (rayRep_sup_eq_top ψ C) q,
            cosetLiftVec_mem_dual hFdeg hFdisc (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
              (rayRep_sup_eq_top ψ C) q⟩)) =
      cosetIdealSum hFdeg hFdisc ψ a hc0 (rayRep_ne_bot ψ C) := by
  classical
  let 𝔞 := (rayRep ψ C : Ideal (𝓞 F)); let 𝔣 := ψ.conductor.finitePart
  let h𝔞 := rayRep_ne_bot ψ C; let h𝔣 := ψ.conductor.finitePart_ne_bot
  let hcop := rayRep_sup_eq_top ψ C; let L := rayLattC ψ C
  let _ := rayQuot_finite hc0 h𝔞 h𝔣; let _ : Fintype (rayQuot c 𝔞 𝔣) := Fintype.ofFinite _
  let e := rayProdEquiv (c := c) h𝔞 h𝔣 hcop
  rw [cosetIdealSum]
  refine Eq.trans ?_ (Fintype.sum_equiv e _ _ fun _ => rfl)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [ZLattice.gaussSumTwisted_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  induction y using Submodule.Quotient.induction_on with | _ v =>
  symm
  change cosetIdealSumTerm ψ a c 𝔞
      ⟨cosetLiftElem hcop q + ((rayLattEquiv h𝔞 h𝔣).symm v).1, _⟩ =
    finiteMulChar ψ.character q *
      (cexp (2 * π * I * (((a * ‖cosetLiftVec hcop q‖ ^ 2 / 2) / c : ℝ) : ℂ)) *
        ZLattice.gaussTerm L hEven a c
          (a • ⟨cosetLiftVec hcop q, cosetLiftVec_mem_dual hFdeg hFdisc h𝔞 h𝔣 hcop q⟩)
          (Submodule.Quotient.mk v))
  have hmk : Ideal.Quotient.mk ψ.conductor.finitePart
      (cosetLiftElem hcop q + ((rayLattEquiv h𝔞 h𝔣).symm v).1) = q := by
    rw [map_add, cosetLiftElem_mk, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_le_right ((rayLattEquiv h𝔞 h𝔣).symm v).2), add_zero]
  let γ : ZLattice.dual L :=
    ⟨cosetLiftVec hcop q, cosetLiftVec_mem_dual hFdeg hFdisc h𝔞 h𝔣 hcop q⟩
  have hvec : rayVec 𝔞 (cosetLiftElem hcop q + ((rayLattEquiv h𝔞 h𝔣).symm v).1) =
      (γ : euclidean.mixedSpace F) + (v : euclidean.mixedSpace F) := by
    rw [rayVec_add, ← rayVec_symm_rayLattEquiv h𝔞 h𝔣 v]
  have hnorm : ‖(γ : euclidean.mixedSpace F) + (v : euclidean.mixedSpace F)‖ ^ 2 =
      2 * (Algebra.norm ℤ (cosetLiftElem hcop q + ((rayLattEquiv h𝔞 h𝔣).symm v).1) : ℝ) /
        (Ideal.absNorm 𝔞 : ℝ) := by rw [← hvec, rayVec_norm_sq hFdeg hFdisc]
  have hnsq : ‖(γ : euclidean.mixedSpace F) + (v : euclidean.mixedSpace F)‖ ^ 2 =
      ‖(γ : euclidean.mixedSpace F)‖ ^ 2 +
        2 * ⟪(γ : euclidean.mixedSpace F), (v : euclidean.mixedSpace F)⟫ +
        ‖(v : euclidean.mixedSpace F)‖ ^ 2 := by rw [norm_add_sq_real]
  simp only [cosetIdealSumTerm, hmk, ZLattice.gaussTerm_mk]
  congr 1; rw [← Complex.exp_add]; congr 1
  have hinner : ⟪(v : euclidean.mixedSpace F),
      ((a • γ : ZLattice.dual L) : euclidean.mixedSpace F)⟫ =
      (a : ℝ) * ⟪(γ : euclidean.mixedSpace F), (v : euclidean.mixedSpace F)⟫ := by
    change ⟪(v : euclidean.mixedSpace F), a • (γ : euclidean.mixedSpace F)⟫ = _
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, real_inner_comm]
  rw [hinner]; push_cast
  have hexp_eq : (a : ℝ) * (Algebra.norm ℤ (cosetLiftElem hcop q +
        ((rayLattEquiv h𝔞 h𝔣).symm v).1) : ℝ) / ((c : ℝ) * (Ideal.absNorm 𝔞 : ℝ)) =
      (a : ℝ) * ‖(γ : euclidean.mixedSpace F)‖ ^ 2 / 2 / c +
      ((a : ℝ) * ‖(v : euclidean.mixedSpace F)‖ ^ 2 / 2 +
        (a : ℝ) * ⟪(γ : euclidean.mixedSpace F), (v : euclidean.mixedSpace F)⟫) / c := by
    rw [mul_div_assoc] at hnorm
    have h1 : ‖(γ : euclidean.mixedSpace F)‖ ^ 2 / 2 + ‖(v : euclidean.mixedSpace F)‖ ^ 2 / 2 +
        ⟪(γ : euclidean.mixedSpace F), (v : euclidean.mixedSpace F)⟫ =
        (Algebra.norm ℤ (cosetLiftElem hcop q + ((rayLattEquiv h𝔞 h𝔣).symm v).1) : ℝ) /
          (Ideal.absNorm 𝔞 : ℝ) := by linarith [hnorm, hnsq]
    linear_combination -(a : ℝ) / (c : ℝ) * h1
  have hexp_eqC := congrArg (fun r : ℝ => 2 * π * I * (r : ℂ)) hexp_eq
  push_cast at hexp_eqC
  rw [mul_add] at hexp_eqC
  exact hexp_eqC

end Helpers

end PaperLib.ModularForm
