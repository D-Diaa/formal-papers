/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.LinearizedRankMetric.Equivalence
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Ring.Opposite

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.LittleWedderburn

/-!
# Left and Right Idealizers of Rank-Metric Codes

This module develops the left and right idealizer subalgebras of $K$-linear rank-metric codes in
$\mathrm{End}_K(L)$, their ring-isomorphism invariance under code equivalence, their trace-adjoint
duality, and the Lunardon--Trombetti--Zhou division-ring / field structure of idealizers of MRD
codes together with the Sheekey--Van de Voorde semilinear reduction for $L$-linear MRD code
equivalence, all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.LinearizedRankMetric.leftIdealizer`,
  `PaperLib.LinearizedRankMetric.rightIdealizer`: left and right idealizer $K$-subalgebras of
  $\mathrm{End}_K(L)$.
* `PaperLib.LinearizedRankMetric.leftMulRingHom`,
  `PaperLib.LinearizedRankMetric.leftIdealizerLeftMul`,
  `PaperLib.LinearizedRankMetric.leftIdealizerLeftMulEquiv`: canonical embedding of $L$ into the
  left idealizer of an $L$-linear code.
* `PaperLib.LinearizedRankMetric.rightIdealizerDivisionRing`,
  `PaperLib.LinearizedRankMetric.leftIdealizerDivisionRing`,
  `PaperLib.LinearizedRankMetric.leftIdealizerEquiv`: division-ring structures on MRD idealizers
  and the ring isomorphism $L \simeq+* I_L(C)$.

## Main results

* `PaperLib.LinearizedRankMetric.leftIdealizer_ringEquiv_of_equiv`,
  `PaperLib.LinearizedRankMetric.rightIdealizer_ringEquiv_of_equiv`,
  `PaperLib.LinearizedRankMetric.leftIdealizer_endAdjoint_mulOpposite`: equivalence invariance and
  adjoint duality of idealizers.
* `PaperLib.LinearizedRankMetric.injective_of_mem_rightIdealizer_ne_zero`,
  `PaperLib.LinearizedRankMetric.rightIdealizer_isDomain`,
  `PaperLib.LinearizedRankMetric.leftIdealizer_isDomain`,
  `PaperLib.LinearizedRankMetric.rightIdealizer_isField_of_isMRD`,
  `PaperLib.LinearizedRankMetric.leftIdealizer_isField_of_isMRD`,
  `PaperLib.LinearizedRankMetric.leftIdealizerLeftMul_range_eq_top_of_mrd`:
  Lunardon--Trombetti--Zhou division-ring and field structure of idealizers of MRD codes.
* `PaperLib.LinearizedRankMetric.exists_algEquiv_smul_of_leftMul_normalizes`,
  `PaperLib.LinearizedRankMetric.exists_algEquiv_smul_of_leftIdealizer_eq`,
  `PaperLib.LinearizedRankMetric.areEquivalentCodes_mrd_iff_exists_algEquiv_right`,
  `PaperLib.LinearizedRankMetric.areEquivalentCodes_mrd_iff_semilinear`: Sheekey--Van de Voorde
  semilinear reduction for $L$-linear MRD code equivalence.

## References

* D. Liebhold and G. Nebe, *Automorphism groups of Gabidulin-like codes*, Archiv der Mathematik
  **107** (2016), doi:10.1007/s00013-016-0949-4.
* G. Lunardon, R. Trombetti, and Y. Zhou, *On kernels and nuclei of rank metric codes*, Journal of
  Algebraic Combinatorics **46** (2017), doi:10.1007/s10801-017-0755-5.
* J. Sheekey, *MRD codes: constructions and connections*, in *Combinatorics and Finite Fields:
  Difference Sets, Polynomials, Pseudorandomness and Applications*, De Gruyter, 2019,
  doi:10.1515/9783110642094-013.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications, Cambridge University Press, 1996, doi:10.1017/CBO9780511525926.

## Tags

rank-metric code, idealizer, nucleus, MRD code, semilinear equivalence
-/

public section

open LinearizedRankMetric

namespace PaperLib.LinearizedRankMetric

/-! ### 2. Left and Right Idealizers and Equivalence Invariance -/

section Idealizers

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The *left idealizer* of a $K$-linear rank-metric code $C \le \mathrm{End}_K(L)$:
$I_L(C) = \{ \varphi \in \mathrm{End}_K(L) \mid \forall f \in C,\, \varphi \circ f \in C \}$. -/
@[expose] def leftIdealizer (C : Submodule K (L →ₗ[K] L)) : Subalgebra K (L →ₗ[K] L) where
  carrier := { φ : L →ₗ[K] L | ∀ f ∈ C, φ ∘ₗ f ∈ C }
  mul_mem' {φ ψ} hφ hψ f hf := by
    change (φ ∘ₗ ψ) ∘ₗ f ∈ C
    rw [LinearMap.comp_assoc]
    exact hφ _ (hψ f hf)
  one_mem' f hf := by
    change (1 : L →ₗ[K] L) ∘ₗ f ∈ C
    rw [← Module.End.mul_eq_comp, one_mul]
    exact hf
  add_mem' {φ ψ} hφ hψ f hf := by
    rw [LinearMap.add_comp]
    exact C.add_mem (hφ f hf) (hψ f hf)
  zero_mem' f _ := by
    rw [LinearMap.zero_comp]
    exact C.zero_mem
  algebraMap_mem' r f hf := by
    change (r • (1 : L →ₗ[K] L)) ∘ₗ f ∈ C
    rw [LinearMap.smul_comp, ← Module.End.mul_eq_comp, one_mul]
    exact C.smul_mem r hf

/-- Membership characterization for `PaperLib.LinearizedRankMetric.leftIdealizer`. -/
@[simp, grind =]
theorem mem_leftIdealizer (C : Submodule K (L →ₗ[K] L)) (φ : L →ₗ[K] L) :
    φ ∈ leftIdealizer C ↔ ∀ f ∈ C, φ ∘ₗ f ∈ C :=
  Iff.rfl

/-- The *right idealizer* of a $K$-linear rank-metric code $C \le \mathrm{End}_K(L)$:
$I_R(C) = \{ \varphi \in \mathrm{End}_K(L) \mid \forall f \in C,\, f \circ \varphi \in C \}$. -/
@[expose] def rightIdealizer (C : Submodule K (L →ₗ[K] L)) : Subalgebra K (L →ₗ[K] L) where
  carrier := { φ : L →ₗ[K] L | ∀ f ∈ C, f ∘ₗ φ ∈ C }
  mul_mem' {φ ψ} hφ hψ f hf := by
    change f ∘ₗ (φ ∘ₗ ψ) ∈ C
    rw [← LinearMap.comp_assoc]
    exact hψ _ (hφ f hf)
  one_mem' f hf := by
    change f ∘ₗ (1 : L →ₗ[K] L) ∈ C
    rw [← Module.End.mul_eq_comp, mul_one]
    exact hf
  add_mem' {φ ψ} hφ hψ f hf := by
    rw [LinearMap.comp_add]
    exact C.add_mem (hφ f hf) (hψ f hf)
  zero_mem' f _ := by
    rw [LinearMap.comp_zero]
    exact C.zero_mem
  algebraMap_mem' r f hf := by
    change f ∘ₗ (r • (1 : L →ₗ[K] L)) ∈ C
    rw [LinearMap.comp_smul, ← Module.End.mul_eq_comp, mul_one]
    exact C.smul_mem r hf

/-- Membership characterization for `PaperLib.LinearizedRankMetric.rightIdealizer`. -/
@[simp, grind =]
theorem mem_rightIdealizer (C : Submodule K (L →ₗ[K] L)) (φ : L →ₗ[K] L) :
    φ ∈ rightIdealizer C ↔ ∀ f ∈ C, f ∘ₗ φ ∈ C :=
  Iff.rfl

private def unitConjRingEquiv {R : Type*} [Ring R] (u : Rˣ) : R ≃+* R where
  toFun x := (u : R) * x * ((u⁻¹ : Rˣ) : R)
  invFun y := ((u⁻¹ : Rˣ) : R) * y * (u : R)
  left_inv x := by simp [mul_assoc]
  right_inv y := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]

private def subalgebraRingEquiv {R : Type*} [Ring R] [Algebra K R]
    {S₁ S₂ : Subalgebra K R} (Φ : R ≃+* R) (hmem : ∀ φ : R, φ ∈ S₂ ↔ Φ φ ∈ S₁) :
    S₁ ≃+* S₂ where
  toFun φ := ⟨Φ.symm φ.1, (hmem (Φ.symm φ.1)).mpr (by simp)⟩
  invFun ψ := ⟨Φ ψ.1, (hmem ψ.1).mp ψ.2⟩
  left_inv φ := Subtype.ext (Φ.apply_symm_apply φ.1)
  right_inv ψ := Subtype.ext (Φ.symm_apply_apply ψ.1)
  map_mul' a b := Subtype.ext (map_mul Φ.symm a.1 b.1)
  map_add' a b := Subtype.ext (map_add Φ.symm a.1 b.1)

/-- Code-equivalent $K$-linear codes have ring-isomorphic left idealizers. -/
theorem leftIdealizer_ringEquiv_of_equiv {C₁ C₂ : Submodule K (L →ₗ[K] L)}
    (h : AreEquivalentCodes K L (C₁ : Set _) (C₂ : Set _)) :
    Nonempty (leftIdealizer C₁ ≃+* leftIdealizer C₂) := by
  rcases h with ⟨f₁, f₂, ρ, hC⟩
  let Φ : (L →ₗ[K] L) ≃+* (L →ₗ[K] L) :=
    (conjAutRingEquiv ρ).trans (unitConjRingEquiv f₁)
  have hmem : ∀ φ : L →ₗ[K] L, φ ∈ leftIdealizer C₂ ↔ Φ φ ∈ leftIdealizer C₁ := by
    intro φ
    simp only [mem_leftIdealizer]
    have hC₁ : ∀ T : L →ₗ[K] L,
        T ∈ C₁ ↔ ∃ g ∈ C₂, (f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L) = T := by
      intro T; rw [← SetLike.mem_coe, hC]; rfl
    have hΦ : ∀ g : L →ₗ[K] L,
        Φ φ ∘ₗ ((f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L)) =
          (f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ (φ ∘ₗ g) ∘ₗ (f₂ : L →ₗ[K] L) := by
      intro g
      dsimp only [Φ, RingEquiv.trans_apply, unitConjRingEquiv, RingEquiv.coe_mk,
        Equiv.coe_fn_mk, conjAutRingEquiv_apply]
      rw [conjAut_comp]
      simp only [← Module.End.mul_eq_comp]
      calc ((f₁ : L →ₗ[K] L) * conjAut ρ φ * ((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L)) *
            ((f₁ : L →ₗ[K] L) * (conjAut ρ g * (f₂ : L →ₗ[K] L)))
          = (f₁ : L →ₗ[K] L) * conjAut ρ φ * (((f₁⁻¹ * f₁ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) *
              conjAut ρ g * (f₂ : L →ₗ[K] L)) := by simp only [Units.val_mul, mul_assoc]
        _ = (f₁ : L →ₗ[K] L) * (conjAut ρ φ * conjAut ρ g * (f₂ : L →ₗ[K] L)) := by
            simp [mul_assoc]
    refine ⟨fun hφ T hT ↦ ?_, fun hψ g hg ↦ ?_⟩
    · obtain ⟨g, hg, rfl⟩ := (hC₁ T).mp hT
      rw [hΦ g]
      exact (hC₁ _).mpr ⟨φ ∘ₗ g, hφ g hg, rfl⟩
    · obtain ⟨g', hg', heq⟩ := (hC₁ _).mp (hψ _ ((hC₁ _).mpr ⟨g, hg, rfl⟩))
      rw [hΦ g] at heq
      rwa [← equiv_map_injective f₁ f₂ ρ heq]
  exact ⟨subalgebraRingEquiv Φ hmem⟩

/-- Code-equivalent $K$-linear codes have ring-isomorphic right idealizers. -/
theorem rightIdealizer_ringEquiv_of_equiv {C₁ C₂ : Submodule K (L →ₗ[K] L)}
    (h : AreEquivalentCodes K L (C₁ : Set _) (C₂ : Set _)) :
    Nonempty (rightIdealizer C₁ ≃+* rightIdealizer C₂) := by
  rcases h with ⟨f₁, f₂, ρ, hC⟩
  let Ψ : (L →ₗ[K] L) ≃+* (L →ₗ[K] L) :=
    (conjAutRingEquiv ρ).trans (unitConjRingEquiv f₂⁻¹)
  have hmem : ∀ φ : L →ₗ[K] L, φ ∈ rightIdealizer C₂ ↔ Ψ φ ∈ rightIdealizer C₁ := by
    intro φ
    simp only [mem_rightIdealizer]
    have hC₁ : ∀ T : L →ₗ[K] L,
        T ∈ C₁ ↔ ∃ g ∈ C₂, (f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L) = T := by
      intro T; rw [← SetLike.mem_coe, hC]; rfl
    have hΨ : ∀ g : L →ₗ[K] L,
        ((f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L)) ∘ₗ Ψ φ =
          (f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ (g ∘ₗ φ) ∘ₗ (f₂ : L →ₗ[K] L) := by
      intro g
      dsimp only [Ψ, RingEquiv.trans_apply, unitConjRingEquiv, RingEquiv.coe_mk,
        Equiv.coe_fn_mk, conjAutRingEquiv_apply]
      rw [conjAut_comp]
      simp only [← Module.End.mul_eq_comp]
      calc ((f₁ : L →ₗ[K] L) * (conjAut ρ g * (f₂ : L →ₗ[K] L))) *
            (((f₂⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) * conjAut ρ φ *
              (((f₂⁻¹)⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L))
          = (f₁ : L →ₗ[K] L) * conjAut ρ g * (((f₂ * f₂⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) *
              conjAut ρ φ * (f₂ : L →ₗ[K] L)) := by simp only [inv_inv, Units.val_mul, mul_assoc]
        _ = (f₁ : L →ₗ[K] L) * (conjAut ρ g * conjAut ρ φ * (f₂ : L →ₗ[K] L)) := by
            simp [mul_assoc]
    refine ⟨fun hφ T hT ↦ ?_, fun hψ g hg ↦ ?_⟩
    · obtain ⟨g, hg, rfl⟩ := (hC₁ T).mp hT
      rw [hΨ g]
      exact (hC₁ _).mpr ⟨g ∘ₗ φ, hφ g hg, rfl⟩
    · obtain ⟨g', hg', heq⟩ := (hC₁ _).mp (hψ _ ((hC₁ _).mpr ⟨g, hg, rfl⟩))
      rw [hΨ g] at heq
      rwa [← equiv_map_injective f₁ f₂ ρ heq]
  exact ⟨subalgebraRingEquiv Ψ hmem⟩

/-- The left idealizer of the trace-adjoint image $C^*$ is ring-isomorphic to the opposite ring
of the right idealizer $I_R(C)$. -/
theorem leftIdealizer_endAdjoint_mulOpposite [FiniteDimensional K L] [IsGalois K L]
    (C : Submodule K (L →ₗ[K] L)) :
    Nonempty (leftIdealizer (C.map (endAdjointLinearEquiv K L).toLinearMap) ≃+*
      (rightIdealizer C)ᵐᵒᵖ) := by
  let C' := C.map (endAdjointLinearEquiv K L).toLinearMap
  have hC' : ∀ T : L →ₗ[K] L, T ∈ C' ↔ endAdjoint K L T ∈ C := by
    intro T
    simp only [C', Submodule.mem_map, LinearEquiv.coe_toLinearMap, endAdjointLinearEquiv_apply]
    exact ⟨fun ⟨g, hg, heq⟩ ↦ by rw [← heq, endAdjoint_adjoint]; exact hg,
      fun h ↦ ⟨endAdjoint K L T, h, endAdjoint_adjoint T⟩⟩
  have hmem : ∀ φ : L →ₗ[K] L, φ ∈ leftIdealizer C' ↔ endAdjoint K L φ ∈ rightIdealizer C := by
    intro φ
    simp only [mem_leftIdealizer, mem_rightIdealizer, hC']
    refine ⟨fun h g hg ↦ ?_, fun h T hT ↦ ?_⟩
    · have h1 := h (endAdjoint K L g) (by rw [endAdjoint_adjoint]; exact hg)
      rwa [endAdjoint_comp, endAdjoint_adjoint] at h1
    · rw [endAdjoint_comp]
      exact h (endAdjoint K L T) hT
  refine ⟨{
    toFun := fun φ ↦ MulOpposite.op ⟨endAdjoint K L φ.1, (hmem φ.1).mp φ.2⟩
    invFun := fun ψ ↦ ⟨endAdjoint K L (MulOpposite.unop ψ).1, (hmem _).mpr (by
      rw [endAdjoint_adjoint]; exact (MulOpposite.unop ψ).2)⟩
    left_inv := fun φ ↦ Subtype.ext (endAdjoint_adjoint φ.1)
    right_inv := fun ψ ↦ MulOpposite.unop_injective (Subtype.ext (endAdjoint_adjoint _))
    map_add' := fun φ₁ φ₂ ↦ MulOpposite.unop_injective (Subtype.ext (endAdjoint_add φ₁.1 φ₂.1))
    map_mul' := fun φ₁ φ₂ ↦ MulOpposite.unop_injective (Subtype.ext (endAdjoint_mul φ₁.1 φ₂.1)) }⟩

end Idealizers

/-- Left multiplication by elements of $L$ embeds $L$ as a subring of $\mathrm{End}_K(L)$. -/
@[expose]
def leftMulRingHom (K L : Type*) [Field K] [Field L] [Algebra K L] : L →+* (L →ₗ[K] L) where
  toFun c := c • (1 : L →ₗ[K] L)
  map_one' := one_smul L (1 : L →ₗ[K] L)
  map_mul' a b := by ext x; simp [mul_assoc]
  map_zero' := zero_smul L (1 : L →ₗ[K] L)
  map_add' a b := add_smul a b (1 : L →ₗ[K] L)

section LeftIdealizerEmbedding

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Left multiplication by $L$ embeds into the left idealizer of any $L$-linear code
$C \le \mathrm{End}_K(L)$. -/
@[expose] def leftIdealizerLeftMul (C : Submodule L (L →ₗ[K] L)) :
    L →+* leftIdealizer (C.restrictScalars K) where
  toFun c := ⟨leftMulRingHom K L c, (mem_leftIdealizer (C.restrictScalars K) _).mpr fun f hf ↦ by
    change (c • (1 : L →ₗ[K] L)) ∘ₗ f ∈ C
    rw [LinearMap.smul_comp, ← Module.End.mul_eq_comp, one_mul]
    exact C.smul_mem c hf⟩
  map_one' := Subtype.ext (leftMulRingHom K L).map_one
  map_mul' a b := Subtype.ext ((leftMulRingHom K L).map_mul a b)
  map_zero' := Subtype.ext (leftMulRingHom K L).map_zero
  map_add' a b := Subtype.ext ((leftMulRingHom K L).map_add a b)

/-- The canonical embedding `leftIdealizerLeftMul C` is injective. -/
theorem leftIdealizerLeftMul_injective (C : Submodule L (L →ₗ[K] L)) :
    Function.Injective (leftIdealizerLeftMul C) := by
  intro a b hab
  have h := DFunLike.congr_fun (Subtype.ext_iff.mp hab) (1 : L)
  change (a • (1 : L →ₗ[K] L)) 1 = (b • (1 : L →ₗ[K] L)) 1 at h
  simpa using h

/-- For any $L$-linear code $C \le \mathrm{End}_K(L)$, $L$ is ring-isomorphic to a subring of the
left idealizer $I_L(C)$. -/
@[expose] noncomputable def leftIdealizerLeftMulEquiv (C : Submodule L (L →ₗ[K] L)) :
    L ≃+* (leftIdealizerLeftMul C).range :=
  RingEquiv.ofBijective (leftIdealizerLeftMul C).rangeRestrict
    ⟨fun _ _ h ↦ leftIdealizerLeftMul_injective C (Subtype.ext_iff.mp h),
     fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

/-- For any $L$-linear code $C \le \mathrm{End}_K(L)$, $|L| \le |I_L(C)|$. -/
theorem natCard_le_natCard_leftIdealizer (C : Submodule L (L →ₗ[K] L)) :
    Nat.card L ≤ Nat.card (leftIdealizer (C.restrictScalars K)) := by
  rcases finite_or_infinite L with hfin | hinf
  · have : Finite L := hfin
    have : Finite K := Finite.of_injective _ (algebraMap K L).injective
    have : Finite (L →ₗ[K] L) := Module.finite_of_finite K
    have : Finite (leftIdealizer (C.restrictScalars K)) := Subtype.finite
    exact Nat.card_le_card_of_injective _ (leftIdealizerLeftMul_injective C)
  · have : Infinite L := hinf
    have : Infinite (leftIdealizer (C.restrictScalars K)) :=
      Infinite.of_injective _ (leftIdealizerLeftMul_injective C)
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

end LeftIdealizerEmbedding

/-! ### 3. Lunardon--Trombetti--Zhou Idealizer Structure for MRD Codes -/

section MRDIdealizers

private lemma finrank_restrictScalars_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    (C : Submodule L (L →ₗ[K] L)) :
    Module.finrank K (C.restrictScalars K) = Module.finrank K C :=
  LinearEquiv.finrank_eq
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

section GeneralExtension

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

private lemma finrank_le_of_ker_ge (S : Submodule K (L →ₗ[K] L)) (U : Submodule K L) {d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ Module.finrank K L)
    (hdist : ∀ T ∈ S, T ≠ 0 → d ≤ endRk T)
    (hker : ∀ T ∈ S, U ≤ LinearMap.ker T) :
    Module.finrank K S ≤
      Module.finrank K L * (Module.finrank K L - d + 1 - Module.finrank K U) := by
  set n := Module.finrank K L
  set u := Module.finrank K U
  by_cases hle : n - d + 1 ≤ u
  · have hbot : S = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro T hT
      by_contra hT0
      have hrk := hdist T hT hT0
      have hrn := LinearMap.finrank_range_add_finrank_ker T
      have hku : u ≤ Module.finrank K (LinearMap.ker T) := Submodule.finrank_mono (hker T hT)
      change endRk T + Module.finrank K (LinearMap.ker T) = n at hrn
      omega
    rw [hbot, finrank_bot]
    exact Nat.zero_le _
  · set m := n - d + 1 - u
    have hm1 : 1 ≤ m := by omega
    obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
    have hUV_sum : u + Module.finrank K V = n := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U V
      rw [hUV.sup_eq_top, hUV.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
      exact h.symm
    have hmv : m ≤ Module.finrank K V := by omega
    let bV := Module.finBasis K V
    let w : Fin m → L := fun i ↦ (bV (Fin.castLE hmv i) : L)
    let Φ : S →ₗ[K] (Fin m → L) :=
      { toFun := fun T j ↦ (T : L →ₗ[K] L) (w j)
        map_add' := fun T₁ T₂ ↦ by ext j; rfl
        map_smul' := fun r T ↦ by ext j; rfl }
    have hker_eq : LinearMap.ker Φ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro T hT
      rw [LinearMap.mem_ker] at hT
      have hw_ker : Submodule.span K (Set.range w) ≤ LinearMap.ker (T : L →ₗ[K] L) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact congrFun hT j
      have hU_ker : U ≤ LinearMap.ker (T : L →ₗ[K] L) := hker T.1 T.2
      have hsup_ker : U ⊔ Submodule.span K (Set.range w) ≤ LinearMap.ker (T : L →ₗ[K] L) :=
        sup_le hU_ker hw_ker
      have hw_leV : Submodule.span K (Set.range w) ≤ V := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact (bV (Fin.castLE hmv j)).2
      have hdisj : U ⊓ Submodule.span K (Set.range w) = ⊥ := by
        refine le_antisymm ?_ bot_le
        calc U ⊓ Submodule.span K (Set.range w) ≤ U ⊓ V := inf_le_inf_left U hw_leV
          _ = ⊥ := hUV.inf_eq_bot
      have hliV : LinearIndependent K (fun j : Fin m ↦ bV (Fin.castLE hmv j)) :=
        bV.linearIndependent.comp (Fin.castLEEmb hmv) (Fin.castLEEmb hmv).injective
      have hli : LinearIndependent K w := hliV.map' V.subtype (Submodule.ker_subtype V)
      have hsp_dim : Module.finrank K (Submodule.span K (Set.range w)) = m := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hsup_dim : Module.finrank K ↥(U ⊔ Submodule.span K (Set.range w)) = n - d + 1 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K (Set.range w))
        rw [hdisj, finrank_bot, add_zero, hsp_dim] at h
        rw [h]
        change u + m = n - d + 1
        omega
      have hker_ge : n - d + 1 ≤ Module.finrank K (LinearMap.ker (T : L →ₗ[K] L)) :=
        hsup_dim ▸ Submodule.finrank_mono hsup_ker
      have hrn := LinearMap.finrank_range_add_finrank_ker (T : L →ₗ[K] L)
      change endRk (T : L →ₗ[K] L) + Module.finrank K (LinearMap.ker (T : L →ₗ[K] L)) = n at hrn
      by_contra hT0
      have hval0 : (T : L →ₗ[K] L) ≠ 0 := fun h0 ↦ hT0 (Subtype.ext h0)
      have hrk := hdist T.1 T.2 hval0
      omega
    have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hker_eq
    have hfin := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm] at hfin
    exact hfin

/-- **Lunardon--Trombetti--Zhou injectivity criterion**: if $C \le \mathrm{End}_K(L)$ has
minimum rank at least $d \ge 2$ and $\dim_K C \ge n(n - d + 1)$ ($n = [L : K]$), then every
nonzero element of the right idealizer $I_R(C)$ is injective (hence invertible) on $L$. -/
theorem injective_of_mem_rightIdealizer_ne_zero (C : Submodule K (L →ₗ[K] L)) {d : ℕ}
    (hd2 : 2 ≤ d) (hdn : d ≤ Module.finrank K L)
    (hdim : Module.finrank K L * (Module.finrank K L - d + 1) ≤ Module.finrank K C)
    (hdist : ∀ T ∈ C, T ≠ 0 → d ≤ endRk T)
    {φ : L →ₗ[K] L} (hφ : φ ∈ rightIdealizer C) (hφ0 : φ ≠ 0) :
    Function.Injective φ := by
  by_contra hinj
  have hker_ne : LinearMap.ker φ ≠ ⊥ := fun h ↦ hinj (LinearMap.ker_eq_bot.mp h)
  have hker_pos : 0 < Module.finrank K (LinearMap.ker φ) :=
    Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hker_ne)
  set n := Module.finrank K L
  set r := endRk φ
  have hr_pos : 0 < r := by
    by_contra! h0
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero h0
    have hbot : LinearMap.range φ = ⊥ := Submodule.finrank_eq_zero.mp hr0
    apply hφ0; ext x
    exact (Submodule.mem_bot K).mp (hbot ▸ LinearMap.mem_range_self φ x)
  have hrn : r + Module.finrank K (LinearMap.ker φ) = n :=
    LinearMap.finrank_range_add_finrank_ker φ
  have hr_lt : r < n := by omega
  let Rφ : C →ₗ[K] C :=
    { toFun := fun f ↦ ⟨f.1 ∘ₗ φ, (mem_rightIdealizer C φ).mp hφ f.1 f.2⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext (LinearMap.add_comp _ _ _)
      map_smul' := fun c f ↦ Subtype.ext (LinearMap.smul_comp _ _ _) }
  let K₁ : Submodule K (L →ₗ[K] L) := (LinearMap.ker Rφ).map C.subtype
  let I₁ : Submodule K (L →ₗ[K] L) := (LinearMap.range Rφ).map C.subtype
  have hK₁_dim : Module.finrank K K₁ ≤ n * (n - d + 1 - r) := by
    refine (finrank_le_of_ker_ge K₁ (LinearMap.range φ) (by omega) hdn ?_ ?_).trans_eq rfl
    · rintro T ⟨f, _, rfl⟩ hT0
      exact hdist f.1 f.2 hT0
    · rintro T ⟨f, hf, rfl⟩ y hy
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
      have hf0 : Rφ f = 0 := LinearMap.mem_ker.mp hf
      exact DFunLike.congr_fun (Subtype.ext_iff.mp hf0) x
  have hI₁_dim : Module.finrank K I₁ ≤ n * (n - d + 1 - (n - r)) := by
    have hker_eq : Module.finrank K (LinearMap.ker φ) = n - r := by omega
    rw [← hker_eq]
    refine finrank_le_of_ker_ge I₁ (LinearMap.ker φ) (by omega) hdn ?_ ?_
    · rintro T ⟨f, _, rfl⟩ hT0
      exact hdist f.1 f.2 hT0
    · rintro T ⟨_, ⟨f, rfl⟩, rfl⟩ x hx
      change (f.1 ∘ₗ φ) x = 0
      rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
  have hsum : Module.finrank K I₁ + Module.finrank K K₁ = Module.finrank K C := by
    rw [Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq]
    exact LinearMap.finrank_range_add_finrank_ker Rφ
  have hbound : (n - d + 1 - (n - r)) + (n - d + 1 - r) ≤ n - d := by omega
  have hmul_le : Module.finrank K C ≤ n * (n - d) := by
    calc Module.finrank K C = Module.finrank K I₁ + Module.finrank K K₁ := hsum.symm
      _ ≤ n * (n - d + 1 - (n - r)) + n * (n - d + 1 - r) := Nat.add_le_add hI₁_dim hK₁_dim
      _ = n * ((n - d + 1 - (n - r)) + (n - d + 1 - r)) := (Nat.mul_add _ _ _).symm
      _ ≤ n * (n - d) := Nat.mul_le_mul_left n hbound
  have hlt : n * (n - d) < n * (n - d + 1) := by
    have hn_pos : 0 < n := Module.finrank_pos
    calc n * (n - d) < n * (n - d) + n := Nat.lt_add_of_pos_right hn_pos
      _ = n * (n - d + 1) := by rw [Nat.mul_add, mul_one]
  omega

/-- Under the MRD rank-dimension hypotheses ($d \ge 2$), the right idealizer $I_R(C)$ is a
domain (and hence a finite-dimensional division algebra over $K$). -/
theorem rightIdealizer_isDomain (C : Submodule K (L →ₗ[K] L)) {d : ℕ}
    (hd2 : 2 ≤ d) (hdn : d ≤ Module.finrank K L)
    (hdim : Module.finrank K L * (Module.finrank K L - d + 1) ≤ Module.finrank K C)
    (hdist : ∀ T ∈ C, T ≠ 0 → d ≤ endRk T) :
    IsDomain (rightIdealizer C) := by
  have hnontriv : Nontrivial (rightIdealizer C) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (DFunLike.congr_fun (Subtype.ext_iff.mp h) (1 : L))⟩⟩
  have hnozd : NoZeroDivisors (rightIdealizer C) :=
    ⟨fun {φ ψ} hmul ↦ by
      by_contra! hne
      rcases hne with ⟨hφ0, hψ0⟩
      have hφ_inj := injective_of_mem_rightIdealizer_ne_zero C hd2 hdn hdim hdist φ.2
        (fun h ↦ hφ0 (Subtype.ext h))
      have hψ_inj := injective_of_mem_rightIdealizer_ne_zero C hd2 hdn hdim hdist ψ.2
        (fun h ↦ hψ0 (Subtype.ext h))
      have h1 : φ.1 (ψ.1 1) = φ.1 (ψ.1 0) := by
        have hcomp : φ.1 ∘ₗ ψ.1 = 0 := Subtype.ext_iff.mp hmul
        calc φ.1 (ψ.1 1) = (φ.1 ∘ₗ ψ.1) 1 := rfl
          _ = 0 := by rw [hcomp, LinearMap.zero_apply]
          _ = φ.1 (ψ.1 0) := by simp
      exact one_ne_zero (hψ_inj (hφ_inj h1))⟩
  exact NoZeroDivisors.to_isDomain _

/-- The right idealizer $I_R(C)$ carries a canonical division-ring structure under the MRD
rank-dimension hypotheses ($d \ge 2$). -/
@[expose, instance_reducible]
noncomputable def rightIdealizerDivisionRing (C : Submodule K (L →ₗ[K] L)) {d : ℕ}
    (hd2 : 2 ≤ d) (hdn : d ≤ Module.finrank K L)
    (hdim : Module.finrank K L * (Module.finrank K L - d + 1) ≤ Module.finrank K C)
    (hdist : ∀ T ∈ C, T ≠ 0 → d ≤ endRk T) :
    DivisionRing (rightIdealizer C) :=
  let _ : IsDomain (rightIdealizer C) := rightIdealizer_isDomain C hd2 hdn hdim hdist
  divisionRingOfFiniteDimensional K (rightIdealizer C)

/-- Over a finite-dimensional Galois extension $L / K$, the left idealizer $I_L(C)$ is a domain
under the MRD rank-dimension hypotheses ($d \ge 2$). -/
theorem leftIdealizer_isDomain [IsGalois K L] (C : Submodule K (L →ₗ[K] L)) {d : ℕ}
    (hd2 : 2 ≤ d) (hdn : d ≤ Module.finrank K L)
    (hdim : Module.finrank K L * (Module.finrank K L - d + 1) ≤ Module.finrank K C)
    (hdist : ∀ T ∈ C, T ≠ 0 → d ≤ endRk T) :
    IsDomain (leftIdealizer C) := by
  let C' := C.map (endAdjointLinearEquiv K L).toLinearMap
  have hdim_C' : Module.finrank K C' = Module.finrank K C := by
    let e := (endAdjointLinearEquiv K L).submoduleMap C
    exact e.finrank_eq.symm
  have hdist' : ∀ T ∈ C', T ≠ 0 → d ≤ endRk T := by
    rintro _ ⟨g, hg, rfl⟩ hg0
    have hg_ne : g ≠ 0 := fun h0 ↦ hg0 (by subst h0; simp)
    change d ≤ endRk (endAdjoint K L g)
    rw [endRk_endAdjoint]
    exact hdist g hg hg_ne
  have hdomR : IsDomain (rightIdealizer C') :=
    rightIdealizer_isDomain C' hd2 hdn (hdim_C'.symm ▸ hdim) hdist'
  let : IsDomain (rightIdealizer C') := hdomR
  have hC'' : C'.map (endAdjointLinearEquiv K L).toLinearMap = C := by
    ext T
    simp only [C', Submodule.mem_map, LinearEquiv.coe_toLinearMap, endAdjointLinearEquiv_apply]
    refine ⟨?_, fun hT ↦ ⟨endAdjoint K L T, ⟨T, hT, rfl⟩, endAdjoint_adjoint T⟩⟩
    rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    rwa [endAdjoint_adjoint]
  obtain ⟨e⟩ := leftIdealizer_endAdjoint_mulOpposite C'
  rw [hC''] at e
  exact e.injective.isDomain e

/-- Over a finite-dimensional Galois extension $L / K$, the left idealizer $I_L(C)$ carries a
canonical division-ring structure under the MRD rank-dimension hypotheses ($d \ge 2$). -/
@[expose, instance_reducible]
noncomputable def leftIdealizerDivisionRing [IsGalois K L] (C : Submodule K (L →ₗ[K] L)) {d : ℕ}
    (hd2 : 2 ≤ d) (hdn : d ≤ Module.finrank K L)
    (hdim : Module.finrank K L * (Module.finrank K L - d + 1) ≤ Module.finrank K C)
    (hdist : ∀ T ∈ C, T ≠ 0 → d ≤ endRk T) :
    DivisionRing (leftIdealizer C) :=
  let _ : IsDomain (leftIdealizer C) := leftIdealizer_isDomain C hd2 hdn hdim hdist
  divisionRingOfFiniteDimensional K (leftIdealizer C)

/-- Over a finite Galois extension $L / K$, the left idealizer of any $L$-linear code $C$ of
$L$-dimension $1 \le k < [L : K]$ with minimum rank at least $[L : K] - k + 1$ equals the
embedded scalar field $\{ c \cdot \mathrm{id} \mid c \in L \}$. -/
theorem leftIdealizerLeftMul_range_eq_top_of_mrd [IsGalois K L]
    (C : Submodule L (L →ₗ[K] L)) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Module.finrank K L)
    (hk : Module.finrank L C = k)
    (hdist : ∀ T ∈ C, T ≠ 0 → Module.finrank K L - k + 1 ≤ endRk T) :
    (leftIdealizerLeftMul C).range = ⊤ := by
  set n := Module.finrank K L
  set d := n - k + 1
  have hd2 : 2 ≤ d := by omega
  have hdn : d ≤ n := by omega
  have hdim : n * (n - d + 1) ≤ Module.finrank K (C.restrictScalars K) := by
    have hmul := Module.finrank_mul_finrank K L C
    rw [hk] at hmul
    have hnd : n - d + 1 = k := by omega
    rw [hnd, finrank_restrictScalars_eq C, hmul]
  let D := leftIdealizer (C.restrictScalars K)
  let : DivisionRing D := leftIdealizerDivisionRing (C.restrictScalars K) hd2 hdn hdim hdist
  let ev₁ : D →ₗ[K] L :=
    { toFun := fun φ ↦ φ.1 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev₁ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ
    by_contra hφ0
    have hinv := congrArg (fun ψ : D ↦ ψ.1 1) (inv_mul_cancel₀ hφ0 : φ⁻¹ * φ = 1)
    change (φ⁻¹ : D).1 (φ.1 1) = (1 : L) at hinv
    have h0 : φ.1 1 = 0 := hφ
    rw [h0, map_zero] at hinv
    exact zero_ne_one hinv
  have hfin_le : Module.finrank K D ≤ n := LinearMap.finrank_le_finrank_of_injective hev_inj
  let ι : L →ₗ[K] D :=
    { toFun := leftIdealizerLeftMul C
      map_add' := fun a b ↦ (leftIdealizerLeftMul C).map_add a b
      map_smul' := fun r a ↦ by
        ext x
        change leftMulRingHom K L (r • a) x = r • (leftMulRingHom K L a x)
        simp [leftMulRingHom, Algebra.smul_def, mul_assoc] }
  have hι_inj : Function.Injective ι := leftIdealizerLeftMul_injective C
  have hrange_dim : Module.finrank K (LinearMap.range ι) = Module.finrank K D := by
    have h1 := LinearMap.finrank_range_of_inj hι_inj
    have h2 := Submodule.finrank_le (LinearMap.range ι)
    omega
  have hrange_top : LinearMap.range ι = ⊤ := Submodule.eq_top_of_finrank_eq hrange_dim
  rw [eq_top_iff]
  intro φ _
  have hmem : φ ∈ LinearMap.range ι := hrange_top ▸ trivial
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hmem
  exact ⟨c, rfl⟩

/-- Under the hypotheses of `leftIdealizerLeftMul_range_eq_top_of_mrd`, `leftIdealizerLeftMul C`
yields a ring isomorphism $L \simeq+* I_L(C)$. -/
@[expose] noncomputable def leftIdealizerEquiv [IsGalois K L]
    (C : Submodule L (L →ₗ[K] L)) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Module.finrank K L)
    (hk : Module.finrank L C = k)
    (hdist : ∀ T ∈ C, T ≠ 0 → Module.finrank K L - k + 1 ≤ endRk T) :
    L ≃+* leftIdealizer (C.restrictScalars K) :=
  let htop := leftIdealizerLeftMul_range_eq_top_of_mrd C hk1 hkn hk hdist
  RingEquiv.ofBijective (leftIdealizerLeftMul C)
    ⟨leftIdealizerLeftMul_injective C, fun φ ↦ by
      have hmem : φ ∈ (leftIdealizerLeftMul C).range := htop ▸ trivial
      exact hmem⟩

end GeneralExtension

section FiniteExtension

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Finite L]

private lemma finrank_eq_of_isMRD (C : Submodule K (L →ₗ[K] L)) (hMRD : IsMRD K L (C : Set _)) :
    Module.finrank K C =
      Module.finrank K L *
        (Module.finrank K L - minRankDist (C : Set (L →ₗ[K] L)) + 1) := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hcardK : 1 < Nat.card K := Finite.one_lt_card
  have h1 : Nat.card C = (Nat.card K) ^ Module.finrank K C :=
    Module.natCard_eq_pow_finrank (K := K) (V := C)
  have h2 : Nat.card (C : Set (L →ₗ[K] L)) =
      (Nat.card K) ^
        (Module.finrank K L * (Module.finrank K L - minRankDist (C : Set (L →ₗ[K] L)) + 1)) :=
    hMRD.2
  change Nat.card C = _ at h2
  rw [h1] at h2
  exact Nat.pow_right_injective hcardK h2

private lemma minRankDist_le_finrank_of_isMRD (C : Submodule K (L →ₗ[K] L))
    (hMRD : IsMRD K L (C : Set _)) :
    minRankDist (C : Set (L →ₗ[K] L)) ≤ Module.finrank K L := by
  have hne_bot : C ≠ ⊥ := by
    intro hbot
    have h1 : Nat.card (C : Set (L →ₗ[K] L)) = 1 := by
      change Nat.card C = 1
      rw [hbot, Nat.card_unique]
    have h2 := hMRD.1
    omega
  obtain ⟨T₀, hT₀, hT₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hle := minRankDist_le hT₀ C.zero_mem hT₀_ne
  rw [sub_zero] at hle
  exact hle.trans (Submodule.finrank_le (LinearMap.range T₀))

/-- **Lunardon--Trombetti--Zhou theorem (right idealizer)**: over finite fields $K \subseteq L$,
the right idealizer $I_R(C)$ of any $K$-linear MRD code $C \le \mathrm{End}_K(L)$ with minimum rank
distance $d \ge 2$ is a field. -/
theorem rightIdealizer_isField_of_isMRD (C : Submodule K (L →ₗ[K] L))
    (hMRD : IsMRD K L (C : Set _)) (hd2 : 2 ≤ minRankDist (C : Set (L →ₗ[K] L))) :
    IsField (rightIdealizer C) := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have : Finite (L →ₗ[K] L) := Module.finite_of_finite K
  have : Finite (rightIdealizer C) := Subtype.finite
  have hdim : Module.finrank K L *
      (Module.finrank K L - minRankDist (C : Set (L →ₗ[K] L)) + 1) ≤ Module.finrank K C :=
    (finrank_eq_of_isMRD C hMRD).symm.le
  have hdn : minRankDist (C : Set (L →ₗ[K] L)) ≤ Module.finrank K L :=
    minRankDist_le_finrank_of_isMRD C hMRD
  have hdist : ∀ T ∈ C, T ≠ 0 → minRankDist (C : Set (L →ₗ[K] L)) ≤ endRk T :=
    fun T hT hT0 ↦ by
      simpa only [sub_zero] using minRankDist_le hT C.zero_mem hT0
  have : IsDomain (rightIdealizer C) := rightIdealizer_isDomain C hd2 hdn hdim hdist
  exact Finite.isDomain_to_isField (rightIdealizer C)

/-- **Lunardon--Trombetti--Zhou theorem (left idealizer)**: over finite fields $K \subseteq L$,
the left idealizer $I_L(C)$ of any $K$-linear MRD code $C \le \mathrm{End}_K(L)$ with minimum rank
distance $d \ge 2$ is a field. -/
theorem leftIdealizer_isField_of_isMRD (C : Submodule K (L →ₗ[K] L))
    (hMRD : IsMRD K L (C : Set _)) (hd2 : 2 ≤ minRankDist (C : Set (L →ₗ[K] L))) :
    IsField (leftIdealizer C) := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have : Finite (L →ₗ[K] L) := Module.finite_of_finite K
  have : Finite (leftIdealizer C) := Subtype.finite
  have hdim : Module.finrank K L *
      (Module.finrank K L - minRankDist (C : Set (L →ₗ[K] L)) + 1) ≤ Module.finrank K C :=
    (finrank_eq_of_isMRD C hMRD).symm.le
  have hdn : minRankDist (C : Set (L →ₗ[K] L)) ≤ Module.finrank K L :=
    minRankDist_le_finrank_of_isMRD C hMRD
  have hdist : ∀ T ∈ C, T ≠ 0 → minRankDist (C : Set (L →ₗ[K] L)) ≤ endRk T :=
    fun T hT hT0 ↦ by
      simpa only [sub_zero] using minRankDist_le hT C.zero_mem hT0
  have : IsDomain (leftIdealizer C) := leftIdealizer_isDomain C hd2 hdn hdim hdist
  exact Finite.isDomain_to_isField (leftIdealizer C)

/-- For an $L$-linear MRD code $C \le \mathrm{End}_K(L)$ of $L$-dimension $1 \le k < [L : K]$
over finite fields $K \subseteq L$, the right idealizer $I_R(C)$ is a field. -/
theorem rightIdealizer_isField_of_isMRD_submodule (C : Submodule L (L →ₗ[K] L)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < Module.finrank K L) (hk : Module.finrank L C = k)
    (hMRD : IsMRD K L (C : Set _)) :
    IsField (rightIdealizer (C.restrictScalars K)) := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have : Finite (L →ₗ[K] L) := Module.finite_of_finite K
  have : Finite (rightIdealizer (C.restrictScalars K)) := Subtype.finite
  have hdist := (isMRD_submodule_iff C hk hk1 hkn.le).mp hMRD
  have hdim : Module.finrank K L * (Module.finrank K L - (Module.finrank K L - k + 1) + 1) ≤
      Module.finrank K (C.restrictScalars K) := by
    have hmul := Module.finrank_mul_finrank K L C
    rw [hk] at hmul
    rw [show Module.finrank K L - (Module.finrank K L - k + 1) + 1 = k by omega,
      finrank_restrictScalars_eq C, hmul]
  have : IsDomain (rightIdealizer (C.restrictScalars K)) :=
    rightIdealizer_isDomain (C.restrictScalars K) (by omega) (by omega) hdim hdist
  exact Finite.isDomain_to_isField (rightIdealizer (C.restrictScalars K))

/-- For an $L$-linear MRD code $C \le \mathrm{End}_K(L)$ of $L$-dimension $1 \le k < [L : K]$
over finite fields $K \subseteq L$, the left idealizer $I_L(C)$ is a field (isomorphic to $L$). -/
theorem leftIdealizer_isField_of_isMRD_submodule (C : Submodule L (L →ₗ[K] L)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < Module.finrank K L) (hk : Module.finrank L C = k)
    (hMRD : IsMRD K L (C : Set _)) :
    IsField (leftIdealizer (C.restrictScalars K)) := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have : Finite (L →ₗ[K] L) := Module.finite_of_finite K
  have : Finite (leftIdealizer (C.restrictScalars K)) := Subtype.finite
  have hdist := (isMRD_submodule_iff C hk hk1 hkn.le).mp hMRD
  have hdim : Module.finrank K L * (Module.finrank K L - (Module.finrank K L - k + 1) + 1) ≤
      Module.finrank K (C.restrictScalars K) := by
    have hmul := Module.finrank_mul_finrank K L C
    rw [hk] at hmul
    rw [show Module.finrank K L - (Module.finrank K L - k + 1) + 1 = k by omega,
      finrank_restrictScalars_eq C, hmul]
  have : IsDomain (leftIdealizer (C.restrictScalars K)) :=
    leftIdealizer_isDomain (C.restrictScalars K) (by omega) (by omega) hdim hdist
  exact Finite.isDomain_to_isField (leftIdealizer (C.restrictScalars K))

end FiniteExtension

end MRDIdealizers

/-! ### 4. Sheekey--Van de Voorde Semilinear Reduction -/

section SemilinearReduction

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Normalizer of left $L$-multiplication**: any invertible $K$-linear endomorphism
$f_1 \in \mathrm{GL}_K(L)$ that conjugates left $L$-multiplication into itself is a scalar
multiple $a \cdot \tau$ of a Galois automorphism $\tau \in \mathrm{Gal}(L / K)$. -/
theorem exists_algEquiv_smul_of_leftMul_normalizes (f₁ : (L →ₗ[K] L)ˣ)
    (hnorm : ∀ c : L, ∃ c' : L,
      (f₁ : L →ₗ[K] L) ∘ₗ (c • (1 : L →ₗ[K] L)) = (c' • (1 : L →ₗ[K] L)) ∘ₗ (f₁ : L →ₗ[K] L)) :
    ∃ (a : Lˣ) (τ : L ≃ₐ[K] L), (f₁ : L →ₗ[K] L) = (a : L) • τ.toLinearMap := by
  have hf₁_inj : Function.Injective (f₁ : L →ₗ[K] L) := fun x y hxy ↦ by
    have h := congrArg ((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) hxy
    change ((f₁⁻¹ * f₁ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) x =
      ((f₁⁻¹ * f₁ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) y at h
    simpa using h
  set a : L := (f₁ : L →ₗ[K] L) 1
  have ha : a ≠ 0 := fun h0 ↦ one_ne_zero (hf₁_inj (h0.trans (map_zero _).symm))
  let au : Lˣ := Units.mk0 a ha
  have hmul : ∀ c x : L, a⁻¹ * (f₁ : L →ₗ[K] L) (c * x) =
      (a⁻¹ * (f₁ : L →ₗ[K] L) c) * (a⁻¹ * (f₁ : L →ₗ[K] L) x) := by
    intro c x
    obtain ⟨c', hc'⟩ := hnorm c
    have h1 := DFunLike.congr_fun hc' 1
    change (f₁ : L →ₗ[K] L) (c * 1) = c' * (f₁ : L →ₗ[K] L) 1 at h1
    rw [mul_one] at h1
    have hc'_eq : c' = (f₁ : L →ₗ[K] L) c * a⁻¹ := by
      rw [h1]
      change c' = c' * a * a⁻¹
      rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
    have hx := DFunLike.congr_fun hc' x
    change (f₁ : L →ₗ[K] L) (c * x) = c' * (f₁ : L →ₗ[K] L) x at hx
    rw [hx, hc'_eq]
    ring
  let τ : L ≃ₐ[K] L :=
    { toFun := fun x ↦ a⁻¹ * (f₁ : L →ₗ[K] L) x
      invFun := fun y ↦ ((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) (a * y)
      left_inv := fun x ↦ by
        change ((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) (a * (a⁻¹ * (f₁ : L →ₗ[K] L) x)) = x
        rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
        change ((f₁⁻¹ * f₁ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) x = x
        simp
      right_inv := fun y ↦ by
        have hcomp : (f₁ : L →ₗ[K] L) (((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) (a * y)) = a * y := by
          change ((f₁ * f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) (a * y) = a * y
          simp
        dsimp only
        rw [hcomp, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      map_mul' := hmul
      map_add' := fun x y ↦ by rw [map_add, mul_add]
      commutes' := fun r ↦ by
        conv_lhs =>
          rw [show algebraMap K L r = r • (1 : L) by simp [Algebra.smul_def], map_smul,
            Algebra.smul_def]
        change a⁻¹ * (algebraMap K L r * a) = algebraMap K L r
        calc a⁻¹ * (algebraMap K L r * a) = (a⁻¹ * a) * algebraMap K L r := by ring
          _ = algebraMap K L r := by rw [inv_mul_cancel₀ ha, one_mul] }
  refine ⟨au, τ, ?_⟩
  ext x
  simp only [LinearMap.smul_apply, smul_eq_mul, AlgEquiv.toLinearMap_apply, AlgEquiv.coe_mk,
    Equiv.coe_fn_mk, τ, au, Units.val_mk0]
  rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]

/-- If $C_1, C_2 \le \mathrm{End}_K(L)$ are $L$-linear codes related by
$C_1 = f_1 \circ \mathrm{conj}_\rho(C_2) \circ f_2$ and
$I_L(C_1) = \{ c \cdot \mathrm{id} \mid c \in L \}$,
then $f_1 = a \cdot \tau$ for some $a \in L^\times$ and $\tau \in \mathrm{Gal}(L / K)$. -/
theorem exists_algEquiv_smul_of_leftIdealizer_eq
    {C₁ C₂ : Submodule L (L →ₗ[K] L)} (f₁ f₂ : (L →ₗ[K] L)ˣ) (ρ : BaseAut K L)
    (hC : (C₁ : Set (L →ₗ[K] L)) =
      (fun g ↦ (f₁ : L →ₗ[K] L) ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L)) '' (C₂ : Set _))
    (hleft : (leftIdealizerLeftMul C₁).range = ⊤) :
    ∃ (a : Lˣ) (τ : L ≃ₐ[K] L), (f₁ : L →ₗ[K] L) = (a : L) • τ.toLinearMap := by
  refine exists_algEquiv_smul_of_leftMul_normalizes f₁ fun d ↦ ?_
  let c : L := ρ.1.symm d
  let φ : L →ₗ[K] L := (f₁ : L →ₗ[K] L) ∘ₗ (d • (1 : L →ₗ[K] L)) ∘ₗ
    ((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L)
  have hφ_mem : φ ∈ leftIdealizer (C₁.restrictScalars K) := by
    rw [mem_leftIdealizer]
    intro T hT
    have hT_set : T ∈ (C₁ : Set (L →ₗ[K] L)) := hT
    rw [hC] at hT_set
    obtain ⟨g, hg, rfl⟩ := hT_set
    change _ ∈ (C₁ : Set (L →ₗ[K] L))
    rw [hC]
    refine ⟨c • g, C₂.smul_mem c hg, ?_⟩
    have hconj : conjAut ρ (c • g) = d • conjAut ρ g := by
      rw [conjAut_smul, RingEquiv.apply_symm_apply]
    dsimp only
    rw [hconj]
    ext x
    simp only [φ, LinearMap.comp_apply, LinearMap.smul_apply, one_apply_eq_self, smul_eq_mul]
    have hinv : ((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L)
        ((f₁ : L →ₗ[K] L) (conjAut ρ g ((f₂ : L →ₗ[K] L) x))) =
        conjAut ρ g ((f₂ : L →ₗ[K] L) x) := by
      change ((f₁⁻¹ * f₁ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) _ = _
      simp
    rw [hinv]
  have hmem_top : (⟨φ, hφ_mem⟩ : leftIdealizer (C₁.restrictScalars K)) ∈
      (leftIdealizerLeftMul C₁).range := hleft ▸ trivial
  obtain ⟨c', hc'⟩ := hmem_top
  refine ⟨c', ?_⟩
  have hφ_eq : leftMulRingHom K L c' = φ := congrArg Subtype.val hc'
  calc (f₁ : L →ₗ[K] L) ∘ₗ (d • (1 : L →ₗ[K] L))
      = φ ∘ₗ (f₁ : L →ₗ[K] L) := by
        ext x
        simp only [φ, LinearMap.comp_apply, LinearMap.smul_apply, one_apply_eq_self, smul_eq_mul]
        have hinv : ((f₁⁻¹ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) ((f₁ : L →ₗ[K] L) x) = x := by
          change ((f₁⁻¹ * f₁ : (L →ₗ[K] L)ˣ) : L →ₗ[K] L) x = x
          simp
        rw [hinv]
    _ = (c' • (1 : L →ₗ[K] L)) ∘ₗ (f₁ : L →ₗ[K] L) := by
        rw [← hφ_eq]; rfl

private lemma image_smul_algEquiv_eq
    {C₁ C₂ : Submodule L (L →ₗ[K] L)} (a : Lˣ) (τ : L ≃ₐ[K] L)
    (f₂ : (L →ₗ[K] L)ˣ) (ρ : BaseAut K L)
    (hC : (C₁ : Set (L →ₗ[K] L)) =
      (fun g ↦ ((a : L) • τ.toLinearMap) ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L)) '' (C₂ : Set _)) :
    (C₁ : Set (L →ₗ[K] L)) =
      (fun g ↦ τ.toLinearMap ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L)) '' (C₂ : Set _) := by
  let c : L := ρ.1.symm (τ.symm (a : L))
  have hc0 : c ≠ 0 := by
    intro h0
    have h1 : τ.symm (a : L) = 0 := by simpa [c] using congrArg ρ.1 h0
    have h2 : (a : L) = 0 := by simpa using congrArg τ h1
    exact a.ne_zero h2
  have hstep : ∀ g : L →ₗ[K] L,
      ((a : L) • τ.toLinearMap) ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L) =
        τ.toLinearMap ∘ₗ conjAut ρ (c • g) ∘ₗ (f₂ : L →ₗ[K] L) := fun g ↦ by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply,
      conjAut_smul, RingEquiv.apply_symm_apply, smul_eq_mul, map_mul, τ.apply_symm_apply, c]
  rw [hC]
  ext T
  simp only [Set.mem_image, SetLike.mem_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨c • g, C₂.smul_mem c hg, (hstep g).symm⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨c⁻¹ • g, C₂.smul_mem c⁻¹ hg, ?_⟩
    rw [hstep (c⁻¹ • g), smul_smul, mul_inv_cancel₀ hc0, one_smul]

private def algEquivToEndUnit (τ : L ≃ₐ[K] L) : (L →ₗ[K] L)ˣ where
  val := τ.toLinearMap
  inv := τ.symm.toLinearMap
  val_inv := by ext x; simp
  inv_val := by ext x; simp

/-- **Sheekey--Van de Voorde semilinear reduction (left-Galois form)**: for $L$-linear MRD
codes $C_1, C_2 \le \mathrm{End}_K(L)$ of $L$-dimension $1 \le k < [L : K]$ over a finite
Galois extension $L / K$, code equivalence holds if and only if
$C_1 = \{ \tau \circ \mathrm{conj}_\rho(g) \circ f_2 \mid g \in C_2 \}$ with left multiplier
$\tau \in \mathrm{Gal}(L / K)$. -/
theorem areEquivalentCodes_mrd_iff_exists_algEquiv_right [FiniteDimensional K L] [IsGalois K L]
    (C₁ C₂ : Submodule L (L →ₗ[K] L)) {k₁ : ℕ}
    (hk₁1 : 1 ≤ k₁) (hk₁n : k₁ < Module.finrank K L) (hk₁ : Module.finrank L C₁ = k₁)
    (hdist₁ : ∀ T ∈ C₁, T ≠ 0 → Module.finrank K L - k₁ + 1 ≤ endRk T) :
    AreEquivalentCodes K L (C₁ : Set _) (C₂ : Set _) ↔
      ∃ (τ : L ≃ₐ[K] L) (f₂ : (L →ₗ[K] L)ˣ) (ρ : BaseAut K L),
        (C₁ : Set (L →ₗ[K] L)) =
          (fun g ↦ τ.toLinearMap ∘ₗ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L)) '' (C₂ : Set _) := by
  refine ⟨fun h ↦ ?_, fun ⟨τ, f₂, ρ, h⟩ ↦ ⟨algEquivToEndUnit τ, f₂, ρ, h⟩⟩
  rcases h with ⟨f₁, f₂, ρ, hC⟩
  have htop := leftIdealizerLeftMul_range_eq_top_of_mrd C₁ hk₁1 hk₁n hk₁ hdist₁
  obtain ⟨a, τ, hf₁⟩ := exists_algEquiv_smul_of_leftIdealizer_eq f₁ f₂ ρ hC htop
  rw [hf₁] at hC
  exact ⟨τ, f₂, ρ, image_smul_algEquiv_eq a τ f₂ ρ hC⟩

/-- **Sheekey--Van de Voorde semilinear reduction (pure semilinear form)**: for $L$-linear MRD
codes $C_1, C_2 \le \mathrm{End}_K(L)$ of $L$-dimension $1 \le k < [L : K]$ over a finite
Galois extension $L / K$, code equivalence holds if and only if
$C_1 = \{ \mathrm{conj}_\rho(g) \circ f_2 \mid g \in C_2 \}$ for some $f_2 \in \mathrm{GL}_K(L)$
and $\rho \in \mathrm{BaseAut}(L / K)$. -/
theorem areEquivalentCodes_mrd_iff_semilinear [FiniteDimensional K L] [IsGalois K L]
    (C₁ C₂ : Submodule L (L →ₗ[K] L)) {k₁ : ℕ}
    (hk₁1 : 1 ≤ k₁) (hk₁n : k₁ < Module.finrank K L) (hk₁ : Module.finrank L C₁ = k₁)
    (hdist₁ : ∀ T ∈ C₁, T ≠ 0 → Module.finrank K L - k₁ + 1 ≤ endRk T) :
    AreEquivalentCodes K L (C₁ : Set _) (C₂ : Set _) ↔
      ∃ (f₂ : (L →ₗ[K] L)ˣ) (ρ : BaseAut K L),
        (C₁ : Set (L →ₗ[K] L)) =
          (fun g ↦ conjAut ρ g ∘ₗ (f₂ : L →ₗ[K] L)) '' (C₂ : Set _) := by
  rw [areEquivalentCodes_mrd_iff_exists_algEquiv_right C₁ C₂ hk₁1 hk₁n hk₁ hdist₁]
  refine ⟨fun ⟨τ, f₂, ρ, h⟩ ↦ ?_, fun ⟨f₂, ρ, h⟩ ↦ ⟨1, f₂, ρ, ?_⟩⟩
  · refine ⟨algEquivToEndUnit τ * f₂, BaseAut.ofAlgEquiv τ * ρ, ?_⟩
    rw [h]
    congr 1
    ext g x
    simp [algEquivToEndUnit, conjAut_mul, BaseAut.coe_ofAlgEquiv]
  · rw [h]
    rfl

end SemilinearReduction

/-! ### 5. Concrete Idealizer Witnesses over $\mathbb{F}_4 / \mathbb{F}_2$ -/

section ConcreteWitnesses

open Polynomial

private noncomputable abbrev gf4PolyId : (ZMod 2)[X] := X ^ 2 + X + 1

private lemma gf4PolyId_natDegree : gf4PolyId.natDegree = 2 := by
  dsimp [gf4PolyId]; rw [add_assoc]; compute_degree!

private lemma gf4PolyId_monic : gf4PolyId.Monic := by
  dsimp [gf4PolyId]; rw [add_assoc]; monicity!

private lemma irreducible_gf4PolyId : Irreducible gf4PolyId := by
  have hdeg := gf4PolyId_natDegree
  rw [gf4PolyId_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  rw [mem_roots gf4PolyId_monic.ne_zero, IsRoot.def] at ha
  have h0 : Polynomial.eval a (X ^ 2 + X + 1 : (ZMod 2)[X]) = 0 := ha
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at h0
  fin_cases a <;> revert h0 <;> decide

private lemma gf4Id_finrank : Module.finrank (ZMod 2) (SplittingField gf4PolyId) = 2 := by
  let K4 := AdjoinRoot gf4PolyId
  have : Fact (Irreducible gf4PolyId) := ⟨irreducible_gf4PolyId⟩
  let β := AdjoinRoot.root gf4PolyId
  have hβ0 : β ^ 2 + β + 1 = 0 := by simpa using AdjoinRoot.eval₂_root gf4PolyId
  have hsplits : Splits (gf4PolyId.map (algebraMap (ZMod 2) K4)) := by
    obtain ⟨q, hq⟩ := (dvd_iff_isRoot.mpr (by rw [IsRoot.def]; simpa using hβ0) :
      (X - C β) ∣ gf4PolyId.map (algebraMap (ZMod 2) K4))
    have hq_ne : q ≠ 0 := by
      rintro rfl; rw [mul_zero] at hq
      exact (gf4PolyId_monic.map (algebraMap (ZMod 2) K4)).ne_zero hq
    have hq_deg : q.natDegree = 1 := by
      have h1 := congrArg Polynomial.natDegree hq
      rw [natDegree_map, gf4PolyId_natDegree, natDegree_mul (X_sub_C_ne_zero β) hq_ne,
        natDegree_X_sub_C] at h1
      omega
    rw [hq]; exact Splits.mul (Splits.X_sub_C β) (Splits.of_natDegree_le_one (by omega))
  have hadj : Algebra.adjoin (ZMod 2) (gf4PolyId.rootSet K4) = ⊤ := by
    rw [eq_top_iff]; intro x hx; clear hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    induction p using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) (Subalgebra.pow_mem _ ?_ n)
      exact Algebra.subset_adjoin ((mem_rootSet_of_ne gf4PolyId_monic.ne_zero).mpr
        (by simpa [aeval_def] using hβ0))
  have his : IsSplittingField (ZMod 2) K4 gf4PolyId := ⟨hsplits, hadj⟩
  let e : K4 ≃ₐ[ZMod 2] SplittingField gf4PolyId := IsSplittingField.algEquiv K4 gf4PolyId
  rw [← e.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis gf4PolyId_monic.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim gf4PolyId_monic.ne_zero, gf4PolyId_natDegree]

/-- Concrete idealizer and semilinear-reduction witness over $\mathbb{F}_4 / \mathbb{F}_2$:
for the $1$-dimensional identity MRD code $C = \mathrm{span}_{\mathbb{F}_4}\{\mathrm{id}\}$,
both $I_L(C)$ and $I_R(C)$ are fields, $I_L(C)$ is exhausted by left $\mathbb{F}_4$-multiplication,
and equivalence with $C$ collapses to semilinear equivalence. -/
theorem exists_mrd_idealizer_witness_gf4 :
    let F4 := SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])
    let C : Submodule F4 (F4 →ₗ[ZMod 2] F4) := Submodule.span F4 {(1 : F4 →ₗ[ZMod 2] F4)}
    IsMRD (ZMod 2) F4 (C : Set _) ∧
      IsField (leftIdealizer (C.restrictScalars (ZMod 2))) ∧
      IsField (rightIdealizer (C.restrictScalars (ZMod 2))) ∧
      (leftIdealizerLeftMul C).range = ⊤ := by
  let F4 := SplittingField gf4PolyId
  have : Finite F4 := Module.finite_of_finite (ZMod 2)
  have hfin : Module.finrank (ZMod 2) F4 = 2 := gf4Id_finrank
  let C : Submodule F4 (F4 →ₗ[ZMod 2] F4) := Submodule.span F4 {(1 : F4 →ₗ[ZMod 2] F4)}
  have hdim : Module.finrank F4 C = 1 := finrank_span_singleton one_ne_zero
  have hdist : ∀ T ∈ C, T ≠ 0 → Module.finrank (ZMod 2) F4 - 1 + 1 ≤ endRk T := by
    intro T hT hT0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hT
    have hc : c ≠ 0 := by rintro rfl; exact hT0 (zero_smul F4 _)
    have hrange : LinearMap.range (c • (1 : F4 →ₗ[ZMod 2] F4)) = ⊤ := by
      rw [eq_top_iff]; intro y _; exact ⟨c⁻¹ * y, by simp [mul_inv_cancel_left₀ hc]⟩
    rw [endRk_def, hrange, finrank_top]
    omega
  have hmrd : IsMRD (ZMod 2) F4 (C : Set _) :=
    (isMRD_submodule_iff C hdim le_rfl (by rw [hfin]; norm_num)).mpr hdist
  refine ⟨hmrd,
    leftIdealizer_isField_of_isMRD_submodule C le_rfl (by rw [hfin]; norm_num) hdim hmrd,
    rightIdealizer_isField_of_isMRD_submodule C le_rfl (by rw [hfin]; norm_num) hdim hmrd,
    leftIdealizerLeftMul_range_eq_top_of_mrd C le_rfl (by rw [hfin]; norm_num) hdim hdist⟩

end ConcreteWitnesses

end PaperLib.LinearizedRankMetric
