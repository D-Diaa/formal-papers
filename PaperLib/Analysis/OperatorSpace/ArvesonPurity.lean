/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import PaperLib.Analysis.OperatorSpace.OperatorSystem
public import PaperLib.Optimization.Conic.RankOneGenerated

import PaperLib.Analysis.OperatorSpace.PointwiseWeakStar
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Cone Purity, Arveson Radon–Nikodym, and Pure Extension Theorem

This module develops Arveson's theory of pure completely positive maps and extreme-ray generators
of matrix and operator cones:

1. **Cone purity (`ConvexCone.IsPure`)**: characterization of extreme-ray generators and `0` in a
   salient `ProperCone` (`ProperCone.isPure_iff_isExtremeRay_or_eq_zero`), and finite-dimensional
   decomposition into nonzero pure elements (`ProperCone.IsSalient.exists_sum_isPure`).
2. **Purity cones on CP maps and operator subsystems**: `CompletelyPositiveMap.cpCone`,
   `CompletelyPositiveMap.IsPure`, `OperatorSubsystem.cpCone`, `OperatorSubsystem.IsPureCP`, and
   `OperatorSubsystem.matrixProperCone`.
3. **Arveson's Radon–Nikodym theorem and Stinespring purity criterion**:
   `CompletelyPositiveMap.dominates_iff_exists_commutant_op`,
   `CompletelyPositiveMap.isPure_iff_isIrreducible_stinespringRep`,
   `CompletelyPositiveMap.isPure_compression_of_isIrreducible`, and boundary/unique-extension
   purity `OperatorSubsystem.isPureCP_of_starAlgEquiv_cstarClosure_eq_top`.
4. **Arveson's pure extension theorem**: `OperatorSubsystem.exists_pure_cp_extension_hilbert` via
   Krein–Milman on the pointwise-ultraweak compact convex extension face.
5. **Base-case and sharpness witnesses**.

## Main declarations

- `ConvexCone.IsPure`, `ConvexCone.isPure_zero`, `ProperCone.isPure_iff_isExtremeRay_or_eq_zero`,
  `ProperCone.IsSalient.exists_sum_isPure`.
- `CompletelyPositiveMap.cpCone`, `CompletelyPositiveMap.IsPure`, `OperatorSubsystem.cpCone`,
  `OperatorSubsystem.IsPureCP`, `OperatorSubsystem.matrixProperCone`,
  `OperatorSubsystem.exists_sum_isPure_matrixProperCone`.
- `CompletelyPositiveMap.dominates_iff_exists_commutant_op`,
  `CompletelyPositiveMap.isPure_iff_isIrreducible_stinespringRep`,
  `CompletelyPositiveMap.isPure_compression_of_isIrreducible`,
  `OperatorSubsystem.isPureCP_of_starAlgEquiv_cstarClosure_eq_top`.
- `OperatorSubsystem.exists_pure_cp_extension_hilbert`.
- `CompletelyPositiveMap.isPure_id_continuousLinearMap`,
  `CompletelyPositiveMap.not_isPure_add_proj_fin_two`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix TensorProduct Topology

/-! ### 1. Cone Purity and Finite-Dimensional Decomposition -/

namespace ConvexCone

section Pure
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- An element `φ` of a real convex cone `C` is **pure** if whenever `ϑ + ω = φ` with `ϑ, ω ∈ C`,
there exists `s ∈ [0, 1]` such that `ϑ = s • φ` and `ω = (1 - s) • φ`. -/
@[expose] def IsPure (C : ConvexCone ℝ E) (φ : E) : Prop :=
  φ ∈ C ∧ ∀ ⦃ϑ ω : E⦄, ϑ ∈ C → ω ∈ C → ϑ + ω = φ →
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ϑ = s • φ ∧ ω = (1 - s) • φ

/-- Definitional unfolding of `ConvexCone.IsPure`. -/
theorem isPure_def (C : ConvexCone ℝ E) (φ : E) :
    C.IsPure φ = (φ ∈ C ∧ ∀ ⦃ϑ ω : E⦄, ϑ ∈ C → ω ∈ C → ϑ + ω = φ →
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ϑ = s • φ ∧ ω = (1 - s) • φ) := rfl

/-- Characterization of `ConvexCone.IsPure`. -/
@[simp, grind =] theorem isPure_iff {C : ConvexCone ℝ E} {φ : E} :
    C.IsPure φ ↔ φ ∈ C ∧ ∀ ⦃ϑ ω : E⦄, ϑ ∈ C → ω ∈ C → ϑ + ω = φ →
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ϑ = s • φ ∧ ω = (1 - s) • φ := Iff.rfl

/-- Every pure element of `C` belongs to `C`. -/
theorem IsPure.mem {C : ConvexCone ℝ E} {φ : E} (hφ : C.IsPure φ) : φ ∈ C := hφ.1

/-- Positive scalar multiples of pure elements remain pure. -/
theorem IsPure.smul {C : ConvexCone ℝ E} {φ : E} (hφ : C.IsPure φ) {c : ℝ} (hc : 0 < c) :
    C.IsPure (c • φ) := by
  refine ⟨C.smul_mem hc hφ.1, fun ϑ ω hϑ hω hsum ↦ ?_⟩
  have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
  have hsum' : c⁻¹ • ϑ + c⁻¹ • ω = φ := by
    rw [← smul_add, hsum, inv_smul_smul₀ hc.ne']
  obtain ⟨s, hs, hϑs, hωs⟩ := hφ.2 (C.smul_mem hc_inv hϑ) (C.smul_mem hc_inv hω) hsum'
  refine ⟨s, hs, ?_, ?_⟩
  · calc ϑ = c • (c⁻¹ • ϑ) := (smul_inv_smul₀ hc.ne' ϑ).symm
      _ = c • (s • φ) := by rw [hϑs]
      _ = s • (c • φ) := smul_comm c s φ
  · calc ω = c • (c⁻¹ • ω) := (smul_inv_smul₀ hc.ne' ω).symm
      _ = c • ((1 - s) • φ) := by rw [hωs]
      _ = (1 - s) • (c • φ) := smul_comm c (1 - s) φ

/-- Purity is hereditary downward to subcones containing the element. -/
theorem IsPure.mono {C₁ C₂ : ConvexCone ℝ E} (hle : C₁ ≤ C₂) {φ : E} (hφ₁ : φ ∈ C₁)
    (hφ₂ : C₂.IsPure φ) : C₁.IsPure φ :=
  ⟨hφ₁, fun _ _ hϑ hω hsum ↦ hφ₂.2 (hle hϑ) (hle hω) hsum⟩

end Pure

/-- In a salient convex cone, `0` is pure. -/
theorem isPure_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {C : ConvexCone ℝ E}
    (hC0 : (0 : E) ∈ C) (hsal : C.Salient) : C.IsPure 0 := by
  refine ⟨hC0, fun ϑ ω hϑ hω hsum ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩⟩
  · have hneg : -ϑ = ω := (eq_neg_of_add_eq_zero_right hsum).symm
    have hϑ0 : ϑ = 0 := by
      by_contra hne
      exact hsal ϑ hϑ hne (hneg ▸ hω)
    simp [hϑ0]
  · have hneg : -ϑ = ω := (eq_neg_of_add_eq_zero_right hsum).symm
    have hϑ0 : ϑ = 0 := by
      by_contra hne
      exact hsal ϑ hϑ hne (hneg ▸ hω)
    have hω0 : ω = 0 := by simpa [hϑ0] using hsum
    simp [hω0]

end ConvexCone

namespace ProperCone

section Purity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a salient proper cone `K`, an element `φ` is pure in `(K : ConvexCone ℝ E)` iff either `φ`
generates an extreme ray of `K` or `φ = 0`. -/
theorem isPure_iff_isExtremeRay_or_eq_zero {K : ProperCone ℝ E} (hK : K.IsSalient) {φ : E} :
    (K : ConvexCone ℝ E).IsPure φ ↔ K.IsExtremeRay φ ∨ φ = 0 := by
  refine ⟨fun hφ ↦ ?_, ?_⟩
  · by_cases h0 : φ = 0
    · exact Or.inr h0
    · left
      rw [ProperCone.isExtremeRay_iff_forall_add_eq hK]
      refine ⟨hφ.1, h0, fun u v hu hv huv ↦ ?_⟩
      obtain ⟨s, hs, hus, hvs⟩ := hφ.2 hu hv huv
      exact ⟨PointedCone.mem_hull_singleton.mpr ⟨s, hs.1, hus.symm⟩,
        PointedCone.mem_hull_singleton.mpr ⟨1 - s, sub_nonneg.mpr hs.2, hvs.symm⟩⟩
  · rintro (hex | rfl)
    · rw [ProperCone.isExtremeRay_iff_forall_add_eq hK] at hex
      refine ⟨hex.1, fun ϑ ω hϑ hω hsum ↦ ?_⟩
      obtain ⟨hu_ray, hv_ray⟩ := hex.2.2 hϑ hω hsum
      obtain ⟨s, hs, hϑs⟩ := PointedCone.mem_hull_singleton.mp hu_ray
      obtain ⟨t, ht, hωt⟩ := PointedCone.mem_hull_singleton.mp hv_ray
      have hst : (s + t) • φ = (1 : ℝ) • φ := by
        rw [add_smul, one_smul, hϑs, hωt, hsum]
      have hst1 : s + t = 1 := smul_left_injective ℝ hex.2.1 hst
      have ht_eq : t = 1 - s := eq_sub_of_add_eq' hst1
      exact ⟨s, ⟨hs, by linarith⟩, hϑs.symm, ht_eq ▸ hωt.symm⟩
    · exact ConvexCone.isPure_zero K.zero_mem
        (ProperCone.isSalient_iff_salient_toConvexCone.mp hK)

/-- Every element of a salient proper cone in a finite-dimensional normed space is a finite sum of
nonzero pure elements of `K`. -/
theorem IsSalient.exists_sum_isPure [FiniteDimensional ℝ E] {K : ProperCone ℝ E}
    (hK : K.IsSalient) {x : E} (hx : x ∈ K) :
    ∃ (m : ℕ) (v : Fin m → E),
      (∀ i, (K : ConvexCone ℝ E).IsPure (v i) ∧ v i ≠ 0) ∧ ∑ i, v i = x := by
  obtain ⟨m, -, v, hv_ext, hv_sum⟩ := hK.exists_sum_isExtremeRay hx
  exact ⟨m, v, fun i ↦ ⟨(isPure_iff_isExtremeRay_or_eq_zero hK).mpr (Or.inl (hv_ext i)),
    (hv_ext i).ne_zero⟩, hv_sum⟩

end Purity

end ProperCone

/-! ### 2. Purity Cones on CP Maps and Concrete Operator Subsystems -/

namespace CompletelyPositiveMap

/-- The convex cone $\mathcal{CP}(A, B)$ of completely positive `ℂ`-linear maps `A →ₗ[ℂ] B`. -/
@[expose] def cpCone (A B : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    ConvexCone ℝ (A →ₗ[ℂ] B) where
  carrier := { φ : A →ₗ[ℂ] B | ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A),
    0 ≤ M → 0 ≤ M.map φ }
  smul_mem' c hc φ hφ k M hM := by
    have hmap : M.map (c • φ) = (c : ℂ) • M.map φ := by
      ext i j; exact Complex.coe_smul c (φ (M i j))
    rw [hmap]
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hφ k M hM)
    let s : ℂ := ((Real.sqrt c : ℝ) : ℂ)
    have hs_star : star s = s := by rw [Complex.star_def, Complex.conj_ofReal]
    have hs_sq : s * s = (c : ℂ) := by
      dsimp only [s]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
    have hprod : star (s • R) * (s • R) = (c : ℂ) • M.map φ := by
      rw [star_smul, hs_star, smul_mul_assoc, mul_smul_comm, smul_smul, hs_sq, ← hR]
    exact hprod ▸ star_mul_self_nonneg (s • R)
  add_mem' φ hφ ψ hψ k M hM := by
    have hmap : M.map (φ + ψ) = M.map φ + M.map ψ := by ext i j; rfl
    rw [hmap]
    exact add_nonneg (hφ k M hM) (hψ k M hM)

@[simp, grind =] theorem mem_cpCone_iff {A B : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {φ : A →ₗ[ℂ] B} :
    φ ∈ cpCone A B ↔ ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A), 0 ≤ M → 0 ≤ M.map φ :=
  Iff.rfl

/-- A completely positive map `Φ : A →CP B` is **pure** if its underlying linear map is pure in
`cpCone A B`. -/
@[expose] def IsPure {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (Φ : A →CP B) : Prop :=
  (cpCone A B).IsPure Φ.toLinearMap

theorem isPure_def {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (Φ : A →CP B) :
    Φ.IsPure = (cpCone A B).IsPure Φ.toLinearMap := rfl

@[simp, grind =] theorem isPure_iff {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {Φ : A →CP B} :
    Φ.IsPure ↔ ∀ (Ψ Θ : A →CP B), (∀ a : A, Ψ a + Θ a = Φ a) →
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ∀ a : A,
        Ψ a = (s : ℂ) • Φ a ∧ Θ a = ((1 - s : ℝ) : ℂ) • Φ a := by
  refine ⟨fun h Ψ Θ hsum ↦ ?_, fun h ↦ ⟨Φ.map_cstarMatrix_nonneg', fun ϑ ω hϑ hω hsum ↦ ?_⟩⟩
  · have hlin : Ψ.toLinearMap + Θ.toLinearMap = Φ.toLinearMap := LinearMap.ext hsum
    obtain ⟨s, hs, hΨ, hΘ⟩ := h.2 Ψ.map_cstarMatrix_nonneg' Θ.map_cstarMatrix_nonneg' hlin
    exact ⟨s, hs, fun a ↦ ⟨by rw [Complex.coe_smul]; exact LinearMap.congr_fun hΨ a,
      by rw [Complex.coe_smul]; exact LinearMap.congr_fun hΘ a⟩⟩
  · let Ψ : A →CP B := ⟨ϑ, hϑ⟩
    let Θ : A →CP B := ⟨ω, hω⟩
    obtain ⟨s, hs, hval⟩ := h Ψ Θ (fun a ↦ LinearMap.congr_fun hsum a)
    refine ⟨s, hs, LinearMap.ext fun a ↦ ?_, LinearMap.ext fun a ↦ ?_⟩
    · rw [LinearMap.smul_apply, ← Complex.coe_smul]; exact (hval a).1
    · rw [LinearMap.smul_apply, ← Complex.coe_smul]; exact (hval a).2

/-- The zero completely positive map is pure. -/
theorem isPure_zero {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    IsPure (⟨0, fun _ M _ ↦ by rw [show M.map (0 : A →ₗ[ℂ] B) = 0 by ext; simp]⟩ : A →CP B) := by
  have hsal : (cpCone A B).Salient := fun φ hφ hne hneg ↦ hne <| LinearMap.ext fun a ↦ by
    obtain ⟨y, hy_nn, -, hy_eq⟩ := CStarAlgebra.exists_sum_four_nonneg a
    have hpos : ∀ b : A, 0 ≤ b → φ b = 0 := fun b hb ↦
      le_antisymm (neg_nonneg.mp (map_nonneg (⟨-φ, hneg⟩ : A →CP B) hb))
        (map_nonneg (⟨φ, hφ⟩ : A →CP B) hb)
    change φ a = 0
    rw [hy_eq, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, hpos _ (hy_nn i), smul_zero]
  exact ConvexCone.isPure_zero (fun _ M _ ↦ by rw [show M.map (0 : A →ₗ[ℂ] B) = 0 by ext; simp])
    hsal

end CompletelyPositiveMap

namespace OperatorSubsystem

section Cones
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- The convex cone of completely positive `ℂ`-linear maps `E →ₗ[ℂ] F` between concrete operator
subsystems. -/
@[expose] def cpCone (E : OperatorSubsystem A) (F : OperatorSubsystem B) :
    ConvexCone ℝ (E →ₗ[ℂ] F) where
  carrier := { φ : E →ₗ[ℂ] F | IsCompletelyPositive φ }
  smul_mem' c hc φ hφ k M hM := by
    have hmap : (M.map (c • φ)).map F.subtype = (c : ℂ) • (M.map φ).map F.subtype := by
      ext i j; exact Complex.coe_smul c (φ (M i j) : B)
    rw [hmap]
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hφ k M hM)
    let s : ℂ := ((Real.sqrt c : ℝ) : ℂ)
    have hs_star : star s = s := by rw [Complex.star_def, Complex.conj_ofReal]
    have hs_sq : s * s = (c : ℂ) := by
      dsimp only [s]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
    have hprod : star (s • R) * (s • R) = (c : ℂ) • (M.map φ).map F.subtype := by
      rw [star_smul, hs_star, smul_mul_assoc, mul_smul_comm, smul_smul, hs_sq, ← hR]
    exact hprod ▸ star_mul_self_nonneg (s • R)
  add_mem' φ hφ ψ hψ k M hM := by
    have hmap : (M.map (φ + ψ)).map F.subtype =
        (M.map φ).map F.subtype + (M.map ψ).map F.subtype := by ext i j; rfl
    rw [hmap]
    exact add_nonneg (hφ k M hM) (hψ k M hM)

@[simp, grind =] theorem mem_cpCone_iff {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {φ : E →ₗ[ℂ] F} : φ ∈ E.cpCone F ↔ IsCompletelyPositive φ := Iff.rfl

/-- A completely positive linear map `φ : E →ₗ[ℂ] F` between operator subsystems is **pure** if
it is pure in `E.cpCone F`. -/
@[expose] def IsPureCP {E : OperatorSubsystem A} {F : OperatorSubsystem B} (φ : E →ₗ[ℂ] F) : Prop :=
  (E.cpCone F).IsPure φ

theorem isPureCP_def {E : OperatorSubsystem A} {F : OperatorSubsystem B} (φ : E →ₗ[ℂ] F) :
    IsPureCP φ = (E.cpCone F).IsPure φ := rfl

@[simp, grind =] theorem isPureCP_iff {E : OperatorSubsystem A} {F : OperatorSubsystem B}
    {φ : E →ₗ[ℂ] F} :
    IsPureCP φ ↔ IsCompletelyPositive φ ∧ ∀ ⦃ϑ ω : E →ₗ[ℂ] F⦄,
      IsCompletelyPositive ϑ → IsCompletelyPositive ω → ϑ + ω = φ →
        ∃ s ∈ Set.Icc (0 : ℝ) 1, ϑ = s • φ ∧ ω = (1 - s) • φ := Iff.rfl

/-- Positive real scalar multiples of pure CP maps between operator subsystems remain pure. -/
theorem IsPureCP.smul {E : OperatorSubsystem A} {F : OperatorSubsystem B} {φ : E →ₗ[ℂ] F}
    (hφ : IsPureCP φ) {c : ℝ} (hc : 0 < c) : IsPureCP (c • φ) :=
  ConvexCone.IsPure.smul hφ hc

/-- The closed proper cone `M_p(E)_+` of positive `p × p` matrices over a concrete operator
subsystem `E : OperatorSubsystem A`. -/
@[expose] def matrixProperCone (E : OperatorSubsystem A) (p : Type*)
    [Fintype p] [DecidableEq p] :
    ProperCone ℝ (E.matrixSubsystem p) where
  carrier := { M : E.matrixSubsystem p | 0 ≤ (M : CStarMatrix p p A) }
  zero_mem' := by change 0 ≤ ((0 : E.matrixSubsystem p) : CStarMatrix p p A); exact le_refl 0
  add_mem' {M N} hM hN := Set.mem_ofPred_eq.mpr (add_nonneg hM hN)
  smul_mem' c {M} hM := by
    rw [Set.mem_ofPred_eq] at hM ⊢
    change 0 ≤ ((c : ℝ) : ℂ) • (M : CStarMatrix p p A)
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    let s : ℂ := ((Real.sqrt c : ℝ) : ℂ)
    have hs_star : star s = s := by rw [Complex.star_def, Complex.conj_ofReal]
    have hs_sq : s * s = ((c : ℝ) : ℂ) := by
      dsimp only [s]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt c.2]
    have hprod : star (s • R) * (s • R) = ((c : ℝ) : ℂ) • (M : CStarMatrix p p A) := by
      rw [star_smul, hs_star, smul_mul_assoc, mul_smul_comm, smul_smul, hs_sq, ← hR]
    exact hprod ▸ star_mul_self_nonneg (s • R)
  isClosed' := CStarAlgebra.isClosed_nonneg.preimage (E.matrixSubsystem p).subtypeCLM.continuous

@[simp, grind =] theorem mem_matrixProperCone_iff {E : OperatorSubsystem A} {p : Type*}
    [Fintype p] [DecidableEq p] {M : E.matrixSubsystem p} :
    M ∈ E.matrixProperCone p ↔ 0 ≤ (M : CStarMatrix p p A) := Iff.rfl

/-- `E.matrixProperCone p` is a salient proper cone. -/
theorem isSalient_matrixProperCone (E : OperatorSubsystem A) (p : Type*) [Fintype p]
    [DecidableEq p] : (E.matrixProperCone p).IsSalient := by
  intro M hM hneg
  rw [mem_matrixProperCone_iff] at hM hneg
  have hzero : (M : CStarMatrix p p A) = 0 := le_antisymm (neg_nonneg.mp hneg) hM
  exact Subtype.ext hzero

/-- In finite dimension, every matrix in `M_p(E)_+` is a finite sum of nonzero pure elements of
`E.matrixProperCone p`. -/
theorem exists_sum_isPure_matrixProperCone [FiniteDimensional ℝ A] (E : OperatorSubsystem A)
    (p : Type*) [Fintype p] [DecidableEq p] {M : E.matrixSubsystem p}
    (hM : 0 ≤ (M : CStarMatrix p p A)) :
    ∃ (m : ℕ) (v : Fin m → E.matrixSubsystem p),
      (∀ i, ((E.matrixProperCone p : ConvexCone ℝ (E.matrixSubsystem p)).IsPure (v i) ∧
        v i ≠ 0)) ∧ ∑ i, v i = M := by
  have _ : FiniteDimensional ℝ (CStarMatrix p p A) :=
    (CStarMatrix.ofMatrixₗ (R := ℝ) (m := p) (n := p) (A := A)).finiteDimensional
  have _ : FiniteDimensional ℝ (E.matrixSubsystem p) := FiniteDimensional.of_injective
    ((E.matrixSubsystem p).subtype.restrictScalars ℝ) Subtype.coe_injective
  exact (E.isSalient_matrixProperCone p).exists_sum_isPure (mem_matrixProperCone_iff.mpr hM)

end Cones

end OperatorSubsystem

/-! ### 3. Arveson Radon–Nikodym and Stinespring Purity Criterion -/

namespace CompletelyPositiveMap

section RadonNikodym
universe u v
variable {A : Type u} {H : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma stinespringNorm_sq (Φ : A →CP (H →L[ℂ] H)) (z : A ⊗[ℂ] H) :
    ‖Φ.toPreStinespring z‖ ^ 2 = (stinespringForm Φ z z).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change ((Φ.preStinespringCore).inner (Φ.toPreStinespring z) (Φ.toPreStinespring z)).re = _
  rw [Φ.preStinespringCore_inner_def, Φ.toPreStinespring.symm_apply_apply]

private lemma stinespringForm_add_eq {Ψ D Φ : A →CP (H →L[ℂ] H)}
    (hsum : ∀ a : A, Ψ a + D a = Φ a) (z w : A ⊗[ℂ] H) :
    stinespringForm Φ z w = stinespringForm Ψ z w + stinespringForm D z w := by
  induction z using TensorProduct.inductionOn generalizing w with
  | tmul a ξ =>
    induction w using TensorProduct.inductionOn with
    | tmul b η => simp only [stinespringForm_tmul, ← hsum, add_apply, inner_add_right]
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]; ring
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, LinearMap.add_apply, hz₁, hz₂]; ring

private lemma norm_toPreStinespring_le_of_add_eq {Ψ D Φ : A →CP (H →L[ℂ] H)}
    (hsum : ∀ a : A, Ψ a + D a = Φ a) (z : A ⊗[ℂ] H) :
    ‖Ψ.toPreStinespring z‖ ≤ ‖Φ.toPreStinespring z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [stinespringNorm_sq Ψ z, stinespringNorm_sq Φ z, stinespringForm_add_eq hsum z z,
    Complex.add_re]
  have hD : 0 ≤ (stinespringForm D z z).re := by
    rw [← stinespringNorm_sq D z]; exact sq_nonneg _
  linarith

private def stinespringIntertwiner {Ψ D Φ : A →CP (H →L[ℂ] H)}
    (hsum : ∀ a : A, Ψ a + D a = Φ a) :
    Φ.StinespringSpace →L[ℂ] Ψ.StinespringSpace :=
  (LinearMap.mkContinuous
    (Ψ.toPreStinespring.toLinearMap.comp Φ.toPreStinespring.symm.toLinearMap) 1 fun x ↦ by
      simpa [one_mul] using
        norm_toPreStinespring_le_of_add_eq hsum (Φ.toPreStinespring.symm x)).completion

private lemma stinespringIntertwiner_coe {Ψ D Φ : A →CP (H →L[ℂ] H)}
    (hsum : ∀ a : A, Ψ a + D a = Φ a) (z : A ⊗[ℂ] H) :
    stinespringIntertwiner hsum (Φ.toStinespringSpace z) = Ψ.toStinespringSpace z := by
  simp [stinespringIntertwiner, toStinespringSpace_def]

private lemma norm_stinespringIntertwiner_le_one {Ψ D Φ : A →CP (H →L[ℂ] H)}
    (hsum : ∀ a : A, Ψ a + D a = Φ a) : ‖stinespringIntertwiner hsum‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  refine Φ.denseRange_toStinespringSpace.induction_on v
    (isClosed_le (continuous_norm.comp (stinespringIntertwiner hsum).continuous) continuous_norm)
    fun z ↦ ?_
  rw [stinespringIntertwiner_coe, toStinespringSpace_def, toStinespringSpace_def,
    UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  exact norm_toPreStinespring_le_of_add_eq hsum z

private lemma stinespringIntertwiner_intertwines {Ψ D Φ : A →CP (H →L[ℂ] H)}
    (hsum : ∀ a : A, Ψ a + D a = Φ a) (a : A) :
    stinespringIntertwiner hsum ∘L Φ.stinespringRep a =
      Ψ.stinespringRep a ∘L stinespringIntertwiner hsum := by
  ext v
  refine Φ.denseRange_toStinespringSpace.induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul b ξ =>
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Φ.stinespringRep_apply_toStinespringSpace_tmul, stinespringIntertwiner_coe,
      stinespringIntertwiner_coe, Ψ.stinespringRep_apply_toStinespringSpace_tmul]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

private lemma adjoint_comp_self_commutant {Ψ D Φ : A →CP (H →L[ℂ] H)}
    (hsum : ∀ a : A, Ψ a + D a = Φ a) :
    (stinespringIntertwiner hsum).adjoint ∘L stinespringIntertwiner hsum ∈
      Φ.stinespringRep.toNonUnitalStarAlgHom.commutant := by
  rw [NonUnitalStarAlgHom.mem_commutant_iff]
  intro a
  let J := stinespringIntertwiner hsum
  have hint := stinespringIntertwiner_intertwines hsum
  have h1 : J.adjoint ∘L J ∘L Φ.stinespringRep a = J.adjoint ∘L Ψ.stinespringRep a ∘L J := by
    rw [hint a]
  have h2 : J.adjoint ∘L Ψ.stinespringRep a ∘L J =
      (J.adjoint ∘L Ψ.stinespringRep (star a) ∘L J).adjoint := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, star_star, ContinuousLinearMap.comp_assoc]
  have h3 : (J.adjoint ∘L Ψ.stinespringRep (star a) ∘L J).adjoint =
      (J.adjoint ∘L J ∘L Φ.stinespringRep (star a)).adjoint := by rw [hint (star a)]
  have h4 : (J.adjoint ∘L J ∘L Φ.stinespringRep (star a)).adjoint =
      Φ.stinespringRep a ∘L J.adjoint ∘L J := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, star_star, ContinuousLinearMap.comp_assoc]
  change (J.adjoint ∘L J) ∘L Φ.stinespringRep a = Φ.stinespringRep a ∘L (J.adjoint ∘L J)
  rw [ContinuousLinearMap.comp_assoc]
  exact ((h1.trans h2).trans h3).trans h4

/-- **Arveson's Radon–Nikodym Theorem**: `Ψ` is dominated by `Φ` (`∃ D : A →CP B(H), Ψ + D = Φ`)
iff `Ψ` is implemented by a commutant contraction `T ∈ Φ.stinespringRep.commutant` (`0 ≤ T ≤ 1`)
via `Ψ a = V_Φ† ∘L T ∘L π_Φ(a) ∘L V_Φ`. -/
theorem dominates_iff_exists_commutant_op (Φ Ψ : A →CP (H →L[ℂ] H)) :
    (∃ D : A →CP (H →L[ℂ] H), ∀ a : A, Ψ a + D a = Φ a) ↔
      ∃ T ∈ Φ.stinespringRep.toNonUnitalStarAlgHom.commutant, 0 ≤ T ∧ T ≤ 1 ∧
        ∀ a : A, Ψ a = Φ.stinespringOp.adjoint.comp ((T.comp (Φ.stinespringRep a)).comp
          Φ.stinespringOp) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨D, hsum⟩
    let J := stinespringIntertwiner hsum
    let T := J.adjoint ∘L J
    have hT0 : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self J)
    have hT1 : T ≤ 1 := by
      rw [← CStarAlgebra.norm_le_one_iff_of_nonneg T hT0]
      have hJ := norm_stinespringIntertwiner_le_one hsum
      calc ‖T‖ ≤ ‖J.adjoint‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖J‖ * ‖J‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ 1 * 1 := mul_le_mul hJ hJ (norm_nonneg J) zero_le_one
        _ = 1 := one_mul 1
    refine ⟨T, adjoint_comp_self_commutant hsum, hT0, hT1, fun a ↦ ?_⟩
    ext η; refine ext_inner_left ℂ fun ξ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    calc ⟪ξ, Ψ a η⟫_ℂ
        = ⟪ξ, Ψ (star (1 : A) * a) η⟫_ℂ := by rw [star_one, one_mul]
      _ = ⟪Ψ.toStinespringSpace (1 ⊗ₜ[ℂ] ξ), Ψ.toStinespringSpace (a ⊗ₜ[ℂ] η)⟫_ℂ :=
          (Ψ.inner_toStinespringSpace_tmul 1 a ξ η).symm
      _ = ⟪J (Φ.toStinespringSpace (1 ⊗ₜ[ℂ] ξ)), J (Φ.toStinespringSpace (a ⊗ₜ[ℂ] η))⟫_ℂ := by
          rw [stinespringIntertwiner_coe, stinespringIntertwiner_coe]
      _ = ⟪Φ.stinespringOp ξ, (J.adjoint ∘L J) (Φ.stinespringRep a (Φ.stinespringOp η))⟫_ℂ := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
            Φ.stinespringOp_apply, Φ.stinespringRep_apply_stinespringOp]
  · rintro ⟨T, hTcomm, hT0, hT1, hΨ_eq⟩
    let R : Φ.StinespringSpace →L[ℂ] Φ.StinespringSpace := CFC.sqrt T
    let S : Φ.StinespringSpace →L[ℂ] Φ.StinespringSpace := CFC.sqrt (1 - T)
    have hR_comm (a : A) : Commute R (Φ.stinespringRep a) := by
      rw [show R = cfc (⇑NNReal.sqrt) T from CFC.sqrt_eq_cfc]
      exact Commute.cfc_nnreal (NonUnitalStarAlgHom.mem_commutant_iff.mp hTcomm a) NNReal.sqrt
    have hS_comm (a : A) : Commute S (Φ.stinespringRep a) := by
      rw [show S = cfc (⇑NNReal.sqrt) (1 - T) from CFC.sqrt_eq_cfc]
      have h1Tc : Commute (1 - T) (Φ.stinespringRep a) :=
        (Commute.one_left _).sub_left (NonUnitalStarAlgHom.mem_commutant_iff.mp hTcomm a)
      exact h1Tc.cfc_nnreal NNReal.sqrt
    have hR_adj : R.adjoint = R := by
      rw [← ContinuousLinearMap.star_eq_adjoint, (CFC.sqrt_nonneg T).isSelfAdjoint.star_eq]
    have hS_adj : S.adjoint = S := by
      rw [← ContinuousLinearMap.star_eq_adjoint, (CFC.sqrt_nonneg (1 - T)).isSelfAdjoint.star_eq]
    let D := CStarAlgebra.compressionCP Φ.stinespringRep.toNonUnitalStarAlgHom
      (S.comp Φ.stinespringOp)
    refine ⟨D, fun a ↦ ?_⟩
    rw [hΨ_eq a]
    have hD_eq : D a = Φ.stinespringOp.adjoint.comp
        (((1 - T).comp (Φ.stinespringRep a)).comp Φ.stinespringOp) := by
      rw [CStarAlgebra.compressionCP_apply]
      ext ξ
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_comp, hS_adj]
      have hS2 : S * S = 1 - T := CFC.sqrt_mul_sqrt_self (1 - T) (sub_nonneg.mpr hT1)
      have hmid : S ((Φ.stinespringRep a) (S (Φ.stinespringOp ξ))) =
          ((1 - T) ((Φ.stinespringRep a) (Φ.stinespringOp ξ))) := by
        have h' := congrArg (fun Z : Φ.StinespringSpace →L[ℂ] Φ.StinespringSpace ↦
          Z (Φ.stinespringOp ξ))
          (by rw [(hS_comm a).symm.eq, ← mul_assoc, hS2] :
            S * (Φ.stinespringRep a * S) = (1 - T) * Φ.stinespringRep a)
        exact h'
      change Φ.stinespringOp.adjoint (S ((Φ.stinespringRep a) (S (Φ.stinespringOp ξ)))) =
        Φ.stinespringOp.adjoint ((1 - T) ((Φ.stinespringRep a) (Φ.stinespringOp ξ)))
      rw [hmid]
    rw [hD_eq]
    ext ξ
    simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, ← map_add]
    rw [← Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp a]
    simp only [ContinuousLinearMap.comp_apply]
    congr 1
    abel

/-- **Arveson's Stinespring Purity Criterion** (`[Arveson 1969, Cor 1.4.3]`): a nonzero completely
positive map `Φ : A →CP (H →L[ℂ] H)` is pure iff its minimal Stinespring representation
`Φ.stinespringRep` is irreducible. -/
theorem isPure_iff_isIrreducible_stinespringRep {Φ : A →CP (H →L[ℂ] H)}
    (hΦ0 : Φ.toLinearMap ≠ 0) :
    Φ.IsPure ↔ Φ.stinespringRep.IsIrreducible := by
  have hnt : Nontrivial Φ.StinespringSpace := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hΦ0; ext a ξ
    change Φ a ξ = (0 : A →ₗ[ℂ] (H →L[ℂ] H)) a ξ
    rw [← Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp a]
    have hzero : Φ.stinespringRep a (Φ.stinespringOp ξ) = 0 := Subsingleton.elim _ 0
    simp only [ContinuousLinearMap.comp_apply, hzero, map_zero]; rfl
  have hrep0 : Φ.stinespringRep.toNonUnitalStarAlgHom ≠ 0 := fun h0 ↦ by
    apply hΦ0; ext a ξ
    change Φ a ξ = (0 : A →ₗ[ℂ] (H →L[ℂ] H)) a ξ
    rw [← Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp a]
    have h0' : Φ.stinespringRep.toNonUnitalStarAlgHom a = 0 := by rw [h0]; rfl
    change Φ.stinespringOp.adjoint ((Φ.stinespringRep.toNonUnitalStarAlgHom a)
      (Φ.stinespringOp ξ)) = 0
    rw [h0']; simp
  rw [StarAlgHom.isIrreducible_iff,
    NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot]
  refine ⟨fun hpure ↦ ⟨hrep0, ?_⟩, fun ⟨_, hcomm⟩ ↦ ?_⟩
  · refine NonUnitalStarAlgHom.eq_bot_of_projections_trivial fun P hP hproj ↦ ?_
    have hP1 : P ≤ 1 := sub_nonneg.mp hproj.one_sub.nonneg
    have hP_comm (a : A) : P * (Φ.stinespringRep a) = (Φ.stinespringRep a) * P :=
      NonUnitalStarAlgHom.mem_commutant_iff.mp hP a
    let Ψ := CStarAlgebra.compressionCP Φ.stinespringRep.toNonUnitalStarAlgHom
      (P.comp Φ.stinespringOp)
    let Θ := CStarAlgebra.compressionCP Φ.stinespringRep.toNonUnitalStarAlgHom
      ((1 - P).comp Φ.stinespringOp)
    have hP_adj : P.adjoint = P := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hproj.isSelfAdjoint.star_eq]
    have h1P_adj : (1 - P).adjoint = 1 - P := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hproj.one_sub.isSelfAdjoint.star_eq]
    have hP_comp_rep (a : A) :
        P.comp ((Φ.stinespringRep a).comp P) = P.comp (Φ.stinespringRep a) := by
      ext v
      change (P * Φ.stinespringRep a * P) v = (P * Φ.stinespringRep a) v
      rw [mul_assoc, ← hP_comm a, ← mul_assoc, hproj.isIdempotentElem.eq]
    have h1P_comp_rep (a : A) :
        (1 - P).comp ((Φ.stinespringRep a).comp (1 - P)) =
          (1 - P).comp (Φ.stinespringRep a) := by
      have h1P_comm : (1 - P) * (Φ.stinespringRep a) = (Φ.stinespringRep a) * (1 - P) :=
        NonUnitalStarAlgHom.mem_commutant_iff.mp (sub_mem (one_mem _) hP) a
      ext v
      change ((1 - P) * Φ.stinespringRep a * (1 - P)) v = ((1 - P) * Φ.stinespringRep a) v
      rw [mul_assoc, ← h1P_comm, ← mul_assoc, hproj.one_sub.isIdempotentElem.eq]
    have hsum : ∀ a : A, Ψ a + Θ a = Φ a := fun a ↦ by
      rw [← Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp a]
      ext ξ
      simp only [Ψ, Θ, add_apply, CStarAlgebra.compressionCP_apply,
        ContinuousLinearMap.adjoint_comp, hP_adj, h1P_adj]
      have hΨ_simp : Φ.stinespringOp.adjoint (P ((Φ.stinespringRep a) (P (Φ.stinespringOp ξ)))) =
          Φ.stinespringOp.adjoint (P ((Φ.stinespringRep a) (Φ.stinespringOp ξ))) := by
        congr 1
        exact DFunLike.congr_fun (hP_comp_rep a) (Φ.stinespringOp ξ)
      have hΘ_simp :
          Φ.stinespringOp.adjoint ((1 - P) ((Φ.stinespringRep a) ((1 - P) (Φ.stinespringOp ξ)))) =
            Φ.stinespringOp.adjoint ((1 - P) ((Φ.stinespringRep a) (Φ.stinespringOp ξ))) := by
        congr 1
        exact DFunLike.congr_fun (h1P_comp_rep a) (Φ.stinespringOp ξ)
      change Φ.stinespringOp.adjoint (P ((Φ.stinespringRep a) (P (Φ.stinespringOp ξ)))) +
          Φ.stinespringOp.adjoint
            ((1 - P) ((Φ.stinespringRep a) ((1 - P) (Φ.stinespringOp ξ)))) =
        Φ.stinespringOp.adjoint ((Φ.stinespringRep a) (Φ.stinespringOp ξ))
      rw [hΨ_simp, hΘ_simp, ← map_add]
      congr 1
      simp only [sub_apply, one_apply_eq_self, add_sub_cancel]
    obtain ⟨s, hs, hst⟩ := isPure_iff.mp hpure Ψ Θ hsum
    have hP_tmul (a b : A) (ξ η : H) :
        ⟪Φ.toStinespringSpace (a ⊗ₜ[ℂ] ξ), P (Φ.toStinespringSpace (b ⊗ₜ[ℂ] η))⟫_ℂ =
          (s : ℂ) * ⟪Φ.toStinespringSpace (a ⊗ₜ[ℂ] ξ), Φ.toStinespringSpace (b ⊗ₜ[ℂ] η)⟫_ℂ := by
      have hP_lhs : ⟪Φ.toStinespringSpace (a ⊗ₜ[ℂ] ξ),
          P (Φ.toStinespringSpace (b ⊗ₜ[ℂ] η))⟫_ℂ = ⟪ξ, Ψ (star a * b) η⟫_ℂ := by
        rw [← Φ.stinespringRep_apply_stinespringOp a ξ,
          ← Φ.stinespringRep_apply_stinespringOp b η]
        have hinner : ⟪(Φ.stinespringRep a) (Φ.stinespringOp ξ),
            P ((Φ.stinespringRep b) (Φ.stinespringOp η))⟫_ℂ =
            ⟪Φ.stinespringOp ξ, ((Φ.stinespringRep a).adjoint.comp
              (P.comp (Φ.stinespringRep b))) (Φ.stinespringOp η)⟫_ℂ := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.adjoint_inner_right]
        rw [hinner]
        have hop : (Φ.stinespringRep a).adjoint.comp (P.comp (Φ.stinespringRep b)) =
            P.comp ((Φ.stinespringRep (star a * b)).comp P) := by
          ext v
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
          change ((Φ.stinespringRep (star a) * P) * Φ.stinespringRep b) v =
            (P * Φ.stinespringRep (star a * b) * P) v
          rw [← hP_comm (star a), mul_assoc, ← map_mul]
          symm
          rw [mul_assoc, ← hP_comm (star a * b), ← mul_assoc, hproj.isIdempotentElem.eq]
        rw [hop]
        simp only [Ψ, CStarAlgebra.compressionCP_apply, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.comp_apply, hP_adj]
        rw [← ContinuousLinearMap.adjoint_inner_right]; rfl
      rw [hP_lhs, (hst (star a * b)).1, smul_apply, inner_smul_right,
        Φ.inner_toStinespringSpace_tmul]
    have hP_tensor (z₁ z₂ : A ⊗[ℂ] H) :
        ⟪Φ.toStinespringSpace z₁, P (Φ.toStinespringSpace z₂)⟫_ℂ =
          (s : ℂ) * ⟪Φ.toStinespringSpace z₁, Φ.toStinespringSpace z₂⟫_ℂ := by
      induction z₁ using TensorProduct.inductionOn generalizing z₂ with
      | tmul a ξ =>
        induction z₂ using TensorProduct.inductionOn with
        | tmul b η => exact hP_tmul a b ξ η
        | add _ _ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]; ring
      | add _ _ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]; ring
    have hP_eq : P = (s : ℂ) • (1 : Φ.StinespringSpace →L[ℂ] Φ.StinespringSpace) := by
      apply ContinuousLinearMap.ext; intro v
      refine ext_inner_left ℂ fun u ↦ ?_
      refine Φ.denseRange_toStinespringSpace.induction_on u
        (isClosed_eq (Continuous.inner continuous_id continuous_const)
          (Continuous.inner continuous_id continuous_const)) fun z₁ ↦ ?_
      refine Φ.denseRange_toStinespringSpace.induction_on v
        (isClosed_eq (Continuous.inner continuous_const P.continuous)
          (Continuous.inner continuous_const
            ((s : ℂ) • (1 : Φ.StinespringSpace →L[ℂ] Φ.StinespringSpace)).continuous))
        fun z₂ ↦ ?_
      rw [hP_tensor z₁ z₂, smul_apply, one_apply_eq_self, inner_smul_right]
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Φ.StinespringSpace)
    have hs_idem : (s : ℂ) * (s : ℂ) = (s : ℂ) := by
      have hid := hproj.isIdempotentElem.eq
      rw [hP_eq] at hid
      have hidv := DFunLike.congr_fun hid v₀
      simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, smul_smul] at hidv
      exact smul_left_injective ℂ hv₀ hidv
    rcases mul_eq_zero.mp (show (s : ℂ) * ((s : ℂ) - 1) = 0 by linear_combination hs_idem) with
      hs0 | hs1
    · left; rw [hP_eq, hs0, zero_smul]
    · right; rw [hP_eq, sub_eq_zero.mp hs1, one_smul]
  · rw [isPure_iff]
    intro Ψ Θ hsum
    obtain ⟨T, hTcomm, hT0, hT1, hΨ_eq⟩ :=
      (dominates_iff_exists_commutant_op Φ Ψ).mp ⟨Θ, hsum⟩
    have hTbot : T ∈ (⊥ : VonNeumannAlgebra Φ.StinespringSpace) := hcomm ▸ hTcomm
    rw [VonNeumannAlgebra.mem_bot] at hTbot
    obtain ⟨c, hc⟩ := hTbot
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Φ.StinespringSpace)
    have hT_eq : T = c • (1 : Φ.StinespringSpace →L[ℂ] Φ.StinespringSpace) := by
      rw [← hc, Algebra.algebraMap_eq_smul_one]
    have hre_bounds : c = (c.re : ℂ) ∧ 0 ≤ c.re ∧ c.re ≤ 1 := by
      have h0v : 0 ≤ ⟪v₀, T v₀⟫_ℂ :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hT0).inner_nonneg_right v₀
      have h1v : 0 ≤ ⟪v₀, (1 - T) v₀⟫_ℂ :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hT1)).inner_nonneg_right v₀
      rw [hT_eq, smul_apply, one_apply_eq_self, inner_smul_right,
        inner_self_eq_norm_sq_to_K, ← map_pow, Complex.coe_algebraMap] at h0v
      simp only [sub_apply, one_apply_eq_self, hT_eq, smul_apply] at h1v
      rw [show v₀ - c • v₀ = (1 - c) • v₀ by rw [sub_smul, one_smul], inner_smul_right,
        inner_self_eq_norm_sq_to_K, ← map_pow, Complex.coe_algebraMap] at h1v
      have hnorm2 : 0 < ‖v₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv₀) 2
      obtain ⟨h0re, h0im⟩ := Complex.nonneg_iff.mp h0v
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h0re
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at h0im
      have hc_im : c.im = 0 := (mul_eq_zero.mp h0im.symm).resolve_right hnorm2.ne'
      have hc_re0 : 0 ≤ c.re := nonneg_of_mul_nonneg_left h0re hnorm2
      obtain ⟨h1re, _⟩ := Complex.nonneg_iff.mp h1v
      rw [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero] at h1re
      have hc_re1 : c.re ≤ 1 := by
        linarith [nonneg_of_mul_nonneg_left h1re hnorm2]
      exact ⟨Complex.ext rfl hc_im, hc_re0, hc_re1⟩
    refine ⟨c.re, ⟨hre_bounds.2.1, hre_bounds.2.2⟩, fun a ↦ ?_⟩
    have hΨa : Ψ a = (c.re : ℂ) • Φ a := by
      rw [hΨ_eq a, hT_eq, ← hre_bounds.1]
      ext ξ
      simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, map_smul]
      rw [← Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp a]
      rfl
    refine ⟨hΨa, ?_⟩
    have hΘa : Θ a = Φ a - Ψ a := eq_sub_of_add_eq' (hsum a)
    rw [hΘa, hΨa, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]

/-- Every compression `a ↦ w† ∘L π(a) ∘L w` of an irreducible representation
`π : A →⋆ₐ[ℂ] (K →L[ℂ] K)` is a pure completely positive map. -/
theorem isPure_compression_of_isIrreducible {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (π : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hπ : π.IsIrreducible) (w : H →L[ℂ] K) :
    (CStarAlgebra.compressionCP π.toNonUnitalStarAlgHom w).IsPure := by
  let Φ := CStarAlgebra.compressionCP π.toNonUnitalStarAlgHom w
  by_cases hΦ0 : Φ.toLinearMap = 0
  · rw [isPure_def, hΦ0]
    exact isPure_zero
  · rw [isPure_iff_isIrreducible_stinespringRep hΦ0]
    let D : CStarAlgebra.StinespringDilation Φ.toLinearMap :=
      { Space := K, rep := π, op := w, compress_eq := fun _ ↦ rfl }
    have hD_min : D.IsMinimal := by
      rw [CStarAlgebra.StinespringDilation.isMinimal_iff_dense_cyclicSubmodule, Dense]
      let L := D.cyclicSubmodule.topologicalClosure
      have hL_closed : IsClosed (L : Set K) := Submodule.isClosed_topologicalClosure _
      have hL_inv : π.toNonUnitalStarAlgHom.IsInvariantSubspace L := fun a η hη ↦ by
        have hmaps : L ≤ L.comap (π a : K →ₗ[ℂ] K) := Submodule.topologicalClosure_minimal _
          (by
            rw [D.cyclicSubmodule_def, Submodule.span_le]
            rintro _ ⟨b, ξ, rfl⟩
            exact Submodule.le_topologicalClosure _
              (Submodule.subset_span ⟨a * b, ξ, by simp [D, mul_apply_eq_comp]⟩))
          (hL_closed.preimage (π a).continuous)
        exact hmaps hη
      have hL_ne : L ≠ ⊥ := by
        intro hbot
        apply hΦ0; ext a ξ
        have hmem : D.rep a (D.op ξ) ∈ L :=
          Submodule.le_topologicalClosure _ (D.rep_op_mem_cyclicSubmodule a ξ)
        rw [hbot, Submodule.mem_bot] at hmem
        change w.adjoint (D.rep a (D.op ξ)) = 0
        rw [hmem, map_zero]
      have hL_top : L = ⊤ :=
        (hπ.2 L hL_closed hL_inv).resolve_left hL_ne
      intro x
      have hx : x ∈ (L : Set K) := hL_top ▸ Submodule.mem_top
      rwa [Submodule.topologicalClosure_coe] at hx
    let U := CStarAlgebra.StinespringDilation.minimalEquiv hD_min Φ.isMinimal_stinespringDilation
    have hπ_nzd : π.toNonUnitalStarAlgHom ≠ 0 := hπ.1
    have hΦ_rep0 : Φ.stinespringRep.toNonUnitalStarAlgHom ≠ 0 := fun h0 ↦ by
      apply hΦ0; ext a ξ
      change Φ a ξ = (0 : A →ₗ[ℂ] (H →L[ℂ] H)) a ξ
      rw [← Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp a]
      have h0' : Φ.stinespringRep a = 0 := by
        change Φ.stinespringRep.toNonUnitalStarAlgHom a = 0; rw [h0]; rfl
      rw [h0']; simp
    refine ⟨hΦ_rep0, fun M hM_closed hM_inv ↦ ?_⟩
    let U' : K ≃ₗᵢ[ℂ] Φ.StinespringSpace := U
    let M' : Submodule ℂ K := M.comap U'.toLinearEquiv.toLinearMap
    have hM'_closed : IsClosed (M' : Set K) := hM_closed.preimage U'.continuous
    have hM'_inv : π.toNonUnitalStarAlgHom.IsInvariantSubspace M' := fun a η hη ↦ by
      change U' (π a η) ∈ M
      rw [show U' (π a η) = Φ.stinespringRep a (U' η) from
        CStarAlgebra.StinespringDilation.minimalEquiv_apply_rep hD_min
          Φ.isMinimal_stinespringDilation a η]
      exact hM_inv a (U' η) hη
    rcases hπ.2 M' hM'_closed hM'_inv with hbot | htop
    · left; rw [Submodule.eq_bot_iff]; intro η hη
      have hU : U'.symm η ∈ M' := by
        change U' (U'.symm η) ∈ M
        rwa [U'.apply_symm_apply]
      rw [hbot, Submodule.mem_bot] at hU
      have hU0 := congrArg U' hU
      rwa [U'.apply_symm_apply, map_zero] at hU0
    · right; rw [Submodule.eq_top_iff']; intro η
      have hU : U'.symm η ∈ M' := htop ▸ Submodule.mem_top
      change U' (U'.symm η) ∈ M at hU
      rwa [U'.apply_symm_apply] at hU

end RadonNikodym

end CompletelyPositiveMap

namespace OperatorSubsystem

section BoundaryPurity

/-- **Boundary / unique-extension purity**: if `E` generates a finite-dimensional simple matrix
C⋆-algebra `C ≃⋆ₐ[ℂ] CStarMatrix n n ℂ` (`[Nonempty n]`) and `u : C ≃⋆ₐ[ℂ] C` is a
`⋆`-automorphism, then restricting `u` to `E →ₗ[ℂ] (⊤ : OperatorSubsystem C)` is pure in
`E.cpCone ⊤`. -/
theorem isPureCP_of_starAlgEquiv_cstarClosure_eq_top {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {n : Type*} [Fintype n] [Nonempty n]
    (e : C ≃⋆ₐ[ℂ] CStarMatrix n n ℂ) {E : OperatorSubsystem C} (hgen : E.cstarClosure = ⊤)
    (u : C ≃⋆ₐ[ℂ] C) :
    IsPureCP ((mapTop u.toAlgEquiv.toLinearMap).comp E.subtypeToTop) := by
  classical
  let φ : E →ₗ[ℂ] (⊤ : OperatorSubsystem C) :=
    (mapTop u.toAlgEquiv.toLinearMap).comp E.subtypeToTop
  have hφ_cp : IsCompletelyPositive φ := by
    intro k M hM
    have heq : (M.map φ).map (⊤ : OperatorSubsystem C).subtype =
        CStarMatrix.mapₙₐ u.toNonUnitalStarAlgHom (M.map E.subtype) := by ext i j; rfl
    rw [heq]
    exact map_nonneg (CStarMatrix.mapₙₐ u.toNonUnitalStarAlgHom) hM
  refine ⟨mem_cpCone_iff.mpr hφ_cp, fun ϑ ω hϑ hω hsum ↦ ?_⟩
  let ϑE : E →ₗ[ℂ] CStarMatrix n n ℂ :=
    e.toAlgEquiv.toLinearMap.comp ((⊤ : OperatorSubsystem C).subtype.comp ϑ)
  let ωE : E →ₗ[ℂ] CStarMatrix n n ℂ :=
    e.toAlgEquiv.toLinearMap.comp ((⊤ : OperatorSubsystem C).subtype.comp ω)
  have hϑE_cp : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E), 0 ≤ M.map E.subtype →
      0 ≤ M.map ϑE := fun k M hM ↦ by
    have heq : M.map ϑE = CStarMatrix.mapₙₐ e.toNonUnitalStarAlgHom
        ((M.map ϑ).map (⊤ : OperatorSubsystem C).subtype) := by
      ext i j; rfl
    rw [heq]; exact map_nonneg (CStarMatrix.mapₙₐ e.toNonUnitalStarAlgHom)
      ((mem_cpCone_iff.mp hϑ) k M hM)
  have hωE_cp : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E), 0 ≤ M.map E.subtype →
      0 ≤ M.map ωE := fun k M hM ↦ by
    have heq : M.map ωE = CStarMatrix.mapₙₐ e.toNonUnitalStarAlgHom
        ((M.map ω).map (⊤ : OperatorSubsystem C).subtype) := by
      ext i j; rfl
    rw [heq]; exact map_nonneg (CStarMatrix.mapₙₐ e.toNonUnitalStarAlgHom)
      ((mem_cpCone_iff.mp hω) k M hM)
  obtain ⟨Θ', hΘ'⟩ := exists_completelyPositive_extension_cstarMatrix E ϑE hϑE_cp
  obtain ⟨Ω', hΩ'⟩ := exists_completelyPositive_extension_cstarMatrix E ωE hωE_cp
  let Θ : C →CP C :=
    { toLinearMap := e.symm.toAlgEquiv.toLinearMap.comp Θ'.toLinearMap
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        have heq : M.map (e.symm.toAlgEquiv.toLinearMap.comp Θ'.toLinearMap) =
            CStarMatrix.mapₙₐ e.symm.toNonUnitalStarAlgHom (M.map Θ') := by ext i j; rfl
        rw [heq]
        exact map_nonneg (CStarMatrix.mapₙₐ e.symm.toNonUnitalStarAlgHom)
          (Θ'.map_cstarMatrix_nonneg M hM) }
  let Ω : C →CP C :=
    { toLinearMap := e.symm.toAlgEquiv.toLinearMap.comp Ω'.toLinearMap
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        have heq : M.map (e.symm.toAlgEquiv.toLinearMap.comp Ω'.toLinearMap) =
            CStarMatrix.mapₙₐ e.symm.toNonUnitalStarAlgHom (M.map Ω') := by ext i j; rfl
        rw [heq]
        exact map_nonneg (CStarMatrix.mapₙₐ e.symm.toNonUnitalStarAlgHom)
          (Ω'.map_cstarMatrix_nonneg M hM) }
  have hΘ_ext (x : E) : Θ (x : C) = (ϑ x : C) := by
    change e.symm (Θ' (x : C)) = _
    rw [hΘ' x]; exact e.symm_apply_apply (ϑ x : C)
  have hΩ_ext (x : E) : Ω (x : C) = (ω x : C) := by
    change e.symm (Ω' (x : C)) = _
    rw [hΩ' x]; exact e.symm_apply_apply (ω x : C)
  let Φ : C →CP C :=
    { toLinearMap := u.symm.toAlgEquiv.toLinearMap.comp (Θ.toLinearMap + Ω.toLinearMap)
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        have hadd : M.map (Θ.toLinearMap + Ω.toLinearMap) = M.map Θ + M.map Ω := by ext i j; rfl
        have heq : M.map (u.symm.toAlgEquiv.toLinearMap.comp (Θ.toLinearMap + Ω.toLinearMap)) =
            CStarMatrix.mapₙₐ u.symm.toNonUnitalStarAlgHom
              (M.map Θ + M.map Ω) := by ext i j; rfl
        rw [heq]
        exact map_nonneg (CStarMatrix.mapₙₐ u.symm.toNonUnitalStarAlgHom)
          (add_nonneg (Θ.map_cstarMatrix_nonneg M hM) (Ω.map_cstarMatrix_nonneg M hM)) }
  have hΦ_fix (x : E) : Φ (x : C) = x := by
    change u.symm (Θ (x : C) + Ω (x : C)) = x
    rw [hΘ_ext x, hΩ_ext x, show (ϑ x : C) + (ω x : C) = u (x : C) from
      congrArg (⊤ : OperatorSubsystem C).subtype (LinearMap.congr_fun hsum x)]
    exact u.symm_apply_apply (x : C)
  have hΦ1 : Φ 1 = 1 := hΦ_fix 1
  have _ : FiniteDimensional ℂ (CStarMatrix n n ℂ) :=
    (CStarMatrix.ofMatrixStarAlgEquiv (n := n) (A := ℂ)).toAlgEquiv.toLinearEquiv.finiteDimensional
  have _ : FiniteDimensional ℂ C := e.symm.toAlgEquiv.toLinearEquiv.finiteDimensional
  have _ : IsSimpleRing C := by
    let eMat : C ≃+* Matrix n n ℂ :=
      e.toRingEquiv.trans (CStarMatrix.ofMatrixStarAlgEquiv (n := n) (A := ℂ)).symm.toRingEquiv
    exact IsSimpleRing.of_ringEquiv eMat.symm inferInstance
  obtain ⟨Ψ, hΨ1, hΨidem, hΦΨ, hΨfix⟩ := Φ.exists_idempotent_cesaro_cluster hΦ1
  have hΨid : ∀ c : C, Ψ c = c :=
    Ψ.idempotent_eq_id_of_isSimpleRing hgen hΨ1 hΨidem fun x ↦ hΨfix (x : C) (hΦ_fix x)
  have hΦid : ∀ c : C, Φ c = c := fun c ↦ by have h := hΦΨ c; rwa [hΨid c] at h
  have hΘΩ_eq (c : C) : Θ c + Ω c = u c := by
    have h := congrArg u (hΦid c)
    change u (u.symm (Θ c + Ω c)) = u c at h
    rwa [u.apply_symm_apply] at h
  let H := EuclideanSpace ℂ n
  have _ : Nontrivial H := ⟨PiLp.single 2 (Classical.arbitrary n) 1, 0, fun h ↦ by
    simpa using congrArg (fun v : H ↦ v.ofLp (Classical.arbitrary n)) h⟩
  let M : C ≃⋆ₐ[ℂ] (H →L[ℂ] H) :=
    (e.trans (CStarMatrix.ofMatrixStarAlgEquiv (n := n) (A := ℂ)).symm).trans
      Matrix.toEuclideanCLM
  let πM : C →⋆ₐ[ℂ] (H →L[ℂ] H) := M.toStarAlgHom.comp u.toStarAlgHom
  have hπM_irr : πM.IsIrreducible := by
    rw [StarAlgHom.isIrreducible_iff,
      NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot]
    have hπM0 : πM.toNonUnitalStarAlgHom ≠ 0 := fun h0 ↦ by
      have h1 : πM 1 = 0 := congrArg (fun f : C →⋆ₙₐ[ℂ] (H →L[ℂ] H) ↦ f 1) h0
      rw [map_one] at h1
      exact one_ne_zero h1
    refine ⟨hπM0, le_antisymm ?_ bot_le⟩
    intro T hT
    rw [NonUnitalStarAlgHom.mem_commutant_iff] at hT
    have hT_all : ∀ S : H →L[ℂ] H, T * S = S * T := fun S ↦ by
      have hS := hT (u.symm (M.symm S))
      simpa [πM] using hS
    have hTid : T ∈ (NonUnitalStarAlgHom.id ℂ (H →L[ℂ] H)).commutant := by
      rw [NonUnitalStarAlgHom.mem_commutant_iff]; exact hT_all
    have hid_bot : (NonUnitalStarAlgHom.id ℂ (H →L[ℂ] H)).commutant = ⊥ :=
      ((NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot).mp
        (NonUnitalStarAlgHom.isIrreducible_id (H := H))).2
    rwa [hid_bot] at hTid
  let ΦM := CStarAlgebra.compressionCP πM.toNonUnitalStarAlgHom (1 : H →L[ℂ] H)
  have hΦM_pure : ΦM.IsPure :=
    CompletelyPositiveMap.isPure_compression_of_isIrreducible πM hπM_irr 1
  let ΘM : C →CP (H →L[ℂ] H) :=
    { toLinearMap := M.toAlgEquiv.toLinearMap.comp Θ.toLinearMap
      map_cstarMatrix_nonneg' := fun k X hX ↦ by
        have heq : X.map (M.toAlgEquiv.toLinearMap.comp Θ.toLinearMap) =
            CStarMatrix.mapₙₐ M.toNonUnitalStarAlgHom (X.map Θ) := by ext i j; rfl
        rw [heq]; exact map_nonneg (CStarMatrix.mapₙₐ M.toNonUnitalStarAlgHom)
          (Θ.map_cstarMatrix_nonneg X hX) }
  let ΩM : C →CP (H →L[ℂ] H) :=
    { toLinearMap := M.toAlgEquiv.toLinearMap.comp Ω.toLinearMap
      map_cstarMatrix_nonneg' := fun k X hX ↦ by
        have heq : X.map (M.toAlgEquiv.toLinearMap.comp Ω.toLinearMap) =
            CStarMatrix.mapₙₐ M.toNonUnitalStarAlgHom (X.map Ω) := by ext i j; rfl
        rw [heq]; exact map_nonneg (CStarMatrix.mapₙₐ M.toNonUnitalStarAlgHom)
          (Ω.map_cstarMatrix_nonneg X hX) }
  have hsumM : ∀ c : C, ΘM c + ΩM c = ΦM c := fun c ↦ by
    change M (Θ c) + M (Ω c) = (1 : H →L[ℂ] H).adjoint.comp ((πM c).comp 1)
    rw [← map_add, hΘΩ_eq c, ContinuousLinearMap.adjoint_one]
    ext v; simp [πM]
  have hΦM_val (x : E) : ΦM (x : C) = M (u (x : C)) := by
    ext v; simp [ΦM, πM, CStarAlgebra.compressionCP_apply, ContinuousLinearMap.adjoint_one]
  obtain ⟨s, hs, hval⟩ := (CompletelyPositiveMap.isPure_iff.mp hΦM_pure) ΘM ΩM hsumM
  refine ⟨s, hs, LinearMap.ext fun x ↦ Subtype.ext ?_, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  · have h1 : M (Θ (x : C)) = (s : ℂ) • M (u (x : C)) := by
      have hx := (hval (x : C)).1
      change M (Θ (x : C)) = (s : ℂ) • ΦM (x : C) at hx
      rwa [hΦM_val x] at hx
    rw [← map_smul, hΘ_ext x] at h1
    exact M.injective h1
  · have h2 : M (Ω (x : C)) = ((1 - s : ℝ) : ℂ) • M (u (x : C)) := by
      have hx := (hval (x : C)).2
      change M (Ω (x : C)) = ((1 - s : ℝ) : ℂ) • ΦM (x : C) at hx
      rwa [hΦM_val x] at hx
    rw [← map_smul, hΩ_ext x] at h2
    exact M.injective h2

end BoundaryPurity

/-! ### 4. Arveson's Pure Extension Theorem -/

section PureExtension
universe u v
variable {A : Type u} {H : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma eq_zero_of_apply_one_eq_zero {E : OperatorSubsystem A}
    {φ : E →ₗ[ℂ] (⊤ : OperatorSubsystem (H →L[ℂ] H))}
    (hφ : IsCompletelyPositive φ) (h1 : (φ 1 : H →L[ℂ] H) = 0) : φ = 0 := by
  let φL : E.carrier →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun x ↦ (φ ⟨x.1, x.2⟩ : H →L[ℂ] H)
      map_add' := fun x y ↦ congrArg (⊤ : OperatorSubsystem (H →L[ℂ] H)).subtype
        (φ.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩)
      map_smul' := fun c x ↦ congrArg (⊤ : OperatorSubsystem (H →L[ℂ] H)).subtype
        (φ.map_smul c ⟨x.1, x.2⟩) }
  have hφL : PaperLib.Submodule.IsCompletelyPositiveOn E.carrier φL := fun k M hM ↦ by
    let ME : CStarMatrix (Fin k) (Fin k) E :=
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ⟨(M i j : A), (M i j).2⟩)
    have hME : ME.map E.subtype = M.map E.carrier.subtype := by ext i j; rfl
    have heq : M.map φL = (ME.map φ).map (⊤ : OperatorSubsystem (H →L[ℂ] H)).subtype := by
      ext i j; rfl
    rw [heq]; exact hφ k ME (hME.symm ▸ hM)
  obtain ⟨Φ₀, hΦ₀⟩ :=
    PaperLib.Submodule.exists_cp_extension_hilbert E.carrier E.isOperatorSystem φL hφL
  apply LinearMap.ext; intro x; rw [LinearMap.zero_apply]; apply Subtype.ext
  have hnorm : ‖(φ x : H →L[ℂ] H)‖ ≤ ‖(φ 1 : H →L[ℂ] H)‖ * ‖(x : A)‖ := by
    have h1x := hΦ₀ ⟨x.1, x.2⟩
    have h11 := hΦ₀ ⟨1, E.one_mem'⟩
    change Φ₀ (x : A) = (φ x : H →L[ℂ] H) at h1x
    change Φ₀ 1 = (φ 1 : H →L[ℂ] H) at h11
    rw [← h1x, ← h11]
    exact Φ₀.norm_apply_le (x : A)
  rw [h1, norm_zero, zero_mul, norm_le_zero_iff] at hnorm
  exact hnorm

/-- **Arveson's Pure Extension Theorem** (`[Arveson 1969, p. 180]`): every pure completely positive
map `φ : E →ₗ[ℂ] (⊤ : OperatorSubsystem (H →L[ℂ] H))` on a concrete operator subsystem `E ≤ A`
extends to a pure completely positive map `Φ : A →CP (H →L[ℂ] H)`. -/
theorem exists_pure_cp_extension_hilbert (E : OperatorSubsystem A)
    (φ : E →ₗ[ℂ] (⊤ : OperatorSubsystem (H →L[ℂ] H))) (hφ : IsPureCP φ) :
    ∃ Φ : A →CP (H →L[ℂ] H), Φ.IsPure ∧ ∀ x : E, Φ (x : A) = (φ x : H →L[ℂ] H) := by
  classical
  by_cases h0 : φ = 0
  · refine ⟨⟨0, fun _ M _ ↦ by rw [show M.map (0 : A →ₗ[ℂ] (H →L[ℂ] H)) = 0 by ext; simp]⟩,
      CompletelyPositiveMap.isPure_zero, fun x ↦ by simp [h0]; rfl⟩
  have h1ne : (φ 1 : H →L[ℂ] H) ≠ 0 := fun h1 ↦
    h0 (eq_zero_of_apply_one_eq_zero (mem_cpCone_iff.mp hφ.1) h1)
  let r : ℝ := ‖(φ 1 : H →L[ℂ] H)‖
  let K : Set (ContinuousLinearMapPointwiseUltraweak A H) :=
    { Φ : ContinuousLinearMapPointwiseUltraweak A H |
      ‖Φ.toCLM‖ ≤ r ∧
      (∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A),
        0 ≤ M → 0 ≤ M.map Φ.toCLM.toLinearMap) ∧
      ∀ x : E, Φ.toCLM (x : A) = (φ x : H →L[ℂ] H) }
  let φL : E.carrier →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun x ↦ (φ ⟨x.1, x.2⟩ : H →L[ℂ] H)
      map_add' := fun x y ↦ congrArg (⊤ : OperatorSubsystem (H →L[ℂ] H)).subtype
        (φ.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩)
      map_smul' := fun c x ↦ congrArg (⊤ : OperatorSubsystem (H →L[ℂ] H)).subtype
        (φ.map_smul c ⟨x.1, x.2⟩) }
  have hφL : PaperLib.Submodule.IsCompletelyPositiveOn E.carrier φL := fun k M hM ↦ by
    let ME : CStarMatrix (Fin k) (Fin k) E :=
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ⟨(M i j : A), (M i j).2⟩)
    have hME : ME.map E.subtype = M.map E.carrier.subtype := by ext i j; rfl
    have heq : M.map φL = (ME.map φ).map (⊤ : OperatorSubsystem (H →L[ℂ] H)).subtype := by
      ext i j; rfl
    rw [heq]; exact (mem_cpCone_iff.mp hφ.1) k ME (hME.symm ▸ hM)
  obtain ⟨Φ₀, hΦ₀_ext⟩ :=
    PaperLib.Submodule.exists_cp_extension_hilbert E.carrier E.isOperatorSystem φL hφL
  have hΦ₀_mem : ContinuousLinearMapPointwiseUltraweak.ofCLM Φ₀.toContinuousLinearMap ∈ K := by
    refine ⟨?_, Φ₀.map_cstarMatrix_nonneg', fun x ↦ hΦ₀_ext ⟨x.1, x.2⟩⟩
    change ‖Φ₀.toContinuousLinearMap‖ ≤ r
    rw [Φ₀.norm_toContinuousLinearMap]
    have h1 : Φ₀ (1 : A) = (φ 1 : H →L[ℂ] H) := hΦ₀_ext ⟨1, E.one_mem'⟩
    change ‖Φ₀ (1 : A)‖ ≤ r
    rw [h1]
  have hK_ne : K.Nonempty := ⟨_, hΦ₀_mem⟩
  have hK_closed_fix :
      IsClosed {Φ : ContinuousLinearMapPointwiseUltraweak A H |
        ∀ x : E, Φ.toCLM (x : A) = (φ x : H →L[ℂ] H)} := by
    have heq : {Φ : ContinuousLinearMapPointwiseUltraweak A H |
        ∀ x : E, Φ.toCLM (x : A) = (φ x : H →L[ℂ] H)} =
        ⋂ (x : E) (ξ : H) (η : H), {Φ : ContinuousLinearMapPointwiseUltraweak A H |
          ⟪η, Φ.toCLM (x : A) ξ⟫_ℂ = ⟪η, (φ x : H →L[ℂ] H) ξ⟫_ℂ} := by
      ext Φ; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun x ↦ ⟨fun hx ξ η ↦ by rw [hx], fun h ↦ ContinuousLinearMap.ext
        fun ξ ↦ ext_inner_left ℂ fun η ↦ h ξ η⟩
    rw [heq]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun ξ ↦ isClosed_iInter fun η ↦ ?_
    exact isClosed_eq (ContinuousLinearMapPointwiseUltraweak.continuous_eval_inner (x : A) ξ η)
      continuous_const
  have hK_cpct : IsCompact K := by
    have hK_eq : K = ({Φ : ContinuousLinearMapPointwiseUltraweak A H | ‖Φ.toCLM‖ ≤ r} ∩
        {Φ | ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A),
          0 ≤ M → 0 ≤ M.map Φ.toCLM.toLinearMap}) ∩
        {Φ | ∀ x : E, Φ.toCLM (x : A) = (φ x : H →L[ℂ] H)} := by
      ext Φ; simp only [K, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [hK_eq]
    exact ((isCompact_closedBall_pointwiseUltraweak A H r).inter_right
      (isClosed_completelyPositive (A := A) (H := H))).inter_right hK_closed_fix
  obtain ⟨Φe, hΦe_ext⟩ := hK_cpct.extremePoints_nonempty hK_ne
  have hΦe_mem : Φe ∈ K := extremePoints_subset hΦe_ext
  let Φ : A →CP (H →L[ℂ] H) :=
    { toLinearMap := Φe.toCLM.toLinearMap
      map_cstarMatrix_nonneg' := hΦe_mem.2.1 }
  refine ⟨Φ, ?_, hΦe_mem.2.2⟩
  rw [CompletelyPositiveMap.isPure_iff]
  intro Ψ Θ hsum
  let ΨE : E →ₗ[ℂ] (⊤ : OperatorSubsystem (H →L[ℂ] H)) :=
    (mapTop Ψ.toLinearMap).comp E.subtypeToTop
  let ΘE : E →ₗ[ℂ] (⊤ : OperatorSubsystem (H →L[ℂ] H)) :=
    (mapTop Θ.toLinearMap).comp E.subtypeToTop
  have hΨE_cp : IsCompletelyPositive ΨE :=
    (isCompletelyPositive_mapTop Ψ).comp
      E.isCompleteOrderEmbedding_subtypeToTop.isCompletelyPositive
  have hΘE_cp : IsCompletelyPositive ΘE :=
    (isCompletelyPositive_mapTop Θ).comp
      E.isCompleteOrderEmbedding_subtypeToTop.isCompletelyPositive
  have hsumE : ΨE + ΘE = φ := LinearMap.ext fun x ↦ Subtype.ext <| by
    change Ψ (x : A) + Θ (x : A) = (φ x : H →L[ℂ] H)
    rw [hsum (x : A)]
    exact hΦe_mem.2.2 x
  obtain ⟨s, hs, hΨs, hΘs⟩ := hφ.2 (mem_cpCone_iff.mpr hΨE_cp) (mem_cpCone_iff.mpr hΘE_cp) hsumE
  have hs01 : s = 0 ∨ s = 1 ∨ (0 < s ∧ s < 1) := by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hs0, hs1⟩)
  rcases hs01 with rfl | rfl | ⟨hs0, hs1⟩
  · have hΨ1 : Ψ 1 = 0 := by
      have h := congrArg (⊤ : OperatorSubsystem (H →L[ℂ] H)).subtype (LinearMap.congr_fun hΨs 1)
      change Ψ (1 : A) = ((0 : ℝ) • φ 1 : H →L[ℂ] H) at h
      simpa using h
    have hΨ0 : ∀ a : A, Ψ a = 0 := fun a ↦ norm_le_zero_iff.mp <| by
      calc ‖Ψ a‖ ≤ ‖Ψ 1‖ * ‖a‖ := Ψ.norm_apply_le a
        _ = 0 := by rw [hΨ1, norm_zero, zero_mul]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun a ↦ ⟨by simp [hΨ0 a], by
      have h := hsum a; rw [hΨ0 a, zero_add] at h; simp [h]⟩⟩
  · have hΘ1 : Θ 1 = 0 := by
      have h := congrArg (⊤ : OperatorSubsystem (H →L[ℂ] H)).subtype (LinearMap.congr_fun hΘs 1)
      change Θ (1 : A) = (((1 - (1 : ℝ)) : ℝ) • φ 1 : H →L[ℂ] H) at h
      simpa using h
    have hΘ0 : ∀ a : A, Θ a = 0 := fun a ↦ norm_le_zero_iff.mp <| by
      calc ‖Θ a‖ ≤ ‖Θ 1‖ * ‖a‖ := Θ.norm_apply_le a
        _ = 0 := by rw [hΘ1, norm_zero, zero_mul]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, fun a ↦ ⟨by
      have h := hsum a; rw [hΘ0 a, add_zero] at h; simp [h], by simp [hΘ0 a]⟩⟩
  · let Φ₁CP : A →CP (H →L[ℂ] H) :=
      ⟨(s⁻¹ : ℝ) • Ψ.toLinearMap, (CompletelyPositiveMap.cpCone A (H →L[ℂ] H)).smul_mem
        (inv_pos.mpr hs0) Ψ.map_cstarMatrix_nonneg'⟩
    let Φ₂CP : A →CP (H →L[ℂ] H) :=
      ⟨((1 - s)⁻¹ : ℝ) • Θ.toLinearMap, (CompletelyPositiveMap.cpCone A (H →L[ℂ] H)).smul_mem
        (inv_pos.mpr (sub_pos.mpr hs1)) Θ.map_cstarMatrix_nonneg'⟩
    let Φ₁ : ContinuousLinearMapPointwiseUltraweak A H :=
      .ofCLM Φ₁CP.toContinuousLinearMap
    let Φ₂ : ContinuousLinearMapPointwiseUltraweak A H :=
      .ofCLM Φ₂CP.toContinuousLinearMap
    have hΦ₁_ext (x : E) : Φ₁.toCLM (x : A) = (φ x : H →L[ℂ] H) := by
      change (s⁻¹ : ℝ) • Ψ (x : A) = (φ x : H →L[ℂ] H)
      have hx := congrArg (⊤ : OperatorSubsystem (H →L[ℂ] H)).subtype (LinearMap.congr_fun hΨs x)
      change Ψ (x : A) = s • (φ x : H →L[ℂ] H) at hx
      rw [hx, inv_smul_smul₀ hs0.ne']
    have hΦ₂_ext (x : E) : Φ₂.toCLM (x : A) = (φ x : H →L[ℂ] H) := by
      change ((1 - s)⁻¹ : ℝ) • Θ (x : A) = (φ x : H →L[ℂ] H)
      have hx := congrArg (⊤ : OperatorSubsystem (H →L[ℂ] H)).subtype (LinearMap.congr_fun hΘs x)
      change Θ (x : A) = (1 - s) • (φ x : H →L[ℂ] H) at hx
      rw [hx, inv_smul_smul₀ (sub_ne_zero.mpr hs1.ne')]
    have hΦ₁_mem : Φ₁ ∈ K := by
      refine ⟨?_, Φ₁CP.map_cstarMatrix_nonneg', hΦ₁_ext⟩
      change ‖Φ₁CP.toContinuousLinearMap‖ ≤ r
      rw [Φ₁CP.norm_toContinuousLinearMap]
      change ‖Φ₁.toCLM (1 : E).1‖ ≤ r
      rw [hΦ₁_ext 1]
    have hΦ₂_mem : Φ₂ ∈ K := by
      refine ⟨?_, Φ₂CP.map_cstarMatrix_nonneg', hΦ₂_ext⟩
      change ‖Φ₂CP.toContinuousLinearMap‖ ≤ r
      rw [Φ₂CP.norm_toContinuousLinearMap]
      change ‖Φ₂.toCLM (1 : E).1‖ ≤ r
      rw [hΦ₂_ext 1]
    have hcomb : s • Φ₁ + (1 - s) • Φ₂ = Φe := by
      ext a ξ
      rw [ContinuousLinearMapPointwiseUltraweak.toCLM_add,
        ContinuousLinearMapPointwiseUltraweak.toCLM_smul,
        ContinuousLinearMapPointwiseUltraweak.toCLM_smul]
      change (s • Φ₁CP.toLinearMap a + (1 - s) • Φ₂CP.toLinearMap a) ξ = Φ a ξ
      change s • ((s⁻¹ : ℝ) • Ψ a) ξ + (1 - s) • (((1 - s)⁻¹ : ℝ) • Θ a) ξ = Φ a ξ
      rw [smul_apply, smul_apply,
        smul_smul, mul_inv_cancel₀ hs0.ne', one_smul,
        smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hs1.ne'), one_smul]
      exact congrArg (fun T : H →L[ℂ] H ↦ T ξ) (hsum a)
    have heq₁ : Φ₁ = Φe :=
      hΦe_ext.2 hΦ₁_mem hΦ₂_mem ⟨s, 1 - s, hs0, sub_pos.mpr hs1, add_sub_cancel s 1, hcomb⟩
    have heq₂ : Φ₂ = Φe := by
      have hcomb' : (1 - s) • Φ₂ + s • Φ₁ = Φe := (add_comm _ _).trans hcomb
      exact hΦe_ext.2 hΦ₂_mem hΦ₁_mem
        ⟨1 - s, s, sub_pos.mpr hs1, hs0, sub_add_cancel 1 s, hcomb'⟩
    refine ⟨s, hs, fun a ↦ ⟨?_, ?_⟩⟩
    · have h1 := congrArg (fun Z : ContinuousLinearMapPointwiseUltraweak A H ↦ Z.toCLM a) heq₁
      change (s⁻¹ : ℝ) • Ψ a = Φ a at h1
      have h1' := congrArg (s • ·) h1
      rw [smul_inv_smul₀ hs0.ne', ← Complex.coe_smul] at h1'
      exact h1'
    · have h2 := congrArg (fun Z : ContinuousLinearMapPointwiseUltraweak A H ↦ Z.toCLM a) heq₂
      change ((1 - s)⁻¹ : ℝ) • Θ a = Φ a at h2
      have h2' := congrArg ((1 - s) • ·) h2
      rw [smul_inv_smul₀ (sub_ne_zero.mpr hs1.ne'), ← Complex.coe_smul] at h2'
      exact h2'

end PureExtension

end OperatorSubsystem

/-! ### 5. Base-Case and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: the identity representation `1 ↦ 1` on a nontrivial Hilbert space `H`
induces a pure identity CP map on `H →L[ℂ] H`. -/
theorem CompletelyPositiveMap.isPure_id_continuousLinearMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    (CStarAlgebra.compressionCP (NonUnitalStarAlgHom.id ℂ (H →L[ℂ] H))
      (1 : H →L[ℂ] H)).IsPure :=
  CompletelyPositiveMap.isPure_compression_of_isIrreducible
    (StarAlgHom.id ℂ (H →L[ℂ] H)) (StarAlgHom.isIrreducible_id (H := H)) 1

/-- Negative witness: the sum of two orthogonal rank-one compressions on `EuclideanSpace ℂ (Fin 2)`
is not pure. -/
theorem CompletelyPositiveMap.not_isPure_add_proj_fin_two :
    ∃ (Φ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →CP
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))), ¬ Φ.IsPure := by
  let E2 := EuclideanSpace ℂ (Fin 2)
  let e0 : E2 := PiLp.single 2 0 1
  let e1 : E2 := PiLp.single 2 1 1
  let P0 : E2 →L[ℂ] E2 := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v.ofLp 0 • e0
      map_add' := fun u v ↦ by
        change (u.ofLp 0 + v.ofLp 0) • e0 = u.ofLp 0 • e0 + v.ofLp 0 • e0
        rw [add_smul]
      map_smul' := fun c v ↦ by
        change (c * v.ofLp 0) • e0 = c • (v.ofLp 0 • e0)
        rw [smul_smul] }
  let P1 : E2 →L[ℂ] E2 := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v.ofLp 1 • e1
      map_add' := fun u v ↦ by
        change (u.ofLp 1 + v.ofLp 1) • e1 = u.ofLp 1 • e1 + v.ofLp 1 • e1
        rw [add_smul]
      map_smul' := fun c v ↦ by
        change (c * v.ofLp 1) • e1 = c • (v.ofLp 1 • e1)
        rw [smul_smul] }
  let Ψ0 := CStarAlgebra.compressionCP (NonUnitalStarAlgHom.id ℂ (E2 →L[ℂ] E2)) P0
  let Ψ1 := CStarAlgebra.compressionCP (NonUnitalStarAlgHom.id ℂ (E2 →L[ℂ] E2)) P1
  let Φ : (E2 →L[ℂ] E2) →CP (E2 →L[ℂ] E2) :=
    { toLinearMap := Ψ0.toLinearMap + Ψ1.toLinearMap
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        rw [show M.map (Ψ0.toLinearMap + Ψ1.toLinearMap) = M.map Ψ0 + M.map Ψ1 by ext; rfl]
        exact add_nonneg (Ψ0.map_cstarMatrix_nonneg M hM) (Ψ1.map_cstarMatrix_nonneg M hM) }
  refine ⟨Φ, fun hpure ↦ ?_⟩
  obtain ⟨s, -, hval⟩ := (CompletelyPositiveMap.isPure_iff.mp hpure) Ψ0 Ψ1 (fun _ ↦ rfl)
  have h1 := (hval P0).1
  have h2 := (hval P1).1
  have he0_0 : e0.ofLp 0 = 1 := by simp [e0]
  have he0_1 : e0.ofLp 1 = 0 := by simp [e0]
  have he1_0 : e1.ofLp 0 = 0 := by simp [e1]
  have he1_1 : e1.ofLp 1 = 1 := by simp [e1]
  have hP0_e0 : P0 e0 = e0 := by simp [P0, he0_0]
  have hP1_e0 : P1 e0 = 0 := by simp [P1, he0_1]
  have hP0_e1 : P0 e1 = 0 := by simp [P0, he1_0]
  have hP1_e1 : P1 e1 = e1 := by simp [P1, he1_1]
  have hP0_adj : P0.adjoint = P0 := by
    apply ContinuousLinearMap.ext; intro x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h1 : ⟪(e0 : EuclideanSpace ℂ (Fin 2)), x⟫_ℂ = x.ofLp 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [he0_0, he0_1]
    have h2 : ⟪y, (e0 : EuclideanSpace ℂ (Fin 2))⟫_ℂ = starRingEnd ℂ (y.ofLp 0) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [he0_0, he0_1]
    change ⟪y.ofLp 0 • e0, x⟫_ℂ = ⟪y, x.ofLp 0 • e0⟫_ℂ
    rw [inner_smul_left, inner_smul_right, h1, h2, mul_comm]
  have hP1_adj : P1.adjoint = P1 := by
    apply ContinuousLinearMap.ext; intro x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h1 : ⟪(e1 : EuclideanSpace ℂ (Fin 2)), x⟫_ℂ = x.ofLp 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [he1_0, he1_1]
    have h2 : ⟪y, (e1 : EuclideanSpace ℂ (Fin 2))⟫_ℂ = starRingEnd ℂ (y.ofLp 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [he1_0, he1_1]
    change ⟪y.ofLp 1 • e1, x⟫_ℂ = ⟪y, x.ofLp 1 • e1⟫_ℂ
    rw [inner_smul_left, inner_smul_right, h1, h2, mul_comm]
  have heq1 := congrArg (fun T : E2 →L[ℂ] E2 ↦ T e0) h1
  have heq2 := congrArg (fun T : E2 →L[ℂ] E2 ↦ T e1) h2
  have h00_a : Ψ0 P0 e0 = e0 := by
    simp [Ψ0, CStarAlgebra.compressionCP_apply, hP0_adj, hP0_e0]
  have h00_b : Ψ1 P0 e0 = 0 := by
    simp [Ψ1, CStarAlgebra.compressionCP_apply, hP1_e0]
  have h11_a : Ψ0 P1 e1 = 0 := by
    simp [Ψ0, CStarAlgebra.compressionCP_apply, hP0_e1]
  have h11_b : Ψ1 P1 e1 = e1 := by
    simp [Ψ1, CStarAlgebra.compressionCP_apply, hP1_adj, hP1_e1]
  change Ψ0 P0 e0 = (s : ℂ) • (Ψ0 P0 e0 + Ψ1 P0 e0) at heq1
  change Ψ0 P1 e1 = (s : ℂ) • (Ψ0 P1 e1 + Ψ1 P1 e1) at heq2
  rw [h00_a, h00_b, add_zero] at heq1
  rw [h11_a, h11_b, zero_add] at heq2
  have he0_ne : e0 ≠ 0 := fun h ↦ by
    have hc := congrArg (fun v : E2 ↦ v.ofLp 0) h
    rw [he0_0] at hc
    exact one_ne_zero hc
  have he1_ne : e1 ≠ 0 := fun h ↦ by
    have hc := congrArg (fun v : E2 ↦ v.ofLp 1) h
    rw [he1_1] at hc
    exact one_ne_zero hc
  have hs1 : (s : ℂ) = 1 :=
    smul_left_injective ℂ he0_ne (by simpa [one_smul] using heq1.symm)
  have hs0 : (s : ℂ) = 0 :=
    smul_left_injective ℂ he1_ne (by simpa [zero_smul] using heq2.symm)
  exact one_ne_zero (hs1.symm.trans hs0)

end Witnesses

end
