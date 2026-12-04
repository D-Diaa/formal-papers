/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.AtiyahBott
public import PaperLib.Geometry.IndexTheory.DolbeaultInvariants
public import PaperLib.Meta.Megatheorem
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Cohomology
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ProjectiveLine.Cohomology

import PaperLib.Geometry.IndexTheory.HolomorphicLefschetzProof
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Holomorphic Lefschetz Fixed-Point Formula (Atiyah–Bott–Woods Hole)

standard Lean axioms Dolbeault Euler characteristics, holomorphic Lefschetz numbers, complex
fixed-point
determinants and nondegeneracy bridges to real Lefschetz determinants, algebraic Woods Hole
conjugate-determinant cancellation (publicly re-exported from
`PaperLib.Geometry.IndexTheory.DolbeaultInvariants`), the canonical Atiyah–Bott holomorphic
Lefschetz fixed-point pillar, its proved consequences, and (under standard Lean axioms) base-case
witnesses and
hypothesis-sharpness counterexamples.

## Main declarations

* Under standard Lean axioms, primitives (via `DolbeaultInvariants`):
  `TauCeti.dolbeaultEulerChar`,
  `TauCeti.holomorphicEulerChar`, `TauCeti.holomorphicLefschetzNumberCoeff`,
  `TauCeti.holomorphicLefschetzNumber`, `TauCeti.holomorphicLefschetzNumberCoeff_id`,
  `TauCeti.holomorphicLefschetzNumber_id`, `TauCeti.holomorphicLefschetzNumberCoeff_zero`,
  `TauCeti.holomorphicLefschetzNumberCoeff_smul`, `TauCeti.holomorphicFixedPointDet`,
  `TauCeti.IsNondegenerateHolomorphicFixedPt`,
  `TauCeti.localLefschetzDet_eq_normSq_holomorphicFixedPointDet`,
  `TauCeti.IsNondegenerateHolomorphicFixedPt.localLefschetzDet_pos`,
  `TauCeti.IsNondegenerateHolomorphicFixedPt.isNondegenerateFixedPt_real`,
  `TauCeti.IsNondegenerateHolomorphicFixedPt.localLefschetzSign_eq_one`,
  `TauCeti.isNondegenerateHolomorphicFixedPt_iff_isNondegenerateFixedPt_real`,
  `TauCeti.ofReal_det_id_sub_restrictScalars_real`, `TauCeti.woodsHole_cancellation`,
  `TauCeti.woodsHole_exteriorPower_cancellation`.
* Canonical pillar: `TauCeti.atiyahBott_holomorphic_lefschetz_fixedPoint`.
* Proved consequences:
  `TauCeti.holomorphicLefschetzNumber_eq_sum_inv_det`,
  `TauCeti.holomorphicLefschetzNumberCoeff_eq_trace_mul_holomorphicLefschetzNumber`,
  `TauCeti.holomorphicLefschetzNumberCoeff_eq_zero_of_no_fixedPt`,
  `TauCeti.holomorphicLefschetzNumber_eq_zero_of_no_fixedPt`,
  `TauCeti.exists_fixedPt_of_holomorphicLefschetzNumberCoeff_ne_zero`,
  `TauCeti.exists_fixedPt_of_holomorphicLefschetzNumber_ne_zero`,
  `TauCeti.holomorphicLefschetzNumberCoeff_eq_zero_of_trace_eq_zero`,
  `TauCeti.holomorphicLefschetzNumber_eq_inv_of_unique_fixedPt`,
  `TauCeti.holomorphicLefschetzNumber_ne_zero_of_unique_fixedPt`,
  `TauCeti.deRhamLefschetzNumber_eq_card_fixedPoints_of_holomorphic`.
* Unmarked witnesses under standard Lean axioms: `TauCeti.cp1Scale`,
  `TauCeti.holomorphicEulerChar_projectiveLine`,
  `TauCeti.holomorphicLefschetzNumberCoeff_projectiveLine`,
  `TauCeti.holomorphicLefschetz_baseCase_cp1Scale`,
  `TauCeti.holomorphicLefschetz_baseCase_woodsHole_cancellation`,
  `TauCeti.holomorphicLefschetz_sharpness_noncompact_complex_shift`,
  `TauCeti.holomorphicLefschetz_sharpness_degenerate_cp1_id`.
-/

@[expose] public section

open scoped ContDiff Manifold TauCeti.ComplexManifold LinearAlgebra.Projectivization

namespace TauCeti

open SmoothAlmostComplexStructure

/-! ### 2. Canonical Atiyah–Bott Holomorphic Lefschetz Pillar -/

section HolomorphicLefschetzPillar

/-- **Atiyah–Bott–Woods Hole holomorphic Lefschetz fixed-point theorem.** On a compact Hausdorff
complex manifold $M$ modelled on finite-dimensional $E$, for a holomorphic self-map $f : M \to M$
with nondegenerate fixed points and a continuous $\mathbb{C}$-linear endomorphism $L : F \to F$
of finite-dimensional $F$, every $H^{0,q}_{\bar\partial}(M; F)$ is finite-dimensional and
$L_{\bar\partial}(f, L) = \sum_{f(x) = x} \mathrm{tr}_{\mathbb{C}}(L) /
\det_{\mathbb{C}}(\mathrm{id}_{T_x M} - \partial f_x)$.

Reference: M. F. Atiyah and R. Bott (1967), *A Lefschetz Fixed Point Formula for Elliptic
Complexes: I*, Annals of Mathematics 86(2), 374–407, Theorem A; and M. F. Atiyah and R. Bott
(1968), *A Lefschetz Fixed Point Formula for Elliptic Complexes: II. Applications*, Annals of
Mathematics 88(3), 451–491, Theorem 4.12. -/
theorem atiyahBott_holomorphic_lefschetz_fixedPoint
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
    [IsManifold 𝓘(ℂ, E) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (f : M → M) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (L : F →L[ℂ] F)
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateHolomorphicFixedPt E f x.1) :
    (∀ q, FiniteDimensional ℂ (dolbeaultCohomology E M F 0 q)) ∧
      holomorphicLefschetzNumberCoeff E f hf hJ L =
        ∑ x ∈
          (let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
          fixedPointFinset 𝓘(ℝ, E) hf.continuous
            (fun x ↦ (hnd x).isNondegenerateFixedPt_real E
              ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.1))),
          LinearMap.trace ℂ F L.toLinearMap / holomorphicFixedPointDet E f x :=
  atiyahBott_holomorphic_lefschetz_fixedPoint_proof f hf hJ L hnd

end HolomorphicLefschetzPillar

/-! ### 3. Proved Consequences -/

section HolomorphicLefschetzCorollaries

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M] (f : M → M) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
  (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)

/-- **Scalar Woods Hole formula**: for $F = \mathbb{C}$ and $L = \mathrm{id}$,
$L_{\bar\partial}(f) = \sum_{f(x) = x} \det_{\mathbb{C}}(\mathrm{id}_{T_x M} -
\partial f_x)^{-1}$. -/
theorem holomorphicLefschetzNumber_eq_sum_inv_det
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateHolomorphicFixedPt E f x.1) :
    holomorphicLefschetzNumber E f hf hJ =
      ∑ x ∈ (let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
        fixedPointFinset 𝓘(ℝ, E) hf.continuous (fun x ↦ (hnd x).isNondegenerateFixedPt_real E
          ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.1))),
        (holomorphicFixedPointDet E f x)⁻¹ := by
  rw [holomorphicLefschetzNumber_def,
    (atiyahBott_holomorphic_lefschetz_fixedPoint f hf hJ (ContinuousLinearMap.id ℂ ℂ) hnd).2]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [show LinearMap.trace ℂ ℂ (ContinuousLinearMap.id ℂ ℂ).toLinearMap = 1 by simp, one_div]

/-- **Coefficient-trace factorization**: at nondegenerate fixed points,
$L_{\bar\partial}(f, L) = \mathrm{tr}_{\mathbb{C}}(L) \cdot L_{\bar\partial}(f)$. -/
theorem holomorphicLefschetzNumberCoeff_eq_trace_mul_holomorphicLefschetzNumber
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (L : F →L[ℂ] F)
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateHolomorphicFixedPt E f x.1) :
    holomorphicLefschetzNumberCoeff E f hf hJ L =
      LinearMap.trace ℂ F L.toLinearMap * holomorphicLefschetzNumber E f hf hJ := by
  rw [(atiyahBott_holomorphic_lefschetz_fixedPoint f hf hJ L hnd).2,
    holomorphicLefschetzNumber_eq_sum_inv_det f hf hJ hnd, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ div_eq_mul_inv _ _

/-- A fixed-point-free holomorphic self-map of a compact Hausdorff complex manifold has vanishing
holomorphic Lefschetz number for every finite-dimensional coefficient endomorphism $L$. -/
theorem holomorphicLefschetzNumberCoeff_eq_zero_of_no_fixedPt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (L : F →L[ℂ] F)
    (hno : ∀ x : M, f x ≠ x) :
    holomorphicLefschetzNumberCoeff E f hf hJ L = 0 := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  rw [(atiyahBott_holomorphic_lefschetz_fixedPoint f hf hJ L
      (fun x ↦ absurd x.2 (hno x.1))).2,
    fixedPointFinset_eq_empty_of_no_fixedPt 𝓘(ℝ, E) hf.continuous _ hno, Finset.sum_empty]

/-- A fixed-point-free holomorphic self-map of a compact Hausdorff complex manifold has vanishing
scalar holomorphic Lefschetz number. -/
theorem holomorphicLefschetzNumber_eq_zero_of_no_fixedPt (hno : ∀ x : M, f x ≠ x) :
    holomorphicLefschetzNumber E f hf hJ = 0 :=
  holomorphicLefschetzNumberCoeff_eq_zero_of_no_fixedPt f hf hJ (ContinuousLinearMap.id ℂ ℂ) hno

/-- **Holomorphic Lefschetz fixed-point existence (with coefficients)**: if
$L_{\bar\partial}(f, L) \neq 0$, then $f$ admits a fixed point (no nondegeneracy needed). -/
theorem exists_fixedPt_of_holomorphicLefschetzNumberCoeff_ne_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (L : F →L[ℂ] F)
    (hne : holomorphicLefschetzNumberCoeff E f hf hJ L ≠ 0) : ∃ x : M, f x = x := by
  by_contra h; push Not at h
  exact hne (holomorphicLefschetzNumberCoeff_eq_zero_of_no_fixedPt f hf hJ L h)

/-- **Holomorphic Lefschetz fixed-point existence**: if $L_{\bar\partial}(f) \neq 0$, then $f$
admits a fixed point (no nondegeneracy needed). -/
theorem exists_fixedPt_of_holomorphicLefschetzNumber_ne_zero
    (hne : holomorphicLefschetzNumber E f hf hJ ≠ 0) : ∃ x : M, f x = x :=
  exists_fixedPt_of_holomorphicLefschetzNumberCoeff_ne_zero f hf hJ
    (ContinuousLinearMap.id ℂ ℂ) hne

/-- If $\mathrm{tr}_{\mathbb{C}}(L) = 0$ and all fixed points are nondegenerate, then
$L_{\bar\partial}(f, L) = 0$. -/
theorem holomorphicLefschetzNumberCoeff_eq_zero_of_trace_eq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (L : F →L[ℂ] F)
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateHolomorphicFixedPt E f x.1)
    (htr : LinearMap.trace ℂ F L.toLinearMap = 0) :
    holomorphicLefschetzNumberCoeff E f hf hJ L = 0 := by
  rw [holomorphicLefschetzNumberCoeff_eq_trace_mul_holomorphicLefschetzNumber f hf hJ L hnd,
    htr, zero_mul]

/-- If $f$ has a unique fixed point $x_0$ and it is nondegenerate, then
$L_{\bar\partial}(f) = \det_{\mathbb{C}}(\mathrm{id}_{T_{x_0} M} - \partial f_{x_0})^{-1}$. -/
theorem holomorphicLefschetzNumber_eq_inv_of_unique_fixedPt
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateHolomorphicFixedPt E f x.1)
    (x₀ : {x // f x = x}) (huniq : ∀ x : {x // f x = x}, x = x₀) :
    holomorphicLefschetzNumber E f hf hJ = (holomorphicFixedPointDet E f x₀)⁻¹ := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  rw [holomorphicLefschetzNumber_eq_sum_inv_det f hf hJ hnd,
    show fixedPointFinset 𝓘(ℝ, E) hf.continuous (fun x ↦ (hnd x).isNondegenerateFixedPt_real E
        ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.1)) = {x₀} from by
      ext x; simp only [mem_fixedPointFinset, Finset.mem_singleton, true_iff]; exact huniq x,
    Finset.sum_singleton]

/-- A holomorphic self-map of a compact Hausdorff complex manifold with a unique nondegenerate fixed
point has nonzero scalar holomorphic Lefschetz number. -/
theorem holomorphicLefschetzNumber_ne_zero_of_unique_fixedPt
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateHolomorphicFixedPt E f x.1)
    (x₀ : {x // f x = x}) (huniq : ∀ x : {x // f x = x}, x = x₀) :
    holomorphicLefschetzNumber E f hf hJ ≠ 0 := by
  rw [holomorphicLefschetzNumber_eq_inv_of_unique_fixedPt f hf hJ hnd x₀ huniq]
  exact inv_ne_zero (hnd x₀).2

/-- **Holomorphic fixed-point count via de Rham Lefschetz number**: for a holomorphic self-map with
nondegenerate fixed points on a compact Hausdorff complex manifold, $L_{\mathrm{dR}}(f) =
\#\mathrm{Fix}(f)$. -/
theorem deRhamLefschetzNumber_eq_card_fixedPoints_of_holomorphic
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateHolomorphicFixedPt E f x.1) :
    deRhamLefschetzNumber 𝓘(ℝ, E) f hf =
      ((let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
        fixedPointFinset 𝓘(ℝ, E) hf.continuous (fun x ↦ (hnd x).isNondegenerateFixedPt_real E
          ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.1))).card : ℝ) := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  exact deRhamLefschetzNumber_eq_card_fixedPoints_of_pos_det 𝓘(ℝ, E) f hf
    (fun x ↦ (hnd x).isNondegenerateFixedPt_real E
      ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.1))
    (fun x ↦ (hnd x).localLefschetzDet_pos E
      ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.1))

end HolomorphicLefschetzCorollaries

/-! ### 4. Unmarked Base-Case Witnesses & Sharpness Counterexamples (in Lean with standard
axioms) -/

section StandardAxiomsWitnesses

open Projectivization ProjectiveLine

/-- Projective scaling automorphism `[z₀ : z₁] ↦ [lam * z₀ : z₁]` of `ℂℙ¹ = ℙ ℂ (Fin 2 → ℂ)` for
a nonzero complex scalar `lam`. -/
noncomputable def cp1Scale (lam : ℂ) (h0 : lam ≠ 0) : ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin 2 → ℂ) :=
  Projectivization.map
    ({ toFun := fun v i ↦ if i = 0 then lam * v 0 else v 1
       map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
       map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] } :
      (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) fun u v huv ↦ by
    ext i; fin_cases i
    · exact mul_left_cancel₀ h0 (by simpa using congrFun huv 0)
    · simpa using congrFun huv 1

theorem cp1Scale_def (lam : ℂ) (h0 : lam ≠ 0) :
    cp1Scale lam h0 = Projectivization.map
      ({ toFun := fun v i ↦ if i = 0 then lam * v 0 else v 1
         map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
         map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] } :
        (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (fun u v huv ↦ by
      ext i; fin_cases i
      · exact mul_left_cancel₀ h0 (by simpa using congrFun huv 0)
      · simpa using congrFun huv 1) := rfl

@[simp, grind =]
theorem cp1Scale_affineParam_one {lam : ℂ} (h0 : lam ≠ 0) (t : ℂ) :
    cp1Scale lam h0 (affineParam 1 t) = affineParam 1 (lam * t) := by
  rw [cp1Scale_def, affineParam_eq, affineParam_eq]
  change Projectivization.mk ℂ _ _ = _
  rw [mk_eq_mk_iff]; exact ⟨1, by ext k; fin_cases k <;> simp⟩

@[simp, grind =]
theorem cp1Scale_affineParam_zero {lam : ℂ} (h0 : lam ≠ 0) (s : ℂ) :
    cp1Scale lam h0 (affineParam 0 s) = affineParam 0 (lam⁻¹ * s) := by
  rw [cp1Scale_def, affineParam_eq, affineParam_eq]
  change Projectivization.mk ℂ _ _ = _
  rw [mk_eq_mk_iff]
  exact ⟨Units.mk0 lam h0, by ext k; fin_cases k <;> simp [mul_inv_cancel_left₀ h0]⟩

private theorem affineChart_symm_eq_affineParam (i : Fin 2) (z : Fin 1 → ℂ) :
    (affineChart (K := ℂ) (n := 1) i).symm z = affineParam i (z 0) := by
  have hmem : (affineChart (K := ℂ) (n := 1) i).symm z ∈ affineOpen (K := ℂ) i := by
    rw [← affineChart_source]; exact (affineChart i).map_target (by simp [affineChart_target])
  have h := affineParam_affineChart hmem
  rw [(affineChart i).right_inv (by simp [affineChart_target])] at h; exact h.symm

private theorem contMDiffAt_cp1Scale_chart {lam c : ℂ} (h0 : lam ≠ 0) (i : Fin 2)
    (hact : ∀ t : ℂ, cp1Scale lam h0 (affineParam i t) = affineParam i (c * t))
    {x : ℙ ℂ (Fin 2 → ℂ)} (hx : x ∈ affineOpen (K := ℂ) i) :
    ContMDiffAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ∞ (cp1Scale lam h0) x := by
  have hlin : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ∞ (fun z : Fin 1 → ℂ ↦ c • z) :=
    (contDiff_id.const_smul c : ContDiff ℂ ∞ fun z : Fin 1 → ℂ ↦ c • z).contMDiff
  have hcomp : ContMDiffOn 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ∞
      ((affineChart (K := ℂ) (n := 1) i).symm ∘ (fun z : Fin 1 → ℂ ↦ c • z) ∘
        affineChart (K := ℂ) (n := 1) i) (affineOpen (K := ℂ) i) :=
    ((contMDiff_affineChart_symm (𝕜 := ℂ) (n := 1) i ∞).comp hlin).comp_contMDiffOn
      (contMDiffOn_affineChart (𝕜 := ℂ) (n := 1) i ∞)
  refine (hcomp.contMDiffAt ((isOpen_affineOpen i).mem_nhds hx)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_affineOpen i).mem_nhds hx] with y hy
  have hy' : y = affineParam i (affineChart (K := ℂ) (n := 1) i y 0) :=
    (affineParam_affineChart hy).symm
  conv_lhs => rw [hy']
  rw [hact, Function.comp_apply, Function.comp_apply, affineChart_symm_eq_affineParam]; rfl

/-- `TauCeti.cp1Scale lam h0` is holomorphic (`C^∞` over `ℂ`) on `ℂℙ¹`. -/
theorem contMDiff_cp1Scale {lam : ℂ} (h0 : lam ≠ 0) :
    ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ∞ (cp1Scale lam h0) := by
  intro x; obtain ⟨i, hi⟩ := exists_mem_affineOpen x
  fin_cases i
  · exact contMDiffAt_cp1Scale_chart h0 0 (cp1Scale_affineParam_zero h0) hi
  · exact contMDiffAt_cp1Scale_chart h0 1 (cp1Scale_affineParam_one h0) hi

/-- `TauCeti.cp1Scale lam h0` is smooth on the underlying real manifold of `ℂℙ¹`. -/
theorem contMDiff_cp1Scale_real {lam : ℂ} (h0 : lam ≠ 0) :
    ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ (cp1Scale lam h0) := by
  simpa only [modelWithCornersSelf_restrictScalars] using (contMDiff_cp1Scale h0).restrictScalars ℝ

/-- `TauCeti.cp1Scale lam h0` is pseudoholomorphic on `ℂℙ¹`. -/
theorem isPseudoholomorphic_cp1Scale {lam : ℂ} (h0 : lam ≠ 0) :
    IsPseudoholomorphic
      (ofComplexManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)))
      (ofComplexManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))) (cp1Scale lam h0) :=
  isPseudoholomorphic_ofComplexManifold_iff.mpr ((contMDiff_cp1Scale h0).mdifferentiable (by simp))

/-- On `ℂℙ¹`, the holomorphic Euler characteristic with finite-dimensional complex coefficients `F`
equals `Module.finrank ℂ F` (under standard Lean axioms). -/
theorem holomorphicEulerChar_projectiveLine (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] :
    holomorphicEulerChar (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)) F = (Module.finrank ℂ F : ℤ) := by
  have _ : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  rw [holomorphicEulerChar_def, dolbeaultEulerChar_def, Module.finrank_fin_fun,
    Finset.sum_range_succ, Finset.sum_range_one,
    (dolbeaultCohomology.zeroZeroEquivOfCompactSpace (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)) F).finrank_eq,
    Module.finrank_zero_of_subsingleton
      (M := dolbeaultCohomology (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)) F 0 1)]
  simp

/-- For any holomorphic self-map of `ℂℙ¹` and any continuous `ℂ`-linear endomorphism `L` of
finite-dimensional `F`, `holomorphicLefschetzNumberCoeff` equals `LinearMap.trace ℂ F L`
(under standard Lean axioms). -/
theorem holomorphicLefschetzNumberCoeff_projectiveLine {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] (f : ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin 2 → ℂ))
    (hf : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)))
      (ofComplexManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))) f) (L : F →L[ℂ] F) :
    holomorphicLefschetzNumberCoeff (Fin 1 → ℂ) f hf hJ L = LinearMap.trace ℂ F L.toLinearMap := by
  have _ : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  rw [holomorphicLefschetzNumberCoeff_def, Module.finrank_fin_fun,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : LinearMap.trace ℂ (dolbeaultCohomology (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)) F 0 1)
      ((dolbeaultCohomology.mapCoeff L 0 1).comp (dolbeaultCohomology.map hf hJ 0 1)) = 0 := by
    rw [show ((dolbeaultCohomology.mapCoeff L 0 1).comp (dolbeaultCohomology.map hf hJ 0 1)) = 0
      from LinearMap.ext fun _ ↦ Subsingleton.elim _ _, map_zero]
  let e : dolbeaultCohomology (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)) F 0 0 ≃ₗ[ℂ] F :=
    dolbeaultCohomology.zeroZeroEquivOfCompactSpace (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)) F
  have hconj :
      e.conj ((dolbeaultCohomology.mapCoeff L 0 0).comp (dolbeaultCohomology.map hf hJ 0 0)) =
        L.toLinearMap := by
    refine LinearMap.ext fun c ↦ ?_
    obtain ⟨φ, hφ⟩ := dolbeaultCohomology.mk_surjective 0 0 (e.symm c)
    have hval : ∀ x : ℙ ℂ (Fin 2 → ℂ), φ.1.1.1 x 0 = c := fun x ↦ by
      have h0 := dolbeaultCohomology.zeroZeroEquiv_mk φ x
      rw [hφ] at h0; rw [← h0]
      exact dolbeaultCohomology.zeroZeroEquiv_zeroZeroEquivOfCompactSpace_symm_apply c x
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, ← hφ, LinearMap.comp_apply,
      dolbeaultCohomology.map_mk, dolbeaultCohomology.mapCoeff_mk,
      dolbeaultCohomology.zeroZeroEquivOfCompactSpace_mk _ (affineParam 1 0),
      Dolbeault.closedForms.coe_mapCoeff, Dolbeault.closedForms.coe_mpullback,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.mpullback_apply,
      ContinuousLinearMap.coe_restrictScalars',
      Subsingleton.elim (fun k : Fin 0 ↦
        mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) f (affineParam 1 0) ((0 : Fin 0 → _) k)) 0,
      hval (f (affineParam 1 0))]
    rfl
  rw [← hconj, LinearMap.trace_conj', h1]; simp

private theorem cp1Scale_fixedPt_iff {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    (x : ℙ ℂ (Fin 2 → ℂ)) :
    cp1Scale lam h0 x = x ↔ x = affineParam 1 0 ∨ x = affineParam 0 0 := by
  refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  obtain ⟨i, hi⟩ := exists_mem_affineOpen x
  fin_cases i
  · set s := affineChart (K := ℂ) (n := 1) 0 x 0
    have hxs : affineParam 0 s = x := affineParam_affineChart hi
    rw [← hxs, cp1Scale_affineParam_zero h0] at hx
    have hs : lam⁻¹ * s = s := by
      simpa using congrArg (fun p ↦ affineChart (K := ℂ) (n := 1) 0 p 0) hx
    have hs0 : s = 0 := (mul_eq_zero.mp
      (show (lam⁻¹ - 1) * s = 0 by linear_combination hs)).resolve_left
      (fun h ↦ h1 (inv_eq_one.mp (sub_eq_zero.mp h)))
    exact Or.inr (by rw [← hxs, hs0])
  · set t := affineChart (K := ℂ) (n := 1) 1 x 0
    have hxt : affineParam 1 t = x := affineParam_affineChart hi
    rw [← hxt, cp1Scale_affineParam_one h0] at hx
    have ht : lam * t = t := by
      simpa using congrArg (fun p ↦ affineChart (K := ℂ) (n := 1) 1 p 0) hx
    have ht0 : t = 0 := (mul_eq_zero.mp
      (show (lam - 1) * t = 0 by linear_combination ht)).resolve_left (sub_ne_zero.mpr h1)
    exact Or.inl (by rw [← hxt, ht0])

private theorem chartAt_affineParam_zero (i : Fin 2) :
    chartAt (Fin 1 → ℂ) (affineParam i 0) = affineOpenPartialHomeomorph i := by
  have heq : (exists_mem_affineOpen (affineParam i 0)).choose = i :=
    by_contra fun hne ↦ affineParam_zero_notMem_affineOpen hne
      (exists_mem_affineOpen (affineParam i 0)).choose_spec
  change affineOpenPartialHomeomorph (exists_mem_affineOpen (affineParam i 0)).choose = _
  rw [heq]

private theorem holomorphicFixedPointDet_cp1Scale_at {lam c : ℂ} (h0 : lam ≠ 0) (i : Fin 2)
    (hact : ∀ t : ℂ, cp1Scale lam h0 (affineParam i t) = affineParam i (c * t)) :
    holomorphicFixedPointDet (Fin 1 → ℂ) (cp1Scale lam h0)
      ⟨affineParam i 0, by rw [hact, mul_zero]⟩ = 1 - c := by
  have hfix : cp1Scale lam h0 (affineParam i 0) = affineParam i 0 := by rw [hact, mul_zero]
  have hchart : extChartAt 𝓘(ℂ, Fin 1 → ℂ) (affineParam i 0) =
      (affineOpenPartialHomeomorph i).extend 𝓘(ℂ, Fin 1 → ℂ) := by
    rw [extChartAt, chartAt_affineParam_zero i]
  have hwritten :
      writtenInExtChartAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) (affineParam i 0) (cp1Scale lam h0) =
        fun z : Fin 1 → ℂ ↦ c • z := by
    funext z
    simp only [writtenInExtChartAt, Function.comp_apply, hfix, hchart,
      affineOpenPartialHomeomorph_extend_apply, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe_symm, id_eq, coe_affineOpenPartialHomeomorph_symm,
      affineChart_symm_eq_affineParam, hact, affineChart_affineParam]
    ext k; fin_cases k; simp
  have hmf' : HasMFDerivAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) (cp1Scale lam h0) (affineParam i 0)
      (c • ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Fin 1 → ℂ) (affineParam i 0))) := by
    refine ⟨(contMDiff_cp1Scale h0).continuous.continuousAt, ?_⟩
    rw [hwritten]; exact ((hasFDerivAt_id _).const_smul c).hasFDerivWithinAt
  have hfp : fixedPointDerivative 𝓘(ℂ, Fin 1 → ℂ) (cp1Scale lam h0) ⟨affineParam i 0, hfix⟩ =
      c • LinearMap.id := by rw [hmf'.fixedPointDerivative_eq]; rfl
  have hsub : (LinearMap.id - c • LinearMap.id :
      TangentSpace 𝓘(ℂ, Fin 1 → ℂ) (affineParam i 0) →ₗ[ℂ]
        TangentSpace 𝓘(ℂ, Fin 1 → ℂ) (affineParam i 0)) = (1 - c) • LinearMap.id := by
    ext v; simp [sub_smul]
  rw [holomorphicFixedPointDet_def, hfp, hsub, LinearMap.det_smul, LinearMap.det_id,
    show Module.finrank ℂ (TangentSpace 𝓘(ℂ, Fin 1 → ℂ) (affineParam i 0)) = 1 from
      Module.finrank_fin_fun ℂ, pow_one, mul_one]

/-- At `[0 : 1] = affineParam 1 0`, `TauCeti.cp1Scale lam h0` has holomorphic fixed-point
determinant `1 - lam`. -/
theorem holomorphicFixedPointDet_cp1Scale_one_zero {lam : ℂ} (h0 : lam ≠ 0) :
    holomorphicFixedPointDet (Fin 1 → ℂ) (cp1Scale lam h0) ⟨affineParam 1 0, by simp⟩ = 1 - lam :=
  holomorphicFixedPointDet_cp1Scale_at h0 1 (cp1Scale_affineParam_one h0)

/-- At `[1 : 0] = affineParam 0 0`, `TauCeti.cp1Scale lam h0` has holomorphic fixed-point
determinant `1 - lam⁻¹`. -/
theorem holomorphicFixedPointDet_cp1Scale_zero_zero {lam : ℂ} (h0 : lam ≠ 0) :
    holomorphicFixedPointDet (Fin 1 → ℂ) (cp1Scale lam h0) ⟨affineParam 0 0, by simp⟩ = 1 - lam⁻¹ :=
  holomorphicFixedPointDet_cp1Scale_at h0 0 (cp1Scale_affineParam_zero h0)

/-- For `lam ≠ 0` and `lam ≠ 1`, every fixed point of `TauCeti.cp1Scale lam h0` on `ℂℙ¹` is
holomorphically nondegenerate (under standard Lean axioms). -/
theorem isNondegenerateHolomorphicFixedPt_cp1Scale {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    (x : {x : ℙ ℂ (Fin 2 → ℂ) // cp1Scale lam h0 x = x}) :
    IsNondegenerateHolomorphicFixedPt (Fin 1 → ℂ) (cp1Scale lam h0) x.1 := by
  refine ⟨x.2, ?_⟩
  rcases (cp1Scale_fixedPt_iff h0 h1 x.1).mp x.2 with hx1 | hx0
  · rw [show (⟨x.1, x.2⟩ : {y // cp1Scale lam h0 y = y}) = ⟨affineParam 1 0, by simp⟩ from
      Subtype.ext hx1, holomorphicFixedPointDet_cp1Scale_one_zero h0]
    exact sub_ne_zero.mpr h1.symm
  · rw [show (⟨x.1, x.2⟩ : {y // cp1Scale lam h0 y = y}) = ⟨affineParam 0 0, by simp⟩ from
      Subtype.ext hx0, holomorphicFixedPointDet_cp1Scale_zero_zero h0]
    exact sub_ne_zero.mpr fun h ↦ h1 (inv_eq_one.mp h.symm)

/-- **Under standard Lean axioms, holomorphic Lefschetz base case (`ℂℙ¹` scaling automorphism)**:
for `lam ≠ 0, 1` and
any finite-dimensional `L : F →L[ℂ] F`, `TauCeti.cp1Scale lam h0` has two nondegenerate fixed
points `[0 : 1]` and `[1 : 0]` with determinants `1 - lam` and `1 - lam⁻¹`, satisfying the Woods
Hole formula under standard Lean axioms (`(1 - lam)⁻¹ + (1 - lam⁻¹)⁻¹ = 1` for `F = ℂ, L = id`).
-/
theorem holomorphicLefschetz_baseCase_cp1Scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1) (L : F →L[ℂ] F) :
    let f := cp1Scale lam h0
    let hf := contMDiff_cp1Scale_real h0
    let hJ := isPseudoholomorphic_cp1Scale h0
    let hnd := isNondegenerateHolomorphicFixedPt_cp1Scale h0 h1
    let fixSet := let _ : FiniteDimensional ℝ (Fin 1 → ℂ) := Module.Finite.trans ℂ (Fin 1 → ℂ)
      fixedPointFinset 𝓘(ℝ, Fin 1 → ℂ) hf.continuous (fun x ↦ (hnd x).isNondegenerateFixedPt_real
        (Fin 1 → ℂ) ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.1))
    holomorphicLefschetzNumberCoeff (Fin 1 → ℂ) f hf hJ L =
        ∑ x ∈ fixSet, LinearMap.trace ℂ F L.toLinearMap / holomorphicFixedPointDet (Fin 1 → ℂ) f x ∧
      holomorphicLefschetzNumberCoeff (Fin 1 → ℂ) f hf hJ L =
        LinearMap.trace ℂ F L.toLinearMap ∧ fixSet.card = 2 ∧ (1 - lam)⁻¹ + (1 - lam⁻¹)⁻¹ = 1 := by
  classical
  intro f hf hJ hnd fixSet
  let x1 : {x : ℙ ℂ (Fin 2 → ℂ) // f x = x} := ⟨affineParam 1 0, by simp [f]⟩
  let x0 : {x : ℙ ℂ (Fin 2 → ℂ) // f x = x} := ⟨affineParam 0 0, by simp [f]⟩
  have hne : x1 ≠ x0 := fun h ↦ by
    have hval : affineParam 1 0 = affineParam 0 0 := congrArg Subtype.val h
    exact affineParam_zero_notMem_affineOpen (by decide : (1 : Fin 2) ≠ 0)
      (by rw [← hval]; exact affineParam_mem_affineOpen 1 0)
  have hset : fixSet = {x1, x0} := by
    ext x
    simp only [fixSet, mem_fixedPointFinset, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact ((cp1Scale_fixedPt_iff h0 h1 x.1).mp x.2).imp Subtype.ext Subtype.ext
  have hinv_sum : (1 - lam)⁻¹ + (1 - lam⁻¹)⁻¹ = 1 := by
    have hsub1 : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
    have hsub2 : 1 - lam⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦ h1 (inv_eq_one.mp h.symm)
    field_simp [hsub1, hsub2]; ring
  have hlhs := holomorphicLefschetzNumberCoeff_projectiveLine f hf hJ L
  have hrhs : (∑ x ∈ fixSet,
      LinearMap.trace ℂ F L.toLinearMap / holomorphicFixedPointDet (Fin 1 → ℂ) f x) =
      LinearMap.trace ℂ F L.toLinearMap := by
    rw [hset, Finset.sum_pair hne, holomorphicFixedPointDet_cp1Scale_one_zero h0,
      holomorphicFixedPointDet_cp1Scale_zero_zero h0, div_eq_mul_inv, div_eq_mul_inv,
      ← mul_add, hinv_sum, mul_one]
  exact ⟨hlhs.trans hrhs.symm, hlhs, by rw [hset, Finset.card_pair hne], hinv_sum⟩

/-- **Under standard Lean axioms, algebraic Woods Hole cancellation base case**: on `Fin 1 → ℂ`
with
$B = (1 + i)\,\mathrm{id}$, $\det_{\mathbb{C}}(I - B) = -i$ is non-real, its conjugate $+i$
cancels against $\det_{\mathbb{R}}(I - B_{\mathbb{R}}) = 1$, and the quotient equals $(-i)^{-1} =
i$. -/
theorem holomorphicLefschetz_baseCase_woodsHole_cancellation :
    let B : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) := (1 + Complex.I) • LinearMap.id
    LinearMap.det (LinearMap.id - B) = -Complex.I ∧
      LinearMap.det ((LinearMap.id : (Fin 1 → ℂ) →ₗ[ℝ] (Fin 1 → ℂ)) - B.restrictScalars ℝ) = 1 ∧
      starRingEnd ℂ (LinearMap.det (LinearMap.id - B)) /
          ((LinearMap.det ((LinearMap.id : (Fin 1 → ℂ) →ₗ[ℝ] (Fin 1 → ℂ)) -
            B.restrictScalars ℝ) : ℝ) : ℂ) = (LinearMap.det (LinearMap.id - B))⁻¹ ∧
      (LinearMap.det (LinearMap.id - B))⁻¹ = Complex.I := by
  intro B
  have hdetC : LinearMap.det (LinearMap.id - B) = -Complex.I := by
    rw [show (LinearMap.id - B : (Fin 1 → ℂ) →ₗ[ℂ] _) = (-Complex.I) • LinearMap.id by
      ext v k; simp [B, add_mul], LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun,
      pow_one, mul_one]
  have hdetR : LinearMap.det ((LinearMap.id : (Fin 1 → ℂ) →ₗ[ℝ] _) - B.restrictScalars ℝ) = 1 := by
    rw [det_id_sub_restrictScalars_real B, hdetC, Complex.normSq_neg, Complex.normSq_I]
  refine ⟨hdetC, hdetR, woodsHole_cancellation B (by rw [hdetC]; simp), ?_⟩
  rw [hdetC, inv_neg, Complex.inv_I, _root_.neg_neg]

/-- **Sharpness (under standard Lean axioms) counterexample (compactness)**: on non-compact
$\mathbb{C}$ (`Fin 1 → ℂ`),
$z \mapsto z + 1$ is holomorphic and fixed-point-free (vacuously nondegenerate), yet
$H^{0,0}_{\bar\partial}(\mathbb{C}; \mathbb{C})$ is infinite-dimensional. -/
theorem holomorphicLefschetz_sharpness_noncompact_complex_shift :
    let f : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun z ↦ z + fun _ ↦ (1 : ℂ)
    ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ f ∧
      IsPseudoholomorphic (ofComplexManifold (Fin 1 → ℂ) (Fin 1 → ℂ))
        (ofComplexManifold (Fin 1 → ℂ) (Fin 1 → ℂ)) f ∧
      (∀ z : Fin 1 → ℂ, f z ≠ z) ∧
      (∀ z : {z : Fin 1 → ℂ // f z = z}, IsNondegenerateHolomorphicFixedPt (Fin 1 → ℂ) f z.1) ∧
      ¬ FiniteDimensional ℂ (dolbeaultCohomology (Fin 1 → ℂ) (Fin 1 → ℂ) ℂ 0 0) := by
  intro f
  have hfC : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ∞ f :=
    contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const)
  have hno : ∀ z : Fin 1 → ℂ, f z ≠ z := fun z hz ↦ by have h0 := congrFun hz 0; simp [f] at h0
  refine ⟨by simpa only [modelWithCornersSelf_restrictScalars] using hfC.restrictScalars ℝ,
    isPseudoholomorphic_ofComplexManifold_iff.mpr (hfC.mdifferentiable (by simp)), hno,
    fun z ↦ absurd z.2 (hno z.1), fun hfin ↦ ?_⟩
  have _ : FiniteDimensional ℂ C^∞⟮𝓘(ℂ, Fin 1 → ℂ), Fin 1 → ℂ; 𝓘(ℂ, ℂ), ℂ⟯ :=
    Module.Finite.equiv (dolbeaultCohomology.zeroZeroEquiv (Fin 1 → ℂ) (Fin 1 → ℂ) ℂ)
  let monomial : ℕ → C^∞⟮𝓘(ℂ, Fin 1 → ℂ), Fin 1 → ℂ; 𝓘(ℂ, ℂ), ℂ⟯ := fun n ↦
    ⟨fun z ↦ (z 0) ^ n,
      contMDiff_iff_contDiff.mpr ((contDiff_apply ℂ (fun _ : Fin 1 ↦ ℂ) (0 : Fin 1)).pow n)⟩
  have hli : LinearIndependent ℂ monomial := by
    rw [linearIndependent_iff']
    intro s g hg n hn
    let ev (w : ℂ) : C^∞⟮𝓘(ℂ, Fin 1 → ℂ), Fin 1 → ℂ; 𝓘(ℂ, ℂ), ℂ⟯ →ₗ[ℂ] ℂ :=
      { toFun := fun u ↦ u (fun _ ↦ w), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let p : Polynomial ℂ := ∑ k ∈ s, Polynomial.C (g k) * Polynomial.X ^ k
    have hp : p = 0 := Polynomial.funext fun w ↦ by
      have h := congrArg (ev w) hg
      simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simpa [ev, monomial] using h
    have hc := congrArg (Polynomial.lcoeff ℂ n) hp
    rw [map_sum, map_zero] at hc
    simpa [p, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hn] using hc
  have _ : Finite ℕ := LinearIndependent.finite hli
  exact not_finite ℕ

/-- **Sharpness (under standard Lean axioms) counterexample (nondegeneracy on `ℂℙ¹`)**: `id : ℂℙ¹ →
ℂℙ¹` has
$L_{\bar\partial}(\mathrm{id}) = 1 \neq 0$, yet every point fails
`TauCeti.IsNondegenerateHolomorphicFixedPt` with `holomorphicFixedPointDet = 0`. -/
theorem holomorphicLefschetz_sharpness_degenerate_cp1_id :
    holomorphicLefschetzNumber (Fin 1 → ℂ) (id : ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin 2 → ℂ))
        contMDiff_id (isPseudoholomorphic_id (ofComplexManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)))) =
        1 ∧
      holomorphicLefschetzNumber (Fin 1 → ℂ) (id : ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin 2 → ℂ))
        contMDiff_id (isPseudoholomorphic_id (ofComplexManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)))) ≠
        0 ∧
      ∀ x : ℙ ℂ (Fin 2 → ℂ),
        ¬ IsNondegenerateHolomorphicFixedPt (Fin 1 → ℂ) (id : ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin 2 → ℂ))
            x ∧
          holomorphicFixedPointDet (Fin 1 → ℂ) (id : ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin 2 → ℂ))
            ⟨x, rfl⟩ = 0 := by
  have hval : holomorphicLefschetzNumber (Fin 1 → ℂ) (id : ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin 2 → ℂ))
      contMDiff_id (isPseudoholomorphic_id (ofComplexManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)))) = 1 :=
    by rw [holomorphicLefschetzNumber_def, holomorphicLefschetzNumberCoeff_projectiveLine]; simp
  refine ⟨hval, by rw [hval]; exact one_ne_zero, fun x ↦ ?_⟩
  have hdet : holomorphicFixedPointDet (Fin 1 → ℂ)
      (id : ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin 2 → ℂ)) ⟨x, rfl⟩ = 0 := by
    have hfp : fixedPointDerivative 𝓘(ℂ, Fin 1 → ℂ)
        (id : ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin 2 → ℂ)) ⟨x, rfl⟩ = LinearMap.id := by
      ext v; rw [fixedPointDerivative_apply, mfderiv_id]; rfl
    rw [holomorphicFixedPointDet_def, hfp, sub_self,
      show (0 : TangentSpace 𝓘(ℂ, Fin 1 → ℂ) x →ₗ[ℂ] _) = (0 : ℂ) • LinearMap.id by ext v; simp,
      LinearMap.det_smul, LinearMap.det_id,
      show Module.finrank ℂ (TangentSpace 𝓘(ℂ, Fin 1 → ℂ) x) = 1 from Module.finrank_fin_fun ℂ,
      pow_one, zero_mul]
  exact ⟨fun hx ↦ hx.2 hdet, hdet⟩

end StandardAxiomsWitnesses

end TauCeti
