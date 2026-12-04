/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CompleteElectrodeModel.Basic

import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

/-!
# Complete Electrode Model: Compact-Error Coercivity, Impedance Operator, and Sharpness

Standard Lean axioms well-posedness, operator properties, conductivity-perturbation stability,
concrete planar unit-disk examples, and hypothesis-sharpness counterexamples for the
Somersalo--Cheney--Isaacson complete electrode model (CEM):

1. **Compact-Error Coercivity (`isCoercive_cemBilinearFormL`)**: proves electrode-voltage control
   `norm_electrode_voltage_mul_sqrt_le`, applies Peetre's compact-error lemma
   (`ContinuousLinearMap.exists_pos_mul_norm_le_of_compact_estimate`) with Rellich--Kondrachov
   compactness of `W1p.valueL` on preconnected bounded Lipschitz domains (`0 < d`, `[NeZero L]`,
   `0 < σ_∂(e ℓ)`) to establish the CEM Poincaré--Friedrichs inequality
   `exists_cem_poincare_friedrichs`, and deduces uniform coercivity `exists_uniform_cem_coercivity`
   and `isCoercive_cemBilinearFormL`.
2. **Lax--Milgram Well-Posedness, Impedance Operator & Forward Map**: constructs unique weak
   solutions (`existsUnique_cem_solution`), the continuous linear solution operator `cemSolutionL`,
   interior potential operator `cemPotentialL`, and grounded current-to-voltage impedance operator
   `cemVoltageL`, proving power dissipation, reciprocity (`inner_cemVoltageL_symm`), strict
   positive definiteness (`inner_cemVoltageL_self_pos`), coercivity and invertibility
   (`cemVoltageEquiv`), a priori bounds, uniform $L^\infty$-Lipschitz perturbation stability
   (`exists_cem_lipschitz_perturbation`), and the multi-pattern stacked forward maps
   `cemStackedForward` and `cemFlatStackedForward`.
3. **Planar Unit-Disk Configuration & Sharpness Counterexamples**: constructs an explicit antipodal
   $2$-electrode array `unitDiskTwoElectrodeArray` on the planar unit disk $B(0, 1) \subseteq
   \mathbb{R}^2$, verifies well-posedness and nontrivial voltage responses for both homogeneous and
   inhomogeneous $\exp(x_1)$ conductivities, and proves sharpness counterexamples refuting
   coercivity when $\sigma_\partial(e_\ell) = 0$, refuting coercivity/uniqueness without voltage
   grounding, and refuting existence when Kirchhoff's current law $\sum_\ell I_\ell = 0$ is
   violated.

## Main definitions

* `PaperLib.PDE.cemSolutionL`, `PaperLib.PDE.cemPotentialL`, `PaperLib.PDE.cemVoltageL`,
  `PaperLib.PDE.cemVoltageEquiv`, `PaperLib.PDE.cemStackedForward`,
  `PaperLib.PDE.cemFlatStackedForward`.
* `PaperLib.PDE.unitDiskOpens`, `PaperLib.PDE.unitDiskEastPt`, `PaperLib.PDE.unitDiskWestPt`,
  `PaperLib.PDE.unitDiskTwoElectrodeArray`.
* `PaperLib.PDE.UngroundedCemState`, `PaperLib.PDE.ungroundedCemElectrodeGapL`,
  `PaperLib.PDE.ungroundedCemContactFormL`, `PaperLib.PDE.ungroundedCemBilinearFormL`,
  `PaperLib.PDE.cemGaugeState`.

## Main results

* `PaperLib.PDE.norm_electrode_voltage_mul_sqrt_le`, `PaperLib.PDE.exists_cem_poincare_friedrichs`,
  `PaperLib.PDE.exists_uniform_cem_coercivity`, `PaperLib.PDE.isCoercive_cemBilinearFormL`,
  `PaperLib.PDE.ElectrodeArray.isCoercive_cemBilinearFormL`.
* `PaperLib.PDE.existsUnique_cem_functional_solution`, `PaperLib.PDE.existsUnique_cem_solution`,
  `PaperLib.PDE.norm_cemSolutionL_le`, `PaperLib.PDE.inner_cemVoltageL_eq_cemBilinearFormL`,
  `PaperLib.PDE.inner_cemVoltageL_symm`, `PaperLib.PDE.inner_cemVoltageL_self_pos`,
  `PaperLib.PDE.isCoercive_cemVoltageFormL`.
* `PaperLib.PDE.exists_cem_lipschitz_perturbation`, `PaperLib.PDE.norm_cemFlatStackedForward`,
  `PaperLib.PDE.kirchhoffSum_cemStackedForward_row`,
  `PaperLib.PDE.exists_cemStackedForward_lipschitz`.
* `PaperLib.PDE.not_isCoercive_cemBilinearFormL_empty_electrodes`,
  `PaperLib.PDE.not_isCoercive_cemBilinearFormL_of_surfaceMeasure_eq_zero`,
  `PaperLib.PDE.ungroundedCemBilinearFormL_cemGaugeState_left`,
  `PaperLib.PDE.not_isCoercive_ungroundedCemBilinearFormL`,
  `PaperLib.PDE.not_unique_ungrounded_cem_solution`,
  `PaperLib.PDE.kirchhoffSum_eq_zero_of_ungrounded_cem_solution`,
  `PaperLib.PDE.not_exists_ungrounded_cem_solution_of_sum_ne_zero`.

## References

* E. Somersalo, M. Cheney, and D. Isaacson, *Existence and Uniqueness for Electrode Models for
  Electric Current Computed Tomography*, SIAM J. Appl. Math. 52 (1992), no. 4, 1023–1040,
  DOI: `10.1137/0152060`.
* N. Hyvönen, *Complete Electrode Model of Electrical Impedance Tomography: Approximation
  Properties and Characterization of Inclusions*, SIAM J. Appl. Math. 64 (2004), no. 3, 902–931,
  DOI: `10.1137/s0036139903423303`.
* A. Lechleiter, N. Hyvönen, and H. Hakula, *The Factorization Method Applied to the Complete
  Electrode Model of Impedance Tomography*, SIAM J. Appl. Math. 68 (2008), no. 4, 1097–1121,
  DOI: `10.1137/070683295`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer (2001), DOI: `10.1007/978-3-642-61798-0`.
* L. C. Evans, *Partial Differential Equations*, Graduate Studies in Mathematics 19, AMS (2010),
  DOI: `10.1090/gsm/019`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.PDE

open TauCeti TauCeti.PDE

/-! ### Section 1: Compact-Error Coercivity of the Complete-Electrode Form -/

section Coercivity

private lemma integrable_weighted_inner_lp2 {X J : Type*} [MeasurableSpace X]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] {μ : Measure X} {w : X → ℝ}
    (hw : MemLp w ⊤ μ) (U V : Lp J 2 μ) :
    Integrable (fun x ↦ w x * ⟪U x, V x⟫_ℝ) μ :=
  (L2.integrable_inner U V).mul_of_top_right hw

private lemma norm_withLp2_fst_le {A B : Type*} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] (x : WithLp 2 (A × B)) : ‖x.fst‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith [sq_nonneg ‖x.snd‖]

private lemma norm_withLp2_snd_le {A B : Type*} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] (x : WithLp 2 (A × B)) : ‖x.snd‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith [sq_nonneg ‖x.fst‖]

private lemma norm_withLp2_le_add {A B : Type*} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] (x : WithLp 2 (A × B)) : ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
  refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [norm_nonneg x.fst, norm_nonneg x.snd]

/-- Electrode constant control: on any bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), the `ℓ`-th
electrode potential satisfies `|U_ℓ| * √(σ_∂(e ℓ)) ≤ ‖γ_{e_ℓ} u‖ + ‖cemElectrodeGapL ℓ (u, U)‖`. -/
theorem norm_electrode_voltage_mul_sqrt_le {d L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (ℓ : Fin L) (X : CemState Ω L) :
    |(X.snd : EuclideanSpace ℝ (Fin L)) ℓ| *
        Real.sqrt (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ)).toReal ≤
      ‖partialBoundaryTraceL hd hΩ (e ℓ) X.fst‖ + ‖cemElectrodeGapL hd hΩ e ℓ X‖ := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have hconst : Lp.const 2
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))
      ((X.snd : EuclideanSpace ℝ (Fin L)) ℓ) =
      partialBoundaryTraceL hd hΩ (e ℓ) X.fst - cemElectrodeGapL hd hΩ e ℓ X := by
    rw [cemElectrodeGapL_apply, sub_sub_cancel]
  have hnorm := Lp.norm_const'
    (μ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))
    (p := 2) ((X.snd : EuclideanSpace ℝ (Fin L)) ℓ) (by norm_num) ENNReal.ofNat_ne_top
  have hmu : ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)).real
      Set.univ ^ (1 / (2 : ℝ≥0∞).toReal) =
      Real.sqrt (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ)).toReal := by
    rw [Measure.real_def, Measure.restrict_apply_univ, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
  rw [Real.norm_eq_abs, hmu] at hnorm
  rw [← hnorm, hconst]
  exact norm_sub_le _ _

private abbrev cemGapSpace {d L : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 fun ℓ : Fin L ↦
    Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))

private def cemGapTupleL {d L : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) :
    CemState Ω L →L[ℝ] cemGapSpace Ω e :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ WithLp.toLp 2 (fun ℓ : Fin L ↦ cemElectrodeGapL hd hΩ e ℓ X)
      map_add' := fun X Y ↦ PiLp.ext fun ℓ ↦ map_add (cemElectrodeGapL hd hΩ e ℓ) X Y
      map_smul' := fun c X ↦ PiLp.ext fun ℓ ↦ map_smul (cemElectrodeGapL hd hΩ e ℓ) c X }
    (Real.sqrt (∑ ℓ : Fin L, ‖cemElectrodeGapL hd hΩ e ℓ‖ ^ 2)) fun X ↦
    le_of_sq_le_sq
      (by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [PiLp.norm_sq_eq_of_L2, mul_pow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
        exact Finset.sum_le_sum fun ℓ _ ↦
          (pow_le_pow_left₀ (norm_nonneg _)
            ((cemElectrodeGapL hd hΩ e ℓ).le_opNorm X) 2).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg X))

private def cemPrincipalL {d L : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) :
    CemState Ω L →L[ℝ]
      WithLp 2 (Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) × cemGapSpace Ω e) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp (cemPotentialProjL Ω L)).prod
      (cemGapTupleL hd hΩ e))

private lemma norm_cemPrincipalL_sq {d L : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (X : CemState Ω L) :
    ‖cemPrincipalL hd hΩ e X‖ ^ 2 =
      ‖W1p.gradient X.fst‖ ^ 2 + ∑ ℓ : Fin L, ‖cemElectrodeGapL hd hΩ e ℓ X‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖W1p.gradientL (cemPotentialProjL Ω L X)‖ ^ 2 + ‖cemGapTupleL hd hΩ e X‖ ^ 2 = _
  rw [cemPotentialProjL_apply, W1p.gradientL_apply, PiLp.norm_sq_eq_of_L2]
  rfl

private lemma norm_euclidean_le_sum_abs {L : ℕ} (V : EuclideanSpace ℝ (Fin L)) :
    ‖V‖ ≤ ∑ ℓ : Fin L, |V ℓ| := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  have hsq : ∀ s : Finset (Fin L), ∑ ℓ ∈ s, ‖V ℓ‖ ^ 2 ≤ (∑ ℓ ∈ s, |V ℓ|) ^ 2 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Real.norm_eq_abs, sq_abs]
      have hnn : 0 ≤ ∑ ℓ ∈ s, |V ℓ| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have habs : 0 ≤ |V a| := abs_nonneg _
      nlinarith [sq_abs (V a)]
  exact hsq Finset.univ

/-- **Complete-electrode Poincaré--Friedrichs inequality (standard Lean axioms only)**: on any
  preconnected bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) with `0 < L` (`[NeZero L]`) and `0 < σ_∂(e ℓ)` for every
`ℓ : Fin L`, the gradient and electrode potential gaps jointly control the full `CemState Ω L`
norm. -/
theorem exists_cem_poincare_friedrichs {d L : ℕ} [NeZero L] (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {e : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    (he : ∀ ℓ : Fin L, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ)) :
    ∃ cPF : ℝ, 0 < cPF ∧ ∀ X : CemState Ω L,
      cPF * ‖X‖ ^ 2 ≤
        ‖W1p.gradient X.fst‖ ^ 2 + ∑ ℓ : Fin L, ‖cemElectrodeGapL hd hΩ e ℓ X‖ ^ 2 := by
  have hsurf_fin := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  let T := cemPrincipalL hd hΩ e
  let K₀ : CemState Ω L →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp (cemPotentialProjL Ω L)
  have hK₀ : IsCompactOperator K₀ :=
    (isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ).comp_clm (cemPotentialProjL Ω L)
  let m : Fin L → ℝ := fun ℓ ↦
    Real.sqrt (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ)).toReal
  have hm_pos : ∀ ℓ : Fin L, 0 < m ℓ := fun ℓ ↦
    Real.sqrt_pos.mpr (ENNReal.toReal_pos (he ℓ).ne' (measure_lt_top _ (e ℓ)).ne)
  let B : Fin L → ℝ := fun ℓ ↦ ‖partialBoundaryTraceL hd hΩ (e ℓ)‖
  let C₁ : ℝ := 1 + ∑ ℓ : Fin L, (m ℓ)⁻¹ * (B ℓ + 1)
  let C₂ : ℝ := 1 + ∑ ℓ : Fin L, (m ℓ)⁻¹ * B ℓ
  have hC₂_pos : 0 < C₂ := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (inv_nonneg.mpr (hm_pos ℓ).le) (norm_nonneg _))
  let K := C₂ • K₀
  have hK : IsCompactOperator K := hK₀.smul C₂
  have hbound : ∀ X : CemState Ω L, ‖X‖ ≤ C₁ * ‖T X‖ + ‖K X‖ := fun X ↦ by
    have hgrad_le : ‖W1p.gradient X.fst‖ ≤ ‖T X‖ := by
      rw [← W1p.gradientL_apply, ← cemPotentialProjL_apply Ω L X]
      exact norm_withLp2_fst_le (T X)
    have hgap_le : ∀ ℓ : Fin L, ‖cemElectrodeGapL hd hΩ e ℓ X‖ ≤ ‖T X‖ := fun ℓ ↦
      (PiLp.norm_apply_le (cemGapTupleL hd hΩ e X) ℓ).trans (norm_withLp2_snd_le (T X))
    have hfst : ‖X.fst‖ ≤ ‖T X‖ + ‖K₀ X‖ := by
      have h1 := W1p.norm_le_norm_value_add_norm_gradient X.fst
      have hval : ‖W1p.value X.fst‖ = ‖K₀ X‖ := by
        rw [← W1p.valueL_apply, ← cemPotentialProjL_apply Ω L X]; rfl
      linarith
    have hcoord : ∀ ℓ : Fin L, |(X.snd : EuclideanSpace ℝ (Fin L)) ℓ| ≤
        (m ℓ)⁻¹ * (B ℓ + 1) * ‖T X‖ + (m ℓ)⁻¹ * B ℓ * ‖K₀ X‖ := fun ℓ ↦ by
      have hmul := norm_electrode_voltage_mul_sqrt_le hd hΩ e ℓ X
      have htr : ‖partialBoundaryTraceL hd hΩ (e ℓ) X.fst‖ ≤ B ℓ * (‖T X‖ + ‖K₀ X‖) :=
        ((partialBoundaryTraceL hd hΩ (e ℓ)).le_opNorm X.fst).trans
          (mul_le_mul_of_nonneg_left hfst (norm_nonneg _))
      have hstep : |(X.snd : EuclideanSpace ℝ (Fin L)) ℓ| * m ℓ ≤
          (B ℓ + 1) * ‖T X‖ + B ℓ * ‖K₀ X‖ := by linarith [hgap_le ℓ]
      have hinv := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (hm_pos ℓ).le)
      have hcancel : (m ℓ)⁻¹ * (|(X.snd : EuclideanSpace ℝ (Fin L)) ℓ| * m ℓ) =
          |(X.snd : EuclideanSpace ℝ (Fin L)) ℓ| := by
        rw [mul_comm _ (m ℓ), inv_mul_cancel_left₀ (hm_pos ℓ).ne']
      linarith
    have hsnd : ‖X.snd‖ ≤ (∑ ℓ : Fin L, (m ℓ)⁻¹ * (B ℓ + 1)) * ‖T X‖ +
        (∑ ℓ : Fin L, (m ℓ)⁻¹ * B ℓ) * ‖K₀ X‖ := by
      have h1 : ‖X.snd‖ ≤ ∑ ℓ : Fin L, |(X.snd : EuclideanSpace ℝ (Fin L)) ℓ| :=
        norm_euclidean_le_sum_abs (X.snd : EuclideanSpace ℝ (Fin L))
      have h2 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦ hcoord ℓ
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at h2
      exact h1.trans h2
    have hKX : ‖K X‖ = C₂ * ‖K₀ X‖ := by
      change ‖C₂ • K₀ X‖ = C₂ * ‖K₀ X‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hC₂_pos]
    have htot := norm_withLp2_le_add X
    dsimp only [C₁, C₂] at hKX ⊢
    linarith
  have hdisj : Disjoint T.ker (⊤ : Submodule ℝ (CemState Ω L)) := by
    rw [Submodule.disjoint_def]
    intro X hTX _
    have hTX0 : T X = 0 := LinearMap.mem_ker.mp hTX
    have hT0 : ‖T X‖ ^ 2 = 0 := by rw [hTX0, norm_zero, sq, mul_zero]
    rw [norm_cemPrincipalL_sq hd hΩ e X] at hT0
    have hsum_nn : 0 ≤ ∑ ℓ : Fin L, ‖cemElectrodeGapL hd hΩ e ℓ X‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hgrad0_sq : ‖W1p.gradient X.fst‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖W1p.gradient X.fst‖]
    have hgrad0 : W1p.gradient X.fst = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hgrad0_sq)
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad0
    have htr : frontierTraceEuclidL hd hΩ X.fst =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c :=
      frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ continuousOn_const hc
    have hU_eq : ∀ ℓ : Fin L, (X.snd : EuclideanSpace ℝ (Fin L)) ℓ = c := fun ℓ ↦ by
      have hgap_sq : ‖cemElectrodeGapL hd hΩ e ℓ X‖ ^ 2 = 0 := by
        have hle1 : ‖cemElectrodeGapL hd hΩ e ℓ X‖ ^ 2 ≤
            ∑ j : Fin L, ‖cemElectrodeGapL hd hΩ e j X‖ ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin L ↦ ‖cemElectrodeGapL hd hΩ e j X‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
        linarith [sq_nonneg ‖W1p.gradient X.fst‖, sq_nonneg ‖cemElectrodeGapL hd hΩ e ℓ X‖]
      have hgap0 : cemElectrodeGapL hd hΩ e ℓ X = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hgap_sq)
      let μ_ℓ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)
      have hne : (ae μ_ℓ).NeBot :=
        ae_neBot.mpr (by rw [ne_eq, Measure.restrict_eq_zero]; exact (he ℓ).ne')
      have hae_eq : ∀ᵐ _ ∂μ_ℓ, c - (X.snd : EuclideanSpace ℝ (Fin L)) ℓ = 0 := by
        filter_upwards [cemElectrodeGapL_ae_eq hd hΩ e ℓ X,
          partialBoundaryTraceL_ae_eq hd hΩ (e ℓ) X.fst, ae_restrict_of_ae htr,
          hgap0 ▸ Lp.coeFn_zero ℝ 2 μ_ℓ] with x hx1 hx2 hx3 hx4
        rw [← hx3, ← hx2, ← hx1, hx4, Pi.zero_apply]
      linarith [hae_eq.exists.choose_spec]
    have hsum0 : ∑ ℓ : Fin L, (X.snd : EuclideanSpace ℝ (Fin L)) ℓ = 0 :=
      (mem_zeroSumSubmodule_iff _).mp X.snd.2
    have hLc : (L : ℝ) * c = 0 := by
      have hconst : ∑ _ℓ : Fin L, c = (L : ℝ) * c := by simp
      rw [← hconst, ← Finset.sum_congr rfl fun ℓ _ ↦ hU_eq ℓ]
      exact hsum0
    have hc0 : c = 0 := (mul_eq_zero.mp hLc).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne L))
    have hsnd0 : X.snd = 0 := by ext ℓ; rw [hU_eq ℓ, hc0]; rfl
    have hfst0 : X.fst = 0 := by
      refine W1p.ext_value (Lp.ext ?_)
      have hval0 : W1p.value (0 : W1p volume Ω 2) = 0 :=
        (W1p.valueL_apply (0 : W1p volume Ω 2)).symm.trans (map_zero W1p.valueL)
      filter_upwards [hc, Lp.coeFn_zero ℝ 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx1 hx2
      rw [hx1, hc0, hval0, hx2]; rfl
    apply WithLp.ofLp_injective 2
    ext1
    · exact hfst0
    · exact hsnd0
  obtain ⟨c, hc, hlin⟩ := T.exists_pos_mul_norm_le_of_compact_estimate hK hbound isClosed_univ hdisj
  refine ⟨c ^ 2, sq_pos_of_pos hc, fun X ↦ ?_⟩
  have h1 : c * ‖X‖ ≤ ‖T X‖ := hlin X Submodule.mem_top
  have h2 := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg X)) h1 2
  rwa [mul_pow, norm_cemPrincipalL_sq hd hΩ e X] at h2

private lemma const_mul_norm_sq_le_cemInteriorFormL {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {σ₀ : ℝ} (hlow : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), σ₀ ≤ σ x)
    (u : W1p volume Ω 2) :
    σ₀ * ‖W1p.gradient u‖ ^ 2 ≤ cemInteriorFormL hσ u u := by
  rw [cemInteriorFormL_apply, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  exact integral_mono_ae ((L2.integrable_inner _ _).const_mul σ₀)
    (integrable_weighted_inner_lp2 hσ (W1p.gradient u) (W1p.gradient u))
    (hlow.mono fun _ hx ↦ mul_le_mul_of_nonneg_right hx real_inner_self_nonneg)

/-- **Uniform coercivity of `cemBilinearFormL`** over all conductivities `σ ∈ L^∞(Ω)` bounded below
by `σ_min > 0`, with coercivity constant depending only on `(Ω, e, z, σ_min)`. -/
theorem exists_uniform_cem_coercivity {d L : ℕ} [NeZero L] (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {e : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    (he : ∀ ℓ : Fin L, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ))
    {z : Fin L → ℝ} (hz : ∀ ℓ : Fin L, 0 < z ℓ)
    {σ_min : ℝ} (hσ_min : 0 < σ_min) :
    ∃ α : ℝ, 0 < α ∧ ∀ {σ : EuclideanSpace ℝ (Fin d) → ℝ}
      (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), σ_min ≤ σ x) →
      ∀ (X : CemState Ω L),
      α * ‖X‖ * ‖X‖ ≤ cemBilinearFormL hd hΩ e z hσ X X := by
  obtain ⟨cPF, hcPF, hPF⟩ := exists_cem_poincare_friedrichs hd hΩ hconn he
  have hne : (Finset.univ : Finset (Fin L)).Nonempty :=
    ⟨⟨0, NeZero.pos L⟩, Finset.mem_univ _⟩
  let zinv_min : ℝ := Finset.univ.inf' hne fun ℓ : Fin L ↦ (z ℓ)⁻¹
  have hz_pos : 0 < zinv_min :=
    (Finset.lt_inf'_iff hne).mpr fun ℓ _ ↦ inv_pos.mpr (hz ℓ)
  let κ : ℝ := min σ_min zinv_min
  have hκ : 0 < κ := lt_min hσ_min hz_pos
  refine ⟨κ * cPF, mul_pos hκ hcPF, fun {σ} hσ hlow X ↦ ?_⟩
  have hint_le : κ * ‖W1p.gradient X.fst‖ ^ 2 ≤ cemInteriorFormL hσ X.fst X.fst :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (const_mul_norm_sq_le_cemInteriorFormL hσ hlow X.fst)
  have hcont_le : κ * (∑ ℓ : Fin L, ‖cemElectrodeGapL hd hΩ e ℓ X‖ ^ 2) ≤
      ∑ ℓ : Fin L, (z ℓ)⁻¹ *
        ⟪cemElectrodeGapL hd hΩ e ℓ X, cemElectrodeGapL hd hΩ e ℓ X⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    rw [real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (Finset.inf'_le (fun j : Fin L ↦ (z j)⁻¹) hℓ)) (sq_nonneg _)
  rw [cemBilinearFormL_eq_interior_add_sum_inner]
  have hpf_X := mul_le_mul_of_nonneg_left (hPF X) hκ.le
  linarith [sq ‖X‖]

/-- **Somersalo--Cheney--Isaacson coercivity (`IsCoercive`)** of `cemBilinearFormL` on any
preconnected bounded Lipschitz domain with `0 < L`, positive electrode surface measures, positive
contact impedances, and admissible conductivity `σ`. -/
theorem isCoercive_cemBilinearFormL {d L : ℕ} [NeZero L] (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {e : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    (he : ∀ ℓ : Fin L, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ))
    {z : Fin L → ℝ} (hz : ∀ ℓ : Fin L, 0 < z ℓ)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : IsAdmissibleConductivity (Ω : Set (EuclideanSpace ℝ (Fin d))) σ) :
    IsCoercive (cemBilinearFormL hd hΩ e z hσ.memLp_top) := by
  obtain ⟨σ₀, _, hσ₀, _, hbd⟩ := (isAdmissibleConductivity_iff.mp hσ).2
  obtain ⟨α, hα, hunif⟩ := exists_uniform_cem_coercivity hd hΩ hconn he hz hσ₀
  exact ⟨α, hα, fun X ↦ hunif hσ.memLp_top (hbd.mono fun _ hx ↦ hx.1) X⟩

/-- Convenience specialization of `isCoercive_cemBilinearFormL` to an `ElectrodeArray`. -/
theorem ElectrodeArray.isCoercive_cemBilinearFormL {d L : ℕ} [NeZero L] (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (E : ElectrodeArray (Ω : Set (EuclideanSpace ℝ (Fin d))) L)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : IsAdmissibleConductivity (Ω : Set (EuclideanSpace ℝ (Fin d))) σ) :
    IsCoercive (cemBilinearFormL hd hΩ E.patch E.impedance hσ.memLp_top) :=
  PaperLib.PDE.isCoercive_cemBilinearFormL hd hΩ hconn E.surfaceMeasure_patch_pos E.impedance_pos hσ

end Coercivity

/-! ### Section 2: Lax--Milgram Well-Posedness, Impedance Operator, and Perturbation Bounds -/

section WellPosednessAndImpedance

variable {d L : ℕ} [NeZero L] (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {e : Fin L → Set (EuclideanSpace ℝ (Fin d))}
  (he : ∀ ℓ : Fin L, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ))
  {z : Fin L → ℝ} (hz : ∀ ℓ : Fin L, 0 < z ℓ)
  {σ : EuclideanSpace ℝ (Fin d) → ℝ}
  (hσ : IsAdmissibleConductivity (Ω : Set (EuclideanSpace ℝ (Fin d))) σ)

include hconn he hz in
/-- Unique weak solvability of the CEM variational problem for any continuous linear functional
`F ∈ StrongDual ℝ (CemState Ω L)`. -/
theorem existsUnique_cem_functional_solution (F : StrongDual ℝ (CemState Ω L)) :
    ∃! X : CemState Ω L, ∀ Y : CemState Ω L,
      cemBilinearFormL hd hΩ e z hσ.memLp_top X Y = F Y :=
  (isCoercive_cemBilinearFormL hd hΩ hconn he hz hσ).existsUnique_forall_eq F

include hconn he hz in
/-- **Somersalo--Cheney--Isaacson existence and uniqueness**: for every Kirchhoff current pattern
`I ∈ zeroSumSubmodule L`, there exists a unique weak CEM state `X ∈ CemState Ω L` satisfying
`B_σ(X, Y) = ℓ_I(Y)` for all `Y ∈ CemState Ω L`. -/
theorem existsUnique_cem_solution (I : zeroSumSubmodule L) :
    ∃! X : CemState Ω L, ∀ Y : CemState Ω L,
      cemBilinearFormL hd hΩ e z hσ.memLp_top X Y = cemCurrentForcingL Ω I Y :=
  existsUnique_cem_functional_solution hd hΩ hconn he hz hσ (cemCurrentForcingL Ω I)

/-- Bundled continuous linear CEM solution operator `I ↦ (u_I, U_I)` from `zeroSumSubmodule L` to
`CemState Ω L`. -/
def cemSolutionL : zeroSumSubmodule L →L[ℝ] CemState Ω L :=
  let hB := isCoercive_cemBilinearFormL hd hΩ hconn he hz hσ
  hB.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (cemInrLI Ω L).toContinuousLinearMap

/-- Definitional unfolding of `cemSolutionL`. -/
theorem cemSolutionL_def :
    cemSolutionL hd hΩ hconn he hz hσ =
      (isCoercive_cemBilinearFormL hd hΩ hconn he hz hσ
        ).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
        (cemInrLI Ω L).toContinuousLinearMap := by rfl

/-- `cemSolutionL` satisfies the CEM variational identity against every test state `Y`. -/
theorem cemBilinearFormL_cemSolutionL (I : zeroSumSubmodule L) (Y : CemState Ω L) :
    cemBilinearFormL hd hΩ e z hσ.memLp_top (cemSolutionL hd hΩ hconn he hz hσ I) Y =
      cemCurrentForcingL Ω I Y := by
  have h1 : cemSolutionL hd hΩ hconn he hz hσ I =
      (isCoercive_cemBilinearFormL hd hΩ hconn he hz hσ).solutionOfInner (cemInrLI Ω L I) :=
    (IsCoercive.solutionOfInner_def _ _).symm
  rw [h1, IsCoercive.apply_solutionOfInner_eq_inner, ← cemCurrentForcingL_eq_state_inner]

/-- Uniqueness characterization of `cemSolutionL`. -/
theorem eq_cemSolutionL_of_variational {I : zeroSumSubmodule L} {X : CemState Ω L}
    (hX : ∀ Y : CemState Ω L,
      cemBilinearFormL hd hΩ e z hσ.memLp_top X Y = cemCurrentForcingL Ω I Y) :
    X = cemSolutionL hd hΩ hconn he hz hσ I := by
  refine ((isCoercive_cemBilinearFormL hd hΩ hconn he hz hσ).eq_solutionOfInner fun Y ↦ ?_).trans
    (IsCoercive.solutionOfInner_def _ _)
  rw [hX Y, cemCurrentForcingL_eq_state_inner]
  rfl

/-- Continuous linear interior potential operator `I ↦ u_I` into `W^{1,2}(Ω)`. -/
def cemPotentialL : zeroSumSubmodule L →L[ℝ] W1p volume Ω 2 :=
  (cemPotentialProjL Ω L).comp (cemSolutionL hd hΩ hconn he hz hσ)

/-- Definitional unfolding of `cemPotentialL`. -/
theorem cemPotentialL_def :
    cemPotentialL hd hΩ hconn he hz hσ =
      (cemPotentialProjL Ω L).comp (cemSolutionL hd hΩ hconn he hz hσ) := by rfl

@[simp, grind =]
theorem cemPotentialL_apply (I : zeroSumSubmodule L) :
    cemPotentialL hd hΩ hconn he hz hσ I = (cemSolutionL hd hΩ hconn he hz hσ I).fst := by
  rw [cemPotentialL_def, ContinuousLinearMap.comp_apply, cemPotentialProjL_apply]

/-- Continuous linear current-to-voltage impedance operator `R_σ : zeroSumSubmodule L →L[ℝ]
zeroSumSubmodule L` sending an injected current pattern `I` to the grounded electrode voltage `U_I`.
-/
def cemVoltageL : zeroSumSubmodule L →L[ℝ] zeroSumSubmodule L :=
  (cemVoltageProjL Ω L).comp (cemSolutionL hd hΩ hconn he hz hσ)

/-- Definitional unfolding of `cemVoltageL`. -/
theorem cemVoltageL_def :
    cemVoltageL hd hΩ hconn he hz hσ =
      (cemVoltageProjL Ω L).comp (cemSolutionL hd hΩ hconn he hz hσ) := by rfl

@[simp, grind =]
theorem cemVoltageL_apply (I : zeroSumSubmodule L) :
    cemVoltageL hd hΩ hconn he hz hσ I = (cemSolutionL hd hΩ hconn he hz hσ I).snd := by
  rw [cemVoltageL_def, ContinuousLinearMap.comp_apply, cemVoltageProjL_apply]

/-- A priori Lax--Milgram stability bound `‖cemSolutionL I‖ ≤ α⁻¹ * ‖I‖` for any coercivity
constant `α > 0` of `cemBilinearFormL`. -/
theorem norm_cemSolutionL_le {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ X : CemState Ω L, α * ‖X‖ * ‖X‖ ≤ cemBilinearFormL hd hΩ e z hσ.memLp_top X X)
    (I : zeroSumSubmodule L) :
    ‖cemSolutionL hd hΩ hconn he hz hσ I‖ ≤ α⁻¹ * ‖I‖ := by
  set X := cemSolutionL hd hΩ hconn he hz hσ I
  by_cases hX0 : X = 0
  · rw [hX0, norm_zero]; exact mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg I)
  · have hXpos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
    have h1 : α * ‖X‖ * ‖X‖ ≤ ‖I‖ * ‖X‖ := by
      calc α * ‖X‖ * ‖X‖ ≤ cemBilinearFormL hd hΩ e z hσ.memLp_top X X := hcoerc X
        _ = cemCurrentForcingL Ω I X := cemBilinearFormL_cemSolutionL hd hΩ hconn he hz hσ I X
        _ = ⟪I, X.snd⟫_ℝ := cemCurrentForcingL_eq_inner Ω I X
        _ ≤ ‖I‖ * ‖X.snd‖ := real_inner_le_norm I X.snd
        _ ≤ ‖I‖ * ‖X‖ := mul_le_mul_of_nonneg_left (norm_withLp2_snd_le X) (norm_nonneg I)
    have h2 : α * ‖X‖ ≤ ‖I‖ := le_of_mul_le_mul_right h1 hXpos
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hα.le)
    rwa [inv_mul_cancel_left₀ hα.ne'] at h3

/-- Mutual power dissipation identity `⟪I₁, R_σ I₂⟫_ℝ = B_σ(S_σ I₂, S_σ I₁)`. -/
theorem inner_cemVoltageL_eq_cemBilinearFormL (I₁ I₂ : zeroSumSubmodule L) :
    ⟪I₁, cemVoltageL hd hΩ hconn he hz hσ I₂⟫_ℝ =
      cemBilinearFormL hd hΩ e z hσ.memLp_top
        (cemSolutionL hd hΩ hconn he hz hσ I₂)
        (cemSolutionL hd hΩ hconn he hz hσ I₁) := by
  rw [cemBilinearFormL_symm, cemBilinearFormL_cemSolutionL, cemCurrentForcingL_eq_inner,
    cemVoltageL_apply]

/-- Diagonal power dissipation identity `⟪R_σ I, I⟫_ℝ = B_σ(S_σ I, S_σ I)`. -/
theorem inner_cemVoltageL_self_eq_cemBilinearFormL (I : zeroSumSubmodule L) :
    ⟪cemVoltageL hd hΩ hconn he hz hσ I, I⟫_ℝ =
      cemBilinearFormL hd hΩ e z hσ.memLp_top
        (cemSolutionL hd hΩ hconn he hz hσ I)
        (cemSolutionL hd hΩ hconn he hz hσ I) := by
  rw [real_inner_comm, inner_cemVoltageL_eq_cemBilinearFormL]

/-- **Reciprocity (symmetry)** of the current-to-voltage impedance operator `cemVoltageL`:
`⟪R_σ I₁, I₂⟫_ℝ = ⟪I₁, R_σ I₂⟫_ℝ` for all `I₁, I₂ ∈ zeroSumSubmodule L`. -/
theorem inner_cemVoltageL_symm (I₁ I₂ : zeroSumSubmodule L) :
    ⟪cemVoltageL hd hΩ hconn he hz hσ I₁, I₂⟫_ℝ =
      ⟪I₁, cemVoltageL hd hΩ hconn he hz hσ I₂⟫_ℝ := by
  rw [real_inner_comm, inner_cemVoltageL_eq_cemBilinearFormL,
    inner_cemVoltageL_eq_cemBilinearFormL, cemBilinearFormL_symm]

/-- Any nonzero Kirchhoff current pattern `I ≠ 0` produces a nonzero CEM state `cemSolutionL I ≠ 0`.
-/
theorem cemSolutionL_ne_zero {I : zeroSumSubmodule L} (hI : I ≠ 0) :
    cemSolutionL hd hΩ hconn he hz hσ I ≠ 0 := fun h0 ↦ by
  have htest := cemBilinearFormL_cemSolutionL hd hΩ hconn he hz hσ I (cemInrLI Ω L I)
  rw [h0, map_zero, zero_apply, cemCurrentForcingL_eq_inner, cemInrLI_snd,
    real_inner_self_eq_norm_sq] at htest
  exact hI (norm_eq_zero.mp (sq_eq_zero_iff.mp htest.symm))

/-- **Strict positive definiteness** of `cemVoltageL`: for every nonzero current `I ≠ 0`,
`0 < ⟪cemVoltageL I, I⟫_ℝ` (and hence `cemVoltageL I ≠ 0`). -/
theorem inner_cemVoltageL_self_pos {I : zeroSumSubmodule L} (hI : I ≠ 0) :
    0 < ⟪cemVoltageL hd hΩ hconn he hz hσ I, I⟫_ℝ := by
  obtain ⟨α, hα, hcoerc⟩ := isCoercive_cemBilinearFormL hd hΩ hconn he hz hσ
  rw [inner_cemVoltageL_self_eq_cemBilinearFormL]
  have hpos : 0 < ‖cemSolutionL hd hΩ hconn he hz hσ I‖ :=
    norm_pos_iff.mpr (cemSolutionL_ne_zero hd hΩ hconn he hz hσ hI)
  exact (mul_pos (mul_pos hα hpos) hpos).trans_le (hcoerc _)

/-- For every nonzero Kirchhoff current `I ≠ 0`, the induced grounded electrode voltage is nonzero.
-/
theorem cemVoltageL_ne_zero {I : zeroSumSubmodule L} (hI : I ≠ 0) :
    cemVoltageL hd hΩ hconn he hz hσ I ≠ 0 := fun h0 ↦ by
  have hpos := inner_cemVoltageL_self_pos hd hΩ hconn he hz hσ hI
  rw [h0, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Coercivity of the bilinear impedance form `(I₁, I₂) ↦ ⟪cemVoltageL I₁, I₂⟫_ℝ` on
`zeroSumSubmodule L`. -/
theorem isCoercive_cemVoltageFormL :
    IsCoercive ((innerSL ℝ).bilinearComp (cemVoltageL hd hΩ hconn he hz hσ)
      (ContinuousLinearMap.id ℝ (zeroSumSubmodule L))) := by
  obtain ⟨α, hα, hcoerc⟩ := isCoercive_cemBilinearFormL hd hΩ hconn he hz hσ
  let M : ℝ := ‖cemBilinearFormL hd hΩ e z hσ.memLp_top‖
  have hM1 : 0 < M + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  refine ⟨α * ((M + 1)⁻¹) ^ 2, mul_pos hα (sq_pos_of_pos (inv_pos.mpr hM1)), fun I ↦ ?_⟩
  change α * ((M + 1)⁻¹) ^ 2 * ‖I‖ * ‖I‖ ≤ ⟪cemVoltageL hd hΩ hconn he hz hσ I, I⟫_ℝ
  rw [inner_cemVoltageL_self_eq_cemBilinearFormL]
  set X := cemSolutionL hd hΩ hconn he hz hσ I
  have hlow_I : ‖I‖ ^ 2 ≤ (M + 1) * ‖X‖ * ‖I‖ := by
    calc ‖I‖ ^ 2 = ⟪I, I⟫_ℝ := (real_inner_self_eq_norm_sq I).symm
      _ = cemCurrentForcingL Ω I (cemInrLI Ω L I) := by
          rw [cemCurrentForcingL_eq_inner, cemInrLI_snd]
      _ = cemBilinearFormL hd hΩ e z hσ.memLp_top X (cemInrLI Ω L I) :=
          (cemBilinearFormL_cemSolutionL hd hΩ hconn he hz hσ I _).symm
      _ ≤ |cemBilinearFormL hd hΩ e z hσ.memLp_top X (cemInrLI Ω L I)| := le_abs_self _
      _ ≤ M * ‖X‖ * ‖cemInrLI Ω L I‖ := abs_cemBilinearFormL_le hd hΩ e z hσ.memLp_top X _
      _ = M * ‖X‖ * ‖I‖ := by rw [(cemInrLI Ω L).norm_map]
      _ ≤ (M + 1) * ‖X‖ * ‖I‖ := by nlinarith [norm_nonneg X, norm_nonneg I]
  have hnorm_le : (M + 1)⁻¹ * ‖I‖ ≤ ‖X‖ := by
    by_cases hI0 : I = 0
    · rw [hI0, norm_zero, mul_zero]; exact norm_nonneg X
    · have hIpos : 0 < ‖I‖ := norm_pos_iff.mpr hI0
      have h1 : ‖I‖ ≤ (M + 1) * ‖X‖ := by nlinarith
      exact (inv_mul_le_iff₀ hM1).mpr h1
  have hsq := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hM1.le) (norm_nonneg I)) hnorm_le 2
  have hcX := hcoerc X
  nlinarith [sq ‖X‖, sq ((M + 1)⁻¹ * ‖I‖)]

/-- Continuous linear automorphism `zeroSumSubmodule L ≃L[ℝ] zeroSumSubmodule L` induced by the
coercive current-to-voltage impedance operator `cemVoltageL` (with inverse equal to the grounded
voltage-to-current admittance operator). -/
def cemVoltageEquiv : zeroSumSubmodule L ≃L[ℝ] zeroSumSubmodule L :=
  (isCoercive_cemVoltageFormL hd hΩ hconn he hz hσ).continuousLinearEquivOfBilin

@[simp, grind =]
theorem cemVoltageEquiv_apply (I : zeroSumSubmodule L) :
    cemVoltageEquiv hd hΩ hconn he hz hσ I = cemVoltageL hd hΩ hconn he hz hσ I := by
  refine ext_inner_right ℝ fun W ↦ ?_
  exact (isCoercive_cemVoltageFormL hd hΩ hconn he hz hσ).continuousLinearEquivOfBilin_apply I W

end WellPosednessAndImpedance

/-! ### Section 3: Uniform Lipschitz Perturbation and Stacked Multi-Pattern Forward Map -/

section PerturbationAndForwardMap

private lemma abs_weighted_inner_le_eLpNorm_top {X J : Type*} [MeasurableSpace X]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] {μ : Measure X} {w : X → ℝ}
    (hw : MemLp w ⊤ μ) (U V : Lp J 2 μ) :
    |∫ x, w x * ⟪U x, V x⟫_ℝ ∂μ| ≤ (eLpNorm w ⊤ μ).toReal * ‖U‖ * ‖V‖ := by
  rw [← weightedLpInnerFormL_apply hw U V]
  let M : ℝ := (eLpNorm w ⊤ μ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  by_cases hU : U = 0
  · rw [hU, map_zero, zero_apply, abs_zero, norm_zero, mul_zero, zero_mul]
  by_cases hV : V = 0
  · rw [hV, map_zero, abs_zero, norm_zero, mul_zero]
  have hU_pos : 0 < ‖U‖ := norm_pos_iff.mpr hU
  have hV_pos : 0 < ‖V‖ := norm_pos_iff.mpr hV
  let U' : Lp J 2 μ := ‖U‖⁻¹ • U
  let V' : Lp J 2 μ := ‖V‖⁻¹ • V
  have hU'_norm : ‖U'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hU_pos), inv_mul_cancel₀ hU_pos.ne']
  have hV'_norm : ‖V'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hV_pos), inv_mul_cancel₀ hV_pos.ne']
  have hae_w : ∀ᵐ x ∂μ, |w x| ≤ M := by
    have hlt : eLpNormEssSup w μ < ⊤ := by
      have h := hw.eLpNorm_lt_top
      rwa [eLpNorm_exponent_top hw.aestronglyMeasurable] at h
    filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := μ)] with x hx
    have h1 := ENNReal.toReal_mono hlt.ne hx
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h1
    change |w x| ≤ (eLpNorm w ⊤ μ).toReal
    rwa [eLpNorm_exponent_top hw.aestronglyMeasurable]
  have hint_prod : Integrable (fun x ↦ w x * ⟪U' x, V' x⟫_ℝ) μ :=
    integrable_weighted_inner_lp2 hw U' V'
  have hint_dom : Integrable (fun x ↦ (M / 2) * (⟪U' x, U' x⟫_ℝ + ⟪V' x, V' x⟫_ℝ)) μ :=
    ((L2.integrable_inner U' U').add (L2.integrable_inner V' V')).const_mul (M / 2)
  have hunit : |weightedLpInnerFormL hw U' V'| ≤ M := by
    rw [weightedLpInnerFormL_apply]
    refine abs_integral_le_integral_abs.trans ?_
    have hmono : ∫ x, |w x * ⟪U' x, V' x⟫_ℝ| ∂μ ≤
        ∫ x, (M / 2) * (⟪U' x, U' x⟫_ℝ + ⟪V' x, V' x⟫_ℝ) ∂μ := by
      refine integral_mono_ae hint_prod.abs hint_dom (hae_w.mono fun x hwx ↦ ?_)
      dsimp only
      rw [abs_mul]
      have hcs : |⟪U' x, V' x⟫_ℝ| ≤ ‖U' x‖ * ‖V' x‖ := abs_real_inner_le_norm _ _
      have hamgm : 2 * (‖U' x‖ * ‖V' x‖) ≤ ⟪U' x, U' x⟫_ℝ + ⟪V' x, V' x⟫_ℝ := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        nlinarith [sq_nonneg (‖U' x‖ - ‖V' x‖)]
      have hprod := mul_le_mul hwx hcs (abs_nonneg _) hM_nn
      nlinarith [abs_nonneg (w x)]
    have heval : ∫ x, (M / 2) * (⟪U' x, U' x⟫_ℝ + ⟪V' x, V' x⟫_ℝ) ∂μ = M := by
      rw [integral_const_mul, integral_add (L2.integrable_inner U' U') (L2.integrable_inner V' V'),
        ← L2.inner_def, ← L2.inner_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hU'_norm, hV'_norm]
      ring
    exact hmono.trans_eq heval
  have hscale : weightedLpInnerFormL hw U V = ‖U‖ * ‖V‖ * weightedLpInnerFormL hw U' V' := by
    have hU_eq : ‖U‖ • U' = U := by rw [smul_smul, mul_inv_cancel₀ hU_pos.ne', one_smul]
    have hV_eq : ‖V‖ • V' = V := by rw [smul_smul, mul_inv_cancel₀ hV_pos.ne', one_smul]
    have h1 : weightedLpInnerFormL hw (‖U‖ • U') (‖V‖ • V') =
        ‖V‖ * weightedLpInnerFormL hw (‖U‖ • U') V' := by
      rw [(weightedLpInnerFormL hw (‖U‖ • U')).map_smul, smul_eq_mul]
    have h2 : weightedLpInnerFormL hw (‖U‖ • U') V' =
        ‖U‖ * weightedLpInnerFormL hw U' V' := by
      rw [(weightedLpInnerFormL hw).map_smul, smul_apply, smul_eq_mul]
    have hsm : weightedLpInnerFormL hw (‖U‖ • U') (‖V‖ • V') =
        ‖U‖ * ‖V‖ * weightedLpInnerFormL hw U' V' := by rw [h1, h2]; ring
    rwa [hU_eq, hV_eq] at hsm
  rw [hscale, abs_mul, abs_mul, abs_of_pos hU_pos, abs_of_pos hV_pos]
  calc ‖U‖ * ‖V‖ * |weightedLpInnerFormL hw U' V'| ≤ ‖U‖ * ‖V‖ * M :=
        mul_le_mul_of_nonneg_left hunit (mul_nonneg hU_pos.le hV_pos.le)
    _ = M * ‖U‖ * ‖V‖ := by ring

private lemma cemInteriorFormL_sub_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ₁ : MemLp σ₁ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hσ₂ : MemLp σ₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : W1p volume Ω 2) :
    cemInteriorFormL hσ₂ u v - cemInteriorFormL hσ₁ u v =
      cemInteriorFormL (hσ₂.sub hσ₁) u v := by
  rw [cemInteriorFormL_apply, cemInteriorFormL_apply, cemInteriorFormL_apply,
    ← integral_sub (integrable_weighted_inner_lp2 hσ₂ _ _)
      (integrable_weighted_inner_lp2 hσ₁ _ _)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)

private lemma cemBilinearFormL_sub_eq {d L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ₁ : MemLp σ₁ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hσ₂ : MemLp σ₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (X Y : CemState Ω L) :
    cemBilinearFormL hd hΩ e z hσ₂ X Y - cemBilinearFormL hd hΩ e z hσ₁ X Y =
      cemInteriorFormL (hσ₂.sub hσ₁) X.fst Y.fst := by
  rw [cemBilinearFormL_eq_interior_add_sum_inner, cemBilinearFormL_eq_interior_add_sum_inner,
    add_sub_add_right_eq_sub, cemInteriorFormL_sub_eq]

private lemma cemSolution_sub_bound {d L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ₁ : MemLp σ₁ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hσ₂ : MemLp σ₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {α : ℝ} (hα : 0 < α)
    (hcoerc₁ : ∀ X : CemState Ω L, α * ‖X‖ * ‖X‖ ≤ cemBilinearFormL hd hΩ e z hσ₁ X X)
    {I : zeroSumSubmodule L} {X₁ X₂ : CemState Ω L}
    (hX₁ : ∀ Y : CemState Ω L, cemBilinearFormL hd hΩ e z hσ₁ X₁ Y = cemCurrentForcingL Ω I Y)
    (hX₂ : ∀ Y : CemState Ω L, cemBilinearFormL hd hΩ e z hσ₂ X₂ Y = cemCurrentForcingL Ω I Y)
    (hX₂_le : ‖X₂‖ ≤ α⁻¹ * ‖I‖) :
    ‖X₁ - X₂‖ ≤ (α ^ 2)⁻¹ *
      (eLpNorm (σ₁ - σ₂) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal *
        ‖I‖ := by
  by_cases hΔ0 : X₁ - X₂ = 0
  · rw [hΔ0, norm_zero]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg α)) ENNReal.toReal_nonneg)
      (norm_nonneg I)
  · have hΔ_pos : 0 < ‖X₁ - X₂‖ := norm_pos_iff.mpr hΔ0
    have hdiff_eq : cemBilinearFormL hd hΩ e z hσ₁ (X₁ - X₂) (X₁ - X₂) =
        cemInteriorFormL (hσ₂.sub hσ₁) X₂.fst (X₁ - X₂).fst := by
      have hv₁ := hX₁ (X₁ - X₂)
      have hv₂ := hX₂ (X₁ - X₂)
      have hlin : cemBilinearFormL hd hΩ e z hσ₁ (X₁ - X₂) (X₁ - X₂) =
          cemBilinearFormL hd hΩ e z hσ₁ X₁ (X₁ - X₂) -
            cemBilinearFormL hd hΩ e z hσ₁ X₂ (X₁ - X₂) := by
        rw [(cemBilinearFormL hd hΩ e z hσ₁).map_sub, sub_apply]
      have hsub := cemBilinearFormL_sub_eq hd hΩ e z hσ₁ hσ₂ X₂ (X₁ - X₂)
      linarith
    have hsym_norm : eLpNorm (σ₂ - σ₁) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
        eLpNorm (σ₁ - σ₂) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      have hneg : σ₂ - σ₁ = -(σ₁ - σ₂) := funext fun x ↦ (neg_sub (σ₁ x) (σ₂ x)).symm
      rw [hneg, eLpNorm_neg]
    have hbound_int : |cemInteriorFormL (hσ₂.sub hσ₁) X₂.fst (X₁ - X₂).fst| ≤
        (eLpNorm (σ₁ - σ₂) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal *
          ‖W1p.gradient X₂.fst‖ * ‖W1p.gradient (X₁ - X₂).fst‖ := by
      rw [cemInteriorFormL_apply]
      exact (abs_weighted_inner_le_eLpNorm_top (hσ₂.sub hσ₁) _ _).trans_eq (by rw [hsym_norm])
    have hg₂ : ‖W1p.gradient X₂.fst‖ ≤ ‖X₂‖ :=
      (W1p.norm_gradient_le X₂.fst).trans (norm_withLp2_fst_le X₂)
    have hgΔ : ‖W1p.gradient (X₁ - X₂).fst‖ ≤ ‖X₁ - X₂‖ :=
      (W1p.norm_gradient_le (X₁ - X₂).fst).trans (norm_withLp2_fst_le (X₁ - X₂))
    have hcoerc_Δ : α * ‖X₁ - X₂‖ * ‖X₁ - X₂‖ ≤
        (eLpNorm (σ₁ - σ₂) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal *
          (α⁻¹ * ‖I‖) * ‖X₁ - X₂‖ := by
      calc α * ‖X₁ - X₂‖ * ‖X₁ - X₂‖
          ≤ cemBilinearFormL hd hΩ e z hσ₁ (X₁ - X₂) (X₁ - X₂) := hcoerc₁ (X₁ - X₂)
        _ ≤ |cemBilinearFormL hd hΩ e z hσ₁ (X₁ - X₂) (X₁ - X₂)| := le_abs_self _
        _ = |cemInteriorFormL (hσ₂.sub hσ₁) X₂.fst (X₁ - X₂).fst| := by rw [hdiff_eq]
        _ ≤ (eLpNorm (σ₁ - σ₂) ⊤ (volume.restrict (Ω : Set _))).toReal *
              ‖W1p.gradient X₂.fst‖ * ‖W1p.gradient (X₁ - X₂).fst‖ := hbound_int
        _ ≤ (eLpNorm (σ₁ - σ₂) ⊤ (volume.restrict (Ω : Set _))).toReal *
              (α⁻¹ * ‖I‖) * ‖X₁ - X₂‖ := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (hg₂.trans hX₂_le) ENNReal.toReal_nonneg)
              hgΔ (norm_nonneg _) (mul_nonneg ENNReal.toReal_nonneg
                (mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg I)))
    have hstep : α * ‖X₁ - X₂‖ ≤
        (eLpNorm (σ₁ - σ₂) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal *
          (α⁻¹ * ‖I‖) := le_of_mul_le_mul_right hcoerc_Δ hΔ_pos
    have hinv := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hα.le)
    rw [inv_mul_cancel_left₀ hα.ne'] at hinv
    refine hinv.trans_eq ?_
    rw [sq, mul_inv_rev]
    ring

/-- **Uniform $L^\infty$-Lipschitz perturbation bound**: on any preconnected bounded Lipschitz
domain `Ω ⊆ ℝ^d` (`0 < d`) with `0 < L`, `0 < σ_∂(e ℓ)`, `0 < z ℓ`, and uniform ellipticity floor
`σ_min > 0`, there exists `C > 0` depending only on `(Ω, e, z, σ_min)` such that for any two
admissible conductivities `σ₁, σ₂ ≥ σ_min` a.e. on `Ω` and every `I ∈ zeroSumSubmodule L`, both
`‖cemSolutionL σ₁ I - cemSolutionL σ₂ I‖` and `‖cemVoltageL σ₁ I - cemVoltageL σ₂ I‖` are bounded by
`C * (eLpNorm (σ₁ - σ₂) ⊤ (volume.restrict Ω)).toReal * ‖I‖`. -/
theorem exists_cem_lipschitz_perturbation {d L : ℕ} [NeZero L] (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {e : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    (he : ∀ ℓ : Fin L, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ))
    {z : Fin L → ℝ} (hz : ∀ ℓ : Fin L, 0 < z ℓ)
    {σ_min : ℝ} (hσ_min : 0 < σ_min) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
      (hσ₁ : IsAdmissibleConductivity (Ω : Set (EuclideanSpace ℝ (Fin d))) σ₁)
      (hσ₂ : IsAdmissibleConductivity (Ω : Set (EuclideanSpace ℝ (Fin d))) σ₂),
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), σ_min ≤ σ₁ x) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), σ_min ≤ σ₂ x) →
      ∀ (I : zeroSumSubmodule L),
      ‖cemSolutionL hd hΩ hconn he hz hσ₁ I - cemSolutionL hd hΩ hconn he hz hσ₂ I‖ ≤
        C * (eLpNorm (σ₁ - σ₂) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal *
          ‖I‖ ∧
      ‖cemVoltageL hd hΩ hconn he hz hσ₁ I - cemVoltageL hd hΩ hconn he hz hσ₂ I‖ ≤
        C * (eLpNorm (σ₁ - σ₂) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal *
          ‖I‖ := by
  obtain ⟨α, hα, hunif⟩ := exists_uniform_cem_coercivity hd hΩ hconn he hz hσ_min
  refine ⟨(α ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hα),
    fun {σ₁ σ₂} hσ₁ hσ₂ hlow₁ hlow₂ I ↦ ?_⟩
  have hsol_le := cemSolution_sub_bound hd hΩ e z hσ₁.memLp_top hσ₂.memLp_top hα
    (hunif hσ₁.memLp_top hlow₁) (cemBilinearFormL_cemSolutionL hd hΩ hconn he hz hσ₁ I)
    (cemBilinearFormL_cemSolutionL hd hΩ hconn he hz hσ₂ I)
    (norm_cemSolutionL_le hd hΩ hconn he hz hσ₂ hα (hunif hσ₂.memLp_top hlow₂) I)
  refine ⟨hsol_le, ?_⟩
  rw [cemVoltageL_apply, cemVoltageL_apply]
  exact (norm_withLp2_snd_le
    (cemSolutionL hd hΩ hconn he hz hσ₁ I - cemSolutionL hd hΩ hconn he hz hσ₂ I)).trans hsol_le

/-- Stacked multi-pattern forward measurement map `F_I(σ) ∈ EuclideanSpace ℝ (Fin K × Fin L)`
evaluating all `L` electrode voltages across a family `I : Fin K → zeroSumSubmodule L` of `K`
injected current patterns. -/
def cemStackedForward {d L K : ℕ} [NeZero L] (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {e : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    (he : ∀ ℓ : Fin L, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ))
    {z : Fin L → ℝ} (hz : ∀ ℓ : Fin L, 0 < z ℓ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : IsAdmissibleConductivity (Ω : Set (EuclideanSpace ℝ (Fin d))) σ)
    (I : Fin K → zeroSumSubmodule L) : EuclideanSpace ℝ (Fin K × Fin L) :=
  WithLp.toLp 2 fun p : Fin K × Fin L ↦
    (cemVoltageL hd hΩ hconn he hz hσ (I p.1) : EuclideanSpace ℝ (Fin L)) p.2

/-- Definitional unfolding of `cemStackedForward`. -/
theorem cemStackedForward_def {d L K : ℕ} [NeZero L] (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {e : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    (he : ∀ ℓ : Fin L, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ))
    {z : Fin L → ℝ} (hz : ∀ ℓ : Fin L, 0 < z ℓ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : IsAdmissibleConductivity (Ω : Set (EuclideanSpace ℝ (Fin d))) σ)
    (I : Fin K → zeroSumSubmodule L) :
    cemStackedForward hd hΩ hconn he hz hσ I =
      WithLp.toLp 2 fun p : Fin K × Fin L ↦
        (cemVoltageL hd hΩ hconn he hz hσ (I p.1) : EuclideanSpace ℝ (Fin L)) p.2 := by rfl

@[simp, grind =] theorem cemStackedForward_apply {d L K : ℕ} [NeZero L] (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {e : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    (he : ∀ ℓ : Fin L, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ))
    {z : Fin L → ℝ} (hz : ∀ ℓ : Fin L, 0 < z ℓ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : IsAdmissibleConductivity (Ω : Set (EuclideanSpace ℝ (Fin d))) σ)
    (I : Fin K → zeroSumSubmodule L) (p : Fin K × Fin L) :
    cemStackedForward hd hΩ hconn he hz hσ I p =
      (cemVoltageL hd hΩ hconn he hz hσ (I p.1) : EuclideanSpace ℝ (Fin L)) p.2 := by rfl

/-- Flattened `K * L`-dimensional stacked multi-pattern forward map into
`EuclideanSpace ℝ (Fin (K * L))` via `finProdFinEquiv`. -/
def cemFlatStackedForward {d L K : ℕ} [NeZero L] (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {e : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    (he : ∀ ℓ : Fin L, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ))
    {z : Fin L → ℝ} (hz : ∀ ℓ : Fin L, 0 < z ℓ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : IsAdmissibleConductivity (Ω : Set (EuclideanSpace ℝ (Fin d))) σ)
    (I : Fin K → zeroSumSubmodule L) : EuclideanSpace ℝ (Fin (K * L)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv
    (cemStackedForward hd hΩ hconn he hz hσ I)

/-- Definitional unfolding of `cemFlatStackedForward`. -/
theorem cemFlatStackedForward_def {d L K : ℕ} [NeZero L] (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {e : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    (he : ∀ ℓ : Fin L, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ))
    {z : Fin L → ℝ} (hz : ∀ ℓ : Fin L, 0 < z ℓ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : IsAdmissibleConductivity (Ω : Set (EuclideanSpace ℝ (Fin d))) σ)
    (I : Fin K → zeroSumSubmodule L) :
    cemFlatStackedForward hd hΩ hconn he hz hσ I =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv
        (cemStackedForward hd hΩ hconn he hz hσ I) := by rfl

@[simp, grind =] theorem cemFlatStackedForward_apply {d L K : ℕ} [NeZero L] (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {e : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    (he : ∀ ℓ : Fin L, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ))
    {z : Fin L → ℝ} (hz : ∀ ℓ : Fin L, 0 < z ℓ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : IsAdmissibleConductivity (Ω : Set (EuclideanSpace ℝ (Fin d))) σ)
    (I : Fin K → zeroSumSubmodule L) (j : Fin (K * L)) :
    cemFlatStackedForward hd hΩ hconn he hz hσ I j =
      (cemVoltageL hd hΩ hconn he hz hσ (I (finProdFinEquiv.symm j).1) :
        EuclideanSpace ℝ (Fin L)) (finProdFinEquiv.symm j).2 := by rfl

/-- `cemFlatStackedForward` preserves the Euclidean `ℓ²` norm of `cemStackedForward`. -/
@[simp, grind =] theorem norm_cemFlatStackedForward {d L K : ℕ} [NeZero L] (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {e : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    (he : ∀ ℓ : Fin L, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ))
    {z : Fin L → ℝ} (hz : ∀ ℓ : Fin L, 0 < z ℓ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : IsAdmissibleConductivity (Ω : Set (EuclideanSpace ℝ (Fin d))) σ)
    (I : Fin K → zeroSumSubmodule L) :
    ‖cemFlatStackedForward hd hΩ hconn he hz hσ I‖ =
      ‖cemStackedForward hd hΩ hconn he hz hσ I‖ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv).norm_map _

/-- Every pattern row of `cemStackedForward` satisfies Kirchhoff voltage grounding
`∑ ℓ, F_I(σ)(k, ℓ) = 0`. -/
theorem kirchhoffSum_cemStackedForward_row {d L K : ℕ} [NeZero L] (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {e : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    (he : ∀ ℓ : Fin L, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ))
    {z : Fin L → ℝ} (hz : ∀ ℓ : Fin L, 0 < z ℓ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : IsAdmissibleConductivity (Ω : Set (EuclideanSpace ℝ (Fin d))) σ)
    (I : Fin K → zeroSumSubmodule L) (k : Fin K) :
    ∑ ℓ : Fin L, cemStackedForward hd hΩ hconn he hz hσ I (k, ℓ) = 0 :=
  (mem_zeroSumSubmodule_iff _).mp (cemVoltageL hd hΩ hconn he hz hσ (I k)).2

/-- Uniform $L^\infty$-Lipschitz stability of `cemStackedForward` across any `K`-pattern frame. -/
theorem exists_cemStackedForward_lipschitz {d L K : ℕ} [NeZero L] (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {e : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    (he : ∀ ℓ : Fin L, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ))
    {z : Fin L → ℝ} (hz : ∀ ℓ : Fin L, 0 < z ℓ)
    {σ_min : ℝ} (hσ_min : 0 < σ_min) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
      (hσ₁ : IsAdmissibleConductivity (Ω : Set (EuclideanSpace ℝ (Fin d))) σ₁)
      (hσ₂ : IsAdmissibleConductivity (Ω : Set (EuclideanSpace ℝ (Fin d))) σ₂),
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), σ_min ≤ σ₁ x) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), σ_min ≤ σ₂ x) →
      ∀ (I : Fin K → zeroSumSubmodule L),
      ‖cemStackedForward hd hΩ hconn he hz hσ₁ I -
          cemStackedForward hd hΩ hconn he hz hσ₂ I‖ ≤
        C * (eLpNorm (σ₁ - σ₂) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal *
          Real.sqrt (∑ k : Fin K, ‖I k‖ ^ 2) := by
  obtain ⟨C, hC, hlip⟩ := exists_cem_lipschitz_perturbation hd hΩ hconn he hz hσ_min
  refine ⟨C, hC, fun {σ₁ σ₂} hσ₁ hσ₂ hlow₁ hlow₂ I ↦ ?_⟩
  refine le_of_sq_le_sq ?_
    (mul_nonneg (mul_nonneg hC.le ENNReal.toReal_nonneg) (Real.sqrt_nonneg _))
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hrow : ∑ ℓ : Fin L,
      ‖(cemStackedForward hd hΩ hconn he hz hσ₁ I -
          cemStackedForward hd hΩ hconn he hz hσ₂ I) (k, ℓ)‖ ^ 2 =
      ‖cemVoltageL hd hΩ hconn he hz hσ₁ (I k) -
        cemVoltageL hd hΩ hconn he hz hσ₂ (I k)‖ ^ 2 := by
    change ∑ ℓ : Fin L, ‖((cemVoltageL hd hΩ hconn he hz hσ₁ (I k) -
      cemVoltageL hd hΩ hconn he hz hσ₂ (I k) : zeroSumSubmodule L) :
      EuclideanSpace ℝ (Fin L)) ℓ‖ ^ 2 = _
    rw [← EuclideanSpace.norm_sq_eq]; rfl
  rw [hrow]
  have hk := (hlip hσ₁ hσ₂ hlow₁ hlow₂ (I k)).2
  exact (pow_le_pow_left₀ (norm_nonneg _) hk 2).trans_eq (mul_pow _ _ 2)

end PerturbationAndForwardMap

/-! ### Section 4: Planar Unit-Disk Witnesses and Hypothesis-Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- Open planar unit disk `B(0, 1) ⊆ ℝ²`. -/
abbrev unitDiskOpens : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩

/-- The planar unit disk `B(0, 1) ⊆ ℝ²` is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_unitDisk :
    IsBoundedLipschitzDomain (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) :=
  (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one one_pos
    0).isBoundedLipschitzDomain

/-- East boundary point `(1, 0)` on the unit circle `∂B(0, 1) ⊆ ℝ²`. -/
def unitDiskEastPt : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- West boundary point `(-1, 0)` on the unit circle `∂B(0, 1) ⊆ ℝ²`. -/
def unitDiskWestPt : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 1

private lemma unitDiskEastPt_mem_frontier :
    unitDiskEastPt ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm]
  exact (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℝ)).1 0

private lemma unitDiskWestPt_mem_frontier :
    unitDiskWestPt ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm,
    unitDiskWestPt, norm_neg]
  exact (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℝ)).1 0

private lemma disjoint_unitDisk_electrode_balls :
    Disjoint (ball unitDiskEastPt (1 / 2)) (ball unitDiskWestPt (1 / 2)) := by
  refine Metric.ball_disjoint_ball ?_
  rw [dist_eq_norm]
  have h2 : unitDiskEastPt - unitDiskWestPt = (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by
    ext i
    fin_cases i
    · simp [unitDiskEastPt, unitDiskWestPt]; norm_num
    · simp [unitDiskEastPt, unitDiskWestPt]
  rw [h2, norm_smul, Real.norm_eq_abs,
    (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℝ)).1 0]
  norm_num

/-- Explicit antipodal `2`-electrode array on `∂B(0, 1) ⊆ ℝ²` with curved boundary arcs
`B((±1, 0), 1/2) ∩ ∂B(0, 1)` and unit contact impedances `z = (1, 1)`. -/
def unitDiskTwoElectrodeArray :
    ElectrodeArray (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) 2 where
  patch ℓ := if ℓ = 0
    then ball unitDiskEastPt (1 / 2) ∩ frontier (ball 0 1)
    else ball unitDiskWestPt (1 / 2) ∩ frontier (ball 0 1)
  impedance _ := 1
  measurableSet_patch ℓ := by
    by_cases h : ℓ = 0 <;> simp only [h, ↓reduceIte] <;>
      exact isOpen_ball.measurableSet.inter isClosed_frontier.measurableSet
  patch_subset_frontier ℓ := by
    by_cases h : ℓ = 0 <;> simp only [h, ↓reduceIte] <;> exact inter_subset_right
  pairwiseDisjoint_patch i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_unitDisk_electrode_balls.mono inter_subset_left inter_subset_left
    · exact disjoint_unitDisk_electrode_balls.symm.mono inter_subset_left inter_subset_left
    · exact absurd rfl hij
  surfaceMeasure_patch_pos ℓ := by
    fin_cases ℓ
    · change 0 < euclideanSurfaceMeasure (ball 0 1)
        (ball unitDiskEastPt (1 / 2) ∩ frontier (ball 0 1))
      rw [euclideanSurfaceMeasure_apply _
          (isOpen_ball.measurableSet.inter isClosed_frontier.measurableSet),
        inter_assoc, inter_self, ← euclideanSurfaceMeasure_apply _ isOpen_ball.measurableSet]
      exact PaperLib.Analysis.Sobolev.euclideanSurfaceMeasure_ball_pos_of_mem_frontier
        isBoundedLipschitzDomain_unitDisk unitDiskEastPt_mem_frontier (by norm_num)
    · change 0 < euclideanSurfaceMeasure (ball 0 1)
        (ball unitDiskWestPt (1 / 2) ∩ frontier (ball 0 1))
      rw [euclideanSurfaceMeasure_apply _
          (isOpen_ball.measurableSet.inter isClosed_frontier.measurableSet),
        inter_assoc, inter_self, ← euclideanSurfaceMeasure_apply _ isOpen_ball.measurableSet]
      exact PaperLib.Analysis.Sobolev.euclideanSurfaceMeasure_ball_pos_of_mem_frontier
        isBoundedLipschitzDomain_unitDisk unitDiskWestPt_mem_frontier (by norm_num)
  impedance_pos _ := one_pos

@[simp, grind =] theorem unitDiskTwoElectrodeArray_patch (ℓ : Fin 2) :
    unitDiskTwoElectrodeArray.patch ℓ =
      if ℓ = 0 then ball unitDiskEastPt (1 / 2) ∩ frontier (ball 0 1)
      else ball unitDiskWestPt (1 / 2) ∩ frontier (ball 0 1) := by rfl

@[simp, grind =] theorem unitDiskTwoElectrodeArray_impedance (ℓ : Fin 2) :
    unitDiskTwoElectrodeArray.impedance ℓ = 1 := by rfl

/-- **Intended-domain witness 1 (homogeneous 2D unit disk)**: on `B(0, 1) ⊆ ℝ²` with
`unitDiskTwoElectrodeArray`, homogeneous conductivity `σ = 1`, and dipolar current
`I = kirchhoffBasisVec 0`, `cemBilinearFormL` is coercive, a unique weak CEM state exists, and the
induced electrode voltage is nonzero with strictly positive dissipated power. -/
private theorem unitDisk_cem_homogeneous_witness :
    IsCoercive (cemBilinearFormL (Ω := unitDiskOpens) zero_lt_two isBoundedLipschitzDomain_unitDisk
        unitDiskTwoElectrodeArray.patch unitDiskTwoElectrodeArray.impedance
        (isAdmissibleConductivity_const _ one_pos).memLp_top) ∧
      (∃! X : CemState unitDiskOpens 2, ∀ Y : CemState unitDiskOpens 2,
        cemBilinearFormL (Ω := unitDiskOpens) zero_lt_two isBoundedLipschitzDomain_unitDisk
          unitDiskTwoElectrodeArray.patch unitDiskTwoElectrodeArray.impedance
          (isAdmissibleConductivity_const _ one_pos).memLp_top X Y =
            cemCurrentForcingL unitDiskOpens (kirchhoffBasisVec (L := 2) 0) Y) ∧
      cemVoltageL (Ω := unitDiskOpens) zero_lt_two isBoundedLipschitzDomain_unitDisk
        (convex_ball 0 1).isPreconnected unitDiskTwoElectrodeArray.surfaceMeasure_patch_pos
        unitDiskTwoElectrodeArray.impedance_pos (isAdmissibleConductivity_const _ one_pos)
        (kirchhoffBasisVec (L := 2) 0) ≠ 0 ∧
      0 < ⟪cemVoltageL (Ω := unitDiskOpens) zero_lt_two isBoundedLipschitzDomain_unitDisk
        (convex_ball 0 1).isPreconnected unitDiskTwoElectrodeArray.surfaceMeasure_patch_pos
        unitDiskTwoElectrodeArray.impedance_pos (isAdmissibleConductivity_const _ one_pos)
        (kirchhoffBasisVec (L := 2) 0), kirchhoffBasisVec (L := 2) 0⟫_ℝ := by
  have hI : kirchhoffBasisVec (L := 2) 0 ≠ 0 := kirchhoffBasisVec_ne_zero 0
  exact ⟨unitDiskTwoElectrodeArray.isCoercive_cemBilinearFormL (Ω := unitDiskOpens) zero_lt_two
      isBoundedLipschitzDomain_unitDisk (convex_ball 0 1).isPreconnected
      (isAdmissibleConductivity_const _ one_pos),
    existsUnique_cem_solution (Ω := unitDiskOpens) zero_lt_two isBoundedLipschitzDomain_unitDisk
      (convex_ball 0 1).isPreconnected unitDiskTwoElectrodeArray.surfaceMeasure_patch_pos
      unitDiskTwoElectrodeArray.impedance_pos (isAdmissibleConductivity_const _ one_pos) _,
    cemVoltageL_ne_zero (Ω := unitDiskOpens) zero_lt_two isBoundedLipschitzDomain_unitDisk
      (convex_ball 0 1).isPreconnected unitDiskTwoElectrodeArray.surfaceMeasure_patch_pos
      unitDiskTwoElectrodeArray.impedance_pos (isAdmissibleConductivity_const _ one_pos) hI,
    inner_cemVoltageL_self_pos (Ω := unitDiskOpens) zero_lt_two isBoundedLipschitzDomain_unitDisk
      (convex_ball 0 1).isPreconnected unitDiskTwoElectrodeArray.surfaceMeasure_patch_pos
      unitDiskTwoElectrodeArray.impedance_pos (isAdmissibleConductivity_const _ one_pos) hI⟩

/-- Admissibility of the smooth exponential conductivity `x ↦ 1 * exp(x₀)` on `B(0, 1) ⊆ ℝ²`. -/
theorem isAdmissibleConductivity_unitDisk_exp :
    IsAdmissibleConductivity (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (1 : ℝ) * Real.exp (x 0)) :=
  isAdmissibleConductivity_mul_exp_of_continuousOn isOpen_ball.measurableSet isBounded_ball
    one_pos (PiLp.continuous_apply 2 _ 0).continuousOn

/-- **Intended-domain witness 2 (inhomogeneous log-conductivity on 2D unit disk)**: on
`B(0, 1) ⊆ ℝ²` with `unitDiskTwoElectrodeArray` and spatially varying smooth conductivity
`σ(x) = 1 * exp(x₀)`, `σ` is admissible, `cemBilinearFormL` and the impedance form are coercive,
and `cemFlatStackedForward` on the Kirchhoff frame `kirchhoffBasisVec` is nonzero. -/
private theorem unitDisk_cem_inhomogeneous_exp_witness :
    IsAdmissibleConductivity (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (1 : ℝ) * Real.exp (x 0)) ∧
      IsCoercive (cemBilinearFormL (Ω := unitDiskOpens) zero_lt_two
        isBoundedLipschitzDomain_unitDisk unitDiskTwoElectrodeArray.patch
        unitDiskTwoElectrodeArray.impedance isAdmissibleConductivity_unitDisk_exp.memLp_top) ∧
      IsCoercive ((innerSL ℝ).bilinearComp
        (cemVoltageL (Ω := unitDiskOpens) zero_lt_two isBoundedLipschitzDomain_unitDisk
          (convex_ball 0 1).isPreconnected unitDiskTwoElectrodeArray.surfaceMeasure_patch_pos
          unitDiskTwoElectrodeArray.impedance_pos isAdmissibleConductivity_unitDisk_exp)
        (ContinuousLinearMap.id ℝ (zeroSumSubmodule 2))) ∧
      cemFlatStackedForward (Ω := unitDiskOpens) zero_lt_two isBoundedLipschitzDomain_unitDisk
        (convex_ball 0 1).isPreconnected unitDiskTwoElectrodeArray.surfaceMeasure_patch_pos
        unitDiskTwoElectrodeArray.impedance_pos isAdmissibleConductivity_unitDisk_exp
        (kirchhoffBasisVec (L := 2)) ≠ 0 := by
  refine ⟨isAdmissibleConductivity_unitDisk_exp,
    unitDiskTwoElectrodeArray.isCoercive_cemBilinearFormL (Ω := unitDiskOpens) zero_lt_two
      isBoundedLipschitzDomain_unitDisk (convex_ball 0 1).isPreconnected
      isAdmissibleConductivity_unitDisk_exp,
    isCoercive_cemVoltageFormL (Ω := unitDiskOpens) zero_lt_two isBoundedLipschitzDomain_unitDisk
      (convex_ball 0 1).isPreconnected unitDiskTwoElectrodeArray.surfaceMeasure_patch_pos
      unitDiskTwoElectrodeArray.impedance_pos isAdmissibleConductivity_unitDisk_exp,
    fun hflat0 ↦ ?_⟩
  have hnorm0 : ‖cemStackedForward (Ω := unitDiskOpens) zero_lt_two
      isBoundedLipschitzDomain_unitDisk (convex_ball 0 1).isPreconnected
      unitDiskTwoElectrodeArray.surfaceMeasure_patch_pos unitDiskTwoElectrodeArray.impedance_pos
      isAdmissibleConductivity_unitDisk_exp (kirchhoffBasisVec (L := 2))‖ = 0 := by
    rw [← norm_cemFlatStackedForward, hflat0, norm_zero]
  have hst0 := norm_eq_zero.mp hnorm0
  have hV_ne : cemVoltageL (Ω := unitDiskOpens) zero_lt_two isBoundedLipschitzDomain_unitDisk
      (convex_ball 0 1).isPreconnected unitDiskTwoElectrodeArray.surfaceMeasure_patch_pos
      unitDiskTwoElectrodeArray.impedance_pos isAdmissibleConductivity_unitDisk_exp
      (kirchhoffBasisVec (L := 2) 0) ≠ 0 :=
    cemVoltageL_ne_zero (Ω := unitDiskOpens) zero_lt_two isBoundedLipschitzDomain_unitDisk
      (convex_ball 0 1).isPreconnected unitDiskTwoElectrodeArray.surfaceMeasure_patch_pos
      unitDiskTwoElectrodeArray.impedance_pos isAdmissibleConductivity_unitDisk_exp
      (kirchhoffBasisVec_ne_zero 0)
  refine hV_ne ?_
  ext ℓ
  have hpt := congrArg (fun F ↦ F ((0 : Fin 1), ℓ)) hst0
  simp only [cemStackedForward_apply, PiLp.zero_apply] at hpt
  simpa using hpt

/-- Every bounded Lipschitz domain `Ω ⊆ ℝ^d` has finite Lebesgue volume. -/
theorem volume_lt_top_of_isBoundedLipschitzDomain {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
  (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top

private lemma integral_eq_zero_of_measure_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : μ = 0) (f : α → ℝ) : ∫ x, f x ∂μ = 0 := by
  subst hμ; exact integral_zero_measure f

/-- **Sharpness counterexample 1 (zero electrode surface measure refutes coercivity)**: on any
nonempty bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), if `σ_∂(e ℓ) = 0` for all `ℓ : Fin L`, then
`cemBilinearFormL` vanishes on `(constW1p 1, 0) ≠ 0` and is **not** coercive on `CemState Ω L`. -/
theorem not_isCoercive_cemBilinearFormL_of_surfaceMeasure_eq_zero {d L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {e : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    (he0 : ∀ ℓ : Fin L, euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (e ℓ) = 0)
    (z : Fin L → ℝ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ¬ IsCoercive (cemBilinearFormL hd hΩ e z hσ) := by
  rintro ⟨C, hC, hcoerc⟩
  have hfin := volume_lt_top_of_isBoundedLipschitzDomain hΩ
  have hvol_pos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    Ω.isOpen.measure_pos volume hne
  let X : CemState Ω L := cemInlLI Ω L (constW1p hfin 1)
  have hX_norm_sq : ‖X‖ ^ 2 = (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal := by
    rw [(cemInlLI Ω L).norm_map, norm_constW1p_sq hfin 1, one_pow, one_mul]
  have hX_pos : 0 < ‖X‖ := by
    have hsq_pos : 0 < ‖X‖ ^ 2 := by
      rw [hX_norm_sq]; exact ENNReal.toReal_pos hvol_pos.ne' hfin.ne
    nlinarith [norm_nonneg X]
  have hB0 : cemBilinearFormL hd hΩ e z hσ X X = 0 := by
    rw [cemBilinearFormL_apply, cemInlLI_fst, gradient_constW1p]
    have hint0 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        σ x * ⟪(0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set _))) x,
          (0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set _))) x⟫_ℝ) = 0 := by
      have hae : (fun x ↦ σ x *
          ⟪(0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set _))) x,
            (0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set _))) x⟫_ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
        rw [hx, Pi.zero_apply, inner_zero_right, mul_zero]
      rw [integral_congr_ae hae, integral_zero]
    rw [hint0, zero_add]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    rw [integral_eq_zero_of_measure_eq_zero (Measure.restrict_eq_zero.mpr (he0 ℓ)), mul_zero]
  have hle := hcoerc X
  rw [hB0] at hle
  exact not_lt_of_ge hle (mul_pos (mul_pos hC hX_pos) hX_pos)

/-- Specialization of `not_isCoercive_cemBilinearFormL_of_surfaceMeasure_eq_zero` to empty
electrodes `e = fun _ ↦ ∅`. -/
theorem not_isCoercive_cemBilinearFormL_empty_electrodes {d L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (z : Fin L → ℝ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ¬ IsCoercive (cemBilinearFormL hd hΩ (fun _ : Fin L ↦ ∅) z hσ) :=
  not_isCoercive_cemBilinearFormL_of_surfaceMeasure_eq_zero hd hΩ hne (fun _ ↦ measure_empty) z hσ

/-- Ungrounded complete-electrode Hilbert state space `H¹(Ω) ⊕₂ ℝ^L` omitting the Kirchhoff
grounding condition `∑ ℓ, V_ℓ = 0`. -/
abbrev UngroundedCemState {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L : ℕ) :=
  WithLp 2 (W1p volume Ω 2 × EuclideanSpace ℝ (Fin L))

/-- Continuous linear electrode gap map on the ungrounded state space `UngroundedCemState Ω L`. -/
def ungroundedCemElectrodeGapL {d L : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (ℓ : Fin L) :
    UngroundedCemState Ω L →L[ℝ]
      Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)) :=
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  (partialBoundaryTraceL hd hΩ (e ℓ)).comp
      (WithLp.fstL 2 ℝ (W1p volume Ω 2) (EuclideanSpace ℝ (Fin L))) -
    (Lp.constL 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))
      ℝ).comp ((EuclideanSpace.proj (𝕜 := ℝ) ℓ).comp
        (WithLp.sndL 2 ℝ (W1p volume Ω 2) (EuclideanSpace ℝ (Fin L))))

/-- Electrode contact-impedance bilinear form on `UngroundedCemState Ω L`. -/
def ungroundedCemContactFormL {d L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ) :
    UngroundedCemState Ω L →L[ℝ] UngroundedCemState Ω L →L[ℝ] ℝ :=
  ∑ ℓ : Fin L, (z ℓ)⁻¹ •
    (innerSL ℝ).bilinearComp (ungroundedCemElectrodeGapL hd hΩ e ℓ)
      (ungroundedCemElectrodeGapL hd hΩ e ℓ)

private lemma ungroundedCemContactFormL_eq_sum_inner {d L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    (X Y : UngroundedCemState Ω L) :
    ungroundedCemContactFormL hd hΩ e z X Y =
      ∑ ℓ : Fin L, (z ℓ)⁻¹ *
        ⟪ungroundedCemElectrodeGapL hd hΩ e ℓ X, ungroundedCemElectrodeGapL hd hΩ e ℓ Y⟫_ℝ := by
  rw [ungroundedCemContactFormL, sum_apply, sum_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ rfl

/-- Complete-electrode symmetric bilinear form on the ungrounded state space
`UngroundedCemState Ω L`. -/
def ungroundedCemBilinearFormL {d L : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    UngroundedCemState Ω L →L[ℝ] UngroundedCemState Ω L →L[ℝ] ℝ :=
  (cemInteriorFormL hσ).bilinearComp
      (WithLp.fstL 2 ℝ (W1p volume Ω 2) (EuclideanSpace ℝ (Fin L)))
      (WithLp.fstL 2 ℝ (W1p volume Ω 2) (EuclideanSpace ℝ (Fin L))) +
    ungroundedCemContactFormL hd hΩ e z

/-- Definitional unfolding of `ungroundedCemBilinearFormL`. -/
theorem ungroundedCemBilinearFormL_def {d L : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (X Y : UngroundedCemState Ω L) :
    ungroundedCemBilinearFormL hd hΩ e z hσ X Y =
      cemInteriorFormL hσ X.fst Y.fst + ungroundedCemContactFormL hd hΩ e z X Y := by rfl

/-- Decomposition of `ungroundedCemBilinearFormL` into `cemInteriorFormL` plus gap inner products.
-/
theorem ungroundedCemBilinearFormL_eq_interior_add_sum_inner {d L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (X Y : UngroundedCemState Ω L) :
    ungroundedCemBilinearFormL hd hΩ e z hσ X Y =
      cemInteriorFormL hσ X.fst Y.fst +
        ∑ ℓ : Fin L, (z ℓ)⁻¹ *
          ⟪ungroundedCemElectrodeGapL hd hΩ e ℓ X, ungroundedCemElectrodeGapL hd hΩ e ℓ Y⟫_ℝ := by
  change cemInteriorFormL hσ X.fst Y.fst + ungroundedCemContactFormL hd hΩ e z X Y = _
  rw [ungroundedCemContactFormL_eq_sum_inner]

private lemma ungroundedCemElectrodeGapL_ae_eq {d L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (ℓ : Fin L) (X : UngroundedCemState Ω L) :
    (ungroundedCemElectrodeGapL hd hΩ e ℓ X : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)]
      fun x ↦ partialBoundaryTraceL hd hΩ (e ℓ) X.fst x - X.snd ℓ := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  let μ_ℓ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)
  have h1 : ungroundedCemElectrodeGapL hd hΩ e ℓ X =
      partialBoundaryTraceL hd hΩ (e ℓ) X.fst - Lp.const 2 μ_ℓ (X.snd ℓ) := by rfl
  rw [h1]
  filter_upwards [Lp.coeFn_sub (partialBoundaryTraceL hd hΩ (e ℓ) X.fst) (Lp.const 2 μ_ℓ (X.snd ℓ)),
    Lp.coeFn_const 2 μ_ℓ (X.snd ℓ)] with x hx1 hx2
  rw [hx1, Pi.sub_apply, hx2, Function.const_apply]

/-- Pointwise integral evaluation of `ungroundedCemBilinearFormL`. -/
theorem ungroundedCemBilinearFormL_apply {d L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (X Y : UngroundedCemState Ω L) :
    ungroundedCemBilinearFormL hd hΩ e z hσ X Y =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        σ x * ⟪W1p.gradient X.fst x, W1p.gradient Y.fst x⟫_ℝ) +
      ∑ ℓ : Fin L, (z ℓ)⁻¹ *
        ∫ x, (partialBoundaryTraceL hd hΩ (e ℓ) X.fst x - X.snd ℓ) *
          (partialBoundaryTraceL hd hΩ (e ℓ) Y.fst x - Y.snd ℓ)
          ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ)) := by
  rw [ungroundedCemBilinearFormL_eq_interior_add_sum_inner, cemInteriorFormL_apply]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun ℓ _ ↦ congrArg ((z ℓ)⁻¹ * ·) ?_)
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [ungroundedCemElectrodeGapL_ae_eq hd hΩ e ℓ X,
    ungroundedCemElectrodeGapL_ae_eq hd hΩ e ℓ Y] with x hx hy
  rw [RCLike.inner_apply, RCLike.conj_to_real, hx, hy, mul_comm]

/-- Symmetry of `ungroundedCemBilinearFormL`. -/
theorem ungroundedCemBilinearFormL_symm {d L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (X Y : UngroundedCemState Ω L) :
    ungroundedCemBilinearFormL hd hΩ e z hσ X Y = ungroundedCemBilinearFormL hd hΩ e z hσ Y X := by
  rw [ungroundedCemBilinearFormL_eq_interior_add_sum_inner,
    ungroundedCemBilinearFormL_eq_interior_add_sum_inner, cemInteriorFormL_symm]
  refine congrArg (cemInteriorFormL hσ Y.fst X.fst + ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
  rw [real_inner_comm]

/-- Uniform reference-potential gauge state `(constW1p c, c • 1_L) ∈ UngroundedCemState Ω L`. -/
def cemGaugeState {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (L : ℕ) (c : ℝ) :
    UngroundedCemState Ω L :=
  WithLp.toLp 2 (constW1p hfin c, c • kirchhoffOnesVec L)

@[simp, grind =] theorem cemGaugeState_fst {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (L : ℕ) (c : ℝ) :
    (cemGaugeState hfin L c).fst = constW1p hfin c := by rfl

@[simp, grind =] theorem cemGaugeState_snd {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (L : ℕ) (c : ℝ) :
    (cemGaugeState hfin L c).snd = c • kirchhoffOnesVec L := by rfl

/-- **Gauge kernel property**: for every scalar `c ∈ ℝ`, `cemGaugeState hfin L c` lies in the
radical of `ungroundedCemBilinearFormL`. -/
theorem ungroundedCemBilinearFormL_cemGaugeState_left {d L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (c : ℝ) (Y : UngroundedCemState Ω L) :
    ungroundedCemBilinearFormL hd hΩ e z hσ
      (cemGaugeState (volume_lt_top_of_isBoundedLipschitzDomain hΩ) L c) Y = 0 := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  let hfin := volume_lt_top_of_isBoundedLipschitzDomain hΩ
  rw [ungroundedCemBilinearFormL_eq_interior_add_sum_inner, cemGaugeState_fst]
  have hint0 : cemInteriorFormL hσ (constW1p hfin c) Y.fst = 0 := by
    rw [cemInteriorFormL_symm, cemInteriorFormL_def, ContinuousLinearMap.bilinearComp_apply,
      W1p.gradientL_apply, W1p.gradientL_apply, gradient_constW1p, map_zero]
  rw [hint0, zero_add]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  have hgap0 : ungroundedCemElectrodeGapL hd hΩ e ℓ (cemGaugeState hfin L c) = 0 := by
    change partialBoundaryTraceL hd hΩ (e ℓ) (constW1p hfin c) -
      Lp.const 2 ((euclideanSurfaceMeasure (Ω : Set _)).restrict (e ℓ))
        ((c • kirchhoffOnesVec L) ℓ) = 0
    rw [sub_eq_zero]
    refine Lp.ext ?_
    have htr := (partialBoundaryTraceL_ae_eq hd hΩ (e ℓ) (constW1p hfin c)).trans
      (ae_restrict_of_ae (frontierTraceEuclidL_constW1p_ae hd hΩ hfin c))
    filter_upwards [htr, Lp.coeFn_const 2
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (e ℓ))
      ((c • kirchhoffOnesVec L) ℓ)] with x hx1 hx2
    rw [hx1, hx2, Function.const_apply, PiLp.smul_apply, kirchhoffOnesVec_apply, smul_eq_mul,
      mul_one]
  rw [hgap0, inner_zero_left, mul_zero]

/-- **Sharpness counterexample 2a (failure of coercivity without voltage grounding)**: on any
nonempty bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), `ungroundedCemBilinearFormL` is **not**
coercive on `UngroundedCemState Ω L`. -/
theorem not_isCoercive_ungroundedCemBilinearFormL {d L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ¬ IsCoercive (ungroundedCemBilinearFormL hd hΩ e z hσ) := by
  rintro ⟨C, hC, hcoerc⟩
  let hfin := volume_lt_top_of_isBoundedLipschitzDomain hΩ
  let Ψ := cemGaugeState hfin L 1
  have hvol_pos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    Ω.isOpen.measure_pos volume hne
  have hΨ_pos : 0 < ‖Ψ‖ := by
    have hfst_sq : ‖Ψ.fst‖ ^ 2 = (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal := by
      rw [cemGaugeState_fst, norm_constW1p_sq hfin 1, one_pow, one_mul]
    have hsq_pos : 0 < ‖Ψ.fst‖ ^ 2 := by
      rw [hfst_sq]; exact ENNReal.toReal_pos hvol_pos.ne' hfin.ne
    have hfst_pos : 0 < ‖Ψ.fst‖ := by nlinarith [norm_nonneg Ψ.fst]
    exact hfst_pos.trans_le (norm_withLp2_fst_le Ψ)
  have hle := hcoerc Ψ
  rw [ungroundedCemBilinearFormL_cemGaugeState_left hd hΩ e z hσ 1 Ψ] at hle
  exact not_lt_of_ge hle (mul_pos (mul_pos hC hΨ_pos) hΨ_pos)

/-- **Sharpness counterexample 2b (failure of uniqueness without voltage grounding)**: on any
nonempty bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), every solution `X` of the ungrounded CEM
variational problem admits a distinct gauge-shifted solution `X + cemGaugeState 1 ≠ X`. -/
theorem not_unique_ungrounded_cem_solution {d L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {I : EuclideanSpace ℝ (Fin L)} {X : UngroundedCemState Ω L}
    (hX : ∀ Y : UngroundedCemState Ω L,
      ungroundedCemBilinearFormL hd hΩ e z hσ X Y = ⟪I, Y.snd⟫_ℝ) :
    ∃ X' : UngroundedCemState Ω L, X' ≠ X ∧ ∀ Y : UngroundedCemState Ω L,
      ungroundedCemBilinearFormL hd hΩ e z hσ X' Y = ⟪I, Y.snd⟫_ℝ := by
  let hfin := volume_lt_top_of_isBoundedLipschitzDomain hΩ
  let Ψ := cemGaugeState hfin L 1
  have hΨ_ne : Ψ ≠ 0 := by
    intro h0
    have hvol_pos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      Ω.isOpen.measure_pos volume hne
    have hsq := norm_constW1p_sq hfin 1
    have hfst0 : constW1p hfin 1 = 0 := by simpa [Ψ] using congrArg WithLp.fst h0
    rw [hfst0, norm_zero, sq, mul_zero, one_pow, one_mul] at hsq
    exact (ENNReal.toReal_pos hvol_pos.ne' hfin.ne).ne hsq
  refine ⟨X + Ψ, fun heq ↦ hΨ_ne (by simpa using sub_eq_zero_of_eq heq), fun Y ↦ ?_⟩
  rw [map_add, add_apply, hX Y, ungroundedCemBilinearFormL_cemGaugeState_left, add_zero]

/-- **Sharpness counterexample 3a (Kirchhoff necessity)**: if the ungrounded CEM variational
problem admits a solution for a current vector `I ∈ ℝ^L`, then `∑ ℓ, I ℓ = 0`. -/
theorem kirchhoffSum_eq_zero_of_ungrounded_cem_solution {d L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {I : EuclideanSpace ℝ (Fin L)} {X : UngroundedCemState Ω L}
    (hX : ∀ Y : UngroundedCemState Ω L,
      ungroundedCemBilinearFormL hd hΩ e z hσ X Y = ⟪I, Y.snd⟫_ℝ) :
    ∑ ℓ : Fin L, I ℓ = 0 := by
  let Ψ := cemGaugeState (volume_lt_top_of_isBoundedLipschitzDomain hΩ) L 1
  have htest := hX Ψ
  rw [ungroundedCemBilinearFormL_symm, ungroundedCemBilinearFormL_cemGaugeState_left,
    cemGaugeState_snd, one_smul, real_inner_comm, ← innerSL_apply_apply, ← kirchhoffSumL_def,
    kirchhoffSumL_apply] at htest
  exact htest.symm

/-- **Sharpness counterexample 3b (nonexistence when Kirchhoff's law fails)**: whenever
`∑ ℓ, I ℓ ≠ 0`, no weak CEM solution exists even in the ungrounded space `H¹(Ω) ⊕₂ ℝ^L`. -/
theorem not_exists_ungrounded_cem_solution_of_sum_ne_zero {d L : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (e : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ) {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {I : EuclideanSpace ℝ (Fin L)} (hI : ∑ ℓ : Fin L, I ℓ ≠ 0) :
    ¬ ∃ X : UngroundedCemState Ω L, ∀ Y : UngroundedCemState Ω L,
      ungroundedCemBilinearFormL hd hΩ e z hσ X Y = ⟪I, Y.snd⟫_ℝ :=
  fun ⟨_, hX⟩ ↦ hI (kirchhoffSum_eq_zero_of_ungrounded_cem_solution hd hΩ e z hσ hX)

end WitnessesAndSharpness

end PaperLib.PDE

end
