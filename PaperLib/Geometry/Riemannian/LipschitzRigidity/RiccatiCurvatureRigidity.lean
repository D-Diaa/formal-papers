/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance

/-!
# Matrix Riccati Rigidity for Bishop–Gromov Equality

Standard Lean axioms proof that on a complete boundaryless smooth Riemannian `n`-manifold `(M, g)`
(`n ≥ 2`) with `Ric_g ≥ (n - 1) g`, radial area density equality `𝒜_p(v, r) = sin(r)^(n - 1)` on
normal balls `(0, r₀)` forces equality in the matrix Riccati trace Cauchy–Schwarz inequality and
hence constant sectional curvature `1` (`HasConstantSectionalCurvature _ 1`).

## Main declarations

* `TauCeti.Manifold.hasConstantSectionalCurvature_one_of_radialAreaDensity_eq_sin_pow`: if
  `Ric_g ≥ (n - 1) g` (`n ≥ 2`) and `radialAreaDensity I M p v r = (Real.sin r)^(n - 1)` holds on
  every small normal ball around `p`, then `M` has constant sectional curvature `1`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace Topology
open scoped Matrix.Norms.Operator

namespace TauCeti.Manifold

private lemma matrix_eq_sum_single {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    M = ∑ i : Fin m, ∑ j : Fin m, M i j • Matrix.single i j (1 : ℝ) := by
  ext i j; simp [Matrix.single, Matrix.sum_apply, ite_and]

private lemma hasDerivWithinAt_matrix {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℝ} {s : Set ℝ}
    {t : ℝ} (h : ∀ i j, HasDerivWithinAt (fun r ↦ A r i j) (B t i j) s t) :
    HasDerivWithinAt A (B t) s t := by
  rw [show A = fun r ↦ ∑ i, ∑ j, A r i j • Matrix.single i j (1 : ℝ) from
      funext fun r ↦ matrix_eq_sum_single _, matrix_eq_sum_single (B t)]
  exact HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦ (h i j).smul_const _

private lemma hasDerivAt_matrix {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun r ↦ A r i j) (B t i j) t) : HasDerivAt A (B t) t := by
  rw [show A = fun r ↦ ∑ i, ∑ j, A r i j • Matrix.single i j (1 : ℝ) from
      funext fun r ↦ matrix_eq_sum_single _, matrix_eq_sum_single (B t)]
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const _

private lemma continuousOn_matrix {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ} {s : Set ℝ}
    (h : ∀ i j, ContinuousOn (fun r ↦ A r i j) s) : ContinuousOn A s :=
  (LinearMap.continuous_of_finiteDimensional (f := ({
    toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      (Fin m → Fin m → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ))).comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ h i j)

private lemma matrix_inv_eq_ringInverse {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    M⁻¹ = Ring.inverse M := by
  by_cases h : IsUnit M.det
  · obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr h
    rw [Ring.inverse_unit]; exact Matrix.inv_eq_right_inv (by exact_mod_cast u.mul_inv)
  · rw [Ring.inverse_non_unit _ (mt (Matrix.isUnit_iff_isUnit_det M).mp h)]
    exact Matrix.nonsing_inv_apply_not_isUnit M h

private lemma matrix_eq_smul_one_of_symm_trace_sq_eq {m : ℕ} (hm : 1 ≤ m)
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᵀ = U)
    (heq : (U * U).trace = (U.trace) ^ 2 / (m : ℝ)) :
    U = (U.trace / (m : ℝ)) • 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let μ : ℝ := U.trace / (m : ℝ)
  have htr : (U * U).trace = ∑ i : Fin m, ∑ j : Fin m, (U i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : U j i = U i j := congrFun (congrFun hU i) j
    rw [hji, sq]
  have h_sum_sq : ∑ i : Fin m, ∑ j : Fin m,
      ((U - μ • 1) i j) ^ 2 = (U * U).trace - (U.trace) ^ 2 / (m : ℝ) := by
    have hsep : ∀ i : Fin m,
        ∑ j : Fin m, ((U - μ • 1) i j) ^ 2 =
          (U i i - μ) ^ 2 + ∑ j ∈ Finset.univ.erase i, (U i j) ^ 2 := fun i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have h1 : (1 : Matrix (Fin m) (Fin m) ℝ) i j = 0 := Matrix.one_apply_ne hji.symm
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1, mul_zero, sub_zero]
    have hdiag_sum : ∑ i : Fin m, (U i i - μ) ^ 2 =
        (∑ i : Fin m, (U i i) ^ 2) - (U.trace) ^ 2 / (m : ℝ) := by
      have h1 : ∑ i : Fin m, (U i i - μ) ^ 2 =
          (∑ i : Fin m, (U i i) ^ 2) - 2 * μ * (∑ i : Fin m, U i i) + (m : ℝ) * μ ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hmul : ∑ x : Fin m, 2 * U x x * μ = 2 * μ * ∑ i : Fin m, U i i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hmul]
      rw [h1]
      change (∑ i : Fin m, (U i i) ^ 2) - 2 * μ * U.trace + (m : ℝ) * μ ^ 2 = _
      dsimp only [μ]
      field_simp [hm_pos.ne']
      ring
    have hoff_sum : ∀ i : Fin m, (U i i) ^ 2 + (∑ j ∈ Finset.univ.erase i, (U i j) ^ 2) =
        ∑ j : Fin m, (U i j) ^ 2 := fun i ↦
      Finset.add_sum_erase Finset.univ (fun j ↦ (U i j) ^ 2) (Finset.mem_univ i)
    simp_rw [hsep, Finset.sum_add_distrib, hdiag_sum, htr]
    have htot : (∑ i : Fin m, (U i i) ^ 2) +
        (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (U i j) ^ 2) =
        ∑ i : Fin m, ∑ j : Fin m, (U i j) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hoff_sum i
    linarith
  rw [heq, sub_self] at h_sum_sq
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ∑ j : Fin m, ((U - μ • 1) i j) ^ 2 = 0 := by
    rw [← Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset (Fin m)))
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg ((U - μ • 1) i j))]
    exact h_sum_sq
  ext i j
  have hij : ((U - μ • 1) i j) ^ 2 = 0 := by
    have hi := hzero i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset (Fin m)))
      (fun j _ ↦ sq_nonneg ((U - μ • 1) i j))] at hi
    exact hi j (Finset.mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij)

private lemma matrix_jacobi_rigidity {m : ℕ} (hm : 1 ≤ m) {T : ℝ}
    (hT : 0 < T) (hTpi : T < Real.pi / 2) {A B R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hAd_o : ∀ t ∈ Set.Ioo 0 T, HasDerivAt A (B t) t)
    (hBd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt B (-(R t * A t)) t)
    (hW : ∀ t ∈ Set.Ioo 0 T, (A t)ᵀ * B t = (B t)ᵀ * A t)
    (hRtr : ∀ t ∈ Set.Ioo 0 T, (m : ℝ) ≤ (R t).trace)
    (hdet : ∀ t ∈ Set.Ioo 0 T, 0 < (A t).det)
    (hdet_eq : ∀ t ∈ Set.Ioo 0 T, (A t).det = (Real.sin t) ^ m) :
    ∀ t ∈ Set.Ioo 0 T, R t = 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let U : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t ↦ B t * (A t)⁻¹
  have hUsymm : ∀ t ∈ Set.Ioo 0 T, (U t)ᵀ = U t := fun t ht ↦ by
    have hinv : A t * (A t)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet t ht).ne')
    have h1 := congrArg (fun M ↦ ((A t)⁻¹)ᵀ * M * (A t)⁻¹) (hW t ht)
    rw [← Matrix.mul_assoc ((A t)⁻¹)ᵀ,
      show ((A t)⁻¹)ᵀ * (A t)ᵀ = 1 by rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one],
      Matrix.one_mul, Matrix.mul_assoc ((A t)⁻¹)ᵀ, Matrix.mul_assoc (B t)ᵀ, hinv,
      Matrix.mul_one] at h1
    rw [Matrix.transpose_mul]; exact h1.symm
  have hUd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt U (-R t - U t * U t) t := fun t ht ↦ by
    obtain ⟨u, hu⟩ :=
      (Matrix.isUnit_iff_isUnit_det (A t)).mpr (isUnit_iff_ne_zero.mpr (hdet t ht).ne')
    have hinv_d : HasDerivAt (fun s ↦ (A s)⁻¹) (-(A t)⁻¹ * B t * (A t)⁻¹) t := by
      simp_rw [matrix_inv_eq_ringInverse]
      refine ((hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt t
        (hAd_o t ht)).congr_deriv ?_
      change -((↑u⁻¹ : Matrix (Fin m) (Fin m) ℝ) * B t * (↑u⁻¹ : Matrix (Fin m) (Fin m) ℝ)) =
        -(Ring.inverse (A t)) * B t * Ring.inverse (A t)
      rw [← hu, Ring.inverse_unit, neg_mul, neg_mul]
    refine ((hBd t ht).mul hinv_d).congr_deriv ?_
    simp only [U, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet t ht).ne'), Matrix.mul_one]; abel
  have hdet_d : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ (A s).det) ((A t).det * (U t).trace) t := fun t ht ↦
    ((Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr (hdet t ht).ne')).comp_hasDerivAt t
      (hAd_o t ht)).congr_deriv (by
        change (A t).det * ((A t)⁻¹ * B t).trace = _
        rw [Matrix.trace_mul_comm (A t)⁻¹ (B t)])
  have hsin_pos : ∀ t ∈ Set.Ioo 0 T, 0 < Real.sin t := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [Real.pi_pos]))
  have hsin_d : ∀ t : ℝ,
      HasDerivAt (fun s ↦ (Real.sin s) ^ m) ((m : ℝ) * (Real.sin t) ^ (m - 1) * Real.cos t) t :=
    fun t ↦ ((Real.hasDerivAt_sin t).pow m).congr_deriv (by ring)
  have hUtr : ∀ t ∈ Set.Ioo 0 T, (U t).trace = (m : ℝ) * (Real.cos t / Real.sin t) := fun t ht ↦ by
    have hnhds : Set.Ioo 0 T ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hev : (fun s ↦ (A s).det) =ᶠ[𝓝 t] fun s ↦ (Real.sin s) ^ m :=
      Filter.mem_of_superset hnhds hdet_eq
    have hd1 := hdet_d t ht
    have hd2 := ((hsin_d t).congr_of_eventuallyEq hev).deriv
    rw [hd1.deriv, hdet_eq t ht] at hd2
    have hsin_pow : (Real.sin t) ^ m = (Real.sin t) ^ (m - 1) * Real.sin t := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have hs_ne : Real.sin t ≠ 0 := (hsin_pos t ht).ne'
    have hs1_ne : (Real.sin t) ^ (m - 1) ≠ 0 := pow_ne_zero _ hs_ne
    rw [hsin_pow] at hd2
    have hcancel : (Real.sin t) ^ (m - 1) * (Real.sin t * (U t).trace) =
        (Real.sin t) ^ (m - 1) * ((m : ℝ) * Real.cos t) := by linarith
    have hcancel' := mul_left_cancel₀ hs1_ne hcancel
    rw [mul_div_assoc', ← hcancel', mul_div_cancel_left₀ _ hs_ne]
  let cotM : ℝ → ℝ := fun t ↦ Real.cos t / Real.sin t
  have hcot_d : ∀ t ∈ Set.Ioo 0 T, HasDerivAt cotM (-(1 + (cotM t) ^ 2)) t := fun t ht ↦ by
    have hs_ne : Real.sin t ≠ 0 := (hsin_pos t ht).ne'
    refine ((Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hs_ne).congr_deriv ?_
    dsimp only [cotM]
    have hsc := Real.sin_sq_add_cos_sq t
    field_simp [hs_ne]
    linarith
  let trCLM : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin m) ℝ ℝ).toContinuousLinearMap
  have hU_eq_cot : ∀ t ∈ Set.Ioo 0 T, U t = cotM t • 1 := fun t ht ↦ by
    have hnhds : Set.Ioo 0 T ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have h1 : HasDerivAt (fun s ↦ trCLM (U s)) (-(R t).trace - (U t * U t).trace) t := by
      refine (trCLM.hasFDerivAt.comp_hasDerivAt t (hUd t ht)).congr_deriv ?_
      change (-R t - U t * U t).trace = _
      simp [Matrix.trace, Matrix.diag, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have h2 : HasDerivAt (fun s ↦ (m : ℝ) * cotM s) (-(m : ℝ) - (m : ℝ) * (cotM t) ^ 2) t :=
      ((hcot_d t ht).const_mul (m : ℝ)).congr_deriv (by ring)
    have h_ev : (fun s ↦ trCLM (U s)) =ᶠ[𝓝 t] fun s ↦ (m : ℝ) * cotM s :=
      Filter.mem_of_superset hnhds hUtr
    have hd_eq := (h1.congr_of_eventuallyEq h_ev.symm).deriv.symm.trans h2.deriv
    have hcs : ((U t).trace) ^ 2 / (m : ℝ) ≤ (U t * U t).trace := by
      have htr : (U t * U t).trace = ∑ i : Fin m, ∑ j : Fin m, (U t i j) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hji : U t j i = U t i j := congrFun (congrFun (hUsymm t ht) i) j
        rw [hji, sq]
      have hdiag : ∑ i : Fin m, (U t i i) ^ 2 ≤ ∑ i : Fin m, ∑ j : Fin m, (U t i j) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun j ↦ (U t i j) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hcs' : (∑ i : Fin m, U t i i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (U t i i) ^ 2 := by
        simpa [Finset.card_univ, Fintype.card_fin] using
          Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin m)))
            (fun _ ↦ (1 : ℝ)) (fun i ↦ U t i i)
      rw [htr, div_le_iff₀ hm_pos, mul_comm]
      exact hcs'.trans (mul_le_mul_of_nonneg_left hdiag hm_pos.le)
    have hR := hRtr t ht
    have hUtr_t := hUtr t ht
    have hsq_eq : (m : ℝ) * (cotM t) ^ 2 = ((U t).trace) ^ 2 / (m : ℝ) := by
      rw [hUtr_t]; dsimp only [cotM]; field_simp [hm_pos.ne']
    have hUU_eq : (U t * U t).trace = ((U t).trace) ^ 2 / (m : ℝ) := by linarith
    have hU_eq := matrix_eq_smul_one_of_symm_trace_sq_eq hm (hUsymm t ht) hUU_eq
    rwa [hUtr_t, mul_div_cancel_left₀ _ hm_pos.ne'] at hU_eq
  intro t ht
  have hnhds : Set.Ioo 0 T ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hev_U : U =ᶠ[𝓝 t] fun s ↦ cotM s • (1 : Matrix (Fin m) (Fin m) ℝ) :=
    Filter.mem_of_superset hnhds hU_eq_cot
  have hd_U1 := hUd t ht
  have hd_U2 : HasDerivAt (fun s ↦ cotM s • (1 : Matrix (Fin m) (Fin m) ℝ))
      ((-(1 + (cotM t) ^ 2)) • (1 : Matrix (Fin m) (Fin m) ℝ)) t :=
    (hcot_d t ht).smul_const (1 : Matrix (Fin m) (Fin m) ℝ)
  have hder_eq := (hd_U1.congr_of_eventuallyEq hev_U.symm).deriv.symm.trans hd_U2.deriv
  rw [hU_eq_cot t ht, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq] at hder_eq
  have hR_eq : -R t - (cotM t) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) =
      (-(1 + (cotM t) ^ 2)) • (1 : Matrix (Fin m) (Fin m) ℝ) := hder_eq
  ext i j
  have hij := congrFun (congrFun hR_eq i) j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hij
  linarith

section CurvatureRigidity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private def tangentCastEquiv' {q₁ q₂ : M} (hq : q₁ = q₂) :
    TangentSpace I q₁ ≃ₗᵢ[ℝ] TangentSpace I q₂ := by
  subst hq; exact LinearIsometryEquiv.refl ℝ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma tangentCastEquiv'_eq {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) :
    tangentCastEquiv' (I := I) hq u = u := by subst hq; rfl

private lemma curveVelocityWithin_riemannianExp_ray' (p : M) (v : TangentSpace I p)
    {r' : ℝ} (hr' : 0 < r') {r : ℝ} (hr : r ∈ Set.Icc 0 r') :
    curveVelocityWithin I (fun x : ℝ ↦ riemannianExp I M p (x • v)) (Set.Icc 0 r') r =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) v := by
  have hexp_univ : expDomain I M p = Set.univ := expDomain_eq_univ_of_completeSpace p
  have hray : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) (fun x : ℝ ↦ x • v) r
      (ContinuousLinearMap.toSpanSingleton ℝ v) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr
      (((hasDerivAt_id r).smul_const v).congr_deriv (one_smul ℝ v)).hasFDerivAt
  have hexp_d : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) :=
    ((contMDiffOn_riemannianExp p).contMDiffAt
      (by rw [hexp_univ]; exact univ_mem)).mdifferentiableAt (by simp)
  have hcomp := hexp_d.hasMFDerivAt.comp r hray
  rw [curveVelocityWithin_apply]
  change (mfderivWithin 𝓘(ℝ, ℝ) I (riemannianExp I M p ∘ fun x : ℝ ↦ x • v) (Set.Icc 0 r') r)
    (1 : TangentSpace 𝓘(ℝ, ℝ) r) = _
  rw [hcomp.hasMFDerivWithinAt.mfderivWithin (uniqueDiffOn_Icc hr' r hr).uniqueMDiffWithinAt]
  change mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
    ((1 : ℝ) • (v : TangentSpace I p)) = _
  rw [one_smul]

private lemma radialAreaDensity_eq_abs_det_frame' {m : ℕ} (hm : m = Module.finrank ℝ E - 1)
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r' r : ℝ} (hr0 : 0 < r) (hrr' : r ≤ r')
    {γ : ℝ → M} (hγ_def : γ = fun s ↦ riemannianExp I M p (s • v))
    (hγ : IsGeodesicCurveOn I γ (Set.Icc 0 r'))
    (bp : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I p)) (hbp_none : bp none = v)
    (bFull : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I (γ 0)))
    (J : Fin m → ∀ s, TangentSpace I (γ s))
    (hJ_def : ∀ j s, J j s =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • bp (some j)))
    (hJ_orth : ∀ j, (frameCoord hγ (hr0.le.trans hrr') bFull (J j) r).ofLp none = 0) :
    radialAreaDensity I M p v r =
      |(Matrix.of fun i j : Fin m ↦
        (frameCoord hγ (hr0.le.trans hrr') bFull (J j) r).ofLp (some i)).det| := by
  subst hγ_def
  have hr'_nn : 0 ≤ r' := hr0.le.trans hrr'
  have hrI : r ∈ Set.Icc 0 r' := ⟨hr0.le, hrr'⟩
  have hexp_univ : expDomain I M p = Set.univ := expDomain_eq_univ_of_completeSpace p
  let T : TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p (r • v)) :=
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)).toLinearMap
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j : Fin m ↦
    (frameCoord hγ hr'_nn bFull (J j) r).ofLp (some i)
  have hTJ : ∀ l : Fin m, T (bp (some l)) = r⁻¹ • J l r := fun l ↦ by
    rw [hJ_def l r]
    change T (bp (some l)) = r⁻¹ • T (r • bp (some l))
    rw [map_smul, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
  have hrv : ⟪T (bp none), T (bp none)⟫_ℝ = 1 := by
    rw [hbp_none]
    exact inner_mfderiv_riemannianExp_unit_radial (by rw [hexp_univ]; exact mem_univ _) hv
  have hgauss : ∀ j : Fin m, ⟪T (bp none), T (bp (some j))⟫_ℝ = 0 := fun j ↦ by
    rw [hbp_none, hTJ j, real_inner_smul_right, hJ_def j r]
    have h0 : ⟪bp none, bp (some j)⟫_ℝ = 0 := bp.orthonormal.2 (Option.some_ne_none j).symm
    rw [hbp_none] at h0
    have ha : ⟪T v, mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
        (r • bp (some j))⟫_ℝ = 0 :=
      inner_mfderiv_riemannianExp_radial_angular (by rw [hexp_univ]; exact mem_univ _) h0
    rw [ha, mul_zero]
  let G : Matrix (Option (Fin m)) (Option (Fin m)) ℝ :=
    Matrix.of fun k l ↦ match k, l with
      | none, none => (1 : ℝ)
      | none, some _ => 0
      | some _, none => 0
      | some i, some j => (r⁻¹ • r⁻¹ • (Aᵀ * A)) i j
  have hG : Matrix.gram ℝ (fun k ↦ T (bp k)) = G := by
    ext k l; simp only [Matrix.gram_apply, G, Matrix.of_apply]
    cases k with
    | none => cases l with
      | none => exact hrv
      | some j => exact hgauss j
    | some i => cases l with
      | none => rw [real_inner_comm]; exact hgauss i
      | some j =>
        rw [hTJ i, hTJ j, real_inner_smul_left, real_inner_smul_right,
          ← inner_frameCoord hγ hr'_nn bFull (J i) (J j) hrI,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_option]
        simp only [hJ_orth i, hJ_orth j, star_trivial, mul_zero, zero_add, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hblock_det : G.det = (r⁻¹ ^ 2) ^ m * A.det ^ 2 := by
    let eOpt : Fin (m + 1) ≃ Option (Fin m) := finSuccEquiv m
    rw [← Matrix.det_reindex_self eOpt.symm G, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eOpt,
      finSuccEquiv_zero, finSuccEquiv_succ, Fin.val_zero, pow_zero, one_mul, G,
      Matrix.of_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
    have hsub : ((Matrix.of fun k l ↦ match k, l with
        | none, none => (1 : ℝ) | none, some _ => 0 | some _, none => 0
        | some i, some j => (r⁻¹ • r⁻¹ • (Aᵀ * A)) i j).submatrix
        (finSuccEquiv m) (finSuccEquiv m)).submatrix Fin.succ Fin.succ =
        (r⁻¹ ^ 2) • (Aᵀ * A) := by
      ext i j; simp [sq, mul_assoc]
    rw [hsub, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose]; ring
  have hsq_T : T.normDet ^ 2 = (Matrix.gram ℝ fun k ↦ T (bp k)).det := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using LinearMap.normDet_sq_eq_det_gram T bp
  have hsq : (radialAreaDensity I M p v r) ^ 2 = (|A.det|) ^ 2 := by
    rw [radialAreaDensity_def, ← hm, mul_pow]
    change (r ^ m) ^ 2 * T.normDet ^ 2 = |A.det| ^ 2
    rw [hsq_T, hG, hblock_det, sq_abs, ← mul_assoc, ← pow_mul, mul_comm m 2, pow_mul, ← mul_pow,
      inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hr0.ne'), one_pow, one_mul]
  exact (sq_eq_sq₀ (radialAreaDensity_nonneg p v hr0.le) (abs_nonneg _)).mp hsq

omit [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma frame_jacobi_det_pos_of_normal {m : ℕ} {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r₀ T : ℝ} (hT : 0 < T) (hTr₀ : T < r₀)
    (hU : IsNormalDomain I M p (Metric.ball 0 r₀))
    {γ : ℝ → M} (hγ_def : γ = fun s ↦ riemannianExp I M p (s • v))
    (hγ : IsGeodesicCurveOn I γ (Set.Icc 0 T))
    (bFull : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I (γ 0)))
    (w : Fin m → TangentSpace I p) (hw_linind : LinearIndependent ℝ w)
    (J : Fin m → ∀ s, TangentSpace I (γ s))
    (hJ_def : ∀ j s, J j s =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • w j))
    (hJ_orth : ∀ j, ∀ r ∈ Set.Icc 0 T, (frameCoord hγ hT.le bFull (J j) r).ofLp none = 0)
    (hAd : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt
        (fun s ↦ Matrix.of fun i j ↦ (frameCoord hγ hT.le bFull (J j) s).ofLp (some i))
        (Matrix.of fun i j ↦ (frameCoord hγ hT.le bFull
          (alongCurveWithin (leviCivitaConnection I M) γ (J j) (Set.Icc 0 T)) t).ofLp (some i))
        (Set.Icc 0 T) t)
    (hA0 : (Matrix.of fun i j ↦ (frameCoord hγ hT.le bFull (J j) 0).ofLp (some i)) = 0)
    (hB0 : (Matrix.of fun i j ↦ (frameCoord hγ hT.le bFull
      (alongCurveWithin (leviCivitaConnection I M) γ (J j) (Set.Icc 0 T)) 0).ofLp (some i)) = 1) :
    ∀ t ∈ Set.Ioc 0 T,
      0 < (Matrix.of fun i j ↦ (frameCoord hγ hT.le bFull (J j) t).ofLp (some i)).det := by
  subst hγ_def
  let A : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s ↦
    Matrix.of fun i j ↦ (frameCoord hγ hT.le bFull (J j) s).ofLp (some i)
  have hAc : ContinuousOn A (Set.Icc 0 T) := fun t ht ↦ (hAd t ht).continuousWithinAt
  have hdet_ne : ∀ t ∈ Set.Ioc 0 T, (A t).det ≠ 0 := fun t ht hdet0 ↦ by
    obtain ⟨c, hc_ne, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hsumJ : ∑ j : Fin m, c j • J j t = 0 := by
      have hcoord0 : ∀ k : Option (Fin m), (frameCoord hγ hT.le bFull
          (fun s ↦ ∑ j : Fin m, c j • J j s) t).ofLp k = 0 := fun k ↦ by
        simp only [frameCoord_apply, inner_sum, real_inner_smul_right]
        cases k with
        | none =>
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have h0 := hJ_orth j t (Set.Ioc_subset_Icc_self ht)
          simp only [frameCoord_apply] at h0; rw [h0, mul_zero]
        | some i =>
          have hci := congrFun hAc i
          simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply] at hci
          simpa only [frameCoord_apply, mul_comm] using hci
      rw [← sum_frameCoord hγ hT.le bFull (fun s ↦ ∑ j : Fin m, c j • J j s)
        (Set.Ioc_subset_Icc_self ht)]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hcoord0 k, zero_smul]
    let w' : Fin m → TangentSpace 𝓘(ℝ, TangentSpace I p) (t • v) := w
    have hlin : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)
        (∑ j : Fin m, (c j * t) • w' j) = 0 := by
      rw [map_sum]; convert hsumJ using 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hJ_def j t, mul_smul, map_smul]; rfl
    have hmem_tv : t • v ∈ Metric.ball (0 : TangentSpace I p) r₀ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le, hv, mul_one]
      exact ht.2.trans_lt hTr₀
    have hker := (injective_iff_map_eq_zero _).mp
      (hU.injective_mfderiv_riemannianExp hmem_tv) _ hlin
    exact hc_ne (funext fun j ↦ (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hw_linind
      (fun j ↦ c j * t) hker j)).resolve_right ht.1.ne')
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • A t) (𝓝[>] 0) (𝓝 (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp (hAd 0 (left_mem_Icc.mpr hT.le))).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) fun x hx ↦
        ⟨Ioo_subset_Icc_self hx, hx.1.ne'⟩))
    rw [hB0] at h1
    refine h1.congr fun t ↦ ?_
    ext i j
    simp only [slope_def_module, sub_zero, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, A, Matrix.of_apply]
    have h0 : (frameCoord hγ hT.le bFull (J j) 0).ofLp (some i) = 0 := by
      have := congrFun (congrFun hA0 i) j
      simpa [Matrix.of_apply] using this
    rw [h0, sub_zero]
  have h1 : Tendsto (fun t : ℝ ↦ (t⁻¹ • A t).det) (𝓝[>] 0) (𝓝 1) := by
    rw [← Matrix.det_one (n := Fin m) (R := ℝ)]
    exact (Matrix.differentiable_det.continuous.tendsto 1).comp hslope
  obtain ⟨ε, hεpos, hεI⟩ := ((h1.eventually (Ioi_mem_nhds zero_lt_one)).and
    (Ioc_mem_nhdsGT hT)).exists
  have hAε : 0 < (A ε).det := by
    change 0 < (ε⁻¹ • A ε).det at hεpos; rw [Matrix.det_smul, Fintype.card_fin] at hεpos
    exact pos_of_mul_pos_right hεpos (pow_nonneg (inv_nonneg.mpr hεI.1.le) m)
  intro t ht; by_contra hle; push Not at hle
  have hu : uIcc t ε ⊆ Set.Ioc 0 T := fun x hx ↦
    ⟨(lt_min ht.1 hεI.1).trans_le hx.1, hx.2.trans (max_le ht.2 hεI.2)⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc
    (Matrix.differentiable_det.continuous.comp_continuousOn
      (hAc.mono (hu.trans Ioc_subset_Icc_self)))
    (Icc_subset_uIcc ⟨(lt_of_le_of_ne hle (hdet_ne t ht)).le, hAε.le⟩)
  exact hdet_ne c (hu hc) hc0

omit [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma ricci_trace_le_frameCurvMat_trace' {m : ℕ} (hm : m = Module.finrank ℝ E - 1)
    (hdim : 2 ≤ Module.finrank ℝ E) {r' r : ℝ} (hr' : 0 < r') (hr : r ∈ Set.Icc 0 r')
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Set.Icc 0 r'))
    (bFull : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I (γ 0)))
    (hb_none : bFull none = curveVelocityWithin I γ (Set.Icc 0 r') 0) :
    (m : ℝ) ≤
      (Matrix.of fun i j : Fin m ↦
        frameCurvMat hγ hr'.le bFull r (some i) (some j)).trace := by
  let b_r := bFull.map (geodesicParallelEquiv hγ hr'.le hr)
  have hbr_none : b_r none = curveVelocityWithin I γ (Set.Icc 0 r') r := by
    simp only [b_r, OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, hb_none]
    exact geodesicParallelSection_curveVelocityWithin hγ hr'.le hr
  have htr : (Matrix.of fun i j : Fin m ↦
      frameCurvMat hγ hr'.le bFull r (some i) (some j)).trace =
      (leviCivitaConnection I M).ricciTensor (γ r) (curveVelocityWithin I γ (Set.Icc 0 r') r)
        (curveVelocityWithin I γ (Set.Icc 0 r') r) := by
    rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner (γ r) b_r _ _, Fintype.sum_option,
      hbr_none, (leviCivitaConnection I M).curvatureTensor_self, LinearMap.zero_apply,
      inner_zero_right, zero_add, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag, Matrix.of_apply, frameCurvMat_apply, b_r, OrthonormalBasis.map_apply,
      geodesicParallelEquiv_apply]
    exact real_inner_comm _ _
  rw [htr]
  have hvel_norm : ‖curveVelocityWithin I γ (Set.Icc 0 r') r‖ = 1 := by
    rw [← hbr_none]; exact b_r.orthonormal.1 none
  have hric_r := hRic (γ r) (curveVelocityWithin I γ (Set.Icc 0 r') r)
  rw [hvel_norm, one_pow, mul_one,
    show ((Module.finrank ℝ E : ℝ) - 1) = (m : ℝ) by
      rw [hm, Nat.cast_sub (by omega), Nat.cast_one]] at hric_r
  exact hric_r

private lemma curvatureTensor_inner_eq_one_of_orthonormal
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (hArea : ∀ (p : M) {r₀ : ℝ}, 0 < r₀ → r₀ ≤ min 1 (Real.pi / 2) →
      IsNormalDomain I M p (Metric.ball 0 r₀) →
      ∀ {v : TangentSpace I p}, ‖v‖ = 1 → ∀ r ∈ Set.Ioo 0 r₀,
      radialAreaDensity I M p v r = (Real.sin r) ^ (Module.finrank ℝ E - 1))
    (p : M) (u v : TangentSpace I p) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    ⟪(leviCivitaConnection I M).curvatureTensor p u v v, u⟫_ℝ = 1 := by
  obtain ⟨r₀_raw, hr₀_pos, hU_raw⟩ := exists_isNormalDomain_ball (I := I) p
  let r₀ : ℝ := min r₀_raw (min 1 (Real.pi / 2))
  have hr₀ : 0 < r₀ := lt_min hr₀_pos (lt_min one_pos (by positivity))
  have hU : IsNormalDomain I M p (Metric.ball 0 r₀) :=
    hU_raw.ball (Metric.ball_subset_ball (min_le_left _ _)) hr₀
  let T : ℝ := r₀ / 2
  have hT : 0 < T := half_pos hr₀
  have hTr₀ : T < r₀ := half_lt_self hr₀
  have hTpi : T < Real.pi / 2 := hTr₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hexp_univ : expDomain I M p = Set.univ := expDomain_eq_univ_of_completeSpace p
  have hgeo_univ : geodesicInterval I M p v = Set.univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hexp_univ, preimage_univ]
  let m : ℕ := Module.finrank ℝ E - 1; have hm : 1 ≤ m := by omega
  let γ : ℝ → M := fun r ↦ riemannianExp I M p (r • v)
  have hγ : IsGeodesicCurveOn I γ (Set.Icc 0 T) :=
    ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
      (fun r _ ↦ riemannianExp_smul p v r)).mono (uniqueDiffOn_Icc hT)
      (by rw [hgeo_univ]; exact subset_univ _)
  have hγ0 : γ 0 = p := by simp [γ]
  let e0 : TangentSpace I (γ 0) ≃ₗᵢ[ℝ] TangentSpace I p := tangentCastEquiv' hγ0
  let v₀ : TangentSpace I (γ 0) := curveVelocityWithin I γ (Set.Icc 0 T) 0
  have hv₀_eq : e0 v₀ = v := by
    have hv0' : v₀ = mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v) v :=
      curveVelocityWithin_riemannianExp_ray' p v hT (left_mem_Icc.mpr hT.le)
    rw [tangentCastEquiv'_eq hγ0 v₀, hv0', zero_smul]
    exact congrArg (fun S ↦ S v) (mfderiv_riemannianExp_zero (I := I) (M := M) (p := p))
  have hv₀_norm : ‖v₀‖ = 1 := by rw [← e0.norm_map, hv₀_eq, hv]
  let u₀ : TangentSpace I (γ 0) := e0.symm u
  have hu₀_eq : e0 u₀ = u := e0.apply_symm_apply u
  have hu₀_mem : u₀ ∈ (Submodule.span ℝ {v₀})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← e0.inner_map_map, hu₀_eq, hv₀_eq,
      real_inner_comm]
    exact huv
  have hu₀_norm : ‖(⟨u₀, hu₀_mem⟩ : (Submodule.span ℝ {v₀})ᗮ)‖ = 1 := by
    change ‖u₀‖ = 1
    rw [← e0.norm_map, hu₀_eq, hu]
  have hfin_orth : Module.finrank ℝ (Submodule.span ℝ {v₀})ᗮ = m := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v₀})
    have h2 : Module.finrank ℝ (Submodule.span ℝ {v₀}) = 1 :=
      finrank_span_singleton (fun h ↦ by rw [h, norm_zero] at hv₀_norm; norm_num at hv₀_norm)
    have h3 := TauCeti.finrank_tangentSpace (I := I) (γ 0); omega
  let i0 : Fin m := ⟨0, by omega⟩
  have h_on_single : Orthonormal ℝ (({i0} : Set (Fin m)).domRestrict
      (fun _ ↦ (⟨u₀, hu₀_mem⟩ : (Submodule.span ℝ {v₀})ᗮ))) :=
    ⟨fun _ ↦ hu₀_norm, fun {a b} hab ↦ absurd (Subtype.ext (a.2.trans b.2.symm)) hab⟩
  obtain ⟨bOrth, hbOrth0⟩ := h_on_single.exists_orthonormalBasis_extension_of_card_eq
    (by rw [hfin_orth, Fintype.card_fin])
  have hb0_val : (bOrth i0 : TangentSpace I (γ 0)) = u₀ :=
    congrArg Subtype.val (hbOrth0 i0 rfl)
  let e_vec : Option (Fin m) → TangentSpace I (γ 0) := Option.elim' v₀ (fun i ↦ (bOrth i).1)
  have horth_e : Orthonormal ℝ e_vec := ⟨fun k ↦ by
    cases k with | none => exact hv₀_norm | some i => exact bOrth.orthonormal.1 i,
    fun k l hkl ↦ by
      cases k with
      | none => cases l with
        | none => exact absurd rfl hkl
        | some j => exact (bOrth j).2 v₀ (Submodule.mem_span_singleton_self v₀)
      | some i => cases l with
        | none => rw [real_inner_comm]; exact (bOrth i).2 v₀ (Submodule.mem_span_singleton_self v₀)
        | some j => exact bOrth.orthonormal.2 (fun h ↦ hkl (congrArg some h))⟩
  let bFull_raw := basisOfLinearIndependentOfCardEqFinrank horth_e.linearIndependent (by
    rw [Fintype.card_option, Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I) (γ 0)]; omega)
  let bFull : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I (γ 0)) :=
    bFull_raw.toOrthonormalBasis
      (by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact horth_e)
  have hbFull_eq : ∀ k, bFull k = e_vec k := fun k ↦ by
    rw [show bFull k = bFull_raw k from congrFun (Basis.coe_toOrthonormalBasis _ _) k]
    simp [bFull_raw]
  let w : Fin m → TangentSpace I p := fun j ↦ e0 (bOrth j).1
  have hvw : ∀ j, ⟪v, w j⟫_ℝ = 0 := fun j ↦ by
    rw [← hv₀_eq, e0.inner_map_map]; exact (bOrth j).2 v₀ (Submodule.mem_span_singleton_self v₀)
  let J : Fin m → ∀ r, TangentSpace I (γ r) := fun j r ↦
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) (r • w j)
  have hJ_univ : ∀ j, IsJacobiFieldOn I γ (J j) Set.univ := fun j ↦ by
    have h := isJacobiFieldOn_mfderiv_riemannianExp_bishop_gromov_polar (I := I) p v (w j)
    rwa [hgeo_univ] at h
  have hJ : ∀ j, IsJacobiFieldOn I γ (J j) (Set.Icc 0 T) := fun j ↦
    (hJ_univ j).mono (uniqueDiffOn_Icc hT) (subset_univ _)
  have hJ_inf : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (J j r)) (Set.Icc 0 T) := fun j ↦
    (((by rw [← contMDiffOn_univ, ← hexp_univ]; exact contMDiffOn_riemannianExp p :
      ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)).contMDiff_tangentMap
      (m := ∞) (by simp)).comp (contMDiff_mk_smul_normed v (w j))).contMDiffOn
  have hJ_orth : ∀ j, ∀ r ∈ Set.Icc 0 T, (frameCoord hγ hT.le bFull (J j) r).ofLp none = 0 :=
    fun j r hr ↦ by
      simp only [frameCoord_apply, hbFull_eq none, e_vec, Option.elim'_none]
      rw [geodesicParallelSection_curveVelocityWithin hγ hT.le hr,
        curveVelocityWithin_riemannianExp_ray' p v hT hr]
      exact inner_mfderiv_riemannianExp_radial_angular (by rw [hexp_univ]; exact mem_univ _) (hvw j)
  have hJ0 : ∀ j, J j 0 = 0 := fun j ↦ by
    let S := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v)
    exact (map_smul S (0 : ℝ) (w j : TangentSpace 𝓘(ℝ, TangentSpace I p) ((0 : ℝ) • v))).trans
      (zero_smul ℝ _)
  let A : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r ↦
    Matrix.of fun i j ↦ (frameCoord hγ hT.le bFull (J j) r).ofLp (some i)
  let B : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r ↦ Matrix.of fun i j ↦
    (frameCoord hγ hT.le bFull
      (alongCurveWithin (leviCivitaConnection I M) γ (J j) (Set.Icc 0 T)) r).ofLp (some i)
  let R : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r ↦
    Matrix.of fun i j ↦ frameCurvMat hγ hT.le bFull r (some i) (some j)
  have hA0 : A 0 = 0 := by ext i j; simp [A, frameCoord_apply, hJ0 j]
  have hB0 : B 0 = 1 := by
    ext i j; simp only [B, Matrix.of_apply, frameCoord_apply, geodesicParallelSection_apply_left]
    have hDJ0 :
        alongCurveWithin (leviCivitaConnection I M) γ (J j) (Set.Icc 0 T) 0 = (bOrth j).1 := by
      have h1 : alongCurveWithin (leviCivitaConnection I M) γ (J j) (Set.Icc 0 T) 0 = w j := by
        rw [(hJ_univ j).alongCurveWithin_subset
          (uniqueDiffOn_Icc hT 0 (left_mem_Icc.mpr hT.le)) (subset_univ _)
          (left_mem_Icc.mpr hT.le), ← hgeo_univ]
        exact alongCurveWithin_mfderiv_riemannianExp_zero_bishop_gromov_polar p v (w j)
      exact h1.trans (tangentCastEquiv'_eq hγ0 (bOrth j).1)
    rw [hDJ0, hbFull_eq (some i)]; simp only [e_vec, Option.elim'_some]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq,
        show ‖(bOrth i : TangentSpace I (γ 0))‖ = 1 from bOrth.orthonormal.1 i, one_pow]
    · rw [Matrix.one_apply_ne hij]; exact bOrth.orthonormal.2 hij
  have hAd_all : ∀ r ∈ Set.Icc 0 T, HasDerivWithinAt A (B r) (Set.Icc 0 T) r := fun r hr ↦
    hasDerivWithinAt_matrix (A := A) (B := B) fun i j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (some i)).hasFDerivAt.comp_hasDerivWithinAt r
        (hasDerivWithinAt_frameCoord hT hγ bFull ((hJ_inf j).of_le (by simp)) hr)
  have hAd_o : ∀ r ∈ Set.Ioo 0 T, HasDerivAt A (B r) r := fun r hr ↦
    (hAd_all r (Set.Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hBd_all : ∀ r ∈ Set.Ioo 0 T, HasDerivAt B (-(R r * A r)) r := fun r hr ↦
    hasDerivAt_matrix (A := B) (B := fun s ↦ -(R s * A s)) fun i j ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (some i)).hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_frameCoord_jacobi hT (hJ j) bFull hr)).congr_deriv (by
          change -(euclideanMatCLM (frameCurvMat hγ hT.le bFull r)
            (frameCoord hγ hT.le bFull (J j) r)).ofLp (some i) = _
          rw [euclideanMatCLM_apply, Fintype.sum_option, hJ_orth j r (Set.Ioo_subset_Icc_self hr),
            mul_zero, zero_add]
          simp only [Matrix.neg_apply, Matrix.mul_apply, R, A, Matrix.of_apply])
  have hBc : ContinuousOn B (Set.Icc 0 T) := continuousOn_matrix fun i j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (some i)).continuous.comp_continuousOn
      (continuousOn_frameCoord hγ hT.le bFull (hJ j).contMDiffOn_alongCurveWithin)
  let matTrCLM : Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    ({ toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
       map_smul' := fun c M ↦ Matrix.transpose_smul c M } :
      Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ).toContinuousLinearMap
  have hW : ∀ r ∈ Set.Ioo 0 T, (A r)ᵀ * B r = (B r)ᵀ * A r := fun r hr ↦ by
    let W : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s ↦ (A s)ᵀ * B s - (B s)ᵀ * A s
    have hdiff : ∀ x ∈ Set.Ioo 0 T, HasDerivAt W 0 x := fun x hx ↦ by
      have hAx := hAd_o x hx
      have hBx := hBd_all x hx
      refine (((matTrCLM.hasFDerivAt.comp_hasDerivAt x hAx).mul hBx).sub
        ((matTrCLM.hasFDerivAt.comp_hasDerivAt x hBx).mul hAx)).congr_deriv ?_
      have hRT : (R x)ᵀ = R x := by
        ext i j; simp only [Matrix.transpose_apply, R, Matrix.of_apply]
        exact congrFun (congrFun (frameCurvMat_transpose hγ hT.le bFull (t := x)) i) j
      change (B x)ᵀ * B x + (A x)ᵀ * (-(R x * A x)) -
        ((-(R x * A x))ᵀ * A x + (B x)ᵀ * B x) = 0
      rw [Matrix.transpose_neg, Matrix.transpose_mul, hRT, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc]; abel
    have hcont : ContinuousOn W (Set.Icc 0 T) := by
      have hAc : ContinuousOn A (Set.Icc 0 T) := fun x hx ↦ (hAd_all x hx).continuousWithinAt
      exact ((matTrCLM.continuous.comp_continuousOn hAc).mul hBc).sub
        ((matTrCLM.continuous.comp_continuousOn hBc).mul hAc)
    have hW0 : W 0 = 0 := by simp [W, hA0]
    have hWeq : ∀ ε ∈ Set.Ioo 0 r, W r = W ε := fun ε hε ↦
      constant_of_has_deriv_right_zero (hcont.mono (Set.Icc_subset_Icc hε.1.le hr.2.le))
        (fun x hx ↦ (hdiff x ⟨hε.1.trans_le hx.1, lt_trans hx.2 hr.2⟩).hasDerivWithinAt)
        r (right_mem_Icc.mpr hε.2.le)
    have htend0 : Tendsto W (𝓝[>] 0) (𝓝 0) := by
      simpa [hW0] using (hcont 0 (left_mem_Icc.mpr hT.le)).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self))
    have htendr : Tendsto W (𝓝[>] 0) (𝓝 (W r)) :=
      (tendsto_const_nhds (x := W r)).congr' <|
        Filter.mem_of_superset (Ioo_mem_nhdsGT hr.1) fun ε hε ↦ hWeq ε hε
    exact sub_eq_zero.mp (tendsto_nhds_unique htendr htend0)
  have hdet_pos : ∀ t ∈ Set.Ioc 0 T, 0 < (A t).det :=
    frame_jacobi_det_pos_of_normal hv hT hTr₀ hU rfl hγ bFull w
      ((horth_e.linearIndependent.comp some (Option.some_injective (Fin m))).map' e0.toLinearMap
        (LinearMap.ker_eq_bot.mpr e0.injective))
      J (fun _ _ ↦ rfl) hJ_orth hAd_all hA0 hB0
  have hdet_eq : ∀ t ∈ Set.Ioo 0 T, (A t).det = (Real.sin t) ^ m := fun t ht ↦ by
    have harea := radialAreaDensity_eq_abs_det_frame' rfl hv ht.1 ht.2.le rfl hγ (bFull.map e0)
      (by simp [hbFull_eq none, e_vec, hv₀_eq]) bFull J
      (fun j s ↦ by simp [J, w, hbFull_eq (some j), e_vec])
      (fun j ↦ hJ_orth j t (Set.Ioo_subset_Icc_self ht))
    rw [← abs_of_pos (hdet_pos t (Set.Ioo_subset_Ioc_self ht)), ← harea]
    exact hArea p hr₀ (min_le_right _ _) hU hv t ⟨ht.1, ht.2.trans hTr₀⟩
  have hRtr : ∀ t ∈ Set.Ioo 0 T, (m : ℝ) ≤ (R t).trace := fun t ht ↦
    ricci_trace_le_frameCurvMat_trace' rfl hdim hT (Set.Ioo_subset_Icc_self ht) hRic hγ bFull
      (hbFull_eq none)
  have hR_one : ∀ t ∈ Set.Ioo 0 T, R t = 1 :=
    matrix_jacobi_rigidity hm hT hTpi hAd_o hBd_all hW hRtr
      (fun t ht ↦ hdet_pos t (Set.Ioo_subset_Ioc_self ht)) hdet_eq
  have hR_cont : ContinuousOn (fun r ↦ R r i0 i0) (Set.Icc 0 T) := fun t ht ↦ by
    have hc := continuousOn_frameCurvMat hγ hT.le bFull t ht
    exact ((continuous_apply (some i0)).comp (continuous_apply (some i0))).continuousWithinAt.comp
      hc (mapsTo_univ _ _)
  have hR_0 : R 0 i0 i0 = 1 := by
    have htend : Tendsto (fun t ↦ R t i0 i0) (𝓝[>] 0) (𝓝 (R 0 i0 i0)) :=
      (hR_cont 0 (left_mem_Icc.mpr hT.le)).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self))
    have htend1 : Tendsto (fun t ↦ R t i0 i0) (𝓝[>] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) fun t ht ↦ by
        have h1 := congrFun (congrFun (hR_one t ht) i0) i0
        simpa [Matrix.one_apply_eq] using h1.symm)
    exact tendsto_nhds_unique htend htend1
  have hR_0_eval : R 0 i0 i0 =
      ⟪(leviCivitaConnection I M).curvatureTensor p u v v, u⟫_ℝ := by
    dsimp only [R, frameCurvMat_apply]
    simp only [Matrix.of_apply, geodesicParallelSection_apply_left, hbFull_eq (some i0),
      e_vec, Option.elim'_some, hb0_val]
    have hvel0 : curveVelocityWithin I γ (Set.Icc 0 T) 0 = v₀ := rfl
    rw [hvel0]
    have aux : ∀ {q : M} (hq : q = p) (x y : TangentSpace I q),
        ⟪(leviCivitaConnection I M).curvatureTensor q x y y, x⟫_ℝ =
          ⟪(leviCivitaConnection I M).curvatureTensor p (tangentCastEquiv' hq x)
            (tangentCastEquiv' hq y) (tangentCastEquiv' hq y),
            tangentCastEquiv' hq x⟫_ℝ := by
      rintro q rfl x y; rfl
    rw [aux hγ0 u₀ v₀, hu₀_eq, hv₀_eq]
  rw [← hR_0_eval, hR_0]

/-- If `Ric ≥ (n - 1) g` (`n ≥ 2`) and the radial area density satisfies
`radialAreaDensity I M p v r = (Real.sin r)^(n - 1)` on every small normal ball around `p`, then
`(M, g)` has constant sectional curvature `1` everywhere. -/
theorem hasConstantSectionalCurvature_one_of_radialAreaDensity_eq_sin_pow
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (hArea : ∀ (p : M) {r₀ : ℝ}, 0 < r₀ → r₀ ≤ min 1 (Real.pi / 2) →
      IsNormalDomain I M p (Metric.ball 0 r₀) →
      ∀ {v : TangentSpace I p}, ‖v‖ = 1 → ∀ r ∈ Set.Ioo 0 r₀,
      radialAreaDensity I M p v r = (Real.sin r) ^ (Module.finrank ℝ E - 1)) :
    (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 1 := by
  rw [(leviCivitaConnection I M).hasConstantSectionalCurvature_iff]
  intro p
  rw [(leviCivitaConnection I M).hasSectionalCurvatureAt_iff]
  intro u v huv
  have hu_ne : u ≠ 0 := huv.ne_zero (0 : Fin 2)
  let e₁ : TangentSpace I p := ‖u‖⁻¹ • u
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  let a : ℝ := -⟪e₁, v⟫_ℝ
  let w : TangentSpace I p := v + a • e₁
  have hw_orth : ⟪e₁, w⟫_ℝ = 0 := by
    dsimp only [w, a]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one]
    ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hdep : v = (-a) • e₁ := by
      have h1 := eq_neg_of_add_eq_zero_left hw0
      rwa [neg_smul]
    have hli : LinearIndependent ℝ ![e₁, v] := by
      rw [show ![e₁, v] = ![‖u‖⁻¹ • u, v] from rfl]
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc0 := (Fintype.linearIndependent_iff.mp huv) ![c 0 * ‖u‖⁻¹, c 1] (by
        have hc' := hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul] at hc' ⊢
        exact hc')
      intro i; fin_cases i
      · exact (mul_eq_zero.mp (hc0 0)).resolve_right (inv_ne_zero (norm_ne_zero_iff.mpr hu_ne))
      · exact hc0 1
    have hlin := (Fintype.linearIndependent_iff.mp hli) ![a, 1] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hdep, smul_smul,
        one_mul, ← add_smul, add_neg_cancel, zero_smul]) 1
    simp at hlin
  let e₂ : TangentSpace I p := ‖w‖⁻¹ • w
  have he₂ : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
    rw [real_inner_smul_right, hw_orth, mul_zero]
  have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := (real_inner_comm e₁ e₂).trans he₁₂
  have horth : Orthonormal ℝ ![e₁, e₂] := by
    rw [orthonormal_iff_ite]
    intro i j; fin_cases i <;> fin_cases j <;> simp [he₁, he₂, he₁₂, he₂₁]
  have hcurv := curvatureTensor_inner_eq_one_of_orthonormal hdim hRic hArea p e₁ e₂ he₁ he₂ he₁₂
  have hsec_e : (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p e₁ e₂ = 1 := by
    rw [(leviCivitaConnection I M).sectionalCurvature_eq_of_orthonormal _ p e₁ e₂ horth]
    exact hcurv
  have hsec_eq : (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p u v =
      (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p e₁ e₂ := by
    rw [← (leviCivitaConnection I M).sectionalCurvature_smul_smul _ p u v ‖u‖⁻¹ 1
        (inv_ne_zero (norm_ne_zero_iff.mpr hu_ne)) one_ne_zero, one_smul]
    change (leviCivitaConnection I M).sectionalCurvature _ p e₁ v = _
    rw [← (leviCivitaConnection I M).sectionalCurvature_add_smul_right _ p e₁ v a]
    change (leviCivitaConnection I M).sectionalCurvature _ p e₁ w = _
    rw [← (leviCivitaConnection I M).sectionalCurvature_smul_smul _ p e₁ w 1 ‖w‖⁻¹
        one_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw_ne)), one_smul]
  rw [hsec_eq, hsec_e]

end CurvatureRigidity

end TauCeti.Manifold
