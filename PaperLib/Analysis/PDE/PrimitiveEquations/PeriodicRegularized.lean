/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicConvection

import PaperLib.Analysis.ODE.GronwallToolbox.ContinuousIntegral
import TauCeti.Analysis.PDE.Parabolic.Existence
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# $\mu$-Regularized Parabolic Periodic Concentration Solutions

Parabolic Gelfand triple existence via `TauCeti.exists_hasWeakLineDerivOn_gelfandDual`,
$\mu$-uniform $H^2$ and diffusive energy bounds for any `MuRegModalSol`, exact $H^1$ modal
time-derivative identity, reusable weak time-derivative transfer
`perHasScalarWeakTimeDerivOn_of_modal_integral`, and physical reconstruction of $\mu$-regularized
strong concentration solutions on $[0, T]$.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.PrimitiveEquations

open Filter MeasureTheory Set Topology TauCeti.PDE
open PaperLib.Analysis.PrimitiveEquations
open TauCeti (HasWeakLineDerivOn)
open scoped ComplexConjugate ENNReal RealInnerProductSpace

/-! ### Parabolic operator, existence, $\mu$-uniform energy bounds, and $H^1$ time derivative -/

section ParabolicExistence

variable {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
  {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
  {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
  {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
  {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}

/-- Continuous bilinear parabolic operator `A(μ, t) : PerOddH →L[ℝ] StrongDual ℝ PerOddH`
for the $\mu$-regularized shifted concentration equation in $H^2_{\mathrm{odd}}$. -/
def parabolicOp (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (K₂ K₃ μ t : ℝ) : PerOddH →L[ℝ] StrongDual ℝ PerOddH :=
  let u0 := perEvenToPerH (velUhHat hinit hV t 0)
  let u1 := perEvenToPerH (velUhHat hinit hV t 1)
  let u2 := perOddToPerH (velU3Hat hinit hV t)
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            μ * ⟪derivModeOdd L₁ L₂ h 0 u, derivModeOdd L₁ L₂ h 0 v⟫ +
            K₂ * ⟪derivModeOdd L₁ L₂ h 1 u, derivModeOdd L₁ L₂ h 1 v⟫ +
            K₃ * ⟪derivModeOdd L₁ L₂ h 2 u, derivModeOdd L₁ L₂ h 2 v⟫ +
            convFormH2 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 u0 u1 u2
              (perOddToPerH u) (perOddToPerH v)
          map_add' := fun v₁ v₂ ↦ by
            simp only [map_add, inner_add_right, convFormH2_eq_inner_convH1]
            ring
          map_smul' := fun c v ↦ by
            simp only [map_smul, inner_smul_right, convFormH2_eq_inner_convH1,
              RingHom.id_apply, smul_eq_mul]
            ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          map_add, inner_add_left, convFormH2_eq_inner_convH1]
        have hconv : convH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velVec L₁ L₂ h u0 u1 u2) (perOddToPerH u₁ + perOddToPerH u₂) =
            convH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velVec L₁ L₂ h u0 u1 u2) (perOddToPerH u₁) +
            convH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velVec L₁ L₂ h u0 u1 u2) (perOddToPerH u₂) := by
          simp only [convH1_def, map_add, Finset.sum_add_distrib]
        rw [hconv, inner_add_left]; ring
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          map_smul, inner_smul_left, convFormH2_eq_inner_convH1,
          RingHom.id_apply, smul_eq_mul, conj_trivial]
        have hconv : convH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velVec L₁ L₂ h u0 u1 u2) (c • perOddToPerH u) =
            c • convH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velVec L₁ L₂ h u0 u1 u2) (perOddToPerH u) := by
          simp only [convH1_def, map_smul, Finset.smul_sum]
        rw [hconv, inner_smul_left, conj_trivial]; ring }
    (|μ| + |K₂| + |K₃| + 4 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖ + ‖u2‖)) fun u v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have hd (j : Fin 3) :
          |⟪derivModeOdd L₁ L₂ h j u, derivModeOdd L₁ L₂ h j v⟫| ≤ ‖u‖ * ‖v‖ := by
        calc |⟪derivModeOdd L₁ L₂ h j u, derivModeOdd L₁ L₂ h j v⟫|
          _ ≤ ‖derivModeOdd L₁ L₂ h j u‖ * ‖derivModeOdd L₁ L₂ h j v‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖u‖ * ‖v‖ := mul_le_mul (norm_derivMode_le L₁ L₂ h j (perOddToPerH u))
              (norm_derivMode_le L₁ L₂ h j (perOddToPerH v)) (norm_nonneg _) (norm_nonneg _)
      have hc := abs_convFormH2_le hinit.1 hinit.2.1 hinit.2.2.1 u0 u1 u2
        (perOddToPerH u) (perOddToPerH v)
      have hn : ‖perOddToPerH u‖ = ‖u‖ ∧ ‖perOddToPerH v‖ = ‖v‖ := ⟨rfl, rfl⟩
      rw [hn.1, hn.2] at hc
      calc |μ * ⟪derivModeOdd L₁ L₂ h 0 u, derivModeOdd L₁ L₂ h 0 v⟫ +
            K₂ * ⟪derivModeOdd L₁ L₂ h 1 u, derivModeOdd L₁ L₂ h 1 v⟫ +
            K₃ * ⟪derivModeOdd L₁ L₂ h 2 u, derivModeOdd L₁ L₂ h 2 v⟫ +
            convFormH2 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 u0 u1 u2
              (perOddToPerH u) (perOddToPerH v)|
        _ ≤ |μ * _| + |K₂ * _| + |K₃ * _| + |convFormH2 _ _ _ _ _ _ _ _ _ _ _| := by
            have h1 := abs_add_le
              (μ * ⟪derivModeOdd L₁ L₂ h 0 u, derivModeOdd L₁ L₂ h 0 v⟫ +
                K₂ * ⟪derivModeOdd L₁ L₂ h 1 u, derivModeOdd L₁ L₂ h 1 v⟫ +
                K₃ * ⟪derivModeOdd L₁ L₂ h 2 u, derivModeOdd L₁ L₂ h 2 v⟫)
              (convFormH2 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 u0 u1 u2
                (perOddToPerH u) (perOddToPerH v))
            have h2 := abs_add_le
              (μ * ⟪derivModeOdd L₁ L₂ h 0 u, derivModeOdd L₁ L₂ h 0 v⟫ +
                K₂ * ⟪derivModeOdd L₁ L₂ h 1 u, derivModeOdd L₁ L₂ h 1 v⟫)
              (K₃ * ⟪derivModeOdd L₁ L₂ h 2 u, derivModeOdd L₁ L₂ h 2 v⟫)
            have h3 := abs_add_le
              (μ * ⟪derivModeOdd L₁ L₂ h 0 u, derivModeOdd L₁ L₂ h 0 v⟫)
              (K₂ * ⟪derivModeOdd L₁ L₂ h 1 u, derivModeOdd L₁ L₂ h 1 v⟫)
            linarith
        _ ≤ |μ| * (‖u‖ * ‖v‖) + |K₂| * (‖u‖ * ‖v‖) + |K₃| * (‖u‖ * ‖v‖) +
            4 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖ + ‖u2‖) * ‖u‖ * ‖v‖ := by
            simp only [abs_mul]
            gcongr
            · exact hd 0
            · exact hd 1
            · exact hd 2
        _ = (|μ| + |K₂| + |K₃| + 4 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖ + ‖u2‖)) *
              ‖u‖ * ‖v‖ := by
            ring

/-- Pointwise evaluation formula for `parabolicOp`. -/
theorem parabolicOp_apply (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (K₂ K₃ μ t : ℝ) (u v : PerOddH) :
    parabolicOp hinit hV K₂ K₃ μ t u v =
      μ * ⟪derivModeOdd L₁ L₂ h 0 u, derivModeOdd L₁ L₂ h 0 v⟫ +
      K₂ * ⟪derivModeOdd L₁ L₂ h 1 u, derivModeOdd L₁ L₂ h 1 v⟫ +
      K₃ * ⟪derivModeOdd L₁ L₂ h 2 u, derivModeOdd L₁ L₂ h 2 v⟫ +
      convFormH2 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
        (perEvenToPerH (velUhHat hinit hV t 0))
        (perEvenToPerH (velUhHat hinit hV t 1))
        (perOddToPerH (velU3Hat hinit hV t))
        (perOddToPerH u) (perOddToPerH v) := by
  rfl

/-- Exact $H^1$ modal time-derivative formula for a $\mu$-regularized solution. -/
def muRegDtCHat (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (K₂ K₃ μ : ℝ) (sHat : PerOddH) (u : ℝ → PerOddH) (t : ℝ) : PerOddH :=
  -convOddH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
      (velUhHat hinit hV t 0) (velUhHat hinit hV t 1) (velU3Hat hinit hV t) (u t) +
    embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) ((1 / h) • velU3Hat hinit hV t + sHat) +
    μ • lapModeOdd L₁ L₂ h 0 (u t) +
    K₂ • lapModeOdd L₁ L₂ h 1 (u t) +
    K₃ • lapModeOdd L₁ L₂ h 2 (u t)

/-- Unfolding identity for `muRegDtCHat`. -/
theorem muRegDtCHat_def (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (K₂ K₃ μ : ℝ) (sHat : PerOddH) (u : ℝ → PerOddH) (t : ℝ) :
    muRegDtCHat hinit hV K₂ K₃ μ sHat u t =
      -convOddH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
          (velUhHat hinit hV t 0) (velUhHat hinit hV t 1) (velU3Hat hinit hV t) (u t) +
        embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) ((1 / h) • velU3Hat hinit hV t + sHat) +
        μ • lapModeOdd L₁ L₂ h 0 (u t) +
        K₂ • lapModeOdd L₁ L₂ h 1 (u t) +
        K₃ • lapModeOdd L₁ L₂ h 2 (u t) := by
  rfl

/-- Exact duality identity: `(f(t) - A(μ, t) (u t)) v = ⟪muRegDtCHat ... t, v⟫` for every
`v : PerOddH`. -/
theorem parabolic_rhs_sub_op_eq_inner_muRegDtCHat
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (K₂ K₃ μ : ℝ) (sHat : PerOddH) (u : ℝ → PerOddH) (t : ℝ) (v : PerOddH) :
    ⟪(1 / h) • velU3Hat hinit hV t + sHat,
        embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) v⟫ -
      parabolicOp hinit hV K₂ K₃ μ t (u t) v =
    ⟪muRegDtCHat hinit hV K₂ K₃ μ sHat u t, v⟫ := by
  rw [parabolicOp_apply,
    inner_derivModeOdd_eq_neg_lapModeOdd L₁ L₂ h 0,
    inner_derivModeOdd_eq_neg_lapModeOdd L₁ L₂ h 1,
    inner_derivModeOdd_eq_neg_lapModeOdd L₁ L₂ h 2,
    convFormH2_eq_inner_convH1 hinit.1 hinit.2.1 hinit.2.2.1,
    ← perOddToPerH_convOddH1 hinit.1 hinit.2.1 hinit.2.2.1,
    perOddToPerH.inner_map_map,
    ← embedPerOdd_one_two_eq_two_three L₁ L₂ h v,
    inner_embedPerOdd_right L₁ L₂ h (by omega : 1 ≤ 2)]
  simp only [muRegDtCHat, inner_add_left, inner_neg_left, inner_smul_left, conj_trivial]
  ring

/-- $\mu$-independent lower bound for the parabolic diagonal form `parabolicOp t u u` at
$t \ge 0$. -/
theorem parabolicOp_self_ge_mu_uniform
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {K₂ K₃ μ Mh M3 t : ℝ} (hK₃ : 0 < K₃) (ht : 0 ≤ t)
    (hMh : ∀ i : Fin 2, ‖velUhHat hinit hV t i‖ ≤ Mh) (hM3 : ‖velU3Hat hinit hV t‖ ≤ M3)
    (u : PerOddH) :
    μ * ‖derivModeOdd L₁ L₂ h 0 u‖ ^ 2 +
      K₂ * ‖derivModeOdd L₁ L₂ h 1 u‖ ^ 2 +
      (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 u‖ ^ 2 -
      (45 * perSobolevConst L₁ L₂ h * (2 * Mh + M3) +
        (27 * perSobolevConst L₁ L₂ h * M3) ^ 2 / (2 * K₃)) *
        ‖embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) u‖ ^ 2 ≤
    parabolicOp hinit hV K₂ K₃ μ t u u := by
  have hCS := (perSobolevConst_pos hinit.1 hinit.2.1 hinit.2.2.1).le
  have hMh_nn : 0 ≤ Mh := (norm_nonneg _).trans (hMh 0)
  have hM3_nn : 0 ≤ M3 := (norm_nonneg _).trans hM3
  have hdiv : ∀ k : Fin 3 → ℤ,
      ∑ j : Fin 3, (Complex.I * (freqVec L₁ L₂ h k j : ℂ)) *
        modeCoeff L₁ L₂ h 2
          (velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV t 0))
            (perEvenToPerH (velUhHat hinit hV t 1)) (perOddToPerH (velU3Hat hinit hV t)) j) k =
        0 := fun k ↦ by
    have h3 := vel3Hat_div_free hinit hV ht k
    rw [Fin.sum_univ_three] at h3 ⊢
    simpa only [vel3Hat_zero, vel3Hat_one, vel3Hat_two, velVec_zero, velVec_one, velVec_two]
      using h3
  have hconv := abs_convFormH2_self_le hinit.1 hinit.2.1 hinit.2.2.1 hdiv (perOddToPerH u)
  have hnorm_w : ‖embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perOddToPerH u)‖ =
      ‖embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) u‖ := rfl
  have hnorm_d2 : ‖derivMode L₁ L₂ h 2 (perOddToPerH u)‖ = ‖derivModeOdd L₁ L₂ h 2 u‖ := rfl
  have hsum_v : ‖perEvenToPerH (velUhHat hinit hV t 0)‖ +
      ‖perEvenToPerH (velUhHat hinit hV t 1)‖ + ‖perOddToPerH (velU3Hat hinit hV t)‖ ≤
      2 * Mh + M3 := by
    have h0 : ‖perEvenToPerH (velUhHat hinit hV t 0)‖ ≤ Mh := hMh 0
    have h1 : ‖perEvenToPerH (velUhHat hinit hV t 1)‖ ≤ Mh := hMh 1
    have h2 : ‖perOddToPerH (velU3Hat hinit hV t)‖ ≤ M3 := hM3
    linarith
  have hyoung :
      27 * perSobolevConst L₁ L₂ h * ‖perOddToPerH (velU3Hat hinit hV t)‖ *
          ‖derivMode L₁ L₂ h 2 (perOddToPerH u)‖ *
          ‖embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perOddToPerH u)‖ ≤
        (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 u‖ ^ 2 +
          ((27 * perSobolevConst L₁ L₂ h * M3) ^ 2 / (2 * K₃)) *
            ‖embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) u‖ ^ 2 := by
    have hu3_le : ‖perOddToPerH (velU3Hat hinit hV t)‖ ≤ M3 := hM3
    have hstep1 :
        27 * perSobolevConst L₁ L₂ h * ‖perOddToPerH (velU3Hat hinit hV t)‖ *
            ‖derivMode L₁ L₂ h 2 (perOddToPerH u)‖ *
            ‖embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perOddToPerH u)‖ ≤
          (27 * perSobolevConst L₁ L₂ h * M3) * ‖derivModeOdd L₁ L₂ h 2 u‖ *
            ‖embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) u‖ := by
      rw [hnorm_w, hnorm_d2]
      gcongr
    have hsq : 0 ≤ (Real.sqrt (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 u‖ -
        (27 * perSobolevConst L₁ L₂ h * M3 / Real.sqrt (2 * K₃)) *
          ‖embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) u‖) ^ 2 := sq_nonneg _
    have hs1 : Real.sqrt (K₃ / 2) ^ 2 = K₃ / 2 := Real.sq_sqrt (by positivity)
    have hs2 : Real.sqrt (2 * K₃) ^ 2 = 2 * K₃ := Real.sq_sqrt (by positivity)
    have hs12 : Real.sqrt (K₃ / 2) / Real.sqrt (2 * K₃) = 1 / 2 := by
      rw [← Real.sqrt_div (by positivity)]
      have heq : (K₃ / 2) / (2 * K₃) = (1 / 2 : ℝ) ^ 2 := by field_simp [hK₃.ne']
      rw [heq, Real.sqrt_sq (by norm_num)]
    have hsq_exp :
        (27 * perSobolevConst L₁ L₂ h * M3) * ‖derivModeOdd L₁ L₂ h 2 u‖ *
            ‖embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) u‖ ≤
          (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 u‖ ^ 2 +
            ((27 * perSobolevConst L₁ L₂ h * M3) ^ 2 / (2 * K₃)) *
              ‖embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) u‖ ^ 2 := by
      have hmid :
          2 * (Real.sqrt (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 u‖) *
              ((27 * perSobolevConst L₁ L₂ h * M3 / Real.sqrt (2 * K₃)) *
                ‖embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) u‖) =
            (27 * perSobolevConst L₁ L₂ h * M3) * ‖derivModeOdd L₁ L₂ h 2 u‖ *
              ‖embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) u‖ := by
        calc _ = 2 * (Real.sqrt (K₃ / 2) / Real.sqrt (2 * K₃)) *
              (27 * perSobolevConst L₁ L₂ h * M3) * ‖derivModeOdd L₁ L₂ h 2 u‖ *
              ‖embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) u‖ := by ring
          _ = _ := by rw [hs12]; ring
      have hsq1 : (Real.sqrt (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 u‖) ^ 2 =
          (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 u‖ ^ 2 := by rw [mul_pow, hs1]
      have hsq2 : ((27 * perSobolevConst L₁ L₂ h * M3 / Real.sqrt (2 * K₃)) *
            ‖embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) u‖) ^ 2 =
          ((27 * perSobolevConst L₁ L₂ h * M3) ^ 2 / (2 * K₃)) *
            ‖embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) u‖ ^ 2 := by rw [mul_pow, div_pow, hs2]
      nlinarith
    exact hstep1.trans hsq_exp
  have hconv_le :
      |convFormH2 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
          (perEvenToPerH (velUhHat hinit hV t 0))
          (perEvenToPerH (velUhHat hinit hV t 1))
          (perOddToPerH (velU3Hat hinit hV t))
          (perOddToPerH u) (perOddToPerH u)| ≤
        (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 u‖ ^ 2 +
          (45 * perSobolevConst L₁ L₂ h * (2 * Mh + M3) +
            (27 * perSobolevConst L₁ L₂ h * M3) ^ 2 / (2 * K₃)) *
            ‖embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) u‖ ^ 2 := by
    have h1 : 45 * perSobolevConst L₁ L₂ h *
          (‖perEvenToPerH (velUhHat hinit hV t 0)‖ +
            ‖perEvenToPerH (velUhHat hinit hV t 1)‖ +
            ‖perOddToPerH (velU3Hat hinit hV t)‖) *
          ‖embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perOddToPerH u)‖ ^ 2 ≤
        45 * perSobolevConst L₁ L₂ h * (2 * Mh + M3) *
          ‖embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) u‖ ^ 2 := by
      rw [hnorm_w]; gcongr
    linarith
  have hneg := neg_abs_le (convFormH2 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
    (perEvenToPerH (velUhHat hinit hV t 0))
    (perEvenToPerH (velUhHat hinit hV t 1))
    (perOddToPerH (velU3Hat hinit hV t))
    (perOddToPerH u) (perOddToPerH u))
  rw [parabolicOp_apply]
  simp only [real_inner_self_eq_norm_sq]
  linarith

/-- Modal and physical bundle of a $\mu$-regularized parabolic strong solution on $[0, T]$. -/
structure MuRegModalSol
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (K₂ K₃ μ T : ℝ) (c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀) (hc₀_per : IsBoxPeriodic L₁ L₂ h c₀)
    (hc₀_odd : IsOddInZ c₀) (hs : MemPeriodicDomainHk L₁ L₂ h 2 s)
    (hs_per : IsBoxPeriodic L₁ L₂ h s) (hs_odd : IsOddInZ s) where
  /-- $H^3_{\mathrm{odd}}$ modal trajectory on $(0, T)$. -/
  u : ℝ → PerOddH
  /-- Continuous $H^2_{\mathrm{odd}}$ modal trajectory on $[0, T]$. -/
  w : ℝ → PerOddH
  /-- $H^1_{\mathrm{odd}}$ modal time-derivative trajectory on $(0, T)$. -/
  dtCHat : ℝ → PerOddH
  u_memLp : MemLp u 2 (volume.restrict (Ioo 0 T))
  dtCHat_memLp : MemLp dtCHat 2 (volume.restrict (Ioo 0 T))
  w_cont : ContinuousOn w (Icc 0 T)
  u_ae_eq_w : (fun t ↦ embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) (u t))
    =ᵐ[volume.restrict (Ioo 0 T)] w
  w_zero : w 0 = ofPeriodicOddHk hinit.1 hinit.2.1 hinit.2.2.1 2 c₀ hc₀
    (isAeBoxPeriodicOnExt_of_isBoxPeriodic hc₀_per) hc₀_odd
  dtCHat_eq : ∀ t, dtCHat t = muRegDtCHat hinit hV K₂ K₃ μ
    (ofPeriodicOddHk hinit.1 hinit.2.1 hinit.2.2.1 2 s hs
      (isAeBoxPeriodicOnExt_of_isBoxPeriodic hs_per) hs_odd) u t
  modal_integral : ∀ t ∈ Icc 0 T,
    embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w t) -
      embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w 0) =
    ∫ r in (0 : ℝ)..t, dtCHat r

private lemma memLp_muRegDtCHat
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {K₂ K₃ μ T Mh M3 : ℝ} (hT : 0 < T) (hMh_nn : 0 ≤ Mh) (hM3_nn : 0 ≤ M3)
    (hMh : ∀ t (i : Fin 2), ‖velUhHat hinit hV t i‖ ≤ Mh)
    (hM3 : ∀ t, ‖velU3Hat hinit hV t‖ ≤ M3)
    (sHat : PerOddH) {u : ℝ → PerOddH} (hu_lp : MemLp u 2 (volume.restrict (Ioo 0 T))) :
    MemLp (muRegDtCHat hinit hV K₂ K₃ μ sHat u) 2 (volume.restrict (Ioo 0 T)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hvel_m := aestronglyMeasurable_velHat_Icc hinit hV hT.le
  have hvel_m_Ioo_3 : AEStronglyMeasurable (velU3Hat hinit hV) (volume.restrict (Ioo 0 T)) :=
    hvel_m.2.1.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hvel_m_Ioo_3v (j : Fin 3) : AEStronglyMeasurable (fun t ↦ vel3Hat hinit hV t j)
      (volume.restrict (Ioo 0 T)) :=
    (hvel_m.2.2 j).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hCS_nn := (perSobolevConst_pos hinit.1 hinit.2.1 hinit.2.2.1).le
  have hconv_lp : MemLp (fun t ↦ convOddH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
      (velUhHat hinit hV t 0) (velUhHat hinit hV t 1) (velU3Hat hinit hV t) (u t))
      2 (volume.restrict (Ioo 0 T)) := by
    have hmeas_c : AEStronglyMeasurable
        (fun t ↦ convOddH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
          (velUhHat hinit hV t 0) (velUhHat hinit hV t 1) (velU3Hat hinit hV t) (u t))
        (volume.restrict (Ioo 0 T)) := by
      have hcomp_m : AEStronglyMeasurable
          (fun t ↦ convH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
            (velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV t 0))
              (perEvenToPerH (velUhHat hinit hV t 1))
              (perOddToPerH (velU3Hat hinit hV t))) (perOddToPerH (u t)))
          (volume.restrict (Ioo 0 T)) := by
        have heq_s : (fun t ↦ convH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
            (velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV t 0))
              (perEvenToPerH (velUhHat hinit hV t 1))
              (perOddToPerH (velU3Hat hinit hV t))) (perOddToPerH (u t))) =
          fun t ↦ ∑ j : Fin 3, mulH2H1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
            (vel3Hat hinit hV t j)
            (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h j (perOddToPerH (u t)))) := by
          funext t
          simp only [convH1_def, Fin.sum_univ_three, velVec_zero, velVec_one, velVec_two,
            vel3Hat_zero, vel3Hat_one, vel3Hat_two]
        rw [heq_s]
        refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
        have hm2 : AEStronglyMeasurable
            (fun t ↦ embedPerH L₁ L₂ h (by omega : 1 ≤ 2)
              (derivMode L₁ L₂ h j (perOddToPerH (u t))))
            (volume.restrict (Ioo 0 T)) := by
          have hc := ((embedPerH L₁ L₂ h (by omega : 1 ≤ 2)).continuous.comp
            (derivMode L₁ L₂ h j).continuous).comp perOddToPerH.continuous
          exact hc.comp_aestronglyMeasurable hu_lp.aestronglyMeasurable
        exact (mulH2H1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1).aestronglyMeasurable_comp₂
          (hvel_m_Ioo_3v j) hm2
      refine aestronglyMeasurable_perOddH_of_coords fun k ↦ ?_
      have hcoord_eq : (fun t ↦ (convOddH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
          (velUhHat hinit hV t 0) (velUhHat hinit hV t 1) (velU3Hat hinit hV t) (u t)).1 k) =
        fun t ↦ (convH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
          (velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV t 0))
            (perEvenToPerH (velUhHat hinit hV t 1))
            (perOddToPerH (velU3Hat hinit hV t))) (perOddToPerH (u t))).1 k := by
        funext t
        exact congrArg (fun x : PerH ↦ x.1 k)
          (perOddToPerH_convOddH1 hinit.1 hinit.2.1 hinit.2.2.1 _ _ _ _)
      rw [hcoord_eq]
      exact ((continuous_eval_L2Freq k).comp continuous_subtype_val).comp_aestronglyMeasurable
        hcomp_m
    refine (hu_lp.const_smul (4 * perSobolevConst L₁ L₂ h * (2 * Mh + M3))).mono hmeas_c
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [← perOddToPerH.norm_map, perOddToPerH_convOddH1]
    have hnb := norm_convH1_le hinit.1 hinit.2.1 hinit.2.2.1
      (velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV t 0))
        (perEvenToPerH (velUhHat hinit hV t 1)) (perOddToPerH (velU3Hat hinit hV t)))
      (perOddToPerH (u t))
    have hvs : ∑ j : Fin 3, ‖velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV t 0))
        (perEvenToPerH (velUhHat hinit hV t 1)) (perOddToPerH (velU3Hat hinit hV t)) j‖ ≤
        2 * Mh + M3 := by
      rw [Fin.sum_univ_three]
      simp only [velVec_zero, velVec_one, velVec_two]
      have h0 : ‖embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH (velUhHat hinit hV t 0))‖ ≤
          Mh := (norm_embedPerH_le L₁ L₂ h (by omega : 2 ≤ 3) _).trans (hMh t 0)
      have h1 : ‖embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH (velUhHat hinit hV t 1))‖ ≤
          Mh := (norm_embedPerH_le L₁ L₂ h (by omega : 2 ≤ 3) _).trans (hMh t 1)
      have h2 : ‖perOddToPerH (velU3Hat hinit hV t)‖ ≤ M3 := hM3 t
      linarith
    have hemb : ‖embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perOddToPerH (u t))‖ ≤ ‖u t‖ :=
      norm_embedPerH_le L₁ L₂ h (by omega : 2 ≤ 3) (perOddToPerH (u t))
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖convH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 _ (perOddToPerH (u t))‖
      _ ≤ 4 * perSobolevConst L₁ L₂ h * (∑ j : Fin 3, _) *
            ‖embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perOddToPerH (u t))‖ := hnb
      _ ≤ 4 * perSobolevConst L₁ L₂ h * (2 * Mh + M3) * ‖u t‖ := by gcongr
  have hrhs_lp : MemLp (fun t ↦ embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
      ((1 / h) • velU3Hat hinit hV t + sHat)) 2 (volume.restrict (Ioo 0 T)) := by
    refine MemLp.of_bound
      ((embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)).continuous.comp_aestronglyMeasurable
        ((hvel_m_Ioo_3.const_smul (1 / h)).add aestronglyMeasurable_const))
      ((1 / h) * M3 + ‖sHat‖) (Filter.Eventually.of_forall fun t ↦ ?_)
    calc ‖embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) ((1 / h) • velU3Hat hinit hV t + sHat)‖
      _ ≤ ‖(1 / h) • velU3Hat hinit hV t + sHat‖ :=
          norm_embedPerOdd_le L₁ L₂ h (by omega : 1 ≤ 2) _
      _ ≤ (1 / h) * M3 + ‖sHat‖ := by
          calc _ ≤ ‖(1 / h) • velU3Hat hinit hV t‖ + ‖sHat‖ := norm_add_le _ _
            _ = (1 / h) * ‖velU3Hat hinit hV t‖ + ‖sHat‖ := by
                rw [norm_smul, Real.norm_eq_abs,
                  abs_of_pos (by have := hinit.2.2.1; positivity)]
            _ ≤ (1 / h) * M3 + ‖sHat‖ := by
                have := hinit.2.2.1; gcongr; exact hM3 t
  have hlap_lp (j : Fin 3) : MemLp (fun t ↦ lapModeOdd L₁ L₂ h j (u t)) 2
      (volume.restrict (Ioo 0 T)) :=
    (lapModeOdd L₁ L₂ h j).comp_memLp' hu_lp
  exact (((hconv_lp.neg.add hrhs_lp).add ((hlap_lp 0).const_smul μ)).add
    ((hlap_lp 1).const_smul K₂)).add ((hlap_lp 2).const_smul K₃)

private lemma exists_parabolic_gelfand_sol
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {K₂ K₃ μ T Mh M3 : ℝ} (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (hμ : 0 < μ) (hT : 0 < T)
    (hMh : ∀ t (i : Fin 2), ‖velUhHat hinit hV t i‖ ≤ Mh)
    (hM3 : ∀ t, ‖velU3Hat hinit hV t‖ ≤ M3)
    (c₀Hat sHat : PerOddH) :
    let ι : PerOddH →L[ℝ] PerOddH := embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3)
    let A : ℝ → PerOddH →L[ℝ] StrongDual ℝ PerOddH := parabolicOp hinit hV K₂ K₃ μ
    let f : ℝ → StrongDual ℝ PerOddH :=
      fun t ↦ ι.gelfandDual ((1 / h) • velU3Hat hinit hV t + sHat)
    ∃ (u : ℝ → PerOddH) (w : ℝ → PerOddH),
      MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
      MemLp (fun t ↦ f t - A t (u t)) 2 (volume.restrict (Ioo 0 T)) ∧
      HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ ι.gelfandDual (ι (u t))) (fun t ↦ f t - A t (u t)) 1 ∧
      ContinuousOn w (Icc 0 T) ∧
      (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w ∧
      w 0 = c₀Hat := by
  intro ι A f
  have hCS_nn := (perSobolevConst_pos hinit.1 hinit.2.1 hinit.2.2.1).le
  let β₀ : ℝ := 45 * perSobolevConst L₁ L₂ h * (2 * Mh + M3) +
    (27 * perSobolevConst L₁ L₂ h * M3) ^ 2 / (2 * K₃)
  have hvel_m := aestronglyMeasurable_velHat_Icc hinit hV hT.le
  have hvel_m_Ioo_3 : AEStronglyMeasurable (velU3Hat hinit hV) (volume.restrict (Ioo 0 T)) :=
    hvel_m.2.1.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hvel_m_Ioo_3v (j : Fin 3) : AEStronglyMeasurable (fun t ↦ vel3Hat hinit hV t j)
      (volume.restrict (Ioo 0 T)) :=
    (hvel_m.2.2 j).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hA_meas (u v : PerOddH) :
      AEStronglyMeasurable (fun t ↦ A t u v) (volume.restrict (Ioo 0 T)) := by
    have heq : (fun t ↦ A t u v) = fun t ↦
        (μ * ⟪derivModeOdd L₁ L₂ h 0 u, derivModeOdd L₁ L₂ h 0 v⟫ +
          K₂ * ⟪derivModeOdd L₁ L₂ h 1 u, derivModeOdd L₁ L₂ h 1 v⟫ +
          K₃ * ⟪derivModeOdd L₁ L₂ h 2 u, derivModeOdd L₁ L₂ h 2 v⟫) +
        ∑ j : Fin 3,
          ⟪mulH2H1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 (vel3Hat hinit hV t j)
              (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h j (perOddToPerH u))),
            perOddToPerH v⟫ := by
      funext t
      simp only [A, parabolicOp_apply, convFormH2_eq_inner_convH1 hinit.1 hinit.2.1 hinit.2.2.1,
        convH1_def, sum_inner]
      congr 1
    rw [heq]
    refine aestronglyMeasurable_const.add
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_)
    let L : PerH →L[ℝ] ℝ := (innerSL ℝ (perOddToPerH v)).comp
      ((mulH2H1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1).flip
        (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h j (perOddToPerH u))))
    have hL : (fun t ↦ ⟪mulH2H1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 (vel3Hat hinit hV t j)
        (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h j (perOddToPerH u))),
          perOddToPerH v⟫) = fun t ↦ L (vel3Hat hinit hV t j) := by
      funext t
      simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        ContinuousLinearMap.flip_apply]
      rw [real_inner_comm]
    rw [hL]
    exact L.continuous.comp_aestronglyMeasurable (hvel_m_Ioo_3v j)
  let Λ : ℝ := |μ| + |K₂| + |K₃| + 4 * perSobolevConst L₁ L₂ h * (2 * Mh + M3)
  have hA_bound : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖A t‖ ≤ Λ := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have h0 := hMh t 0
    have h1 := hMh t 1
    have h2 := hM3 t
    have hop : ‖A t‖ ≤ |μ| + |K₂| + |K₃| + 4 * perSobolevConst L₁ L₂ h *
        (‖perEvenToPerH (velUhHat hinit hV t 0)‖ + ‖perEvenToPerH (velUhHat hinit hV t 1)‖ +
          ‖perOddToPerH (velU3Hat hinit hV t)‖) := by
      dsimp only [A, parabolicOp]
      exact LinearMap.mkContinuous₂_norm_le _ (by positivity) _
    rw [perEvenToPerH.norm_map, perEvenToPerH.norm_map, perOddToPerH.norm_map] at hop
    exact hop.trans (by
      have hsum : ‖velUhHat hinit hV t 0‖ + ‖velUhHat hinit hV t 1‖ + ‖velU3Hat hinit hV t‖ ≤
          2 * Mh + M3 := by linarith
      dsimp only [Λ]
      nlinarith [hCS_nn])
  let α : ℝ := min μ (min K₂ (K₃ / 2))
  have hα : 0 < α := lt_min hμ (lt_min hK₂ (by positivity))
  have hA_garding : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ v : PerOddH, α * ‖v‖ ^ 2 - (α + β₀) * ‖ι v‖ ^ 2 ≤ A t v v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht v
    have huni := parabolicOp_self_ge_mu_uniform (K₂ := K₂) (μ := μ) hinit hV hK₃ ht.1.le
      (hMh t) (hM3 t) v
    have hpyth := norm_sq_eq_embed_add_sum_derivMode L₁ L₂ h 2 (perOddToPerH v)
    rw [Fin.sum_univ_three, perOddToPerH.norm_map, ← perOddToPerH_embedPerOdd,
      perOddToPerH.norm_map] at hpyth
    have hα0 : α ≤ μ := min_le_left _ _
    have hα1 : α ≤ K₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hα2 : α ≤ K₃ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hdiff_ge : α * (‖derivModeOdd L₁ L₂ h 0 v‖ ^ 2 + ‖derivModeOdd L₁ L₂ h 1 v‖ ^ 2 +
          ‖derivModeOdd L₁ L₂ h 2 v‖ ^ 2) ≤
        μ * ‖derivModeOdd L₁ L₂ h 0 v‖ ^ 2 + K₂ * ‖derivModeOdd L₁ L₂ h 1 v‖ ^ 2 +
          (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 v‖ ^ 2 := by
      nlinarith [sq_nonneg ‖derivModeOdd L₁ L₂ h 0 v‖, sq_nonneg ‖derivModeOdd L₁ L₂ h 1 v‖,
        sq_nonneg ‖derivModeOdd L₁ L₂ h 2 v‖]
    have hv_eq : ‖v‖ ^ 2 = ‖ι v‖ ^ 2 + (‖derivModeOdd L₁ L₂ h 0 v‖ ^ 2 +
        ‖derivModeOdd L₁ L₂ h 1 v‖ ^ 2 + ‖derivModeOdd L₁ L₂ h 2 v‖ ^ 2) := by
      simpa only [ι, derivModeOdd_apply] using hpyth
    dsimp only [β₀, A] at huni ⊢
    nlinarith
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hf_mem : MemLp f 2 (volume.restrict (Ioo 0 T)) := by
    have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) :=
      ι.gelfandDual.continuous.comp_aestronglyMeasurable
        ((hvel_m_Ioo_3.const_smul (1 / h)).add aestronglyMeasurable_const)
    refine MemLp.of_bound hf_meas ((1 / h) * M3 + ‖sHat‖) (Filter.Eventually.of_forall fun t ↦ ?_)
    have hι_op : ‖ι‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    calc ‖f t‖ = ‖ι.gelfandDual ((1 / h) • velU3Hat hinit hV t + sHat)‖ := rfl
      _ ≤ ‖ι.gelfandDual‖ * ‖(1 / h) • velU3Hat hinit hV t + sHat‖ := ι.gelfandDual.le_opNorm _
      _ = ‖ι‖ * ‖(1 / h) • velU3Hat hinit hV t + sHat‖ := by
          rw [ContinuousLinearMap.norm_gelfandDual]
      _ ≤ 1 * (‖(1 / h) • velU3Hat hinit hV t‖ + ‖sHat‖) :=
          mul_le_mul hι_op (norm_add_le _ _) (norm_nonneg _) zero_le_one
      _ = (1 / h) * ‖velU3Hat hinit hV t‖ + ‖sHat‖ := by
          rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (by have := hinit.2.2.1; positivity)]
      _ ≤ (1 / h) * M3 + ‖sHat‖ := by
          have := hinit.2.2.1; gcongr; exact hM3 t
  exact TauCeti.exists_hasWeakLineDerivOn_gelfandDual
    (denseRange_embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3))
    hT.le hA_meas hA_bound hα hA_garding hf_mem c₀Hat

/-- $\mu$-independent $L^\infty(0, T; H^2)$ and $L^2(0, T; H^3)$-diffusive energy bounds
for every $\mu$-regularized modal parabolic solution `MuRegModalSol` on $[0, T]$. -/
theorem exists_muRegModalSol_energy_bounds
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {K₂ K₃ T : ℝ} (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (hT : 0 < T)
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀) (hc₀_per : IsBoxPeriodic L₁ L₂ h c₀)
    (hc₀_odd : IsOddInZ c₀) (hs : MemPeriodicDomainHk L₁ L₂ h 2 s)
    (hs_per : IsBoxPeriodic L₁ L₂ h s) (hs_odd : IsOddInZ s) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ {μ : ℝ}, 0 < μ →
        ∀ (sol : MuRegModalSol hinit hV K₂ K₃ μ T c₀ s
            hc₀ hc₀_per hc₀_odd hs hs_per hs_odd),
          (∀ t ∈ Icc 0 T, ‖sol.w t‖ ^ 2 ≤ C₀) ∧
          ∫ r in Ioo 0 T,
            (μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2 +
              K₂ * ‖derivModeOdd L₁ L₂ h 1 (sol.u r)‖ ^ 2 +
              (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 (sol.u r)‖ ^ 2) ≤ C₁ := by
  obtain ⟨Mh, M3, hMh_nn, hM3_nn, hMh, hM3⟩ := exists_uniform_velHat_bounds hinit hV
  let c₀Hat : PerOddH :=
    ofPeriodicOddHk hinit.1 hinit.2.1 hinit.2.2.1 2 c₀ hc₀
      (isAeBoxPeriodicOnExt_of_isBoxPeriodic hc₀_per) hc₀_odd
  let sHat : PerOddH :=
    ofPeriodicOddHk hinit.1 hinit.2.1 hinit.2.2.1 2 s hs
      (isAeBoxPeriodicOnExt_of_isBoxPeriodic hs_per) hs_odd
  let β₀ : ℝ := 45 * perSobolevConst L₁ L₂ h * (2 * Mh + M3) +
    (27 * perSobolevConst L₁ L₂ h * M3) ^ 2 / (2 * K₃)
  have hCS_nn := (perSobolevConst_pos hinit.1 hinit.2.1 hinit.2.2.1).le
  have hβ₀_nn : 0 ≤ β₀ := by positivity
  let Fmax : ℝ := ((1 / h) * M3 + ‖sHat‖) ^ 2
  have hFmax_nn : 0 ≤ Fmax := sq_nonneg _
  let C₀ : ℝ := (‖c₀Hat‖ ^ 2 + Fmax * T) * Real.exp ((2 * β₀ + 1) * T)
  let C₁ : ℝ := (‖c₀Hat‖ ^ 2 + Fmax * T + (2 * β₀ + 1) * T * C₀) / 2
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hC₁_nn : 0 ≤ C₁ := by positivity
  refine ⟨C₀, C₁, hC₀_nn, hC₁_nn, fun {μ} hμ sol ↦ ?_⟩
  let ι : PerOddH →L[ℝ] PerOddH := embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3)
  let A : ℝ → PerOddH →L[ℝ] StrongDual ℝ PerOddH := parabolicOp hinit hV K₂ K₃ μ
  let f : ℝ → StrongDual ℝ PerOddH :=
    fun t ↦ ι.gelfandDual ((1 / h) • velU3Hat hinit hV t + sHat)
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let L : PerOddH →L[ℝ] StrongDual ℝ PerOddH := (ContinuousLinearMap.id ℝ PerOddH).gelfandDual
  let z : ℝ → PerOddH := fun r ↦ embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (sol.w r)
  have hdt_int : IntegrableOn sol.dtCHat (Ioo 0 T) volume := sol.dtCHat_memLp.integrable one_le_two
  have hwd_z : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ z sol.dtCHat 1 := by
    have h1 := (TauCeti.hasWeakLineDerivOn_const (z 0)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hdt_int)
    refine (h1.congr_ae ?_).congr_ae_deriv (Filter.EventuallyEq.of_eq (zero_add sol.dtCHat))
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun r hr ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [← sol.modal_integral r (Ioo_subset_Icc_self hr)]
    abel
  have hLz (r : ℝ) : L (z r) = ι.gelfandDual (sol.w r) := by
    ext v
    simp only [L, ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply, z]
    rw [← embedPerOdd_one_two_eq_two_three L₁ L₂ h v,
      inner_embedPerOdd_right L₁ L₂ h (by omega : 1 ≤ 2)]
  have hLdt (r : ℝ) : L (sol.dtCHat r) = f r - A r (sol.u r) := by
    ext v
    simp only [L, ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply,
      sub_apply, f, A]
    rw [sol.dtCHat_eq r]
    exact (parabolic_rhs_sub_op_eq_inner_muRegDtCHat hinit hV K₂ K₃ μ sHat sol.u r v).symm
  have hwd : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (sol.u t))) (fun t ↦ f t - A t (sol.u t)) 1 := by
    have hwd_dual : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun r ↦ ι.gelfandDual (sol.w r)) (fun r ↦ f r - A r (sol.u r)) 1 := by
      have hcomp := hwd_z.clm_comp L
      simp_rw [hLz, hLdt] at hcomp
      exact hcomp
    refine hwd_dual.congr_ae ?_
    exact sol.u_ae_eq_w.symm.mono fun r hr ↦ by dsimp only; rw [hr]
  have hu'_lp : MemLp (fun t ↦ f t - A t (sol.u t)) 2 (volume.restrict (Ioo 0 T)) := by
    have hL : MemLp (fun t ↦ L (sol.dtCHat t)) 2 (volume.restrict (Ioo 0 T)) :=
      (sol.dtCHat_memLp.const_smul ‖L‖).mono
        (L.continuous.comp_aestronglyMeasurable sol.dtCHat_memLp.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun r ↦ by
          rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg L)]
          exact L.le_opNorm _)
    exact hL.ae_eq (Filter.EventuallyEq.of_eq (funext hLdt))
  have hdiff_int : IntegrableOn (fun r ↦ μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2 +
      K₂ * ‖derivModeOdd L₁ L₂ h 1 (sol.u r)‖ ^ 2 +
      (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 (sol.u r)‖ ^ 2) (Ioo 0 T) volume := by
    have hcomp (j : Fin 3) : IntegrableOn (fun r ↦ ‖derivModeOdd L₁ L₂ h j (sol.u r)‖ ^ 2)
        (Ioo 0 T) volume :=
      (memLp_two_iff_integrable_sq_norm
        ((derivModeOdd L₁ L₂ h j).continuous.comp_aestronglyMeasurable
          sol.u_memLp.aestronglyMeasurable)).1 ((derivModeOdd L₁ L₂ h j).comp_memLp' sol.u_memLp)
    exact ((hcomp 0).const_mul μ).add ((hcomp 1).const_mul K₂) |>.add ((hcomp 2).const_mul (K₃ / 2))
  have hw2_int : IntegrableOn (fun r ↦ ‖sol.w r‖ ^ 2) (Ioo 0 T) volume :=
    (sol.w_cont.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpair_int : IntegrableOn (fun r ↦ (f r - A r (sol.u r)) (sol.u r)) (Ioo 0 T) volume :=
    memLp_one_iff_integrable.1
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ PerOddH)).memLp_of_bilin 1 hu'_lp sol.u_memLp)
  have hpt_energy : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
      2 * (f r - A r (sol.u r)) (sol.u r) +
        2 * (μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2 +
          K₂ * ‖derivModeOdd L₁ L₂ h 1 (sol.u r)‖ ^ 2 +
          (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 (sol.u r)‖ ^ 2) ≤
      Fmax + (2 * β₀ + 1) * ‖sol.w r‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, sol.u_ae_eq_w] with r hr hwr
    have huni := parabolicOp_self_ge_mu_uniform (K₂ := K₂) (μ := μ) hinit hV hK₃ hr.1.le
      (hMh r) (hM3 r) (sol.u r)
    have hfr : f r (sol.u r) ≤ Fmax / 2 + ‖ι (sol.u r)‖ ^ 2 / 2 := by
      simp only [f, ContinuousLinearMap.gelfandDual_apply]
      have hf_norm : ‖(1 / h) • velU3Hat hinit hV r + sHat‖ ≤ (1 / h) * M3 + ‖sHat‖ := by
        calc ‖(1 / h) • velU3Hat hinit hV r + sHat‖
          _ ≤ ‖(1 / h) • velU3Hat hinit hV r‖ + ‖sHat‖ := norm_add_le _ _
          _ = (1 / h) * ‖velU3Hat hinit hV r‖ + ‖sHat‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by have := hinit.2.2.1; positivity)]
          _ ≤ (1 / h) * M3 + ‖sHat‖ := by
              have := hinit.2.2.1; gcongr; exact hM3 r
      have hcs := real_inner_le_norm ((1 / h) • velU3Hat hinit hV r + sHat) (ι (sol.u r))
      have hsq : ‖(1 / h) • velU3Hat hinit hV r + sHat‖ ^ 2 ≤ Fmax :=
        pow_le_pow_left₀ (norm_nonneg _) hf_norm 2
      nlinarith [sq_nonneg (‖(1 / h) • velU3Hat hinit hV r + sHat‖ - ‖ι (sol.u r)‖)]
    rw [sub_apply]
    have hwr_norm : ‖ι (sol.u r)‖ ^ 2 = ‖sol.w r‖ ^ 2 := by rw [hwr]
    dsimp only [β₀, A] at huni ⊢
    rw [hwr_norm] at huni hfr
    linarith
  have henergy_ineq (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖sol.w t‖ ^ 2 + 2 * ∫ r in (0 : ℝ)..t,
          (μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2 +
            K₂ * ‖derivModeOdd L₁ L₂ h 1 (sol.u r)‖ ^ 2 +
            (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 (sol.u r)‖ ^ 2) ≤
        ‖c₀Hat‖ ^ 2 + Fmax * T + (2 * β₀ + 1) * ∫ r in (0 : ℝ)..t, ‖sol.w r‖ ^ 2 := by
    have hid := hwd.norm_sq_sub_norm_sq_eq_of_gelfandDual sol.u_memLp hu'_lp sol.w_cont
      sol.u_ae_eq_w ⟨le_rfl, hT.le⟩ ht
    rw [sol.w_zero] at hid
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    have hp2 : IntegrableOn (fun r ↦ 2 * (f r - A r (sol.u r)) (sol.u r)) (Ioo 0 t) volume :=
      IntegrableOn.mono_set (hpair_int.const_mul 2) hsub
    have hd2 : IntegrableOn (fun r ↦ 2 * (μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2 +
        K₂ * ‖derivModeOdd L₁ L₂ h 1 (sol.u r)‖ ^ 2 +
        (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 (sol.u r)‖ ^ 2)) (Ioo 0 t) volume :=
      IntegrableOn.mono_set (hdiff_int.const_mul 2) hsub
    have hw2_sub : IntegrableOn (fun r ↦ (2 * β₀ + 1) * ‖sol.w r‖ ^ 2) (Ioo 0 t) volume :=
      IntegrableOn.mono_set (hw2_int.const_mul (2 * β₀ + 1)) hsub
    have hF_sub : IntegrableOn (fun _ : ℝ ↦ Fmax) (Ioo 0 t) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := Fmax)
    have hmono := setIntegral_mono_ae_restrict (hp2.add hd2) (hF_sub.add hw2_sub)
      (ae_restrict_of_ae_restrict_of_subset hsub hpt_energy)
    simp only [Pi.add_apply] at hmono
    rw [integral_add hp2 hd2, integral_const_mul, integral_const_mul,
      integral_add hF_sub hw2_sub, integral_const_mul, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1), sub_zero]
      at hmono
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo] at hid
    have htF : t * Fmax ≤ Fmax * T := by
      rw [mul_comm Fmax T]; exact mul_le_mul_of_nonneg_right ht.2 hFmax_nn
    linarith
  have hw_bound : ∀ t ∈ Icc 0 T, ‖sol.w t‖ ^ 2 ≤ C₀ := by
    have hβu : IntervalIntegrable (fun s ↦ (2 * β₀ + 1) * ‖sol.w s‖ ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2
        ((sol.w_cont.norm.pow 2).integrableOn_Icc.const_mul (2 * β₀ + 1))
    have hgr := PaperLib.Analysis.ODE.GronwallToolbox.gronwall_integral_const
      (u := fun t ↦ ‖sol.w t‖ ^ 2) (β := fun _ ↦ 2 * β₀ + 1)
      (a := 0) (b := T) (c := ‖c₀Hat‖ ^ 2 + Fmax * T) hT.le
      intervalIntegrable_const (Filter.Eventually.of_forall fun _ ↦ by positivity) hβu
      fun t ht ↦ by
        have hpos_int : 0 ≤ ∫ r in (0 : ℝ)..t,
            (μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2 +
              K₂ * ‖derivModeOdd L₁ L₂ h 1 (sol.u r)‖ ^ 2 +
              (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 (sol.u r)‖ ^ 2) :=
          intervalIntegral.integral_nonneg ht.1 fun r _ ↦ by positivity
        rw [intervalIntegral.integral_const_mul]
        linarith [henergy_ineq t ht]
    intro t ht
    refine (hgr t ht).trans ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hexp : Real.exp (t * (2 * β₀ + 1)) ≤ Real.exp ((2 * β₀ + 1) * T) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2])
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hdiff_bound : ∫ r in Ioo 0 T,
      (μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2 +
        K₂ * ‖derivModeOdd L₁ L₂ h 1 (sol.u r)‖ ^ 2 +
        (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 (sol.u r)‖ ^ 2) ≤ C₁ := by
    have hT_ineq := henergy_ineq T ⟨hT.le, le_rfl⟩
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hT_ineq
    have hw_int_le : ∫ r in Ioo 0 T, ‖sol.w r‖ ^ 2 ≤ T * C₀ := by
      calc ∫ r in Ioo 0 T, ‖sol.w r‖ ^ 2
        _ ≤ ∫ _r in Ioo 0 T, C₀ :=
            setIntegral_mono_ae_restrict hw2_int
              (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C₀))
              ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
                hw_bound r (Ioo_subset_Icc_self hr))
        _ = T * C₀ := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hT.le), sub_zero]
    have hwn : 0 ≤ ‖sol.w T‖ ^ 2 := sq_nonneg _
    dsimp only [C₁]
    nlinarith
  exact ⟨hw_bound, hdiff_bound⟩

/-- Existence of a $\mu$-regularized modal parabolic strong solution `MuRegModalSol` on $[0, T]$
for every $\mu > 0$. -/
theorem exists_muRegModalSol
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {K₂ K₃ μ T : ℝ} (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (hμ : 0 < μ) (hT : 0 < T)
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀) (hc₀_per : IsBoxPeriodic L₁ L₂ h c₀)
    (hc₀_odd : IsOddInZ c₀) (hs : MemPeriodicDomainHk L₁ L₂ h 2 s)
    (hs_per : IsBoxPeriodic L₁ L₂ h s) (hs_odd : IsOddInZ s) :
    Nonempty (MuRegModalSol hinit hV K₂ K₃ μ T c₀ s
      hc₀ hc₀_per hc₀_odd hs hs_per hs_odd) := by
  obtain ⟨Mh, M3, hMh_nn, hM3_nn, hMh, hM3⟩ := exists_uniform_velHat_bounds hinit hV
  let c₀Hat : PerOddH :=
    ofPeriodicOddHk hinit.1 hinit.2.1 hinit.2.2.1 2 c₀ hc₀
      (isAeBoxPeriodicOnExt_of_isBoxPeriodic hc₀_per) hc₀_odd
  let sHat : PerOddH :=
    ofPeriodicOddHk hinit.1 hinit.2.1 hinit.2.2.1 2 s hs
      (isAeBoxPeriodicOnExt_of_isBoxPeriodic hs_per) hs_odd
  let ι : PerOddH →L[ℝ] PerOddH := embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3)
  let A : ℝ → PerOddH →L[ℝ] StrongDual ℝ PerOddH := parabolicOp hinit hV K₂ K₃ μ
  let f : ℝ → StrongDual ℝ PerOddH :=
    fun t ↦ ι.gelfandDual ((1 / h) • velU3Hat hinit hV t + sHat)
  obtain ⟨u, w, hu_lp, hu'_lp, hwd, hw_cont, hae, hw0⟩ :=
    exists_parabolic_gelfand_sol hinit hV hK₂ hK₃ hμ hT hMh hM3 c₀Hat sHat
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let dtCHat : ℝ → PerOddH := muRegDtCHat hinit hV K₂ K₃ μ sHat u
  have hdt_memLp : MemLp dtCHat 2 (volume.restrict (Ioo 0 T)) :=
    memLp_muRegDtCHat hinit hV hT hMh_nn hM3_nn hMh hM3 sHat hu_lp
  have hmodal_int : ∀ t ∈ Icc 0 T,
      embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w t) -
        embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w 0) =
      ∫ r in (0 : ℝ)..t, dtCHat r := by
    intro t ht
    apply ext_inner_right ℝ
    intro v
    have hz_wd : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun _ ↦ ι.gelfandDual (ι v)) (fun _ ↦ (0 : StrongDual ℝ PerOddH)) 1 :=
      TauCeti.hasWeakLineDerivOn_const _
    have hpair := hwd.inner_sub_inner_eq_integral_of_gelfandDual hz_wd hu_lp hu'_lp
      (memLp_const v) (memLp_const 0) hw_cont continuousOn_const hae Filter.EventuallyEq.rfl
      ⟨le_rfl, hT.le⟩ ht
    simp only [zero_apply, add_zero] at hpair
    have hlhs : ⟪embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w t) -
        embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w 0), v⟫ =
        ⟪w t, ι v⟫ - ⟪w 0, ι v⟫ := by
      rw [inner_sub_left, ← inner_embedPerOdd_right L₁ L₂ h (by omega : 1 ≤ 2),
        ← inner_embedPerOdd_right L₁ L₂ h (by omega : 1 ≤ 2),
        embedPerOdd_one_two_eq_two_three L₁ L₂ h v]
    have hdt_int : IntegrableOn dtCHat (Ioc 0 t) volume :=
      (IntegrableOn.congr_set_ae (hdt_memLp.integrable one_le_two) Ioo_ae_eq_Ioc.symm).mono_set
        (Ioc_subset_Ioc_right ht.2)
    have hrhs : ∫ r in (0 : ℝ)..t, (f r - A r (u r)) v = ⟪∫ r in (0 : ℝ)..t, dtCHat r, v⟫ := by
      have hcongr : ∀ r, (f r - A r (u r)) v = ⟪dtCHat r, v⟫ := fun r ↦ by
        rw [sub_apply]
        dsimp only [f, A, dtCHat]
        rw [ContinuousLinearMap.gelfandDual_apply]
        exact parabolic_rhs_sub_op_eq_inner_muRegDtCHat hinit hV K₂ K₃ μ sHat u r v
      simp_rw [hcongr]
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      have hcomm := (innerSL ℝ v).integral_comp_comm hdt_int
      simp only [innerSL_apply_apply] at hcomm
      rw [real_inner_comm]
      have hcomm' : ∫ a in Ioc 0 t, ⟪dtCHat a, v⟫ = ∫ a in Ioc 0 t, ⟪v, dtCHat a⟫ := by
        congr 1; funext a; exact real_inner_comm v (dtCHat a)
      rw [hcomm', hcomm]
    rw [hlhs, hpair, hrhs]
  exact ⟨⟨u, w, dtCHat, hu_lp, hdt_memLp, hw_cont, hae, hw0, fun _ ↦ rfl, hmodal_int⟩⟩

/-- Existence of a $\mu$-regularized modal parabolic strong solution on $[0, T]$ with
$\mu$-independent energy constants `C₀, C₁`. -/
theorem exists_muRegModalSol_uniform
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {K₂ K₃ T : ℝ} (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (hT : 0 < T)
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀) (hc₀_per : IsBoxPeriodic L₁ L₂ h c₀)
    (hc₀_odd : IsOddInZ c₀) (hs : MemPeriodicDomainHk L₁ L₂ h 2 s)
    (hs_per : IsBoxPeriodic L₁ L₂ h s) (hs_odd : IsOddInZ s) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ μ : ℝ, 0 < μ →
        ∃ sol : MuRegModalSol hinit hV K₂ K₃ μ T c₀ s
            hc₀ hc₀_per hc₀_odd hs hs_per hs_odd,
          (∀ t ∈ Icc 0 T, ‖sol.w t‖ ^ 2 ≤ C₀) ∧
          ∫ r in Ioo 0 T,
            (μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2 +
              K₂ * ‖derivModeOdd L₁ L₂ h 1 (sol.u r)‖ ^ 2 +
              (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 (sol.u r)‖ ^ 2) ≤ C₁ := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hbounds⟩ :=
    exists_muRegModalSol_energy_bounds hinit hV hK₂ hK₃ hT hc₀ hc₀_per hc₀_odd hs hs_per hs_odd
  refine ⟨C₀, C₁, hC₀, hC₁, fun μ hμ ↦ ?_⟩
  let sol := Classical.choice
    (exists_muRegModalSol hinit hV hK₂ hK₃ hμ hT hc₀ hc₀_per hc₀_odd hs hs_per hs_odd)
  exact ⟨sol, hbounds hμ sol⟩

end ParabolicExistence

/-! ### Reusable weak time-derivative transfer and physical $\mu$-regularized reconstruction -/

section PhysicalReconstruction

/-- Parseval pairing on `periodicBox`: for any $u \in \mathrm{PerH}$ at order $0$ and any
$\varphi \in L^2(\Omega)$, $\int_\Omega \mathrm{toPhys}_0(u) \varphi =
|\Omega| \langle u, \widehat{\varphi} \rangle$. -/
theorem setIntegral_periodicBox_toPhys_mul_memLp {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (u : PerH)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    ∫ x in periodicBox L₁ L₂ h, toPhys L₁ L₂ h hL₁ hL₂ hh 0 u x * φ x =
      boxVol L₁ L₂ h *
        ⟪u, PerH.ofSummable (boxFourierCoeff L₁ L₂ h φ)
          (hasSum_sq_boxFourierCoeff hL₁ hL₂ hh hφ).summable
          (boxFourierCoeff_neg L₁ L₂ h φ)⟫ := by
  have hu : MemLp (toPhys L₁ L₂ h hL₁ hL₂ hh 0 u) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      (memPeriodicDomainHk_toPhys hL₁ hL₂ hh 0 u).1
  have hp := hasSum_inner_boxFourierCoeff hL₁ hL₂ hh hu hφ
  simp_rw [boxFourierCoeff_toPhys, modeCoeff_zero] at hp
  have htsum := hp.tsum_eq
  rw [inner_PerH]
  simp only [PerH.ofSummable_apply]
  have hpos := boxVol_pos hL₁ hL₂ hh
  calc ∫ x in periodicBox L₁ L₂ h, toPhys L₁ L₂ h hL₁ hL₂ hh 0 u x * φ x
    _ = boxVol L₁ L₂ h * ((boxVol L₁ L₂ h)⁻¹ *
          ∫ x in periodicBox L₁ L₂ h, toPhys L₁ L₂ h hL₁ hL₂ hh 0 u x * φ x) := by
        field_simp [hpos.ne']
    _ = boxVol L₁ L₂ h * ∑' k, (starRingEnd ℂ (u.1 k) * boxFourierCoeff L₁ L₂ h φ k).re := by
        rw [← htsum]

/-- **Modal-to-physical weak time-derivative criterion** (reused for both $\mu > 0$ and $\mu = 0$):
if `w : ℝ → PerOddH` ($H^2$) and `dtCHat : ℝ → PerOddH` ($H^1$) satisfy the $H^1$ Bochner integral
identity on $[0, T]$ with `c t =ᵐ[box] toPhys 2 (w t)` and `dtC t = toPhys 1 (dtCHat t)`, then
`HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T c dtC`. -/
theorem perHasScalarWeakTimeDerivOn_of_modal_integral {L₁ L₂ h T : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {w dtCHat : ℝ → PerOddH}
    {c dtC : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdt_lp : MemLp dtCHat 2 (volume.restrict (Ioo 0 T)))
    (hmodal : ∀ t ∈ Icc 0 T,
      embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w t) -
        embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w 0) =
      ∫ r in (0 : ℝ)..t, dtCHat r)
    (hc_ae : ∀ t ∈ Icc 0 T,
      c t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hL₁ hL₂ hh 2 (perOddToPerH (w t)))
    (hdtC_ae : ∀ t ∈ Icc 0 T,
      dtC t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hL₁ hL₂ hh 1 (perOddToPerH (dtCHat t))) :
    HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T c dtC := by
  intro t ht φ hφ
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let φHat : PerH := PerH.ofSummable (boxFourierCoeff L₁ L₂ h φ)
    (hasSum_sq_boxFourierCoeff hL₁ hL₂ hh hφ).summable
    (boxFourierCoeff_neg L₁ L₂ h φ)
  let L : PerOddH →L[ℝ] ℝ :=
    boxVol L₁ L₂ h • ((innerSL ℝ φHat).comp
      ((embedPerH L₁ L₂ h (Nat.zero_le 1)).comp perOddToPerH.toContinuousLinearMap))
  have hdt_int_Ioc : IntegrableOn dtCHat (Ioc 0 t) volume :=
    (IntegrableOn.congr_set_ae (hdt_lp.integrable one_le_two) Ioo_ae_eq_Ioc.symm).mono_set
      (Ioc_subset_Ioc_right ht.2)
  have hdt_int_Icc : IntegrableOn dtCHat (Icc 0 t) volume :=
    hdt_int_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm
  have hpair_dt (s : ℝ) (hs : s ∈ Icc 0 T) :
      ∫ x in periodicBox L₁ L₂ h, dtC s x * φ x = L (dtCHat s) := by
    have h1 : dtC s =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hL₁ hL₂ hh 0 (embedPerH L₁ L₂ h (Nat.zero_le 1) (perOddToPerH (dtCHat s))) :=
      (hdtC_ae s hs).trans (toPhys_embedPerH_ae_eq_box hL₁ hL₂ hh (Nat.zero_le 1) _).symm
    rw [integral_congr_ae (h1.mono fun x hx ↦ congrArg (· * φ x) hx),
      setIntegral_periodicBox_toPhys_mul_memLp hL₁ hL₂ hh _ hφ]
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm]
  have hL_int : IntegrableOn (fun s ↦ L (dtCHat s)) (Icc 0 t) volume :=
    L.integrable_comp hdt_int_Icc
  have hint_goal : IntegrableOn (fun s ↦ ∫ x in periodicBox L₁ L₂ h, dtC s x * φ x)
      (Icc 0 t) volume :=
    hL_int.congr_fun (fun s hs ↦ (hpair_dt s ⟨hs.1, hs.2.trans ht.2⟩).symm) measurableSet_Icc
  refine ⟨hint_goal, ?_⟩
  have hsub_ae : (fun x ↦ c t x - c 0 x) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      toPhys L₁ L₂ h hL₁ hL₂ hh 0
        (embedPerH L₁ L₂ h (Nat.zero_le 1)
          (perOddToPerH (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w t) -
            embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w 0)))) := by
    have hwt : c t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hL₁ hL₂ hh 0
          (embedPerH L₁ L₂ h (Nat.zero_le 1)
            (perOddToPerH (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w t)))) := by
      refine (hc_ae t ht).trans ?_
      rw [perOddToPerH_embedPerOdd, embedPerH_comp]
      exact (toPhys_embedPerH_ae_eq_box hL₁ hL₂ hh (Nat.zero_le 2) _).symm
    have hw0 : c 0 =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hL₁ hL₂ hh 0
          (embedPerH L₁ L₂ h (Nat.zero_le 1)
            (perOddToPerH (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w 0)))) := by
      refine (hc_ae 0 ⟨le_rfl, ht.1.trans ht.2⟩).trans ?_
      rw [perOddToPerH_embedPerOdd, embedPerH_comp]
      exact (toPhys_embedPerH_ae_eq_box hL₁ hL₂ hh (Nat.zero_le 2) _).symm
    have hdiff := hwt.sub hw0
    refine hdiff.trans ?_
    simp only [map_sub]
    exact (toPhys_sub_ae_eq_box hL₁ hL₂ hh 0 _ _).symm
  have hlhs : ∫ x in periodicBox L₁ L₂ h, (c t x - c 0 x) * φ x =
      L (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w t) -
        embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w 0)) := by
    rw [integral_congr_ae (hsub_ae.mono fun x hx ↦ congrArg (· * φ x) hx),
      setIntegral_periodicBox_toPhys_mul_memLp hL₁ hL₂ hh _ hφ]
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm]
  rw [hlhs, hmodal t ht, intervalIntegral.integral_of_le ht.1,
    ← L.integral_comp_comm hdt_int_Ioc, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦
    (hpair_dt s ⟨hs.1, hs.2.trans ht.2⟩).symm

variable {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
  {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
  {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
  {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
  {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}

/-- Physical concentration field reconstructed from a `MuRegModalSol`. -/
def MuRegModalSol.cPhys
    {hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀}
    {hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps}
    {K₂ K₃ μ T : ℝ} {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    {hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀} {hc₀_per : IsBoxPeriodic L₁ L₂ h c₀}
    {hc₀_odd : IsOddInZ c₀} {hs : MemPeriodicDomainHk L₁ L₂ h 2 s}
    {hs_per : IsBoxPeriodic L₁ L₂ h s} {hs_odd : IsOddInZ s}
    (sol : MuRegModalSol hinit hV K₂ K₃ μ T c₀ s hc₀ hc₀_per hc₀_odd hs hs_per hs_odd)
    (t : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  if t = 0 then c₀ else perFourierEval L₁ L₂ h 2 (perOddToPerH (sol.w t))

/-- Physical concentration time derivative reconstructed from a `MuRegModalSol`. -/
def MuRegModalSol.dtCPhys
    {hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀}
    {hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps}
    {K₂ K₃ μ T : ℝ} {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    {hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀} {hc₀_per : IsBoxPeriodic L₁ L₂ h c₀}
    {hc₀_odd : IsOddInZ c₀} {hs : MemPeriodicDomainHk L₁ L₂ h 2 s}
    {hs_per : IsBoxPeriodic L₁ L₂ h s} {hs_odd : IsOddInZ s}
    (sol : MuRegModalSol hinit hV K₂ K₃ μ T c₀ s hc₀ hc₀_per hc₀_odd hs hs_per hs_odd)
    (t : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1 (perOddToPerH (sol.dtCHat t))

@[simp] theorem MuRegModalSol.cPhys_zero
    {hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀}
    {hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps}
    {K₂ K₃ μ T : ℝ} {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    {hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀} {hc₀_per : IsBoxPeriodic L₁ L₂ h c₀}
    {hc₀_odd : IsOddInZ c₀} {hs : MemPeriodicDomainHk L₁ L₂ h 2 s}
    {hs_per : IsBoxPeriodic L₁ L₂ h s} {hs_odd : IsOddInZ s}
    (sol : MuRegModalSol hinit hV K₂ K₃ μ T c₀ s hc₀ hc₀_per hc₀_odd hs hs_per hs_odd) :
    sol.cPhys 0 = c₀ := by
  simp [MuRegModalSol.cPhys]

theorem MuRegModalSol.cPhys_ae_eq_toPhys_box
    {hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀}
    {hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps}
    {K₂ K₃ μ T : ℝ} {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    {hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀} {hc₀_per : IsBoxPeriodic L₁ L₂ h c₀}
    {hc₀_odd : IsOddInZ c₀} {hs : MemPeriodicDomainHk L₁ L₂ h 2 s}
    {hs_per : IsBoxPeriodic L₁ L₂ h s} {hs_odd : IsOddInZ s}
    (sol : MuRegModalSol hinit hV K₂ K₃ μ T c₀ s hc₀ hc₀_per hc₀_odd hs hs_per hs_odd)
    (t : ℝ) :
    sol.cPhys t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 2 (perOddToPerH (sol.w t)) := by
  by_cases ht : t = 0
  · subst ht
    rw [sol.cPhys_zero, sol.w_zero, perOddToPerH_ofPeriodicOddHk]
    exact (toPhys_ofPeriodicHk_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 2 c₀ hc₀
      (isAeBoxPeriodicOnExt_of_isBoxPeriodic hc₀_per)).symm
  · simp only [MuRegModalSol.cPhys, ht, ↓reduceIte]
    exact (toPhys_ae_eq_fourierEval_box hinit.1 hinit.2.1 hinit.2.2.1 le_rfl _).symm

theorem MuRegModalSol.cPhys_ae_eq_toPhys_ext
    {hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀}
    {hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps}
    {K₂ K₃ μ T : ℝ} {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    {hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀} {hc₀_per : IsBoxPeriodic L₁ L₂ h c₀}
    {hc₀_odd : IsOddInZ c₀} {hs : MemPeriodicDomainHk L₁ L₂ h 2 s}
    {hs_per : IsBoxPeriodic L₁ L₂ h s} {hs_odd : IsOddInZ s}
    (sol : MuRegModalSol hinit hV K₂ K₃ μ T c₀ s hc₀ hc₀_per hc₀_odd hs hs_per hs_odd)
    (t : ℝ) :
    sol.cPhys t =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)]
      toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 2 (perOddToPerH (sol.w t)) := by
  by_cases ht : t = 0
  · subst ht
    rw [sol.cPhys_zero, sol.w_zero, perOddToPerH_ofPeriodicOddHk]
    exact (toPhys_ofPeriodicHk_ae_eq_ext hinit.1 hinit.2.1 hinit.2.2.1 2 c₀ hc₀
      (isAeBoxPeriodicOnExt_of_isBoxPeriodic hc₀_per)).symm
  · simp only [MuRegModalSol.cPhys, ht, ↓reduceIte]
    exact (toPhys_ae_eq_fourierEval_ext hinit.1 hinit.2.1 hinit.2.2.1 le_rfl _).symm

/-- Complete verification of all physical regularity, integrability, weak time-derivative, and
a.e. $\mu$-regularized shifted concentration PDE residual clauses for `MuRegModalSol`. -/
theorem MuRegModalSol.physical_clauses
    {hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀}
    {hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps}
    {K₂ K₃ μ T : ℝ} {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    {hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀} {hc₀_per : IsBoxPeriodic L₁ L₂ h c₀}
    {hc₀_odd : IsOddInZ c₀} {hs : MemPeriodicDomainHk L₁ L₂ h 2 s}
    {hs_per : IsBoxPeriodic L₁ L₂ h s} {hs_odd : IsOddInZ s}
    (sol : MuRegModalSol hinit hV K₂ K₃ μ T c₀ s hc₀ hc₀_per hc₀_odd hs hs_per hs_odd) :
    (∀ t ∈ Icc 0 T, IsBoxPeriodic L₁ L₂ h (sol.cPhys t) ∧ IsOddInZ (sol.cPhys t)) ∧
    (∀ t ∈ Icc 0 T, MemPeriodicDomainHk L₁ L₂ h 2 (sol.cPhys t)) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      MemPeriodicDomainHk L₁ L₂ h 3 (sol.cPhys t) ∧
      MemPeriodicDomainHk L₁ L₂ h 1 (sol.dtCPhys t)) ∧
    IntegrableOn (fun t : ℝ ↦ domainHkNormSq (periodicBox L₁ L₂ h) 3 (sol.cPhys t))
      (Icc 0 T) volume ∧
    IntegrableOn (fun t : ℝ ↦ domainHkNormSq (periodicBox L₁ L₂ h) 1 (sol.dtCPhys t))
      (Icc 0 T) volume ∧
    HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T sol.cPhys sol.dtCPhys ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      (fun x ↦ sol.dtCPhys t x +
        weakConvect3D (periodicBox L₁ L₂ h) (uh t)
          (weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uh t)) (sol.cPhys t) x -
        (1 / h) * weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uh t) x -
        (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
            (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (sol.cPhys t)) x +
          K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (sol.cPhys t)) x) -
        μ * weakPartialDeriv (periodicBox L₁ L₂ h) 0
          (weakPartialDeriv (periodicBox L₁ L₂ h) 0 (sol.cPhys t)) x - s x)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0) := by
  have hIoo_ae : (Ioo 0 T : Set ℝ) =ᵐ[volume] Icc 0 T := Ioo_ae_eq_Icc
  have hrestrict_eq : volume.restrict (Ioo 0 T) = volume.restrict (Icc 0 T) :=
    Measure.restrict_congr_set hIoo_ae
  have hae_Icc : (fun t ↦ embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) (sol.u t))
      =ᵐ[volume.restrict (Icc 0 T)] sol.w := by
    rw [← hrestrict_eq]; exact sol.u_ae_eq_w
  have hper_odd : ∀ t ∈ Icc 0 T,
      IsBoxPeriodic L₁ L₂ h (sol.cPhys t) ∧ IsOddInZ (sol.cPhys t) := by
    intro t _
    by_cases ht0 : t = 0
    · subst ht0; rw [sol.cPhys_zero]; exact ⟨hc₀_per, hc₀_odd⟩
    · simp only [MuRegModalSol.cPhys, ht0, ↓reduceIte]
      exact ⟨isBoxPeriodic_perFourierEval hinit.1 hinit.2.1 hinit.2.2.1 2 _,
        isOddInZ_perFourierEval 2 _⟩
  have hmem2 : ∀ t ∈ Icc 0 T, MemPeriodicDomainHk L₁ L₂ h 2 (sol.cPhys t) := by
    intro t _
    by_cases ht0 : t = 0
    · subst ht0; rw [sol.cPhys_zero]; exact hc₀
    · simp only [MuRegModalSol.cPhys, ht0, ↓reduceIte]
      exact memPeriodicDomainHk_fourierEval hinit.1 hinit.2.1 hinit.2.2.1 le_rfl _
  have hc3_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      sol.cPhys t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 3 (perOddToPerH (sol.u t)) ∧
      sol.cPhys t =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 3 (perOddToPerH (sol.u t)) := by
    filter_upwards [hae_Icc] with t ht
    have hbox : sol.cPhys t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 3 (perOddToPerH (sol.u t)) := by
      refine (sol.cPhys_ae_eq_toPhys_box t).trans ?_
      rw [← ht, perOddToPerH_embedPerOdd]
      exact toPhys_embedPerH_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 (by omega) _
    have hext : sol.cPhys t =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 3 (perOddToPerH (sol.u t)) := by
      refine (sol.cPhys_ae_eq_toPhys_ext t).trans ?_
      rw [← ht, perOddToPerH_embedPerOdd]
      exact toPhys_embedPerH_ae_eq_ext hinit.1 hinit.2.1 hinit.2.2.1 (by omega) _
    exact ⟨hbox, hext⟩
  have hmem3_1 : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MemPeriodicDomainHk L₁ L₂ h 3 (sol.cPhys t) ∧
      MemPeriodicDomainHk L₁ L₂ h 1 (sol.dtCPhys t) := by
    filter_upwards [hc3_ae] with t ⟨hbox, hext⟩
    have hm3 := memPeriodicDomainHk_toPhys hinit.1 hinit.2.1 hinit.2.2.1 3 (perOddToPerH (sol.u t))
    exact ⟨⟨hm3.1.congr_ae hbox.symm, hm3.2.congr_ae hext.symm⟩,
      memPeriodicDomainHk_toPhys hinit.1 hinit.2.1 hinit.2.2.1 1 (perOddToPerH (sol.dtCHat t))⟩
  have hu_lp_Icc : MemLp sol.u 2 (volume.restrict (Icc 0 T)) := by
    rw [← hrestrict_eq]
    exact sol.u_memLp
  have hdt_lp_Icc : MemLp sol.dtCHat 2 (volume.restrict (Icc 0 T)) := by
    rw [← hrestrict_eq]
    exact sol.dtCHat_memLp
  have hint3 : IntegrableOn (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) 3 (sol.cPhys t))
      (Icc 0 T) volume := by
    have hsq : IntegrableOn (fun t ↦ ‖perOddToPerH (sol.u t)‖ ^ 2) (Icc 0 T) volume :=
      (memLp_two_iff_integrable_sq_norm
        (perOddToPerH.continuous.comp_aestronglyMeasurable hu_lp_Icc.aestronglyMeasurable)).1
        (perOddToPerH.toContinuousLinearMap.comp_memLp' hu_lp_Icc)
    refine (integrableOn_domainHkNormSq_toPhys hinit.1 hinit.2.1 hinit.2.2.1 3
      (perOddToPerH.continuous.comp_aestronglyMeasurable hu_lp_Icc.aestronglyMeasurable)
      hsq).congr_fun_ae ?_
    filter_upwards [hc3_ae] with t ⟨hbox, _⟩
    exact domainHkNormSq_congr_ae hbox.symm
  have hint1 : IntegrableOn (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) 1 (sol.dtCPhys t))
      (Icc 0 T) volume := by
    have hsq : IntegrableOn (fun t ↦ ‖perOddToPerH (sol.dtCHat t)‖ ^ 2) (Icc 0 T) volume :=
      (memLp_two_iff_integrable_sq_norm
        (perOddToPerH.continuous.comp_aestronglyMeasurable hdt_lp_Icc.aestronglyMeasurable)).1
        (perOddToPerH.toContinuousLinearMap.comp_memLp' hdt_lp_Icc)
    exact integrableOn_domainHkNormSq_toPhys hinit.1 hinit.2.1 hinit.2.2.1 1
      (perOddToPerH.continuous.comp_aestronglyMeasurable hdt_lp_Icc.aestronglyMeasurable) hsq
  have hwt : HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T sol.cPhys sol.dtCPhys :=
    perHasScalarWeakTimeDerivOn_of_modal_integral hinit.1 hinit.2.1 hinit.2.2.1
      sol.dtCHat_memLp sol.modal_integral (fun t _ ↦ sol.cPhys_ae_eq_toPhys_box t)
      (fun _ _ ↦ Filter.EventuallyEq.rfl)
  have hpde : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (fun x ↦ sol.dtCPhys t x +
        weakConvect3D (periodicBox L₁ L₂ h) (uh t)
          (weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uh t)) (sol.cPhys t) x -
        (1 / h) * weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uh t) x -
        (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
            (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (sol.cPhys t)) x +
          K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (sol.cPhys t)) x) -
        μ * weakPartialDeriv (periodicBox L₁ L₂ h) 0
          (weakPartialDeriv (periodicBox L₁ L₂ h) 0 (sol.cPhys t)) x - s x)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hc3_ae] with t ht ⟨hbox, _⟩
    let sHat : PerOddH :=
      ofPeriodicOddHk hinit.1 hinit.2.1 hinit.2.2.1 2 s hs
        (isAeBoxPeriodicOnExt_of_isBoxPeriodic hs_per) hs_odd
    have hbaro : u3 t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uh t) :=
      hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht.1
    have hd1 (j : Fin 3) :
        weakPartialDeriv (periodicBox L₁ L₂ h) j (sol.cPhys t)
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 2
          (derivMode L₁ L₂ h j (perOddToPerH (sol.u t))) := by
      rw [weakPartialDeriv_congr_ae j hbox]
      exact weakPartialDeriv_toPhys_box_ae_eq hinit.1 hinit.2.1 hinit.2.2.1 2 j _
    have hd2 (j : Fin 3) :
        weakPartialDeriv (periodicBox L₁ L₂ h) j
            (weakPartialDeriv (periodicBox L₁ L₂ h) j (sol.cPhys t))
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
          (perOddToPerH (lapModeOdd L₁ L₂ h j (sol.u t))) := by
      rw [weakPartialDeriv_congr_ae j (hd1 j)]
      exact weakPartialDeriv_toPhys_box_ae_eq hinit.1 hinit.2.1 hinit.2.2.1 1 j _
    have hconv_ae :
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
          (perOddToPerH (convOddH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
            (velUhHat hinit hV t 0) (velUhHat hinit hV t 1) (velU3Hat hinit hV t) (sol.u t)))
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        weakConvect3D (periodicBox L₁ L₂ h) (uh t)
          (weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uh t)) (sol.cPhys t) := by
      rw [perOddToPerH_convOddH1]
      let m0 : PerH := mulH2L2 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 (vel3Hat hinit hV t 0)
        (embedPerH L₁ L₂ h (Nat.zero_le 2) (derivMode L₁ L₂ h 0 (perOddToPerH (sol.u t))))
      let m1 : PerH := mulH2L2 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 (vel3Hat hinit hV t 1)
        (embedPerH L₁ L₂ h (Nat.zero_le 2) (derivMode L₁ L₂ h 1 (perOddToPerH (sol.u t))))
      let m2 : PerH := mulH2L2 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 (vel3Hat hinit hV t 2)
        (embedPerH L₁ L₂ h (Nat.zero_le 2) (derivMode L₁ L₂ h 2 (perOddToPerH (sol.u t))))
      have hterm (j : Fin 3) :
          toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 0
            (mulH2L2 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 (vel3Hat hinit hV t j)
              (embedPerH L₁ L₂ h (Nat.zero_le 2)
                (derivMode L₁ L₂ h j (perOddToPerH (sol.u t)))))
            =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
          fun x ↦ perFourierEval L₁ L₂ h 2 (vel3Hat hinit hV t j) x *
            weakPartialDeriv (periodicBox L₁ L₂ h) j (sol.cPhys t) x := by
        refine (toPhys_mulH2L2_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 _ _).trans ?_
        filter_upwards [toPhys_embedPerH_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1
            (Nat.zero_le 2) (derivMode L₁ L₂ h j (perOddToPerH (sol.u t))),
          hd1 j] with x hx1 hx2
        rw [hx1, hx2]
      have hstep0 :
          toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
            (convH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV t 0))
                (perEvenToPerH (velUhHat hinit hV t 1))
                (perOddToPerH (velU3Hat hinit hV t))) (perOddToPerH (sol.u t)))
            =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
          toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 0 (m0 + m1 + m2) := by
        refine (toPhys_embedPerH_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1
          (Nat.zero_le 1) _).symm.trans ?_
        have heq_m : embedPerH L₁ L₂ h (Nat.zero_le 1)
            (convH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV t 0))
                (perEvenToPerH (velUhHat hinit hV t 1))
                (perOddToPerH (velU3Hat hinit hV t))) (perOddToPerH (sol.u t))) =
            m0 + m1 + m2 := by
          simp only [convH1_def, Fin.sum_univ_three, map_add,
            embedPerH_mulH2H1 hinit.1 hinit.2.1 hinit.2.2.1,
            embedPerH_comp, velVec_zero, velVec_one, velVec_two, vel3Hat_zero, vel3Hat_one,
            vel3Hat_two, m0, m1, m2]
        rw [heq_m]
      refine hstep0.trans ?_
      filter_upwards [toPhys_add_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 0 (m0 + m1) m2,
        toPhys_add_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 0 m0 m1,
        hterm 0, hterm 1, hterm 2,
        fourierEval_vel3Hat_ae_eq_box hinit hV ht.1 0,
        fourierEval_vel3Hat_ae_eq_box hinit hV ht.1 1,
        fourierEval_vel3Hat_ae_eq_box hinit hV ht.1 2, hbaro]
        with x ha1 ha2 ht0 ht1 ht2 hv0 hv1 hv2 hbx
      simp only [Pi.add_apply] at ha1 ha2
      rw [ha1, ha2, ht0, ht1, ht2, hv0, hv1, hv2, hbx, weakConvect3D_apply]
    have hrhs_ae :
        toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
          (perOddToPerH (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
            ((1 / h) • velU3Hat hinit hV t + sHat)))
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        fun x ↦ (1 / h) * weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) (uh t) x + s x := by
      rw [perOddToPerH_embedPerOdd]
      refine (toPhys_embedPerH_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1
        (by omega : 1 ≤ 2) _).trans ?_
      simp only [map_add, map_smul]
      let v3H : PerH := perOddToPerH (velU3Hat hinit hV t)
      let sH : PerH := perOddToPerH sHat
      filter_upwards [toPhys_add_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 2 ((1 / h) • v3H) sH,
        toPhys_smul_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 2 (1 / h) v3H,
        toPhys_velU3Hat_ae_eq_box hinit hV ht.1, hbaro,
        toPhys_ofPeriodicHk_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 2 s hs
          (isAeBoxPeriodicOnExt_of_isBoxPeriodic hs_per)] with x ha hs1 hu3 hbx hsx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs1
      have hsx' : toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 2 sH x = s x := hsx
      rw [ha, hs1, hu3, hbx, hsx']
    have hdt_exp :
        sol.dtCPhys t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        fun x ↦
          -toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
            (perOddToPerH (convOddH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
              (velUhHat hinit hV t 0) (velUhHat hinit hV t 1) (velU3Hat hinit hV t) (sol.u t))) x +
          toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
            (perOddToPerH (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
              ((1 / h) • velU3Hat hinit hV t + sHat))) x +
          μ * toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
            (perOddToPerH (lapModeOdd L₁ L₂ h 0 (sol.u t))) x +
          K₂ * toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
            (perOddToPerH (lapModeOdd L₁ L₂ h 1 (sol.u t))) x +
          K₃ * toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1
            (perOddToPerH (lapModeOdd L₁ L₂ h 2 (sol.u t))) x := by
      change toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1 (perOddToPerH (sol.dtCHat t)) =ᵐ[_] _
      rw [sol.dtCHat_eq t, muRegDtCHat]
      rw [map_add, map_add, map_add, map_add, map_neg, map_smul, map_smul, map_smul]
      let pC : PerH := perOddToPerH (convOddH1 L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
        (velUhHat hinit hV t 0) (velUhHat hinit hV t 1) (velU3Hat hinit hV t) (sol.u t))
      let pR : PerH := perOddToPerH (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
        ((1 / h) • velU3Hat hinit hV t + sHat))
      let pL0 : PerH := perOddToPerH (lapModeOdd L₁ L₂ h 0 (sol.u t))
      let pL1 : PerH := perOddToPerH (lapModeOdd L₁ L₂ h 1 (sol.u t))
      let pL2 : PerH := perOddToPerH (lapModeOdd L₁ L₂ h 2 (sol.u t))
      filter_upwards [
        toPhys_add_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 1
          (-pC + pR + μ • pL0 + K₂ • pL1) (K₃ • pL2),
        toPhys_add_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 1
          (-pC + pR + μ • pL0) (K₂ • pL1),
        toPhys_add_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 1 (-pC + pR) (μ • pL0),
        toPhys_add_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 1 (-pC) pR,
        toPhys_smul_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 1 (-1 : ℝ) pC,
        toPhys_smul_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 1 μ pL0,
        toPhys_smul_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 1 K₂ pL1,
        toPhys_smul_ae_eq_box hinit.1 hinit.2.1 hinit.2.2.1 1 K₃ pL2]
        with x ha1 ha2 ha3 ha4 hneg hm0 hm1 hm2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha1 ha2 ha3 ha4 hneg hm0 hm1 hm2
      have hneg' : toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1 (-pC) x =
          -toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 1 pC x := by
        simpa only [neg_one_smul, neg_one_mul] using hneg
      rw [ha1, ha2, ha3, ha4, hneg', hm0, hm1, hm2]
    filter_upwards [hdt_exp, hconv_ae, hrhs_ae, hd2 0, hd2 1, hd2 2]
      with x hdt hc hr hl0 hl1 hl2
    rw [hdt, hc, hr, hl0, hl1, hl2]
    simp only [Pi.zero_apply]
    ring
  exact ⟨hper_odd, hmem2, hmem3_1, hint3, hint1, hwt, hpde⟩

end PhysicalReconstruction

end PaperLib.Analysis.PDE.PrimitiveEquations
