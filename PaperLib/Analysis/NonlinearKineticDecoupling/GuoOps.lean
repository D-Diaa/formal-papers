module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoFreq

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Linearized Grad-Cutoff Boltzmann Operators and Quadratic Expansion

Linearized collision operator $L h = \nu h - K h$ with $K = K_{2,1} + K_{2,2} - K_1$, symmetric
bilinear perturbation operator $\Gamma(g, h)$, weighted $L^2_\nu(\mathbb{R}^d)$ space definitions,
measure-preserving elastic collision geometry helpers, and the quadratic collision expansion
$Q(\mathcal{M} + \sqrt{\mathcal{M}} h) = \sqrt{\mathcal{M}}(-L h + \Gamma(h, h))$
for hard-potential Grad angular-cutoff kernels ($\gamma \in [0, 1]$, $d \ge 2$).
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace SchwartzMap

namespace MeasureTheory

section LinearizedOperators

/-- Angular weight $(1 - s^2)^{(d - 3) / 2}$ on $[-1, 1]$ for polar disintegration of
`sphereSurfaceMeasure d`. -/
noncomputable def gradProfileWeight (d : ℕ) (s : ℝ) : ℝ :=
  (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)

lemma gradProfileWeight_def (d : ℕ) (s : ℝ) :
    gradProfileWeight d s = (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) :=
  rfl

lemma gradProfileWeight_nonneg {d : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ gradProfileWeight d s := by
  have hs1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  exact Real.rpow_nonneg (by linarith) _

/-- Integrated weighted $L^1([-1, 1], (1 - s^2)^{(d - 3) / 2}\, ds)$ norm of an angular profile
$\varphi$. -/
noncomputable def gradProfileL1Norm (d : ℕ) (φ : ℝ → ℝ) : ℝ :=
  sphereAxisConst d * ∫ s in Set.Icc (-1 : ℝ) 1, |φ s| * gradProfileWeight d s

lemma gradProfileL1Norm_def (d : ℕ) (φ : ℝ → ℝ) :
    gradProfileL1Norm d φ =
      sphereAxisConst d * ∫ s in Set.Icc (-1 : ℝ) 1, |φ s| * gradProfileWeight d s :=
  rfl

lemma gradProfileL1Norm_nonneg {d : ℕ} (hd : 2 ≤ d) (φ : ℝ → ℝ) :
    0 ≤ gradProfileL1Norm d φ := by
  refine mul_nonneg (sphereAxisConst_pos hd).le ?_
  refine setIntegral_nonneg measurableSet_Icc fun s hs ↦ ?_
  exact mul_nonneg (abs_nonneg _) (gradProfileWeight_nonneg hs)

lemma gradProfileL1Norm_symCutoffProfile {d : ℕ} (b : ℝ → ℝ) :
    gradProfileL1Norm d (symCutoffProfile b) = gradCutoffConst d b := by
  rw [gradProfileL1Norm, gradCutoffConst_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  rw [abs_of_nonneg (symCutoffProfile_nonneg b s), gradProfileWeight_def]

/-- Hilbert–Schmidt part $K_1 h(v) = c_b \sqrt{\mathcal{M}(v)} \int_{\mathbb{R}^d}
\lVert v - v_* \rVert^\gamma \sqrt{\mathcal{M}(v_*)} h(v_*)\, dv_*$ of the linearized Boltzmann
operator. -/
noncomputable def guoLinearK1 (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gradCutoffConst d b * Real.sqrt (standardMaxwellian d v) *
    ∫ vStar : EuclideanSpace ℝ (Fin d),
      ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar

lemma guoLinearK1_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearK1 d γ b h v =
      gradCutoffConst d b * Real.sqrt (standardMaxwellian d v) *
        ∫ vStar : EuclideanSpace ℝ (Fin d),
          ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar :=
  rfl

/-- First gain part $K_{2,1}^{(\varphi)} h(v)$ of the linearized Boltzmann collision operator
for a general angular profile $\varphi$. -/
noncomputable def guoLinearK2GainProf (d : ℕ) (γ : ℝ) (φ : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ vStar : EuclideanSpace ℝ (Fin d),
    ∫ uω : EuclideanSpace ℝ (Fin d),
      ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
        Real.sqrt (standardMaxwellian d vStar) *
        Real.sqrt (standardMaxwellian d (elasticPostVelStar v vStar uω)) *
        h (elasticPostVel v vStar uω) ∂sphereSurfaceMeasure d

lemma guoLinearK2GainProf_def (d : ℕ) (γ : ℝ) (φ : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearK2GainProf d γ φ h v =
      ∫ vStar : EuclideanSpace ℝ (Fin d),
        ∫ uω : EuclideanSpace ℝ (Fin d),
          ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
            Real.sqrt (standardMaxwellian d vStar) *
            Real.sqrt (standardMaxwellian d (elasticPostVelStar v vStar uω)) *
            h (elasticPostVel v vStar uω) ∂sphereSurfaceMeasure d :=
  rfl

/-- Second gain part $K_{2,2}^{(\varphi)} h(v)$ of the linearized Boltzmann collision operator
for a general angular profile $\varphi$. -/
noncomputable def guoLinearK2StarProf (d : ℕ) (γ : ℝ) (φ : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ vStar : EuclideanSpace ℝ (Fin d),
    ∫ uω : EuclideanSpace ℝ (Fin d),
      ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
        Real.sqrt (standardMaxwellian d vStar) *
        Real.sqrt (standardMaxwellian d (elasticPostVel v vStar uω)) *
        h (elasticPostVelStar v vStar uω) ∂sphereSurfaceMeasure d

lemma guoLinearK2StarProf_def (d : ℕ) (γ : ℝ) (φ : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearK2StarProf d γ φ h v =
      ∫ vStar : EuclideanSpace ℝ (Fin d),
        ∫ uω : EuclideanSpace ℝ (Fin d),
          ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
            Real.sqrt (standardMaxwellian d vStar) *
            Real.sqrt (standardMaxwellian d (elasticPostVel v vStar uω)) *
            h (elasticPostVelStar v vStar uω) ∂sphereSurfaceMeasure d :=
  rfl

/-- Canonical first gain operator $K_{2,1} = K_{2,1}^{(b')}$ with
$b' = \mathrm{symCutoffProfile}\, b$. -/
noncomputable def guoLinearK2Gain (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  guoLinearK2GainProf d γ (symCutoffProfile b) h v

lemma guoLinearK2Gain_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearK2Gain d γ b h v = guoLinearK2GainProf d γ (symCutoffProfile b) h v :=
  rfl

/-- Canonical second gain operator $K_{2,2} = K_{2,2}^{(b')}$ with
$b' = \mathrm{symCutoffProfile}\, b$. -/
noncomputable def guoLinearK2Star (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  guoLinearK2StarProf d γ (symCutoffProfile b) h v

lemma guoLinearK2Star_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearK2Star d γ b h v = guoLinearK2StarProf d γ (symCutoffProfile b) h v :=
  rfl

/-- Linearized Boltzmann integral operator $K = K_{2,1} + K_{2,2} - K_1$. -/
noncomputable def guoLinearK (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  guoLinearK2Gain d γ b h v + guoLinearK2Star d γ b h v - guoLinearK1 d γ b h v

lemma guoLinearK_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearK d γ b h v =
      guoLinearK2Gain d γ b h v + guoLinearK2Star d γ b h v - guoLinearK1 d γ b h v :=
  rfl

/-- Linearized Boltzmann operator $L h = \nu h - K h$. -/
noncomputable def guoLinearL (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  guoCollisionFreq d γ b v * h v - guoLinearK d γ b h v

lemma guoLinearL_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearL d γ b h v = guoCollisionFreq d γ b v * h v - guoLinearK d γ b h v :=
  rfl

/-- Unsymmetrized quadratic Boltzmann perturbation operator $\Gamma_{\mathrm{raw}}(g, h)$. -/
noncomputable def guoGammaRaw (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (g h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ vStar : EuclideanSpace ℝ (Fin d),
    ∫ uω : EuclideanSpace ℝ (Fin d),
      gradCutoffKernel γ (symCutoffProfile b) (v - vStar) uω *
        Real.sqrt (standardMaxwellian d vStar) *
        (g (elasticPostVel v vStar uω) * h (elasticPostVelStar v vStar uω) -
          g v * h vStar) ∂sphereSurfaceMeasure d

/-- Symmetrized quadratic Boltzmann perturbation operator
$\Gamma(g, h) = \frac{1}{2}(\Gamma_{\mathrm{raw}}(g, h) + \Gamma_{\mathrm{raw}}(h, g))$. -/
noncomputable def guoGamma (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (g h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (guoGammaRaw d γ b g h v + guoGammaRaw d γ b h g v) / 2

lemma guoGamma_self (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    guoGamma d γ b h h v = guoGammaRaw d γ b h h v := by
  simp only [guoGamma]; ring

lemma guoGamma_symm (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (g h : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    guoGamma d γ b g h v = guoGamma d γ b h g v := by
  simp only [guoGamma]; ring

lemma guoLinearK1_smul (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (c : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearK1 d γ b (c • h) v = c * guoLinearK1 d γ b h v := by
  simp only [guoLinearK1, Pi.smul_apply, smul_eq_mul]
  have heq : (fun vStar ↦ ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) *
      (c * h vStar)) =
      fun vStar ↦ c * (‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar) := by
    ext vStar; ring
  rw [heq, integral_const_mul]; ring

lemma guoLinearK2GainProf_smul (d : ℕ) (γ : ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearK2GainProf d γ φ (c • h) v = c * guoLinearK2GainProf d γ φ h v := by
  simp only [guoLinearK2GainProf, Pi.smul_apply, smul_eq_mul]
  have heq : ∀ vStar, (fun uω ↦ ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
        Real.sqrt (standardMaxwellian d vStar) *
        Real.sqrt (standardMaxwellian d (elasticPostVelStar v vStar uω)) *
        (c * h (elasticPostVel v vStar uω))) =
      fun uω ↦ c * (‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
        Real.sqrt (standardMaxwellian d vStar) *
        Real.sqrt (standardMaxwellian d (elasticPostVelStar v vStar uω)) *
        h (elasticPostVel v vStar uω)) := fun _ ↦ by ext uω; ring
  simp_rw [heq, integral_const_mul]

lemma guoLinearK2StarProf_smul (d : ℕ) (γ : ℝ) (φ : ℝ → ℝ) (c : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearK2StarProf d γ φ (c • h) v = c * guoLinearK2StarProf d γ φ h v := by
  simp only [guoLinearK2StarProf, Pi.smul_apply, smul_eq_mul]
  have heq : ∀ vStar, (fun uω ↦ ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
        Real.sqrt (standardMaxwellian d vStar) *
        Real.sqrt (standardMaxwellian d (elasticPostVel v vStar uω)) *
        (c * h (elasticPostVelStar v vStar uω))) =
      fun uω ↦ c * (‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
        Real.sqrt (standardMaxwellian d vStar) *
        Real.sqrt (standardMaxwellian d (elasticPostVel v vStar uω)) *
        h (elasticPostVelStar v vStar uω)) := fun _ ↦ by ext uω; ring
  simp_rw [heq, integral_const_mul]

lemma guoLinearK_smul (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (c : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearK d γ b (c • h) v = c * guoLinearK d γ b h v := by
  simp only [guoLinearK, guoLinearK2Gain, guoLinearK2Star, guoLinearK2GainProf_smul,
    guoLinearK2StarProf_smul, guoLinearK1_smul]
  ring

lemma guoLinearL_smul (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (c : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearL d γ b (c • h) v = c * guoLinearL d γ b h v := by
  simp only [guoLinearL, Pi.smul_apply, smul_eq_mul, guoLinearK_smul]; ring

/-- Weighted $L^2_\nu(\mathbb{R}^d)$ membership predicate for velocity perturbations. -/
def guoNuMem (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  AEStronglyMeasurable h volume ∧
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ guoCollisionFreq d γ b v * (h v) ^ 2) volume

/-- Weighted $L^2_\nu(\mathbb{R}^d)$ squared norm $\int_{\mathbb{R}^d} \nu(v) h(v)^2\, dv$. -/
noncomputable def guoNuNormSq (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin d), guoCollisionFreq d γ b v * (h v) ^ 2

lemma guoNuNormSq_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    guoNuNormSq d γ b h =
      ∫ v : EuclideanSpace ℝ (Fin d), guoCollisionFreq d γ b v * (h v) ^ 2 :=
  rfl

lemma guoNuNormSq_nonneg {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ guoNuNormSq d γ b h := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  refine integral_nonneg fun v ↦ mul_nonneg ?_ (sq_nonneg _)
  exact (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd v).1

lemma guoNuMem.mem_l2 {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : guoNuMem d γ b h) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (h v) ^ 2) volume := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  refine (hh.2.const_mul ν₀⁻¹).mono' (hh.1.pow 2) (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ν₀ ≤ guoCollisionFreq d γ b v := by
    have hpow : (1 : ℝ) ≤ (1 + ‖v‖) ^ γ := Real.one_le_rpow (by linarith [norm_nonneg v]) hγ₀
    calc ν₀ = ν₀ * 1 := (mul_one ν₀).symm
      _ ≤ ν₀ * (1 + ‖v‖) ^ γ := mul_le_mul_of_nonneg_left hpow hν₀.le
      _ ≤ guoCollisionFreq d γ b v := (hbd v).1
  calc (h v) ^ 2 = ν₀⁻¹ * (ν₀ * (h v) ^ 2) := by field_simp [hν₀.ne']
    _ ≤ ν₀⁻¹ * (guoCollisionFreq d γ b v * (h v) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (by positivity)

lemma integral_sq_le_inv_nu₀_mul_guoNuNormSq {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ (∀ v, ν₀ ≤ guoCollisionFreq d γ b v) ∧
      (∫ v, (h v) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b h := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have h1 : ∀ v, ν₀ ≤ guoCollisionFreq d γ b v := fun v ↦ by
    have hpow : (1 : ℝ) ≤ (1 + ‖v‖) ^ γ := Real.one_le_rpow (by linarith [norm_nonneg v]) hγ₀
    calc ν₀ = ν₀ * 1 := (mul_one ν₀).symm
      _ ≤ ν₀ * (1 + ‖v‖) ^ γ := mul_le_mul_of_nonneg_left hpow hν₀.le
      _ ≤ guoCollisionFreq d γ b v := (hbd v).1
  refine ⟨ν₀, hν₀, h1, ?_⟩
  rw [guoNuNormSq, ← integral_const_mul]
  refine integral_mono (hh.mem_l2 hd hγ₀ hγ₁ hb) (hh.2.const_mul _) fun v ↦ ?_
  calc (h v) ^ 2 = ν₀⁻¹ * (ν₀ * (h v) ^ 2) := by field_simp [hν₀.ne']
    _ ≤ ν₀⁻¹ * (guoCollisionFreq d γ b v * (h v) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h1 v) (sq_nonneg _)) (by positivity)

end LinearizedOperators

section CollisionGeometryHelpers

lemma norm_sub_rpow_le_one_add {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (v vStar : EuclideanSpace ℝ (Fin d)) :
    ‖v - vStar‖ ^ γ ≤ (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ := by
  have hle : ‖v - vStar‖ ≤ (1 + ‖v‖) * (1 + ‖vStar‖) := by
    calc ‖v - vStar‖ ≤ ‖v‖ + ‖vStar‖ := norm_sub_le v vStar
      _ ≤ 1 + ‖v‖ + ‖vStar‖ + ‖v‖ * ‖vStar‖ := by
        nlinarith [norm_nonneg v, norm_nonneg vStar]
      _ = (1 + ‖v‖) * (1 + ‖vStar‖) := by ring
  calc ‖v - vStar‖ ^ γ ≤ ((1 + ‖v‖) * (1 + ‖vStar‖)) ^ γ :=
        Real.rpow_le_rpow (norm_nonneg _) hle hγ₀
    _ = (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ :=
        Real.mul_rpow (by positivity) (by positivity)

lemma integrable_one_add_norm_rpow_mul_sqrt_maxwellian {d : ℕ} (k : ℝ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖u‖) ^ k * Real.sqrt (standardMaxwellian d u)) volume := by
  let c₀ : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 4)
  have hc : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖u‖) ^ k * Real.sqrt (standardMaxwellian d u)) :=
    ((continuous_const.add continuous_norm).rpow_const fun u ↦ Or.inl (by dsimp; positivity)).mul
      (contDiff_sqrt_standardMaxwellian d).continuous
  have hdom : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (2 ^ max k 0 * c₀) * ((1 + ‖u‖ ^ 2) ^ (max k 0) * Real.exp (-(1 / 4 : ℝ) * ‖u‖ ^ 2)))
      volume :=
    (integrable_rpow_norm_rexp_neg_mul_sq (d := d) (by norm_num : (0 : ℝ) < 1 / 4)
      (max k 0)).const_mul _
  refine hdom.mono' hc.aestronglyMeasurable (.of_forall fun u ↦ ?_)
  have hMnn : 0 ≤ Real.sqrt (standardMaxwellian d u) := (sqrt_standardMaxwellian_pos u).le
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) hMnn)]
  have h1u : (1 + ‖u‖) ^ k ≤ (2 * (1 + ‖u‖ ^ 2)) ^ max k 0 := by
    have h1 : (1 + ‖u‖) ^ k ≤ (1 + ‖u‖) ^ max k 0 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg u]) (le_max_left k 0)
    have h2 : 1 + ‖u‖ ≤ 2 * (1 + ‖u‖ ^ 2) := by nlinarith [sq_nonneg (‖u‖ - 1)]
    exact h1.trans (Real.rpow_le_rpow (by positivity) h2 (le_max_right k 0))
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h1u
  have hsq : Real.sqrt (standardMaxwellian d u) = c₀ * Real.exp (-(1 / 4 : ℝ) * ‖u‖ ^ 2) := by
    rw [sqrt_standardMaxwellian_eq]
    congr 2; ring
  rw [hsq]
  calc (1 + ‖u‖) ^ k * (c₀ * Real.exp (-(1 / 4 : ℝ) * ‖u‖ ^ 2))
      ≤ (2 ^ max k 0 * (1 + ‖u‖ ^ 2) ^ max k 0) *
          (c₀ * Real.exp (-(1 / 4 : ℝ) * ‖u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right h1u (mul_nonneg (by positivity) (Real.exp_pos _).le)
    _ = (2 ^ max k 0 * c₀) * ((1 + ‖u‖ ^ 2) ^ max k 0 * Real.exp (-(1 / 4 : ℝ) * ‖u‖ ^ 2)) := by
        ring

lemma sqrt_standardMaxwellian_le_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (standardMaxwellian d v) ≤ 1 := by
  rw [sqrt_standardMaxwellian_eq]
  have hpi : 1 ≤ 2 * Real.pi := by nlinarith [Real.two_le_pi]
  have h1 : (2 * Real.pi) ^ (-(d : ℝ) / 4) ≤ 1 := by
    rw [Real.rpow_le_one_iff_of_pos (by positivity)]
    left; exact ⟨hpi, by linarith [Nat.cast_nonneg (α := ℝ) d]⟩
  have h2 : Real.exp (-‖v‖ ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
  nlinarith [Real.exp_pos (-‖v‖ ^ 2 / 4), Real.rpow_nonneg (by positivity : 0 ≤ 2 * Real.pi)
    (-(d : ℝ) / 4)]

lemma sqrt_standardMaxwellian_mul_elasticPostVel {d : ℕ}
    (v vStar : EuclideanSpace ℝ (Fin d)) {uω : EuclideanSpace ℝ (Fin d)} (hω : ‖uω‖ = 1) :
    Real.sqrt (standardMaxwellian d (elasticPostVel v vStar uω)) *
        Real.sqrt (standardMaxwellian d (elasticPostVelStar v vStar uω)) =
      Real.sqrt (standardMaxwellian d v) * Real.sqrt (standardMaxwellian d vStar) := by
  have h1 : 0 ≤ standardMaxwellian d (elasticPostVel v vStar uω) :=
    (globalMaxwellian_pos (u := 0) one_pos one_pos _).le
  have h2 : 0 ≤ standardMaxwellian d v := (globalMaxwellian_pos (u := 0) one_pos one_pos _).le
  rw [← Real.sqrt_mul h1, ← Real.sqrt_mul h2]
  congr 1
  exact globalMaxwellian_mul_elasticPostVel 1 0 1 v vStar hω

/-- Swap-collision continuous linear involution $(v, v_*) \mapsto (v_*', v')$ on
$\mathbb{R}^d \times \mathbb{R}^d$ for a unit deflection vector $\omega \in \mathbb{S}^{d-1}$. -/
noncomputable def elasticCollisionSwapEquiv {d : ℕ} (uω : EuclideanSpace ℝ (Fin d))
    (hω : ‖uω‖ = 1) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (elasticCollisionEquiv uω hω).trans
    (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))

@[simp]
lemma elasticCollisionSwapEquiv_apply {d : ℕ} (uω : EuclideanSpace ℝ (Fin d)) (hω : ‖uω‖ = 1)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    elasticCollisionSwapEquiv uω hω p =
      (elasticPostVelStar p.1 p.2 uω, elasticPostVel p.1 p.2 uω) := rfl

lemma elasticCollisionSwapEquiv_involutive {d : ℕ} (uω : EuclideanSpace ℝ (Fin d))
    (hω : ‖uω‖ = 1) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    elasticCollisionSwapEquiv uω hω (elasticCollisionSwapEquiv uω hω p) = p := by
  ext1 <;> dsimp only [elasticCollisionSwapEquiv_apply]
  · rw [elasticPostVelStar_swap]
    exact elasticPostVel_involutive p.1 p.2 hω
  · rw [elasticPostVel_swap]
    exact elasticPostVelStar_involutive p.1 p.2 hω

lemma measurePreserving_elasticCollisionSwapEquiv {d : ℕ} (uω : EuclideanSpace ℝ (Fin d))
    (hω : ‖uω‖ = 1) :
    MeasurePreserving (elasticCollisionSwapEquiv uω hω) volume volume := by
  have hswap : MeasurePreserving
      (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))) volume volume := by
    refine ⟨(ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).continuous.measurable, ?_⟩
    rw [Measure.volume_eq_prod]
    exact Measure.prod_swap
  exact hswap.comp (measurePreserving_elasticCollisionEquiv uω hω)

lemma inner_elasticPostVelStar_sub_eq {d : ℕ} (v vStar : EuclideanSpace ℝ (Fin d))
    {uω : EuclideanSpace ℝ (Fin d)} (hω : ‖uω‖ = 1) :
    inner ℝ (elasticPostVelStar v vStar uω - elasticPostVel v vStar uω) uω =
      inner ℝ (v - vStar) uω := by
  rw [← neg_sub (elasticPostVel v vStar uω) (elasticPostVelStar v vStar uω), inner_neg_left,
    inner_elasticPostVel_sub_eq_neg v vStar hω, neg_neg]

lemma norm_elasticPostVelStar_sub_eq {d : ℕ} (v vStar : EuclideanSpace ℝ (Fin d))
    {uω : EuclideanSpace ℝ (Fin d)} (hω : ‖uω‖ = 1) :
    ‖elasticPostVelStar v vStar uω - elasticPostVel v vStar uω‖ = ‖v - vStar‖ := by
  rw [norm_sub_rev]
  exact norm_elasticPostVel_sub_eq v vStar hω

/-- Elastic pre/post-collisional velocity triple map
$((v, v_*), \omega) \mapsto ((v', v_*'), \omega)$. -/
noncomputable def elasticTripleMap (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) :=
  fun q ↦ ((elasticPostVel q.1.1 q.1.2 q.2, elasticPostVelStar q.1.1 q.1.2 q.2), q.2)

lemma elasticTripleMap_def (d : ℕ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    elasticTripleMap d q =
      ((elasticPostVel q.1.1 q.1.2 q.2, elasticPostVelStar q.1.1 q.1.2 q.2), q.2) :=
  rfl

/-- Swapped elastic pre/post-collisional velocity triple map
$((v, v_*), \omega) \mapsto ((v_*', v'), \omega)$. -/
noncomputable def elasticSwapTripleMap (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) :=
  fun q ↦ ((elasticPostVelStar q.1.1 q.1.2 q.2, elasticPostVel q.1.1 q.1.2 q.2), q.2)

lemma elasticSwapTripleMap_def (d : ℕ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    elasticSwapTripleMap d q =
      ((elasticPostVelStar q.1.1 q.1.2 q.2, elasticPostVel q.1.1 q.1.2 q.2), q.2) :=
  rfl

private lemma measurable_elasticTripleMap (d : ℕ) :
    Measurable (elasticTripleMap d) := by
  have hc : Continuous (elasticTripleMap d) := by
    refine Continuous.prodMk (Continuous.prodMk ?_ ?_) continuous_snd
    · simp only [elasticPostVel_apply]; fun_prop
    · simp only [elasticPostVelStar_apply]; fun_prop
  exact hc.measurable

private lemma measurable_elasticSwapTripleMap (d : ℕ) :
    Measurable (elasticSwapTripleMap d) := by
  have hc : Continuous (elasticSwapTripleMap d) := by
    refine Continuous.prodMk (Continuous.prodMk ?_ ?_) continuous_snd
    · simp only [elasticPostVelStar_apply]; fun_prop
    · simp only [elasticPostVel_apply]; fun_prop
  exact hc.measurable

lemma measurePreserving_elasticTripleMap (d : ℕ) :
    MeasurePreserving (elasticTripleMap d)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  refine ⟨measurable_elasticTripleMap d, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (measurable_elasticTripleMap d) hs,
    Measure.prod_apply_symm ((measurable_elasticTripleMap d) hs), Measure.prod_apply_symm hs]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with uω hω
  have hpre : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p, uω)) ⁻¹'
        (elasticTripleMap d ⁻¹' s) =
      (elasticCollisionEquiv uω hω) ⁻¹'
        ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p, uω)) ⁻¹' s) := by
    ext p; rfl
  have hsω : MeasurableSet
      ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p, uω)) ⁻¹' s) :=
    hs.preimage (measurable_id.prodMk measurable_const)
  rw [hpre, ← Measure.volume_eq_prod,
    (measurePreserving_elasticCollisionEquiv uω hω).measure_preimage hsω.nullMeasurableSet]

lemma measurePreserving_elasticSwapTripleMap (d : ℕ) :
    MeasurePreserving (elasticSwapTripleMap d)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  refine ⟨measurable_elasticSwapTripleMap d, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (measurable_elasticSwapTripleMap d) hs,
    Measure.prod_apply_symm ((measurable_elasticSwapTripleMap d) hs), Measure.prod_apply_symm hs]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with uω hω
  have hpre : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p, uω)) ⁻¹'
        (elasticSwapTripleMap d ⁻¹' s) =
      (elasticCollisionSwapEquiv uω hω) ⁻¹'
        ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p, uω)) ⁻¹' s) := by
    ext p; rfl
  have hsω : MeasurableSet
      ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p, uω)) ⁻¹' s) :=
    hs.preimage (measurable_id.prodMk measurable_const)
  rw [hpre, ← Measure.volume_eq_prod,
    (measurePreserving_elasticCollisionSwapEquiv uω hω).measure_preimage hsω.nullMeasurableSet]

lemma aestronglyMeasurable_elasticPostVel_triple {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        h (elasticPostVel q.1.1 q.1.2 q.2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  have h1 : AEStronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        h q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    (hh.comp_fst).comp_fst
  exact h1.comp_quasiMeasurePreserving (measurePreserving_elasticTripleMap d).quasiMeasurePreserving

lemma aestronglyMeasurable_elasticPostVelStar_triple {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        h (elasticPostVelStar q.1.1 q.1.2 q.2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  have h1 : AEStronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        h q.1.2)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    (hh.comp_snd).comp_fst
  exact h1.comp_quasiMeasurePreserving (measurePreserving_elasticTripleMap d).quasiMeasurePreserving

lemma ae_norm_eq_one_prod_sphere {d : ℕ} :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
      ∂volume.prod (sphereSurfaceMeasure d), ‖p.2‖ = 1 := by
  rw [ae_iff]
  have hs : MeasurableSet
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ¬ ‖p.2‖ = 1} :=
    ((measurableSet_singleton (1 : ℝ)).preimage
      (continuous_norm.comp continuous_snd).measurable).compl
  rw [Measure.prod_apply_symm hs]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with uω huω
  simp [huω]

lemma measurePreserving_tripleAssoc (d : ℕ) :
    MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ≃ᵐ
          EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
  ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩

lemma integral_sq_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable (fun x ↦ (f x) ^ 2) μ) (hg : Integrable (fun x ↦ (g x) ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * (∫ x, (f x) ^ 2 ∂μ) - 2 * s * (∫ x, f x * g x ∂μ) +
      (∫ x, (g x) ^ 2 ∂μ) := by
    intro s
    have hpos : 0 ≤ ∫ x, (s * f x - g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hid : (fun x ↦ (s * f x - g x) ^ 2) =
        fun x ↦ s ^ 2 * (f x) ^ 2 - 2 * s * (f x * g x) + (g x) ^ 2 := by
      ext x; ring
    have hsub1 : (∫ x, s ^ 2 * (f x) ^ 2 - 2 * s * (f x * g x) ∂μ) =
        s ^ 2 * (∫ x, (f x) ^ 2 ∂μ) - 2 * s * (∫ x, f x * g x ∂μ) := by
      rw [integral_sub (hf.const_mul (s ^ 2)) (hfg.const_mul (2 * s)),
        integral_const_mul, integral_const_mul]
    have hadd1 : (∫ x, s ^ 2 * (f x) ^ 2 - 2 * s * (f x * g x) + (g x) ^ 2 ∂μ) =
        (∫ x, s ^ 2 * (f x) ^ 2 - 2 * s * (f x * g x) ∂μ) + (∫ x, (g x) ^ 2 ∂μ) :=
      integral_add ((hf.const_mul (s ^ 2)).sub (hfg.const_mul (2 * s))) hg
    rw [hid, hadd1, hsub1] at hpos
    exact hpos
  have hf_nn : 0 ≤ ∫ x, (f x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hf_nn with hf0 | hf_pos
  · rw [← hf0, zero_mul]
    by_contra hlt
    push Not at hlt
    have hneq : ∫ x, f x * g x ∂μ ≠ 0 := fun h0 ↦ by simp [h0] at hlt
    let s : ℝ := ((∫ x, (g x) ^ 2 ∂μ) + 1) / (2 * ∫ x, f x * g x ∂μ)
    have hq := hquad s
    rw [← hf0, mul_zero, zero_sub] at hq
    have hs : 2 * s * ∫ x, f x * g x ∂μ = (∫ x, (g x) ^ 2 ∂μ) + 1 := by
      dsimp only [s]; field_simp [hneq]
    linarith
  · have hq := hquad ((∫ x, f x * g x ∂μ) / (∫ x, (f x) ^ 2 ∂μ))
    have hcalc : ((∫ x, f x * g x ∂μ) / (∫ x, (f x) ^ 2 ∂μ)) ^ 2 * (∫ x, (f x) ^ 2 ∂μ) -
        2 * ((∫ x, f x * g x ∂μ) / (∫ x, (f x) ^ 2 ∂μ)) * (∫ x, f x * g x ∂μ) +
        (∫ x, (g x) ^ 2 ∂μ) =
        -((∫ x, f x * g x ∂μ) ^ 2 / (∫ x, (f x) ^ 2 ∂μ)) + (∫ x, (g x) ^ 2 ∂μ) := by
      field_simp [hf_pos.ne']; ring
    rw [hcalc] at hq
    have hdiv : (∫ x, f x * g x ∂μ) ^ 2 / (∫ x, (f x) ^ 2 ∂μ) ≤ ∫ x, (g x) ^ 2 ∂μ := by
      linarith
    rw [mul_comm]
    exact (div_le_iff₀ hf_pos).mp hdiv

end CollisionGeometryHelpers

section CollisionExpansion

lemma integrable_kernel_inner_mul_const {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          Real.sqrt (standardMaxwellian d p.1))
      (volume.prod (sphereSurfaceMeasure d)) := by
  have hae_sph : ∀ vStar : EuclideanSpace ℝ (Fin d), vStar ≠ v →
      Integrable (fun uω ↦ |φ (inner ℝ (v - vStar) uω / ‖v - vStar‖)|)
        (sphereSurfaceMeasure d) ∧
      (∫ uω, |φ (inner ℝ (v - vStar) uω / ‖v - vStar‖)| ∂sphereSurfaceMeasure d) =
        gradProfileL1Norm d φ := by
    intro vStar hv
    let e : EuclideanSpace ℝ (Fin d) := ‖v - vStar‖⁻¹ • (v - vStar)
    have hne : v - vStar ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
    have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    have hinn : ∀ uω, inner ℝ (v - vStar) uω / ‖v - vStar‖ = inner ℝ e uω := fun uω ↦ by
      simp [e, real_inner_smul_left]; ring
    simp_rw [hinn]
    exact integrable_comp_inner_sphereSurfaceMeasure_of_integrableOn hd he
      (continuous_abs.measurable.comp hφ_meas) hφ_int
  have haem : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          Real.sqrt (standardMaxwellian d p.1))
      (volume.prod (sphereSurfaceMeasure d)) := by
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖ ^ γ) :=
      (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable.pow_const γ
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)|) :=
      (continuous_abs.measurable.comp hφ_meas).comp (continuous_inner.measurable.comp
        ((continuous_const.sub continuous_fst).measurable.prodMk measurable_snd) |>.div
        (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable)
    have hm3 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (standardMaxwellian d p.1)) :=
      ((contDiff_sqrt_standardMaxwellian d).continuous.comp continuous_fst).measurable
    exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
  rw [integrable_prod_iff haem]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_ne_volume hd v] with vStar hv
    exact ((hae_sph vStar hv).1.const_mul (‖v - vStar‖ ^ γ)).mul_const _
  · have hnorm_int : Integrable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
        gradProfileL1Norm d φ * (1 + ‖v‖) ^ γ *
          ((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar))) volume :=
  (integrable_one_add_norm_rpow_mul_sqrt_maxwellian (d := d) γ).const_mul _
    have hae_eq : (fun vStar : EuclideanSpace ℝ (Fin d) ↦
        ∫ uω, ‖‖v - vStar‖ ^ γ * |φ (inner ℝ (v - vStar) uω / ‖v - vStar‖)| *
          Real.sqrt (standardMaxwellian d vStar)‖ ∂sphereSurfaceMeasure d) =ᵐ[volume]
        fun vStar ↦ gradProfileL1Norm d φ *
          (‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar)) := by
      filter_upwards [ae_ne_volume hd v] with vStar hv
      have hpos1 : 0 ≤ ‖v - vStar‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) γ
      have hpos2 : 0 ≤ Real.sqrt (standardMaxwellian d vStar) :=
        (sqrt_standardMaxwellian_pos vStar).le
      have heq1 : (fun uω ↦ ‖‖v - vStar‖ ^ γ * |φ (inner ℝ (v - vStar) uω / ‖v - vStar‖)| *
            Real.sqrt (standardMaxwellian d vStar)‖) =
          fun uω ↦ (‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar)) *
            |φ (inner ℝ (v - vStar) uω / ‖v - vStar‖)| := by
        ext uω
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hpos1 (abs_nonneg _)) hpos2)]
        ring
      rw [heq1, integral_const_mul, (hae_sph vStar hv).2]
      ring
    refine hnorm_int.mono' (haem.norm.integral_prod_right') ?_
    filter_upwards [hae_eq] with vStar hv
    rw [hv, Real.norm_of_nonneg (mul_nonneg (gradProfileL1Norm_nonneg hd φ)
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sqrt_standardMaxwellian_pos vStar).le))]
    have hMnn := (sqrt_standardMaxwellian_pos vStar).le
    have hL1 := gradProfileL1Norm_nonneg hd φ
    calc gradProfileL1Norm d φ * (‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar))
        ≤ gradProfileL1Norm d φ * (((1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ) *
            Real.sqrt (standardMaxwellian d vStar)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (norm_sub_rpow_le_one_add hγ₀ v vStar) hMnn) hL1
      _ = gradProfileL1Norm d φ * (1 + ‖v‖) ^ γ *
            ((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) := by ring

lemma integrable_gradCutoffKernel_mul_sqrt_maxwellian {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (_hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gradCutoffKernel γ (symCutoffProfile b) (v - p.1) p.2 *
          Real.sqrt (standardMaxwellian d p.1))
      (volume.prod (sphereSurfaceMeasure d)) := by
  have hbs := isGradCutoffProfile_symCutoffProfile hb
  have hφ_int : IntegrableOn (fun s ↦ |symCutoffProfile b s| * gradProfileWeight d s)
      (Set.Icc (-1) 1) volume := by
    refine hbs.1.congr ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s _ ↦ ?_))
    dsimp only [gradProfileWeight]
    rw [abs_of_nonneg (symCutoffProfile_nonneg b s)]
  refine (integrable_kernel_inner_mul_const hd hγ₀ (measurable_symCutoffProfile b)
    hφ_int v).congr (.of_forall fun p ↦ ?_)
  dsimp only [gradCutoffKernel_apply]
  rw [abs_of_nonneg (symCutoffProfile_nonneg b _)]

private lemma integrable_kernel_inner_maxwellian {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gradCutoffKernel γ (symCutoffProfile b) (v - p.1) p.2 * standardMaxwellian d p.1)
      (volume.prod (sphereSurfaceMeasure d)) := by
  have hbase := integrable_gradCutoffKernel_mul_sqrt_maxwellian hd hγ₀ hγ₁ hb v
  have hm_fun : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gradCutoffKernel γ (symCutoffProfile b) (v - p.1) p.2 * standardMaxwellian d p.1)
      (volume.prod (sphereSurfaceMeasure d)) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          gradCutoffKernel γ (symCutoffProfile b) (v - p.1) p.2 * standardMaxwellian d p.1) =
        fun p ↦ (gradCutoffKernel γ (symCutoffProfile b) (v - p.1) p.2 *
          Real.sqrt (standardMaxwellian d p.1)) * Real.sqrt (standardMaxwellian d p.1) := by
      ext p
      have hM : 0 ≤ standardMaxwellian d p.1 :=
        (globalMaxwellian_pos (u := 0) one_pos one_pos p.1).le
      rw [mul_assoc, Real.mul_self_sqrt hM]
    rw [heq]
    exact hbase.aestronglyMeasurable.mul
      ((contDiff_sqrt_standardMaxwellian d).continuous.comp continuous_fst).aestronglyMeasurable
  refine hbase.mono' hm_fun (.of_forall fun p ↦ ?_)
  have hnn : 0 ≤ gradCutoffKernel γ (symCutoffProfile b) (v - p.1) p.2 :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) γ) (symCutoffProfile_nonneg b _)
  have hM : 0 ≤ standardMaxwellian d p.1 := (globalMaxwellian_pos (u := 0) one_pos one_pos p.1).le
  rw [Real.norm_of_nonneg (mul_nonneg hnn hM)]
  have hsq : standardMaxwellian d p.1 =
      Real.sqrt (standardMaxwellian d p.1) * Real.sqrt (standardMaxwellian d p.1) :=
    (Real.mul_self_sqrt hM).symm
  calc gradCutoffKernel γ (symCutoffProfile b) (v - p.1) p.2 * standardMaxwellian d p.1
      = gradCutoffKernel γ (symCutoffProfile b) (v - p.1) p.2 *
          (Real.sqrt (standardMaxwellian d p.1) * Real.sqrt (standardMaxwellian d p.1)) := by
          conv_lhs => rw [hsq]
    _ = (gradCutoffKernel γ (symCutoffProfile b) (v - p.1) p.2 *
          Real.sqrt (standardMaxwellian d p.1)) * Real.sqrt (standardMaxwellian d p.1) := by ring
    _ ≤ (gradCutoffKernel γ (symCutoffProfile b) (v - p.1) p.2 *
          Real.sqrt (standardMaxwellian d p.1)) * 1 :=
        mul_le_mul_of_nonneg_left (sqrt_standardMaxwellian_le_one p.1)
          (mul_nonneg hnn (sqrt_standardMaxwellian_pos p.1).le)
    _ = gradCutoffKernel γ (symCutoffProfile b) (v - p.1) p.2 *
          Real.sqrt (standardMaxwellian d p.1) := mul_one _

lemma integrable_guoLinearK1_inner_of_bounded {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_meas : Measurable h)
    {M : ℝ} (hM : ∀ w, |h w| ≤ M) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
      ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar) volume := by
  have hMnn : 0 ≤ M := (abs_nonneg (h v)).trans (hM v)
  have hdom : Integrable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
      M * (1 + ‖v‖) ^ γ * ((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)))
      volume :=
(integrable_one_add_norm_rpow_mul_sqrt_maxwellian (d := d) γ).const_mul _
  have hm : Measurable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
      ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar) :=
    (((continuous_norm.comp (continuous_const.sub continuous_id)).measurable.pow_const γ).mul
      (contDiff_sqrt_standardMaxwellian d).continuous.measurable).mul hh_meas
  refine hdom.mono' hm.aestronglyMeasurable (.of_forall fun vStar ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_of_nonneg (sqrt_standardMaxwellian_pos vStar).le, Real.norm_eq_abs]
  have h1 := norm_sub_rpow_le_one_add hγ₀ v vStar
  have hMnn' := (sqrt_standardMaxwellian_pos vStar).le
  calc ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * |h vStar|
      ≤ ((1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ) * Real.sqrt (standardMaxwellian d vStar) * M :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 hMnn') (hM vStar) (abs_nonneg _) (by positivity)
    _ = M * (1 + ‖v‖) ^ γ * ((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) := by
        ring

lemma boltzmannCollisionOp_maxwellianPerturbation_eq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_meas : Measurable h)
    {M : ℝ} (hM : ∀ w, |h w| ≤ M) (v : EuclideanSpace ℝ (Fin d)) :
    let B := gradCutoffKernel γ (symCutoffProfile b)
    let f := fun w ↦ standardMaxwellian d w + Real.sqrt (standardMaxwellian d w) * h w
    Integrable (boltzmannGainInnerIntegrand B f v) (volume.prod (sphereSurfaceMeasure d)) ∧
      Integrable (boltzmannLossInnerIntegrand B f v) volume ∧
      boltzmannCollisionOp B f v =
        Real.sqrt (standardMaxwellian d v) *
          (-guoLinearL d γ b h v + guoGamma d γ b h h v) := by
  intro B f
  have hMnn : 0 ≤ M := (abs_nonneg (h v)).trans (hM v)
  have hbase := integrable_gradCutoffKernel_mul_sqrt_maxwellian hd hγ₀ hγ₁ hb v
  have hbaseM := integrable_kernel_inner_maxwellian hd hγ₀ hγ₁ hb v
  let B0 := fun (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
    B (v - p.1) p.2 * standardMaxwellian d p.1
  let B1 := fun (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
    B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) *
      Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
      h (elasticPostVel v p.1 p.2)
  let B2 := fun (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
    B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) *
      Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
      h (elasticPostVelStar v p.1 p.2)
  let B3 := fun (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
    B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) *
      (h (elasticPostVel v p.1 p.2) * h (elasticPostVelStar v p.1 p.2))
  have hB_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      B (v - p.1) p.2) := by
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖ ^ γ) :=
      (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable.pow_const γ
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)) :=
      (measurable_symCutoffProfile b).comp (continuous_inner.measurable.comp
        ((continuous_const.sub continuous_fst).measurable.prodMk measurable_snd) |>.div
        (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable)
    exact hm1.mul hm2
  have hpost1_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVel v p.1 p.2) := by
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        elasticPostVel v p.1 p.2) := by
      simp only [elasticPostVel_apply]; fun_prop
    exact hc.measurable
  have hpost2_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVelStar v p.1 p.2) := by
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        elasticPostVelStar v p.1 p.2) := by
      simp only [elasticPostVelStar_apply]; fun_prop
    exact hc.measurable
  have hB0_int : Integrable B0 (volume.prod (sphereSurfaceMeasure d)) := hbaseM
  have hB1_int : Integrable B1 (volume.prod (sphereSurfaceMeasure d)) := by
    have hm : Measurable B1 :=
      ((hB_meas.mul ((contDiff_sqrt_standardMaxwellian d).continuous.comp
        continuous_fst).measurable).mul
        ((contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp hpost2_meas)).mul
        (hh_meas.comp hpost1_meas)
    refine (hbase.const_mul M).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hBnn : 0 ≤ B (v - p.1) p.2 :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (symCutoffProfile_nonneg b _)
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hBnn,
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos p.1).le,
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos _).le, Real.norm_eq_abs]
    calc B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) *
          Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
            |h (elasticPostVel v p.1 p.2)|
        ≤ B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) * 1 * M := by
          gcongr
          · exact sqrt_standardMaxwellian_le_one _
          · exact hM _
      _ = M * (B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1)) := by ring
  have hB2_int : Integrable B2 (volume.prod (sphereSurfaceMeasure d)) := by
    have hm : Measurable B2 :=
      ((hB_meas.mul ((contDiff_sqrt_standardMaxwellian d).continuous.comp
        continuous_fst).measurable).mul
        ((contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp hpost1_meas)).mul
        (hh_meas.comp hpost2_meas)
    refine (hbase.const_mul M).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hBnn : 0 ≤ B (v - p.1) p.2 :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (symCutoffProfile_nonneg b _)
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hBnn,
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos p.1).le,
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos _).le, Real.norm_eq_abs]
    calc B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) *
          Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
            |h (elasticPostVelStar v p.1 p.2)|
        ≤ B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) * 1 * M := by
          gcongr
          · exact sqrt_standardMaxwellian_le_one _
          · exact hM _
      _ = M * (B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1)) := by ring
  have hB3_int : Integrable B3 (volume.prod (sphereSurfaceMeasure d)) := by
    have hm : Measurable B3 :=
      (hB_meas.mul ((contDiff_sqrt_standardMaxwellian d).continuous.comp
        continuous_fst).measurable).mul
        ((hh_meas.comp hpost1_meas).mul (hh_meas.comp hpost2_meas))
    refine (hbase.const_mul (M * M)).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hBnn : 0 ≤ B (v - p.1) p.2 :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (symCutoffProfile_nonneg b _)
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hBnn,
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos p.1).le, Real.norm_eq_abs, Real.norm_eq_abs]
    calc B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) *
          (|h (elasticPostVel v p.1 p.2)| * |h (elasticPostVelStar v p.1 p.2)|)
        ≤ B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) * (M * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hM _) (hM _) (abs_nonneg _) hMnn)
            (mul_nonneg hBnn (sqrt_standardMaxwellian_pos p.1).le)
      _ = M * M * (B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1)) := by ring
  have hae_gain : boltzmannGainInnerIntegrand B f v =ᵐ[volume.prod (sphereSurfaceMeasure d)]
      fun p ↦ standardMaxwellian d v * B0 p +
        Real.sqrt (standardMaxwellian d v) * (B1 p + B2 p + B3 p) := by
    have hae_w : ∀ᵐ p ∂volume.prod (sphereSurfaceMeasure d), ‖p.2‖ = 1 :=
      ae_norm_eq_one_prod_sphere
    filter_upwards [hae_w] with p hp2
    have hbal := globalMaxwellian_mul_elasticPostVel (d := d) 1 0 1 v p.1 hp2
    have hsbal := sqrt_standardMaxwellian_mul_elasticPostVel v p.1 hp2
    have hM1 : standardMaxwellian d (elasticPostVel v p.1 p.2) *
        Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) =
        Real.sqrt (standardMaxwellian d v) * Real.sqrt (standardMaxwellian d p.1) *
          Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) := by
      have hsq : standardMaxwellian d (elasticPostVel v p.1 p.2) =
          Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
            Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) :=
        (Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos _).le).symm
      nth_rw 1 [hsq]
      rw [mul_assoc, hsbal]
      rw [mul_comm (Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)))]
    have hM2 : Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
        standardMaxwellian d (elasticPostVelStar v p.1 p.2) =
        Real.sqrt (standardMaxwellian d v) * Real.sqrt (standardMaxwellian d p.1) *
          Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) := by
      have hsq : standardMaxwellian d (elasticPostVelStar v p.1 p.2) =
          Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
            Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) :=
        (Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos _).le).symm
      nth_rw 1 [hsq]
      rw [← mul_assoc, hsbal]
    simp only [boltzmannGainInnerIntegrand_apply, f, B0, B1, B2, B3]
    calc B (v - p.1) p.2 *
          (standardMaxwellian d (elasticPostVel v p.1 p.2) +
            Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
              h (elasticPostVel v p.1 p.2)) *
          (standardMaxwellian d (elasticPostVelStar v p.1 p.2) +
            Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
              h (elasticPostVelStar v p.1 p.2))
        = B (v - p.1) p.2 * (standardMaxwellian d (elasticPostVel v p.1 p.2) *
            standardMaxwellian d (elasticPostVelStar v p.1 p.2)) +
          B (v - p.1) p.2 * (Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
            standardMaxwellian d (elasticPostVelStar v p.1 p.2)) * h (elasticPostVel v p.1 p.2) +
          B (v - p.1) p.2 * (standardMaxwellian d (elasticPostVel v p.1 p.2) *
            Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2))) *
              h (elasticPostVelStar v p.1 p.2) +
          B (v - p.1) p.2 * (Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
            Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2))) *
            (h (elasticPostVel v p.1 p.2) * h (elasticPostVelStar v p.1 p.2)) := by ring
      _ = _ := by
          rw [show standardMaxwellian d (elasticPostVel v p.1 p.2) *
              standardMaxwellian d (elasticPostVelStar v p.1 p.2) =
              standardMaxwellian d v * standardMaxwellian d p.1 from hbal, hM2, hM1, hsbal]
          ring
  have hgain_int : Integrable (boltzmannGainInnerIntegrand B f v)
      (volume.prod (sphereSurfaceMeasure d)) :=
    ((hB0_int.const_mul _).add (((hB1_int.add hB2_int).add hB3_int).const_mul _)).congr
      hae_gain.symm
  have hloss_M := (boltzmannLossInnerIntegrand_standardMaxwellian_eq hd hγ₀ hγ₁ hb v).1
  have hloss_h_raw := integrable_guoLinearK1_inner_of_bounded hγ₀ hh_meas hM v
  have hloss_h : Integrable (fun vStar ↦ boltzmannAngularIntegral B (v - vStar) *
      (Real.sqrt (standardMaxwellian d vStar) * h vStar)) volume := by
    refine (hloss_h_raw.const_mul (gradCutoffConst d b)).congr ?_
    filter_upwards [ae_ne_volume hd v] with vStar hv
    rw [(boltzmannAngularIntegral_gradCutoffKernel_sym hd hb (sub_ne_zero.mpr (Ne.symm hv))).2]
    ring
  have hloss_int : Integrable (boltzmannLossInnerIntegrand B f v) volume := by
    refine (hloss_M.add hloss_h).congr (.of_forall fun vStar ↦ ?_)
    dsimp only [Pi.add_apply, boltzmannLossInnerIntegrand_apply, f]; ring
  refine ⟨hgain_int, hloss_int, ?_⟩
  have hgain_eq : boltzmannGainOp B f v =
      standardMaxwellian d v * ∫ p, B0 p ∂(volume.prod (sphereSurfaceMeasure d)) +
        Real.sqrt (standardMaxwellian d v) *
          (∫ p, B1 p ∂(volume.prod (sphereSurfaceMeasure d)) +
           ∫ p, B2 p ∂(volume.prod (sphereSurfaceMeasure d)) +
           ∫ p, B3 p ∂(volume.prod (sphereSurfaceMeasure d))) := by
    rw [boltzmannGainOp_apply]
    change (∫ vStar, ∫ uω, boltzmannGainInnerIntegrand B f v (vStar, uω)
        ∂sphereSurfaceMeasure d) = _
    have hB12 : Integrable (fun p ↦ B1 p + B2 p) (volume.prod (sphereSurfaceMeasure d)) :=
      hB1_int.add hB2_int
    have hB123 : Integrable (fun p ↦ B1 p + B2 p + B3 p) (volume.prod (sphereSurfaceMeasure d)) :=
      hB12.add hB3_int
    rw [← integral_prod _ hgain_int, integral_congr_ae hae_gain,
      integral_add (hB0_int.const_mul _) (hB123.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add hB12 hB3_int, integral_add hB1_int hB2_int]
  have hB0_eq : (∫ p, B0 p ∂(volume.prod (sphereSurfaceMeasure d))) =
      guoCollisionFreq d γ b v := by
    rw [integral_prod _ hB0_int]
    have h_inner : (fun vStar ↦ ∫ uω, B0 (vStar, uω) ∂sphereSurfaceMeasure d) =ᵐ[volume]
        fun vStar ↦ gradCutoffConst d b * (‖v - vStar‖ ^ γ * standardMaxwellian d vStar) := by
      filter_upwards [ae_ne_volume hd v] with vStar hv
      simp only [B0]
      rw [integral_mul_const, show (∫ uω, B (v - vStar) uω ∂sphereSurfaceMeasure d) =
          boltzmannAngularIntegral B (v - vStar) from rfl,
        (boltzmannAngularIntegral_gradCutoffKernel_sym hd hb (sub_ne_zero.mpr (Ne.symm hv))).2]
      ring
    rw [integral_congr_ae h_inner, integral_const_mul, guoCollisionFreq_def]
  have hB1_eq : (∫ p, B1 p ∂(volume.prod (sphereSurfaceMeasure d))) =
      guoLinearK2Gain d γ b h v := by
    rw [integral_prod _ hB1_int]
    rfl
  have hB2_eq : (∫ p, B2 p ∂(volume.prod (sphereSurfaceMeasure d))) =
      guoLinearK2Star d γ b h v := by
    rw [integral_prod _ hB2_int]
    rfl
  have hB3_sub : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) * (h v * h p.1))
      (volume.prod (sphereSurfaceMeasure d)) := by
    have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) * (h v * h p.1)) :=
      (hB_meas.mul ((contDiff_sqrt_standardMaxwellian d).continuous.comp
        continuous_fst).measurable).mul
        (measurable_const.mul (hh_meas.comp continuous_fst.measurable))
    refine (hbase.const_mul (M * M)).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hBnn : 0 ≤ B (v - p.1) p.2 :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (symCutoffProfile_nonneg b _)
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hBnn,
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos p.1).le, Real.norm_eq_abs, Real.norm_eq_abs]
    calc B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) * (|h v| * |h p.1|)
        ≤ B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) * (M * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hM _) (hM _) (abs_nonneg _) hMnn)
            (mul_nonneg hBnn (sqrt_standardMaxwellian_pos p.1).le)
      _ = M * M * (B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1)) := by ring
  have hB3_eq : (∫ p, B3 p ∂(volume.prod (sphereSurfaceMeasure d))) -
      h v * (gradCutoffConst d b *
        ∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar) =
      guoGamma d γ b h h v := by
    have hdiff : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          B3 p - B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) * (h v * h p.1)) =
        fun p ↦ B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) *
          (h (elasticPostVel v p.1 p.2) * h (elasticPostVelStar v p.1 p.2) - h v * h p.1) := by
      ext p; simp only [B3]; ring
    have hdiff_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) *
            (h (elasticPostVel v p.1 p.2) * h (elasticPostVelStar v p.1 p.2) - h v * h p.1))
        (volume.prod (sphereSurfaceMeasure d)) :=
      (hB3_int.sub hB3_sub).congr (.of_forall fun p ↦ congrFun hdiff p)
    rw [guoGamma_self]
    change _ = ∫ vStar : EuclideanSpace ℝ (Fin d), ∫ uω : EuclideanSpace ℝ (Fin d),
      B (v - vStar) uω * Real.sqrt (standardMaxwellian d vStar) *
        (h (elasticPostVel v vStar uω) * h (elasticPostVelStar v vStar uω) - h v * h vStar)
      ∂sphereSurfaceMeasure d
    rw [← integral_prod _ hdiff_int]
    simp_rw [← hdiff]
    rw [integral_sub hB3_int hB3_sub, integral_prod _ hB3_sub]
    congr 1
    have h_inner : (fun vStar ↦ ∫ uω, B (v - vStar) uω * Real.sqrt (standardMaxwellian d vStar) *
          (h v * h vStar) ∂sphereSurfaceMeasure d) =ᵐ[volume]
        fun vStar ↦ h v * (gradCutoffConst d b *
          (‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar)) := by
      filter_upwards [ae_ne_volume hd v] with vStar hv
      rw [integral_mul_const, integral_mul_const,
        show (∫ uω, B (v - vStar) uω ∂sphereSurfaceMeasure d) =
          boltzmannAngularIntegral B (v - vStar) from rfl,
        (boltzmannAngularIntegral_gradCutoffKernel_sym hd hb (sub_ne_zero.mpr (Ne.symm hv))).2]
      ring
    rw [integral_congr_ae h_inner, integral_const_mul, integral_const_mul]
  have hloss_eq : boltzmannLossOp B f v =
      (standardMaxwellian d v + Real.sqrt (standardMaxwellian d v) * h v) *
        (guoCollisionFreq d γ b v +
          gradCutoffConst d b *
            ∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar) := by
    rw [boltzmannLossOp_apply]
    have hloss_rew : (∫ vStar, boltzmannAngularIntegral B (v - vStar) * f vStar) =
        ∫ vStar, (boltzmannLossInnerIntegrand B (standardMaxwellian d) v vStar +
          boltzmannAngularIntegral B (v - vStar) *
            (Real.sqrt (standardMaxwellian d vStar) * h vStar)) := by
      refine integral_congr_ae (.of_forall fun vStar ↦ ?_)
      dsimp only [f, boltzmannLossInnerIntegrand_apply]; ring
    rw [hloss_rew, integral_add hloss_M hloss_h,
      (boltzmannLossInnerIntegrand_standardMaxwellian_eq hd hγ₀ hγ₁ hb v).2]
    have hlh : (∫ vStar, boltzmannAngularIntegral B (v - vStar) *
          (Real.sqrt (standardMaxwellian d vStar) * h vStar)) =
        gradCutoffConst d b *
          ∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar := by
      have hae : (fun vStar ↦ boltzmannAngularIntegral B (v - vStar) *
            (Real.sqrt (standardMaxwellian d vStar) * h vStar)) =ᵐ[volume]
          fun vStar ↦ gradCutoffConst d b *
            (‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar) := by
        filter_upwards [ae_ne_volume hd v] with vStar hv
        rw [(boltzmannAngularIntegral_gradCutoffKernel_sym hd hb (sub_ne_zero.mpr (Ne.symm hv))).2]
        ring
      rw [integral_congr_ae hae, integral_const_mul]
    rw [hlh]
  rw [boltzmannCollisionOp_apply, hgain_eq, hB0_eq, hB1_eq, hB2_eq, hloss_eq]
  set sM : ℝ := Real.sqrt (standardMaxwellian d v)
  have hM_sq : standardMaxwellian d v = sM * sM :=
    (Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos v).le).symm
  have hK1_def : guoLinearK1 d γ b h v =
      gradCutoffConst d b * sM *
        ∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar := rfl
  have hK_def : guoLinearK d γ b h v =
      guoLinearK2Gain d γ b h v + guoLinearK2Star d γ b h v - guoLinearK1 d γ b h v := rfl
  have hL_def : guoLinearL d γ b h v =
      guoCollisionFreq d γ b v * h v - guoLinearK d γ b h v := rfl
  calc standardMaxwellian d v * guoCollisionFreq d γ b v +
        sM * (guoLinearK2Gain d γ b h v + guoLinearK2Star d γ b h v +
            ∫ p, B3 p ∂(volume.prod (sphereSurfaceMeasure d))) -
        (standardMaxwellian d v + sM * h v) *
          (guoCollisionFreq d γ b v +
            gradCutoffConst d b *
              ∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar)
      = sM * (-(guoCollisionFreq d γ b v * h v -
              (guoLinearK2Gain d γ b h v + guoLinearK2Star d γ b h v -
                gradCutoffConst d b * sM *
                  ∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar)) +
            ((∫ p, B3 p ∂(volume.prod (sphereSurfaceMeasure d))) -
              h v * (gradCutoffConst d b *
                ∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar))) := by
          rw [hM_sq]; ring
    _ = sM * (-guoLinearL d γ b h v + guoGamma d γ b h h v) := by
          rw [← hK1_def, ← hK_def, ← hL_def, hB3_eq]

end CollisionExpansion

end MeasureTheory
