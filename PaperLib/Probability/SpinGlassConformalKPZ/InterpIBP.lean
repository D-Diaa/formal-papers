module

public import PaperLib.Probability.SpinGlassConformalKPZ.InterpBase
public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleGaussIBP

import PaperLib.Probability.SpinGlassConformalKPZ.GuerraPSpin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Gaussian Integration by Parts for Guerra–Ruelle Interpolation

Defines the joint interpolation Gibbs weight `ruelleInterpW`, proves dominated differentiation of
`ruelleInterpΦ` on `(0, 1)`, and establishes the Gaussian integration-by-parts identities in `x`
(`ruelleInterp_x_ibp`) and `ωG` (`ruelleInterp_G_ibp`).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology

namespace ProbabilityTheory

section RuelleInterpWeights

/-- Joint Gibbs weight on spin-leaf pairs `(σ, α)` at interpolation time `t`. -/
noncomputable def ruelleInterpW (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ)
    (t : ℝ) (env : RuelleInterpEnv N K k B)
    (σ : Fin (N + 0) → Bool) (α : RuelleLeaf k B) : ℝ :=
  ruelleLeafProbGood m B env.2.2.2.1 α *
    Real.exp (canonHamiltonianK (fun p ↦ Real.sqrt t * β p) σ env.1 +
      ruelleInterpF₀ N β K h B q t env.2.2.2.2.1 env.2.2.2.2.2 σ α +
      pertHamiltonian (pertScale N) env.2.2.1 env.2.1 (pertExtSpinRestr σ)) /
    ruelleInterpZ N K β h m B q t env

lemma ruelleInterpW_def (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ)
    (t : ℝ) (env : RuelleInterpEnv N K k B)
    (σ : Fin (N + 0) → Bool) (α : RuelleLeaf k B) :
    ruelleInterpW N K β h m B q t env σ α =
      ruelleLeafProbGood m B env.2.2.2.1 α *
        Real.exp (canonHamiltonianK (fun p ↦ Real.sqrt t * β p) σ env.1 +
          ruelleInterpF₀ N β K h B q t env.2.2.2.2.1 env.2.2.2.2.2 σ α +
          pertHamiltonian (pertScale N) env.2.2.1 env.2.1 (pertExtSpinRestr σ)) /
        ruelleInterpZ N K β h m B q t env := rfl

lemma ruelleInterpW_nonneg (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) (t : ℝ) (env : RuelleInterpEnv N K k B)
    (σ : Fin (N + 0) → Bool) (α : RuelleLeaf k B) :
    0 ≤ ruelleInterpW N K β h m B q t env σ α :=
  div_nonneg
    (mul_nonneg (ruelleLeafProbGood_nonneg m B hB env.2.2.2.1 α) (Real.exp_pos _).le)
    (ruelleInterpZ_pos N K β h m hB q t env).le

lemma sum_ruelleInterpW (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) (t : ℝ) (env : RuelleInterpEnv N K k B) :
    ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
      ruelleInterpW N K β h m B q t env σ α = 1 := by
  simp_rw [ruelleInterpW, ← Finset.sum_div, ruelleInterpZ_def, pspinExtPartition_def]
  exact div_self (ruelleInterpZ_pos N K β h m hB q t env).ne'

@[simp]
lemma sum_ruelleInterpW_leaf (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ)
    (t : ℝ) (env : RuelleInterpEnv N K k B) (σ : Fin (N + 0) → Bool) :
    (∑ α : RuelleLeaf k B, ruelleInterpW N K β h m B q t env σ α) =
      pspinExtWeight (fun p ↦ Real.sqrt t * β p) (ruelleLeafProbGood m B env.2.2.2.1)
        (ruelleInterpF₀ N β K h B q t env.2.2.2.2.1 env.2.2.2.2.2)
        (pertScale N) env.2.2.1 env.1 env.2.1 σ := by
  simp_rw [ruelleInterpW, ← Finset.sum_div]
  rfl

lemma measurable_ruelleInterpW (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ)
    (t : ℝ) (σ : Fin (N + 0) → Bool) (α : RuelleLeaf k B) :
    Measurable (fun env : RuelleInterpEnv N K k B ↦
      ruelleInterpW N K β h m B q t env σ α) := by
  simp_rw [ruelleInterpW, ruelleInterpF₀_def, canonHamiltonianK_def,
    pertHamiltonian_def, pertTermField_def]
  have hw : Measurable (fun env : RuelleInterpEnv N K k B ↦
      ruelleLeafProbGood m B env.2.2.2.1 α) :=
    (measurable_ruelleLeafProbGood m B α).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hx : Measurable (fun env : RuelleInterpEnv N K k B ↦
      ∑ p : IdxK (N + 0) K, coeffK (N + 0) K (fun r ↦ Real.sqrt t * β r) σ p * env.1 p) :=
    Finset.measurable_sum Finset.univ fun p _ ↦
      measurable_const.mul ((measurable_pi_apply p).comp measurable_fst)
  have hG : Measurable (fun env : RuelleInterpEnv N K k B ↦
      ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
        leafField (pspinInc β K q) (env.2.2.2.2.1 i) α) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_leafField B (pspinInc β K q) α).comp
        ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
  have hR : Measurable (fun env : RuelleInterpEnv N K k B ↦
      ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_leafField B (pspinRadInc β K q) α).comp
        ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have hF0 : Measurable (fun env : RuelleInterpEnv N K k B ↦
      h * ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) +
        Real.sqrt (1 - t) *
          (∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
            leafField (pspinInc β K q) (env.2.2.2.2.1 i) α) +
        Real.sqrt t *
          (∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α)) :=
    (measurable_const.add (measurable_const.mul hG)).add (measurable_const.mul hR)
  have hpert : Measurable (fun env : RuelleInterpEnv N K k B ↦
      pertScale N * ∑ p : Fin N,
        pertWeight p.1 * env.2.2.1 p *
          ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
            ∑ γ : Fin (p.1 + 1) → Fin N, env.2.1 ⟨p, γ⟩ *
              ∏ j : Fin (p.1 + 1), isingSpin ((pertExtSpinRestr σ) (γ j)))) := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun p _ ↦ ?_)
    have hu : Measurable (fun env : RuelleInterpEnv N K k B ↦
        pertWeight p.1 * env.2.2.1 p) :=
      measurable_const.mul ((measurable_pi_apply p).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have hz : Measurable (fun env : RuelleInterpEnv N K k B ↦
        (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
          ∑ γ : Fin (p.1 + 1) → Fin N, env.2.1 ⟨p, γ⟩ *
            ∏ j : Fin (p.1 + 1), isingSpin ((pertExtSpinRestr σ) (γ j))) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun γ _ ↦
        ((measurable_pi_apply (⟨p, γ⟩ : PertSpinIdx N N)).comp
          (measurable_fst.comp measurable_snd)).mul measurable_const)
    exact hu.mul hz
  exact (hw.mul (Real.measurable_exp.comp ((hx.add hF0).add hpert))).div
    (measurable_ruelleInterpZ N K β h m B q t)

lemma abs_ruelleInterpW_double_sum_le (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) (t : ℝ) (env : RuelleInterpEnv N K k B)
    (χ : (Fin (N + 0) → Bool) → RuelleLeaf k B →
      (Fin (N + 0) → Bool) → RuelleLeaf k B → ℝ)
    (M : ℝ) (hχ : ∀ σ α τ γ, |χ σ α τ γ| ≤ M) :
    |∑ σ, ∑ α, ∑ τ, ∑ γ,
        ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
          χ σ α τ γ| ≤ M := by
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦
        Finset.abs_sum_le_sum_abs _ _)))).trans ?_
  have hle : ∑ σ, ∑ α, ∑ τ, ∑ γ,
      |ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
        χ σ α τ γ| ≤
      ∑ σ, ∑ α, ∑ τ, ∑ γ,
        ruelleInterpW N K β h m B q t env σ α *
          ruelleInterpW N K β h m B q t env τ γ * M := by
    refine Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun α _ ↦
      Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun γ _ ↦ ?_
    rw [abs_mul, abs_mul,
      abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q t env σ α),
      abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q t env τ γ)]
    exact mul_le_mul_of_nonneg_left (hχ σ α τ γ)
      (mul_nonneg (ruelleInterpW_nonneg N K β h m hB q t env σ α)
        (ruelleInterpW_nonneg N K β h m hB q t env τ γ))
  refine hle.trans_eq ?_
  calc ∑ σ, ∑ α, ∑ τ, ∑ γ,
        ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ * M
      = ∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
          ((∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env τ γ) * M) := by
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    _ = M := by
        simp_rw [sum_ruelleInterpW N K β h m hB q t env, one_mul, ← Finset.sum_mul,
          sum_ruelleInterpW N K β h m hB q t env, one_mul]

lemma integrable_ruelleInterpW_double_sum (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) (t : ℝ)
    (χ : (Fin (N + 0) → Bool) → RuelleLeaf k B →
      (Fin (N + 0) → Bool) → RuelleLeaf k B → ℝ)
    (M : ℝ) (hχ : ∀ σ α τ γ, |χ σ α τ γ| ≤ M) :
    Integrable (fun env : RuelleInterpEnv N K k B ↦
        ∑ σ, ∑ α, ∑ τ, ∑ γ,
          ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
            χ σ α τ γ)
      (ruelleInterpMeasure N K k B) := by
  have hm : Measurable (fun env : RuelleInterpEnv N K k B ↦
      ∑ σ, ∑ α, ∑ τ, ∑ γ,
        ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
          χ σ α τ γ) :=
    Finset.measurable_sum Finset.univ fun σ _ ↦ Finset.measurable_sum Finset.univ fun α _ ↦
      Finset.measurable_sum Finset.univ fun τ _ ↦ Finset.measurable_sum Finset.univ fun γ _ ↦
        ((measurable_ruelleInterpW N K β h m B q t σ α).mul
          (measurable_ruelleInterpW N K β h m B q t τ γ)).mul measurable_const
  exact Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun env ↦
    by rw [Real.norm_eq_abs]; exact abs_ruelleInterpW_double_sum_le N K β h m hB q t env χ M hχ)

end RuelleInterpWeights

section RuelleInterpDeriv

/-- Pointwise `t`-derivative of `ruelleInterpLogZ` at `t ∈ (0, 1)`. -/
noncomputable def ruelleInterpDerivPt (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ)
    (t : ℝ) (env : RuelleInterpEnv N K k B) : ℝ :=
  ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
    ruelleInterpW N K β h m B q t env σ α *
      ((2 * Real.sqrt t)⁻¹ * canonHamiltonianK β σ env.1 -
        (2 * Real.sqrt (1 - t))⁻¹ *
          ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
            leafField (pspinInc β K q) (env.2.2.2.2.1 i) α +
        (2 * Real.sqrt t)⁻¹ *
          ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α)

lemma ruelleInterpDerivPt_def (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ)
    (t : ℝ) (env : RuelleInterpEnv N K k B) :
    ruelleInterpDerivPt N K β h m B q t env =
      ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
        ruelleInterpW N K β h m B q t env σ α *
          ((2 * Real.sqrt t)⁻¹ * canonHamiltonianK β σ env.1 -
            (2 * Real.sqrt (1 - t))⁻¹ *
              ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
                leafField (pspinInc β K q) (env.2.2.2.2.1 i) α +
            (2 * Real.sqrt t)⁻¹ *
              ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α) := rfl

private lemma hasDerivAt_ruelleInterpLogZ_t (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) (env : RuelleInterpEnv N K k B)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ ruelleInterpLogZ N K β h m B q s env)
      (ruelleInterpDerivPt N K β h m B q t env) t := by
  have ht0 : t ≠ 0 := ht.1.ne'
  have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hsqrt_t : HasDerivAt Real.sqrt (2 * Real.sqrt t)⁻¹ t :=
    (Real.hasDerivAt_sqrt ht0).congr_deriv (one_div _)
  have hsqrt_1mt : HasDerivAt (fun s ↦ Real.sqrt (1 - s)) (-(2 * Real.sqrt (1 - t))⁻¹) t := by
    have hcomp := (Real.hasDerivAt_sqrt h1t).comp t ((hasDerivAt_const t (1 : ℝ)).sub
      (hasDerivAt_id t))
    refine hcomp.congr_deriv ?_; simp only [one_div]; ring
  let E : (Fin (N + 0) → Bool) → RuelleLeaf k B → ℝ → ℝ := fun σ α s ↦
    canonHamiltonianK (fun p ↦ Real.sqrt s * β p) σ env.1 +
      ruelleInterpF₀ N β K h B q s env.2.2.2.2.1 env.2.2.2.2.2 σ α +
      pertHamiltonian (pertScale N) env.2.2.1 env.2.1 (pertExtSpinRestr σ)
  let E' : (Fin (N + 0) → Bool) → RuelleLeaf k B → ℝ := fun σ α ↦
    (2 * Real.sqrt t)⁻¹ * canonHamiltonianK β σ env.1 -
      (2 * Real.sqrt (1 - t))⁻¹ *
        ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
          leafField (pspinInc β K q) (env.2.2.2.2.1 i) α +
      (2 * Real.sqrt t)⁻¹ *
        ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α
  have hE (σ : Fin (N + 0) → Bool) (α : RuelleLeaf k B) :
      HasDerivAt (E σ α) (E' σ α) t := by
    have hH_eq : (fun s ↦ canonHamiltonianK (fun p ↦ Real.sqrt s * β p) σ env.1) =
        fun s ↦ Real.sqrt s * canonHamiltonianK β σ env.1 := by
      ext s; simp only [canonHamiltonianK_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [coeffK_def]; ring
    have hH : HasDerivAt (fun s ↦ canonHamiltonianK (fun p ↦ Real.sqrt s * β p) σ env.1)
        ((2 * Real.sqrt t)⁻¹ * canonHamiltonianK β σ env.1) t := by
      rw [hH_eq]; exact hsqrt_t.mul_const _
    have hF0 : HasDerivAt
        (fun s ↦ ruelleInterpF₀ N β K h B q s env.2.2.2.2.1 env.2.2.2.2.2 σ α)
        (-(2 * Real.sqrt (1 - t))⁻¹ *
            ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
              leafField (pspinInc β K q) (env.2.2.2.2.1 i) α +
          (2 * Real.sqrt t)⁻¹ *
            ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α) t := by
      have hG := hsqrt_1mt.mul_const
        (∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
          leafField (pspinInc β K q) (env.2.2.2.2.1 i) α)
      have hR := hsqrt_t.mul_const
        (∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α)
      exact (((hasDerivAt_const t (h * ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)))).add
        hG).add hR).congr_deriv (by ring)
    have hP := hasDerivAt_const t
      (pertHamiltonian (pertScale N) env.2.2.1 env.2.1 (pertExtSpinRestr σ))
    exact ((hH.add hF0).add hP).congr_deriv (by dsimp only [E']; ring)
  have hZ : HasDerivAt (fun s ↦ ruelleInterpZ N K β h m B q s env)
      (∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
        ruelleLeafProbGood m B env.2.2.2.1 α * Real.exp (E σ α t) * E' σ α) t := by
    have hZ_eq : (fun s ↦ ruelleInterpZ N K β h m B q s env) =
        fun s ↦ ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
          ruelleLeafProbGood m B env.2.2.2.1 α * Real.exp (E σ α s) := by ext s; rfl
    rw [hZ_eq]
    exact HasDerivAt.fun_sum fun σ _ ↦ HasDerivAt.fun_sum fun α _ ↦
      ((hE σ α).exp.const_mul (ruelleLeafProbGood m B env.2.2.2.1 α)).congr_deriv (by ring)
  have hlog := hZ.log (ruelleInterpZ_pos N K β h m hB q t env).ne'
  refine hlog.congr_deriv ?_
  rw [ruelleInterpDerivPt, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [ruelleInterpW]
  dsimp only [E, E']
  ring

private lemma integrable_leafField_eval' {k : ℕ} (B : Fin k → ℕ) (a : Fin k → ℝ)
    (α : RuelleLeaf k B) :
    Integrable (fun ωG : RuelleGaussState k B ↦ |leafField a ωG α|)
      (ruelleGaussMeasure k B) := by
  have hg := (hasGaussianLaw_leafField (V := Unit) (B := B) a (fun _ ↦ α)).eval ()
  exact (hg.memLp_two.integrable one_le_two).norm

private lemma integrable_env_x_abs (N K k : ℕ) (B : Fin k → ℕ) (p : IdxK (N + 0) K) :
    Integrable (fun env : RuelleInterpEnv N K k B ↦ |env.1 p|)
      (ruelleInterpMeasure N K k B) := by
  have hmp : MeasurePreserving (fun env : RuelleInterpEnv N K k B ↦ env.1 p)
      (ruelleInterpMeasure N K k B) (gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : IdxK (N + 0) K ↦ gaussianReal 0 1) p).comp
      measurePreserving_fst
  exact hmp.integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

private lemma measurePreserving_env_G1_ibp (N K k : ℕ) (B : Fin k → ℕ) (i : Fin N) :
    MeasurePreserving (fun env : RuelleInterpEnv N K k B ↦ env.2.2.2.2.1 i)
      (ruelleInterpMeasure N K k B) (ruelleGaussMeasure k B) := by
  let μG := Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B
  exact (((((measurePreserving_eval (fun _ : Fin N ↦ ruelleGaussMeasure k B) i).comp
    (measurePreserving_fst (μ := μG) (ν := μG))).comp
    (measurePreserving_snd (μ := ruelleWeightMeasure k B) (ν := μG.prod μG))).comp
    (measurePreserving_snd (μ := pertParamMeasure N)
      (ν := (ruelleWeightMeasure k B).prod (μG.prod μG)))).comp
    (measurePreserving_snd (μ := pertCouplingMeasure N N)
      (ν := (pertParamMeasure N).prod ((ruelleWeightMeasure k B).prod (μG.prod μG))))).comp
    (measurePreserving_snd (μ := canonMeasureK (N + 0) K)
      (ν := (pertCouplingMeasure N N).prod ((pertParamMeasure N).prod
        ((ruelleWeightMeasure k B).prod (μG.prod μG)))))

private lemma measurePreserving_env_G2_ibp (N K k : ℕ) (B : Fin k → ℕ) (i : Fin N) :
    MeasurePreserving (fun env : RuelleInterpEnv N K k B ↦ env.2.2.2.2.2 i)
      (ruelleInterpMeasure N K k B) (ruelleGaussMeasure k B) := by
  let μG := Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B
  exact (((((measurePreserving_eval (fun _ : Fin N ↦ ruelleGaussMeasure k B) i).comp
    (measurePreserving_snd (μ := μG) (ν := μG))).comp
    (measurePreserving_snd (μ := ruelleWeightMeasure k B) (ν := μG.prod μG))).comp
    (measurePreserving_snd (μ := pertParamMeasure N)
      (ν := (ruelleWeightMeasure k B).prod (μG.prod μG)))).comp
    (measurePreserving_snd (μ := pertCouplingMeasure N N)
      (ν := (pertParamMeasure N).prod ((ruelleWeightMeasure k B).prod (μG.prod μG))))).comp
    (measurePreserving_snd (μ := canonMeasureK (N + 0) K)
      (ν := (pertCouplingMeasure N N).prod ((pertParamMeasure N).prod
        ((ruelleWeightMeasure k B).prod (μG.prod μG)))))

private lemma integrable_env_G_abs (N K k : ℕ) (B : Fin k → ℕ)
    (a : Fin k → ℝ) (i : Fin N) (α : RuelleLeaf k B) :
    Integrable (fun env : RuelleInterpEnv N K k B ↦ |leafField a (env.2.2.2.2.1 i) α|)
      (ruelleInterpMeasure N K k B) :=
  (measurePreserving_env_G1_ibp N K k B i).integrable_comp_of_integrable
    (integrable_leafField_eval' B a α)

private lemma integrable_env_R_abs (N K k : ℕ) (B : Fin k → ℕ)
    (a : Fin k → ℝ) (i : Fin N) (α : RuelleLeaf k B) :
    Integrable (fun env : RuelleInterpEnv N K k B ↦ |leafField a (env.2.2.2.2.2 i) α|)
      (ruelleInterpMeasure N K k B) :=
  (measurePreserving_env_G2_ibp N K k B i).integrable_comp_of_integrable
    (integrable_leafField_eval' B a α)

private lemma measurable_ruelleInterpDerivPt (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ) (t : ℝ) :
    Measurable (ruelleInterpDerivPt N K β h m B q t) := by
  change Measurable fun env : RuelleInterpEnv N K k B ↦ ruelleInterpDerivPt N K β h m B q t env
  simp_rw [ruelleInterpDerivPt, canonHamiltonianK_def]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦
    Finset.measurable_sum Finset.univ fun α _ ↦ ?_
  have hw := measurable_ruelleInterpW N K β h m B q t σ α
  have hx : Measurable (fun env : RuelleInterpEnv N K k B ↦
      ∑ p : IdxK (N + 0) K, coeffK (N + 0) K β σ p * env.1 p) :=
    Finset.measurable_sum Finset.univ fun p _ ↦
      measurable_const.mul ((measurable_pi_apply p).comp measurable_fst)
  have hG : Measurable (fun env : RuelleInterpEnv N K k B ↦
      ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
        leafField (pspinInc β K q) (env.2.2.2.2.1 i) α) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_leafField B (pspinInc β K q) α).comp
        ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
  have hR : Measurable (fun env : RuelleInterpEnv N K k B ↦
      ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_leafField B (pspinRadInc β K q) α).comp
        ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  exact hw.mul (((measurable_const.mul hx).sub (measurable_const.mul hG)).add
    (measurable_const.mul hR))

lemma hasDerivAt_ruelleInterpΦ (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (ruelleInterpΦ N K β h m B q)
      ((N : ℝ)⁻¹ * ∫ env, ruelleInterpDerivPt N K β h m B q t env
        ∂ruelleInterpMeasure N K k B) t := by
  let μ := ruelleInterpMeasure N K k B
  let η : ℝ := min t (1 - t) / 2
  have hη : 0 < η := by
    have : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
    dsimp only [η]; linarith
  have hball_Ioo : ∀ s ∈ Metric.ball t η, s ∈ Set.Ioo (0 : ℝ) 1 := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hη1 : η ≤ t / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
    have hη2 : η ≤ (1 - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
    constructor <;> linarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
  have hs_lo : ∀ s ∈ Metric.ball t η, t / 2 ≤ s ∧ (1 - t) / 2 ≤ 1 - s := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hη1 : η ≤ t / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
    have hη2 : η ≤ (1 - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
    constructor <;> linarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
  set C₁ : ℝ := (2 * Real.sqrt (t / 2))⁻¹
  set C₂ : ℝ := (2 * Real.sqrt ((1 - t) / 2))⁻¹
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  let bound : RuelleInterpEnv N K k B → ℝ := fun env ↦
    C₁ * (∑ p : IdxK (N + 0) K, interpMaxCoeffK (N + 0) K β p * |env.1 p|) +
      C₂ * (∑ i : Fin N, ∑ α : RuelleLeaf k B,
        |leafField (pspinInc β K q) (env.2.2.2.2.1 i) α|) +
      C₁ * (∑ i : Fin N, ∑ α : RuelleLeaf k B,
        |leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α|)
  have h_bound : ∀ᵐ env ∂μ, ∀ s ∈ Metric.ball t η,
      ‖ruelleInterpDerivPt N K β h m B q s env‖ ≤ bound env := by
    refine ae_of_all _ fun env s hs ↦ ?_
    have h1 : (2 * Real.sqrt s)⁻¹ ≤ C₁ :=
      inv_anti₀ (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith [ht.1])))
        (by gcongr; exact (hs_lo s hs).1)
    have h2 : (2 * Real.sqrt (1 - s))⁻¹ ≤ C₂ :=
      inv_anti₀ (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith [ht.2])))
        (by gcongr; exact (hs_lo s hs).2)
    have hpt (σ : Fin (N + 0) → Bool) (α : RuelleLeaf k B) :
        |(2 * Real.sqrt s)⁻¹ * canonHamiltonianK β σ env.1 -
            (2 * Real.sqrt (1 - s))⁻¹ *
              ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
                leafField (pspinInc β K q) (env.2.2.2.2.1 i) α +
            (2 * Real.sqrt s)⁻¹ *
              ∑ i : Fin N,
                leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α| ≤ bound env := by
      have ha : |(2 * Real.sqrt s)⁻¹ * canonHamiltonianK β σ env.1| ≤
          C₁ * ∑ p : IdxK (N + 0) K, interpMaxCoeffK (N + 0) K β p * |env.1 p| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul h1 ((abs_canonHamiltonianK_le' β σ env.1).trans (Finset.sum_le_sum
          fun p _ ↦ mul_le_mul_of_nonneg_right (abs_coeffK_le' (N + 0) K β σ p)
            (abs_nonneg _))) (abs_nonneg _) hC₁
      have hb : |(2 * Real.sqrt (1 - s))⁻¹ *
          ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
            leafField (pspinInc β K q) (env.2.2.2.2.1 i) α| ≤
          C₂ * ∑ i : Fin N, ∑ α' : RuelleLeaf k B,
            |leafField (pspinInc β K q) (env.2.2.2.2.1 i) α'| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul h2 ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
          fun i _ ↦ ?_)) (abs_nonneg _) hC₂
        rw [abs_mul, abs_isingSpin, one_mul]
        exact Finset.single_le_sum
          (f := fun α' ↦ |leafField (pspinInc β K q) (env.2.2.2.2.1 i) α'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α)
      have hc : |(2 * Real.sqrt s)⁻¹ *
          ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α| ≤
          C₁ * ∑ i : Fin N, ∑ α' : RuelleLeaf k B,
            |leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α'| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul h1 ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
          fun i _ ↦ Finset.single_le_sum
            (f := fun α' ↦ |leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α))) (abs_nonneg _) hC₁
      linarith [abs_add_le
        ((2 * Real.sqrt s)⁻¹ * canonHamiltonianK β σ env.1 -
          (2 * Real.sqrt (1 - s))⁻¹ *
            ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
              leafField (pspinInc β K q) (env.2.2.2.2.1 i) α)
        ((2 * Real.sqrt s)⁻¹ *
          ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α),
        abs_sub
          ((2 * Real.sqrt s)⁻¹ * canonHamiltonianK β σ env.1)
          ((2 * Real.sqrt (1 - s))⁻¹ *
            ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
              leafField (pspinInc β K q) (env.2.2.2.2.1 i) α)]
    rw [Real.norm_eq_abs, ruelleInterpDerivPt]
    calc |∑ σ, ∑ α, ruelleInterpW N K β h m B q s env σ α * _|
        ≤ ∑ σ, ∑ α, |ruelleInterpW N K β h m B q s env σ α * _| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ σ, ∑ α, ruelleInterpW N K β h m B q s env σ α * bound env := by
          refine Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun α _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q s env σ α)]
          exact mul_le_mul_of_nonneg_left (hpt σ α)
            (ruelleInterpW_nonneg N K β h m hB q s env σ α)
      _ = bound env := by
          simp_rw [← Finset.sum_mul, sum_ruelleInterpW N K β h m hB q s env, one_mul]
  have h_bound_int : Integrable bound μ := by
    have h1 : Integrable (fun env : RuelleInterpEnv N K k B ↦
        C₁ * ∑ p : IdxK (N + 0) K, interpMaxCoeffK (N + 0) K β p * |env.1 p|) μ :=
      (integrable_finsetSum Finset.univ fun p _ ↦
        (integrable_env_x_abs N K k B p).const_mul _).const_mul _
    have h2 : Integrable (fun env : RuelleInterpEnv N K k B ↦
        C₂ * ∑ i : Fin N, ∑ α : RuelleLeaf k B,
          |leafField (pspinInc β K q) (env.2.2.2.2.1 i) α|) μ :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun α _ ↦
          integrable_env_G_abs N K k B (pspinInc β K q) i α).const_mul _
    have h3 : Integrable (fun env : RuelleInterpEnv N K k B ↦
        C₁ * ∑ i : Fin N, ∑ α : RuelleLeaf k B,
          |leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α|) μ :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun α _ ↦
          integrable_env_R_abs N K k B (pspinRadInc β K q) i α).const_mul _
    exact (h1.add h2).add h3
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun env ↦ ruelleInterpLogZ N K β h m B q s env) μ :=
    Eventually.of_forall fun s ↦
      (measurable_ruelleInterpLogZ N K β h m B q s).aestronglyMeasurable
  have hF_int : Integrable (fun env ↦ ruelleInterpLogZ N K β h m B q t env) μ :=
    integrable_ruelleInterpLogZ N K β h m hB q ⟨ht.1.le, ht.2.le⟩
  have hF'_meas : AEStronglyMeasurable
      (fun env ↦ ruelleInterpDerivPt N K β h m B q t env) μ :=
    (measurable_ruelleInterpDerivPt N K β h m B q t).aestronglyMeasurable
  have h_diff_pt : ∀ᵐ env ∂μ, ∀ s ∈ Metric.ball t η,
      HasDerivAt (fun u ↦ ruelleInterpLogZ N K β h m B q u env)
        (ruelleInterpDerivPt N K β h m B q s env) s :=
    ae_of_all _ fun env s hs ↦
      hasDerivAt_ruelleInterpLogZ_t N K β h m hB q env (hball_Ioo s hs)
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη))
    hF_meas hF_int hF'_meas h_bound h_bound_int h_diff_pt).2
  exact hderiv_int.const_mul (N : ℝ)⁻¹

end RuelleInterpDeriv

section RuelleInterpIBP

private lemma hasDerivAt_boltzmann_expect {S : Type*} [Fintype S]
    {c : S → ℝ} (hc : ∀ s, 0 ≤ c s) (hne : ∃ s, 0 < c s)
    (b f v : S → ℝ) (lam y : ℝ) :
    let Z : ℝ → ℝ := fun u ↦ ∑ s : S, c s * Real.exp (b s + (lam * u) * v s)
    let W : ℝ → S → ℝ := fun u s ↦ c s * Real.exp (b s + (lam * u) * v s) / Z u
    HasDerivAt (fun u ↦ ∑ s : S, W u s * f s)
      (lam * (∑ s : S, W y s * (f s * v s) -
        ∑ s : S, ∑ s' : S, W y s * W y s' * f s * v s')) y := by
  intro Z W
  obtain ⟨s₀, hs₀⟩ := hne
  have hZpos : 0 < Z y := by
    change 0 < ∑ s : S, c s * Real.exp (b s + (lam * y) * v s)
    exact lt_of_lt_of_le (mul_pos hs₀ (Real.exp_pos (b s₀ + (lam * y) * v s₀)))
      (Finset.single_le_sum
        (fun s _ ↦ mul_nonneg (hc s) (Real.exp_pos (b s + (lam * y) * v s)).le)
        (Finset.mem_univ s₀))
  let N : ℝ → ℝ := fun u ↦ ∑ s : S, c s * Real.exp (b s + (lam * u) * v s) * f s
  have hexp (s : S) : HasDerivAt (fun u ↦ Real.exp (b s + (lam * u) * v s))
      (Real.exp (b s + (lam * y) * v s) * (lam * v s)) y := by
    have h1 := ((hasDerivAt_id y).const_mul lam).mul_const (v s)
    have hlin : HasDerivAt (fun u ↦ b s + (lam * u) * v s) (lam * v s) y := by
      simpa using h1.const_add (b s)
    exact hlin.exp
  have hN : HasDerivAt N
      (∑ s : S, c s * (Real.exp (b s + (lam * y) * v s) * (lam * v s)) * f s) y :=
    HasDerivAt.fun_sum fun s _ ↦ ((hexp s).const_mul (c s)).mul_const (f s)
  have hZ : HasDerivAt Z
      (∑ s : S, c s * (Real.exp (b s + (lam * y) * v s) * (lam * v s))) y :=
    HasDerivAt.fun_sum fun s _ ↦ (hexp s).const_mul (c s)
  have hdiv := hN.div hZ hZpos.ne'
  have hfun : (fun u ↦ ∑ s : S, W u s * f s) = fun u ↦ N u / Z u := by
    ext u; dsimp only [W, N]; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hfun]
  refine hdiv.congr_deriv ?_
  have h1 : (∑ s : S, c s * (Real.exp (b s + (lam * y) * v s) * (lam * v s)) * f s) / Z y =
      lam * ∑ s : S, W y s * (f s * v s) := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp only [W]; ring
  have h2 : (∑ s : S, c s * (Real.exp (b s + (lam * y) * v s) * (lam * v s))) / Z y =
      lam * ∑ s' : S, W y s' * v s' := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_; dsimp only [W]; ring
  have hNY : N y / Z y = ∑ s : S, W y s * f s := by
    dsimp only [N, W]; simp_rw [Finset.sum_div, div_mul_eq_mul_div]
  set A : ℝ := ∑ s : S, c s * (Real.exp (b s + (lam * y) * v s) * (lam * v s)) * f s
  set B : ℝ := ∑ s : S, c s * (Real.exp (b s + (lam * y) * v s) * (lam * v s))
  calc (A * Z y - N y * B) / Z y ^ 2
      = A / Z y - (N y / Z y) * (B / Z y) := by
        field_simp [hZpos.ne']
    _ = lam * (∑ s : S, W y s * (f s * v s) -
          (∑ s : S, W y s * f s) * (∑ s' : S, W y s' * v s')) := by rw [h1, h2, hNY]; ring
    _ = _ := by
        congr 1; congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring

private lemma integrable_ruelleInterp_weighted_sum (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) (t : ℝ)
    (f : RuelleInterpEnv N K k B → (Fin (N + 0) → Bool) → RuelleLeaf k B → ℝ)
    (hf_meas : ∀ σ α, Measurable fun env ↦ f env σ α)
    (dom : RuelleInterpEnv N K k B → ℝ) (hdom : Integrable dom (ruelleInterpMeasure N K k B))
    (hbound : ∀ env σ α, |f env σ α| ≤ dom env) :
    Integrable (fun env : RuelleInterpEnv N K k B ↦
        ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
          ruelleInterpW N K β h m B q t env σ α * f env σ α)
      (ruelleInterpMeasure N K k B) := by
  have hm : Measurable (fun env : RuelleInterpEnv N K k B ↦
      ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
        ruelleInterpW N K β h m B q t env σ α * f env σ α) :=
    Finset.measurable_sum Finset.univ fun σ _ ↦ Finset.measurable_sum Finset.univ fun α _ ↦
      (measurable_ruelleInterpW N K β h m B q t σ α).mul (hf_meas σ α)
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun env ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α * f env σ α|
      ≤ ∑ σ, ∑ α, |ruelleInterpW N K β h m B q t env σ α * f env σ α| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α * dom env := by
        refine Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun α _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q t env σ α)]
        exact mul_le_mul_of_nonneg_left (hbound env σ α)
          (ruelleInterpW_nonneg N K β h m hB q t env σ α)
    _ = dom env := by
        simp_rw [← Finset.sum_mul, sum_ruelleInterpW N K β h m hB q t env, one_mul]

lemma integrable_ruelleInterp_x_term (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) (t : ℝ) :
    Integrable (fun env : RuelleInterpEnv N K k B ↦
        ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
          ruelleInterpW N K β h m B q t env σ α * canonHamiltonianK β σ env.1)
      (ruelleInterpMeasure N K k B) :=
  integrable_ruelleInterp_weighted_sum N K β h m hB q t
    (fun env σ _ ↦ canonHamiltonianK β σ env.1)
    (fun σ _ ↦ by
      simp_rw [canonHamiltonianK_def]
      exact Finset.measurable_sum Finset.univ fun p _ ↦
        measurable_const.mul ((measurable_pi_apply p).comp measurable_fst))
    (fun env ↦ ∑ p : IdxK (N + 0) K, interpMaxCoeffK (N + 0) K β p * |env.1 p|)
    (integrable_finsetSum Finset.univ fun p _ ↦ (integrable_env_x_abs N K k B p).const_mul _)
    (fun env σ _ ↦ (abs_canonHamiltonianK_le' β σ env.1).trans
      (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right
        (abs_coeffK_le' (N + 0) K β σ p) (abs_nonneg _)))

lemma integrable_ruelleInterp_G_term (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) (t : ℝ) :
    Integrable (fun env : RuelleInterpEnv N K k B ↦
        ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
          ruelleInterpW N K β h m B q t env σ α *
            ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
              leafField (pspinInc β K q) (env.2.2.2.2.1 i) α)
      (ruelleInterpMeasure N K k B) :=
  integrable_ruelleInterp_weighted_sum N K β h m hB q t
    (fun env σ α ↦ ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
      leafField (pspinInc β K q) (env.2.2.2.2.1 i) α)
    (fun σ α ↦ Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_leafField B (pspinInc β K q) α).comp
        ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))
    (fun env ↦ ∑ i : Fin N, ∑ α : RuelleLeaf k B,
      |leafField (pspinInc β K q) (env.2.2.2.2.1 i) α|)
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun α _ ↦
      integrable_env_G_abs N K k B (pspinInc β K q) i α)
    (fun env σ α ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_isingSpin, one_mul]
      exact Finset.single_le_sum
        (f := fun α' ↦ |leafField (pspinInc β K q) (env.2.2.2.2.1 i) α'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α)))

lemma integrable_ruelleInterp_R_term (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) (t : ℝ) :
    Integrable (fun env : RuelleInterpEnv N K k B ↦
        ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
          ruelleInterpW N K β h m B q t env σ α *
            ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α)
      (ruelleInterpMeasure N K k B) :=
  integrable_ruelleInterp_weighted_sum N K β h m hB q t
    (fun env _ α ↦ ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α)
    (fun _ α ↦ Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_leafField B (pspinRadInc β K q) α).comp
        ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
    (fun env ↦ ∑ i : Fin N, ∑ α : RuelleLeaf k B,
      |leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α|)
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun α _ ↦
      integrable_env_R_abs N K k B (pspinRadInc β K q) i α)
    (fun env _ α ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum
        (f := fun α' ↦ |leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α)))

lemma ruelleInterp_x_ibp {N : ℕ} (hN : 1 ≤ N) (K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (2 * Real.sqrt t)⁻¹ * ∫ env,
        ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
          ruelleInterpW N K β h m B q t env σ α * canonHamiltonianK β σ env.1
        ∂ruelleInterpMeasure N K k B =
      (1 / 2 : ℝ) * (N : ℝ) * ∫ env,
        (pSpinCovSeries (βTrunc K β) 1 -
          ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
            ∑ τ : Fin (N + 0) → Bool, ∑ γ : RuelleLeaf k B,
              ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
                pSpinCovSeries (βTrunc K β) (pSpinOverlap σ τ))
        ∂ruelleInterpMeasure N K k B := by
  let μx := canonMeasureK (N + 0) K
  let μrest := (pertCouplingMeasure N N).prod
    ((pertParamMeasure N).prod
      ((ruelleWeightMeasure k B).prod
        ((Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B).prod
          (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B))))
  have hsqt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
  have hint_full := integrable_ruelleInterp_x_term N K β h m hB q t
  let S := (Fin (N + 0) → Bool) × RuelleLeaf k B
  let Cξ : ℝ := ∑ p : Fin K, (β (p.1 + 2)) ^ 2
  have hξ_bd (r : ℝ) (hr : |r| ≤ 1) : |pSpinCovSeries (βTrunc K β) r| ≤ Cξ := by
    rw [pSpinCovSeries_def]
    have hz : ∀ p ∉ Finset.range K,
        (βTrunc K β (p + 2)) ^ 2 * r ^ (p + 2) = 0 := fun p hp ↦ by
      simp [βTrunc_def, show ¬ p + 2 < K + 2 by rw [Finset.mem_range] at hp; omega]
    dsimp only [Cξ]
    rw [tsum_eq_sum hz, Fin.sum_univ_eq_sum_range (fun p ↦ (β (p + 2)) ^ 2) K]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    have hp' : p + 2 < K + 2 := by rw [Finset.mem_range] at hp; omega
    simp only [βTrunc_def, hp', ↓reduceIte]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg r) hr)
  have hrhs_int : Integrable (fun env : RuelleInterpEnv N K k B ↦
      pSpinCovSeries (βTrunc K β) 1 -
        ∑ σ, ∑ α, ∑ τ, ∑ γ,
          ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
            pSpinCovSeries (βTrunc K β) (pSpinOverlap σ τ)) (ruelleInterpMeasure N K k B) :=
    (integrable_const _).sub (integrable_ruelleInterpW_double_sum N K β h m hB q t
      (fun σ _ τ _ ↦ pSpinCovSeries (βTrunc K β) (pSpinOverlap σ τ)) Cξ
      fun σ _ τ _ ↦ hξ_bd _ (abs_pSpinOverlap_le_one σ τ))
  have hinner (rest : (PertSpinIdx N N → ℝ) × (Fin N → ℝ) × RuelleWeightState k B ×
      (Fin N → RuelleGaussState k B) × (Fin N → RuelleGaussState k B)) :
      (∫ x : IdxK (N + 0) K → ℝ, ∑ σ, ∑ α,
          ruelleInterpW N K β h m B q t (x, rest) σ α * canonHamiltonianK β σ x ∂μx) =
        Real.sqrt t * (N : ℝ) * ∫ x : IdxK (N + 0) K → ℝ,
          (pSpinCovSeries (βTrunc K β) 1 -
            ∑ σ, ∑ α, ∑ τ, ∑ γ,
              ruelleInterpW N K β h m B q t (x, rest) σ α *
                ruelleInterpW N K β h m B q t (x, rest) τ γ *
                pSpinCovSeries (βTrunc K β) (pSpinOverlap σ τ)) ∂μx := by
    have hsplit_x (x : IdxK (N + 0) K → ℝ) :
        (∑ σ, ∑ α, ruelleInterpW N K β h m B q t (x, rest) σ α *
            canonHamiltonianK β σ x) =
          ∑ p : IdxK (N + 0) K, x p * ∑ s : S,
            ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 * coeffK (N + 0) K β s.1 p := by
      simp_rw [canonHamiltonianK_def, Finset.mul_sum]
      calc ∑ σ, ∑ α, ∑ p, ruelleInterpW N K β h m B q t (x, rest) σ α *
              (coeffK (N + 0) K β σ p * x p)
          = ∑ σ, ∑ p, ∑ α, ruelleInterpW N K β h m B q t (x, rest) σ α *
              (coeffK (N + 0) K β σ p * x p) :=
            Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
        _ = ∑ p, ∑ σ, ∑ α, ruelleInterpW N K β h m B q t (x, rest) σ α *
              (coeffK (N + 0) K β σ p * x p) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun p _ ↦ by
            dsimp only [S]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
            dsimp only; ring
    have hp_int (p : IdxK (N + 0) K) : Integrable (fun x : IdxK (N + 0) K → ℝ ↦
        x p * ∑ s : S, ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
          coeffK (N + 0) K β s.1 p) μx := by
      have hm : Measurable (fun x : IdxK (N + 0) K → ℝ ↦
          x p * ∑ s : S, ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
            coeffK (N + 0) K β s.1 p) :=
        (measurable_pi_apply p).mul (Finset.measurable_sum Finset.univ fun s _ ↦
          ((measurable_ruelleInterpW N K β h m B q t s.1 s.2).comp
            (measurable_id.prodMk measurable_const)).mul measurable_const)
      refine ((integrable_eval_absK' (N + 0) K p).const_mul (interpMaxCoeffK (N + 0) K β p)).mono'
        hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm (interpMaxCoeffK (N + 0) K β p)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |∑ s : S, ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 * coeffK (N + 0) K β s.1 p|
          ≤ ∑ s : S, ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
              interpMaxCoeffK (N + 0) K β p := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q t (x, rest) s.1 s.2)]
            exact mul_le_mul_of_nonneg_left (abs_coeffK_le' (N + 0) K β s.1 p)
              (ruelleInterpW_nonneg N K β h m hB q t (x, rest) s.1 s.2)
        _ = interpMaxCoeffK (N + 0) K β p := by
            dsimp only [S]
            rw [← Finset.sum_mul, Fintype.sum_prod_type,
              sum_ruelleInterpW N K β h m hB q t (x, rest), one_mul]
    let F_p (p : IdxK (N + 0) K) (x : IdxK (N + 0) K → ℝ) : ℝ :=
      ∑ s : S, ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
          (coeffK (N + 0) K β s.1 p * coeffK (N + 0) K β s.1 p) -
        ∑ s : S, ∑ s' : S,
          ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
            ruelleInterpW N K β h m B q t (x, rest) s'.1 s'.2 *
            coeffK (N + 0) K β s.1 p * coeffK (N + 0) K β s'.1 p
    have hFp_bd (p : IdxK (N + 0) K) (x : IdxK (N + 0) K → ℝ) :
        |F_p p x| ≤ 2 * interpMaxCoeffK (N + 0) K β p ^ 2 := by
      have hb1 : |∑ s : S, ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
          (coeffK (N + 0) K β s.1 p * coeffK (N + 0) K β s.1 p)| ≤
          interpMaxCoeffK (N + 0) K β p ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ s : S, |ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
              (coeffK (N + 0) K β s.1 p * coeffK (N + 0) K β s.1 p)|
            ≤ ∑ s : S, ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
                interpMaxCoeffK (N + 0) K β p ^ 2 := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q t (x, rest) s.1 s.2),
                abs_mul, sq]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_coeffK_le' (N + 0) K β s.1 p)
                (abs_coeffK_le' (N + 0) K β s.1 p) (abs_nonneg _)
                (by rw [interpMaxCoeffK_def]; positivity))
                (ruelleInterpW_nonneg N K β h m hB q t (x, rest) s.1 s.2)
          _ = interpMaxCoeffK (N + 0) K β p ^ 2 := by
              dsimp only [S]
              rw [← Finset.sum_mul, Fintype.sum_prod_type,
                sum_ruelleInterpW N K β h m hB q t (x, rest), one_mul]
      have hb2 : |∑ s : S, ∑ s' : S,
          ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
            ruelleInterpW N K β h m B q t (x, rest) s'.1 s'.2 *
            coeffK (N + 0) K β s.1 p * coeffK (N + 0) K β s'.1 p| ≤
          interpMaxCoeffK (N + 0) K β p ^ 2 := by
        have hsum : ∑ s : S, ∑ s' : S,
            |ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
              ruelleInterpW N K β h m B q t (x, rest) s'.1 s'.2 *
              coeffK (N + 0) K β s.1 p * coeffK (N + 0) K β s'.1 p| ≤
            ∑ s : S, ∑ s' : S,
              ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
                ruelleInterpW N K β h m B q t (x, rest) s'.1 s'.2 *
                interpMaxCoeffK (N + 0) K β p ^ 2 := by
          refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun s' _ ↦ ?_
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q t (x, rest) s.1 s.2),
            abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q t (x, rest) s'.1 s'.2),
            sq, mul_assoc (_ * _)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_coeffK_le' (N + 0) K β s.1 p)
            (abs_coeffK_le' (N + 0) K β s'.1 p) (abs_nonneg _)
            (by rw [interpMaxCoeffK_def]; positivity))
            (mul_nonneg (ruelleInterpW_nonneg N K β h m hB q t (x, rest) s.1 s.2)
              (ruelleInterpW_nonneg N K β h m hB q t (x, rest) s'.1 s'.2))
        refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦
          Finset.abs_sum_le_sum_abs _ _)).trans (hsum.trans_eq ?_)
        calc ∑ s : S, ∑ s' : S,
              ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
                ruelleInterpW N K β h m B q t (x, rest) s'.1 s'.2 *
                interpMaxCoeffK (N + 0) K β p ^ 2
            = ∑ s : S, ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
                ((∑ s' : S, ruelleInterpW N K β h m B q t (x, rest) s'.1 s'.2) *
                  interpMaxCoeffK (N + 0) K β p ^ 2) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
          _ = interpMaxCoeffK (N + 0) K β p ^ 2 := by
              have hsumW : (∑ s : S, ruelleInterpW N K β h m B q t (x, rest) s.1 s.2) = 1 := by
                dsimp only [S]; rw [Fintype.sum_prod_type]
                exact sum_ruelleInterpW N K β h m hB q t (x, rest)
              simp_rw [hsumW, one_mul, ← Finset.sum_mul, hsumW, one_mul]
      exact (abs_sub _ _).trans (by linarith)
    have hFp_meas (p : IdxK (N + 0) K) : Measurable (F_p p) :=
      (Finset.measurable_sum Finset.univ fun s _ ↦
        ((measurable_ruelleInterpW N K β h m B q t s.1 s.2).comp
          (measurable_id.prodMk measurable_const)).mul measurable_const).sub
        (Finset.measurable_sum Finset.univ fun s _ ↦
          Finset.measurable_sum Finset.univ fun s' _ ↦
            ((((measurable_ruelleInterpW N K β h m B q t s.1 s.2).comp
              (measurable_id.prodMk measurable_const)).mul
              ((measurable_ruelleInterpW N K β h m B q t s'.1 s'.2).comp
                (measurable_id.prodMk measurable_const))).mul measurable_const).mul
              measurable_const)
    have hFp_int (p : IdxK (N + 0) K) : Integrable (F_p p) μx :=
      Integrable.of_bound (hFp_meas p).aestronglyMeasurable
        (2 * interpMaxCoeffK (N + 0) K β p ^ 2)
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hFp_bd p x)
    have hp_ibp (p : IdxK (N + 0) K) :
        (∫ x, x p * ∑ s : S, ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
            coeffK (N + 0) K β s.1 p ∂μx) =
          Real.sqrt t * ∫ x, F_p p x ∂μx := by
      have hupd : (∫ x, x p * ∑ s : S, ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
          coeffK (N + 0) K β s.1 p ∂μx) =
          ∫ x, ∫ y : ℝ, y * ∑ s : S,
            ruelleInterpW N K β h m B q t (Function.update x p y, rest) s.1 s.2 *
              coeffK (N + 0) K β s.1 p ∂gaussianReal 0 1 ∂μx := by
        have hup := (TauCeti.integral_integral_update_pi
          (fun _ : IdxK (N + 0) K ↦ gaussianReal 0 1) p (hp_int p)).symm
        exact hup.trans (integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae
          (ae_of_all _ fun y ↦ by simp)))
      rw [hupd]
      have hslice (x : IdxK (N + 0) K → ℝ) :
          (∫ y : ℝ, y * ∑ s : S,
              ruelleInterpW N K β h m B q t (Function.update x p y, rest) s.1 s.2 *
                coeffK (N + 0) K β s.1 p ∂gaussianReal 0 1) =
            Real.sqrt t * ∫ y : ℝ, F_p p (Function.update x p y) ∂gaussianReal 0 1 := by
        let c : S → ℝ := fun s ↦ ruelleLeafProbGood m B rest.2.2.1 s.2
        have hc : ∀ s, 0 ≤ c s := fun s ↦ ruelleLeafProbGood_nonneg m B hB rest.2.2.1 s.2
        have hne : ∃ s : S, 0 < c s := by
          by_contra hno; push Not at hno
          have hz : ∑ α : RuelleLeaf k B, ruelleLeafProbGood m B rest.2.2.1 α = 0 :=
            Finset.sum_eq_zero fun α _ ↦
              le_antisymm (hno (fun _ ↦ true, α)) (hc (fun _ ↦ true, α))
          linarith [sum_ruelleLeafProbGood_eq_one m B hB rest.2.2.1]
        let b : S → ℝ := fun s ↦
          canonHamiltonianK (fun r ↦ Real.sqrt t * β r) s.1 (Function.update x p 0) +
            ruelleInterpF₀ N β K h B q t rest.2.2.2.1 rest.2.2.2.2 s.1 s.2 +
            pertHamiltonian (pertScale N) rest.2.1 rest.1 (pertExtSpinRestr s.1)
        let v : S → ℝ := fun s ↦ coeffK (N + 0) K β s.1 p
        have hW_upd (y : ℝ) (s : S) :
            ruelleInterpW N K β h m B q t (Function.update x p y, rest) s.1 s.2 =
              c s * Real.exp (b s + (Real.sqrt t * y) * v s) /
                ∑ s' : S, c s' * Real.exp (b s' + (Real.sqrt t * y) * v s') := by
          have hexp_upd (s' : S) :
              canonHamiltonianK (fun r ↦ Real.sqrt t * β r) s'.1 (Function.update x p y) +
                  ruelleInterpF₀ N β K h B q t rest.2.2.2.1 rest.2.2.2.2 s'.1 s'.2 +
                  pertHamiltonian (pertScale N) rest.2.1 rest.1 (pertExtSpinRestr s'.1) =
                b s' + (Real.sqrt t * y) * v s' := by
            have hH : canonHamiltonianK (fun r ↦ Real.sqrt t * β r) s'.1
                  (Function.update x p y) -
                canonHamiltonianK (fun r ↦ Real.sqrt t * β r) s'.1
                  (Function.update x p 0) = (Real.sqrt t * y) * v s' := by
              simp only [canonHamiltonianK_def, ← Finset.sum_sub_distrib]
              have hterm (q' : IdxK (N + 0) K) :
                  coeffK (N + 0) K (fun r ↦ Real.sqrt t * β r) s'.1 q' *
                      Function.update x p y q' -
                    coeffK (N + 0) K (fun r ↦ Real.sqrt t * β r) s'.1 q' *
                      Function.update x p 0 q' =
                    if q' = p then (Real.sqrt t * y) * v s' else 0 := by
                by_cases hq' : q' = p
                · subst hq'; simp [v, coeffK_def]; ring
                · simp [hq']
              simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            dsimp only [b]; linarith
          dsimp only [ruelleInterpW, S]; simp only [ruelleInterpZ_def, pspinExtPartition_def]
          rw [Fintype.sum_prod_type]
          congr 2
          · rw [hexp_upd s]
          · ext σ
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hexp_upd (σ, a)]
        let g : ℝ → ℝ := fun y ↦ ∑ s : S,
          (c s * Real.exp (b s + (Real.sqrt t * y) * v s) /
            ∑ s' : S, c s' * Real.exp (b s' + (Real.sqrt t * y) * v s')) * v s
        have hg_eq (y : ℝ) :
            (∑ s : S, ruelleInterpW N K β h m B q t (Function.update x p y, rest) s.1 s.2 *
                coeffK (N + 0) K β s.1 p) = g y :=
          Finset.sum_congr rfl fun s _ ↦ by rw [hW_upd y s]
        have hderiv (y : ℝ) := hasDerivAt_boltzmann_expect hc hne b v v (Real.sqrt t) y
        have hdiff : Differentiable ℝ g := fun y ↦ (hderiv y).differentiableAt
        have hupd_meas : Measurable (fun y : ℝ ↦ Function.update x p y) := by
          refine Measurable.of_eval fun q' ↦ ?_
          by_cases hq' : q' = p
          · subst hq'; simp only [Function.update_self]; exact measurable_id
          · simp [hq', measurable_const]
        have h1_int : Integrable (fun y : ℝ ↦ y * g y) (gaussianReal 0 1) := by
          have hm1 : Measurable (fun y : ℝ ↦ y * g y) :=
            measurable_id.mul (Finset.measurable_sum Finset.univ fun s _ ↦ by
              simp_rw [← hW_upd _ s]
              exact ((measurable_ruelleInterpW N K β h m B q t s.1 s.2).comp
                (hupd_meas.prodMk measurable_const)).mul measurable_const)
          refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul
            (interpMaxCoeffK (N + 0) K β p)).mono' hm1.aestronglyMeasurable
            (ae_of_all _ fun y ↦ ?_)
          rw [← hg_eq y, Real.norm_eq_abs, abs_mul, mul_comm (interpMaxCoeffK (N + 0) K β p)]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |∑ s : S, ruelleInterpW N K β h m B q t (Function.update x p y, rest) s.1 s.2 *
                  coeffK (N + 0) K β s.1 p|
              ≤ ∑ s : S, ruelleInterpW N K β h m B q t (Function.update x p y, rest) s.1 s.2 *
                  interpMaxCoeffK (N + 0) K β p := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
                rw [abs_mul, abs_of_nonneg (ruelleInterpW_nonneg N K β h m hB q t
                  (Function.update x p y, rest) s.1 s.2)]
                exact mul_le_mul_of_nonneg_left (abs_coeffK_le' (N + 0) K β s.1 p)
                  (ruelleInterpW_nonneg N K β h m hB q t (Function.update x p y, rest) s.1 s.2)
            _ = interpMaxCoeffK (N + 0) K β p := by
                dsimp only [S]
                rw [← Finset.sum_mul, Fintype.sum_prod_type,
                  sum_ruelleInterpW N K β h m hB q t (Function.update x p y, rest), one_mul]
        have hder_eq (y : ℝ) : deriv g y = Real.sqrt t * F_p p (Function.update x p y) := by
          rw [(hderiv y).deriv]; simp_rw [← hW_upd y]; rfl
        have h2_int : Integrable (deriv g) (gaussianReal 0 1) := by
          rw [show deriv g = fun y ↦ Real.sqrt t * F_p p (Function.update x p y) from
            funext hder_eq]
          exact Integrable.of_bound
            ((measurable_const.mul ((hFp_meas p).comp hupd_meas)).aestronglyMeasurable)
            (Real.sqrt t * (2 * interpMaxCoeffK (N + 0) K β p ^ 2)) (ae_of_all _ fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              exact mul_le_mul_of_nonneg_left (hFp_bd p _) (Real.sqrt_nonneg _))
        have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
          g hdiff h1_int h2_int
        calc (∫ y, y * ∑ s : S, ruelleInterpW N K β h m B q t
                (Function.update x p y, rest) s.1 s.2 *
                coeffK (N + 0) K β s.1 p ∂gaussianReal 0 1)
            = ∫ y, y * g y ∂gaussianReal 0 1 :=
              integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hg_eq y])
          _ = ∫ y, deriv g y ∂gaussianReal 0 1 := hibp
          _ = _ := by simp_rw [hder_eq, integral_const_mul]
      simp_rw [hslice, integral_const_mul]
      congr 1
      exact TauCeti.integral_integral_update_pi
        (fun _ : IdxK (N + 0) K ↦ gaussianReal 0 1) p (hFp_int p)
    have hpt (x : IdxK (N + 0) K → ℝ) :
        ∑ p : IdxK (N + 0) K, F_p p x =
          (N : ℝ) * (pSpinCovSeries (βTrunc K β) 1 -
            ∑ σ, ∑ α, ∑ τ, ∑ γ,
              ruelleInterpW N K β h m B q t (x, rest) σ α *
                ruelleInterpW N K β h m B q t (x, rest) τ γ *
                pSpinCovSeries (βTrunc K β) (pSpinOverlap σ τ)) := by
      have hN0 : 1 ≤ N + 0 := hN
      have hdiag : (∑ p : IdxK (N + 0) K, ∑ s : S,
          ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
            (coeffK (N + 0) K β s.1 p * coeffK (N + 0) K β s.1 p)) =
          (N : ℝ) * pSpinCovSeries (βTrunc K β) 1 := by
        rw [Finset.sum_comm]
        calc ∑ s : S, ∑ p, ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
                (coeffK (N + 0) K β s.1 p * coeffK (N + 0) K β s.1 p)
            = ∑ s : S, ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
                ((N : ℝ) * pSpinCovSeries (βTrunc K β) 1) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [← Finset.mul_sum, sum_coeffK_mul_eq hN0 β s.1 s.1,
                pSpinOverlap_self hN0 s.1]
              rfl
          _ = (N : ℝ) * pSpinCovSeries (βTrunc K β) 1 := by
              dsimp only [S]
              rw [← Finset.sum_mul, Fintype.sum_prod_type,
                sum_ruelleInterpW N K β h m hB q t (x, rest), one_mul]
      have hoff : (∑ p : IdxK (N + 0) K, ∑ s : S, ∑ s' : S,
          ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
            ruelleInterpW N K β h m B q t (x, rest) s'.1 s'.2 *
            coeffK (N + 0) K β s.1 p * coeffK (N + 0) K β s'.1 p) =
          (N : ℝ) * ∑ σ, ∑ α, ∑ τ, ∑ γ,
            ruelleInterpW N K β h m B q t (x, rest) σ α *
              ruelleInterpW N K β h m B q t (x, rest) τ γ *
              pSpinCovSeries (βTrunc K β) (pSpinOverlap σ τ) := by
        rw [Finset.sum_comm]
        have h1 : ∀ s : S,
            (∑ p : IdxK (N + 0) K, ∑ s' : S,
              ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
                ruelleInterpW N K β h m B q t (x, rest) s'.1 s'.2 *
                coeffK (N + 0) K β s.1 p * coeffK (N + 0) K β s'.1 p) =
              (N : ℝ) * ∑ s' : S,
                ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
                  ruelleInterpW N K β h m B q t (x, rest) s'.1 s'.2 *
                  pSpinCovSeries (βTrunc K β) (pSpinOverlap s.1 s'.1) := fun s ↦ by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          have hsum_p : (∑ p : IdxK (N + 0) K,
              ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
                ruelleInterpW N K β h m B q t (x, rest) s'.1 s'.2 *
                coeffK (N + 0) K β s.1 p * coeffK (N + 0) K β s'.1 p) =
              (ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
                ruelleInterpW N K β h m B q t (x, rest) s'.1 s'.2) *
                ∑ p : IdxK (N + 0) K, coeffK (N + 0) K β s.1 p * coeffK (N + 0) K β s'.1 p := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
          rw [hsum_p, sum_coeffK_mul_eq hN0 β s.1 s'.1]; simp only [Nat.add_zero]; ring
        simp_rw [h1, ← Finset.mul_sum]
        congr 1; dsimp only [S]; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
        exact Fintype.sum_prod_type _
      dsimp only [F_p]; rw [Finset.sum_sub_distrib, hdiag, hoff, ← mul_sub]
    calc (∫ x, ∑ σ, ∑ α, ruelleInterpW N K β h m B q t (x, rest) σ α *
            canonHamiltonianK β σ x ∂μx)
        = ∫ x, ∑ p : IdxK (N + 0) K, x p * ∑ s : S,
            ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
              coeffK (N + 0) K β s.1 p ∂μx := integral_congr_ae (ae_of_all _ hsplit_x)
      _ = ∑ p : IdxK (N + 0) K, ∫ x, x p * ∑ s : S,
            ruelleInterpW N K β h m B q t (x, rest) s.1 s.2 *
              coeffK (N + 0) K β s.1 p ∂μx :=
          integral_finsetSum Finset.univ fun p _ ↦ hp_int p
      _ = ∑ p : IdxK (N + 0) K, Real.sqrt t * ∫ x, F_p p x ∂μx :=
          Finset.sum_congr rfl fun p _ ↦ hp_ibp p
      _ = Real.sqrt t * ∫ x, ∑ p : IdxK (N + 0) K, F_p p x ∂μx := by
          rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun p _ ↦ hFp_int p]
      _ = Real.sqrt t * ∫ x, (N : ℝ) * (pSpinCovSeries (βTrunc K β) 1 -
            ∑ σ, ∑ α, ∑ τ, ∑ γ,
              ruelleInterpW N K β h m B q t (x, rest) σ α *
                ruelleInterpW N K β h m B q t (x, rest) τ γ *
                pSpinCovSeries (βTrunc K β) (pSpinOverlap σ τ)) ∂μx := by
          congr 1; exact integral_congr_ae (ae_of_all _ hpt)
      _ = _ := by rw [integral_const_mul, ← mul_assoc]
  rw [ruelleInterpMeasure_def] at *
  change (2 * Real.sqrt t)⁻¹ * ∫ env,
      ∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α * canonHamiltonianK β σ env.1
      ∂(μx.prod μrest) = _
  rw [integral_prod_symm _ hint_full, integral_congr_ae (ae_of_all _ hinner),
    integral_const_mul, ← integral_prod_symm _ hrhs_int]
  have hc : (2 * Real.sqrt t)⁻¹ * (Real.sqrt t * (N : ℝ)) = (1 / 2 : ℝ) * (N : ℝ) := by
    field_simp [hsqt_ne]
  rw [← mul_assoc, hc]

lemma measurePreserving_pullSnd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μA : Measure α) (μB : Measure β) (μC : Measure γ)
    [SFinite μA] [SFinite μB] [SFinite μC] :
    MeasurePreserving (fun p : α × (β × γ) ↦ (p.2.1, (p.1, p.2.2)))
      (μA.prod (μB.prod μC)) (μB.prod (μA.prod μC)) := by
  have h1 := (measurePreserving_prodAssoc μA μB μC).symm
  have h2 := MeasurePreserving.prod (Measure.measurePreserving_swap (μ := μA) (ν := μB))
    (MeasurePreserving.id μC)
  have h3 := measurePreserving_prodAssoc μB μA μC
  have hm : Measurable (fun p : α × (β × γ) ↦ (p.2.1, (p.1, p.2.2))) :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact ((h3.comp h2).comp h1).congr hm (ae_of_all _ fun _ ↦ rfl)

/-- Remainder disorder environment `(x, z, u, ωW, ωG')` after splitting off one `ω` block. -/
abbrev RuelleInterpRestG (N K k : ℕ) (B : Fin k → ℕ) : Type :=
  (IdxK (N + 0) K → ℝ) × (PertSpinIdx N N → ℝ) × (Fin N → ℝ) ×
    RuelleWeightState k B × (Fin N → RuelleGaussState k B)

private def envSplitGEquiv (N K k : ℕ) (B : Fin k → ℕ) :
    RuelleInterpEnv N K k B ≃ᵐ
      (Fin N → RuelleGaussState k B) × RuelleInterpRestG N K k B where
  toFun env := (env.2.2.2.2.1, (env.1, env.2.1, env.2.2.1, env.2.2.2.1, env.2.2.2.2.2))
  invFun p := (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.1, p.2.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd)))).prodMk
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
            measurable_snd))).prodMk (measurable_snd.comp (measurable_snd.comp
              (measurable_snd.comp (measurable_snd.comp measurable_snd))))))))
  measurable_invFun :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          measurable_snd))).prodMk
          ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
            (measurable_snd.comp measurable_snd)))).prodMk
            (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp
              (measurable_snd.comp (measurable_snd.comp measurable_snd))))))))

private lemma measurePreserving_envSplitGEquiv (N K k : ℕ) (B : Fin k → ℕ) :
    MeasurePreserving (envSplitGEquiv N K k B) (ruelleInterpMeasure N K k B)
      ((Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B).prod
        ((canonMeasureK (N + 0) K).prod ((pertCouplingMeasure N N).prod
          ((pertParamMeasure N).prod ((ruelleWeightMeasure k B).prod
            (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B)))))) := by
  let μx := canonMeasureK (N + 0) K
  let μz := pertCouplingMeasure N N
  let μu := pertParamMeasure N
  let μW := ruelleWeightMeasure k B
  let μG := Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B
  have hW := measurePreserving_pullSnd μW μG μG
  have hu := (measurePreserving_pullSnd μu μG (μW.prod μG)).comp
    ((MeasurePreserving.id μu).prod hW)
  have hz := (measurePreserving_pullSnd μz μG (μu.prod (μW.prod μG))).comp
    ((MeasurePreserving.id μz).prod hu)
  have hx := (measurePreserving_pullSnd μx μG (μz.prod (μu.prod (μW.prod μG)))).comp
    ((MeasurePreserving.id μx).prod hz)
  exact hx.congr (envSplitGEquiv N K k B).measurable (ae_of_all _ fun _ ↦ rfl)

lemma ruelleInterp_G_ibp {N : ℕ} (hN : 1 ≤ N) (K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    {q : Fin (k + 1) → ℝ} (hq : Monotone q) (hq0 : q 0 = 0) (hq1 : q (Fin.last k) = 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (2 * Real.sqrt (1 - t))⁻¹ * ∫ env,
        ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
          ruelleInterpW N K β h m B q t env σ α *
            ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
              leafField (pspinInc β K q) (env.2.2.2.2.1 i) α
        ∂ruelleInterpMeasure N K k B =
      (1 / 2 : ℝ) * (N : ℝ) * ∫ env,
        (pSpinCovDeriv (βTrunc K β) 1 -
          ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
            ∑ τ : Fin (N + 0) → Bool, ∑ γ : RuelleLeaf k B,
              ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
                pSpinOverlap σ τ * pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ)))
        ∂ruelleInterpMeasure N K k B := by
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hsq1t : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
  let μG := Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B
  let μrest := (canonMeasureK (N + 0) K).prod ((pertCouplingMeasure N N).prod
    ((pertParamMeasure N).prod ((ruelleWeightMeasure k B).prod μG)))
  let eqv := envSplitGEquiv N K k B
  have hmp := measurePreserving_envSplitGEquiv N K k B
  have hint_split : Integrable
      (fun p : (Fin N → RuelleGaussState k B) × RuelleInterpRestG N K k B ↦
        ∑ σ, ∑ α, ruelleInterpW N K β h m B q t (eqv.symm p) σ α *
          ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
            leafField (pspinInc β K q) (p.1 i) α) (μG.prod μrest) :=
    (hmp.integrable_comp_emb eqv.measurableEmbedding).mp
      ((integrable_ruelleInterp_G_term N K β h m hB q t).congr
        (ae_of_all _ fun env ↦ by dsimp only [eqv, envSplitGEquiv]; rfl))
  let S := (Fin (N + 0) → Bool) × RuelleLeaf k B
  let Md : ℝ := ∑ α : RuelleLeaf k B, ∑ γ : RuelleLeaf k B,
    |pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ))|
  have hrhs_int : Integrable (fun env : RuelleInterpEnv N K k B ↦
      pSpinCovDeriv (βTrunc K β) 1 -
        ∑ σ, ∑ α, ∑ τ, ∑ γ,
          ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
            pSpinOverlap σ τ * pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ)))
      (ruelleInterpMeasure N K k B) := by
    have hrew : (fun env : RuelleInterpEnv N K k B ↦
        pSpinCovDeriv (βTrunc K β) 1 -
          ∑ σ, ∑ α, ∑ τ, ∑ γ,
            ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
              pSpinOverlap σ τ * pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ))) =
        fun env ↦ pSpinCovDeriv (βTrunc K β) 1 - ∑ σ, ∑ α, ∑ τ, ∑ γ,
          ruelleInterpW N K β h m B q t env σ α * ruelleInterpW N K β h m B q t env τ γ *
            (pSpinOverlap σ τ * pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ))) := by
      ext env; congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew]
    refine (integrable_const _).sub (integrable_ruelleInterpW_double_sum N K β h m hB q t
      (fun σ α τ γ ↦ pSpinOverlap σ τ * pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ)))
      Md fun σ α τ γ ↦ ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_pSpinOverlap_le_one σ τ)).trans
      ((Finset.single_le_sum
          (f := fun γ' ↦ |pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ'))|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ γ)).trans
        (Finset.single_le_sum
          (f := fun α' ↦ ∑ γ', |pSpinCovDeriv (βTrunc K β) (q (meetDepth α' γ'))|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α)))
  have hinner (rest : RuelleInterpRestG N K k B) :
      (∫ ωG : Fin N → RuelleGaussState k B,
          ∑ σ, ∑ α, ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) σ α *
            ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
              leafField (pspinInc β K q) (ωG i) α ∂μG) =
        Real.sqrt (1 - t) * (N : ℝ) * ∫ ωG : Fin N → RuelleGaussState k B,
          (pSpinCovDeriv (βTrunc K β) 1 -
            ∑ σ, ∑ α, ∑ τ, ∑ γ,
              ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) σ α *
                ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) τ γ *
                pSpinOverlap σ τ *
                pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ))) ∂μG := by
    let c : S → ℝ := fun s ↦ ruelleLeafProbGood m B rest.2.2.2.1 s.2
    have hc : ∀ s, 0 ≤ c s := fun s ↦ ruelleLeafProbGood_nonneg m B hB rest.2.2.2.1 s.2
    have hne : ∃ s : S, 0 < c s := by
      by_contra hno; push Not at hno
      have hz : ∑ α : RuelleLeaf k B, ruelleLeafProbGood m B rest.2.2.2.1 α = 0 :=
        Finset.sum_eq_zero fun α _ ↦
          le_antisymm (hno (fun _ ↦ true, α)) (hc (fun _ ↦ true, α))
      linarith [sum_ruelleLeafProbGood_eq_one m B hB rest.2.2.2.1]
    let b : S → ℝ := fun s ↦
      canonHamiltonianK (fun r ↦ Real.sqrt t * β r) s.1 rest.1 +
        h * ∑ i : Fin N, isingSpin (s.1 (Fin.castAdd 0 i)) +
        Real.sqrt t * ∑ i : Fin N, leafField (pspinRadInc β K q) (rest.2.2.2.2 i) s.2 +
        pertHamiltonian (pertScale N) rest.2.2.1 rest.2.1 (pertExtSpinRestr s.1)
    let d : Fin N → S → ℝ := fun i s ↦ Real.sqrt (1 - t) * isingSpin (s.1 (Fin.castAdd 0 i))
    let α_of : Fin N → S → RuelleLeaf k B := fun _ s ↦ s.2
    have hibp := ruelleGauss_pi_ibp_logWeightedSumExp B (pspinInc β K q) hc hne b d α_of
    have hW_eq (ωG : Fin N → RuelleGaussState k B) (s : S) :
        ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) s.1 s.2 =
          c s * Real.exp (b s + ∑ i, d i s * leafField (pspinInc β K q) (ωG i) (α_of i s)) /
            ∑ s' : S, c s' * Real.exp
              (b s' + ∑ i, d i s' * leafField (pspinInc β K q) (ωG i) (α_of i s')) := by
      have hexp (s' : S) :
          canonHamiltonianK (fun r ↦ Real.sqrt t * β r) s'.1 rest.1 +
              ruelleInterpF₀ N β K h B q t ωG rest.2.2.2.2 s'.1 s'.2 +
              pertHamiltonian (pertScale N) rest.2.2.1 rest.2.1 (pertExtSpinRestr s'.1) =
            b s' + ∑ i, d i s' * leafField (pspinInc β K q) (ωG i) (α_of i s') := by
        have h_G : Real.sqrt (1 - t) *
            (∑ i : Fin N, isingSpin (s'.1 (Fin.castAdd 0 i)) *
              leafField (pspinInc β K q) (ωG i) s'.2) =
            ∑ i, d i s' * leafField (pspinInc β K q) (ωG i) s'.2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [d]; ring
        dsimp only [b, α_of]
        rw [ruelleInterpF₀_def, h_G]
        ring
      have hrest : eqv.symm (ωG, rest) =
          (rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, ωG, rest.2.2.2.2) := rfl
      dsimp only [S]
      simp only [ruelleInterpW_def, ruelleInterpZ_def, pspinExtPartition_def]
      rw [hrest, Fintype.sum_prod_type]
      congr 2
      · rw [hexp s]
      · ext σ
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hexp (σ, a)]
    have hcov (α γ : RuelleLeaf k B) :
        leafCov (pspinInc β K q) α γ = pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ)) := by
      rw [leafCov_pspinInc_eq hq (hq0 ▸ le_rfl), hq0, pSpinCovDeriv_zero_right, sub_zero]
    have hov (σ τ : Fin (N + 0) → Bool) :
        (∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) * isingSpin (τ (Fin.castAdd 0 i))) =
          (N : ℝ) * pSpinOverlap σ τ := by
      rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
      simp only [Nat.add_zero]
      rw [← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
      exact Finset.sum_bijective (fun i : Fin N ↦ (Fin.castAdd 0 i : Fin (N + 0)))
        ⟨fun _ _ h ↦ Fin.ext (Fin.mk.inj h), fun i ↦ ⟨⟨i.1, i.2⟩, rfl⟩⟩
        (by simp) (fun _ _ ↦ rfl)
    have hL_eq (ωG : Fin N → RuelleGaussState k B) :
        Real.sqrt (1 - t) * ∑ σ, ∑ α,
            ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) σ α *
              ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
                leafField (pspinInc β K q) (ωG i) α =
          ∑ s : S,
            (c s * Real.exp (b s + ∑ i, d i s * leafField (pspinInc β K q) (ωG i) s.2) /
              ∑ s' : S, c s' * Real.exp
                (b s' + ∑ i, d i s' * leafField (pspinInc β K q) (ωG i) s'.2)) *
              ∑ i : Fin N, d i s * leafField (pspinInc β K q) (ωG i) s.2 := by
      dsimp only [S]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← hW_eq ωG (σ, α)]; dsimp only [d]; rw [mul_left_comm, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hR_eq (ωG : Fin N → RuelleGaussState k B) :
        (∑ s : S, (c s * Real.exp (b s + ∑ i, d i s * leafField (pspinInc β K q) (ωG i) s.2) /
              ∑ s' : S, c s' * Real.exp
                (b s' + ∑ i, d i s' * leafField (pspinInc β K q) (ωG i) s'.2)) *
              ∑ i : Fin N, d i s ^ 2 * leafCov (pspinInc β K q) s.2 s.2 -
          ∑ s : S, ∑ s' : S,
            (c s * Real.exp (b s + ∑ i, d i s * leafField (pspinInc β K q) (ωG i) s.2) /
                ∑ s'' : S, c s'' * Real.exp
                  (b s'' + ∑ i, d i s'' * leafField (pspinInc β K q) (ωG i) s''.2)) *
              (c s' * Real.exp (b s' + ∑ i, d i s' * leafField (pspinInc β K q) (ωG i) s'.2) /
                ∑ s'' : S, c s'' * Real.exp
                  (b s'' + ∑ i, d i s'' * leafField (pspinInc β K q) (ωG i) s''.2)) *
              ∑ i : Fin N, d i s * d i s' * leafCov (pspinInc β K q) s.2 s'.2) =
          (1 - t) * (N : ℝ) * (pSpinCovDeriv (βTrunc K β) 1 -
            ∑ σ, ∑ α, ∑ τ, ∑ γ,
              ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) σ α *
                ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) τ γ *
                pSpinOverlap σ τ * pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ))) := by
      have hsub1 : (∑ s : S, (c s * Real.exp (b s + ∑ i, d i s *
              leafField (pspinInc β K q) (ωG i) s.2) /
            ∑ s' : S, c s' * Real.exp (b s' + ∑ i, d i s' *
              leafField (pspinInc β K q) (ωG i) s'.2)) *
            ∑ i : Fin N, d i s ^ 2 * leafCov (pspinInc β K q) s.2 s.2) =
          (1 - t) * (N : ℝ) * pSpinCovDeriv (βTrunc K β) 1 := by
        have hsum_i (s : S) : (∑ i : Fin N, d i s ^ 2 * leafCov (pspinInc β K q) s.2 s.2) =
            (1 - t) * (N : ℝ) * pSpinCovDeriv (βTrunc K β) 1 := by
          have hsq (i : Fin N) : d i s ^ 2 = 1 - t := by
            dsimp only [d]
            have hspin : isingSpin (s.1 (Fin.castAdd 0 i)) ^ 2 = 1 := by
              rw [← sq_abs, abs_isingSpin, one_pow]
            rw [mul_pow, Real.sq_sqrt h1t.le, hspin, mul_one]
          simp_rw [hsq, hcov s.2 s.2, meetDepth_self, hq1, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
        calc _ = ∑ s : S, ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) s.1 s.2 *
                ((1 - t) * (N : ℝ) * pSpinCovDeriv (βTrunc K β) 1) :=
              Finset.sum_congr rfl fun s _ ↦ by rw [← hW_eq ωG s, hsum_i s]
          _ = _ := by
              dsimp only [S]
              rw [← Finset.sum_mul, Fintype.sum_prod_type,
                sum_ruelleInterpW N K β h m hB q t (eqv.symm (ωG, rest)), one_mul]
      have hsub2 : (∑ s : S, ∑ s' : S,
            (c s * Real.exp (b s + ∑ i, d i s * leafField (pspinInc β K q) (ωG i) s.2) /
                ∑ s'' : S, c s'' * Real.exp (b s'' + ∑ i, d i s'' *
                  leafField (pspinInc β K q) (ωG i) s''.2)) *
              (c s' * Real.exp (b s' + ∑ i, d i s' * leafField (pspinInc β K q) (ωG i) s'.2) /
                ∑ s'' : S, c s'' * Real.exp (b s'' + ∑ i, d i s'' *
                  leafField (pspinInc β K q) (ωG i) s''.2)) *
              ∑ i : Fin N, d i s * d i s' * leafCov (pspinInc β K q) s.2 s'.2) =
          (1 - t) * (N : ℝ) * ∑ σ, ∑ α, ∑ τ, ∑ γ,
            ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) σ α *
              ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) τ γ *
              pSpinOverlap σ τ * pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ)) := by
        have hsum_i (s s' : S) :
            (∑ i : Fin N, d i s * d i s' * leafCov (pspinInc β K q) s.2 s'.2) =
              ((1 - t) * (N : ℝ)) *
                (pSpinOverlap s.1 s'.1 *
                  pSpinCovDeriv (βTrunc K β) (q (meetDepth s.2 s'.2))) := by
          have hd (i : Fin N) : d i s * d i s' =
              (1 - t) * (isingSpin (s.1 (Fin.castAdd 0 i)) *
                isingSpin (s'.1 (Fin.castAdd 0 i))) := by
            dsimp only [d]
            calc (Real.sqrt (1 - t) * isingSpin (s.1 (Fin.castAdd 0 i))) *
                  (Real.sqrt (1 - t) * isingSpin (s'.1 (Fin.castAdd 0 i)))
                = (Real.sqrt (1 - t) * Real.sqrt (1 - t)) *
                    (isingSpin (s.1 (Fin.castAdd 0 i)) *
                      isingSpin (s'.1 (Fin.castAdd 0 i))) := by ring
              _ = _ := by rw [Real.mul_self_sqrt h1t.le]
          simp_rw [hd, ← Finset.sum_mul, ← Finset.mul_sum, hov, hcov]; ring
        calc _ = ∑ s : S, ∑ s' : S,
                ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) s.1 s.2 *
                  ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) s'.1 s'.2 *
                  (((1 - t) * (N : ℝ)) * (pSpinOverlap s.1 s'.1 *
                    pSpinCovDeriv (βTrunc K β) (q (meetDepth s.2 s'.2)))) :=
              Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by
                rw [← hW_eq ωG s, ← hW_eq ωG s', hsum_i s s']
          _ = _ := by
              dsimp only [S]
              rw [Finset.mul_sum, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [Finset.mul_sum, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun τ _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun γ _ ↦ by ring
      rw [hsub1, hsub2, ← mul_sub]
    have hmul_lhs : Real.sqrt (1 - t) * ∫ ωG,
          ∑ σ, ∑ α, ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) σ α *
            ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
              leafField (pspinInc β K q) (ωG i) α ∂μG =
        (1 - t) * (N : ℝ) * ∫ ωG,
          (pSpinCovDeriv (βTrunc K β) 1 -
            ∑ σ, ∑ α, ∑ τ, ∑ γ,
              ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) σ α *
                ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) τ γ *
                pSpinOverlap σ τ *
                pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ))) ∂μG := by
      rw [← integral_const_mul]
      calc _ = ∫ ωG, ∑ s : S, (c s * Real.exp (b s + ∑ i, d i s *
                leafField (pspinInc β K q) (ωG i) (α_of i s)) /
              ∑ s' : S, c s' * Real.exp (b s' + ∑ i, d i s' *
                leafField (pspinInc β K q) (ωG i) (α_of i s'))) *
              ∑ i : Fin N, d i s * leafField (pspinInc β K q) (ωG i) (α_of i s) ∂μG :=
            integral_congr_ae (ae_of_all _ hL_eq)
        _ = _ := hibp
        _ = ∫ ωG, (1 - t) * (N : ℝ) * (pSpinCovDeriv (βTrunc K β) 1 -
              ∑ σ, ∑ α, ∑ τ, ∑ γ,
                ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) σ α *
                  ruelleInterpW N K β h m B q t (eqv.symm (ωG, rest)) τ γ *
                  pSpinOverlap σ τ *
                  pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ))) ∂μG :=
            integral_congr_ae (ae_of_all _ hR_eq)
        _ = _ := integral_const_mul _ _
    have hdiv := congrArg ((Real.sqrt (1 - t))⁻¹ * ·) hmul_lhs
    have hsq_eq : (Real.sqrt (1 - t))⁻¹ * (1 - t) = Real.sqrt (1 - t) := by
      conv_lhs => rhs; rw [← Real.mul_self_sqrt h1t.le]
      rw [← mul_assoc, inv_mul_cancel₀ hsq1t, one_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hsq1t, one_mul, ← mul_assoc, ← mul_assoc,
      hsq_eq] at hdiv
    exact hdiv
  have hrhs_split : Integrable
      (fun p : (Fin N → RuelleGaussState k B) × RuelleInterpRestG N K k B ↦
        pSpinCovDeriv (βTrunc K β) 1 -
          ∑ σ, ∑ α, ∑ τ, ∑ γ,
            ruelleInterpW N K β h m B q t (eqv.symm p) σ α *
              ruelleInterpW N K β h m B q t (eqv.symm p) τ γ *
              pSpinOverlap σ τ * pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ)))
      (μG.prod μrest) :=
    (hmp.integrable_comp_emb eqv.measurableEmbedding).mp
      (hrhs_int.congr (ae_of_all _ fun env ↦ by dsimp only [eqv, envSplitGEquiv]; rfl))
  have hmp' : MeasurePreserving eqv (ruelleInterpMeasure N K k B) (μG.prod μrest) := hmp
  have hL_comp :
      (∫ env : RuelleInterpEnv N K k B,
          ∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
            ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
              leafField (pspinInc β K q) (env.2.2.2.2.1 i) α ∂ruelleInterpMeasure N K k B) =
        ∫ p : (Fin N → RuelleGaussState k B) × RuelleInterpRestG N K k B,
          ∑ σ, ∑ α, ruelleInterpW N K β h m B q t (eqv.symm p) σ α *
            ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
              leafField (pspinInc β K q) (p.1 i) α ∂(μG.prod μrest) := by
    have hL0 := hmp'.integral_comp' (g := fun p : (Fin N → RuelleGaussState k B) ×
        RuelleInterpRestG N K k B ↦
      ∑ σ, ∑ α, ruelleInterpW N K β h m B q t (eqv.symm p) σ α *
        ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
          leafField (pspinInc β K q) (p.1 i) α)
    simp only [MeasurableEquiv.symm_apply_apply] at hL0
    have hL_lhs : (∫ env : RuelleInterpEnv N K k B,
          ∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
            ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
              leafField (pspinInc β K q) ((eqv env).1 i) α ∂ruelleInterpMeasure N K k B) =
        ∫ env : RuelleInterpEnv N K k B,
          ∑ σ, ∑ α, ruelleInterpW N K β h m B q t env σ α *
            ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
              leafField (pspinInc β K q) (env.2.2.2.2.1 i) α ∂ruelleInterpMeasure N K k B :=
      integral_congr_ae (ae_of_all _ fun _ ↦ rfl)
    exact hL_lhs.symm.trans hL0
  have hR_comp :
      (∫ env : RuelleInterpEnv N K k B,
          pSpinCovDeriv (βTrunc K β) 1 -
            ∑ σ, ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t env σ α *
              ruelleInterpW N K β h m B q t env τ γ * pSpinOverlap σ τ *
              pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ)) ∂ruelleInterpMeasure N K k B) =
        ∫ p : (Fin N → RuelleGaussState k B) × RuelleInterpRestG N K k B,
          pSpinCovDeriv (βTrunc K β) 1 -
            ∑ σ, ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t (eqv.symm p) σ α *
              ruelleInterpW N K β h m B q t (eqv.symm p) τ γ * pSpinOverlap σ τ *
              pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ)) ∂(μG.prod μrest) := by
    simpa only [MeasurableEquiv.symm_apply_apply] using
      hmp'.integral_comp' (g := fun p : (Fin N → RuelleGaussState k B) ×
        RuelleInterpRestG N K k B ↦ pSpinCovDeriv (βTrunc K β) 1 -
          ∑ σ, ∑ α, ∑ τ, ∑ γ, ruelleInterpW N K β h m B q t (eqv.symm p) σ α *
            ruelleInterpW N K β h m B q t (eqv.symm p) τ γ *
            pSpinOverlap σ τ * pSpinCovDeriv (βTrunc K β) (q (meetDepth α γ)))
  rw [hL_comp, hR_comp, integral_prod_symm _ hint_split, integral_prod_symm _ hrhs_split,
    integral_congr_ae (ae_of_all _ hinner), integral_const_mul]
  have hc : (2 * Real.sqrt (1 - t))⁻¹ * (Real.sqrt (1 - t) * (N : ℝ)) =
      (1 / 2 : ℝ) * (N : ℝ) := by
    field_simp [hsq1t]
  rw [← mul_assoc, hc]

end RuelleInterpIBP

end ProbabilityTheory
