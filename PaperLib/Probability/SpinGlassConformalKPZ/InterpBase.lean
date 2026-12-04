module

public import PaperLib.Probability.SpinGlassConformalKPZ.PertSand

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Guerra–Ruelle Interpolation Base Setup, Continuity, and Endpoints

Establishes measurability of `RuelleWeightGood` and `ruelleLeafProbGood`, defines the joint
interpolation disorder space `RuelleInterpEnv` and probability measure `ruelleInterpMeasure`,
proves uniform `t ∈ [0, 1]` dominated integrability and continuity of `ruelleInterpΦ`, and
derives the exact `t = 0` and `t = 1` endpoint inequalities via `PertSand`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology

namespace ProbabilityTheory

section RuelleGoodMeasurable

lemma measurableSet_ruelleWeightGood :
    ∀ {k : ℕ} (B : Fin k → ℕ),
      MeasurableSet {ωW : RuelleWeightState k B | RuelleWeightGood ωW}
  | 0, B => by
    have heq : {ωW : RuelleWeightState 0 B | RuelleWeightGood ωW} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ trivial
    rw [heq]
    exact MeasurableSet.univ
  | _ + 1, B => by
    have heq :
        {ωW : RuelleWeightState (_ + 1) B | RuelleWeightGood ωW} =
          ⋂ i : Fin (B 0),
            ((fun ωW : RuelleWeightState (_ + 1) B ↦ (ωW i).1) ⁻¹' Set.Ioo (0 : ℝ) 1) ∩
            ((fun ωW : RuelleWeightState (_ + 1) B ↦ (ωW i).2) ⁻¹'
              {ωW' : RuelleWeightState _ (B ∘ Fin.succ) | RuelleWeightGood ωW'}) := by
      ext ωW
      simp [RuelleWeightGood_succ]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.inter ?_ ?_
    · exact measurableSet_Ioo.preimage (measurable_fst.comp (measurable_pi_apply i))
    · exact (measurableSet_ruelleWeightGood (B ∘ Fin.succ)).preimage
        (measurable_snd.comp (measurable_pi_apply i))

@[fun_prop]
lemma measurable_ruelleLeafProbGood {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ)
    (α : RuelleLeaf k B) :
    Measurable (fun ωW : RuelleWeightState k B ↦ ruelleLeafProbGood m B ωW α) := by
  simp_rw [ruelleLeafProbGood_def]
  exact Measurable.ite (measurableSet_ruelleWeightGood B)
    ((measurable_leafWeight m B α).div (measurable_ruelleTotalZ m B)) measurable_const

end RuelleGoodMeasurable

section RuelleInterpEnv

/-- Combined disorder environment `(x, z, u, ωW, ωG, ωR)` for the Guerra–Ruelle
interpolation with `(N + 0)` spins. -/
abbrev RuelleInterpEnv (N K k : ℕ) (B : Fin k → ℕ) : Type :=
  (IdxK (N + 0) K → ℝ) × (PertSpinIdx N N → ℝ) × (Fin N → ℝ) ×
    RuelleWeightState k B × (Fin N → RuelleGaussState k B) × (Fin N → RuelleGaussState k B)

/-- Remainder disorder environment `(x, u, ωW, ωG, ωR)` after splitting off `z`. -/
abbrev RuelleInterpRest (N K k : ℕ) (B : Fin k → ℕ) : Type :=
  (IdxK (N + 0) K → ℝ) × (Fin N → ℝ) × RuelleWeightState k B ×
    (Fin N → RuelleGaussState k B) × (Fin N → RuelleGaussState k B)

/-- Product probability measure on `RuelleInterpEnv N K k B`. -/
noncomputable def ruelleInterpMeasure (N K k : ℕ) (B : Fin k → ℕ) :
    Measure (RuelleInterpEnv N K k B) :=
  (canonMeasureK (N + 0) K).prod
    ((pertCouplingMeasure N N).prod
      ((pertParamMeasure N).prod
        ((ruelleWeightMeasure k B).prod
          ((Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B).prod
            (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B)))))

lemma ruelleInterpMeasure_def (N K k : ℕ) (B : Fin k → ℕ) :
    ruelleInterpMeasure N K k B =
      (canonMeasureK (N + 0) K).prod
        ((pertCouplingMeasure N N).prod
          ((pertParamMeasure N).prod
            ((ruelleWeightMeasure k B).prod
              ((Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B).prod
                (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B))))) := rfl

instance instIsProbabilityMeasureRuelleInterpMeasure (N K k : ℕ) (B : Fin k → ℕ) :
    IsProbabilityMeasure (ruelleInterpMeasure N K k B) := by
  dsimp only [ruelleInterpMeasure]
  infer_instance

lemma ruelleInterpMeasure_univ (N K k : ℕ) (B : Fin k → ℕ) :
    ruelleInterpMeasure N K k B Set.univ = 1 := measure_univ

/-- Interpolating perturbed generalized extended partition function at `t`. -/
noncomputable def ruelleInterpZ (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ)
    (t : ℝ) (env : RuelleInterpEnv N K k B) : ℝ :=
  pspinExtPartition N 0 K (fun p ↦ Real.sqrt t * β p)
    (ruelleLeafProbGood m B env.2.2.2.1)
    (ruelleInterpF₀ N β K h B q t env.2.2.2.2.1 env.2.2.2.2.2)
    (pertScale N) env.2.2.1 env.1 env.2.1

lemma ruelleInterpZ_def (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ)
    (t : ℝ) (env : RuelleInterpEnv N K k B) :
    ruelleInterpZ N K β h m B q t env =
      pspinExtPartition N 0 K (fun p ↦ Real.sqrt t * β p)
        (ruelleLeafProbGood m B env.2.2.2.1)
        (ruelleInterpF₀ N β K h B q t env.2.2.2.2.1 env.2.2.2.2.2)
        (pertScale N) env.2.2.1 env.1 env.2.1 := rfl

/-- Logarithm of `ruelleInterpZ` at interpolation parameter `t`. -/
noncomputable def ruelleInterpLogZ (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ)
    (t : ℝ) (env : RuelleInterpEnv N K k B) : ℝ :=
  Real.log (ruelleInterpZ N K β h m B q t env)

/-- Normalized quenched interpolation free energy `Φ(t)` in the Guerra–Ruelle
argument. -/
noncomputable def ruelleInterpΦ (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ) (t : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∫ env, ruelleInterpLogZ N K β h m B q t env ∂ruelleInterpMeasure N K k B

lemma ruelleInterpZ_pos (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) (t : ℝ) (env : RuelleInterpEnv N K k B) :
    0 < ruelleInterpZ N K β h m B q t env :=
  pspinExtPartition_pos N 0 K _ (ruelleLeafProbGood m B env.2.2.2.1)
    (ruelleLeafProbGood_nonneg m B hB env.2.2.2.1)
    (sum_ruelleLeafProbGood_eq_one m B hB env.2.2.2.1)
    _ (pertScale N) env.2.2.1 env.1 env.2.1

lemma measurable_ruelleInterpZ (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ) (t : ℝ) :
    Measurable (ruelleInterpZ N K β h m B q t) := by
  change Measurable fun env : RuelleInterpEnv N K k B ↦ ruelleInterpZ N K β h m B q t env
  simp_rw [ruelleInterpZ, pspinExtPartition_def, ruelleInterpF₀_def, canonHamiltonianK_def,
    pertHamiltonian_def, pertTermField_def]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦
    Finset.measurable_sum Finset.univ fun α _ ↦ ?_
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
  exact hw.mul (Real.measurable_exp.comp ((hx.add hF0).add hpert))

@[fun_prop]
lemma measurable_ruelleInterpLogZ (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ) (t : ℝ) :
    Measurable (ruelleInterpLogZ N K β h m B q t) :=
  Real.measurable_log.comp (measurable_ruelleInterpZ N K β h m B q t)

lemma continuous_ruelleInterpLogZ_t (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) (env : RuelleInterpEnv N K k B) :
    Continuous (fun t : ℝ ↦ ruelleInterpLogZ N K β h m B q t env) := by
  refine Continuous.log ?_ fun t ↦ (ruelleInterpZ_pos N K β h m hB q t env).ne'
  simp_rw [ruelleInterpZ, pspinExtPartition_def, ruelleInterpF₀_def, canonHamiltonianK_def]
  refine continuous_finsetSum Finset.univ fun σ _ ↦
    continuous_finsetSum Finset.univ fun α _ ↦
      continuous_const.mul (Real.continuous_exp.comp ?_)
  have hx : Continuous (fun t : ℝ ↦
      ∑ p : IdxK (N + 0) K, coeffK (N + 0) K (fun r ↦ Real.sqrt t * β r) σ p * env.1 p) :=
    continuous_finsetSum Finset.univ fun p _ ↦ by
      simp only [coeffK_def]
      exact (((Real.continuous_sqrt.mul continuous_const).div_const _).mul
        continuous_const).mul continuous_const
  have hF0 : Continuous (fun t : ℝ ↦
      h * ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) +
        Real.sqrt (1 - t) *
          (∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
            leafField (pspinInc β K q) (env.2.2.2.2.1 i) α) +
        Real.sqrt t *
          (∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α)) :=
    (continuous_const.add
      (((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul continuous_const))).add
      (Real.continuous_sqrt.mul continuous_const)
  exact (hx.add hF0).add continuous_const

end RuelleInterpEnv

section RuelleInterpIntegrability

/-- Coordinate-wise upper bound `|β_{p+2}| / N^{(p+1)/2}` on `|coeffK N K β σ p|`. -/
noncomputable def interpMaxCoeffK (N K : ℕ) (β : ℕ → ℝ) (p : IdxK N K) : ℝ :=
  |β (p.1.1 + 2)| / (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)

lemma interpMaxCoeffK_def (N K : ℕ) (β : ℕ → ℝ) (p : IdxK N K) :
    interpMaxCoeffK N K β p =
      |β (p.1.1 + 2)| / (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2) := rfl

@[simp] lemma interpMaxCoeffK_zero (N K : ℕ) (p : IdxK N K) :
    interpMaxCoeffK N K 0 p = 0 := by
  simp [interpMaxCoeffK]

lemma abs_coeffK_le' (N K : ℕ) (β : ℕ → ℝ) (σ : Fin N → Bool) (p : IdxK N K) :
    |coeffK N K β σ p| ≤ interpMaxCoeffK N K β p := by
  rw [coeffK_def, interpMaxCoeffK, abs_mul, abs_div,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), Finset.abs_prod]
  have hprod : (∏ r : Fin (p.1.1 + 2), |isingSpin (σ (p.2 r))|) = 1 := by
    simp [abs_isingSpin]
  rw [hprod, mul_one]

lemma abs_canonHamiltonianK_le' {N K : ℕ} (β : ℕ → ℝ) (σ : Fin N → Bool)
    (x : IdxK N K → ℝ) :
    |canonHamiltonianK β σ x| ≤
      ∑ p : IdxK N K, |coeffK N K β σ p| * |x p| := by
  rw [canonHamiltonianK_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun p _ ↦ abs_mul _ _

lemma integrable_eval_absK' (N K : ℕ) (p : IdxK N K) :
    Integrable (fun x : IdxK N K → ℝ ↦ |x p|) (canonMeasureK N K) := by
  have hmp := measurePreserving_eval (fun _ : IdxK N K ↦ gaussianReal 0 1) p
  exact hmp.integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

/-- Uniform-in-`t ∈ [0, 1]` and `ωW`-independent envelope bounding `|ruelleInterpLogZ|`
on the full-measure event `∀ p, env.2.2.1 p ∈ [1, 2]`. -/
noncomputable def ruelleInterpDom (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ)
    (env : RuelleInterpEnv N K k B) : ℝ :=
  (N : ℝ) * Real.log 2 + |h| * (N : ℝ) +
    (∑ p : IdxK (N + 0) K, interpMaxCoeffK (N + 0) K β p * |env.1 p|) +
    (∑ i : Fin N, ∑ α : RuelleLeaf k B, |leafField (pspinInc β K q) (env.2.2.2.2.1 i) α|) +
    (∑ i : Fin N, ∑ α : RuelleLeaf k B,
      |leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α|) +
    ∑ idx : PertSpinIdx N N,
      2 * |pertScale N * pertWeight idx.1.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹| *
        |env.2.1 idx|

private lemma integrable_leafField_eval {k : ℕ} (B : Fin k → ℕ) (a : Fin k → ℝ)
    (α : RuelleLeaf k B) :
    Integrable (fun ωG : RuelleGaussState k B ↦ |leafField a ωG α|)
      (ruelleGaussMeasure k B) := by
  have hg := (hasGaussianLaw_leafField (V := Unit) (B := B) a (fun _ ↦ α)).eval ()
  exact (hg.memLp_two.integrable one_le_two).norm

private lemma measurePreserving_env_G1 (N K k : ℕ) (B : Fin k → ℕ) (i : Fin N) :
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

private lemma measurePreserving_env_G2 (N K k : ℕ) (B : Fin k → ℕ) (i : Fin N) :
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

lemma integrable_ruelleInterpDom (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ) :
    Integrable (ruelleInterpDom N K β h B q) (ruelleInterpMeasure N K k B) := by
  have h1 : Integrable (fun _ : RuelleInterpEnv N K k B ↦
      (N : ℝ) * Real.log 2 + |h| * (N : ℝ)) (ruelleInterpMeasure N K k B) :=
    integrable_const _
  have h2 : Integrable (fun env : RuelleInterpEnv N K k B ↦
      ∑ p : IdxK (N + 0) K, interpMaxCoeffK (N + 0) K β p * |env.1 p|)
      (ruelleInterpMeasure N K k B) := by
    refine integrable_finsetSum Finset.univ fun p _ ↦ Integrable.const_mul ?_ _
    have hmp : MeasurePreserving Prod.fst (ruelleInterpMeasure N K k B)
        (canonMeasureK (N + 0) K) := measurePreserving_fst
    exact hmp.integrable_comp_of_integrable (integrable_eval_absK' (N + 0) K p)
  have h3 : Integrable (fun env : RuelleInterpEnv N K k B ↦
      ∑ i : Fin N, ∑ α : RuelleLeaf k B,
        |leafField (pspinInc β K q) (env.2.2.2.2.1 i) α|)
      (ruelleInterpMeasure N K k B) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun α _ ↦
      (measurePreserving_env_G1 N K k B i).integrable_comp_of_integrable
        (integrable_leafField_eval B (pspinInc β K q) α)
  have h4 : Integrable (fun env : RuelleInterpEnv N K k B ↦
      ∑ i : Fin N, ∑ α : RuelleLeaf k B,
        |leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α|)
      (ruelleInterpMeasure N K k B) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun α _ ↦
      (measurePreserving_env_G2 N K k B i).integrable_comp_of_integrable
        (integrable_leafField_eval B (pspinRadInc β K q) α)
  have h5 : Integrable (fun env : RuelleInterpEnv N K k B ↦
      ∑ idx : PertSpinIdx N N,
        2 * |pertScale N * pertWeight idx.1.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹| *
          |env.2.1 idx|)
      (ruelleInterpMeasure N K k B) := by
    refine integrable_finsetSum Finset.univ fun idx _ ↦ Integrable.const_mul ?_ _
    let μGG := (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B).prod
      (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B)
    let ν := (pertParamMeasure N).prod ((ruelleWeightMeasure k B).prod μGG)
    have hm1 : MeasurePreserving Prod.snd (ruelleInterpMeasure N K k B)
        ((pertCouplingMeasure N N).prod ν) := measurePreserving_snd
    have hm2 : MeasurePreserving Prod.fst ((pertCouplingMeasure N N).prod ν)
        (pertCouplingMeasure N N) := measurePreserving_fst
    have hm3 := measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) idx
    exact ((hm3.comp hm2).comp hm1).integrable_comp_of_integrable
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  unfold ruelleInterpDom
  exact (((h1.add h2).add h3).add h4).add h5

lemma ae_ruelleInterpEnv_good (N K k : ℕ) (B : Fin k → ℕ) :
    ∀ᵐ env ∂(ruelleInterpMeasure N K k B),
      (∀ p : Fin N, env.2.2.1 p ∈ Set.Icc (1 : ℝ) 2) ∧ RuelleWeightGood env.2.2.2.1 := by
  let μGG := (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B).prod
    (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B)
  have hq1 : QuasiMeasurePreserving Prod.snd (ruelleInterpMeasure N K k B)
      ((pertCouplingMeasure N N).prod ((pertParamMeasure N).prod
        ((ruelleWeightMeasure k B).prod μGG))) :=
    measurePreserving_snd.quasiMeasurePreserving
  have hq2 : QuasiMeasurePreserving Prod.snd
      ((pertCouplingMeasure N N).prod ((pertParamMeasure N).prod
        ((ruelleWeightMeasure k B).prod μGG)))
      ((pertParamMeasure N).prod ((ruelleWeightMeasure k B).prod μGG)) :=
    measurePreserving_snd.quasiMeasurePreserving
  have hq3u : QuasiMeasurePreserving Prod.fst
      ((pertParamMeasure N).prod ((ruelleWeightMeasure k B).prod μGG))
      (pertParamMeasure N) :=
    measurePreserving_fst.quasiMeasurePreserving
  have hq3W : QuasiMeasurePreserving Prod.snd
      ((pertParamMeasure N).prod ((ruelleWeightMeasure k B).prod μGG))
      ((ruelleWeightMeasure k B).prod μGG) :=
    measurePreserving_snd.quasiMeasurePreserving
  have hq4W : QuasiMeasurePreserving Prod.fst
      ((ruelleWeightMeasure k B).prod μGG) (ruelleWeightMeasure k B) :=
    measurePreserving_fst.quasiMeasurePreserving
  exact (hq1.ae (hq2.ae (hq3u.ae (ae_pertParamMeasure_mem N)))).and
    (hq1.ae (hq2.ae (hq3W.ae (hq4W.ae (ae_ruelleWeightGood B)))))

lemma abs_ruelleInterpLogZ_le_dom (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {env : RuelleInterpEnv N K k B}
    (hu : ∀ p : Fin N, env.2.2.1 p ∈ Set.Icc (1 : ℝ) 2) :
    |ruelleInterpLogZ N K β h m B q t env| ≤ ruelleInterpDom N K β h B q env := by
  set E_max : ℝ :=
    |h| * (N : ℝ) +
      (∑ p : IdxK (N + 0) K, interpMaxCoeffK (N + 0) K β p * |env.1 p|) +
      (∑ i : Fin N, ∑ α : RuelleLeaf k B, |leafField (pspinInc β K q) (env.2.2.2.2.1 i) α|) +
      (∑ i : Fin N, ∑ α : RuelleLeaf k B,
        |leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α|) +
      ∑ idx : PertSpinIdx N N,
        2 * |pertScale N * pertWeight idx.1.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹| *
          |env.2.1 idx|
  have hE_pt (σ : Fin (N + 0) → Bool) (α : RuelleLeaf k B) :
      |canonHamiltonianK (fun p ↦ Real.sqrt t * β p) σ env.1 +
          ruelleInterpF₀ N β K h B q t env.2.2.2.2.1 env.2.2.2.2.2 σ α +
          pertHamiltonian (pertScale N) env.2.2.1 env.2.1 (pertExtSpinRestr σ)| ≤ E_max := by
    have hH : |canonHamiltonianK (fun p ↦ Real.sqrt t * β p) σ env.1| ≤
        ∑ p : IdxK (N + 0) K, interpMaxCoeffK (N + 0) K β p * |env.1 p| := by
      rw [canonHamiltonianK_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hsqt : |Real.sqrt t| ≤ 1 := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_one.mpr ht.2
      have hcf : coeffK (N + 0) K (fun r ↦ Real.sqrt t * β r) σ p =
          Real.sqrt t * coeffK (N + 0) K β σ p := by
        simp only [coeffK_def]; ring
      rw [hcf, abs_mul]
      calc |Real.sqrt t| * |coeffK (N + 0) K β σ p|
          ≤ 1 * interpMaxCoeffK (N + 0) K β p :=
            mul_le_mul hsqt (abs_coeffK_le' (N + 0) K β σ p) (abs_nonneg _) zero_le_one
        _ = interpMaxCoeffK (N + 0) K β p := one_mul _
    have hF0 : |ruelleInterpF₀ N β K h B q t env.2.2.2.2.1 env.2.2.2.2.2 σ α| ≤
        |h| * (N : ℝ) +
          (∑ i : Fin N, ∑ α' : RuelleLeaf k B,
            |leafField (pspinInc β K q) (env.2.2.2.2.1 i) α'|) +
          (∑ i : Fin N, ∑ α' : RuelleLeaf k B,
            |leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α'|) := by
      rw [ruelleInterpF₀_def]
      have h1 : |h * ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i))| ≤ |h| * (N : ℝ) := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) (abs_nonneg _)
        simp [abs_isingSpin]
      have h2 : |Real.sqrt (1 - t) * ∑ i : Fin N,
          isingSpin (σ (Fin.castAdd 0 i)) * leafField (pspinInc β K q) (env.2.2.2.2.1 i) α| ≤
          ∑ i : Fin N, ∑ α' : RuelleLeaf k B,
            |leafField (pspinInc β K q) (env.2.2.2.2.1 i) α'| := by
        rw [abs_mul]
        have hsq : |Real.sqrt (1 - t)| ≤ 1 := by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_one.mpr (by linarith [ht.1])
        refine (mul_le_mul hsq ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
          fun i _ ↦ ?_)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        rw [abs_mul, abs_isingSpin, one_mul]
        exact Finset.single_le_sum
          (f := fun α' ↦ |leafField (pspinInc β K q) (env.2.2.2.2.1 i) α'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α)
      have h3 : |Real.sqrt t * ∑ i : Fin N,
          leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α| ≤
          ∑ i : Fin N, ∑ α' : RuelleLeaf k B,
            |leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α'| := by
        rw [abs_mul]
        have hsq : |Real.sqrt t| ≤ 1 := by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_one.mpr ht.2
        have hsum3 : |∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α| ≤
            ∑ i : Fin N, ∑ α' : RuelleLeaf k B,
              |leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α'| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            Finset.single_le_sum
              (f := fun α' ↦ |leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α'|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α))
        calc |Real.sqrt t| * |∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α|
            ≤ 1 * ∑ i : Fin N, ∑ α' : RuelleLeaf k B,
                |leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α'| :=
              mul_le_mul hsq hsum3 (abs_nonneg _) zero_le_one
          _ = ∑ i : Fin N, ∑ α' : RuelleLeaf k B,
                |leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α'| := one_mul _
      linarith [abs_add_le
        (h * ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) +
          Real.sqrt (1 - t) * ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
            leafField (pspinInc β K q) (env.2.2.2.2.1 i) α)
        (Real.sqrt t * ∑ i : Fin N, leafField (pspinRadInc β K q) (env.2.2.2.2.2 i) α),
        abs_add_le
          (h * ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)))
          (Real.sqrt (1 - t) * ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) *
            leafField (pspinInc β K q) (env.2.2.2.2.1 i) α)]
    have hP : |pertHamiltonian (pertScale N) env.2.2.1 env.2.1 (pertExtSpinRestr σ)| ≤
        ∑ idx : PertSpinIdx N N,
          2 * |pertScale N * pertWeight idx.1.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹| *
            |env.2.1 idx| := by
      rw [pertHamiltonian_def, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (p : Fin N) :
          |pertScale N * (pertWeight p.1 * env.2.2.1 p *
            pertTermField p env.2.1 (pertExtSpinRestr σ))| ≤
            ∑ γ : Fin (p.1 + 1) → Fin N,
              2 * |pertScale N * pertWeight p.1 * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹| *
                |env.2.1 ⟨p, γ⟩| := by
        rw [pertTermField_def, ← mul_assoc, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
        have hspin : |∏ j : Fin (p.1 + 1), isingSpin ((pertExtSpinRestr σ) (γ j))| = 1 := by
          rw [Finset.abs_prod]
          refine Finset.prod_eq_one fun j _ ↦ by simp [abs_isingSpin]
        have hu_le : |env.2.2.1 p| ≤ 2 := abs_le.mpr ⟨by linarith [(hu p).1], (hu p).2⟩
        have heq_lhs :
            |pertScale N * pertWeight p.1 * env.2.2.1 p *
                (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
                (env.2.1 ⟨p, γ⟩ *
                  ∏ j : Fin (p.1 + 1), isingSpin ((pertExtSpinRestr σ) (γ j)))| =
              |env.2.2.1 p| *
                |pertScale N * pertWeight p.1 * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹| *
                |env.2.1 ⟨p, γ⟩| := by
          simp only [abs_mul, hspin, mul_one]; ring
        rw [heq_lhs]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hu_le (abs_nonneg _)) (abs_nonneg _)
      refine (Finset.sum_le_sum fun p _ ↦ hterm p).trans_eq ?_
      exact (Fintype.sum_sigma (f := fun idx : PertSpinIdx N N ↦
        2 * |pertScale N * pertWeight idx.1.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹| *
          |env.2.1 idx|)).symm
    linarith [abs_add_le
      (canonHamiltonianK (fun p ↦ Real.sqrt t * β p) σ env.1 +
        ruelleInterpF₀ N β K h B q t env.2.2.2.2.1 env.2.2.2.2.2 σ α)
      (pertHamiltonian (pertScale N) env.2.2.1 env.2.1 (pertExtSpinRestr σ)),
      abs_add_le
        (canonHamiltonianK (fun p ↦ Real.sqrt t * β p) σ env.1)
        (ruelleInterpF₀ N β K h B q t env.2.2.2.2.1 env.2.2.2.2.2 σ α)]
  have hw0 := ruelleLeafProbGood_nonneg m B hB env.2.2.2.1
  have hw1 := sum_ruelleLeafProbGood_eq_one m B hB env.2.2.2.1
  have hlo : Real.exp (-E_max) ≤ ruelleInterpZ N K β h m B q t env := by
    have hexp_sum :
        (2 : ℝ) ^ (N + 0) * Real.exp (-E_max) =
          ∑ _σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
            ruelleLeafProbGood m B env.2.2.2.1 α * Real.exp (-E_max) := by
      have hcongr :
          (∑ _σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
              ruelleLeafProbGood m B env.2.2.2.1 α * Real.exp (-E_max)) =
            ∑ _σ : Fin (N + 0) → Bool, Real.exp (-E_max) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, hw1, one_mul]
      rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [Fintype.card_bool]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (N + 0) := one_le_pow₀ (by norm_num)
    refine (le_mul_of_one_le_left (Real.exp_pos _).le hpow).trans (hexp_sum.trans_le ?_)
    rw [ruelleInterpZ, pspinExtPartition_def]
    refine Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun α _ ↦
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_of_abs_le (hE_pt σ α))) (hw0 α)
  have hhi : ruelleInterpZ N K β h m B q t env ≤ (2 : ℝ) ^ (N + 0) * Real.exp E_max := by
    rw [ruelleInterpZ, pspinExtPartition_def]
    calc ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
            ruelleLeafProbGood m B env.2.2.2.1 α * Real.exp (_)
        ≤ ∑ _σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
            ruelleLeafProbGood m B env.2.2.2.1 α * Real.exp E_max :=
          Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun α _ ↦
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_abs_le (hE_pt σ α))) (hw0 α)
      _ = (2 : ℝ) ^ (N + 0) * Real.exp E_max := by
          have hcongr :
              (∑ _σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
                  ruelleLeafProbGood m B env.2.2.2.1 α * Real.exp E_max) =
                ∑ _σ : Fin (N + 0) → Bool, Real.exp E_max :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, hw1, one_mul]
          rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp [Fintype.card_bool]
  have hlog_lo : -E_max ≤ ruelleInterpLogZ N K β h m B q t env := by
    have h1 := Real.log_le_log (Real.exp_pos (-E_max)) hlo
    rwa [Real.log_exp] at h1
  have hlog_hi : ruelleInterpLogZ N K β h m B q t env ≤ (N : ℝ) * Real.log 2 + E_max := by
    have h1 := Real.log_le_log (ruelleInterpZ_pos N K β h m hB q t env) hhi
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
      Nat.add_zero] at h1
  have hlog2 : 0 ≤ (N : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg one_le_two)
  rw [abs_le]
  have hdom_eq : ruelleInterpDom N K β h B q env = (N : ℝ) * Real.log 2 + E_max := by
    dsimp only [ruelleInterpDom, E_max]; ring
  rw [hdom_eq]
  exact ⟨by linarith, hlog_hi⟩

lemma integrable_ruelleInterpLogZ (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (ruelleInterpLogZ N K β h m B q t) (ruelleInterpMeasure N K k B) := by
  refine (integrable_ruelleInterpDom N K β h B q).mono'
    (measurable_ruelleInterpLogZ N K β h m B q t).aestronglyMeasurable ?_
  filter_upwards [ae_ruelleInterpEnv_good N K k B] with env henv
  rw [Real.norm_eq_abs]
  exact abs_ruelleInterpLogZ_le_dom N K β h m hB q ht henv.1

lemma continuousOn_ruelleInterpΦ (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) :
    ContinuousOn (ruelleInterpΦ N K β h m B q) (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  rw [ContinuousWithinAt]
  have hlim : Tendsto
      (fun s : ℝ ↦
        ∫ env, ruelleInterpLogZ N K β h m B q s env ∂ruelleInterpMeasure N K k B)
      (𝓝[Set.Icc (0 : ℝ) 1] t)
      (𝓝 (∫ env, ruelleInterpLogZ N K β h m B q t env ∂ruelleInterpMeasure N K k B)) := by
    refine tendsto_integral_filter_of_dominated_convergence (ruelleInterpDom N K β h B q)
      (eventually_nhdsWithin_of_forall fun s _ ↦
        (measurable_ruelleInterpLogZ N K β h m B q s).aestronglyMeasurable)
      ?_ (integrable_ruelleInterpDom N K β h B q) ?_
    · refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
      filter_upwards [ae_ruelleInterpEnv_good N K k B] with env henv
      rw [Real.norm_eq_abs]
      exact abs_ruelleInterpLogZ_le_dom N K β h m hB q hs henv.1
    · filter_upwards with env
      exact (continuous_ruelleInterpLogZ_t N K β h m hB q env).continuousAt.continuousWithinAt
  exact tendsto_const_nhds.mul hlim

end RuelleInterpIntegrability

section RuelleInterpEndpoints

private lemma integrable_log_canonPartitionK (N K : ℕ) (β : ℕ → ℝ) (h : ℝ) :
    Integrable (fun x : IdxK (N + 0) K → ℝ ↦ Real.log (canonPartitionK β h x))
      (canonMeasureK (N + 0) K) := by
  have hm : Measurable (fun x : IdxK (N + 0) K → ℝ ↦ Real.log (canonPartitionK β h x)) := by
    simp_rw [canonPartitionK_def, canonHamiltonianK_def]
    refine Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun σ _ ↦
      Real.measurable_exp.comp ((Finset.measurable_sum Finset.univ fun p _ ↦
        measurable_const.mul (measurable_pi_apply p)).add measurable_const))
  let dom : (IdxK (N + 0) K → ℝ) → ℝ := fun x ↦
    (N : ℝ) * Real.log 2 + |h| * (N : ℝ) +
      ∑ p : IdxK (N + 0) K, interpMaxCoeffK (N + 0) K β p * |x p|
  have hdom : Integrable dom (canonMeasureK (N + 0) K) :=
    ((integrable_const _).add (integrable_finsetSum Finset.univ fun p _ ↦
      (integrable_eval_absK' (N + 0) K p).const_mul _))
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  let E : ℝ := |h| * (N : ℝ) + ∑ p : IdxK (N + 0) K, interpMaxCoeffK (N + 0) K β p * |x p|
  have hbd (σ : Fin (N + 0) → Bool) :
      |canonHamiltonianK β σ x + h * ∑ i : Fin (N + 0), isingSpin (σ i)| ≤ E := by
    have hH : |canonHamiltonianK β σ x| ≤
        ∑ p : IdxK (N + 0) K, interpMaxCoeffK (N + 0) K β p * |x p| :=
      (abs_canonHamiltonianK_le' β σ x).trans (Finset.sum_le_sum fun p _ ↦
        mul_le_mul_of_nonneg_right (abs_coeffK_le' (N + 0) K β σ p) (abs_nonneg _))
    have hh : |h * ∑ i : Fin (N + 0), isingSpin (σ i)| ≤ |h| * (N : ℝ) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) (abs_nonneg _)
      simp [abs_isingSpin]
    exact (abs_add_le _ _).trans (by dsimp only [E]; linarith)
  have hlo : Real.exp (-E) ≤ canonPartitionK β h x := by
    let σ₀ : Fin (N + 0) → Bool := fun _ ↦ true
    refine (Real.exp_le_exp.mpr (neg_le_of_abs_le (hbd σ₀))).trans ?_
    rw [canonPartitionK_def]
    exact Finset.single_le_sum (f := fun σ ↦ Real.exp
      (canonHamiltonianK β σ x + h * ∑ i : Fin (N + 0), isingSpin (σ i)))
      (fun σ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀)
  have hhi : canonPartitionK β h x ≤ (2 : ℝ) ^ (N + 0) * Real.exp E := by
    calc canonPartitionK β h x
        ≤ ∑ _σ : Fin (N + 0) → Bool, Real.exp E := Finset.sum_le_sum fun σ _ ↦
          Real.exp_le_exp.mpr (le_of_abs_le (hbd σ))
      _ = (2 : ℝ) ^ (N + 0) * Real.exp E := by
          simp [Finset.card_univ, Fintype.card_bool]
  have hlog_lo : -E ≤ Real.log (canonPartitionK β h x) := by
    have h1 := Real.log_le_log (Real.exp_pos (-E)) hlo
    rwa [Real.log_exp] at h1
  have hlog_hi : Real.log (canonPartitionK β h x) ≤ (N : ℝ) * Real.log 2 + E := by
    have h1 := Real.log_le_log (canonPartitionK_pos β h x) hhi
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h1
    simpa [Nat.cast_add] using h1
  have hlog2 : 0 ≤ (N : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg one_le_two)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by dsimp only [dom, E]; linarith, by dsimp only [dom, E]; linarith⟩

private lemma integrable_ruelleTreeZProd_two_cosh_log_ratio (N K : ℕ) (β : ℕ → ℝ)
    (h : ℝ) {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) :
    Integrable (fun ω : RuelleProdState N k B ↦
        Real.log (ruelleTreeZProd N m (pspinInc β K q) B
            (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) ω.1 ω.2) -
          Real.log (ruelleTreeZProd N m (pspinInc β K q) B
            (fun _ ↦ 1) (fun _ ↦ h) ω.1 ω.2))
      (ruelleProdMeasure N k B) := by
  have hm1 : Measurable (fun ω : RuelleProdState N k B ↦
      Real.log (ruelleTreeZProd N m (pspinInc β K q) B
        (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) ω.1 ω.2)) :=
    Real.measurable_log.comp (measurable_ruelleTreeZProd N m (pspinInc β K q) B
      (continuous_const.mul Real.continuous_cosh) (fun _ ↦ h))
  have hm2 : Measurable (fun ω : RuelleProdState N k B ↦
      Real.log (ruelleTreeZProd N m (pspinInc β K q) B
        (fun _ ↦ 1) (fun _ ↦ h) ω.1 ω.2)) :=
    Real.measurable_log.comp (measurable_ruelleTreeZProd N m (pspinInc β K q) B
      continuous_const (fun _ ↦ h))
  let dom : RuelleProdState N k B → ℝ := fun ω ↦
    (N : ℝ) * Real.log 2 + |h| * (N : ℝ) +
      ∑ i : Fin N, ∑ α : RuelleLeaf k B, |leafField (pspinInc β K q) (ω.2 i) α|
  have hdom : Integrable dom (ruelleProdMeasure N k B) := by
    refine (integrable_const _).add (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun α _ ↦ ?_)
    have hm_snd : MeasurePreserving Prod.snd
        ((ruelleWeightMeasure k B).prod (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B))
        (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B) := measurePreserving_snd
    have hmp := (measurePreserving_eval (fun _ : Fin N ↦ ruelleGaussMeasure k B) i).comp hm_snd
    exact hmp.integrable_comp_of_integrable (integrable_leafField_eval B (pspinInc β K q) α)
  refine hdom.mono' (hm1.sub hm2).aestronglyMeasurable ?_
  filter_upwards [ae_ruelleProdGood N B] with ω hω
  have hz1 : 0 < ruelleTreeZProd N m (pspinInc β K q) B
      (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) ω.1 ω.2 :=
    ruelleTreeZProd_pos_of_good N m (pspinInc β K q) B
      (fun y ↦ mul_pos two_pos (Real.cosh_pos y)) hB (fun _ ↦ h) hω ω.2
  have hz2 : 0 < ruelleTreeZProd N m (pspinInc β K q) B
      (fun _ ↦ 1) (fun _ ↦ h) ω.1 ω.2 :=
    ruelleTreeZProd_pos_of_good N m (pspinInc β K q) B (fun _ ↦ zero_lt_one) hB
      (fun _ ↦ h) hω ω.2
  rw [Real.norm_eq_abs, ← Real.log_div hz1.ne' hz2.ne']
  set E : ℝ := |h| * (N : ℝ) +
    ∑ i : Fin N, ∑ α : RuelleLeaf k B, |leafField (pspinInc β K q) (ω.2 i) α|
  have hbd_prod (α : RuelleLeaf k B) :
      ∏ i : Fin N, (2 * Real.cosh (h + leafField (pspinInc β K q) (ω.2 i) α)) ≤
        (2 : ℝ) ^ N * Real.exp E := by
    have hle_i (i : Fin N) :
        2 * Real.cosh (h + leafField (pspinInc β K q) (ω.2 i) α) ≤
          2 * Real.exp (|h| + |leafField (pspinInc β K q) (ω.2 i) α|) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (h + leafField (pspinInc β K q) (ω.2 i) α) ≤
          Real.exp (|h| + |leafField (pspinInc β K q) (ω.2 i) α|) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_add_le _ _))
      have h2 : Real.exp (-(h + leafField (pspinInc β K q) (ω.2 i) α)) ≤
          Real.exp (|h| + |leafField (pspinInc β K q) (ω.2 i) α|) :=
        Real.exp_le_exp.mpr (by linarith [neg_abs_le h, neg_abs_le (leafField (pspinInc β K q)
          (ω.2 i) α)])
      linarith
    calc ∏ i : Fin N, (2 * Real.cosh (h + leafField (pspinInc β K q) (ω.2 i) α))
        ≤ ∏ i : Fin N, (2 * Real.exp (|h| + |leafField (pspinInc β K q) (ω.2 i) α|)) :=
          Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ hle_i i
      _ = (2 : ℝ) ^ N *
            Real.exp (∑ i : Fin N, (|h| + |leafField (pspinInc β K q) (ω.2 i) α|)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Real.exp_sum]
      _ ≤ (2 : ℝ) ^ N * Real.exp E := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_comm (N : ℝ) |h|]
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
          exact Finset.single_le_sum (f := fun α' ↦ |leafField (pspinInc β K q) (ω.2 i) α'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α)
  have hge_one :
      1 ≤ ruelleTreeZProd N m (pspinInc β K q) B
          (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) ω.1 ω.2 /
        ruelleTreeZProd N m (pspinInc β K q) B (fun _ ↦ 1) (fun _ ↦ h) ω.1 ω.2 := by
    rw [one_le_div hz2, ruelleTreeZProd_eq_sum_leafWeight, ruelleTreeZProd_eq_sum_leafWeight]
    refine Finset.sum_le_sum fun α _ ↦
      mul_le_mul_of_nonneg_left ?_ (leafWeight_pos_of_good m B hB hω α).le
    rw [Finset.prod_const_one]
    refine (Finset.prod_eq_one (s := (Finset.univ : Finset (Fin N)))
      (f := fun _ ↦ (1 : ℝ)) fun _ _ ↦ rfl).symm.trans_le ?_
    refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ ?_
    have hch : 1 ≤ Real.cosh (h + leafField (pspinInc β K q) (ω.2 i) α) :=
      Real.one_le_cosh _
    linarith
  have hle_top :
      ruelleTreeZProd N m (pspinInc β K q) B
          (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) ω.1 ω.2 /
        ruelleTreeZProd N m (pspinInc β K q) B (fun _ ↦ 1) (fun _ ↦ h) ω.1 ω.2 ≤
        (2 : ℝ) ^ N * Real.exp E := by
    rw [div_le_iff₀ hz2, ruelleTreeZProd_const_one, ruelleTreeZProd_eq_sum_leafWeight,
      ruelleTotalZ_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    rw [mul_comm ((2 : ℝ) ^ N * Real.exp E) (leafWeight m B ω.1 α)]
    exact mul_le_mul_of_nonneg_left (hbd_prod α)
      (leafWeight_pos_of_good m B hB hω α).le
  have hlog_nn : 0 ≤ Real.log
      (ruelleTreeZProd N m (pspinInc β K q) B (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) ω.1 ω.2 /
        ruelleTreeZProd N m (pspinInc β K q) B (fun _ ↦ 1) (fun _ ↦ h) ω.1 ω.2) :=
    Real.log_nonneg hge_one
  have hlog_hi : Real.log
      (ruelleTreeZProd N m (pspinInc β K q) B (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) ω.1 ω.2 /
        ruelleTreeZProd N m (pspinInc β K q) B (fun _ ↦ 1) (fun _ ↦ h) ω.1 ω.2) ≤
      (N : ℝ) * Real.log 2 + E := by
    have h1 := Real.log_le_log (div_pos hz1 hz2) hle_top
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h1
  rw [abs_of_nonneg hlog_nn]
  exact hlog_hi.trans_eq (by dsimp only [dom, E]; ring)

private lemma integrable_ruelleTreeZProd_exp_log_ratio (N K : ℕ) (β : ℕ → ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) :
    Integrable (fun ω : RuelleProdState N k B ↦
        Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B Real.exp (fun _ ↦ 0) ω.1 ω.2) -
          Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B
            (fun _ ↦ 1) (fun _ ↦ 0) ω.1 ω.2))
      (ruelleProdMeasure N k B) := by
  have hm1 : Measurable (fun ω : RuelleProdState N k B ↦
      Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B Real.exp (fun _ ↦ 0) ω.1 ω.2)) :=
    Real.measurable_log.comp (measurable_ruelleTreeZProd N m (pspinRadInc β K q) B
      Real.continuous_exp (fun _ ↦ 0))
  have hm2 : Measurable (fun ω : RuelleProdState N k B ↦
      Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B
        (fun _ ↦ 1) (fun _ ↦ 0) ω.1 ω.2)) :=
    Real.measurable_log.comp (measurable_ruelleTreeZProd N m (pspinRadInc β K q) B
      continuous_const (fun _ ↦ 0))
  let dom : RuelleProdState N k B → ℝ := fun ω ↦
    ∑ i : Fin N, ∑ α : RuelleLeaf k B, |leafField (pspinRadInc β K q) (ω.2 i) α|
  have hdom : Integrable dom (ruelleProdMeasure N k B) := by
    refine integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun α _ ↦ ?_
    have hm_snd : MeasurePreserving Prod.snd
        ((ruelleWeightMeasure k B).prod (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B))
        (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B) := measurePreserving_snd
    have hmp := (measurePreserving_eval (fun _ : Fin N ↦ ruelleGaussMeasure k B) i).comp hm_snd
    exact hmp.integrable_comp_of_integrable (integrable_leafField_eval B (pspinRadInc β K q) α)
  refine hdom.mono' (hm1.sub hm2).aestronglyMeasurable ?_
  filter_upwards [ae_ruelleProdGood N B] with ω hω
  have hz1 : 0 < ruelleTreeZProd N m (pspinRadInc β K q) B Real.exp (fun _ ↦ 0) ω.1 ω.2 :=
    ruelleTreeZProd_pos_of_good N m (pspinRadInc β K q) B Real.exp_pos hB (fun _ ↦ 0) hω ω.2
  have hz2 : 0 < ruelleTreeZProd N m (pspinRadInc β K q) B (fun _ ↦ 1) (fun _ ↦ 0) ω.1 ω.2 :=
    ruelleTreeZProd_pos_of_good N m (pspinRadInc β K q) B (fun _ ↦ zero_lt_one) hB
      (fun _ ↦ 0) hω ω.2
  rw [Real.norm_eq_abs, ← Real.log_div hz1.ne' hz2.ne', abs_le]
  have hbd (α : RuelleLeaf k B) :
      |∑ i : Fin N, leafField (pspinRadInc β K q) (ω.2 i) α| ≤ dom ω :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (f := fun α' ↦ |leafField (pspinRadInc β K q) (ω.2 i) α'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α))
  have hlo : Real.exp (-dom ω) ≤
      ruelleTreeZProd N m (pspinRadInc β K q) B Real.exp (fun _ ↦ 0) ω.1 ω.2 /
        ruelleTreeZProd N m (pspinRadInc β K q) B (fun _ ↦ 1) (fun _ ↦ 0) ω.1 ω.2 := by
    rw [le_div_iff₀ hz2, ruelleTreeZProd_const_one, ruelleTreeZProd_eq_sum_leafWeight,
      ruelleTotalZ_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    simp_rw [zero_add, ← Real.exp_sum]
    rw [mul_comm (Real.exp (-dom ω))]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_of_abs_le (hbd α)))
      (leafWeight_pos_of_good m B hB hω α).le
  have hhi :
      ruelleTreeZProd N m (pspinRadInc β K q) B Real.exp (fun _ ↦ 0) ω.1 ω.2 /
        ruelleTreeZProd N m (pspinRadInc β K q) B (fun _ ↦ 1) (fun _ ↦ 0) ω.1 ω.2 ≤
        Real.exp (dom ω) := by
    rw [div_le_iff₀ hz2, ruelleTreeZProd_const_one, ruelleTreeZProd_eq_sum_leafWeight,
      ruelleTotalZ_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    simp_rw [zero_add, ← Real.exp_sum]
    rw [mul_comm (Real.exp (dom ω)) (leafWeight m B ω.1 α)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (le_of_abs_le (hbd α)))
      (leafWeight_pos_of_good m B hB hω α).le
  exact ⟨by have h1 := Real.log_le_log (Real.exp_pos (-dom ω)) hlo; rwa [Real.log_exp] at h1,
    by have h1 := Real.log_le_log (div_pos hz1 hz2) hhi; rwa [Real.log_exp] at h1⟩

private def envSplitZEquiv (N K k : ℕ) (B : Fin k → ℕ) :
    RuelleInterpEnv N K k B ≃ᵐ (PertSpinIdx N N → ℝ) × RuelleInterpRest N K k B where
  toFun env := (env.2.1, (env.1, env.2.2))
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

private lemma measurePreserving_envSplitZEquiv (N K k : ℕ) (B : Fin k → ℕ) :
    MeasurePreserving (envSplitZEquiv N K k B) (ruelleInterpMeasure N K k B)
      ((pertCouplingMeasure N N).prod
        ((canonMeasureK (N + 0) K).prod
          ((pertParamMeasure N).prod
            ((ruelleWeightMeasure k B).prod
              ((Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B).prod
                (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B)))))) := by
  let μx := canonMeasureK (N + 0) K
  let μz := pertCouplingMeasure N N
  let μrest := (pertParamMeasure N).prod
    ((ruelleWeightMeasure k B).prod
      ((Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B).prod
        (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B)))
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := IdxK (N + 0) K → ℝ)
        (β := PertSpinIdx N N → ℝ)).symm
      (μx.prod (μz.prod μrest)) ((μx.prod μz).prod μrest) :=
    (measurePreserving_prodAssoc μx μz μrest).symm
  have h4 := MeasurePreserving.prod (Measure.measurePreserving_swap (μ := μx) (ν := μz))
    (MeasurePreserving.id μrest)
  have h5 := measurePreserving_prodAssoc μz μx μrest
  refine ((h5.comp h4).comp h3).congr (envSplitZEquiv N K k B).measurable
    (ae_of_all _ fun _ ↦ rfl)

lemma ruelleInterpΦ_one_ge {N : ℕ} (hN : 1 ≤ N) (K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) :
    canonFreeEnergyK N K β h +
        (N : ℝ)⁻¹ * ∫ ω : RuelleProdState N k B,
          (Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B
              Real.exp (fun _ ↦ 0) ω.1 ω.2) -
            Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B
              (fun _ ↦ 1) (fun _ ↦ 0) ω.1 ω.2))
          ∂ruelleProdMeasure N k B ≤
      ruelleInterpΦ N K β h m B q 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let μx := canonMeasureK (N + 0) K
  let μz := pertCouplingMeasure N N
  let μu := pertParamMeasure N
  let μW := ruelleWeightMeasure k B
  let μG := Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B
  let μrest := μx.prod (μu.prod (μW.prod (μG.prod μG)))
  let eqv := envSplitZEquiv N K k B
  have hmp := measurePreserving_envSplitZEquiv N K k B
  let g : RuelleInterpRest N K k B → ℝ :=
    fun r ↦ Real.log (canonPartitionK β h r.1) +
      (Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B
          Real.exp (fun _ ↦ 0) r.2.2.1 r.2.2.2.2) -
        Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B
          (fun _ ↦ 1) (fun _ ↦ 0) r.2.2.1 r.2.2.2.2))
  have hint_full : Integrable (ruelleInterpLogZ N K β h m B q 1) (ruelleInterpMeasure N K k B) :=
    integrable_ruelleInterpLogZ N K β h m hB q ⟨zero_le_one, le_rfl⟩
  have hint_split :
      Integrable (fun p ↦ ruelleInterpLogZ N K β h m B q 1 (eqv.symm p)) (μz.prod μrest) :=
    (hmp.integrable_comp_emb eqv.measurableEmbedding).mp
      (hint_full.congr (ae_of_all _ fun env ↦ by simp [eqv]))
  have h_inner_int : Integrable (fun r ↦
      ∫ z, ruelleInterpLogZ N K β h m B q 1 (eqv.symm (z, r)) ∂μz) μrest :=
    hint_split.integral_prod_right
  have hint_x_term : Integrable (fun r : RuelleInterpRest N K k B ↦
      Real.log (canonPartitionK β h r.1)) μrest := by
    have hm_x : MeasurePreserving (Prod.fst : RuelleInterpRest N K k B → _) μrest μx :=
      measurePreserving_fst
    exact hm_x.integrable_comp_of_integrable (integrable_log_canonPartitionK N K β h)
  have hint_r_term : Integrable (fun r : RuelleInterpRest N K k B ↦
      Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B
          Real.exp (fun _ ↦ 0) r.2.2.1 r.2.2.2.2) -
        Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B
          (fun _ ↦ 1) (fun _ ↦ 0) r.2.2.1 r.2.2.2.2)) μrest := by
    let proj : RuelleInterpRest N K k B → RuelleProdState N k B := fun r ↦ (r.2.2.1, r.2.2.2.2)
    have hm_rest : MeasurePreserving proj μrest (ruelleProdMeasure N k B) := by
      have hm1 : MeasurePreserving Prod.snd
          (μx.prod (μu.prod (μW.prod (μG.prod μG))))
          (μu.prod (μW.prod (μG.prod μG))) := measurePreserving_snd
      have hm2 : MeasurePreserving Prod.snd
          (μu.prod (μW.prod (μG.prod μG))) (μW.prod (μG.prod μG)) := measurePreserving_snd
      have hm3 : MeasurePreserving (fun q : RuelleWeightState k B ×
          ((Fin N → RuelleGaussState k B) × (Fin N → RuelleGaussState k B)) ↦ (q.1, q.2.2))
          (μW.prod (μG.prod μG)) (μW.prod μG) :=
        (MeasurePreserving.id μW).prod (measurePreserving_snd (μ := μG) (ν := μG))
      exact (hm3.comp hm2).comp hm1
    exact hm_rest.integrable_comp_of_integrable
      (integrable_ruelleTreeZProd_exp_log_ratio N K β m hB q)
  have hint_g : Integrable g μrest := hint_x_term.add hint_r_term
  have hae_g_le : ∀ᵐ r ∂μrest,
      g r ≤ ∫ z, ruelleInterpLogZ N K β h m B q 1 (eqv.symm (z, r)) ∂μz := by
    have haeW : ∀ᵐ r ∂μrest, RuelleWeightGood r.2.2.1 :=
      Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_snd.ae
          (Measure.quasiMeasurePreserving_fst.ae (ae_ruelleWeightGood B)))
    filter_upwards [haeW] with r hrW
    have hsand := log_pspinExtPartition_zero_le_integral_z N 0 K (fun p ↦ Real.sqrt 1 * β p)
      (ruelleLeafProbGood m B r.2.2.1) (ruelleLeafProbGood_nonneg m B hB r.2.2.1)
      (sum_ruelleLeafProbGood_eq_one m B hB r.2.2.1)
      (ruelleInterpF₀ N β K h B q 1 r.2.2.2.1 r.2.2.2.2) (pertScale N) r.2.1 r.1
    rw [pspinExtPartition_ruelleInterp_one N K β h m B q hrW r.2.2.2.1 r.2.2.2.2 r.2.1 r.1]
      at hsand
    have hZ1 := ruelleTreeZProd_pos_of_good N m (pspinRadInc β K q) B Real.exp_pos hB
      (fun _ ↦ 0) hrW r.2.2.2.2
    have hZ2 := ruelleTreeZProd_pos_of_good N m (pspinRadInc β K q) B (fun _ ↦ zero_lt_one) hB
      (fun _ ↦ 0) hrW r.2.2.2.2
    have hcan := canonPartitionK_pos β h r.1
    rw [Real.log_mul hcan.ne' (div_pos hZ1 hZ2).ne', Real.log_div hZ1.ne' hZ2.ne'] at hsand
    exact hsand
  have hmono := integral_mono_ae hint_g h_inner_int hae_g_le
  have hRHS :
      (∫ env, ruelleInterpLogZ N K β h m B q 1 env ∂ruelleInterpMeasure N K k B) =
        ∫ r, (∫ z, ruelleInterpLogZ N K β h m B q 1 (eqv.symm (z, r)) ∂μz) ∂μrest := by
    have hcomp := hmp.integral_comp'
      (g := fun p ↦ ruelleInterpLogZ N K β h m B q 1 (eqv.symm p))
    dsimp only [eqv] at hcomp
    simp only [MeasurableEquiv.symm_apply_apply] at hcomp
    rw [hcomp]
    exact integral_prod_symm _ hint_split
  have hLHS :
      (∫ r, g r ∂μrest) =
        (∫ x : IdxK (N + 0) K → ℝ, Real.log (canonPartitionK β h x) ∂μx) +
          ∫ ω : RuelleProdState N k B,
            (Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B
                Real.exp (fun _ ↦ 0) ω.1 ω.2) -
              Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B
                (fun _ ↦ 1) (fun _ ↦ 0) ω.1 ω.2))
            ∂ruelleProdMeasure N k B := by
    rw [integral_add hint_x_term hint_r_term]
    congr 1
    · have hm_x : MeasurePreserving (Prod.fst : RuelleInterpRest N K k B → _) μrest μx :=
        measurePreserving_fst
      rw [← hm_x.map_eq]
      exact (integral_map hm_x.measurable.aemeasurable (by
        rw [hm_x.map_eq]
        exact (integrable_log_canonPartitionK N K β h).aestronglyMeasurable)).symm
    · let proj : RuelleInterpRest N K k B → RuelleProdState N k B :=
        fun r ↦ (r.2.2.1, r.2.2.2.2)
      have hm_rest : MeasurePreserving proj μrest (ruelleProdMeasure N k B) := by
        have hm1 : MeasurePreserving Prod.snd
            (μx.prod (μu.prod (μW.prod (μG.prod μG))))
            (μu.prod (μW.prod (μG.prod μG))) := measurePreserving_snd
        have hm2 : MeasurePreserving Prod.snd
            (μu.prod (μW.prod (μG.prod μG))) (μW.prod (μG.prod μG)) := measurePreserving_snd
        have hm3 : MeasurePreserving (fun q : RuelleWeightState k B ×
            ((Fin N → RuelleGaussState k B) × (Fin N → RuelleGaussState k B)) ↦ (q.1, q.2.2))
            (μW.prod (μG.prod μG)) (μW.prod μG) :=
          (MeasurePreserving.id μW).prod (measurePreserving_snd (μ := μG) (ν := μG))
        exact (hm3.comp hm2).comp hm1
      rw [← hm_rest.map_eq]
      have hmeas := (integrable_ruelleTreeZProd_exp_log_ratio N K β m hB q).aestronglyMeasurable
      exact (integral_map hm_rest.measurable.aemeasurable (by
        rw [hm_rest.map_eq]; exact hmeas)).symm
  have hcan_eq : canonFreeEnergyK N K β h =
      (N : ℝ)⁻¹ *
        ∫ x : IdxK (N + 0) K → ℝ, Real.log (canonPartitionK β h x) ∂μx := by
    rw [canonFreeEnergyK_def]
    simp only [canonRandomFreeEnergyK_def, one_div, integral_const_mul]
    rfl
  rw [ruelleInterpΦ, hRHS, hcan_eq, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hLHS.symm.trans_le hmono) (inv_nonneg.mpr hNpos.le)

lemma ruelleInterpΦ_zero_le {N : ℕ} (hN : 1 ≤ N) (K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ} (hB : PosBranching B)
    (q : Fin (k + 1) → ℝ) :
    ruelleInterpΦ N K β h m B q 0 ≤
      (N : ℝ)⁻¹ * ∫ ω : RuelleProdState N k B,
          (Real.log (ruelleTreeZProd N m (pspinInc β K q) B
              (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) ω.1 ω.2) -
            Real.log (ruelleTreeZProd N m (pspinInc β K q) B
              (fun _ ↦ 1) (fun _ ↦ h) ω.1 ω.2))
          ∂ruelleProdMeasure N k B +
        (N : ℝ)⁻¹ * (2 / 3 * (pertScale N) ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let μG := Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B
  let μW := ruelleWeightMeasure k B
  let μu := pertParamMeasure N
  let μz := pertCouplingMeasure N N
  let μx := canonMeasureK (N + 0) K
  let μrest := μx.prod (μu.prod (μW.prod (μG.prod μG)))
  let eqv := envSplitZEquiv N K k B
  have hmp := measurePreserving_envSplitZEquiv N K k B
  let g : RuelleInterpRest N K k B → ℝ :=
    fun r ↦ (Real.log (ruelleTreeZProd N m (pspinInc β K q) B
        (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) r.2.2.1 r.2.2.2.1) -
      Real.log (ruelleTreeZProd N m (pspinInc β K q) B
        (fun _ ↦ 1) (fun _ ↦ h) r.2.2.1 r.2.2.2.1)) +
      2 / 3 * (pertScale N) ^ 2
  have hint_full : Integrable (ruelleInterpLogZ N K β h m B q 0) (ruelleInterpMeasure N K k B) :=
    integrable_ruelleInterpLogZ N K β h m hB q ⟨le_rfl, zero_le_one⟩
  have hint_split :
      Integrable (fun p ↦ ruelleInterpLogZ N K β h m B q 0 (eqv.symm p)) (μz.prod μrest) :=
    (hmp.integrable_comp_emb eqv.measurableEmbedding).mp
      (hint_full.congr (ae_of_all _ fun env ↦ by simp [eqv]))
  have h_inner_int : Integrable (fun r ↦
      ∫ z, ruelleInterpLogZ N K β h m B q 0 (eqv.symm (z, r)) ∂μz) μrest :=
    hint_split.integral_prod_right
  have hint_g_main : Integrable (fun r : RuelleInterpRest N K k B ↦
      Real.log (ruelleTreeZProd N m (pspinInc β K q) B
          (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) r.2.2.1 r.2.2.2.1) -
        Real.log (ruelleTreeZProd N m (pspinInc β K q) B
          (fun _ ↦ 1) (fun _ ↦ h) r.2.2.1 r.2.2.2.1)) μrest := by
    let proj : RuelleInterpRest N K k B → RuelleProdState N k B := fun r ↦ (r.2.2.1, r.2.2.2.1)
    have hm_rest : MeasurePreserving proj μrest (ruelleProdMeasure N k B) := by
      have hm1 : MeasurePreserving Prod.snd
          (μx.prod (μu.prod (μW.prod (μG.prod μG))))
          (μu.prod (μW.prod (μG.prod μG))) := measurePreserving_snd
      have hm2 : MeasurePreserving Prod.snd
          (μu.prod (μW.prod (μG.prod μG))) (μW.prod (μG.prod μG)) := measurePreserving_snd
      have hm3 : MeasurePreserving (fun q : RuelleWeightState k B ×
          ((Fin N → RuelleGaussState k B) × (Fin N → RuelleGaussState k B)) ↦ (q.1, q.2.1))
          (μW.prod (μG.prod μG)) (μW.prod μG) :=
        (MeasurePreserving.id μW).prod (measurePreserving_fst (μ := μG) (ν := μG))
      exact (hm3.comp hm2).comp hm1
    exact hm_rest.integrable_comp_of_integrable
      (integrable_ruelleTreeZProd_two_cosh_log_ratio N K β h m hB q)
  have hint_g : Integrable g μrest := hint_g_main.add (integrable_const _)
  have hae_le_g : ∀ᵐ r ∂μrest,
      (∫ z, ruelleInterpLogZ N K β h m B q 0 (eqv.symm (z, r)) ∂μz) ≤ g r := by
    have haeu : ∀ᵐ r ∂μrest, ∀ p : Fin N, r.2.1 p ∈ Set.Icc (1 : ℝ) 2 :=
      Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_pertParamMeasure_mem N))
    have haeW : ∀ᵐ r ∂μrest, RuelleWeightGood r.2.2.1 :=
      Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_snd.ae
          (Measure.quasiMeasurePreserving_fst.ae (ae_ruelleWeightGood B)))
    filter_upwards [haeu, haeW] with r hru hrW
    have hsand := integral_log_pspinExtPartition_z_le hN 0 K (fun p ↦ Real.sqrt 0 * β p)
      (ruelleLeafProbGood m B r.2.2.1) (ruelleLeafProbGood_nonneg m B hB r.2.2.1)
      (sum_ruelleLeafProbGood_eq_one m B hB r.2.2.1)
      (ruelleInterpF₀ N β K h B q 0 r.2.2.2.1 r.2.2.2.2) (pertScale N) hru r.1
    rw [pspinExtPartition_ruelleInterp_zero N K β h m B q hrW r.2.2.2.1 r.2.2.2.2 r.2.1 r.1]
      at hsand
    have hZ1 := ruelleTreeZProd_pos_of_good N m (pspinInc β K q) B
      (fun y ↦ mul_pos two_pos (Real.cosh_pos y)) hB (fun _ ↦ h) hrW r.2.2.2.1
    have hZ2 := ruelleTreeZProd_pos_of_good N m (pspinInc β K q) B
      (fun _ ↦ zero_lt_one) hB (fun _ ↦ h) hrW r.2.2.2.1
    rw [Real.log_div hZ1.ne' hZ2.ne'] at hsand
    exact hsand
  have hmono := integral_mono_ae h_inner_int hint_g hae_le_g
  have hLHS :
      (∫ env, ruelleInterpLogZ N K β h m B q 0 env ∂ruelleInterpMeasure N K k B) =
        ∫ r, (∫ z, ruelleInterpLogZ N K β h m B q 0 (eqv.symm (z, r)) ∂μz) ∂μrest := by
    have hcomp := hmp.integral_comp'
      (g := fun p ↦ ruelleInterpLogZ N K β h m B q 0 (eqv.symm p))
    dsimp only [eqv] at hcomp
    simp only [MeasurableEquiv.symm_apply_apply] at hcomp
    rw [hcomp]
    exact integral_prod_symm _ hint_split
  have hRHS :
      (∫ r, g r ∂μrest) =
        (∫ ω : RuelleProdState N k B,
            (Real.log (ruelleTreeZProd N m (pspinInc β K q) B
                (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) ω.1 ω.2) -
              Real.log (ruelleTreeZProd N m (pspinInc β K q) B
                (fun _ ↦ 1) (fun _ ↦ h) ω.1 ω.2))
            ∂ruelleProdMeasure N k B) +
          2 / 3 * (pertScale N) ^ 2 := by
    have hprob : IsProbabilityMeasure μrest := by dsimp only [μrest]; infer_instance
    rw [integral_add hint_g_main (integrable_const _), integral_const, probReal_univ, one_smul]
    congr 1
    let proj : RuelleInterpRest N K k B → RuelleProdState N k B :=
      fun r ↦ (r.2.2.1, r.2.2.2.1)
    have hm_rest : MeasurePreserving proj μrest (ruelleProdMeasure N k B) := by
      have hm1 : MeasurePreserving Prod.snd
          (μx.prod (μu.prod (μW.prod (μG.prod μG))))
          (μu.prod (μW.prod (μG.prod μG))) := measurePreserving_snd
      have hm2 : MeasurePreserving Prod.snd
          (μu.prod (μW.prod (μG.prod μG))) (μW.prod (μG.prod μG)) := measurePreserving_snd
      have hm3 : MeasurePreserving (fun q : RuelleWeightState k B ×
          ((Fin N → RuelleGaussState k B) × (Fin N → RuelleGaussState k B)) ↦ (q.1, q.2.1))
          (μW.prod (μG.prod μG)) (μW.prod μG) :=
        (MeasurePreserving.id μW).prod (measurePreserving_fst (μ := μG) (ν := μG))
      exact (hm3.comp hm2).comp hm1
    rw [← hm_rest.map_eq]
    have hmeas :=
      (integrable_ruelleTreeZProd_two_cosh_log_ratio N K β h m hB q).aestronglyMeasurable
    exact (integral_map hm_rest.measurable.aemeasurable (by
      rw [hm_rest.map_eq]; exact hmeas)).symm
  rw [ruelleInterpΦ, hLHS, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hmono.trans_eq hRHS) (inv_nonneg.mpr hNpos.le)

end RuelleInterpEndpoints

end ProbabilityTheory
