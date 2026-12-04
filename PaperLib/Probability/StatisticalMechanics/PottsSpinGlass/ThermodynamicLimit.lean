module

public import PaperLib.Probability.StatisticalMechanics.PottsSpinGlass.Defs

import PaperLib.Probability.StatisticalMechanics.PottsSpinGlass.GaussianComparison
import Mathlib.Analysis.Subadditive
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Thermodynamic Limits for the Potts Spin Glass

Existence of the thermodynamic limits for constrained, balanced, and unconstrained quenched free
energy densities of the mean-field $\kappa$-state Potts spin glass:

1. **Constrained and balanced free energy limits**
   (`ProbabilityTheory.pottsFreeEnergyOn_le`,
   `ProbabilityTheory.exists_limit_pottsConstrainedFreeEnergy_zero`,
   `ProbabilityTheory.pottsConstrainedFreeEnergy_zero_le_limit`,
   `ProbabilityTheory.exists_limit_balancedPottsFreeEnergy`): superadditivity along rational
   magnetization sectors via overlap convexity, monotone Gaussian comparison, and Fekete's
   subadditive lemma, yielding existence of the constrained limit along multiples of $q$ and the
   balanced limit along multiples of $\kappa$.
2. **Unconstrained free energy thermodynamic limit**
   (`ProbabilityTheory.exists_limit_pottsFreeEnergy`): block-padding comparison with independent
   subsystems and Pisier's log-sum-exp maximal inequality across the $\le (N + 1)^\kappa$
   empirical magnetization sectors via sub-Gaussian concentration.

## Main declarations (`namespace ProbabilityTheory`)

- `pottsFreeEnergyOn_le`
- `exists_limit_pottsConstrainedFreeEnergy_zero`
- `pottsConstrainedFreeEnergy_zero_le_limit`
- `exists_limit_balancedPottsFreeEnergy`
- `exists_limit_pottsFreeEnergy`
-/

public section

open Filter Finset MeasureTheory PaperLib.ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Gaussian Linear-Field Helpers -/

section GaussianFieldHelpers

private lemma integrable_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (k : ι) :
    Integrable (fun g : ι → ℝ ↦ g k) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k).integrable_comp_of_integrable
    (memLp_id_gaussianReal' 2 (by simp) |>.integrable one_le_two)

private lemma hasGaussianLaw_matMul {α S : Type*} [Fintype α] [Finite S] (M : S → α → ℝ) :
    HasGaussianLaw (fun g : α → ℝ ↦ fun s : S ↦ ∑ k : α, M s k * g k)
      (Measure.pi fun _ : α ↦ gaussianReal 0 1) := by
  classical
  let _ := Fintype.ofFinite S
  let μ₀ : Measure (α → ℝ) := Measure.pi fun _ : α ↦ gaussianReal 0 1
  have hind : iIndepFun (fun (k : α) (g : α → ℝ) ↦ g k) μ₀ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hcoord (k : α) : HasGaussianLaw (fun g : α → ℝ ↦ g k) μ₀ := by
    refine ⟨(measurable_pi_apply k).aemeasurable, ?_⟩
    change IsGaussian (μ₀.map (Function.eval k))
    rw [(measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) k).map_eq]; infer_instance
  let L : (α → ℝ) →L[ℝ] (S → ℝ) :=
    { toFun g s := ∑ k : α, M s k * g k
      map_add' g₁ g₂ := by ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' c g := by ext s; simp [Finset.mul_sum, mul_left_comm]
      cont := continuous_pi fun s ↦ continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul (continuous_apply k) }
  exact (hind.hasGaussianLaw hcoord).map_fun L

private lemma integral_matMul {α S : Type*} [Fintype α] (M : S → α → ℝ) (s : S) :
    ∫ g : α → ℝ, (∑ k : α, M s k * g k) ∂(Measure.pi fun _ : α ↦ gaussianReal 0 1) = 0 := by
  classical
  rw [integral_finsetSum Finset.univ fun k _ ↦
    (integrable_eval_pi_gaussianReal k).const_mul (M s k)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_const_mul]
  have hm := (measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) k).map_eq
  have hi := integral_map (μ := Measure.pi fun _ : α ↦ gaussianReal 0 1)
    (measurable_pi_apply k).aemeasurable
    (continuous_id.aestronglyMeasurable : AEStronglyMeasurable id _)
  change (∫ x : ℝ, id x ∂(Measure.pi fun _ : α ↦ gaussianReal 0 1).map (Function.eval k)) =
    ∫ g : α → ℝ, g k ∂(Measure.pi fun _ : α ↦ gaussianReal 0 1) at hi
  simp only [id_eq] at hi
  rw [hm, integral_id_gaussianReal] at hi; rw [← hi, mul_zero]

private lemma cov_matMul {α S : Type*} [Fintype α] (M : S → α → ℝ) (s t : S) :
    cov[fun g : α → ℝ ↦ ∑ k : α, M s k * g k, fun g : α → ℝ ↦ ∑ k : α, M t k * g k;
      Measure.pi fun _ : α ↦ gaussianReal 0 1] = ∑ k : α, M s k * M t k := by
  classical
  let μ₀ : Measure (α → ℝ) := Measure.pi fun _ : α ↦ gaussianReal 0 1
  have hmem (k : α) : MemLp (fun g : α → ℝ ↦ g k) 2 μ₀ :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) k)
  have hind : iIndepFun (fun (k : α) (g : α → ℝ) ↦ g k) μ₀ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hcov (k l : α) : cov[fun g : α → ℝ ↦ g k, fun g : α → ℝ ↦ g l; μ₀] =
      if k = l then 1 else 0 := by
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte, covariance_self (hmem k).aemeasurable]
      have hmp := measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) k
      have hv := variance_map (μ := μ₀) aemeasurable_id hmp.measurable.aemeasurable
      change Var[id; μ₀.map (Function.eval k)] = Var[fun g : α → ℝ ↦ g k; μ₀] at hv
      rw [← hv, hmp.map_eq, variance_id_gaussianReal, NNReal.coe_one]
    · simp only [hkl, ↓reduceIte]
      exact (hind.indepFun hkl).covariance_eq_zero (hmem k) (hmem l)
  rw [covariance_fun_sum_left (fun k ↦ (hmem k).const_mul (M s k))
    (memLp_finsetSum _ fun l _ ↦ (hmem l).const_mul (M t l))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [covariance_fun_sum_right (fun l ↦ (hmem l).const_mul (M t l)) ((hmem k).const_mul (M s k))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov k]
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Ne.symm hlk])
    (fun hm ↦ absurd (Finset.mem_univ k) hm)]
  simp

private lemma exp_pottsLinearField_eq {ι : Type*} [Fintype ι] (w : ι → ℝ) (g : ι → ℝ) :
    Real.exp (∑ p : ι, g p * w p) = ∏ p : ι, Real.exp (w p * g p) := by
  rw [Real.exp_sum]; exact Finset.prod_congr rfl fun p _ ↦ by rw [mul_comm]

private lemma integrable_exp_pottsLinearField {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    Integrable (fun g : ι → ℝ ↦ Real.exp (∑ p : ι, g p * w p))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  simp_rw [exp_pottsLinearField_eq]
  exact Integrable.fintype_prod fun p ↦ by
    simpa only [NNReal.coe_one, mul_one] using
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (w p))

private lemma integral_exp_pottsLinearField {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    ∫ g : ι → ℝ, Real.exp (∑ p : ι, g p * w p) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      Real.exp (2⁻¹ * ∑ p : ι, w p ^ 2) := by
  simp_rw [exp_pottsLinearField_eq,
    integral_fintype_prod_eq_prod (f := fun p (x : ℝ) ↦ Real.exp (w p * x))]
  have hmgf (p : ι) :
      ∫ x : ℝ, Real.exp (w p * x) ∂gaussianReal 0 1 = Real.exp (2⁻¹ * w p ^ 2) := by
    have hm := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (w p)
    simp only [mgf, zero_mul, zero_add, NNReal.coe_one] at hm
    exact hm.trans (by congr 1; ring)
  simp_rw [hmgf, ← Real.exp_sum, ← Finset.mul_sum]

private lemma pottsHamiltonian_eq_linearField {N κ : ℕ} (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Fin κ) : pottsHamiltonian g σ =
    ∑ p : Fin N × Fin N, g p * ((Real.sqrt (N : ℝ))⁻¹ * (if σ p.1 = σ p.2 then 1 else 0)) := by
  rw [pottsHamiltonian_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring

private lemma integral_log_le_log_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_pos : ∀ ω, 0 < f ω)
    (hf_int : Integrable f μ) (hlog_int : Integrable (fun ω ↦ Real.log (f ω)) μ)
    {A : ℝ} (hA_pos : 0 < A) (hA : ∫ ω, f ω ∂μ ≤ A) :
    ∫ ω, Real.log (f ω) ∂μ ≤ Real.log A := by
  have hint := integral_mono (hlog_int.sub (integrable_const (Real.log A)))
    ((hf_int.div_const A).sub (integrable_const 1)) fun ω ↦ by
      simp only [Pi.sub_apply]
      rw [← Real.log_div (hf_pos ω).ne' hA_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hf_pos ω) hA_pos)
  simp only [Pi.sub_apply] at hint
  rw [integral_sub hlog_int (integrable_const (Real.log A)),
    integral_sub (hf_int.div_const A) (integrable_const 1),
    integral_const, integral_const, probReal_univ, integral_div, one_smul, one_smul] at hint
  linarith [(div_le_one hA_pos).mpr hA]

private lemma integrable_logSumExp_of_affine {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [Nonempty S] {μ : Measure Ω} [IsFiniteMeasure μ] (a : S → ℝ) (L : S → Ω → ℝ)
    (hL_meas : ∀ s, Measurable (L s)) (hL_int : ∀ s, Integrable (L s) μ) :
    Integrable (fun ω ↦ Real.log (∑ s : S, Real.exp (a s + L s ω))) μ := by
  have hmeas : Measurable (fun ω ↦ Real.log (∑ s : S, Real.exp (a s + L s ω))) :=
    Real.measurable_log.comp
      (Finset.measurable_fun_sum Finset.univ fun s _ ↦ (measurable_const.add (hL_meas s)).exp)
  have hdom : Integrable (fun ω ↦ Real.log (Fintype.card S : ℝ) + ∑ s : S, |a s + L s ω|) μ :=
    (integrable_const _).add
      (integrable_finsetSum Finset.univ fun s _ ↦ ((integrable_const _).add (hL_int s)).norm)
  refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  let M : ℝ := ∑ s : S, |a s + L s ω|
  have hH (s : S) : |a s + L s ω| ≤ M :=
    Finset.single_le_sum (f := fun τ ↦ |a τ + L τ ω|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have h1 := Real.log_le_log (Real.exp_pos (-M)) <|
    (Real.exp_le_exp.mpr (neg_le_of_abs_le (hH s₀))).trans (Finset.single_le_sum
      (f := fun τ ↦ Real.exp (a τ + L τ ω)) (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ s₀))
  have hsum_le : ∑ s : S, Real.exp (a s + L s ω) ≤ (Fintype.card S : ℝ) * Real.exp M :=
    (Finset.sum_le_sum fun s _ ↦ Real.exp_le_exp.mpr ((le_abs_self _).trans (hH s))).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have h2 := Real.log_le_log (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
    hsum_le
  rw [Real.log_exp] at h1
  rw [Real.log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne' (Real.exp_ne_zero _), Real.log_exp] at h2
  have hcard : 0 ≤ Real.log (Fintype.card S : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  exact ⟨by linarith, by linarith⟩

end GaussianFieldHelpers

/-! ### Annealed Upper Bound and Constrained / Balanced Thermodynamic Limits -/

section ConstrainedLimit

private def frobSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, A i j ^ 2

private lemma frobSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobSq A = ∑ i : m, ∑ j : n, A i j ^ 2 := rfl

private lemma frobSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_pottsHamiltonian_w_sq_le {N κ : ℕ} (hN : 0 < N) (β : ℝ) (σ : Fin N → Fin κ) :
    ∑ p : Fin N × Fin N,
      (β * ((Real.sqrt (N : ℝ))⁻¹ * (if σ p.1 = σ p.2 then (1 : ℝ) else 0))) ^ 2 ≤
      (N : ℝ) * β ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpt : ∀ p : Fin N × Fin N,
      (β * ((Real.sqrt (N : ℝ))⁻¹ * (if σ p.1 = σ p.2 then (1 : ℝ) else 0))) ^ 2 ≤
        β ^ 2 * (N : ℝ)⁻¹ := fun p ↦ by
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hNpos.le]
    by_cases hp : σ p.1 = σ p.2
    · simp [hp]
    · simp only [hp, ↓reduceIte, mul_zero, zero_pow (by decide : 2 ≠ 0)]; positivity
  calc ∑ p : Fin N × Fin N,
        (β * ((Real.sqrt (N : ℝ))⁻¹ * (if σ p.1 = σ p.2 then (1 : ℝ) else 0))) ^ 2
      ≤ ∑ _p : Fin N × Fin N, β ^ 2 * (N : ℝ)⁻¹ := Finset.sum_le_sum fun p _ ↦ hpt p
    _ = ((N * N : ℕ) : ℝ) * (β ^ 2 * (N : ℝ)⁻¹) := by simp [Finset.sum_const, Fintype.card_prod]
    _ = (N : ℝ) * β ^ 2 := by push_cast; field_simp [hNpos.ne']

/-- Uniform annealed upper bound on quenched free energy over any nonempty configuration sector
`S : Finset (Fin N → Fin κ)`: `pottsFreeEnergyOn S pottsHamiltonian β ≤ Real.log κ + β ^ 2 / 2`. -/
theorem pottsFreeEnergyOn_le {N κ : ℕ} (hN : 0 < N) {S : Finset (Fin N → Fin κ)}
    (hs : S.Nonempty) (β : ℝ) :
    pottsFreeEnergyOn S pottsHamiltonian β ≤ Real.log κ + β ^ 2 / 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let w : (Fin N → Fin κ) → Fin N × Fin N → ℝ := fun σ p ↦
    β * ((Real.sqrt (N : ℝ))⁻¹ * (if σ p.1 = σ p.2 then 1 else 0))
  have hZ_eq : ∀ g, pottsPartitionOn S pottsHamiltonian β g =
      ∑ σ ∈ S, Real.exp (∑ p : Fin N × Fin N, g p * w σ p) := fun g ↦ by
    rw [pottsPartitionOn_def]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [pottsHamiltonian_eq_linearField, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ by simp only [w]; ring
  have hZ_int : Integrable (fun g ↦ pottsPartitionOn S pottsHamiltonian β g)
      (skCouplingMeasure N) := by
    simp_rw [hZ_eq, skCouplingMeasure_def]
    exact integrable_finsetSum S fun σ _ ↦ integrable_exp_pottsLinearField (w σ)
  have hEZ_le : ∫ g, pottsPartitionOn S pottsHamiltonian β g ∂skCouplingMeasure N ≤
      (κ : ℝ) ^ N * Real.exp ((N : ℝ) * β ^ 2 / 2) := by
    simp_rw [hZ_eq, skCouplingMeasure_def]
    rw [integral_finsetSum S fun σ _ ↦ integrable_exp_pottsLinearField (w σ)]
    have hterm : ∀ σ ∈ S, ∫ g, Real.exp (∑ p : Fin N × Fin N, g p * w σ p)
        ∂(Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1) ≤
        Real.exp ((N : ℝ) * β ^ 2 / 2) := fun σ _ ↦ by
      rw [integral_exp_pottsLinearField]
      exact Real.exp_le_exp.mpr (by linarith [sum_pottsHamiltonian_w_sq_le hN β σ])
    calc ∑ σ ∈ S, ∫ g, Real.exp (∑ p : Fin N × Fin N, g p * w σ p)
            ∂(Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1)
        ≤ ∑ _σ ∈ S, Real.exp ((N : ℝ) * β ^ 2 / 2) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * Real.exp ((N : ℝ) * β ^ 2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (κ : ℝ) ^ N * Real.exp ((N : ℝ) * β ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_univ S).trans_eq (by simp [Fintype.card_fin]))
            (Real.exp_pos _).le
  obtain ⟨σ₀, hσ₀⟩ := hs
  have hκpos : (0 : ℝ) < κ := Nat.cast_pos.mpr (σ₀ ⟨0, hN⟩).pos
  have hlog_int : Integrable (fun g ↦ Real.log (pottsPartitionOn S pottsHamiltonian β g))
      (skCouplingMeasure N) :=
    integrable_log_pottsPartitionOn S pottsHamiltonian _ pottsHamiltonian_eq_linearField β
  have hlog_le := integral_log_le_log_integral (pottsPartitionOn_pos ⟨σ₀, hσ₀⟩ pottsHamiltonian β)
    hZ_int hlog_int (by positivity) hEZ_le
  rw [Real.log_mul (pow_pos hκpos N).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    at hlog_le
  rw [pottsFreeEnergyOn_def]
  calc (N : ℝ)⁻¹ * ∫ g, Real.log (pottsPartitionOn S pottsHamiltonian β g) ∂skCouplingMeasure N
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * Real.log κ + (N : ℝ) * β ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hNpos.le)
    _ = Real.log κ + β ^ 2 / 2 := by field_simp [hNpos.ne']

private lemma exists_fun_card_fiber_eq :
    ∀ (κ : ℕ) (k : Fin κ → ℕ),
      ∃ σ : Fin (∑ a, k a) → Fin κ, ∀ a : Fin κ, (Finset.univ.filter fun i ↦ σ i = a).card = k a
  | 0, _ => ⟨fun i ↦ i.elim0, fun a ↦ a.elim0⟩
  | κ + 1, k => by
    obtain ⟨σ', hσ'⟩ := exists_fun_card_fiber_eq κ (fun a : Fin κ ↦ k a.succ)
    let S' : ℕ := ∑ a : Fin κ, k a.succ
    have hsum : k 0 + S' = ∑ a : Fin (κ + 1), k a := (Fin.sum_univ_succ k).symm
    let e : Fin (k 0) ⊕ Fin S' ≃ Fin (∑ a : Fin (κ + 1), k a) :=
      finSumFinEquiv.trans (Fin.castOrderIso hsum).toEquiv
    let σ : Fin (∑ a : Fin (κ + 1), k a) → Fin (κ + 1) :=
      fun i ↦ Sum.elim (fun _ ↦ 0) (fun j ↦ (σ' j).succ) (e.symm i)
    refine ⟨σ, fun a ↦ ?_⟩
    rw [Finset.card_filter]
    have heq : (∑ i : Fin (∑ b, k b), if σ i = a then 1 else 0) =
        (∑ _j : Fin (k 0), if (0 : Fin (κ + 1)) = a then 1 else 0) +
          (∑ j : Fin S', if (σ' j).succ = a then 1 else 0) :=
      (Fintype.sum_equiv e.symm (fun i ↦ if σ i = a then (1 : ℕ) else 0)
        (fun x ↦ if Sum.elim (fun _ ↦ (0 : Fin (κ + 1))) (fun j ↦ (σ' j).succ) x = a
          then 1 else 0) fun _ ↦ rfl).trans (Fintype.sum_sum_type _)
    rw [heq]
    cases a using Fin.cases with
    | zero => simp
    | succ a =>
      have h0 : (∑ _j : Fin (k 0), if (0 : Fin (κ + 1)) = a.succ then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [Fin.succ_ne_zero a |>.symm]
      have h1 : (∑ j : Fin S', if (σ' j).succ = a.succ then 1 else 0) =
          (Finset.univ.filter fun j : Fin S' ↦ σ' j = a).card := by
        rw [Finset.card_filter]; exact Finset.sum_congr rfl fun j _ ↦ by simp
      rw [h0, zero_add, h1, hσ' a]

private lemma nonempty_pottsConstrainedConfigs_zero_mul {κ q : ℕ} (m : ℕ) (hm : 0 < m) (hq : 0 < q)
    (d : Fin κ → ℕ) (hd : ∑ a, d a = q) :
    (pottsConstrainedConfigs (m * q) (fun a ↦ (d a : ℝ) / (q : ℝ)) 0).Nonempty := by
  let k : Fin κ → ℕ := fun a ↦ m * d a
  have hk : ∑ a : Fin κ, k a = m * q := by simp only [k, ← Finset.mul_sum, hd]
  obtain ⟨σ₀, hσ₀⟩ := exists_fun_card_fiber_eq κ k
  let σ : Fin (m * q) → Fin κ := fun i ↦ σ₀ (Fin.cast hk.symm i)
  refine ⟨σ, mem_pottsConstrainedConfigs_zero_iff.mpr (funext fun a ↦ ?_)⟩
  have hcard : (Finset.univ.filter fun i : Fin (m * q) ↦ σ i = a).card = m * d a := by
    rw [Finset.card_filter]
    have h1 := Fintype.sum_equiv (Fin.castOrderIso hk.symm).toEquiv
      (fun i ↦ if σ i = a then (1 : ℕ) else 0) (fun i ↦ if σ₀ i = a then 1 else 0) fun _ ↦ rfl
    rw [h1, ← Finset.card_filter, hσ₀ a]
  rw [pottsColorProp_def, Finset.sum_boole, hcard]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  push_cast; field_simp [hm0, hq0]

private def concatConfig {N₁ N₂ κ : ℕ} (σ₁ : Fin N₁ → Fin κ) (σ₂ : Fin N₂ → Fin κ) :
    Fin (N₁ + N₂) → Fin κ :=
  fun i ↦ Sum.elim σ₁ σ₂ (finSumFinEquiv.symm i)

private lemma concatConfig_apply {N₁ N₂ κ : ℕ} (σ₁ : Fin N₁ → Fin κ) (σ₂ : Fin N₂ → Fin κ)
    (i : Fin (N₁ + N₂)) : concatConfig σ₁ σ₂ i = Sum.elim σ₁ σ₂ (finSumFinEquiv.symm i) := rfl

private lemma concatConfig_injective {N₁ N₂ κ : ℕ} :
    Function.Injective (fun p : (Fin N₁ → Fin κ) × (Fin N₂ → Fin κ) ↦ concatConfig p.1 p.2) := by
  rintro ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩ h; ext i
  · simpa [concatConfig_apply] using congr_arg Fin.val (congr_fun h (finSumFinEquiv (Sum.inl i)))
  · simpa [concatConfig_apply] using congr_arg Fin.val (congr_fun h (finSumFinEquiv (Sum.inr i)))

private lemma filter_concatConfig_card {N₁ N₂ : ℕ} {α : Type*} (P : α → Prop) [DecidablePred P]
    (f₁ : Fin N₁ → α) (f₂ : Fin N₂ → α) :
    (Finset.univ.filter fun i : Fin (N₁ + N₂) ↦
        P (Sum.elim f₁ f₂ (finSumFinEquiv.symm i))).card =
      (Finset.univ.filter fun i : Fin N₁ ↦ P (f₁ i)).card +
        (Finset.univ.filter fun i : Fin N₂ ↦ P (f₂ i)).card := by
  simp_rw [Finset.card_filter]
  exact (Fintype.sum_equiv finSumFinEquiv.symm
    (fun i : Fin (N₁ + N₂) ↦ if P (Sum.elim f₁ f₂ (finSumFinEquiv.symm i)) then (1 : ℕ) else 0)
    (fun x : Fin N₁ ⊕ Fin N₂ ↦ if P (Sum.elim f₁ f₂ x) then 1 else 0)
    fun _ ↦ rfl).trans (Fintype.sum_sum_type _)

private lemma mem_pottsConstrainedConfigs_zero_concatConfig {N₁ N₂ κ : ℕ} (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂)
    {d : Fin κ → ℝ} {σ₁ : Fin N₁ → Fin κ} {σ₂ : Fin N₂ → Fin κ}
    (h₁ : σ₁ ∈ pottsConstrainedConfigs _ d 0) (h₂ : σ₂ ∈ pottsConstrainedConfigs _ d 0) :
    concatConfig σ₁ σ₂ ∈ pottsConstrainedConfigs _ d 0 := by
  classical
  rw [mem_pottsConstrainedConfigs_zero_iff] at h₁ h₂ ⊢; ext a
  have hN10 : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
  have hN20 : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₂.ne'
  have hc₁ : ((Finset.univ.filter fun i : Fin N₁ ↦ σ₁ i = a).card : ℝ) = (N₁ : ℝ) * d a := by
    have ha := congr_fun h₁ a; rw [pottsColorProp_def, Finset.sum_boole] at ha
    field_simp [hN10] at ha ⊢; linarith
  have hc₂ : ((Finset.univ.filter fun i : Fin N₂ ↦ σ₂ i = a).card : ℝ) = (N₂ : ℝ) * d a := by
    have ha := congr_fun h₂ a; rw [pottsColorProp_def, Finset.sum_boole] at ha
    field_simp [hN20] at ha ⊢; linarith
  rw [pottsColorProp_def, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun i : Fin (N₁ + N₂) ↦ concatConfig σ₁ σ₂ i = a).card =
      (Finset.univ.filter fun i : Fin N₁ ↦ σ₁ i = a).card +
        (Finset.univ.filter fun i : Fin N₂ ↦ σ₂ i = a).card :=
    filter_concatConfig_card (fun x ↦ x = a) σ₁ σ₂
  have hcard_r : ((Finset.univ.filter fun i : Fin (N₁ + N₂) ↦ concatConfig σ₁ σ₂ i = a).card : ℝ) =
      ((N₁ + N₂ : ℕ) : ℝ) * d a := by rw [hcard, Nat.cast_add, Nat.cast_add, hc₁, hc₂]; ring
  rw [hcard_r, inv_mul_cancel_left₀ (by positivity : ((N₁ + N₂ : ℕ) : ℝ) ≠ 0)]

private lemma pottsOverlap_concatConfig {N₁ N₂ κ : ℕ}
    (σ₁ τ₁ : Fin N₁ → Fin κ) (σ₂ τ₂ : Fin N₂ → Fin κ) :
    pottsOverlap (concatConfig σ₁ σ₂) (concatConfig τ₁ τ₂) =
      ((N₁ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ))) • pottsOverlap σ₁ τ₁ +
        ((N₂ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ))) • pottsOverlap σ₂ τ₂ := by
  ext a b
  have hcard : (Finset.univ.filter fun i : Fin (N₁ + N₂) ↦
        concatConfig σ₁ σ₂ i = a ∧ concatConfig τ₁ τ₂ i = b).card =
      (Finset.univ.filter fun i : Fin N₁ ↦ σ₁ i = a ∧ τ₁ i = b).card +
        (Finset.univ.filter fun i : Fin N₂ ↦ σ₂ i = a ∧ τ₂ i = b).card := by
    have h := filter_concatConfig_card (α := Fin κ × Fin κ) (fun p ↦ p.1 = a ∧ p.2 = b)
      (fun i ↦ (σ₁ i, τ₁ i)) (fun i ↦ (σ₂ i, τ₂ i))
    have h1 : ∀ i : Fin (N₁ + N₂),
        Sum.elim (fun i ↦ (σ₁ i, τ₁ i)) (fun i ↦ (σ₂ i, τ₂ i)) (finSumFinEquiv.symm i) =
          (concatConfig σ₁ σ₂ i, concatConfig τ₁ τ₂ i) := fun i ↦ by
      simp_rw [concatConfig_apply]; rcases finSumFinEquiv.symm i with j | j <;> rfl
    simp_rw [h1] at h; exact h
  simp only [pottsOverlap_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hcard,
    Nat.cast_add]
  rcases Nat.eq_zero_or_pos N₁ with rfl | hN₁ <;> rcases Nat.eq_zero_or_pos N₂ with rfl | hN₂
  · simp
  · have h2 : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₂.ne'; simp [h2]
  · have h1 : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'; simp [h1]
  · have h1 : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
    have h2 : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₂.ne'
    have h12 : (N₁ : ℝ) + (N₂ : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2, h12]

private lemma frobSq_convex_combo {m n : Type*} [Fintype m] [Fintype n]
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (A B : Matrix m n ℝ) :
    frobSq (θ • A + (1 - θ) • B) ≤ θ * frobSq A + (1 - θ) * frobSq B := by
  simp only [frobSq_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hid : θ * A i j ^ 2 + (1 - θ) * B i j ^ 2 - (θ * A i j + (1 - θ) * B i j) ^ 2 =
      θ * (1 - θ) * (A i j - B i j) ^ 2 := by ring
  linarith [(by positivity : 0 ≤ θ * (1 - θ) * (A i j - B i j) ^ 2)]

private lemma frobSq_pottsOverlap_self_of_mem_constrained {N κ : ℕ}
    {d : Fin κ → ℝ} {σ : Fin N → Fin κ} (hσ : σ ∈ pottsConstrainedConfigs _ d 0) :
    frobSq (pottsOverlap σ σ) = ∑ a : Fin κ, d a ^ 2 := by
  rw [mem_pottsConstrainedConfigs_zero_iff] at hσ; rw [frobSq_def]
  have hentry : ∀ a b : Fin κ, pottsOverlap σ σ a b ^ 2 = if a = b then d a ^ 2 else 0 :=
    fun a b ↦ by
      split_ifs with hab
      · subst hab
        rw [show pottsOverlap σ σ a a = pottsColorProp σ a by
          simp [pottsOverlap_apply, pottsColorProp_def, Finset.sum_boole], hσ]
      · have hemp : (Finset.univ.filter fun i : Fin N ↦ σ i = a ∧ σ i = b) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun i _ ⟨ha, hb⟩ ↦ hab (ha.symm.trans hb)
        simp [pottsOverlap_apply, hemp]
  simp_rw [hentry, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma sum_pottsHamiltonian_weights {N κ : ℕ} (hN : 0 < N) (σ τ : Fin N → Fin κ) :
    ∑ p : Fin N × Fin N,
      ((Real.sqrt (N : ℝ))⁻¹ * (if σ p.1 = σ p.2 then (1 : ℝ) else 0)) *
        ((Real.sqrt (N : ℝ))⁻¹ * (if τ p.1 = τ p.2 then (1 : ℝ) else 0)) =
      (N : ℝ) * frobSq (pottsOverlap σ τ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq : (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ = (N : ℝ) * ((N : ℝ)⁻¹) ^ 2 := by
    rw [← mul_inv, Real.mul_self_sqrt hNpos.le]; field_simp [hNpos.ne']
  rw [Fintype.sum_prod_type]
  have hterm (i j : Fin N) :
      ((Real.sqrt (N : ℝ))⁻¹ * (if σ i = σ j then (1 : ℝ) else 0)) *
        ((Real.sqrt (N : ℝ))⁻¹ * (if τ i = τ j then (1 : ℝ) else 0)) =
      (N : ℝ) * ((N : ℝ)⁻¹) ^ 2 *
        ∑ a : Fin κ, ∑ b : Fin κ,
          (if σ i = a ∧ τ i = b then (1 : ℝ) else 0) *
            (if σ j = a ∧ τ j = b then (1 : ℝ) else 0) := by
    have h1 : (∑ a : Fin κ, ∑ b : Fin κ,
        (if σ i = a ∧ τ i = b then (1 : ℝ) else 0) *
          (if σ j = a ∧ τ j = b then (1 : ℝ) else 0)) =
        (if σ i = σ j then (1 : ℝ) else 0) * (if τ i = τ j then (1 : ℝ) else 0) := by
      rw [Finset.sum_eq_single (σ i) (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [Ne.symm ha]) (fun h ↦ absurd (Finset.mem_univ (σ i)) h)]
      rw [Finset.sum_eq_single (τ i) (fun b _ hb ↦ by simp [Ne.symm hb])
        (fun h ↦ absurd (Finset.mem_univ (τ i)) h)]
      by_cases hσ : σ i = σ j <;> by_cases hτ : τ i = τ j <;> simp [hσ, hτ, eq_comm]
    rw [h1, ← hsq]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hcomm :
      (∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin κ, ∑ b : Fin κ,
          (if σ i = a ∧ τ i = b then (1 : ℝ) else 0) *
            (if σ j = a ∧ τ j = b then (1 : ℝ) else 0)) =
        ∑ a : Fin κ, ∑ b : Fin κ, ∑ i : Fin N, ∑ j : Fin N,
          (if σ i = a ∧ τ i = b then (1 : ℝ) else 0) *
            (if σ j = a ∧ τ j = b then (1 : ℝ) else 0) := by
    let F : Fin N → Fin N → Fin κ → Fin κ → ℝ := fun i j a b ↦
      (if σ i = a ∧ τ i = b then (1 : ℝ) else 0) * (if σ j = a ∧ τ j = b then (1 : ℝ) else 0)
    calc ∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin κ, ∑ b : Fin κ, F i j a b
        = ∑ i : Fin N, ∑ a : Fin κ, ∑ b : Fin κ, ∑ j : Fin N, F i j a b := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm (f := fun j a ↦ ∑ b, F i j a b)]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ a : Fin κ, ∑ b : Fin κ, ∑ i : Fin N, ∑ j : Fin N, F i j a b := by
            rw [Finset.sum_comm (f := fun i a ↦ ∑ b, ∑ j, F i j a b)]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [hcomm, frobSq_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [pottsOverlap_apply, mul_pow, sq ((Finset.univ.filter _).card : ℝ),
    Finset.card_filter, Nat.cast_sum, Finset.sum_mul_sum, ← mul_assoc]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : σ i = a ∧ τ i = b <;> by_cases h2 : σ j = a ∧ τ j = b <;> simp [h1, h2]

private lemma integral_sumPi_add {α β : Type*} [Fintype α] [Fintype β]
    {f₁ : (α → ℝ) → ℝ} {f₂ : (β → ℝ) → ℝ}
    (hf₁ : Integrable f₁ (Measure.pi fun _ : α ↦ gaussianReal 0 1))
    (hf₂ : Integrable f₂ (Measure.pi fun _ : β ↦ gaussianReal 0 1)) :
    ∫ g : (α ⊕ β) → ℝ, (f₁ (fun i ↦ g (.inl i)) + f₂ (fun i ↦ g (.inr i)))
        ∂(Measure.pi fun _ : α ⊕ β ↦ gaussianReal 0 1) =
      (∫ g₁ : α → ℝ, f₁ g₁ ∂(Measure.pi fun _ : α ↦ gaussianReal 0 1)) +
        (∫ g₂ : β → ℝ, f₂ g₂ ∂(Measure.pi fun _ : β ↦ gaussianReal 0 1)) := by
  let μ₁ := Measure.pi fun _ : α ↦ gaussianReal 0 1
  let μ₂ := Measure.pi fun _ : β ↦ gaussianReal 0 1
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β ↦ ℝ)
  have hmp : MeasurePreserving e (Measure.pi fun _ : α ⊕ β ↦ gaussianReal 0 1) (μ₁.prod μ₂) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : α ⊕ β ↦ gaussianReal 0 1)
  have hf₁' : Integrable (fun g : (α ⊕ β) → ℝ ↦ f₁ (fun i ↦ g (.inl i)))
      (Measure.pi fun _ : α ⊕ β ↦ gaussianReal 0 1) :=
    hmp.integrable_comp_of_integrable (hf₁.comp_fst μ₂)
  have hf₂' : Integrable (fun g : (α ⊕ β) → ℝ ↦ f₂ (fun i ↦ g (.inr i)))
      (Measure.pi fun _ : α ⊕ β ↦ gaussianReal 0 1) :=
    hmp.integrable_comp_of_integrable (hf₂.comp_snd μ₁)
  have hm₁ : ∫ g : (α ⊕ β) → ℝ, f₁ (fun i ↦ g (.inl i))
        ∂(Measure.pi fun _ : α ⊕ β ↦ gaussianReal 0 1) = ∫ g₁ : α → ℝ, f₁ g₁ ∂μ₁ := by
    have hi := integral_map e.measurable.aemeasurable
      (hmp.map_eq.symm ▸ (hf₁.comp_fst μ₂).aestronglyMeasurable)
    have hid : ∫ x : α → ℝ, ∫ _y : β → ℝ, f₁ x ∂μ₂ ∂μ₁ = ∫ g₁ : α → ℝ, f₁ g₁ ∂μ₁ := by
      simp [integral_const, probReal_univ]
    rw [hmp.map_eq, integral_prod _ (hf₁.comp_fst μ₂)] at hi
    exact hi.symm.trans hid
  have hm₂ : ∫ g : (α ⊕ β) → ℝ, f₂ (fun i ↦ g (.inr i))
        ∂(Measure.pi fun _ : α ⊕ β ↦ gaussianReal 0 1) = ∫ g₂ : β → ℝ, f₂ g₂ ∂μ₂ := by
    have hi := integral_map e.measurable.aemeasurable
      (hmp.map_eq.symm ▸ (hf₂.comp_snd μ₁).aestronglyMeasurable)
    have hid : ∫ y : β → ℝ, ∫ _x : α → ℝ, f₂ y ∂μ₁ ∂μ₂ = ∫ g₂ : β → ℝ, f₂ g₂ ∂μ₂ := by
      simp [integral_const, probReal_univ]
    rw [hmp.map_eq, integral_prod_symm _ (hf₂.comp_snd μ₁)] at hi
    exact hi.symm.trans hid
  rw [integral_add hf₁' hf₂', hm₁, hm₂]

private lemma pottsConstrainedFreeEnergy_zero_congr {N M κ : ℕ} (h : N = M) (d : Fin κ →
    ℝ) (β : ℝ) :
    pottsConstrainedFreeEnergy N β d 0 = pottsConstrainedFreeEnergy M β d 0 := by
  subst h; rfl

private lemma pottsOverlap_concat_cov_le {N₁ N₂ κ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (σ₁ τ₁ : Fin N₁ → Fin κ) (σ₂ τ₂ : Fin N₂ → Fin κ) :
    ((N₁ + N₂ : ℕ) : ℝ) * frobSq (pottsOverlap (concatConfig σ₁ σ₂) (concatConfig τ₁ τ₂)) ≤
      (N₁ : ℝ) * frobSq (pottsOverlap σ₁ τ₁) + (N₂ : ℝ) * frobSq (pottsOverlap σ₂ τ₂) := by
  have hN12_pos : 0 < (N₁ : ℝ) + (N₂ : ℝ) := by positivity
  have hθ0 : 0 ≤ (N₁ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ)) := by positivity
  have hθ1 : (N₁ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ)) ≤ 1 := (div_le_one hN12_pos).mpr (by linarith)
  have h1θ : 1 - (N₁ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ)) = (N₂ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ)) := by
    field_simp [hN12_pos.ne']; ring
  have hconv := frobSq_convex_combo hθ0 hθ1 (pottsOverlap σ₁ τ₁) (pottsOverlap σ₂ τ₂)
  rw [h1θ, ← pottsOverlap_concatConfig] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hN12_pos.le
  rw [Nat.cast_add]; refine hmul.trans_eq ?_; field_simp [hN12_pos.ne']

private lemma pottsConstrainedFreeEnergy_zero_superadditive {κ q : ℕ} (hq : 0 < q)
    (d : Fin κ → ℕ) (hd : ∑ a, d a = q) (β : ℝ) {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    let d' : Fin κ → ℝ := fun a ↦ (d a : ℝ) / (q : ℝ)
    ((m₁ * q : ℕ) : ℝ) * pottsConstrainedFreeEnergy (m₁ * q) β d' 0 +
      ((m₂ * q : ℕ) : ℝ) * pottsConstrainedFreeEnergy (m₂ * q) β d' 0 ≤
      (((m₁ + m₂) * q : ℕ) : ℝ) * pottsConstrainedFreeEnergy ((m₁ + m₂) * q) β d' 0 := by
  classical
  intro d'
  let N₁ := m₁ * q; let N₂ := m₂ * q
  have hN₁ : 0 < N₁ := Nat.mul_pos hm₁ hq
  have hN₂ : 0 < N₂ := Nat.mul_pos hm₂ hq
  have hNadd : N₁ + N₂ = (m₁ + m₂) * q := (Nat.add_mul m₁ m₂ q).symm
  let S₁ := pottsConstrainedConfigs N₁ d' 0
  let S₂ := pottsConstrainedConfigs N₂ d' 0
  obtain ⟨σ₁₀, hσ₁₀⟩ := nonempty_pottsConstrainedConfigs_zero_mul m₁ hm₁ hq d hd
  obtain ⟨σ₂₀, hσ₂₀⟩ := nonempty_pottsConstrainedConfigs_zero_mul m₂ hm₂ hq d hd
  let S := { p : (Fin N₁ → Fin κ) × (Fin N₂ → Fin κ) // p ∈ S₁ ×ˢ S₂ }
  have : Nonempty S := ⟨⟨(σ₁₀, σ₂₀), Finset.mem_product.mpr ⟨hσ₁₀, hσ₂₀⟩⟩⟩
  let I₁ := Fin N₁ × Fin N₁; let I₂ := Fin N₂ × Fin N₂
  let P₁ : Measure ((Fin (N₁ + N₂) × Fin (N₁ + N₂)) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let P₂ : Measure ((I₁ ⊕ I₂) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let M₁ : S → (Fin (N₁ + N₂) × Fin (N₁ + N₂)) → ℝ := fun s p ↦
    β * ((Real.sqrt ((N₁ + N₂ : ℕ) : ℝ))⁻¹ *
      (if concatConfig s.1.1 s.1.2 p.1 = concatConfig s.1.1 s.1.2 p.2 then 1 else 0))
  let M₂ : S → (I₁ ⊕ I₂) → ℝ := fun s k ↦ match k with
    | Sum.inl p => β * ((Real.sqrt (N₁ : ℝ))⁻¹ * (if s.1.1 p.1 = s.1.1 p.2 then 1 else 0))
    | Sum.inr p => β * ((Real.sqrt (N₂ : ℝ))⁻¹ * (if s.1.2 p.1 = s.1.2 p.2 then 1 else 0))
  let X : (Fin (N₁ + N₂) × Fin (N₁ + N₂) → ℝ) → S → ℝ := fun g s ↦ ∑ p, M₁ s p * g p
  let Y : ((I₁ ⊕ I₂) → ℝ) → S → ℝ := fun g s ↦ ∑ k, M₂ s k * g k
  have hcovX (s t : S) : cov[fun g ↦ X g s, fun g ↦ X g t; P₁] = β ^ 2 * ((N₁ + N₂ : ℕ) : ℝ) *
      frobSq (pottsOverlap (concatConfig s.1.1 s.1.2) (concatConfig t.1.1 t.1.2)) := by
    rw [cov_matMul M₁ s t]
    have h1 : (∑ p : Fin (N₁ + N₂) × Fin (N₁ + N₂), M₁ s p * M₁ t p) =
        β ^ 2 * ∑ p : Fin (N₁ + N₂) × Fin (N₁ + N₂),
          ((Real.sqrt ((N₁ + N₂ : ℕ) : ℝ))⁻¹ *
            (if concatConfig s.1.1 s.1.2 p.1 = concatConfig s.1.1 s.1.2 p.2 then 1 else 0)) *
          ((Real.sqrt ((N₁ + N₂ : ℕ) : ℝ))⁻¹ *
            (if concatConfig t.1.1 t.1.2 p.1 = concatConfig t.1.1 t.1.2 p.2 then 1 else 0)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [M₁]; ring
    rw [h1, sum_pottsHamiltonian_weights (Nat.add_pos_left hN₁ N₂), mul_assoc]
  have hcovY (s t : S) : cov[fun g ↦ Y g s, fun g ↦ Y g t; P₂] = β ^ 2 *
      ((N₁ : ℝ) * frobSq (pottsOverlap s.1.1 t.1.1) +
        (N₂ : ℝ) * frobSq (pottsOverlap s.1.2 t.1.2)) := by
    rw [cov_matMul M₂ s t, Fintype.sum_sum_type, ← sum_pottsHamiltonian_weights hN₁ s.1.1 t.1.1,
      ← sum_pottsHamiltonian_weights hN₂ s.1.2 t.1.2, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [M₂]; ring
  have hcov_le (s t : S) :
      cov[fun g ↦ X g s, fun g ↦ X g t; P₁] ≤ cov[fun g ↦ Y g s, fun g ↦ Y g t; P₂] := by
    rw [hcovX, hcovY, mul_assoc]
    exact mul_le_mul_of_nonneg_left (pottsOverlap_concat_cov_le hN₁ hN₂ s.1.1 t.1.1 s.1.2 t.1.2)
      (sq_nonneg β)
  have hdiag (s : S) :
      cov[fun g ↦ X g s, fun g ↦ X g s; P₁] = cov[fun g ↦ Y g s, fun g ↦ Y g s; P₂] := by
    rw [hcovX, hcovY]
    have hs12 := Finset.mem_product.mp s.2
    have hmem12 := mem_pottsConstrainedConfigs_zero_concatConfig hN₁ hN₂ hs12.1 hs12.2
    rw [frobSq_pottsOverlap_self_of_mem_constrained hs12.1,
      frobSq_pottsOverlap_self_of_mem_constrained hs12.2,
      frobSq_pottsOverlap_self_of_mem_constrained hmem12, Nat.cast_add]; ring
  have hcomp := integral_logSumExp_le_of_cov_le_of_diag_eq (fun _ : S ↦ (0 : ℝ))
    (hasGaussianLaw_matMul M₁) (integral_matMul M₁)
    (hasGaussianLaw_matMul M₂) (integral_matMul M₂) hdiag hcov_le
  simp only [zero_add] at hcomp
  let μ₁ : Measure (I₁ → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let μ₂ : Measure (I₂ → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hLHS : (∫ g, Real.log (∑ s : S, Real.exp (Y g s)) ∂P₂) =
      ((m₁ * q : ℕ) : ℝ) * pottsConstrainedFreeEnergy (m₁ * q) β d' 0 +
        ((m₂ * q : ℕ) : ℝ) * pottsConstrainedFreeEnergy (m₂ * q) β d' 0 := by
    have hsplit_Y : ∀ g : (I₁ ⊕ I₂) → ℝ, Real.log (∑ s : S, Real.exp (Y g s)) =
        Real.log (pottsPartitionOn S₁ pottsHamiltonian β (fun i ↦ g (.inl i))) +
          Real.log (pottsPartitionOn S₂ pottsHamiltonian β (fun i ↦ g (.inr i))) := fun g ↦ by
      have hprod : (∑ s : S, Real.exp (Y g s)) =
          pottsPartitionOn S₁ pottsHamiltonian β (fun i ↦ g (.inl i)) *
            pottsPartitionOn S₂ pottsHamiltonian β (fun i ↦ g (.inr i)) := by
        have hY_eq : ∀ s : S, Real.exp (Y g s) =
            Real.exp (β * pottsHamiltonian (fun i ↦ g (.inl i)) s.1.1) *
              Real.exp (β * pottsHamiltonian (fun i ↦ g (.inr i)) s.1.2) := fun s ↦ by
          rw [← Real.exp_add]; congr 1
          simp only [Y, Fintype.sum_sum_type, M₂, pottsHamiltonian_eq_linearField, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun p _ ↦ by ring
        simp_rw [hY_eq]
        rw [Finset.sum_coe_sort (S₁ ×ˢ S₂) (fun p : (Fin N₁ → Fin κ) × (Fin N₂ → Fin κ) ↦
          Real.exp (β * pottsHamiltonian (fun i ↦ g (.inl i)) p.1) *
            Real.exp (β * pottsHamiltonian (fun i ↦ g (.inr i)) p.2)),
          Finset.sum_product, pottsPartitionOn_def, pottsPartitionOn_def, Finset.sum_mul]
        dsimp only; exact Finset.sum_congr rfl fun σ₁ _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hprod, Real.log_mul (pottsPartitionOn_pos ⟨σ₁₀, hσ₁₀⟩ _ _ _).ne'
        (pottsPartitionOn_pos ⟨σ₂₀, hσ₂₀⟩ _ _ _).ne']
    simp_rw [hsplit_Y]
    have hi₁ : Integrable (fun g₁ : I₁ → ℝ ↦
        Real.log (pottsPartitionOn S₁ pottsHamiltonian β g₁)) μ₁ := by
      simpa only [skCouplingMeasure_def] using
        integrable_log_pottsPartitionOn S₁ pottsHamiltonian _ pottsHamiltonian_eq_linearField β
    have hi₂ : Integrable (fun g₂ : I₂ → ℝ ↦
        Real.log (pottsPartitionOn S₂ pottsHamiltonian β g₂)) μ₂ := by
      simpa only [skCouplingMeasure_def] using
        integrable_log_pottsPartitionOn S₂ pottsHamiltonian _ pottsHamiltonian_eq_linearField β
    rw [integral_sumPi_add hi₁ hi₂, pottsConstrainedFreeEnergy_zero_eq_pottsFreeEnergyOn,
      pottsConstrainedFreeEnergy_zero_eq_pottsFreeEnergyOn,
      pottsFreeEnergyOn_def, pottsFreeEnergyOn_def]
    simp only [skCouplingMeasure_def]
    have hN10 : ((m₁ * q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
    have hN20 : ((m₂ * q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₂.ne'
    dsimp only [N₁, N₂, S₁, S₂, μ₁, μ₂, I₁, I₂]; field_simp [hN10, hN20]
  have hRHS : (∫ g, Real.log (∑ s : S, Real.exp (X g s)) ∂P₁) ≤
      (((m₁ + m₂) * q : ℕ) : ℝ) * pottsConstrainedFreeEnergy ((m₁ + m₂) * q) β d' 0 := by
    let S₁₂ := pottsConstrainedConfigs (N₁ + N₂) d' 0
    let φ : S → (Fin (N₁ + N₂) → Fin κ) := fun s ↦ concatConfig s.1.1 s.1.2
    have hφ_inj : Function.Injective φ := fun s t h ↦ Subtype.ext (concatConfig_injective h)
    have hφ_mem : ∀ s : S, φ s ∈ S₁₂ := fun s ↦
      mem_pottsConstrainedConfigs_zero_concatConfig hN₁ hN₂
        (Finset.mem_product.mp s.2).1 (Finset.mem_product.mp s.2).2
    have hpt : ∀ g : (Fin (N₁ + N₂) × Fin (N₁ + N₂) → ℝ),
        Real.log (∑ s : S, Real.exp (X g s)) ≤
          Real.log (pottsPartitionOn S₁₂ pottsHamiltonian β g) := fun g ↦ by
      refine Real.log_le_log (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty) ?_
      have hX_eq : ∀ s : S, Real.exp (X g s) = Real.exp (β * pottsHamiltonian g (φ s)) :=
        fun s ↦ by
          congr 1; simp only [X, M₁, φ, pottsHamiltonian_eq_linearField, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
      simp_rw [hX_eq]
      rw [← Finset.sum_image (f := fun σ ↦ Real.exp (β * pottsHamiltonian g σ))
        (fun s _ t _ h ↦ hφ_inj h), pottsPartitionOn_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr fun s _ ↦ hφ_mem s) fun _ _ _ ↦ (Real.exp_pos _).le
    have hint_X : Integrable (fun g ↦ Real.log (∑ s : S, Real.exp (X g s))) P₁ := by
      have hsub : (fun g ↦ Real.log (∑ s : S, Real.exp (X g s))) =
          fun g ↦ Real.log (pottsPartitionOn (Finset.univ.image φ)
            (fun g σ ↦ ∑ p, g p * (β * ((Real.sqrt ((N₁ + N₂ : ℕ) : ℝ))⁻¹ *
              (if σ p.1 = σ p.2 then 1 else 0)))) 1 g) := by
        ext g; congr 1
        rw [pottsPartitionOn_def, Finset.sum_image (fun s _ t _ h ↦ hφ_inj h)]
        exact Finset.sum_congr rfl fun s _ ↦ by dsimp only [φ]; simp only [one_mul, X, M₁, mul_comm]
      rw [hsub]; simpa only [skCouplingMeasure_def] using
        integrable_log_pottsPartitionOn (Finset.univ.image φ) _ _ (fun _ _ ↦ rfl) 1
    have hint_S₁₂ :
        Integrable (fun g ↦ Real.log (pottsPartitionOn S₁₂ pottsHamiltonian β g)) P₁ := by
      simpa only [skCouplingMeasure_def] using
        integrable_log_pottsPartitionOn S₁₂ pottsHamiltonian _ pottsHamiltonian_eq_linearField β
    have hfree_eq : (((m₁ + m₂) * q : ℕ) : ℝ) * pottsConstrainedFreeEnergy ((m₁ + m₂) * q) β d' 0 =
        ∫ g, Real.log (pottsPartitionOn S₁₂ pottsHamiltonian β g) ∂P₁ := by
      rw [← pottsConstrainedFreeEnergy_zero_congr hNadd d' β,
        pottsConstrainedFreeEnergy_zero_eq_pottsFreeEnergyOn,
        pottsFreeEnergyOn_def]
      simp only [skCouplingMeasure_def]
      have hN12_ne : ((N₁ + N₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.add_pos_left hN₁ N₂).ne'
      dsimp only [S₁₂, P₁]; rw [← hNadd, ← mul_assoc, mul_inv_cancel₀ hN12_ne, one_mul]
    exact (integral_mono hint_X hint_S₁₂ hpt).trans_eq hfree_eq.symm
  change (∫ g, Real.log (∑ s : S, Real.exp (Y g s)) ∂P₂) ≤
    ∫ g, Real.log (∑ s : S, Real.exp (X g s)) ∂P₁ at hcomp
  linarith

private lemma constrainedSubadditive_aux {κ q : ℕ} (hq : 0 < q) (d : Fin κ → ℕ)
    (hd : ∑ a, d a = q) (β : ℝ) :
    let d' : Fin κ → ℝ := fun a ↦ (d a : ℝ) / (q : ℝ)
    let u : ℕ → ℝ := fun m ↦ -(((m * q : ℕ) : ℝ) * pottsConstrainedFreeEnergy (m * q) β d' 0)
    Subadditive u ∧ BddBelow (Set.range fun m : ℕ ↦ u m / (m : ℝ)) := by
  intro d' u
  have hu_sub : Subadditive u := fun m₁ m₂ ↦ by
    rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁; · simp [u]
    rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂; · simp [u]
    have hsup := pottsConstrainedFreeEnergy_zero_superadditive hq d hd β hm₁ hm₂
    dsimp only [u, d']; linarith
  have hbdd : BddBelow (Set.range fun m : ℕ ↦ u m / (m : ℝ)) := by
    refine ⟨min 0 (-(q : ℝ) * (Real.log κ + β ^ 2 / 2)), ?_⟩
    rintro _ ⟨m, rfl⟩; dsimp only
    rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [u]
    have hle := pottsFreeEnergyOn_le (Nat.mul_pos hm hq)
      (nonempty_pottsConstrainedConfigs_zero_mul m hm hq d hd) β
    rw [← pottsConstrainedFreeEnergy_zero_eq_pottsFreeEnergyOn] at hle
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have heq : u m / (m : ℝ) = -(q : ℝ) * pottsConstrainedFreeEnergy (m * q) β d' 0 := by
      dsimp only [u]; push_cast; field_simp [hm0]
    rw [heq]; refine (min_le_right _ _).trans ?_
    have hqnn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith
  exact ⟨hu_sub, hbdd⟩

/-- Existence of the thermodynamic limit of quenched free energy along multiples of `q` for any
rational magnetization profile `a ↦ d a / q` with `∑ a, d a = q`. -/
theorem exists_limit_pottsConstrainedFreeEnergy_zero {κ q : ℕ} (hq : 0 < q)
    (d : Fin κ → ℕ) (hd : ∑ a, d a = q) (β : ℝ) :
    ∃ L : ℝ, Filter.Tendsto
      (fun m : ℕ ↦ pottsConstrainedFreeEnergy (m * q) β (fun a ↦ (d a : ℝ) / (q : ℝ)) 0)
      Filter.atTop (nhds L) := by
  obtain ⟨hu_sub, hbdd⟩ := constrainedSubadditive_aux hq d hd β
  have htend := hu_sub.tendsto_lim hbdd
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  refine ⟨-(q : ℝ)⁻¹ * hu_sub.lim, (htend.const_mul (-(q : ℝ)⁻¹)).congr'
    ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)⟩
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hm0, hq0]

/-- Superadditivity lower bound: for any rational profile `a ↦ d a / q` (`∑ a, d a = q`, `0 < q`),
the single-block constrained free energy `pottsConstrainedFreeEnergy q β (d / q) 0` is at most
its `m → ∞` thermodynamic limit `L`. -/
theorem pottsConstrainedFreeEnergy_zero_le_limit {κ q : ℕ} (hq : 0 < q)
    (d : Fin κ → ℕ) (hd : ∑ a, d a = q) {β L : ℝ}
    (hL : Filter.Tendsto
      (fun m : ℕ ↦ pottsConstrainedFreeEnergy (m * q) β (fun a ↦ (d a : ℝ) / (q : ℝ)) 0)
      Filter.atTop (nhds L)) :
    pottsConstrainedFreeEnergy q β (fun a ↦ (d a : ℝ) / (q : ℝ)) 0 ≤ L := by
  obtain ⟨hu_sub, hbdd⟩ := constrainedSubadditive_aux hq d hd β
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have htend : Filter.Tendsto
      (fun m : ℕ ↦ pottsConstrainedFreeEnergy (m * q) β (fun a ↦ (d a : ℝ) / (q : ℝ)) 0)
      Filter.atTop (nhds (-(q : ℝ)⁻¹ * hu_sub.lim)) := by
    refine ((hu_sub.tendsto_lim hbdd).const_mul (-(q : ℝ)⁻¹)).congr'
      ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hm0, hq0]
  have hLeq : L = -(q : ℝ)⁻¹ * hu_sub.lim := tendsto_nhds_unique hL htend
  have h1 := hu_sub.lim_le_div hbdd one_ne_zero
  simp only [Nat.cast_one, one_mul, div_one] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg q))
  have hid : (q : ℝ)⁻¹ * (-((q : ℝ) * pottsConstrainedFreeEnergy q β (fun a ↦ (d a : ℝ) / q) 0)) =
      -pottsConstrainedFreeEnergy q β (fun a ↦ (d a : ℝ) / q) 0 := by field_simp [hq0]
  linarith [hLeq, hmul, hid]

/-- Existence of the thermodynamic limit of balanced-sector quenched free energy along multiples
of `κ`. -/
theorem exists_limit_balancedPottsFreeEnergy {κ : ℕ} (hκ : 0 < κ) (β : ℝ) :
    ∃ L : ℝ, Filter.Tendsto (fun m : ℕ ↦ balancedPottsFreeEnergy (m * κ) κ β)
      Filter.atTop (nhds L) := by
  obtain ⟨L, hL⟩ := exists_limit_pottsConstrainedFreeEnergy_zero hκ (fun _ : Fin κ ↦ 1) (by simp) β
  refine ⟨L, hL.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hκ_ne : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hκ.ne'
  have hset : pottsConstrainedConfigs (m * κ) (fun _ : Fin κ ↦ ((1 : ℕ) : ℝ) / (κ : ℝ)) 0 =
      pottsBalancedConfigs (m * κ) κ := by
    ext σ; rw [mem_pottsConstrainedConfigs_zero_iff, mem_pottsBalancedConfigs_iff]
    refine ⟨fun h a ↦ ?_, fun h ↦ funext fun a ↦ ?_⟩
    · have ha := congr_fun h a; rw [pottsColorProp_def, Finset.sum_boole] at ha
      have hcard_real : ((Finset.univ.filter fun i : Fin (m * κ) ↦ σ i = a).card : ℝ) = m := by
        push_cast at ha; field_simp [hm_ne, hκ_ne] at ha; linarith
      rw [show (Finset.univ.filter fun i : Fin (m * κ) ↦ σ i = a).card = m from
        by exact_mod_cast hcard_real]
    · rw [pottsColorProp_def, Finset.sum_boole, Nat.mul_right_cancel hκ (h a)]
      push_cast; field_simp [hm_ne, hκ_ne]
  dsimp only; rw [pottsConstrainedFreeEnergy_zero_eq_pottsFreeEnergyOn, balancedPottsFreeEnergy_def,
    hset]

end ConstrainedLimit

/-! ### Unconstrained Thermodynamic Limit -/

section UnconstrainedLimit

private lemma frobSq_pottsOverlap_le_one {N κ : ℕ} (hN : 0 < N)
    (σ τ : Fin N → Fin κ) : frobSq (pottsOverlap σ τ) ≤ 1 := by
  rw [frobSq_def]
  have hle : ∑ a : Fin κ, ∑ b : Fin κ, pottsOverlap σ τ a b ^ 2 ≤
      ∑ a : Fin κ, ∑ b : Fin κ, pottsOverlap σ τ a b := by
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    have h0 : 0 ≤ pottsOverlap σ τ a b := pottsOverlap_nonneg σ τ a b
    have h1 : pottsOverlap σ τ a b ≤ 1 := by
      rw [← sum_sum_pottsOverlap hN σ τ]
      exact (Finset.single_le_sum (fun b' _ ↦ pottsOverlap_nonneg σ τ a b')
        (Finset.mem_univ b)).trans (Finset.single_le_sum
          (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ pottsOverlap_nonneg σ τ a' b')
          (Finset.mem_univ a))
    nlinarith
  exact hle.trans_eq (sum_sum_pottsOverlap hN σ τ)

private lemma mul_pottsFreeEnergyOn_le_add_mul_pottsFreeEnergy {N₁ N₂ κ : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) {S : Finset (Fin N₁ → Fin κ)} (hs : S.Nonempty) (β : ℝ) :
    (N₁ : ℝ) * pottsFreeEnergyOn S pottsHamiltonian β ≤
      ((N₁ + N₂ : ℕ) : ℝ) * pottsFreeEnergy (N₁ + N₂) κ β + β ^ 2 * (N₂ : ℝ) := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := hs
  have hκ : 0 < κ := (σ₀ ⟨0, hN₁⟩).pos
  let N := N₁ + N₂
  have hN : 0 < N := Nat.add_pos_left hN₁ N₂
  let τ₀ : Fin N₂ → Fin κ := fun _ ↦ ⟨0, hκ⟩
  let φ : (Fin N₁ → Fin κ) → (Fin N → Fin κ) := fun σ ↦ concatConfig σ τ₀
  have hφ_inj : Function.Injective φ := fun σ τ h ↦ by
    ext i; simpa [φ, concatConfig_apply] using
      congr_arg Fin.val (congr_fun h (finSumFinEquiv (Sum.inl i)))
  let v : (Fin N₁ → Fin κ) → ℝ := fun σ ↦
    β ^ 2 * ((N₁ : ℝ) * frobSq (pottsOverlap σ σ) + (N₂ : ℝ) * frobSq (pottsOverlap τ₀ τ₀) -
      (N : ℝ) * frobSq (pottsOverlap (φ σ) (φ σ)))
  have hN12_pos : 0 < (N₁ : ℝ) + (N₂ : ℝ) := by positivity
  have hv_nn : ∀ σ : Fin N₁ → Fin κ, 0 ≤ v σ := fun σ ↦
    mul_nonneg (sq_nonneg β) (sub_nonneg.mpr (pottsOverlap_concat_cov_le hN₁ hN₂ σ σ τ₀ τ₀))
  have hv_le : ∀ σ : Fin N₁ → Fin κ, v σ ≤ 2 * β ^ 2 * (N₂ : ℝ) := fun σ ↦ by
    have hlow : (N₁ : ℝ) ^ 2 / ((N₁ : ℝ) + (N₂ : ℝ)) * frobSq (pottsOverlap σ σ) ≤
        (N : ℝ) * frobSq (pottsOverlap (φ σ) (φ σ)) := by
      have hsq_le : ((N₁ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ))) ^ 2 * frobSq (pottsOverlap σ σ) ≤
          frobSq (pottsOverlap (φ σ) (φ σ)) := by
        rw [show φ σ = concatConfig σ τ₀ from rfl, pottsOverlap_concatConfig, frobSq_def,
          frobSq_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ ↦ ?_
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hA := pottsOverlap_nonneg σ σ a b
        have hB : 0 ≤ (N₂ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ)) * pottsOverlap τ₀ τ₀ a b := by
          have := pottsOverlap_nonneg τ₀ τ₀ a b; positivity
        exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hB) 2).trans_eq' (by ring)
      have hmul := mul_le_mul_of_nonneg_left hsq_le hN12_pos.le
      refine le_trans ?_ (hmul.trans_eq (by simp [N, Nat.cast_add]))
      field_simp [hN12_pos.ne']; rfl
    have h1 : frobSq (pottsOverlap σ σ) ≤ 1 := frobSq_pottsOverlap_le_one hN₁ σ σ
    have h2 : frobSq (pottsOverlap τ₀ τ₀) ≤ 1 := frobSq_pottsOverlap_le_one hN₂ τ₀ τ₀
    have hsub_le : (N₁ : ℝ) - (N₁ : ℝ) ^ 2 / ((N₁ : ℝ) + (N₂ : ℝ)) ≤ (N₂ : ℝ) := by
      rw [show (N₁ : ℝ) - (N₁ : ℝ) ^ 2 / ((N₁ : ℝ) + (N₂ : ℝ)) =
        (N₁ : ℝ) * (N₂ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ)) by field_simp [hN12_pos.ne']; ring,
        div_le_iff₀ hN12_pos]; nlinarith
    have hdiff_nn : 0 ≤ (N₁ : ℝ) - (N₁ : ℝ) ^ 2 / ((N₁ : ℝ) + (N₂ : ℝ)) := by
      rw [sub_nonneg, div_le_iff₀ hN12_pos]; nlinarith
    have hA_nn : 0 ≤ frobSq (pottsOverlap σ σ) := frobSq_nonneg _
    have hcore : (N₁ : ℝ) * frobSq (pottsOverlap σ σ) + (N₂ : ℝ) * frobSq (pottsOverlap τ₀ τ₀) -
        (N : ℝ) * frobSq (pottsOverlap (φ σ) (φ σ)) ≤ 2 * (N₂ : ℝ) := by nlinarith
    dsimp only [v]; nlinarith [sq_nonneg β]
  let Ssub := {σ : Fin N₁ → Fin κ // σ ∈ S}
  have : Nonempty Ssub := ⟨⟨σ₀, hσ₀⟩⟩
  let I₁ := Fin N × Fin N; let I₂ := Fin N₁ × Fin N₁; let I₃ := Fin N₂ × Fin N₂
  let P₁ : Measure ((I₁ ⊕ Ssub) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let P₂ : Measure ((I₂ ⊕ I₃) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let M₁ : Ssub → (I₁ ⊕ Ssub) → ℝ := fun s k ↦ match k with
    | Sum.inl p => β * ((Real.sqrt (N : ℝ))⁻¹ * (if φ s.1 p.1 = φ s.1 p.2 then 1 else 0))
    | Sum.inr t => if s = t then Real.sqrt (v s.1) else 0
  let M₂ : Ssub → (I₂ ⊕ I₃) → ℝ := fun s k ↦ match k with
    | Sum.inl p => β * ((Real.sqrt (N₁ : ℝ))⁻¹ * (if s.1 p.1 = s.1 p.2 then 1 else 0))
    | Sum.inr q => β * ((Real.sqrt (N₂ : ℝ))⁻¹ * (if τ₀ q.1 = τ₀ q.2 then 1 else 0))
  let X : ((I₁ ⊕ Ssub) → ℝ) → Ssub → ℝ := fun g s ↦ ∑ k, M₁ s k * g k
  let Y : ((I₂ ⊕ I₃) → ℝ) → Ssub → ℝ := fun g s ↦ ∑ k, M₂ s k * g k
  have hcovX (s t : Ssub) : cov[fun g ↦ X g s, fun g ↦ X g t; P₁] =
      β ^ 2 * (N : ℝ) * frobSq (pottsOverlap (φ s.1) (φ t.1)) + (if s = t then v s.1 else 0) := by
    rw [cov_matMul M₁ s t, Fintype.sum_sum_type]
    have h1 : (∑ p : I₁, M₁ s (.inl p) * M₁ t (.inl p)) =
        β ^ 2 * (N : ℝ) * frobSq (pottsOverlap (φ s.1) (φ t.1)) := by
      have hmul : (∑ p : I₁, M₁ s (.inl p) * M₁ t (.inl p)) = β ^ 2 * ∑ p : I₁,
          ((Real.sqrt (N : ℝ))⁻¹ * (if φ s.1 p.1 = φ s.1 p.2 then 1 else 0)) *
          ((Real.sqrt (N : ℝ))⁻¹ * (if φ t.1 p.1 = φ t.1 p.2 then 1 else 0)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [M₁]; ring
      rw [hmul, sum_pottsHamiltonian_weights hN (φ s.1) (φ t.1), mul_assoc]
    have h2 : (∑ u : Ssub, M₁ s (.inr u) * M₁ t (.inr u)) = if s = t then v s.1 else 0 := by
      dsimp only [M₁]
      by_cases hst : s = t
      · subst hst
        rw [Finset.sum_eq_single s (fun u _ hus ↦ by simp [Ne.symm hus])
          (fun hm ↦ absurd (Finset.mem_univ s) hm)]
        simp [Real.mul_self_sqrt (hv_nn s.1)]
      · simp only [hst, ↓reduceIte]
        exact Finset.sum_eq_zero fun u _ ↦ by
          by_cases h1 : s = u
          · have h2 : t ≠ u := fun htu ↦ hst (h1.trans htu.symm); simp [h1, h2]
          · simp [h1]
    rw [h1, h2]
  have hcovY (s t : Ssub) : cov[fun g ↦ Y g s, fun g ↦ Y g t; P₂] = β ^ 2 *
      ((N₁ : ℝ) * frobSq (pottsOverlap s.1 t.1) + (N₂ : ℝ) * frobSq (pottsOverlap τ₀ τ₀)) := by
    rw [cov_matMul M₂ s t, Fintype.sum_sum_type, ← sum_pottsHamiltonian_weights hN₁ s.1 t.1,
      ← sum_pottsHamiltonian_weights hN₂ τ₀ τ₀, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [M₂]; ring
  have hcov_le (s t : Ssub) :
      cov[fun g ↦ X g s, fun g ↦ X g t; P₁] ≤ cov[fun g ↦ Y g s, fun g ↦ Y g t; P₂] := by
    rw [hcovX, hcovY]
    by_cases hst : s = t
    · subst hst; simp only [↓reduceIte, v]; ring_nf; exact le_rfl
    · simp only [hst, ↓reduceIte, add_zero, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (pottsOverlap_concat_cov_le hN₁ hN₂ s.1 t.1 τ₀ τ₀) (sq_nonneg β)
  have hdiag (s : Ssub) :
      cov[fun g ↦ X g s, fun g ↦ X g s; P₁] = cov[fun g ↦ Y g s, fun g ↦ Y g s; P₂] := by
    rw [hcovX, hcovY]; simp only [↓reduceIte, v]; ring
  have hcomp := integral_logSumExp_le_of_cov_le_of_diag_eq (fun _ : Ssub ↦ (0 : ℝ))
    (hasGaussianLaw_matMul M₁) (integral_matMul M₁)
    (hasGaussianLaw_matMul M₂) (integral_matMul M₂) hdiag hcov_le
  simp only [zero_add] at hcomp
  let μ₁ : Measure (I₁ → ℝ) := Measure.pi fun _ : I₁ ↦ gaussianReal 0 1
  let μS : Measure (Ssub → ℝ) := Measure.pi fun _ : Ssub ↦ gaussianReal 0 1
  let e₁ := MeasurableEquiv.sumPiEquivProdPi (fun _ : I₁ ⊕ Ssub ↦ ℝ)
  have hmp₁ : MeasurePreserving e₁ P₁ (μ₁.prod μS) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : I₁ ⊕ Ssub ↦ gaussianReal 0 1)
  have hX_split : ∀ (g : I₁ → ℝ) (ξ : Ssub → ℝ) (s : Ssub),
      X (e₁.symm (g, ξ)) s = β * pottsHamiltonian g (φ s.1) + Real.sqrt (v s.1) * ξ s := by
    intro g ξ s; simp only [X, Fintype.sum_sum_type, M₁]
    have hA : (∑ p : I₁,
        β * ((Real.sqrt (N : ℝ))⁻¹ * (if φ s.1 p.1 = φ s.1 p.2 then 1 else 0)) *
          (e₁.symm (g, ξ)) (.inl p)) = β * pottsHamiltonian g (φ s.1) := by
      rw [pottsHamiltonian_eq_linearField, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        have hev : (e₁.symm (g, ξ)) (.inl p) = g p := rfl; rw [hev]; ring
    have hB : (∑ t : Ssub, (if s = t then Real.sqrt (v s.1) else 0) * (e₁.symm (g, ξ)) (.inr t)) =
        Real.sqrt (v s.1) * ξ s := by
      rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [Ne.symm hts])
        (fun hm ↦ absurd (Finset.mem_univ s) hm)]
      have hev : (e₁.symm (g, ξ)) (.inr s) = ξ s := rfl; simp [hev]
    rw [hA, hB]
  have hRHS : (∫ g, Real.log (∑ s : Ssub, Real.exp (X g s)) ∂P₁) ≤
      ((N₁ + N₂ : ℕ) : ℝ) * pottsFreeEnergy (N₁ + N₂) κ β + β ^ 2 * (N₂ : ℝ) := by
    have hint_P1 : Integrable (fun g ↦ Real.log (∑ s : Ssub, Real.exp (X g s))) P₁ := by
      simpa only [zero_add] using integrable_logSumExp_of_affine (fun _ : Ssub ↦ (0 : ℝ))
        (fun s (g : (I₁ ⊕ Ssub) → ℝ) ↦ X g s)
        (fun s ↦ Finset.measurable_fun_sum Finset.univ fun k _ ↦
          measurable_const.mul (measurable_pi_apply k))
        (fun s ↦ integrable_finsetSum Finset.univ fun k _ ↦
          (integrable_eval_pi_gaussianReal k).const_mul (M₁ s k))
    have hint_prod : Integrable (fun p : (I₁ → ℝ) × (Ssub → ℝ) ↦
        Real.log (∑ s : Ssub, Real.exp (X (e₁.symm p) s))) (μ₁.prod μS) :=
      (hmp₁.symm.integrable_comp_emb e₁.symm.measurableEmbedding).mpr hint_P1
    have heq_fub : (∫ g, Real.log (∑ s : Ssub, Real.exp (X g s)) ∂P₁) =
        ∫ g : I₁ → ℝ, ∫ ξ : Ssub → ℝ,
          Real.log (∑ s : Ssub, Real.exp (β * pottsHamiltonian g (φ s.1) +
            Real.sqrt (v s.1) * ξ s)) ∂μS ∂μ₁ := by
      have hm := (integral_map hmp₁.measurable.aemeasurable
        (hmp₁.map_eq.symm ▸ hint_prod.aestronglyMeasurable)).symm
      rw [hmp₁.map_eq, integral_prod _ hint_prod] at hm; simp only [e₁.symm_apply_apply] at hm
      rw [hm]; refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦
        integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_))
      exact congrArg Real.log (Finset.sum_congr rfl fun s _ ↦ congrArg Real.exp (hX_split g ξ s))
    have hslice (g : I₁ → ℝ) :
        (∫ ξ : Ssub → ℝ, Real.log (∑ s : Ssub, Real.exp (β * pottsHamiltonian g (φ s.1) +
            Real.sqrt (v s.1) * ξ s)) ∂μS) ≤
          Real.log (pottsPartition N κ β g) + β ^ 2 * (N₂ : ℝ) := by
      let f : (Ssub → ℝ) → ℝ := fun ξ ↦
        ∑ s : Ssub, Real.exp (β * pottsHamiltonian g (φ s.1) + Real.sqrt (v s.1) * ξ s)
      have hf_eq : ∀ s : Ssub, (fun ξ : Ssub → ℝ ↦
          Real.exp (β * pottsHamiltonian g (φ s.1) + Real.sqrt (v s.1) * ξ s)) =
          fun ξ ↦ Real.exp (β * pottsHamiltonian g (φ s.1)) *
            Real.exp (∑ t : Ssub, ξ t * (if t = s then Real.sqrt (v s.1) else 0)) := by
        intro s; ext ξ; rw [← Real.exp_add]; congr 1
        rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [hts])
          (fun hm ↦ absurd (Finset.mem_univ s) hm)]; simp [mul_comm]
      have hf_sum : f = fun ξ ↦ ∑ s : Ssub, Real.exp (β * pottsHamiltonian g (φ s.1)) *
          Real.exp (∑ t : Ssub, ξ t * (if t = s then Real.sqrt (v s.1) else 0)) :=
        funext fun ξ ↦ Finset.sum_congr rfl fun s _ ↦ congr_fun (hf_eq s) ξ
      have hf_int : Integrable f μS := by
        rw [hf_sum]; exact integrable_finsetSum Finset.univ fun s _ ↦
          (integrable_exp_pottsLinearField _).const_mul _
      have hlog_int : Integrable (fun ξ ↦ Real.log (f ξ)) μS :=
        integrable_logSumExp_of_affine (fun s : Ssub ↦ β * pottsHamiltonian g (φ s.1))
          (fun s (ξ : Ssub → ℝ) ↦ Real.sqrt (v s.1) * ξ s)
          (fun s ↦ measurable_const.mul (measurable_pi_apply s))
          (fun s ↦ (integrable_eval_pi_gaussianReal s).const_mul (Real.sqrt (v s.1)))
      have hEf : ∫ ξ, f ξ ∂μS ≤ Real.exp (β ^ 2 * (N₂ : ℝ)) * pottsPartition N κ β g := by
        rw [hf_sum, integral_finsetSum Finset.univ fun s _ ↦
          (integrable_exp_pottsLinearField _).const_mul _]
        have hterm (s : Ssub) :
            (∫ ξ : Ssub → ℝ, Real.exp (β * pottsHamiltonian g (φ s.1)) *
              Real.exp (∑ t : Ssub, ξ t * (if t = s then Real.sqrt (v s.1) else 0)) ∂μS) ≤
            Real.exp (β ^ 2 * (N₂ : ℝ)) * Real.exp (β * pottsHamiltonian g (φ s.1)) := by
          rw [integral_const_mul, integral_exp_pottsLinearField]
          have hsum_sq : ∑ t : Ssub, (if t = s then Real.sqrt (v s.1) else 0) ^ 2 = v s.1 := by
            rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [hts])
              (fun hm ↦ absurd (Finset.mem_univ s) hm)]; simp [Real.sq_sqrt (hv_nn s.1)]
          rw [hsum_sq, mul_comm (Real.exp (β * pottsHamiltonian g (φ s.1)))]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hv_le s.1]))
            (Real.exp_pos _).le
        calc ∑ s : Ssub, ∫ ξ : Ssub → ℝ, Real.exp (β * pottsHamiltonian g (φ s.1)) *
                Real.exp (∑ t : Ssub, ξ t * (if t = s then Real.sqrt (v s.1) else 0)) ∂μS
            ≤ ∑ s : Ssub, Real.exp (β ^ 2 * (N₂ : ℝ)) *
                Real.exp (β * pottsHamiltonian g (φ s.1)) := Finset.sum_le_sum fun s _ ↦ hterm s
          _ = Real.exp (β ^ 2 * (N₂ : ℝ)) *
                ∑ s : Ssub, Real.exp (β * pottsHamiltonian g (φ s.1)) := (Finset.mul_sum _ _ _).symm
          _ ≤ Real.exp (β ^ 2 * (N₂ : ℝ)) * pottsPartition N κ β g := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              rw [← Finset.sum_image (f := fun σ ↦ Real.exp (β * pottsHamiltonian g σ))
                (fun s _ t _ h ↦ Subtype.ext (hφ_inj h)), pottsPartition_eq_pottsPartitionOn,
                  pottsPartitionOn_def]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ ↦ (Real.exp_pos _).le
      have hZ_pos : 0 < pottsPartition N κ β g := pottsPartition_pos hκ β g
      have hlog := integral_log_le_log_integral
        (fun ξ ↦ Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
        hf_int hlog_int (mul_pos (Real.exp_pos _) hZ_pos) hEf
      rw [Real.log_mul (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp] at hlog; linarith
    have hint_inner : Integrable (fun g : I₁ → ℝ ↦ ∫ ξ : Ssub → ℝ,
        Real.log (∑ s : Ssub, Real.exp (β * pottsHamiltonian g (φ s.1) +
          Real.sqrt (v s.1) * ξ s)) ∂μS) μ₁ := by
      have h2 : (fun g : I₁ → ℝ ↦ ∫ ξ : Ssub → ℝ,
          Real.log (∑ s : Ssub, Real.exp (X (e₁.symm (g, ξ)) s)) ∂μS) =
          fun g : I₁ → ℝ ↦ ∫ ξ : Ssub → ℝ,
            Real.log (∑ s : Ssub, Real.exp (β * pottsHamiltonian g (φ s.1) +
              Real.sqrt (v s.1) * ξ s)) ∂μS := funext fun g ↦
        integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦
          congrArg Real.log (Finset.sum_congr rfl fun s _ ↦ congrArg Real.exp (hX_split g ξ s)))
      exact h2 ▸ hint_prod.integral_prod_left
    have hi_raw : Integrable (fun g : I₁ → ℝ ↦ Real.log (pottsPartition N κ β g)) μ₁ := by
      have hi := integrable_log_pottsPartitionOn (N := N) (κ := κ) Finset.univ pottsHamiltonian _
        pottsHamiltonian_eq_linearField β
      simp only [← pottsPartition_eq_pottsPartitionOn] at hi; exact hi
    rw [heq_fub]
    have hm := (integral_mono hint_inner (hi_raw.add (integrable_const _)) hslice).trans_eq
      (integral_add hi_raw (integrable_const (β ^ 2 * (N₂ : ℝ))))
    rw [integral_const, probReal_univ, one_smul] at hm
    have hfree_eq : ((N₁ + N₂ : ℕ) : ℝ) * pottsFreeEnergy (N₁ + N₂) κ β =
        ∫ g : I₁ → ℝ, Real.log (pottsPartition N κ β g) ∂μ₁ := by
      simp only [pottsFreeEnergy_eq_pottsFreeEnergyOn, pottsFreeEnergyOn_def,
        pottsPartition_eq_pottsPartitionOn,
        skCouplingMeasure_def, N, I₁, μ₁]
      rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
    linarith
  have hLHS : (∫ g, Real.log (∑ s : Ssub, Real.exp (Y g s)) ∂P₂) =
      (N₁ : ℝ) * pottsFreeEnergyOn S pottsHamiltonian β := by
    have hsplit_Y : ∀ g : (I₂ ⊕ I₃) → ℝ, Real.log (∑ s : Ssub, Real.exp (Y g s)) =
        Real.log (pottsPartitionOn S pottsHamiltonian β (fun i ↦ g (.inl i))) +
          β * pottsHamiltonian (fun i ↦ g (.inr i)) τ₀ := fun g ↦ by
      have hsum : (∑ s : Ssub, Real.exp (Y g s)) =
          pottsPartitionOn S pottsHamiltonian β (fun i ↦ g (.inl i)) *
            Real.exp (β * pottsHamiltonian (fun i ↦ g (.inr i)) τ₀) := by
        have hY_eq : ∀ s : Ssub, Real.exp (Y g s) =
            Real.exp (β * pottsHamiltonian (fun i ↦ g (.inl i)) s.1) *
              Real.exp (β * pottsHamiltonian (fun i ↦ g (.inr i)) τ₀) := fun s ↦ by
          rw [← Real.exp_add]; congr 1
          simp only [Y, Fintype.sum_sum_type, M₂, pottsHamiltonian_eq_linearField, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun p _ ↦ by ring
        simp_rw [hY_eq, ← Finset.sum_mul, pottsPartitionOn_def]
        rw [Finset.sum_coe_sort S fun σ ↦ Real.exp (β * pottsHamiltonian (fun i ↦ g (.inl i)) σ)]
      rw [hsum, Real.log_mul (pottsPartitionOn_pos ⟨σ₀, hσ₀⟩ _ _ _).ne' (Real.exp_pos _).ne',
        Real.log_exp]
    simp_rw [hsplit_Y]
    let μ₂ : Measure (I₂ → ℝ) := Measure.pi fun _ : I₂ ↦ gaussianReal 0 1
    let μ₃ : Measure (I₃ → ℝ) := Measure.pi fun _ : I₃ ↦ gaussianReal 0 1
    have hi₂ : Integrable (fun g₂ : I₂ → ℝ ↦
        Real.log (pottsPartitionOn S pottsHamiltonian β g₂)) μ₂ := by
      simpa only [skCouplingMeasure_def] using
        integrable_log_pottsPartitionOn S pottsHamiltonian _ pottsHamiltonian_eq_linearField β
    have hi₃ : Integrable (fun g₃ : I₃ → ℝ ↦ β * pottsHamiltonian g₃ τ₀) μ₃ := by
      simpa only [skCouplingMeasure_def] using (integrable_pottsHamiltonian τ₀).const_mul β
    have hint0 : ∫ g₃ : I₃ → ℝ, β * pottsHamiltonian g₃ τ₀ ∂μ₃ = 0 := by
      dsimp only [I₃, μ₃]; rw [integral_const_mul, ← skCouplingMeasure_def]
      exact mul_eq_zero_of_right β (integral_pottsHamiltonian τ₀)
    rw [integral_sumPi_add hi₂ hi₃, hint0, add_zero, pottsFreeEnergyOn_def]
    simp only [skCouplingMeasure_def]
    have hN10 : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
    dsimp only [I₂, μ₂]; field_simp [hN10]
  change (∫ g, Real.log (∑ s : Ssub, Real.exp (Y g s)) ∂P₂) ≤
    ∫ g, Real.log (∑ s : Ssub, Real.exp (X g s)) ∂P₁ at hcomp
  linarith

private lemma hasSubgaussianMGF_sector {N κ : ℕ} (hN : 0 < N)
    {S : Finset (Fin N → Fin κ)} (hs : S.Nonempty) (β : ℝ) :
    HasSubgaussianMGF
      (fun g ↦ Real.log (pottsPartitionOn S pottsHamiltonian β g) -
        ∫ g', Real.log (pottsPartitionOn S pottsHamiltonian β g') ∂skCouplingMeasure N)
      (NNReal.pi ^ 2 / 4 * ⟨(N : ℝ) * β ^ 2, by positivity⟩) (skCouplingMeasure N) := by
  let w : (Fin N → Fin κ) → Fin N × Fin N → ℝ := fun σ p ↦
    β * ((Real.sqrt (N : ℝ))⁻¹ * (if σ p.1 = σ p.2 then 1 else 0))
  have hSG := hasSubgaussianMGF_logSumExp_linear S hs (fun _ ↦ 0) w
    (by positivity : 0 ≤ (N : ℝ) * β ^ 2) fun σ _ ↦ sum_pottsHamiltonian_w_sq_le hN β σ
  have hΦ_eq : (fun g ↦ Real.log (∑ σ ∈ S, Real.exp (0 + ∑ p, g p * w σ p)) -
      ∫ g', Real.log (∑ σ ∈ S, Real.exp (0 + ∑ p, g' p * w σ p))
        ∂(Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1)) =
      fun g ↦ Real.log (pottsPartitionOn S pottsHamiltonian β g) -
        ∫ g', Real.log (pottsPartitionOn S pottsHamiltonian β g') ∂skCouplingMeasure N := by
    ext g
    have hZ : ∀ g', (∑ σ ∈ S, Real.exp (0 + ∑ p, g' p * w σ p)) =
        pottsPartitionOn S pottsHamiltonian β g' := fun g' ↦ by
      rw [pottsPartitionOn_def]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [zero_add, pottsHamiltonian_eq_linearField, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun p _ ↦ by simp only [w]; ring
    simp_rw [hZ, ← skCouplingMeasure_def]
  rwa [hΦ_eq, ← skCouplingMeasure_def] at hSG

private lemma pottsFreeEnergy_le_sup_constrained {N κ : ℕ} (hN : 0 < N) (hκ : 0 < κ) (β : ℝ) :
    ∃ k : Fin κ → ℕ, ∑ a : Fin κ, k a = N ∧
      pottsFreeEnergy N κ β ≤
        pottsConstrainedFreeEnergy N β (fun a ↦ (k a : ℝ) / (N : ℝ)) 0 +
          (((Real.sqrt (N : ℝ) + 1) * (κ : ℝ) * Real.log ((N : ℝ) + 1) +
            Real.pi ^ 2 / 8 * β ^ 2 * Real.sqrt (N : ℝ)) / (N : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let P : Finset (Fin κ → Fin (N + 1)) :=
    Finset.univ.filter fun k : Fin κ → Fin (N + 1) ↦ ∑ a : Fin κ, (k a : ℕ) = N
  let k₀ : Fin κ → Fin (N + 1) := fun a ↦ ⟨if a = ⟨0, hκ⟩ then N else 0, by split_ifs <;> omega⟩
  have hk₀_mem : k₀ ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sum_eq_single ⟨0, hκ⟩ (fun a _ ha ↦ by simp [k₀, ha])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp [k₀]
  have hP_ne : P.Nonempty := ⟨k₀, hk₀_mem⟩
  have hP_card : P.card ≤ (N + 1) ^ κ := (Finset.card_filter_le _ _).trans_eq (by simp)
  let fiberMap : (Fin N → Fin κ) → (Fin κ → Fin (N + 1)) := fun σ a ↦
    ⟨(Finset.univ.filter fun i : Fin N ↦ σ i = a).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N))⟩
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Fin N → Fin κ)), fiberMap σ ∈ P := fun σ _ ↦ by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.card_eq_sum_card_fiberwise (f := σ) (s := Finset.univ) (t := Finset.univ)
      fun i _ ↦ Finset.mem_univ (σ i)).symm.trans (Finset.card_fin N)
  let S_of : (Fin κ → Fin (N + 1)) → Finset (Fin N → Fin κ) := fun k ↦
    pottsConstrainedConfigs N (fun a ↦ ((k a : ℕ) : ℝ) / (N : ℝ)) 0
  have hS_eq : ∀ k ∈ P, (Finset.univ : Finset (Fin N → Fin κ)).filter (fun σ ↦ fiberMap σ = k) =
      S_of k := fun k _ ↦ by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_of,
      mem_pottsConstrainedConfigs_zero_iff]
    refine ⟨fun h ↦ funext fun a ↦ ?_, fun h ↦ funext fun a ↦ Fin.ext ?_⟩
    · rw [← h, pottsColorProp_def, Finset.sum_boole]; dsimp [fiberMap]; ring
    · have ha := congr_fun h a; rw [pottsColorProp_def, Finset.sum_boole] at ha
      have hcard : ((Finset.univ.filter fun i : Fin N ↦ σ i = a).card : ℝ) = ((k a : ℕ) : ℝ) :=
        calc ((Finset.univ.filter fun i : Fin N ↦ σ i = a).card : ℝ)
            = (N : ℝ) * ((N : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin N ↦ σ i = a).card : ℝ)) := by
                rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
          _ = (N : ℝ) * (((k a : ℕ) : ℝ) / (N : ℝ)) := by rw [ha]
          _ = ((k a : ℕ) : ℝ) := mul_div_cancel₀ _ hNpos.ne'
      exact_mod_cast hcard
  have hS_ne : ∀ k ∈ P, (S_of k).Nonempty := fun k hk ↦ by
    have h1 := nonempty_pottsConstrainedConfigs_zero_mul 1 zero_lt_one hN (fun a ↦ (k a : ℕ))
      (Finset.mem_filter.mp hk).2
    rwa [one_mul] at h1
  let μ_of : (Fin κ → Fin (N + 1)) → ℝ := fun k ↦
    ∫ g, Real.log (pottsPartitionOn (S_of k) pottsHamiltonian β g) ∂skCouplingMeasure N
  obtain ⟨kStar, hkStar_mem, hkStar_max⟩ := P.exists_mem_eq_sup' hP_ne μ_of
  let s : ℝ := (Real.sqrt (N : ℝ))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hNpos)
  let Φ : (Fin κ → Fin (N + 1)) → (Fin N × Fin N → ℝ) → ℝ := fun k g ↦
    Real.log (pottsPartitionOn (S_of k) pottsHamiltonian β g) - μ_of k
  let f : (Fin N × Fin N → ℝ) → ℝ := fun g ↦ ∑ k ∈ P, Real.exp (s * Φ k g)
  have hSG_sector (k : Fin κ → Fin (N + 1)) (hk : k ∈ P) :
      HasSubgaussianMGF (Φ k) (NNReal.pi ^ 2 / 4 * ⟨(N : ℝ) * β ^ 2, by positivity⟩)
        (skCouplingMeasure N) := by
    convert hasSubgaussianMGF_sector hN (by convert hS_ne k hk) β
  have hexp_int (k : Fin κ → Fin (N + 1)) (hk : k ∈ P) :
      Integrable (fun g ↦ Real.exp (s * Φ k g)) (skCouplingMeasure N) :=
    (hSG_sector k hk).integrable_exp_mul s
  have hf_int : Integrable f (skCouplingMeasure N) :=
    integrable_finsetSum P fun k hk ↦ hexp_int k hk
  have hlog_f_int : Integrable (fun g ↦ Real.log (f g)) (skCouplingMeasure N) := by
    have hsub : (fun g ↦ Real.log (f g)) = fun g ↦ Real.log (∑ k : P, Real.exp ((-s * μ_of k) +
        s * Real.log (pottsPartitionOn (S_of k) pottsHamiltonian β g))) := by
      ext g; dsimp only [f]; rw [← Finset.sum_coe_sort P]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ congrArg Real.exp (by dsimp only [Φ]; ring)
    rw [hsub]; have : Nonempty P := ⟨⟨k₀, hk₀_mem⟩⟩
    refine integrable_logSumExp_of_affine (fun k : P ↦ -s * μ_of k)
      (fun k g ↦ s * Real.log (pottsPartitionOn (S_of k) pottsHamiltonian β g))
      (fun k ↦ measurable_const.mul (Real.measurable_log.comp (Finset.measurable_fun_sum (S_of k)
        fun σ _ ↦ (measurable_const.mul ?_).exp)))
      (fun k ↦ (integrable_log_pottsPartitionOn (S_of k) pottsHamiltonian _
        pottsHamiltonian_eq_linearField β).const_mul s)
    simp_rw [pottsHamiltonian_eq_linearField]
    exact Finset.measurable_fun_sum Finset.univ fun p _ ↦ (measurable_pi_apply p).mul_const _
  have hEf_le : ∫ g, f g ∂skCouplingMeasure N ≤
      (P.card : ℝ) * Real.exp (Real.pi ^ 2 / 8 * β ^ 2) := by
    dsimp only [f]; rw [integral_finsetSum P fun k hk ↦ hexp_int k hk]
    have hterm (k : Fin κ → Fin (N + 1)) (hk : k ∈ P) :
        ∫ g, Real.exp (s * Φ k g) ∂skCouplingMeasure N ≤ Real.exp (Real.pi ^ 2 / 8 * β ^ 2) := by
      have hmgf := (hSG_sector k hk).mgf_le s
      have hexp_eq : ((NNReal.pi ^ 2 / 4 * ⟨(N : ℝ) * β ^ 2, by positivity⟩ : ℝ≥0) : ℝ) *
          s ^ 2 / 2 = Real.pi ^ 2 / 8 * β ^ 2 := by
        change Real.pi ^ 2 / 4 * ((N : ℝ) * β ^ 2) * s ^ 2 / 2 = _
        dsimp only [s]; rw [inv_pow, Real.sq_sqrt hNpos.le]; field_simp [hNpos.ne']; ring
      rwa [mgf, hexp_eq] at hmgf
    exact (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hApos : 0 < (P.card : ℝ) * Real.exp (Real.pi ^ 2 / 8 * β ^ 2) :=
    mul_pos (Nat.cast_pos.mpr hP_ne.card_pos) (Real.exp_pos _)
  have hE_log_f := integral_log_le_log_integral
    (fun g ↦ Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hP_ne) hf_int hlog_f_int hApos hEf_le
  rw [Real.log_mul (Nat.cast_pos.mpr hP_ne.card_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
    at hE_log_f
  have hZ_pt : ∀ g : Fin N × Fin N → ℝ, Real.log (pottsPartition N κ β g) ≤
      μ_of kStar + s⁻¹ * Real.log (f g) + Real.log (P.card : ℝ) := fun g ↦ by
    have hsumZ : pottsPartition N κ β g =
        ∑ k ∈ P, pottsPartitionOn (S_of k) pottsHamiltonian β g := by
      rw [pottsPartition_eq_pottsPartitionOn, pottsPartitionOn_def,
        ← Finset.sum_fiberwise_of_maps_to hmaps]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [← hS_eq k hk, pottsPartitionOn_def]
    have hlog1 : Real.log (pottsPartition N κ β g) ≤
        P.sup' hP_ne (fun k ↦ Real.log (pottsPartitionOn (S_of k) pottsHamiltonian β g)) +
          Real.log (P.card : ℝ) := by
      rw [hsumZ, show (∑ k ∈ P, pottsPartitionOn (S_of k) pottsHamiltonian β g) =
          ∑ k ∈ P, Real.exp (Real.log (pottsPartitionOn (S_of k) pottsHamiltonian β g)) from
        Finset.sum_congr rfl fun k hk ↦
          (Real.exp_log (pottsPartitionOn_pos (hS_ne k hk) pottsHamiltonian β g)).symm,
        ← Finset.logSumExp_def]
      exact Finset.logSumExp_le_sup'_add_log_card hP_ne _
    have hsup1 : P.sup' hP_ne (fun k ↦ Real.log (pottsPartitionOn (S_of k) pottsHamiltonian β g)) ≤
        μ_of kStar + s⁻¹ * Real.log (f g) := by
      refine Finset.sup'_le hP_ne _ fun k hk ↦ ?_
      have hμk : μ_of k ≤ μ_of kStar := by rw [← hkStar_max]; exact P.le_sup' μ_of hk
      have hΦk : s * Φ k g ≤ Real.log (f g) := (Real.log_exp _).symm.trans_le <|
        Real.log_le_log (Real.exp_pos _) <| Finset.single_le_sum
          (f := fun k' ↦ Real.exp (s * Φ k' g)) (fun _ _ ↦ (Real.exp_pos _).le) hk
      have hΦk' : Φ k g ≤ s⁻¹ * Real.log (f g) := by
        rw [← inv_mul_cancel_left₀ hs_pos.ne' (Φ k g)]
        exact mul_le_mul_of_nonneg_left hΦk (inv_nonneg.mpr hs_pos.le)
      have hdecomp : Real.log (pottsPartitionOn (S_of k) pottsHamiltonian β g) =
          μ_of k + Φ k g := by simp only [Φ]; ring
      linarith
    linarith
  have hint_Z : Integrable (fun g ↦ Real.log (pottsPartition N κ β g))
      (skCouplingMeasure N) := by
    simp_rw [pottsPartition_eq_pottsPartitionOn]
    exact integrable_log_pottsPartitionOn Finset.univ pottsHamiltonian _
      pottsHamiltonian_eq_linearField β
  have hint_1 : Integrable (fun g ↦ μ_of kStar + s⁻¹ * Real.log (f g)) (skCouplingMeasure N) :=
    (integrable_const (μ_of kStar)).add (hlog_f_int.const_mul s⁻¹)
  have hEZ_le := integral_mono hint_Z (hint_1.add (integrable_const _)) hZ_pt
  simp only [Pi.add_apply] at hEZ_le
  rw [integral_add hint_1 (integrable_const _),
    integral_add (integrable_const (μ_of kStar)) (hlog_f_int.const_mul s⁻¹),
    integral_const, integral_const, probReal_univ, one_smul, one_smul, integral_const_mul] at hEZ_le
  have hlogP_le : Real.log (P.card : ℝ) ≤ (κ : ℝ) * Real.log ((N : ℝ) + 1) :=
    (Real.log_le_log (Nat.cast_pos.mpr hP_ne.card_pos)
      (by exact_mod_cast hP_card : (P.card : ℝ) ≤ ((N : ℝ) + 1) ^ κ)).trans_eq
      (Real.log_pow ((N : ℝ) + 1) κ)
  have hmul_log : s⁻¹ * ∫ g, Real.log (f g) ∂skCouplingMeasure N ≤
      Real.sqrt (N : ℝ) * ((κ : ℝ) * Real.log ((N : ℝ) + 1) + Real.pi ^ 2 / 8 * β ^ 2) := by
    rw [show s⁻¹ = Real.sqrt (N : ℝ) from inv_inv _]
    exact mul_le_mul_of_nonneg_left (hE_log_f.trans (add_le_add hlogP_le le_rfl))
      (Real.sqrt_nonneg _)
  have hF1 : ∫ g, Real.log (pottsPartition N κ β g) ∂skCouplingMeasure N =
      (N : ℝ) * pottsFreeEnergy N κ β := by
    rw [pottsFreeEnergy_eq_pottsFreeEnergyOn,
      pottsFreeEnergyOn_def]; simp_rw [← pottsPartition_eq_pottsPartitionOn]
    rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
  have hF2 : μ_of kStar =
      (N : ℝ) * pottsConstrainedFreeEnergy N β (fun a ↦ ((kStar a : ℕ) : ℝ) / (N : ℝ)) 0 := by
    rw [pottsConstrainedFreeEnergy_zero_eq_pottsFreeEnergyOn, pottsFreeEnergyOn_def]
    convert (mul_inv_cancel_left₀ hNpos.ne' _).symm
  refine ⟨fun a ↦ (kStar a : ℕ), (Finset.mem_filter.mp hkStar_mem).2, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (by linarith : (N : ℝ) * pottsFreeEnergy N κ β ≤
    (N : ℝ) * pottsConstrainedFreeEnergy N β (fun a ↦ ((kStar a : ℕ) : ℝ) / (N : ℝ)) 0 +
      ((Real.sqrt (N : ℝ) + 1) * (κ : ℝ) * Real.log ((N : ℝ) + 1) +
        Real.pi ^ 2 / 8 * β ^ 2 * Real.sqrt (N : ℝ))) (inv_nonneg.mpr hNpos.le)
  convert hmul using 1 <;> [field_simp [hNpos.ne']; field_simp [hNpos.ne']]

private lemma tendsto_sectorError_zero (κ : ℕ) (β : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ ((Real.sqrt (N : ℝ) + 1) * (κ : ℝ) * Real.log ((N : ℝ) + 1) +
        Real.pi ^ 2 / 8 * β ^ 2 * Real.sqrt (N : ℝ)) / (N : ℝ)) Filter.atTop (nhds 0) := by
  let g : ℕ → ℝ := fun N ↦ 8 * (κ : ℝ) * Real.sqrt (Real.sqrt ((N : ℝ) + 1) / (N : ℝ)) +
    (Real.pi ^ 2 / 8 * β ^ 2) * Real.sqrt ((N : ℝ)⁻¹)
  have hg_lim : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Filter.Tendsto (fun N : ℕ ↦ Real.sqrt ((N : ℝ) + 1) / (N : ℝ))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero' (g := fun N : ℕ ↦ 2 * Real.sqrt ((N : ℝ)⁻¹))
        (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
        (by simpa using ((Real.continuous_sqrt.tendsto 0).comp hinv).const_mul 2)
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hle : Real.sqrt ((N : ℝ) + 1) ≤ 2 * Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by linarith)
      calc Real.sqrt ((N : ℝ) + 1) / (N : ℝ)
          ≤ (2 * Real.sqrt (N : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hle hNpos.le
        _ = 2 * Real.sqrt ((N : ℝ)⁻¹) := by
            rw [Real.sqrt_inv]; field_simp [hNpos.ne']; rw [Real.sq_sqrt hNpos.le]
    have h1' : Filter.Tendsto (fun N : ℕ ↦ 8 * (κ : ℝ) *
        Real.sqrt (Real.sqrt ((N : ℝ) + 1) / (N : ℝ))) Filter.atTop (nhds 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul (8 * (κ : ℝ))
    have h2' : Filter.Tendsto (fun N : ℕ ↦
        (Real.pi ^ 2 / 8 * β ^ 2) * Real.sqrt ((N : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp hinv).const_mul (Real.pi ^ 2 / 8 * β ^ 2)
    simpa [g] using h1'.add h2'
  refine squeeze_zero' (Filter.Eventually.of_forall fun N : ℕ ↦
    div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg κ))
      (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])))
      (by positivity)) (Nat.cast_nonneg N)) ?_ hg_lim
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1le : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  let u : ℝ := Real.sqrt (Real.sqrt ((N : ℝ) + 1))
  have hu4 : u ^ 4 = (N : ℝ) + 1 := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt ((N : ℝ) + 1)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hlog_le : Real.log ((N : ℝ) + 1) ≤ 4 * u := by
    rw [← hu4, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity)) :
      0 < u)]
  have hterm1 : (Real.sqrt (N : ℝ) + 1) * (κ : ℝ) * Real.log ((N : ℝ) + 1) / (N : ℝ) ≤
      8 * (κ : ℝ) * Real.sqrt (Real.sqrt ((N : ℝ) + 1) / (N : ℝ)) := by
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have hsq_eq : Real.sqrt (N : ℝ) / (N : ℝ) * u =
        Real.sqrt (Real.sqrt ((N : ℝ) + 1) / (N : ℝ)) := by
      rw [Real.sqrt_div (Real.sqrt_nonneg _)]
      calc Real.sqrt (N : ℝ) / (N : ℝ) * u
          = Real.sqrt (N : ℝ) / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * u := by rw [hsqN]
        _ = u / Real.sqrt (N : ℝ) := by field_simp [(Real.sqrt_pos.mpr hNpos).ne']
    have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 1) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
    have h1 : (Real.sqrt (N : ℝ) + 1) * (κ : ℝ) * Real.log ((N : ℝ) + 1) / (N : ℝ) ≤
        (2 * Real.sqrt (N : ℝ)) * (κ : ℝ) * (4 * u) / (N : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith)
        (Nat.cast_nonneg κ)) hlog_le hlog_nn (by positivity)) hNpos.le
    refine h1.trans_eq ?_; rw [← hsq_eq]; ring
  have hterm2 : (Real.pi ^ 2 / 8 * β ^ 2 * Real.sqrt (N : ℝ)) / (N : ℝ) =
      (Real.pi ^ 2 / 8 * β ^ 2) * Real.sqrt ((N : ℝ)⁻¹) := by
    rw [Real.sqrt_inv]
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    calc (Real.pi ^ 2 / 8 * β ^ 2 * Real.sqrt (N : ℝ)) / (N : ℝ)
        = (Real.pi ^ 2 / 8 * β ^ 2 * Real.sqrt (N : ℝ)) /
            (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by rw [hsqN]
      _ = (Real.pi ^ 2 / 8 * β ^ 2) * (Real.sqrt (N : ℝ))⁻¹ := by
          field_simp [(Real.sqrt_pos.mpr hNpos).ne']
  dsimp only [g]; rw [add_div, hterm2]; exact add_le_add hterm1 le_rfl

/-- Existence of the thermodynamic limit of unconstrained quenched free energy
`pottsFreeEnergy N κ β` as `N → ∞` for every `0 < κ` and `β : ℝ`. -/
theorem exists_limit_pottsFreeEnergy {κ : ℕ} (hκ : 0 < κ) (β : ℝ) :
    ∃ L : ℝ, Filter.Tendsto (fun N : ℕ ↦ pottsFreeEnergy N κ β) Filter.atTop (nhds L) := by
  let U : Set ℝ := {x : ℝ | ∃ (q : ℕ) (hq : 0 < q) (d : Fin κ → ℕ) (_ : ∑ a, d a = q),
    Filter.Tendsto (fun m : ℕ ↦ pottsConstrainedFreeEnergy (m * q) β (fun a ↦ (d a : ℝ) / q) 0)
      Filter.atTop (nhds x)}
  have hU_ne : U.Nonempty := by
    obtain ⟨L₀, hL₀⟩ :=
      exists_limit_pottsConstrainedFreeEnergy_zero hκ (fun _ : Fin κ ↦ 1) (by simp) β
    exact ⟨L₀, κ, hκ, fun _ ↦ 1, by simp, hL₀⟩
  let B : ℝ := Real.log κ + β ^ 2 / 2
  have hU_bdd : BddAbove U := ⟨B, by
    rintro x ⟨q, hq, d, hd, hx⟩
    exact le_of_tendsto_of_tendsto' hx tendsto_const_nhds fun m ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [pottsConstrainedFreeEnergy_zero_eq_pottsFreeEnergyOn, pottsFreeEnergyOn_def]
        simp only [zero_mul, CharP.cast_eq_zero, inv_zero]
        exact add_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hκ)) (by positivity)
      · rw [pottsConstrainedFreeEnergy_zero_eq_pottsFreeEnergyOn]
        exact pottsFreeEnergyOn_le (Nat.mul_pos hm hq)
          (nonempty_pottsConstrainedConfigs_zero_mul m hm hq d hd) β⟩
  let L : ℝ := sSup U
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_sectorError_zero κ β) (ε / 2) (half_pos hε)
  obtain ⟨x₀, ⟨q, hq, d, hd, hx₀⟩, hx₀_gt⟩ :=
    exists_lt_of_lt_csSup hU_ne (sub_lt_self L (by positivity : (0 : ℝ) < ε / 3))
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hx₀ (ε / 3) (by positivity)
  have hB_nn : 0 ≤ B := add_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hκ)) (by positivity)
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℕ, 0 < m₁ ∧ (B + β ^ 2) / (m₁ : ℝ) < ε / 3 := by
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt ((B + β ^ 2) / (ε / 3))
    have hm₁_pos : 0 < m₁ := by exact_mod_cast (by positivity : (0 : ℝ) ≤ _).trans_lt hm₁
    refine ⟨m₁, hm₁_pos, ?_⟩
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hm₁_pos), mul_comm, ← div_lt_iff₀ (by positivity)]
    exact hm₁
  refine ⟨max (max N₀ 1) (max m₀ m₁ * q + q), fun M hM ↦ ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le (by omega : 0 < max N₀ 1) ((le_max_left _ _).trans hM)
  obtain ⟨k, hk, hFk⟩ := pottsFreeEnergy_le_sup_constrained hM_pos hκ β
  obtain ⟨Lk, hLk⟩ := exists_limit_pottsConstrainedFreeEnergy_zero hM_pos k hk β
  have hFk_le_Lk := pottsConstrainedFreeEnergy_zero_le_limit hM_pos k hk hLk
  have hLk_le_L : Lk ≤ L := le_csSup hU_bdd ⟨M, hM_pos, k, hk, hLk⟩
  have herr_lt : ((Real.sqrt (M : ℝ) + 1) * (κ : ℝ) * Real.log ((M : ℝ) + 1) +
      Real.pi ^ 2 / 8 * β ^ 2 * Real.sqrt (M : ℝ)) / (M : ℝ) < ε / 2 := by
    have hdist := hN₀ M ((le_max_left N₀ 1).trans ((le_max_left _ _).trans hM))
    have herr_nn : 0 ≤ ((Real.sqrt (M : ℝ) + 1) * (κ : ℝ) * Real.log ((M : ℝ) + 1) +
        Real.pi ^ 2 / 8 * β ^ 2 * Real.sqrt (M : ℝ)) / (M : ℝ) :=
      div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg κ))
        (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ M from Nat.cast_nonneg M])))
        (by positivity)) (Nat.cast_nonneg M)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn] at hdist
  let m : ℕ := M / q; let r : ℕ := M % q
  have hMr : m * q + r = M := by rw [mul_comm]; exact Nat.div_add_mod M q
  have hr_lt : r < q := Nat.mod_lt M hq
  have hm_ge : max m₀ m₁ ≤ m := by
    have hmq : max m₀ m₁ * q + q ≤ M := (le_max_right _ _).trans hM
    by_contra hlt; push Not at hlt
    have hle2 : (m + 1) * q ≤ max m₀ m₁ * q := Nat.mul_le_mul_right q hlt
    rw [add_mul, one_mul] at hle2; omega
  have hm_pos : 0 < m := lt_of_lt_of_le hm₁.1 ((le_max_right m₀ m₁).trans hm_ge)
  have hx₀_m : x₀ - ε / 3 < pottsConstrainedFreeEnergy (m * q) β (fun a ↦ (d a : ℝ) / q) 0 := by
    have hdist := hm₀ m ((le_max_left m₀ m₁).trans hm_ge)
    rw [Real.dist_eq, abs_sub_comm, abs_lt] at hdist; linarith
  have hmq_le_M : pottsConstrainedFreeEnergy (m * q) β (fun a ↦ (d a : ℝ) / q) 0 ≤
      pottsFreeEnergy M κ β + (B + β ^ 2) / (m : ℝ) := by
    have hFM_le_B : pottsFreeEnergy M κ β ≤ B := by
      rw [pottsFreeEnergy_eq_pottsFreeEnergyOn]
      exact pottsFreeEnergyOn_le hM_pos ⟨fun _ ↦ ⟨0, hκ⟩, Finset.mem_univ _⟩ β
    have hFM_nn : 0 ≤ pottsFreeEnergy M κ β := pottsFreeEnergy_nonneg M hκ β
    have hmq_pos : 0 < m * q := Nat.mul_pos hm_pos hq
    have hmq_real : (0 : ℝ) < ((m * q : ℕ) : ℝ) := Nat.cast_pos.mpr hmq_pos
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · have hMeq : m * q = M := by omega
      rw [pottsConstrainedFreeEnergy_zero_eq_pottsFreeEnergyOn, ← hMeq,
        pottsFreeEnergy_eq_pottsFreeEnergyOn,
        pottsFreeEnergyOn_def,
        pottsFreeEnergyOn_def]
      have hmono := mul_le_mul_of_nonneg_left (integral_mono
        (integrable_log_pottsPartitionOn _ pottsHamiltonian _ pottsHamiltonian_eq_linearField β)
        (integrable_log_pottsPartitionOn (Finset.univ : Finset (Fin (m * q) → Fin κ))
          pottsHamiltonian _ pottsHamiltonian_eq_linearField β)
        fun g ↦ Real.log_le_log
          (pottsPartitionOn_pos (nonempty_pottsConstrainedConfigs_zero_mul m hm_pos hq d hd) _ _ _)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ (Real.exp_pos _).le)) (inv_nonneg.mpr hmq_real.le)
      linarith [(by positivity : 0 ≤ (B + β ^ 2) / (m : ℝ))]
    · have hpad := mul_pottsFreeEnergyOn_le_add_mul_pottsFreeEnergy hmq_pos hr_pos
        (nonempty_pottsConstrainedConfigs_zero_mul m hm_pos hq d hd) β
      rw [← pottsConstrainedFreeEnergy_zero_eq_pottsFreeEnergyOn, hMr] at hpad
      have hr_le_q : (r : ℝ) ≤ q := by exact_mod_cast hr_lt.le
      have hnum : (r : ℝ) * pottsFreeEnergy M κ β + β ^ 2 * (r : ℝ) ≤ q * (B + β ^ 2) := by
        calc (r : ℝ) * pottsFreeEnergy M κ β + β ^ 2 * (r : ℝ)
            ≤ q * B + β ^ 2 * q := by gcongr
          _ = q * (B + β ^ 2) := by ring
      have hdiv_le : ((r : ℝ) * pottsFreeEnergy M κ β + β ^ 2 * (r : ℝ)) / ((m * q : ℕ) : ℝ) ≤
          (B + β ^ 2) / (m : ℝ) :=
        (div_le_div_of_nonneg_right hnum hmq_real.le).trans_eq (by
          push_cast; field_simp [(Nat.cast_pos.mpr hm_pos).ne', (Nat.cast_pos.mpr hq).ne'])
      rw [show (M : ℝ) = ((m * q : ℕ) : ℝ) + (r : ℝ) from by exact_mod_cast hMr.symm] at hpad
      have hdiv := div_le_div_of_nonneg_right (by linarith : ((m * q : ℕ) : ℝ) *
        pottsConstrainedFreeEnergy (m * q) β (fun a ↦ (d a : ℝ) / q) 0 ≤
        ((m * q : ℕ) : ℝ) * pottsFreeEnergy M κ β +
          ((r : ℝ) * pottsFreeEnergy M κ β + β ^ 2 * (r : ℝ))) hmq_real.le
      rw [add_div, mul_div_cancel_left₀ _ hmq_real.ne', mul_div_cancel_left₀ _ hmq_real.ne'] at hdiv
      linarith
  have herr_m : (B + β ^ 2) / (m : ℝ) < ε / 3 :=
    (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hm₁.1)
      (by exact_mod_cast (le_max_right m₀ m₁).trans hm_ge)).trans_lt hm₁.2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end UnconstrainedLimit

end ProbabilityTheory
