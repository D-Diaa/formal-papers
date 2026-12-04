module

public import PaperLib.Probability.SpinGlassConformalKPZ.GenPerturbedIBP
public import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedGG

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Generalized Quenched Variance, Poincaré Fluctuation, and Asymptotic GG

Abstracts `PerturbedPoincare` and `PerturbedGG` from the SK Hamiltonian to any measurable base
Hamiltonian `H₀ : Ω₀ → S → ℝ` satisfying a uniform Gaussian-Poincaré variance bound
`variance (log Z) ≤ K * N`. Crucially, the resulting convergence threshold `N₀` depends ONLY on
`(K, n, Ψ, f, ε)` and NOT on `(Ω₀, S, P₀, H₀, restr)`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal

namespace ProbabilityTheory

section GenQuenchedVariance

private lemma genPertHamiltonian_update_param_eq {N : ℕ} (s : ℝ) (u : Fin N → ℝ) (p : Fin N)
    (t : ℝ) (z : PertSpinIdx N N → ℝ) (σ : Fin N → Bool) :
    pertHamiltonian s (Function.update u p t) z σ =
      pertHamiltonian s (Function.update u p 0) z σ +
        (s * pertWeight p.1 * pertTermField p z σ) * t := by
  rw [pertHamiltonian_def, pertHamiltonian_def]
  have h1 : (∑ r : Fin N, pertWeight r.1 * Function.update u p t r * pertTermField r z σ) =
      pertWeight p.1 * t * pertTermField p z σ +
        ∑ r ∈ Finset.univ.erase p,
          pertWeight r.1 * Function.update u p t r * pertTermField r z σ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), Function.update_self]
  have h0 : (∑ r : Fin N, pertWeight r.1 * Function.update u p 0 r * pertTermField r z σ) =
      0 + ∑ r ∈ Finset.univ.erase p,
          pertWeight r.1 * Function.update u p 0 r * pertTermField r z σ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), Function.update_self,
      mul_zero, zero_mul]
  have her :
      (∑ r ∈ Finset.univ.erase p,
          pertWeight r.1 * Function.update u p t r * pertTermField r z σ) =
        ∑ r ∈ Finset.univ.erase p,
          pertWeight r.1 * Function.update u p 0 r * pertTermField r z σ :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr),
        Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  rw [h1, h0, her]; ring

private lemma hasDerivAt_genPertWeight_update_param {N : ℕ} {Ω₀ S : Type*}
    [Fintype S] [Nonempty S] (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool))
    (u : Fin N → ℝ) (p : Fin N) (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) (σ : S) (x : ℝ) :
    HasDerivAt
      (fun t ↦ genPertWeight H₀ restr (pertScale N) (Function.update u p t) q₀ z σ)
      (genPertWeight H₀ restr (pertScale N) (Function.update u p x) q₀ z σ *
        (pertScale N * pertWeight p.1 * pertTermField p z (restr σ) -
          ∑ σ' : S, genPertWeight H₀ restr (pertScale N) (Function.update u p x) q₀ z σ' *
            (pertScale N * pertWeight p.1 * pertTermField p z (restr σ')))) x := by
  let a : S → ℝ := fun τ ↦ pertScale N * pertWeight p.1 * pertTermField p z (restr τ)
  let b : S → ℝ := fun τ ↦
    H₀ q₀ τ + pertHamiltonian (pertScale N) (Function.update u p 0) z (restr τ)
  have hexp_eq (t : ℝ) (τ : S) :
      Real.exp (H₀ q₀ τ + pertHamiltonian (pertScale N) (Function.update u p t) z (restr τ)) =
        Real.exp (b τ + a τ * t) := by
    rw [genPertHamiltonian_update_param_eq]; congr 1; dsimp only [a, b]; ring
  have hnum (τ : S) :
      HasDerivAt (fun t ↦ Real.exp (b τ + a τ * t)) (Real.exp (b τ + a τ * x) * a τ) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ b τ + a τ * t) (a τ) x := by
      simpa using ((hasDerivAt_id x).const_mul (a τ)).const_add (b τ)
    simpa only [mul_comm] using hlin.exp
  have hden :
      HasDerivAt (fun t ↦ genPertPartition H₀ restr (pertScale N) (Function.update u p t) q₀ z)
        (∑ τ : S, Real.exp (b τ + a τ * x) * a τ) x := by
    have hfun : (fun t ↦ genPertPartition H₀ restr (pertScale N) (Function.update u p t) q₀ z) =
        fun t ↦ ∑ τ : S, Real.exp (b τ + a τ * t) := by
      ext t; rw [genPertPartition_def]; exact Finset.sum_congr rfl fun τ _ ↦ hexp_eq t τ
    rw [hfun]; exact HasDerivAt.fun_sum fun τ _ ↦ hnum τ
  have hnum_σ :
      HasDerivAt (fun t ↦ Real.exp (H₀ q₀ σ +
          pertHamiltonian (pertScale N) (Function.update u p t) z (restr σ)))
        (Real.exp (b σ + a σ * x) * a σ) x := by
    have hfun : (fun t ↦ Real.exp (H₀ q₀ σ +
          pertHamiltonian (pertScale N) (Function.update u p t) z (restr σ))) =
        fun t ↦ Real.exp (b σ + a σ * t) := funext fun t ↦ hexp_eq t σ
    rw [hfun]; exact hnum σ
  have hz_pos := genPertPartition_pos H₀ restr (pertScale N) (Function.update u p x) q₀ z
  have hdiv := hnum_σ.div hden hz_pos.ne'
  refine hdiv.congr_deriv ?_
  set Z := genPertPartition H₀ restr (pertScale N) (Function.update u p x) q₀ z
  have hw_eq (τ : S) :
      genPertWeight H₀ restr (pertScale N) (Function.update u p x) q₀ z τ =
        Real.exp (b τ + a τ * x) / Z := by
    change Real.exp _ / _ = _; rw [hexp_eq x τ]
  simp_rw [hw_eq, hexp_eq x σ, div_mul_eq_mul_div]
  rw [← Finset.sum_div]; dsimp only [a]; field_simp [hz_pos.ne']

lemma hasDerivAt_genPertTermMean_update {N : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool))
    (u : Fin N → ℝ) (p : Fin N) (q : Ω₀ × (PertSpinIdx N N → ℝ)) (t : ℝ) :
    HasDerivAt (fun s ↦ genPertTermMean H₀ restr (Function.update u p s) p q)
      (pertScale N * pertWeight p.1 * genPertTermVar H₀ restr (Function.update u p t) p q) t := by
  have hsum : HasDerivAt (fun s ↦ genPertTermMean H₀ restr (Function.update u p s) p q)
      (∑ σ : S, (genPertWeight H₀ restr (pertScale N) (Function.update u p t) q.1 q.2 σ *
          (pertScale N * pertWeight p.1 * pertTermField p q.2 (restr σ) -
            ∑ σ' : S, genPertWeight H₀ restr (pertScale N) (Function.update u p t) q.1 q.2 σ' *
              (pertScale N * pertWeight p.1 * pertTermField p q.2 (restr σ')))) *
          pertTermField p q.2 (restr σ)) t := by
    have hfun : (fun s ↦ genPertTermMean H₀ restr (Function.update u p s) p q) =
        fun s ↦ ∑ σ : S, genPertWeight H₀ restr (pertScale N) (Function.update u p s) q.1 q.2 σ *
          pertTermField p q.2 (restr σ) := rfl
    rw [hfun]
    exact HasDerivAt.fun_sum fun σ _ ↦
      (hasDerivAt_genPertWeight_update_param H₀ restr u p q.1 q.2 σ t).mul_const _
  refine hsum.congr_deriv ?_
  rw [genPertTermVar_def]
  let w : S → ℝ := fun σ ↦ genPertWeight H₀ restr (pertScale N) (Function.update u p t) q.1 q.2 σ
  let M : ℝ := genPertTermMean H₀ restr (Function.update u p t) p q
  have hM : ∑ σ : S, w σ * pertTermField p q.2 (restr σ) = M := rfl
  have hw1 : ∑ σ : S, w σ = 1 := sum_genPertWeight _ _ _ _ _ _
  have hinner : (∑ σ' : S, w σ' * (pertScale N * pertWeight p.1 * pertTermField p q.2 (restr σ'))) =
      pertScale N * pertWeight p.1 * M := by
    calc ∑ σ', w σ' * (pertScale N * pertWeight p.1 * pertTermField p q.2 (restr σ'))
        = pertScale N * pertWeight p.1 * ∑ σ', w σ' * pertTermField p q.2 (restr σ') := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ' _ ↦ by ring
      _ = pertScale N * pertWeight p.1 * M := by rw [hM]
  change (∑ σ : S, w σ * (pertScale N * pertWeight p.1 * pertTermField p q.2 (restr σ) -
        ∑ σ' : S, w σ' * (pertScale N * pertWeight p.1 * pertTermField p q.2 (restr σ'))) *
        pertTermField p q.2 (restr σ)) =
    pertScale N * pertWeight p.1 * ∑ σ : S, w σ * (pertTermField p q.2 (restr σ) - M) ^ 2
  simp_rw [hinner]
  have hL : (∑ σ : S, w σ * (pertScale N * pertWeight p.1 * pertTermField p q.2 (restr σ) -
        pertScale N * pertWeight p.1 * M) * pertTermField p q.2 (restr σ)) =
      pertScale N * pertWeight p.1 * ((∑ σ, w σ * pertTermField p q.2 (restr σ) ^ 2) - M ^ 2) := by
    calc ∑ σ : S, w σ * (pertScale N * pertWeight p.1 * pertTermField p q.2 (restr σ) -
            pertScale N * pertWeight p.1 * M) * pertTermField p q.2 (restr σ)
        = pertScale N * pertWeight p.1 * ∑ σ, (w σ * pertTermField p q.2 (restr σ) ^ 2 -
              M * (w σ * pertTermField p q.2 (restr σ))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
      _ = pertScale N * pertWeight p.1 * ((∑ σ, w σ * pertTermField p q.2 (restr σ) ^ 2) -
              M * ∑ σ, w σ * pertTermField p q.2 (restr σ)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = pertScale N * pertWeight p.1 *
            ((∑ σ, w σ * pertTermField p q.2 (restr σ) ^ 2) - M ^ 2) := by
          rw [hM, sq]
  have hR : (∑ σ : S, w σ * (pertTermField p q.2 (restr σ) - M) ^ 2) =
      (∑ σ, w σ * pertTermField p q.2 (restr σ) ^ 2) - M ^ 2 := by
    calc ∑ σ : S, w σ * (pertTermField p q.2 (restr σ) - M) ^ 2
        = ∑ σ, (w σ * pertTermField p q.2 (restr σ) ^ 2 -
            2 * M * (w σ * pertTermField p q.2 (restr σ)) + M ^ 2 * w σ) :=
          Finset.sum_congr rfl fun σ _ ↦ by ring
      _ = (∑ σ, w σ * pertTermField p q.2 (restr σ) ^ 2) -
            2 * M * (∑ σ, w σ * pertTermField p q.2 (restr σ)) + M ^ 2 * ∑ σ, w σ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ σ, w σ * pertTermField p q.2 (restr σ) ^ 2) - M ^ 2 := by rw [hM, hw1]; ring
  rw [hL, hR]

lemma genPertTermVar_nonneg {N : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool))
    (u : Fin N → ℝ) (p : Fin N) (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
    0 ≤ genPertTermVar H₀ restr u p q := by
  rw [genPertTermVar_def]
  exact Finset.sum_nonneg fun σ _ ↦ mul_nonneg (genPertWeight_nonneg _ _ _ _ _ _ _) (sq_nonneg _)

lemma monotone_genPertTermMean_update {N : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool))
    (u : Fin N → ℝ) (p : Fin N) (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
    Monotone (fun t ↦ genPertTermMean H₀ restr (Function.update u p t) p q) :=
  monotone_of_deriv_nonneg
    (fun t ↦ (hasDerivAt_genPertTermMean_update H₀ restr u p q t).differentiableAt)
    (fun t ↦ by
      rw [(hasDerivAt_genPertTermMean_update H₀ restr u p q t).deriv]
      exact mul_nonneg (mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.1))
        (genPertTermVar_nonneg H₀ restr _ p q))

private lemma genPertTermField_abs_le_B {N : ℕ} (p : Fin N)
    (q : PertSpinIdx N N → ℝ) (σ : Fin N → Bool) :
    |pertTermField p q σ| ≤
      (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ * ∑ α : Fin (p.1 + 1) → Fin N, |q ⟨p, α⟩| := by
  rw [pertTermField_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [abs_mul, Finset.abs_prod]; simp [abs_isingSpin]

lemma integrable_genPertFieldBound_sq {N : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (p : Fin N) :
    Integrable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
      ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
        ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|) ^ 2)
      (P₀.prod (pertCouplingMeasure N N)) := by
  have hz_mem (α : Fin (p.1 + 1) → Fin N) :
      MemLp (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦ |q.2 ⟨p, α⟩|) 2
        (P₀.prod (pertCouplingMeasure N N)) := by
    have hz : MemLp (fun z : PertSpinIdx N N → ℝ ↦ |z ⟨p, α⟩|) 2 (pertCouplingMeasure N N) := by
      have hmp := measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) ⟨p, α⟩
      have h2 := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).norm
      rw [pertCouplingMeasure_def]
      simpa [Function.comp_def, Real.norm_eq_abs] using h2.comp_measurePreserving hmp
    exact hz.comp_measurePreserving measurePreserving_snd
  have hsum_mem :
      MemLp (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
        (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
          ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|) 2
        (P₀.prod (pertCouplingMeasure N N)) := by
    have hsum := memLp_finsetSum' (Finset.univ : Finset (Fin (p.1 + 1) → Fin N))
      fun α _ ↦ hz_mem α
    have hsum' :
        MemLp (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦ ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|) 2
          (P₀.prod (pertCouplingMeasure N N)) := by
      rw [show (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
          ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|) =
          ∑ α : Fin (p.1 + 1) → Fin N, fun q ↦ |q.2 ⟨p, α⟩| by ext q; simp]
      exact hsum
    exact hsum'.const_mul _
  exact hsum_mem.integrable_sq

lemma genPertTermVar_le_bound_sq {N : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool))
    (u : Fin N → ℝ) (p : Fin N) (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
    genPertTermVar H₀ restr u p q ≤
      ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
        ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|) ^ 2 := by
  set B : ℝ := (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
    ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|
  set w : S → ℝ := fun σ ↦ genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ
  set M : ℝ := genPertTermMean H₀ restr u p q
  have hM : ∑ σ : S, w σ * pertTermField p q.2 (restr σ) = M := rfl
  have hw1 : ∑ σ : S, w σ = 1 := sum_genPertWeight _ _ _ _ _ _
  have hexp : genPertTermVar H₀ restr u p q =
      (∑ σ : S, w σ * pertTermField p q.2 (restr σ) ^ 2) - M ^ 2 := by
    rw [genPertTermVar_def]
    calc ∑ σ : S, w σ * (pertTermField p q.2 (restr σ) - M) ^ 2
        = ∑ σ, (w σ * pertTermField p q.2 (restr σ) ^ 2 -
            2 * M * (w σ * pertTermField p q.2 (restr σ)) + M ^ 2 * w σ) :=
          Finset.sum_congr rfl fun σ _ ↦ by ring
      _ = (∑ σ, w σ * pertTermField p q.2 (restr σ) ^ 2) -
            2 * M * (∑ σ, w σ * pertTermField p q.2 (restr σ)) + M ^ 2 * ∑ σ, w σ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ σ, w σ * pertTermField p q.2 (restr σ) ^ 2) - M ^ 2 := by rw [hM, hw1]; ring
  calc genPertTermVar H₀ restr u p q
      ≤ ∑ σ : S, w σ * pertTermField p q.2 (restr σ) ^ 2 := by rw [hexp]; linarith [sq_nonneg M]
    _ ≤ ∑ σ : S, w σ * B ^ 2 := by
        refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_
          (genPertWeight_nonneg _ _ _ _ _ _ _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (genPertTermField_abs_le_B p q.2 (restr σ)) 2
    _ = B ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]

lemma continuous_genPertTermMean_slice {N : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (p : Fin N)
    (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
    Continuous (fun u : Fin N → ℝ ↦ genPertTermMean H₀ restr u p q) := by
  simp_rw [genPertTermMean_def]
  exact continuous_finsetSum Finset.univ fun σ _ ↦
    (continuous_genPertWeight_u H₀ restr (pertScale N) q.1 q.2 σ).mul continuous_const

lemma continuous_genPertTermVar_slice {N : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (p : Fin N)
    (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
    Continuous (fun u : Fin N → ℝ ↦ genPertTermVar H₀ restr u p q) := by
  simp_rw [genPertTermVar_def]
  exact continuous_finsetSum Finset.univ fun σ _ ↦
    (continuous_genPertWeight_u H₀ restr (pertScale N) q.1 q.2 σ).mul
      ((continuous_const.sub (continuous_genPertTermMean_slice H₀ restr p q)).pow 2)

private lemma measurable_genPertTermVar_q {N : ℕ} {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    [Fintype S] (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (p : Fin N) (u : Fin N → ℝ) :
    Measurable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦ genPertTermVar H₀ restr u p q) := by
  simp_rw [genPertTermVar_def]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    (measurable_genPertWeight_qz H₀ hH₀ restr (pertScale N) u σ).mul
      ((((continuous_pertTermField p (restr σ)).measurable.comp measurable_snd).sub
        (measurable_genPertTermMean H₀ hH₀ restr u p)).pow_const 2)

private lemma measurable_genPertWeight_update_tq {N : ℕ} {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    [Fintype S] (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (u : Fin N → ℝ) (p : Fin N) (σ : S) :
    Measurable (fun x : ℝ × (Ω₀ × (PertSpinIdx N N → ℝ)) ↦
      genPertWeight H₀ restr (pertScale N) (Function.update u p x.1) x.2.1 x.2.2 σ) := by
  have hnum (τ : S) :
      Measurable (fun x : ℝ × (Ω₀ × (PertSpinIdx N N → ℝ)) ↦
        Real.exp (H₀ x.2.1 τ + pertHamiltonian (pertScale N)
          (Function.update u p x.1) x.2.2 (restr τ))) := by
    refine Real.continuous_exp.measurable.comp ?_
    have h1 : Measurable (fun x : ℝ × (Ω₀ × (PertSpinIdx N N → ℝ)) ↦ H₀ x.2.1 τ) :=
      (hH₀ τ).comp (measurable_fst.comp measurable_snd)
    have h2 : Measurable (fun x : ℝ × (Ω₀ × (PertSpinIdx N N → ℝ)) ↦
        pertHamiltonian (pertScale N) (Function.update u p x.1) x.2.2 (restr τ)) := by
      have heq : (fun x : ℝ × (Ω₀ × (PertSpinIdx N N → ℝ)) ↦
            pertHamiltonian (pertScale N) (Function.update u p x.1) x.2.2 (restr τ)) =
          fun x ↦ pertHamiltonian (pertScale N) (Function.update u p 0) x.2.2 (restr τ) +
            (pertScale N * pertWeight p.1 * pertTermField p x.2.2 (restr τ)) * x.1 :=
        funext fun x ↦ genPertHamiltonian_update_param_eq _ u p x.1 x.2.2 (restr τ)
      rw [heq]
      have h0 : Continuous (fun z : PertSpinIdx N N → ℝ ↦
          pertHamiltonian (pertScale N) (Function.update u p 0) z (restr τ)) := by
        simp_rw [pertHamiltonian_def]
        exact continuous_const.mul (continuous_finsetSum Finset.univ fun q _ ↦
          continuous_const.mul (continuous_pertTermField q (restr τ)))
      exact (h0.measurable.comp (measurable_snd.comp measurable_snd)).add
        ((measurable_const.mul ((continuous_pertTermField p (restr τ)).measurable.comp
          (measurable_snd.comp measurable_snd))).mul measurable_fst)
    exact h1.add h2
  exact (hnum σ).div (Finset.measurable_sum Finset.univ fun τ _ ↦ hnum τ)

private lemma measurable_genPertTermVar_update_tq {N : ℕ} {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    [Fintype S] (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (u : Fin N → ℝ) (p : Fin N) :
    Measurable (fun x : ℝ × (Ω₀ × (PertSpinIdx N N → ℝ)) ↦
      genPertTermVar H₀ restr (Function.update u p x.1) p x.2) := by
  have hm : Measurable (fun x : ℝ × (Ω₀ × (PertSpinIdx N N → ℝ)) ↦
      genPertTermMean H₀ restr (Function.update u p x.1) p x.2) := by
    simp_rw [genPertTermMean_def]
    exact Finset.measurable_sum Finset.univ fun σ _ ↦
      (measurable_genPertWeight_update_tq H₀ hH₀ restr u p σ).mul
        ((continuous_pertTermField p (restr σ)).measurable.comp
          (measurable_snd.comp measurable_snd))
  simp_rw [genPertTermVar_def]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    (measurable_genPertWeight_update_tq H₀ hH₀ restr u p σ).mul
      ((((continuous_pertTermField p (restr σ)).measurable.comp
        (measurable_snd.comp measurable_snd)).sub hm).pow_const 2)

private lemma continuous_function_update_param_gen {N : ℕ} (u : Fin N → ℝ) (p : Fin N) :
    Continuous (fun t : ℝ ↦ Function.update u p t) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j = p
  · rw [hj]; exact continuous_id.congr (fun t ↦ (Function.update_self p t u).symm)
  · exact continuous_const.congr (fun t ↦ (Function.update_of_ne hj t u).symm)

private lemma integral_genPertTermMean_update_sub_le {N : ℕ} (hN : 1 ≤ N)
    {Ω₀ S : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    [Fintype S] [Nonempty S] (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (u : Fin N → ℝ) (p : Fin N) :
    (∫ q, genPertTermMean H₀ restr (Function.update u p 2) p q
        ∂(P₀.prod (pertCouplingMeasure N N))) -
      (∫ q, genPertTermMean H₀ restr (Function.update u p 1) p q
        ∂(P₀.prod (pertCouplingMeasure N N))) ≤
      4 * (pertScale N * pertWeight p.1) := by
  rw [integral_genPertTermMean_eq hN P₀ H₀ hH₀ restr (Function.update u p 2) p,
    integral_genPertTermMean_eq hN P₀ H₀ hH₀ restr (Function.update u p 1) p,
    Function.update_self, Function.update_self]
  have hbnd1 (u' : Fin N → ℝ) :
      |∫ Q, (Q (0, 1) : ℝ) ^ (p.1 + 1)
          ∂(genPertOverlapLawAt N P₀ H₀ hH₀ restr u' : Measure OverlapArray)| ≤ 1 := by
    have h1 : |∫ Q, (Q (0, 1) : ℝ) ^ (p.1 + 1)
          ∂(genPertOverlapLawAt N P₀ H₀ hH₀ restr u' : Measure OverlapArray)| ≤
        ∫ Q, |(Q (0, 1) : ℝ) ^ (p.1 + 1)|
          ∂(genPertOverlapLawAt N P₀ H₀ hH₀ restr u' : Measure OverlapArray) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun Q : OverlapArray ↦ (Q (0, 1) : ℝ) ^ (p.1 + 1))
    refine h1.trans ((integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
      (integrable_const (1 : ℝ)) (.of_forall fun Q ↦ ?_)).trans_eq
      (by simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]))
    dsimp only; rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (Q (0, 1)).2)
  have h2 := abs_le.mp (hbnd1 (Function.update u p 2))
  have h1 := abs_le.mp (hbnd1 (Function.update u p 1))
  have hc : 0 ≤ pertScale N * pertWeight p.1 :=
    mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.1)
  have hup : 1 - ∫ Q, (Q (0, 1) : ℝ) ^ (p.1 + 1)
      ∂(genPertOverlapLawAt N P₀ H₀ hH₀ restr (Function.update u p 2) :
        Measure OverlapArray) ≤ 2 := by linarith
  have hlo : 0 ≤ 1 - ∫ Q, (Q (0, 1) : ℝ) ^ (p.1 + 1)
      ∂(genPertOverlapLawAt N P₀ H₀ hH₀ restr (Function.update u p 1) :
        Measure OverlapArray) := by linarith
  nlinarith

lemma integral_integral_genPertTermVar_le {N : ℕ} (hN : 1 ≤ N)
    {Ω₀ S : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    [Fintype S] [Nonempty S] (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (p : Fin N) :
    ∫ u, ∫ q, genPertTermVar H₀ restr u p q ∂(P₀.prod (pertCouplingMeasure N N))
      ∂pertParamMeasure N ≤ 4 := by
  let B : (Ω₀ × (PertSpinIdx N N → ℝ)) → ℝ := fun q ↦
    ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ * ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|) ^ 2
  have hB_int : Integrable B (P₀.prod (pertCouplingMeasure N N)) :=
    integrable_genPertFieldBound_sq P₀ p
  have hvar_int (u : Fin N → ℝ) :
      Integrable (genPertTermVar H₀ restr u p) (P₀.prod (pertCouplingMeasure N N)) :=
    hB_int.mono' (measurable_genPertTermVar_q H₀ hH₀ restr p u).aestronglyMeasurable
      (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (genPertTermVar_nonneg H₀ restr u p q)]
        exact genPertTermVar_le_bound_sq H₀ restr u p q)
  have hG_int : Integrable (fun u : Fin N → ℝ ↦
      ∫ q, genPertTermVar H₀ restr u p q ∂(P₀.prod (pertCouplingMeasure N N)))
      (pertParamMeasure N) := by
    have hcont : Continuous (fun u : Fin N → ℝ ↦
        ∫ q, genPertTermVar H₀ restr u p q ∂(P₀.prod (pertCouplingMeasure N N))) :=
      continuous_of_dominated (F := fun u q ↦ genPertTermVar H₀ restr u p q)
        (fun u ↦ (measurable_genPertTermVar_q H₀ hH₀ restr p u).aestronglyMeasurable)
        (fun u ↦ .of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (genPertTermVar_nonneg H₀ restr u p q)]
          exact genPertTermVar_le_bound_sq H₀ restr u p q)
        hB_int (.of_forall (continuous_genPertTermVar_slice H₀ restr p))
    exact Integrable.of_bound hcont.aestronglyMeasurable
      (∫ q, B q ∂(P₀.prod (pertCouplingMeasure N N))) (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (integral_nonneg fun q ↦ genPertTermVar_nonneg H₀ restr u p q)]
        exact integral_mono (hvar_int u) hB_int (genPertTermVar_le_bound_sq H₀ restr u p))
  have hG_int' : Integrable (fun u : Fin N → ℝ ↦
      ∫ q, genPertTermVar H₀ restr u p q ∂(P₀.prod (pertCouplingMeasure N N)))
      (Measure.pi fun _ : Fin N ↦ pertUnifMeasure) := by
    rwa [← pertParamMeasure_def]
  rw [pertParamMeasure_def, ← TauCeti.integral_integral_update_pi
    (fun _ : Fin N ↦ pertUnifMeasure) p hG_int']
  have hinner_le (u : Fin N → ℝ) :
      ∫ t, (∫ q, genPertTermVar H₀ restr (Function.update u p t) p q
          ∂(P₀.prod (pertCouplingMeasure N N))) ∂pertUnifMeasure ≤ 4 := by
    have hprod_int :
        Integrable (fun x : ℝ × (Ω₀ × (PertSpinIdx N N → ℝ)) ↦
            genPertTermVar H₀ restr (Function.update u p x.1) p x.2)
          (pertUnifMeasure.prod (P₀.prod (pertCouplingMeasure N N))) :=
      (hB_int.comp_snd pertUnifMeasure).mono'
        (measurable_genPertTermVar_update_tq H₀ hH₀ restr u p).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (genPertTermVar_nonneg H₀ restr _ p x.2)]
          exact genPertTermVar_le_bound_sq H₀ restr _ p x.2)
    rw [← integral_prod
      (fun x : ℝ × (Ω₀ × (PertSpinIdx N N → ℝ)) ↦
        genPertTermVar H₀ restr (Function.update u p x.1) p x.2) hprod_int,
      integral_prod_symm _ hprod_int]
    have hftc (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
        pertScale N * pertWeight p.1 *
            ∫ t, genPertTermVar H₀ restr (Function.update u p t) p q ∂pertUnifMeasure =
          genPertTermMean H₀ restr (Function.update u p 2) p q -
            genPertTermMean H₀ restr (Function.update u p 1) p q := by
      rw [pertUnifMeasure_def, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_genPertTermMean_update H₀ restr u p q t) ?_
      have hcont : Continuous (fun t ↦ pertScale N * pertWeight p.1 *
          genPertTermVar H₀ restr (Function.update u p t) p q) :=
        continuous_const.mul ((continuous_genPertTermVar_slice H₀ restr p q).comp
          (continuous_function_update_param_gen u p))
      exact hcont.intervalIntegrable 1 2
    have hq_int : Integrable (fun q ↦
        ∫ t, genPertTermVar H₀ restr (Function.update u p t) p q ∂pertUnifMeasure)
        (P₀.prod (pertCouplingMeasure N N)) := hprod_int.integral_prod_right
    have hc_pos : 0 < pertScale N * pertWeight p.1 := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hs : 0 < pertScale N := Real.rpow_pos_of_pos hNpos _
      have hw : 0 < pertWeight p.1 := by change 0 < ((2 : ℝ) ^ (p.1 + 1))⁻¹; positivity
      exact mul_pos hs hw
    have hmul_le :
        pertScale N * pertWeight p.1 *
            (∫ q, ∫ t, genPertTermVar H₀ restr (Function.update u p t) p q
              ∂pertUnifMeasure ∂(P₀.prod (pertCouplingMeasure N N))) ≤
          4 * (pertScale N * pertWeight p.1) := by
      rw [← integral_const_mul]
      calc (∫ q, pertScale N * pertWeight p.1 *
            ∫ t, genPertTermVar H₀ restr (Function.update u p t) p q ∂pertUnifMeasure
              ∂(P₀.prod (pertCouplingMeasure N N)))
          = ∫ q, (genPertTermMean H₀ restr (Function.update u p 2) p q -
              genPertTermMean H₀ restr (Function.update u p 1) p q)
              ∂(P₀.prod (pertCouplingMeasure N N)) :=
            integral_congr_ae (.of_forall hftc)
        _ = (∫ q, genPertTermMean H₀ restr (Function.update u p 2) p q
              ∂(P₀.prod (pertCouplingMeasure N N))) -
              (∫ q, genPertTermMean H₀ restr (Function.update u p 1) p q
                ∂(P₀.prod (pertCouplingMeasure N N))) :=
            integral_sub (integrable_genPertTermMean P₀ H₀ hH₀ restr (Function.update u p 2) p)
              (integrable_genPertTermMean P₀ H₀ hH₀ restr (Function.update u p 1) p)
        _ ≤ 4 * (pertScale N * pertWeight p.1) :=
            integral_genPertTermMean_update_sub_le hN P₀ H₀ hH₀ restr u p
    nlinarith
  have houter_int : Integrable (fun u : Fin N → ℝ ↦
      ∫ t, ∫ q, genPertTermVar H₀ restr (Function.update u p t) p q
        ∂(P₀.prod (pertCouplingMeasure N N)) ∂pertUnifMeasure)
      (Measure.pi fun _ : Fin N ↦ pertUnifMeasure) := by
    have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin N ↦ pertUnifMeasure) p
    have hG' : Integrable (fun u ↦ ∫ q, genPertTermVar H₀ restr u p q
        ∂(P₀.prod (pertCouplingMeasure N N))) (Measure.pi fun _ : Fin N ↦ pertUnifMeasure) := by
      rwa [← pertParamMeasure_def]
    exact (hmp.integrable_comp_of_integrable hG').integral_prod_left
  exact (integral_mono_of_nonneg (.of_forall fun u ↦ integral_nonneg fun t ↦
      integral_nonneg fun q ↦ genPertTermVar_nonneg H₀ restr _ p q)
    (integrable_const (4 : ℝ)) (.of_forall hinner_le)).trans_eq
    (by simp only [integral_const, probReal_univ, smul_eq_mul, one_mul])

lemma integral_integral_sqrt_genPertTermVar_le {N : ℕ} (hN : 1 ≤ N)
    {Ω₀ S : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    [Fintype S] [Nonempty S] (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (p : Fin N) :
    ∫ u, ∫ q, Real.sqrt (genPertTermVar H₀ restr u p q)
      ∂(P₀.prod (pertCouplingMeasure N N)) ∂pertParamMeasure N ≤ 2 := by
  let B0 : (Ω₀ × (PertSpinIdx N N → ℝ)) → ℝ := fun q ↦
    (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ * ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|
  have hB_sq_int : Integrable (fun q ↦ B0 q ^ 2) (P₀.prod (pertCouplingMeasure N N)) :=
    integrable_genPertFieldBound_sq P₀ p
  have hsqrt_le' {y : ℝ} (hy : 0 ≤ y) : Real.sqrt y ≤ y / 4 + 1 := by
    nlinarith [sq_nonneg (Real.sqrt y - 2), Real.mul_self_sqrt hy]
  have hvar_int (u : Fin N → ℝ) :
      Integrable (genPertTermVar H₀ restr u p) (P₀.prod (pertCouplingMeasure N N)) :=
    hB_sq_int.mono' (measurable_genPertTermVar_q H₀ hH₀ restr p u).aestronglyMeasurable
      (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (genPertTermVar_nonneg H₀ restr u p q)]
        exact genPertTermVar_le_bound_sq H₀ restr u p q)
  have hsqrt_var_int (u : Fin N → ℝ) :
      Integrable (fun q ↦ Real.sqrt (genPertTermVar H₀ restr u p q))
        (P₀.prod (pertCouplingMeasure N N)) :=
    ((hB_sq_int.div_const 4).add (integrable_const (1 : ℝ))).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        (measurable_genPertTermVar_q H₀ hH₀ restr p u).aestronglyMeasurable)
      (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (hsqrt_le' (genPertTermVar_nonneg H₀ restr u p q)).trans
          (add_le_add (div_le_div_of_nonneg_right (genPertTermVar_le_bound_sq H₀ restr u p q)
            (by norm_num)) le_rfl))
  have houter_var_int : Integrable (fun u : Fin N → ℝ ↦
      ∫ q, genPertTermVar H₀ restr u p q ∂(P₀.prod (pertCouplingMeasure N N)))
      (pertParamMeasure N) := by
    have hcont : Continuous (fun u : Fin N → ℝ ↦
        ∫ q, genPertTermVar H₀ restr u p q ∂(P₀.prod (pertCouplingMeasure N N))) :=
      continuous_of_dominated (F := fun u q ↦ genPertTermVar H₀ restr u p q)
        (fun u ↦ (measurable_genPertTermVar_q H₀ hH₀ restr p u).aestronglyMeasurable)
        (fun u ↦ .of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (genPertTermVar_nonneg H₀ restr u p q)]
          exact genPertTermVar_le_bound_sq H₀ restr u p q)
        hB_sq_int (.of_forall (continuous_genPertTermVar_slice H₀ restr p))
    exact Integrable.of_bound hcont.aestronglyMeasurable
      (∫ q, B0 q ^ 2 ∂(P₀.prod (pertCouplingMeasure N N))) (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (integral_nonneg fun q ↦ genPertTermVar_nonneg H₀ restr u p q)]
        exact integral_mono (hvar_int u) hB_sq_int (genPertTermVar_le_bound_sq H₀ restr u p))
  have houter_sqrt_int : Integrable (fun u : Fin N → ℝ ↦
      ∫ q, Real.sqrt (genPertTermVar H₀ restr u p q) ∂(P₀.prod (pertCouplingMeasure N N)))
      (pertParamMeasure N) := by
    have hcont : Continuous (fun u : Fin N → ℝ ↦
        ∫ q, Real.sqrt (genPertTermVar H₀ restr u p q) ∂(P₀.prod (pertCouplingMeasure N N))) :=
      continuous_of_dominated (F := fun u q ↦ Real.sqrt (genPertTermVar H₀ restr u p q))
        (fun u ↦ Real.continuous_sqrt.comp_aestronglyMeasurable
          (measurable_genPertTermVar_q H₀ hH₀ restr p u).aestronglyMeasurable)
        (fun u ↦ .of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact (hsqrt_le' (genPertTermVar_nonneg H₀ restr u p q)).trans
            (add_le_add (div_le_div_of_nonneg_right (genPertTermVar_le_bound_sq H₀ restr u p q)
              (by norm_num)) le_rfl))
        ((hB_sq_int.div_const 4).add (integrable_const (1 : ℝ)))
        (.of_forall fun q ↦ (continuous_genPertTermVar_slice H₀ restr p q).sqrt)
    exact ((houter_var_int.div_const 4).add (integrable_const (1 : ℝ))).mono'
      hcont.aestronglyMeasurable (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun q ↦ Real.sqrt_nonneg _)]
        calc ∫ q, Real.sqrt (genPertTermVar H₀ restr u p q) ∂(P₀.prod (pertCouplingMeasure N N))
            ≤ ∫ q, (genPertTermVar H₀ restr u p q / 4 + 1) ∂(P₀.prod (pertCouplingMeasure N N)) :=
              integral_mono (hsqrt_var_int u) ((hvar_int u |>.div_const 4).add (integrable_const 1))
                (fun q ↦ hsqrt_le' (genPertTermVar_nonneg H₀ restr u p q))
          _ = (∫ q, genPertTermVar H₀ restr u p q
                  ∂(P₀.prod (pertCouplingMeasure N N))) / 4 + 1 := by
              rw [integral_add ((hvar_int u).div_const 4) (integrable_const 1),
                integral_div, integral_const, probReal_univ, smul_eq_mul, mul_one])
  calc ∫ u, ∫ q, Real.sqrt (genPertTermVar H₀ restr u p q)
          ∂(P₀.prod (pertCouplingMeasure N N)) ∂pertParamMeasure N
      ≤ ∫ u, ((∫ q, genPertTermVar H₀ restr u p q ∂(P₀.prod (pertCouplingMeasure N N))) / 4 + 1)
          ∂pertParamMeasure N := by
        refine integral_mono houter_sqrt_int ((houter_var_int.div_const 4).add (integrable_const 1))
          fun u ↦ ?_
        calc ∫ q, Real.sqrt (genPertTermVar H₀ restr u p q) ∂(P₀.prod (pertCouplingMeasure N N))
            ≤ ∫ q, (genPertTermVar H₀ restr u p q / 4 + 1) ∂(P₀.prod (pertCouplingMeasure N N)) :=
              integral_mono (hsqrt_var_int u) ((hvar_int u |>.div_const 4).add (integrable_const 1))
                (fun q ↦ hsqrt_le' (genPertTermVar_nonneg H₀ restr u p q))
          _ = (∫ q, genPertTermVar H₀ restr u p q
                  ∂(P₀.prod (pertCouplingMeasure N N))) / 4 + 1 := by
              rw [integral_add ((hvar_int u).div_const 4) (integrable_const 1),
                integral_div, integral_const, probReal_univ, smul_eq_mul, mul_one]
    _ = (∫ u, ∫ q, genPertTermVar H₀ restr u p q ∂(P₀.prod (pertCouplingMeasure N N))
          ∂pertParamMeasure N) / 4 + 1 := by
        rw [integral_add (houter_var_int.div_const 4) (integrable_const 1),
          integral_div, integral_const, probReal_univ, smul_eq_mul, mul_one]
    _ ≤ 4 / 4 + 1 := by linarith [integral_integral_genPertTermVar_le hN P₀ H₀ hH₀ restr p]
    _ = 2 := by norm_num

end GenQuenchedVariance

section GenPoincareFluctuation

private lemma hasDerivAt_logGenPertPartition_update {N : ℕ} {Ω₀ S : Type*}
    [Fintype S] [Nonempty S] (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool))
    (u : Fin N → ℝ) (p : Fin N) (q : Ω₀ × (PertSpinIdx N N → ℝ)) (t : ℝ) :
    HasDerivAt
      (fun s ↦ Real.log (genPertPartition H₀ restr (pertScale N) (Function.update u p s) q.1 q.2))
      (pertScale N * pertWeight p.1 * genPertTermMean H₀ restr (Function.update u p t) p q) t := by
  let a : S → ℝ := fun τ ↦ pertScale N * pertWeight p.1 * pertTermField p q.2 (restr τ)
  let b : S → ℝ := fun τ ↦
    H₀ q.1 τ + pertHamiltonian (pertScale N) (Function.update u p 0) q.2 (restr τ)
  have hexp_eq (s : ℝ) (τ : S) :
      Real.exp (H₀ q.1 τ + pertHamiltonian (pertScale N) (Function.update u p s) q.2 (restr τ)) =
        Real.exp (b τ + a τ * s) := by
    rw [genPertHamiltonian_update_param_eq]; congr 1; dsimp only [a, b]; ring
  have hnum (τ : S) :
      HasDerivAt (fun s ↦ Real.exp (b τ + a τ * s)) (Real.exp (b τ + a τ * t) * a τ) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ b τ + a τ * s) (a τ) t := by
      simpa using ((hasDerivAt_id t).const_mul (a τ)).const_add (b τ)
    simpa only [mul_comm] using hlin.exp
  have hZ :
      HasDerivAt (fun s ↦ genPertPartition H₀ restr (pertScale N)
          (Function.update u p s) q.1 q.2)
        (∑ τ : S, Real.exp (b τ + a τ * t) * a τ) t := by
    have hfun : (fun s ↦ genPertPartition H₀ restr (pertScale N)
          (Function.update u p s) q.1 q.2) =
        fun s ↦ ∑ τ : S, Real.exp (b τ + a τ * s) := by
      ext s; rw [genPertPartition_def]; exact Finset.sum_congr rfl fun τ _ ↦ hexp_eq s τ
    rw [hfun]; exact HasDerivAt.fun_sum fun τ _ ↦ hnum τ
  have hZ_pos := genPertPartition_pos H₀ restr (pertScale N) (Function.update u p t) q.1 q.2
  refine (hZ.log hZ_pos.ne').congr_deriv ?_
  rw [genPertTermMean_def]
  calc (∑ τ : S, Real.exp (b τ + a τ * t) * a τ) /
        genPertPartition H₀ restr (pertScale N) (Function.update u p t) q.1 q.2
      = ∑ τ : S, (Real.exp (b τ + a τ * t) /
          genPertPartition H₀ restr (pertScale N) (Function.update u p t) q.1 q.2) * a τ := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun τ _ ↦ by ring
    _ = ∑ τ : S,
          genPertWeight H₀ restr (pertScale N) (Function.update u p t) q.1 q.2 τ * a τ := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        congr 1; change Real.exp (b τ + a τ * t) / _ = Real.exp _ / _; rw [hexp_eq t τ]
    _ = pertScale N * pertWeight p.1 * ∑ τ : S,
          genPertWeight H₀ restr (pertScale N) (Function.update u p t) q.1 q.2 τ *
            pertTermField p q.2 (restr τ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ by dsimp only [a]; ring

private lemma integral_abs_sub_integral_le_sqrt_variance_gen {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ∂μ ≤ Real.sqrt (variance X μ) := by
  set m : ℝ := ∫ ω', X ω' ∂μ
  set d : ℝ := ∫ ω, |X ω - m| ∂μ
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hY : Integrable (fun ω ↦ |X ω - m|) μ := (hX1.sub (integrable_const m)).abs
  have hY_sq : Integrable (fun ω ↦ |X ω - m| ^ 2) μ := by
    simpa only [sq_abs, Pi.sub_apply] using (hX.sub (memLp_const m)).integrable_sq
  have hsq_nn : 0 ≤ ∫ ω, (|X ω - m| - d) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hexpand : ∫ ω, (|X ω - m| - d) ^ 2 ∂μ = (∫ ω, (X ω - m) ^ 2 ∂μ) - d ^ 2 := by
    have hfun : (fun ω ↦ (|X ω - m| - d) ^ 2) =
        fun ω ↦ (|X ω - m| ^ 2 - 2 * d * |X ω - m|) + d ^ 2 := funext fun _ ↦ by ring
    rw [hfun, integral_add (f := fun ω ↦ |X ω - m| ^ 2 - 2 * d * |X ω - m|)
        (g := fun _ ↦ d ^ 2) (hY_sq.sub (hY.const_mul (2 * d))) (integrable_const (d ^ 2)),
      integral_sub (f := fun ω ↦ |X ω - m| ^ 2) (g := fun ω ↦ 2 * d * |X ω - m|)
        hY_sq (hY.const_mul (2 * d)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    simp_rw [sq_abs]
    change (∫ ω, (X ω - m) ^ 2 ∂μ) - 2 * d * d + d ^ 2 = (∫ ω, (X ω - m) ^ 2 ∂μ) - d ^ 2
    ring
  have hvar_eq : variance X μ = ∫ ω, (X ω - m) ^ 2 ∂μ :=
    variance_eq_integral hX.aemeasurable
  rw [hexpand, ← hvar_eq] at hsq_nn
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma integral_integral_abs_genPertTermMean_sub_le {N : ℕ} (hN : 1 ≤ N)
    {Ω₀ S : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    [Fintype S] [Nonempty S] (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (K : ℝ)
    (hvar : ∀ u : Fin N → ℝ, (∀ r : Fin N, |u r| ≤ 3) →
      MemLp (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
          Real.log (genPertPartition H₀ restr (pertScale N) u q.1 q.2))
        2 (P₀.prod (pertCouplingMeasure N N)) ∧
      variance (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
          Real.log (genPertPartition H₀ restr (pertScale N) u q.1 q.2))
        (P₀.prod (pertCouplingMeasure N N)) ≤ K * (N : ℝ))
    (p : Fin N) :
    pertScale N * pertWeight p.1 *
        ∫ u, ∫ q, |genPertTermMean H₀ restr u p q -
          ∫ q', genPertTermMean H₀ restr u p q' ∂(P₀.prod (pertCouplingMeasure N N))|
          ∂(P₀.prod (pertCouplingMeasure N N)) ∂pertParamMeasure N ≤
      4 * Real.sqrt (max K 0 * (N : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 8) +
        24 * (N : ℝ) ^ (-(1 : ℝ) / 8) * (pertScale N * pertWeight p.1) ^ 2 := by
  set c_p : ℝ := pertScale N * pertWeight p.1
  have hc_nn : 0 ≤ c_p := mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.1)
  let B0 : (Ω₀ × (PertSpinIdx N N → ℝ)) → ℝ := fun q ↦
    (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ * ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|
  have hB0_int : Integrable B0 (P₀.prod (pertCouplingMeasure N N)) :=
    integrable_genPertFieldBound_one P₀ p
  let E_mean : (Fin N → ℝ) → ℝ :=
    fun u ↦ ∫ q', genPertTermMean H₀ restr u p q' ∂(P₀.prod (pertCouplingMeasure N N))
  have hE_mean_cont : Continuous E_mean :=
    continuous_of_dominated (F := fun u q ↦ genPertTermMean H₀ restr u p q)
      (fun u ↦ (measurable_genPertTermMean H₀ hH₀ restr u p).aestronglyMeasurable)
      (fun u ↦ .of_forall fun q ↦ by
        rw [Real.norm_eq_abs]; exact genPertTermMean_abs_le_B0 H₀ restr u p q)
      hB0_int (.of_forall (continuous_genPertTermMean_slice H₀ restr p))
  have hE_bdd (u : Fin N → ℝ) :
      |E_mean u| ≤ ∫ q', B0 q' ∂(P₀.prod (pertCouplingMeasure N N)) := by
    have h1 : |E_mean u| ≤
        ∫ q', |genPertTermMean H₀ restr u p q'| ∂(P₀.prod (pertCouplingMeasure N N)) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun q' ↦ genPertTermMean H₀ restr u p q')
    exact h1.trans (integral_mono (integrable_genPertTermMean P₀ H₀ hH₀ restr u p).abs hB0_int
      (genPertTermMean_abs_le_B0 H₀ restr u p))
  let fluc : (Fin N → ℝ) → ℝ := fun u ↦
    ∫ q, |genPertTermMean H₀ restr u p q - E_mean u| ∂(P₀.prod (pertCouplingMeasure N N))
  have hfluc_cont : Continuous fluc := by
    refine continuous_of_dominated
      (F := fun u q ↦ |genPertTermMean H₀ restr u p q - E_mean u|)
      (fun u ↦ continuous_abs.comp_aestronglyMeasurable
        ((measurable_genPertTermMean H₀ hH₀ restr u p).aestronglyMeasurable.sub
          aestronglyMeasurable_const))
      (fun u ↦ .of_forall fun q ↦ ?_)
      (hB0_int.add (integrable_const (∫ q', B0 q' ∂(P₀.prod (pertCouplingMeasure N N)))))
      (.of_forall fun q ↦
        ((continuous_genPertTermMean_slice H₀ restr p q).sub hE_mean_cont).abs)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (add_le_add (genPertTermMean_abs_le_B0 H₀ restr u p q) (hE_bdd u))
  have hfluc_bnd (u : Fin N → ℝ) :
      fluc u ≤ 2 * ∫ q', B0 q' ∂(P₀.prod (pertCouplingMeasure N N)) := by
    have h1 (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
        |genPertTermMean H₀ restr u p q - E_mean u| ≤
          B0 q + ∫ q', B0 q' ∂(P₀.prod (pertCouplingMeasure N N)) :=
      (abs_sub _ _).trans (add_le_add (genPertTermMean_abs_le_B0 H₀ restr u p q) (hE_bdd u))
    calc ∫ q, |genPertTermMean H₀ restr u p q - E_mean u| ∂(P₀.prod (pertCouplingMeasure N N))
        ≤ ∫ q, (B0 q + ∫ q', B0 q' ∂(P₀.prod (pertCouplingMeasure N N)))
            ∂(P₀.prod (pertCouplingMeasure N N)) :=
          integral_mono ((integrable_genPertTermMean P₀ H₀ hH₀ restr u p).sub
              (integrable_const _)).abs (hB0_int.add (integrable_const _)) h1
      _ = 2 * ∫ q', B0 q' ∂(P₀.prod (pertCouplingMeasure N N)) := by
          rw [integral_add hB0_int (integrable_const _), integral_const, probReal_univ, one_smul]
          ring
  have hfluc_int : Integrable fluc (pertParamMeasure N) :=
    Integrable.of_bound hfluc_cont.aestronglyMeasurable
      (2 * ∫ q', B0 q' ∂(P₀.prod (pertCouplingMeasure N N)))
      (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        exact hfluc_bnd u)
  set ε : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 8)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hNpos _
  have hε_le_one : ε ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hN) (by norm_num)
  have hε_inv : ε⁻¹ = (N : ℝ) ^ ((1 : ℝ) / 8) := by
    rw [← Real.rpow_neg hNpos.le]; congr 1; norm_num
  have hinner_u (u : Fin N → ℝ) (hu : ∀ r : Fin N, u r ∈ Set.Icc (1 : ℝ) 2) :
      c_p * ∫ t, fluc (Function.update u p t) ∂pertUnifMeasure ≤
        4 * Real.sqrt (max K 0 * (N : ℝ)) / ε + 24 * ε * c_p ^ 2 := by
    let φ : ℝ → ℝ := fun s ↦ E_mean (Function.update u p s)
    have hφ_cont : Continuous φ := hE_mean_cont.comp (continuous_function_update_param_gen u p)
    have hφ_bnd (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 3) : |φ s| ≤ 6 * c_p := by
      dsimp only [φ, E_mean]
      rw [integral_genPertTermMean_eq hN P₀ H₀ hH₀ restr (Function.update u p s) p,
        Function.update_self]
      have hint_bnd :
          |∫ Q, (Q (0, 1) : ℝ) ^ (p.1 + 1)
              ∂(genPertOverlapLawAt N P₀ H₀ hH₀ restr (Function.update u p s) :
                Measure OverlapArray)| ≤ 1 := by
        have h1 : |∫ Q, (Q (0, 1) : ℝ) ^ (p.1 + 1)
              ∂(genPertOverlapLawAt N P₀ H₀ hH₀ restr (Function.update u p s) :
                Measure OverlapArray)| ≤
            ∫ Q, |(Q (0, 1) : ℝ) ^ (p.1 + 1)|
              ∂(genPertOverlapLawAt N P₀ H₀ hH₀ restr (Function.update u p s) :
                Measure OverlapArray) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun Q : OverlapArray ↦ (Q (0, 1) : ℝ) ^ (p.1 + 1))
        refine h1.trans ((integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const (1 : ℝ)) (.of_forall fun Q ↦ ?_)).trans_eq
          (by simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]))
        dsimp only; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (Q (0, 1)).2)
      rw [abs_mul, abs_mul, abs_of_nonneg hc_nn]
      have hs_abs : |s| ≤ 3 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      have h1_abs : |1 - ∫ Q, (Q (0, 1) : ℝ) ^ (p.1 + 1)
          ∂(genPertOverlapLawAt N P₀ H₀ hH₀ restr (Function.update u p s) :
            Measure OverlapArray)| ≤ 2 :=
        (abs_sub _ _).trans (by rw [abs_one]; linarith)
      calc c_p * |s| * |1 - _|
          ≤ c_p * 3 * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hs_abs hc_nn) h1_abs
            (abs_nonneg _) (by positivity)
        _ = 6 * c_p := by ring
    let F : (Fin N → ℝ) → (Ω₀ × (PertSpinIdx N N → ℝ)) → ℝ :=
      fun v q ↦ Real.log (genPertPartition H₀ restr (pertScale N) v q.1 q.2)
    have hpt_t (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) 2) :
        c_p * fluc (Function.update u p t) ≤
          4 * Real.sqrt (max K 0 * (N : ℝ)) / ε + c_p * (φ (t + ε) - φ (t - ε)) := by
      let u0 := Function.update u p t
      let up := Function.update u p (t + ε)
      let um := Function.update u p (t - ε)
      have hub (s : ℝ) (hs : |s| ≤ 3) : ∀ r : Fin N, |Function.update u p s r| ≤ 3 := fun r ↦ by
        by_cases hr : r = p
        · rw [hr]; simpa [Function.update_self] using hs
        · rw [Function.update_of_ne hr]
          exact abs_le.mpr ⟨by linarith [(hu r).1], by linarith [(hu r).2]⟩
      have hv0 := hvar u0 (hub t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      have hvp := hvar up (hub (t + ε) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      have hvm := hvar um (hub (t - ε) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      have hF0_int : Integrable (F u0) (P₀.prod (pertCouplingMeasure N N)) :=
        hv0.1.integrable one_le_two
      have hFp_int : Integrable (F up) (P₀.prod (pertCouplingMeasure N N)) :=
        hvp.1.integrable one_le_two
      have hFm_int : Integrable (F um) (P₀.prod (pertCouplingMeasure N N)) :=
        hvm.1.integrable one_le_two
      have hmvt_q (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
          ε * (c_p * genPertTermMean H₀ restr u0 p q) ≤ F up q - F u0 q ∧
          F up q - F u0 q ≤ ε * (c_p * genPertTermMean H₀ restr up p q) ∧
          ε * (c_p * genPertTermMean H₀ restr um p q) ≤ F u0 q - F um q ∧
          F u0 q - F um q ≤ ε * (c_p * genPertTermMean H₀ restr u0 p q) := by
        have hcont_m : Continuous (fun s : ℝ ↦
              c_p * genPertTermMean H₀ restr (Function.update u p s) p q) :=
          continuous_const.mul (continuous_iff_continuousAt.mpr fun s ↦
            (hasDerivAt_genPertTermMean_update H₀ restr u p q s).continuousAt)
        have hftc_p : F up q - F u0 q =
            ∫ s in t..(t + ε), c_p * genPertTermMean H₀ restr (Function.update u p s) p q :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ hasDerivAt_logGenPertPartition_update H₀ restr u p q s)
            (hcont_m.intervalIntegrable t (t + ε))).symm
        have hftc_m : F u0 q - F um q =
            ∫ s in (t - ε)..t, c_p * genPertTermMean H₀ restr (Function.update u p s) p q :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ hasDerivAt_logGenPertPartition_update H₀ restr u p q s)
            (hcont_m.intervalIntegrable (t - ε) t)).symm
        have hmono := monotone_genPertTermMean_update H₀ restr u p q
        have htp : t ≤ t + ε := by linarith
        have htm : t - ε ≤ t := by linarith
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hftc_p, show ε * (c_p * genPertTermMean H₀ restr u0 p q) =
              ∫ _s in t..(t + ε), c_p * genPertTermMean H₀ restr u0 p q by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
          exact intervalIntegral.integral_mono_on htp intervalIntegrable_const
            (hcont_m.intervalIntegrable t (t + ε)) fun s hs ↦
              mul_le_mul_of_nonneg_left (hmono hs.1) hc_nn
        · rw [hftc_p, show ε * (c_p * genPertTermMean H₀ restr up p q) =
              ∫ _s in t..(t + ε), c_p * genPertTermMean H₀ restr up p q by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
          exact intervalIntegral.integral_mono_on htp (hcont_m.intervalIntegrable t (t + ε))
            intervalIntegrable_const fun s hs ↦ mul_le_mul_of_nonneg_left (hmono hs.2) hc_nn
        · rw [hftc_m, show ε * (c_p * genPertTermMean H₀ restr um p q) =
              ∫ _s in (t - ε)..t, c_p * genPertTermMean H₀ restr um p q by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
          exact intervalIntegral.integral_mono_on htm intervalIntegrable_const
            (hcont_m.intervalIntegrable (t - ε) t) fun s hs ↦
              mul_le_mul_of_nonneg_left (hmono hs.1) hc_nn
        · rw [hftc_m, show ε * (c_p * genPertTermMean H₀ restr u0 p q) =
              ∫ _s in (t - ε)..t, c_p * genPertTermMean H₀ restr u0 p q by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
          exact intervalIntegral.integral_mono_on htm (hcont_m.intervalIntegrable (t - ε) t)
            intervalIntegrable_const fun s hs ↦ mul_le_mul_of_nonneg_left (hmono hs.2) hc_nn
      set EF0 : ℝ := ∫ q', F u0 q' ∂(P₀.prod (pertCouplingMeasure N N))
      set EFp : ℝ := ∫ q', F up q' ∂(P₀.prod (pertCouplingMeasure N N))
      set EFm : ℝ := ∫ q', F um q' ∂(P₀.prod (pertCouplingMeasure N N))
      set EA : ℝ := (EFp - EF0) / ε
      set EB : ℝ := (EF0 - EFm) / ε
      have hM0_int := integrable_genPertTermMean P₀ H₀ hH₀ restr u0 p
      have hMp_int := integrable_genPertTermMean P₀ H₀ hH₀ restr up p
      have hMm_int := integrable_genPertTermMean P₀ H₀ hH₀ restr um p
      have hEA_ge : c_p * φ t ≤ EA := by
        have hle := integral_mono (hM0_int.const_mul (ε * c_p)) (hFp_int.sub hF0_int) fun q ↦ by
          change ε * c_p * genPertTermMean H₀ restr u0 p q ≤ F up q - F u0 q
          linarith [(hmvt_q q).1]
        have hsub : (∫ q, (F up - F u0) q ∂(P₀.prod (pertCouplingMeasure N N))) = EFp - EF0 :=
          integral_sub hFp_int hF0_int
        rw [integral_const_mul, hsub] at hle; exact (le_div_iff₀ hε_pos).mpr (by linarith)
      have hEA_le : EA ≤ c_p * φ (t + ε) := by
        have hle := integral_mono (hFp_int.sub hF0_int) (hMp_int.const_mul (ε * c_p)) fun q ↦ by
          change F up q - F u0 q ≤ ε * c_p * genPertTermMean H₀ restr up p q
          linarith [(hmvt_q q).2.1]
        have hsub : (∫ q, (F up - F u0) q ∂(P₀.prod (pertCouplingMeasure N N))) = EFp - EF0 :=
          integral_sub hFp_int hF0_int
        rw [integral_const_mul, hsub] at hle; exact (div_le_iff₀ hε_pos).mpr (by linarith)
      have hEB_le : EB ≤ c_p * φ t := by
        have hle := integral_mono (hF0_int.sub hFm_int) (hM0_int.const_mul (ε * c_p)) fun q ↦ by
          change F u0 q - F um q ≤ ε * c_p * genPertTermMean H₀ restr u0 p q
          linarith [(hmvt_q q).2.2.2]
        have hsub : (∫ q, (F u0 - F um) q ∂(P₀.prod (pertCouplingMeasure N N))) = EF0 - EFm :=
          integral_sub hF0_int hFm_int
        rw [integral_const_mul, hsub] at hle; exact (div_le_iff₀ hε_pos).mpr (by linarith)
      have hEB_ge : c_p * φ (t - ε) ≤ EB := by
        have hle := integral_mono (hMm_int.const_mul (ε * c_p)) (hF0_int.sub hFm_int) fun q ↦ by
          change ε * c_p * genPertTermMean H₀ restr um p q ≤ F u0 q - F um q
          linarith [(hmvt_q q).2.2.1]
        have hsub : (∫ q, (F u0 - F um) q ∂(P₀.prod (pertCouplingMeasure N N))) = EF0 - EFm :=
          integral_sub hF0_int hFm_int
        rw [integral_const_mul, hsub] at hle; exact (le_div_iff₀ hε_pos).mpr (by linarith)
      have hpt_q (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
          c_p * |genPertTermMean H₀ restr u0 p q - φ t| ≤
            (|F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm|) / ε +
              c_p * (φ (t + ε) - φ (t - ε)) := by
        rw [← abs_of_nonneg hc_nn, ← abs_mul, mul_sub]
        have hEFp_le : F up q - EFp ≤ |F up q - EFp| := le_abs_self _
        have hEF0_le : EF0 - F u0 q ≤ |F u0 q - EF0| := by rw [abs_sub_comm]; exact le_abs_self _
        have hEFm_le : F um q - EFm ≤ |F um q - EFm| := le_abs_self _
        have hnnp : 0 ≤ |F up q - EFp| := abs_nonneg _
        have hnn0 : 0 ≤ |F u0 q - EF0| := abs_nonneg _
        have hnnm : 0 ≤ |F um q - EFm| := abs_nonneg _
        have hEA' : c_p * φ t * ε ≤ EFp - EF0 := (le_div_iff₀ hε_pos).mp hEA_ge
        have hEA'' : EFp - EF0 ≤ c_p * φ (t + ε) * ε := (div_le_iff₀ hε_pos).mp hEA_le
        have hEB' : c_p * φ (t - ε) * ε ≤ EF0 - EFm := (le_div_iff₀ hε_pos).mp hEB_ge
        have hEB'' : EF0 - EFm ≤ c_p * φ t * ε := (div_le_iff₀ hε_pos).mp hEB_le
        have h1 : ε * (c_p * genPertTermMean H₀ restr u0 p q - c_p * φ t) ≤
            |F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm| +
              ε * (c_p * (φ (t + ε) - φ (t - ε))) := by
          have hm := (hmvt_q q).1; linarith
        have h2 : ε * (c_p * φ t - c_p * genPertTermMean H₀ restr u0 p q) ≤
            |F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm| +
              ε * (c_p * (φ (t + ε) - φ (t - ε))) := by
          have hm := (hmvt_q q).2.2.2; linarith
        have habs_le : ε * |c_p * genPertTermMean H₀ restr u0 p q - c_p * φ t| ≤
            |F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm| +
              ε * (c_p * (φ (t + ε) - φ (t - ε))) := by
          by_cases hpos : 0 ≤ c_p * genPertTermMean H₀ restr u0 p q - c_p * φ t
          · rw [abs_of_nonneg hpos]; exact h1
          · rw [abs_of_neg (not_le.mp hpos)]; simpa [neg_sub] using h2
        have hdiv : |c_p * genPertTermMean H₀ restr u0 p q - c_p * φ t| ≤
            (|F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm| +
              ε * (c_p * (φ (t + ε) - φ (t - ε)))) / ε :=
          (le_div_iff₀ hε_pos).mpr (by linarith [habs_le])
        refine hdiv.trans_eq ?_; rw [abs_of_nonneg hc_nn]; field_simp [hε_pos.ne']
      have hfluc_u0_int : Integrable (fun q ↦ c_p * |genPertTermMean H₀ restr u0 p q - φ t|)
          (P₀.prod (pertCouplingMeasure N N)) :=
        ((hM0_int.sub (integrable_const (φ t))).abs).const_mul c_p
      have hDp_int : Integrable (fun q ↦ |F up q - EFp|) (P₀.prod (pertCouplingMeasure N N)) :=
        (hFp_int.sub (integrable_const EFp)).abs
      have hD0_int : Integrable (fun q ↦ |F u0 q - EF0|) (P₀.prod (pertCouplingMeasure N N)) :=
        (hF0_int.sub (integrable_const EF0)).abs
      have hDm_int : Integrable (fun q ↦ |F um q - EFm|) (P₀.prod (pertCouplingMeasure N N)) :=
        (hFm_int.sub (integrable_const EFm)).abs
      have hRHS_int :
          Integrable (fun q ↦ (|F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm|) / ε +
              c_p * (φ (t + ε) - φ (t - ε))) (P₀.prod (pertCouplingMeasure N N)) :=
        (((hDp_int.add (hD0_int.const_mul 2)).add hDm_int).div_const ε).add (integrable_const _)
      have hq_int := integral_mono hfluc_u0_int hRHS_int hpt_q
      rw [integral_const_mul] at hq_int
      have hRHS_eq :
          (∫ q, ((|F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm|) / ε +
              c_p * (φ (t + ε) - φ (t - ε))) ∂(P₀.prod (pertCouplingMeasure N N))) =
            ((∫ q, |F up q - EFp| ∂(P₀.prod (pertCouplingMeasure N N))) +
              2 * (∫ q, |F u0 q - EF0| ∂(P₀.prod (pertCouplingMeasure N N))) +
              (∫ q, |F um q - EFm| ∂(P₀.prod (pertCouplingMeasure N N)))) / ε +
              c_p * (φ (t + ε) - φ (t - ε)) := by
        have h12 : Integrable (fun q ↦ |F up q - EFp| + 2 * |F u0 q - EF0|)
            (P₀.prod (pertCouplingMeasure N N)) :=
          hDp_int.add (hD0_int.const_mul 2)
        have h123 : Integrable (fun q ↦ |F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm|)
            (P₀.prod (pertCouplingMeasure N N)) :=
          h12.add hDm_int
        rw [integral_add (h123.div_const ε) (integrable_const _), integral_div,
          integral_add h12 hDm_int, integral_add hDp_int (hD0_int.const_mul 2),
          integral_const_mul, integral_const, probReal_univ, one_smul]
      have hK_le : K * (N : ℝ) ≤ max K 0 * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left K 0) (Nat.cast_nonneg N)
      have hb_p : ∫ q, |F up q - EFp| ∂(P₀.prod (pertCouplingMeasure N N)) ≤
          Real.sqrt (max K 0 * (N : ℝ)) :=
        (integral_abs_sub_integral_le_sqrt_variance_gen hvp.1).trans
          (Real.sqrt_le_sqrt (hvp.2.trans hK_le))
      have hb_0 : ∫ q, |F u0 q - EF0| ∂(P₀.prod (pertCouplingMeasure N N)) ≤
          Real.sqrt (max K 0 * (N : ℝ)) :=
        (integral_abs_sub_integral_le_sqrt_variance_gen hv0.1).trans
          (Real.sqrt_le_sqrt (hv0.2.trans hK_le))
      have hb_m : ∫ q, |F um q - EFm| ∂(P₀.prod (pertCouplingMeasure N N)) ≤
          Real.sqrt (max K 0 * (N : ℝ)) :=
        (integral_abs_sub_integral_le_sqrt_variance_gen hvm.1).trans
          (Real.sqrt_le_sqrt (hvm.2.trans hK_le))
      have hdiv_le :
          ((∫ q, |F up q - EFp| ∂(P₀.prod (pertCouplingMeasure N N))) +
            2 * (∫ q, |F u0 q - EF0| ∂(P₀.prod (pertCouplingMeasure N N))) +
            (∫ q, |F um q - EFm| ∂(P₀.prod (pertCouplingMeasure N N)))) / ε ≤
            4 * Real.sqrt (max K 0 * (N : ℝ)) / ε :=
        div_le_div_of_nonneg_right (by linarith) hε_pos.le
      calc c_p * fluc (Function.update u p t)
          = c_p * ∫ q, |genPertTermMean H₀ restr u0 p q - φ t|
              ∂(P₀.prod (pertCouplingMeasure N N)) := rfl
        _ ≤ _ := hq_int
        _ = _ := hRHS_eq
        _ ≤ 4 * Real.sqrt (max K 0 * (N : ℝ)) / ε + c_p * (φ (t + ε) - φ (t - ε)) :=
            add_le_add hdiv_le le_rfl
    have hfluc_t_int : Integrable (fun t ↦ c_p * fluc (Function.update u p t)) pertUnifMeasure := by
      have hcont : Continuous (fun t ↦ c_p * fluc (Function.update u p t)) :=
        continuous_const.mul (hfluc_cont.comp (continuous_function_update_param_gen u p))
      rw [pertUnifMeasure_def]; exact hcont.continuousOn.integrableOn_Icc
    have hdiff_t_int :
        Integrable (fun t ↦
            4 * Real.sqrt (max K 0 * (N : ℝ)) / ε + c_p * (φ (t + ε) - φ (t - ε)))
          pertUnifMeasure := by
      have hcont : Continuous (fun t ↦
          4 * Real.sqrt (max K 0 * (N : ℝ)) / ε + c_p * (φ (t + ε) - φ (t - ε))) :=
        continuous_const.add (continuous_const.mul
          ((hφ_cont.comp (continuous_id.add continuous_const)).sub
            (hφ_cont.comp (continuous_id.sub continuous_const))))
      rw [pertUnifMeasure_def]; exact hcont.continuousOn.integrableOn_Icc
    have hae_t : ∀ᵐ t ∂pertUnifMeasure, t ∈ Set.Icc (1 : ℝ) 2 := by
      rw [pertUnifMeasure_def]; exact ae_restrict_mem measurableSet_Icc
    have ht_mono := integral_mono_ae hfluc_t_int hdiff_t_int (hae_t.mono hpt_t)
    rw [integral_const_mul,
      integral_add (integrable_const _) (by
        have hcont : Continuous (fun t ↦ c_p * (φ (t + ε) - φ (t - ε))) :=
          continuous_const.mul ((hφ_cont.comp (continuous_id.add continuous_const)).sub
            (hφ_cont.comp (continuous_id.sub continuous_const)))
        rw [pertUnifMeasure_def]; exact hcont.continuousOn.integrableOn_Icc),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at ht_mono
    have hφ_int_le : ∫ t, (φ (t + ε) - φ (t - ε)) ∂pertUnifMeasure ≤ 24 * ε * c_p := by
      have hphi_p : IntervalIntegrable (fun x ↦ φ (x + ε)) volume 1 2 :=
        (hφ_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 1 2
      have hphi_m : IntervalIntegrable (fun x ↦ φ (x - ε)) volume 1 2 :=
        (hφ_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable 1 2
      rw [pertUnifMeasure_def, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
        intervalIntegral.integral_sub hphi_p hphi_m,
        intervalIntegral.integral_comp_add_right φ ε,
        intervalIntegral.integral_comp_sub_right φ ε]
      have hsplit1 : ∫ s in (1 + ε)..(2 + ε), φ s =
          (∫ s in (1 + ε)..(2 - ε), φ s) + ∫ s in (2 - ε)..(2 + ε), φ s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hφ_cont.intervalIntegrable (1 + ε) (2 - ε))
          (hφ_cont.intervalIntegrable (2 - ε) (2 + ε))).symm
      have hsplit2 : ∫ s in (1 - ε)..(2 - ε), φ s =
          (∫ s in (1 - ε)..(1 + ε), φ s) + ∫ s in (1 + ε)..(2 - ε), φ s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hφ_cont.intervalIntegrable (1 - ε) (1 + ε))
          (hφ_cont.intervalIntegrable (1 + ε) (2 - ε))).symm
      have htele : (∫ s in (1 + ε)..(2 + ε), φ s) - (∫ s in (1 - ε)..(2 - ε), φ s) =
          (∫ s in (2 - ε)..(2 + ε), φ s) - (∫ s in (1 - ε)..(1 + ε), φ s) := by
        rw [hsplit1, hsplit2]; ring
      rw [htele]
      have hI2 : |∫ s in (2 - ε)..(2 + ε), φ s| ≤ (6 * c_p) * (2 * ε) := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 2 - ε) (b := 2 + ε)
          (C := 6 * c_p) (f := φ) fun s hs ↦ by
          rw [Set.uIoc_of_le (by linarith)] at hs; rw [Real.norm_eq_abs]
          exact hφ_bnd s ⟨by linarith [hs.1], by linarith [hs.2]⟩
        simpa only [Real.norm_eq_abs, add_sub_sub_cancel, ← two_mul,
          abs_of_nonneg (by linarith : 0 ≤ 2 * ε)] using hle
      have hI1 : |∫ s in (1 - ε)..(1 + ε), φ s| ≤ (6 * c_p) * (2 * ε) := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - ε) (b := 1 + ε)
          (C := 6 * c_p) (f := φ) fun s hs ↦ by
          rw [Set.uIoc_of_le (by linarith)] at hs; rw [Real.norm_eq_abs]
          exact hφ_bnd s ⟨by linarith [hs.1], by linarith [hs.2]⟩
        simpa only [Real.norm_eq_abs, add_sub_sub_cancel, ← two_mul,
          abs_of_nonneg (by linarith : 0 ≤ 2 * ε)] using hle
      linarith [(abs_le.mp hI2).2, (abs_le.mp hI1).1]
    have hmul_le :
        c_p * ∫ t, (φ (t + ε) - φ (t - ε)) ∂pertUnifMeasure ≤ 24 * ε * c_p ^ 2 := by
      calc c_p * ∫ t, (φ (t + ε) - φ (t - ε)) ∂pertUnifMeasure
          ≤ c_p * (24 * ε * c_p) := mul_le_mul_of_nonneg_left hφ_int_le hc_nn
        _ = 24 * ε * c_p ^ 2 := by ring
    exact ht_mono.trans (add_le_add le_rfl hmul_le)
  have houter_int :
      Integrable (fun u : Fin N → ℝ ↦ c_p * ∫ t, fluc (Function.update u p t) ∂pertUnifMeasure)
        (Measure.pi fun _ : Fin N ↦ pertUnifMeasure) := by
    have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin N ↦ pertUnifMeasure) p
    have hfluc' : Integrable fluc (Measure.pi fun _ : Fin N ↦ pertUnifMeasure) := by
      rwa [← pertParamMeasure_def]
    exact (hmp.integrable_comp_of_integrable hfluc').integral_prod_left.const_mul c_p
  have hae_u : ∀ᵐ u ∂(Measure.pi fun _ : Fin N ↦ pertUnifMeasure),
      ∀ r : Fin N, u r ∈ Set.Icc (1 : ℝ) 2 := by
    simpa [pertParamMeasure_def] using ae_pertParamMeasure_mem N
  have hpi_le := integral_mono_ae houter_int (integrable_const _) (hae_u.mono hinner_u)
  rw [integral_const, probReal_univ, one_smul] at hpi_le
  have hrewrite :
      pertScale N * pertWeight p.1 * ∫ u, fluc u ∂pertParamMeasure N =
        ∫ u : Fin N → ℝ, c_p * ∫ t, fluc (Function.update u p t) ∂pertUnifMeasure
          ∂(Measure.pi fun _ : Fin N ↦ pertUnifMeasure) := by
    rw [integral_const_mul, pertParamMeasure_def,
      ← TauCeti.integral_integral_update_pi _ p (by rwa [← pertParamMeasure_def])]
  rw [hrewrite]
  calc ∫ u : Fin N → ℝ, c_p * ∫ t, fluc (Function.update u p t) ∂pertUnifMeasure
          ∂(Measure.pi fun _ : Fin N ↦ pertUnifMeasure)
      ≤ 4 * Real.sqrt (max K 0 * (N : ℝ)) / ε + 24 * ε * c_p ^ 2 := hpi_le
    _ = 4 * Real.sqrt (max K 0 * (N : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 8) +
          24 * (N : ℝ) ^ (-(1 : ℝ) / 8) * (pertScale N * pertWeight p.1) ^ 2 := by
        rw [div_eq_mul_inv, hε_inv]

end GenPoincareFluctuation

section GenAsymptoticGG

lemma integral_abs_ghirlandaGuerraDefect_gen_monomial_le {N : ℕ}
    {Ω₀ S : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    [Fintype S] [Nonempty S] (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (K : ℝ)
    (hvar : ∀ u : Fin N → ℝ, (∀ r : Fin N, |u r| ≤ 3) →
      MemLp (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
          Real.log (genPertPartition H₀ restr (pertScale N) u q.1 q.2))
        2 (P₀.prod (pertCouplingMeasure N N)) ∧
      variance (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
          Real.log (genPertPartition H₀ restr (pertScale N) u q.1 q.2))
        (P₀.prod (pertCouplingMeasure N N)) ≤ K * (N : ℝ))
    {n : ℕ} (hn : 1 ≤ n)
    (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) {k : ℕ} (hk : k < N) :
    ∫ u, |ghirlandaGuerraDefect n (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) Ψ
        (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N ≤
      ‖Ψ‖ / (n : ℝ) * (2 / (pertWeight k * (N : ℝ) ^ ((3 : ℝ) / 8)) +
        4 * Real.sqrt (max K 0) / (pertWeight k ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 8)) +
        24 * (N : ℝ) ^ (-(1 : ℝ) / 8)) := by
  let fk : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun x ↦ (x : ℝ) ^ (k + 1), by continuity⟩
  have hw_pos : 0 < pertWeight k := by change 0 < ((2 : ℝ) ^ (k + 1))⁻¹; positivity
  let M : ℝ := ‖Ψ‖
  have hM0 : 0 ≤ M := norm_nonneg Ψ
  have hN : 1 ≤ N := le_trans (Nat.succ_le_succ (Nat.zero_le k)) hk
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let p : Fin N := ⟨k, hk⟩
  set c : ℝ := pertScale N * pertWeight k
  have hc_pos : 0 < c := mul_pos (Real.rpow_pos_of_pos hNpos _) hw_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc2n_pos : 0 < c ^ 2 * (n : ℝ) := by positivity
  have hgg_cont : Continuous (fun u : Fin N → ℝ ↦
      |ghirlandaGuerraDefect n (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) Ψ fk|) :=
    ((continuous_ghirlandaGuerraDefect_measure Ψ fk).comp
      (continuous_genPertOverlapLawAt N P₀ H₀ hH₀ restr)).abs
  have hgg_bnd (u : Fin N → ℝ) :
      |ghirlandaGuerraDefect n (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) Ψ fk| ≤ 3 * M := by
    have h0 := ghirlandaGuerraDefect_abs_sub_le hn (genPertOverlapLawAt N P₀ H₀ hH₀ restr u)
      Ψ.continuous (fun A ↦ ContinuousMap.norm_coe_le_norm Ψ A)
      fk.continuous (continuous_const (y := (0 : ℝ))) (δ := 1) fun x ↦ by
        change |(x : ℝ) ^ (k + 1) - 0| ≤ 1
        rw [sub_zero, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr x.2)
    rw [ghirlandaGuerraDefect_const hn _ Ψ.continuous 0, sub_zero] at h0; linarith
  have hgg_int : Integrable (fun u ↦
      |ghirlandaGuerraDefect n (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) Ψ fk|)
      (pertParamMeasure N) :=
    Integrable.of_bound hgg_cont.aestronglyMeasurable (3 * M) (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hgg_bnd u)
  let Vfun : (Fin N → ℝ) → ℝ := fun u ↦
    ∫ q, Real.sqrt (genPertTermVar H₀ restr u p q) ∂(P₀.prod (pertCouplingMeasure N N))
  let Ffun : (Fin N → ℝ) → ℝ := fun u ↦
    ∫ q, |genPertTermMean H₀ restr u p q -
      ∫ q', genPertTermMean H₀ restr u p q' ∂(P₀.prod (pertCouplingMeasure N N))|
      ∂(P₀.prod (pertCouplingMeasure N N))
  have hpt_u : ∀ᵐ u ∂pertParamMeasure N,
      c ^ 2 * (n : ℝ) *
          |ghirlandaGuerraDefect n (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) Ψ fk| ≤
        M * (c * Vfun u + c * Ffun u) := by
    filter_upwards [ae_pertParamMeasure_mem N] with u hu
    have hu1 : 1 ≤ u p := (hu p).1
    have hmon := abs_ghirlandaGuerraDefect_gen_monomial_le hN P₀ H₀ hH₀ restr hn p (by linarith)
      Ψ.continuous.measurable (fun A ↦ ContinuousMap.norm_coe_le_norm Ψ A) hM0
    have hle_lhs :
        c * (n : ℝ) * |ghirlandaGuerraDefect n (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) Ψ fk| ≤
          pertScale N * pertWeight p.1 * u p * (n : ℝ) *
            |ghirlandaGuerraDefect n (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) Ψ fk| := by
      have : c * (n : ℝ) ≤ pertScale N * pertWeight p.1 * u p * (n : ℝ) := by
        change pertScale N * pertWeight k * (n : ℝ) ≤
          pertScale N * pertWeight k * u p * (n : ℝ)
        nlinarith [hc_pos, hn_pos]
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (hle_lhs.trans hmon) hc_pos.le
    calc c ^ 2 * (n : ℝ) *
          |ghirlandaGuerraDefect n (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) Ψ fk|
        = c * (c * (n : ℝ) *
            |ghirlandaGuerraDefect n (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) Ψ fk|) := by ring
      _ ≤ c * (M * (Vfun u + Ffun u)) := hmul
      _ = M * (c * Vfun u + c * Ffun u) := by ring
  let B0 : (Ω₀ × (PertSpinIdx N N → ℝ)) → ℝ := fun q ↦
    (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ * ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|
  have hB_sq_int : Integrable (fun q ↦ B0 q ^ 2) (P₀.prod (pertCouplingMeasure N N)) :=
    integrable_genPertFieldBound_sq P₀ p
  have hB0_int : Integrable B0 (P₀.prod (pertCouplingMeasure N N)) :=
    integrable_genPertFieldBound_one P₀ p
  have hV_int : Integrable Vfun (pertParamMeasure N) := by
    have hcont : Continuous Vfun := continuous_of_dominated
      (F := fun u q ↦ Real.sqrt (genPertTermVar H₀ restr u p q))
      (fun u ↦ Real.continuous_sqrt.comp_aestronglyMeasurable
        (measurable_genPertTermVar_q H₀ hH₀ restr p u).aestronglyMeasurable)
      (fun u ↦ .of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsq : Real.sqrt (genPertTermVar H₀ restr u p q) ≤
            genPertTermVar H₀ restr u p q / 4 + 1 := by
          nlinarith [sq_nonneg (Real.sqrt (genPertTermVar H₀ restr u p q) - 2),
            Real.mul_self_sqrt (genPertTermVar_nonneg H₀ restr u p q)]
        exact hsq.trans (add_le_add (div_le_div_of_nonneg_right
          (genPertTermVar_le_bound_sq H₀ restr u p q) (by norm_num)) le_rfl))
      ((hB_sq_int.div_const 4).add (integrable_const 1))
      (.of_forall fun q ↦ (continuous_genPertTermVar_slice H₀ restr p q).sqrt)
    exact Integrable.of_bound hcont.aestronglyMeasurable
      (∫ q, (B0 q ^ 2 / 4 + 1) ∂(P₀.prod (pertCouplingMeasure N N))) (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)]
        refine integral_mono ?_ ((hB_sq_int.div_const 4).add (integrable_const 1)) fun q ↦ ?_
        · exact ((hB_sq_int.div_const 4).add (integrable_const 1)).mono'
            (Real.continuous_sqrt.comp_aestronglyMeasurable
              (measurable_genPertTermVar_q H₀ hH₀ restr p u).aestronglyMeasurable)
            (.of_forall fun q' ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
              have hsq : Real.sqrt (genPertTermVar H₀ restr u p q') ≤
                  genPertTermVar H₀ restr u p q' / 4 + 1 := by
                nlinarith [sq_nonneg (Real.sqrt (genPertTermVar H₀ restr u p q') - 2),
                  Real.mul_self_sqrt (genPertTermVar_nonneg H₀ restr u p q')]
              exact hsq.trans (add_le_add (div_le_div_of_nonneg_right
                (genPertTermVar_le_bound_sq H₀ restr u p q') (by norm_num)) le_rfl))
        · have hsq : Real.sqrt (genPertTermVar H₀ restr u p q) ≤
              genPertTermVar H₀ restr u p q / 4 + 1 := by
            nlinarith [sq_nonneg (Real.sqrt (genPertTermVar H₀ restr u p q) - 2),
              Real.mul_self_sqrt (genPertTermVar_nonneg H₀ restr u p q)]
          exact hsq.trans (add_le_add (div_le_div_of_nonneg_right
            (genPertTermVar_le_bound_sq H₀ restr u p q) (by norm_num)) le_rfl))
  have hF_int : Integrable Ffun (pertParamMeasure N) := by
    let E_m : (Fin N → ℝ) → ℝ :=
      fun u ↦ ∫ q', genPertTermMean H₀ restr u p q' ∂(P₀.prod (pertCouplingMeasure N N))
    have hE_cont : Continuous E_m := continuous_of_dominated
      (F := fun u q ↦ genPertTermMean H₀ restr u p q)
      (fun u ↦ (measurable_genPertTermMean H₀ hH₀ restr u p).aestronglyMeasurable)
      (fun u ↦ .of_forall fun q ↦ by
        rw [Real.norm_eq_abs]; exact genPertTermMean_abs_le_B0 H₀ restr u p q)
      hB0_int (.of_forall (continuous_genPertTermMean_slice H₀ restr p))
    have hE_bdd (u : Fin N → ℝ) :
        |E_m u| ≤ ∫ q', B0 q' ∂(P₀.prod (pertCouplingMeasure N N)) := by
      have h1 : |E_m u| ≤
          ∫ q', |genPertTermMean H₀ restr u p q'| ∂(P₀.prod (pertCouplingMeasure N N)) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun q' ↦ genPertTermMean H₀ restr u p q')
      exact h1.trans (integral_mono (integrable_genPertTermMean P₀ H₀ hH₀ restr u p).abs hB0_int
        (genPertTermMean_abs_le_B0 H₀ restr u p))
    have hF_cont : Continuous Ffun := continuous_of_dominated
      (F := fun u q ↦ |genPertTermMean H₀ restr u p q - E_m u|)
      (fun u ↦ continuous_abs.comp_aestronglyMeasurable
        ((measurable_genPertTermMean H₀ hH₀ restr u p).aestronglyMeasurable.sub
          aestronglyMeasurable_const))
      (fun u ↦ .of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        exact (abs_sub _ _).trans
          (add_le_add (genPertTermMean_abs_le_B0 H₀ restr u p q) (hE_bdd u)))
      (hB0_int.add (integrable_const _))
      (.of_forall fun q ↦ ((continuous_genPertTermMean_slice H₀ restr p q).sub hE_cont).abs)
    exact Integrable.of_bound hF_cont.aestronglyMeasurable
      (2 * ∫ q', B0 q' ∂(P₀.prod (pertCouplingMeasure N N)))
      (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        calc Ffun u
            ≤ ∫ q, (B0 q + ∫ q', B0 q' ∂(P₀.prod (pertCouplingMeasure N N)))
                ∂(P₀.prod (pertCouplingMeasure N N)) :=
              integral_mono ((integrable_genPertTermMean P₀ H₀ hH₀ restr u p).sub
                  (integrable_const _)).abs (hB0_int.add (integrable_const _)) fun q ↦
                (abs_sub _ _).trans
                  (add_le_add (genPertTermMean_abs_le_B0 H₀ restr u p q) (hE_bdd u))
          _ = 2 * ∫ q', B0 q' ∂(P₀.prod (pertCouplingMeasure N N)) := by
              rw [integral_add hB0_int (integrable_const _), integral_const,
                probReal_univ, one_smul]; ring)
  have hint_le := integral_mono_ae (hgg_int.const_mul (c ^ 2 * (n : ℝ)))
    (((hV_int.const_mul c).add (hF_int.const_mul c)).const_mul M) hpt_u
  dsimp only [Pi.add_apply] at hint_le
  rw [integral_const_mul, integral_const_mul,
    integral_add (hV_int.const_mul c) (hF_int.const_mul c),
    integral_const_mul, integral_const_mul] at hint_le
  have hV_bd := integral_integral_sqrt_genPertTermVar_le hN P₀ H₀ hH₀ restr p
  have hF_bd := integral_integral_abs_genPertTermMean_sub_le hN P₀ H₀ hH₀ restr K hvar p
  have hcomb : c ^ 2 * (n : ℝ) *
      ∫ u, |ghirlandaGuerraDefect n (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) Ψ fk|
        ∂pertParamMeasure N ≤
      M * (2 * c + 4 * Real.sqrt (max K 0 * (N : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 8) +
        24 * (N : ℝ) ^ (-(1 : ℝ) / 8) * c ^ 2) :=
    hint_le.trans (mul_le_mul_of_nonneg_left (by nlinarith [hc_pos]) hM0)
  have hsqrt_split : Real.sqrt (max K 0 * (N : ℝ)) =
      Real.sqrt (max K 0) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul (le_max_right K 0)]; nth_rw 2 [Real.sqrt_eq_rpow]
  have hc_eq : c = pertWeight k * (N : ℝ) ^ ((3 : ℝ) / 8) := by
    have hs : pertScale N = (N : ℝ) ^ ((3 : ℝ) / 8) := rfl
    dsimp only [c]; rw [hs]; ring
  calc ∫ u, |ghirlandaGuerraDefect n (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) Ψ fk|
          ∂pertParamMeasure N
      ≤ M * (2 * c + 4 * Real.sqrt (max K 0 * (N : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 8) +
          24 * (N : ℝ) ^ (-(1 : ℝ) / 8) * c ^ 2) / (c ^ 2 * (n : ℝ)) := by
        refine (le_div_iff₀ hc2n_pos).mpr ?_; rw [mul_comm _ (c ^ 2 * (n : ℝ))]; exact hcomb
    _ = M / (n : ℝ) * (2 / (pertWeight k * (N : ℝ) ^ ((3 : ℝ) / 8)) +
          4 * Real.sqrt (max K 0) / (pertWeight k ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 8)) +
          24 * (N : ℝ) ^ (-(1 : ℝ) / 8)) := by
        rw [hc_eq, hsqrt_split]
        have hN38 : (N : ℝ) ^ ((3 : ℝ) / 8) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
        have hN18 : (N : ℝ) ^ ((1 : ℝ) / 8) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
        have hmul_pow : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 8) =
            (N : ℝ) ^ ((5 : ℝ) / 8) := by rw [← Real.rpow_add hNpos]; norm_num
        have hsq38 : ((N : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 = (N : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
        have h58_34 : (N : ℝ) ^ ((5 : ℝ) / 8) =
            (N : ℝ) ^ ((3 : ℝ) / 4) * ((N : ℝ) ^ ((1 : ℝ) / 8))⁻¹ := by
          rw [← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]; congr 1; norm_num
        rw [mul_assoc 4, mul_assoc (Real.sqrt _), hmul_pow, h58_34, ← hsq38]
        field_simp [hw_pos.ne', hN38, hN18, hn_pos.ne']

lemma eventually_forall_integral_abs_ghirlandaGuerraDefect_gen_monomial_lt.{u₁, u₂}
    (K : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, k < N₀ ∧ ∀ N ≥ N₀,
      ∀ {Ω₀ : Type u₁} {S : Type u₂} [MeasurableSpace Ω₀]
        (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] [Fintype S] [Nonempty S]
        (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
        (restr : S → (Fin N → Bool)),
        (∀ u : Fin N → ℝ, (∀ r : Fin N, |u r| ≤ 3) →
          MemLp (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
              Real.log (genPertPartition H₀ restr (pertScale N) u q.1 q.2))
            2 (P₀.prod (pertCouplingMeasure N N)) ∧
          variance (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
              Real.log (genPertPartition H₀ restr (pertScale N) u q.1 q.2))
            (P₀.prod (pertCouplingMeasure N N)) ≤ K * (N : ℝ)) →
        ∫ u, |ghirlandaGuerraDefect n (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) Ψ
          (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N < ε := by
  have hw_pos : 0 < pertWeight k := by change 0 < ((2 : ℝ) ^ (k + 1))⁻¹; positivity
  let rhs (N : ℕ) : ℝ :=
    ‖Ψ‖ / (n : ℝ) * (2 / (pertWeight k * (N : ℝ) ^ ((3 : ℝ) / 8)) +
      4 * Real.sqrt (max K 0) / (pertWeight k ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 8)) +
      24 * (N : ℝ) ^ (-(1 : ℝ) / 8))
  have htend_rhs : Tendsto rhs atTop (𝓝 0) := by
    have hN_cast : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((3 : ℝ) / 8)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hN_cast
    have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 8)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hN_cast
    have h3 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 : ℝ) / 8)) atTop (𝓝 0) := by
      have h3' := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hN_cast
      exact h3'.congr fun N ↦ by simp only [Function.comp_apply, neg_div]
    have ht1 := tendsto_const_nhds.div_atTop (h1.const_mul_atTop hw_pos) (a := (2 : ℝ))
    have ht2 := tendsto_const_nhds.div_atTop (h2.const_mul_atTop (sq_pos_of_pos hw_pos))
      (a := 4 * Real.sqrt (max K 0))
    have ht3 : Tendsto (fun N : ℕ ↦ 24 * (N : ℝ) ^ (-(1 : ℝ) / 8)) atTop (𝓝 0) := by
      simpa using h3.const_mul 24
    simpa [rhs] using ((ht1.add ht2).add ht3).const_mul (‖Ψ‖ / (n : ℝ))
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend_rhs) ε hε
  refine ⟨max N₁ (k + 1), by omega, fun N hN Ω₀ S _ P₀ _ _ _ H₀ hH₀ restr hvar ↦ ?_⟩
  have hkN : k < N := (Nat.lt_succ_self k).trans_le ((le_max_right _ _).trans hN)
  have hle := integral_abs_ghirlandaGuerraDefect_gen_monomial_le P₀ H₀ hH₀ restr K hvar hn Ψ hkN
  have hlt : rhs N < ε := by
    have h0 := hN₁ N ((le_max_left _ _).trans hN)
    rw [Real.dist_eq, sub_zero] at h0; exact (le_abs_self (rhs N)).trans_lt h0
  exact hle.trans_lt hlt

theorem eventually_forall_integral_abs_ghirlandaGuerraDefect_gen_lt.{u₁, u₂}
    (K : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ))
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ {Ω₀ : Type u₁} {S : Type u₂} [MeasurableSpace Ω₀]
        (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] [Fintype S] [Nonempty S]
        (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
        (restr : S → (Fin N → Bool)),
        (∀ u : Fin N → ℝ, (∀ r : Fin N, |u r| ≤ 3) →
          MemLp (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
              Real.log (genPertPartition H₀ restr (pertScale N) u q.1 q.2))
            2 (P₀.prod (pertCouplingMeasure N N)) ∧
          variance (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
              Real.log (genPertPartition H₀ restr (pertScale N) u q.1 q.2))
            (P₀.prod (pertCouplingMeasure N N)) ≤ K * (N : ℝ)) →
        ∫ u, |ghirlandaGuerraDefect n (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) Ψ f|
          ∂pertParamMeasure N < ε := by
  set δ : ℝ := ε / (6 * (‖Ψ‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap (-1 : ℝ) 1 f δ hδ
  have hP_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦ P.eval (x : ℝ)) :=
    P.continuous.comp continuous_subtype_val
  have hfg (x : Set.Icc (-1 : ℝ) 1) : |f x - P.eval (x : ℝ)| ≤ δ := by
    have h1 := ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) - f) x
    simpa [abs_sub_comm] using h1.trans hP.le
  let δ_k (k : ℕ) : ℝ := (ε / 2) / (((P.natDegree : ℝ) + 1) * (|P.coeff (k + 1)| + 1))
  have hδ_pos (k : ℕ) : 0 < δ_k k := by positivity
  have hNk (k : ℕ) := eventually_forall_integral_abs_ghirlandaGuerraDefect_gen_monomial_lt.{u₁, u₂}
    K hn Ψ k (hδ_pos k)
  choose N_k hN_k using hNk
  refine ⟨(Finset.range P.natDegree).sup N_k, fun N hN Ω₀ S _ P₀ _ _ _ H₀ hH₀ restr hvar ↦ ?_⟩
  let law : (Fin N → ℝ) → ProbabilityMeasure OverlapArray := genPertOverlapLawAt N P₀ H₀ hH₀ restr
  have hP_eq (μ : ProbabilityMeasure OverlapArray) :
      ghirlandaGuerraDefect n μ Ψ (fun x ↦ P.eval (x : ℝ)) =
        ∑ k ∈ Finset.range P.natDegree,
          P.coeff (k + 1) * ghirlandaGuerraDefect n μ Ψ (fun x ↦ (x : ℝ) ^ (k + 1)) := by
    have hdecomp : (fun x : Set.Icc (-1 : ℝ) 1 ↦ P.eval (x : ℝ)) =
        fun x : Set.Icc (-1 : ℝ) 1 ↦ P.coeff 0 +
          ∑ k ∈ Finset.range P.natDegree, P.coeff (k + 1) * (x : ℝ) ^ (k + 1) := by
      ext x; rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']; ring
    have htail_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦
        ∑ k ∈ Finset.range P.natDegree, P.coeff (k + 1) * (x : ℝ) ^ (k + 1)) :=
      continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_subtype_val.pow (k + 1))
    rw [hdecomp, ghirlandaGuerraDefect_add μ Ψ.continuous continuous_const htail_cont,
      ghirlandaGuerraDefect_const hn μ Ψ.continuous (P.coeff 0), zero_add]
    clear hdecomp htail_cont
    induction Finset.range P.natDegree using Finset.induction with
    | empty => simp [ghirlandaGuerraDefect_const hn μ Ψ.continuous 0]
    | @insert k s hk ih =>
      have hsum_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦
          ∑ j ∈ s, P.coeff (j + 1) * (x : ℝ) ^ (j + 1)) :=
        continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_subtype_val.pow (j + 1))
      have hk_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦
          P.coeff (k + 1) * (x : ℝ) ^ (k + 1)) :=
        continuous_const.mul (continuous_subtype_val.pow (k + 1))
      have hfn_eq : (fun x : Set.Icc (-1 : ℝ) 1 ↦
          ∑ j ∈ insert k s, P.coeff (j + 1) * (x : ℝ) ^ (j + 1)) =
          fun x : Set.Icc (-1 : ℝ) 1 ↦ P.coeff (k + 1) * (x : ℝ) ^ (k + 1) +
            ∑ j ∈ s, P.coeff (j + 1) * (x : ℝ) ^ (j + 1) :=
        funext fun x ↦ Finset.sum_insert hk
      rw [hfn_eq, ghirlandaGuerraDefect_add μ Ψ.continuous hk_cont hsum_cont,
        ghirlandaGuerraDefect_const_mul, ih, Finset.sum_insert hk]
  have hpt_bound (u : Fin N → ℝ) :
      |ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ P.eval (x : ℝ))| ≤
        ∑ k ∈ Finset.range P.natDegree,
          |P.coeff (k + 1)| * |ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ (x : ℝ) ^ (k + 1))| := by
    rw [hP_eq]; exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)
  have hIntP : Integrable (fun u : Fin N → ℝ ↦
      |ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ P.eval (x : ℝ))|) (pertParamMeasure N) := by
    have hcont : Continuous (fun u : Fin N → ℝ ↦
        |ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ P.eval (x : ℝ))|) :=
      ((continuous_ghirlandaGuerraDefect_measure Ψ ⟨fun x ↦ P.eval (x : ℝ), hP_cont⟩).comp
        (continuous_genPertOverlapLawAt N P₀ H₀ hH₀ restr)).abs
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (3 * ‖Ψ‖ * ‖P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖) (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have h0 := ghirlandaGuerraDefect_abs_sub_le hn (law u) Ψ.continuous
      (fun A ↦ ContinuousMap.norm_coe_le_norm Ψ A) hP_cont continuous_const
      (δ := ‖P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖) fun x ↦ by
        rw [sub_zero]
        exact ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) x
    rwa [ghirlandaGuerraDefect_const hn _ Ψ.continuous 0, sub_zero] at h0
  have hIntk (k : ℕ) : Integrable (fun u : Fin N → ℝ ↦
      |P.coeff (k + 1)| * |ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ (x : ℝ) ^ (k + 1))|)
      (pertParamMeasure N) := by
    have hcont : Continuous (fun u : Fin N → ℝ ↦
        |ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ (x : ℝ) ^ (k + 1))|) :=
      ((continuous_ghirlandaGuerraDefect_measure Ψ
        ⟨fun x ↦ (x : ℝ) ^ (k + 1), continuous_subtype_val.pow (k + 1)⟩).comp
        (continuous_genPertOverlapLawAt N P₀ H₀ hH₀ restr)).abs
    refine (Integrable.of_bound hcont.aestronglyMeasurable
      (3 * ‖Ψ‖) (.of_forall fun u ↦ ?_)).const_mul _
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have hk_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦ (x : ℝ) ^ (k + 1)) :=
      continuous_subtype_val.pow (k + 1)
    have h0 := ghirlandaGuerraDefect_abs_sub_le hn (law u) Ψ.continuous
      (fun A ↦ ContinuousMap.norm_coe_le_norm Ψ A) hk_cont continuous_const (δ := 1) fun x ↦ by
        rw [sub_zero, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr x.2)
    rw [ghirlandaGuerraDefect_const hn _ Ψ.continuous 0, sub_zero] at h0; linarith
  have hint_P_lt : ∫ u, |ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ P.eval (x : ℝ))|
      ∂pertParamMeasure N < ε / 2 := by
    have hmono : ∫ u, |ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ P.eval (x : ℝ))|
        ∂pertParamMeasure N ≤
        ∑ k ∈ Finset.range P.natDegree, |P.coeff (k + 1)| *
          ∫ u, |ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ (x : ℝ) ^ (k + 1))|
            ∂pertParamMeasure N := by
      calc ∫ u, _ ∂pertParamMeasure N
          ≤ ∫ u, ∑ k ∈ Finset.range P.natDegree, |P.coeff (k + 1)| *
              |ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ (x : ℝ) ^ (k + 1))|
              ∂pertParamMeasure N :=
            integral_mono hIntP (integrable_finsetSum _ fun k _ ↦ hIntk k) hpt_bound
        _ = ∑ k ∈ Finset.range P.natDegree, |P.coeff (k + 1)| *
              ∫ u, |ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ (x : ℝ) ^ (k + 1))|
                ∂pertParamMeasure N := by
            rw [integral_finsetSum _ fun k _ ↦ hIntk k]
            exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    have hsum_le : ∑ k ∈ Finset.range P.natDegree, |P.coeff (k + 1)| *
          ∫ u, |ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ (x : ℝ) ^ (k + 1))|
            ∂pertParamMeasure N ≤
        ((P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1)) * (ε / 2) := by
      calc ∑ k ∈ Finset.range P.natDegree, _
          ≤ ∑ k ∈ Finset.range P.natDegree, |P.coeff (k + 1)| * δ_k k := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact ((hN_k k).2 N ((Finset.le_sup hk).trans hN) P₀ H₀ hH₀ restr hvar).le
        _ ≤ ∑ _k ∈ Finset.range P.natDegree, (ε / 2) / ((P.natDegree : ℝ) + 1) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_; dsimp only [δ_k]
            have hdiv : |P.coeff (k + 1)| / (|P.coeff (k + 1)| + 1) ≤ 1 :=
              div_le_one_of_le₀ (by linarith) (by positivity)
            calc |P.coeff (k + 1)| *
                  ((ε / 2) / (((P.natDegree : ℝ) + 1) * (|P.coeff (k + 1)| + 1)))
                = (|P.coeff (k + 1)| / (|P.coeff (k + 1)| + 1)) *
                    ((ε / 2) / ((P.natDegree : ℝ) + 1)) := by
                  have h1 : (P.natDegree : ℝ) + 1 ≠ 0 := by positivity
                  have h2 : |P.coeff (k + 1)| + 1 ≠ 0 := by positivity
                  field_simp [h1, h2]
              _ ≤ 1 * ((ε / 2) / ((P.natDegree : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_right hdiv (by positivity)
              _ = (ε / 2) / ((P.natDegree : ℝ) + 1) := one_mul _
        _ = ((P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1)) * (ε / 2) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hfrac_lt : ((P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1)) * (ε / 2) < ε / 2 := by
      have h1 : (P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
    exact hmono.trans_lt (hsum_le.trans_lt hfrac_lt)
  have hpt (u : Fin N → ℝ) :
      |ghirlandaGuerraDefect n (law u) Ψ f| ≤
        3 * ‖Ψ‖ * δ + |ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ P.eval (x : ℝ))| := by
    have hsub := ghirlandaGuerraDefect_abs_sub_le hn (law u) Ψ.continuous
      (fun A ↦ ContinuousMap.norm_coe_le_norm Ψ A) f.continuous hP_cont hfg
    calc |ghirlandaGuerraDefect n (law u) Ψ f|
        ≤ |ghirlandaGuerraDefect n (law u) Ψ f -
            ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ P.eval (x : ℝ))| +
          |ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ P.eval (x : ℝ))| := by
          simpa using abs_add_le
            (ghirlandaGuerraDefect n (law u) Ψ f -
              ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ P.eval (x : ℝ)))
            (ghirlandaGuerraDefect n (law u) Ψ (fun x ↦ P.eval (x : ℝ)))
      _ ≤ 3 * ‖Ψ‖ * δ + _ := add_le_add hsub le_rfl
  have hInt_f : Integrable (fun u : Fin N → ℝ ↦ |ghirlandaGuerraDefect n (law u) Ψ f|)
      (pertParamMeasure N) := by
    have hcont : Continuous (fun u : Fin N → ℝ ↦ |ghirlandaGuerraDefect n (law u) Ψ f|) :=
      ((continuous_ghirlandaGuerraDefect_measure Ψ f).comp
        (continuous_genPertOverlapLawAt N P₀ H₀ hH₀ restr)).abs
    refine Integrable.of_bound hcont.aestronglyMeasurable (3 * ‖Ψ‖ * ‖f‖) (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have h0 := ghirlandaGuerraDefect_abs_sub_le hn (law u) Ψ.continuous
      (fun A ↦ ContinuousMap.norm_coe_le_norm Ψ A) f.continuous continuous_const (δ := ‖f‖)
      fun x ↦ by rw [sub_zero]; exact ContinuousMap.norm_coe_le_norm f x
    rwa [ghirlandaGuerraDefect_const hn _ Ψ.continuous 0, sub_zero] at h0
  have hmono := integral_mono hInt_f ((integrable_const (3 * ‖Ψ‖ * δ)).add hIntP) hpt
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (integrable_const _) hIntP, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hmono
  have h3δ : 3 * ‖Ψ‖ * δ < ε / 2 := by
    have hlt : ‖Ψ‖ < ‖Ψ‖ + 1 := by linarith
    dsimp only [δ]
    calc 3 * ‖Ψ‖ * (ε / (6 * (‖Ψ‖ + 1)))
        < 3 * (‖Ψ‖ + 1) * (ε / (6 * (‖Ψ‖ + 1))) := by gcongr
      _ = ε / 2 := by field_simp [show (‖Ψ‖ + 1 : ℝ) ≠ 0 by positivity]; ring
  linarith

end GenAsymptoticGG

end ProbabilityTheory
