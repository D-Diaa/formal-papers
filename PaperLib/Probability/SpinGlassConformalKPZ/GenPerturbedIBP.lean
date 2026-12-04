module

public import PaperLib.Probability.SpinGlassConformalKPZ.GenPerturbedOverlap
public import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedIBP

import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Generalized Gaussian Integration by Parts and Monomial Defect Bound

Proves coordinatewise Gaussian integration by parts in the perturbation fields `z`
(`genPertIBP_z`), defines `genPertTermMean` and `genPertTermVar`, and derives the monomial
Ghirlanda–Guerra defect bound `abs_ghirlandaGuerraDefect_gen_monomial_le` for any measurable base
Hamiltonian `H₀ : Ω₀ → S → ℝ`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal InnerProductSpace

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

section GenPerturbedIBP

private lemma genPertHamiltonian_update_eq {N P : ℕ} (s : ℝ) (u : Fin P → ℝ)
    (z : PertSpinIdx N P → ℝ) (p : Fin P) (α : Fin (p.1 + 1) → Fin N) (x : ℝ)
    (σ : Fin N → Bool) :
    pertHamiltonian s u (Function.update z ⟨p, α⟩ x) σ =
      pertHamiltonian s u (Function.update z ⟨p, α⟩ 0) σ +
        (s * pertWeight p.1 * u p * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
          ∏ j : Fin (p.1 + 1), isingSpin (σ (α j))) * x := by
  let z0 : PertSpinIdx N P → ℝ := Function.update z ⟨p, α⟩ 0
  have hterm_ne (q : Fin P) (hq : q ≠ p) :
      pertTermField q (Function.update z ⟨p, α⟩ x) σ = pertTermField q z0 σ := by
    simp only [pertTermField_def]
    congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hne : (⟨q, β⟩ : PertSpinIdx N P) ≠ ⟨p, α⟩ := fun h ↦ hq (congrArg Sigma.fst h)
    simp [z0, Function.update_of_ne hne]
  have hterm_p :
      pertTermField p (Function.update z ⟨p, α⟩ x) σ =
        pertTermField p z0 σ +
          (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
            (x * ∏ j : Fin (p.1 + 1), isingSpin (σ (α j))) := by
    simp only [pertTermField_def]
    have hsub (β : Fin (p.1 + 1) → Fin N) :
        Function.update z ⟨p, α⟩ x ⟨p, β⟩ * (∏ j : Fin (p.1 + 1), isingSpin (σ (β j))) -
          z0 ⟨p, β⟩ * (∏ j : Fin (p.1 + 1), isingSpin (σ (β j))) =
          if β = α then x * ∏ j : Fin (p.1 + 1), isingSpin (σ (α j)) else 0 := by
      by_cases hba : β = α
      · subst hba; simp [z0]
      · simp [z0, hba]
    have hdiff :
        (∑ β : Fin (p.1 + 1) → Fin N,
          Function.update z ⟨p, α⟩ x ⟨p, β⟩ * ∏ j : Fin (p.1 + 1), isingSpin (σ (β j))) -
        (∑ β : Fin (p.1 + 1) → Fin N,
          z0 ⟨p, β⟩ * ∏ j : Fin (p.1 + 1), isingSpin (σ (β j))) =
        x * ∏ j : Fin (p.1 + 1), isingSpin (σ (α j)) := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hsub]
      simp
    rw [eq_add_of_sub_eq hdiff]
    ring
  rw [pertHamiltonian_def, pertHamiltonian_def]
  have hsum_diff :
      (∑ q : Fin P, pertWeight q.1 * u q * pertTermField q (Function.update z ⟨p, α⟩ x) σ) -
      (∑ q : Fin P, pertWeight q.1 * u q * pertTermField q z0 σ) =
        pertWeight p.1 * u p *
          ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
            (x * ∏ j : Fin (p.1 + 1), isingSpin (σ (α j)))) := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_eq_single p (fun q _ hqp ↦ by rw [hterm_ne q hqp, sub_self])
        (fun hm ↦ absurd (Finset.mem_univ p) hm), hterm_p]
    ring
  have heq :
      (∑ q : Fin P, pertWeight q.1 * u q * pertTermField q (Function.update z ⟨p, α⟩ x) σ) =
        (∑ q : Fin P, pertWeight q.1 * u q * pertTermField q z0 σ) +
          pertWeight p.1 * u p *
            ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
              (x * ∏ j : Fin (p.1 + 1), isingSpin (σ (α j)))) := by linarith
  rw [heq]
  ring

private lemma hasDerivAt_genPertWeight_update {N : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin N → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) (p : Fin N) (α : Fin (p.1 + 1) → Fin N)
    (σ : S) (x : ℝ) :
    let a : S → ℝ := fun τ ↦
      s * pertWeight p.1 * u p * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
        ∏ j : Fin (p.1 + 1), isingSpin (restr τ (α j))
    let w : ℝ → S → ℝ := fun t τ ↦
      genPertWeight H₀ restr s u q₀ (Function.update z ⟨p, α⟩ t) τ
    HasDerivAt (fun t ↦ w t σ) (w x σ * (a σ - ∑ τ : S, w x τ * a τ)) x := by
  intro a w
  let b : S → ℝ := fun τ ↦ H₀ q₀ τ + pertHamiltonian s u (Function.update z ⟨p, α⟩ 0) (restr τ)
  have hexp_eq (t : ℝ) (τ : S) :
      Real.exp (H₀ q₀ τ + pertHamiltonian s u (Function.update z ⟨p, α⟩ t) (restr τ)) =
        Real.exp (b τ + a τ * t) := by
    rw [genPertHamiltonian_update_eq s u z p α t (restr τ)]
    congr 1; dsimp only [b, a]; ring
  have hnum (τ : S) :
      HasDerivAt (fun t ↦ Real.exp (b τ + a τ * t))
        (Real.exp (b τ + a τ * x) * a τ) x := by
    have hl : HasDerivAt (fun t : ℝ ↦ b τ + a τ * t) (a τ) x := by
      simpa using ((hasDerivAt_id x).const_mul (a τ)).const_add (b τ)
    simpa using hl.exp
  have hden :
      HasDerivAt (fun t ↦ genPertPartition H₀ restr s u q₀ (Function.update z ⟨p, α⟩ t))
        (∑ τ : S, Real.exp (b τ + a τ * x) * a τ) x := by
    have hfun : (fun t ↦ genPertPartition H₀ restr s u q₀ (Function.update z ⟨p, α⟩ t)) =
        fun t ↦ ∑ τ : S, Real.exp (b τ + a τ * t) := by
      ext t; rw [genPertPartition_def]; exact Finset.sum_congr rfl fun τ _ ↦ hexp_eq t τ
    rw [hfun]
    exact HasDerivAt.fun_sum fun τ _ ↦ hnum τ
  have hnum_σ :
      HasDerivAt (fun t ↦ Real.exp (H₀ q₀ σ +
          pertHamiltonian s u (Function.update z ⟨p, α⟩ t) (restr σ)))
        (Real.exp (b σ + a σ * x) * a σ) x := by
    have hfun : (fun t ↦ Real.exp (H₀ q₀ σ +
          pertHamiltonian s u (Function.update z ⟨p, α⟩ t) (restr σ))) =
        fun t ↦ Real.exp (b σ + a σ * t) := funext fun t ↦ hexp_eq t σ
    rw [hfun]
    exact hnum σ
  have hz_pos := genPertPartition_pos H₀ restr s u q₀ (Function.update z ⟨p, α⟩ x)
  have hdiv := hnum_σ.div hden hz_pos.ne'
  refine hdiv.congr_deriv ?_
  set Z := genPertPartition H₀ restr s u q₀ (Function.update z ⟨p, α⟩ x)
  have hw_eq (τ : S) : w x τ = Real.exp (b τ + a τ * x) / Z := by
    change Real.exp _ / _ = _; rw [hexp_eq x τ]
  simp_rw [hw_eq, hexp_eq x σ, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  field_simp [hz_pos.ne']

private lemma hasDerivAt_prod_genPertWeight {S K : Type*} {s : Finset K}
    {w : ℝ → S → ℝ} {d : S → ℝ} {τ : K → S} {x : ℝ}
    (hw : ∀ i ∈ s, HasDerivAt (fun t ↦ w t (τ i)) (w x (τ i) * d (τ i)) x) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, w t (τ i))
      ((∏ i ∈ s, w x (τ i)) * ∑ i ∈ s, d (τ i)) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert j s hj ih =>
    have hj_d := hw j (Finset.mem_insert_self j s)
    have hs_d := ih fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hfun : (fun t ↦ ∏ i ∈ insert j s, w t (τ i)) =
        fun t ↦ w t (τ j) * ∏ i ∈ s, w t (τ i) := by
      ext t; rw [Finset.prod_insert hj]
    rw [hfun]
    refine (hj_d.mul hs_d).congr_deriv ?_
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    ring

private lemma abs_sum_prod_genPertWeight_mul_mul_le {N n : ℕ} {Ω₀ S : Type*}
    [Fintype S] [Nonempty S] (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (sc : ℝ)
    (u : Fin N → ℝ) (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) (a b A B : (Fin n → S) → ℝ)
    (h : ∀ τ, |a τ * b τ| ≤ A τ * B τ) :
    |∑ τ : Fin n → S, (∏ i : Fin n, genPertWeight H₀ restr sc u q₀ z (τ i)) * a τ * b τ| ≤
      ∑ τ : Fin n → S, (∏ i : Fin n, genPertWeight H₀ restr sc u q₀ z (τ i)) * (A τ * B τ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
  rw [mul_assoc, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
    genPertWeight_nonneg _ _ _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (h τ) (Finset.prod_nonneg fun i _ ↦
    genPertWeight_nonneg _ _ _ _ _ _ _)

private lemma genPertIBP_z_coord {N : ℕ} {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (u : Fin N → ℝ) (n : ℕ)
    (p : Fin N) (α : Fin (p.1 + 1) → Fin N) (ψ : (Fin n → S) → ℝ) :
    let a : S → ℝ := fun τ ↦
      pertScale N * pertWeight p.1 * u p * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
        ∏ j : Fin (p.1 + 1), isingSpin (restr τ (α j))
    (∫ q : Ω₀ × (PertSpinIdx N N → ℝ),
      q.2 ⟨p, α⟩ * ∑ τ : Fin n → S,
        (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * ψ τ
      ∂(P₀.prod (pertCouplingMeasure N N))) =
    ∫ q : Ω₀ × (PertSpinIdx N N → ℝ),
      ∑ τ : Fin n → S,
        (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
          ψ τ * (∑ i : Fin n, a (τ i) -
            (n : ℝ) * ∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' * a σ')
      ∂(P₀.prod (pertCouplingMeasure N N)) := by
  intro a
  let M : ℝ := ∑ τ : Fin n → S, |ψ τ|
  let A : ℝ := |pertScale N * pertWeight p.1 * u p * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹|
  have ha_le (σ : S) : |a σ| ≤ A := by
    dsimp only [a, A]; rw [abs_mul, Finset.abs_prod]; simp [abs_isingSpin]
  let F (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) : ℝ :=
    ∑ τ : Fin n → S, (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q₀ z (τ i)) * ψ τ
  let DF (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) : ℝ :=
    ∑ τ : Fin n → S,
      (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q₀ z (τ i)) * ψ τ *
        (∑ i : Fin n, a (τ i) -
          (n : ℝ) * ∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q₀ z σ' * a σ')
  have hF_le (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) : |F q₀ z| ≤ M := by
    calc |F q₀ z|
        ≤ ∑ τ : Fin n → S,
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q₀ z (τ i)) * |ψ τ| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun τ _ ↦ by
            rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
              genPertWeight_nonneg _ _ _ _ _ _ _)]
      _ ≤ ∑ τ : Fin n → S, 1 * |ψ τ| :=
          Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_right
            (prod_genPertWeight_le_one _ _ _ _ _ _ _) (abs_nonneg _)
      _ = M := by simp [M]
  have hDF_le (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) : |DF q₀ z| ≤ M * (2 * (n : ℝ) * A) := by
    have hdiff_le (τ : Fin n → S) :
        |∑ i : Fin n, a (τ i) -
          (n : ℝ) * ∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q₀ z σ' * a σ'| ≤
          2 * (n : ℝ) * A := by
      have h1 : |∑ i : Fin n, a (τ i)| ≤ (n : ℝ) * A :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ha_le (τ i)).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]))
      have h2 : |∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q₀ z σ' * a σ'| ≤ A := by
        calc |∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q₀ z σ' * a σ'|
            ≤ ∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q₀ z σ' * |a σ'| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              exact Finset.sum_congr rfl fun σ' _ ↦ by
                rw [abs_mul, abs_of_nonneg (genPertWeight_nonneg _ _ _ _ _ _ _)]
          _ ≤ ∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q₀ z σ' * A :=
              Finset.sum_le_sum fun σ' _ ↦
                mul_le_mul_of_nonneg_left (ha_le σ') (genPertWeight_nonneg _ _ _ _ _ _ _)
          _ = A := by rw [← Finset.sum_mul, sum_genPertWeight, one_mul]
      calc |∑ i : Fin n, a (τ i) - (n : ℝ) * ∑ σ',
              genPertWeight H₀ restr (pertScale N) u q₀ z σ' * a σ'|
          ≤ |∑ i : Fin n, a (τ i)| + |(n : ℝ) * ∑ σ',
              genPertWeight H₀ restr (pertScale N) u q₀ z σ' * a σ'| := abs_sub _ _
        _ ≤ (n : ℝ) * A + (n : ℝ) * A := by
            have h2' : |(n : ℝ) * ∑ σ' : S,
                genPertWeight H₀ restr (pertScale N) u q₀ z σ' * a σ'| ≤ (n : ℝ) * A := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
              exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
            exact add_le_add h1 h2'
        _ = 2 * (n : ℝ) * A := by ring
    calc |DF q₀ z|
        ≤ ∑ τ : Fin n → S,
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q₀ z (τ i)) *
              (|ψ τ| * (2 * (n : ℝ) * A)) := by
          exact abs_sum_prod_genPertWeight_mul_mul_le H₀ restr (pertScale N) u q₀ z ψ
            (fun τ ↦ ∑ i : Fin n, a (τ i) -
              (n : ℝ) * ∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q₀ z σ' * a σ')
            (fun τ ↦ |ψ τ|) (fun _ ↦ 2 * (n : ℝ) * A)
            fun τ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdiff_le τ) (abs_nonneg _)
      _ ≤ ∑ τ : Fin n → S, 1 * (|ψ τ| * (2 * (n : ℝ) * A)) :=
          Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_right
            (prod_genPertWeight_le_one _ _ _ _ _ _ _) (by positivity)
      _ = M * (2 * (n : ℝ) * A) := by simp only [one_mul, ← Finset.sum_mul, M]
  have hF_meas : Measurable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦ F q.1 q.2) :=
    Finset.measurable_sum Finset.univ fun τ _ ↦
      (Finset.measurable_prod Finset.univ fun i _ ↦
        measurable_genPertWeight_qz H₀ hH₀ restr (pertScale N) u (τ i)).mul measurable_const
  have hDF_meas : Measurable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦ DF q.1 q.2) :=
    Finset.measurable_sum Finset.univ fun τ _ ↦
      ((Finset.measurable_prod Finset.univ fun i _ ↦
        measurable_genPertWeight_qz H₀ hH₀ restr (pertScale N) u (τ i)).mul measurable_const).mul
        (measurable_const.sub (measurable_const.mul (Finset.measurable_sum Finset.univ fun σ' _ ↦
          (measurable_genPertWeight_qz H₀ hH₀ restr (pertScale N) u σ').mul measurable_const)))
  let idx : PertSpinIdx N N := ⟨p, α⟩
  have hL_int : Integrable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦ q.2 idx * F q.1 q.2)
      (P₀.prod (pertCouplingMeasure N N)) := by
    have hz_mem : Integrable (fun z : PertSpinIdx N N → ℝ ↦ |z idx|)
        (pertCouplingMeasure N N) :=
      (measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) idx
        ).integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    have hdom : Integrable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦ M * |q.2 idx|)
        (P₀.prod (pertCouplingMeasure N N)) :=
      (hz_mem.comp_snd P₀).const_mul M
    have hL_meas : Measurable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦ q.2 idx * F q.1 q.2) :=
      ((measurable_pi_apply idx : Measurable fun z : PertSpinIdx N N → ℝ ↦ z idx).comp
        measurable_snd).mul hF_meas
    refine hdom.mono' hL_meas.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hF_le q.1 q.2) (abs_nonneg _)
  have hR_int : Integrable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦ DF q.1 q.2)
      (P₀.prod (pertCouplingMeasure N N)) :=
    Integrable.of_bound hDF_meas.aestronglyMeasurable (M * (2 * (n : ℝ) * A))
      (.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hDF_le q.1 q.2)
  rw [integral_prod _ hL_int, integral_prod _ hR_int]
  refine integral_congr_ae (.of_forall fun q₀ ↦ ?_)
  dsimp only
  have hF_cont (z₀ : Ω₀) : Continuous (fun z : PertSpinIdx N N → ℝ ↦ F z₀ z) :=
    continuous_finsetSum Finset.univ fun τ _ ↦
      (continuous_finsetProd Finset.univ fun i _ ↦
        continuous_genPertWeight_z H₀ restr (pertScale N) u z₀ (τ i)).mul continuous_const
  have hDF_cont (z₀ : Ω₀) : Continuous (fun z : PertSpinIdx N N → ℝ ↦ DF z₀ z) :=
    continuous_finsetSum Finset.univ fun τ _ ↦
      ((continuous_finsetProd Finset.univ fun i _ ↦
        continuous_genPertWeight_z H₀ restr (pertScale N) u z₀ (τ i)).mul continuous_const).mul
        (continuous_const.sub (continuous_const.mul (continuous_finsetSum Finset.univ fun σ' _ ↦
          (continuous_genPertWeight_z H₀ restr (pertScale N) u z₀ σ').mul continuous_const)))
  have hLq₀ : Integrable (fun z : PertSpinIdx N N → ℝ ↦ z idx * F q₀ z)
      (pertCouplingMeasure N N) := by
    have hz_mem : Integrable (fun z : PertSpinIdx N N → ℝ ↦ |z idx|)
        (pertCouplingMeasure N N) :=
      (measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) idx
        ).integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    refine (hz_mem.const_mul M).mono'
      (((continuous_apply idx).mul (hF_cont q₀)).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hF_le q₀ z) (abs_nonneg _)
  have hRq₀ : Integrable (fun z : PertSpinIdx N N → ℝ ↦ DF q₀ z) (pertCouplingMeasure N N) :=
    Integrable.of_bound (hDF_cont q₀).aestronglyMeasurable
      (M * (2 * (n : ℝ) * A)) (.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hDF_le q₀ z)
  rw [pertCouplingMeasure_def] at hLq₀ hRq₀ ⊢
  rw [← TauCeti.integral_integral_update_pi _ idx hLq₀,
    ← TauCeti.integral_integral_update_pi _ idx hRq₀]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  let φ : ℝ → ℝ := fun t ↦ F q₀ (Function.update z idx t)
  have hφ_deriv (t : ℝ) : HasDerivAt φ (DF q₀ (Function.update z idx t)) t := by
    have hsum : HasDerivAt (fun t' ↦ ∑ τ : Fin n → S,
        (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q₀
          (Function.update z idx t') (τ i)) * ψ τ)
        (∑ τ : Fin n → S,
          ((∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q₀
              (Function.update z idx t) (τ i)) *
            ∑ i : Fin n, (a (τ i) - ∑ σ' : S,
              genPertWeight H₀ restr (pertScale N) u q₀
                (Function.update z idx t) σ' * a σ')) * ψ τ) t := by
      refine HasDerivAt.fun_sum fun τ _ ↦ ?_
      refine (hasDerivAt_prod_genPertWeight
        (w := fun t' σ ↦ genPertWeight H₀ restr (pertScale N) u q₀ (Function.update z idx t') σ)
        (d := fun σ ↦ a σ - ∑ σ' : S,
          genPertWeight H₀ restr (pertScale N) u q₀ (Function.update z idx t) σ' * a σ')
        (fun i _ ↦ hasDerivAt_genPertWeight_update H₀ restr
          (pertScale N) u q₀ z p α (τ i) t)).mul_const (ψ τ)
    refine hsum.congr_deriv ?_
    dsimp only [DF]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hφ_diff : Differentiable ℝ φ := fun t ↦ (hφ_deriv t).differentiableAt
  have hφ_der : deriv φ = fun t ↦ DF q₀ (Function.update z idx t) :=
    funext fun t ↦ (hφ_deriv t).deriv
  have hxφ_int : Integrable (fun t : ℝ ↦ t * φ t) (gaussianReal 0 1) := by
    have habs := TauCeti.Probability.integrable_abs_gaussianReal 0 1
    refine (habs.const_mul M).mono' ((continuous_id.mul hφ_diff.continuous).aestronglyMeasurable)
      (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hF_le q₀ (Function.update z idx t)) (abs_nonneg _)
  have hdφ_int : Integrable (deriv φ) (gaussianReal 0 1) := by
    rw [hφ_der]
    have hupd_cont : Continuous (fun t : ℝ ↦ Function.update z idx t) := by
      refine continuous_pi fun j ↦ ?_
      by_cases hj : j = idx
      · subst hj; exact continuous_id.congr (fun t ↦ (Function.update_self idx t z).symm)
      · exact continuous_const.congr (fun t ↦ (Function.update_of_ne hj t z).symm)
    have hcont_d : Continuous (fun t ↦ DF q₀ (Function.update z idx t)) :=
      (hDF_cont q₀).comp hupd_cont
    exact Integrable.of_bound hcont_d.aestronglyMeasurable (M * (2 * (n : ℝ) * A))
      (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hDF_le q₀ (Function.update z idx t))
  have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ hφ_diff
    hxφ_int hdφ_int
  simpa only [φ, Function.update_self, hφ_der] using hibp

private lemma inv_pow_mul_sum_prod_ising_gen {N : ℕ} (_hN : 1 ≤ N) (k : ℕ)
    (σ τ : Fin N → Bool) :
    ((N : ℝ) ^ k)⁻¹ * ∑ α : Fin k → Fin N,
        (∏ j : Fin k, isingSpin (σ (α j))) * (∏ j : Fin k, isingSpin (τ (α j))) =
      (siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) ^ k := by
  have hprod : ∑ α : Fin k → Fin N,
      (∏ j : Fin k, isingSpin (σ (α j))) * (∏ j : Fin k, isingSpin (τ (α j))) =
      (∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)) ^ k := by
    have h1 : ∀ α : Fin k → Fin N,
        (∏ j : Fin k, isingSpin (σ (α j))) * (∏ j : Fin k, isingSpin (τ (α j))) =
          ∏ j : Fin k, isingSpin (σ (α j)) * isingSpin (τ (α j)) := fun α ↦ by
      rw [← Finset.prod_mul_distrib]
    simp_rw [h1]
    exact (Fintype.prod_sum fun (_ : Fin k) (i : Fin N) ↦
      isingSpin (σ i) * isingSpin (τ i)).symm.trans (by simp)
  rw [hprod, siteOverlap_def, Finset.card_univ, Fintype.card_fin, mul_pow, inv_pow]
  rfl

lemma genPertIBP_z {N : ℕ} (hN : 1 ≤ N) {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) {n : ℕ} (hn : 1 ≤ n)
    (u : Fin N → ℝ) (p : Fin N) (ψ : (Fin n → S) → ℝ) :
    (∫ q : Ω₀ × (PertSpinIdx N N → ℝ),
      ∑ τ : Fin n → S,
        (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
          ψ τ * pertTermField p q.2 (restr (τ ⟨0, hn⟩))
      ∂(P₀.prod (pertCouplingMeasure N N))) =
    pertScale N * pertWeight p.1 * u p *
      ∫ q : Ω₀ × (PertSpinIdx N N → ℝ),
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ψ τ *
            ((∑ i : Fin n,
                (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
                  (isingSpin ∘ restr (τ i))) ^ (p.1 + 1)) -
              (n : ℝ) * ∑ σ' : S,
                genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                  (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
                    (isingSpin ∘ restr σ')) ^ (p.1 + 1))
        ∂(P₀.prod (pertCouplingMeasure N N)) := by
  let c₀ : ℝ := (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹
  let ψ_α (α : Fin (p.1 + 1) → Fin N) (τ : Fin n → S) : ℝ :=
    ψ τ * ∏ j : Fin (p.1 + 1), isingSpin (restr (τ ⟨0, hn⟩) (α j))
  let L_α (α : Fin (p.1 + 1) → Fin N) (q : Ω₀ × (PertSpinIdx N N → ℝ)) : ℝ :=
    c₀ * (q.2 ⟨p, α⟩ * ∑ τ : Fin n → S,
      (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * ψ_α α τ)
  let R_α (α : Fin (p.1 + 1) → Fin N) (q : Ω₀ × (PertSpinIdx N N → ℝ)) : ℝ :=
    c₀ * ∑ τ : Fin n → S,
      (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
        ψ_α α τ *
        (∑ i : Fin n, (pertScale N * pertWeight p.1 * u p * c₀ *
            ∏ j : Fin (p.1 + 1), isingSpin (restr (τ i) (α j))) -
          (n : ℝ) * ∑ σ' : S,
            genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
              (pertScale N * pertWeight p.1 * u p * c₀ *
                ∏ j : Fin (p.1 + 1), isingSpin (restr σ' (α j))))
  have hcoord (α : Fin (p.1 + 1) → Fin N) :
      (∫ q, L_α α q ∂(P₀.prod (pertCouplingMeasure N N))) =
        ∫ q, R_α α q ∂(P₀.prod (pertCouplingMeasure N N)) := by
    dsimp only [L_α, R_α]
    rw [integral_const_mul, integral_const_mul]
    congr 1
    exact genPertIBP_z_coord P₀ H₀ hH₀ restr u n p α (ψ_α α)
  have hL_int (α : Fin (p.1 + 1) → Fin N) :
      Integrable (L_α α) (P₀.prod (pertCouplingMeasure N N)) := by
    let M : ℝ := ∑ τ : Fin n → S, |ψ τ|
    have hψ_bdd (τ : Fin n → S) : |ψ_α α τ| ≤ M := by
      dsimp only [ψ_α]; rw [abs_mul, Finset.abs_prod]
      simp only [abs_isingSpin, Finset.prod_const_one, mul_one]
      exact Finset.single_le_sum (fun τ' _ ↦ abs_nonneg (ψ τ')) (Finset.mem_univ τ)
    have hF_le (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
        |∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ψ_α α τ| ≤ M := by
      calc |∑ τ : Fin n → S,
              (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
                ψ_α α τ|
          ≤ ∑ τ : Fin n → S,
              (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
                |ψ_α α τ| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            exact Finset.sum_congr rfl fun τ _ ↦ by
              rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
                genPertWeight_nonneg _ _ _ _ _ _ _)]
        _ ≤ ∑ τ : Fin n → S,
              (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * M :=
            Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (hψ_bdd τ)
              (Finset.prod_nonneg fun i _ ↦ genPertWeight_nonneg _ _ _ _ _ _ _)
        _ = M := by
            rw [← Finset.sum_mul, ← Fintype.sum_pow (fun σ ↦
              genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ) n]
            simp [sum_genPertWeight]
    have hmeas_sum : Measurable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * ψ_α α τ) :=
      Finset.measurable_sum Finset.univ fun τ _ ↦
        (Finset.measurable_prod Finset.univ fun i _ ↦
          measurable_genPertWeight_qz H₀ hH₀ restr (pertScale N) u (τ i)).mul measurable_const
    have hmeas : Measurable (L_α α) :=
      measurable_const.mul
        (((measurable_pi_apply (⟨p, α⟩ : PertSpinIdx N N) :
          Measurable fun z : PertSpinIdx N N → ℝ ↦ z ⟨p, α⟩).comp measurable_snd).mul hmeas_sum)
    have hz_mem : Integrable (fun z : PertSpinIdx N N → ℝ ↦ |z ⟨p, α⟩|)
        (pertCouplingMeasure N N) :=
      (measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) ⟨p, α⟩
        ).integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    have hdom : Integrable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦ |c₀| * M * |q.2 ⟨p, α⟩|)
        (P₀.prod (pertCouplingMeasure N N)) :=
      (hz_mem.comp_snd P₀).const_mul (|c₀| * M)
    refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [L_α]; rw [abs_mul, abs_mul]
    calc |c₀| * (|q.2 ⟨p, α⟩| * |∑ τ, _|)
        ≤ |c₀| * (|q.2 ⟨p, α⟩| * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hF_le q) (abs_nonneg _))
            (abs_nonneg _)
      _ = |c₀| * M * |q.2 ⟨p, α⟩| := by ring
  have hR_int (α : Fin (p.1 + 1) → Fin N) :
      Integrable (R_α α) (P₀.prod (pertCouplingMeasure N N)) := by
    have hmeas : Measurable (R_α α) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun τ _ ↦
        ((Finset.measurable_prod Finset.univ fun i _ ↦
          measurable_genPertWeight_qz H₀ hH₀ restr (pertScale N) u (τ i)).mul measurable_const).mul
          (measurable_const.sub (measurable_const.mul (Finset.measurable_sum Finset.univ fun σ' _ ↦
            (measurable_genPertWeight_qz H₀ hH₀ restr (pertScale N) u σ').mul measurable_const))))
    let B : ℝ := |c₀| * (∑ τ : Fin n → S, |ψ τ|) *
      (2 * (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀|)
    refine Integrable.of_bound hmeas.aestronglyMeasurable B (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [R_α]; rw [abs_mul]
    have hdiff_le (τ : Fin n → S) :
        |∑ i : Fin n, (pertScale N * pertWeight p.1 * u p * c₀ *
            ∏ j : Fin (p.1 + 1), isingSpin (restr (τ i) (α j))) -
          (n : ℝ) * ∑ σ' : S,
            genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
              (pertScale N * pertWeight p.1 * u p * c₀ *
                ∏ j : Fin (p.1 + 1), isingSpin (restr σ' (α j)))| ≤
          2 * (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀| := by
      have ha1 (σ : S) :
          |pertScale N * pertWeight p.1 * u p * c₀ *
            ∏ j : Fin (p.1 + 1), isingSpin (restr σ (α j))| =
            |pertScale N * pertWeight p.1 * u p * c₀| := by
        rw [abs_mul, Finset.abs_prod]; simp [abs_isingSpin]
      have h1 : |∑ i : Fin n, (pertScale N * pertWeight p.1 * u p * c₀ *
          ∏ j : Fin (p.1 + 1), isingSpin (restr (τ i) (α j)))| ≤
          (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀| :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
          (ha1 (τ i)).le).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
      have h2 : |∑ σ' : S,
          genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
            (pertScale N * pertWeight p.1 * u p * c₀ *
              ∏ j : Fin (p.1 + 1), isingSpin (restr σ' (α j)))| ≤
          |pertScale N * pertWeight p.1 * u p * c₀| := by
        calc |∑ σ' : S, _|
            ≤ ∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                  |pertScale N * pertWeight p.1 * u p * c₀| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              exact Finset.sum_congr rfl fun σ' _ ↦ by
                rw [abs_mul, abs_of_nonneg (genPertWeight_nonneg _ _ _ _ _ _ _), ha1 σ']
          _ = |pertScale N * pertWeight p.1 * u p * c₀| := by
              rw [← Finset.sum_mul, sum_genPertWeight, one_mul]
      calc |∑ i : Fin n, _ - (n : ℝ) * ∑ σ' : S, _|
          ≤ |∑ i : Fin n, _| + |(n : ℝ) * ∑ σ' : S, _| := abs_sub _ _
        _ ≤ (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀| +
              (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀| := by
            have h2' : |(n : ℝ) * ∑ σ' : S,
                genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                  (pertScale N * pertWeight p.1 * u p * c₀ *
                    ∏ j : Fin (p.1 + 1), isingSpin (restr σ' (α j)))| ≤
                (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀| := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
              exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
            exact add_le_add h1 h2'
        _ = 2 * (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀| := by ring
    have hψ_bdd (τ : Fin n → S) : |ψ_α α τ| ≤ |ψ τ| := by
      dsimp only [ψ_α]; rw [abs_mul, Finset.abs_prod]; simp [abs_isingSpin]
    calc |c₀| * |∑ τ : Fin n → S, _|
        ≤ |c₀| * ∑ τ : Fin n → S,
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
              (|ψ τ| * (2 * (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀|)) := by
          refine mul_le_mul_of_nonneg_left (abs_sum_prod_genPertWeight_mul_mul_le H₀ restr
            (pertScale N) u q.1 q.2 (ψ_α α)
            (fun τ ↦ ∑ i : Fin n,
                pertScale N * pertWeight p.1 * u p * c₀ *
                  ∏ j : Fin (p.1 + 1), isingSpin (restr (τ i) (α j)) -
              (n : ℝ) * ∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                (pertScale N * pertWeight p.1 * u p * c₀ *
                  ∏ j : Fin (p.1 + 1), isingSpin (restr σ' (α j))))
            (fun τ ↦ |ψ τ|)
            (fun _ ↦ 2 * (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀|)
            fun τ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hψ_bdd τ) (hdiff_le τ) (abs_nonneg _) (abs_nonneg _))
            (abs_nonneg _)
      _ ≤ |c₀| * ∑ τ : Fin n → S,
            1 * (|ψ τ| * (2 * (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀|)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦
            mul_le_mul_of_nonneg_right (prod_genPertWeight_le_one _ _ _ _ _ _ _) (by positivity))
            (abs_nonneg _)
      _ = B := by simp only [one_mul, ← Finset.sum_mul, B]; ring
  have hsum_eq :
      (∫ q, ∑ α : Fin (p.1 + 1) → Fin N, L_α α q ∂(P₀.prod (pertCouplingMeasure N N))) =
        ∫ q, ∑ α : Fin (p.1 + 1) → Fin N, R_α α q ∂(P₀.prod (pertCouplingMeasure N N)) := by
    rw [integral_finsetSum Finset.univ fun α _ ↦ hL_int α,
      integral_finsetSum Finset.univ fun α _ ↦ hR_int α]
    exact Finset.sum_congr rfl fun α _ ↦ hcoord α
  have hL_pt (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
      (∑ α : Fin (p.1 + 1) → Fin N, L_α α q) =
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ψ τ * pertTermField p q.2 (restr (τ ⟨0, hn⟩)) := by
    dsimp only [L_α, ψ_α]
    rw [← Finset.mul_sum]
    have hswap : (∑ α : Fin (p.1 + 1) → Fin N, q.2 ⟨p, α⟩ *
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            (ψ τ * ∏ j : Fin (p.1 + 1), isingSpin (restr (τ ⟨0, hn⟩) (α j)))) =
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ψ τ * ∑ α : Fin (p.1 + 1) → Fin N,
              q.2 ⟨p, α⟩ * ∏ j : Fin (p.1 + 1), isingSpin (restr (τ ⟨0, hn⟩) (α j)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [pertTermField_def]; dsimp only [c₀]; ring
  have hR_pt (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
      (∑ α : Fin (p.1 + 1) → Fin N, R_α α q) =
        pertScale N * pertWeight p.1 * u p *
          ∑ τ : Fin n → S,
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
              ψ τ *
              ((∑ i : Fin n,
                  (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
                    (isingSpin ∘ restr (τ i))) ^ (p.1 + 1)) -
                (n : ℝ) * ∑ σ' : S,
                  genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                    (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
                      (isingSpin ∘ restr σ')) ^ (p.1 + 1)) := by
    have hc₀ : c₀ * c₀ = ((N : ℝ) ^ (p.1 + 1))⁻¹ := by
      dsimp only [c₀]; rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    dsimp only [R_α, ψ_α]
    rw [← Finset.mul_sum]
    have hswap : (∑ α : Fin (p.1 + 1) → Fin N, ∑ τ : Fin n → S,
        (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
          (ψ τ * ∏ j : Fin (p.1 + 1), isingSpin (restr (τ ⟨0, hn⟩) (α j))) *
          (∑ i : Fin n, (pertScale N * pertWeight p.1 * u p * c₀ *
              ∏ j : Fin (p.1 + 1), isingSpin (restr (τ i) (α j))) -
            (n : ℝ) * ∑ σ' : S,
              genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                (pertScale N * pertWeight p.1 * u p * c₀ *
                  ∏ j : Fin (p.1 + 1), isingSpin (restr σ' (α j))))) =
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ψ τ * (pertScale N * pertWeight p.1 * u p * c₀) *
            ((∑ i : Fin n, ∑ α : Fin (p.1 + 1) → Fin N,
                (∏ j : Fin (p.1 + 1), isingSpin (restr (τ ⟨0, hn⟩) (α j))) *
                  (∏ j : Fin (p.1 + 1), isingSpin (restr (τ i) (α j)))) -
              (n : ℝ) * ∑ σ' : S,
                genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                  ∑ α : Fin (p.1 + 1) → Fin N,
                    (∏ j : Fin (p.1 + 1), isingSpin (restr (τ ⟨0, hn⟩) (α j))) *
                      (∏ j : Fin (p.1 + 1), isingSpin (restr σ' (α j)))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hterm_α (α : Fin (p.1 + 1) → Fin N) :
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            (ψ τ * ∏ j : Fin (p.1 + 1), isingSpin (restr (τ ⟨0, hn⟩) (α j))) *
            (∑ i : Fin n, (pertScale N * pertWeight p.1 * u p * c₀ *
                ∏ j : Fin (p.1 + 1), isingSpin (restr (τ i) (α j))) -
              (n : ℝ) * ∑ σ' : S,
                genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                  (pertScale N * pertWeight p.1 * u p * c₀ *
                    ∏ j : Fin (p.1 + 1), isingSpin (restr σ' (α j)))) =
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
              ψ τ * (pertScale N * pertWeight p.1 * u p * c₀) *
              ((∑ i : Fin n,
                  (∏ j : Fin (p.1 + 1), isingSpin (restr (τ ⟨0, hn⟩) (α j))) *
                    (∏ j : Fin (p.1 + 1), isingSpin (restr (τ i) (α j)))) -
                (n : ℝ) * ∑ σ' : S,
                  genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                    ((∏ j : Fin (p.1 + 1), isingSpin (restr (τ ⟨0, hn⟩) (α j))) *
                      (∏ j : Fin (p.1 + 1), isingSpin (restr σ' (α j))))) := by
        simp only [Finset.mul_sum, mul_sub]; ring_nf
      simp_rw [hterm_α, ← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1
      refine congrArg₂ (fun a b : ℝ ↦ a - b) ?_ ?_
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      · rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun σ' _ ↦ by rw [← Finset.mul_sum]
    rw [hswap, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    let Sτ : ℝ :=
      (∑ i : Fin n, ∑ α : Fin (p.1 + 1) → Fin N,
          (∏ j : Fin (p.1 + 1), isingSpin (restr (τ ⟨0, hn⟩) (α j))) *
            (∏ j : Fin (p.1 + 1), isingSpin (restr (τ i) (α j)))) -
        (n : ℝ) * ∑ σ' : S,
          genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
            ∑ α : Fin (p.1 + 1) → Fin N,
              (∏ j : Fin (p.1 + 1), isingSpin (restr (τ ⟨0, hn⟩) (α j))) *
                (∏ j : Fin (p.1 + 1), isingSpin (restr σ' (α j)))
    have hscale : c₀ * ((∏ i : Fin n,
          genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
        ψ τ * (pertScale N * pertWeight p.1 * u p * c₀) * Sτ) =
        pertScale N * pertWeight p.1 * u p *
          ((∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ψ τ) * (((N : ℝ) ^ (p.1 + 1))⁻¹ * Sτ) := by
      calc c₀ * ((∏ i, _) * ψ τ * (pertScale N * pertWeight p.1 * u p * c₀) * Sτ)
          = pertScale N * pertWeight p.1 * u p * ((∏ i, _) * ψ τ) * ((c₀ * c₀) * Sτ) := by ring
        _ = _ := by rw [hc₀]
    rw [hscale]
    dsimp only [Sτ]
    rw [mul_sub, Finset.mul_sum, mul_left_comm ((N : ℝ) ^ (p.1 + 1))⁻¹ (n : ℝ), Finset.mul_sum]
    have h1 (i : Fin n) :
        ((N : ℝ) ^ (p.1 + 1))⁻¹ * ∑ α : Fin (p.1 + 1) → Fin N,
          (∏ j : Fin (p.1 + 1), isingSpin (restr (τ ⟨0, hn⟩) (α j))) *
            (∏ j : Fin (p.1 + 1), isingSpin (restr (τ i) (α j))) =
          (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
            (isingSpin ∘ restr (τ i))) ^ (p.1 + 1) :=
      inv_pow_mul_sum_prod_ising_gen hN (p.1 + 1) (restr (τ ⟨0, hn⟩)) (restr (τ i))
    have h2 (σ' : S) :
        ((N : ℝ) ^ (p.1 + 1))⁻¹ *
          (genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
            ∑ α : Fin (p.1 + 1) → Fin N,
              (∏ j : Fin (p.1 + 1), isingSpin (restr (τ ⟨0, hn⟩) (α j))) *
                (∏ j : Fin (p.1 + 1), isingSpin (restr σ' (α j)))) =
          genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
            (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
              (isingSpin ∘ restr σ')) ^ (p.1 + 1) := by
      rw [mul_left_comm, inv_pow_mul_sum_prod_ising_gen hN (p.1 + 1)
        (restr (τ ⟨0, hn⟩)) (restr σ')]
    simp_rw [h1, h2]; ring
  simp_rw [hL_pt, hR_pt] at hsum_eq
  rwa [integral_const_mul] at hsum_eq

/-- Quenched generalized perturbed Gibbs average of the `(p + 1)`-spin field. -/
noncomputable def genPertTermMean {N : ℕ} {Ω₀ S : Type*} [Fintype S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool))
    (u : Fin N → ℝ) (p : Fin N) (q : Ω₀ × (PertSpinIdx N N → ℝ)) : ℝ :=
  ∑ σ : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ * pertTermField p q.2 (restr σ)

/-- Quenched generalized perturbed Gibbs variance of the `(p + 1)`-spin field. -/
noncomputable def genPertTermVar {N : ℕ} {Ω₀ S : Type*} [Fintype S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool))
    (u : Fin N → ℝ) (p : Fin N) (q : Ω₀ × (PertSpinIdx N N → ℝ)) : ℝ :=
  ∑ σ : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ *
    (pertTermField p q.2 (restr σ) - genPertTermMean H₀ restr u p q) ^ 2

lemma genPertTermMean_def {N : ℕ} {Ω₀ S : Type*} [Fintype S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool))
    (u : Fin N → ℝ) (p : Fin N) (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
    genPertTermMean H₀ restr u p q =
      ∑ σ : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ *
        pertTermField p q.2 (restr σ) := rfl

lemma genPertTermVar_def {N : ℕ} {Ω₀ S : Type*} [Fintype S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool))
    (u : Fin N → ℝ) (p : Fin N) (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
    genPertTermVar H₀ restr u p q =
      ∑ σ : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ *
        (pertTermField p q.2 (restr σ) - genPertTermMean H₀ restr u p q) ^ 2 := rfl

lemma measurable_genPertTermMean {N : ℕ} {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    [Fintype S] (H₀ : Ω₀ → S → ℝ)
    (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ) (restr : S → (Fin N → Bool))
    (u : Fin N → ℝ) (p : Fin N) :
    Measurable (genPertTermMean H₀ restr u p) :=
  Finset.measurable_sum Finset.univ fun σ _ ↦
    (measurable_genPertWeight_qz H₀ hH₀ restr (pertScale N) u σ).mul
      ((continuous_pertTermField p (restr σ)).measurable.comp measurable_snd)

private lemma abs_pertTermField_le {N P : ℕ} (p : Fin P) (z : PertSpinIdx N P → ℝ)
    (σ : Fin N → Bool) :
    |pertTermField p z σ| ≤
      (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ * ∑ α : Fin (p.1 + 1) → Fin N, |z ⟨p, α⟩| := by
  rw [pertTermField_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [abs_mul, Finset.abs_prod]; simp [abs_isingSpin]

lemma genPertTermMean_abs_le_B0 {N : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool))
    (u : Fin N → ℝ) (p : Fin N) (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
    |genPertTermMean H₀ restr u p q| ≤
      (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ * ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩| := by
  have hX (σ : Fin N → Bool) := abs_pertTermField_le p q.2 σ
  rw [genPertTermMean_def]
  calc |∑ σ : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ *
          pertTermField p q.2 (restr σ)|
      ≤ ∑ σ : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ *
          |pertTermField p q.2 (restr σ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun σ _ ↦ by
          rw [abs_mul, abs_of_nonneg (genPertWeight_nonneg _ _ _ _ _ _ _)]
    _ ≤ ∑ σ : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ *
          ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ * ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|) :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left (hX (restr σ)) (genPertWeight_nonneg _ _ _ _ _ _ _)
    _ = _ := by rw [← Finset.sum_mul, sum_genPertWeight, one_mul]

lemma integrable_genPertFieldBound_one {N : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (p : Fin N) :
    Integrable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
      (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ * ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|)
      (P₀.prod (pertCouplingMeasure N N)) := by
  have hz_mem (α : Fin (p.1 + 1) → Fin N) :
      Integrable (fun z : PertSpinIdx N N → ℝ ↦ |z ⟨p, α⟩|) (pertCouplingMeasure N N) :=
    (measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) ⟨p, α⟩
      ).integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  exact (integrable_finsetSum Finset.univ fun α _ ↦ (hz_mem α).comp_snd P₀).const_mul _

lemma integrable_genPertTermMean {N : ℕ} {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (u : Fin N → ℝ) (p : Fin N) :
    Integrable (genPertTermMean H₀ restr u p) (P₀.prod (pertCouplingMeasure N N)) :=
  (integrable_genPertFieldBound_one P₀ p).mono'
    (measurable_genPertTermMean H₀ hH₀ restr u p).aestronglyMeasurable
    (.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact genPertTermMean_abs_le_B0 H₀ restr u p q)

lemma integral_genPertTermMean_eq {N : ℕ} (hN : 1 ≤ N) {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (u : Fin N → ℝ) (p : Fin N) :
    (∫ q, genPertTermMean H₀ restr u p q ∂(P₀.prod (pertCouplingMeasure N N))) =
      pertScale N * pertWeight p.1 * u p *
        (1 - ∫ Q, (Q (0, 1) : ℝ) ^ (p.1 + 1)
          ∂(genPertOverlapLawAt N P₀ H₀ hH₀ restr u : Measure OverlapArray)) := by
  let ψ1 : (Fin 1 → S) → ℝ := fun _ ↦ 1
  have hibp := genPertIBP_z hN P₀ H₀ hH₀ restr (n := 1) le_rfl u p ψ1
  let eqv1 : (Fin 1 → S) ≃ S :=
    ⟨fun τ ↦ τ 0, fun σ _ ↦ σ, fun τ ↦ funext fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
  have hLHS :
      (∫ q : Ω₀ × (PertSpinIdx N N → ℝ),
        ∑ τ : Fin 1 → S,
          (∏ i : Fin 1, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ψ1 τ * pertTermField p q.2 (restr (τ ⟨0, Nat.zero_lt_one⟩))
        ∂(P₀.prod (pertCouplingMeasure N N))) =
        ∫ q, genPertTermMean H₀ restr u p q ∂(P₀.prod (pertCouplingMeasure N N)) := by
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only
    rw [Fintype.sum_equiv eqv1 _ (fun σ ↦
        genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ * pertTermField p q.2 (restr σ))
      fun τ ↦ by dsimp only [ψ1, eqv1]; rw [Fin.prod_univ_one, mul_one]; rfl]
    rfl
  let Φ2 : (Fin 2 × Fin 2 → Set.Icc (-1 : ℝ) 1) → ℝ := fun A ↦ (A (0, 1) : ℝ) ^ (p.1 + 1)
  have hΦ2c : Continuous Φ2 := (continuous_subtype_val.comp (continuous_apply (0, 1))).pow (p.1 + 1)
  have hΦ2b : ∀ A, |Φ2 A| ≤ 1 := fun A ↦ by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (A (0, 1)).2)
  have hov2 := integral_genPertOverlapLawAt_principal
    hN P₀ H₀ hH₀ restr u 2 hΦ2c.measurable ⟨1, hΦ2b⟩
  let eqv2 : (Fin 2 → S) ≃ (S × S) :=
    ⟨fun τ ↦ (τ 0, τ 1), fun s ↦ Fin.cons s.1 (fun _ ↦ s.2),
      fun τ ↦ funext fun i ↦ by fin_cases i <;> rfl, fun s ↦ by ext <;> simp⟩
  have hRHS_pt (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
      (∑ τ : Fin 1 → S,
        (∏ i : Fin 1, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
          ψ1 τ * ((∑ i : Fin 1,
              (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, Nat.zero_lt_one⟩))
                (isingSpin ∘ restr (τ i))) ^ (p.1 + 1)) -
            ((1 : ℕ) : ℝ) * ∑ σ' : S,
              genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, Nat.zero_lt_one⟩))
                  (isingSpin ∘ restr σ')) ^ (p.1 + 1))) =
        1 - ∑ τ : Fin 2 → S,
          (∏ i : Fin 2, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            (siteOverlap Finset.univ (isingSpin ∘ restr (τ 0))
              (isingSpin ∘ restr (τ 1))) ^ (p.1 + 1) := by
    rw [Fintype.sum_equiv eqv1 _ (fun σ ↦
        genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ *
          (1 - ∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
            (siteOverlap Finset.univ (isingSpin ∘ restr σ)
              (isingSpin ∘ restr σ')) ^ (p.1 + 1)))
      fun τ ↦ by
        dsimp only [ψ1, eqv1]; rw [Fin.prod_univ_one, Fin.sum_univ_one]
        simp [siteOverlap_ising_self hN]]
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_genPertWeight]
    congr 1; symm
    rw [Fintype.sum_equiv eqv2 _ (fun s : S × S ↦
        genPertWeight H₀ restr (pertScale N) u q.1 q.2 s.1 *
          (genPertWeight H₀ restr (pertScale N) u q.1 q.2 s.2 *
            (siteOverlap Finset.univ (isingSpin ∘ restr s.1)
              (isingSpin ∘ restr s.2)) ^ (p.1 + 1)))
      fun τ ↦ by simp [eqv2, Fin.prod_univ_two, mul_assoc], Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun σ _ ↦ by dsimp only; rw [← Finset.mul_sum]
  have hRHS_int :
      (∫ q : Ω₀ × (PertSpinIdx N N → ℝ),
        (1 - ∑ τ : Fin 2 → S,
          (∏ i : Fin 2, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            (siteOverlap Finset.univ (isingSpin ∘ restr (τ 0))
              (isingSpin ∘ restr (τ 1))) ^ (p.1 + 1))
        ∂(P₀.prod (pertCouplingMeasure N N))) =
        1 - ∫ Q, (Q (0, 1) : ℝ) ^ (p.1 + 1)
          ∂(genPertOverlapLawAt N P₀ H₀ hH₀ restr u : Measure OverlapArray) := by
    have hmeas2 : Measurable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin 2 → S,
          (∏ i : Fin 2, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            (siteOverlap Finset.univ (isingSpin ∘ restr (τ 0))
              (isingSpin ∘ restr (τ 1))) ^ (p.1 + 1)) :=
      Finset.measurable_sum Finset.univ fun τ _ ↦
        (Finset.measurable_prod Finset.univ fun i _ ↦
          measurable_genPertWeight_qz H₀ hH₀ restr (pertScale N) u (τ i)).mul measurable_const
    have hint2 : Integrable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin 2 → S,
          (∏ i : Fin 2, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            (siteOverlap Finset.univ (isingSpin ∘ restr (τ 0))
              (isingSpin ∘ restr (τ 1))) ^ (p.1 + 1))
        (P₀.prod (pertCouplingMeasure N N)) := by
      refine Integrable.of_bound hmeas2.aestronglyMeasurable 1 (.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs]
      have hterm_le (τ : Fin 2 → S) :
          |(siteOverlap Finset.univ (isingSpin ∘ restr (τ 0))
            (isingSpin ∘ restr (τ 1))) ^ (p.1 + 1)| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (siteOverlap_ising_mem_Icc _ _))
      calc |∑ τ : Fin 2 → S,
              (∏ i : Fin 2, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
                (siteOverlap Finset.univ (isingSpin ∘ restr (τ 0))
                  (isingSpin ∘ restr (τ 1))) ^ (p.1 + 1)|
          ≤ ∑ τ : Fin 2 → S, (∏ i : Fin 2, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
              |(siteOverlap Finset.univ (isingSpin ∘ restr (τ 0))
                (isingSpin ∘ restr (τ 1))) ^ (p.1 + 1)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            exact Finset.sum_congr rfl fun τ _ ↦ by
              rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
                genPertWeight_nonneg _ _ _ _ _ _ _)]
        _ ≤ ∑ τ : Fin 2 → S, ∏ i : Fin 2, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i) :=
            Finset.sum_le_sum fun τ _ ↦ mul_le_of_le_one_right
              (Finset.prod_nonneg fun i _ ↦ genPertWeight_nonneg _ _ _ _ _ _ _) (hterm_le τ)
        _ = 1 := by
            rw [← Fintype.sum_pow (fun σ ↦ genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ) 2]
            simp [sum_genPertWeight]
    rw [integral_sub (integrable_const 1) hint2, integral_const, probReal_univ, one_smul]
    congr 1
    have hov2' : (∫ Q, (Q (0, 1) : ℝ) ^ (p.1 + 1)
          ∂(genPertOverlapLawAt N P₀ H₀ hH₀ restr u : Measure OverlapArray)) =
        ∫ Q, Φ2 (overlapPrincipal 2 Q)
          ∂(genPertOverlapLawAt N P₀ H₀ hH₀ restr u : Measure OverlapArray) := by
      congr 1; ext Q; simp [Φ2, overlapPrincipal_apply]
    rw [hov2', hov2]
  rw [← hLHS, hibp]; congr 1
  exact (integral_congr_ae (.of_forall hRHS_pt)).trans hRHS_int

lemma genPertGG_monomial_eq {N : ℕ} (hN : 1 ≤ N) {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) {n : ℕ} (hn : 1 ≤ n)
    (u : Fin N → ℝ) (p : Fin N)
    {Ψ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ}
    (hΨm : Measurable Ψ) (hΨb : ∃ M : ℝ, ∀ A, |Ψ A| ≤ M) :
    let ψτ : (Fin n → S) → ℝ := fun τ ↦
      Ψ (fun idx ↦ ⟨siteOverlap Finset.univ (isingSpin ∘ restr (τ idx.1))
        (isingSpin ∘ restr (τ idx.2)), siteOverlap_ising_mem_Icc _ _⟩)
    let E1 : ℝ := ∫ q, genPertTermMean H₀ restr u p q ∂(P₀.prod (pertCouplingMeasure N N))
    pertScale N * pertWeight p.1 * u p * (n : ℝ) *
        ghirlandaGuerraDefect n (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) Ψ
          (fun x ↦ (x : ℝ) ^ (p.1 + 1)) =
      ∫ q : Ω₀ × (PertSpinIdx N N → ℝ),
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * (E1 - pertTermField p q.2 (restr (τ ⟨0, hn⟩)))
        ∂(P₀.prod (pertCouplingMeasure N N)) := by
  intro ψτ E1
  obtain ⟨M, hM⟩ := hΨb
  have hibp_n := genPertIBP_z hN P₀ H₀ hH₀ restr hn u p ψτ
  let μ : Measure OverlapArray :=
    (genPertOverlapLawAt N P₀ H₀ hH₀ restr u : Measure OverlapArray)
  have hE1 := integral_genPertTermMean_eq hN P₀ H₀ hH₀ restr u p
  have hΨ_eval :
      (∫ Q, Ψ (overlapPrincipal n Q) ∂μ) =
        ∫ q : Ω₀ × (PertSpinIdx N N → ℝ),
          ∑ τ : Fin n → S,
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
              ψτ τ ∂(P₀.prod (pertCouplingMeasure N N)) :=
    integral_genPertOverlapLawAt_principal hN P₀ H₀ hH₀ restr u n hΨm ⟨M, hM⟩
  let Φn : (Fin (n + 1) × Fin (n + 1) → Set.Icc (-1 : ℝ) 1) → ℝ := fun A ↦
    Ψ (fun idx ↦ A (⟨idx.1.1, Nat.lt_succ_of_lt idx.1.2⟩,
        ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩)) *
      (A (⟨0, Nat.zero_lt_succ n⟩, ⟨n, Nat.lt_succ_self n⟩) : ℝ) ^ (p.1 + 1)
  have hΦn_m : Measurable Φn :=
    (hΨm.comp (measurable_pi_iff.mpr fun idx ↦
      (continuous_apply (A := fun _ : Fin (n + 1) × Fin (n + 1) ↦ Set.Icc (-1 : ℝ) 1)
        (⟨idx.1.1, Nat.lt_succ_of_lt idx.1.2⟩,
         ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩)).measurable)).mul
      ((continuous_subtype_val.measurable.comp
        (continuous_apply (A := fun _ : Fin (n + 1) × Fin (n + 1) ↦ Set.Icc (-1 : ℝ) 1)
          (⟨0, Nat.zero_lt_succ n⟩, ⟨n, Nat.lt_succ_self n⟩)).measurable).pow_const (p.1 + 1))
  have hΦn_b : ∀ A, |Φn A| ≤ max M 0 := fun A ↦ by
    dsimp only [Φn]; rw [abs_mul, abs_pow]
    exact (mul_le_mul ((hM _).trans (le_max_left M 0))
      (pow_le_one₀ (abs_nonneg _) (abs_le.mpr (A _).2))
      (by positivity) (le_max_right M 0)).trans_eq (mul_one _)
  have hcov_n := integral_genPertOverlapLawAt_principal
    hN P₀ H₀ hH₀ restr u (n + 1) hΦn_m ⟨max M 0, hΦn_b⟩
  have hQn_eval :
      (∫ Q, Ψ (overlapPrincipal n Q) * (Q (0, n) : ℝ) ^ (p.1 + 1) ∂μ) =
        ∫ q : Ω₀ × (PertSpinIdx N N → ℝ),
          ∑ τ : Fin n → S,
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
              ψτ τ * ∑ σ' : S,
                genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                  (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
                    (isingSpin ∘ restr σ')) ^ (p.1 + 1)
          ∂(P₀.prod (pertCouplingMeasure N N)) := by
    have hcomp :
        (fun Q : OverlapArray ↦ Ψ (overlapPrincipal n Q) * (Q (0, n) : ℝ) ^ (p.1 + 1)) =
        fun Q ↦ Φn (overlapPrincipal (n + 1) Q) := by
      ext Q; dsimp only [Φn]; simp only [overlapPrincipal_apply]
      congr 1; congr 1; ext idx; simp [overlapPrincipal_apply]
    rw [hcomp, hcov_n]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    let eqv_n : (Fin (n + 1) → S) ≃ ((Fin n → S) × S) :=
      ⟨fun τ' ↦ (fun i ↦ τ' i.castSucc, τ' (Fin.last n)), fun s ↦ Fin.snoc s.1 s.2,
        fun τ' ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i,
        fun s ↦ by ext i <;> simp⟩
    have hsum_eq :
        (∑ τ' : Fin (n + 1) → S,
          (∏ i : Fin (n + 1), genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ' i)) *
            Φn fun idx ↦ ⟨siteOverlap Finset.univ (isingSpin ∘ restr (τ' idx.1))
              (isingSpin ∘ restr (τ' idx.2)), siteOverlap_ising_mem_Icc _ _⟩) =
          ∑ s : (Fin n → S) × S,
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (s.1 i)) *
              ψτ s.1 * (genPertWeight H₀ restr (pertScale N) u q.1 q.2 s.2 *
                (siteOverlap Finset.univ (isingSpin ∘ restr (s.1 ⟨0, hn⟩))
                  (isingSpin ∘ restr s.2)) ^ (p.1 + 1)) := by
      refine Fintype.sum_equiv eqv_n _ _ fun τ' ↦ ?_
      dsimp only [eqv_n, Equiv.coe_fn_mk, Φn, ψτ]
      rw [Fin.prod_univ_castSucc]
      have h0eq : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc := rfl
      have hneq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
      have hidx (i : Fin n) : (⟨(i : ℕ), Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = i.castSucc := rfl
      rw [h0eq, hneq]; simp_rw [hidx]; ring
    dsimp only; rw [hsum_eq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun τ _ ↦ by dsimp only; rw [← Finset.mul_sum]
  have hQℓ_eval (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico 1 n) :
      (∫ Q, Ψ (overlapPrincipal n Q) * (Q (0, ℓ) : ℝ) ^ (p.1 + 1) ∂μ) =
        ∫ q : Ω₀ × (PertSpinIdx N N → ℝ),
          ∑ τ : Fin n → S,
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
              ψτ τ * (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
                (isingSpin ∘ restr (τ ⟨ℓ, (Finset.mem_Ico.mp hℓ).2⟩))) ^ (p.1 + 1)
          ∂(P₀.prod (pertCouplingMeasure N N)) := by
    have hℓ_lt : ℓ < n := (Finset.mem_Ico.mp hℓ).2
    let Φℓ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ := fun A ↦
      Ψ A * (A (⟨0, hn⟩, ⟨ℓ, hℓ_lt⟩) : ℝ) ^ (p.1 + 1)
    have hΦℓ_m : Measurable Φℓ :=
      hΨm.mul (((continuous_subtype_val.comp (continuous_apply _)).pow (p.1 + 1)).measurable)
    have hΦℓ_b : ∀ A, |Φℓ A| ≤ max M 0 := fun A ↦ by
      dsimp only [Φℓ]; rw [abs_mul, abs_pow]
      exact (mul_le_mul ((hM _).trans (le_max_left M 0))
        (pow_le_one₀ (abs_nonneg _) (abs_le.mpr (A _).2))
        (by positivity) (le_max_right M 0)).trans_eq (mul_one _)
    have hcomp :
        (fun Q : OverlapArray ↦ Ψ (overlapPrincipal n Q) * (Q (0, ℓ) : ℝ) ^ (p.1 + 1)) =
        fun Q ↦ Φℓ (overlapPrincipal n Q) := by
      ext Q; dsimp only [Φℓ]; simp only [overlapPrincipal_apply]
    rw [hcomp, integral_genPertOverlapLawAt_principal
      hN P₀ H₀ hH₀ restr u n hΦℓ_m ⟨max M 0, hΦℓ_b⟩]
    exact integral_congr_ae (.of_forall fun q ↦ Finset.sum_congr rfl fun τ _ ↦ by
      dsimp only [Φℓ, ψτ]; ring)
  have hint_fn (f : (Fin n → S) → ℝ) (hf : ∃ C, ∀ τ, |f τ| ≤ C) :
      Integrable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * f τ)
        (P₀.prod (pertCouplingMeasure N N)) := by
    obtain ⟨C, hC⟩ := hf
    have hmeas : Measurable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * f τ) :=
      Finset.measurable_sum Finset.univ fun τ _ ↦
        (Finset.measurable_prod Finset.univ fun i _ ↦
          measurable_genPertWeight_qz H₀ hH₀ restr (pertScale N) u (τ i)).mul measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable (max C 0) (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |∑ τ, _|
        ≤ ∑ τ : Fin n → S,
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * |f τ| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun τ _ ↦ by
            rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
              genPertWeight_nonneg _ _ _ _ _ _ _)]
      _ ≤ ∑ τ : Fin n → S,
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * max C 0 :=
          Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left
            ((hC τ).trans (le_max_left _ _))
            (Finset.prod_nonneg fun i _ ↦ genPertWeight_nonneg _ _ _ _ _ _ _)
      _ = max C 0 := by
          rw [← Finset.sum_mul, ← Fintype.sum_pow (fun σ ↦
            genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ) n]
          simp [sum_genPertWeight]
  have hint_ψ : Integrable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
      ∑ τ : Fin n → S,
        (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * ψτ τ)
      (P₀.prod (pertCouplingMeasure N N)) := hint_fn ψτ ⟨M, fun τ ↦ hM _⟩
  have hint_ℓ (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico 1 n) :
      Integrable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
              (isingSpin ∘ restr (τ ⟨ℓ, (Finset.mem_Ico.mp hℓ).2⟩))) ^ (p.1 + 1))
        (P₀.prod (pertCouplingMeasure N N)) := by
    have heq : (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
              (isingSpin ∘ restr (τ ⟨ℓ, (Finset.mem_Ico.mp hℓ).2⟩))) ^ (p.1 + 1)) =
        fun q ↦ ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            (ψτ τ * (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
              (isingSpin ∘ restr (τ ⟨ℓ, (Finset.mem_Ico.mp hℓ).2⟩))) ^ (p.1 + 1)) :=
      funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [heq]
    exact hint_fn _ ⟨max M 0, fun τ ↦ by
      rw [abs_mul, abs_pow]
      exact (mul_le_mul ((hM _).trans (le_max_left M 0)) (pow_le_one₀ (abs_nonneg _)
        (abs_le.mpr (siteOverlap_ising_mem_Icc _ _))) (by positivity)
        (le_max_right M 0)).trans_eq (mul_one _)⟩
  have hint_n_term :
      Integrable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * ∑ σ' : S,
              genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
                  (isingSpin ∘ restr σ')) ^ (p.1 + 1))
        (P₀.prod (pertCouplingMeasure N N)) := by
    have hmeas : Measurable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * ∑ σ' : S,
              genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
                  (isingSpin ∘ restr σ')) ^ (p.1 + 1)) :=
      Finset.measurable_sum Finset.univ fun τ _ ↦
        ((Finset.measurable_prod Finset.univ fun i _ ↦
          measurable_genPertWeight_qz H₀ hH₀ restr (pertScale N) u (τ i)).mul measurable_const).mul
          (Finset.measurable_sum Finset.univ fun σ' _ ↦
            (measurable_genPertWeight_qz H₀ hH₀ restr (pertScale N) u σ').mul measurable_const)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (max M 0) (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    have hinner (τ : Fin n → S) :
        |∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
          (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
            (isingSpin ∘ restr σ')) ^ (p.1 + 1)| ≤ 1 := by
      calc |∑ σ' : S, _|
          ≤ ∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
              |(siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
                (isingSpin ∘ restr σ')) ^ (p.1 + 1)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            exact Finset.sum_congr rfl fun σ' _ ↦ by
              rw [abs_mul, abs_of_nonneg (genPertWeight_nonneg _ _ _ _ _ _ _)]
        _ ≤ ∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' := by
            refine Finset.sum_le_sum fun σ' _ ↦ mul_le_of_le_one_right
              (genPertWeight_nonneg _ _ _ _ _ _ _) ?_
            rw [abs_pow]
            exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (siteOverlap_ising_mem_Icc _ _))
        _ = 1 := sum_genPertWeight _ _ _ _ _ _
    calc |∑ τ, _|
        ≤ ∑ τ : Fin n → S,
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * (|ψτ τ| * 1) := by
          exact abs_sum_prod_genPertWeight_mul_mul_le H₀ restr (pertScale N) u q.1 q.2
            ψτ (fun τ ↦ ∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
              (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
                (isingSpin ∘ restr σ')) ^ (p.1 + 1))
            (fun τ ↦ |ψτ τ|) (fun _ ↦ 1)
            fun τ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hinner τ) (abs_nonneg _)
      _ ≤ ∑ τ : Fin n → S,
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * max M 0 :=
          Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left
            (by rw [mul_one]; exact (hM _).trans (le_max_left _ _))
            (Finset.prod_nonneg fun i _ ↦ genPertWeight_nonneg _ _ _ _ _ _ _)
      _ = max M 0 := by
          rw [← Finset.sum_mul, ← Fintype.sum_pow (fun σ ↦
            genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ) n]
          simp [sum_genPertWeight]
  have hRHS_ibp :
      (∫ q : Ω₀ × (PertSpinIdx N N → ℝ),
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * ((∑ i : Fin n,
                (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
                  (isingSpin ∘ restr (τ i))) ^ (p.1 + 1)) -
              (n : ℝ) * ∑ σ' : S,
                genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                  (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, hn⟩))
                    (isingSpin ∘ restr σ')) ^ (p.1 + 1))
        ∂(P₀.prod (pertCouplingMeasure N N))) =
        (∫ Q, Ψ (overlapPrincipal n Q) ∂μ) +
          (∑ ℓ ∈ Finset.Ico 1 n,
            ∫ Q, Ψ (overlapPrincipal n Q) * (Q (0, ℓ) : ℝ) ^ (p.1 + 1) ∂μ) -
          (n : ℝ) * ∫ Q, Ψ (overlapPrincipal n Q) * (Q (0, n) : ℝ) ^ (p.1 + 1) ∂μ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    have hsum_i (τ : Fin (k + 1) → S) :
        (∑ i : Fin (k + 1),
          (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, Nat.succ_pos k⟩))
            (isingSpin ∘ restr (τ i))) ^ (p.1 + 1)) =
          1 + ∑ j : Fin k,
            (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, Nat.succ_pos k⟩))
              (isingSpin ∘ restr (τ j.succ))) ^ (p.1 + 1) := by
      rw [Fin.sum_univ_succ]; congr 1
      have h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0, siteOverlap_ising_self hN, one_pow]
    have hpt_split (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
        (∑ τ : Fin (k + 1) → S,
          (∏ i : Fin (k + 1), genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * ((∑ i : Fin (k + 1), (siteOverlap Finset.univ
                (isingSpin ∘ restr (τ ⟨0, Nat.succ_pos k⟩))
                (isingSpin ∘ restr (τ i))) ^ (p.1 + 1)) -
              ((k + 1 : ℕ) : ℝ) * ∑ σ' : S,
                genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                  (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, Nat.succ_pos k⟩))
                    (isingSpin ∘ restr σ')) ^ (p.1 + 1))) =
          (∑ τ : Fin (k + 1) → S,
            (∏ i : Fin (k + 1), genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * ψτ τ) +
          (∑ j : Fin k, ∑ τ : Fin (k + 1) → S,
            (∏ i : Fin (k + 1), genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * ψτ τ *
              (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, Nat.succ_pos k⟩))
                (isingSpin ∘ restr (τ j.succ))) ^ (p.1 + 1)) -
          ((k + 1 : ℕ) : ℝ) * ∑ τ : Fin (k + 1) → S,
            (∏ i : Fin (k + 1), genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * ψτ τ *
              ∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, Nat.succ_pos k⟩))
                  (isingSpin ∘ restr σ')) ^ (p.1 + 1) := by
      simp_rw [hsum_i, mul_sub, mul_add, mul_one, Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      refine congrArg₂ (fun a b : ℝ ↦ a - b) (congrArg₂ (fun a b : ℝ ↦ a + b) rfl ?_) ?_
      · rw [Finset.sum_comm]
      · exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ' _ ↦ by ring
    have hint_j (j : Fin k) :
        Integrable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
          ∑ τ : Fin (k + 1) → S,
            (∏ i : Fin (k + 1), genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * ψτ τ *
              (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, Nat.succ_pos k⟩))
                (isingSpin ∘ restr (τ j.succ))) ^ (p.1 + 1))
          (P₀.prod (pertCouplingMeasure N N)) :=
      hint_ℓ (j.1 + 1) (Finset.mem_Ico.mpr ⟨Nat.succ_pos j.1, Nat.succ_lt_succ j.2⟩)
    rw [integral_congr_ae (.of_forall hpt_split)]
    have hint1 : Integrable
        (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
          (∑ τ : Fin k.succ → S,
            (∏ i : Fin k.succ, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * ψτ τ) +
          (∑ j : Fin k, ∑ τ : Fin k.succ → S,
            (∏ i : Fin k.succ, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * ψτ τ *
              (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, Nat.succ_pos k⟩))
                (isingSpin ∘ restr (τ j.succ))) ^ (p.1 + 1)))
        (P₀.prod (pertCouplingMeasure N N)) :=
      hint_ψ.add (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j)
    have hint2 : Integrable
        (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
          ((k + 1 : ℕ) : ℝ) * ∑ τ : Fin k.succ → S,
            (∏ i : Fin k.succ, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * ψτ τ *
              ∑ σ' : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ' *
                (siteOverlap Finset.univ (isingSpin ∘ restr (τ ⟨0, Nat.succ_pos k⟩))
                  (isingSpin ∘ restr σ')) ^ (p.1 + 1))
        (P₀.prod (pertCouplingMeasure N N)) := hint_n_term.const_mul ((k + 1 : ℕ) : ℝ)
    rw [integral_sub hint1 hint2,
      integral_add hint_ψ (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j),
      integral_finsetSum Finset.univ fun j _ ↦ hint_j j,
      integral_const_mul, ← hΨ_eval, ← hQn_eval]
    congr 1; congr 1
    have hIco_eq :
        (∑ ℓ ∈ Finset.Ico 1 k.succ,
          ∫ Q, Ψ (overlapPrincipal k.succ Q) * (Q (0, ℓ) : ℝ) ^ (p.1 + 1) ∂μ) =
        ∑ j : Fin k,
          ∫ Q, Ψ (overlapPrincipal k.succ Q) * (Q (0, j.1 + 1) : ℝ) ^ (p.1 + 1) ∂μ := by
      rw [← Finset.sum_Ico_add' (f := fun ℓ ↦
          ∫ Q, Ψ (overlapPrincipal k.succ Q) * (Q (0, ℓ) : ℝ) ^ (p.1 + 1) ∂μ) 0 k 1]
      exact Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_Ico.mp hx).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext_iff.mp h)
        (fun j _ ↦ ⟨j.1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, j.2⟩, rfl⟩) (fun _ _ ↦ rfl)
    rw [hIco_eq]
    exact Finset.sum_congr rfl fun j _ ↦ (hQℓ_eval (j.1 + 1)
      (Finset.mem_Ico.mpr ⟨Nat.succ_pos j.1, Nat.succ_lt_succ j.2⟩)).symm
  have hcomb :
      (∫ Q, Ψ (overlapPrincipal n Q) ∂μ) * E1 -
        ∫ q : Ω₀ × (PertSpinIdx N N → ℝ),
          ∑ τ : Fin n → S,
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
              ψτ τ * pertTermField p q.2 (restr (τ ⟨0, hn⟩))
          ∂(P₀.prod (pertCouplingMeasure N N)) =
        pertScale N * pertWeight p.1 * u p * (n : ℝ) *
          ghirlandaGuerraDefect n (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) Ψ
            (fun x ↦ (x : ℝ) ^ (p.1 + 1)) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    dsimp only [E1]; rw [hibp_n, hRHS_ibp, hE1]; dsimp only [μ]
    rw [ghirlandaGuerraDefect_def]; field_simp [hn0]; ring
  have hint_prod_E1 :
      Integrable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * ψτ τ * E1)
        (P₀.prod (pertCouplingMeasure N N)) := by
    have heq : (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * ψτ τ * E1) =
        fun q ↦ (∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * ψτ τ) * E1 :=
      funext fun _ ↦ (Finset.sum_mul _ _ _).symm
    rw [heq]; exact hint_ψ.mul_const E1
  have hint_prod_X :
      Integrable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * pertTermField p q.2 (restr (τ ⟨0, hn⟩)))
        (P₀.prod (pertCouplingMeasure N N)) := by
    have hB_int := integrable_genPertFieldBound_one P₀ p
    have hmeas : Measurable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → S,
          (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * pertTermField p q.2 (restr (τ ⟨0, hn⟩))) :=
      Finset.measurable_sum Finset.univ fun τ _ ↦
        ((Finset.measurable_prod Finset.univ fun i _ ↦
          measurable_genPertWeight_qz H₀ hH₀ restr (pertScale N) u (τ i)).mul measurable_const).mul
          ((continuous_pertTermField p (restr (τ ⟨0, hn⟩))).measurable.comp measurable_snd)
    refine (hB_int.const_mul (max M 0)).mono' hmeas.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    have hX (σ : S) := abs_pertTermField_le p q.2 (restr σ)
    rw [Real.norm_eq_abs]
    calc |∑ τ, _|
        ≤ ∑ τ : Fin n → S,
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
              (max M 0 * ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
                ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|)) := by
          exact abs_sum_prod_genPertWeight_mul_mul_le H₀ restr (pertScale N) u q.1 q.2
            ψτ (fun τ ↦ (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
              ∑ α : Fin (p.1 + 1) → Fin N,
                q.2 ⟨p, α⟩ * ∏ j : Fin (p.1 + 1), isingSpin (restr (τ ⟨0, hn⟩) (α j)))
            (fun _ ↦ max M 0) (fun _ ↦ (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
              ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|)
            fun τ ↦ by
              rw [abs_mul]
              exact mul_le_mul ((hM _).trans (le_max_left _ _)) (hX _) (abs_nonneg _)
                (le_max_right M 0)
      _ = _ := by
          rw [← Finset.sum_mul, ← Fintype.sum_pow (fun σ ↦
            genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ) n]
          simp [sum_genPertWeight]
  rw [← hcomb, hΨ_eval, ← integral_mul_const E1 _]
  have hL_eq : (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
      (∑ τ : Fin n → S,
        (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * ψτ τ) * E1) =
      fun q ↦ ∑ τ : Fin n → S,
        (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * ψτ τ * E1 :=
    funext fun _ ↦ Finset.sum_mul _ _ _
  rw [hL_eq, ← integral_sub hint_prod_E1 hint_prod_X]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  dsimp only; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun τ _ ↦ by ring

lemma abs_ghirlandaGuerraDefect_gen_monomial_le {N : ℕ} (hN : 1 ≤ N)
    {Ω₀ S : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    [Fintype S] [Nonempty S] (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) {n : ℕ} (hn : 1 ≤ n)
    {u : Fin N → ℝ} (p : Fin N) (hu : 0 < u p)
    {Ψ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ}
    (hΨm : Measurable Ψ) {M : ℝ} (hM : ∀ A, |Ψ A| ≤ M) (hM0 : 0 ≤ M) :
    pertScale N * pertWeight p.1 * u p * (n : ℝ) *
        |ghirlandaGuerraDefect n (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) Ψ
          (fun x ↦ (x : ℝ) ^ (p.1 + 1))| ≤
      M * ((∫ q, Real.sqrt (genPertTermVar H₀ restr u p q) ∂(P₀.prod (pertCouplingMeasure N N))) +
        ∫ q, |genPertTermMean H₀ restr u p q -
          ∫ q', genPertTermMean H₀ restr u p q' ∂(P₀.prod (pertCouplingMeasure N N))|
          ∂(P₀.prod (pertCouplingMeasure N N))) := by
  have hgg := genPertGG_monomial_eq hN P₀ H₀ hH₀ restr hn u p hΨm ⟨M, hM⟩
  set E1 : ℝ := ∫ q', genPertTermMean H₀ restr u p q' ∂(P₀.prod (pertCouplingMeasure N N))
  have hcoef_nn : 0 ≤ pertScale N * pertWeight p.1 * u p * (n : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.1)) hu.le)
      (Nat.cast_nonneg n)
  rw [← abs_of_nonneg hcoef_nn, ← abs_mul, hgg]
  let B (q : Ω₀ × (PertSpinIdx N N → ℝ)) : ℝ :=
    (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ * ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|
  have hB_int : Integrable B (P₀.prod (pertCouplingMeasure N N)) :=
    integrable_genPertFieldBound_one P₀ p
  have hX_bdd (q : Ω₀ × (PertSpinIdx N N → ℝ)) (σ : S) :
      |pertTermField p q.2 (restr σ)| ≤ B q := abs_pertTermField_le p q.2 (restr σ)
  have hvar_meas : Measurable (fun q ↦ Real.sqrt (genPertTermVar H₀ restr u p q)) :=
    Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun σ _ ↦
      (measurable_genPertWeight_qz H₀ hH₀ restr (pertScale N) u σ).mul
        ((((continuous_pertTermField p (restr σ)).measurable.comp measurable_snd).sub
          (measurable_genPertTermMean H₀ hH₀ restr u p)).pow_const 2))
  have hvar_le (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
      ∑ σ : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ *
          |pertTermField p q.2 (restr σ) - genPertTermMean H₀ restr u p q| ≤
        Real.sqrt (genPertTermVar H₀ restr u p q) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun σ : S ↦ Real.sqrt (genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ))
      (fun σ : S ↦ Real.sqrt (genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ) *
        |pertTermField p q.2 (restr σ) - genPertTermMean H₀ restr u p q|)
    have h1 : (∑ σ : S, Real.sqrt (genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ) ^ 2) = 1 := by
      simp_rw [Real.sq_sqrt (genPertWeight_nonneg _ _ _ _ _ _ _), sum_genPertWeight]
    have h2 : (∑ σ : S, (Real.sqrt (genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ) *
        |pertTermField p q.2 (restr σ) - genPertTermMean H₀ restr u p q|) ^ 2) =
        genPertTermVar H₀ restr u p q := by
      rw [genPertTermVar_def]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (genPertWeight_nonneg _ _ _ _ _ _ _), sq_abs]
    have hL : (∑ σ : S, Real.sqrt (genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ) *
        (Real.sqrt (genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ) *
          |pertTermField p q.2 (restr σ) - genPertTermMean H₀ restr u p q|)) =
        ∑ σ : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ *
          |pertTermField p q.2 (restr σ) - genPertTermMean H₀ restr u p q| := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (genPertWeight_nonneg _ _ _ _ _ _ _)]
    rw [hL, h1, one_mul, h2] at hcs
    exact Real.le_sqrt_of_sq_le hcs
  have hvar_int :
      Integrable (fun q ↦ Real.sqrt (genPertTermVar H₀ restr u p q))
        (P₀.prod (pertCouplingMeasure N N)) := by
    refine ((hB_int.add (integrable_genPertTermMean P₀ H₀ hH₀ restr u p).abs)).mono'
      hvar_meas.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    have hpt_le (σ : S) :
        |pertTermField p q.2 (restr σ) - genPertTermMean H₀ restr u p q| ≤
          B q + |genPertTermMean H₀ restr u p q| :=
      (abs_sub _ _).trans (add_le_add (hX_bdd q σ) le_rfl)
    have hsq_le :
        genPertTermVar H₀ restr u p q ≤ (B q + |genPertTermMean H₀ restr u p q|) ^ 2 := by
      calc genPertTermVar H₀ restr u p q
          = ∑ σ : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ *
              |pertTermField p q.2 (restr σ) - genPertTermMean H₀ restr u p q| ^ 2 := by
            refine Finset.sum_congr rfl fun σ _ ↦ by rw [sq_abs]
        _ ≤ ∑ σ : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ *
              (B q + |genPertTermMean H₀ restr u p q|) ^ 2 :=
            Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hpt_le σ) 2)
              (genPertWeight_nonneg _ _ _ _ _ _ _)
        _ = (B q + |genPertTermMean H₀ restr u p q|) ^ 2 := by
            rw [← Finset.sum_mul, sum_genPertWeight, one_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (abs_nonneg _), hsq_le⟩
  have hfluc_int :
      Integrable (fun q ↦ |genPertTermMean H₀ restr u p q - E1|)
        (P₀.prod (pertCouplingMeasure N N)) :=
    ((integrable_genPertTermMean P₀ H₀ hH₀ restr u p).sub (integrable_const E1)).abs
  have hsum_marginal (q : Ω₀ × (PertSpinIdx N N → ℝ)) (g : S → ℝ) :
      (∑ τ : Fin n → S,
        (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) * g (τ ⟨0, hn⟩)) =
        ∑ σ : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ * g σ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    let eqv : (Fin (k + 1) → S) ≃ (S × (Fin k → S)) :=
      ⟨fun τ ↦ (τ 0, Fin.tail τ), fun s ↦ Fin.cons s.1 s.2,
        fun τ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i, fun s ↦ by ext <;> simp⟩
    rw [Fintype.sum_equiv eqv _ (fun s : S × (Fin k → S) ↦
        (genPertWeight H₀ restr (pertScale N) u q.1 q.2 s.1 *
          ∏ j : Fin k, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (s.2 j)) * g s.1)
      fun τ ↦ by dsimp only [eqv]; rw [Fin.prod_univ_succ]; rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have h1 : (∑ τ' : Fin k → S,
        genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ *
          (∏ j : Fin k, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ' j)) * g σ) =
        genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ * g σ *
          ∑ τ' : Fin k → S,
            ∏ j : Fin k, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ' j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ' _ ↦ by ring
    have hpow1 : ∑ τ' : Fin k → S,
        ∏ j : Fin k, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ' j) = 1 := by
      rw [← Fintype.sum_pow (fun σ' ↦ genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ') k]
      simp [sum_genPertWeight]
    rw [h1, hpow1, mul_one]
  have hpt (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
      |∑ τ : Fin n → S,
        (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
          Ψ (fun idx ↦ ⟨siteOverlap Finset.univ (isingSpin ∘ restr (τ idx.1))
            (isingSpin ∘ restr (τ idx.2)), siteOverlap_ising_mem_Icc _ _⟩) *
            (E1 - pertTermField p q.2 (restr (τ ⟨0, hn⟩)))| ≤
        M * (Real.sqrt (genPertTermVar H₀ restr u p q) +
          |genPertTermMean H₀ restr u p q - E1|) := by
    calc |∑ τ, _|
        ≤ ∑ τ : Fin n → S,
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
              (M * |E1 - pertTermField p q.2 (restr (τ ⟨0, hn⟩))|) := by
          exact abs_sum_prod_genPertWeight_mul_mul_le H₀ restr (pertScale N) u q.1 q.2
            (fun τ ↦ Ψ (fun idx ↦ ⟨siteOverlap Finset.univ (isingSpin ∘ restr (τ idx.1))
              (isingSpin ∘ restr (τ idx.2)), siteOverlap_ising_mem_Icc _ _⟩))
            (fun τ ↦ E1 - pertTermField p q.2 (restr (τ ⟨0, hn⟩))) (fun _ ↦ M)
            (fun τ ↦ |E1 - pertTermField p q.2 (restr (τ ⟨0, hn⟩))|)
            fun τ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
      _ = M * ∑ τ : Fin n → S,
            (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
              |pertTermField p q.2 (restr (τ ⟨0, hn⟩)) - E1| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ by rw [abs_sub_comm]; ring
      _ = M * ∑ σ : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ *
              |pertTermField p q.2 (restr σ) - E1| := by
          rw [hsum_marginal q (fun σ ↦ |pertTermField p q.2 (restr σ) - E1|)]
      _ ≤ M * ∑ σ : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ *
              (|pertTermField p q.2 (restr σ) - genPertTermMean H₀ restr u p q| +
                |genPertTermMean H₀ restr u p q - E1|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦
            mul_le_mul_of_nonneg_left (abs_sub_le _ _ _)
              (genPertWeight_nonneg _ _ _ _ _ _ _)) hM0
      _ = M * ((∑ σ : S, genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ *
              |pertTermField p q.2 (restr σ) - genPertTermMean H₀ restr u p q|) +
            |genPertTermMean H₀ restr u p q - E1|) := by
          congr 1; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            sum_genPertWeight, one_mul]
      _ ≤ M * (Real.sqrt (genPertTermVar H₀ restr u p q) + |genPertTermMean H₀ restr u p q - E1|) :=
          mul_le_mul_of_nonneg_left (add_le_add (hvar_le q) le_rfl) hM0
  let F : Ω₀ × (PertSpinIdx N N → ℝ) → ℝ := fun q ↦
    ∑ τ : Fin n → S,
      (∏ i : Fin n, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
        Ψ (fun idx ↦ ⟨siteOverlap Finset.univ (isingSpin ∘ restr (τ idx.1))
          (isingSpin ∘ restr (τ idx.2)), siteOverlap_ising_mem_Icc _ _⟩) *
          (E1 - pertTermField p q.2 (restr (τ ⟨0, hn⟩)))
  have hmeas : Measurable F :=
    Finset.measurable_sum Finset.univ fun τ _ ↦
      ((Finset.measurable_prod Finset.univ fun i _ ↦
        measurable_genPertWeight_qz H₀ hH₀ restr (pertScale N) u (τ i)).mul measurable_const).mul
        (measurable_const.sub
          ((continuous_pertTermField p (restr (τ ⟨0, hn⟩))).measurable.comp measurable_snd))
  have hint_lhs : Integrable F (P₀.prod (pertCouplingMeasure N N)) :=
    ((hvar_int.add hfluc_int).const_mul M).mono' hmeas.aestronglyMeasurable
      (.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hpt q)
  have hnorm_le : |∫ q, F q ∂(P₀.prod (pertCouplingMeasure N N))| ≤
      ∫ q, |F q| ∂(P₀.prod (pertCouplingMeasure N N)) := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F
  calc |∫ q, F q ∂(P₀.prod (pertCouplingMeasure N N))|
      ≤ ∫ q, |F q| ∂(P₀.prod (pertCouplingMeasure N N)) := hnorm_le
    _ ≤ ∫ q, M * (Real.sqrt (genPertTermVar H₀ restr u p q) +
          |genPertTermMean H₀ restr u p q - E1|) ∂(P₀.prod (pertCouplingMeasure N N)) :=
        integral_mono hint_lhs.abs ((hvar_int.add hfluc_int).const_mul M) hpt
    _ = M * ((∫ q, Real.sqrt (genPertTermVar H₀ restr u p q) ∂(P₀.prod (pertCouplingMeasure N N))) +
          ∫ q, |genPertTermMean H₀ restr u p q - E1| ∂(P₀.prod (pertCouplingMeasure N N))) := by
        rw [integral_const_mul, integral_add hvar_int hfluc_int]

end GenPerturbedIBP

end ProbabilityTheory
