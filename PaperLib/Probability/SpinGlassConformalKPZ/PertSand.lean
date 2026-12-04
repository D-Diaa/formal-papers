module

public import PaperLib.Probability.SpinGlassConformalKPZ.PSpinGG
public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleProdLimit

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Perturbation Sandwich and Ruelle-Cascade Endpoints for Mixed $p$-Spin Interpolation

Proves the two-sided Gaussian perturbation sandwich for `pspinExtPartition` at fixed disorder,
defines the total-weight-normalized Ruelle probability vector `ruelleLeafProbGood`, and evaluates
the `t = 0` and `t = 1` unperturbed endpoints in terms of `ruelleTreeZProd` and `canonPartitionK`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology

namespace ProbabilityTheory

section PerturbationSandwich

private lemma measurePreserving_neg_pertCoupling' (N P : ℕ) :
    MeasurePreserving (fun z : PertSpinIdx N P → ℝ ↦ -z)
      (pertCouplingMeasure N P) (pertCouplingMeasure N P) := by
  have h1 : ∀ i : PertSpinIdx N P,
      MeasurePreserving (fun x : ℝ ↦ -x) (gaussianReal 0 1) (gaussianReal 0 1) := fun _ ↦
    ⟨measurable_neg, by simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have heq : (fun z : PertSpinIdx N P → ℝ ↦ -z) = fun z i ↦ -z i := rfl
  rw [pertCouplingMeasure_def, heq]
  exact measurePreserving_pi _ _ h1

private lemma abs_pertHamiltonian_le' {N P : ℕ} (s : ℝ) (u : Fin P → ℝ)
    (z : PertSpinIdx N P → ℝ) (τ : Fin N → Bool) :
    |pertHamiltonian s u z τ| ≤
      ∑ idx : PertSpinIdx N P,
        |s * pertWeight idx.1.1 * u idx.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹| *
          |z idx| := by
  rw [pertHamiltonian_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ p : Fin P,
      |s * (pertWeight p.1 * u p * pertTermField p z τ)| ≤
        ∑ α : Fin (p.1 + 1) → Fin N,
          |s * pertWeight p.1 * u p * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹| *
            |z ⟨p, α⟩| := fun p ↦ by
    rw [pertTermField_def, ← mul_assoc, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    have hspin : |∏ j : Fin (p.1 + 1), isingSpin (τ (α j))| = 1 := by
      rw [Finset.abs_prod]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      cases τ (α j) <;> simp [isingSpin_true, isingSpin_false]
    simp only [abs_mul, hspin, mul_one]
    exact le_rfl
  refine (Finset.sum_le_sum fun p _ ↦ hterm p).trans_eq ?_
  exact (Fintype.sum_sigma (f := fun idx : PertSpinIdx N P ↦
    |s * pertWeight idx.1.1 * u idx.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹| *
      |z idx|)).symm

private lemma integrable_eval_abs_pertCoupling {N P : ℕ} (idx : PertSpinIdx N P) :
    Integrable (fun z : PertSpinIdx N P → ℝ ↦ |z idx|) (pertCouplingMeasure N P) := by
  have hmp := measurePreserving_eval (fun _ : PertSpinIdx N P ↦ gaussianReal 0 1) idx
  exact MeasurePreserving.integrable_comp_of_integrable hmp
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

lemma integrable_log_pspinExtPartition_z (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (s : ℝ) (u : Fin N → ℝ)
    (x : IdxK (N + m) K → ℝ) :
    Integrable (fun z ↦ Real.log (pspinExtPartition N m K β_eff w F₀ s u x z))
      (pertCouplingMeasure N N) := by
  let b (σ : Fin (N + m) → Bool) (a : A) : ℝ := canonHamiltonianK β_eff σ x + F₀ σ a
  let M : ℝ := ∑ σ : Fin (N + m) → Bool, ∑ a : A, |b σ a|
  have hex : ∃ a₀ : A, 0 < w a₀ := by
    by_contra hno
    push Not at hno
    have hzero : ∑ a : A, w a = 0 := Finset.sum_eq_zero fun a _ ↦ le_antisymm (hno a) (hw0 a)
    linarith
  obtain ⟨a₀, ha₀⟩ := hex
  let σ₀ : Fin (N + m) → Bool := fun _ ↦ true
  have hmeas : Measurable (fun z : PertSpinIdx N N → ℝ ↦
      Real.log (pspinExtPartition N m K β_eff w F₀ s u x z)) := by
    refine Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ ↦
      Finset.measurable_sum _ fun a _ ↦ measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.add ?_)))
    simp_rw [pertHamiltonian_def]
    refine measurable_const.mul (Finset.measurable_sum _ fun p _ ↦
      measurable_const.mul ?_)
    simp_rw [pertTermField_def]
    exact measurable_const.mul (Finset.measurable_sum _ fun α _ ↦
      (measurable_pi_apply (⟨p, α⟩ : PertSpinIdx N N)).mul measurable_const)
  let c (idx : PertSpinIdx N N) : ℝ :=
    |s * pertWeight idx.1.1 * u idx.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹|
  let dom : (PertSpinIdx N N → ℝ) → ℝ := fun z ↦
    |Real.log (w a₀)| + M + ((N + m : ℝ) * Real.log 2) +
      ∑ idx : PertSpinIdx N N, c idx * |z idx|
  have hint_dom : Integrable dom (pertCouplingMeasure N N) :=
    (integrable_const _).add (integrable_finsetSum Finset.univ fun idx _ ↦
      (integrable_eval_abs_pertCoupling idx).const_mul (c idx))
  refine hint_dom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have hb_le (σ : Fin (N + m) → Bool) (a : A) : |b σ a| ≤ M := by
    refine le_trans (Finset.single_le_sum (f := fun a' : A ↦ |b σ a'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)) ?_
    exact Finset.single_le_sum (f := fun σ' : Fin (N + m) → Bool ↦ ∑ a' : A, |b σ' a'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ)
  have hpert_le (τ : Fin N → Bool) : |pertHamiltonian s u z τ| ≤
      ∑ idx : PertSpinIdx N N, c idx * |z idx| := abs_pertHamiltonian_le' s u z τ
  set E : ℝ := M + ∑ idx : PertSpinIdx N N, c idx * |z idx|
  have hlo : w a₀ * Real.exp (-E) ≤ pspinExtPartition N m K β_eff w F₀ s u x z := by
    have hE0 : -E ≤ b σ₀ a₀ + pertHamiltonian s u z (pertExtSpinRestr σ₀) := by
      have h1 := neg_abs_le (b σ₀ a₀)
      have h2 := neg_abs_le (pertHamiltonian s u z (pertExtSpinRestr σ₀))
      linarith [hb_le σ₀ a₀, hpert_le (pertExtSpinRestr σ₀)]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE0) ha₀.le).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun σ _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (hw0 a) (Real.exp_pos _).le) (Finset.mem_univ σ₀))
    exact Finset.single_le_sum
      (f := fun a : A ↦ w a * Real.exp (canonHamiltonianK β_eff σ₀ x +
        F₀ σ₀ a + pertHamiltonian s u z (pertExtSpinRestr σ₀)))
      (fun a _ ↦ mul_nonneg (hw0 a) (Real.exp_pos _).le) (Finset.mem_univ a₀)
  have hhi :
      pspinExtPartition N m K β_eff w F₀ s u x z ≤ (2 : ℝ) ^ (N + m) * Real.exp E := by
    calc pspinExtPartition N m K β_eff w F₀ s u x z
        ≤ ∑ σ : Fin (N + m) → Bool, ∑ a : A, w a * Real.exp E := by
          refine Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hw0 a)
          have h1 := le_abs_self (b σ a)
          have h2 := le_abs_self (pertHamiltonian s u z (pertExtSpinRestr σ))
          linarith [hb_le σ a, hpert_le (pertExtSpinRestr σ)]
      _ = ∑ _σ : Fin (N + m) → Bool, Real.exp E := by
          refine Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, hw1, one_mul]
      _ = (2 : ℝ) ^ (N + m) * Real.exp E := by
          simp [Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
  have hlog_lo : Real.log (w a₀) - E ≤
      Real.log (pspinExtPartition N m K β_eff w F₀ s u x z) := by
    have h1 := Real.log_le_log (mul_pos ha₀ (Real.exp_pos (-E))) hlo
    rwa [Real.log_mul ha₀.ne' (Real.exp_ne_zero _), Real.log_exp, ← sub_eq_add_neg] at h1
  have hlog_hi : Real.log (pspinExtPartition N m K β_eff w F₀ s u x z) ≤
      ((N + m : ℝ) * Real.log 2) + E := by
    have h1 := Real.log_le_log
      (pspinExtPartition_pos N m K β_eff w hw0 hw1 F₀ s u x z) hhi
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
      Nat.cast_add] at h1
  have hlog2 : 0 ≤ (N + m : ℝ) * Real.log 2 :=
    mul_nonneg (by positivity) (Real.log_nonneg one_le_two)
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · have := neg_abs_le (Real.log (w a₀))
    dsimp only [dom, E]
    linarith
  · have := abs_nonneg (Real.log (w a₀))
    dsimp only [dom, E]
    linarith

lemma log_pspinExtPartition_zero_le_integral_z (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (s : ℝ) (u : Fin N → ℝ)
    (x : IdxK (N + m) K → ℝ) :
    Real.log (pspinExtPartition N m K β_eff w F₀ 0 u x 0) ≤
      ∫ z, Real.log (pspinExtPartition N m K β_eff w F₀ s u x z)
        ∂pertCouplingMeasure N N := by
  let b (σ : Fin (N + m) → Bool) (a : A) : ℝ := canonHamiltonianK β_eff σ x + F₀ σ a
  have hpt (z : PertSpinIdx N N → ℝ) :
      2 * Real.log (pspinExtPartition N m K β_eff w F₀ 0 u x 0) ≤
        Real.log (pspinExtPartition N m K β_eff w F₀ s u x z) +
          Real.log (pspinExtPartition N m K β_eff w F₀ s u x (-z)) := by
    let f1 (p : (Fin (N + m) → Bool) × A) : ℝ :=
      Real.sqrt (w p.2) * Real.exp ((b p.1 p.2 + pertHamiltonian s u z (pertExtSpinRestr p.1)) / 2)
    let f2 (p : (Fin (N + m) → Bool) × A) : ℝ :=
      Real.sqrt (w p.2) * Real.exp ((b p.1 p.2 - pertHamiltonian s u z (pertExtSpinRestr p.1)) / 2)
    have hpert0 : ∀ τ : Fin N → Bool, pertHamiltonian 0 u 0 τ = 0 :=
      fun τ ↦ by simp [pertHamiltonian_def]
    have hid : pspinExtPartition N m K β_eff w F₀ 0 u x 0 =
        ∑ p : (Fin (N + m) → Bool) × A, f1 p * f2 p := by
      rw [pspinExtPartition_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [f1, f2, b]
      rw [hpert0, add_zero]
      calc w a * Real.exp (canonHamiltonianK β_eff σ x + F₀ σ a)
          = (Real.sqrt (w a) * Real.sqrt (w a)) *
              Real.exp ((canonHamiltonianK β_eff σ x + F₀ σ a +
                  pertHamiltonian s u z (pertExtSpinRestr σ)) / 2 +
                (canonHamiltonianK β_eff σ x + F₀ σ a -
                  pertHamiltonian s u z (pertExtSpinRestr σ)) / 2) := by
            rw [Real.mul_self_sqrt (hw0 a)]; congr 2; ring
        _ = _ := by rw [Real.exp_add]; ring
    have hf1 : ∑ p : (Fin (N + m) → Bool) × A, f1 p ^ 2 =
        pspinExtPartition N m K β_eff w F₀ s u x z := by
      rw [pspinExtPartition_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [f1, b]
      rw [mul_pow, Real.sq_sqrt (hw0 a), ← Real.exp_nat_mul]
      congr 2; ring
    have hf2 : ∑ p : (Fin (N + m) → Bool) × A, f2 p ^ 2 =
        pspinExtPartition N m K β_eff w F₀ s u x (-z) := by
      rw [pspinExtPartition_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [f2, b]
      rw [mul_pow, Real.sq_sqrt (hw0 a), ← Real.exp_nat_mul, pertHamiltonian_neg]
      congr 2; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f1 f2
    rw [← hid, hf1, hf2] at hcs
    have hlog := Real.log_le_log
      (sq_pos_of_pos (pspinExtPartition_pos N m K β_eff w hw0 hw1 F₀ 0 u x 0)) hcs
    rw [Real.log_pow, Real.log_mul
      (pspinExtPartition_pos N m K β_eff w hw0 hw1 F₀ s u x z).ne'
      (pspinExtPartition_pos N m K β_eff w hw0 hw1 F₀ s u x (-z)).ne', Nat.cast_ofNat] at hlog
    exact hlog
  let f : (PertSpinIdx N N → ℝ) → ℝ :=
    fun z ↦ Real.log (pspinExtPartition N m K β_eff w F₀ s u x z)
  let fn : (PertSpinIdx N N → ℝ) → ℝ :=
    fun z ↦ Real.log (pspinExtPartition N m K β_eff w F₀ s u x (-z))
  have hint := integrable_log_pspinExtPartition_z N m K β_eff w hw0 hw1 F₀ s u x
  have hmp := measurePreserving_neg_pertCoupling' N N
  let negE : (PertSpinIdx N N → ℝ) ≃ᵐ (PertSpinIdx N N → ℝ) :=
    ⟨Equiv.neg _, measurable_neg, measurable_neg⟩
  have hint_neg : Integrable fn (pertCouplingMeasure N N) :=
    hmp.integrable_comp_of_integrable hint
  have hneg : (∫ z, fn z ∂pertCouplingMeasure N N) = ∫ z, f z ∂pertCouplingMeasure N N :=
    hmp.integral_comp negE.measurableEmbedding f
  have hmono : (∫ _ : PertSpinIdx N N → ℝ,
      2 * Real.log (pspinExtPartition N m K β_eff w F₀ 0 u x 0) ∂pertCouplingMeasure N N) ≤
      ∫ z, f z + fn z ∂pertCouplingMeasure N N :=
    integral_mono (integrable_const _) (hint.add hint_neg) hpt
  rw [integral_const, probReal_univ, one_smul, integral_add hint hint_neg,
    hneg, ← two_mul] at hmono
  exact le_of_mul_le_mul_left hmono two_pos

private lemma integral_exp_pertHamiltonian_le' {N P : ℕ} (hN : 1 ≤ N) (s : ℝ)
    {u : Fin P → ℝ} (hu : ∀ p : Fin P, u p ∈ Set.Icc (1 : ℝ) 2) (σ : Fin N → Bool) :
    (∫ z, Real.exp (pertHamiltonian s u z σ) ∂pertCouplingMeasure N P) ≤
      Real.exp (2 / 3 * s ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hexp_eq : (fun z : PertSpinIdx N P → ℝ ↦ Real.exp (pertHamiltonian s u z σ)) =
      fun z ↦ ∏ idx : PertSpinIdx N P,
        Real.exp (s * pertWeight idx.1.1 * u idx.1 *
          (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
          (∏ j : Fin (idx.1.1 + 1), isingSpin (σ (idx.2 j))) * z idx) := by
    ext z
    rw [pertHamiltonian_def, Finset.mul_sum, Real.exp_sum]
    have hprod_p : ∀ p : Fin P,
        Real.exp (s * (pertWeight p.1 * u p * pertTermField p z σ)) =
          ∏ α : Fin (p.1 + 1) → Fin N,
            Real.exp (s * pertWeight p.1 * u p *
              (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
              (∏ j : Fin (p.1 + 1), isingSpin (σ (α j))) * z ⟨p, α⟩) := fun p ↦ by
      rw [pertTermField_def, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      ring_nf
    simp_rw [hprod_p]
    exact (Fintype.prod_sigma (f := fun idx : PertSpinIdx N P ↦
      Real.exp (s * pertWeight idx.1.1 * u idx.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
        (∏ j : Fin (idx.1.1 + 1), isingSpin (σ (idx.2 j))) * z idx))).symm
  let c (idx : PertSpinIdx N P) : ℝ :=
    s * pertWeight idx.1.1 * u idx.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
      (∏ j : Fin (idx.1.1 + 1), isingSpin (σ (idx.2 j)))
  have hmgf (t : ℝ) :
      (∫ x : ℝ, Real.exp (t * x) ∂gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  have hpi : (∫ z : PertSpinIdx N P → ℝ,
      ∏ idx : PertSpinIdx N P, Real.exp (c idx * z idx) ∂pertCouplingMeasure N P) =
      ∏ idx : PertSpinIdx N P, Real.exp (c idx ^ 2 / 2) := by
    rw [pertCouplingMeasure_def,
      integral_fintype_prod_eq_prod (f := fun idx (x : ℝ) ↦ Real.exp (c idx * x))]
    exact Finset.prod_congr rfl fun idx _ ↦ hmgf (c idx)
  have hc_sum : ∑ idx : PertSpinIdx N P, c idx ^ 2 / 2 ≤ 2 / 3 * s ^ 2 := by
    have hspin_sq (p : Fin P) (α : Fin (p.1 + 1) → Fin N) :
        (∏ j : Fin (p.1 + 1), isingSpin (σ (α j))) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      cases σ (α j) <;> simp [isingSpin_true, isingSpin_false]
    have hsq_term (p : Fin P) (α : Fin (p.1 + 1) → Fin N) :
        c ⟨p, α⟩ ^ 2 / 2 =
          (s ^ 2 * pertWeight p.1 ^ 2 * u p ^ 2 / 2) * ((N : ℝ) ^ (p.1 + 1))⁻¹ := by
      dsimp only [c]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hspin_sq p α, mul_one, inv_pow,
        Real.sq_sqrt (pow_nonneg hNpos.le _)]
      ring
    calc ∑ idx : PertSpinIdx N P, c idx ^ 2 / 2
        = ∑ p : Fin P, ∑ α : Fin (p.1 + 1) → Fin N, c ⟨p, α⟩ ^ 2 / 2 :=
          Fintype.sum_sigma _
      _ = ∑ p : Fin P, (s ^ 2 * pertWeight p.1 ^ 2 * u p ^ 2 / 2) *
            ((N : ℝ) ^ (p.1 + 1))⁻¹ * (Fintype.card (Fin (p.1 + 1) → Fin N) : ℝ) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp_rw [hsq_term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = ∑ p : Fin P, s ^ 2 * pertWeight p.1 ^ 2 * u p ^ 2 / 2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
            mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hNpos.ne'), mul_one]
      _ ≤ ∑ p : Fin P, 2 * s ^ 2 * pertWeight p.1 ^ 2 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hu2 : u p ^ 2 ≤ 4 := by nlinarith [(hu p).1, (hu p).2]
          calc s ^ 2 * pertWeight p.1 ^ 2 * u p ^ 2 / 2
              = (s ^ 2 * pertWeight p.1 ^ 2) * (u p ^ 2 / 2) := by ring
            _ ≤ (s ^ 2 * pertWeight p.1 ^ 2) * 2 :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 2 * s ^ 2 * pertWeight p.1 ^ 2 := by ring
      _ = 2 * s ^ 2 * ∑ p : Fin P, pertWeight p.1 ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 2 * s ^ 2 * (1 / 3) := by gcongr; exact sum_pertWeight_sq_le P
      _ = 2 / 3 * s ^ 2 := by ring
  rw [hexp_eq]
  change (∫ z : PertSpinIdx N P → ℝ,
      ∏ idx : PertSpinIdx N P, Real.exp (c idx * z idx) ∂pertCouplingMeasure N P) ≤ _
  rw [hpi, ← Real.exp_sum]
  exact Real.exp_le_exp.mpr hc_sum

lemma integral_log_pspinExtPartition_z_le {N : ℕ} (hN : 1 ≤ N) (m K : ℕ)
    (β_eff : ℕ → ℝ) {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ) (s : ℝ)
    {u : Fin N → ℝ} (hu : ∀ p : Fin N, u p ∈ Set.Icc (1 : ℝ) 2)
    (x : IdxK (N + m) K → ℝ) :
    (∫ z, Real.log (pspinExtPartition N m K β_eff w F₀ s u x z) ∂pertCouplingMeasure N N) ≤
      Real.log (pspinExtPartition N m K β_eff w F₀ 0 u x 0) + 2 / 3 * s ^ 2 := by
  let Z0 : ℝ := pspinExtPartition N m K β_eff w F₀ 0 u x 0
  let c : ℝ := Z0 * Real.exp (2 / 3 * s ^ 2)
  have hZ0_pos : 0 < Z0 := pspinExtPartition_pos N m K β_eff w hw0 hw1 F₀ 0 u x 0
  have hc_pos : 0 < c := mul_pos hZ0_pos (Real.exp_pos _)
  have hexp_int_single (σ : Fin (N + m) → Bool) :
      Integrable (fun z : PertSpinIdx N N → ℝ ↦
          Real.exp (pertHamiltonian s u z (pertExtSpinRestr σ)))
        (pertCouplingMeasure N N) := by
    have heq : (fun z : PertSpinIdx N N → ℝ ↦
          Real.exp (pertHamiltonian s u z (pertExtSpinRestr σ))) =
        fun z ↦ ∏ idx : PertSpinIdx N N,
          Real.exp (s * pertWeight idx.1.1 * u idx.1 *
            (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
            (∏ j : Fin (idx.1.1 + 1), isingSpin ((pertExtSpinRestr σ) (idx.2 j))) * z idx) := by
      ext z
      rw [pertHamiltonian_def, Finset.mul_sum, Real.exp_sum]
      have hprod_p : ∀ p : Fin N,
          Real.exp (s * (pertWeight p.1 * u p * pertTermField p z (pertExtSpinRestr σ))) =
            ∏ α : Fin (p.1 + 1) → Fin N,
              Real.exp (s * pertWeight p.1 * u p *
                (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
                (∏ j : Fin (p.1 + 1), isingSpin ((pertExtSpinRestr σ) (α j))) *
                z ⟨p, α⟩) := fun p ↦ by
        rw [pertTermField_def, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun α _ ↦ ?_
        ring_nf
      simp_rw [hprod_p]
      exact (Fintype.prod_sigma (f := fun idx : PertSpinIdx N N ↦
        Real.exp (s * pertWeight idx.1.1 * u idx.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
          (∏ j : Fin (idx.1.1 + 1), isingSpin ((pertExtSpinRestr σ) (idx.2 j))) *
          z idx))).symm
    rw [heq, pertCouplingMeasure_def]
    exact Integrable.fintype_prod (μ := fun _ : PertSpinIdx N N ↦ gaussianReal 0 1)
      fun idx ↦ by
        simpa using integrable_exp_mul_gaussianReal
          (s * pertWeight idx.1.1 * u idx.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
            ∏ j : Fin (idx.1.1 + 1), isingSpin ((pertExtSpinRestr σ) (idx.2 j)))
  have hsplit :
      (fun z : PertSpinIdx N N → ℝ ↦ pspinExtPartition N m K β_eff w F₀ s u x z) =
      fun z ↦ ∑ σ : Fin (N + m) → Bool, ∑ a : A,
        (w a * Real.exp (canonHamiltonianK β_eff σ x + F₀ σ a)) *
          Real.exp (pertHamiltonian s u z (pertExtSpinRestr σ)) := by
    ext z
    rw [pspinExtPartition_def]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Real.exp_add, mul_assoc]
  have hpart_int : Integrable (fun z ↦ pspinExtPartition N m K β_eff w F₀ s u x z)
      (pertCouplingMeasure N N) := by
    rw [hsplit]
    exact integrable_finsetSum Finset.univ fun σ _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ (hexp_int_single σ).const_mul _
  have hEZ_le :
      (∫ z, pspinExtPartition N m K β_eff w F₀ s u x z ∂pertCouplingMeasure N N) ≤ c := by
    rw [hsplit, integral_finsetSum Finset.univ fun σ _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ (hexp_int_single σ).const_mul _]
    calc ∑ σ : Fin (N + m) → Bool, ∫ z, ∑ a : A,
            (w a * Real.exp (canonHamiltonianK β_eff σ x + F₀ σ a)) *
              Real.exp (pertHamiltonian s u z (pertExtSpinRestr σ)) ∂pertCouplingMeasure N N
        = ∑ σ : Fin (N + m) → Bool, ∑ a : A,
            (w a * Real.exp (canonHamiltonianK β_eff σ x + F₀ σ a)) *
              ∫ z, Real.exp (pertHamiltonian s u z (pertExtSpinRestr σ))
                ∂pertCouplingMeasure N N := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun a _ ↦ (hexp_int_single σ).const_mul _]
          refine Finset.sum_congr rfl fun a _ ↦ integral_const_mul _ _
      _ ≤ ∑ σ : Fin (N + m) → Bool, ∑ a : A,
            (w a * Real.exp (canonHamiltonianK β_eff σ x + F₀ σ a)) *
              Real.exp (2 / 3 * s ^ 2) := by
          refine Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left
              (integral_exp_pertHamiltonian_le' hN s hu (pertExtSpinRestr σ))
              (mul_nonneg (hw0 a) (Real.exp_pos _).le)
      _ = c := by
          have hpert0 : ∀ τ : Fin N → Bool, pertHamiltonian 0 u 0 τ = 0 :=
            fun τ ↦ by simp [pertHamiltonian_def]
          simp_rw [← Finset.sum_mul, c, Z0, pspinExtPartition_def, hpert0, add_zero]
  have hpt (z : PertSpinIdx N N → ℝ) :
      Real.log (pspinExtPartition N m K β_eff w F₀ s u x z) ≤
        Real.log c + (pspinExtPartition N m K β_eff w F₀ s u x z / c - 1) := by
    have hdiv_pos : 0 < pspinExtPartition N m K β_eff w F₀ s u x z / c :=
      div_pos (pspinExtPartition_pos N m K β_eff w hw0 hw1 F₀ s u x z) hc_pos
    have h1 := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div (pspinExtPartition_pos N m K β_eff w hw0 hw1 F₀ s u x z).ne'
      hc_pos.ne'] at h1
    linarith
  have hint_log := integrable_log_pspinExtPartition_z N m K β_eff w hw0 hw1 F₀ s u x
  have hint_rhs :
      Integrable (fun z ↦ Real.log c + (pspinExtPartition N m K β_eff w F₀ s u x z / c - 1))
        (pertCouplingMeasure N N) :=
    (integrable_const _).add ((hpart_int.div_const c).sub (integrable_const 1))
  have hmono := integral_mono hint_log hint_rhs hpt
  have hrhs_eq :
      (∫ z, Real.log c + (pspinExtPartition N m K β_eff w F₀ s u x z / c - 1)
          ∂pertCouplingMeasure N N) =
        Real.log c +
          ((∫ z, pspinExtPartition N m K β_eff w F₀ s u x z ∂pertCouplingMeasure N N) / c -
            1) := by
    rw [integral_add (f := fun _ ↦ Real.log c)
        (g := fun z ↦ pspinExtPartition N m K β_eff w F₀ s u x z / c - 1)
        (integrable_const _) ((hpart_int.div_const c).sub (integrable_const 1)),
      integral_sub (f := fun z ↦ pspinExtPartition N m K β_eff w F₀ s u x z / c)
        (g := fun _ ↦ 1) (hpart_int.div_const c) (integrable_const 1),
      integral_const, probReal_univ, one_smul,
      integral_const, probReal_univ, one_smul,
      integral_div]
  rw [hrhs_eq] at hmono
  have hdiv_le :
      (∫ z, pspinExtPartition N m K β_eff w F₀ s u x z
        ∂pertCouplingMeasure N N) / c - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hc_pos]
    exact hEZ_le
  have hlogc : Real.log c = Real.log Z0 + 2 / 3 * s ^ 2 := by
    rw [show c = Z0 * Real.exp (2 / 3 * s ^ 2) from rfl,
      Real.log_mul hZ0_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

end PerturbationSandwich

section RuelleInterpSetup

/-- Normalized Ruelle leaf probability distribution agreeing with `leafWeight / ruelleTotalZ`
on `RuelleWeightGood ωW` and uniform elsewhere so `0 ≤ w α` and `∑ α, w α = 1`
hold everywhere. -/
noncomputable def ruelleLeafProbGood {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ)
    (ωW : RuelleWeightState k B) (α : RuelleLeaf k B) : ℝ :=
  @ite ℝ (RuelleWeightGood ωW) (Classical.propDecidable _)
    (leafWeight m B ωW α / ruelleTotalZ m B ωW) (Fintype.card (RuelleLeaf k B) : ℝ)⁻¹

lemma ruelleLeafProbGood_def {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ)
    (ωW : RuelleWeightState k B) (α : RuelleLeaf k B) :
    ruelleLeafProbGood m B ωW α =
      @ite ℝ (RuelleWeightGood ωW) (Classical.propDecidable _)
        (leafWeight m B ωW α / ruelleTotalZ m B ωW) (Fintype.card (RuelleLeaf k B) : ℝ)⁻¹ := rfl

lemma ruelleLeafProbGood_nonneg {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ)
    (hB : PosBranching B) (ωW : RuelleWeightState k B) (α : RuelleLeaf k B) :
    0 ≤ ruelleLeafProbGood m B ωW α := by
  dsimp only [ruelleLeafProbGood]
  by_cases hg : RuelleWeightGood ωW
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
    exact div_nonneg (leafWeight_pos_of_good m B hB hg α).le
      (ruelleTotalZ_pos_of_good m B hB hg).le
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]
    positivity

lemma sum_ruelleLeafProbGood_eq_one {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ)
    (hB : PosBranching B) (ωW : RuelleWeightState k B) :
    ∑ α : RuelleLeaf k B, ruelleLeafProbGood m B ωW α = 1 := by
  dsimp only [ruelleLeafProbGood]
  by_cases hg : RuelleWeightGood ωW
  · simp_rw [ite_eq_left_of_eq_true _ _ (eq_true hg), ← Finset.sum_div]
    change ruelleTotalZ m B ωW / ruelleTotalZ m B ωW = 1
    exact div_self (ruelleTotalZ_pos_of_good m B hB hg).ne'
  · simp_rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]
    obtain ⟨α₀⟩ := nonempty_ruelleLeaf hB
    have hcard : (Fintype.card (RuelleLeaf k B) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ ⟨α₀⟩)
    simp [hcard]

lemma ruelleLeafProbGood_eq_of_good {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ)
    {ωW : RuelleWeightState k B} (hg : RuelleWeightGood ωW) (α : RuelleLeaf k B) :
    ruelleLeafProbGood m B ωW α = leafWeight m B ωW α / ruelleTotalZ m B ωW := by
  dsimp only [ruelleLeafProbGood]
  exact ite_eq_left_of_eq_true _ _ (eq_true hg)

/-- Auxiliary Ruelle + external-field potential `F₀(σ, α)` in the Guerra–Ruelle
interpolation. -/
noncomputable def ruelleInterpF₀ (N : ℕ) (β : ℕ → ℝ) (K : ℕ) (h : ℝ)
    {k : ℕ} (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ) (t : ℝ)
    (ωG ωR : Fin N → RuelleGaussState k B)
    (σ : Fin (N + 0) → Bool) (α : RuelleLeaf k B) : ℝ :=
  h * ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) +
    Real.sqrt (1 - t) *
      ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) * leafField (pspinInc β K q) (ωG i) α +
    Real.sqrt t *
      ∑ i : Fin N, leafField (pspinRadInc β K q) (ωR i) α

lemma ruelleInterpF₀_def (N : ℕ) (β : ℕ → ℝ) (K : ℕ) (h : ℝ)
    {k : ℕ} (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ) (t : ℝ)
    (ωG ωR : Fin N → RuelleGaussState k B)
    (σ : Fin (N + 0) → Bool) (α : RuelleLeaf k B) :
    ruelleInterpF₀ N β K h B q t ωG ωR σ α =
      h * ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) +
        Real.sqrt (1 - t) *
          ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i)) * leafField (pspinInc β K q) (ωG i) α +
        Real.sqrt t *
          ∑ i : Fin N, leafField (pspinRadInc β K q) (ωR i) α := rfl

lemma pspinExtPartition_ruelleInterp_zero (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ)
    {ωW : RuelleWeightState k B} (hg : RuelleWeightGood ωW)
    (ωG ωR : Fin N → RuelleGaussState k B) (u : Fin N → ℝ) (x : IdxK (N + 0) K → ℝ) :
    pspinExtPartition N 0 K (fun p ↦ Real.sqrt 0 * β p) (ruelleLeafProbGood m B ωW)
        (ruelleInterpF₀ N β K h B q 0 ωG ωR) 0 u x 0 =
      ruelleTreeZProd N m (pspinInc β K q) B (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) ωW ωG /
        ruelleTreeZProd N m (pspinInc β K q) B (fun _ ↦ 1) (fun _ ↦ h) ωW ωG := by
  have hzero_H : ∀ σ : Fin (N + 0) → Bool,
      canonHamiltonianK (fun p ↦ Real.sqrt 0 * β p) σ x = 0 := fun σ ↦ by
    simp [canonHamiltonianK_def, coeffK_def]
  have hpert0 : ∀ τ : Fin N → Bool, pertHamiltonian 0 u 0 τ = 0 :=
    fun τ ↦ by simp [pertHamiltonian_def]
  rw [pspinExtPartition_def]
  have hexp_eq : ∀ (σ : Fin (N + 0) → Bool) (α : RuelleLeaf k B),
      Real.exp (canonHamiltonianK (fun p ↦ Real.sqrt 0 * β p) σ x +
          ruelleInterpF₀ N β K h B q 0 ωG ωR σ α +
          pertHamiltonian 0 u 0 (pertExtSpinRestr σ)) =
        ∏ i : Fin N, Real.exp ((h + leafField (pspinInc β K q) (ωG i) α) *
          isingSpin (σ (Fin.castAdd 0 i))) := fun σ α ↦ by
    rw [hzero_H σ, hpert0, zero_add, add_zero, ruelleInterpF₀]
    simp only [sub_zero, Real.sqrt_one, one_mul, Real.sqrt_zero, zero_mul, add_zero]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  calc ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
          ruelleLeafProbGood m B ωW α *
            Real.exp (canonHamiltonianK (fun p ↦ Real.sqrt 0 * β p) σ x +
              ruelleInterpF₀ N β K h B q 0 ωG ωR σ α +
              pertHamiltonian 0 u 0 (pertExtSpinRestr σ))
      = ∑ α : RuelleLeaf k B, ruelleLeafProbGood m B ωW α *
          ∑ σ : Fin (N + 0) → Bool,
            ∏ i : Fin N, Real.exp ((h + leafField (pspinInc β K q) (ωG i) α) *
              isingSpin (σ (Fin.castAdd 0 i))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ by rw [hexp_eq σ α]
    _ = ∑ α : RuelleLeaf k B, (leafWeight m B ωW α / ruelleTotalZ m B ωW) *
          ∏ i : Fin N, (2 * Real.cosh (h + leafField (pspinInc β K q) (ωG i) α)) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [ruelleLeafProbGood_eq_of_good m B hg α]
        congr 1
        have hsum_prod : (∑ σ : Fin (N + 0) → Bool, ∏ i : Fin N,
              Real.exp ((h + leafField (pspinInc β K q) (ωG i) α) *
                isingSpin (σ (Fin.castAdd 0 i)))) =
            ∏ i : Fin N, ∑ b : Bool,
              Real.exp ((h + leafField (pspinInc β K q) (ωG i) α) * isingSpin b) :=
          (Fintype.prod_sum fun (i : Fin N) (b : Bool) ↦
            Real.exp ((h + leafField (pspinInc β K q) (ωG i) α) * isingSpin b)).symm
        rw [hsum_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, mul_one, mul_neg, mul_one,
          Real.cosh_eq]
        ring
    _ = ruelleTreeZProd N m (pspinInc β K q) B (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) ωW ωG /
          ruelleTreeZProd N m (pspinInc β K q) B (fun _ ↦ 1) (fun _ ↦ h) ωW ωG := by
        rw [ruelleTreeZProd_eq_sum_leafWeight, ruelleTreeZProd_const_one]
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]

lemma pspinExtPartition_ruelleInterp_one (N K : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (q : Fin (k + 1) → ℝ)
    {ωW : RuelleWeightState k B} (hg : RuelleWeightGood ωW)
    (ωG ωR : Fin N → RuelleGaussState k B) (u : Fin N → ℝ) (x : IdxK (N + 0) K → ℝ) :
    pspinExtPartition N 0 K (fun p ↦ Real.sqrt 1 * β p) (ruelleLeafProbGood m B ωW)
        (ruelleInterpF₀ N β K h B q 1 ωG ωR) 0 u x 0 =
      canonPartitionK β h x *
        (ruelleTreeZProd N m (pspinRadInc β K q) B Real.exp (fun _ ↦ 0) ωW ωR /
          ruelleTreeZProd N m (pspinRadInc β K q) B (fun _ ↦ 1) (fun _ ↦ 0) ωW ωR) := by
  have hone_H : ∀ σ : Fin (N + 0) → Bool,
      canonHamiltonianK (fun p ↦ Real.sqrt 1 * β p) σ x =
        canonHamiltonianK β σ x := fun σ ↦ by
    simp [canonHamiltonianK_def, coeffK_def]
  have hpert0 : ∀ τ : Fin N → Bool, pertHamiltonian 0 u 0 τ = 0 :=
    fun τ ↦ by simp [pertHamiltonian_def]
  have hcast : ∀ i : Fin N, Fin.castAdd 0 i = i := fun i ↦ Fin.ext rfl
  rw [pspinExtPartition_def]
  have hfactor : ∀ (σ : Fin (N + 0) → Bool) (α : RuelleLeaf k B),
      ruelleLeafProbGood m B ωW α *
          Real.exp (canonHamiltonianK (fun p ↦ Real.sqrt 1 * β p) σ x +
            ruelleInterpF₀ N β K h B q 1 ωG ωR σ α +
            pertHamiltonian 0 u 0 (pertExtSpinRestr σ)) =
        Real.exp (canonHamiltonianK β σ x + h * ∑ i : Fin N, isingSpin (σ i)) *
          ((leafWeight m B ωW α / ruelleTotalZ m B ωW) *
            ∏ i : Fin N, Real.exp (0 + leafField (pspinRadInc β K q) (ωR i) α)) :=
    fun σ α ↦ by
      rw [hone_H σ, hpert0, add_zero, ruelleInterpF₀, sub_self, Real.sqrt_zero,
        Real.sqrt_one, zero_mul,
        add_zero (h * ∑ i : Fin N, isingSpin (σ (Fin.castAdd 0 i))),
        one_mul, ruelleLeafProbGood_eq_of_good m B hg α]
      simp_rw [hcast, zero_add]
      rw [← Real.exp_sum, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      congr 2
      ring
  calc ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
          ruelleLeafProbGood m B ωW α *
            Real.exp (canonHamiltonianK (fun p ↦ Real.sqrt 1 * β p) σ x +
              ruelleInterpF₀ N β K h B q 1 ωG ωR σ α +
              pertHamiltonian 0 u 0 (pertExtSpinRestr σ))
      = ∑ σ : Fin (N + 0) → Bool, ∑ α : RuelleLeaf k B,
          Real.exp (canonHamiltonianK β σ x + h * ∑ i : Fin N, isingSpin (σ i)) *
            ((leafWeight m B ωW α / ruelleTotalZ m B ωW) *
              ∏ i : Fin N, Real.exp (0 + leafField (pspinRadInc β K q) (ωR i) α)) := by
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun α _ ↦ hfactor σ α
    _ = canonPartitionK β h x *
          (ruelleTreeZProd N m (pspinRadInc β K q) B Real.exp (fun _ ↦ 0) ωW ωR /
            ruelleTreeZProd N m (pspinRadInc β K q) B (fun _ ↦ 1) (fun _ ↦ 0) ωW ωR) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        rw [ruelleTreeZProd_eq_sum_leafWeight, ruelleTreeZProd_const_one]
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]

end RuelleInterpSetup

end ProbabilityTheory
