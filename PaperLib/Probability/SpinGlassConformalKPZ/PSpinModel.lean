module

public import PaperLib.Probability.SpinGlassConformalKPZ.TruncPSpin
public import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedOverlap
public import PaperLib.Probability.SpinGlassConformalKPZ.GaussianPoincare

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Prod
public import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Generalized Extended Perturbed Mixed $p$-Spin Model and Overlap Law

Defines the `(N + m)`-spin truncated mixed $p$-spin model coupled to a multi-spin Gaussian
perturbation `z` (`pertScale N = N ^ (3 / 8)`) and an arbitrary finite auxiliary probability space
`(A, w, F₀)`. Proves `IsReplicaOverlapLaw`, `unitPsdOverlapCone` support, continuity in `u`,
principal-block marginal evaluation, and the uniform Poincaré variance bound
`variance_logPspinExtPartition_le` independent of `(A, w, F₀)`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal InnerProductSpace

namespace ProbabilityTheory

section WeightedLogPartitionPoincare

/-- Weighted Poincaré variance bound for linear-Gaussian log-partition functions: if
`Φ g = Real.log (∑ s : S, w s * Real.exp (b s + ∑ p : α, g p * c p s))` with `0 ≤ w s` and
`∑ s, w s = 1`, then `Var(Φ) ≤ ∑ p : α, ‖c p‖ ^ 2`. -/
theorem variance_logWeightedSumExp_linear_le {α S : Type*} [Fintype α] [Fintype S]
    {w : S → ℝ} (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s : S, w s = 1)
    (b : S → ℝ) (c : α → S → ℝ) :
    variance (fun g : α → ℝ ↦
        Real.log (∑ s : S, w s * Real.exp (b s + ∑ p : α, g p * c p s)))
        (Measure.pi fun _ : α ↦ gaussianReal 0 1) ≤
      ∑ p : α, ‖c p‖ ^ 2 := by
  classical
  let μ : Measure (α → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let Z : (α → ℝ) → ℝ :=
    fun g ↦ ∑ s : S, w s * Real.exp (b s + ∑ p : α, g p * c p s)
  let Φ : (α → ℝ) → ℝ := fun g ↦ Real.log (Z g)
  have hex_pos : ∃ s₀ : S, 0 < w s₀ := by
    by_contra hno
    push Not at hno
    have hzero : ∑ s : S, w s = 0 := Finset.sum_eq_zero fun s _ ↦ le_antisymm (hno s) (hw0 s)
    linarith
  obtain ⟨s₀, hs₀⟩ := hex_pos
  have hZ_pos (g : α → ℝ) : 0 < Z g := by
    refine lt_of_lt_of_le (mul_pos hs₀ (Real.exp_pos (b s₀ + ∑ p : α, g p * c p s₀))) ?_
    exact Finset.single_le_sum (f := fun s : S ↦ w s * Real.exp (b s + ∑ p : α, g p * c p s))
      (fun s _ ↦ mul_nonneg (hw0 s) (Real.exp_pos _).le)
      (Finset.mem_univ s₀)
  have hZ_cd : ContDiff ℝ 1 Z :=
    ContDiff.sum fun s _ ↦ contDiff_const.mul <| ContDiff.exp (contDiff_const.add
      (ContDiff.sum fun p _ ↦ (contDiff_pi.mp contDiff_id p).mul contDiff_const))
  have hΦ_cd : ContDiff ℝ 1 Φ := hZ_cd.log fun g ↦ (hZ_pos g).ne'
  let C₀ : ℝ := ∑ p : α, ‖c p‖
  have hC₀_ge (p : α) : ‖c p‖ ≤ C₀ :=
    Finset.single_le_sum (fun q _ ↦ norm_nonneg (c q)) (Finset.mem_univ p)
  have hgrowth (g : α → ℝ) :
      |Φ g| ≤ |Real.log (w s₀)| + ‖b‖ + C₀ * ∑ p : α, |g p| := by
    have hE (s : S) : |b s + ∑ p : α, g p * c p s| ≤ ‖b‖ + C₀ * ∑ p : α, |g p| := by
      have hb : |b s| ≤ ‖b‖ := (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm b s
      have hs : |∑ p : α, g p * c p s| ≤ C₀ * ∑ p : α, |g p| := by
        calc |∑ p : α, g p * c p s|
            ≤ ∑ p : α, |g p * c p s| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ p : α, |g p| * |c p s| := Finset.sum_congr rfl fun p _ ↦ abs_mul _ _
          _ ≤ ∑ p : α, |g p| * C₀ := Finset.sum_le_sum fun p _ ↦
              mul_le_mul_of_nonneg_left
                (((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (c p) s).trans (hC₀_ge p))
                (abs_nonneg _)
          _ = C₀ * ∑ p : α, |g p| := by rw [← Finset.sum_mul, mul_comm]
      exact (abs_add_le _ _).trans (add_le_add hb hs)
    set M : ℝ := ‖b‖ + C₀ * ∑ p : α, |g p|
    have hlo : w s₀ * Real.exp (-M) ≤ Z g :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_of_abs_le (hE s₀))) hs₀.le).trans
        (Finset.single_le_sum (f := fun s : S ↦ w s * Real.exp (b s + ∑ p : α, g p * c p s))
          (fun s _ ↦ mul_nonneg (hw0 s) (Real.exp_pos _).le) (Finset.mem_univ s₀))
    have hhi : Z g ≤ Real.exp M := by
      calc Z g ≤ ∑ s : S, w s * Real.exp M := Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans (hE s))) (hw0 s)
        _ = Real.exp M := by rw [← Finset.sum_mul, hw1, one_mul]
    have hlog_lo : Real.log (w s₀) - M ≤ Φ g := by
      have h1 := Real.log_le_log (mul_pos hs₀ (Real.exp_pos (-M))) hlo
      rwa [Real.log_mul hs₀.ne' (Real.exp_ne_zero _), Real.log_exp, ← sub_eq_add_neg] at h1
    have hlog_hi : Φ g ≤ M := by
      have h1 := Real.log_le_log (hZ_pos g) hhi
      rwa [Real.log_exp] at h1
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (w s₀))],
      by linarith [abs_nonneg (Real.log (w s₀))]⟩
  have hderiv_eq (g : α → ℝ) (i : α) :
      fderiv ℝ Φ g (Pi.single i 1) =
        (∑ s : S, w s * Real.exp (b s + ∑ p : α, g p * c p s) * c i s) / Z g := by
    let v : α → ℝ := Pi.single i (1 : ℝ)
    let γ : ℝ → (α → ℝ) := fun t ↦ g + t • v
    have hγ0 : γ 0 = g := by simp [γ]
    have hγ : HasDerivAt γ v 0 := by
      change HasDerivAt (fun t : ℝ ↦ g + t • v) v 0
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add g
    have hL : HasDerivAt (Φ ∘ γ) (fderiv ℝ Φ g v) 0 := by
      have hdiff := (hΦ_cd.differentiable one_ne_zero g).hasFDerivAt
      rw [← hγ0] at hdiff
      simpa [hγ0] using hdiff.comp_hasDerivAt 0 hγ
    have hR : HasDerivAt (fun t : ℝ ↦ Real.log (Z (γ t)))
        ((∑ s : S, w s * Real.exp (b s + ∑ p : α, g p * c p s) * c i s) / Z g) 0 := by
      have hZ_d : HasDerivAt (fun t : ℝ ↦ Z (γ t))
          (∑ s : S, w s * Real.exp (b s + ∑ p : α, g p * c p s) * c i s) 0 := by
        refine HasDerivAt.fun_sum fun s _ ↦ ?_
        have hexp : HasDerivAt (fun t : ℝ ↦ b s + ∑ p : α, γ t p * c p s) (c i s) 0 := by
          have hs : HasDerivAt (fun t : ℝ ↦ ∑ p : α, γ t p * c p s)
              (∑ p : α, v p * c p s) 0 :=
            HasDerivAt.fun_sum fun p _ ↦ by
              have hp : HasDerivAt (fun t : ℝ ↦ γ t p) (v p) 0 :=
                (((hasDerivAt_id (0 : ℝ)).mul_const (v p)).const_add (g p)).congr_deriv
                  (by simp)
              exact hp.mul_const (c p s)
          have hvsum : ∑ p : α, v p * c p s = c i s := by simp [v, Pi.single_apply]
          rw [hvsum] at hs
          exact hs.const_add (b s)
        simpa [γ, hγ0, mul_assoc] using hexp.exp.const_mul (w s)
      simpa [hγ0] using hZ_d.log (hγ0.symm ▸ (hZ_pos g).ne')
    exact hL.unique hR
  have hderiv_bound (g : α → ℝ) (i : α) :
      |fderiv ℝ Φ g (Pi.single i 1)| ≤ ‖c i‖ := by
    rw [hderiv_eq, abs_div, abs_of_pos (hZ_pos g), div_le_iff₀ (hZ_pos g)]
    calc |∑ s : S, w s * Real.exp (b s + ∑ p : α, g p * c p s) * c i s|
        ≤ ∑ s : S, |w s * Real.exp (b s + ∑ p : α, g p * c p s) * c i s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : S, w s * Real.exp (b s + ∑ p : α, g p * c p s) * |c i s| :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [abs_mul, abs_mul, abs_of_nonneg (hw0 s), abs_of_pos (Real.exp_pos _)]
      _ ≤ ∑ s : S, w s * Real.exp (b s + ∑ p : α, g p * c p s) * ‖c i‖ :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
            ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (c i) s)
            (mul_nonneg (hw0 s) (Real.exp_pos _).le)
      _ = ‖c i‖ * Z g := by rw [← Finset.sum_mul, mul_comm]
  have hpoinc := (variance_le_sum_integral_fderiv_sq_pi_of_lip (B := C₀)
    hΦ_cd hgrowth fun g i ↦ (hderiv_bound g i).trans (hC₀_ge i)).2
  refine hpoinc.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hpt : ∀ g : α → ℝ, fderiv ℝ Φ g (Pi.single i 1) ^ 2 ≤ ‖c i‖ ^ 2 :=
    fun g ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hderiv_bound g i) 2
  have hm_sq : Continuous (fun g ↦ fderiv ℝ Φ g (Pi.single i 1) ^ 2) :=
    ((hΦ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
  have hint : Integrable (fun g ↦ fderiv ℝ Φ g (Pi.single i 1) ^ 2) μ :=
    Integrable.of_bound hm_sq.aestronglyMeasurable (‖c i‖ ^ 2) (ae_of_all _ fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt g)
  exact (integral_mono hint (integrable_const _) hpt).trans_eq (by
    rw [integral_const, probReal_univ, one_smul])

end WeightedLogPartitionPoincare

section PSpinExtModelDefs

/-- Sum of squared canonical coefficients `coeffK` across `IdxK M K`. -/
lemma sum_sq_coeffK_eq' (M K : ℕ) (β : ℕ → ℝ) (σ : Fin M → Bool) :
    (∑ p : IdxK M K, (coeffK M K β σ p) ^ 2) = (M : ℝ) * pSpinCovSeries (βTrunc K β) 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Nat.cast_zero, zero_mul]
    exact Fintype.sum_eq_zero _ fun p ↦ Fin.elim0 (p.2 ⟨0, Nat.zero_lt_succ _⟩)
  · have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hsq : ∀ p : IdxK M K, (coeffK M K β σ p) ^ 2 =
        (β (p.1.1 + 2)) ^ 2 / (M : ℝ) ^ (p.1.1 + 1) := fun p ↦ by
      have hprod_sq : (∏ r : Fin (p.1.1 + 2), isingSpin (σ (p.2 r))) ^ 2 = 1 := by
        rw [← Finset.prod_pow]; simp
      have hrpow : ((M : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 = (M : ℝ) ^ (p.1.1 + 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg M), Nat.cast_ofNat,
          div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
      rw [coeffK_def, mul_pow, div_pow, hrpow, hprod_sq, mul_one]
    simp_rw [Fintype.sum_sigma, hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    have hterm : ∀ k : Fin K,
        (M : ℝ) ^ (k.1 + 2) * ((β (k.1 + 2)) ^ 2 / (M : ℝ) ^ (k.1 + 1)) =
          (M : ℝ) * (β (k.1 + 2)) ^ 2 := fun k ↦ by
      rw [pow_succ']
      field_simp [pow_ne_zero _ hM0]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (β (k + 2)) ^ 2) K]
    congr 1
    rw [pSpinCovSeries_one]
    have hzero : ∀ k ∉ Finset.range K, (βTrunc K β (k + 2)) ^ 2 = 0 := fun k hk ↦ by
      have hk' : ¬ k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
      simp [βTrunc_def, hk']
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans (tsum_eq_sum hzero).symm
    have hk' : k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
    simp [βTrunc_def, hk']

/-- Generalized `(N + m)`-spin truncated mixed $p$-spin partition function coupled to
perturbation `z` and an auxiliary finite probability space `(A, w, F₀)`. -/
noncomputable def pspinExtPartition (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (s : ℝ) (u : Fin N → ℝ) (x : IdxK (N + m) K → ℝ)
    (z : PertSpinIdx N N → ℝ) : ℝ :=
  ∑ σ : Fin (N + m) → Bool, ∑ a : A,
    w a * Real.exp (canonHamiltonianK β_eff σ x + F₀ σ a +
      pertHamiltonian s u z (pertExtSpinRestr σ))

lemma pspinExtPartition_def (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (s : ℝ) (u : Fin N → ℝ) (x : IdxK (N + m) K → ℝ) (z : PertSpinIdx N N → ℝ) :
    pspinExtPartition N m K β_eff w F₀ s u x z =
      ∑ σ : Fin (N + m) → Bool, ∑ a : A,
        w a * Real.exp (canonHamiltonianK β_eff σ x + F₀ σ a +
          pertHamiltonian s u z (pertExtSpinRestr σ)) := rfl

lemma pspinExtPartition_pos (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (s : ℝ) (u : Fin N → ℝ) (x : IdxK (N + m) K → ℝ) (z : PertSpinIdx N N → ℝ) :
    0 < pspinExtPartition N m K β_eff w F₀ s u x z := by
  have hex : ∃ a₀ : A, 0 < w a₀ := by
    by_contra hno
    push Not at hno
    have hzero : ∑ a : A, w a = 0 := Finset.sum_eq_zero fun a _ ↦ le_antisymm (hno a) (hw0 a)
    linarith
  obtain ⟨a₀, ha₀⟩ := hex
  let σ₀ : Fin (N + m) → Bool := fun _ ↦ true
  refine lt_of_lt_of_le (mul_pos ha₀ (Real.exp_pos
    (canonHamiltonianK β_eff σ₀ x + F₀ σ₀ a₀ +
      pertHamiltonian s u z (pertExtSpinRestr σ₀)))) ?_
  refine le_trans ?_ (Finset.single_le_sum (fun σ _ ↦ Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hw0 a) (Real.exp_pos _).le) (Finset.mem_univ σ₀))
  exact Finset.single_le_sum
    (f := fun a : A ↦ w a * Real.exp (canonHamiltonianK β_eff σ₀ x + F₀ σ₀ a +
      pertHamiltonian s u z (pertExtSpinRestr σ₀)))
    (fun a _ ↦ mul_nonneg (hw0 a) (Real.exp_pos _).le)
    (Finset.mem_univ a₀)

/-- Marginal spin Gibbs weight on `Fin (N + m) → Bool` in the generalized extended mixed
$p$-spin model. -/
noncomputable def pspinExtWeight {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (s : ℝ) (u : Fin N → ℝ) (x : IdxK (N + m) K → ℝ) (z : PertSpinIdx N N → ℝ)
    (σ : Fin (N + m) → Bool) : ℝ :=
  (∑ a : A, w a * Real.exp (canonHamiltonianK β_eff σ x + F₀ σ a +
    pertHamiltonian s u z (pertExtSpinRestr σ))) /
    pspinExtPartition N m K β_eff w F₀ s u x z

lemma pspinExtWeight_def {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (s : ℝ) (u : Fin N → ℝ) (x : IdxK (N + m) K → ℝ) (z : PertSpinIdx N N → ℝ)
    (σ : Fin (N + m) → Bool) :
    pspinExtWeight β_eff w F₀ s u x z σ =
      (∑ a : A, w a * Real.exp (canonHamiltonianK β_eff σ x + F₀ σ a +
        pertHamiltonian s u z (pertExtSpinRestr σ))) /
        pspinExtPartition N m K β_eff w F₀ s u x z := rfl

lemma pspinExtWeight_nonneg {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (s : ℝ) (u : Fin N → ℝ) (x : IdxK (N + m) K → ℝ) (z : PertSpinIdx N N → ℝ)
    (σ : Fin (N + m) → Bool) :
    0 ≤ pspinExtWeight β_eff w F₀ s u x z σ :=
  div_nonneg (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw0 a) (Real.exp_pos _).le)
    (pspinExtPartition_pos N m K β_eff w hw0 hw1 F₀ s u x z).le

@[simp] lemma sum_pspinExtWeight {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (s : ℝ) (u : Fin N → ℝ) (x : IdxK (N + m) K → ℝ) (z : PertSpinIdx N N → ℝ) :
    ∑ σ : Fin (N + m) → Bool, pspinExtWeight β_eff w F₀ s u x z σ = 1 := by
  simp only [pspinExtWeight, ← Finset.sum_div, ← pspinExtPartition_def]
  exact div_self (pspinExtPartition_pos N m K β_eff w hw0 hw1 F₀ s u x z).ne'

/-- Joint product Gaussian disorder measure `(x, z)` for the `(N + m)`-spin generalized extended
mixed $p$-spin model. -/
noncomputable def pspinExtXZMeasure (N m K : ℕ) :
    Measure ((IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :=
  (canonMeasureK (N + m) K).prod (pertCouplingMeasure N N)

lemma pspinExtXZMeasure_def (N m K : ℕ) :
    pspinExtXZMeasure N m K = (canonMeasureK (N + m) K).prod (pertCouplingMeasure N N) := rfl

instance instIsProbabilityMeasurePspinExtXZMeasure (N m K : ℕ) :
    IsProbabilityMeasure (pspinExtXZMeasure N m K) := by
  rw [pspinExtXZMeasure_def]; infer_instance

private lemma sum_smul_dirac_apply_pspin {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (w : ι → ℝ≥0) (x : ι → α) {t : Set α} (ht : MeasurableSet t) :
    (∑ i ∈ s, w i • Measure.dirac (x i)) t =
      ∑ i ∈ s, (w i : ℝ≥0∞) * Set.indicator t (fun _ ↦ (1 : ℝ≥0∞)) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply,
      Measure.coe_nnreal_smul_apply, Measure.dirac_apply' _ ht, ih]
    rfl

private lemma sum_ofReal_smul_dirac_apply_pspin {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (w : ι → ℝ) (x : ι → α) {t : Set α} (ht : MeasurableSet t) :
    (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) t =
      ∑ i ∈ s, ENNReal.ofReal (w i) * Set.indicator t (fun _ ↦ (1 : ℝ≥0∞)) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ ht, ih]
    rfl

/-- Quenched Gibbs probability measure on the closed unit ball of `EuclideanSpace ℝ (Fin N)` for
the `(N + m)`-spin generalized extended mixed $p$-spin model. -/
noncomputable def pspinExtGibbsMeasure (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (s : ℝ) (u : Fin N → ℝ) (x : IdxK (N + m) K → ℝ) (z : PertSpinIdx N N → ℝ) :
    ProbabilityMeasure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :=
  ⟨∑ σ : Fin (N + m) → Bool,
      (pspinExtWeight β_eff w F₀ s u x z σ).toNNReal •
        Measure.dirac (pertSpinBallVec N (pertExtSpinRestr σ)),
    TauCeti.isProbabilityMeasure_sum_smul_dirac (by
      rw [← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_one]
      simp only [Real.coe_toNNReal _ (pspinExtWeight_nonneg β_eff w hw0 hw1 F₀ s u x z _)]
      exact sum_pspinExtWeight β_eff w hw0 hw1 F₀ s u x z)
      (fun σ ↦ pertSpinBallVec N (pertExtSpinRestr σ))⟩

lemma pspinExtGibbsMeasure_toMeasure_eq (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (s : ℝ) (u : Fin N → ℝ) (x : IdxK (N + m) K → ℝ) (z : PertSpinIdx N N → ℝ) :
    (pspinExtGibbsMeasure N m K β_eff w hw0 hw1 F₀ s u x z :
        Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) =
      ∑ σ : Fin (N + m) → Bool,
        ENNReal.ofReal (pspinExtWeight β_eff w F₀ s u x z σ) •
          Measure.dirac (pertSpinBallVec N (pertExtSpinRestr σ)) := by
  refine Measure.ext fun t ht ↦ ?_
  change (∑ σ : Fin (N + m) → Bool,
      (pspinExtWeight β_eff w F₀ s u x z σ).toNNReal •
        Measure.dirac (pertSpinBallVec N (pertExtSpinRestr σ))) t = _
  rw [sum_smul_dirac_apply_pspin _ _ _ ht, sum_ofReal_smul_dirac_apply_pspin _ _ _ ht]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (pspinExtWeight_nonneg β_eff w hw0 hw1 F₀ s u x z _)]

lemma continuous_pspinExtWeight_xz (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (s : ℝ) (u : Fin N → ℝ)
    (σ : Fin (N + m) → Bool) :
    Continuous (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
      pspinExtWeight β_eff w F₀ s u q.1 q.2 σ) := by
  have hnum (τ : Fin (N + m) → Bool) :
      Continuous (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ a : A, w a * Real.exp (canonHamiltonianK β_eff τ q.1 + F₀ τ a +
          pertHamiltonian s u q.2 (pertExtSpinRestr τ))) := by
    refine continuous_finsetSum Finset.univ fun a _ ↦
      continuous_const.mul (Real.continuous_exp.comp ?_)
    have h1 : Continuous (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        canonHamiltonianK β_eff τ q.1) := by
      simp_rw [canonHamiltonianK_def]
      exact continuous_finsetSum Finset.univ fun p _ ↦
        continuous_const.mul ((continuous_apply p).comp continuous_fst)
    have h2 : Continuous (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        pertHamiltonian s u q.2 (pertExtSpinRestr τ)) := by
      simp_rw [pertHamiltonian_def]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
        continuous_const.mul ((continuous_pertTermField p (pertExtSpinRestr τ)).comp
          continuous_snd))
    exact (h1.add continuous_const).add h2
  refine (hnum σ).div (continuous_finsetSum Finset.univ fun τ _ ↦ hnum τ) fun q ↦ ?_
  exact (pspinExtPartition_pos N m K β_eff w hw0 hw1 F₀ s u q.1 q.2).ne'

lemma measurable_pspinExtGibbsMeasureAt (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (s : ℝ) (u : Fin N → ℝ) :
    Measurable (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
      pspinExtGibbsMeasure N m K β_eff w hw0 hw1 F₀ s u q.1 q.2) := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_)
  have heq : (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
      (pspinExtGibbsMeasure N m K β_eff w hw0 hw1 F₀ s u q.1 q.2 :
        Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) t) =
      fun q ↦ ∑ σ : Fin (N + m) → Bool,
        ENNReal.ofReal (pspinExtWeight β_eff w F₀ s u q.1 q.2 σ) *
          Set.indicator t (fun _ ↦ (1 : ℝ≥0∞))
            (pertSpinBallVec N (pertExtSpinRestr σ)) := by
    ext q
    rw [pspinExtGibbsMeasure_toMeasure_eq, sum_ofReal_smul_dirac_apply_pspin _ _ _ ht]
  change Measurable fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
    (pspinExtGibbsMeasure N m K β_eff w hw0 hw1 F₀ s u q.1 q.2 :
      Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) t
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
  exact (ENNReal.measurable_ofReal.comp
    (continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ s u σ).measurable).mul
    measurable_const

/-- `(x, z)`-averaged Gibbs replica overlap law of the `(N + m)`-spin generalized extended
mixed $p$-spin model at fixed parameter vector `u : Fin N → ℝ`. -/
noncomputable def pspinExtOverlapLawAt (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) :
    ProbabilityMeasure OverlapArray :=
  gibbsOverlapLaw (pspinExtXZMeasure N m K)
    (fun q ↦ pspinExtGibbsMeasure N m K β_eff w hw0 hw1 F₀ (pertScale N) u q.1 q.2)
    (measurable_pspinExtGibbsMeasureAt N m K β_eff w hw0 hw1 F₀ (pertScale N) u)

theorem isReplicaOverlapLaw_pspinExtOverlapLawAt (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) :
    IsReplicaOverlapLaw (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) :=
  isReplicaOverlapLaw_gibbsOverlapLaw _ _ _

theorem pspinExtOverlapLawAt_unitPsdOverlapCone_eq_one {N : ℕ} (hN : 1 ≤ N) (m K : ℕ)
    (β_eff : ℕ → ℝ) {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) :
    (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u : Measure OverlapArray)
      unitPsdOverlapCone = 1 := by
  refine gibbsOverlapLaw_unitPsdOverlapCone_eq_one _ _ _ (.of_forall fun q ↦ ?_)
  rw [pspinExtGibbsMeasure_toMeasure_eq]
  let S : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    {v | ‖(v : EuclideanSpace ℝ (Fin N))‖ = 1}
  have hS_meas : MeasurableSet S :=
    (isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const).measurableSet
  change (∑ σ : Fin (N + m) → Bool,
      ENNReal.ofReal (pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) •
        Measure.dirac (pertSpinBallVec N (pertExtSpinRestr σ))) S = 1
  rw [sum_ofReal_smul_dirac_apply_pspin _ _ _ hS_meas]
  have hdirac (σ : Fin (N + m) → Bool) :
      ENNReal.ofReal (pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) *
          Set.indicator S (fun _ ↦ (1 : ℝ≥0∞)) (pertSpinBallVec N (pertExtSpinRestr σ)) =
        ENNReal.ofReal (pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) := by
    rw [Set.indicator_of_mem (pertSpinBallVec_norm hN (pertExtSpinRestr σ)), mul_one]
  simp_rw [hdirac]
  have hsum_nn : ∑ σ : Fin (N + m) → Bool,
      ENNReal.ofReal (pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) =
      ENNReal.ofReal (∑ σ : Fin (N + m) → Bool,
        pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun σ _ ↦
      pspinExtWeight_nonneg β_eff w hw0 hw1 F₀ (pertScale N) u q.1 q.2 σ]
  rw [hsum_nn, sum_pspinExtWeight β_eff w hw0 hw1 F₀ (pertScale N) u q.1 q.2, ENNReal.ofReal_one]

end PSpinExtModelDefs

section PSpinExtOverlapEvaluation

private lemma integral_pi_fin_sum_dirac_pspin {E S : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Fintype S]
    {μ : Measure E} [IsProbabilityMeasure μ] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (e : S → E)
    (hμ : μ = ∑ s : S, ENNReal.ofReal (w s) • Measure.dirac (e s)) :
    ∀ (r : ℕ) (Ψ : (Fin r → E) → ℝ),
      Measurable Ψ → (∃ M : ℝ, ∀ x, |Ψ x| ≤ M) →
      ∫ x : Fin r → E, Ψ x ∂(Measure.pi fun _ : Fin r ↦ μ) =
        ∑ τ : Fin r → S, (∏ i : Fin r, w (τ i)) * Ψ (fun i ↦ e (τ i))
  | 0, Ψ, _, _ => by
    have huniq : Unique (Fin 0 → S) := Pi.uniqueOfIsEmpty _
    have huniv : (Finset.univ : Finset (Fin 0 → S)) = {default} := Finset.univ_unique
    have hconst : ∀ x : Fin 0 → E, Ψ x = Ψ default := fun x ↦ by
      congr 1; exact Subsingleton.elim x default
    simp_rw [hconst]
    rw [integral_const, Measure.real_def, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one,
      one_smul, huniv, Finset.sum_singleton, Fin.prod_univ_zero, one_mul]
  | r + 1, Ψ, hΨm, ⟨M, hΨM⟩ => by
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ μ) 0).symm
    rw [← hmp.integral_comp']
    have hprod_eq : (∫ p : E × (Fin r → E),
        Ψ (Fin.cons p.1 p.2) ∂(μ.prod (Measure.pi fun _ : Fin r ↦ μ))) =
        ∫ x₀ : E, (∫ x' : Fin r → E,
          Ψ (Fin.cons x₀ x') ∂(Measure.pi fun _ : Fin r ↦ μ)) ∂μ := by
      have hcons_m : Measurable (fun p : E × (Fin r → E) ↦ Ψ (Fin.cons p.1 p.2)) :=
        hΨm.comp (Measurable.of_eval fun i ↦
          Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i)
      have hint_prod : Integrable (fun p : E × (Fin r → E) ↦ Ψ (Fin.cons p.1 p.2))
          (μ.prod (Measure.pi fun _ : Fin r ↦ μ)) :=
        Integrable.of_bound hcons_m.aestronglyMeasurable M
          (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hΨM _)
      exact integral_prod _ hint_prod
    have hcons_meas (x₀ : E) : Measurable (fun x' : Fin r → E ↦ Ψ (Fin.cons x₀ x')) :=
      hΨm.comp (Measurable.of_eval fun i ↦
        Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) i)
    have hih (x₀ : E) :
        (∫ x' : Fin r → E, Ψ (Fin.cons x₀ x') ∂(Measure.pi fun _ : Fin r ↦ μ)) =
          ∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons x₀ (fun i ↦ e (τ' i))) :=
      integral_pi_fin_sum_dirac_pspin hw e hμ r _ (hcons_meas x₀) ⟨M, fun x' ↦ hΨM _⟩
    have hstep1 :
        (∫ x₀ : E, (∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons x₀ (fun i ↦ e (τ' i)))) ∂μ) =
          ∑ s₀ : S, w s₀ * ∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons (e s₀) (fun i ↦ e (τ' i))) := by
      rw [hμ, ← Measure.sum_fintype, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top),
        tsum_fintype]
      refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hw s₀)]
    calc ∫ p : E × (Fin r → E), Ψ ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ E) 0).symm p)
          ∂(μ.prod (Measure.pi fun _ : Fin r ↦ μ))
        = ∫ p : E × (Fin r → E), Ψ (Fin.cons p.1 p.2)
            ∂(μ.prod (Measure.pi fun _ : Fin r ↦ μ)) := by
          refine integral_congr_ae (.of_forall fun p ↦ congrArg Ψ ?_)
          ext i
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      _ = ∫ x₀ : E, (∫ x' : Fin r → E, Ψ (Fin.cons x₀ x')
            ∂(Measure.pi fun _ : Fin r ↦ μ)) ∂μ := hprod_eq
      _ = ∫ x₀ : E, (∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons x₀ (fun i ↦ e (τ' i)))) ∂μ := by
          refine integral_congr_ae (.of_forall fun x₀ ↦ hih x₀)
      _ = ∑ s₀ : S, w s₀ * ∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons (e s₀) (fun i ↦ e (τ' i))) := hstep1
      _ = ∑ τ : Fin (r + 1) → S,
            (∏ i : Fin (r + 1), w (τ i)) * Ψ (fun i ↦ e (τ i)) := by
          let eqv : (Fin (r + 1) → S) ≃ (S × (Fin r → S)) :=
            ⟨fun τ ↦ (τ 0, Fin.tail τ), fun p ↦ Fin.cons p.1 p.2,
              fun τ ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i,
              fun p ↦ by ext <;> simp⟩
          symm
          rw [Fintype.sum_equiv eqv _ (fun p : S × (Fin r → S) ↦
            (w p.1 * ∏ i : Fin r, w (p.2 i)) * Ψ (Fin.cons (e p.1) (fun i ↦ e (p.2 i))))
            (fun τ ↦ ?_), Fintype.sum_prod_type]
          · refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ' _ ↦ by rw [mul_assoc]
          · rw [Fin.prod_univ_succ]
            congr 2
            ext i
            refine Fin.cases rfl (fun _ ↦ rfl) i

lemma integral_pspinExtOverlapLawAt_principal {N : ℕ} (hN : 1 ≤ N) (m K : ℕ)
    (β_eff : ℕ → ℝ) {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (u : Fin N → ℝ) (r : ℕ) {Φ : (Fin r × Fin r → Set.Icc (-1 : ℝ) 1) → ℝ}
    (hΦm : Measurable Φ) (hΦb : ∃ M : ℝ, ∀ B, |Φ B| ≤ M) :
    (∫ Q, Φ (overlapPrincipal r Q)
        ∂(pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u : Measure OverlapArray)) =
      ∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
        ∑ τ : Fin r → (Fin (N + m) → Bool),
          (∏ i : Fin r, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            Φ (fun p ↦ ⟨siteOverlap Finset.univ
                (isingSpin ∘ pertExtSpinRestr (τ p.1))
                (isingSpin ∘ pertExtSpinRestr (τ p.2)),
              siteOverlap_ising_mem_Icc _ _⟩)
        ∂pspinExtXZMeasure N m K := by
  obtain ⟨M, hM⟩ := hΦb
  let H := EuclideanSpace ℝ (Fin N)
  let X := Metric.closedBall (0 : H) 1
  let G : ((IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) → ProbabilityMeasure X :=
    fun q ↦ pspinExtGibbsMeasure N m K β_eff w hw0 hw1 F₀ (pertScale N) u q.1 q.2
  have hG : Measurable G :=
    measurable_pspinExtGibbsMeasureAt N m K β_eff w hw0 hw1 F₀ (pertScale N) u
  let Ψ' : (Fin r → X) → ℝ := fun v ↦
    Φ (fun p ↦ ⟨⟪(v p.1 : H), (v p.2 : H)⟫_ℝ, by
      have hu : ‖(v p.1 : H)‖ ≤ 1 := mem_closedBall_zero_iff.mp (v p.1).2
      have hw' : ‖(v p.2 : H)‖ ≤ 1 := mem_closedBall_zero_iff.mp (v p.2).2
      exact abs_le.mp ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hw' (norm_nonneg _)).trans (by linarith)))⟩)
  have hΨ'c : Continuous (fun v : Fin r → X ↦
      (fun p : Fin r × Fin r ↦ (⟨⟪(v p.1 : H), (v p.2 : H)⟫_ℝ, by
        have hu : ‖(v p.1 : H)‖ ≤ 1 := mem_closedBall_zero_iff.mp (v p.1).2
        have hw' : ‖(v p.2 : H)‖ ≤ 1 := mem_closedBall_zero_iff.mp (v p.2).2
        exact abs_le.mp ((abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hw' (norm_nonneg _)).trans (by linarith)))⟩ :
        Set.Icc (-1 : ℝ) 1))) :=
    continuous_pi fun p ↦ Continuous.subtype_mk
      (Continuous.inner (continuous_subtype_val.comp (continuous_apply p.1))
        (continuous_subtype_val.comp (continuous_apply p.2))) _
  have hΨ'm : Measurable Ψ' := hΦm.comp hΨ'c.measurable
  let prefixProj : (ℕ → X) → (Fin r → X) := fun v i ↦ v i.1
  have hprojm : Measurable prefixProj :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hmap_eq :
      (∫ Q, Φ (overlapPrincipal r Q)
          ∂(pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u : Measure OverlapArray)) =
        ∫ v : ℕ → X, Ψ' (prefixProj v)
          ∂(gibbsReplicaInfiniteLaw (pspinExtXZMeasure N m K) G hG : Measure (ℕ → X)) := by
    rw [pspinExtOverlapLawAt, gibbsOverlapLaw_toMeasure]
    have hmeas_int : AEStronglyMeasurable (fun Q : OverlapArray ↦ Φ (overlapPrincipal r Q))
        (Measure.map hilbertOverlapMap
          (gibbsReplicaInfiniteLaw (pspinExtXZMeasure N m K) G hG : Measure (ℕ → X))) :=
      (hΦm.comp (measurable_overlapPrincipal r)).aestronglyMeasurable
    rw [integral_map measurable_hilbertOverlapMap.aemeasurable hmeas_int]
    refine integral_congr_ae (.of_forall fun v ↦ congrArg Φ ?_)
    ext p
    simp [overlapPrincipal_apply, hilbertOverlapMap_coe_apply, prefixProj]
  have hint_inf : Integrable (fun v : ℕ → X ↦ Ψ' (prefixProj v))
      ((pspinExtXZMeasure N m K).bind fun q ↦
        Measure.infinitePi fun _ : ℕ ↦ (G q : Measure X)) := by
    rw [← gibbsReplicaInfiniteLaw_def (pspinExtXZMeasure N m K) G hG]
    exact Integrable.of_bound (hΨ'm.comp hprojm).aestronglyMeasurable M
      (.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM _)
  have hbind := Measure.integral_bind
    (μ := pspinExtXZMeasure N m K)
    (K := fun q ↦ Measure.infinitePi fun _ : ℕ ↦ (G q : Measure X))
    (f := fun v : ℕ → X ↦ Ψ' (prefixProj v))
    (TauCeti.MeasureTheory.measurable_infinitePi_const.comp hG).aemeasurable hint_inf
  rw [hmap_eq, gibbsReplicaInfiniteLaw_def, hbind]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  dsimp only
  have hmap_inf :
      (∫ v : ℕ → X, Ψ' (prefixProj v)
          ∂(Measure.infinitePi fun _ : ℕ ↦ (G q : Measure X))) =
        ∫ x : Fin r → X, Ψ' x ∂(Measure.pi fun _ : Fin r ↦ (G q : Measure X)) := by
    rw [← integral_map hprojm.aemeasurable hΨ'm.aestronglyMeasurable,
      TauCeti.MeasureTheory.map_prefixProj_infinitePi_const (G q) r]
  rw [hmap_inf, integral_pi_fin_sum_dirac_pspin
    (fun σ ↦ pspinExtWeight_nonneg β_eff w hw0 hw1 F₀ (pertScale N) u q.1 q.2 σ)
    (fun σ ↦ pertSpinBallVec N (pertExtSpinRestr σ))
    (pspinExtGibbsMeasure_toMeasure_eq N m K β_eff w hw0 hw1 F₀ (pertScale N) u q.1 q.2)
    r Ψ' hΨ'm ⟨M, fun _ ↦ hM _⟩]
  simp only [Ψ', inner_pertSpinBallVec hN]

private noncomputable def pspinExtCoordProdIntegrand {N m K k : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (idx : Fin k → ℕ × ℕ) (r : ℕ)
    (hlt1 : ∀ j, (idx j).1 < r) (hlt2 : ∀ j, (idx j).2 < r)
    (u : Fin N → ℝ) (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) : ℝ :=
  ∑ τ : Fin r → (Fin (N + m) → Bool),
    (∏ i : Fin r, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
      ∏ j : Fin k, siteOverlap Finset.univ
        (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).1, hlt1 j⟩))
        (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).2, hlt2 j⟩))

private lemma continuous_pspinExtCoordProdIntegrand_u {N m K k : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (idx : Fin k → ℕ × ℕ) (r : ℕ)
    (hlt1 : ∀ j, (idx j).1 < r) (hlt2 : ∀ j, (idx j).2 < r)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
    Continuous (fun u : Fin N → ℝ ↦
      pspinExtCoordProdIntegrand β_eff w F₀ idx r hlt1 hlt2 u q) := by
  have hwt (σ : Fin (N + m) → Bool) : Continuous (fun u : Fin N → ℝ ↦
      pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) := by
    have hnum (τ : Fin (N + m) → Bool) : Continuous (fun u : Fin N → ℝ ↦
        ∑ a : A, w a * Real.exp (canonHamiltonianK β_eff τ q.1 + F₀ τ a +
          pertHamiltonian (pertScale N) u q.2 (pertExtSpinRestr τ))) := by
      refine continuous_finsetSum Finset.univ fun a _ ↦
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.add ?_))
      simp_rw [pertHamiltonian_def]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
        (continuous_const.mul (continuous_apply p)).mul continuous_const)
    refine (hnum σ).div (continuous_finsetSum Finset.univ fun τ _ ↦ hnum τ) fun u ↦ ?_
    exact (pspinExtPartition_pos N m K β_eff w hw0 hw1 F₀ (pertScale N) u q.1 q.2).ne'
  have hterm (τ : Fin r → (Fin (N + m) → Bool)) : Continuous (fun u : Fin N → ℝ ↦
      (∏ i : Fin r, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
        ∏ j : Fin k, siteOverlap Finset.univ
          (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).1, hlt1 j⟩))
          (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).2, hlt2 j⟩))) :=
    (continuous_finsetProd Finset.univ fun i _ ↦ hwt (τ i)).mul continuous_const
  unfold pspinExtCoordProdIntegrand
  exact continuous_finsetSum Finset.univ fun τ _ ↦ hterm τ

private lemma continuous_pspinExtCoordProdIntegrand_q {N m K k : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (idx : Fin k → ℕ × ℕ) (r : ℕ)
    (hlt1 : ∀ j, (idx j).1 < r) (hlt2 : ∀ j, (idx j).2 < r)
    (u : Fin N → ℝ) :
    Continuous (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
      pspinExtCoordProdIntegrand β_eff w F₀ idx r hlt1 hlt2 u q) := by
  have hterm (τ : Fin r → (Fin (N + m) → Bool)) :
      Continuous (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        (∏ i : Fin r, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
          ∏ j : Fin k, siteOverlap Finset.univ
            (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).1, hlt1 j⟩))
            (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).2, hlt2 j⟩))) :=
    (continuous_finsetProd Finset.univ fun i _ ↦
      continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ (pertScale N) u (τ i)).mul
      continuous_const
  unfold pspinExtCoordProdIntegrand
  exact continuous_finsetSum Finset.univ fun τ _ ↦ hterm τ

private lemma norm_pspinExtCoordProdIntegrand_le_one {N m K k : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (idx : Fin k → ℕ × ℕ) (r : ℕ)
    (hlt1 : ∀ j, (idx j).1 < r) (hlt2 : ∀ j, (idx j).2 < r)
    (u : Fin N → ℝ) (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
    ‖pspinExtCoordProdIntegrand β_eff w F₀ idx r hlt1 hlt2 u q‖ ≤ 1 := by
  unfold pspinExtCoordProdIntegrand
  rw [Real.norm_eq_abs]
  have hprod_le (τ : Fin r → (Fin (N + m) → Bool)) :
      |∏ j : Fin k, siteOverlap Finset.univ
          (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).1, hlt1 j⟩))
          (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).2, hlt2 j⟩))| ≤ 1 := by
    rw [abs_prod]
    calc ∏ j : Fin k, |siteOverlap Finset.univ
            (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).1, hlt1 j⟩))
            (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).2, hlt2 j⟩))|
        ≤ ∏ _j : Fin k, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
            abs_le.mpr (siteOverlap_ising_mem_Icc _ _)
      _ = 1 := by simp
  calc |∑ τ : Fin r → (Fin (N + m) → Bool),
          (∏ i : Fin r, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ∏ j : Fin k, siteOverlap Finset.univ
              (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).1, hlt1 j⟩))
              (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).2, hlt2 j⟩))|
      ≤ ∑ τ : Fin r → (Fin (N + m) → Bool),
          (∏ i : Fin r, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            |∏ j : Fin k, siteOverlap Finset.univ
              (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).1, hlt1 j⟩))
              (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).2, hlt2 j⟩))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun τ _ ↦ by
          rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
            pspinExtWeight_nonneg β_eff w hw0 hw1 F₀ (pertScale N) u q.1 q.2 _)]
    _ ≤ ∑ τ : Fin r → (Fin (N + m) → Bool),
          (∏ i : Fin r, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) :=
        Finset.sum_le_sum fun τ _ ↦ mul_le_of_le_one_right
          (Finset.prod_nonneg fun i _ ↦
            pspinExtWeight_nonneg β_eff w hw0 hw1 F₀ (pertScale N) u q.1 q.2 _) (hprod_le τ)
    _ = 1 := by
        rw [← Fintype.sum_pow (fun σ ↦
          pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) r]
        simp [sum_pspinExtWeight β_eff w hw0 hw1 F₀ (pertScale N) u q.1 q.2]

theorem continuous_pspinExtOverlapLawAt (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) :
    Continuous (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀) := by
  rw [continuous_iff_seqContinuous]
  intro uₙ u₀ hu
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hfun : (fun k ↦ pspinExtOverlapLawAt 0 m K β_eff w hw0 hw1 F₀ (uₙ k)) =
        fun _ ↦ pspinExtOverlapLawAt 0 m K β_eff w hw0 hw1 F₀ u₀ := by
      ext1 k
      congr 1
      exact Subsingleton.elim (uₙ k) u₀
    change Tendsto (fun k ↦ pspinExtOverlapLawAt 0 m K β_eff w hw0 hw1 F₀ (uₙ k)) atTop
      (𝓝 (pspinExtOverlapLawAt 0 m K β_eff w hw0 hw1 F₀ u₀))
    rw [hfun]
    exact tendsto_const_nhds
  · refine ((tfae_tendsto_probabilityMeasure_overlapArray
        (fun k ↦ pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ (uₙ k))
        (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u₀)).out 3 1).mp
      fun k idx ↦ ?_
    let r : ℕ := (Finset.univ.sup fun j : Fin k ↦ max (idx j).1 (idx j).2) + 1
    have hlt1 (j : Fin k) : (idx j).1 < r := Nat.lt_succ_of_le <|
      (le_max_left _ _).trans (Finset.le_sup (f := fun i : Fin k ↦ max (idx i).1 (idx i).2)
        (Finset.mem_univ j))
    have hlt2 (j : Fin k) : (idx j).2 < r := Nat.lt_succ_of_le <|
      (le_max_right _ _).trans (Finset.le_sup (f := fun i : Fin k ↦ max (idx i).1 (idx i).2)
        (Finset.mem_univ j))
    let Φ : (Fin r × Fin r → Set.Icc (-1 : ℝ) 1) → ℝ :=
      fun B ↦ ∏ j : Fin k, (B (⟨(idx j).1, hlt1 j⟩, ⟨(idx j).2, hlt2 j⟩) : ℝ)
    have hΦc : Continuous Φ := continuous_finsetProd Finset.univ fun j _ ↦
      continuous_subtype_val.comp (continuous_apply _)
    have hΦb : ∀ B, |Φ B| ≤ 1 := fun B ↦ by
      rw [abs_prod]
      calc ∏ j : Fin k, |(B (⟨(idx j).1, hlt1 j⟩, ⟨(idx j).2, hlt2 j⟩) : ℝ)|
          ≤ ∏ _j : Fin k, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
              abs_le.mpr (B (⟨(idx j).1, hlt1 j⟩, ⟨(idx j).2, hlt2 j⟩)).2
        _ = 1 := by simp
    have heval (u : Fin N → ℝ) :
        (∫ Q, (∏ j : Fin k, overlapCoord (idx j).1 (idx j).2 Q)
          ∂(pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u : Measure OverlapArray)) =
          ∫ q, pspinExtCoordProdIntegrand β_eff w F₀ idx r hlt1 hlt2 u q
            ∂pspinExtXZMeasure N m K := by
      have hcomp : (fun Q : OverlapArray ↦ ∏ j : Fin k, overlapCoord (idx j).1 (idx j).2 Q) =
          fun Q ↦ Φ (overlapPrincipal r Q) := by
        ext Q
        simp only [Φ, overlapPrincipal_apply, overlapCoord_apply]
      rw [hcomp]
      exact integral_pspinExtOverlapLawAt_principal hN m K β_eff w hw0 hw1 F₀ u r
        hΦc.measurable ⟨1, hΦb⟩
    simp_rw [heval]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun j ↦ (continuous_pspinExtCoordProdIntegrand_q β_eff w hw0 hw1 F₀ idx r hlt1 hlt2
        (uₙ j)).aestronglyMeasurable)
      (integrable_const 1)
      (fun j ↦ .of_forall fun q ↦
        norm_pspinExtCoordProdIntegrand_le_one β_eff w hw0 hw1 F₀ idx r hlt1 hlt2 (uₙ j) q)
      (.of_forall fun q ↦
        ((continuous_pspinExtCoordProdIntegrand_u β_eff w hw0 hw1 F₀ idx r hlt1 hlt2
          q).tendsto u₀).comp hu)

end PSpinExtOverlapEvaluation

section PSpinExtVarianceBound

/-- Uniform Gaussian Poincaré variance bound for `Real.log (pspinExtPartition ...)`,
independent of `A`, `w`, `F₀`, `m ≤ N`, and `β_eff` (when
`pSpinCovSeries (βTrunc K β_eff) 1 ≤ Cβ`). -/
lemma variance_logPspinExtPartition_le {N m K : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    {Cβ : ℝ} {β_eff : ℕ → ℝ} (hβ : pSpinCovSeries (βTrunc K β_eff) 1 ≤ Cβ)
    {A : Type*} [Fintype A] [Nonempty A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (u : Fin N → ℝ) (hu : ∀ r : Fin N, |u r| ≤ 3) :
    let Φ : ((IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) → ℝ :=
      fun q ↦ Real.log (pspinExtPartition N m K β_eff w F₀ (pertScale N) u q.1 q.2)
    MemLp Φ 2 (pspinExtXZMeasure N m K) ∧
      variance Φ (pspinExtXZMeasure N m K) ≤ (2 * Cβ + 3) * (N : ℝ) := by
  classical
  let S := (Fin (N + m) → Bool) × A
  let ι := IdxK (N + m) K ⊕ PertSpinIdx N N
  let wS : S → ℝ := fun sa ↦ w sa.2
  have hwS0 : ∀ sa : S, 0 ≤ wS sa := fun sa ↦ hw0 sa.2
  let wS_norm : S → ℝ := fun sa ↦ wS sa / (Fintype.card (Fin (N + m) → Bool) : ℝ)
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin (N + m) → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hwS_norm0 : ∀ sa : S, 0 ≤ wS_norm sa := fun sa ↦ div_nonneg (hwS0 sa) hcard_pos.le
  have hwS_norm1 : ∑ sa : S, wS_norm sa = 1 := by
    rw [Fintype.sum_prod_type]
    have hsum_a (σ : Fin (N + m) → Bool) :
        ∑ a : A, wS_norm (σ, a) = (Fintype.card (Fin (N + m) → Bool) : ℝ)⁻¹ := by
      simp_rw [wS_norm, wS, div_eq_mul_inv, ← Finset.sum_mul, hw1, one_mul]
    simp_rw [hsum_a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard_pos.ne'
  let b : S → ℝ :=
    fun sa ↦ F₀ sa.1 sa.2 + Real.log (Fintype.card (Fin (N + m) → Bool) : ℝ)
  let c : ι → S → ℝ := Sum.elim
    (fun (p : IdxK (N + m) K) (sa : S) ↦ coeffK (N + m) K β_eff sa.1 p)
    (fun (idx : PertSpinIdx N N) (sa : S) ↦
      pertScale N * pertWeight idx.1.1 * u idx.1 *
        (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
        ∏ j : Fin (idx.1.1 + 1), isingSpin (pertExtSpinRestr sa.1 (idx.2 j)))
  let Φι : (ι → ℝ) → ℝ := fun v ↦
    Real.log (∑ sa : S, wS_norm sa * Real.exp (b sa + ∑ idx : ι, v idx * c idx sa))
  let Φ : ((IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) → ℝ :=
    fun q ↦ Real.log (pspinExtPartition N m K β_eff w F₀ (pertScale N) u q.1 q.2)
  have hmp : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ↦ ℝ)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) (pspinExtXZMeasure N m K) := by
    rw [pspinExtXZMeasure_def, canonMeasureK_def, pertCouplingMeasure_def]
    exact measurePreserving_sumPiEquivProdPi (fun _ : ι ↦ gaussianReal 0 1)
  have hΦ_comp : Φ ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ↦ ℝ) = Φι := by
    ext v
    dsimp only [Function.comp_apply, Φ, Φι]
    rw [pspinExtPartition_def, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hsum_ι : (∑ idx : ι, v idx * c idx (σ, a)) =
        canonHamiltonianK β_eff σ (v ∘ Sum.inl) +
          pertHamiltonian (pertScale N) u (v ∘ Sum.inr) (pertExtSpinRestr σ) := by
      rw [Fintype.sum_sum_type]
      congr 1
      · simp only [canonHamiltonianK_def]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [c, Sum.elim_inl, Function.comp_apply]; ring
      · rw [Fintype.sum_sigma, pertHamiltonian_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [pertTermField_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        dsimp only [c, Sum.elim_inr, Function.comp_apply]; ring
    have hterm_eq :
        wS_norm (σ, a) * Real.exp (b (σ, a) + ∑ idx : ι, v idx * c idx (σ, a)) =
        w a * Real.exp (canonHamiltonianK β_eff σ (v ∘ Sum.inl) + F₀ σ a +
          pertHamiltonian (pertScale N) u (v ∘ Sum.inr) (pertExtSpinRestr σ)) := by
      have harg : b (σ, a) + ∑ idx : ι, v idx * c idx (σ, a) =
          Real.log (Fintype.card (Fin (N + m) → Bool) : ℝ) +
            (canonHamiltonianK β_eff σ (v ∘ Sum.inl) + F₀ σ a +
              pertHamiltonian (pertScale N) u (v ∘ Sum.inr) (pertExtSpinRestr σ)) := by
        rw [hsum_ι]; dsimp only [b]; ring
      rw [harg, Real.exp_add, Real.exp_log hcard_pos]
      dsimp only [wS_norm, wS]
      field_simp [hcard_pos.ne']
    exact hterm_eq.symm
  have hpoinc := variance_logWeightedSumExp_linear_le hwS_norm0 hwS_norm1 b c
  have hΦι_cont : Continuous Φι := by
    refine Continuous.log (continuous_finsetSum Finset.univ fun sa _ ↦
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.add
        (continuous_finsetSum Finset.univ fun idx _ ↦
          (continuous_apply idx).mul continuous_const)))) fun v ↦ ?_
    have hex : ∃ sa₀ : S, 0 < wS_norm sa₀ := by
      by_contra hno; push Not at hno
      have hz : ∑ sa : S, wS_norm sa = 0 :=
        Finset.sum_eq_zero fun sa _ ↦ le_antisymm (hno sa) (hwS_norm0 sa)
      linarith
    obtain ⟨sa₀, hsa₀⟩ := hex
    refine (lt_of_lt_of_le
      (mul_pos hsa₀ (Real.exp_pos (b sa₀ + ∑ idx : ι, v idx * c idx sa₀))) ?_).ne'
    exact Finset.single_le_sum
      (f := fun sa : S ↦ wS_norm sa * Real.exp (b sa + ∑ idx : ι, v idx * c idx sa))
      (fun sa _ ↦ mul_nonneg (hwS_norm0 sa) (Real.exp_pos _).le)
      (Finset.mem_univ sa₀)
  let μι : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hex_pos : ∃ sa₀ : S, 0 < wS_norm sa₀ := by
    by_contra hno; push Not at hno
    have hz : ∑ sa : S, wS_norm sa = 0 :=
      Finset.sum_eq_zero fun sa _ ↦ le_antisymm (hno sa) (hwS_norm0 sa)
    linarith
  obtain ⟨sa₀, hsa₀⟩ := hex_pos
  let C₀ : ℝ := ∑ idx : ι, ‖c idx‖
  have hC₀_ge (idx : ι) : ‖c idx‖ ≤ C₀ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (c j)) (Finset.mem_univ idx)
  have hgrowth (v : ι → ℝ) :
      |Φι v| ≤ |Real.log (wS_norm sa₀)| + ‖b‖ + C₀ * ∑ idx : ι, |v idx| := by
    have hE (sa : S) :
        |b sa + ∑ idx : ι, v idx * c idx sa| ≤ ‖b‖ + C₀ * ∑ idx : ι, |v idx| := by
      have hb : |b sa| ≤ ‖b‖ := (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm b sa
      have hs : |∑ idx : ι, v idx * c idx sa| ≤ C₀ * ∑ idx : ι, |v idx| := by
        calc |∑ idx : ι, v idx * c idx sa|
            ≤ ∑ idx : ι, |v idx * c idx sa| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ idx : ι, |v idx| * |c idx sa| := Finset.sum_congr rfl fun idx _ ↦ abs_mul _ _
          _ ≤ ∑ idx : ι, |v idx| * C₀ := Finset.sum_le_sum fun idx _ ↦
              mul_le_mul_of_nonneg_left
                (((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (c idx) sa).trans (hC₀_ge idx))
                (abs_nonneg _)
          _ = C₀ * ∑ idx : ι, |v idx| := by rw [← Finset.sum_mul, mul_comm]
      exact (abs_add_le _ _).trans (add_le_add hb hs)
    set M : ℝ := ‖b‖ + C₀ * ∑ idx : ι, |v idx|
    set Zι : ℝ := ∑ sa : S, wS_norm sa * Real.exp (b sa + ∑ idx : ι, v idx * c idx sa)
    have hZι_pos : 0 < Zι := lt_of_lt_of_le (mul_pos hsa₀ (Real.exp_pos _))
      (Finset.single_le_sum (fun sa _ ↦ mul_nonneg (hwS_norm0 sa) (Real.exp_pos _).le)
        (Finset.mem_univ sa₀))
    have hlo : wS_norm sa₀ * Real.exp (-M) ≤ Zι :=
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_of_abs_le (hE sa₀))) hsa₀.le).trans
        (Finset.single_le_sum (f := fun sa : S ↦
          wS_norm sa * Real.exp (b sa + ∑ idx : ι, v idx * c idx sa))
          (fun sa _ ↦ mul_nonneg (hwS_norm0 sa) (Real.exp_pos _).le) (Finset.mem_univ sa₀))
    have hhi : Zι ≤ Real.exp M := by
      calc Zι ≤ ∑ sa : S, wS_norm sa * Real.exp M := Finset.sum_le_sum fun sa _ ↦
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans (hE sa)))
              (hwS_norm0 sa)
        _ = Real.exp M := by rw [← Finset.sum_mul, hwS_norm1, one_mul]
    have hlog_lo : Real.log (wS_norm sa₀) - M ≤ Φι v := by
      have h1 := Real.log_le_log (mul_pos hsa₀ (Real.exp_pos (-M))) hlo
      rwa [Real.log_mul hsa₀.ne' (Real.exp_ne_zero _), Real.log_exp, ← sub_eq_add_neg] at h1
    have hlog_hi : Φι v ≤ M := by
      have h1 := Real.log_le_log hZι_pos hhi
      rwa [Real.log_exp] at h1
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (wS_norm sa₀))],
      by linarith [abs_nonneg (Real.log (wS_norm sa₀))]⟩
  have hΦι_mem : MemLp Φι 2 μι := by
    have hz_mem (idx : ι) : MemLp (fun v : ι → ℝ ↦ |v idx|) 2 μι := by
      have hmp_ev := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) idx
      have h2 : MemLp (fun y : ℝ ↦ |y|) 2 (gaussianReal 0 1) :=
        (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).norm
      simpa [Function.comp_def, Real.norm_eq_abs] using h2.comp_measurePreserving hmp_ev
    have hsum_mem : MemLp (fun v : ι → ℝ ↦ ∑ idx : ι, |v idx|) 2 μι := by
      have hs := memLp_finsetSum' (Finset.univ : Finset ι) fun idx _ ↦ hz_mem idx
      rw [show (fun v : ι → ℝ ↦ ∑ idx : ι, |v idx|) =
          ∑ idx : ι, fun v ↦ |v idx| by ext v; simp]
      exact hs
    exact ((memLp_const _).add (hsum_mem.const_mul C₀)).mono hΦι_cont.aestronglyMeasurable
      (.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact (hgrowth v).trans (le_abs_self _))
  have hΦ_eq : Φ = Φι ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ↦ ℝ).symm := by
    ext q; change Φ q = Φι ((MeasurableEquiv.sumPiEquivProdPi fun _ : ι ↦ ℝ).symm q)
    rw [← hΦ_comp]; simp
  have hΦ_mem : MemLp Φ 2 (pspinExtXZMeasure N m K) := by
    rw [hΦ_eq]; exact hΦι_mem.comp_measurePreserving hmp.symm
  have hvar_eq : variance Φ (pspinExtXZMeasure N m K) = variance Φι μι := by
    rw [variance_eq_sub hΦ_mem, variance_eq_sub hΦι_mem]
    simp_rw [Pi.pow_apply]
    have hi1 : ∫ v, Φι v ∂μι = ∫ q, Φ q ∂pspinExtXZMeasure N m K := by
      rw [← hΦ_comp]; exact hmp.integral_comp' Φ
    have hi2 : ∫ v, Φι v ^ 2 ∂μι = ∫ q, Φ q ^ 2 ∂pspinExtXZMeasure N m K := by
      rw [← hΦ_comp]; exact hmp.integral_comp' (fun q ↦ Φ q ^ 2)
    rw [hi1, hi2]
  have hsum_sq_le : ∑ idx : ι, ‖c idx‖ ^ 2 ≤ (2 * Cβ + 3) * (N : ℝ) := by
    rw [Fintype.sum_sum_type]
    have hps_le : ∑ p : IdxK (N + m) K, ‖c (Sum.inl p)‖ ^ 2 ≤ 2 * Cβ * (N : ℝ) := by
      let σ₀ : Fin (N + m) → Bool := fun _ ↦ true
      have hnorm (p : IdxK (N + m) K) :
          ‖c (Sum.inl p)‖ = |coeffK (N + m) K β_eff σ₀ p| := by
        have habs_eq (sa : S) : |c (Sum.inl p) sa| = |coeffK (N + m) K β_eff σ₀ p| := by
          dsimp only [c, Sum.elim_inl]
          rw [coeffK_def, coeffK_def]
          rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
          simp [abs_isingSpin]
        refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun sa ↦
          (habs_eq sa).le) ?_
        obtain ⟨a₀⟩ := ‹Nonempty A›
        have h1 := norm_le_pi_norm (c (Sum.inl p)) (σ₀, a₀)
        rw [Real.norm_eq_abs, habs_eq] at h1
        exact h1
      have hsum_eq : ∑ p : IdxK (N + m) K, ‖c (Sum.inl p)‖ ^ 2 =
          ((N + m : ℕ) : ℝ) * pSpinCovSeries (βTrunc K β_eff) 1 := by
        simp_rw [hnorm, sq_abs]
        exact sum_sq_coeffK_eq' (N + m) K β_eff σ₀
      rw [hsum_eq]
      have hNm : ((N + m : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by norm_cast; omega
      exact (mul_le_mul hNm hβ (pSpinCovSeries_one_nonneg _) (by positivity)).trans_eq (by ring)
    have hpt_le :
        ∑ idx : PertSpinIdx N N, ‖c (Sum.inr idx)‖ ^ 2 ≤ 3 * (N : ℝ) := by
      rw [Fintype.sum_sigma]
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hterm (p : Fin N) (α : Fin (p.1 + 1) → Fin N) :
          ‖c (Sum.inr ⟨p, α⟩)‖ ^ 2 ≤
            pertScale N ^ 2 * pertWeight p.1 ^ 2 * 9 * ((N : ℝ) ^ (p.1 + 1))⁻¹ := by
        have hnorm : ‖c (Sum.inr ⟨p, α⟩)‖ ≤
            pertScale N * pertWeight p.1 * 3 * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ := by
          have hrhs_nn :
              0 ≤ pertScale N * pertWeight p.1 * 3 * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ :=
            mul_nonneg (mul_nonneg (mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.1))
              (by norm_num)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
          refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun sa ↦ ?_
          dsimp only [c, Sum.elim_inr]
          have hprod : |∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr sa.1 (α j))| = 1 := by
            rw [Finset.abs_prod]; simp [abs_isingSpin]
          rw [Real.norm_eq_abs, abs_mul, hprod, mul_one, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (pertScale_nonneg N), abs_of_nonneg (pertWeight_nonneg p.1),
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hu p)
              (mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.1)))
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
        calc ‖c (Sum.inr ⟨p, α⟩)‖ ^ 2
            ≤ (pertScale N * pertWeight p.1 * 3 * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          _ = pertScale N ^ 2 * pertWeight p.1 ^ 2 * 9 * ((N : ℝ) ^ (p.1 + 1))⁻¹ := by
              rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]; ring
      have hp_sum (p : Fin N) :
          ∑ α : Fin (p.1 + 1) → Fin N, ‖c (Sum.inr ⟨p, α⟩)‖ ^ 2 ≤
            9 * pertScale N ^ 2 * pertWeight p.1 ^ 2 := by
        calc ∑ α : Fin (p.1 + 1) → Fin N, ‖c (Sum.inr ⟨p, α⟩)‖ ^ 2
            ≤ ∑ _α : Fin (p.1 + 1) → Fin N,
                pertScale N ^ 2 * pertWeight p.1 ^ 2 * 9 * ((N : ℝ) ^ (p.1 + 1))⁻¹ :=
              Finset.sum_le_sum fun α _ ↦ hterm p α
          _ = (N : ℝ) ^ (p.1 + 1) *
                (pertScale N ^ 2 * pertWeight p.1 ^ 2 * 9 * ((N : ℝ) ^ (p.1 + 1))⁻¹) := by simp
          _ = 9 * pertScale N ^ 2 * pertWeight p.1 ^ 2 := by
              have hpow : (N : ℝ) ^ (p.1 + 1) ≠ 0 := pow_ne_zero _ hNpos.ne'
              field_simp [hpow]
      have hscale : pertScale N ^ 2 ≤ (N : ℝ) := by
        have hs_def : pertScale N = (N : ℝ) ^ ((3 : ℝ) / 8) := rfl
        rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
        norm_num
        have h1N : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
        exact (Real.rpow_le_rpow_of_exponent_le h1N (by norm_num : (3 : ℝ) / 4 ≤ 1)).trans_eq
          (Real.rpow_one _)
      calc ∑ p : Fin N, ∑ α : Fin (p.1 + 1) → Fin N, ‖c (Sum.inr ⟨p, α⟩)‖ ^ 2
          ≤ ∑ p : Fin N, 9 * pertScale N ^ 2 * pertWeight p.1 ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ hp_sum p
        _ = 9 * pertScale N ^ 2 * ∑ p : Fin N, pertWeight p.1 ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ 9 * pertScale N ^ 2 * (1 / 3) :=
            mul_le_mul_of_nonneg_left (sum_pertWeight_sq_le N) (by positivity)
        _ = 3 * pertScale N ^ 2 := by ring
        _ ≤ 3 * (N : ℝ) := by linarith
    linarith
  exact ⟨hΦ_mem, by rw [hvar_eq]; exact hpoinc.trans hsum_sq_le⟩

end PSpinExtVarianceBound

end ProbabilityTheory
