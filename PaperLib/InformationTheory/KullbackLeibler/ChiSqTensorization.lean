module

public import PaperLib.InformationTheory.Renyi.Hellinger
public import PaperLib.InformationTheory.Renyi.Gaussian

import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments

/-!
# Finite-Product Tensorization and Mixture Scaling of Pearson Chi-Squared Divergence

This module establishes multiplicative tensorization of Pearson $\chi^2$-divergence across
arbitrary finite product probability spaces (`MeasureTheory.Measure.pi`), i.i.d. power identities
and exponential upper bounds, exact quadratic scaling under convex mixtures with the reference
measure in the first argument, Cauchy–Schwarz total variation bounds (including the Le Cam
$n$-fold mixture-vs-null bound), and concrete Bernoulli product and mixture witnesses on `Bool`.

## Main declarations

* `InformationTheory.chiSqDiv_pi`, `InformationTheory.chiSqDiv_pi_ne_top_iff`,
  `InformationTheory.toReal_chiSqDiv_pi_add_one`: multiplicative tensorization
  $\chi^2(\bigotimes_i \mu_i \Vert \bigotimes_i \nu_i) + 1 =
  \prod_i (\chi^2(\mu_i \Vert \nu_i) + 1)$ across finite families of probability measures.
* `InformationTheory.chiSqDiv_pi_const`, `InformationTheory.chiSqDiv_pi_const_ne_top`,
  `InformationTheory.toReal_chiSqDiv_pi_const`: $n$-fold i.i.d. product power identity
  $\chi^2(\mu^{\otimes n} \Vert \nu^{\otimes n}) + 1 = (\chi^2(\mu \Vert \nu) + 1)^n$.
* `InformationTheory.toReal_chiSqDiv_pi_const_le_exp_sub_one`,
  `InformationTheory.toReal_chiSqDiv_pi_const_le`: exponential upper bounds
  $\chi^2(\mu^{\otimes n} \Vert \nu^{\otimes n}) \le e^{n \chi^2(\mu \Vert \nu)} - 1 \le
  n\,\chi^2(\mu \Vert \nu)\,e^{n \chi^2(\mu \Vert \nu)}$.
* `InformationTheory.chiSqDiv_mix_left_const_right`: exact quadratic mixture identity
  $\chi^2((1 - \tau)\nu + \tau\mu \Vert \nu) = \tau^2 \chi^2(\mu \Vert \nu)$ for
  $\tau \in [0, 1]$.
* `InformationTheory.tvDist_le_sqrt_chiSqDiv`,
  `InformationTheory.half_toReal_tvDist_le_half_sqrt_chiSqDiv`,
  `InformationTheory.half_tvDist_pi_const_mix_le`: total variation bounds from $\chi^2$-divergence
  and the $n$-fold mixture-vs-null total variation bound.
* `InformationTheory.exists_bool_chiSqDiv_pi_const_two_witness`: explicit non-vacuity witness on
  `Bool` and `Fin 2 → Bool` verifying strict positivity, finiteness, and exact product and
  mixture identities.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Finite-product tensorization of Pearson $\chi^2$-divergence -/

section ProductTensorization

private lemma exp_renyiDiv_two {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    EReal.exp (renyiDiv 2 P Q : EReal) = chiSqDiv P Q + 1 := by
  have h1 : (2 : ℝ≥0∞) ≠ 1 := by norm_num
  have h := exp_mul_renyiDiv (μ := P) (ν := Q) two_ne_zero h1 ENNReal.ofNat_ne_top
  have htr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htr, hellingerIntegral_two_eq_chiSqDiv_add_one] at h
  have hc : ((2 - 1 : ℝ) : EReal) = 1 := by norm_num
  rwa [hc, one_mul] at h

private lemma exp_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    EReal.exp ((∑ i ∈ s, f i : ℝ≥0∞) : EReal) = ∏ i ∈ s, EReal.exp (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, EReal.coe_ennreal_add,
      EReal.exp_add (f a : EReal) ((∑ i ∈ s, f i : ℝ≥0∞) : EReal), ih]

private lemma prod_add_one_ne_top_iff {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞) :
    ∏ i ∈ s, (g i + 1) ≠ ∞ ↔ ∀ i ∈ s, g i ≠ ∞ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.forall_mem_insert, ← ih]
    have ha_ne0 : g a + 1 ≠ 0 := by simp
    have hs_ne0 : ∏ i ∈ s, (g i + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by simp
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ENNReal.mul_ne_top (by simp [h1]) h2⟩
    · by_contra htop
      exact h (by simp [htop, hs_ne0])
    · by_contra htop
      exact h (by simp [htop, ha_ne0])

/-- **Multiplicative tensorization of Pearson $\chi^2$-divergence on finite product spaces**: for
any finite family of probability measures $(\mu_i)_{i \in \iota}$ and $(\nu_i)_{i \in \iota}$,
$\chi^2\bigl(\bigotimes_{i \in \iota} \mu_i \big\Vert \bigotimes_{i \in \iota} \nu_i\bigr) + 1 =
\prod_{i \in \iota} \bigl(\chi^2(\mu_i \Vert \nu_i) + 1\bigr)$ in $[0, \infty]$. -/
theorem chiSqDiv_pi.{u, v} {ι : Type u} [Fintype ι] {X : ι → Type v}
    [∀ i, MeasurableSpace (X i)] (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    chiSqDiv (Measure.pi μ) (Measure.pi ν) + 1 = ∏ i : ι, (chiSqDiv (μ i) (ν i) + 1) := by
  calc chiSqDiv (Measure.pi μ) (Measure.pi ν) + 1
      = EReal.exp (renyiDiv 2 (Measure.pi μ) (Measure.pi ν) : EReal) :=
          (exp_renyiDiv_two (Measure.pi μ) (Measure.pi ν)).symm
    _ = EReal.exp ((∑ i : ι, renyiDiv 2 (μ i) (ν i) : ℝ≥0∞) : EReal) := by
          rw [renyiDiv_pi μ ν two_ne_zero]
    _ = ∏ i : ι, EReal.exp (renyiDiv 2 (μ i) (ν i) : EReal) :=
          exp_coe_finset_sum Finset.univ _
    _ = ∏ i : ι, (chiSqDiv (μ i) (ν i) + 1) := by
          simp only [exp_renyiDiv_two]

/-- Finiteness characterization for finite-product Pearson $\chi^2$-divergence:
$\chi^2\bigl(\bigotimes_{i \in \iota} \mu_i \big\Vert \bigotimes_{i \in \iota} \nu_i\bigr) < \infty$
if and only if $\chi^2(\mu_i \Vert \nu_i) < \infty$ for every coordinate $i \in \iota$. -/
theorem chiSqDiv_pi_ne_top_iff.{u, v} {ι : Type u} [Fintype ι] {X : ι → Type v}
    [∀ i, MeasurableSpace (X i)] (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    chiSqDiv (Measure.pi μ) (Measure.pi ν) ≠ ∞ ↔ ∀ i : ι, chiSqDiv (μ i) (ν i) ≠ ∞ := by
  have hlhs : chiSqDiv (Measure.pi μ) (Measure.pi ν) ≠ ∞ ↔
      chiSqDiv (Measure.pi μ) (Measure.pi ν) + 1 ≠ ∞ := by
    simp [ENNReal.add_eq_top]
  rw [hlhs, chiSqDiv_pi, prod_add_one_ne_top_iff]
  simp

/-- Real-valued multiplicative tensorization identity when every coordinate $\chi^2$-divergence
is finite:
$\chi^2\bigl(\bigotimes_{i \in \iota} \mu_i \big\Vert \bigotimes_{i \in \iota} \nu_i\bigr) + 1 =
\prod_{i \in \iota} \bigl(\chi^2(\mu_i \Vert \nu_i) + 1\bigr)$ in $\mathbb{R}$. -/
theorem toReal_chiSqDiv_pi_add_one.{u, v} {ι : Type u} [Fintype ι] {X : ι → Type v}
    [∀ i, MeasurableSpace (X i)] {μ ν : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hχ : ∀ i : ι, chiSqDiv (μ i) (ν i) ≠ ∞) :
    (chiSqDiv (Measure.pi μ) (Measure.pi ν)).toReal + 1 =
      ∏ i : ι, ((chiSqDiv (μ i) (ν i)).toReal + 1) := by
  have hpi : chiSqDiv (Measure.pi μ) (Measure.pi ν) ≠ ∞ :=
    (chiSqDiv_pi_ne_top_iff μ ν).mpr hχ
  have h := congrArg ENNReal.toReal (chiSqDiv_pi μ ν)
  rw [ENNReal.toReal_add hpi ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_prod] at h
  refine h.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [ENNReal.toReal_add (hχ i) ENNReal.one_ne_top, ENNReal.toReal_one]

/-- **I.i.d. product power identity for Pearson $\chi^2$-divergence**: for probability measures
$\mu, \nu$ on $X$ and $n \in \mathbb{N}$,
$\chi^2(\mu^{\otimes n} \Vert \nu^{\otimes n}) + 1 = (\chi^2(\mu \Vert \nu) + 1)^n$. -/
theorem chiSqDiv_pi_const {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    chiSqDiv (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) + 1 =
      (chiSqDiv μ ν + 1) ^ n := by
  rw [chiSqDiv_pi, Finset.prod_const, Finset.card_fin]

/-- Finiteness of $n$-fold i.i.d. product Pearson $\chi^2$-divergence whenever
$\chi^2(\mu \Vert \nu) < \infty$. -/
theorem chiSqDiv_pi_const_ne_top {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hχ : chiSqDiv μ ν ≠ ∞) (n : ℕ) :
    chiSqDiv (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) ≠ ∞ :=
  (chiSqDiv_pi_ne_top_iff (fun _ : Fin n ↦ μ) (fun _ : Fin n ↦ ν)).mpr fun _ ↦ hχ

/-- Real-valued $n$-fold i.i.d. product power formula when $\chi^2(\mu \Vert \nu) < \infty$:
$\chi^2(\mu^{\otimes n} \Vert \nu^{\otimes n}) = (\chi^2(\mu \Vert \nu) + 1)^n - 1$. -/
theorem toReal_chiSqDiv_pi_const {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hχ : chiSqDiv μ ν ≠ ∞) (n : ℕ) :
    (chiSqDiv (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν)).toReal =
      ((chiSqDiv μ ν).toReal + 1) ^ n - 1 := by
  have h := toReal_chiSqDiv_pi_add_one (fun _ : Fin n ↦ hχ)
  rw [Finset.prod_const, Finset.card_fin] at h
  linarith

end ProductTensorization

/-! ### Exponential upper bounds on i.i.d. product $\chi^2$-divergence -/

section ExponentialBounds

/-- **Exponential upper bound on i.i.d. product $\chi^2$-divergence**: for probability measures
$\mu, \nu$ with $\chi^2(\mu \Vert \nu) < \infty$ and any $n \in \mathbb{N}$,
$\chi^2(\mu^{\otimes n} \Vert \nu^{\otimes n}) \le \exp\bigl(n\,\chi^2(\mu \Vert \nu)\bigr) - 1$. -/
theorem toReal_chiSqDiv_pi_const_le_exp_sub_one {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hχ : chiSqDiv μ ν ≠ ∞) (n : ℕ) :
    (chiSqDiv (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν)).toReal ≤
      Real.exp ((n : ℝ) * (chiSqDiv μ ν).toReal) - 1 := by
  rw [toReal_chiSqDiv_pi_const hχ n]
  have hpow : ((chiSqDiv μ ν).toReal + 1) ^ n ≤ Real.exp ((n : ℝ) * (chiSqDiv μ ν).toReal) := by
    calc ((chiSqDiv μ ν).toReal + 1) ^ n
        ≤ Real.exp (chiSqDiv μ ν).toReal ^ n :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n
      _ = Real.exp ((n : ℝ) * (chiSqDiv μ ν).toReal) :=
          (Real.exp_nat_mul (chiSqDiv μ ν).toReal n).symm
  linarith

/-- **Linear-exponential upper bound on i.i.d. product $\chi^2$-divergence**: for probability
measures $\mu, \nu$ with $\chi^2(\mu \Vert \nu) < \infty$ and any $n \in \mathbb{N}$,
$\chi^2(\mu^{\otimes n} \Vert \nu^{\otimes n}) \le
n\,\chi^2(\mu \Vert \nu)\,\exp\bigl(n\,\chi^2(\mu \Vert \nu)\bigr)$. -/
theorem toReal_chiSqDiv_pi_const_le {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hχ : chiSqDiv μ ν ≠ ∞) (n : ℕ) :
    (chiSqDiv (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν)).toReal ≤
      (n : ℝ) * (chiSqDiv μ ν).toReal * Real.exp ((n : ℝ) * (chiSqDiv μ ν).toReal) := by
  set t : ℝ := (n : ℝ) * (chiSqDiv μ ν).toReal
  have hexp_neg : -t + 1 ≤ Real.exp (-t) := Real.add_one_le_exp (-t)
  have hexp_mul : (-t + 1) * Real.exp t ≤ 1 := by
    calc (-t + 1) * Real.exp t
        ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos t).le
      _ = Real.exp (-t + t) := (Real.exp_add (-t) t).symm
      _ = 1 := by simp
  have hexp_sub_one : Real.exp t - 1 ≤ t * Real.exp t := by linarith
  exact (toReal_chiSqDiv_pi_const_le_exp_sub_one hχ n).trans hexp_sub_one

end ExponentialBounds

/-! ### Left-mixture quadratic scaling and total variation bounds -/

section MixtureAndTotalVariation

private lemma isProbabilityMeasure_mix_left_const_right {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • μ) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hτ1) hτ0]
  simp

private lemma ac_mix_left_const_right_iff {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {τ : ℝ} (hτ : 0 < τ) :
    (ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • μ) ≪ ν ↔ μ ≪ ν := by
  refine ⟨fun hac s hs ↦ ?_, fun hμν ↦
    (Measure.AbsolutelyContinuous.rfl.smul_left _).add_left (hμν.smul_left _)⟩
  have h0 : (ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • μ) s = 0 := hac hs
  simp only [add_apply, smul_apply, smul_eq_mul, hs, mul_zero, zero_add,
    mul_eq_zero, ENNReal.ofReal_eq_zero, not_le.mpr hτ, false_or] at h0
  exact h0

/-- **Quadratic scaling of Pearson $\chi^2$-divergence under mixtures with the reference measure**:
for probability measures $\mu, \nu$ and $\tau \in [0, 1]$,
$\chi^2((1 - \tau)\nu + \tau\mu \Vert \nu) = \tau^2 \chi^2(\mu \Vert \nu)$ in $[0, \infty]$. -/
theorem chiSqDiv_mix_left_const_right {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    chiSqDiv (ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • μ) ν =
      ENNReal.ofReal (τ ^ 2) * chiSqDiv μ ν := by
  rcases hτ0.eq_or_lt with rfl | hτ
  · simp
  by_cases hμν : μ ≪ ν
  swap
  · have hnot : ¬ ((ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • μ) ≪ ν) := by
      rwa [ac_mix_left_const_right_iff hτ]
    have hτ2 : ENNReal.ofReal (τ ^ 2) ≠ 0 :=
      mt ENNReal.ofReal_eq_zero.mp (not_le.mpr (by positivity))
    rw [chiSqDiv_of_not_ac hnot, chiSqDiv_of_not_ac hμν, ENNReal.mul_top hτ2]
  have hmix_ac : (ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • μ) ≪ ν :=
    (ac_mix_left_const_right_iff hτ).mpr hμν
  let a : ℝ≥0 := ⟨1 - τ, sub_nonneg.mpr hτ1⟩
  let b : ℝ≥0 := ⟨τ, hτ.le⟩
  have ha : ENNReal.ofReal (1 - τ) = (a : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hτ1)
  have hb : ENNReal.ofReal τ = (b : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hτ.le
  have hmix_eq : ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • μ = a • ν + b • μ := by
    rw [ha, hb, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul]
  rw [chiSqDiv_of_ac hmix_ac, chiSqDiv_of_ac hμν,
    ← lintegral_const_mul' (ENNReal.ofReal (τ ^ 2)) _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_add' (a • ν) (b • μ) ν,
    Measure.rnDeriv_smul_left' ν ν a, Measure.rnDeriv_smul_left' μ ν b,
    ν.rnDeriv_self, Measure.rnDeriv_lt_top μ ν] with x hadd hν_smul hμ_smul hself hlt
  have h1 : (ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • μ).rnDeriv ν x =
      ENNReal.ofReal (1 - τ) + ENNReal.ofReal τ * μ.rnDeriv ν x := by
    rw [hmix_eq, hadd, Pi.add_apply, hν_smul, hμ_smul, Pi.smul_apply, Pi.smul_apply,
      hself, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, ← ha, ← hb]
  have hr_toReal : ((ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • μ).rnDeriv ν x).toReal =
      (1 - τ) + τ * (μ.rnDeriv ν x).toReal := by
    rw [h1, ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt.ne),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hτ1), ENNReal.toReal_ofReal hτ.le]
  have hsq : (((ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • μ).rnDeriv ν x).toReal - 1) ^ 2 =
      τ ^ 2 * ((μ.rnDeriv ν x).toReal - 1) ^ 2 := by
    rw [hr_toReal]
    ring
  rw [hsq, ENNReal.ofReal_mul (sq_nonneg τ)]

/-- **Total variation upper bound via Pearson $\chi^2$-divergence**: for probability measures
$\mu, \nu$ with $\chi^2(\mu \Vert \nu) < \infty$,
$\mathrm{tvDist}(\mu, \nu) \le \sqrt{\chi^2(\mu \Vert \nu)}$. -/
theorem tvDist_le_sqrt_chiSqDiv {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hχ : chiSqDiv μ ν ≠ ∞) :
    tvDist μ ν ≤ Real.sqrt (chiSqDiv μ ν).toReal := by
  have hsq : tvDist μ ν ^ 2 ≤ (chiSqDiv μ ν).toReal := by
    rw [tvDist, ← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono hχ etvDist_sq_le_chiSqDiv
  calc tvDist μ ν
      = Real.sqrt (tvDist μ ν ^ 2) := (Real.sqrt_sq tvDist_nonneg).symm
    _ ≤ Real.sqrt (chiSqDiv μ ν).toReal := Real.sqrt_le_sqrt hsq

/-- **Half total variation upper bound via Pearson $\chi^2$-divergence**: for probability measures
$\mu, \nu$ with $\chi^2(\mu \Vert \nu) < \infty$,
$\tfrac{1}{2}\mathrm{tvDist}(\mu, \nu) \le \tfrac{1}{2}\sqrt{\chi^2(\mu \Vert \nu)}$. -/
theorem half_toReal_tvDist_le_half_sqrt_chiSqDiv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hχ : chiSqDiv μ ν ≠ ∞) :
    tvDist μ ν / 2 ≤ 2⁻¹ * Real.sqrt (chiSqDiv μ ν).toReal := by
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (tvDist_le_sqrt_chiSqDiv hχ) (by positivity)

/-- **Le Cam $n$-fold mixture-vs-null total variation bound**: for probability measures
$\mu, \nu$ with $\chi^2(\mu \Vert \nu) < \infty$, mixing weight $\tau \in [0, 1]$, and
$n \in \mathbb{N}$,
$\tfrac{1}{2}\mathrm{tvDist}\bigl(((1 - \tau)\nu + \tau\mu)^{\otimes n}, \nu^{\otimes n}\bigr)
\le \tfrac{1}{2}\sqrt{\exp\bigl(n\,\tau^2\,\chi^2(\mu \Vert \nu)\bigr) - 1}$. -/
theorem half_tvDist_pi_const_mix_le {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hχ : chiSqDiv μ ν ≠ ∞)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (n : ℕ) :
    tvDist (Measure.pi fun _ : Fin n ↦ ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • μ)
      (Measure.pi fun _ : Fin n ↦ ν) / 2 ≤
      2⁻¹ * Real.sqrt (Real.exp ((n : ℝ) * τ ^ 2 * (chiSqDiv μ ν).toReal) - 1) := by
  let μτ := ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • μ
  have : IsProbabilityMeasure μτ := isProbabilityMeasure_mix_left_const_right μ ν hτ0 hτ1
  have hχτ : chiSqDiv μτ ν ≠ ∞ := by
    rw [chiSqDiv_mix_left_const_right hτ0 hτ1]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hχ
  have htoReal : (chiSqDiv μτ ν).toReal = τ ^ 2 * (chiSqDiv μ ν).toReal := by
    rw [chiSqDiv_mix_left_const_right hτ0 hτ1, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg τ)]
  refine (half_toReal_tvDist_le_half_sqrt_chiSqDiv (chiSqDiv_pi_const_ne_top hχτ n)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  calc (chiSqDiv (Measure.pi fun _ : Fin n ↦ μτ) (Measure.pi fun _ : Fin n ↦ ν)).toReal
      ≤ Real.exp ((n : ℝ) * (chiSqDiv μτ ν).toReal) - 1 :=
        toReal_chiSqDiv_pi_const_le_exp_sub_one hχτ n
    _ = Real.exp ((n : ℝ) * τ ^ 2 * (chiSqDiv μ ν).toReal) - 1 := by
        rw [htoReal]; ring_nf

end MixtureAndTotalVariation

/-! ### Concrete Bernoulli product and mixture sharpness witnesses on `Bool` -/

section Witnesses

/-- **Non-vacuity witness on `Bool` and `Fin 2 → Bool`**: taking $\mu = \mathrm{Ber}(3/4)$ and
$\nu = \mathrm{Ber}(1/2)$ yields $0 < \chi^2(\mu \Vert \nu) = 1/4 < \infty$, exact two-fold
product $\chi^2(\mu^{\otimes 2} \Vert \nu^{\otimes 2}) = 9/16$, and exact half-mixture scaling
$\chi^2(\tfrac{1}{2}\nu + \tfrac{1}{2}\mu \Vert \nu) = 1/16$. -/
theorem exists_bool_chiSqDiv_pi_const_two_witness :
    ∃ μ ν : Measure Bool,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < chiSqDiv μ ν ∧ chiSqDiv μ ν < ∞ ∧
      chiSqDiv (Measure.pi fun _ : Fin 2 ↦ μ) (Measure.pi fun _ : Fin 2 ↦ ν) =
        ENNReal.ofReal (9 / 16) ∧
      chiSqDiv (ENNReal.ofReal (1 - 2⁻¹) • ν + ENNReal.ofReal 2⁻¹ • μ) ν =
        ENNReal.ofReal (1 / 16) := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  let μ := bernoulliMeasure true false p
  let ν := bernoulliMeasure true false q
  have hχ : chiSqDiv μ ν = ENNReal.ofReal (1 / 4) := by
    rw [chiSqDiv_bernoulliMeasure_of_pos_of_lt_one p (by norm_num [q]) (by norm_num [q])]
    congr 1; norm_num [p, q]
  refine ⟨μ, ν, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [hχ, ENNReal.ofReal_pos]; norm_num
  · rw [hχ]; exact ENNReal.ofReal_lt_top
  · have hpi := chiSqDiv_pi_const μ ν 2
    rw [hχ] at hpi
    nth_rw 2 [← ENNReal.ofReal_one] at hpi
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num)] at hpi
    have hfin : chiSqDiv (Measure.pi fun _ : Fin 2 ↦ μ) (Measure.pi fun _ : Fin 2 ↦ ν) ≠ ∞ :=
      chiSqDiv_pi_const_ne_top (by rw [hχ]; exact ENNReal.ofReal_ne_top) 2
    have htr := congrArg ENNReal.toReal hpi
    rw [ENNReal.toReal_add hfin ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_ofReal (by norm_num)] at htr
    rw [← ENNReal.ofReal_toReal hfin]
    congr 1
    linarith
  · rw [chiSqDiv_mix_left_const_right (by norm_num) (by norm_num), hχ,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num

end Witnesses

end InformationTheory
