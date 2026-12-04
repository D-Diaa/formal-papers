module

public import PaperLib.Dynamics.NilfactorGowers.DiscreteFourier
public import PaperLib.Dynamics.NilfactorGowers.SmoothShift
public import PaperLib.Dynamics.NilfactorGowers.VariationalTransfer

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Box-Truncation Density and Linearity for Discrete Fourier Multipliers

This module provides box-truncation approximation and $\ell^1 \to \ell^p$ density extension tools
for discrete Fourier multipliers on $\mathbb{Z}^d$:
1. The finite box truncation `boxTrunc R h`, its finite support, and its $\ell^p$-contraction
   property (`support_boxTrunc_finite`, `eLpNorm_boxTrunc_le`).
2. Multiplier linearity on $\ell^1(\mathbb{Z}^d)$ (`discMult_add_mult`, `discMult_sub_mult`,
   `discMult_const_mul_mult`, `discMult_finset_sum_mult`) and $\ell^1$-summability for finite
   linear combinations of shifted $1$-periodized `smoothBump` multipliers
   (`summable_norm_discMult_sum_periodize_smoothBump`).
3. Pointwise convergence under box truncation (`tendsto_discMult_boxTrunc`).
4. Density extension theorems from finitely supported functions to $\ell^1(\mathbb{Z}^d)$ for
   single multipliers, finite square functions, truncated oscillation, and $\lambda$-jump counting
   in $\ell^p(\mathbb{Z}^d)$ for $1 \le p < \infty$.
-/

open MeasureTheory Set Filter Real
open MeasureTheory.IonescuWainger MeasureTheory.GaussSampling
open scoped ENNReal NNReal BigOperators Topology

namespace MeasureTheory.DiscDensity

@[expose] public section

/-- Box truncation of a function on $\mathbb{Z}^d$ to $[-R, R]^d$. -/
def boxTrunc {d : ℕ} (R : ℕ) (h : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) : ℂ :=
  if ∀ i : Fin d, |n i| ≤ (R : ℤ) then h n else 0

@[simp]
theorem boxTrunc_zero {d : ℕ} (R : ℕ) : boxTrunc (d := d) R 0 = 0 := by
  ext n; simp [boxTrunc]

end

/-! ### 1. Box Truncation Properties -/

/-- Every box truncation `boxTrunc R h` has finite support on $\mathbb{Z}^d$. -/
public theorem support_boxTrunc_finite {d : ℕ} (R : ℕ) (h : (Fin d → ℤ) → ℂ) :
    (Function.support (boxTrunc R h)).Finite := by
  have hfin_box : (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-(R : ℤ)) (R : ℤ)).Finite :=
    Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  refine hfin_box.subset fun n hn ↦ ?_
  simp only [Function.mem_support, boxTrunc] at hn
  have hall : ∀ i : Fin d, |n i| ≤ (R : ℤ) := by
    by_contra hnot; exact hn (by simp [hnot])
  intro i _
  exact abs_le.mp (hall i)

/-- Box truncation is a contraction on $\ell^p(\mathbb{Z}^d)$ for every $p \in [0, \infty]$. -/
public theorem eLpNorm_boxTrunc_le {d : ℕ} (R : ℕ) (h : (Fin d → ℤ) → ℂ)
    (p : ℝ≥0∞) :
    eLpNorm (boxTrunc R h) p Measure.count ≤ eLpNorm h p Measure.count :=
  eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun n ↦ by
    dsimp only [boxTrunc]
    split_ifs
    · exact le_rfl
    · simp

/-! ### 2. Multiplier Linearity and $\ell^1$ Summability -/

private lemma norm_cexp_int_dot {d : ℕ} (s : ℝ) (k : Fin d → ℤ) (ξ : Fin d → ℝ) :
    ‖Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I) *
      ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))‖ = 1 := by
  rw [show (s : ℂ) * (2 * Real.pi * Complex.I) * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ) =
      2 * Real.pi * Complex.I * ((s * ∑ i : Fin d, (k i : ℝ) * ξ i : ℝ) : ℂ) by
      push_cast; ring,
    norm_cexp_two_pi_I]

private lemma norm_cexp_neg_int_dot {d : ℕ} (k : Fin d → ℤ) (ξ : Fin d → ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I *
      ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))‖ = 1 := by
  simpa [show ((-1 : ℝ) : ℂ) * (2 * Real.pi * Complex.I) = -2 * Real.pi * Complex.I by
    push_cast; ring] using norm_cexp_int_dot (-1) k ξ

private lemma norm_discFourier_le_tsum {d : ℕ} {h : (Fin d → ℤ) → ℂ}
    (hh : Summable fun k : Fin d → ℤ ↦ ‖h k‖) (ξ : Fin d → ℝ) :
    ‖discFourier h ξ‖ ≤ ∑' k : Fin d → ℤ, ‖h k‖ := by
  change ‖∑' k : Fin d → ℤ, h k *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))‖ ≤ _
  have hnorm_k : ∀ k : Fin d → ℤ,
      ‖h k * Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))‖ = ‖h k‖ := fun k ↦ by
    rw [norm_mul, norm_cexp_neg_int_dot k ξ, mul_one]
  refine (norm_tsum_le_tsum_norm (hh.congr fun k ↦ (hnorm_k k).symm)).trans_eq ?_
  exact tsum_congr hnorm_k

private lemma continuous_discFourier_of_summable {d : ℕ} {h : (Fin d → ℤ) → ℂ}
    (hh : Summable fun k : Fin d → ℤ ↦ ‖h k‖) :
    Continuous (discFourier h) := by
  change Continuous fun ξ : Fin d → ℝ ↦ ∑' k : Fin d → ℤ, h k *
    Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))
  refine continuous_tsum (fun k ↦ by fun_prop) hh fun k ξ ↦ ?_
  rw [norm_mul, norm_cexp_neg_int_dot k ξ, mul_one]

private lemma integrableOn_discMult_integrand {d : ℕ} {m : (Fin d → ℝ) → ℂ} {B : ℝ}
    (hm : AEStronglyMeasurable m (volume.restrict (unitCube d)))
    (hmb : ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖m ξ‖ ≤ B)
    {h : (Fin d → ℤ) → ℂ} (hh : Summable fun k : Fin d → ℤ ↦ ‖h k‖)
    (n : Fin d → ℤ) :
    IntegrableOn (fun ξ : Fin d → ℝ ↦ m ξ * discFourier h ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)))
      (unitCube d) volume := by
  have hfin : volume (unitCube d) ≠ ⊤ := by
    rw [volume_unitCube]; exact ENNReal.one_ne_top
  have hmeas : AEStronglyMeasurable (fun ξ : Fin d → ℝ ↦ m ξ * discFourier h ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)))
      (volume.restrict (unitCube d)) := by
    have h1 : Continuous (discFourier h) := continuous_discFourier_of_summable hh
    have h2 : Continuous fun ξ : Fin d → ℝ ↦ Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := by fun_prop
    exact (hm.mul h1.aestronglyMeasurable).mul h2.aestronglyMeasurable
  refine (integrableOn_const (C := max B 0 * ∑' k : Fin d → ℤ, ‖h k‖) hfin).mono' hmeas ?_
  filter_upwards [hmb] with ξ hξ
  have hn : ‖Complex.exp (2 * Real.pi * Complex.I *
      ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))‖ = 1 := by
    simpa using norm_cexp_int_dot 1 n ξ
  rw [norm_mul, norm_mul, hn, mul_one]
  exact mul_le_mul (hξ.trans (le_max_left _ _)) (norm_discFourier_le_tsum hh ξ)
    (norm_nonneg _) (le_max_right _ _)

/-- Additivity of `discMult` in the multiplier symbol on $\ell^1(\mathbb{Z}^d)$. -/
public theorem discMult_add_mult {d : ℕ} {m₁ m₂ : (Fin d → ℝ) → ℂ} {B₁ B₂ : ℝ}
    (hm₁ : AEStronglyMeasurable m₁ (volume.restrict (unitCube d)))
    (hmb₁ : ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖m₁ ξ‖ ≤ B₁)
    (hm₂ : AEStronglyMeasurable m₂ (volume.restrict (unitCube d)))
    (hmb₂ : ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖m₂ ξ‖ ≤ B₂)
    {h : (Fin d → ℤ) → ℂ} (hh : Summable fun k : Fin d → ℤ ↦ ‖h k‖)
    (n : Fin d → ℤ) :
    discMult (fun ξ ↦ m₁ ξ + m₂ ξ) h n = discMult m₁ h n + discMult m₂ h n := by
  change ∫ ξ in unitCube d, (m₁ ξ + m₂ ξ) * discFourier h ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) =
    (∫ ξ in unitCube d, m₁ ξ * discFourier h ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))) +
    ∫ ξ in unitCube d, m₂ ξ * discFourier h ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))
  rw [← integral_add (integrableOn_discMult_integrand hm₁ hmb₁ hh n)
    (integrableOn_discMult_integrand hm₂ hmb₂ hh n)]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)

/-- Subtraction linearity of `discMult` in the multiplier symbol on $\ell^1(\mathbb{Z}^d)$. -/
public theorem discMult_sub_mult {d : ℕ} {m₁ m₂ : (Fin d → ℝ) → ℂ} {B₁ B₂ : ℝ}
    (hm₁ : AEStronglyMeasurable m₁ (volume.restrict (unitCube d)))
    (hmb₁ : ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖m₁ ξ‖ ≤ B₁)
    (hm₂ : AEStronglyMeasurable m₂ (volume.restrict (unitCube d)))
    (hmb₂ : ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖m₂ ξ‖ ≤ B₂)
    {h : (Fin d → ℤ) → ℂ} (hh : Summable fun k : Fin d → ℤ ↦ ‖h k‖)
    (n : Fin d → ℤ) :
    discMult (fun ξ ↦ m₁ ξ - m₂ ξ) h n = discMult m₁ h n - discMult m₂ h n := by
  change ∫ ξ in unitCube d, (m₁ ξ - m₂ ξ) * discFourier h ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) =
    (∫ ξ in unitCube d, m₁ ξ * discFourier h ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))) -
    ∫ ξ in unitCube d, m₂ ξ * discFourier h ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))
  rw [← integral_sub (integrableOn_discMult_integrand hm₁ hmb₁ hh n)
    (integrableOn_discMult_integrand hm₂ hmb₂ hh n)]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)

/-- Scalar homogeneity of `discMult` in the multiplier symbol. -/
public theorem discMult_const_mul_mult {d : ℕ} (c : ℂ) (m : (Fin d → ℝ) → ℂ)
    (h : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) :
    discMult (fun ξ ↦ c * m ξ) h n = c * discMult m h n := by
  change ∫ ξ in unitCube d, c * m ξ * discFourier h ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) =
    c * ∫ ξ in unitCube d, m ξ * discFourier h ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)

/-- Finite-sum linearity of `discMult` in the multiplier symbol on $\ell^1(\mathbb{Z}^d)$. -/
public theorem discMult_finset_sum_mult {d : ℕ} {ι : Type*} (s : Finset ι)
    (m : ι → (Fin d → ℝ) → ℂ)
    (hm : ∀ i ∈ s, AEStronglyMeasurable (m i) (volume.restrict (unitCube d)))
    (hmb : ∀ i ∈ s, ∃ B : ℝ,
      ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖m i ξ‖ ≤ B)
    {h : (Fin d → ℤ) → ℂ} (hh : Summable fun k : Fin d → ℤ ↦ ‖h k‖)
    (n : Fin d → ℤ) :
    discMult (fun ξ ↦ ∑ i ∈ s, m i ξ) h n = ∑ i ∈ s, discMult (m i) h n := by
  change ∫ ξ in unitCube d, (∑ i ∈ s, m i ξ) * discFourier h ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) =
    ∑ i ∈ s, ∫ ξ in unitCube d, m i ξ * discFourier h ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))
  rw [← integral_finsetSum s fun i hi ↦ by
    obtain ⟨B, hB⟩ := hmb i hi
    exact integrableOn_discMult_integrand (hm i hi) hB hh n]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by simp only [Finset.sum_mul])

private lemma periodize_smoothBump_meas_and_bound {d : ℕ} {r : ℝ} (hr : 0 < r)
    (hr4 : r ≤ 1 / 4) (θ : Fin d → ℝ) :
    AEStronglyMeasurable (fun ξ ↦ periodize 1 (smoothBump d r) (fun i ↦ ξ i - θ i))
      (volume.restrict (unitCube d)) ∧
    ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
      ‖periodize 1 (smoothBump d r) (fun i ↦ ξ i - θ i)‖ ≤ B := by
  let M : ℕ := Finset.univ.sup fun i : Fin d ↦ ⌈|θ i|⌉₊
  let L : ℕ := M + 2
  let SL : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hmeas_cube : MeasurableSet (unitCube d) := by
    change MeasurableSet (Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1)
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have heq_on : ∀ ξ ∈ unitCube d,
      periodize 1 (smoothBump d r) (fun i ↦ ξ i - θ i) =
        ∑ ℓ ∈ SL, smoothBump d r (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) := fun ξ hξ ↦ by
    change (∑' ℓ : Fin d → ℤ,
        smoothBump d r (fun i ↦ ξ i - θ i - (ℓ i : ℝ) / ((1 : ℕ) : ℝ))) = _
    have hdiv : ∀ ℓ : Fin d → ℤ,
        (fun i ↦ ξ i - θ i - (ℓ i : ℝ) / ((1 : ℕ) : ℝ)) =
          fun i ↦ ξ i - θ i - (ℓ i : ℝ) := fun ℓ ↦ funext fun i ↦ by simp
    simp_rw [hdiv]
    refine tsum_eq_sum fun ℓ hℓ ↦ smoothBump_eq_zero hr ?_
    have hex : ∃ i : Fin d, ¬(-(L : ℤ) ≤ ℓ i ∧ ℓ i ≤ (L : ℤ)) := by
      by_contra hall; push Not at hall
      exact hℓ (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (hall i))
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have hLi : (L : ℤ) + 1 ≤ |ℓ i| := by
      rcases le_or_gt (ℓ i) 0 with hle | hgt
      · rw [abs_of_nonpos hle]; omega
      · rw [abs_of_pos hgt]; omega
    have hL_real : (L : ℝ) + 1 ≤ |(ℓ i : ℝ)| := by exact_mod_cast hLi
    have hθ_le : |θ i| ≤ (L : ℝ) - 2 := by
      have h1 : |θ i| ≤ (⌈|θ i|⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈|θ i|⌉₊ ≤ M :=
        Finset.le_sup (f := fun j : Fin d ↦ ⌈|θ j|⌉₊) (Finset.mem_univ i)
      have h3 : (⌈|θ i|⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2
      have hL_cast : (L : ℝ) = (M : ℝ) + 2 := by dsimp only [L]; push_cast; rfl
      linarith
    have hξi : 0 ≤ ξ i ∧ ξ i < 1 := hξ i (Set.mem_univ i)
    have htri : |(ℓ i : ℝ)| ≤ |ξ i - θ i - (ℓ i : ℝ)| + |ξ i| + |θ i| := by
      have h1 := abs_add_le ((ℓ i : ℝ) - (ξ i - θ i)) (ξ i - θ i)
      have h2 := abs_sub (ξ i) (θ i)
      rw [show (ℓ i : ℝ) - (ξ i - θ i) + (ξ i - θ i) = (ℓ i : ℝ) by ring,
        abs_sub_comm (ℓ i : ℝ) (ξ i - θ i)] at h1
      linarith
    rw [abs_of_nonneg hξi.1] at htri
    linarith
  have hcont : Continuous fun ξ : Fin d → ℝ ↦
      ∑ ℓ ∈ SL, smoothBump d r (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) :=
    continuous_finsetSum SL fun ℓ _ ↦
      (continuous_smoothBump d r).comp (continuous_pi fun i ↦
        ((continuous_apply i).sub continuous_const).sub continuous_const)
  refine ⟨hcont.aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem hmeas_cube fun ξ hξ ↦ (heq_on ξ hξ).symm),
    (SL.card : ℝ), ae_restrict_of_forall_mem hmeas_cube fun ξ hξ ↦ ?_⟩
  rw [heq_on ξ hξ]
  calc ‖∑ ℓ ∈ SL, smoothBump d r (fun i ↦ ξ i - θ i - (ℓ i : ℝ))‖
      ≤ ∑ ℓ ∈ SL, ‖smoothBump d r (fun i ↦ ξ i - θ i - (ℓ i : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ℓ ∈ SL, (1 : ℝ) := Finset.sum_le_sum fun ℓ _ ↦ norm_smoothBump_le_one d r _
    _ = (SL.card : ℝ) := by simp

/-- Finite linear combinations of shifted $1$-periodized `smoothBump` multipliers map finitely
supported functions into $\ell^1(\mathbb{Z}^d)$. -/
public theorem summable_norm_discMult_sum_periodize_smoothBump {d : ℕ}
    (Θ : Finset (Fin d → ℚ)) (c : (Fin d → ℚ) → ℂ) {r : ℝ} (hr : 0 < r)
    (hr4 : r ≤ 1 / 4) {f : (Fin d → ℤ) → ℂ} (hf : f.support.Finite) :
    Summable fun n : Fin d → ℤ ↦
      ‖discMult (fun ξ ↦ ∑ θ ∈ Θ, c θ *
        periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f n‖ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_discMult_periodize_smoothBump_le d
  let ψ : (Fin d → ℚ) → (Fin d → ℝ) → ℂ := fun θ ξ ↦
    periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))
  have hf_summ : Summable fun k : Fin d → ℤ ↦ ‖f k‖ :=
    summable_of_ne_finset_zero (s := hf.toFinset) fun k hk ↦ by
      rw [Function.notMem_support.mp (mt hf.mem_toFinset.mpr hk), norm_zero]
  have hlin : ∀ n : Fin d → ℤ,
      discMult (fun ξ ↦ ∑ θ ∈ Θ, c θ * ψ θ ξ) f n =
        ∑ θ ∈ Θ, c θ * discMult (ψ θ) f n := fun n ↦ by
    rw [discMult_finset_sum_mult Θ (fun θ ξ ↦ c θ * ψ θ ξ)
      (fun θ _ ↦
        (periodize_smoothBump_meas_and_bound hr hr4 (fun i ↦ (θ i : ℝ))).1.const_mul _)
      (fun θ _ ↦ by
        obtain ⟨B, hB⟩ :=
          (periodize_smoothBump_meas_and_bound hr hr4 (fun i ↦ (θ i : ℝ))).2
        refine ⟨‖c θ‖ * B, ?_⟩
        filter_upwards [hB] with ξ hξ
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left hξ (norm_nonneg _))
      hf_summ n]
    exact Finset.sum_congr rfl fun θ _ ↦ discMult_const_mul_mult (c θ) _ f n
  have hf_l1_lt : eLpNorm f 1 Measure.count < ⊤ := by
    rw [eLpNorm_count_eq_tsum_rpow f one_ne_zero ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]
    rw [tsum_eq_sum (s := hf.toFinset) fun k hk ↦ by
      rw [Function.notMem_support.mp (mt hf.mem_toFinset.mpr hk), eNorm_zero]]
    exact ENNReal.sum_lt_top.mpr fun k _ ↦ eNorm_lt_top
  have hsumm_θ : ∀ θ ∈ Θ, Summable fun n : Fin d → ℤ ↦
      ‖c θ‖ * ‖discMult (ψ θ) f n‖ := fun θ _ ↦ by
    have h1 := hC le_rfl ENNReal.one_ne_top hr hr4 (fun i ↦ (θ i : ℝ)) f hf
    rw [eLpNorm_count_eq_tsum_rpow _ one_ne_zero ENNReal.one_ne_top] at h1
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one] at h1
    have hlt : ∑' n : Fin d → ℤ, ‖discMult (ψ θ) f n‖ₑ < ⊤ :=
      h1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf_l1_lt)
    have hs : Summable fun n : Fin d → ℤ ↦ ‖discMult (ψ θ) f n‖ :=
      (ENNReal.summable_toReal hlt.ne).congr fun n ↦ by
        rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
    exact hs.mul_left ‖c θ‖
  refine ((hasSum_sum fun θ hθ ↦ (hsumm_θ θ hθ).hasSum).summable).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [hlin n]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun θ _ ↦ by rw [norm_mul])

/-! ### 3. Pointwise Convergence Under Box Truncation -/

/-- For every bounded measurable multiplier on $[0, 1)^d$ and every $h \in \ell^1(\mathbb{Z}^d)$,
`discMult m (boxTrunc R h) n` converges pointwise to `discMult m h n` as $R \to \infty$. -/
public theorem tendsto_discMult_boxTrunc {d : ℕ} {m : (Fin d → ℝ) → ℂ} {B : ℝ}
    (hm : AEStronglyMeasurable m (volume.restrict (unitCube d)))
    (hmb : ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖m ξ‖ ≤ B)
    {h : (Fin d → ℤ) → ℂ} (hh : Summable fun n : Fin d → ℤ ↦ ‖h n‖)
    (n : Fin d → ℤ) :
    Filter.Tendsto (fun R : ℕ ↦ discMult m (boxTrunc R h) n) Filter.atTop
      (nhds (discMult m h n)) := by
  have hdiff_le : ∀ (R : ℕ) (k : Fin d → ℤ),
      ‖boxTrunc R h k - h k‖ ≤ ‖h k‖ := fun R k ↦ by
    dsimp only [boxTrunc]; split_ifs <;> simp
  have hbox_summ : ∀ R : ℕ, Summable fun k : Fin d → ℤ ↦ ‖boxTrunc R h k‖ := fun R ↦
    hh.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      dsimp only [boxTrunc]; split_ifs <;> simp
  have hdiff_summ : ∀ R : ℕ,
      Summable fun k : Fin d → ℤ ↦ ‖boxTrunc R h k - h k‖ := fun R ↦
    hh.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hdiff_le R)
  have hbd_R : ∀ R : ℕ, ‖discMult m (boxTrunc R h) n - discMult m h n‖ ≤
      max B 0 * ∑' k : Fin d → ℤ, ‖boxTrunc R h k - h k‖ := fun R ↦ by
    have hsub_int : discMult m (boxTrunc R h) n - discMult m h n =
        ∫ ξ in unitCube d, m ξ * (discFourier (boxTrunc R h) ξ - discFourier h ξ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := by
      change (∫ ξ in unitCube d, m ξ * discFourier (boxTrunc R h) ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))) -
        (∫ ξ in unitCube d, m ξ * discFourier h ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))) = _
      rw [← integral_sub (integrableOn_discMult_integrand hm hmb (hbox_summ R) n)
        (integrableOn_discMult_integrand hm hmb hh n)]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)
    have hF_sub : ∀ ξ : Fin d → ℝ,
        ‖discFourier (boxTrunc R h) ξ - discFourier h ξ‖ ≤
          ∑' k : Fin d → ℤ, ‖boxTrunc R h k - h k‖ := fun ξ ↦ by
      have hsumm_term : ∀ g : (Fin d → ℤ) → ℂ, (Summable fun k ↦ ‖g k‖) →
          Summable fun k : Fin d → ℤ ↦ g k *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ)) :=
        fun g hg ↦ Summable.of_norm (hg.congr fun k ↦ by
          rw [norm_mul, norm_cexp_neg_int_dot k ξ, mul_one])
      have hEq : discFourier (boxTrunc R h) ξ - discFourier h ξ =
          discFourier (fun k ↦ boxTrunc R h k - h k) ξ := by
        change (∑' k : Fin d → ℤ, boxTrunc R h k *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))) -
          (∑' k : Fin d → ℤ, h k *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))) =
          ∑' k : Fin d → ℤ, (boxTrunc R h k - h k) *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (ξ i : ℂ))
        rw [← Summable.tsum_sub (hsumm_term _ (hbox_summ R)) (hsumm_term _ hh)]
        exact tsum_congr fun k ↦ by ring
      rw [hEq]
      exact norm_discFourier_le_tsum (hdiff_summ R) ξ
    have hfin : volume (unitCube d) ≠ ⊤ := by rw [volume_unitCube]; exact ENNReal.one_ne_top
    have hint_sub : IntegrableOn (fun ξ : Fin d → ℝ ↦
        m ξ * (discFourier (boxTrunc R h) ξ - discFourier h ξ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)))
        (unitCube d) volume := by
      have h1 := (integrableOn_discMult_integrand hm hmb (hbox_summ R) n).sub
        (integrableOn_discMult_integrand hm hmb hh n)
      exact h1.congr (ae_of_all _ fun ξ ↦ by simp only [Pi.sub_apply]; ring)
    rw [hsub_int]
    calc ‖∫ ξ in unitCube d, m ξ * (discFourier (boxTrunc R h) ξ - discFourier h ξ) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))‖
        ≤ ∫ ξ in unitCube d, ‖m ξ * (discFourier (boxTrunc R h) ξ - discFourier h ξ) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ξ in unitCube d,
            max B 0 * ∑' k : Fin d → ℤ, ‖boxTrunc R h k - h k‖ := by
          refine integral_mono_ae hint_sub.norm (integrableOn_const hfin) ?_
          filter_upwards [hmb] with ξ hξ
          have hn : ‖Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))‖ = 1 := by
            simpa using norm_cexp_int_dot 1 n ξ
          rw [norm_mul, norm_mul, hn, mul_one]
          exact mul_le_mul (hξ.trans (le_max_left _ _)) (hF_sub ξ)
            (norm_nonneg _) (le_max_right _ _)
      _ = max B 0 * ∑' k : Fin d → ℤ, ‖boxTrunc R h k - h k‖ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, volume_unitCube,
            ENNReal.toReal_one, one_mul]
  have htail : Tendsto (fun R : ℕ ↦ ∑' k : Fin d → ℤ, ‖boxTrunc R h k - h k‖)
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.mp hh.hasSum) ε hε
    let R0 : ℕ := S.sup fun k ↦ Finset.univ.sup fun i : Fin d ↦ (k i).natAbs
    refine ⟨R0, fun R hR ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
    have hzero_S : ∀ k ∈ S, ‖boxTrunc R h k - h k‖ = 0 := fun k hk ↦ by
      have hall : ∀ i : Fin d, |k i| ≤ (R : ℤ) := fun i ↦ by
        have h1 : (k i).natAbs ≤ Finset.univ.sup fun j : Fin d ↦ (k j).natAbs :=
          Finset.le_sup (f := fun j : Fin d ↦ (k j).natAbs) (Finset.mem_univ i)
        have h2 : (Finset.univ.sup fun j : Fin d ↦ (k j).natAbs) ≤ R0 :=
          Finset.le_sup (f := fun m ↦ Finset.univ.sup fun j : Fin d ↦ (m j).natAbs) hk
        have h3 : ((k i).natAbs : ℤ) ≤ (R : ℤ) := by exact_mod_cast (h1.trans h2).trans hR
        rwa [Int.natCast_natAbs] at h3
      simp [boxTrunc, hall]
    have hadd_le : (∑ k ∈ S, ‖h k‖) + ∑' k : Fin d → ℤ, ‖boxTrunc R h k - h k‖ ≤
        ∑' k : Fin d → ℤ, ‖h k‖ := by
      have hS_tsum : ∑ k ∈ S, ‖h k‖ =
          ∑' k : Fin d → ℤ, if k ∈ S then ‖h k‖ else 0 := by
        rw [tsum_eq_sum (s := S) fun k hk ↦ by simp [hk]]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      have hS_summ : Summable fun k : Fin d → ℤ ↦ if k ∈ S then ‖h k‖ else 0 :=
        summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk]
      rw [hS_tsum, ← Summable.tsum_add hS_summ (hdiff_summ R)]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) (hS_summ.add (hdiff_summ R)) hh
      by_cases hk : k ∈ S
      · simp [hk, hzero_S k hk]
      · simp [hk, hdiff_le R k]
    have hdist : |(∑ k ∈ S, ‖h k‖) - ∑' k : Fin d → ℤ, ‖h k‖| < ε := by
      simpa [Real.dist_eq] using hS S Finset.Subset.rfl
    have hlt : (∑' k : Fin d → ℤ, ‖h k‖) - ∑ k ∈ S, ‖h k‖ < ε := by
      have hneg := neg_le_abs ((∑ k ∈ S, ‖h k‖) - ∑' k : Fin d → ℤ, ‖h k‖)
      linarith
    linarith
  have hmul0 : Tendsto (fun R : ℕ ↦ max B 0 * ∑' k : Fin d → ℤ,
      ‖boxTrunc R h k - h k‖) atTop (nhds 0) := by
    simpa only [mul_zero] using htail.const_mul (max B 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd_R hmul0

/-! ### 4. Density Extension Theorems in $\ell^p(\mathbb{Z}^d)$ ($1 \le p < \infty$) -/

private lemma eLpNorm_count_le_of_eventually_le {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {A : ℕ → α → ℝ≥0∞} {B : α → ℝ≥0∞} {L : ℝ≥0∞}
    (hbd : ∀ R, eLpNorm (A R) p Measure.count ≤ L)
    (hlsc : ∀ n : α, ∀ b < B n, ∀ᶠ R in atTop, b ≤ A R n) :
    eLpNorm B p Measure.count ≤ L := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hpr0 : 0 < p.toReal :=
    lt_of_lt_of_le zero_lt_one (by simpa using ENNReal.toReal_mono hpt hp)
  have hA_int : ∀ R : ℕ,
      ∫⁻ n, (A R n) ^ p.toReal ∂Measure.count ≤ L ^ p.toReal := fun R ↦ by
    have hR := hbd R
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable] at hR
    simp only [eNorm_eq_self] at hR
    calc ∫⁻ n, (A R n) ^ p.toReal ∂Measure.count
        = ((∫⁻ n, (A R n) ^ p.toReal ∂Measure.count) ^ (1 / p.toReal)) ^ p.toReal := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr0.ne', ENNReal.rpow_one]
      _ ≤ L ^ p.toReal := ENNReal.rpow_le_rpow hR hpr0.le
  have hpt_liminf : ∀ n : α, (B n) ^ p.toReal ≤
      liminf (fun R ↦ (A R n) ^ p.toReal) atTop := fun n ↦ by
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hcb : c ^ (1 / p.toReal) < B n := by
      have h1 := ENNReal.rpow_lt_rpow hc (one_div_pos.mpr hpr0)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one] at h1
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hlsc n _ hcb] with R hR
    calc c = (c ^ (1 / p.toReal)) ^ p.toReal := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr0.ne', ENNReal.rpow_one]
      _ ≤ (A R n) ^ p.toReal := ENNReal.rpow_le_rpow hR hpr0.le
  have hfatou : ∫⁻ n, (B n) ^ p.toReal ∂Measure.count ≤ L ^ p.toReal :=
    calc ∫⁻ n, (B n) ^ p.toReal ∂Measure.count
        ≤ ∫⁻ n, liminf (fun R ↦ (A R n) ^ p.toReal) atTop ∂Measure.count :=
          lintegral_mono hpt_liminf
      _ ≤ liminf (fun R ↦ ∫⁻ n, (A R n) ^ p.toReal ∂Measure.count) atTop :=
          lintegral_liminf_le fun _ ↦ measurable_of_countable _
      _ ≤ L ^ p.toReal :=
          Filter.liminf_le_of_frequently_le' (Eventually.of_forall hA_int).frequently
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [eNorm_eq_self]
  calc (∫⁻ n, (B n) ^ p.toReal ∂Measure.count) ^ (1 / p.toReal)
      ≤ (L ^ p.toReal) ^ (1 / p.toReal) := ENNReal.rpow_le_rpow hfatou (by positivity)
    _ = L := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]

private lemma eLpNorm_count_le_of_enorm_tendsto {α E : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [ContinuousENorm E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {F : ℕ → α → E} {G : α → E} {L : ℝ≥0∞}
    (hbd : ∀ R, eLpNorm (F R) p Measure.count ≤ L)
    (htend : ∀ n : α, Tendsto (fun R ↦ ‖F R n‖ₑ) atTop (nhds ‖G n‖ₑ)) :
    eLpNorm G p Measure.count ≤ L := by
  have hG : eLpNorm G p Measure.count = eLpNorm (fun n ↦ ‖G n‖ₑ) p Measure.count :=
    (eLpNorm_eNorm G (measurable_of_countable _).aestronglyMeasurable).symm
  rw [hG]
  refine eLpNorm_count_le_of_eventually_le (A := fun R n ↦ ‖F R n‖ₑ) hp hpt (fun R ↦ ?_)
      fun n b hb ↦ ?_
  · rw [eLpNorm_eNorm (F R) (measurable_of_countable _).aestronglyMeasurable]
    exact hbd R
  · filter_upwards [htend n (Ioi_mem_nhds hb)] with R hR
    exact le_of_lt hR

/-- Density extension of a single discrete Fourier multiplier $\ell^p$ bound from finitely
supported functions to $\ell^1(\mathbb{Z}^d)$ ($1 \le p < \infty$). -/
public theorem eLpNorm_discMult_le_of_finSupport {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ⊤) {m : (Fin d → ℝ) → ℂ} {B : ℝ}
    (hm : AEStronglyMeasurable m (volume.restrict (unitCube d)))
    (hmb : ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖m ξ‖ ≤ B)
    {C : ℝ≥0∞}
    (hbd : ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
      eLpNorm (discMult m f) p Measure.count ≤ C * eLpNorm f p Measure.count)
    {h : (Fin d → ℤ) → ℂ} (hh : Summable fun n : Fin d → ℤ ↦ ‖h n‖) :
    eLpNorm (discMult m h) p Measure.count ≤ C * eLpNorm h p Measure.count :=
  eLpNorm_count_le_of_enorm_tendsto hp hpt
    (fun R ↦ (hbd (boxTrunc R h) (support_boxTrunc_finite R h)).trans
      (mul_le_mul_right (eLpNorm_boxTrunc_le R h p) C))
    fun n ↦ (continuous_eNorm.tendsto _).comp (tendsto_discMult_boxTrunc hm hmb hh n)

/-- Density extension of a finite square-function discrete Fourier multiplier $\ell^p$ bound from
finitely supported functions to $\ell^1(\mathbb{Z}^d)$ ($1 \le p < \infty$). -/
public theorem eLpNorm_discMult_sq_le_of_finSupport {d M : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ⊤) {m : Fin M → (Fin d → ℝ) → ℂ}
    (hm : ∀ j, AEStronglyMeasurable (m j) (volume.restrict (unitCube d)))
    (hmb : ∀ j, ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖m j ξ‖ ≤ B)
    {C : ℝ≥0∞}
    (hbd : ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
      eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M, ‖discMult (m j) f n‖ ^ 2))
        p Measure.count ≤ C * eLpNorm f p Measure.count)
    {h : (Fin d → ℤ) → ℂ} (hh : Summable fun n : Fin d → ℤ ↦ ‖h n‖) :
    eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M, ‖discMult (m j) h n‖ ^ 2)) p Measure.count ≤
      C * eLpNorm h p Measure.count := by
  refine eLpNorm_count_le_of_enorm_tendsto hp hpt
    (fun R ↦ (hbd (boxTrunc R h) (support_boxTrunc_finite R h)).trans
      (mul_le_mul_right (eLpNorm_boxTrunc_le R h p) C))
    fun n ↦ (continuous_eNorm.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp ?_)
  refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  obtain ⟨B, hB⟩ := hmb j
  exact ((continuous_pow 2).tendsto _).comp
    ((continuous_norm.tendsto _).comp (tendsto_discMult_boxTrunc (hm j) hB hh n))

private lemma tendsto_finset_sup_ennreal {ι : Type*} (s : Finset ι)
    {g : ℕ → ι → ℝ≥0∞} {g₀ : ι → ℝ≥0∞}
    (ht : ∀ i ∈ s, Tendsto (fun R ↦ g R i) atTop (nhds (g₀ i))) :
    Tendsto (fun R ↦ s.sup (g R)) atTop (nhds (s.sup g₀)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sup_insert]
    exact (ht a (Finset.mem_insert_self a s)).max
      (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))

/-- Density extension of a truncated oscillation discrete Fourier multiplier $\ell^p$ bound from
finitely supported functions to $\ell^1(\mathbb{Z}^d)$ ($1 \le p < \infty$). -/
public theorem eLpNorm_oscillation_discMult_le_of_finSupport {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (I : Set ℕ) (J : ℕ) (seq : Fin (J + 1) → ℕ)
    {m : ℕ → (Fin d → ℝ) → ℂ}
    (hm : ∀ k, AEStronglyMeasurable (m k) (volume.restrict (unitCube d)))
    (hmb : ∀ k, ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖m k ξ‖ ≤ B)
    {C : ℝ≥0∞}
    (hbd : ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
      eLpNorm (oscillationFunctional I J seq (fun k ↦ discMult (m k) f)) p Measure.count ≤
        C * eLpNorm f p Measure.count)
    {h : (Fin d → ℤ) → ℂ} (hh : Summable fun n : Fin d → ℤ ↦ ‖h n‖) :
    eLpNorm (oscillationFunctional I J seq (fun k ↦ discMult (m k) h)) p Measure.count ≤
      C * eLpNorm h p Measure.count := by
  classical
  refine eLpNorm_count_le_of_enorm_tendsto hp hpt
    (fun R ↦ (hbd (boxTrunc R h) (support_boxTrunc_finite R h)).trans
      (mul_le_mul_right (eLpNorm_boxTrunc_le R h p) C))
    fun n ↦ ?_
  simp only [eNorm_eq_self, oscillationFunctional_apply, oscillationOperator_def]
  let T : Fin J → Finset ℕ := fun j ↦
    (Finset.Ico (seq j.castSucc) (seq j.succ)).filter (· ∈ I)
  have hsup_eq : ∀ (a : ℕ → ℂ) (j : Fin J),
      (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ I),
        ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ)) =
      (T j).sup fun N ↦
        ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ) := fun a j ↦ by
    refine le_antisymm
      (iSup_le fun N ↦ iSup_le fun ⟨h1, h2, h3⟩ ↦
        Finset.le_sup (f := fun N ↦ ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ))
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, h3⟩))
      (Finset.sup_le fun N hN ↦ ?_)
    have hN' := Finset.mem_filter.mp hN
    have hIco := Finset.mem_Ico.mp hN'.1
    exact le_iSup_of_le N <| le_iSup_of_le ⟨hIco.1, hIco.2, hN'.2⟩ le_rfl
  simp_rw [hsup_eq]
  refine (ENNReal.continuous_rpow_const.tendsto _).comp
    (tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_finset_sup_ennreal (T j) fun N _ ↦ ?_)
  obtain ⟨BN, hBN⟩ := hmb N
  obtain ⟨Bj, hBj⟩ := hmb (seq j.castSucc)
  have hsub := (tendsto_discMult_boxTrunc (hm N) hBN hh n).sub
    (tendsto_discMult_boxTrunc (hm (seq j.castSucc)) hBj hh n)
  exact (ENNReal.continuous_rpow_const.tendsto _).comp
    ((ENNReal.continuous_ofReal.tendsto _).comp ((continuous_norm.tendsto _).comp hsub))

/-- Density extension of a $\lambda$-jump counting discrete Fourier multiplier $\ell^p$ bound from
finitely supported functions to $\ell^1(\mathbb{Z}^d)$ ($1 \le p < \infty$). -/
public theorem eLpNorm_jump_sqrt_discMult_le_of_finSupport {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (I : Set ℕ) {lam : ℝ} (hlam : 0 < lam)
    {m : ℕ → (Fin d → ℝ) → ℂ}
    (hm : ∀ k, AEStronglyMeasurable (m k) (volume.restrict (unitCube d)))
    (hmb : ∀ k, ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖m k ξ‖ ≤ B)
    {C : ℝ≥0∞}
    (hbd : ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
      eLpNorm (fun n ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional I lam (fun k ↦ discMult (m k) f) n).toENNReal ^ (1 / 2 : ℝ))
        p Measure.count ≤ C * eLpNorm f p Measure.count)
    {h : (Fin d → ℤ) → ℂ} (hh : Summable fun n : Fin d → ℤ ↦ ‖h n‖) :
    eLpNorm (fun n ↦ ENNReal.ofReal lam *
      (jumpCountingFunctional I lam (fun k ↦ discMult (m k) h) n).toENNReal ^ (1 / 2 : ℝ))
      p Measure.count ≤ C * eLpNorm h p Measure.count := by
  have hlam0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  have hlam_top : ENNReal.ofReal lam ≠ ⊤ := ENNReal.ofReal_ne_top
  refine eLpNorm_count_le_of_eventually_le hp hpt
    (fun R ↦ (hbd (boxTrunc R h) (support_boxTrunc_finite R h)).trans
      (mul_le_mul_right (eLpNorm_boxTrunc_le R h p) C))
    fun n b hb ↦ ?_
  let Nh : ℕ∞ := jumpCountingFunctional I lam (fun k ↦ discMult (m k) h) n
  have hb_div : b / ENNReal.ofReal lam < Nh.toENNReal ^ (1 / 2 : ℝ) := by
    rw [ENNReal.div_lt_iff (Or.inl hlam0) (Or.inl hlam_top), mul_comm]
    exact hb
  let u : ℝ≥0∞ := (b / ENNReal.ofReal lam) ^ (2 : ℝ)
  have hu_lt : u < Nh.toENNReal := by
    have h1 := ENNReal.rpow_lt_rpow hb_div (by norm_num : (0 : ℝ) < 2)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h1
  have hu_top : u ≠ ⊤ := (hu_lt.trans_le le_top).ne
  let k : ℕ := ⌊u.toReal⌋₊
  have hk_lt : (k : ℕ∞) < Nh := by
    by_contra hle
    have hle' : Nh ≤ (k : ℕ∞) := le_of_not_gt hle
    have h1 : Nh.toENNReal ≤ u := calc
      Nh.toENNReal ≤ (k : ℝ≥0∞) := ENat.toENNReal_le_natCast.mpr hle'
      _ = ENNReal.ofReal (k : ℝ) := (ENNReal.ofReal_natCast k).symm
      _ ≤ ENNReal.ofReal u.toReal := ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)
      _ = u := ENNReal.ofReal_toReal hu_top
    exact not_lt_of_ge h1 hu_lt
  have hk_sup : (k : ℕ∞) < ⨆ (J : ℕ) (_ : 1 ≤ J) (s : Fin J → ℕ) (t : Fin J → ℕ)
      (_ : IsJumpChain I lam (fun l ↦ discMult (m l) h n) J s t), (J : ℕ∞) := by
    simpa only [Nh, jumpCountingFunctional_apply, jumpCountingFunction_def] using hk_lt
  obtain ⟨J, hJ_sup⟩ := lt_iSup_iff.mp hk_sup
  obtain ⟨hJ, hs_sup⟩ := lt_iSup_iff.mp hJ_sup
  obtain ⟨s, ht_sup⟩ := lt_iSup_iff.mp hs_sup
  obtain ⟨t, hc_sup⟩ := lt_iSup_iff.mp ht_sup
  obtain ⟨hchain, hkJ⟩ := lt_iSup_iff.mp hc_sup
  have hu_le_J : u ≤ (J : ℝ≥0∞) := by
    have hkJ_nat : k < J := Nat.cast_lt.mp hkJ
    have hreal : u.toReal ≤ (J : ℝ) := by
      have h1 : u.toReal < (k : ℝ) + 1 := Nat.lt_floor_add_one u.toReal
      have h2 : (k : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast hkJ_nat
      linarith
    rw [← ENNReal.ofReal_toReal hu_top, ← ENNReal.ofReal_natCast J]
    exact ENNReal.ofReal_le_ofReal hreal
  have hchain' := (isJumpChain_iff I lam (fun l ↦ discMult (m l) h n) J s t).mp hchain
  have hev_j : ∀ j : Fin J, ∀ᶠ R in atTop,
      lam < ‖discMult (m (t j)) (boxTrunc R h) n - discMult (m (s j)) (boxTrunc R h) n‖ :=
    fun j ↦ by
      obtain ⟨Bt, hBt⟩ := hmb (t j)
      obtain ⟨Bs, hBs⟩ := hmb (s j)
      have htend_j : Tendsto (fun R ↦
          ‖discMult (m (t j)) (boxTrunc R h) n - discMult (m (s j)) (boxTrunc R h) n‖)
          atTop (nhds ‖discMult (m (t j)) h n - discMult (m (s j)) h n‖) :=
        (continuous_norm.tendsto _).comp
          ((tendsto_discMult_boxTrunc (hm (t j)) hBt hh n).sub
            (tendsto_discMult_boxTrunc (hm (s j)) hBs hh n))
      exact htend_j (Ioi_mem_nhds (hchain'.2.2.2 j))
  filter_upwards [Filter.eventually_all.mpr hev_j] with R hR
  have hchainR : IsJumpChain I lam (fun l ↦ discMult (m l) (boxTrunc R h) n) J s t :=
    (isJumpChain_iff _ _ _ _ _ _).mpr ⟨hchain'.1, hchain'.2.1, hchain'.2.2.1, hR⟩
  have hJ_le_R : (J : ℕ∞) ≤
      jumpCountingFunctional I lam (fun l ↦ discMult (m l) (boxTrunc R h)) n := by
    rw [jumpCountingFunctional_apply, jumpCountingFunction_def]
    exact le_iSup_of_le J <| le_iSup_of_le hJ <| le_iSup_of_le s <|
      le_iSup_of_le t <| le_iSup_of_le hchainR le_rfl
  have hu_le_R : u ≤ (jumpCountingFunctional I lam
      (fun l ↦ discMult (m l) (boxTrunc R h)) n).toENNReal :=
    hu_le_J.trans (ENat.natCast_le_toENNReal.mpr hJ_le_R)
  calc b = ENNReal.ofReal lam * (b / ENNReal.ofReal lam) := by
        rw [mul_comm, ENNReal.div_mul_cancel hlam0 hlam_top]
    _ = ENNReal.ofReal lam * u ^ (1 / 2 : ℝ) := by
        dsimp only [u]
        rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal lam * (jumpCountingFunctional I lam
          (fun l ↦ discMult (m l) (boxTrunc R h)) n).toENNReal ^ (1 / 2 : ℝ) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hu_le_R (by norm_num)) _

end MeasureTheory.DiscDensity
