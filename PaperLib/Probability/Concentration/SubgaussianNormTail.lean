module

public import PaperLib.Statistics.HighDimensional.SubgaussianProcess

import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hsu–Kakade–Zhang Euclidean Norm Tail Concentration for Sub-Gaussian Vectors

This module establishes the dimension-free Hsu–Kakade–Zhang Euclidean norm upper-tail inequality
for sub-Gaussian random vectors via an auxiliary standard normal inner-product representation and
Tonelli's theorem, together with an independent-coordinate corollary:

1. **Vector norm tail bound**: for any $c$-sub-Gaussian random vector
   $Z : \Omega \to \mathbb{R}^\iota$ (`[Fintype ι]`) on a probability space with $c > 0$ and any
   $t \ge 0$,
   $$
     \mathbb{P}\Bigl(\|Z\|_2 \ge \sqrt{c |\iota|} + t\Bigr) \le \exp\Bigl(-\frac{t^2}{2c}\Bigr).
   $$
   In contrast to metric $\varepsilon$-net bounds, the exponential tail decay rate $1 / (2c)$ is
   completely independent of the ambient dimension $|\iota|$.
2. **Independent-coordinate specialization**: for mutually independent $c$-sub-Gaussian scalar
   random variables $(X_i)_{i \in \iota}$ with $c > 0$ and $t \ge 0$, the Euclidean norm
   $\|(X_i)_{i \in \iota}\|_2$ satisfies the same dimension-free tail inequality.

## Main declarations

* `ProbabilityTheory.IsSubgaussianVec.measureReal_norm_ge_sqrt_add_le`: Hsu–Kakade–Zhang
  Euclidean norm tail inequality for $c$-sub-Gaussian random vectors.
* `ProbabilityTheory.measureReal_norm_ge_sqrt_add_le_of_iIndepFun`: Euclidean norm tail inequality
  for vectors of mutually independent $c$-sub-Gaussian coordinates.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

section NormTail

private lemma neg_log_one_sub_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    -Real.log (1 - θ) ≤ θ + θ ^ 2 / (2 * (1 - θ)) := by
  let f : ℝ → ℝ := fun x ↦ x + x ^ 2 / (2 * (1 - x)) + Real.log (1 - x)
  have hderiv : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt f (x ^ 2 / (2 * (1 - x) ^ 2)) x := by
    intro x hx
    have hx1 : (0 : ℝ) < 1 - x := sub_pos.mpr hx.2
    have hv_ne : (2 * (1 - x)) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id' x
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x :=
      ((hasDerivAt_id' x).pow 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun y : ℝ ↦ 2 * (1 - y)) (-2) x :=
      (((hasDerivAt_id' x).const_sub 1).const_mul 2).congr_deriv (by ring)
    have h4 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x :=
      (((hasDerivAt_id' x).const_sub 1).log hx1.ne').congr_deriv (by ring)
    exact ((h1.add (h2.div h3 hv_ne)).add h4).congr_deriv (by field_simp; ring)
  have hle : f 0 ≤ f θ := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by
      have hx' : x ∈ Ico (0 : ℝ) 1 := interior_subset hx
      have h1x : 0 < 1 - x := sub_pos.mpr hx'.2
      positivity)
    ⟨le_rfl, zero_lt_one⟩ ⟨hθ0, hθ1⟩ hθ0
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one,
    zero_div, add_zero, Real.log_one] at hle
  linarith

private lemma hkz_exponent_le {d : ℕ} (hd : 0 < d) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    let u : ℝ := t ^ 2 / (2 * c)
    let θ : ℝ := 2 * √u / (√(d : ℝ) + 2 * √u)
    let s : ℝ := θ / (2 * c)
    0 ≤ θ ∧ θ < 1 ∧ 0 ≤ s ∧ 2 * c * s < 1 ∧
      -(d : ℝ) / 2 * Real.log (1 - θ) - s * (√(c * (d : ℝ)) + t) ^ 2 ≤
        -(t ^ 2) / (2 * c) := by
  intro u θ s
  set r : ℝ := √(d : ℝ)
  set w : ℝ := √u
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hd_pos
  have hw_nonneg : 0 ≤ w := Real.sqrt_nonneg u
  have hden_pos : 0 < r + 2 * w := by positivity
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have h1θ_eq : 1 - θ = r / (r + 2 * w) := by
    dsimp [θ]
    field_simp
    ring
  have hθ1 : θ < 1 := by
    rw [← sub_pos, h1θ_eq]
    positivity
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have h2cs_eq : 2 * c * s = θ := by
    dsimp [s]
    field_simp
  have h2cs : 2 * c * s < 1 := h2cs_eq ▸ hθ1
  refine ⟨hθ0, hθ1, hs0, h2cs, ?_⟩
  have hr_sq : r ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  have hu_nonneg : 0 ≤ u := by dsimp [u]; positivity
  have hw_sq : w ^ 2 = u := Real.sq_sqrt hu_nonneg
  have ht_eq : t = √(2 * c) * w := by
    dsimp [w, u]
    rw [← Real.sqrt_mul (by positivity), mul_div_cancel₀ _ (by positivity), Real.sqrt_sq ht]
  have hcd_eq : √(c * (d : ℝ)) = √c * r := Real.sqrt_mul hc.le (d : ℝ)
  have hlog := neg_log_one_sub_le hθ0 hθ1
  have hlog_bound : -Real.log (1 - θ) ≤ 2 * w * (r + w) / (r * (r + 2 * w)) := by
    refine hlog.trans_eq ?_
    have hsqrt_d : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    dsimp [θ, r, w]
    field_simp [hsqrt_d]
    ring
  have hterm1 : -(d : ℝ) / 2 * Real.log (1 - θ) ≤ r * w * (r + w) / (r + 2 * w) := by
    have hd2 : -(d : ℝ) / 2 * Real.log (1 - θ) = ((d : ℝ) / 2) * (-Real.log (1 - θ)) := by ring
    rw [hd2]
    refine (mul_le_mul_of_nonneg_left hlog_bound (by positivity)).trans_eq ?_
    rw [← hr_sq]
    field_simp
  have hterm2 : s * (√(c * (d : ℝ)) + t) ^ 2 = w * (r + √2 * w) ^ 2 / (r + 2 * w) := by
    have hsum : √(c * (d : ℝ)) + t = √c * (r + √2 * w) := by
      rw [hcd_eq, ht_eq, Real.sqrt_mul (by positivity)]
      ring
    rw [hsum, mul_pow, Real.sq_sqrt hc.le]
    dsimp [s, θ, r, w]
    field_simp
  have hdiff_le : r * w * (r + w) / (r + 2 * w) - w * (r + √2 * w) ^ 2 / (r + 2 * w) + w ^ 2 ≤
      0 := by
    have hid :
        r * w * (r + w) / (r + 2 * w) - w * (r + √2 * w) ^ 2 / (r + 2 * w) + w ^ 2 =
          2 * (1 - √2) * r * w ^ 2 / (r + 2 * w) := by
      have hsq2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      field_simp
      linear_combination -w ^ 3 * hsq2
    rw [hid]
    have hsqrt2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
    have hnum_nonpos : 2 * (1 - √2) * r * w ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two (by linarith))
          hr_pos.le)
        (sq_nonneg w)
    exact div_nonpos_of_nonpos_of_nonneg hnum_nonpos hden_pos.le
  dsimp [u] at hw_sq
  have hneg_u : -t ^ 2 / (2 * c) = -w ^ 2 := by rw [hw_sq]; ring
  linarith [hneg_u]

private lemma lintegral_exp_mul_sum_sq_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ ι} {c : ℝ≥0}
    (hZ : IsSubgaussianVec Z c μ) {s : ℝ} (hs : 0 ≤ s) (hcs : 2 * (c : ℝ) * s < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * ∑ j : ι, (Z ω j) ^ 2)) ∂μ ≤
      ENNReal.ofReal (Real.exp (-(Fintype.card ι : ℝ) / 2 * Real.log (1 - 2 * (c : ℝ) * s))) := by
  let ν : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  have hcoord_meas : ∀ j : ι, AEMeasurable (fun ω ↦ Z ω j) μ :=
    fun j ↦ (hZ.hasSubgaussianMGF_coord_euclideanSpace j).aemeasurable
  have hinner_pt : ∀ ω : Ω, ENNReal.ofReal (Real.exp (s * ∑ j : ι, (Z ω j) ^ 2)) =
      ∫⁻ g : ι → ℝ, ENNReal.ofReal (Real.exp (√(2 * s) * ∑ j : ι, g j * Z ω j)) ∂ν := by
    intro ω
    let Y : (ι → ℝ) → ℝ := fun g ↦ ∑ j : ι, g j * Z ω j
    have hY : HasLaw Y (gaussianReal 0 (‖Z ω‖₊ ^ 2)) ν :=
      hasLaw_dotProduct_pi_gaussianReal (Z ω)
    have hint_Y : Integrable (fun g : ι → ℝ ↦ Real.exp (√(2 * s) * Y g)) ν := by
      have hgauss : Integrable (fun x : ℝ ↦ Real.exp (√(2 * s) * x))
          (gaussianReal 0 (‖Z ω‖₊ ^ 2)) :=
        integrable_exp_mul_gaussianReal (√(2 * s))
      rw [← hY.map_eq] at hgauss
      exact (integrable_map_measure (by fun_prop) hY.aemeasurable).mp hgauss
    have hmgf_Y : mgf Y ν (√(2 * s)) = Real.exp (s * ∑ j : ι, (Z ω j) ^ 2) := by
      rw [mgf_gaussianReal hY (√(2 * s))]
      congr 1
      have hnorm : (‖Z ω‖ ^ 2 : ℝ) = ∑ j : ι, (Z ω j) ^ 2 := by
        have h := EuclideanSpace.norm_sq_eq (Z ω)
        simpa [Real.norm_eq_abs, sq_abs] using h
      push_cast
      rw [hnorm, Real.sq_sqrt (by positivity)]
      ring
    rw [← hmgf_Y, mgf, ofReal_integral_eq_lintegral_ofReal hint_Y
      (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  have hprod_meas : AEMeasurable
      (fun p : Ω × (ι → ℝ) ↦
        ENNReal.ofReal (Real.exp (√(2 * s) * ∑ j : ι, p.2 j * Z p.1 j))) (μ.prod ν) := by
    have hsum_meas : AEMeasurable
        (fun p : Ω × (ι → ℝ) ↦ ∑ j : ι, p.2 j * Z p.1 j) (μ.prod ν) := by
      refine Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      exact ((measurable_pi_apply j).comp measurable_snd).aemeasurable.mul
        ((hcoord_meas j).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    exact (measurable_const.mul (measurable_id)).comp_aemeasurable hsum_meas
      |>.exp.ennreal_ofReal
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (s * ∑ j : ι, (Z ω j) ^ 2)) ∂μ
      = ∫⁻ ω, ∫⁻ g : ι → ℝ,
          ENNReal.ofReal (Real.exp (√(2 * s) * ∑ j : ι, g j * Z ω j)) ∂ν ∂μ :=
        lintegral_congr hinner_pt
    _ = ∫⁻ g : ι → ℝ, ∫⁻ ω,
          ENNReal.ofReal (Real.exp (√(2 * s) * ∑ j : ι, g j * Z ω j)) ∂μ ∂ν :=
        lintegral_lintegral_swap hprod_meas
    _ ≤ ∫⁻ g : ι → ℝ, ENNReal.ofReal (Real.exp (∑ j : ι, (c : ℝ) * s * g j ^ 2)) ∂ν := by
        refine lintegral_mono fun g ↦ ?_
        let u : EuclideanSpace ℝ ι := WithLp.toLp 2 g
        have hu_sub := hZ.hasSubgaussianMGF_inner u
        have hdot_eq : ∀ ω, ∑ j : ι, g j * Z ω j = inner ℝ u (Z ω) := fun ω ↦ by
          simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
        simp_rw [hdot_eq]
        rw [← ofReal_integral_eq_lintegral_ofReal (hu_sub.integrable_exp_mul (√(2 * s)))
          (.of_forall fun _ ↦ (Real.exp_pos _).le)]
        refine ENNReal.ofReal_le_ofReal ((hu_sub.mgf_le (√(2 * s))).trans_eq ?_)
        congr 1
        have hunorm : ‖u‖ ^ 2 = ∑ j : ι, g j ^ 2 :=
          EuclideanSpace.real_norm_sq_eq u
        push_cast
        rw [hunorm, Real.sq_sqrt (by positivity), Finset.sum_mul (R := ℝ),
          div_eq_mul_inv, mul_assoc, Finset.sum_mul (R := ℝ)]
        refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
        ring
    _ = ENNReal.ofReal (Real.exp (-(Fintype.card ι : ℝ) / 2 * Real.log (1 - 2 * (c : ℝ) * s))) := by
        have hint_g : Integrable (fun g : ι → ℝ ↦ Real.exp (∑ j : ι, (c : ℝ) * s * g j ^ 2)) ν := by
          simpa [integrableExpSet, one_mul] using
            (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff
              (fun _ : ι ↦ (c : ℝ) * s) 1).mpr (fun _ ↦ by linarith)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ (Real.exp_pos _).le)]
        congr 1
        have hmgf_g : mgf (fun g : ι → ℝ ↦ ∑ j : ι, (c : ℝ) * s * g j ^ 2) ν 1 =
            ∏ _j : ι, (1 - 2 * (1 : ℝ) * ((c : ℝ) * s)) ^ (-1 / 2 : ℝ) :=
          TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal (fun _ ↦ by linarith)
        simp only [mgf, one_mul, mul_one] at hmgf_g
        rw [← mul_assoc] at hmgf_g
        rw [hmgf_g]
        have hpos : 0 < 1 - 2 * (c : ℝ) * s := by linarith
        have hterm : (1 - 2 * (c : ℝ) * s) ^ (-1 / 2 : ℝ) =
            Real.exp (-Real.log (1 - 2 * (c : ℝ) * s) / 2) := by
          rw [Real.rpow_def_of_pos hpos]
          ring_nf
        simp_rw [hterm]
        rw [← Real.exp_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring_nf

/-- **Hsu–Kakade–Zhang Euclidean norm tail inequality**: if $Z : \Omega \to \mathbb{R}^\iota$
(`Fintype ι`) is a $c$-sub-Gaussian random vector on a probability space with $c > 0$, then for
every $t \ge 0$,
$$
  \mu^{\mathrm{real}}\Bigl\{\omega \;\Big|\; \sqrt{c |\iota|} + t \le \|Z(\omega)\|_2\Bigr\}
  \le \exp\Bigl(-\frac{t^2}{2c}\Bigr).
$$ -/
theorem IsSubgaussianVec.measureReal_norm_ge_sqrt_add_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ ι} {c : ℝ≥0}
    (hZ : IsSubgaussianVec Z c μ) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | √((c : ℝ) * Fintype.card ι) + t ≤ ‖Z ω‖} ≤
      Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  have hc' : (0 : ℝ) < c := mod_cast hc
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hd0 | hd_pos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hd0
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq
        (by simp [probReal_univ])
    · have hempty : {ω | √((c : ℝ) * Fintype.card ι) + t ≤ ‖Z ω‖} = ∅ := by
        ext ω
        have hz0 : Z ω = 0 := Subsingleton.elim _ _
        simp [hz0, not_le_of_gt ht_pos]
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
  · set u : ℝ := t ^ 2 / (2 * (c : ℝ))
    set θ : ℝ := 2 * √u / (√(Fintype.card ι : ℝ) + 2 * √u)
    set s : ℝ := θ / (2 * (c : ℝ))
    obtain ⟨_, _, hs0, h2cs, hexp_le⟩ := hkz_exponent_le hd_pos hc' ht
    have h1θ_eq : 1 - 2 * (c : ℝ) * s = 1 - θ := by
      dsimp [s]
      field_simp
    let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (s * ∑ j : ι, (Z ω j) ^ 2))
    have hf_meas : AEMeasurable f μ :=
      (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        (hZ.hasSubgaussianMGF_coord_euclideanSpace j).aemeasurable.pow_const 2).const_mul s
        |>.exp.ennreal_ofReal
    set τ : ℝ := √((c : ℝ) * Fintype.card ι) + t
    have hτ_nonneg : 0 ≤ τ := by positivity
    have hsub : {ω | τ ≤ ‖Z ω‖} ⊆ {ω | ENNReal.ofReal (Real.exp (s * τ ^ 2)) ≤ f ω} := by
      intro ω hω
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hs0))
      have hsq : τ ^ 2 ≤ ‖Z ω‖ ^ 2 := pow_le_pow_left₀ hτ_nonneg hω 2
      have hnorm : ‖Z ω‖ ^ 2 = ∑ j : ι, (Z ω j) ^ 2 := by
        have h := EuclideanSpace.norm_sq_eq (Z ω)
        simpa [Real.norm_eq_abs, sq_abs] using h
      exact hnorm ▸ hsq
    have hmarkov : ENNReal.ofReal (Real.exp (s * τ ^ 2)) * μ {ω | τ ≤ ‖Z ω‖} ≤
        ENNReal.ofReal (Real.exp (-(Fintype.card ι : ℝ) / 2 * Real.log (1 - θ))) := by
      calc ENNReal.ofReal (Real.exp (s * τ ^ 2)) * μ {ω | τ ≤ ‖Z ω‖}
          ≤ ENNReal.ofReal (Real.exp (s * τ ^ 2)) *
              μ {ω | ENNReal.ofReal (Real.exp (s * τ ^ 2)) ≤ f ω} :=
            mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
        _ ≤ ∫⁻ ω, f ω ∂μ := mul_meas_ge_le_lintegral₀ hf_meas _
        _ ≤ ENNReal.ofReal (Real.exp (-(Fintype.card ι : ℝ) / 2 * Real.log (1 - θ))) :=
            h1θ_eq ▸ lintegral_exp_mul_sum_sq_le hZ hs0 h2cs
    have hreal_prod : Real.exp (s * τ ^ 2) * μ.real {ω | τ ≤ ‖Z ω‖} ≤
        Real.exp (-(Fintype.card ι : ℝ) / 2 * Real.log (1 - θ)) := by
      have hle' : ENNReal.ofReal (Real.exp (s * τ ^ 2) * μ.real {ω | τ ≤ ‖Z ω‖}) ≤
          ENNReal.ofReal (Real.exp (-(Fintype.card ι : ℝ) / 2 * Real.log (1 - θ))) := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact hmarkov
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hle'
    have hdiv : μ.real {ω | τ ≤ ‖Z ω‖} ≤
        Real.exp (-(Fintype.card ι : ℝ) / 2 * Real.log (1 - θ) - s * τ ^ 2) := by
      rw [Real.exp_sub, div_eq_inv_mul, le_inv_mul_iff₀ (Real.exp_pos _)]
      exact hreal_prod
    refine hdiv.trans (Real.exp_le_exp.mpr ?_)
    dsimp only [s, θ, u]
    exact hexp_le

/-- **Hsu–Kakade–Zhang Euclidean norm tail inequality for independent coordinates**: if
$(X_i)_{i \in \iota}$ (`Fintype ι`) are mutually independent $c$-sub-Gaussian random variables on a
probability space with $c > 0$, then for every $t \ge 0$,
$$
  \mu^{\mathrm{real}}\Bigl\{\omega \;\Big|\; \sqrt{c |\iota|} + t \le
    \|(X_i(\omega))_{i \in \iota}\|_2\Bigr\}
  \le \exp\Bigl(-\frac{t^2}{2c}\Bigr).
$$ -/
theorem measureReal_norm_ge_sqrt_add_le_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hindep : iIndepFun X μ) {c : ℝ≥0}
    (hX : ∀ i, HasSubgaussianMGF (X i) c μ) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | √((c : ℝ) * Fintype.card ι) + t ≤ ‖WithLp.toLp 2 (fun i ↦ X i ω)‖} ≤
      Real.exp (-t ^ 2 / (2 * (c : ℝ))) :=
  (isSubgaussianVec_euclideanSpace_of_iIndepFun hindep hX).measureReal_norm_ge_sqrt_add_le hc ht

end NormTail

end ProbabilityTheory
