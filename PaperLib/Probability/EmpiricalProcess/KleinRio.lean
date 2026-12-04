module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.EmpiricalProcess.Bousquet

/-!
# Klein–Rio, Massart Lower-Tail, and Einmahl–Li Empirical Concentration Inequalities

Two-sided Klein–Rio concentration inequalities for suprema of sums of independent, bounded,
centered random variables:
$$Z = \sup_{j \in \iota} \sum_{i = 1}^n f_j(X_i), \qquad
  Z_{\mathrm{abs}} = \sup_{j \in \iota} \Bigl|\sum_{i = 1}^n f_j(X_i)\Bigr|, \qquad
  \sigma^2 = \sup_{j \in \iota} \sum_{i = 1}^n \mathbb{E}[f_j(X_i)^2],$$
together with Massart's lower-tail empirical concentration inequality and the Einmahl–Li /
Adamczak sub-Gaussian plus exponential split with explicit constant
$C(\eta, \delta) = (1 + \delta^{-1})(3 + 2\eta^{-1})$.

Builds on `PaperLib.Probability.EmpiricalProcess.Bousquet`, which provides the one-step
master variance bound, finite-product dual entropy induction, and Bousquet's upper-tail
inequality.

## Main declarations

- `ProbabilityTheory.measureReal_iSup_sum_ge_le_kleinRio`,
  `ProbabilityTheory.measureReal_iSup_sum_le_le_kleinRio`,
  `ProbabilityTheory.measureReal_iSup_abs_sum_ge_le_kleinRio`,
  `ProbabilityTheory.measureReal_iSup_abs_sum_le_le_kleinRio`: Klein–Rio's upper and lower tail
  empirical concentration inequalities with linear term $3 a t$.
- `ProbabilityTheory.measureReal_iSup_abs_sum_le_le_massart`: Massart's lower-tail empirical
  concentration inequality with explicit constants $K_3 = 5.4$ and $K_4(\eta) = 2.5 + 43.2/\eta$.
- `ProbabilityTheory.measureReal_iSup_sum_ge_le_subgaussian_add_exp`,
  `ProbabilityTheory.measureReal_iSup_sum_le_le_subgaussian_add_exp`,
  `ProbabilityTheory.measureReal_iSup_abs_sum_ge_le_subgaussian_add_exp`,
  `ProbabilityTheory.measureReal_iSup_abs_sum_le_le_subgaussian_add_exp`: Einmahl–Li / Adamczak
  sub-Gaussian plus exponential split with explicit constant
  $C(\eta, \delta) = (1 + \delta^{-1})(3 + 2\eta^{-1})$.
-/

open MeasureTheory Real Set Filter
open scoped Topology BigOperators

namespace ProbabilityTheory

public section

/-! ### Elementary `bennettPhi` bounds for the lower tail -/

private lemma one_sub_div_three_mul_bennettPhi_le {u : ℝ} (hu : 0 ≤ u) :
    (1 - u / 3) * bennettPhi u ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ 1 + (2 / 3) * x + (1 / 6) * x ^ 2 - (1 - x / 3) * Real.exp x
  let g' : ℝ → ℝ := fun x ↦ 2 / 3 + x / 3 - (2 / 3 - x / 3) * Real.exp x
  have hg' : ∀ x, HasDerivAt g (g' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + 2 / 3 * t + 1 / 6 * t ^ 2) (2 / 3 + x / 3) x := by
      convert ((((hasDerivAt_id x).const_mul (2 / 3 : ℝ)).const_add 1).add
        ((hasDerivAt_pow 2 x).const_mul (1 / 6 : ℝ))) using 1 <;> [ (ext t; simp); (simp; ring) ]
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t / 3) * Real.exp t)
        ((2 / 3 - x / 3) * Real.exp x) x := by
      convert (((hasDerivAt_id x).div_const (3 : ℝ)).const_sub 1).mul
        (Real.hasDerivAt_exp x) using 1 <;> [ (ext t; simp); (simp; ring) ]
    exact h1.sub h2
  have hg'' : ∀ x, HasDerivAt g' ((1 / 3) * (1 - (1 - x) * Real.exp x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 / 3 + t / 3) (1 / 3) x := by
      simpa [id_eq] using ((hasDerivAt_id x).div_const (3 : ℝ)).const_add (2 / 3 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ (2 / 3 - t / 3) * Real.exp t)
        ((1 / 3 - x / 3) * Real.exp x) x := by
      convert (((hasDerivAt_id x).div_const (3 : ℝ)).const_sub (2 / 3 : ℝ)).mul
        (Real.hasDerivAt_exp x) using 1 <;> [ (ext t; simp); (simp; ring) ]
    convert h1.sub h2 using 1; ring
  have hg'_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ g' x := fun x hx ↦ by
    have hmono : MonotoneOn g' (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hg'' y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hg'' y).differentiableAt.differentiableWithinAt) fun y _ ↦ by
        rw [(hg'' y).deriv]
        have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
        rw [← Real.exp_add] at hmul; simp [add_comm] at hmul; linarith
    exact (show g' 0 = 0 by simp [g']) ▸ hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx
  have hg_mono : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ ↦ (hg' y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hg' y).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ by rw [(hg' y).deriv]; exact hg'_nonneg y (interior_subset hy))
  have hgu : 0 ≤ g u :=
    (show g 0 = 0 by simp [g]) ▸ hg_mono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hu hu
  rw [bennettPhi_def]; dsimp only [g] at hgu; linarith

private lemma bennettPhi_two_mul_div_four_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 2) :
    bennettPhi (2 * lam) / 4 ≤ lam ^ 2 / (2 * (1 - 2 / 3 * lam)) := by
  have hpos : 0 < 1 - 2 / 3 * lam := by linarith
  have h := one_sub_div_three_mul_bennettPhi_le (u := 2 * lam) (by linarith)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith

private lemma bennettPhi_two_mul_div_four_div_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 2) :
    bennettPhi (2 * lam) / 4 / lam ≤ 1 / 2 := by
  have h := bennettPhi_two_mul_div_four_le h0.le h1
  have hpos : 0 < 1 - 2 / 3 * lam := by linarith
  rw [div_le_iff₀ h0]
  have h2 : lam ^ 2 / (2 * (1 - 2 / 3 * lam)) ≤ (1 / 2) * lam := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

private lemma kleinRio_lower_rate_le {v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t) :
    let lam := t / (v + 2 * t)
    t ^ 2 / (2 * v + 3 * t) ≤ lam * t - v * (bennettPhi (2 * lam) / 4) := by
  intro lam
  have hvt : 0 < v + 2 * t := by linarith
  have hphi := bennettPhi_two_mul_div_four_le (lam := lam) (by positivity)
    (by rw [div_le_iff₀ hvt]; linarith)
  have h3 : 1 - 2 / 3 * lam = (v + 4 / 3 * t) / (v + 2 * t) := by
    dsimp only [lam]; field_simp [hvt.ne']; ring
  have hstep : t ^ 2 / (2 * v + 3 * t) ≤ lam * t - v * (lam ^ 2 / (2 * (1 - 2 / 3 * lam))) := by
    have hden1 : 0 < 2 * v + 3 * t := by linarith
    have h4 : 0 < v + 4 / 3 * t := by linarith
    rw [h3]; dsimp only [lam]; field_simp [hvt.ne', hden1.ne', h4.ne']; nlinarith
  nlinarith

/-! ### Local measurability and integrability helpers -/

private lemma measurable_finset_sup' {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) (hJ : J.Nonempty) {h : ι → S → ℝ} (hh : ∀ j ∈ J, Measurable (h j)) :
    Measurable (fun x ↦ J.sup' hJ (fun j ↦ h j x)) := by
  convert Finset.measurable_sup' (s := J) hJ (f := h) hh using 1; ext x; simp [Finset.sup'_apply]

private lemma measurable_piecewise_finset {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) {k : S → ι} (hk_mem : ∀ x, k x ∈ J)
    (hk_meas : ∀ j ∈ J, MeasurableSet {x | k x = j})
    {g : ι → S → ℝ} (hg : ∀ j ∈ J, Measurable (g j)) :
    Measurable (fun x ↦ g (k x) x) := by
  classical
  have heq : (fun x ↦ g (k x) x) =
      fun x ↦ ∑ j ∈ J, Set.indicator {y | k y = j} (g j) x := by
    ext x; rw [Finset.sum_eq_single (k x)]
    · simp
    · intro j _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro h; exact absurd (hk_mem x) h
  rw [heq]
  exact Finset.measurable_sum J (fun j hj ↦ (hg j hj).indicator (hk_meas j hj))

private lemma abs_finset_sup'_le {S ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    {h : ι → S → ℝ} {b : ι → ℝ} (hb : ∀ j ∈ J, ∀ x, |h j x| ≤ b j) (x : S) :
    |J.sup' hJ (fun j ↦ h j x)| ≤ J.sup' hJ b := by
  obtain ⟨j₀, hj₀, h_eq⟩ := Finset.exists_mem_eq_sup' hJ (fun j ↦ h j x)
  rw [h_eq]; exact (hb j₀ hj₀ x).trans (Finset.le_sup' b hj₀)

private lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)

private lemma abs_sum_le_mul_card {n : ℕ} {g : Fin n → ℝ} {a : ℝ} (hg : ∀ i, |g i| ≤ a) :
    |∑ i, g i| ≤ (n : ℝ) * a :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ hg i).trans (by simp)

private lemma abs_sum_le_card {S : Type*} {n : ℕ} {g : S → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (x : Fin n → S) : |∑ i, g (x i)| ≤ n := by
  simpa using abs_sum_le_mul_card (g := fun i ↦ g (x i)) (a := 1) fun i ↦ hg (x i)

private lemma integrable_finset_sup'_affine {S ι : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] (J : Finset ι) (hJ : J.Nonempty)
    {c : ι → ℝ} {β B : ℝ} {g : ι → S → ℝ}
    (hg : ∀ j ∈ J, Measurable (g j)) (hB : ∀ j ∈ J, ∀ x, |g j x| ≤ B) :
    Integrable (fun x ↦ J.sup' hJ (fun j ↦ c j + β * g j x)) μ :=
  integrable_of_abs_le
    (measurable_finset_sup' J hJ fun j hj ↦ measurable_const.add (measurable_const.mul (hg j hj)))
    (abs_finset_sup'_le J hJ (b := fun j ↦ |c j| + |β| * B) fun j hj x ↦ by
      have h1 := abs_add_le (c j) (β * g j x)
      rw [abs_mul] at h1; nlinarith [hB j hj x, abs_nonneg β])

private lemma mul_finset_sup' {ι : Type*} (J : Finset ι) (hJ : J.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (g : ι → ℝ) : c * J.sup' hJ g = J.sup' hJ (fun j ↦ c * g j) :=
  le_antisymm
    (by obtain ⟨j₀, hj₀, h⟩ := Finset.exists_mem_eq_sup' hJ g
        rw [h]; exact Finset.le_sup' (fun j ↦ c * g j) hj₀)
    (Finset.sup'_le hJ _ fun j hj ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' g hj) hc)

/-! ### One-step lower MGF bound and finite-index Klein–Rio lower tail -/

private lemma one_step_lower_mgf {S ι : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] (J : Finset ι) (hJ : J.Nonempty)
    {s : ι → ℝ} {f : ι → S → ℝ} (hf : ∀ j ∈ J, Measurable (f j))
    (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ 1) (hmean : ∀ j ∈ J, ∫ x, f j x ∂μ = 0)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    let v : ι → ℝ := fun j ↦ ∫ x, (f j x) ^ 2 ∂μ
    let d₁ : ℝ := (bennettPhi (2 * lam) / 4) / lam
    let d₂ : ℝ := 1 - 2 * d₁
    Real.log (∫ x, Real.exp (-(lam * J.sup' hJ (fun j ↦ s j + f j x))) ∂μ) ≤
      lam * (-∫ x, J.sup' hJ (fun j ↦ s j - d₁ * v j + d₂ * f j x) ∂μ) := by
  classical
  intro v d₁ d₂
  let Y : S → ℝ := fun x ↦ J.sup' hJ (fun j ↦ s j + f j x)
  let W : S → ℝ := fun x ↦ J.sup' hJ (fun j ↦ s j - d₁ * v j + d₂ * f j x)
  obtain ⟨k, hk_mem, hk_meas, hk_eq⟩ := exists_measurable_finset_argmax J hJ
    (h := fun j x ↦ s j - d₁ * v j + d₂ * f j x)
    (fun j hj ↦ (measurable_const.sub measurable_const).add (measurable_const.mul (hf j hj)))
  let M : ℝ := J.sup' hJ (fun j ↦ |s j| + 1)
  have hY_meas : Measurable Y :=
    measurable_finset_sup' J hJ (fun j hj ↦ measurable_const.add (hf j hj))
  have hY_bdd : ∀ x, |Y x| ≤ M :=
    abs_finset_sup'_le J hJ (b := fun j ↦ |s j| + 1) fun j hj x ↦ by
      linarith [abs_add_le (s j) (f j x), hbound j hj x]
  have hY_int : Integrable Y μ := integrable_of_abs_le hY_meas hY_bdd
  have hW_int : Integrable W μ :=
    integrable_finset_sup'_affine (c := fun j ↦ s j - d₁ * v j) (β := d₂) J hJ hf hbound
  let c : ℝ := ∫ y, Y y ∂μ
  have hc_sub_Y_le : ∀ x, c - Y x ≤ 2 := fun x ↦ by
    obtain ⟨j₀, hj₀, hM_eq⟩ := Finset.exists_mem_eq_sup' hJ s
    have hc_le : c ≤ s j₀ + 1 := by
      simpa [c] using integral_mono hY_int (integrable_const (s j₀ + 1)) fun y ↦
        Finset.sup'_le hJ _ fun j hj ↦ by
          have hsj : s j ≤ s j₀ := hM_eq.symm ▸ Finset.le_sup' s hj
          linarith [(abs_le.mp (hbound j hj y)).2]
    linarith [Finset.le_sup' (fun j ↦ s j + f j x) hj₀, (abs_le.mp (hbound j₀ hj₀ x)).1]
  have hd₁_nonneg : 0 ≤ d₁ := div_nonneg (div_nonneg (bennettPhi_nonneg _) (by norm_num)) hlam0.le
  have hd₁_le : d₁ ≤ 1 / 2 := bennettPhi_two_mul_div_four_div_le hlam0 hlam1
  let Δ : S → ℝ := fun x ↦ Y x - (s (k x) + f (k x) x)
  have hvar := integral_sq_finset_sup'_sub_le (s := s) J hJ hf hbound hmean hk_mem hk_meas
  have hvk_int : Integrable (fun x ↦ ∫ y, (f (k x) y) ^ 2 ∂μ) μ :=
    integrable_of_abs_le
      (measurable_piecewise_finset J hk_mem hk_meas (g := fun j _ ↦ ∫ y, (f j y) ^ 2 ∂μ)
        (fun j _ ↦ measurable_const)) (C := 1) fun x ↦ by
        rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        have hf2 : Integrable (fun y ↦ (f (k x) y) ^ 2) μ :=
          integrable_of_abs_le ((hf _ (hk_mem x)).pow_const 2) (C := 1) fun y ↦ by
            rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [abs_le.mp (hbound _ (hk_mem x) y)]
        simpa using integral_mono hf2 (integrable_const (1 : ℝ)) fun y ↦ by
          nlinarith [abs_le.mp (hbound _ (hk_mem x) y)]
  have hfk_int : Integrable (fun x ↦ f (k x) x) μ :=
    integrable_of_abs_le (measurable_piecewise_finset J hk_mem hk_meas hf)
      (fun x ↦ hbound (k x) (hk_mem x) x)
  have hvf_int : Integrable (fun x ↦ v (k x) + 2 * f (k x) x) μ := hvk_int.add (hfk_int.const_mul 2)
  have hsk_int : Integrable (fun x ↦ s (k x)) μ :=
    integrable_of_abs_le
      (measurable_piecewise_finset J hk_mem hk_meas (fun j _ ↦ measurable_const (a := s j)))
      (C := M) fun x ↦ (show |s (k x)| ≤ |s (k x)| + 1 by linarith).trans
        (Finset.le_sup' (fun j ↦ |s j| + 1) (hk_mem x))
  have hΔ_int : Integrable Δ μ := hY_int.sub (hsk_int.add hfk_int)
  have hd₁_var_le : d₁ * ∫ x, (Y x - c) ^ 2 ∂μ ≤ c - ∫ x, W x ∂μ := by
    have h1 := mul_le_mul_of_nonneg_left hvar hd₁_nonneg
    have hΔ0 : 0 ≤ ∫ x, Δ x ∂μ := integral_nonneg fun x ↦
      sub_nonneg.mpr (Finset.le_sup' (fun j ↦ s j + f j x) (hk_mem x))
    have h3 : c - ∫ x, W x ∂μ = (∫ x, Δ x ∂μ) + d₁ * ∫ x, (v (k x) + 2 * f (k x) x) ∂μ := by
      rw [← integral_sub hY_int hW_int,
        show (fun x ↦ Y x - W x) = fun x ↦ Δ x + d₁ * (v (k x) + 2 * f (k x) x) from
          funext fun x ↦ by dsimp only [W, Δ, d₂]; rw [← hk_eq x]; ring]
      exact (integral_add hΔ_int (hvf_int.const_mul d₁)).trans (by rw [integral_const_mul])
    nlinarith
  have hcY0 : ∫ x, (c - Y x) ∂μ = 0 := by
    rw [integral_sub (integrable_const c) hY_int, integral_const, probReal_univ, one_smul]
    simp [Y, c]
  have hlogD : Real.log (∫ x, Real.exp (lam * (c - Y x)) ∂μ) ≤
      (bennettPhi (2 * lam) / 4) * ∫ x, (Y x - c) ^ 2 ∂μ := by
    have h := log_integral_exp_centered_le_bennettPhi (μ := μ) (D := fun x ↦ c - Y x)
      (measurable_const.sub hY_meas) (B := |c| + M)
      (fun x ↦ by linarith [abs_sub c (Y x), hY_bdd x]) hcY0 (b := 2) (by norm_num) hlam0.le
      hc_sub_Y_le
    rw [show lam * 2 = 2 * lam by ring, show (2 : ℝ) ^ 2 = 4 by norm_num,
      show (fun x ↦ (c - Y x) ^ 2) = fun x ↦ (Y x - c) ^ 2 from funext fun x ↦ by ring] at h
    exact h
  have hlog_eq : Real.log (∫ x, Real.exp (lam * (c - Y x)) ∂μ) =
      lam * c + Real.log (∫ x, Real.exp (-(lam * Y x)) ∂μ) := by
    have h := log_integral_exp_sub_const (μ := μ) hY_meas hY_bdd (-lam) c
    rw [show (fun x ↦ Real.exp ((-lam) * (Y x - c))) = fun x ↦ Real.exp (lam * (c - Y x)) from
        funext fun x ↦ by congr 1; ring,
      show (fun x ↦ Real.exp ((-lam) * Y x)) = fun x ↦ Real.exp (-(lam * Y x)) from
        funext fun x ↦ by congr 1; ring] at h
    linarith
  have hstep := mul_le_mul_of_nonneg_left hd₁_var_le hlam0.le
  rw [← mul_assoc, mul_div_cancel₀ _ hlam0.ne'] at hstep; linarith

private lemma kleinRio_lower_finset_pi {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) (hJ : J.Nonempty) {f : ι → S → ℝ}
    (hf : ∀ j ∈ J, Measurable (f j)) (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ 1)
    {n : ℕ} (μ : Fin n → Measure S) [∀ i, IsProbabilityMeasure (μ i)]
    (hmean : ∀ j ∈ J, ∀ i, ∫ x, f j x ∂(μ i) = 0) {t : ℝ} (ht : 0 ≤ t) :
    let P := Measure.pi μ
    let Z : (Fin n → S) → ℝ := fun x ↦ J.sup' hJ (fun j ↦ ∑ i, f j (x i))
    let σsq : ℝ := J.sup' hJ (fun j ↦ ∑ i, ∫ z, (f j z) ^ 2 ∂(μ i))
    P.real {x | Z x ≤ ∫ y, Z y ∂P - t} ≤
      Real.exp (-(t ^ 2 / (2 * (σsq + 2 * ∫ y, Z y ∂P) + 3 * t))) := by
  intro P Z σsq
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  have hZ_meas : Measurable Z := measurable_finset_sup' J hJ fun j hj ↦
    Finset.measurable_sum _ fun i _ ↦ (hf j hj).comp (measurable_pi_apply i)
  have hZ_bdd : ∀ x, |Z x| ≤ n := fun x ↦ by
    simpa [Finset.sup'_const] using
      abs_finset_sup'_le J hJ (fun j hj y ↦ abs_sum_le_card (hbound j hj) y) x
  have hZ_int : Integrable Z P := integrable_of_abs_le hZ_meas hZ_bdd
  have hσ_nonneg : 0 ≤ σsq := by
    obtain ⟨j₀, hj₀⟩ := hJ
    exact (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans
      (Finset.le_sup' (fun j ↦ ∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) hj₀)
  have hEZ_nonneg : 0 ≤ ∫ y, Z y ∂P := by
    obtain ⟨j₀, hj₀⟩ := hJ
    have hcoord : ∀ i : Fin n, Integrable (fun x : Fin n → S ↦ f j₀ (x i)) P := fun i ↦
      integrable_of_abs_le ((hf j₀ hj₀).comp (measurable_pi_apply i)) (fun x ↦ hbound j₀ hj₀ (x i))
    have hsum0 : ∫ x, (∑ i, f j₀ (x i)) ∂P = 0 := by
      rw [integral_finsetSum _ fun i _ ↦ hcoord i]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hmp := measurePreserving_eval μ i
      rw [← hmean j₀ hj₀ i, ← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable (hf j₀ hj₀).aestronglyMeasurable]
    linarith [integral_mono (integrable_finsetSum _ fun i _ ↦ hcoord i) hZ_int
      (fun x ↦ Finset.le_sup' (fun j ↦ ∑ i, f j (x i)) hj₀)]
  let v : ℝ := σsq + 2 * ∫ y, Z y ∂P
  have hv_nonneg : 0 ≤ v := by linarith
  let lam : ℝ := t / (v + 2 * t)
  have hvt : 0 < v + 2 * t := by linarith
  have hlam0 : 0 < lam := div_pos ht_pos hvt
  have hlam1 : lam ≤ 1 / 2 := by rw [div_le_iff₀ hvt]; linarith
  let d₁ : ℝ := (bennettPhi (2 * lam) / 4) / lam
  let d₂ : ℝ := 1 - 2 * d₁
  have hd₁_nonneg : 0 ≤ d₁ := div_nonneg (div_nonneg (bennettPhi_nonneg _) (by norm_num)) hlam0.le
  have hd₂_nonneg : 0 ≤ d₂ := by linarith [bennettPhi_two_mul_div_four_div_le hlam0 hlam1]
  have hdual := gibbs_dual_mgf_finset_sup'_sum_pi J hJ hf hbound μ (γ := -lam) (α := -d₁) (β := d₂)
    (fun i s ↦ by
      have h1 := one_step_lower_mgf (s := s) J hJ hf hbound (fun j hj ↦ hmean j hj i) hlam0 hlam1
      simpa [neg_mul, mul_neg, sub_eq_add_neg, d₁, d₂] using h1)
  have hrhs_ge : d₂ * ∫ y, Z y ∂P - d₁ * σsq ≤
      ∫ x, J.sup' hJ (fun j ↦ (-d₁) * (∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) + d₂ * ∑ i, f j (x i)) ∂P := by
    have h1_int := integrable_finset_sup'_affine (μ := P)
      (c := fun j ↦ (-d₁) * ∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) (β := d₂) (B := n) J hJ
      (fun j hj ↦ Finset.measurable_sum _ fun i _ ↦ (hf j hj).comp (measurable_pi_apply i))
      (fun j hj x ↦ abs_sum_le_card (hbound j hj) x)
    have h2 : ∫ x, (d₂ * Z x - d₁ * σsq) ∂P ≤
        ∫ x, J.sup' hJ (fun j ↦ (-d₁) * (∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) + d₂ * ∑ i, f j (x i)) ∂P :=
      integral_mono ((hZ_int.const_mul d₂).sub (integrable_const (d₁ * σsq))) h1_int fun x ↦ by
        obtain ⟨j₀, hj₀, hZ_eq⟩ := Finset.exists_mem_eq_sup' hJ (fun j ↦ ∑ i, f j (x i))
        have hvj := Finset.le_sup' (fun j ↦ ∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) hj₀
        exact (show d₂ * Z x - d₁ * σsq ≤
          (-d₁) * (∑ i, ∫ z, (f j₀ z) ^ 2 ∂(μ i)) + d₂ * ∑ i, f j₀ (x i) by
            dsimp only [Z]; rw [hZ_eq]; nlinarith).trans
          (Finset.le_sup' (fun j ↦
            (-d₁) * (∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) + d₂ * ∑ i, f j (x i)) hj₀)
    rw [integral_sub (hZ_int.const_mul d₂) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at h2
    exact h2
  have hmgf : Real.log (∫ x, Real.exp (lam * (∫ y, Z y ∂P - Z x)) ∂P) ≤
      v * (bennettPhi (2 * lam) / 4) := by
    have hshift := log_integral_exp_sub_const (μ := P) hZ_meas hZ_bdd (-lam) (∫ y, Z y ∂P)
    have hrew : (fun x ↦ Real.exp ((-lam) * (Z x - ∫ y, Z y ∂P))) =
        fun x ↦ Real.exp (lam * (∫ y, Z y ∂P - Z x)) := funext fun x ↦ by congr 1; ring
    rw [hrew] at hshift
    have hstep := mul_le_mul_of_nonneg_left hrhs_ge hlam0.le
    have hcalc : lam * ∫ y, Z y ∂P + (-lam) * (d₂ * ∫ y, Z y ∂P - d₁ * σsq) =
        v * (bennettPhi (2 * lam) / 4) := by
      dsimp only [v, d₂]
      calc lam * ∫ y, Z y ∂P + (-lam) * ((1 - 2 * d₁) * ∫ y, Z y ∂P - d₁ * σsq)
          = (lam * d₁) * (σsq + 2 * ∫ y, Z y ∂P) := by ring
        _ = (σsq + 2 * ∫ y, Z y ∂P) * (bennettPhi (2 * lam) / 4) := by
            rw [mul_div_cancel₀ _ hlam0.ne']; ring
    linarith
  have hset : {x | Z x ≤ ∫ y, Z y ∂P - t} = {x | t ≤ ∫ y, Z y ∂P - Z x} := by
    ext x; change Z x ≤ ∫ y, Z y ∂P - t ↔ t ≤ ∫ y, Z y ∂P - Z x
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset]
  have hm := measureReal_ge_le_exp_of_log_mgf (μ := P) (Y := fun x ↦ ∫ y, Z y ∂P - Z x) (u := t)
    (B := |∫ y, Z y ∂P| + (n : ℝ)) (measurable_const.sub hZ_meas)
    (fun x ↦ by linarith [abs_sub (∫ y, Z y ∂P) (Z x), hZ_bdd x]) hlam0 hmgf
  exact hm.trans (Real.exp_le_exp.mpr (by linarith [kleinRio_lower_rate_le hv_nonneg ht_pos]))

private lemma finset_kleinRio_lower_indep {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    (J : Finset ι) (hJ : J.Nonempty) {f : ι → S → ℝ}
    (hf : ∀ j ∈ J, Measurable (f j)) {a : ℝ} (ha : 0 ≤ a)
    (hbound : ∀ j ∈ J, ∀ x, |f j x| ≤ a) (hmean : ∀ j ∈ J, ∀ i, ∫ ω, f j (X i ω) ∂μ = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    let Z : Ω → ℝ := fun ω ↦ J.sup' hJ (fun j ↦ ∑ i, f j (X i ω))
    let σsq : ℝ := J.sup' hJ (fun j ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ)
    μ.real {ω | Z ω ≤ ∫ ω', Z ω' ∂μ - t} ≤
      Real.exp (-(t ^ 2 / (2 * (σsq + 2 * a * ∫ ω', Z ω' ∂μ) + 3 * a * t))) := by
  intro Z σsq
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hf0 : ∀ j ∈ J, ∀ x, f j x = 0 := fun j hj x ↦ abs_nonpos_iff.mp (hbound j hj x)
    have hZ0 : ∀ ω, Z ω = 0 := fun ω ↦ le_antisymm
      (Finset.sup'_le hJ _ fun j hj ↦ by simp [hf0 j hj])
      (by obtain ⟨j₀, hj₀⟩ := hJ
          exact (by simp [hf0 j₀ hj₀] : (0 : ℝ) ≤ ∑ i, f j₀ (X i ω)).trans
            (Finset.le_sup' (fun j ↦ ∑ i, f j (X i ω)) hj₀))
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · have hempty : {ω | Z ω ≤ ∫ ω', Z ω' ∂μ - t} = ∅ := by ext ω; simp [hZ0]; linarith
      rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  · let ν : Fin n → Measure S := fun i ↦ μ.map (X i)
    have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
      ⟨by rw [Measure.map_apply (hX i) MeasurableSet.univ, preimage_univ, measure_univ]⟩
    let Φ : Ω → (Fin n → S) := fun ω i ↦ X i ω
    have hmp : MeasurePreserving Φ μ (Measure.pi ν) :=
      ⟨measurable_pi_iff.mpr hX,
        (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)).mp h_indep⟩
    let g : ι → S → ℝ := fun j x ↦ f j x / a
    have hg_meas : ∀ j ∈ J, Measurable (g j) := fun j hj ↦ (hf j hj).div_const a
    have hg_bound : ∀ j ∈ J, ∀ x, |g j x| ≤ 1 := fun j hj x ↦ by
      dsimp only [g]; rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos]; exact hbound j hj x
    have hg_mean : ∀ j ∈ J, ∀ i, ∫ x, g j x ∂(ν i) = 0 := fun j hj i ↦ by
      dsimp only [ν, g]
      rw [integral_map (hX i).aemeasurable ((hf j hj).div_const a).aestronglyMeasurable,
        integral_div, hmean j hj i, zero_div]
    let Zg : (Fin n → S) → ℝ := fun x ↦ J.sup' hJ (fun j ↦ ∑ i, g j (x i))
    let σg : ℝ := J.sup' hJ (fun j ↦ ∑ i, ∫ z, (g j z) ^ 2 ∂(ν i))
    have hZg_meas : Measurable Zg := measurable_finset_sup' J hJ fun j hj ↦
      Finset.measurable_sum _ fun i _ ↦ (hg_meas j hj).comp (measurable_pi_apply i)
    have hZ_eq : ∀ ω, Z ω = a * Zg (Φ ω) := fun ω ↦ by
      dsimp only [Z, Zg, Φ, g]
      rw [mul_finset_sup' J hJ ha_pos.le]
      exact Finset.sup'_congr hJ rfl fun j _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (mul_div_cancel₀ _ ha_pos.ne').symm
    have hEZ_eq : ∫ ω', Z ω' ∂μ = a * ∫ y, Zg y ∂(Measure.pi ν) := by
      simp_rw [hZ_eq]
      rw [integral_const_mul, ← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable hZg_meas.aestronglyMeasurable]
    have hσ_eq : σsq = a ^ 2 * σg := by
      dsimp only [σsq, σg, g, ν]
      rw [mul_finset_sup' J hJ (sq_nonneg a)]
      exact Finset.sup'_congr hJ rfl fun j hj ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_map (hX i).aemeasurable
          (((hf j hj).div_const a).pow_const 2).aestronglyMeasurable,
          show (fun ω ↦ (f j (X i ω) / a) ^ 2) = fun ω ↦ (f j (X i ω)) ^ 2 / a ^ 2 from
            funext fun ω ↦ div_pow _ _ 2, integral_div,
          mul_div_cancel₀ _ (pow_ne_zero 2 ha_pos.ne')]
    have hlo := kleinRio_lower_finset_pi J hJ hg_meas hg_bound ν hg_mean (div_nonneg ht ha_pos.le)
    have hset_lo : {ω | Z ω ≤ ∫ ω', Z ω' ∂μ - t} =
        Φ ⁻¹' {x | Zg x ≤ ∫ y, Zg y ∂(Measure.pi ν) - t / a} := by
      ext ω; change Z ω ≤ ∫ ω', Z ω' ∂μ - t ↔ Zg (Φ ω) ≤ ∫ y, Zg y ∂(Measure.pi ν) - t / a
      rw [hZ_eq, hEZ_eq,
        show a * ∫ y, Zg y ∂Measure.pi ν - t = a * (∫ y, Zg y ∂Measure.pi ν - t / a) by
          rw [mul_sub, mul_div_cancel₀ _ ha_pos.ne'], mul_le_mul_iff_right₀ ha_pos]
    rw [hset_lo,
      hmp.measureReal_preimage (measurableSet_le hZg_meas measurable_const).nullMeasurableSet]
    have hexp_lo : (t / a) ^ 2 / (2 * (σg + 2 * ∫ y, Zg y ∂(Measure.pi ν)) + 3 * (t / a)) =
        t ^ 2 / (2 * (σsq + 2 * a * ∫ ω', Z ω' ∂μ) + 3 * a * t) := by
      rw [hσ_eq, hEZ_eq]; field_simp [ha_pos.ne']
    dsimp only at hlo
    change (Measure.pi ν).real {x | Zg x ≤ ∫ y, Zg y ∂(Measure.pi ν) - t / a} ≤
      Real.exp (-((t / a) ^ 2 /
        (2 * (σg + 2 * ∫ y, Zg y ∂(Measure.pi ν)) + 3 * (t / a)))) at hlo
    rwa [hexp_lo] at hlo

private lemma exp_bousquet_le_exp_kleinRio {σsq E a t : ℝ} (hσ : 0 ≤ σsq) (hE : 0 ≤ E)
    (ha : 0 ≤ a) (ht : 0 ≤ t) :
    Real.exp (-(t ^ 2 / (2 * (σsq + 2 * a * E) + (2 / 3) * a * t))) ≤
      Real.exp (-(t ^ 2 / (2 * (σsq + 2 * a * E) + 3 * a * t))) := by
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  by_cases hden : 0 < 2 * (σsq + 2 * a * E) + (2 / 3) * a * t
  · exact div_le_div_of_nonneg_left (sq_nonneg t) hden (by nlinarith)
  · have hden0 : 2 * (σsq + 2 * a * E) + (2 / 3) * a * t = 0 :=
      le_antisymm (not_lt.mp hden) (by positivity)
    have hden1 : 2 * (σsq + 2 * a * E) + 3 * a * t = 0 := by nlinarith [mul_nonneg ha ht]
    rw [hden0, hden1]

/-! ### Klein–Rio upper and lower tail inequalities -/

/-- **Klein–Rio upper-tail empirical concentration inequality**: for mutually independent measurable
`X : Fin n → Ω → S` and a countable nonempty class of centered measurable functions bounded by
`a ≥ 0`, the supremum `Z = ⨆ j, ∑ i, f j (X i)` satisfies the upper tail bound with linear
coefficient `3 * a * t`. -/
theorem measureReal_iSup_sum_ge_le_kleinRio {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    let Z : Ω → ℝ := fun ω ↦ ⨆ j, ∑ i, f j (X i ω)
    let σsq : ℝ := ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
    μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤
      Real.exp (-(t ^ 2 / (2 * (σsq + 2 * a * ∫ ω', Z ω' ∂μ) + 3 * a * t))) :=
  let ⟨hE, hσ⟩ := integral_iSup_sum_nonneg_and_var_nonneg hX hf hbound hmean
  (measureReal_iSup_sum_ge_le_bousquet hX h_indep hf ha hbound hmean ht).trans
    (exp_bousquet_le_exp_kleinRio hσ hE ha ht)

/-- **Klein–Rio lower-tail empirical concentration inequality**: for mutually independent measurable
`X : Fin n → Ω → S` and a countable nonempty class of centered measurable functions bounded by
`a ≥ 0`, the supremum `Z = ⨆ j, ∑ i, f j (X i)` satisfies the lower tail bound with linear
coefficient `3 * a * t`. -/
theorem measureReal_iSup_sum_le_le_kleinRio {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    let Z : Ω → ℝ := fun ω ↦ ⨆ j, ∑ i, f j (X i ω)
    let σsq : ℝ := ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
    μ.real {ω | Z ω ≤ ∫ ω', Z ω' ∂μ - t} ≤
      Real.exp (-(t ^ 2 / (2 * (σsq + 2 * a * ∫ ω', Z ω' ∂μ) + 3 * a * t))) := by
  classical
  intro Z σsq
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hZ0 : ∀ ω, Z ω = 0 := fun ω ↦ by
      have h0 : ∀ j, ∑ i, f j (X i ω) = 0 := fun j ↦
        Finset.sum_eq_zero fun i _ ↦ abs_nonpos_iff.mp (hbound j (X i ω))
      simp [Z, h0]
    have he : {ω | Z ω ≤ ∫ ω', Z ω' ∂μ - t} = ∅ := by ext ω; simp [hZ0]; linarith
    rw [he, measureReal_empty]; exact (Real.exp_pos _).le
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    let J : ℕ → Finset ι := fun k ↦ (Finset.range (k + 1)).image e
    have hJk : ∀ k, (J k).Nonempty := fun k ↦
      ⟨e 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩⟩
    have hJ_mono : Monotone J := fun _ _ h ↦
      Finset.image_subset_image (Finset.range_mono (by omega))
    let Zk : ℕ → Ω → ℝ := fun k ω ↦ (J k).sup' (hJk k) (fun j ↦ ∑ i, f j (X i ω))
    let σk : ℕ → ℝ := fun k ↦ (J k).sup' (hJk k) (fun j ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ)
    have hsum_bdd : ∀ ω j, |∑ i, f j (X i ω)| ≤ (n : ℝ) * a := fun ω j ↦
      abs_sum_le_mul_card (g := fun i ↦ f j (X i ω)) (a := a) fun i ↦ hbound j (X i ω)
    have hZ_bddAbove : ∀ ω, BddAbove (range fun j ↦ ∑ i, f j (X i ω)) := fun ω ↦
      ⟨(n : ℝ) * a, by rintro _ ⟨j, rfl⟩; exact (le_abs_self _).trans (hsum_bdd ω j)⟩
    have hvar_le : ∀ j i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ ≤ a ^ 2 := fun j i ↦ by
      calc ∫ ω, (f j (X i ω)) ^ 2 ∂μ
          ≤ ∫ _, a ^ 2 ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            (integrable_const _) (ae_of_all _ fun ω ↦ by
              change (f j (X i ω)) ^ 2 ≤ a ^ 2
              rw [← sq_abs (f j (X i ω))]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound j _) 2)
        _ = a ^ 2 := by simp
    have hσ_bddAbove : BddAbove (range fun j ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) :=
      ⟨(n : ℝ) * a ^ 2, by
        rintro _ ⟨j, rfl⟩; exact (Finset.sum_le_sum fun i _ ↦ hvar_le j i).trans_eq (by simp)⟩
    have hZk_mono : ∀ ω, Monotone (fun k ↦ Zk k ω) := fun ω _ _ h ↦ Finset.sup'_mono _ (hJ_mono h) _
    have hZk_le : ∀ ω k, Zk k ω ≤ Z ω := fun ω k ↦
      Finset.sup'_le _ _ fun j _ ↦ le_ciSup (hZ_bddAbove ω) j
    have hZk_tendsto : ∀ ω, Tendsto (fun k ↦ Zk k ω) atTop (nhds (Z ω)) := fun ω ↦ by
      have hsup : ⨆ k, Zk k ω = Z ω := le_antisymm (ciSup_le fun k ↦ hZk_le ω k)
        (ciSup_le fun j ↦ by
          obtain ⟨k, rfl⟩ := he j
          exact (Finset.le_sup' (fun j ↦ ∑ i, f j (X i ω))
            (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)).trans
            (le_ciSup ⟨Z ω, by rintro _ ⟨m, rfl⟩; exact hZk_le ω m⟩ k))
      rw [← hsup]
      exact tendsto_atTop_ciSup (hZk_mono ω) ⟨Z ω, by rintro _ ⟨m, rfl⟩; exact hZk_le ω m⟩
    have hZk_meas : ∀ k, Measurable (Zk k) := fun k ↦
      measurable_finset_sup' (J k) (hJk k) fun j _ ↦
        Finset.measurable_sum _ fun i _ ↦ (hf j).comp (hX i)
    have hZk_abs : ∀ k ω, |Zk k ω| ≤ (n : ℝ) * a := fun k ω ↦ by
      simpa [Finset.sup'_const] using
        abs_finset_sup'_le (J k) (hJk k) (b := fun _ ↦ (n : ℝ) * a) (fun j _ y ↦ hsum_bdd y j) ω
    have hEZ_tendsto : Tendsto (fun k ↦ ∫ ω, Zk k ω ∂μ) atTop (nhds (∫ ω, Z ω ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (n : ℝ) * a)
        (fun k ↦ (hZk_meas k).aestronglyMeasurable) (integrable_const _)
        (fun k ↦ ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hZk_abs k ω)
        (ae_of_all _ hZk_tendsto)
    have hZk_int : ∀ k, Integrable (Zk k) μ := fun k ↦
      integrable_of_abs_le (μ := μ) (hZk_meas k) (hZk_abs k)
    have hEZ_mono : Monotone (fun k ↦ ∫ ω, Zk k ω ∂μ) := fun _ _ h ↦
      integral_mono (hZk_int _) (hZk_int _) fun ω ↦ hZk_mono ω h
    have hEZk_le : ∀ k, ∫ ω, Zk k ω ∂μ ≤ ∫ ω, Z ω ∂μ := fun k ↦
      ge_of_tendsto hEZ_tendsto (eventually_atTop.mpr ⟨k, fun m hm ↦ hEZ_mono hm⟩)
    have hEZk_nonneg : ∀ k, 0 ≤ ∫ ω, Zk k ω ∂μ := fun k ↦ by
      have hi : ∀ i : Fin n, Integrable (fun ω ↦ f (e 0) (X i ω)) μ := fun i ↦
        integrable_of_abs_le (μ := μ) ((hf _).comp (hX i)) fun ω ↦ hbound _ _
      have h0 : ∫ ω, ∑ i, f (e 0) (X i ω) ∂μ = 0 := by
        rw [integral_finsetSum _ fun i _ ↦ hi i]; simp [hmean]
      rw [← h0]
      exact integral_mono (integrable_of_abs_le (μ := μ)
        (Finset.measurable_sum _ fun i _ ↦ (hf _).comp (hX i)) fun ω ↦ hsum_bdd ω _)
        (hZk_int k) fun ω ↦ Finset.le_sup' (fun j ↦ ∑ i, f j (X i ω))
          (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩)
    have hσk_nonneg : ∀ k, 0 ≤ σk k := fun k ↦
      le_trans (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Finset.le_sup' (fun j ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ)
          (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩))
    have hσk_le : ∀ k, σk k ≤ σsq := fun k ↦ Finset.sup'_le _ _ fun j _ ↦ le_ciSup hσ_bddAbove j
    have ⟨hEZ_nonneg, hσ_nonneg⟩ := integral_iSup_sum_nonneg_and_var_nonneg hX hf hbound hmean
    let V : ℝ := σsq + 2 * a * ∫ ω', Z ω' ∂μ
    have hV : 0 ≤ V := by positivity
    let sm : ℕ → ℝ := fun m ↦ t * (1 - 1 / ((m : ℝ) + 2))
    have hsm_pos : ∀ m, 0 < sm m := fun m ↦ by
      have h1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      exact mul_pos ht_pos (sub_pos.mpr ((div_lt_one h1).mpr (by linarith)))
    have hsm_lt : ∀ m, sm m < t := fun m ↦ by
      have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      nlinarith
    have hsm_tendsto : Tendsto sm atTop (nhds t) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [sm] using
        (tendsto_const_nhds (x := t)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
    have hden : 2 * V + 3 * a * t ≠ 0 := ne_of_gt (by positivity)
    have htend : Tendsto (fun m ↦ Real.exp (-((sm m) ^ 2 / (2 * V + 3 * a * sm m)))) atTop
        (nhds (Real.exp (-(t ^ 2 / (2 * V + 3 * a * t))))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (((hsm_tendsto.pow 2).div
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hsm_tendsto)) hden).neg)
    refine ge_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
    have hlt : ∫ ω', Z ω' ∂μ - (t - sm m) < ∫ ω', Z ω' ∂μ := by linarith [hsm_lt m]
    obtain ⟨k, hk⟩ := (hEZ_tendsto.eventually (Ioi_mem_nhds hlt)).exists
    have hsub : {ω | Z ω ≤ ∫ ω', Z ω' ∂μ - t} ⊆ {ω | Zk k ω ≤ ∫ ω', Zk k ω' ∂μ - sm m} :=
      fun ω hω ↦ by
        have hω' : Z ω ≤ ∫ ω', Z ω' ∂μ - t := hω
        change Zk k ω ≤ ∫ ω', Zk k ω' ∂μ - sm m; linarith [hZk_le ω k, hk]
    have hfin := finset_kleinRio_lower_indep hX h_indep (J k) (hJk k) (fun j _ ↦ hf j) ha
      (fun j _ x ↦ hbound j x) (fun j _ i ↦ hmean j i) (hsm_pos m).le
    refine (measureReal_mono hsub).trans (hfin.trans (Real.exp_le_exp.mpr ?_))
    have hden_pos : 0 < 2 * (σk k + 2 * a * ∫ ω', Zk k ω' ∂μ) + 3 * a * sm m := by
      have := hσk_nonneg k; have := hEZk_nonneg k; have := hsm_pos m; positivity
    have hden_le : 2 * (σk k + 2 * a * ∫ ω', Zk k ω' ∂μ) + 3 * a * sm m ≤
        2 * V + 3 * a * sm m := by
      dsimp only [V]; nlinarith [hσk_le k, hEZk_le k]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le)

/-- **Klein–Rio upper-tail inequality for absolute-value empirical suprema**:
for `Z_abs = ⨆ j, |∑ i, f j (X i)|`, the upper tail bound with linear term `3 * a * t` holds. -/
theorem measureReal_iSup_abs_sum_ge_le_kleinRio {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    let Z : Ω → ℝ := fun ω ↦ ⨆ j, |∑ i, f j (X i ω)|
    let σsq : ℝ := ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
    μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤
      Real.exp (-(t ^ 2 / (2 * (σsq + 2 * a * ∫ ω', Z ω' ∂μ) + 3 * a * t))) := by
  let g : ι ⊕ ι → S → ℝ := Sum.elim f (fun j x ↦ -(f j x))
  have hg : ∀ j, Measurable (g j) := Sum.rec hf fun j ↦ (hf j).neg
  have hg_bound : ∀ j x, |g j x| ≤ a := Sum.rec hbound fun j x ↦ by simpa [g] using hbound j x
  have hg_mean : ∀ j i, ∫ ω, g j (X i ω) ∂μ = 0 :=
    Sum.rec hmean fun j i ↦ by simp [g, integral_neg, hmean]
  have ⟨hZ_eq, hσ_eq⟩ := iSup_sum_elim_neg_eq_abs (μ := μ) (X := X) hbound
  have h := measureReal_iSup_sum_ge_le_kleinRio hX h_indep hg ha hg_bound hg_mean ht
  dsimp only [g] at h; dsimp only; simp_rw [hZ_eq, hσ_eq] at h; exact h

/-- **Klein–Rio lower-tail inequality for absolute-value empirical suprema**:
for `Z_abs = ⨆ j, |∑ i, f j (X i)|`, the lower tail bound with linear term `3 * a * t` holds. -/
theorem measureReal_iSup_abs_sum_le_le_kleinRio {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    let Z : Ω → ℝ := fun ω ↦ ⨆ j, |∑ i, f j (X i ω)|
    let σsq : ℝ := ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
    μ.real {ω | Z ω ≤ ∫ ω', Z ω' ∂μ - t} ≤
      Real.exp (-(t ^ 2 / (2 * (σsq + 2 * a * ∫ ω', Z ω' ∂μ) + 3 * a * t))) := by
  let g : ι ⊕ ι → S → ℝ := Sum.elim f (fun j x ↦ -(f j x))
  have hg : ∀ j, Measurable (g j) := Sum.rec hf fun j ↦ (hf j).neg
  have hg_bound : ∀ j x, |g j x| ≤ a := Sum.rec hbound fun j x ↦ by simpa [g] using hbound j x
  have hg_mean : ∀ j i, ∫ ω, g j (X i ω) ∂μ = 0 :=
    Sum.rec hmean fun j i ↦ by simp [g, integral_neg, hmean]
  have ⟨hZ_eq, hσ_eq⟩ := iSup_sum_elim_neg_eq_abs (μ := μ) (X := X) hbound
  have h := measureReal_iSup_sum_le_le_kleinRio hX h_indep hg ha hg_bound hg_mean ht
  dsimp only [g] at h; dsimp only; simp_rw [hZ_eq, hσ_eq] at h; exact h

/-! ### Massart's lower-tail empirical concentration inequality -/

private lemma integral_iSup_abs_sum_nonneg_and_var_nonneg {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) [Countable ι] [Nonempty ι]
    {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j)) {a : ℝ} (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) :
    0 ≤ ∫ ω, (⨆ j, |∑ i, f j (X i ω)|) ∂μ ∧ 0 ≤ ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ := by
  have ⟨hZ_eq, hσ_eq⟩ := iSup_sum_elim_neg_eq_abs (μ := μ) (X := X) hbound
  have h := integral_iSup_sum_nonneg_and_var_nonneg hX
    (f := Sum.elim f (fun j x ↦ -(f j x)))
    (Sum.rec hf fun j ↦ (hf j).neg)
    (Sum.rec hbound fun j x ↦ by simpa using hbound j x)
    (Sum.rec hmean fun j i ↦ by simp [integral_neg, hmean])
  simp_rw [hZ_eq, hσ_eq] at h; exact h

/-- **Massart's lower-tail empirical concentration inequality**:
for `Z = ⨆ j, |∑ i, f j (X i)|` with uniform bound `a > 0`, `η > 0`, and `t ≥ 0`,
`μ.real {ω | Z ω ≤ (1 - η) * E Z - √σ² * √(2 * 5.4 * t) - (2.5 + 43.2 / η) * a * t} ≤ exp (-t)`. -/
theorem measureReal_iSup_abs_sum_le_le_massart {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {a : ℝ} (ha : 0 < a) (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {η t : ℝ} (hη : 0 < η) (ht : 0 ≤ t) :
    let Z : Ω → ℝ := fun ω ↦ ⨆ j, |∑ i, f j (X i ω)|
    let σsq : ℝ := ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
    μ.real {ω | Z ω ≤ (1 - η) * ∫ ω', Z ω' ∂μ - √σsq * √(2 * 5.4 * t) -
      (2.5 + 43.2 / η) * a * t} ≤ Real.exp (-t) := by
  intro Z σsq
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  let E : ℝ := ∫ ω', Z ω' ∂μ
  let B : ℝ := √σsq * √(2 * 5.4 * t)
  let C : ℝ := (2.5 + 43.2 / η) * a * t
  have hC_pos : 0 < C := by positivity
  have ⟨hE, hσ⟩ := integral_iSup_abs_sum_nonneg_and_var_nonneg hX hf hbound hmean
  by_cases hη1 : 1 ≤ η
  · have hZ_nonneg : ∀ ω, 0 ≤ Z ω := fun ω ↦ by
      obtain ⟨j0⟩ := ‹Nonempty ι›
      have hbdd : BddAbove (range fun j : ι ↦ |∑ i, f j (X i ω)|) :=
        ⟨(n : ℝ) * a, by
          rintro _ ⟨j, rfl⟩
          exact abs_sum_le_mul_card (g := fun i ↦ f j (X i ω)) (a := a) fun i ↦ hbound j (X i ω)⟩
      exact (abs_nonneg _).trans (le_ciSup hbdd j0)
    have hempty : {ω | Z ω ≤ (1 - η) * E - B - C} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      have hB0 : 0 ≤ B := by positivity
      have h1 : (1 - η) * E ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hE
      linarith [hZ_nonneg ω]
    rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  · push Not at hη1
    let A : ℝ := η * E
    let u : ℝ := A + B + C
    have hA0 : 0 ≤ A := mul_nonneg hη.le hE
    have hB0 : 0 ≤ B := by positivity
    have hu0 : 0 ≤ u := by linarith
    have hlo := measureReal_iSup_abs_sum_le_le_kleinRio hX h_indep hf ha.le hbound hmean hu0
    have hset : {ω | Z ω ≤ (1 - η) * E - B - C} = {ω | Z ω ≤ E - u} := by
      ext ω; change Z ω ≤ (1 - η) * E - B - C ↔ Z ω ≤ E - (η * E + B + C); ring_nf
    rw [hset]
    refine hlo.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hden_pos : 0 < 2 * (σsq + 2 * a * E) + 3 * a * u := by positivity
    rw [le_div_iff₀ hden_pos]
    have hBsq : B ^ 2 = 10.8 * σsq * t := by
      dsimp only [B]; rw [mul_pow, Real.sq_sqrt hσ, Real.sq_sqrt (by positivity)]; ring
    have hAC : 2 * A * C = (5 * η + 86.4) * a * E * t := by
      dsimp only [A, C]; field_simp [hη.ne']; ring
    have h43 : 43.2 < 43.2 / η := (lt_div_iff₀ hη).mpr (by nlinarith)
    have hC_ge : 3 * a * t ≤ C := by
      have h1 : (3 : ℝ) ≤ 2.5 + 43.2 / η := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg ha.le ht_pos.le)
      dsimp only [C]; linarith
    nlinarith [sq_nonneg A, mul_nonneg hA0 hB0, mul_nonneg hA0 (sub_nonneg.mpr hC_ge),
      mul_nonneg hB0 (sub_nonneg.mpr hC_ge), mul_nonneg hC_pos.le (sub_nonneg.mpr hC_ge)]

/-! ### Einmahl–Li / Adamczak sub-Gaussian plus exponential split -/

private lemma exp_kleinRio_le_subgaussian_add_exp {σsq E a η δ t : ℝ}
    (hσ : 0 ≤ σsq) (hE : 0 ≤ E) (ha : 0 ≤ a) (hη : 0 < η) (hδ : 0 < δ) (ht : 0 ≤ t) :
    Real.exp (-((t + η * E) ^ 2 / (2 * (σsq + 2 * a * E) + 3 * a * (t + η * E)))) ≤
      Real.exp (-(t ^ 2 / (2 * (1 + δ) * σsq))) +
      Real.exp (-(t / ((1 + δ⁻¹) * (3 + 2 * η⁻¹) * a))) := by
  have hC_pos : 0 < (1 + δ⁻¹) * (3 + 2 * η⁻¹) := by positivity
  have h1 : Real.exp (-((t + η * E) ^ 2 / (2 * (σsq + 2 * a * E) + 3 * a * (t + η * E)))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr (by positivity)
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero]; linarith
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [mul_zero, div_zero, neg_zero, Real.exp_zero]
    linarith [Real.exp_pos (-(t ^ 2 / (2 * (1 + δ) * σsq)))]
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · simp only [mul_zero, div_zero, neg_zero, Real.exp_zero]
    linarith [Real.exp_pos (-(t / ((1 + δ⁻¹) * (3 + 2 * η⁻¹) * a)))]
  let u : ℝ := t + η * E
  let A : ℝ := 2 * σsq
  let B : ℝ := 4 * a * E + 3 * a * u
  have hu_pos : 0 < u := by positivity
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hden : 2 * (σsq + 2 * a * E) + 3 * a * u = A + B := by dsimp only [A, B]; ring
  rw [hden]
  by_cases hBA : B ≤ δ * A
  · refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hAB : A + B ≤ (1 + δ) * A := by linarith
    have htu : t ^ 2 ≤ u ^ 2 := by nlinarith [mul_nonneg hη.le hE]
    calc t ^ 2 / (2 * (1 + δ) * σsq)
        = t ^ 2 / ((1 + δ) * A) := by dsimp only [A]; ring_nf
      _ ≤ u ^ 2 / ((1 + δ) * A) := div_le_div_of_nonneg_right htu (by positivity)
      _ ≤ u ^ 2 / (A + B) := div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) hAB
  · push Not at hBA
    refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hAB : A + B ≤ (1 + δ⁻¹) * B := by
      have : A < δ⁻¹ * B := by rw [inv_mul_eq_div, lt_div_iff₀ hδ]; linarith
      linarith
    have hquad : t * (4 * E + 3 * u) ≤ (3 + 2 * η⁻¹) * u ^ 2 := by
      have hdiff : (3 + 2 * η⁻¹) * u ^ 2 - t * (4 * E + 3 * u) =
          (2 * η⁻¹) * t ^ 2 + 3 * η * t * E + (3 * η ^ 2 + 2 * η) * E ^ 2 := by
        dsimp only [u]; field_simp [hη.ne']; ring
      have : 0 ≤ (2 * η⁻¹) * t ^ 2 + 3 * η * t * E + (3 * η ^ 2 + 2 * η) * E ^ 2 := by positivity
      linarith
    have hstep1 : t / ((1 + δ⁻¹) * (3 + 2 * η⁻¹) * a) ≤ u ^ 2 / ((1 + δ⁻¹) * B) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hB_eq : B = a * (4 * E + 3 * u) := by dsimp only [B]; ring
      rw [hB_eq]
      nlinarith [mul_nonneg (show 0 ≤ (1 + δ⁻¹) * a by positivity) (sub_nonneg.mpr hquad)]
    exact hstep1.trans (div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) hAB)

/-- **Einmahl–Li / Adamczak upper-tail sub-Gaussian plus exponential split**:
for `Z = ⨆ j, ∑ i, f j (X i)`, `a ≥ 0`, `η > 0`, `δ > 0`, and `t ≥ 0`,
with explicit constant `C = (1 + δ⁻¹) * (3 + 2 * η⁻¹)`. -/
theorem measureReal_iSup_sum_ge_le_subgaussian_add_exp {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {η δ t : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (ht : 0 ≤ t) :
    let Z : Ω → ℝ := fun ω ↦ ⨆ j, ∑ i, f j (X i ω)
    let σsq : ℝ := ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
    μ.real {ω | (1 + η) * ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤
      Real.exp (-(t ^ 2 / (2 * (1 + δ) * σsq))) +
      Real.exp (-(t / ((1 + δ⁻¹) * (3 + 2 * η⁻¹) * a))) := by
  intro Z σsq
  have ⟨hE, hσ⟩ := integral_iSup_sum_nonneg_and_var_nonneg hX hf hbound hmean
  have hkr := measureReal_iSup_sum_ge_le_kleinRio hX h_indep hf ha hbound hmean
    (t := t + η * ∫ ω', Z ω' ∂μ) (by positivity)
  have hset : {ω | (1 + η) * ∫ ω', Z ω' ∂μ + t ≤ Z ω} =
      {ω | ∫ ω', Z ω' ∂μ + (t + η * ∫ ω', Z ω' ∂μ) ≤ Z ω} := by
    ext ω; change (1 + η) * ∫ ω', Z ω' ∂μ + t ≤ Z ω ↔
      ∫ ω', Z ω' ∂μ + (t + η * ∫ ω', Z ω' ∂μ) ≤ Z ω; ring_nf
  rw [hset]; exact hkr.trans (exp_kleinRio_le_subgaussian_add_exp hσ hE ha hη hδ ht)

/-- **Einmahl–Li / Adamczak lower-tail sub-Gaussian plus exponential split**:
for `Z = ⨆ j, ∑ i, f j (X i)`, `a ≥ 0`, `η > 0`, `δ > 0`, and `t ≥ 0`,
with explicit constant `C = (1 + δ⁻¹) * (3 + 2 * η⁻¹)`. -/
theorem measureReal_iSup_sum_le_le_subgaussian_add_exp {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {η δ t : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (ht : 0 ≤ t) :
    let Z : Ω → ℝ := fun ω ↦ ⨆ j, ∑ i, f j (X i ω)
    let σsq : ℝ := ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
    μ.real {ω | Z ω ≤ (1 - η) * ∫ ω', Z ω' ∂μ - t} ≤
      Real.exp (-(t ^ 2 / (2 * (1 + δ) * σsq))) +
      Real.exp (-(t / ((1 + δ⁻¹) * (3 + 2 * η⁻¹) * a))) := by
  intro Z σsq
  have ⟨hE, hσ⟩ := integral_iSup_sum_nonneg_and_var_nonneg hX hf hbound hmean
  have hkr := measureReal_iSup_sum_le_le_kleinRio hX h_indep hf ha hbound hmean
    (t := t + η * ∫ ω', Z ω' ∂μ) (by positivity)
  have hset : {ω | Z ω ≤ (1 - η) * ∫ ω', Z ω' ∂μ - t} =
      {ω | Z ω ≤ ∫ ω', Z ω' ∂μ - (t + η * ∫ ω', Z ω' ∂μ)} := by
    ext ω; change Z ω ≤ (1 - η) * ∫ ω', Z ω' ∂μ - t ↔
      Z ω ≤ ∫ ω', Z ω' ∂μ - (t + η * ∫ ω', Z ω' ∂μ); ring_nf
  rw [hset]; exact hkr.trans (exp_kleinRio_le_subgaussian_add_exp hσ hE ha hη hδ ht)

/-- **Einmahl–Li / Adamczak upper-tail split for absolute-value empirical suprema**:
for `Z = ⨆ j, |∑ i, f j (X i)|`, `a ≥ 0`, `η > 0`, `δ > 0`, and `t ≥ 0`. -/
theorem measureReal_iSup_abs_sum_ge_le_subgaussian_add_exp {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {η δ t : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (ht : 0 ≤ t) :
    let Z : Ω → ℝ := fun ω ↦ ⨆ j, |∑ i, f j (X i ω)|
    let σsq : ℝ := ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
    μ.real {ω | (1 + η) * ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤
      Real.exp (-(t ^ 2 / (2 * (1 + δ) * σsq))) +
      Real.exp (-(t / ((1 + δ⁻¹) * (3 + 2 * η⁻¹) * a))) := by
  intro Z σsq
  have ⟨hE, hσ⟩ := integral_iSup_abs_sum_nonneg_and_var_nonneg hX hf hbound hmean
  have hkr := measureReal_iSup_abs_sum_ge_le_kleinRio hX h_indep hf ha hbound hmean
    (t := t + η * ∫ ω', Z ω' ∂μ) (by positivity)
  have hset : {ω | (1 + η) * ∫ ω', Z ω' ∂μ + t ≤ Z ω} =
      {ω | ∫ ω', Z ω' ∂μ + (t + η * ∫ ω', Z ω' ∂μ) ≤ Z ω} := by
    ext ω; change (1 + η) * ∫ ω', Z ω' ∂μ + t ≤ Z ω ↔
      ∫ ω', Z ω' ∂μ + (t + η * ∫ ω', Z ω' ∂μ) ≤ Z ω; ring_nf
  rw [hset]; exact hkr.trans (exp_kleinRio_le_subgaussian_add_exp hσ hE ha hη hδ ht)

/-- **Einmahl–Li / Adamczak lower-tail split for absolute-value empirical suprema**:
for `Z = ⨆ j, |∑ i, f j (X i)|`, `a ≥ 0`, `η > 0`, `δ > 0`, and `t ≥ 0`. -/
theorem measureReal_iSup_abs_sum_le_le_subgaussian_add_exp {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {η δ t : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (ht : 0 ≤ t) :
    let Z : Ω → ℝ := fun ω ↦ ⨆ j, |∑ i, f j (X i ω)|
    let σsq : ℝ := ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
    μ.real {ω | Z ω ≤ (1 - η) * ∫ ω', Z ω' ∂μ - t} ≤
      Real.exp (-(t ^ 2 / (2 * (1 + δ) * σsq))) +
      Real.exp (-(t / ((1 + δ⁻¹) * (3 + 2 * η⁻¹) * a))) := by
  intro Z σsq
  have ⟨hE, hσ⟩ := integral_iSup_abs_sum_nonneg_and_var_nonneg hX hf hbound hmean
  have hkr := measureReal_iSup_abs_sum_le_le_kleinRio hX h_indep hf ha hbound hmean
    (t := t + η * ∫ ω', Z ω' ∂μ) (by positivity)
  have hset : {ω | Z ω ≤ (1 - η) * ∫ ω', Z ω' ∂μ - t} =
      {ω | Z ω ≤ ∫ ω', Z ω' ∂μ - (t + η * ∫ ω', Z ω' ∂μ)} := by
    ext ω; change Z ω ≤ (1 - η) * ∫ ω', Z ω' ∂μ - t ↔
      Z ω ≤ ∫ ω', Z ω' ∂μ - (t + η * ∫ ω', Z ω' ∂μ); ring_nf
  rw [hset]; exact hkr.trans (exp_kleinRio_le_subgaussian_add_exp hσ hE ha hη hδ ht)

end

end ProbabilityTheory
