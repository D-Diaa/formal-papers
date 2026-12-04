module

public import PaperLib.NumberTheory.JensenPolynomial.ThetaAsymptotics

/-!
# Smooth Saddle-Point Derivative Calculus for Riemann Xi Moments

This module develops an eventual $C^\infty$ polylogarithmic derivative algebra for expressions in
$(x, L(x), K(x))$ as $x \to +\infty$, computes the exact first and second derivatives of
$\log \mathrm{riemannThetaPrefactor}(x)$, establishes all-orders polylogarithmic derivative bounds
for the combined saddle-point series factor `xiCombSmooth M`, and proves a general Taylor expansion
bound with polylogarithmic remainder on compact shift windows $[x, x + U]$.

## Main Definitions

* `xiLogPrefactorSlope`: exact logarithmic derivative of `riemannThetaPrefactor`.
* `xiThetaSeriesTrunc`: truncated saddle-point series $\sum_{k = 0}^M b_k(L(x)) / x^k$.
* `xiPrefactorRatioTwo`: secondary ratio for the shifted saddle-point series.
* `xiCombSmooth`: combined smooth factor entering the all-orders expansion of $\gamma(n)$.

## Main Results

* `hasDerivAt_log_riemannThetaPrefactor`: exact derivative formula for
  $\log \mathrm{riemannThetaPrefactor}$.
* `exists_isBigO_deriv2_log_riemannThetaPrefactor`: second-derivative asymptotic for
  $\log \mathrm{riemannThetaPrefactor}$.
* `exists_taylor_log_riemannThetaPrefactor`: all-orders Taylor expansion of
  $\log \mathrm{riemannThetaPrefactor}(x + u) - \log \mathrm{riemannThetaPrefactor}(x)$.
* `exists_taylor_log_xiCombSmooth`: all-orders Taylor expansion of
  $\log \mathrm{xiCombSmooth}\,M\,(x + u) - \log \mathrm{xiCombSmooth}\,M\,x$.
-/

@[expose] public section

open Asymptotics Filter Set Topology
open scoped Polynomial

/-! ### 1. Eventual Polylogarithmic Smoothness Algebra -/

private def PolylogSmoothAtTop : ℕ → ℤ → (ℝ → ℝ) → Prop
  | 0, k, f =>
      (∀ᶠ x in atTop, ContinuousAt f x) ∧
        ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop,
          |f x| ≤ C * (riemannThetaSaddleL x + 1) ^ A * x ^ k
  | m + 1, k, f =>
      (∀ᶠ x in atTop, DifferentiableAt ℝ f x) ∧
        (∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop,
          |f x| ≤ C * (riemannThetaSaddleL x + 1) ^ A * x ^ k) ∧
        PolylogSmoothAtTop m (k - 1) (deriv f)

private lemma polylogSmooth_bound {m : ℕ} {k : ℤ} {f : ℝ → ℝ} (hf : PolylogSmoothAtTop m k f) :
    ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop,
      |f x| ≤ C * (riemannThetaSaddleL x + 1) ^ A * x ^ k := by
  rcases m with _ | m
  · exact hf.2
  · exact hf.2.1

private lemma polylogSmooth_of_succ {m : ℕ} {k : ℤ} {f : ℝ → ℝ}
    (hf : PolylogSmoothAtTop (m + 1) k f) : PolylogSmoothAtTop m k f := by
  induction m generalizing k f with
  | zero => exact ⟨hf.1.mono fun _ h ↦ h.continuousAt, hf.2.1⟩
  | succ m ih => exact ⟨hf.1, hf.2.1, ih hf.2.2⟩

private lemma polylogSmooth_of_le {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {k : ℤ} {f : ℝ → ℝ}
    (hf : PolylogSmoothAtTop m₂ k f) : PolylogSmoothAtTop m₁ k f := by
  induction hm with
  | refl => exact hf
  | step _ ih => exact ih (polylogSmooth_of_succ hf)

private lemma eventually_nhds_of_atTop {P : ℝ → Prop} (h : ∀ᶠ x in atTop, P x) :
    ∀ᶠ x in atTop, ∀ᶠ y in 𝓝 x, P y := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (X + 1)] with x hx
  exact Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by linarith : X < x))
    fun y (hy : X < y) ↦ hX y hy.le

private lemma polylogSmooth_congr {m : ℕ} {k : ℤ} {f g : ℝ → ℝ}
    (hfg : f =ᶠ[atTop] g) (hf : PolylogSmoothAtTop m k f) :
    PolylogSmoothAtTop m k g := by
  induction m generalizing k f g with
  | zero =>
    obtain ⟨A, C, hC, hbd⟩ := hf.2
    refine ⟨?_, A, C, hC, ?_⟩
    · filter_upwards [hf.1, eventually_nhds_of_atTop hfg] with x hc hnhds
      exact hc.congr hnhds
    · filter_upwards [hbd, hfg] with x hbx heq
      rwa [← heq]
  | succ m ih =>
    obtain ⟨A, C, hC, hbd⟩ := hf.2.1
    have hder_eq : deriv f =ᶠ[atTop] deriv g := by
      filter_upwards [eventually_nhds_of_atTop hfg] with x hnhds
      exact Filter.EventuallyEq.deriv_eq hnhds
    refine ⟨?_, ⟨A, C, hC, ?_⟩, ih hder_eq hf.2.2⟩
    · filter_upwards [hf.1, eventually_nhds_of_atTop hfg] with x hd hnhds
      exact (hd.hasDerivAt.congr_of_eventuallyEq (Filter.EventuallyEq.symm hnhds)).differentiableAt
    · filter_upwards [hbd, hfg] with x hbx heq
      rwa [← heq]

private lemma polylogSmooth_mono {m : ℕ} {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) {f : ℝ → ℝ}
    (hf : PolylogSmoothAtTop m k₁ f) : PolylogSmoothAtTop m k₂ f := by
  induction m generalizing k₁ k₂ f with
  | zero =>
    obtain ⟨A, C, hC, hbd⟩ := hf.2
    refine ⟨hf.1, A, C, hC, ?_⟩
    filter_upwards [hbd, eventually_ge_atTop 1] with x hbx hx1
    have hL : 0 < riemannThetaSaddleL x := riemannThetaSaddleL_pos (by linarith)
    exact hbx.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hx1 hk) (by positivity))
  | succ m ih =>
    obtain ⟨A, C, hC, hbd⟩ := hf.2.1
    refine ⟨hf.1, ⟨A, C, hC, ?_⟩, ih (by omega : k₁ - 1 ≤ k₂ - 1) hf.2.2⟩
    filter_upwards [hbd, eventually_ge_atTop 1] with x hbx hx1
    have hL : 0 < riemannThetaSaddleL x := riemannThetaSaddleL_pos (by linarith)
    exact hbx.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hx1 hk) (by positivity))

private lemma polylogSmooth_zero (m : ℕ) (k : ℤ) :
    PolylogSmoothAtTop m k (fun _ ↦ (0 : ℝ)) := by
  induction m generalizing k with
  | zero =>
    exact ⟨Eventually.of_forall fun _ ↦ continuousAt_const, 0, 0, le_rfl,
      Eventually.of_forall fun _ ↦ by simp⟩
  | succ m ih =>
    refine ⟨Eventually.of_forall fun _ ↦ differentiableAt_const 0,
      ⟨0, 0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩, ?_⟩
    exact polylogSmooth_congr
      (Eventually.of_forall fun x ↦ (deriv_const x (0 : ℝ)).symm) (ih (k - 1))

private lemma polylogSmooth_const (c : ℝ) (m : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    PolylogSmoothAtTop m k (fun _ ↦ c) := by
  rcases m with _ | m
  · refine ⟨Eventually.of_forall fun _ ↦ continuousAt_const, 0, |c|, abs_nonneg c, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with x hx1
    rw [pow_zero, mul_one]
    exact le_mul_of_one_le_right (abs_nonneg c) (one_le_zpow₀ hx1 hk)
  · refine ⟨Eventually.of_forall fun _ ↦ differentiableAt_const c,
      ⟨0, |c|, abs_nonneg c, ?_⟩, ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with x hx1
      rw [pow_zero, mul_one]
      exact le_mul_of_one_le_right (abs_nonneg c) (one_le_zpow₀ hx1 hk)
    · exact polylogSmooth_congr
        (Eventually.of_forall fun x ↦ (deriv_const x c).symm)
        (polylogSmooth_zero m (k - 1))

private lemma polylogSmooth_add_const_id (c : ℝ) (m : ℕ) :
    PolylogSmoothAtTop m 1 (fun x ↦ x + c) := by
  rcases m with _ | m
  · refine ⟨Eventually.of_forall fun _ ↦ continuousAt_id.add continuousAt_const,
      0, 1 + |c|, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with x hx1
    rw [pow_zero, mul_one, zpow_one]
    exact (abs_add_le x c).trans (by rw [abs_of_pos (by linarith)]; nlinarith [abs_nonneg c])
  · refine ⟨Eventually.of_forall fun _ ↦ differentiableAt_id.add (differentiableAt_const c),
      ⟨0, 1 + |c|, by positivity, ?_⟩, ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with x hx1
      rw [pow_zero, mul_one, zpow_one]
      exact (abs_add_le x c).trans (by rw [abs_of_pos (by linarith)]; nlinarith [abs_nonneg c])
    · rw [sub_self]
      refine polylogSmooth_congr (Eventually.of_forall fun x ↦ ?_)
        (polylogSmooth_const 1 m le_rfl)
      have hd := (hasDerivAt_id x).add (hasDerivAt_const x c)
      rw [add_zero] at hd
      exact hd.deriv.symm

private lemma polylogSmooth_add {m : ℕ} {k : ℤ} {f g : ℝ → ℝ}
    (hf : PolylogSmoothAtTop m k f) (hg : PolylogSmoothAtTop m k g) :
    PolylogSmoothAtTop m k (fun x ↦ f x + g x) := by
  induction m generalizing k f g with
  | zero =>
    obtain ⟨A₁, C₁, hC₁, hbf⟩ := hf.2
    obtain ⟨A₂, C₂, hC₂, hbg⟩ := hg.2
    refine ⟨hf.1.mp (hg.1.mono fun _ hcg hcf ↦ hcf.add hcg),
      max A₁ A₂, C₁ + C₂, by positivity, ?_⟩
    filter_upwards [hbf, hbg, eventually_gt_atTop 0] with x hfx hgx hx0
    have hL : 0 < riemannThetaSaddleL x := riemannThetaSaddleL_pos hx0
    have h1 : (riemannThetaSaddleL x + 1) ^ A₁ ≤ (riemannThetaSaddleL x + 1) ^ max A₁ A₂ :=
      pow_le_pow_right₀ (by linarith) (le_max_left A₁ A₂)
    have h2 : (riemannThetaSaddleL x + 1) ^ A₂ ≤ (riemannThetaSaddleL x + 1) ^ max A₁ A₂ :=
      pow_le_pow_right₀ (by linarith) (le_max_right A₁ A₂)
    have hxk : 0 ≤ x ^ k := zpow_nonneg hx0.le k
    exact (abs_add_le _ _).trans ((add_le_add
      (hfx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC₁) hxk))
      (hgx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC₂) hxk))).trans_eq
        (by ring))
  | succ m ih =>
    obtain ⟨A₁, C₁, hC₁, hbf⟩ := hf.2.1
    obtain ⟨A₂, C₂, hC₂, hbg⟩ := hg.2.1
    refine ⟨hf.1.mp (hg.1.mono fun _ hdg hdf ↦ hdf.add hdg),
      ⟨max A₁ A₂, C₁ + C₂, by positivity, ?_⟩, ?_⟩
    · filter_upwards [hbf, hbg, eventually_gt_atTop 0] with x hfx hgx hx0
      have hL : 0 < riemannThetaSaddleL x := riemannThetaSaddleL_pos hx0
      have h1 : (riemannThetaSaddleL x + 1) ^ A₁ ≤ (riemannThetaSaddleL x + 1) ^ max A₁ A₂ :=
        pow_le_pow_right₀ (by linarith) (le_max_left A₁ A₂)
      have h2 : (riemannThetaSaddleL x + 1) ^ A₂ ≤ (riemannThetaSaddleL x + 1) ^ max A₁ A₂ :=
        pow_le_pow_right₀ (by linarith) (le_max_right A₁ A₂)
      have hxk : 0 ≤ x ^ k := zpow_nonneg hx0.le k
      exact (abs_add_le _ _).trans ((add_le_add
        (hfx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC₁) hxk))
        (hgx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC₂) hxk))).trans_eq
          (by ring))
    · refine polylogSmooth_congr ?_ (ih hf.2.2 hg.2.2)
      filter_upwards [hf.1, hg.1] with x hdf hdg
      exact (deriv_add hdf hdg).symm

private lemma polylogSmooth_neg {m : ℕ} {k : ℤ} {f : ℝ → ℝ}
    (hf : PolylogSmoothAtTop m k f) : PolylogSmoothAtTop m k (fun x ↦ -f x) := by
  induction m generalizing k f with
  | zero =>
    obtain ⟨A, C, hC, hbd⟩ := hf.2
    refine ⟨hf.1.mono fun _ hc ↦ hc.neg, A, C, hC, ?_⟩
    filter_upwards [hbd] with x hbx; simpa using hbx
  | succ m ih =>
    obtain ⟨A, C, hC, hbd⟩ := hf.2.1
    refine ⟨hf.1.mono fun _ hd ↦ hd.neg,
      ⟨A, C, hC, hbd.mono fun x hbx ↦ by simpa using hbx⟩, ?_⟩
    refine polylogSmooth_congr ?_ (ih hf.2.2)
    exact Eventually.of_forall fun x ↦ (deriv.neg (f := f) (x := x)).symm

private lemma polylogSmooth_sub {m : ℕ} {k : ℤ} {f g : ℝ → ℝ}
    (hf : PolylogSmoothAtTop m k f) (hg : PolylogSmoothAtTop m k g) :
    PolylogSmoothAtTop m k (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using polylogSmooth_add hf (polylogSmooth_neg hg)

private lemma polylogSmooth_mul {m : ℕ} {k₁ k₂ : ℤ} {f g : ℝ → ℝ}
    (hf : PolylogSmoothAtTop m k₁ f) (hg : PolylogSmoothAtTop m k₂ g) :
    PolylogSmoothAtTop m (k₁ + k₂) (fun x ↦ f x * g x) := by
  induction m generalizing k₁ k₂ f g with
  | zero =>
    obtain ⟨A₁, C₁, hC₁, hbf⟩ := hf.2
    obtain ⟨A₂, C₂, hC₂, hbg⟩ := hg.2
    refine ⟨hf.1.mp (hg.1.mono fun _ hcg hcf ↦ hcf.mul hcg),
      A₁ + A₂, C₁ * C₂, mul_nonneg hC₁ hC₂, ?_⟩
    filter_upwards [hbf, hbg, eventually_gt_atTop 0] with x hfx hgx hx0
    have hL : 0 < riemannThetaSaddleL x := riemannThetaSaddleL_pos hx0
    rw [abs_mul, pow_add, zpow_add₀ hx0.ne']
    exact (mul_le_mul hfx hgx (abs_nonneg _) (by positivity)).trans_eq (by ring)
  | succ m ih =>
    obtain ⟨A₁, C₁, hC₁, hbf⟩ := hf.2.1
    obtain ⟨A₂, C₂, hC₂, hbg⟩ := hg.2.1
    refine ⟨hf.1.mp (hg.1.mono fun _ hdg hdf ↦ hdf.mul hdg),
      ⟨A₁ + A₂, C₁ * C₂, mul_nonneg hC₁ hC₂, ?_⟩, ?_⟩
    · filter_upwards [hbf, hbg, eventually_gt_atTop 0] with x hfx hgx hx0
      have hL : 0 < riemannThetaSaddleL x := riemannThetaSaddleL_pos hx0
      rw [abs_mul, pow_add, zpow_add₀ hx0.ne']
      exact (mul_le_mul hfx hgx (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · have h1 := ih hf.2.2 (polylogSmooth_of_succ hg)
      have h2 := ih (polylogSmooth_of_succ hf) hg.2.2
      rw [show k₁ - 1 + k₂ = k₁ + k₂ - 1 by omega] at h1
      rw [show k₁ + (k₂ - 1) = k₁ + k₂ - 1 by omega] at h2
      refine polylogSmooth_congr ?_ (polylogSmooth_add h1 h2)
      filter_upwards [hf.1, hg.1] with x hdf hdg
      exact (deriv_mul hdf hdg).symm

private lemma polylogSmooth_pow {m : ℕ} {k : ℤ} {f : ℝ → ℝ}
    (hf : PolylogSmoothAtTop m k f) (n : ℕ) :
    PolylogSmoothAtTop m ((n : ℤ) * k) (fun x ↦ (f x) ^ n) := by
  induction n with
  | zero => simpa using polylogSmooth_const 1 m le_rfl
  | succ n ih =>
    have h := polylogSmooth_mul ih hf
    simpa [pow_succ, add_one_mul] using h

private lemma polylogSmooth_sum {ι : Type*} (s : Finset ι) {m : ℕ} {k : ℤ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, PolylogSmoothAtTop m k (f i)) :
    PolylogSmoothAtTop m k (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polylogSmooth_zero m k
  | @insert a s ha ih =>
    have ha_sm := hf a (Finset.mem_insert_self a s)
    have hs_sm := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using polylogSmooth_add ha_sm hs_sm

private lemma polylogSmooth_inv {m : ℕ} {k : ℤ} {f : ℝ → ℝ}
    (hf : PolylogSmoothAtTop m k f)
    (hlb : ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ᶠ x in atTop,
      c * x ^ k / (riemannThetaSaddleL x + 1) ^ B ≤ |f x|) :
    PolylogSmoothAtTop m (-k) (fun x ↦ (f x)⁻¹) := by
  obtain ⟨c, hc_pos, B, hlb_ev⟩ := hlb
  have hinv_bd : ∀ᶠ x in atTop, f x ≠ 0 ∧
      |(f x)⁻¹| ≤ c⁻¹ * (riemannThetaSaddleL x + 1) ^ B * x ^ (-k) := by
    filter_upwards [hlb_ev, eventually_gt_atTop 0] with x hfx hx0
    have hL : 0 < riemannThetaSaddleL x := riemannThetaSaddleL_pos hx0
    have hlhs_pos : 0 < c * x ^ k / (riemannThetaSaddleL x + 1) ^ B :=
      div_pos (mul_pos hc_pos (zpow_pos hx0 k)) (by positivity)
    have hne : f x ≠ 0 := abs_pos.mp (lt_of_lt_of_le hlhs_pos hfx)
    refine ⟨hne, ?_⟩
    rw [abs_inv]
    calc
      |f x|⁻¹ ≤ (c * x ^ k / (riemannThetaSaddleL x + 1) ^ B)⁻¹ := inv_anti₀ hlhs_pos hfx
      _ = c⁻¹ * (riemannThetaSaddleL x + 1) ^ B * x ^ (-k) := by
          rw [inv_div, div_eq_mul_inv, mul_inv, zpow_neg]; ring
  induction m generalizing k f c B with
  | zero =>
    refine ⟨?_, B, c⁻¹, by positivity, hinv_bd.mono fun _ h ↦ h.2⟩
    filter_upwards [hf.1, hinv_bd] with x hcf hne
    exact hcf.inv₀ hne.1
  | succ m ih =>
    have hinv_m : PolylogSmoothAtTop m (-k) (fun x ↦ (f x)⁻¹) :=
      ih (polylogSmooth_of_succ hf) c hc_pos B hlb_ev hinv_bd
    refine ⟨?_, ⟨B, c⁻¹, by positivity, hinv_bd.mono fun _ h ↦ h.2⟩, ?_⟩
    · filter_upwards [hf.1, hinv_bd] with x hdf hne
      exact hdf.inv hne.1
    · have hprod := polylogSmooth_mul (polylogSmooth_neg hf.2.2)
        (polylogSmooth_mul hinv_m hinv_m)
      rw [show k - 1 + (-k + -k) = -k - 1 by omega] at hprod
      refine polylogSmooth_congr ?_ hprod
      filter_upwards [hf.1, hinv_bd] with x hdf hne
      change -deriv f x * ((f x)⁻¹ * (f x)⁻¹) = deriv f⁻¹ x
      rw [(hdf.hasDerivAt.inv hne.1).deriv, sq, div_eq_mul_inv, mul_inv]

/-! ### 2. Smoothness of $L(x)$, $K(x)$, Shifts, and Rational Series Terms -/

private lemma polylogSmooth_riemannThetaSaddleL (m : ℕ) :
    PolylogSmoothAtTop m 0 riemannThetaSaddleL := by
  induction m with
  | zero =>
    refine ⟨?_, 1, 1, zero_le_one, ?_⟩
    · filter_upwards [eventually_gt_atTop 0] with x hx0
      exact (hasDerivAt_riemannThetaSaddleL hx0).continuousAt
    · filter_upwards [eventually_gt_atTop 0] with x hx0
      have hL := riemannThetaSaddleL_pos hx0
      rw [abs_of_pos hL, pow_one, zpow_zero, one_mul, mul_one]
      linarith
  | succ m ih =>
    refine ⟨?_, ⟨1, 1, zero_le_one, ?_⟩, ?_⟩
    · filter_upwards [eventually_gt_atTop 0] with x hx0
      exact (hasDerivAt_riemannThetaSaddleL hx0).differentiableAt
    · filter_upwards [eventually_gt_atTop 0] with x hx0
      have hL := riemannThetaSaddleL_pos hx0
      rw [abs_of_pos hL, pow_one, zpow_zero, one_mul, mul_one]
      linarith
    · let Dfun : ℝ → ℝ := fun x ↦
        (1 + riemannThetaSaddleL x) * x - 3 / 4 * (riemannThetaSaddleL x) ^ 2
      have hD_sm : PolylogSmoothAtTop m 1 Dfun := by
        have h1 : PolylogSmoothAtTop m 1 (fun x ↦ (1 + riemannThetaSaddleL x) * x) := by
          simpa using polylogSmooth_mul
            (polylogSmooth_add (polylogSmooth_const 1 m le_rfl) ih)
            (by simpa using polylogSmooth_add_const_id 0 m)
        have h2 : PolylogSmoothAtTop m 0 (fun x ↦ (3 / 4 : ℝ) * (riemannThetaSaddleL x) ^ 2) := by
          simpa using polylogSmooth_mul (polylogSmooth_const (3 / 4) m le_rfl)
            (polylogSmooth_pow ih 2)
        exact polylogSmooth_sub h1 (polylogSmooth_mono zero_le_one h2)
      have hD_lb : ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ᶠ x in atTop,
          c * x ^ (1 : ℤ) / (riemannThetaSaddleL x + 1) ^ B ≤ |Dfun x| := by
        obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
          (tendsto_atTop.mp tendsto_riemannThetaSaddleL_atTop 1)
        refine ⟨1, one_pos, 0, ?_⟩
        filter_upwards [eventually_ge_atTop (max X₀ 1)] with x hx
        have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right X₀ 1).trans hx)
        have hL1 : 1 ≤ riemannThetaSaddleL x := hX₀ x ((le_max_left X₀ 1).trans hx)
        have hdisc := mul_lt_saddleDiscriminant hx0
        rw [pow_zero, div_one, zpow_one, one_mul, abs_of_pos (lt_trans (by positivity) hdisc)]
        nlinarith
      have hprod := polylogSmooth_mul ih (polylogSmooth_inv hD_sm hD_lb)
      rw [zero_add] at hprod
      refine polylogSmooth_congr ?_ hprod
      filter_upwards [eventually_gt_atTop 0] with x hx0
      rw [(hasDerivAt_riemannThetaSaddleL hx0).deriv, riemannThetaSaddleK_eq_div hx0]
      have hL_ne : riemannThetaSaddleL x ≠ 0 := (riemannThetaSaddleL_pos hx0).ne'
      have hdisc_ne : Dfun x ≠ 0 :=
        (lt_trans (mul_pos (riemannThetaSaddleL_pos hx0) hx0)
          (mul_lt_saddleDiscriminant hx0)).ne'
      dsimp [Dfun] at hdisc_ne ⊢
      field_simp [hL_ne, hdisc_ne]

private lemma polylogSmooth_inv_riemannThetaSaddleL (m : ℕ) :
    PolylogSmoothAtTop m 0 (fun x ↦ (riemannThetaSaddleL x)⁻¹) := by
  have h := polylogSmooth_inv (polylogSmooth_riemannThetaSaddleL m) ⟨1, one_pos, 0, by
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_riemannThetaSaddleL_atTop 1)
    filter_upwards [eventually_ge_atTop (max X₀ 1)] with x hx
    have hL1 : 1 ≤ riemannThetaSaddleL x := hX₀ x ((le_max_left X₀ 1).trans hx)
    rw [zpow_zero, mul_one, pow_zero, div_one, abs_of_pos (by linarith)]
    exact hL1⟩
  simpa using h

private lemma polylogSmooth_riemannThetaSaddleK (m : ℕ) :
    PolylogSmoothAtTop m 1 riemannThetaSaddleK := by
  have hL_inv := polylogSmooth_inv_riemannThetaSaddleL m
  have h1 : PolylogSmoothAtTop m 0
      (fun x ↦ (riemannThetaSaddleL x)⁻¹ + ((riemannThetaSaddleL x) ^ 2)⁻¹) := by
    have hsq : PolylogSmoothAtTop m 0 (fun x ↦ ((riemannThetaSaddleL x) ^ 2)⁻¹) := by
      have hp2 : PolylogSmoothAtTop m 0 (fun x ↦ ((riemannThetaSaddleL x)⁻¹) ^ 2) := by
        simpa using polylogSmooth_pow hL_inv 2
      refine polylogSmooth_congr (Eventually.of_forall fun x ↦ ?_) hp2
      dsimp only; rw [inv_pow]
    exact polylogSmooth_add hL_inv hsq
  have hmul : PolylogSmoothAtTop m 1
      (fun x ↦ ((riemannThetaSaddleL x)⁻¹ + ((riemannThetaSaddleL x) ^ 2)⁻¹) * x) := by
    simpa using polylogSmooth_mul h1 (by simpa using polylogSmooth_add_const_id 0 m)
  refine polylogSmooth_congr (Eventually.of_forall fun x ↦ (riemannThetaSaddleK_def x).symm) ?_
  exact polylogSmooth_sub hmul (polylogSmooth_const (3 / 4) m zero_le_one)

private lemma polylogSmooth_inv_riemannThetaSaddleK (m : ℕ) :
    PolylogSmoothAtTop m (-1) (fun x ↦ (riemannThetaSaddleK x)⁻¹) := by
  refine polylogSmooth_inv (polylogSmooth_riemannThetaSaddleK m) ⟨1, one_pos, 1, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with x hx0
  have hL := riemannThetaSaddleL_pos hx0
  have hKb := riemannThetaSaddleK_bounds hx0
  rw [zpow_one, one_mul, pow_one, abs_of_pos hKb.1]
  exact (div_le_div_of_nonneg_left hx0.le hL (by linarith)).trans hKb.2.1.le

/-- Doubling bound `riemannThetaSaddleL y < riemannThetaSaddleL x + 1` whenever `0 < y ≤ 2 * x` and
`0 < x`. -/
theorem riemannThetaSaddleL_lt_add_one_of_le_two_mul {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : y ≤ 2 * x) :
    riemannThetaSaddleL y < riemannThetaSaddleL x + 1 := by
  set L : ℝ := riemannThetaSaddleL x
  have hL : 0 < L := riemannThetaSaddleL_pos hx
  have hspec := riemannThetaSaddleL_spec hx
  have hmap_gt : y < riemannThetaSaddleMap (L + 1) := by
    rw [riemannThetaSaddleMap_def, Real.exp_add]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have heL : 1 + L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    set A : ℝ := Real.pi * Real.exp L
    set B : ℝ := Real.pi * (Real.exp L * Real.exp 1)
    have hA : 3 * (1 + L) ≤ A := mul_le_mul hpi.le heL (by linarith) Real.pi_pos.le
    have hB : 2 * A ≤ B :=
      calc
        2 * A = Real.pi * (2 * Real.exp L) := by dsimp [A]; ring
        _ ≤ Real.pi * (Real.exp L * Real.exp 1) :=
            mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_pos L]) Real.pi_pos.le
    have hspecA : L * (A + 3 / 4) = x := hspec
    have hLB : (L + 1) * (2 * A + 3 / 4) ≤ (L + 1) * (B + 3 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have hlt := strictMonoOn_riemannThetaSaddleL hy (lt_trans hy hmap_gt) hmap_gt
  rwa [riemannThetaSaddleL_map (by positivity)] at hlt

private lemma zpow_shift_le {x y : ℝ} (hx1 : 1 ≤ x) (hlo : x / 2 ≤ y) (hhi : y ≤ 2 * x)
    (k : ℤ) : y ^ k ≤ (2 : ℝ) ^ k.natAbs * x ^ k := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [Int.natAbs_natCast, zpow_natCast, zpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ hy0.le hhi n
  · obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hk
    rw [Int.natAbs_negSucc, zpow_negSucc, zpow_negSucc]
    have hpow : (x / 2) ^ (n + 1) ≤ y ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) hlo (n + 1)
    calc
      (y ^ (n + 1))⁻¹ ≤ ((x / 2) ^ (n + 1))⁻¹ := inv_anti₀ (by positivity) hpow
      _ = (2 : ℝ) ^ (n + 1) * (x ^ (n + 1))⁻¹ := by
          rw [div_pow, inv_div, div_eq_mul_inv]

private lemma polylogSmooth_shift {m : ℕ} {k : ℤ} {f : ℝ → ℝ}
    (hf : PolylogSmoothAtTop m k f) (c : ℝ) :
    PolylogSmoothAtTop m k (fun x ↦ f (x + c)) := by
  induction m generalizing k f with
  | zero =>
    obtain ⟨X_c, hXc⟩ := eventually_atTop.mp hf.1
    obtain ⟨A, C, hC, hbd⟩ := hf.2
    obtain ⟨X_b, hXb⟩ := eventually_atTop.mp hbd
    refine ⟨?_, A, C * (2 : ℝ) ^ A * (2 : ℝ) ^ k.natAbs, by positivity, ?_⟩
    · filter_upwards [eventually_ge_atTop (X_c - c)] with x hx
      exact ContinuousAt.comp (f := fun y ↦ y + c) (hXc (x + c) (by linarith))
        (continuousAt_id.add continuousAt_const)
    · filter_upwards [eventually_ge_atTop (max (X_b - c) (max 2 (2 * |c|)))] with x hx
      have hx_b : X_b ≤ x + c := by linarith [(le_max_left _ _).trans hx]
      have hx2 : 2 ≤ x := (le_max_left 2 (2 * |c|)).trans ((le_max_right _ _).trans hx)
      have hxc_abs : 2 * |c| ≤ x := (le_max_right 2 (2 * |c|)).trans ((le_max_right _ _).trans hx)
      have hc_bd := abs_le.mp (show |c| ≤ x / 2 by linarith)
      have hlo : x / 2 ≤ x + c := by linarith
      have hhi : x + c ≤ 2 * x := by linarith
      have hL_le : riemannThetaSaddleL (x + c) + 1 ≤ 2 * (riemannThetaSaddleL x + 1) := by
        have := riemannThetaSaddleL_lt_add_one_of_le_two_mul (by linarith) (by linarith) hhi
        have := riemannThetaSaddleL_pos (by linarith : 0 < x)
        linarith
      have hLA : (riemannThetaSaddleL (x + c) + 1) ^ A ≤
          (2 : ℝ) ^ A * (riemannThetaSaddleL x + 1) ^ A := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith [riemannThetaSaddleL_pos (by linarith : 0 < x + c)])
          hL_le A
      have hzk := zpow_shift_le (by linarith) hlo hhi k
      have hfb := hXb (x + c) hx_b
      calc
        |f (x + c)| ≤ C * (riemannThetaSaddleL (x + c) + 1) ^ A * (x + c) ^ k := hfb
        _ ≤ C * ((2 : ℝ) ^ A * (riemannThetaSaddleL x + 1) ^ A) *
              ((2 : ℝ) ^ k.natAbs * x ^ k) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hLA hC) hzk
              (zpow_nonneg (by linarith) k) (by
                have := riemannThetaSaddleL_pos (by linarith : 0 < x); positivity)
        _ = C * (2 : ℝ) ^ A * (2 : ℝ) ^ k.natAbs *
              (riemannThetaSaddleL x + 1) ^ A * x ^ k := by ring
  | succ m ih =>
    have h0 := ih (polylogSmooth_of_succ hf)
    obtain ⟨A, C, hC, hbd⟩ := polylogSmooth_bound h0
    obtain ⟨X_d, hXd⟩ := eventually_atTop.mp hf.1
    refine ⟨?_, ⟨A, C, hC, hbd⟩, ?_⟩
    · filter_upwards [eventually_ge_atTop (X_d - c)] with x hx
      exact (hXd (x + c) (by linarith)).comp x (differentiableAt_id.add (differentiableAt_const c))
    · refine polylogSmooth_congr ?_ (ih hf.2.2)
      filter_upwards [eventually_ge_atTop (X_d - c)] with x hx
      have hd := (hXd (x + c) (by linarith)).hasDerivAt.comp x
        ((hasDerivAt_id x).add (hasDerivAt_const x c))
      rw [add_zero, mul_one] at hd
      exact hd.deriv.symm

private lemma polylogSmooth_shift_sub {m : ℕ} {k : ℤ} {f : ℝ → ℝ}
    (hf_d : ∀ᶠ x in atTop, DifferentiableAt ℝ f x)
    (hd : PolylogSmoothAtTop m k (deriv f)) {c : ℝ} (hc : 0 ≤ c) :
    PolylogSmoothAtTop m k (fun x ↦ f (x + c) - f x) := by
  have hmvt_bd : ∀ {k' : ℤ} {g : ℝ → ℝ},
      (∀ᶠ x in atTop, DifferentiableAt ℝ g x) →
      PolylogSmoothAtTop 0 k' (deriv g) →
      ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop,
        |g (x + c) - g x| ≤ C * (riemannThetaSaddleL x + 1) ^ A * x ^ k' := by
    intro k' g hg_d hdg
    obtain ⟨X_d, hXd⟩ := eventually_atTop.mp hg_d
    obtain ⟨A, C, hC, hbd⟩ := hdg.2
    obtain ⟨X_b, hXb⟩ := eventually_atTop.mp hbd
    refine ⟨A, c * (C * (2 : ℝ) ^ A * (2 : ℝ) ^ k'.natAbs), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (max (max X_d X_b) (max 2 (2 * c)))] with x hx
    have hx_d : X_d ≤ x := (le_max_left X_d X_b).trans ((le_max_left _ _).trans hx)
    have hx_b : X_b ≤ x := (le_max_right X_d X_b).trans ((le_max_left _ _).trans hx)
    have hx2 : 2 ≤ x := (le_max_left 2 (2 * c)).trans ((le_max_right _ _).trans hx)
    have hxc : 2 * c ≤ x := (le_max_right 2 (2 * c)).trans ((le_max_right _ _).trans hx)
    have hd_on : ∀ t ∈ Icc x (x + c), HasDerivWithinAt g (deriv g t) (Icc x (x + c)) t :=
      fun t ht ↦ (hXd t (hx_d.trans ht.1)).hasDerivAt.hasDerivWithinAt
    have hbd_on : ∀ t ∈ Icc x (x + c), ‖deriv g t‖ ≤
        C * (2 : ℝ) ^ A * (2 : ℝ) ^ k'.natAbs *
          (riemannThetaSaddleL x + 1) ^ A * x ^ k' := by
      intro t ht
      have hbt := hXb t (hx_b.trans ht.1)
      have hLt : riemannThetaSaddleL t + 1 ≤ 2 * (riemannThetaSaddleL x + 1) := by
        have := riemannThetaSaddleL_lt_add_one_of_le_two_mul (by linarith : 0 < x)
          (by linarith [ht.1] : 0 < t) (by linarith [ht.2] : t ≤ 2 * x)
        have := riemannThetaSaddleL_pos (by linarith : 0 < x)
        linarith
      have hLA : (riemannThetaSaddleL t + 1) ^ A ≤
          (2 : ℝ) ^ A * (riemannThetaSaddleL x + 1) ^ A := by
        rw [← mul_pow]
        exact pow_le_pow_left₀
          (by linarith [riemannThetaSaddleL_pos (by linarith [ht.1] : 0 < t)]) hLt A
      have hzt := zpow_shift_le (by linarith : 1 ≤ x)
        (by linarith [ht.1] : x / 2 ≤ t) (by linarith [ht.2] : t ≤ 2 * x) k'
      rw [Real.norm_eq_abs]
      exact hbt.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hLA hC) hzt
        (zpow_nonneg (by linarith [ht.1]) k') (by
          have := riemannThetaSaddleL_pos (by linarith : 0 < x); positivity)).trans_eq (by ring))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hd_on hbd_on (convex_Icc x (x + c)) (left_mem_Icc.mpr (by linarith))
      (right_mem_Icc.mpr (by linarith))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hc] at hmvt
    exact hmvt.trans_eq (by ring)
  induction m generalizing k f with
  | zero =>
    obtain ⟨X_d, hXd⟩ := eventually_atTop.mp hf_d
    refine ⟨?_, hmvt_bd hf_d hd⟩
    filter_upwards [eventually_ge_atTop X_d] with x hx
    exact (ContinuousAt.comp (f := fun y ↦ y + c) (hXd (x + c) (by linarith)).continuousAt
      (continuousAt_id.add continuousAt_const)).sub (hXd x hx).continuousAt
  | succ m ih =>
    obtain ⟨X_d, hXd⟩ := eventually_atTop.mp hf_d
    refine ⟨?_, hmvt_bd hf_d (polylogSmooth_of_le (Nat.zero_le _) hd), ?_⟩
    · filter_upwards [eventually_ge_atTop X_d] with x hx
      exact ((hXd (x + c) (by linarith)).comp x
        (differentiableAt_id.add (differentiableAt_const c))).sub (hXd x hx)
    · refine polylogSmooth_congr ?_ (ih hd.1 hd.2.2)
      filter_upwards [eventually_ge_atTop X_d] with x hx
      have hd1 := (hXd (x + c) (by linarith)).hasDerivAt.comp x
        ((hasDerivAt_id x).add (hasDerivAt_const x c))
      rw [add_zero, mul_one] at hd1
      exact (hd1.sub (hXd x hx).hasDerivAt).deriv.symm

private lemma polylogSmooth_poly_eval (P : ℚ[X]) (m : ℕ) :
    PolylogSmoothAtTop m 0
      (fun x ↦ (P.map (algebraMap ℚ ℝ)).eval (riemannThetaSaddleL x)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.map_add, Polynomial.eval_add] using polylogSmooth_add hp hq
  | monomial n a =>
    have hpow := polylogSmooth_pow (polylogSmooth_riemannThetaSaddleL m) n
    rw [mul_zero] at hpow
    have hmul := polylogSmooth_mul (polylogSmooth_const (algebraMap ℚ ℝ a) m le_rfl) hpow
    rw [zero_add] at hmul
    simpa [Polynomial.map_monomial, Polynomial.eval_monomial] using hmul

private lemma polylogSmooth_riemannThetaAsympCoeff (k m : ℕ) :
    PolylogSmoothAtTop m 0 (fun x ↦ riemannThetaAsympCoeff k (riemannThetaSaddleL x)) := by
  have hnum := polylogSmooth_poly_eval (riemannThetaAsympNum k) m
  have hLp1 : PolylogSmoothAtTop m 0 (fun x ↦ riemannThetaSaddleL x + 1) :=
    polylogSmooth_add (polylogSmooth_riemannThetaSaddleL m) (polylogSmooth_const 1 m le_rfl)
  have hpow := polylogSmooth_pow hLp1 (3 * k)
  rw [mul_zero] at hpow
  have hinv := polylogSmooth_inv hpow ⟨1, one_pos, 0, by
    filter_upwards [eventually_gt_atTop 0] with x hx0
    have hL := riemannThetaSaddleL_pos hx0
    rw [zpow_zero, mul_one, pow_zero, div_one, abs_of_pos (by positivity)]
    exact one_le_pow₀ (by linarith)⟩
  rw [neg_zero] at hinv
  have hprod := polylogSmooth_mul hnum hinv
  rw [zero_add] at hprod
  refine polylogSmooth_congr (Eventually.of_forall fun x ↦ ?_) hprod
  dsimp only
  rw [riemannThetaAsympCoeff_def, div_eq_mul_inv]

/-! ### 3. Derivatives of $\log \mathrm{riemannThetaPrefactor}$ and `xiCombSmooth` -/

/-- Exact logarithmic derivative of `riemannThetaPrefactor`:
$$\log L(x) + \frac{L(x) - 1}{2 L(x)^2 K(x)} + \frac{x(L(x) + 2)}{2 L(x)^4 K(x)^2}.$$ -/
noncomputable def xiLogPrefactorSlope (x : ℝ) : ℝ :=
  let L := riemannThetaSaddleL x
  let K := riemannThetaSaddleK x
  Real.log L + (L - 1) / (2 * L ^ 2 * K) + x * (L + 2) / (2 * L ^ 4 * K ^ 2)

/-- Definitional formula for `xiLogPrefactorSlope`. -/
theorem xiLogPrefactorSlope_def (x : ℝ) :
    xiLogPrefactorSlope x =
      Real.log (riemannThetaSaddleL x) +
        (riemannThetaSaddleL x - 1) / (2 * (riemannThetaSaddleL x) ^ 2 * riemannThetaSaddleK x) +
        x * (riemannThetaSaddleL x + 2) /
          (2 * (riemannThetaSaddleL x) ^ 4 * (riemannThetaSaddleK x) ^ 2) :=
  rfl

/-- Exact expansion of `Real.log (riemannThetaPrefactor x)` for `x > 0`. -/
theorem log_riemannThetaPrefactor_eq {x : ℝ} (hx : 0 < x) :
    Real.log (riemannThetaPrefactor x) =
      Real.log (Real.sqrt (2 * Real.pi)) +
        x * Real.log (riemannThetaSaddleL x) -
        (1 / 2 : ℝ) * Real.log (riemannThetaSaddleK x) +
        riemannThetaSaddleL x / 4 - x / riemannThetaSaddleL x + 3 / 4 := by
  set L : ℝ := riemannThetaSaddleL x
  set K : ℝ := riemannThetaSaddleK x
  have hL : 0 < L := riemannThetaSaddleL_pos hx
  have hK : 0 < K := (riemannThetaSaddleK_bounds hx).1
  have hdisc_eq : (1 + L) * x - 3 / 4 * L ^ 2 = L ^ 2 * K := by
    have := riemannThetaSaddleK_eq_div hx
    have hL_ne : riemannThetaSaddleL x ≠ 0 := hL.ne'
    field_simp [hL_ne] at this
    dsimp only [L, K]
    linarith
  have hsqrt_disc : Real.sqrt ((1 + L) * x - 3 / 4 * L ^ 2) = L * Real.sqrt K := by
    rw [hdisc_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq hL.le]
  have hquot : L ^ (x + 1) / Real.sqrt ((1 + L) * x - 3 / 4 * L ^ 2) =
      L ^ x / Real.sqrt K := by
    rw [hsqrt_disc, Real.rpow_add_one hL.ne' x]
    have hL_ne : L ≠ 0 := hL.ne'
    have hsK_ne : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
    field_simp [hL_ne, hsK_ne]
  rw [riemannThetaPrefactor_def]
  change Real.log (Real.sqrt (2 * Real.pi) * (L ^ (x + 1) /
      Real.sqrt ((1 + L) * x - 3 / 4 * L ^ 2)) * Real.exp (L / 4 - x / L + 3 / 4)) = _
  rw [hquot, Real.log_mul (mul_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)).ne'
      (Real.exp_pos _).ne',
    Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (by positivity),
    Real.log_div (Real.rpow_pos_of_pos hL x).ne' (Real.sqrt_pos.mpr hK).ne',
    Real.log_rpow hL, Real.log_sqrt hK.le, Real.log_exp]
  ring

private lemma hasDerivAt_riemannThetaSaddleK {x : ℝ} (hx : 0 < x) :
    HasDerivAt riemannThetaSaddleK
      ((riemannThetaSaddleL x + 1) / (riemannThetaSaddleL x) ^ 2 -
        x * (riemannThetaSaddleL x + 2) /
          ((riemannThetaSaddleL x) ^ 4 * riemannThetaSaddleK x)) x := by
  set L : ℝ := riemannThetaSaddleL x
  set K : ℝ := riemannThetaSaddleK x
  have hL : 0 < L := riemannThetaSaddleL_pos hx
  have hK : 0 < K := (riemannThetaSaddleK_bounds hx).1
  have hdL := hasDerivAt_riemannThetaSaddleL hx
  have hdL_inv : HasDerivAt (fun t ↦ (riemannThetaSaddleL t)⁻¹)
      (-(1 / (L * K)) / L ^ 2) x := hdL.inv hL.ne'
  have hdL2_inv := hdL_inv.mul hdL_inv
  have hd_prod := ((hdL_inv.add hdL2_inv).mul (hasDerivAt_id x)).sub_const (3 / 4 : ℝ)
  refine (hd_prod.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.add_apply, Pi.mul_apply, id]
    rw [riemannThetaSaddleK_def, sq, mul_inv]
  · dsimp [L, K, id]
    have hL_ne : riemannThetaSaddleL x ≠ 0 := hL.ne'
    have hK_ne : riemannThetaSaddleK x ≠ 0 := hK.ne'
    field_simp [hL_ne, hK_ne]
    ring

/-- Exact `HasDerivAt` formula for `Real.log (riemannThetaPrefactor t)` on `(0, ∞)`. -/
theorem hasDerivAt_log_riemannThetaPrefactor {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.log (riemannThetaPrefactor t)) (xiLogPrefactorSlope x) x := by
  set L : ℝ := riemannThetaSaddleL x
  set K : ℝ := riemannThetaSaddleK x
  have hL : 0 < L := riemannThetaSaddleL_pos hx
  have hK : 0 < K := (riemannThetaSaddleK_bounds hx).1
  have hdL := hasDerivAt_riemannThetaSaddleL hx
  have hdK := hasDerivAt_riemannThetaSaddleK hx
  have hd_xlogL : HasDerivAt (fun t ↦ t * Real.log (riemannThetaSaddleL t))
      (1 * Real.log L + x * ((1 / (L * K)) / L)) x :=
    (hasDerivAt_id x).mul (hdL.log hL.ne')
  have hd_logK : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.log (riemannThetaSaddleK t))
      ((1 / 2 : ℝ) * (((L + 1) / L ^ 2 - x * (L + 2) / (L ^ 4 * K)) / K)) x :=
    (hdK.log hK.ne').const_mul (1 / 2 : ℝ)
  have hd_L4 : HasDerivAt (fun t ↦ riemannThetaSaddleL t / 4) ((1 / (L * K)) / 4) x :=
    hdL.div_const 4
  have hd_xdivL : HasDerivAt (fun t ↦ t / riemannThetaSaddleL t)
      ((1 * L - x * (1 / (L * K))) / L ^ 2) x :=
    (hasDerivAt_id x).div hdL hL.ne'
  have hd_sum := ((((hasDerivAt_const x (Real.log (Real.sqrt (2 * Real.pi)))).add hd_xlogL).sub
    hd_logK).add hd_L4).sub hd_xdivL |>.add_const (3 / 4 : ℝ)
  have hev : (fun t ↦ Real.log (Real.sqrt (2 * Real.pi)) +
        t * Real.log (riemannThetaSaddleL t) -
        (1 / 2 : ℝ) * Real.log (riemannThetaSaddleK t) +
        riemannThetaSaddleL t / 4 - t / riemannThetaSaddleL t + 3 / 4) =ᶠ[𝓝 x]
      (fun t ↦ Real.log (riemannThetaPrefactor t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact (log_riemannThetaPrefactor_eq ht).symm
  refine (hd_sum.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [xiLogPrefactorSlope_def]
  change 0 + (1 * Real.log L + x * (1 / (L * K) / L)) -
      1 / 2 * (((L + 1) / L ^ 2 - x * (L + 2) / (L ^ 4 * K)) / K) +
      1 / (L * K) / 4 - (1 * L - x * (1 / (L * K))) / L ^ 2 =
    Real.log L + (L - 1) / (2 * L ^ 2 * K) + x * (L + 2) / (2 * L ^ 4 * K ^ 2)
  have hx_eq : x = (L ^ 2 * K + 3 / 4 * L ^ 2) / (1 + L) := by
    have h1 := riemannThetaSaddleK_eq_div hx
    have hL_ne : riemannThetaSaddleL x ≠ 0 := hL.ne'
    field_simp [hL_ne] at h1
    have hrel : (1 + L) * x = L ^ 2 * K + 3 / 4 * L ^ 2 := by dsimp only [L, K]; linarith
    exact eq_div_of_mul_eq (by positivity) (by linarith)
  rw [hx_eq]
  field_simp
  ring

private lemma differentiableAt_xiLogPrefactorSlope {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ xiLogPrefactorSlope x := by
  rw [show xiLogPrefactorSlope = fun u ↦
    Real.log (riemannThetaSaddleL u) +
      (riemannThetaSaddleL u - 1) /
        (2 * (riemannThetaSaddleL u) ^ 2 * riemannThetaSaddleK u) +
      u * (riemannThetaSaddleL u + 2) /
        (2 * (riemannThetaSaddleL u) ^ 4 * (riemannThetaSaddleK u) ^ 2) from rfl]
  have hdL := (hasDerivAt_riemannThetaSaddleL hx).differentiableAt
  have hdK := (hasDerivAt_riemannThetaSaddleK hx).differentiableAt
  have hL := riemannThetaSaddleL_pos hx
  have hK := (riemannThetaSaddleK_bounds hx).1
  exact ((hdL.log hL.ne').add
    ((hdL.sub (differentiableAt_const 1)).div
      (((differentiableAt_const 2).mul (hdL.pow 2)).mul hdK)
      (by dsimp only [Pi.mul_apply, Pi.pow_apply]; positivity))).add
    ((differentiableAt_id.mul (hdL.add (differentiableAt_const 2))).div
      (((differentiableAt_const 2).mul (hdL.pow 4)).mul (hdK.pow 2))
      (by positivity))

private lemma polylogSmooth_deriv_xiLogPrefactorSlope (m : ℕ) :
    PolylogSmoothAtTop m (-1) (deriv xiLogPrefactorSlope) ∧
      ∃ A : ℕ, (fun x : ℝ ↦ deriv xiLogPrefactorSlope x -
        1 / ((riemannThetaSaddleL x) ^ 2 * riemannThetaSaddleK x)) =O[atTop]
          (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ A / x ^ 2) := by
  have hL := polylogSmooth_riemannThetaSaddleL
  have hLinv := polylogSmooth_inv_riemannThetaSaddleL
  have hKinv := polylogSmooth_inv_riemannThetaSaddleK
  let remSlope : ℝ → ℝ := fun x ↦
    (riemannThetaSaddleL x - 1) * (2 : ℝ)⁻¹ * ((riemannThetaSaddleL x)⁻¹) ^ 2 *
      (riemannThetaSaddleK x)⁻¹ +
    x * (riemannThetaSaddleL x + 2) * (2 : ℝ)⁻¹ * ((riemannThetaSaddleL x)⁻¹) ^ 4 *
      ((riemannThetaSaddleK x)⁻¹) ^ 2
  have hrem_sm : ∀ r : ℕ, PolylogSmoothAtTop r (-1) remSlope := fun r ↦ by
    have ht1 : PolylogSmoothAtTop r (-1)
        (fun x ↦ (riemannThetaSaddleL x - 1) * (2 : ℝ)⁻¹ *
          ((riemannThetaSaddleL x)⁻¹) ^ 2 * (riemannThetaSaddleK x)⁻¹) := by
      have ha := polylogSmooth_mul
        (polylogSmooth_sub (hL r) (polylogSmooth_const 1 r le_rfl))
        (polylogSmooth_const (2 : ℝ)⁻¹ r le_rfl)
      have hb := polylogSmooth_pow (hLinv r) 2
      have hc := polylogSmooth_mul (polylogSmooth_mul ha hb) (hKinv r)
      simpa using hc
    have ht2 : PolylogSmoothAtTop r (-1)
        (fun x ↦ x * (riemannThetaSaddleL x + 2) * (2 : ℝ)⁻¹ *
          ((riemannThetaSaddleL x)⁻¹) ^ 4 * ((riemannThetaSaddleK x)⁻¹) ^ 2) := by
      have ha : PolylogSmoothAtTop r 1 (fun x ↦ x * (riemannThetaSaddleL x + 2)) := by
        simpa using polylogSmooth_mul (by simpa using polylogSmooth_add_const_id 0 r)
          (polylogSmooth_add (hL r) (polylogSmooth_const 2 r le_rfl))
      have hb := polylogSmooth_mul (polylogSmooth_const (2 : ℝ)⁻¹ r le_rfl)
        (polylogSmooth_pow (hLinv r) 4)
      rw [mul_zero, zero_add] at hb
      have hc := polylogSmooth_mul (polylogSmooth_mul ha hb) (polylogSmooth_pow (hKinv r) 2)
      rw [show (1 : ℤ) + 0 + (2 : ℕ) * (-1 : ℤ) = -1 by omega] at hc
      refine polylogSmooth_congr (Eventually.of_forall fun x ↦ ?_) hc
      dsimp only; ring
    exact polylogSmooth_add ht1 ht2
  have hlogL_der : ∀ r : ℕ, PolylogSmoothAtTop r (-1)
      (fun x ↦ 1 / ((riemannThetaSaddleL x) ^ 2 * riemannThetaSaddleK x)) := fun r ↦ by
    have hp := polylogSmooth_mul (polylogSmooth_pow (hLinv r) 2) (hKinv r)
    rw [mul_zero, zero_add] at hp
    refine polylogSmooth_congr (Eventually.of_forall fun x ↦ ?_) hp
    dsimp only; rw [inv_pow]; ring
  have hder_eq : (fun x ↦ 1 / ((riemannThetaSaddleL x) ^ 2 * riemannThetaSaddleK x) +
      deriv remSlope x) =ᶠ[atTop] deriv xiLogPrefactorSlope := by
    have hfn_eq : (fun x ↦ Real.log (riemannThetaSaddleL x) + remSlope x) =ᶠ[atTop]
        xiLogPrefactorSlope := by
      filter_upwards [eventually_gt_atTop 0] with x hx0
      rw [xiLogPrefactorSlope_def]
      dsimp [remSlope]
      have hL_ne : riemannThetaSaddleL x ≠ 0 := (riemannThetaSaddleL_pos hx0).ne'
      have hK_ne : riemannThetaSaddleK x ≠ 0 := (riemannThetaSaddleK_bounds hx0).1.ne'
      field_simp [hL_ne, hK_ne]
      ring
    filter_upwards [eventually_gt_atTop 0, (hrem_sm 1).1,
      eventually_nhds_of_atTop hfn_eq] with x hx0 hd_rem hnhds
    have hL_pos := riemannThetaSaddleL_pos hx0
    have hd_ln : HasDerivAt (fun t ↦ Real.log (riemannThetaSaddleL t))
        (1 / ((riemannThetaSaddleL x) ^ 2 * riemannThetaSaddleK x)) x := by
      refine ((hasDerivAt_riemannThetaSaddleL hx0).log hL_pos.ne').congr_deriv ?_
      have hL_ne : riemannThetaSaddleL x ≠ 0 := hL_pos.ne'
      have hK_ne : riemannThetaSaddleK x ≠ 0 := (riemannThetaSaddleK_bounds hx0).1.ne'
      field_simp [hL_ne, hK_ne]
    rw [← Filter.EventuallyEq.deriv_eq hnhds]
    change _ = deriv ((fun t ↦ Real.log (riemannThetaSaddleL t)) + remSlope) x
    exact (hd_ln.add hd_rem.hasDerivAt).deriv.symm
  have hd_rem_m : PolylogSmoothAtTop m (-2) (deriv remSlope) := (hrem_sm (m + 1)).2.2
  refine ⟨polylogSmooth_congr hder_eq
    (polylogSmooth_add (hlogL_der m) (polylogSmooth_mono (by omega) hd_rem_m)), ?_⟩
  obtain ⟨A, C, hC, hbd⟩ := polylogSmooth_bound (hrem_sm 1).2.2
  refine ⟨A, Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩⟩
  filter_upwards [hder_eq, hbd, eventually_gt_atTop 0] with x heq hbx hx0
  have hL_pos := riemannThetaSaddleL_pos hx0
  rw [← heq, add_sub_cancel_left, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hzp2 : x ^ ((-1 : ℤ) - 1) = (x ^ 2)⁻¹ := by
    rw [show (-1 : ℤ) - 1 = -(2 : ℤ) by omega, zpow_neg, zpow_ofNat]
  rw [hzp2] at hbx
  simpa [div_eq_mul_inv, mul_assoc] using hbx

/-- Second-derivative asymptotic for $\log \mathrm{riemannThetaPrefactor}$:
$$(\log \mathrm{riemannThetaPrefactor})''(x) =
  \frac{1}{L(x)^2 K(x)} + O\!\left(\frac{(L(x) + 1)^A}{x^2}\right).$$ -/
theorem exists_isBigO_deriv2_log_riemannThetaPrefactor :
    ∃ A : ℕ,
      (fun x : ℝ ↦
        (deriv^[2] (fun t ↦ Real.log (riemannThetaPrefactor t))) x -
          1 / ((riemannThetaSaddleL x) ^ 2 * riemannThetaSaddleK x)) =O[atTop]
        (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ A / x ^ 2) := by
  obtain ⟨_, A, hO⟩ := polylogSmooth_deriv_xiLogPrefactorSlope 0
  refine ⟨A, hO.congr' ?_ EventuallyEq.rfl⟩
  have h1 : deriv (fun t ↦ Real.log (riemannThetaPrefactor t)) =ᶠ[atTop]
      xiLogPrefactorSlope := by
    filter_upwards [eventually_gt_atTop 0] with x hx0
    exact (hasDerivAt_log_riemannThetaPrefactor hx0).deriv
  filter_upwards [eventually_nhds_of_atTop h1] with x hnhds
  rw [Function.iterate_succ_apply', Function.iterate_one, Filter.EventuallyEq.deriv_eq hnhds]

/-! ### 4. Smooth Combined Saddle Factor `xiCombSmooth` -/

/-- Truncated saddle-point series $\sum_{k = 0}^M b_k(L(x)) / x^k$. -/
noncomputable def xiThetaSeriesTrunc (M : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (M + 1), riemannThetaAsympCoeff k (riemannThetaSaddleL x) / x ^ k

/-- Definitional formula for `xiThetaSeriesTrunc`. -/
theorem xiThetaSeriesTrunc_def (M : ℕ) (x : ℝ) :
    xiThetaSeriesTrunc M x =
      ∑ k ∈ Finset.range (M + 1), riemannThetaAsympCoeff k (riemannThetaSaddleL x) / x ^ k :=
  rfl

/-- At truncation order `0`, `xiThetaSeriesTrunc 0 x = 1`. -/
@[simp]
theorem xiThetaSeriesTrunc_zero (x : ℝ) : xiThetaSeriesTrunc 0 x = 1 := by
  rw [xiThetaSeriesTrunc_def, Finset.range_one, Finset.sum_singleton, pow_zero, div_one,
    riemannThetaAsympCoeff_zero]

/-- Secondary prefactor ratio
$\mathrm{riemannThetaPrefactor}(x + 2) /
  \bigl(16 (x + 1)(x + 2)\,\mathrm{riemannThetaPrefactor}(x)\bigr)$. -/
noncomputable def xiPrefactorRatioTwo (x : ℝ) : ℝ :=
  riemannThetaPrefactor (x + 2) / (16 * (x + 1) * (x + 2) * riemannThetaPrefactor x)

/-- Definitional formula for `xiPrefactorRatioTwo`. -/
theorem xiPrefactorRatioTwo_def (x : ℝ) :
    xiPrefactorRatioTwo x =
      riemannThetaPrefactor (x + 2) / (16 * (x + 1) * (x + 2) * riemannThetaPrefactor x) :=
  rfl

/-- Combined smooth saddle-point series factor for $\gamma(n)$ at truncation order $M$. -/
noncomputable def xiCombSmooth (M : ℕ) (x : ℝ) : ℝ :=
  xiThetaSeriesTrunc M x - xiPrefactorRatioTwo x * xiThetaSeriesTrunc M (x + 2)

/-- Definitional formula for `xiCombSmooth`. -/
theorem xiCombSmooth_def (M : ℕ) (x : ℝ) :
    xiCombSmooth M x =
      xiThetaSeriesTrunc M x - xiPrefactorRatioTwo x * xiThetaSeriesTrunc M (x + 2) :=
  rfl

/-- Upper bound `riemannThetaPrefactor (x + 2) / riemannThetaPrefactor x ≤
exp 2 * (riemannThetaSaddleL (x + 2)) ^ 2` for `x ≥ 16` with `riemannThetaSaddleL x ≥ 4`. -/
theorem riemannThetaPrefactor_add_two_div_le {x : ℝ} (hx16 : 16 ≤ x)
    (hL4 : 4 ≤ riemannThetaSaddleL x) :
    riemannThetaPrefactor (x + 2) / riemannThetaPrefactor x ≤
      Real.exp 2 * (riemannThetaSaddleL (x + 2)) ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hpre_pos : 0 < riemannThetaPrefactor x := riemannThetaPrefactor_pos hx_pos
  have hpre2_pos : 0 < riemannThetaPrefactor (x + 2) :=
    riemannThetaPrefactor_pos (by linarith)
  have hL2_pos : 0 < riemannThetaSaddleL (x + 2) := riemannThetaSaddleL_pos (by linarith)
  have hdiff : ∀ t ∈ Icc x (x + 2),
      HasDerivWithinAt (fun u ↦ Real.log (riemannThetaPrefactor u))
        (xiLogPrefactorSlope t) (Icc x (x + 2)) t := fun t ht ↦
    (hasDerivAt_log_riemannThetaPrefactor (lt_of_lt_of_le hx_pos ht.1)).hasDerivWithinAt
  have hslope_bd : ∀ t ∈ Icc x (x + 2),
      ‖xiLogPrefactorSlope t‖ ≤ Real.log (riemannThetaSaddleL (x + 2)) + 1 := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hx_pos ht.1
    have hLt_ge4 : 4 ≤ riemannThetaSaddleL t :=
      hL4.trans (strictMonoOn_riemannThetaSaddleL.monotoneOn hx_pos ht_pos ht.1)
    have hLt_le : riemannThetaSaddleL t ≤ riemannThetaSaddleL (x + 2) :=
      strictMonoOn_riemannThetaSaddleL.monotoneOn ht_pos (show 0 < x + 2 by linarith) ht.2
    have hKt_gt : t / riemannThetaSaddleL t < riemannThetaSaddleK t :=
      (riemannThetaSaddleK_bounds ht_pos).2.1
    have hKt_pos : 0 < riemannThetaSaddleK t := (riemannThetaSaddleK_bounds ht_pos).1
    have hKt_lt : t < riemannThetaSaddleL t * riemannThetaSaddleK t :=
      (div_lt_iff₀' (by linarith)).mp hKt_gt
    have hLK_ge : 16 ≤ riemannThetaSaddleL t * riemannThetaSaddleK t := by linarith [ht.1]
    have hLt_pos : 0 < riemannThetaSaddleL t := by linarith
    have hLt_sub : 0 ≤ riemannThetaSaddleL t - 1 := by linarith
    have hln_nn : 0 ≤ Real.log (riemannThetaSaddleL t) := Real.log_nonneg (by linarith)
    rw [xiLogPrefactorSlope_def, Real.norm_of_nonneg (by positivity)]
    have hln_le : Real.log (riemannThetaSaddleL t) ≤ Real.log (riemannThetaSaddleL (x + 2)) :=
      Real.log_le_log (by linarith) hLt_le
    have h1 : (riemannThetaSaddleL t - 1) /
        (2 * (riemannThetaSaddleL t) ^ 2 * riemannThetaSaddleK t) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : t * (riemannThetaSaddleL t + 2) /
        (2 * (riemannThetaSaddleL t) ^ 4 * (riemannThetaSaddleK t) ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hKt_t : t ≤ riemannThetaSaddleL t * riemannThetaSaddleK t := hKt_lt.le
      have hL2 : riemannThetaSaddleL t + 2 ≤ 2 * riemannThetaSaddleL t := by linarith
      have hprod : t * (riemannThetaSaddleL t + 2) ≤
          2 * (riemannThetaSaddleL t) ^ 2 * riemannThetaSaddleK t := by
        calc
          t * (riemannThetaSaddleL t + 2)
            ≤ (riemannThetaSaddleL t * riemannThetaSaddleK t) * (2 * riemannThetaSaddleL t) :=
              mul_le_mul hKt_t hL2 (by positivity) (by positivity)
          _ = 2 * (riemannThetaSaddleL t) ^ 2 * riemannThetaSaddleK t := by ring
      have hge1 : 1 ≤ (riemannThetaSaddleL t) ^ 2 * riemannThetaSaddleK t := by nlinarith
      nlinarith [pow_nonneg hLt_pos.le 2]
    linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff hslope_bd (convex_Icc x (x + 2)) (left_mem_Icc.mpr (by linarith))
    (right_mem_Icc.mpr (by linarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show x + 2 - x = 2 by ring,
    abs_of_pos (two_pos : (0 : ℝ) < 2)] at hmvt
  have hlog_le : Real.log (riemannThetaPrefactor (x + 2) / riemannThetaPrefactor x) ≤
      2 + 2 * Real.log (riemannThetaSaddleL (x + 2)) := by
    rw [Real.log_div hpre2_pos.ne' hpre_pos.ne']
    linarith [(abs_le.mp hmvt).2]
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (div_pos hpre2_pos hpre_pos), Real.exp_add,
    show 2 * Real.log (riemannThetaSaddleL (x + 2)) =
      ((2 : ℕ) : ℝ) * Real.log (riemannThetaSaddleL (x + 2)) by norm_num,
    Real.exp_nat_mul, Real.exp_log hL2_pos] at hexp

private lemma polylogSmooth_of_deriv_log {k : ℤ} {h : ℝ → ℝ}
    (hpos : ∀ᶠ x in atTop, 0 < h x)
    (hdiff : ∀ᶠ x in atTop, DifferentiableAt ℝ h x)
    (hbd0 : ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop,
      h x ≤ C * (riemannThetaSaddleL x + 1) ^ A * x ^ k)
    (hdlog : ∀ m : ℕ, PolylogSmoothAtTop m (-1) (fun x ↦ deriv h x / h x)) :
    ∀ m : ℕ, PolylogSmoothAtTop m k h := by
  obtain ⟨A, C, hC, hbd⟩ := hbd0
  have habs : ∀ᶠ x in atTop, |h x| ≤ C * (riemannThetaSaddleL x + 1) ^ A * x ^ k := by
    filter_upwards [hpos, hbd] with x hx hbx
    rwa [abs_of_pos hx]
  intro m
  induction m with
  | zero => exact ⟨hdiff.mono fun _ hd ↦ hd.continuousAt, A, C, hC, habs⟩
  | succ m ih =>
    refine ⟨hdiff, ⟨A, C, hC, habs⟩, ?_⟩
    have hprod := polylogSmooth_mul ih (hdlog m)
    rw [show k + -1 = k - 1 by omega] at hprod
    refine polylogSmooth_congr ?_ hprod
    filter_upwards [hpos] with x hx
    exact mul_div_cancel₀ (deriv h x) hx.ne'

private lemma polylogSmooth_xiPrefactorRatioTwo (m : ℕ) :
    PolylogSmoothAtTop m (-2) xiPrefactorRatioTwo := by
  let ratioPre : ℝ → ℝ := fun x ↦ riemannThetaPrefactor (x + 2) / riemannThetaPrefactor x
  have hpre_hd : ∀ y > (0 : ℝ),
      HasDerivAt riemannThetaPrefactor
        (riemannThetaPrefactor y * xiLogPrefactorSlope y) y := fun y hy ↦ by
    have hd := ((hasDerivAt_log_riemannThetaPrefactor hy).exp).congr_deriv (by
      rw [Real.exp_log (riemannThetaPrefactor_pos hy)])
    have hev : (fun t ↦ Real.exp (Real.log (riemannThetaPrefactor t))) =ᶠ[𝓝 y]
        riemannThetaPrefactor := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      exact Real.exp_log (riemannThetaPrefactor_pos ht)
    exact hd.congr_of_eventuallyEq hev.symm
  have hr_pos : ∀ᶠ x in atTop, 0 < ratioPre x := by
    filter_upwards [eventually_gt_atTop 0] with x hx0
    exact div_pos (riemannThetaPrefactor_pos (by linarith)) (riemannThetaPrefactor_pos hx0)
  have hr_hd : ∀ x > (0 : ℝ),
      HasDerivAt ratioPre
        (ratioPre x * (xiLogPrefactorSlope (x + 2) - xiLogPrefactorSlope x)) x := fun x hx0 ↦ by
    have hd1 : HasDerivAt (fun t ↦ riemannThetaPrefactor (t + 2))
        (riemannThetaPrefactor (x + 2) * xiLogPrefactorSlope (x + 2)) x := by
      have hc := HasDerivAt.comp x (hpre_hd (x + 2) (by linarith))
        ((hasDerivAt_id x).add (hasDerivAt_const x 2))
      rw [add_zero, mul_one] at hc
      exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hd2 := hpre_hd x hx0
    have hne := (riemannThetaPrefactor_pos hx0).ne'
    refine (hd1.div hd2 hne).congr_deriv ?_
    dsimp [ratioPre]
    field_simp [hne]
  have hr_bd : ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop,
      ratioPre x ≤ C * (riemannThetaSaddleL x + 1) ^ A * x ^ (0 : ℤ) := by
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_riemannThetaSaddleL_atTop 4)
    refine ⟨2, 4 * Real.exp 2, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (max X₀ 16)] with x hx
    have hx16 : 16 ≤ x := (le_max_right X₀ 16).trans hx
    have hL4 : 4 ≤ riemannThetaSaddleL x := hX₀ x ((le_max_left X₀ 16).trans hx)
    have hpre := riemannThetaPrefactor_add_two_div_le hx16 hL4
    have hL2 := riemannThetaSaddleL_lt_add_one_of_le_two_mul (by linarith : 0 < x)
      (by linarith : 0 < x + 2) (by linarith)
    have hL2_pos := riemannThetaSaddleL_pos (by linarith : 0 < x + 2)
    rw [zpow_zero, mul_one]
    calc
      ratioPre x ≤ Real.exp 2 * (riemannThetaSaddleL (x + 2)) ^ 2 := hpre
      _ ≤ Real.exp 2 * (2 * (riemannThetaSaddleL x + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hL2_pos.le (by linarith) 2) (Real.exp_pos 2).le
      _ = 4 * Real.exp 2 * (riemannThetaSaddleL x + 1) ^ 2 := by ring
  have hr_sm : PolylogSmoothAtTop m 0 ratioPre := by
    refine polylogSmooth_of_deriv_log hr_pos
      ((eventually_gt_atTop 0).mono fun x hx0 ↦ (hr_hd x hx0).differentiableAt) hr_bd
      (fun r ↦ ?_) m
    have hsub := polylogSmooth_shift_sub
      ((eventually_gt_atTop 0).mono fun x hx0 ↦ differentiableAt_xiLogPrefactorSlope hx0)
      (polylogSmooth_deriv_xiLogPrefactorSlope r).1 (by norm_num : (0 : ℝ) ≤ 2)
    refine polylogSmooth_congr ?_ hsub
    filter_upwards [eventually_gt_atTop 0, hr_pos] with x hx0 hrp
    rw [(hr_hd x hx0).deriv, mul_div_cancel_left₀ _ hrp.ne']
  have hden : PolylogSmoothAtTop m 2 (fun x ↦ 16 * (x + 1) * (x + 2)) := by
    have h1 := polylogSmooth_mul (polylogSmooth_const 16 m le_rfl)
      (polylogSmooth_add_const_id 1 m)
    rw [zero_add] at h1
    have h2 := polylogSmooth_mul h1 (polylogSmooth_add_const_id 2 m)
    simpa using h2
  have hden_inv := polylogSmooth_inv hden ⟨16, by norm_num, 0, by
    filter_upwards [eventually_ge_atTop 1] with x hx1
    rw [zpow_ofNat, pow_zero, div_one, abs_of_pos (by positivity)]
    nlinarith⟩
  have hprod := polylogSmooth_mul hr_sm hden_inv
  rw [zero_add] at hprod
  refine polylogSmooth_congr (Eventually.of_forall fun x ↦ ?_) hprod
  dsimp only [ratioPre]
  rw [xiPrefactorRatioTwo_def, ← div_eq_mul_inv, div_div, mul_comm (riemannThetaPrefactor x)]

private lemma polylogSmooth_xiThetaSeriesTrunc_sub_one (M m : ℕ) :
    PolylogSmoothAtTop m (-1) (fun x ↦ xiThetaSeriesTrunc M x - 1) := by
  have hterm : ∀ k ∈ Finset.Icc 1 M,
      PolylogSmoothAtTop m (-1)
        (fun x ↦ riemannThetaAsympCoeff k (riemannThetaSaddleL x) / x ^ k) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hxk : PolylogSmoothAtTop m (k : ℤ) (fun x ↦ x ^ k) := by
      simpa using polylogSmooth_pow (polylogSmooth_add_const_id 0 m) k
    have hxk_inv := polylogSmooth_inv hxk ⟨1, one_pos, 0, by
      filter_upwards [eventually_ge_atTop 1] with x hx1
      rw [zpow_natCast, pow_zero, div_one, one_mul, abs_of_pos (by positivity)]⟩
    have hmul := polylogSmooth_mul (polylogSmooth_riemannThetaAsympCoeff k m) hxk_inv
    rw [zero_add] at hmul
    have hmono := polylogSmooth_mono (by omega : -(k : ℤ) ≤ -1) hmul
    exact polylogSmooth_congr (Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm) hmono
  refine polylogSmooth_congr (Eventually.of_forall fun x ↦ ?_)
    (polylogSmooth_sum (Finset.Icc 1 M) hterm)
  dsimp only
  rw [xiThetaSeriesTrunc_def]
  have hu : Finset.range (M + 1) = {0} ∪ Finset.Icc 1 M := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
    omega
  rw [hu, Finset.sum_union (by simp), Finset.sum_singleton, riemannThetaAsympCoeff_zero,
    pow_zero, div_one]
  ring

private lemma polylogSmooth_xiCombSmooth_sub_one (M m : ℕ) :
    PolylogSmoothAtTop m (-1) (fun x ↦ xiCombSmooth M x - 1) := by
  have htr := polylogSmooth_xiThetaSeriesTrunc_sub_one M m
  have htr_full : PolylogSmoothAtTop m 0 (xiThetaSeriesTrunc M) := by
    have h := polylogSmooth_add (polylogSmooth_mono (by omega : (-1 : ℤ) ≤ 0) htr)
      (polylogSmooth_const 1 m le_rfl)
    exact polylogSmooth_congr (Eventually.of_forall fun x ↦ by ring) h
  have hsec := polylogSmooth_mul (polylogSmooth_xiPrefactorRatioTwo m)
    (polylogSmooth_shift htr_full 2)
  rw [add_zero] at hsec
  have hsub := polylogSmooth_sub htr (polylogSmooth_mono (by omega : (-2 : ℤ) ≤ -1) hsec)
  refine polylogSmooth_congr (Eventually.of_forall fun x ↦ ?_) hsub
  dsimp only
  rw [xiCombSmooth_def]; ring

/-- `xiCombSmooth M x → 1` as `x → +∞`. -/
theorem tendsto_xiCombSmooth_one (M : ℕ) :
    Tendsto (xiCombSmooth M) atTop (𝓝 1) := by
  obtain ⟨A, C, hC, hbd⟩ := polylogSmooth_bound (polylogSmooth_xiCombSmooth_sub_one M 0)
  let B : ℕ := max A 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  have hlog := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / (2 * (B : ℝ)) by positivity)
  have hrpow := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (C * (2 : ℝ) ^ B)
  rw [mul_zero] at hrpow
  have ht_sub : Tendsto (fun x : ℝ ↦ xiCombSmooth M x - 1) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow)
    filter_upwards [hbd, eventually_ge_atTop 4, hlog.bound one_pos] with x hbx hx4 hln
    have hx0 : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hL_lt := riemannThetaSaddleL_lt_log hx4
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1), one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hln
    have hLB : riemannThetaSaddleL x + 1 ≤ 2 * x ^ (1 / (2 * (B : ℝ))) := by
      have := Real.one_le_rpow hx1 (show (0 : ℝ) ≤ 1 / (2 * (B : ℝ)) by positivity)
      linarith
    have hpowA : (riemannThetaSaddleL x + 1) ^ A ≤
        (2 : ℝ) ^ B * x ^ (1 / 2 : ℝ) := by
      have h1 : (riemannThetaSaddleL x + 1) ^ A ≤ (riemannThetaSaddleL x + 1) ^ B :=
        pow_le_pow_right₀ (by linarith [riemannThetaSaddleL_pos hx0]) (le_max_left A 1)
      have h2 : (riemannThetaSaddleL x + 1) ^ B ≤ (2 * x ^ (1 / (2 * (B : ℝ)))) ^ B :=
        pow_le_pow_left₀ (by linarith [riemannThetaSaddleL_pos hx0]) hLB B
      have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
      calc
        (riemannThetaSaddleL x + 1) ^ A ≤ (2 * x ^ (1 / (2 * (B : ℝ)))) ^ B := h1.trans h2
        _ = (2 : ℝ) ^ B * x ^ (1 / 2 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0.le,
              show 1 / (2 * (B : ℝ)) * (B : ℝ) = 1 / 2 by field_simp [hB_ne]]
    rw [Real.norm_eq_abs]
    calc
      |xiCombSmooth M x - 1| ≤ C * (riemannThetaSaddleL x + 1) ^ A * x ^ (-1 : ℤ) := hbx
      _ ≤ C * ((2 : ℝ) ^ B * x ^ (1 / 2 : ℝ)) * x ^ (-1 : ℤ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowA hC) (by positivity)
      _ = C * (2 : ℝ) ^ B * x ^ (-(1 / 2 : ℝ)) := by
          rw [zpow_neg_one, ← Real.rpow_neg_one x, ← mul_assoc C ((2 : ℝ) ^ B),
            mul_assoc (C * (2 : ℝ) ^ B), ← Real.rpow_add hx0]
          norm_num
  simpa using ht_sub.add_const (1 : ℝ)

private lemma polylogSmooth_deriv_log_xiCombSmooth (M m : ℕ) :
    PolylogSmoothAtTop m (-2) (deriv (fun x ↦ Real.log (xiCombSmooth M x))) := by
  have hsub := polylogSmooth_xiCombSmooth_sub_one M (m + 1)
  have hd_comb : PolylogSmoothAtTop m (-2) (deriv (xiCombSmooth M)) := by
    refine polylogSmooth_congr ?_ hsub.2.2
    filter_upwards [hsub.1] with x hdx
    have hd : HasDerivAt (fun y ↦ (xiCombSmooth M y - 1) + 1)
        (deriv (xiCombSmooth M - fun _ ↦ 1) x + 0) x :=
      hdx.hasDerivAt.add (hasDerivAt_const x 1)
    rw [add_zero, show (fun y ↦ xiCombSmooth M y - 1 + 1) = xiCombSmooth M from
      funext fun _ ↦ by ring] at hd
    change deriv (xiCombSmooth M - fun _ ↦ 1) x = deriv (xiCombSmooth M) x
    exact hd.deriv.symm
  have hcomb_sm : PolylogSmoothAtTop m 0 (xiCombSmooth M) := by
    have h := polylogSmooth_add
      (polylogSmooth_mono (by omega : (-1 : ℤ) ≤ 0) (polylogSmooth_xiCombSmooth_sub_one M m))
      (polylogSmooth_const 1 m le_rfl)
    exact polylogSmooth_congr (Eventually.of_forall fun _ ↦ by ring) h
  have hgt_half : ∀ᶠ x in atTop, 1 / 2 < xiCombSmooth M x :=
    (tendsto_order.mp (tendsto_xiCombSmooth_one M)).1 (1 / 2) (by norm_num)
  have hinv_sm : PolylogSmoothAtTop m 0 (fun x ↦ (xiCombSmooth M x)⁻¹) := by
    have h := polylogSmooth_inv hcomb_sm ⟨1 / 2, by norm_num, 0, by
      filter_upwards [hgt_half] with x hx
      rw [zpow_zero, mul_one, pow_zero, div_one, abs_of_pos (by linarith)]
      exact hx.le⟩
    simpa using h
  have hprod := polylogSmooth_mul hd_comb hinv_sm
  rw [add_zero] at hprod
  refine polylogSmooth_congr ?_ hprod
  filter_upwards [hgt_half, hsub.1] with x hpos hdx
  have hd_c : DifferentiableAt ℝ (xiCombSmooth M) x := by
    have h := hdx.add (differentiableAt_const 1)
    simpa using h
  rw [(hd_c.hasDerivAt.log (by linarith)).deriv, div_eq_mul_inv]

/-! ### 5. Uniform Taylor Remainder Bound on Compact Shift Windows -/

private lemma taylor_one_dim_rem_le (D : ℕ) {f : ℝ → ℝ} {x U M : ℝ}
    (hd : ∀ j ≤ D, ∀ t ∈ Icc x (x + U), HasDerivAt (deriv^[j] f) ((deriv^[j + 1] f) t) t)
    (hbd : ∀ t ∈ Icc x (x + U), |(deriv^[D + 1] f) t| ≤ M) :
    ∀ u ∈ Icc 0 U,
      |f (x + u) - ∑ j ∈ Finset.range (D + 1), ((deriv^[j] f) x / (j.factorial : ℝ)) * u ^ j| ≤
        M * u ^ (D + 1) / ((D + 1).factorial : ℝ) := by
  induction D generalizing f with
  | zero =>
    intro u hu
    have hd_on : ∀ t ∈ Icc x (x + u), HasDerivWithinAt f (deriv f t) (Icc x (x + u)) t :=
      fun t ht ↦ (hd 0 le_rfl t ⟨ht.1, ht.2.trans (by linarith [hu.2])⟩).hasDerivWithinAt
    have hbd_on : ∀ t ∈ Icc x (x + u), ‖deriv f t‖ ≤ M := fun t ht ↦ by
      rw [Real.norm_eq_abs]
      simpa using hbd t ⟨ht.1, ht.2.trans (by linarith [hu.2])⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hd_on hbd_on (convex_Icc x (x + u)) (left_mem_Icc.mpr (by linarith [hu.1]))
      (right_mem_Icc.mpr (by linarith [hu.1]))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hu.1] at hmvt
    simpa [Finset.range_one] using hmvt
  | succ D ih =>
    have ih_df : ∀ v ∈ Icc 0 U,
        |deriv f (x + v) -
            ∑ i ∈ Finset.range (D + 1), ((deriv^[i] (deriv f)) x / (i.factorial : ℝ)) * v ^ i| ≤
          M * v ^ (D + 1) / ((D + 1).factorial : ℝ) := by
      refine ih (fun i hi t ht ↦ ?_) (fun t ht ↦ ?_)
      · simpa [Function.iterate_succ_apply] using hd (i + 1) (Nat.succ_le_succ hi) t ht
      · simpa [Function.iterate_succ_apply] using hbd t ht
    intro u hu
    let E : ℝ → ℝ := fun v ↦
      f (x + v) - ∑ j ∈ Finset.range (D + 2), ((deriv^[j] f) x / (j.factorial : ℝ)) * v ^ j
    let E' : ℝ → ℝ := fun v ↦
      deriv f (x + v) -
        ∑ i ∈ Finset.range (D + 1), ((deriv^[i] (deriv f)) x / (i.factorial : ℝ)) * v ^ i
    have hE0 : E 0 = 0 := by
      dsimp [E]
      rw [add_zero, Finset.sum_range_succ']
      simp [zero_pow]
    have hE_hd : ∀ v ∈ Icc 0 u, HasDerivAt E (E' v) v := by
      intro v hv
      have hfu : HasDerivAt (fun w ↦ f (x + w)) (deriv f (x + v)) v := by
        have h := HasDerivAt.comp v (hd 0 (Nat.zero_le _) (x + v)
          ⟨by linarith [hv.1], by linarith [hv.2, hu.2]⟩)
          ((hasDerivAt_const v x).add (hasDerivAt_id v))
        exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      have hpoly : HasDerivAt
          (fun w ↦ ∑ j ∈ Finset.range (D + 2), ((deriv^[j] f) x / (j.factorial : ℝ)) * w ^ j)
          (∑ i ∈ Finset.range (D + 1),
            ((deriv^[i] (deriv f)) x / (i.factorial : ℝ)) * v ^ i) v := by
        have hs := HasDerivAt.sum (u := Finset.range (D + 2))
          (A := fun j w ↦ ((deriv^[j] f) x / (j.factorial : ℝ)) * w ^ j)
          (A' := fun j ↦ if j = 0 then 0
            else ((deriv^[j] f) x / (j.factorial : ℝ)) * ((j : ℝ) * v ^ (j - 1)))
          (x := v) fun j _ ↦ by
            rcases j with _ | i
            · simp only [↓reduceIte, Function.iterate_zero_apply, Nat.factorial_zero,
                Nat.cast_one, div_one, pow_zero, mul_one]
              exact hasDerivAt_const v (f x)
            · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              exact (hasDerivAt_pow (i + 1) v).const_mul
                ((deriv^[i + 1] f) x / ((i + 1).factorial : ℝ))
        have hsum : HasDerivAt
            (fun w ↦ ∑ j ∈ Finset.range (D + 2), ((deriv^[j] f) x / (j.factorial : ℝ)) * w ^ j)
            (∑ j ∈ Finset.range (D + 2),
              if j = 0 then 0
              else ((deriv^[j] f) x / (j.factorial : ℝ)) * ((j : ℝ) * v ^ (j - 1))) v :=
          hs.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp only [Finset.sum_apply])
        refine hsum.congr_deriv ?_
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Function.iterate_succ_apply,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hi_ne : ((i : ℝ) + 1) ≠ 0 := by positivity
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
          show (deriv^[i] (deriv f)) x * (((i : ℝ) + 1) * v ^ i) =
            ((i : ℝ) + 1) * ((deriv^[i] (deriv f)) x * v ^ i) by ring]
        exact mul_div_mul_left _ _ hi_ne
      exact hfu.sub hpoly
    let Bnd : ℝ → ℝ := fun v ↦ M * v ^ (D + 2) / ((D + 2).factorial : ℝ)
    have hBnd0 : Bnd 0 = 0 := by dsimp [Bnd]; simp [zero_pow]
    have hBnd_hd : ∀ v : ℝ, HasDerivAt Bnd (M * v ^ (D + 1) / ((D + 1).factorial : ℝ)) v := by
      intro v
      dsimp [Bnd]
      have h := ((hasDerivAt_pow (D + 2) v).const_mul M).div_const ((D + 2).factorial : ℝ)
      refine h.congr_deriv ?_
      rw [show D + 2 - 1 = D + 1 by omega, Nat.factorial_succ (D + 1)]
      push_cast
      have hne : ((D : ℝ) + 1 + 1) ≠ 0 := by positivity
      rw [show M * (((D : ℝ) + 2) * v ^ (D + 1)) =
        ((D : ℝ) + 1 + 1) * (M * v ^ (D + 1)) by ring]
      exact mul_div_mul_left _ _ hne
    have hmono1 : MonotoneOn (fun v ↦ Bnd v - E v) (Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · exact fun v hv ↦
          ((hBnd_hd v).sub (hE_hd v hv)).continuousAt.continuousWithinAt
      · intro v hv
        exact ((hBnd_hd v).sub (hE_hd v (interior_subset hv))).differentiableAt
          |>.differentiableWithinAt
      · intro v hv
        have hv_mem : v ∈ Icc 0 u := interior_subset hv
        change 0 ≤ deriv (Bnd - E) v
        rw [((hBnd_hd v).sub (hE_hd v hv_mem)).deriv]
        have hb := ih_df v ⟨hv_mem.1, hv_mem.2.trans hu.2⟩
        linarith [(abs_le.mp hb).2]
    have hmono2 : MonotoneOn (fun v ↦ Bnd v + E v) (Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · exact fun v hv ↦
          ((hBnd_hd v).add (hE_hd v hv)).continuousAt.continuousWithinAt
      · intro v hv
        exact ((hBnd_hd v).add (hE_hd v (interior_subset hv))).differentiableAt
          |>.differentiableWithinAt
      · intro v hv
        have hv_mem : v ∈ Icc 0 u := interior_subset hv
        change 0 ≤ deriv (Bnd + E) v
        rw [((hBnd_hd v).add (hE_hd v hv_mem)).deriv]
        have hb := ih_df v ⟨hv_mem.1, hv_mem.2.trans hu.2⟩
        linarith [(abs_le.mp hb).1]
    have h1 := hmono1 (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1) hu.1
    have h2 := hmono2 (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1) hu.1
    dsimp only at h1 h2
    rw [hBnd0, hE0] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma polylogSmooth_iterated_deriv {r j : ℕ} {k : ℤ} {f : ℝ → ℝ}
    (hf : PolylogSmoothAtTop (r + j) k f) :
    PolylogSmoothAtTop r (k - (j : ℤ)) (deriv^[j] f) := by
  induction j generalizing r k f with
  | zero => simpa using hf
  | succ j ih =>
    have h := ih (r := r) (k := k - 1) (f := deriv f) (by
      rw [show r + (j + 1) = (r + j) + 1 by omega] at hf
      exact hf.2.2)
    rw [show k - 1 - (j : ℤ) = k - ((j + 1 : ℕ) : ℤ) by push_cast; omega] at h
    simpa [Function.iterate_succ_apply] using h

private lemma exists_taylor_of_deriv_polylogSmooth {k : ℤ} {f : ℝ → ℝ}
    (hf_d : ∀ᶠ x in atTop, DifferentiableAt ℝ f x)
    (hd : ∀ m : ℕ, PolylogSmoothAtTop m k (deriv f))
    (D : ℕ) (U : ℝ) :
    (∀ i ∈ Finset.Icc 1 D, ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop,
      |(deriv^[i] f) x| ≤ C * (riemannThetaSaddleL x + 1) ^ A * x ^ (k + 1 - (i : ℤ))) ∧
    ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop, ∀ u ∈ Icc 0 U,
      |f (x + u) - f x -
          ∑ i ∈ Finset.Icc 1 D, ((deriv^[i] f) x / (i.factorial : ℝ)) * u ^ i| ≤
        C * (riemannThetaSaddleL x + 1) ^ A * x ^ (k - (D : ℤ)) * u ^ (D + 1) := by
  have hiter : ∀ (i : ℕ), 1 ≤ i → ∀ r : ℕ,
      PolylogSmoothAtTop r (k + 1 - (i : ℤ)) (deriv^[i] f) := by
    intro i hi r
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm 1 j]
    have h := polylogSmooth_iterated_deriv (r := r) (j := j) (hd (r + j))
    rw [show k - (j : ℤ) = k + 1 - ((j + 1 : ℕ) : ℤ) by push_cast; omega] at h
    simpa [Function.iterate_succ_apply] using h
  refine ⟨fun i hi ↦ polylogSmooth_bound (hiter i (Finset.mem_Icc.mp hi).1 0), ?_⟩
  have hdiff_all : ∀ j ≤ D, ∀ᶠ t in atTop,
      HasDerivAt (deriv^[j] f) ((deriv^[j + 1] f) t) t := by
    intro j _
    rcases j with _ | j'
    · exact hf_d.mono fun t ht ↦ ht.hasDerivAt
    · exact (hiter (j' + 1) (by omega) 1).1.mono fun t ht ↦ by
        simpa [Function.iterate_succ_apply'] using ht.hasDerivAt
  have hev_hd : ∀ᶠ t in atTop, ∀ j ≤ D,
      HasDerivAt (deriv^[j] f) ((deriv^[j + 1] f) t) t :=
    ((Filter.eventually_all_finset (Finset.range (D + 1))).mpr fun j hj ↦
      hdiff_all j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mono fun _ ht j hj ↦
        ht j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  obtain ⟨X_hd, hX_hd⟩ := eventually_atTop.mp hev_hd
  obtain ⟨A, C, hC, hbd_rem⟩ := polylogSmooth_bound (hiter (D + 1) (by omega) 0)
  obtain ⟨X_bd, hX_bd⟩ := eventually_atTop.mp hbd_rem
  let expRem : ℤ := k - (D : ℤ)
  have hexp_eq : k + 1 - ((D + 1 : ℕ) : ℤ) = expRem := by dsimp [expRem]; omega
  rw [hexp_eq] at hX_bd
  let C_tot : ℝ := C * (2 : ℝ) ^ A * (2 : ℝ) ^ expRem.natAbs / ((D + 1).factorial : ℝ)
  refine ⟨A, C_tot, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max (max X_hd X_bd) (max 2 (2 * U)))] with x hx u hu
  have hx_hd : X_hd ≤ x := (le_max_left X_hd X_bd).trans ((le_max_left _ _).trans hx)
  have hx_bd : X_bd ≤ x := (le_max_right X_hd X_bd).trans ((le_max_left _ _).trans hx)
  have hx2 : 2 ≤ x := (le_max_left 2 (2 * U)).trans ((le_max_right _ _).trans hx)
  have hxU : 2 * U ≤ x := (le_max_right 2 (2 * U)).trans ((le_max_right _ _).trans hx)
  let M_val : ℝ := C * (2 : ℝ) ^ A * (2 : ℝ) ^ expRem.natAbs *
    (riemannThetaSaddleL x + 1) ^ A * x ^ expRem
  have hrem_on : ∀ t ∈ Icc x (x + U), |(deriv^[D + 1] f) t| ≤ M_val := by
    intro t ht
    have hbt := hX_bd t (hx_bd.trans ht.1)
    have hLt : riemannThetaSaddleL t + 1 ≤ 2 * (riemannThetaSaddleL x + 1) := by
      have := riemannThetaSaddleL_lt_add_one_of_le_two_mul (by linarith : 0 < x)
        (by linarith [ht.1] : 0 < t) (by linarith [ht.1, ht.2] : t ≤ 2 * x)
      have := riemannThetaSaddleL_pos (by linarith : 0 < x)
      linarith
    have hLA : (riemannThetaSaddleL t + 1) ^ A ≤
        (2 : ℝ) ^ A * (riemannThetaSaddleL x + 1) ^ A := by
      rw [← mul_pow]
      exact pow_le_pow_left₀
        (by linarith [riemannThetaSaddleL_pos (by linarith [ht.1] : 0 < t)]) hLt A
    have hzt := zpow_shift_le (by linarith : 1 ≤ x)
      (by linarith [ht.1] : x / 2 ≤ t) (by linarith [ht.1, ht.2] : t ≤ 2 * x) expRem
    dsimp [M_val]
    exact hbt.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hLA hC) hzt
      (zpow_nonneg (by linarith [ht.1]) expRem) (by
        have := riemannThetaSaddleL_pos (by linarith : 0 < x); positivity)).trans_eq (by ring))
  have htay := taylor_one_dim_rem_le D
    (fun j hj t ht ↦ hX_hd t (hx_hd.trans ht.1) j hj) hrem_on u hu
  have hsum_eq : (∑ j ∈ Finset.range (D + 1), ((deriv^[j] f) x / (j.factorial : ℝ)) * u ^ j) =
      f x + ∑ i ∈ Finset.Icc 1 D, ((deriv^[i] f) x / (i.factorial : ℝ)) * u ^ i := by
    have hu_set : Finset.range (D + 1) = {0} ∪ Finset.Icc 1 D := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      omega
    rw [hu_set, Finset.sum_union (by simp), Finset.sum_singleton]
    simp
  rw [hsum_eq, ← sub_sub] at htay
  exact htay.trans_eq (by dsimp [M_val, C_tot, expRem]; ring)

/-- All-orders Taylor expansion on `[x, x + U]` for `Real.log ∘ riemannThetaPrefactor`. -/
theorem exists_taylor_log_riemannThetaPrefactor (D : ℕ) (U : ℝ) :
    (∀ i ∈ Finset.Icc 2 D, ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop,
      |(deriv^[i] (fun t ↦ Real.log (riemannThetaPrefactor t))) x| ≤
        C * (riemannThetaSaddleL x + 1) ^ A * x ^ (1 - (i : ℤ))) ∧
    ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop, ∀ u ∈ Icc 0 U,
      |Real.log (riemannThetaPrefactor (x + u)) - Real.log (riemannThetaPrefactor x) -
          ∑ i ∈ Finset.Icc 1 D,
            ((deriv^[i] (fun t ↦ Real.log (riemannThetaPrefactor t))) x /
              (i.factorial : ℝ)) * u ^ i| ≤
        C * (riemannThetaSaddleL x + 1) ^ A * x ^ (-(D : ℤ)) * u ^ (D + 1) := by
  have hf_d : ∀ᶠ x in atTop,
      DifferentiableAt ℝ (fun t ↦ Real.log (riemannThetaPrefactor t)) x :=
    (eventually_gt_atTop 0).mono fun _ hx0 ↦
      (hasDerivAt_log_riemannThetaPrefactor hx0).differentiableAt
  have hd : ∀ m : ℕ,
      PolylogSmoothAtTop m 0 (deriv (fun t ↦ Real.log (riemannThetaPrefactor t))) := by
    intro m
    have hsl_eq : xiLogPrefactorSlope =ᶠ[atTop]
        deriv (fun t ↦ Real.log (riemannThetaPrefactor t)) := by
      filter_upwards [eventually_gt_atTop 0] with x hx0
      exact (hasDerivAt_log_riemannThetaPrefactor hx0).deriv.symm
    refine polylogSmooth_congr hsl_eq ?_
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_riemannThetaSaddleL_atTop 4)
    have hbd0 : ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop,
        |xiLogPrefactorSlope x| ≤ C * (riemannThetaSaddleL x + 1) ^ A * x ^ (0 : ℤ) := by
      refine ⟨1, 2, by norm_num, ?_⟩
      filter_upwards [eventually_ge_atTop (max X₀ 16)] with x hx
      have hx16 : 16 ≤ x := (le_max_right X₀ 16).trans hx
      have hx0 : 0 < x := by linarith
      have hL4 : 4 ≤ riemannThetaSaddleL x := hX₀ x ((le_max_left X₀ 16).trans hx)
      have hKb := riemannThetaSaddleK_bounds hx0
      have hK_pos := hKb.1
      have hLK : x < riemannThetaSaddleL x * riemannThetaSaddleK x :=
        (div_lt_iff₀' (by linarith)).mp hKb.2.1
      have hLx_pos : 0 < riemannThetaSaddleL x := by linarith
      have hLx_sub : 0 ≤ riemannThetaSaddleL x - 1 := by linarith
      have hln_nn : 0 ≤ Real.log (riemannThetaSaddleL x) := Real.log_nonneg (by linarith)
      rw [xiLogPrefactorSlope_def, zpow_zero, mul_one, pow_one, abs_of_nonneg (by positivity)]
      have hln : Real.log (riemannThetaSaddleL x) ≤ riemannThetaSaddleL x := by
        have := Real.add_one_le_exp (Real.log (riemannThetaSaddleL x))
        rw [Real.exp_log (by linarith)] at this; linarith
      have h1 : (riemannThetaSaddleL x - 1) /
          (2 * (riemannThetaSaddleL x) ^ 2 * riemannThetaSaddleK x) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have h2 : x * (riemannThetaSaddleL x + 2) /
          (2 * (riemannThetaSaddleL x) ^ 4 * (riemannThetaSaddleK x) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hprod : x * (riemannThetaSaddleL x + 2) ≤
            2 * (riemannThetaSaddleL x) ^ 2 * riemannThetaSaddleK x := by
          calc
            x * (riemannThetaSaddleL x + 2)
              ≤ (riemannThetaSaddleL x * riemannThetaSaddleK x) * (2 * riemannThetaSaddleL x) :=
                mul_le_mul hLK.le (by linarith) (by positivity) (by positivity)
            _ = 2 * (riemannThetaSaddleL x) ^ 2 * riemannThetaSaddleK x := by ring
        have hge1 : 1 ≤ (riemannThetaSaddleL x) ^ 2 * riemannThetaSaddleK x := by nlinarith
        nlinarith [pow_nonneg (by linarith : 0 ≤ riemannThetaSaddleL x) 2]
      linarith
    rcases m with _ | m'
    · exact ⟨(eventually_gt_atTop 0).mono fun _ hx0 ↦
        (differentiableAt_xiLogPrefactorSlope hx0).continuousAt, hbd0⟩
    · exact ⟨(eventually_gt_atTop 0).mono fun _ hx0 ↦
        differentiableAt_xiLogPrefactorSlope hx0, hbd0,
        (polylogSmooth_deriv_xiLogPrefactorSlope m').1⟩
  obtain ⟨hcoeffs, hrem⟩ := exists_taylor_of_deriv_polylogSmooth hf_d hd D U
  refine ⟨fun i hi ↦ ?_, by simpa using hrem⟩
  have hi' := Finset.mem_Icc.mp hi
  simpa using hcoeffs i (Finset.mem_Icc.mpr ⟨by omega, hi'.2⟩)

/-- All-orders Taylor expansion on `[x, x + U]` for `Real.log ∘ xiCombSmooth M`. -/
theorem exists_taylor_log_xiCombSmooth (M D : ℕ) (U : ℝ) :
    (∀ i ∈ Finset.Icc 1 D, ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop,
      |(deriv^[i] (fun t ↦ Real.log (xiCombSmooth M t))) x| ≤
        C * (riemannThetaSaddleL x + 1) ^ A * x ^ (-1 - (i : ℤ))) ∧
    ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop, ∀ u ∈ Icc 0 U,
      |Real.log (xiCombSmooth M (x + u)) - Real.log (xiCombSmooth M x) -
          ∑ i ∈ Finset.Icc 1 D,
            ((deriv^[i] (fun t ↦ Real.log (xiCombSmooth M t))) x /
              (i.factorial : ℝ)) * u ^ i| ≤
        C * (riemannThetaSaddleL x + 1) ^ A * x ^ (-2 - (D : ℤ)) * u ^ (D + 1) := by
  have hgt_half : ∀ᶠ x in atTop, 1 / 2 < xiCombSmooth M x :=
    (tendsto_order.mp (tendsto_xiCombSmooth_one M)).1 (1 / 2) (by norm_num)
  have hsub := polylogSmooth_xiCombSmooth_sub_one M 1
  have hf_d : ∀ᶠ x in atTop, DifferentiableAt ℝ (fun t ↦ Real.log (xiCombSmooth M t)) x := by
    filter_upwards [hgt_half, hsub.1] with x hpos hdx
    have hd_c : DifferentiableAt ℝ (xiCombSmooth M) x := by
      simpa using hdx.add (differentiableAt_const 1)
    exact hd_c.log (by linarith)
  obtain ⟨hc, hr⟩ := exists_taylor_of_deriv_polylogSmooth hf_d
    (polylogSmooth_deriv_log_xiCombSmooth M) D U
  refine ⟨fun i hi ↦ ?_, hr⟩
  obtain ⟨A, C, hC, hbd⟩ := hc i hi
  exact ⟨A, C, hC, by simpa [show (-2 : ℤ) + 1 - (i : ℤ) = -1 - (i : ℤ) by omega] using hbd⟩

end

