module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezGeometry

import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Blaschke Zero-Count, Schwarz–Cayley Harnack Lower Bound, and Pigeonhole Moat

This module establishes two (under standard Lean axioms) analytic estimates on $H^\infty_b(B(0,
1))$:

1. **Blaschke zero-count and Schwarz–Cayley Harnack lower bound**
   (`Complex.exists_zero_finset_harnack_lowerBound`): for $g \in H^\infty_b(B(0, 1))$ with
   $\|g\| \le 2$ and $\|g(a)\| \ge c_1 > 0$, pulling back by `Complex.discMobius a` and
   inductively dividing out all zeros in $B(0, R_1)$ via `Complex.exists_hInfty_div_blaschkeFactor`
   terminates in at most `Complex.harnackZeroCount c₁ R₁` steps. Taking a holomorphic logarithm
   via `DifferentiableOn.isExactOn_ball` and applying `Complex.borelCaratheodory_zero` yields
   an explicit pointwise lower bound `Complex.harnackLowerBound c₁ R_mid R₁ r_lo` away from the
   extracted zero finset.
2. **Pigeonhole-moat zero cluster theorem** (`Complex.exists_pigeonhole_moat_zeros`): given any
   finite set of centers $A \subset B(0, 1)$ where $\|g(a)\| \ge c_1 > 0$, partitioning the
   annulus $(999/1000, 9998/10000]$ into $K + 1$ shells of width $16 r_*$
   ($r_* = \mathrm{moatZeroRadius}(c_1)$) selects an empty moat shell for each $a \in A$, giving
   active zero clusters with uniform lower bounds on every collar and zero-disc annulus plus
   bounded overlap $\le K$.

## Main declarations

- `Complex.harnackZeroCount`, `Complex.harnackZeroCount_def`, `Complex.harnackZeroCount_two`
- `Complex.harnackLowerBound`, `Complex.harnackLowerBound_def`,
  `Complex.harnackLowerBound_rlo_one`, `Complex.harnackLowerBound_pos`
- `Complex.moatZeroRadius`, `Complex.moatZeroRadius_def`, `Complex.moatZeroRadius_pos`,
  `Complex.moatZeroRadius_le`, `Complex.moatZeroRadius_two`
- `Complex.exists_zero_finset_harnack_lowerBound`
- `Complex.exists_pigeonhole_moat_zeros`
-/

@[expose] public section

open Set Metric Filter
open scoped ComplexConjugate Topology

namespace Complex

section HarnackDefinitions

/-- Upper bound $\lfloor \log(2 / c_1) / \log(1 / R_1) \rfloor$ on the number of zeros (counted
with multiplicity) in a pseudohyperbolic disc of radius $R_1$ for a bounded holomorphic function
$g$ with $\|g\| \le 2$ and $\|g(a)\| \ge c_1 > 0$. -/
noncomputable def harnackZeroCount (c₁ R₁ : ℝ) : ℕ :=
  Nat.floor (Real.log (2 / c₁) / Real.log (1 / R₁))

/-- Definitional unfolding of `Complex.harnackZeroCount`. -/
theorem harnackZeroCount_def (c₁ R₁ : ℝ) :
    harnackZeroCount c₁ R₁ = Nat.floor (Real.log (2 / c₁) / Real.log (1 / R₁)) := rfl

/-- When $c_1 = 2$, `Complex.harnackZeroCount 2 R₁ = 0`. -/
@[simp]
theorem harnackZeroCount_two (R₁ : ℝ) : harnackZeroCount 2 R₁ = 0 := by
  simp [harnackZeroCount]

/-- Explicit Harnack–Blaschke pointwise lower bound
$2 (c_1 / 2)^{(R_1 + R_{\mathrm{mid}}) / (R_1 - R_{\mathrm{mid}})} r_{\mathrm{lo}}^K$, where
$K = \mathrm{harnackZeroCount}(c_1, R_1)$. -/
noncomputable def harnackLowerBound (c₁ R_mid R₁ r_lo : ℝ) : ℝ :=
  2 * (c₁ / 2) ^ ((R₁ + R_mid) / (R₁ - R_mid)) * r_lo ^ (harnackZeroCount c₁ R₁)

/-- Definitional unfolding of `Complex.harnackLowerBound`. -/
theorem harnackLowerBound_def (c₁ R_mid R₁ r_lo : ℝ) :
    harnackLowerBound c₁ R_mid R₁ r_lo =
      2 * (c₁ / 2) ^ ((R₁ + R_mid) / (R₁ - R_mid)) * r_lo ^ (harnackZeroCount c₁ R₁) := rfl

/-- Simplification of `Complex.harnackLowerBound` when `r_lo = 1`. -/
@[simp]
theorem harnackLowerBound_rlo_one (c₁ R_mid R₁ : ℝ) :
    harnackLowerBound c₁ R_mid R₁ 1 = 2 * (c₁ / 2) ^ ((R₁ + R_mid) / (R₁ - R_mid)) := by
  simp [harnackLowerBound]

/-- Positivity of `Complex.harnackLowerBound` whenever $c_1 > 0$ and $r_{\mathrm{lo}} > 0$. -/
theorem harnackLowerBound_pos {c₁ R_mid R₁ r_lo : ℝ}
    (hc₁ : 0 < c₁) (hr_lo : 0 < r_lo) :
    0 < harnackLowerBound c₁ R_mid R₁ r_lo := by
  rw [harnackLowerBound_def]
  exact mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (by linarith) _)) (pow_pos hr_lo _)

/-- Uniform moat radius $r_* := \frac{1}{20000 (K + 1)}$ with
$K = \mathrm{harnackZeroCount}(c_1, 99999 / 100000)$, independent of the function and centers. -/
noncomputable def moatZeroRadius (c₁ : ℝ) : ℝ :=
  (1 / 20000 : ℝ) / ((harnackZeroCount c₁ (99999 / 100000) : ℝ) + 1)

/-- Definitional unfolding of `Complex.moatZeroRadius`. -/
theorem moatZeroRadius_def (c₁ : ℝ) :
    moatZeroRadius c₁ = (1 / 20000 : ℝ) / ((harnackZeroCount c₁ (99999 / 100000) : ℝ) + 1) := rfl

/-- Positivity of `Complex.moatZeroRadius`. -/
theorem moatZeroRadius_pos (c₁ : ℝ) : 0 < moatZeroRadius c₁ := by
  rw [moatZeroRadius_def]
  positivity

/-- Upper bound `Complex.moatZeroRadius c₁ ≤ 1 / 20000`. -/
theorem moatZeroRadius_le (c₁ : ℝ) : moatZeroRadius c₁ ≤ 1 / 20000 := by
  rw [moatZeroRadius_def]
  have h1 : (1 : ℝ) ≤ (harnackZeroCount c₁ (99999 / 100000) : ℝ) + 1 := by
    have hnn : (0 : ℝ) ≤ (harnackZeroCount c₁ (99999 / 100000) : ℝ) := Nat.cast_nonneg _
    linarith
  exact div_le_self (by norm_num) h1

/-- Simplification of `Complex.moatZeroRadius` at $c_1 = 2$. -/
@[simp]
theorem moatZeroRadius_two : moatZeroRadius 2 = 1 / 20000 := by
  simp [moatZeroRadius]

end HarnackDefinitions

section HarnackLowerBound

private lemma list_prod_map_nonneg {α : Type*} (L : List α) (f : α → ℝ)
    (hf : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (hf a List.mem_cons_self)
      (ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx))

private lemma list_prod_map_le_pow {α : Type*} (L : List α) (f : α → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hf : ∀ x ∈ L, 0 ≤ f x ∧ f x ≤ R) : (L.map f).prod ≤ R ^ L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have ha := hf a List.mem_cons_self
    have ht := ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
    have ht_nn := list_prod_map_nonneg t f fun x hx ↦ (hf x (List.mem_cons_of_mem a hx)).1
    exact mul_le_mul ha.2 ht ht_nn hR

private lemma list_prod_map_lt_pow {α : Type*} {L : List α} (hL : L ≠ []) (f : α → ℝ) {R : ℝ}
    (hR : 0 < R) (hf : ∀ x ∈ L, 0 ≤ f x ∧ f x < R) : (L.map f).prod < R ^ L.length := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a t =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have ha := hf a List.mem_cons_self
    have ht : (t.map f).prod ≤ R ^ t.length :=
      list_prod_map_le_pow t f hR.le fun x hx ↦
        ⟨(hf x (List.mem_cons_of_mem a hx)).1, (hf x (List.mem_cons_of_mem a hx)).2.le⟩
    calc f a * (t.map f).prod
        ≤ f a * R ^ t.length := mul_le_mul_of_nonneg_left ht ha.1
      _ < R * R ^ t.length := mul_lt_mul_of_pos_right ha.2 (pow_pos hR t.length)

private lemma list_prod_map_ge_pow {α : Type*} (L : List α) (f : α → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ x ∈ L, r ≤ f x) : r ^ L.length ≤ (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have ha := hf a List.mem_cons_self
    have ht := ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
    exact mul_le_mul ha ht (pow_nonneg hr t.length) (hr.trans ha)

private lemma norm_list_prod_map {α : Type*} (L : List α) (f : α → ℂ) :
    ‖(L.map f).prod‖ = (L.map fun x ↦ ‖f x‖).prod := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma pullback_discMobius
    {g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hg2 : ‖g‖ ≤ 2)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∃ G : HInftyBanachAlg (ball (0 : ℂ) 1),
      ‖G‖ ≤ 2 ∧
        ∀ u : ball (0 : ℂ) 1,
          G.1 u = g.1 ⟨discMobius a u.1, discMobius_mem_ball (mem_ball_zero_iff.mp ha) u.2⟩ := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  let GMap : ℂ → ℂ := fun u ↦ bcfZeroExtend g.1 (discMobius a u)
  have hmob_diff : DifferentiableOn ℂ (discMobius a) (ball (0 : ℂ) 1) := by
    have hfun : discMobius a = fun u : ℂ ↦ (a - u) / (1 - starRingEnd ℂ a * u) :=
      funext fun u ↦ discMobius_def a u
    rw [hfun]
    refine ((differentiableOn_const a).sub differentiableOn_id).div
      ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)) ?_
    intro u hu
    exact TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hu ha
  have hG_diff : DifferentiableOn ℂ GMap (ball (0 : ℂ) 1) :=
    g.2.comp hmob_diff fun _ hu ↦ discMobius_mem_ball ha_lt hu
  have hG_bd : ∀ u ∈ ball (0 : ℂ) 1, ‖GMap u‖ ≤ 2 := fun u _ ↦
    (norm_bcfZeroExtend_le_norm g (discMobius a u)).trans hg2
  have hG_hol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) GMap := ⟨hG_diff, 2, by norm_num, hG_bd⟩
  refine ⟨toHInftyBanachAlg hG_hol,
    (BoundedContinuousFunction.norm_le (by norm_num)).mpr fun u ↦ ?_, fun u ↦ ?_⟩
  · change ‖(toHInftyBanachAlg hG_hol).1 u‖ ≤ 2
    rw [coe_toHInftyBanachAlg_apply hG_hol]
    exact hG_bd u.1 u.2
  · rw [coe_toHInftyBanachAlg_apply hG_hol]
    exact bcfZeroExtend_of_mem g.1 (discMobius_mem_ball ha_lt u.2)

private lemma zeroFree_harnack_lowerBound
    {F : HInftyBanachAlg (ball (0 : ℂ) 1)} (hF2 : ‖F‖ ≤ 2)
    {c₁ R_mid R₁ : ℝ} (hc₁ : 0 < c₁)
    (hF0 : c₁ ≤ ‖F.1 ⟨0, mem_ball_self zero_lt_one⟩‖)
    (hRm0 : 0 < R_mid) (hRm1 : R_mid < R₁) (hR1 : R₁ < 1)
    (hF_nz : ∀ u ∈ ball (0 : ℂ) R₁, bcfZeroExtend F.1 u ≠ 0) :
    ∀ {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1), ‖u‖ ≤ R_mid →
      2 * (c₁ / 2) ^ ((R₁ + R_mid) / (R₁ - R_mid)) ≤ ‖F.1 ⟨u, hu⟩‖ := by
  have hR1_pos : 0 < R₁ := hRm0.trans hRm1
  have h0_R1 : (0 : ℂ) ∈ ball (0 : ℂ) R₁ := mem_ball_self hR1_pos
  let f : ℂ → ℂ := bcfZeroExtend F.1
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) R₁) :=
    F.2.mono (ball_subset_ball hR1.le)
  have hlogd_diff : DifferentiableOn ℂ (fun u ↦ deriv f u / f u) (ball (0 : ℂ) R₁) :=
    (hf_diff.deriv isOpen_ball).div hf_diff hF_nz
  obtain ⟨L, hL0, hL_deriv⟩ := hlogd_diff.isExactOn_ball.with_val_at 0 0
  have hL_diff : DifferentiableOn ℂ L (ball (0 : ℂ) R₁) := fun u hu ↦
    (hL_deriv u hu).differentiableAt.differentiableWithinAt
  have hf_eq : ∀ u ∈ ball (0 : ℂ) R₁, f u = f 0 * Complex.exp (L u) := fun u hu ↦ by
    let h : ℂ → ℂ := fun x ↦ f x * Complex.exp (-L x)
    have hh_hasDeriv : ∀ x ∈ ball (0 : ℂ) R₁, HasDerivAt h 0 x := fun x hx ↦ by
      have hfx : HasDerivAt f (deriv f x) x :=
        (hf_diff.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
      have hLx : HasDerivAt L (deriv f x / f x) x := hL_deriv x hx
      have hmul := hfx.mul hLx.neg.cexp
      have hzero :
          deriv f x * Complex.exp (-L x) + f x * (Complex.exp (-L x) * -(deriv f x / f x)) = 0 := by
        have hnz : f x ≠ 0 := hF_nz x hx
        field_simp [hnz]
        ring
      simp only [Pi.neg_apply] at hmul
      rw [hzero] at hmul
      exact hmul
    have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) R₁) := fun x hx ↦
      (hh_hasDeriv x hx).differentiableAt.differentiableWithinAt
    have hh_deriv : (ball (0 : ℂ) R₁).EqOn (deriv h) 0 := fun x hx ↦
      (hh_hasDeriv x hx).deriv
    have hconst : h u = h 0 :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R₁).isPreconnected
        hh_diff hh_deriv hu h0_R1
    dsimp only [h] at hconst
    rw [hL0, neg_zero, Complex.exp_zero, mul_one] at hconst
    calc f u = f u * Complex.exp (-L u) * Complex.exp (L u) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = f 0 * Complex.exp (L u) := by rw [hconst]
  have hf0_eq : f 0 = F.1 ⟨0, mem_ball_self zero_lt_one⟩ :=
    bcfZeroExtend_of_mem F.1 (mem_ball_self zero_lt_one)
  have hf0_ge : c₁ ≤ ‖f 0‖ := hf0_eq ▸ hF0
  have hf0_pos : 0 < ‖f 0‖ := hc₁.trans_le hf0_ge
  have hf0_le2 : ‖f 0‖ ≤ 2 := (norm_bcfZeroExtend_le_norm F 0).trans hF2
  let M : ℝ := Real.log (2 / ‖f 0‖)
  have hM_nn : 0 ≤ M := Real.log_nonneg ((one_le_div hf0_pos).mpr hf0_le2)
  have hL_re_le : ∀ x ∈ ball (0 : ℂ) R₁, (L x).re ≤ M := fun x hx ↦ by
    have hfx_le : ‖f x‖ ≤ 2 := (norm_bcfZeroExtend_le_norm F x).trans hF2
    rw [hf_eq x hx, norm_mul, Complex.norm_exp] at hfx_le
    have hexp_le : Real.exp (L x).re ≤ 2 / ‖f 0‖ := (le_div_iff₀ hf0_pos).mpr (by linarith)
    exact (Real.le_log_iff_exp_le (by positivity)).mpr hexp_le
  have hL_norm : ∀ u ∈ ball (0 : ℂ) R₁, ‖L u‖ ≤ 2 * M * ‖u‖ / (R₁ - ‖u‖) := fun u hu ↦ by
    have huR : ‖u‖ < R₁ := mem_ball_zero_iff.mp hu
    have hsub_pos : 0 < R₁ - ‖u‖ := sub_pos.mpr huR
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := ε * (R₁ - ‖u‖) / (2 * (‖u‖ + 1))
    have hδ_pos : 0 < δ := by
      have hu1 : 0 < ‖u‖ + 1 := by linarith [norm_nonneg u]
      dsimp only [δ]
      positivity
    have hmaps : Set.MapsTo L (ball (0 : ℂ) R₁) {z | z.re ≤ M + δ} := fun x hx ↦
      (hL_re_le x hx).trans (by linarith)
    have hbc := Complex.borelCaratheodory_zero (by linarith) hL_diff hmaps hR1_pos hu hL0
    have htail : 2 * δ * ‖u‖ / (R₁ - ‖u‖) ≤ ε := by
      have hu1 : 0 < ‖u‖ + 1 := by linarith [norm_nonneg u]
      have hcalc : 2 * δ * ‖u‖ / (R₁ - ‖u‖) = ε * (‖u‖ / (‖u‖ + 1)) := by
        dsimp only [δ]
        field_simp [hsub_pos.ne', hu1.ne']
      rw [hcalc]
      have hfrac : ‖u‖ / (‖u‖ + 1) ≤ 1 := (div_le_one hu1).mpr (by linarith)
      nlinarith
    have hsplit :
        2 * (M + δ) * ‖u‖ / (R₁ - ‖u‖) =
          2 * M * ‖u‖ / (R₁ - ‖u‖) + 2 * δ * ‖u‖ / (R₁ - ‖u‖) := by ring
    linarith
  intro u hu hu_le
  have hu_ball : u ∈ ball (0 : ℂ) R₁ := mem_ball_zero_iff.mpr (hu_le.trans_lt hRm1)
  have hdiff_pos : 0 < R₁ - R_mid := sub_pos.mpr hRm1
  have h1 : 2 * M * ‖u‖ / (R₁ - ‖u‖) ≤ 2 * M * R_mid / (R₁ - R_mid) :=
    div_le_div₀ (by positivity) (by nlinarith) hdiff_pos (by linarith)
  have hneg_re : -(L u).re ≤ 2 * M * R_mid / (R₁ - R_mid) := by
    calc -(L u).re ≤ |(L u).re| := neg_le_abs _
      _ ≤ ‖L u‖ := Complex.abs_re_le_norm (L u)
      _ ≤ 2 * M * ‖u‖ / (R₁ - ‖u‖) := hL_norm u hu_ball
      _ ≤ 2 * M * R_mid / (R₁ - R_mid) := h1
  have hM_le_c1 : M ≤ Real.log (2 / c₁) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hc₁ hf0_ge)
  have hfac_pos : 0 < (R₁ + R_mid) / (R₁ - R_mid) := by positivity
  have hcomb : M - (L u).re ≤ Real.log (2 / c₁) * ((R₁ + R_mid) / (R₁ - R_mid)) := by
    have hident : M + 2 * M * R_mid / (R₁ - R_mid) = M * ((R₁ + R_mid) / (R₁ - R_mid)) := by
      field_simp [hdiff_pos.ne']
      ring
    calc M - (L u).re
        ≤ M + 2 * M * R_mid / (R₁ - R_mid) := by linarith
      _ = M * ((R₁ + R_mid) / (R₁ - R_mid)) := hident
      _ ≤ Real.log (2 / c₁) * ((R₁ + R_mid) / (R₁ - R_mid)) :=
          mul_le_mul_of_nonneg_right hM_le_c1 hfac_pos.le
  have hexp_lhs :
      Real.exp (-(Real.log (2 / c₁) * ((R₁ + R_mid) / (R₁ - R_mid)))) =
        (c₁ / 2) ^ ((R₁ + R_mid) / (R₁ - R_mid)) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    congr 1
    have hlog_inv : Real.log (c₁ / 2) = -Real.log (2 / c₁) := by
      rw [Real.log_div hc₁.ne' (by norm_num), Real.log_div (by norm_num) hc₁.ne']
      ring
    rw [hlog_inv]
    ring
  have hexp_rhs : Real.exp (-(M - (L u).re)) = ‖F.1 ⟨u, hu⟩‖ / 2 := by
    have hfu : F.1 ⟨u, hu⟩ = f 0 * Complex.exp (L u) := by
      rw [← bcfZeroExtend_of_mem F.1 hu]
      exact hf_eq u hu_ball
    rw [hfu, norm_mul, Complex.norm_exp, show -(M - (L u).re) = (L u).re - M by ring,
      Real.exp_sub, Real.exp_log (by positivity)]
    field_simp [hf0_pos.ne']
  have hexp_le : (c₁ / 2) ^ ((R₁ + R_mid) / (R₁ - R_mid)) ≤ ‖F.1 ⟨u, hu⟩‖ / 2 := by
    rw [← hexp_lhs, ← hexp_rhs]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma zeroList_length_le_harnackZeroCount
    {G F : HInftyBanachAlg (ball (0 : ℂ) 1)} (hF2 : ‖F‖ ≤ 2)
    {c₁ R₁ : ℝ} (hc₁ : 0 < c₁) (hG0 : c₁ ≤ ‖G.1 ⟨0, mem_ball_self zero_lt_one⟩‖)
    (hR1_pos : 0 < R₁) (hR1 : R₁ < 1)
    {L : List ℂ} (hL_rad : ∀ w ∈ L, ‖w‖ < R₁)
    (hdecomp : ∀ u : ball (0 : ℂ) 1,
      G.1 u = F.1 u * (L.map fun w ↦ (u.1 - w) / (1 - starRingEnd ℂ w * u.1)).prod) :
    L.length ≤ harnackZeroCount c₁ R₁ := by
  by_cases hL : L = []
  · simp [hL]
  · have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hnorm0 : ‖G.1 ⟨0, h0_mem⟩‖ = ‖F.1 ⟨0, h0_mem⟩‖ * (L.map fun w ↦ ‖w‖).prod := by
      have h := congrArg norm (hdecomp ⟨0, h0_mem⟩)
      rw [norm_mul, norm_list_prod_map] at h
      convert h using 3
      apply List.map_congr_left
      intro w _
      simp
    have hF0_le : ‖F.1 ⟨0, h0_mem⟩‖ ≤ 2 :=
      (BoundedContinuousFunction.norm_coe_le_norm F.1 ⟨0, h0_mem⟩).trans hF2
    have hprod_lt : (L.map fun w ↦ ‖w‖).prod < R₁ ^ L.length :=
      list_prod_map_lt_pow hL (fun w ↦ ‖w‖) hR1_pos fun w hw ↦ ⟨norm_nonneg w, hL_rad w hw⟩
    have hprod_nn : 0 ≤ (L.map fun w ↦ ‖w‖).prod :=
      list_prod_map_nonneg L (fun w ↦ ‖w‖) fun w _ ↦ norm_nonneg w
    have hc1_lt : c₁ < 2 * R₁ ^ L.length := by
      calc c₁ ≤ ‖G.1 ⟨0, h0_mem⟩‖ := hG0
        _ = ‖F.1 ⟨0, h0_mem⟩‖ * (L.map fun w ↦ ‖w‖).prod := hnorm0
        _ ≤ 2 * (L.map fun w ↦ ‖w‖).prod := mul_le_mul_of_nonneg_right hF0_le hprod_nn
        _ < 2 * R₁ ^ L.length := mul_lt_mul_of_pos_left hprod_lt two_pos
    have hpow_lt : (1 / R₁) ^ L.length < 2 / c₁ := by
      rw [one_div, inv_pow, lt_div_iff₀ hc₁, inv_mul_lt_iff₀ (pow_pos hR1_pos L.length)]
      linarith
    have hlog_lt : (L.length : ℝ) * Real.log (1 / R₁) < Real.log (2 / c₁) := by
      have h1 := Real.log_lt_log (pow_pos (one_div_pos.mpr hR1_pos) L.length) hpow_lt
      rwa [Real.log_pow] at h1
    have hlogR_pos : 0 < Real.log (1 / R₁) := Real.log_pos ((one_lt_div hR1_pos).mpr hR1)
    have hlen_lt : (L.length : ℝ) < Real.log (2 / c₁) / Real.log (1 / R₁) :=
      (lt_div_iff₀ hlogR_pos).mpr hlog_lt
    rw [harnackZeroCount_def]
    exact Nat.le_floor hlen_lt.le

private lemma exists_blaschke_zeroFree_decomp
    {G : HInftyBanachAlg (ball (0 : ℂ) 1)} (hG2 : ‖G‖ ≤ 2)
    {c₁ R₁ : ℝ} (hc₁ : 0 < c₁) (hG0 : c₁ ≤ ‖G.1 ⟨0, mem_ball_self zero_lt_one⟩‖)
    (hR1_pos : 0 < R₁) (hR1 : R₁ < 1) :
    ∃ (F : HInftyBanachAlg (ball (0 : ℂ) 1)) (L : List ℂ),
      (∀ w ∈ L, ‖w‖ < R₁) ∧
      ‖F‖ ≤ 2 ∧
      L.length ≤ harnackZeroCount c₁ R₁ ∧
      (∀ u : ball (0 : ℂ) 1,
        G.1 u = F.1 u * (L.map fun w ↦ (u.1 - w) / (1 - starRingEnd ℂ w * u.1)).prod) ∧
      (∀ u ∈ ball (0 : ℂ) R₁, bcfZeroExtend F.1 u ≠ 0) := by
  let K : ℕ := harnackZeroCount c₁ R₁
  suffices hstep : ∀ k : ℕ, ∀ (F : HInftyBanachAlg (ball (0 : ℂ) 1)) (L : List ℂ),
      (∀ w ∈ L, ‖w‖ < R₁) → ‖F‖ ≤ 2 →
      (∀ u : ball (0 : ℂ) 1,
        G.1 u = F.1 u * (L.map fun w ↦ (u.1 - w) / (1 - starRingEnd ℂ w * u.1)).prod) →
      K - L.length ≤ k →
      ∃ (F' : HInftyBanachAlg (ball (0 : ℂ) 1)) (L' : List ℂ),
        (∀ w ∈ L', ‖w‖ < R₁) ∧ ‖F'‖ ≤ 2 ∧ L'.length ≤ K ∧
        (∀ u : ball (0 : ℂ) 1,
          G.1 u = F'.1 u * (L'.map fun w ↦ (u.1 - w) / (1 - starRingEnd ℂ w * u.1)).prod) ∧
        (∀ u ∈ ball (0 : ℂ) R₁, bcfZeroExtend F'.1 u ≠ 0) by
    exact hstep K G [] (by simp) hG2 (by simp) (by omega)
  intro k
  induction k with
  | zero =>
    intro F L hL_rad hF2 hdecomp hk
    have hlen_le : L.length ≤ K :=
      zeroList_length_le_harnackZeroCount hF2 hc₁ hG0 hR1_pos hR1 hL_rad hdecomp
    refine ⟨F, L, hL_rad, hF2, hlen_le, hdecomp, fun u hu hzero ↦ ?_⟩
    have hu1 : u ∈ ball (0 : ℂ) 1 := ball_subset_ball hR1.le hu
    rw [bcfZeroExtend_of_mem F.1 hu1] at hzero
    obtain ⟨q, hq2, hq_eq⟩ := exists_hInfty_div_blaschkeFactor (by norm_num) hF2 hu1 hzero
    have hL1_rad : ∀ w ∈ u :: L, ‖w‖ < R₁ := fun w hw ↦ by
      rcases List.mem_cons.mp hw with rfl | hwL
      · exact mem_ball_zero_iff.mp hu
      · exact hL_rad w hwL
    have hdecomp1 : ∀ v : ball (0 : ℂ) 1,
        G.1 v = q.1 v * ((u :: L).map fun w ↦ (v.1 - w) / (1 - starRingEnd ℂ w * v.1)).prod :=
      fun v ↦ by
        simp only [List.map_cons, List.prod_cons]
        rw [hdecomp v, hq_eq v, mul_assoc]
    have hlen1 := zeroList_length_le_harnackZeroCount hq2 hc₁ hG0 hR1_pos hR1 hL1_rad hdecomp1
    simp only [List.length_cons] at hlen1
    omega
  | succ k ih =>
    intro F L hL_rad hF2 hdecomp hk
    have hlen_le : L.length ≤ K :=
      zeroList_length_le_harnackZeroCount hF2 hc₁ hG0 hR1_pos hR1 hL_rad hdecomp
    by_cases hex : ∃ u ∈ ball (0 : ℂ) R₁, bcfZeroExtend F.1 u = 0
    · obtain ⟨u, hu, hzero⟩ := hex
      have hu1 : u ∈ ball (0 : ℂ) 1 := ball_subset_ball hR1.le hu
      rw [bcfZeroExtend_of_mem F.1 hu1] at hzero
      obtain ⟨q, hq2, hq_eq⟩ := exists_hInfty_div_blaschkeFactor (by norm_num) hF2 hu1 hzero
      have hL1_rad : ∀ w ∈ u :: L, ‖w‖ < R₁ := fun w hw ↦ by
        rcases List.mem_cons.mp hw with rfl | hwL
        · exact mem_ball_zero_iff.mp hu
        · exact hL_rad w hwL
      have hdecomp1 : ∀ v : ball (0 : ℂ) 1,
          G.1 v = q.1 v * ((u :: L).map fun w ↦ (v.1 - w) / (1 - starRingEnd ℂ w * v.1)).prod :=
        fun v ↦ by
          simp only [List.map_cons, List.prod_cons]
          rw [hdecomp v, hq_eq v, mul_assoc]
      have hlen1 := zeroList_length_le_harnackZeroCount hq2 hc₁ hG0 hR1_pos hR1 hL1_rad hdecomp1
      simp only [List.length_cons] at hlen1 ⊢
      exact ih q (u :: L) hL1_rad hq2 hdecomp1 (by simp only [List.length_cons]; omega)
    · push Not at hex
      exact ⟨F, L, hL_rad, hF2, hlen_le, hdecomp, hex⟩

/-- **Blaschke zero-count and Schwarz–Cayley Harnack lower bound**: for any
$g \in H^\infty_b(B(0, 1))$ with $\|g\| \le 2$ and $\|g(a)\| \ge c_1 > 0$, the zeros of $g$ in
$\{\rho(\cdot, a) < R_1\}$ form a finite set $Z$ of cardinality at most
`Complex.harnackZeroCount c₁ R₁`, and away from $Z$ on $\{\rho(\cdot, a) \le R_{\mathrm{mid}}\}$,
$\|g(z)\| \ge \mathrm{harnackLowerBound}(c_1, R_{\mathrm{mid}}, R_1, r_{\mathrm{lo}})$. -/
theorem exists_zero_finset_harnack_lowerBound
    {g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hg2 : ‖g‖ ≤ 2)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hga : c₁ ≤ ‖g.1 ⟨a, ha⟩‖)
    {R_mid R₁ : ℝ} (hRm0 : 0 < R_mid) (hRm1 : R_mid < R₁) (hR1 : R₁ < 1) :
    ∃ Z : Finset ℂ,
      (∀ b ∈ Z, ∃ hb : b ∈ ball (0 : ℂ) 1, g.1 ⟨b, hb⟩ = 0 ∧
        TauCeti.pseudoHyperbolicExpr b a < R₁) ∧
      (∀ b : ℂ, ∀ hb : b ∈ ball (0 : ℂ) 1,
        TauCeti.pseudoHyperbolicExpr b a < R₁ → g.1 ⟨b, hb⟩ = 0 → b ∈ Z) ∧
      Z.card ≤ harnackZeroCount c₁ R₁ ∧
      ∀ {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1),
        TauCeti.pseudoHyperbolicExpr z a ≤ R_mid →
        ∀ {r_lo : ℝ}, 0 < r_lo → r_lo ≤ 1 →
          (∀ b ∈ Z, r_lo ≤ TauCeti.pseudoHyperbolicExpr z b) →
          harnackLowerBound c₁ R_mid R₁ r_lo ≤ ‖g.1 ⟨z, hz⟩‖ := by
  classical
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hR1_pos : 0 < R₁ := hRm0.trans hRm1
  obtain ⟨G, hG2, hG_eq⟩ := pullback_discMobius hg2 ha
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hG0 : c₁ ≤ ‖G.1 ⟨0, h0_mem⟩‖ := by
    have h0eq : G.1 ⟨0, h0_mem⟩ = g.1 ⟨a, ha⟩ := by
      have h := hG_eq ⟨0, h0_mem⟩
      simpa only [discMobius_apply_zero] using h
    rwa [h0eq]
  obtain ⟨F, L, hL_rad, hF2, hL_len, hdecomp, hF_nz⟩ :=
    exists_blaschke_zeroFree_decomp hG2 hc₁ hG0 hR1_pos hR1
  have hF0 : c₁ ≤ ‖F.1 ⟨0, h0_mem⟩‖ := by
    have hnorm0 : ‖G.1 ⟨0, h0_mem⟩‖ = ‖F.1 ⟨0, h0_mem⟩‖ * (L.map fun w ↦ ‖w‖).prod := by
      have h := congrArg norm (hdecomp ⟨0, h0_mem⟩)
      rw [norm_mul, norm_list_prod_map] at h
      convert h using 3
      apply List.map_congr_left
      intro w _
      simp
    have hprod_le1 : (L.map fun w ↦ ‖w‖).prod ≤ 1 := by
      calc (L.map fun w ↦ ‖w‖).prod
          ≤ 1 ^ L.length := list_prod_map_le_pow L (fun w ↦ ‖w‖) zero_le_one fun w hw ↦
            ⟨norm_nonneg w, (hL_rad w hw).le.trans hR1.le⟩
        _ = 1 := one_pow _
    have hmul_le : ‖F.1 ⟨0, h0_mem⟩‖ * (L.map fun w ↦ ‖w‖).prod ≤ ‖F.1 ⟨0, h0_mem⟩‖ := by
      calc ‖F.1 ⟨0, h0_mem⟩‖ * (L.map fun w ↦ ‖w‖).prod
          ≤ ‖F.1 ⟨0, h0_mem⟩‖ * 1 := mul_le_mul_of_nonneg_left hprod_le1 (norm_nonneg _)
        _ = ‖F.1 ⟨0, h0_mem⟩‖ := mul_one _
    linarith
  let Z : Finset ℂ := (L.map (discMobius a)).toFinset
  refine ⟨Z, ?_, ?_, ?_, ?_⟩
  · intro b hbZ
    obtain ⟨w, hwL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hbZ)
    have hw_lt : ‖w‖ < 1 := (hL_rad w hwL).trans hR1
    have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_lt
    have hb_ball : discMobius a w ∈ ball (0 : ℂ) 1 := discMobius_mem_ball ha_lt hw_ball
    refine ⟨hb_ball, ?_, ?_⟩
    · rw [← hG_eq ⟨w, hw_ball⟩, hdecomp ⟨w, hw_ball⟩]
      have h0fac :
          (L.map fun v ↦ (w - v) / (1 - starRingEnd ℂ v * w)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨w, hwL, by simp⟩)
      rw [h0fac, mul_zero]
    · rw [TauCeti.pseudoHyperbolicExpr_comm, pseudoHyperbolicExpr_discMobius_left ha_lt hw_lt]
      exact hL_rad w hwL
  · intro b hb hph hgb
    let w : ℂ := discMobius a b
    have hw_norm : ‖w‖ = TauCeti.pseudoHyperbolicExpr b a := by
      dsimp only [w]
      rw [norm_discMobius, TauCeti.pseudoHyperbolicExpr_comm]
    have hw_R1 : w ∈ ball (0 : ℂ) R₁ := mem_ball_zero_iff.mpr (hw_norm ▸ hph)
    have hw_ball : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hR1.le hw_R1
    have hGw0 : G.1 ⟨w, hw_ball⟩ = 0 := by
      have h := hG_eq ⟨w, hw_ball⟩
      have hinvol : discMobius a w = b := discMobius_invol ha_lt (mem_ball_zero_iff.mp hb).le
      simpa only [hinvol] using h.trans (by simpa only [hinvol] using hgb)
    have hFw_ne : F.1 ⟨w, hw_ball⟩ ≠ 0 := by
      rw [← bcfZeroExtend_of_mem F.1 hw_ball]
      exact hF_nz w hw_R1
    have hprod0 : (L.map fun v ↦ (w - v) / (1 - starRingEnd ℂ v * w)).prod = 0 := by
      have h := hdecomp ⟨w, hw_ball⟩
      rw [hGw0] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hFw_ne
    obtain ⟨v, hvL, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hprod0)
    have hden_ne : 1 - starRingEnd ℂ v * w ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw_ball
        (mem_ball_zero_iff.mpr ((hL_rad v hvL).trans hR1))
    have hwv : w = v := sub_eq_zero.mp ((div_eq_zero_iff.mp hv0).resolve_right hden_ne)
    rw [List.mem_toFinset]
    refine List.mem_map.mpr ⟨v, hvL, ?_⟩
    rw [← hwv]
    exact discMobius_invol ha_lt (mem_ball_zero_iff.mp hb).le
  · calc Z.card ≤ (L.map (discMobius a)).length := List.toFinset_card_le _
      _ = L.length := List.length_map _
      _ ≤ harnackZeroCount c₁ R₁ := hL_len
  · intro z hz hza r_lo hr_lo hr_lo1 hdist
    let u : ℂ := discMobius a z
    have hu_norm : ‖u‖ = TauCeti.pseudoHyperbolicExpr z a := by
      dsimp only [u]
      rw [norm_discMobius, TauCeti.pseudoHyperbolicExpr_comm]
    have hu_le : ‖u‖ ≤ R_mid := hu_norm ▸ hza
    have hu_lt : ‖u‖ < 1 := (hu_le.trans_lt hRm1).trans hR1
    have hu_ball : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hu_lt
    have hgz_eq : g.1 ⟨z, hz⟩ = G.1 ⟨u, hu_ball⟩ := by
      have h := hG_eq ⟨u, hu_ball⟩
      have hinvol : discMobius a u = z := discMobius_invol ha_lt (mem_ball_zero_iff.mp hz).le
      simpa only [hinvol] using h.symm
    have hnorm_g : ‖g.1 ⟨z, hz⟩‖ =
        ‖F.1 ⟨u, hu_ball⟩‖ * (L.map fun w ↦ TauCeti.pseudoHyperbolicExpr u w).prod := by
      rw [hgz_eq, hdecomp ⟨u, hu_ball⟩, norm_mul, norm_list_prod_map]
      congr 2
      apply List.map_congr_left
      intro w _
      rw [← TauCeti.pseudoHyperbolicExpr_def]
    have hprod_ge : r_lo ^ L.length ≤ (L.map fun w ↦ TauCeti.pseudoHyperbolicExpr u w).prod := by
      refine list_prod_map_ge_pow L (fun w ↦ TauCeti.pseudoHyperbolicExpr u w) hr_lo.le ?_
      intro w hwL
      have hw_lt : ‖w‖ < 1 := (hL_rad w hwL).trans hR1
      have hbwZ : discMobius a w ∈ Z :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hwL, rfl⟩)
      have hinv : discMobius a u = z := discMobius_invol ha_lt (mem_ball_zero_iff.mp hz).le
      have hph_eq : TauCeti.pseudoHyperbolicExpr u w =
          TauCeti.pseudoHyperbolicExpr z (discMobius a w) := by
        rw [← pseudoHyperbolicExpr_discMobius ha_lt hu_lt hw_lt, hinv]
      rw [hph_eq]
      exact hdist (discMobius a w) hbwZ
    have hpow_ge : r_lo ^ (harnackZeroCount c₁ R₁) ≤ r_lo ^ L.length :=
      pow_le_pow_of_le_one hr_lo.le hr_lo1 hL_len
    have hF_ge : 2 * (c₁ / 2) ^ ((R₁ + R_mid) / (R₁ - R_mid)) ≤ ‖F.1 ⟨u, hu_ball⟩‖ :=
      zeroFree_harnack_lowerBound hF2 hc₁ hF0 hRm0 hRm1 hR1 hF_nz hu_ball hu_le
    rw [harnackLowerBound_def, hnorm_g]
    exact mul_le_mul hF_ge (hpow_ge.trans hprod_ge) (pow_nonneg hr_lo.le _) (norm_nonneg _)

end HarnackLowerBound

section PigeonholeMoat

private lemma pseudoHyperbolicExpr_triangle_weak {z w ζ : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hζ : ‖ζ‖ < 1) :
    TauCeti.pseudoHyperbolicExpr z w ≤
      TauCeti.pseudoHyperbolicExpr z ζ + TauCeti.pseudoHyperbolicExpr ζ w := by
  have hstr := pseudoHyperbolicExpr_triangle_strong hz hw hζ
  have ha_nn := TauCeti.pseudoHyperbolicExpr_nonneg z ζ
  have hb_nn := TauCeti.pseudoHyperbolicExpr_nonneg ζ w
  have hden :
      (1 : ℝ) ≤ 1 + TauCeti.pseudoHyperbolicExpr z ζ * TauCeti.pseudoHyperbolicExpr ζ w := by
    nlinarith
  exact hstr.trans (div_le_self (add_nonneg ha_nn hb_nn) hden)

private lemma exists_empty_moat_shell (Z : Finset ℂ) (a : ℂ) {K : ℕ}
    (hcard : Z.card ≤ K) {R₀ δ : ℝ} (hδ : 0 < δ) :
    ∃ j : Fin (K + 1), ∀ b ∈ Z,
      ¬ (R₀ + (j : ℝ) * δ < TauCeti.pseudoHyperbolicExpr b a ∧
          TauCeti.pseudoHyperbolicExpr b a ≤ R₀ + ((j : ℝ) + 1) * δ) := by
  classical
  let S : Fin (K + 1) → Finset ℂ := fun j ↦
    Z.filter fun b ↦
      R₀ + (j : ℝ) * δ < TauCeti.pseudoHyperbolicExpr b a ∧
        TauCeti.pseudoHyperbolicExpr b a ≤ R₀ + ((j : ℝ) + 1) * δ
  by_contra hall
  push Not at hall
  have hnonempty : ∀ j : Fin (K + 1), 1 ≤ (S j).card := fun j ↦ by
    obtain ⟨b, hbZ, hlo, hhi⟩ := hall j
    exact Finset.one_le_card.mpr ⟨b, Finset.mem_filter.mpr ⟨hbZ, hlo, hhi⟩⟩
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (K + 1))) : Set (Fin (K + 1))) S := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro b hbi hbj
    have hi := (Finset.mem_filter.mp hbi).2
    have hj := (Finset.mem_filter.mp hbj).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith
    · have hle : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      nlinarith
  have hsub : Finset.univ.biUnion S ⊆ Z := by
    intro b hb
    obtain ⟨j, _, hbj⟩ := Finset.mem_biUnion.mp hb
    exact (Finset.mem_filter.mp hbj).1
  have hsum_ge : K + 1 ≤ ∑ j : Fin (K + 1), (S j).card := by
    calc K + 1 = ∑ _j : Fin (K + 1), 1 := by simp
      _ ≤ ∑ j : Fin (K + 1), (S j).card := Finset.sum_le_sum fun j _ ↦ hnonempty j
  have hsum_le : ∑ j : Fin (K + 1), (S j).card ≤ K := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_card hsub).trans hcard
  omega

/-- **Pigeonhole-moat zero cluster theorem**: given a finite set of centers $A \subset B(0, 1)$
on which $\|g(a)\| \ge c_1 > 0$ ($\|g\| \le 2$), there is a map `Z_map : ℂ → Finset ℂ` with active
zero cluster $Z_{\mathrm{act}} = \bigcup_{a \in A} Z_{\mathrm{map}}(a)$ such that:
1. each cluster has cardinality at most $K = \mathrm{harnackZeroCount}(c_1, 99999 / 100000)$;
2. every $b \in Z_{\mathrm{map}}(a)$ lies in $B(0, 1)$ with $\rho(b, a) \le 9998 / 10000$;
3. away from the half-discs $D_\rho(b, r_* / 2)$ ($b \in Z_{\mathrm{act}}$), $\|g(z)\| \ge c_2$
   on every collar $D_\rho(a, 999 / 1000)$ ($a \in A$);
4. away from those half-discs, $\|g(z)\| \ge c_2$ on every zero-disc $D_\rho(b_0, r_*)$
   ($b_0 \in Z_{\mathrm{act}}$);
5. at most $K$ zero-discs $D_\rho(b, r_*)$ ($b \in Z_{\mathrm{act}}$) contain any point $z$ with
   $\rho(z, a) \le 9999 / 10000$ ($a \in A$). -/
theorem exists_pigeonhole_moat_zeros
    {g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hg2 : ‖g‖ ≤ 2)
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    {A : Finset ℂ}
    (hA_ball : ∀ a ∈ A, a ∈ ball (0 : ℂ) 1)
    (hA_ge : ∀ a ∈ A, ∀ ha : a ∈ ball (0 : ℂ) 1, c₁ ≤ ‖g.1 ⟨a, ha⟩‖) :
    ∃ (Z_map : ℂ → Finset ℂ),
      let Z_act : Finset ℂ := A.biUnion Z_map
      let K : ℕ := harnackZeroCount c₁ (99999 / 100000)
      let r_star : ℝ := moatZeroRadius c₁
      let c₂ : ℝ := harnackLowerBound c₁ (9999 / 10000) (99999 / 100000) (r_star / 2)
      (∀ a ∈ A, (Z_map a).card ≤ K) ∧
      (∀ a ∈ A, ∀ b ∈ Z_map a, b ∈ ball (0 : ℂ) 1 ∧
        TauCeti.pseudoHyperbolicExpr b a ≤ 9998 / 10000) ∧
      (∀ a ∈ A, ∀ z (hz : z ∈ ball (0 : ℂ) 1),
        TauCeti.pseudoHyperbolicExpr z a ≤ 999 / 1000 →
        (∀ b ∈ Z_act, r_star / 2 ≤ TauCeti.pseudoHyperbolicExpr z b) →
        c₂ ≤ ‖g.1 ⟨z, hz⟩‖) ∧
      (∀ b₀ ∈ Z_act, ∀ z (hz : z ∈ ball (0 : ℂ) 1),
        TauCeti.pseudoHyperbolicExpr z b₀ ≤ r_star →
        (∀ b ∈ Z_act, r_star / 2 ≤ TauCeti.pseudoHyperbolicExpr z b) →
        c₂ ≤ ‖g.1 ⟨z, hz⟩‖) ∧
      (∀ a ∈ A, ∀ z ∈ ball (0 : ℂ) 1,
        TauCeti.pseudoHyperbolicExpr z a ≤ 9999 / 10000 →
        (Z_act.filter fun b ↦ TauCeti.pseudoHyperbolicExpr z b ≤ r_star).card ≤ K) := by
  classical
  let K : ℕ := harnackZeroCount c₁ (99999 / 100000)
  let r_star : ℝ := moatZeroRadius c₁
  let c₂ : ℝ := harnackLowerBound c₁ (9999 / 10000) (99999 / 100000) (r_star / 2)
  have hr_pos : 0 < r_star := moatZeroRadius_pos c₁
  have hr_le : r_star ≤ 1 / 20000 := moatZeroRadius_le c₁
  have hr2_pos : 0 < r_star / 2 := by linarith
  have hr2_le1 : r_star / 2 ≤ 1 := by linarith
  have h16r : 16 * r_star = (8 / 10000 : ℝ) / ((K : ℝ) + 1) := by
    dsimp only [r_star, K]
    rw [moatZeroRadius_def]
    ring
  have hcenter : ∀ a : ℂ, a ∈ A →
      ∃ (Z_full : Finset ℂ) (j : Fin (K + 1)),
        (∀ b ∈ Z_full, ∃ hb : b ∈ ball (0 : ℂ) 1, g.1 ⟨b, hb⟩ = 0 ∧
          TauCeti.pseudoHyperbolicExpr b a < 99999 / 100000) ∧
        (∀ b : ℂ, ∀ hb : b ∈ ball (0 : ℂ) 1,
          TauCeti.pseudoHyperbolicExpr b a < 99999 / 100000 → g.1 ⟨b, hb⟩ = 0 → b ∈ Z_full) ∧
        Z_full.card ≤ K ∧
        (∀ {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1),
          TauCeti.pseudoHyperbolicExpr z a ≤ 9999 / 10000 →
          (∀ b ∈ Z_full, r_star / 2 ≤ TauCeti.pseudoHyperbolicExpr z b) →
          c₂ ≤ ‖g.1 ⟨z, hz⟩‖) ∧
        (∀ b ∈ Z_full,
          ¬ ((999 / 1000 : ℝ) + (j : ℝ) * (16 * r_star) < TauCeti.pseudoHyperbolicExpr b a ∧
              TauCeti.pseudoHyperbolicExpr b a ≤
                (999 / 1000 : ℝ) + ((j : ℝ) + 1) * (16 * r_star))) := by
    intro a haA
    have ha_ball := hA_ball a haA
    obtain ⟨Z_full, hZ_mem, hZ_all, hZ_card, hZ_low⟩ :=
      exists_zero_finset_harnack_lowerBound hg2 ha_ball hc₁ (hA_ge a haA ha_ball)
        (by norm_num : (0 : ℝ) < 9999 / 10000)
        (by norm_num : (9999 / 10000 : ℝ) < 99999 / 100000)
        (by norm_num : (99999 / 100000 : ℝ) < 1)
    obtain ⟨j, hj⟩ := exists_empty_moat_shell Z_full a hZ_card (R₀ := 999 / 1000)
      (δ := 16 * r_star) (by positivity)
    exact ⟨Z_full, j, hZ_mem, hZ_all, hZ_card,
      fun hz hza hdist ↦ hZ_low hz hza hr2_pos hr2_le1 hdist, hj⟩
  let Z_full_of : ∀ a : ℂ, a ∈ A → Finset ℂ := fun a haA ↦ (hcenter a haA).choose
  let j_of : ∀ a : ℂ, a ∈ A → Fin (K + 1) := fun a haA ↦ (hcenter a haA).choose_spec.choose
  have hspec : ∀ a (haA : a ∈ A),
      (∀ b ∈ Z_full_of a haA, ∃ hb : b ∈ ball (0 : ℂ) 1, g.1 ⟨b, hb⟩ = 0 ∧
        TauCeti.pseudoHyperbolicExpr b a < 99999 / 100000) ∧
      (∀ b : ℂ, ∀ hb : b ∈ ball (0 : ℂ) 1,
        TauCeti.pseudoHyperbolicExpr b a < 99999 / 100000 → g.1 ⟨b, hb⟩ = 0 →
        b ∈ Z_full_of a haA) ∧
      (Z_full_of a haA).card ≤ K ∧
      (∀ {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1),
        TauCeti.pseudoHyperbolicExpr z a ≤ 9999 / 10000 →
        (∀ b ∈ Z_full_of a haA, r_star / 2 ≤ TauCeti.pseudoHyperbolicExpr z b) →
        c₂ ≤ ‖g.1 ⟨z, hz⟩‖) ∧
      (∀ b ∈ Z_full_of a haA,
        ¬ ((999 / 1000 : ℝ) + ((j_of a haA : ℕ) : ℝ) * (16 * r_star) <
              TauCeti.pseudoHyperbolicExpr b a ∧
            TauCeti.pseudoHyperbolicExpr b a ≤
              (999 / 1000 : ℝ) + (((j_of a haA : ℕ) : ℝ) + 1) * (16 * r_star))) :=
    fun a haA ↦ (hcenter a haA).choose_spec.choose_spec
  let R_cut : ∀ a : ℂ, a ∈ A → ℝ := fun a haA ↦
    (999 / 1000 : ℝ) + ((j_of a haA : ℕ) : ℝ) * (16 * r_star)
  have hR_cut_ge : ∀ a (haA : a ∈ A), (999 / 1000 : ℝ) ≤ R_cut a haA := fun a haA ↦ by
    dsimp only [R_cut]
    have hnn : (0 : ℝ) ≤ ((j_of a haA : ℕ) : ℝ) * (16 * r_star) := by positivity
    linarith
  have hR_cut_le : ∀ a (haA : a ∈ A), R_cut a haA ≤ 9998 / 10000 := fun a haA ↦ by
    dsimp only [R_cut]
    rw [h16r]
    have hj_le : ((j_of a haA : ℕ) : ℝ) ≤ (K : ℝ) + 1 := by
      exact_mod_cast (j_of a haA).isLt.le
    have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hmul : ((j_of a haA : ℕ) : ℝ) * ((8 / 10000 : ℝ) / ((K : ℝ) + 1)) ≤ 8 / 10000 := by
      rw [mul_div_assoc', div_le_iff₀ hK_pos]
      nlinarith
    linarith
  let Z_map : ℂ → Finset ℂ := fun a ↦
    if haA : a ∈ A then
      (Z_full_of a haA).filter fun b ↦ TauCeti.pseudoHyperbolicExpr b a ≤ R_cut a haA
    else ∅
  let Z_act : Finset ℂ := A.biUnion Z_map
  have hZ_map_eq : ∀ a (haA : a ∈ A),
      Z_map a = (Z_full_of a haA).filter fun b ↦
        TauCeti.pseudoHyperbolicExpr b a ≤ R_cut a haA := fun a haA ↦ by
    dsimp only [Z_map]
    exact dite_eq_left_of_eq_true (eq_true haA)
  have hZ_full_gap : ∀ a (haA : a ∈ A), ∀ b ∈ Z_full_of a haA,
      b ∈ Z_map a ∨ R_cut a haA + 16 * r_star < TauCeti.pseudoHyperbolicExpr b a := by
    intro a haA b hb
    by_cases hle : TauCeti.pseudoHyperbolicExpr b a ≤ R_cut a haA
    · left
      rw [hZ_map_eq a haA]
      exact Finset.mem_filter.mpr ⟨hb, hle⟩
    · right
      push Not at hle
      have hmoat := (hspec a haA).2.2.2.2 b hb
      have hhi :
          (999 / 1000 : ℝ) + (((j_of a haA : ℕ) : ℝ) + 1) * (16 * r_star) =
            R_cut a haA + 16 * r_star := by
        dsimp only [R_cut]
        ring
      rw [hhi] at hmoat
      by_contra hnot
      push Not at hnot
      exact hmoat ⟨hle, hnot⟩
  refine ⟨Z_map, ?_, ?_, ?_, ?_, ?_⟩
  · intro a haA
    rw [hZ_map_eq a haA]
    exact (Finset.card_filter_le _ _).trans (hspec a haA).2.2.1
  · intro a haA b hb
    rw [hZ_map_eq a haA, Finset.mem_filter] at hb
    obtain ⟨hb_ball, _, _⟩ := (hspec a haA).1 b hb.1
    exact ⟨hb_ball, hb.2.trans (hR_cut_le a haA)⟩
  · intro a haA z hz hza hdist
    have hza_mid : TauCeti.pseudoHyperbolicExpr z a ≤ 9999 / 10000 :=
      hza.trans (by norm_num)
    refine (hspec a haA).2.2.2.1 hz hza_mid fun b hb_full ↦ ?_
    rcases hZ_full_gap a haA b hb_full with hb_map | hb_far
    · exact hdist b (Finset.mem_biUnion.mpr ⟨a, haA, hb_map⟩)
    · obtain ⟨hb_ball, _, _⟩ := (hspec a haA).1 b hb_full
      have htri := pseudoHyperbolicExpr_triangle_weak
        (mem_ball_zero_iff.mp hb_ball) (mem_ball_zero_iff.mp (hA_ball a haA))
        (mem_ball_zero_iff.mp hz)
      rw [TauCeti.pseudoHyperbolicExpr_comm b z] at htri
      have hRc := hR_cut_ge a haA
      linarith
  · intro b₀ hb₀ z hz hzb₀ hdist
    obtain ⟨a, haA, hb₀_map⟩ := Finset.mem_biUnion.mp hb₀
    rw [hZ_map_eq a haA, Finset.mem_filter] at hb₀_map
    obtain ⟨hb₀_ball, _, _⟩ := (hspec a haA).1 b₀ hb₀_map.1
    have hza_tri := pseudoHyperbolicExpr_triangle_weak
      (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp (hA_ball a haA))
      (mem_ball_zero_iff.mp hb₀_ball)
    have hza_le : TauCeti.pseudoHyperbolicExpr z a ≤ r_star + R_cut a haA := by
      linarith [hb₀_map.2]
    have hza_mid : TauCeti.pseudoHyperbolicExpr z a ≤ 9999 / 10000 := by
      have hRc := hR_cut_le a haA
      linarith
    refine (hspec a haA).2.2.2.1 hz hza_mid fun b hb_full ↦ ?_
    rcases hZ_full_gap a haA b hb_full with hb_map | hb_far
    · exact hdist b (Finset.mem_biUnion.mpr ⟨a, haA, hb_map⟩)
    · obtain ⟨hb_ball, _, _⟩ := (hspec a haA).1 b hb_full
      have htri := pseudoHyperbolicExpr_triangle_weak
        (mem_ball_zero_iff.mp hb_ball) (mem_ball_zero_iff.mp (hA_ball a haA))
        (mem_ball_zero_iff.mp hz)
      rw [TauCeti.pseudoHyperbolicExpr_comm b z] at htri
      linarith
  · intro a haA z hz hza
    have hsub :
        (Z_act.filter fun b ↦ TauCeti.pseudoHyperbolicExpr z b ≤ r_star) ⊆ Z_full_of a haA := by
      intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨a', ha'A, hb_map⟩ := Finset.mem_biUnion.mp hb.1
      rw [hZ_map_eq a' ha'A, Finset.mem_filter] at hb_map
      obtain ⟨hb_ball, hgb0, _⟩ := (hspec a' ha'A).1 b hb_map.1
      have htri := pseudoHyperbolicExpr_triangle_weak
        (mem_ball_zero_iff.mp hb_ball) (mem_ball_zero_iff.mp (hA_ball a haA))
        (mem_ball_zero_iff.mp hz)
      rw [TauCeti.pseudoHyperbolicExpr_comm b z] at htri
      have hba_lt : TauCeti.pseudoHyperbolicExpr b a < 99999 / 100000 := by linarith
      exact (hspec a haA).2.1 b hb_ball hba_lt hgb0
    exact (Finset.card_le_card hsub).trans (hspec a haA).2.2.1

end PigeonholeMoat

end Complex
