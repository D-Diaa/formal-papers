module

public import PaperLib.Analysis.ODE.Halanay
public import PaperLib.Analysis.Real.DiniDeriv

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Forced Time-Varying Halanay Inequalities and Delay-Dependent Decay Rates

This module develops forced, time-varying-delay Halanay differential inequalities and
delay-dependent exponential decay rates on top of `PaperLib.Analysis.ODE.Halanay`, proved
entirely under standard Lean axioms.

Given a dissipative scalar coefficient $a < 0$, a nonnegative delay coupling $b \ge 0$, a
nonnegative constant forcing term $c \ge 0$, a contraction margin $\sigma > 0$ with
$a + b \le -\sigma$, and a time-varying delay $0 \le \tau(t) \le \tau_0$ for $t \ge t_0$, every
nonnegative continuous trajectory $u \colon [t_0 - \tau_0, \infty) \to \mathbb{R}$ satisfying
\[
  D^+ u(t) \le a\,u(t) + b \sup_{s \in [t - \tau(t), t]} u(s) + c \qquad (t \ge t_0)
\]
obeys the shifted exponential decay bound
\[
  u(t) \le \Bigl(\sup_{s \in [t_0 - \tau_0, t_0]} u(s)\Bigr)\,e^{-\hat{\lambda}(t - t_0)}
    + \frac{c}{\sigma} \qquad (t \ge t_0),
\]
where $\hat{\lambda} = \inf_{t \ge t_0} \lambda(t) > 0$ is the infimum of the instantaneous
characteristic roots solving $\lambda(t) + a + b e^{\lambda(t)\tau(t)} = 0$, which coincides with
the canonical Halanay rate at the supremum delay $\sup_{t \ge t_0} \tau(t)$.

## Main declarations

* Instantaneous and infimum rates: `ODE.instantHalanayRoot`, `ODE.instantHalanayRoot_def`,
  `ODE.instantHalanayRoot_apply`, `ODE.instantHalanayRoot_eq_iff`,
  `ODE.instantHalanayRoot_char_eq`, `ODE.infHalanayRate`, `ODE.infHalanayRate_def`,
  `ODE.infHalanayRate_eq_sInf_roots`, `ODE.le_infHalanayRate_of_delay_bound`,
  `ODE.infHalanayRate_pos`, `ODE.infHalanayRate_eq_halanayRate_sSup`.
* Forced time-varying Halanay inequalities: `ODE.halanay_forced_time_varying`,
  `ODE.halanay_forced_initial_abs`.
* Constant-delay convergence rate and monotonicity: `ODE.delayConvergenceRate`,
  `ODE.delayConvergenceRate_def`, `ODE.delayConvergenceRate_pos`,
  `ODE.delayConvergenceRate_eq_iff`, `ODE.delayConvergenceRate_char_eq`,
  `ODE.delayConvergenceRate_ge_iff`, `ODE.halanay_forced_const_delay`,
  `ODE.delayConvergenceRate_antitone_tauMax`, `ODE.delayConvergenceRate_strictAnti_tauMax`.
* Non-degenerate positive-delay, positive-forcing witness: `ODE.halanay_forced_positive_witness`.
-/

public section

open Filter Set
open scoped Topology

namespace ODE

/-! ### Part 1: Instantaneous and Infimum Halanay Rates -/

section HalanayRate

/-- The instantaneous Halanay characteristic root at time `t` for decay coefficient `a`,
delay weight `b`, and time-varying delay `τ t`. -/
noncomputable def instantHalanayRoot (a b : ℝ) (τ : ℝ → ℝ) (t : ℝ) : ℝ :=
  halanayRate (-a) b (τ t) 0

/-- Definitional expansion of `ODE.instantHalanayRoot`. -/
theorem instantHalanayRoot_def (a b : ℝ) (τ : ℝ → ℝ) :
    instantHalanayRoot a b τ = fun t ↦ halanayRate (-a) b (τ t) 0 := by rfl

/-- Pointwise evaluation of `ODE.instantHalanayRoot`. -/
@[simp]
theorem instantHalanayRoot_apply (a b : ℝ) (τ : ℝ → ℝ) (t : ℝ) :
    instantHalanayRoot a b τ t = halanayRate (-a) b (τ t) 0 := by rfl

/-- A real number `lam` solves the instantaneous characteristic equation at `t` if and only if
it equals `instantHalanayRoot a b τ t`. -/
theorem instantHalanayRoot_eq_iff {a b : ℝ} {τ : ℝ → ℝ} {t lam : ℝ}
    (hb : 0 ≤ b) (hτt : 0 ≤ τ t) :
    lam + a + b * Real.exp (lam * τ t) = 0 ↔ lam = instantHalanayRoot a b τ t := by
  have hchar :
      lam + a + b * Real.exp (lam * τ t) = 0 ↔ halanayCharFun b (τ t) 0 lam = -a := by
    rw [halanayCharFun_def]
    constructor <;> intro h <;> linarith
  rw [hchar, instantHalanayRoot_apply]
  exact halanayRate_unique hb hτt

/-- `instantHalanayRoot a b τ t` satisfies its defining characteristic equation whenever
`0 ≤ b` and `0 ≤ τ t`. -/
theorem instantHalanayRoot_char_eq {a b : ℝ} {τ : ℝ → ℝ} {t : ℝ}
    (hb : 0 ≤ b) (hτt : 0 ≤ τ t) :
    instantHalanayRoot a b τ t + a +
      b * Real.exp (instantHalanayRoot a b τ t * τ t) = 0 :=
  (instantHalanayRoot_eq_iff hb hτt).mpr rfl

/-- The infimum Halanay decay rate over times `t ≥ t₀`. -/
noncomputable def infHalanayRate (a b t₀ : ℝ) (τ : ℝ → ℝ) : ℝ :=
  sInf ((instantHalanayRoot a b τ) '' Set.Ici t₀)

/-- Definitional expansion of `ODE.infHalanayRate`. -/
theorem infHalanayRate_def (a b t₀ : ℝ) (τ : ℝ → ℝ) :
    infHalanayRate a b t₀ τ = sInf ((instantHalanayRoot a b τ) '' Set.Ici t₀) := by rfl

/-- `infHalanayRate` equals the infimum of all instantaneous characteristic roots over
`t ≥ t₀`. -/
theorem infHalanayRate_eq_sInf_roots {a b t₀ : ℝ} {τ : ℝ → ℝ}
    (hb : 0 ≤ b) (hτ : ∀ t ≥ t₀, 0 ≤ τ t) :
    infHalanayRate a b t₀ τ =
      sInf {lam : ℝ | ∃ t ≥ t₀, lam + a + b * Real.exp (lam * τ t) = 0} := by
  rw [infHalanayRate_def]
  refine congrArg sInf (Set.ext fun lam ↦ ?_)
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, instantHalanayRoot_char_eq hb (hτ t ht)⟩
  · rintro ⟨t, ht, hlam⟩
    exact ⟨t, ht, ((instantHalanayRoot_eq_iff hb (hτ t ht)).mp hlam).symm⟩

private lemma bddAbove_delay_image {t₀ τ₀ : ℝ} {τ : ℝ → ℝ}
    (hτ : ∀ t ≥ t₀, 0 ≤ τ t ∧ τ t ≤ τ₀) :
    BddAbove (τ '' Set.Ici t₀) :=
  ⟨τ₀, forall_mem_image.mpr fun t ht ↦ (hτ t ht).2⟩

private lemma sSup_delay_nonneg {t₀ τ₀ : ℝ} {τ : ℝ → ℝ}
    (hτ : ∀ t ≥ t₀, 0 ≤ τ t ∧ τ t ≤ τ₀) :
    0 ≤ sSup (τ '' Set.Ici t₀) :=
  (hτ t₀ le_rfl).1.trans (le_csSup (bddAbove_delay_image hτ) ⟨t₀, le_rfl, rfl⟩)

private lemma sSup_delay_le {t₀ τ₀ : ℝ} {τ : ℝ → ℝ}
    (hτ : ∀ t ≥ t₀, 0 ≤ τ t ∧ τ t ≤ τ₀) :
    sSup (τ '' Set.Ici t₀) ≤ τ₀ :=
  csSup_le ⟨τ t₀, t₀, le_rfl, rfl⟩ (forall_mem_image.mpr fun t ht ↦ (hτ t ht).2)

/-- Under a uniform delay upper bound `τ t ≤ τ₀`, `infHalanayRate` is bounded below by the
worst-case constant-delay rate `halanayRate (-a) b τ₀ 0`. -/
theorem le_infHalanayRate_of_delay_bound {a b t₀ τ₀ : ℝ} {τ : ℝ → ℝ}
    (hb : 0 ≤ b) (hτ₀ : 0 ≤ τ₀) (hab : a + b < 0)
    (hτ : ∀ t ≥ t₀, 0 ≤ τ t ∧ τ t ≤ τ₀) :
    halanayRate (-a) b τ₀ 0 ≤ infHalanayRate a b t₀ τ := by
  have hL₀_nonneg : 0 ≤ halanayRate (-a) b τ₀ 0 :=
    (halanayRate_pos hb hτ₀ (by linarith)).le
  rw [infHalanayRate_def]
  refine le_csInf ⟨instantHalanayRoot a b τ t₀, t₀, le_rfl, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have hle : halanayCharFun b (τ t) 0 (halanayRate (-a) b τ₀ 0) ≤ -a := by
    have hexp : Real.exp (halanayRate (-a) b τ₀ 0 * τ t) ≤
        Real.exp (halanayRate (-a) b τ₀ 0 * τ₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hτ t ht).2 hL₀_nonneg)
    have hchar := halanayCharFun_halanayRate (a := -a) (α := 0) hb hτ₀
    rw [halanayCharFun_def] at hchar ⊢
    nlinarith [mul_le_mul_of_nonneg_left hexp hb]
  rw [instantHalanayRoot_apply, ← (strictMono_halanayCharFun hb (hτ t ht).1 0).le_iff_le,
    halanayCharFun_halanayRate hb (hτ t ht).1]
  exact hle

/-- Under `0 ≤ b`, `0 ≤ τ₀`, `a + b < 0`, and `0 ≤ τ t ≤ τ₀` for `t ≥ t₀`, `infHalanayRate` is
strictly positive. -/
theorem infHalanayRate_pos {a b t₀ τ₀ : ℝ} {τ : ℝ → ℝ}
    (hb : 0 ≤ b) (hτ₀ : 0 ≤ τ₀) (hab : a + b < 0)
    (hτ : ∀ t ≥ t₀, 0 ≤ τ t ∧ τ t ≤ τ₀) :
    0 < infHalanayRate a b t₀ τ :=
  lt_of_lt_of_le (halanayRate_pos hb hτ₀ (by linarith))
    (le_infHalanayRate_of_delay_bound hb hτ₀ hab hτ)

/-- Exact identification of the infimum rate `infHalanayRate a b t₀ τ` with the canonical
Halanay rate at the supremum delay `sSup (τ '' Set.Ici t₀)`. -/
theorem infHalanayRate_eq_halanayRate_sSup {a b t₀ τ₀ : ℝ} {τ : ℝ → ℝ}
    (hb : 0 ≤ b) (hτ₀ : 0 ≤ τ₀) (hab : a + b < 0)
    (hτ : ∀ t ≥ t₀, 0 ≤ τ t ∧ τ t ≤ τ₀) :
    infHalanayRate a b t₀ τ = halanayRate (-a) b (sSup (τ '' Set.Ici t₀)) 0 := by
  set τSup : ℝ := sSup (τ '' Set.Ici t₀)
  have hbdd_τ : BddAbove (τ '' Set.Ici t₀) := bddAbove_delay_image hτ
  have hτSup_nonneg : 0 ≤ τSup := sSup_delay_nonneg hτ
  have hle_root : ∀ t ≥ t₀, halanayRate (-a) b τSup 0 ≤ instantHalanayRoot a b τ t :=
    fun t ht ↦ halanayRate_antitone_delay hb (by linarith) (hτ t ht).1
      (le_csSup hbdd_τ ⟨t, ht, rfl⟩)
  have hge : halanayRate (-a) b τSup 0 ≤ infHalanayRate a b t₀ τ := by
    rw [infHalanayRate_def]
    refine le_csInf ⟨instantHalanayRoot a b τ t₀, t₀, le_rfl, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩; exact hle_root t ht
  have hbdd_root : BddBelow ((instantHalanayRoot a b τ) '' Set.Ici t₀) :=
    ⟨halanayRate (-a) b τSup 0, forall_mem_image.mpr hle_root⟩
  set L : ℝ := infHalanayRate a b t₀ τ
  have hL_pos : 0 < L := infHalanayRate_pos hb hτ₀ hab hτ
  have hL_le_char : ∀ t ≥ t₀, halanayCharFun b (τ t) 0 L ≤ -a := fun t ht ↦
    halanayCharFun_le_of_le_halanayRate hb (hτ t ht).1
      (csInf_le hbdd_root ⟨t, ht, rfl⟩)
  have hL_char_sup : halanayCharFun b τSup 0 L ≤ -a := by
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simpa [halanayCharFun_def] using hL_le_char t₀ le_rfl
    · have hnum_pos : 0 < -a - L := by
        have h0 := hL_le_char t₀ le_rfl; rw [halanayCharFun_def] at h0
        linarith [mul_pos hb_pos (Real.exp_pos (L * τ t₀))]
      have htau_le : ∀ t ≥ t₀, τ t ≤ Real.log ((-a - L) / b) / L := fun t ht ↦ by
        have ht_le := hL_le_char t ht; rw [halanayCharFun_def] at ht_le
        have hlog : L * τ t ≤ Real.log ((-a - L) / b) :=
          (Real.le_log_iff_exp_le (div_pos hnum_pos hb_pos)).mpr
            ((le_div_iff₀' hb_pos).mpr (by linarith))
        exact (le_div_iff₀' hL_pos).mpr hlog
      have hsup_le : τSup ≤ Real.log ((-a - L) / b) / L :=
        csSup_le ⟨τ t₀, t₀, le_rfl, rfl⟩ (forall_mem_image.mpr htau_le)
      have hexp_sup : Real.exp (L * τSup) ≤ (-a - L) / b :=
        (Real.exp_le_exp.mpr ((le_div_iff₀' hL_pos).mp hsup_le)).trans_eq
          (Real.exp_log (div_pos hnum_pos hb_pos))
      rw [halanayCharFun_def]
      linarith [(le_div_iff₀' hb_pos).mp hexp_sup]
  have hle : L ≤ halanayRate (-a) b τSup 0 := by
    rw [← (strictMono_halanayCharFun hb hτSup_nonneg 0).le_iff_le,
      halanayCharFun_halanayRate hb hτSup_nonneg]
    exact hL_char_sup
  exact le_antisymm hle hge

end HalanayRate

/-! ### Part 2: Forced Time-Varying Halanay Inequalities -/

section ForcedHalanay

private lemma upperRightDini_shift_sub (u : ℝ → ℝ) (t₀ k s : ℝ) :
    Real.upperRightDini (fun x ↦ u (t₀ + x) - k) s = Real.upperRightDini u (t₀ + s) := by
  have hsub :
      Real.upperRightDini (fun x ↦ u (t₀ + x) - k) s =
        Real.upperRightDini (fun x ↦ u (t₀ + x)) s := by
    simpa only [EReal.coe_zero, sub_zero] using
      Real.upperRightDini_sub_of_hasDerivWithinAt
        (f := fun x ↦ u (t₀ + x)) (hasDerivWithinAt_const s (Set.Ici s) k)
  rw [hsub, Real.upperRightDini_eq_limsup_Ioi_zero, Real.upperRightDini_eq_limsup_Ioi_zero]
  simp_rw [add_assoc]

private lemma delayWindowSup_shift_le {u : ℝ → ℝ} {τ : ℝ → ℝ} {t₀ τ₀ r s k : ℝ}
    (hr_le : r ≤ τ₀) (hs : 0 ≤ s) (hτ : ∀ t ≥ t₀, 0 ≤ τ t ∧ τ t ≤ r)
    (hu_cont : ContinuousOn u (Set.Ici (t₀ - τ₀))) :
    sSup (u '' Set.Icc (t₀ + s - τ (t₀ + s)) (t₀ + s)) ≤
      delayWindowSup (fun x ↦ u (t₀ + x) - k) r s + k := by
  set t : ℝ := t₀ + s
  set v : ℝ → ℝ := fun x ↦ u (t₀ + x) - k
  have hτt := hτ t (by dsimp [t]; linarith)
  have hv_cont : ContinuousOn v (Set.Icc (s - r) s) := by
    have hsub : Set.Icc (s - r) s ⊆ (fun x ↦ t₀ + x) ⁻¹' Set.Ici (t₀ - τ₀) := fun x hx ↦ by
      change t₀ - τ₀ ≤ t₀ + x; linarith [hx.1]
    exact (hu_cont.comp (continuousOn_const.add continuousOn_id) hsub).sub continuousOn_const
  refine csSup_le ⟨u t, t, right_mem_Icc.mpr (by linarith [hτt.1]), rfl⟩ ?_
  rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
  have hle : v (s + (y - t)) ≤ delayWindowSup v r s :=
    le_delayWindowSup hv_cont ⟨by linarith, by linarith⟩
  have harg : t₀ + (s + (y - t)) = y := by dsimp [t]; ring
  dsimp [v] at hle; rw [harg] at hle; linarith

/-- **Forced time-varying-delay Halanay inequality**: for a nonnegative continuous function `u`
on `[t₀ - τ₀, ∞)` satisfying $D^+ u(t) \le a u(t) + b \sup_{s \in [t - \tau(t), t]} u(s) + c$
for $t \ge t_0$, with $0 \le \tau(t) \le \tau_0$, $b \ge 0$, $c \ge 0$, and $a + b \le -\sigma < 0$
(which automatically forces $a < 0$), `infHalanayRate a b t₀ τ` is positive and `u t` satisfies
the shifted exponential bound with factor `Real.exp (-infHalanayRate a b t₀ τ * (t - t₀))`. -/
theorem halanay_forced_time_varying {u : ℝ → ℝ} {τ : ℝ → ℝ} {t₀ τ₀ a b c σ : ℝ}
    (hτ₀ : 0 ≤ τ₀)
    (hτ : ∀ t ≥ t₀, 0 ≤ τ t ∧ τ t ≤ τ₀)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hσ : 0 < σ) (hab : a + b ≤ -σ)
    (hu_nonneg : ∀ t ≥ t₀ - τ₀, 0 ≤ u t)
    (hu_cont : ContinuousOn u (Set.Ici (t₀ - τ₀)))
    (hdini : ∀ t ≥ t₀, Real.upperRightDini u t ≤
      ((a * u t + b * sSup (u '' Set.Icc (t - τ t) t) + c : ℝ) : EReal)) :
    0 < infHalanayRate a b t₀ τ ∧
      ∀ t ≥ t₀, u t ≤ sSup (u '' Set.Icc (t₀ - τ₀) t₀) *
        Real.exp (-infHalanayRate a b t₀ τ * (t - t₀)) + c / σ := by
  have hab_lt : a + b < 0 := by linarith
  refine ⟨infHalanayRate_pos hb hτ₀ hab_lt hτ, ?_⟩
  set r : ℝ := sSup (τ '' Set.Ici t₀)
  have hr_nonneg : 0 ≤ r := sSup_delay_nonneg hτ
  have hr_le : r ≤ τ₀ := sSup_delay_le hτ
  have hτ_le_r : ∀ t ≥ t₀, 0 ≤ τ t ∧ τ t ≤ r := fun t ht ↦
    ⟨(hτ t ht).1, le_csSup (bddAbove_delay_image hτ) ⟨t, ht, rfl⟩⟩
  set M : ℝ := sSup (u '' Set.Icc (t₀ - τ₀) t₀)
  have hbdd_M : BddAbove (u '' Set.Icc (t₀ - τ₀) t₀) :=
    isCompact_Icc.bddAbove_image (hu_cont.mono Icc_subset_Ici_self)
  have hM_nonneg : 0 ≤ M :=
    (hu_nonneg t₀ (by linarith)).trans
      (le_csSup hbdd_M ⟨t₀, right_mem_Icc.mpr (by linarith), rfl⟩)
  let v : ℝ → ℝ := fun s ↦ u (t₀ + s) - c / σ
  have hv_cont : ContinuousOn v (Set.Ici (-r)) := by
    have hsub : Set.Ici (-r) ⊆ (fun x ↦ t₀ + x) ⁻¹' Set.Ici (t₀ - τ₀) := fun s hs ↦ by
      change t₀ - τ₀ ≤ t₀ + s; linarith [show -r ≤ s from hs]
    exact (hu_cont.comp (continuousOn_const.add continuousOn_id) hsub).sub continuousOn_const
  have hv_init : ∀ s ∈ Set.Icc (-r) 0, v s ≤ M := fun s hs ↦ by
    have hu_le : u (t₀ + s) ≤ M :=
      le_csSup hbdd_M ⟨t₀ + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
    have hcσ : 0 ≤ c / σ := div_nonneg hc hσ.le
    dsimp [v]; linarith
  have hv_dini : ∀ s ∈ Set.Ici (0 : ℝ), Real.upperRightDini v s ≤
      ((-(-a) * v s + b * delayWindowSup v r s : ℝ) : EReal) := by
    intro s hs
    have hd_u := hdini (t₀ + s) (by linarith [show (0 : ℝ) ≤ s from hs])
    have hb_sup := mul_le_mul_of_nonneg_left
      (delayWindowSup_shift_le (k := c / σ) hr_le hs hτ_le_r hu_cont) hb
    have h1 : (a + b) * (c / σ) ≤ -σ * (c / σ) :=
      mul_le_mul_of_nonneg_right hab (div_nonneg hc hσ.le)
    have h2 : -σ * (c / σ) + c = 0 := by field_simp [hσ.ne']; ring
    have hu_eq : u (t₀ + s) = v s + c / σ := by dsimp [v]; ring
    have hrhs : a * u (t₀ + s) +
        b * sSup (u '' Set.Icc (t₀ + s - τ (t₀ + s)) (t₀ + s)) + c ≤
        -(-a) * v s + b * delayWindowSup v r s := by
      rw [hu_eq]; linarith
    rw [upperRightDini_shift_sub]
    exact hd_u.trans (EReal.coe_le_coe_iff.mpr hrhs)
  have hcl := le_mul_exp_of_upperRightDini_le_classical
    hb hr_nonneg (by linarith : b < -a) hM_nonneg hv_cont hv_init hv_dini
  have hrate_eq : infHalanayRate a b t₀ τ = halanayRate (-a) b r 0 :=
    infHalanayRate_eq_halanayRate_sSup hb hτ₀ hab_lt hτ
  intro t ht
  have hbound := hcl (t - t₀) (sub_nonneg.mpr ht)
  dsimp [v] at hbound
  rw [show t₀ + (t - t₀) = t by ring, ← hrate_eq] at hbound
  linarith

/-- Corollary of `halanay_forced_time_varying` with explicit initial-segment condition
`u t = |φ t|` on `[t₀ - τ₀, t₀]` for a continuous initial function `φ`. -/
theorem halanay_forced_initial_abs {u φ τ : ℝ → ℝ} {t₀ τ₀ a b c σ : ℝ}
    (hτ₀ : 0 ≤ τ₀)
    (hτ : ∀ t ≥ t₀, 0 ≤ τ t ∧ τ t ≤ τ₀)
    (hφ_cont : ContinuousOn φ (Set.Icc (t₀ - τ₀) t₀))
    (hinit : ∀ t ∈ Set.Icc (t₀ - τ₀) t₀, u t = |φ t|)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hσ : 0 < σ) (hab : a + b ≤ -σ)
    (hu_nonneg : ∀ t ≥ t₀, 0 ≤ u t)
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hdini : ∀ t ≥ t₀, Real.upperRightDini u t ≤
      ((a * u t + b * sSup (u '' Set.Icc (t - τ t) t) + c : ℝ) : EReal)) :
    0 < infHalanayRate a b t₀ τ ∧
      ∀ t ≥ t₀, u t ≤ sSup ((fun s ↦ |φ s|) '' Set.Icc (t₀ - τ₀) t₀) *
        Real.exp (-infHalanayRate a b t₀ τ * (t - t₀)) + c / σ := by
  have hu_nonneg' : ∀ t ≥ t₀ - τ₀, 0 ≤ u t := fun t ht ↦ by
    rcases le_or_gt t t₀ with hle | hgt
    · rw [hinit t ⟨ht, hle⟩]; exact abs_nonneg _
    · exact hu_nonneg t hgt.le
  have hu_cont' : ContinuousOn u (Set.Ici (t₀ - τ₀)) := by
    rw [← Set.Icc_union_Ici_eq_Ici (sub_le_self t₀ hτ₀)]
    exact (hφ_cont.abs.congr fun t ht ↦ hinit t ht).union_of_isClosed
      hu_cont isClosed_Icc isClosed_Ici
  have himage : u '' Set.Icc (t₀ - τ₀) t₀ = (fun s ↦ |φ s|) '' Set.Icc (t₀ - τ₀) t₀ :=
    Set.image_congr fun s hs ↦ hinit s hs
  have hres := halanay_forced_time_varying hτ₀ hτ hb hc hσ hab hu_nonneg' hu_cont' hdini
  rwa [himage] at hres

end ForcedHalanay

/-! ### Part 3: Constant-Delay Rate Equation and Delay Monotonicity -/

section ConstantDelayRate

/-- Convergence rate solving $\lambda - \bar\sigma + \underline\sigma e^{\lambda \tau_{\max}} = 0$
for constant maximal delay `τMax ≥ 0` and contraction/delay bounds `σLow < σHigh`. -/
noncomputable def delayConvergenceRate (σHigh σLow τMax : ℝ) : ℝ :=
  halanayRate σHigh σLow τMax 0

/-- Definitional expansion of `ODE.delayConvergenceRate`. -/
theorem delayConvergenceRate_def (σHigh σLow τMax : ℝ) :
    delayConvergenceRate σHigh σLow τMax = halanayRate σHigh σLow τMax 0 := by rfl

/-- When `0 ≤ σLow`, `0 ≤ τMax`, and `σLow < σHigh`, `delayConvergenceRate` is strictly
positive. -/
theorem delayConvergenceRate_pos {σHigh σLow τMax : ℝ}
    (hLow : 0 ≤ σLow) (hτ : 0 ≤ τMax) (hGap : σLow < σHigh) :
    0 < delayConvergenceRate σHigh σLow τMax :=
  halanayRate_pos hLow hτ (by linarith)

/-- Uniqueness equivalence for the constant-delay characteristic equation. -/
theorem delayConvergenceRate_eq_iff {σHigh σLow τMax lam : ℝ}
    (hLow : 0 ≤ σLow) (hτ : 0 ≤ τMax) :
    lam - σHigh + σLow * Real.exp (lam * τMax) = 0 ↔
      lam = delayConvergenceRate σHigh σLow τMax := by
  have hchar : lam - σHigh + σLow * Real.exp (lam * τMax) = 0 ↔
      halanayCharFun σLow τMax 0 lam = σHigh := by
    rw [halanayCharFun_def]; constructor <;> intro h <;> linarith
  rw [hchar, delayConvergenceRate_def]
  exact halanayRate_unique hLow hτ

/-- `delayConvergenceRate` satisfies the constant-delay characteristic equation. -/
theorem delayConvergenceRate_char_eq {σHigh σLow τMax : ℝ}
    (hLow : 0 ≤ σLow) (hτ : 0 ≤ τMax) :
    delayConvergenceRate σHigh σLow τMax - σHigh +
      σLow * Real.exp (delayConvergenceRate σHigh σLow τMax * τMax) = 0 :=
  (delayConvergenceRate_eq_iff hLow hτ).mpr rfl

/-- Implicit delay threshold characterization for a desired decay rate `lam`:
`lam ≤ delayConvergenceRate σHigh σLow τMax` if and only if
`lam - σHigh + σLow * Real.exp (lam * τMax) ≤ 0`. -/
theorem delayConvergenceRate_ge_iff {σHigh σLow τMax lam : ℝ}
    (hLow : 0 ≤ σLow) (hτ : 0 ≤ τMax) :
    lam ≤ delayConvergenceRate σHigh σLow τMax ↔
      lam - σHigh + σLow * Real.exp (lam * τMax) ≤ 0 := by
  rw [delayConvergenceRate_def,
    ← (strictMono_halanayCharFun hLow hτ 0).le_iff_le,
    halanayCharFun_halanayRate hLow hτ, halanayCharFun_def]
  constructor <;> intro h <;> linarith

/-- Specialization of `halanay_forced_time_varying` to constant delay `τMax ≥ 0`, yielding the
convergence rate `delayConvergenceRate σHigh σLow τMax`. -/
theorem halanay_forced_const_delay {u : ℝ → ℝ} {t₀ τMax σHigh σLow c : ℝ}
    (hτ : 0 ≤ τMax) (hLow : 0 ≤ σLow) (hGap : σLow < σHigh) (hc : 0 ≤ c)
    (hu_nonneg : ∀ t ≥ t₀ - τMax, 0 ≤ u t)
    (hu_cont : ContinuousOn u (Set.Ici (t₀ - τMax)))
    (hdini : ∀ t ≥ t₀, Real.upperRightDini u t ≤
      ((-σHigh * u t + σLow * sSup (u '' Set.Icc (t - τMax) t) + c : ℝ) : EReal)) :
    0 < delayConvergenceRate σHigh σLow τMax ∧
      ∀ t ≥ t₀, u t ≤ sSup (u '' Set.Icc (t₀ - τMax) t₀) *
        Real.exp (-delayConvergenceRate σHigh σLow τMax * (t - t₀)) +
        c / (σHigh - σLow) := by
  have hrate :
      infHalanayRate (-σHigh) σLow t₀ (fun _ ↦ τMax) = delayConvergenceRate σHigh σLow τMax := by
    rw [infHalanayRate_def, delayConvergenceRate_def]
    have hpt : ∀ t : ℝ, instantHalanayRoot (-σHigh) σLow (fun _ ↦ τMax) t =
        halanayRate σHigh σLow τMax 0 := fun t ↦ by simp [instantHalanayRoot_apply]
    simp_rw [hpt, (nonempty_Ici (a := t₀)).image_const, csInf_singleton]
  have hres := halanay_forced_time_varying (τ := fun _ ↦ τMax) (a := -σHigh) (b := σLow)
    (c := c) (σ := σHigh - σLow) hτ (fun _ _ ↦ ⟨hτ, le_rfl⟩) hLow hc
    (sub_pos.mpr hGap) (by linarith) hu_nonneg hu_cont hdini
  rwa [hrate] at hres

/-- Larger maximal delay `τ₁ ≤ τ₂` cannot increase `delayConvergenceRate`. -/
theorem delayConvergenceRate_antitone_tauMax {σHigh σLow τ₁ τ₂ : ℝ}
    (hLow : 0 ≤ σLow) (hGap : σLow ≤ σHigh) (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    delayConvergenceRate σHigh σLow τ₂ ≤ delayConvergenceRate σHigh σLow τ₁ :=
  halanayRate_antitone_delay hLow (by linarith) hτ₁ hτ

/-- For positive delay coupling `0 < σLow` and `σLow < σHigh`, strictly larger delay `τ₁ < τ₂`
strictly decreases `delayConvergenceRate`. -/
theorem delayConvergenceRate_strictAnti_tauMax {σHigh σLow τ₁ τ₂ : ℝ}
    (hLow : 0 < σLow) (hGap : σLow < σHigh) (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ < τ₂) :
    delayConvergenceRate σHigh σLow τ₂ < delayConvergenceRate σHigh σLow τ₁ := by
  set lam₁ : ℝ := delayConvergenceRate σHigh σLow τ₁
  set lam₂ : ℝ := delayConvergenceRate σHigh σLow τ₂
  have hτ₂ : 0 ≤ τ₂ := hτ₁.trans hτ.le
  have heq₁ := delayConvergenceRate_char_eq (σHigh := σHigh) hLow.le hτ₁
  have heq₂ := delayConvergenceRate_char_eq (σHigh := σHigh) hLow.le hτ₂
  by_contra! hle
  have hmul : lam₁ * τ₁ < lam₂ * τ₂ := lt_of_lt_of_le
    (mul_lt_mul_of_pos_left hτ (delayConvergenceRate_pos hLow.le hτ₁ hGap))
    (mul_le_mul_of_nonneg_right hle hτ₂)
  linarith [mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hmul) hLow]

end ConstantDelayRate

/-! ### Part 4: Non-Degenerate Positive-Delay, Positive-Forcing Witness -/

section Witness

/-- Concrete non-degenerate positive-delay, positive-forcing witness for
`ODE.halanay_forced_const_delay` with `t₀ = 1`, `τMax = 1`, `σHigh = 2` (`a = -2`), `σLow = 1`
(`b = 1`, `σ = 1`), `c = 1`, and `u(t) = 1 + exp(-(t - 1))`. -/
theorem halanay_forced_positive_witness :
    let t₀ : ℝ := 1
    let τMax : ℝ := 1
    let σHigh : ℝ := 2
    let σLow : ℝ := 1
    let c : ℝ := 1
    let u : ℝ → ℝ := fun t ↦ 1 + Real.exp (-(t - 1))
    0 < τMax ∧ 0 < σLow ∧ σLow < σHigh ∧ 0 < c ∧
      (∀ t ≥ t₀ - τMax, 0 ≤ u t) ∧
      ContinuousOn u (Set.Ici (t₀ - τMax)) ∧
      (∀ t ≥ t₀, Real.upperRightDini u t ≤
        ((-σHigh * u t + σLow * sSup (u '' Set.Icc (t - τMax) t) + c : ℝ) : EReal)) ∧
      0 < delayConvergenceRate σHigh σLow τMax ∧
      (∀ t ≥ t₀, u t ≤ sSup (u '' Set.Icc (t₀ - τMax) t₀) *
        Real.exp (-delayConvergenceRate σHigh σLow τMax * (t - t₀)) +
        c / (σHigh - σLow)) := by
  intro t₀ τMax σHigh σLow c u
  have hu_cont_all : Continuous u :=
    continuous_const.add (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg)
  have hu_nonneg : ∀ t ≥ t₀ - τMax, 0 ≤ u t := fun t _ ↦ by
    dsimp [u]; linarith [Real.exp_pos (-(t - 1))]
  have hdini : ∀ t ≥ t₀, Real.upperRightDini u t ≤
      ((-σHigh * u t + σLow * sSup (u '' Set.Icc (t - τMax) t) + c : ℝ) : EReal) := by
    intro t _
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(s - 1)) (-1) t := ((hasDerivAt_id t).sub_const 1).neg
    have hd : HasDerivAt u (-Real.exp (-(t - 1))) t := by
      convert hd1.exp.const_add 1 using 1; ring
    have hle_sup : u t ≤ sSup (u '' Set.Icc (t - τMax) t) :=
      le_csSup (isCompact_Icc.bddAbove_image hu_cont_all.continuousOn)
        ⟨t, right_mem_Icc.mpr (by dsimp [τMax]; linarith), rfl⟩
    rw [Real.upperRightDini_eq_of_hasDerivAt hd, EReal.coe_le_coe_iff]
    dsimp [u, σHigh, σLow, c] at hle_sup ⊢
    linarith
  have hres := halanay_forced_const_delay (u := u) (t₀ := t₀) (τMax := τMax)
    (σHigh := σHigh) (σLow := σLow) (c := c)
    zero_le_one zero_le_one (by norm_num) zero_le_one
    hu_nonneg hu_cont_all.continuousOn hdini
  exact ⟨zero_lt_one, zero_lt_one, by norm_num, zero_lt_one, hu_nonneg,
    hu_cont_all.continuousOn, hdini, hres.1, hres.2⟩

end Witness

end ODE
