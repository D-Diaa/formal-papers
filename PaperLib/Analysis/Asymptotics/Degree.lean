module

public import PaperLib.Analysis.Asymptotics.OmegaNotation
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Asymptotic Degree of Real and Normed-Space Functions

This module defines the asymptotic degree (`asymptoticDegreeOn`, `asymptoticDegree`),
lower asymptotic degree (`lowerAsymptoticDegreeOn`, `lowerAsymptoticDegree`), and exact
asymptotic degree (`HasExactDegreeOn`, `HasExactDegree`) of functions `f : ℝ → E` along
an unbounded subset `X ⊆ ℝ` (filter `Filter.atTop ⊓ Filter.principal X`).

## Main definitions

- `Asymptotics.logNormDivLog`: the logarithmic growth quotient `log ‖f x‖ / log x` in `EReal`,
  with the convention that it equals `⊥` whenever `‖f x‖ = 0`.
- `Asymptotics.asymptoticDegreeOn` / `Asymptotics.asymptoticDegree`: the limit superior
  `limsup (logNormDivLog f) (atTop ⊓ 𝓟 X)` (respectively along `atTop`).
- `Asymptotics.lowerAsymptoticDegreeOn` / `Asymptotics.lowerAsymptoticDegree`: the limit inferior
  `liminf (logNormDivLog f) (atTop ⊓ 𝓟 X)` (respectively along `atTop`).
- `Asymptotics.HasExactDegreeOn` / `Asymptotics.HasExactDegree`: equality of the lower and
  upper asymptotic degrees.

## Main results

- Unboundedness characterization `Asymptotics.neBot_atTop_inf_principal_iff`.
- Congruence, norm invariance, negation invariance, and set monotonicity/antitonicity for
  upper and lower asymptotic degrees.
- Exact degree limit characterization `Asymptotics.hasExactDegreeOn_iff_tendsto`.
- Elementary degrees for `0`, nonzero constants, real powers `x ↦ x ^ a`, `id`, `Real.log`,
  and `Real.exp`.
- Comparison with `IsBigO` and `IsTheta`: `Asymptotics.asymptoticDegreeOn_le_of_isBigO`,
  `Asymptotics.asymptoticDegreeOn_eq_of_isTheta`, scalar and multiplicative scaling,
  subadditivity `Asymptotics.asymptoticDegreeOn_add_le`, submultiplicativity
  `Asymptotics.asymptoticDegreeOn_mul_le`, and inversion `Asymptotics.asymptoticDegreeOn_inv`.
- Infimum and supremum characterizations: `Asymptotics.asymptoticDegreeOn_eq_sInf_isBigO`,
  `Asymptotics.asymptoticDegreeOn_eq_sInf_isLittleO`, and
  `Asymptotics.lowerAsymptoticDegreeOn_eq_sSup_isBigOmega`.

## Implementation notes

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Topology

namespace Asymptotics

section Defs

variable {E : Type*} [Norm E]

/-- The logarithmic growth quotient `log ‖f x‖ / log x` in `EReal`, adopting the convention
`log 0 = -∞` so that the quotient evaluates to `⊥` whenever `‖f x‖ = 0`. -/
noncomputable def logNormDivLog (f : ℝ → E) (x : ℝ) : EReal :=
  if ‖f x‖ = 0 then ⊥ else ((Real.log ‖f x‖ / Real.log x : ℝ) : EReal)

/-- Upper asymptotic degree of `f : ℝ → E` along an unbounded subset `X ⊆ ℝ`, defined as
`limsup (fun x ↦ logNormDivLog f x) (atTop ⊓ 𝓟 X)`. -/
noncomputable def asymptoticDegreeOn (X : Set ℝ) (f : ℝ → E) : EReal :=
  Filter.limsup (logNormDivLog f) (atTop ⊓ 𝓟 X)

/-- Upper asymptotic degree of `f : ℝ → E` as `x → +∞`. -/
noncomputable def asymptoticDegree (f : ℝ → E) : EReal :=
  asymptoticDegreeOn Set.univ f

/-- Lower asymptotic degree of `f : ℝ → E` along an unbounded subset `X ⊆ ℝ`, defined as
`liminf (fun x ↦ logNormDivLog f x) (atTop ⊓ 𝓟 X)`. -/
noncomputable def lowerAsymptoticDegreeOn (X : Set ℝ) (f : ℝ → E) : EReal :=
  Filter.liminf (logNormDivLog f) (atTop ⊓ 𝓟 X)

/-- Lower asymptotic degree of `f : ℝ → E` as `x → +∞`. -/
noncomputable def lowerAsymptoticDegree (f : ℝ → E) : EReal :=
  lowerAsymptoticDegreeOn Set.univ f

/-- `f : ℝ → E` has an exact asymptotic degree on `X ⊆ ℝ` if its lower and upper asymptotic
degrees on `X` coincide. -/
def HasExactDegreeOn (X : Set ℝ) (f : ℝ → E) : Prop :=
  lowerAsymptoticDegreeOn X f = asymptoticDegreeOn X f

/-- `f : ℝ → E` has an exact asymptotic degree as `x → +∞` if its lower and upper asymptotic
degrees coincide on `Set.univ`. -/
def HasExactDegree (f : ℝ → E) : Prop :=
  HasExactDegreeOn Set.univ f

/-- Definitional formula for `logNormDivLog`. -/
theorem logNormDivLog_def (f : ℝ → E) (x : ℝ) :
    logNormDivLog f x = if ‖f x‖ = 0 then ⊥ else ((Real.log ‖f x‖ / Real.log x : ℝ) : EReal) := by
  rfl

/-- Evaluation of `logNormDivLog` at a point where `‖f x‖ = 0`. -/
@[simp]
theorem logNormDivLog_of_norm_eq_zero {f : ℝ → E} {x : ℝ} (h : ‖f x‖ = 0) :
    logNormDivLog f x = ⊥ := by
  rw [logNormDivLog_def]
  exact ite_eq_left_iff.mpr fun hc ↦ absurd h hc

/-- Evaluation of `logNormDivLog` at a point where `‖f x‖ ≠ 0`. -/
@[simp]
theorem logNormDivLog_of_norm_ne_zero {f : ℝ → E} {x : ℝ} (h : ‖f x‖ ≠ 0) :
    logNormDivLog f x = ((Real.log ‖f x‖ / Real.log x : ℝ) : EReal) := by
  rw [logNormDivLog_def]
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h

/-- Definitional formula for `asymptoticDegreeOn`. -/
theorem asymptoticDegreeOn_def (X : Set ℝ) (f : ℝ → E) :
    asymptoticDegreeOn X f = Filter.limsup (logNormDivLog f) (atTop ⊓ 𝓟 X) := by
  rfl

/-- `asymptoticDegree` is `asymptoticDegreeOn Set.univ`. -/
theorem asymptoticDegree_eq_on_univ (f : ℝ → E) :
    asymptoticDegree f = asymptoticDegreeOn Set.univ f := by
  rfl

/-- `asymptoticDegree` as a limit superior along `atTop`. -/
theorem asymptoticDegree_def (f : ℝ → E) :
    asymptoticDegree f = Filter.limsup (logNormDivLog f) atTop := by
  simp [asymptoticDegree_eq_on_univ, asymptoticDegreeOn_def]

/-- Definitional formula for `lowerAsymptoticDegreeOn`. -/
theorem lowerAsymptoticDegreeOn_def (X : Set ℝ) (f : ℝ → E) :
    lowerAsymptoticDegreeOn X f = Filter.liminf (logNormDivLog f) (atTop ⊓ 𝓟 X) := by
  rfl

/-- `lowerAsymptoticDegree` is `lowerAsymptoticDegreeOn Set.univ`. -/
theorem lowerAsymptoticDegree_eq_on_univ (f : ℝ → E) :
    lowerAsymptoticDegree f = lowerAsymptoticDegreeOn Set.univ f := by
  rfl

/-- `lowerAsymptoticDegree` as a limit inferior along `atTop`. -/
theorem lowerAsymptoticDegree_def (f : ℝ → E) :
    lowerAsymptoticDegree f = Filter.liminf (logNormDivLog f) atTop := by
  simp [lowerAsymptoticDegree_eq_on_univ, lowerAsymptoticDegreeOn_def]

/-- Definitional formula for `HasExactDegreeOn`. -/
theorem hasExactDegreeOn_def (X : Set ℝ) (f : ℝ → E) :
    HasExactDegreeOn X f = (lowerAsymptoticDegreeOn X f = asymptoticDegreeOn X f) := by
  rfl

/-- Equivalence characterization for `HasExactDegreeOn`. -/
theorem hasExactDegreeOn_iff (X : Set ℝ) (f : ℝ → E) :
    HasExactDegreeOn X f ↔ lowerAsymptoticDegreeOn X f = asymptoticDegreeOn X f :=
  Iff.of_eq (hasExactDegreeOn_def X f)

/-- Definitional formula for `HasExactDegree`. -/
theorem hasExactDegree_def (f : ℝ → E) :
    HasExactDegree f = HasExactDegreeOn Set.univ f := by
  rfl

/-- Equivalence characterization for `HasExactDegree`. -/
theorem hasExactDegree_iff (f : ℝ → E) :
    HasExactDegree f ↔ lowerAsymptoticDegree f = asymptoticDegree f := by
  rw [hasExactDegree_def, hasExactDegreeOn_iff, lowerAsymptoticDegree_eq_on_univ,
    asymptoticDegree_eq_on_univ]

end Defs

section PrivateHelpers

private lemma eventually_gt_one_on (X : Set ℝ) :
    ∀ᶠ x : ℝ in atTop ⊓ 𝓟 X, 1 < x :=
  (Filter.eventually_gt_atTop (1 : ℝ)).filter_mono inf_le_left

private lemma tendsto_const_div_log_on (X : Set ℝ) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ c / Real.log x) (atTop ⊓ 𝓟 X) (𝓝 0) :=
  (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).mono_left inf_le_left

private lemma tendsto_log_div_id_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

private lemma isLittleO_rpow_rpow_atTop {s t : ℝ} (hst : s < t) :
    (fun x : ℝ ↦ x ^ s) =o[atTop] (fun x : ℝ ↦ x ^ t) := by
  rw [isLittleO_iff_tendsto']
  · refine (tendsto_rpow_neg_atTop (sub_pos.mpr hst)).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_sub hx]
    congr 1
    ring
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx ht0
    exact absurd ht0 (Real.rpow_pos_of_pos hx t).ne'

private lemma limsup_le_of_eventually_le_add_vanishing {X : Set ℝ} {u w : ℝ → EReal} {c : ℝ}
    (hle : ∀ᶠ x in atTop ⊓ 𝓟 X, u x ≤ w x + ((c / Real.log x : ℝ) : EReal)) :
    Filter.limsup u (atTop ⊓ 𝓟 X) ≤ Filter.limsup w (atTop ⊓ 𝓟 X) := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hb
  obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real hr2
  have hrs : r < s := by exact_mod_cast hs1
  have hw : ∀ᶠ x in atTop ⊓ 𝓟 X, w x < (r : EReal) :=
    Filter.eventually_lt_of_limsup_lt hr1
  have hc : ∀ᶠ x in atTop ⊓ 𝓟 X, c / Real.log x < s - r :=
    (tendsto_const_div_log_on X c).eventually (Iio_mem_nhds (sub_pos.mpr hrs))
  have hu : ∀ᶠ x in atTop ⊓ 𝓟 X, u x ≤ (s : EReal) := by
    filter_upwards [hle, hw, hc] with x h1 h2 h3
    calc
      u x ≤ w x + ((c / Real.log x : ℝ) : EReal) := h1
      _ ≤ (r : EReal) + ((s - r : ℝ) : EReal) := add_le_add h2.le (by exact_mod_cast h3.le)
      _ = (s : EReal) := by rw [← EReal.coe_add, add_sub_cancel]
  exact (Filter.limsup_le_of_le (by isBoundedDefault) hu).trans hs2.le

private lemma liminf_le_of_eventually_le_add_vanishing {X : Set ℝ} {u w : ℝ → EReal} {c : ℝ}
    (hle : ∀ᶠ x in atTop ⊓ 𝓟 X, u x ≤ w x + ((c / Real.log x : ℝ) : EReal)) :
    Filter.liminf u (atTop ⊓ 𝓟 X) ≤ Filter.liminf w (atTop ⊓ 𝓟 X) := by
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hb
  obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real hr1
  have hsr : s < r := by exact_mod_cast hs2
  have hu : ∀ᶠ x in atTop ⊓ 𝓟 X, (r : EReal) < u x :=
    Filter.eventually_lt_of_lt_liminf hr2
  have hc : ∀ᶠ x in atTop ⊓ 𝓟 X, c / Real.log x < r - s :=
    (tendsto_const_div_log_on X c).eventually (Iio_mem_nhds (sub_pos.mpr hsr))
  have hw : ∀ᶠ x in atTop ⊓ 𝓟 X, (s : EReal) ≤ w x := by
    filter_upwards [hle, hu, hc] with x h1 h2 h3
    rcases eq_or_ne (w x) ⊥ with hbot | hnbot
    · rw [hbot, EReal.bot_add] at h1
      exact absurd (lt_of_lt_of_le h2 h1) not_lt_bot
    · rcases eq_or_ne (w x) ⊤ with htop | hntop
      · rw [htop]
        exact le_top
      · lift w x to ℝ using ⟨hntop, hnbot⟩ with y
        have hlt : (r : EReal) < ((y + c / Real.log x : ℝ) : EReal) := by
          rw [EReal.coe_add]
          exact lt_of_lt_of_le h2 h1
        have hlt' : r < y + c / Real.log x := by exact_mod_cast hlt
        exact_mod_cast (show s ≤ y by linarith)
  exact hs1.le.trans (Filter.le_liminf_of_le (by isBoundedDefault) hw)

private lemma limsup_max_le {α : Type*} {l : Filter α} (u v : α → EReal) :
    Filter.limsup (fun x ↦ max (u x) (v x)) l ≤ max (Filter.limsup u l) (Filter.limsup v l) := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hb
  have hu : ∀ᶠ x in l, u x < (r : EReal) :=
    Filter.eventually_lt_of_limsup_lt ((le_max_left _ _).trans_lt hr1)
  have hv : ∀ᶠ x in l, v x < (r : EReal) :=
    Filter.eventually_lt_of_limsup_lt ((le_max_right _ _).trans_lt hr1)
  have huv : ∀ᶠ x in l, max (u x) (v x) ≤ (r : EReal) := by
    filter_upwards [hu, hv] with x hux hvx
    exact max_le hux.le hvx.le
  exact (Filter.limsup_le_of_le (by isBoundedDefault) huv).trans hr2.le

private lemma logNormDivLog_le_of_norm_le {E F : Type*} [SeminormedAddGroup E]
    [SeminormedAddGroup F] {f : ℝ → E} {g : ℝ → F} {x : ℝ} (hx : 1 < x)
    (hle : ‖f x‖ ≤ ‖g x‖) : logNormDivLog f x ≤ logNormDivLog g x := by
  by_cases hf0 : ‖f x‖ = 0
  · rw [logNormDivLog_of_norm_eq_zero hf0]
    exact bot_le
  · have hfpos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0)
    have hgpos : 0 < ‖g x‖ := lt_of_lt_of_le hfpos hle
    rw [logNormDivLog_of_norm_ne_zero hf0, logNormDivLog_of_norm_ne_zero hgpos.ne']
    exact_mod_cast div_le_div_of_nonneg_right (Real.log_le_log hfpos hle) (Real.log_pos hx).le

private lemma logNormDivLog_inv_eventuallyEq {E : Type*} [NormedDivisionRing E] {X : Set ℝ}
    {f : ℝ → E} (hf : ∀ᶠ x in atTop ⊓ 𝓟 X, f x ≠ 0) :
    logNormDivLog (fun x ↦ (f x)⁻¹) =ᶠ[atTop ⊓ 𝓟 X] -(logNormDivLog f) := by
  filter_upwards [hf] with x hx
  have hfx : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hinv : ‖(f x)⁻¹‖ ≠ 0 := norm_ne_zero_iff.mpr (inv_ne_zero hx)
  rw [Pi.neg_apply, logNormDivLog_of_norm_ne_zero (f := fun x ↦ (f x)⁻¹) hinv,
    logNormDivLog_of_norm_ne_zero hfx, norm_inv, Real.log_inv, neg_div, EReal.coe_neg]

private lemma neBot_atTop_inf_principal_univ :
    (atTop ⊓ 𝓟 (Set.univ : Set ℝ)).NeBot := by
  rw [principal_univ, inf_top_eq]
  infer_instance

end PrivateHelpers

section Basic

variable {E F : Type*} {X Y : Set ℝ}

/-- The filter `atTop ⊓ 𝓟 X` is `NeBot` if and only if `X` is unbounded above in `ℝ`. -/
theorem neBot_atTop_inf_principal_iff :
    (atTop ⊓ 𝓟 X).NeBot ↔ ∀ M : ℝ, ∃ x ∈ X, M ≤ x := by
  rw [← Filter.frequently_mem_iff_neBot, Filter.frequently_atTop]
  constructor
  · intro h M
    obtain ⟨x, hxM, hxX⟩ := h M
    exact ⟨x, hxX, hxM⟩
  · intro h M
    obtain ⟨x, hxX, hxM⟩ := h M
    exact ⟨x, hxM, hxX⟩

/-- Upper asymptotic degree depends only on the eventual norm of `f` along `atTop ⊓ 𝓟 X`. -/
theorem asymptoticDegreeOn_congr_norm [Norm E] [Norm F] {f : ℝ → E} {g : ℝ → F}
    (h : (fun x ↦ ‖f x‖) =ᶠ[atTop ⊓ 𝓟 X] (fun x ↦ ‖g x‖)) :
    asymptoticDegreeOn X f = asymptoticDegreeOn X g := by
  rw [asymptoticDegreeOn_def, asymptoticDegreeOn_def]
  refine Filter.limsup_congr (h.mono fun x hx ↦ ?_)
  simp only [logNormDivLog_def, hx]

/-- Lower asymptotic degree depends only on the eventual norm of `f` along `atTop ⊓ 𝓟 X`. -/
theorem lowerAsymptoticDegreeOn_congr_norm [Norm E] [Norm F] {f : ℝ → E} {g : ℝ → F}
    (h : (fun x ↦ ‖f x‖) =ᶠ[atTop ⊓ 𝓟 X] (fun x ↦ ‖g x‖)) :
    lowerAsymptoticDegreeOn X f = lowerAsymptoticDegreeOn X g := by
  rw [lowerAsymptoticDegreeOn_def, lowerAsymptoticDegreeOn_def]
  refine Filter.liminf_congr (h.mono fun x hx ↦ ?_)
  simp only [logNormDivLog_def, hx]

/-- Upper asymptotic degree is invariant under eventual equality along `atTop ⊓ 𝓟 X`. -/
theorem asymptoticDegreeOn_congr [Norm E] {f g : ℝ → E} (h : f =ᶠ[atTop ⊓ 𝓟 X] g) :
    asymptoticDegreeOn X f = asymptoticDegreeOn X g :=
  asymptoticDegreeOn_congr_norm (h.mono fun _ hx ↦ congrArg norm hx)

/-- Lower asymptotic degree is invariant under eventual equality along `atTop ⊓ 𝓟 X`. -/
theorem lowerAsymptoticDegreeOn_congr [Norm E] {f g : ℝ → E} (h : f =ᶠ[atTop ⊓ 𝓟 X] g) :
    lowerAsymptoticDegreeOn X f = lowerAsymptoticDegreeOn X g :=
  lowerAsymptoticDegreeOn_congr_norm (h.mono fun _ hx ↦ congrArg norm hx)

/-- Replacing `f` by `fun x ↦ ‖f x‖` preserves `asymptoticDegreeOn`. -/
@[simp]
theorem asymptoticDegreeOn_norm [SeminormedAddGroup E] (X : Set ℝ) (f : ℝ → E) :
    asymptoticDegreeOn X (fun x ↦ ‖f x‖) = asymptoticDegreeOn X f :=
  asymptoticDegreeOn_congr_norm
    (Eventually.of_forall fun x ↦ Real.norm_of_nonneg (norm_nonneg (f x)))

/-- Replacing `f` by `fun x ↦ ‖f x‖` preserves `lowerAsymptoticDegreeOn`. -/
@[simp]
theorem lowerAsymptoticDegreeOn_norm [SeminormedAddGroup E] (X : Set ℝ) (f : ℝ → E) :
    lowerAsymptoticDegreeOn X (fun x ↦ ‖f x‖) = lowerAsymptoticDegreeOn X f :=
  lowerAsymptoticDegreeOn_congr_norm
    (Eventually.of_forall fun x ↦ Real.norm_of_nonneg (norm_nonneg (f x)))

/-- Negating `f` preserves `asymptoticDegreeOn`. -/
@[simp]
theorem asymptoticDegreeOn_neg [SeminormedAddGroup E] (X : Set ℝ) (f : ℝ → E) :
    asymptoticDegreeOn X (-f) = asymptoticDegreeOn X f :=
  asymptoticDegreeOn_congr_norm (Eventually.of_forall fun x ↦ norm_neg (f x))

/-- Negating `f` preserves `lowerAsymptoticDegreeOn`. -/
@[simp]
theorem lowerAsymptoticDegreeOn_neg [SeminormedAddGroup E] (X : Set ℝ) (f : ℝ → E) :
    lowerAsymptoticDegreeOn X (-f) = lowerAsymptoticDegreeOn X f :=
  lowerAsymptoticDegreeOn_congr_norm (Eventually.of_forall fun x ↦ norm_neg (f x))

/-- Upper asymptotic degree is monotone with respect to set inclusion `X ⊆ Y`. -/
theorem asymptoticDegreeOn_mono_set [Norm E] (hXY : X ⊆ Y) (f : ℝ → E) :
    asymptoticDegreeOn X f ≤ asymptoticDegreeOn Y f := by
  rw [asymptoticDegreeOn_def, asymptoticDegreeOn_def]
  exact Filter.limsup_le_limsup_of_le (inf_le_inf_left atTop (principal_mono.mpr hXY))
    (by isBoundedDefault) (by isBoundedDefault)

/-- Lower asymptotic degree is antitone with respect to set inclusion `X ⊆ Y`. -/
theorem lowerAsymptoticDegreeOn_anti_set [Norm E] (hXY : X ⊆ Y) (f : ℝ → E) :
    lowerAsymptoticDegreeOn Y f ≤ lowerAsymptoticDegreeOn X f := by
  rw [lowerAsymptoticDegreeOn_def, lowerAsymptoticDegreeOn_def]
  exact Filter.liminf_le_liminf_of_le (inf_le_inf_left atTop (principal_mono.mpr hXY))
    (by isBoundedDefault) (by isBoundedDefault)

/-- Along an unbounded set `X`, the lower asymptotic degree does not exceed the upper
asymptotic degree. -/
theorem lowerAsymptoticDegreeOn_le [Norm E] (X : Set ℝ) [(atTop ⊓ 𝓟 X).NeBot] (f : ℝ → E) :
    lowerAsymptoticDegreeOn X f ≤ asymptoticDegreeOn X f := by
  rw [lowerAsymptoticDegreeOn_def, asymptoticDegreeOn_def]
  exact Filter.liminf_le_limsup

/-- Along an unbounded set `X`, `f` has an exact asymptotic degree if and only if
`logNormDivLog f` converges to some limit in `EReal` along `atTop ⊓ 𝓟 X`. -/
theorem hasExactDegreeOn_iff_tendsto [Norm E] (X : Set ℝ) [(atTop ⊓ 𝓟 X).NeBot] (f : ℝ → E) :
    HasExactDegreeOn X f ↔ ∃ d : EReal, Tendsto (logNormDivLog f) (atTop ⊓ 𝓟 X) (𝓝 d) := by
  constructor
  · intro h
    rw [hasExactDegreeOn_iff, lowerAsymptoticDegreeOn_def, asymptoticDegreeOn_def] at h
    exact ⟨asymptoticDegreeOn X f,
      tendsto_of_le_liminf_of_limsup_le (by rw [asymptoticDegreeOn_def]; exact h.ge)
        (by rw [asymptoticDegreeOn_def])⟩
  · rintro ⟨d, hd⟩
    rw [hasExactDegreeOn_iff, lowerAsymptoticDegreeOn_def, asymptoticDegreeOn_def,
      hd.liminf_eq, hd.limsup_eq]

/-- If `logNormDivLog f` converges to `d` along `atTop ⊓ 𝓟 X` (with `X` unbounded above),
then `f` has exact asymptotic degree `d` on `X`. -/
theorem hasExactDegreeOn_of_tendsto [Norm E] (X : Set ℝ) [(atTop ⊓ 𝓟 X).NeBot]
    {f : ℝ → E} {d : EReal} (hd : Tendsto (logNormDivLog f) (atTop ⊓ 𝓟 X) (𝓝 d)) :
    HasExactDegreeOn X f ∧ asymptoticDegreeOn X f = d :=
  ⟨(hasExactDegreeOn_iff_tendsto X f).mpr ⟨d, hd⟩,
    by rw [asymptoticDegreeOn_def]; exact hd.limsup_eq⟩

end Basic

section Elementary

variable {E : Type*}

/-- The zero function has upper asymptotic degree `⊥`. -/
@[simp]
theorem asymptoticDegreeOn_zero [SeminormedAddGroup E] (X : Set ℝ) :
    asymptoticDegreeOn X (0 : ℝ → E) = ⊥ := by
  rw [asymptoticDegreeOn_def]
  have h : logNormDivLog (0 : ℝ → E) = fun _ ↦ (⊥ : EReal) := by
    ext x
    exact logNormDivLog_of_norm_eq_zero norm_zero
  rw [h]
  exact le_antisymm
    (Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ ↦ le_rfl)) bot_le

/-- Along an unbounded set `X`, the zero function has lower asymptotic degree `⊥`. -/
@[simp]
theorem lowerAsymptoticDegreeOn_zero [SeminormedAddGroup E] (X : Set ℝ) [(atTop ⊓ 𝓟 X).NeBot] :
    lowerAsymptoticDegreeOn X (0 : ℝ → E) = ⊥ := by
  rw [lowerAsymptoticDegreeOn_def]
  have h : logNormDivLog (0 : ℝ → E) = fun _ ↦ (⊥ : EReal) := by
    ext x
    exact logNormDivLog_of_norm_eq_zero norm_zero
  rw [h]
  exact Filter.liminf_const (⊥ : EReal)

/-- Along any set `X`, `logNormDivLog` of a nonzero constant converges to `0`. -/
theorem tendsto_logNormDivLog_const_of_ne_zero [NormedAddGroup E] (X : Set ℝ)
    {c : E} (hc : c ≠ 0) :
    Tendsto (logNormDivLog (fun _ : ℝ ↦ c)) (atTop ⊓ 𝓟 X) (𝓝 0) := by
  have hnorm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hfun : logNormDivLog (fun _ : ℝ ↦ c) =
      fun x ↦ ((Real.log ‖c‖ / Real.log x : ℝ) : EReal) := by
    ext x
    exact logNormDivLog_of_norm_ne_zero hnorm
  rw [hfun]
  exact (continuous_coe_real_ereal.tendsto 0).comp (tendsto_const_div_log_on X (Real.log ‖c‖))

/-- Along an unbounded set `X`, a nonzero constant function has upper asymptotic degree `0`. -/
theorem asymptoticDegreeOn_const_of_ne_zero [NormedAddGroup E] (X : Set ℝ) [(atTop ⊓ 𝓟 X).NeBot]
    {c : E} (hc : c ≠ 0) :
    asymptoticDegreeOn X (fun _ : ℝ ↦ c) = 0 := by
  rw [asymptoticDegreeOn_def]
  exact (tendsto_logNormDivLog_const_of_ne_zero X hc).limsup_eq

/-- Along an unbounded set `X`, a nonzero constant function has lower asymptotic degree `0`. -/
theorem lowerAsymptoticDegreeOn_const_of_ne_zero [NormedAddGroup E] (X : Set ℝ)
    [(atTop ⊓ 𝓟 X).NeBot] {c : E} (hc : c ≠ 0) :
    lowerAsymptoticDegreeOn X (fun _ : ℝ ↦ c) = 0 := by
  rw [lowerAsymptoticDegreeOn_def]
  exact (tendsto_logNormDivLog_const_of_ne_zero X hc).liminf_eq

/-- Along any set `X`, `logNormDivLog (fun x ↦ x ^ a)` converges to `(a : EReal)`. -/
theorem tendsto_logNormDivLog_rpow (X : Set ℝ) (a : ℝ) :
    Tendsto (logNormDivLog (fun x : ℝ ↦ x ^ a)) (atTop ⊓ 𝓟 X) (𝓝 (a : EReal)) := by
  have hev : logNormDivLog (fun x : ℝ ↦ x ^ a) =ᶠ[atTop ⊓ 𝓟 X] fun _ ↦ (a : EReal) := by
    filter_upwards [eventually_gt_one_on X] with x hx
    have hxpos : 0 < x := zero_lt_one.trans hx
    have hrpow : 0 < x ^ a := Real.rpow_pos_of_pos hxpos a
    have hnorm : ‖x ^ a‖ = x ^ a := Real.norm_of_nonneg hrpow.le
    have hlogne : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    rw [logNormDivLog_of_norm_ne_zero (f := fun x : ℝ ↦ x ^ a) (by rw [hnorm]; exact hrpow.ne'),
      hnorm, Real.log_rpow hxpos, mul_div_cancel_right₀ a hlogne]
  exact tendsto_const_nhds.congr' hev.symm

/-- Along an unbounded set `X`, the real power `x ↦ x ^ a` has upper asymptotic degree `a`. -/
theorem asymptoticDegreeOn_rpow (X : Set ℝ) [(atTop ⊓ 𝓟 X).NeBot] (a : ℝ) :
    asymptoticDegreeOn X (fun x : ℝ ↦ x ^ a) = (a : EReal) := by
  rw [asymptoticDegreeOn_def]
  exact (tendsto_logNormDivLog_rpow X a).limsup_eq

/-- Along an unbounded set `X`, the real power `x ↦ x ^ a` has lower asymptotic degree `a`. -/
theorem lowerAsymptoticDegreeOn_rpow (X : Set ℝ) [(atTop ⊓ 𝓟 X).NeBot] (a : ℝ) :
    lowerAsymptoticDegreeOn X (fun x : ℝ ↦ x ^ a) = (a : EReal) := by
  rw [lowerAsymptoticDegreeOn_def]
  exact (tendsto_logNormDivLog_rpow X a).liminf_eq

/-- Along an unbounded set `X`, the real power `x ↦ x ^ a` has exact asymptotic degree. -/
theorem hasExactDegreeOn_rpow (X : Set ℝ) [(atTop ⊓ 𝓟 X).NeBot] (a : ℝ) :
    HasExactDegreeOn X (fun x : ℝ ↦ x ^ a) :=
  (hasExactDegreeOn_of_tendsto X (tendsto_logNormDivLog_rpow X a)).1

/-- Along an unbounded set `X`, the identity function `id : ℝ → ℝ` has upper asymptotic
degree `1`. -/
theorem asymptoticDegreeOn_id (X : Set ℝ) [(atTop ⊓ 𝓟 X).NeBot] :
    asymptoticDegreeOn X (id : ℝ → ℝ) = 1 := by
  have hev : (id : ℝ → ℝ) =ᶠ[atTop ⊓ 𝓟 X] fun x : ℝ ↦ x ^ (1 : ℝ) := by
    filter_upwards [eventually_gt_one_on X] with x _
    simp
  rw [asymptoticDegreeOn_congr hev, asymptoticDegreeOn_rpow X]
  rfl

/-- Along an unbounded set `X`, the identity function `id : ℝ → ℝ` has lower asymptotic
degree `1`. -/
theorem lowerAsymptoticDegreeOn_id (X : Set ℝ) [(atTop ⊓ 𝓟 X).NeBot] :
    lowerAsymptoticDegreeOn X (id : ℝ → ℝ) = 1 := by
  have hev : (id : ℝ → ℝ) =ᶠ[atTop ⊓ 𝓟 X] fun x : ℝ ↦ x ^ (1 : ℝ) := by
    filter_upwards [eventually_gt_one_on X] with x _
    simp
  rw [lowerAsymptoticDegreeOn_congr hev, lowerAsymptoticDegreeOn_rpow X]
  rfl

/-- Along any set `X`, `logNormDivLog Real.log` converges to `0`. -/
theorem tendsto_logNormDivLog_log (X : Set ℝ) :
    Tendsto (logNormDivLog Real.log) (atTop ⊓ 𝓟 X) (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) (atTop ⊓ 𝓟 X) (𝓝 0) :=
    (tendsto_log_div_id_atTop.comp Real.tendsto_log_atTop).mono_left inf_le_left
  have hev : logNormDivLog Real.log =ᶠ[atTop ⊓ 𝓟 X]
      fun x ↦ ((Real.log (Real.log x) / Real.log x : ℝ) : EReal) := by
    filter_upwards [(Filter.eventually_gt_atTop (Real.exp 1)).filter_mono inf_le_left] with x hx
    have hloggt : 1 < Real.log x := by
      calc
        1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log x := Real.log_lt_log (Real.exp_pos 1) hx
    have hlogpos : 0 < Real.log x := zero_lt_one.trans hloggt
    have hnorm : ‖Real.log x‖ = Real.log x := Real.norm_of_nonneg hlogpos.le
    rw [logNormDivLog_of_norm_ne_zero (by rw [hnorm]; exact hlogpos.ne'), hnorm]
  exact ((continuous_coe_real_ereal.tendsto 0).comp hlim).congr' hev.symm

/-- Along an unbounded set `X`, `Real.log` has upper asymptotic degree `0`. -/
theorem asymptoticDegreeOn_log (X : Set ℝ) [(atTop ⊓ 𝓟 X).NeBot] :
    asymptoticDegreeOn X Real.log = 0 := by
  rw [asymptoticDegreeOn_def]
  exact (tendsto_logNormDivLog_log X).limsup_eq

/-- Along an unbounded set `X`, `Real.log` has lower asymptotic degree `0`. -/
theorem lowerAsymptoticDegreeOn_log (X : Set ℝ) [(atTop ⊓ 𝓟 X).NeBot] :
    lowerAsymptoticDegreeOn X Real.log = 0 := by
  rw [lowerAsymptoticDegreeOn_def]
  exact (tendsto_logNormDivLog_log X).liminf_eq

/-- Along any set `X`, `logNormDivLog Real.exp` tends to `⊤`. -/
theorem tendsto_logNormDivLog_exp (X : Set ℝ) :
    Tendsto (logNormDivLog Real.exp) (atTop ⊓ 𝓟 X) (𝓝 ⊤) := by
  have hlim_real : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_log_div_id_atTop ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.log_pos hx) (zero_lt_one.trans hx)
    exact (tendsto_inv_nhdsGT_zero.comp h1).congr fun x ↦ inv_div (Real.log x) x
  have hlim_ereal : Tendsto (fun x : ℝ ↦ ((x / Real.log x : ℝ) : EReal))
      (atTop ⊓ 𝓟 X) (𝓝 ⊤) :=
    (EReal.tendsto_coe_atTop.comp hlim_real).mono_left inf_le_left
  have hev : logNormDivLog Real.exp =ᶠ[atTop ⊓ 𝓟 X]
      fun x ↦ ((x / Real.log x : ℝ) : EReal) := by
    filter_upwards [eventually_gt_one_on X] with x _
    have hexp : 0 < Real.exp x := Real.exp_pos x
    have hnorm : ‖Real.exp x‖ = Real.exp x := Real.norm_of_nonneg hexp.le
    rw [logNormDivLog_of_norm_ne_zero (by rw [hnorm]; exact hexp.ne'), hnorm, Real.log_exp]
  exact hlim_ereal.congr' hev.symm

/-- Along an unbounded set `X`, `Real.exp` has upper asymptotic degree `⊤`. -/
theorem asymptoticDegreeOn_exp (X : Set ℝ) [(atTop ⊓ 𝓟 X).NeBot] :
    asymptoticDegreeOn X Real.exp = ⊤ := by
  rw [asymptoticDegreeOn_def]
  exact (tendsto_logNormDivLog_exp X).limsup_eq

/-- Along an unbounded set `X`, `Real.exp` has lower asymptotic degree `⊤`. -/
theorem lowerAsymptoticDegreeOn_exp (X : Set ℝ) [(atTop ⊓ 𝓟 X).NeBot] :
    lowerAsymptoticDegreeOn X Real.exp = ⊤ := by
  rw [lowerAsymptoticDegreeOn_def]
  exact (tendsto_logNormDivLog_exp X).liminf_eq

end Elementary

section AlgebraAndComparison

variable {E F : Type*} {X : Set ℝ}

private lemma eventually_logNormDivLog_le_of_isBigO [SeminormedAddGroup E] [SeminormedAddGroup F]
    {f : ℝ → E} {g : ℝ → F} (h : f =O[atTop ⊓ 𝓟 X] g) :
    ∃ C : ℝ, ∀ᶠ x in atTop ⊓ 𝓟 X,
      logNormDivLog f x ≤ logNormDivLog g x + ((Real.log C / Real.log x : ℝ) : EReal) := by
  obtain ⟨C, hC, hfg⟩ := isBigO_iff'.mp h
  refine ⟨C, ?_⟩
  filter_upwards [eventually_gt_one_on X, hfg] with x hx hle
  by_cases hfx : ‖f x‖ = 0
  · rw [logNormDivLog_of_norm_eq_zero hfx]
    exact bot_le
  · have hfxpos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx)
    have hgxpos : 0 < ‖g x‖ := by
      by_contra hng
      push Not at hng
      have hgz : ‖g x‖ = 0 := le_antisymm hng (norm_nonneg _)
      rw [hgz, mul_zero] at hle
      linarith
    have hlogx : 0 < Real.log x := Real.log_pos hx
    rw [logNormDivLog_of_norm_ne_zero hfx, logNormDivLog_of_norm_ne_zero hgxpos.ne',
      ← EReal.coe_add]
    have hlog_le : Real.log ‖f x‖ ≤ Real.log ‖g x‖ + Real.log C := by
      calc
        Real.log ‖f x‖ ≤ Real.log (C * ‖g x‖) := Real.log_le_log hfxpos hle
        _ = Real.log C + Real.log ‖g x‖ := Real.log_mul hC.ne' hgxpos.ne'
        _ = Real.log ‖g x‖ + Real.log C := add_comm _ _
    have hdiv : Real.log ‖f x‖ / Real.log x ≤
        Real.log ‖g x‖ / Real.log x + Real.log C / Real.log x := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hlog_le hlogx.le
    exact_mod_cast hdiv

/-- `f =O[atTop ⊓ 𝓟 X] g` implies `asymptoticDegreeOn X f ≤ asymptoticDegreeOn X g`. -/
theorem asymptoticDegreeOn_le_of_isBigO [SeminormedAddGroup E] [SeminormedAddGroup F]
    {f : ℝ → E} {g : ℝ → F} (h : f =O[atTop ⊓ 𝓟 X] g) :
    asymptoticDegreeOn X f ≤ asymptoticDegreeOn X g := by
  rw [asymptoticDegreeOn_def, asymptoticDegreeOn_def]
  obtain ⟨_, hle⟩ := eventually_logNormDivLog_le_of_isBigO h
  exact limsup_le_of_eventually_le_add_vanishing hle

/-- `f =O[atTop ⊓ 𝓟 X] g` implies `lowerAsymptoticDegreeOn X f ≤ lowerAsymptoticDegreeOn X g`. -/
theorem lowerAsymptoticDegreeOn_le_of_isBigO [SeminormedAddGroup E] [SeminormedAddGroup F]
    {f : ℝ → E} {g : ℝ → F} (h : f =O[atTop ⊓ 𝓟 X] g) :
    lowerAsymptoticDegreeOn X f ≤ lowerAsymptoticDegreeOn X g := by
  rw [lowerAsymptoticDegreeOn_def, lowerAsymptoticDegreeOn_def]
  obtain ⟨_, hle⟩ := eventually_logNormDivLog_le_of_isBigO h
  exact liminf_le_of_eventually_le_add_vanishing hle

/-- `f =Θ[atTop ⊓ 𝓟 X] g` implies `asymptoticDegreeOn X f = asymptoticDegreeOn X g`. -/
theorem asymptoticDegreeOn_eq_of_isTheta [SeminormedAddGroup E] [SeminormedAddGroup F]
    {f : ℝ → E} {g : ℝ → F} (h : f =Θ[atTop ⊓ 𝓟 X] g) :
    asymptoticDegreeOn X f = asymptoticDegreeOn X g :=
  le_antisymm (asymptoticDegreeOn_le_of_isBigO h.isBigO)
    (asymptoticDegreeOn_le_of_isBigO h.symm.isBigO)

/-- `f =Θ[atTop ⊓ 𝓟 X] g` implies `lowerAsymptoticDegreeOn X f = lowerAsymptoticDegreeOn X g`. -/
theorem lowerAsymptoticDegreeOn_eq_of_isTheta [SeminormedAddGroup E] [SeminormedAddGroup F]
    {f : ℝ → E} {g : ℝ → F} (h : f =Θ[atTop ⊓ 𝓟 X] g) :
    lowerAsymptoticDegreeOn X f = lowerAsymptoticDegreeOn X g :=
  le_antisymm (lowerAsymptoticDegreeOn_le_of_isBigO h.isBigO)
    (lowerAsymptoticDegreeOn_le_of_isBigO h.symm.isBigO)

/-- Scaling by a nonzero real constant preserves `asymptoticDegreeOn`. -/
theorem asymptoticDegreeOn_const_smul [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (X : Set ℝ) (f : ℝ → E) :
    asymptoticDegreeOn X (fun x ↦ c • f x) = asymptoticDegreeOn X f := by
  refine asymptoticDegreeOn_eq_of_isTheta ⟨?_, ?_⟩
  · refine IsBigO.of_bound ‖c‖ (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul]
  · refine IsBigO.of_bound ‖c‖⁻¹ (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hc)]

/-- Scaling by a nonzero real constant preserves `lowerAsymptoticDegreeOn`. -/
theorem lowerAsymptoticDegreeOn_const_smul [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (X : Set ℝ) (f : ℝ → E) :
    lowerAsymptoticDegreeOn X (fun x ↦ c • f x) = lowerAsymptoticDegreeOn X f := by
  refine lowerAsymptoticDegreeOn_eq_of_isTheta ⟨?_, ?_⟩
  · refine IsBigO.of_bound ‖c‖ (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul]
  · refine IsBigO.of_bound ‖c‖⁻¹ (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hc)]

/-- Multiplying a real function by a nonzero constant preserves `asymptoticDegreeOn`. -/
theorem asymptoticDegreeOn_const_mul {c : ℝ} (hc : c ≠ 0) (X : Set ℝ) (f : ℝ → ℝ) :
    asymptoticDegreeOn X (fun x ↦ c * f x) = asymptoticDegreeOn X f :=
  asymptoticDegreeOn_const_smul hc X f

/-- Multiplying a real function by a nonzero constant preserves `lowerAsymptoticDegreeOn`. -/
theorem lowerAsymptoticDegreeOn_const_mul {c : ℝ} (hc : c ≠ 0) (X : Set ℝ) (f : ℝ → ℝ) :
    lowerAsymptoticDegreeOn X (fun x ↦ c * f x) = lowerAsymptoticDegreeOn X f :=
  lowerAsymptoticDegreeOn_const_smul hc X f

/-- The upper asymptotic degree of a sum is at most the maximum of the upper asymptotic degrees. -/
theorem asymptoticDegreeOn_add_le [SeminormedAddGroup E] (X : Set ℝ) (f g : ℝ → E) :
    asymptoticDegreeOn X (f + g) ≤ max (asymptoticDegreeOn X f) (asymptoticDegreeOn X g) := by
  have hbigO : (f + g) =O[atTop ⊓ 𝓟 X] (fun x ↦ max ‖f x‖ ‖g x‖) := by
    refine IsBigO.of_bound 2 (Eventually.of_forall fun x ↦ ?_)
    have hm : 0 ≤ max ‖f x‖ ‖g x‖ := le_max_of_le_left (norm_nonneg (f x))
    rw [Real.norm_of_nonneg hm]
    calc
      ‖(f + g) x‖ = ‖f x + g x‖ := rfl
      _ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
      _ ≤ max ‖f x‖ ‖g x‖ + max ‖f x‖ ‖g x‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖f x‖ ‖g x‖ := (two_mul _).symm
  have hev : logNormDivLog (fun x ↦ max ‖f x‖ ‖g x‖) =ᶠ[atTop ⊓ 𝓟 X]
      fun x ↦ max (logNormDivLog f x) (logNormDivLog g x) := by
    filter_upwards [eventually_gt_one_on X] with x hx
    rcases le_total ‖f x‖ ‖g x‖ with hle | hle
    · have hmax : max ‖f x‖ ‖g x‖ = ‖g x‖ := max_eq_right hle
      have hlog : logNormDivLog (fun x ↦ max ‖f x‖ ‖g x‖) x = logNormDivLog g x := by
        simp only [logNormDivLog_def, hmax, Real.norm_of_nonneg (norm_nonneg (g x))]
      rw [hlog, max_eq_right (logNormDivLog_le_of_norm_le hx hle)]
    · have hmax : max ‖f x‖ ‖g x‖ = ‖f x‖ := max_eq_left hle
      have hlog : logNormDivLog (fun x ↦ max ‖f x‖ ‖g x‖) x = logNormDivLog f x := by
        simp only [logNormDivLog_def, hmax, Real.norm_of_nonneg (norm_nonneg (f x))]
      rw [hlog, max_eq_left (logNormDivLog_le_of_norm_le hx hle)]
  calc
    asymptoticDegreeOn X (f + g)
      ≤ asymptoticDegreeOn X (fun x ↦ max ‖f x‖ ‖g x‖) := asymptoticDegreeOn_le_of_isBigO hbigO
    _ = Filter.limsup (fun x ↦ max (logNormDivLog f x) (logNormDivLog g x)) (atTop ⊓ 𝓟 X) := by
        rw [asymptoticDegreeOn_def]
        exact Filter.limsup_congr hev
    _ ≤ max (asymptoticDegreeOn X f) (asymptoticDegreeOn X g) := by
        rw [asymptoticDegreeOn_def, asymptoticDegreeOn_def]
        exact limsup_max_le (logNormDivLog f) (logNormDivLog g)

/-- Submultiplicativity of the upper asymptotic degree in a seminormed ring, excluding the
indeterminate `⊤ + ⊥` pairs in `EReal`. -/
theorem asymptoticDegreeOn_mul_le [SeminormedRing E] (X : Set ℝ) (f g : ℝ → E)
    (h₁ : asymptoticDegreeOn X f ≠ ⊤ ∨ asymptoticDegreeOn X g ≠ ⊥)
    (h₂ : asymptoticDegreeOn X f ≠ ⊥ ∨ asymptoticDegreeOn X g ≠ ⊤) :
    asymptoticDegreeOn X (f * g) ≤ asymptoticDegreeOn X f + asymptoticDegreeOn X g := by
  by_cases hf_top : asymptoticDegreeOn X f = ⊤
  · have hg_nbot : asymptoticDegreeOn X g ≠ ⊥ := h₁.resolve_left (not_not.mpr hf_top)
    rw [hf_top, EReal.top_add_of_ne_bot hg_nbot]
    exact le_top
  by_cases hg_top : asymptoticDegreeOn X g = ⊤
  · have hf_nbot : asymptoticDegreeOn X f ≠ ⊥ := h₂.resolve_right (not_not.mpr hg_top)
    rw [hg_top, EReal.add_top_of_ne_bot hf_nbot]
    exact le_top
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hb
  have hpair : ∃ a₁ a₂ : ℝ, asymptoticDegreeOn X f < (a₁ : EReal) ∧
      asymptoticDegreeOn X g < (a₂ : EReal) ∧ a₁ + a₂ = r := by
    by_cases hf_bot : asymptoticDegreeOn X f = ⊥
    · have hg_lt : asymptoticDegreeOn X g < ⊤ := lt_top_iff_ne_top.mpr hg_top
      obtain ⟨a₂, ha₂, _⟩ := EReal.exists_between_coe_real hg_lt
      exact ⟨r - a₂, a₂, by rw [hf_bot]; exact EReal.bot_lt_coe _, ha₂, sub_add_cancel r a₂⟩
    by_cases hg_bot : asymptoticDegreeOn X g = ⊥
    · have hf_lt : asymptoticDegreeOn X f < ⊤ := lt_top_iff_ne_top.mpr hf_top
      obtain ⟨a₁, ha₁, _⟩ := EReal.exists_between_coe_real hf_lt
      exact ⟨a₁, r - a₁, ha₁, by rw [hg_bot]; exact EReal.bot_lt_coe _, add_sub_cancel a₁ r⟩
    lift asymptoticDegreeOn X f to ℝ using ⟨hf_top, hf_bot⟩ with d₁
    lift asymptoticDegreeOn X g to ℝ using ⟨hg_top, hg_bot⟩ with d₂
    have hsum : d₁ + d₂ < r := by
      rw [← EReal.coe_add] at hr1
      exact_mod_cast hr1
    refine ⟨d₁ + (r - (d₁ + d₂)) / 2, d₂ + (r - (d₁ + d₂)) / 2, ?_, ?_, by ring⟩
    · exact_mod_cast (show d₁ < d₁ + (r - (d₁ + d₂)) / 2 by linarith)
    · exact_mod_cast (show d₂ < d₂ + (r - (d₁ + d₂)) / 2 by linarith)
  obtain ⟨a₁, a₂, ha₁, ha₂, hsum⟩ := hpair
  rw [asymptoticDegreeOn_def] at ha₁ ha₂
  have hf_ev : ∀ᶠ x in atTop ⊓ 𝓟 X, logNormDivLog f x < (a₁ : EReal) :=
    Filter.eventually_lt_of_limsup_lt ha₁
  have hg_ev : ∀ᶠ x in atTop ⊓ 𝓟 X, logNormDivLog g x < (a₂ : EReal) :=
    Filter.eventually_lt_of_limsup_lt ha₂
  have hfg_ev : ∀ᶠ x in atTop ⊓ 𝓟 X, logNormDivLog (f * g) x ≤ (r : EReal) := by
    filter_upwards [eventually_gt_one_on X, hf_ev, hg_ev] with x hx hfx hgx
    by_cases h0 : ‖(f * g) x‖ = 0
    · rw [logNormDivLog_of_norm_eq_zero h0]
      exact bot_le
    · have hfg_pos : 0 < ‖f x * g x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hmul_le : ‖f x * g x‖ ≤ ‖f x‖ * ‖g x‖ := norm_mul_le (f x) (g x)
      have hprod_pos : 0 < ‖f x‖ * ‖g x‖ := lt_of_lt_of_le hfg_pos hmul_le
      have hf_pos : 0 < ‖f x‖ := by
        by_contra hnf
        push Not at hnf
        have hfz : ‖f x‖ = 0 := le_antisymm hnf (norm_nonneg _)
        rw [hfz, zero_mul] at hprod_pos
        exact lt_irrefl 0 hprod_pos
      have hg_pos : 0 < ‖g x‖ := by
        by_contra hng
        push Not at hng
        have hgz : ‖g x‖ = 0 := le_antisymm hng (norm_nonneg _)
        rw [hgz, mul_zero] at hprod_pos
        exact lt_irrefl 0 hprod_pos
      have hlogx : 0 < Real.log x := Real.log_pos hx
      rw [logNormDivLog_of_norm_ne_zero hf_pos.ne'] at hfx
      rw [logNormDivLog_of_norm_ne_zero hg_pos.ne'] at hgx
      have hfx' : Real.log ‖f x‖ / Real.log x < a₁ := by exact_mod_cast hfx
      have hgx' : Real.log ‖g x‖ / Real.log x < a₂ := by exact_mod_cast hgx
      rw [logNormDivLog_of_norm_ne_zero h0]
      have hlog_le : Real.log ‖f x * g x‖ ≤ Real.log ‖f x‖ + Real.log ‖g x‖ := by
        calc
          Real.log ‖f x * g x‖ ≤ Real.log (‖f x‖ * ‖g x‖) := Real.log_le_log hfg_pos hmul_le
          _ = Real.log ‖f x‖ + Real.log ‖g x‖ := Real.log_mul hf_pos.ne' hg_pos.ne'
      have hdiv_le : Real.log ‖(f * g) x‖ / Real.log x ≤ r := by
        calc
          Real.log ‖(f * g) x‖ / Real.log x
            ≤ (Real.log ‖f x‖ + Real.log ‖g x‖) / Real.log x :=
              div_le_div_of_nonneg_right hlog_le hlogx.le
          _ = Real.log ‖f x‖ / Real.log x + Real.log ‖g x‖ / Real.log x := add_div _ _ _
          _ ≤ a₁ + a₂ := add_le_add hfx'.le hgx'.le
          _ = r := hsum
      exact_mod_cast hdiv_le
  rw [asymptoticDegreeOn_def]
  exact (Filter.limsup_le_of_le (by isBoundedDefault) hfg_ev).trans hr2.le

/-- For an eventually nonzero function into a normed division ring, inversion negates the
lower asymptotic degree into the upper asymptotic degree. -/
theorem asymptoticDegreeOn_inv [NormedDivisionRing E] {f : ℝ → E}
    (hf : ∀ᶠ x in atTop ⊓ 𝓟 X, f x ≠ 0) :
    asymptoticDegreeOn X (fun x ↦ (f x)⁻¹) = -lowerAsymptoticDegreeOn X f := by
  rw [asymptoticDegreeOn_def, lowerAsymptoticDegreeOn_def,
    Filter.limsup_congr (logNormDivLog_inv_eventuallyEq hf), EReal.limsup_neg]

/-- For an eventually nonzero function into a normed division ring, inversion negates the
upper asymptotic degree into the lower asymptotic degree. -/
theorem lowerAsymptoticDegreeOn_inv [NormedDivisionRing E] {f : ℝ → E}
    (hf : ∀ᶠ x in atTop ⊓ 𝓟 X, f x ≠ 0) :
    lowerAsymptoticDegreeOn X (fun x ↦ (f x)⁻¹) = -asymptoticDegreeOn X f := by
  rw [lowerAsymptoticDegreeOn_def, asymptoticDegreeOn_def,
    Filter.liminf_congr (logNormDivLog_inv_eventuallyEq hf), EReal.liminf_neg]

end AlgebraAndComparison

section InfSupCharacterizations

variable {E : Type*} [SeminormedAddGroup E] {X : Set ℝ} {f : ℝ → E} {t : ℝ}

/-- If `asymptoticDegreeOn X f < t`, then `f =o[atTop ⊓ 𝓟 X] (fun x ↦ x ^ t)`. -/
theorem isLittleO_rpow_of_asymptoticDegreeOn_lt (h : asymptoticDegreeOn X f < (t : EReal)) :
    f =o[atTop ⊓ 𝓟 X] (fun x : ℝ ↦ x ^ t) := by
  obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real h
  have hst : s < t := by exact_mod_cast hs2
  rw [asymptoticDegreeOn_def] at hs1
  have hev : ∀ᶠ x in atTop ⊓ 𝓟 X, logNormDivLog f x < (s : EReal) :=
    Filter.eventually_lt_of_limsup_lt hs1
  have hbigO : f =O[atTop ⊓ 𝓟 X] (fun x : ℝ ↦ x ^ s) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_one_on X, hev] with x hx hlt
    have hxpos : 0 < x := zero_lt_one.trans hx
    have hxspos : 0 < x ^ s := Real.rpow_pos_of_pos hxpos s
    rw [one_mul, Real.norm_of_nonneg hxspos.le]
    by_cases hfx : ‖f x‖ = 0
    · rw [hfx]
      exact hxspos.le
    · have hfxpos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx)
      rw [logNormDivLog_of_norm_ne_zero hfx] at hlt
      have hlt' : Real.log ‖f x‖ / Real.log x < s := by exact_mod_cast hlt
      have hlog : Real.log ‖f x‖ < Real.log (x ^ s) := by
        rw [Real.log_rpow hxpos]
        exact (div_lt_iff₀ (Real.log_pos hx)).mp hlt'
      exact ((Real.log_lt_log_iff hfxpos hxspos).mp hlog).le
  exact hbigO.trans_isLittleO ((isLittleO_rpow_rpow_atTop hst).mono inf_le_left)

/-- If `f =O[atTop ⊓ 𝓟 X] (fun x ↦ x ^ t)`, then `asymptoticDegreeOn X f ≤ t`. -/
theorem asymptoticDegreeOn_le_of_isBigO_rpow
    (h : f =O[atTop ⊓ 𝓟 X] (fun x : ℝ ↦ x ^ t)) :
    asymptoticDegreeOn X f ≤ (t : EReal) := by
  by_cases hne : (atTop ⊓ 𝓟 X).NeBot
  · calc
      asymptoticDegreeOn X f ≤ asymptoticDegreeOn X (fun x : ℝ ↦ x ^ t) :=
        asymptoticDegreeOn_le_of_isBigO h
      _ = (t : EReal) := asymptoticDegreeOn_rpow X t
  · rw [not_neBot] at hne
    rw [asymptoticDegreeOn_def, hne, Filter.limsup_bot]
    exact bot_le

/-- Characterization of `asymptoticDegreeOn` as the infimum of exponents `t` such that
`f =O[atTop ⊓ 𝓟 X] (fun x ↦ x ^ t)`. -/
theorem asymptoticDegreeOn_eq_sInf_isBigO (X : Set ℝ) (f : ℝ → E) :
    asymptoticDegreeOn X f =
      sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | f =O[atTop ⊓ 𝓟 X] (fun x : ℝ ↦ x ^ t)}) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨t, ht, rfl⟩
    exact asymptoticDegreeOn_le_of_isBigO_rpow ht
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    obtain ⟨t, ht1, ht2⟩ := EReal.exists_between_coe_real hb
    have hmem : (t : EReal) ∈
        (fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | f =O[atTop ⊓ 𝓟 X] (fun x : ℝ ↦ x ^ t)} :=
      ⟨t, (isLittleO_rpow_of_asymptoticDegreeOn_lt ht1).isBigO, rfl⟩
    exact (sInf_le hmem).trans ht2.le

/-- Characterization of `asymptoticDegreeOn` as the infimum of exponents `t` such that
`f =o[atTop ⊓ 𝓟 X] (fun x ↦ x ^ t)`. -/
theorem asymptoticDegreeOn_eq_sInf_isLittleO (X : Set ℝ) (f : ℝ → E) :
    asymptoticDegreeOn X f =
      sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | f =o[atTop ⊓ 𝓟 X] (fun x : ℝ ↦ x ^ t)}) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨t, ht, rfl⟩
    exact asymptoticDegreeOn_le_of_isBigO_rpow ht.isBigO
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    obtain ⟨t, ht1, ht2⟩ := EReal.exists_between_coe_real hb
    have hmem : (t : EReal) ∈
        (fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | f =o[atTop ⊓ 𝓟 X] (fun x : ℝ ↦ x ^ t)} :=
      ⟨t, isLittleO_rpow_of_asymptoticDegreeOn_lt ht1, rfl⟩
    exact (sInf_le hmem).trans ht2.le

/-- If `t < lowerAsymptoticDegreeOn X f`, then `f ≫[atTop ⊓ 𝓟 X] (fun x ↦ x ^ t)`. -/
theorem isBigOmega_rpow_of_lt_lowerAsymptoticDegreeOn
    (h : (t : EReal) < lowerAsymptoticDegreeOn X f) :
    f ≫[atTop ⊓ 𝓟 X] (fun x : ℝ ↦ x ^ t) := by
  rw [isBigOmega_iff]
  rw [lowerAsymptoticDegreeOn_def] at h
  have hev : ∀ᶠ x in atTop ⊓ 𝓟 X, (t : EReal) < logNormDivLog f x :=
    Filter.eventually_lt_of_lt_liminf h
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_one_on X, hev] with x hx hlt
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hxtpos : 0 < x ^ t := Real.rpow_pos_of_pos hxpos t
  rw [one_mul, Real.norm_of_nonneg hxtpos.le]
  have hfx : ‖f x‖ ≠ 0 := by
    intro h0
    rw [logNormDivLog_of_norm_eq_zero h0] at hlt
    exact not_lt_bot hlt
  have hfxpos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx)
  rw [logNormDivLog_of_norm_ne_zero hfx] at hlt
  have hlt' : t < Real.log ‖f x‖ / Real.log x := by exact_mod_cast hlt
  have hlog : Real.log (x ^ t) < Real.log ‖f x‖ := by
    rw [Real.log_rpow hxpos]
    exact (lt_div_iff₀ (Real.log_pos hx)).mp hlt'
  exact ((Real.log_lt_log_iff hxtpos hfxpos).mp hlog).le

/-- If `f ≫[atTop ⊓ 𝓟 X] (fun x ↦ x ^ t)`, then `t ≤ lowerAsymptoticDegreeOn X f`. -/
theorem le_lowerAsymptoticDegreeOn_of_isBigOmega_rpow
    (h : f ≫[atTop ⊓ 𝓟 X] (fun x : ℝ ↦ x ^ t)) :
    (t : EReal) ≤ lowerAsymptoticDegreeOn X f := by
  by_cases hne : (atTop ⊓ 𝓟 X).NeBot
  · calc
      (t : EReal) = lowerAsymptoticDegreeOn X (fun x : ℝ ↦ x ^ t) :=
        (lowerAsymptoticDegreeOn_rpow X t).symm
      _ ≤ lowerAsymptoticDegreeOn X f :=
        lowerAsymptoticDegreeOn_le_of_isBigO h.isBigO_symm
  · rw [not_neBot] at hne
    rw [lowerAsymptoticDegreeOn_def, hne, Filter.liminf_bot]
    exact le_top

/-- Characterization of `lowerAsymptoticDegreeOn` as the supremum of exponents `t` such that
`f ≫[atTop ⊓ 𝓟 X] (fun x ↦ x ^ t)`. -/
theorem lowerAsymptoticDegreeOn_eq_sSup_isBigOmega (X : Set ℝ) (f : ℝ → E) :
    lowerAsymptoticDegreeOn X f =
      sSup ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | f ≫[atTop ⊓ 𝓟 X] (fun x : ℝ ↦ x ^ t)}) := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    obtain ⟨t, ht1, ht2⟩ := EReal.exists_between_coe_real hb
    have hmem : (t : EReal) ∈
        (fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | f ≫[atTop ⊓ 𝓟 X] (fun x : ℝ ↦ x ^ t)} :=
      ⟨t, isBigOmega_rpow_of_lt_lowerAsymptoticDegreeOn ht2, rfl⟩
    exact ht1.le.trans (le_sSup hmem)
  · refine sSup_le ?_
    rintro _ ⟨t, ht, rfl⟩
    exact le_lowerAsymptoticDegreeOn_of_isBigOmega_rpow ht

end InfSupCharacterizations

section UnivSpecializations

variable {E F : Type*}

/-- Upper asymptotic degree along `atTop` is invariant under eventual equality. -/
theorem asymptoticDegree_congr [Norm E] {f g : ℝ → E} (h : f =ᶠ[atTop] g) :
    asymptoticDegree f = asymptoticDegree g :=
  asymptoticDegreeOn_congr (by simpa using h)

/-- Lower asymptotic degree along `atTop` is invariant under eventual equality. -/
theorem lowerAsymptoticDegree_congr [Norm E] {f g : ℝ → E} (h : f =ᶠ[atTop] g) :
    lowerAsymptoticDegree f = lowerAsymptoticDegree g :=
  lowerAsymptoticDegreeOn_congr (by simpa using h)

/-- Replacing `f` by `fun x ↦ ‖f x‖` preserves `asymptoticDegree`. -/
@[simp]
theorem asymptoticDegree_norm [SeminormedAddGroup E] (f : ℝ → E) :
    asymptoticDegree (fun x ↦ ‖f x‖) = asymptoticDegree f :=
  asymptoticDegreeOn_norm Set.univ f

/-- Replacing `f` by `fun x ↦ ‖f x‖` preserves `lowerAsymptoticDegree`. -/
@[simp]
theorem lowerAsymptoticDegree_norm [SeminormedAddGroup E] (f : ℝ → E) :
    lowerAsymptoticDegree (fun x ↦ ‖f x‖) = lowerAsymptoticDegree f :=
  lowerAsymptoticDegreeOn_norm Set.univ f

/-- Negating `f` preserves `asymptoticDegree`. -/
@[simp]
theorem asymptoticDegree_neg [SeminormedAddGroup E] (f : ℝ → E) :
    asymptoticDegree (-f) = asymptoticDegree f :=
  asymptoticDegreeOn_neg Set.univ f

/-- Negating `f` preserves `lowerAsymptoticDegree`. -/
@[simp]
theorem lowerAsymptoticDegree_neg [SeminormedAddGroup E] (f : ℝ → E) :
    lowerAsymptoticDegree (-f) = lowerAsymptoticDegree f :=
  lowerAsymptoticDegreeOn_neg Set.univ f

/-- The lower asymptotic degree does not exceed the upper asymptotic degree. -/
theorem lowerAsymptoticDegree_le [Norm E] (f : ℝ → E) :
    lowerAsymptoticDegree f ≤ asymptoticDegree f := by
  have := neBot_atTop_inf_principal_univ
  exact lowerAsymptoticDegreeOn_le Set.univ f

/-- `f` has an exact asymptotic degree as `x → +∞` if and only if `logNormDivLog f` converges
to a limit in `EReal` along `atTop`. -/
theorem hasExactDegree_iff_tendsto [Norm E] (f : ℝ → E) :
    HasExactDegree f ↔ ∃ d : EReal, Tendsto (logNormDivLog f) atTop (𝓝 d) := by
  have := neBot_atTop_inf_principal_univ
  rw [hasExactDegree_def, hasExactDegreeOn_iff_tendsto Set.univ]
  simp

/-- The zero function has upper asymptotic degree `⊥`. -/
@[simp]
theorem asymptoticDegree_zero [SeminormedAddGroup E] :
    asymptoticDegree (0 : ℝ → E) = ⊥ :=
  asymptoticDegreeOn_zero Set.univ

/-- The zero function has lower asymptotic degree `⊥`. -/
@[simp]
theorem lowerAsymptoticDegree_zero [SeminormedAddGroup E] :
    lowerAsymptoticDegree (0 : ℝ → E) = ⊥ := by
  have := neBot_atTop_inf_principal_univ
  exact lowerAsymptoticDegreeOn_zero Set.univ

/-- A nonzero constant function has upper asymptotic degree `0`. -/
theorem asymptoticDegree_const_of_ne_zero [NormedAddGroup E] {c : E} (hc : c ≠ 0) :
    asymptoticDegree (fun _ : ℝ ↦ c) = 0 := by
  have := neBot_atTop_inf_principal_univ
  exact asymptoticDegreeOn_const_of_ne_zero Set.univ hc

/-- A nonzero constant function has lower asymptotic degree `0`. -/
theorem lowerAsymptoticDegree_const_of_ne_zero [NormedAddGroup E] {c : E} (hc : c ≠ 0) :
    lowerAsymptoticDegree (fun _ : ℝ ↦ c) = 0 := by
  have := neBot_atTop_inf_principal_univ
  exact lowerAsymptoticDegreeOn_const_of_ne_zero Set.univ hc

/-- The real power `x ↦ x ^ a` has upper asymptotic degree `a`. -/
theorem asymptoticDegree_rpow (a : ℝ) :
    asymptoticDegree (fun x : ℝ ↦ x ^ a) = (a : EReal) := by
  have := neBot_atTop_inf_principal_univ
  exact asymptoticDegreeOn_rpow Set.univ a

/-- The real power `x ↦ x ^ a` has lower asymptotic degree `a`. -/
theorem lowerAsymptoticDegree_rpow (a : ℝ) :
    lowerAsymptoticDegree (fun x : ℝ ↦ x ^ a) = (a : EReal) := by
  have := neBot_atTop_inf_principal_univ
  exact lowerAsymptoticDegreeOn_rpow Set.univ a

/-- The real power `x ↦ x ^ a` has exact asymptotic degree. -/
theorem hasExactDegree_rpow (a : ℝ) :
    HasExactDegree (fun x : ℝ ↦ x ^ a) := by
  have := neBot_atTop_inf_principal_univ
  exact hasExactDegreeOn_rpow Set.univ a

/-- The identity function `id : ℝ → ℝ` has upper asymptotic degree `1`. -/
theorem asymptoticDegree_id : asymptoticDegree (id : ℝ → ℝ) = 1 := by
  have := neBot_atTop_inf_principal_univ
  exact asymptoticDegreeOn_id Set.univ

/-- The identity function `id : ℝ → ℝ` has lower asymptotic degree `1`. -/
theorem lowerAsymptoticDegree_id : lowerAsymptoticDegree (id : ℝ → ℝ) = 1 := by
  have := neBot_atTop_inf_principal_univ
  exact lowerAsymptoticDegreeOn_id Set.univ

/-- `Real.log` has upper asymptotic degree `0`. -/
theorem asymptoticDegree_log : asymptoticDegree Real.log = 0 := by
  have := neBot_atTop_inf_principal_univ
  exact asymptoticDegreeOn_log Set.univ

/-- `Real.log` has lower asymptotic degree `0`. -/
theorem lowerAsymptoticDegree_log : lowerAsymptoticDegree Real.log = 0 := by
  have := neBot_atTop_inf_principal_univ
  exact lowerAsymptoticDegreeOn_log Set.univ

/-- `Real.exp` has upper asymptotic degree `⊤`. -/
theorem asymptoticDegree_exp : asymptoticDegree Real.exp = ⊤ := by
  have := neBot_atTop_inf_principal_univ
  exact asymptoticDegreeOn_exp Set.univ

/-- `Real.exp` has lower asymptotic degree `⊤`. -/
theorem lowerAsymptoticDegree_exp : lowerAsymptoticDegree Real.exp = ⊤ := by
  have := neBot_atTop_inf_principal_univ
  exact lowerAsymptoticDegreeOn_exp Set.univ

/-- Scaling by a nonzero real constant preserves `asymptoticDegree`. -/
theorem asymptoticDegree_const_smul [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (f : ℝ → E) :
    asymptoticDegree (fun x ↦ c • f x) = asymptoticDegree f :=
  asymptoticDegreeOn_const_smul hc Set.univ f

/-- Multiplying a real function by a nonzero constant preserves `asymptoticDegree`. -/
theorem asymptoticDegree_const_mul {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) :
    asymptoticDegree (fun x ↦ c * f x) = asymptoticDegree f :=
  asymptoticDegreeOn_const_mul hc Set.univ f

/-- `f =O[atTop] g` implies `asymptoticDegree f ≤ asymptoticDegree g`. -/
theorem asymptoticDegree_le_of_isBigO [SeminormedAddGroup E] [SeminormedAddGroup F]
    {f : ℝ → E} {g : ℝ → F} (h : f =O[atTop] g) :
    asymptoticDegree f ≤ asymptoticDegree g :=
  asymptoticDegreeOn_le_of_isBigO (by simpa using h)

/-- `f =Θ[atTop] g` implies `asymptoticDegree f = asymptoticDegree g`. -/
theorem asymptoticDegree_eq_of_isTheta [SeminormedAddGroup E] [SeminormedAddGroup F]
    {f : ℝ → E} {g : ℝ → F} (h : f =Θ[atTop] g) :
    asymptoticDegree f = asymptoticDegree g :=
  asymptoticDegreeOn_eq_of_isTheta (by simpa using h)

/-- The upper asymptotic degree of a sum is at most the maximum of the upper asymptotic degrees. -/
theorem asymptoticDegree_add_le [SeminormedAddGroup E] (f g : ℝ → E) :
    asymptoticDegree (f + g) ≤ max (asymptoticDegree f) (asymptoticDegree g) :=
  asymptoticDegreeOn_add_le Set.univ f g

/-- Submultiplicativity of `asymptoticDegree`, excluding indeterminate `⊤ + ⊥` pairs. -/
theorem asymptoticDegree_mul_le [SeminormedRing E] (f g : ℝ → E)
    (h₁ : asymptoticDegree f ≠ ⊤ ∨ asymptoticDegree g ≠ ⊥)
    (h₂ : asymptoticDegree f ≠ ⊥ ∨ asymptoticDegree g ≠ ⊤) :
    asymptoticDegree (f * g) ≤ asymptoticDegree f + asymptoticDegree g :=
  asymptoticDegreeOn_mul_le Set.univ f g h₁ h₂

/-- Inversion negates `lowerAsymptoticDegree` into `asymptoticDegree` for eventually nonzero
functions into a normed division ring. -/
theorem asymptoticDegree_inv [NormedDivisionRing E] {f : ℝ → E} (hf : ∀ᶠ x in atTop, f x ≠ 0) :
    asymptoticDegree (fun x ↦ (f x)⁻¹) = -lowerAsymptoticDegree f :=
  asymptoticDegreeOn_inv (by simpa using hf)

/-- If `asymptoticDegree f < t`, then `f =o[atTop] (fun x ↦ x ^ t)`. -/
theorem isLittleO_rpow_of_asymptoticDegree_lt [SeminormedAddGroup E] {f : ℝ → E} {t : ℝ}
    (h : asymptoticDegree f < (t : EReal)) :
    f =o[atTop] (fun x : ℝ ↦ x ^ t) := by
  simpa using isLittleO_rpow_of_asymptoticDegreeOn_lt (X := Set.univ) h

/-- If `f =O[atTop] (fun x ↦ x ^ t)`, then `asymptoticDegree f ≤ t`. -/
theorem asymptoticDegree_le_of_isBigO_rpow [SeminormedAddGroup E] {f : ℝ → E} {t : ℝ}
    (h : f =O[atTop] (fun x : ℝ ↦ x ^ t)) :
    asymptoticDegree f ≤ (t : EReal) :=
  asymptoticDegreeOn_le_of_isBigO_rpow (by simpa using h)

/-- Characterization of `asymptoticDegree` as the infimum of big-O power exponents. -/
theorem asymptoticDegree_eq_sInf_isBigO [SeminormedAddGroup E] (f : ℝ → E) :
    asymptoticDegree f =
      sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | f =O[atTop] (fun x : ℝ ↦ x ^ t)}) := by
  rw [asymptoticDegree_eq_on_univ]
  simpa using asymptoticDegreeOn_eq_sInf_isBigO Set.univ f

/-- Characterization of `asymptoticDegree` as the infimum of little-o power exponents. -/
theorem asymptoticDegree_eq_sInf_isLittleO [SeminormedAddGroup E] (f : ℝ → E) :
    asymptoticDegree f =
      sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | f =o[atTop] (fun x : ℝ ↦ x ^ t)}) := by
  rw [asymptoticDegree_eq_on_univ]
  simpa using asymptoticDegreeOn_eq_sInf_isLittleO Set.univ f

/-- Characterization of `lowerAsymptoticDegree` as the supremum of big-Omega power exponents. -/
theorem lowerAsymptoticDegree_eq_sSup_isBigOmega [SeminormedAddGroup E] (f : ℝ → E) :
    lowerAsymptoticDegree f =
      sSup ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | f ≫[atTop] (fun x : ℝ ↦ x ^ t)}) := by
  rw [lowerAsymptoticDegree_eq_on_univ]
  simpa using lowerAsymptoticDegreeOn_eq_sSup_isBigOmega Set.univ f

end UnivSpecializations

end Asymptotics
