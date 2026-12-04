module

public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lower Real Branch of the Lambert $W$ Function

This module defines the lower real branch `Real.lambertWNegOne` ($W_{-1}$) of the Lambert $W$
function as the inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$, and
establishes its characterizing functional equations, branch-point evaluation, strict antitonicity,
order equivalences, continuity on $[-e^{-1}, 0)$, strict differentiability and derivative formulas
on $(-e^{-1}, 0)$, divergence to $-\infty$ as $x \to 0^-$, the two-branch root and sublevel
characterizations of $w e^w = x$ and $w e^w \le x$ on $[-e^{-1}, 0)$, and the exact sublevel
interval and elementary sandwich bounds for $\ln(x / A) + 1 / x \le 0$ ($A \ge e$, $x > 0$).

## Main declarations

* `Real.lambertWNegOne`, `Real.lambertWNegOne_def`: lower real branch $W_{-1}$ defined via
  `Function.invFunOn` of $w \mapsto w e^w$ on `Set.Iic (-1)`.
* `Real.lambertWNegOne_le_neg_one`, `Real.lambertWNegOne_lt_neg_one`, `Real.lambertWNegOne_neg`,
  `Real.lambertWNegOne_mul_exp`, `Real.lambertWNegOne_mul_exp_self`, `Real.lambertWNegOne_eq_iff`,
  `Real.lambertWNegOne_neg_exp_neg_one`, `Real.exp_lambertWNegOne`: branch range, right and left
  inverse laws, uniqueness, branch-point evaluation, and exponential identity.
* `Real.lambertWNegOne_strictAntiOn`, `Real.lambertWNegOne_antitoneOn`,
  `Real.lambertWNegOne_le_iff`, `Real.le_lambertWNegOne_iff`, `Real.continuousOn_lambertWNegOne`,
  `Real.continuousAt_lambertWNegOne`, `Real.tendsto_lambertWNegOne_nhdsLT_zero`: strict
  antitonicity, order equivalences, continuity, and divergence to $-\infty$ at $0^-$.
* `Real.hasStrictDerivAt_lambertWNegOne`, `Real.hasDerivAt_lambertWNegOne`,
  `Real.hasDerivAt_lambertWNegOne_eq_div`, `Real.differentiableOn_lambertWNegOne`,
  `Real.deriv_lambertWNegOne`: strict differentiability and derivative formulas on $(-e^{-1}, 0)$.
* `Real.mul_exp_eq_iff_lambertW_or_lambertWNegOne`,
  `Real.mul_exp_le_iff_lambertWNegOne_le_and_le_lambertW`: two-branch characterizations of
  $w e^w = x$ and $w e^w \le x$ for $x \in [-e^{-1}, 0)$.
* `Real.mul_exp_lambertW_neg_inv`, `Real.mul_exp_lambertWNegOne_neg_inv`,
  `Real.log_div_add_inv_nonpos_iff`,
  `Real.exp_neg_sqrt_two_mul_log_sub_one_le_mul_exp_lambertWNegOne`,
  `Real.mul_exp_lambertW_neg_inv_le_sub_one`: exact sublevel interval and elementary sandwich
  bounds for $\ln(x / A) + 1 / x \le 0$ when $A \ge e$ and $x > 0$.
* `Real.lambertWNegOne_neg_two_mul_exp_neg_two`,
  `Real.lambertWNegOne_neg_inv_exp_two_lt_and_lt_lambertW`,
  `Real.one_mem_sublevel_log_div_add_inv_exp_two`: concrete evaluation and separation witnesses.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-! ### Private properties of `w ↦ w * exp w` on `(-∞, -1]` -/

private lemma hasStrictDerivAt_mul_exp_neg_one (w : ℝ) :
    HasStrictDerivAt (fun t : ℝ ↦ t * exp t) ((1 + w) * exp w) w := by
  have h : HasStrictDerivAt (fun t : ℝ ↦ t * exp t) (1 * exp w + w * exp w) w :=
    (hasStrictDerivAt_id w).mul (hasStrictDerivAt_exp w)
  convert h using 1
  ring

private lemma continuous_mul_exp_neg_one : Continuous fun w : ℝ ↦ w * exp w :=
  continuous_id.mul continuous_exp

private lemma strictAntiOn_mul_exp : StrictAntiOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (-1)) continuous_mul_exp_neg_one.continuousOn
    fun w hw ↦ ?_
  rw [interior_Iic] at hw
  rw [(hasStrictDerivAt_mul_exp_neg_one w).hasDerivAt.deriv]
  exact mul_neg_of_neg_of_pos (by linarith [mem_Iio.mp hw]) (exp_pos w)

private lemma tendsto_mul_exp_atBot : Tendsto (fun w : ℝ ↦ w * exp w) atBot (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ ↦ -(t ^ (1 : ℕ) * exp (-t))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg
  refine (hpow.comp tendsto_neg_atBot_atTop).congr fun w ↦ ?_
  simp

private lemma mapsTo_mul_exp_Iic :
    MapsTo (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  intro w hw
  refine ⟨?_, mul_neg_of_neg_of_pos (by linarith [mem_Iic.mp hw]) (exp_pos w)⟩
  have hle : (-1 : ℝ) * exp (-1) ≤ w * exp w :=
    strictAntiOn_mul_exp.antitoneOn hw self_mem_Iic hw
  simpa using hle

private lemma surjOn_mul_exp_Iic :
    SurjOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  rintro x ⟨hx₁, hx₂⟩
  have hev : ∀ᶠ w : ℝ in atBot, w ≤ -1 ∧ x < w * exp w :=
    (eventually_le_atBot (-1)).and (tendsto_mul_exp_atBot.eventually (Ioi_mem_nhds hx₂))
  obtain ⟨a, ha_le, hax⟩ := hev.exists
  have hmem : x ∈ Icc ((-1 : ℝ) * exp (-1)) (a * exp a) := ⟨by simpa using hx₁, hax.le⟩
  obtain ⟨w, hwIcc, hw⟩ :=
    intermediate_value_Icc' ha_le continuous_mul_exp_neg_one.continuousOn hmem
  exact ⟨w, hwIcc.2, hw⟩

private lemma neg_exp_neg_one_lt_zero : -exp (-1) < 0 :=
  neg_lt_zero.mpr (exp_pos (-1))

/-! ### Definition and basic inverse properties -/

/-- The lower real branch $W_{-1}$ of the Lambert $W$ function on $\mathbb{R}$, defined as the
inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$. -/
def lambertWNegOne (x : ℝ) : ℝ :=
  Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x

/-- Definitional unfolding of `Real.lambertWNegOne`. -/
theorem lambertWNegOne_def (x : ℝ) :
    lambertWNegOne x = Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x := by
  rfl

/-- For every $x \in [-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) \le -1$. -/
theorem lambertWNegOne_le_neg_one {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertWNegOne x ≤ -1 :=
  Function.invFunOn_mem (surjOn_mul_exp_Iic ⟨hx₁, hx₂⟩)

/-- For every $x \in [-e^{-1}, 0)$, the lower branch is strictly negative: $W_{-1}(x) < 0$. -/
theorem lambertWNegOne_neg {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertWNegOne x < 0 :=
  (lambertWNegOne_le_neg_one hx₁ hx₂).trans_lt neg_one_lt_zero

/-- Defining functional equation of the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) e^{W_{-1}(x)} = x$. -/
theorem lambertWNegOne_mul_exp {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertWNegOne x * exp (lambertWNegOne x) = x :=
  Function.invFunOn_eq (surjOn_mul_exp_Iic ⟨hx₁, hx₂⟩)

/-- Left inverse property of the lower Lambert $W$ branch: for every $w \le -1$,
$W_{-1}(w e^w) = w$. -/
theorem lambertWNegOne_mul_exp_self {w : ℝ} (hw : w ≤ -1) :
    lambertWNegOne (w * exp w) = w := by
  have hx := mapsTo_mul_exp_Iic hw
  exact strictAntiOn_mul_exp.injOn
    (lambertWNegOne_le_neg_one hx.1 hx.2) hw (lambertWNegOne_mul_exp hx.1 hx.2)

/-- Characterization of the lower Lambert $W$ branch on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$
and $w \le -1$, $W_{-1}(x) = w$ if and only if $w e^w = x$. -/
theorem lambertWNegOne_eq_iff {x w : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) (hw : w ≤ -1) :
    lambertWNegOne x = w ↔ w * exp w = x := by
  constructor
  · rintro rfl
    exact lambertWNegOne_mul_exp hx₁ hx₂
  · rintro rfl
    exact lambertWNegOne_mul_exp_self hw

/-- Branch-point value of the lower Lambert $W$ branch: $W_{-1}(-e^{-1}) = -1$. -/
@[simp, grind =]
theorem lambertWNegOne_neg_exp_neg_one : lambertWNegOne (-exp (-1)) = -1 := by
  simpa using lambertWNegOne_mul_exp_self (w := -1) le_rfl

/-- Exponential identity for the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$e^{W_{-1}(x)} = x / W_{-1}(x)$. -/
theorem exp_lambertWNegOne {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    exp (lambertWNegOne x) = x / lambertWNegOne x :=
  eq_div_of_mul_eq (lambertWNegOne_neg hx₁ hx₂).ne
    (by rw [mul_comm]; exact lambertWNegOne_mul_exp hx₁ hx₂)

/-! ### Antitonicity, order equivalences, continuity, and divergence at `0⁻` -/

/-- The lower Lambert $W$ branch is strictly decreasing on $[-e^{-1}, 0)$. -/
theorem lambertWNegOne_strictAntiOn : StrictAntiOn lambertWNegOne (Ico (-exp (-1)) 0) := by
  rintro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ hxy
  by_contra hle
  push Not at hle
  have hanti : lambertWNegOne y * exp (lambertWNegOne y) ≤
      lambertWNegOne x * exp (lambertWNegOne x) :=
    strictAntiOn_mul_exp.antitoneOn
      (lambertWNegOne_le_neg_one hx₁ hx₂) (lambertWNegOne_le_neg_one hy₁ hy₂) hle
  rw [lambertWNegOne_mul_exp hy₁ hy₂, lambertWNegOne_mul_exp hx₁ hx₂] at hanti
  linarith

/-- The lower Lambert $W$ branch is antitone on $[-e^{-1}, 0)$. -/
theorem lambertWNegOne_antitoneOn : AntitoneOn lambertWNegOne (Ico (-exp (-1)) 0) :=
  lambertWNegOne_strictAntiOn.antitoneOn

/-- For every $x \in (-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) < -1$. -/
theorem lambertWNegOne_lt_neg_one {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    lambertWNegOne x < -1 := by
  rw [← lambertWNegOne_neg_exp_neg_one]
  exact lambertWNegOne_strictAntiOn ⟨le_rfl, neg_exp_neg_one_lt_zero⟩ ⟨hx₁.le, hx₂⟩ hx₁

/-- Order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $W_{-1}(x) \le w$ if and only
if $w e^w \le x$. -/
theorem lambertWNegOne_le_iff {x w : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) (hw : w ≤ -1) :
    lambertWNegOne x ≤ w ↔ w * exp w ≤ x := by
  have hxw := mapsTo_mul_exp_Iic hw
  constructor
  · intro h
    calc w * exp w ≤ lambertWNegOne x * exp (lambertWNegOne x) :=
          strictAntiOn_mul_exp.antitoneOn (lambertWNegOne_le_neg_one hx₁ hx₂) hw h
      _ = x := lambertWNegOne_mul_exp hx₁ hx₂
  · intro h
    calc lambertWNegOne x ≤ lambertWNegOne (w * exp w) :=
          lambertWNegOne_antitoneOn hxw ⟨hx₁, hx₂⟩ h
      _ = w := lambertWNegOne_mul_exp_self hw

/-- Order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $w \le W_{-1}(x)$ if and only
if $x \le w e^w$. -/
theorem le_lambertWNegOne_iff {x w : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) (hw : w ≤ -1) :
    w ≤ lambertWNegOne x ↔ x ≤ w * exp w := by
  have hxw := mapsTo_mul_exp_Iic hw
  constructor
  · intro h
    calc x = lambertWNegOne x * exp (lambertWNegOne x) := (lambertWNegOne_mul_exp hx₁ hx₂).symm
      _ ≤ w * exp w :=
          strictAntiOn_mul_exp.antitoneOn hw (lambertWNegOne_le_neg_one hx₁ hx₂) h
  · intro h
    calc w = lambertWNegOne (w * exp w) := (lambertWNegOne_mul_exp_self hw).symm
      _ ≤ lambertWNegOne x := lambertWNegOne_antitoneOn ⟨hx₁, hx₂⟩ hxw h

private def negWewOrderIso : Ici (1 : ℝ) ≃o Ico (-exp (-1)) 0 where
  toFun u := ⟨(-u.1) * exp (-u.1),
    mapsTo_mul_exp_Iic (mem_Iic.mpr (by linarith [mem_Ici.mp u.2]))⟩
  invFun x := ⟨-lambertWNegOne x.1,
    mem_Ici.mpr (by linarith [lambertWNegOne_le_neg_one (mem_Ico.mp x.2).1 (mem_Ico.mp x.2).2])⟩
  left_inv u := Subtype.ext <| by
    dsimp only
    have hu : -u.1 ≤ -1 := by linarith [mem_Ici.mp u.2]
    rw [lambertWNegOne_mul_exp_self hu, neg_neg]
  right_inv x := Subtype.ext <| by
    dsimp only
    simpa [neg_neg] using lambertWNegOne_mul_exp (mem_Ico.mp x.2).1 (mem_Ico.mp x.2).2
  map_rel_iff' {u v} := by
    change (-u.1) * exp (-u.1) ≤ (-v.1) * exp (-v.1) ↔ u.1 ≤ v.1
    have hu : -u.1 ∈ Iic (-1 : ℝ) := mem_Iic.mpr (by linarith [mem_Ici.mp u.2])
    have hv : -v.1 ∈ Iic (-1 : ℝ) := mem_Iic.mpr (by linarith [mem_Ici.mp v.2])
    rw [strictAntiOn_mul_exp.le_iff_ge hu hv, neg_le_neg_iff]

/-- The lower Lambert $W$ branch is continuous on $[-e^{-1}, 0)$. -/
theorem continuousOn_lambertWNegOne : ContinuousOn lambertWNegOne (Ico (-exp (-1)) 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcont : Continuous (fun x : Ico (-exp (-1)) 0 ↦ -((negWewOrderIso.symm x).1)) :=
    (continuous_subtype_val.comp negWewOrderIso.toHomeomorph.symm.continuous).neg
  exact hcont.congr fun x ↦ neg_neg (lambertWNegOne x.1)

/-- The lower Lambert $W$ branch is continuous at every $x \in (-e^{-1}, 0)$. -/
theorem continuousAt_lambertWNegOne {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    ContinuousAt lambertWNegOne x :=
  continuousOn_lambertWNegOne.continuousAt (Ico_mem_nhds hx₁ hx₂)

/-- The lower Lambert $W$ branch diverges to $-\infty$ as $x \to 0^-$. -/
theorem tendsto_lambertWNegOne_nhdsLT_zero : Tendsto lambertWNegOne (𝓝[<] 0) atBot := by
  rw [tendsto_atBot]
  intro M
  set w : ℝ := min (-1) M
  have hw : w ≤ -1 := min_le_left (-1) M
  have hxw := mapsTo_mul_exp_Iic hw
  filter_upwards [Ioo_mem_nhdsLT hxw.2] with x hx
  calc lambertWNegOne x
      ≤ lambertWNegOne (w * exp w) :=
        lambertWNegOne_antitoneOn hxw ⟨hxw.1.trans hx.1.le, hx.2⟩ hx.1.le
    _ = w := lambertWNegOne_mul_exp_self hw
    _ ≤ M := min_le_right (-1) M

/-! ### Differentiability and derivatives -/

/-- Strict differentiability of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{e^{-W_{-1}(x)}}{1 + W_{-1}(x)}$. -/
theorem hasStrictDerivAt_lambertWNegOne {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    HasStrictDerivAt lambertWNegOne (exp (-lambertWNegOne x) / (1 + lambertWNegOne x)) x := by
  have hW : lambertWNegOne x < -1 := lambertWNegOne_lt_neg_one hx₁ hx₂
  have h1 : 1 + lambertWNegOne x ≠ 0 := by linarith
  have hf' : (1 + lambertWNegOne x) * exp (lambertWNegOne x) ≠ 0 :=
    mul_ne_zero h1 (exp_ne_zero _)
  have hfg : ∀ᶠ y in 𝓝 x, lambertWNegOne y * exp (lambertWNegOne y) = y :=
    Filter.eventually_of_mem (Ico_mem_nhds hx₁ hx₂) fun y hy ↦ lambertWNegOne_mul_exp hy.1 hy.2
  have hder :=
    (hasStrictDerivAt_mul_exp_neg_one (lambertWNegOne x)).of_local_left_inverse
      (continuousAt_lambertWNegOne hx₁ hx₂) hf' hfg
  convert hder using 1
  rw [exp_neg, div_eq_mul_inv, mul_inv, mul_comm]

/-- Differentiability of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{e^{-W_{-1}(x)}}{1 + W_{-1}(x)}$. -/
theorem hasDerivAt_lambertWNegOne {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    HasDerivAt lambertWNegOne (exp (-lambertWNegOne x) / (1 + lambertWNegOne x)) x :=
  (hasStrictDerivAt_lambertWNegOne hx₁ hx₂).hasDerivAt

/-- Rational derivative formula for the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem hasDerivAt_lambertWNegOne_eq_div {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    HasDerivAt lambertWNegOne (lambertWNegOne x / (x * (1 + lambertWNegOne x))) x := by
  convert hasDerivAt_lambertWNegOne hx₁ hx₂ using 1
  have hW1 : 1 + lambertWNegOne x ≠ 0 := by linarith [lambertWNegOne_lt_neg_one hx₁ hx₂]
  have hmul : lambertWNegOne x * exp (lambertWNegOne x) = x := lambertWNegOne_mul_exp hx₁.le hx₂
  rw [exp_neg]
  field_simp [hx₂.ne, hW1, exp_ne_zero]
  linarith

/-- The lower Lambert $W$ branch is differentiable on $(-e^{-1}, 0)$. -/
theorem differentiableOn_lambertWNegOne : DifferentiableOn ℝ lambertWNegOne (Ioo (-exp (-1)) 0) :=
  fun _ hx ↦ (hasDerivAt_lambertWNegOne hx.1 hx.2).differentiableAt.differentiableWithinAt

/-- Derivative of the lower Lambert $W$ branch for $x \in (-e^{-1}, 0)$. -/
theorem deriv_lambertWNegOne {x : ℝ} (hx₁ : -exp (-1) < x) (hx₂ : x < 0) :
    deriv lambertWNegOne x = exp (-lambertWNegOne x) / (1 + lambertWNegOne x) :=
  (hasDerivAt_lambertWNegOne hx₁ hx₂).deriv

/-! ### Two-branch characterizations and log-reciprocal sublevel intervals -/

/-- Complete real root characterization of $w e^w = x$ on $[-e^{-1}, 0)$: for every
$x \in [-e^{-1}, 0)$ and $w \in \mathbb{R}$, $w e^w = x$ if and only if $w = W_0(x)$ or
$w = W_{-1}(x)$. -/
theorem mul_exp_eq_iff_lambertW_or_lambertWNegOne {x w : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    w * exp w = x ↔ w = lambertW x ∨ w = lambertWNegOne x := by
  constructor
  · intro h
    rcases le_or_gt (-1) w with hw | hw
    · exact Or.inl ((lambertW_eq_iff hx₁ hw).mpr h).symm
    · exact Or.inr ((lambertWNegOne_eq_iff hx₁ hx₂ hw.le).mpr h).symm
  · rintro (rfl | rfl)
    · exact lambertW_mul_exp hx₁
    · exact lambertWNegOne_mul_exp hx₁ hx₂

/-- Sublevel interval characterization of $w e^w \le x$ on $[-e^{-1}, 0)$: for every
$x \in [-e^{-1}, 0)$ and $w \in \mathbb{R}$, $w e^w \le x$ if and only if
$W_{-1}(x) \le w \le W_0(x)$. -/
theorem mul_exp_le_iff_lambertWNegOne_le_and_le_lambertW {x w : ℝ} (hx₁ : -exp (-1) ≤ x)
    (hx₂ : x < 0) :
    w * exp w ≤ x ↔ lambertWNegOne x ≤ w ∧ w ≤ lambertW x := by
  rcases le_total w (-1) with hw | hw
  · rw [← lambertWNegOne_le_iff hx₁ hx₂ hw]
    exact ⟨fun h ↦ ⟨h, hw.trans (lambertW_ge_neg_one hx₁)⟩, fun h ↦ h.1⟩
  · rw [← le_lambertW_iff hx₁ hw]
    exact ⟨fun h ↦ ⟨(lambertWNegOne_le_neg_one hx₁ hx₂).trans hw, h⟩, fun h ↦ h.2⟩

private lemma neg_exp_neg_one_le_neg_one_div {A : ℝ} (hA : exp 1 ≤ A) :
    -exp (-1) ≤ -1 / A := by
  have h1 : 1 / A ≤ exp (-1) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos 1) hA
  linarith [show -1 / A = -(1 / A) by ring]

private lemma neg_one_div_lt_zero {A : ℝ} (hA : exp 1 ≤ A) : -1 / A < 0 :=
  div_neg_of_neg_of_pos neg_one_lt_zero ((exp_pos 1).trans_le hA)

private lemma lambertW_neg_of_neg {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertW x < 0 := by
  by_contra h
  push Not at h
  linarith [(lambertW_nonneg_iff hx₁).mp h]

/-- Reciprocal identity for the upper endpoint $A e^{W_0(-1/A)}$ when $A \ge e$:
$A e^{W_0(-1/A)} = -1 / W_0(-1/A)$. -/
theorem mul_exp_lambertW_neg_inv {A : ℝ} (hA : exp 1 ≤ A) :
    A * exp (lambertW (-1 / A)) = -1 / lambertW (-1 / A) := by
  have hx₁ := neg_exp_neg_one_le_neg_one_div hA
  have hx₂ := neg_one_div_lt_zero hA
  have hA0 : 0 < A := (exp_pos 1).trans_le hA
  have hW : lambertW (-1 / A) ≠ 0 := (lambertW_neg_of_neg hx₁ hx₂).ne
  rw [exp_lambertW hx₁ hW]
  field_simp [hA0.ne', hW]

/-- Reciprocal identity for the lower endpoint $A e^{W_{-1}(-1/A)}$ when $A \ge e$:
$A e^{W_{-1}(-1/A)} = -1 / W_{-1}(-1/A)$. -/
theorem mul_exp_lambertWNegOne_neg_inv {A : ℝ} (hA : exp 1 ≤ A) :
    A * exp (lambertWNegOne (-1 / A)) = -1 / lambertWNegOne (-1 / A) := by
  have hx₁ := neg_exp_neg_one_le_neg_one_div hA
  have hx₂ := neg_one_div_lt_zero hA
  have hA0 : 0 < A := (exp_pos 1).trans_le hA
  have hW : lambertWNegOne (-1 / A) ≠ 0 := (lambertWNegOne_neg hx₁ hx₂).ne
  rw [exp_lambertWNegOne hx₁ hx₂]
  field_simp [hA0.ne', hW]

private lemma neg_one_div_le_neg_one_div_iff_of_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    a ≤ b ↔ -1 / a ≤ -1 / b := by
  have ha' : 0 < -a := neg_pos.mpr ha
  have hb' : 0 < -b := neg_pos.mpr hb
  have heq : (-1 / a ≤ -1 / b) ↔ (1 / (-a) ≤ 1 / (-b)) := by
    rw [show -1 / a = 1 / (-a) by ring, show -1 / b = 1 / (-b) by ring]
  rw [heq, one_div_le_one_div ha' hb', neg_le_neg_iff]

/-- Exact sublevel interval of $x \mapsto \ln(x / A) + 1 / x$ for $A \ge e$ and $x > 0$:
$\ln(x / A) + 1 / x \le 0$ if and only if
$A e^{W_{-1}(-1/A)} \le x \le A e^{W_0(-1/A)}$. -/
theorem log_div_add_inv_nonpos_iff {A x : ℝ} (hA : exp 1 ≤ A) (hx : 0 < x) :
    log (x / A) + 1 / x ≤ 0 ↔
      A * exp (lambertWNegOne (-1 / A)) ≤ x ∧ x ≤ A * exp (lambertW (-1 / A)) := by
  have hA0 : 0 < A := (exp_pos 1).trans_le hA
  have hx₁ := neg_exp_neg_one_le_neg_one_div hA
  have hx₂ := neg_one_div_lt_zero hA
  have hlog : log (x / A) + 1 / x ≤ 0 ↔ (-1 / x) * exp (-1 / x) ≤ -1 / A := by
    have h1 : log (x / A) + 1 / x ≤ 0 ↔ log x + 1 / x ≤ log A := by
      rw [log_div hx.ne' hA0.ne']
      constructor <;> intro h <;> linarith
    rw [h1, ← exp_le_exp, exp_add, exp_log hx, exp_log hA0]
    have hpos : 0 < x * exp (1 / x) := mul_pos hx (exp_pos _)
    have hinv : (-1 / x) * exp (-1 / x) = -(1 / (x * exp (1 / x))) := by
      rw [neg_div, exp_neg]
      field_simp [hx.ne', (exp_pos (1 / x)).ne']
    rw [hinv, neg_div, neg_le_neg_iff, one_div_le_one_div hA0 hpos]
  rw [hlog, mul_exp_le_iff_lambertWNegOne_le_and_le_lambertW hx₁ hx₂,
    mul_exp_lambertWNegOne_neg_inv hA, mul_exp_lambertW_neg_inv hA]
  have hu : -1 / x < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hx
  have hWNeg : lambertWNegOne (-1 / A) < 0 := lambertWNegOne_neg hx₁ hx₂
  have hW0 : lambertW (-1 / A) < 0 := lambertW_neg_of_neg hx₁ hx₂
  have hx_eq : -1 / (-1 / x) = x := by field_simp [hx.ne']
  rw [neg_one_div_le_neg_one_div_iff_of_neg hWNeg hu,
    neg_one_div_le_neg_one_div_iff_of_neg hu hW0, hx_eq]

/-- Elementary lower bound on the lower sublevel endpoint for $A \ge e$:
$e^{-\sqrt{2(\ln A - 1)}} \le A e^{W_{-1}(-1/A)}$. -/
theorem exp_neg_sqrt_two_mul_log_sub_one_le_mul_exp_lambertWNegOne {A : ℝ} (hA : exp 1 ≤ A) :
    exp (-sqrt (2 * (log A - 1))) ≤ A * exp (lambertWNegOne (-1 / A)) := by
  have hA0 : 0 < A := (exp_pos 1).trans_le hA
  have hx₁ := neg_exp_neg_one_le_neg_one_div hA
  have hx₂ := neg_one_div_lt_zero hA
  have hlogA : 1 ≤ log A := by simpa [log_exp] using log_le_log (exp_pos 1) hA
  set s : ℝ := sqrt (2 * (log A - 1))
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hsq : s ^ 2 = 2 * (log A - 1) := sq_sqrt (by linarith)
  have hquad : 1 + s + s ^ 2 / 2 ≤ exp s := quadratic_le_exp_of_nonneg hs0
  have hlin : s - exp s ≤ -log A := by linarith
  have hexp_le : exp (s - exp s) ≤ 1 / A := by
    calc exp (s - exp s) ≤ exp (-log A) := exp_le_exp.mpr hlin
      _ = 1 / A := by rw [exp_neg, exp_log hA0, one_div]
  have hmul_le : -1 / A ≤ (-exp s) * exp (-exp s) := by
    have hid : (-exp s) * exp (-exp s) = -exp (s - exp s) := by
      rw [sub_eq_add_neg, exp_add]
      ring
    rw [hid, neg_div]
    exact neg_le_neg hexp_le
  have hw_le : -exp s ≤ -1 := by linarith [one_le_exp hs0]
  have hle_W : -exp s ≤ lambertWNegOne (-1 / A) :=
    (le_lambertWNegOne_iff hx₁ hx₂ hw_le).mpr hmul_le
  have hWNeg : lambertWNegOne (-1 / A) < 0 := lambertWNegOne_neg hx₁ hx₂
  rw [mul_exp_lambertWNegOne_neg_inv hA]
  have hinv := (neg_one_div_le_neg_one_div_iff_of_neg
    (neg_lt_zero.mpr (exp_pos s)) hWNeg).mp hle_W
  have hexp_inv : -1 / (-exp s) = exp (-s) := by
    rw [exp_neg]
    field_simp [(exp_pos s).ne']
  rwa [hexp_inv] at hinv

/-- Elementary upper bound on the upper sublevel endpoint for $A \ge e$:
$A e^{W_0(-1/A)} \le A - 1$. -/
theorem mul_exp_lambertW_neg_inv_le_sub_one {A : ℝ} (hA : exp 1 ≤ A) :
    A * exp (lambertW (-1 / A)) ≤ A - 1 := by
  have hA0 : 0 < A := (exp_pos 1).trans_le hA
  have hx₁ := neg_exp_neg_one_le_neg_one_div hA
  set w : ℝ := lambertW (-1 / A)
  have hmul : w * exp w = -1 / A := lambertW_mul_exp hx₁
  have hprod : A * exp w * (-w) = 1 := by
    have h1 : A * (w * exp w) = -1 := by
      rw [hmul]
      field_simp [hA0.ne']
    linarith
  have hbound : A * exp w * (-w + 1) ≤ A * exp w * exp (-w) :=
    mul_le_mul_of_nonneg_left (add_one_le_exp (-w)) (mul_pos hA0 (exp_pos w)).le
  have hrhs : A * exp w * exp (-w) = A := by
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  linarith

/-! ### Concrete evaluation and separation witnesses -/

/-- Concrete evaluation $W_{-1}(-2 e^{-2}) = -2$. -/
theorem lambertWNegOne_neg_two_mul_exp_neg_two :
    lambertWNegOne (-2 * exp (-2)) = -2 :=
  lambertWNegOne_mul_exp_self (w := -2) (by norm_num)

/-- Strict branch separation witness at $-e^{-2} \in (-e^{-1}, 0)$:
$W_{-1}(-e^{-2}) < -1 < W_0(-e^{-2})$. -/
theorem lambertWNegOne_neg_inv_exp_two_lt_and_lt_lambertW :
    lambertWNegOne (-1 / exp 2) < -1 ∧ -1 < lambertW (-1 / exp 2) := by
  have hlt : -exp (-1) < -1 / exp 2 := by
    have h1 : 1 / exp 2 < exp (-1) := by
      rw [exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (exp_pos 1) (exp_lt_exp.mpr one_lt_two)
    linarith [show -1 / exp 2 = -(1 / exp 2) by ring]
  have hneg : -1 / exp 2 < 0 := div_neg_of_neg_of_pos neg_one_lt_zero (exp_pos 2)
  exact ⟨lambertWNegOne_lt_neg_one hlt hneg, lambertW_neg_one_lt hlt⟩

/-- Concrete sublevel witness at $A = e^2$ and $x = 1$:
$e^2 e^{W_{-1}(-e^{-2})} \le 1 \le e^2 e^{W_0(-e^{-2})}$. -/
theorem one_mem_sublevel_log_div_add_inv_exp_two :
    exp 2 * exp (lambertWNegOne (-1 / exp 2)) ≤ 1 ∧
      1 ≤ exp 2 * exp (lambertW (-1 / exp 2)) := by
  rw [← log_div_add_inv_nonpos_iff (exp_le_exp.mpr one_le_two) zero_lt_one]
  rw [one_div, ← exp_neg, log_exp]
  norm_num

end Real

end
