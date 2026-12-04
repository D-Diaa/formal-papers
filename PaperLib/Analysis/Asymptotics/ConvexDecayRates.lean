module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Equivalence, $\Delta_2$-Decay, and Convex Decay Rate Classes

Two-sided asymptotic equivalence relations on sequences and real functions, the $\Delta_2$
doubling-decay class, power-decay lower bounds, and the trichotomy of sub-exponential,
exponential, and super-exponential convex null-decay functions together with Stepanets
half-level shifts and super-exponential ratio criteria.

## Main declarations

* `Asymptotics.IsAsympOrder`, `Asymptotics.IsAsympOrderOn`: two-sided asymptotic order relations.
* `Asymptotics.IsDelta2Decay`, `Asymptotics.HasPowerDecayLowerBound`,
  `Asymptotics.IsConvexNullDecay`, `Asymptotics.decayElasticity`,
  `Asymptotics.IsSubExpConvexDecay`, `Asymptotics.IsExpConvexDecay`,
  `Asymptotics.IsSuperExpConvexDecay`, `Asymptotics.halfLevelPoint`: decay rate classes and
  characteristic functions.
* `Asymptotics.isAsympOrderOn_refl`, `Asymptotics.isAsympOrderOn_symm`,
  `Asymptotics.isAsympOrderOn_trans`, `Asymptotics.isAsympOrderOn_mono`,
  `Asymptotics.isAsympOrderOn_natCast`, `Asymptotics.isAsympOrder_refl`,
  `Asymptotics.isAsympOrder_symm`, `Asymptotics.isAsympOrder_trans`,
  `Asymptotics.isAsympOrder_mul`, `Asymptotics.isAsympOrder_rpow`,
  `Asymptotics.isAsympOrder_rpow_of_nonneg`: algebraic properties of `IsAsympOrder` and
  `IsAsympOrderOn`.
* `Asymptotics.isDelta2Decay_const`, `Asymptotics.isDelta2Decay_rpow`,
  `Asymptotics.isSubExpConvexDecay_exp_rpow`, `Asymptotics.isExpConvexDecay_exp`,
  `Asymptotics.isSuperExpConvexDecay_exp_rpow`: canonical examples.
* `Asymptotics.isConvexNullDecay_deriv_neg`, `Asymptotics.isConvexNullDecay_antitoneOn`,
  `Asymptotics.isConvexNullDecay_antitoneOn_abs_deriv`,
  `Asymptotics.isConvexNullDecay_continuousOn`,
  `Asymptotics.isConvexNullDecay_integral_abs_deriv_div_self`,
  `Asymptotics.isConvexNullDecay_le_exp_of_ratio_ge`,
  `Asymptotics.isConvexNullDecay_exp_le_of_ratio_le`, `Asymptotics.halfLevelPoint_spec`:
  monotonicity, logarithmic integral identity, exponential comparison, and half-level properties.
* `Asymptotics.subExp_shift_asymp`, `Asymptotics.halfLevelPoint_sub_asymp`,
  `Asymptotics.superExp_ratio_tendsto_zero_iff`, `Asymptotics.superExp_ratio_tendsto_zero`:
  shift equivalence, Stepanets half-level equivalence, and super-exponential ratio criterion.
-/

public section

open Filter MeasureTheory Set Topology

namespace Asymptotics

/-! ### 1. Definitions and API -/

/-- Two real sequences `f` and `g` have the same asymptotic order if there exist constants
$0 < K_1 \le K_2$ and $N \in \mathbb{N}$ such that $K_1 g(n) \le f(n) \le K_2 g(n)$ for all
$n \ge N$. -/
def IsAsympOrder (f g : ℕ → ℝ) : Prop :=
  ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ K₁ ≤ K₂ ∧ ∃ N : ℕ, ∀ n ≥ N, K₁ * g n ≤ f n ∧ f n ≤ K₂ * g n

/-- Characterization of `IsAsympOrder` by its defining two-sided inequalities. -/
theorem isAsympOrder_iff {f g : ℕ → ℝ} :
    IsAsympOrder f g ↔
      ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ K₁ ≤ K₂ ∧ ∃ N : ℕ, ∀ n ≥ N, K₁ * g n ≤ f n ∧ f n ≤ K₂ * g n :=
  Iff.rfl

/-- Two real functions `f` and `g` have the same asymptotic order on $[t_0, \infty)$ if there
exist constants $0 < K_1 \le K_2$ such that $K_1 g(t) \le f(t) \le K_2 g(t)$ for all
$t \ge t_0$. -/
def IsAsympOrderOn (f g : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ K₁ ≤ K₂ ∧ ∀ t ≥ t₀, K₁ * g t ≤ f t ∧ f t ≤ K₂ * g t

/-- Characterization of `IsAsympOrderOn` by its defining two-sided inequalities. -/
theorem isAsympOrderOn_iff {f g : ℝ → ℝ} {t₀ : ℝ} :
    IsAsympOrderOn f g t₀ ↔
      ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ K₁ ≤ K₂ ∧ ∀ t ≥ t₀, K₁ * g t ≤ f t ∧ f t ≤ K₂ * g t :=
  Iff.rfl

/-- A function $\psi : \mathbb{R} \to \mathbb{R}$ satisfies $\Delta_2$-decay on $[1, \infty)$ if
it is strictly positive and antitone on $[1, \infty)$ and satisfies $\psi(t) \le K_3 \psi(2t)$ for
some $K_3 \ge 1$ and all $t \ge 1$. -/
def IsDelta2Decay (ψ : ℝ → ℝ) : Prop :=
  (∀ t ≥ 1, 0 < ψ t) ∧ AntitoneOn ψ (Ici 1) ∧ ∃ K₃ : ℝ, 1 ≤ K₃ ∧ ∀ t ≥ 1, ψ t ≤ K₃ * ψ (2 * t)

/-- Characterization of `IsDelta2Decay`. -/
theorem isDelta2Decay_iff {ψ : ℝ → ℝ} :
    IsDelta2Decay ψ ↔
      (∀ t ≥ 1, 0 < ψ t) ∧ AntitoneOn ψ (Ici 1) ∧
        ∃ K₃ : ℝ, 1 ≤ K₃ ∧ ∀ t ≥ 1, ψ t ≤ K₃ * ψ (2 * t) :=
  Iff.rfl

/-- A convex function $\psi$ with right-derivative $\psi'$ on $[t_0, \infty)$ ($t_0 \ge 1$) has a
power-decay lower bound of exponent $\beta > 0$ if $\beta \psi(t) \le t |\psi'(t)|$ for all
$t \ge t_0$. -/
def HasPowerDecayLowerBound (ψ ψ' : ℝ → ℝ) (t₀ β : ℝ) : Prop :=
  1 ≤ t₀ ∧ 0 < β ∧ ConvexOn ℝ (Ici t₀) ψ ∧
    (∀ t ≥ t₀, HasDerivWithinAt ψ (ψ' t) (Ici t) t) ∧
    (∀ t ≥ t₀, β * ψ t ≤ t * |ψ' t|)

/-- Characterization of `HasPowerDecayLowerBound`. -/
theorem hasPowerDecayLowerBound_iff {ψ ψ' : ℝ → ℝ} {t₀ β : ℝ} :
    HasPowerDecayLowerBound ψ ψ' t₀ β ↔
      1 ≤ t₀ ∧ 0 < β ∧ ConvexOn ℝ (Ici t₀) ψ ∧
        (∀ t ≥ t₀, HasDerivWithinAt ψ (ψ' t) (Ici t) t) ∧
        (∀ t ≥ t₀, β * ψ t ≤ t * |ψ' t|) :=
  Iff.rfl

/-- A function $\psi$ with right-derivative $\psi'$ has convex null-decay on $[1, \infty)$ if
$\psi(t) > 0$ for $t \ge 1$, $\psi$ is convex on $[1, \infty)$, $\lim_{t \to \infty} \psi(t) = 0$,
and $\psi$ is right-differentiable with derivative $\psi'(t)$ at every $t \ge 1$. -/
def IsConvexNullDecay (ψ ψ' : ℝ → ℝ) : Prop :=
  (∀ t ≥ 1, 0 < ψ t) ∧ ConvexOn ℝ (Ici 1) ψ ∧ Tendsto ψ atTop (nhds 0) ∧
    (∀ t ≥ 1, HasDerivWithinAt ψ (ψ' t) (Ici t) t)

/-- Characterization of `IsConvexNullDecay`. -/
theorem isConvexNullDecay_iff {ψ ψ' : ℝ → ℝ} :
    IsConvexNullDecay ψ ψ' ↔
      (∀ t ≥ 1, 0 < ψ t) ∧ ConvexOn ℝ (Ici 1) ψ ∧ Tendsto ψ atTop (nhds 0) ∧
        (∀ t ≥ 1, HasDerivWithinAt ψ (ψ' t) (Ici t) t) :=
  Iff.rfl

/-- The decay elasticity $\varepsilon(t) = \psi(t) / (t |\psi'(t)|)$ of a pair $(\psi, \psi')$. -/
@[expose] noncomputable def decayElasticity (ψ ψ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  ψ t / (t * |ψ' t|)

/-- Function-level unfolding of `decayElasticity`. -/
theorem decayElasticity_def :
    decayElasticity = fun ψ ψ' t ↦ ψ t / (t * |ψ' t|) :=
  rfl

/-- Pointwise evaluation of `decayElasticity`. -/
@[simp]
theorem decayElasticity_apply (ψ ψ' : ℝ → ℝ) (t : ℝ) :
    decayElasticity ψ ψ' t = ψ t / (t * |ψ' t|) :=
  rfl

/-- Sub-exponential convex null-decay: convex null-decay with antitone elasticity tending to
$0$ and monotone ratio $\psi(t) / |\psi'(t)|$ tending to $+\infty$. -/
def IsSubExpConvexDecay (ψ ψ' : ℝ → ℝ) : Prop :=
  IsConvexNullDecay ψ ψ' ∧
    AntitoneOn (decayElasticity ψ ψ') (Ici 1) ∧
    Tendsto (decayElasticity ψ ψ') atTop (nhds 0) ∧
    MonotoneOn (fun t ↦ ψ t / |ψ' t|) (Ici 1) ∧
    Tendsto (fun t ↦ ψ t / |ψ' t|) atTop atTop

/-- Characterization of `IsSubExpConvexDecay`. -/
theorem isSubExpConvexDecay_iff {ψ ψ' : ℝ → ℝ} :
    IsSubExpConvexDecay ψ ψ' ↔
      IsConvexNullDecay ψ ψ' ∧
        AntitoneOn (decayElasticity ψ ψ') (Ici 1) ∧
        Tendsto (decayElasticity ψ ψ') atTop (nhds 0) ∧
        MonotoneOn (fun t ↦ ψ t / |ψ' t|) (Ici 1) ∧
        Tendsto (fun t ↦ ψ t / |ψ' t|) atTop atTop :=
  Iff.rfl

/-- Exponential-type convex null-decay: convex null-decay with antitone elasticity tending to $0$
and ratio $\psi(t) / |\psi'(t)|$ bounded between positive constants $0 < K_4 \le K_5$ on
$[1, \infty)$. -/
def IsExpConvexDecay (ψ ψ' : ℝ → ℝ) : Prop :=
  IsConvexNullDecay ψ ψ' ∧
    AntitoneOn (decayElasticity ψ ψ') (Ici 1) ∧
    Tendsto (decayElasticity ψ ψ') atTop (nhds 0) ∧
    ∃ K₄ K₅ : ℝ, 0 < K₄ ∧ K₄ ≤ K₅ ∧ ∀ t ≥ 1, K₄ ≤ ψ t / |ψ' t| ∧ ψ t / |ψ' t| ≤ K₅

/-- Characterization of `IsExpConvexDecay`. -/
theorem isExpConvexDecay_iff {ψ ψ' : ℝ → ℝ} :
    IsExpConvexDecay ψ ψ' ↔
      IsConvexNullDecay ψ ψ' ∧
        AntitoneOn (decayElasticity ψ ψ') (Ici 1) ∧
        Tendsto (decayElasticity ψ ψ') atTop (nhds 0) ∧
        ∃ K₄ K₅ : ℝ, 0 < K₄ ∧ K₄ ≤ K₅ ∧ ∀ t ≥ 1, K₄ ≤ ψ t / |ψ' t| ∧ ψ t / |ψ' t| ≤ K₅ :=
  Iff.rfl

/-- Super-exponential convex null-decay: convex null-decay with antitone ratio
$\psi(t) / |\psi'(t)|$ tending to $0$. -/
def IsSuperExpConvexDecay (ψ ψ' : ℝ → ℝ) : Prop :=
  IsConvexNullDecay ψ ψ' ∧
    AntitoneOn (fun t ↦ ψ t / |ψ' t|) (Ici 1) ∧
    Tendsto (fun t ↦ ψ t / |ψ' t|) atTop (nhds 0)

/-- Characterization of `IsSuperExpConvexDecay`. -/
theorem isSuperExpConvexDecay_iff {ψ ψ' : ℝ → ℝ} :
    IsSuperExpConvexDecay ψ ψ' ↔
      IsConvexNullDecay ψ ψ' ∧
        AntitoneOn (fun t ↦ ψ t / |ψ' t|) (Ici 1) ∧
        Tendsto (fun t ↦ ψ t / |ψ' t|) atTop (nhds 0) :=
  Iff.rfl

/-- The Stepanets half-level point $u(t) = \sup \{ u \ge 1 : \psi(t)/2 \le \psi(u) \}$. -/
@[expose] noncomputable def halfLevelPoint (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup {u : ℝ | 1 ≤ u ∧ ψ t / 2 ≤ ψ u}

/-- Function-level unfolding of `halfLevelPoint`. -/
theorem halfLevelPoint_def :
    halfLevelPoint = fun ψ t ↦ sSup {u : ℝ | 1 ≤ u ∧ ψ t / 2 ≤ ψ u} :=
  rfl

/-- Pointwise evaluation of `halfLevelPoint`. -/
@[simp]
theorem halfLevelPoint_apply (ψ : ℝ → ℝ) (t : ℝ) :
    halfLevelPoint ψ t = sSup {u : ℝ | 1 ≤ u ∧ ψ t / 2 ≤ ψ u} :=
  rfl

/-! ### 2. Algebraic Properties of `IsAsympOrder` and `IsAsympOrderOn` -/

/-- Reflexivity of `IsAsympOrderOn`. -/
theorem isAsympOrderOn_refl (f : ℝ → ℝ) (t₀ : ℝ) : IsAsympOrderOn f f t₀ :=
  ⟨1, 1, zero_lt_one, le_rfl, fun _ _ ↦ ⟨by linarith, by linarith⟩⟩

/-- Symmetry of `IsAsympOrderOn`. -/
theorem isAsympOrderOn_symm {f g : ℝ → ℝ} {t₀ : ℝ} (h : IsAsympOrderOn f g t₀) :
    IsAsympOrderOn g f t₀ := by
  obtain ⟨K₁, K₂, hK₁, hK₁₂, ht⟩ := h
  have hK₂ : 0 < K₂ := lt_of_lt_of_le hK₁ hK₁₂
  refine ⟨1 / K₂, 1 / K₁, one_div_pos.mpr hK₂, one_div_le_one_div_of_le hK₁ hK₁₂, fun t ht₀ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := ht t ht₀
  exact ⟨by rw [one_div_mul_eq_div, div_le_iff₀ hK₂]; linarith,
    by rw [one_div_mul_eq_div, le_div_iff₀ hK₁]; linarith⟩

/-- Transitivity of `IsAsympOrderOn`. -/
theorem isAsympOrderOn_trans {f g h : ℝ → ℝ} {t₀ : ℝ}
    (hfg : IsAsympOrderOn f g t₀) (hgh : IsAsympOrderOn g h t₀) :
    IsAsympOrderOn f h t₀ := by
  obtain ⟨K₁, K₂, hK₁, hK₁₂, ht₁⟩ := hfg
  obtain ⟨L₁, L₂, hL₁, hL₁₂, ht₂⟩ := hgh
  have hK₂ : 0 < K₂ := lt_of_lt_of_le hK₁ hK₁₂
  refine ⟨K₁ * L₁, K₂ * L₂, mul_pos hK₁ hL₁,
    mul_le_mul hK₁₂ hL₁₂ hL₁.le hK₂.le, fun t ht₀ ↦ ?_⟩
  obtain ⟨hf1, hf2⟩ := ht₁ t ht₀
  obtain ⟨hg1, hg2⟩ := ht₂ t ht₀
  exact ⟨by nlinarith, by nlinarith⟩

/-- Restriction of `IsAsympOrderOn` to a larger threshold. -/
theorem isAsympOrderOn_mono {f g : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : IsAsympOrderOn f g t₀) (ht : t₀ ≤ t₁) : IsAsympOrderOn f g t₁ := by
  obtain ⟨K₁, K₂, hK₁, hK₁₂, hbound⟩ := h
  exact ⟨K₁, K₂, hK₁, hK₁₂, fun t ht₁ ↦ hbound t (ht.trans ht₁)⟩

/-- Restricting `IsAsympOrderOn` along `Nat.cast` yields `IsAsympOrder`. -/
theorem isAsympOrderOn_natCast {f g : ℝ → ℝ} {t₀ : ℝ} (h : IsAsympOrderOn f g t₀) :
    IsAsympOrder (fun n ↦ f n) (fun n ↦ g n) := by
  obtain ⟨K₁, K₂, hK₁, hK₁₂, hbound⟩ := h
  exact ⟨K₁, K₂, hK₁, hK₁₂, ⌈max t₀ 0⌉₊, fun n hn ↦ hbound n
    ((le_max_left t₀ 0).trans (Nat.le_of_ceil_le hn))⟩

/-- Reflexivity of `IsAsympOrder`. -/
theorem isAsympOrder_refl (f : ℕ → ℝ) : IsAsympOrder f f :=
  ⟨1, 1, zero_lt_one, le_rfl, 0, fun _ _ ↦ ⟨by linarith, by linarith⟩⟩

/-- Symmetry of `IsAsympOrder`. -/
theorem isAsympOrder_symm {f g : ℕ → ℝ} (h : IsAsympOrder f g) : IsAsympOrder g f := by
  obtain ⟨K₁, K₂, hK₁, hK₁₂, N, hN⟩ := h
  have hK₂ : 0 < K₂ := lt_of_lt_of_le hK₁ hK₁₂
  refine ⟨1 / K₂, 1 / K₁, one_div_pos.mpr hK₂, one_div_le_one_div_of_le hK₁ hK₁₂, N, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  exact ⟨by rw [one_div_mul_eq_div, div_le_iff₀ hK₂]; linarith,
    by rw [one_div_mul_eq_div, le_div_iff₀ hK₁]; linarith⟩

/-- Transitivity of `IsAsympOrder`. -/
theorem isAsympOrder_trans {f g h : ℕ → ℝ} (hfg : IsAsympOrder f g) (hgh : IsAsympOrder g h) :
    IsAsympOrder f h := by
  obtain ⟨K₁, K₂, hK₁, hK₁₂, N₁, hN₁⟩ := hfg
  obtain ⟨L₁, L₂, hL₁, hL₁₂, N₂, hN₂⟩ := hgh
  have hK₂ : 0 < K₂ := lt_of_lt_of_le hK₁ hK₁₂
  refine ⟨K₁ * L₁, K₂ * L₂, mul_pos hK₁ hL₁,
    mul_le_mul hK₁₂ hL₁₂ hL₁.le hK₂.le, max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨hf1, hf2⟩ := hN₁ n (le_of_max_le_left hn)
  obtain ⟨hg1, hg2⟩ := hN₂ n (le_of_max_le_right hn)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Pointwise multiplication preserves `IsAsympOrder` for eventually nonnegative sequences. -/
theorem isAsympOrder_mul {f₁ g₁ f₂ g₂ : ℕ → ℝ}
    (h₁ : IsAsympOrder f₁ g₁) (h₂ : IsAsympOrder f₂ g₂)
    (hg₁ : ∀ᶠ n in atTop, 0 ≤ g₁ n) (hg₂ : ∀ᶠ n in atTop, 0 ≤ g₂ n) :
    IsAsympOrder (fun n ↦ f₁ n * f₂ n) (fun n ↦ g₁ n * g₂ n) := by
  obtain ⟨K₁, K₂, hK₁, hK₁₂, N₁, hN₁⟩ := h₁
  obtain ⟨L₁, L₂, hL₁, hL₁₂, N₂, hN₂⟩ := h₂
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hg₁
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp hg₂
  have hK₂ : 0 < K₂ := lt_of_lt_of_le hK₁ hK₁₂
  have hL₂ : 0 < L₂ := lt_of_lt_of_le hL₁ hL₁₂
  refine ⟨K₁ * L₁, K₂ * L₂, mul_pos hK₁ hL₁,
    mul_le_mul hK₁₂ hL₁₂ hL₁.le hK₂.le, max (max N₁ N₂) (max N₃ N₄), fun n hn ↦ ?_⟩
  obtain ⟨ha1, ha2⟩ := hN₁ n (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  obtain ⟨hb1, hb2⟩ := hN₂ n (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hg1_nn : 0 ≤ g₁ n := hN₃ n (le_trans (le_max_left _ _) (le_of_max_le_right hn))
  have hg2_nn : 0 ≤ g₂ n := hN₄ n (le_trans (le_max_right _ _) (le_of_max_le_right hn))
  exact ⟨by calc K₁ * L₁ * (g₁ n * g₂ n) = (K₁ * g₁ n) * (L₁ * g₂ n) := by ring
      _ ≤ f₁ n * f₂ n := mul_le_mul ha1 hb1 (mul_nonneg hL₁.le hg2_nn)
          (le_trans (mul_nonneg hK₁.le hg1_nn) ha1),
    by calc f₁ n * f₂ n ≤ (K₂ * g₁ n) * (L₂ * g₂ n) :=
          mul_le_mul ha2 hb2 (le_trans (mul_nonneg hL₁.le hg2_nn) hb1) (mul_nonneg hK₂.le hg1_nn)
      _ = K₂ * L₂ * (g₁ n * g₂ n) := by ring⟩

/-- Real powers preserve `IsAsympOrder` for eventually strictly positive sequences and any
exponent `p : ℝ`. -/
theorem isAsympOrder_rpow {f g : ℕ → ℝ} (h : IsAsympOrder f g)
    (hg : ∀ᶠ n in atTop, 0 < g n) (p : ℝ) :
    IsAsympOrder (fun n ↦ f n ^ p) (fun n ↦ g n ^ p) := by
  obtain ⟨K₁, K₂, hK₁, hK₁₂, N₁, hN₁⟩ := h
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hg
  have hK₂ : 0 < K₂ := lt_of_lt_of_le hK₁ hK₁₂
  rcases le_or_gt 0 p with hp | hp
  · refine ⟨K₁ ^ p, K₂ ^ p, Real.rpow_pos_of_pos hK₁ p,
      Real.rpow_le_rpow hK₁.le hK₁₂ hp, max N₁ N₂, fun n hn ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hN₁ n (le_of_max_le_left hn)
    have hgn : 0 < g n := hN₂ n (le_of_max_le_right hn)
    rw [← Real.mul_rpow hK₁.le hgn.le, ← Real.mul_rpow hK₂.le hgn.le]
    exact ⟨Real.rpow_le_rpow (by positivity) h1 hp,
      Real.rpow_le_rpow (le_trans (by positivity) h1) h2 hp⟩
  · refine ⟨K₂ ^ p, K₁ ^ p, Real.rpow_pos_of_pos hK₂ p,
      Real.rpow_le_rpow_of_nonpos hK₁ hK₁₂ hp.le, max N₁ N₂, fun n hn ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hN₁ n (le_of_max_le_left hn)
    have hgn : 0 < g n := hN₂ n (le_of_max_le_right hn)
    rw [← Real.mul_rpow hK₂.le hgn.le, ← Real.mul_rpow hK₁.le hgn.le]
    exact ⟨Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (mul_pos hK₁ hgn) h1) h2 hp.le,
      Real.rpow_le_rpow_of_nonpos (mul_pos hK₁ hgn) h1 hp.le⟩

/-- Nonnegative real powers preserve `IsAsympOrder` for eventually nonnegative sequences. -/
theorem isAsympOrder_rpow_of_nonneg {f g : ℕ → ℝ} (h : IsAsympOrder f g)
    (hg : ∀ᶠ n in atTop, 0 ≤ g n) {p : ℝ} (hp : 0 ≤ p) :
    IsAsympOrder (fun n ↦ f n ^ p) (fun n ↦ g n ^ p) := by
  obtain ⟨K₁, K₂, hK₁, hK₁₂, N₁, hN₁⟩ := h
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hg
  have hK₂ : 0 < K₂ := lt_of_lt_of_le hK₁ hK₁₂
  refine ⟨K₁ ^ p, K₂ ^ p, Real.rpow_pos_of_pos hK₁ p,
    Real.rpow_le_rpow hK₁.le hK₁₂ hp, max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN₁ n (le_of_max_le_left hn)
  have hgn : 0 ≤ g n := hN₂ n (le_of_max_le_right hn)
  rw [← Real.mul_rpow hK₁.le hgn, ← Real.mul_rpow hK₂.le hgn]
  exact ⟨Real.rpow_le_rpow (by positivity) h1 hp,
    Real.rpow_le_rpow (le_trans (by positivity) h1) h2 hp⟩

/-! ### 3. Standard Examples -/

/-- Any positive constant function belongs to the $\Delta_2$-decay class. -/
theorem isDelta2Decay_const {c : ℝ} (hc : 0 < c) : IsDelta2Decay (fun _ ↦ c) :=
  ⟨fun _ _ ↦ hc, antitoneOn_const, 1, le_rfl, fun _ _ ↦ by linarith⟩

/-- Negative power functions $t \mapsto t^{-r}$ ($r \ge 0$) belong to the $\Delta_2$-decay
class. -/
theorem isDelta2Decay_rpow {r : ℝ} (hr : 0 ≤ r) : IsDelta2Decay (fun t ↦ t ^ (-r)) := by
  refine ⟨fun t ht ↦ Real.rpow_pos_of_pos (by linarith) (-r),
    fun x hx y hy hxy ↦ Real.rpow_le_rpow_of_nonpos (by linarith [mem_Ici.mp hx]) hxy
      (neg_nonpos.mpr hr),
    2 ^ r, Real.one_le_rpow one_le_two hr, fun t ht ↦ ?_⟩
  dsimp only
  rw [Real.mul_rpow zero_le_two (by linarith), ← mul_assoc, ← Real.rpow_add two_pos,
    add_neg_cancel, Real.rpow_zero, one_mul]

private lemma hasDerivAt_exp_neg_mul_rpow {a s t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ Real.exp (-a * x ^ s))
      (-a * s * t ^ (s - 1) * Real.exp (-a * t ^ s)) t := by
  convert ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (-a)).exp using 1
  ring

private lemma hasDerivAt_exp_neg_mul_rpow_deriv {a s t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ -a * s * x ^ (s - 1) * Real.exp (-a * x ^ s))
      (a * s * t ^ (s - 2) * (a * s * t ^ s - (s - 1)) * Real.exp (-a * t ^ s)) t := by
  have hu : HasDerivAt (fun x ↦ -a * s * x ^ (s - 1))
      (-a * s * ((s - 1) * t ^ (s - 1 - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (-a * s)
  convert hu.mul (hasDerivAt_exp_neg_mul_rpow (a := a) (s := s) ht) using 1
  have hpow : t ^ (s - 1) * t ^ (s - 1) = t ^ (s - 2) * t ^ s := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  have hsub : s - 1 - 1 = s - 2 := by ring
  rw [hsub]; symm
  calc -a * s * ((s - 1) * t ^ (s - 2)) * Real.exp (-a * t ^ s) +
        -a * s * t ^ (s - 1) * (-a * s * t ^ (s - 1) * Real.exp (-a * t ^ s))
      = a * s * (a * s * (t ^ (s - 1) * t ^ (s - 1)) - (s - 1) * t ^ (s - 2)) *
          Real.exp (-a * t ^ s) := by ring
    _ = a * s * t ^ (s - 2) * (a * s * t ^ s - (s - 1)) * Real.exp (-a * t ^ s) := by
          rw [hpow]; ring

private lemma convexOn_exp_neg_mul_rpow {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hconv : s - 1 ≤ a * s) : ConvexOn ℝ (Ici 1) (fun t ↦ Real.exp (-a * t ^ s)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 1)
    (f' := fun t ↦ -a * s * t ^ (s - 1) * Real.exp (-a * t ^ s))
    (f'' := fun t ↦ a * s * t ^ (s - 2) * (a * s * t ^ s - (s - 1)) * Real.exp (-a * t ^ s))
    (fun t ht ↦ ((hasDerivAt_exp_neg_mul_rpow (a := a) (s := s)
      (by have : (1 : ℝ) ≤ t := mem_Ici.mp ht; linarith)).continuousAt).continuousWithinAt)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hasDerivAt_exp_neg_mul_rpow (a := a) (s := s) (zero_lt_one.trans ht)).hasDerivWithinAt
  · rw [interior_Ici] at ht
    exact (hasDerivAt_exp_neg_mul_rpow_deriv (a := a) (s := s)
      (zero_lt_one.trans ht)).hasDerivWithinAt
  · rw [interior_Ici] at ht
    have hts : 1 ≤ t ^ s := Real.one_le_rpow ht.le hs.le
    have hfac : 0 ≤ a * s * t ^ s - (s - 1) := by
      have : a * s * 1 ≤ a * s * t ^ s := mul_le_mul_of_nonneg_left hts (mul_pos ha hs).le
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_pos ha hs).le
      (Real.rpow_pos_of_pos (zero_lt_one.trans ht) _).le) hfac) (Real.exp_pos _).le

private lemma isConvexNullDecay_exp_rpow {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hconv : s - 1 ≤ a * s) :
    IsConvexNullDecay (fun t ↦ Real.exp (-a * t ^ s))
      (fun t ↦ -a * s * t ^ (s - 1) * Real.exp (-a * t ^ s)) :=
  ⟨fun t _ ↦ Real.exp_pos _, convexOn_exp_neg_mul_rpow ha hs hconv,
    Real.tendsto_exp_atBot.comp
      ((tendsto_rpow_atTop hs).const_mul_atTop_of_neg (neg_lt_zero.mpr ha)),
    fun t ht ↦ (hasDerivAt_exp_neg_mul_rpow (by linarith)).hasDerivWithinAt⟩

private lemma exp_rpow_ratio_eq {a s t : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) :
    Real.exp (-a * t ^ s) / |-a * s * t ^ (s - 1) * Real.exp (-a * t ^ s)| =
      (a * s)⁻¹ * t ^ (1 - s) := by
  have hpos : 0 < a * s * t ^ (s - 1) * Real.exp (-a * t ^ s) :=
    mul_pos (mul_pos (mul_pos ha hs) (Real.rpow_pos_of_pos ht _)) (Real.exp_pos _)
  rw [show -a * s * t ^ (s - 1) * Real.exp (-a * t ^ s) =
      -(a * s * t ^ (s - 1) * Real.exp (-a * t ^ s)) by ring,
    abs_neg, abs_of_pos hpos, ← neg_sub s 1, Real.rpow_neg ht.le]
  field_simp [ha.ne', hs.ne', (Real.rpow_pos_of_pos ht (s - 1)).ne', (Real.exp_pos _).ne']

private lemma exp_rpow_elasticity_eq {a s t : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) :
    decayElasticity (fun x ↦ Real.exp (-a * x ^ s))
      (fun x ↦ -a * s * x ^ (s - 1) * Real.exp (-a * x ^ s)) t =
      (a * s)⁻¹ * t ^ (-s) := by
  rw [decayElasticity_apply, div_mul_eq_div_div_swap, exp_rpow_ratio_eq ha hs ht, div_eq_mul_inv,
    ← Real.rpow_neg_one t, mul_assoc, ← Real.rpow_add ht]
  congr 2; ring

/-- Sub-exponential decay example: $t \mapsto \exp(-a t^s)$ with $a > 0$ and $0 < s < 1$. -/
theorem isSubExpConvexDecay_exp_rpow {a s : ℝ} (ha : 0 < a) (hs0 : 0 < s) (hs1 : s < 1) :
    IsSubExpConvexDecay (fun t ↦ Real.exp (-a * t ^ s))
      (fun t ↦ -a * s * t ^ (s - 1) * Real.exp (-a * t ^ s)) := by
  have hconv : s - 1 ≤ a * s := by have := mul_pos ha hs0; linarith
  refine ⟨isConvexNullDecay_exp_rpow ha hs0 hconv, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx0 : 0 < x := by linarith [mem_Ici.mp hx]
    have hy0 : 0 < y := by linarith [mem_Ici.mp hy]
    rw [exp_rpow_elasticity_eq ha hs0 hx0, exp_rpow_elasticity_eq ha hs0 hy0]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx0 hxy (neg_nonpos.mpr hs0.le))
      (inv_nonneg.mpr (mul_pos ha hs0).le)
  · have hlim : Tendsto (fun t : ℝ ↦ (a * s)⁻¹ * t ^ (-s)) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop hs0).const_mul (a * s)⁻¹
    exact hlim.congr' (by filter_upwards [eventually_gt_atTop 0] with t ht using
      (exp_rpow_elasticity_eq ha hs0 ht).symm)
  · intro x hx y hy hxy
    have hx0 : 0 < x := by linarith [mem_Ici.mp hx]
    have hy0 : 0 < y := by linarith [mem_Ici.mp hy]
    dsimp only
    rw [exp_rpow_ratio_eq ha hs0 hx0, exp_rpow_ratio_eq ha hs0 hy0]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx0.le hxy (sub_nonneg.mpr hs1.le))
      (inv_nonneg.mpr (mul_pos ha hs0).le)
  · exact ((tendsto_rpow_atTop (sub_pos.mpr hs1)).const_mul_atTop
      (inv_pos.mpr (mul_pos ha hs0))).congr'
      (by filter_upwards [eventually_gt_atTop 0] with t ht using
        (exp_rpow_ratio_eq ha hs0 ht).symm)

/-- Exponential decay example: $t \mapsto \exp(-a t)$ with $a > 0$. -/
theorem isExpConvexDecay_exp {a : ℝ} (ha : 0 < a) :
    IsExpConvexDecay (fun t ↦ Real.exp (-a * t)) (fun t ↦ -a * Real.exp (-a * t)) := by
  have hbase := isConvexNullDecay_exp_rpow ha zero_lt_one (by linarith)
  have heq1 : (fun t : ℝ ↦ Real.exp (-a * t)) = (fun t : ℝ ↦ Real.exp (-a * t ^ (1 : ℝ))) := by
    ext t; rw [Real.rpow_one]
  have hnull : IsConvexNullDecay (fun t ↦ Real.exp (-a * t)) (fun t ↦ -a * Real.exp (-a * t)) := by
    refine ⟨fun t _ ↦ Real.exp_pos _, ?_, ?_, fun t _ ↦ ?_⟩
    · rw [heq1]; exact hbase.2.1
    · rw [heq1]; exact hbase.2.2.1
    · convert ((hasDerivAt_id t).const_mul (-a)).exp.hasDerivWithinAt using 1
      · rfl
      · dsimp; ring
  have hrat : ∀ t : ℝ, Real.exp (-a * t) / |-a * Real.exp (-a * t)| = a⁻¹ := by
    intro t
    have hpos : 0 < a * Real.exp (-a * t) := mul_pos ha (Real.exp_pos _)
    rw [show -a * Real.exp (-a * t) = -(a * Real.exp (-a * t)) by ring, abs_neg,
      abs_of_pos hpos, div_eq_mul_inv]
    field_simp [ha.ne', (Real.exp_pos (-a * t)).ne']
  refine ⟨hnull, ?_, ?_, a⁻¹, a⁻¹, inv_pos.mpr ha, le_rfl, fun t _ ↦ ?_⟩
  · intro x hx y hy hxy
    have hx0 : 0 < x := by linarith [mem_Ici.mp hx]
    simp only [decayElasticity_apply, div_mul_eq_div_div_swap, hrat]
    exact div_le_div_of_nonneg_left (inv_nonneg.mpr ha.le) hx0 hxy
  · exact (tendsto_const_nhds.div_atTop tendsto_id).congr
      (fun t ↦ by dsimp [id, decayElasticity]; rw [div_mul_eq_div_div_swap, hrat])
  · rw [hrat]; exact ⟨le_rfl, le_rfl⟩

/-- Super-exponential decay example: $t \mapsto \exp(-a t^s)$ with $a > 0$, $s > 1$, and
$s - 1 \le a s$ (ensuring convexity on $[1, \infty)$). -/
theorem isSuperExpConvexDecay_exp_rpow {a s : ℝ} (ha : 0 < a) (hs1 : 1 < s)
    (hsa : s - 1 ≤ a * s) :
    IsSuperExpConvexDecay (fun t ↦ Real.exp (-a * t ^ s))
      (fun t ↦ -a * s * t ^ (s - 1) * Real.exp (-a * t ^ s)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  refine ⟨isConvexNullDecay_exp_rpow ha hs0 hsa, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx0 : 0 < x := by linarith [mem_Ici.mp hx]
    have hy0 : 0 < y := by linarith [mem_Ici.mp hy]
    dsimp only
    rw [exp_rpow_ratio_eq ha hs0 hx0, exp_rpow_ratio_eq ha hs0 hy0]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx0 hxy (sub_nonpos.mpr hs1.le))
      (inv_nonneg.mpr (mul_pos ha hs0).le)
  · have hlim : Tendsto (fun t : ℝ ↦ (a * s)⁻¹ * t ^ (-(s - 1))) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hs1)).const_mul (a * s)⁻¹
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [exp_rpow_ratio_eq ha hs0 ht, neg_sub]

/-! ### 4. Convex Null-Decay Calculus Helpers and Exponential Comparisons -/

private lemma Icc_subset_Ici_of_le {t₀ a b : ℝ} (ha : t₀ ≤ a) : Icc a b ⊆ Ici t₀ :=
  fun _ hx ↦ ha.trans hx.1

private lemma uIcc_subset_Ici_of_le {t₀ a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b) :
    uIcc a b ⊆ Ici t₀ := by
  rw [uIcc_of_le hab]; exact Icc_subset_Ici_of_le ha

private lemma tendsto_inv_atTop_of_tendsto_zero {f : ℝ → ℝ}
    (hlim : Tendsto f atTop (nhds 0)) (hpos : ∀ᶠ t in atTop, 0 < f t) :
    Tendsto (fun t ↦ (f t)⁻¹) atTop atTop :=
  Filter.Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f hlim
      (hpos.mono fun _ ht ↦ mem_Ioi.mpr ht))

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 := Real.add_one_le_exp (-1 / 2)
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at h1
    have h1' : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2))⁻¹ := by linarith
    exact (inv_le_inv₀ zero_lt_two (Real.exp_pos _)).mp h1'
  exact (Real.le_log_iff_exp_le zero_lt_two).mpr h2

/-- Right-derivative slope bounds for a convex function on $[t_0, \infty)$. -/
theorem convex_slope_deriv_bounds {ψ ψ' : ℝ → ℝ} {t₀ : ℝ}
    (hconv : ConvexOn ℝ (Ici t₀) ψ)
    (hderiv : ∀ t ≥ t₀, HasDerivWithinAt ψ (ψ' t) (Ici t) t)
    {x y : ℝ} (hx : t₀ ≤ x) (hxy : x < y) :
    ψ' x ≤ (ψ y - ψ x) / (y - x) ∧ (ψ y - ψ x) / (y - x) ≤ ψ' y := by
  have hy : t₀ ≤ y := hx.trans hxy.le
  refine ⟨?_, ?_⟩
  · have hdiff : Ioi x \ {x} = Ioi x := by ext; simp
    have htend : Tendsto (slope ψ x) (nhdsWithin x (Ioi x)) (nhds (ψ' x)) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp ((hderiv x hx).mono Ioi_subset_Ici_self)
      rwa [hdiff] at h1
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hxy] with u hu
    have h1 := hconv.slope_mono (mem_Ici.mpr hx) ⟨mem_Ici.mpr (hx.trans hu.1.le), hu.1.ne'⟩
      ⟨mem_Ici.mpr hy, hxy.ne'⟩ hu.2.le
    rw [slope_def_field, slope_def_field] at h1
    rw [slope_def_field]
    exact h1
  · have hdiff : Ioi y \ {y} = Ioi y := by ext; simp
    have htend : Tendsto (slope ψ y) (nhdsWithin y (Ioi y)) (nhds (ψ' y)) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp ((hderiv y hy).mono Ioi_subset_Ici_self)
      rwa [hdiff] at h1
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have h1 := hconv.slope_mono (mem_Ici.mpr hy) ⟨mem_Ici.mpr hx, hxy.ne⟩
      ⟨mem_Ici.mpr (hy.trans (le_of_lt hv)), (mem_Ioi.mp hv).ne'⟩
      (hxy.trans (mem_Ioi.mp hv)).le
    rw [slope_comm, slope_def_field, slope_def_field] at h1
    rw [slope_def_field]
    exact h1

/-- Monotonicity of the right-derivative of a convex function on $[t_0, \infty)$. -/
theorem convex_monotoneOn_deriv {ψ ψ' : ℝ → ℝ} {t₀ : ℝ}
    (hconv : ConvexOn ℝ (Ici t₀) ψ)
    (hderiv : ∀ t ≥ t₀, HasDerivWithinAt ψ (ψ' t) (Ici t) t) :
    MonotoneOn ψ' (Ici t₀) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · obtain ⟨h1, h2⟩ := convex_slope_deriv_bounds hconv hderiv (mem_Ici.mp hx) hlt
    exact h1.trans h2

/-- Continuity on $[t_0, \infty)$ of a convex right-differentiable function. -/
theorem convex_continuousOn {ψ ψ' : ℝ → ℝ} {t₀ : ℝ}
    (hconv : ConvexOn ℝ (Ici t₀) ψ)
    (hderiv : ∀ t ≥ t₀, HasDerivWithinAt ψ (ψ' t) (Ici t) t) :
    ContinuousOn ψ (Ici t₀) := by
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hgt
  · exact (hderiv t₀ le_rfl).continuousWithinAt
  · exact (hconv.continuousOn_interior.continuousAt
      (by rw [interior_Ici]; exact Ioi_mem_nhds hgt)).continuousWithinAt

/-- Every convex null-decay function has strictly negative right-derivative on $[1, \infty)$. -/
theorem isConvexNullDecay_deriv_neg {ψ ψ' : ℝ → ℝ} (hψ : IsConvexNullDecay ψ ψ')
    {t : ℝ} (ht : 1 ≤ t) : ψ' t < 0 := by
  by_contra! hnn
  have hge : ∀ y ≥ t, ψ t ≤ ψ y := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hlt
    · exact le_rfl
    · obtain ⟨h1, _⟩ := convex_slope_deriv_bounds hψ.2.1 hψ.2.2.2 ht hlt
      have hpos : 0 ≤ (ψ y - ψ t) / (y - t) := hnn.trans h1
      have : 0 ≤ ψ y - ψ t := (div_nonneg_iff.mp hpos).elim (fun h ↦ h.1) (fun h ↦ by linarith)
      linarith
  obtain ⟨y, hy1, hy2⟩ := (eventually_ge_atTop t |>.and
    (hψ.2.2.1.eventually (gt_mem_nhds (hψ.1 t ht)))).exists
  linarith [hge y hy1]

/-- Every convex null-decay function is antitone on $[1, \infty)$. -/
theorem isConvexNullDecay_antitoneOn {ψ ψ' : ℝ → ℝ} (hψ : IsConvexNullDecay ψ ψ') :
    AntitoneOn ψ (Ici 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · obtain ⟨_, h2⟩ := convex_slope_deriv_bounds hψ.2.1 hψ.2.2.2 (mem_Ici.mp hx) hlt
    have hneg : (ψ y - ψ x) / (y - x) ≤ 0 :=
      h2.trans (isConvexNullDecay_deriv_neg hψ (mem_Ici.mp hy)).le
    have : ψ y - ψ x ≤ 0 := by
      rwa [div_le_iff₀ (sub_pos.mpr hlt), zero_mul] at hneg
    linarith

/-- For a convex null-decay function, $t \mapsto |\psi'(t)|$ is antitone on $[1, \infty)$. -/
theorem isConvexNullDecay_antitoneOn_abs_deriv {ψ ψ' : ℝ → ℝ}
    (hψ : IsConvexNullDecay ψ ψ') : AntitoneOn (fun t ↦ |ψ' t|) (Ici 1) := by
  intro x hx y hy hxy
  dsimp only
  rw [abs_of_neg (isConvexNullDecay_deriv_neg hψ (mem_Ici.mp hx)),
    abs_of_neg (isConvexNullDecay_deriv_neg hψ (mem_Ici.mp hy))]
  exact neg_le_neg (convex_monotoneOn_deriv hψ.2.1 hψ.2.2.2 hx hy hxy)

/-- Every convex null-decay function is continuous on $[1, \infty)$. -/
theorem isConvexNullDecay_continuousOn {ψ ψ' : ℝ → ℝ} (hψ : IsConvexNullDecay ψ ψ') :
    ContinuousOn ψ (Ici 1) :=
  convex_continuousOn hψ.2.1 hψ.2.2.2

/-- Interval integrability of $\psi'/\psi$ on $[a, b] \subseteq [t_0, \infty)$. -/
theorem intervalIntegrable_deriv_div_self {ψ ψ' : ℝ → ℝ} {t₀ a b : ℝ}
    (hpos : ∀ t ≥ 1, 0 < ψ t) (ht₀1 : 1 ≤ t₀)
    (hconv : ConvexOn ℝ (Ici t₀) ψ)
    (hderiv : ∀ t ≥ t₀, HasDerivWithinAt ψ (ψ' t) (Ici t) t)
    (ha : t₀ ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x ↦ ψ' x / ψ x) volume a b := by
  have hm : IntervalIntegrable ψ' volume a b :=
    ((convex_monotoneOn_deriv hconv hderiv).mono (uIcc_subset_Ici_of_le ha hab)).intervalIntegrable
  have hc : ContinuousOn (fun x ↦ (ψ x)⁻¹) (uIcc a b) :=
    ((convex_continuousOn hconv hderiv).mono (uIcc_subset_Ici_of_le ha hab)).inv₀
      (fun x hx ↦ (hpos x (ht₀1.trans (uIcc_subset_Ici_of_le ha hab hx))).ne')
  simpa [div_eq_mul_inv] using hm.mul_continuousOn hc

/-- Interval integrability of $|\psi'|/\psi$ on $[a, b] \subseteq [1, \infty)$. -/
theorem intervalIntegrable_abs_deriv_div_self {ψ ψ' : ℝ → ℝ}
    (hψ : IsConvexNullDecay ψ ψ') {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x ↦ |ψ' x| / ψ x) volume a b := by
  have hm : IntervalIntegrable (fun x ↦ |ψ' x|) volume a b :=
    ((isConvexNullDecay_antitoneOn_abs_deriv hψ).mono
      (uIcc_subset_Ici_of_le ha hab)).intervalIntegrable
  have hc : ContinuousOn (fun x ↦ (ψ x)⁻¹) (uIcc a b) :=
    ((isConvexNullDecay_continuousOn hψ).mono (uIcc_subset_Ici_of_le ha hab)).inv₀
      (fun x hx ↦ (hψ.1 x (uIcc_subset_Ici_of_le ha hab hx)).ne')
  simpa [div_eq_mul_inv] using hm.mul_continuousOn hc

/-- Fundamental theorem of calculus for $\psi'/\psi$ on $[a, b] \subseteq [t_0, \infty)$. -/
theorem integral_deriv_div_self {ψ ψ' : ℝ → ℝ} {t₀ a b : ℝ}
    (hpos : ∀ t ≥ 1, 0 < ψ t) (ht₀1 : 1 ≤ t₀)
    (hconv : ConvexOn ℝ (Ici t₀) ψ)
    (hderiv : ∀ t ≥ t₀, HasDerivWithinAt ψ (ψ' t) (Ici t) t)
    (ha : t₀ ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, (ψ' x / ψ x) = Real.log (ψ b) - Real.log (ψ a) := by
  have hcont : ContinuousOn (fun x ↦ Real.log (ψ x)) (Icc a b) :=
    Real.continuousOn_log.comp
      ((convex_continuousOn hconv hderiv).mono (Icc_subset_Ici_of_le ha))
      (fun x hx ↦ (hpos x (ht₀1.trans (ha.trans hx.1))).ne')
  have hder : ∀ x ∈ Ioo a b,
      HasDerivWithinAt (fun t ↦ Real.log (ψ t)) (ψ' x / ψ x) (Ioi x) x := by
    intro x hx
    have hlog := Real.hasDerivAt_log (hpos x (ht₀1.trans (ha.trans hx.1.le))).ne'
    have hcomp := hlog.comp_hasDerivWithinAt x
      ((hderiv x (ha.trans hx.1.le)).mono Ioi_subset_Ici_self)
    convert hcomp using 1
    · funext y; rfl
    · ring
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont hder
    (intervalIntegrable_deriv_div_self hpos ht₀1 hconv hderiv ha hab)

/-- Logarithmic derivative integral identity on $[a, b] \subseteq [1, \infty)$ for convex
null-decay functions: $\int_a^b |\psi'(x)|/\psi(x)\,\mathrm{d}x = \log \psi(a) - \log \psi(b)$. -/
theorem isConvexNullDecay_integral_abs_deriv_div_self {ψ ψ' : ℝ → ℝ}
    (hψ : IsConvexNullDecay ψ ψ') {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, (|ψ' x| / ψ x) = Real.log (ψ a) - Real.log (ψ b) := by
  have hftc := integral_deriv_div_self hψ.1 le_rfl hψ.2.1 hψ.2.2.2 ha hab
  have heq : EqOn (fun x ↦ |ψ' x| / ψ x) (fun x ↦ -(ψ' x / ψ x)) (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    dsimp only
    rw [abs_of_neg (isConvexNullDecay_deriv_neg hψ (ha.trans hx.1)), neg_div]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg, hftc]
  ring

/-- Exponential lower comparison on $[a, b] \subseteq [1, \infty)$: if
$\psi(x) / |\psi'(x)| \ge c > 0$ on $[a, b]$, then $\psi(b) \ge \exp(-(b - a)/c)\,\psi(a)$. -/
theorem isConvexNullDecay_le_exp_of_ratio_ge {ψ ψ' : ℝ → ℝ}
    (hψ : IsConvexNullDecay ψ ψ') {a b c : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hc : 0 < c)
    (hratio : ∀ x ∈ Icc a b, c ≤ ψ x / |ψ' x|) :
    Real.exp (-(b - a) / c) * ψ a ≤ ψ b := by
  have hint : ∫ x in a..b, (|ψ' x| / ψ x) ≤ (b - a) / c := by
    calc ∫ x in a..b, (|ψ' x| / ψ x) ≤ ∫ _ in a..b, c⁻¹ :=
          intervalIntegral.integral_mono_on hab
            (intervalIntegrable_abs_deriv_div_self hψ ha hab) intervalIntegrable_const
            (fun x hx ↦ by
              have hx1 : 1 ≤ x := ha.trans hx.1
              have hψx : 0 < ψ x := hψ.1 x hx1
              have hdx : 0 < |ψ' x| := abs_pos.mpr (isConvexNullDecay_deriv_neg hψ hx1).ne
              have h1 := hratio x hx
              rw [le_div_iff₀ hdx] at h1
              rw [div_le_iff₀ hψx]
              calc |ψ' x| = c⁻¹ * (c * |ψ' x|) := by field_simp [hc.ne']
                _ ≤ c⁻¹ * ψ x := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc.le))
      _ = (b - a) / c := by simp [div_eq_mul_inv]
  rw [isConvexNullDecay_integral_abs_deriv_div_self hψ ha hab] at hint
  have hexp := Real.exp_le_exp.mpr (show Real.log (ψ a) - (b - a) / c ≤ Real.log (ψ b) by linarith)
  rw [Real.exp_sub, Real.exp_log (hψ.1 a ha), Real.exp_log (hψ.1 b (ha.trans hab)),
    div_le_iff₀ (Real.exp_pos _)] at hexp
  calc Real.exp (-(b - a) / c) * ψ a = (Real.exp ((b - a) / c))⁻¹ * ψ a := by
        rw [← Real.exp_neg]; ring_nf
    _ ≤ ψ b := by rw [inv_mul_le_iff₀ (Real.exp_pos _)]; linarith

/-- Exponential upper comparison on $[a, b] \subseteq [1, \infty)$: if
$\psi(x) / |\psi'(x)| \le c$ on $[a, b]$ with $c > 0$, then
$\psi(b) \le \exp(-(b - a)/c)\,\psi(a)$. -/
theorem isConvexNullDecay_exp_le_of_ratio_le {ψ ψ' : ℝ → ℝ}
    (hψ : IsConvexNullDecay ψ ψ') {a b c : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hc : 0 < c)
    (hratio : ∀ x ∈ Icc a b, ψ x / |ψ' x| ≤ c) :
    ψ b ≤ Real.exp (-(b - a) / c) * ψ a := by
  have hint : (b - a) / c ≤ ∫ x in a..b, (|ψ' x| / ψ x) := by
    calc (b - a) / c = ∫ _ in a..b, c⁻¹ := by simp [div_eq_mul_inv]
      _ ≤ ∫ x in a..b, (|ψ' x| / ψ x) :=
          intervalIntegral.integral_mono_on hab intervalIntegrable_const
            (intervalIntegrable_abs_deriv_div_self hψ ha hab)
            (fun x hx ↦ by
              have hx1 : 1 ≤ x := ha.trans hx.1
              have hψx : 0 < ψ x := hψ.1 x hx1
              have hdx : 0 < |ψ' x| := abs_pos.mpr (isConvexNullDecay_deriv_neg hψ hx1).ne
              have h1 := hratio x hx
              rw [div_le_iff₀ hdx] at h1
              rw [le_div_iff₀ hψx]
              calc c⁻¹ * ψ x ≤ c⁻¹ * (c * |ψ' x|) :=
                    mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
                _ = |ψ' x| := by field_simp [hc.ne'])
  rw [isConvexNullDecay_integral_abs_deriv_div_self hψ ha hab] at hint
  have hexp := Real.exp_le_exp.mpr (show Real.log (ψ b) ≤ Real.log (ψ a) - (b - a) / c by linarith)
  rw [Real.exp_sub, Real.exp_log (hψ.1 b (ha.trans hab)), Real.exp_log (hψ.1 a ha),
    le_div_iff₀ (Real.exp_pos _)] at hexp
  calc ψ b ≤ (Real.exp ((b - a) / c))⁻¹ * ψ a := by
        rw [le_inv_mul_iff₀ (Real.exp_pos _)]; linarith
    _ = Real.exp (-(b - a) / c) * ψ a := by rw [← Real.exp_neg]; ring_nf

private lemma subExp_or_exp_nullDecay {ψ ψ' : ℝ → ℝ}
    (hψ : IsSubExpConvexDecay ψ ψ' ∨ IsExpConvexDecay ψ ψ') : IsConvexNullDecay ψ ψ' :=
  hψ.elim (fun h ↦ h.1) (fun h ↦ h.1)

private lemma subExp_or_exp_ratio_lower_bound {ψ ψ' : ℝ → ℝ}
    (hψ : IsSubExpConvexDecay ψ ψ' ∨ IsExpConvexDecay ψ ψ') :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ t ≥ 1, c₀ ≤ ψ t / |ψ' t| := by
  rcases hψ with hsub | hexp
  · exact ⟨ψ 1 / |ψ' 1|, div_pos (hsub.1.1 1 le_rfl)
      (abs_pos.mpr (isConvexNullDecay_deriv_neg hsub.1 le_rfl).ne), fun t ht ↦
      hsub.2.2.2.1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht⟩
  · obtain ⟨K₄, _, hK₄, _, hbound⟩ := hexp.2.2.2
    exact ⟨K₄, hK₄, fun t ht ↦ (hbound t ht).1⟩

/-! ### 5. Shift Equivalence, Stepanets Half-Level Shift, and Super-Exponential Ratio -/

/-- Shift and scaling equivalence for sub-exponential and exponential convex null-decay
functions: for $d \ge 1$ and $c > 0$, $\psi((t + c)^{1/d}) \asymp \psi(t^{1/d})$ on
$[1, \infty)$ and $(\psi / |\psi'|)((c t)^{1/d}) \asymp (\psi / |\psi'|)(t^{1/d})$ on
$[\max(1, c^{-1}), \infty)$. -/
theorem subExp_shift_asymp {ψ ψ' : ℝ → ℝ}
    (hψ : IsSubExpConvexDecay ψ ψ' ∨ IsExpConvexDecay ψ ψ')
    {d c : ℝ} (hd : 1 ≤ d) (hc : 0 < c) :
    IsAsympOrderOn (fun t ↦ ψ ((t + c) ^ (1 / d))) (fun t ↦ ψ (t ^ (1 / d))) 1 ∧
      IsAsympOrderOn (fun t ↦ ψ ((c * t) ^ (1 / d)) / |ψ' ((c * t) ^ (1 / d))|)
        (fun t ↦ ψ (t ^ (1 / d)) / |ψ' (t ^ (1 / d))|) (max 1 (1 / c)) := by
  have hnull := subExp_or_exp_nullDecay hψ
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have h1d0 : 0 < 1 / d := div_pos zero_lt_one hd0
  have h1d1 : 1 / d ≤ 1 := (div_le_one hd0).mpr hd
  obtain ⟨c₀, hc₀, hratio⟩ := subExp_or_exp_ratio_lower_bound hψ
  refine ⟨?_, ?_⟩
  · refine ⟨Real.exp (-(c ^ (1 / d)) / c₀), 1, Real.exp_pos _,
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (Real.rpow_nonneg hc.le _)) hc₀.le), fun t ht ↦ ?_⟩
    have ht0 : 0 < t := by linarith
    have hu1 : 1 ≤ t ^ (1 / d) := Real.one_le_rpow ht h1d0.le
    have huv : t ^ (1 / d) ≤ (t + c) ^ (1 / d) :=
      Real.rpow_le_rpow ht0.le (by linarith) h1d0.le
    have hv_sub : (t + c) ^ (1 / d) - t ^ (1 / d) ≤ c ^ (1 / d) := by
      have := Real.rpow_add_le_add_rpow ht0.le hc.le h1d0.le h1d1
      linarith
    refine ⟨?_, ?_⟩
    · calc Real.exp (-(c ^ (1 / d)) / c₀) * ψ (t ^ (1 / d))
          ≤ Real.exp (-((t + c) ^ (1 / d) - t ^ (1 / d)) / c₀) * ψ (t ^ (1 / d)) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
              (div_le_div_of_nonneg_right (neg_le_neg hv_sub) hc₀.le)) (hnull.1 _ hu1).le
        _ ≤ ψ ((t + c) ^ (1 / d)) :=
            isConvexNullDecay_le_exp_of_ratio_ge hnull hu1 huv hc₀
              (fun x hx ↦ hratio x (hu1.trans hx.1))
    · rw [one_mul]
      exact isConvexNullDecay_antitoneOn hnull (mem_Ici.mpr hu1)
        (mem_Ici.mpr (hu1.trans huv)) huv
  · set α : ℝ := c ^ (1 / d)
    have hα : 0 < α := Real.rpow_pos_of_pos hc _
    rcases hψ with hsub | hexp
    · refine ⟨min α 1, max α 1, lt_min hα zero_lt_one, min_le_max, fun t ht ↦ ?_⟩
      dsimp only
      have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
      have hct1 : 1 ≤ c * t := by
        have h1 : 1 / c ≤ t := le_trans (le_max_right _ _) ht
        rw [div_le_iff₀ hc] at h1; linarith
      have hu1 : 1 ≤ t ^ (1 / d) := Real.one_le_rpow ht1 h1d0.le
      have hcu1 : 1 ≤ (c * t) ^ (1 / d) := Real.one_le_rpow hct1 h1d0.le
      have hmul_eq : (c * t) ^ (1 / d) = α * t ^ (1 / d) := Real.mul_rpow hc.le (by linarith)
      have hu0 : 0 < t ^ (1 / d) := by linarith
      have hcu0 : 0 < α * t ^ (1 / d) := mul_pos hα hu0
      have hru : 0 < ψ (t ^ (1 / d)) / |ψ' (t ^ (1 / d))| :=
        div_pos (hnull.1 _ hu1) (abs_pos.mpr (isConvexNullDecay_deriv_neg hnull hu1).ne)
      have hscale : ∀ u v : ℝ, 1 ≤ u → u ≤ v →
          ψ u / |ψ' u| ≤ ψ v / |ψ' v| ∧ ψ v / |ψ' v| ≤ (v / u) * (ψ u / |ψ' u|) := by
        intro u v hu huv
        have hu' : 0 < u := by linarith
        have hv' : 0 < v := by linarith
        have hanti := hsub.2.1 (mem_Ici.mpr hu) (mem_Ici.mpr (hu.trans huv)) huv
        simp only [decayElasticity_apply, div_mul_eq_div_div_swap] at hanti
        rw [div_le_div_iff₀ hv' hu'] at hanti
        refine ⟨hsub.2.2.2.1 (mem_Ici.mpr hu) (mem_Ici.mpr (hu.trans huv)) huv, ?_⟩
        rw [div_mul_eq_mul_div, le_div_iff₀ hu']
        linarith
      rcases le_or_gt 1 α with hα1 | hα1
      · have hle : t ^ (1 / d) ≤ (c * t) ^ (1 / d) := by rw [hmul_eq]; nlinarith
        obtain ⟨hlb, hub⟩ := hscale _ _ hu1 hle
        rw [hmul_eq, mul_div_cancel_right₀ _ hu0.ne', ← hmul_eq] at hub
        exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hru.le).trans (by linarith),
          hub.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hru.le)⟩
      · have hle : (c * t) ^ (1 / d) ≤ t ^ (1 / d) := by rw [hmul_eq]; nlinarith
        obtain ⟨hlb, hub⟩ := hscale _ _ hcu1 hle
        rw [hmul_eq, div_mul_eq_mul_div, le_div_iff₀ hcu0, ← hmul_eq] at hub
        have hlb' : α * (ψ (t ^ (1 / d)) / |ψ' (t ^ (1 / d))|) ≤
            ψ ((c * t) ^ (1 / d)) / |ψ' ((c * t) ^ (1 / d))| := by
          rw [← mul_le_mul_iff_of_pos_right hu0]
          calc α * (ψ (t ^ (1 / d)) / |ψ' (t ^ (1 / d))|) * t ^ (1 / d)
              = ψ (t ^ (1 / d)) / |ψ' (t ^ (1 / d))| * (c * t) ^ (1 / d) := by rw [hmul_eq]; ring
            _ ≤ t ^ (1 / d) * (ψ ((c * t) ^ (1 / d)) / |ψ' ((c * t) ^ (1 / d))|) := hub
            _ = ψ ((c * t) ^ (1 / d)) / |ψ' ((c * t) ^ (1 / d))| * t ^ (1 / d) := by ring
        have hub' : ψ ((c * t) ^ (1 / d)) / |ψ' ((c * t) ^ (1 / d))| ≤
            max α 1 * (ψ (t ^ (1 / d)) / |ψ' (t ^ (1 / d))|) :=
          calc ψ ((c * t) ^ (1 / d)) / |ψ' ((c * t) ^ (1 / d))|
              ≤ ψ (t ^ (1 / d)) / |ψ' (t ^ (1 / d))| := hlb
            _ = 1 * (ψ (t ^ (1 / d)) / |ψ' (t ^ (1 / d))|) := (one_mul _).symm
            _ ≤ max α 1 * (ψ (t ^ (1 / d)) / |ψ' (t ^ (1 / d))|) :=
                mul_le_mul_of_nonneg_right (le_max_right α 1) hru.le
        exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hru.le).trans hlb', hub'⟩
    · obtain ⟨K₄, K₅, hK₄, hK₄₅, hbound⟩ := hexp.2.2.2
      have hK₅ : 0 < K₅ := lt_of_lt_of_le hK₄ hK₄₅
      refine ⟨K₄ / K₅, K₅ / K₄, div_pos hK₄ hK₅, ?_, fun t ht ↦ ?_⟩
      · rw [div_le_div_iff₀ hK₅ hK₄]; nlinarith
      · dsimp only
        have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
        have hct1 : 1 ≤ c * t := by
          have h1 : 1 / c ≤ t := le_trans (le_max_right _ _) ht
          rw [div_le_iff₀ hc] at h1; linarith
        obtain ⟨h1, h2⟩ := hbound _ (Real.one_le_rpow hct1 h1d0.le)
        obtain ⟨h3, h4⟩ := hbound _ (Real.one_le_rpow ht1 h1d0.le)
        refine ⟨?_, ?_⟩
        · rw [div_mul_eq_mul_div, div_le_iff₀ hK₅]
          nlinarith [mul_le_mul_of_nonneg_left h4 hK₄.le, mul_le_mul_of_nonneg_right h1 hK₅.le]
        · rw [div_mul_eq_mul_div, le_div_iff₀ hK₄]
          nlinarith [mul_le_mul_of_nonneg_right h2 hK₄.le, mul_le_mul_of_nonneg_left h3 hK₅.le]

/-- Defining property of the Stepanets half-level point: for every convex null-decay function
$\psi$ and $t \ge 1$, one has $t < u(t)$ and $\psi(u(t)) = \psi(t)/2$. -/
theorem halfLevelPoint_spec {ψ ψ' : ℝ → ℝ} (hψ : IsConvexNullDecay ψ ψ')
    {t : ℝ} (ht : 1 ≤ t) :
    t < halfLevelPoint ψ t ∧ ψ (halfLevelPoint ψ t) = ψ t / 2 := by
  set S : Set ℝ := {u : ℝ | 1 ≤ u ∧ ψ t / 2 ≤ ψ u}
  have htS : t ∈ S := ⟨ht, by linarith [hψ.1 t ht]⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hψ.2.2.1.eventually (gt_mem_nhds (half_pos (hψ.1 t ht))))
  have hbdd : BddAbove S := by
    refine ⟨max M 1, fun u hu ↦ ?_⟩
    by_contra! hgt
    linarith [hM u (le_trans (le_max_left _ _) hgt.le), hu.2]
  have hu1 : 1 ≤ halfLevelPoint ψ t := ht.trans (le_csSup hbdd htS)
  have hge : ψ t / 2 ≤ ψ (halfLevelPoint ψ t) :=
    ((isClosed_Ici.isClosed_le continuousOn_const
      (isConvexNullDecay_continuousOn hψ)).csSup_mem ⟨t, htS⟩ hbdd).2
  have hle : ψ (halfLevelPoint ψ t) ≤ ψ t / 2 := by
    have hcont : ContinuousWithinAt ψ (Ioi (halfLevelPoint ψ t)) (halfLevelPoint ψ t) :=
      ((isConvexNullDecay_continuousOn hψ) (halfLevelPoint ψ t) (mem_Ici.mpr hu1)).mono
        (Ioi_subset_Ici hu1)
    refine le_of_tendsto hcont ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    by_contra! hgt
    exact notMem_of_csSup_lt hu hbdd ⟨hu1.trans (le_of_lt hu), hgt.le⟩
  have heq : ψ (halfLevelPoint ψ t) = ψ t / 2 := le_antisymm hle hge
  refine ⟨?_, heq⟩
  by_contra! hle_t
  have hanti := isConvexNullDecay_antitoneOn hψ (mem_Ici.mpr hu1) (mem_Ici.mpr ht) hle_t
  linarith [hψ.1 t ht]

private lemma halfLevelPoint_sub_lower_bound {ψ ψ' : ℝ → ℝ} (hψ : IsConvexNullDecay ψ ψ')
    {t : ℝ} (ht : 1 ≤ t) :
    (1 / 2) * (ψ t / |ψ' t|) ≤ halfLevelPoint ψ t - t := by
  obtain ⟨hgt, heq⟩ := halfLevelPoint_spec hψ ht
  obtain ⟨h1, _⟩ := convex_slope_deriv_bounds hψ.2.1 hψ.2.2.2 ht hgt
  have hneg := isConvexNullDecay_deriv_neg hψ ht
  rw [le_div_iff₀ (sub_pos.mpr hgt), heq] at h1
  have hrew : (1 / 2) * (ψ t / |ψ' t|) = (-ψ t / 2) / ψ' t := by rw [abs_of_neg hneg]; ring
  rw [hrew, div_le_iff_of_neg hneg]
  linarith

private lemma halfLevelPoint_sub_le_of_ratio_le {ψ ψ' : ℝ → ℝ} (hnull : IsConvexNullDecay ψ ψ')
    {t c : ℝ} (ht : 1 ≤ t) (hc : 0 < c)
    (hratio : ∀ x ∈ Icc t (halfLevelPoint ψ t), ψ x / |ψ' x| ≤ c) :
    halfLevelPoint ψ t - t ≤ Real.log 2 * c := by
  obtain ⟨hgt, heq⟩ := halfLevelPoint_spec hnull ht
  have hψt : 0 < ψ t := hnull.1 t ht
  have hexp_le := isConvexNullDecay_exp_le_of_ratio_le hnull ht hgt.le hc hratio
  rw [heq] at hexp_le
  have hlog := Real.log_le_log (half_pos hψt) hexp_le
  rw [Real.log_mul (Real.exp_pos _).ne' hψt.ne', Real.log_exp,
    Real.log_div hψt.ne' two_ne_zero, neg_div] at hlog
  have h1 : (halfLevelPoint ψ t - t) / c ≤ Real.log 2 := by linarith
  rwa [div_le_iff₀ hc] at h1

private lemma subExp_halfLevelPoint_le_mul {ψ ψ' : ℝ → ℝ} (hsub : IsSubExpConvexDecay ψ ψ')
    {t : ℝ} (ht : 1 ≤ t) :
    halfLevelPoint ψ t ≤ Real.exp (Real.log 2 * decayElasticity ψ ψ' 1) * t := by
  have hnull := hsub.1
  obtain ⟨hgt, heq⟩ := halfLevelPoint_spec hnull ht
  have ht0 : 0 < t := by linarith
  have hu0 : 0 < halfLevelPoint ψ t := by linarith
  have hψt : 0 < ψ t := hnull.1 t ht
  have hdt : 0 < |ψ' t| := abs_pos.mpr (isConvexNullDecay_deriv_neg hnull ht).ne
  have hrt : 0 < ψ t / |ψ' t| := div_pos hψt hdt
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume t (halfLevelPoint ψ t) :=
    (continuousOn_inv₀.mono (fun x hx ↦ by
      rw [uIcc_of_le hgt.le] at hx; change x ≠ 0; linarith [hx.1])).intervalIntegrable
  have hftc : ∫ x in t..(halfLevelPoint ψ t), x⁻¹ =
      Real.log (halfLevelPoint ψ t) - Real.log t :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hgt.le
      (Real.continuousOn_log.mono fun x hx ↦ by change x ≠ 0; linarith [hx.1])
      (fun x hx ↦ (Real.hasDerivAt_log (by linarith [hx.1])).hasDerivWithinAt) hint1
  have hmono_int : (t / (ψ t / |ψ' t|)) * ∫ x in t..(halfLevelPoint ψ t), x⁻¹ ≤
      ∫ x in t..(halfLevelPoint ψ t), (|ψ' x| / ψ x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hgt.le (hint1.const_mul _)
      (intervalIntegrable_abs_deriv_div_self hnull ht hgt.le) (fun x hx ↦ ?_)
    have hx0 : 0 < x := by linarith [hx.1]
    have hψx : 0 < ψ x := hnull.1 x (ht.trans hx.1)
    have hdx : 0 < |ψ' x| := abs_pos.mpr (isConvexNullDecay_deriv_neg hnull (ht.trans hx.1)).ne
    have h1 := hsub.2.1 (mem_Ici.mpr ht) (mem_Ici.mpr (ht.trans hx.1)) hx.1
    simp only [decayElasticity_apply, div_mul_eq_div_div_swap] at h1
    rw [div_le_div_iff₀ hx0 ht0] at h1
    rw [le_div_iff₀ hψx]
    have h2 : ψ x * t ≤ ψ t / |ψ' t| * x * |ψ' x| := by
      calc ψ x * t = ψ x / |ψ' x| * t * |ψ' x| := by field_simp [hdx.ne']
        _ ≤ ψ t / |ψ' t| * x * |ψ' x| := mul_le_mul_of_nonneg_right h1 hdx.le
    calc t / (ψ t / |ψ' t|) * x⁻¹ * ψ x
        = (ψ t / |ψ' t|)⁻¹ * x⁻¹ * (ψ x * t) := by ring
      _ ≤ (ψ t / |ψ' t|)⁻¹ * x⁻¹ * (ψ t / |ψ' t| * x * |ψ' x|) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = |ψ' x| := by field_simp [hrt.ne', hx0.ne']
  rw [hftc, isConvexNullDecay_integral_abs_deriv_div_self hnull ht hgt.le, heq,
    Real.log_div hψt.ne' two_ne_zero, sub_sub_cancel] at hmono_int
  have hel1 : decayElasticity ψ ψ' t ≤ decayElasticity ψ ψ' 1 :=
    hsub.2.1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hlog_u : Real.log (halfLevelPoint ψ t / t) ≤ Real.log 2 * decayElasticity ψ ψ' 1 := by
    rw [Real.log_div hu0.ne' ht0.ne']
    have hmul : Real.log (halfLevelPoint ψ t) - Real.log t ≤
        Real.log 2 * (ψ t / |ψ' t| / t) := by
      rw [← mul_le_mul_iff_of_pos_left (div_pos ht0 hrt)]
      calc (t / (ψ t / |ψ' t|)) * (Real.log (halfLevelPoint ψ t) - Real.log t)
          ≤ Real.log 2 := hmono_int
        _ = (t / (ψ t / |ψ' t|)) * (Real.log 2 * (ψ t / |ψ' t| / t)) := by
            field_simp [ht0.ne', hrt.ne']
    have hel_eq : ψ t / |ψ' t| / t = decayElasticity ψ ψ' t := by
      rw [decayElasticity_apply, div_mul_eq_div_div_swap]
    rw [hel_eq] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left hel1 (Real.log_nonneg one_le_two))
  have hexp := Real.exp_le_exp.mpr hlog_u
  rwa [Real.exp_log (div_pos hu0 ht0), div_le_iff₀ ht0] at hexp

/-- Stepanets half-level shift equivalence: for any sub-exponential, exponential, or
super-exponential convex null-decay function $\psi$, the step $u(t) - t$ has the exact
asymptotic order of $\psi(t) / |\psi'(t)|$ on $[1, \infty)$, and $u(u(t)) - u(t) \asymp u(t) - t$
on $[1, \infty)$. -/
theorem halfLevelPoint_sub_asymp {ψ ψ' : ℝ → ℝ}
    (hψ : IsSubExpConvexDecay ψ ψ' ∨ IsExpConvexDecay ψ ψ' ∨ IsSuperExpConvexDecay ψ ψ') :
    IsAsympOrderOn (fun t ↦ halfLevelPoint ψ t - t) (fun t ↦ ψ t / |ψ' t|) 1 ∧
      IsAsympOrderOn (fun t ↦ halfLevelPoint ψ (halfLevelPoint ψ t) - halfLevelPoint ψ t)
        (fun t ↦ halfLevelPoint ψ t - t) 1 := by
  have hnull : IsConvexNullDecay ψ ψ' :=
    hψ.elim (fun h ↦ h.1) (fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1))
  have hratio_asymp :
      IsAsympOrderOn (fun t ↦ ψ (halfLevelPoint ψ t) / |ψ' (halfLevelPoint ψ t)|)
        (fun t ↦ ψ t / |ψ' t|) 1 := by
    rcases hψ with hsub | hexp | hsuper
    · set M : ℝ := Real.exp (Real.log 2 * decayElasticity ψ ψ' 1)
      have hM : 1 ≤ M := Real.one_le_exp (mul_nonneg (Real.log_nonneg one_le_two)
        (div_nonneg (hnull.1 1 le_rfl).le (mul_nonneg zero_le_one (abs_nonneg _))))
      refine ⟨1, M, zero_lt_one, hM, fun t ht ↦ ?_⟩
      obtain ⟨hgt, _⟩ := halfLevelPoint_spec hnull ht
      have hu1 : 1 ≤ halfLevelPoint ψ t := ht.trans hgt.le
      have ht0 : 0 < t := by linarith
      have hu0 : 0 < halfLevelPoint ψ t := by linarith
      have hrt : 0 < ψ t / |ψ' t| := div_pos (hnull.1 t ht)
        (abs_pos.mpr (isConvexNullDecay_deriv_neg hnull ht).ne)
      refine ⟨?_, ?_⟩
      · rw [one_mul]; exact hsub.2.2.2.1 (mem_Ici.mpr ht) (mem_Ici.mpr hu1) hgt.le
      · have h1 := hsub.2.1 (mem_Ici.mpr ht) (mem_Ici.mpr hu1) hgt.le
        simp only [decayElasticity_apply, div_mul_eq_div_div_swap] at h1
        rw [div_le_div_iff₀ hu0 ht0] at h1
        rw [← mul_le_mul_iff_of_pos_right ht0]
        calc ψ (halfLevelPoint ψ t) / |ψ' (halfLevelPoint ψ t)| * t
            ≤ ψ t / |ψ' t| * halfLevelPoint ψ t := h1
          _ ≤ ψ t / |ψ' t| * (M * t) :=
              mul_le_mul_of_nonneg_left (subExp_halfLevelPoint_le_mul hsub ht) hrt.le
          _ = M * (ψ t / |ψ' t|) * t := by ring
    · obtain ⟨K₄, K₅, hK₄, hK₄₅, hbound⟩ := hexp.2.2.2
      have hK₅ : 0 < K₅ := lt_of_lt_of_le hK₄ hK₄₅
      refine ⟨K₄ / K₅, K₅ / K₄, div_pos hK₄ hK₅, ?_, fun t ht ↦ ?_⟩
      · rw [div_le_div_iff₀ hK₅ hK₄]; nlinarith
      · dsimp only
        obtain ⟨hgt, _⟩ := halfLevelPoint_spec hnull ht
        obtain ⟨h1, h2⟩ := hbound _ (ht.trans hgt.le)
        obtain ⟨h3, h4⟩ := hbound t ht
        refine ⟨?_, ?_⟩
        · rw [div_mul_eq_mul_div, div_le_iff₀ hK₅]
          nlinarith [mul_le_mul_of_nonneg_left h4 hK₄.le, mul_le_mul_of_nonneg_right h1 hK₅.le]
        · rw [div_mul_eq_mul_div, le_div_iff₀ hK₄]
          nlinarith [mul_le_mul_of_nonneg_right h2 hK₄.le, mul_le_mul_of_nonneg_left h3 hK₅.le]
    · refine ⟨1 / 2, 1, by norm_num, by norm_num, fun t ht ↦ ?_⟩
      obtain ⟨hgt, heq⟩ := halfLevelPoint_spec hnull ht
      have hu1 : 1 ≤ halfLevelPoint ψ t := ht.trans hgt.le
      have hdu : 0 < |ψ' (halfLevelPoint ψ t)| :=
        abs_pos.mpr (isConvexNullDecay_deriv_neg hnull hu1).ne
      have hd_le : |ψ' (halfLevelPoint ψ t)| ≤ |ψ' t| :=
        isConvexNullDecay_antitoneOn_abs_deriv hnull (mem_Ici.mpr ht) (mem_Ici.mpr hu1) hgt.le
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [heq, div_div, one_div_mul_eq_div, div_div, mul_comm (|ψ' t|) 2]
        exact div_le_div_of_nonneg_left (hnull.1 t ht).le (mul_pos zero_lt_two hdu)
          (mul_le_mul_of_nonneg_left hd_le zero_le_two)
      · rw [one_mul]
        exact hsuper.2.1 (mem_Ici.mpr ht) (mem_Ici.mpr hu1) hgt.le
  have hmain : IsAsympOrderOn (fun t ↦ halfLevelPoint ψ t - t) (fun t ↦ ψ t / |ψ' t|) 1 := by
    rcases hψ with hsub | hexp | hsuper
    · set M : ℝ := Real.exp (Real.log 2 * decayElasticity ψ ψ' 1)
      have hM : 1 ≤ M := Real.one_le_exp (mul_nonneg (Real.log_nonneg one_le_two)
        (div_nonneg (hnull.1 1 le_rfl).le (mul_nonneg zero_le_one (abs_nonneg _))))
      refine ⟨1 / 2, M * Real.log 2, by norm_num, by nlinarith [half_le_log_two], fun t ht ↦ ?_⟩
      have ht0 : 0 < t := by linarith
      have hrt : 0 < ψ t / |ψ' t| := div_pos (hnull.1 t ht)
        (abs_pos.mpr (isConvexNullDecay_deriv_neg hnull ht).ne)
      have hsub_le := halfLevelPoint_sub_le_of_ratio_le hnull ht (mul_pos (by positivity) hrt)
        (fun x hx ↦ by
          have h1 := hsub.2.1 (mem_Ici.mpr ht) (mem_Ici.mpr (ht.trans hx.1)) hx.1
          simp only [decayElasticity_apply, div_mul_eq_div_div_swap] at h1
          have hx0 : 0 < x := by linarith [hx.1]
          rw [div_le_div_iff₀ hx0 ht0] at h1
          rw [← mul_le_mul_iff_of_pos_right ht0]
          calc ψ x / |ψ' x| * t ≤ ψ t / |ψ' t| * x := h1
            _ ≤ ψ t / |ψ' t| * (halfLevelPoint ψ t) := mul_le_mul_of_nonneg_left hx.2 hrt.le
            _ ≤ ψ t / |ψ' t| * (M * t) :=
                mul_le_mul_of_nonneg_left (subExp_halfLevelPoint_le_mul hsub ht) hrt.le
            _ = M * (ψ t / |ψ' t|) * t := by ring)
      exact ⟨halfLevelPoint_sub_lower_bound hnull ht, by linarith⟩
    · obtain ⟨K₄, K₅, hK₄, hK₄₅, hbound⟩ := hexp.2.2.2
      have hK₅ : 0 < K₅ := lt_of_lt_of_le hK₄ hK₄₅
      refine ⟨1 / 2, K₅ * Real.log 2 / K₄, by norm_num, ?_, fun t ht ↦ ?_⟩
      · rw [le_div_iff₀ hK₄]; nlinarith [half_le_log_two]
      · dsimp only
        have hsub_le := halfLevelPoint_sub_le_of_ratio_le hnull ht hK₅
          (fun x hx ↦ (hbound x (ht.trans hx.1)).2)
        have hrt_ge : K₄ ≤ ψ t / |ψ' t| := (hbound t ht).1
        refine ⟨halfLevelPoint_sub_lower_bound hnull ht, ?_⟩
        rw [div_mul_eq_mul_div, le_div_iff₀ hK₄]
        have hlog2 : 0 ≤ K₅ * Real.log 2 := mul_nonneg hK₅.le (Real.log_nonneg one_le_two)
        nlinarith [mul_le_mul_of_nonneg_left hrt_ge hlog2]
    · refine ⟨1 / 2, Real.log 2, by norm_num, half_le_log_two, fun t ht ↦ ?_⟩
      have hrt : 0 < ψ t / |ψ' t| := div_pos (hnull.1 t ht)
        (abs_pos.mpr (isConvexNullDecay_deriv_neg hnull ht).ne)
      exact ⟨halfLevelPoint_sub_lower_bound hnull ht,
        halfLevelPoint_sub_le_of_ratio_le hnull ht hrt
          (fun x hx ↦ hsuper.2.1 (mem_Ici.mpr ht) (mem_Ici.mpr (ht.trans hx.1)) hx.1)⟩
  refine ⟨hmain, ?_⟩
  have ⟨K₁, K₂, hK₁, hK₁₂, hbound⟩ := hmain
  have hcomp : IsAsympOrderOn (fun t ↦ halfLevelPoint ψ (halfLevelPoint ψ t) - halfLevelPoint ψ t)
      (fun t ↦ ψ (halfLevelPoint ψ t) / |ψ' (halfLevelPoint ψ t)|) 1 := by
    refine ⟨K₁, K₂, hK₁, hK₁₂, fun t ht ↦ ?_⟩
    obtain ⟨hgt, _⟩ := halfLevelPoint_spec hnull ht
    exact hbound (halfLevelPoint ψ t) (ht.trans hgt.le)
  exact isAsympOrderOn_trans (isAsympOrderOn_trans hcomp hratio_asymp)
    (isAsympOrderOn_symm hmain)

/-- Super-exponential ratio criterion: for a super-exponential convex null-decay function
$\psi$ and $\beta \ge 0$, $\lim_{t \to \infty} t^\beta \psi(t + 1) / \psi(t) = 0$ if and only
if $\lim_{t \to \infty} (|\psi'(t)| / \psi(t) - \beta \log t) = +\infty$. -/
theorem superExp_ratio_tendsto_zero_iff {ψ ψ' : ℝ → ℝ}
    (hψ : IsSuperExpConvexDecay ψ ψ') {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun t ↦ t ^ β * ψ (t + 1) / ψ t) atTop (nhds 0) ↔
      Tendsto (fun t ↦ |ψ' t| / ψ t - β * Real.log t) atTop atTop := by
  have hnull := hψ.1
  have hq_mono : MonotoneOn (fun t ↦ |ψ' t| / ψ t) (Ici 1) := by
    intro x hx y hy hxy
    have h1 := hψ.2.1 hx hy hxy
    have hψx : 0 < ψ x := hnull.1 x (mem_Ici.mp hx)
    have hψy : 0 < ψ y := hnull.1 y (mem_Ici.mp hy)
    have hdx : 0 < |ψ' x| := abs_pos.mpr (isConvexNullDecay_deriv_neg hnull (mem_Ici.mp hx)).ne
    have hdy : 0 < |ψ' y| := abs_pos.mpr (isConvexNullDecay_deriv_neg hnull (mem_Ici.mp hy)).ne
    rw [div_le_div_iff₀ hdy hdx] at h1
    rw [div_le_div_iff₀ hψx hψy]
    linarith
  have hsand : ∀ t ≥ (1 : ℝ),
      |ψ' t| / ψ t - β * Real.log t ≤
        Real.log (ψ t) - Real.log (ψ (t + 1)) - β * Real.log t ∧
      Real.log (ψ t) - Real.log (ψ (t + 1)) - β * Real.log t ≤
        (|ψ' (t + 1)| / ψ (t + 1) - β * Real.log (t + 1)) + β := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hint := intervalIntegrable_abs_deriv_div_self hnull ht (by linarith : t ≤ t + 1)
    have hftc := isConvexNullDecay_integral_abs_deriv_div_self hnull ht (by linarith : t ≤ t + 1)
    have hlow : |ψ' t| / ψ t ≤ Real.log (ψ t) - Real.log (ψ (t + 1)) := by
      rw [← hftc]
      calc |ψ' t| / ψ t = ∫ _ in t..(t + 1), (|ψ' t| / ψ t) := by simp
        _ ≤ ∫ x in t..(t + 1), (|ψ' x| / ψ x) :=
            intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint
              (fun x hx ↦ hq_mono (mem_Ici.mpr ht) (mem_Ici.mpr (ht.trans hx.1)) hx.1)
    have hhigh : Real.log (ψ t) - Real.log (ψ (t + 1)) ≤ |ψ' (t + 1)| / ψ (t + 1) := by
      rw [← hftc]
      calc ∫ x in t..(t + 1), (|ψ' x| / ψ x) ≤ ∫ _ in t..(t + 1), (|ψ' (t + 1)| / ψ (t + 1)) :=
            intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
              (fun x hx ↦ hq_mono (mem_Ici.mpr (ht.trans hx.1))
                (mem_Ici.mpr (by linarith)) hx.2)
        _ = |ψ' (t + 1)| / ψ (t + 1) := by simp
    have hlog_step : Real.log (t + 1) - Real.log t ≤ 1 := by
      rw [← Real.log_div (by linarith) ht0.ne']
      calc Real.log ((t + 1) / t) ≤ (t + 1) / t - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / t := by field_simp [ht0.ne']; ring
        _ ≤ 1 := div_le_one_of_le₀ ht ht0.le
    exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left hlog_step hβ]⟩
  have heq_exp : ∀ t ≥ (1 : ℝ),
      t ^ β * ψ (t + 1) / ψ t =
        Real.exp (-(Real.log (ψ t) - Real.log (ψ (t + 1)) - β * Real.log t)) := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hψt : 0 < ψ t := hnull.1 t ht
    have hψt1 : 0 < ψ (t + 1) := hnull.1 (t + 1) (by linarith)
    rw [Real.rpow_def_of_pos ht0, mul_comm (Real.log t) β,
      show -(Real.log (ψ t) - Real.log (ψ (t + 1)) - β * Real.log t) =
        β * Real.log t + Real.log (ψ (t + 1)) - Real.log (ψ t) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_log hψt1, Real.exp_log hψt, mul_div_assoc]
  constructor
  · intro hlim
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (Real.exp_pos (-(B + β)))))
    refine ⟨max (M + 1) 2, fun t ht ↦ ?_⟩
    have htm1_ge1 : 1 ≤ t - 1 := by linarith [le_max_right (M + 1) 2]
    have htm1_M : M ≤ t - 1 := by linarith [le_max_left (M + 1) 2]
    have h1 := hM (t - 1) htm1_M
    rw [heq_exp (t - 1) htm1_ge1, Real.exp_lt_exp, neg_lt_neg_iff] at h1
    have h2 := (hsand (t - 1) htm1_ge1).2
    rw [sub_add_cancel] at h1 h2
    linarith
  · intro hlim
    have hlim_mid : Tendsto (fun t ↦ Real.log (ψ t) - Real.log (ψ (t + 1)) - β * Real.log t)
        atTop atTop := by
      rw [Filter.tendsto_atTop_atTop] at hlim ⊢
      intro B
      obtain ⟨M, hM⟩ := hlim B
      refine ⟨max M 1, fun t ht ↦
        (hM t (le_trans (le_max_left _ _) ht)).trans (hsand t (le_trans (le_max_right _ _) ht)).1⟩
    exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlim_mid)).congr'
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht using (heq_exp t ht).symm)

/-- Automatic super-exponential ratio decay ($\beta = 0$ specialization): for any
super-exponential convex null-decay function $\psi$,
$\lim_{t \to \infty} \psi(t + 1) / \psi(t) = 0$. -/
theorem superExp_ratio_tendsto_zero {ψ ψ' : ℝ → ℝ} (hψ : IsSuperExpConvexDecay ψ ψ') :
    Tendsto (fun t ↦ ψ (t + 1) / ψ t) atTop (nhds 0) := by
  have hlim : Tendsto (fun t ↦ |ψ' t| / ψ t - 0 * Real.log t) atTop atTop := by
    simp only [zero_mul, sub_zero]
    exact (tendsto_inv_atTop_of_tendsto_zero hψ.2.2
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht using
        div_pos (hψ.1.1 t ht) (abs_pos.mpr (isConvexNullDecay_deriv_neg hψ.1 ht).ne))).congr
      (fun t ↦ by rw [inv_div])
  exact ((superExp_ratio_tendsto_zero_iff hψ le_rfl).mpr hlim).congr (fun t ↦ by simp)

end Asymptotics
