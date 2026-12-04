module

public import PaperLib.Analysis.PDE.HyperbolicGTV.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Regular Variations and Generalized Tangent Vectors

This module develops the Bressan–Marson theory of piecewise Lipschitz profiles, regular variations,
signed jump-shift variations, first-order $L^1$ expansions, sharp uniqueness of generalized
tangent vectors (GTVs) on $\mathbb{R}$ with $N$ simple jump discontinuities, and standard Lean
axioms
sharpness obstructions (linear system wave-splitting and expansive rarefaction Lipschitz blowup).

## Main declarations

- **Piecewise Lipschitz profiles and regular variations**:
  `IsPiecewiseLipschitzWithJumps`, `IsRegularVariation`,
  `IsPiecewiseLipschitzWithJumps.lipschitzOnWith_of_disjoint_range`,
  `IsRegularVariation.mono_eps`, `IsRegularVariation.isPiecewiseLipschitzWithJumps_base`,
  `exists_disjoint_jump_neighborhoods`.
- **Interval characteristic functions, signed jump shifts, and first-order variations**:
  `intervalChar`, `intervalChar_eq_indicator`, `integral_intervalChar_eq_sub`,
  `intervalIntegral_intervalChar`, `singleJumpShift`,
  `integral_norm_singleJumpShift`, `integral_norm_singleJumpShift_sub`,
  `intervalIntegral_norm_singleJumpShift`, `firstOrderVariation`, `firstOrderVariation_zero`,
  `firstOrderVariation_eq_sum_filter`, `firstOrderVariation_eq_add_smul_of_forall_not_mem`.
- **Generalized tangent vector generation and sharp uniqueness**:
  `GeneratesGTV`, `generatesGTV_of_firstOrderExpansion`,
  `ae_eq_of_firstOrderVariation_approx`, `eq_of_firstOrderVariation_approx_of_continuousAt`,
  `shift_eq_of_firstOrderVariation_approx`, `eq_of_generatesGTV_shift`,
  `eq_of_generatesGTV_ae`, `eq_of_generatesGTV_of_continuousAt`.
- **Parametrized translating-jump witness and sharpness (under standard Lean axioms) obstructions**:
  `translatingJumpProfile`, `translatingJumpVariation`,
  `isRegularVariation_translatingJumpVariation`, `generatesGTV_translatingJumpVariation`,
  `linearSplitProfile`, `not_isPiecewiseLipschitzWithJumps_linearSplit`,
  `rarefactionFanProfile`, `exists_not_isPiecewiseLipschitzWithJumps_rarefactionFan`.
-/

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Interval
open PaperLib.Analysis.PDE.HyperbolicGTV

namespace PaperLib.PDE.HyperbolicGTV

/-! ### Section 1: Piecewise Lipschitz Profiles and Regular Variations -/

section RegularVariation

variable {n N : ℕ}

/-- A profile $u : \mathbb{R} \to \mathbb{R}^n$ is piecewise $L$-Lipschitz with $N$ ordered simple
jumps at $x_0 < \dots < x_{N-1}$ if $x_J$ is strictly monotone and $u$ is $L$-Lipschitz on every
open interval $(a, b)$ avoiding `Set.range xJ`. -/
@[expose] def IsPiecewiseLipschitzWithJumps (L : ℝ≥0) (xJ : Fin N → ℝ) (u : ℝ → Fin n → ℝ) : Prop :=
  StrictMono xJ ∧ ∀ a b : ℝ, (∀ α : Fin N, xJ α ∉ Ioo a b) → LipschitzOnWith L u (Ioo a b)

@[grind =]
lemma isPiecewiseLipschitzWithJumps_iff {L : ℝ≥0} {xJ : Fin N → ℝ} {u : ℝ → Fin n → ℝ} :
    IsPiecewiseLipschitzWithJumps L xJ u ↔
      StrictMono xJ ∧ ∀ a b : ℝ, (∀ α : Fin N, xJ α ∉ Ioo a b) → LipschitzOnWith L u (Ioo a b) :=
  Iff.rfl

/-- If $u$ is piecewise $L$-Lipschitz with jumps `xJ`, then $u$ is $L$-Lipschitz on every open
interval $(a, b)$ disjoint from `Set.range xJ`. -/
lemma IsPiecewiseLipschitzWithJumps.lipschitzOnWith_Ioo {L : ℝ≥0} {xJ : Fin N → ℝ}
    {u : ℝ → Fin n → ℝ} (hu : IsPiecewiseLipschitzWithJumps L xJ u) {a b : ℝ}
    (hdisj : Disjoint (Ioo a b) (range xJ)) :
    LipschitzOnWith L u (Ioo a b) :=
  hu.2 a b fun α hα ↦ Set.disjoint_left.mp hdisj hα ⟨α, rfl⟩

private lemma exists_enlarged_Ioo_disjoint {N : ℕ} {xJ : Fin N → ℝ} {S : Set ℝ}
    (hS : S.OrdConnected) (hdisj : Disjoint S (range xJ)) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : Fin N, xJ α ∉ Ioo (a - δ) (b + δ) := by
  have hno : ∀ α : Fin N, xJ α ∉ Ioo a b := fun α hα ↦
    Set.disjoint_left.mp hdisj (hS.out ha hb ⟨hα.1.le, hα.2.le⟩) ⟨α, rfl⟩
  have hnot_a : ∀ α : Fin N, xJ α ≠ a := fun α hα ↦
    Set.disjoint_left.mp hdisj ha ⟨α, hα⟩
  have hnot_b : ∀ α : Fin N, xJ α ≠ b := fun α hα ↦
    Set.disjoint_left.mp hdisj hb ⟨α, hα⟩
  by_cases hN : (Finset.univ : Finset (Fin N)).Nonempty
  · have hdist : ∀ α : Fin N, 0 < max (a - xJ α) (xJ α - b) := fun α ↦ by
      by_contra hle; push Not at hle
      have h1 : a ≤ xJ α := by linarith [le_max_left (a - xJ α) (xJ α - b)]
      have h2 : xJ α ≤ b := by linarith [le_max_right (a - xJ α) (xJ α - b)]
      rcases eq_or_lt_of_le h1 with rfl | halt
      · exact hnot_a α rfl
      · rcases eq_or_lt_of_le h2 with rfl | hblt
        · exact hnot_b α rfl
        · exact hno α ⟨halt, hblt⟩
    obtain ⟨α₀, _, hmin⟩ :=
      Finset.exists_min_image Finset.univ (fun α : Fin N ↦ max (a - xJ α) (xJ α - b)) hN
    refine ⟨max (a - xJ α₀) (xJ α₀ - b), hdist α₀, fun α hα ↦ ?_⟩
    rcases le_max_iff.mp (hmin α (Finset.mem_univ α)) with h1 | h2 <;> linarith [hα.1, hα.2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hN
    exact ⟨1, zero_lt_one, fun α ↦ by
      have : α ∈ (∅ : Finset (Fin N)) := hN ▸ Finset.mem_univ α; simp at this⟩

/-- If $u$ is piecewise $L$-Lipschitz with jumps `xJ`, then $u$ is $L$-Lipschitz on every
order-connected set $S \subseteq \mathbb{R}$ disjoint from `Set.range xJ`. -/
theorem IsPiecewiseLipschitzWithJumps.lipschitzOnWith_of_disjoint_range {L : ℝ≥0}
    {xJ : Fin N → ℝ} {u : ℝ → Fin n → ℝ} (hu : IsPiecewiseLipschitzWithJumps L xJ u)
    {S : Set ℝ} (hS : S.OrdConnected) (hdisj : Disjoint S (range xJ)) :
    LipschitzOnWith L u S := by
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨δ, hδ, hnoδ⟩ := exists_enlarged_Ioo_disjoint hS hdisj hx hy hxy
    exact hu.2 (x - δ) (y + δ) hnoδ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  · simp
  · obtain ⟨δ, hδ, hnoδ⟩ := exists_enlarged_Ioo_disjoint hS hdisj hy hx hyx
    exact hu.2 (y - δ) (x + δ) hnoδ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

/-- A globally $L$-Lipschitz function is piecewise $L$-Lipschitz with respect to any strictly
monotone finite jump configuration. -/
lemma isPiecewiseLipschitzWithJumps_of_lipschitzWith {L : ℝ≥0} {xJ : Fin N → ℝ}
    {u : ℝ → Fin n → ℝ} (hxJ : StrictMono xJ) (hu : LipschitzWith L u) :
    IsPiecewiseLipschitzWithJumps L xJ u :=
  ⟨hxJ, fun _ _ _ ↦ hu.lipschitzOnWith⟩

/-- Monotonicity of `IsPiecewiseLipschitzWithJumps` in the Lipschitz constant. -/
lemma IsPiecewiseLipschitzWithJumps.mono {L₁ L₂ : ℝ≥0} {xJ : Fin N → ℝ} {u : ℝ → Fin n → ℝ}
    (hu : IsPiecewiseLipschitzWithJumps L₁ xJ u) (hL : L₁ ≤ L₂) :
    IsPiecewiseLipschitzWithJumps L₂ xJ u :=
  ⟨hu.1, fun a b hab ↦ (hu.2 a b hab).weaken hL⟩

/-- Bressan–Marson Regular Variation (R.V.) for a piecewise Lipschitz profile $u$ with $N$ simple
jumps at `xJ`: an $L^1$-Lipschitz path $\varepsilon \mapsto (\gamma(\varepsilon), x^\varepsilon)$ on
$[0, \varepsilon_0]$ ($\varepsilon_0 > 0$) with $\gamma(0) = u$, $x^0 = x_J$, jump locations
continuous on $[0, \varepsilon_0]$, an $L^1$-Lipschitz path constant $L_{\mathrm{path}}$ on
$[0, \varepsilon_0]$, and a uniform spatial Lipschitz constant $L$ independent of $\varepsilon$. -/
@[expose] def IsRegularVariation (ε₀ : ℝ) (u : ℝ → Fin n → ℝ) (xJ : Fin N → ℝ)
    (γ : ℝ → ℝ → Fin n → ℝ) (xEps : ℝ → Fin N → ℝ) : Prop :=
  0 < ε₀ ∧ γ 0 = u ∧ xEps 0 = xJ ∧
    (∀ α : Fin N, ContinuousOn (fun ε ↦ xEps ε α) (Icc 0 ε₀)) ∧
    (∃ L_path : ℝ≥0, ∀ ε₁ ∈ Icc 0 ε₀, ∀ ε₂ ∈ Icc 0 ε₀,
      Integrable (fun x : ℝ ↦ ‖γ ε₁ x - γ ε₂ x‖) ∧
      (∫ x : ℝ, ‖γ ε₁ x - γ ε₂ x‖) ≤ L_path * |ε₁ - ε₂|) ∧
    ∃ L : ℝ≥0, ∀ ε ∈ Icc 0 ε₀, IsPiecewiseLipschitzWithJumps L (xEps ε) (γ ε)

@[grind =]
lemma isRegularVariation_iff {ε₀ : ℝ} {u : ℝ → Fin n → ℝ} {xJ : Fin N → ℝ}
    {γ : ℝ → ℝ → Fin n → ℝ} {xEps : ℝ → Fin N → ℝ} :
    IsRegularVariation ε₀ u xJ γ xEps ↔
      0 < ε₀ ∧ γ 0 = u ∧ xEps 0 = xJ ∧
        (∀ α : Fin N, ContinuousOn (fun ε ↦ xEps ε α) (Icc 0 ε₀)) ∧
        (∃ L_path : ℝ≥0, ∀ ε₁ ∈ Icc 0 ε₀, ∀ ε₂ ∈ Icc 0 ε₀,
          Integrable (fun x : ℝ ↦ ‖γ ε₁ x - γ ε₂ x‖) ∧
          (∫ x : ℝ, ‖γ ε₁ x - γ ε₂ x‖) ≤ L_path * |ε₁ - ε₂|) ∧
        ∃ L : ℝ≥0, ∀ ε ∈ Icc 0 ε₀, IsPiecewiseLipschitzWithJumps L (xEps ε) (γ ε) := Iff.rfl

/-- Restricting a regular variation from $[0, \varepsilon_1]$ to $[0, \varepsilon_0]$ with
$0 < \varepsilon_0 \le \varepsilon_1$ preserves `IsRegularVariation`. -/
lemma IsRegularVariation.mono_eps {ε₀ ε₁ : ℝ} {u : ℝ → Fin n → ℝ} {xJ : Fin N → ℝ}
    {γ : ℝ → ℝ → Fin n → ℝ} {xEps : ℝ → Fin N → ℝ}
    (h : IsRegularVariation ε₁ u xJ γ xEps) (hε₀ : 0 < ε₀) (hle : ε₀ ≤ ε₁) :
    IsRegularVariation ε₀ u xJ γ xEps := by
  obtain ⟨_, hγ0, hx0, hxCont, ⟨L_path, hLpath⟩, L, hL⟩ := h
  have hsub : Icc 0 ε₀ ⊆ Icc 0 ε₁ := Icc_subset_Icc_right hle
  exact ⟨hε₀, hγ0, hx0, fun α ↦ (hxCont α).mono hsub,
    ⟨L_path, fun ε₁' h₁ ε₂' h₂ ↦ hLpath ε₁' (hsub h₁) ε₂' (hsub h₂)⟩,
    L, fun ε hε ↦ hL ε (hsub hε)⟩

/-- Evaluating a regular variation at $\varepsilon = 0$ shows that the base profile $u$ is
piecewise Lipschitz with jumps `xJ`. -/
lemma IsRegularVariation.isPiecewiseLipschitzWithJumps_base {ε₀ : ℝ} {u : ℝ → Fin n → ℝ}
    {xJ : Fin N → ℝ} {γ : ℝ → ℝ → Fin n → ℝ} {xEps : ℝ → Fin N → ℝ}
    (h : IsRegularVariation ε₀ u xJ γ xEps) :
    ∃ L : ℝ≥0, IsPiecewiseLipschitzWithJumps L xJ u := by
  obtain ⟨hε₀, hγ0, hx0, _, _, L, hL⟩ := h
  exact ⟨L, hγ0 ▸ hx0 ▸ hL 0 ⟨le_rfl, hε₀.le⟩⟩

end RegularVariation

/-! ### Section 2: Interval Indicators, Signed Jump Shifts, and First-Order Variation -/

section FirstOrderVariation

variable {n N : ℕ}

/-- Characteristic function $\chi_{[a, b]}(x)$ of the closed interval $[a, b]$. -/
@[expose] noncomputable def intervalChar (a b x : ℝ) : ℝ :=
  if a ≤ x ∧ x ≤ b then 1 else 0

lemma intervalChar_def (a b x : ℝ) :
    intervalChar a b x = if a ≤ x ∧ x ≤ b then 1 else 0 := rfl

@[simp, grind =]
lemma intervalChar_of_mem {a b x : ℝ} (h : a ≤ x ∧ x ≤ b) : intervalChar a b x = 1 := by
  simp [intervalChar, h]

@[simp, grind =]
lemma intervalChar_of_not_mem {a b x : ℝ} (h : ¬ (a ≤ x ∧ x ≤ b)) : intervalChar a b x = 0 := by
  simp [intervalChar, h]

/-- Nonnegativity of `intervalChar`. -/
lemma intervalChar_nonneg (a b x : ℝ) : 0 ≤ intervalChar a b x := by
  unfold intervalChar; split_ifs <;> norm_num

/-- Upper bound `intervalChar a b x ≤ 1`. -/
lemma intervalChar_le_one (a b x : ℝ) : intervalChar a b x ≤ 1 := by
  unfold intervalChar; split_ifs <;> norm_num

/-- `intervalChar a b` agrees pointwise with `Set.indicator (Icc a b) 1`. -/
lemma intervalChar_eq_indicator (a b : ℝ) :
    intervalChar a b = Set.indicator (Icc a b) (fun _ ↦ (1 : ℝ)) := by
  ext x; simp [intervalChar, Set.indicator, Set.mem_Icc]

/-- `intervalChar a b` is Lebesgue integrable on $\mathbb{R}$. -/
lemma integrable_intervalChar (a b : ℝ) : Integrable (intervalChar a b) := by
  rw [intervalChar_eq_indicator]
  exact integrable_indicator_iff measurableSet_Icc |>.mpr
    (integrableOn_const (hs := measure_Icc_lt_top.ne))

/-- Lebesgue integral of `intervalChar a b` over $\mathbb{R}$ equals $b - a$ when $a \le b$. -/
theorem integral_intervalChar_eq_sub {a b : ℝ} (hab : a ≤ b) :
    ∫ x : ℝ, intervalChar a b x = b - a := by
  rw [intervalChar_eq_indicator, integral_indicator_const (1 : ℝ) measurableSet_Icc]
  simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Interval integral of `intervalChar a b` over any ambient interval $[c, d]$ containing
$[a, b]$ equals $b - a$. -/
theorem intervalIntegral_intervalChar {a b c d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    ∫ x in c..d, intervalChar a b x = b - a := by
  rw [intervalIntegral.integral_of_le (le_trans (le_trans hca hab) hbd),
    intervalChar_eq_indicator, setIntegral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul, mul_one]
  have hsub : Ioc c d ∩ Icc a b = Ioc a b ∪ (if c < a then ({a} : Set ℝ) else ∅) := by
    ext x; constructor
    · rintro ⟨⟨hcx, _⟩, hax, hxb⟩
      rcases eq_or_lt_of_le hax with rfl | hax'
      · exact Or.inr (by simp [hcx])
      · exact Or.inl ⟨hax', hxb⟩
    · rintro (⟨hax, hxb⟩ | hx)
      · exact ⟨⟨lt_of_le_of_lt hca hax, le_trans hxb hbd⟩, hax.le, hxb⟩
      · split_ifs at hx with hlt
        · rw [mem_singleton_iff] at hx; subst hx; exact ⟨⟨hlt, le_trans hab hbd⟩, le_rfl, hab⟩
        · simp at hx
  have hvol : volume (Ioc c d ∩ Icc a b) = volume (Ioc a b) := by
    rw [hsub]; split_ifs
    · have hdisj : Disjoint (Ioc a b) ({a} : Set ℝ) :=
        Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl a h.1
      rw [measure_union hdisj (measurableSet_singleton a), Real.volume_singleton, add_zero]
    · simp
  rw [Measure.real, hvol, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Signed first-order jump-shift contribution of a single discontinuity at $x_\alpha$ with
velocity shift $\xi_\alpha$ and one-sided limits $u^-, u^+$:
$(u^+ - u^-) \chi_{[x_\alpha + \varepsilon \xi_\alpha, x_\alpha]}$ when $\xi_\alpha < 0$,
$-(u^+ - u^-) \chi_{[x_\alpha, x_\alpha + \varepsilon \xi_\alpha]}$ when $\xi_\alpha > 0$,
and $0$ when $\xi_\alpha = 0$. -/
@[expose] noncomputable def singleJumpShift (uMinus uPlus : Fin n → ℝ) (xα ξα ε x : ℝ) :
    Fin n → ℝ :=
  if ξα < 0 then intervalChar (xα + ε * ξα) xα x • (uPlus - uMinus)
  else if 0 < ξα then -(intervalChar xα (xα + ε * ξα) x • (uPlus - uMinus))
  else 0

lemma singleJumpShift_def (uMinus uPlus : Fin n → ℝ) (xα ξα ε x : ℝ) :
    singleJumpShift uMinus uPlus xα ξα ε x =
      if ξα < 0 then intervalChar (xα + ε * ξα) xα x • (uPlus - uMinus)
      else if 0 < ξα then -(intervalChar xα (xα + ε * ξα) x • (uPlus - uMinus))
      else 0 := rfl

@[simp, grind =]
lemma singleJumpShift_zero_shift (uMinus uPlus : Fin n → ℝ) (xα ε x : ℝ) :
    singleJumpShift uMinus uPlus xα 0 ε x = 0 := by
  simp [singleJumpShift]

lemma singleJumpShift_of_neg {uMinus uPlus : Fin n → ℝ} {xα ξα ε x : ℝ} (hξ : ξα < 0) :
    singleJumpShift uMinus uPlus xα ξα ε x =
      intervalChar (xα + ε * ξα) xα x • (uPlus - uMinus) := by
  simp [singleJumpShift, hξ]

lemma singleJumpShift_of_pos {uMinus uPlus : Fin n → ℝ} {xα ξα ε x : ℝ} (hξ : 0 < ξα) :
    singleJumpShift uMinus uPlus xα ξα ε x =
      -(intervalChar xα (xα + ε * ξα) x • (uPlus - uMinus)) := by
  simp [singleJumpShift, not_lt.mpr hξ.le, hξ]

/-- Away from the closed shift interval $[\min(x_\alpha, x_\alpha + \varepsilon \xi_\alpha),
\max(x_\alpha, x_\alpha + \varepsilon \xi_\alpha)]$, `singleJumpShift` vanishes. -/
lemma singleJumpShift_of_not_mem {uMinus uPlus : Fin n → ℝ} {xα ξα ε x : ℝ} (hε : 0 ≤ ε)
    (hx : x ∉ Icc (min xα (xα + ε * ξα)) (max xα (xα + ε * ξα))) :
    singleJumpShift uMinus uPlus xα ξα ε x = 0 := by
  unfold singleJumpShift
  split_ifs with hneg hpos
  · have hle : xα + ε * ξα ≤ xα := by nlinarith
    have hnot : ¬ (xα + ε * ξα ≤ x ∧ x ≤ xα) := by
      simpa [Set.mem_Icc, min_eq_right hle, max_eq_left hle] using hx
    simp [intervalChar_of_not_mem hnot]
  · have hle : xα ≤ xα + ε * ξα := by nlinarith
    have hnot : ¬ (xα ≤ x ∧ x ≤ xα + ε * ξα) := by
      simpa [Set.mem_Icc, min_eq_left hle, max_eq_right hle] using hx
    simp [intervalChar_of_not_mem hnot]
  · rfl

/-- Inside the shift interval for $\xi_\alpha < 0$, `singleJumpShift` equals $u^+ - u^-$. -/
lemma singleJumpShift_of_mem_neg {uMinus uPlus : Fin n → ℝ} {xα ξα ε x : ℝ} (hξ : ξα < 0)
    (hx : xα + ε * ξα ≤ x ∧ x ≤ xα) :
    singleJumpShift uMinus uPlus xα ξα ε x = uPlus - uMinus := by
  rw [singleJumpShift_of_neg hξ, intervalChar_of_mem hx, one_smul]

/-- Inside the shift interval for $\xi_\alpha > 0$, `singleJumpShift` equals $-(u^+ - u^-)$. -/
lemma singleJumpShift_of_mem_pos {uMinus uPlus : Fin n → ℝ} {xα ξα ε x : ℝ} (hξ : 0 < ξα)
    (hx : xα ≤ x ∧ x ≤ xα + ε * ξα) :
    singleJumpShift uMinus uPlus xα ξα ε x = -(uPlus - uMinus) := by
  rw [singleJumpShift_of_pos hξ, intervalChar_of_mem hx, one_smul]

/-- At $\varepsilon = 0$, `singleJumpShift` vanishes for every $x \neq x_\alpha$. -/
lemma singleJumpShift_zero_eps_of_ne {uMinus uPlus : Fin n → ℝ} {xα ξα x : ℝ} (hx : x ≠ xα) :
    singleJumpShift uMinus uPlus xα ξα 0 x = 0 := by
  apply singleJumpShift_of_not_mem le_rfl
  simp only [zero_mul, add_zero, min_self, max_self, mem_Icc]
  exact fun ⟨h1, h2⟩ ↦ hx (le_antisymm h2 h1)

/-- Pointwise norm identity for `singleJumpShift`. -/
lemma norm_singleJumpShift (uMinus uPlus : Fin n → ℝ) (xα ξα ε x : ℝ) :
    ‖singleJumpShift uMinus uPlus xα ξα ε x‖ =
      if ξα < 0 then intervalChar (xα + ε * ξα) xα x * ‖uPlus - uMinus‖
      else if 0 < ξα then intervalChar xα (xα + ε * ξα) x * ‖uPlus - uMinus‖
      else 0 := by
  unfold singleJumpShift
  split_ifs with hneg hpos
  · rw [norm_smul, Real.norm_of_nonneg (intervalChar_nonneg _ _ _)]
  · rw [norm_neg, norm_smul, Real.norm_of_nonneg (intervalChar_nonneg _ _ _)]
  · simp

/-- `singleJumpShift` is Lebesgue integrable on $\mathbb{R}$. -/
lemma integrable_singleJumpShift (uMinus uPlus : Fin n → ℝ) (xα ξα ε : ℝ) :
    Integrable (singleJumpShift uMinus uPlus xα ξα ε) := by
  unfold singleJumpShift
  split_ifs
  · exact (integrable_intervalChar (xα + ε * ξα) xα).smul_const (uPlus - uMinus)
  · exact ((integrable_intervalChar xα (xα + ε * ξα)).smul_const (uPlus - uMinus)).neg
  · exact integrable_zero _ _ _

/-- The pointwise norm of `singleJumpShift` is Lebesgue integrable on $\mathbb{R}$. -/
lemma integrable_norm_singleJumpShift (uMinus uPlus : Fin n → ℝ) (xα ξα ε : ℝ) :
    Integrable (fun x : ℝ ↦ ‖singleJumpShift uMinus uPlus xα ξα ε x‖) :=
  (integrable_singleJumpShift uMinus uPlus xα ξα ε).norm

private lemma singleJumpShift_eq_indicator_sub_of_ne {uMinus uPlus : Fin n → ℝ}
    {xα ξα ε x : ℝ} (hε : 0 ≤ ε) (hx1 : x ≠ xα) (hx2 : x ≠ xα + ε * ξα) :
    singleJumpShift uMinus uPlus xα ξα ε x =
      ((Ioi (xα + ε * ξα)).indicator (fun _ ↦ (1 : ℝ)) x -
        (Ioi xα).indicator (fun _ ↦ (1 : ℝ)) x) • (uPlus - uMinus) := by
  rcases lt_trichotomy ξα 0 with hneg | rfl | hpos
  · have hle : xα + ε * ξα ≤ xα := by nlinarith
    rw [singleJumpShift_of_neg hneg]
    by_cases h1 : xα + ε * ξα < x
    · by_cases h2 : x < xα
      · rw [intervalChar_of_mem ⟨h1.le, h2.le⟩, Set.indicator_of_mem (show x ∈ Ioi _ from h1),
          Set.indicator_of_notMem (show x ∉ Ioi xα from not_lt.mpr h2.le), sub_zero]
      · have hgt : xα < x := lt_of_le_of_ne (not_lt.mp h2) hx1.symm
        rw [intervalChar_of_not_mem (fun h ↦ not_lt_of_ge h.2 hgt),
          Set.indicator_of_mem (show x ∈ Ioi _ from h1),
          Set.indicator_of_mem (show x ∈ Ioi xα from hgt), sub_self]
    · have hlt : x < xα + ε * ξα := lt_of_le_of_ne (not_lt.mp h1) hx2
      rw [intervalChar_of_not_mem (fun h ↦ not_lt_of_ge h.1 hlt),
        Set.indicator_of_notMem (show x ∉ Ioi _ from h1),
        Set.indicator_of_notMem (show x ∉ Ioi xα from not_lt.mpr (hlt.le.trans hle)), sub_self]
  · simp
  · have hle : xα ≤ xα + ε * ξα := by nlinarith
    rw [singleJumpShift_of_pos hpos]
    by_cases h1 : xα < x
    · by_cases h2 : x < xα + ε * ξα
      · rw [intervalChar_of_mem ⟨h1.le, h2.le⟩,
          Set.indicator_of_notMem (show x ∉ Ioi _ from not_lt.mpr h2.le),
          Set.indicator_of_mem (show x ∈ Ioi xα from h1), zero_sub, neg_one_smul, one_smul]
      · have hgt : xα + ε * ξα < x := lt_of_le_of_ne (not_lt.mp h2) hx2.symm
        rw [intervalChar_of_not_mem (fun h ↦ not_lt_of_ge h.2 hgt),
          Set.indicator_of_mem (show x ∈ Ioi _ from hgt),
          Set.indicator_of_mem (show x ∈ Ioi xα from h1), sub_self, zero_smul, neg_zero]
    · have hlt : x < xα := lt_of_le_of_ne (not_lt.mp h1) hx1
      rw [intervalChar_of_not_mem (fun h ↦ not_lt_of_ge h.1 hlt),
        Set.indicator_of_notMem (show x ∉ Ioi _ from not_lt.mpr (hlt.le.trans hle)),
        Set.indicator_of_notMem (show x ∉ Ioi xα from h1), sub_self, zero_smul, neg_zero]

private lemma singleJumpShift_ae_eq_indicator_sub {uMinus uPlus : Fin n → ℝ}
    {xα ξα ε : ℝ} (hε : 0 ≤ ε) :
    singleJumpShift uMinus uPlus xα ξα ε =ᵐ[volume]
      fun x ↦ ((Ioi (xα + ε * ξα)).indicator (fun _ ↦ (1 : ℝ)) x -
        (Ioi xα).indicator (fun _ ↦ (1 : ℝ)) x) • (uPlus - uMinus) := by
  have hfin : ({xα, xα + ε * ξα} : Set ℝ).Finite := Set.toFinite _
  filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero volume)] with x hx
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  exact singleJumpShift_eq_indicator_sub_of_ne hε hx.1 hx.2

private lemma abs_indicator_Ioi_sub (c₁ c₂ x : ℝ) :
    |(Ioi c₁).indicator (fun _ ↦ (1 : ℝ)) x - (Ioi c₂).indicator (fun _ ↦ (1 : ℝ)) x| =
      (Ioc (min c₁ c₂) (max c₁ c₂)).indicator (fun _ ↦ (1 : ℝ)) x := by
  rcases le_total c₁ c₂ with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
    by_cases h1 : c₁ < x
    · by_cases h2 : x ≤ c₂
      · rw [Set.indicator_of_mem (show x ∈ Ioi c₁ from h1),
          Set.indicator_of_notMem (show x ∉ Ioi c₂ from not_lt.mpr h2),
          Set.indicator_of_mem (show x ∈ Ioc c₁ c₂ from ⟨h1, h2⟩)]; norm_num
      · have hgt : c₂ < x := not_le.mp h2
        rw [Set.indicator_of_mem (show x ∈ Ioi c₁ from h1),
          Set.indicator_of_mem (show x ∈ Ioi c₂ from hgt),
          Set.indicator_of_notMem (show x ∉ Ioc c₁ c₂ from fun h ↦ h2 h.2)]; norm_num
    · rw [Set.indicator_of_notMem (show x ∉ Ioi c₁ from h1),
        Set.indicator_of_notMem (show x ∉ Ioi c₂ from fun h ↦ h1 (lt_of_le_of_lt hle h)),
        Set.indicator_of_notMem (show x ∉ Ioc c₁ c₂ from fun h ↦ h1 h.1)]; norm_num
  · rw [min_eq_right hle, max_eq_left hle, abs_sub_comm]
    by_cases h1 : c₂ < x
    · by_cases h2 : x ≤ c₁
      · rw [Set.indicator_of_mem (show x ∈ Ioi c₂ from h1),
          Set.indicator_of_notMem (show x ∉ Ioi c₁ from not_lt.mpr h2),
          Set.indicator_of_mem (show x ∈ Ioc c₂ c₁ from ⟨h1, h2⟩)]; norm_num
      · have hgt : c₁ < x := not_le.mp h2
        rw [Set.indicator_of_mem (show x ∈ Ioi c₂ from h1),
          Set.indicator_of_mem (show x ∈ Ioi c₁ from hgt),
          Set.indicator_of_notMem (show x ∉ Ioc c₂ c₁ from fun h ↦ h2 h.2)]; norm_num
    · rw [Set.indicator_of_notMem (show x ∉ Ioi c₂ from h1),
        Set.indicator_of_notMem (show x ∉ Ioi c₁ from fun h ↦ h1 (lt_of_le_of_lt hle h)),
        Set.indicator_of_notMem (show x ∉ Ioc c₂ c₁ from fun h ↦ h1 h.1)]; norm_num

/-- Exact $L^1(\mathbb{R})$ norm of the difference of two signed single-jump shifts with shift
rates $\xi_1, \xi_2 \in \mathbb{R}$ for $\varepsilon \ge 0$:
$\int_{\mathbb{R}} \|J_\alpha(\varepsilon; \xi_1) - J_\alpha(\varepsilon; \xi_2)\|
= \varepsilon |\xi_1 - \xi_2| \|u^+ - u^-\|$. -/
theorem integral_norm_singleJumpShift_sub {uMinus uPlus : Fin n → ℝ} {xα ξ₁ ξ₂ ε : ℝ}
    (hε : 0 ≤ ε) :
    ∫ x : ℝ, ‖singleJumpShift uMinus uPlus xα ξ₁ ε x -
        singleJumpShift uMinus uPlus xα ξ₂ ε x‖ =
      ε * |ξ₁ - ξ₂| * ‖uPlus - uMinus‖ := by
  set c₁ := xα + ε * ξ₁
  set c₂ := xα + ε * ξ₂
  have hae : (fun x : ℝ ↦ ‖singleJumpShift uMinus uPlus xα ξ₁ ε x -
        singleJumpShift uMinus uPlus xα ξ₂ ε x‖) =ᵐ[volume]
      fun x : ℝ ↦ (Ioc (min c₁ c₂) (max c₁ c₂)).indicator (fun _ ↦ (1 : ℝ)) x *
        ‖uPlus - uMinus‖ := by
    filter_upwards [singleJumpShift_ae_eq_indicator_sub (uMinus := uMinus) (uPlus := uPlus)
      (xα := xα) (ξα := ξ₁) hε,
      singleJumpShift_ae_eq_indicator_sub (uMinus := uMinus) (uPlus := uPlus)
      (xα := xα) (ξα := ξ₂) hε] with x hx₁ hx₂
    rw [hx₁, hx₂, ← sub_smul, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_indicator_Ioi_sub c₁ c₂ x]
  rw [integral_congr_ae hae, integral_mul_const,
    integral_indicator_const (1 : ℝ) measurableSet_Ioc]
  have hsub : max c₁ c₂ - min c₁ c₂ = ε * |ξ₁ - ξ₂| := by
    rw [max_sub_min_eq_abs, abs_sub_comm]
    have hdiff : c₁ - c₂ = ε * (ξ₁ - ξ₂) := by simp only [c₁, c₂]; ring
    rw [hdiff, abs_mul, abs_of_nonneg hε]
  simp only [smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, hsub,
    ENNReal.toReal_ofReal (mul_nonneg hε (abs_nonneg _))]

/-- Exact $L^1(\mathbb{R})$ norm of `singleJumpShift` for $\varepsilon \ge 0$:
$\int_{\mathbb{R}} \|\mathrm{singleJumpShift}\| = \varepsilon |\xi_\alpha| \|u^+ - u^-\|$. -/
theorem integral_norm_singleJumpShift {uMinus uPlus : Fin n → ℝ} {xα ξα ε : ℝ} (hε : 0 ≤ ε) :
    ∫ x : ℝ, ‖singleJumpShift uMinus uPlus xα ξα ε x‖ =
      ε * |ξα| * ‖uPlus - uMinus‖ := by
  simpa using integral_norm_singleJumpShift_sub (uMinus := uMinus) (uPlus := uPlus)
    (xα := xα) (ξ₁ := ξα) (ξ₂ := 0) hε

/-- Exact $L^1$ norm of `singleJumpShift` over any compact interval $[c, d]$ containing
$[\min(x_\alpha, x_\alpha + \varepsilon \xi_\alpha),
\max(x_\alpha, x_\alpha + \varepsilon \xi_\alpha)]$. -/
theorem intervalIntegral_norm_singleJumpShift {uMinus uPlus : Fin n → ℝ} {xα ξα ε c d : ℝ}
    (hε : 0 ≤ ε) (hc : c ≤ min xα (xα + ε * ξα)) (hd : max xα (xα + ε * ξα) ≤ d) :
    ∫ x in c..d, ‖singleJumpShift uMinus uPlus xα ξα ε x‖ =
      ε * |ξα| * ‖uPlus - uMinus‖ := by
  simp_rw [norm_singleJumpShift]
  split_ifs with hneg hpos
  · have hle : xα + ε * ξα ≤ xα := by nlinarith
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral_intervalChar (by simpa [min_eq_right hle] using hc) hle
        (by simpa [max_eq_left hle] using hd), abs_of_neg hneg]
    ring
  · have hle : xα ≤ xα + ε * ξα := by nlinarith
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral_intervalChar (by simpa [min_eq_left hle] using hc) hle
        (by simpa [max_eq_right hle] using hd), abs_of_pos hpos]
    ring
  · simp [le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)]

/-- Bressan–Marson first-order variation profile
$u_\varepsilon(x) = u(x) + \varepsilon v(x) +
\sum_{\alpha} \mathrm{singleJumpShift}_\alpha(\varepsilon, x)$
corresponding to the generalized tangent vector $(v, \xi)$. -/
@[expose] noncomputable def firstOrderVariation (u v : ℝ → Fin n → ℝ) (xJ ξ : Fin N → ℝ)
    (uMinus uPlus : Fin N → Fin n → ℝ) (ε x : ℝ) : Fin n → ℝ :=
  u x + ε • v x + ∑ α : Fin N, singleJumpShift (uMinus α) (uPlus α) (xJ α) (ξ α) ε x

lemma firstOrderVariation_def (u v : ℝ → Fin n → ℝ) (xJ ξ : Fin N → ℝ)
    (uMinus uPlus : Fin N → Fin n → ℝ) (ε x : ℝ) :
    firstOrderVariation u v xJ ξ uMinus uPlus ε x =
      u x + ε • v x + ∑ α : Fin N, singleJumpShift (uMinus α) (uPlus α) (xJ α) (ξ α) ε x := rfl

/-- At $\varepsilon = 0$, `firstOrderVariation` recovers $u(x)$ at every point outside
`Set.range xJ` (and at all $x$ if $\xi = 0$). -/
lemma firstOrderVariation_zero_of_not_mem (u v : ℝ → Fin n → ℝ) (xJ ξ : Fin N → ℝ)
    (uMinus uPlus : Fin N → Fin n → ℝ) {x : ℝ} (hx : x ∉ range xJ) :
    firstOrderVariation u v xJ ξ uMinus uPlus 0 x = u x := by
  rw [firstOrderVariation_def, zero_smul, add_zero,
    Finset.sum_eq_zero fun α _ ↦ singleJumpShift_zero_eps_of_ne fun h ↦ hx ⟨α, h.symm⟩, add_zero]

/-- At $\varepsilon = 0$, `firstOrderVariation` recovers $u$ almost everywhere on $\mathbb{R}$. -/
theorem firstOrderVariation_zero (u v : ℝ → Fin n → ℝ) (xJ ξ : Fin N → ℝ)
    (uMinus uPlus : Fin N → Fin n → ℝ) :
    firstOrderVariation u v xJ ξ uMinus uPlus 0 =ᵐ[volume] u := by
  filter_upwards [compl_mem_ae_iff.mpr ((Set.finite_range xJ).measure_zero volume)] with x hx
  exact firstOrderVariation_zero_of_not_mem u v xJ ξ uMinus uPlus hx

/-- Filtered-sum form of `firstOrderVariation` separating negative and positive jump shifts:
$u(x) + \varepsilon v(x) + \sum_{\xi_\alpha < 0}
\chi_{[x_\alpha + \varepsilon \xi_\alpha, x_\alpha]}(x)(u^+_\alpha - u^-_\alpha)
- \sum_{\xi_\alpha > 0}
\chi_{[x_\alpha, x_\alpha + \varepsilon \xi_\alpha]}(x)(u^+_\alpha - u^-_\alpha)$. -/
theorem firstOrderVariation_eq_sum_filter (u v : ℝ → Fin n → ℝ) (xJ ξ : Fin N → ℝ)
    (uMinus uPlus : Fin N → Fin n → ℝ) (ε x : ℝ) :
    firstOrderVariation u v xJ ξ uMinus uPlus ε x =
      u x + ε • v x +
        (∑ α ∈ Finset.univ.filter (fun α : Fin N ↦ ξ α < 0),
          intervalChar (xJ α + ε * ξ α) (xJ α) x • (uPlus α - uMinus α)) -
        (∑ α ∈ Finset.univ.filter (fun α : Fin N ↦ 0 < ξ α),
          intervalChar (xJ α) (xJ α + ε * ξ α) x • (uPlus α - uMinus α)) := by
  classical
  rw [firstOrderVariation_def, add_sub_assoc]
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  unfold singleJumpShift
  split_ifs with h1 h2
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · simp
  · simp
  · simp

/-- Away from all shift intervals $[\min(x_\alpha, x_\alpha + \varepsilon \xi_\alpha),
\max(x_\alpha, x_\alpha + \varepsilon \xi_\alpha)]$, `firstOrderVariation` simplifies to
$u(x) + \varepsilon v(x)$. -/
lemma firstOrderVariation_eq_add_smul_of_forall_not_mem (u v : ℝ → Fin n → ℝ) (xJ ξ : Fin N → ℝ)
    (uMinus uPlus : Fin N → Fin n → ℝ) {ε x : ℝ} (hε : 0 ≤ ε)
    (hx : ∀ α : Fin N, x ∉ Icc (min (xJ α) (xJ α + ε * ξ α)) (max (xJ α) (xJ α + ε * ξ α))) :
    firstOrderVariation u v xJ ξ uMinus uPlus ε x = u x + ε • v x := by
  rw [firstOrderVariation_def,
    Finset.sum_eq_zero fun α _ ↦ singleJumpShift_of_not_mem hε (hx α), add_zero]

/-- Difference of two first-order variations sharing the same shift vector $\xi$ equals
$\varepsilon (v_1(x) - v_2(x))$ pointwise. -/
lemma firstOrderVariation_sub_same_shift (u v₁ v₂ : ℝ → Fin n → ℝ) (xJ ξ : Fin N → ℝ)
    (uMinus uPlus : Fin N → Fin n → ℝ) (ε x : ℝ) :
    firstOrderVariation u v₁ xJ ξ uMinus uPlus ε x -
        firstOrderVariation u v₂ xJ ξ uMinus uPlus ε x =
      ε • (v₁ x - v₂ x) := by
  ext i; simp only [firstOrderVariation_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end FirstOrderVariation

/-! ### Section 3: Generalized Tangent Vector Generation, Sharp Uniqueness, and Witnesses -/

section GTVUniqueness

variable {n N : ℕ}

/-- A family $(\gamma, x^\varepsilon)$ generates the generalized tangent vector $(v, \xi)$ at the
base state $(u, x_J, u^-, u^+)$ if each jump location $x^\varepsilon_\alpha$ is right-differentiable
at $\varepsilon = 0$ with right derivative $\xi_\alpha$, the error norm
$x \mapsto \|\gamma(\varepsilon, x) - u_\varepsilon[u; v, \xi](x)\|$ is Lebesgue integrable on
$\mathbb{R}$ for sufficiently small $\varepsilon > 0$, and its $L^1(\mathbb{R})$ norm is
$o(\varepsilon)$ as $\varepsilon \to 0^+$. -/
@[expose] def GeneratesGTV (u : ℝ → Fin n → ℝ) (xJ : Fin N → ℝ)
    (uMinus uPlus : Fin N → Fin n → ℝ) (γ : ℝ → ℝ → Fin n → ℝ) (xEps : ℝ → Fin N → ℝ)
    (v : ℝ → Fin n → ℝ) (ξ : Fin N → ℝ) : Prop :=
  (∀ α : Fin N, HasDerivWithinAt (fun ε ↦ xEps ε α) (ξ α) (Ici 0) 0) ∧
    (∀ᶠ ε in 𝓝[>] 0,
      Integrable (fun x : ℝ ↦ ‖γ ε x - firstOrderVariation u v xJ ξ uMinus uPlus ε x‖)) ∧
    Tendsto
      (fun ε ↦ ε⁻¹ * ∫ x : ℝ, ‖γ ε x - firstOrderVariation u v xJ ξ uMinus uPlus ε x‖)
      (𝓝[>] 0) (𝓝 0)

@[grind =]
lemma generatesGTV_iff {u : ℝ → Fin n → ℝ} {xJ : Fin N → ℝ} {uMinus uPlus : Fin N → Fin n → ℝ}
    {γ : ℝ → ℝ → Fin n → ℝ} {xEps : ℝ → Fin N → ℝ} {v : ℝ → Fin n → ℝ} {ξ : Fin N → ℝ} :
    GeneratesGTV u xJ uMinus uPlus γ xEps v ξ ↔
      (∀ α : Fin N, HasDerivWithinAt (fun ε ↦ xEps ε α) (ξ α) (Ici 0) 0) ∧
        (∀ᶠ ε in 𝓝[>] 0,
          Integrable (fun x : ℝ ↦ ‖γ ε x - firstOrderVariation u v xJ ξ uMinus uPlus ε x‖)) ∧
        Tendsto
          (fun ε ↦ ε⁻¹ * ∫ x : ℝ, ‖γ ε x - firstOrderVariation u v xJ ξ uMinus uPlus ε x‖)
          (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Constructor for `GeneratesGTV` from eventual integrability and an $o(\varepsilon)$ $L^1$ bound
against the first-order variation (e.g. a quantitative upper bound `R ε` with `R ε → 0`). -/
lemma generatesGTV_of_firstOrderExpansion {u : ℝ → Fin n → ℝ} {xJ : Fin N → ℝ}
    {uMinus uPlus : Fin N → Fin n → ℝ} {γ : ℝ → ℝ → Fin n → ℝ} {xEps : ℝ → Fin N → ℝ}
    {v : ℝ → Fin n → ℝ} {ξ : Fin N → ℝ} {R : ℝ → ℝ}
    (hderiv : ∀ α : Fin N, HasDerivWithinAt (fun ε ↦ xEps ε α) (ξ α) (Ici 0) 0)
    (hint : ∀ᶠ ε in 𝓝[>] 0,
      Integrable (fun x : ℝ ↦ ‖γ ε x - firstOrderVariation u v xJ ξ uMinus uPlus ε x‖))
    (hbound : ∀ᶠ ε in 𝓝[>] 0,
      ε⁻¹ * ∫ x : ℝ, ‖γ ε x - firstOrderVariation u v xJ ξ uMinus uPlus ε x‖ ≤ R ε)
    (hR : Tendsto R (𝓝[>] 0) (𝓝 0)) :
    GeneratesGTV u xJ uMinus uPlus γ xEps v ξ := by
  refine ⟨hderiv, hint, squeeze_zero' ?_ hbound hR⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hε)) (integral_nonneg fun _ ↦ norm_nonneg _)

private lemma not_mem_shift_Icc_of_not_mem_ball {xα ξ ε r x : ℝ}
    (hε : 0 ≤ ε) (hb : ε * |ξ| < r) (hx : x ∉ Icc (xα - r) (xα + r)) :
    x ∉ Icc (min xα (xα + ε * ξ)) (max xα (xα + ε * ξ)) := by
  intro hmem
  apply hx
  have hlo : xα - r ≤ min xα (xα + ε * ξ) :=
    le_min (by linarith [mul_nonneg hε (abs_nonneg ξ)]) (by nlinarith [neg_abs_le ξ])
  have hhi : max xα (xα + ε * ξ) ≤ xα + r :=
    max_le (by linarith [mul_nonneg hε (abs_nonneg ξ)]) (by nlinarith [le_abs_self ξ])
  exact ⟨le_trans hlo hmem.1, le_trans hmem.2 hhi⟩

/-- Sharp almost-everywhere uniqueness of the tangent field $v$ from the $o(\varepsilon)$ $L^1$
first-order approximation condition alone (without requiring right-differentiability of jump
curves, `StrictMono xJ`, or nontrivial jumps). -/
theorem ae_eq_of_firstOrderVariation_approx {u : ℝ → Fin n → ℝ} {xJ : Fin N → ℝ}
    {uMinus uPlus : Fin N → Fin n → ℝ} {γ : ℝ → ℝ → Fin n → ℝ}
    {v₁ v₂ : ℝ → Fin n → ℝ} {ξ₁ ξ₂ : Fin N → ℝ}
    (hintv : Integrable (fun x : ℝ ↦ ‖v₁ x - v₂ x‖))
    (hint₁ : ∀ᶠ ε in 𝓝[>] 0,
      Integrable (fun x : ℝ ↦ ‖γ ε x - firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x‖))
    (hint₂ : ∀ᶠ ε in 𝓝[>] 0,
      Integrable (fun x : ℝ ↦ ‖γ ε x - firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x‖))
    (htend₁ : Tendsto
      (fun ε ↦ ε⁻¹ * ∫ x : ℝ, ‖γ ε x - firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x‖)
      (𝓝[>] 0) (𝓝 0))
    (htend₂ : Tendsto
      (fun ε ↦ ε⁻¹ * ∫ x : ℝ, ‖γ ε x - firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x‖)
      (𝓝[>] 0) (𝓝 0)) :
    v₁ =ᵐ[volume] v₂ := by
  let E : ℝ → Set ℝ := fun r ↦ ⋃ α : Fin N, Icc (xJ α - r) (xJ α + r)
  have hE_meas : ∀ r : ℝ, MeasurableSet (E r) := fun r ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  let M : ℝ := 1 + ∑ α : Fin N, (|ξ₁ α| + |ξ₂ α|)
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ α : Fin N, (|ξ₁ α| + |ξ₂ α|) :=
      Finset.sum_nonneg fun α _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hM_ge₁ : ∀ α : Fin N, |ξ₁ α| ≤ M := fun α ↦ by
    have hmem : |ξ₁ α| + |ξ₂ α| ≤ ∑ β : Fin N, (|ξ₁ β| + |ξ₂ β|) :=
      Finset.single_le_sum (f := fun β : Fin N ↦ |ξ₁ β| + |ξ₂ β|)
        (fun β _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ α)
    linarith [abs_nonneg (ξ₂ α)]
  have hM_ge₂ : ∀ α : Fin N, |ξ₂ α| ≤ M := fun α ↦ by
    have hmem : |ξ₁ α| + |ξ₂ α| ≤ ∑ β : Fin N, (|ξ₁ β| + |ξ₂ β|) :=
      Finset.single_le_sum (f := fun β : Fin N ↦ |ξ₁ β| + |ξ₂ β|)
        (fun β _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ α)
    linarith [abs_nonneg (ξ₁ α)]
  have hcompl_zero : ∀ r : ℝ, 0 < r → ∫ x in (E r)ᶜ, ‖v₁ x - v₂ x‖ = 0 := by
    intro r hr
    have hle : ∀ᶠ ε in 𝓝[>] 0,
        (∫ x in (E r)ᶜ, ‖v₁ x - v₂ x‖) ≤
          ε⁻¹ * (∫ x : ℝ, ‖γ ε x - firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x‖) +
          ε⁻¹ * (∫ x : ℝ, ‖γ ε x - firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x‖) := by
      have hsmall : Ioo (0 : ℝ) (r / M) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (div_pos hr hM_pos)
      filter_upwards [hsmall, hint₁, hint₂] with ε hε hi₁ hi₂
      have hεpos : 0 < ε := hε.1
      have hεM : ε * M < r := (lt_div_iff₀ hM_pos).mp hε.2
      have hpt : ∀ x : ℝ,
          ((E r)ᶜ).indicator (fun y ↦ ε * ‖v₁ y - v₂ y‖) x ≤
            ‖γ ε x - firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x‖ +
            ‖γ ε x - firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x‖ := by
        intro x
        by_cases hx : x ∈ (E r)ᶜ
        · rw [Set.indicator_of_mem hx]
          have hnotE : ∀ α : Fin N, x ∉ Icc (xJ α - r) (xJ α + r) := by
            simpa [E, Set.mem_compl_iff, Set.mem_iUnion] using hx
          have hnot₁ : ∀ α : Fin N,
              x ∉ Icc (min (xJ α) (xJ α + ε * ξ₁ α)) (max (xJ α) (xJ α + ε * ξ₁ α)) := fun α ↦
            not_mem_shift_Icc_of_not_mem_ball hεpos.le
              (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM_ge₁ α) hεpos.le) hεM) (hnotE α)
          have hnot₂ : ∀ α : Fin N,
              x ∉ Icc (min (xJ α) (xJ α + ε * ξ₂ α)) (max (xJ α) (xJ α + ε * ξ₂ α)) := fun α ↦
            not_mem_shift_Icc_of_not_mem_ball hεpos.le
              (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM_ge₂ α) hεpos.le) hεM) (hnotE α)
          have hF₁ := firstOrderVariation_eq_add_smul_of_forall_not_mem u v₁ xJ ξ₁ uMinus uPlus
            hεpos.le hnot₁
          have hF₂ := firstOrderVariation_eq_add_smul_of_forall_not_mem u v₂ xJ ξ₂ uMinus uPlus
            hεpos.le hnot₂
          have hdiff : firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x -
              firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x = ε • (v₁ x - v₂ x) := by
            rw [hF₁, hF₂, add_sub_add_left_eq_sub, ← smul_sub]
          have hnorm : ε * ‖v₁ x - v₂ x‖ =
              ‖firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x -
                firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x‖ := by
            rw [hdiff, norm_smul, Real.norm_of_nonneg hεpos.le]
          have htri := norm_sub_le
            (firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x - γ ε x)
            (firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x - γ ε x)
          rw [sub_sub_sub_cancel_right] at htri
          have hr1 := norm_sub_rev (firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x) (γ ε x)
          have hr2 := norm_sub_rev (firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x) (γ ε x)
          linarith
        · rw [Set.indicator_of_notMem hx]
          exact add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hint_ind : Integrable (((E r)ᶜ).indicator (fun y ↦ ε * ‖v₁ y - v₂ y‖)) :=
        (hintv.const_mul ε).indicator (hE_meas r).compl
      have hint_le :
          ∫ x : ℝ, ((E r)ᶜ).indicator (fun y ↦ ε * ‖v₁ y - v₂ y‖) x ≤
            ∫ x : ℝ, (‖γ ε x - firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x‖ +
              ‖γ ε x - firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x‖) :=
        integral_mono hint_ind (hi₁.add hi₂) hpt
      rw [integral_indicator (hE_meas r).compl, integral_const_mul, integral_add hi₁ hi₂] at hint_le
      have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hεpos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hεpos.ne', one_mul, mul_add] at hmul
    have htend :
        Tendsto
          (fun ε ↦
            ε⁻¹ * (∫ x : ℝ, ‖γ ε x - firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x‖) +
            ε⁻¹ * (∫ x : ℝ, ‖γ ε x - firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x‖))
          (𝓝[>] 0) (𝓝 0) := by
      simpa using htend₁.add htend₂
    exact le_antisymm (ge_of_tendsto htend hle) (setIntegral_nonneg (hE_meas r).compl
      fun _ _ ↦ norm_nonneg _)
  let rSeq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let F : ℕ → ℝ → ℝ := fun k x ↦ ((E (rSeq k))ᶜ).indicator (fun y ↦ ‖v₁ y - v₂ y‖) x
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) volume := fun k ↦
    hintv.aestronglyMeasurable.indicator (hE_meas (rSeq k)).compl
  have hF_bound : ∀ k, ∀ᵐ x ∂volume, ‖F k x‖ ≤ ‖v₁ x - v₂ x‖ := fun k ↦
    Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ (E (rSeq k))ᶜ
      · simp [F, hx]
      · simp [F, hx, norm_nonneg]
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun k ↦ F k x) atTop (𝓝 ‖v₁ x - v₂ x‖) := by
    filter_upwards [compl_mem_ae_iff.mpr ((Set.finite_range xJ).measure_zero volume)] with x hx
    have hgt : ∀ α : Fin N, 0 < |x - xJ α| := fun α ↦
      abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hx ⟨α, h.symm⟩)
    have hev : ∀ᶠ k in atTop, ∀ α : Fin N, rSeq k < |x - xJ α| := by
      rw [Filter.eventually_all]
      intro α
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦ one_div _).eventually
        (gt_mem_nhds (hgt α))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with k hk
    have hmem : x ∈ (E (rSeq k))ᶜ := by
      simp only [E, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_Icc, not_exists]
      intro α hα
      have habs : |x - xJ α| ≤ rSeq k := abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
      exact not_lt_of_ge habs (hk α)
    simp [F, hmem]
  have hlim_int : Tendsto (fun k ↦ ∫ x : ℝ, F k x) atTop (𝓝 (∫ x : ℝ, ‖v₁ x - v₂ x‖)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖v₁ x - v₂ x‖) hF_meas hintv hF_bound hF_lim
  have hF_zero : (fun k ↦ ∫ x : ℝ, F k x) = fun _ ↦ (0 : ℝ) := by
    ext k
    rw [show ∫ x : ℝ, F k x = ∫ x in (E (rSeq k))ᶜ, ‖v₁ x - v₂ x‖ from
      integral_indicator (hE_meas (rSeq k)).compl]
    exact hcompl_zero (rSeq k) (inv_pos.mpr (by positivity))
  rw [hF_zero] at hlim_int
  have hint_eq_zero : ∫ x : ℝ, ‖v₁ x - v₂ x‖ = 0 :=
    tendsto_nhds_unique hlim_int tendsto_const_nhds
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hintv).mp hint_eq_zero]
    with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp hx)

/-- Sharp pointwise uniqueness at any point where both tangent fields $v_1, v_2$ are continuous,
assuming only the $o(\varepsilon)$ $L^1$ first-order approximation condition. -/
theorem eq_of_firstOrderVariation_approx_of_continuousAt {u : ℝ → Fin n → ℝ} {xJ : Fin N → ℝ}
    {uMinus uPlus : Fin N → Fin n → ℝ} {γ : ℝ → ℝ → Fin n → ℝ}
    {v₁ v₂ : ℝ → Fin n → ℝ} {ξ₁ ξ₂ : Fin N → ℝ} {x : ℝ}
    (hintv : Integrable (fun y : ℝ ↦ ‖v₁ y - v₂ y‖))
    (hint₁ : ∀ᶠ ε in 𝓝[>] 0,
      Integrable (fun y : ℝ ↦ ‖γ ε y - firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε y‖))
    (hint₂ : ∀ᶠ ε in 𝓝[>] 0,
      Integrable (fun y : ℝ ↦ ‖γ ε y - firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε y‖))
    (htend₁ : Tendsto
      (fun ε ↦ ε⁻¹ * ∫ y : ℝ, ‖γ ε y - firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε y‖)
      (𝓝[>] 0) (𝓝 0))
    (htend₂ : Tendsto
      (fun ε ↦ ε⁻¹ * ∫ y : ℝ, ‖γ ε y - firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε y‖)
      (𝓝[>] 0) (𝓝 0))
    (hc₁ : ContinuousAt v₁ x) (hc₂ : ContinuousAt v₂ x) :
    v₁ x = v₂ x := by
  have hae := ae_eq_of_firstOrderVariation_approx hintv hint₁ hint₂ htend₁ htend₂
  by_contra hne
  have hpre : (fun y : ℝ ↦ v₁ y - v₂ y) ⁻¹' {w : Fin n → ℝ | w ≠ 0} ∈ 𝓝 x :=
    (hc₁.sub hc₂).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne))
  have hmem : {y : ℝ | v₁ y ≠ v₂ y} ∈ 𝓝 x :=
    Filter.mem_of_superset hpre fun y hy ↦ sub_ne_zero.mp hy
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  exact (Metric.measure_ball_pos volume x hε).ne' (measure_mono_null hball (ae_iff.mp hae))

/-- Pairwise disjointness of closed $\delta$-neighborhoods around strictly ordered jump positions
$x_0 < \dots < x_{N-1}$. -/
lemma exists_disjoint_jump_neighborhoods {N : ℕ} {xJ : Fin N → ℝ} (hxJ : StrictMono xJ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α β : Fin N, α ≠ β →
      Disjoint (Icc (xJ α - δ) (xJ α + δ)) (Icc (xJ β - δ) (xJ β + δ)) := by
  classical
  let offDiag : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  by_cases hne : offDiag.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ :=
      Finset.exists_min_image offDiag (fun p : Fin N × Fin N ↦ |xJ p.1 - xJ p.2| / 3) hne
    have hne₀ : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
    have hδ : 0 < |xJ p₀.1 - xJ p₀.2| / 3 :=
      div_pos (abs_pos.mpr (sub_ne_zero.mpr (hxJ.injective.ne hne₀))) (by norm_num)
    refine ⟨|xJ p₀.1 - xJ p₀.2| / 3, hδ, fun α β hαβ ↦ ?_⟩
    rw [Set.disjoint_left]
    intro x hxα hxβ
    have hle : |xJ p₀.1 - xJ p₀.2| / 3 ≤ |xJ α - xJ β| / 3 :=
      hmin (α, β) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαβ⟩)
    have h1 : |x - xJ α| ≤ |xJ p₀.1 - xJ p₀.2| / 3 :=
      abs_le.mpr ⟨by linarith [hxα.1], by linarith [hxα.2]⟩
    have h2 : |x - xJ β| ≤ |xJ p₀.1 - xJ p₀.2| / 3 :=
      abs_le.mpr ⟨by linarith [hxβ.1], by linarith [hxβ.2]⟩
    have htri : |xJ α - xJ β| ≤ |x - xJ α| + |x - xJ β| := by
      have hsub : xJ α - xJ β = (x - xJ β) - (x - xJ α) := by ring
      rw [hsub]
      linarith [abs_sub (x - xJ β) (x - xJ α)]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun α β hαβ ↦ ?_⟩
    have : (α, β) ∈ (∅ : Finset (Fin N × Fin N)) :=
      hne ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαβ⟩
    simp at this

/-- Sharp uniqueness of the jump shift vector $\xi \in \mathbb{R}^N$ from the $o(\varepsilon)$
$L^1$ first-order approximation condition alone (independently of right-differentiability of the
jump curves), assuming strictly ordered jump locations and nontrivial jump amplitudes
$u^+_\alpha \neq u^-_\alpha$. -/
theorem shift_eq_of_firstOrderVariation_approx {u : ℝ → Fin n → ℝ} {xJ : Fin N → ℝ}
    {uMinus uPlus : Fin N → Fin n → ℝ} {γ : ℝ → ℝ → Fin n → ℝ}
    {v₁ v₂ : ℝ → Fin n → ℝ} {ξ₁ ξ₂ : Fin N → ℝ}
    (hxJ : StrictMono xJ) (hjump : ∀ α : Fin N, uPlus α ≠ uMinus α)
    (hintv : Integrable (fun x : ℝ ↦ ‖v₁ x - v₂ x‖))
    (hint₁ : ∀ᶠ ε in 𝓝[>] 0,
      Integrable (fun x : ℝ ↦ ‖γ ε x - firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x‖))
    (hint₂ : ∀ᶠ ε in 𝓝[>] 0,
      Integrable (fun x : ℝ ↦ ‖γ ε x - firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x‖))
    (htend₁ : Tendsto
      (fun ε ↦ ε⁻¹ * ∫ x : ℝ, ‖γ ε x - firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x‖)
      (𝓝[>] 0) (𝓝 0))
    (htend₂ : Tendsto
      (fun ε ↦ ε⁻¹ * ∫ x : ℝ, ‖γ ε x - firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x‖)
      (𝓝[>] 0) (𝓝 0)) :
    ξ₁ = ξ₂ := by
  have hv_ae : v₁ =ᵐ[volume] v₂ :=
    ae_eq_of_firstOrderVariation_approx hintv hint₁ hint₂ htend₁ htend₂
  obtain ⟨δ, hδ, hdisj⟩ := exists_disjoint_jump_neighborhoods hxJ
  let M : ℝ := 1 + ∑ α : Fin N, (|ξ₁ α| + |ξ₂ α|)
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ α : Fin N, (|ξ₁ α| + |ξ₂ α|) :=
      Finset.sum_nonneg fun α _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hM_ge₁ : ∀ α : Fin N, |ξ₁ α| ≤ M := fun α ↦ by
    have hmem : |ξ₁ α| + |ξ₂ α| ≤ ∑ β : Fin N, (|ξ₁ β| + |ξ₂ β|) :=
      Finset.single_le_sum (f := fun β : Fin N ↦ |ξ₁ β| + |ξ₂ β|)
        (fun β _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ α)
    linarith [abs_nonneg (ξ₂ α)]
  have hM_ge₂ : ∀ α : Fin N, |ξ₂ α| ≤ M := fun α ↦ by
    have hmem : |ξ₁ α| + |ξ₂ α| ≤ ∑ β : Fin N, (|ξ₁ β| + |ξ₂ β|) :=
      Finset.single_le_sum (f := fun β : Fin N ↦ |ξ₁ β| + |ξ₂ β|)
        (fun β _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ α)
    linarith [abs_nonneg (ξ₁ α)]
  have hle : ∀ᶠ ε in 𝓝[>] 0,
      (∑ α : Fin N, |ξ₁ α - ξ₂ α| * ‖uPlus α - uMinus α‖) ≤
        ε⁻¹ * (∫ x : ℝ, ‖γ ε x - firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x‖) +
        ε⁻¹ * (∫ x : ℝ, ‖γ ε x - firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x‖) := by
    have hsmall : Ioo (0 : ℝ) (δ / M) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (div_pos hδ hM_pos)
    filter_upwards [hsmall, hint₁, hint₂] with ε hε hi₁ hi₂
    have hεpos : 0 < ε := hε.1
    have hεM : ε * M < δ := (lt_div_iff₀ hM_pos).mp hε.2
    let Jdiff : Fin N → ℝ → Fin n → ℝ := fun α x ↦
      singleJumpShift (uMinus α) (uPlus α) (xJ α) (ξ₁ α) ε x -
        singleJumpShift (uMinus α) (uPlus α) (xJ α) (ξ₂ α) ε x
    have hsupp : ∀ α : Fin N, ∀ x : ℝ, x ∉ Icc (xJ α - δ) (xJ α + δ) → Jdiff α x = 0 := by
      intro α x hx
      have hnot₁ := not_mem_shift_Icc_of_not_mem_ball hεpos.le
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM_ge₁ α) hεpos.le) hεM) hx
      have hnot₂ := not_mem_shift_Icc_of_not_mem_ball hεpos.le
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM_ge₂ α) hεpos.le) hεM) hx
      simp [Jdiff, singleJumpShift_of_not_mem hεpos.le hnot₁,
        singleJumpShift_of_not_mem hεpos.le hnot₂]
    have hnorm_sum : ∀ x : ℝ, ‖∑ α : Fin N, Jdiff α x‖ = ∑ α : Fin N, ‖Jdiff α x‖ := by
      intro x
      by_cases hex : ∃ α₀ : Fin N, x ∈ Icc (xJ α₀ - δ) (xJ α₀ + δ)
      · obtain ⟨α₀, hα₀⟩ := hex
        have hother : ∀ β : Fin N, β ≠ α₀ → Jdiff β x = 0 := fun β hβ ↦
          hsupp β x (Set.disjoint_right.mp (hdisj β α₀ hβ) hα₀)
        rw [Finset.sum_eq_single α₀ (fun β _ hβ ↦ hother β hβ) (by simp),
          Finset.sum_eq_single α₀ (fun β _ hβ ↦ by rw [hother β hβ, norm_zero]) (by simp)]
      · push Not at hex
        rw [Finset.sum_eq_zero (fun α _ ↦ hsupp α x (hex α)), norm_zero,
          Finset.sum_eq_zero (fun α _ ↦ by rw [hsupp α x (hex α), norm_zero])]
    have hpt_ae : ∀ᵐ x ∂volume,
        (∑ α : Fin N, ‖Jdiff α x‖) ≤
          ‖γ ε x - firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x‖ +
          ‖γ ε x - firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x‖ := by
      filter_upwards [hv_ae] with x hx
      have hdiff : firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x -
          firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x = ∑ α : Fin N, Jdiff α x := by
        simp only [firstOrderVariation_def, hx, Jdiff]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      have htri := norm_sub_le
        (firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x - γ ε x)
        (firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x - γ ε x)
      rw [sub_sub_sub_cancel_right, hdiff, hnorm_sum x] at htri
      have hr1 := norm_sub_rev (firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x) (γ ε x)
      have hr2 := norm_sub_rev (firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x) (γ ε x)
      linarith
    have hint_J : ∀ α : Fin N, Integrable (fun x : ℝ ↦ ‖Jdiff α x‖) := fun α ↦
      ((integrable_singleJumpShift (uMinus α) (uPlus α) (xJ α) (ξ₁ α) ε).sub
        (integrable_singleJumpShift (uMinus α) (uPlus α) (xJ α) (ξ₂ α) ε)).norm
    have hint_le :
        (∫ x : ℝ, ∑ α : Fin N, ‖Jdiff α x‖) ≤
          ∫ x : ℝ, (‖γ ε x - firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x‖ +
            ‖γ ε x - firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x‖) :=
      integral_mono_ae (integrable_finsetSum _ fun α _ ↦ hint_J α) (hi₁.add hi₂) hpt_ae
    rw [integral_finsetSum _ fun α _ ↦ hint_J α, integral_add hi₁ hi₂] at hint_le
    have hsum_eval :
        (∑ α : Fin N, ∫ x : ℝ, ‖Jdiff α x‖) =
          ε * ∑ α : Fin N, |ξ₁ α - ξ₂ α| * ‖uPlus α - uMinus α‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [integral_norm_singleJumpShift_sub hεpos.le]; ring
    rw [hsum_eval] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hεpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hεpos.ne', one_mul, mul_add] at hmul
  have htend :
      Tendsto
        (fun ε ↦
          ε⁻¹ * (∫ x : ℝ, ‖γ ε x - firstOrderVariation u v₁ xJ ξ₁ uMinus uPlus ε x‖) +
          ε⁻¹ * (∫ x : ℝ, ‖γ ε x - firstOrderVariation u v₂ xJ ξ₂ uMinus uPlus ε x‖))
        (𝓝[>] 0) (𝓝 0) := by
    simpa using htend₁.add htend₂
  have hsum_zero : ∑ α : Fin N, |ξ₁ α - ξ₂ α| * ‖uPlus α - uMinus α‖ = 0 :=
    le_antisymm (ge_of_tendsto htend hle)
      (Finset.sum_nonneg fun α _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
  rw [Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦
    mul_nonneg (abs_nonneg _) (norm_nonneg _)] at hsum_zero
  ext α
  have hterm := hsum_zero α (Finset.mem_univ α)
  have hnorm_ne : ‖uPlus α - uMinus α‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hjump α))
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_right hnorm_ne))

/-- Uniqueness of the shift component $\xi$ of a generated GTV: since $[0, \infty)$ has unique
differentiability at $0$, the right derivatives
$\xi_\alpha = \partial_\varepsilon^+ x^\varepsilon_\alpha(0)$ are uniquely determined by `xEps`. -/
theorem eq_of_generatesGTV_shift {u : ℝ → Fin n → ℝ} {xJ : Fin N → ℝ}
    {uMinus uPlus : Fin N → Fin n → ℝ} {γ : ℝ → ℝ → Fin n → ℝ} {xEps : ℝ → Fin N → ℝ}
    {v₁ v₂ : ℝ → Fin n → ℝ} {ξ₁ ξ₂ : Fin N → ℝ}
    (h₁ : GeneratesGTV u xJ uMinus uPlus γ xEps v₁ ξ₁)
    (h₂ : GeneratesGTV u xJ uMinus uPlus γ xEps v₂ ξ₂) :
    ξ₁ = ξ₂ := by
  ext α
  rw [← (h₁.1 α).derivWithin (uniqueDiffWithinAt_Ici 0),
    ← (h₂.1 α).derivWithin (uniqueDiffWithinAt_Ici 0)]

/-- Uniqueness of a generalized tangent vector in $L^1(\mathbb{R}) \times \mathbb{R}^N$: if the
same path $(\gamma, x^\varepsilon)$ generates both $(v_1, \xi_1)$ and $(v_2, \xi_2)$, and
$\|v_1 - v_2\|$ is integrable on $\mathbb{R}$, then $\xi_1 = \xi_2$ and $v_1 = v_2$ almost
everywhere. -/
theorem eq_of_generatesGTV_ae {u : ℝ → Fin n → ℝ} {xJ : Fin N → ℝ}
    {uMinus uPlus : Fin N → Fin n → ℝ} {γ : ℝ → ℝ → Fin n → ℝ} {xEps : ℝ → Fin N → ℝ}
    {v₁ v₂ : ℝ → Fin n → ℝ} {ξ₁ ξ₂ : Fin N → ℝ}
    (h₁ : GeneratesGTV u xJ uMinus uPlus γ xEps v₁ ξ₁)
    (h₂ : GeneratesGTV u xJ uMinus uPlus γ xEps v₂ ξ₂)
    (hintv : Integrable (fun x : ℝ ↦ ‖v₁ x - v₂ x‖)) :
    ξ₁ = ξ₂ ∧ v₁ =ᵐ[volume] v₂ :=
  ⟨eq_of_generatesGTV_shift h₁ h₂,
    ae_eq_of_firstOrderVariation_approx hintv h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2⟩

/-- Pointwise uniqueness at any point where both generated GTV fields $v_1, v_2$ are continuous. -/
theorem eq_of_generatesGTV_of_continuousAt {u : ℝ → Fin n → ℝ} {xJ : Fin N → ℝ}
    {uMinus uPlus : Fin N → Fin n → ℝ} {γ : ℝ → ℝ → Fin n → ℝ} {xEps : ℝ → Fin N → ℝ}
    {v₁ v₂ : ℝ → Fin n → ℝ} {ξ₁ ξ₂ : Fin N → ℝ} {x : ℝ}
    (h₁ : GeneratesGTV u xJ uMinus uPlus γ xEps v₁ ξ₁)
    (h₂ : GeneratesGTV u xJ uMinus uPlus γ xEps v₂ ξ₂)
    (hintv : Integrable (fun y : ℝ ↦ ‖v₁ y - v₂ y‖))
    (hc₁ : ContinuousAt v₁ x) (hc₂ : ContinuousAt v₂ x) :
    v₁ x = v₂ x :=
  eq_of_firstOrderVariation_approx_of_continuousAt hintv h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2 hc₁ hc₂

/-! #### General Parametrized Translating-Jump Witness and Non-Vacuity Witnesses -/

/-- Single-jump step profile equal to $u^-$ for $x < x_0$ and $u^+$ for $x \ge x_0$. -/
@[expose] noncomputable def translatingJumpProfile (uMinus uPlus : Fin n → ℝ) (x₀ x : ℝ) :
    Fin n → ℝ :=
  if x < x₀ then uMinus else uPlus

lemma translatingJumpProfile_def (uMinus uPlus : Fin n → ℝ) (x₀ x : ℝ) :
    translatingJumpProfile uMinus uPlus x₀ x = if x < x₀ then uMinus else uPlus := rfl

@[simp, grind =]
lemma translatingJumpProfile_of_lt {uMinus uPlus : Fin n → ℝ} {x₀ x : ℝ} (h : x < x₀) :
    translatingJumpProfile uMinus uPlus x₀ x = uMinus := by
  simp [translatingJumpProfile, h]

@[simp, grind =]
lemma translatingJumpProfile_of_ge {uMinus uPlus : Fin n → ℝ} {x₀ x : ℝ} (h : x₀ ≤ x) :
    translatingJumpProfile uMinus uPlus x₀ x = uPlus := by
  simp [translatingJumpProfile, not_lt.mpr h]

/-- Translating-jump one-parameter family
$\gamma(\varepsilon, x) = \varepsilon v(x) +
\mathrm{translatingJumpProfile}(u^-, u^+, x_0 + \varepsilon \xi, x)$. -/
@[expose] noncomputable def translatingJumpVariation (uMinus uPlus : Fin n → ℝ) (x₀ : ℝ)
    (v : ℝ → Fin n → ℝ) (ξ ε x : ℝ) : Fin n → ℝ :=
  ε • v x + translatingJumpProfile uMinus uPlus (x₀ + ε * ξ) x

lemma translatingJumpVariation_def (uMinus uPlus : Fin n → ℝ) (x₀ : ℝ)
    (v : ℝ → Fin n → ℝ) (ξ ε x : ℝ) :
    translatingJumpVariation uMinus uPlus x₀ v ξ ε x =
      ε • v x + translatingJumpProfile uMinus uPlus (x₀ + ε * ξ) x := rfl

@[simp, grind =]
lemma translatingJumpVariation_zero (uMinus uPlus : Fin n → ℝ) (x₀ : ℝ)
    (v : ℝ → Fin n → ℝ) (ξ : ℝ) :
    translatingJumpVariation uMinus uPlus x₀ v ξ 0 = translatingJumpProfile uMinus uPlus x₀ := by
  ext x i; simp [translatingJumpVariation]

/-- For every globally $L$-Lipschitz integrable field $v : \mathbb{R} \to \mathbb{R}^n$, states
$u^-, u^+ \in \mathbb{R}^n$, base location $x_0 \in \mathbb{R}$, and shift rate
$\xi \in \mathbb{R}$, `translatingJumpVariation` is a regular variation on $[0, 1]$ with uniform
Lipschitz constant $L$ and jump curve $\varepsilon \mapsto x_0 + \varepsilon \xi$. -/
theorem isRegularVariation_translatingJumpVariation {L : ℝ≥0} {v : ℝ → Fin n → ℝ}
    (hv : LipschitzWith L v) (hv_int : Integrable v) (uMinus uPlus : Fin n → ℝ) (x₀ ξ : ℝ) :
    IsRegularVariation 1 (translatingJumpProfile uMinus uPlus x₀) (fun _ : Fin 1 ↦ x₀)
      (translatingJumpVariation uMinus uPlus x₀ v ξ) (fun ε _ ↦ x₀ + ε * ξ) := by
  have hv_norm_nn : 0 ≤ ∫ x : ℝ, ‖v x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  let L_path : ℝ≥0 :=
    ⟨∫ x : ℝ, ‖v x‖, hv_norm_nn⟩ +
      ⟨|ξ| * ‖uPlus - uMinus‖, mul_nonneg (abs_nonneg _) (norm_nonneg _)⟩
  refine ⟨zero_lt_one, translatingJumpVariation_zero uMinus uPlus x₀ v ξ, by ext; simp,
    fun _ ↦ (continuous_const.add (continuous_id.mul continuous_const)).continuousOn,
    ⟨L_path, fun ε₁ _ ε₂ _ ↦ ?_⟩, L, ?_⟩
  · set c₁ := x₀ + ε₁ * ξ
    set c₂ := x₀ + ε₂ * ξ
    have hjump_ae :
        (fun x : ℝ ↦ translatingJumpProfile uMinus uPlus c₁ x -
          translatingJumpProfile uMinus uPlus c₂ x) =ᵐ[volume]
        fun x : ℝ ↦ ((Ioi c₁).indicator (fun _ ↦ (1 : ℝ)) x -
          (Ioi c₂).indicator (fun _ ↦ (1 : ℝ)) x) • (uPlus - uMinus) := by
      have hfin : ({c₁, c₂} : Set ℝ).Finite := Set.toFinite _
      filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero volume)] with x hx
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
      have hsub : ∀ c : ℝ, x ≠ c →
          translatingJumpProfile uMinus uPlus c x =
            uMinus + (Ioi c).indicator (fun _ ↦ (1 : ℝ)) x • (uPlus - uMinus) := fun c hxc ↦ by
        by_cases hlt : x < c
        · rw [translatingJumpProfile_of_lt hlt,
            Set.indicator_of_notMem (show x ∉ Ioi c from not_lt.mpr hlt.le), zero_smul, add_zero]
        · have hgt : c < x := lt_of_le_of_ne (not_lt.mp hlt) hxc.symm
          rw [translatingJumpProfile_of_ge hgt.le,
            Set.indicator_of_mem (show x ∈ Ioi c from hgt), one_smul, add_sub_cancel]
      rw [hsub c₁ hx.1, hsub c₂ hx.2, add_sub_add_left_eq_sub, ← sub_smul]
    let gJump : ℝ → ℝ :=
      fun x ↦ (Ioc (min c₁ c₂) (max c₁ c₂)).indicator (fun _ ↦ (1 : ℝ)) x * ‖uPlus - uMinus‖
    have hgJump_int : Integrable gJump :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))).mul_const ‖uPlus - uMinus‖
    have hnorm_jump_ae :
        (fun x : ℝ ↦ ‖translatingJumpProfile uMinus uPlus c₁ x -
          translatingJumpProfile uMinus uPlus c₂ x‖) =ᵐ[volume] gJump := by
      filter_upwards [hjump_ae] with x hx
      rw [hx, norm_smul, Real.norm_eq_abs, abs_indicator_Ioi_sub c₁ c₂ x]
    have hrearr : ∀ x : ℝ,
        translatingJumpVariation uMinus uPlus x₀ v ξ ε₁ x -
          translatingJumpVariation uMinus uPlus x₀ v ξ ε₂ x =
        (ε₁ - ε₂) • v x + (translatingJumpProfile uMinus uPlus c₁ x -
          translatingJumpProfile uMinus uPlus c₂ x) := fun x ↦ by
      ext i
      simp only [translatingJumpVariation_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, c₁, c₂]
      ring
    have hdiff_int : Integrable (fun x : ℝ ↦
        translatingJumpVariation uMinus uPlus x₀ v ξ ε₁ x -
          translatingJumpVariation uMinus uPlus x₀ v ξ ε₂ x) := by
      have hj_int : Integrable (fun x : ℝ ↦ translatingJumpProfile uMinus uPlus c₁ x -
          translatingJumpProfile uMinus uPlus c₂ x) := by
        have hind_int : Integrable (fun x : ℝ ↦
            ((Ioi c₁).indicator (fun _ ↦ (1 : ℝ)) x -
              (Ioi c₂).indicator (fun _ ↦ (1 : ℝ)) x) • (uPlus - uMinus)) := by
          refine Integrable.mono' hgJump_int ?_ ?_
          · exact (((measurable_const.indicator measurableSet_Ioi).sub
              (measurable_const.indicator measurableSet_Ioi)).smul_const
              (uPlus - uMinus)).aestronglyMeasurable
          · filter_upwards with x
            rw [norm_smul, Real.norm_eq_abs, abs_indicator_Ioi_sub c₁ c₂ x]
        exact hind_int.congr hjump_ae.symm
      exact ((hv_int.smul (ε₁ - ε₂)).add hj_int).congr
        (Eventually.of_forall fun x ↦ (hrearr x).symm)
    refine ⟨hdiff_int.norm, ?_⟩
    have hbound_ae :
        (fun x : ℝ ↦ ‖translatingJumpVariation uMinus uPlus x₀ v ξ ε₁ x -
          translatingJumpVariation uMinus uPlus x₀ v ξ ε₂ x‖) ≤ᵐ[volume]
        fun x : ℝ ↦ |ε₁ - ε₂| * ‖v x‖ + gJump x := by
      filter_upwards [hnorm_jump_ae] with x hx
      rw [hrearr x]
      calc
        ‖(ε₁ - ε₂) • v x + (translatingJumpProfile uMinus uPlus c₁ x -
            translatingJumpProfile uMinus uPlus c₂ x)‖
            ≤ ‖(ε₁ - ε₂) • v x‖ + ‖translatingJumpProfile uMinus uPlus c₁ x -
                translatingJumpProfile uMinus uPlus c₂ x‖ := norm_add_le _ _
        _ = |ε₁ - ε₂| * ‖v x‖ + gJump x := by rw [norm_smul, Real.norm_eq_abs, hx]
    have hmaj_int : Integrable (fun x : ℝ ↦ |ε₁ - ε₂| * ‖v x‖ + gJump x) :=
      (hv_int.norm.const_mul |ε₁ - ε₂|).add hgJump_int
    have hint_gJump : ∫ x : ℝ, gJump x = |ε₁ - ε₂| * (|ξ| * ‖uPlus - uMinus‖) := by
      dsimp [gJump]
      rw [integral_mul_const, integral_indicator_const (1 : ℝ) measurableSet_Ioc]
      have hsub : max c₁ c₂ - min c₁ c₂ = |ε₁ - ε₂| * |ξ| := by
        rw [max_sub_min_eq_abs, abs_sub_comm]
        have hc : c₁ - c₂ = (ε₁ - ε₂) * ξ := by simp only [c₁, c₂]; ring
        rw [hc, abs_mul]
      simp only [smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, hsub,
        ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (abs_nonneg _)), mul_assoc]
    calc
      (∫ x : ℝ, ‖translatingJumpVariation uMinus uPlus x₀ v ξ ε₁ x -
          translatingJumpVariation uMinus uPlus x₀ v ξ ε₂ x‖)
          ≤ ∫ x : ℝ, (|ε₁ - ε₂| * ‖v x‖ + gJump x) :=
            integral_mono_ae hdiff_int.norm hmaj_int hbound_ae
      _ = |ε₁ - ε₂| * (∫ x : ℝ, ‖v x‖) + |ε₁ - ε₂| * (|ξ| * ‖uPlus - uMinus‖) := by
            rw [integral_add (hv_int.norm.const_mul _) hgJump_int, integral_const_mul, hint_gJump]
      _ = (L_path : ℝ) * |ε₁ - ε₂| := by
            change |ε₁ - ε₂| * (∫ x : ℝ, ‖v x‖) + |ε₁ - ε₂| * (|ξ| * ‖uPlus - uMinus‖) =
              ((∫ x : ℝ, ‖v x‖) + |ξ| * ‖uPlus - uMinus‖) * |ε₁ - ε₂|
            ring
  · intro ε hε
    refine ⟨fun i j hij ↦ absurd hij (by fin_cases i; fin_cases j; simp),
      fun a b hab x hx y hy ↦ ?_⟩
    set c := x₀ + ε * ξ
    have hsame : translatingJumpProfile uMinus uPlus c x =
        translatingJumpProfile uMinus uPlus c y := by
      by_cases hxc : x < c
      · have hyc : y < c := by
          by_contra hcy; push Not at hcy; exact hab 0 ⟨lt_trans hx.1 hxc, lt_of_le_of_lt hcy hy.2⟩
        simp [hxc, hyc]
      · have hyc : ¬ y < c := fun hlt ↦ by
          push Not at hxc; exact hab 0 ⟨lt_trans hy.1 hlt, lt_of_le_of_lt hxc hx.2⟩
        simp [translatingJumpProfile, hxc, hyc]
    rw [translatingJumpVariation_def, translatingJumpVariation_def, hsame,
      edist_add_right, edist_smul₀]
    have hε_le : (‖ε‖₊ : ℝ≥0∞) ≤ 1 := by
      exact_mod_cast (show ‖ε‖ ≤ 1 by rw [Real.norm_of_nonneg hε.1]; exact hε.2)
    calc
      (‖ε‖₊ : ℝ≥0∞) * edist (v x) (v y)
          ≤ 1 * edist (v x) (v y) := mul_le_mul_left hε_le _
      _ = edist (v x) (v y) := one_mul _
      _ ≤ L * edist x y := hv x y

/-- For arbitrary states $u^-, u^+ \in \mathbb{R}^n$, base location $x_0 \in \mathbb{R}$,
tangent field $v : \mathbb{R} \to \mathbb{R}^n$, and shift rate $\xi \in \mathbb{R}$,
`translatingJumpVariation` agrees with `firstOrderVariation` almost everywhere for every
$\varepsilon > 0$ and therefore generates the generalized tangent vector $(v, \xi)$. -/
theorem generatesGTV_translatingJumpVariation (uMinus uPlus : Fin n → ℝ) (x₀ : ℝ)
    (v : ℝ → Fin n → ℝ) (ξ : ℝ) :
    GeneratesGTV (translatingJumpProfile uMinus uPlus x₀) (fun _ : Fin 1 ↦ x₀)
      (fun _ ↦ uMinus) (fun _ ↦ uPlus) (translatingJumpVariation uMinus uPlus x₀ v ξ)
      (fun ε _ ↦ x₀ + ε * ξ) v (fun _ ↦ ξ) := by
  have hderiv : ∀ _ : Fin 1, HasDerivWithinAt (fun ε : ℝ ↦ x₀ + ε * ξ) ξ (Ici 0) 0 := fun _ ↦ by
    have h : HasDerivAt (fun ε : ℝ ↦ x₀ + ε * ξ) (1 * ξ) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const ξ).const_add x₀
    simpa using h.hasDerivWithinAt
  have hae_zero : ∀ {ε : ℝ}, 0 < ε →
      (fun x : ℝ ↦ ‖translatingJumpVariation uMinus uPlus x₀ v ξ ε x -
        firstOrderVariation (translatingJumpProfile uMinus uPlus x₀) v
          (fun _ : Fin 1 ↦ x₀) (fun _ ↦ ξ) (fun _ ↦ uMinus) (fun _ ↦ uPlus) ε x‖) =ᵐ[volume]
      fun _ : ℝ ↦ (0 : ℝ) := by
    intro ε hε
    have hfin : ({x₀, x₀ + ε * ξ} : Set ℝ).Finite := Set.toFinite _
    filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero volume)] with x hx
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    have hprof : translatingJumpProfile uMinus uPlus (x₀ + ε * ξ) x -
        translatingJumpProfile uMinus uPlus x₀ x =
        ((Ioi (x₀ + ε * ξ)).indicator (fun _ ↦ (1 : ℝ)) x -
          (Ioi x₀).indicator (fun _ ↦ (1 : ℝ)) x) • (uPlus - uMinus) := by
      have hsub : ∀ c : ℝ, x ≠ c →
          translatingJumpProfile uMinus uPlus c x =
            uMinus + (Ioi c).indicator (fun _ ↦ (1 : ℝ)) x • (uPlus - uMinus) := fun c hxc ↦ by
        by_cases hlt : x < c
        · rw [translatingJumpProfile_of_lt hlt,
            Set.indicator_of_notMem (show x ∉ Ioi c from not_lt.mpr hlt.le), zero_smul, add_zero]
        · have hgt : c < x := lt_of_le_of_ne (not_lt.mp hlt) hxc.symm
          rw [translatingJumpProfile_of_ge hgt.le,
            Set.indicator_of_mem (show x ∈ Ioi c from hgt), one_smul, add_sub_cancel]
      rw [hsub (x₀ + ε * ξ) hx.2, hsub x₀ hx.1, add_sub_add_left_eq_sub, ← sub_smul]
    have hsjs := singleJumpShift_eq_indicator_sub_of_ne (uMinus := uMinus) (uPlus := uPlus)
      hε.le hx.1 hx.2
    have hdiff : translatingJumpVariation uMinus uPlus x₀ v ξ ε x -
        firstOrderVariation (translatingJumpProfile uMinus uPlus x₀) v
          (fun _ : Fin 1 ↦ x₀) (fun _ ↦ ξ) (fun _ ↦ uMinus) (fun _ ↦ uPlus) ε x = 0 := by
      rw [translatingJumpVariation_def, firstOrderVariation_def, Fin.sum_univ_one]
      have hrearr :
          ε • v x + translatingJumpProfile uMinus uPlus (x₀ + ε * ξ) x -
              (translatingJumpProfile uMinus uPlus x₀ x + ε • v x +
                singleJumpShift uMinus uPlus x₀ ξ ε x) =
            (translatingJumpProfile uMinus uPlus (x₀ + ε * ξ) x -
              translatingJumpProfile uMinus uPlus x₀ x) -
              singleJumpShift uMinus uPlus x₀ ξ ε x := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hrearr, hprof, hsjs, sub_self]
    rw [hdiff, norm_zero]
  refine ⟨hderiv, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (integrable_zero ℝ ℝ volume).congr (hae_zero hε).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [integral_congr_ae (hae_zero hε), integral_zero, mul_zero]

/-- Positive witness for `IsPiecewiseLipschitzWithJumps` on `Fin 2 → ℝ` with a genuine jump. -/
theorem exists_isPiecewiseLipschitzWithJumps :
    ∃ (L : ℝ≥0) (xJ : Fin 1 → ℝ) (u : ℝ → Fin 2 → ℝ),
      u (-1) ≠ u 1 ∧ IsPiecewiseLipschitzWithJumps L xJ u := by
  obtain ⟨L, hL⟩ := (isRegularVariation_translatingJumpVariation
    (LipschitzWith.const (0 : Fin 2 → ℝ)) (integrable_zero _ _ _) ![0, 0] ![1, 0] 0
    1).isPiecewiseLipschitzWithJumps_base
  exact ⟨L, fun _ ↦ 0, translatingJumpProfile ![0, 0] ![1, 0] 0, fun h ↦ by
    have h0 := congrFun h 0; norm_num [translatingJumpProfile] at h0, hL⟩

/-- Negative witness for `IsPiecewiseLipschitzWithJumps` on `Fin 2 → ℝ`. -/
theorem exists_not_isPiecewiseLipschitzWithJumps :
    ∃ (L : ℝ≥0) (xJ : Fin 1 → ℝ) (u : ℝ → Fin 2 → ℝ),
      ¬ IsPiecewiseLipschitzWithJumps L xJ u := by
  refine ⟨0, fun _ ↦ 0, fun x _ ↦ x, fun h ↦ ?_⟩
  have h12 := h.2 1 3 (fun _ hα ↦ by linarith [hα.1])
    (show (1.5 : ℝ) ∈ Ioo 1 3 by norm_num) (show (2.5 : ℝ) ∈ Ioo 1 3 by norm_num)
  simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, edist_eq_zero] at h12
  have h0 := congrFun h12 0; norm_num at h0

/-- Positive witness for `IsRegularVariation` on `Fin 2 → ℝ` with a moving shock. -/
theorem exists_isRegularVariation :
    ∃ (ε₀ : ℝ) (u : ℝ → Fin 2 → ℝ) (xJ : Fin 1 → ℝ)
      (γ : ℝ → ℝ → Fin 2 → ℝ) (xEps : ℝ → Fin 1 → ℝ),
      IsRegularVariation ε₀ u xJ γ xEps :=
  ⟨1, translatingJumpProfile ![0, 0] ![1, 0] 0, fun _ ↦ 0,
    translatingJumpVariation ![0, 0] ![1, 0] 0 0 1, fun ε _ ↦ 0 + ε * 1,
    isRegularVariation_translatingJumpVariation (LipschitzWith.const (0 : Fin 2 → ℝ))
      (integrable_zero _ _ _) ![0, 0] ![1, 0] 0 1⟩

/-- Negative witness for `IsRegularVariation` on `Fin 2 → ℝ`. -/
theorem exists_not_isRegularVariation :
    ∃ (ε₀ : ℝ) (u : ℝ → Fin 2 → ℝ) (xJ : Fin 1 → ℝ)
      (γ : ℝ → ℝ → Fin 2 → ℝ) (xEps : ℝ → Fin 1 → ℝ),
      ¬ IsRegularVariation ε₀ u xJ γ xEps :=
  ⟨0, translatingJumpProfile ![0, 0] ![1, 0] 0, fun _ ↦ 0,
    translatingJumpVariation ![0, 0] ![1, 0] 0 0 1, fun ε _ ↦ 0 + ε * 1,
    fun h ↦ lt_irrefl 0 h.1⟩

/-- Positive witness for `GeneratesGTV` on `Fin 2 → ℝ` with a genuinely shifting jump. -/
theorem exists_generatesGTV :
    ∃ (u : ℝ → Fin 2 → ℝ) (xJ : Fin 1 → ℝ) (uMinus uPlus : Fin 1 → Fin 2 → ℝ)
      (γ : ℝ → ℝ → Fin 2 → ℝ) (xEps : ℝ → Fin 1 → ℝ)
      (v : ℝ → Fin 2 → ℝ) (ξ : Fin 1 → ℝ),
      ξ 0 ≠ 0 ∧ GeneratesGTV u xJ uMinus uPlus γ xEps v ξ :=
  ⟨translatingJumpProfile ![0, 0] ![1, 0] 0, fun _ : Fin 1 ↦ 0, fun _ ↦ ![0, 0], fun _ ↦ ![1, 0],
    translatingJumpVariation ![0, 0] ![1, 0] 0 0 1, fun ε _ ↦ 0 + ε * 1, 0, fun _ ↦ 1,
    one_ne_zero, generatesGTV_translatingJumpVariation ![0, 0] ![1, 0] 0 0 1⟩

/-- Negative witness for `GeneratesGTV` on `Fin 2 → ℝ`. -/
theorem exists_not_generatesGTV :
    ∃ (u : ℝ → Fin 2 → ℝ) (xJ : Fin 1 → ℝ) (uMinus uPlus : Fin 1 → Fin 2 → ℝ)
      (γ : ℝ → ℝ → Fin 2 → ℝ) (xEps : ℝ → Fin 1 → ℝ)
      (v : ℝ → Fin 2 → ℝ) (ξ : Fin 1 → ℝ),
      ¬ GeneratesGTV u xJ uMinus uPlus γ xEps v ξ := by
  refine ⟨translatingJumpProfile ![0, 0] ![1, 0] 0, fun _ : Fin 1 ↦ 0,
    fun _ : Fin 1 ↦ ![0, 0], fun _ : Fin 1 ↦ ![1, 0],
    fun _ ↦ translatingJumpProfile ![0, 0] ![1, 0] 0, fun _ (_ : Fin 1) ↦ 0, 0,
    fun _ : Fin 1 ↦ 1, fun h ↦ ?_⟩
  have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ici 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt
  have heq : (1 : ℝ) = 0 :=
    ((h.1 0).derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (h0.derivWithin (uniqueDiffWithinAt_Ici 0))
  norm_num at heq

/-! #### Hypothesis-Sharpness Counterexamples (under standard Lean axioms) (Wave Splitting and
  Rarefaction Blowup) -/

/-- Exact Riemann solution at time $t$ for the $2 \times 2$ diagonal linear hyperbolic system
$\partial_t u + \mathrm{diag}(-1, 1)\,\partial_x u = 0$ with a single initial jump at $x = 0$ of
amplitudes $(a, b) \neq (0, 0)$ in both characteristic families: for every $t > 0$, the single
initial discontinuity splits into two distinct jumps at $x = -t$ and $x = +t$. -/
@[expose] noncomputable def linearSplitProfile (a b t x : ℝ) : Fin 2 → ℝ :=
  ![if 0 ≤ x + t then a else 0, if 0 ≤ x - t then b else 0]

lemma linearSplitProfile_def (a b t x : ℝ) :
    linearSplitProfile a b t x = ![if 0 ≤ x + t then a else 0, if 0 ≤ x - t then b else 0] := rfl

/-- Wave-splitting sharpness obstruction for $n \ge 2$: if an initial $N = 1$ regular variation
violates single-family Rankine–Hugoniot compatibility by carrying non-zero jump components
$a \neq 0$ and $b \neq 0$ in two distinct characteristic families, then at every positive time
$t > 0$ its exact hyperbolic evolution `linearSplitProfile` cannot be piecewise $L$-Lipschitz with
any single jump location $x_{\mathrm{Eps}} : \mathrm{Fin}\, 1 \to \mathbb{R}$ and any Lipschitz
constant $L \in \mathbb{R}_{\ge 0}$. -/
theorem not_isPiecewiseLipschitzWithJumps_linearSplit {a b t : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (ht : 0 < t) (L : ℝ≥0) (xEps : Fin 1 → ℝ) :
    ¬ IsPiecewiseLipschitzWithJumps L xEps (linearSplitProfile a b t) := by
  intro h
  set c := xEps 0
  by_cases hc : c ≤ 0
  · -- On `(t / 2, 3 * t / 2)`, `c ≤ 0 < t / 2` avoids the interval, yet component 1 jumps at `t`.
    have hno : ∀ α : Fin 1, xEps α ∉ Ioo (t / 2) (3 * t / 2) := fun α hα ↦ by
      have h0 : α = 0 := Subsingleton.elim α 0
      subst h0; linarith [hα.1]
    have hlip := h.2 (t / 2) (3 * t / 2) hno
    have hcont : ContinuousOn (fun x ↦ linearSplitProfile a b t x 1) (Ioo (t / 2) (3 * t / 2)) :=
      (continuous_apply (1 : Fin 2)).comp_continuousOn hlip.continuousOn
    have ht_mem : t ∈ Ioo (t / 2) (3 * t / 2) := ⟨by linarith, by linarith⟩
    have hc_at : ContinuousAt (fun x ↦ linearSplitProfile a b t x 1) t :=
      hcont.continuousAt (isOpen_Ioo.mem_nhds ht_mem)
    have hval_t : linearSplitProfile a b t t 1 = b := by simp [linearSplitProfile]
    have hev_left : (fun x ↦ linearSplitProfile a b t x 1) =ᶠ[𝓝[<] t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < t)
      have hneg : ¬ (0 ≤ x - t) := by linarith
      simp [linearSplitProfile, hneg]
    have ht1 : Tendsto (fun x ↦ linearSplitProfile a b t x 1) (𝓝[<] t)
        (𝓝 (linearSplitProfile a b t t 1)) :=
      hc_at.tendsto.mono_left nhdsWithin_le_nhds
    rw [hval_t] at ht1
    have ht0 : Tendsto (fun x ↦ linearSplitProfile a b t x 1) (𝓝[<] t) (𝓝 0) :=
      tendsto_const_nhds.congr' hev_left.symm
    exact hb (tendsto_nhds_unique ht1 ht0)
  · -- `c > 0`: on `(-3 * t / 2, -t / 2)`, `c > 0 > -t / 2` avoids the interval, yet component 0
    -- jumps at `-t`.
    push Not at hc
    have hno : ∀ α : Fin 1, xEps α ∉ Ioo (-3 * t / 2) (-t / 2) := fun α hα ↦ by
      have h0 : α = 0 := Subsingleton.elim α 0
      subst h0; linarith [hα.2]
    have hlip := h.2 (-3 * t / 2) (-t / 2) hno
    have hcont : ContinuousOn (fun x ↦ linearSplitProfile a b t x 0)
        (Ioo (-3 * t / 2) (-t / 2)) :=
      (continuous_apply (0 : Fin 2)).comp_continuousOn hlip.continuousOn
    have ht_mem : -t ∈ Ioo (-3 * t / 2) (-t / 2) := ⟨by linarith, by linarith⟩
    have hc_at : ContinuousAt (fun x ↦ linearSplitProfile a b t x 0) (-t) :=
      hcont.continuousAt (isOpen_Ioo.mem_nhds ht_mem)
    have hval_t : linearSplitProfile a b t (-t) 0 = a := by simp [linearSplitProfile]
    have hev_left : (fun x ↦ linearSplitProfile a b t x 0) =ᶠ[𝓝[<] (-t)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < -t)
      have hneg : ¬ (0 ≤ x + t) := by linarith
      simp [linearSplitProfile, hneg]
    have ht1 : Tendsto (fun x ↦ linearSplitProfile a b t x 0) (𝓝[<] (-t))
        (𝓝 (linearSplitProfile a b t (-t) 0)) :=
      hc_at.tendsto.mono_left nhdsWithin_le_nhds
    rw [hval_t] at ht1
    have ht0 : Tendsto (fun x ↦ linearSplitProfile a b t x 0) (𝓝[<] (-t)) (𝓝 0) :=
      tendsto_const_nhds.congr' hev_left.symm
    exact ha (tendsto_nhds_unique ht1 ht0)

/-- Centered Burgers rarefaction wave fan at time $t > 0$ evolving from the expansive non-Lax step
$u(0, x) = -1$ ($x < 0$), $+1$ ($x \ge 0$): $u(t, x) = -1$ for $x \le -t$, $x / t$ for
$-t < x < t$, and $+1$ for $x \ge t$. -/
@[expose] noncomputable def rarefactionFanProfile (t x : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ if x ≤ -t then -1 else if t ≤ x then 1 else x / t

lemma rarefactionFanProfile_def (t x : ℝ) :
    rarefactionFanProfile t x = fun _ ↦ if x ≤ -t then -1 else if t ≤ x then 1 else x / t := rfl

/-- Lax-compressibility sharpness obstruction (rarefaction Lipschitz blowup): for any candidate
uniform Lipschitz bound $L \in \mathbb{R}_{\ge 0}$, there exists an arbitrarily short positive time
$t \in (0, 1]$ at which the centered rarefaction fan `rarefactionFanProfile t` generated by the
expansive jump $(-1, +1)$ fails `IsPiecewiseLipschitzWithJumps L xEps` for every single-jump
configuration $x_{\mathrm{Eps}} : \mathrm{Fin}\, 1 \to \mathbb{R}$. -/
theorem exists_not_isPiecewiseLipschitzWithJumps_rarefactionFan (L : ℝ≥0) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∀ xEps : Fin 1 → ℝ,
      ¬ IsPiecewiseLipschitzWithJumps L xEps (rarefactionFanProfile t) := by
  let t : ℝ := 1 / ((L : ℝ) + 2)
  have hden_pos : 0 < (L : ℝ) + 2 := by positivity
  have ht_pos : 0 < t := div_pos zero_lt_one hden_pos
  have ht_le : t ≤ 1 := div_le_one_of_le₀ (by linarith [L.coe_nonneg]) hden_pos.le
  refine ⟨t, ⟨ht_pos, ht_le⟩, fun xEps h ↦ ?_⟩
  have hslope : (L : ℝ) < 1 / t := by
    have hinv : 1 / t = (L : ℝ) + 2 := one_div_one_div ((L : ℝ) + 2)
    linarith
  have hlt : (L : ℝ) * (t / 2) < 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_right hslope (half_pos ht_pos)
    have h12 : (1 / t) * (t / 2) = 1 / 2 := by field_simp [ht_pos.ne']
    rwa [h12] at hmul
  set c := xEps 0
  by_cases hc : c ≤ 0
  · -- Use `(0, t)` where `rarefactionFanProfile t x = x / t` and `c ∉ (0, t)`.
    have hno : ∀ α : Fin 1, xEps α ∉ Ioo 0 t := fun α hα ↦ by
      have h0 : α = 0 := Subsingleton.elim α 0
      subst h0; linarith [hα.1]
    have hlip := (h.2 0 t hno).dist_le_mul (t / 4) (by constructor <;> linarith)
      (3 * t / 4) (by constructor <;> linarith)
    have hval1 : rarefactionFanProfile t (t / 4) 0 = 1 / 4 := by
      simp only [rarefactionFanProfile_def]
      split_ifs <;> first | linarith | field_simp [ht_pos.ne']
    have hval2 : rarefactionFanProfile t (3 * t / 4) 0 = 3 / 4 := by
      simp only [rarefactionFanProfile_def]
      split_ifs <;> first | linarith | field_simp [ht_pos.ne']
    have hdL : (1 / 2 : ℝ) ≤
        dist (rarefactionFanProfile t (t / 4)) (rarefactionFanProfile t (3 * t / 4)) := by
      have h0 := dist_le_pi_dist (rarefactionFanProfile t (t / 4))
        (rarefactionFanProfile t (3 * t / 4)) 0
      rw [Real.dist_eq, hval1, hval2, show (1 / 4 - 3 / 4 : ℝ) = -(1 / 2) by ring,
        abs_neg, abs_of_pos (by norm_num)] at h0
      exact h0
    have hdR : dist (t / 4) (3 * t / 4) = t / 2 := by
      rw [Real.dist_eq, show t / 4 - 3 * t / 4 = -(t / 2) by ring, abs_neg,
        abs_of_pos (half_pos ht_pos)]
    rw [hdR] at hlip
    linarith
  · push Not at hc
    have hno : ∀ α : Fin 1, xEps α ∉ Ioo (-t) 0 := fun α hα ↦ by
      have h0 : α = 0 := Subsingleton.elim α 0
      subst h0; linarith [hα.2]
    have hlip := (h.2 (-t) 0 hno).dist_le_mul (-3 * t / 4) (by constructor <;> linarith)
      (-t / 4) (by constructor <;> linarith)
    have hval1 : rarefactionFanProfile t (-3 * t / 4) 0 = -3 / 4 := by
      simp only [rarefactionFanProfile_def]
      split_ifs <;> first | linarith | field_simp [ht_pos.ne']
    have hval2 : rarefactionFanProfile t (-t / 4) 0 = -1 / 4 := by
      simp only [rarefactionFanProfile_def]
      split_ifs <;> first | linarith | field_simp [ht_pos.ne']
    have hdL : (1 / 2 : ℝ) ≤
        dist (rarefactionFanProfile t (-3 * t / 4)) (rarefactionFanProfile t (-t / 4)) := by
      have h0 := dist_le_pi_dist (rarefactionFanProfile t (-3 * t / 4))
        (rarefactionFanProfile t (-t / 4)) 0
      rw [Real.dist_eq, hval1, hval2, show (-3 / 4 - -1 / 4 : ℝ) = -(1 / 2) by ring,
        abs_neg, abs_of_pos (by norm_num)] at h0
      exact h0
    have hdR : dist (-3 * t / 4) (-t / 4) = t / 2 := by
      rw [Real.dist_eq, show -3 * t / 4 - -t / 4 = -(t / 2) by ring, abs_neg,
        abs_of_pos (half_pos ht_pos)]
    rw [hdR] at hlip
    linarith

end GTVUniqueness

end PaperLib.PDE.HyperbolicGTV
