module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.ZeroAtInfty
import Mathlib.Analysis.PSeries

/-!
# Unweighted and Weighted Continuous Wiener Amalgam Spaces on the Real Line

This module defines the unit-interval supremum slices `WienerAmalgam.localSup` of functions
`f : ℝ → E` valued in a seminormed abelian group `E`, together with the unweighted continuous
Wiener amalgam space `WienerAmalgam.MemWienerAmalgam₁` ($W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$)
and its seminorm `WienerAmalgam.wienerAmalgamOneNorm`, as well as the weighted Hilbertian amalgam
space `WienerAmalgam.MemWeightedWienerAmalgam₂` ($W(\mathcal{C}, \ell^2_v)(\mathbb{R}; E)$) and its
seminorm `WienerAmalgam.wienerAmalgamTwoNorm`.

We establish slice attainment and floor bounds for continuous maps, algebraic closure and Minkowski
triangle inequalities for both amalgam spaces, continuous embeddings of $W(\mathcal{C}, \ell^1)$
into $\mathcal{C}_0(\mathbb{R}; E)$, uniformly continuous functions, $L^1(\mathbb{R}; E)$, and
$L^2(\mathbb{R}; E)$, uniform regular grid-sampling and exterior tail-sampling bounds on
$h\mathbb{Z}$ for $h > 0$, and concrete membership and non-membership witnesses on $\mathbb{R}$.

## Main declarations

* `WienerAmalgam.localSup`, `WienerAmalgam.MemWienerAmalgam₁`,
  `WienerAmalgam.wienerAmalgamOneNorm`, `WienerAmalgam.MemWeightedWienerAmalgam₂`,
  `WienerAmalgam.wienerAmalgamTwoNorm`: unit-interval supremum slice and unweighted/weighted
  continuous Wiener amalgam predicates and seminorms, with `_def`, `_iff`, and `@[simp]` symmetry
  and homogeneity lemmas.
* `WienerAmalgam.bddAbove_image_norm_Icc`, `WienerAmalgam.exists_mem_Icc_norm_eq_localSup`,
  `WienerAmalgam.localSup_nonneg`, `WienerAmalgam.norm_add_intCast_le_localSup`,
  `WienerAmalgam.norm_le_localSup_floor`, `WienerAmalgam.localSup_add_le`,
  `WienerAmalgam.localSup_sub_le`: compactness attainment, floor domination, and subadditivity of
  unit-interval slices.
* `WienerAmalgam.MemWienerAmalgam₁.zero`, `WienerAmalgam.MemWienerAmalgam₁.add`,
  `WienerAmalgam.MemWienerAmalgam₁.sub`, `WienerAmalgam.MemWienerAmalgam₁.neg`,
  `WienerAmalgam.MemWienerAmalgam₁.const_smul`, `WienerAmalgam.MemWienerAmalgam₁.conj`,
  `WienerAmalgam.MemWienerAmalgam₁.comp_neg`, `WienerAmalgam.MemWienerAmalgam₁.comp_add_right`,
  `WienerAmalgam.MemWienerAmalgam₁.comp_add_left`,
  `WienerAmalgam.MemWienerAmalgam₁.comp_sub_right`,
  `WienerAmalgam.wienerAmalgamOneNorm_add_le`, `WienerAmalgam.MemWeightedWienerAmalgam₂.add`,
  `WienerAmalgam.wienerAmalgamTwoNorm_add_le`, `WienerAmalgam.wienerAmalgamOneSubmodule`,
  `WienerAmalgam.weightedWienerAmalgamTwoSubmodule`: vector-space closure, translation/reflection
  invariance, and Minkowski triangle inequalities.
* `WienerAmalgam.norm_le_wienerAmalgamOneNorm`, `WienerAmalgam.tendsto_cocompact_zero`,
  `WienerAmalgam.uniformContinuous`, `WienerAmalgam.integrable`,
  `WienerAmalgam.integral_norm_le_wienerAmalgamOneNorm`, `WienerAmalgam.memLp_two`: global sup
  bound, cocompact vanishing at infinity, global uniform continuity, and $L^1$/$L^2$ embeddings.
* `WienerAmalgam.card_grid_mem_unit_interval`, `WienerAmalgam.mul_natCeil_inv_le_one_add`,
  `WienerAmalgam.summable_norm_sample`, `WienerAmalgam.tsum_norm_sample_le`,
  `WienerAmalgam.tsum_norm_sample_tail_le`, `WienerAmalgam.tendsto_tsum_localSup_tail_atTop`:
  regular lattice occupancy, uniform $\ell^1(h\mathbb{Z})$ grid-sampling, and exterior tail bounds.
* `WienerAmalgam.memWienerAmalgam₁_gaussian`, `WienerAmalgam.not_memWienerAmalgam₁_const_one`,
  `WienerAmalgam.not_memWienerAmalgam₁_inv_one_add_abs`: Gaussian membership witness and constant
  and $(1 + |x|)^{-1}$ separation witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace WienerAmalgam

/-! ### 1. Core Definitions and Unfolding API (`def:wa-basic-space`) -/

section Definitions

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The *unit-interval supremum slice* $S_f(l) = \sup_{x \in [0, 1]} \lVert f(x + l) \rVert$ of
`f : ℝ → E` on the translated unit interval `[l, l + 1]`. -/
def localSup (f : ℝ → E) (l : ℤ) : ℝ :=
  sSup ((fun x : ℝ ↦ ‖f (x + (l : ℝ))‖) '' Set.Icc (0 : ℝ) 1)

/-- Membership in the unweighted continuous Wiener amalgam space
$W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$: `f` is continuous on `ℝ` and its unit-interval supremum
sequence `localSup f` is summable on `ℤ`. -/
@[expose] def MemWienerAmalgam₁ (f : ℝ → E) : Prop :=
  Continuous f ∧ Summable (localSup f)

/-- The unweighted Wiener amalgam $\ell^1$ seminorm $\sum_{l \in \mathbb{Z}} S_f(l)$. -/
def wienerAmalgamOneNorm (f : ℝ → E) : ℝ :=
  ∑' l : ℤ, localSup f l

/-- Membership in the weighted continuous Wiener amalgam space
$W(\mathcal{C}, \ell^2_v)(\mathbb{R}; E)$ associated to a weight profile `v : ℝ → ℝ`: `f` is
continuous on `ℝ` and `l ↦ localSup f l ^ 2 * |v l| ^ 2` is summable on `ℤ`. -/
@[expose] def MemWeightedWienerAmalgam₂ (v : ℝ → ℝ) (f : ℝ → E) : Prop :=
  Continuous f ∧ Summable (fun l : ℤ ↦ localSup f l ^ 2 * |v (l : ℝ)| ^ 2)

/-- The weighted Wiener amalgam $\ell^2_v$ seminorm
$\bigl(\sum_{l \in \mathbb{Z}} S_f(l)^2 |v(l)|^2\bigr)^{1/2}$. -/
def wienerAmalgamTwoNorm (v : ℝ → ℝ) (f : ℝ → E) : ℝ :=
  Real.sqrt (∑' l : ℤ, localSup f l ^ 2 * |v (l : ℝ)| ^ 2)

/-- Definitional unfolding of `localSup`. -/
theorem localSup_def (f : ℝ → E) (l : ℤ) :
    localSup f l = sSup ((fun x : ℝ ↦ ‖f (x + (l : ℝ))‖) '' Set.Icc (0 : ℝ) 1) := by rfl

/-- Definitional unfolding of `MemWienerAmalgam₁`. -/
theorem memWienerAmalgam₁_def (f : ℝ → E) :
    MemWienerAmalgam₁ f = (Continuous f ∧ Summable (localSup f)) := by rfl

@[simp, grind =] theorem memWienerAmalgam₁_iff {f : ℝ → E} :
    MemWienerAmalgam₁ f ↔ Continuous f ∧ Summable (localSup f) := Iff.rfl

/-- Definitional unfolding of `wienerAmalgamOneNorm`. -/
theorem wienerAmalgamOneNorm_def (f : ℝ → E) :
    wienerAmalgamOneNorm f = ∑' l : ℤ, localSup f l := by rfl

/-- Definitional unfolding of `MemWeightedWienerAmalgam₂`. -/
theorem memWeightedWienerAmalgam₂_def (v : ℝ → ℝ) (f : ℝ → E) :
    MemWeightedWienerAmalgam₂ v f =
      (Continuous f ∧ Summable (fun l : ℤ ↦ localSup f l ^ 2 * |v (l : ℝ)| ^ 2)) := by rfl

@[simp, grind =] theorem memWeightedWienerAmalgam₂_iff {v : ℝ → ℝ} {f : ℝ → E} :
    MemWeightedWienerAmalgam₂ v f ↔
      Continuous f ∧ Summable (fun l : ℤ ↦ localSup f l ^ 2 * |v (l : ℝ)| ^ 2) := Iff.rfl

/-- Definitional unfolding of `wienerAmalgamTwoNorm`. -/
theorem wienerAmalgamTwoNorm_def (v : ℝ → ℝ) (f : ℝ → E) :
    wienerAmalgamTwoNorm v f = Real.sqrt (∑' l : ℤ, localSup f l ^ 2 * |v (l : ℝ)| ^ 2) := by rfl

/-- Continuity projection from `MemWienerAmalgam₁`. -/
theorem MemWienerAmalgam₁.continuous {f : ℝ → E} (hf : MemWienerAmalgam₁ f) : Continuous f := hf.1

/-- Slice summability projection from `MemWienerAmalgam₁`. -/
theorem MemWienerAmalgam₁.summable_localSup {f : ℝ → E} (hf : MemWienerAmalgam₁ f) :
    Summable (localSup f) := hf.2

/-- Continuity projection from `MemWeightedWienerAmalgam₂`. -/
theorem MemWeightedWienerAmalgam₂.continuous {v : ℝ → ℝ} {f : ℝ → E}
    (hf : MemWeightedWienerAmalgam₂ v f) : Continuous f := hf.1

/-- Weighted square-slice summability projection from `MemWeightedWienerAmalgam₂`. -/
theorem MemWeightedWienerAmalgam₂.summable {v : ℝ → ℝ} {f : ℝ → E}
    (hf : MemWeightedWienerAmalgam₂ v f) :
    Summable (fun l : ℤ ↦ localSup f l ^ 2 * |v (l : ℝ)| ^ 2) := hf.2
end Definitions

/-! ### 2. Slice Symmetries, Attainment, and Pointwise Bounds (`prop:wa-basic-algebraic`) -/

section LocalSupProperties
variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- Pointwise norm equality preserves `localSup` at every integer slice. -/
theorem localSup_congr_norm {f : ℝ → E} {g : ℝ → F} (h : ∀ x : ℝ, ‖f x‖ = ‖g x‖) (l : ℤ) :
    localSup f l = localSup g l := by simp only [localSup_def, h]

@[simp] theorem localSup_norm (f : ℝ → E) (l : ℤ) :
    localSup (fun x : ℝ ↦ ‖f x‖) l = localSup f l := localSup_congr_norm (fun _ ↦ norm_norm _) l

@[simp, grind =] theorem localSup_zero (l : ℤ) : localSup (0 : ℝ → E) l = 0 := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  simp [localSup_def, hne.image_const]

theorem localSup_zero_fun (l : ℤ) : localSup (fun _ : ℝ ↦ (0 : E)) l = 0 := localSup_zero l

@[simp, grind =] theorem localSup_neg (f : ℝ → E) (l : ℤ) : localSup (-f) l = localSup f l :=
  localSup_congr_norm (fun x ↦ norm_neg (f x)) l

@[simp] theorem localSup_neg_apply (f : ℝ → E) (l : ℤ) :
    localSup (fun x : ℝ ↦ -f x) l = localSup f l := localSup_neg f l

section ConstSMul
variable {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
@[simp, grind =] theorem localSup_const_smul (c : 𝕜) (f : ℝ → E) (l : ℤ) :
    localSup (c • f) l = ‖c‖ * localSup f l := by
  rw [localSup_def, localSup_def, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg (norm_nonneg c)]
  congr 1; ext y
  simp only [Pi.smul_apply, norm_smul, mem_image, Set.mem_smul_set, smul_eq_mul]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨‖f (x + (l : ℝ))‖, ⟨x, hx, rfl⟩, rfl⟩,
    by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩⟩

theorem localSup_const_smul_apply (c : 𝕜) (f : ℝ → E) (l : ℤ) :
    localSup (fun x : ℝ ↦ c • f x) l = ‖c‖ * localSup f l := localSup_const_smul c f l
end ConstSMul

@[simp] theorem localSup_conj (f : ℝ → ℂ) (l : ℤ) :
    localSup (fun x : ℝ ↦ (starRingEnd ℂ) (f x)) l = localSup f l :=
  localSup_congr_norm (fun x ↦ Complex.norm_conj (f x)) l

/-- Spatial reflection sends the `l`-th unit-interval slice to the `(-l - 1)`-th slice. -/
theorem localSup_comp_neg (f : ℝ → E) (l : ℤ) :
    localSup (fun x : ℝ ↦ f (-x)) l = localSup f (-l - 1) := by
  rw [localSup_def, localSup_def]; congr 1; ext y; simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    refine ⟨1 - x, ⟨sub_nonneg.mpr hx1, sub_le_self 1 hx0⟩, ?_⟩
    congr 2; push_cast; ring
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    refine ⟨1 - u, ⟨sub_nonneg.mpr hu1, sub_le_self 1 hu0⟩, ?_⟩
    congr 2; push_cast; ring

/-- Integer translation shifts the `localSup` index additively. -/
theorem localSup_add_intCast_right (f : ℝ → E) (m l : ℤ) :
    localSup (fun x : ℝ ↦ f (x + (m : ℝ))) l = localSup f (l + m) := by
  rw [localSup_def, localSup_def]; congr 1; ext y; simp only [mem_image]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  push_cast; rw [add_assoc]

/-- Every unit-interval supremum slice `localSup f l` is nonnegative. -/
theorem localSup_nonneg (f : ℝ → E) (l : ℤ) : 0 ≤ localSup f l := by
  rw [localSup_def]; exact Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _)

/-- For continuous `f`, the norm image of `Set.Icc (0 : ℝ) 1` shifted by `l` is bounded above. -/
theorem bddAbove_image_norm_Icc {f : ℝ → E} (hf : Continuous f) (l : ℤ) :
    BddAbove ((fun x : ℝ ↦ ‖f (x + (l : ℝ))‖) '' Set.Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image ((hf.comp (continuous_id.add continuous_const)).norm)).bddAbove

/-- For continuous `f`, `localSup f l` is attained at some point of `Set.Icc (0 : ℝ) 1`. -/
theorem exists_mem_Icc_norm_eq_localSup {f : ℝ → E} (hf : Continuous f) (l : ℤ) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, ‖f (x + (l : ℝ))‖ = localSup f l := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  have hcont : ContinuousOn (fun x : ℝ ↦ ‖f (x + (l : ℝ))‖) (Set.Icc (0 : ℝ) 1) :=
    ((hf.comp (continuous_id.add continuous_const)).norm).continuousOn
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  exact ⟨x, hx, le_antisymm (le_csSup (bddAbove_image_norm_Icc hf l) ⟨x, hx, rfl⟩)
    (csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy))⟩

/-- Pointwise bound on `[0, 1] + l` by `localSup f l` for continuous `f`. -/
theorem norm_add_intCast_le_localSup {f : ℝ → E} (hf : Continuous f) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (l : ℤ) : ‖f (x + (l : ℝ))‖ ≤ localSup f l :=
  le_csSup (bddAbove_image_norm_Icc hf l) ⟨x, hx, rfl⟩

/-- Universal upper-bound characterization of `localSup f l` for continuous `f`. -/
theorem localSup_le_iff {f : ℝ → E} (hf : Continuous f) {l : ℤ} {C : ℝ} :
    localSup f l ≤ C ↔ ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f (x + (l : ℝ))‖ ≤ C := by
  have hne : ((fun x : ℝ ↦ ‖f (x + (l : ℝ))‖) '' Set.Icc (0 : ℝ) 1).Nonempty :=
    (nonempty_Icc.mpr zero_le_one).image _
  rw [localSup_def, csSup_le_iff (bddAbove_image_norm_Icc hf l) hne, forall_mem_image]

/-- Every real argument `x` is controlled by the `⌊x⌋`-th slice: `‖f x‖ ≤ localSup f ⌊x⌋`. -/
theorem norm_le_localSup_floor {f : ℝ → E} (hf : Continuous f) (x : ℝ) :
    ‖f x‖ ≤ localSup f ⌊x⌋ := by
  have hle := norm_add_intCast_le_localSup hf ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ ⌊x⌋
  rwa [Int.fract_add_floor] at hle

/-- Pointwise norm domination transfers to `localSup` when both maps are continuous. -/
theorem localSup_mono_norm {f : ℝ → E} {g : ℝ → F} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x : ℝ, ‖f x‖ ≤ ‖g x‖) (l : ℤ) : localSup f l ≤ localSup g l :=
  (localSup_le_iff hf).mpr fun x hx ↦
    (hfg (x + (l : ℝ))).trans (norm_add_intCast_le_localSup hg hx l)

/-- Pointwise subadditivity of `localSup` for continuous functions. -/
theorem localSup_add_le {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) (l : ℤ) :
    localSup (f + g) l ≤ localSup f l + localSup g l :=
  (localSup_le_iff (hf.add hg)).mpr fun x hx ↦
    (norm_add_le (f (x + (l : ℝ))) (g (x + (l : ℝ)))).trans
      (add_le_add (norm_add_intCast_le_localSup hf hx l) (norm_add_intCast_le_localSup hg hx l))

/-- Pointwise subadditivity of `localSup` for differences of continuous functions. -/
theorem localSup_sub_le {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) (l : ℤ) :
    localSup (f - g) l ≤ localSup f l + localSup g l := by
  simpa only [sub_eq_add_neg, localSup_neg] using localSup_add_le hf hg.neg l

/-- Real translation shifts unit-interval slices across at most two adjacent integer indices. -/
theorem localSup_comp_add_right_le {f : ℝ → E} (hf : Continuous f) (a : ℝ) (l : ℤ) :
    localSup (fun x : ℝ ↦ f (x + a)) l ≤ localSup f (l + ⌊a⌋) + localSup f (l + ⌊a⌋ + 1) := by
  have hcont : Continuous (fun x : ℝ ↦ f (x + a)) := hf.comp (continuous_id.add continuous_const)
  refine (localSup_le_iff hcont).mpr fun x hx ↦ ?_
  have ha0 : 0 ≤ Int.fract a := Int.fract_nonneg a
  have ha1 : Int.fract a < 1 := Int.fract_lt_one a
  by_cases hsum : x + Int.fract a ≤ 1
  · have hmem : x + Int.fract a ∈ Set.Icc (0 : ℝ) 1 := ⟨add_nonneg hx.1 ha0, hsum⟩
    have hbd := norm_add_intCast_le_localSup hf hmem (l + ⌊a⌋)
    have heq : x + (l : ℝ) + a = (x + Int.fract a) + ((l + ⌊a⌋ : ℤ) : ℝ) := by
      have hfa := Int.fract_add_floor a; push_cast; linarith
    rw [heq]; exact hbd.trans (le_add_of_nonneg_right (localSup_nonneg f (l + ⌊a⌋ + 1)))
  · push Not at hsum
    have hmem : x + Int.fract a - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
    have hbd := norm_add_intCast_le_localSup hf hmem (l + ⌊a⌋ + 1)
    have heq : x + (l : ℝ) + a = (x + Int.fract a - 1) + ((l + ⌊a⌋ + 1 : ℤ) : ℝ) := by
      have hfa := Int.fract_add_floor a; push_cast; linarith
    rw [heq]; exact hbd.trans (le_add_of_nonneg_left (localSup_nonneg f (l + ⌊a⌋)))

end LocalSupProperties

/-! ### 3. Algebraic Closure and Triangle Inequalities (`prop:wa-basic-algebraic`) -/

section AlgebraicClosure

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- The unweighted Wiener amalgam seminorm `wienerAmalgamOneNorm f` is nonnegative. -/
theorem wienerAmalgamOneNorm_nonneg (f : ℝ → E) : 0 ≤ wienerAmalgamOneNorm f :=
  tsum_nonneg (localSup_nonneg f)

@[simp, grind =] theorem wienerAmalgamOneNorm_zero : wienerAmalgamOneNorm (0 : ℝ → E) = 0 := by
  simp [wienerAmalgamOneNorm_def]

@[simp, grind =] theorem wienerAmalgamOneNorm_neg (f : ℝ → E) :
    wienerAmalgamOneNorm (-f) = wienerAmalgamOneNorm f := by simp [wienerAmalgamOneNorm_def]

theorem wienerAmalgamOneNorm_neg_apply (f : ℝ → E) :
    wienerAmalgamOneNorm (fun x : ℝ ↦ -f x) = wienerAmalgamOneNorm f := wienerAmalgamOneNorm_neg f

@[simp] theorem wienerAmalgamOneNorm_conj (f : ℝ → ℂ) :
    wienerAmalgamOneNorm (fun x : ℝ ↦ (starRingEnd ℂ) (f x)) = wienerAmalgamOneNorm f := by
  simp [wienerAmalgamOneNorm_def]

/-- Spatial reflection preserves `wienerAmalgamOneNorm` isometrically. -/
@[simp] theorem wienerAmalgamOneNorm_comp_neg (f : ℝ → E) :
    wienerAmalgamOneNorm (fun x : ℝ ↦ f (-x)) = wienerAmalgamOneNorm f := by
  rw [wienerAmalgamOneNorm_def, wienerAmalgamOneNorm_def]; simp_rw [localSup_comp_neg]
  let e : ℤ ≃ ℤ := ⟨fun l ↦ -l - 1, fun l ↦ -l - 1, fun l ↦ by dsimp; omega,
    fun l ↦ by dsimp; omega⟩
  exact e.tsum_eq (localSup f)

/-- The zero map belongs to $W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem MemWienerAmalgam₁.zero : MemWienerAmalgam₁ (0 : ℝ → E) := by
  refine ⟨continuous_zero, ?_⟩
  have h : localSup (0 : ℝ → E) = 0 := funext localSup_zero
  rw [h]; exact summable_zero

/-- Pointwise norm domination by a $W(\mathcal{C}, \ell^1)$ function implies membership for any
continuous map. -/
theorem MemWienerAmalgam₁.mono_norm {f : ℝ → E} {g : ℝ → F} (hg : MemWienerAmalgam₁ g)
    (hf : Continuous f) (hfg : ∀ x : ℝ, ‖f x‖ ≤ ‖g x‖) : MemWienerAmalgam₁ f :=
  ⟨hf, Summable.of_nonneg_of_le (localSup_nonneg f) (localSup_mono_norm hf hg.1 hfg) hg.2⟩

/-- Negation preserves $W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem MemWienerAmalgam₁.neg {f : ℝ → E} (hf : MemWienerAmalgam₁ f) : MemWienerAmalgam₁ (-f) := by
  refine ⟨hf.1.neg, ?_⟩
  have h : localSup (-f) = localSup f := funext (localSup_neg f)
  rw [h]; exact hf.2

/-- Addition preserves $W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem MemWienerAmalgam₁.add {f g : ℝ → E} (hf : MemWienerAmalgam₁ f)
    (hg : MemWienerAmalgam₁ g) : MemWienerAmalgam₁ (f + g) :=
  ⟨hf.1.add hg.1, Summable.of_nonneg_of_le (localSup_nonneg (f + g))
    (localSup_add_le hf.1 hg.1) (hf.2.add hg.2)⟩

/-- Subtraction preserves $W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem MemWienerAmalgam₁.sub {f g : ℝ → E} (hf : MemWienerAmalgam₁ f)
    (hg : MemWienerAmalgam₁ g) : MemWienerAmalgam₁ (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Complex conjugation preserves $W(\mathcal{C}, \ell^1)(\mathbb{R}; \mathbb{C})$. -/
theorem MemWienerAmalgam₁.conj {f : ℝ → ℂ} (hf : MemWienerAmalgam₁ f) :
    MemWienerAmalgam₁ (fun x : ℝ ↦ (starRingEnd ℂ) (f x)) := by
  refine ⟨Complex.continuous_conj.comp hf.1, ?_⟩
  have h : localSup (fun x : ℝ ↦ (starRingEnd ℂ) (f x)) = localSup f := funext (localSup_conj f)
  rw [h]; exact hf.2

/-- Spatial reflection `x ↦ f (-x)` preserves $W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem MemWienerAmalgam₁.comp_neg {f : ℝ → E} (hf : MemWienerAmalgam₁ f) :
    MemWienerAmalgam₁ (fun x : ℝ ↦ f (-x)) := by
  refine ⟨hf.1.comp continuous_neg, ?_⟩
  let e : ℤ ≃ ℤ := ⟨fun l ↦ -l - 1, fun l ↦ -l - 1, fun l ↦ by dsimp; omega,
    fun l ↦ by dsimp; omega⟩
  have hsum : Summable (fun l : ℤ ↦ localSup f (e l)) := e.summable_iff.mpr hf.2
  have heq : localSup (fun x : ℝ ↦ f (-x)) = fun l : ℤ ↦ localSup f (e l) :=
    funext (localSup_comp_neg f)
  rwa [heq]

/-- Right translation `x ↦ f (x + a)` preserves $W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem MemWienerAmalgam₁.comp_add_right {f : ℝ → E} (hf : MemWienerAmalgam₁ f) (a : ℝ) :
    MemWienerAmalgam₁ (fun x : ℝ ↦ f (x + a)) := by
  have hs1 : Summable (fun l : ℤ ↦ localSup f (l + ⌊a⌋)) :=
    (Equiv.addRight ⌊a⌋).summable_iff.mpr hf.2
  have hs20 : Summable (fun l : ℤ ↦ localSup f (l + (⌊a⌋ + 1))) :=
    (Equiv.addRight (⌊a⌋ + 1)).summable_iff.mpr hf.2
  have hs2 : Summable (fun l : ℤ ↦ localSup f (l + ⌊a⌋ + 1)) := by
    convert hs20 using 1; ext l; rw [add_assoc]
  exact ⟨hf.1.comp (continuous_id.add continuous_const),
    Summable.of_nonneg_of_le (localSup_nonneg _) (localSup_comp_add_right_le hf.1 a)
      (hs1.add hs2)⟩

/-- Left translation `x ↦ f (a + x)` preserves $W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem MemWienerAmalgam₁.comp_add_left {f : ℝ → E} (hf : MemWienerAmalgam₁ f) (a : ℝ) :
    MemWienerAmalgam₁ (fun x : ℝ ↦ f (a + x)) := by
  simpa only [add_comm a] using MemWienerAmalgam₁.comp_add_right hf a

/-- Right subtraction `x ↦ f (x - a)` preserves $W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem MemWienerAmalgam₁.comp_sub_right {f : ℝ → E} (hf : MemWienerAmalgam₁ f) (a : ℝ) :
    MemWienerAmalgam₁ (fun x : ℝ ↦ f (x - a)) := by
  simpa only [sub_eq_add_neg] using MemWienerAmalgam₁.comp_add_right hf (-a)

/-- Triangle inequality for `wienerAmalgamOneNorm` on $W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem wienerAmalgamOneNorm_add_le {f g : ℝ → E} (hf : MemWienerAmalgam₁ f)
    (hg : MemWienerAmalgam₁ g) :
    wienerAmalgamOneNorm (f + g) ≤ wienerAmalgamOneNorm f + wienerAmalgamOneNorm g := by
  rw [wienerAmalgamOneNorm_def, wienerAmalgamOneNorm_def, wienerAmalgamOneNorm_def,
    ← hf.2.tsum_add hg.2]
  exact (hf.add hg).2.tsum_le_tsum (localSup_add_le hf.1 hg.1) (hf.2.add hg.2)

/-- Subtraction triangle inequality for `wienerAmalgamOneNorm` on
$W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem wienerAmalgamOneNorm_sub_le {f g : ℝ → E} (hf : MemWienerAmalgam₁ f)
    (hg : MemWienerAmalgam₁ g) :
    wienerAmalgamOneNorm (f - g) ≤ wienerAmalgamOneNorm f + wienerAmalgamOneNorm g := by
  simpa only [sub_eq_add_neg, wienerAmalgamOneNorm_neg] using
    wienerAmalgamOneNorm_add_le hf hg.neg

/-- Quantitative translation bound $\lVert f(\cdot + a) \rVert_{W(\mathcal{C}, \ell^1)} \le
2 \lVert f \rVert_{W(\mathcal{C}, \ell^1)}$. -/
theorem wienerAmalgamOneNorm_comp_add_right_le {f : ℝ → E} (hf : MemWienerAmalgam₁ f) (a : ℝ) :
    wienerAmalgamOneNorm (fun x : ℝ ↦ f (x + a)) ≤ 2 * wienerAmalgamOneNorm f := by
  have hs1 : Summable (fun l : ℤ ↦ localSup f (l + ⌊a⌋)) :=
    (Equiv.addRight ⌊a⌋).summable_iff.mpr hf.2
  have hs2 : Summable (fun l : ℤ ↦ localSup f (l + (⌊a⌋ + 1))) :=
    (Equiv.addRight (⌊a⌋ + 1)).summable_iff.mpr hf.2
  have hs2' : Summable (fun l : ℤ ↦ localSup f (l + ⌊a⌋ + 1)) := by
    convert hs2 using 1; ext l; rw [add_assoc]
  have ht1 : (∑' l : ℤ, localSup f (l + ⌊a⌋)) = wienerAmalgamOneNorm f := by
    rw [wienerAmalgamOneNorm_def]; exact (Equiv.addRight ⌊a⌋).tsum_eq (localSup f)
  have ht2 : (∑' l : ℤ, localSup f (l + ⌊a⌋ + 1)) = wienerAmalgamOneNorm f := by
    have heq : (fun l : ℤ ↦ localSup f (l + ⌊a⌋ + 1)) =
        fun l : ℤ ↦ localSup f (Equiv.addRight (⌊a⌋ + 1) l) := by ext l; simp [add_assoc]
    rw [heq, wienerAmalgamOneNorm_def]; exact (Equiv.addRight (⌊a⌋ + 1)).tsum_eq (localSup f)
  calc
    wienerAmalgamOneNorm (fun x : ℝ ↦ f (x + a))
        ≤ ∑' l : ℤ, (localSup f (l + ⌊a⌋) + localSup f (l + ⌊a⌋ + 1)) :=
          (hf.comp_add_right a).2.tsum_le_tsum (localSup_comp_add_right_le hf.1 a) (hs1.add hs2')
    _ = (∑' l : ℤ, localSup f (l + ⌊a⌋)) + ∑' l : ℤ, localSup f (l + ⌊a⌋ + 1) :=
          hs1.tsum_add hs2'
    _ = wienerAmalgamOneNorm f + wienerAmalgamOneNorm f := by rw [ht1, ht2]
    _ = 2 * wienerAmalgamOneNorm f := (two_mul _).symm

/-- The weighted Wiener amalgam seminorm `wienerAmalgamTwoNorm v f` is nonnegative. -/
theorem wienerAmalgamTwoNorm_nonneg (v : ℝ → ℝ) (f : ℝ → E) : 0 ≤ wienerAmalgamTwoNorm v f :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem wienerAmalgamTwoNorm_zero (v : ℝ → ℝ) :
    wienerAmalgamTwoNorm v (0 : ℝ → E) = 0 := by simp [wienerAmalgamTwoNorm_def]

@[simp, grind =] theorem wienerAmalgamTwoNorm_neg (v : ℝ → ℝ) (f : ℝ → E) :
    wienerAmalgamTwoNorm v (-f) = wienerAmalgamTwoNorm v f := by simp [wienerAmalgamTwoNorm_def]

theorem wienerAmalgamTwoNorm_neg_apply (v : ℝ → ℝ) (f : ℝ → E) :
    wienerAmalgamTwoNorm v (fun x : ℝ ↦ -f x) = wienerAmalgamTwoNorm v f :=
  wienerAmalgamTwoNorm_neg v f

@[simp] theorem wienerAmalgamTwoNorm_conj (v : ℝ → ℝ) (f : ℝ → ℂ) :
    wienerAmalgamTwoNorm v (fun x : ℝ ↦ (starRingEnd ℂ) (f x)) = wienerAmalgamTwoNorm v f := by
  simp [wienerAmalgamTwoNorm_def]

/-- The zero map belongs to $W(\mathcal{C}, \ell^2_v)(\mathbb{R}; E)$. -/
theorem MemWeightedWienerAmalgam₂.zero (v : ℝ → ℝ) :
    MemWeightedWienerAmalgam₂ v (0 : ℝ → E) :=
  ⟨continuous_zero, by simp_rw [localSup_zero, zero_pow two_ne_zero, zero_mul]; exact summable_zero⟩

/-- Pointwise norm domination preserves $W(\mathcal{C}, \ell^2_v)$ for continuous maps. -/
theorem MemWeightedWienerAmalgam₂.mono_norm {v : ℝ → ℝ} {f : ℝ → E} {g : ℝ → F}
    (hg : MemWeightedWienerAmalgam₂ v g) (hf : Continuous f) (hfg : ∀ x : ℝ, ‖f x‖ ≤ ‖g x‖) :
    MemWeightedWienerAmalgam₂ v f := by
  refine ⟨hf, Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_) hg.2⟩
  have hle := localSup_mono_norm hf hg.1 hfg l
  have h0 := localSup_nonneg f l
  gcongr

/-- Negation preserves $W(\mathcal{C}, \ell^2_v)(\mathbb{R}; E)$. -/
theorem MemWeightedWienerAmalgam₂.neg {v : ℝ → ℝ} {f : ℝ → E}
    (hf : MemWeightedWienerAmalgam₂ v f) : MemWeightedWienerAmalgam₂ v (-f) := by
  refine ⟨hf.1.neg, ?_⟩; simp_rw [localSup_neg]; exact hf.2

/-- Addition preserves $W(\mathcal{C}, \ell^2_v)(\mathbb{R}; E)$. -/
theorem MemWeightedWienerAmalgam₂.add {v : ℝ → ℝ} {f g : ℝ → E}
    (hf : MemWeightedWienerAmalgam₂ v f) (hg : MemWeightedWienerAmalgam₂ v g) :
    MemWeightedWienerAmalgam₂ v (f + g) := by
  refine ⟨hf.1.add hg.1, Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_)
    ((hf.2.add hg.2).mul_left 2)⟩
  have hsub := localSup_add_le hf.1 hg.1 l
  have h0 : 0 ≤ localSup (f + g) l := localSup_nonneg (f + g) l
  have hdiff_sq : 0 ≤ (localSup f l - localSup g l) ^ 2 := sq_nonneg _
  have hfg0 : 0 ≤ localSup f l + localSup g l :=
    add_nonneg (localSup_nonneg f l) (localSup_nonneg g l)
  have hsq : localSup (f + g) l ^ 2 ≤ 2 * (localSup f l ^ 2 + localSup g l ^ 2) := by nlinarith
  calc
    localSup (f + g) l ^ 2 * |v (l : ℝ)| ^ 2
        ≤ 2 * (localSup f l ^ 2 + localSup g l ^ 2) * |v (l : ℝ)| ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = 2 * (localSup f l ^ 2 * |v (l : ℝ)| ^ 2 + localSup g l ^ 2 * |v (l : ℝ)| ^ 2) := by ring

/-- Subtraction preserves $W(\mathcal{C}, \ell^2_v)(\mathbb{R}; E)$. -/
theorem MemWeightedWienerAmalgam₂.sub {v : ℝ → ℝ} {f g : ℝ → E}
    (hf : MemWeightedWienerAmalgam₂ v f) (hg : MemWeightedWienerAmalgam₂ v g) :
    MemWeightedWienerAmalgam₂ v (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Complex conjugation preserves $W(\mathcal{C}, \ell^2_v)(\mathbb{R}; \mathbb{C})$. -/
theorem MemWeightedWienerAmalgam₂.conj {v : ℝ → ℝ} {f : ℝ → ℂ}
    (hf : MemWeightedWienerAmalgam₂ v f) :
    MemWeightedWienerAmalgam₂ v (fun x : ℝ ↦ (starRingEnd ℂ) (f x)) := by
  refine ⟨Complex.continuous_conj.comp hf.1, ?_⟩; simp_rw [localSup_conj]; exact hf.2

/-- Minkowski triangle inequality for `wienerAmalgamTwoNorm` on
$W(\mathcal{C}, \ell^2_v)(\mathbb{R}; E)$. -/
theorem wienerAmalgamTwoNorm_add_le {v : ℝ → ℝ} {f g : ℝ → E}
    (hf : MemWeightedWienerAmalgam₂ v f) (hg : MemWeightedWienerAmalgam₂ v g) :
    wienerAmalgamTwoNorm v (f + g) ≤ wienerAmalgamTwoNorm v f + wienerAmalgamTwoNorm v g := by
  have hrhs_nonneg : 0 ≤ wienerAmalgamTwoNorm v f + wienerAmalgamTwoNorm v g :=
    add_nonneg (wienerAmalgamTwoNorm_nonneg v f) (wienerAmalgamTwoNorm_nonneg v g)
  rw [wienerAmalgamTwoNorm_def v (f + g), Real.sqrt_le_iff]
  refine ⟨hrhs_nonneg, (hf.add hg).2.tsum_le_of_sum_le fun s ↦ ?_⟩
  let a : ℤ → ℝ := fun l ↦ localSup f l * |v (l : ℝ)|
  let b : ℤ → ℝ := fun l ↦ localSup g l * |v (l : ℝ)|
  have ha2 : ∀ l : ℤ, a l ^ 2 = localSup f l ^ 2 * |v (l : ℝ)| ^ 2 := fun _ ↦ by dsimp [a]; ring
  have hb2 : ∀ l : ℤ, b l ^ 2 = localSup g l ^ 2 * |v (l : ℝ)| ^ 2 := fun _ ↦ by dsimp [b]; ring
  have hstep1 : ∑ l ∈ s, localSup (f + g) l ^ 2 * |v (l : ℝ)| ^ 2 ≤
      ∑ l ∈ s, (a l + b l) ^ 2 := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have h0 : 0 ≤ localSup (f + g) l * |v (l : ℝ)| :=
      mul_nonneg (localSup_nonneg (f + g) l) (abs_nonneg _)
    have hle : localSup (f + g) l * |v (l : ℝ)| ≤ a l + b l := by
      dsimp [a, b]; rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (localSup_add_le hf.1 hg.1 l) (abs_nonneg _)
    calc
      localSup (f + g) l ^ 2 * |v (l : ℝ)| ^ 2
          = (localSup (f + g) l * |v (l : ℝ)|) ^ 2 := by ring
      _ ≤ (a l + b l) ^ 2 := sq_le_sq' (by linarith) hle
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s a b
  have hstep2 : ∑ l ∈ s, (a l + b l) ^ 2 ≤
      (Real.sqrt (∑ l ∈ s, a l ^ 2) + Real.sqrt (∑ l ∈ s, b l ^ 2)) ^ 2 := by
    have hsq_a := Real.sq_sqrt (Finset.sum_nonneg fun l (_ : l ∈ s) ↦ sq_nonneg (a l))
    have hsq_b := Real.sq_sqrt (Finset.sum_nonneg fun l (_ : l ∈ s) ↦ sq_nonneg (b l))
    have hexpand : ∑ l ∈ s, (a l + b l) ^ 2 =
        (∑ l ∈ s, a l ^ 2) + 2 * (∑ l ∈ s, a l * b l) + ∑ l ∈ s, b l ^ 2 := by
      have hpoint : ∀ l : ℤ, (a l + b l) ^ 2 = a l ^ 2 + (2 * (a l * b l) + b l ^ 2) :=
        fun _ ↦ by ring
      simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    nlinarith
  have hfa : Real.sqrt (∑ l ∈ s, a l ^ 2) ≤ wienerAmalgamTwoNorm v f := by
    rw [wienerAmalgamTwoNorm_def]; refine Real.sqrt_le_sqrt ?_; simp_rw [ha2]
    exact hf.2.sum_le_tsum s (fun _ _ ↦ by positivity)
  have hfb : Real.sqrt (∑ l ∈ s, b l ^ 2) ≤ wienerAmalgamTwoNorm v g := by
    rw [wienerAmalgamTwoNorm_def]; refine Real.sqrt_le_sqrt ?_; simp_rw [hb2]
    exact hg.2.sum_le_tsum s (fun _ _ ↦ by positivity)
  have hstep3 : (Real.sqrt (∑ l ∈ s, a l ^ 2) + Real.sqrt (∑ l ∈ s, b l ^ 2)) ^ 2 ≤
      (wienerAmalgamTwoNorm v f + wienerAmalgamTwoNorm v g) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (add_le_add hfa hfb) 2
  exact hstep1.trans (hstep2.trans hstep3)

/-- Subtraction triangle inequality for `wienerAmalgamTwoNorm` on
$W(\mathcal{C}, \ell^2_v)(\mathbb{R}; E)$. -/
theorem wienerAmalgamTwoNorm_sub_le {v : ℝ → ℝ} {f g : ℝ → E}
    (hf : MemWeightedWienerAmalgam₂ v f) (hg : MemWeightedWienerAmalgam₂ v g) :
    wienerAmalgamTwoNorm v (f - g) ≤ wienerAmalgamTwoNorm v f + wienerAmalgamTwoNorm v g := by
  simpa only [sub_eq_add_neg, wienerAmalgamTwoNorm_neg] using wienerAmalgamTwoNorm_add_le hf hg.neg

section ScalarClosure

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]

@[simp, grind =] theorem wienerAmalgamOneNorm_const_smul (c : 𝕜) (f : ℝ → E) :
    wienerAmalgamOneNorm (c • f) = ‖c‖ * wienerAmalgamOneNorm f := by
  simp_rw [wienerAmalgamOneNorm_def, localSup_const_smul, tsum_mul_left]

@[simp, grind =] theorem wienerAmalgamTwoNorm_const_smul (v : ℝ → ℝ) (c : 𝕜) (f : ℝ → E) :
    wienerAmalgamTwoNorm v (c • f) = ‖c‖ * wienerAmalgamTwoNorm v f := by
  rw [wienerAmalgamTwoNorm_def, wienerAmalgamTwoNorm_def]
  have hrew : (fun l : ℤ ↦ localSup (c • f) l ^ 2 * |v (l : ℝ)| ^ 2) =
      fun l : ℤ ↦ ‖c‖ ^ 2 * (localSup f l ^ 2 * |v (l : ℝ)| ^ 2) := by
    ext l; rw [localSup_const_smul]; ring
  rw [hrew, tsum_mul_left, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

/-- Scalar multiplication preserves $W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem MemWienerAmalgam₁.const_smul {f : ℝ → E} (hf : MemWienerAmalgam₁ f) (c : 𝕜) :
    MemWienerAmalgam₁ (c • f) := by
  refine ⟨hf.1.const_smul c, ?_⟩
  have hrew : localSup (c • f) = fun l : ℤ ↦ ‖c‖ * localSup f l := funext (localSup_const_smul c f)
  rw [hrew]; exact hf.2.mul_left ‖c‖

/-- Scalar multiplication preserves $W(\mathcal{C}, \ell^2_v)(\mathbb{R}; E)$. -/
theorem MemWeightedWienerAmalgam₂.const_smul {v : ℝ → ℝ} {f : ℝ → E}
    (hf : MemWeightedWienerAmalgam₂ v f) (c : 𝕜) : MemWeightedWienerAmalgam₂ v (c • f) := by
  refine ⟨hf.1.const_smul c, ?_⟩
  have hrew : (fun l : ℤ ↦ localSup (c • f) l ^ 2 * |v (l : ℝ)| ^ 2) =
      fun l : ℤ ↦ ‖c‖ ^ 2 * (localSup f l ^ 2 * |v (l : ℝ)| ^ 2) := by
    ext l; rw [localSup_const_smul]; ring
  rw [hrew]; exact hf.2.mul_left (‖c‖ ^ 2)

end ScalarClosure

section Submodules
/-- $W(\mathcal{C}, \ell^1)(\mathbb{R}; M)$ packaged as a `𝕜`-submodule of `ℝ → M`. -/
def wienerAmalgamOneSubmodule (𝕜 M : Type*) [NormedDivisionRing 𝕜] [SeminormedAddCommGroup M]
    [Module 𝕜 M] [NormSMulClass 𝕜 M] : Submodule 𝕜 (ℝ → M) where
  carrier := {f | MemWienerAmalgam₁ f}
  zero_mem' := MemWienerAmalgam₁.zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

@[simp] theorem mem_wienerAmalgamOneSubmodule_iff {𝕜 M : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup M] [Module 𝕜 M] [NormSMulClass 𝕜 M] {f : ℝ → M} :
    f ∈ wienerAmalgamOneSubmodule 𝕜 M ↔ MemWienerAmalgam₁ f := by rfl

/-- $W(\mathcal{C}, \ell^2_v)(\mathbb{R}; M)$ packaged as a `𝕜`-submodule of `ℝ → M`. -/
def weightedWienerAmalgamTwoSubmodule (𝕜 M : Type*) [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup M] [Module 𝕜 M] [NormSMulClass 𝕜 M] (v : ℝ → ℝ) :
    Submodule 𝕜 (ℝ → M) where
  carrier := {f | MemWeightedWienerAmalgam₂ v f}
  zero_mem' := MemWeightedWienerAmalgam₂.zero v
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

@[simp] theorem mem_weightedWienerAmalgamTwoSubmodule_iff {𝕜 M : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup M] [Module 𝕜 M] [NormSMulClass 𝕜 M] {v : ℝ → ℝ} {f : ℝ → M} :
    f ∈ weightedWienerAmalgamTwoSubmodule 𝕜 M v ↔ MemWeightedWienerAmalgam₂ v f := by rfl
end Submodules
end AlgebraicClosure

/-! ### 4. Analytic Embeddings of $W(\mathcal{C}, \ell^1)$ (`thm:wa-basic-embeddings-sampling`) -/

section AnalyticProperties
variable {E : Type*} [SeminormedAddCommGroup E]

/-- Global supremum bound: every $f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$ satisfies
$\lVert f(x) \rVert \le \lVert f \rVert_{W(\mathcal{C}, \ell^1)}$ for all $x \in \mathbb{R}$. -/
theorem norm_le_wienerAmalgamOneNorm {f : ℝ → E} (hf : MemWienerAmalgam₁ f) (x : ℝ) :
    ‖f x‖ ≤ wienerAmalgamOneNorm f :=
  (norm_le_localSup_floor hf.1 x).trans (hf.2.le_tsum ⌊x⌋ (fun l _ ↦ localSup_nonneg f l))

/-- Norm faithfulness on normed targets: for $f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; G)$,
`wienerAmalgamOneNorm f = 0` holds if and only if `f = 0`. -/
theorem wienerAmalgamOneNorm_eq_zero_iff {G : Type*} [NormedAddCommGroup G] {f : ℝ → G}
    (hf : MemWienerAmalgam₁ f) : wienerAmalgamOneNorm f = 0 ↔ f = 0 :=
  ⟨fun h0 ↦ funext fun x ↦ norm_le_zero_iff.mp ((norm_le_wienerAmalgamOneNorm hf x).trans_eq h0),
    fun hf0 ↦ by simp [hf0]⟩

/-- Cocompact vanishing at infinity: every $f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$ converges
to `0` along `Filter.cocompact ℝ`. -/
theorem tendsto_cocompact_zero {f : ℝ → E} (hf : MemWienerAmalgam₁ f) :
    Filter.Tendsto f (Filter.cocompact ℝ) (nhds 0) := by
  classical
  refine zero_at_infty_of_norm_le f fun ε hε ↦ ?_
  have hfin : {l : ℤ | ε ≤ localSup f l}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using
      hf.2.tendsto_cofinite_zero.eventually (gt_mem_nhds hε)
  let S : Finset ℤ := hfin.toFinset
  let M : ℕ := S.sup Int.natAbs
  refine ⟨(M : ℝ) + 1, fun x hx ↦ ?_⟩
  rw [Real.norm_eq_abs] at hx
  have hfloor_abs : |x| ≤ (⌊x⌋.natAbs : ℝ) + 1 := by
    have hfrac0 : 0 ≤ Int.fract x := Int.fract_nonneg x
    have hfrac1 : Int.fract x < 1 := Int.fract_lt_one x
    have hdecomp : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
    have hcast : |(⌊x⌋ : ℝ)| = (⌊x⌋.natAbs : ℝ) := by simp
    calc
      |x| = |Int.fract x + (⌊x⌋ : ℝ)| := by conv_lhs => rw [hdecomp]
      _ ≤ |Int.fract x| + |(⌊x⌋ : ℝ)| := abs_add_le _ _
      _ = Int.fract x + (⌊x⌋.natAbs : ℝ) := by rw [abs_of_nonneg hfrac0, hcast]
      _ ≤ (⌊x⌋.natAbs : ℝ) + 1 := by linarith
  have hM_lt : M < ⌊x⌋.natAbs := by exact_mod_cast (by linarith : (M : ℝ) < (⌊x⌋.natAbs : ℝ))
  have hnot_mem : ⌊x⌋ ∉ S := fun hmem ↦ (Finset.le_sup hmem).not_gt hM_lt
  have hlt : localSup f ⌊x⌋ < ε := by
    by_contra hge; exact hnot_mem (hfin.mem_toFinset.mpr (le_of_not_gt hge))
  exact (norm_le_localSup_floor hf.1 x).trans_lt hlt

/-- Every $f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$ is globally uniformly continuous on `ℝ`. -/
theorem uniformContinuous {f : ℝ → E} (hf : MemWienerAmalgam₁ f) : UniformContinuous f :=
  hf.1.uniformContinuous_of_tendsto_cocompact (tendsto_cocompact_zero hf)

private lemma pairwise_disjoint_Ico_intCast :
    Pairwise fun l₁ l₂ : ℤ ↦ Disjoint (Set.Ico (l₁ : ℝ) ((l₁ : ℝ) + 1))
      (Set.Ico (l₂ : ℝ) ((l₂ : ℝ) + 1)) := fun _ _ hne ↦
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne <|
    (Int.floor_eq_iff.mpr hx₁).symm.trans (Int.floor_eq_iff.mpr hx₂)

private lemma iUnion_Ico_intCast : (⋃ l : ℤ, Set.Ico (l : ℝ) ((l : ℝ) + 1)) = Set.univ := by
  ext x; simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
  exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩

private lemma lintegral_enorm_le_wienerAmalgamOneNorm {f : ℝ → E} (hf : MemWienerAmalgam₁ f) :
    (∫⁻ x : ℝ, ‖f x‖ₑ ∂MeasureTheory.volume) ≤ ENNReal.ofReal (wienerAmalgamOneNorm f) := by
  rw [← setLIntegral_univ, ← iUnion_Ico_intCast,
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) pairwise_disjoint_Ico_intCast,
    wienerAmalgamOneNorm_def, ENNReal.ofReal_tsum_of_nonneg (localSup_nonneg f) hf.2]
  refine tsum_le_tsum fun l ↦ ?_
  calc
    (∫⁻ x in Set.Ico (l : ℝ) ((l : ℝ) + 1), ‖f x‖ₑ ∂MeasureTheory.volume)
        ≤ ∫⁻ _ in Set.Ico (l : ℝ) ((l : ℝ) + 1), ENNReal.ofReal (localSup f l)
            ∂MeasureTheory.volume := by
          refine setLIntegral_mono' measurableSet_Ico fun x hx ↦ ?_
          have hmem : x - (l : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩
          have hbd := norm_add_intCast_le_localSup hf.1 hmem l
          rw [sub_add_cancel] at hbd; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hbd
    _ = ENNReal.ofReal (localSup f l) := by
          rw [setLIntegral_const, Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]

/-- Continuous embedding $W(\mathcal{C}, \ell^1)(\mathbb{R}; E) \hookrightarrow L^1(\mathbb{R}; E)$:
every `MemWienerAmalgam₁ f` function is Bochner integrable with respect to Lebesgue measure. -/
theorem integrable {f : ℝ → E} (hf : MemWienerAmalgam₁ f) :
    MeasureTheory.Integrable f MeasureTheory.volume :=
  ⟨hf.1.aestronglyMeasurable,
    (lintegral_enorm_le_wienerAmalgamOneNorm hf).trans_lt ENNReal.ofReal_lt_top⟩

private lemma integrable_norm_fun {f : ℝ → E} (hf : MemWienerAmalgam₁ f) :
    MeasureTheory.Integrable (fun x : ℝ ↦ ‖f x‖) MeasureTheory.volume :=
  ⟨hf.1.norm.aestronglyMeasurable, by
    simpa only [HasFiniteIntegral, eNorm_norm] using (integrable hf).2⟩

/-- Quantitative $L^1$ norm bound $\int_{\mathbb{R}} \lVert f(x) \rVert\,dx \le
\lVert f \rVert_{W(\mathcal{C}, \ell^1)}$. -/
theorem integral_norm_le_wienerAmalgamOneNorm {f : ℝ → E} (hf : MemWienerAmalgam₁ f) :
    (∫ x : ℝ, ‖f x‖) ≤ wienerAmalgamOneNorm f := by
  have hint := integrable_norm_fun hf
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ norm_nonneg (f x))
    hint.aestronglyMeasurable]
  simp_rw [ofReal_norm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_enorm_le_wienerAmalgamOneNorm hf)).trans_eq
    (ENNReal.toReal_ofReal (wienerAmalgamOneNorm_nonneg f))

/-- Continuous embedding $W(\mathcal{C}, \ell^1)(\mathbb{R}; E) \hookrightarrow L^2(\mathbb{R}; E)$:
every `MemWienerAmalgam₁ f` function belongs to `MeasureTheory.MemLp f 2 MeasureTheory.volume`. -/
theorem memLp_two {f : ℝ → E} (hf : MemWienerAmalgam₁ f) :
    MeasureTheory.MemLp f 2 MeasureTheory.volume := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hf.1.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  calc
    (∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ) ∂MeasureTheory.volume)
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal (wienerAmalgamOneNorm f) * ‖f x‖ₑ ∂MeasureTheory.volume := by
          refine lintegral_mono fun x ↦ ?_
          rw [ENNReal.rpow_two, sq]
          have hle : ‖f x‖ₑ ≤ ENNReal.ofReal (wienerAmalgamOneNorm f) := by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_le_wienerAmalgamOneNorm hf x)
          exact mul_le_mul_of_nonneg_right hle zero_le
    _ = ENNReal.ofReal (wienerAmalgamOneNorm f) * ∫⁻ x : ℝ, ‖f x‖ₑ ∂MeasureTheory.volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (wienerAmalgamOneNorm f) * ENNReal.ofReal (wienerAmalgamOneNorm f) :=
        mul_le_mul_of_nonneg_left (lintegral_enorm_le_wienerAmalgamOneNorm hf) zero_le
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- For $f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$, `x ↦ ‖f x‖ ^ 2` is Lebesgue integrable with
$\int_{\mathbb{R}} \lVert f(x) \rVert^2\,dx \le \lVert f \rVert_{W(\mathcal{C}, \ell^1)}^2$. -/
theorem integral_norm_sq_le_sq_wienerAmalgamOneNorm {f : ℝ → E} (hf : MemWienerAmalgam₁ f) :
    (∫ x : ℝ, ‖f x‖ ^ 2) ≤ wienerAmalgamOneNorm f ^ 2 := by
  have hdom : ∀ x : ℝ, ‖f x‖ ^ 2 ≤ wienerAmalgamOneNorm f * ‖f x‖ := fun x ↦ by
    rw [sq]; exact mul_le_mul_of_nonneg_right (norm_le_wienerAmalgamOneNorm hf x) (norm_nonneg _)
  have hint_rhs : MeasureTheory.Integrable (fun x : ℝ ↦ wienerAmalgamOneNorm f * ‖f x‖)
      MeasureTheory.volume := (integrable_norm_fun hf).const_mul (wienerAmalgamOneNorm f)
  calc
    (∫ x : ℝ, ‖f x‖ ^ 2)
        ≤ ∫ x : ℝ, wienerAmalgamOneNorm f * ‖f x‖ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_rhs
            (Eventually.of_forall hdom)
    _ = wienerAmalgamOneNorm f * ∫ x : ℝ, ‖f x‖ := integral_const_mul _ _
    _ ≤ wienerAmalgamOneNorm f * wienerAmalgamOneNorm f :=
          mul_le_mul_of_nonneg_left (integral_norm_le_wienerAmalgamOneNorm hf)
            (wienerAmalgamOneNorm_nonneg f)
    _ = wienerAmalgamOneNorm f ^ 2 := (sq _).symm

end AnalyticProperties

/-! ### 5. Regular Grid-Sampling and Tail-Sampling (`thm:wa-basic-embeddings-sampling`) -/

section GridSampling

/-- At most `⌈h⁻¹⌉₊` lattice indices `j : ℤ` place `x₀ + h * j` inside any half-open unit interval
`[a, a + 1)`. -/
private lemma card_shifted_grid_mem_Ico {h : ℝ} (hh : 0 < h) (a x₀ : ℝ) (s : Finset ℤ)
    (hs : ∀ j ∈ s, a ≤ x₀ + h * (j : ℝ) ∧ x₀ + h * (j : ℝ) < a + 1) : s.card ≤ ⌈h⁻¹⌉₊ := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  let j₀ : ℤ := s.min' hne
  let j₁ : ℤ := s.max' hne
  have hj₀ : j₀ ∈ s := s.min'_mem hne
  have hj₁ : j₁ ∈ s := s.max'_mem hne
  have hsub : s ⊆ Finset.Icc j₀ j₁ := fun j hj ↦
    Finset.mem_Icc.mpr ⟨s.min'_le j hj, s.le_max' j hj⟩
  have hcard_le : s.card ≤ (j₁ - j₀).toNat + 1 := by
    have htoNat : (j₁ + 1 - j₀).toNat = (j₁ - j₀).toNat + 1 := by
      have : j₀ ≤ j₁ := s.min'_le j₁ hj₁; omega
    exact (Finset.card_le_card hsub).trans_eq ((Int.card_Icc j₀ j₁).trans htoNat)
  have hdiff_lt_one : h * (((j₁ - j₀).toNat : ℕ) : ℝ) < 1 := by
    have hz : (((j₁ - j₀).toNat : ℕ) : ℤ) = j₁ - j₀ :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (s.min'_le j₁ hj₁))
    have hcast : (((j₁ - j₀).toNat : ℕ) : ℝ) = (j₁ : ℝ) - (j₀ : ℝ) := by exact_mod_cast hz
    rw [hcast]; linarith [(hs j₀ hj₀).1, (hs j₁ hj₁).2]
  have hk_lt_inv : (((j₁ - j₀).toNat : ℕ) : ℝ) < h⁻¹ := by
    simpa only [one_div] using (lt_div_iff₀' hh).mpr hdiff_lt_one
  exact hcard_le.trans (Nat.succ_le_of_lt
    (Nat.cast_lt.mp (hk_lt_inv.trans_le (Nat.le_ceil h⁻¹))))

/-- Unit-interval lattice occupancy bound: for `h > 0` and `l : ℤ`, any finite set `s : Finset ℤ`
whose scaled points `h * j` lie in `[l, l + 1)` has cardinality at most `⌈h⁻¹⌉₊`. -/
theorem card_grid_mem_unit_interval {h : ℝ} (hh : 0 < h) (l : ℤ) (s : Finset ℤ)
    (hs : ∀ j ∈ s, (l : ℝ) ≤ h * (j : ℝ) ∧ h * (j : ℝ) < (l : ℝ) + 1) : s.card ≤ ⌈h⁻¹⌉₊ :=
  card_shifted_grid_mem_Ico hh (l : ℝ) 0 s (by simpa only [zero_add] using hs)

/-- Step-size ceiling estimate $h \lceil h^{-1} \rceil \le 1 + h$ for `h > 0`. -/
theorem mul_natCeil_inv_le_one_add {h : ℝ} (hh : 0 < h) : h * (⌈h⁻¹⌉₊ : ℝ) ≤ 1 + h := by
  have hmul := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (inv_nonneg.mpr hh.le)) hh
  rw [mul_add, mul_inv_cancel₀ hh.ne', mul_one] at hmul; exact hmul.le

variable {E : Type*} [SeminormedAddCommGroup E]

private lemma sum_shifted_sample_finset_le {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {h : ℝ}
    (hh : 0 < h) (x : ℝ) (u : Finset ℤ) :
    (∑ j ∈ u, ‖f (x + h * (j : ℝ))‖) ≤ (⌈h⁻¹⌉₊ : ℝ) * wienerAmalgamOneNorm f := by
  classical
  let φ : ℤ → ℤ := fun j ↦ ⌊x + h * (j : ℝ)⌋
  rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := u.image φ)
    (fun j hj ↦ Finset.mem_image_of_mem φ hj)]
  calc
    (∑ l ∈ u.image φ, ∑ j ∈ u with φ j = l, ‖f (x + h * (j : ℝ))‖)
        ≤ ∑ l ∈ u.image φ, (⌈h⁻¹⌉₊ : ℝ) * localSup f l := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          let fiber := {j ∈ u | φ j = l}
          have hcard : fiber.card ≤ ⌈h⁻¹⌉₊ := card_shifted_grid_mem_Ico hh (l : ℝ) x fiber
            fun j hj ↦ Int.floor_eq_iff.mp (Finset.mem_filter.mp hj).2
          calc
            (∑ j ∈ fiber, ‖f (x + h * (j : ℝ))‖)
                ≤ ∑ _ ∈ fiber, localSup f l := Finset.sum_le_sum fun j hj ↦ by
                  have hφ : ⌊x + h * (j : ℝ)⌋ = l := (Finset.mem_filter.mp hj).2
                  simpa only [hφ] using norm_le_localSup_floor hf.1 (x + h * (j : ℝ))
            _ = (fiber.card : ℝ) * localSup f l := by simp
            _ ≤ (⌈h⁻¹⌉₊ : ℝ) * localSup f l :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (localSup_nonneg f l)
    _ = (⌈h⁻¹⌉₊ : ℝ) * ∑ l ∈ u.image φ, localSup f l := (Finset.mul_sum _ _ _).symm
    _ ≤ (⌈h⁻¹⌉₊ : ℝ) * wienerAmalgamOneNorm f := by
          rw [wienerAmalgamOneNorm_def]
          exact mul_le_mul_of_nonneg_left (hf.2.sum_le_tsum (u.image φ)
            (fun l _ ↦ localSup_nonneg f l)) (Nat.cast_nonneg _)

/-- Shifted regular grid summability: for $f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$, `h > 0`,
and any basepoint `x : ℝ`, `j ↦ ‖f (x + h * j)‖` is summable on `ℤ`. -/
theorem summable_norm_add_mul_intCast {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {h : ℝ}
    (hh : 0 < h) (x : ℝ) : Summable (fun j : ℤ ↦ ‖f (x + h * (j : ℝ))‖) :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _) (sum_shifted_sample_finset_le hf hh x)

/-- Uniform shifted regular grid bound $\sum_{j \in \mathbb{Z}} \lVert f(x + h j) \rVert \le
\lceil h^{-1} \rceil \lVert f \rVert_{W(\mathcal{C}, \ell^1)}$ for all `x : ℝ` and `h > 0`. -/
theorem tsum_norm_add_mul_intCast_le {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {h : ℝ}
    (hh : 0 < h) (x : ℝ) :
    (∑' j : ℤ, ‖f (x + h * (j : ℝ))‖) ≤ (⌈h⁻¹⌉₊ : ℝ) * wienerAmalgamOneNorm f :=
  (summable_norm_add_mul_intCast hf hh x).tsum_le_of_sum_le (sum_shifted_sample_finset_le hf hh x)

/-- Regular grid summability: for $f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$ and `h > 0`,
`j ↦ ‖f (h * j)‖` is summable on `ℤ`. -/
theorem summable_norm_sample {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {h : ℝ} (hh : 0 < h) :
    Summable (fun j : ℤ ↦ ‖f (h * (j : ℝ))‖) := by
  simpa only [zero_add] using summable_norm_add_mul_intCast hf hh 0

/-- Uniform regular grid-sampling bound $\sum_{j \in \mathbb{Z}} \lVert f(h j) \rVert \le
\lceil h^{-1} \rceil \lVert f \rVert_{W(\mathcal{C}, \ell^1)}$. -/
theorem tsum_norm_sample_le {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {h : ℝ} (hh : 0 < h) :
    (∑' j : ℤ, ‖f (h * (j : ℝ))‖) ≤ (⌈h⁻¹⌉₊ : ℝ) * wienerAmalgamOneNorm f := by
  simpa only [zero_add] using tsum_norm_add_mul_intCast_le hf hh 0

/-- Scaled Riemann-sum grid bound $h \sum_{j \in \mathbb{Z}} \lVert f(h j) \rVert \le
(1 + h) \lVert f \rVert_{W(\mathcal{C}, \ell^1)}$ for `h > 0`. -/
theorem mul_tsum_norm_sample_le {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {h : ℝ} (hh : 0 < h) :
    h * (∑' j : ℤ, ‖f (h * (j : ℝ))‖) ≤ (1 + h) * wienerAmalgamOneNorm f := by
  calc
    h * (∑' j : ℤ, ‖f (h * (j : ℝ))‖)
        ≤ (h * (⌈h⁻¹⌉₊ : ℝ)) * wienerAmalgamOneNorm f := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (tsum_norm_sample_le hf hh) hh.le
    _ ≤ (1 + h) * wienerAmalgamOneNorm f :=
          mul_le_mul_of_nonneg_right (mul_natCeil_inv_le_one_add hh)
            (wienerAmalgamOneNorm_nonneg f)

/-- Exterior tail grid-sampling bound: for `h > 0` and any radius `R : ℝ`, the sum of
`‖f (h * j)‖` over `|h * j| ≥ R` is at most `⌈h⁻¹⌉₊` times the `localSup` tail over
`|l| ≥ R - 1`. -/
theorem tsum_norm_sample_tail_le {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {h R : ℝ} (hh : 0 < h) :
    (∑' j : {j : ℤ // R ≤ |h * (j : ℝ)|}, ‖f (h * (j.1 : ℝ))‖) ≤
      (⌈h⁻¹⌉₊ : ℝ) * ∑' l : {l : ℤ // R - 1 ≤ |(l : ℝ)|}, localSup f l.1 := by
  classical
  let J := {j : ℤ // R ≤ |h * (j : ℝ)|}
  let L := {l : ℤ // R - 1 ≤ |(l : ℝ)|}
  have hsumJ : Summable (fun j : J ↦ ‖f (h * (j.1 : ℝ))‖) := (summable_norm_sample hf hh).subtype _
  have hsumL : Summable (fun l : L ↦ localSup f l.1) := hf.2.subtype _
  have htail : ∀ j : J, R - 1 ≤ |(⌊h * (j.1 : ℝ)⌋ : ℝ)| := fun j ↦ by
    have hfrac0 : 0 ≤ Int.fract (h * (j.1 : ℝ)) := Int.fract_nonneg _
    have hfrac1 : Int.fract (h * (j.1 : ℝ)) < 1 := Int.fract_lt_one _
    have hdecomp : h * (j.1 : ℝ) = Int.fract (h * (j.1 : ℝ)) + (⌊h * (j.1 : ℝ)⌋ : ℝ) :=
      (Int.fract_add_floor _).symm
    have habs : |h * (j.1 : ℝ)| ≤ 1 + |(⌊h * (j.1 : ℝ)⌋ : ℝ)| := by
      calc
        |h * (j.1 : ℝ)| = |Int.fract (h * (j.1 : ℝ)) + (⌊h * (j.1 : ℝ)⌋ : ℝ)| := by
            conv_lhs => rw [hdecomp]
        _ ≤ |Int.fract (h * (j.1 : ℝ))| + |(⌊h * (j.1 : ℝ)⌋ : ℝ)| := abs_add_le _ _
        _ = Int.fract (h * (j.1 : ℝ)) + |(⌊h * (j.1 : ℝ)⌋ : ℝ)| := by rw [abs_of_nonneg hfrac0]
        _ ≤ 1 + |(⌊h * (j.1 : ℝ)⌋ : ℝ)| := by linarith
    linarith [j.2]
  let ψ : J → L := fun j ↦ ⟨⌊h * (j.1 : ℝ)⌋, htail j⟩
  refine hsumJ.tsum_le_of_sum_le fun u ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := ψ) (t := u.image ψ)
    (fun j hj ↦ Finset.mem_image_of_mem ψ hj)]
  calc
    (∑ l ∈ u.image ψ, ∑ j ∈ u with ψ j = l, ‖f (h * (j.1 : ℝ))‖)
        ≤ ∑ l ∈ u.image ψ, (⌈h⁻¹⌉₊ : ℝ) * localSup f l.1 := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          let fiber := {j ∈ u | ψ j = l}
          let sZ : Finset ℤ := fiber.image Subtype.val
          have hcard_eq : sZ.card = fiber.card :=
            Finset.card_image_of_injective fiber Subtype.val_injective
          have hsZ : ∀ m ∈ sZ, (l.1 : ℝ) ≤ h * (m : ℝ) ∧ h * (m : ℝ) < (l.1 : ℝ) + 1 := by
            intro m hm; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
            exact Int.floor_eq_iff.mp (congrArg Subtype.val (Finset.mem_filter.mp hj).2)
          have hcard : fiber.card ≤ ⌈h⁻¹⌉₊ :=
            hcard_eq ▸ card_grid_mem_unit_interval hh l.1 sZ hsZ
          calc
            (∑ j ∈ fiber, ‖f (h * (j.1 : ℝ))‖)
                ≤ ∑ _ ∈ fiber, localSup f l.1 := Finset.sum_le_sum fun j hj ↦ by
                  have hψ : ⌊h * (j.1 : ℝ)⌋ = l.1 :=
                    congrArg Subtype.val (Finset.mem_filter.mp hj).2
                  simpa only [hψ] using norm_le_localSup_floor hf.1 (h * (j.1 : ℝ))
            _ = (fiber.card : ℝ) * localSup f l.1 := by simp
            _ ≤ (⌈h⁻¹⌉₊ : ℝ) * localSup f l.1 :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (localSup_nonneg f l.1)
    _ = (⌈h⁻¹⌉₊ : ℝ) * ∑ l ∈ u.image ψ, localSup f l.1 := (Finset.mul_sum _ _ _).symm
    _ ≤ (⌈h⁻¹⌉₊ : ℝ) * ∑' l : L, localSup f l.1 :=
          mul_le_mul_of_nonneg_left (hsumL.sum_le_tsum (u.image ψ)
            (fun l _ ↦ localSup_nonneg f l.1)) (Nat.cast_nonneg _)

/-- Vanishing of the exterior `localSup` tail as $R \to \infty$ for
$f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem tendsto_tsum_localSup_tail_atTop {f : ℝ → E} (hf : MemWienerAmalgam₁ f) :
    Filter.Tendsto (fun R : ℝ ↦ ∑' l : {l : ℤ // R ≤ |(l : ℝ)|}, localSup f l.1)
      Filter.atTop (nhds 0) := by
  have heq : (fun R : ℝ ↦ ∑' l : {l : ℤ // R ≤ |(l : ℝ)|}, localSup f l.1) =
      fun R : ℝ ↦ ∑' l : ℤ, {l : ℤ | R ≤ |(l : ℝ)|}.indicator (localSup f) l :=
    funext fun R ↦ tsum_subtype {l : ℤ | R ≤ |(l : ℝ)|} (localSup f)
  rw [heq, show (0 : ℝ) = ∑' _ : ℤ, (0 : ℝ) by simp]
  refine tendsto_tsum_of_dominated_convergence hf.2 (fun l ↦ ?_) ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop |(l : ℝ)|] with R hR
    exact (Set.indicator_of_notMem (not_le_of_gt hR) (localSup f)).symm
  · exact Filter.Eventually.of_forall fun R l ↦
      (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (localSup_nonneg f l))

/-- Vanishing of the exterior sampled grid tail as $R \to \infty$ for
$f \in W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$ and `h > 0`. -/
theorem tendsto_tsum_norm_sample_tail_atTop {f : ℝ → E} (hf : MemWienerAmalgam₁ f) {h : ℝ}
    (hh : 0 < h) :
    Filter.Tendsto (fun R : ℝ ↦ ∑' j : {j : ℤ // R ≤ |h * (j : ℝ)|}, ‖f (h * (j.1 : ℝ))‖)
      Filter.atTop (nhds 0) := by
  have hshift : Filter.Tendsto (fun R : ℝ ↦ R - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1) Filter.tendsto_id
  have hupper : Filter.Tendsto
      (fun R : ℝ ↦ (⌈h⁻¹⌉₊ : ℝ) * ∑' l : {l : ℤ // R - 1 ≤ |(l : ℝ)|}, localSup f l.1)
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_tsum_localSup_tail_atTop hf).comp hshift).const_mul (⌈h⁻¹⌉₊ : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun _ ↦ tsum_norm_sample_tail_le hf hh)

end GridSampling

/-! ### 6. Concrete Benchmark Witnesses (`prop:wa-basic-witnesses`) -/

section Witnesses

/-- Positive benchmark witness: the normalized Gaussian $x \mapsto e^{-\pi x^2}$ belongs to
$W(\mathcal{C}, \ell^1)(\mathbb{R}; \mathbb{C})$. -/
theorem memWienerAmalgam₁_gaussian :
    MemWienerAmalgam₁ (fun x : ℝ ↦ Complex.exp (-Real.pi * (x : ℂ) ^ 2)) := by
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-Real.pi * (x : ℂ) ^ 2)
  have hg_cont : Continuous g :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))
  refine ⟨hg_cont, ?_⟩
  let r : ℝ := Real.exp (-(Real.pi / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hgeom_nat : Summable (fun n : ℕ ↦ Real.exp Real.pi * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (Real.exp Real.pi)
  have hgeom_int : Summable (fun l : ℤ ↦ Real.exp Real.pi * r ^ l.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using hgeom_nat, by simpa using hgeom_nat⟩
  refine Summable.of_nonneg_of_le (localSup_nonneg g) (fun l ↦ ?_) hgeom_int
  refine (localSup_le_iff hg_cont).mpr fun x hx ↦ ?_
  have hnorm : ‖g (x + (l : ℝ))‖ = Real.exp (-Real.pi * (x + (l : ℝ)) ^ 2) := by
    have hcast : (-Real.pi : ℂ) * ((x + (l : ℝ) : ℝ) : ℂ) ^ 2 =
        ((-Real.pi * (x + (l : ℝ)) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    dsimp [g]; rw [hcast, Complex.norm_exp_ofReal]
  rw [hnorm]
  have hx_sq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hl_sq : (x + (l : ℝ)) ^ 2 ≥ (l : ℝ) ^ 2 / 2 - 1 := by nlinarith [sq_nonneg (2 * x + (l : ℝ))]
  have hnatAbs_le_sq : (l.natAbs : ℝ) ≤ (l : ℝ) ^ 2 := by
    have hsq_eq : (l : ℝ) ^ 2 = (l.natAbs : ℝ) ^ 2 := by
      have habs : |(l : ℝ)| = (l.natAbs : ℝ) := by simp
      rw [← sq_abs, habs]
    rw [hsq_eq]
    rcases Nat.eq_zero_or_pos l.natAbs with h0 | hpos
    · simp [h0]
    · nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hpos]
  have hexp_le : -Real.pi * (x + (l : ℝ)) ^ 2 ≤ Real.pi + (-(Real.pi / 2)) * (l.natAbs : ℝ) := by
    nlinarith [Real.pi_pos]
  calc
    Real.exp (-Real.pi * (x + (l : ℝ)) ^ 2)
        ≤ Real.exp (Real.pi + (-(Real.pi / 2)) * (l.natAbs : ℝ)) := Real.exp_le_exp.mpr hexp_le
    _ = Real.exp Real.pi * Real.exp (-(Real.pi / 2) * (l.natAbs : ℝ)) := Real.exp_add _ _
    _ = Real.exp Real.pi * r ^ l.natAbs := by
          dsimp [r]; rw [mul_comm (-(Real.pi / 2)) (l.natAbs : ℝ), Real.exp_nat_mul]

/-- Negative benchmark witness: the constant function `1` does not belong to
$W(\mathcal{C}, \ell^1)(\mathbb{R}; \mathbb{C})$. -/
theorem not_memWienerAmalgam₁_const_one :
    ¬ MemWienerAmalgam₁ (fun _ : ℝ ↦ (1 : ℂ)) := by
  intro h
  have h1 : ∀ l : ℤ, (1 : ℝ) ≤ localSup (fun _ : ℝ ↦ (1 : ℂ)) l := fun l ↦ by
    simpa using norm_add_intCast_le_localSup h.1 ⟨le_rfl, zero_le_one⟩ l
  have hfin : {l : ℤ | (1 : ℝ) ≤ localSup (fun _ : ℝ ↦ (1 : ℂ)) l}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using
      h.2.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
  have huniv : {l : ℤ | (1 : ℝ) ≤ localSup (fun _ : ℝ ↦ (1 : ℂ)) l} = Set.univ :=
    Set.eq_univ_of_forall h1
  exact Set.infinite_univ (huniv ▸ hfin)

/-- Negative benchmark witness: the critical algebraic-decay profile $(1 + |x|)^{-1} \in
\mathcal{C}_0(\mathbb{R}) \cap L^2(\mathbb{R})$ does not belong to
$W(\mathcal{C}, \ell^1)(\mathbb{R}; \mathbb{C})$. -/
theorem not_memWienerAmalgam₁_inv_one_add_abs :
    ¬ MemWienerAmalgam₁ (fun x : ℝ ↦ ((1 + |x|)⁻¹ : ℂ)) := by
  let q : ℝ → ℂ := fun x ↦ ((1 + |x|)⁻¹ : ℂ)
  intro h
  have hsub : Summable (fun n : ℕ ↦ localSup q (n : ℤ)) := h.2.comp_injective Int.ofNat_injective
  have hharm : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsub
    have hbd := norm_add_intCast_le_localSup h.1 ⟨le_rfl, zero_le_one⟩ (n : ℤ)
    have hnorm : ‖q ((0 : ℝ) + ((n : ℤ) : ℝ))‖ = ((n + 1 : ℕ) : ℝ)⁻¹ := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hcast : q ((0 : ℝ) + ((n : ℤ) : ℝ)) = ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
        dsimp [q]; rw [zero_add, Int.cast_natCast, abs_of_nonneg hn0]; push_cast; rw [add_comm]
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rwa [hnorm] at hbd
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hharm)

end Witnesses

end WienerAmalgam

end
