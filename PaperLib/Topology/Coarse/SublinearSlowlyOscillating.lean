/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Coarse.GeometricallySlowlyOscillating
public import Mathlib.Analysis.Convex.Function

/-!
# Sublinearly Slowly Oscillating Functions and Sublinear Ray Tracking

Develops sublinear scaling functions `Metric.SublinearFunction`, $\kappa$-slowly oscillating and
sublinearly slowly oscillating bounded continuous functions, their norm-closed $C^*$-subalgebras
containing the coarse vanishing ideal, the concave equivalence between radial and parametric ray
tracking (`Metric.kappaTracks_iff_kappaTracksParam_of_isConcaveIncreasing`), and concrete
witnesses via `Metric.SublinearFunction.sqrt` and `CoarseSpace.realSignedRatioComplex`.

All declarations are formalized under standard Lean axioms.

## Main definitions

* `Metric.SublinearFunction`: sublinear scaling functions $\kappa : \mathbb{R} \to \mathbb{R}$
  with $\kappa(t) \ge 1$ on $[0, \infty)$ and $\kappa(t)/t \to 0$, together with `constOne`,
  `scaleMaxOne`, `scale`, `sqrt`, and `IsConcaveIncreasing`.
* `Metric.HasKappaVariation`, `Metric.HasSublinearVariation`, `Metric.IsKappaSlowlyOscillating`,
  `Metric.IsSublinearlySlowlyOscillating`: $\kappa$-variation and sublinear variation predicates.
* `Metric.kappaQGStarSubalgebra`, `Metric.sublinearQGStarSubalgebra`: norm-closed unital
  $C^*$-subalgebras of geometrically and $\kappa$- (resp. sublinearly) slowly oscillating
  functions.
* `Metric.KappaTracks`, `Metric.KappaTracksParam`, `Metric.SublinearlyTracks`: radial
  $\kappa$-tracking, parametric $\kappa$-tracking, and sublinear ray tracking relations.

## Main results

* `Metric.SublinearFunction.IsConcaveIncreasing.map_mul_le`: submultiplicative scaling
  $\kappa(\lambda t) \le \lambda \kappa(t)$ for concave increasing sublinear functions.
* `Metric.SublinearFunction.isConcaveIncreasing_sqrt`: `Metric.SublinearFunction.sqrt` is concave
  increasing.
* `Metric.HasKappaVariation.hasVanishingVariation`,
  `Metric.hasKappaVariation_constOne_iff_hasVanishingVariation`, algebraic and uniform closure
  theorems, and `Metric.coarseVanishingIdeal_subset_sublinearQGStarSubalgebra`.
* `Metric.kappaTracks_iff_kappaTracksParam_of_isConcaveIncreasing`: equivalence of radial and
  parametric $\kappa$-tracking along integral quasi-geodesic rays for concave increasing $\kappa$.
* `Metric.realSignedRatioComplex_mem_sublinearQGStarSubalgebra` and
  `Metric.not_isSublinearlySlowlyOscillating_boundedSin`: concrete separation and non-membership
  witnesses on $\mathbb{R}$.

## References

* Y. Qing and K. Rafi, *Sublinearly Morse boundary I: CAT(0) spaces*, Adv. Math. **404** (2022),
  108442, `doi:10.1016/j.aim.2022.108442`.
* M. Cordes, *Morse boundaries of proper geodesic metric spaces*, Groups Geom. Dyn. **11** (2017),
  1281–1306, `doi:10.4171/ggd/429`.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer-Verlag,
  Berlin, 1999, `doi:10.1007/978-3-662-12494-9`.
* P. W. Nowak and G. Yu, *Large Scale Geometry*, European Mathematical Society, Zürich, 2012,
  `doi:10.4171/112`.
-/

public section

open Filter Function Set
open scoped BoundedContinuousFunction NNReal Topology

namespace Metric

/-! ### 1. Sublinear functions and concave increasing scaling -/

section SublinearFunctions

/-- A **sublinear function** $\kappa : \mathbb{R} \to \mathbb{R}$ satisfies $\kappa(t) \ge 1$
for all $t \ge 0$ and $\kappa(t) / t \to 0$ as $t \to \infty$. -/
structure SublinearFunction where
  /-- The underlying real function. -/
  toFun : ℝ → ℝ
  /-- Lower bound $\kappa(t) \ge 1$ for $t \ge 0$. -/
  one_le' : ∀ t ≥ 0, 1 ≤ toFun t
  /-- Sublinear growth $\kappa(t) / t \to 0$ as $t \to \infty$. -/
  tendsto_div_atTop' : Tendsto (fun t ↦ toFun t / t) atTop (𝓝 0)

namespace SublinearFunction

instance instFunLike : FunLike SublinearFunction ℝ ℝ where
  coe κ := κ.toFun
  coe_injective κ₁ κ₂ h := by cases κ₁; cases κ₂; congr

@[ext] theorem ext {κ₁ κ₂ : SublinearFunction} (h : ∀ t, κ₁ t = κ₂ t) : κ₁ = κ₂ :=
  DFunLike.ext κ₁ κ₂ h

@[simp] theorem coe_mk (f : ℝ → ℝ) (h1 : ∀ t ≥ 0, 1 ≤ f t)
    (hlim : Tendsto (fun t ↦ f t / t) atTop (𝓝 0)) :
    ((⟨f, h1, hlim⟩ : SublinearFunction) : ℝ → ℝ) = f := rfl

@[simp] theorem one_le (κ : SublinearFunction) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ κ t := κ.one_le' t ht

@[simp] theorem pos (κ : SublinearFunction) {t : ℝ} (ht : 0 ≤ t) : 0 < κ t :=
  zero_lt_one.trans_le (κ.one_le ht)

@[simp] theorem nonneg (κ : SublinearFunction) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ κ t := (κ.pos ht).le

@[simp] theorem tendsto_div_atTop (κ : SublinearFunction) :
    Tendsto (fun t ↦ κ t / t) atTop (𝓝 0) := κ.tendsto_div_atTop'

/-- The constant sublinear function $t \mapsto 1$. -/
def constOne : SublinearFunction where
  toFun _ := 1
  one_le' _ _ := le_rfl
  tendsto_div_atTop' := tendsto_const_nhds.div_atTop tendsto_id

theorem constOne_def : (constOne : ℝ → ℝ) = fun _ ↦ 1 := by rfl

@[simp, grind =] theorem constOne_apply (t : ℝ) : constOne t = 1 := by rfl

/-- Rescaling a sublinear function by $C \in \mathbb{R}$ while clamping below at $1$:
$t \mapsto \max(1, C \kappa(t))$. -/
def scaleMaxOne (C : ℝ) (κ : SublinearFunction) : SublinearFunction where
  toFun t := max 1 (C * κ t)
  one_le' _ _ := le_max_left 1 _
  tendsto_div_atTop' := by
    have hlim : Tendsto (fun t : ℝ ↦ max (1 / t) (C * (κ t / t))) atTop (𝓝 (max 0 (C * 0))) :=
      (tendsto_const_nhds.div_atTop tendsto_id).max (tendsto_const_nhds.mul κ.tendsto_div_atTop)
    rw [mul_zero, max_self] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← mul_div_assoc]
    rcases le_total 1 (C * κ t) with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h ht.le)]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h ht.le)]

theorem scaleMaxOne_def (C : ℝ) (κ : SublinearFunction) :
    (κ.scaleMaxOne C : ℝ → ℝ) = fun t ↦ max 1 (C * κ t) := by rfl

@[simp, grind =] theorem scaleMaxOne_apply (C : ℝ) (κ : SublinearFunction) (t : ℝ) :
    κ.scaleMaxOne C t = max 1 (C * κ t) := by rfl

/-- Rescaling a sublinear function by $C \ge 1$: $t \mapsto C \kappa(t)$. -/
def scale (C : ℝ) (hC : 1 ≤ C) (κ : SublinearFunction) : SublinearFunction where
  toFun t := C * κ t
  one_le' t ht := one_le_mul_of_one_le_of_one_le hC (κ.one_le ht)
  tendsto_div_atTop' := by
    simpa only [mul_zero, mul_div_assoc] using tendsto_const_nhds.mul κ.tendsto_div_atTop

theorem scale_def (C : ℝ) (hC : 1 ≤ C) (κ : SublinearFunction) :
    (κ.scale C hC : ℝ → ℝ) = fun t ↦ C * κ t := by rfl

@[simp, grind =] theorem scale_apply (C : ℝ) (hC : 1 ≤ C) (κ : SublinearFunction) (t : ℝ) :
    κ.scale C hC t = C * κ t := by rfl

/-- For $C \ge 1$ and $t \ge 0$, `scaleMaxOne C` agrees with `scale C hC`. -/
theorem scaleMaxOne_eq_scale_of_nonneg {C : ℝ} (hC : 1 ≤ C) (κ : SublinearFunction)
    {t : ℝ} (ht : 0 ≤ t) : κ.scaleMaxOne C t = κ.scale C hC t := by
  simp only [scaleMaxOne_apply, scale_apply]
  exact max_eq_right (one_le_mul_of_one_le_of_one_le hC (κ.one_le ht))

private lemma tendsto_sqrt_div_id_atTop :
    Tendsto (fun t : ℝ ↦ Real.sqrt t / t) atTop (𝓝 0) := by
  have hsqrt_top : Tendsto Real.sqrt atTop atTop := tendsto_atTop_atTop.mpr fun B ↦
    ⟨(max B 0) ^ 2, fun t ht ↦ (le_max_left B 0).trans
      ((Real.sqrt_sq (le_max_right B 0)).symm.trans_le (Real.sqrt_le_sqrt ht))⟩
  refine (tendsto_inv_atTop_zero.comp hsqrt_top).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  calc (Real.sqrt t)⁻¹ = Real.sqrt t / (Real.sqrt t * Real.sqrt t) := by
        rw [mul_comm, div_mul_eq_div_div, div_self (Real.sqrt_pos.mpr ht).ne', one_div]
    _ = Real.sqrt t / t := by rw [Real.mul_self_sqrt ht.le]

/-- The canonical square-root sublinear function $t \mapsto 1 + \sqrt{\max(0, t)}$. -/
noncomputable def sqrt : SublinearFunction where
  toFun t := 1 + Real.sqrt (max 0 t)
  one_le' _ _ := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  tendsto_div_atTop' := by
    have hsum : Tendsto (fun t : ℝ ↦ 1 / t + Real.sqrt t / t) atTop (𝓝 (0 + 0)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_sqrt_div_id_atTop
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [max_eq_right ht, add_div]

theorem sqrt_def : (sqrt : ℝ → ℝ) = fun t ↦ 1 + Real.sqrt (max 0 t) := by rfl

@[simp, grind =] theorem sqrt_apply (t : ℝ) : sqrt t = 1 + Real.sqrt (max 0 t) := by rfl

/-- Evaluation of `Metric.SublinearFunction.sqrt` at $t \ge 0$. -/
theorem sqrt_apply_of_nonneg {t : ℝ} (ht : 0 ≤ t) : sqrt t = 1 + Real.sqrt t := by
  rw [sqrt_apply, max_eq_right ht]

/-- A sublinear function is **concave increasing** if it is both concave and monotone on
$[0, \infty)$. -/
def IsConcaveIncreasing (κ : SublinearFunction) : Prop :=
  ConcaveOn ℝ (Set.Ici 0) κ ∧ MonotoneOn κ (Set.Ici 0)

theorem isConcaveIncreasing_def (κ : SublinearFunction) :
    κ.IsConcaveIncreasing = (ConcaveOn ℝ (Set.Ici 0) κ ∧ MonotoneOn κ (Set.Ici 0)) := by rfl

@[simp, grind =] theorem isConcaveIncreasing_iff {κ : SublinearFunction} :
    κ.IsConcaveIncreasing ↔ ConcaveOn ℝ (Set.Ici 0) κ ∧ MonotoneOn κ (Set.Ici 0) := Iff.rfl

/-- A concave increasing sublinear function is concave on $[0, \infty)$. -/
theorem IsConcaveIncreasing.concaveOn {κ : SublinearFunction} (hκ : κ.IsConcaveIncreasing) :
    ConcaveOn ℝ (Set.Ici 0) κ := hκ.1

/-- A concave increasing sublinear function is monotone on $[0, \infty)$. -/
theorem IsConcaveIncreasing.monotoneOn {κ : SublinearFunction} (hκ : κ.IsConcaveIncreasing) :
    MonotoneOn κ (Set.Ici 0) := hκ.2

/-- Concave scaling inequality: if $\kappa$ is concave increasing, $\lambda \ge 1$, and $t \ge 0$,
then $\kappa(\lambda t) \le \lambda \kappa(t)$. -/
theorem IsConcaveIncreasing.map_mul_le {κ : SublinearFunction} (hκ : κ.IsConcaveIncreasing)
    {lam t : ℝ} (hlam : 1 ≤ lam) (ht : 0 ≤ t) : κ (lam * t) ≤ lam * κ t := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hb : 0 ≤ 1 - lam⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hlam)
  have hconv := hκ.concaveOn.2 (mem_Ici.mpr (mul_nonneg hlam_pos.le ht)) (mem_Ici.mpr le_rfl)
    (inv_nonneg.mpr hlam_pos.le) hb (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero, inv_mul_cancel_left₀ hlam_pos.ne'] at hconv
  have hinv : lam⁻¹ * κ (lam * t) ≤ κ t := by linarith [mul_nonneg hb (κ.nonneg le_rfl)]
  calc κ (lam * t) = lam * (lam⁻¹ * κ (lam * t)) := (mul_inv_cancel_left₀ hlam_pos.ne' _).symm
    _ ≤ lam * κ t := mul_le_mul_of_nonneg_left hinv hlam_pos.le

/-- Witness: `Metric.SublinearFunction.sqrt` is concave increasing on $[0, \infty)$. -/
theorem isConcaveIncreasing_sqrt : sqrt.IsConcaveIncreasing := by
  refine ⟨⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩, fun x hx y hy hxy ↦ ?_⟩
  · have hx0 : 0 ≤ x := mem_Ici.mp hx; have hy0 : 0 ≤ y := mem_Ici.mp hy
    simp only [smul_eq_mul, sqrt_apply_of_nonneg hx0, sqrt_apply_of_nonneg hy0,
      sqrt_apply_of_nonneg (add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0))]
    rw [show a * (1 + Real.sqrt x) + b * (1 + Real.sqrt y) =
      1 + (a * Real.sqrt x + b * Real.sqrt y) by nlinarith]
    refine add_le_add_right (Real.le_sqrt_of_sq_le ?_) 1
    have hdiff : (a + b) * (a * x + b * y) - (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
        a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by
      calc (a + b) * (a * x + b * y) - (a * Real.sqrt x + b * Real.sqrt y) ^ 2
          = (a + b) * (a * Real.sqrt x ^ 2 + b * Real.sqrt y ^ 2) -
              (a * Real.sqrt x + b * Real.sqrt y) ^ 2 := by rw [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
        _ = a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (Real.sqrt x - Real.sqrt y) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith
  · simp only [sqrt_apply_of_nonneg (mem_Ici.mp hx), sqrt_apply_of_nonneg (mem_Ici.mp hy)]
    exact add_le_add_right (Real.sqrt_le_sqrt hxy) 1

end SublinearFunction

end SublinearFunctions

/-! ### 2. $\kappa$-slowly oscillating and sublinearly slowly oscillating functions -/

section SublinearVariation

variable {X : Type*} [PseudoMetricSpace X]

/-- A map $f : X \to E$ has **$\kappa$-variation** relative to $x_0 \in X$ if for every
$C > 0$ and $\varepsilon > 0$ there is a bounded set $B \subseteq X$ outside which
$\mathrm{dist}(x, y) \le C \kappa(\mathrm{dist}(x, x_0))$ implies
$\mathrm{dist}(f(x), f(y)) \le \varepsilon$. -/
def HasKappaVariation (x₀ : X) (κ : SublinearFunction) {E : Type*} [PseudoMetricSpace E]
    (f : X → E) : Prop :=
  ∀ C > 0, ∀ ε > 0, ∃ B : Set X, Bornology.IsBounded B ∧
    ∀ x ∉ B, ∀ y ∉ B, dist x y ≤ C * κ (dist x x₀) → dist (f x) (f y) ≤ ε

theorem hasKappaVariation_def (x₀ : X) (κ : SublinearFunction) {E : Type*} [PseudoMetricSpace E]
    (f : X → E) : HasKappaVariation x₀ κ f = (∀ C > 0, ∀ ε > 0, ∃ B : Set X,
      Bornology.IsBounded B ∧ ∀ x ∉ B, ∀ y ∉ B, dist x y ≤ C * κ (dist x x₀) →
        dist (f x) (f y) ≤ ε) := by rfl

@[grind =] theorem hasKappaVariation_iff {x₀ : X} {κ : SublinearFunction} {E : Type*}
    [PseudoMetricSpace E] {f : X → E} :
    HasKappaVariation x₀ κ f ↔ ∀ C > 0, ∀ ε > 0, ∃ B : Set X, Bornology.IsBounded B ∧
      ∀ x ∉ B, ∀ y ∉ B, dist x y ≤ C * κ (dist x x₀) → dist (f x) (f y) ≤ ε := Iff.rfl

/-- A map $f : X \to E$ has **sublinear variation** relative to $x_0 \in X$ if for every
sublinear function $\kappa$ and $\varepsilon > 0$ there is a bounded set $B \subseteq X$ outside
which $\mathrm{dist}(x, y) \le \kappa(\mathrm{dist}(x, x_0))$ implies
$\mathrm{dist}(f(x), f(y)) \le \varepsilon$. -/
def HasSublinearVariation (x₀ : X) {E : Type*} [PseudoMetricSpace E] (f : X → E) : Prop :=
  ∀ κ : SublinearFunction, ∀ ε > 0, ∃ B : Set X, Bornology.IsBounded B ∧
    ∀ x ∉ B, ∀ y ∉ B, dist x y ≤ κ (dist x x₀) → dist (f x) (f y) ≤ ε

theorem hasSublinearVariation_def (x₀ : X) {E : Type*} [PseudoMetricSpace E] (f : X → E) :
    HasSublinearVariation x₀ f = (∀ κ : SublinearFunction, ∀ ε > 0, ∃ B : Set X,
      Bornology.IsBounded B ∧ ∀ x ∉ B, ∀ y ∉ B, dist x y ≤ κ (dist x x₀) →
        dist (f x) (f y) ≤ ε) := by rfl

@[simp, grind =] theorem hasSublinearVariation_iff {x₀ : X} {E : Type*} [PseudoMetricSpace E]
    {f : X → E} :
    HasSublinearVariation x₀ f ↔ ∀ κ : SublinearFunction, ∀ ε > 0, ∃ B : Set X,
      Bornology.IsBounded B ∧ ∀ x ∉ B, ∀ y ∉ B, dist x y ≤ κ (dist x x₀) →
        dist (f x) (f y) ≤ ε := Iff.rfl

/-- Sublinear variation relative to `x₀` is equivalent to $\kappa$-variation for every
sublinear function $\kappa$. -/
theorem hasSublinearVariation_iff_forall_hasKappaVariation {x₀ : X} {E : Type*}
    [PseudoMetricSpace E] {f : X → E} :
    HasSublinearVariation x₀ f ↔ ∀ κ : SublinearFunction, HasKappaVariation x₀ κ f := by
  refine ⟨fun hf κ C _ ε hε ↦ ?_, fun hf κ ε hε ↦ ?_⟩
  · obtain ⟨B, hB, hosc⟩ := hf (κ.scaleMaxOne C) ε hε
    exact ⟨B, hB, fun x hx y hy hxy ↦
      hosc x hx y hy (hxy.trans (by simp [SublinearFunction.scaleMaxOne_apply]))⟩
  · obtain ⟨B, hB, hosc⟩ := hf κ 1 zero_lt_one ε hε
    exact ⟨B, hB, fun x hx y hy hxy ↦ hosc x hx y hy (by simpa only [one_mul] using hxy)⟩

/-- Extracting $\kappa$-variation from sublinear variation for any sublinear function $\kappa$. -/
theorem HasSublinearVariation.hasKappaVariation {x₀ : X} {E : Type*} [PseudoMetricSpace E]
    {f : X → E} (hf : HasSublinearVariation x₀ f) (κ : SublinearFunction) :
    HasKappaVariation x₀ κ f := hasSublinearVariation_iff_forall_hasKappaVariation.mp hf κ

/-- Every map with $\kappa$-variation satisfies `CoarseSpace.HasVanishingVariation`. -/
theorem HasKappaVariation.hasVanishingVariation {x₀ : X} {κ : SublinearFunction} {E : Type*}
    [PseudoMetricSpace E] {f : X → E} (hf : HasKappaVariation x₀ κ f) :
    @CoarseSpace.HasVanishingVariation X E (CoarseSpace.ofPseudoMetricSpace X) _ f := by
  let _ := CoarseSpace.ofPseudoMetricSpace X
  rw [CoarseSpace.hasVanishingVariation_iff_notMem_and]; intro E₀ hE₀ ε hε
  obtain ⟨R, _, hER⟩ := (CoarseSpace.isControlled_ofPseudoMetricSpace_iff).mp hE₀
  let C : ℝ := max 1 R; have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
  obtain ⟨B, hB, hosc⟩ := hf C hCpos (ε / 2) (half_pos hε)
  refine ⟨B, (CoarseSpace.isBounded_ofPseudoMetricSpace_iff).mpr hB, fun {x y} hxy ⟨hx, hy⟩ ↦ ?_⟩
  have hdist : dist x y ≤ C * κ (dist x x₀) := calc
    dist x y ≤ R := hER (x, y) hxy
    _ ≤ C := le_max_right 1 R
    _ = C * 1 := (mul_one C).symm
    _ ≤ C * κ (dist x x₀) := mul_le_mul_of_nonneg_left (κ.one_le dist_nonneg) hCpos.le
  exact (hosc x hx y hy hdist).trans_lt (half_lt_self hε)

/-- For $\kappa = 1$ (`SublinearFunction.constOne`), `HasKappaVariation` coincides with
`CoarseSpace.HasVanishingVariation`. -/
theorem hasKappaVariation_constOne_iff_hasVanishingVariation {x₀ : X} {E : Type*}
    [PseudoMetricSpace E] {f : X → E} :
    HasKappaVariation x₀ SublinearFunction.constOne f ↔
      @CoarseSpace.HasVanishingVariation X E (CoarseSpace.ofPseudoMetricSpace X) _ f := by
  refine ⟨fun hf ↦ hf.hasVanishingVariation, fun hf C hC ε hε ↦ ?_⟩
  let _ := CoarseSpace.ofPseudoMetricSpace X
  let E₀ : SetRel X X := {p : X × X | dist p.1 p.2 ≤ C}
  have hE₀ : CoarseSpace.IsControlled E₀ :=
    CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨C, hC.le, fun _ h ↦ h⟩
  obtain ⟨B, hB, hosc⟩ := (CoarseSpace.hasVanishingVariation_iff_notMem_and.mp hf) hE₀ ε hε
  refine ⟨B, (CoarseSpace.isBounded_ofPseudoMetricSpace_iff).mp hB, fun x hx y hy hxy ↦ ?_⟩
  exact (hosc (by change dist x y ≤ C; simpa [SublinearFunction.constOne_apply] using hxy)
    ⟨hx, hy⟩).le

/-- Every map with sublinear variation satisfies `CoarseSpace.HasVanishingVariation`. -/
theorem HasSublinearVariation.hasVanishingVariation {x₀ : X} {E : Type*} [PseudoMetricSpace E]
    {f : X → E} (hf : HasSublinearVariation x₀ f) :
    @CoarseSpace.HasVanishingVariation X E (CoarseSpace.ofPseudoMetricSpace X) _ f :=
  (hf.hasKappaVariation SublinearFunction.constOne).hasVanishingVariation

section KappaVariationClosure

variable {x₀ : X} {κ : SublinearFunction}

@[simp] theorem hasKappaVariation_const {E : Type*} [PseudoMetricSpace E] (c : E) :
    HasKappaVariation x₀ κ (Function.const X c) :=
  fun _ _ ε hε ↦ ⟨∅, Bornology.isBounded_empty, fun _ _ _ _ _ ↦ by simpa using hε.le⟩

@[simp] theorem hasKappaVariation_zero {E : Type*} [SeminormedAddCommGroup E] :
    HasKappaVariation x₀ κ (0 : X → E) := hasKappaVariation_const 0

@[simp] theorem hasKappaVariation_one {R : Type*} [PseudoMetricSpace R] [One R] :
    HasKappaVariation x₀ κ (1 : X → R) := hasKappaVariation_const 1

/-- Postcomposition with a Lipschitz map preserves $\kappa$-variation. -/
theorem HasKappaVariation.lipschitzWith_comp {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {L : ℝ≥0} {h : E → F} (hh : LipschitzWith L h) {f : X → E}
    (hf : HasKappaVariation x₀ κ f) : HasKappaVariation x₀ κ (h ∘ f) := by
  intro C hC ε hε
  rcases eq_or_lt_of_le L.coe_nonneg with hL0 | hLpos
  · exact ⟨∅, Bornology.isBounded_empty, fun x _ y _ _ ↦
      ((hh.dist_le_mul (f x) (f y)).trans_eq (by rw [← hL0, zero_mul])).trans hε.le⟩
  · obtain ⟨B, hB, hosc⟩ := hf C hC (ε / L) (div_pos hε hLpos)
    exact ⟨B, hB, fun x hx y hy hxy ↦ (hh.dist_le_mul (f x) (f y)).trans
      ((mul_le_mul_of_nonneg_left (hosc x hx y hy hxy) hLpos.le).trans_eq
        (mul_div_cancel₀ ε hLpos.ne'))⟩

/-- Uniform limits along a nontrivial filter preserve $\kappa$-variation. -/
theorem HasKappaVariation.uniformLimit {E ι : Type*} [PseudoMetricSpace E] {l : Filter ι}
    [l.NeBot] {F : ι → X → E} {f : X → E} (htend : TendstoUniformly F f l)
    (hF : ∀ᶠ i in l, HasKappaVariation x₀ κ (F i)) : HasKappaVariation x₀ κ f := by
  intro C hC ε hε
  obtain ⟨i, hiF, hdist⟩ :=
    (hF.and ((Metric.tendstoUniformly_iff.mp htend) (ε / 3) (by positivity))).exists
  obtain ⟨B, hB, hosc⟩ := hiF C hC (ε / 3) (by positivity)
  refine ⟨B, hB, fun x hx y hy hxy ↦ ?_⟩
  linarith [dist_triangle4 (f x) (F i x) (F i y) (f y), dist_comm (F i y) (f y),
    hdist x, hdist y, hosc x hx y hy hxy]

/-- Pointwise sum preserves $\kappa$-variation. -/
theorem HasKappaVariation.add {E : Type*} [SeminormedAddCommGroup E] {f g : X → E}
    (hf : HasKappaVariation x₀ κ f) (hg : HasKappaVariation x₀ κ g) :
    HasKappaVariation x₀ κ (f + g) := by
  intro C hC ε hε
  obtain ⟨B₁, hB₁, hfosc⟩ := hf C hC (ε / 2) (half_pos hε)
  obtain ⟨B₂, hB₂, hgosc⟩ := hg C hC (ε / 2) (half_pos hε)
  refine ⟨B₁ ∪ B₂, hB₁.union hB₂, fun x hx y hy hxy ↦ ?_⟩
  exact (dist_add_add_le _ _ _ _).trans ((add_le_add
    (hfosc x (fun h ↦ hx (.inl h)) y (fun h ↦ hy (.inl h)) hxy)
    (hgosc x (fun h ↦ hx (.inr h)) y (fun h ↦ hy (.inr h)) hxy)).trans_eq (add_halves ε))

/-- Pointwise negation preserves $\kappa$-variation. -/
theorem HasKappaVariation.neg {E : Type*} [SeminormedAddCommGroup E] {f : X → E}
    (hf : HasKappaVariation x₀ κ f) : HasKappaVariation x₀ κ (-f) :=
  hf.lipschitzWith_comp isometry_neg.lipschitzWith

/-- Pointwise difference preserves $\kappa$-variation. -/
theorem HasKappaVariation.sub {E : Type*} [SeminormedAddCommGroup E] {f g : X → E}
    (hf : HasKappaVariation x₀ κ f) (hg : HasKappaVariation x₀ κ g) :
    HasKappaVariation x₀ κ (f - g) := sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Scalar multiplication preserves $\kappa$-variation. -/
theorem HasKappaVariation.smul {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (c : 𝕜) {f : X → E} (hf : HasKappaVariation x₀ κ f) :
    HasKappaVariation x₀ κ (c • f) := by
  intro C hC ε hε
  rcases eq_or_lt_of_le (norm_nonneg c) with hc0 | hcpos
  · exact ⟨∅, Bornology.isBounded_empty, fun x _ y _ _ ↦ by simp [norm_eq_zero.mp hc0.symm, hε.le]⟩
  · obtain ⟨B, hB, hosc⟩ := hf C hC (ε / ‖c‖) (div_pos hε hcpos)
    refine ⟨B, hB, fun x hx y hy hxy ↦ ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀]
    exact (mul_le_mul_of_nonneg_left (hosc x hx y hy hxy) hcpos.le).trans_eq
      (mul_div_cancel₀ ε hcpos.ne')

/-- Pointwise star involution preserves $\kappa$-variation. -/
theorem HasKappaVariation.star {E : Type*} [SeminormedAddCommGroup E] [StarAddMonoid E]
    [NormedStarGroup E] {f : X → E} (hf : HasKappaVariation x₀ κ f) :
    HasKappaVariation x₀ κ (star f) := fun C hC ε hε ↦
  let ⟨B, hB, hosc⟩ := hf C hC ε hε
  ⟨B, hB, fun x hx y hy hxy ↦ by
    simpa only [Pi.star_apply, dist_eq_norm, ← star_sub, norm_star] using hosc x hx y hy hxy⟩

end KappaVariationClosure

section SlowlyOscillatingDefs

/-- A bounded continuous function $f : X \to_b E$ is **$\kappa$-slowly oscillating** relative to
$x_0 \in X$ if its underlying map has $\kappa$-variation. -/
def IsKappaSlowlyOscillating (x₀ : X) (κ : SublinearFunction) {E : Type*} [PseudoMetricSpace E]
    (f : X →ᵇ E) : Prop := HasKappaVariation x₀ κ (f : X → E)

theorem isKappaSlowlyOscillating_def (x₀ : X) (κ : SublinearFunction) {E : Type*}
    [PseudoMetricSpace E] (f : X →ᵇ E) :
    IsKappaSlowlyOscillating x₀ κ f = HasKappaVariation x₀ κ (f : X → E) := by rfl

@[simp, grind =] theorem isKappaSlowlyOscillating_iff {x₀ : X} {κ : SublinearFunction}
    {E : Type*} [PseudoMetricSpace E] {f : X →ᵇ E} :
    IsKappaSlowlyOscillating x₀ κ f ↔ HasKappaVariation x₀ κ (f : X → E) := Iff.rfl

/-- A bounded continuous function $f : X \to_b E$ is **sublinearly slowly oscillating** relative
to $x_0 \in X$ if its underlying map has sublinear variation. -/
def IsSublinearlySlowlyOscillating (x₀ : X) {E : Type*} [PseudoMetricSpace E]
    (f : X →ᵇ E) : Prop := HasSublinearVariation x₀ (f : X → E)

theorem isSublinearlySlowlyOscillating_def (x₀ : X) {E : Type*} [PseudoMetricSpace E]
    (f : X →ᵇ E) :
    IsSublinearlySlowlyOscillating x₀ f = HasSublinearVariation x₀ (f : X → E) := by rfl

@[simp, grind =] theorem isSublinearlySlowlyOscillating_iff {x₀ : X} {E : Type*}
    [PseudoMetricSpace E] {f : X →ᵇ E} :
    IsSublinearlySlowlyOscillating x₀ f ↔ HasSublinearVariation x₀ (f : X → E) := Iff.rfl

/-- Sublinearly slowly oscillating functions are those that are $\kappa$-slowly oscillating
for every sublinear function $\kappa$. -/
theorem isSublinearlySlowlyOscillating_iff_forall_isKappaSlowlyOscillating {x₀ : X} {E : Type*}
    [PseudoMetricSpace E] {f : X →ᵇ E} :
    IsSublinearlySlowlyOscillating x₀ f ↔
      ∀ κ : SublinearFunction, IsKappaSlowlyOscillating x₀ κ f :=
  hasSublinearVariation_iff_forall_hasKappaVariation

/-- Every $\kappa$-slowly oscillating function is a Higson function. -/
theorem IsKappaSlowlyOscillating.isHigsonFunction {x₀ : X} {κ : SublinearFunction} {E : Type*}
    [PseudoMetricSpace E] {f : X →ᵇ E} (hf : IsKappaSlowlyOscillating x₀ κ f) :
    @CoarseSpace.IsHigsonFunction X E _ (CoarseSpace.ofPseudoMetricSpace X) _ f :=
  hf.hasVanishingVariation

/-- For $\kappa = 1$ (`SublinearFunction.constOne`), `IsKappaSlowlyOscillating` coincides with
`CoarseSpace.IsHigsonFunction`. -/
theorem isKappaSlowlyOscillating_constOne_iff_isHigsonFunction {x₀ : X} {E : Type*}
    [PseudoMetricSpace E] {f : X →ᵇ E} :
    IsKappaSlowlyOscillating x₀ SublinearFunction.constOne f ↔
      @CoarseSpace.IsHigsonFunction X E _ (CoarseSpace.ofPseudoMetricSpace X) _ f :=
  hasKappaVariation_constOne_iff_hasVanishingVariation

/-- Every sublinearly slowly oscillating function is $\kappa$-slowly oscillating for all
$\kappa$. -/
theorem IsSublinearlySlowlyOscillating.isKappaSlowlyOscillating {x₀ : X} {E : Type*}
    [PseudoMetricSpace E] {f : X →ᵇ E} (hf : IsSublinearlySlowlyOscillating x₀ f)
    (κ : SublinearFunction) : IsKappaSlowlyOscillating x₀ κ f := hf.hasKappaVariation κ

/-- Every sublinearly slowly oscillating function is a Higson function. -/
theorem IsSublinearlySlowlyOscillating.isHigsonFunction {x₀ : X} {E : Type*}
    [PseudoMetricSpace E] {f : X →ᵇ E} (hf : IsSublinearlySlowlyOscillating x₀ f) :
    @CoarseSpace.IsHigsonFunction X E _ (CoarseSpace.ofPseudoMetricSpace X) _ f :=
  hf.hasVanishingVariation

end SlowlyOscillatingDefs

section SlowlyOscillatingClosure

variable {x₀ : X} {κ : SublinearFunction}

/-- Constant bounded continuous functions are $\kappa$-slowly oscillating. -/
theorem isKappaSlowlyOscillating_const {E : Type*} [PseudoMetricSpace E] (c : E) :
    IsKappaSlowlyOscillating x₀ κ (BoundedContinuousFunction.const X c) :=
  hasKappaVariation_const c

/-- Zero is $\kappa$-slowly oscillating. -/
theorem IsKappaSlowlyOscillating.zero {E : Type*} [SeminormedAddCommGroup E] :
    IsKappaSlowlyOscillating x₀ κ (0 : X →ᵇ E) := hasKappaVariation_zero

/-- One is $\kappa$-slowly oscillating. -/
theorem IsKappaSlowlyOscillating.one {R : Type*} [PseudoMetricSpace R] [One R] :
    IsKappaSlowlyOscillating x₀ κ (1 : X →ᵇ R) := hasKappaVariation_one

/-- Sum of $\kappa$-slowly oscillating functions is $\kappa$-slowly oscillating. -/
theorem IsKappaSlowlyOscillating.add {E : Type*} [SeminormedAddCommGroup E] {f g : X →ᵇ E}
    (hf : IsKappaSlowlyOscillating x₀ κ f) (hg : IsKappaSlowlyOscillating x₀ κ g) :
    IsKappaSlowlyOscillating x₀ κ (f + g) := HasKappaVariation.add hf hg

/-- Negation of a $\kappa$-slowly oscillating function is $\kappa$-slowly oscillating. -/
theorem IsKappaSlowlyOscillating.neg {E : Type*} [SeminormedAddCommGroup E] {f : X →ᵇ E}
    (hf : IsKappaSlowlyOscillating x₀ κ f) : IsKappaSlowlyOscillating x₀ κ (-f) :=
  HasKappaVariation.neg hf

/-- Difference of $\kappa$-slowly oscillating functions is $\kappa$-slowly oscillating. -/
theorem IsKappaSlowlyOscillating.sub {E : Type*} [SeminormedAddCommGroup E] {f g : X →ᵇ E}
    (hf : IsKappaSlowlyOscillating x₀ κ f) (hg : IsKappaSlowlyOscillating x₀ κ g) :
    IsKappaSlowlyOscillating x₀ κ (f - g) := HasKappaVariation.sub hf hg

/-- Scalar multiple of a $\kappa$-slowly oscillating function is $\kappa$-slowly oscillating. -/
theorem IsKappaSlowlyOscillating.smul {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (c : 𝕜) {f : X →ᵇ E} (hf : IsKappaSlowlyOscillating x₀ κ f) :
    IsKappaSlowlyOscillating x₀ κ (c • f) := HasKappaVariation.smul c hf

/-- Product of $\kappa$-slowly oscillating bounded continuous functions is $\kappa$-slowly
oscillating. -/
theorem IsKappaSlowlyOscillating.mul {R : Type*} [NonUnitalSeminormedRing R] {f g : X →ᵇ R}
    (hf : IsKappaSlowlyOscillating x₀ κ f) (hg : IsKappaSlowlyOscillating x₀ κ g) :
    IsKappaSlowlyOscillating x₀ κ (f * g) := by
  intro C hC ε hε
  let M : ℝ := ‖f‖ + ‖g‖ + 1; have hMpos : 0 < M := by positivity
  obtain ⟨B₁, hB₁, hfosc⟩ := hf C hC (ε / (2 * M)) (by positivity)
  obtain ⟨B₂, hB₂, hgosc⟩ := hg C hC (ε / (2 * M)) (by positivity)
  refine ⟨B₁ ∪ B₂, hB₁.union hB₂, fun x hx y hy hxy ↦ ?_⟩
  have hdf : ‖f x - f y‖ ≤ ε / (2 * M) := by
    simpa only [dist_eq_norm] using hfosc x (fun h ↦ hx (.inl h)) y (fun h ↦ hy (.inl h)) hxy
  have hdg : ‖g x - g y‖ ≤ ε / (2 * M) := by
    simpa only [dist_eq_norm] using hgosc x (fun h ↦ hx (.inr h)) y (fun h ↦ hy (.inr h)) hxy
  change dist (f x * g x) (f y * g y) ≤ ε
  rw [dist_eq_norm, show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by
    simp only [mul_sub, sub_mul, sub_add_sub_cancel]]
  have h1 : ‖f x‖ * ‖g x - g y‖ ≤ M * (ε / (2 * M)) := mul_le_mul
    ((f.norm_coe_le_norm x).trans (by linarith [norm_nonneg g])) hdg (norm_nonneg _) hMpos.le
  have h2 : ‖f x - f y‖ * ‖g y‖ ≤ (ε / (2 * M)) * M := mul_le_mul hdf
    ((g.norm_coe_le_norm y).trans (by linarith [norm_nonneg f])) (norm_nonneg _) (by positivity)
  have hsum := ((norm_add_le (f x * (g x - g y)) ((f x - f y) * g y)).trans
    (add_le_add (norm_mul_le (f x) (g x - g y)) (norm_mul_le (f x - f y) (g y)))).trans
      (add_le_add h1 h2)
  exact hsum.trans_eq (by have hMne : M ≠ 0 := hMpos.ne'; field_simp; ring)

/-- Star involution preserves $\kappa$-slowly oscillating bounded continuous functions. -/
theorem IsKappaSlowlyOscillating.star {E : Type*} [SeminormedAddCommGroup E] [StarAddMonoid E]
    [NormedStarGroup E] {f : X →ᵇ E} (hf : IsKappaSlowlyOscillating x₀ κ f) :
    IsKappaSlowlyOscillating x₀ κ (star f) := HasKappaVariation.star hf

/-- Postcomposition with a Lipschitz map preserves $\kappa$-slowly oscillating bounded
continuous functions. -/
theorem IsKappaSlowlyOscillating.comp_lipschitz {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {L : ℝ≥0} {g : E → F} (hg : LipschitzWith L g) {f : X →ᵇ E}
    (hf : IsKappaSlowlyOscillating x₀ κ f) : IsKappaSlowlyOscillating x₀ κ (f.comp g hg) :=
  HasKappaVariation.lipschitzWith_comp hg hf

/-- Uniform limits along a nontrivial filter preserve $\kappa$-slowly oscillating functions. -/
theorem IsKappaSlowlyOscillating.tendstoUniformly {E ι : Type*} [PseudoMetricSpace E]
    {l : Filter ι} [l.NeBot] {F : ι → X →ᵇ E} {f : X →ᵇ E}
    (htend : TendstoUniformly (fun i x ↦ F i x) f l)
    (hF : ∀ᶠ i in l, IsKappaSlowlyOscillating x₀ κ (F i)) :
    IsKappaSlowlyOscillating x₀ κ f := HasKappaVariation.uniformLimit htend hF

/-- The set of $\kappa$-slowly oscillating bounded continuous functions is norm-closed. -/
theorem IsKappaSlowlyOscillating.isClosed {E : Type*} [PseudoMetricSpace E] :
    IsClosed {f : X →ᵇ E | IsKappaSlowlyOscillating x₀ κ f} := by
  rw [← closure_subset_iff_isClosed]; intro f hf
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hf
  have htend : TendstoUniformly (fun n x ↦ u n x) f atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu_lim) ε hε
    filter_upwards [eventually_ge_atTop N] with n hn x
    rw [dist_comm]; exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (hN n hn)
  exact IsKappaSlowlyOscillating.tendstoUniformly htend (Eventually.of_forall hu_mem)

private lemma isSub_of {E : Type*} [PseudoMetricSpace E] {f : X →ᵇ E}
    (hf : ∀ κ : SublinearFunction, IsKappaSlowlyOscillating x₀ κ f) :
    IsSublinearlySlowlyOscillating x₀ f :=
  isSublinearlySlowlyOscillating_iff_forall_isKappaSlowlyOscillating.mpr hf

/-- Constant bounded continuous functions are sublinearly slowly oscillating. -/
theorem isSublinearlySlowlyOscillating_const {E : Type*} [PseudoMetricSpace E] (c : E) :
    IsSublinearlySlowlyOscillating x₀ (BoundedContinuousFunction.const X c) :=
  isSub_of fun _ ↦ isKappaSlowlyOscillating_const c

/-- Zero is sublinearly slowly oscillating. -/
theorem IsSublinearlySlowlyOscillating.zero {E : Type*} [SeminormedAddCommGroup E] :
    IsSublinearlySlowlyOscillating x₀ (0 : X →ᵇ E) := isSub_of fun _ ↦ IsKappaSlowlyOscillating.zero

/-- One is sublinearly slowly oscillating. -/
theorem IsSublinearlySlowlyOscillating.one {R : Type*} [PseudoMetricSpace R] [One R] :
    IsSublinearlySlowlyOscillating x₀ (1 : X →ᵇ R) := isSub_of fun _ ↦ IsKappaSlowlyOscillating.one

/-- Sum of sublinearly slowly oscillating functions is sublinearly slowly oscillating. -/
theorem IsSublinearlySlowlyOscillating.add {E : Type*} [SeminormedAddCommGroup E] {f g : X →ᵇ E}
    (hf : IsSublinearlySlowlyOscillating x₀ f) (hg : IsSublinearlySlowlyOscillating x₀ g) :
    IsSublinearlySlowlyOscillating x₀ (f + g) :=
  isSub_of fun κ ↦ (hf.isKappaSlowlyOscillating κ).add (hg.isKappaSlowlyOscillating κ)

/-- Negation of a sublinearly slowly oscillating function is sublinearly slowly oscillating. -/
theorem IsSublinearlySlowlyOscillating.neg {E : Type*} [SeminormedAddCommGroup E] {f : X →ᵇ E}
    (hf : IsSublinearlySlowlyOscillating x₀ f) : IsSublinearlySlowlyOscillating x₀ (-f) :=
  isSub_of fun κ ↦ (hf.isKappaSlowlyOscillating κ).neg

/-- Difference of sublinearly slowly oscillating functions is sublinearly slowly oscillating. -/
theorem IsSublinearlySlowlyOscillating.sub {E : Type*} [SeminormedAddCommGroup E] {f g : X →ᵇ E}
    (hf : IsSublinearlySlowlyOscillating x₀ f) (hg : IsSublinearlySlowlyOscillating x₀ g) :
    IsSublinearlySlowlyOscillating x₀ (f - g) :=
  isSub_of fun κ ↦ (hf.isKappaSlowlyOscillating κ).sub (hg.isKappaSlowlyOscillating κ)

/-- Scalar multiple of a sublinearly slowly oscillating function is sublinearly slowly
oscillating. -/
theorem IsSublinearlySlowlyOscillating.smul {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) {f : X →ᵇ E}
    (hf : IsSublinearlySlowlyOscillating x₀ f) : IsSublinearlySlowlyOscillating x₀ (c • f) :=
  isSub_of fun κ ↦ (hf.isKappaSlowlyOscillating κ).smul c

/-- Product of sublinearly slowly oscillating functions is sublinearly slowly oscillating. -/
theorem IsSublinearlySlowlyOscillating.mul {R : Type*} [NonUnitalSeminormedRing R] {f g : X →ᵇ R}
    (hf : IsSublinearlySlowlyOscillating x₀ f) (hg : IsSublinearlySlowlyOscillating x₀ g) :
    IsSublinearlySlowlyOscillating x₀ (f * g) :=
  isSub_of fun κ ↦ (hf.isKappaSlowlyOscillating κ).mul (hg.isKappaSlowlyOscillating κ)

/-- Star involution preserves sublinearly slowly oscillating functions. -/
theorem IsSublinearlySlowlyOscillating.star {E : Type*} [SeminormedAddCommGroup E]
    [StarAddMonoid E] [NormedStarGroup E] {f : X →ᵇ E}
    (hf : IsSublinearlySlowlyOscillating x₀ f) : IsSublinearlySlowlyOscillating x₀ (star f) :=
  isSub_of fun κ ↦ (hf.isKappaSlowlyOscillating κ).star

/-- Postcomposition with a Lipschitz map preserves sublinearly slowly oscillating functions. -/
theorem IsSublinearlySlowlyOscillating.comp_lipschitz {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {L : ℝ≥0} {g : E → F} (hg : LipschitzWith L g) {f : X →ᵇ E}
    (hf : IsSublinearlySlowlyOscillating x₀ f) : IsSublinearlySlowlyOscillating x₀ (f.comp g hg) :=
  isSub_of fun κ ↦ (hf.isKappaSlowlyOscillating κ).comp_lipschitz hg

/-- The set of sublinearly slowly oscillating bounded continuous functions is norm-closed. -/
theorem IsSublinearlySlowlyOscillating.isClosed {E : Type*} [PseudoMetricSpace E] :
    IsClosed {f : X →ᵇ E | IsSublinearlySlowlyOscillating x₀ f} := by
  have heq : {f : X →ᵇ E | IsSublinearlySlowlyOscillating x₀ f} =
      ⋂ κ : SublinearFunction, {f : X →ᵇ E | IsKappaSlowlyOscillating x₀ κ f} := by
    ext f; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact isSublinearlySlowlyOscillating_iff_forall_isKappaSlowlyOscillating
  rw [heq]; exact isClosed_iInter fun _ ↦ IsKappaSlowlyOscillating.isClosed

/-- Every bounded continuous function vanishing at coarse infinity has sublinear variation. -/
theorem vanishesAtCoarseInfinity_hasSublinearVariation {E : Type*} [SeminormedAddCommGroup E]
    {f : X →ᵇ E}
    (hf : @CoarseSpace.VanishesAtCoarseInfinity X E _ (CoarseSpace.ofPseudoMetricSpace X) _ f) :
    HasSublinearVariation x₀ (f : X → E) := by
  intro κ ε hε
  obtain ⟨B, hB, hBε⟩ := (@CoarseSpace.vanishesAtCoarseInfinity_iff_forall_pos X E _
    (CoarseSpace.ofPseudoMetricSpace X) _ f).mp hf (ε / 2) (half_pos hε)
  refine ⟨B, (CoarseSpace.isBounded_ofPseudoMetricSpace_iff).mp hB, fun x hx y hy _ ↦ ?_⟩
  exact (dist_le_norm_add_norm (f x) (f y)).trans
    ((add_lt_add (hBε x hx) (hBε y hy)).le.trans_eq (add_halves ε))

/-- Every bounded continuous function vanishing at coarse infinity is sublinearly slowly
oscillating. -/
theorem vanishesAtCoarseInfinity_isSublinearlySlowlyOscillating {E : Type*}
    [SeminormedAddCommGroup E] {f : X →ᵇ E}
    (hf : @CoarseSpace.VanishesAtCoarseInfinity X E _ (CoarseSpace.ofPseudoMetricSpace X) _ f) :
    IsSublinearlySlowlyOscillating x₀ f := vanishesAtCoarseInfinity_hasSublinearVariation hf

/-- Every bounded continuous function vanishing at coarse infinity is $\kappa$-slowly
oscillating. -/
theorem vanishesAtCoarseInfinity_isKappaSlowlyOscillating {E : Type*} [SeminormedAddCommGroup E]
    (κ : SublinearFunction) {f : X →ᵇ E}
    (hf : @CoarseSpace.VanishesAtCoarseInfinity X E _ (CoarseSpace.ofPseudoMetricSpace X) _ f) :
    IsKappaSlowlyOscillating x₀ κ f :=
  (vanishesAtCoarseInfinity_isSublinearlySlowlyOscillating hf).isKappaSlowlyOscillating κ

end SlowlyOscillatingClosure

section Subalgebras

/-- The unital $C^*$-subalgebra of complex-valued geometrically slowly oscillating functions
that are also $\kappa$-slowly oscillating relative to $x_0$. -/
noncomputable def kappaQGStarSubalgebra (x₀ : X) (κ : SublinearFunction) :
    StarSubalgebra ℂ (X →ᵇ ℂ) where
  carrier := {f | IsGeometricallySlowlyOscillating f ∧ IsKappaSlowlyOscillating x₀ κ f}
  mul_mem' hf hg := ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩
  one_mem' := ⟨IsGeometricallySlowlyOscillating.one, IsKappaSlowlyOscillating.one⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨IsGeometricallySlowlyOscillating.zero, IsKappaSlowlyOscillating.zero⟩
  algebraMap_mem' c := ⟨isGeometricallySlowlyOscillating_const c, isKappaSlowlyOscillating_const c⟩
  star_mem' hf := ⟨hf.1.star, hf.2.star⟩

theorem kappaQGStarSubalgebra_def (x₀ : X) (κ : SublinearFunction) :
    (kappaQGStarSubalgebra x₀ κ : Set (X →ᵇ ℂ)) =
      {f | IsGeometricallySlowlyOscillating f ∧ IsKappaSlowlyOscillating x₀ κ f} := by rfl

@[simp, grind =] theorem mem_kappaQGStarSubalgebra_iff {x₀ : X} {κ : SublinearFunction}
    {f : X →ᵇ ℂ} :
    f ∈ kappaQGStarSubalgebra x₀ κ ↔
      IsGeometricallySlowlyOscillating f ∧ IsKappaSlowlyOscillating x₀ κ f := Iff.rfl

instance isClosed_kappaQGStarSubalgebra (x₀ : X) (κ : SublinearFunction) :
    IsClosed (kappaQGStarSubalgebra x₀ κ : Set (X →ᵇ ℂ)) :=
  IsGeometricallySlowlyOscillating.isClosed.inter IsKappaSlowlyOscillating.isClosed

/-- `kappaQGStarSubalgebra` is contained in `qgStarSubalgebra`. -/
theorem kappaQGStarSubalgebra_le_qgStarSubalgebra (x₀ : X) (κ : SublinearFunction) :
    kappaQGStarSubalgebra x₀ κ ≤ qgStarSubalgebra X := fun _ hf ↦
  mem_qgStarSubalgebra_iff.mpr (mem_kappaQGStarSubalgebra_iff.mp hf).1

/-- For $\kappa = 1$, `kappaQGStarSubalgebra` coincides with `qgStarSubalgebra`. -/
theorem kappaQGStarSubalgebra_constOne_eq_qgStarSubalgebra (x₀ : X) :
    kappaQGStarSubalgebra x₀ SublinearFunction.constOne = qgStarSubalgebra X := by
  ext f; simp only [mem_kappaQGStarSubalgebra_iff, mem_qgStarSubalgebra_iff,
    isKappaSlowlyOscillating_constOne_iff_isHigsonFunction]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (isGeometricallySlowlyOscillating_iff.mp h).1⟩⟩

/-- The coarse vanishing ideal is contained in `kappaQGStarSubalgebra`. -/
theorem coarseVanishingIdeal_subset_kappaQGStarSubalgebra (x₀ : X) (κ : SublinearFunction) :
    (@CoarseSpace.coarseVanishingIdeal X ℂ _ (CoarseSpace.ofPseudoMetricSpace X) _ :
        Set (X →ᵇ ℂ)) ⊆ (kappaQGStarSubalgebra x₀ κ : Set (X →ᵇ ℂ)) :=
  fun _ hf ↦ ⟨vanishesAtCoarseInfinity_isGeometricallySlowlyOscillating hf,
    vanishesAtCoarseInfinity_isKappaSlowlyOscillating κ hf⟩

/-- The unital $C^*$-subalgebra of complex-valued geometrically slowly oscillating functions
that are sublinearly slowly oscillating relative to $x_0$. -/
noncomputable def sublinearQGStarSubalgebra (x₀ : X) : StarSubalgebra ℂ (X →ᵇ ℂ) where
  carrier := {f | IsGeometricallySlowlyOscillating f ∧ IsSublinearlySlowlyOscillating x₀ f}
  mul_mem' hf hg := ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩
  one_mem' := ⟨IsGeometricallySlowlyOscillating.one, IsSublinearlySlowlyOscillating.one⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨IsGeometricallySlowlyOscillating.zero, IsSublinearlySlowlyOscillating.zero⟩
  algebraMap_mem' c := ⟨isGeometricallySlowlyOscillating_const c,
    isSublinearlySlowlyOscillating_const c⟩
  star_mem' hf := ⟨hf.1.star, hf.2.star⟩

theorem sublinearQGStarSubalgebra_def (x₀ : X) :
    (sublinearQGStarSubalgebra x₀ : Set (X →ᵇ ℂ)) =
      {f | IsGeometricallySlowlyOscillating f ∧ IsSublinearlySlowlyOscillating x₀ f} := by rfl

@[simp, grind =] theorem mem_sublinearQGStarSubalgebra_iff {x₀ : X} {f : X →ᵇ ℂ} :
    f ∈ sublinearQGStarSubalgebra x₀ ↔
      IsGeometricallySlowlyOscillating f ∧ IsSublinearlySlowlyOscillating x₀ f := Iff.rfl

instance isClosed_sublinearQGStarSubalgebra (x₀ : X) :
    IsClosed (sublinearQGStarSubalgebra x₀ : Set (X →ᵇ ℂ)) :=
  IsGeometricallySlowlyOscillating.isClosed.inter IsSublinearlySlowlyOscillating.isClosed

/-- `sublinearQGStarSubalgebra` is contained in `kappaQGStarSubalgebra`. -/
theorem sublinearQGStarSubalgebra_le_kappaQGStarSubalgebra (x₀ : X) (κ : SublinearFunction) :
    sublinearQGStarSubalgebra x₀ ≤ kappaQGStarSubalgebra x₀ κ :=
  fun _ hf ↦ ⟨hf.1, hf.2.isKappaSlowlyOscillating κ⟩

/-- `sublinearQGStarSubalgebra` is contained in `qgStarSubalgebra`. -/
theorem sublinearQGStarSubalgebra_le_qgStarSubalgebra (x₀ : X) :
    sublinearQGStarSubalgebra x₀ ≤ qgStarSubalgebra X := fun _ hf ↦
  mem_qgStarSubalgebra_iff.mpr (mem_sublinearQGStarSubalgebra_iff.mp hf).1

/-- The coarse vanishing ideal is contained in `sublinearQGStarSubalgebra`. -/
theorem coarseVanishingIdeal_subset_sublinearQGStarSubalgebra (x₀ : X) :
    (@CoarseSpace.coarseVanishingIdeal X ℂ _ (CoarseSpace.ofPseudoMetricSpace X) _ :
        Set (X →ᵇ ℂ)) ⊆ (sublinearQGStarSubalgebra x₀ : Set (X →ᵇ ℂ)) :=
  fun _ hf ↦ ⟨vanishesAtCoarseInfinity_isGeometricallySlowlyOscillating hf,
    vanishesAtCoarseInfinity_isSublinearlySlowlyOscillating hf⟩

end Subalgebras

end SublinearVariation

/-! ### 3. Ray tracking relations and concave equivalence -/

section RayTracking

section RayTrackingDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Radial $\kappa$-tracking: `g` and `h` satisfy
$\mathrm{dist}(g(t), h(t)) \le C \kappa(\mathrm{dist}(x_0, g(t)))$ eventually for some
$C \ge 1$. -/
def KappaTracks (x₀ : X) (κ : SublinearFunction) (g h : ℕ → X) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ t ≥ N, dist (g t) (h t) ≤ C * κ (dist x₀ (g t))

theorem kappaTracks_def (x₀ : X) (κ : SublinearFunction) (g h : ℕ → X) : KappaTracks x₀ κ g h =
    (∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ t ≥ N, dist (g t) (h t) ≤ C * κ (dist x₀ (g t))) := by rfl

@[simp, grind =] theorem kappaTracks_iff {x₀ : X} {κ : SublinearFunction} {g h : ℕ → X} :
    KappaTracks x₀ κ g h ↔
      ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ t ≥ N, dist (g t) (h t) ≤ C * κ (dist x₀ (g t)) := Iff.rfl

/-- Radial $\kappa$-tracking is reflexive. -/
theorem KappaTracks.refl (x₀ : X) (κ : SublinearFunction) (g : ℕ → X) : KappaTracks x₀ κ g g :=
  ⟨1, le_rfl, 0, fun t _ ↦ by rw [dist_self, one_mul]; exact κ.nonneg dist_nonneg⟩

/-- Parametric $\kappa$-tracking: `g` and `h` satisfy
$\mathrm{dist}(g(t), h(t)) \le M \kappa(t)$ eventually for some $M > 0$. -/
def KappaTracksParam (κ : SublinearFunction) (g h : ℕ → X) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ t ≥ N, dist (g t) (h t) ≤ M * κ (t : ℝ)

theorem kappaTracksParam_def (κ : SublinearFunction) (g h : ℕ → X) : KappaTracksParam κ g h =
    (∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ t ≥ N, dist (g t) (h t) ≤ M * κ (t : ℝ)) := by rfl

@[simp, grind =] theorem kappaTracksParam_iff {κ : SublinearFunction} {g h : ℕ → X} :
    KappaTracksParam κ g h ↔
      ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ t ≥ N, dist (g t) (h t) ≤ M * κ (t : ℝ) := Iff.rfl

/-- Parametric $\kappa$-tracking is reflexive. -/
theorem KappaTracksParam.refl (κ : SublinearFunction) (g : ℕ → X) : KappaTracksParam κ g g :=
  ⟨1, zero_lt_one, 0, fun t _ ↦ by rw [dist_self, one_mul]; exact κ.nonneg (Nat.cast_nonneg t)⟩

/-- Parametric $\kappa$-tracking is symmetric. -/
theorem KappaTracksParam.symm {κ : SublinearFunction} {g h : ℕ → X}
    (hgh : KappaTracksParam κ g h) : KappaTracksParam κ h g :=
  let ⟨M, hM, N, hN⟩ := hgh; ⟨M, hM, N, fun t ht ↦ by rw [dist_comm]; exact hN t ht⟩

/-- Parametric $\kappa$-tracking is transitive. -/
theorem KappaTracksParam.trans {κ : SublinearFunction} {g₁ g₂ g₃ : ℕ → X}
    (h12 : KappaTracksParam κ g₁ g₂) (h23 : KappaTracksParam κ g₂ g₃) :
    KappaTracksParam κ g₁ g₃ := by
  obtain ⟨M₁, hM₁, N₁, hN₁⟩ := h12; obtain ⟨M₂, hM₂, N₂, hN₂⟩ := h23
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, max N₁ N₂, fun t ht ↦ ?_⟩
  calc dist (g₁ t) (g₃ t) ≤ dist (g₁ t) (g₂ t) + dist (g₂ t) (g₃ t) := dist_triangle _ _ _
    _ ≤ M₁ * κ t + M₂ * κ t := add_le_add (hN₁ t ((le_max_left N₁ N₂).trans ht))
        (hN₂ t ((le_max_right N₁ N₂).trans ht))
    _ = (M₁ + M₂) * κ t := (add_mul M₁ M₂ _).symm

end RayTrackingDefs

/-- Parametric $\kappa$-tracking is an equivalence relation on `ℕ → X`. -/
theorem equivalence_kappaTracksParam (X : Type*) [PseudoMetricSpace X] (κ : SublinearFunction) :
    Equivalence (KappaTracksParam (X := X) κ) where
  refl := KappaTracksParam.refl κ; symm := KappaTracksParam.symm; trans := KappaTracksParam.trans

section SublinearlyTracksDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Sublinear tracking: $\mathrm{dist}(g(t), h(t)) / t \to 0$ as $t \to \infty$. -/
def SublinearlyTracks (g h : ℕ → X) : Prop :=
  Tendsto (fun t : ℕ ↦ dist (g t) (h t) / (t : ℝ)) atTop (𝓝 0)

theorem sublinearlyTracks_def (g h : ℕ → X) :
    SublinearlyTracks g h = Tendsto (fun t : ℕ ↦ dist (g t) (h t) / (t : ℝ)) atTop (𝓝 0) := by rfl

@[simp, grind =] theorem sublinearlyTracks_iff {g h : ℕ → X} :
    SublinearlyTracks g h ↔ Tendsto (fun t : ℕ ↦ dist (g t) (h t) / (t : ℝ)) atTop (𝓝 0) := Iff.rfl

/-- Sublinear tracking is reflexive. -/
theorem SublinearlyTracks.refl (g : ℕ → X) : SublinearlyTracks g g := by
  simp [sublinearlyTracks_iff]

/-- Sublinear tracking is symmetric. -/
theorem SublinearlyTracks.symm {g h : ℕ → X} (hgh : SublinearlyTracks g h) :
    SublinearlyTracks h g := by simpa only [sublinearlyTracks_iff, dist_comm] using hgh

/-- Sublinear tracking is transitive. -/
theorem SublinearlyTracks.trans {g₁ g₂ g₃ : ℕ → X}
    (h12 : SublinearlyTracks g₁ g₂) (h23 : SublinearlyTracks g₂ g₃) : SublinearlyTracks g₁ g₃ := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h12.add h23) (Eventually.of_forall fun t ↦ div_nonneg dist_nonneg
      (Nat.cast_nonneg t)) (Eventually.of_forall fun t ↦ ?_)
  rw [← add_div]; exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (Nat.cast_nonneg t)

end SublinearlyTracksDefs

/-- Sublinear tracking is an equivalence relation on `ℕ → X`. -/
theorem equivalence_sublinearlyTracks (X : Type*) [PseudoMetricSpace X] :
    Equivalence (SublinearlyTracks (X := X)) where
  refl := SublinearlyTracks.refl; symm := SublinearlyTracks.symm; trans := SublinearlyTracks.trans

section RayTrackingTheorems

variable {X : Type*} [PseudoMetricSpace X]

/-- Parametric $\kappa$-tracking implies sublinear tracking. -/
theorem KappaTracksParam.sublinearlyTracks {κ : SublinearFunction} {g h : ℕ → X}
    (hgh : KappaTracksParam κ g h) : SublinearlyTracks g h := by
  obtain ⟨M, _, N, hN⟩ := hgh
  have hlim : Tendsto (fun t : ℕ ↦ M * (κ t / (t : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := M)).mul (κ.tendsto_div_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t ↦ div_nonneg dist_nonneg (Nat.cast_nonneg t)) ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with t ht
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one
    ((le_max_right N 1).trans ht))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hN t ((le_max_left N 1).trans ht)) htpos.le

private lemma dist_ray_le_linear (x₀ : X) {q Q : ℝ} {g : ℕ → X}
    (hg : IsIntegralQuasiGeodesicRay q Q g) {t : ℕ} (ht : 1 ≤ t) :
    dist x₀ (g t) ≤ (q + Q + dist x₀ (g 1) + 1) * (t : ℝ) := by
  have hle_dist : dist (g 1) (g t) ≤ q * ((t : ℝ) - 1) + Q := by
    have h' := hg.dist_le le_rfl ht
    rwa [Nat.cast_one, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr ht))] at h'
  have htri := dist_triangle x₀ (g 1) (g t)
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hq_nn : 0 ≤ q := hg.pos.le; have hQ_nn : 0 ≤ Q := hg.nonneg
  have hd0 : 0 ≤ dist x₀ (g 1) := dist_nonneg
  nlinarith [htri, hle_dist, ht_real, hq_nn, hQ_nn, hd0]

/-- Radial $\kappa$-tracking along an integral quasi-geodesic ray implies sublinear tracking. -/
theorem KappaTracks.sublinearlyTracks {x₀ : X} {κ : SublinearFunction} {q Q : ℝ} {g h : ℕ → X}
    (hg : IsIntegralQuasiGeodesicRay q Q g) (hgh : KappaTracks x₀ κ g h) :
    SublinearlyTracks g h := by
  obtain ⟨C, hC, N, hN⟩ := hgh
  let lam : ℝ := q + Q + dist x₀ (g 1) + 1
  have hdiv_zero : Tendsto (fun t : ℕ ↦ C * lam * (κ (dist x₀ (g t)) / dist x₀ (g t)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := C * lam)).mul
      (κ.tendsto_div_atTop.comp (hg.tendsto_dist_atTop x₀))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_zero
    (Eventually.of_forall fun t ↦ div_nonneg dist_nonneg (Nat.cast_nonneg t)) ?_
  filter_upwards [eventually_ge_atTop (max N 1),
    (hg.tendsto_dist_atTop x₀).eventually_gt_atTop 0] with t ht ht_dist
  have ht1 : 1 ≤ t := (le_max_right N 1).trans ht
  have hup := dist_ray_le_linear x₀ hg ht1
  have hle1 : dist (g t) (h t) ≤ C * κ (dist x₀ (g t)) := hN t ((le_max_left N 1).trans ht)
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht1)
  have hdiv : κ (dist x₀ (g t)) / (t : ℝ) ≤ lam * (κ (dist x₀ (g t)) / dist x₀ (g t)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ htpos ht_dist]
    nlinarith [hup, κ.nonneg (dist_nonneg (x := x₀) (y := g t))]
  calc dist (g t) (h t) / (t : ℝ) ≤ C * κ (dist x₀ (g t)) / (t : ℝ) :=
        div_le_div_of_nonneg_right hle1 htpos.le
    _ = C * (κ (dist x₀ (g t)) / (t : ℝ)) := mul_div_assoc _ _ _
    _ ≤ C * (lam * (κ (dist x₀ (g t)) / dist x₀ (g t))) :=
        mul_le_mul_of_nonneg_left hdiv (zero_le_one.trans hC)
    _ = C * lam * (κ (dist x₀ (g t)) / dist x₀ (g t)) := (mul_assoc _ _ _).symm

/-- **Concave equivalence of two ways to track**: for a concave increasing sublinear function
$\kappa$ and an integral quasi-geodesic ray $g$, radial $\kappa$-tracking
`Metric.KappaTracks x₀ κ g h` is equivalent to parametric $\kappa$-tracking
`Metric.KappaTracksParam κ g h`. -/
theorem kappaTracks_iff_kappaTracksParam_of_isConcaveIncreasing (x₀ : X)
    {κ : SublinearFunction} (hκ : κ.IsConcaveIncreasing) {q Q : ℝ} {g : ℕ → X}
    (hg : IsIntegralQuasiGeodesicRay q Q g) (h : ℕ → X) :
    KappaTracks x₀ κ g h ↔ KappaTracksParam κ g h := by
  constructor
  · -- Step 1: radial tracking → parametric tracking via linear upper bound on `dist x₀ (g t)`.
    rintro ⟨C, hC, N, hN⟩
    let lam : ℝ := q + Q + dist x₀ (g 1) + 1
    have hlam_ge1 : 1 ≤ lam := by
      linarith [hg.one_le, hg.nonneg, dist_nonneg (x := x₀) (y := g 1)]
    refine ⟨C * lam, mul_pos (zero_lt_one.trans_le hC) (zero_lt_one.trans_le hlam_ge1),
      max N 1, fun t ht ↦ ?_⟩
    have hup := dist_ray_le_linear x₀ hg ((le_max_right N 1).trans ht)
    have hκ_mono : κ (dist x₀ (g t)) ≤ κ (lam * (t : ℝ)) :=
      hκ.monotoneOn (mem_Ici.mpr dist_nonneg)
        (mem_Ici.mpr (mul_nonneg (zero_le_one.trans hlam_ge1) (Nat.cast_nonneg t))) hup
    calc dist (g t) (h t) ≤ C * κ (dist x₀ (g t)) := hN t ((le_max_left N 1).trans ht)
      _ ≤ C * (lam * κ (t : ℝ)) := mul_le_mul_of_nonneg_left
          (hκ_mono.trans (hκ.map_mul_le hlam_ge1 (Nat.cast_nonneg t))) (zero_le_one.trans hC)
      _ = (C * lam) * κ (t : ℝ) := (mul_assoc C lam _).symm
  · -- Step 2: parametric tracking → radial tracking via linear lower bound on `dist x₀ (g t)`.
    rintro ⟨M, hM, N, hN⟩
    let lam : ℝ := 2 * q; have hlam_ge1 : 1 ≤ lam := by linarith [hg.one_le]
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (1 + q * (Q + dist x₀ (g 1))) + 1)
    refine ⟨max 1 (M * lam), le_max_left _ _, max N (max N₁ 1), fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (le_max_right N₁ 1).trans ((le_max_right N (max N₁ 1)).trans ht)
    have htN₁ : (N₁ : ℝ) ≤ t := Nat.cast_le.mpr
      ((le_max_left N₁ 1).trans ((le_max_right N (max N₁ 1)).trans ht))
    have hlo_dist : q⁻¹ * ((t : ℝ) - 1) - Q ≤ dist (g 1) (g t) := by
      have h' := hg.le_dist le_rfl ht1
      rwa [Nat.cast_one, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr ht1))] at h'
    have htri := dist_triangle (g 1) x₀ (g t); rw [dist_comm (g 1) x₀] at htri
    have hq_pos : 0 < q := hg.pos
    have hbound_t : (t : ℝ) ≤ lam * dist x₀ (g t) := by
      have hgt : 2 * (1 + q * (Q + dist x₀ (g 1))) < (t : ℝ) := by linarith [hN₁, htN₁]
      have hmul_lo : (t : ℝ) - 1 - q * Q ≤ q * dist (g 1) (g t) := by
        have hmul := mul_le_mul_of_nonneg_left hlo_dist hq_pos.le
        rwa [mul_sub, ← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul] at hmul
      have hq_tri := mul_le_mul_of_nonneg_left htri hq_pos.le
      linarith [hgt, hmul_lo, hq_tri]
    have hκ_mono : κ (t : ℝ) ≤ κ (lam * dist x₀ (g t)) :=
      hκ.monotoneOn (mem_Ici.mpr (Nat.cast_nonneg t))
        (mem_Ici.mpr (mul_nonneg (zero_le_one.trans hlam_ge1) dist_nonneg)) hbound_t
    calc dist (g t) (h t) ≤ M * κ (t : ℝ) := hN t ((le_max_left N (max N₁ 1)).trans ht)
      _ ≤ M * (lam * κ (dist x₀ (g t))) := mul_le_mul_of_nonneg_left
          (hκ_mono.trans (hκ.map_mul_le hlam_ge1 dist_nonneg)) hM.le
      _ = (M * lam) * κ (dist x₀ (g t)) := (mul_assoc M lam _).symm
      _ ≤ max 1 (M * lam) * κ (dist x₀ (g t)) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 (M * lam)) (κ.nonneg dist_nonneg)

end RayTrackingTheorems

end RayTracking

/-! ### 4. Concrete witnesses on $\mathbb{R}$ -/

section RealWitnesses

private lemma dist_realSignedRatio_le_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    dist (CoarseSpace.realSignedRatio x) (CoarseSpace.realSignedRatio y) ≤
      dist x y / ((1 + x) * (1 + y)) := by
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  have hdiff : CoarseSpace.realSignedRatio x - CoarseSpace.realSignedRatio y =
      (x - y) / ((1 + x) * (1 + y)) := by
    rw [CoarseSpace.realSignedRatio_apply, CoarseSpace.realSignedRatio_apply,
      abs_of_nonneg hx, abs_of_nonneg hy, div_sub_div _ _ hx1.ne' hy1.ne']; ring
  rw [Real.dist_eq, Real.dist_eq, hdiff, abs_div, abs_of_pos (mul_pos hx1 hy1)]

/-- `CoarseSpace.realSignedRatioComplex` is geometrically slowly oscillating on `ℝ`. -/
theorem isGeometricallySlowlyOscillating_realSignedRatioComplex :
    IsGeometricallySlowlyOscillating CoarseSpace.realSignedRatioComplex := by
  -- Step 1: build a geometrically slowly oscillating step function `ψ` equal to `±1` far out.
  obtain ⟨φ₀, B, hB, _, hφ₁, hφ₀⟩ :=
    CoarseSpace.exists_higson_one_zero_of_isCoarselyClopen isCoarselyClopen_Ici_real
  let ψ : ℝ →ᵇ ℂ := (2 : ℂ) • (φ₀ : ℝ →ᵇ ℂ) - 1
  have hψ₁ : ∀ x ∈ Set.Ici (0 : ℝ) \ B, ψ x = 1 := fun x hx ↦ by
    change (2 : ℂ) * (φ₀ : ℝ →ᵇ ℂ) x - 1 = 1; rw [hφ₁ x hx]; norm_num
  have hψ₀ : ∀ x ∈ (Set.Ici (0 : ℝ))ᶜ \ B, ψ x = -1 := fun x hx ↦ by
    change (2 : ℂ) * (φ₀ : ℝ →ᵇ ℂ) x - 1 = -1; rw [hφ₀ x hx]; norm_num
  have hψ_gso : IsGeometricallySlowlyOscillating ψ :=
    isGeometricallySlowlyOscillating_of_eq_on_isCoarselyClopen isCoarselyClopen_Ici_real hB hψ₁ hψ₀
  -- Step 2: show the remainder `g = realSignedRatioComplex - ψ` vanishes at coarse infinity.
  let g : ℝ →ᵇ ℂ := CoarseSpace.realSignedRatioComplex - ψ
  have hg_van : @CoarseSpace.VanishesAtCoarseInfinity ℝ ℂ _
      (CoarseSpace.ofPseudoMetricSpace ℝ) _ g := by
    let _ := CoarseSpace.ofPseudoMetricSpace ℝ
    rw [CoarseSpace.vanishesAtCoarseInfinity_iff_forall_pos]; intro ε hε
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp CoarseSpace.tendsto_realSignedRatioComplex_atTop) ε hε)
    obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp
      ((Metric.tendsto_nhds.mp CoarseSpace.tendsto_realSignedRatioComplex_atBot) ε hε)
    obtain ⟨R₀, hBR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hB
    let T : ℝ := max (max R₁ (-R₂)) (max R₀ 0)
    refine ⟨Metric.closedBall (0 : ℝ) T,
      CoarseSpace.isBounded_ofPseudoMetricSpace_iff.mpr Metric.isBounded_closedBall,
      fun x hx ↦ ?_⟩
    have hTx : T < |x| := by
      by_contra! hle; exact hx (Metric.mem_closedBall.mpr (by simpa [Real.dist_eq] using hle))
    have hxB : x ∉ B := fun hx_mem ↦ by
      have hb := Metric.mem_closedBall.mp (hBR₀ hx_mem); rw [Real.dist_eq, sub_zero] at hb
      linarith [le_trans (le_max_left R₀ 0) (le_max_right (max R₁ (-R₂)) (max R₀ 0))]
    rcases lt_abs.mp hTx with hxpos | hxneg
    · have h0x : 0 ≤ x := by
        linarith [le_trans (le_max_right R₀ 0) (le_max_right (max R₁ (-R₂)) (max R₀ 0))]
      have h1 : ψ x = 1 := hψ₁ x ⟨h0x, hxB⟩
      have hR1x : R₁ ≤ x := by
        linarith [le_trans (le_max_left R₁ (-R₂)) (le_max_left (max R₁ (-R₂)) (max R₀ 0))]
      simpa [g, h1, dist_eq_norm] using hR₁ x hR1x
    · have hxlt0 : x < 0 := by
        linarith [le_trans (le_max_right R₀ 0) (le_max_right (max R₁ (-R₂)) (max R₀ 0))]
      have h1 : ψ x = -1 := hψ₀ x ⟨not_le.mpr hxlt0, hxB⟩
      have hR2x : x ≤ R₂ := by
        linarith [le_trans (le_max_right R₁ (-R₂)) (le_max_left (max R₁ (-R₂)) (max R₀ 0))]
      simpa [g, h1, dist_eq_norm, sub_neg_eq_add] using hR₂ x hR2x
  -- Step 3: decompose `realSignedRatioComplex = g + ψ`.
  have hg_gso : IsGeometricallySlowlyOscillating g :=
    vanishesAtCoarseInfinity_isGeometricallySlowlyOscillating hg_van
  rw [show CoarseSpace.realSignedRatioComplex = g + ψ from (sub_add_cancel _ _).symm]
  exact hg_gso.add hψ_gso

/-- `CoarseSpace.realSignedRatio` has vanishing cone variation on `ℝ`. -/
theorem hasVanishingConeVariation_realSignedRatio :
    HasVanishingConeVariation (CoarseSpace.realSignedRatio : ℝ → ℝ) := by
  have hC : HasVanishingConeVariation (CoarseSpace.realSignedRatioComplex : ℝ → ℂ) :=
    (isGeometricallySlowlyOscillating_iff.mp
      isGeometricallySlowlyOscillating_realSignedRatioComplex).2
  have hre : LipschitzWith 1 Complex.re := LipschitzWith.mk_one fun z w ↦ by
    simpa only [Real.dist_eq, Complex.dist_eq, ← Complex.sub_re] using
      Complex.abs_re_le_norm (z - w)
  have hcomp : Complex.re ∘ (CoarseSpace.realSignedRatioComplex : ℝ → ℂ) =
      (CoarseSpace.realSignedRatio : ℝ → ℝ) := by
    ext x
    simp only [Function.comp_apply, CoarseSpace.realSignedRatioComplex_apply, Complex.ofReal_re]
  rw [← hcomp]; exact hC.lipschitzWith_comp hre

/-- `CoarseSpace.realSignedRatio` has sublinear variation relative to `0 : ℝ`. -/
theorem hasSublinearVariation_realSignedRatio :
    HasSublinearVariation (0 : ℝ) (CoarseSpace.realSignedRatio : ℝ → ℝ) := by
  intro κ ε hε; let δ : ℝ := min (1 / 2) ε; have hδpos : 0 < δ := lt_min (by norm_num) hε
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp κ.tendsto_div_atTop) δ hδpos)
  let T : ℝ := max R₀ 1; have hT_ge1 : 1 ≤ T := le_max_right R₀ 1
  refine ⟨Metric.closedBall (0 : ℝ) T, Metric.isBounded_closedBall, fun x hx y _ hxy ↦ ?_⟩
  have hTx : T < |x| := by
    by_contra! hle; exact hx (Metric.mem_closedBall.mpr (by simpa [Real.dist_eq] using hle))
  -- Step 1: establish the variation bound on `(T, ∞)` using `κ(u) / u < δ ≤ 1/2`.
  have hpos_bound : ∀ u v : ℝ, T < u → dist u v ≤ κ (dist u 0) →
      dist (CoarseSpace.realSignedRatio u) (CoarseSpace.realSignedRatio v) ≤ ε := by
    intro u v hu huv
    have hu0 : 0 < u := lt_of_le_of_lt (zero_le_one.trans hT_ge1) hu
    have huR₀ : R₀ ≤ u := (le_max_left R₀ 1).trans hu.le
    have hκ_div : κ u / u < δ := by
      have h' := hR₀ u huR₀
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (κ.nonneg hu0.le) hu0.le)] at h'
    have hκ_half : κ u ≤ u / 2 := by
      have h1 : κ u / u ≤ 1 / 2 := (hκ_div.le).trans (min_le_left _ _)
      linarith [(div_le_iff₀ hu0).mp h1]
    have huv_abs : |u - v| ≤ κ u := by simpa [Real.dist_eq, abs_of_nonneg hu0.le] using huv
    have hv0 : 0 ≤ v := by linarith [le_abs_self (u - v)]
    have hden : u ≤ (1 + u) * (1 + v) := by nlinarith
    calc dist (CoarseSpace.realSignedRatio u) (CoarseSpace.realSignedRatio v)
        ≤ dist u v / ((1 + u) * (1 + v)) := dist_realSignedRatio_le_of_nonneg hu0.le hv0
      _ ≤ κ u / ((1 + u) * (1 + v)) := by
          rw [Real.dist_eq]; exact div_le_div_of_nonneg_right huv_abs (by positivity)
      _ ≤ κ u / u := div_le_div_of_nonneg_left (κ.nonneg hu0.le) hu0 hden
      _ ≤ ε := (hκ_div.le).trans (min_le_right _ _)
  -- Step 2: deduce the negative-tail bound from oddness of `realSignedRatio`.
  rcases lt_abs.mp hTx with hxpos | hxneg
  · exact hpos_bound x y hxpos hxy
  · rw [← dist_neg_neg, ← CoarseSpace.realSignedRatio_neg, ← CoarseSpace.realSignedRatio_neg]
    refine hpos_bound (-x) (-y) hxneg ?_
    simpa [Real.dist_eq, abs_neg, show -x - -y = -(x - y) by ring] using hxy

/-- `CoarseSpace.realSignedRatioComplex` is sublinearly slowly oscillating relative to
`0 : ℝ`. -/
theorem isSublinearlySlowlyOscillating_realSignedRatioComplex :
    IsSublinearlySlowlyOscillating (0 : ℝ) CoarseSpace.realSignedRatioComplex := by
  rw [isSublinearlySlowlyOscillating_iff_forall_isKappaSlowlyOscillating]; intro κ
  change HasKappaVariation (0 : ℝ) κ (Complex.ofReal ∘ (CoarseSpace.realSignedRatio : ℝ → ℝ))
  exact (hasSublinearVariation_realSignedRatio.hasKappaVariation κ).lipschitzWith_comp
    Complex.isometry_ofReal.lipschitzWith

/-- Witness: `CoarseSpace.realSignedRatioComplex ∈ sublinearQGStarSubalgebra (0 : ℝ)`. -/
theorem realSignedRatioComplex_mem_sublinearQGStarSubalgebra :
    CoarseSpace.realSignedRatioComplex ∈ sublinearQGStarSubalgebra (0 : ℝ) :=
  ⟨isGeometricallySlowlyOscillating_realSignedRatioComplex,
    isSublinearlySlowlyOscillating_realSignedRatioComplex⟩

/-- Negative witness: `CoarseSpace.boundedSin` is not $\kappa$-slowly oscillating for any
sublinear $\kappa$. -/
theorem not_isKappaSlowlyOscillating_boundedSin (κ : SublinearFunction) :
    ¬ IsKappaSlowlyOscillating (0 : ℝ) κ CoarseSpace.boundedSin :=
  fun h ↦ CoarseSpace.not_isHigsonFunction_sin h.isHigsonFunction

/-- Negative witness: `CoarseSpace.boundedSin` is not sublinearly slowly oscillating. -/
theorem not_isSublinearlySlowlyOscillating_boundedSin :
    ¬ IsSublinearlySlowlyOscillating (0 : ℝ) CoarseSpace.boundedSin :=
  fun h ↦ CoarseSpace.not_isHigsonFunction_sin h.isHigsonFunction

end RealWitnesses

end Metric
