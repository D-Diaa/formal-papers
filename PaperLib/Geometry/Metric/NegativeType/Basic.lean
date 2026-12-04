module

public import PaperLib.AlgebraicTopology.PersistentHomology.MagnitudeHomology.SmallScaleLimit
public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Metrics of $p$-Negative Type

This module develops standard Lean axioms foundational infrastructure for pseudo-metric spaces of
$p$-negative
type and strict $p$-negative type in the `Metric` namespace:

1. **Core predicates**: `Metric.IsPNegativeType` (nonnegativity $0 \le p$ together with conditional
   negative definiteness `TauCeti.IsConditionallyNegDef` of $(x, y) \mapsto \mathrm{dist}(x, y)^p$)
   and `Metric.IsStrictPNegativeType` (equality on a finite subset with zero-sum weights holds
   only when all weights vanish), with full unfolding and projection APIs.
2. **Equivalent characterizations and matrix forms**: equivalence with zero-sum nonpositivity on
   `Finset X`, indexed families `Fin k → X` (and fiber-sum strictness), `Fintype` carriers,
   strict negativity on nonzero zero-sum weightings, quadratic forms of
   `MagnitudeHomology.distanceMatrix X` at $p = 1$, and metric separation ($\mathrm{dist}(x, y)
   \neq 0$ for $x \neq y$) under strict $p$-negative type when $p > 0$ (while the compact
   signed-measure integral equivalence lives in
   `PaperLib.Geometry.Metric.NegativeType.MConstant`).
3. **Permanence and $\ell^1$ spaces**: stability under isometries, isometric equivalences, and
   subtypes, $p$-negative type of real inner-product spaces for $0 < p \le 2$ (and $0 \le p \le 2$)
   via `TauCeti.isConditionallyNegDef_norm_sub_rpow`, and Wells--Williams $1$-negative type on
   finite $\ell^1$ products `PiLp 1`.
4. **General finite strictness and separating witnesses**: every metric space with $|X| \le 2$
   has strict $p$-negative type for all $p > 0$ (`Metric.isStrictPNegativeType_of_card_le_two`),
   every metric space with $|X| \le 3$ has strict $1$-negative type
   (`Metric.isStrictPNegativeType_one_of_card_le_three`), together with the separating witnesses
   $\{0, 1\} \subseteq \mathbb{R}$, $\{0, 1, 2\} \subseteq \mathbb{R}$ ($1$-negative vs.\
   non-strict $2$-negative type), the four-point Hamming square $\{0, 1\}^2 \subseteq
   \ell^1(\mathrm{Fin}\, 2)$, and the four-point star graph $K_{1,3} \subseteq
   \ell^1(\mathrm{Fin}\, 3)$.

## Main declarations

* `Metric.IsPNegativeType`, `Metric.IsStrictPNegativeType`, `Metric.isPNegativeType_def`,
  `Metric.isStrictPNegativeType_def`, `Metric.isPNegativeType_iff`,
  `Metric.isStrictPNegativeType_iff`, `Metric.IsPNegativeType.nonneg`,
  `Metric.IsPNegativeType.isConditionallyNegDef`, `Metric.IsStrictPNegativeType.isPNegativeType`.
* `Metric.isPNegativeType_zero`, `Metric.isPNegativeType_one_iff`,
  `Metric.isPNegativeType_iff_finset`, `Metric.isPNegativeType_iff_indexed`,
  `Metric.isPNegativeType_iff_fintype`, `Metric.IsPNegativeType.finset_sum_nonpos`,
  `Metric.IsPNegativeType.sum_nonpos`, `Metric.isStrictPNegativeType_iff_inj`,
  `Metric.isStrictPNegativeType_iff_fiber_sum_eq_zero`,
  `Metric.isStrictPNegativeType_iff_fintype`, `Metric.isStrictPNegativeType_iff_lt`,
  `Metric.isStrictPNegativeType_iff_fintype_lt`,
  `Metric.isPNegativeType_one_iff_dotProduct_mulVec_nonpos`,
  `Metric.isStrictPNegativeType_one_iff_dotProduct_mulVec`,
  `Metric.IsStrictPNegativeType.dist_ne_zero_of_ne`.
* `Isometry.isPNegativeType`, `Isometry.isStrictPNegativeType_of_injective`,
  `Isometry.isStrictPNegativeType`, `IsometryEquiv.isPNegativeType_iff`,
  `IsometryEquiv.isStrictPNegativeType_iff`, `Metric.isPNegativeType_subtype`,
  `Metric.isStrictPNegativeType_subtype`, `Metric.isPNegativeType_of_innerProductSpace`,
  `Metric.isPNegativeType_of_innerProductSpace_nonneg`, `Metric.isPNegativeType_real_one`,
  `Metric.IsPNegativeType.piLp_one`, `Metric.isPNegativeType_piLp_one`.
* `Metric.isStrictPNegativeType_of_card_le_two`,
  `Metric.isStrictPNegativeType_one_of_card_le_three`, `Metric.isStrictPNegativeType_twoPoint`,
  `Metric.isStrictPNegativeType_twoPoint_one`, `Metric.isPNegativeType_collinearThree_one`,
  `Metric.isStrictPNegativeType_collinearThree_one`, `Metric.isPNegativeType_collinearThree_two`,
  `Metric.not_isStrictPNegativeType_collinearThree_two`, `Metric.hammingSquareSet`,
  `Metric.isPNegativeType_hammingSquare_one`,
  `Metric.not_isStrictPNegativeType_hammingSquare_one`, `Metric.starFourSet`,
  `Metric.isPNegativeType_starFour_one`, `Metric.not_isPNegativeType_starFour_two`.
-/

public section

open Matrix PaperLib

namespace Metric

/-! ### Core Definitions and Basic API -/

section Definitions

/-- A pseudo-metric space $X$ has **$p$-negative type** if $p \ge 0$ and the kernel
$(x, y) \mapsto \mathrm{dist}(x, y)^p$ is conditionally negative definite. -/
def IsPNegativeType (X : Type*) [PseudoMetricSpace X] (p : ℝ) : Prop :=
  0 ≤ p ∧ TauCeti.IsConditionallyNegDef (fun x y : X ↦ dist x y ^ p)

/-- A pseudo-metric space $X$ has **strict $p$-negative type** if it has $p$-negative type and
every zero-sum weight vector supported on a finite subset $s \subseteq X$ with vanishing
quadratic form $\sum_{x, y \in s} \xi(x) \xi(y) \mathrm{dist}(x, y)^p = 0$ vanishes on $s$. -/
def IsStrictPNegativeType (X : Type*) [PseudoMetricSpace X] (p : ℝ) : Prop :=
  IsPNegativeType X p ∧ ∀ (s : Finset X) (ξ : X → ℝ), ∑ x ∈ s, ξ x = 0 →
    ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * dist x y ^ p = 0 → ∀ x ∈ s, ξ x = 0

/-- Definitional unfolding of `Metric.IsPNegativeType`. -/
theorem isPNegativeType_def (X : Type*) [PseudoMetricSpace X] (p : ℝ) :
    IsPNegativeType X p =
      (0 ≤ p ∧ TauCeti.IsConditionallyNegDef (fun x y : X ↦ dist x y ^ p)) := by rfl

/-- Definitional unfolding of `Metric.IsStrictPNegativeType`. -/
theorem isStrictPNegativeType_def (X : Type*) [PseudoMetricSpace X] (p : ℝ) :
    IsStrictPNegativeType X p =
      (IsPNegativeType X p ∧ ∀ (s : Finset X) (ξ : X → ℝ), ∑ x ∈ s, ξ x = 0 →
        ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * dist x y ^ p = 0 → ∀ x ∈ s, ξ x = 0) := by rfl

/-- Characterization of `Metric.IsPNegativeType`. -/
@[simp, grind =]
theorem isPNegativeType_iff {X : Type*} [PseudoMetricSpace X] {p : ℝ} :
    IsPNegativeType X p ↔
      0 ≤ p ∧ TauCeti.IsConditionallyNegDef (fun x y : X ↦ dist x y ^ p) := by rfl

/-- Characterization of `Metric.IsStrictPNegativeType`. -/
@[simp, grind =]
theorem isStrictPNegativeType_iff {X : Type*} [PseudoMetricSpace X] {p : ℝ} :
    IsStrictPNegativeType X p ↔
      IsPNegativeType X p ∧ ∀ (s : Finset X) (ξ : X → ℝ), ∑ x ∈ s, ξ x = 0 →
        ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * dist x y ^ p = 0 → ∀ x ∈ s, ξ x = 0 := by rfl

/-- Every space of $p$-negative type satisfies $0 \le p$. -/
theorem IsPNegativeType.nonneg {X : Type*} [PseudoMetricSpace X] {p : ℝ}
    (h : IsPNegativeType X p) : 0 ≤ p :=
  (isPNegativeType_iff.mp h).1

/-- The $p$-th power distance kernel of a space of $p$-negative type is conditionally negative
definite. -/
theorem IsPNegativeType.isConditionallyNegDef {X : Type*} [PseudoMetricSpace X] {p : ℝ}
    (h : IsPNegativeType X p) :
    TauCeti.IsConditionallyNegDef (fun x y : X ↦ dist x y ^ p) :=
  (isPNegativeType_iff.mp h).2

/-- Every space of strict $p$-negative type has $p$-negative type. -/
theorem IsStrictPNegativeType.isPNegativeType {X : Type*} [PseudoMetricSpace X] {p : ℝ}
    (h : IsStrictPNegativeType X p) : IsPNegativeType X p :=
  (isStrictPNegativeType_iff.mp h).1

/-- Every space of strict $p$-negative type satisfies $0 \le p$. -/
theorem IsStrictPNegativeType.nonneg {X : Type*} [PseudoMetricSpace X] {p : ℝ}
    (h : IsStrictPNegativeType X p) : 0 ≤ p :=
  h.isPNegativeType.nonneg

/-- The $p$-th power distance kernel of a space of strict $p$-negative type is conditionally
negative definite. -/
theorem IsStrictPNegativeType.isConditionallyNegDef {X : Type*} [PseudoMetricSpace X] {p : ℝ}
    (h : IsStrictPNegativeType X p) :
    TauCeti.IsConditionallyNegDef (fun x y : X ↦ dist x y ^ p) :=
  h.isPNegativeType.isConditionallyNegDef

end Definitions

/-! ### Equivalent Characterizations and Matrix Forms -/

section Characterizations

/-- Every pseudo-metric space has $0$-negative type, since $\mathrm{dist}(x, y)^0 = 1$ makes every
zero-sum quadratic form vanish. -/
theorem isPNegativeType_zero (X : Type*) [PseudoMetricSpace X] : IsPNegativeType X 0 := by
  refine isPNegativeType_iff.mpr
    ⟨le_rfl, TauCeti.isConditionallyNegDef_iff.mpr
      ⟨fun x y ↦ by rw [dist_comm], fun n x c hc ↦ ?_⟩⟩
  have hfac : (∑ i : Fin n, ∑ j : Fin n, c i * c j * dist (x i) (x j) ^ (0 : ℝ)) =
      (∑ i : Fin n, c i) * (∑ j : Fin n, c j) := by
    simp_rw [Real.rpow_zero, mul_one, Finset.sum_mul, Finset.mul_sum]
  rw [hfac, hc, zero_mul]

/-- A pseudo-metric space has $1$-negative type if and only if its distance kernel `dist` is
conditionally negative definite. -/
theorem isPNegativeType_one_iff {X : Type*} [PseudoMetricSpace X] :
    IsPNegativeType X 1 ↔ TauCeti.IsConditionallyNegDef (dist : X → X → ℝ) := by
  rw [isPNegativeType_iff]
  have hker : (fun x y : X ↦ dist x y ^ (1 : ℝ)) = dist := by
    ext x y
    exact Real.rpow_one _
  rw [hker]
  exact and_iff_right zero_le_one

/-- Zero-sum quadratic form nonpositivity on any finite index type `[Fintype ι]` for a space of
$p$-negative type. -/
theorem IsPNegativeType.sum_nonpos {X ι : Type*} [PseudoMetricSpace X] [Fintype ι] {p : ℝ}
    (h : IsPNegativeType X p) (x : ι → X) {ξ : ι → ℝ} (hξ : ∑ i, ξ i = 0) :
    ∑ i, ∑ j, ξ i * ξ j * dist (x i) (x j) ^ p ≤ 0 :=
  h.isConditionallyNegDef.sum_nonpos x hξ

/-- Zero-sum quadratic form nonpositivity on any finite subset `s : Finset X` for a space of
$p$-negative type. -/
theorem IsPNegativeType.finset_sum_nonpos {X : Type*} [PseudoMetricSpace X] {p : ℝ}
    (h : IsPNegativeType X p) (s : Finset X) {ξ : X → ℝ} (hξ : ∑ x ∈ s, ξ x = 0) :
    ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * dist x y ^ p ≤ 0 := by
  have hcoe_sum : ∑ x : s, ξ x.1 = 0 := by
    simpa only [Finset.sum_coe_sort] using hξ
  have hinner (x : X) : (∑ j : s, ξ x * ξ j.1 * dist x j.1 ^ p) =
      ∑ y ∈ s, ξ x * ξ y * dist x y ^ p :=
    Finset.sum_coe_sort s (fun y ↦ ξ x * ξ y * dist x y ^ p)
  have hnonpos := h.sum_nonpos (fun x : s ↦ x.1) hcoe_sum
  simp_rw [hinner] at hnonpos
  rwa [Finset.sum_coe_sort s (fun x ↦ ∑ y ∈ s, ξ x * ξ y * dist x y ^ p)] at hnonpos

private lemma fiber_sum_quad_eq {X : Type*} [PseudoMetricSpace X] [DecidableEq X] {p : ℝ}
    {k : ℕ} (y : Fin k → X) (η : Fin k → ℝ) :
    (∑ r : Fin k, ∑ s : Fin k, η r * η s * dist (y r) (y s) ^ p) =
      ∑ u ∈ Finset.univ.image y, ∑ v ∈ Finset.univ.image y,
        (∑ r ∈ Finset.univ with y r = u, η r) *
          (∑ s ∈ Finset.univ with y s = v, η s) * dist u v ^ p := by
  let t : Finset X := Finset.univ.image y
  let ξ : X → ℝ := fun z ↦ ∑ r ∈ Finset.univ with y r = z, η r
  have hmaps : ∀ r ∈ (Finset.univ : Finset (Fin k)), y r ∈ t := fun r _ ↦
    Finset.mem_image_of_mem y (Finset.mem_univ r)
  have hexpand : (∑ u ∈ t, ∑ v ∈ t, ξ u * ξ v * dist u v ^ p) =
      ∑ u ∈ t, ∑ v ∈ t, ∑ r ∈ Finset.univ with y r = u,
        ∑ s ∈ Finset.univ with y s = v, η r * η s * dist (y r) (y s) ^ p := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [ξ]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [(Finset.mem_filter.mp hr).2, (Finset.mem_filter.mp hs).2]
  have hswap : (∑ u ∈ t, ∑ v ∈ t, ∑ r ∈ Finset.univ with y r = u,
        ∑ s ∈ Finset.univ with y s = v, η r * η s * dist (y r) (y s) ^ p) =
      ∑ u ∈ t, ∑ r ∈ Finset.univ with y r = u, ∑ v ∈ t,
        ∑ s ∈ Finset.univ with y s = v, η r * η s * dist (y r) (y s) ^ p :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hinner : (∑ u ∈ t, ∑ r ∈ Finset.univ with y r = u, ∑ v ∈ t,
        ∑ s ∈ Finset.univ with y s = v, η r * η s * dist (y r) (y s) ^ p) =
      ∑ u ∈ t, ∑ r ∈ Finset.univ with y r = u,
        ∑ s : Fin k, η r * η s * dist (y r) (y s) ^ p :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_fiberwise_of_maps_to hmaps _
  symm
  rw [hexpand, hswap, hinner, Finset.sum_fiberwise_of_maps_to hmaps]

/-- Characterization of $p$-negative type via zero-sum quadratic forms on finite subsets
`s : Finset X`. -/
theorem isPNegativeType_iff_finset {X : Type*} [PseudoMetricSpace X] {p : ℝ} :
    IsPNegativeType X p ↔ 0 ≤ p ∧ ∀ (s : Finset X) (ξ : X → ℝ),
      ∑ x ∈ s, ξ x = 0 → ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * dist x y ^ p ≤ 0 := by
  refine ⟨fun h ↦ ⟨h.nonneg, fun s ξ hξ ↦ h.finset_sum_nonpos s hξ⟩, ?_⟩
  rintro ⟨hp, hfin⟩
  rcases hp.eq_or_lt with rfl | hp_pos
  · exact isPNegativeType_zero X
  · refine isPNegativeType_iff.mpr ⟨hp_pos.le, TauCeti.isConditionallyNegDef_iff.mpr
      ⟨fun x y ↦ by rw [dist_comm], fun n x c hc ↦ ?_⟩⟩
    classical
    let s : Finset X := Finset.univ.image x
    let ξ : X → ℝ := fun z ↦ ∑ i ∈ Finset.univ with x i = z, c i
    have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i ∈ s := fun i _ ↦
      Finset.mem_image_of_mem x (Finset.mem_univ i)
    have hξ : ∑ z ∈ s, ξ z = 0 := by
      dsimp only [ξ]
      rw [Finset.sum_fiberwise_of_maps_to hmaps, hc]
    rw [fiber_sum_quad_eq x c]
    exact hfin s ξ hξ

/-- Indexed-family characterization of $p$-negative type for arbitrary (not necessarily distinct)
finite families `y : Fin k → X`. -/
theorem isPNegativeType_iff_indexed {X : Type*} [PseudoMetricSpace X] {p : ℝ} :
    IsPNegativeType X p ↔ 0 ≤ p ∧ ∀ (k : ℕ) (y : Fin k → X) (η : Fin k → ℝ),
      ∑ r, η r = 0 → ∑ r, ∑ s, η r * η s * dist (y r) (y s) ^ p ≤ 0 := by
  rw [isPNegativeType_iff, TauCeti.isConditionallyNegDef_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun x y ↦ by rw [dist_comm], h⟩⟩

private lemma fintype_double_sum_ite_mem {X : Type*} [Fintype X] [DecidableEq X]
    (s : Finset X) (ξ : X → ℝ) (f : X → X → ℝ) :
    (∑ x : X, ∑ y : X, (if x ∈ s then ξ x else 0) * (if y ∈ s then ξ y else 0) * f x y) =
      ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * f x y := by
  have hinner (x : X) :
      (∑ y : X, (if x ∈ s then ξ x else 0) * (if y ∈ s then ξ y else 0) * f x y) =
        ∑ y ∈ s, (if x ∈ s then ξ x else 0) * ξ y * f x y := by
    have h1 : (∑ y : X, (if x ∈ s then ξ x else 0) * (if y ∈ s then ξ y else 0) * f x y) =
        ∑ y : X, if y ∈ s then (if x ∈ s then ξ x else 0) * ξ y * f x y else 0 :=
      Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ s <;> simp [hy]
    rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [hinner]
  have houter : (∑ x : X, ∑ y ∈ s, (if x ∈ s then ξ x else 0) * ξ y * f x y) =
      ∑ x : X, if x ∈ s then ∑ y ∈ s, ξ x * ξ y * f x y else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx]
  rw [houter, Finset.sum_ite_mem, Finset.univ_inter]

/-- Characterization of $p$-negative type on a finite pseudo-metric space `[Fintype X]`. -/
theorem isPNegativeType_iff_fintype {X : Type*} [PseudoMetricSpace X] [Fintype X] {p : ℝ} :
    IsPNegativeType X p ↔ 0 ≤ p ∧ ∀ ξ : X → ℝ, ∑ x : X, ξ x = 0 →
      ∑ x : X, ∑ y : X, ξ x * ξ y * dist x y ^ p ≤ 0 := by
  rw [isPNegativeType_iff_finset]
  refine and_congr_right fun _ ↦ ⟨fun h ξ hξ ↦ h Finset.univ ξ hξ, fun h s ξ hξ ↦ ?_⟩
  classical
  let η : X → ℝ := fun x ↦ if x ∈ s then ξ x else 0
  have hη : ∑ x : X, η x = 0 := by
    simpa only [η, Finset.sum_ite_mem, Finset.univ_inter] using hξ
  have hsum : (∑ x : X, ∑ y : X, η x * η y * dist x y ^ p) =
      ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * dist x y ^ p :=
    fintype_double_sum_ite_mem s ξ (fun x y ↦ dist x y ^ p)
  rw [← hsum]
  exact h η hη

/-- Vanishing of a zero-sum weight vector supported on `s : Finset X` when its quadratic form
vanishes under strict $p$-negative type. -/
theorem IsStrictPNegativeType.eq_zero_of_finset_sum_eq_zero {X : Type*} [PseudoMetricSpace X]
    {p : ℝ} (h : IsStrictPNegativeType X p) (s : Finset X) {ξ : X → ℝ}
    (hξ : ∑ x ∈ s, ξ x = 0) (hsum : ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * dist x y ^ p = 0) :
    ∀ x ∈ s, ξ x = 0 :=
  (isStrictPNegativeType_iff.mp h).2 s ξ hξ hsum

/-- Vanishing of a zero-sum weight vector on a finite space `[Fintype X]` when its quadratic form
vanishes under strict $p$-negative type. -/
theorem IsStrictPNegativeType.eq_zero_of_sum_eq_zero {X : Type*} [PseudoMetricSpace X] [Fintype X]
    {p : ℝ} (h : IsStrictPNegativeType X p) {ξ : X → ℝ} (hξ : ∑ x : X, ξ x = 0)
    (hsum : ∑ x : X, ∑ y : X, ξ x * ξ y * dist x y ^ p = 0) : ξ = 0 :=
  funext fun x ↦ h.eq_zero_of_finset_sum_eq_zero Finset.univ hξ hsum x (Finset.mem_univ x)

/-- Characterization of strict $p$-negative type via injective finite tuples `x : Fin m → X`. -/
theorem isStrictPNegativeType_iff_inj {X : Type*} [PseudoMetricSpace X] {p : ℝ} :
    IsStrictPNegativeType X p ↔ IsPNegativeType X p ∧ ∀ (m : ℕ) (x : Fin m → X) (ξ : Fin m → ℝ),
      Function.Injective x → ∑ i, ξ i = 0 →
      ∑ i, ∑ j, ξ i * ξ j * dist (x i) (x j) ^ p = 0 → ∀ i, ξ i = 0 := by
  rw [isStrictPNegativeType_iff]
  refine and_congr_right fun _ ↦ ⟨fun h m x ξ hx hξ hsum i ↦ ?_, fun h s ξ hξ hsum z hz ↦ ?_⟩
  · classical
    let s : Finset X := Finset.univ.image x
    let η : X → ℝ := fun z ↦ ∑ j ∈ Finset.univ with x j = z, ξ j
    have hη_apply (j : Fin m) : η (x j) = ξ j := by
      have hfilt : (Finset.univ.filter fun k : Fin m ↦ x k = x j) = {j} := by
        ext k
        simp [hx.eq_iff]
      simp [η, hfilt]
    have hη_sum : ∑ z ∈ s, η z = 0 := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hx hab)]
      simpa only [hη_apply] using hξ
    have hη_quad : ∑ u ∈ s, ∑ v ∈ s, η u * η v * dist u v ^ p = 0 := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hx hab)]
      have hinner (j : Fin m) : (∑ v ∈ s, η (x j) * η v * dist (x j) v ^ p) =
          ∑ k : Fin m, ξ j * ξ k * dist (x j) (x k) ^ p := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ hx hab)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hη_apply j, hη_apply k]
      simp_rw [hinner]
      exact hsum
    have hzero := h s η hη_sum hη_quad (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))
    rwa [hη_apply] at hzero
  · classical
    let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
    let x : Fin (Fintype.card s) → X := fun i ↦ (e i).1
    have hx : Function.Injective x := Subtype.val_injective.comp e.injective
    have hc : ∑ i : Fin (Fintype.card s), ξ (x i) = 0 := by
      rw [Fintype.sum_equiv e (fun i ↦ ξ (x i)) (fun y : s ↦ ξ y.1) (fun _ ↦ rfl),
        Finset.sum_coe_sort]
      exact hξ
    have hquad : ∑ i, ∑ j, ξ (x i) * ξ (x j) * dist (x i) (x j) ^ p = 0 := by
      rw [Fintype.sum_equiv e _ (fun u : s ↦ ∑ j, ξ u.1 * ξ (x j) * dist u.1 (x j) ^ p)
        (fun _ ↦ rfl)]
      have hinner (u : s) : (∑ j, ξ u.1 * ξ (x j) * dist u.1 (x j) ^ p) =
          ∑ v : s, ξ u.1 * ξ v.1 * dist u.1 v.1 ^ p :=
        Fintype.sum_equiv e _ (fun v : s ↦ ξ u.1 * ξ v.1 * dist u.1 v.1 ^ p) (fun _ ↦ rfl)
      have hcoe (u : X) : (∑ v : s, ξ u * ξ v.1 * dist u v.1 ^ p) =
          ∑ v ∈ s, ξ u * ξ v * dist u v ^ p :=
        Finset.sum_coe_sort s (fun v ↦ ξ u * ξ v * dist u v ^ p)
      simp_rw [hinner, hcoe]
      rw [Finset.sum_coe_sort s (fun u ↦ ∑ v ∈ s, ξ u * ξ v * dist u v ^ p)]
      exact hsum
    have hzero := h (Fintype.card s) x (fun i ↦ ξ (x i)) hx hc hquad (e.symm ⟨z, hz⟩)
    change ξ (e (e.symm ⟨z, hz⟩)).1 = 0 at hzero
    rwa [Equiv.apply_symm_apply] at hzero

/-- Characterization of strict $p$-negative type via arbitrary (not necessarily injective) finite
indexed families `y : Fin k → X`: equality forces every fiber sum $\sum_{r : y_r = x} \eta_r$
to vanish. -/
theorem isStrictPNegativeType_iff_fiber_sum_eq_zero {X : Type*} [PseudoMetricSpace X]
    [DecidableEq X] {p : ℝ} :
    IsStrictPNegativeType X p ↔ IsPNegativeType X p ∧ ∀ (k : ℕ) (y : Fin k → X) (η : Fin k → ℝ),
      ∑ r, η r = 0 → ∑ r, ∑ s, η r * η s * dist (y r) (y s) ^ p = 0 →
        ∀ x : X, ∑ r ∈ Finset.univ with y r = x, η r = 0 := by
  refine ⟨fun h ↦ ⟨h.isPNegativeType, fun k y η hη hsum x ↦ ?_⟩, fun ⟨hP, hfib⟩ ↦ ?_⟩
  · let t : Finset X := Finset.univ.image y
    let ξ : X → ℝ := fun z ↦ ∑ r ∈ Finset.univ with y r = z, η r
    have hmaps : ∀ r ∈ (Finset.univ : Finset (Fin k)), y r ∈ t := fun r _ ↦
      Finset.mem_image_of_mem y (Finset.mem_univ r)
    by_cases hx : x ∈ t
    · have hξ : ∑ z ∈ t, ξ z = 0 := by
        dsimp only [ξ]
        rw [Finset.sum_fiberwise_of_maps_to hmaps, hη]
      have hquad : ∑ u ∈ t, ∑ v ∈ t, ξ u * ξ v * dist u v ^ p = 0 := by
        rw [← fiber_sum_quad_eq y η]
        exact hsum
      exact h.eq_zero_of_finset_sum_eq_zero t hξ hquad x hx
    · have hfilt : (Finset.univ.filter fun r : Fin k ↦ y r = x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _ hyr
        exact hx (hyr ▸ Finset.mem_image_of_mem y (Finset.mem_univ r))
      rw [hfilt, Finset.sum_empty]
  · refine isStrictPNegativeType_iff_inj.mpr ⟨hP, fun m x ξ hx hξ hsum i ↦ ?_⟩
    have hzero := hfib m x ξ hξ hsum (x i)
    have hfilt : (Finset.univ.filter fun r : Fin m ↦ x r = x i) = {i} := by
      ext r
      simp [hx.eq_iff]
    rwa [hfilt, Finset.sum_singleton] at hzero

/-- Characterization of strict $p$-negative type on a finite space `[Fintype X]`. -/
theorem isStrictPNegativeType_iff_fintype {X : Type*} [PseudoMetricSpace X] [Fintype X]
    {p : ℝ} :
    IsStrictPNegativeType X p ↔ IsPNegativeType X p ∧ ∀ ξ : X → ℝ, ∑ x : X, ξ x = 0 →
      ∑ x : X, ∑ y : X, ξ x * ξ y * dist x y ^ p = 0 → ξ = 0 := by
  rw [isStrictPNegativeType_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h ξ hξ hsum ↦ funext fun x ↦ h Finset.univ ξ hξ hsum x (Finset.mem_univ x),
     fun h s ξ hξ hsum z hz ↦ ?_⟩
  classical
  let η : X → ℝ := fun x ↦ if x ∈ s then ξ x else 0
  have hη : ∑ x : X, η x = 0 := by
    simpa only [η, Finset.sum_ite_mem, Finset.univ_inter] using hξ
  have hquad : ∑ x : X, ∑ y : X, η x * η y * dist x y ^ p = 0 := by
    rw [show (∑ x : X, ∑ y : X, η x * η y * dist x y ^ p) =
        ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * dist x y ^ p from
      fintype_double_sum_ite_mem s ξ (fun x y ↦ dist x y ^ p)]
    exact hsum
  have hzero := congrFun (h η hη hquad) z
  simpa [η, hz] using hzero

/-- Strict inequality characterization of strict $p$-negative type on `Finset X`. -/
theorem isStrictPNegativeType_iff_lt {X : Type*} [PseudoMetricSpace X] {p : ℝ} :
    IsStrictPNegativeType X p ↔ 0 ≤ p ∧ ∀ (s : Finset X) (ξ : X → ℝ),
      ∑ x ∈ s, ξ x = 0 → (∃ x ∈ s, ξ x ≠ 0) →
      ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * dist x y ^ p < 0 := by
  rw [isStrictPNegativeType_iff, isPNegativeType_iff_finset]
  refine ⟨fun ⟨⟨hp, hnonpos⟩, hstrict⟩ ↦ ⟨hp, fun s ξ hξ hne ↦ ?_⟩, fun ⟨hp, hlt⟩ ↦ ?_⟩
  · refine lt_of_le_of_ne (hnonpos s ξ hξ) fun hzero ↦ ?_
    obtain ⟨x, hx, hne_x⟩ := hne
    exact hne_x (hstrict s ξ hξ hzero x hx)
  · refine ⟨⟨hp, fun s ξ hξ ↦ ?_⟩, fun s ξ hξ hzero x hx ↦ ?_⟩
    · by_cases hne : ∃ x ∈ s, ξ x ≠ 0
      · exact (hlt s ξ hξ hne).le
      · push Not at hne
        have hsum_zero : ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * dist x y ^ p = 0 :=
          Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ by
            rw [hne x hx, zero_mul, zero_mul]
        exact hsum_zero.le
    · by_contra hne_x
      exact (hlt s ξ hξ ⟨x, hx, hne_x⟩).ne hzero

/-- Strict inequality characterization of strict $p$-negative type on `[Fintype X]`. -/
theorem isStrictPNegativeType_iff_fintype_lt {X : Type*} [PseudoMetricSpace X] [Fintype X]
    {p : ℝ} :
    IsStrictPNegativeType X p ↔ 0 ≤ p ∧ ∀ ξ : X → ℝ, ∑ x : X, ξ x = 0 → ξ ≠ 0 →
      ∑ x : X, ∑ y : X, ξ x * ξ y * dist x y ^ p < 0 := by
  rw [isStrictPNegativeType_iff_fintype, isPNegativeType_iff_fintype]
  refine ⟨fun ⟨⟨hp, hnonpos⟩, hstrict⟩ ↦ ⟨hp, fun ξ hξ hne ↦ ?_⟩, fun ⟨hp, hlt⟩ ↦ ?_⟩
  · exact lt_of_le_of_ne (hnonpos ξ hξ) fun hzero ↦ hne (hstrict ξ hξ hzero)
  · refine ⟨⟨hp, fun ξ hξ ↦ ?_⟩, fun ξ hξ hzero ↦ ?_⟩
    · by_cases hne : ξ = 0
      · subst hne; simp
      · exact (hlt ξ hξ hne).le
    · by_contra hne
      exact (hlt ξ hξ hne).ne hzero

private lemma dotProduct_one_eq_sum {X : Type*} [Fintype X] (ξ : X → ℝ) :
    ξ ⬝ᵥ (1 : X → ℝ) = ∑ x : X, ξ x := by
  simp [dotProduct]

private lemma dotProduct_distanceMatrix_mulVec {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (ξ : X → ℝ) :
    ξ ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ ξ) =
      ∑ x : X, ∑ y : X, ξ x * ξ y * dist x y ^ (1 : ℝ) := by
  simp only [dotProduct, Matrix.mulVec, MagnitudeHomology.distanceMatrix_apply,
    Finset.mul_sum, Real.rpow_one]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Matrix quadratic-form characterization of $1$-negative type via
`MagnitudeHomology.distanceMatrix X`. -/
theorem isPNegativeType_one_iff_dotProduct_mulVec_nonpos {X : Type*} [PseudoMetricSpace X]
    [Fintype X] :
    IsPNegativeType X 1 ↔ ∀ ξ : X → ℝ, ξ ⬝ᵥ 1 = 0 →
      ξ ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ ξ) ≤ 0 := by
  rw [isPNegativeType_iff_fintype]
  refine ⟨fun ⟨_, h⟩ ξ hξ ↦ ?_, fun h ↦ ⟨zero_le_one, fun ξ hξ ↦ ?_⟩⟩
  · rw [dotProduct_one_eq_sum] at hξ
    rw [dotProduct_distanceMatrix_mulVec]
    exact h ξ hξ
  · rw [← dotProduct_one_eq_sum] at hξ
    rw [← dotProduct_distanceMatrix_mulVec]
    exact h ξ hξ

/-- Matrix quadratic-form characterization of strict $1$-negative type via
`MagnitudeHomology.distanceMatrix X`. -/
theorem isStrictPNegativeType_one_iff_dotProduct_mulVec {X : Type*} [PseudoMetricSpace X]
    [Fintype X] :
    IsStrictPNegativeType X 1 ↔ IsPNegativeType X 1 ∧ ∀ ξ : X → ℝ, ξ ⬝ᵥ 1 = 0 →
      ξ ⬝ᵥ (MagnitudeHomology.distanceMatrix X *ᵥ ξ) = 0 → ξ = 0 := by
  rw [isStrictPNegativeType_iff_fintype]
  refine and_congr_right fun _ ↦ ⟨fun h ξ hξ hquad ↦ ?_, fun h ξ hξ hquad ↦ ?_⟩
  · rw [dotProduct_one_eq_sum] at hξ
    rw [dotProduct_distanceMatrix_mulVec] at hquad
    exact h ξ hξ hquad
  · rw [← dotProduct_one_eq_sum] at hξ
    rw [← dotProduct_distanceMatrix_mulVec] at hquad
    exact h ξ hξ hquad

/-- If $p > 0$ and $X$ has strict $p$-negative type, then distinct points have nonzero distance;
in particular, strict $p$-negative type forces metric separation. -/
theorem IsStrictPNegativeType.dist_ne_zero_of_ne {X : Type*} [PseudoMetricSpace X] {p : ℝ}
    (hp : 0 < p) (h : IsStrictPNegativeType X p) {x y : X} (hxy : x ≠ y) :
    dist x y ≠ 0 := by
  intro hd
  classical
  let s : Finset X := {x, y}
  let ξ : X → ℝ := fun z ↦ if z = x then 1 else -1
  have hξ : ∑ z ∈ s, ξ z = 0 := by
    simp [s, ξ, Finset.sum_pair hxy, hxy.symm]
  have hzero_rpow (a b : X) (ha : a ∈ s) (hb : b ∈ s) : dist a b ^ p = 0 := by
    have hda : dist a b = 0 := by
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp [ha, hb, hd, dist_comm]
    rw [hda, Real.zero_rpow hp.ne']
  have hquad : ∑ a ∈ s, ∑ b ∈ s, ξ a * ξ b * dist a b ^ p = 0 :=
    Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
      rw [hzero_rpow a b ha hb, mul_zero]
  have hx := h.eq_zero_of_finset_sum_eq_zero s hξ hquad x (Finset.mem_insert_self x {y})
  simp [ξ] at hx

end Characterizations

/-! ### Permanence, Inner-Product Spaces, and Finite `ℓ¹` Products -/

section Permanence

/-- Pullback of $p$-negative type along an isometry. -/
theorem _root_.Isometry.isPNegativeType {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) {p : ℝ} (hY : IsPNegativeType Y p) :
    IsPNegativeType X p :=
  isPNegativeType_iff.mpr
    ⟨hY.nonneg, (hY.isConditionallyNegDef.comp f).congr fun x y ↦ by rw [hf.dist_eq]⟩

/-- Pullback of strict $p$-negative type along an injective isometry between pseudo-metric
spaces. -/
theorem _root_.Isometry.isStrictPNegativeType_of_injective {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) (hinj : Function.Injective f) {p : ℝ}
    (hY : IsStrictPNegativeType Y p) : IsStrictPNegativeType X p := by
  refine isStrictPNegativeType_iff.mpr
    ⟨hf.isPNegativeType hY.isPNegativeType, fun s ξ hξ hsum x hx ↦ ?_⟩
  classical
  let t : Finset Y := s.image f
  let η : Y → ℝ := fun y ↦ ∑ z ∈ s with f z = y, ξ z
  have hη_apply {z : X} (hz : z ∈ s) : η (f z) = ξ z := by
    have hfilt : (s.filter fun w ↦ f w = f z) = {z} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton, hinj.eq_iff]
      exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨hw ▸ hz, hw⟩⟩
    simp [η, hfilt]
  have hη_sum : ∑ y ∈ t, η y = 0 := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
    simpa only [Finset.sum_congr rfl fun z hz ↦ hη_apply hz] using hξ
  have hη_quad : ∑ u ∈ t, ∑ v ∈ t, η u * η v * dist u v ^ p = 0 := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
    have hinner {a : X} (ha : a ∈ s) : (∑ v ∈ t, η (f a) * η v * dist (f a) v ^ p) =
        ∑ b ∈ s, ξ a * ξ b * dist a b ^ p := by
      rw [Finset.sum_image (fun c _ d _ hcd ↦ hinj hcd)]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [hη_apply ha, hη_apply hb, hf.dist_eq]
    rw [Finset.sum_congr rfl fun a ha ↦ hinner ha]
    exact hsum
  have hzero := hY.eq_zero_of_finset_sum_eq_zero t hη_sum hη_quad (f x)
    (Finset.mem_image_of_mem f hx)
  rwa [hη_apply hx] at hzero

/-- Pullback of strict $p$-negative type along an isometry from a `MetricSpace`. -/
theorem _root_.Isometry.isStrictPNegativeType {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) {p : ℝ} (hY : IsStrictPNegativeType Y p) :
    IsStrictPNegativeType X p :=
  hf.isStrictPNegativeType_of_injective hf.injective hY

/-- Invariance of $p$-negative type under isometric equivalences. -/
theorem _root_.IsometryEquiv.isPNegativeType_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) {p : ℝ} :
    IsPNegativeType X p ↔ IsPNegativeType Y p :=
  ⟨fun h ↦ e.symm.isometry.isPNegativeType h, fun h ↦ e.isometry.isPNegativeType h⟩

/-- Invariance of strict $p$-negative type under isometric equivalences. -/
theorem _root_.IsometryEquiv.isStrictPNegativeType_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) {p : ℝ} :
    IsStrictPNegativeType X p ↔ IsStrictPNegativeType Y p :=
  ⟨fun h ↦ e.symm.isometry.isStrictPNegativeType_of_injective e.symm.injective h,
   fun h ↦ e.isometry.isStrictPNegativeType_of_injective e.injective h⟩

/-- Hereditary permanence of $p$-negative type on metric subspaces. -/
theorem isPNegativeType_subtype {X : Type*} [PseudoMetricSpace X] {p : ℝ}
    (h : IsPNegativeType X p) (s : Set X) : IsPNegativeType s p :=
  isometry_subtype_coe.isPNegativeType h

/-- Hereditary permanence of strict $p$-negative type on metric subspaces. -/
theorem isStrictPNegativeType_subtype {X : Type*} [PseudoMetricSpace X] {p : ℝ}
    (h : IsStrictPNegativeType X p) (s : Set X) : IsStrictPNegativeType s p :=
  isometry_subtype_coe.isStrictPNegativeType_of_injective Subtype.coe_injective h

/-- Any real inner-product space has $p$-negative type for every $0 < p \le 2$. -/
theorem isPNegativeType_of_innerProductSpace {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) :
    IsPNegativeType V p := by
  refine isPNegativeType_iff.mpr
    ⟨hp₀.le, (TauCeti.isConditionallyNegDef_norm_sub_rpow hp₀ hp₂).congr fun x y ↦ ?_⟩
  rw [dist_eq_norm]

/-- Any real inner-product space has $p$-negative type for every $0 \le p \le 2$. -/
theorem isPNegativeType_of_innerProductSpace_nonneg {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p : ℝ} (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2) :
    IsPNegativeType V p := by
  rcases hp₀.eq_or_lt with rfl | hp_pos
  · exact isPNegativeType_zero V
  · exact isPNegativeType_of_innerProductSpace hp_pos hp₂

/-- The real line `ℝ` has $1$-negative type. -/
theorem isPNegativeType_real_one : IsPNegativeType ℝ 1 :=
  isPNegativeType_of_innerProductSpace zero_lt_one one_le_two

/-- Finite $\ell^1$ products `PiLp 1 α` of pseudo-metric spaces of $1$-negative type have
$1$-negative type. -/
theorem IsPNegativeType.piLp_one {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, PseudoMetricSpace (α i)] (h : ∀ i, IsPNegativeType (α i) 1) :
    IsPNegativeType (PiLp 1 α) 1 := by
  rw [isPNegativeType_one_iff]
  have hcomp (i : ι) : TauCeti.IsConditionallyNegDef (fun x y : PiLp 1 α ↦ dist (x i) (y i)) :=
    (isPNegativeType_one_iff.mp (h i)).comp fun x : PiLp 1 α ↦ x i
  refine (TauCeti.IsConditionallyNegDef.sum (s := Finset.univ) fun i _ ↦ hcomp i).congr
    fun x y ↦ ?_
  have h1 : (0 : ℝ) < (1 : ENNReal).toReal := by simp
  rw [PiLp.dist_eq_sum h1]
  simp

/-- Finite-dimensional real $\ell^1$ spaces `PiLp 1 (fun _ : ι ↦ ℝ)` have $1$-negative type
(Wells--Williams). -/
theorem isPNegativeType_piLp_one (ι : Type*) [Fintype ι] :
    IsPNegativeType (PiLp 1 (fun _ : ι ↦ ℝ)) 1 :=
  IsPNegativeType.piLp_one fun _ ↦ isPNegativeType_real_one

end Permanence

/-! ### General Finite Strictness and Standard Lean axioms Separating Witnesses -/

section SeparatingWitnesses

/-- Every finite metric space of cardinality at most $2$ has strict $p$-negative type for every
$p > 0$. -/
theorem isStrictPNegativeType_of_card_le_two {X : Type*} [MetricSpace X] [Fintype X] {p : ℝ}
    (hp : 0 < p) (hcard : Fintype.card X ≤ 2) : IsStrictPNegativeType X p := by
  rw [isStrictPNegativeType_iff_fintype_lt]
  refine ⟨hp.le, fun ξ hξ hne ↦ ?_⟩
  rcases Nat.lt_or_ge 1 (Fintype.card X) with hgt | h1
  · have h2 : Fintype.card X = 2 := by omega
    let e : Fin 2 ≃ X := (Fintype.equivFinOfCardEq h2).symm
    have he_sum : ξ (e 0) + ξ (e 1) = 0 := by
      rw [← e.sum_comp, Fin.sum_univ_two] at hξ
      exact hξ
    have ha_ne : ξ (e 0) ≠ 0 := by
      intro ha0
      have hb0 : ξ (e 1) = 0 := by linarith
      refine hne (funext fun x ↦ ?_)
      obtain ⟨i, rfl⟩ := e.surjective x
      fin_cases i <;> assumption
    have hd : 0 < dist (e 0) (e 1) := dist_pos.mpr (e.injective.ne (by decide))
    have hdp : 0 < dist (e 0) (e 1) ^ p := Real.rpow_pos_of_pos hd p
    have hquad : (∑ x : X, ∑ y : X, ξ x * ξ y * dist x y ^ p) =
        -2 * dist (e 0) (e 1) ^ p * (ξ (e 0)) ^ 2 := by
      rw [← e.sum_comp (fun x ↦ ∑ y : X, ξ x * ξ y * dist x y ^ p)]
      simp_rw [← e.sum_comp (fun y ↦ ξ (e _) * ξ y * dist (e _) y ^ p)]
      simp only [Fin.sum_univ_two, dist_self, Real.zero_rpow hp.ne', mul_zero, add_zero, zero_add,
        dist_comm (e 1) (e 0)]
      have hb : ξ (e 1) = -ξ (e 0) := by linarith
      rw [hb]
      ring
    rw [hquad]
    have ha2 : 0 < (ξ (e 0)) ^ 2 := sq_pos_of_ne_zero ha_ne
    nlinarith
  · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp h1
    rcases isEmpty_or_nonempty X with _ | hNE
    · exact absurd (funext fun x ↦ isEmptyElim x) hne
    · obtain ⟨x₀⟩ := hNE
      have hzero : ξ = 0 := funext fun x ↦ by
        have hsing : (∑ y : X, ξ y) = ξ x₀ := Fintype.sum_subsingleton ξ x₀
        rw [Subsingleton.elim x x₀, ← hsing]
        exact hξ
      exact absurd hzero hne

/-- Every finite metric space of cardinality at most $3$ has strict $1$-negative type (via
Heron's quadratic-form discriminant on nondegenerate pairwise distances). -/
theorem isStrictPNegativeType_one_of_card_le_three {X : Type*} [MetricSpace X] [Fintype X]
    (hcard : Fintype.card X ≤ 3) : IsStrictPNegativeType X 1 := by
  rcases Nat.lt_or_ge (Fintype.card X) 3 with hlt | hge
  · exact isStrictPNegativeType_of_card_le_two zero_lt_one (by omega)
  · have h3 : Fintype.card X = 3 := by omega
    rw [isStrictPNegativeType_iff_fintype_lt]
    refine ⟨zero_le_one, fun ξ hξ hne ↦ ?_⟩
    let e : Fin 3 ≃ X := (Fintype.equivFinOfCardEq h3).symm
    let a : ℝ := dist (e 1) (e 2)
    let b : ℝ := dist (e 0) (e 2)
    let c : ℝ := dist (e 0) (e 1)
    have ha : 0 < a := dist_pos.mpr (e.injective.ne (by decide))
    have hb : 0 < b := dist_pos.mpr (e.injective.ne (by decide))
    have hc : 0 < c := dist_pos.mpr (e.injective.ne (by decide))
    have htri1 : a ≤ b + c := by
      simpa [a, b, c, dist_comm, add_comm] using dist_triangle (e 1) (e 0) (e 2)
    have htri2 : b ≤ a + c := by
      simpa [a, b, c, add_comm] using dist_triangle (e 0) (e 1) (e 2)
    have htri3 : c ≤ a + b := by
      simpa [a, b, c, dist_comm, add_comm] using dist_triangle (e 0) (e 2) (e 1)
    let sa : ℝ := √a
    let sb : ℝ := √b
    let sc : ℝ := √c
    have hsa_sq : sa ^ 2 = a := Real.sq_sqrt ha.le
    have hsb_sq : sb ^ 2 = b := Real.sq_sqrt hb.le
    have hsc_sq : sc ^ 2 = c := Real.sq_sqrt hc.le
    have hsa : 0 < sa := Real.sqrt_pos.mpr ha
    have hsb : 0 < sb := Real.sqrt_pos.mpr hb
    have hsc : 0 < sc := Real.sqrt_pos.mpr hc
    have hs1 : 0 < sb + sc - sa := by nlinarith [mul_pos hsb hsc]
    have hs2 : 0 < sa + sc - sb := by nlinarith [mul_pos hsa hsc]
    have hs3 : 0 < sa + sb - sc := by nlinarith [mul_pos hsa hsb]
    have hdisc : 0 < 4 * a * c - (a + c - b) ^ 2 := by
      have hfac : 4 * a * c - (a + c - b) ^ 2 =
          (sa + sb + sc) * (sa + sb - sc) * (sb + sc - sa) * (sa + sc - sb) := by
        rw [← hsa_sq, ← hsb_sq, ← hsc_sq]
        ring
      rw [hfac]
      positivity
    have he_sum : ξ (e 0) + ξ (e 1) + ξ (e 2) = 0 := by
      rw [← e.sum_comp, Fin.sum_univ_three] at hξ
      exact hξ
    have hx1 : ξ (e 1) = -(ξ (e 0) + ξ (e 2)) := by linarith
    have hquad : (∑ u : X, ∑ v : X, ξ u * ξ v * dist u v ^ (1 : ℝ)) =
        -2 * (c * (ξ (e 0)) ^ 2 + (a + c - b) * ξ (e 0) * ξ (e 2) + a * (ξ (e 2)) ^ 2) := by
      rw [← e.sum_comp (fun u ↦ ∑ v : X, ξ u * ξ v * dist u v ^ (1 : ℝ))]
      simp_rw [← e.sum_comp (fun v ↦ ξ (e _) * ξ v * dist (e _) v ^ (1 : ℝ))]
      simp only [Fin.sum_univ_three, Real.rpow_one, dist_self, mul_zero, add_zero, zero_add,
        dist_comm (e 1) (e 0), dist_comm (e 2) (e 0), dist_comm (e 2) (e 1)]
      rw [hx1]
      ring
    rw [hquad]
    by_cases h0 : ξ (e 0) = 0
    · have h2_ne : ξ (e 2) ≠ 0 := by
        intro h2
        refine hne (funext fun x ↦ ?_)
        obtain ⟨i, rfl⟩ := e.surjective x
        fin_cases i <;> dsimp <;> linarith
      have hpos : 0 < c * (ξ (e 0)) ^ 2 + (a + c - b) * ξ (e 0) * ξ (e 2) + a * (ξ (e 2)) ^ 2 := by
        rw [h0]
        simpa using mul_pos ha (sq_pos_of_ne_zero h2_ne)
      linarith
    · have hcomp : 4 * a * (c * (ξ (e 0)) ^ 2 + (a + c - b) * ξ (e 0) * ξ (e 2) +
            a * (ξ (e 2)) ^ 2) =
          (2 * a * ξ (e 2) + (a + c - b) * ξ (e 0)) ^ 2 +
            (4 * a * c - (a + c - b) ^ 2) * (ξ (e 0)) ^ 2 := by ring
      have hterm_pos : 0 < (4 * a * c - (a + c - b) ^ 2) * (ξ (e 0)) ^ 2 :=
        mul_pos hdisc (sq_pos_of_ne_zero h0)
      have hquad_pos :
          0 < c * (ξ (e 0)) ^ 2 + (a + c - b) * ξ (e 0) * ξ (e 2) + a * (ξ (e 2)) ^ 2 := by
        nlinarith [sq_nonneg (2 * a * ξ (e 2) + (a + c - b) * ξ (e 0))]
      linarith

/-- The two-point subspace $\{0, 1\} \subseteq \mathbb{R}$ has strict $p$-negative type for
every $p > 0$. -/
theorem isStrictPNegativeType_twoPoint {p : ℝ} (hp : 0 < p) :
    IsStrictPNegativeType ({(0 : ℝ), 1} : Set ℝ) p := by
  have : Fintype ({(0 : ℝ), 1} : Set ℝ) := Set.Finite.fintype (Set.toFinite _)
  let f : ({(0 : ℝ), 1} : Set ℝ) → Fin 2 := fun x ↦ if x.1 = 0 then 0 else 1
  have hfinj : Function.Injective f := fun x y hxy ↦ by
    rcases x with ⟨r, hr⟩; rcases y with ⟨s, hs⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr hs
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> simp_all [f]
  exact isStrictPNegativeType_of_card_le_two hp
    ((Fintype.card_le_of_injective f hfinj).trans_eq (Fintype.card_fin 2))

/-- The two-point subspace $\{0, 1\} \subseteq \mathbb{R}$ has strict $1$-negative type. -/
theorem isStrictPNegativeType_twoPoint_one :
    IsStrictPNegativeType ({(0 : ℝ), 1} : Set ℝ) 1 :=
  isStrictPNegativeType_twoPoint zero_lt_one

/-- Three collinear points $\{0, 1, 2\} \subseteq \mathbb{R}$ have $1$-negative type. -/
theorem isPNegativeType_collinearThree_one :
    IsPNegativeType ({(0 : ℝ), 1, 2} : Set ℝ) 1 :=
  isPNegativeType_subtype isPNegativeType_real_one _

/-- Three collinear points $\{0, 1, 2\} \subseteq \mathbb{R}$ have strict $1$-negative type. -/
theorem isStrictPNegativeType_collinearThree_one :
    IsStrictPNegativeType ({(0 : ℝ), 1, 2} : Set ℝ) 1 := by
  have : Fintype ({(0 : ℝ), 1, 2} : Set ℝ) := Set.Finite.fintype (Set.toFinite _)
  let f : ({(0 : ℝ), 1, 2} : Set ℝ) → Fin 3 := fun x ↦
    if x.1 = 0 then 0 else if x.1 = 1 then 1 else 2
  have hfinj : Function.Injective f := fun x y hxy ↦ by
    rcases x with ⟨r, hr⟩; rcases y with ⟨s, hs⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr hs
    rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> simp_all [f]
  exact isStrictPNegativeType_one_of_card_le_three
    ((Fintype.card_le_of_injective f hfinj).trans_eq (Fintype.card_fin 3))

/-- Three collinear points $\{0, 1, 2\} \subseteq \mathbb{R}$ have $2$-negative type. -/
theorem isPNegativeType_collinearThree_two :
    IsPNegativeType ({(0 : ℝ), 1, 2} : Set ℝ) 2 :=
  isPNegativeType_subtype (isPNegativeType_of_innerProductSpace zero_lt_two le_rfl) _

/-- Three collinear points $\{0, 1, 2\} \subseteq \mathbb{R}$ do not have strict $2$-negative
type (witnessed by weights $(1, -2, 1)$). -/
theorem not_isStrictPNegativeType_collinearThree_two :
    ¬ IsStrictPNegativeType ({(0 : ℝ), 1, 2} : Set ℝ) 2 := by
  intro h
  classical
  let p0 : ({(0 : ℝ), 1, 2} : Set ℝ) := ⟨0, by simp⟩
  let p1 : ({(0 : ℝ), 1, 2} : Set ℝ) := ⟨1, by simp⟩
  let p2 : ({(0 : ℝ), 1, 2} : Set ℝ) := ⟨2, by simp⟩
  have h01 : p0 ≠ p1 := by norm_num [p0, p1, Subtype.ext_iff]
  have h02 : p0 ≠ p2 := by norm_num [p0, p2, Subtype.ext_iff]
  have h12 : p1 ≠ p2 := by norm_num [p1, p2, Subtype.ext_iff]
  let s : Finset ({(0 : ℝ), 1, 2} : Set ℝ) := {p0, p1, p2}
  let ξ : ({(0 : ℝ), 1, 2} : Set ℝ) → ℝ := fun x ↦
    if x = p0 then 1 else if x = p1 then -2 else 1
  have hξ : ∑ x ∈ s, ξ x = 0 := by
    simp only [s, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12,
      or_self, not_false_eq_true, Finset.sum_singleton, ξ, ↓reduceIte, h01.symm, h02.symm,
      h12.symm]
    norm_num
  have hd01 : dist p0 p1 = 1 := by norm_num [Subtype.dist_eq, Real.dist_eq, p0, p1]
  have hd10 : dist p1 p0 = 1 := by rw [dist_comm, hd01]
  have hd02 : dist p0 p2 = 2 := by norm_num [Subtype.dist_eq, Real.dist_eq, p0, p2]
  have hd20 : dist p2 p0 = 2 := by rw [dist_comm, hd02]
  have hd12 : dist p1 p2 = 1 := by norm_num [Subtype.dist_eq, Real.dist_eq, p1, p2]
  have hd21 : dist p2 p1 = 1 := by rw [dist_comm, hd12]
  have hquad : ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * dist x y ^ (2 : ℝ) = 0 := by
    simp only [s, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12,
      or_self, not_false_eq_true, Finset.sum_singleton, ξ, ↓reduceIte, h01.symm, h02.symm,
      h12.symm, dist_self, hd01, hd10, hd02, hd20, hd12, hd21]
    norm_num
  have hzero := h.eq_zero_of_finset_sum_eq_zero s hξ hquad p0 (Finset.mem_insert_self p0 _)
  simp [ξ] at hzero

/-- The four-point Hamming square $\{0, 1\}^2 \subseteq \ell^1(\mathrm{Fin}\, 2)$. -/
def hammingSquareSet : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
  {p | ∀ i, p i = 0 ∨ p i = 1}

/-- Definitional unfolding of `Metric.hammingSquareSet`. -/
theorem hammingSquareSet_def :
    hammingSquareSet = {p : PiLp 1 (fun _ : Fin 2 ↦ ℝ) | ∀ i, p i = 0 ∨ p i = 1} := by rfl

/-- Membership characterization for `Metric.hammingSquareSet`. -/
@[simp, grind =]
theorem mem_hammingSquareSet (p : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    p ∈ hammingSquareSet ↔ ∀ i, p i = 0 ∨ p i = 1 := by rfl

/-- The four-point Hamming square $\{0, 1\}^2 \subseteq \ell^1(\mathrm{Fin}\, 2)$ has $1$-negative
type. -/
theorem isPNegativeType_hammingSquare_one : IsPNegativeType hammingSquareSet 1 :=
  isPNegativeType_subtype (isPNegativeType_piLp_one (Fin 2)) _

/-- The four-point Hamming square $\{0, 1\}^2 \subseteq \ell^1(\mathrm{Fin}\, 2)$ does not have
strict $1$-negative type (witnessed by alternating signs $(1, -1, -1, 1)$). -/
theorem not_isStrictPNegativeType_hammingSquare_one :
    ¬ IsStrictPNegativeType hammingSquareSet 1 := by
  intro h
  classical
  let e0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := PiLp.single 1 0 1
  let e1 : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := PiLp.single 1 1 1
  let v00 : hammingSquareSet := ⟨0, mem_hammingSquareSet _ |>.mpr fun i ↦ by simp⟩
  let v10 : hammingSquareSet := ⟨e0, mem_hammingSquareSet _ |>.mpr fun i ↦ by
    fin_cases i <;> simp [e0]⟩
  let v01 : hammingSquareSet := ⟨e1, mem_hammingSquareSet _ |>.mpr fun i ↦ by
    fin_cases i <;> simp [e1]⟩
  let v11 : hammingSquareSet := ⟨e0 + e1, mem_hammingSquareSet _ |>.mpr fun i ↦ by
    fin_cases i <;> simp [e0, e1]⟩
  have h00_10 : v00 ≠ v10 := fun heq ↦ by
    have h0 := congrArg (fun v : hammingSquareSet ↦ v.1 0) heq
    norm_num [v00, v10, e0] at h0
  have h00_01 : v00 ≠ v01 := fun heq ↦ by
    have h1 := congrArg (fun v : hammingSquareSet ↦ v.1 1) heq
    norm_num [v00, v01, e1] at h1
  have h00_11 : v00 ≠ v11 := fun heq ↦ by
    have h0 := congrArg (fun v : hammingSquareSet ↦ v.1 0) heq
    norm_num [v00, v11, e0, e1] at h0
  have h10_01 : v10 ≠ v01 := fun heq ↦ by
    have h0 := congrArg (fun v : hammingSquareSet ↦ v.1 0) heq
    norm_num [v10, v01, e0, e1] at h0
  have h10_11 : v10 ≠ v11 := fun heq ↦ by
    have h1 := congrArg (fun v : hammingSquareSet ↦ v.1 1) heq
    norm_num [v10, v11, e0, e1] at h1
  have h01_11 : v01 ≠ v11 := fun heq ↦ by
    have h0 := congrArg (fun v : hammingSquareSet ↦ v.1 0) heq
    norm_num [v01, v11, e0, e1] at h0
  let s : Finset hammingSquareSet := {v00, v10, v01, v11}
  let ξ : hammingSquareSet → ℝ := fun v ↦ if v = v00 ∨ v = v11 then 1 else -1
  have hξ : ∑ v ∈ s, ξ v = 0 := by
    simp [s, ξ, Finset.sum_insert, h00_10, h00_01, h00_11, h10_01, h10_11, h01_11,
      h00_10.symm, h00_01.symm, h00_11.symm]
  have hd00_10 : dist v00 v10 = 1 := by
    rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, Fin.sum_univ_two]
    norm_num [v00, v10, e0]
  have hd00_01 : dist v00 v01 = 1 := by
    rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, Fin.sum_univ_two]
    norm_num [v00, v01, e1]
  have hd00_11 : dist v00 v11 = 2 := by
    rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, Fin.sum_univ_two]
    norm_num [v00, v11, e0, e1]
  have hd10_01 : dist v10 v01 = 2 := by
    rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, Fin.sum_univ_two]
    norm_num [v10, v01, e0, e1]
  have hd10_11 : dist v10 v11 = 1 := by
    rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, Fin.sum_univ_two]
    norm_num [v10, v11, e0, e1]
  have hd01_11 : dist v01 v11 = 1 := by
    rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, Fin.sum_univ_two]
    norm_num [v01, v11, e0, e1]
  have hquad : ∑ u ∈ s, ∑ v ∈ s, ξ u * ξ v * dist u v ^ (1 : ℝ) = 0 := by
    simp only [s, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h00_10, h00_01,
      h00_11, h10_01, h10_11, h01_11, or_self, not_false_eq_true, Finset.sum_singleton, ξ,
      Real.rpow_one, dist_self, hd00_10, hd00_01, hd00_11, hd10_01, hd10_11, hd01_11,
      dist_comm v10 v00, dist_comm v01 v00, dist_comm v11 v00, dist_comm v01 v10,
      dist_comm v11 v10, dist_comm v11 v01, h00_10.symm, h00_01.symm, h00_11.symm,
      true_or, or_true, ↓reduceIte, or_self]
    norm_num
  have hzero := h.eq_zero_of_finset_sum_eq_zero s hξ hquad v00 (Finset.mem_insert_self v00 _)
  simp [ξ] at hzero

/-- The four-point unweighted star graph $K_{1,3}$ embedded in $\ell^1(\mathrm{Fin}\, 3)$ as the
origin together with the three standard basis vectors. -/
def starFourSet : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {0, PiLp.single 1 0 1, PiLp.single 1 1 1, PiLp.single 1 2 1}

/-- Definitional unfolding of `Metric.starFourSet`. -/
theorem starFourSet_def :
    starFourSet = {0, PiLp.single 1 (0 : Fin 3) (1 : ℝ), PiLp.single 1 1 1,
      PiLp.single 1 2 1} := by rfl

/-- Membership characterization for `Metric.starFourSet`. -/
@[simp, grind =]
theorem mem_starFourSet (p : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    p ∈ starFourSet ↔ p = 0 ∨ p = PiLp.single 1 0 1 ∨ p = PiLp.single 1 1 1 ∨
      p = PiLp.single 1 2 1 := by rfl

/-- The four-point unweighted star graph $K_{1,3} \subseteq \ell^1(\mathrm{Fin}\, 3)$ has
$1$-negative type. -/
theorem isPNegativeType_starFour_one : IsPNegativeType starFourSet 1 :=
  isPNegativeType_subtype (isPNegativeType_piLp_one (Fin 3)) _

/-- The four-point unweighted star graph $K_{1,3} \subseteq \ell^1(\mathrm{Fin}\, 3)$ does not
have $2$-negative type (witnessed by weights $(-3, 1, 1, 1)$, giving quadratic form $6 > 0$). -/
theorem not_isPNegativeType_starFour_two : ¬ IsPNegativeType starFourSet 2 := by
  intro h
  classical
  let v0 : starFourSet := ⟨0, mem_starFourSet _ |>.mpr (Or.inl rfl)⟩
  let v1 : starFourSet := ⟨PiLp.single 1 0 1, mem_starFourSet _ |>.mpr (Or.inr (Or.inl rfl))⟩
  let v2 : starFourSet :=
    ⟨PiLp.single 1 1 1, mem_starFourSet _ |>.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let v3 : starFourSet :=
    ⟨PiLp.single 1 2 1, mem_starFourSet _ |>.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have h01 : v0 ≠ v1 := fun heq ↦ by
    have h0 := congrArg (fun v : starFourSet ↦ v.1 0) heq
    norm_num [v0, v1] at h0
  have h02 : v0 ≠ v2 := fun heq ↦ by
    have h1 := congrArg (fun v : starFourSet ↦ v.1 1) heq
    norm_num [v0, v2] at h1
  have h03 : v0 ≠ v3 := fun heq ↦ by
    have h2 := congrArg (fun v : starFourSet ↦ v.1 2) heq
    norm_num [v0, v3] at h2
  have h12 : v1 ≠ v2 := fun heq ↦ by
    have h0 := congrArg (fun v : starFourSet ↦ v.1 0) heq
    norm_num [v1, v2] at h0
  have h13 : v1 ≠ v3 := fun heq ↦ by
    have h0 := congrArg (fun v : starFourSet ↦ v.1 0) heq
    norm_num [v1, v3] at h0
  have h23 : v2 ≠ v3 := fun heq ↦ by
    have h1 := congrArg (fun v : starFourSet ↦ v.1 1) heq
    norm_num [v2, v3] at h1
  let s : Finset starFourSet := {v0, v1, v2, v3}
  let ξ : starFourSet → ℝ := fun v ↦ if v = v0 then -3 else 1
  have hξ : ∑ v ∈ s, ξ v = 0 := by
    simp only [s, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h03, h12,
      h13, h23, or_self, not_false_eq_true, Finset.sum_singleton, ξ, ↓reduceIte, h01.symm,
      h02.symm, h03.symm]
    norm_num
  have hd01 : dist v0 v1 = 1 := by
    rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, Fin.sum_univ_three]
    norm_num [v0, v1]
  have hd02 : dist v0 v2 = 1 := by
    rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, Fin.sum_univ_three]
    norm_num [v0, v2]
  have hd03 : dist v0 v3 = 1 := by
    rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, Fin.sum_univ_three]
    norm_num [v0, v3]
  have hd12 : dist v1 v2 = 2 := by
    rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, Fin.sum_univ_three]
    norm_num [v1, v2]
  have hd13 : dist v1 v3 = 2 := by
    rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, Fin.sum_univ_three]
    norm_num [v1, v3]
  have hd23 : dist v2 v3 = 2 := by
    rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, Fin.sum_univ_three]
    norm_num [v2, v3]
  have hnonpos := h.finset_sum_nonpos s hξ
  have hquad : ∑ u ∈ s, ∑ v ∈ s, ξ u * ξ v * dist u v ^ (2 : ℝ) = 6 := by
    simp only [s, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h03, h12,
      h13, h23, or_self, not_false_eq_true, Finset.sum_singleton, ξ, ↓reduceIte, h01.symm,
      h02.symm, h03.symm, dist_self, hd01, hd02, hd03, hd12, hd13, hd23,
      dist_comm v1 v0, dist_comm v2 v0, dist_comm v3 v0, dist_comm v2 v1, dist_comm v3 v1,
      dist_comm v3 v2]
    norm_num
  linarith

end SeparatingWitnesses

end Metric
