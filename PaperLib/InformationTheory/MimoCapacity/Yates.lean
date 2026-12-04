module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Bounds.Image
import Mathlib.Order.SetNotation
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Yates Standard Interference Calculus and Fixed-Point Convergence

This module develops Yates's standard interference function calculus on finite-dimensional real
product spaces `α → ℝ`, establishing uniqueness of positive fixed points via max-ratio scaling,
monotone convergence of Picard iteration from the zero vector to the canonical fixed point
`yatesFixedPoint`, global convergence of Picard iteration from arbitrary nonnegative initial vectors
via upper-and-lower squeezing, a weighted $\ell^1$ contraction bound for Jacobian-dominated error
systems, and a concrete two-user rational interference witness.

## Main declarations

* `InformationTheory.IsYatesStandardInterference`: predicate structure on self-maps
  `T : (α → ℝ) → (α → ℝ)` requiring strict positivity, componentwise monotonicity, strict
  scalability (`T (r * x) < r * T x` for `r > 1`), uniform componentwise boundedness, and
  continuity on the nonnegative orthant `{x | ∀ a, 0 ≤ x a}`.
* `InformationTheory.IsYatesStandardInterference.eq_of_fixedPoint`: uniqueness of strictly positive
  fixed points.
* `InformationTheory.yatesPicard`, `InformationTheory.yatesPicard_def`,
  `InformationTheory.yatesPicard_zero`, `InformationTheory.yatesPicard_succ`,
  `InformationTheory.IsYatesStandardInterference.yatesPicard_nonneg_of_zero`,
  `InformationTheory.IsYatesStandardInterference.yatesPicard_monotone_of_zero`,
  `InformationTheory.IsYatesStandardInterference.yatesPicard_bddAbove`: Picard iteration sequence
  and its nonnegativity, monotonicity, and boundedness from `0`.
* `InformationTheory.yatesFixedPoint`, `InformationTheory.yatesFixedPoint_def`,
  `InformationTheory.IsYatesStandardInterference.yatesFixedPoint_pos`,
  `InformationTheory.IsYatesStandardInterference.tendsto_yatesPicard_zero`,
  `InformationTheory.IsYatesStandardInterference.yatesFixedPoint_eq`,
  `InformationTheory.IsYatesStandardInterference.existsUnique_fixedPoint`,
  `InformationTheory.IsYatesStandardInterference.tendsto_yatesPicard_of_nonneg`: canonical fixed
  point, global existence and uniqueness on the nonnegative orthant, and global convergence of
  Picard iteration from any nonnegative initial point.
* `InformationTheory.weighted_l1_contraction_bound`: weighted $\ell^1$ stability estimate for
  sub-stochastic Jacobian matrices.
* `InformationTheory.exists_yates_fin2_witness`: concrete `Fin 2` standard interference witness
  with fixed point `![1, 1]`.
-/

@[expose] public section

noncomputable section

namespace InformationTheory

/-! ### 1. Standard interference maps and positive fixed-point uniqueness -/

/-- A self-map `T` on `α → ℝ` is a **Yates standard interference function** if on the nonnegative
orthant `{x | ∀ a, 0 ≤ x a}` it is strictly positive, componentwise monotone, strictly scalable
(`T (r • x) < r • T x` for `r > 1` on positive vectors), uniformly bounded above, and continuous. -/
structure IsYatesStandardInterference {α : Type*} [Fintype α]
    (T : (α → ℝ) → (α → ℝ)) : Prop where
  /-- Strict positivity on the nonnegative orthant. -/
  pos : ∀ x, (∀ a, 0 ≤ x a) → ∀ a, 0 < T x a
  /-- Componentwise monotonicity on the nonnegative orthant. -/
  mono : ∀ x y, (∀ a, 0 ≤ x a) → (∀ a, 0 ≤ y a) → (∀ a, x a ≤ y a) → ∀ a, T x a ≤ T y a
  /-- Strict scalability (`T (r * x) < r * T x` for `r > 1`) on the strictly positive orthant. -/
  scalable : ∀ x, (∀ a, 0 < x a) → ∀ r : ℝ, 1 < r → ∀ a, T (fun b ↦ r * x b) a < r * T x a
  /-- Uniform componentwise upper bound on the nonnegative orthant. -/
  bounded : ∃ M : α → ℝ, ∀ x, (∀ a, 0 ≤ x a) → ∀ a, T x a ≤ M a
  /-- Continuity on the nonnegative orthant. -/
  continuousOn : ContinuousOn T {x | ∀ a, 0 ≤ x a}

private lemma IsYatesStandardInterference.le_of_fixedPoint {α : Type*} [Fintype α]
    {T : (α → ℝ) → (α → ℝ)} (hT : IsYatesStandardInterference T)
    {x y : α → ℝ} (hx : ∀ a, 0 < x a) (hTx : T x = x)
    (hy : ∀ a, 0 < y a) (hTy : T y = y) : ∀ a, x a ≤ y a := by
  by_contra hnot
  push Not at hnot
  obtain ⟨a₁, ha₁⟩ := hnot
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image Finset.univ (fun a ↦ x a / y a)
    ⟨a₁, Finset.mem_univ a₁⟩
  set r : ℝ := x a₀ / y a₀
  have hr : 1 < r := by
    have h1 : 1 < x a₁ / y a₁ := (one_lt_div (hy a₁)).mpr ha₁
    exact lt_of_lt_of_le h1 (ha₀ a₁ (Finset.mem_univ a₁))
  have hle : ∀ a, x a ≤ r * y a := fun a ↦
    (div_le_iff₀ (hy a)).mp (ha₀ a (Finset.mem_univ a))
  have hx0 : ∀ a, 0 ≤ x a := fun a ↦ le_of_lt (hx a)
  have hry0 : ∀ a, 0 ≤ r * y a := fun a ↦ mul_nonneg (by linarith) (le_of_lt (hy a))
  have hmono := hT.mono x (fun b ↦ r * y b) hx0 hry0 hle a₀
  have hscal := hT.scalable y hy r hr a₀
  have hxa₀ : T x a₀ = x a₀ := congrFun hTx a₀
  have hya₀ : T y a₀ = y a₀ := congrFun hTy a₀
  have hmul : r * y a₀ = x a₀ := div_mul_cancel₀ (x a₀) (ne_of_gt (hy a₀))
  rw [hxa₀] at hmono
  rw [hya₀, hmul] at hscal
  linarith

/-- **Uniqueness of positive fixed points**: any two strictly positive fixed points of a Yates
standard interference map coincide. -/
theorem IsYatesStandardInterference.eq_of_fixedPoint {α : Type*} [Fintype α]
    {T : (α → ℝ) → (α → ℝ)} (hT : IsYatesStandardInterference T)
    {x y : α → ℝ} (hx : ∀ a, 0 < x a) (hTx : T x = x)
    (hy : ∀ a, 0 < y a) (hTy : T y = y) : x = y := by
  funext a
  exact le_antisymm
    (hT.le_of_fixedPoint hx hTx hy hTy a)
    (hT.le_of_fixedPoint hy hTy hx hTx a)

/-! ### 2. Picard iteration, canonical fixed point, and global convergence -/

/-- Picard iteration sequence `t ↦ T^[t] x₀` starting at `x₀ : α → ℝ`. -/
def yatesPicard {α : Type*} (T : (α → ℝ) → (α → ℝ)) (x₀ : α → ℝ) : ℕ → (α → ℝ) :=
  Nat.rec x₀ (fun _ x ↦ T x)

/-- Definitional unfolding lemma for `InformationTheory.yatesPicard`. -/
theorem yatesPicard_def {α : Type*} (T : (α → ℝ) → (α → ℝ)) (x₀ : α → ℝ) :
    yatesPicard T x₀ = Nat.rec x₀ (fun _ x ↦ T x) := rfl

/-- The zeroth Picard iterate equals the initial vector `x₀`. -/
@[simp, grind =]
theorem yatesPicard_zero {α : Type*} (T : (α → ℝ) → (α → ℝ)) (x₀ : α → ℝ) :
    yatesPicard T x₀ 0 = x₀ := rfl

/-- Successor step of Picard iteration: `yatesPicard T x₀ (t + 1) = T (yatesPicard T x₀ t)`. -/
@[simp, grind =]
theorem yatesPicard_succ {α : Type*} (T : (α → ℝ) → (α → ℝ)) (x₀ : α → ℝ) (t : ℕ) :
    yatesPicard T x₀ (t + 1) = T (yatesPicard T x₀ t) := rfl

private lemma IsYatesStandardInterference.yatesPicard_nonneg {α : Type*} [Fintype α]
    {T : (α → ℝ) → (α → ℝ)} (hT : IsYatesStandardInterference T)
    {x₀ : α → ℝ} (hx₀ : ∀ a, 0 ≤ x₀ a) (t : ℕ) :
    ∀ a, 0 ≤ yatesPicard T x₀ t a := by
  induction t with
  | zero => exact hx₀
  | succ s ih =>
    intro a
    rw [yatesPicard_succ]
    exact le_of_lt (hT.pos _ ih a)

private lemma IsYatesStandardInterference.yatesPicard_mono_init {α : Type*} [Fintype α]
    {T : (α → ℝ) → (α → ℝ)} (hT : IsYatesStandardInterference T)
    {x₀ y₀ : α → ℝ} (hx₀ : ∀ a, 0 ≤ x₀ a) (hy₀ : ∀ a, 0 ≤ y₀ a)
    (hxy : ∀ a, x₀ a ≤ y₀ a) (t : ℕ) :
    ∀ a, yatesPicard T x₀ t a ≤ yatesPicard T y₀ t a := by
  induction t with
  | zero => exact hxy
  | succ s ih =>
    intro a
    rw [yatesPicard_succ, yatesPicard_succ]
    exact hT.mono _ _ (hT.yatesPicard_nonneg hx₀ s) (hT.yatesPicard_nonneg hy₀ s) ih a

/-- Every Picard iterate starting from `0` is componentwise nonnegative. -/
theorem IsYatesStandardInterference.yatesPicard_nonneg_of_zero {α : Type*} [Fintype α]
    {T : (α → ℝ) → (α → ℝ)} (hT : IsYatesStandardInterference T) (t : ℕ) (a : α) :
    0 ≤ yatesPicard T 0 t a :=
  hT.yatesPicard_nonneg (fun _ ↦ le_rfl) t a

/-- The Picard sequence starting from `0` is componentwise monotone nondecreasing in `t`. -/
theorem IsYatesStandardInterference.yatesPicard_monotone_of_zero {α : Type*} [Fintype α]
    {T : (α → ℝ) → (α → ℝ)} (hT : IsYatesStandardInterference T) :
    Monotone (yatesPicard T 0) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  induction t with
  | zero => exact hT.yatesPicard_nonneg_of_zero 1
  | succ s ih =>
    intro a
    rw [yatesPicard_succ, yatesPicard_succ]
    exact hT.mono _ _ (hT.yatesPicard_nonneg_of_zero s)
      (hT.yatesPicard_nonneg_of_zero (s + 1)) ih a

/-- The Picard sequence starting from `0` is bounded above in `α → ℝ`. -/
theorem IsYatesStandardInterference.yatesPicard_bddAbove {α : Type*} [Fintype α]
    {T : (α → ℝ) → (α → ℝ)} (hT : IsYatesStandardInterference T) :
    BddAbove (Set.range (yatesPicard T 0)) := by
  obtain ⟨M, hM⟩ := hT.bounded
  refine ⟨M, ?_⟩
  rintro _ ⟨t, rfl⟩ a
  cases t with
  | zero =>
    exact (le_of_lt (hT.pos 0 (fun _ ↦ le_rfl) a)).trans (hM 0 (fun _ ↦ le_rfl) a)
  | succ s =>
    exact hM (yatesPicard T 0 s) (hT.yatesPicard_nonneg_of_zero s) a

/-- Canonical fixed point of a Yates standard interference map, defined componentwise as the
supremum of the Picard iterates starting from `0`. -/
def yatesFixedPoint {α : Type*} (T : (α → ℝ) → (α → ℝ)) : α → ℝ :=
  fun a ↦ ⨆ t : ℕ, yatesPicard T 0 t a

/-- Definitional unfolding lemma for `InformationTheory.yatesFixedPoint`. -/
theorem yatesFixedPoint_def {α : Type*} (T : (α → ℝ) → (α → ℝ)) :
    yatesFixedPoint T = fun a ↦ ⨆ t : ℕ, yatesPicard T 0 t a := rfl

/-- Every coordinate of `yatesFixedPoint T` is strictly positive. -/
theorem IsYatesStandardInterference.yatesFixedPoint_pos {α : Type*} [Fintype α]
    {T : (α → ℝ) → (α → ℝ)} (hT : IsYatesStandardInterference T) (a : α) :
    0 < yatesFixedPoint T a := by
  rw [yatesFixedPoint_def]
  have h1 : 0 < yatesPicard T 0 1 a := hT.pos 0 (fun _ ↦ le_rfl) a
  have hle : yatesPicard T 0 1 a ≤ ⨆ t : ℕ, yatesPicard T 0 t a :=
    le_ciSup (bddAbove_range_pi.mp hT.yatesPicard_bddAbove a) 1
  exact lt_of_lt_of_le h1 hle

/-- The Picard iterates starting from `0` converge to `yatesFixedPoint T`. -/
theorem IsYatesStandardInterference.tendsto_yatesPicard_zero {α : Type*} [Fintype α]
    {T : (α → ℝ) → (α → ℝ)} (hT : IsYatesStandardInterference T) :
    Filter.Tendsto (yatesPicard T 0) Filter.atTop (nhds (yatesFixedPoint T)) := by
  rw [tendsto_pi_nhds]
  intro a
  exact tendsto_atTop_ciSup (fun _ _ h ↦ hT.yatesPicard_monotone_of_zero h a)
    (bddAbove_range_pi.mp hT.yatesPicard_bddAbove a)

private lemma IsYatesStandardInterference.fixedPoint_of_tendsto {α : Type*} [Fintype α]
    {T : (α → ℝ) → (α → ℝ)} (hT : IsYatesStandardInterference T)
    {u : ℕ → (α → ℝ)} (hu_nonneg : ∀ t a, 0 ≤ u t a)
    (hu_step : ∀ t, u (t + 1) = T (u t)) {e : α → ℝ}
    (hu_tendsto : Filter.Tendsto u Filter.atTop (nhds e)) :
    (∀ a, 0 ≤ e a) ∧ T e = e := by
  have he_nonneg : ∀ a, 0 ≤ e a := fun a ↦
    ge_of_tendsto ((tendsto_pi_nhds.mp hu_tendsto) a)
      (Filter.Eventually.of_forall fun t ↦ hu_nonneg t a)
  refine ⟨he_nonneg, ?_⟩
  let S : Set (α → ℝ) := {x | ∀ a, 0 ≤ x a}
  have hu_within : Filter.Tendsto u Filter.atTop (nhdsWithin e S) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
      (Filter.Eventually.of_forall hu_nonneg)
  have hTu : Filter.Tendsto (fun t ↦ T (u t)) Filter.atTop (nhds (T e)) :=
    (hT.continuousOn e he_nonneg).tendsto.comp hu_within
  have hshift : Filter.Tendsto (fun t ↦ T (u t)) Filter.atTop (nhds e) := by
    have h1 : (fun t ↦ T (u t)) = fun t ↦ u (t + 1) :=
      funext fun t ↦ (hu_step t).symm
    rw [h1]
    exact hu_tendsto.comp (Filter.tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hTu hshift

/-- `yatesFixedPoint T` is a fixed point of `T`. -/
theorem IsYatesStandardInterference.yatesFixedPoint_eq {α : Type*} [Fintype α]
    {T : (α → ℝ) → (α → ℝ)} (hT : IsYatesStandardInterference T) :
    T (yatesFixedPoint T) = yatesFixedPoint T :=
  (hT.fixedPoint_of_tendsto hT.yatesPicard_nonneg_of_zero (yatesPicard_succ T 0)
    hT.tendsto_yatesPicard_zero).2

/-- **Existence and uniqueness of the nonnegative fixed point**: `yatesFixedPoint T` is the
unique vector in the nonnegative orthant satisfying `T e = e`. -/
theorem IsYatesStandardInterference.existsUnique_fixedPoint {α : Type*} [Fintype α]
    {T : (α → ℝ) → (α → ℝ)} (hT : IsYatesStandardInterference T) :
    ∃! e, (∀ a, 0 ≤ e a) ∧ T e = e := by
  refine ⟨yatesFixedPoint T, ⟨fun a ↦ le_of_lt (hT.yatesFixedPoint_pos a),
    hT.yatesFixedPoint_eq⟩, ?_⟩
  rintro e' ⟨he', hTe'⟩
  have he'_pos : ∀ a, 0 < e' a := fun a ↦ hTe' ▸ hT.pos e' he' a
  exact hT.eq_of_fixedPoint he'_pos hTe' hT.yatesFixedPoint_pos hT.yatesFixedPoint_eq

/-- **Global convergence of Picard iteration**: starting from any componentwise nonnegative
vector `x₀ : α → ℝ`, the Picard sequence `yatesPicard T x₀` converges to `yatesFixedPoint T`. -/
theorem IsYatesStandardInterference.tendsto_yatesPicard_of_nonneg {α : Type*} [Fintype α]
    {T : (α → ℝ) → (α → ℝ)} (hT : IsYatesStandardInterference T)
    {x₀ : α → ℝ} (hx₀ : ∀ a, 0 ≤ x₀ a) :
    Filter.Tendsto (yatesPicard T x₀) Filter.atTop (nhds (yatesFixedPoint T)) := by
  rw [tendsto_pi_nhds]
  by_cases hα : Nonempty α
  swap
  · rw [not_nonempty_iff] at hα
    intro a
    exact isEmptyElim a
  obtain ⟨a_any⟩ := hα
  let e : α → ℝ := yatesFixedPoint T
  have he_pos : ∀ a, 0 < e a := hT.yatesFixedPoint_pos
  have he_eq : T e = e := hT.yatesFixedPoint_eq
  let M₀ : ℝ := Finset.univ.sup' ⟨a_any, Finset.mem_univ a_any⟩ (fun a ↦ max 0 (x₀ a / e a))
  have hM₀_nonneg : 0 ≤ M₀ :=
    (le_max_left 0 _).trans (Finset.le_sup' (fun a ↦ max 0 (x₀ a / e a))
      (Finset.mem_univ a_any))
  let β : ℝ := 2 + M₀
  have hβ : 1 < β := by linarith
  have hx₀_le : ∀ a, x₀ a ≤ β * e a := by
    intro a
    have hdiv : x₀ a / e a ≤ β := by
      have h1 : x₀ a / e a ≤ M₀ :=
        (le_max_right 0 _).trans (Finset.le_sup' (fun b ↦ max 0 (x₀ b / e b))
          (Finset.mem_univ a))
      linarith
    exact (div_le_iff₀ (he_pos a)).mp hdiv
  let u₀ : α → ℝ := fun a ↦ β * e a
  have hu₀_nonneg : ∀ a, 0 ≤ u₀ a := fun a ↦
    mul_nonneg (by linarith) (le_of_lt (he_pos a))
  have hu_nonneg : ∀ t a, 0 ≤ yatesPicard T u₀ t a := hT.yatesPicard_nonneg hu₀_nonneg
  have hu_anti : Antitone (yatesPicard T u₀) := by
    refine antitone_nat_of_succ_le fun t ↦ ?_
    induction t with
    | zero =>
      intro a
      rw [yatesPicard_succ, yatesPicard_zero]
      have hscal := hT.scalable e he_pos β hβ a
      have hea : T e a = e a := congrFun he_eq a
      simpa [u₀, hea] using le_of_lt hscal
    | succ s ih =>
      intro a
      rw [yatesPicard_succ, yatesPicard_succ]
      exact hT.mono _ _ (hu_nonneg (s + 1)) (hu_nonneg s) ih a
  have hu_bddBelow : ∀ a, BddBelow (Set.range fun t ↦ yatesPicard T u₀ t a) := by
    intro a
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hu_nonneg t a
  let e_hi : α → ℝ := fun a ↦ ⨅ t : ℕ, yatesPicard T u₀ t a
  have hu_tendsto_pi : Filter.Tendsto (yatesPicard T u₀) Filter.atTop (nhds e_hi) := by
    rw [tendsto_pi_nhds]
    intro a
    exact tendsto_atTop_ciInf (fun _ _ h ↦ hu_anti h a) (hu_bddBelow a)
  obtain ⟨he_hi_nonneg, hTe_hi⟩ :=
    hT.fixedPoint_of_tendsto hu_nonneg (yatesPicard_succ T u₀) hu_tendsto_pi
  have he_hi_pos : ∀ a, 0 < e_hi a := fun a ↦ hTe_hi ▸ hT.pos e_hi he_hi_nonneg a
  have he_hi_eq : e_hi = e := hT.eq_of_fixedPoint he_hi_pos hTe_hi he_pos he_eq
  intro a
  have hlow : Filter.Tendsto (fun t ↦ yatesPicard T 0 t a) Filter.atTop (nhds (e a)) :=
    (tendsto_pi_nhds.mp hT.tendsto_yatesPicard_zero) a
  have hhigh : Filter.Tendsto (fun t ↦ yatesPicard T u₀ t a) Filter.atTop (nhds (e a)) :=
    he_hi_eq ▸ ((tendsto_pi_nhds.mp hu_tendsto_pi) a)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
    (fun t ↦ hT.yatesPicard_mono_init (fun _ ↦ le_rfl) hx₀ hx₀ t a)
    (fun t ↦ hT.yatesPicard_mono_init hx₀ hu₀_nonneg hx₀_le t a)

/-! ### 3. Weighted $\ell^1$ contraction bound -/

/-- **Weighted $\ell^1$ contraction bound**: if `w ≥ 0` and `J ≥ 0` satisfy
`∑ a, w a * J a b ≤ θ * w b` for all `b` with `0 ≤ θ < 1`, then any vectors `Δ` and `η` satisfying
`|Δ a| ≤ ∑ b, J a b * |Δ b| + |η a|` obey `(1 - θ) * ∑ a, w a * |Δ a| ≤ ∑ a, w a * |η a|` and
`∑ a, w a * |Δ a| ≤ (1 - θ)⁻¹ * ∑ a, w a * |η a|`. -/
theorem weighted_l1_contraction_bound {α : Type*} [Fintype α]
    {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    {J : α → α → ℝ} (hJ_nonneg : ∀ a b, 0 ≤ J a b)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hJ : ∀ b, ∑ a, w a * J a b ≤ θ * w b)
    {Δ η : α → ℝ} (hΔ : ∀ a, |Δ a| ≤ ∑ b, J a b * |Δ b| + |η a|) :
    (1 - θ) * ∑ a, w a * |Δ a| ≤ ∑ a, w a * |η a| ∧
      ∑ a, w a * |Δ a| ≤ (1 - θ)⁻¹ * ∑ a, w a * |η a| := by
  have hstep : ∀ a, w a * |Δ a| ≤ (∑ b, w a * J a b * |Δ b|) + w a * |η a| := by
    intro a
    have hrhs_nonneg : 0 ≤ ∑ b, J a b * |Δ b| + |η a| :=
      add_nonneg (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hJ_nonneg a b) (abs_nonneg (Δ b)))
        (abs_nonneg (η a))
    have h1 : |Δ a| * w a ≤ (∑ b, J a b * |Δ b| + |η a|) * w a :=
      mul_le_mul (hΔ a) le_rfl (hw a) hrhs_nonneg
    rw [add_mul, Finset.sum_mul] at h1
    rw [mul_comm (w a) |Δ a|]
    refine h1.trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    · ring
  have hsum : ∑ a, w a * |Δ a| ≤
      (∑ a, ∑ b, w a * J a b * |Δ b|) + ∑ a, w a * |η a| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ ↦ hstep a
  have hswap : (∑ a, ∑ b, w a * J a b * |Δ b|) = ∑ b, (∑ a, w a * J a b) * |Δ b| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]
  have hcol : ∑ b, (∑ a, w a * J a b) * |Δ b| ≤ θ * ∑ b, w b * |Δ b| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have h1 : (∑ a, w a * J a b) * |Δ b| ≤ (θ * w b) * |Δ b| :=
      mul_le_mul (hJ b) le_rfl (abs_nonneg (Δ b)) (mul_nonneg hθ₀ (hw b))
    linarith
  have hbound1 : (1 - θ) * ∑ a, w a * |Δ a| ≤ ∑ a, w a * |η a| := by
    have hle : ∑ a, w a * |Δ a| ≤ θ * ∑ a, w a * |Δ a| + ∑ a, w a * |η a| := by
      linarith
    linarith
  have hbound2 : ∑ a, w a * |Δ a| ≤ (1 - θ)⁻¹ * ∑ a, w a * |η a| :=
    (le_inv_mul_iff₀ (sub_pos.mpr hθ₁)).mpr hbound1
  exact ⟨hbound1, hbound2⟩

/-! ### 4. Concrete `Fin 2` witness -/

private lemma ratWitness_pos {t : ℝ} (ht : 0 ≤ t) : 0 < (1 + 2 * t) / (2 + t) :=
  div_pos (by linarith) (by linarith)

private lemma ratWitness_mono {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    (1 + 2 * t₁) / (2 + t₁) ≤ (1 + 2 * t₂) / (2 + t₂) := by
  have hd₁ : 0 < 2 + t₁ := by linarith
  have hd₂ : 0 < 2 + t₂ := by linarith
  rw [div_le_div_iff₀ hd₁ hd₂]
  nlinarith

private lemma ratWitness_scalable {t r : ℝ} (ht : 0 < t) (hr : 1 < r) :
    (1 + 2 * (r * t)) / (2 + r * t) < r * ((1 + 2 * t) / (2 + t)) := by
  have hd₁ : 0 < 2 + t := by linarith
  have hd₂ : 0 < 2 + r * t := by nlinarith
  rw [← mul_div_assoc, div_lt_div_iff₀ hd₂ hd₁]
  have hdiff : r * (1 + 2 * t) * (2 + r * t) - (1 + 2 * (r * t)) * (2 + t) =
      (r - 1) * (2 + (r + 1) * t + 2 * r * t ^ 2) := by ring
  have hsub : 0 < r - 1 := sub_pos.mpr hr
  have hrpos : 0 < r := by linarith
  have hpos : 0 < (r - 1) * (2 + (r + 1) * t + 2 * r * t ^ 2) := by positivity
  linarith

private lemma ratWitness_le_two {t : ℝ} (ht : 0 ≤ t) : (1 + 2 * t) / (2 + t) ≤ 2 := by
  have hd : 0 < 2 + t := by linarith
  rw [div_le_iff₀ hd]
  linarith

private lemma continuousOn_ratWitness (i : Fin 2) :
    ContinuousOn (fun x : Fin 2 → ℝ ↦ (1 + 2 * x i) / (2 + x i)) {x | ∀ a, 0 ≤ x a} := by
  refine ContinuousOn.div ?_ ?_ fun x hx ↦ by linarith [hx i]
  · exact (continuous_const.add (continuous_const.mul (continuous_apply i))).continuousOn
  · exact (continuous_const.add (continuous_apply i)).continuousOn

/-- **Concrete `Fin 2` witness**: the coupled rational map
`T x = ![(1 + 2 * x 1) / (2 + x 1), (1 + 2 * x 0) / (2 + x 0)]` is a Yates standard
interference function on `Fin 2 → ℝ` with unique fixed point `yatesFixedPoint T = ![1, 1]`. -/
theorem exists_yates_fin2_witness :
    Nontrivial (Fin 2) ∧
      let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
        fun x ↦ ![(1 + 2 * x 1) / (2 + x 1), (1 + 2 * x 0) / (2 + x 0)]
      IsYatesStandardInterference T ∧ yatesFixedPoint T = ![1, 1] := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set T : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun x ↦ ![(1 + 2 * x 1) / (2 + x 1), (1 + 2 * x 0) / (2 + x 0)]
  have hT : IsYatesStandardInterference T := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx a
      fin_cases a <;> exact ratWitness_pos (hx _)
    · intro x y hx _ hxy a
      fin_cases a <;> exact ratWitness_mono (hx _) (hxy _)
    · intro x hx r hr a
      fin_cases a <;> exact ratWitness_scalable (hx _) hr
    · refine ⟨![2, 2], fun x hx a ↦ ?_⟩
      fin_cases a <;> exact ratWitness_le_two (hx _)
    · refine continuousOn_pi.2 fun a ↦ ?_
      fin_cases a
      · exact continuousOn_ratWitness 1
      · exact continuousOn_ratWitness 0
  refine ⟨hT, ?_⟩
  set e₁ : Fin 2 → ℝ := ![1, 1]
  have he₁_nonneg : ∀ a, 0 ≤ e₁ a := fun a ↦ by fin_cases a <;> norm_num [e₁]
  have hTe₁ : T e₁ = e₁ := by
    ext a
    fin_cases a <;> norm_num [T, e₁]
  obtain ⟨e, _, he_uniq⟩ := hT.existsUnique_fixedPoint
  have hfp : yatesFixedPoint T = e :=
    he_uniq (yatesFixedPoint T) ⟨fun a ↦ le_of_lt (hT.yatesFixedPoint_pos a),
      hT.yatesFixedPoint_eq⟩
  have he₁_eq : e₁ = e := he_uniq e₁ ⟨he₁_nonneg, hTe₁⟩
  exact hfp.trans he₁_eq.symm

end InformationTheory
