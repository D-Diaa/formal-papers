module

public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import PaperLib.Combinatorics.LatticePolytope.Unimodular
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ehrhart Lattice-Point Sums and Volume Threshold Bounds for Polytope Pyramids

This module develops reusable theory for the unit-height pyramid $\mathrm{Pyr}(P) \subseteq
\mathbb{R}^{\mathrm{Option}\,\iota}$ over a convex body or lattice polytope $P \subseteq
\mathbb{R}^\iota$, obtained as the convex hull of the base $P \times \{0\}$ and the apex
$(0, 1)$. We establish its slice decomposition across integer heights, closure of lattice
polytopality, the finite-coordinate realization $\mathrm{finPyramid}(P) \subseteq
\mathbb{R}^{m + 1}$ via `finSuccEquivLast`, the Ehrhart slice-sum formula
$\mathrm{ehr}_{\mathrm{Pyr}(P)}(\lambda) = \sum_{k=0}^{\lambda} \mathrm{ehr}_P(k)$, binomial and
$h^*$-polynomial lower bounds, and exponential / Riemann-sum volume-threshold inequalities.

## Main declarations

- `LatticePolytope.pyramid`, `LatticePolytope.pyramid_def`, `LatticePolytope.nonempty_pyramid`,
  `LatticePolytope.convex_pyramid`, `LatticePolytope.mem_pyramid_iff`,
  `LatticePolytope.mem_pyramid_iff_exists_smul`, `LatticePolytope.isBounded_pyramid`,
  `LatticePolytope.isLatticePolytope_pyramid`: unit-height pyramid construction and geometric
  characterizations.
- `LatticePolytope.finPyramid`, `LatticePolytope.finPyramid_def`,
  `LatticePolytope.mem_finPyramid`, `LatticePolytope.ehrCount_finPyramid_eq_ehrCount_pyramid`,
  `LatticePolytope.isLatticePolytope_finPyramid`: finite-coordinate realization on
  $\mathbb{R}^{m + 1}$.
- `LatticePolytope.mem_latticeSet_pyramid`, `LatticePolytope.ehrCount_pyramid`,
  `LatticePolytope.ehrCount_pyramid_eq_one_add_sum_Icc`: slice-by-slice lattice-point
  decomposition and Ehrhart sum identity for pyramids.
- `LatticePolytope.sum_range_choose_add_sub_eq_choose`,
  `LatticePolytope.sum_Icc_choose_add_sub_eq_choose`,
  `LatticePolytope.ehrCount_pyramid_eq_sum_hStar_choose`,
  `LatticePolytope.ehrCount_pyramid_ge_choose_mul`,
  `LatticePolytope.ehrCount_pyramid_gt_choose_mul`: hockey-stick identities and binomial lower
  bounds via the $h^*$-polynomial.
- `LatticePolytope.pow_succ_le_factorial_mul_exp`, `LatticePolytope.pow_le_prod_range_sub`,
  `LatticePolytope.ehrCount_pyramid_gt_of_ge_exp_root`,
  `LatticePolytope.ehrCount_pyramid_gt_mul_choose`: factorial-exponential estimate, Riemann-sum
  falling-factorial bound, and volume-threshold lower bounds for pyramid lattice counts.
- `LatticePolytope.unitInterval_ehrCount_pyramid`: explicit computation for the pyramid over
  $[0, 1] \subseteq \mathbb{R}^1$.
-/

public section

open scoped Pointwise Polynomial

namespace LatticePolytope

/-! ### Unit-height pyramid construction and slice characterization -/

section Pyramid

/-- The unit-height pyramid $\mathrm{Pyr}(P) \subseteq \mathbb{R}^{\mathrm{Option}\,\iota}$ over
$P \subseteq \mathbb{R}^\iota$, defined as the convex hull of the apex $(1, 0)$ at `none` and the
base embedding $x \mapsto (0, x)$ of $P$. -/
@[expose] def pyramid {ι : Type*} (P : Set (ι → ℝ)) : Set (Option ι → ℝ) :=
  convexHull ℝ (insert (Option.elim' 1 (fun _ ↦ 0)) ((fun x : ι → ℝ ↦ Option.elim' 0 x) '' P))

/-- Definitional characterization of `LatticePolytope.pyramid`. -/
theorem pyramid_def {ι : Type*} (P : Set (ι → ℝ)) :
    pyramid P =
      convexHull ℝ
        (insert (Option.elim' 1 (fun _ ↦ 0)) ((fun x : ι → ℝ ↦ Option.elim' 0 x) '' P)) := rfl

/-- Every pyramid contains its apex and is therefore nonempty. -/
theorem nonempty_pyramid {ι : Type*} (P : Set (ι → ℝ)) : (pyramid P).Nonempty :=
  ⟨Option.elim' 1 (fun _ ↦ 0), subset_convexHull ℝ _ (Set.mem_insert _ _)⟩

/-- Every pyramid is a convex subset of $\mathbb{R}^{\mathrm{Option}\,\iota}$. -/
theorem convex_pyramid {ι : Type*} (P : Set (ι → ℝ)) : Convex ℝ (pyramid P) :=
  convex_convexHull ℝ _

private def pyramidSliceSet {ι : Type*} (P : Set (ι → ℝ)) : Set (Option ι → ℝ) :=
  {y | 0 ≤ y none ∧ y none ≤ 1 ∧ (y none = 1 → ∀ i, y (some i) = 0) ∧
    (y none < 1 → ∃ x ∈ P, ∀ i, y (some i) = (1 - y none) * x i)}

private lemma convex_pyramidSliceSet {ι : Type*} {P : Set (ι → ℝ)} (hP : Convex ℝ P) :
    Convex ℝ (pyramidSliceSet P) := by
  rintro y₁ ⟨hy₁0, hy₁1, hy₁_eq1, hy₁_lt1⟩ y₂ ⟨hy₂0, hy₂1, hy₂_eq1, hy₂_lt1⟩ a b ha hb hab
  have hy_none : (a • y₁ + b • y₂) none = a * y₁ none + b * y₂ none := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hy_none]; positivity
  · rw [hy_none]; nlinarith
  · intro h1 i
    have hsum_rem : a * (1 - y₁ none) + b * (1 - y₂ none) = 0 := by
      rw [hy_none] at h1; linarith
    have hzero_term : ∀ {c t : ℝ}, 0 ≤ c → t ≤ 1 → c * (1 - t) ≤ 0 → (t = 1 → 0 = 0) →
        ∀ v : ℝ, (t = 1 → v = 0) → c * v = 0 := by
      intro c t hc ht1 hle _ v hv
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · simp
      · have hzero : c * (1 - t) = 0 := le_antisymm hle (mul_nonneg hc (sub_nonneg.mpr ht1))
        have ht_eq : t = 1 := by
          have := (mul_eq_zero.mp hzero).resolve_left hc_pos.ne'
          linarith
        rw [hv ht_eq, mul_zero]
    have ha_term : a * y₁ (some i) = 0 := hzero_term ha hy₁1
      (by linarith [mul_nonneg hb (sub_nonneg.mpr hy₂1)]) (fun _ ↦ rfl) _ (fun h ↦ hy₁_eq1 h i)
    have hb_term : b * y₂ (some i) = 0 := hzero_term hb hy₂1
      (by linarith [mul_nonneg ha (sub_nonneg.mpr hy₁1)]) (fun _ ↦ rfl) _ (fun h ↦ hy₂_eq1 h i)
    change a * y₁ (some i) + b * y₂ (some i) = 0
    rw [ha_term, hb_term, add_zero]
  · intro hlt
    have hrem : 1 - (a • y₁ + b • y₂) none = a * (1 - y₁ none) + b * (1 - y₂ none) := by
      rw [hy_none]; linarith
    have hrem_pos : 0 < 1 - (a • y₁ + b • y₂) none := sub_pos.mpr hlt
    rcases eq_or_lt_of_le hy₁1 with h1_eq | h1_lt
    · have hrem_b : 1 - (a • y₁ + b • y₂) none = b * (1 - y₂ none) := by
        rw [hrem, h1_eq, sub_self, mul_zero, zero_add]
      have hb_rem_pos : 0 < b * (1 - y₂ none) := hrem_b ▸ hrem_pos
      have hy₂_lt : y₂ none < 1 := by
        by_contra hge
        have h2_eq : y₂ none = 1 := le_antisymm hy₂1 (not_lt.mp hge)
        rw [h2_eq, sub_self, mul_zero] at hb_rem_pos
        exact lt_irrefl 0 hb_rem_pos
      rcases hy₂_lt1 hy₂_lt with ⟨x₂, hx₂P, hx₂⟩
      refine ⟨x₂, hx₂P, fun i ↦ ?_⟩
      change a * y₁ (some i) + b * y₂ (some i) = (1 - (a • y₁ + b • y₂) none) * x₂ i
      rw [hy₁_eq1 h1_eq i, mul_zero, zero_add, hx₂ i, hrem_b, mul_assoc]
    · rcases eq_or_lt_of_le hy₂1 with h2_eq | h2_lt
      · have hrem_a : 1 - (a • y₁ + b • y₂) none = a * (1 - y₁ none) := by
          rw [hrem, h2_eq, sub_self, mul_zero, add_zero]
        rcases hy₁_lt1 h1_lt with ⟨x₁, hx₁P, hx₁⟩
        refine ⟨x₁, hx₁P, fun i ↦ ?_⟩
        change a * y₁ (some i) + b * y₂ (some i) = (1 - (a • y₁ + b • y₂) none) * x₁ i
        rw [hy₂_eq1 h2_eq i, mul_zero, add_zero, hx₁ i, hrem_a, mul_assoc]
      · rcases hy₁_lt1 h1_lt with ⟨x₁, hx₁P, hx₁⟩
        rcases hy₂_lt1 h2_lt with ⟨x₂, hx₂P, hx₂⟩
        let α : ℝ := a * (1 - y₁ none) / (1 - (a • y₁ + b • y₂) none)
        let β : ℝ := b * (1 - y₂ none) / (1 - (a • y₁ + b • y₂) none)
        have hα : 0 ≤ α := div_nonneg (mul_nonneg ha (sub_nonneg.mpr hy₁1)) hrem_pos.le
        have hβ : 0 ≤ β := div_nonneg (mul_nonneg hb (sub_nonneg.mpr hy₂1)) hrem_pos.le
        have hαβ : α + β = 1 := by
          dsimp only [α, β]
          rw [← add_div, ← hrem, div_self hrem_pos.ne']
        refine ⟨α • x₁ + β • x₂, hP hx₁P hx₂P hα hβ hαβ, fun i ↦ ?_⟩
        change a * y₁ (some i) + b * y₂ (some i) =
          (1 - (a • y₁ + b • y₂) none) * (α * x₁ i + β * x₂ i)
        rw [hx₁ i, hx₂ i]
        dsimp only [α, β]
        field_simp [hrem_pos.ne']

/-- Slice characterization of membership in `LatticePolytope.pyramid P` for any convex set
$P \subseteq \mathbb{R}^\iota$. -/
theorem mem_pyramid_iff {ι : Type*} {P : Set (ι → ℝ)} (hP : Convex ℝ P) {y : Option ι → ℝ} :
    y ∈ pyramid P ↔
      0 ≤ y none ∧ y none ≤ 1 ∧ (y none = 1 → ∀ i, y (some i) = 0) ∧
        (y none < 1 → ∃ x ∈ P, ∀ i, y (some i) = (1 - y none) * x i) := by
  change y ∈ pyramid P ↔ y ∈ pyramidSliceSet P
  constructor
  · intro hy
    refine convexHull_min ?_ (convex_pyramidSliceSet hP) hy
    rintro z (rfl | ⟨x, hxP, rfl⟩)
    · exact ⟨zero_le_one, le_rfl, fun _ _ ↦ rfl, fun h ↦ absurd h (lt_irrefl 1)⟩
    · exact ⟨le_rfl, zero_le_one, fun h ↦ absurd h zero_ne_one,
        fun _ ↦ ⟨x, hxP, fun i ↦ by simp⟩⟩
  · rintro ⟨hy0, hy1, hy_eq1, hy_lt1⟩
    rcases eq_or_lt_of_le hy1 with h1 | hlt
    · have hy_apex : y = Option.elim' 1 (fun _ ↦ 0) := funext fun o ↦ by
        cases o with
        | none => exact h1
        | some i => exact hy_eq1 h1 i
      rw [hy_apex]
      exact subset_convexHull ℝ _ (Set.mem_insert _ _)
    · rcases hy_lt1 hlt with ⟨x, hxP, hx⟩
      have hy_comb : y = y none • Option.elim' 1 (fun _ ↦ 0) +
          (1 - y none) • Option.elim' 0 x := funext fun o ↦ by
        cases o with
        | none => simp
        | some i => simp [hx i]
      rw [hy_comb]
      exact convex_pyramid P (subset_convexHull ℝ _ (Set.mem_insert _ _))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨x, hxP, rfl⟩))
        hy0 (sub_nonneg.mpr hy1) (add_sub_cancel _ _)

/-- Dilation-slice characterization of membership in `LatticePolytope.pyramid P` for a nonempty
convex set $P \subseteq \mathbb{R}^\iota$: $y \in \mathrm{Pyr}(P)$ if and only if there exists
$t \in [0, 1]$ with $y(\mathrm{none}) = t$ and $(y(\mathrm{some}\ i))_i \in (1 - t)P$. -/
theorem mem_pyramid_iff_exists_smul {ι : Type*} {P : Set (ι → ℝ)} (hconv : Convex ℝ P)
    (hne : P.Nonempty) {y : Option ι → ℝ} :
    y ∈ pyramid P ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y none = t ∧ (fun i ↦ y (some i)) ∈ (1 - t) • P := by
  rw [mem_pyramid_iff hconv]
  constructor
  · rintro ⟨hy0, hy1, hy_eq1, hy_lt1⟩
    refine ⟨y none, hy0, hy1, rfl, ?_⟩
    rcases eq_or_lt_of_le hy1 with h1 | hlt
    · rcases hne with ⟨x₀, hx₀⟩
      refine ⟨x₀, hx₀, funext fun i ↦ ?_⟩
      simp [h1, hy_eq1 h1 i]
    · rcases hy_lt1 hlt with ⟨x, hxP, hx⟩
      exact ⟨x, hxP, funext fun i ↦ (hx i).symm⟩
  · rintro ⟨t, ht0, ht1, rfl, x, hxP, hx⟩
    refine ⟨ht0, ht1, fun h1 i ↦ ?_, fun _ ↦ ⟨x, hxP, fun i ↦ (congrFun hx i).symm⟩⟩
    have h0 := congrFun hx i
    simp [h1] at h0
    exact h0.symm

/-- The pyramid over a bounded subset of $\mathbb{R}^\iota$ ($\iota$ finite) is bounded. -/
theorem isBounded_pyramid {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) : Bornology.IsBounded (pyramid P) := by
  have := Fintype.ofFinite ι
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)).mp hP
  have hsub : insert (Option.elim' (1 : ℝ) (fun _ ↦ 0))
      ((fun x : ι → ℝ ↦ Option.elim' 0 x) '' P) ⊆
      Metric.closedBall (0 : Option ι → ℝ) (max (max R 1) 0) := by
    rintro y (rfl | ⟨x, hxP, rfl⟩)
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
      rintro (_ | i)
      · rw [Option.elim'_none, norm_one]
        exact (le_max_right R 1).trans (le_max_left _ _)
      · rw [Option.elim'_some, norm_zero]
        exact le_max_right (max R 1) 0
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
      rintro (_ | i)
      · dsimp only
        rw [Option.elim'_none, norm_zero]
        exact le_max_right (max R 1) 0
      · dsimp only
        rw [Option.elim'_some]
        have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxP
        exact (norm_le_pi_norm x i).trans (hxR.trans ((le_max_left R 1).trans (le_max_left _ _)))
  exact Metric.isBounded_closedBall.subset (convexHull_min hsub (convex_closedBall _ _))

/-- The unit-height pyramid over a lattice polytope is a lattice polytope. -/
theorem isLatticePolytope_pyramid {ι : Type*} {P : Set (ι → ℝ)} (hP : IsLatticePolytope P) :
    IsLatticePolytope (pyramid P) := by
  classical
  rcases hP with ⟨S, rfl⟩
  let emb : (ι → ℝ) →ₗ[ℝ] (Option ι → ℝ) :=
    { toFun := fun x ↦ Option.elim' 0 x
      map_add' := fun x y ↦ funext fun o ↦ by cases o <;> simp
      map_smul' := fun r x ↦ funext fun o ↦ by cases o <;> simp }
  let apex : Option ι → ℝ := Option.elim' 1 (fun _ ↦ 0)
  let v₀ : Option ι → ℤ := Option.elim' 1 (fun _ ↦ 0)
  let liftZ : (ι → ℤ) → (Option ι → ℤ) := fun z ↦ Option.elim' 0 z
  let T : Finset (Option ι → ℤ) := insert v₀ (S.image liftZ)
  have hv₀ : intCast v₀ = apex := funext fun o ↦ by
    cases o with
    | none => simp [intCast_apply, v₀, apex]
    | some i => simp [intCast_apply, v₀, apex]
  have hliftZ : ∀ z : ι → ℤ, intCast (liftZ z) = emb (intCast z) := fun z ↦
    funext fun o ↦ by
      cases o with
      | none => simp [intCast_apply, liftZ, emb]
      | some i => simp [intCast_apply, liftZ, emb]
  have himg_set :
      intCast '' (T : Set (Option ι → ℤ)) =
        insert apex (emb '' (intCast '' (S : Set (ι → ℤ)))) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hwS
      · exact Or.inl hv₀
      · rcases Finset.mem_image.mp hwS with ⟨z, hzS, rfl⟩
        exact Or.inr ⟨intCast z, ⟨z, hzS, rfl⟩, (hliftZ z).symm⟩
    · rintro (rfl | ⟨_, ⟨z, hzS, rfl⟩, rfl⟩)
      · exact ⟨v₀, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hv₀⟩
      · exact ⟨liftZ z, Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem liftZ hzS)), hliftZ z⟩
  refine ⟨T, ?_⟩
  rw [himg_set, pyramid_def]
  change convexHull ℝ (insert apex (emb '' convexHull ℝ (intCast '' (S : Set (ι → ℤ))))) =
    convexHull ℝ (insert apex (emb '' (intCast '' (S : Set (ι → ℤ)))))
  refine le_antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_mono (Set.insert_subset_insert (Set.image_mono (subset_convexHull ℝ _))))
  rintro y (rfl | ⟨w, hx, rfl⟩)
  · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
  · have hmem : emb w ∈ emb '' convexHull ℝ (intCast '' (S : Set (ι → ℤ))) := ⟨w, hx, rfl⟩
    rw [emb.image_convexHull] at hmem
    exact convexHull_mono (Set.subset_insert _ _) hmem

/-- The unit-height pyramid over $P \subseteq \mathbb{R}^m$ realized in $\mathbb{R}^{m + 1}$
with the apex coordinate placed at `Fin.last m` via `finSuccEquivLast`. -/
@[expose] def finPyramid {m : ℕ} (P : Set (Fin m → ℝ)) : Set (Fin (m + 1) → ℝ) :=
  reindexPolytope finSuccEquivLast.symm (pyramid P)

/-- Definitional characterization of `LatticePolytope.finPyramid`. -/
theorem finPyramid_def {m : ℕ} (P : Set (Fin m → ℝ)) :
    finPyramid P = reindexPolytope finSuccEquivLast.symm (pyramid P) := rfl

/-- Membership characterization of `LatticePolytope.finPyramid`. -/
@[simp, grind =] lemma mem_finPyramid {m : ℕ} {P : Set (Fin m → ℝ)} {y : Fin (m + 1) → ℝ} :
    y ∈ finPyramid P ↔ y ∘ finSuccEquivLast.symm ∈ pyramid P := Iff.rfl

/-- `LatticePolytope.finPyramid` has the same Ehrhart lattice-point count as
`LatticePolytope.pyramid`. -/
theorem ehrCount_finPyramid_eq_ehrCount_pyramid {m : ℕ} (P : Set (Fin m → ℝ)) (q : ℕ) :
    ehrCount (finPyramid P) q = ehrCount (pyramid P) q :=
  ehrCount_reindexPolytope finSuccEquivLast.symm (pyramid P) q

/-- The finite-coordinate pyramid `LatticePolytope.finPyramid P` over a lattice polytope is a
lattice polytope in $\mathbb{R}^{m + 1}$. -/
theorem isLatticePolytope_finPyramid {m : ℕ} {P : Set (Fin m → ℝ)} (hP : IsLatticePolytope P) :
    IsLatticePolytope (finPyramid P) := by
  let e : (Option (Fin m) → ℝ) ≃ᵃ[ℝ] (Fin (m + 1) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ finSuccEquivLast).toAffineEquiv
  have himg : finPyramid P = e '' pyramid P := by
    ext y
    exact ⟨fun hy ↦ ⟨y ∘ finSuccEquivLast.symm, hy, funext fun j ↦ by simp [e]⟩,
      fun ⟨_, hy, h⟩ ↦ h ▸ by simpa [mem_finPyramid, e, Function.comp_def] using hy⟩
  have hunim : IsUnimodularAffineEquiv e :=
    ⟨fun z ↦ ⟨z ∘ finSuccEquivLast, rfl⟩,
     fun w ↦ ⟨w ∘ finSuccEquivLast.symm, rfl⟩⟩
  rw [himg]
  exact (isLatticePolytope_pyramid hP).image_affineEquiv hunim

end Pyramid

/-! ### Ehrhart sum formula for pyramids -/

section PyramidEhrhartSum

/-- Slice decomposition of lattice points in the $\lambda$-th dilation of a pyramid:
$z \in L_\lambda(\mathrm{Pyr}(P))$ if and only if $z(\mathrm{none}) = k$ for some $0 \le k \le
\lambda$ and $(z(\mathrm{some}\ i))_i \in L_{\lambda - k}(P)$. -/
theorem mem_latticeSet_pyramid {ι : Type*} {P : Set (ι → ℝ)} (hconv : Convex ℝ P)
    (hne : P.Nonempty) {lam : ℕ} {z : Option ι → ℤ} :
    z ∈ latticeSet (pyramid P) lam ↔
      ∃ k ≤ lam, z none = (k : ℤ) ∧ (fun i ↦ z (some i)) ∈ latticeSet P (lam - k) := by
  rw [mem_latticeSet, Set.mem_smul_set]
  constructor
  · rintro ⟨y, hyP, hlam_y⟩
    rcases (mem_pyramid_iff_exists_smul hconv hne).mp hyP with ⟨t, ht0, ht1, rfl, x, hxP, hx⟩
    have hnone : (lam : ℝ) * y none = (z none : ℝ) := congrFun hlam_y none
    rcases Nat.eq_zero_or_pos lam with rfl | hlam_pos
    · have hz0 : z none = 0 := Int.cast_injective (α := ℝ) (by simpa using hnone.symm)
      refine ⟨0, le_rfl, hz0, ?_⟩
      rw [Nat.sub_zero, latticeSet_zero_of_nonempty hne, Set.mem_singleton_iff]
      funext i
      have hi : (0 : ℝ) * y (some i) = (z (some i) : ℝ) := by simpa using congrFun hlam_y (some i)
      exact Int.cast_injective (α := ℝ) (by simpa using hi.symm)
    · have hlamR : (0 : ℝ) < lam := Nat.cast_pos.mpr hlam_pos
      have hz_nonneg : 0 ≤ z none := by
        exact_mod_cast (hnone ▸ mul_nonneg hlamR.le ht0 : (0 : ℝ) ≤ (z none : ℝ))
      have hz_le : z none ≤ (lam : ℤ) := by
        exact_mod_cast (hnone ▸ mul_le_of_le_one_right hlamR.le ht1 : (z none : ℝ) ≤ (lam : ℝ))
      let k : ℕ := (z none).toNat
      have hk_eq : (k : ℤ) = z none := Int.toNat_of_nonneg hz_nonneg
      have hk_le : k ≤ lam := by omega
      refine ⟨k, hk_le, hk_eq.symm, x, hxP, funext fun i ↦ ?_⟩
      have hi : (lam : ℝ) * y (some i) = (z (some i) : ℝ) := congrFun hlam_y (some i)
      have hy_i : y (some i) = (1 - y none) * x i := (congrFun hx i).symm
      have hcast_sub : ((lam - k : ℕ) : ℝ) = (lam : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
      have hk_castR : (k : ℝ) = (z none : ℝ) := by exact_mod_cast hk_eq
      have hkR : (k : ℝ) = (lam : ℝ) * y none := hk_castR.trans hnone.symm
      change ((lam - k : ℕ) : ℝ) * x i = (z (some i) : ℝ)
      rw [hcast_sub, ← hi, hy_i, hkR]
      ring
  · rintro ⟨k, hk_le, hz_none, x, hxP, hx_some⟩
    rcases Nat.eq_zero_or_pos lam with rfl | hlam_pos
    · have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk_le
      subst hk0
      refine ⟨Option.elim' 0 x, (mem_pyramid_iff_exists_smul hconv hne).mpr
        ⟨0, le_rfl, zero_le_one, rfl, x, hxP, by simp⟩, funext fun o ↦ ?_⟩
      cases o with
      | none => simp [hz_none]
      | some i =>
        have hi : ((0 - 0 : ℕ) : ℝ) * x i = (z (some i) : ℝ) := congrFun hx_some i
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul] at hi
        simp only [Pi.smul_apply, smul_eq_mul, Option.elim'_some, Nat.cast_zero, ← hi, zero_mul]
    · have hlamR : (0 : ℝ) < lam := Nat.cast_pos.mpr hlam_pos
      let t : ℝ := (k : ℝ) / (lam : ℝ)
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := (div_le_one hlamR).mpr (by exact_mod_cast hk_le)
      let y : Option ι → ℝ := Option.elim' t ((1 - t) • x)
      have hyP : y ∈ pyramid P := (mem_pyramid_iff_exists_smul hconv hne).mpr
        ⟨t, ht0, ht1, rfl, x, hxP, rfl⟩
      refine ⟨y, hyP, funext fun o ↦ ?_⟩
      cases o with
      | none =>
        simp only [Pi.smul_apply, smul_eq_mul, y, Option.elim'_none, t, hz_none, Int.cast_natCast]
        exact mul_div_cancel₀ _ hlamR.ne'
      | some i =>
        have hi : ((lam - k : ℕ) : ℝ) * x i = (z (some i) : ℝ) := congrFun hx_some i
        rw [Nat.cast_sub hk_le] at hi
        simp only [Pi.smul_apply, smul_eq_mul, y, Option.elim'_some, t]
        rw [← hi]
        field_simp [hlamR.ne']

/-- Ehrhart slice-sum formula for pyramids:
$\mathrm{ehr}_{\mathrm{Pyr}(P)}(\lambda) = \sum_{k = 0}^{\lambda} \mathrm{ehr}_P(k)$. -/
theorem ehrCount_pyramid {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hne : P.Nonempty) (hconv : Convex ℝ P) (hbdd : Bornology.IsBounded P) (lam : ℕ) :
    ehrCount (pyramid P) lam = ∑ k ∈ Finset.range (lam + 1), ehrCount P k := by
  have heq : latticeSet (pyramid P) lam ≃ Σ k : Fin (lam + 1), latticeSet P (lam - k.val) :=
    { toFun := fun z ↦
        have hz := (mem_latticeSet_pyramid hconv hne).mp z.2
        let k : ℕ := (z.1 none).toNat
        have hk_le : k ≤ lam := by
          rcases hz with ⟨k₀, hk₀_le, hk₀_eq, _⟩
          have : k = k₀ := by dsimp only [k]; rw [hk₀_eq, Int.toNat_natCast]
          exact this ▸ hk₀_le
        ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, ⟨fun i ↦ z.1 (some i), by
          rcases hz with ⟨k₀, _, hk₀_eq, hw⟩
          have hk_eq : k = k₀ := by dsimp only [k]; rw [hk₀_eq, Int.toNat_natCast]
          simpa [hk_eq] using hw⟩⟩
      invFun := fun p ↦
        ⟨Option.elim' (p.1.val : ℤ) p.2.1, (mem_latticeSet_pyramid hconv hne).mpr
          ⟨p.1.val, Nat.le_of_lt_succ p.1.isLt, rfl, p.2.2⟩⟩
      left_inv := fun z ↦ by
        apply Subtype.ext
        ext o
        cases o with
        | none =>
          rcases (mem_latticeSet_pyramid hconv hne).mp z.2 with ⟨k₀, _, hk₀_eq, _⟩
          simp [hk₀_eq]
        | some i => rfl
      right_inv := fun ⟨⟨k, hk⟩, w⟩ ↦ by
        ext
        · simp
        · simp }
  have : ∀ k : Fin (lam + 1), Finite (latticeSet P (lam - k.val)) := fun k ↦
    finite_latticeSet_of_isBounded hbdd (lam - k.val)
  rw [ehrCount_def, ← Nat.card_coe_set_eq, Nat.card_congr heq, Nat.card_sigma,
    Fin.sum_univ_eq_sum_range (fun k ↦ Nat.card (latticeSet P (lam - k))) (lam + 1)]
  have hcongr : ∑ k ∈ Finset.range (lam + 1), Nat.card (latticeSet P (lam - k)) =
      ∑ k ∈ Finset.range (lam + 1), ehrCount P (lam - k) :=
    Finset.sum_congr rfl fun k _ ↦ Nat.card_coe_set_eq _
  rw [hcongr]
  exact Finset.sum_range_reflect (fun k ↦ ehrCount P k) (lam + 1)

private lemma sum_range_succ_eq_zero_add_sum_Icc (f : ℕ → ℕ) (lam : ℕ) :
    ∑ k ∈ Finset.range (lam + 1), f k = f 0 + ∑ k ∈ Finset.Icc 1 lam, f k := by
  induction lam with
  | zero => simp
  | succ lam ih =>
    have hIcc : Finset.Icc 1 (lam + 1) = insert (lam + 1) (Finset.Icc 1 lam) := by
      ext k; simp; omega
    have hnot : lam + 1 ∉ Finset.Icc 1 lam := by simp
    rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert hnot]
    ring

/-- Ehrhart slice-sum formula separated at height $0$:
$\mathrm{ehr}_{\mathrm{Pyr}(P)}(\lambda) = 1 + \sum_{k = 1}^{\lambda} \mathrm{ehr}_P(k)$. -/
theorem ehrCount_pyramid_eq_one_add_sum_Icc {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hne : P.Nonempty) (hconv : Convex ℝ P) (hbdd : Bornology.IsBounded P) (lam : ℕ) :
    ehrCount (pyramid P) lam = 1 + ∑ k ∈ Finset.Icc 1 lam, ehrCount P k := by
  rw [ehrCount_pyramid hne hconv hbdd lam, sum_range_succ_eq_zero_add_sum_Icc, ehrCount_zero hne]

end PyramidEhrhartSum

/-! ### Hockey-stick identities and $h^*$-polynomial lower bounds -/

section HStarLowerBound

/-- Hockey-stick binomial identity over `Finset.range (lam + 1)`:
$\sum_{k=0}^{\lambda} \binom{k + m - j}{m} = \binom{\lambda + m + 1 - j}{m + 1}$ for $j \le m$. -/
theorem sum_range_choose_add_sub_eq_choose {m j lam : ℕ} (hj : j ≤ m) :
    ∑ k ∈ Finset.range (lam + 1), Nat.choose (k + m - j) m =
      Nat.choose (lam + m + 1 - j) (m + 1) := by
  induction lam with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, zero_add]
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : m - j < m),
        Nat.choose_eq_zero_of_lt (by omega : m + 1 - j < m + 1)]
  | succ lam ih =>
    rw [Finset.sum_range_succ, ih,
      show lam + 1 + m - j = lam + m + 1 - j by omega,
      add_comm (Nat.choose (lam + m + 1 - j) (m + 1)),
      ← Nat.choose_succ_succ (lam + m + 1 - j) m]
    congr 1
    omega

/-- Hockey-stick binomial identity over `Finset.Icc 1 lam`:
$\sum_{k=1}^{\lambda} \binom{k + m - j}{m} = \binom{\lambda + m + 1 - j}{m + 1}$ for
$1 \le j \le m$ and $1 \le \lambda$. -/
theorem sum_Icc_choose_add_sub_eq_choose {m j lam : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (_hlam : 1 ≤ lam) :
    ∑ k ∈ Finset.Icc 1 lam, Nat.choose (k + m - j) m =
      Nat.choose (lam + m + 1 - j) (m + 1) := by
  have h := sum_range_choose_add_sub_eq_choose (lam := lam) hjm
  rw [sum_range_succ_eq_zero_add_sum_Icc, zero_add,
    Nat.choose_eq_zero_of_lt (by omega : m - j < m), zero_add] at h
  exact h

private lemma ehrCount_eq_sum_hStar_choose_of_affineDim_eq {ι : Type*} {P : Set (ι → ℝ)}
    (hrat : HasEhrhartRationalSeries P) {m : ℕ} (hdim : affineDim P = m) (q : ℕ) :
    (ehrCount P q : ℝ) =
      ∑ j ∈ Finset.range (m + 1), (hStarPoly P).coeff j * ((q + m - j).choose m : ℝ) := by
  have hmul : ehrhartSeries P =
      (hStarPoly P : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ (m + 1)).val := by
    have hrat' : (1 - PowerSeries.X : PowerSeries ℝ) ^ (m + 1) * ehrhartSeries P =
        (hStarPoly P : PowerSeries ℝ) := hdim ▸ hrat
    calc
      ehrhartSeries P = 1 * ehrhartSeries P := (one_mul _).symm
      _ = ((PowerSeries.invOneSubPow ℝ (m + 1)).val *
            (1 - PowerSeries.X : PowerSeries ℝ) ^ (m + 1)) * ehrhartSeries P := by
          rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ (m + 1), Units.val_inv]
      _ = (PowerSeries.invOneSubPow ℝ (m + 1)).val *
            ((1 - PowerSeries.X : PowerSeries ℝ) ^ (m + 1) * ehrhartSeries P) := mul_assoc ..
      _ = (hStarPoly P : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ (m + 1)).val := by
          rw [hrat', mul_comm]
  have hdeg : (hStarPoly P).natDegree ≤ m := hdim ▸ natDegree_hStarPoly_le P
  have hcoe : ((hStarPoly P : PowerSeries ℝ)) =
      ∑ j ∈ Finset.range (m + 1), PowerSeries.C ((hStarPoly P).coeff j) * PowerSeries.X ^ j := by
    ext k
    suffices m < k → (hStarPoly P).coeff k = 0 by simpa using this
    exact fun hk ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk)
  have hq := congrArg (PowerSeries.coeff q) hmul
  rw [coeff_ehrhartSeries, hcoe, Finset.sum_mul, map_sum] at hq
  rw [hq]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hjq
  · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      show m + (q - j) = q + m - j by omega]
  · simp [Nat.choose_eq_zero_of_lt (show q + m - j < m by omega)]

/-- Exact $h^*$-binomial expansion for the Ehrhart count of a pyramid:
$\mathrm{ehr}_{\mathrm{Pyr}(P)}(\lambda) =
\sum_{j=0}^{m} h^*_j(P)\binom{\lambda + m + 1 - j}{m + 1}$. -/
theorem ehrCount_pyramid_eq_sum_hStar_choose {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hne : P.Nonempty) (hconv : Convex ℝ P) (hbdd : Bornology.IsBounded P)
    (hrat : HasEhrhartRationalSeries P) {m : ℕ} (hdim : affineDim P = m) (lam : ℕ) :
    (ehrCount (pyramid P) lam : ℝ) =
      ∑ j ∈ Finset.range (m + 1),
        (hStarPoly P).coeff j * (Nat.choose (lam + m + 1 - j) (m + 1) : ℝ) := by
  rw [ehrCount_pyramid hne hconv hbdd lam, Nat.cast_sum]
  simp_rw [ehrCount_eq_sum_hStar_choose_of_affineDim_eq hrat hdim]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [← Finset.mul_sum]
  congr 1
  exact_mod_cast sum_range_choose_add_sub_eq_choose (lam := lam) hjm

/-- Non-strict binomial lower bound for the Ehrhart count of a pyramid when $h^*(P)$ has
nonnegative coefficients:
$\binom{\lambda + 1}{m + 1} \cdot (m!\,\mathrm{vol}) \le \mathrm{ehr}_{\mathrm{Pyr}(P)}(\lambda)$
for all $\lambda \ge m$. -/
theorem ehrCount_pyramid_ge_choose_mul {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hne : P.Nonempty) (hconv : Convex ℝ P) (hbdd : Bornology.IsBounded P)
    (hrat : HasEhrhartRationalSeries P) {m : ℕ} (hdim : affineDim P = m)
    (hh_nonneg : ∀ j ≤ m, 0 ≤ (hStarPoly P).coeff j)
    {vol : ℝ} (hh_sum : (∑ j ∈ Finset.range (m + 1), (hStarPoly P).coeff j) =
      (m.factorial : ℝ) * vol)
    {lam : ℕ} (hlam : m ≤ lam) :
    (Nat.choose (lam + 1) (m + 1) : ℝ) * ((m.factorial : ℝ) * vol) ≤
      (ehrCount (pyramid P) lam : ℝ) := by
  rw [ehrCount_pyramid_eq_sum_hStar_choose hne hconv hbdd hrat hdim lam, ← hh_sum,
    mul_comm (Nat.choose (lam + 1) (m + 1) : ℝ), Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hch : (Nat.choose (lam + 1) (m + 1) : ℝ) ≤
      (Nat.choose (lam + m + 1 - j) (m + 1) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (m + 1) (by omega : lam + 1 ≤ lam + m + 1 - j)
  exact mul_le_mul_of_nonneg_left hch (hh_nonneg j hjm)

/-- Strict binomial lower bound for the Ehrhart count of a pyramid when $m \ge 1$ and $h^*(P)$ has
nonnegative coefficients:
$\binom{\lambda + 1}{m + 1} \cdot (m!\,\mathrm{vol}) < \mathrm{ehr}_{\mathrm{Pyr}(P)}(\lambda)$
for all $\lambda \ge m$. -/
theorem ehrCount_pyramid_gt_choose_mul {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hne : P.Nonempty) (hconv : Convex ℝ P) (hbdd : Bornology.IsBounded P)
    (hrat : HasEhrhartRationalSeries P) {m : ℕ} (hm : 1 ≤ m) (hdim : affineDim P = m)
    (hh_nonneg : ∀ j ≤ m, 0 ≤ (hStarPoly P).coeff j)
    {vol : ℝ} (hh_sum : (∑ j ∈ Finset.range (m + 1), (hStarPoly P).coeff j) =
      (m.factorial : ℝ) * vol)
    {lam : ℕ} (hlam : m ≤ lam) :
    (Nat.choose (lam + 1) (m + 1) : ℝ) * ((m.factorial : ℝ) * vol) <
      (ehrCount (pyramid P) lam : ℝ) := by
  rw [ehrCount_pyramid_eq_sum_hStar_choose hne hconv hbdd hrat hdim lam, ← hh_sum,
    mul_comm (Nat.choose (lam + 1) (m + 1) : ℝ), Finset.sum_mul]
  refine Finset.sum_lt_sum ?_ ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), ?_⟩
  · intro j hj
    have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hch : (Nat.choose (lam + 1) (m + 1) : ℝ) ≤
        (Nat.choose (lam + m + 1 - j) (m + 1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (m + 1) (by omega : lam + 1 ≤ lam + m + 1 - j)
    exact mul_le_mul_of_nonneg_left hch (hh_nonneg j hjm)
  · have hc0 : (hStarPoly P).coeff 0 = 1 := by
      rw [hStarPoly_def, hdim, Polynomial.coeff_zero_eq_eval_zero, eval_zero_hStarPolyAt m hne]
    rw [hc0, one_mul, one_mul, Nat.sub_zero]
    have hlt_nat : Nat.choose (lam + 1) (m + 1) < Nat.choose (lam + m + 1) (m + 1) := by
      have hpos : 0 < Nat.choose (lam + 1) m := Nat.choose_pos (by omega)
      have hsucc : Nat.choose (lam + 2) (m + 1) =
          Nat.choose (lam + 1) m + Nat.choose (lam + 1) (m + 1) := by
        rw [show lam + 2 = (lam + 1) + 1 by omega, Nat.choose_succ_succ, add_comm]
      have hstep : Nat.choose (lam + 1) (m + 1) < Nat.choose (lam + 2) (m + 1) := by
        linarith
      exact lt_of_lt_of_le hstep (Nat.choose_le_choose (m + 1) (by omega : lam + 2 ≤ lam + m + 1))
    exact_mod_cast hlt_nat

end HStarLowerBound

/-! ### Exponential and Riemann-sum threshold bounds -/

section ThresholdBounds

/-- Elementary factorial lower bound $(m + 1)^{m + 1} \le (m + 1)!\, e^{m + 1}$. -/
theorem pow_succ_le_factorial_mul_exp (m : ℕ) :
    ((m + 1 : ℝ)) ^ (m + 1) ≤ ((m + 1).factorial : ℝ) * Real.exp (m + 1) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_pow, Nat.factorial_one, Nat.cast_one, one_mul]
    linarith [Real.add_one_le_exp 1]
  | succ m ih =>
    let k : ℝ := (m + 1 : ℝ)
    have hk : 0 < k := by positivity
    have h1 : (1 + 1 / k) ^ (m + 1) ≤ Real.exp 1 := by
      calc
        (1 + 1 / k) ^ (m + 1) ≤ (Real.exp (1 / k)) ^ (m + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / k)]) _
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * (1 / k)) := (Real.exp_nat_mul (1 / k) (m + 1)).symm
        _ = Real.exp 1 := by
          congr 1
          dsimp only [k]
          push_cast
          field_simp [hk.ne']
    have hpow : (((m + 1 : ℕ) + 1 : ℝ)) ^ (m + 2) =
        (k + 1) * ((1 + 1 / k) ^ (m + 1) * k ^ (m + 1)) := by
      have hkp1 : (((m + 1 : ℕ) + 1 : ℝ)) = k + 1 := by dsimp only [k]; push_cast; ring
      have hsplit : k + 1 = (1 + 1 / k) * k := by field_simp [hk.ne']
      rw [hkp1, pow_succ' (k + 1) (m + 1)]
      conv_lhs => rhs; rw [hsplit, mul_pow]
    have hfac : (((m + 2).factorial : ℝ)) = (k + 1) * ((m + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      dsimp only [k]
      push_cast
      ring
    have hexp : Real.exp (((m + 1 : ℕ) + 1 : ℝ)) = Real.exp 1 * Real.exp (m + 1) := by
      rw [show (((m + 1 : ℕ) + 1 : ℝ)) = 1 + (m + 1 : ℝ) by push_cast; ring, Real.exp_add]
    rw [hpow, hfac, hexp]
    have hprod : (1 + 1 / k) ^ (m + 1) * k ^ (m + 1) ≤
        Real.exp 1 * (((m + 1).factorial : ℝ) * Real.exp (m + 1)) :=
      mul_le_mul h1 ih (pow_nonneg hk.le _) (Real.exp_pos 1).le
    calc
      (k + 1) * ((1 + 1 / k) ^ (m + 1) * k ^ (m + 1))
        ≤ (k + 1) * (Real.exp 1 * (((m + 1).factorial : ℝ) * Real.exp (m + 1))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (k + 1) * ((m + 1).factorial : ℝ) * (Real.exp 1 * Real.exp (m + 1)) := by ring

private lemma intervalIntegrable_log_exp_sub {a b : ℝ} (hab : a ≤ b) (hbe : b < Real.exp 1) :
    IntervalIntegrable (fun s : ℝ ↦ Real.log (Real.exp 1 - s)) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable (a := a) (b := b) fun s hs ↦ ?_
  rw [Set.uIcc_of_le hab] at hs
  have hu : 0 < Real.exp 1 - s := by linarith [hs.2]
  exact ContinuousAt.continuousWithinAt
    (Real.continuousAt_log hu.ne' |>.comp (continuousAt_const.sub continuousAt_id))

private lemma integral_log_exp_sub_nonneg {b : ℝ} (hb0 : 0 < b) (hbe : b < Real.exp 1) :
    0 ≤ ∫ s in (0 : ℝ)..b, Real.log (Real.exp 1 - s) := by
  let F : ℝ → ℝ := fun s ↦ (Real.exp 1 - s) * (1 - Real.log (Real.exp 1 - s))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt F (Real.log (Real.exp 1 - s)) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hb0.le] at hs
    have hu : 0 < Real.exp 1 - s := by linarith [hs.2]
    have hsub : HasDerivAt (fun t : ℝ ↦ Real.exp 1 - t) (-1) s := by
      convert (hasDerivAt_const s (Real.exp 1)).sub (hasDerivAt_id s) using 1
      · funext t; simp
      · ring
    have hlog : HasDerivAt (fun t : ℝ ↦ 1 - Real.log (Real.exp 1 - t))
        (-((-1) / (Real.exp 1 - s))) s := by
      convert (hasDerivAt_const s (1 : ℝ)).sub (hsub.log hu.ne') using 1
      ring
    convert hsub.mul hlog using 1
    field_simp [hu.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_log_exp_sub hb0.le hbe)]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero]
  let u : ℝ := Real.exp 1 - b
  have hu : 0 < u := sub_pos.mpr hbe
  have hlog_le : Real.log u ≤ 1 := by
    by_cases hu1 : 1 ≤ u
    · calc
        Real.log u ≤ Real.log (Real.exp 1) := Real.log_le_log hu (by linarith)
        _ = 1 := Real.log_exp 1
    · linarith [Real.log_nonpos hu.le (le_of_not_ge hu1)]
  exact mul_nonneg hu.le (sub_nonneg.mpr hlog_le)

private lemma one_le_prod_exp_sub_div {m : ℕ} {A : ℝ} (hA : 0 < A)
    (hmA : (m + 1 : ℝ) < Real.exp 1 * A) :
    1 ≤ ∏ i ∈ Finset.range (m + 1), (Real.exp 1 - (i : ℝ) / A) := by
  let f : ℝ → ℝ := fun s ↦ Real.log (Real.exp 1 - s)
  let b : ℝ := (m + 1 : ℝ) / A
  have hb0 : 0 < b := div_pos (by positivity) hA
  have hbe : b < Real.exp 1 := (div_lt_iff₀ hA).mpr hmA
  have hpos_term : ∀ i ∈ Finset.range (m + 1), 0 < Real.exp 1 - (i : ℝ) / A := fun i hi ↦ by
    have him : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hib : (i : ℝ) / A < b := div_lt_div_of_pos_right (by linarith) hA
    linarith
  have hmono : ∀ i ∈ Finset.range (m + 1),
      ∫ s in ((i : ℝ) / A)..(((i + 1 : ℕ) : ℝ) / A), f s ≤ (1 / A) * f ((i : ℝ) / A) := by
    intro i hi
    let aᵢ : ℝ := (i : ℝ) / A
    let bᵢ : ℝ := ((i + 1 : ℕ) : ℝ) / A
    have him1 : (i + 1 : ℕ) ≤ m + 1 := Finset.mem_range.mp hi
    have hab : aᵢ ≤ bᵢ := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hA.le
    have hbᵢ_le_b : bᵢ ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast him1) hA.le
    have hle_on : ∀ s ∈ Set.Icc aᵢ bᵢ, f s ≤ f aᵢ := fun s hs ↦ by
      have hus : 0 < Real.exp 1 - s := by linarith [hs.2]
      exact Real.log_le_log hus (by linarith [hs.1])
    calc
      ∫ s in aᵢ..bᵢ, f s ≤ ∫ _ in aᵢ..bᵢ, f aᵢ :=
        intervalIntegral.integral_mono_on hab
          (intervalIntegrable_log_exp_sub hab (hbᵢ_le_b.trans_lt hbe))
          intervalIntegrable_const hle_on
      _ = (bᵢ - aᵢ) * f aᵢ := by simp [smul_eq_mul]
      _ = (1 / A) * f aᵢ := by
        congr 1; dsimp only [aᵢ, bᵢ]; push_cast; field_simp [hA.ne']; ring
  have hsum_int :
      ∑ i ∈ Finset.range (m + 1), ∫ s in ((i : ℝ) / A)..(((i + 1 : ℕ) : ℝ) / A), f s =
        ∫ s in (0 : ℝ)..b, f s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (μ := MeasureTheory.volume) (a := fun i : ℕ ↦ (i : ℝ) / A) (f := f) (n := m + 1)
      fun k hk ↦ intervalIntegrable_log_exp_sub
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hA.le)
        ((div_le_div_of_nonneg_right (by exact_mod_cast hk) hA.le).trans_lt hbe)
    simpa [b] using h
  have hlog_sum : 0 ≤ ∑ i ∈ Finset.range (m + 1), f ((i : ℝ) / A) := by
    have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..b, f s := integral_log_exp_sub_nonneg hb0 hbe
    have h1 : ∫ s in (0 : ℝ)..b, f s ≤ (1 / A) * ∑ i ∈ Finset.range (m + 1), f ((i : ℝ) / A) := by
      rw [← hsum_int, Finset.mul_sum]
      exact Finset.sum_le_sum hmono
    have h2 : 0 ≤ (1 / A) * ∑ i ∈ Finset.range (m + 1), f ((i : ℝ) / A) := hint_nonneg.trans h1
    exact (mul_nonneg_iff_of_pos_left (one_div_pos.mpr hA)).mp h2
  have hexp_eq : Real.exp (∑ i ∈ Finset.range (m + 1), f ((i : ℝ) / A)) =
      ∏ i ∈ Finset.range (m + 1), (Real.exp 1 - (i : ℝ) / A) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i hi ↦ Real.exp_log (hpos_term i hi)
  rw [← hexp_eq]
  exact Real.one_le_exp hlog_sum

private lemma factorial_eq_prod_range_sub (m : ℕ) :
    ((m + 1).factorial : ℝ) = ∏ i ∈ Finset.range (m + 1), ((m + 1 : ℝ) - (i : ℝ)) := by
  have hprod_id : ∀ n : ℕ,
      ((n + 1).factorial : ℝ) = ∏ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ _ (n + 1), ← ih, Nat.factorial_succ (n + 1), Nat.cast_mul]
      ring
  have hrefl := Finset.prod_range_reflect (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ)) (m + 1)
  have hcongr : ∏ i ∈ Finset.range (m + 1), ((m + 1 - 1 - i + 1 : ℕ) : ℝ) =
      ∏ i ∈ Finset.range (m + 1), ((m + 1 : ℝ) - (i : ℝ)) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [show m + 1 - 1 - i + 1 = m + 1 - i by omega, Nat.cast_sub (by omega : i ≤ m + 1),
      Nat.cast_add, Nat.cast_one]
  rw [← hcongr, hrefl, hprod_id m]

/-- Falling-factorial lower bound: if $0 \le A$, $m + 1 \le x$, and $e A \le x$, then
$A^{m + 1} \le \prod_{i = 0}^{m} (x - i)$. -/
theorem pow_le_prod_range_sub {m : ℕ} {A x : ℝ} (hA : 0 ≤ A)
    (hxm : (m + 1 : ℝ) ≤ x) (hxA : Real.exp 1 * A ≤ x) :
    A ^ (m + 1) ≤ ∏ i ∈ Finset.range (m + 1), (x - (i : ℝ)) := by
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · rw [zero_pow (Nat.succ_ne_zero m)]
    refine Finset.prod_nonneg fun i hi ↦ ?_
    have him : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    linarith
  · by_cases hmA : Real.exp 1 * A ≤ (m + 1 : ℝ)
    · have hpow1 : Real.exp (m + 1) * A ^ (m + 1) ≤
          ((m + 1).factorial : ℝ) * Real.exp (m + 1) := by
        calc
          Real.exp (m + 1) * A ^ (m + 1) = (Real.exp 1) ^ (m + 1) * A ^ (m + 1) := by
            rw [← Real.exp_nat_mul]; simp
          _ = (Real.exp 1 * A) ^ (m + 1) := (mul_pow _ _ _).symm
          _ ≤ (m + 1 : ℝ) ^ (m + 1) := pow_le_pow_left₀ (by positivity) hmA (m + 1)
          _ ≤ ((m + 1).factorial : ℝ) * Real.exp (m + 1) := pow_succ_le_factorial_mul_exp m
      have hA_fac : A ^ (m + 1) ≤ ((m + 1).factorial : ℝ) := by
        have hexp_pos : 0 < Real.exp (m + 1) := Real.exp_pos _
        nlinarith
      have hprod_le : ∏ i ∈ Finset.range (m + 1), ((m + 1 : ℝ) - (i : ℝ)) ≤
          ∏ i ∈ Finset.range (m + 1), (x - (i : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i _ ↦ by linarith)
        have him : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        linarith
      rw [factorial_eq_prod_range_sub m] at hA_fac
      linarith
    · push Not at hmA
      have hprod1 : ∏ i ∈ Finset.range (m + 1), (A * (Real.exp 1 - (i : ℝ) / A)) ≤
          ∏ i ∈ Finset.range (m + 1), (x - (i : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i _ ↦ ?_)
        · have him : (i : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          have hsub_pos : 0 < Real.exp 1 - (i : ℝ) / A := by
            rw [sub_pos, div_lt_iff₀ hA_pos]; linarith
          positivity
        · have heq : A * (Real.exp 1 - (i : ℝ) / A) = Real.exp 1 * A - (i : ℝ) := by
            field_simp [hA_pos.ne']
          linarith
      have hprod2 : ∏ i ∈ Finset.range (m + 1), (A * (Real.exp 1 - (i : ℝ) / A)) =
          A ^ (m + 1) * ∏ i ∈ Finset.range (m + 1), (Real.exp 1 - (i : ℝ) / A) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have hge1 := one_le_prod_exp_sub_div hA_pos hmA
      have hA_pow_nonneg : 0 ≤ A ^ (m + 1) := pow_nonneg hA_pos.le _
      nlinarith

private lemma factorial_mul_choose_eq_prod_range (m lam : ℕ) (hlam : m ≤ lam) :
    ((m + 1).factorial : ℝ) * (Nat.choose (lam + 1) (m + 1) : ℝ) =
      ∏ i ∈ Finset.range (m + 1), ((lam : ℝ) + 1 - (i : ℝ)) := by
  have hdesc : (m + 1).factorial * Nat.choose (lam + 1) (m + 1) =
      ∏ i ∈ Finset.range (m + 1), (lam + 1 - i) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have hcast : (((m + 1).factorial * Nat.choose (lam + 1) (m + 1) : ℕ) : ℝ) =
      ((∏ i ∈ Finset.range (m + 1), (lam + 1 - i) : ℕ) : ℝ) := by exact_mod_cast hdesc
  rw [Nat.cast_mul, Nat.cast_prod] at hcast
  rw [hcast]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Nat.cast_sub (by omega : i ≤ lam + 1), Nat.cast_add, Nat.cast_one]

/-- Exponential volume-threshold lower bound for pyramid lattice counts:
if $e \cdot \bigl((m + 1) n / \mathrm{vol}\bigr)^{1/(m + 1)} \le \lambda$ with $\lambda \ge m$,
then $n < \mathrm{ehr}_{\mathrm{Pyr}(P)}(\lambda)$. -/
theorem ehrCount_pyramid_gt_of_ge_exp_root {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hne : P.Nonempty) (hconv : Convex ℝ P) (hbdd : Bornology.IsBounded P)
    (hrat : HasEhrhartRationalSeries P) {m : ℕ} (hdim : affineDim P = m)
    (hh_nonneg : ∀ j ≤ m, 0 ≤ (hStarPoly P).coeff j)
    {vol : ℝ} (hvol : 0 < vol)
    (hh_sum : (∑ j ∈ Finset.range (m + 1), (hStarPoly P).coeff j) =
      (m.factorial : ℝ) * vol)
    {n lam : ℕ} (hlam : m ≤ lam)
    (hthr : Real.exp 1 *
        (((m + 1 : ℝ) * (n : ℝ) / vol) ^ ((1 : ℝ) / ((m + 1 : ℝ)))) ≤ (lam : ℝ)) :
    n < ehrCount (pyramid P) lam := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [ehrCount_pyramid hne hconv hbdd lam, Finset.sum_range_succ', ehrCount_zero hne]
    exact Nat.succ_pos _
  · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hm1R : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    let B : ℝ := (m + 1 : ℝ) * (n : ℝ) / vol
    have hB : 0 < B := div_pos (mul_pos hm1R hnR) hvol
    let A : ℝ := B ^ ((1 : ℝ) / (m + 1 : ℝ))
    have hA : 0 < A := Real.rpow_pos_of_pos hB _
    have hA_pow : A ^ (m + 1) = B := by
      dsimp only [A]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le, Nat.cast_add_one,
        one_div_mul_cancel hm1R.ne', Real.rpow_one]
    have hprod := pow_le_prod_range_sub hA.le (by exact_mod_cast (by omega : m + 1 ≤ lam + 1))
      (by linarith : Real.exp 1 * A ≤ (lam : ℝ) + 1)
    rw [hA_pow, ← factorial_mul_choose_eq_prod_range m lam hlam, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one] at hprod
    have hn_le : (n : ℝ) ≤ (Nat.choose (lam + 1) (m + 1) : ℝ) * ((m.factorial : ℝ) * vol) := by
      dsimp only [B] at hprod
      rw [div_le_iff₀ hvol] at hprod
      have h1 : (m + 1 : ℝ) * (n : ℝ) ≤
          (m + 1 : ℝ) * ((Nat.choose (lam + 1) (m + 1) : ℝ) * ((m.factorial : ℝ) * vol)) := by
        linarith
      exact le_of_mul_le_mul_left h1 hm1R
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hc0 : (hStarPoly P).coeff 0 = 1 := by
        rw [hStarPoly_def, hdim, Polynomial.coeff_zero_eq_eval_zero, eval_zero_hStarPolyAt 0 hne]
      have hvol1 : vol = 1 := by
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, hc0, Nat.factorial_zero,
          Nat.cast_one, one_mul] at hh_sum
        exact hh_sum.symm
      have hge := ehrCount_pyramid_ge_choose_mul hne hconv hbdd hrat hdim hh_nonneg hh_sum hlam
      have hthr0 : Real.exp 1 * (n : ℝ) ≤ (lam : ℝ) := by
        simpa only [Nat.cast_zero, zero_add, one_mul, hvol1, div_one, one_div_one,
          Real.rpow_one] using hthr
      have hlam_ge : (n : ℝ) < (lam : ℝ) + 1 := by
        have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        have h1 : (n : ℝ) ≤ Real.exp 1 * (n : ℝ) := by nlinarith
        linarith
      have hltR : (n : ℝ) < (ehrCount (pyramid P) lam : ℝ) := by
        simp only [Nat.cast_zero, zero_add, Nat.choose_one_right, Nat.factorial_zero,
          one_mul, hvol1, Nat.cast_add_one] at hge
        linarith
      exact_mod_cast hltR
    · have hgt := ehrCount_pyramid_gt_choose_mul hne hconv hbdd hrat hm_pos hdim hh_nonneg hh_sum
        hlam
      exact_mod_cast lt_of_le_of_lt hn_le hgt

/-- Binomial-scaled volume-threshold lower bound for pyramid lattice counts:
if $e \cdot \bigl((m + 1) n \binom{m + r}{m + 1} / \mathrm{vol}\bigr)^{1/(m + 1)} \le \lambda$
with $\lambda \ge m$, then $n \binom{m + r}{m + 1} < \mathrm{ehr}_{\mathrm{Pyr}(P)}(\lambda)$. -/
theorem ehrCount_pyramid_gt_mul_choose {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hne : P.Nonempty) (hconv : Convex ℝ P) (hbdd : Bornology.IsBounded P)
    (hrat : HasEhrhartRationalSeries P) {m : ℕ} (hdim : affineDim P = m)
    (hh_nonneg : ∀ j ≤ m, 0 ≤ (hStarPoly P).coeff j)
    {vol : ℝ} (hvol : 0 < vol)
    (hh_sum : (∑ j ∈ Finset.range (m + 1), (hStarPoly P).coeff j) =
      (m.factorial : ℝ) * vol)
    {n r lam : ℕ} (hlam : m ≤ lam)
    (hthr : Real.exp 1 *
        (((m + 1 : ℝ) * ((n : ℝ) * (Nat.choose (m + r) (m + 1) : ℝ)) / vol) ^
          ((1 : ℝ) / ((m + 1 : ℝ)))) ≤ (lam : ℝ)) :
    n * Nat.choose (m + r) (m + 1) < ehrCount (pyramid P) lam := by
  refine ehrCount_pyramid_gt_of_ge_exp_root hne hconv hbdd hrat hdim hh_nonneg hvol hh_sum hlam ?_
  simpa only [Nat.cast_mul] using hthr

end ThresholdBounds

/-! ### Explicit example -/

section Examples

/-- Explicit computation on `Fin 1 → ℝ`: the unit-height pyramid over
$[0, 1] \subseteq \mathbb{R}^1$ has $\lambda$-th Ehrhart count
$(\lambda + 1)(\lambda + 2) / 2$ for every $\lambda \in \mathbb{N}$. -/
theorem unitInterval_ehrCount_pyramid (lam : ℕ) :
    ehrCount (pyramid {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}) lam =
      (lam + 1) * (lam + 2) / 2 := by
  let I : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  have hne : I.Nonempty := ⟨0, by simp [I]⟩
  have hconv : Convex ℝ I := fun x hx y hy a b ha hb hab ↦
    ⟨by dsimp [I] at hx hy ⊢; nlinarith [hx.1, hy.1],
     by dsimp [I] at hx hy ⊢; nlinarith [hx.2, hy.2]⟩
  have hbdd : Bornology.IsBounded I :=
    (Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)).mpr ⟨1, fun x hx ↦ by
      simp only [I, Set.mem_ofPred_eq] at hx
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i
      change |x 0| ≤ 1
      rw [abs_le]
      exact ⟨by linarith [hx.1], hx.2⟩⟩
  have hmem_I : ∀ (k : ℕ) (z : Fin 1 → ℤ),
      z ∈ latticeSet I k ↔ 0 ≤ z 0 ∧ z 0 ≤ (k : ℤ) := fun k z ↦ by
    rw [mem_latticeSet, Set.mem_smul_set]
    refine ⟨fun ⟨x, hx, hkx⟩ ↦ ?_, fun ⟨hz0, hzk⟩ ↦ ?_⟩
    · have h0 : (k : ℝ) * x 0 = (z 0 : ℝ) := congrFun hkx 0
      exact ⟨by exact_mod_cast (h0 ▸ mul_nonneg (Nat.cast_nonneg k) hx.1),
        by exact_mod_cast (h0 ▸ mul_le_of_le_one_right (Nat.cast_nonneg k) hx.2)⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · refine ⟨0, by simp [I], funext fun j ↦ ?_⟩
        fin_cases j; simp [show z 0 = 0 by omega]
      · have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
        refine ⟨fun _ ↦ (z 0 : ℝ) / (k : ℝ),
          ⟨div_nonneg (by exact_mod_cast hz0) hkR.le,
            (div_le_one hkR).mpr (by exact_mod_cast hzk)⟩,
          funext fun j ↦ ?_⟩
        fin_cases j
        change (k : ℝ) * ((z 0 : ℝ) / (k : ℝ)) = (z 0 : ℝ)
        exact mul_div_cancel₀ _ hkR.ne'
  have hcount : ∀ k : ℕ, ehrCount I k = k + 1 := fun k ↦ by
    have heq : latticeSet I k ≃ Fin (k + 1) :=
      { toFun := fun z ↦ ⟨(z.1 0).toNat, by have := (hmem_I k z.1).mp z.2; omega⟩
        invFun := fun i ↦ ⟨fun _ ↦ (i.val : ℤ), (hmem_I k _).mpr ⟨by omega, by omega⟩⟩
        left_inv := fun z ↦ Subtype.ext (funext fun j ↦ by
          fin_cases j; exact Int.toNat_of_nonneg ((hmem_I k z.1).mp z.2).1)
        right_inv := fun i ↦ by ext; simp }
    rw [ehrCount_def, ← Nat.card_coe_set_eq, Nat.card_congr heq, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [ehrCount_pyramid hne hconv hbdd lam]
  simp_rw [hcount]
  induction lam with
  | zero => simp
  | succ lam ih =>
    rw [Finset.sum_range_succ, ih]
    have hmul : 2 * ((lam + 1) * (lam + 2) / 2 + (lam + 1 + 1)) =
        (lam + 1 + 1) * (lam + 1 + 2) := by
      have hdvd : 2 ∣ (lam + 1) * (lam + 2) := Nat.even_mul_succ_self (lam + 1) |>.two_dvd
      rw [Nat.mul_add, Nat.mul_div_cancel' hdvd]
      ring
    omega

end Examples

end LatticePolytope
