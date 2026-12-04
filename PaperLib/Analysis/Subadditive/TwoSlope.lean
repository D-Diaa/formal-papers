module

public import PaperLib.Analysis.Subadditive.Basic
public import PaperLib.Analysis.Subadditive.PiecewiseAffine

/-!
# Two-Slope Piecewise Affine Decompositions and Two-Ray Subgroup Fill-In

This module develops the structural, measure-theoretic, and infimal-convolution theory of
one-dimensional two-slope piecewise affine functions on `ℝ`, building on
`PaperLib.Analysis.Subadditive.Basic` and `PaperLib.Analysis.Subadditive.PiecewiseAffine`:

1. **Two-slope piecewise affine functions (`IsTwoSlopeWith`, `IsTwoSlope`)**: locally finite closed
   interval covers on which `φ : ℝ → ℝ` is affine with slope in `{sPos, sNeg}` (`sNeg < sPos`),
   universe-polymorphic cover construction, knot-set adjacent-pair characterization, closure under
   positive scaling, affine drift addition, positive affine precomposition, simultaneous domain and
   range reflection, continuous pasting, and periodic extension, plus separation witnesses.
2. **Slope-length functionals and unique increment measure decomposition (`twoSlopePosLen`,
   `twoSlopeNegLen`)**: algebraic length and increment identities, endpoint additivity, finite
   two-slope interval partitions summing subinterval lengths, compact-interval characterization of
   `IsTwoSlope`, nonnegativity, Lipschitz-type directional slope bounds, and unique decomposition
   `(μ₁, μ₂) ∈ ℝ₊²` of increments on `[x, y]`.
3. **Two-ray sublinear gauges and subgroup fill-in preservation (`twoRaySublinear`,
   `twoRayFillInKnot`, `twoRayFillInKnotSet`)**: piecewise linear two-ray gauges on `ℝ`,
   unconditional positive homogeneity, exact sublinearity characterization `sNeg ≤ sPos`, explicit
   `min` formula and attainment on knot-set subgroups, and preservation of `IsKnotSet`,
   `IsTwoSlopeWith`, `IsTwoSlope`, and global `Subadditive` under `sublinearFillIn`.

## Main declarations

* `Subadditive.IsTwoSlopeWith`, `Subadditive.IsTwoSlope`, `Subadditive.IsTwoSlopeWith.of_cover`,
  `Subadditive.IsKnotSet.isTwoSlopeWith_iff`: two-slope piecewise affine predicates, cover
  constructor, and knot-set characterization.
* `Subadditive.IsTwoSlopeWith.smul_pos`, `Subadditive.IsTwoSlopeWith.add_affine`,
  `Subadditive.IsTwoSlopeWith.comp_affine_pos`, `Subadditive.IsTwoSlopeWith.const_sub_comp_sub`,
  `Subadditive.IsTwoSlopeWith.ite_le`, `Subadditive.IsTwoSlopeWith.of_periodic_eqOn_Icc`: structural
  closure operations.
* `Subadditive.twoSlopePosLen`, `Subadditive.twoSlopeNegLen`,
  `Subadditive.IsTwoSlopeWith.exists_partition_twoSlopeLen_eq_sum`,
  `Subadditive.isTwoSlope_iff_forall_Icc`,
  `Subadditive.IsTwoSlope.existsUnique_measure_decomposition`: slope-length functionals, compact
  interval partition characterization, and unique nonnegative increment decomposition.
* `Subadditive.twoRaySublinear`, `Subadditive.twoRaySublinear_mul_of_nonneg`,
  `Subadditive.twoRaySublinear_smul_of_nonneg`, `Subadditive.isSublinear_twoRaySublinear_iff`,
  `Subadditive.twoRayFillInKnot`, `Subadditive.twoRayFillInKnotSet`,
  `Subadditive.sublinearFillIn_twoRaySublinear_eq_min_on_Icc`,
  `Subadditive.isKnotSet_twoRayFillInKnotSet`,
  `Subadditive.isTwoSlopeWith_sublinearFillIn_twoRaySublinear`,
  `Subadditive.isTwoSlope_sublinearFillIn_zmultiples`,
  `Subadditive.subadditive_sublinearFillIn_zmultiples`: two-ray sublinear gauges, knot-set
  preservation, and two-slope / subadditive preservation under subgroup fill-in.
-/

public section

namespace Subadditive

open Set

/-! ### 1. Two-slope piecewise affine predicates, closure, and witnesses -/

section TwoSlopeClosure

/-- A function `φ : ℝ → ℝ` is two-slope piecewise affine with slopes `sNeg < sPos` and breakpoints
in `B ⊆ ℝ` if there is a locally finite closed-interval cover `ℝ = ⋃ j, [a j, b j]` with
`a j < b j` in `B` on each interval of which `φ` is affine with slope in `{sPos, sNeg}`. -/
def IsTwoSlopeWith (sPos sNeg : ℝ) (B : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  sNeg < sPos ∧ ∃ (ι : Type) (a b : ι → ℝ),
    (∀ j, a j < b j) ∧ (∀ j, a j ∈ B ∧ b j ∈ B) ∧ (⋃ j, Icc (a j) (b j)) = univ ∧
      (∀ K : Set ℝ, Bornology.IsBounded K → {j : ι | (Icc (a j) (b j) ∩ K).Nonempty}.Finite) ∧
      ∀ j, ∃ m c : ℝ, (m = sPos ∨ m = sNeg) ∧ ∀ x ∈ Icc (a j) (b j), φ x = m * x + c

/-- Definitional equality expanding `IsTwoSlopeWith sPos sNeg B φ`. -/
theorem isTwoSlopeWith_def (sPos sNeg : ℝ) (B : Set ℝ) (φ : ℝ → ℝ) :
    IsTwoSlopeWith sPos sNeg B φ = (sNeg < sPos ∧ ∃ (ι : Type) (a b : ι → ℝ),
      (∀ j, a j < b j) ∧ (∀ j, a j ∈ B ∧ b j ∈ B) ∧ (⋃ j, Icc (a j) (b j)) = univ ∧
        (∀ K : Set ℝ, Bornology.IsBounded K → {j : ι | (Icc (a j) (b j) ∩ K).Nonempty}.Finite) ∧
        ∀ j, ∃ m c : ℝ, (m = sPos ∨ m = sNeg) ∧ ∀ x ∈ Icc (a j) (b j), φ x = m * x + c) := by rfl

/-- Unfolding equivalence for `IsTwoSlopeWith sPos sNeg B φ`. -/
@[simp, grind =] theorem isTwoSlopeWith_iff {sPos sNeg : ℝ} {B : Set ℝ} {φ : ℝ → ℝ} :
    IsTwoSlopeWith sPos sNeg B φ ↔ sNeg < sPos ∧ ∃ (ι : Type) (a b : ι → ℝ),
      (∀ j, a j < b j) ∧ (∀ j, a j ∈ B ∧ b j ∈ B) ∧ (⋃ j, Icc (a j) (b j)) = univ ∧
        (∀ K : Set ℝ, Bornology.IsBounded K → {j : ι | (Icc (a j) (b j) ∩ K).Nonempty}.Finite) ∧
        ∀ j, ∃ m c : ℝ, (m = sPos ∨ m = sNeg) ∧ ∀ x ∈ Icc (a j) (b j), φ x = m * x + c := by rfl

/-- A function `φ : ℝ → ℝ` is two-slope piecewise affine with slopes `sNeg < sPos` if it satisfies
`IsTwoSlopeWith sPos sNeg B φ` for some breakpoint set `B ⊆ ℝ`. -/
def IsTwoSlope (sPos sNeg : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∃ B : Set ℝ, IsTwoSlopeWith sPos sNeg B φ

/-- Definitional equality expanding `IsTwoSlope sPos sNeg φ`. -/
theorem isTwoSlope_def (sPos sNeg : ℝ) (φ : ℝ → ℝ) :
    IsTwoSlope sPos sNeg φ = ∃ B : Set ℝ, IsTwoSlopeWith sPos sNeg B φ := by rfl

/-- Unfolding equivalence for `IsTwoSlope sPos sNeg φ`: existence of a breakpoint set `B` with
`IsTwoSlopeWith sPos sNeg B φ`. -/
@[simp, grind =] theorem isTwoSlope_iff {sPos sNeg : ℝ} {φ : ℝ → ℝ} :
    IsTwoSlope sPos sNeg φ ↔ ∃ B : Set ℝ, IsTwoSlopeWith sPos sNeg B φ := by rfl

/-- Strict slope inequality `sNeg < sPos` extracted from `IsTwoSlope sPos sNeg φ`. -/
theorem IsTwoSlope.lt {sPos sNeg : ℝ} {φ : ℝ → ℝ} (h : IsTwoSlope sPos sNeg φ) : sNeg < sPos := by
  rcases h with ⟨_, hB⟩; exact hB.1

/-- Forgetting the explicit breakpoint set `B` yields `IsTwoSlope sPos sNeg φ`. -/
theorem IsTwoSlopeWith.isTwoSlope {sPos sNeg : ℝ} {B : Set ℝ} {φ : ℝ → ℝ}
    (h : IsTwoSlopeWith sPos sNeg B φ) : IsTwoSlope sPos sNeg φ :=
  ⟨B, h⟩

/-- Every two-slope function with breakpoints in `B` is piecewise affine with breakpoints in `B`. -/
theorem IsTwoSlopeWith.isPiecewiseAffineWith {sPos sNeg : ℝ} {B : Set ℝ} {φ : ℝ → ℝ}
    (h : IsTwoSlopeWith sPos sNeg B φ) : IsPiecewiseAffineWith B φ := by
  rcases h with ⟨_, ι, a, b, hab, hB, hcov, hfin, haff⟩
  refine isPiecewiseAffineWith_iff.mpr ⟨ι, a, b, hab, hB, hcov, hfin, fun j ↦ ?_⟩
  rcases haff j with ⟨m, c, _, hmc⟩
  exact ⟨m, c, hmc⟩

/-- Every two-slope piecewise affine function is piecewise affine. -/
theorem IsTwoSlope.isPiecewiseAffine {sPos sNeg : ℝ} {φ : ℝ → ℝ}
    (h : IsTwoSlope sPos sNeg φ) : IsPiecewiseAffine φ := by
  rcases h with ⟨_, hB⟩
  exact hB.isPiecewiseAffineWith.isPiecewiseAffine

/-- Enlarging the breakpoint set `B₁ ⊆ B₂` preserves `IsTwoSlopeWith`. -/
theorem IsTwoSlopeWith.mono {sPos sNeg : ℝ} {B₁ B₂ : Set ℝ} {φ : ℝ → ℝ} (hsub : B₁ ⊆ B₂)
    (h : IsTwoSlopeWith sPos sNeg B₁ φ) : IsTwoSlopeWith sPos sNeg B₂ φ := by
  rcases h with ⟨hs, ι, a, b, hab, hB, hcov, hfin, haff⟩
  exact ⟨hs, ι, a, b, hab, fun j ↦ ⟨hsub (hB j).1, hsub (hB j).2⟩, hcov, hfin, haff⟩

/-- On any interval `[x, y]` whose open interior `(x, y)` is disjoint from `B`, a function
satisfying `IsTwoSlopeWith sPos sNeg B φ` is affine with slope in `{sPos, sNeg}`. -/
theorem IsTwoSlopeWith.exists_two_slope_on_Icc_of_disjoint_Ioo {sPos sNeg : ℝ} {B : Set ℝ}
    {φ : ℝ → ℝ} (h : IsTwoSlopeWith sPos sNeg B φ) {x y : ℝ} (hdisj : Disjoint (Ioo x y) B) :
    ∃ m c : ℝ, (m = sPos ∨ m = sNeg) ∧ ∀ r ∈ Icc x y, φ r = m * r + c := by
  rcases h with ⟨_, ι, a, b, _, hB, hcov, _, haff⟩
  rcases mem_iUnion.mp (hcov.symm ▸ mem_univ ((x + y) / 2)) with ⟨j, haj, hbj⟩
  have hax : a j ≤ x := le_of_not_gt fun hlt ↦ disjoint_left.mp hdisj ⟨hlt, by linarith⟩ (hB j).1
  have hyb : y ≤ b j := le_of_not_gt fun hlt ↦ disjoint_left.mp hdisj ⟨by linarith, hlt⟩ (hB j).2
  rcases haff j with ⟨m, c, hm, hmc⟩
  exact ⟨m, c, hm, fun r hr ↦ hmc r ⟨hax.trans hr.1, hr.2.trans hyb⟩⟩

/-- Every `IsTwoSlopeWith sPos sNeg B φ` refines to a knot set `U ⊆ B`. -/
theorem IsTwoSlopeWith.exists_isKnotSet_subset {sPos sNeg : ℝ} {B : Set ℝ} {φ : ℝ → ℝ}
    (h : IsTwoSlopeWith sPos sNeg B φ) :
    ∃ U : Set ℝ, U ⊆ B ∧ IsKnotSet U ∧ IsTwoSlopeWith sPos sNeg U φ := by
  rcases h with ⟨hs, ι, a, b, hab, hB, hcov, hfin, haff⟩
  exact ⟨range a ∪ range b,
    fun _ hx ↦ hx.elim (fun ⟨j, hj⟩ ↦ hj ▸ (hB j).1) (fun ⟨j, hj⟩ ↦ hj ▸ (hB j).2),
    isKnotSet_range_union_of_cover hab hcov hfin, hs, ι, a, b, hab,
    fun j ↦ ⟨Or.inl ⟨j, rfl⟩, Or.inr ⟨j, rfl⟩⟩, hcov, hfin, haff⟩

/-- On a knot set `U`, `IsTwoSlopeWith sPos sNeg U φ` holds if and only if `sNeg < sPos` and `φ`
is affine with slope in `{sPos, sNeg}` on `[a, b]` for every adjacent pair `(a, b)` of `U`. -/
theorem IsKnotSet.isTwoSlopeWith_iff {sPos sNeg : ℝ} {U : Set ℝ} (hU : IsKnotSet U) {φ : ℝ → ℝ} :
    IsTwoSlopeWith sPos sNeg U φ ↔
      sNeg < sPos ∧ ∀ a b : ℝ, IsAdjacentPair U a b →
        ∃ m c : ℝ, (m = sPos ∨ m = sNeg) ∧ ∀ x ∈ Icc a b, φ x = m * x + c := by
  refine ⟨fun h ↦ ⟨h.1, fun a b hab ↦
    h.exists_two_slope_on_Icc_of_disjoint_Ioo (isAdjacentPair_iff.mp hab).2.2.2⟩,
    fun ⟨hs, h⟩ ↦ ?_⟩
  let ι : Type := {p : ℝ × ℝ // IsAdjacentPair U p.1 p.2}
  refine ⟨hs, ι, fun p ↦ p.1.1, fun p ↦ p.1.2,
    fun p ↦ (isAdjacentPair_iff.mp p.2).1,
    fun p ↦ ⟨(isAdjacentPair_iff.mp p.2).2.1, (isAdjacentPair_iff.mp p.2).2.2.1⟩, ?_,
    fun K hK ↦ ((hU.finite_adjacentPair_inter_isBounded hK).preimage
      Subtype.val_injective.injOn).subset fun p hp ↦ ⟨p.2, hp⟩, fun p ↦ h p.1.1 p.1.2 p.2⟩
  refine eq_univ_iff_forall.mpr fun x ↦ ?_
  rcases hU.exists_isAdjacentPair_mem_Icc x with ⟨a, b, hab, hx⟩
  exact mem_iUnion.mpr ⟨⟨(a, b), hab⟩, hx⟩

/-- Universe-polymorphic constructor for `IsTwoSlopeWith` from a locally finite closed-interval
cover indexed by `ι : Type*`. -/
theorem IsTwoSlopeWith.of_cover {ι : Type*} {sPos sNeg : ℝ} {B : Set ℝ} {φ : ℝ → ℝ} {a b : ι → ℝ}
    (hs : sNeg < sPos) (hab : ∀ j, a j < b j) (hB : ∀ j, a j ∈ B ∧ b j ∈ B)
    (hcov : (⋃ j, Icc (a j) (b j)) = univ)
    (hfin : ∀ K : Set ℝ, Bornology.IsBounded K → {j : ι | (Icc (a j) (b j) ∩ K).Nonempty}.Finite)
    (haff : ∀ j, ∃ m c : ℝ, (m = sPos ∨ m = sNeg) ∧ ∀ x ∈ Icc (a j) (b j), φ x = m * x + c) :
    IsTwoSlopeWith sPos sNeg B φ := by
  have hU := isKnotSet_range_union_of_cover hab hcov hfin
  have hUB : range a ∪ range b ⊆ B :=
    fun _ hx ↦ hx.elim (fun ⟨j, hj⟩ ↦ hj ▸ (hB j).1) (fun ⟨j, hj⟩ ↦ hj ▸ (hB j).2)
  refine IsTwoSlopeWith.mono hUB (hU.isTwoSlopeWith_iff.mpr ⟨hs, fun u₁ u₂ hu ↦ ?_⟩)
  obtain ⟨hu_lt, _, _, hdisj⟩ := isAdjacentPair_iff.mp hu
  rcases mem_iUnion.mp (hcov.symm ▸ mem_univ ((u₁ + u₂) / 2)) with ⟨j, hj⟩
  have hax : a j ≤ u₁ := le_of_not_gt fun hlt ↦
    disjoint_left.mp hdisj ⟨hlt, by linarith [hj.1, hu_lt]⟩ (Or.inl ⟨j, rfl⟩)
  have hyb : u₂ ≤ b j := le_of_not_gt fun hlt ↦
    disjoint_left.mp hdisj ⟨by linarith [hj.2, hu_lt], hlt⟩ (Or.inr ⟨j, rfl⟩)
  rcases haff j with ⟨m, c, hm, hmc⟩
  exact ⟨m, c, hm, fun x hx ↦ hmc x ⟨hax.trans hx.1, hx.2.trans hyb⟩⟩

/-- Scaling a two-slope function on `B` by `r > 0` scales its slopes to `r * sPos` and
`r * sNeg`. -/
theorem IsTwoSlopeWith.smul_pos {sPos sNeg r : ℝ} (hr : 0 < r) {B : Set ℝ} {φ : ℝ → ℝ}
    (h : IsTwoSlopeWith sPos sNeg B φ) : IsTwoSlopeWith (r * sPos) (r * sNeg) B (r • φ) := by
  rcases h with ⟨hs, ι, a, b, hab, hB, hcov, hfin, haff⟩
  refine ⟨mul_lt_mul_of_pos_left hs hr, ι, a, b, hab, hB, hcov, hfin, fun j ↦ ?_⟩
  rcases haff j with ⟨m, c, hm, hmc⟩
  refine ⟨r * m, r * c, hm.imp (congr_arg (r * ·)) (congr_arg (r * ·)), fun x hx ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hmc x hx]; ring

/-- Scaling a two-slope function by `r > 0` scales its slopes to `r * sPos` and `r * sNeg`. -/
theorem IsTwoSlope.smul_pos {sPos sNeg r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    (h : IsTwoSlope sPos sNeg φ) : IsTwoSlope (r * sPos) (r * sNeg) (r • φ) := by
  rcases h with ⟨B, hB⟩; exact ⟨B, hB.smul_pos hr⟩

/-- Adding an affine drift `x ↦ α * x + d` shifts slopes to `sPos + α` and `sNeg + α` on `B`. -/
theorem IsTwoSlopeWith.add_affine {sPos sNeg : ℝ} {B : Set ℝ} {φ : ℝ → ℝ}
    (h : IsTwoSlopeWith sPos sNeg B φ) (α d : ℝ) :
    IsTwoSlopeWith (sPos + α) (sNeg + α) B (fun x ↦ φ x + α * x + d) := by
  rcases h with ⟨hs, ι, a, b, hab, hB, hcov, hfin, haff⟩
  refine ⟨by linarith, ι, a, b, hab, hB, hcov, hfin, fun j ↦ ?_⟩
  rcases haff j with ⟨m, c, hm, hmc⟩
  refine ⟨m + α, c + d, hm.imp (congr_arg (· + α)) (congr_arg (· + α)), fun x hx ↦ ?_⟩
  dsimp only; rw [hmc x hx]; ring

/-- Adding an affine drift `x ↦ α * x + d` shifts slopes of a two-slope function by `α`. -/
theorem IsTwoSlope.add_affine {sPos sNeg : ℝ} {φ : ℝ → ℝ}
    (h : IsTwoSlope sPos sNeg φ) (α d : ℝ) :
    IsTwoSlope (sPos + α) (sNeg + α) (fun x ↦ φ x + α * x + d) := by
  rcases h with ⟨B, hB⟩; exact ⟨B, hB.add_affine α d⟩

/-- Precomposing with `x ↦ α * x + d` (`α > 0`) scales slopes by `α` and pulls breakpoints back. -/
theorem IsTwoSlopeWith.comp_affine_pos {sPos sNeg α : ℝ} (hα : 0 < α) {B : Set ℝ} {φ : ℝ → ℝ}
    (h : IsTwoSlopeWith sPos sNeg B φ) (d : ℝ) :
    IsTwoSlopeWith (α * sPos) (α * sNeg) ((fun x ↦ α * x + d) ⁻¹' B)
      (fun x ↦ φ (α * x + d)) := by
  rcases h with ⟨hs, ι, a, b, hab, hB, hcov, hfin, haff⟩
  let a' : ι → ℝ := fun j ↦ (a j - d) / α
  let b' : ι → ℝ := fun j ↦ (b j - d) / α
  have hmap : ∀ j x, x ∈ Icc (a' j) (b' j) ↔ α * x + d ∈ Icc (a j) (b j) := fun j x ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [(div_le_iff₀ hα).mp h1], by linarith [(le_div_iff₀ hα).mp h2]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(div_le_iff₀ hα).mpr (by linarith), (le_div_iff₀ hα).mpr (by linarith)⟩⟩
  refine ⟨mul_lt_mul_of_pos_left hs hα, ι, a', b',
    fun j ↦ (div_lt_div_iff_of_pos_right hα).mpr (by linarith [hab j]), fun j ↦ ?_,
    eq_univ_iff_forall.mpr fun x ↦ ?_, fun K hK ↦ ?_, fun j ↦ ?_⟩
  · dsimp only [a', b']
    have ha_eq : α * ((a j - d) / α) + d = a j := by field_simp [hα.ne']; ring
    have hb_eq : α * ((b j - d) / α) + d = b j := by field_simp [hα.ne']; ring
    rw [mem_preimage, mem_preimage, ha_eq, hb_eq]; exact hB j
  · rcases mem_iUnion.mp (hcov.symm ▸ mem_univ (α * x + d)) with ⟨j, hj⟩
    exact mem_iUnion.mpr ⟨j, (hmap j x).mpr hj⟩
  · rcases K.eq_empty_or_nonempty with rfl | _
    · simp
    · refine (hfin (Icc (α * sInf K + d) (α * sSup K + d))
        (Metric.isBounded_Icc _ _)).subset fun j ⟨x, hxI, hxK⟩ ↦ ?_
      have hx_bd := hK.subset_Icc_sInf_sSup hxK
      exact ⟨α * x + d, (hmap j x).mp hxI, by nlinarith [hx_bd.1], by nlinarith [hx_bd.2]⟩
  · rcases haff j with ⟨m, c, hm, hmc⟩
    refine ⟨α * m, m * d + c, hm.imp (congr_arg (α * ·)) (congr_arg (α * ·)), fun x hx ↦ ?_⟩
    dsimp only; rw [hmc (α * x + d) ((hmap j x).mp hx)]; ring

/-- Precomposing with `x ↦ α * x + d` (`α > 0`) scales slopes of a two-slope function by `α`. -/
theorem IsTwoSlope.comp_affine_pos {sPos sNeg α : ℝ} (hα : 0 < α) {φ : ℝ → ℝ}
    (h : IsTwoSlope sPos sNeg φ) (d : ℝ) :
    IsTwoSlope (α * sPos) (α * sNeg) (fun x ↦ φ (α * x + d)) := by
  rcases h with ⟨_, hB⟩; exact ⟨_, hB.comp_affine_pos hα d⟩

/-- Simultaneous domain reflection `x ↦ d - x` and range reflection `y ↦ c - y` preserves slopes
`sPos, sNeg` and pulls breakpoints back along `x ↦ d - x`. -/
theorem IsTwoSlopeWith.const_sub_comp_sub {sPos sNeg : ℝ} {B : Set ℝ} {φ : ℝ → ℝ}
    (h : IsTwoSlopeWith sPos sNeg B φ) (c d : ℝ) :
    IsTwoSlopeWith sPos sNeg ((fun x ↦ d - x) ⁻¹' B) (fun x ↦ c - φ (d - x)) := by
  rcases h with ⟨hs, ι, a, b, hab, hB, hcov, hfin, haff⟩
  let a' : ι → ℝ := fun j ↦ d - b j
  let b' : ι → ℝ := fun j ↦ d - a j
  have hmap : ∀ j x, x ∈ Icc (a' j) (b' j) ↔ d - x ∈ Icc (a j) (b j) := fun j x ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by dsimp [b'] at h2; linarith, by dsimp [a'] at h1; linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by dsimp [a']; linarith, by dsimp [b']; linarith⟩⟩
  refine ⟨hs, ι, a', b', fun j ↦ by dsimp [a', b']; linarith [hab j],
    fun j ↦ by simp only [a', b', mem_preimage, sub_sub_cancel]; exact ⟨(hB j).2, (hB j).1⟩,
    eq_univ_iff_forall.mpr fun x ↦ ?_, fun K hK ↦ ?_, fun j ↦ ?_⟩
  · rcases mem_iUnion.mp (hcov.symm ▸ mem_univ (d - x)) with ⟨j, hj⟩
    exact mem_iUnion.mpr ⟨j, (hmap j x).mpr hj⟩
  · rcases K.eq_empty_or_nonempty with rfl | _
    · simp
    · refine (hfin (Icc (d - sSup K) (d - sInf K))
        (Metric.isBounded_Icc _ _)).subset fun j ⟨x, hxI, hxK⟩ ↦ ?_
      have hx_bd := hK.subset_Icc_sInf_sSup hxK
      exact ⟨d - x, (hmap j x).mp hxI, by linarith [hx_bd.2], by linarith [hx_bd.1]⟩
  · rcases haff j with ⟨m, c₀, hm, hmc⟩
    refine ⟨m, c - m * d - c₀, hm, fun x hx ↦ ?_⟩
    dsimp only; rw [hmc (d - x) ((hmap j x).mp hx)]; ring

/-- Simultaneous domain and range reflection `x ↦ c - φ (d - x)` preserves `IsTwoSlope`. -/
theorem IsTwoSlope.const_sub_comp_sub {sPos sNeg : ℝ} {φ : ℝ → ℝ}
    (h : IsTwoSlope sPos sNeg φ) (c d : ℝ) :
    IsTwoSlope sPos sNeg (fun x ↦ c - φ (d - x)) := by
  rcases h with ⟨_, hB⟩; exact ⟨_, hB.const_sub_comp_sub c d⟩

end TwoSlopeClosure

section TwoSlopePastingAndWitnesses

/-- Continuous pasting at `x = c` preserves `IsTwoSlopeWith` on `insert c (B₁ ∪ B₂)` when
`φ c = ψ c`. -/
theorem IsTwoSlopeWith.ite_le {sPos sNeg : ℝ} {B₁ B₂ : Set ℝ} {φ ψ : ℝ → ℝ} {c : ℝ}
    (hφ : IsTwoSlopeWith sPos sNeg B₁ φ) (hψ : IsTwoSlopeWith sPos sNeg B₂ ψ) (hc : φ c = ψ c) :
    IsTwoSlopeWith sPos sNeg (insert c (B₁ ∪ B₂)) (fun x ↦ if x ≤ c then φ x else ψ x) := by
  rcases hφ.exists_isKnotSet_subset with ⟨U₁, hU₁B, hU₁, hφ'⟩
  rcases hψ.exists_isKnotSet_subset with ⟨U₂, hU₂B, hU₂, hψ'⟩
  have hUB : insert c (U₁ ∪ U₂) ⊆ insert c (B₁ ∪ B₂) :=
    insert_subset_insert (union_subset_union hU₁B hU₂B)
  refine IsTwoSlopeWith.mono hUB (((hU₁.union hU₂).insert c).isTwoSlopeWith_iff.mpr
    ⟨hφ.1, fun a b hab ↦ ?_⟩)
  obtain ⟨_, _, _, hdisj⟩ := isAdjacentPair_iff.mp hab
  have hc_not : c ∉ Ioo a b := fun hm ↦ disjoint_left.mp hdisj hm (mem_insert c _)
  rcases le_or_gt b c with hbc | hcb
  · rcases hφ'.exists_two_slope_on_Icc_of_disjoint_Ioo (hdisj.mono_right
      (subset_union_left.trans (subset_insert c _))) with ⟨m₀, c₀, hm₀, h₀⟩
    refine ⟨m₀, c₀, hm₀, fun x hx ↦ ?_⟩
    have hxc : x ≤ c := hx.2.trans hbc
    simp only [hxc, ↓reduceIte, h₀ x hx]
  · have hca : c ≤ a := le_of_not_gt fun hac ↦ hc_not ⟨hac, hcb⟩
    rcases hψ'.exists_two_slope_on_Icc_of_disjoint_Ioo (hdisj.mono_right
      (subset_union_right.trans (subset_insert c _))) with ⟨m₀, c₀, hm₀, h₀⟩
    refine ⟨m₀, c₀, hm₀, fun x hx ↦ ?_⟩
    split_ifs with hxc
    · obtain rfl : x = c := le_antisymm hxc (hca.trans hx.1)
      exact hc.trans (h₀ x hx)
    · exact h₀ x hx

/-- Continuous pasting at `x = c` preserves `IsTwoSlope` when `φ c = ψ c`. -/
theorem IsTwoSlope.ite_le {sPos sNeg : ℝ} {φ ψ : ℝ → ℝ} {c : ℝ}
    (hφ : IsTwoSlope sPos sNeg φ) (hψ : IsTwoSlope sPos sNeg ψ) (hc : φ c = ψ c) :
    IsTwoSlope sPos sNeg (fun x ↦ if x ≤ c then φ x else ψ x) := by
  rcases hφ with ⟨_, h₁⟩; rcases hψ with ⟨_, h₂⟩; exact ⟨_, h₁.ite_le h₂ hc⟩

/-- Any `T`-periodic function (`T > 0`) agreeing on `[0, T]` with a two-slope function on `B` has
breakpoints in `((B ∩ [0, T]) ∪ {0, T}) + ℤ * T`. -/
theorem IsTwoSlopeWith.of_periodic_eqOn_Icc {sPos sNeg : ℝ} {B : Set ℝ} {φ ψ : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic ψ T) (hφ : IsTwoSlopeWith sPos sNeg B φ)
    (heq : EqOn ψ φ (Icc 0 T)) :
    IsTwoSlopeWith sPos sNeg
      {x : ℝ | ∃ u ∈ (B ∩ Icc 0 T) ∪ ({0, T} : Set ℝ), ∃ k : ℤ, x = u + (k : ℝ) * T} ψ := by
  rcases hφ.exists_isKnotSet_subset with ⟨U, hUB, hU, hφ'⟩
  obtain ⟨hU_fin, _, _⟩ := isKnotSet_iff.mp hU
  have hF_fin : ((U ∩ Icc 0 T) ∪ ({0, T} : Set ℝ)).Finite :=
    (hU_fin (Icc 0 T) (Metric.isBounded_Icc 0 T)).union ((finite_singleton T).insert 0)
  have hUT := isKnotSet_periodic_finite hF_fin ⟨0, Or.inr (Or.inl rfl)⟩ hT
  have hsub_B : {x : ℝ | ∃ u ∈ (U ∩ Icc 0 T) ∪ ({0, T} : Set ℝ), ∃ k : ℤ, x = u + (k : ℝ) * T} ⊆
      {x : ℝ | ∃ u ∈ (B ∩ Icc 0 T) ∪ ({0, T} : Set ℝ), ∃ k : ℤ, x = u + (k : ℝ) * T} := by
    rintro _ ⟨u, hu, k, rfl⟩
    exact ⟨u, hu.imp (fun h ↦ ⟨hUB h.1, h.2⟩) id, k, rfl⟩
  refine IsTwoSlopeWith.mono hsub_B (hUT.isTwoSlopeWith_iff.mpr ⟨hφ.1, fun a b hab ↦ ?_⟩)
  rcases periodic_knot_subinterval_of_isAdjacentPair hT hab with ⟨k, ha0, hb0, hdisj⟩
  rcases hφ'.exists_two_slope_on_Icc_of_disjoint_Ioo hdisj with ⟨m, c, hm, hmc⟩
  refine ⟨m, c - m * ((k : ℝ) * T), hm, fun x hx ↦ ?_⟩
  have hx_sub : x - (k : ℝ) * T ∈ Icc 0 T :=
    ⟨by linarith [hx.1, ha0.1], by linarith [hx.2, hb0.2]⟩
  have hsh : ψ x = ψ (x - (k : ℝ) * T) := by
    simpa only [zsmul_eq_mul, sub_add_cancel] using hper.zsmul k (x - (k : ℝ) * T)
  rw [hsh, heq hx_sub, hmc (x - (k : ℝ) * T) ⟨by linarith [hx.1], by linarith [hx.2]⟩]; ring

/-- Any `T`-periodic function (`T > 0`) agreeing on `[0, T]` with a two-slope function is two-slope
with the same slopes. -/
theorem IsTwoSlope.of_periodic_eqOn_Icc {sPos sNeg : ℝ} {φ ψ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic ψ T) (hφ : IsTwoSlope sPos sNeg φ) (heq : EqOn ψ φ (Icc 0 T)) :
    IsTwoSlope sPos sNeg ψ := by
  rcases hφ with ⟨_, hB⟩; exact ⟨_, hB.of_periodic_eqOn_Icc hT hper heq⟩

/-- Absolute value on `ℝ` satisfies `IsTwoSlopeWith 1 (-1)` with breakpoints in `ℤ`. -/
theorem isTwoSlopeWith_abs : IsTwoSlopeWith 1 (-1) (range (Int.cast : ℤ → ℝ)) abs := by
  refine isKnotSet_range_int.isTwoSlopeWith_iff.mpr ⟨by norm_num, fun a b hab ↦ ?_⟩
  obtain ⟨_, _, _, hdisj⟩ := isAdjacentPair_iff.mp hab
  have h0_not : (0 : ℝ) ∉ Ioo a b := fun hm ↦ disjoint_left.mp hdisj hm ⟨0, Int.cast_zero⟩
  rcases le_or_gt b 0 with hb0 | h0b
  · refine ⟨-1, 0, Or.inr rfl, fun x hx ↦ ?_⟩; rw [abs_of_nonpos (hx.2.trans hb0)]; ring
  · have h0a : 0 ≤ a := le_of_not_gt fun ha0 ↦ h0_not ⟨ha0, h0b⟩
    refine ⟨1, 0, Or.inl rfl, fun x hx ↦ ?_⟩; rw [abs_of_nonneg (h0a.trans hx.1)]; ring

/-- Absolute value on `ℝ` is two-slope piecewise affine with slopes `1` and `-1`. -/
theorem isTwoSlope_abs : IsTwoSlope 1 (-1) abs := isTwoSlopeWith_abs.isTwoSlope

/-- For any slopes `sPos, sNeg ∈ ℝ`, `x ↦ x ^ 2` fails `IsTwoSlope sPos sNeg`. -/
theorem not_isTwoSlope_sq (sPos sNeg : ℝ) : ¬ IsTwoSlope sPos sNeg (fun x : ℝ ↦ x ^ 2) :=
  fun h ↦ not_isPiecewiseAffine_sq h.isPiecewiseAffine

/-- For any `sPos, sNeg ∈ ℝ` and `B ⊆ ℝ`, `x ↦ x ^ 2` fails `IsTwoSlopeWith sPos sNeg B`. -/
theorem not_isTwoSlopeWith_sq (sPos sNeg : ℝ) (B : Set ℝ) :
    ¬ IsTwoSlopeWith sPos sNeg B (fun x : ℝ ↦ x ^ 2) :=
  fun h ↦ not_isTwoSlope_sq sPos sNeg h.isTwoSlope

/-- The constant zero function on `ℝ` fails `IsTwoSlope 1 (-1)`. -/
theorem not_isTwoSlope_zero : ¬ IsTwoSlope 1 (-1) (fun _ : ℝ ↦ 0) := by
  rintro ⟨_, _, ι, a, b, hab, _, hcov, _, haff⟩
  rcases mem_iUnion.mp (hcov.symm ▸ mem_univ (0 : ℝ)) with ⟨j, _⟩
  rcases haff j with ⟨m, c, hm, hmc⟩
  have hlt := hab j
  have hm0 : m * (b j - a j) = 0 := by
    linarith [hmc (a j) ⟨le_rfl, hlt.le⟩, hmc (b j) ⟨hlt.le, le_rfl⟩]
  have hm_eq : m = 0 := (mul_eq_zero.mp hm0).resolve_right (sub_ne_zero.mpr hlt.ne')
  rcases hm with rfl | rfl <;> norm_num at hm_eq

/-- For every `B ⊆ ℝ`, the constant zero function fails `IsTwoSlopeWith 1 (-1) B`. -/
theorem not_isTwoSlopeWith_zero (B : Set ℝ) : ¬ IsTwoSlopeWith 1 (-1) B (fun _ : ℝ ↦ 0) :=
  fun h ↦ not_isTwoSlope_zero h.isTwoSlope

end TwoSlopePastingAndWitnesses

/-! ### 2. Slope-length functionals, interval partitions, and measure decomposition -/

section TwoSlopeMeasure

/-- Positive-slope measure `((φ y - φ x) - sNeg * (y - x)) / (sPos - sNeg)` of `φ` on `[x, y]`. -/
noncomputable def twoSlopePosLen (sPos sNeg : ℝ) (φ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ((φ y - φ x) - sNeg * (y - x)) / (sPos - sNeg)

/-- Evaluation formula for `twoSlopePosLen sPos sNeg φ x y`. -/
theorem twoSlopePosLen_def (sPos sNeg : ℝ) (φ : ℝ → ℝ) (x y : ℝ) :
    twoSlopePosLen sPos sNeg φ x y = ((φ y - φ x) - sNeg * (y - x)) / (sPos - sNeg) := by rfl

/-- The positive-slope measure `twoSlopePosLen` vanishes on every degenerate interval `[x, x]`. -/
@[simp, grind =] theorem twoSlopePosLen_self (sPos sNeg : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    twoSlopePosLen sPos sNeg φ x x = 0 := by simp [twoSlopePosLen]

/-- Negative-slope measure `(sPos * (y - x) - (φ y - φ x)) / (sPos - sNeg)` of `φ` on `[x, y]`. -/
noncomputable def twoSlopeNegLen (sPos sNeg : ℝ) (φ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (sPos * (y - x) - (φ y - φ x)) / (sPos - sNeg)

/-- Evaluation formula for `twoSlopeNegLen sPos sNeg φ x y`. -/
theorem twoSlopeNegLen_def (sPos sNeg : ℝ) (φ : ℝ → ℝ) (x y : ℝ) :
    twoSlopeNegLen sPos sNeg φ x y = (sPos * (y - x) - (φ y - φ x)) / (sPos - sNeg) := by rfl

/-- The negative-slope measure `twoSlopeNegLen` vanishes on every degenerate interval `[x, x]`. -/
@[simp, grind =] theorem twoSlopeNegLen_self (sPos sNeg : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    twoSlopeNegLen sPos sNeg φ x x = 0 := by simp [twoSlopeNegLen]

/-- For `sNeg < sPos`, the positive-slope and negative-slope measures on `[x, y]` sum to `y - x`. -/
theorem twoSlopePosLen_add_twoSlopeNegLen {sPos sNeg : ℝ} (hs : sNeg < sPos) (φ : ℝ → ℝ)
    (x y : ℝ) : twoSlopePosLen sPos sNeg φ x y + twoSlopeNegLen sPos sNeg φ x y = y - x := by
  have hne : sPos - sNeg ≠ 0 := sub_ne_zero.mpr hs.ne'
  rw [twoSlopePosLen_def, twoSlopeNegLen_def]; field_simp [hne]; ring

/-- For `sNeg < sPos`, the slope-weighted sum of `twoSlopePosLen` and `twoSlopeNegLen` on `[x, y]`
equals `φ y - φ x`. -/
theorem sPos_mul_twoSlopePosLen_add_sNeg_mul_twoSlopeNegLen {sPos sNeg : ℝ} (hs : sNeg < sPos)
    (φ : ℝ → ℝ) (x y : ℝ) :
    sPos * twoSlopePosLen sPos sNeg φ x y + sNeg * twoSlopeNegLen sPos sNeg φ x y =
      φ y - φ x := by
  have hne : sPos - sNeg ≠ 0 := sub_ne_zero.mpr hs.ne'
  rw [twoSlopePosLen_def, twoSlopeNegLen_def]; field_simp [hne]; ring

/-- Endpoint additivity of `twoSlopePosLen` across `x, y, z ∈ ℝ`. -/
theorem twoSlopePosLen_add_adjacent (sPos sNeg : ℝ) (φ : ℝ → ℝ) (x y z : ℝ) :
    twoSlopePosLen sPos sNeg φ x y + twoSlopePosLen sPos sNeg φ y z =
      twoSlopePosLen sPos sNeg φ x z := by
  rw [twoSlopePosLen_def, twoSlopePosLen_def, twoSlopePosLen_def]; ring

/-- Endpoint additivity of `twoSlopeNegLen` across `x, y, z ∈ ℝ`. -/
theorem twoSlopeNegLen_add_adjacent (sPos sNeg : ℝ) (φ : ℝ → ℝ) (x y z : ℝ) :
    twoSlopeNegLen sPos sNeg φ x y + twoSlopeNegLen sPos sNeg φ y z =
      twoSlopeNegLen sPos sNeg φ x z := by
  rw [twoSlopeNegLen_def, twoSlopeNegLen_def, twoSlopeNegLen_def]; ring

/-- Uniqueness of `μ₁ = twoSlopePosLen` from `μ₁ + μ₂ = y - x` and
`φ y - φ x = sPos * μ₁ + sNeg * μ₂` (`sNeg < sPos`). -/
theorem eq_twoSlopePosLen_of_sum_eq {sPos sNeg : ℝ} (hs : sNeg < sPos) {φ : ℝ → ℝ}
    {x y μ₁ μ₂ : ℝ} (hlen : μ₁ + μ₂ = y - x) (hinc : φ y - φ x = sPos * μ₁ + sNeg * μ₂) :
    μ₁ = twoSlopePosLen sPos sNeg φ x y := by
  rw [twoSlopePosLen_def, eq_div_iff (sub_ne_zero.mpr hs.ne'), hinc, ← hlen]; ring

/-- Uniqueness of `μ₂ = twoSlopeNegLen` from `μ₁ + μ₂ = y - x` and
`φ y - φ x = sPos * μ₁ + sNeg * μ₂` (`sNeg < sPos`). -/
theorem eq_twoSlopeNegLen_of_sum_eq {sPos sNeg : ℝ} (hs : sNeg < sPos) {φ : ℝ → ℝ}
    {x y μ₁ μ₂ : ℝ} (hlen : μ₁ + μ₂ = y - x) (hinc : φ y - φ x = sPos * μ₁ + sNeg * μ₂) :
    μ₂ = twoSlopeNegLen sPos sNeg φ x y := by
  rw [twoSlopeNegLen_def, eq_div_iff (sub_ne_zero.mpr hs.ne'), hinc, ← hlen]; ring

/-- If `φ` satisfies `IsTwoSlopeWith sPos sNeg B φ` and `x < y`, then `[x, y]` admits a finite
partition `x = t 0 < ... < t k = y` (`0 < k`) into affine pieces of slope in `{sPos, sNeg}` whose
subinterval lengths sum to `twoSlopePosLen` and `twoSlopeNegLen`. -/
theorem IsTwoSlopeWith.exists_partition_twoSlopeLen_eq_sum {sPos sNeg : ℝ} {B : Set ℝ}
    {φ : ℝ → ℝ} (hφ : IsTwoSlopeWith sPos sNeg B φ) {x y : ℝ} (hxy : x < y) :
    ∃ (k : ℕ) (t : ℕ → ℝ), 0 < k ∧ t 0 = x ∧ t k = y ∧
      (∀ i < k, t i < t (i + 1) ∧
        ∃ m c : ℝ, (m = sPos ∨ m = sNeg) ∧ ∀ r ∈ Icc (t i) (t (i + 1)), φ r = m * r + c) ∧
      twoSlopePosLen sPos sNeg φ x y =
        (∑ i ∈ Finset.range k,
          if (φ (t (i + 1)) - φ (t i)) / (t (i + 1) - t i) = sPos then t (i + 1) - t i else 0) ∧
      twoSlopeNegLen sPos sNeg φ x y =
        ∑ i ∈ Finset.range k,
          if (φ (t (i + 1)) - φ (t i)) / (t (i + 1) - t i) = sNeg then t (i + 1) - t i else 0 := by
  rcases hφ.exists_isKnotSet_subset with ⟨U, _, hU, hUφ⟩
  obtain ⟨hU_fin, _, _⟩ := isKnotSet_iff.mp hU
  have hs : sNeg < sPos := hφ.1
  have hne_s : sPos - sNeg ≠ 0 := sub_ne_zero.mpr hs.ne'
  have h_one : ∀ {a b : ℝ}, a < b → Disjoint (Ioo a b) U →
      twoSlopePosLen sPos sNeg φ a b =
        (if (φ b - φ a) / (b - a) = sPos then b - a else 0) ∧
      twoSlopeNegLen sPos sNeg φ a b =
        (if (φ b - φ a) / (b - a) = sNeg then b - a else 0) := fun {a b} hab hd ↦ by
    rcases hUφ.exists_two_slope_on_Icc_of_disjoint_Ioo hd with ⟨m, c, hm, hmc⟩
    have hinc : φ b - φ a = m * (b - a) := by
      rw [hmc b ⟨hab.le, le_rfl⟩, hmc a ⟨le_rfl, hab.le⟩]; ring
    rw [hinc, mul_div_cancel_right₀ m (sub_ne_zero.mpr hab.ne')]
    rcases hm with hm_eq | hm_eq
    · have hp : twoSlopePosLen sPos sNeg φ a b = b - a := by
        rw [twoSlopePosLen_def, hinc, hm_eq]; field_simp [hne_s]
      have hng : twoSlopeNegLen sPos sNeg φ a b = 0 := by
        rw [twoSlopeNegLen_def, hinc, hm_eq]; field_simp [hne_s]; ring
      simp only [hm_eq, ↓reduceIte, hs.ne', hp, hng]; exact ⟨trivial, trivial⟩
    · have hp : twoSlopePosLen sPos sNeg φ a b = 0 := by
        rw [twoSlopePosLen_def, hinc, hm_eq]; field_simp [hne_s]; ring
      have hng : twoSlopeNegLen sPos sNeg φ a b = b - a := by
        rw [twoSlopeNegLen_def, hinc, hm_eq]; field_simp [hne_s]
      simp only [hm_eq, hs.ne, ↓reduceIte, hp, hng]; exact ⟨trivial, trivial⟩
  let hU_xy := hU_fin (Ioo x y) (Metric.isBounded_Ioo x y)
  generalize hn : hU_xy.toFinset.card = n
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    rcases Finset.eq_empty_or_nonempty hU_xy.toFinset with hemp | hne_set
    · have hdisj : Disjoint (Ioo x y) U := disjoint_left.mpr fun z hz hzU ↦
        Finset.notMem_empty z (hemp ▸ hU_xy.mem_toFinset.mpr ⟨hzU, hz⟩)
      obtain ⟨hp, hng⟩ := h_one hxy hdisj
      refine ⟨1, fun i ↦ if i = 0 then x else y, Nat.zero_lt_one, rfl, rfl,
        fun i hi ↦ ?_, ?_, ?_⟩
      · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        exact ⟨hxy, hUφ.exists_two_slope_on_Icc_of_disjoint_Ioo hdisj⟩
      · simpa only [Finset.sum_range_one, zero_add, one_ne_zero, ↓reduceIte] using hp
      · simpa only [Finset.sum_range_one, zero_add, one_ne_zero, ↓reduceIte] using hng
    · let z := hU_xy.toFinset.min' hne_set
      have hz := hU_xy.mem_toFinset.mp (Finset.min'_mem _ hne_set)
      have hdisj_xz : Disjoint (Ioo x z) U := disjoint_left.mpr fun w hw hwU ↦
        not_lt_of_ge (Finset.min'_le _ w
          (hU_xy.mem_toFinset.mpr ⟨hwU, hw.1, hw.2.trans hz.2.2⟩)) hw.2
      have hcard_zy : (hU_fin (Ioo z y) (Metric.isBounded_Ioo z y)).toFinset.card < n := by
        rw [← hn]
        refine Finset.card_lt_card ⟨fun w hw ↦ ?_, fun hsub ↦ ?_⟩
        · have hw' := (hU_fin (Ioo z y) (Metric.isBounded_Ioo z y)).mem_toFinset.mp hw
          exact hU_xy.mem_toFinset.mpr ⟨hw'.1, hz.2.1.trans hw'.2.1, hw'.2.2⟩
        · exact lt_irrefl z (((hU_fin (Ioo z y) (Metric.isBounded_Ioo z y)).mem_toFinset.mp
            (hsub (Finset.min'_mem _ hne_set))).2.1)
      obtain ⟨k, t, hk, ht0, htk, ht_step, hp_zy, hng_zy⟩ := ih _ hcard_zy hz.2.2 rfl
      obtain ⟨hp_xz, hng_xz⟩ := h_one hz.2.1 hdisj_xz
      let t' : ℕ → ℝ := fun | 0 => x | i + 1 => t i
      refine ⟨k + 1, t', Nat.succ_pos k, rfl, htk, ?_, ?_, ?_⟩
      · rintro (_ | i) hi
        · dsimp only [t']; rw [ht0]
          exact ⟨hz.2.1, hUφ.exists_two_slope_on_Icc_of_disjoint_Ioo hdisj_xz⟩
        · exact ht_step i (Nat.lt_of_succ_lt_succ hi)
      · rw [← twoSlopePosLen_add_adjacent sPos sNeg φ x z y, Finset.sum_range_succ', add_comm]
        simp only [t', ht0]; dsimp only [z]; rw [hp_zy, hp_xz]
      · rw [← twoSlopeNegLen_add_adjacent sPos sNeg φ x z y, Finset.sum_range_succ', add_comm]
        simp only [t', ht0]; dsimp only [z]; rw [hng_zy, hng_xz]

end TwoSlopeMeasure

section TwoSlopeCompactCharacterization

/-- `IsTwoSlope sPos sNeg φ` holds if and only if `sNeg < sPos` and every compact interval `[x, y]`
(`x < y`) admits a finite partition into nondegenerate subintervals on each of which `φ` is affine
with slope in `{sPos, sNeg}`. -/
theorem isTwoSlope_iff_forall_Icc {sPos sNeg : ℝ} {φ : ℝ → ℝ} :
    IsTwoSlope sPos sNeg φ ↔ sNeg < sPos ∧ ∀ x y : ℝ, x < y →
      ∃ (k : ℕ) (t : ℕ → ℝ), 0 < k ∧ t 0 = x ∧ t k = y ∧
        ∀ i < k, t i < t (i + 1) ∧ ∃ m c : ℝ, (m = sPos ∨ m = sNeg) ∧
          ∀ r ∈ Icc (t i) (t (i + 1)), φ r = m * r + c := by
  refine ⟨fun ⟨_, hB⟩ ↦ ⟨hB.1, fun x y hxy ↦ ?_⟩, fun ⟨hs, h⟩ ↦ ?_⟩
  · obtain ⟨k, t, hk, ht0, htk, hstep, _, _⟩ := hB.exists_partition_twoSlopeLen_eq_sum hxy
    exact ⟨k, t, hk, ht0, htk, hstep⟩
  · classical
    have hZ : ∀ z : ℤ, (z : ℝ) < ((z + 1 : ℤ) : ℝ) := fun z ↦ Int.cast_lt.mpr (Int.lt_succ z)
    choose k t hk ht0 htk hstep using fun z : ℤ ↦ h z (z + 1 : ℤ) (hZ z)
    have hmono : ∀ (z : ℤ) {i j : ℕ}, i ≤ j → j ≤ k z → t z i ≤ t z j := by
      intro z i j hij
      induction j with
      | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; exact fun _ ↦ le_rfl
      | succ m ih =>
        intro hmk
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hmk)).trans (hstep z m hmk).1.le
    have hcov_z : ∀ (z : ℤ) (n : ℕ), 0 < n → n ≤ k z →
        Icc (t z 0) (t z n) ⊆ ⋃ i : Fin (k z), Icc (t z i) (t z (i + 1)) := by
      intro z n
      induction n with
      | zero => exact fun h0 ↦ False.elim (lt_irrefl 0 h0)
      | succ m ih =>
        intro _ hmk r ⟨hr0, hr1⟩
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
        · exact mem_iUnion.mpr ⟨⟨0, hmk⟩, hr0, hr1⟩
        · rcases le_total r (t z m) with hrm | hmr
          · exact ih hm_pos (Nat.le_of_succ_le hmk) ⟨hr0, hrm⟩
          · exact mem_iUnion.mpr ⟨⟨m, hmk⟩, hmr, hr1⟩
    let ι : Type := Σ z : ℤ, Fin (k z)
    refine ⟨univ, hs, ι, fun p ↦ t p.1 p.2, fun p ↦ t p.1 (p.2 + 1),
      fun p ↦ (hstep p.1 p.2 p.2.isLt).1, fun _ ↦ ⟨trivial, trivial⟩, ?_, ?_,
      fun p ↦ (hstep p.1 p.2 p.2.isLt).2⟩
    · refine eq_univ_iff_forall.mpr fun x ↦ ?_
      let z : ℤ := ⌊x⌋
      have hx_mem : x ∈ Icc (t z 0) (t z (k z)) := by
        rw [ht0 z, htk z]; push_cast; exact ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
      rcases mem_iUnion.mp (hcov_z z (k z) (hk z) le_rfl hx_mem) with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨⟨z, i⟩, hi⟩
    · intro K hK
      rcases K.eq_empty_or_nonempty with rfl | _
      · simp
      · let S : Finset ℤ := Finset.Icc (⌊sInf K⌋ - 1) ⌈sSup K⌉
        refine (S.sigma fun z ↦ (Finset.univ : Finset (Fin (k z)))).finite_toSet.subset ?_
        rintro ⟨z, i⟩ ⟨x, ⟨hxi1, hxi2⟩, hxK⟩
        have hx_bd := hK.subset_Icc_sInf_sSup hxK
        have hz0 : (z : ℝ) ≤ x := by linarith [ht0 z, hmono z (Nat.zero_le (i : ℕ)) i.isLt.le]
        have hz1 : x ≤ ((z + 1 : ℤ) : ℝ) := by
          linarith [htk z, hmono z (Nat.succ_le_of_lt i.isLt) le_rfl]
        have hfl : ⌊sInf K⌋ ≤ z + 1 := Int.cast_le.mp ((Int.floor_le _).trans (hx_bd.1.trans hz1))
        have hlo : ⌊sInf K⌋ - 1 ≤ z := by omega
        have hcl : z ≤ ⌈sSup K⌉ := Int.cast_le.mp ((hz0.trans hx_bd.2).trans (Int.le_ceil _))
        exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr
          ⟨Finset.mem_Icc.mpr ⟨hlo, hcl⟩, Finset.mem_univ i⟩)

/-- For `IsTwoSlope sPos sNeg φ` and `x ≤ y`, `0 ≤ twoSlopePosLen sPos sNeg φ x y`. -/
theorem IsTwoSlope.twoSlopePosLen_nonneg {sPos sNeg : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTwoSlope sPos sNeg φ) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ twoSlopePosLen sPos sNeg φ x y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · rcases hφ with ⟨_, hB⟩
    obtain ⟨k, t, _, _, _, ht, hp, _⟩ := hB.exists_partition_twoSlopeLen_eq_sum hlt
    rw [hp]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    split_ifs
    · exact sub_nonneg.mpr (ht i (Finset.mem_range.mp hi)).1.le
    · exact le_rfl

/-- For `IsTwoSlope sPos sNeg φ` and `x ≤ y`, `0 ≤ twoSlopeNegLen sPos sNeg φ x y`. -/
theorem IsTwoSlope.twoSlopeNegLen_nonneg {sPos sNeg : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTwoSlope sPos sNeg φ) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ twoSlopeNegLen sPos sNeg φ x y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · rcases hφ with ⟨_, hB⟩
    obtain ⟨k, t, _, _, _, ht, _, hng⟩ := hB.exists_partition_twoSlopeLen_eq_sum hlt
    rw [hng]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    split_ifs
    · exact sub_nonneg.mpr (ht i (Finset.mem_range.mp hi)).1.le
    · exact le_rfl

/-- Lower increment bound `sNeg * (y - x) ≤ φ y - φ x` for `IsTwoSlope sPos sNeg φ` (`x ≤ y`). -/
theorem IsTwoSlope.sNeg_mul_sub_le_sub {sPos sNeg : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTwoSlope sPos sNeg φ) {x y : ℝ} (hxy : x ≤ y) :
    sNeg * (y - x) ≤ φ y - φ x := by
  have hp := mul_nonneg (sub_nonneg.mpr hφ.lt.le) (hφ.twoSlopePosLen_nonneg hxy)
  rw [← sPos_mul_twoSlopePosLen_add_sNeg_mul_twoSlopeNegLen hφ.lt φ x y,
    ← twoSlopePosLen_add_twoSlopeNegLen hφ.lt φ x y]
  linarith

/-- Upper increment bound `φ y - φ x ≤ sPos * (y - x)` for `IsTwoSlope sPos sNeg φ` (`x ≤ y`). -/
theorem IsTwoSlope.sub_le_sPos_mul_sub {sPos sNeg : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTwoSlope sPos sNeg φ) {x y : ℝ} (hxy : x ≤ y) :
    φ y - φ x ≤ sPos * (y - x) := by
  have hn := mul_nonneg (sub_nonneg.mpr hφ.lt.le) (hφ.twoSlopeNegLen_nonneg hxy)
  rw [← sPos_mul_twoSlopePosLen_add_sNeg_mul_twoSlopeNegLen hφ.lt φ x y,
    ← twoSlopePosLen_add_twoSlopeNegLen hφ.lt φ x y]
  linarith

/-- Unique nonnegative increment decomposition for `IsTwoSlope sPos sNeg φ` (`x ≤ y`). -/
theorem IsTwoSlope.existsUnique_measure_decomposition {sPos sNeg : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTwoSlope sPos sNeg φ) {x y : ℝ} (hxy : x ≤ y) :
    ∃! μ : ℝ × ℝ, 0 ≤ μ.1 ∧ 0 ≤ μ.2 ∧ μ.1 + μ.2 = y - x ∧
      φ y - φ x = sPos * μ.1 + sNeg * μ.2 :=
  ⟨(twoSlopePosLen sPos sNeg φ x y, twoSlopeNegLen sPos sNeg φ x y),
    ⟨hφ.twoSlopePosLen_nonneg hxy, hφ.twoSlopeNegLen_nonneg hxy,
      twoSlopePosLen_add_twoSlopeNegLen hφ.lt φ x y,
      (sPos_mul_twoSlopePosLen_add_sNeg_mul_twoSlopeNegLen hφ.lt φ x y).symm⟩,
    fun ⟨_, _⟩ ⟨_, _, hlen, hinc⟩ ↦ Prod.ext (eq_twoSlopePosLen_of_sum_eq hφ.lt hlen hinc)
      (eq_twoSlopeNegLen_of_sum_eq hφ.lt hlen hinc)⟩

end TwoSlopeCompactCharacterization

/-! ### 3. Two-ray sublinear gauges and subgroup fill-in preservation -/

section TwoRaySublinearFillIn

/-- One-dimensional two-ray gauge `g(r) = sPos * r` (`0 ≤ r`), `sNeg * r` (`r < 0`). -/
noncomputable def twoRaySublinear (sPos sNeg r : ℝ) : ℝ :=
  if 0 ≤ r then sPos * r else sNeg * r

/-- Evaluation formula for `twoRaySublinear sPos sNeg r`. -/
theorem twoRaySublinear_def (sPos sNeg r : ℝ) :
    twoRaySublinear sPos sNeg r = if 0 ≤ r then sPos * r else sNeg * r := by rfl

/-- The two-ray gauge `twoRaySublinear sPos sNeg` vanishes at `0`. -/
@[simp, grind =] theorem twoRaySublinear_zero (sPos sNeg : ℝ) :
    twoRaySublinear sPos sNeg 0 = 0 := by simp [twoRaySublinear]

/-- Evaluation of `twoRaySublinear` on `[0, ∞)`. -/
theorem twoRaySublinear_of_nonneg {sPos sNeg r : ℝ} (hr : 0 ≤ r) :
    twoRaySublinear sPos sNeg r = sPos * r := by simp [twoRaySublinear, hr]

/-- Evaluation of `twoRaySublinear` on `(-∞, 0]`. -/
theorem twoRaySublinear_of_nonpos {sPos sNeg r : ℝ} (hr : r ≤ 0) :
    twoRaySublinear sPos sNeg r = sNeg * r := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp [twoRaySublinear]
  · simp [twoRaySublinear, not_le_of_gt hlt]

/-- When `sNeg ≤ sPos`, `twoRaySublinear sPos sNeg r = max (sPos * r) (sNeg * r)`. -/
theorem twoRaySublinear_eq_max {sPos sNeg : ℝ} (hs : sNeg ≤ sPos) (r : ℝ) :
    twoRaySublinear sPos sNeg r = max (sPos * r) (sNeg * r) := by
  rcases le_or_gt 0 r with hr | hr
  · rw [twoRaySublinear_of_nonneg hr, max_eq_left (mul_le_mul_of_nonneg_right hs hr)]
  · rw [twoRaySublinear_of_nonpos hr.le, max_eq_right (mul_le_mul_of_nonpos_right hs hr.le)]

/-- For all `sPos sNeg : ℝ` and `0 ≤ c`, `twoRaySublinear sPos sNeg` is positively homogeneous of
degree one with respect to multiplication: `twoRaySublinear sPos sNeg (c * r) =
c * twoRaySublinear sPos sNeg r`. -/
theorem twoRaySublinear_mul_of_nonneg (sPos sNeg : ℝ) {c : ℝ} (hc : 0 ≤ c) (r : ℝ) :
    twoRaySublinear sPos sNeg (c * r) = c * twoRaySublinear sPos sNeg r := by
  rcases le_or_gt 0 r with hr | hr
  · rw [twoRaySublinear_of_nonneg (mul_nonneg hc hr), twoRaySublinear_of_nonneg hr]
    ring
  · rw [twoRaySublinear_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hr.le),
      twoRaySublinear_of_nonpos hr.le]
    ring

/-- For all `sPos sNeg : ℝ` and `0 ≤ c`, `twoRaySublinear sPos sNeg` is positively homogeneous of
degree one with respect to scalar multiplication: `twoRaySublinear sPos sNeg (c • r) =
c * twoRaySublinear sPos sNeg r`. -/
theorem twoRaySublinear_smul_of_nonneg (sPos sNeg : ℝ) {c : ℝ} (hc : 0 ≤ c) (r : ℝ) :
    twoRaySublinear sPos sNeg (c • r) = c * twoRaySublinear sPos sNeg r := by
  rw [smul_eq_mul, twoRaySublinear_mul_of_nonneg sPos sNeg hc r]

/-- `twoRaySublinear sPos sNeg` is sublinear on `ℝ` if and only if `sNeg ≤ sPos`. -/
theorem isSublinear_twoRaySublinear_iff {sPos sNeg : ℝ} :
    IsSublinear (twoRaySublinear sPos sNeg) ↔ sNeg ≤ sPos := by
  refine ⟨fun h ↦ ?_, fun hs ↦ isSublinear_iff.mpr
    ⟨fun x y ↦ ?_, fun c x hc ↦ twoRaySublinear_smul_of_nonneg sPos sNeg hc x⟩⟩
  · have h0 := h.subadditive 1 (-1)
    have hn1 : (-1 : ℝ) ≤ 0 := by norm_num
    rw [add_neg_cancel, h.map_zero, twoRaySublinear_of_nonneg zero_le_one,
      twoRaySublinear_of_nonpos hn1] at h0
    linarith
  · rw [twoRaySublinear_eq_max hs (x + y), twoRaySublinear_eq_max hs x,
      twoRaySublinear_eq_max hs y]
    exact max_le
      (by linarith [le_max_left (sPos * x) (sNeg * x), le_max_left (sPos * y) (sNeg * y)])
      (by linarith [le_max_right (sPos * x) (sNeg * x), le_max_right (sPos * y) (sNeg * y)])

/-- Interior crossing knot `(φ b - φ a + sPos * a - sNeg * b) / (sPos - sNeg)` on `[a, b]`. -/
noncomputable def twoRayFillInKnot (sPos sNeg : ℝ) (φ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (φ b - φ a + sPos * a - sNeg * b) / (sPos - sNeg)

/-- Evaluation formula for `twoRayFillInKnot sPos sNeg φ a b`. -/
@[simp, grind =] theorem twoRayFillInKnot_apply (sPos sNeg : ℝ) (φ : ℝ → ℝ) (a b : ℝ) :
    twoRayFillInKnot sPos sNeg φ a b = (φ b - φ a + sPos * a - sNeg * b) / (sPos - sNeg) := by rfl

/-- Augmented knot set `U ∪ {twoRayFillInKnot sPos sNeg φ a b | IsAdjacentPair U a b}`. -/
def twoRayFillInKnotSet (sPos sNeg : ℝ) (U : Set ℝ) (φ : ℝ → ℝ) : Set ℝ :=
  U ∪ {x : ℝ | ∃ a b : ℝ, IsAdjacentPair U a b ∧ x = twoRayFillInKnot sPos sNeg φ a b}

/-- Definitional set formula for `twoRayFillInKnotSet sPos sNeg U φ`. -/
theorem twoRayFillInKnotSet_def (sPos sNeg : ℝ) (U : Set ℝ) (φ : ℝ → ℝ) :
    twoRayFillInKnotSet sPos sNeg U φ =
      U ∪ {x : ℝ | ∃ a b : ℝ, IsAdjacentPair U a b ∧ x = twoRayFillInKnot sPos sNeg φ a b} := by rfl

/-- Membership characterization of `twoRayFillInKnotSet sPos sNeg U φ`: either in `U` or an
interior crossing knot of an adjacent pair of `U`. -/
@[simp, grind =] theorem mem_twoRayFillInKnotSet_iff {sPos sNeg : ℝ} {U : Set ℝ} {φ : ℝ → ℝ}
    {x : ℝ} :
    x ∈ twoRayFillInKnotSet sPos sNeg U φ ↔
      x ∈ U ∨ ∃ a b : ℝ, IsAdjacentPair U a b ∧ x = twoRayFillInKnot sPos sNeg φ a b := by rfl

/-- On any adjacent pair `[a, b]` of `U ≤ ℝ` (`sNeg ≤ sPos`), `sublinearFillIn` with
`twoRaySublinear` equals `min (φ a + sPos * (r - a)) (φ b + sNeg * (r - b))`. -/
theorem sublinearFillIn_twoRaySublinear_eq_min_on_Icc {U : AddSubgroup ℝ} {sPos sNeg : ℝ}
    (hs : sNeg ≤ sPos) {φ : ℝ → ℝ} (hφ : ∀ u ∈ U, ∀ v ∈ U, φ (u + v) ≤ φ u + φ v)
    (hφg : ∀ u ∈ U, φ u ≤ twoRaySublinear sPos sNeg u) {a b r : ℝ}
    (hab : IsAdjacentPair (U : Set ℝ) a b) (hr : r ∈ Icc a b) :
    sublinearFillIn (U : Set ℝ) φ (twoRaySublinear sPos sNeg) r =
      min (φ a + sPos * (r - a)) (φ b + sNeg * (r - b)) := by
  obtain ⟨_, haU, hbU, hdisj⟩ := isAdjacentPair_iff.mp hab
  have hg_sub := (isSublinear_twoRaySublinear_iff.mpr hs).subadditive
  have hbd := bddBelow_image_sublinearFillIn hφ hg_sub hφg r
  rw [sublinearFillIn_apply]
  refine le_antisymm (le_min ?_ ?_) (le_csInf (nonempty_image_sublinearFillIn U φ _ r) ?_)
  · have hle := csInf_le hbd ⟨a, haU, rfl⟩
    dsimp only at hle
    rwa [twoRaySublinear_of_nonneg (sub_nonneg.mpr hr.1)] at hle
  · have hle := csInf_le hbd ⟨b, hbU, rfl⟩
    dsimp only at hle
    rwa [twoRaySublinear_of_nonpos (sub_nonpos.mpr hr.2)] at hle
  · rintro _ ⟨u, hu, rfl⟩
    dsimp only
    have hua_or_bu : u ≤ a ∨ b ≤ u := by
      by_contra hneg
      push Not at hneg
      exact disjoint_left.mp hdisj hneg hu
    rcases hua_or_bu with hua | hbu
    · have hau : a - u ∈ U := U.sub_mem haU hu
      have h1 : φ a ≤ φ u + φ (a - u) := by simpa only [add_sub_cancel] using hφ u hu (a - u) hau
      have h2 : φ (a - u) ≤ sPos * (a - u) := by
        simpa only [twoRaySublinear_of_nonneg (sub_nonneg.mpr hua)] using hφg (a - u) hau
      rw [twoRaySublinear_of_nonneg (sub_nonneg.mpr (hua.trans hr.1))]
      exact (min_le_left _ _).trans (by linarith)
    · have hbuU : b - u ∈ U := U.sub_mem hbU hu
      have h1 : φ b ≤ φ u + φ (b - u) := by simpa only [add_sub_cancel] using hφ u hu (b - u) hbuU
      have h2 : φ (b - u) ≤ sNeg * (b - u) := by
        simpa only [twoRaySublinear_of_nonpos (sub_nonpos.mpr hbu)] using hφg (b - u) hbuU
      rw [twoRaySublinear_of_nonpos (sub_nonpos.mpr (hr.2.trans hbu))]
      exact (min_le_right _ _).trans (by linarith)

/-- When `U ≤ ℝ` is a knot set and `sNeg ≤ sPos`, the infimum defining `sublinearFillIn` with
`twoRaySublinear` is attained at an element of `U` for every `r ∈ ℝ`. -/
theorem IsKnotSet.exists_mem_eq_sublinearFillIn_twoRaySublinear {U : AddSubgroup ℝ}
    (hU : IsKnotSet (U : Set ℝ)) {sPos sNeg : ℝ} (hs : sNeg ≤ sPos) {φ : ℝ → ℝ}
    (hφ : ∀ u ∈ U, ∀ v ∈ U, φ (u + v) ≤ φ u + φ v)
    (hφg : ∀ u ∈ U, φ u ≤ twoRaySublinear sPos sNeg u) (r : ℝ) :
    ∃ u ∈ U, φ u + twoRaySublinear sPos sNeg (r - u) =
      sublinearFillIn (U : Set ℝ) φ (twoRaySublinear sPos sNeg) r := by
  obtain ⟨a, b, hab, hr⟩ := hU.exists_isAdjacentPair_mem_Icc r
  obtain ⟨_, haU, hbU, _⟩ := isAdjacentPair_iff.mp hab
  rw [sublinearFillIn_twoRaySublinear_eq_min_on_Icc hs hφ hφg hab hr]
  rcases min_cases (φ a + sPos * (r - a)) (φ b + sNeg * (r - b)) with ⟨hm, _⟩ | ⟨hm, _⟩
  · exact ⟨a, haU, by rw [twoRaySublinear_of_nonneg (sub_nonneg.mpr hr.1), hm]⟩
  · exact ⟨b, hbU, by rw [twoRaySublinear_of_nonpos (sub_nonpos.mpr hr.2), hm]⟩

/-- Under subgroup subadditivity of `φ` on `U ≤ ℝ`, `φ ≤ twoRaySublinear sPos sNeg` on `U`, and
`sNeg < sPos`, the crossing knot `twoRayFillInKnot sPos sNeg φ a b` of any adjacent pair `(a, b)`
of `U` lies in `[a, b]`. -/
theorem twoRayFillInKnot_mem_Icc {U : AddSubgroup ℝ} {sPos sNeg : ℝ} (hs : sNeg < sPos)
    {φ : ℝ → ℝ} (hφ : ∀ u ∈ U, ∀ v ∈ U, φ (u + v) ≤ φ u + φ v)
    (hφg : ∀ u ∈ U, φ u ≤ twoRaySublinear sPos sNeg u) {a b : ℝ}
    (hab : IsAdjacentPair (U : Set ℝ) a b) :
    twoRayFillInKnot sPos sNeg φ a b ∈ Icc a b := by
  obtain ⟨hab_lt, haU, hbU, _⟩ := isAdjacentPair_iff.mp hab
  have h1 : φ b - φ a ≤ sPos * (b - a) := by
    have hsub := hφ a haU (b - a) (U.sub_mem hbU haU)
    rw [add_sub_cancel] at hsub
    have hg1 := hφg (b - a) (U.sub_mem hbU haU)
    rw [twoRaySublinear_of_nonneg (sub_nonneg.mpr hab_lt.le)] at hg1
    linarith
  have h2 : sNeg * (b - a) ≤ φ b - φ a := by
    have hsub := hφ b hbU (a - b) (U.sub_mem haU hbU)
    rw [add_sub_cancel] at hsub
    have hg2 := hφg (a - b) (U.sub_mem haU hbU)
    rw [twoRaySublinear_of_nonpos (sub_nonpos.mpr hab_lt.le)] at hg2
    linarith
  have hs_pos : 0 < sPos - sNeg := sub_pos.mpr hs
  rw [twoRayFillInKnot_apply]
  exact ⟨(le_div_iff₀ hs_pos).mpr (by linarith), (div_le_iff₀ hs_pos).mpr (by linarith)⟩

/-- When `U ≤ ℝ` is a knot set, `sNeg < sPos`, and `φ` is subadditive on `U` with
`φ ≤ twoRaySublinear sPos sNeg` on `U`, the augmented breakpoint set
`twoRayFillInKnotSet sPos sNeg (U : Set ℝ) φ` is a knot set. -/
theorem isKnotSet_twoRayFillInKnotSet {U : AddSubgroup ℝ} (hU : IsKnotSet (U : Set ℝ))
    {sPos sNeg : ℝ} (hs : sNeg < sPos) {φ : ℝ → ℝ}
    (hφ : ∀ u ∈ U, ∀ v ∈ U, φ (u + v) ≤ φ u + φ v)
    (hφg : ∀ u ∈ U, φ u ≤ twoRaySublinear sPos sNeg u) :
    IsKnotSet (twoRayFillInKnotSet sPos sNeg (U : Set ℝ) φ) := by
  obtain ⟨hU_fin, hU_up, hU_dn⟩ := isKnotSet_iff.mp hU
  refine isKnotSet_iff.mpr ⟨fun K hK ↦ ?_, fun M ↦ ?_, fun M ↦ ?_⟩
  · rw [twoRayFillInKnotSet_def, union_inter_distrib_right]
    refine (hU_fin K hK).union (((hU.finite_adjacentPair_inter_isBounded hK).image
      fun p : ℝ × ℝ ↦ twoRayFillInKnot sPos sNeg φ p.1 p.2).subset ?_)
    rintro _ ⟨⟨a, b, hab, rfl⟩, hkK⟩
    exact ⟨(a, b), ⟨hab, twoRayFillInKnot sPos sNeg φ a b,
      twoRayFillInKnot_mem_Icc hs hφ hφg hab, hkK⟩, rfl⟩
  · rcases hU_up M with ⟨u, hu, hM⟩; exact ⟨u, Or.inl hu, hM⟩
  · rcases hU_dn M with ⟨u, hu, hM⟩; exact ⟨u, Or.inl hu, hM⟩

/-- When `U ≤ ℝ` is a knot set and `sNeg < sPos`, `sublinearFillIn` with `twoRaySublinear`
satisfies `IsTwoSlopeWith sPos sNeg (twoRayFillInKnotSet sPos sNeg U φ)`. -/
theorem isTwoSlopeWith_sublinearFillIn_twoRaySublinear {U : AddSubgroup ℝ}
    (hU : IsKnotSet (U : Set ℝ)) {sPos sNeg : ℝ} (hs : sNeg < sPos) {φ : ℝ → ℝ}
    (hφ : ∀ u ∈ U, ∀ v ∈ U, φ (u + v) ≤ φ u + φ v)
    (hφg : ∀ u ∈ U, φ u ≤ twoRaySublinear sPos sNeg u) :
    IsTwoSlopeWith sPos sNeg (twoRayFillInKnotSet sPos sNeg (U : Set ℝ) φ)
      (sublinearFillIn (U : Set ℝ) φ (twoRaySublinear sPos sNeg)) := by
  refine (isKnotSet_twoRayFillInKnotSet hU hs hφ hφg).isTwoSlopeWith_iff.mpr ⟨hs, fun x y hxy ↦ ?_⟩
  obtain ⟨hxy_lt, _, _, hxy_disj⟩ := isAdjacentPair_iff.mp hxy
  obtain ⟨a, b, hab, hmid⟩ := hU.exists_isAdjacentPair_mem_Icc ((x + y) / 2)
  obtain ⟨_, haU, hbU, _⟩ := isAdjacentPair_iff.mp hab
  have hax : a ≤ x := le_of_not_gt fun hlt ↦
    disjoint_left.mp hxy_disj ⟨hlt, by linarith [hmid.1, hxy_lt]⟩ (Or.inl haU)
  have hyb : y ≤ b := le_of_not_gt fun hlt ↦
    disjoint_left.mp hxy_disj ⟨by linarith [hmid.2, hxy_lt], hlt⟩ (Or.inl hbU)
  let κ := twoRayFillInKnot sPos sNeg φ a b
  have hκ_not : κ ∉ Ioo x y := fun hm ↦
    disjoint_left.mp hxy_disj hm (Or.inr ⟨a, b, hab, rfl⟩)
  have hdiff : ∀ r : ℝ, (φ b + sNeg * (r - b)) - (φ a + sPos * (r - a)) =
      (sPos - sNeg) * (κ - r) := fun r ↦ by
    dsimp only [κ, twoRayFillInKnot]
    field_simp [sub_ne_zero.mpr hs.ne']; ring
  rcases le_or_gt y κ with hyκ | hκy
  · refine ⟨sPos, φ a - sPos * a, Or.inl rfl, fun r hr ↦ ?_⟩
    rw [sublinearFillIn_twoRaySublinear_eq_min_on_Icc hs.le hφ hφg hab
      ⟨hax.trans hr.1, hr.2.trans hyb⟩, min_eq_left]
    · ring
    · linarith [hdiff r, mul_nonneg (sub_pos.mpr hs).le (sub_nonneg.mpr (hr.2.trans hyκ))]
  · have hκx : κ ≤ x := le_of_not_gt fun hxκ ↦ hκ_not ⟨hxκ, hκy⟩
    refine ⟨sNeg, φ b - sNeg * b, Or.inr rfl, fun r hr ↦ ?_⟩
    rw [sublinearFillIn_twoRaySublinear_eq_min_on_Icc hs.le hφ hφg hab
      ⟨hax.trans hr.1, hr.2.trans hyb⟩, min_eq_right]
    · ring
    · linarith [hdiff r, mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hs).le
        (sub_nonpos.mpr (hκx.trans hr.1))]

/-- On a uniform lattice subgroup `AddSubgroup.zmultiples δ` (`δ > 0`) with `sNeg < sPos`,
`sublinearFillIn` with `twoRaySublinear` satisfies `IsTwoSlope sPos sNeg`. -/
theorem isTwoSlope_sublinearFillIn_zmultiples {δ sPos sNeg : ℝ} (hδ : 0 < δ) (hs : sNeg < sPos)
    {φ : ℝ → ℝ} (hφ : ∀ u ∈ AddSubgroup.zmultiples δ, ∀ v ∈ AddSubgroup.zmultiples δ,
      φ (u + v) ≤ φ u + φ v)
    (hφg : ∀ u ∈ AddSubgroup.zmultiples δ, φ u ≤ twoRaySublinear sPos sNeg u) :
    IsTwoSlope sPos sNeg
      (sublinearFillIn (AddSubgroup.zmultiples δ : Set ℝ) φ (twoRaySublinear sPos sNeg)) :=
  (isTwoSlopeWith_sublinearFillIn_twoRaySublinear (isKnotSet_zmultiples hδ) hs hφ hφg).isTwoSlope

/-- On any uniform-grid subgroup `AddSubgroup.zmultiples δ` (`δ : ℝ`) with `sNeg ≤ sPos`, if `φ` is
subadditive on `AddSubgroup.zmultiples δ` and bounded above there by `twoRaySublinear sPos sNeg`,
then `sublinearFillIn` with `twoRaySublinear sPos sNeg` is globally subadditive on `ℝ`. -/
theorem subadditive_sublinearFillIn_zmultiples (δ : ℝ) {sPos sNeg : ℝ} (hs : sNeg ≤ sPos)
    {φ : ℝ → ℝ} (hφ : ∀ u ∈ AddSubgroup.zmultiples δ, ∀ v ∈ AddSubgroup.zmultiples δ,
      φ (u + v) ≤ φ u + φ v)
    (hφg : ∀ u ∈ AddSubgroup.zmultiples δ, φ u ≤ twoRaySublinear sPos sNeg u) :
    Subadditive
      (sublinearFillIn (AddSubgroup.zmultiples δ : Set ℝ) φ (twoRaySublinear sPos sNeg)) :=
  subadditive_sublinearFillIn hφ (isSublinear_twoRaySublinear_iff.mpr hs).subadditive hφg

end TwoRaySublinearFillIn

end Subadditive
