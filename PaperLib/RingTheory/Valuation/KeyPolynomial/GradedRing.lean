/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Berkovich.ValuativeTree.ValueGroup
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import PaperLib.Algebra.Tropical.Valuation
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Associated Graded Ring and Initial Forms of an Additive Valuation

For a commutative ring `R`, a linearly ordered additive commutative group `Γ`, and an additive
valuation `v : AddValuation R (WithTop Γ)`, this module constructs the filtration subgroups
$\mathcal{P}_\gamma(v) = \{x \in R \mid \gamma \le v(x)\}$ and
$\mathcal{P}_\gamma^+(v) = \{x \in R \mid \gamma < v(x)\}$, graded pieces
$\mathrm{gr}_v(R)_\gamma = \mathcal{P}_\gamma(v) / \mathcal{P}_\gamma^+(v)$, the associated
graded ring $\mathrm{gr}_v(R) = \bigoplus_{\gamma \in \Gamma} \mathrm{gr}_v(R)_\gamma$,
homogeneity, and the initial form map $\mathrm{in}_v : R \to \mathrm{gr}_v(R)$.

## Main definitions

* `PaperLib.AddValuation.valSubgroupGe`, `PaperLib.AddValuation.valSubgroupGt`,
  `PaperLib.AddValuation.valSubgroupGtSub`: filtration subgroups $\mathcal{P}_\gamma$,
  $\mathcal{P}_\gamma^+$, and inclusion.
* `PaperLib.AddValuation.GradedPiece`, `PaperLib.AddValuation.gradedPieceMk`,
  `PaperLib.AddValuation.gradedMul`, `PaperLib.AddValuation.gradedOne`,
  `PaperLib.AddValuation.GradedRing`: graded pieces, projections, multiplication, unit, and
  direct-sum ring `⨁ γ : Γ, GradedPiece v γ`.
* `PaperLib.AddValuation.instGCommRingGradedPiece`,
  `PaperLib.AddValuation.instNontrivialGradedRing`,
  `PaperLib.AddValuation.instIsDomainGradedRing`: ring, nontriviality, and integral domain
  instances on `GradedRing v`.
* `PaperLib.AddValuation.IsHomogeneous`: homogeneity predicate in `GradedRing v`.
* `PaperLib.AddValuation.initialForm`: initial form map $\mathrm{in}_v : R \to \mathrm{gr}_v(R)$.

## Main results

* `PaperLib.AddValuation.isHomogeneous_of_mul_eq`, `PaperLib.AddValuation.isHomogeneous_of_dvd`,
  `PaperLib.AddValuation.isHomogeneous_of_isUnit`: closure of homogeneous elements under divisors
  of nonzero homogeneous elements and units.
* `PaperLib.AddValuation.exists_initialForm_eq_of_isHomogeneous`,
  `PaperLib.AddValuation.initialForm_mul`, `PaperLib.AddValuation.initialForm_eq_iff`,
  `PaperLib.AddValuation.initialForm_add_eq_left_of_lt`,
  `PaperLib.AddValuation.initialForm_add_eq_add_of_eq`,
  `PaperLib.AddValuation.initialForm_sum_eq_sum_of_min`,
  `PaperLib.AddValuation.initialForm_sum_eq_of_lt`: initial form calculus.
* `PaperLib.AddValuation.isUnit_initialForm_iff`,
  `PaperLib.AddValuation.isUnit_initialForm_iff_exists_zero_lt`,
  `PaperLib.AddValuation.isUnit_initialForm_of_isUnit`,
  `PaperLib.AddValuation.dvd_initialForm_iff`, `PaperLib.AddValuation.associated_initialForm_iff`,
  `PaperLib.AddValuation.isUnit_initialForm_of_not_isKrull`,
  `PaperLib.AddValuation.isUnit_of_isHomogeneous_of_not_isKrull`: units, divisibility, and
  non-Krull collapse over `K[X]`.
* `PaperLib.AddValuation.exists_initialForm_X_not_isUnit_and_not_isHomogeneous_ratPoly`,
  `PaperLib.AddValuation.exists_not_isKrull_isUnit_initialForm_ratPoly`: non-vacuity witnesses on
  `ℚ[X]`.

## References

* M. Vaquié, *Extension d'une valuation*, Trans. Amer. Math. Soc. (2007),
  DOI: `10.1090/s0002-9947-07-04184-0`.
* J.-P. Tignol and A. R. Wadsworth, *Value Functions on Simple Algebras, and Associated Graded
  Rings*, Springer (2015), DOI: `10.1007/978-3-319-16360-4`.
* J. Novacoski and M. Spivakovsky, *Key polynomials and pseudo-convergent sequences*, J. Algebra
  (2017), DOI: `10.1016/j.jalgebra.2017.11.006`.
* J. Novacoski, *On MacLane-Vaquié key polynomials*, J. Pure Appl. Algebra (2020),
  DOI: `10.1016/j.jpaa.2020.106644`.
* O. Zariski and P. Samuel, *Commutative Algebra*, Springer (1960),
  DOI: `10.1007/978-3-662-29244-0`.

## Tags

additive valuation, associated graded ring, initial form, homogeneous element
-/

public section

open scoped DirectSum Polynomial
open AddValuation

namespace PaperLib.AddValuation

section GradedRingTheory

variable {R Γ : Type*} [CommRing R] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : AddValuation R (WithTop Γ))

-- ### Filtration subgroups

/-- The filtration additive subgroup `𝒫_γ(v) = {x : R | (γ : WithTop Γ) ≤ v x}`. -/
@[expose] def valSubgroupGe (γ : Γ) : AddSubgroup R where
  carrier := {x : R | (γ : WithTop Γ) ≤ v x}
  zero_mem' := by change (γ : WithTop Γ) ≤ v 0; rw [v.map_zero]; exact le_top
  add_mem' {_ _} hx hy := v.map_le_add hx hy
  neg_mem' {x} hx := by change (γ : WithTop Γ) ≤ v (-x); rwa [v.map_neg]

theorem valSubgroupGe_def (γ : Γ) :
    (valSubgroupGe v γ : Set R) = {x : R | (γ : WithTop Γ) ≤ v x} := rfl

@[simp, grind =] theorem mem_valSubgroupGe_iff (γ : Γ) (x : R) :
    x ∈ valSubgroupGe v γ ↔ (γ : WithTop Γ) ≤ v x := Iff.rfl

theorem one_mem_valSubgroupGe_zero : (1 : R) ∈ valSubgroupGe v 0 := by
  rw [mem_valSubgroupGe_iff, v.map_one, WithTop.coe_zero]

theorem mul_mem_valSubgroupGe {γ₁ γ₂ : Γ} {x y : R}
    (hx : x ∈ valSubgroupGe v γ₁) (hy : y ∈ valSubgroupGe v γ₂) :
    x * y ∈ valSubgroupGe v (γ₁ + γ₂) := by
  rw [mem_valSubgroupGe_iff, WithTop.coe_add, v.map_mul]
  exact add_le_add ((mem_valSubgroupGe_iff v γ₁ x).mp hx) ((mem_valSubgroupGe_iff v γ₂ y).mp hy)

/-- The strict filtration additive subgroup `𝒫_γ⁺(v) = {x : R | (γ : WithTop Γ) < v x}`. -/
@[expose] def valSubgroupGt (γ : Γ) : AddSubgroup R where
  carrier := {x : R | (γ : WithTop Γ) < v x}
  zero_mem' := by change (γ : WithTop Γ) < v 0; rw [v.map_zero]; exact WithTop.coe_lt_top γ
  add_mem' {_ _} hx hy := v.map_lt_add hx hy
  neg_mem' {x} hx := by change (γ : WithTop Γ) < v (-x); rwa [v.map_neg]

theorem valSubgroupGt_def (γ : Γ) :
    (valSubgroupGt v γ : Set R) = {x : R | (γ : WithTop Γ) < v x} := rfl

@[simp, grind =] theorem mem_valSubgroupGt_iff (γ : Γ) (x : R) :
    x ∈ valSubgroupGt v γ ↔ (γ : WithTop Γ) < v x := Iff.rfl

theorem valSubgroupGt_le_valSubgroupGe (γ : Γ) : valSubgroupGt v γ ≤ valSubgroupGe v γ :=
  fun x hx ↦ (mem_valSubgroupGe_iff v γ x).mpr (le_of_lt ((mem_valSubgroupGt_iff v γ x).mp hx))

theorem mul_mem_valSubgroupGt_of_gt_ge {γ₁ γ₂ : Γ} {x y : R}
    (hx : x ∈ valSubgroupGt v γ₁) (hy : y ∈ valSubgroupGe v γ₂) :
    x * y ∈ valSubgroupGt v (γ₁ + γ₂) := by
  rw [mem_valSubgroupGt_iff, WithTop.coe_add, v.map_mul]
  have hx' := (mem_valSubgroupGt_iff v γ₁ x).mp hx
  have hy' := (mem_valSubgroupGe_iff v γ₂ y).mp hy
  cases hvx : v x with
  | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top (γ₁ + γ₂)
  | coe a => cases hvy : v y with
    | top => rw [WithTop.add_top]; exact WithTop.coe_lt_top (γ₁ + γ₂)
    | coe b =>
      rw [hvx] at hx'; rw [hvy] at hy'
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
      exact add_lt_add_of_lt_of_le (WithTop.coe_lt_coe.mp hx') (WithTop.coe_le_coe.mp hy')

theorem mul_mem_valSubgroupGt_of_ge_gt {γ₁ γ₂ : Γ} {x y : R}
    (hx : x ∈ valSubgroupGe v γ₁) (hy : y ∈ valSubgroupGt v γ₂) :
    x * y ∈ valSubgroupGt v (γ₁ + γ₂) := by
  rw [mul_comm, add_comm]; exact mul_mem_valSubgroupGt_of_gt_ge v hy hx

/-- The strict filtration subgroup `𝒫_γ⁺(v)` viewed as an `AddSubgroup` of `𝒫_γ(v)`. -/
@[expose] def valSubgroupGtSub (γ : Γ) : AddSubgroup (valSubgroupGe v γ) :=
  (valSubgroupGt v γ).comap (valSubgroupGe v γ).subtype

theorem valSubgroupGtSub_def (γ : Γ) :
    valSubgroupGtSub v γ = (valSubgroupGt v γ).comap (valSubgroupGe v γ).subtype := rfl

@[simp, grind =] theorem mem_valSubgroupGtSub_iff (γ : Γ) (x : valSubgroupGe v γ) :
    x ∈ valSubgroupGtSub v γ ↔ (γ : WithTop Γ) < v (x : R) := Iff.rfl

-- ### Graded pieces and associated graded ring

/-- The degree-`γ` graded piece `𝒫_γ(v) ⧸ 𝒫_γ⁺(v)` of the associated graded ring of `v`. -/
abbrev GradedPiece (γ : Γ) := valSubgroupGe v γ ⧸ valSubgroupGtSub v γ

/-- Canonical projection from `x : R` with `(γ : WithTop Γ) ≤ v x` to `GradedPiece v γ`. -/
@[expose] def gradedPieceMk {γ : Γ} (x : R) (hx : (γ : WithTop Γ) ≤ v x) : GradedPiece v γ :=
  QuotientAddGroup.mk ⟨x, (mem_valSubgroupGe_iff v γ x).mpr hx⟩

theorem gradedPieceMk_def {γ : Γ} (x : R) (hx : (γ : WithTop Γ) ≤ v x) :
    gradedPieceMk v x hx = QuotientAddGroup.mk ⟨x, (mem_valSubgroupGe_iff v γ x).mpr hx⟩ := rfl

theorem gradedPieceMk_surjective (γ : Γ) (c : GradedPiece v γ) :
    ∃ (x : R) (hx : (γ : WithTop Γ) ≤ v x), gradedPieceMk v x hx = c := by
  induction c using QuotientAddGroup.induction_on with
  | H a => exact ⟨a.1, (mem_valSubgroupGe_iff v γ a.1).mp a.2, rfl⟩

@[simp, grind =] theorem gradedPieceMk_eq_zero_iff {γ : Γ} (x : R) (hx : (γ : WithTop Γ) ≤ v x) :
    gradedPieceMk v x hx = 0 ↔ (γ : WithTop Γ) < v x := by
  rw [gradedPieceMk_def, QuotientAddGroup.eq_zero_iff, mem_valSubgroupGtSub_iff]

theorem gradedPieceMk_ne_zero_iff {γ : Γ} (x : R) (hx : (γ : WithTop Γ) ≤ v x) :
    gradedPieceMk v x hx ≠ 0 ↔ v x = (γ : WithTop Γ) := by
  rw [ne_eq, gradedPieceMk_eq_zero_iff v x hx]
  exact ⟨fun h ↦ le_antisymm (not_lt.mp h) hx, fun h ↦ h ▸ lt_irrefl _⟩

theorem gradedPieceMk_add {γ : Γ} {x y : R} (hx : (γ : WithTop Γ) ≤ v x)
    (hy : (γ : WithTop Γ) ≤ v y) :
    gradedPieceMk v (x + y) (v.map_le_add hx hy) =
      gradedPieceMk v x hx + gradedPieceMk v y hy := rfl

theorem gradedPieceMk_neg {γ : Γ} {x : R} (hx : (γ : WithTop Γ) ≤ v x) :
    gradedPieceMk v (-x) (by rwa [v.map_neg]) = -gradedPieceMk v x hx := rfl

theorem gradedPieceMk_sub {γ : Γ} {x y : R} (hx : (γ : WithTop Γ) ≤ v x)
    (hy : (γ : WithTop Γ) ≤ v y) :
    gradedPieceMk v (x - y) (le_trans (le_min hx hy) (v.map_sub x y)) =
      gradedPieceMk v x hx - gradedPieceMk v y hy := rfl

@[simp] theorem gradedPieceMk_zero {γ : Γ} (h0 : (γ : WithTop Γ) ≤ v 0) :
    gradedPieceMk v 0 h0 = 0 := by
  rw [gradedPieceMk_eq_zero_iff, v.map_zero]; exact WithTop.coe_lt_top γ

theorem gradedPieceMk_eq_iff {γ : Γ} {x y : R} (hx : (γ : WithTop Γ) ≤ v x)
    (hy : (γ : WithTop Γ) ≤ v y) :
    gradedPieceMk v x hx = gradedPieceMk v y hy ↔ (γ : WithTop Γ) < v (x - y) := by
  rw [← sub_eq_zero, ← gradedPieceMk_sub v hx hy, gradedPieceMk_eq_zero_iff]

theorem gradedPieceMk_sum {ι : Type*} {γ : Γ} {s : Finset ι} {f : ι → R}
    (hf : ∀ i ∈ s, (γ : WithTop Γ) ≤ v (f i)) :
    gradedPieceMk v (∑ i ∈ s, f i) (v.map_le_sum hf) =
      ∑ i : s, gradedPieceMk v (f i.1) (hf i.1 i.2) := by
  have hsub : (⟨∑ i ∈ s, f i, (mem_valSubgroupGe_iff v γ _).mpr (v.map_le_sum hf)⟩ :
      valSubgroupGe v γ) = ∑ i : s, ⟨f i.1, (mem_valSubgroupGe_iff v γ _).mpr (hf i.1 i.2)⟩ := by
    apply Subtype.ext; change ∑ i ∈ s, f i = (valSubgroupGe v γ).subtype (∑ i : s, _)
    rw [_root_.map_sum]; exact (Finset.sum_coe_sort s f).symm
  simpa [gradedPieceMk_def, _root_.map_sum] using
    congrArg (QuotientAddGroup.mk' (valSubgroupGtSub v γ)) hsub

theorem subsingleton_gradedPiece_of_forall_ne {γ : Γ} (h : ∀ a : R, v a ≠ (γ : WithTop Γ)) :
    Subsingleton (GradedPiece v γ) := ⟨fun x y ↦ by
  obtain ⟨a, ha, rfl⟩ := gradedPieceMk_surjective v γ x
  obtain ⟨b, hb, rfl⟩ := gradedPieceMk_surjective v γ y
  exact ((gradedPieceMk_eq_zero_iff v a ha).mpr (lt_of_le_of_ne ha (h a).symm)).trans
    ((gradedPieceMk_eq_zero_iff v b hb).mpr (lt_of_le_of_ne hb (h b).symm)).symm⟩

/-- Bilinear graded multiplication on `GradedPiece v`. -/
@[expose] def gradedMul (γ₁ γ₂ : Γ) :
    GradedPiece v γ₁ →+ GradedPiece v γ₂ →+ GradedPiece v (γ₁ + γ₂) :=
  QuotientAddGroup.lift (valSubgroupGtSub v γ₁)
    { toFun := fun x ↦ QuotientAddGroup.lift (valSubgroupGtSub v γ₂)
        { toFun := fun y ↦ gradedPieceMk v (x.1 * y.1)
            ((mem_valSubgroupGe_iff v (γ₁ + γ₂) _).mp (mul_mem_valSubgroupGe v x.2 y.2))
          map_zero' := by
            rw [gradedPieceMk_eq_zero_iff]
            change ((γ₁ + γ₂ : Γ) : WithTop Γ) < v (x.1 * (0 : R))
            rw [mul_zero, v.map_zero]; exact WithTop.coe_lt_top _
          map_add' := fun y z ↦ by
            rw [← gradedPieceMk_add]; congr 1; exact mul_add x.1 y.1 z.1 }
        fun y hy ↦ by
          rw [AddMonoidHom.mem_ker]; dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [gradedPieceMk_eq_zero_iff]
          exact (mem_valSubgroupGt_iff v (γ₁ + γ₂) _).mp
            (mul_mem_valSubgroupGt_of_ge_gt v x.2 ((mem_valSubgroupGt_iff v γ₂ y.1).mpr hy))
      map_zero' := AddMonoidHom.ext fun c ↦ by
        obtain ⟨y, hy, rfl⟩ := gradedPieceMk_surjective v γ₂ c
        rw [gradedPieceMk_def, QuotientAddGroup.lift_mk]
        dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply]
        rw [gradedPieceMk_eq_zero_iff]
        change ((γ₁ + γ₂ : Γ) : WithTop Γ) < v ((0 : R) * y)
        rw [zero_mul, v.map_zero]; exact WithTop.coe_lt_top _
      map_add' := fun x₁ x₂ ↦ AddMonoidHom.ext fun c ↦ by
        obtain ⟨y, hy, rfl⟩ := gradedPieceMk_surjective v γ₂ c
        rw [AddMonoidHom.add_apply, gradedPieceMk_def, QuotientAddGroup.lift_mk,
          QuotientAddGroup.lift_mk, QuotientAddGroup.lift_mk]
        dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [← gradedPieceMk_add]; congr 1; exact add_mul x₁.1 x₂.1 y }
    fun x hx ↦ AddMonoidHom.mem_ker.mpr <| AddMonoidHom.ext fun c ↦ by
      obtain ⟨y, hy, rfl⟩ := gradedPieceMk_surjective v γ₂ c
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [gradedPieceMk_def, QuotientAddGroup.lift_mk]
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply]
      rw [gradedPieceMk_eq_zero_iff]
      exact (mem_valSubgroupGt_iff v (γ₁ + γ₂) _).mp (mul_mem_valSubgroupGt_of_gt_ge v
        ((mem_valSubgroupGt_iff v γ₁ x.1).mpr hx) ((mem_valSubgroupGe_iff v γ₂ y).mpr hy))

@[simp] theorem gradedMul_mk {γ₁ γ₂ : Γ} {x y : R} (hx : (γ₁ : WithTop Γ) ≤ v x)
    (hy : (γ₂ : WithTop Γ) ≤ v y) :
    gradedMul v γ₁ γ₂ (gradedPieceMk v x hx) (gradedPieceMk v y hy) =
      gradedPieceMk v (x * y) (by rw [WithTop.coe_add, v.map_mul]; exact add_le_add hx hy) := rfl

theorem gradedMul_ne_zero {γ₁ γ₂ : Γ} {a : GradedPiece v γ₁} {b : GradedPiece v γ₂}
    (ha : a ≠ 0) (hb : b ≠ 0) : gradedMul v γ₁ γ₂ a b ≠ 0 := by
  obtain ⟨x, hx, rfl⟩ := gradedPieceMk_surjective v γ₁ a
  obtain ⟨y, hy, rfl⟩ := gradedPieceMk_surjective v γ₂ b
  rw [gradedMul_mk, gradedPieceMk_ne_zero_iff, v.map_mul,
    (gradedPieceMk_ne_zero_iff v x hx).mp ha, (gradedPieceMk_ne_zero_iff v y hy).mp hb,
    WithTop.coe_add]

@[simp] theorem gradedMul_eq_zero_iff {γ₁ γ₂ : Γ} (a : GradedPiece v γ₁) (b : GradedPiece v γ₂) :
    gradedMul v γ₁ γ₂ a b = 0 ↔ a = 0 ∨ b = 0 :=
  ⟨fun h ↦ by by_contra hne; push Not at hne; exact gradedMul_ne_zero v hne.1 hne.2 h,
    fun h ↦ h.elim (fun ha ↦ by subst ha; rw [_root_.map_zero]; rfl)
      (fun hb ↦ hb ▸ _root_.map_zero (gradedMul v γ₁ γ₂ a))⟩

/-- The degree-zero identity element `[1]_0` of `GradedPiece v 0`. -/
@[expose] def gradedOne : GradedPiece v 0 :=
  gradedPieceMk v 1 (by rw [v.map_one, WithTop.coe_zero])

theorem gradedOne_def :
    gradedOne v = gradedPieceMk v 1 (by rw [v.map_one, WithTop.coe_zero]) := rfl

theorem gradedOne_ne_zero : gradedOne v ≠ 0 := by
  rw [gradedOne_def, gradedPieceMk_ne_zero_iff, v.map_one, WithTop.coe_zero]

private theorem gradedMul_mk_eq_cast {γ₁ γ₂ γ₃ : Γ} (h : γ₁ + γ₂ = γ₃) {x y z : R}
    (hx : (γ₁ : WithTop Γ) ≤ v x) (hy : (γ₂ : WithTop Γ) ≤ v y) (hz : (γ₃ : WithTop Γ) ≤ v z)
    (heq : x * y = z) :
    cast (congrArg (GradedPiece v) h)
        (gradedMul v γ₁ γ₂ (gradedPieceMk v x hx) (gradedPieceMk v y hy)) =
      gradedPieceMk v z hz := by subst h; subst heq; rfl

/-- `GradedMonoid.GOne` instance on `GradedPiece v`. -/
instance instGOneGradedPiece : GradedMonoid.GOne (GradedPiece v) where one := gradedOne v

/-- `GradedMonoid.GMul` instance on `GradedPiece v`. -/
instance instGMulGradedPiece : GradedMonoid.GMul (GradedPiece v) where
  mul {γ₁ γ₂} a b := gradedMul v γ₁ γ₂ a b

/-- `GradedMonoid.GCommMonoid` instance on `GradedPiece v`. -/
instance instGCommMonoidGradedPiece : GradedMonoid.GCommMonoid (GradedPiece v) :=
  { instGMulGradedPiece v, instGOneGradedPiece v with
    one_mul := fun ⟨γ, c⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := gradedPieceMk_surjective v γ c
      exact Sigma.ext (zero_add γ) (heq_of_cast_eq _ (gradedMul_mk_eq_cast v (zero_add γ)
        (by rw [v.map_one, WithTop.coe_zero]) hx hx (one_mul x)))
    mul_one := fun ⟨γ, c⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := gradedPieceMk_surjective v γ c
      exact Sigma.ext (add_zero γ) (heq_of_cast_eq _ (gradedMul_mk_eq_cast v (add_zero γ)
        hx (by rw [v.map_one, WithTop.coe_zero]) hx (mul_one x)))
    mul_assoc := fun ⟨γ₁, a⟩ ⟨γ₂, b⟩ ⟨γ₃, c⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := gradedPieceMk_surjective v γ₁ a
      obtain ⟨y, hy, rfl⟩ := gradedPieceMk_surjective v γ₂ b
      obtain ⟨z, hz, rfl⟩ := gradedPieceMk_surjective v γ₃ c
      exact Sigma.ext (add_assoc γ₁ γ₂ γ₃) (heq_of_cast_eq _ (gradedMul_mk_eq_cast v
        (add_assoc γ₁ γ₂ γ₃) (by rw [WithTop.coe_add, v.map_mul]; exact add_le_add hx hy) hz
        (by rw [WithTop.coe_add, WithTop.coe_add, v.map_mul, v.map_mul]
            exact add_le_add hx (add_le_add hy hz)) (mul_assoc x y z)))
    mul_comm := fun ⟨γ₁, a⟩ ⟨γ₂, b⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := gradedPieceMk_surjective v γ₁ a
      obtain ⟨y, hy, rfl⟩ := gradedPieceMk_surjective v γ₂ b
      exact Sigma.ext (add_comm γ₁ γ₂) (heq_of_cast_eq _ (gradedMul_mk_eq_cast v
        (add_comm γ₁ γ₂) hx hy (by rw [WithTop.coe_add, v.map_mul]; exact add_le_add hy hx)
        (mul_comm x y))) }

/-- `DirectSum.GCommRing` instance on `GradedPiece v`. -/
instance instGCommRingGradedPiece : DirectSum.GCommRing (GradedPiece v) :=
  { instGCommMonoidGradedPiece v with
    mul_zero := fun a ↦ (gradedMul v _ _ a).map_zero
    zero_mul := fun b ↦ by change (gradedMul v _ _ 0) b = 0; rw [_root_.map_zero]; rfl
    mul_add := fun a b c ↦ (gradedMul v _ _ a).map_add b c
    add_mul := fun a b c ↦ by
      change (gradedMul v _ _ (a + b)) c = (gradedMul v _ _ a) c + (gradedMul v _ _ b) c
      rw [_root_.map_add]; rfl
    natCast := fun n ↦ n • gradedOne v, natCast_zero := zero_nsmul (gradedOne v)
    natCast_succ := fun n ↦ succ_nsmul (gradedOne v) n
    intCast := fun z ↦ z • gradedOne v, intCast_ofNat := fun n ↦ natCast_zsmul (gradedOne v) n
    intCast_negSucc_ofNat := fun n ↦ negSucc_zsmul (gradedOne v) n }

/-- The associated graded ring `gr_v(R) = ⨁ γ : Γ, GradedPiece v γ`. -/
abbrev GradedRing := ⨁ γ : Γ, GradedPiece v γ

theorem gradedRing_one_eq_of :
    (1 : GradedRing v) = DirectSum.of (GradedPiece v) 0 (gradedOne v) := rfl

theorem of_mul_of {γ₁ γ₂ : Γ} (a : GradedPiece v γ₁) (b : GradedPiece v γ₂) :
    DirectSum.of (GradedPiece v) γ₁ a * DirectSum.of (GradedPiece v) γ₂ b =
      DirectSum.of (GradedPiece v) (γ₁ + γ₂) (gradedMul v γ₁ γ₂ a b) := DirectSum.of_mul_of a b

/-- `GradedRing v` is nontrivial since `1 = DirectSum.of _ 0 (gradedOne v) ≠ 0`. -/
@[expose] instance instNontrivialGradedRing : Nontrivial (GradedRing v) :=
  ⟨⟨1, 0, fun h ↦ gradedOne_ne_zero v (by
    simpa [gradedRing_one_eq_of] using congrArg (fun z : GradedRing v ↦ z 0) h)⟩⟩

theorem exists_val_eq_of_apply_ne_zero {φ : GradedRing v} {γ : Γ} (hγ : φ γ ≠ 0) :
    ∃ a : R, a ∉ v.supp ∧ v a = (γ : WithTop Γ) := by
  obtain ⟨a, ha, heq⟩ := gradedPieceMk_surjective v γ (φ γ)
  have hva := (gradedPieceMk_ne_zero_iff v a ha).mp (heq ▸ hγ)
  exact ⟨a, by rw [v.mem_supp_iff, hva]; exact WithTop.coe_ne_top, hva⟩

theorem mem_valueSet_of_apply_ne_zero {φ : GradedRing v} {γ : Γ} (hγ : φ γ ≠ 0) :
    γ ∈ v.valueSet := by
  obtain ⟨a, _, ha⟩ := exists_val_eq_of_apply_ne_zero v hγ; exact (v.mem_valueSet_iff γ).mpr ⟨a, ha⟩

theorem mem_valueGroup_of_apply_ne_zero {φ : GradedRing v} {γ : Γ} (hγ : φ γ ≠ 0) :
    γ ∈ v.valueGroup := v.subset_valueGroup (mem_valueSet_of_apply_ne_zero v hγ)

theorem mem_valueGroup_of_mem_support [∀ γ (x : GradedPiece v γ), Decidable (x ≠ 0)]
    {φ : GradedRing v} {γ : Γ} (hγ : γ ∈ φ.support) : γ ∈ v.valueGroup :=
  mem_valueGroup_of_apply_ne_zero v ((DFinsupp.mem_support_iff (f := φ)).mp hγ)

private theorem mul_apply_unique [∀ γ (x : GradedPiece v γ), Decidable (x ≠ 0)]
    {f g : GradedRing v} {α β : Γ} (hα : α ∈ f.support) (hβ : β ∈ g.support)
    (huniq : ∀ i ∈ f.support, ∀ j ∈ g.support, i + j = α + β → i = α ∧ j = β) :
    (f * g) (α + β) = gradedMul v α β (f α) (g β) := by
  conv_lhs => rw [← DFinsupp.sum_single (f := f), ← DFinsupp.sum_single (f := g)]
  simp only [DFinsupp.sum]
  change ((∑ i ∈ f.support, DirectSum.of (GradedPiece v) i (f i)) *
      (∑ j ∈ g.support, DirectSum.of (GradedPiece v) j (g j))) (α + β) = _
  rw [Finset.sum_mul_sum]; simp_rw [of_mul_of v, DirectSum.sum_apply]
  rw [Finset.sum_eq_single α _ (fun h ↦ absurd hα h)]
  · rw [Finset.sum_eq_single β _ (fun h ↦ absurd hβ h)]
    · exact DirectSum.of_eq_same (α + β) _
    · exact fun j hj hjb ↦ DirectSum.of_eq_of_ne (α + j) (α + β) _
        (fun h ↦ hjb (huniq α hα j hj h.symm).2)
  · exact fun i hi hia ↦ Finset.sum_eq_zero fun j hj ↦
      DirectSum.of_eq_of_ne (i + j) (α + β) _ (fun h ↦ hia (huniq i hi j hj h.symm).1)

private theorem mul_apply_min' [∀ γ (x : GradedPiece v γ), Decidable (x ≠ 0)]
    {f g : GradedRing v} (hf : f.support.Nonempty) (hg : g.support.Nonempty) :
    (f * g) (f.support.min' hf + g.support.min' hg) =
      gradedMul v _ _ (f (f.support.min' hf)) (g (g.support.min' hg)) :=
  mul_apply_unique v (Finset.min'_mem _ hf) (Finset.min'_mem _ hg) fun i hi j hj heq ↦
    ⟨by by_contra h; exact (add_lt_add_of_lt_of_le (lt_of_le_of_ne (Finset.min'_le _ i hi)
        (Ne.symm h)) (Finset.min'_le _ j hj)).ne' heq,
     by by_contra h; exact (add_lt_add_of_le_of_lt (Finset.min'_le _ i hi)
        (lt_of_le_of_ne (Finset.min'_le _ j hj) (Ne.symm h))).ne' heq⟩

private theorem mul_apply_max' [∀ γ (x : GradedPiece v γ), Decidable (x ≠ 0)]
    {f g : GradedRing v} (hf : f.support.Nonempty) (hg : g.support.Nonempty) :
    (f * g) (f.support.max' hf + g.support.max' hg) =
      gradedMul v _ _ (f (f.support.max' hf)) (g (g.support.max' hg)) :=
  mul_apply_unique v (Finset.max'_mem _ hf) (Finset.max'_mem _ hg) fun i hi j hj heq ↦
    ⟨by by_contra h; exact (add_lt_add_of_lt_of_le (lt_of_le_of_ne (Finset.le_max' _ i hi) h)
        (Finset.le_max' _ j hj)).ne heq,
     by by_contra h; exact (add_lt_add_of_le_of_lt (Finset.le_max' _ i hi)
        (lt_of_le_of_ne (Finset.le_max' _ j hj) h)).ne heq⟩

/-- The associated graded ring `GradedRing v` has no zero divisors. -/
@[expose] instance instNoZeroDivisorsGradedRing : NoZeroDivisors (GradedRing v) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    classical
    by_contra hne; push Not at hne
    have hf := Finset.nonempty_iff_ne_empty.mpr (mt DFinsupp.support_eq_empty.mp hne.1)
    have hg := Finset.nonempty_iff_ne_empty.mpr (mt DFinsupp.support_eq_empty.mp hne.2)
    have hprod : (f * g) (f.support.min' hf + g.support.min' hg) ≠ 0 := by
      rw [mul_apply_min' v hf hg]
      exact gradedMul_ne_zero v ((DFinsupp.mem_support_iff (f := f)).mp (Finset.min'_mem _ hf))
        ((DFinsupp.mem_support_iff (f := g)).mp (Finset.min'_mem _ hg))
    rw [hfg, DFinsupp.zero_apply] at hprod; exact hprod rfl

/-- The associated graded ring `GradedRing v` is an integral domain. -/
@[expose] instance instIsDomainGradedRing : IsDomain (GradedRing v) := NoZeroDivisors.to_isDomain _

-- ### Homogeneity and initial form

/-- An element `z : GradedRing v` is *homogeneous* if it lies in a single graded piece. -/
@[expose] def IsHomogeneous (z : GradedRing v) : Prop :=
  ∃ γ : Γ, ∃ c : GradedPiece v γ, z = DirectSum.of (GradedPiece v) γ c

theorem isHomogeneous_def (z : GradedRing v) :
    IsHomogeneous v z =
      (∃ γ : Γ, ∃ c : GradedPiece v γ, z = DirectSum.of (GradedPiece v) γ c) := rfl

@[grind =] theorem isHomogeneous_iff (z : GradedRing v) :
    IsHomogeneous v z ↔
      ∃ γ : Γ, ∃ c : GradedPiece v γ, z = DirectSum.of (GradedPiece v) γ c := Iff.rfl

theorem isHomogeneous_of (γ : Γ) (c : GradedPiece v γ) :
    IsHomogeneous v (DirectSum.of (GradedPiece v) γ c) := ⟨γ, c, rfl⟩

theorem isHomogeneous_zero : IsHomogeneous v (0 : GradedRing v) :=
  ⟨0, 0, (_root_.map_zero (DirectSum.of (GradedPiece v) 0)).symm⟩

theorem isHomogeneous_one : IsHomogeneous v (1 : GradedRing v) := ⟨0, gradedOne v, rfl⟩

theorem isHomogeneous_mul {a b : GradedRing v} (ha : IsHomogeneous v a) (hb : IsHomogeneous v b) :
    IsHomogeneous v (a * b) := by
  rcases ha with ⟨γ₁, c₁, rfl⟩; rcases hb with ⟨γ₂, c₂, rfl⟩
  exact ⟨γ₁ + γ₂, gradedMul v γ₁ γ₂ c₁ c₂, of_mul_of v c₁ c₂⟩

theorem isHomogeneous_pow {a : GradedRing v} (ha : IsHomogeneous v a) (n : ℕ) :
    IsHomogeneous v (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isHomogeneous_one v
  | succ n ih => rw [pow_succ]; exact isHomogeneous_mul v ih ha

theorem isHomogeneous_neg {a : GradedRing v} (ha : IsHomogeneous v a) : IsHomogeneous v (-a) := by
  rcases ha with ⟨γ, c, rfl⟩
  exact ⟨γ, -c, (_root_.map_neg (DirectSum.of (GradedPiece v) γ) c).symm⟩

/-- If `a * b = c` with `c ≠ 0` homogeneous in `GradedRing v`, then both `a` and `b` are
homogeneous. -/
theorem isHomogeneous_of_mul_eq {a b c : GradedRing v}
    (hab : a * b = c) (hc0 : c ≠ 0) (hc : IsHomogeneous v c) :
    IsHomogeneous v a ∧ IsHomogeneous v b := by
  classical
  rcases hc with ⟨θ, z, rfl⟩
  have ha_ne : a.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (mt DFinsupp.support_eq_empty.mp fun h ↦ hc0 (by rw [← hab, h, zero_mul]))
  have hb_ne : b.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (mt DFinsupp.support_eq_empty.mp fun h ↦ hc0 (by rw [← hab, h, mul_zero]))
  have hsub : ∀ γ ∈ (a * b).support, γ = θ := fun γ hγ ↦ by
    rw [hab, DFinsupp.mem_support_iff] at hγ; by_contra h; exact hγ (DirectSum.of_eq_of_ne θ γ z h)
  have hmin : a.support.min' ha_ne + b.support.min' hb_ne = θ :=
    hsub _ ((DFinsupp.mem_support_iff (f := a * b)).mpr <| by
      rw [mul_apply_min' v ha_ne hb_ne]
      exact gradedMul_ne_zero v ((DFinsupp.mem_support_iff (f := a)).mp (Finset.min'_mem _ ha_ne))
        ((DFinsupp.mem_support_iff (f := b)).mp (Finset.min'_mem _ hb_ne)))
  have hmax : a.support.max' ha_ne + b.support.max' hb_ne = θ :=
    hsub _ ((DFinsupp.mem_support_iff (f := a * b)).mpr <| by
      rw [mul_apply_max' v ha_ne hb_ne]
      exact gradedMul_ne_zero v ((DFinsupp.mem_support_iff (f := a)).mp (Finset.max'_mem _ ha_ne))
        ((DFinsupp.mem_support_iff (f := b)).mp (Finset.max'_mem _ hb_ne)))
  have ha_le := Finset.min'_le _ _ (Finset.max'_mem a.support ha_ne)
  have hb_le := Finset.min'_le _ _ (Finset.max'_mem b.support hb_ne)
  have hsingle : ∀ (f : GradedRing v) (hf : f.support.Nonempty),
      f.support.min' hf = f.support.max' hf → IsHomogeneous v f := fun f hf hfeq ↦
    ⟨f.support.min' hf, f (f.support.min' hf), by
      ext γ; by_cases hγ : γ = f.support.min' hf
      · subst hγ; exact (DirectSum.of_eq_same _ _).symm
      · rw [DirectSum.of_eq_of_ne (f.support.min' hf) γ _ hγ]; by_contra hfz
        have hm := (DFinsupp.mem_support_iff (f := f)).mpr hfz
        exact hγ (le_antisymm (hfeq ▸ Finset.le_max' _ _ hm) (Finset.min'_le _ _ hm))⟩
  exact ⟨hsingle a ha_ne <| Classical.byContradiction fun h ↦
      (add_lt_add_of_lt_of_le (lt_of_le_of_ne ha_le h) hb_le).ne (hmin.trans hmax.symm),
    hsingle b hb_ne <| Classical.byContradiction fun h ↦
      (add_lt_add_of_le_of_lt ha_le (lt_of_le_of_ne hb_le h)).ne (hmin.trans hmax.symm)⟩

/-- Every divisor of a nonzero homogeneous element in `GradedRing v` is homogeneous. -/
theorem isHomogeneous_of_dvd {a c : GradedRing v} (hdvd : a ∣ c) (hc0 : c ≠ 0)
    (hc : IsHomogeneous v c) : IsHomogeneous v a := by
  rcases hdvd with ⟨b, hb⟩; exact (isHomogeneous_of_mul_eq v hb.symm hc0 hc).1

/-- Every unit of `GradedRing v` is homogeneous. -/
theorem isHomogeneous_of_isUnit {a : GradedRing v} (ha : IsUnit a) : IsHomogeneous v a :=
  isHomogeneous_of_dvd v ha.dvd (one_ne_zero (α := GradedRing v)) (isHomogeneous_one v)

/-- The initial form map `in_v : R → GradedRing v`: `0` if `v x = ⊤`, else
`DirectSum.of (GradedPiece v) γ [x]_γ` when `v x = γ`. -/
@[expose] def initialForm (x : R) : GradedRing v :=
  match h : v x with
  | ⊤ => 0
  | (γ : Γ) => DirectSum.of (GradedPiece v) γ (gradedPieceMk v x (le_of_eq h.symm))

theorem initialForm_def (x : R) :
    initialForm v x =
      match h : v x with
      | ⊤ => 0
      | (γ : Γ) => DirectSum.of (GradedPiece v) γ (gradedPieceMk v x (le_of_eq h.symm)) := rfl

theorem initialForm_of_eq_top {x : R} (hx : v x = ⊤) : initialForm v x = 0 := by
  rw [initialForm_def]; split
  · rfl
  · rename_i γ hγ; exact absurd (hx.symm.trans hγ) WithTop.top_ne_coe

theorem initialForm_of_eq_coe {x : R} {γ : Γ} (hx : v x = (γ : WithTop Γ)) :
    initialForm v x = DirectSum.of (GradedPiece v) γ (gradedPieceMk v x (le_of_eq hx.symm)) := by
  rw [initialForm_def]; split
  · rename_i htop; exact absurd (htop.symm.trans hx) WithTop.top_ne_coe
  · rename_i δ hδ; obtain rfl := WithTop.coe_injective (hδ.symm.trans hx); rfl

@[simp] theorem initialForm_zero : initialForm v 0 = 0 := initialForm_of_eq_top v v.map_zero

@[simp] theorem initialForm_one : initialForm v 1 = 1 :=
  initialForm_of_eq_coe v (γ := 0) (by rw [v.map_one, WithTop.coe_zero])

@[simp, grind =] theorem initialForm_eq_zero_iff (x : R) : initialForm v x = 0 ↔ v x = ⊤ := by
  cases hvx : v x with
  | top => simp [initialForm_of_eq_top v hvx]
  | coe γ =>
    rw [initialForm_of_eq_coe v hvx]
    refine ⟨fun h ↦ ?_, fun htop ↦ absurd htop WithTop.coe_ne_top⟩
    have hlt := (gradedPieceMk_eq_zero_iff v x (le_of_eq hvx.symm)).mp
      (by simpa using congrArg (fun z : GradedRing v ↦ z γ) h)
    rw [hvx] at hlt; exact absurd hlt (lt_irrefl _)

theorem initialForm_ne_zero_iff (x : R) : initialForm v x ≠ 0 ↔ v x ≠ ⊤ :=
  not_congr (initialForm_eq_zero_iff v x)

theorem isHomogeneous_initialForm (x : R) : IsHomogeneous v (initialForm v x) := by
  cases hvx : v x with
  | top => rw [initialForm_of_eq_top v hvx]; exact isHomogeneous_zero v
  | coe γ => rw [initialForm_of_eq_coe v hvx]; exact isHomogeneous_of v γ _

/-- Every homogeneous element `z : GradedRing v` equals `initialForm v x` for some `x : R`. -/
theorem exists_initialForm_eq_of_isHomogeneous {z : GradedRing v} (hz : IsHomogeneous v z) :
    ∃ x : R, initialForm v x = z := by
  rcases hz with ⟨γ, c, rfl⟩
  by_cases hc : c = 0
  · exact ⟨0, by rw [initialForm_zero, hc, _root_.map_zero]⟩
  · obtain ⟨x, hx, rfl⟩ := gradedPieceMk_surjective v γ c
    exact ⟨x, initialForm_of_eq_coe v ((gradedPieceMk_ne_zero_iff v x hx).mp hc)⟩

/-- Multiplicativity of `PaperLib.AddValuation.initialForm`. -/
@[simp] theorem initialForm_mul (x y : R) :
    initialForm v (x * y) = initialForm v x * initialForm v y := by
  cases hvx : v x with
  | top => rw [initialForm_of_eq_top v (by rw [v.map_mul, hvx, WithTop.top_add]),
      initialForm_of_eq_top v hvx, zero_mul]
  | coe γ => cases hvy : v y with
    | top => rw [initialForm_of_eq_top v (by rw [v.map_mul, hvy, WithTop.add_top]),
        initialForm_of_eq_top v hvy, mul_zero]
    | coe δ => rw [initialForm_of_eq_coe v (by rw [v.map_mul, hvx, hvy, WithTop.coe_add]),
        initialForm_of_eq_coe v hvx, initialForm_of_eq_coe v hvy, of_mul_of, gradedMul_mk]

@[simp] theorem initialForm_pow (x : R) (n : ℕ) :
    initialForm v (x ^ n) = initialForm v x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, initialForm_one]
  | succ n ih => rw [pow_succ, pow_succ, initialForm_mul, ih]

theorem initialForm_prod {ι : Type*} (s : Finset ι) (f : ι → R) :
    initialForm v (∏ i ∈ s, f i) = ∏ i ∈ s, initialForm v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, initialForm_one]
  | @insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, initialForm_mul, ih]

@[simp] theorem initialForm_neg (x : R) : initialForm v (-x) = -initialForm v x := by
  cases hvx : v x with
  | top => rw [initialForm_of_eq_top v (by rw [v.map_neg, hvx]),
      initialForm_of_eq_top v hvx, neg_zero]
  | coe γ =>
    rw [initialForm_of_eq_coe v (by rw [v.map_neg, hvx]), initialForm_of_eq_coe v hvx,
      ← _root_.map_neg]
    exact congrArg (DirectSum.of (GradedPiece v) γ) (gradedPieceMk_neg v (le_of_eq hvx.symm))

/-- Equality criterion for initial forms across all elements of `R` (including `v.supp`). -/
theorem initialForm_eq_iff (x y : R) :
    initialForm v x = initialForm v y ↔ (v x = ⊤ ∧ v y = ⊤) ∨ v x < v (x - y) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases hvx : v x with
    | top => exact Or.inl ⟨rfl, (initialForm_eq_zero_iff v y).mp
        ((initialForm_of_eq_top v hvx).symm.trans h).symm⟩
    | coe γ =>
      right; cases hvy : v y with
      | top => exact absurd (hvx.symm.trans ((initialForm_eq_zero_iff v x).mp
          (h.trans (initialForm_of_eq_top v hvy)))) WithTop.coe_ne_top
      | coe δ =>
        rw [initialForm_of_eq_coe v hvx, initialForm_of_eq_coe v hvy] at h
        have hgd : γ = δ := Classical.byContradiction fun hne ↦ by
          have h0 := congrArg (fun z : GradedRing v ↦ z γ) h
          rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne δ γ _ hne] at h0
          exact ((gradedPieceMk_ne_zero_iff v x _).mpr hvx) h0
        subst hgd
        exact (gradedPieceMk_eq_iff v (le_of_eq hvx.symm) (le_of_eq hvy.symm)).mp
          (by simpa using congrArg (fun z : GradedRing v ↦ z γ) h)
  · rintro (⟨hx, hy⟩ | hlt)
    · rw [initialForm_of_eq_top v hx, initialForm_of_eq_top v hy]
    · obtain ⟨γ, hvx⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
      have hvx' : v x = (γ : WithTop Γ) := hvx.symm
      have hvy : v y = (γ : WithTop Γ) := by
        rw [show y = x - (x - y) by ring, v.map_sub_eq_of_lt_left hlt, hvx']
      rw [initialForm_of_eq_coe v hvx', initialForm_of_eq_coe v hvy]
      exact congrArg (DirectSum.of (GradedPiece v) γ)
        ((gradedPieceMk_eq_iff v (le_of_eq hvx'.symm) (le_of_eq hvy.symm)).mpr (hvx' ▸ hlt))

theorem initialForm_eq_iff_of_ne_top {x y : R} (hx : v x ≠ ⊤) :
    initialForm v x = initialForm v y ↔ v x < v (x - y) := by
  rw [initialForm_eq_iff v x y]; exact ⟨fun h ↦ h.resolve_left (fun htop ↦ hx htop.1), Or.inr⟩

/-- Strict left dominance: if `v x < v y`, then `initialForm v (x + y) = initialForm v x`. -/
theorem initialForm_add_eq_left_of_lt {x y : R} (hlt : v x < v y) :
    initialForm v (x + y) = initialForm v x := by
  symm; rw [initialForm_eq_iff_of_ne_top v hlt.ne_top]
  simpa [sub_add_cancel_left, v.map_neg] using hlt

/-- Strict right dominance: if `v y < v x`, then `initialForm v (x + y) = initialForm v y`. -/
theorem initialForm_add_eq_right_of_lt {x y : R} (hlt : v y < v x) :
    initialForm v (x + y) = initialForm v y := by
  rw [add_comm]; exact initialForm_add_eq_left_of_lt v hlt

/-- Equal-valuation additivity without cancellation: if `v x = v y` and `v (x + y) = v x`,
then `initialForm v (x + y) = initialForm v x + initialForm v y`. -/
theorem initialForm_add_eq_add_of_eq {x y : R} (hxy : v x = v y) (hsum : v (x + y) = v x) :
    initialForm v (x + y) = initialForm v x + initialForm v y := by
  cases hvx : v x with
  | top => rw [initialForm_of_eq_top v (hsum.trans hvx), initialForm_of_eq_top v hvx,
      initialForm_of_eq_top v (hxy.symm.trans hvx), add_zero]
  | coe γ =>
    rw [initialForm_of_eq_coe v (hsum.trans hvx), initialForm_of_eq_coe v hvx,
      initialForm_of_eq_coe v (hxy.symm.trans hvx), ← _root_.map_add]
    exact congrArg (DirectSum.of (GradedPiece v) γ)
      (gradedPieceMk_add v (le_of_eq hvx.symm) (le_of_eq (hxy.symm.trans hvx).symm))

/-- Cancellation criterion: whenever `v x ≠ ⊤`, `initialForm v x + initialForm v y = 0`
if and only if `v x < v (x + y)`. -/
theorem initialForm_add_eq_zero_iff {x y : R} (hx : v x ≠ ⊤) :
    initialForm v x + initialForm v y = 0 ↔ v x < v (x + y) := by
  rw [add_eq_zero_iff_eq_neg, ← initialForm_neg,
    initialForm_eq_iff_of_ne_top v hx, sub_neg_eq_add]

/-- Finite-sum initial form formula: if `γ ≤ v (f i)` for all `i ∈ s` and `v (∑ i ∈ s, f i) = γ`,
then `initialForm v (∑ i ∈ s, f i)` is the sum of `initialForm v (f i)` over minimizing terms. -/
theorem initialForm_sum_eq_sum_of_min {ι : Type*} {s : Finset ι} {f : ι → R} {γ : Γ}
    (hmin : ∀ i ∈ s, (γ : WithTop Γ) ≤ v (f i)) (hsum : v (∑ i ∈ s, f i) = (γ : WithTop Γ)) :
    initialForm v (∑ i ∈ s, f i) =
      ∑ i ∈ s.filter (fun i ↦ v (f i) = (γ : WithTop Γ)), initialForm v (f i) := by
  rw [initialForm_of_eq_coe v hsum]
  change DirectSum.of (GradedPiece v) γ (gradedPieceMk v (∑ i ∈ s, f i) (v.map_le_sum hmin)) = _
  rw [gradedPieceMk_sum v hmin, _root_.map_sum]
  have hterm : ∀ i : s,
      DirectSum.of (GradedPiece v) γ (gradedPieceMk v (f i.1) (hmin i.1 i.2)) =
        if v (f i.1) = (γ : WithTop Γ) then initialForm v (f i.1) else 0 := fun i ↦ by
    split_ifs with hfi
    · exact (initialForm_of_eq_coe v hfi).symm
    · rw [(gradedPieceMk_eq_zero_iff v (f i.1) (hmin i.1 i.2)).mpr
        (lt_of_le_of_ne (hmin i.1 i.2) (Ne.symm hfi)), _root_.map_zero]
  simp_rw [hterm]
  rw [Finset.sum_coe_sort s
    (fun i ↦ if v (f i) = (γ : WithTop Γ) then initialForm v (f i) else 0), Finset.sum_filter]

/-- Unique strict minimizer principle for initial forms (companion to
`AddValuation.map_sum_eq_of_lt`). -/
theorem initialForm_sum_eq_of_lt {ι : Type*} {s : Finset ι} {f : ι → R} {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hmin : ∀ i ∈ s, i ≠ i₀ → v (f i₀) < v (f i)) :
    initialForm v (∑ i ∈ s, f i) = initialForm v (f i₀) := by
  classical
  have hval := v.map_sum_eq_of_lt hi₀ hmin
  cases hv0 : v (f i₀) with
  | top => rw [initialForm_of_eq_top v (hval.trans hv0), initialForm_of_eq_top v hv0]
  | coe γ =>
    have hle : ∀ i ∈ s, (γ : WithTop Γ) ≤ v (f i) := fun i hi ↦
      if h : i = i₀ then h ▸ le_of_eq hv0.symm else hv0 ▸ le_of_lt (hmin i hi h)
    rw [initialForm_sum_eq_sum_of_min v hle (hval.trans hv0)]
    have hfilt : s.filter (fun i ↦ v (f i) = (γ : WithTop Γ)) = {i₀} := by
      ext i; rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hi, hvi⟩ ↦ by by_contra hne; exact (hmin i hi hne).ne (hv0.trans hvi.symm),
        fun h ↦ h ▸ ⟨hi₀, hv0⟩⟩
    rw [hfilt, Finset.sum_singleton]

-- ### Units and divisibility

/-- `initialForm v x` is a unit iff there exists `y : R` with `initialForm v (x * y) = 1`. -/
theorem isUnit_initialForm_iff (x : R) :
    IsUnit (initialForm v x) ↔ ∃ y : R, initialForm v (x * y) = 1 :=
  ⟨fun ⟨u, hu⟩ ↦ by
      obtain ⟨y, hy⟩ := exists_initialForm_eq_of_isHomogeneous v
        (isHomogeneous_of_isUnit v (Units.isUnit u⁻¹))
      exact ⟨y, by rw [initialForm_mul, ← hu, hy, Units.mul_inv]⟩,
    fun ⟨y, hy⟩ ↦ isUnit_iff_exists_inv.mpr ⟨initialForm v y, by rwa [← initialForm_mul]⟩⟩

/-- Valuation characterization of units: `IsUnit (initialForm v x) ↔ ∃ y, 0 < v (x * y - 1)`. -/
theorem isUnit_initialForm_iff_exists_zero_lt (x : R) :
    IsUnit (initialForm v x) ↔ ∃ y : R, (0 : WithTop Γ) < v (x * y - 1) := by
  rw [isUnit_initialForm_iff v x]; refine exists_congr fun y ↦ ?_
  have h1 : v (1 : R) ≠ ⊤ := by rw [v.map_one]; exact WithTop.coe_ne_top
  rw [eq_comm, ← initialForm_one v, initialForm_eq_iff_of_ne_top v h1, v.map_one, v.map_sub_swap]

/-- Every unit of `R` has unit initial form in `GradedRing v`. -/
theorem isUnit_initialForm_of_isUnit {x : R} (hx : IsUnit x) : IsUnit (initialForm v x) := by
  rcases hx with ⟨u, rfl⟩
  exact (isUnit_initialForm_iff v _).mpr ⟨(u⁻¹ : Rˣ), by rw [Units.mul_inv, initialForm_one]⟩

/-- Divisibility characterization for initial forms across all `x, y : R`. -/
theorem dvd_initialForm_iff (x y : R) :
    initialForm v x ∣ initialForm v y ↔ v y = ⊤ ∨ ∃ z : R, v y < v (y - x * z) := by
  by_cases hvy : v y = ⊤
  · simp [hvy, initialForm_of_eq_top v hvy]
  · simp only [hvy, false_or]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ⟨initialForm v z, by
      rw [← initialForm_mul]; exact (initialForm_eq_iff_of_ne_top v hvy).mpr hz⟩⟩
    obtain ⟨z, rfl⟩ := exists_initialForm_eq_of_isHomogeneous v
      (isHomogeneous_of_mul_eq v hw.symm ((initialForm_ne_zero_iff v y).mpr hvy)
        (isHomogeneous_initialForm v y)).2
    exact ⟨z, (initialForm_eq_iff_of_ne_top v hvy).mp (by rwa [initialForm_mul])⟩

theorem dvd_initialForm_iff_of_ne_top {x y : R} (hy : v y ≠ ⊤) :
    initialForm v x ∣ initialForm v y ↔ ∃ z : R, v y < v (y - x * z) := by
  rw [dvd_initialForm_iff v x y]; simp [hy]

/-- Association characterization for initial forms in `GradedRing v`. -/
theorem associated_initialForm_iff (x y : R) :
    Associated (initialForm v x) (initialForm v y) ↔
      ∃ u : R, IsUnit (initialForm v u) ∧ initialForm v (x * u) = initialForm v y :=
  ⟨fun ⟨u, hu⟩ ↦ by
      obtain ⟨r, hr⟩ := exists_initialForm_eq_of_isHomogeneous v
        (isHomogeneous_of_isUnit v u.isUnit)
      exact ⟨r, hr ▸ u.isUnit, by rw [initialForm_mul, hr, hu]⟩,
    fun ⟨_, ⟨w, hw⟩, hxy⟩ ↦ ⟨w, by rw [← hxy, initialForm_mul, hw]⟩⟩

/-- If `v.supp` is a maximal ideal of `R`, every `x : R` with `v x ≠ ⊤` has unit initial form. -/
theorem isUnit_initialForm_of_isMaximal_supp (hmax : v.supp.IsMaximal) {x : R} (hx : v x ≠ ⊤) :
    IsUnit (initialForm v x) := by
  obtain ⟨y, s, hs, hys⟩ := hmax.exists_inv (by rwa [v.mem_supp_iff] : x ∉ v.supp)
  rw [isUnit_initialForm_iff_exists_zero_lt]; refine ⟨y, ?_⟩
  have hsub : x * y - 1 = -s := by rw [mul_comm, ← hys]; ring
  rw [hsub, v.map_neg, (v.mem_supp_iff s).mp hs]; exact WithTop.coe_lt_top (0 : Γ)

/-- If `v.supp` is maximal, every nonzero homogeneous element of `GradedRing v` is a unit. -/
theorem isUnit_of_isHomogeneous_of_isMaximal_supp (hmax : v.supp.IsMaximal) {z : GradedRing v}
    (hz : IsHomogeneous v z) (hz0 : z ≠ 0) : IsUnit z := by
  obtain ⟨x, rfl⟩ := exists_initialForm_eq_of_isHomogeneous v hz
  exact isUnit_initialForm_of_isMaximal_supp v hmax ((initialForm_ne_zero_iff v x).mp hz0)
end GradedRingTheory

section FieldAndPolynomial
variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
/-- Over a field `K`, every nonzero element has unit initial form in `GradedRing v`. -/
theorem isUnit_initialForm_of_field (v : AddValuation K (WithTop Γ)) {x : K} (hx : x ≠ 0) :
    IsUnit (initialForm v x) := isUnit_initialForm_of_isUnit v (isUnit_iff_ne_zero.mpr hx)

/-- **Non-Krull case over `K[X]`**: if `v.supp ≠ ⊥`, every `f : K[X]` with `v f ≠ ⊤` has unit
initial form. -/
theorem isUnit_initialForm_of_not_isKrull (v : AddValuation K[X] (WithTop Γ))
    (hsupp : v.supp ≠ ⊥) {f : K[X]} (hf : v f ≠ ⊤) : IsUnit (initialForm v f) :=
  isUnit_initialForm_of_isMaximal_supp v (IsPrime.to_maximal_ideal hsupp) hf

/-- **Non-Krull case over `K[X]`**: if `v.supp ≠ ⊥`, every nonzero homogeneous element of
`GradedRing v` is a unit. -/
theorem isUnit_of_isHomogeneous_of_not_isKrull (v : AddValuation K[X] (WithTop Γ))
    (hsupp : v.supp ≠ ⊥) {z : GradedRing v} (hz : IsHomogeneous v z) (hz0 : z ≠ 0) : IsUnit z :=
  isUnit_of_isHomogeneous_of_isMaximal_supp v (IsPrime.to_maximal_ideal hsupp) hz hz0
end FieldAndPolynomial

section NonVacuityWitnesses

private noncomputable def negDegreeValuation {K : Type*} [Field K] [DecidableEq K] :
    AddValuation K[X] (WithTop ℤ) :=
  _root_.AddValuation.of (fun f ↦ if f = 0 then ⊤ else (-(f.natDegree : ℤ) : ℤ))
    (by simp) (by simp)
    (fun f g ↦ by
      by_cases hfg : f + g = 0; · simp [hfg]
      by_cases hf : f = 0; · simp [hf]
      by_cases hg : g = 0; · simp [hg]
      simp only [hf, hg, hfg, ↓reduceIte, min_le_iff]
      exact (le_max_iff.mp (Polynomial.natDegree_add_le f g)).imp
        (fun h ↦ WithTop.coe_le_coe.mpr (by omega)) (fun h ↦ WithTop.coe_le_coe.mpr (by omega)))
    (fun f g ↦ by
      by_cases hf : f = 0; · simp [hf]
      by_cases hg : g = 0; · simp [hg]
      have hfg := mul_ne_zero hf hg
      simp only [hf, hg, hfg, ↓reduceIte, ← WithTop.coe_add, WithTop.coe_eq_coe]
      rw [Polynomial.natDegree_mul hf hg]; omega)

/-- Non-vacuity witness on `ℚ[X]`: for the minus-degree valuation `v`, `initialForm v X` is
nonzero, homogeneous, and not a unit, `initialForm v 1` is a unit, and
`initialForm v 1 + initialForm v X` is not homogeneous. -/
theorem exists_initialForm_X_not_isUnit_and_not_isHomogeneous_ratPoly :
    ∃ v : AddValuation ℚ[X] (WithTop ℤ),
      initialForm v Polynomial.X ≠ 0 ∧ IsHomogeneous v (initialForm v Polynomial.X) ∧
      ¬ IsUnit (initialForm v Polynomial.X) ∧ IsUnit (initialForm v 1) ∧
      ¬ IsHomogeneous v (initialForm v 1 + initialForm v Polynomial.X) := by
  let v : AddValuation ℚ[X] (WithTop ℤ) := negDegreeValuation
  have hvX : v Polynomial.X = ((-1 : ℤ) : WithTop ℤ) := by
    change (if (Polynomial.X : ℚ[X]) = 0 then (⊤ : WithTop ℤ)
      else (-((Polynomial.X : ℚ[X]).natDegree : ℤ) : ℤ)) = ((-1 : ℤ) : WithTop ℤ)
    simp [Polynomial.X_ne_zero]
  refine ⟨v, (initialForm_ne_zero_iff v _).mpr (hvX ▸ WithTop.coe_ne_top),
    isHomogeneous_initialForm v Polynomial.X, ?_, initialForm_one v ▸ isUnit_one, ?_⟩
  · rw [isUnit_initialForm_iff_exists_zero_lt]; rintro ⟨y, hy⟩
    have hxy0 : Polynomial.X * y - 1 ≠ 0 := fun h0 ↦ by
      have hev := congrArg (Polynomial.eval 0) h0; simp at hev
    change (0 : WithTop ℤ) < (if Polynomial.X * y - 1 = 0 then (⊤ : WithTop ℤ)
      else (-(Polynomial.X * y - 1).natDegree : ℤ)) at hy
    rw [ite_eq_right hxy0, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hy; omega
  · rintro ⟨γ, c, h⟩
    have hv1 : v 1 = ((0 : ℤ) : WithTop ℤ) := by rw [v.map_one, WithTop.coe_zero]
    have huniq : ∀ δ : ℤ, (initialForm v 1 + initialForm v Polynomial.X) δ ≠ 0 → γ = δ :=
      fun δ hδ ↦ Classical.byContradiction fun hne ↦ by
        rw [h, DirectSum.of_eq_of_ne γ δ c (Ne.symm hne)] at hδ; exact hδ rfl
    have hγ0 : γ = 0 := huniq 0 <| by
      rw [DFinsupp.add_apply, initialForm_of_eq_coe v hv1, initialForm_of_eq_coe v hvX,
        DirectSum.of_eq_same, DirectSum.of_eq_of_ne (-1 : ℤ) 0 _ (by decide), add_zero]
      exact gradedOne_ne_zero v
    have hγm1 : γ = -1 := huniq (-1) <| by
      rw [DFinsupp.add_apply, initialForm_of_eq_coe v hv1, initialForm_of_eq_coe v hvX,
        DirectSum.of_eq_of_ne (0 : ℤ) (-1) _ (by decide), DirectSum.of_eq_same, zero_add]
      exact (gradedPieceMk_ne_zero_iff v Polynomial.X _).mpr hvX
    omega

private def trivialFieldValuation {K : Type*} [Field K] [DecidableEq K] :
    AddValuation K (WithTop ℤ) :=
  _root_.AddValuation.of (fun x ↦ if x = 0 then ⊤ else (0 : WithTop ℤ)) (by simp) (by simp)
    (fun x y ↦ by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      by_cases hxy : x + y = 0 <;> simp [hx, hy, hxy])
    (fun x y ↦ by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy])

/-- Non-Krull witness on `ℚ[X]`: pullback of the trivial valuation on `ℚ` along evaluation at `0`
satisfies `v.supp ≠ ⊥`, `initialForm v (X + 1) ≠ 0`, and `IsUnit (initialForm v (X + 1))`. -/
theorem exists_not_isKrull_isUnit_initialForm_ratPoly :
    ∃ v : AddValuation ℚ[X] (WithTop ℤ),
      v.supp ≠ ⊥ ∧ initialForm v (Polynomial.X + 1) ≠ 0 ∧
      IsUnit (initialForm v (Polynomial.X + 1)) := by
  let v := trivialFieldValuation.comap (Polynomial.evalRingHom (0 : ℚ))
  have hsupp : v.supp ≠ ⊥ := fun hbot ↦ by
    have hX : Polynomial.X ∈ v.supp := by
      rw [v.mem_supp_iff]
      change (if Polynomial.eval (0 : ℚ) Polynomial.X = 0 then (⊤ : WithTop ℤ) else 0) = ⊤; simp
    rw [hbot, Ideal.mem_bot] at hX; exact Polynomial.X_ne_zero hX
  have hne : v (Polynomial.X + 1) ≠ ⊤ := by
    change (if Polynomial.eval (0 : ℚ) (Polynomial.X + 1) = 0 then (⊤ : WithTop ℤ) else 0) ≠ ⊤; simp
  exact ⟨v, hsupp, (initialForm_ne_zero_iff v _).mpr hne,
    isUnit_initialForm_of_not_isKrull v hsupp hne⟩

end NonVacuityWitnesses

end PaperLib.AddValuation
