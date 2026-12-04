/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.RankNullity

import Mathlib.Basic.Real.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Rank-Nullity and Grassmann Codimension Formulas for Subspace Intersections

Preimage-intersection and quotient-range linear equivalences, cardinal and finite-rank intersection
identities, Grassmann codimension bounds, and codisjoint equality for submodules and linear-map
ranges without assuming the ambient module is finitely generated.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Submodule.comapRangeEquivInfRange`: canonical `R`-linear equivalence
  `W.comap (LinearMap.range φ).subtype ≃ₗ[R] ↥(W ⊓ LinearMap.range φ)` over a semiring `R`.
* `PaperLib.Submodule.quotComapRangeEquivRangeMkQComp`: canonical `R`-linear equivalence
  `(LinearMap.range φ ⧸ W.comap (LinearMap.range φ).subtype) ≃ₗ[R]
  LinearMap.range (W.mkQ.comp φ)` over a ring `R`.

## Main results

* `PaperLib.Submodule.coe_comapRangeEquivInfRange_apply`,
  `PaperLib.Submodule.coe_comapRangeEquivInfRange_symm_apply`,
  `PaperLib.Submodule.rank_comap_range_subtype_eq_rank_inf_range`: elementwise action and cardinal
  rank invariance of `PaperLib.Submodule.comapRangeEquivInfRange`.
* `PaperLib.Submodule.coe_quotComapRangeEquivRangeMkQComp_mk`,
  `PaperLib.Submodule.quotComapRangeEquivRangeMkQComp_symm_apply`,
  `PaperLib.Submodule.rank_quotient_comap_range_eq_rank_range_mkQ_comp`,
  `PaperLib.Submodule.finrank_quotient_comap_range_eq_finrank_range_mkQ_comp`: coset action,
  inverse formula, and cardinal and finite-rank invariance of
  `PaperLib.Submodule.quotComapRangeEquivRangeMkQComp`.
* `PaperLib.Submodule.rank_range_mkQ_comp_add_rank_inf_range_eq_rank_range`,
  `PaperLib.Submodule.rank_le_rank_inf_add_rank_quotient`,
  `PaperLib.Submodule.rank_le_rank_inf_of_le_left`: cardinal rank intersection identity and
  relative Grassmann codimension bounds under `HasRankNullity`.
* `PaperLib.Submodule.finrank_range_mkQ_comp_add_finrank_inf_range_eq_finrank_range`,
  `PaperLib.Submodule.finrank_range_mkQ_comp_add_finrank_inf_range`,
  `PaperLib.Submodule.finrank_range_mapQ_eq_finrank_range_sub`,
  `PaperLib.Submodule.finrank_le_finrank_inf_add_finrank_quotient`,
  `PaperLib.Submodule.finrank_eq_finrank_inf_add_finrank_quotient_of_codisjoint`,
  `PaperLib.Submodule.finrank_le_finrank_inf_of_le_left`: finite-rank identities, quotient-map
  range formula, Grassmann codimension bounds, and codisjoint equality under `HasRankNullity` and
  `StrongRankCondition`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Softcover edition of the 2nd
  printing 1989, Springer-Verlag, Berlin, Ch. II, §§1–2 & §7, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. III, §§1–2 & §7, doi:10.1007/978-1-4613-0041-0,
  ISBN 978-0-387-95385-4.
* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics
  189, Springer New York, NY, Ch. 1, §§1A–1C, doi:10.1007/978-1-4612-0525-8.

## Tags

submodule, linear map, rank-nullity, Grassmann formula, codimension, intersection
-/

public section

open Submodule

namespace PaperLib.Submodule

universe w u v

/-! ### Preimage-intersection and quotient-range equivalences -/

section PreimageIntersectionEquiv

variable {R : Type w} {V : Type u} {U : Type v} [Semiring R] [AddCommMonoid V] [AddCommMonoid U]
  [Module R V] [Module R U]

/-- Given an `R`-linear map `φ : V →ₗ[R] U` over a semiring `R` and a submodule `W ≤ U`, the
preimage `W.comap (LinearMap.range φ).subtype` along the image inclusion is canonically
`R`-linearly equivalent to `W ⊓ LinearMap.range φ`. -/
@[expose]
noncomputable def comapRangeEquivInfRange (W : _root_.Submodule R U) (φ : V →ₗ[R] U) :
    ↥(W.comap (LinearMap.range φ).subtype) ≃ₗ[R] ↥(W ⊓ LinearMap.range φ) :=
  LinearEquiv.ofEq _ _
      (by rw [comap_inf, comap_subtype_self, inf_top_eq] :
        W.comap (LinearMap.range φ).subtype =
          (W ⊓ LinearMap.range φ).comap (LinearMap.range φ).subtype) ≪≫ₗ
    _root_.Submodule.comapSubtypeEquivOfLe
      (inf_le_right : W ⊓ LinearMap.range φ ≤ LinearMap.range φ)

/-- `PaperLib.Submodule.comapRangeEquivInfRange` preserves the underlying element in `U`. -/
@[simp, grind =]
theorem coe_comapRangeEquivInfRange_apply (W : _root_.Submodule R U) (φ : V →ₗ[R] U)
    (x : ↥(W.comap (LinearMap.range φ).subtype)) :
    (comapRangeEquivInfRange W φ x : U) = ((x : LinearMap.range φ) : U) :=
  rfl

/-- The inverse of `PaperLib.Submodule.comapRangeEquivInfRange` preserves the underlying element
in `U`. -/
@[simp, grind =]
theorem coe_comapRangeEquivInfRange_symm_apply (W : _root_.Submodule R U) (φ : V →ₗ[R] U)
    (x : ↥(W ⊓ LinearMap.range φ)) :
    (((comapRangeEquivInfRange W φ).symm x :
      ↥(W.comap (LinearMap.range φ).subtype)) : U) = (x : U) :=
  rfl

/-- Over a semiring `R`, `Module.rank` of `W.comap (LinearMap.range φ).subtype` equals
`Module.rank` of `W ⊓ LinearMap.range φ` without `Cardinal.lift`. -/
theorem rank_comap_range_subtype_eq_rank_inf_range (W : _root_.Submodule R U) (φ : V →ₗ[R] U) :
    Module.rank R ↥(W.comap (LinearMap.range φ).subtype) =
      Module.rank R ↥(W ⊓ LinearMap.range φ) :=
  (comapRangeEquivInfRange W φ).rank_eq

end PreimageIntersectionEquiv

section QuotientRangeEquiv

variable {R : Type w} {V : Type u} {U : Type v} [Ring R] [AddCommMonoid V] [AddCommGroup U]
  [Module R V] [Module R U]

/-- Given an `R`-linear map `φ : V →ₗ[R] U` from an additive-monoid `R`-module `V` to an
additive-group `R`-module `U` over a ring `R` and a submodule `W ≤ U`, the first isomorphism
equivalence for `W.mkQ.comp (LinearMap.range φ).subtype` identifies
`LinearMap.range φ ⧸ W.comap (LinearMap.range φ).subtype` with `LinearMap.range (W.mkQ.comp φ)`.
-/
@[expose]
noncomputable def quotComapRangeEquivRangeMkQComp (W : _root_.Submodule R U) (φ : V →ₗ[R] U) :
    (LinearMap.range φ ⧸ W.comap (LinearMap.range φ).subtype) ≃ₗ[R]
      LinearMap.range (W.mkQ.comp φ) :=
  _root_.Submodule.quotEquivOfEq _ _ (by rw [LinearMap.ker_comp, ker_mkQ]) ≪≫ₗ
    (W.mkQ.comp (LinearMap.range φ).subtype).quotKerEquivRange ≪≫ₗ
    LinearEquiv.ofEq _ _
      (by rw [LinearMap.range_comp, LinearMap.range_comp, range_subtype])

/-- `PaperLib.Submodule.quotComapRangeEquivRangeMkQComp` sends the coset of `x : LinearMap.range φ`
to `Submodule.Quotient.mk (x : U)` in `U ⧸ W`. -/
@[simp, grind =]
theorem coe_quotComapRangeEquivRangeMkQComp_mk (W : _root_.Submodule R U) (φ : V →ₗ[R] U)
    (x : LinearMap.range φ) :
    (quotComapRangeEquivRangeMkQComp W φ (_root_.Submodule.Quotient.mk x) : U ⧸ W) =
      _root_.Submodule.Quotient.mk (x : U) :=
  rfl

/-- The inverse of `PaperLib.Submodule.quotComapRangeEquivRangeMkQComp` sends
`Submodule.Quotient.mk (φ v)` back to the coset of `φ v` in
`LinearMap.range φ ⧸ W.comap (LinearMap.range φ).subtype`. -/
@[simp, grind =]
theorem quotComapRangeEquivRangeMkQComp_symm_apply (W : _root_.Submodule R U) (φ : V →ₗ[R] U)
    (v : V) (hv : _root_.Submodule.Quotient.mk (φ v) ∈ LinearMap.range (W.mkQ.comp φ)) :
    (quotComapRangeEquivRangeMkQComp W φ).symm ⟨_root_.Submodule.Quotient.mk (φ v), hv⟩ =
      _root_.Submodule.Quotient.mk ⟨φ v, LinearMap.mem_range_self φ v⟩ := by
  apply (quotComapRangeEquivRangeMkQComp W φ).injective
  ext
  simp

/-- Over a ring `R`, `Module.rank` of `LinearMap.range φ ⧸ W.comap (LinearMap.range φ).subtype`
equals `Module.rank` of `LinearMap.range (W.mkQ.comp φ)`. -/
theorem rank_quotient_comap_range_eq_rank_range_mkQ_comp (W : _root_.Submodule R U)
    (φ : V →ₗ[R] U) :
    Module.rank R (LinearMap.range φ ⧸ W.comap (LinearMap.range φ).subtype) =
      Module.rank R (LinearMap.range (W.mkQ.comp φ)) :=
  (quotComapRangeEquivRangeMkQComp W φ).rank_eq

/-- Over a ring `R`, `Module.finrank` of `LinearMap.range φ ⧸ W.comap (LinearMap.range φ).subtype`
equals `Module.finrank` of `LinearMap.range (W.mkQ.comp φ)` (both `0` when the cardinal rank is
infinite). -/
theorem finrank_quotient_comap_range_eq_finrank_range_mkQ_comp (W : _root_.Submodule R U)
    (φ : V →ₗ[R] U) :
    Module.finrank R (LinearMap.range φ ⧸ W.comap (LinearMap.range φ).subtype) =
      Module.finrank R (LinearMap.range (W.mkQ.comp φ)) :=
  (quotComapRangeEquivRangeMkQComp W φ).finrank_eq

end QuotientRangeEquiv

/-! ### Cardinal rank identities and Grassmann codimension bounds -/

section CardinalRankIntersection

variable {R : Type w} {V : Type u} {U : Type v} [Ring R] [HasRankNullity.{v} R]
  [AddCommMonoid V] [AddCommGroup U] [Module R V] [Module R U]

/-- Over a ring `R` satisfying `HasRankNullity` at the universe of the additive-group `R`-module
`U`, for any `R`-linear map `φ : V →ₗ[R] U` from an additive-monoid `R`-module `V` and submodule
`W ≤ U`, `Module.rank R (LinearMap.range (W.mkQ.comp φ)) +
Module.rank R ↥(W ⊓ LinearMap.range φ) = Module.rank R (LinearMap.range φ)`. -/
theorem rank_range_mkQ_comp_add_rank_inf_range_eq_rank_range (φ : V →ₗ[R] U)
    (W : _root_.Submodule R U) :
    Module.rank R (LinearMap.range (W.mkQ.comp φ)) +
      Module.rank R ↥(W ⊓ LinearMap.range φ) =
      Module.rank R (LinearMap.range φ) := by
  rw [← rank_quotient_comap_range_eq_rank_range_mkQ_comp W φ,
    ← rank_comap_range_subtype_eq_rank_inf_range W φ]
  exact _root_.Submodule.rank_quotient_add_rank (W.comap (LinearMap.range φ).subtype)

/-- Cardinal Grassmann codimension inequality: over a ring `R` satisfying `HasRankNullity`, for any
submodules `W, K ≤ U` of an additive-group `R`-module `U`,
`Module.rank R W ≤ Module.rank R ↥(W ⊓ K) + Module.rank R (U ⧸ K)`. -/
theorem rank_le_rank_inf_add_rank_quotient (W K : _root_.Submodule R U) :
    Module.rank R W ≤ Module.rank R ↥(W ⊓ K) + Module.rank R (U ⧸ K) := by
  have h1 := rank_range_mkQ_comp_add_rank_inf_range_eq_rank_range W.subtype K
  rw [_root_.Submodule.range_subtype] at h1
  rw [← h1, add_comm]
  exact add_le_add
    (LinearEquiv.ofEq _ _ (inf_comm K W)).rank_eq.le
    (_root_.Submodule.rank_le (LinearMap.range (K.mkQ.comp W.subtype)))

/-- Relative cardinal Grassmann codimension inequality: over a ring `R` satisfying `HasRankNullity`,
for submodules `p ≤ q ≤ U` and `K ≤ U` of an additive-group `R`-module `U`,
`Module.rank R p ≤ Module.rank R ↥(p ⊓ K) + Module.rank R (q ⧸ K.comap q.subtype)`. -/
theorem rank_le_rank_inf_of_le_left {p q : _root_.Submodule R U} (K : _root_.Submodule R U)
    (hpq : p ≤ q) :
    Module.rank R p ≤ Module.rank R ↥(p ⊓ K) + Module.rank R (q ⧸ K.comap q.subtype) := by
  have hbound := rank_le_rank_inf_add_rank_quotient (p.comap q.subtype) (K.comap q.subtype)
  rw [(_root_.Submodule.comapSubtypeEquivOfLe hpq).rank_eq] at hbound
  have hinf :
      Module.rank R ↥(p.comap q.subtype ⊓ K.comap q.subtype) = Module.rank R ↥(p ⊓ K) := by
    rw [← _root_.Submodule.comap_inf]
    exact (_root_.Submodule.comapSubtypeEquivOfLe (inf_le_left.trans hpq)).rank_eq
  rwa [hinf] at hbound

end CardinalRankIntersection

/-! ### Finite-rank identities and Grassmann codimension bounds -/

section FinrankIntersection

variable {R : Type w} {V : Type u} {U : Type v} [Ring R] [HasRankNullity.{v} R]
  [StrongRankCondition R] [AddCommMonoid V] [AddCommGroup U] [Module R V] [Module R U]

/-- Over a ring `R` satisfying `HasRankNullity` and `StrongRankCondition`, for any `R`-linear map
`φ : V →ₗ[R] U` from an additive-monoid `R`-module `V` to an additive-group `R`-module `U` with
finitely generated image `LinearMap.range φ` and submodule `W ≤ U`,
`Module.finrank R (LinearMap.range (W.mkQ.comp φ)) +
Module.finrank R ↥(W ⊓ LinearMap.range φ) = Module.finrank R (LinearMap.range φ)`. -/
theorem finrank_range_mkQ_comp_add_finrank_inf_range_eq_finrank_range (φ : V →ₗ[R] U)
    [Module.Finite R (LinearMap.range φ)] (W : _root_.Submodule R U) :
    Module.finrank R (LinearMap.range (W.mkQ.comp φ)) +
      Module.finrank R ↥(W ⊓ LinearMap.range φ) =
      Module.finrank R (LinearMap.range φ) := by
  rw [← finrank_quotient_comap_range_eq_finrank_range_mkQ_comp W φ,
    ← _root_.Submodule.finrank_comap_subtype W (LinearMap.range φ)]
  exact _root_.Submodule.finrank_quotient_add_finrank (W.comap (LinearMap.range φ).subtype)

/-- Over a ring `R` satisfying `HasRankNullity` and `StrongRankCondition`, for any injective
`R`-linear map `φ : V →ₗ[R] U` from a finitely generated additive-monoid `R`-module `V` to an
additive-group `R`-module `U` and submodule `W ≤ U`,
`Module.finrank R (LinearMap.range (W.mkQ.comp φ)) +
Module.finrank R ↥(W ⊓ LinearMap.range φ) = Module.finrank R V`. -/
theorem finrank_range_mkQ_comp_add_finrank_inf_range [Module.Finite R V]
    (φ : V →ₗ[R] U) (hφ : Function.Injective φ) (W : _root_.Submodule R U) :
    Module.finrank R (LinearMap.range (W.mkQ.comp φ)) +
      Module.finrank R ↥(W ⊓ LinearMap.range φ) =
      Module.finrank R V := by
  rw [finrank_range_mkQ_comp_add_finrank_inf_range_eq_finrank_range φ W,
    LinearMap.finrank_range_of_inj hφ]

end FinrankIntersection

section FinrankMapQ

variable {R : Type w} {V : Type u} {U : Type v} [Ring R] [HasRankNullity.{v} R]
  [StrongRankCondition R] [AddCommGroup V] [AddCommGroup U] [Module R V] [Module R U]

/-- Over a ring `R` satisfying `HasRankNullity` and `StrongRankCondition`, for any `R`-linear map
`φ : V →ₗ[R] U` between additive-group `R`-modules with finitely generated image
`LinearMap.range φ` and submodules `Λ ≤ V`, `W ≤ U` with `Λ ≤ W.comap φ`, the induced map
`Λ.mapQ W φ hΛ` satisfies `Module.finrank R (LinearMap.range (Λ.mapQ W φ hΛ)) =
Module.finrank R (LinearMap.range φ) - Module.finrank R ↥(W ⊓ LinearMap.range φ)`. -/
theorem finrank_range_mapQ_eq_finrank_range_sub (Λ : _root_.Submodule R V)
    (W : _root_.Submodule R U) (φ : V →ₗ[R] U) [Module.Finite R (LinearMap.range φ)]
    (hΛ : Λ ≤ W.comap φ) :
    Module.finrank R (LinearMap.range (Λ.mapQ W φ hΛ)) =
      Module.finrank R (LinearMap.range φ) - Module.finrank R ↥(W ⊓ LinearMap.range φ) := by
  rw [_root_.Submodule.range_mapQ, ← LinearMap.range_comp]
  have h := finrank_range_mkQ_comp_add_finrank_inf_range_eq_finrank_range φ W
  omega

end FinrankMapQ

section FinrankGrassmannBounds

variable {R : Type w} {U : Type v} [Ring R] [HasRankNullity.{v} R] [StrongRankCondition R]
  [AddCommGroup U] [Module R U]

private lemma finrank_range_mkQ_comp_subtype_add_finrank_inf (W K : _root_.Submodule R U)
    [Module.Finite R W] :
    Module.finrank R (LinearMap.range (K.mkQ.comp W.subtype)) + Module.finrank R ↥(W ⊓ K) =
      Module.finrank R W := by
  have h1 := finrank_range_mkQ_comp_add_finrank_inf_range W.subtype W.injective_subtype K
  rw [_root_.Submodule.range_subtype] at h1
  have h2 : Module.finrank R ↥(K ⊓ W) = Module.finrank R ↥(W ⊓ K) :=
    (LinearEquiv.ofEq _ _ (inf_comm K W)).finrank_eq
  omega

/-- Finite-rank Grassmann codimension inequality: over a ring `R` satisfying `HasRankNullity` and
`StrongRankCondition`, for any finitely generated submodule `W ≤ U` and submodule `K ≤ U` with
finitely generated quotient `U ⧸ K`,
`Module.finrank R W ≤ Module.finrank R ↥(W ⊓ K) + Module.finrank R (U ⧸ K)`. -/
theorem finrank_le_finrank_inf_add_finrank_quotient (W K : _root_.Submodule R U)
    [Module.Finite R W] [Module.Finite R (U ⧸ K)] :
    Module.finrank R W ≤ Module.finrank R ↥(W ⊓ K) + Module.finrank R (U ⧸ K) := by
  have h1 := finrank_range_mkQ_comp_subtype_add_finrank_inf W K
  have h2 : Module.finrank R (LinearMap.range (K.mkQ.comp W.subtype)) ≤
      Module.finrank R (U ⧸ K) :=
    _root_.Submodule.finrank_le _
  omega

/-- Finite-rank Grassmann codimension equality for codisjoint submodules: over a ring `R`
satisfying `HasRankNullity` and `StrongRankCondition`, if `W, K ≤ U` are codisjoint and `W` is
finitely generated over `R`, then
`Module.finrank R W = Module.finrank R ↥(W ⊓ K) + Module.finrank R (U ⧸ K)`. -/
theorem finrank_eq_finrank_inf_add_finrank_quotient_of_codisjoint {W K : _root_.Submodule R U}
    [Module.Finite R W] (hWK : Codisjoint W K) :
    Module.finrank R W = Module.finrank R ↥(W ⊓ K) + Module.finrank R (U ⧸ K) := by
  have h1 := finrank_range_mkQ_comp_subtype_add_finrank_inf W K
  have hrange : LinearMap.range (K.mkQ.comp W.subtype) = ⊤ := by
    rw [LinearMap.range_comp, _root_.Submodule.range_subtype, _root_.Submodule.map_mkQ_eq_top,
      sup_comm]
    exact codisjoint_iff.mp hWK
  have h2 : Module.finrank R (LinearMap.range (K.mkQ.comp W.subtype)) =
      Module.finrank R (U ⧸ K) := by
    rw [hrange, finrank_top]
  omega

/-- Relative finite-rank Grassmann codimension inequality: over a ring `R` satisfying
`HasRankNullity` and `StrongRankCondition`, for submodules `p ≤ q ≤ U` and `K ≤ U` with `p` and
`q ⧸ K.comap q.subtype` finitely generated over `R`,
`Module.finrank R p ≤ Module.finrank R ↥(p ⊓ K) + Module.finrank R (q ⧸ K.comap q.subtype)`. -/
theorem finrank_le_finrank_inf_of_le_left {p q : _root_.Submodule R U} (K : _root_.Submodule R U)
    (hpq : p ≤ q) [Module.Finite R p] [Module.Finite R (q ⧸ K.comap q.subtype)] :
    Module.finrank R p ≤ Module.finrank R ↥(p ⊓ K) + Module.finrank R (q ⧸ K.comap q.subtype) := by
  have hp_equiv := _root_.Submodule.comapSubtypeEquivOfLe hpq
  have : Module.Finite R ↥(p.comap q.subtype) := Module.Finite.equiv hp_equiv.symm
  have hbound :=
    finrank_le_finrank_inf_add_finrank_quotient (p.comap q.subtype) (K.comap q.subtype)
  have hp : Module.finrank R ↥(p.comap q.subtype) = Module.finrank R p := hp_equiv.finrank_eq
  have hinf : Module.finrank R ↥(p.comap q.subtype ⊓ K.comap q.subtype) =
      Module.finrank R ↥(p ⊓ K) := by
    rw [← _root_.Submodule.comap_inf]
    exact (_root_.Submodule.comapSubtypeEquivOfLe (inf_le_left.trans hpq)).finrank_eq
  omega

end FinrankGrassmannBounds

/-! ### Non-degenerate equality and strict-inequality examples over `ℝ` -/

section RealGrassmannExamples

-- Complementary lines `ℝ × {0}` and `{0} × ℝ` in `ℝ × ℝ` attain equality in the Grassmann bound.
example :
    ∃ W K : _root_.Submodule ℝ (ℝ × ℝ),
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧ W ⊓ K = ⊥ ∧ Codisjoint W K ∧
        Module.finrank ℝ W = Module.finrank ℝ ↥(W ⊓ K) + Module.finrank ℝ ((ℝ × ℝ) ⧸ K) := by
  let W : _root_.Submodule ℝ (ℝ × ℝ) := LinearMap.range (LinearMap.inl ℝ ℝ ℝ)
  let K : _root_.Submodule ℝ (ℝ × ℝ) := LinearMap.range (LinearMap.inr ℝ ℝ ℝ)
  have hbot : W ⊓ K = ⊥ := by
    ext ⟨x, y⟩
    simp only [W, K, _root_.Submodule.mem_inf, LinearMap.mem_range, LinearMap.inl_apply,
      LinearMap.inr_apply, Prod.mk.injEq, _root_.Submodule.mem_bot, Prod.mk_eq_zero]
    constructor
    · rintro ⟨⟨_, rfl, hy⟩, ⟨_, hx, rfl⟩⟩
      exact ⟨hx.symm, hy.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩
  have hcod : Codisjoint W K := by
    refine codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨x, y⟩ _ ↦ _root_.Submodule.mem_sup.mpr ?_)
    exact ⟨(x, 0), ⟨x, rfl⟩, (0, y), ⟨y, rfl⟩, by simp⟩
  refine ⟨W, K, ?_, ?_, ?_, ?_, hbot, hcod,
    finrank_eq_finrank_inf_add_finrank_quotient_of_codisjoint hcod⟩
  · intro hW
    have hmem : ((1 : ℝ), (0 : ℝ)) ∈ W := ⟨1, rfl⟩
    simp [hW] at hmem
  · intro hW
    have hmem : ((0 : ℝ), (1 : ℝ)) ∈ (⊤ : _root_.Submodule ℝ (ℝ × ℝ)) := trivial
    rw [← hW] at hmem
    rcases hmem with ⟨_, hx⟩
    exact one_ne_zero (congrArg Prod.snd hx).symm
  · intro hK
    have hmem : ((0 : ℝ), (1 : ℝ)) ∈ K := ⟨1, rfl⟩
    simp [hK] at hmem
  · intro hK
    have hmem : ((1 : ℝ), (0 : ℝ)) ∈ (⊤ : _root_.Submodule ℝ (ℝ × ℝ)) := trivial
    rw [← hK] at hmem
    rcases hmem with ⟨_, hy⟩
    exact one_ne_zero (congrArg Prod.fst hy).symm

-- Coordinate axes `ℝ × {(0, 0)}` and `{0} × (ℝ × {0})` in `ℝ × (ℝ × ℝ)` give strict inequality.
example :
    ∃ W K : _root_.Submodule ℝ (ℝ × (ℝ × ℝ)),
      W ≠ ⊥ ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧ W ⊓ K = ⊥ ∧
        Module.finrank ℝ W <
          Module.finrank ℝ ↥(W ⊓ K) + Module.finrank ℝ ((ℝ × (ℝ × ℝ)) ⧸ K) := by
  let W : _root_.Submodule ℝ (ℝ × (ℝ × ℝ)) := LinearMap.range (LinearMap.inl ℝ ℝ (ℝ × ℝ))
  let K : _root_.Submodule ℝ (ℝ × (ℝ × ℝ)) :=
    (⊥ : _root_.Submodule ℝ ℝ).prod (LinearMap.range (LinearMap.inl ℝ ℝ ℝ))
  have hbot : W ⊓ K = ⊥ := by
    ext ⟨x, y, z⟩
    simp only [W, K, _root_.Submodule.mem_inf, LinearMap.mem_range, LinearMap.inl_apply,
      _root_.Submodule.mem_prod, _root_.Submodule.mem_bot, Prod.mk.injEq, Prod.mk_eq_zero]
    constructor
    · rintro ⟨⟨_, rfl, hyz⟩, hx, ⟨_, _⟩⟩
      exact ⟨hx, congrArg Prod.fst hyz.symm, congrArg Prod.snd hyz.symm⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨⟨0, rfl, rfl⟩, rfl, ⟨0, rfl, rfl⟩⟩
  refine ⟨W, K, ?_, ?_, ?_, hbot, ?_⟩
  · intro hW
    have hmem : ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) ∈ W := ⟨1, rfl⟩
    simp [hW] at hmem
  · intro hK
    have hmem : ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) ∈ K := ⟨rfl, ⟨1, rfl⟩⟩
    simp [hK] at hmem
  · intro hK
    have hmem : ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) ∈ (⊤ : _root_.Submodule ℝ (ℝ × (ℝ × ℝ))) := trivial
    rw [← hK, _root_.Submodule.mem_prod, _root_.Submodule.mem_bot] at hmem
    exact one_ne_zero hmem.1
  · have hW : Module.finrank ℝ W = 1 := by
      rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, CommSemiring.finrank_self]
    have hK : Module.finrank ℝ K = 1 := by
      rw [(_root_.Submodule.prodEquiv (⊥ : _root_.Submodule ℝ ℝ)
          (LinearMap.range (LinearMap.inl ℝ ℝ ℝ))).finrank_eq,
        Module.finrank_prod, finrank_bot,
        LinearMap.finrank_range_of_inj LinearMap.inl_injective, CommSemiring.finrank_self]
    have hamb : Module.finrank ℝ (ℝ × (ℝ × ℝ)) = 3 := by
      rw [Module.finrank_prod, Module.finrank_prod, CommSemiring.finrank_self]
    have hquot := _root_.Submodule.finrank_quotient_add_finrank K
    have hinf : Module.finrank ℝ ↥(W ⊓ K) = 0 := by rw [hbot, finrank_bot]
    omega

end RealGrassmannExamples

end PaperLib.Submodule
