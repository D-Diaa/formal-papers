/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import PaperLib.RingTheory.StanleyDepth.Basic
public import PaperLib.RingTheory.StanleyReisner.Defs

import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.CoordinateSubspace
import PaperLib.RingTheory.Depth.Exact
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.GradedResolution.HomogeneousDepth
import PaperLib.RingTheory.GradedResolution.MonomialDepth
import PaperLib.RingTheory.StanleyDepth.IntervalPartition
import PaperLib.RingTheory.StanleyReisner.ConePartition
import PaperLib.RingTheory.StanleyReisner.MonomialSize
import TauCeti.RingTheory.Depth.Basic

/-!
# Variable Splitting and Popescu's Splitting Lemmas

This module develops variable-splitting techniques for monomial ideals and subquotients in
`MvPolynomial σ K` over a field `K` on finitely many variables `σ`, codimension-one graded depth
upper bounds, and Popescu's "good" and "bad" splitting lemmas, proved under standard Lean axioms.

## Main definitions

* `MvPolynomial.splitBaseIdeal`: pullback of `T : Ideal (MvPolynomial σ R)` along variable
  inclusion from `{u : σ // u ≠ v}`.
* `MvPolynomial.splitColonIdeal`: pullback of `T.colon {X v}` along variable inclusion from
  `{u : σ // u ≠ v}`.

## Main results

* `MvPolynomial.IsSquarefreeMonomialIdeal.eq_map_splitBaseIdeal_sup_X_mul_splitColonIdeal`:
  canonical decomposition `T = Ideal.map ι (splitBaseIdeal T v) ⊔ Ideal.span {X v} *
  Ideal.map ι (splitColonIdeal T v)` for squarefree monomial ideals.
* `MvPolynomial.min_mvPolyGradedDepth_quotient_split_le`,
  `MvPolynomial.mvPolyGradedDepth_quotient_split_le_colon`,
  `MvPolynomial.mvPolyGradedDepth_quotient_split_le_subquotient`: exact-sequence graded depth
  comparisons for split monomial ideals.
* `MvPolynomial.mvPolyGradedDepth_quotient_le_splitBase_add_one`: codimension-1 graded depth
  upper bound `depth (S ⧸ T) ≤ depth (S' ⧸ splitBaseIdeal T v) + 1`.
* `MvPolynomial.min_stanleyDepth_ideal_split_le`,
  `MvPolynomial.min_stanleyDepth_ideal_subquot_split_le`,
  `MvPolynomial.min_stanleyDepth_quotient_split_le`,
  `MvPolynomial.min_stanleyDepth_quotient_subquot_split_le`: cone-splitting Stanley depth lower
  bounds.
* `MvPolynomial.stanleyDepth_ideal_le_of_good_split`,
  `MvPolynomial.stanleyDepth_ideal_le_of_bad_split`,
  `MvPolynomial.stanleyDepth_quotient_le_of_good_split`,
  `MvPolynomial.stanleyDepth_quotient_le_of_bad_split`: Popescu's "good" and "bad" splitting
  lemmas for monomial ideals and quotients.

## References

* J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics 260, Springer, 2011,
  `doi:10.1007/978-0-85729-106-6`.
* J. Herzog, M. Vlădoiu, and X. Zheng, "How to compute the Stanley depth of a monomial ideal",
  *J. Algebra* 322 (2009), `doi:10.1016/j.jalgebra.2008.01.006`.
* D. Popescu, "Stanley depth of multigraded modules", *J. Algebra* 321 (2009),
  `doi:10.1016/j.jalgebra.2009.03.009`.
* E. Miller and B. Sturmfels, *Combinatorial Commutative Algebra*, Graduate Texts in Mathematics
  227, Springer, 2005, `doi:10.1007/b138602`.
-/

public section

open scoped BigOperators DirectSum Pointwise

universe u v

namespace MvPolynomial

/-! ### 1. Variable-splitting ideals and short exact sequences -/

section SplittingIdeals

/-- Base ideal `T ∩ MvPolynomial {u : σ // u ≠ v} R` pulled back along `rename Subtype.val`. -/
noncomputable def splitBaseIdeal {R : Type*} [CommSemiring R] {σ : Type*}
    (T : Ideal (MvPolynomial σ R)) (v : σ) : Ideal (MvPolynomial {u : σ // u ≠ v} R) :=
  T.comap (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom

/-- Definitional unfolding of `MvPolynomial.splitBaseIdeal`. -/
lemma splitBaseIdeal_def {R : Type*} [CommSemiring R] {σ : Type*} (T : Ideal (MvPolynomial σ R))
    (v : σ) : splitBaseIdeal T v =
      T.comap (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom := by rfl

/-- Membership characterization for `MvPolynomial.splitBaseIdeal`. -/
@[simp, grind =]
theorem mem_splitBaseIdeal_iff {R : Type*} [CommSemiring R] {σ : Type*}
    {T : Ideal (MvPolynomial σ R)} {v : σ} {f : MvPolynomial {u : σ // u ≠ v} R} :
    f ∈ splitBaseIdeal T v ↔ rename (Subtype.val : {u : σ // u ≠ v} → σ) f ∈ T := by rfl

/-- Colon-split ideal `(T : X v) ∩ MvPolynomial {u : σ // u ≠ v} R` along `rename Subtype.val`. -/
noncomputable def splitColonIdeal {R : Type*} [CommRing R] {σ : Type*}
    (T : Ideal (MvPolynomial σ R)) (v : σ) : Ideal (MvPolynomial {u : σ // u ≠ v} R) :=
  (T.colon {X v}).comap (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom

/-- Definitional unfolding of `MvPolynomial.splitColonIdeal`. -/
lemma splitColonIdeal_def {R : Type*} [CommRing R] {σ : Type*} (T : Ideal (MvPolynomial σ R))
    (v : σ) : splitColonIdeal T v =
      (T.colon {X v}).comap (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom := by rfl

/-- Membership characterization for `MvPolynomial.splitColonIdeal`. -/
@[simp, grind =]
theorem mem_splitColonIdeal_iff {R : Type*} [CommRing R] {σ : Type*}
    {T : Ideal (MvPolynomial σ R)} {v : σ} {f : MvPolynomial {u : σ // u ≠ v} R} :
    f ∈ splitColonIdeal T v ↔ X v * rename (Subtype.val : {u : σ // u ≠ v} → σ) f ∈ T := by
  rw [splitColonIdeal_def, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]

/-- `splitBaseIdeal T v` is always contained in `splitColonIdeal T v`. -/
theorem splitBaseIdeal_le_splitColonIdeal {R : Type*} [CommRing R] {σ : Type*}
    (T : Ideal (MvPolynomial σ R)) (v : σ) : splitBaseIdeal T v ≤ splitColonIdeal T v :=
  fun _ hf ↦ (mem_splitColonIdeal_iff).mpr (T.mul_mem_left _ ((mem_splitBaseIdeal_iff).mp hf))

/-- `splitBaseIdeal T v` is a monomial ideal whenever `T` is a monomial ideal. -/
theorem isMonomialIdeal_splitBaseIdeal {R : Type*} [CommSemiring R] {σ : Type*}
    {T : Ideal (MvPolynomial σ R)} (hT : IsMonomialIdeal T) (v : σ) :
    IsMonomialIdeal (splitBaseIdeal T v) :=
  splitBaseIdeal_def T v ▸ isMonomialIdeal_comap_rename Subtype.val_injective hT

private lemma isSquarefree_of_subsingleton {R : Type*} [CommSemiring R] [Subsingleton R]
    {σ : Type*} (I : Ideal (MvPolynomial σ R)) : IsSquarefreeMonomialIdeal I :=
  isSquarefreeMonomialIdeal_iff.mpr ⟨{∅}, by ext x; simp [Subsingleton.elim x 0]⟩

/-- `splitBaseIdeal T v` is a squarefree monomial ideal whenever `T` is squarefree monomial. -/
theorem isSquarefreeMonomialIdeal_splitBaseIdeal {R : Type*} [CommSemiring R] {σ : Type*}
    {T : Ideal (MvPolynomial σ R)} (hT : IsSquarefreeMonomialIdeal T) (v : σ) :
    IsSquarefreeMonomialIdeal (splitBaseIdeal T v) := by
  rcases subsingleton_or_nontrivial R with _ | _; · exact isSquarefree_of_subsingleton _
  exact splitBaseIdeal_def T v ▸ isSquarefreeMonomialIdeal_comap_rename Subtype.val_injective hT

/-- `splitColonIdeal T v` is a monomial ideal whenever `T` is a monomial ideal. -/
theorem isMonomialIdeal_splitColonIdeal {R : Type*} [CommRing R] {σ : Type*}
    {T : Ideal (MvPolynomial σ R)} (hT : IsMonomialIdeal T) (v : σ) :
    IsMonomialIdeal (splitColonIdeal T v) :=
  splitColonIdeal_def T v ▸ isMonomialIdeal_comap_rename Subtype.val_injective
    ((show ({X v} : Set (MvPolynomial σ R)) = {monomial (Finsupp.single v 1) 1} from rfl) ▸
      hT.isMonomialIdeal_colon_singleton_monomial (Finsupp.single v 1))

private lemma rename_subtypeVal_squarefreeMonomial {R : Type*} [CommSemiring R] {σ : Type*}
    (v : σ) (w : Finset {u : σ // u ≠ v}) :
    rename (Subtype.val : {u : σ // u ≠ v} → σ) (squarefreeMonomial R w) =
      squarefreeMonomial R (w.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [squarefreeMonomial_def, squarefreeMonomial_def, map_prod, Finset.prod_map]; simp [rename_X]

private lemma X_mul_rename_squarefreeMonomial {R : Type*} [CommSemiring R] {σ : Type*}
    [DecidableEq σ] (v : σ) (w : Finset {u : σ // u ≠ v}) :
    X v * rename (Subtype.val : {u : σ // u ≠ v} → σ) (squarefreeMonomial R w) =
      squarefreeMonomial R (insert v (w.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  rw [rename_subtypeVal_squarefreeMonomial, squarefreeMonomial_eq_monomial_finsetExp,
    squarefreeMonomial_eq_monomial_finsetExp, X, monomial_mul_monomial, one_mul, finsetExp_def,
    finsetExp_def, Finset.sum_insert (by simp), add_comm]

/-- `splitColonIdeal T v` is a squarefree monomial ideal whenever `T` is squarefree monomial. -/
theorem isSquarefreeMonomialIdeal_splitColonIdeal {R : Type*} [CommRing R] {σ : Type*}
    {T : Ideal (MvPolynomial σ R)} (hT : IsSquarefreeMonomialIdeal T) (v : σ) :
    IsSquarefreeMonomialIdeal (splitColonIdeal T v) := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _; · exact isSquarefree_of_subsingleton _
  refine isSquarefreeMonomialIdeal_iff.mpr ⟨{w | squarefreeMonomial R w ∈ splitColonIdeal T v},
    le_antisymm ?_ (Ideal.span_le.mpr (Set.image_subset_iff.mpr fun _ hw ↦ hw))⟩
  conv_lhs => rw [(isMonomialIdeal_splitColonIdeal hT.isMonomialIdeal v).eq_span_monomial]
  rw [Ideal.span_le]; rintro _ ⟨γ, hγ, rfl⟩
  have hγ_col : monomial (γ.mapDomain Subtype.val + Finsupp.single v 1) (1 : R) ∈ T := by
    simpa [mem_splitColonIdeal_iff, rename_monomial, X, monomial_mul_monomial, add_comm] using hγ
  have hsupp : (γ.mapDomain Subtype.val + Finsupp.single v 1).support =
      insert v (γ.support.map ⟨Subtype.val, Subtype.val_injective⟩) := Finset.ext fun u ↦ by
    rcases eq_or_ne u v with rfl | huv; · simp [Finsupp.mem_support_iff]
    simp [Finset.mem_insert, huv, Finset.mem_map, Finsupp.mem_support_iff,
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective γ ⟨u, huv⟩]
  rw [hT.monomial_one_mem_iff_squarefreeMonomial_mem, hsupp,
    ← X_mul_rename_squarefreeMonomial] at hγ_col
  exact monomial_one_mem_of_le (exponentRadical_le γ)
    (monomial_exponentRadical_eq_squarefreeMonomial (R := R) γ ▸
      Ideal.subset_span ⟨γ.support, (mem_splitColonIdeal_iff).mpr hγ_col, rfl⟩)

/-- For every squarefree monomial ideal `T` and variable `v`,
`T = Ideal.map ι (splitBaseIdeal T v) ⊔ Ideal.span {X v} * Ideal.map ι (splitColonIdeal T v)`. -/
theorem IsSquarefreeMonomialIdeal.eq_map_splitBaseIdeal_sup_X_mul_splitColonIdeal
    {R : Type*} [CommRing R] {σ : Type*} {T : Ideal (MvPolynomial σ R)}
    (hT : IsSquarefreeMonomialIdeal T) (v : σ) :
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    T = Ideal.map ι (splitBaseIdeal T v) ⊔
      Ideal.span {X v} * Ideal.map ι (splitColonIdeal T v) := by
  classical
  intro ι; refine le_antisymm ?_ (sup_le Ideal.map_comap_le (Ideal.mul_le.mpr fun a ha b hb ↦ ?_))
  · obtain ⟨s, rfl⟩ := isSquarefreeMonomialIdeal_iff.mp hT
    rw [Ideal.span_le, Set.image_subset_iff]; intro w hws
    have hw' : (w.subtype (· ≠ v)).map ⟨Subtype.val, Subtype.val_injective⟩ = w.erase v :=
      Finset.ext fun _ ↦ by simp [and_comm]
    by_cases hv : v ∈ w
    · have hm := X_mul_rename_squarefreeMonomial (R := R) v (w.subtype (· ≠ v))
      rw [hw', Finset.insert_erase hv] at hm
      exact Ideal.mem_sup_right <| hm ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
        (Ideal.mem_map_of_mem ι
          (mem_splitColonIdeal_iff.mpr (hm ▸ Ideal.subset_span ⟨w, hws, rfl⟩)))
    · have heq := rename_subtypeVal_squarefreeMonomial (R := R) v (w.subtype (· ≠ v))
      rw [hw', Finset.erase_eq_of_notMem hv] at heq
      exact Ideal.mem_sup_left <| heq ▸ Ideal.mem_map_of_mem ι
        (mem_splitBaseIdeal_iff.mpr (heq ▸ Ideal.subset_span ⟨w, hws, rfl⟩))
  · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have hbx := (Ideal.map_le_iff_le_comap.mpr le_rfl : Ideal.map ι (splitColonIdeal T v) ≤ _) hb
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hbx
    rw [mul_assoc]; exact Ideal.mul_mem_left _ r hbx

private lemma isMonomialIdeal_span_singleton_X {R : Type*} [CommSemiring R] {σ : Type*} (v : σ) :
    IsMonomialIdeal (Ideal.span {(X v : MvPolynomial σ R)}) :=
  (show Ideal.span {(X v : MvPolynomial σ R)} = Ideal.span ((fun γ : σ →₀ ℕ ↦
    monomial γ (1 : R)) '' {Finsupp.single v 1}) by simp [Set.image_singleton, X]) ▸
      isMonomialIdeal_span_monomial_image _

/-- `Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J` is a monomial ideal. -/
theorem isMonomialIdeal_map_sup_X_mul {R : Type*} [CommSemiring R] {σ : Type*} (v : σ)
    {I J : Ideal (MvPolynomial {u : σ // u ≠ v} R)} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) :
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    IsMonomialIdeal (Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J) :=
  (isMonomialIdeal_map_rename Subtype.val hI).sup
    ((isMonomialIdeal_span_singleton_X v).mul (isMonomialIdeal_map_rename Subtype.val hJ))

private lemma X_mul_squarefreeMonomial_map_subtype {R : Type*} [CommSemiring R] {σ : Type*}
    [DecidableEq σ] (v : σ) (w : Finset {u : σ // u ≠ v}) :
    X v * squarefreeMonomial R (w.map ⟨Subtype.val, Subtype.val_injective⟩) =
      squarefreeMonomial R (insert v (w.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  rw [← rename_subtypeVal_squarefreeMonomial, X_mul_rename_squarefreeMonomial]

/-- `Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_map_sup_X_mul {R : Type*} [CommSemiring R] {σ : Type*}
    (v : σ) {I J : Ideal (MvPolynomial {u : σ // u ≠ v} R)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) :
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    IsSquarefreeMonomialIdeal (Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J) := by
  classical
  intro ι; obtain ⟨s₁, rfl⟩ := isSquarefreeMonomialIdeal_iff.mp hI
  obtain ⟨s₂, rfl⟩ := isSquarefreeMonomialIdeal_iff.mp hJ
  let emb : {u : σ // u ≠ v} ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
  refine isSquarefreeMonomialIdeal_iff.mpr
    ⟨Finset.map emb '' s₁ ∪ (fun w ↦ insert v (w.map emb)) '' s₂, ?_⟩
  rw [Set.image_union, Ideal.span_union, Ideal.map_span, Ideal.map_span, Ideal.span_mul_span]
  refine congrArg₂ (· ⊔ ·) (congrArg Ideal.span ?_) (congrArg Ideal.span ?_)
  · ext; simp [ι, emb, rename_subtypeVal_squarefreeMonomial]
  · ext
    simp [ι, emb, rename_subtypeVal_squarefreeMonomial, X_mul_squarefreeMonomial_map_subtype]

private lemma coordProj_ne_rename {R : Type*} [CommSemiring R] {σ : Type*} (v : σ)
    (p : MvPolynomial {u : σ // u ≠ v} R) :
    PaperLib.MvPolynomial.coordProj R {u : σ | u ≠ v}
      (rename (Subtype.val : {u : σ // u ≠ v} → σ) p) = p :=
  PaperLib.MvPolynomial.coordProj_rename_subtypeVal R {u : σ | u ≠ v} p

private lemma monomial_one_mem_map_subtype_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    {σ : Type*} (v : σ) {I : Ideal (MvPolynomial {u : σ // u ≠ v} R)} (hI : IsMonomialIdeal I)
    (γ : σ →₀ ℕ) :
    monomial γ (1 : R) ∈ Ideal.map (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom I ↔
      monomial (γ.subtypeDomain (· ≠ v)) (1 : R) ∈ I :=
  (monomial_one_mem_map_rename_iff Subtype.val_injective hI).trans <| by
    rw [show γ.comapDomain Subtype.val Subtype.val_injective.injOn = γ.subtypeDomain (· ≠ v) from
      Finsupp.ext fun u ↦ by simp [Finsupp.comapDomain_apply]]

private lemma map_rename_le_comap_coordProj {R : Type*} [CommRing R] {σ : Type*} (v : σ)
    (I : Ideal (MvPolynomial {u : σ // u ≠ v} R)) :
    Ideal.map (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom I ≤
      I.comap (PaperLib.MvPolynomial.coordProj R {u : σ | u ≠ v}).toRingHom :=
  Ideal.map_le_iff_le_comap.mpr fun _ hx ↦ by
    change PaperLib.MvPolynomial.coordProj R {u : σ | u ≠ v} (rename Subtype.val _) ∈ I
    rwa [coordProj_ne_rename]

private lemma ker_coordProj_ne {R : Type*} [CommRing R] {σ : Type*} (v : σ) :
    RingHom.ker (PaperLib.MvPolynomial.coordProj R {u : σ | u ≠ v}) =
      Ideal.span {(X v : MvPolynomial σ R)} := by
  rw [PaperLib.MvPolynomial.ker_coordProj,
    show ({u : σ | u ≠ v}ᶜ : Set σ) = {v} from Set.ext fun _ ↦ not_not,
    coordVarIdeal_def, Set.image_singleton]

private lemma sub_rename_coordProj_mem_span_X {R : Type*} [CommRing R] {σ : Type*} (v : σ)
    (r : MvPolynomial σ R) :
    rename (Subtype.val : {u : σ // u ≠ v} → σ)
        (PaperLib.MvPolynomial.coordProj R {u : σ | u ≠ v} r) - r ∈
      Ideal.span {(X v : MvPolynomial σ R)} := by
  rw [← ker_coordProj_ne v, RingHom.mem_ker, map_sub]
  exact sub_eq_zero.mpr (coordProj_ne_rename v _)

private lemma mapDomain_subtypeDomain_of_eq_zero {σ : Type*} (v : σ) {γ : σ →₀ ℕ}
    (hgv : γ v = 0) :
    (γ.subtypeDomain (· ≠ v)).mapDomain (Subtype.val : {u : σ // u ≠ v} → σ) = γ := by
  ext u; rcases eq_or_ne u v with rfl | huv; · simp [hgv, Finsupp.mapDomain_of_notMem_range]
  exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨u, huv⟩

private lemma coordProj_monomial_of_eq_zero {R : Type*} [CommRing R] {σ : Type*} (v : σ)
    {γ : σ →₀ ℕ} (hgv : γ v = 0) (c : R) :
    PaperLib.MvPolynomial.coordProj R {u : σ | u ≠ v} (monomial γ c) =
      monomial (γ.subtypeDomain (· ≠ v)) c := by
  have hr := coordProj_ne_rename (R := R) v (monomial (γ.subtypeDomain (· ≠ v)) c)
  rwa [rename_monomial, mapDomain_subtypeDomain_of_eq_zero v hgv] at hr

private lemma monomial_one_mem_map_sup_X_mul_iff {R : Type*} [CommRing R] [Nontrivial R]
    {σ : Type*} (v : σ) {I J : Ideal (MvPolynomial {u : σ // u ≠ v} R)} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) (hIJ : I ≤ J) (γ : σ →₀ ℕ) :
    monomial γ (1 : R) ∈ Ideal.map (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom I ⊔
        Ideal.span {X v} * Ideal.map (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom J ↔
      (γ v = 0 ∧ monomial (γ.subtypeDomain (· ≠ v)) (1 : R) ∈ I) ∨
        (1 ≤ γ v ∧ monomial (γ.subtypeDomain (· ≠ v)) (1 : R) ∈ J) := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases SetLike.ext_iff.mp ((isMonomialIdeal_map_rename Subtype.val hI).monomialUpperSet_sup
        ((isMonomialIdeal_span_singleton_X v).mul (isMonomialIdeal_map_rename Subtype.val hJ)))
        γ |>.mp h with h1 | h2
    · rw [SetLike.mem_coe, mem_monomialUpperSet_iff, monomial_one_mem_map_subtype_iff v hI] at h1
      exact (Nat.eq_zero_or_pos (γ v)).elim
        (fun h0 ↦ Or.inl ⟨h0, h1⟩) (fun hp ↦ Or.inr ⟨hp, hIJ h1⟩)
    · have h2m : monomial γ (1 : R) ∈ Ideal.span {X v} * Ideal.map _ J :=
        mem_monomialUpperSet_iff.mp h2
      refine Or.inr ⟨by_contra fun hlt ↦ ?_,
        (monomial_one_mem_map_subtype_iff v hJ γ).mp (Ideal.mul_le_right h2m)⟩
      have h0 := RingHom.mem_ker.mp ((ker_coordProj_ne (R := R) v).symm ▸ Ideal.mul_le_left h2m)
      rw [coordProj_monomial_of_eq_zero v (by omega)] at h0
      simpa using congrArg (fun p : MvPolynomial _ R ↦ p.coeff (γ.subtypeDomain (· ≠ v))) h0
  · rintro (⟨_, hIγ⟩ | ⟨hv, hJγ⟩)
    · exact Ideal.mem_sup_left ((monomial_one_mem_map_subtype_iff v hI γ).mpr hIγ)
    · have hsub : (γ - Finsupp.single v 1).subtypeDomain (· ≠ v) = γ.subtypeDomain (· ≠ v) :=
        Finsupp.ext fun ⟨_, hu⟩ ↦ by simp [Ne.symm hu]
      have hmul : monomial γ (1 : R) = X v * monomial (γ - Finsupp.single v 1) 1 := by
        rw [X, monomial_mul_monomial, one_mul,
          show Finsupp.single v 1 + (γ - Finsupp.single v 1) = γ from Finsupp.ext fun u ↦ by
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with h <;> [subst h; skip] <;> omega]
      exact hmul ▸ Ideal.mem_sup_right (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
        ((monomial_one_mem_map_subtype_iff v hJ _).mpr (hsub ▸ hJγ)))

/-- Pulling `Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J` back along `ι` recovers `I`. -/
theorem splitBaseIdeal_map_sup_X_mul {R : Type*} [CommRing R] {σ : Type*} (v : σ)
    (I J : Ideal (MvPolynomial {u : σ // u ≠ v} R)) :
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    splitBaseIdeal (Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J) v = I := by
  classical
  intro ι
  refine le_antisymm (fun a ha ↦ ?_) fun _ h ↦ Ideal.mem_sup_left (Ideal.mem_map_of_mem ι h)
  obtain ⟨b, hbI, c, hcJ, hsum⟩ := Submodule.mem_sup.mp (mem_splitBaseIdeal_iff.mp ha)
  have hpi_c : PaperLib.MvPolynomial.coordProj R {u : σ | u ≠ v} c = 0 :=
    RingHom.mem_ker.mp ((ker_coordProj_ne (R := R) v).symm ▸ Ideal.mul_le_left hcJ)
  exact (show a = PaperLib.MvPolynomial.coordProj R {u : σ | u ≠ v} b by
    rw [← coordProj_ne_rename v a, ← hsum, map_add, hpi_c, add_zero]) ▸
    map_rename_le_comap_coordProj v I hbI

/-- For monomial ideals `I ≤ J` on `{u : σ // u ≠ v}`,
`(Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J).colon {X v} = Ideal.map ι J`. -/
theorem colon_X_map_sup_X_mul {R : Type*} [CommRing R] {σ : Type*} (v : σ)
    {I J : Ideal (MvPolynomial {u : σ // u ≠ v} R)} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) (hIJ : I ≤ J) :
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    (Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J).colon {X v} = Ideal.map ι J := by
  classical
  intro ι; rcases subsingleton_or_nontrivial R with _ | _; · ext x; simp [Subsingleton.elim x 0]
  have hcol := (isMonomialIdeal_map_sup_X_mul v hI hJ).isMonomialIdeal_colon_singleton_monomial
    (Finsupp.single v 1)
  refine le_antisymm ?_ fun f hf ↦ Submodule.mem_colon_singleton.mpr <| by
    rw [smul_eq_mul, mul_comm f]
    exact Ideal.mem_sup_right (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hf)
  change (Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J).colon
    {(monomial (Finsupp.single v 1) (1 : R))} ≤ _
  rw [hcol.eq_span_monomial, Ideal.span_le]; rintro _ ⟨γ, hγ, rfl⟩
  rw [Set.mem_ofPred_eq, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
    one_mul] at hγ
  have hsub : (γ + Finsupp.single v 1).subtypeDomain (· ≠ v) = γ.subtypeDomain (· ≠ v) :=
    Finsupp.ext fun ⟨_, hu⟩ ↦ by simp [Ne.symm hu]
  exact (monomial_one_mem_map_subtype_iff v hJ γ).mpr <| hsub ▸
    ((monomial_one_mem_map_sup_X_mul_iff v hI hJ hIJ _).mp hγ).elim (fun h ↦ hIJ h.2) (·.2)

/-- For monomial ideals `I ≤ J` on `{u : σ // u ≠ v}`,
`splitColonIdeal (Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J) v = J`. -/
theorem splitColonIdeal_map_sup_X_mul {R : Type*} [CommRing R] {σ : Type*} (v : σ)
    {I J : Ideal (MvPolynomial {u : σ // u ≠ v} R)} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) (hIJ : I ≤ J) :
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    splitColonIdeal (Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J) v = J := by
  intro ι; rw [splitColonIdeal_def, colon_X_map_sup_X_mul v hI hJ hIJ]
  refine le_antisymm (fun x hx ↦ ?_) fun _ ha ↦ Ideal.mem_comap.mpr (Ideal.mem_map_of_mem ι ha)
  have hmem : PaperLib.MvPolynomial.coordProj R {u : σ | u ≠ v} (rename Subtype.val x) ∈ J :=
    map_rename_le_comap_coordProj v J (Ideal.mem_comap.mp hx)
  rwa [coordProj_ne_rename] at hmem

/-- `(Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J) ⊔ Ideal.span {X v} =
Ideal.map ι I ⊔ Ideal.span {X v}`. -/
theorem sup_X_map_sup_X_mul {R : Type*} [CommRing R] {σ : Type*} (v : σ)
    (I J : Ideal (MvPolynomial {u : σ // u ≠ v} R)) :
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    (Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J) ⊔ Ideal.span {X v} =
      Ideal.map ι I ⊔ Ideal.span {X v} :=
  le_antisymm (sup_le (sup_le le_sup_left (Ideal.mul_le_left.trans le_sup_right)) le_sup_right)
    (sup_le (le_sup_left.trans le_sup_left) le_sup_right)

section SplitExactSequences

private noncomputable local instance instAlgebraCoordProjNe (K : Type u) [CommRing K] {σ : Type v}
    (v : σ) : Algebra (MvPolynomial σ K) (MvPolynomial {u : σ // u ≠ v} K) :=
  (PaperLib.MvPolynomial.coordProj K {u : σ | u ≠ v}).toRingHom.toAlgebra

private noncomputable local instance instModuleCoordProjSubquot (K : Type u) [CommRing K]
    {σ : Type v} (v : σ) (I J : Ideal (MvPolynomial {u : σ // u ≠ v} K)) :
    Module (MvPolynomial σ K) (↥(J : Submodule _ _) ⧸
      Submodule.comap (J : Submodule _ _).subtype (I : Submodule _ _)) :=
  Module.compHom _ (PaperLib.MvPolynomial.coordProj K {u : σ | u ≠ v}).toRingHom

private local instance instIsScalarTowerCoordProjSubquot (K : Type u) [CommRing K] {σ : Type v}
    (v : σ) (I J : Ideal (MvPolynomial {u : σ // u ≠ v} K)) :
    IsScalarTower (MvPolynomial σ K) (MvPolynomial {u : σ // u ≠ v} K)
      (↥(J : Submodule _ _) ⧸ Submodule.comap (J : Submodule _ _).subtype (I : Submodule _ _)) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Graded depth of `S ⧸ (T ⊔ Ideal.span {X v})` equals
`mvPolyGradedDepth K σ' (S' ⧸ I)`. -/
theorem mvPolyGradedDepth_quotient_map_sup_X_mul_sup_X {K : Type u} {σ : Type v} [Field K]
    [Finite σ] (v : σ) {I J : Ideal (MvPolynomial {u : σ // u ≠ v} K)}
    (hI : IsMonomialIdeal I) :
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸
        ((Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J) ⊔ Ideal.span {X v})) =
      mvPolyGradedDepth K {u : σ // u ≠ v} (MvPolynomial {u : σ // u ≠ v} K ⧸ I) := by
  intro ι; rw [sup_X_map_sup_X_mul v I J, mvPolyGradedDepth_def, mvPolyGradedDepth_def,
    coordVarIdeal_univ, coordVarIdeal_univ]
  exact depth_idealOfVars_quotient_map_rename_subtype_val_sup_X v hI.isHomogeneous

/-- Graded depth of `S ⧸ T.colon {X v}` for `I ≤ J` equals
`mvPolyGradedDepth K σ' (S' ⧸ J) + 1`. -/
theorem mvPolyGradedDepth_quotient_colon_X_map_sup_X_mul {K : Type u} {σ : Type v} [Field K]
    [Finite σ] (v : σ) {I J : Ideal (MvPolynomial {u : σ // u ≠ v} K)}
    (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) (hIJ : I ≤ J) :
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸
        (Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J).colon {X v}) =
      mvPolyGradedDepth K {u : σ // u ≠ v} (MvPolynomial {u : σ // u ≠ v} K ⧸ J) + 1 := by
  classical
  intro ι; rw [colon_X_map_sup_X_mul v hI hJ hIJ]
  have _ : Unique ↥({u : σ | u ≠ v}ᶜ) :=
    ⟨⟨⟨v, not_not.mpr rfl⟩⟩, fun x ↦ Subtype.ext (not_not.mp x.2)⟩
  exact (mvPolyGradedDepth_quotient_map_rename_subtype {u : σ | u ≠ v} J).trans
    (by rw [Nat.card_unique, Nat.cast_one]; rfl)

/-- Exact sequence `0 → S ⧸ T.colon {X v} →[· X v] S ⧸ T → S ⧸ (T ⊔ Ideal.span {X v}) → 0`. -/
theorem exact_quotient_colon_X {R : Type*} [CommRing R] {σ : Type*}
    (T : Ideal (MvPolynomial σ R)) (v : σ) :
    let S := MvPolynomial σ R
    let f : S ⧸ T.colon {X v} →ₗ[S] S ⧸ T :=
      Submodule.liftQ (T.colon {X v}) (T.mkQ.comp (LinearMap.mulLeft S (X v))) fun _ hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, mul_comm]; exact Submodule.mem_colon_singleton.mp hx
    let g : S ⧸ T →ₗ[S] S ⧸ (T ⊔ Ideal.span {X v}) :=
      Submodule.factor (le_sup_left : T ≤ T ⊔ Ideal.span {X v})
    Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  intro S f g; refine ⟨?_, fun x ↦ ?_, Submodule.factor_surjective _⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    induction x using Submodule.Quotient.induction_on with | H a =>
    exact (Submodule.Quotient.mk_eq_zero _).mpr <| Submodule.mem_colon_singleton.mpr <| by
      rw [smul_eq_mul, mul_comm]; exact (Submodule.Quotient.mk_eq_zero T).mp hx
  · induction x using Submodule.Quotient.induction_on with | H a =>
    change Submodule.mkQ (T ⊔ Ideal.span {X v}) a = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]
    refine ⟨fun ⟨b, hbT, _, hcu, hba⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hcu
      exact ⟨Ideal.Quotient.mk _ r, Ideal.Quotient.eq.mpr <| by
        change X v * r - a ∈ T; rw [← hba, mul_comm (X v) r]; simpa using T.neg_mem hbT⟩
    · induction z using Submodule.Quotient.induction_on with | H r =>
      exact ⟨a - X v * r, by simpa using T.neg_mem (Ideal.Quotient.eq.mp hz), X v * r,
        Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self _), by ring⟩

/-- Depth lower bound `min (depth (S' ⧸ J) + 1) (depth (S' ⧸ I)) ≤ depth (S ⧸ T)`. -/
theorem min_mvPolyGradedDepth_quotient_split_le {K : Type u} {σ : Type v} [Field K] [Finite σ]
    (v : σ) {I J : Ideal (MvPolynomial {u : σ // u ≠ v} K)} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) (hIJ : I ≤ J) :
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    let T := Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J
    min (mvPolyGradedDepth K {u : σ // u ≠ v} (MvPolynomial {u : σ // u ≠ v} K ⧸ J) + 1)
        (mvPolyGradedDepth K {u : σ // u ≠ v} (MvPolynomial {u : σ // u ≠ v} K ⧸ I)) ≤
      mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ T) := by
  intro ι T; obtain ⟨hf_inj, hfg_ex, hg_surj⟩ := exact_quotient_colon_X T v
  have h1 := Ideal.depth_min_fst_trd_le_snd_of_exact (coordVarIdeal K Set.univ) _ _ hfg_ex
    hf_inj hg_surj
  simp only [← mvPolyGradedDepth_def] at h1
  rwa [mvPolyGradedDepth_quotient_colon_X_map_sup_X_mul v hI hJ hIJ,
    mvPolyGradedDepth_quotient_map_sup_X_mul_sup_X v hI] at h1

/-- Rauf's colon depth bound specialized to a split monomial ideal. -/
theorem mvPolyGradedDepth_quotient_split_le_colon {K : Type u} {σ : Type v} [Field K] [Finite σ]
    (v : σ) {I J : Ideal (MvPolynomial {u : σ // u ≠ v} K)} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) (hIJ : I ≤ J) :
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    mvPolyGradedDepth K σ
        (MvPolynomial σ K ⧸ (Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J)) ≤
      mvPolyGradedDepth K {u : σ // u ≠ v} (MvPolynomial {u : σ // u ≠ v} K ⧸ J) + 1 := by
  intro ι
  have hrauf := (isMonomialIdeal_map_sup_X_mul v hI hJ).depth_idealOfVars_quotient_le_colon_X v
  rw [← coordVarIdeal_univ] at hrauf
  change mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ _) ≤
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ _) at hrauf
  rwa [mvPolyGradedDepth_quotient_colon_X_map_sup_X_mul v hI hJ hIJ] at hrauf

/-- Second splitting exact sequence depth bound
`depth (S ⧸ T) ≤ depth (J ⧸ I.comap J.subtype)`. -/
theorem mvPolyGradedDepth_quotient_split_le_subquotient {K : Type u} {σ : Type v} [Field K]
    [Finite σ] (v : σ) {I J : Ideal (MvPolynomial {u : σ // u ≠ v} K)}
    (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) (hIJ : I ≤ J) :
    let S' := MvPolynomial {u : σ // u ≠ v} K
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    mvPolyGradedDepth K σ
        (MvPolynomial σ K ⧸ (Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J)) ≤
      mvPolyGradedDepth K {u : σ // u ≠ v}
        (↥(J : Submodule S' S') ⧸ Submodule.comap (J : Submodule S' S').subtype
          (I : Submodule S' S')) := by
  classical
  intro S' ι; let S := MvPolynomial σ K; let 𝔪 := coordVarIdeal K (Set.univ : Set σ)
  let T := Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J
  let Ksub := Submodule.comap (J : Submodule S' S').subtype (I : Submodule S' S')
  let M := ↥(J : Submodule S' S') ⧸ Ksub
  -- Step 1: Identify the image of `𝔪` in `S'` and show `(1 - ι ∘ π)(map ι J) ⊆ (X v) * map ι J`.
  have hmap_max : Ideal.map (algebraMap S S') 𝔪 = coordVarIdeal K (Set.univ : Set _) := by
    change Ideal.map (PaperLib.MvPolynomial.coordProj K {u : σ | u ≠ v}).toRingHom
      (coordVarIdeal K Set.univ) = _
    rw [coordVarIdeal_def, Ideal.map_span, coordVarIdeal_def]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr fun _ ⟨t, _, h⟩ ↦
      h ▸ Ideal.subset_span
        ⟨X t.1, ⟨t.1, trivial, rfl⟩, PaperLib.MvPolynomial.coordProj_X_mem K t.2⟩)
    rintro _ ⟨_, ⟨i, _, rfl⟩, rfl⟩; by_cases hi : i ∈ {u : σ | u ≠ v}
    · exact (PaperLib.MvPolynomial.coordProj_X_mem K hi).symm ▸
        Ideal.subset_span ⟨⟨i, hi⟩, trivial, rfl⟩
    · exact (PaperLib.MvPolynomial.coordProj_X_notMem K hi).symm ▸ zero_mem _
  have h_sub_mem {a : S} (ha : a ∈ Ideal.map ι J) :
      a - ι (PaperLib.MvPolynomial.coordProj K {u : σ | u ≠ v} a) ∈
        Ideal.span {X v} * Ideal.map ι J := by
    induction ha using Submodule.span_induction with
    | mem _ h => obtain ⟨j, _, rfl⟩ := h; simp [ι, coordProj_ne_rename]
    | zero => simp
    | add _ _ _ _ h1 h2 => simpa only [map_add, sub_add_sub_comm] using Ideal.add_mem _ h1 h2
    | smul r y hy h =>
      rw [smul_eq_mul, map_mul, map_mul, show r * y -
        ι (PaperLib.MvPolynomial.coordProj K {u : σ | u ≠ v} r) *
          ι (PaperLib.MvPolynomial.coordProj K {u : σ | u ≠ v} y) =
        (r - ι (PaperLib.MvPolynomial.coordProj K {u : σ | u ≠ v} r)) * y +
        ι (PaperLib.MvPolynomial.coordProj K {u : σ | u ≠ v} r) *
          (y - ι (PaperLib.MvPolynomial.coordProj K {u : σ | u ≠ v} y)) by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul (neg_sub (ι _) r ▸
        (Ideal.span {(X v : S)}).neg_mem (sub_rename_coordProj_mem_span_X v r)) hy)
        (Ideal.mul_mem_left _ _ h)
  -- Step 2: Construct the exact sequence `0 → J / I → S / T → S / map ι J → 0`.
  have hT_le : T ≤ Ideal.map ι J := sup_le (Ideal.map_mono hIJ) Ideal.mul_le_right
  let f : M →ₗ[S] S ⧸ T :=
    { toFun := fun x ↦ Quotient.liftOn' x (fun j ↦ Ideal.Quotient.mk T (ι j.1)) fun _ _ h ↦
        Ideal.Quotient.eq.mpr <| map_sub ι _ _ ▸ Ideal.mem_sup_left (Ideal.mem_map_of_mem ι
          (Submodule.mem_comap.mp ((Submodule.Quotient.eq Ksub).mp (Quotient.sound h))))
      map_add' := fun x y ↦ Quotient.inductionOn₂' x y fun a b ↦
        congrArg (Ideal.Quotient.mk T) (map_add ι a.1 b.1)
      map_smul' := fun r x ↦ Quotient.inductionOn' x fun j ↦ Ideal.Quotient.eq.mpr <| by
        change ι (PaperLib.MvPolynomial.coordProj K {u : σ | u ≠ v} r * j.1) - r * ι j.1 ∈ T
        rw [map_mul, ← sub_mul]
        exact Ideal.mem_sup_right
          (Ideal.mul_mem_mul (sub_rename_coordProj_mem_span_X v r) (Ideal.mem_map_of_mem ι j.2)) }
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    induction x using Submodule.Quotient.induction_on with | H j =>
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, ← splitBaseIdeal_map_sup_X_mul v I J,
      mem_splitBaseIdeal_iff]; exact Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hfg_ex : Function.Exact f (Submodule.factor hT_le) := fun x ↦ by
    induction x using Submodule.Quotient.induction_on with | H a =>
    refine ⟨fun ha ↦ ⟨Submodule.Quotient.mk ⟨_, map_rename_le_comap_coordProj v J
      ((Submodule.Quotient.mk_eq_zero _).mp ha)⟩, Ideal.Quotient.eq.mpr (by
        rw [← neg_mem_iff, neg_sub]
        exact Ideal.mem_sup_right (h_sub_mem ((Submodule.Quotient.mk_eq_zero _).mp ha)))⟩,
      fun ⟨z, hz⟩ ↦ by
        induction z using Submodule.Quotient.induction_on with | H j =>
        exact (Submodule.Quotient.mk_eq_zero _).mpr <| by
          simpa using Ideal.sub_mem _ (Ideal.mem_map_of_mem ι j.2)
            (hT_le ((Submodule.Quotient.eq _).mp hz))⟩
  -- Step 3: Compare depths via the colon bound and Kaplansky's sharp depth lemma.
  have hcol : mvPolyGradedDepth K σ (S ⧸ T) ≤ mvPolyGradedDepth K σ (S ⧸ Ideal.map ι J) := by
    have hJeq := mvPolyGradedDepth_quotient_colon_X_map_sup_X_mul v hI hJ hIJ
    dsimp only at hJeq; rw [colon_X_map_sup_X_mul v hI hJ hIJ] at hJeq
    exact (mvPolyGradedDepth_quotient_split_le_colon v hI hJ hIJ).trans_eq hJeq.symm
  rw [← show mvPolyGradedDepth K σ M = mvPolyGradedDepth K {u : σ // u ≠ v} M by
    rw [mvPolyGradedDepth_def, mvPolyGradedDepth_def,
      Ideal.depth_restrictScalars_eq_map (A := S) (S := S') (N := M) 𝔪, hmap_max]]
  by_contra! hlt; rw [mvPolyGradedDepth_def, mvPolyGradedDepth_def] at hlt
  have heq := Ideal.depth_fst_eq_succ_of_fst_lt_of_exact 𝔪 f (Submodule.factor hT_le) hfg_ex
    hf_inj (Submodule.factor_surjective _) hlt
  rw [← mvPolyGradedDepth_def] at heq hlt
  exact absurd ((hcol.trans le_self_add).trans_lt (heq ▸ hlt)) (lt_irrefl _)

end SplitExactSequences

end SplittingIdeals

/-! ### 2. Codimension-1 splitting bound and Popescu's splitting lemmas -/

section CodimensionOneAndSplitting

private lemma rename_coordProj_mem_of_isMonomialIdeal {K : Type u} {σ : Type v} [Field K] (v : σ)
    {T : Ideal (MvPolynomial σ K)} (hT : IsMonomialIdeal T) {f : MvPolynomial σ K}
    (hf : f ∈ T) :
    rename (Subtype.val : {u : σ // u ≠ v} → σ)
      (PaperLib.MvPolynomial.coordProj K {u : σ | u ≠ v} f) ∈ T := by
  classical
  rw [f.as_sum, map_sum, map_sum]; refine Ideal.sum_mem T fun γ hγ ↦ ?_
  by_cases hgv : γ v = 0
  · rw [coordProj_monomial_of_eq_zero v hgv, rename_monomial,
      mapDomain_subtypeDomain_of_eq_zero v hgv, ← mul_one (f.coeff γ), ← C_mul_monomial]
    exact T.mul_mem_left _ (mem_monomialUpperSet_iff.mp
      ((hT.idealOfUpperSet_monomialUpperSet ▸ mem_idealOfUpperSet_iff).mp hf γ hγ))
  · suffices PaperLib.MvPolynomial.coordProj K {u : σ | u ≠ v} (monomial γ (f.coeff γ)) = 0 by
      simp [this]
    ext d; simp only [PaperLib.MvPolynomial.coeff_coordProj, coeff_monomial]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (by
      rw [h, Finsupp.mapDomain_of_notMem_range _ v fun ⟨a, ha⟩ ↦ a.2 ha]) hgv]; simp

private def quotSMulTopQuotientEquiv {R : Type*} [CommRing R] (H : Ideal R) (a : R) :
    QuotSMulTop a (R ⧸ H) ≃ₗ[R] R ⧸ (H ⊔ Ideal.span {a}) :=
  { toFun := Submodule.liftQ (a • ⊤) (Submodule.factor le_sup_left) fun _ hx ↦ by
      obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ a ⊤).mp hx
      induction y using Submodule.Quotient.induction_on with | H r =>
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr
        (Ideal.mem_sup_right (Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self a)))
    invFun := Submodule.liftQ (H ⊔ Ideal.span {a})
      ((a • (⊤ : Submodule R (R ⧸ H))).mkQ.comp H.mkQ) fun _ hr ↦ by
        obtain ⟨h, hh, _, hs, rfl⟩ := Submodule.mem_sup.mp hr
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hs
        exact (Submodule.Quotient.mk_eq_zero _).mpr
          ((Submodule.mem_smul_pointwise_iff_exists ..).mpr ⟨Ideal.Quotient.mk H q, trivial,
            Ideal.Quotient.eq.mpr (by simpa [mul_comm a q, sub_eq_add_neg] using H.neg_mem hh)⟩)
    map_add' := fun _ _ ↦ map_add _ _ _, map_smul' := fun _ _ ↦ map_smul _ _ _
    left_inv := fun x ↦ Quotient.inductionOn' x fun y ↦ Quotient.inductionOn' y fun _ ↦ rfl
    right_inv := fun x ↦ Quotient.inductionOn' x fun _ ↦ rfl }

private lemma isSMulRegular_of_notMem_associatedPrimes {A : Type*} [CommRing A]
    [IsNoetherianRing A] (N : Type*) [AddCommGroup N] [Module A N] {a : A}
    (ha : ∀ p ∈ associatedPrimes A N, a ∉ p) : IsSMulRegular N a := by_contra fun h ↦ by
  have hm : a ∈ {x : A | IsSMulRegular N x}ᶜ := h
  rw [← biUnion_associatedPrimes_eq_compl_regular] at hm
  obtain ⟨p, hp, hpa⟩ := Set.mem_iUnion₂.mp hm; exact ha p hp hpa

private lemma coordVarIdeal_ne_depth_le_splitBase_aux {K : Type u} {σ : Type v} [Field K]
    [Finite σ] (v : σ) :
    ∀ (k : ℕ) (H : Ideal (MvPolynomial σ K)),
      (∀ f ∈ H, rename (Subtype.val : {u : σ // u ≠ v} → σ)
        (PaperLib.MvPolynomial.coordProj K {u : σ | u ≠ v} f) ∈ H) →
      (coordVarIdeal K (Set.univ : Set {u : σ // u ≠ v})).depth
          (ModuleCat.of (MvPolynomial {u : σ // u ≠ v} K)
            (MvPolynomial {u : σ // u ≠ v} K ⧸
              H.comap (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom)) ≤ k →
      (coordVarIdeal K {u : σ | u ≠ v}).depth
          (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ H)) ≤ k := by
  classical
  have _ := Fintype.ofFinite σ
  let S := MvPolynomial σ K; let S' := MvPolynomial {u : σ // u ≠ v} K
  let ι : S' →+* S := (rename Subtype.val).toRingHom
  let π : S →+* S' := (PaperLib.MvPolynomial.coordProj K {u : σ | u ≠ v}).toRingHom
  let m' : Ideal S := coordVarIdeal K {u : σ | u ≠ v}
  let mSub : Ideal S' := coordVarIdeal K (Set.univ : Set {u : σ // u ≠ v})
  have hmSub (u) : X u ∈ mSub := by
    rw [show mSub = Ideal.span _ from coordVarIdeal_def K Set.univ]
    exact Ideal.subset_span ⟨u, trivial, rfl⟩
  -- Step 1: Base-case helper lifting `mSub`-torsion at depth `0` to `m'`-torsion in `S ⧸ H`.
  have hBase0 (H : Ideal S) (h0 : mSub.depth (ModuleCat.of S' (S' ⧸ H.comap ι)) = 0) :
      m'.depth (ModuleCat.of S (S ⧸ H)) = 0 := by
    obtain ⟨x, hx_tor, hx0⟩ := (Submodule.ne_bot_iff _).mp
      ((Ideal.depth_eq_zero_iff_torsionBySet_ne_bot mSub _).mp h0)
    induction x using Submodule.Quotient.induction_on with | H u =>
    refine (Ideal.depth_eq_zero_iff_torsionBySet_ne_bot m' _).mpr ((Submodule.ne_bot_iff _).mpr
      ⟨Ideal.Quotient.mk H (ι u), (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨a, ha⟩ ↦ ?_,
        fun h ↦ hx0 ((Submodule.Quotient.mk_eq_zero _).mpr
          (Ideal.mem_comap.mpr ((Submodule.Quotient.mk_eq_zero _).mp h)))⟩)
    change Ideal.Quotient.mk H (a * ι u) = 0; rw [Ideal.Quotient.eq_zero_iff_mem]
    rw [SetLike.mem_coe, show m' = Ideal.span _ from coordVarIdeal_def K _] at ha
    induction ha using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      have ht := (Submodule.mem_torsionBySet_iff _ _).mp hx_tor ⟨X ⟨w, hw⟩, hmSub _⟩
      change Ideal.Quotient.mk (H.comap ι) (X ⟨w, hw⟩ * u) = 0 at ht
      rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap, map_mul,
        show ι (X ⟨w, hw⟩) = X w from rename_X _ _] at ht
    | zero => simp
    | add _ _ _ _ hx hy => rw [add_mul]; exact H.add_mem hx hy
    | smul c _ _ hx => rw [smul_eq_mul, mul_assoc]; exact H.mul_mem_left c hx
  intro k; induction k with
  | zero => intro H _ hk0; rw [Nat.cast_zero, nonpos_iff_eq_zero] at hk0 ⊢; exact hBase0 H hk0
  | succ k ih =>
    intro H hH_proj hk
    by_cases h0_S : m'.depth (ModuleCat.of S (S ⧸ H)) = 0; · rw [h0_S]; exact zero_le
    by_cases h0_S' : mSub.depth (ModuleCat.of S' (S' ⧸ H.comap ι)) = 0
    · rw [hBase0 H h0_S']; exact zero_le
    have hH'_top : H.comap ι ≠ ⊤ := fun htop ↦ by
      have _ : Subsingleton (S' ⧸ H.comap ι) := Submodule.Quotient.subsingleton_iff.mpr htop
      rw [Ideal.depth_eq_top_of_subsingleton] at hk; exact absurd hk (by simp)
    have _ : Nontrivial (S ⧸ H) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦ hH'_top (by simp [h])
    have _ := Ideal.Quotient.nontrivial_iff.mpr hH'_top
    -- Step 2: Use prime avoidance in `S'` to pick a mutually regular element `r ∈ mSub`.
    have hnot_sub : ¬ (mSub : Set S') ⊆ ⋃ q ∈ (Ideal.comap ι '' associatedPrimes S (S ⧸ H)) ∪
        associatedPrimes S' (S' ⧸ H.comap ι), (q : Set S') := by
      rw [Ideal.subset_union_prime_finite (((associatedPrimes.finite S _).image _).union
        (associatedPrimes.finite S' _)) ⊥ ⊥
        fun _ hq _ _ ↦ hq.elim (fun ⟨_, hp, he⟩ ↦ he ▸ hp.isPrime.comap ι) (·.isPrime)]
      rintro ⟨q, (⟨p, hp, rfl⟩ | hq), hle⟩
      · refine h0_S ((Ideal.depth_eq_zero_iff_exists_associatedPrimes m' _).mpr ⟨p, hp, ?_⟩)
        rw [show m' = Ideal.span _ from coordVarIdeal_def K _, Ideal.span_le]
        rintro _ ⟨w, hw, rfl⟩
        simpa [show ι (X ⟨w, hw⟩) = X w from rename_X _ _] using hle (hmSub ⟨w, hw⟩)
      · exact h0_S' ((Ideal.depth_eq_zero_iff_exists_associatedPrimes mSub _).mpr ⟨q, hq, hle⟩)
    obtain ⟨r, hr_mem, hr_not⟩ := Set.not_subset.mp hnot_sub
    have hir_mem : ι r ∈ m' := (show mSub ≤ m'.comap ι by
      rw [show mSub = Ideal.span _ from coordVarIdeal_def K _, Ideal.span_le]
      rintro _ ⟨w, _, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, show ι (X w) = X w.1 from rename_X _ _,
        show m' = Ideal.span _ from coordVarIdeal_def K _]
      exact Ideal.subset_span ⟨w.1, w.2, rfl⟩) hr_mem
    -- Step 3: Preserve `ι ∘ π`-stability and pass to `S ⧸ (H ⊔ span {ι r})` by induction.
    have hpir : π (ι r) = r := coordProj_ne_rename v r
    have hH1_proj : ∀ f ∈ H ⊔ Ideal.span {ι r}, ι (π f) ∈ H ⊔ Ideal.span {ι r} := fun _ hf ↦ by
      obtain ⟨h, hh, _, hs, rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨_, rfl⟩ := Ideal.mem_span_singleton'.mp hs
      rw [map_add, map_add, map_mul, map_mul, hpir]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (hH_proj h hh))
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    have hcomap_eq : (H ⊔ Ideal.span {ι r}).comap ι = H.comap ι ⊔ Ideal.span {r} := le_antisymm
      (fun a ha ↦ by
        obtain ⟨h, hh, _, hs, hsum⟩ := Submodule.mem_sup.mp (Ideal.mem_comap.mp ha)
        obtain ⟨_, rfl⟩ := Ideal.mem_span_singleton'.mp hs; have hs' := congrArg π hsum.symm
        simp only [map_add, map_mul, hpir, show π (ι a) = a from coordProj_ne_rename v a] at hs'
        exact hs' ▸ Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_comap.mpr (hH_proj h hh)))
          (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self r))))
      (sup_le (Ideal.comap_mono le_sup_left) (Ideal.span_le.mpr
        (Set.singleton_subset_iff.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))
    have hdep_S' := mSub.depth_quotSMulTop_succ_eq_depth (ModuleCat.of S' (S' ⧸ H.comap ι)) hr_mem
      (isSMulRegular_of_notMem_associatedPrimes _ fun _ hq h ↦
        hr_not (Set.mem_biUnion (.inr hq) h))
    rw [Ideal.depth_eq_of_linearEquiv mSub (quotSMulTopQuotientEquiv (H.comap ι) r),
      Ideal.depth_eq_of_linearEquiv mSub (Submodule.quotEquivOfEq _ _ hcomap_eq.symm)] at hdep_S'
    have hdep_S := m'.depth_quotSMulTop_succ_eq_depth (ModuleCat.of S (S ⧸ H)) hir_mem
      (isSMulRegular_of_notMem_associatedPrimes _ fun p hp h ↦
        hr_not (Set.mem_biUnion (.inl ⟨p, hp, rfl⟩) (Ideal.mem_comap.mpr h)))
    rw [Ideal.depth_eq_of_linearEquiv m' (quotSMulTopQuotientEquiv H (ι r))] at hdep_S
    rw [← hdep_S]; exact add_le_add_left (ih (H ⊔ Ideal.span {ι r}) hH1_proj
      ((WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
        (hdep_S'.le.trans (hk.trans_eq (Nat.cast_add k 1))))) 1

/-- Codimension-one graded depth bound: `depth(S ⧸ T) ≤ depth(S' ⧸ splitBaseIdeal T v) + 1`. -/
theorem mvPolyGradedDepth_quotient_le_splitBase_add_one {K : Type u} {σ : Type v} [Field K]
    [Finite σ] (v : σ) {T : Ideal (MvPolynomial σ K)} (hT : IsMonomialIdeal T) :
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ T) ≤
      mvPolyGradedDepth K {u : σ // u ≠ v}
        (MvPolynomial {u : σ // u ≠ v} K ⧸ splitBaseIdeal T v) + 1 := by
  let S := MvPolynomial σ K; let S' := MvPolynomial {u : σ // u ≠ v} K
  have h1 := depth_idealOfVars_quotient_le_coordVarIdeal_ne_add_one v hT.isHomogeneous
  rw [← coordVarIdeal_univ] at h1
  refine (show mvPolyGradedDepth K σ (S ⧸ T) ≤
    (coordVarIdeal K {u : σ | u ≠ v}).depth (ModuleCat.of S (S ⧸ T)) + 1 from h1).trans
    (add_le_add_left ?_ 1)
  cases hd : mvPolyGradedDepth K {u : σ // u ≠ v} (S' ⧸ splitBaseIdeal T v) with
  | top => exact le_top
  | coe k =>
    rw [mvPolyGradedDepth_def, splitBaseIdeal_def] at hd
    exact coordVarIdeal_ne_depth_le_splitBase_aux v k T
      (fun _ hf ↦ rename_coordProj_mem_of_isMonomialIdeal v hT hf) hd.le

private lemma exists_lt_add_of_lt_sSup_add {S : Set ℕ∞} {c : ℕ∞} {n : ℕ}
    (hn : (n : ℕ∞) < sSup S + c) (hSne : S.Nonempty) : ∃ x ∈ S, (n : ℕ∞) < x + c := by
  obtain ⟨x₀, hx₀⟩ := hSne; cases c with | top => exact ⟨x₀, hx₀, by simp⟩ | coe k =>
  by_cases hnk : n < k; · exact ⟨x₀, hx₀, (Nat.cast_lt.mpr hnk).trans_le le_add_self⟩
  by_contra! hall
  have hle : sSup S ≤ ((n - k : ℕ) : ℕ∞) := sSup_le fun x hx ↦ by
    have h := hall x hx; cases x with | top => simp at h | coe m =>
    have hmk : m + k ≤ n := by exact_mod_cast h
    exact Nat.cast_le.mpr (by omega)
  exact absurd (hn.trans_le ((add_le_add hle le_rfl).trans_eq
    (by norm_cast; exact Nat.sub_add_cancel (le_of_not_gt hnk)))) (lt_irrefl _)

private lemma min_le_of_cone_slices {σ : Type*} (v : σ)
    {E₁ E₂ : Set ({u : σ // u ≠ v} →₀ ℕ)}
    (hE₁ : ∃ (r : ℕ) (α : Fin r → _) (Z : Fin r → Finset _), IsExponentConePartition E₁ α Z)
    (hE₂ : ∃ (r : ℕ) (α : Fin r → _) (Z : Fin r → Finset _), IsExponentConePartition E₂ α Z)
    {F₁ F₂ : Set ({a : σ // ¬ (a ≠ v)} →₀ ℕ)} {r₁' r₂' : ℕ} {α₁' : Fin r₁' → _}
    {α₂' : Fin r₂' → _} {Z₁' : Fin r₁' → Finset _} {Z₂' : Fin r₂' → Finset _}
    (hF₁ : IsExponentConePartition F₁ α₁' Z₁') (hF₂ : IsExponentConePartition F₂ α₂' Z₂')
    (hdisj : Disjoint
      {γ : σ →₀ ℕ | γ.subtypeDomain (· ≠ v) ∈ E₁ ∧ γ.subtypeDomain (¬ · ≠ v) ∈ F₁}
      {γ : σ →₀ ℕ | γ.subtypeDomain (· ≠ v) ∈ E₂ ∧ γ.subtypeDomain (¬ · ≠ v) ∈ F₂})
    {E : Set (σ →₀ ℕ)} (hE : ∀ γ : σ →₀ ℕ, γ ∈ E ↔
      (γ.subtypeDomain (· ≠ v) ∈ E₁ ∧ γ.subtypeDomain (¬ · ≠ v) ∈ F₁) ∨
      (γ.subtypeDomain (· ≠ v) ∈ E₂ ∧ γ.subtypeDomain (¬ · ≠ v) ∈ F₂)) {d : ℕ∞}
    (hdE : ∀ {r : ℕ} {α : Fin r → (σ →₀ ℕ)} {Z : Fin r → Finset σ},
      IsExponentConePartition E α Z → decompStanleyDepth Z ≤ d) :
    min (sSup {k : ℕ∞ | ∃ (r : ℕ) (α : Fin r → _) (Z : Fin r → Finset _),
          IsExponentConePartition E₁ α Z ∧ k = decompStanleyDepth Z} + decompStanleyDepth Z₁')
      (sSup {k : ℕ∞ | ∃ (r : ℕ) (α : Fin r → _) (Z : Fin r → Finset _),
          IsExponentConePartition E₂ α Z ∧ k = decompStanleyDepth Z} + decompStanleyDepth Z₂') ≤
      d := by
  classical
  cases d with | top => exact le_top | coe n =>
  by_contra! hlt
  obtain ⟨_, ⟨_, _, Z₁, hP₁, rfl⟩, h₁⟩ := exists_lt_add_of_lt_sSup_add (lt_min_iff.mp hlt).1
    (let ⟨r, α, Z, h⟩ := hE₁; ⟨decompStanleyDepth Z, r, α, Z, h, rfl⟩)
  obtain ⟨_, ⟨_, _, Z₂, hP₂, rfl⟩, h₂⟩ := exists_lt_add_of_lt_sSup_add (lt_min_iff.mp hlt).2
    (let ⟨r, α, Z, h⟩ := hE₂; ⟨decompStanleyDepth Z, r, α, Z, h, rfl⟩)
  let P : Fin 2 → Set (σ →₀ ℕ) :=
    ![{γ | γ.subtypeDomain (· ≠ v) ∈ E₁ ∧ γ.subtypeDomain (¬ · ≠ v) ∈ F₁},
      {γ | γ.subtypeDomain (· ≠ v) ∈ E₂ ∧ γ.subtypeDomain (¬ · ≠ v) ∈ F₂}]
  have hP_disj : Pairwise (Function.onFun Disjoint P) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Function.onFun, P]
    exacts [absurd rfl hij, hdisj, hdisj.symm, absurd rfl hij]
  obtain ⟨hPa, hda⟩ := hP₁.piecewise (· ≠ v) hF₁; obtain ⟨hPb, hdb⟩ := hP₂.piecewise (· ≠ v) hF₂
  obtain ⟨_, _, _, hP, hd⟩ := exists_isExponentConePartition_biUnion_of_pairwiseDisjoint
    (d := min (decompStanleyDepth Z₁ + decompStanleyDepth Z₁')
      (decompStanleyDepth Z₂ + decompStanleyDepth Z₂')) hP_disj fun k ↦ by
      fin_cases k; exacts [⟨_, _, _, hPa, min_le_of_left_le hda.ge⟩,
        ⟨_, _, _, hPb, min_le_of_right_le hdb.ge⟩]
  have hUnion : (⋃ k : Fin 2, P k) = E := Set.ext fun γ ↦ by
    simp only [Set.mem_iUnion, P, hE γ]
    exact ⟨fun ⟨k, hk⟩ ↦ by fin_cases k <;> [exact Or.inl hk; exact Or.inr hk],
      fun h ↦ h.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩
  exact absurd ((lt_min h₁ h₂).trans_le (hd.trans (hdE (hUnion ▸ hP)))) (lt_irrefl _)

private lemma isExponentConePartition_single {σ : Type*} {E : Set (σ →₀ ℕ)} (α₀ : σ →₀ ℕ)
    (Z₀ : Finset σ) (h : ∀ δ, δ ∈ E ↔ MemExponentCone α₀ Z₀ δ) :
    IsExponentConePartition E ![α₀] ![Z₀] :=
  isExponentConePartition_iff.mpr ⟨fun i _ hc ↦ (h _).mpr (by simpa [Fin.eq_zero i] using hc),
    fun _ hδ ↦ ⟨0, (h _).mp hδ, fun j _ ↦ Fin.eq_zero j⟩⟩

private lemma isExponentConePartition_singleton_zero {σ : Type*} (v : σ) :
    let v₀ : {a : σ // ¬ (a ≠ v)} := ⟨v, not_not.mpr rfl⟩
    IsExponentConePartition {δ : {a : σ // ¬ (a ≠ v)} →₀ ℕ | δ v₀ = 0} ![0]
      (![∅] : Fin 1 → Finset {a : σ // ¬ (a ≠ v)}) ∧
      decompStanleyDepth (![∅] : Fin 1 → Finset {a : σ // ¬ (a ≠ v)}) = (0 : ℕ∞) := by
  intro v₀; have hEq (a : {a : σ // ¬ (a ≠ v)}) : a = v₀ := Subtype.ext (not_not.mp a.2)
  refine ⟨isExponentConePartition_single 0 ∅ fun δ ↦ by
    rw [memExponentCone_iff]; exact ⟨fun h ↦ ⟨fun _ ↦ Nat.zero_le _,
      fun a ha ↦ absurd h (Nat.ne_of_gt (hEq a ▸ ha))⟩,
      fun h ↦ by_contra fun hne ↦ absurd (h.2 v₀ (Nat.pos_of_ne_zero hne)) (by simp)⟩,
    by simp [decompStanleyDepth_singleton]⟩

private lemma isExponentConePartition_singleton_one_le {σ : Type*} (v : σ) :
    let v₀ : {a : σ // ¬ (a ≠ v)} := ⟨v, not_not.mpr rfl⟩
    IsExponentConePartition {δ : {a : σ // ¬ (a ≠ v)} →₀ ℕ | 1 ≤ δ v₀}
      ![Finsupp.single v₀ 1] (![{v₀}] : Fin 1 → Finset {a : σ // ¬ (a ≠ v)}) ∧
      decompStanleyDepth (![{v₀}] : Fin 1 → Finset {a : σ // ¬ (a ≠ v)}) = (1 : ℕ∞) := by
  intro v₀; have hEq (a : {a : σ // ¬ (a ≠ v)}) : a = v₀ := Subtype.ext (not_not.mp a.2)
  refine ⟨isExponentConePartition_single (Finsupp.single v₀ 1) {v₀} fun δ ↦ by
    rw [memExponentCone_iff]; exact ⟨fun h ↦ ⟨fun a ↦ by simpa [hEq a] using h,
      fun a _ ↦ by simp [hEq a]⟩, fun h ↦ by simpa using h.1 v₀⟩,
    by simp [decompStanleyDepth_singleton]⟩

private lemma isExponentConePartition_singleton_univ {σ : Type*} (v : σ) :
    let v₀ : {a : σ // ¬ (a ≠ v)} := ⟨v, not_not.mpr rfl⟩
    IsExponentConePartition (Set.univ : Set ({a : σ // ¬ (a ≠ v)} →₀ ℕ)) ![0]
      (![{v₀}] : Fin 1 → Finset {a : σ // ¬ (a ≠ v)}) ∧
      decompStanleyDepth (![{v₀}] : Fin 1 → Finset {a : σ // ¬ (a ≠ v)}) = (1 : ℕ∞) := by
  intro v₀; have hEq (a : {a : σ // ¬ (a ≠ v)}) : a = v₀ := Subtype.ext (not_not.mp a.2)
  refine ⟨isExponentConePartition_single 0 {v₀} fun _ ↦ ⟨fun _ ↦ memExponentCone_iff.mpr
    ⟨fun _ ↦ Nat.zero_le _, fun a _ ↦ by simp [hEq a]⟩, fun _ ↦ trivial⟩,
    by simp [decompStanleyDepth_singleton]⟩

private lemma notMem_map_sup_X_mul_iff {K : Type u} {σ : Type v} [Field K] (v : σ)
    {I J : Ideal (MvPolynomial {u : σ // u ≠ v} K)} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) (hIJ : I ≤ J) (γ : σ →₀ ℕ) :
    monomial γ (1 : K) ∉ Ideal.map (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom I ⊔
        Ideal.span {X v} * Ideal.map (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom J ↔
      (monomial (γ.subtypeDomain (· ≠ v)) (1 : K) ∉ I ∧ γ v = 0) ∨
        (monomial (γ.subtypeDomain (· ≠ v)) (1 : K) ∉ J ∧ 1 ≤ γ v) := by
  rw [monomial_one_mem_map_sup_X_mul_iff v hI hJ hIJ]
  rcases Nat.eq_zero_or_pos (γ v) with h0 | h1
  · simp [h0]
  · simp [Nat.ne_of_gt h1, Nat.succ_le_of_lt h1]

/-- Ideal cone-splitting Stanley depth lower bound (`direct` split):
`min (sdepth I) (sdepth J + 1) ≤ sdepth (Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J)`. -/
theorem min_stanleyDepth_ideal_split_le {K : Type u} {σ : Type v} [Field K] [Finite σ] (v : σ)
    {I J : Ideal (MvPolynomial {u : σ // u ≠ v} K)} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) (hIJ : I ≤ J) :
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    let T := Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J
    min (stanleyDepth (submoduleMultigradedPiece (multigradedPiece K {u : σ // u ≠ v})
          (I : Submodule _ _)))
        (stanleyDepth (submoduleMultigradedPiece (multigradedPiece K {u : σ // u ≠ v})
          (J : Submodule _ _)) + 1) ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ) (T : Submodule _ _)) := by
  classical
  obtain ⟨hP0, hd0⟩ := isExponentConePartition_singleton_zero v
  obtain ⟨hP1, hd1⟩ := isExponentConePartition_singleton_one_le v
  have h := min_le_of_cone_slices v (exists_isExponentConePartition_ideal hI)
    (exists_isExponentConePartition_ideal hJ) hP0 hP1
    (Set.disjoint_left.mpr fun _ ⟨_, h0⟩ ⟨_, h1⟩ ↦ by simp at h0 h1; omega)
    (fun γ ↦ by simp only [Set.mem_ofPred_eq, Finsupp.subtypeDomain_apply]
                rw [monomial_one_mem_map_sup_X_mul_iff v hI hJ hIJ]; tauto)
    fun hP ↦ hP.le_stanleyDepth_ideal (isMonomialIdeal_map_sup_X_mul v hI hJ)
  rwa [← stanleyDepth_ideal_eq_sSup_conePartition hI,
    ← stanleyDepth_ideal_eq_sSup_conePartition hJ, hd0, hd1, add_zero] at h

/-- Ideal cone-splitting Stanley depth lower bound (`subquotient` split):
`min (sdepth I + 1) (sdepth (J / I) + 1) ≤ sdepth T`. -/
theorem min_stanleyDepth_ideal_subquot_split_le {K : Type u} {σ : Type v} [Field K] [Finite σ]
    (v : σ) {I J : Ideal (MvPolynomial {u : σ // u ≠ v} K)} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) (hIJ : I ≤ J) :
    let S' := MvPolynomial {u : σ // u ≠ v} K
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    let T := Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J
    min (stanleyDepth (submoduleMultigradedPiece (multigradedPiece K {u : σ // u ≠ v})
          (I : Submodule S' S')) + 1)
        (stanleyDepth (quotientMultigradedPiece
          (submoduleMultigradedPiece (multigradedPiece K {u : σ // u ≠ v}) (J : Submodule S' S'))
          (Submodule.comap (J : Submodule S' S').subtype (I : Submodule S' S'))) + 1) ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ) (T : Submodule _ _)) := by
  classical
  obtain ⟨hPu, hdu⟩ := isExponentConePartition_singleton_univ v
  obtain ⟨hP1, _⟩ := isExponentConePartition_singleton_one_le v
  have h := min_le_of_cone_slices v (exists_isExponentConePartition_ideal hI)
    (exists_isExponentConePartition_subquotient hI hJ) hPu hP1
    (Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨⟨_, h2⟩, _⟩ ↦ h2 h1)
    (fun γ ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_univ, and_true, Finsupp.subtypeDomain_apply]
      rw [monomial_one_mem_map_sup_X_mul_iff v hI hJ hIJ]
      have := @hIJ (monomial (γ.subtypeDomain (· ≠ v)) 1)
      rcases Nat.eq_zero_or_pos (γ v) with h0 | h1
      · simp [h0]
      · simp [Nat.ne_of_gt h1, Nat.succ_le_of_lt h1]; tauto)
    fun hP ↦ hP.le_stanleyDepth_ideal (isMonomialIdeal_map_sup_X_mul v hI hJ)
  rwa [← stanleyDepth_ideal_eq_sSup_conePartition hI,
    ← stanleyDepth_monomialSubquotient_eq_sSup_conePartition hI hJ, hdu] at h

private lemma exists_isExponentConePartition_quotient {K : Type u} {σ : Type v} [Field K]
    [Finite σ] {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) :
    ∃ (r : ℕ) (α : Fin r → _) (Z : Fin r → Finset _),
      IsExponentConePartition {γ : σ →₀ ℕ | monomial γ (1 : K) ∉ I} α Z := by
  simpa only [Submodule.mem_top, true_and] using
    exists_isExponentConePartition_subquotient hI isMonomialIdeal_top

/-- Quotient cone-splitting Stanley depth lower bound (`direct` split):
`min (sdepth (S' ⧸ I)) (sdepth (S' ⧸ J) + 1) ≤ sdepth (S ⧸ T)`. -/
theorem min_stanleyDepth_quotient_split_le {K : Type u} {σ : Type v} [Field K] [Finite σ] (v : σ)
    {I J : Ideal (MvPolynomial {u : σ // u ≠ v} K)} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) (hIJ : I ≤ J) :
    let S' := MvPolynomial {u : σ // u ≠ v} K
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    let T := Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J
    min (stanleyDepth (quotientMultigradedPiece (multigradedPiece K {u : σ // u ≠ v})
          (I : Submodule S' S')))
        (stanleyDepth (quotientMultigradedPiece (multigradedPiece K {u : σ // u ≠ v})
          (J : Submodule S' S')) + 1) ≤
      stanleyDepth (quotientMultigradedPiece (multigradedPiece K σ)
        (T : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  classical
  obtain ⟨hP0, hd0⟩ := isExponentConePartition_singleton_zero v
  obtain ⟨hP1, hd1⟩ := isExponentConePartition_singleton_one_le v
  have h := min_le_of_cone_slices v
    (exists_isExponentConePartition_quotient hI) (exists_isExponentConePartition_quotient hJ)
    hP0 hP1 (Set.disjoint_left.mpr fun _ ⟨_, h0⟩ ⟨_, h1⟩ ↦ by simp at h0 h1; omega)
    (fun γ ↦ by simp only [Set.mem_ofPred_eq, Finsupp.subtypeDomain_apply]
                exact notMem_map_sup_X_mul_iff v hI hJ hIJ γ)
    fun hP ↦ hP.le_stanleyDepth_quotient (isMonomialIdeal_map_sup_X_mul v hI hJ)
  rwa [← stanleyDepth_quotient_eq_sSup_conePartition hI,
    ← stanleyDepth_quotient_eq_sSup_conePartition hJ, hd0, hd1, add_zero] at h

/-- Quotient cone-splitting Stanley depth lower bound (`subquotient` split):
`min (sdepth (S' ⧸ J) + 1) (sdepth (J / I)) ≤ sdepth (S ⧸ T)`. -/
theorem min_stanleyDepth_quotient_subquot_split_le {K : Type u} {σ : Type v} [Field K] [Finite σ]
    (v : σ) {I J : Ideal (MvPolynomial {u : σ // u ≠ v} K)} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) (hIJ : I ≤ J) :
    let S' := MvPolynomial {u : σ // u ≠ v} K
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    let T := Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J
    min (stanleyDepth (quotientMultigradedPiece (multigradedPiece K {u : σ // u ≠ v})
          (J : Submodule S' S')) + 1)
        (stanleyDepth (quotientMultigradedPiece
          (submoduleMultigradedPiece (multigradedPiece K {u : σ // u ≠ v}) (J : Submodule S' S'))
          (Submodule.comap (J : Submodule S' S').subtype (I : Submodule S' S')))) ≤
      stanleyDepth (quotientMultigradedPiece (multigradedPiece K σ)
        (T : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  classical
  obtain ⟨hPu, hdu⟩ := isExponentConePartition_singleton_univ v
  obtain ⟨hP0, hd0⟩ := isExponentConePartition_singleton_zero v
  have h := min_le_of_cone_slices v (exists_isExponentConePartition_quotient hJ)
    (exists_isExponentConePartition_subquotient hI hJ) hPu hP0
    (Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨⟨h2, _⟩, _⟩ ↦ h1 h2)
    (fun γ ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_univ, and_true, Finsupp.subtypeDomain_apply]
      rw [notMem_map_sup_X_mul_iff v hI hJ hIJ]
      have := @hIJ (monomial (γ.subtypeDomain (· ≠ v)) 1)
      rcases Nat.eq_zero_or_pos (γ v) with h0 | h1
      · simp [h0]; tauto
      · simp [Nat.ne_of_gt h1, Nat.succ_le_of_lt h1])
    fun hP ↦ hP.le_stanleyDepth_quotient (isMonomialIdeal_map_sup_X_mul v hI hJ)
  rwa [← stanleyDepth_quotient_eq_sSup_conePartition hJ,
    ← stanleyDepth_monomialSubquotient_eq_sSup_conePartition hI hJ, hdu, hd0, add_zero] at h

private lemma mvPolyGradedDepth_top_ideal_le_stanleyDepth {K : Type u} {σ : Type v} [Field K]
    [Finite σ] :
    mvPolyGradedDepth K σ (⊤ : Ideal (MvPolynomial σ K)) ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        ((⊤ : Ideal (MvPolynomial σ K)) : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  classical
  have _ := Fintype.ofFinite σ; let S := MvPolynomial σ K
  have hle := (isExponentConePartition_single (0 : σ →₀ ℕ) Finset.univ
    (E := {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ (⊤ : Ideal S)}) fun _ ↦
      ⟨fun _ ↦ memExponentCone_iff.mpr ⟨fun _ ↦ Nat.zero_le _, fun k _ ↦ Finset.mem_univ k⟩,
        fun _ ↦ trivial⟩).le_stanleyDepth_ideal
    (isMonomialIdeal_top : IsMonomialIdeal (⊤ : Ideal S))
  rwa [decompStanleyDepth_singleton, Matrix.cons_val_zero, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← mvPolyGradedDepth_self_eq_card K σ,
    ← mvPolyGradedDepth_congr (Submodule.topEquiv : (⊤ : Ideal S) ≃ₗ[S] S)] at hle

private lemma stanleyDepth_bot_ideal_eq_top {K : Type u} {σ : Type v} [Field K] :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
      ((⊥ : Ideal (MvPolynomial σ K)) :
        Submodule (MvPolynomial σ K) (MvPolynomial σ K))) = ⊤ := by
  rw [stanleyDepth_ideal_eq_sSup_conePartition isMonomialIdeal_bot]
  exact le_antisymm le_top (le_sSup ⟨0, Fin.elim0, Fin.elim0,
    ⟨fun i ↦ i.elim0, fun _ h ↦ by simp at h⟩, (decompStanleyDepth_zero Fin.elim0).symm⟩)

/-- Popescu's `Lemma good` for monomial ideals. -/
theorem stanleyDepth_ideal_le_of_good_split {K : Type u} {σ : Type v} [Field K] [Finite σ]
    (v : σ) {I J : Ideal (MvPolynomial {u : σ // u ≠ v} K)} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) (hIJ : I ≤ J)
    (hgood : mvPolyGradedDepth K σ (MvPolynomial σ K ⧸
        (Ideal.map (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom I ⊔
          Ideal.span {X v} *
            Ideal.map (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom J)) ≤
      mvPolyGradedDepth K {u : σ // u ≠ v} (MvPolynomial {u : σ // u ≠ v} K ⧸ I))
    (hI_sc : mvPolyGradedDepth K {u : σ // u ≠ v} I ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K {u : σ // u ≠ v})
        (I : Submodule _ _)))
    (hJ_sc : mvPolyGradedDepth K {u : σ // u ≠ v} J ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K {u : σ // u ≠ v})
        (J : Submodule _ _))) :
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    let T := Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J
    mvPolyGradedDepth K σ T ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ) (T : Submodule _ _)) := by
  intro ι T; have hT_mon := isMonomialIdeal_map_sup_X_mul v hI hJ
  by_cases hT_top : T = ⊤; · rw [hT_top]; exact mvPolyGradedDepth_top_ideal_le_stanleyDepth
  by_cases hT_bot : T = ⊥; · rw [hT_bot, stanleyDepth_bot_ideal_eq_top]; exact le_top
  have hJ_bot : J ≠ ⊥ := fun hJb ↦ hT_bot <| by simp [T, le_bot_iff.mp (hIJ.trans_eq hJb), hJb]
  have hI_top : I ≠ ⊤ :=
    fun hIt ↦ hT_top <| by dsimp only [T]; rw [hIt, Ideal.map_top, top_sup_eq]
  rw [hT_mon.mvPolyGradedDepth_eq_quotient_add_one hT_bot hT_top]
  refine le_trans (le_min ?_ ?_) (min_stanleyDepth_ideal_split_le v hI hJ hIJ)
  · by_cases hI_bot : I = ⊥; · rw [hI_bot, stanleyDepth_bot_ideal_eq_top]; exact le_top
    exact ((add_le_add_left hgood 1).trans_eq
      (hI.mvPolyGradedDepth_eq_quotient_add_one hI_bot hI_top).symm).trans hI_sc
  · by_cases hJ_top : J = ⊤
    · subst hJ_top
      have htop_le :
          mvPolyGradedDepth K {u : σ // u ≠ v} (MvPolynomial {u : σ // u ≠ v} K ⧸ I) ≤
            mvPolyGradedDepth K {u : σ // u ≠ v} (⊤ : Ideal (MvPolynomial {u : σ // u ≠ v} K)) := by
        rw [mvPolyGradedDepth_congr (Submodule.topEquiv : (⊤ : Ideal _) ≃ₗ[_] _),
          mvPolyGradedDepth_self_eq_card]
        by_cases hI_bot : I = ⊥
        · rw [hI_bot, mvPolyGradedDepth_congr (Submodule.quotEquivOfEqBot ⊥ rfl),
            mvPolyGradedDepth_self_eq_card]
        · exact (mvPolyGradedDepth_quotient_lt_card hI_bot
            (hI.le_coordVarIdeal_univ_iff_ne_top.mpr hI_top)).le
      exact add_le_add_left
        (hgood.trans (htop_le.trans mvPolyGradedDepth_top_ideal_le_stanleyDepth)) 1
    · have hle1 := add_le_add_left (mvPolyGradedDepth_quotient_split_le_colon v hI hJ hIJ) 1
      rw [← hJ.mvPolyGradedDepth_eq_quotient_add_one hJ_bot hJ_top] at hle1
      exact hle1.trans (add_le_add_left hJ_sc 1)

/-- Popescu's `Lemma bad` for monomial ideals. -/
theorem stanleyDepth_ideal_le_of_bad_split {K : Type u} {σ : Type v} [Field K] [Finite σ]
    (v : σ) {I J : Ideal (MvPolynomial {u : σ // u ≠ v} K)} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) (hIJ : I ≤ J)
    (hI_sc : mvPolyGradedDepth K {u : σ // u ≠ v} I ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K {u : σ // u ≠ v})
        (I : Submodule _ _)))
    (hJI_sc : mvPolyGradedDepth K {u : σ // u ≠ v}
        (↥(J : Submodule _ _) ⧸ Submodule.comap (J : Submodule _ _).subtype (I : Submodule _ _)) ≤
      stanleyDepth (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K {u : σ // u ≠ v}) (J : Submodule _ _))
        (Submodule.comap (J : Submodule _ _).subtype (I : Submodule _ _)))) :
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    let T := Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J
    mvPolyGradedDepth K σ T ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ) (T : Submodule _ _)) := by
  intro ι T; have hT_mon := isMonomialIdeal_map_sup_X_mul v hI hJ
  by_cases hT_top : T = ⊤; · rw [hT_top]; exact mvPolyGradedDepth_top_ideal_le_stanleyDepth
  by_cases hT_bot : T = ⊥; · rw [hT_bot, stanleyDepth_bot_ideal_eq_top]; exact le_top
  have hI_top : I ≠ ⊤ :=
    fun hIt ↦ hT_top <| by dsimp only [T]; rw [hIt, Ideal.map_top, top_sup_eq]
  rw [hT_mon.mvPolyGradedDepth_eq_quotient_add_one hT_bot hT_top]
  refine le_trans (le_min ?_ ?_) (min_stanleyDepth_ideal_subquot_split_le v hI hJ hIJ)
  · by_cases hI_bot : I = ⊥; · rw [hI_bot, stanleyDepth_bot_ideal_eq_top, top_add]; exact le_top
    have hle1 := add_le_add_left (mvPolyGradedDepth_quotient_le_splitBase_add_one v hT_mon) 1
    rw [splitBaseIdeal_map_sup_X_mul v I J,
      ← hI.mvPolyGradedDepth_eq_quotient_add_one hI_bot hI_top] at hle1
    exact hle1.trans (add_le_add_left hI_sc 1)
  · exact add_le_add_left ((mvPolyGradedDepth_quotient_split_le_subquotient v hI hJ hIJ).trans
      hJI_sc) 1

/-- Popescu's `Lemma good` for monomial quotients. -/
theorem stanleyDepth_quotient_le_of_good_split {K : Type u} {σ : Type v} [Field K] [Finite σ]
    (v : σ) {I J : Ideal (MvPolynomial {u : σ // u ≠ v} K)} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) (hIJ : I ≤ J)
    (hgood : mvPolyGradedDepth K σ (MvPolynomial σ K ⧸
        (Ideal.map (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom I ⊔
          Ideal.span {X v} *
            Ideal.map (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom J)) ≤
      mvPolyGradedDepth K {u : σ // u ≠ v} (MvPolynomial {u : σ // u ≠ v} K ⧸ I))
    (hI_sc : mvPolyGradedDepth K {u : σ // u ≠ v} (MvPolynomial {u : σ // u ≠ v} K ⧸ I) ≤
      stanleyDepth (quotientMultigradedPiece (multigradedPiece K {u : σ // u ≠ v})
        (I : Submodule _ _)))
    (hJ_sc : mvPolyGradedDepth K {u : σ // u ≠ v} (MvPolynomial {u : σ // u ≠ v} K ⧸ J) ≤
      stanleyDepth (quotientMultigradedPiece (multigradedPiece K {u : σ // u ≠ v})
        (J : Submodule _ _))) :
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    let T := Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ T) ≤
      stanleyDepth (quotientMultigradedPiece (multigradedPiece K σ) (T : Submodule _ _)) :=
  le_trans (le_min (hgood.trans hI_sc)
    ((mvPolyGradedDepth_quotient_split_le_colon v hI hJ hIJ).trans (add_le_add_left hJ_sc 1)))
    (min_stanleyDepth_quotient_split_le v hI hJ hIJ)

/-- Popescu's `Lemma bad` for monomial quotients. -/
theorem stanleyDepth_quotient_le_of_bad_split {K : Type u} {σ : Type v} [Field K] [Finite σ]
    (v : σ) {I J : Ideal (MvPolynomial {u : σ // u ≠ v} K)} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) (hIJ : I ≤ J)
    (hJ_sc : mvPolyGradedDepth K {u : σ // u ≠ v} (MvPolynomial {u : σ // u ≠ v} K ⧸ J) ≤
      stanleyDepth (quotientMultigradedPiece (multigradedPiece K {u : σ // u ≠ v})
        (J : Submodule _ _)))
    (hJI_sc : mvPolyGradedDepth K {u : σ // u ≠ v}
        (↥(J : Submodule _ _) ⧸ Submodule.comap (J : Submodule _ _).subtype (I : Submodule _ _)) ≤
      stanleyDepth (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K {u : σ // u ≠ v}) (J : Submodule _ _))
        (Submodule.comap (J : Submodule _ _).subtype (I : Submodule _ _)))) :
    let ι := (rename (Subtype.val : {u : σ // u ≠ v} → σ)).toRingHom
    let T := Ideal.map ι I ⊔ Ideal.span {X v} * Ideal.map ι J
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ T) ≤
      stanleyDepth (quotientMultigradedPiece (multigradedPiece K σ) (T : Submodule _ _)) :=
  le_trans (le_min
    ((mvPolyGradedDepth_quotient_split_le_colon v hI hJ hIJ).trans (add_le_add_left hJ_sc 1))
    ((mvPolyGradedDepth_quotient_split_le_subquotient v hI hJ hIJ).trans hJI_sc))
    (min_stanleyDepth_quotient_subquot_split_le v hI hJ hIJ)

end CodimensionOneAndSplitting
end MvPolynomial
