/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.ReesMatrix
public import PaperLib.GroupTheory.Semigroup.Separability.Basic

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.Group
import PaperLib.GroupTheory.Semigroup.Stability

/-!
# Normalisation, Rees's Theorem, Matrix Rank, and Residual Finiteness of Rees Matrix Semigroups

This module develops normalisation and structural theory for Rees matrix semigroups without zero
`Semigroup.ReesMatrix G I Λ P` over a group `G`, together with Golubov's finite-rank criterion for
residual finiteness and an explicit counterexample over `Multiplicative ℤ` separating Golubov's
existential finite-rank criterion from the stronger universal formulation (requiring finite rank
modulo every finite-index normal subgroup).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Semigroup.ReesMatrix.IsNormalisedAt`, `Semigroup.ReesMatrix.IsNormalised`,
  `Semigroup.ReesMatrix.normalisedSandwich`, `Semigroup.ReesMatrix.mulEquivNormalised`:
  sandwich-matrix normalisation at `(i₀, j₀)` and induced multiplicative isomorphisms.
* `Semigroup.ReesMatrix.colEquiv`, `Semigroup.ReesMatrix.colSetoid`,
  `Semigroup.ReesMatrix.rowEquiv`, `Semigroup.ReesMatrix.rowSetoid`,
  `Semigroup.ReesMatrix.HasFiniteRank`, `Semigroup.ReesMatrix.quotientMatrix`:
  column and row projective equivalence relations, finite matrix rank, and quotient matrices modulo
  normal subgroups.
* `Semigroup.ReesMatrix.counterexampleMatrix`, `Semigroup.ReesMatrix.evenSubgroup`:
  diagonal `3^i` sandwich matrix over `Multiplicative ℤ` and the index-`2` subgroup `2ℤ`.

## Main results

* `Semigroup.ReesMatrix.isNormalisedAt_normalisedSandwich`,
  `Semigroup.ReesMatrix.exists_normalised_mulEquiv`: every Rees matrix semigroup over a group with
  nonempty index sets is isomorphic to one with a normalised sandwich matrix.
* `Semigroup.ReesMatrix.isSimple`, `Semigroup.ReesMatrix.isCompletelySimple`,
  `Semigroup.IsCompletelySimple.exists_mulEquiv_reesMatrix`: Rees's theorem characterizing nonempty
  completely simple semigroups up to isomorphism as Rees matrix semigroups over groups with
  normalised sandwich matrices.
* `Semigroup.ReesMatrix.hasFiniteRank_quotientMatrix_normalisedSandwich`,
  `Semigroup.ReesMatrix.hasFiniteRank_of_finite_of_finite_or`: invariance of quotient finite rank
  under normalisation and Golubov's finite-index-set lemma.
* `Semigroup.ReesMatrix.isResiduallyFinite_iff`,
  `Semigroup.ReesMatrix.isResiduallyFinite_iff_hasFiniteRank_of_finite`,
  `Semigroup.ReesMatrix.isResiduallyFinite_iff_group_of_finite_or`: Golubov's residual finiteness
  theorem and finite-group / finite-index specializations.
* `Semigroup.ReesMatrix.isResiduallyFinite_counterexampleMatrix`,
  `Semigroup.ReesMatrix.not_hasFiniteRank_quotientMatrix_two_counterexampleMatrix`: residual
  finiteness of `ReesMatrix (Multiplicative ℤ) ℕ ℕ counterexampleMatrix` contrasted with infinite
  column rank modulo `2ℤ`.

## References

* J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs, New
  Series 12, Oxford University Press, 1995, doi:10.1093/oso/9780198511946.001.0001,
  ISBN 0-19-851194-9.
* A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups, Volume I*, Mathematical
  Surveys and Monographs 7, American Mathematical Society, 1961, doi:10.1090/surv/007.1,
  ISBN 978-0-8218-0271-7.
* D. Rees, *On semi-groups*, Math. Proc. Cambridge Philos. Soc. (1940),
  doi:10.1017/s0305004100017436.
* D. B. McAlister, *Regular Rees matrix semigroups and regular Dubreil-Jacotin semigroups*,
  J. Austral. Math. Soc. (1981), doi:10.1017/s1446788700019467.
* M. V. Lawson, *Rees matrix semigroups*, Proc. Edinburgh Math. Soc. (1990),
  doi:10.1017/s0013091500028856.
* H. Ayık and N. Ruškuc, *Generators and relations of Rees matrix semigroups*,
  Proc. Edinburgh Math. Soc. (1999), doi:10.1017/s0013091500020472.
-/

public section

namespace Semigroup

namespace ReesMatrix

/-! ### 1. Sandwich-Matrix Normalisation and Simplicity -/

section Normalisation

/-- A sandwich matrix `P : Λ → I → G` is *normalised at `(i₀, j₀)`* if column `i₀` and row
`j₀` are identically `1`. -/
@[expose] def IsNormalisedAt {G I Λ : Type*} [One G] (P : Λ → I → G) (i₀ : I) (j₀ : Λ) : Prop :=
  (∀ j : Λ, P j i₀ = 1) ∧ (∀ i : I, P j₀ i = 1)

/-- Definitional unfolding of `Semigroup.ReesMatrix.IsNormalisedAt`. -/
lemma isNormalisedAt_def {G I Λ : Type*} [One G] (P : Λ → I → G) (i₀ : I) (j₀ : Λ) :
    IsNormalisedAt P i₀ j₀ = ((∀ j : Λ, P j i₀ = 1) ∧ (∀ i : I, P j₀ i = 1)) := by rfl

/-- Simp characterization of `Semigroup.ReesMatrix.IsNormalisedAt`. -/
@[simp, grind =] theorem isNormalisedAt_iff {G I Λ : Type*} [One G] {P : Λ → I → G}
    {i₀ : I} {j₀ : Λ} :
    IsNormalisedAt P i₀ j₀ ↔ (∀ j : Λ, P j i₀ = 1) ∧ (∀ i : I, P j₀ i = 1) := by rfl

/-- A sandwich matrix `P : Λ → I → G` is *normalised* if it is normalised at some pair
`(i₀, j₀)`. -/
@[expose] def IsNormalised {G I Λ : Type*} [One G] (P : Λ → I → G) : Prop :=
  ∃ (i₀ : I) (j₀ : Λ), IsNormalisedAt P i₀ j₀

/-- Definitional unfolding of `Semigroup.ReesMatrix.IsNormalised`. -/
lemma isNormalised_def {G I Λ : Type*} [One G] (P : Λ → I → G) :
    IsNormalised P = ∃ (i₀ : I) (j₀ : Λ), IsNormalisedAt P i₀ j₀ := by rfl

/-- Simp characterization of `Semigroup.ReesMatrix.IsNormalised`. -/
@[simp, grind =] theorem isNormalised_iff {G I Λ : Type*} [One G] {P : Λ → I → G} :
    IsNormalised P ↔ ∃ (i₀ : I) (j₀ : Λ), IsNormalisedAt P i₀ j₀ := by rfl

/-- The sandwich matrix obtained from `P : Λ → I → G` by normalising at `(i₀, j₀)`:
`(j, i) ↦ (P j₀ i₀ * (P j i₀)⁻¹) * P j i * (P j₀ i)⁻¹`. -/
@[expose] def normalisedSandwich {G I Λ : Type*} [Group G] (P : Λ → I → G) (i₀ : I) (j₀ : Λ) :
    Λ → I → G :=
  fun j i ↦ (P j₀ i₀ * (P j i₀)⁻¹) * P j i * (P j₀ i)⁻¹

/-- Definitional unfolding of `Semigroup.ReesMatrix.normalisedSandwich`. -/
lemma normalisedSandwich_def {G I Λ : Type*} [Group G] (P : Λ → I → G) (i₀ : I) (j₀ : Λ) :
    normalisedSandwich P i₀ j₀ =
      fun j i ↦ (P j₀ i₀ * (P j i₀)⁻¹) * P j i * (P j₀ i)⁻¹ := by rfl

/-- Pointwise evaluation of `Semigroup.ReesMatrix.normalisedSandwich`. -/
@[simp, grind =] theorem normalisedSandwich_apply {G I Λ : Type*} [Group G]
    (P : Λ → I → G) (i₀ : I) (j₀ : Λ) (j : Λ) (i : I) :
    normalisedSandwich P i₀ j₀ j i = (P j₀ i₀ * (P j i₀)⁻¹) * P j i * (P j₀ i)⁻¹ := by rfl

/-- `normalisedSandwich P i₀ j₀` is normalised at `(i₀, j₀)`. -/
theorem isNormalisedAt_normalisedSandwich {G I Λ : Type*} [Group G]
    (P : Λ → I → G) (i₀ : I) (j₀ : Λ) :
    IsNormalisedAt (normalisedSandwich P i₀ j₀) i₀ j₀ := by
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · simp [normalisedSandwich_apply]
  · simp [normalisedSandwich_apply]

/-- `normalisedSandwich P i₀ j₀` satisfies `IsNormalised`. -/
theorem isNormalised_normalisedSandwich {G I Λ : Type*} [Group G]
    (P : Λ → I → G) (i₀ : I) (j₀ : Λ) :
    IsNormalised (normalisedSandwich P i₀ j₀) :=
  ⟨i₀, j₀, isNormalisedAt_normalisedSandwich P i₀ j₀⟩

/-- Canonical multiplicative isomorphism from `ReesMatrix G I Λ P` to
`ReesMatrix G I Λ (normalisedSandwich P i₀ j₀)`. -/
@[expose] def mulEquivNormalised {G I Λ : Type*} [Group G] (P : Λ → I → G) (i₀ : I) (j₀ : Λ) :
    ReesMatrix G I Λ P ≃* ReesMatrix G I Λ (normalisedSandwich P i₀ j₀) where
  toFun x := ⟨x.row, P j₀ x.row * x.val * (P x.col i₀ * (P j₀ i₀)⁻¹), x.col⟩
  invFun y := ⟨y.row, (P j₀ y.row)⁻¹ * y.val * (P j₀ i₀ * (P y.col i₀)⁻¹), y.col⟩
  left_inv x := ReesMatrix.ext rfl (by group) rfl
  right_inv y := ReesMatrix.ext rfl (by group) rfl
  map_mul' x y := ReesMatrix.ext rfl (by
    simp only [mul_val, mul_row, mul_col, normalisedSandwich_apply]
    group) rfl

/-- Forward application of `Semigroup.ReesMatrix.mulEquivNormalised`. -/
@[simp, grind =] theorem mulEquivNormalised_apply {G I Λ : Type*} [Group G]
    (P : Λ → I → G) (i₀ : I) (j₀ : Λ) (x : ReesMatrix G I Λ P) :
    mulEquivNormalised P i₀ j₀ x =
      ⟨x.row, P j₀ x.row * x.val * (P x.col i₀ * (P j₀ i₀)⁻¹), x.col⟩ := by rfl

/-- Inverse application of `Semigroup.ReesMatrix.mulEquivNormalised`. -/
@[simp, grind =] theorem mulEquivNormalised_symm_apply {G I Λ : Type*} [Group G]
    (P : Λ → I → G) (i₀ : I) (j₀ : Λ)
    (y : ReesMatrix G I Λ (normalisedSandwich P i₀ j₀)) :
    (mulEquivNormalised P i₀ j₀).symm y =
      ⟨y.row, (P j₀ y.row)⁻¹ * y.val * (P j₀ i₀ * (P y.col i₀)⁻¹), y.col⟩ := by rfl

/-- Every Rees matrix semigroup over a group with nonempty index sets is isomorphic to one with
a normalised sandwich matrix. -/
theorem exists_normalised_mulEquiv {G I Λ : Type*} [Group G] [Nonempty I] [Nonempty Λ]
    (P : Λ → I → G) :
    ∃ P' : Λ → I → G,
      IsNormalised P' ∧ Nonempty (ReesMatrix G I Λ P ≃* ReesMatrix G I Λ P') := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨j₀⟩ := ‹Nonempty Λ›
  exact ⟨normalisedSandwich P i₀ j₀, isNormalised_normalisedSandwich P i₀ j₀,
    ⟨mulEquivNormalised P i₀ j₀⟩⟩

/-- Characterization of idempotent elements in `ReesMatrix G I Λ P` over a group `G`. -/
@[simp, grind =] theorem isIdempotentElem_iff {G I Λ : Type*} [Group G] {P : Λ → I → G}
    {x : ReesMatrix G I Λ P} :
    IsIdempotentElem x ↔ x.val = (P x.col x.row)⁻¹ := by
  rw [_root_.isIdempotentElem_iff, ReesMatrix.ext_iff]
  simp only [mul_row, mul_val, mul_col, true_and, and_true]
  constructor
  · intro h
    have h' : x.val * P x.col x.row * x.val = 1 * x.val := by simpa only [one_mul] using h
    exact eq_inv_of_mul_eq_one_left (mul_right_cancel h')
  · intro hx
    rw [hx, inv_mul_cancel, one_mul]

/-- Every idempotent in `ReesMatrix G I Λ P` over a group `G` is primitive. -/
theorem isPrimitiveIdempotent_iff {G I Λ : Type*} [Group G] {P : Λ → I → G}
    {e : ReesMatrix G I Λ P} :
    IsPrimitiveIdempotent e ↔ IsIdempotentElem e := by
  refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, fun f hf hfe hef ↦ ?_⟩⟩
  have hcol : f.col = e.col := (congrArg col hfe).symm
  have hrow : f.row = e.row := (congrArg row hef).symm
  exact ReesMatrix.ext hrow (by
    rw [isIdempotentElem_iff.mp hf, isIdempotentElem_iff.mp he, hcol, hrow]) hcol

/-- Every Rees matrix semigroup over a group is simple. -/
theorem isSimple {G I Λ : Type*} [Group G] (P : Λ → I → G) :
    Semigroup.IsSimple (ReesMatrix G I Λ P) := by
  refine isSimple_iff_forall_exists_mul_mul.mpr fun a b ↦ ?_
  refine ⟨⟨b.row, 1, a.col⟩, ⟨a.row, (P a.col a.row * a.val * P a.col a.row)⁻¹ * b.val, b.col⟩,
    ?_⟩
  exact ReesMatrix.ext rfl (by simp only [mul_val, mul_col]; group) rfl

/-- Every Rees matrix semigroup over a group with nonempty index sets is completely simple. -/
theorem isCompletelySimple {G I Λ : Type*} [Group G] [Nonempty I] [Nonempty Λ] (P : Λ → I → G) :
    Semigroup.IsCompletelySimple (ReesMatrix G I Λ P) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨j₀⟩ := ‹Nonempty Λ›
  have he : IsIdempotentElem (⟨i₀, (P j₀ i₀)⁻¹, j₀⟩ : ReesMatrix G I Λ P) :=
    isIdempotentElem_iff.mpr rfl
  exact ⟨inferInstance, isSimple P, ⟨i₀, (P j₀ i₀)⁻¹, j₀⟩, isPrimitiveIdempotent_iff.mpr he⟩

end Normalisation

end ReesMatrix

/-! ### 2. Rees's Structure Theorem for Completely Simple Semigroups -/

section ReesTheorem

private lemma isSubgroupSet_corner_of_isPrimitiveIdempotent {S : Type*} [Semigroup S]
    (hSimp : IsSimple S) {e : S} (he_prim : IsPrimitiveIdempotent e) :
    IsSubgroupSet {x : S | e * x = x ∧ x * e = x} := by
  have he := he_prim.1
  let H : Set S := {x : S | e * x = x ∧ x * e = x}
  have hid : ∀ x ∈ H, e * x = x ∧ x * e = x := fun _ hx ↦ hx
  have hmul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H := fun x hx y hy ↦
    ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hy.2]⟩
  have hright : ∀ b ∈ H, ∃ z ∈ H, b * z = e := fun b hb ↦ by
    obtain ⟨x, y, hxy⟩ := isSimple_iff_forall_exists_mul_mul.mp hSimp b e
    let x' := e * x * e
    let y' := e * y * e
    have hxb : x' * b * y' = e := by
      calc x' * b * y' = (e * x * e) * b * (e * y * e) := rfl
        _ = e * x * ((e * b) * e) * y * e := by simp only [mul_assoc]
        _ = e * (x * b * y) * e := by rw [hb.1, hb.2]; simp only [mul_assoc]
        _ = e := by rw [hxy, he.eq, he.eq]
    let z := y' * x'
    have hzH : z ∈ H := ⟨by dsimp only [z, y', x']; simp only [← mul_assoc, he.eq],
      by dsimp only [z, y', x']; simp only [mul_assoc, he.eq]⟩
    have hbz_idem : IsIdempotentElem (b * z) := by
      change (b * (y' * x')) * (b * (y' * x')) = b * (y' * x')
      calc b * (y' * x') * (b * (y' * x')) = b * y' * (x' * b * y') * x' := by
            simp only [mul_assoc]
        _ = b * y' * e * x' := by rw [hxb]
        _ = b * (y' * x') := by
          have : y' * e = y' := by dsimp only [y']; rw [mul_assoc, he.eq]
          rw [mul_assoc b y' e, this, mul_assoc]
    have hbz_eq : b * z = e := he_prim.2 hbz_idem
      (by rw [mul_assoc, hzH.2]) (by rw [← mul_assoc, hb.1])
    exact ⟨z, hzH, hbz_eq⟩
  refine ⟨e, ⟨he.eq, he.eq⟩, he, hid, hmul, fun b hb ↦ ?_⟩
  obtain ⟨z, hzH, hbz⟩ := hright b hb
  obtain ⟨w, hwH, hzw⟩ := hright z hzH
  have hwb : w = b := by
    calc w = e * w := hwH.1.symm
      _ = (b * z) * w := by rw [hbz]
      _ = b * (z * w) := mul_assoc b z w
      _ = b * e := by rw [hzw]
      _ = b := hb.2
  exact ⟨z, hzH, hbz, hwb ▸ hzw⟩

private lemma corner_eq_greenHClass_of_isPrimitiveIdempotent {S : Type*} [Semigroup S]
    (hSimp : IsSimple S) {e : S} (he_prim : IsPrimitiveIdempotent e) :
    {x : S | e * x = x ∧ x * e = x} = greenHClass e := by
  have he := he_prim.1
  have hSub := isSubgroupSet_corner_of_isPrimitiveIdempotent hSimp he_prim
  obtain ⟨e', he'H, _, hid, _, hinv⟩ := isSubgroupSet_iff.mp hSub
  have heq : e' = e := (he'H.1).symm.trans (hid e ⟨he.eq, he.eq⟩).2
  subst heq
  refine Set.Subset.antisymm (subset_greenHClass_of_isSubgroupSet (fun x hx ↦ hx)
    fun x hx ↦ let ⟨y, hy, hxy, hyx⟩ := hinv x hx; ⟨y, hy, hxy, hyx⟩) fun x hx ↦ ?_
  exact ⟨he.mul_eq_right_of_greenRLE hx.greenR.1, he.mul_eq_left_of_greenLLE hx.greenL.1⟩

private lemma left_inv_mul_eq_of_mul_right {S : Type*} [Semigroup S]
    (hSimp : IsSimple S) {e : S} (he_prim : IsPrimitiveIdempotent e)
    {y : S} (hye : y * e = y) :
    ∃ k ∈ greenHClass e, k * (e * y) = e ∧ (e * y) * k = e ∧ k * y = e := by
  have he := he_prim.1
  have hCorner := corner_eq_greenHClass_of_isPrimitiveIdempotent hSimp he_prim
  have hey_mem : e * y ∈ greenHClass e := (Set.ext_iff.mp hCorner _).mp
    ⟨by rw [← mul_assoc, he.eq], by rw [mul_assoc, hye]⟩
  let _ : Group (greenHClass e) := greenHClassGroup he
  let eyG : greenHClass e := ⟨e * y, hey_mem⟩
  let kG : greenHClass e := eyG⁻¹
  have hk_mul : kG.1 * (e * y) = e := congrArg Subtype.val (inv_mul_cancel eyG)
  have hmul_k : (e * y) * kG.1 = e := congrArg Subtype.val (mul_inv_cancel eyG)
  have hk_corner : e * kG.1 = kG.1 ∧ kG.1 * e = kG.1 := (Set.ext_iff.mp hCorner kG.1).mpr kG.2
  have hky_mem : kG.1 * y ∈ greenHClass e := (Set.ext_iff.mp hCorner _).mp
    ⟨by rw [← mul_assoc, hk_corner.1], by rw [mul_assoc, hye]⟩
  have hprod : eyG * ⟨kG.1 * y, hky_mem⟩ = eyG * (1 : greenHClass e) := Subtype.ext <| by
    change (e * y) * (kG.1 * y) = (e * y) * e
    rw [← mul_assoc (e * y) kG.1 y, hmul_k]
    conv_rhs => rw [mul_assoc, hye]
  exact ⟨kG.1, kG.2, hk_mul, hmul_k, congrArg Subtype.val (mul_left_cancel hprod)⟩

private lemma mul_right_inv_eq_of_left_mul {S : Type*} [Semigroup S]
    (hSimp : IsSimple S) {e : S} (he_prim : IsPrimitiveIdempotent e)
    {z : S} (hez : e * z = z) :
    ∃ m ∈ greenHClass e, m * (z * e) = e ∧ (z * e) * m = e ∧ z * m = e := by
  have he := he_prim.1
  have hCorner := corner_eq_greenHClass_of_isPrimitiveIdempotent hSimp he_prim
  have hze_mem : z * e ∈ greenHClass e := (Set.ext_iff.mp hCorner _).mp
    ⟨by rw [← mul_assoc, hez], by rw [mul_assoc, he.eq]⟩
  let _ : Group (greenHClass e) := greenHClassGroup he
  let zeG : greenHClass e := ⟨z * e, hze_mem⟩
  let mG : greenHClass e := zeG⁻¹
  have hm_mul : mG.1 * (z * e) = e := congrArg Subtype.val (inv_mul_cancel zeG)
  have hmul_m : (z * e) * mG.1 = e := congrArg Subtype.val (mul_inv_cancel zeG)
  have hm_corner : e * mG.1 = mG.1 ∧ mG.1 * e = mG.1 := (Set.ext_iff.mp hCorner mG.1).mpr mG.2
  have hzm_mem : z * mG.1 ∈ greenHClass e := (Set.ext_iff.mp hCorner _).mp
    ⟨by rw [← mul_assoc, hez], by rw [mul_assoc, hm_corner.2]⟩
  have hprod : ⟨z * mG.1, hzm_mem⟩ * zeG = (1 : greenHClass e) * zeG := Subtype.ext <| by
    change (z * mG.1) * (z * e) = e * (z * e)
    rw [mul_assoc z mG.1 (z * e), hm_mul]
    conv_rhs => rw [← mul_assoc, hez]
  exact ⟨mG.1, mG.2, hm_mul, hmul_m, congrArg Subtype.val (mul_right_cancel hprod)⟩

private lemma corner_inv_mul_sandwich_eq {S : Type*} [Semigroup S]
    (hSimp : IsSimple S) {e : S} (he_prim : IsPrimitiveIdempotent e) (x : S) :
    let he := he_prim.1
    let hCorner := corner_eq_greenHClass_of_isPrimitiveIdempotent hSimp he_prim
    let _ : Group (greenHClass e) := greenHClassGroup he
    let hex_mem : e * x * e ∈ greenHClass e := (Set.ext_iff.mp hCorner _).mp
      ⟨by rw [← mul_assoc, ← mul_assoc, he.eq], by rw [mul_assoc, he.eq]⟩
    let g : greenHClass e := ⟨e * x * e, hex_mem⟩
    let h : greenHClass e := g⁻¹
    x * h.1 * x = x := by
  have he := he_prim.1
  have hCorner := corner_eq_greenHClass_of_isPrimitiveIdempotent hSimp he_prim
  let _ : Group (greenHClass e) := greenHClassGroup he
  have hex_mem : e * x * e ∈ greenHClass e := (Set.ext_iff.mp hCorner _).mp
    ⟨by rw [← mul_assoc, ← mul_assoc, he.eq], by rw [mul_assoc, he.eq]⟩
  let g : greenHClass e := ⟨e * x * e, hex_mem⟩
  let h : greenHClass e := g⁻¹
  obtain ⟨a, b, hab⟩ := isSimple_iff_forall_exists_mul_mul.mp hSimp e x
  let y := a * e
  let z := e * b
  have hye : y * e = y := by dsimp only [y]; rw [mul_assoc, he.eq]
  have hez : e * z = z := by dsimp only [z]; rw [← mul_assoc, he.eq]
  have hyz : y * z = x := by
    dsimp only [y, z]
    rw [mul_assoc a e (e * b), ← mul_assoc e e b, he.eq, ← mul_assoc, hab]
  obtain ⟨k, hk_mem, _, heyk, hky⟩ := left_inv_mul_eq_of_mul_right hSimp he_prim hye
  obtain ⟨m, hm_mem, _, hzem, hzm⟩ := mul_right_inv_eq_of_left_mul hSimp he_prim hez
  let mkG : greenHClass e := ⟨m, hm_mem⟩ * ⟨k, hk_mem⟩
  have hmk_eq : h = mkG := by
    refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
    have hk_corner : e * k = k ∧ k * e = k := (Set.ext_iff.mp hCorner k).mpr hk_mem
    change (e * x * e) * (m * k) = e
    calc (e * x * e) * (m * k) = (e * (y * z) * e) * (m * k) := by rw [hyz]
      _ = (e * y) * ((z * e) * m) * k := by simp only [mul_assoc]
      _ = (e * y) * e * k := by rw [hzem]
      _ = (e * y) * k := by rw [mul_assoc (e * y) e k, hk_corner.1]
      _ = e := heyk
  have hh_val : h.1 = m * k := congrArg Subtype.val hmk_eq
  calc x * h.1 * x = (y * z) * (m * k) * (y * z) := by rw [hyz, hh_val]
    _ = y * (z * m) * (k * y) * z := by simp only [mul_assoc]
    _ = (y * e) * (e * z) := by rw [hzm, hky]; simp only [mul_assoc]
    _ = x := by rw [hye, hez, hyz]

/-- **Rees's Theorem**: every nonempty completely simple semigroup `S : Type u` is isomorphic to
a Rees matrix semigroup `ReesMatrix G I Λ P` over a group `G : Type u` with nonempty index sets
`I, Λ : Type u` and a normalised sandwich matrix `P : Λ → I → G`. -/
theorem IsCompletelySimple.exists_mulEquiv_reesMatrix.{u} {S : Type u} [Semigroup S]
    [Nonempty S] (hS : Semigroup.IsCompletelySimple S) :
    ∃ (G I Λ : Type u) (_ : Group G) (_ : Nonempty I) (_ : Nonempty Λ) (P : Λ → I → G),
      ReesMatrix.IsNormalised P ∧ Nonempty (S ≃* ReesMatrix G I Λ P) := by
  -- Step 1: Choose a primitive idempotent `e` and set up `G = H_e`, `I`, `Λ`, and normalised `P`.
  let _ := ‹Nonempty S›
  obtain ⟨_, hSimp, e, he_prim⟩ := hS
  have he := he_prim.1
  have hCorner := corner_eq_greenHClass_of_isPrimitiveIdempotent hSimp he_prim
  let G : Type u := greenHClass e
  let _ : Group G := greenHClassGroup he
  let I : Type u := {p : S // IsIdempotentElem p ∧ GreenL e p}
  let Λ : Type u := {q : S // IsIdempotentElem q ∧ GreenR e q}
  have hI_ne : Nonempty I := ⟨⟨e, he, GreenL.refl e⟩⟩
  have hΛ_ne : Nonempty Λ := ⟨⟨e, he, GreenR.refl e⟩⟩
  have hI_rel : ∀ p : I, p.1 * e = p.1 ∧ e * p.1 = e := fun p ↦
    ⟨he.mul_eq_left_of_greenLLE p.2.2.2, p.2.1.mul_eq_left_of_greenLLE p.2.2.1⟩
  have hΛ_rel : ∀ q : Λ, e * q.1 = q.1 ∧ q.1 * e = e := fun q ↦
    ⟨he.mul_eq_right_of_greenRLE q.2.2.2, q.2.1.mul_eq_right_of_greenRLE q.2.2.1⟩
  let P : Λ → I → G := fun q p ↦ ⟨q.1 * p.1, (Set.ext_iff.mp hCorner _).mp
    ⟨by rw [← mul_assoc, (hΛ_rel q).1], by rw [mul_assoc, (hI_rel p).1]⟩⟩
  have hP_norm : ReesMatrix.IsNormalised P := by
    refine ⟨⟨e, he, GreenL.refl e⟩, ⟨e, he, GreenR.refl e⟩, fun q ↦ Subtype.ext ?_,
      fun p ↦ Subtype.ext ?_⟩
    · exact (hΛ_rel q).2
    · exact (hI_rel p).2
  -- Step 2: Define the inverse map `S → ReesMatrix G I Λ P` via `x ↦ (x h, e x e, h x)`.
  have hex_mem : ∀ x : S, e * x * e ∈ greenHClass e := fun x ↦ (Set.ext_iff.mp hCorner _).mp
    ⟨by rw [← mul_assoc, ← mul_assoc, he.eq], by rw [mul_assoc, he.eq]⟩
  have hxhx : ∀ x : S,
      let g : G := ⟨e * x * e, hex_mem x⟩
      let h : G := g⁻¹
      x * h.1 * x = x := corner_inv_mul_sandwich_eq hSimp he_prim
  let invMap : S → ReesMatrix G I Λ P := fun x ↦
    let g : G := ⟨e * x * e, hex_mem x⟩
    let h : G := g⁻¹
    have hh_corner : e * h.1 = h.1 ∧ h.1 * e = h.1 := (Set.ext_iff.mp hCorner h.1).mpr h.2
    have hgh : g.1 * h.1 = e := congrArg Subtype.val (mul_inv_cancel g)
    have hhg : h.1 * g.1 = e := congrArg Subtype.val (inv_mul_cancel g)
    have hxh_idem : IsIdempotentElem (x * h.1) := by
      change (x * h.1) * (x * h.1) = x * h.1
      rw [← mul_assoc (x * h.1) x h.1, hxhx x]
    have hxh_L : GreenL e (x * h.1) := by
      refine ⟨⟨e, ?_⟩, ⟨x * h.1, ?_⟩⟩
      · exact (WithOne.coe_mul _ _).symm.trans <| congrArg WithOne.coe <|
          calc e * (x * h.1) = e * (x * (e * h.1)) := by conv_lhs => rw [← hh_corner.1]
            _ = (e * x * e) * h.1 := by simp only [mul_assoc]
            _ = e := hgh
      · exact (WithOne.coe_mul _ _).symm.trans <| congrArg WithOne.coe <|
          by rw [mul_assoc, hh_corner.2]
    have hhx_idem : IsIdempotentElem (h.1 * x) := by
      change (h.1 * x) * (h.1 * x) = h.1 * x
      rw [mul_assoc h.1 x (h.1 * x), ← mul_assoc x h.1 x, hxhx x]
    have hhx_R : GreenR e (h.1 * x) := by
      refine ⟨⟨e, ?_⟩, ⟨h.1 * x, ?_⟩⟩
      · exact (WithOne.coe_mul _ _).symm.trans <| congrArg WithOne.coe <|
          calc (h.1 * x) * e = ((h.1 * e) * x) * e := by conv_lhs => rw [← hh_corner.2]
            _ = h.1 * (e * x * e) := by simp only [mul_assoc]
            _ = e := hhg
      · exact (WithOne.coe_mul _ _).symm.trans <| congrArg WithOne.coe <|
          by rw [← mul_assoc, hh_corner.1]
    ⟨⟨x * h.1, hxh_idem, hxh_L⟩, g, ⟨h.1 * x, hhx_idem, hhx_R⟩⟩
  -- Step 3: Verify `ReesMatrix G I Λ P ≃* S` via `(p, g, q) ↦ p * g * q`.
  let iso : ReesMatrix G I Λ P ≃* S :=
    { toFun := fun m ↦ m.row.1 * m.val.1 * m.col.1
      invFun := invMap
      left_inv := fun ⟨p, g, q⟩ ↦ by
        have hg_corner : e * g.1 = g.1 ∧ g.1 * e = g.1 := (Set.ext_iff.mp hCorner g.1).mpr g.2
        have hex_eq : e * (p.1 * g.1 * q.1) * e = g.1 := by
          calc e * (p.1 * g.1 * q.1) * e = (e * p.1) * g.1 * (q.1 * e) := by
                simp only [mul_assoc]
            _ = e * g.1 * e := by rw [(hI_rel p).2, (hΛ_rel q).2]
            _ = g.1 := by rw [hg_corner.1, hg_corner.2]
        have hg' : (⟨e * (p.1 * g.1 * q.1) * e, hex_mem (p.1 * g.1 * q.1)⟩ : G) = g :=
          Subtype.ext hex_eq
        let h : G := (⟨e * (p.1 * g.1 * q.1) * e, hex_mem (p.1 * g.1 * q.1)⟩ : G)⁻¹
        have hh_eq : h = g⁻¹ := congrArg Inv.inv hg'
        have hh_corner : e * h.1 = h.1 ∧ h.1 * e = h.1 := (Set.ext_iff.mp hCorner h.1).mpr h.2
        have hgh : g.1 * h.1 = e := by
          rw [hh_eq]; exact congrArg Subtype.val (mul_inv_cancel g)
        have hhg : h.1 * g.1 = e := by
          rw [hh_eq]; exact congrArg Subtype.val (inv_mul_cancel g)
        have hrow : (p.1 * g.1 * q.1) * h.1 = p.1 := by
          calc (p.1 * g.1 * q.1) * h.1 = (p.1 * g.1 * q.1) * (e * h.1) := by
                conv_lhs => rw [← hh_corner.1]
            _ = p.1 * g.1 * ((q.1 * e) * h.1) := by simp only [mul_assoc]
            _ = p.1 * (g.1 * h.1) := by rw [(hΛ_rel q).2, hh_corner.1, mul_assoc]
            _ = p.1 := by rw [hgh, (hI_rel p).1]
        have hcol : h.1 * (p.1 * g.1 * q.1) = q.1 := by
          calc h.1 * (p.1 * g.1 * q.1) = (h.1 * e) * (p.1 * g.1 * q.1) := by
                conv_lhs => rw [← hh_corner.2]
            _ = (h.1 * (e * p.1)) * g.1 * q.1 := by simp only [mul_assoc]
            _ = (h.1 * g.1) * q.1 := by rw [(hI_rel p).2, hh_corner.2]
            _ = q.1 := by rw [hhg, (hΛ_rel q).1]
        exact ReesMatrix.ext (Subtype.ext hrow) hg' (Subtype.ext hcol)
      right_inv := fun x ↦ by
        dsimp only [invMap]
        let g : G := ⟨e * x * e, hex_mem x⟩
        let h : G := g⁻¹
        have hhg : h.1 * g.1 = e := congrArg Subtype.val (inv_mul_cancel g)
        have hh_corner : e * h.1 = h.1 ∧ h.1 * e = h.1 := (Set.ext_iff.mp hCorner h.1).mpr h.2
        have hg_val : g.1 = e * x * e := rfl
        calc (x * h.1) * (e * x * e) * (h.1 * x) = x * ((h.1 * g.1) * h.1) * x := by
              rw [← hg_val]; simp only [mul_assoc]
          _ = x * h.1 * x := by rw [hhg, hh_corner.1]
          _ = x := hxhx x
      map_mul' := fun m₁ m₂ ↦ by
        change (m₁.row.1 * (m₁.val.1 * (m₁.col.1 * m₂.row.1) * m₂.val.1) * m₂.col.1) =
          (m₁.row.1 * m₁.val.1 * m₁.col.1) * (m₂.row.1 * m₂.val.1 * m₂.col.1)
        simp only [mul_assoc] }
  exact ⟨G, I, Λ, inferInstance, hI_ne, hΛ_ne, P, hP_norm, ⟨iso.symm⟩⟩

end ReesTheorem

namespace ReesMatrix

/-! ### 3. Matrix Equivalence Relations, Quotient Matrices, and Finite Rank -/

section MatrixRank

/-- Column equivalence on `P : Λ → I → G`: `i` and `k` are equivalent if column `i` is a right
group multiple of column `k`. -/
@[expose] def colEquiv {G I Λ : Type*} [Group G] (P : Λ → I → G) (i k : I) : Prop :=
  ∃ g : G, ∀ j : Λ, P j i = P j k * g

/-- Definitional unfolding of `Semigroup.ReesMatrix.colEquiv`. -/
lemma colEquiv_def {G I Λ : Type*} [Group G] (P : Λ → I → G) (i k : I) :
    colEquiv P i k = ∃ g : G, ∀ j : Λ, P j i = P j k * g := by rfl

/-- Simp characterization of `Semigroup.ReesMatrix.colEquiv`. -/
@[simp, grind =] theorem colEquiv_iff {G I Λ : Type*} [Group G] {P : Λ → I → G} {i k : I} :
    colEquiv P i k ↔ ∃ g : G, ∀ j : Λ, P j i = P j k * g := by rfl

/-- `colEquiv P` is an equivalence relation on `I`. -/
theorem colEquiv_equivalence {G I Λ : Type*} [Group G] (P : Λ → I → G) :
    Equivalence (colEquiv P) where
  refl i := ⟨1, fun j ↦ (mul_one (P j i)).symm⟩
  symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, fun j ↦ by rw [hg j, mul_inv_cancel_right]⟩
  trans := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₂ * g₁, fun j ↦ by rw [h₁ j, h₂ j, mul_assoc]⟩

/-- Setoid on `I` induced by `colEquiv P`. -/
@[expose] def colSetoid {G I Λ : Type*} [Group G] (P : Λ → I → G) : Setoid I :=
  ⟨colEquiv P, colEquiv_equivalence P⟩

/-- Definitional unfolding of `Semigroup.ReesMatrix.colSetoid`. -/
lemma colSetoid_def {G I Λ : Type*} [Group G] (P : Λ → I → G) :
    colSetoid P = ⟨colEquiv P, colEquiv_equivalence P⟩ := by rfl

/-- Simp characterization of `Semigroup.ReesMatrix.colSetoid`. -/
@[simp] theorem colSetoid_iff {G I Λ : Type*} [Group G] {P : Λ → I → G} {i k : I} :
    (colSetoid P).r i k ↔ colEquiv P i k := by rfl

/-- Row equivalence on `P : Λ → I → G`: `j` and `l` are equivalent if row `j` is a left group
multiple of row `l`. -/
@[expose] def rowEquiv {G I Λ : Type*} [Group G] (P : Λ → I → G) (j l : Λ) : Prop :=
  ∃ g : G, ∀ i : I, P j i = g * P l i

/-- Definitional unfolding of `Semigroup.ReesMatrix.rowEquiv`. -/
lemma rowEquiv_def {G I Λ : Type*} [Group G] (P : Λ → I → G) (j l : Λ) :
    rowEquiv P j l = ∃ g : G, ∀ i : I, P j i = g * P l i := by rfl

/-- Simp characterization of `Semigroup.ReesMatrix.rowEquiv`. -/
@[simp, grind =] theorem rowEquiv_iff {G I Λ : Type*} [Group G] {P : Λ → I → G} {j l : Λ} :
    rowEquiv P j l ↔ ∃ g : G, ∀ i : I, P j i = g * P l i := by rfl

/-- `rowEquiv P` is an equivalence relation on `Λ`. -/
theorem rowEquiv_equivalence {G I Λ : Type*} [Group G] (P : Λ → I → G) :
    Equivalence (rowEquiv P) where
  refl j := ⟨1, fun i ↦ (one_mul (P j i)).symm⟩
  symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, fun i ↦ by rw [hg i, inv_mul_cancel_left]⟩
  trans := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₁ * g₂, fun i ↦ by rw [h₁ i, h₂ i, mul_assoc]⟩

/-- Setoid on `Λ` induced by `rowEquiv P`. -/
@[expose] def rowSetoid {G I Λ : Type*} [Group G] (P : Λ → I → G) : Setoid Λ :=
  ⟨rowEquiv P, rowEquiv_equivalence P⟩

/-- Definitional unfolding of `Semigroup.ReesMatrix.rowSetoid`. -/
lemma rowSetoid_def {G I Λ : Type*} [Group G] (P : Λ → I → G) :
    rowSetoid P = ⟨rowEquiv P, rowEquiv_equivalence P⟩ := by rfl

/-- Simp characterization of `Semigroup.ReesMatrix.rowSetoid`. -/
@[simp] theorem rowSetoid_iff {G I Λ : Type*} [Group G] {P : Λ → I → G} {j l : Λ} :
    (rowSetoid P).r j l ↔ rowEquiv P j l := by rfl

/-- When `P` is normalised at `(i₀, j₀)`, column equivalence reduces to equality of columns. -/
theorem colEquiv_quotient_eq_of_isNormalisedAt {G I Λ : Type*} [Group G] {P : Λ → I → G}
    {i₀ : I} {j₀ : Λ} (hP : IsNormalisedAt P i₀ j₀) {i k : I} :
    colEquiv P i k ↔ ∀ j : Λ, P j i = P j k := by
  refine ⟨fun ⟨g, hg⟩ j ↦ ?_, fun h ↦ ⟨1, fun j ↦ by rw [h j, mul_one]⟩⟩
  have hg1 : 1 = g := by simpa only [hP.2 i, hP.2 k, one_mul] using hg j₀
  rw [hg j, ← hg1, mul_one]

/-- When `P` is normalised at `(i₀, j₀)`, row equivalence reduces to equality of rows. -/
theorem rowEquiv_quotient_eq_of_isNormalisedAt {G I Λ : Type*} [Group G] {P : Λ → I → G}
    {i₀ : I} {j₀ : Λ} (hP : IsNormalisedAt P i₀ j₀) {j l : Λ} :
    rowEquiv P j l ↔ ∀ i : I, P j i = P l i := by
  refine ⟨fun ⟨g, hg⟩ i ↦ ?_, fun h ↦ ⟨1, fun i ↦ by rw [h i, one_mul]⟩⟩
  have hg1 : 1 = g := by simpa only [hP.1 j, hP.1 l, mul_one] using hg i₀
  rw [hg i, ← hg1, one_mul]

/-- Normalising a sandwich matrix preserves `colEquiv`. -/
theorem colEquiv_normalisedSandwich {G I Λ : Type*} [Group G] (P : Λ → I → G)
    (i₀ : I) (j₀ : Λ) {i k : I} :
    colEquiv (normalisedSandwich P i₀ j₀) i k ↔ colEquiv P i k := by
  rw [colEquiv_quotient_eq_of_isNormalisedAt (isNormalisedAt_normalisedSandwich P i₀ j₀)]
  refine ⟨fun h ↦ ⟨(P j₀ k)⁻¹ * P j₀ i, fun j ↦ ?_⟩, fun ⟨g, hg⟩ j ↦ ?_⟩
  · have hj := h j
    simp only [normalisedSandwich_apply] at hj
    calc P j i = (P j₀ i₀ * (P j i₀)⁻¹)⁻¹ *
          ((P j₀ i₀ * (P j i₀)⁻¹) * P j i * (P j₀ i)⁻¹) * P j₀ i := by group
      _ = (P j₀ i₀ * (P j i₀)⁻¹)⁻¹ *
          ((P j₀ i₀ * (P j i₀)⁻¹) * P j k * (P j₀ k)⁻¹) * P j₀ i := by rw [hj]
      _ = P j k * ((P j₀ k)⁻¹ * P j₀ i) := by group
  · simp only [normalisedSandwich_apply, hg j, hg j₀]
    group

/-- Normalising a sandwich matrix preserves `rowEquiv`. -/
theorem rowEquiv_normalisedSandwich {G I Λ : Type*} [Group G] (P : Λ → I → G)
    (i₀ : I) (j₀ : Λ) {j l : Λ} :
    rowEquiv (normalisedSandwich P i₀ j₀) j l ↔ rowEquiv P j l := by
  rw [rowEquiv_quotient_eq_of_isNormalisedAt (isNormalisedAt_normalisedSandwich P i₀ j₀)]
  refine ⟨fun h ↦ ⟨P j i₀ * (P l i₀)⁻¹, fun i ↦ ?_⟩, fun ⟨g, hg⟩ i ↦ ?_⟩
  · have hi := h i
    simp only [normalisedSandwich_apply] at hi
    have hi' := mul_right_cancel hi
    calc P j i = P j i₀ * (P j₀ i₀)⁻¹ * (P j₀ i₀ * (P j i₀)⁻¹ * P j i) := by group
      _ = P j i₀ * (P j₀ i₀)⁻¹ * (P j₀ i₀ * (P l i₀)⁻¹ * P l i) := by rw [hi']
      _ = (P j i₀ * (P l i₀)⁻¹) * P l i := by group
  · simp only [normalisedSandwich_apply, hg i, hg i₀]
    group

/-- A sandwich matrix `P : Λ → I → G` has *finite rank* if both its column equivalence quotient
and its row equivalence quotient are finite. -/
@[expose] def HasFiniteRank {G I Λ : Type*} [Group G] (P : Λ → I → G) : Prop :=
  Finite (Quotient (colSetoid P)) ∧ Finite (Quotient (rowSetoid P))

/-- Definitional unfolding of `Semigroup.ReesMatrix.HasFiniteRank`. -/
lemma hasFiniteRank_def {G I Λ : Type*} [Group G] (P : Λ → I → G) :
    HasFiniteRank P =
      (Finite (Quotient (colSetoid P)) ∧ Finite (Quotient (rowSetoid P))) := by rfl

/-- Simp characterization of `Semigroup.ReesMatrix.HasFiniteRank`. -/
@[simp, grind =] theorem hasFiniteRank_iff {G I Λ : Type*} [Group G] {P : Λ → I → G} :
    HasFiniteRank P ↔
      Finite (Quotient (colSetoid P)) ∧ Finite (Quotient (rowSetoid P)) := by rfl

/-- `HasFiniteRank` is invariant under sandwich-matrix normalisation. -/
theorem hasFiniteRank_normalisedSandwich {G I Λ : Type*} [Group G] (P : Λ → I → G)
    (i₀ : I) (j₀ : Λ) :
    HasFiniteRank (normalisedSandwich P i₀ j₀) ↔ HasFiniteRank P := by
  have hcol : colSetoid (normalisedSandwich P i₀ j₀) = colSetoid P :=
    Setoid.ext fun _ _ ↦ colEquiv_normalisedSandwich P i₀ j₀
  have hrow : rowSetoid (normalisedSandwich P i₀ j₀) = rowSetoid P :=
    Setoid.ext fun _ _ ↦ rowEquiv_normalisedSandwich P i₀ j₀
  rw [hasFiniteRank_iff, hasFiniteRank_iff, hcol, hrow]

/-- The quotient sandwich matrix `P / N : Λ → I → G ⧸ N` induced by a normal subgroup `N ≤ G`. -/
@[expose] def quotientMatrix {G I Λ : Type*} [Group G] (P : Λ → I → G)
    (N : Subgroup G) [N.Normal] : Λ → I → G ⧸ N :=
  fun j i ↦ QuotientGroup.mk' N (P j i)

/-- Definitional unfolding of `Semigroup.ReesMatrix.quotientMatrix`. -/
lemma quotientMatrix_def {G I Λ : Type*} [Group G] (P : Λ → I → G)
    (N : Subgroup G) [N.Normal] :
    quotientMatrix P N = fun j i ↦ QuotientGroup.mk' N (P j i) := by rfl

/-- Pointwise evaluation of `Semigroup.ReesMatrix.quotientMatrix`. -/
@[simp, grind =] theorem quotientMatrix_apply {G I Λ : Type*} [Group G] (P : Λ → I → G)
    (N : Subgroup G) [N.Normal] (j : Λ) (i : I) :
    quotientMatrix P N j i = QuotientGroup.mk' N (P j i) := by rfl

/-- Quotienting preserves normalisation at `(i₀, j₀)`. -/
theorem isNormalisedAt_quotientMatrix {G I Λ : Type*} [Group G] {P : Λ → I → G}
    {i₀ : I} {j₀ : Λ} (hP : IsNormalisedAt P i₀ j₀) (N : Subgroup G) [N.Normal] :
    IsNormalisedAt (quotientMatrix P N) i₀ j₀ :=
  ⟨fun j ↦ by simp only [quotientMatrix_apply, hP.1 j, map_one],
   fun i ↦ by simp only [quotientMatrix_apply, hP.2 i, map_one]⟩

/-- Quotienting commutes with sandwich-matrix normalisation. -/
theorem quotientMatrix_normalisedSandwich {G I Λ : Type*} [Group G] (P : Λ → I → G)
    (i₀ : I) (j₀ : Λ) (N : Subgroup G) [N.Normal] :
    quotientMatrix (normalisedSandwich P i₀ j₀) N =
      normalisedSandwich (quotientMatrix P N) i₀ j₀ := by
  ext j i
  simp only [quotientMatrix_apply, normalisedSandwich_apply, map_mul, map_inv]

/-- Finite rank of `quotientMatrix P N` is invariant under sandwich-matrix normalisation. -/
theorem hasFiniteRank_quotientMatrix_normalisedSandwich {G I Λ : Type*} [Group G]
    (P : Λ → I → G) (i₀ : I) (j₀ : Λ) (N : Subgroup G) [N.Normal] :
    HasFiniteRank (quotientMatrix (normalisedSandwich P i₀ j₀) N) ↔
      HasFiniteRank (quotientMatrix P N) := by
  rw [quotientMatrix_normalisedSandwich, hasFiniteRank_normalisedSandwich]

/-- **Golubov's finite-rank lemma**: over a finite group `G`, if either `I` or `Λ` is finite,
then every sandwich matrix `P : Λ → I → G` has finite rank. -/
theorem hasFiniteRank_of_finite_of_finite_or {G I Λ : Type*} [Group G] [Finite G]
    (P : Λ → I → G) (hfin : Finite I ∨ Finite Λ) : HasFiniteRank P := by
  rcases hfin with hI | hΛ
  · have hcol : Finite (Quotient (colSetoid P)) :=
      Finite.of_surjective _ Quotient.mk_surjective
    refine ⟨hcol, ?_⟩
    cases isEmpty_or_nonempty I with
    | inl hIemp =>
      have hsub : Subsingleton (Quotient (rowSetoid P)) :=
        ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun j l ↦
          Quotient.sound ⟨1, fun i ↦ IsEmpty.elim hIemp i⟩⟩
      exact @Finite.of_subsingleton _ hsub
    | inr hIne =>
      obtain ⟨i₀⟩ := hIne
      let sig : Λ → (I → G) := fun j i ↦ (P j i₀)⁻¹ * P j i
      have hsig : ∀ {j l : Λ}, sig j = sig l → rowEquiv P j l := fun {j l} hjl ↦
        ⟨P j i₀ * (P l i₀)⁻¹, fun i ↦ by
          have hi := congrFun hjl i
          dsimp only [sig] at hi
          calc P j i = P j i₀ * ((P j i₀)⁻¹ * P j i) := by group
            _ = P j i₀ * ((P l i₀)⁻¹ * P l i) := by rw [hi]
            _ = (P j i₀ * (P l i₀)⁻¹) * P l i := by group⟩
      have hker : Finite (Quotient (Setoid.ker sig)) :=
        Finite.of_injective (Quotient.lift sig fun _ _ h ↦ h) fun q₁ q₂ hq ↦
          Quotient.inductionOn₂ q₁ q₂ (fun _ _ h ↦ Quotient.sound h) hq
      exact Finite.of_surjective
        (Quotient.lift (Quotient.mk (rowSetoid P)) fun _ _ h ↦ Quotient.sound (hsig h))
        fun q ↦ Quotient.inductionOn q fun j ↦ ⟨Quotient.mk (Setoid.ker sig) j, rfl⟩
  · have hrow : Finite (Quotient (rowSetoid P)) :=
      Finite.of_surjective _ Quotient.mk_surjective
    refine ⟨?_, hrow⟩
    cases isEmpty_or_nonempty Λ with
    | inl hΛemp =>
      have hsub : Subsingleton (Quotient (colSetoid P)) :=
        ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun i k ↦
          Quotient.sound ⟨1, fun j ↦ IsEmpty.elim hΛemp j⟩⟩
      exact @Finite.of_subsingleton _ hsub
    | inr hΛne =>
      obtain ⟨j₀⟩ := hΛne
      let sig : I → (Λ → G) := fun i j ↦ P j i * (P j₀ i)⁻¹
      have hsig : ∀ {i k : I}, sig i = sig k → colEquiv P i k := fun {i k} hik ↦
        ⟨(P j₀ k)⁻¹ * P j₀ i, fun j ↦ by
          have hj := congrFun hik j
          dsimp only [sig] at hj
          calc P j i = (P j i * (P j₀ i)⁻¹) * P j₀ i := by group
            _ = (P j k * (P j₀ k)⁻¹) * P j₀ i := by rw [hj]
            _ = P j k * ((P j₀ k)⁻¹ * P j₀ i) := by group⟩
      have hker : Finite (Quotient (Setoid.ker sig)) :=
        Finite.of_injective (Quotient.lift sig fun _ _ h ↦ h) fun q₁ q₂ hq ↦
          Quotient.inductionOn₂ q₁ q₂ (fun _ _ h ↦ Quotient.sound h) hq
      exact Finite.of_surjective
        (Quotient.lift (Quotient.mk (colSetoid P)) fun _ _ h ↦ Quotient.sound (hsig h))
        fun q ↦ Quotient.inductionOn q fun i ↦ ⟨Quotient.mk (Setoid.ker sig) i, rfl⟩

end MatrixRank

/-! ### 4. Golubov's Residual Finiteness Criterion -/

section ResidualFiniteness

private lemma isResiduallyFinite_of_isNormalisedAt_mp {G I Λ : Type*} [Group G]
    (P : Λ → I → G) {i₀ : I} {j₀ : Λ} (hNorm : IsNormalisedAt P i₀ j₀)
    (hRF : Semigroup.IsResiduallyFinite (ReesMatrix G I Λ P)) :
    ∀ g : G, g ≠ 1 →
      ∃ N : FiniteIndexNormalSubgroup G,
        g ∉ N ∧ HasFiniteRank (quotientMatrix P N.toSubgroup) := by
  intro g hg
  -- Step 1: Separate `(i₀, g, j₀)` from `(i₀, 1, j₀)` via a finite-index congruence `c`.
  have hne : (⟨i₀, g, j₀⟩ : ReesMatrix G I Λ P) ≠ ⟨i₀, 1, j₀⟩ :=
    fun h ↦ hg (congrArg val h)
  obtain ⟨c, hcFin, hcSep⟩ := isSeparableFrom_iff_exists_con.mp (hRF _ _ hne)
  have hnot : ¬ c ⟨i₀, g, j₀⟩ ⟨i₀, 1, j₀⟩ :=
    fun h ↦ hcSep ⟨i₀, 1, j₀⟩ rfl ((Con.eq c).mpr h)
  have hmul_id : ∀ x y : G,
      (⟨i₀, x, j₀⟩ : ReesMatrix G I Λ P) * ⟨i₀, y, j₀⟩ = ⟨i₀, x * y, j₀⟩ := fun x y ↦
    ReesMatrix.ext rfl (by simp only [mul_val, hNorm.1 j₀, mul_one]) rfl
  -- Step 2: Extract the finite-index normal subgroup `H = {x | c (i₀, x, j₀) (i₀, 1, j₀)}`.
  let H : Subgroup G :=
    { carrier := {x : G | c ⟨i₀, x, j₀⟩ ⟨i₀, 1, j₀⟩}
      one_mem' := c.refl ⟨i₀, 1, j₀⟩
      mul_mem' := fun {x y} hx hy ↦ by
        change c ⟨i₀, x * y, j₀⟩ ⟨i₀, 1, j₀⟩
        rw [← hmul_id x y, ← one_mul (1 : G), ← hmul_id 1 1]
        exact c.mul hx hy
      inv_mem' := fun {x} hx ↦ by
        change c ⟨i₀, x⁻¹, j₀⟩ ⟨i₀, 1, j₀⟩
        have hmul := c.mul (c.refl ⟨i₀, x⁻¹, j₀⟩) hx
        rw [hmul_id x⁻¹ x, hmul_id x⁻¹ 1, inv_mul_cancel, mul_one] at hmul
        exact c.symm hmul }
  have hNormH : H.Normal :=
    { conj_mem := fun x hx y ↦ by
        change c ⟨i₀, y * x * y⁻¹, j₀⟩ ⟨i₀, 1, j₀⟩
        have h1 := c.mul (c.mul (c.refl ⟨i₀, y, j₀⟩) hx) (c.refl ⟨i₀, y⁻¹, j₀⟩)
        rwa [hmul_id y x, hmul_id (y * x) y⁻¹, hmul_id y 1, hmul_id (y * 1) y⁻¹,
          mul_one, mul_inv_cancel] at h1 }
  have hc_iff_mem : ∀ x y : G, c ⟨i₀, x, j₀⟩ ⟨i₀, y, j₀⟩ ↔ x⁻¹ * y ∈ H := by
    intro x y
    constructor
    · intro hxy
      have h1 := c.mul (c.refl ⟨i₀, x⁻¹, j₀⟩) hxy
      rw [hmul_id x⁻¹ x, hmul_id x⁻¹ y, inv_mul_cancel] at h1
      exact c.symm h1
    · intro hmem
      have h1 := c.mul (c.refl ⟨i₀, x, j₀⟩) hmem
      rw [hmul_id x (x⁻¹ * y), hmul_id x 1, mul_inv_cancel_left, mul_one] at h1
      exact c.symm h1
  have hFinQuot : Finite (G ⧸ H) := by
    let φ : G ⧸ H → c.Quotient := Quotient.lift (fun x ↦ c.toQuotient ⟨i₀, x, j₀⟩)
      fun x y hxy ↦ (Con.eq c).mpr ((hc_iff_mem x y).mpr (QuotientGroup.leftRel_apply.mp hxy))
    refine Finite.of_injective φ fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂
      (fun x y hxy ↦ Quotient.sound <| QuotientGroup.leftRel_apply.mpr <|
        (hc_iff_mem x y).mp ((Con.eq c).mp hxy)) hq
  have hFinIdx : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let N : FiniteIndexNormalSubgroup G := FiniteIndexNormalSubgroup.ofSubgroup H
  -- Step 3: Bound column and row quotients of `quotientMatrix P N` by `c.Quotient`.
  have hmul_entry : ∀ (j : Λ) (i : I),
      (⟨i₀, 1, j⟩ : ReesMatrix G I Λ P) * ⟨i, 1, j₀⟩ = ⟨i₀, P j i, j₀⟩ := fun j i ↦
    ReesMatrix.ext rfl (by simp only [mul_val, one_mul, mul_one]) rfl
  have hCol : Finite (Quotient (colSetoid (quotientMatrix P N.toSubgroup))) := by
    let ψ : I → c.Quotient := fun i ↦ c.toQuotient ⟨i, 1, j₀⟩
    have hψ : ∀ {i k : I}, ψ i = ψ k → colEquiv (quotientMatrix P N.toSubgroup) i k := by
      intro i k hik
      refine ⟨1, fun j ↦ ?_⟩
      rw [mul_one, quotientMatrix_apply, quotientMatrix_apply]
      have hcmul := c.mul (c.refl ⟨i₀, 1, j⟩) ((Con.eq c).mp hik)
      rw [hmul_entry j i, hmul_entry j k] at hcmul
      exact QuotientGroup.eq.mpr ((hc_iff_mem (P j i) (P j k)).mp hcmul)
    have hRangeFin : Finite (Set.range ψ) := inferInstance
    exact Finite.of_surjective
      (fun q : Set.range ψ ↦ Quotient.mk (colSetoid (quotientMatrix P N.toSubgroup)) q.2.choose)
      fun q ↦ Quotient.inductionOn q fun i ↦
        ⟨⟨ψ i, i, rfl⟩, Quotient.sound (hψ (Set.mem_range.mp ⟨i, rfl⟩).choose_spec)⟩
  have hRow : Finite (Quotient (rowSetoid (quotientMatrix P N.toSubgroup))) := by
    let ψ : Λ → c.Quotient := fun j ↦ c.toQuotient ⟨i₀, 1, j⟩
    have hψ : ∀ {j l : Λ}, ψ j = ψ l → rowEquiv (quotientMatrix P N.toSubgroup) j l := by
      intro j l hjl
      refine ⟨1, fun i ↦ ?_⟩
      rw [one_mul, quotientMatrix_apply, quotientMatrix_apply]
      have hcmul := c.mul ((Con.eq c).mp hjl) (c.refl ⟨i, 1, j₀⟩)
      rw [hmul_entry j i, hmul_entry l i] at hcmul
      exact QuotientGroup.eq.mpr ((hc_iff_mem (P j i) (P l i)).mp hcmul)
    have hRangeFin : Finite (Set.range ψ) := inferInstance
    exact Finite.of_surjective
      (fun q : Set.range ψ ↦ Quotient.mk (rowSetoid (quotientMatrix P N.toSubgroup)) q.2.choose)
      fun q ↦ Quotient.inductionOn q fun j ↦
        ⟨⟨ψ j, j, rfl⟩, Quotient.sound (hψ (Set.mem_range.mp ⟨j, rfl⟩).choose_spec)⟩
  exact ⟨N, hnot, hCol, hRow⟩

private lemma isResiduallyFinite_of_isNormalisedAt_mpr {G I Λ : Type*} [Group G]
    (P : Λ → I → G) {i₀ : I} {j₀ : Λ} (hNorm : IsNormalisedAt P i₀ j₀)
    (hHyp : ∀ g : G, g ≠ 1 →
      ∃ N : FiniteIndexNormalSubgroup G,
        g ∉ N ∧ HasFiniteRank (quotientMatrix P N.toSubgroup)) :
    Semigroup.IsResiduallyFinite (ReesMatrix G I Λ P) := by
  intro x y hne
  by_cases hval : x.val ≠ y.val
  · -- Step 1: When group coordinates differ, project onto the finite quotient Rees matrix.
    have hdiff : x.val * y.val⁻¹ ≠ 1 := fun h ↦ hval (eq_of_mul_inv_eq_one h)
    obtain ⟨N, hgN, hRank⟩ := hHyp (x.val * y.val⁻¹) hdiff
    let Q := quotientMatrix P N.toSubgroup
    have hQNorm : IsNormalisedAt Q i₀ j₀ := isNormalisedAt_quotientMatrix hNorm N.toSubgroup
    let Qbar : Quotient (rowSetoid Q) → Quotient (colSetoid Q) → G ⧸ N.toSubgroup :=
      Quotient.lift₂ Q fun j₁ i₁ j₂ i₂ hj hi ↦ by
        have hj' := (rowEquiv_quotient_eq_of_isNormalisedAt hQNorm).mp hj
        have hi' := (colEquiv_quotient_eq_of_isNormalisedAt hQNorm).mp hi
        exact (hj' i₁).trans (hi' j₂)
    let φ : ReesMatrix G I Λ P →ₙ*
        ReesMatrix (G ⧸ N.toSubgroup) (Quotient (colSetoid Q)) (Quotient (rowSetoid Q)) Qbar :=
      { toFun := fun z ↦ ⟨⟦z.row⟧, QuotientGroup.mk' N.toSubgroup z.val, ⟦z.col⟧⟩
        map_mul' := fun z w ↦ ReesMatrix.ext rfl (by
          change QuotientGroup.mk' N.toSubgroup (z.val * P z.col w.row * w.val) =
            QuotientGroup.mk' N.toSubgroup z.val * Qbar ⟦z.col⟧ ⟦w.row⟧ *
              QuotientGroup.mk' N.toSubgroup w.val
          simp only [map_mul]
          rfl) rfl }
    have hFinCol : Finite (Quotient (colSetoid Q)) := hRank.1
    have hFinRow : Finite (Quotient (rowSetoid Q)) := hRank.2
    have hFinTarget : Finite
        (ReesMatrix (G ⧸ N.toSubgroup) (Quotient (colSetoid Q))
          (Quotient (rowSetoid Q)) Qbar) :=
      inferInstance
    refine isSeparableFrom_iff_exists_hom.mpr
      ⟨ReesMatrix (G ⧸ N.toSubgroup) (Quotient (colSetoid Q)) (Quotient (rowSetoid Q)) Qbar,
        inferInstance, hFinTarget, φ, separatesHom_iff.mpr fun z hz hxz ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hz] at hxz
    have hmk : (x.val : G ⧸ N.toSubgroup) = y.val := congrArg val hxz
    have hdiv : x.val * y.val⁻¹ ∈ N.toSubgroup :=
      div_eq_mul_inv x.val y.val ▸ QuotientGroup.eq_iff_div_mem.mp hmk
    exact hgN hdiv
  · -- Step 2: When row or column coordinates differ, project onto a 2-element left/right-zero.
    push Not at hval
    by_cases hrow : x.row ≠ y.row
    · classical
      let φ : ReesMatrix G I Λ P →ₙ* LeftZeroSemigroup Bool :=
        ⟨fun z ↦ ⟨decide (z.row = x.row)⟩, fun _ _ ↦ rfl⟩
      refine ⟨LeftZeroSemigroup Bool, inferInstance, inferInstance, φ,
        separatesHom_iff.mpr fun z hz hxz ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp hz] at hxz
      have hdec := congrArg LeftZeroSemigroup.val hxz
      change decide (x.row = x.row) = decide (y.row = x.row) at hdec
      simp [hrow.symm] at hdec
    · push Not at hrow
      have hcol : x.col ≠ y.col := fun h ↦ hne (ReesMatrix.ext hrow hval h)
      classical
      let φ : ReesMatrix G I Λ P →ₙ* RightZeroSemigroup Bool :=
        ⟨fun z ↦ ⟨decide (z.col = x.col)⟩, fun _ _ ↦ rfl⟩
      refine ⟨RightZeroSemigroup Bool, inferInstance, inferInstance, φ,
        separatesHom_iff.mpr fun z hz hxz ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp hz] at hxz
      have hdec := congrArg RightZeroSemigroup.val hxz
      change decide (x.col = x.col) = decide (y.col = x.col) at hdec
      simp [hcol.symm] at hdec

private lemma isResiduallyFinite_iff_of_isNormalisedAt {G I Λ : Type*} [Group G]
    (P : Λ → I → G) {i₀ : I} {j₀ : Λ} (hNorm : IsNormalisedAt P i₀ j₀) :
    Semigroup.IsResiduallyFinite (ReesMatrix G I Λ P) ↔
      ∀ g : G, g ≠ 1 →
        ∃ N : FiniteIndexNormalSubgroup G,
          g ∉ N ∧ HasFiniteRank (quotientMatrix P N.toSubgroup) :=
  ⟨isResiduallyFinite_of_isNormalisedAt_mp P hNorm,
   isResiduallyFinite_of_isNormalisedAt_mpr P hNorm⟩

/-- **Golubov's residual finiteness theorem**: a Rees matrix semigroup `ReesMatrix G I Λ P` over
a group `G` with nonempty index sets `I` and `Λ` is residually finite if and only if every
non-identity element `g ≠ 1` in `G` is avoided by some finite-index normal subgroup `N` of `G`
whose quotient matrix `P / N` has finite rank. -/
theorem isResiduallyFinite_iff {G I Λ : Type*} [Group G] [Nonempty I] [Nonempty Λ]
    (P : Λ → I → G) :
    Semigroup.IsResiduallyFinite (ReesMatrix G I Λ P) ↔
      ∀ g : G, g ≠ 1 →
        ∃ N : FiniteIndexNormalSubgroup G,
          g ∉ N ∧ HasFiniteRank (quotientMatrix P N.toSubgroup) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨j₀⟩ := ‹Nonempty Λ›
  rw [isResiduallyFinite_congr (mulEquivNormalised P i₀ j₀),
    isResiduallyFinite_iff_of_isNormalisedAt (normalisedSandwich P i₀ j₀)
      (isNormalisedAt_normalisedSandwich P i₀ j₀)]
  exact forall₂_congr fun g _ ↦ exists_congr fun N ↦
    and_congr Iff.rfl (hasFiniteRank_quotientMatrix_normalisedSandwich P i₀ j₀ N.toSubgroup)

private lemma hasFiniteRank_quotientMatrix_inf {G I Λ : Type*} [Group G] [Nonempty I] [Nonempty Λ]
    (P : Λ → I → G) (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal]
    (h₁ : HasFiniteRank (quotientMatrix P N₁)) (h₂ : HasFiniteRank (quotientMatrix P N₂)) :
    HasFiniteRank (quotientMatrix P (N₁ ⊓ N₂)) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨j₀⟩ := ‹Nonempty Λ›
  rw [← hasFiniteRank_quotientMatrix_normalisedSandwich P i₀ j₀ (N₁ ⊓ N₂)]
  rw [← hasFiniteRank_quotientMatrix_normalisedSandwich P i₀ j₀ N₁] at h₁
  rw [← hasFiniteRank_quotientMatrix_normalisedSandwich P i₀ j₀ N₂] at h₂
  let P' := normalisedSandwich P i₀ j₀
  have hNorm : IsNormalisedAt P' i₀ j₀ := isNormalisedAt_normalisedSandwich P i₀ j₀
  have hQ₁ := isNormalisedAt_quotientMatrix hNorm N₁
  have hQ₂ := isNormalisedAt_quotientMatrix hNorm N₂
  have hQ₁₂ := isNormalisedAt_quotientMatrix hNorm (N₁ ⊓ N₂)
  have hCol₁₂ : Finite (Quotient (colSetoid (quotientMatrix P' (N₁ ⊓ N₂)))) := by
    let φ : Quotient (colSetoid (quotientMatrix P' (N₁ ⊓ N₂))) →
        Quotient (colSetoid (quotientMatrix P' N₁)) ×
          Quotient (colSetoid (quotientMatrix P' N₂)) :=
      Quotient.lift (fun i ↦ (⟦i⟧, ⟦i⟧)) fun i k hik ↦ by
        have h := (colEquiv_quotient_eq_of_isNormalisedAt hQ₁₂).mp hik
        refine Prod.ext (Quotient.sound ?_) (Quotient.sound ?_)
        · refine (colEquiv_quotient_eq_of_isNormalisedAt hQ₁).mpr fun j ↦ ?_
          have hj := QuotientGroup.eq.mp (h j)
          exact QuotientGroup.eq.mpr hj.1
        · refine (colEquiv_quotient_eq_of_isNormalisedAt hQ₂).mpr fun j ↦ ?_
          have hj := QuotientGroup.eq.mp (h j)
          exact QuotientGroup.eq.mpr hj.2
    have : Finite (Quotient (colSetoid (quotientMatrix P' N₁))) := h₁.1
    have : Finite (Quotient (colSetoid (quotientMatrix P' N₂))) := h₂.1
    refine Finite.of_injective φ fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂
      (fun i k hik ↦ Quotient.sound <| (colEquiv_quotient_eq_of_isNormalisedAt hQ₁₂).mpr fun j ↦ ?_)
      hq
    have h1 := (colEquiv_quotient_eq_of_isNormalisedAt hQ₁).mp
      (Quotient.exact (congrArg Prod.fst hik)) j
    have h2 := (colEquiv_quotient_eq_of_isNormalisedAt hQ₂).mp
      (Quotient.exact (congrArg Prod.snd hik)) j
    exact QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp h1, QuotientGroup.eq.mp h2⟩
  have hRow₁₂ : Finite (Quotient (rowSetoid (quotientMatrix P' (N₁ ⊓ N₂)))) := by
    let φ : Quotient (rowSetoid (quotientMatrix P' (N₁ ⊓ N₂))) →
        Quotient (rowSetoid (quotientMatrix P' N₁)) ×
          Quotient (rowSetoid (quotientMatrix P' N₂)) :=
      Quotient.lift (fun j ↦ (⟦j⟧, ⟦j⟧)) fun j l hjl ↦ by
        have h := (rowEquiv_quotient_eq_of_isNormalisedAt hQ₁₂).mp hjl
        refine Prod.ext (Quotient.sound ?_) (Quotient.sound ?_)
        · refine (rowEquiv_quotient_eq_of_isNormalisedAt hQ₁).mpr fun i ↦ ?_
          have hi := QuotientGroup.eq.mp (h i)
          exact QuotientGroup.eq.mpr hi.1
        · refine (rowEquiv_quotient_eq_of_isNormalisedAt hQ₂).mpr fun i ↦ ?_
          have hi := QuotientGroup.eq.mp (h i)
          exact QuotientGroup.eq.mpr hi.2
    have : Finite (Quotient (rowSetoid (quotientMatrix P' N₁))) := h₁.2
    have : Finite (Quotient (rowSetoid (quotientMatrix P' N₂))) := h₂.2
    refine Finite.of_injective φ fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂
      (fun j l hjl ↦ Quotient.sound <| (rowEquiv_quotient_eq_of_isNormalisedAt hQ₁₂).mpr fun i ↦ ?_)
      hq
    have h1 := (rowEquiv_quotient_eq_of_isNormalisedAt hQ₁).mp
      (Quotient.exact (congrArg Prod.fst hjl)) i
    have h2 := (rowEquiv_quotient_eq_of_isNormalisedAt hQ₂).mp
      (Quotient.exact (congrArg Prod.snd hjl)) i
    exact QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp h1, QuotientGroup.eq.mp h2⟩
  exact ⟨hCol₁₂, hRow₁₂⟩

private lemma hasFiniteRank_quotientMatrix_bot_iff {G I Λ : Type*} [Group G] (P : Λ → I → G) :
    HasFiniteRank (quotientMatrix P (⊥ : Subgroup G)) ↔ HasFiniteRank P := by
  let e : G ⧸ (⊥ : Subgroup G) ≃* G := QuotientGroup.quotientBot
  have he : ∀ (j : Λ) (i : I), e (quotientMatrix P (⊥ : Subgroup G) j i) = P j i :=
    fun _ _ ↦ rfl
  have hcol : colSetoid (quotientMatrix P (⊥ : Subgroup G)) = colSetoid P :=
    Setoid.ext fun i k ↦
      ⟨fun ⟨q, hq⟩ ↦ ⟨e q, fun j ↦ by
        simpa only [he, map_mul] using congrArg e (hq j)⟩,
       fun ⟨g, hg⟩ ↦ ⟨e.symm g, fun j ↦ e.injective <| by
         simpa only [he, map_mul, MulEquiv.apply_symm_apply] using hg j⟩⟩
  have hrow : rowSetoid (quotientMatrix P (⊥ : Subgroup G)) = rowSetoid P :=
    Setoid.ext fun j l ↦
      ⟨fun ⟨q, hq⟩ ↦ ⟨e q, fun i ↦ by
        simpa only [he, map_mul] using congrArg e (hq i)⟩,
       fun ⟨g, hg⟩ ↦ ⟨e.symm g, fun i ↦ e.injective <| by
         simpa only [he, map_mul, MulEquiv.apply_symm_apply] using hg i⟩⟩
  rw [hasFiniteRank_iff, hasFiniteRank_iff, hcol, hrow]

/-- Over a finite group `G` with nonempty index sets `I` and `Λ`, `ReesMatrix G I Λ P` is
residually finite if and only if `P` has finite rank. -/
theorem isResiduallyFinite_iff_hasFiniteRank_of_finite {G I Λ : Type*} [Group G] [Finite G]
    [Nonempty I] [Nonempty Λ] (P : Λ → I → G) :
    Semigroup.IsResiduallyFinite (ReesMatrix G I Λ P) ↔ HasFiniteRank P := by
  rw [isResiduallyFinite_iff]
  refine ⟨fun hHyp ↦ ?_, fun hRank g hg ↦ ?_⟩
  · classical
    let _ := Fintype.ofFinite G
    have hInd : ∀ s : Finset G, (∀ g ∈ s, g ≠ 1) →
        ∃ (N : Subgroup G) (_ : N.Normal),
          (∀ g ∈ s, g ∉ N) ∧ HasFiniteRank (quotientMatrix P N) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        refine ⟨⊤, inferInstance, fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_⟩
        have hsubCol : Subsingleton (Quotient (colSetoid (quotientMatrix P (⊤ : Subgroup G)))) :=
          ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun i k ↦
            Quotient.sound ⟨1, fun j ↦ by
              rw [mul_one, quotientMatrix_apply, quotientMatrix_apply]
              exact QuotientGroup.eq.mpr trivial⟩⟩
        have hsubRow : Subsingleton (Quotient (rowSetoid (quotientMatrix P (⊤ : Subgroup G)))) :=
          ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun j l ↦
            Quotient.sound ⟨1, fun i ↦ by
              rw [one_mul, quotientMatrix_apply, quotientMatrix_apply]
              exact QuotientGroup.eq.mpr trivial⟩⟩
        exact ⟨@Finite.of_subsingleton _ hsubCol, @Finite.of_subsingleton _ hsubRow⟩
      | @insert a t ha ih =>
        intro hne
        obtain ⟨N₀, hN₀, htN₀, hRank₀⟩ := ih fun g hg ↦ hne g (Finset.mem_insert_of_mem hg)
        obtain ⟨Na, haNa, hRank_a⟩ := hHyp a (hne a (Finset.mem_insert_self a t))
        refine ⟨N₀ ⊓ Na.toSubgroup, inferInstance, fun g hg hmem ↦ ?_,
          hasFiniteRank_quotientMatrix_inf P N₀ Na.toSubgroup hRank₀ hRank_a⟩
        rcases Finset.mem_insert.mp hg with rfl | hgt
        · exact haNa hmem.2
        · exact htN₀ g hgt hmem.1
    obtain ⟨N, _, hNotMem, hRank⟩ :=
      hInd (Finset.univ.erase 1) fun g hg ↦ (Finset.mem_erase.mp hg).1
    have hN_bot : N = ⊥ := eq_bot_iff.mpr fun g hg ↦
      by_contra fun hg1 ↦ hNotMem g (Finset.mem_erase.mpr ⟨hg1, Finset.mem_univ g⟩) hg
    subst hN_bot
    exact (hasFiniteRank_quotientMatrix_bot_iff P).mp hRank
  · have hFinBot : (⊥ : Subgroup G).FiniteIndex := Subgroup.finiteIndex_bot_iff.mpr inferInstance
    refine ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊥, fun hg1 ↦ hg (Subgroup.mem_bot.mp hg1), ?_⟩
    exact (hasFiniteRank_quotientMatrix_bot_iff P).mpr hRank

/-- If `ReesMatrix G I Λ P` is residually finite (with nonempty index sets), then `G` is
residually finite as a group. -/
theorem group_residuallyFinite_of_isResiduallyFinite {G I Λ : Type*} [Group G]
    [Nonempty I] [Nonempty Λ] {P : Λ → I → G}
    (hRF : Semigroup.IsResiduallyFinite (ReesMatrix G I Λ P)) :
    Group.ResiduallyFinite G :=
  Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup.mpr fun g hg ↦
    let ⟨N, hgN, _⟩ := (isResiduallyFinite_iff P).mp hRF g hg
    ⟨N, hgN⟩

/-- When `I` and `Λ` are nonempty and at least one of them is finite, `ReesMatrix G I Λ P` is
residually finite if and only if `G` is residually finite as a group. -/
theorem isResiduallyFinite_iff_group_of_finite_or {G I Λ : Type*} [Group G]
    [Nonempty I] [Nonempty Λ] (P : Λ → I → G) (hfin : Finite I ∨ Finite Λ) :
    Semigroup.IsResiduallyFinite (ReesMatrix G I Λ P) ↔ Group.ResiduallyFinite G := by
  refine ⟨group_residuallyFinite_of_isResiduallyFinite, fun hG ↦ ?_⟩
  refine (isResiduallyFinite_iff P).mpr fun g hg ↦ ?_
  obtain ⟨N, hgN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g hg
  exact ⟨N, hgN, hasFiniteRank_of_finite_of_finite_or (quotientMatrix P N.toSubgroup) hfin⟩

end ResidualFiniteness

/-! ### 5. Counterexample to the Overly Strong Universal Formulation -/

section Counterexample

/-- Diagonal power-of-`3` sandwich matrix on `ℕ × ℕ` over `Multiplicative ℤ`:
`(j, i) ↦ 3 ^ i` when `j = i` and `i ≠ 0`, and `1` otherwise. -/
@[expose] def counterexampleMatrix : ℕ → ℕ → Multiplicative ℤ :=
  fun j i ↦ if j = i ∧ i ≠ 0 then Multiplicative.ofAdd ((3 : ℤ) ^ i) else 1

/-- Definitional unfolding of `Semigroup.ReesMatrix.counterexampleMatrix`. -/
lemma counterexampleMatrix_def :
    counterexampleMatrix =
      fun j i ↦ if j = i ∧ i ≠ 0 then Multiplicative.ofAdd ((3 : ℤ) ^ i) else 1 := by rfl

/-- Pointwise evaluation of `Semigroup.ReesMatrix.counterexampleMatrix`. -/
@[simp, grind =] theorem counterexampleMatrix_apply (j i : ℕ) :
    counterexampleMatrix j i =
      if j = i ∧ i ≠ 0 then Multiplicative.ofAdd ((3 : ℤ) ^ i) else 1 := by rfl

/-- `counterexampleMatrix` is normalised at `(0, 0)`. -/
theorem isNormalisedAt_counterexampleMatrix : IsNormalisedAt counterexampleMatrix 0 0 := by
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · simp [counterexampleMatrix_apply]
  · simp [counterexampleMatrix_apply, eq_comm]

private def intModFiniteIndexSubgroup (n : ℕ) [NeZero n] :
    FiniteIndexNormalSubgroup (Multiplicative ℤ) :=
  FiniteIndexNormalSubgroup.ofSubgroup ((Int.castAddHom (ZMod n)).toMultiplicative).ker

private lemma mem_intModFiniteIndexSubgroup_iff (n : ℕ) [NeZero n] (x : Multiplicative ℤ) :
    x ∈ intModFiniteIndexSubgroup n ↔ (n : ℤ) ∣ Multiplicative.toAdd x := by
  rw [intModFiniteIndexSubgroup, ← FiniteIndexNormalSubgroup.mem_toSubgroup_iff,
    FiniteIndexNormalSubgroup.toSubgroup_ofSubgroup, MonoidHom.mem_ker]
  simp only [AddMonoidHom.coe_toMultiplicative, Function.comp_apply, Int.coe_castAddHom,
    ofAdd_eq_one]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd (Multiplicative.toAdd x) n

/-- The index-`2` normal subgroup `2ℤ` inside `Multiplicative ℤ`. -/
@[expose] def evenSubgroup : FiniteIndexNormalSubgroup (Multiplicative ℤ) :=
  @FiniteIndexNormalSubgroup.ofSubgroup _ _
    ((Int.castAddHom (ZMod 2)).toMultiplicative).ker inferInstance
    (let _ : Finite (Multiplicative ℤ ⧸ ((Int.castAddHom (ZMod 2)).toMultiplicative).ker) :=
      Finite.of_injective
        (fun q ↦ Multiplicative.toAdd
          (QuotientGroup.kerLift ((Int.castAddHom (ZMod 2)).toMultiplicative) q))
        (Multiplicative.toAdd.injective.comp (QuotientGroup.kerLift_injective _))
     Subgroup.finiteIndex_of_finite_quotient)

/-- Underlying subgroup equality for `Semigroup.ReesMatrix.evenSubgroup`. -/
theorem evenSubgroup_toSubgroup :
    evenSubgroup.toSubgroup = ((Int.castAddHom (ZMod 2)).toMultiplicative).ker := by rfl

/-- Membership characterization for `Semigroup.ReesMatrix.evenSubgroup`. -/
@[simp, grind =] theorem mem_evenSubgroup_iff (x : Multiplicative ℤ) :
    x ∈ evenSubgroup ↔ (2 : ℤ) ∣ Multiplicative.toAdd x := by
  rw [← FiniteIndexNormalSubgroup.mem_toSubgroup_iff, evenSubgroup_toSubgroup, MonoidHom.mem_ker]
  simp only [AddMonoidHom.coe_toMultiplicative, Function.comp_apply, Int.coe_castAddHom,
    ofAdd_eq_one]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd (Multiplicative.toAdd x) 2

/-- The Rees matrix semigroup `ReesMatrix (Multiplicative ℤ) ℕ ℕ counterexampleMatrix` is
residually finite (separated using the subgroups `3 ^ k • ℤ`). -/
theorem isResiduallyFinite_counterexampleMatrix :
    Semigroup.IsResiduallyFinite (ReesMatrix (Multiplicative ℤ) ℕ ℕ counterexampleMatrix) := by
  rw [isResiduallyFinite_iff]
  intro g hg
  let z : ℤ := Multiplicative.toAdd g
  have hz : z ≠ 0 := fun h ↦ hg (Multiplicative.toAdd.injective h)
  let k : ℕ := z.natAbs + 1
  have hk_pos : 0 < 3 ^ k := pow_pos (by decide) k
  have : NeZero (3 ^ k) := ⟨hk_pos.ne'⟩
  have hz_lt : z.natAbs < 3 ^ k := by
    have hpow : ∀ m : ℕ, m < 3 ^ (m + 1) := fun m ↦ by
      induction m with
      | zero => decide
      | succ m ih =>
        calc m + 1 < 3 ^ (m + 1) + 1 := by omega
          _ ≤ 3 ^ (m + 1) * 3 := by have : 0 < 3 ^ (m + 1) := pow_pos (by decide) _; omega
          _ = 3 ^ (m + 2) := (pow_succ _ _).symm
    exact hpow z.natAbs
  let N := intModFiniteIndexSubgroup (3 ^ k)
  have hgN : g ∉ N := by
    rw [mem_intModFiniteIndexSubgroup_iff]
    intro hdvd
    have hdvd_nat : 3 ^ k ∣ z.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using this
    have hpos_abs : 0 < z.natAbs := Int.natAbs_pos.mpr hz
    have hle : 3 ^ k ≤ z.natAbs := Nat.le_of_dvd hpos_abs hdvd_nat
    omega
  refine ⟨N, hgN, ?_⟩
  have hModZero : ∀ m : ℕ, k ≤ m →
      QuotientGroup.mk' N.toSubgroup (Multiplicative.ofAdd ((3 : ℤ) ^ m)) = 1 := by
    intro m hm
    refine (QuotientGroup.eq_one_iff _).mpr ?_
    change Multiplicative.ofAdd ((3 : ℤ) ^ m) ∈ N
    rw [mem_intModFiniteIndexSubgroup_iff, toAdd_ofAdd]
    exact_mod_cast Nat.pow_dvd_pow 3 hm
  have hCol : Finite (Quotient (colSetoid (quotientMatrix counterexampleMatrix N.toSubgroup))) := by
    refine Finite.of_surjective (fun m : Fin k ↦ ⟦(m : ℕ)⟧) fun q ↦
      Quotient.inductionOn q fun i ↦ ?_
    by_cases hi : i < k
    · exact ⟨⟨i, hi⟩, rfl⟩
    · refine ⟨⟨0, Nat.succ_pos _⟩, Quotient.sound ⟨1, fun j ↦ ?_⟩⟩
      rw [mul_one, quotientMatrix_apply, quotientMatrix_apply,
        show counterexampleMatrix j 0 = 1 from by simp [counterexampleMatrix_apply], map_one,
        counterexampleMatrix_apply]
      split_ifs with hji
      · exact (hModZero i (le_of_not_gt hi)).symm
      · rw [map_one]
  have hRow : Finite (Quotient (rowSetoid (quotientMatrix counterexampleMatrix N.toSubgroup))) := by
    refine Finite.of_surjective (fun m : Fin k ↦ ⟦(m : ℕ)⟧) fun q ↦
      Quotient.inductionOn q fun j ↦ ?_
    by_cases hj : j < k
    · exact ⟨⟨j, hj⟩, rfl⟩
    · refine ⟨⟨0, Nat.succ_pos _⟩, Quotient.sound ⟨1, fun i ↦ ?_⟩⟩
      rw [one_mul, quotientMatrix_apply, quotientMatrix_apply,
        show counterexampleMatrix 0 i = 1 from by
          simp [counterexampleMatrix_apply, eq_comm],
        map_one, counterexampleMatrix_apply]
      split_ifs with hji
      · rw [← hji.1]
        exact (hModZero j (le_of_not_gt hj)).symm
      · rw [map_one]
  exact ⟨hCol, hRow⟩

/-- Modulo `evenSubgroup` (`2ℤ`), `counterexampleMatrix` has infinitely many distinct nonzero
columns, so `quotientMatrix counterexampleMatrix evenSubgroup` fails `HasFiniteRank`. -/
theorem not_hasFiniteRank_quotientMatrix_two_counterexampleMatrix :
    ¬ HasFiniteRank (quotientMatrix counterexampleMatrix evenSubgroup) := by
  intro hRank
  have hFin : Finite (Quotient (colSetoid (quotientMatrix counterexampleMatrix evenSubgroup))) :=
    hRank.1
  have hQNorm := isNormalisedAt_quotientMatrix isNormalisedAt_counterexampleMatrix
    evenSubgroup.toSubgroup
  have hInj : Function.Injective (fun n : ℕ ↦
      (⟦n + 1⟧ : Quotient (colSetoid (quotientMatrix counterexampleMatrix evenSubgroup)))) := by
    intro a b hab
    by_contra hne
    have hEq := (colEquiv_quotient_eq_of_isNormalisedAt hQNorm).mp (Quotient.exact hab) (a + 1)
    simp only [quotientMatrix_apply, counterexampleMatrix_apply] at hEq
    split_ifs at hEq with h₁ h₂
    · exact hne (Nat.succ.inj h₂.1)
    · rw [map_one] at hEq
      have hmem : Multiplicative.ofAdd ((3 : ℤ) ^ (a + 1)) ∈ evenSubgroup :=
        (QuotientGroup.eq_one_iff _).mp hEq
      rw [mem_evenSubgroup_iff, toAdd_ofAdd] at hmem
      have hmod : (((3 : ℤ) ^ (a + 1) : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hmem
      rw [Int.cast_pow, show ((3 : ℤ) : ZMod 2) = 1 from by decide, one_pow] at hmod
      exact one_ne_zero hmod
    · exact absurd ⟨trivial, Nat.succ_ne_zero a⟩ h₁
    · exact absurd ⟨trivial, Nat.succ_ne_zero a⟩ h₁
  exact (Infinite.of_injective _ hInj).false

end Counterexample

end ReesMatrix

end Semigroup
