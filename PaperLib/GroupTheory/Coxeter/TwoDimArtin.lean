module

/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/

public import PaperLib.Geometry.Group.CayleyAction
public import PaperLib.GroupTheory.Coxeter.DihedralArtin
public import PaperLib.Meta.Megatheorem

import PaperLib.Geometry.Group.AcylindricalTrichotomy

/-!
# Acylindrical Hyperbolicity of Two-Dimensional Artin–Tits Groups

This module records Vaskou's Theorem A
(`CoxeterMatrix.vaskou_isAcylindricallyHyperbolic_twoDim_artinGroup`) on acylindrical hyperbolicity
of irreducible two-dimensional Artin–Tits groups on at least three generators as a canonical
`megatheorem`, together with its `@[megatheorem_corollary]` bridges, under standard Lean axioms free
Artin-group base cases, and hypothesis-sharpness counterexamples (under standard Lean axioms) for
all three
hypotheses
(`IsTwoDimensional`, `IsArtinIrreducible`, and `3 ≤ n`):

1. **statement (under standard Lean axioms) predicate, reindexing transfer, base case, and sharpness
   witnesses**
   (unmarked, zero `.megatheoremAx` dependencies):
   - `CoxeterMatrix.TwoDimIrreducibleArtinAcylindricalProperty` and polymorphic finite-index
     transfer `CoxeterMatrix.TwoDimIrreducibleArtinAcylindricalProperty.of_finite`.
   - **base case (under standard Lean axioms) (`CoxeterMatrix.freeMatrix`)**: the `∞`-labeled
     (off-diagonal `0`)
     Coxeter matrix `CoxeterMatrix.freeMatrix n` is two-dimensional and Artin-irreducible for every
     `n`, its Artin group `TauCeti.ArtinGroup (CoxeterMatrix.freeMatrix n)` is isomorphic to
     `FreeGroup (Fin n)`, and therefore `TauCeti.ArtinGroup (CoxeterMatrix.freeMatrix n)` is
     unconditionally acylindrically hyperbolic for every `n ≥ 2` (in particular `n = 3`).
   - **Hypothesis-sharpness counterexamples**:
     * Type `A₃` (`CoxeterMatrix.A 3`) is an Artin-irreducible Coxeter matrix on `Fin 3` (`3 ≤ 3`)
       that fails `IsTwoDimensional` (`CoxeterMatrix.isArtinIrreducible_A_three`,
       `CoxeterMatrix.not_isTwoDimensional_A_three`), and its Artin group
       `TauCeti.ArtinGroup (CoxeterMatrix.A 3) = TauCeti.BraidGroup 4` contains the infinite-order
       central full twist `(σ₀ σ₁ σ₀ σ₂ σ₁ σ₀)²` and is therefore not acylindrically hyperbolic
       (`TauCeti.ArtinGroup.not_isAcylindricallyHyperbolic_braidFour`).
     * Both the commuting triple `(2, 2, 2)` (`CoxeterMatrix.commutingThree`) and the `(2, 2, 0)`
       join matrix `CoxeterMatrix.reducibleTwoDimThree` fail `IsArtinIrreducible`; moreover
       `CoxeterMatrix.reducibleTwoDimThree` is two-dimensional on `Fin 3` (`3 ≤ 3`) yet its Artin
       group contains a central generator of infinite order and is therefore not acylindrically
       hyperbolic (`CoxeterMatrix.reducibleTwoDimThree_isTwoDimensional`,
       `CoxeterMatrix.reducibleTwoDimThree_not_isArtinIrreducible`,
       `TauCeti.ArtinGroup.not_isAcylindricallyHyperbolic_reducibleTwoDimThree`).
     * Type `A₂` (`CoxeterMatrix.A 2`) on `Fin 2` (`n = 2 < 3`) is both two-dimensional and
       Artin-irreducible (`CoxeterMatrix.isTwoDimensional_A_two`,
       `CoxeterMatrix.isArtinIrreducible_A_two`), yet its Artin group
       `TauCeti.ArtinGroup (CoxeterMatrix.A 2) = TauCeti.BraidGroup 3` contains the infinite-order
       central full twist `(σ₀ σ₁ σ₀)²` and is not acylindrically hyperbolic
       (`TauCeti.ArtinGroup.not_isAcylindricallyHyperbolic_braidThree`), proving sharpness of
       `3 ≤ n`.
2. **Canonical proved `megatheorem`**:
   - `CoxeterMatrix.vaskou_isAcylindricallyHyperbolic_twoDim_artinGroup` (Vaskou 2022, Thm. A):
     every Artin–Tits group `TauCeti.ArtinGroup M` of a two-dimensional, Artin-irreducible Coxeter
     matrix `M` on `Fin n` with `3 ≤ n` is acylindrically hyperbolic.
3. **`@[megatheorem_corollary]` consequences**:
   - `CoxeterMatrix.twoDimIrreducibleArtinAcylindricalProperty`: proof of
     `CoxeterMatrix.TwoDimIrreducibleArtinAcylindricalProperty` from
     `CoxeterMatrix.vaskou_isAcylindricallyHyperbolic_twoDim_artinGroup`.
   - `TauCeti.ArtinGroup.isAcylindricallyHyperbolic_of_isTwoDimensional_of_isArtinIrreducible`:
     acylindrical hyperbolicity of `TauCeti.ArtinGroup M` for any finite index type `B` with
     `3 ≤ Nat.card B` and any two-dimensional, Artin-irreducible `M : CoxeterMatrix B`.
   - `TauCeti.ArtinGroup.isAcylindricallyHyperbolic_triangleThreeThreeThree`: acylindrical
     hyperbolicity of the Euclidean `(3, 3, 3)` Artin–Tits group.

## Main declarations

* `CoxeterMatrix.TwoDimIrreducibleArtinAcylindricalProperty`,
  `CoxeterMatrix.twoDimIrreducibleArtinAcylindricalProperty_def`,
  `CoxeterMatrix.twoDimIrreducibleArtinAcylindricalProperty_iff`,
  `CoxeterMatrix.TwoDimIrreducibleArtinAcylindricalProperty.of_finite`
* `CoxeterMatrix.freeMatrix`, `CoxeterMatrix.freeMatrix_def`, `CoxeterMatrix.freeMatrix_apply`,
  `CoxeterMatrix.freeMatrix_isTwoDimensional`, `CoxeterMatrix.freeMatrix_isArtinIrreducible`,
  `TauCeti.ArtinGroup.freeMatrixEquiv`,
  `TauCeti.ArtinGroup.isAcylindricallyHyperbolic_freeMatrix`,
  `TauCeti.ArtinGroup.isAcylindricallyHyperbolic_freeMatrix_three`
* `CoxeterMatrix.isArtinIrreducible_A_three`,
  `CoxeterMatrix.isTwoDimensional_A_two`, `CoxeterMatrix.isArtinIrreducible_A_two`,
  `CoxeterMatrix.reducibleTwoDimThree`, `CoxeterMatrix.reducibleTwoDimThree_def`,
  `CoxeterMatrix.reducibleTwoDimThree_apply`,
  `CoxeterMatrix.reducibleTwoDimThree_isTwoDimensional`,
  `CoxeterMatrix.reducibleTwoDimThree_isArtinReducible`,
  `CoxeterMatrix.reducibleTwoDimThree_not_isArtinIrreducible`,
  `TauCeti.ArtinGroup.isMulCommutative_commutingThree`,
  `TauCeti.ArtinGroup.not_isAcylindricallyHyperbolic_commutingThree`,
  `TauCeti.ArtinGroup.not_isAcylindricallyHyperbolic_reducibleTwoDimThree`,
  `TauCeti.ArtinGroup.not_isAcylindricallyHyperbolic_braidThree`,
  `TauCeti.ArtinGroup.not_isAcylindricallyHyperbolic_braidFour`
* `CoxeterMatrix.vaskou_isAcylindricallyHyperbolic_twoDim_artinGroup`: canonical `megatheorem`
* `CoxeterMatrix.twoDimIrreducibleArtinAcylindricalProperty`,
  `TauCeti.ArtinGroup.isAcylindricallyHyperbolic_of_isTwoDimensional_of_isArtinIrreducible`,
  `TauCeti.ArtinGroup.isAcylindricallyHyperbolic_triangleThreeThreeThree`:
  `@[megatheorem_corollary]` bridges
-/

public section

namespace CoxeterMatrix

/-! ### 1. Vaskou's Acylindrical-Hyperbolicity Property for 2D Artin Groups -/

/-- **Two-Dimensional Irreducible Artin Acylindrical-Hyperbolicity Property**: every Artin–Tits
group `TauCeti.ArtinGroup M` of a two-dimensional, Artin-irreducible Coxeter matrix `M` on `Fin n`
with `3 ≤ n` is acylindrically hyperbolic. -/
@[expose] def TwoDimIrreducibleArtinAcylindricalProperty : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ M : CoxeterMatrix (Fin n),
    M.IsTwoDimensional → M.IsArtinIrreducible →
      Group.IsAcylindricallyHyperbolic (TauCeti.ArtinGroup M)

/-- Definitional unfolding of `CoxeterMatrix.TwoDimIrreducibleArtinAcylindricalProperty`. -/
theorem twoDimIrreducibleArtinAcylindricalProperty_def :
    TwoDimIrreducibleArtinAcylindricalProperty =
      (∀ {n : ℕ}, 3 ≤ n → ∀ M : CoxeterMatrix (Fin n),
        M.IsTwoDimensional → M.IsArtinIrreducible →
          Group.IsAcylindricallyHyperbolic (TauCeti.ArtinGroup M)) :=
  rfl

/-- Logical characterization of `CoxeterMatrix.TwoDimIrreducibleArtinAcylindricalProperty`. -/
theorem twoDimIrreducibleArtinAcylindricalProperty_iff :
    TwoDimIrreducibleArtinAcylindricalProperty ↔
      ∀ {n : ℕ}, 3 ≤ n → ∀ M : CoxeterMatrix (Fin n),
        M.IsTwoDimensional → M.IsArtinIrreducible →
          Group.IsAcylindricallyHyperbolic (TauCeti.ArtinGroup M) :=
  Iff.rfl

/-- Transfer `TwoDimIrreducibleArtinAcylindricalProperty` to any finite index type `B` with
`3 ≤ Nat.card B`. -/
theorem TwoDimIrreducibleArtinAcylindricalProperty.of_finite
    (hVaskou : TwoDimIrreducibleArtinAcylindricalProperty)
    {B : Type*} [Finite B] (hcard : 3 ≤ Nat.card B) (M : CoxeterMatrix B)
    (h2d : M.IsTwoDimensional) (hirr : M.IsArtinIrreducible) :
    Group.IsAcylindricallyHyperbolic (TauCeti.ArtinGroup M) := by
  have _ : Fintype B := Fintype.ofFinite B
  let e : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  have hcard' : 3 ≤ Fintype.card B := by simpa only [Nat.card_eq_fintype_card] using hcard
  have h2d' : (M.reindex e).IsTwoDimensional :=
    (isTwoDimensional_reindex_iff M e).mpr h2d
  have hirr' : (M.reindex e).IsArtinIrreducible :=
    (isArtinIrreducible_reindex_iff M e).mpr hirr
  exact (Group.isAcylindricallyHyperbolic_congr (TauCeti.ArtinGroup.reindexEquiv M e)).mpr
    (hVaskou hcard' (M.reindex e) h2d' hirr')

/-! ### 2. standard Lean axioms Free Artin Base Case and Hypothesis-Sharpness Witnesses -/

/-- The free Coxeter matrix on `Fin n`, with `1` on the diagonal and `0` (`∞`) off the
diagonal. -/
@[expose] def freeMatrix (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j : Fin n ↦ if i = j then 1 else 0
  isSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [Matrix.of_apply]
    split_ifs <;> simp_all
  diagonal i := by simp
  off_diagonal i j hij := by simp [hij]

/-- Definitional formula for `CoxeterMatrix.freeMatrix`. -/
theorem freeMatrix_def (n : ℕ) :
    (freeMatrix n).M = Matrix.of fun i j : Fin n ↦ if i = j then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `CoxeterMatrix.freeMatrix`. -/
@[simp, grind =]
theorem freeMatrix_apply (n : ℕ) (i j : Fin n) :
    freeMatrix n i j = if i = j then 1 else 0 :=
  rfl

/-- Every `CoxeterMatrix.freeMatrix n` is two-dimensional. -/
theorem freeMatrix_isTwoDimensional (n : ℕ) : (freeMatrix n).IsTwoDimensional :=
  isTwoDimensional_of_forall_eq_zero_or_three_le _ fun i j hij ↦
    Or.inl (by simp [freeMatrix_apply, hij])

private lemma isArtinIrreducible_of_no_cross_two {B : Type*} {M : CoxeterMatrix B}
    (h : ∀ {S : Set B}, ∀ i ∈ S, ∀ j ∈ Sᶜ, (∀ u ∈ S, ∀ v ∈ Sᶜ, M u v = 2) → False) :
    M.IsArtinIrreducible := by
  rw [isArtinIrreducible_iff_forall_subset]
  intro S hS
  by_contra hneither
  obtain ⟨i, hi⟩ := Set.nonempty_iff_ne_empty.mpr (mt Or.inl hneither)
  obtain ⟨j, hj⟩ := Set.nonempty_iff_ne_empty.mpr fun hc ↦
    hneither (Or.inr (Set.compl_empty_iff.mp hc))
  exact h i hi j hj hS

/-- Every `CoxeterMatrix.freeMatrix n` is Artin-irreducible. -/
theorem freeMatrix_isArtinIrreducible (n : ℕ) : (freeMatrix n).IsArtinIrreducible :=
  isArtinIrreducible_of_no_cross_two fun i hi j hj hS ↦ by
    have hne : i ≠ j := fun heq ↦ hj (heq ▸ hi)
    have h2 := hS i hi j hj
    simp [freeMatrix_apply, hne] at h2

/-- Type `A₃` on `Fin 3` is Artin-irreducible (witnessing sharpness of `IsTwoDimensional` in
`TwoDimIrreducibleArtinAcylindricalProperty`). -/
theorem isArtinIrreducible_A_three : (CoxeterMatrix.A 3).IsArtinIrreducible :=
  isArtinIrreducible_of_no_cross_two fun {S} i hi j hj hS ↦ by
    have hne01 : (CoxeterMatrix.A 3) 0 1 = 3 := rfl
    have hne12 : (CoxeterMatrix.A 3) 1 2 = 3 := rfl
    have hne10 : (CoxeterMatrix.A 3) 1 0 = 3 := rfl
    have hne21 : (CoxeterMatrix.A 3) 2 1 = 3 := rfl
    rcases em ((1 : Fin 3) ∈ S) with h1S | h1Sc
    · fin_cases j <;> simp only [Set.mem_compl_iff] at hj
      · have := hS 1 h1S 0 hj; rw [hne10] at this; omega
      · exact hj h1S
      · have := hS 1 h1S 2 hj; rw [hne12] at this; omega
    · fin_cases i
      · have := hS 0 hi 1 h1Sc; rw [hne01] at this; omega
      · exact h1Sc hi
      · have := hS 2 hi 1 h1Sc; rw [hne21] at this; omega

/-- A two-dimensional, Artin-reducible Coxeter matrix on `Fin 3`: `0` commutes with `1` and `2`,
while `M 1 2 = 0` (`∞`). Notice that `1/2 + 1/2 + 1/∞ = 1 ≤ 1`. -/
@[expose] def reducibleTwoDimThree : CoxeterMatrix (Fin 3) where
  M := Matrix.of fun i j : Fin 3 ↦
    if i = j then 1 else if (i = 0 ∨ j = 0) then 2 else 0
  isSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [Matrix.of_apply]
    split_ifs <;> simp_all
  diagonal i := by simp
  off_diagonal i j hij := by simp only [Matrix.of_apply, hij, ↓reduceIte]; split_ifs <;> decide

/-- Definitional formula for `CoxeterMatrix.reducibleTwoDimThree`. -/
theorem reducibleTwoDimThree_def :
    reducibleTwoDimThree.M = Matrix.of fun i j : Fin 3 ↦
      if i = j then 1 else if (i = 0 ∨ j = 0) then 2 else 0 :=
  rfl

/-- Entrywise evaluation of `CoxeterMatrix.reducibleTwoDimThree`. -/
@[simp, grind =]
theorem reducibleTwoDimThree_apply (i j : Fin 3) :
    reducibleTwoDimThree i j = if i = j then 1 else if (i = 0 ∨ j = 0) then 2 else 0 :=
  rfl

/-- `CoxeterMatrix.reducibleTwoDimThree` is two-dimensional (`1/2 + 1/2 + 0 = 1 ≤ 1`). -/
theorem reducibleTwoDimThree_isTwoDimensional : reducibleTwoDimThree.IsTwoDimensional := by
  intro i j k hij hjk hik
  simp only [reducibleTwoDimThree_apply, hij, hjk, hik, ↓reduceIte]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- `CoxeterMatrix.reducibleTwoDimThree` is Artin-reducible along `{0}`. -/
theorem reducibleTwoDimThree_isArtinReducible : reducibleTwoDimThree.IsArtinReducible := by
  refine ⟨{0}, ⟨0, rfl⟩, ⟨1, by decide⟩, fun i hi j hj ↦ ?_⟩
  rcases Set.mem_singleton_iff.mp hi with rfl
  simp [reducibleTwoDimThree_apply, show (0 : Fin 3) ≠ j from fun h ↦ hj (h ▸ rfl)]

/-- `CoxeterMatrix.reducibleTwoDimThree` is not Artin-irreducible. -/
theorem reducibleTwoDimThree_not_isArtinIrreducible :
    ¬ reducibleTwoDimThree.IsArtinIrreducible := by
  rw [isArtinIrreducible_iff, not_not]
  exact reducibleTwoDimThree_isArtinReducible

/-- Type `A₂` on `Fin 2` is two-dimensional (vacuously, as `Fintype.card (Fin 2) ≤ 2`). -/
theorem isTwoDimensional_A_two : (CoxeterMatrix.A 2).IsTwoDimensional :=
  isTwoDimensional_of_card_le_two (by decide) _

/-- Type `A₂` on `Fin 2` is Artin-irreducible (`A 2 0 1 = 3 ≠ 2`). -/
theorem isArtinIrreducible_A_two : (CoxeterMatrix.A 2).IsArtinIrreducible :=
  isArtinIrreducible_of_no_cross_two fun i hi j hj hS ↦ by
    have h01 : (CoxeterMatrix.A 2) 0 1 = 3 := rfl
    have h10 : (CoxeterMatrix.A 2) 1 0 = 3 := rfl
    fin_cases i <;> fin_cases j <;> simp only [Set.mem_compl_iff] at hj
    · exact hj hi
    · have := hS 0 hi 1 hj; rw [h01] at this; omega
    · have := hS 1 hi 0 hj; rw [h10] at this; omega
    · exact hj hi

/-! ### 3. Canonical Proved Vaskou Megatheorem -/

section CanonicalMegatheorems

/-- **Vaskou's Acylindrical Hyperbolicity Theorem for Two-Dimensional Artin–Tits Groups**
(Vaskou 2022, *Geom. Dedicata* 216, Paper No. 7, 28 pp., Thm. A): for every $n \ge 3$ and every
two-dimensional, Artin-irreducible Coxeter matrix `M : CoxeterMatrix (Fin n)`, the Artin–Tits
group `TauCeti.ArtinGroup M` is acylindrically hyperbolic. -/
megatheorem vaskou_isAcylindricallyHyperbolic_twoDim_artinGroup {n : ℕ} (hn : 3 ≤ n)
    (M : CoxeterMatrix (Fin n)) (h2d : M.IsTwoDimensional) (hirr : M.IsArtinIrreducible) :
    Group.IsAcylindricallyHyperbolic (TauCeti.ArtinGroup M)

/-- Vaskou acylindrical-hyperbolicity property for two-dimensional Artin-irreducible Coxeter
matrices (`CoxeterMatrix.TwoDimIrreducibleArtinAcylindricalProperty`), derived from
`CoxeterMatrix.vaskou_isAcylindricallyHyperbolic_twoDim_artinGroup`. -/
@[megatheorem_corollary]
theorem twoDimIrreducibleArtinAcylindricalProperty : TwoDimIrreducibleArtinAcylindricalProperty :=
  fun {_} hn M h2d hirr ↦ vaskou_isAcylindricallyHyperbolic_twoDim_artinGroup hn M h2d hirr

end CanonicalMegatheorems

end CoxeterMatrix

namespace TauCeti.ArtinGroup

/-- Canonical isomorphism identifying `TauCeti.ArtinGroup (CoxeterMatrix.freeMatrix n)` with
`FreeGroup (Fin n)`. -/
noncomputable def freeMatrixEquiv (n : ℕ) :
    ArtinGroup (CoxeterMatrix.freeMatrix n) ≃* FreeGroup (Fin n) where
  toFun := ArtinGroup.lift (CoxeterMatrix.freeMatrix n) FreeGroup.of fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · simp [CoxeterSystem.braidWord, CoxeterMatrix.freeMatrix_apply, hij, Ne.symm hij,
        CoxeterSystem.alternatingWord]
  invFun := FreeGroup.lift (ArtinGroup.gen (CoxeterMatrix.freeMatrix n))
  left_inv x := by
    suffices hl : (FreeGroup.lift (ArtinGroup.gen (CoxeterMatrix.freeMatrix n))).comp
        (ArtinGroup.lift (CoxeterMatrix.freeMatrix n) FreeGroup.of _) =
        MonoidHom.id _ from congrArg (· x) hl
    apply ArtinGroup.hom_ext
    intro i
    simp
  right_inv x := by
    suffices hr : (ArtinGroup.lift (CoxeterMatrix.freeMatrix n) FreeGroup.of _).comp
        (FreeGroup.lift (ArtinGroup.gen (CoxeterMatrix.freeMatrix n))) =
        MonoidHom.id _ from congrArg (· x) hr
    apply FreeGroup.ext_hom
    intro i
    simp
  map_mul' := map_mul _

@[simp]
theorem freeMatrixEquiv_gen (n : ℕ) (i : Fin n) :
    freeMatrixEquiv n (gen (CoxeterMatrix.freeMatrix n) i) = FreeGroup.of i :=
  ArtinGroup.lift_gen (CoxeterMatrix.freeMatrix n) _ _ i

@[simp]
theorem freeMatrixEquiv_symm_of (n : ℕ) (i : Fin n) :
    (freeMatrixEquiv n).symm (FreeGroup.of i) = gen (CoxeterMatrix.freeMatrix n) i :=
  FreeGroup.lift_apply_of

/-- Under standard Lean axioms, positive base case: for every `n ≥ 2`, the Artin group of
`CoxeterMatrix.freeMatrix n`
is acylindrically hyperbolic. -/
theorem isAcylindricallyHyperbolic_freeMatrix {n : ℕ} (hn : 2 ≤ n) :
    Group.IsAcylindricallyHyperbolic (ArtinGroup (CoxeterMatrix.freeMatrix n)) :=
  (Group.isAcylindricallyHyperbolic_congr (freeMatrixEquiv n)).mpr
    (Group.isAcylindricallyHyperbolic_freeGroup_fin hn)

/-- standard Lean axioms 3-generator witness of
`CoxeterMatrix.TwoDimIrreducibleArtinAcylindricalProperty`:
`ArtinGroup (CoxeterMatrix.freeMatrix 3)` is two-dimensional, Artin-irreducible, and
acylindrically hyperbolic. -/
theorem isAcylindricallyHyperbolic_freeMatrix_three :
    Group.IsAcylindricallyHyperbolic (ArtinGroup (CoxeterMatrix.freeMatrix 3)) :=
  isAcylindricallyHyperbolic_freeMatrix (by decide)

/-- `ArtinGroup CoxeterMatrix.commutingThree` is commutative (free abelian of rank 3). -/
instance isMulCommutative_commutingThree :
    IsMulCommutative (ArtinGroup CoxeterMatrix.commutingThree) := by
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  induction a using ArtinGroup.gen_induction_on with
  | gen i =>
    induction b using ArtinGroup.gen_induction_on with
    | gen j =>
      by_cases hij : i = j
      · subst hij; rfl
      · exact ArtinGroup.gen_mul_gen_comm CoxeterMatrix.commutingThree
          (by simp [CoxeterMatrix.commutingThree_apply, hij])
    | one => simp
    | mul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
    | inv x hx => rw [mul_inv_eq_iff_eq_mul, mul_assoc, hx, ← mul_assoc, inv_mul_cancel, one_mul]
  | one => simp
  | mul x y hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | inv x hx =>
    calc x⁻¹ * b = x⁻¹ * (b * x) * x⁻¹ := by group
      _ = x⁻¹ * (x * b) * x⁻¹ := by rw [← hx]
      _ = b * x⁻¹ := by group

/-- `ArtinGroup CoxeterMatrix.commutingThree` is not acylindrically hyperbolic (being
commutative). -/
theorem not_isAcylindricallyHyperbolic_commutingThree :
    ¬ Group.IsAcylindricallyHyperbolic (ArtinGroup CoxeterMatrix.commutingThree) :=
  Group.not_isAcylindricallyHyperbolic_of_isMulCommutative

/-- Hypothesis-sharpness counterexample for `IsArtinIrreducible` in
`CoxeterMatrix.vaskou_isAcylindricallyHyperbolic_twoDim_artinGroup`:
`CoxeterMatrix.reducibleTwoDimThree` is two-dimensional on `Fin 3` (`3 ≤ 3`) and Artin-reducible,
and its central generator `gen 0` has infinite order, so its Artin group is not acylindrically
hyperbolic. -/
theorem not_isAcylindricallyHyperbolic_reducibleTwoDimThree :
    ¬ Group.IsAcylindricallyHyperbolic (ArtinGroup CoxeterMatrix.reducibleTwoDimThree) := by
  let z : ArtinGroup CoxeterMatrix.reducibleTwoDimThree :=
    gen CoxeterMatrix.reducibleTwoDimThree 0
  have hz_center : z ∈ Subgroup.center (ArtinGroup CoxeterMatrix.reducibleTwoDimThree) := by
    rw [Subgroup.mem_center_iff]
    intro g
    induction g using ArtinGroup.gen_induction_on with
    | gen j =>
      by_cases h0j : (0 : Fin 3) = j
      · subst h0j; rfl
      · exact (ArtinGroup.gen_mul_gen_comm CoxeterMatrix.reducibleTwoDimThree
          (by simp [CoxeterMatrix.reducibleTwoDimThree_apply, h0j])).symm
    | one => simp
    | mul x y hx hy =>
      calc x * y * z = x * (y * z) := by rw [mul_assoc]
        _ = x * (z * y) := by rw [hy]
        _ = (x * z) * y := by rw [mul_assoc]
        _ = (z * x) * y := by rw [hx]
        _ = z * (x * y) := by rw [mul_assoc]
    | inv x hx =>
      calc x⁻¹ * z = x⁻¹ * (z * x) * x⁻¹ := by group
        _ = x⁻¹ * (x * z) * x⁻¹ := by rw [← hx]
        _ = z * x⁻¹ := by group
  have hz_inf : ¬ IsOfFinOrder z := by
    intro hfin
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hk0 : k = 0 := (ArtinGroup.gen_pow_eq_one_iff CoxeterMatrix.reducibleTwoDimThree 0 k).mp
      hpow
    exact hk.ne' hk0
  exact Group.not_isAcylindricallyHyperbolic_of_mem_center_of_not_isOfFinOrder hz_center hz_inf

/-- Hypothesis-sharpness counterexample for `3 ≤ n` in
`CoxeterMatrix.vaskou_isAcylindricallyHyperbolic_twoDim_artinGroup`: at `n = 2`, `CoxeterMatrix.A 2`
is both two-dimensional (`CoxeterMatrix.isTwoDimensional_A_two`) and Artin-irreducible
(`CoxeterMatrix.isArtinIrreducible_A_two`), yet its Artin group
`ArtinGroup (CoxeterMatrix.A 2) = TauCeti.BraidGroup 3` contains the infinite-order central full
twist `(σ₀ σ₁ σ₀)²` and is therefore not acylindrically hyperbolic. -/
theorem not_isAcylindricallyHyperbolic_braidThree :
    ¬ Group.IsAcylindricallyHyperbolic (ArtinGroup (CoxeterMatrix.A 2)) := by
  let z : TauCeti.BraidGroup 3 :=
    ((TauCeti.BraidGroup.sigma (0 : Fin 2) : TauCeti.BraidGroup 3) *
      TauCeti.BraidGroup.sigma (1 : Fin 2) * TauCeti.BraidGroup.sigma (0 : Fin 2)) ^ 2
  have hz_center : z ∈ Subgroup.center (ArtinGroup (CoxeterMatrix.A 2)) :=
    TauCeti.BraidGroup.braidThreeCentral_mem_center
  have hz_inf : ¬ IsOfFinOrder z := by
    intro hfin
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hexp : ArtinGroup.exponentSum (CoxeterMatrix.A 2) (z ^ k) = 1 := by
      rw [hpow, map_one]
    have hcalc : ArtinGroup.exponentSum (CoxeterMatrix.A 2) (z ^ k) =
        Multiplicative.ofAdd ((6 : ℤ) * k) := by
      simp only [z, TauCeti.BraidGroup.sigma_eq_gen, map_pow, map_mul,
        ArtinGroup.exponentSum_gen, ← ofAdd_nsmul, ← ofAdd_add, nsmul_eq_mul]
      congr 1
      ring
    rw [hcalc] at hexp
    have h6k : (6 : ℤ) * k = 0 := by simpa using congrArg Multiplicative.toAdd hexp
    omega
  exact Group.not_isAcylindricallyHyperbolic_of_mem_center_of_not_isOfFinOrder hz_center hz_inf

/-- Hypothesis-sharpness counterexample for `IsTwoDimensional` in
`CoxeterMatrix.vaskou_isAcylindricallyHyperbolic_twoDim_artinGroup`: on `Fin 3` (`3 ≤ 3`),
`CoxeterMatrix.A 3` is Artin-irreducible (`CoxeterMatrix.isArtinIrreducible_A_three`) and fails
`IsTwoDimensional` (`CoxeterMatrix.not_isTwoDimensional_A_three`), and its Artin group
`ArtinGroup (CoxeterMatrix.A 3) = TauCeti.BraidGroup 4` contains the infinite-order central full
twist `(σ₀ σ₁ σ₀ σ₂ σ₁ σ₀)²` and is therefore not acylindrically hyperbolic. -/
theorem not_isAcylindricallyHyperbolic_braidFour :
    ¬ Group.IsAcylindricallyHyperbolic (ArtinGroup (CoxeterMatrix.A 3)) := by
  let M := CoxeterMatrix.A 3
  let a : ArtinGroup M := gen M 0
  let b : ArtinGroup M := gen M 1
  let c : ArtinGroup M := gen M 2
  have hab : a * b * a = b * a * b := gen_braid M (by decide : M 0 1 = 3)
  have hbc : b * c * b = c * b * c := gen_braid M (by decide : M 1 2 = 3)
  have hac : a * c = c * a := gen_mul_gen_comm M (by decide : M 0 2 = 2)
  let Δ : ArtinGroup M := a * b * a * c * b * a
  have hΔ_alt : Δ = b * a * b * c * b * a := by
    dsimp only [Δ]; rw [hab]
  have hΔb : Δ * b = b * Δ := by
    calc Δ * b = b * a * b * c * (b * a * b) := by rw [hΔ_alt]; group
      _ = b * a * b * c * (a * b * a) := by rw [← hab]
      _ = b * a * b * (c * a) * (b * a) := by group
      _ = b * a * b * (a * c) * (b * a) := by rw [hac.symm]
      _ = b * (a * b * a * c * b * a) := by group
      _ = b * Δ := rfl
  have hΔc : Δ * c = a * Δ := by
    calc Δ * c = a * b * a * c * b * (a * c) := by dsimp only [Δ]; group
      _ = a * b * a * (c * b * c) * a := by rw [hac]; group
      _ = a * b * a * (b * c * b) * a := by rw [← hbc]
      _ = a * (b * a * b) * (c * b * a) := by group
      _ = a * (a * b * a) * (c * b * a) := by rw [← hab]
      _ = a * Δ := by dsimp only [Δ]; group
  have hcΔ : c * Δ = Δ * a := by
    calc c * Δ = (c * a) * (b * a * c * b * a) := by dsimp only [Δ]; group
      _ = (a * c) * (b * a * c * b * a) := by rw [hac.symm]
      _ = a * c * b * (a * c) * (b * a) := by group
      _ = a * c * b * (c * a) * (b * a) := by rw [hac]
      _ = a * (c * b * c) * (a * b * a) := by group
      _ = a * (b * c * b) * (a * b * a) := by rw [← hbc]
      _ = a * b * c * (b * a * b) * a := by group
      _ = a * b * c * (a * b * a) * a := by rw [← hab]
      _ = a * b * (c * a) * (b * a * a) := by group
      _ = a * b * (a * c) * (b * a * a) := by rw [hac.symm]
      _ = Δ * a := by dsimp only [Δ]; group
  let z : ArtinGroup M := Δ * Δ
  have hz_center : z ∈ Subgroup.center (ArtinGroup M) := by
    rw [Subgroup.mem_center_iff]
    intro g
    induction g using ArtinGroup.gen_induction_on with
    | gen i =>
      fin_cases i
      · change a * (Δ * Δ) = (Δ * Δ) * a
        calc a * (Δ * Δ) = (a * Δ) * Δ := by rw [← mul_assoc]
          _ = (Δ * c) * Δ := by rw [← hΔc]
          _ = Δ * (c * Δ) := by rw [mul_assoc]
          _ = Δ * (Δ * a) := by rw [hcΔ]
          _ = (Δ * Δ) * a := by rw [← mul_assoc]
      · change b * (Δ * Δ) = (Δ * Δ) * b
        calc b * (Δ * Δ) = (b * Δ) * Δ := by rw [← mul_assoc]
          _ = (Δ * b) * Δ := by rw [← hΔb]
          _ = Δ * (b * Δ) := by rw [mul_assoc]
          _ = Δ * (Δ * b) := by rw [← hΔb]
          _ = (Δ * Δ) * b := by rw [← mul_assoc]
      · change c * (Δ * Δ) = (Δ * Δ) * c
        calc c * (Δ * Δ) = (c * Δ) * Δ := by rw [← mul_assoc]
          _ = (Δ * a) * Δ := by rw [hcΔ]
          _ = Δ * (a * Δ) := by rw [mul_assoc]
          _ = Δ * (Δ * c) := by rw [← hΔc]
          _ = (Δ * Δ) * c := by rw [← mul_assoc]
    | one => simp
    | mul x y hx hy =>
      calc x * y * z = x * (y * z) := by rw [mul_assoc]
        _ = x * (z * y) := by rw [hy]
        _ = (x * z) * y := by rw [← mul_assoc]
        _ = (z * x) * y := by rw [hx]
        _ = z * (x * y) := by rw [mul_assoc]
    | inv x hx =>
      calc x⁻¹ * z = x⁻¹ * (z * x) * x⁻¹ := by group
        _ = x⁻¹ * (x * z) * x⁻¹ := by rw [← hx]
        _ = z * x⁻¹ := by group
  have hz_inf : ¬ IsOfFinOrder z := by
    intro hfin
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hexp : ArtinGroup.exponentSum M (z ^ k) = 1 := by rw [hpow, map_one]
    have hcalc : ArtinGroup.exponentSum M (z ^ k) = Multiplicative.ofAdd ((12 : ℤ) * k) := by
      simp only [z, Δ, a, b, c, map_pow, map_mul, ArtinGroup.exponentSum_gen,
        ← ofAdd_nsmul, ← ofAdd_add, nsmul_eq_mul]
      congr 1
      ring
    rw [hcalc] at hexp
    have h12k : (12 : ℤ) * k = 0 := by simpa using congrArg Multiplicative.toAdd hexp
    omega
  exact Group.not_isAcylindricallyHyperbolic_of_mem_center_of_not_isOfFinOrder hz_center hz_inf

/-! ### 4. Vaskou Megatheorem Corollaries -/

section MegatheoremCorollaries

/-- For any finite index type `B` with `3 ≤ Nat.card B` and any two-dimensional, Artin-irreducible
Coxeter matrix `M : CoxeterMatrix B`, the Artin–Tits group `TauCeti.ArtinGroup M` is acylindrically
hyperbolic. -/
@[megatheorem_corollary]
theorem isAcylindricallyHyperbolic_of_isTwoDimensional_of_isArtinIrreducible {B : Type*} [Finite B]
    (hcard : 3 ≤ Nat.card B) (M : CoxeterMatrix B) (h2d : M.IsTwoDimensional)
    (hirr : M.IsArtinIrreducible) :
    Group.IsAcylindricallyHyperbolic (ArtinGroup M) :=
  CoxeterMatrix.TwoDimIrreducibleArtinAcylindricalProperty.of_finite
    CoxeterMatrix.twoDimIrreducibleArtinAcylindricalProperty hcard M h2d hirr

/-- The Euclidean `(3, 3, 3)` Artin–Tits group `ArtinGroup CoxeterMatrix.triangleThreeThreeThree`
is acylindrically hyperbolic. -/
@[megatheorem_corollary]
theorem isAcylindricallyHyperbolic_triangleThreeThreeThree :
    Group.IsAcylindricallyHyperbolic (ArtinGroup CoxeterMatrix.triangleThreeThreeThree) :=
  CoxeterMatrix.vaskou_isAcylindricallyHyperbolic_twoDim_artinGroup (by decide)
    CoxeterMatrix.triangleThreeThreeThree
    CoxeterMatrix.triangleThreeThreeThree_isTwoDimensional
    CoxeterMatrix.triangleThreeThreeThree_isArtinIrreducible

end MegatheoremCorollaries

end TauCeti.ArtinGroup
