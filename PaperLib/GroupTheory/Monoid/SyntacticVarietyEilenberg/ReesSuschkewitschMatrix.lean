/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.ZeroInverse

/-!
# Rees $0$-Matrix Semigroups and the Rees–Suschkewitsch Theorem

This module develops the structure theory of Rees $0$-matrix semigroups and proves the
Rees–Suschkewitsch representation theorem in `namespace PaperLib.GroupTheory.Monoid` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main definitions

* `PaperLib.GroupTheory.Monoid.ReesMatrixZero`: the $0$-matrix semigroup
  $\mathcal{M}^0(G; I, \Lambda; P) = \{0\} \sqcup (I \times G \times \Lambda)$ over a semigroup
  or group $G$, index types $I, \Lambda$, and sandwich matrix $P : \Lambda \to I \to G^0$, with
  equivalence `PaperLib.GroupTheory.Monoid.ReesMatrixZero.equivOption` to `Option (I × G × Λ)`
  and `PaperLib.GroupTheory.Monoid.ReesMatrixZero.instSemigroupWithZero`.
* `PaperLib.GroupTheory.Monoid.IsRegularSandwichMatrix`: regularity of a sandwich matrix $P$
  (every row and column has a nonzero entry).
* `PaperLib.GroupTheory.Monoid.brandtSandwich`,
  `PaperLib.GroupTheory.Monoid.brandtMulEquivReesMatrixZero`: the Brandt identity sandwich matrix
  and canonical multiplicative isomorphism
  $\mathcal{B}^0(G, I) \simeq^* \mathcal{M}^0(G; I, I; \Delta_{G,I})$.

## Main results

* `PaperLib.GroupTheory.Monoid.isZeroSimple_reesMatrixZero_iff`,
  `PaperLib.GroupTheory.Monoid.isZeroSimple_reesMatrixZero`: characterization of $0$-simplicity
  of $\mathcal{M}^0(G; I, \Lambda; P)$ by regularity of $P$.
* `PaperLib.GroupTheory.Monoid.isIdempotentElem_reesMatrixZero_iff`,
  `PaperLib.GroupTheory.Monoid.isZeroPrimitiveIdempotent_of_isIdempotentElem_reesMatrixZero`,
  `PaperLib.GroupTheory.Monoid.isZeroPrimitiveIdempotent_reesMatrixZero`,
  `PaperLib.GroupTheory.Monoid.exists_isZeroPrimitiveIdempotent_reesMatrixZero`,
  `PaperLib.GroupTheory.Monoid.isRegular_reesMatrixZero`: idempotent classification,
  $0$-primitivity of nonzero idempotents, and von Neumann regularity.
* `PaperLib.GroupTheory.Monoid.forall_exists_mul_eq_of_isZeroSimple`,
  `PaperLib.GroupTheory.Monoid.exists_isZeroPrimitiveIdempotent_of_finite_isZeroSimple`,
  `PaperLib.GroupTheory.Monoid.isZeroPrimitiveIdempotent_of_isZeroSimple_of_ne_zero`:
  principal-factor property for $0$-simple semigroups, existence of $0$-primitive idempotents in
  finite $0$-simple semigroups, and transfer of $0$-primitivity across nonzero idempotents.
* `PaperLib.GroupTheory.Monoid.reesSuschkewitsch_completelyZeroSimple_iso`,
  `PaperLib.GroupTheory.Monoid.reesSuschkewitsch_finite_isZeroSimple_iso`: the
  Rees–Suschkewitsch representation theorem for completely $0$-simple semigroups and finite
  $0$-simple semigroups.
* `PaperLib.GroupTheory.Monoid.exists_finite_isZeroSimple_not_hasUniqueInverses`: finite
  completely $0$-simple regular non-inverse semigroup counterexample realized by a $2 \times 2$
  Rees $0$-matrix semigroup over the trivial group.

## References

* A. Suschkewitsch (1928), *Über die endlichen Gruppen ohne das Gesetz der eindeutigen
  Umkehrbarkeit*, Math. Ann. 99, 30–50.
* D. Rees (1940), *On semi-groups*, Proc. Cambridge Philos. Soc. 36, 387–400.
* A. H. Clifford and G. B. Preston (1961), *The Algebraic Theory of Semigroups, Vol. I*,
  Mathematical Surveys 7, American Mathematical Society, Providence, RI, Ch. 3.
* J. M. Howie (1995), *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs,
  New Series 12, Oxford University Press, ISBN 0-19-851194-9, Ch. 3, Sections 3.1–3.3.

## Tags

Rees matrix semigroup, completely 0-simple semigroup, Brandt semigroup, Rees-Suschkewitsch theorem
-/

public section

namespace PaperLib.GroupTheory.Monoid

universe u v w

/-! ### 1. Rees $0$-Matrix Semigroups and the Brandt Embedding -/

/-- The Rees $0$-matrix semigroup $\mathcal{M}^0(G; I, \Lambda; P) = \{0\} \sqcup
(I \times G \times \Lambda)$ determined by a group or semigroup `G`, row/column index sets `I`
and `Λ`, and sandwich matrix `P : Λ → I → WithZero G`. -/
inductive ReesMatrixZero (G : Type u) (I : Type v) (Λ : Type w) (P : Λ → I → WithZero G) :
    Type (max u v w) where
  /-- The absorbing zero element $0 \in \mathcal{M}^0(G; I, \Lambda; P)$. -/
  | zero : ReesMatrixZero G I Λ P
  /-- A nonzero matrix entry $(i, g, \lambda) \in I \times G \times \Lambda$. -/
  | mk (row : I) (val : G) (col : Λ) : ReesMatrixZero G I Λ P

namespace ReesMatrixZero

section BasicCarrier

variable {G : Type u} {I : Type v} {Λ : Type w} {P : Λ → I → WithZero G}

/-- Equivalence between `ReesMatrixZero G I Λ P` and `Option (I × G × Λ)`. -/
@[expose] def equivOption : ReesMatrixZero G I Λ P ≃ Option (I × G × Λ) where
  toFun | .zero => none | .mk i g l => some (i, g, l)
  invFun | none => .zero | some p => .mk p.1 p.2.1 p.2.2
  left_inv x := by cases x <;> rfl
  right_inv o := by cases o <;> rfl

/-- Zero element `0` of `ReesMatrixZero G I Λ P`. -/
instance instZero : Zero (ReesMatrixZero G I Λ P) := ⟨ReesMatrixZero.zero⟩

/-- Definitional expansion of `0 : ReesMatrixZero G I Λ P`. -/
lemma zero_def : (0 : ReesMatrixZero G I Λ P) = ReesMatrixZero.zero := rfl

/-- Evaluation of `ReesMatrixZero.equivOption` at `0`. -/
@[simp, grind =]
theorem equivOption_zero :
    equivOption (0 : ReesMatrixZero G I Λ P) = none := rfl

/-- Evaluation of `ReesMatrixZero.equivOption` at a nonzero entry `mk i g l`. -/
@[simp, grind =]
theorem equivOption_mk (i : I) (g : G) (l : Λ) :
    equivOption (mk i g l : ReesMatrixZero G I Λ P) = some (i, g, l) := rfl

/-- Inverse evaluation of `ReesMatrixZero.equivOption` at `none`. -/
@[simp, grind =]
theorem equivOption_symm_none :
    (equivOption (G := G) (I := I) (Λ := Λ) (P := P)).symm none = 0 := rfl

/-- Inverse evaluation of `ReesMatrixZero.equivOption` at `some (i, g, l)`. -/
@[simp, grind =]
theorem equivOption_symm_some (i : I) (g : G) (l : Λ) :
    (equivOption (G := G) (I := I) (Λ := Λ) (P := P)).symm (some (i, g, l)) = mk i g l := rfl

/-- Inverse evaluation of `ReesMatrixZero.equivOption` at `some p` for a triple `p`. -/
theorem equivOption_symm_some_prod (p : I × G × Λ) :
    (equivOption (G := G) (I := I) (Λ := Λ) (P := P)).symm (some p) =
      mk p.1 p.2.1 p.2.2 := rfl

/-- Every nonzero constructor entry `mk i g l` is distinct from `0`. -/
@[simp]
lemma mk_ne_zero (i : I) (g : G) (l : Λ) : (mk i g l : ReesMatrixZero G I Λ P) ≠ 0 :=
  fun h ↦ by cases h

/-- Zero is distinct from every constructor entry `mk i g l`. -/
@[simp]
lemma zero_ne_mk (i : I) (g : G) (l : Λ) : (0 : ReesMatrixZero G I Λ P) ≠ mk i g l :=
  fun h ↦ by cases h

/-- Injectivity of the constructor `ReesMatrixZero.mk`. -/
@[grind =]
lemma mk_inj {i₁ i₂ : I} {g₁ g₂ : G} {l₁ l₂ : Λ} :
    (mk i₁ g₁ l₁ : ReesMatrixZero G I Λ P) = mk i₂ g₂ l₂ ↔ i₁ = i₂ ∧ g₁ = g₂ ∧ l₁ = l₂ :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl, rfl⟩, fun ⟨h₁, h₂, h₃⟩ ↦ by subst h₁ h₂ h₃; rfl⟩

/-- Every element of `ReesMatrixZero G I Λ P` is either `0` or a triple `mk i g l`. -/
theorem eq_zero_or_exists_mk (x : ReesMatrixZero G I Λ P) :
    x = 0 ∨ ∃ (i : I) (g : G) (l : Λ), x = mk i g l := by
  cases x with | zero => exact Or.inl rfl | mk i g l => exact Or.inr ⟨i, g, l, rfl⟩

/-- Any nonzero element of `ReesMatrixZero G I Λ P` has the form `mk i g l`. -/
theorem exists_mk_of_ne_zero {x : ReesMatrixZero G I Λ P} (hx : x ≠ 0) :
    ∃ (i : I) (g : G) (l : Λ), x = mk i g l := by
  cases x with | zero => exact False.elim (hx rfl) | mk i g l => exact ⟨i, g, l, rfl⟩

/-- Decidable equality on `ReesMatrixZero G I Λ P` transferred from `Option (I × G × Λ)`. -/
instance instDecidableEq [DecidableEq G] [DecidableEq I] [DecidableEq Λ] :
    DecidableEq (ReesMatrixZero G I Λ P) := equivOption.decidableEq

/-- Finiteness of `ReesMatrixZero G I Λ P` when `G`, `I`, and `Λ` are finite. -/
instance instFinite [Finite G] [Finite I] [Finite Λ] : Finite (ReesMatrixZero G I Λ P) :=
  Finite.of_equiv (Option (I × G × Λ)) equivOption.symm

/-- `ReesMatrixZero G I Λ P` is nontrivial whenever `G`, `I`, and `Λ` are nonempty. -/
instance instNontrivial [Nonempty G] [Nonempty I] [Nonempty Λ] :
    Nontrivial (ReesMatrixZero G I Λ P) :=
  let ⟨g⟩ := ‹Nonempty G›; let ⟨i⟩ := ‹Nonempty I›; let ⟨l⟩ := ‹Nonempty Λ›
  ⟨⟨mk i g l, 0, mk_ne_zero i g l⟩⟩

end BasicCarrier

section MulAndSemigroupWithZero

variable {G : Type u} {I : Type v} {Λ : Type w} {P : Λ → I → WithZero G}

/-- Rees $0$-matrix multiplication on `ReesMatrixZero G I Λ P`. -/
instance instMul [Mul G] : Mul (ReesMatrixZero G I Λ P) where
  mul
    | .zero, _ | _, .zero => .zero
    | .mk i g l, .mk j h m => WithZero.recZeroCoe .zero (fun p ↦ .mk i (g * p * h) m) (P l j)

/-- Left multiplication by `0` in `ReesMatrixZero G I Λ P` gives `0`. -/
@[simp, grind =]
theorem zero_mul [Mul G] (x : ReesMatrixZero G I Λ P) :
    (0 : ReesMatrixZero G I Λ P) * x = 0 := rfl

/-- Right multiplication by `0` in `ReesMatrixZero G I Λ P` gives `0`. -/
@[simp, grind =]
theorem mul_zero [Mul G] (x : ReesMatrixZero G I Λ P) :
    x * (0 : ReesMatrixZero G I Λ P) = 0 := by cases x <;> rfl

/-- Product of two entries when the sandwich entry `P l j` is `0`. -/
@[simp]
theorem mk_mul_mk_of_zero [Mul G] {i j : I} {l m : Λ} (g h : G) (hp : P l j = 0) :
    (mk i g l : ReesMatrixZero G I Λ P) * mk j h m = 0 := by
  change WithZero.recZeroCoe (zero : ReesMatrixZero G I Λ P)
    (fun p ↦ mk i (g * p * h) m) (P l j) = (0 : ReesMatrixZero G I Λ P)
  rw [hp]; rfl

/-- Product of two entries when the sandwich entry `P l j` is a nonzero element `p : G`. -/
theorem mk_mul_mk_of_coe [Mul G] {i j : I} {l m : Λ} (g h p : G) (hp : P l j = p) :
    (mk i g l : ReesMatrixZero G I Λ P) * mk j h m = mk i (g * p * h) m := by
  change WithZero.recZeroCoe (zero : ReesMatrixZero G I Λ P)
    (fun p ↦ mk i (g * p * h) m) (P l j) = mk i (g * p * h) m
  rw [hp]; rfl

/-- Characterization of when the product of two nonzero entries vanishes. -/
@[simp, grind =]
theorem mk_mul_mk_eq_zero_iff [Mul G] {i j : I} {l m : Λ} {g h : G} :
    (mk i g l : ReesMatrixZero G I Λ P) * mk j h m = 0 ↔ P l j = 0 := by
  cases hp : P l j with
  | zero => simp only [mk_mul_mk_of_zero g h hp]
  | coe p => simp only [mk_mul_mk_of_coe g h p hp, mk_ne_zero, WithZero.coe_ne_zero]

/-- Characterization of when the product of two nonzero entries is nonzero. -/
@[grind =]
theorem mk_mul_mk_ne_zero_iff [Mul G] {i j : I} {l m : Λ} {g h : G} :
    (mk i g l : ReesMatrixZero G I Λ P) * mk j h m ≠ 0 ↔ P l j ≠ 0 := by
  rw [ne_eq, mk_mul_mk_eq_zero_iff]

/-- `SemigroupWithZero` structure on `ReesMatrixZero G I Λ P` for any semigroup `G`. -/
instance instSemigroupWithZero [Semigroup G] :
    SemigroupWithZero (ReesMatrixZero G I Λ P) where
  mul_assoc x y z := by
    cases x with
    | zero => rfl
    | mk i g l => cases y with
      | zero => rfl
      | mk j h m => cases z with
        | zero => simp only [← zero_def, mul_zero]
        | mk k f n => cases hp : P l j with
          | zero =>
            rw [mk_mul_mk_of_zero g h hp, zero_mul]
            cases hq : P m k with
            | zero => rw [mk_mul_mk_of_zero h f hq, mul_zero]
            | coe q => rw [mk_mul_mk_of_coe h f q hq, mk_mul_mk_of_zero g (h * q * f) hp]
          | coe p =>
            rw [mk_mul_mk_of_coe g h p hp]
            cases hq : P m k with
            | zero => rw [mk_mul_mk_of_zero h f hq, mul_zero, mk_mul_mk_of_zero (g * p * h) f hq]
            | coe q =>
              rw [mk_mul_mk_of_coe (g * p * h) f q hq, mk_mul_mk_of_coe h f q hq,
                mk_mul_mk_of_coe g (h * q * f) p hp]
              simp only [mul_assoc]
  zero_mul := zero_mul
  mul_zero := mul_zero

end MulAndSemigroupWithZero

end ReesMatrixZero

section SandwichAndBrandt

/-- A sandwich matrix `P : Λ → I → WithZero G` is *regular* if every row `l : Λ` and every
column `i : I` contains at least one nonzero entry. -/
@[expose] def IsRegularSandwichMatrix {G : Type u} {I : Type v} {Λ : Type w}
    (P : Λ → I → WithZero G) : Prop :=
  (∀ l : Λ, ∃ i : I, P l i ≠ 0) ∧ ∀ i : I, ∃ l : Λ, P l i ≠ 0

/-- Definitional expansion of `IsRegularSandwichMatrix`. -/
lemma isRegularSandwichMatrix_def {G : Type u} {I : Type v} {Λ : Type w}
    (P : Λ → I → WithZero G) :
    IsRegularSandwichMatrix P =
      ((∀ l : Λ, ∃ i : I, P l i ≠ 0) ∧ ∀ i : I, ∃ l : Λ, P l i ≠ 0) := rfl

/-- Characterization of `IsRegularSandwichMatrix P` by row and column nonvanishing. -/
theorem isRegularSandwichMatrix_iff {G : Type u} {I : Type v} {Λ : Type w}
    {P : Λ → I → WithZero G} :
    IsRegularSandwichMatrix P ↔
      (∀ l : Λ, ∃ i : I, P l i ≠ 0) ∧ ∀ i : I, ∃ l : Λ, P l i ≠ 0 := Iff.rfl

/-- Every row `l : Λ` of a regular sandwich matrix `P` has at least one nonzero entry. -/
theorem IsRegularSandwichMatrix.exists_ne_zero_in_row {G : Type u} {I : Type v} {Λ : Type w}
    {P : Λ → I → WithZero G} (hP : IsRegularSandwichMatrix P) (l : Λ) :
    ∃ i : I, P l i ≠ 0 := hP.1 l

/-- Every column `i : I` of a regular sandwich matrix `P` has at least one nonzero entry. -/
theorem IsRegularSandwichMatrix.exists_ne_zero_in_col {G : Type u} {I : Type v} {Λ : Type w}
    {P : Λ → I → WithZero G} (hP : IsRegularSandwichMatrix P) (i : I) :
    ∃ l : Λ, P l i ≠ 0 := hP.2 i

/-- Identity sandwich matrix `brandtSandwich G I` ($\delta_{j,k} \in G^0$) presenting
`Semigroup.BrandtSemigroup G I` as a Rees $0$-matrix semigroup. -/
@[expose] def brandtSandwich (G : Type u) (I : Type v) [One G] [DecidableEq I] :
    I → I → WithZero G :=
  fun j k ↦ if j = k then 1 else 0

/-- Definitional expansion of `brandtSandwich G I j k`. -/
lemma brandtSandwich_def (G : Type u) (I : Type v) [One G] [DecidableEq I] (j k : I) :
    brandtSandwich G I j k = if j = k then 1 else 0 := rfl

/-- Diagonal entries of `brandtSandwich G I` equal `1`. -/
@[simp]
theorem brandtSandwich_self (G : Type u) (I : Type v) [One G] [DecidableEq I] (i : I) :
    brandtSandwich G I i i = 1 := by simp only [brandtSandwich_def, ↓reduceIte]

/-- Off-diagonal entries of `brandtSandwich G I` equal `0`. -/
@[simp]
theorem brandtSandwich_of_ne (G : Type u) (I : Type v) [One G] [DecidableEq I] {j k : I}
    (h : j ≠ k) : brandtSandwich G I j k = 0 := by simp only [brandtSandwich_def, h, ↓reduceIte]

/-- The Brandt identity sandwich matrix `brandtSandwich G I` is always regular. -/
theorem isRegularSandwichMatrix_brandtSandwich (G : Type u) (I : Type v) [One G]
    [DecidableEq I] : IsRegularSandwichMatrix (brandtSandwich G I) :=
  ⟨fun l ↦ ⟨l, by rw [brandtSandwich_self, ← WithZero.coe_one]; exact WithZero.coe_ne_zero⟩,
    fun i ↦ ⟨i, by rw [brandtSandwich_self, ← WithZero.coe_one]; exact WithZero.coe_ne_zero⟩⟩

/-- Canonical multiplicative isomorphism identifying `Semigroup.BrandtSemigroup G I` with
`ReesMatrixZero G I I (brandtSandwich G I)`. -/
@[expose] def brandtMulEquivReesMatrixZero (G : Type u) (I : Type v) [Monoid G] [DecidableEq I] :
    Semigroup.BrandtSemigroup G I ≃* ReesMatrixZero G I I (brandtSandwich G I) where
  toFun | .zero => .zero | .mk i g j => .mk i g j
  invFun | .zero => .zero | .mk i g j => .mk i g j
  left_inv x := by cases x <;> rfl
  right_inv y := by cases y <;> rfl
  map_mul' x y := by
    cases x with
    | zero => rfl
    | mk i g j => cases y with
      | zero => rfl
      | mk k h l =>
        by_cases hjk : j = k
        · subst hjk
          rw [Semigroup.BrandtSemigroup.mk_mul_mk_same]
          change ReesMatrixZero.mk i (g * h) l =
            ReesMatrixZero.mk i g j * ReesMatrixZero.mk j h l
          rw [ReesMatrixZero.mk_mul_mk_of_coe g h (1 : G)
            (by rw [brandtSandwich_self, WithZero.coe_one]), mul_one]
        · rw [Semigroup.BrandtSemigroup.mk_mul_mk_of_ne hjk]
          change (0 : ReesMatrixZero G I I (brandtSandwich G I)) =
            ReesMatrixZero.mk i g j * ReesMatrixZero.mk k h l
          rw [ReesMatrixZero.mk_mul_mk_of_zero g h (brandtSandwich_of_ne G I hjk)]

/-- Evaluation of `brandtMulEquivReesMatrixZero` at `0`. -/
@[simp]
theorem brandtMulEquivReesMatrixZero_zero (G : Type u) (I : Type v) [Monoid G] [DecidableEq I] :
    brandtMulEquivReesMatrixZero G I 0 = 0 := rfl

/-- Evaluation of `brandtMulEquivReesMatrixZero` at a nonzero entry `mk i g j`. -/
@[simp]
theorem brandtMulEquivReesMatrixZero_mk (G : Type u) (I : Type v) [Monoid G] [DecidableEq I]
    (i : I) (g : G) (j : I) :
    brandtMulEquivReesMatrixZero G I (.mk i g j) = .mk i g j := rfl

/-- Inverse evaluation of `brandtMulEquivReesMatrixZero` at `0`. -/
@[simp]
theorem brandtMulEquivReesMatrixZero_symm_zero (G : Type u) (I : Type v) [Monoid G]
    [DecidableEq I] : (brandtMulEquivReesMatrixZero G I).symm 0 = 0 := rfl

/-- Inverse evaluation of `brandtMulEquivReesMatrixZero` at a nonzero entry `mk i g j`. -/
@[simp]
theorem brandtMulEquivReesMatrixZero_symm_mk (G : Type u) (I : Type v) [Monoid G]
    [DecidableEq I] (i : I) (g : G) (j : I) :
    (brandtMulEquivReesMatrixZero G I).symm (.mk i g j) = .mk i g j := rfl

end SandwichAndBrandt

section ReesMatrixZeroStructure

variable {G : Type u} {I : Type v} {Λ : Type w} {P : Λ → I → WithZero G}

private lemma exists_left_mul_ne_zero_of_isZeroSimple {S : Type*} [SemigroupWithZero S]
    (hS : Semigroup.IsZeroSimple S) {x : S} (hx : x ≠ 0) : ∃ s : S, s * x ≠ 0 := by
  let I₁ : Set S := {z : S | ∀ s : S, s * z = 0}
  have hI₁ : Semigroup.IsTwoSidedIdeal I₁ :=
    ⟨fun t z hz s ↦ by rw [← mul_assoc, hz (s * t)],
      fun z t hz s ↦ by rw [← mul_assoc, hz s, zero_mul]⟩
  rcases hS.twoSidedIdeal_eq hI₁ ⟨0, fun _ ↦ mul_zero _⟩ with h0 | huniv
  · by_contra hnone
    push Not at hnone
    exact hx (Set.mem_singleton_iff.mp (h0 ▸ hnone))
  · obtain ⟨a, b, hab⟩ := hS.exists_mul_ne_zero
    exact False.elim (hab ((huniv.symm ▸ Set.mem_univ b : b ∈ I₁) a))

private lemma exists_right_mul_ne_zero_of_isZeroSimple {S : Type*} [SemigroupWithZero S]
    (hS : Semigroup.IsZeroSimple S) {x : S} (hx : x ≠ 0) : ∃ t : S, x * t ≠ 0 := by
  let I₂ : Set S := {z : S | ∀ t : S, z * t = 0}
  have hI₂ : Semigroup.IsTwoSidedIdeal I₂ :=
    ⟨fun s z hz t ↦ by rw [mul_assoc, hz t, mul_zero],
      fun z s hz t ↦ by rw [mul_assoc, hz (s * t)]⟩
  rcases hS.twoSidedIdeal_eq hI₂ ⟨0, fun _ ↦ zero_mul _⟩ with h0 | huniv
  · by_contra hnone
    push Not at hnone
    exact hx (Set.mem_singleton_iff.mp (h0 ▸ hnone))
  · obtain ⟨a, b, hab⟩ := hS.exists_mul_ne_zero
    exact False.elim (hab ((huniv.symm ▸ Set.mem_univ a : a ∈ I₂) b))

/-- A Rees $0$-matrix semigroup $\mathcal{M}^0(G; I, \Lambda; P)$ over a group $G$ and nonempty
index sets $I, \Lambda$ is $0$-simple if and only if $P$ is a regular sandwich matrix. -/
theorem isZeroSimple_reesMatrixZero_iff [Group G] [Nonempty I] [Nonempty Λ] :
    Semigroup.IsZeroSimple (ReesMatrixZero G I Λ P) ↔ IsRegularSandwichMatrix P := by
  refine ⟨fun hS ↦ ⟨fun l ↦ ?_, fun i ↦ ?_⟩, fun hP ↦ ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty I›
    obtain ⟨y, hy⟩ := exists_right_mul_ne_zero_of_isZeroSimple hS
      (ReesMatrixZero.mk_ne_zero (P := P) i₀ (1 : G) l)
    cases y with
    | zero => exact False.elim (hy (ReesMatrixZero.mul_zero _))
    | mk j _ _ => exact ⟨j, ReesMatrixZero.mk_mul_mk_ne_zero_iff.mp hy⟩
  · obtain ⟨l₀⟩ := ‹Nonempty Λ›
    obtain ⟨y, hy⟩ := exists_left_mul_ne_zero_of_isZeroSimple hS
      (ReesMatrixZero.mk_ne_zero (P := P) i (1 : G) l₀)
    cases y with
    | zero => exact False.elim (hy (ReesMatrixZero.zero_mul _))
    | mk _ _ m => exact ⟨m, ReesMatrixZero.mk_mul_mk_ne_zero_iff.mp hy⟩
  · obtain ⟨i₀⟩ := ‹Nonempty I›
    obtain ⟨l₀, hl₀⟩ := hP.exists_ne_zero_in_col i₀
    refine Semigroup.isZeroSimple_iff.mpr ⟨⟨.mk i₀ (1 : G) l₀, .mk i₀ (1 : G) l₀,
      ReesMatrixZero.mk_mul_mk_ne_zero_iff.mpr hl₀⟩, fun K hK ⟨w, hwK⟩ ↦ ?_⟩
    have h0K : (0 : ReesMatrixZero G I Λ P) ∈ K := by
      simpa only [ReesMatrixZero.zero_mul] using hK.mul_left 0 hwK
    by_cases hex : ∃ x ∈ K, x ≠ 0
    · obtain ⟨x, hxK, hx0⟩ := hex
      obtain ⟨i, g, l, rfl⟩ := ReesMatrixZero.exists_mk_of_ne_zero hx0
      obtain ⟨l₁, hl₁⟩ := hP.exists_ne_zero_in_col i
      obtain ⟨i₁, hi₁⟩ := hP.exists_ne_zero_in_row l
      obtain ⟨p₁, hp₁⟩ := (WithZero.ne_zero_iff_exists.mp hl₁).imp fun _ h ↦ h.symm
      obtain ⟨p₂, hp₂⟩ := (WithZero.ne_zero_iff_exists.mp hi₁).imp fun _ h ↦ h.symm
      refine Or.inr (Set.eq_univ_iff_forall.mpr fun y ↦ ?_)
      cases y with
      | zero => exact h0K
      | mk i' g' l' =>
        have h2 := hK.mul_right (hK.mul_left (.mk i' (g' * p₂⁻¹ * g⁻¹ * p₁⁻¹) l₁) hxK)
          (.mk i₁ (1 : G) l')
        rw [ReesMatrixZero.mk_mul_mk_of_coe _ _ p₁ hp₁,
          ReesMatrixZero.mk_mul_mk_of_coe _ _ p₂ hp₂] at h2
        simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h2
    · push Not at hex
      exact Or.inl (Set.Subset.antisymm (fun z hz ↦ Set.mem_singleton_iff.mpr (hex z hz))
        (Set.singleton_subset_iff.mpr h0K))

/-- Every Rees $0$-matrix semigroup over a group, nonempty index sets, and a regular sandwich
matrix is $0$-simple. -/
theorem isZeroSimple_reesMatrixZero [Group G] [Nonempty I] [Nonempty Λ]
    (hP : IsRegularSandwichMatrix P) : Semigroup.IsZeroSimple (ReesMatrixZero G I Λ P) :=
  isZeroSimple_reesMatrixZero_iff.mpr hP

/-- Characterization of idempotents in `ReesMatrixZero G I Λ P` over a group `G`. -/
theorem isIdempotentElem_reesMatrixZero_iff [Group G] {x : ReesMatrixZero G I Λ P} :
    IsIdempotentElem x ↔ x = 0 ∨ ∃ (i : I) (l : Λ) (p : G), P l i = p ∧ x = .mk i p⁻¹ l := by
  constructor
  · intro hx
    cases x with
    | zero => exact Or.inl rfl
    | mk i g l =>
      have hp_ne : P l i ≠ 0 := ReesMatrixZero.mk_mul_mk_ne_zero_iff.mp
        (by rw [hx.eq]; exact ReesMatrixZero.mk_ne_zero i g l)
      obtain ⟨p, hp⟩ := WithZero.ne_zero_iff_exists.mp hp_ne
      have hmul : (ReesMatrixZero.mk i (g * p * g) l : ReesMatrixZero G I Λ P) = .mk i g l := by
        rw [← ReesMatrixZero.mk_mul_mk_of_coe g g p hp.symm]; exact hx.eq
      have hg : g = p⁻¹ := eq_inv_of_mul_eq_one_left
        (mul_right_cancel ((ReesMatrixZero.mk_inj.mp hmul).2.1.trans (one_mul g).symm))
      exact Or.inr ⟨i, l, p, hp.symm, by rw [hg]⟩
  · rintro (rfl | ⟨i, l, p, hp, rfl⟩)
    · exact ReesMatrixZero.zero_mul 0
    · change ReesMatrixZero.mk i p⁻¹ l * .mk i p⁻¹ l = .mk i p⁻¹ l
      rw [ReesMatrixZero.mk_mul_mk_of_coe p⁻¹ p⁻¹ p hp, inv_mul_cancel, one_mul]

/-- Every nonzero idempotent in `ReesMatrixZero G I Λ P` over a group `G` is $0$-primitive. -/
theorem isZeroPrimitiveIdempotent_of_isIdempotentElem_reesMatrixZero [Group G]
    {e : ReesMatrixZero G I Λ P} (he : IsIdempotentElem e) (hne : e ≠ 0) :
    Semigroup.IsZeroPrimitiveIdempotent e := by
  rcases isIdempotentElem_reesMatrixZero_iff.mp he with rfl | ⟨i, l, p, hp, rfl⟩
  · exact False.elim (hne rfl)
  · refine Semigroup.isZeroPrimitiveIdempotent_iff.mpr ⟨he, hne, fun f hf hef hfe ↦ ?_⟩
    rcases isIdempotentElem_reesMatrixZero_iff.mp hf with rfl | ⟨j, m, q, hq, rfl⟩
    · exact Or.inl rfl
    · obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp
        (ReesMatrixZero.mk_mul_mk_ne_zero_iff.mp
          (by rw [hef]; exact ReesMatrixZero.mk_ne_zero j q⁻¹ m))
      have hij : i = j := (ReesMatrixZero.mk_inj.mp (by
        rw [← ReesMatrixZero.mk_mul_mk_of_coe p⁻¹ q⁻¹ r hr.symm]; exact hef)).1
      obtain ⟨s, hs⟩ := WithZero.ne_zero_iff_exists.mp
        (ReesMatrixZero.mk_mul_mk_ne_zero_iff.mp
          (by rw [hfe]; exact ReesMatrixZero.mk_ne_zero j q⁻¹ m))
      have hml : m = l := (ReesMatrixZero.mk_inj.mp (by
        rw [← ReesMatrixZero.mk_mul_mk_of_coe q⁻¹ p⁻¹ s hs.symm]; exact hfe)).2.2.symm
      subst hij hml
      have : p = q := WithZero.coe_inj.mp (hp.symm.trans hq)
      subst this; exact Or.inr rfl

/-- Every entry `P l i = (p : WithZero G)` produces a canonical $0$-primitive idempotent
`(i, p⁻¹, l)` in `ReesMatrixZero G I Λ P`. -/
theorem isZeroPrimitiveIdempotent_reesMatrixZero [Group G] (i : I) (l : Λ) (p : G)
    (hp : P l i = p) :
    Semigroup.IsZeroPrimitiveIdempotent (ReesMatrixZero.mk i p⁻¹ l : ReesMatrixZero G I Λ P) :=
  isZeroPrimitiveIdempotent_of_isIdempotentElem_reesMatrixZero
    (isIdempotentElem_reesMatrixZero_iff.mpr (Or.inr ⟨i, l, p, hp, rfl⟩))
    (ReesMatrixZero.mk_ne_zero i p⁻¹ l)

/-- Every regular Rees $0$-matrix semigroup over a group with a nonempty index set has a
$0$-primitive idempotent. -/
theorem exists_isZeroPrimitiveIdempotent_reesMatrixZero [Group G] [Nonempty I]
    (hP : IsRegularSandwichMatrix P) :
    ∃ e : ReesMatrixZero G I Λ P, Semigroup.IsZeroPrimitiveIdempotent e := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨l, hl⟩ := hP.exists_ne_zero_in_col i
  obtain ⟨p, hp⟩ := WithZero.ne_zero_iff_exists.mp hl
  exact ⟨.mk i p⁻¹ l, isZeroPrimitiveIdempotent_reesMatrixZero i l p hp.symm⟩

/-- Every regular Rees $0$-matrix semigroup over a group is a regular semigroup. -/
theorem isRegular_reesMatrixZero [Group G] (hP : IsRegularSandwichMatrix P) :
    Semigroup.IsRegular (ReesMatrixZero G I Λ P) := fun x ↦ by
  cases x with
  | zero =>
    exact ⟨0, by
      change (0 : ReesMatrixZero G I Λ P) * 0 * 0 = 0
      rw [ReesMatrixZero.zero_mul, ReesMatrixZero.zero_mul]⟩
  | mk i g l =>
    obtain ⟨l₁, hl₁⟩ := hP.exists_ne_zero_in_col i
    obtain ⟨j₁, hj₁⟩ := hP.exists_ne_zero_in_row l
    obtain ⟨p₁, hp₁⟩ := WithZero.ne_zero_iff_exists.mp hl₁
    obtain ⟨p₂, hp₂⟩ := WithZero.ne_zero_iff_exists.mp hj₁
    refine ⟨ReesMatrixZero.mk j₁ (p₂⁻¹ * g⁻¹ * p₁⁻¹) l₁, ?_⟩
    change ReesMatrixZero.mk i g l * .mk _ (p₂⁻¹ * g⁻¹ * p₁⁻¹) _ * .mk i g l = .mk i g l
    rw [ReesMatrixZero.mk_mul_mk_of_coe g (p₂⁻¹ * g⁻¹ * p₁⁻¹) p₂ hp₂.symm,
      ReesMatrixZero.mk_mul_mk_of_coe (g * p₂ * (p₂⁻¹ * g⁻¹ * p₁⁻¹)) g p₁ hp₁.symm]
    simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]

end ReesMatrixZeroStructure

/-! ### 2. The Rees–Suschkewitsch Theorem -/

section ReesSuschkewitsch

/-- Principal-factor property of any $0$-simple semigroup with zero: for every $x \ne 0$ and
every $y \in S$, there exist $a, b \in S$ with $a x b = y$. -/
theorem forall_exists_mul_eq_of_isZeroSimple {S : Type*} [SemigroupWithZero S]
    (hS : Semigroup.IsZeroSimple S) :
    ∀ ⦃x : S⦄, x ≠ 0 → ∀ y : S, ∃ a b : S, a * x * b = y := by
  intro x hx y
  obtain ⟨s, hsx⟩ := exists_left_mul_ne_zero_of_isZeroSimple hS hx
  obtain ⟨t, hsxt⟩ := exists_right_mul_ne_zero_of_isZeroSimple hS hsx
  let J : Set S := {z : S | ∃ a b : S, a * x * b = z}
  have hJ : Semigroup.IsTwoSidedIdeal J :=
    ⟨fun u z ⟨a, b, hab⟩ ↦ ⟨u * a, b, by rw [← hab]; simp only [mul_assoc]⟩,
      fun z u ⟨a, b, hab⟩ ↦ ⟨a, b * u, by rw [← hab]; simp only [mul_assoc]⟩⟩
  rcases hS.twoSidedIdeal_eq hJ ⟨s * x * t, s, t, rfl⟩ with h0 | huniv
  · exact False.elim (hsxt (Set.mem_singleton_iff.mp (h0 ▸ (⟨s, t, rfl⟩ : s * x * t ∈ J))))
  · have hy : y ∈ J := huniv.symm ▸ Set.mem_univ y
    exact hy

private lemma ppow_mul_mul_ppow_eq {S : Type*} [Semigroup S] (a x b : S) (h : a * x * b = x)
    (k : ℕ+) : Semigroup.ppow a k * x * Semigroup.ppow b k = x := by
  induction k using PNat.recOn with
  | one => simpa only [Semigroup.ppow_one] using h
  | succ m ih =>
    rw [Semigroup.ppow_succ, show Semigroup.ppow b (m + 1) = b * Semigroup.ppow b m by
      rw [add_comm, Semigroup.ppow_add, Semigroup.ppow_one]]
    calc (Semigroup.ppow a m * a) * x * (b * Semigroup.ppow b m)
        = Semigroup.ppow a m * (a * x * b) * Semigroup.ppow b m := by simp only [mul_assoc]
      _ = x := by rw [h, ih]

/-- Every finite $0$-simple semigroup possesses at least one $0$-primitive idempotent. -/
theorem exists_isZeroPrimitiveIdempotent_of_finite_isZeroSimple {S : Type*}
    [SemigroupWithZero S] [Finite S] (hS : Semigroup.IsZeroSimple S) :
    ∃ e : S, Semigroup.IsZeroPrimitiveIdempotent e := by
  obtain ⟨u, v, huv⟩ := hS.exists_mul_ne_zero
  have hu0 : u ≠ 0 := fun h ↦ huv (by rw [h, zero_mul])
  obtain ⟨a, b, hab⟩ := forall_exists_mul_eq_of_isZeroSimple hS hu0 u
  obtain ⟨k, hk_idem⟩ := (Semigroup.IsPeriodic.of_finite S).exists_isIdempotentElem_ppow a
  have hk_ne : Semigroup.ppow a k ≠ 0 := fun h0 ↦ hu0 (by
    have hmul := ppow_mul_mul_ppow_eq a u b hab k
    rw [h0, zero_mul, zero_mul] at hmul
    exact hmul.symm)
  have _ : Finite (Semigroup.IdempotentPoset S) :=
    Finite.of_injective Semigroup.IdempotentPoset.val fun x y h ↦ by
      cases x; cases y; cases h; rfl
  let E₀ : Set (Semigroup.IdempotentPoset S) := {e | e.val ≠ 0}
  obtain ⟨e₀, he₀_min⟩ :=
    (Set.toFinite E₀).isPWO.exists_minimal ⟨⟨Semigroup.ppow a k, hk_idem⟩, hk_ne⟩
  refine ⟨e₀.val, Semigroup.isZeroPrimitiveIdempotent_iff.mpr
    ⟨e₀.isIdempotent, he₀_min.prop, fun f hf hef hfe ↦ ?_⟩⟩
  by_cases hf0 : f = 0
  · exact Or.inl hf0
  · let fp : Semigroup.IdempotentPoset S := ⟨f, hf⟩
    have hle : fp ≤ e₀ := Semigroup.IdempotentPoset.le_iff.mpr ⟨hfe, hef⟩
    exact Or.inr (congrArg Semigroup.IdempotentPoset.val
      (he₀_min.eq_of_ge (hf0 : fp ∈ E₀) hle).symm)

section CompletelyZeroSimpleInternals

private abbrev czsGroup {S : Type u} [SemigroupWithZero S] (e₀ : S) : Type u :=
  {g : S // e₀ * g = g ∧ g * e₀ = g ∧ g ≠ 0}

private lemma czsGroup_inv_exists {S : Type u} [SemigroupWithZero S]
    (hS : Semigroup.IsZeroSimple S) {e₀ : S} (he₀ : Semigroup.IsZeroPrimitiveIdempotent e₀)
    (x : czsGroup e₀) : ∃ y : czsGroup e₀, x.1 * y.1 = e₀ ∧ y.1 * x.1 = e₀ := by
  obtain ⟨a, b, hab⟩ := forall_exists_mul_eq_of_isZeroSimple hS x.2.2.2 e₀
  let u : S := e₀ * a * e₀
  let v : S := e₀ * b * e₀
  have huxv : u * x.1 * v = e₀ := by
    calc (e₀ * a * e₀) * x.1 * (e₀ * b * e₀)
        = e₀ * (a * (e₀ * x.1 * e₀) * b) * e₀ := by simp only [mul_assoc]
      _ = e₀ := by rw [x.2.1, x.2.2.1, hab, he₀.isIdempotentElem.eq, he₀.isIdempotentElem.eq]
  have hu0 : u ≠ 0 := fun h ↦ he₀.ne_zero (by rw [← huxv, h, zero_mul, zero_mul])
  have hv0 : v ≠ 0 := fun h ↦ he₀.ne_zero (by rw [← huxv, h, mul_zero])
  have hue : u * e₀ = u := by simp only [u, mul_assoc, he₀.isIdempotentElem.eq]
  have heu : e₀ * u = u := by simp only [u, ← mul_assoc, he₀.isIdempotentElem.eq]
  have hev : e₀ * v = v := by simp only [v, ← mul_assoc, he₀.isIdempotentElem.eq]
  have hve : v * e₀ = v := by simp only [v, mul_assoc, he₀.isIdempotentElem.eq]
  have hf_idem : IsIdempotentElem (x.1 * (v * u)) := by
    change (x.1 * (v * u)) * (x.1 * (v * u)) = x.1 * (v * u)
    calc x.1 * (v * u) * (x.1 * (v * u))
        = x.1 * v * (u * x.1 * v) * u := by simp only [mul_assoc]
      _ = x.1 * (v * u) := by rw [huxv]; simp only [mul_assoc, hve]
  have hf_ne : x.1 * (v * u) ≠ 0 := fun h ↦ hu0 (by
    calc u = (u * x.1 * v) * u := by rw [huxv, heu]
      _ = u * (x.1 * (v * u)) := by simp only [mul_assoc]
      _ = 0 := by rw [h, mul_zero])
  have hf_eq : x.1 * (v * u) = e₀ := (he₀.eq_zero_or_eq hf_idem (by rw [← mul_assoc, x.2.1])
    (by simp only [mul_assoc, hue])).resolve_left hf_ne
  have hg_idem : IsIdempotentElem ((v * u) * x.1) := by
    change (v * u * x.1) * (v * u * x.1) = v * u * x.1
    calc (v * u * x.1) * (v * u * x.1) = v * (u * x.1 * v) * u * x.1 := by simp only [mul_assoc]
      _ = v * u * x.1 := by rw [huxv, hve]
  have hg_ne : (v * u) * x.1 ≠ 0 := fun h ↦ hv0 (by
    calc v = v * (u * x.1 * v) := by rw [huxv, hve]
      _ = (v * u * x.1) * v := by simp only [mul_assoc]
      _ = 0 := by rw [h, zero_mul])
  have hg_eq : (v * u) * x.1 = e₀ := (he₀.eq_zero_or_eq hg_idem
    (by simp only [← mul_assoc, hev]) (by rw [mul_assoc, x.2.2.1])).resolve_left hg_ne
  exact ⟨⟨v * u, by rw [← mul_assoc, hev], by rw [mul_assoc, hue],
    fun h ↦ he₀.ne_zero (by rw [← hf_eq, h, mul_zero])⟩, hf_eq, hg_eq⟩

@[instance_reducible] private noncomputable def czsGroupInst {S : Type u} [SemigroupWithZero S]
    (hS : Semigroup.IsZeroSimple S) {e₀ : S} (he₀ : Semigroup.IsZeroPrimitiveIdempotent e₀) :
    Group (czsGroup e₀) :=
  let invOf : ∀ x : czsGroup e₀, {y : czsGroup e₀ // x.1 * y.1 = e₀ ∧ y.1 * x.1 = e₀} :=
    fun x ↦ ⟨Classical.choose (czsGroup_inv_exists hS he₀ x),
      Classical.choose_spec (czsGroup_inv_exists hS he₀ x)⟩
  { mul := fun x y ↦ ⟨x.1 * y.1, by rw [← mul_assoc, x.2.1], by rw [mul_assoc, y.2.2.1], fun hxy ↦
      y.2.2.2 (by calc y.1 = ((invOf x).1.1 * x.1) * y.1 := by rw [(invOf x).2.2, y.2.1]
        _ = 0 := by rw [mul_assoc, hxy, mul_zero])⟩
    mul_assoc := fun a b c ↦ Subtype.ext (mul_assoc a.1 b.1 c.1)
    one := ⟨e₀, he₀.isIdempotentElem.eq, he₀.isIdempotentElem.eq, he₀.ne_zero⟩
    one_mul := fun x ↦ Subtype.ext x.2.1
    mul_one := fun x ↦ Subtype.ext x.2.2.1
    inv := fun x ↦ (invOf x).1
    inv_mul_cancel := fun x ↦ Subtype.ext (invOf x).2.2 }

private lemma czsGroup_mul_eq_comm {S : Type u} [SemigroupWithZero S]
    (hS : Semigroup.IsZeroSimple S) {e₀ : S} (he₀ : Semigroup.IsZeroPrimitiveIdempotent e₀)
    {c d : S} (hc₁ : e₀ * c = c) (hc₂ : c * e₀ = c)
    (hd₁ : e₀ * d = d) (hd₂ : d * e₀ = d) (hcd : c * d = e₀) :
    d * c = e₀ := by
  let _ : Group (czsGroup e₀) := czsGroupInst hS he₀
  let c' : czsGroup e₀ :=
    ⟨c, hc₁, hc₂, fun h ↦ he₀.ne_zero (by rw [← hcd, h, zero_mul])⟩
  let d' : czsGroup e₀ :=
    ⟨d, hd₁, hd₂, fun h ↦ he₀.ne_zero (by rw [← hcd, h, mul_zero])⟩
  have hprod : c' * d' = 1 := Subtype.ext hcd
  exact congrArg Subtype.val ((mul_eq_one_iff_inv_eq.mp hprod).symm ▸ inv_mul_cancel c')

private lemma czs_regular {S : Type*} [SemigroupWithZero S] (hS : Semigroup.IsZeroSimple S)
    {e₀ : S} (he₀ : Semigroup.IsZeroPrimitiveIdempotent e₀) : Semigroup.IsRegular S := by
  intro x
  by_cases hx : x = 0
  · subst hx; exact ⟨0, by change (0 : S) * 0 * 0 = 0; rw [zero_mul, zero_mul]⟩
  · have he₀_mul : ∀ t : S, e₀ * (e₀ * t) = e₀ * t :=
      fun t ↦ by rw [← mul_assoc, he₀.isIdempotentElem.eq]
    obtain ⟨a, b, hab⟩ := forall_exists_mul_eq_of_isZeroSimple hS he₀.ne_zero x
    obtain ⟨u, v, huv⟩ := forall_exists_mul_eq_of_isZeroSimple hS hx e₀
    have hcd : (e₀ * u * a * e₀) * (e₀ * b * v * e₀) = e₀ := by
      calc (e₀ * u * a * e₀) * (e₀ * b * v * e₀)
          = e₀ * (u * (a * (e₀ * e₀) * b) * v) * e₀ := by simp only [mul_assoc]
        _ = e₀ := by rw [he₀.isIdempotentElem.eq, hab, huv, he₀.isIdempotentElem.eq,
            he₀.isIdempotentElem.eq]
    have hdc : (e₀ * b * v * e₀) * (e₀ * u * a * e₀) = e₀ :=
      czsGroup_mul_eq_comm hS he₀
        (by simp only [← mul_assoc, he₀.isIdempotentElem.eq])
        (by simp only [mul_assoc, he₀.isIdempotentElem.eq])
        (by simp only [← mul_assoc, he₀.isIdempotentElem.eq])
        (by simp only [mul_assoc, he₀.isIdempotentElem.eq]) hcd
    refine ⟨v * e₀ * u, ?_⟩
    calc x * (v * e₀ * u) * x = a * ((e₀ * b * v * e₀) * (e₀ * u * a * e₀)) * b := by
          rw [← hab]; simp only [mul_assoc, he₀_mul]
      _ = x := by rw [hdc, hab]

private lemma czs_exists_conn_idem {S : Type*} [SemigroupWithZero S] (hS : Semigroup.IsZeroSimple S)
    {e₀ : S} (he₀ : Semigroup.IsZeroPrimitiveIdempotent e₀) {f : S} (hf : IsIdempotentElem f)
    (hf0 : f ≠ 0) :
    ∃ p q : S, p * q = f ∧ q * p = e₀ ∧ f * p = p ∧ p * e₀ = p ∧ e₀ * q = q ∧ q * f = q := by
  have he₀_mul : ∀ t : S, e₀ * (e₀ * t) = e₀ * t :=
    fun t ↦ by rw [← mul_assoc, he₀.isIdempotentElem.eq]
  obtain ⟨a, b, hab⟩ := forall_exists_mul_eq_of_isZeroSimple hS he₀.ne_zero f
  obtain ⟨u, v, huv⟩ := forall_exists_mul_eq_of_isZeroSimple hS hf0 e₀
  let p : S := f * a * e₀
  let q₀ : S := e₀ * b * f
  have hpq₀ : p * q₀ = f := by
    calc (f * a * e₀) * (e₀ * b * f) = f * (a * (e₀ * e₀) * b) * f := by simp only [mul_assoc]
      _ = f := by rw [he₀.isIdempotentElem.eq, hab, hf.eq, hf.eq]
  have hfp : f * p = p := by simp only [p, ← mul_assoc, hf.eq]
  have hpe : p * e₀ = p := by simp only [p, mul_assoc, he₀.isIdempotentElem.eq]
  have heq₀ : e₀ * q₀ = q₀ := by simp only [q₀, ← mul_assoc, he₀.isIdempotentElem.eq]
  have hcd : (e₀ * u * p) * (q₀ * v * e₀) = e₀ := by
    calc (e₀ * u * p) * (q₀ * v * e₀) = e₀ * (u * (p * q₀) * v) * e₀ := by simp only [mul_assoc]
      _ = e₀ := by rw [hpq₀, huv, he₀.isIdempotentElem.eq, he₀.isIdempotentElem.eq]
  have hdc : (q₀ * v * e₀) * (e₀ * u * p) = e₀ :=
    czsGroup_mul_eq_comm hS he₀
      (by simp only [← mul_assoc, he₀.isIdempotentElem.eq])
      (by simp only [mul_assoc, hpe])
      (by simp only [← mul_assoc, heq₀])
      (by simp only [mul_assoc, he₀.isIdempotentElem.eq]) hcd
  refine ⟨p, q₀ * v * e₀ * u * f, ?_, ?_, hfp, hpe,
    by simp only [← mul_assoc, heq₀], by simp only [mul_assoc, hf.eq]⟩
  · calc p * (q₀ * v * e₀ * u * f) = p * ((q₀ * v * e₀) * (e₀ * u * p)) * q₀ := by
          simp only [mul_assoc, hpq₀, he₀_mul]
      _ = f := by rw [hdc, hpe, hpq₀]
  · calc (q₀ * v * e₀ * u * f) * p = (q₀ * v * e₀) * (e₀ * u * p) := by
          simp only [mul_assoc, hfp, he₀_mul]
      _ = e₀ := hdc

/-- Every nonzero idempotent in a completely $0$-simple semigroup is $0$-primitive. -/
theorem isZeroPrimitiveIdempotent_of_isZeroSimple_of_ne_zero {S : Type*} [SemigroupWithZero S]
    (hS : Semigroup.IsZeroSimple S) {e₀ : S} (he₀ : Semigroup.IsZeroPrimitiveIdempotent e₀)
    {f : S} (hf : IsIdempotentElem f) (hf0 : f ≠ 0) :
    Semigroup.IsZeroPrimitiveIdempotent f := by
  obtain ⟨p, q, hpq, _, _, hpe, heq, _⟩ := czs_exists_conn_idem hS he₀ hf hf0
  refine Semigroup.isZeroPrimitiveIdempotent_iff.mpr ⟨hf, hf0, fun g hg hfg hgf ↦ ?_⟩
  by_cases hg0 : g = 0
  · exact Or.inl hg0
  · refine Or.inr ?_
    have hh_idem : IsIdempotentElem (q * g * p) := by
      change (q * g * p) * (q * g * p) = q * g * p
      calc (q * g * p) * (q * g * p) = q * g * (p * q) * g * p := by simp only [mul_assoc]
        _ = q * g * p := by rw [hpq]; simp only [mul_assoc, hgf, hg.eq]
    have hxh : p * (q * g * p) * q = g := by
      calc p * (q * g * p) * q = (p * q) * g * (p * q) := by simp only [mul_assoc]
        _ = g := by rw [hpq, hfg, hgf]
    have hh_eq : q * g * p = e₀ := (he₀.eq_zero_or_eq hh_idem
      (by simp only [← mul_assoc, heq]) (by simp only [mul_assoc, hpe])).resolve_left
      (fun h0 ↦ hg0 (by rw [← hxh, h0, mul_zero, zero_mul]))
    calc g = p * e₀ * q := by rw [← hh_eq, hxh]
      _ = f := by rw [hpe, hpq]

private lemma greenR_nonzero_rep {S : Type*} [SemigroupWithZero S] (hS : Semigroup.IsZeroSimple S)
    {e₀ : S} (he₀ : Semigroup.IsZeroPrimitiveIdempotent e₀) {x : S} (hx : x ≠ 0) :
    ∃ r u : S, r ≠ 0 ∧ Semigroup.GreenR x r ∧ r * e₀ = r ∧ e₀ * u = u ∧ u * r = e₀ := by
  obtain ⟨y, hy⟩ := czs_regular hS he₀ x
  have hfx : (x * y) * x = x := hy.eq
  have hf0 : x * y ≠ 0 := fun h ↦ hx (by rw [← hfx, h, zero_mul])
  obtain ⟨p, q, hpq, hqp, hfp, hpe, heq, _⟩ :=
    czs_exists_conn_idem hS he₀ hy.isIdempotentElem_mul_right hf0
  refine ⟨p, q, fun h ↦ hf0 (by rw [← hpq, h, zero_mul]), Semigroup.greenR_iff.mpr
    ⟨Semigroup.greenRLE_iff.mpr ⟨((q * x : S) : WithOne S),
        by rw [← WithOne.coe_mul, ← mul_assoc, hpq, hfx]⟩,
      Semigroup.greenRLE_iff.mpr ⟨((y * p : S) : WithOne S),
        by rw [← WithOne.coe_mul, ← mul_assoc]; exact congrArg WithOne.coe hfp⟩⟩, hpe, heq, hqp⟩

private lemma greenL_nonzero_rep {S : Type*} [SemigroupWithZero S] (hS : Semigroup.IsZeroSimple S)
    {e₀ : S} (he₀ : Semigroup.IsZeroPrimitiveIdempotent e₀) {x : S} (hx : x ≠ 0) :
    ∃ q v : S, q ≠ 0 ∧ Semigroup.GreenL x q ∧ e₀ * q = q ∧ v * e₀ = v ∧ q * v = e₀ := by
  obtain ⟨y, hy⟩ := czs_regular hS he₀ x
  have hxf : x * (y * x) = x := by rw [← mul_assoc]; exact hy.eq
  have hf0 : y * x ≠ 0 := fun h ↦ hx (by rw [← hxf, h, mul_zero])
  obtain ⟨p, q, hpq, hqp, _, hpe, heq, hqf⟩ :=
    czs_exists_conn_idem hS he₀ hy.isIdempotentElem_mul_left hf0
  refine ⟨q, p, fun h ↦ hf0 (by rw [← hpq, h, mul_zero]), Semigroup.greenL_iff.mpr
    ⟨Semigroup.greenLLE_iff.mpr ⟨((x * p : S) : WithOne S),
        by rw [← WithOne.coe_mul, mul_assoc, hpq, hxf]⟩,
      Semigroup.greenLLE_iff.mpr ⟨((q * y : S) : WithOne S),
        by rw [← WithOne.coe_mul, mul_assoc]; exact congrArg WithOne.coe hqf⟩⟩, heq, hpe, hqp⟩

private lemma greenR_exists_mul {S : Type*} [SemigroupWithZero S] (hS : Semigroup.IsZeroSimple S)
    {e₀ : S} (he₀ : Semigroup.IsZeroPrimitiveIdempotent e₀) {a b : S} (hab : Semigroup.GreenR a b) :
    ∃ s : S, b * s = a := by
  rcases Semigroup.greenRLE_iff.mp hab.1 with ⟨u, hu⟩
  cases u with
  | one =>
    rw [mul_one, WithOne.coe_inj] at hu
    obtain ⟨y, hy⟩ := czs_regular hS he₀ b
    exact ⟨y * b, by rw [← mul_assoc, hy.eq, hu]⟩
  | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact ⟨s, hu⟩

private lemma greenL_exists_mul {S : Type*} [SemigroupWithZero S] (hS : Semigroup.IsZeroSimple S)
    {e₀ : S} (he₀ : Semigroup.IsZeroPrimitiveIdempotent e₀) {a b : S} (hab : Semigroup.GreenL a b) :
    ∃ s : S, s * b = a := by
  rcases Semigroup.greenLLE_iff.mp hab.1 with ⟨u, hu⟩
  cases u with
  | one =>
    rw [one_mul, WithOne.coe_inj] at hu
    obtain ⟨y, hy⟩ := czs_regular hS he₀ b
    exact ⟨b * y, by rw [hy.eq, hu]⟩
  | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact ⟨s, hu⟩

private noncomputable def reesSuschkewitschEquiv {S : Type u} [SemigroupWithZero S]
    (hS : Semigroup.IsZeroSimple S) {e₀ : S} (he₀ : Semigroup.IsZeroPrimitiveIdempotent e₀) :
    Σ (G I Λ : Type u) (_ : Group G) (P : Λ → I → WithZero G),
      {φ : S ≃* ReesMatrixZero G I Λ P //
        Nonempty I ∧ Nonempty Λ ∧ IsRegularSandwichMatrix P ∧ φ 0 = 0} := by
  classical
  let _ : Group (czsGroup e₀) := czsGroupInst hS he₀
  -- Step 1: Index sets I and Λ from Green's R- and L-classes of S \ {0}, with normalized reps.
  let NZ := {a : S // a ≠ 0}
  let rSetoid : Setoid NZ :=
    { r := fun a b ↦ Semigroup.GreenR a.1 b.1
      iseqv := ⟨fun a ↦ Semigroup.GreenR.refl a.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
  let lSetoid : Setoid NZ :=
    { r := fun a b ↦ Semigroup.GreenL a.1 b.1
      iseqv := ⟨fun a ↦ Semigroup.GreenL.refl a.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
  let I : Type u := Quotient rSetoid
  let Λ : Type u := Quotient lSetoid
  choose rRep uRep hr_spec using fun i : I ↦ greenR_nonzero_rep hS he₀ (Quotient.out i).2
  choose qRep vRep hq_spec using fun l : Λ ↦ greenL_nonzero_rep hS he₀ (Quotient.out l).2
  have hr_mul : ∀ {z : S} (hz : z ≠ 0),
      ∃ a : S, rRep (Quotient.mk rSetoid ⟨z, hz⟩) * a = z := fun {z} hz ↦
    greenR_exists_mul hS he₀
      ((Quotient.exact (Quotient.out_eq (Quotient.mk rSetoid ⟨z, hz⟩)).symm).trans
        (hr_spec _).2.1)
  have hq_mul : ∀ {z : S} (hz : z ≠ 0),
      ∃ b : S, b * qRep (Quotient.mk lSetoid ⟨z, hz⟩) = z := fun {z} hz ↦
    greenL_exists_mul hS he₀
      ((Quotient.exact (Quotient.out_eq (Quotient.mk lSetoid ⟨z, hz⟩)).symm).trans
        (hq_spec _).2.1)
  -- Step 2: Sandwich matrix P(λ, i) = q_λ * r_i inside (czsGroup e₀)^0 and the forward map ψ.
  let P : Λ → I → WithZero (czsGroup e₀) := fun l i ↦
    if h : qRep l * rRep i = 0 then 0
    else WithZero.coe (⟨qRep l * rRep i, by rw [← mul_assoc, (hq_spec l).2.2.1],
      by rw [mul_assoc, (hr_spec i).2.2.1], h⟩ : czsGroup e₀)
  let ψ : ReesMatrixZero (czsGroup e₀) I Λ P →ₙ* S :=
    { toFun := fun | .zero => 0 | .mk i g l => rRep i * g.1 * qRep l
      map_mul' := fun x y ↦ by
        cases x with
        | zero => exact (zero_mul _).symm
        | mk i g l => cases y with
          | zero => exact (mul_zero _).symm
          | mk j h m =>
            by_cases hP : qRep l * rRep j = 0
            · rw [ReesMatrixZero.mk_mul_mk_of_zero g h (by simp only [P, hP, ↓reduceDIte])]
              change (0 : S) = (rRep i * g.1 * qRep l) * (rRep j * h.1 * qRep m)
              calc (0 : S) = rRep i * g.1 * (qRep l * rRep j) * h.1 * qRep m := by
                    rw [hP, mul_zero, zero_mul, zero_mul]
                _ = (rRep i * g.1 * qRep l) * (rRep j * h.1 * qRep m) := by simp only [mul_assoc]
            · let p : czsGroup e₀ := ⟨qRep l * rRep j, by rw [← mul_assoc, (hq_spec l).2.2.1],
                by rw [mul_assoc, (hr_spec j).2.2.1], hP⟩
              rw [ReesMatrixZero.mk_mul_mk_of_coe g h p (by simp only [P, hP, ↓reduceDIte]; rfl)]
              change rRep i * (g.1 * (qRep l * rRep j) * h.1) * qRep m =
                (rRep i * g.1 * qRep l) * (rRep j * h.1 * qRep m)
              simp only [mul_assoc] }
  -- Step 3: Coordinate recovery identity u_i * ψ(i, g, l) * v_l = g and Green-class tracking.
  have hmid : ∀ (i : I) (g : czsGroup e₀) (l : Λ), uRep i * ψ (.mk i g l) * vRep l = g.1 :=
    fun i g l ↦ by
      change uRep i * (rRep i * g.1 * qRep l) * vRep l = g.1
      calc uRep i * (rRep i * g.1 * qRep l) * vRep l
          = (uRep i * rRep i) * g.1 * (qRep l * vRep l) := by simp only [mul_assoc]
        _ = g.1 := by rw [(hr_spec i).2.2.2.2, (hq_spec l).2.2.2.2, g.2.1, g.2.2.1]
  have hψ_ne : ∀ (i : I) (g : czsGroup e₀) (l : Λ), ψ (.mk i g l) ≠ 0 := fun i g l h0 ↦
    g.2.2.2 (by rw [← hmid i g l, h0, mul_zero, zero_mul])
  have hψ_R : ∀ i g l, Semigroup.GreenR (ψ (.mk i g l)) (rRep i) := fun i g l ↦
    Semigroup.greenR_iff.mpr
      ⟨Semigroup.greenRLE_iff.mpr ⟨((g.1 * qRep l : S) : WithOne S),
          by rw [← WithOne.coe_mul, ← mul_assoc]; rfl⟩,
        Semigroup.greenRLE_iff.mpr ⟨((vRep l * g⁻¹.1 : S) : WithOne S), by
          change ((rRep i * g.1 * qRep l : S) : WithOne S) * ((vRep l * g⁻¹.1 : S) : WithOne S) =
            (rRep i : WithOne S)
          rw [← WithOne.coe_mul, WithOne.coe_inj]
          calc rRep i * g.1 * qRep l * (vRep l * g⁻¹.1)
              = rRep i * (g.1 * (qRep l * vRep l) * g⁻¹.1) := by simp only [mul_assoc]
            _ = rRep i * (g * g⁻¹).1 := by rw [(hq_spec l).2.2.2.2, g.2.2.1]; rfl
            _ = rRep i := by rw [mul_inv_cancel]; exact (hr_spec i).2.2.1⟩⟩
  have hψ_L : ∀ i g l, Semigroup.GreenL (ψ (.mk i g l)) (qRep l) := fun i g l ↦
    Semigroup.greenL_iff.mpr
      ⟨Semigroup.greenLLE_iff.mpr ⟨((rRep i * g.1 : S) : WithOne S),
          by rw [← WithOne.coe_mul]; rfl⟩,
        Semigroup.greenLLE_iff.mpr ⟨((g⁻¹.1 * uRep i : S) : WithOne S), by
          change ((g⁻¹.1 * uRep i : S) : WithOne S) * ((rRep i * g.1 * qRep l : S) : WithOne S) =
            (qRep l : WithOne S)
          rw [← WithOne.coe_mul, WithOne.coe_inj]
          calc (g⁻¹.1 * uRep i) * (rRep i * g.1 * qRep l)
              = (g⁻¹.1 * (uRep i * rRep i) * g.1) * qRep l := by simp only [mul_assoc]
            _ = (g⁻¹ * g).1 * qRep l := by rw [(hr_spec i).2.2.2.2, g⁻¹.2.2.1]; rfl
            _ = qRep l := by rw [inv_mul_cancel]; exact (hq_spec l).2.2.1⟩⟩
  -- Step 4: Bijectivity of ψ.
  have hinj : Function.Injective ψ := fun x y hxy ↦ by
    cases x with
    | zero => cases y with | zero => rfl | mk j h m => exact False.elim (hψ_ne j h m hxy.symm)
    | mk i g l => cases y with
      | zero => exact False.elim (hψ_ne i g l hxy)
      | mk j h m =>
        have hRij : Semigroup.GreenR (rRep i) (rRep j) :=
          (hψ_R i g l).symm.trans (by rw [hxy]; exact hψ_R j h m)
        have hij : i = j := by
          rw [← Quotient.out_eq i, ← Quotient.out_eq j]
          exact Quotient.sound (((hr_spec i).2.1.trans hRij).trans (hr_spec j).2.1.symm)
        have hLlm : Semigroup.GreenL (qRep l) (qRep m) :=
          (hψ_L i g l).symm.trans (by rw [hxy]; exact hψ_L j h m)
        have hlm : l = m := by
          rw [← Quotient.out_eq l, ← Quotient.out_eq m]
          exact Quotient.sound (((hq_spec l).2.1.trans hLlm).trans (hq_spec m).2.1.symm)
        subst hij hlm
        have : g = h := Subtype.ext ((hmid i g l).symm.trans (by rw [hxy, hmid i h l]))
        subst this; rfl
  have hsurj : Function.Surjective ψ := fun x ↦ by
    by_cases hx : x = 0
    · exact ⟨.zero, hx.symm⟩
    · let i : I := Quotient.mk rSetoid ⟨x, hx⟩
      let l : Λ := Quotient.mk lSetoid ⟨x, hx⟩
      obtain ⟨a, ha⟩ := hr_mul hx
      obtain ⟨b, hb⟩ := hq_mul hx
      change rRep i * a = x at ha
      change b * qRep l = x at hb
      have hrgq : rRep i * (uRep i * x * vRep l) * qRep l = x := by
        calc rRep i * (uRep i * x * vRep l) * qRep l
            = rRep i * (uRep i * rRep i) * a * (vRep l * qRep l) := by
              rw [← ha]; simp only [mul_assoc]
          _ = (b * (qRep l * vRep l)) * qRep l := by
              rw [(hr_spec i).2.2.2.2, (hr_spec i).2.2.1, ha, ← hb]; simp only [mul_assoc]
          _ = x := by rw [(hq_spec l).2.2.2.2, mul_assoc, (hq_spec l).2.2.1, hb]
      exact ⟨.mk i ⟨uRep i * x * vRep l, by simp only [← mul_assoc, (hr_spec i).2.2.2.1],
        by simp only [mul_assoc, (hq_spec l).2.2.2.1],
        fun h ↦ hx (by rw [← hrgq, h, mul_zero, zero_mul])⟩ l, hrgq⟩
  -- Step 5: Regularity of P and inversion to S ≃* ReesMatrixZero (czsGroup e₀) I Λ P.
  have hP_reg : IsRegularSandwichMatrix P := by
    refine ⟨fun l ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨y, hy⟩ := czs_regular hS he₀ (qRep l)
      have hyq0 : y * qRep l ≠ 0 := fun h0 ↦ (hq_spec l).1 (by
        calc qRep l = qRep l * (y * qRep l) := by rw [← mul_assoc, hy.eq]
          _ = 0 := by rw [h0, mul_zero])
      obtain ⟨c, hc⟩ := hr_mul hyq0
      have hqlr : qRep l * rRep (Quotient.mk rSetoid ⟨y * qRep l, hyq0⟩) ≠ 0 := fun h0 ↦
        (hq_spec l).1 (by
          calc qRep l = qRep l * (rRep _ * c) := by rw [hc, ← mul_assoc, hy.eq]
            _ = 0 := by rw [← mul_assoc, h0, zero_mul])
      exact ⟨Quotient.mk rSetoid ⟨y * qRep l, hyq0⟩,
        by simp only [P, hqlr, ↓reduceDIte]; exact WithZero.coe_ne_zero⟩
    · obtain ⟨y, hy⟩ := czs_regular hS he₀ (rRep i)
      have hry0 : rRep i * y ≠ 0 := fun h0 ↦ (hr_spec i).1 (by rw [← hy.eq, h0, zero_mul])
      obtain ⟨d, hd⟩ := hq_mul hry0
      have hqlr : qRep (Quotient.mk lSetoid ⟨rRep i * y, hry0⟩) * rRep i ≠ 0 := fun h0 ↦
        (hr_spec i).1 (by
          calc rRep i = d * (qRep _ * rRep i) := by rw [← mul_assoc, hd, hy.eq]
            _ = 0 := by rw [h0, mul_zero])
      exact ⟨Quotient.mk lSetoid ⟨rRep i * y, hry0⟩,
        by simp only [P, hqlr, ↓reduceDIte]; exact WithZero.coe_ne_zero⟩
  let φ_inv : ReesMatrixZero (czsGroup e₀) I Λ P ≃* S := MulEquiv.ofBijective ψ ⟨hinj, hsurj⟩
  exact ⟨czsGroup e₀, I, Λ, inferInstance, P,
    ⟨φ_inv.symm, ⟨Quotient.mk rSetoid ⟨e₀, he₀.ne_zero⟩⟩,
      ⟨Quotient.mk lSetoid ⟨e₀, he₀.ne_zero⟩⟩, hP_reg,
      φ_inv.symm_apply_eq.mpr rfl⟩⟩

end CompletelyZeroSimpleInternals

/-- **Rees–Suschkewitsch Theorem**: a semigroup $S$ with absorbing zero is $0$-simple and
possesses a $0$-primitive idempotent if and only if $S$ is zero-preservingly multiplicatively
isomorphic to a Rees $0$-matrix semigroup $\mathcal{M}^0(G; I, \Lambda; P)$ over a group $G$,
nonempty index sets $I, \Lambda$, and a regular sandwich matrix $P$. -/
theorem reesSuschkewitsch_completelyZeroSimple_iso {S : Type u} [SemigroupWithZero S] :
    (Semigroup.IsZeroSimple S ∧ ∃ e : S, Semigroup.IsZeroPrimitiveIdempotent e) ↔
      ∃ (G I Λ : Type u) (_ : Group G) (_ : Nonempty I) (_ : Nonempty Λ)
        (P : Λ → I → WithZero G),
        IsRegularSandwichMatrix P ∧ ∃ φ : S ≃* ReesMatrixZero G I Λ P, φ 0 = 0 := by
  constructor
  · rintro ⟨hS, _, he₀⟩
    obtain ⟨G, I, Λ, hG, P, ⟨φ, hI, hΛ, hP, hφ0⟩⟩ := reesSuschkewitschEquiv hS he₀
    exact ⟨G, I, Λ, hG, hI, hΛ, P, hP, φ, hφ0⟩
  · rintro ⟨G, I, Λ, _, _, _, P, hP, φ, hφ0⟩
    obtain ⟨e, he⟩ := exists_isZeroPrimitiveIdempotent_reesMatrixZero hP
    exact ⟨(φ.isZeroSimple_iff hφ0).mpr (isZeroSimple_reesMatrixZero hP),
      φ.symm e, he.map_mulEquiv φ.symm (φ.symm_apply_eq.mpr hφ0.symm)⟩

/-- Finite corollary of the **Rees–Suschkewitsch Theorem**: a finite semigroup $S$ with zero is
$0$-simple if and only if it is zero-preservingly isomorphic to a finite regular Rees $0$-matrix
semigroup $\mathcal{M}^0(G; I, \Lambda; P)$ over a finite group $G$. -/
theorem reesSuschkewitsch_finite_isZeroSimple_iso {S : Type u} [SemigroupWithZero S] [Finite S] :
    Semigroup.IsZeroSimple S ↔
      ∃ (G I Λ : Type u) (_ : Group G) (_ : Finite G) (_ : Finite I) (_ : Finite Λ)
        (_ : Nonempty I) (_ : Nonempty Λ) (P : Λ → I → WithZero G),
        IsRegularSandwichMatrix P ∧ ∃ φ : S ≃* ReesMatrixZero G I Λ P, φ 0 = 0 := by
  constructor
  · intro hS
    obtain ⟨e₀, he₀⟩ := exists_isZeroPrimitiveIdempotent_of_finite_isZeroSimple hS
    obtain ⟨G, I, Λ, hG, ⟨i₀⟩, ⟨l₀⟩, P, hP, φ, hφ0⟩ :=
      reesSuschkewitsch_completelyZeroSimple_iso.mp ⟨hS, e₀, he₀⟩
    exact ⟨G, I, Λ, hG,
      Finite.of_injective (fun g : G ↦ φ.symm (.mk i₀ g l₀))
        (fun _ _ hg ↦ (ReesMatrixZero.mk_inj.mp (φ.symm.injective hg)).2.1),
      Finite.of_injective (fun i : I ↦ φ.symm (.mk i 1 l₀))
        (fun _ _ hi ↦ (ReesMatrixZero.mk_inj.mp (φ.symm.injective hi)).1),
      Finite.of_injective (fun l : Λ ↦ φ.symm (.mk i₀ 1 l))
        (fun _ _ hl ↦ (ReesMatrixZero.mk_inj.mp (φ.symm.injective hl)).2.2),
      ⟨i₀⟩, ⟨l₀⟩, P, hP, φ, hφ0⟩
  · rintro ⟨G, I, Λ, hG, _, _, _, hI, hΛ, P, hP, φ, hφ0⟩
    exact (reesSuschkewitsch_completelyZeroSimple_iso.mpr
      ⟨G, I, Λ, hG, hI, hΛ, P, hP, φ, hφ0⟩).1

end ReesSuschkewitsch

/-! ### 3. Non-Inverse Completely $0$-Simple Counterexample -/

section Counterexamples

private def twoByTwoSandwich : Fin 2 → Fin 2 → WithZero PUnit
  | 1, 0 => 0
  | _, _ => 1

private lemma twoByTwoSandwich_isRegular : IsRegularSandwichMatrix twoByTwoSandwich :=
  ⟨fun l ↦ by
      rcases l with ⟨_ | _ | n, hn⟩
      · exact ⟨0, by simp only [twoByTwoSandwich]; exact one_ne_zero⟩
      · exact ⟨1, by simp only [twoByTwoSandwich]; exact one_ne_zero⟩
      · omega,
   fun i ↦ by
      rcases i with ⟨_ | _ | n, hn⟩
      · exact ⟨0, by simp only [twoByTwoSandwich]; exact one_ne_zero⟩
      · exact ⟨1, by simp only [twoByTwoSandwich]; exact one_ne_zero⟩
      · omega⟩

private lemma twoByTwo_not_hasUniqueInverses :
    ¬ Semigroup.HasUniqueInverses (ReesMatrixZero PUnit (Fin 2) (Fin 2) twoByTwoSandwich) := by
  intro hU
  have hcomm := (Semigroup.hasUniqueInverses_iff_isRegular_and_comm.mp hU).2
  let e₀ : ReesMatrixZero PUnit (Fin 2) (Fin 2) twoByTwoSandwich := .mk 0 PUnit.unit 0
  let e₁ : ReesMatrixZero PUnit (Fin 2) (Fin 2) twoByTwoSandwich := .mk 1 PUnit.unit 0
  have he₀ : IsIdempotentElem e₀ := by
    change ReesMatrixZero.mk 0 PUnit.unit 0 * .mk 0 PUnit.unit 0 = .mk 0 PUnit.unit 0
    rw [ReesMatrixZero.mk_mul_mk_of_coe PUnit.unit PUnit.unit PUnit.unit rfl]
  have he₁ : IsIdempotentElem e₁ := by
    change ReesMatrixZero.mk 1 PUnit.unit 0 * .mk 1 PUnit.unit 0 = .mk 1 PUnit.unit 0
    rw [ReesMatrixZero.mk_mul_mk_of_coe PUnit.unit PUnit.unit PUnit.unit rfl]
  have hmul := hcomm he₀ he₁
  have hlhs : e₀ * e₁ = e₀ := by
    change ReesMatrixZero.mk 0 PUnit.unit 0 * .mk 1 PUnit.unit 0 = .mk 0 PUnit.unit 0
    rw [ReesMatrixZero.mk_mul_mk_of_coe PUnit.unit PUnit.unit PUnit.unit rfl]
  have hrhs : e₁ * e₀ = e₁ := by
    change ReesMatrixZero.mk 1 PUnit.unit 0 * .mk 0 PUnit.unit 0 = .mk 1 PUnit.unit 0
    rw [ReesMatrixZero.mk_mul_mk_of_coe PUnit.unit PUnit.unit PUnit.unit rfl]
  rw [hlhs, hrhs] at hmul
  exact absurd hmul (by decide)

example :
    Nontrivial (ReesMatrixZero PUnit (Fin 2) (Fin 2) twoByTwoSandwich) ∧
      Finite (ReesMatrixZero PUnit (Fin 2) (Fin 2) twoByTwoSandwich) ∧
      IsRegularSandwichMatrix twoByTwoSandwich ∧
      Semigroup.IsZeroSimple (ReesMatrixZero PUnit (Fin 2) (Fin 2) twoByTwoSandwich) ∧
      Semigroup.IsRegular (ReesMatrixZero PUnit (Fin 2) (Fin 2) twoByTwoSandwich) ∧
      (∃ e : ReesMatrixZero PUnit (Fin 2) (Fin 2) twoByTwoSandwich,
        Semigroup.IsZeroPrimitiveIdempotent e) ∧
      ¬ Semigroup.HasUniqueInverses (ReesMatrixZero PUnit (Fin 2) (Fin 2) twoByTwoSandwich) :=
  ⟨inferInstance, inferInstance, twoByTwoSandwich_isRegular,
    isZeroSimple_reesMatrixZero twoByTwoSandwich_isRegular,
    isRegular_reesMatrixZero twoByTwoSandwich_isRegular,
    exists_isZeroPrimitiveIdempotent_reesMatrixZero twoByTwoSandwich_isRegular,
    twoByTwo_not_hasUniqueInverses⟩

/-- There exists a finite, nontrivial, $0$-simple, von Neumann regular semigroup with zero
possessing a $0$-primitive idempotent that does not have unique inverses (and hence is not an
inverse semigroup). -/
theorem exists_finite_isZeroSimple_not_hasUniqueInverses :
    ∃ (S : Type) (_ : SemigroupWithZero S) (_ : Finite S) (_ : Nontrivial S),
      Semigroup.IsZeroSimple S ∧ Semigroup.IsRegular S ∧
        (∃ e : S, Semigroup.IsZeroPrimitiveIdempotent e) ∧
        ¬ Semigroup.HasUniqueInverses S :=
  ⟨ReesMatrixZero PUnit (Fin 2) (Fin 2) twoByTwoSandwich,
    inferInstance, inferInstance, inferInstance,
    isZeroSimple_reesMatrixZero twoByTwoSandwich_isRegular,
    isRegular_reesMatrixZero twoByTwoSandwich_isRegular,
    exists_isZeroPrimitiveIdempotent_reesMatrixZero twoByTwoSandwich_isRegular,
    twoByTwo_not_hasUniqueInverses⟩

end Counterexamples

end PaperLib.GroupTheory.Monoid
