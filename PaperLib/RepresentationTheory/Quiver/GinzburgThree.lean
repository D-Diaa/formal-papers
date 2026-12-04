/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.WallCrossing
public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic
public import TauCeti.Algebra.Homology.Ginzburg.LoopGrading
public import TauCeti.Algebra.Homology.Ginzburg.ThreeDimensional
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Symmetrify

/-!
# Three-Dimensional Ginzburg DG Algebras, Nonpositive Concentration, and Jacobian Zeroth Cohomology

Let `k` be a commutative ring, `Q` a finite quiver, and `W ∈ TauCeti.pathAlgebra k Q` a potential.
Building on `TauCeti.Algebra.Homology.Ginzburg.ThreeDimensional` and
`PaperLib.AlgebraicGeometry.DonaldsonThomas.WallCrossing`, this module establishes inside
`PaperLib.RepresentationTheory.Quiver` the nonpositive grading structure, original-quiver
retraction, coboundary projection, and zeroth cohomology isomorphism of Ginzburg's non-completed
three-dimensional DG algebra `Γ₃(Q, W)`, all proved under standard Lean axioms:

1. **Defect weight and nonpositive concentration**: natural-number weight `ginzburgThreeDefect`
   negating `TauCeti.ginzburgThreeDegree`, nonpositivity `ginzburgThreeDegree_le_zero`, and
   vanishing of all positive cohomological components `gradeBy_ginzburgThreeDegree_eq_bot_of_pos`
   and `cohomologyGrading_ginzburgThreeDifferential_eq_bot_of_pos`.
2. **Original-quiver retraction and degree-zero characterization**: the `k`-algebra retraction
   `ginzburgOriginalRetraction` (`π_Q : kQ̃ →ₐ[k] kQ`), left-inverse law
   `ginzburgOriginalRetraction_ginzburgOriginalMap`, right-inverse recovery
   `ginzburgOriginalMap_ginzburgOriginalRetraction_of_mem` on degree `0`, and exact
   characterization `mem_gradeBy_ginzburgThreeDegree_zero_iff` of `(kQ̃)⁰`.
3. **Commutator invariance, coboundary projection, and Jacobian `H⁰` isomorphism**: relator
   commutator invariance `ginzburgThreeArrowRelator_add_commutator` (complementing
   `TauCeti.ginzburgThreeDifferential_add_mul_sub_mul`), coboundary projection
   `ginzburgOriginalRetraction_ginzburgThreeDifferential_mem_jacobianRelIdeal`, DG algebra
   augmentation `ginzburgThreeToJacobianDGAlgHom`, and canonical `k`-algebra isomorphism
   `jacobianEquivGinzburgThreeCohomologyZero`: `JacobianAlgebra k W ≃ₐ[k] H⁰(Γ₃(Q, W))`.
4. **Zero-potential and Calabi-Yau three-loop specializations**: free-algebra identification
   `pathAlgebraEquivGinzburgThreeCohomologyZero`, polynomial isomorphism
   `calabiYauThreeLoopGinzburgThreeCohomologyZeroAlgEquiv`, and `[Nontrivial]` separation theorems
   for `TauCeti.ginzburgThreeDifferential` and negative degrees.

## Main definitions

All definitions below live in namespace `PaperLib.RepresentationTheory.Quiver`:

* `ginzburgThreeDefect`: natural-number defect weight on arrows of `TauCeti.GinzburgQuiver Q`.
* `ginzburgOriginalRetraction`: canonical `k`-algebra retraction `π_Q : kQ̃ →ₐ[k] kQ` killing
  formal reverses and adjoined loops.
* `ginzburgThreeToJacobianDGAlgHom`: DG algebra augmentation `Γ₃(Q, W) → (JacobianAlgebra k W, 0)`.
* `jacobianToGinzburgThreeCohomology`, `ginzburgThreeCohomologyToJacobian`,
  `jacobianEquivGinzburgThreeCohomologyZero`: canonical `k`-algebra isomorphism
  `JacobianAlgebra k W ≃ₐ[k] H⁰(Γ₃(Q, W))`.
* `jacobianAlgebraZeroEquiv`, `pathAlgebraEquivGinzburgThreeCohomologyZero`,
  `calabiYauThreeLoopGinzburgThreeCohomologyZeroAlgEquiv`: zero-potential and three-loop
  Calabi-Yau cohomology isomorphisms.

## Main results

All theorems below live in namespace `PaperLib.RepresentationTheory.Quiver`:

* `ginzburgThreeDegree_le_zero`, `gradeBy_ginzburgThreeDegree_eq_bot_of_pos`,
  `cohomologyGrading_ginzburgThreeDifferential_eq_bot_of_pos`: nonpositive concentration of
  `Γ₃(Q, W)` and its cohomology.
* `ginzburgOriginalRetraction_ginzburgOriginalMap`, `ginzburgOriginalMap_injective`,
  `ginzburgOriginalMap_ginzburgOriginalRetraction_of_mem`,
  `mem_gradeBy_ginzburgThreeDegree_zero_iff`: left- and right-inverse identities for `π_Q` and
  degree-`0` characterization.
* `ginzburgThreeArrowRelator_add_commutator`,
  `ginzburgOriginalRetraction_ginzburgThreeDifferential_mem_jacobianRelIdeal`: commutator
  invariance of arrow relators and coboundary projection into the Jacobian ideal.
* `ginzburgThreeCohomologyZeroCommutatorEquiv`: commutator invariance equivalence on
  `H⁰(Γ₃(Q, W))`.
* `ginzburgThreeDifferential_calabiYauCubicPotential_ne_zero`,
  `gradeBy_ginzburgThreeDegree_neg_one_ne_bot_threeLoop`: nontrivial potential separation and
  nonvanishing negative-degree pieces.

## References

* V. Ginzburg, *Calabi-Yau algebras* (2006), Section 4.2, arXiv:math/0612139.
* B. Keller, *Deformed Calabi-Yau completions* (2011), Journal für die reine und angewandte
  Mathematik 654, 125-180, Section 6.
* [I. Assem, D. Simson, and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1: Techniques of Representation Theory*][assem_simson_skowronski_2006] (2006),
  London Mathematical Society Student Texts 65, Chapter II, ISBN 978-0-521-58423-4.
* [H. Cartan and S. Eilenberg, *Homological algebra*][cartan-eilenberg-1956] (1956), Princeton
  University Press, Chapters IV-V, MR77480.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics 211, Springer
  New York, NY, Chapters II-IV, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

quiver, potential, Ginzburg DG algebra, Jacobian algebra, cohomology
-/

public section

universe u v w

namespace PaperLib.RepresentationTheory.Quiver

open _root_.Quiver TauCeti TauCeti.PathAlgebra

/-! ### Three-dimensional Ginzburg cohomological degree and defect weight -/

section Grading

variable {Q : Type u} [Quiver.{v} Q]

/-- Explicit case-analysis formula for `TauCeti.ginzburgThreeDegree` on Ginzburg arrows. -/
theorem ginzburgThreeDegree_def {i j : Q} (e : GinzburgHom Q i j) :
    ginzburgThreeDegree e =
      match e with | .double (.inl _) => 0 | .double (.inr _) => -1 | .loop _ => -2 := by
  rcases e with (a | a) | i <;> simp

/-- Every arrow of `GinzburgQuiver Q` has nonpositive three-dimensional Ginzburg degree. -/
theorem ginzburgThreeDegree_le_zero {i j : GinzburgQuiver Q} (e : i ⟶ j) :
    ginzburgThreeDegree e ≤ 0 := by
  induction e using GinzburgQuiver.hom_induction with
  | double a => rcases a with a | a <;> simp
  | loop i => simp

/-- A Ginzburg arrow has three-dimensional degree `0` iff it is an original arrow of `Q`. -/
theorem ginzburgThreeDegree_eq_zero_iff {i j : Q} (e : GinzburgHom Q i j) :
    ginzburgThreeDegree e = 0 ↔ ∃ a : i ⟶ j, e = GinzburgHom.double (Sum.inl a) := by
  rcases e with (a | a) | i
  · exact ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ ginzburgThreeDegree_double_inl a⟩
  · simp
  · simp

/-- Natural-number **defect weight** on arrows of `GinzburgQuiver Q` (`0` on original arrows, `1`
on formal reverses, and `2` on adjoined loops), whose negation equals `ginzburgThreeDegree`. -/
def ginzburgThreeDefect : ∀ {i j : GinzburgQuiver Q}, (i ⟶ j) → ℕ
  | _, _, .double (.inl _) => 0
  | _, _, .double (.inr _) => 1
  | _, _, .loop _ => 2

/-- Explicit match formula for `PaperLib.RepresentationTheory.Quiver.ginzburgThreeDefect`. -/
theorem ginzburgThreeDefect_def {i j : Q} (e : GinzburgHom Q i j) :
    ginzburgThreeDefect e =
      match e with | .double (.inl _) => 0 | .double (.inr _) => 1 | .loop _ => 2 := by
  rcases e with (a | a) | i <;> rfl

/-- Defect weight of an original arrow `ι(a)` is `0`. -/
@[simp, grind =]
theorem ginzburgThreeDefect_double_inl {i j : Q} (a : i ⟶ j) :
    ginzburgThreeDefect (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j) = 0 := by
  simp [ginzburgThreeDefect]

/-- Defect weight of a formal reverse arrow `ι*(a)` is `1`. -/
@[simp, grind =]
theorem ginzburgThreeDefect_double_inr {i j : Q} (a : j ⟶ i) :
    ginzburgThreeDefect (GinzburgHom.double (Sum.inr a) : GinzburgHom Q i j) = 1 := by
  simp [ginzburgThreeDefect]

/-- Defect weight of an adjoined vertex loop `t_i` is `2`. -/
@[simp, grind =]
theorem ginzburgThreeDefect_loop (i : Q) : ginzburgThreeDefect (GinzburgHom.loop i) = 2 := by
  simp [ginzburgThreeDefect]

/-- On every Ginzburg arrow, the cohomological degree is the negative of the defect weight. -/
theorem ginzburgThreeDegree_eq_neg_ginzburgThreeDefect {i j : GinzburgQuiver Q} (e : i ⟶ j) :
    ginzburgThreeDegree e = -((ginzburgThreeDefect e : ℕ) : ℤ) := by
  induction e using GinzburgQuiver.hom_induction with
  | double a => rcases a with a | a <;> simp
  | loop i => simp

/-- Along any Ginzburg path, cohomological weight is the negative of the defect weight. -/
theorem addWeight_ginzburgThreeDegree_eq_neg_addWeight_ginzburgThreeDefect
    {i j : GinzburgQuiver Q} (p : Path i j) :
    p.addWeight ginzburgThreeDegree = -((p.addWeight ginzburgThreeDefect : ℕ) : ℤ) := by
  induction p with
  | nil => rw [Path.addWeight_nil, Path.addWeight_nil]; rfl
  | cons p e ih =>
      rw [Path.addWeight_cons, Path.addWeight_cons, ih,
        ginzburgThreeDegree_eq_neg_ginzburgThreeDefect e]; push_cast; omega

/-- A Ginzburg path has cohomological degree `-n` (`n : ℕ`) iff its defect weight equals `n`. -/
@[simp, grind =]
theorem addWeight_ginzburgThreeDegree_eq_neg_iff {i j : GinzburgQuiver Q}
    (p : Path i j) (n : ℕ) :
    p.addWeight ginzburgThreeDegree = -(n : ℤ) ↔ p.addWeight ginzburgThreeDefect = n := by
  rw [addWeight_ginzburgThreeDegree_eq_neg_addWeight_ginzburgThreeDefect p]
  exact neg_inj.trans Int.ofNat_inj

/-- A Ginzburg path has cohomological degree `0` iff its defect weight vanishes. -/
@[simp, grind =]
theorem addWeight_ginzburgThreeDegree_eq_zero_iff {i j : GinzburgQuiver Q}
    (p : Path i j) :
    p.addWeight ginzburgThreeDegree = 0 ↔ p.addWeight ginzburgThreeDefect = 0 := by
  simpa using addWeight_ginzburgThreeDegree_eq_neg_iff p 0

/-- Every path in `GinzburgQuiver Q` has nonpositive three-dimensional cohomological weight. -/
theorem addWeight_ginzburgThreeDegree_nonpos {i j : GinzburgQuiver Q}
    (p : Path i j) : p.addWeight ginzburgThreeDegree ≤ 0 := by
  rw [addWeight_ginzburgThreeDegree_eq_neg_addWeight_ginzburgThreeDefect p]
  exact neg_nonpos.mpr (Int.natCast_nonneg _)

end Grading

/-! ### Nonpositive concentration of the graded path algebra -/

section HomogeneousPieces

variable (k : Type w) [Semiring k] {Q : Type u} [Quiver.{v} Q]

/-- The cohomological degree `-n` piece (`n : ℕ`) of the three-dimensional Ginzburg path algebra
coincides literally with the defect-weight `n` piece. -/
theorem gradeBy_ginzburgThreeDegree_neg_eq_gradeBy_ginzburgThreeDefect (n : ℕ) :
    gradeBy (Q := GinzburgQuiver Q) k ginzburgThreeDegree (-(n : ℤ)) =
      gradeBy (Q := GinzburgQuiver Q) k ginzburgThreeDefect n := by
  ext x; simp only [mem_gradeBy_iff]
  exact ⟨fun hx p hp ↦ (addWeight_ginzburgThreeDegree_eq_neg_iff p.2.2 n).mp (hx p hp),
    fun hx p hp ↦ (addWeight_ginzburgThreeDegree_eq_neg_iff p.2.2 n).mpr (hx p hp)⟩

/-- The cohomological degree `0` piece of the three-dimensional Ginzburg path algebra coincides
with the defect-weight `0` piece. -/
theorem gradeBy_ginzburgThreeDegree_zero_eq_gradeBy_ginzburgThreeDefect_zero :
    gradeBy (Q := GinzburgQuiver Q) k ginzburgThreeDegree 0 =
      gradeBy (Q := GinzburgQuiver Q) k ginzburgThreeDefect 0 := by
  simpa using gradeBy_ginzburgThreeDegree_neg_eq_gradeBy_ginzburgThreeDefect k 0

/-- **Nonpositive concentration**: every strictly positive cohomological degree component `n > 0`
of `pathAlgebra k (GinzburgQuiver Q)` under `TauCeti.ginzburgThreeDegree` vanishes. -/
theorem gradeBy_ginzburgThreeDegree_eq_bot_of_pos {n : ℤ} (hn : 0 < n) :
    gradeBy (Q := GinzburgQuiver Q) k ginzburgThreeDegree n = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [mem_gradeBy_iff] at hx
  apply (pathAlgebraBasis k (GinzburgQuiver Q)).repr.injective; ext p
  by_cases hp : p ∈ ((pathAlgebraBasis k (GinzburgQuiver Q)).repr x).support
  · have hdeg := hx p hp
    have hnonpos := addWeight_ginzburgThreeDegree_nonpos p.2.2
    omega
  · simp [Finsupp.notMem_support_iff.mp hp]

/-- An element of a positive cohomological piece `n > 0` in `pathAlgebra k (GinzburgQuiver Q)`
must be `0`. -/
theorem eq_zero_of_mem_gradeBy_ginzburgThreeDegree_of_pos {n : ℤ} (hn : 0 < n)
    {x : pathAlgebra k (GinzburgQuiver Q)} (hx : x ∈ gradeBy k ginzburgThreeDegree n) : x = 0 := by
  rw [gradeBy_ginzburgThreeDegree_eq_bot_of_pos k hn] at hx; exact (Submodule.mem_bot k).mp hx

end HomogeneousPieces

/-! ### Retraction onto the original path algebra and degree-zero characterization -/

section OriginalRetraction

variable (k : Type w) {Q : Type u} [CommSemiring k] [Quiver.{v} Q] [Finite Q]

/-- The canonical `k`-algebra retraction `π_Q : pathAlgebra k (GinzburgQuiver Q) →ₐ[k]
pathAlgebra k Q` fixing every vertex idempotent and original arrow `ι(a)` while sending every
formal reverse arrow `ι*(a)` and every adjoined loop `t_i` to `0`. -/
noncomputable def ginzburgOriginalRetraction :
    pathAlgebra k (GinzburgQuiver Q) →ₐ[k] pathAlgebra k Q :=
  (symmetrifyRetraction k).comp (ginzburgRetraction k)

/-- Explicit definitional formula for `ginzburgOriginalRetraction` as the composite of
`symmetrifyRetraction` and `ginzburgRetraction`. -/
theorem ginzburgOriginalRetraction_def :
    ginzburgOriginalRetraction (Q := Q) k =
      (symmetrifyRetraction k).comp (ginzburgRetraction k) := by
  rfl

/-- `ginzburgOriginalRetraction` fixes every vertex idempotent. -/
@[simp, grind =]
theorem ginzburgOriginalRetraction_vertexIdempotent (v : GinzburgQuiver Q) :
    ginzburgOriginalRetraction k (vertexIdempotent k v) = vertexIdempotent (Q := Q) k v := by
  rw [ginzburgOriginalRetraction, AlgHom.comp_apply, ginzburgRetraction_vertexIdempotent]
  exact symmetrifyRetraction_vertexIdempotent (Q := Q) k v

/-- `ginzburgOriginalRetraction` sends each original arrow `ι(a)` to `ofArrow a`. -/
theorem ginzburgOriginalRetraction_ofArrow_original {i j : Q} (a : i ⟶ j) :
    ginzburgOriginalRetraction k (ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j)) =
      ofArrow a := by
  rw [ginzburgOriginalRetraction, AlgHom.comp_apply, ginzburgRetraction_ofArrow_double]
  exact symmetrifyRetraction_ofArrow_of (Q := Q) k a

/-- `ginzburgOriginalRetraction` kills every formal reverse arrow `ι*(a)`. -/
theorem ginzburgOriginalRetraction_ofArrow_reverse {i j : Q} (a : j ⟶ i) :
    ginzburgOriginalRetraction k (ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q i j)) =
      0 := by
  rw [ginzburgOriginalRetraction, AlgHom.comp_apply, ginzburgRetraction_ofArrow_double]
  exact symmetrifyRetraction_ofArrow_reverse_of (Q := Q) k a

/-- `ginzburgOriginalRetraction` kills every adjoined vertex loop `t_i`. -/
theorem ginzburgOriginalRetraction_ofArrow_loop (i : Q) :
    ginzburgOriginalRetraction k (ofArrow (GinzburgHom.loop i)) = 0 := by
  rw [ginzburgOriginalRetraction, AlgHom.comp_apply, ginzburgRetraction_ofArrow_loop, map_zero]

/-- Path-basis `simp` form of `ginzburgOriginalRetraction_ofArrow_original`. -/
@[simp, grind =]
theorem ginzburgOriginalRetraction_ofPath_original {i j : Q} (a : i ⟶ j) :
    ginzburgOriginalRetraction k (ofPath (Q := GinzburgQuiver Q)
      ⟨i, j, Hom.toPath (V := GinzburgQuiver Q)
        (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j)⟩) =
      ofPath (Q := Q) ⟨i, j, a.toPath⟩ := by
  rw [← ofArrow_eq_ofPath (k := k) (Q := GinzburgQuiver Q)
        (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j),
      ← ofArrow_eq_ofPath (k := k) (Q := Q) a]
  exact ginzburgOriginalRetraction_ofArrow_original k a

/-- Path-basis `simp` form of `ginzburgOriginalRetraction_ofArrow_reverse`. -/
@[simp, grind =]
theorem ginzburgOriginalRetraction_ofPath_reverse {i j : Q} (a : j ⟶ i) :
    ginzburgOriginalRetraction k (ofPath (Q := GinzburgQuiver Q)
      ⟨i, j, Hom.toPath (V := GinzburgQuiver Q)
        (GinzburgHom.double (Sum.inr a) : GinzburgHom Q i j)⟩) = 0 := by
  rw [← ofArrow_eq_ofPath (k := k) (Q := GinzburgQuiver Q)
        (GinzburgHom.double (Sum.inr a) : GinzburgHom Q i j)]
  exact ginzburgOriginalRetraction_ofArrow_reverse k a

/-- Path-basis `simp` form of `ginzburgOriginalRetraction_ofArrow_loop`. -/
@[simp, grind =]
theorem ginzburgOriginalRetraction_ofPath_loop (i : Q) :
    ginzburgOriginalRetraction k (ofPath (Q := GinzburgQuiver Q)
      ⟨i, i, Hom.toPath (V := GinzburgQuiver Q) (GinzburgHom.loop i)⟩) = 0 := by
  rw [← ofArrow_eq_ofPath (k := k) (Q := GinzburgQuiver Q) (GinzburgHom.loop i)]
  exact ginzburgOriginalRetraction_ofArrow_loop k i

/-- Uniqueness of `ginzburgOriginalRetraction`: it is the unique `k`-algebra homomorphism fixing
vertex idempotents and original arrows while killing formal reverses and adjoined loops. -/
theorem ginzburgOriginalRetraction_unique
    {Φ : pathAlgebra k (GinzburgQuiver Q) →ₐ[k] pathAlgebra k Q}
    (hvertex : ∀ v : GinzburgQuiver Q, Φ (vertexIdempotent k v) = vertexIdempotent (Q := Q) k v)
    (horig : ∀ {i j : Q} (a : i ⟶ j),
      Φ (ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j)) = ofArrow a)
    (hrev : ∀ {i j : Q} (a : j ⟶ i),
      Φ (ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q i j)) = 0)
    (hloop : ∀ i : Q, Φ (ofArrow (GinzburgHom.loop i)) = 0) :
    Φ = ginzburgOriginalRetraction k := by
  refine algHom_ext k fun ⟨s, t, p⟩ ↦ ?_
  induction p with
  | nil => rw [← vertexIdempotent_eq_ofPath, hvertex, ginzburgOriginalRetraction_vertexIdempotent]
  | cons p e ih =>
      rw [← ofArrow_mul_ofPath, map_mul, map_mul, ih]
      refine congrArg (· * _) ?_
      induction e using GinzburgQuiver.hom_induction with
      | double a =>
          rcases a with a | a
          · exact (horig a).trans (ginzburgOriginalRetraction_ofArrow_original k a).symm
          · exact (hrev a).trans (ginzburgOriginalRetraction_ofArrow_reverse k a).symm
      | loop i => exact (hloop i).trans (ginzburgOriginalRetraction_ofArrow_loop k i).symm

/-- **Left-inverse identity** `π_Q ∘ ι_Q = id_{kQ}` as `k`-algebra homomorphisms. -/
@[simp, grind =]
theorem ginzburgOriginalRetraction_comp_ginzburgOriginalMap :
    (ginzburgOriginalRetraction k).comp (ginzburgOriginalMap (Q := Q) k) =
      AlgHom.id k (pathAlgebra k Q) := by
  refine algHom_ext k fun ⟨s, t, p⟩ ↦ ?_
  induction p with
  | nil =>
      rw [← vertexIdempotent_eq_ofPath, AlgHom.comp_apply, ginzburgOriginalMap_vertexIdempotent,
        AlgHom.id_apply]
      exact ginzburgOriginalRetraction_vertexIdempotent k (s : GinzburgQuiver Q)
  | cons p f ih =>
      rw [← ofArrow_mul_ofPath, AlgHom.comp_apply, map_mul, map_mul, ginzburgOriginalMap_ofArrow,
        ginzburgOriginalRetraction_ofArrow_original, AlgHom.id_apply]
      exact congrArg (ofArrow f * ·) ih

/-- Pointwise retraction law `π_Q (ι_Q u) = u` for every `u ∈ pathAlgebra k Q`. -/
@[simp, grind =]
theorem ginzburgOriginalRetraction_ginzburgOriginalMap (u : pathAlgebra k Q) :
    ginzburgOriginalRetraction k (ginzburgOriginalMap k u) = u := by
  rw [← AlgHom.comp_apply, ginzburgOriginalRetraction_comp_ginzburgOriginalMap, AlgHom.id_apply]

/-- The original path-algebra inclusion `ginzburgOriginalMap k` is injective. -/
theorem ginzburgOriginalMap_injective : Function.Injective (ginzburgOriginalMap (Q := Q) k) :=
  Function.LeftInverse.injective (ginzburgOriginalRetraction_ginzburgOriginalMap k)

/-- The retraction `π_Q : pathAlgebra k (GinzburgQuiver Q) →ₐ[k] pathAlgebra k Q` is surjective. -/
theorem ginzburgOriginalRetraction_surjective :
    Function.Surjective (ginzburgOriginalRetraction (Q := Q) k) :=
  Function.RightInverse.surjective (ginzburgOriginalRetraction_ginzburgOriginalMap k)

private theorem ginzburgOriginalMap_ginzburgOriginalRetraction_ofPath {a b : GinzburgQuiver Q}
    (p : Path a b) (hp : p.addWeight ginzburgThreeDefect = 0) :
    ginzburgOriginalMap k (ginzburgOriginalRetraction k (ofPath ⟨a, b, p⟩)) =
      ofPath ⟨a, b, p⟩ := by
  induction p with
  | nil =>
      rw [← vertexIdempotent_eq_ofPath, ginzburgOriginalRetraction_vertexIdempotent]
      exact ginzburgOriginalMap_vertexIdempotent (Q := Q) k a
  | cons p e ih =>
      rw [Path.addWeight_cons, Nat.add_eq_zero_iff] at hp
      rw [← ofArrow_mul_ofPath, map_mul, map_mul, ih hp.1]
      refine congrArg (· * _) ?_
      have he := hp.2
      induction e using GinzburgQuiver.hom_induction with
      | double a =>
          rcases a with f | f
          · rw [ginzburgOriginalRetraction_ofArrow_original, ginzburgOriginalMap_ofArrow]
          · simp [ginzburgThreeDefect] at he
      | loop i => simp [ginzburgThreeDefect] at he

/-- **Right-inverse law on degree `0`**: for every `x ∈ (kQ̃)⁰`, `ι_Q (π_Q x) = x`. -/
theorem ginzburgOriginalMap_ginzburgOriginalRetraction_of_mem {x : pathAlgebra k (GinzburgQuiver Q)}
    (hx : x ∈ gradeBy k ginzburgThreeDegree 0) :
    ginzburgOriginalMap k (ginzburgOriginalRetraction k x) = x := by
  rw [gradeBy_ginzburgThreeDegree_zero_eq_gradeBy_ginzburgThreeDefect_zero,
    gradeBy_eq_span_range] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨⟨⟨a, b, p⟩, hp⟩, rfl⟩ := hy
      exact ginzburgOriginalMap_ginzburgOriginalRetraction_ofPath k p hp
  | zero => rw [map_zero, map_zero]
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
  | smul c u _ hu => rw [map_smul, map_smul, hu]

/-- **Characterization of cohomological degree `0` in `pathAlgebra k (GinzburgQuiver Q)`**:
`x ∈ (kQ̃)⁰` iff `x` lies in the range of `TauCeti.ginzburgOriginalMap`. -/
theorem mem_gradeBy_ginzburgThreeDegree_zero_iff {x : pathAlgebra k (GinzburgQuiver Q)} :
    x ∈ gradeBy k ginzburgThreeDegree 0 ↔ x ∈ (ginzburgOriginalMap k).range :=
  ⟨fun hx ↦ ⟨_, ginzburgOriginalMap_ginzburgOriginalRetraction_of_mem k hx⟩,
    fun ⟨u, hu⟩ ↦ hu ▸ ginzburgOriginalMap_mem_gradeBy_ginzburgThreeDegree u⟩

/-- Equality `gradeBy k ginzburgThreeDegree 0 = (ginzburgOriginalMap k).range.toSubmodule` of the
degree-`0` submodule with the image subalgebra of `pathAlgebra k Q`. -/
theorem gradeBy_ginzburgThreeDegree_zero_eq_range :
    gradeBy (Q := GinzburgQuiver Q) k ginzburgThreeDegree 0 =
      (ginzburgOriginalMap k).range.toSubmodule :=
  Submodule.ext fun _ ↦ mem_gradeBy_ginzburgThreeDegree_zero_iff k

private theorem ginzburgOriginalRetraction_ofPath_eq_zero {u v : GinzburgQuiver Q} (q : Path u v)
    (hq : q.addWeight ginzburgThreeDefect ≠ 0) :
    ginzburgOriginalRetraction k (ofPath ⟨u, v, q⟩) = 0 := by
  induction q with
  | nil => exact absurd (Path.addWeight_nil _ _) hq
  | cons q e ih =>
      rw [Path.addWeight_cons] at hq
      rw [← ofArrow_mul_ofPath, map_mul]
      induction e using GinzburgQuiver.hom_induction with
      | double a =>
          rcases a with f | f
          · rw [ginzburgThreeDefect_double_inl, add_zero] at hq
            rw [ih hq, mul_zero]
          · exact mul_eq_zero_of_left (ginzburgOriginalRetraction_ofArrow_reverse k f) _
      | loop i => exact mul_eq_zero_of_left (ginzburgOriginalRetraction_ofArrow_loop k i) _

private theorem ginzburgOriginalRetraction_eq_zero_of_mem_gradeBy_ne_zero
    {n : ℤ} (hn : n ≠ 0) {x : pathAlgebra k (GinzburgQuiver Q)}
    (hx : x ∈ gradeBy k ginzburgThreeDegree n) :
    ginzburgOriginalRetraction k x = 0 := by
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    rw [gradeBy_ginzburgThreeDegree_neg_eq_gradeBy_ginzburgThreeDefect, gradeBy_eq_span_range] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨⟨⟨a, b, p⟩, hp⟩, rfl⟩ := hy
        have hp' : p.addWeight ginzburgThreeDefect = m + 1 := hp
        exact ginzburgOriginalRetraction_ofPath_eq_zero k p (by omega)
    | zero => exact map_zero _
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul c u _ hu => rw [map_smul, hu, smul_zero]
  · exact absurd rfl hn
  · rw [eq_zero_of_mem_gradeBy_ginzburgThreeDegree_of_pos k hpos hx, map_zero]

end OriginalRetraction

/-! ### Differential API, commutator invariance, coboundary retraction, and `H⁰` isomorphism -/

section DifferentialAndCohomology

variable (k : Type w) {Q : Type u} [CommRing k] [Quiver.{v} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

/-- Explicit case-by-case formula for `TauCeti.ginzburgThreeArrowRelator` on all three families of
Ginzburg arrows. -/
theorem ginzburgThreeArrowRelator_def (W : pathAlgebra k Q) :
    (∀ {i j : Q} (a : i ⟶ j),
        ginzburgThreeArrowRelator k W (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j) = 0) ∧
      (∀ {i j : Q} (a : j ⟶ i),
        ginzburgThreeArrowRelator k W (GinzburgHom.double (Sum.inr a) : GinzburgHom Q i j) =
          ginzburgOriginalMap k (cyclicDerivative k a W)) ∧
      (∀ i : Q,
        ginzburgThreeArrowRelator k W (GinzburgHom.loop i) =
          ginzburgMap k (localPreprojectiveRelator k i)) :=
  ⟨fun a ↦ ginzburgThreeArrowRelator_double_inl k W a,
    fun a ↦ ginzburgThreeArrowRelator_double_inr k W a,
    fun i ↦ ginzburgThreeArrowRelator_loop k W i⟩

/-- Explicit identification of `TauCeti.ginzburgThreeDifferential` with `liftDerivation` of
`TauCeti.ginzburgThreeArrowRelator` with respect to `TauCeti.ginzburgThreeDegree`. -/
theorem ginzburgThreeDifferential_def (W : pathAlgebra k Q) :
    ginzburgThreeDifferential k W =
      liftDerivation k ginzburgThreeDegree (ginzburgThreeArrowRelator k W) :=
  liftDerivation_unique k ginzburgThreeDegree (ginzburgThreeArrowRelator k W)
    (ginzburgThreeDifferential k W) (ginzburgThreeDifferential_vertexIdempotent k W)
    (ginzburgThreeDifferential_mul k W) (ginzburgThreeDifferential_ofArrow k W)

/-- **Vanishing of `d_W` on local preprojective relators**: `d_W (ι_{Q̄}(ρ_i)) = 0` for every vertex
`i : Q`, expressing the local cyclic derivative identity at `i`. -/
theorem ginzburgThreeDifferential_ginzburgMap_localPreprojectiveRelator (W : pathAlgebra k Q)
    (i : Q) :
    ginzburgThreeDifferential k W (ginzburgMap k (localPreprojectiveRelator k i)) = 0 := by
  rw [← ginzburgThreeDifferential_ofArrow_loop k W i, ginzburgThreeDifferential_sq_zero]

scoped[PaperLib.RepresentationTheory.Quiver] attribute [simp, grind =]
  ginzburgThreeDifferential_ginzburgMap_localPreprojectiveRelator

/-- **Vanishing of `d_W` on all arrow relators**: `d_W (r_W e) = 0` for every arrow `e` of
`GinzburgQuiver Q`. -/
theorem ginzburgThreeDifferential_ginzburgThreeArrowRelator (W : pathAlgebra k Q)
    {i j : GinzburgQuiver Q} (e : i ⟶ j) :
    ginzburgThreeDifferential k W (ginzburgThreeArrowRelator k W e) = 0 := by
  rw [← ginzburgThreeDifferential_ofArrow k W e, ginzburgThreeDifferential_sq_zero]

scoped[PaperLib.RepresentationTheory.Quiver] attribute [simp, grind =]
  ginzburgThreeDifferential_ginzburgThreeArrowRelator

/-- Every degree-`0` element in `Γ₃(Q, W)` is a `d_W`-cocycle because `(kQ̃)¹ = 0`. -/
theorem ginzburgThreeDifferential_eq_zero_of_mem_gradeBy_zero (W : pathAlgebra k Q)
    {x : pathAlgebra k (GinzburgQuiver Q)} (hx : x ∈ gradeBy k ginzburgThreeDegree 0) :
    ginzburgThreeDifferential k W x = 0 :=
  eq_zero_of_mem_gradeBy_ginzburgThreeDegree_of_pos k zero_lt_one
    ((isDGAlgebra_ginzburgThreeDifferential k W).map_mem hx)

/-- Adding a commutator `x * y - y * x` to `W` leaves `ginzburgThreeArrowRelator` unchanged. -/
theorem ginzburgThreeArrowRelator_add_commutator (W x y : pathAlgebra k Q)
    {i j : GinzburgQuiver Q} (e : i ⟶ j) :
    ginzburgThreeArrowRelator k (W + (x * y - y * x)) e = ginzburgThreeArrowRelator k W e := by
  induction e using GinzburgQuiver.hom_induction with
  | double a =>
      rcases a with a | a
      · simp
      · simp only [ginzburgThreeArrowRelator_double_inr, map_add, map_sub,
          cyclicDerivative_mul_comm, sub_self, add_zero]
  | loop _ => simp

scoped[PaperLib.RepresentationTheory.Quiver] attribute [simp, grind =]
  ginzburgThreeArrowRelator_add_commutator

/-- Every positive cohomology group `Hⁿ(Γ₃(Q, W))` (`n > 0`) vanishes. -/
theorem cohomologyGrading_ginzburgThreeDifferential_eq_bot_of_pos (W : pathAlgebra k Q)
    {n : ℤ} (hn : 0 < n) :
    (isDGAlgebra_ginzburgThreeDifferential k W).cohomologyGrading n = ⊥ := by
  rw [eq_bot_iff]; intro c hc; rw [Submodule.mem_bot]
  obtain ⟨z, hz, rfl⟩ := (isDGAlgebra_ginzburgThreeDifferential k W).mem_cohomologyGrading.mp hc
  rw [show z = 0 from Subtype.ext (eq_zero_of_mem_gradeBy_ginzburgThreeDegree_of_pos k hn hz),
    map_zero]

private theorem ginzburgOriginalRetraction_ginzburgMap_localPreprojectiveRelator (i : Q) :
    ginzburgOriginalRetraction k (ginzburgMap k (localPreprojectiveRelator k i)) = 0 := by
  have hhead : ∀ {u v : Q} (a : u ⟶ v),
      ginzburgOriginalRetraction k (ginzburgMap k (headBacktrackElem k a)) = 0 := fun a ↦ by
    rw [← ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem, map_mul, map_mul,
      ginzburgMap_ofArrow, ginzburgMap_ofArrow]
    exact mul_eq_zero_of_right _ (ginzburgOriginalRetraction_ofArrow_reverse k a)
  have htail : ∀ {u v : Q} (a : u ⟶ v),
      ginzburgOriginalRetraction k (ginzburgMap k (tailBacktrackElem k a)) = 0 := fun a ↦ by
    rw [← ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem, map_mul, map_mul,
      ginzburgMap_ofArrow, ginzburgMap_ofArrow]
    exact mul_eq_zero_of_left (ginzburgOriginalRetraction_ofArrow_reverse k a) _
  simp only [localPreprojectiveRelator_def, map_sub, map_sum, hhead, htail,
    Finset.sum_const_zero, sub_self]

/-- Every arrow relator `r_W(e)` projects into `jacobianRelIdeal k W` under `π_Q`. -/
theorem ginzburgOriginalRetraction_ginzburgThreeArrowRelator_mem_jacobianRelIdeal
    (W : pathAlgebra k Q) {i j : GinzburgQuiver Q} (e : i ⟶ j) :
    ginzburgOriginalRetraction k (ginzburgThreeArrowRelator k W e) ∈ jacobianRelIdeal k W := by
  induction e using GinzburgQuiver.hom_induction with
  | double a =>
      rcases a with a | a
      · rw [ginzburgThreeArrowRelator_double_inl, map_zero]; exact zero_mem _
      · rw [ginzburgThreeArrowRelator_double_inr, ginzburgOriginalRetraction_ginzburgOriginalMap]
        exact cyclicDerivative_mem_jacobianRelIdeal k W a
  | loop i =>
      rw [ginzburgThreeArrowRelator_loop,
        ginzburgOriginalRetraction_ginzburgMap_localPreprojectiveRelator]
      exact zero_mem _

/-- **Coboundary projection**: every boundary `d_W(z)` of `Γ₃(Q, W)` projects into the two-sided
Jacobian ideal `jacobianRelIdeal k W` under `ginzburgOriginalRetraction`. -/
theorem ginzburgOriginalRetraction_ginzburgThreeDifferential_mem_jacobianRelIdeal
    (W : pathAlgebra k Q) (z : pathAlgebra k (GinzburgQuiver Q)) :
    ginzburgOriginalRetraction k (ginzburgThreeDifferential k W z) ∈ jacobianRelIdeal k W := by
  rw [← mkJacobianAlgHom_eq_zero_iff]
  have hpath : ∀ {a b : GinzburgQuiver Q} (p : Path a b),
      mkJacobianAlgHom k W
        (ginzburgOriginalRetraction k (ginzburgThreeDifferential k W (ofPath ⟨a, b, p⟩))) = 0 := by
    intro a b p; induction p with
    | nil =>
        rw [← vertexIdempotent_eq_ofPath, ginzburgThreeDifferential_vertexIdempotent,
          map_zero, map_zero]
    | cons p e ih =>
        have he : mkJacobianAlgHom k W
            (ginzburgOriginalRetraction k (ginzburgThreeArrowRelator k W e)) = 0 :=
          (mkJacobianAlgHom_eq_zero_iff k W).mpr
            (ginzburgOriginalRetraction_ginzburgThreeArrowRelator_mem_jacobianRelIdeal k W e)
        rw [← ofArrow_mul_ofPath, ginzburgThreeDifferential_ofArrow_mul]
        simp [Units.smul_def, he, ih]
  induction z using induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]
  | single y c => rw [single_eq_smul_ofPath, map_smul, map_smul, map_smul, hpath y.2.2, smul_zero]

/-- Quotient-vanishing form of coboundary projection:
`mkJacobianAlgHom k W (ginzburgOriginalRetraction k (ginzburgThreeDifferential k W z)) = 0`. -/
@[simp, grind =]
theorem mkJacobianAlgHom_ginzburgOriginalRetraction_ginzburgThreeDifferential
    (W : pathAlgebra k Q) (z : pathAlgebra k (GinzburgQuiver Q)) :
    mkJacobianAlgHom k W (ginzburgOriginalRetraction k (ginzburgThreeDifferential k W z)) = 0 :=
  (mkJacobianAlgHom_eq_zero_iff k W).mpr
    (ginzburgOriginalRetraction_ginzburgThreeDifferential_mem_jacobianRelIdeal k W z)

/-- **DG algebra augmentation** `Γ₃(Q, W) → (JacobianAlgebra k W, 0)`: the composite
`mkJacobianAlgHom k W ∘ ginzburgOriginalRetraction k` is a morphism of differential graded algebras
onto `JacobianAlgebra k W` equipped with `trivialGrading` and zero differential. -/
noncomputable def ginzburgThreeToJacobianDGAlgHom (W : pathAlgebra k Q) :
    DGAlgHom (isDGAlgebra_ginzburgThreeDifferential k W)
      (isDGAlgebra_zero (trivialGrading k (JacobianAlgebra k W))) where
  toGradedAlgHom :=
    { toAlgHom := (mkJacobianAlgHom k W).comp (ginzburgOriginalRetraction k)
      map_mem := fun {n x} hx ↦ by
        rw [mem_trivialGrading_iff]
        by_cases hn : n = 0
        · exact Or.inl hn
        · right
          change mkJacobianAlgHom k W (ginzburgOriginalRetraction k x) = 0
          rw [ginzburgOriginalRetraction_eq_zero_of_mem_gradeBy_ne_zero k hn hx, map_zero] }
  map_d' z := by
    change 0 = mkJacobianAlgHom k W
      (ginzburgOriginalRetraction k (ginzburgThreeDifferential k W z))
    exact (mkJacobianAlgHom_ginzburgOriginalRetraction_ginzburgThreeDifferential k W z).symm

/-- Underlying evaluation of `ginzburgThreeToJacobianDGAlgHom`. -/
@[simp, grind =]
theorem ginzburgThreeToJacobianDGAlgHom_apply (W : pathAlgebra k Q)
    (z : pathAlgebra k (GinzburgQuiver Q)) :
    ginzburgThreeToJacobianDGAlgHom k W z =
      mkJacobianAlgHom k W (ginzburgOriginalRetraction k z) := by
  simp [ginzburgThreeToJacobianDGAlgHom]

private noncomputable def ginzburgOriginalMapCycles (W : pathAlgebra k Q) :
    pathAlgebra k Q →ₐ[k] (isDGAlgebra_ginzburgThreeDifferential k W).cycles :=
  (ginzburgOriginalMap k).codRestrict _ fun x ↦
    (isDGAlgebra_ginzburgThreeDifferential k W).mem_cycles.mpr
      (ginzburgThreeDifferential_ginzburgOriginalMap k W x)

/-- The canonical `k`-algebra homomorphism `Φ_W : JacobianAlgebra k W →ₐ[k] H•(Γ₃(Q, W))` induced by
`ι_Q : pathAlgebra k Q → ker(d_W)`, well-defined since `ι_Q(∂_a W) = d_W(ι*(a))` is a boundary. -/
noncomputable def jacobianToGinzburgThreeCohomology (W : pathAlgebra k Q) :
    JacobianAlgebra k W →ₐ[k] (isDGAlgebra_ginzburgThreeDifferential k W).Cohomology :=
  liftJacobianAlgHom k
    ((Ideal.Quotient.mkₐ k _).comp (ginzburgOriginalMapCycles k W)) fun i j a ↦ by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        ← (isDGAlgebra_ginzburgThreeDifferential k W).quotientMk_map_eq_zero
          (ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i))]
      exact congrArg _ (Subtype.ext (ginzburgThreeDifferential_ofArrow_reverse k W a).symm)

/-- `jacobianToGinzburgThreeCohomology` sends the Jacobian class of `u ∈ pathAlgebra k Q` to the
cohomology class of the cycle `ginzburgOriginalMap k u`. -/
@[simp, grind =]
theorem jacobianToGinzburgThreeCohomology_mk (W : pathAlgebra k Q) (u : pathAlgebra k Q) :
    jacobianToGinzburgThreeCohomology k W (mkJacobianAlgHom k W u) =
      Ideal.Quotient.mk (isDGAlgebra_ginzburgThreeDifferential k W).boundaries.asIdeal
        ⟨ginzburgOriginalMap k u,
          (isDGAlgebra_ginzburgThreeDifferential k W).mem_cycles.mpr
            (ginzburgThreeDifferential_ginzburgOriginalMap k W u)⟩ := by
  rw [jacobianToGinzburgThreeCohomology, liftJacobianAlgHom_mkJacobianAlgHom, AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk]
  exact congrArg _ (Subtype.ext (AlgHom.coe_codRestrict _ _ _ u))

/-- The canonical `k`-algebra homomorphism `Ψ_W : H•(Γ₃(Q, W)) →ₐ[k] JacobianAlgebra k W` induced on
cycles by `mkJacobianAlgHom k W ∘ ginzburgOriginalRetraction k`, well-defined because every
boundary retracts into `jacobianRelIdeal k W`. -/
noncomputable def ginzburgThreeCohomologyToJacobian (W : pathAlgebra k Q) :
    (isDGAlgebra_ginzburgThreeDifferential k W).Cohomology →ₐ[k] JacobianAlgebra k W :=
  Ideal.Quotient.liftₐ _
    (((mkJacobianAlgHom k W).comp (ginzburgOriginalRetraction k)).comp
      (isDGAlgebra_ginzburgThreeDifferential k W).cycles.val) fun z hz ↦ by
    obtain ⟨a, ha⟩ := (isDGAlgebra_ginzburgThreeDifferential k W).mem_boundaries.mp
      (TwoSidedIdeal.mem_asIdeal.mp hz)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.coe_val, ← ha]
    exact mkJacobianAlgHom_ginzburgOriginalRetraction_ginzburgThreeDifferential k W a

/-- `ginzburgThreeCohomologyToJacobian` sends the cohomology class of a cycle `z` to
`mkJacobianAlgHom k W (ginzburgOriginalRetraction k z)`. -/
@[simp, grind =]
theorem ginzburgThreeCohomologyToJacobian_mk (W : pathAlgebra k Q)
    (z : (isDGAlgebra_ginzburgThreeDifferential k W).cycles) :
    ginzburgThreeCohomologyToJacobian k W
        (Ideal.Quotient.mk (isDGAlgebra_ginzburgThreeDifferential k W).boundaries.asIdeal z) =
      mkJacobianAlgHom k W (ginzburgOriginalRetraction k z) :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

/-- **Left-inverse identity** `Ψ_W ∘ Φ_W = id` on `JacobianAlgebra k W`. -/
@[simp, grind =]
theorem ginzburgThreeCohomologyToJacobian_comp_jacobianToGinzburgThreeCohomology
    (W : pathAlgebra k Q) :
    (ginzburgThreeCohomologyToJacobian k W).comp (jacobianToGinzburgThreeCohomology k W) =
      AlgHom.id k (JacobianAlgebra k W) := by
  ext x; obtain ⟨u, rfl⟩ := mkJacobianAlgHom_surjective k W x
  rw [AlgHom.comp_apply, jacobianToGinzburgThreeCohomology_mk,
    ginzburgThreeCohomologyToJacobian_mk, ginzburgOriginalRetraction_ginzburgOriginalMap,
    AlgHom.id_apply]

/-- Pointwise retraction `Ψ_W (Φ_W x) = x` for every `x ∈ JacobianAlgebra k W`. -/
@[simp, grind =]
theorem ginzburgThreeCohomologyToJacobian_jacobianToGinzburgThreeCohomology
    (W : pathAlgebra k Q) (x : JacobianAlgebra k W) :
    ginzburgThreeCohomologyToJacobian k W (jacobianToGinzburgThreeCohomology k W x) = x := by
  rw [← AlgHom.comp_apply,
    ginzburgThreeCohomologyToJacobian_comp_jacobianToGinzburgThreeCohomology, AlgHom.id_apply]

/-- `jacobianToGinzburgThreeCohomology k W` is injective into `H•(Γ₃(Q, W))`. -/
theorem jacobianToGinzburgThreeCohomology_injective (W : pathAlgebra k Q) :
    Function.Injective (jacobianToGinzburgThreeCohomology k W) :=
  Function.LeftInverse.injective
    (ginzburgThreeCohomologyToJacobian_jacobianToGinzburgThreeCohomology k W)

/-- `ginzburgThreeCohomologyToJacobian k W` is surjective onto `JacobianAlgebra k W`. -/
theorem ginzburgThreeCohomologyToJacobian_surjective (W : pathAlgebra k Q) :
    Function.Surjective (ginzburgThreeCohomologyToJacobian k W) :=
  Function.RightInverse.surjective
    (ginzburgThreeCohomologyToJacobian_jacobianToGinzburgThreeCohomology k W)

/-- **Exact image in cohomology**: the range of `jacobianToGinzburgThreeCohomology k W` inside
`H•(Γ₃(Q, W))` is precisely the degree-`0` cohomology piece `H⁰(Γ₃(Q, W))`. -/
theorem mem_range_jacobianToGinzburgThreeCohomology_iff (W : pathAlgebra k Q)
    {c : (isDGAlgebra_ginzburgThreeDifferential k W).Cohomology} :
    c ∈ (jacobianToGinzburgThreeCohomology k W).range ↔
      c ∈ (isDGAlgebra_ginzburgThreeDifferential k W).cohomologyGrading 0 := by
  rw [AlgHom.mem_range, IsDGAlgebra.mem_cohomologyGrading]
  constructor
  · rintro ⟨y, rfl⟩; obtain ⟨u, rfl⟩ := mkJacobianAlgHom_surjective k W y
    exact ⟨_, ginzburgOriginalMap_mem_gradeBy_ginzburgThreeDegree u,
      (jacobianToGinzburgThreeCohomology_mk k W u).symm⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨mkJacobianAlgHom k W (ginzburgOriginalRetraction k z), ?_⟩
    rw [jacobianToGinzburgThreeCohomology_mk]
    exact congrArg _ (Subtype.ext (ginzburgOriginalMap_ginzburgOriginalRetraction_of_mem k hz))

/-- **Zeroth cohomology of `Γ₃(Q, W)` is the Jacobian algebra**: canonical `k`-algebra isomorphism
`JacobianAlgebra k W ≃ₐ[k] H⁰(Γ₃(Q, W))` induced by `ι_Q` and `π_Q`. -/
noncomputable def jacobianEquivGinzburgThreeCohomologyZero (W : pathAlgebra k Q) :
    JacobianAlgebra k W ≃ₐ[k]
      (isDGAlgebra_ginzburgThreeDifferential k W).cohomologyGrading 0 :=
  AlgEquiv.ofBijective
    ((jacobianToGinzburgThreeCohomology k W).codRestrict
      (@SetLike.GradeZero.subalgebra _ _ _ _ _ _ _
        (isDGAlgebra_ginzburgThreeDifferential k W).cohomologyGrading
        (IsDGAlgebra.instGradedAlgebraCohomologyGrading _).toGradedMonoid)
      fun x ↦ (mem_range_jacobianToGinzburgThreeCohomology_iff k W).mp ⟨x, rfl⟩)
    ⟨fun _ _ h ↦ jacobianToGinzburgThreeCohomology_injective k W (congrArg Subtype.val h),
      fun z ↦ by
        obtain ⟨x, hx⟩ :=
          (AlgHom.mem_range _).mp ((mem_range_jacobianToGinzburgThreeCohomology_iff k W).mpr z.2)
        exact ⟨x, Subtype.ext hx⟩⟩

/-- Forgetting the degree-`0` subtype, `jacobianEquivGinzburgThreeCohomologyZero k W` agrees with
`jacobianToGinzburgThreeCohomology k W`. -/
@[simp, grind =]
theorem coe_jacobianEquivGinzburgThreeCohomologyZero_apply (W : pathAlgebra k Q)
    (x : JacobianAlgebra k W) :
    (jacobianEquivGinzburgThreeCohomologyZero k W x :
        (isDGAlgebra_ginzburgThreeDifferential k W).Cohomology) =
      jacobianToGinzburgThreeCohomology k W x := by
  rfl

/-- The inverse of `jacobianEquivGinzburgThreeCohomologyZero k W` acts on degree-`0` cohomology
classes via `ginzburgThreeCohomologyToJacobian k W`. -/
@[simp, grind =]
theorem jacobianEquivGinzburgThreeCohomologyZero_symm_apply (W : pathAlgebra k Q)
    (z : (isDGAlgebra_ginzburgThreeDifferential k W).cohomologyGrading 0) :
    (jacobianEquivGinzburgThreeCohomologyZero k W).symm z =
      ginzburgThreeCohomologyToJacobian k W z := by
  obtain ⟨x, rfl⟩ := (jacobianEquivGinzburgThreeCohomologyZero k W).surjective z
  rw [AlgEquiv.symm_apply_apply, coe_jacobianEquivGinzburgThreeCohomologyZero_apply,
    ginzburgThreeCohomologyToJacobian_jacobianToGinzburgThreeCohomology]

/-- Canonical `k`-algebra isomorphism `H⁰(Γ₃(Q, W + (x y - y x))) ≃ₐ[k] H⁰(Γ₃(Q, W))` expressing
commutator invariance of degree-`0` Ginzburg cohomology. -/
noncomputable def ginzburgThreeCohomologyZeroCommutatorEquiv (W x y : pathAlgebra k Q) :
    (isDGAlgebra_ginzburgThreeDifferential k (W + (x * y - y * x))).cohomologyGrading 0 ≃ₐ[k]
      (isDGAlgebra_ginzburgThreeDifferential k W).cohomologyGrading 0 :=
  ((jacobianEquivGinzburgThreeCohomologyZero k (W + (x * y - y * x))).symm.trans
    (jacobianAlgebraCommutatorEquiv k W x y)).trans
    (jacobianEquivGinzburgThreeCohomologyZero k W)

/-- `ginzburgThreeCohomologyZeroCommutatorEquiv` intertwines the canonical Jacobian-to-`H⁰`
isomorphisms. -/
@[simp, grind =]
theorem ginzburgThreeCohomologyZeroCommutatorEquiv_jacobianEquiv (W x y u : pathAlgebra k Q) :
    ginzburgThreeCohomologyZeroCommutatorEquiv k W x y
      (jacobianEquivGinzburgThreeCohomologyZero k (W + (x * y - y * x))
        (mkJacobianAlgHom k (W + (x * y - y * x)) u)) =
      jacobianEquivGinzburgThreeCohomologyZero k W (mkJacobianAlgHom k W u) := by
  simp [ginzburgThreeCohomologyZeroCommutatorEquiv]

end DifferentialAndCohomology

/-! ### Zero potential, Calabi-Yau three-loop instantiation, and nontriviality -/

section ZeroPotential

variable (k : Type w) {Q : Type u} [CommRing k] [Quiver.{v} Q]

/-- At `W = 0`, the two-sided Jacobian ideal vanishes. -/
theorem jacobianRelIdeal_zero : jacobianRelIdeal k (0 : pathAlgebra k Q) = ⊥ := by
  rw [eq_bot_iff, jacobianRelIdeal_def, TwoSidedIdeal.span_le]
  rintro z ⟨i, j, a, rfl⟩; rw [map_zero]; exact Set.mem_singleton 0

scoped[PaperLib.RepresentationTheory.Quiver] attribute [simp, grind =] jacobianRelIdeal_zero

variable (Q) [Finite Q]

/-- Canonical `k`-algebra isomorphism `JacobianAlgebra k 0 ≃ₐ[k] pathAlgebra k Q`. -/
noncomputable def jacobianAlgebraZeroEquiv :
    JacobianAlgebra k (0 : pathAlgebra k Q) ≃ₐ[k] pathAlgebra k Q :=
  (Ideal.quotientEquivAlgOfEq k
    (by rw [jacobianRelIdeal_zero, TwoSidedIdeal.bot_asIdeal])).trans
    (AlgEquiv.quotientBot k (pathAlgebra k Q))

/-- Forward evaluation of `jacobianAlgebraZeroEquiv` on quotient classes. -/
@[simp, grind =]
theorem jacobianAlgebraZeroEquiv_mk (u : pathAlgebra k Q) :
    jacobianAlgebraZeroEquiv k Q (mkJacobianAlgHom k (0 : pathAlgebra k Q) u) = u := by
  rw [jacobianAlgebraZeroEquiv, AlgEquiv.trans_apply, mkJacobianAlgHom_def,
    Ideal.quotientEquivAlgOfEq_mk]; rfl

/-- Inverse evaluation of `jacobianAlgebraZeroEquiv` on path-algebra elements. -/
@[simp, grind =]
theorem jacobianAlgebraZeroEquiv_symm_apply (u : pathAlgebra k Q) :
    (jacobianAlgebraZeroEquiv k Q).symm u = mkJacobianAlgHom k (0 : pathAlgebra k Q) u :=
  (jacobianAlgebraZeroEquiv k Q).injective
    (by rw [AlgEquiv.apply_symm_apply, jacobianAlgebraZeroEquiv_mk])

end ZeroPotential

section ZeroPotentialCohomology

variable (k : Type w) (Q : Type u) [CommRing k] [Quiver.{v} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

/-- Canonical `k`-algebra isomorphism `pathAlgebra k Q ≃ₐ[k] H⁰(Γ₃(Q, 0))` at `W = 0`. -/
noncomputable def pathAlgebraEquivGinzburgThreeCohomologyZero :
    pathAlgebra k Q ≃ₐ[k]
      (isDGAlgebra_ginzburgThreeDifferential k (0 : pathAlgebra k Q)).cohomologyGrading 0 :=
  (jacobianAlgebraZeroEquiv k Q).symm.trans
    (jacobianEquivGinzburgThreeCohomologyZero k (0 : pathAlgebra k Q))

/-- Underlying cohomology class produced by `pathAlgebraEquivGinzburgThreeCohomologyZero`. -/
@[simp, grind =]
theorem coe_pathAlgebraEquivGinzburgThreeCohomologyZero_apply (u : pathAlgebra k Q) :
    (pathAlgebraEquivGinzburgThreeCohomologyZero k Q u :
        (isDGAlgebra_ginzburgThreeDifferential k (0 : pathAlgebra k Q)).Cohomology) =
      Ideal.Quotient.mk
        (isDGAlgebra_ginzburgThreeDifferential k (0 : pathAlgebra k Q)).boundaries.asIdeal
        ⟨ginzburgOriginalMap k u,
          (isDGAlgebra_ginzburgThreeDifferential k _).mem_cycles.mpr
            (ginzburgThreeDifferential_ginzburgOriginalMap k _ u)⟩ := by
  simp [pathAlgebraEquivGinzburgThreeCohomologyZero]

end ZeroPotentialCohomology

section CalabiYauThreeLoop

/-- **Three-loop Calabi-Yau Ginzburg `H⁰` isomorphism**: for the three-loop quiver `ThreeLoopQuiver`
and cubic potential `W_CY = x y z - x z y`, the degree-`0` cohomology of `Γ₃(ThreeLoopQuiver, W_CY)`
is canonically isomorphic as a `k`-algebra to the polynomial ring `MvPolynomial (Fin 3) k`. -/
noncomputable def calabiYauThreeLoopGinzburgThreeCohomologyZeroAlgEquiv
    (k : Type*) [CommRing k] :
    (isDGAlgebra_ginzburgThreeDifferential k (calabiYauCubicPotential k)).cohomologyGrading 0 ≃ₐ[k]
      MvPolynomial (Fin 3) k :=
  (jacobianEquivGinzburgThreeCohomologyZero k (calabiYauCubicPotential k)).symm.trans
    (calabiYauThreeLoopJacobianAlgEquiv k)

/-- Inverse action of `calabiYauThreeLoopGinzburgThreeCohomologyZeroAlgEquiv` on `X i`. -/
@[simp, grind =]
theorem coe_calabiYauThreeLoopGinzburgThreeCohomologyZeroAlgEquiv_symm_X
    (k : Type*) [CommRing k] (i : Fin 3) :
    ((calabiYauThreeLoopGinzburgThreeCohomologyZeroAlgEquiv k).symm (MvPolynomial.X i) :
        (isDGAlgebra_ginzburgThreeDifferential k (calabiYauCubicPotential k)).Cohomology) =
      jacobianToGinzburgThreeCohomology k (calabiYauCubicPotential k)
        (mkJacobianAlgHom k (calabiYauCubicPotential k) (ofArrow (ThreeLoopQuiver.arrow i))) := by
  simp [calabiYauThreeLoopGinzburgThreeCohomologyZeroAlgEquiv]

/-- **Nontrivial potential dependence of `d_W`**: over any nontrivial commutative ring `k`, the
three-dimensional Ginzburg differential of the Calabi-Yau cubic potential
`calabiYauCubicPotential k` is distinct from that of the zero potential `0`. -/
theorem ginzburgThreeDifferential_calabiYauCubicPotential_ne_zero
    (k : Type*) [CommRing k] [Nontrivial k] :
    ginzburgThreeDifferential k (calabiYauCubicPotential k) ≠
      ginzburgThreeDifferential k (0 : pathAlgebra k ThreeLoopQuiver) := by
  intro h
  have heval := LinearMap.congr_fun h
    (ofArrow (GinzburgHom.double (Sum.inr (ThreeLoopQuiver.arrow 0)) :
      GinzburgHom ThreeLoopQuiver ThreeLoopQuiver.vertex ThreeLoopQuiver.vertex))
  rw [ginzburgThreeDifferential_ofArrow_reverse, ginzburgThreeDifferential_ofArrow_reverse,
    map_zero, map_zero] at heval
  have hderiv : cyclicDerivative k (ThreeLoopQuiver.arrow 0) (calabiYauCubicPotential k) = 0 :=
    ginzburgOriginalMap_injective k (heval.trans (map_zero _).symm)
  rw [cyclicDerivative_calabiYauCubicPotential_zero] at hderiv
  have h12 : (ofArrow (ThreeLoopQuiver.arrow 1) * ofArrow (ThreeLoopQuiver.arrow 2) :
      pathAlgebra k ThreeLoopQuiver) ≠
      ofArrow (ThreeLoopQuiver.arrow 2) * ofArrow (ThreeLoopQuiver.arrow 1) := by
    have hmul (i j : Fin 3) : (ofArrow (ThreeLoopQuiver.arrow i) *
        ofArrow (ThreeLoopQuiver.arrow j) : pathAlgebra k ThreeLoopQuiver) =
        ofPath ⟨ThreeLoopQuiver.vertex, ThreeLoopQuiver.vertex,
          (ThreeLoopQuiver.arrow j).toPath.cons (ThreeLoopQuiver.arrow i)⟩ := by
      rw [ofArrow_eq_ofPath (ThreeLoopQuiver.arrow j), ofArrow_mul_ofPath]
    rw [hmul 1 2, hmul 2 1]; intro hp
    have hidx := (linearIndependent_ofPath k ThreeLoopQuiver).injective hp
    have hcons : ((ThreeLoopQuiver.arrow 2).toPath.cons (ThreeLoopQuiver.arrow 1)) =
        ((ThreeLoopQuiver.arrow 1).toPath.cons (ThreeLoopQuiver.arrow 2)) :=
      eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 hidx).2)).2
    exact ThreeLoopQuiver.arrow_injective.ne (by decide)
      (eq_of_heq (_root_.Quiver.Path.hom_heq_of_cons_eq_cons hcons))
  exact h12 (sub_eq_zero.mp hderiv)

private theorem gradeBy_ginzburgThreeDegree_ne_bot_of_arrow (k : Type*) [Semiring k] [Nontrivial k]
    {Q : Type*} [Quiver Q] {u v : GinzburgQuiver Q} (e : u ⟶ v) {n : ℤ}
    (he : ginzburgThreeDegree e = n) :
    gradeBy (Q := GinzburgQuiver Q) k ginzburgThreeDegree n ≠ ⊥ := by
  intro hbot
  have hmem : (ofArrow e : pathAlgebra k (GinzburgQuiver Q)) ∈
      gradeBy k ginzburgThreeDegree n := by
    simpa [he] using ofArrow_mem_gradeBy (k := k) ginzburgThreeDegree e
  rw [hbot, Submodule.mem_bot, ofArrow_eq_ofPath] at hmem
  exact (linearIndependent_ofPath k (GinzburgQuiver Q)).ne_zero _ hmem

/-- **Nontrivial negative-degree pieces**: over any nontrivial semiring `k`, the degree `-1` and
`-2` submodules of `pathAlgebra k (GinzburgQuiver ThreeLoopQuiver)` are nonzero, contrasting with
the vanishing of all positive degrees. -/
theorem gradeBy_ginzburgThreeDegree_neg_one_ne_bot_threeLoop (k : Type*) [Semiring k]
    [Nontrivial k] :
    gradeBy (Q := GinzburgQuiver ThreeLoopQuiver) k ginzburgThreeDegree (-1) ≠ ⊥ ∧
      gradeBy (Q := GinzburgQuiver ThreeLoopQuiver) k ginzburgThreeDegree (-2) ≠ ⊥ :=
  ⟨gradeBy_ginzburgThreeDegree_ne_bot_of_arrow k
      (GinzburgHom.double (Sum.inr (ThreeLoopQuiver.arrow 0)) :
        GinzburgHom ThreeLoopQuiver ThreeLoopQuiver.vertex ThreeLoopQuiver.vertex)
      (ginzburgThreeDegree_double_inr _),
    gradeBy_ginzburgThreeDegree_ne_bot_of_arrow k
      (GinzburgHom.loop ThreeLoopQuiver.vertex) (ginzburgThreeDegree_loop _)⟩

end CalabiYauThreeLoop

end PaperLib.RepresentationTheory.Quiver
