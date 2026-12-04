/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.DyerLashof.KroneckerSteenrod
public import PaperLib.AlgebraicTopology.DyerLashof.UnstableAlgebra
public import PaperLib.Meta.Megatheorem
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import PaperLib.AlgebraicTopology.SteenrodAlgebra.SingularSteenrod

/-!
# Steenrod Operations and the Dyer–Lashof–Nishida Algebra $H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$

This module develops the universal evaluation interface for May's free unstable Dyer–Lashof algebra
$\mathbb{P}_0$, constructs natural mod-$2$ Steenrod operations on singular cohomology and homology
under standard Lean axioms, packages the Dyer–Lashof–Nishida structure of
$H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$, and derives their standard algebraic and homological
consequences.

## Main definitions

* `PaperLib.AlgebraicTopology.ZMod2CommAlgebraStruct`: commutative associative
  $\mathbb{Z}/2\mathbb{Z}$-bilinear multiplication with identity on an existing
  `AddCommGroup` and `Module (ZMod 2)`, promoting it to `CommRing` and `Algebra (ZMod 2)` without
  typeclass diamonds.
* `PaperLib.AlgebraicTopology.mayFreeEvalAt`: unique $\mathbb{Z}/2\mathbb{Z}$-algebra homomorphism
  $\iota_{x_0} \colon \mathbb{P}_0 \to A$ sending each strictly allowable generator $X_J$ to
  $Q^J(x_0)$.
* `PaperLib.TopCat.modTwoCohomologyMap`: contravariant pullback $f^*$ on mod-$2$ singular
  cohomology.
* `PaperLib.TopCat.IsNaturalModTwoSteenrodSystem`: predicate characterizing a natural system of
  mod-$2$ cohomological Steenrod squares $\mathrm{Sq}^r_n$ and Kronecker-dual downward homological
  Steenrod operations $P_r$ on `TopCat.{0}`.
* `PaperLib.AlgebraicTopology.IsQSZeroDyerLashofStructure`: predicate characterizing the Pontryagin
  loop product, inverse component class $[-1]$, unstable Kudo–Araki and Cartan–Nishida Dyer–Lashof
  operations $Q^s$, and group-completion localization $\mathbb{P}_0[X_{[]}^{-1}] \cong
  H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$.

## Main results

Under standard Lean axioms:
* `PaperLib.AlgebraicTopology.mayFreeEvalAt_mayToFreeUnstableLinear` and
  `PaperLib.AlgebraicTopology.mayFreeEvalAt_mayToFreeUnstableLinear_mayWord`: universal
  intertwining between May's linear transport $\Psi \colon \mathcal{R} \to \mathbb{P}_0$ and
  $\iota_{x_0}$ for any degree-$0$ class $x_0$ in an unstable graded Kudo–Araki Dyer–Lashof
  algebra.
* `PaperLib.AlgebraicTopology.linearIndependent_dyerLashofWord_of_injective_mayFreeEvalAt`: linear
  independence of $\{Q^I(x_0) \mid I \in \mathcal{B}_{\mathcal{R}}\}$ whenever $\iota_{x_0}$ is
  injective.
* `PaperLib.AlgebraicTopology.bijective_mayFreeEvalAt_mayFreeBasepoint`: base case on
  $\mathbb{P}_0$ at $x_0 = X_{[]}$.
* `PaperLib.AlgebraicTopology.not_isUnit_mayFreeBasepoint` and
  `PaperLib.AlgebraicTopology.not_injective_mayFreeEvalAt_gen_two`: hypothesis-sharpness
  counterexamples (non-invertibility of $X_{[]}$ prior to group completion, and failure of
  injectivity when $\deg(x_0) > 0$).
* `PaperLib.TopCat.modTwoCohomology_steenrod_existence`: existence of natural mod-$2$ Steenrod
  squares and Kronecker-dual downward homological Steenrod operations on all `X : TopCat.{0}`,
  proved directly from `PaperLib.AlgebraicTopology.SteenrodAlgebra.SingularSteenrod`, inducing the
  right $\mathcal{A}$-module structure
  `PaperLib.TopCat.instModuleModTwoSteenrodAlgebraOpModTwoHomology` and the annihilation criterion
  `PaperLib.TopCat.isModTwoSteenrodAnnihilated_iff_isSteenrodAnnihilated`.

Published literature pillars (`megatheorem`) and `@[megatheorem_corollary]` consequences:
* `PaperLib.AlgebraicTopology.qsZero_modTwoHomology_dyerLashof_structure`: Pontryagin algebra,
  Dyer–Lashof–Nishida structure, and group-completion localization on `QSZero.ModTwoHomology`,
  yielding `PaperLib.AlgebraicTopology.linearIndependent_dyerLashofWord_qsZeroClassOne` and
  `PaperLib.AlgebraicTopology.algebraicIndependent_qsZeroTranslatedGen`.

## References

* N. E. Steenrod, *Products of cocycles and extensions of mappings*, Ann. of Math. (2) **48**
  (1947), no. 2, 290–320, DOI `10.2307/1969172`.
* J. Adem, *The iteration of the Steenrod squares in algebraic topology*, Proc. Nat. Acad. Sci.
  U.S.A. **38** (1952), no. 8, 720–726, DOI `10.1073/pnas.38.8.720`.
* J.-P. Serre, *Cohomologie modulo 2 des complexes d'Eilenberg–MacLane*, Comment. Math. Helv.
  **27** (1953), 198–232, DOI `10.1007/bf02564562`.
* T. Kudo and S. Araki, *Topology of $H_n$-spaces and $H$-squaring operations*, Mem. Fac. Sci.
  Kyūsyū Univ. Ser. A **10** (1956), no. 2, 85–120, DOI `10.2206/kyushumfs.10.85`.
* E. Dyer and R. K. Lashof, *Homology of iterated loop spaces*, Amer. J. Math. **84** (1962),
  no. 1, 35–88, DOI `10.2307/2372804`.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies
  **50**, Princeton University Press, 1962, Chapters I, VII, and VIII,
  DOI `10.1515/9781400881673`.
* G. Nishida, *Cohomology operations in iterated loop spaces*, Proc. Japan Acad. **44** (1968),
  no. 3, 104–109, DOI `10.3792/pja/1195521291`.
* M. G. Barratt and S. B. Priddy, *On the homology of non-connected monoids and their associated
  groups*, Comment. Math. Helv. **47** (1972), 1–14, DOI `10.1007/bf02566785`.
* J. P. May, *The Geometry of Iterated Loop Spaces*, Lecture Notes in Mathematics **271**,
  Springer-Verlag, 1972, DOI `10.1007/bfb0067491`.
* F. R. Cohen, T. J. Lada, and J. P. May, *The Homology of Iterated Loop Spaces*, Lecture Notes
  in Mathematics **533**, Springer-Verlag, 1976, Part I, Theorems 1.1 and 4.2,
  DOI `10.1007/bfb0080464`.
* J. F. Adams, *Infinite Loop Spaces*, Annals of Mathematics Studies **90**, Princeton University
  Press, 1978, DOI `10.1515/9781400821259`.

## Tags

Steenrod squares, Dyer–Lashof operations, Nishida relations, infinite loop spaces, QS^0 homology,
Barratt–Priddy–Quillen theorem
-/

public section

open CategoryTheory AlgebraicTopology TopCat

/-! ### Part 1: Algebra Packaging, $\mathbb{P}_0$-Intertwining, Base Case, and Sharpness -/

namespace PaperLib.AlgebraicTopology

universe u

/-- Commutative, associative $\mathbb{Z}/2\mathbb{Z}$-bilinear multiplication with identity `one` on
an existing $\mathbb{Z}/2\mathbb{Z}$-module $M$, promoting $M$ to a `CommRing` and
`Algebra (ZMod 2)` with zero `AddCommGroup` or `Module (ZMod 2)` diamonds. -/
@[ext]
structure ZMod2CommAlgebraStruct (M : Type u) [AddCommGroup M] [Module (ZMod 2) M] : Type u where
  /-- Bilinear multiplication map $M \to_{\mathbb{F}_2} M \to_{\mathbb{F}_2} M$. -/
  mul : M →ₗ[ZMod 2] M →ₗ[ZMod 2] M
  /-- Multiplicative identity element $1 \in M$. -/
  one : M
  /-- Associativity $(x \cdot y) \cdot z = x \cdot (y \cdot z)$. -/
  mul_assoc : ∀ x y z : M, mul (mul x y) z = mul x (mul y z)
  /-- Left identity $1 \cdot x = x$. -/
  one_mul : ∀ x : M, mul one x = x
  /-- Commutativity $x \cdot y = y \cdot x$. -/
  mul_comm : ∀ x y : M, mul x y = mul y x

namespace ZMod2CommAlgebraStruct

variable {M : Type u} [AddCommGroup M] [Module (ZMod 2) M]

/-- Canonical `CommRing M` extending the existing `AddCommGroup M` definitionally. -/
@[expose, reducible] def toCommRing (S : ZMod2CommAlgebraStruct M) : CommRing M :=
  { (inferInstance : AddCommGroup M) with
    mul x y := S.mul x y
    one := S.one
    left_distrib x y z := map_add (S.mul x) y z
    right_distrib x y z := by
      change (S.mul (x + y)) z = S.mul x z + S.mul y z
      rw [map_add, LinearMap.add_apply]
    zero_mul x := by
      change (S.mul 0) x = 0
      rw [map_zero, LinearMap.zero_apply]
    mul_zero x := map_zero (S.mul x)
    mul_assoc := S.mul_assoc
    one_mul := S.one_mul
    mul_one x := (S.mul_comm x S.one).trans (S.one_mul x)
    mul_comm := S.mul_comm }

/-- Canonical `Algebra (ZMod 2) M` extending the existing `SMul (ZMod 2) M` definitionally via
`Algebra.ofModule`. -/
@[expose, reducible] def toAlgebra (S : ZMod2CommAlgebraStruct M) :
    @Algebra (ZMod 2) M _ S.toCommRing.toSemiring :=
  let _ : CommRing M := S.toCommRing
  Algebra.ofModule
    (fun r x y ↦ by
      change (S.mul (r • x)) y = r • S.mul x y
      rw [map_smul, LinearMap.smul_apply])
    (fun r x y ↦ map_smul (S.mul x) r y)

end ZMod2CommAlgebraStruct

section MayFreeEvaluation

/-- Unique $\mathbb{Z}/2\mathbb{Z}$-algebra homomorphism $\iota_{x_0} \colon \mathbb{P}_0 \to A$
sending each polynomial generator $X_J$ ($J \in \mathcal{G}_0$) to $Q^J(x_0)$. -/
@[expose] noncomputable def mayFreeEvalAt {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] (x₀ : A) : MayFreeUnstableAlgebra →ₐ[ZMod 2] A :=
  MvPolynomial.aeval (fun J : StrictlyAllowableGen ↦ dyerLashofWord J.1 x₀)

/-- `mayFreeEvalAt x₀` evaluates on `mayFreeGen J` to `dyerLashofWord J.1 x₀`. -/
@[simp, grind =] theorem mayFreeEvalAt_mayFreeGen {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] (x₀ : A) (J : StrictlyAllowableGen) :
    mayFreeEvalAt x₀ (mayFreeGen J) = dyerLashofWord J.1 x₀ := by
  simp [mayFreeEvalAt, mayFreeGen_def]

/-- `mayFreeEvalAt x₀` evaluates on the basepoint generator $X_{[]}$ to $x_0$. -/
@[simp, grind =] theorem mayFreeEvalAt_mayFreeBasepoint_apply {A : Type*} [CommRing A]
    [Algebra (ZMod 2) A] [DyerLashofOps A] (x₀ : A) :
    mayFreeEvalAt x₀ mayFreeBasepoint = x₀ := by
  simp [mayFreeBasepoint_def]

/-- Universal intertwining theorem (under standard Lean axioms): for any degree-$0$ class
$x_0 \in A_0$ in an unstable graded Kudo–Araki Dyer–Lashof algebra $A$, $\iota_{x_0} \circ \Psi$
agrees with evaluating the universal endomorphism lift `mayLiftHomogeneousEnd A` at $x_0$. -/
theorem mayFreeEvalAt_mayToFreeUnstableLinear {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [DyerLashofOps A] [DyerLashofGrading A] [IsUnstableDyerLashofAlgebra A] [IsKudoArakiAlgebra A]
    {x₀ : A} (hx₀ : x₀ ∈ dlHomogeneous (A := A) 0) (u : DyerLashofAlgebra) :
    mayFreeEvalAt x₀ (mayToFreeUnstableLinear u) =
      (mayLiftHomogeneousEnd A u ⟨x₀, le_dlHomogeneousSup 0 hx₀⟩ : A) := by
  let L₁ : DyerLashofAlgebra →ₗ[ZMod 2] A :=
    (mayFreeEvalAt x₀).toLinearMap.comp mayToFreeUnstableLinear
  let L₂ : DyerLashofAlgebra →ₗ[ZMod 2] A :=
    (dlHomogeneousSup A).subtype.comp
      ((LinearMap.applyₗ (R := ZMod 2)
        (⟨x₀, le_dlHomogeneousSup 0 hx₀⟩ : dlHomogeneousSup A)).comp
        (mayLiftHomogeneousEnd A).toLinearMap)
  change L₁ u = L₂ u
  refine LinearMap.congr_fun (mayAlgebraBasis.ext fun I ↦ ?_) u
  rw [← doublingEquiv.apply_symm_apply I]
  set p := doublingEquiv.symm I
  dsimp only [L₁, L₂]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Submodule.coe_subtype,
    LinearMap.applyₗ_apply_apply, mayAlgebraBasis_apply]
  rcases p with ⟨m, J⟩
  have hmemJ : dyerLashofWord J.1 x₀ ∈ dlHomogeneous (multiIndexDegree J.1) := by
    simpa using dyerLashofWord_mem_dlHomogeneous J.1 hx₀
  rw [mayToFreeUnstableLinear_doublingEquiv, map_pow, mayFreeEvalAt_mayFreeGen,
    coe_mayLiftHomogeneousEnd_mayWord_apply, doublingEquiv_apply_coe, dyerLashofWord_append_apply,
    dyerLashofWord_doublingPrefix_eq_pow hmemJ]

/-- For $x_0 \in A_0$, $\iota_{x_0}(\Psi(Q^I)) = Q^I(x_0)$ for every multi-index $I$. -/
@[simp, grind =] theorem mayFreeEvalAt_mayToFreeUnstableLinear_mayWord {A : Type*} [CommRing A]
    [Algebra (ZMod 2) A] [DyerLashofOps A] [DyerLashofGrading A] [IsUnstableDyerLashofAlgebra A]
    [IsKudoArakiAlgebra A] {x₀ : A} (hx₀ : x₀ ∈ dlHomogeneous (A := A) 0) (I : List ℕ) :
    mayFreeEvalAt x₀ (mayToFreeUnstableLinear (mayWord I)) = dyerLashofWord I x₀ := by
  rw [mayFreeEvalAt_mayToFreeUnstableLinear hx₀, coe_mayLiftHomogeneousEnd_mayWord_apply]

/-- Linear-independence criterion (under standard Lean axioms): if $x_0 \in A_0$ and
$\iota_{x_0} \colon \mathbb{P}_0 \to A$ is injective, then
$\{Q^I(x_0) \mid I \in \mathcal{B}_{\mathcal{R}}\}$ is $\mathbb{Z}/2\mathbb{Z}$-linearly
independent in $A$. -/
theorem linearIndependent_dyerLashofWord_of_injective_mayFreeEvalAt {A : Type*} [CommRing A]
    [Algebra (ZMod 2) A] [DyerLashofOps A] [DyerLashofGrading A] [IsUnstableDyerLashofAlgebra A]
    [IsKudoArakiAlgebra A] {x₀ : A} (hx₀ : x₀ ∈ dlHomogeneous (A := A) 0)
    (hinj : Function.Injective (mayFreeEvalAt x₀)) :
    LinearIndependent (ZMod 2) (fun I : AllowableBasisIndex ↦ dyerLashofWord I.1 x₀) := by
  let f : DyerLashofAlgebra →ₗ[ZMod 2] A :=
    (mayFreeEvalAt x₀).toLinearMap.comp mayToFreeUnstableLinear
  have hf : Function.Injective f := hinj.comp mayToFreeUnstableLinear_injective
  have hli := mayAlgebraBasis.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf)
  have hfn : (f ∘ mayAlgebraBasis) = (fun I : AllowableBasisIndex ↦ dyerLashofWord I.1 x₀) :=
    funext fun I ↦ by
      change mayFreeEvalAt x₀ (mayToFreeUnstableLinear (mayAlgebraBasis I)) = dyerLashofWord I.1 x₀
      rw [mayAlgebraBasis_apply, mayFreeEvalAt_mayToFreeUnstableLinear_mayWord hx₀]
  rwa [hfn] at hli

/-- Base case (under standard Lean axioms): on $\mathbb{P}_0$ at $x_0 = X_{[]}$,
`mayFreeEvalAt mayFreeBasepoint` is the identity $\mathbb{Z}/2\mathbb{Z}$-algebra endomorphism. -/
theorem mayFreeEvalAt_mayFreeBasepoint :
    mayFreeEvalAt (mayFreeBasepoint : MayFreeUnstableAlgebra) =
      AlgHom.id (ZMod 2) MayFreeUnstableAlgebra :=
  MvPolynomial.algHom_ext fun J ↦ by
    rw [← mayFreeGen_def, mayFreeEvalAt_mayFreeGen,
      dyerLashofWord_strictlyAllowableGen_mayFreeBasepoint, AlgHom.id_apply]

/-- Base case (under standard Lean axioms): `mayFreeEvalAt mayFreeBasepoint` on $\mathbb{P}_0$ is
bijective. -/
theorem bijective_mayFreeEvalAt_mayFreeBasepoint :
    Function.Bijective (mayFreeEvalAt (mayFreeBasepoint : MayFreeUnstableAlgebra)) := by
  rw [mayFreeEvalAt_mayFreeBasepoint]
  exact Function.bijective_id

/-- Hypothesis-sharpness counterexample (under standard Lean axioms; group-completion necessity):
in $\mathbb{P}_0$, the basepoint generator $X_{[]}$ is not a unit (`¬ IsUnit mayFreeBasepoint`), so
no element $[-1] \in \mathbb{P}_0$ satisfies $X_{[]} \cdot [-1] = 1$ prior to group completion. -/
theorem not_isUnit_mayFreeBasepoint : ¬ IsUnit (mayFreeBasepoint : MayFreeUnstableAlgebra) := by
  rintro ⟨u, hu⟩
  have h1 := congrArg MvPolynomial.constantCoeff hu
  have hmul := congrArg MvPolynomial.constantCoeff u.val_inv
  rw [map_mul, map_one, h1, mayFreeBasepoint_def, mayFreeGen_def, MvPolynomial.constantCoeff_X,
    zero_mul] at hmul
  exact zero_ne_one hmul

/-- Hypothesis-sharpness counterexample (under standard Lean axioms; necessity of degree $0$):
evaluating `mayFreeEvalAt` at the positive-degree generator $X_{[2]} \in (\mathbb{P}_0)_2$ kills
$X_{[1]} \neq 0$ by instability and therefore fails to be injective. -/
theorem not_injective_mayFreeEvalAt_gen_two :
    ¬ Function.Injective (mayFreeEvalAt
      (mayFreeGen ⟨[2], isAllowableMultiIndex_singleton 2 2, by decide⟩ :
        MayFreeUnstableAlgebra)) := by
  let J₁ : StrictlyAllowableGen := ⟨[1], isAllowableMultiIndex_singleton 2 1, by decide⟩
  let J₂ : StrictlyAllowableGen := ⟨[2], isAllowableMultiIndex_singleton 2 2, by decide⟩
  intro hinj
  have hdeg2 : mayFreeGen J₂ ∈ dlHomogeneous (A := MayFreeUnstableAlgebra) 2 :=
    mayFreeGen_mem_dlHomogeneous J₂
  have heval0 : mayFreeEvalAt (mayFreeGen J₂) (mayFreeGen J₁) = 0 := by
    rw [mayFreeEvalAt_mayFreeGen]
    change DyerLashofOps.dyerLashof 1 (mayFreeGen J₂) = 0
    exact IsUnstableDyerLashofAlgebra.dyerLashof_eq_zero_of_lt (by decide : 1 < 2) hdeg2
  have hX0 : mayFreeGen J₁ = 0 := hinj (heval0.trans (map_zero _).symm)
  exact MvPolynomial.X_ne_zero J₁ hX0

end MayFreeEvaluation

end PaperLib.AlgebraicTopology

/-! ### Part 2: Specification Predicates and Canonical Steenrod Megatheorem -/

namespace PaperLib.TopCat

/-- Contravariant pullback linear map $f^* \colon H^n(Y; \mathbb{Z}/2\mathbb{Z}) \to
H^n(X; \mathbb{Z}/2\mathbb{Z})$ on `modTwoCohomology`. -/
noncomputable abbrev modTwoCohomologyMap {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    Y.modTwoCohomology n →ₗ[ZMod 2] X.modTwoCohomology n :=
  (TopCat.singularCohomologyMap f n).hom

/-- Predicate packaging a natural system of mod-$2$ cohomological Steenrod squares and
Kronecker-dual downward homological Steenrod operations across all topological spaces
`X : TopCat.{0}`. -/
@[expose] def IsNaturalModTwoSteenrodSystem
    (sqInst : ∀ X : TopCat.{0}, AlgebraicTopology.SteenrodSquares X.modTwoCohomology)
    (dualInst : ∀ X : TopCat.{0},
      AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology) : Prop :=
  (∀ X : TopCat.{0},
    @AlgebraicTopology.IsSteenrodAlgebra X.modTwoCohomology _ _ (sqInst X)) ∧
  (∀ X : TopCat.{0},
    (@modTwoGradedSqModule X (sqInst X)).SatisfiesGradedAdem) ∧
  (∀ X : TopCat.{0},
    @IsKroneckerDualSteenrod X (sqInst X) (dualInst X)) ∧
  (∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (r n : ℕ) (α : Y.modTwoCohomology n),
    modTwoCohomologyMap f (n + r)
      (@AlgebraicTopology.SteenrodSquares.sq _ _ (sqInst Y) r n α) =
    @AlgebraicTopology.SteenrodSquares.sq _ _ (sqInst X) r n
      (modTwoCohomologyMap f n α)) ∧
  (∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ) (z : X.ModTwoHomology),
    modTwoHomologyMap f
      (@AlgebraicTopology.steenrodP (ZMod 2) X.ModTwoHomology _ _ _ (dualInst X) r z) =
    @AlgebraicTopology.steenrodP (ZMod 2) Y.ModTwoHomology _ _ _ (dualInst Y) r
      (modTwoHomologyMap f z))

/-- Unbundled characterization of `PaperLib.TopCat.IsNaturalModTwoSteenrodSystem`. -/
@[grind =] theorem isNaturalModTwoSteenrodSystem_iff
    (sqInst : ∀ X : TopCat.{0}, AlgebraicTopology.SteenrodSquares X.modTwoCohomology)
    (dualInst : ∀ X : TopCat.{0},
      AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology) :
    IsNaturalModTwoSteenrodSystem sqInst dualInst ↔
      (∀ X : TopCat.{0},
        @AlgebraicTopology.IsSteenrodAlgebra X.modTwoCohomology _ _ (sqInst X)) ∧
      (∀ X : TopCat.{0},
        (@modTwoGradedSqModule X (sqInst X)).SatisfiesGradedAdem) ∧
      (∀ X : TopCat.{0},
        @IsKroneckerDualSteenrod X (sqInst X) (dualInst X)) ∧
      (∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (r n : ℕ) (α : Y.modTwoCohomology n),
        modTwoCohomologyMap f (n + r)
          (@AlgebraicTopology.SteenrodSquares.sq _ _ (sqInst Y) r n α) =
        @AlgebraicTopology.SteenrodSquares.sq _ _ (sqInst X) r n
          (modTwoCohomologyMap f n α)) ∧
      (∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ) (z : X.ModTwoHomology),
        modTwoHomologyMap f
          (@AlgebraicTopology.steenrodP (ZMod 2) X.ModTwoHomology _ _ _ (dualInst X) r z) =
        @AlgebraicTopology.steenrodP (ZMod 2) Y.ModTwoHomology _ _ _ (dualInst Y) r
          (modTwoHomologyMap f z)) :=
  Iff.rfl

namespace IsNaturalModTwoSteenrodSystem

/-- Steenrod algebra axioms (`Sq^0 = id`, `Sq^n_n(α) = α ⌣ α`, unstability, Cartan formula). -/
theorem isSteenrodAlgebra
    {sqInst : ∀ X : TopCat.{0}, AlgebraicTopology.SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0},
      AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (h : IsNaturalModTwoSteenrodSystem sqInst dualInst) (X : TopCat.{0}) :
    @AlgebraicTopology.IsSteenrodAlgebra X.modTwoCohomology _ _ (sqInst X) :=
  h.1 X

/-- Graded mod-$2$ Adem relations on `X.modTwoCohomology`. -/
theorem satisfiesGradedAdem
    {sqInst : ∀ X : TopCat.{0}, AlgebraicTopology.SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0},
      AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (h : IsNaturalModTwoSteenrodSystem sqInst dualInst) (X : TopCat.{0}) :
    (@modTwoGradedSqModule X (sqInst X)).SatisfiesGradedAdem :=
  h.2.1 X

/-- Kronecker adjointness between `sqInst X` and `dualInst X`. -/
theorem isKroneckerDual
    {sqInst : ∀ X : TopCat.{0}, AlgebraicTopology.SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0},
      AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (h : IsNaturalModTwoSteenrodSystem sqInst dualInst) (X : TopCat.{0}) :
    @IsKroneckerDualSteenrod X (sqInst X) (dualInst X) :=
  h.2.2.1 X

/-- Contravariant pullback naturality $f^*(\mathrm{Sq}^r_n(\alpha)) =
\mathrm{Sq}^r_n(f^*(\alpha))$ along continuous maps $f \colon X \to Y$. -/
theorem cohomology_naturality
    {sqInst : ∀ X : TopCat.{0}, AlgebraicTopology.SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0},
      AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (h : IsNaturalModTwoSteenrodSystem sqInst dualInst) {X Y : TopCat.{0}} (f : X ⟶ Y)
    (r n : ℕ) (α : Y.modTwoCohomology n) :
    modTwoCohomologyMap f (n + r)
      (@AlgebraicTopology.SteenrodSquares.sq _ _ (sqInst Y) r n α) =
    @AlgebraicTopology.SteenrodSquares.sq _ _ (sqInst X) r n
      (modTwoCohomologyMap f n α) :=
  h.2.2.2.1 f r n α

/-- Covariant pushforward naturality $f_*(P_r(z)) = P_r(f_*(z))$ along continuous maps
$f \colon X \to Y$. -/
theorem homology_naturality
    {sqInst : ∀ X : TopCat.{0}, AlgebraicTopology.SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0},
      AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (h : IsNaturalModTwoSteenrodSystem sqInst dualInst) {X Y : TopCat.{0}} (f : X ⟶ Y)
    (r : ℕ) (z : X.ModTwoHomology) :
    modTwoHomologyMap f
      (@AlgebraicTopology.steenrodP (ZMod 2) X.ModTwoHomology _ _ _ (dualInst X) r z) =
    @AlgebraicTopology.steenrodP (ZMod 2) Y.ModTwoHomology _ _ _ (dualInst Y) r
      (modTwoHomologyMap f z) :=
  h.2.2.2.2 f r z

end IsNaturalModTwoSteenrodSystem

/-- **Steenrod operations on mod-$2$ singular cohomology and homology**: every topological space
`X : TopCat.{0}` carries natural mod-$2$ Steenrod squares on `X.modTwoCohomology` and
Kronecker-dual downward Steenrod operations on `X.ModTwoHomology` satisfying the Steenrod algebra
axioms, graded mod-$2$ Adem relations, and pullback/pushforward naturality.

References:
* N. E. Steenrod, *Products of cocycles and extensions of mappings*, Ann. of Math. (2) **48**
  (1947), no. 2, 290–320, DOI `10.2307/1969172`.
* J. Adem, *The iteration of the Steenrod squares in algebraic topology*, Proc. Nat. Acad. Sci.
  U.S.A. **38** (1952), no. 8, 720–726, DOI `10.1073/pnas.38.8.720`.
* J.-P. Serre, *Cohomologie modulo 2 des complexes d'Eilenberg–MacLane*, Comment. Math. Helv.
  **27** (1953), 198–232, DOI `10.1007/bf02564562`.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies
  **50**, Princeton University Press, 1962, Chapters I, VII, and VIII,
  DOI `10.1515/9781400881673`. -/
theorem modTwoCohomology_steenrod_existence :
    ∃ (sqInst : ∀ X : TopCat.{0}, AlgebraicTopology.SteenrodSquares X.modTwoCohomology)
      (dualInst : ∀ X : TopCat.{0},
        AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology),
      IsNaturalModTwoSteenrodSystem sqInst dualInst :=
  ⟨PaperLib.AlgebraicTopology.SteenrodAlgebra.singularSteenrodSquares,
   PaperLib.AlgebraicTopology.SteenrodAlgebra.singularDualSteenrodOps,
   PaperLib.AlgebraicTopology.SteenrodAlgebra.isSteenrodAlgebra_singularSteenrodSquares,
   PaperLib.AlgebraicTopology.SteenrodAlgebra.satisfiesGradedAdem_singularSteenrodSquares,
   PaperLib.AlgebraicTopology.SteenrodAlgebra.isKroneckerDualSteenrod_singular,
   fun f r n α ↦
     PaperLib.AlgebraicTopology.SteenrodAlgebra.singularSteenrodSquares_naturality f r n α,
   fun f r z ↦
     PaperLib.AlgebraicTopology.SteenrodAlgebra.singularDualSteenrodOps_naturality f r z⟩

/-- Canonical `SteenrodSquares` instance on `X.modTwoCohomology`. -/
noncomputable instance instSteenrodSquaresModTwoCohomology (X : TopCat.{0}) :
    AlgebraicTopology.SteenrodSquares X.modTwoCohomology :=
  modTwoCohomology_steenrod_existence.choose X

/-- Canonical Kronecker-dual `DualSteenrodOps (ZMod 2)` instance on `X.ModTwoHomology`. -/
noncomputable instance instDualSteenrodOpsModTwoHomology (X : TopCat.{0}) :
    AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology :=
  modTwoCohomology_steenrod_existence.choose_spec.choose X

/-- The canonical Steenrod instances on `TopCat.{0}` satisfy `IsNaturalModTwoSteenrodSystem`. -/
theorem isNaturalModTwoSteenrodSystem_inst :
    IsNaturalModTwoSteenrodSystem instSteenrodSquaresModTwoCohomology
      instDualSteenrodOpsModTwoHomology :=
  modTwoCohomology_steenrod_existence.choose_spec.choose_spec

/-- `X.modTwoCohomology` satisfies the Steenrod algebra axioms (`IsSteenrodAlgebra`). -/
instance instIsSteenrodAlgebraModTwoCohomology (X : TopCat.{0}) :
    AlgebraicTopology.IsSteenrodAlgebra X.modTwoCohomology :=
  isNaturalModTwoSteenrodSystem_inst.isSteenrodAlgebra X

/-- `(X.modTwoGradedSqModule)` satisfies all graded mod-$2$ Adem relations. -/
theorem satisfiesGradedAdem_modTwoCohomology (X : TopCat.{0}) :
    X.modTwoGradedSqModule.SatisfiesGradedAdem :=
  isNaturalModTwoSteenrodSystem_inst.satisfiesGradedAdem X

/-- `X.ModTwoHomology` and `X.modTwoCohomology` satisfy Kronecker Steenrod duality. -/
theorem isKroneckerDualSteenrod_modTwo (X : TopCat.{0}) :
    IsKroneckerDualSteenrod X :=
  isNaturalModTwoSteenrodSystem_inst.isKroneckerDual X

/-- Contravariant pullback naturality of mod-$2$ Steenrod squares along $f \colon X \to Y$. -/
theorem modTwoCohomologyMap_sq {X Y : TopCat.{0}} (f : X ⟶ Y) (r n : ℕ)
    (α : Y.modTwoCohomology n) :
    modTwoCohomologyMap f (n + r) (AlgebraicTopology.SteenrodSquares.sq r n α) =
      AlgebraicTopology.SteenrodSquares.sq r n (modTwoCohomologyMap f n α) :=
  isNaturalModTwoSteenrodSystem_inst.cohomology_naturality f r n α

/-- Covariant pushforward naturality of downward mod-$2$ Steenrod operations along
$f \colon X \to Y$. -/
theorem modTwoHomologyMap_steenrodP {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ)
    (z : X.ModTwoHomology) :
    modTwoHomologyMap f (AlgebraicTopology.steenrodP (R := ZMod 2) r z) =
      AlgebraicTopology.steenrodP (R := ZMod 2) r (modTwoHomologyMap f z) :=
  isNaturalModTwoSteenrodSystem_inst.homology_naturality f r z

/-- `X.ModTwoHomology` is a dual Steenrod module (`IsDualSteenrodModule (ZMod 2)`). -/
instance instIsDualSteenrodModuleModTwoHomology (X : TopCat.{0}) :
    AlgebraicTopology.IsDualSteenrodModule (ZMod 2) X.ModTwoHomology :=
  (isKroneckerDualSteenrod_modTwo X).isDualSteenrodModule
    (AlgebraicTopology.IsSteenrodAlgebra.sq_zero (A := X.modTwoCohomology))

/-- Downward Steenrod operations on `X.ModTwoHomology` satisfy the opposite mod-$2$ Adem relations.
-/
theorem satisfiesOppositeAdemRelations_modTwoHomology (X : TopCat.{0}) :
    AlgebraicTopology.SatisfiesOppositeAdemRelations
      (fun r ↦ (AlgebraicTopology.steenrodP (R := ZMod 2) (M := X.ModTwoHomology) r :
        Module.End (ZMod 2) X.ModTwoHomology)) :=
  (isKroneckerDualSteenrod_modTwo X).satisfiesOppositeAdemRelations
    (satisfiesGradedAdem_modTwoCohomology X)

/-- Canonical right action of the mod-$2$ Steenrod algebra $\mathcal{A}$
(`Module ModTwoSteenrodAlgebraᵐᵒᵖ X.ModTwoHomology`) on the graded mod-$2$ singular homology of
every topological space `X : TopCat.{0}`. -/
noncomputable instance instModuleModTwoSteenrodAlgebraOpModTwoHomology (X : TopCat.{0}) :
    Module AlgebraicTopology.ModTwoSteenrodAlgebraᵐᵒᵖ X.ModTwoHomology :=
  AlgebraicTopology.modTwoSteenrodRightModule (satisfiesOppositeAdemRelations_modTwoHomology X)

/-- Right action of the generator $(\mathrm{Sq}^r)^{\mathrm{op}} \in \mathcal{A}^{\mathrm{op}}$ on
$z \in H_*(X; \mathbb{Z}/2\mathbb{Z})$ coincides with the downward Steenrod operation $P_r(z)$. -/
@[simp, grind =]
theorem op_steenrodSqGen_smul_modTwoHomology {X : TopCat.{0}} (r : ℕ) (z : X.ModTwoHomology) :
    MulOpposite.op (AlgebraicTopology.steenrodSqGen r) • z =
      AlgebraicTopology.steenrodP (R := ZMod 2) r z := by
  change AlgebraicTopology.modTwoSteenrodRightEndHom
      (satisfiesOppositeAdemRelations_modTwoHomology X)
      (MulOpposite.op (AlgebraicTopology.steenrodSqGen r)) z = _
  rw [AlgebraicTopology.modTwoSteenrodRightEndHom_op_steenrodSqGen]

/-- A homology class $z \in H_*(X; \mathbb{Z}/2\mathbb{Z})$ is annihilated by the positive-degree
ideal $\overline{\mathcal{A}} \subseteq \mathcal{A}$ (`IsModTwoSteenrodAnnihilated z`) if and only
if $P_r(z) = 0$ for all $r > 0$ (`IsSteenrodAnnihilated z`). -/
theorem isModTwoSteenrodAnnihilated_iff_isSteenrodAnnihilated {X : TopCat.{0}}
    (z : X.ModTwoHomology) :
    AlgebraicTopology.IsModTwoSteenrodAnnihilated z ↔
      AlgebraicTopology.IsSteenrodAnnihilated (R := ZMod 2) z :=
  AlgebraicTopology.isModTwoSteenrodAnnihilated_iff_isSteenrodAnnihilated
    (satisfiesOppositeAdemRelations_modTwoHomology X) (fun _ _ ↦ rfl) z

end PaperLib.TopCat

/-! ### Part 3: Dyer–Lashof–Nishida Algebra Structure on $H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$ -/

namespace PaperLib.AlgebraicTopology

/-- Predicate packaging the Pontryagin loop multiplication, $E_\infty$ Dyer–Lashof operations,
inverse component class $[-1]$, Kudo–Araki/Cartan/Nishida axioms, and group-completion localization
$\mathbb{P}_0[X_{[]}^{-1}] \cong H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$ on `QSZero.ModTwoHomology`. -/
@[expose] def IsQSZeroDyerLashofStructure
    {dualOps : DualSteenrodOps (ZMod 2) QSZero.ModTwoHomology}
    (mulStruct : ZMod2CommAlgebraStruct QSZero.ModTwoHomology)
    (dlOps : @DyerLashofOps QSZero.ModTwoHomology mulStruct.toCommRing.toCommSemiring)
    (negOne : QSZero.ModTwoHomology) : Prop :=
  mulStruct.one = qsZeroClassZero ∧
  negOne ∈ QSZero.modTwoHomologyPiece 0 ∧
  mulStruct.mul qsZeroClassOne negOne = qsZeroClassZero ∧
  @IsUnstableDyerLashofAlgebra QSZero.ModTwoHomology
    mulStruct.toCommRing mulStruct.toAlgebra dlOps
    (@DyerLashofGrading.mk QSZero.ModTwoHomology mulStruct.toCommRing mulStruct.toAlgebra
      QSZero.modTwoHomologyPiece) ∧
  @IsKudoArakiAlgebra QSZero.ModTwoHomology
    mulStruct.toCommRing mulStruct.toAlgebra dlOps ∧
  @IsNishidaAlgebra QSZero.ModTwoHomology
    mulStruct.toCommRing mulStruct.toAlgebra dualOps dlOps ∧
  Function.Injective
    (@mayFreeEvalAt QSZero.ModTwoHomology mulStruct.toCommRing mulStruct.toAlgebra dlOps
      qsZeroClassOne) ∧
  (let _ : CommRing QSZero.ModTwoHomology := mulStruct.toCommRing
   let _ : Algebra (ZMod 2) QSZero.ModTwoHomology := mulStruct.toAlgebra
   let _ : DyerLashofOps QSZero.ModTwoHomology := dlOps
   ∀ z : QSZero.ModTwoHomology, ∃ (P : MayFreeUnstableAlgebra) (k : ℕ),
     z = mayFreeEvalAt qsZeroClassOne P * negOne ^ k)

/-- Unbundled characterization of `PaperLib.AlgebraicTopology.IsQSZeroDyerLashofStructure`. -/
@[grind =] theorem isQSZeroDyerLashofStructure_iff
    {dualOps : DualSteenrodOps (ZMod 2) QSZero.ModTwoHomology}
    (mulStruct : ZMod2CommAlgebraStruct QSZero.ModTwoHomology)
    (dlOps : @DyerLashofOps QSZero.ModTwoHomology mulStruct.toCommRing.toCommSemiring)
    (negOne : QSZero.ModTwoHomology) :
    @IsQSZeroDyerLashofStructure dualOps mulStruct dlOps negOne ↔
      mulStruct.one = qsZeroClassZero ∧
      negOne ∈ QSZero.modTwoHomologyPiece 0 ∧
      mulStruct.mul qsZeroClassOne negOne = qsZeroClassZero ∧
      @IsUnstableDyerLashofAlgebra QSZero.ModTwoHomology
        mulStruct.toCommRing mulStruct.toAlgebra dlOps
        (@DyerLashofGrading.mk QSZero.ModTwoHomology mulStruct.toCommRing mulStruct.toAlgebra
          QSZero.modTwoHomologyPiece) ∧
      @IsKudoArakiAlgebra QSZero.ModTwoHomology
        mulStruct.toCommRing mulStruct.toAlgebra dlOps ∧
      @IsNishidaAlgebra QSZero.ModTwoHomology
        mulStruct.toCommRing mulStruct.toAlgebra dualOps dlOps ∧
      Function.Injective
        (@mayFreeEvalAt QSZero.ModTwoHomology mulStruct.toCommRing mulStruct.toAlgebra dlOps
          qsZeroClassOne) ∧
      (let _ : CommRing QSZero.ModTwoHomology := mulStruct.toCommRing
       let _ : Algebra (ZMod 2) QSZero.ModTwoHomology := mulStruct.toAlgebra
       let _ : DyerLashofOps QSZero.ModTwoHomology := dlOps
       ∀ z : QSZero.ModTwoHomology, ∃ (P : MayFreeUnstableAlgebra) (k : ℕ),
         z = mayFreeEvalAt qsZeroClassOne P * negOne ^ k) :=
  Iff.rfl

namespace IsQSZeroDyerLashofStructure

section Projections

variable {dualOps : DualSteenrodOps (ZMod 2) QSZero.ModTwoHomology}
  {mulStruct : ZMod2CommAlgebraStruct QSZero.ModTwoHomology}
  {dlOps : @DyerLashofOps QSZero.ModTwoHomology mulStruct.toCommRing.toCommSemiring}
  {negOne : QSZero.ModTwoHomology}

/-- Multiplicative identity of the Pontryagin product is $[0]$ (`qsZeroClassZero`). -/
theorem one_eq_qsZeroClassZero
    (h : @IsQSZeroDyerLashofStructure dualOps mulStruct dlOps negOne) :
    mulStruct.one = qsZeroClassZero :=
  h.1

/-- The inverse component class $[-1]$ lies in homological degree $0$. -/
theorem negOne_mem_piece_zero
    (h : @IsQSZeroDyerLashofStructure dualOps mulStruct dlOps negOne) :
    negOne ∈ QSZero.modTwoHomologyPiece 0 :=
  h.2.1

/-- In $\pi_0(QS^0) \cong \mathbb{Z}$, $[1] \cdot [-1] = [0]$. -/
theorem qsZeroClassOne_mul_negOne
    (h : @IsQSZeroDyerLashofStructure dualOps mulStruct dlOps negOne) :
    mulStruct.mul qsZeroClassOne negOne = qsZeroClassZero :=
  h.2.2.1

/-- Unstable graded Dyer–Lashof algebra axioms with respect to `QSZero.modTwoHomologyPiece`. -/
theorem isUnstableDyerLashof
    (h : @IsQSZeroDyerLashofStructure dualOps mulStruct dlOps negOne) :
    @IsUnstableDyerLashofAlgebra QSZero.ModTwoHomology
      mulStruct.toCommRing mulStruct.toAlgebra dlOps
      (@DyerLashofGrading.mk QSZero.ModTwoHomology mulStruct.toCommRing mulStruct.toAlgebra
        QSZero.modTwoHomologyPiece) :=
  h.2.2.2.1

/-- Kudo–Araki–May Adem relations on `QSZero.ModTwoHomology`. -/
theorem isKudoAraki
    (h : @IsQSZeroDyerLashofStructure dualOps mulStruct dlOps negOne) :
    @IsKudoArakiAlgebra QSZero.ModTwoHomology
      mulStruct.toCommRing mulStruct.toAlgebra dlOps :=
  h.2.2.2.2.1

/-- Cartan dual Steenrod and Nishida relations on `QSZero.ModTwoHomology`. -/
theorem isNishida
    (h : @IsQSZeroDyerLashofStructure dualOps mulStruct dlOps negOne) :
    @IsNishidaAlgebra QSZero.ModTwoHomology
      mulStruct.toCommRing mulStruct.toAlgebra dualOps dlOps :=
  h.2.2.2.2.2.1

/-- Injectivity of the polynomial evaluation $\iota \colon \mathbb{P}_0 \to H_*(QS^0;
\mathbb{Z}/2\mathbb{Z})$ sending $X_J \mapsto Q^J([1])$. -/
theorem injective_mayFreeEvalAt
    (h : @IsQSZeroDyerLashofStructure dualOps mulStruct dlOps negOne) :
    Function.Injective
      (@mayFreeEvalAt QSZero.ModTwoHomology mulStruct.toCommRing mulStruct.toAlgebra dlOps
        qsZeroClassOne) :=
  h.2.2.2.2.2.2.1

/-- Group-completion localization: every homology class in $H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$ has
the form $\iota(P) \cdot [-1]^k$ for some $P \in \mathbb{P}_0$ and $k \in \mathbb{N}$. -/
theorem localized_at_negOne
    (h : @IsQSZeroDyerLashofStructure dualOps mulStruct dlOps negOne) :
    let _ : CommRing QSZero.ModTwoHomology := mulStruct.toCommRing
    let _ : Algebra (ZMod 2) QSZero.ModTwoHomology := mulStruct.toAlgebra
    let _ : DyerLashofOps QSZero.ModTwoHomology := dlOps
    ∀ z : QSZero.ModTwoHomology, ∃ (P : MayFreeUnstableAlgebra) (k : ℕ),
      z = mayFreeEvalAt qsZeroClassOne P * negOne ^ k :=
  h.2.2.2.2.2.2.2

end Projections

end IsQSZeroDyerLashofStructure

/-- **Dyer–Lashof–Nishida and Barratt–Priddy–Quillen homology theorem for $QS^0$**: under any
natural mod-$2$ Steenrod system on `TopCat.{0}`, $H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$ carries a
Pontryagin commutative $\mathbb{Z}/2\mathbb{Z}$-algebra structure, $E_\infty$ Dyer–Lashof
operations $Q^s$, and degree-$0$ inverse component class $[-1]$ satisfying
`IsQSZeroDyerLashofStructure`.

References:
* T. Kudo and S. Araki, *Topology of $H_n$-spaces and $H$-squaring operations*, Mem. Fac. Sci.
  Kyūsyū Univ. Ser. A **10** (1956), no. 2, 85–120, DOI `10.2206/kyushumfs.10.85`.
* E. Dyer and R. K. Lashof, *Homology of iterated loop spaces*, Amer. J. Math. **84** (1962),
  no. 1, 35–88, DOI `10.2307/2372804`.
* G. Nishida, *Cohomology operations in iterated loop spaces*, Proc. Japan Acad. **44** (1968),
  no. 3, 104–109, DOI `10.3792/pja/1195521291`.
* M. G. Barratt and S. B. Priddy, *On the homology of non-connected monoids and their associated
  groups*, Comment. Math. Helv. **47** (1972), 1–14, DOI `10.1007/bf02566785`.
* F. R. Cohen, T. J. Lada, and J. P. May, *The Homology of Iterated Loop Spaces*, Lecture Notes
  in Mathematics **533**, Springer-Verlag, 1976, Part I, Theorems 1.1 and 4.2,
  DOI `10.1007/bfb0080464`. -/
megatheorem qsZero_modTwoHomology_dyerLashof_structure
    (sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology)
    (dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology)
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst) :
    ∃ (mulStruct : ZMod2CommAlgebraStruct QSZero.ModTwoHomology)
      (dlOps : @DyerLashofOps QSZero.ModTwoHomology mulStruct.toCommRing.toCommSemiring)
      (negOne : QSZero.ModTwoHomology),
      @IsQSZeroDyerLashofStructure (dualInst QSZero) mulStruct dlOps negOne

/-- Canonical Pontryagin `ZMod2CommAlgebraStruct` on `QSZero.ModTwoHomology`. -/
@[expose, megatheorem_corollary]
noncomputable def qsZeroMulStruct : ZMod2CommAlgebraStruct QSZero.ModTwoHomology :=
  (qsZero_modTwoHomology_dyerLashof_structure
    TopCat.instSteenrodSquaresModTwoCohomology
    TopCat.instDualSteenrodOpsModTwoHomology
    TopCat.isNaturalModTwoSteenrodSystem_inst).choose

/-- Canonical Pontryagin loop `CommRing` instance on $H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$ extending
its existing `DirectSum` additive group structure definitionally. -/
@[megatheorem_corollary, reducible]
noncomputable instance instCommRingQSZeroModTwoHomology : CommRing QSZero.ModTwoHomology :=
  qsZeroMulStruct.toCommRing

/-- Canonical Pontryagin `Algebra (ZMod 2)` instance on $H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$
extending its existing `Module (ZMod 2)` structure definitionally. -/
@[megatheorem_corollary, reducible]
noncomputable instance instAlgebraZMod2QSZeroModTwoHomology :
    Algebra (ZMod 2) QSZero.ModTwoHomology :=
  qsZeroMulStruct.toAlgebra

/-- Canonical $E_\infty$ `DyerLashofOps` instance on $H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$. -/
@[megatheorem_corollary]
noncomputable instance instDyerLashofOpsQSZeroModTwoHomology :
    DyerLashofOps QSZero.ModTwoHomology :=
  (qsZero_modTwoHomology_dyerLashof_structure
    TopCat.instSteenrodSquaresModTwoCohomology
    TopCat.instDualSteenrodOpsModTwoHomology
    TopCat.isNaturalModTwoSteenrodSystem_inst).choose_spec.choose

/-- Canonical `DyerLashofGrading` instance on $H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$ given by its
homogeneous singular homology summands `QSZero.modTwoHomologyPiece`. -/
@[megatheorem_corollary, reducible]
noncomputable instance instDyerLashofGradingQSZeroModTwoHomology :
    DyerLashofGrading QSZero.ModTwoHomology where
  dlHomogeneous := QSZero.modTwoHomologyPiece

/-- Definitional identification of `dlHomogeneous d` on `QSZero.ModTwoHomology` with
`QSZero.modTwoHomologyPiece d`. -/
@[megatheorem_corollary, simp, grind =]
theorem dlHomogeneous_qsZeroModTwoHomology (d : ℕ) :
    dlHomogeneous (A := QSZero.ModTwoHomology) d = QSZero.modTwoHomologyPiece d := rfl

/-- Degree-$0$ inverse component class $[-1] \in H_0(QS^0; \mathbb{Z}/2\mathbb{Z})$ satisfying
$[1] \cdot [-1] = [0] = 1$. -/
@[megatheorem_corollary]
noncomputable def qsZeroClassNegOne : QSZero.ModTwoHomology :=
  (qsZero_modTwoHomology_dyerLashof_structure
    TopCat.instSteenrodSquaresModTwoCohomology
    TopCat.instDualSteenrodOpsModTwoHomology
    TopCat.isNaturalModTwoSteenrodSystem_inst).choose_spec.choose_spec.choose

/-- The canonical Pontryagin and Dyer–Lashof instances on `QSZero.ModTwoHomology` satisfy
`IsQSZeroDyerLashofStructure`. -/
@[megatheorem_corollary]
theorem isQSZeroDyerLashofStructure_inst :
    @IsQSZeroDyerLashofStructure (TopCat.instDualSteenrodOpsModTwoHomology QSZero)
      qsZeroMulStruct instDyerLashofOpsQSZeroModTwoHomology qsZeroClassNegOne :=
  (qsZero_modTwoHomology_dyerLashof_structure
    TopCat.instSteenrodSquaresModTwoCohomology
    TopCat.instDualSteenrodOpsModTwoHomology
    TopCat.isNaturalModTwoSteenrodSystem_inst).choose_spec.choose_spec.choose_spec

/-- The degree-$0$ basepoint class `[0]` (`qsZeroClassZero`) is the multiplicative identity `1` of
`QSZero.ModTwoHomology`. -/
@[megatheorem_corollary, simp, grind =]
theorem qsZeroClassZero_eq_one : (qsZeroClassZero : QSZero.ModTwoHomology) = 1 :=
  isQSZeroDyerLashofStructure_inst.one_eq_qsZeroClassZero.symm

/-- `qsZeroClassNegOne` lies in `QSZero.modTwoHomologyPiece 0`. -/
@[megatheorem_corollary]
theorem qsZeroClassNegOne_mem_piece_zero :
    qsZeroClassNegOne ∈ QSZero.modTwoHomologyPiece 0 :=
  isQSZeroDyerLashofStructure_inst.negOne_mem_piece_zero

/-- In $H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$, `[1] * [-1] = 1`. -/
@[megatheorem_corollary, simp, grind =]
theorem qsZeroClassOne_mul_qsZeroClassNegOne :
    qsZeroClassOne * qsZeroClassNegOne = (1 : QSZero.ModTwoHomology) :=
  isQSZeroDyerLashofStructure_inst.qsZeroClassOne_mul_negOne.trans qsZeroClassZero_eq_one

/-- In $H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$, `[-1] * [1] = 1`. -/
@[megatheorem_corollary, simp, grind =]
theorem qsZeroClassNegOne_mul_qsZeroClassOne :
    qsZeroClassNegOne * qsZeroClassOne = (1 : QSZero.ModTwoHomology) := by
  rw [mul_comm, qsZeroClassOne_mul_qsZeroClassNegOne]

/-- $H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$ is an unstable graded Dyer–Lashof algebra over
$\mathbb{Z}/2\mathbb{Z}$. -/
@[megatheorem_corollary]
instance instIsUnstableDyerLashofAlgebraQSZeroModTwoHomology :
    IsUnstableDyerLashofAlgebra QSZero.ModTwoHomology :=
  isQSZeroDyerLashofStructure_inst.isUnstableDyerLashof

/-- $H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$ is a Kudo–Araki Dyer–Lashof algebra over
$\mathbb{Z}/2\mathbb{Z}$. -/
@[megatheorem_corollary]
instance instIsKudoArakiAlgebraQSZeroModTwoHomology :
    IsKudoArakiAlgebra QSZero.ModTwoHomology :=
  isQSZeroDyerLashofStructure_inst.isKudoAraki

/-- $H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$ is a Nishida algebra over $\mathbb{Z}/2\mathbb{Z}$. -/
@[megatheorem_corollary]
instance instIsNishidaAlgebraQSZeroModTwoHomology :
    IsNishidaAlgebra QSZero.ModTwoHomology :=
  isQSZeroDyerLashofStructure_inst.isNishida

/-- $H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$ is a Cartan dual Steenrod algebra over
$\mathbb{Z}/2\mathbb{Z}$. -/
@[megatheorem_corollary]
instance instIsCartanDualSteenrodAlgebraQSZeroModTwoHomology :
    IsCartanDualSteenrodAlgebra QSZero.ModTwoHomology :=
  instIsNishidaAlgebraQSZeroModTwoHomology.toIsCartanDualSteenrodAlgebra

/-- Canonical $\mathbb{Z}/2\mathbb{Z}$-algebra homomorphism $\iota \colon \mathbb{P}_0 \to
H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$ sending $X_J \mapsto Q^J([1])$. -/
@[megatheorem_corollary]
noncomputable abbrev qsZeroMayFreeEval : MayFreeUnstableAlgebra →ₐ[ZMod 2] QSZero.ModTwoHomology :=
  mayFreeEvalAt qsZeroClassOne

/-- `qsZeroMayFreeEval` is injective ($H_*(\coprod_{m \ge 0} B\Sigma_m; \mathbb{Z}/2\mathbb{Z})
\hookrightarrow H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$). -/
@[megatheorem_corollary]
theorem qsZeroMayFreeEval_injective : Function.Injective qsZeroMayFreeEval :=
  isQSZeroDyerLashofStructure_inst.injective_mayFreeEvalAt

/-- For every multi-index $I$, `qsZeroMayFreeEval (mayToFreeUnstableLinear (mayWord I))` equals
`dyerLashofWord I qsZeroClassOne`. -/
@[megatheorem_corollary]
theorem qsZeroMayFreeEval_mayToFreeUnstableLinear_mayWord (I : List ℕ) :
    qsZeroMayFreeEval (mayToFreeUnstableLinear (mayWord I)) = dyerLashofWord I qsZeroClassOne :=
  mayFreeEvalAt_mayToFreeUnstableLinear_mayWord qsZeroClassOne_mem_piece_zero I

/-- Group-completion localization: every $z \in H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$ has the form
$\iota(P) \cdot [-1]^k$ for some $P \in \mathbb{P}_0$ and $k \in \mathbb{N}$. -/
@[megatheorem_corollary]
theorem exists_qsZeroMayFreeEval_mul_negOne_pow (z : QSZero.ModTwoHomology) :
    ∃ (P : MayFreeUnstableAlgebra) (k : ℕ), z = qsZeroMayFreeEval P * qsZeroClassNegOne ^ k :=
  isQSZeroDyerLashofStructure_inst.localized_at_negOne z

/-- The allowable non-negative-excess homology classes $\{Q^I([1]) \mid I \in
\mathcal{B}_{\mathcal{R}}\}$ are $\mathbb{Z}/2\mathbb{Z}$-linearly independent in
$H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$. -/
@[megatheorem_corollary]
theorem linearIndependent_dyerLashofWord_qsZeroClassOne :
    LinearIndependent (ZMod 2)
      (fun I : AllowableBasisIndex ↦ dyerLashofWord I.1 qsZeroClassOne) :=
  linearIndependent_dyerLashofWord_of_injective_mayFreeEvalAt qsZeroClassOne_mem_piece_zero
    qsZeroMayFreeEval_injective

/-- Every basis class $Q^I([1])$ ($I \in \mathcal{B}_{\mathcal{R}}$) in $H_*(QS^0;
\mathbb{Z}/2\mathbb{Z})$ is nonzero. -/
@[megatheorem_corollary]
theorem dyerLashofWord_qsZeroClassOne_ne_zero (I : AllowableBasisIndex) :
    dyerLashofWord I.1 qsZeroClassOne ≠ 0 :=
  linearIndependent_dyerLashofWord_qsZeroClassOne.ne_zero I

/-- The fundamental generator $[1] \in H_0(QS^0; \mathbb{Z}/2\mathbb{Z})$ is nonzero. -/
@[megatheorem_corollary]
theorem qsZeroClassOne_ne_zero : qsZeroClassOne ≠ 0 := by
  simpa using dyerLashofWord_qsZeroClassOne_ne_zero
    ⟨[], isAllowableMultiIndex_nil 2, trivial⟩

/-- The basepoint-translated generators $\{Q^J([1]) \cdot [-1]^{2^{\ell(J)}} \mid J \in
\mathcal{G}_0, J \neq []\}$ of the identity component $Q_0 S^0 \subseteq QS^0$ are algebraically
independent over $\mathbb{Z}/2\mathbb{Z}$ in $H_*(QS^0; \mathbb{Z}/2\mathbb{Z})$. -/
@[megatheorem_corollary]
theorem algebraicIndependent_qsZeroTranslatedGen :
    AlgebraicIndependent (ZMod 2)
      (fun J : {J : StrictlyAllowableGen // J ≠ mayFreeBasepointIndex} ↦
        dyerLashofWord J.1.1 qsZeroClassOne * qsZeroClassNegOne ^ (2 ^ J.1.1.length)) := by
  classical
  let Idx := {J : StrictlyAllowableGen // J ≠ mayFreeBasepointIndex}
  let y : Idx → QSZero.ModTwoHomology :=
    fun J ↦ dyerLashofWord J.1.1 qsZeroClassOne * qsZeroClassNegOne ^ (2 ^ J.1.1.length)
  rw [algebraicIndependent_iff]
  intro F hF
  let wt : (Idx →₀ ℕ) → ℕ := fun m ↦ m.sum (fun J e ↦ e * 2 ^ J.1.1.length)
  let K : ℕ := F.support.sup wt
  let emb : Idx ↪ StrictlyAllowableGen := ⟨Subtype.val, Subtype.val_injective⟩
  let liftMon : (Idx →₀ ℕ) → (StrictlyAllowableGen →₀ ℕ) :=
    fun m ↦ m.embDomain emb + Finsupp.single mayFreeBasepointIndex (K - wt m)
  have hlift_inj : Function.Injective liftMon := fun m₁ m₂ hm ↦ by
    ext J
    have hJ := DFunLike.congr_fun hm (emb J)
    simp only [liftMon, Finsupp.add_apply, Finsupp.embDomain_apply_self] at hJ
    have h1 : (Finsupp.single mayFreeBasepointIndex (K - wt m₁)) (emb J) = 0 :=
      Finsupp.single_eq_of_ne J.2
    have h2 : (Finsupp.single mayFreeBasepointIndex (K - wt m₂)) (emb J) = 0 :=
      Finsupp.single_eq_of_ne J.2
    rwa [h1, h2, add_zero, add_zero] at hJ
  have hcancel (n : ℕ) : qsZeroClassOne ^ n * qsZeroClassNegOne ^ n = 1 := by
    rw [← mul_pow, qsZeroClassOne_mul_qsZeroClassNegOne, one_pow]
  have hmon_eval (m : Idx →₀ ℕ) (hm : m ∈ F.support) :
      qsZeroClassOne ^ K * MvPolynomial.aeval y (MvPolynomial.monomial m (F.coeff m)) =
        qsZeroMayFreeEval (MvPolynomial.monomial (liftMon m) (F.coeff m)) := by
    have hwt_le : wt m ≤ K := Finset.le_sup hm
    have hK_split : K = (K - wt m) + wt m := (Nat.sub_add_cancel hwt_le).symm
    have hsingle : (Finsupp.single mayFreeBasepointIndex (K - wt m)).prod
        (fun x e ↦ dyerLashofWord x.1 qsZeroClassOne ^ e) =
          dyerLashofWord mayFreeBasepointIndex.1 qsZeroClassOne ^ (K - wt m) :=
      Finsupp.prod_single_index (pow_zero _)
    dsimp only [qsZeroMayFreeEval, mayFreeEvalAt]
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Finsupp.prod_add_index'
      (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      hsingle, Finsupp.prod_embDomain]
    simp only [emb, Function.Embedding.coeFn_mk]
    have hpow_sum (s : Finset Idx) (f : Idx → ℕ) :
        qsZeroClassOne ^ (∑ J ∈ s, f J) = ∏ J ∈ s, qsZeroClassOne ^ f J :=
      Finset.cons_induction (by simp)
        (fun _ _ _ ih ↦ by rw [Finset.sum_cons, Finset.prod_cons, pow_add, ih]) s
    have hprod_wt : qsZeroClassOne ^ wt m * m.prod (fun J e ↦ y J ^ e) =
        m.prod (fun J e ↦ dyerLashofWord J.1.1 qsZeroClassOne ^ e) := by
      dsimp only [wt, y]
      rw [Finsupp.sum, hpow_sum, Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun J _ ↦ ?_
      rw [mul_pow, ← pow_mul, mul_comm (2 ^ J.1.1.length) (m J),
        mul_left_comm (qsZeroClassOne ^ (m J * 2 ^ J.1.1.length)), hcancel, mul_one]
    have halg (c : ZMod 2) (w : QSZero.ModTwoHomology) :
        algebraMap (ZMod 2) QSZero.ModTwoHomology c * w = c • w :=
      (Algebra.smul_def c w).symm
    conv_lhs =>
      rw [halg, mul_smul_comm, hK_split, pow_add, mul_assoc, hprod_wt,
        mul_comm (qsZeroClassOne ^ (K - wt m))]
    rw [halg, mayFreeBasepointIndex_coe, dyerLashofWord_nil_apply]
  let P : MayFreeUnstableAlgebra :=
    ∑ m ∈ F.support, MvPolynomial.monomial (liftMon m) (F.coeff m)
  have hP_eval : qsZeroMayFreeEval P = 0 := by
    dsimp only [P]
    rw [map_sum, Finset.sum_congr rfl fun m hm ↦ (hmon_eval m hm).symm, ← Finset.mul_sum,
      ← map_sum, ← F.as_sum]
    change qsZeroClassOne ^ K * MvPolynomial.aeval y F = 0
    rw [hF, mul_zero]
  have hP0 : P = 0 := qsZeroMayFreeEval_injective (hP_eval.trans (map_zero _).symm)
  by_contra hF0
  obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr
    (mt MvPolynomial.support_eq_empty.mp hF0)
  have hc0 := congrArg (MvPolynomial.lcoeff (ZMod 2) (liftMon m₀)) hP0
  rw [map_zero] at hc0
  dsimp only [P] at hc0
  rw [map_sum, Finset.sum_eq_single m₀
    (fun m _ hne ↦ by
      rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun heq ↦ (hne (hlift_inj heq)).elim)
    (fun hm' ↦ (hm' hm₀).elim), MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial] at hc0
  simp only [ ↓reduceIte] at hc0
  exact (MvPolynomial.mem_support_iff.mp hm₀) hc0

end PaperLib.AlgebraicTopology
