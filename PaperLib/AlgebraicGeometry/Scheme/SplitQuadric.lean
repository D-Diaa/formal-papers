/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import PaperLib.RingTheory.UnimodularRow.SwanTowberSuslin
public import TauCeti.AlgebraicGeometry.PuncturedAffineSpace
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.SepClosed
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Signature

import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKMod.Steinberg
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec

/-!
# Affine Split Quadric Schemes, Suslin Power Endomorphisms, and the Quaternionic Hopf Morphism

This module develops the domain-agnostic scheme-theoretic and algebraic foundations of split odd and
even affine quadrics $Q_{2n-1}$ and $Q_{2n}$ over arbitrary commutative rings, Suslin's power
endomorphisms on punctured affine spaces, the quaternionic motivic Hopf morphism $\nu : Q_7 \to Q_4$
with its unconditionally free $\mathrm{SL}_2$-fiber action, and the accompanying Milnor $K$-theory
divisibility and Grothendieck–Witt hyperbolic-plane comparison theorems over fields:

1. **Affine split quadric algebras and schemes (`oddSplitQuadric`, `evenSplitQuadric`)**:
   Over any `[CommRing R]` and `n : ℕ`, `OddSplitQuadricRing R n` and `EvenSplitQuadricRing R n`
   model $R[x_0, \dots, x_{n-1}, y_0, \dots, y_{n-1}] / (\sum_i x_i y_i - 1)$ and
   $R[x_0, \dots, x_{n-1}, y_0, \dots, y_{n-1}, z] / (\sum_i x_i y_i - z(1 - z))$, with relative
   schemes `oddSplitQuadric R n` and `evenSplitQuadric R n` in `Over (Spec (.of R))`, natural
   functor-of-points equivalences (`oddQuadricAlgHomEquiv`, `oddSplitQuadricHomEquiv`,
   `evenQuadricAlgHomEquiv`, `evenSplitQuadricHomEquiv`), canonical `R`-rational basepoints
   (`oddSplitQuadricBasepoint`, `evenSplitQuadricBasepointZero`, `evenSplitQuadricBasepointOne`),
   and `n = 0` emptiness over nontrivial algebras (`isEmpty_oddQuadricAlgHom_zero`).
2. **Punctured affine projection $Q_{2n-1} \to \mathbb{A}^n \setminus \{0\}$, Suslin power
   endomorphisms $\psi_r$, and tautological Suslin matrices**:
   `oddSplitQuadricProj R n` projects $Q_{2n-1}$ onto the first $n$ coordinates in
   `TauCeti.puncturedAffineSpace R (Fin n)`. For `d : ℕ`, `powerFirstCoordRow d` raises the zeroth
   coordinate to the $d$-th power, preserves unimodularity (`span_range_powerFirstCoordRow`), and
   induces `puncturedPowerFirstHom R n d` satisfying `puncturedPowerFirstHom R n 1 = 𝟙 _` and
   `puncturedPowerFirstHom R n d₁ ≫ puncturedPowerFirstHom R n d₂ =
   puncturedPowerFirstHom R n (d₁ * d₂)` (specializing at `d = n.factorial` to Suslin's morphism
   `suslinPsiHom R n`, with `suslinPsiHom R 1 = 𝟙 _`). `tautologicalSuslinSL R k` packages
   `Matrix.suslinSL` on `OddSplitQuadricRing R (k + 2)`.
3. **Quaternionic motivic Hopf morphism $\nu : Q_7 \to Q_4$ and unconditional freeness of the
   $\mathrm{SL}_2$-fiber action**:
   Characteristic-free $2 \times 2$ determinantal equivalences identify $A$-points of
   `oddSplitQuadric R 4` with pairs `(M₁, M₂)` satisfying `M₁.det - M₂.det = 1` and $A$-points of
   `evenSplitQuadric R 2` with pairs `(N, w)` satisfying `N.det = w * (1 + w)`. Matrix
   multiplication `(M₁, M₂) ↦ (M₁ * M₂, M₂.det)` defines `quaternionicHopfMap` and the scheme
   morphism `quaternionicHopfHom R : oddSplitQuadric R 4 ⟶ evenSplitQuadric R 2`. The left
   $\mathrm{SL}_2(A)$-action `g • (M₁, M₂) = (M₁ * g⁻¹, g * M₂)` preserves `det M₁ - det M₂ = 1`,
   leaves `quaternionicHopfMap` strictly invariant, and is unconditionally free over every
   commutative ring `A` (`eq_one_of_smul_oddQuadricMatrix_eq`).
4. **Divisibility of positive-degree Milnor $K$-groups and the hyperbolic plane in $GW(k)$**:
   Over `[Field k] [IsAlgClosed k]`, `MilnorKTheory.MilnorKGroup k (m + 1)` is $n$-divisible for
   every `m : ℕ` and `n ≠ 0` (`PaperLib.MilnorKTheory.exists_nsmul_eq_of_isAlgClosed`), with
   sharpness counterexamples in degree `0` and over `ℚ`. Over `[Field k] [Invertible (2 : k)]`, the
   hyperbolic plane class `h = toWittGrothendieck (hyperbolicClass k) = ⟨1⟩ + ⟨-1⟩` in
   `TauCeti.WittGrothendieckRing k` equals `2` if and only if `IsSquare (-1 : k)`
   (`PaperLib.QuadraticForm.toWittGrothendieck_hyperbolicClass_eq_two_iff_isSquare_neg_one`),
   hence equals `2` when `[IsSepClosed k]` or `[IsAlgClosed k]` (in particular over `ℂ`) and is
   distinct from `2` over every ordered field (in particular over `ℝ`).

## Main definitions

- `PaperLib.AlgebraicGeometry.SplitQuadric.oddQuadricPoly`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.OddSplitQuadricRing`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.oddSplitQuadric`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.oddQuadricAlgHomEquiv`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.oddSplitQuadricHomEquiv`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.oddSplitQuadricBasepoint`
- `PaperLib.AlgebraicGeometry.SplitQuadric.evenQuadricPoly`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.EvenSplitQuadricRing`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.evenSplitQuadric`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.evenQuadricAlgHomEquiv`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.evenSplitQuadricHomEquiv`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.evenSplitQuadricBasepointZero`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.evenSplitQuadricBasepointOne`
- `PaperLib.AlgebraicGeometry.SplitQuadric.oddSplitQuadricProj`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.powerFirstCoordRow`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.puncturedPowerFirstHom`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.suslinPsiHom`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.tautologicalSuslinSL`
- `PaperLib.AlgebraicGeometry.SplitQuadric.oddQuadricFourPointEquivMatrix`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.oddSplitQuadricFourMatrixHomEquiv`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.evenQuadricTwoPointEquivMatrix`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.evenSplitQuadricTwoMatrixHomEquiv`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.quaternionicHopfMap`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.quaternionicHopfHom`

## Main results

- `PaperLib.AlgebraicGeometry.SplitQuadric.oddQuadricX_dotProduct_oddQuadricY`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.evenQuadricX_dotProduct_evenQuadricY`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.isEmpty_oddQuadricAlgHom_zero`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.evenSplitQuadricBasepointZero_ne_one`
- `PaperLib.AlgebraicGeometry.SplitQuadric.span_range_powerFirstCoordRow`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.puncturedPowerFirstHom_one`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.puncturedPowerFirstHom_comp`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.quaternionicHopfMap_smul`,
  `PaperLib.AlgebraicGeometry.SplitQuadric.eq_one_of_smul_oddQuadricMatrix_eq`
- `PaperLib.MilnorKTheory.exists_nsmul_eq_of_isAlgClosed`,
  `PaperLib.QuadraticForm.toWittGrothendieck_hyperbolicClass_eq_one_add_neg_one`,
  `PaperLib.QuadraticForm.toWittGrothendieck_hyperbolicClass_eq_two_iff_isSquare_neg_one`,
  `PaperLib.QuadraticForm.toWittGrothendieck_hyperbolicClass_eq_two_of_isAlgClosed`,
  `PaperLib.QuadraticForm.toWittGrothendieck_hyperbolicClass_ne_two_of_linearOrder`,
  `PaperLib.QuadraticForm.toWittGrothendieck_hyperbolicClass_real_ne_two`,
  `PaperLib.QuadraticForm.toWittGrothendieck_hyperbolicClass_complex_eq_two`

## References

* A. A. Suslin, *On stably free modules*, Mat. Sb. (N.S.) 102 (1977), 537–550,
  DOI: `10.1070/sm1977v031n04abeh003717`.
* A. Asok and J. Fasel, *Algebraic vector bundles on spheres*, J. Topol. 7 (2014), 894–926,
  DOI: `10.1112/jtopol/jtt046`.
* A. Vishik, *Motives of quadrics with applications to the theory of quadratic forms*, Lecture
  Notes in Math. 1835 (2004), 25–101, DOI: `10.1007/978-3-540-40990-8_2`.
* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic
  Forms*, AMS Colloquium Publications 56 (2008), DOI: `10.1090/coll/056`.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, AMS GSM 67 (2004),
  DOI: `10.1090/gsm/067`.
* M.-A. Knus, *Quadratic and Hermitian Forms over Rings*, Springer (1991),
  DOI: `10.1007/978-3-642-75401-2`.
* W. Scharlau, *Quadratic and Hermitian Forms*, Springer (1985),
  DOI: `10.1007/978-3-642-69971-9`.
-/

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Matrix

universe u v

namespace PaperLib.AlgebraicGeometry.SplitQuadric

/-! ### 1. Split Odd and Even Affine Quadric Algebras and Schemes -/

section SplitQuadrics

variable (R : Type u) [CommRing R]

private def algSpecPreimageHom {Q : Type u} [CommRing Q] [Algebra R Q] {A : CommAlgCat.{u} R}
    (s : (algSpec (.of R)).obj (Opposite.op A) ⟶
      (algSpec (.of R)).obj (Opposite.op (CommAlgCat.of R Q))) : Q →ₐ[R] A :=
  ((algSpec.fullyFaithful (R := .of R)).preimage s).unop.hom

private def algSpecOfHomEquiv (Q : Type u) [CommRing Q] [Algebra R Q] (A : CommAlgCat.{u} R) :
    ((algSpec (.of R)).obj (Opposite.op A) ⟶
      (algSpec (.of R)).obj (Opposite.op (CommAlgCat.of R Q))) ≃ (Q →ₐ[R] A) where
  toFun := algSpecPreimageHom R
  invFun φ := (algSpec (.of R)).map (CommAlgCat.ofHom φ).op
  left_inv s := by
    dsimp only [algSpecPreimageHom]
    rw [CommAlgCat.ofHom_hom, Quiver.Hom.op_unop, Functor.FullyFaithful.map_preimage]
  right_inv φ := by
    dsimp only [algSpecPreimageHom]
    rw [Functor.FullyFaithful.preimage_map, Quiver.Hom.unop_op, CommAlgCat.hom_ofHom]

private lemma algSpecOfHomEquiv_map_comp {Q : Type u} [CommRing Q] [Algebra R Q]
    {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (s : (algSpec (.of R)).obj (Opposite.op A) ⟶
      (algSpec (.of R)).obj (Opposite.op (CommAlgCat.of R Q))) :
    algSpecOfHomEquiv R Q B ((algSpec (.of R)).map f.op ≫ s) =
      f.hom.comp (algSpecOfHomEquiv R Q A s) := by
  rw [algSpecOfHomEquiv, algSpecOfHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_mk,
    algSpecPreimageHom, algSpecPreimageHom, Functor.FullyFaithful.preimage_comp,
    Functor.FullyFaithful.preimage_map, unop_comp, Quiver.Hom.unop_op, CommAlgCat.hom_comp]

private lemma algSpecOfHomEquiv_comp_map {Q₁ Q₂ : Type u} [CommRing Q₁] [Algebra R Q₁]
    [CommRing Q₂] [Algebra R Q₂] (h : Q₂ →ₐ[R] Q₁) (A : CommAlgCat.{u} R)
    (s : (algSpec (.of R)).obj (Opposite.op A) ⟶
      (algSpec (.of R)).obj (Opposite.op (CommAlgCat.of R Q₁))) :
    algSpecOfHomEquiv R Q₂ A (s ≫ (algSpec (.of R)).map (CommAlgCat.ofHom h).op) =
      (algSpecOfHomEquiv R Q₁ A s).comp h := by
  rw [algSpecOfHomEquiv, algSpecOfHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_mk,
    algSpecPreimageHom, algSpecPreimageHom, Functor.FullyFaithful.preimage_comp,
    Functor.FullyFaithful.preimage_map, unop_comp, Quiver.Hom.unop_op, CommAlgCat.hom_comp,
    CommAlgCat.hom_ofHom]

private lemma liftₐ_mk_apply {P : Type u} [CommRing P] [Algebra R P] (I : Ideal P)
    {A : Type v} [CommRing A] [Algebra R A] (f : P →ₐ[R] A) (hf : ∀ a ∈ I, f a = 0) (x : P) :
    Ideal.Quotient.liftₐ I f hf (Ideal.Quotient.mk I x) = f x := by
  rw [← Ideal.Quotient.mkₐ_eq_mk R, ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

/-- The defining polynomial $\sum_{i=0}^{n-1} x_i y_i - 1$ of the split odd affine quadric
$Q_{2n-1}$ in `MvPolynomial (Fin n ⊕ Fin n) R`. -/
def oddQuadricPoly (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) R :=
  ∑ i : Fin n, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) - 1

/-- Definitional formula for `PaperLib.AlgebraicGeometry.SplitQuadric.oddQuadricPoly`. -/
lemma oddQuadricPoly_def (n : ℕ) :
    oddQuadricPoly R n =
      ∑ i : Fin n, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) - 1 := (rfl)

@[simp, grind =]
theorem aeval_oddQuadricPoly {A : Type v} [CommRing A] [Algebra R A] (n : ℕ)
    (a b : Fin n → A) :
    MvPolynomial.aeval (R := R) (Sum.elim a b) (oddQuadricPoly R n) = a ⬝ᵥ b - 1 := by
  simp [oddQuadricPoly_def, dotProduct]

/-- Coordinate $R$-algebra $R[x_0, \dots, x_{n-1}, y_0, \dots, y_{n-1}] / (\sum_i x_i y_i - 1)$
of the split odd affine quadric $Q_{2n-1}$. -/
abbrev OddSplitQuadricRing (n : ℕ) : Type u :=
  MvPolynomial (Fin n ⊕ Fin n) R ⧸ Ideal.span {oddQuadricPoly R n}

/-- The first $n$ coordinate generators $\bar{x}_i$ of `OddSplitQuadricRing R n`. -/
def oddQuadricX (n : ℕ) (i : Fin n) : OddSplitQuadricRing R n :=
  Ideal.Quotient.mk (Ideal.span {oddQuadricPoly R n}) (MvPolynomial.X (Sum.inl i))

/-- Definitional formula for `PaperLib.AlgebraicGeometry.SplitQuadric.oddQuadricX`. -/
lemma oddQuadricX_def (n : ℕ) (i : Fin n) :
    oddQuadricX R n i =
      Ideal.Quotient.mk (Ideal.span {oddQuadricPoly R n}) (MvPolynomial.X (Sum.inl i)) := (rfl)

/-- The dual $n$ coordinate generators $\bar{y}_i$ of `OddSplitQuadricRing R n`. -/
def oddQuadricY (n : ℕ) (i : Fin n) : OddSplitQuadricRing R n :=
  Ideal.Quotient.mk (Ideal.span {oddQuadricPoly R n}) (MvPolynomial.X (Sum.inr i))

/-- Definitional formula for `PaperLib.AlgebraicGeometry.SplitQuadric.oddQuadricY`. -/
lemma oddQuadricY_def (n : ℕ) (i : Fin n) :
    oddQuadricY R n i =
      Ideal.Quotient.mk (Ideal.span {oddQuadricPoly R n}) (MvPolynomial.X (Sum.inr i)) := (rfl)

/-- Universal quadratic relation $\bar{x} \cdot \bar{y} = 1$ in `OddSplitQuadricRing R n`. -/
@[simp, grind =]
theorem oddQuadricX_dotProduct_oddQuadricY (n : ℕ) :
    oddQuadricX R n ⬝ᵥ oddQuadricY R n = 1 := by
  let I := Ideal.span {oddQuadricPoly R n}
  have h0 : Ideal.Quotient.mk I (oddQuadricPoly R n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have h1 : Ideal.Quotient.mk I (oddQuadricPoly R n) = oddQuadricX R n ⬝ᵥ oddQuadricY R n - 1 := by
    change Ideal.Quotient.mk I (∑ i : Fin n,
      MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) - 1) = _
    simp [I, dotProduct, oddQuadricX_def, oddQuadricY_def]
  exact sub_eq_zero.mp (h1.symm.trans h0)

/-- The split odd affine quadric scheme $Q_{2n-1}$ over `Spec R`, realized as an object of
`Over (Spec (.of R))` via `algSpec`. Its body is exposed so that morphisms in
`Over (Spec (.of R))` compute directly via `algSpec`. -/
@[expose] def oddSplitQuadric (n : ℕ) : Over (Spec (.of R)) :=
  (algSpec (.of R)).obj (Opposite.op (CommAlgCat.of R (OddSplitQuadricRing R n)))

/-- Definitional formula for `PaperLib.AlgebraicGeometry.SplitQuadric.oddSplitQuadric`. -/
lemma oddSplitQuadric_def (n : ℕ) :
    oddSplitQuadric R n =
      (algSpec (.of R)).obj (Opposite.op (CommAlgCat.of R (OddSplitQuadricRing R n))) := (rfl)

private lemma map_oddQuadricX_dotProduct {n : ℕ} {A : Type v} [CommRing A] [Algebra R A]
    (φ : OddSplitQuadricRing R n →ₐ[R] A) :
    (fun i ↦ φ (oddQuadricX R n i)) ⬝ᵥ (fun i ↦ φ (oddQuadricY R n i)) = 1 := by
  simp only [dotProduct, ← map_mul, ← map_sum]
  rw [← map_one φ]
  exact congrArg φ (oddQuadricX_dotProduct_oddQuadricY R n)

private lemma aeval_eq_zero_of_mem_oddQuadricSpan {n : ℕ} {A : Type v} [CommRing A] [Algebra R A]
    {a b : Fin n → A} (hab : a ⬝ᵥ b = 1) :
    ∀ f ∈ Ideal.span {oddQuadricPoly R n}, MvPolynomial.aeval (R := R) (Sum.elim a b) f = 0 := by
  intro f hf
  rw [Ideal.mem_span_singleton] at hf
  obtain ⟨q, rfl⟩ := hf
  simp [hab]

/-- Equivalence between $R$-algebra homomorphisms `OddSplitQuadricRing R n →ₐ[R] A` and pairs of
vectors `(a, b) : (Fin n → A) × (Fin n → A)` satisfying $a \cdot b = 1$. -/
def oddQuadricAlgHomEquiv (n : ℕ) (A : Type v) [CommRing A] [Algebra R A] :
    (OddSplitQuadricRing R n →ₐ[R] A) ≃ {p : (Fin n → A) × (Fin n → A) // p.1 ⬝ᵥ p.2 = 1} where
  toFun φ := ⟨(fun i ↦ φ (oddQuadricX R n i), fun i ↦ φ (oddQuadricY R n i)),
    map_oddQuadricX_dotProduct R φ⟩
  invFun p :=
    Ideal.Quotient.liftₐ (Ideal.span {oddQuadricPoly R n})
      (MvPolynomial.aeval (Sum.elim p.1.1 p.1.2)) (aeval_eq_zero_of_mem_oddQuadricSpan R p.2)
  left_inv φ := by
    dsimp only
    apply Ideal.Quotient.algHom_ext
    rw [Ideal.Quotient.liftₐ_comp]
    apply MvPolynomial.algHom_ext
    rintro (i | i) <;> simp [oddQuadricX_def, oddQuadricY_def, Ideal.Quotient.mkₐ_eq_mk]
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · dsimp only
      rw [oddQuadricX_def, liftₐ_mk_apply]; simp
    · dsimp only
      rw [oddQuadricY_def, liftₐ_mk_apply]; simp

@[simp, grind =]
theorem fst_oddQuadricAlgHomEquiv {n : ℕ} {A : Type v} [CommRing A] [Algebra R A]
    (φ : OddSplitQuadricRing R n →ₐ[R] A) (i : Fin n) :
    (oddQuadricAlgHomEquiv R n A φ).1.1 i = φ (oddQuadricX R n i) := (rfl)

@[simp, grind =]
theorem snd_oddQuadricAlgHomEquiv {n : ℕ} {A : Type v} [CommRing A] [Algebra R A]
    (φ : OddSplitQuadricRing R n →ₐ[R] A) (i : Fin n) :
    (oddQuadricAlgHomEquiv R n A φ).1.2 i = φ (oddQuadricY R n i) := (rfl)

@[simp, grind =]
theorem oddQuadricAlgHomEquiv_symm_apply_oddQuadricX {n : ℕ} {A : Type v} [CommRing A]
    [Algebra R A] (p : {p : (Fin n → A) × (Fin n → A) // p.1 ⬝ᵥ p.2 = 1}) (i : Fin n) :
    (oddQuadricAlgHomEquiv R n A).symm p (oddQuadricX R n i) = p.1.1 i := by
  change Ideal.Quotient.liftₐ _ _ _ (oddQuadricX R n i) = _
  rw [oddQuadricX_def, liftₐ_mk_apply]; simp

@[simp, grind =]
theorem oddQuadricAlgHomEquiv_symm_apply_oddQuadricY {n : ℕ} {A : Type v} [CommRing A]
    [Algebra R A] (p : {p : (Fin n → A) × (Fin n → A) // p.1 ⬝ᵥ p.2 = 1}) (i : Fin n) :
    (oddQuadricAlgHomEquiv R n A).symm p (oddQuadricY R n i) = p.1.2 i := by
  change Ideal.Quotient.liftₐ _ _ _ (oddQuadricY R n i) = _
  rw [oddQuadricY_def, liftₐ_mk_apply]; simp

variable {R} in
/-- Two $R$-algebra homomorphisms out of `OddSplitQuadricRing R n` are equal iff they agree on all
generators `oddQuadricX` and `oddQuadricY`. -/
@[ext]
theorem oddQuadricAlgHom_ext {n : ℕ} {A : Type v} [CommRing A] [Algebra R A]
    {φ ψ : OddSplitQuadricRing R n →ₐ[R] A}
    (hx : ∀ i, φ (oddQuadricX R n i) = ψ (oddQuadricX R n i))
    (hy : ∀ i, φ (oddQuadricY R n i) = ψ (oddQuadricY R n i)) : φ = ψ :=
  (oddQuadricAlgHomEquiv R n A).injective <| Subtype.ext <| Prod.ext (funext hx) (funext hy)

private def oddSplitQuadricAlgHomEquiv (n : ℕ) (A : CommAlgCat.{u} R) :
    ((algSpec (.of R)).obj (Opposite.op A) ⟶ oddSplitQuadric R n) ≃
      (OddSplitQuadricRing R n →ₐ[R] A) :=
  algSpecOfHomEquiv R (OddSplitQuadricRing R n) A

private lemma oddSplitQuadricAlgHomEquiv_map_comp {n : ℕ} {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (s : (algSpec (.of R)).obj (Opposite.op A) ⟶ oddSplitQuadric R n) :
    oddSplitQuadricAlgHomEquiv R n B ((algSpec (.of R)).map f.op ≫ s) =
      f.hom.comp (oddSplitQuadricAlgHomEquiv R n A s) :=
  algSpecOfHomEquiv_map_comp R f s

/-- Functor-of-points equivalence identifying morphisms `Spec A ⟶ oddSplitQuadric R n` over
`Spec R` with pairs `(a, b) : (Fin n → A) × (Fin n → A)` satisfying $a \cdot b = 1$. -/
def oddSplitQuadricHomEquiv (n : ℕ) (A : CommAlgCat.{u} R) :
    ((algSpec (.of R)).obj (Opposite.op A) ⟶ oddSplitQuadric R n) ≃
      {p : (Fin n → A) × (Fin n → A) // p.1 ⬝ᵥ p.2 = 1} :=
  (oddSplitQuadricAlgHomEquiv R n A).trans (oddQuadricAlgHomEquiv.{u, u} R n A)

@[simp, grind =]
theorem oddSplitQuadricHomEquiv_symm_apply (n : ℕ) (A : CommAlgCat.{u} R)
    (p : {p : (Fin n → A) × (Fin n → A) // p.1 ⬝ᵥ p.2 = 1}) :
    (oddSplitQuadricHomEquiv R n A).symm p =
      (algSpec (.of R)).map (CommAlgCat.ofHom ((oddQuadricAlgHomEquiv.{u, u} R n A).symm p)).op :=
  (rfl)

@[simp, grind =]
theorem oddSplitQuadricHomEquiv_map_comp {n : ℕ} {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (s : (algSpec (.of R)).obj (Opposite.op A) ⟶ oddSplitQuadric R n) :
    (oddSplitQuadricHomEquiv R n B ((algSpec (.of R)).map f.op ≫ s)).1 =
      (f.hom ∘ (oddSplitQuadricHomEquiv R n A s).1.1,
       f.hom ∘ (oddSplitQuadricHomEquiv R n A s).1.2) := by
  rw [oddSplitQuadricHomEquiv, oddSplitQuadricHomEquiv, Equiv.trans_apply, Equiv.trans_apply,
    oddSplitQuadricAlgHomEquiv_map_comp]
  rfl

/-- The defining polynomial $\sum_{i=0}^{n-1} x_i y_i - z(1 - z)$ of the split even affine quadric
$Q_{2n}$ in `MvPolynomial (Option (Fin n ⊕ Fin n)) R`. -/
def evenQuadricPoly (n : ℕ) : MvPolynomial (Option (Fin n ⊕ Fin n)) R :=
  ∑ i : Fin n, MvPolynomial.X (some (Sum.inl i)) * MvPolynomial.X (some (Sum.inr i)) -
    MvPolynomial.X none * (1 - MvPolynomial.X none)

/-- Definitional formula for `PaperLib.AlgebraicGeometry.SplitQuadric.evenQuadricPoly`. -/
lemma evenQuadricPoly_def (n : ℕ) :
    evenQuadricPoly R n =
      ∑ i : Fin n, MvPolynomial.X (some (Sum.inl i)) * MvPolynomial.X (some (Sum.inr i)) -
        MvPolynomial.X none * (1 - MvPolynomial.X none) := (rfl)

/-- Evaluating `evenQuadricPoly R n` via `Option.elim` computes $a \cdot b - c(1 - c)$. -/
theorem aeval_evenQuadricPoly {A : Type v} [CommRing A] [Algebra R A] (n : ℕ)
    (a b : Fin n → A) (c : A) :
    MvPolynomial.aeval (R := R) (fun o ↦ Option.elim o c (Sum.elim a b)) (evenQuadricPoly R n) =
      a ⬝ᵥ b - c * (1 - c) := by
  simp [evenQuadricPoly_def, dotProduct]

/-- Coordinate $R$-algebra
$R[x_0, \dots, x_{n-1}, y_0, \dots, y_{n-1}, z] / (\sum_i x_i y_i - z(1 - z))$ of the split even
affine quadric $Q_{2n}$. -/
abbrev EvenSplitQuadricRing (n : ℕ) : Type u :=
  MvPolynomial (Option (Fin n ⊕ Fin n)) R ⧸ Ideal.span {evenQuadricPoly R n}

/-- The first $n$ coordinate generators $\bar{x}_i$ of `EvenSplitQuadricRing R n`. -/
def evenQuadricX (n : ℕ) (i : Fin n) : EvenSplitQuadricRing R n :=
  Ideal.Quotient.mk (Ideal.span {evenQuadricPoly R n}) (MvPolynomial.X (some (Sum.inl i)))

/-- Definitional formula for `PaperLib.AlgebraicGeometry.SplitQuadric.evenQuadricX`. -/
lemma evenQuadricX_def (n : ℕ) (i : Fin n) :
    evenQuadricX R n i =
      Ideal.Quotient.mk (Ideal.span {evenQuadricPoly R n}) (MvPolynomial.X (some (Sum.inl i))) :=
  (rfl)

/-- The dual $n$ coordinate generators $\bar{y}_i$ of `EvenSplitQuadricRing R n`. -/
def evenQuadricY (n : ℕ) (i : Fin n) : EvenSplitQuadricRing R n :=
  Ideal.Quotient.mk (Ideal.span {evenQuadricPoly R n}) (MvPolynomial.X (some (Sum.inr i)))

/-- Definitional formula for `PaperLib.AlgebraicGeometry.SplitQuadric.evenQuadricY`. -/
lemma evenQuadricY_def (n : ℕ) (i : Fin n) :
    evenQuadricY R n i =
      Ideal.Quotient.mk (Ideal.span {evenQuadricPoly R n}) (MvPolynomial.X (some (Sum.inr i))) :=
  (rfl)

/-- The polar coordinate generator $\bar{z}$ of `EvenSplitQuadricRing R n`. -/
def evenQuadricZ (n : ℕ) : EvenSplitQuadricRing R n :=
  Ideal.Quotient.mk (Ideal.span {evenQuadricPoly R n}) (MvPolynomial.X none)

/-- Definitional formula for `PaperLib.AlgebraicGeometry.SplitQuadric.evenQuadricZ`. -/
lemma evenQuadricZ_def (n : ℕ) :
    evenQuadricZ R n = Ideal.Quotient.mk (Ideal.span {evenQuadricPoly R n}) (MvPolynomial.X none) :=
  (rfl)

/-- Universal quadratic relation $\bar{x} \cdot \bar{y} = \bar{z}(1 - \bar{z})$ in
`EvenSplitQuadricRing R n`. -/
@[simp, grind =]
theorem evenQuadricX_dotProduct_evenQuadricY (n : ℕ) :
    evenQuadricX R n ⬝ᵥ evenQuadricY R n = evenQuadricZ R n * (1 - evenQuadricZ R n) := by
  let I := Ideal.span {evenQuadricPoly R n}
  have h0 : Ideal.Quotient.mk I (evenQuadricPoly R n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have h1 : Ideal.Quotient.mk I (evenQuadricPoly R n) =
      evenQuadricX R n ⬝ᵥ evenQuadricY R n - evenQuadricZ R n * (1 - evenQuadricZ R n) := by
    change Ideal.Quotient.mk I
      (∑ i : Fin n, MvPolynomial.X (some (Sum.inl i)) * MvPolynomial.X (some (Sum.inr i)) -
        MvPolynomial.X none * (1 - MvPolynomial.X none)) = _
    simp [I, dotProduct, evenQuadricX_def, evenQuadricY_def, evenQuadricZ_def]
  exact sub_eq_zero.mp (h1.symm.trans h0)

/-- The split even affine quadric scheme $Q_{2n}$ over `Spec R`, realized as an object of
`Over (Spec (.of R))` via `algSpec`. Its body is exposed so that morphisms in
`Over (Spec (.of R))` compute directly via `algSpec`. -/
@[expose] def evenSplitQuadric (n : ℕ) : Over (Spec (.of R)) :=
  (algSpec (.of R)).obj (Opposite.op (CommAlgCat.of R (EvenSplitQuadricRing R n)))

/-- Definitional formula for `PaperLib.AlgebraicGeometry.SplitQuadric.evenSplitQuadric`. -/
lemma evenSplitQuadric_def (n : ℕ) :
    evenSplitQuadric R n =
      (algSpec (.of R)).obj (Opposite.op (CommAlgCat.of R (EvenSplitQuadricRing R n))) := (rfl)

private lemma map_evenQuadricX_dotProduct {n : ℕ} {A : Type v} [CommRing A] [Algebra R A]
    (φ : EvenSplitQuadricRing R n →ₐ[R] A) :
    (fun i ↦ φ (evenQuadricX R n i)) ⬝ᵥ (fun i ↦ φ (evenQuadricY R n i)) =
      φ (evenQuadricZ R n) * (1 - φ (evenQuadricZ R n)) := by
  simp only [dotProduct, ← map_mul, ← map_sum]
  rw [← map_one φ, ← map_sub, ← map_mul]
  exact congrArg φ (evenQuadricX_dotProduct_evenQuadricY R n)

private lemma aeval_eq_zero_of_mem_evenQuadricSpan {n : ℕ} {A : Type v} [CommRing A] [Algebra R A]
    {a b : Fin n → A} {c : A} (habc : a ⬝ᵥ b = c * (1 - c)) :
    ∀ f ∈ Ideal.span {evenQuadricPoly R n},
      MvPolynomial.aeval (R := R) (fun o ↦ Option.elim o c (Sum.elim a b)) f = 0 := by
  intro f hf
  rw [Ideal.mem_span_singleton] at hf
  obtain ⟨q, rfl⟩ := hf
  simp [aeval_evenQuadricPoly, habc]

/-- Equivalence between $R$-algebra homomorphisms `EvenSplitQuadricRing R n →ₐ[R] A` and triples
`(a, b, c) : (Fin n → A) × (Fin n → A) × A` satisfying $a \cdot b = c(1 - c)$. -/
def evenQuadricAlgHomEquiv (n : ℕ) (A : Type v) [CommRing A] [Algebra R A] :
    (EvenSplitQuadricRing R n →ₐ[R] A) ≃
      {p : (Fin n → A) × (Fin n → A) × A // p.1 ⬝ᵥ p.2.1 = p.2.2 * (1 - p.2.2)} where
  toFun φ :=
    ⟨(fun i ↦ φ (evenQuadricX R n i), fun i ↦ φ (evenQuadricY R n i), φ (evenQuadricZ R n)),
      map_evenQuadricX_dotProduct R φ⟩
  invFun p :=
    Ideal.Quotient.liftₐ (Ideal.span {evenQuadricPoly R n})
      (MvPolynomial.aeval (fun o ↦ Option.elim o p.1.2.2 (Sum.elim p.1.1 p.1.2.1)))
      (aeval_eq_zero_of_mem_evenQuadricSpan R p.2)
  left_inv φ := by
    dsimp only
    apply Ideal.Quotient.algHom_ext
    rw [Ideal.Quotient.liftₐ_comp]
    apply MvPolynomial.algHom_ext
    rintro (_ | (i | i)) <;>
      simp [evenQuadricX_def, evenQuadricY_def, evenQuadricZ_def, Ideal.Quotient.mkₐ_eq_mk]
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_)
    · dsimp only; rw [evenQuadricX_def, liftₐ_mk_apply]; simp
    · dsimp only; rw [evenQuadricY_def, liftₐ_mk_apply]; simp
    · dsimp only; rw [evenQuadricZ_def, liftₐ_mk_apply]; simp

@[simp, grind =]
theorem fst_evenQuadricAlgHomEquiv {n : ℕ} {A : Type v} [CommRing A] [Algebra R A]
    (φ : EvenSplitQuadricRing R n →ₐ[R] A) (i : Fin n) :
    (evenQuadricAlgHomEquiv R n A φ).1.1 i = φ (evenQuadricX R n i) := (rfl)

@[simp, grind =]
theorem snd_fst_evenQuadricAlgHomEquiv {n : ℕ} {A : Type v} [CommRing A] [Algebra R A]
    (φ : EvenSplitQuadricRing R n →ₐ[R] A) (i : Fin n) :
    (evenQuadricAlgHomEquiv R n A φ).1.2.1 i = φ (evenQuadricY R n i) := (rfl)

@[simp, grind =]
theorem snd_snd_evenQuadricAlgHomEquiv {n : ℕ} {A : Type v} [CommRing A] [Algebra R A]
    (φ : EvenSplitQuadricRing R n →ₐ[R] A) :
    (evenQuadricAlgHomEquiv R n A φ).1.2.2 = φ (evenQuadricZ R n) := (rfl)

@[simp, grind =]
theorem evenQuadricAlgHomEquiv_symm_apply_evenQuadricX {n : ℕ} {A : Type v} [CommRing A]
    [Algebra R A]
    (p : {p : (Fin n → A) × (Fin n → A) × A // p.1 ⬝ᵥ p.2.1 = p.2.2 * (1 - p.2.2)}) (i : Fin n) :
    (evenQuadricAlgHomEquiv R n A).symm p (evenQuadricX R n i) = p.1.1 i := by
  change Ideal.Quotient.liftₐ _ _ _ (evenQuadricX R n i) = _
  rw [evenQuadricX_def, liftₐ_mk_apply]; simp

@[simp, grind =]
theorem evenQuadricAlgHomEquiv_symm_apply_evenQuadricY {n : ℕ} {A : Type v} [CommRing A]
    [Algebra R A]
    (p : {p : (Fin n → A) × (Fin n → A) × A // p.1 ⬝ᵥ p.2.1 = p.2.2 * (1 - p.2.2)}) (i : Fin n) :
    (evenQuadricAlgHomEquiv R n A).symm p (evenQuadricY R n i) = p.1.2.1 i := by
  change Ideal.Quotient.liftₐ _ _ _ (evenQuadricY R n i) = _
  rw [evenQuadricY_def, liftₐ_mk_apply]; simp

@[simp, grind =]
theorem evenQuadricAlgHomEquiv_symm_apply_evenQuadricZ {n : ℕ} {A : Type v} [CommRing A]
    [Algebra R A]
    (p : {p : (Fin n → A) × (Fin n → A) × A // p.1 ⬝ᵥ p.2.1 = p.2.2 * (1 - p.2.2)}) :
    (evenQuadricAlgHomEquiv R n A).symm p (evenQuadricZ R n) = p.1.2.2 := by
  change Ideal.Quotient.liftₐ _ _ _ (evenQuadricZ R n) = _
  rw [evenQuadricZ_def, liftₐ_mk_apply]; simp

variable {R} in
/-- Two $R$-algebra homomorphisms out of `EvenSplitQuadricRing R n` are equal iff they agree on all
generators `evenQuadricX`, `evenQuadricY`, and `evenQuadricZ`. -/
@[ext]
theorem evenQuadricAlgHom_ext {n : ℕ} {A : Type v} [CommRing A] [Algebra R A]
    {φ ψ : EvenSplitQuadricRing R n →ₐ[R] A}
    (hx : ∀ i, φ (evenQuadricX R n i) = ψ (evenQuadricX R n i))
    (hy : ∀ i, φ (evenQuadricY R n i) = ψ (evenQuadricY R n i))
    (hz : φ (evenQuadricZ R n) = ψ (evenQuadricZ R n)) : φ = ψ :=
  (evenQuadricAlgHomEquiv R n A).injective <|
    Subtype.ext <| Prod.ext (funext hx) (Prod.ext (funext hy) hz)

private def evenSplitQuadricAlgHomEquiv (n : ℕ) (A : CommAlgCat.{u} R) :
    ((algSpec (.of R)).obj (Opposite.op A) ⟶ evenSplitQuadric R n) ≃
      (EvenSplitQuadricRing R n →ₐ[R] A) :=
  algSpecOfHomEquiv R (EvenSplitQuadricRing R n) A

private lemma evenSplitQuadricAlgHomEquiv_map_comp {n : ℕ} {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (s : (algSpec (.of R)).obj (Opposite.op A) ⟶ evenSplitQuadric R n) :
    evenSplitQuadricAlgHomEquiv R n B ((algSpec (.of R)).map f.op ≫ s) =
      f.hom.comp (evenSplitQuadricAlgHomEquiv R n A s) :=
  algSpecOfHomEquiv_map_comp R f s

/-- Functor-of-points equivalence identifying morphisms `Spec A ⟶ evenSplitQuadric R n` over
`Spec R` with triples `(a, b, c) : (Fin n → A) × (Fin n → A) × A` satisfying
$a \cdot b = c(1 - c)$. -/
def evenSplitQuadricHomEquiv (n : ℕ) (A : CommAlgCat.{u} R) :
    ((algSpec (.of R)).obj (Opposite.op A) ⟶ evenSplitQuadric R n) ≃
      {p : (Fin n → A) × (Fin n → A) × A // p.1 ⬝ᵥ p.2.1 = p.2.2 * (1 - p.2.2)} :=
  (evenSplitQuadricAlgHomEquiv R n A).trans (evenQuadricAlgHomEquiv.{u, u} R n A)

@[simp, grind =]
theorem evenSplitQuadricHomEquiv_symm_apply (n : ℕ) (A : CommAlgCat.{u} R)
    (p : {p : (Fin n → A) × (Fin n → A) × A // p.1 ⬝ᵥ p.2.1 = p.2.2 * (1 - p.2.2)}) :
    (evenSplitQuadricHomEquiv R n A).symm p =
      (algSpec (.of R)).map (CommAlgCat.ofHom ((evenQuadricAlgHomEquiv.{u, u} R n A).symm p)).op :=
  (rfl)

@[simp, grind =]
theorem evenSplitQuadricHomEquiv_map_comp {n : ℕ} {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (s : (algSpec (.of R)).obj (Opposite.op A) ⟶ evenSplitQuadric R n) :
    (evenSplitQuadricHomEquiv R n B ((algSpec (.of R)).map f.op ≫ s)).1 =
      (f.hom ∘ (evenSplitQuadricHomEquiv R n A s).1.1,
       f.hom ∘ (evenSplitQuadricHomEquiv R n A s).1.2.1,
       f.hom (evenSplitQuadricHomEquiv R n A s).1.2.2) := by
  rw [evenSplitQuadricHomEquiv, evenSplitQuadricHomEquiv, Equiv.trans_apply, Equiv.trans_apply,
    evenSplitQuadricAlgHomEquiv_map_comp]
  rfl

/-- Canonical $R$-rational basepoint section of `oddSplitQuadric R (n + 1)` given by the standard
unit pair `(Pi.single 0 1, Pi.single 0 1)`. -/
def oddSplitQuadricBasepoint (n : ℕ) :
    (algSpec (.of R)).obj (Opposite.op (CommAlgCat.of R R)) ⟶ oddSplitQuadric R (n + 1) :=
  (oddSplitQuadricHomEquiv R (n + 1) (CommAlgCat.of R R)).symm
    ⟨(Pi.single 0 1, Pi.single 0 1), by simp⟩

/-- Definitional formula for `PaperLib.AlgebraicGeometry.SplitQuadric.oddSplitQuadricBasepoint`. -/
lemma oddSplitQuadricBasepoint_def (n : ℕ) :
    oddSplitQuadricBasepoint R n =
      (oddSplitQuadricHomEquiv R (n + 1) (CommAlgCat.of R R)).symm
        ⟨(Pi.single 0 1, Pi.single 0 1), by simp⟩ := (rfl)

@[simp, grind =]
theorem oddSplitQuadricHomEquiv_basepoint (n : ℕ) :
    (oddSplitQuadricHomEquiv R (n + 1) (CommAlgCat.of R R) (oddSplitQuadricBasepoint R n)).1 =
      (Pi.single 0 1, Pi.single 0 1) := by
  rw [oddSplitQuadricBasepoint_def, Equiv.apply_symm_apply]

/-- Canonical zero polar $R$-rational basepoint section `(0, 0, 0)` of `evenSplitQuadric R n`. -/
def evenSplitQuadricBasepointZero (n : ℕ) :
    (algSpec (.of R)).obj (Opposite.op (CommAlgCat.of R R)) ⟶ evenSplitQuadric R n :=
  (evenSplitQuadricHomEquiv R n (CommAlgCat.of R R)).symm ⟨(0, 0, 0), by simp⟩

/-- Definitional formula for `evenSplitQuadricBasepointZero`. -/
lemma evenSplitQuadricBasepointZero_def (n : ℕ) :
    evenSplitQuadricBasepointZero R n =
      (evenSplitQuadricHomEquiv R n (CommAlgCat.of R R)).symm ⟨(0, 0, 0), by simp⟩ := (rfl)

@[simp, grind =]
theorem evenSplitQuadricHomEquiv_basepointZero (n : ℕ) :
    (evenSplitQuadricHomEquiv R n (CommAlgCat.of R R) (evenSplitQuadricBasepointZero R n)).1 =
      (0, 0, 0) := by
  rw [evenSplitQuadricBasepointZero_def, Equiv.apply_symm_apply]

/-- Canonical unit polar $R$-rational basepoint section `(0, 0, 1)` of `evenSplitQuadric R n`. -/
def evenSplitQuadricBasepointOne (n : ℕ) :
    (algSpec (.of R)).obj (Opposite.op (CommAlgCat.of R R)) ⟶ evenSplitQuadric R n :=
  (evenSplitQuadricHomEquiv R n (CommAlgCat.of R R)).symm ⟨(0, 0, 1), by simp⟩

/-- Definitional formula for `evenSplitQuadricBasepointOne`. -/
lemma evenSplitQuadricBasepointOne_def (n : ℕ) :
    evenSplitQuadricBasepointOne R n =
      (evenSplitQuadricHomEquiv R n (CommAlgCat.of R R)).symm ⟨(0, 0, 1), by simp⟩ := (rfl)

@[simp, grind =]
theorem evenSplitQuadricHomEquiv_basepointOne (n : ℕ) :
    (evenSplitQuadricHomEquiv R n (CommAlgCat.of R R) (evenSplitQuadricBasepointOne R n)).1 =
      (0, 0, 1) := by
  rw [evenSplitQuadricBasepointOne_def, Equiv.apply_symm_apply]

/-- Over any nontrivial $R$-algebra $A$, the degenerate odd quadric `OddSplitQuadricRing R 0` has no
$A$-points, demonstrating sharpness of `n + 1` in `oddSplitQuadricBasepoint`. -/
theorem isEmpty_oddQuadricAlgHom_zero (A : Type v) [CommRing A] [Algebra R A] [Nontrivial A] :
    IsEmpty (OddSplitQuadricRing R 0 →ₐ[R] A) := by
  refine ⟨fun φ ↦ ?_⟩
  have h := (oddQuadricAlgHomEquiv R 0 A φ).2
  simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty] at h
  exact zero_ne_one h

/-- Over any nontrivial commutative ring $R$, the two polar basepoints `(0, 0, 0)` and `(0, 0, 1)`
of `evenSplitQuadric R n` are distinct. -/
theorem evenSplitQuadricBasepointZero_ne_one [Nontrivial R] (n : ℕ) :
    evenSplitQuadricBasepointZero R n ≠ evenSplitQuadricBasepointOne R n := by
  intro h
  have hp := congrArg (fun s ↦ (evenSplitQuadricHomEquiv R n (CommAlgCat.of R R) s).1) h
  rw [evenSplitQuadricHomEquiv_basepointZero, evenSplitQuadricHomEquiv_basepointOne] at hp
  exact zero_ne_one (congrArg (fun p ↦ p.2.2) hp)

end SplitQuadrics

/-! ### 2. Punctured Projection, Suslin Power Morphisms, and Tautological Suslin Matrices -/

section SuslinPower

/-- Any vector `a : Fin n → A` admitting `b : Fin n → A` with $a \cdot b = 1$ generates the unit
ideal of $A$. -/
theorem span_range_eq_top_of_dotProduct_eq_one {A : Type u} [CommRing A] {n : ℕ}
    {a b : Fin n → A} (h : a ⬝ᵥ b = 1) : Ideal.span (Set.range a) = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← h, dotProduct]
  refine sum_mem fun i _ ↦ ?_
  rw [mul_comm]
  exact Ideal.mul_mem_left _ (b i) (Ideal.subset_span ⟨i, rfl⟩)

/-- Canonical projection morphism $Q_{2n-1} \to \mathbb{A}^n_R \setminus \{0\}$ over `Spec R`
sending $(x, y) \mapsto x$, constructed via `TauCeti.PuncturedAffineSpace.ofUnimodular`. -/
def oddSplitQuadricProj (R : Type u) [CommRing R] (n : ℕ) :
    oddSplitQuadric R n ⟶ TauCeti.puncturedAffineSpace.{u, 0} R (Fin n) :=
  TauCeti.PuncturedAffineSpace.ofUnimodular.{u, 0}
    (A := CommAlgCat.of R (OddSplitQuadricRing R n)) (oddQuadricX R n)
    (span_range_eq_top_of_dotProduct_eq_one (oddQuadricX_dotProduct_oddQuadricY R n))

/-- Definitional formula for `PaperLib.AlgebraicGeometry.SplitQuadric.oddSplitQuadricProj`. -/
lemma oddSplitQuadricProj_def (R : Type u) [CommRing R] (n : ℕ) :
    oddSplitQuadricProj R n =
      TauCeti.PuncturedAffineSpace.ofUnimodular.{u, 0}
        (A := CommAlgCat.of R (OddSplitQuadricRing R n)) (oddQuadricX R n)
        (span_range_eq_top_of_dotProduct_eq_one (oddQuadricX_dotProduct_oddQuadricY R n)) := (rfl)

/-- Functor-of-points compatibility for `oddSplitQuadricProj`: postcomposing an $A$-point
`(a, b)` of `oddSplitQuadric R n` with `oddSplitQuadricProj R n` yields the unimodular vector `a` in
`TauCeti.puncturedAffineSpace R (Fin n)`. -/
@[simp, grind =]
theorem coe_homEquiv_comp_oddSplitQuadricProj (R : Type u) [CommRing R] (n : ℕ)
    (A : CommAlgCat.{u} R) (s : (algSpec (.of R)).obj (Opposite.op A) ⟶ oddSplitQuadric R n) :
    (TauCeti.PuncturedAffineSpace.homEquiv.{u, 0} R (Fin n) A (s ≫ oddSplitQuadricProj R n) :
      Fin n → A) = (oddSplitQuadricHomEquiv R n A s).1.1 := by
  let s' : (algSpec (.of R)).obj (Opposite.op A) ⟶
      (algSpec (.of R)).obj (Opposite.op (CommAlgCat.of R (OddSplitQuadricRing R n))) := s
  let f : CommAlgCat.of R (OddSplitQuadricRing R n) ⟶ A :=
    ((algSpec.fullyFaithful (R := .of R)).preimage s').unop
  have hs' : (algSpec (.of R)).map f.op = s' := by
    dsimp only [f]; rw [Quiver.Hom.op_unop, Functor.FullyFaithful.map_preimage]
  let proj' : (algSpec (.of R)).obj (Opposite.op (CommAlgCat.of R (OddSplitQuadricRing R n))) ⟶
      TauCeti.puncturedAffineSpace.{u, 0} R (Fin n) :=
    TauCeti.PuncturedAffineSpace.ofUnimodular.{u, 0}
      (A := CommAlgCat.of R (OddSplitQuadricRing R n)) (oddQuadricX R n)
      (span_range_eq_top_of_dotProduct_eq_one (oddQuadricX_dotProduct_oddQuadricY R n))
  have hcomp_eq : s ≫ oddSplitQuadricProj R n = s' ≫ proj' := rfl
  have hcoord : TauCeti.PuncturedAffineSpace.coordinateAlgHom (s' ≫ proj') =
      f.hom.comp (MvPolynomial.aeval (oddQuadricX R n)) := by
    rw [← hs', TauCeti.PuncturedAffineSpace.coordinateAlgHom_comp]
    dsimp only [proj']; rw [TauCeti.PuncturedAffineSpace.coordinateAlgHom_ofUnimodular]
  ext i
  rw [TauCeti.PuncturedAffineSpace.coe_homEquiv_apply, hcomp_eq, hcoord]
  change (f.hom.comp (MvPolynomial.aeval (oddQuadricX R n))) (MvPolynomial.X i) =
    f.hom (oddQuadricX R n i)
  simp

/-- Raises the zeroth coordinate of `a : Fin (n + 1) → A` to the $d$-th power and leaves all
remaining coordinates unchanged. -/
def powerFirstCoordRow {A : Type u} [Monoid A] (d : ℕ) {n : ℕ} (a : Fin (n + 1) → A) :
    Fin (n + 1) → A :=
  Function.update a 0 (a 0 ^ d)

/-- Definitional formula for `PaperLib.AlgebraicGeometry.SplitQuadric.powerFirstCoordRow`. -/
lemma powerFirstCoordRow_def {A : Type u} [Monoid A] (d : ℕ) {n : ℕ} (a : Fin (n + 1) → A) :
    powerFirstCoordRow d a = Function.update a 0 (a 0 ^ d) := (rfl)

@[simp, grind =]
theorem powerFirstCoordRow_apply_zero {A : Type u} [Monoid A] (d : ℕ) {n : ℕ}
    (a : Fin (n + 1) → A) :
    powerFirstCoordRow d a 0 = a 0 ^ d := by simp [powerFirstCoordRow_def]

@[simp, grind =]
theorem powerFirstCoordRow_apply_of_ne {A : Type u} [Monoid A] (d : ℕ) {n : ℕ}
    (a : Fin (n + 1) → A) {i : Fin (n + 1)} (hi : i ≠ 0) :
    powerFirstCoordRow d a i = a i := by simp [powerFirstCoordRow_def, hi]

@[simp, grind =]
theorem powerFirstCoordRow_one {A : Type u} [Monoid A] {n : ℕ} (a : Fin (n + 1) → A) :
    powerFirstCoordRow 1 a = a := by
  ext i; by_cases hi : i = 0 <;> simp [hi]

@[simp, grind =]
theorem powerFirstCoordRow_powerFirstCoordRow {A : Type u} [Monoid A] (d₁ d₂ : ℕ) {n : ℕ}
    (a : Fin (n + 1) → A) :
    powerFirstCoordRow d₂ (powerFirstCoordRow d₁ a) = powerFirstCoordRow (d₁ * d₂) a := by
  ext i; by_cases hi : i = 0 <;> simp [hi, pow_mul]

@[simp, grind =]
theorem comp_powerFirstCoordRow {A : Type u} {B : Type v} [Monoid A] [Monoid B] {F : Type*}
    [FunLike F A B] [MonoidHomClass F A B] (f : F) (d : ℕ) {n : ℕ} (a : Fin (n + 1) → A) :
    f ∘ powerFirstCoordRow d a = powerFirstCoordRow d (f ∘ a) := by
  ext i; by_cases hi : i = 0 <;> simp [hi]

/-- Raising the zeroth coordinate of a unimodular vector `a : Fin (n + 1) → A` to any natural power
`d : ℕ` preserves generation of the unit ideal. -/
theorem span_range_powerFirstCoordRow {A : Type u} [CommRing A] (d : ℕ) {n : ℕ}
    {a : Fin (n + 1) → A} (ha : Ideal.span (Set.range a) = ⊤) :
    Ideal.span (Set.range (powerFirstCoordRow d a)) = ⊤ := by
  let I := Ideal.span (Set.range (powerFirstCoordRow d a))
  rcases eq_or_ne d 0 with rfl | _hd
  · exact (Ideal.eq_top_iff_one I).mpr (Ideal.subset_span ⟨0, by simp⟩)
  · have hrad : Set.range a ⊆ I.radical := by
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = 0
      · subst hi; exact ⟨d, Ideal.subset_span ⟨0, by simp⟩⟩
      · exact Ideal.le_radical (Ideal.subset_span ⟨i, by simp [hi]⟩)
    have htop : (⊤ : Ideal A) ≤ I.radical := by rw [← ha, Ideal.span_le]; exact hrad
    obtain ⟨m, hm⟩ := htop Submodule.mem_top
    rw [one_pow] at hm
    exact (Ideal.eq_top_iff_one I).mpr hm

private def powerFirstPolyAlgHom (R : Type u) [CommRing R] (n d : ℕ) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  MvPolynomial.aeval (powerFirstCoordRow d MvPolynomial.X)

private lemma comap_powerFirstPolyAlgHom_notMem_zeroLocus (R : Type u) [CommRing R] (n d : ℕ)
    {p : PrimeSpectrum (MvPolynomial (Fin (n + 1)) R)}
    (hp : p ∉ PrimeSpectrum.zeroLocus (Set.range MvPolynomial.X)) :
    PrimeSpectrum.comap
        (powerFirstPolyAlgHom R n d : MvPolynomial (Fin (n + 1)) R →+* MvPolynomial (Fin (n + 1)) R)
        p ∉
      PrimeSpectrum.zeroLocus (Set.range MvPolynomial.X) := by
  intro hq; apply hp
  rw [PrimeSpectrum.mem_zeroLocus] at hq ⊢
  rintro _ ⟨i, rfl⟩
  have hi : powerFirstPolyAlgHom R n d (MvPolynomial.X i) ∈ p.asIdeal := hq ⟨i, rfl⟩
  rw [powerFirstPolyAlgHom, MvPolynomial.aeval_X] at hi
  by_cases h0 : i = 0
  · subst h0; rw [powerFirstCoordRow_apply_zero] at hi
    rcases eq_or_ne d 0 with rfl | _hd
    · rw [pow_zero] at hi
      exact False.elim (p.isPrime.ne_top ((Ideal.eq_top_iff_one p.asIdeal).mpr hi))
    · exact p.isPrime.mem_of_pow_mem d hi
  · simpa [h0] using hi

private lemma range_powerFirstPolyAlgHom_subset (R : Type u) [CommRing R] (n d : ℕ) :
    Set.range ((TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (n + 1))).ι ≫
      Spec.map (CommRingCat.ofHom
        (powerFirstPolyAlgHom R n d :
          MvPolynomial (Fin (n + 1)) R →+* MvPolynomial (Fin (n + 1)) R))) ⊆
      Set.range (TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (n + 1))).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  let y := (TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (n + 1))).ι x
  have hy : y ∈ TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (n + 1)) := by
    rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩
  rw [Scheme.Hom.comp_apply, SetLike.mem_coe, TauCeti.mem_puncturedAffineSpaceOpens_iff,
    Spec.map_apply, CommRingCat.hom_ofHom]
  exact comap_powerFirstPolyAlgHom_notMem_zeroLocus R n d
    ((TauCeti.mem_puncturedAffineSpaceOpens_iff R (Fin (n + 1)) y).mp hy)

private def puncturedPowerFirstOpens (R : Type u) [CommRing R] (n d : ℕ) :
    (TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (n + 1)) : Scheme) ⟶
      (TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (n + 1)) : Scheme) :=
  IsOpenImmersion.lift (TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (n + 1))).ι
    ((TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (n + 1))).ι ≫
      Spec.map (CommRingCat.ofHom
        (powerFirstPolyAlgHom R n d :
          MvPolynomial (Fin (n + 1)) R →+* MvPolynomial (Fin (n + 1)) R)))
    (range_powerFirstPolyAlgHom_subset R n d)

private theorem puncturedPowerFirstOpens_ι (R : Type u) [CommRing R] (n d : ℕ) :
    puncturedPowerFirstOpens R n d ≫
      (TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (n + 1))).ι =
      (TauCeti.puncturedAffineSpaceOpens.{u, 0} R (Fin (n + 1))).ι ≫
        ((algSpec (.of R)).map (CommAlgCat.ofHom (powerFirstPolyAlgHom R n d)).op).left := by
  rw [puncturedPowerFirstOpens, IsOpenImmersion.lift_fac, TauCeti.algSpec_map_left_ofAlgHom]
  rfl

/-- The scheme endomorphism of `TauCeti.puncturedAffineSpace R (Fin (n + 1))` over `Spec R` sending
$(a_0, a_1, \dots, a_n) \mapsto (a_0^d, a_1, \dots, a_n)$. At $d = n!$, this is Suslin's morphism
$\psi_{n+1}$. -/
def puncturedPowerFirstHom (R : Type u) [CommRing R] (n d : ℕ) :
    TauCeti.puncturedAffineSpace.{u, 0} R (Fin (n + 1)) ⟶
      TauCeti.puncturedAffineSpace.{u, 0} R (Fin (n + 1)) :=
  Over.homMk (puncturedPowerFirstOpens R n d) <| by
    have h := congrArg
      (· ≫ ((algSpec (.of R)).obj (op (CommAlgCat.of R (MvPolynomial (Fin (n + 1)) R)))).hom)
      (puncturedPowerFirstOpens_ι R n d)
    have hw := Over.w ((algSpec (.of R)).map (CommAlgCat.ofHom (powerFirstPolyAlgHom R n d)).op)
    exact ((Category.assoc _ _ _).symm.trans h).trans
      ((Category.assoc _ _ _).trans (congrArg _ hw))

private theorem puncturedPowerFirstHom_comp_toAffineSpace (R : Type u) [CommRing R] (n d : ℕ) :
    puncturedPowerFirstHom R n d ≫
      TauCeti.PuncturedAffineSpace.toAffineSpace.{u, 0} R (Fin (n + 1)) =
      TauCeti.PuncturedAffineSpace.toAffineSpace.{u, 0} R (Fin (n + 1)) ≫
        (algSpec (.of R)).map (CommAlgCat.ofHom (powerFirstPolyAlgHom R n d)).op := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left, TauCeti.PuncturedAffineSpace.toAffineSpace_left]
  exact puncturedPowerFirstOpens_ι R n d

/-- Functor-of-points action of `puncturedPowerFirstHom R n d` on a unimodular vector `a`. -/
@[simp, grind =]
theorem ofUnimodular_comp_puncturedPowerFirstHom (R : Type u) [CommRing R] {n : ℕ} (d : ℕ)
    {A : CommAlgCat.{u} R} (a : Fin (n + 1) → A) (ha : Ideal.span (Set.range a) = ⊤) :
    TauCeti.PuncturedAffineSpace.ofUnimodular.{u, 0} a ha ≫ puncturedPowerFirstHom R n d =
      TauCeti.PuncturedAffineSpace.ofUnimodular.{u, 0} (powerFirstCoordRow d a)
        (span_range_powerFirstCoordRow d ha) := by
  rw [← cancel_mono (TauCeti.PuncturedAffineSpace.toAffineSpace.{u, 0} R (Fin (n + 1))),
    Category.assoc, puncturedPowerFirstHom_comp_toAffineSpace,
    ← Category.assoc, TauCeti.PuncturedAffineSpace.ofUnimodular_comp_toAffineSpace,
    TauCeti.PuncturedAffineSpace.ofUnimodular_comp_toAffineSpace,
    ← Functor.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp]
  congr 3
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i = 0 <;> simp [powerFirstPolyAlgHom, hi]

@[simp, grind =]
theorem coe_homEquiv_comp_puncturedPowerFirstHom (R : Type u) [CommRing R] (n d : ℕ)
    (A : CommAlgCat.{u} R)
    (s : (algSpec (.of R)).obj (Opposite.op A) ⟶
      TauCeti.puncturedAffineSpace.{u, 0} R (Fin (n + 1))) :
    (TauCeti.PuncturedAffineSpace.homEquiv.{u, 0} R (Fin (n + 1)) A
      (s ≫ puncturedPowerFirstHom R n d) : Fin (n + 1) → A) =
      powerFirstCoordRow d (TauCeti.PuncturedAffineSpace.homEquiv.{u, 0} R (Fin (n + 1)) A s) := by
  obtain ⟨⟨a, ha⟩, rfl⟩ :=
    (TauCeti.PuncturedAffineSpace.homEquiv.{u, 0} R (Fin (n + 1)) A).symm.surjective s
  rw [Equiv.apply_symm_apply, TauCeti.PuncturedAffineSpace.homEquiv_symm_apply,
    ofUnimodular_comp_puncturedPowerFirstHom]
  ext i
  rw [TauCeti.PuncturedAffineSpace.coe_homEquiv_apply,
    TauCeti.PuncturedAffineSpace.coordinateAlgHom_ofUnimodular, MvPolynomial.aeval_X]

/-- At exponent `d = 1`, `puncturedPowerFirstHom R n 1` is the identity morphism. -/
@[simp, grind =]
theorem puncturedPowerFirstHom_one (R : Type u) [CommRing R] (n : ℕ) :
    puncturedPowerFirstHom R n 1 = 𝟙 (TauCeti.puncturedAffineSpace.{u, 0} R (Fin (n + 1))) := by
  rw [← cancel_mono (TauCeti.PuncturedAffineSpace.toAffineSpace.{u, 0} R (Fin (n + 1))),
    puncturedPowerFirstHom_comp_toAffineSpace, Category.id_comp]
  have hid : powerFirstPolyAlgHom R n 1 = AlgHom.id R (MvPolynomial (Fin (n + 1)) R) := by
    apply MvPolynomial.algHom_ext; intro i; simp [powerFirstPolyAlgHom]
  have hmap : CommAlgCat.ofHom (AlgHom.id R (MvPolynomial (Fin (n + 1)) R)) =
      𝟙 (CommAlgCat.of R (MvPolynomial (Fin (n + 1)) R)) := rfl
  rw [hid, hmap, op_id, (algSpec (.of R)).map_id, Category.comp_id]

/-- Multiplicative monoid composition law for `puncturedPowerFirstHom`: composing power morphisms of
exponents `d₁` and `d₂` yields the power morphism of exponent `d₁ * d₂`. -/
@[simp, grind =]
theorem puncturedPowerFirstHom_comp (R : Type u) [CommRing R] (n d₁ d₂ : ℕ) :
    puncturedPowerFirstHom R n d₁ ≫ puncturedPowerFirstHom R n d₂ =
      puncturedPowerFirstHom R n (d₁ * d₂) := by
  rw [← cancel_mono (TauCeti.PuncturedAffineSpace.toAffineSpace.{u, 0} R (Fin (n + 1))),
    Category.assoc, puncturedPowerFirstHom_comp_toAffineSpace,
    ← Category.assoc, puncturedPowerFirstHom_comp_toAffineSpace,
    puncturedPowerFirstHom_comp_toAffineSpace, Category.assoc,
    ← Functor.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp]
  congr 4
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i = 0 <;> simp [powerFirstPolyAlgHom, hi, pow_mul]

/-- Suslin's factorial morphism $\psi_{n+1} : \mathbb{A}^{n+1}_R \setminus \{0\} \to
\mathbb{A}^{n+1}_R \setminus \{0\}$ sending $(a_0, a_1, \dots, a_n) \mapsto
(a_0^{n!}, a_1, \dots, a_n)$. -/
def suslinPsiHom (R : Type u) [CommRing R] (n : ℕ) :
    TauCeti.puncturedAffineSpace.{u, 0} R (Fin (n + 1)) ⟶
      TauCeti.puncturedAffineSpace.{u, 0} R (Fin (n + 1)) :=
  puncturedPowerFirstHom R n n.factorial

/-- Definitional formula for `PaperLib.AlgebraicGeometry.SplitQuadric.suslinPsiHom`. -/
lemma suslinPsiHom_def (R : Type u) [CommRing R] (n : ℕ) :
    suslinPsiHom R n = puncturedPowerFirstHom R n n.factorial := (rfl)

/-- At $r = 2$ ($n = 1$), Suslin's morphism $\psi_2 : \mathbb{A}^2_R \setminus \{0\} \to
\mathbb{A}^2_R \setminus \{0\}$ is the identity morphism since $1! = 1$. -/
@[simp, grind =]
theorem suslinPsiHom_one (R : Type u) [CommRing R] :
    suslinPsiHom R 1 = 𝟙 (TauCeti.puncturedAffineSpace.{u, 0} R (Fin 2)) := by
  rw [suslinPsiHom_def, Nat.factorial_one, puncturedPowerFirstHom_one]

/-- The tautological Suslin special linear matrix in
`Matrix.SpecialLinearGroup (Fin (2 ^ (k + 1))) (OddSplitQuadricRing R (k + 2))` built from the
universal dual rows on $Q_{2k+3}$. -/
def tautologicalSuslinSL (R : Type u) [CommRing R] (k : ℕ) :
    Matrix.SpecialLinearGroup (Fin (2 ^ (k + 1))) (OddSplitQuadricRing R (k + 2)) :=
  Matrix.suslinSL (oddQuadricX R (k + 2)) (oddQuadricY R (k + 2))
    (oddQuadricX_dotProduct_oddQuadricY R (k + 2))

/-- Definitional formula for `PaperLib.AlgebraicGeometry.SplitQuadric.tautologicalSuslinSL`. -/
lemma tautologicalSuslinSL_def (R : Type u) [CommRing R] (k : ℕ) :
    tautologicalSuslinSL R k =
      Matrix.suslinSL (oddQuadricX R (k + 2)) (oddQuadricY R (k + 2))
        (oddQuadricX_dotProduct_oddQuadricY R (k + 2)) := (rfl)

@[simp, grind =]
theorem coe_tautologicalSuslinSL (R : Type u) [CommRing R] (k : ℕ) :
    (tautologicalSuslinSL R k :
      Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) (OddSplitQuadricRing R (k + 2))) =
      Matrix.suslinMatrix (oddQuadricX R (k + 2)) (oddQuadricY R (k + 2)) := by
  rw [tautologicalSuslinSL_def, Matrix.coe_suslinSL]

@[simp, grind =]
theorem tautologicalSuslinSL_zero_zero (R : Type u) [CommRing R] (k : ℕ) :
    (tautologicalSuslinSL R k :
      Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) (OddSplitQuadricRing R (k + 2))) 0 0 =
      oddQuadricX R (k + 2) 0 := by
  rw [coe_tautologicalSuslinSL, Matrix.suslinMatrix_zero_zero]

@[simp, grind =]
theorem inv_tautologicalSuslinSL (R : Type u) [CommRing R] (k : ℕ) :
    (tautologicalSuslinSL R k)⁻¹ =
      (Matrix.suslinSL (oddQuadricY R (k + 2)) (oddQuadricX R (k + 2))
        (dotProduct_comm (oddQuadricX R (k + 2)) (oddQuadricY R (k + 2)) ▸
          oddQuadricX_dotProduct_oddQuadricY R (k + 2))).transpose := by
  rw [tautologicalSuslinSL_def, Matrix.inv_suslinSL]

end SuslinPower

/-! ### 3. Quaternionic Hopf Morphism and Free $\mathrm{SL}_2$-Fiber Action -/

section QuaternionicHopf

/-- Characteristic-free bijection between dual $4$-vector pairs `a ⬝ᵥ b = 1` on $Q_7$ and pairs of
$2 \times 2$ matrices `(M₁, M₂)` satisfying $\det M_1 - \det M_2 = 1$. -/
def oddQuadricFourPointEquivMatrix (A : Type u) [CommRing A] :
    {p : (Fin 4 → A) × (Fin 4 → A) // p.1 ⬝ᵥ p.2 = 1} ≃
      {p : Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A // p.1.det - p.2.det = 1} where
  toFun p :=
    ⟨(Matrix.of ![![p.1.1 0, p.1.1 1], ![-p.1.2 1, p.1.2 0]],
      Matrix.of ![![p.1.1 2, p.1.1 3], ![p.1.2 3, -p.1.2 2]]), by
      have hp := p.2
      simp only [dotProduct, Fin.sum_univ_four, Fin.isValue] at hp
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      linear_combination hp⟩
  invFun q :=
    ⟨(![q.1.1 0 0, q.1.1 0 1, q.1.2 0 0, q.1.2 0 1],
      ![q.1.1 1 1, -q.1.1 1 0, -q.1.2 1 1, q.1.2 1 0]), by
      have hq := q.2
      rw [Matrix.det_fin_two, Matrix.det_fin_two] at hq
      simp only [dotProduct, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      dsimp only [Matrix.cons_val, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two]
      linear_combination hq⟩
  left_inv p := by
    ext i
    · fin_cases i <;> rfl
    · fin_cases i <;> simp
  right_inv q := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)

/-- Functor-of-points equivalence identifying $A$-points of `oddSplitQuadric R 4` ($Q_7$) over
`Spec R` with pairs `(M₁, M₂)` of $2 \times 2$ matrices satisfying $\det M_1 - \det M_2 = 1$. -/
def oddSplitQuadricFourMatrixHomEquiv (R : Type u) [CommRing R] (A : CommAlgCat.{u} R) :
    ((algSpec (.of R)).obj (Opposite.op A) ⟶ oddSplitQuadric R 4) ≃
      {p : Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A // p.1.det - p.2.det = 1} :=
  (oddSplitQuadricHomEquiv R 4 A).trans (oddQuadricFourPointEquivMatrix A)

/-- Characteristic-free bijection between triples `(u, v, c)` on $Q_4$ with $u \cdot v = c(1 - c)$
and pairs `(N, w) : Matrix (Fin 2) (Fin 2) A × A` satisfying $\det N = w(1 + w)$. -/
def evenQuadricTwoPointEquivMatrix (A : Type u) [CommRing A] :
    {p : (Fin 2 → A) × (Fin 2 → A) × A // p.1 ⬝ᵥ p.2.1 = p.2.2 * (1 - p.2.2)} ≃
      {q : Matrix (Fin 2) (Fin 2) A × A // q.1.det = q.2 * (1 + q.2)} where
  toFun p :=
    ⟨(Matrix.of ![![p.1.1 0, p.1.1 1], ![p.1.2.1 1, -p.1.2.1 0]], -p.1.2.2), by
      have hp := p.2
      simp only [dotProduct, Fin.sum_univ_two, Fin.isValue] at hp
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      linear_combination -hp⟩
  invFun q :=
    ⟨(![q.1.1 0 0, q.1.1 0 1], ![-q.1.1 1 1, q.1.1 1 0], -q.1.2), by
      have hq := q.2
      rw [Matrix.det_fin_two] at hq
      simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination -hq⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_)
    · fin_cases i <;> rfl
    · fin_cases i <;> simp
    · simp
  right_inv q := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp

/-- Functor-of-points equivalence identifying $A$-points of `evenSplitQuadric R 2` ($Q_4$) over
`Spec R` with pairs `(N, w) : Matrix (Fin 2) (Fin 2) A × A` satisfying $\det N = w(1 + w)$. -/
def evenSplitQuadricTwoMatrixHomEquiv (R : Type u) [CommRing R] (A : CommAlgCat.{u} R) :
    ((algSpec (.of R)).obj (Opposite.op A) ⟶ evenSplitQuadric R 2) ≃
      {q : Matrix (Fin 2) (Fin 2) A × A // q.1.det = q.2 * (1 + q.2)} :=
  (evenSplitQuadricHomEquiv R 2 A).trans (evenQuadricTwoPointEquivMatrix A)

/-- The algebraic quaternionic Hopf map $(M_1, M_2) \mapsto (M_1 M_2, \det M_2)$ sending matrix
points of $Q_7$ to matrix points of $Q_4$. -/
def quaternionicHopfMap {A : Type u} [CommRing A]
    (p : {p : Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A // p.1.det - p.2.det = 1}) :
    {q : Matrix (Fin 2) (Fin 2) A × A // q.1.det = q.2 * (1 + q.2)} :=
  ⟨(p.1.1 * p.1.2, p.1.2.det), by rw [Matrix.det_mul]; linear_combination p.2 * p.1.2.det⟩

/-- Definitional formula for `PaperLib.AlgebraicGeometry.SplitQuadric.quaternionicHopfMap`. -/
lemma quaternionicHopfMap_def {A : Type u} [CommRing A]
    (p : {p : Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A // p.1.det - p.2.det = 1}) :
    (quaternionicHopfMap p).1 = (p.1.1 * p.1.2, p.1.2.det) := (rfl)

@[simp, grind =]
theorem fst_quaternionicHopfMap {A : Type u} [CommRing A]
    (p : {p : Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A // p.1.det - p.2.det = 1}) :
    (quaternionicHopfMap p).1.1 = p.1.1 * p.1.2 := (rfl)

@[simp, grind =]
theorem snd_quaternionicHopfMap {A : Type u} [CommRing A]
    (p : {p : Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A // p.1.det - p.2.det = 1}) :
    (quaternionicHopfMap p).1.2 = p.1.2.det := (rfl)

/-- Coordinate $R$-algebra homomorphism `EvenSplitQuadricRing R 2 →ₐ[R] OddSplitQuadricRing R 4`
representing the quaternionic motivic Hopf morphism $\nu : Q_7 \to Q_4$. -/
def quaternionicHopfAlgHom (R : Type u) [CommRing R] :
    EvenSplitQuadricRing R 2 →ₐ[R] OddSplitQuadricRing R 4 :=
  (evenQuadricAlgHomEquiv.{u, u} R 2 (OddSplitQuadricRing R 4)).symm
    ((evenQuadricTwoPointEquivMatrix (OddSplitQuadricRing R 4)).symm
      (quaternionicHopfMap
        (oddQuadricFourPointEquivMatrix (OddSplitQuadricRing R 4)
          (oddQuadricAlgHomEquiv.{u, u} R 4 (OddSplitQuadricRing R 4)
            (AlgHom.id R (OddSplitQuadricRing R 4))))))

/-- The quaternionic motivic Hopf scheme morphism $\nu : Q_7 \to Q_4$ in `Over (Spec (.of R))`. -/
def quaternionicHopfHom (R : Type u) [CommRing R] :
    oddSplitQuadric R 4 ⟶ evenSplitQuadric R 2 :=
  (algSpec (.of R)).map (CommAlgCat.ofHom (quaternionicHopfAlgHom R)).op

/-- Definitional formula for `PaperLib.AlgebraicGeometry.SplitQuadric.quaternionicHopfHom`. -/
lemma quaternionicHopfHom_def (R : Type u) [CommRing R] :
    quaternionicHopfHom R =
      (algSpec (.of R)).map (CommAlgCat.ofHom (quaternionicHopfAlgHom R)).op := (rfl)

/-- Functor-of-points compatibility for `quaternionicHopfHom`: on matrix $A$-points, composing with
`quaternionicHopfHom R` applies `quaternionicHopfMap` $(M_1, M_2) \mapsto (M_1 M_2, \det M_2)$. -/
@[simp, grind =]
theorem evenSplitQuadricTwoMatrixHomEquiv_comp_quaternionicHopfHom (R : Type u) [CommRing R]
    (A : CommAlgCat.{u} R) (s : (algSpec (.of R)).obj (Opposite.op A) ⟶ oddSplitQuadric R 4) :
    evenSplitQuadricTwoMatrixHomEquiv R A (s ≫ quaternionicHopfHom R) =
      quaternionicHopfMap (oddSplitQuadricFourMatrixHomEquiv R A s) := by
  let φ : OddSplitQuadricRing R 4 →ₐ[R] A := oddSplitQuadricAlgHomEquiv R 4 A s
  have hcomp : evenSplitQuadricAlgHomEquiv R 2 A (s ≫ quaternionicHopfHom R) =
      φ.comp (quaternionicHopfAlgHom R) :=
    algSpecOfHomEquiv_comp_map R (quaternionicHopfAlgHom R) A s
  let q_s := oddQuadricFourPointEquivMatrix A (oddQuadricAlgHomEquiv.{u, u} R 4 A φ)
  have hs4 : oddSplitQuadricFourMatrixHomEquiv R A s = q_s := rfl
  rw [hs4]
  apply Subtype.ext
  change (evenQuadricTwoPointEquivMatrix A
    (evenQuadricAlgHomEquiv.{u, u} R 2 A
      (evenSplitQuadricAlgHomEquiv R 2 A (s ≫ quaternionicHopfHom R)))).1 = _
  rw [hcomp]
  let p_univ := oddQuadricFourPointEquivMatrix (OddSplitQuadricRing R 4)
    (oddQuadricAlgHomEquiv.{u, u} R 4 (OddSplitQuadricRing R 4)
      (AlgHom.id R (OddSplitQuadricRing R 4)))
  have hM1 : p_univ.1.1.map φ.toRingHom = q_s.1.1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p_univ, q_s, oddQuadricFourPointEquivMatrix]
  have hM2 : p_univ.1.2.map φ.toRingHom = q_s.1.2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p_univ, q_s, oddQuadricFourPointEquivMatrix]
  have hmul : (p_univ.1.1 * p_univ.1.2).map φ.toRingHom = q_s.1.1 * q_s.1.2 := by
    rw [Matrix.map_mul, hM1, hM2]
  have hdet : φ p_univ.1.2.det = q_s.1.2.det := by
    rw [← hM2]; exact φ.toRingHom.map_det p_univ.1.2
  refine Prod.ext ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;>
      simpa [quaternionicHopfAlgHom, evenQuadricTwoPointEquivMatrix, p_univ] using
        congrFun (congrFun hmul _) _
  · simpa [quaternionicHopfAlgHom, evenQuadricTwoPointEquivMatrix, p_univ] using hdet

/-- Acting by $g \in \mathrm{SL}_2(A)$ via $(M_1, M_2) \mapsto (M_1 g^{-1}, g M_2)$ preserves the
defining locus $\det M_1 - \det M_2 = 1$ of $Q_7(A)$. -/
theorem det_sub_det_smul_eq_one {A : Type u} [CommRing A]
    (g : Matrix.SpecialLinearGroup (Fin 2) A) {M₁ M₂ : Matrix (Fin 2) (Fin 2) A}
    (h : M₁.det - M₂.det = 1) :
    (M₁ * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A)).det -
      ((g : Matrix (Fin 2) (Fin 2) A) * M₂).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
    Matrix.SpecialLinearGroup.det_coe, mul_one, one_mul]
  exact h

/-- Left group action of $\mathrm{SL}_2(A)$ on the determinantal matrix locus of $Q_7(A)$ defined by
$g \cdot (M_1, M_2) = (M_1 g^{-1}, g M_2)$. -/
scoped instance instMulActionSL2OddQuadricMatrix {A : Type u} [CommRing A] :
    MulAction (Matrix.SpecialLinearGroup (Fin 2) A)
      {p : Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A // p.1.det - p.2.det = 1} where
  smul g p :=
    ⟨(p.1.1 * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A),
      (g : Matrix (Fin 2) (Fin 2) A) * p.1.2), det_sub_det_smul_eq_one g p.2⟩
  one_smul p := by
    apply Subtype.ext; refine Prod.ext ?_ ?_
    · change p.1.1 * (((1 : Matrix.SpecialLinearGroup (Fin 2) A)⁻¹ :
        Matrix.SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) = p.1.1
      rw [inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
    · change ((1 : Matrix.SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) * p.1.2 = p.1.2
      rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  mul_smul g h p := by
    apply Subtype.ext; refine Prod.ext ?_ ?_
    · change p.1.1 *
        (((g * h)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
        (p.1.1 * ((h⁻¹ : Matrix.SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A)) *
          ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A)
      rw [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    · change ((g * h : Matrix.SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) * p.1.2 =
        (g : Matrix (Fin 2) (Fin 2) A) * ((h : Matrix (Fin 2) (Fin 2) A) * p.1.2)
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

@[scoped simp, scoped grind =]
theorem fst_smul_oddQuadricMatrix {A : Type u} [CommRing A]
    (g : Matrix.SpecialLinearGroup (Fin 2) A)
    (p : {p : Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A // p.1.det - p.2.det = 1}) :
    (g • p).1.1 =
      p.1.1 * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) := (rfl)

@[scoped simp, scoped grind =]
theorem snd_smul_oddQuadricMatrix {A : Type u} [CommRing A]
    (g : Matrix.SpecialLinearGroup (Fin 2) A)
    (p : {p : Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A // p.1.det - p.2.det = 1}) :
    (g • p).1.2 = (g : Matrix (Fin 2) (Fin 2) A) * p.1.2 := (rfl)

/-- The $\mathrm{SL}_2(A)$-action on $Q_7(A)$ leaves the quaternionic Hopf map
`(M₁, M₂) ↦ (M₁ * M₂, M₂.det)` strictly invariant. -/
@[simp, grind =]
theorem quaternionicHopfMap_smul {A : Type u} [CommRing A]
    (g : Matrix.SpecialLinearGroup (Fin 2) A)
    (p : {p : Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A // p.1.det - p.2.det = 1}) :
    quaternionicHopfMap (g • p) = quaternionicHopfMap p := by
  apply Subtype.ext
  have hinv : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) *
      (g : Matrix (Fin 2) (Fin 2) A) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  refine Prod.ext ?_ ?_
  · rw [fst_quaternionicHopfMap, fst_quaternionicHopfMap, fst_smul_oddQuadricMatrix,
      snd_smul_oddQuadricMatrix]
    calc (p.1.1 * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A)) *
          ((g : Matrix (Fin 2) (Fin 2) A) * p.1.2)
        = p.1.1 * (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) *
            (g : Matrix (Fin 2) (Fin 2) A)) * p.1.2 := by simp [Matrix.mul_assoc]
      _ = p.1.1 * p.1.2 := by rw [hinv, Matrix.mul_one]
  · rw [snd_quaternionicHopfMap, snd_quaternionicHopfMap, snd_smul_oddQuadricMatrix,
      Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, one_mul]

/-- **Unconditional freeness of the $\mathrm{SL}_2$-fiber action**: over *every* commutative ring
$A$, if $g \in \mathrm{SL}_2(A)$ fixes $p = (M_1, M_2)$ with $\det M_1 - \det M_2 = 1$, then
$g = 1$. -/
theorem eq_one_of_smul_oddQuadricMatrix_eq {A : Type u} [CommRing A]
    {g : Matrix.SpecialLinearGroup (Fin 2) A}
    {p : {p : Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A // p.1.det - p.2.det = 1}}
    (h : g • p = p) : g = 1 := by
  let G : Matrix (Fin 2) (Fin 2) A := g
  let Ginv : Matrix (Fin 2) (Fin 2) A := (g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) A)
  have hGinvG : Ginv * G = 1 := by
    dsimp only [G, Ginv]
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h1 : p.1.1 * Ginv = p.1.1 := by rw [← fst_smul_oddQuadricMatrix g p, h]
  have h2 : G * p.1.2 = p.1.2 := by rw [← snd_smul_oddQuadricMatrix g p, h]
  have hM1G : p.1.1 * G = p.1.1 := by
    calc p.1.1 * G = (p.1.1 * Ginv) * G := by rw [h1]
      _ = p.1.1 * (Ginv * G) := Matrix.mul_assoc _ _ _
      _ = p.1.1 := by rw [hGinvG, Matrix.mul_one]
  have hadj1 : p.1.1.det • G = p.1.1.det • (1 : Matrix (Fin 2) (Fin 2) A) := by
    calc p.1.1.det • G = (Matrix.adjugate p.1.1 * p.1.1) * G := by
          rw [Matrix.adjugate_mul, smul_mul_assoc, Matrix.one_mul]
      _ = Matrix.adjugate p.1.1 * (p.1.1 * G) := Matrix.mul_assoc _ _ _
      _ = Matrix.adjugate p.1.1 * p.1.1 := by rw [hM1G]
      _ = p.1.1.det • (1 : Matrix (Fin 2) (Fin 2) A) := Matrix.adjugate_mul p.1.1
  have hadj2 : p.1.2.det • G = p.1.2.det • (1 : Matrix (Fin 2) (Fin 2) A) := by
    calc p.1.2.det • G = G * (p.1.2 * Matrix.adjugate p.1.2) := by
          rw [Matrix.mul_adjugate, mul_smul_comm, Matrix.mul_one]
      _ = (G * p.1.2) * Matrix.adjugate p.1.2 := (Matrix.mul_assoc _ _ _).symm
      _ = p.1.2 * Matrix.adjugate p.1.2 := by rw [h2]
      _ = p.1.2.det • (1 : Matrix (Fin 2) (Fin 2) A) := Matrix.mul_adjugate p.1.2
  have hG : G = 1 := by
    calc G = (1 : A) • G := (one_smul A G).symm
      _ = (p.1.1.det - p.1.2.det) • G := by rw [p.2]
      _ = p.1.1.det • G - p.1.2.det • G := sub_smul _ _ _
      _ = p.1.1.det • (1 : Matrix (Fin 2) (Fin 2) A) - p.1.2.det • 1 := by rw [hadj1, hadj2]
      _ = (p.1.1.det - p.1.2.det) • (1 : Matrix (Fin 2) (Fin 2) A) := (sub_smul _ _ _).symm
      _ = 1 := by rw [p.2, one_smul]
  exact Subtype.ext hG

/-- Orbit maps of the $\mathrm{SL}_2(A)$-action on $Q_7(A)$ are injective over every commutative
ring $A$. -/
theorem smul_oddQuadricMatrix_injective {A : Type u} [CommRing A]
    (p : {p : Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A // p.1.det - p.2.det = 1}) :
    Function.Injective (fun g : Matrix.SpecialLinearGroup (Fin 2) A ↦ g • p) := by
  intro g₁ g₂ (h : g₁ • p = g₂ • p)
  have h1 : p.1.1 * ((g₁⁻¹ : Matrix.SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
      p.1.1 * ((g₂⁻¹ : Matrix.SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) := by
    rw [← fst_smul_oddQuadricMatrix g₁ p, ← fst_smul_oddQuadricMatrix g₂ p, h]
  have h2 : (g₁ : Matrix (Fin 2) (Fin 2) A) * p.1.2 =
      (g₂ : Matrix (Fin 2) (Fin 2) A) * p.1.2 := by
    rw [← snd_smul_oddQuadricMatrix g₁ p, ← snd_smul_oddQuadricMatrix g₂ p, h]
  have hfix : (g₂⁻¹ * g₁) • p = p := by
    apply Subtype.ext; refine Prod.ext ?_ ?_
    · rw [fst_smul_oddQuadricMatrix, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, inv_inv,
        ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
        inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
    · rw [snd_smul_oddQuadricMatrix, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, h2,
        ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  have h12 : g₂⁻¹ * g₁ = 1 := eq_one_of_smul_oddQuadricMatrix_eq hfix
  calc g₁ = 1 * g₁ := (one_mul g₁).symm
    _ = (g₂ * g₂⁻¹) * g₁ := by rw [mul_inv_cancel]
    _ = g₂ * (g₂⁻¹ * g₁) := mul_assoc _ _ _
    _ = g₂ * 1 := by rw [h12]
    _ = g₂ := mul_one g₂

end QuaternionicHopf

/-! ### 5a. `[Nontrivial]` Witnesses for Split Quadrics and the Quaternionic Hopf Fiber Action -/

section QuadricWitnesses

/-- Concrete witness of distinct $\mathbb{Z}$-points on `oddSplitQuadric ℤ 2` ($Q_{3, \mathbb{Z}}$),
corresponding to `((1, 0), (1, 0))` and `((2, 3), (-1, 1))`. -/
theorem exists_ne_int_points_oddSplitQuadric_two :
    ∃ s₁ s₂ : (algSpec (.of ℤ)).obj (Opposite.op (CommAlgCat.of ℤ ℤ)) ⟶ oddSplitQuadric ℤ 2,
      s₁ ≠ s₂ := by
  let p₁ : {p : (Fin 2 → ℤ) × (Fin 2 → ℤ) // p.1 ⬝ᵥ p.2 = 1} :=
    ⟨(![1, 0], ![1, 0]), by simp [dotProduct, Fin.sum_univ_two]⟩
  let p₂ : {p : (Fin 2 → ℤ) × (Fin 2 → ℤ) // p.1 ⬝ᵥ p.2 = 1} :=
    ⟨(![2, 3], ![-1, 1]), by simp [dotProduct, Fin.sum_univ_two]⟩
  refine ⟨(oddSplitQuadricHomEquiv ℤ 2 (CommAlgCat.of ℤ ℤ)).symm p₁,
    (oddSplitQuadricHomEquiv ℤ 2 (CommAlgCat.of ℤ ℤ)).symm p₂, fun h ↦ ?_⟩
  have hp := (oddSplitQuadricHomEquiv ℤ 2 (CommAlgCat.of ℤ ℤ)).symm.injective h
  have h0 : p₁.1.1 0 = p₂.1.1 0 := congrFun (congrArg (fun q ↦ q.1.1) hp) 0
  norm_num [p₁, p₂] at h0

/-- Concrete witness of a nontrivial $\mathrm{SL}_2(\mathbb{Z})$-orbit inside a single fiber of
`quaternionicHopfMap` over $\mathbb{Z}$. -/
theorem exists_nontrivial_sl2_orbit_quaternionicHopfMap_int :
    ∃ (p : {p : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ // p.1.det - p.2.det = 1})
      (g : Matrix.SpecialLinearGroup (Fin 2) ℤ),
      g ≠ 1 ∧ g • p ≠ p ∧ quaternionicHopfMap (g • p) = quaternionicHopfMap p := by
  let p₀ : {p : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ // p.1.det - p.2.det = 1} :=
    ⟨(1, 0), by rw [Matrix.det_one, Matrix.det_zero, sub_zero]⟩
  let g₀ : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨Matrix.of ![![1, 1], ![0, 1]], by simp [Matrix.det_fin_two]⟩
  have hg₀ : g₀ ≠ 1 := fun h ↦ by
    have h01 : (g₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 =
        ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 :=
      congrFun (congrFun (congrArg Subtype.val h) 0) 1
    simp [g₀] at h01
  exact ⟨p₀, g₀, hg₀, fun hfix ↦ hg₀ (eq_one_of_smul_oddQuadricMatrix_eq hfix),
    quaternionicHopfMap_smul g₀ p₀⟩

end QuadricWitnesses

end PaperLib.AlgebraicGeometry.SplitQuadric

/-! ### 4a. Divisibility of Positive-Degree Milnor $K$-Groups Over Algebraically Closed Fields -/

section MilnorKDivisibility

open MilnorKTheory

namespace PaperLib.MilnorKTheory

/-- Over an algebraically closed field `k`, every positive-degree Milnor $K$-group
`MilnorKGroup k (m + 1)` is `n`-divisible for every nonzero natural number `n`. -/
theorem exists_nsmul_eq_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k] (m : ℕ) {n : ℕ}
    (hn : n ≠ 0) (x : MilnorKGroup k (m + 1)) :
    ∃ y : MilnorKGroup k (m + 1), n • y = x := by
  let S : AddSubgroup (MilnorKGroup k (m + 1)) :=
    { carrier := {z | ∃ y, n • y = z}
      zero_mem' := ⟨0, smul_zero n⟩
      add_mem' := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ⟨y₁ + y₂, by rw [smul_add, hy₁, hy₂]⟩
      neg_mem' := fun ⟨y, hy⟩ ↦ ⟨-y, by rw [smul_neg, hy]⟩ }
  suffices hx : x ∈ S from hx
  have htop : x ∈ AddSubgroup.closure (Set.range (symbol (R := k) (n := m + 1))) := by
    rw [span_symbol_eq_top]; trivial
  have hle : AddSubgroup.closure (Set.range (symbol (R := k) (n := m + 1))) ≤ S := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨u, rfl⟩
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (u 0 : k) (Nat.pos_of_ne_zero hn)
    have hb0 : b ≠ 0 := fun h0 ↦ (u 0).ne_zero (by rw [← hb, h0, zero_pow hn])
    let v : kˣ := Units.mk0 b hb0
    have hv : v ^ n = u 0 := Units.ext (by simp [v, hb])
    have hu : u = Function.update u 0 (v ^ n) := by
      ext i; by_cases hi : i = 0
      · subst hi; simp [hv]
      · simp [hi]
    exact ⟨symbol (Function.update u 0 v), by rw [← symbol_update_pow u 0 v n, ← hu]⟩
  exact hle htop

/-- Multiplication by any nonzero natural number `n` is surjective on `MilnorKGroup k (m + 1)` over
an algebraically closed field `k`. -/
theorem nsmul_surjective_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k] (m : ℕ) {n : ℕ}
    (hn : n ≠ 0) :
    Function.Surjective (fun y : MilnorKGroup k (m + 1) ↦ n • y) :=
  exists_nsmul_eq_of_isAlgClosed m hn

/-- Non-vacuity witness: `MilnorKGroup ℂ 1` is nontrivial (since `(-1 : ℂˣ) ≠ 1`), so
`exists_nsmul_eq_of_isAlgClosed` acts on a nontrivial group. -/
instance instNontrivialMilnorKGroupComplexOne : Nontrivial (MilnorKGroup ℂ 1) := by
  refine ⟨⟨symbol₁ (1 : ℂˣ), symbol₁ (-1 : ℂˣ), fun h ↦ ?_⟩⟩
  have h1 := congrArg (fun x ↦ Additive.toMul ((degreeOneAddEquiv ℂ).symm x)) h
  have h2 : (1 : ℂ) = -1 := by simpa using congrArg (Units.val : ℂˣ → ℂ) h1
  norm_num at h2

/-- Sharpness witness in degree `0`: `MilnorKGroup ℂ 0` is isomorphic to `ℤ` and is not
`2`-divisible, showing that `m + 1 ≥ 1` cannot be relaxed to degree `0`. -/
theorem not_forall_exists_two_nsmul_milnorKGroup_zero_complex :
    ¬ ∀ x : MilnorKGroup ℂ 0, ∃ y : MilnorKGroup ℂ 0, (2 : ℕ) • y = x := by
  intro h
  obtain ⟨y, hy⟩ := h ((degreeZeroAddEquiv ℂ).symm 1)
  have hz : degreeZeroAddEquiv ℂ ((2 : ℕ) • y) = 1 := by
    rw [hy, AddEquiv.apply_symm_apply]
  rw [map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] at hz
  omega

private lemma dvd_two_of_sq_eq_two_mul_sq {a b : ℤ} (h : a ^ 2 = 2 * b ^ 2) : 2 ∣ a := by
  rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1
  · exact Int.dvd_of_emod_eq_zero ha0
  · let k : ℤ := a / 2
    have ha_eq : a = 2 * k + 1 := by omega
    have hsq : a ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by rw [ha_eq]; ring
    omega

/-- Sharpness witness for `[IsAlgClosed k]`: over `ℚ`, `MilnorKGroup ℚ 1` is not `2`-divisible
because `2` is not a square in `ℚ`. -/
theorem not_forall_exists_two_nsmul_milnorKGroup_one_rat :
    ¬ ∀ x : MilnorKGroup ℚ 1, ∃ y : MilnorKGroup ℚ 1, (2 : ℕ) • y = x := by
  intro h
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  obtain ⟨y, hy⟩ := h (symbol₁ u2)
  let q : ℚˣ := Additive.toMul ((degreeOneAddEquiv ℚ).symm y)
  have hq : q ^ 2 = u2 := by
    have hmap := congrArg (degreeOneAddEquiv ℚ).symm hy
    rw [map_nsmul, degreeOneAddEquiv_symm_symbol₁] at hmap
    simpa [q, sq] using congrArg Additive.toMul hmap
  have hval : (q : ℚ) ^ 2 = 2 := by simpa [u2] using congrArg (Units.val : ℚˣ → ℚ) hq
  let a : ℤ := q.val.num
  let b : ℤ := q.val.den
  have hnum : a ^ 2 = 2 * b ^ 2 := by
    have hrat := Rat.num_div_den (q : ℚ)
    rw [← hrat, div_pow] at hval
    have hden : ((q.val.den : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr q.val.den_nz)
    exact_mod_cast (div_eq_iff hden).mp hval
  obtain ⟨t, ht⟩ := dvd_two_of_sq_eq_two_mul_sq hnum
  have hb2 : b ^ 2 = 2 * t ^ 2 := by
    have h4 : a ^ 2 = 4 * t ^ 2 := by rw [ht]; ring
    omega
  have hb_even : 2 ∣ b := dvd_two_of_sq_eq_two_mul_sq hb2
  have hcop : Nat.Coprime q.val.num.natAbs q.val.den := q.val.reduced
  have h2num : 2 ∣ q.val.num.natAbs := Int.natCast_dvd.mp ⟨t, ht⟩
  have h2den : 2 ∣ q.val.den := Int.ofNat_dvd.mp hb_even
  exact absurd (Nat.dvd_gcd h2num h2den) (by rw [hcop]; decide)

end PaperLib.MilnorKTheory

end MilnorKDivisibility

/-! ### 4b & 5b. Hyperbolic Plane Class in $GW(k)$ and `GW(ℂ)` vs `GW(ℝ)` Witnesses -/

section HyperbolicGWSection

open TauCeti

namespace PaperLib.QuadraticForm

section HyperbolicGW

variable {k : Type u} [Field k] [Invertible (2 : k)]

/-- In `WittGrothendieckRing k`, the hyperbolic plane class `toWittGrothendieck (hyperbolicClass k)`
decomposes as $\langle 1 \rangle + \langle -1 \rangle$. -/
theorem toWittGrothendieck_hyperbolicClass_eq_one_add_neg_one :
    toWittGrothendieck (hyperbolicClass k) =
      1 + toWittGrothendieck (Quotient.mk (regularFormSetoid k) ⟨1, fun _ ↦ (-1 : kˣ)⟩) := by
  have h := RegularFormClass.mk_rankOne_add_neg_one_mul (1 : kˣ)
  rw [RegularFormClass.mk_rankOne_one, mul_one] at h
  rw [← h, map_add, map_one]

/-- Over a field `k` in which `2` is invertible, the hyperbolic plane isometry class equals `2` in
`RegularFormClass k` if and only if `-1` is a square in `k`. -/
theorem hyperbolicClass_eq_two_iff_isSquare_neg_one :
    hyperbolicClass k = (2 : RegularFormClass k) ↔ IsSquare (-1 : k) := by
  constructor
  · intro h
    have hd := congrArg RegularFormClass.discr h
    have h2 : (2 : RegularFormClass k) = 1 + 1 := one_add_one_eq_two.symm
    rw [h2, RegularFormClass.discr_hyperbolicClass, RegularFormClass.discr_add,
      RegularFormClass.discr_one] at hd
    exact (Units.isSquare_coe_iff (a := (-1 : kˣ))).mpr
      ((squareClass_eq_zero_iff (-1 : kˣ)).mp (hd.trans (add_zero (0 : SquareClassGroup k))))
  · intro hsq
    have hneg1 : Quotient.mk (regularFormSetoid k) ⟨1, fun _ ↦ (-1 : kˣ)⟩ = 1 := by
      refine RegularFormClass.eq_one_of_rank_eq_one_of_discr_eq_zero (RegularFormClass.rank_mk _) ?_
      rw [RegularFormClass.discr_mk, Fin.prod_univ_one, squareClass_eq_zero_iff,
        ← Units.isSquare_coe_iff]
      simpa using hsq
    have h := RegularFormClass.mk_rankOne_add_neg_one_mul (1 : kˣ)
    rw [RegularFormClass.mk_rankOne_one, mul_one, hneg1, one_add_one_eq_two] at h
    exact h.symm

/-- Over a field `k` in which `2` is invertible, the hyperbolic plane class
$h = \langle 1 \rangle + \langle -1 \rangle$ in `WittGrothendieckRing k` equals `2` if and only if
`-1` is a square in `k`. -/
theorem toWittGrothendieck_hyperbolicClass_eq_two_iff_isSquare_neg_one :
    toWittGrothendieck (hyperbolicClass k) = (2 : WittGrothendieckRing k) ↔ IsSquare (-1 : k) := by
  rw [← hyperbolicClass_eq_two_iff_isSquare_neg_one, ← map_ofNat (toWittGrothendieck (K := k)) 2]
  exact toWittGrothendieck_injective.eq_iff

/-- Over a separably closed field `k` with `2` invertible, the hyperbolic plane class in
`WittGrothendieckRing k` equals `2`. -/
theorem toWittGrothendieck_hyperbolicClass_eq_two_of_isSepClosed [IsSepClosed k] :
    toWittGrothendieck (hyperbolicClass k) = (2 : WittGrothendieckRing k) := by
  rw [← map_ofNat (toWittGrothendieck (K := k)) 2]
  congr 1
  apply RegularFormClass.rank_injective_of_isSepClosed
  have h2 : (2 : RegularFormClass k) = 1 + 1 := one_add_one_eq_two.symm
  rw [rank_hyperbolicClass, h2, RegularFormClass.rank_add, RegularFormClass.rank_one]

/-- Over an algebraically closed field `k` with `2` invertible, the hyperbolic plane class in
`WittGrothendieckRing k` equals `2`. -/
theorem toWittGrothendieck_hyperbolicClass_eq_two_of_isAlgClosed [IsAlgClosed k] :
    toWittGrothendieck (hyperbolicClass k) = (2 : WittGrothendieckRing k) :=
  toWittGrothendieck_hyperbolicClass_eq_two_of_isSepClosed

end HyperbolicGW

/-- Over any ordered field `k` with `2` invertible, the hyperbolic plane class in
`WittGrothendieckRing k` has signature `0` and therefore does not equal `2`. -/
theorem toWittGrothendieck_hyperbolicClass_ne_two_of_linearOrder {k : Type u} [Field k]
    [LinearOrder k] [IsStrictOrderedRing k] [Invertible (2 : k)] :
    toWittGrothendieck (hyperbolicClass k) ≠ (2 : WittGrothendieckRing k) := by
  intro h
  have hs := congrArg (WittGrothendieckRing.signature (K := k)) h
  rw [WittGrothendieckRing.signature_toWittGrothendieck,
    RegularFormClass.signature_hyperbolicClass, map_ofNat] at hs
  omega

/-- Concrete witness over `ℝ`: in `WittGrothendieckRing ℝ`, the hyperbolic plane class `h` does not
equal `2`. -/
theorem toWittGrothendieck_hyperbolicClass_real_ne_two :
    toWittGrothendieck (hyperbolicClass ℝ) ≠ (2 : WittGrothendieckRing ℝ) :=
  toWittGrothendieck_hyperbolicClass_ne_two_of_linearOrder

/-- Concrete witness over `ℂ`: in `WittGrothendieckRing ℂ`, the hyperbolic plane class `h` equals
`2` since $i^2 = -1$. -/
theorem toWittGrothendieck_hyperbolicClass_complex_eq_two :
    toWittGrothendieck (hyperbolicClass ℂ) = (2 : WittGrothendieckRing ℂ) :=
  toWittGrothendieck_hyperbolicClass_eq_two_iff_isSquare_neg_one.mpr
    ⟨Complex.I, by simp [Complex.I_mul_I]⟩

end PaperLib.QuadraticForm

end HyperbolicGWSection

end
