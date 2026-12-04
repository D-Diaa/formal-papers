/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.TensorProduct.WeilRestriction.Product
public import TauCeti.RingTheory.WeilRestriction.Splitting

/-!
# Coordinate-Fiber Decompositions and Geometric Splitting of Weil Restrictions

This module establishes coordinate-fiber decompositions of Weil restrictions along split finite
algebras `e : B ≃ₐ[A] (ι → A)` and coordinate-algebra geometric splitting over separably closed
fields `Ω / K`, proved unconditionally under standard Lean axioms:

- Coordinate fibers `PaperLib.WeilRestriction.SplitFiber e C i := C ⧸ splitFiberIdeal e C i`,
  finite presentation over `A`, `B`-algebra product decomposition
  `C ≃ₐ[B] ∀ i : ι, PaperLib.WeilRestriction.SplitFiber e C i`
  (`PaperLib.WeilRestriction.splitFiberPiAlgEquiv`), and functorial `A`-algebra isomorphism
  `WeilRestriction A B C ≃ₐ[A] ⨂[A] i : ι, PaperLib.WeilRestriction.SplitFiber e C i`.
- For finite étale `B / K` and separably closed `Ω / K`, coordinate-algebra geometric splitting
  `Ω ⊗[K] WeilRestriction K B (B ⊗[K] D) ≃ₐ[Ω] ⨂[Ω] (_ : B →ₐ[K] Ω), (Ω ⊗[K] D)` and
  `Ω ⊗[K] WeilRestriction K B C ≃ₐ[Ω] ⨂[Ω] (τ : B →ₐ[K] Ω), GeometricConjugateFiber K B C Ω τ`,
  identifying `PaperLib.WeilRestriction.geometricConjugateIdeal K B C Ω τ` with the extended kernel
  of `ω ⊗ₜ b ↦ ω * τ b` and upgrading `TauCeti.Algebra.WeilRestriction.splittingEquiv` from
  `Ω`-points to `Ω`-algebras.

## Main definitions

* `PaperLib.WeilRestriction.splitFiberIdeal`, `PaperLib.WeilRestriction.SplitFiber`,
  `PaperLib.WeilRestriction.splitFiberPiAlgEquiv`, `PaperLib.WeilRestriction.splitFiberMap`,
  `PaperLib.WeilRestriction.splitFiberHomEquiv`, `PaperLib.WeilRestriction.splitBaseAlgEquiv`:
  coordinate fiber ideals, coordinate fiber algebras, `B`-algebra product decomposition, and
  split-base tensor isomorphism for Weil restrictions.
* `PaperLib.WeilRestriction.geometricConjugateIdeal`,
  `PaperLib.WeilRestriction.GeometricConjugateFiber`,
  `PaperLib.WeilRestriction.geometricConjugateFiberHomEquiv`,
  `PaperLib.WeilRestriction.geometricSplittingTensorAlgEquiv`,
  `PaperLib.WeilRestriction.geometricSplittingAlgEquiv`: geometric conjugate ideals and fibers
  over `Ω`, scalar-extension splitting, and general coordinate-algebra geometric splitting over
  separably closed fields.

## Main results

* `PaperLib.WeilRestriction.splitFiberIdeal_def`,
  `PaperLib.WeilRestriction.splitFiberIdeal_eq_span`, `PaperLib.WeilRestriction.fg_splitFiberIdeal`,
  `PaperLib.WeilRestriction.splitFiberPiAlgEquiv_apply`,
  `PaperLib.WeilRestriction.splitFiberPiAlgEquiv_symm_single`,
  `PaperLib.WeilRestriction.splitFiberMap_mk`, `PaperLib.WeilRestriction.smul_splitFiber_eq`,
  `PaperLib.WeilRestriction.instFinitePresentationSplitFiber`,
  `PaperLib.WeilRestriction.finitePresentation_splitFiber`,
  `PaperLib.WeilRestriction.splitFiberHomEquiv_apply`,
  `PaperLib.WeilRestriction.splitFiberHomEquiv_symm_mk`: principal-ideal generation, finite
  presentation, scalar action, and `T`-point formulas for coordinate fibers.
* `PaperLib.WeilRestriction.splitBaseAlgEquiv_symm_def`,
  `PaperLib.WeilRestriction.productMap_homEquiv_comp_splitBaseAlgEquiv`,
  `PaperLib.WeilRestriction.splitBaseAlgEquiv_symm_singleAlgHom`,
  `PaperLib.WeilRestriction.splitBaseAlgEquiv_symm_singleAlgHom_mk`,
  `PaperLib.WeilRestriction.splitBaseAlgEquiv_naturality`: inverse, `T`-point, single-factor,
  and naturality formulas for `PaperLib.WeilRestriction.splitBaseAlgEquiv`.
* `PaperLib.WeilRestriction.productMap_tensorHomEquiv_comp_geometricSplittingTensorAlgEquiv`,
  `PaperLib.WeilRestriction.geometricSplittingTensorAlgEquiv_symm_singleAlgHom`,
  `PaperLib.WeilRestriction.geometricConjugateIdeal_def`,
  `PaperLib.WeilRestriction.geometricConjugateIdeal_eq_map_ker`,
  `PaperLib.WeilRestriction.geometricConjugateFiberHomEquiv_apply`,
  `PaperLib.WeilRestriction.geometricConjugateFiberHomEquiv_symm_mk_tmul`,
  `PaperLib.WeilRestriction.productMap_homEquiv_comp_geometricSplittingAlgEquiv`,
  `PaperLib.WeilRestriction.splittingEquiv_comp_geometricSplittingAlgEquiv`,
  `PaperLib.WeilRestriction.geometricSplittingAlgEquiv_symm_singleAlgHom_mk`,
  `PaperLib.WeilRestriction.geometricSplittingAlgEquiv_symm_singleAlgHom`: `T`-point, inverse
  single-factor, kernel-extension, and `Ω`-point recovery identities for geometric splitting.
* `PaperLib.WeilRestriction.nontrivial_splitFiber_fin_two_polynomial_int`,
  `PaperLib.WeilRestriction.splitFiberIdeal_fin_two_polynomial_int_ne_bot`,
  `PaperLib.WeilRestriction.splitFiberIdeal_fin_two_polynomial_int_ne_top`,
  `PaperLib.WeilRestriction.splitFiberIdeal_fin_two_polynomial_int_zero_ne_one`,
  `PaperLib.WeilRestriction.nontrivial_geometricConjugateFiber_fin_two_polynomial_rat`,
  `PaperLib.WeilRestriction.geometricConjugateIdeal_fin_two_polynomial_rat_zero_ne_one`:
  `[Nontrivial]` and ideal distinctness/properness witnesses over `ℤ` and `ℚ` /
  `AlgebraicClosure ℚ`.

## References

* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique. IV: Étude locale des schémas
  et des morphismes de schémas (Première partie)*][ega-iv-1] (1964), Publications Mathématiques de
  l'IHÉS 20, 101--355, §1 & §17, doi:10.1007/BF02684747, Zbl 0136.15901.
* F. DeMeyer and E. Ingraham, *Separable Algebras over Commutative Rings* (1971), Lecture Notes in
  Mathematics 181, Springer-Verlag, Berlin-New York, Ch. I & Ch. III, doi:10.1007/BFb0061226.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  §§1, 7, 25, doi:10.1017/CBO9781139171762, ISBN 9781139171762.
* [N. Bourbaki, *Commutative algebra. Chapters 1--7*][bourbaki1989b] (1989), Springer-Verlag,
  Berlin, Ch. II, §4 & Ch. V, ISBN 3-540-19371-5.
* [D. Eisenbud, *Commutative Algebra*][Eisenbud1995] (1995), Graduate Texts in Mathematics, Ch. 2
  & Ch. 4, doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer-Verlag, Berlin (1990), §7.6.
* B. Conrad, O. Gabber, and G. Prasad, *Pseudo-reductive Groups*, 2nd ed., New Mathematical
  Monographs 26, Cambridge University Press (2015), §A.5.
* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local. II*, Publ. Math. IHÉS 60 (1984),
  §1.5, pp. 30–31.
* J. S. Milne, *Algebraic Groups*, Cambridge Studies in Advanced Mathematics 170, Cambridge
  University Press (2017), Lem. 14.39, p. 238.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tag 05Y8 (Restriction of
  scalars).

## Tags

Weil restriction, étale algebra, split base, coordinate fiber, geometric splitting
-/

public section

noncomputable section

open scoped TensorProduct

namespace PaperLib.WeilRestriction

open TauCeti.Algebra
open TauCeti.Algebra.WeilRestriction

section SplitBase

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {ι : Type*} (e : B ≃ₐ[A] (ι → A))

section SplitFiber

section FiberIdeal

variable (C : Type*) [CommRing C] [Algebra B C]

/-- The `i`-th coordinate fiber ideal in `C` attached to `e : B ≃ₐ[A] (ι → A)`, generated by the
image under `algebraMap B C` of `ker (splitEvalAlgHom e i)`. -/
@[expose]
def splitFiberIdeal (i : ι) : Ideal C :=
  (RingHom.ker (splitEvalAlgHom e i).toRingHom).map (algebraMap B C)

/-- Defining formula for `PaperLib.WeilRestriction.splitFiberIdeal`. -/
theorem splitFiberIdeal_def (i : ι) :
    splitFiberIdeal e C i = (RingHom.ker (splitEvalAlgHom e i).toRingHom).map (algebraMap B C) :=
  rfl

private theorem ker_splitEvalAlgHom_eq_span [DecidableEq ι] (i : ι) :
    RingHom.ker (splitEvalAlgHom e i).toRingHom = Ideal.span {1 - e.symm (Pi.single i 1)} := by
  refine le_antisymm (fun b hb ↦ ?_) (Ideal.span_le.2 ?_)
  · have hbi : e b i = 0 := by simpa using RingHom.mem_ker.1 hb
    refine Ideal.mem_span_singleton.2 ⟨b, e.injective <| funext fun j ↦ ?_⟩
    simp only [map_mul, map_sub, map_one, AlgEquiv.apply_symm_apply, Pi.mul_apply, Pi.sub_apply,
      Pi.one_apply]
    by_cases hji : j = i
    · subst hji; simp [hbi]
    · simp [Pi.single_eq_of_ne hji]
  · rintro _ ⟨rfl⟩; rw [SetLike.mem_coe, RingHom.mem_ker]; simp

/-- Explicit principal-ideal characterization of `PaperLib.WeilRestriction.splitFiberIdeal`:
`splitFiberIdeal e C i` is generated by `1 - algebraMap B C (e.symm (Pi.single i 1))`. -/
theorem splitFiberIdeal_eq_span [DecidableEq ι] (i : ι) :
    splitFiberIdeal e C i = Ideal.span {1 - algebraMap B C (e.symm (Pi.single i 1))} := by
  rw [splitFiberIdeal_def, ker_splitEvalAlgHom_eq_span, Ideal.map_span, Set.image_singleton,
    map_sub, map_one]

/-- The coordinate fiber ideal `splitFiberIdeal e C i` is finitely generated. -/
theorem fg_splitFiberIdeal (i : ι) : (splitFiberIdeal e C i).FG := by
  classical
  rw [splitFiberIdeal_eq_span]; exact Submodule.fg_span_singleton _

/-- The `i`-th coordinate fiber quotient `C ⧸ splitFiberIdeal e C i` of a `B`-algebra `C` along
`e : B ≃ₐ[A] (ι → A)`. -/
abbrev SplitFiber (i : ι) : Type _ := C ⧸ splitFiberIdeal e C i

/-- Canonical `B`-algebra product decomposition `C ≃ₐ[B] ∀ i : ι, SplitFiber e C i` along a finite
splitting `e : B ≃ₐ[A] (ι → A)`. -/
@[expose]
def splitFiberPiAlgEquiv [Finite ι] : C ≃ₐ[B] ∀ i : ι, SplitFiber e C i := by
  let _ := Fintype.ofFinite ι
  classical
  let ε : ι → C := fun i ↦ algebraMap B C (e.symm (Pi.single i 1))
  have hcomp : CompleteOrthogonalIdempotents ε :=
    ((CompleteOrthogonalIdempotents.single (fun _ : ι ↦ A)).map e.symm.toRingHom).map
      (algebraMap B C)
  exact (AlgEquiv.ofBijective (AlgHom.pi fun i ↦ Ideal.Quotient.mkₐ B (Ideal.span {1 - ε i}))
    hcomp.bijective_pi).trans (AlgEquiv.piCongrRight fun i ↦
      Ideal.quotientEquivAlgOfEq B (splitFiberIdeal_eq_span e C i).symm)

/-- Evaluating `PaperLib.WeilRestriction.splitFiberPiAlgEquiv e C` at `c` and coordinate `i`
yields the quotient class of `c` modulo `splitFiberIdeal e C i`. -/
@[simp, grind =]
theorem splitFiberPiAlgEquiv_apply [Finite ι] (c : C) (i : ι) :
    splitFiberPiAlgEquiv e C c i = Ideal.Quotient.mk (splitFiberIdeal e C i) c := by
  let _ := Fintype.ofFinite ι
  classical
  dsimp only [splitFiberPiAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.piCongrRight_apply,
    AlgEquiv.ofBijective_apply, AlgHom.pi_apply]; rfl

/-- Inverse evaluation of `PaperLib.WeilRestriction.splitFiberPiAlgEquiv` on a single-coordinate
quotient class `Pi.single i (Ideal.Quotient.mk (splitFiberIdeal e C i) c)`. -/
@[simp, grind =]
theorem splitFiberPiAlgEquiv_symm_single [Finite ι] [DecidableEq ι] (i : ι) (c : C) :
    (splitFiberPiAlgEquiv e C).symm
        (Pi.single i (Ideal.Quotient.mk (splitFiberIdeal e C i) c)) =
      algebraMap B C (e.symm (Pi.single i 1)) * c := by
  apply (splitFiberPiAlgEquiv e C).injective
  rw [AlgEquiv.apply_symm_apply]; ext j; rw [splitFiberPiAlgEquiv_apply, map_mul]
  by_cases hji : j = i
  · subst hji
    have h1 : (1 : SplitFiber e C j) =
        Ideal.Quotient.mk (splitFiberIdeal e C j) (algebraMap B C (e.symm (Pi.single j 1))) := by
      rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, splitFiberIdeal_eq_span,
        Ideal.mem_span_singleton]
    rw [Pi.single_eq_same, ← h1, one_mul]
  · have h0 : Ideal.Quotient.mk (splitFiberIdeal e C j)
        (algebraMap B C (e.symm (Pi.single i 1))) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ (by rw [RingHom.mem_ker]; simp [Pi.single_eq_of_ne hji])
    rw [Pi.single_eq_of_ne hji, h0, zero_mul]

/-- Functoriality of `SplitFiber` in `C`: a `B`-algebra homomorphism `φ : C →ₐ[B] C'` descends to a
`B`-algebra homomorphism `SplitFiber e C i →ₐ[B] SplitFiber e C' i`. -/
@[expose]
def splitFiberMap {C' : Type*} [CommRing C'] [Algebra B C'] (φ : C →ₐ[B] C') (i : ι) :
    SplitFiber e C i →ₐ[B] SplitFiber e C' i :=
  Ideal.Quotient.liftₐ (splitFiberIdeal e C i)
    ((Ideal.Quotient.mkₐ B (splitFiberIdeal e C' i)).comp φ)
    (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.2 <| by
      classical
      rw [splitFiberIdeal_eq_span, Ideal.mem_span_singleton] at hx ⊢
      obtain ⟨y, rfl⟩ := hx; exact ⟨φ y, by simp [φ.commutes]⟩)

/-- Action of `PaperLib.WeilRestriction.splitFiberMap e C φ i` on a quotient class in
`SplitFiber e C i`. -/
@[simp, grind =]
theorem splitFiberMap_mk {C' : Type*} [CommRing C'] [Algebra B C']
    (φ : C →ₐ[B] C') (i : ι) (c : C) :
    splitFiberMap e C φ i (Ideal.Quotient.mk (splitFiberIdeal e C i) c) =
      Ideal.Quotient.mk (splitFiberIdeal e C' i) (φ c) := rfl

end FiberIdeal

variable (C : Type*) [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]

/-- On `SplitFiber e C i`, the `B`-module scalar action factors through `splitEvalAlgHom e i` and
the `A`-module scalar action. -/
theorem smul_splitFiber_eq (i : ι) (b : B) (x : SplitFiber e C i) :
    b • x = splitEvalAlgHom e i b • x := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmem : algebraMap B C b - algebraMap A C (splitEvalAlgHom e i b) ∈
      splitFiberIdeal e C i := by
    rw [IsScalarTower.algebraMap_apply A B C, ← map_sub]
    exact Ideal.mem_map_of_mem _ (by rw [RingHom.mem_ker]; simp)
  change Ideal.Quotient.mk (splitFiberIdeal e C i) (b • c) =
    Ideal.Quotient.mk (splitFiberIdeal e C i) (splitEvalAlgHom e i b • c)
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, Ideal.Quotient.eq.2 hmem]

/-- Each coordinate fiber `SplitFiber e C i` of a finitely presented `B`-algebra `C` along a finite
splitting `e : B ≃ₐ[A] (ι → A)` is finitely presented over `A`. -/
scoped instance instFinitePresentationSplitFiber [Finite ι] [Algebra.FinitePresentation B C]
    (i : ι) : Algebra.FinitePresentation A (SplitFiber e C i) := by
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.equiv e.symm
  have : Algebra.FinitePresentation A C := Algebra.FinitePresentation.trans A B C
  exact Algebra.FinitePresentation.quotient (fg_splitFiberIdeal e C i)

/-- Each coordinate fiber `SplitFiber e C i` of a finitely presented `B`-algebra `C` along a finite
splitting `e : B ≃ₐ[A] (ι → A)` is finitely presented over `A`. -/
theorem finitePresentation_splitFiber [Finite ι] [Algebra.FinitePresentation B C] (i : ι) :
    Algebra.FinitePresentation A (SplitFiber e C i) :=
  instFinitePresentationSplitFiber e C i

/-- Universal property of `PaperLib.WeilRestriction.SplitFiber`: `A`-algebra homomorphisms
`SplitFiber e C i →ₐ[A] T` correspond bijectively to ring homomorphisms `f : C →+* T` whose
restriction along `algebraMap B C` factors through `splitEvalAlgHom e i`. -/
def splitFiberHomEquiv (i : ι) (T : Type*) [CommRing T] [Algebra A T] :
    (SplitFiber e C i →ₐ[A] T) ≃
      { f : C →+* T //
        ∀ b : B, f (algebraMap B C b) = algebraMap A T (splitEvalAlgHom e i b) } where
  toFun g := ⟨g.toRingHom.comp (Ideal.Quotient.mk (splitFiberIdeal e C i)), fun b ↦ by
    have hq := smul_splitFiber_eq e C i b (1 : SplitFiber e C i)
    rw [Algebra.smul_def, mul_one, Algebra.smul_def, mul_one] at hq
    change g (algebraMap B (SplitFiber e C i) b) = _; rw [hq, g.commutes]⟩
  invFun f :=
    { __ := Ideal.Quotient.lift (splitFiberIdeal e C i) f.1 (fun x hx ↦ RingHom.mem_ker.1 <|
        Ideal.map_le_iff_le_comap.2 (fun b hb ↦ by
          have hb' : splitEvalAlgHom e i b = 0 := RingHom.mem_ker.1 hb
          rw [Ideal.mem_comap, RingHom.mem_ker, f.2 b, hb', map_zero]) hx)
      commutes' := fun a ↦ by
        change Ideal.Quotient.lift (splitFiberIdeal e C i) f.1 _
          (Ideal.Quotient.mk (splitFiberIdeal e C i) (algebraMap A C a)) = algebraMap A T a
        rw [Ideal.Quotient.lift_mk, IsScalarTower.algebraMap_apply A B C, f.2]; simp }
  left_inv g := AlgHom.ext fun x ↦ by obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  right_inv _ := by ext; rfl

/-- Forward evaluation of `PaperLib.WeilRestriction.splitFiberHomEquiv e C i T`: the ring
homomorphism `C →+* T` associated to `g : SplitFiber e C i →ₐ[A] T` composes `g` with the
quotient map. -/
@[simp, grind =]
theorem splitFiberHomEquiv_apply {i : ι} {T : Type*} [CommRing T] [Algebra A T]
    (g : SplitFiber e C i →ₐ[A] T) (c : C) :
    (splitFiberHomEquiv e C i T g : C →+* T) c =
      g (Ideal.Quotient.mk (splitFiberIdeal e C i) c) := by rfl

/-- Inverse evaluation of `PaperLib.WeilRestriction.splitFiberHomEquiv e C i T` on a quotient class
in `SplitFiber e C i`. -/
@[simp, grind =]
theorem splitFiberHomEquiv_symm_mk {i : ι} {T : Type*} [CommRing T] [Algebra A T]
    (f : { f : C →+* T // ∀ b : B, f (algebraMap B C b) = algebraMap A T (splitEvalAlgHom e i b) })
    (c : C) :
    (splitFiberHomEquiv e C i T).symm f (Ideal.Quotient.mk (splitFiberIdeal e C i) c) = f.1 c := by
  rfl

section GeneralSplitEquiv

variable [Finite ι]

private def splitBTensorEquiv (T : Type*) [CommRing T] [Algebra A T] : B ⊗[A] T ≃ₐ[A] (ι → T) := by
  let _ := Fintype.ofFinite ι
  classical
  exact (Algebra.TensorProduct.comm A B T).trans
    (((Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) e).trans
      (Algebra.TensorProduct.piScalarRight A T T ι)).restrictScalars A)

private theorem splitBTensorEquiv_apply {T : Type*} [CommRing T] [Algebra A T]
    (z : B ⊗[A] T) (i : ι) :
    splitBTensorEquiv e T z i =
      Algebra.TensorProduct.productMap ((Algebra.ofId A T).comp (splitEvalAlgHom e i))
        (AlgHom.id A T) z := by
  let _ := Fintype.ofFinite ι
  classical
  induction z using TensorProduct.inductionOn with
  | tmul b t => simp [splitBTensorEquiv, Algebra.smul_def, mul_comm]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

private theorem splitBTensorEquiv_lTensor_symm {T T' : Type*} [CommRing T] [Algebra A T]
    [CommRing T'] [Algebra A T'] (k : T →ₐ[A] T') (f : ι → T) :
    splitBTensorEquiv e T'
      (Algebra.TensorProduct.lTensor (S := B) B k ((splitBTensorEquiv e T).symm f)) =
      fun i ↦ k (f i) := by
  obtain ⟨z, rfl⟩ := (splitBTensorEquiv e T).surjective f
  rw [AlgEquiv.symm_apply_apply]; ext i; rw [splitBTensorEquiv_apply, splitBTensorEquiv_apply]
  induction z using TensorProduct.inductionOn with
  | tmul b t => simp [k.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]

private def splitPointEquiv (T : Type*) [CommRing T] [Algebra A T] :
    (C →ₐ[B] B ⊗[A] T) ≃
      (∀ i : ι, { f : C →+* T //
        ∀ b : B, f (algebraMap B C b) = algebraMap A T (splitEvalAlgHom e i b) }) where
  toFun p i :=
    ⟨(Pi.evalRingHom (fun _ : ι ↦ T) i).comp
      ((splitBTensorEquiv e T).toRingEquiv.toRingHom.comp p.toRingHom), fun b ↦ by
        change splitBTensorEquiv e T (p (algebraMap B C b)) i =
          algebraMap A T (splitEvalAlgHom e i b)
        rw [p.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, splitBTensorEquiv_apply]; simp⟩
  invFun f :=
    { toRingHom := (splitBTensorEquiv e T).symm.toRingEquiv.toRingHom.comp
        (RingHom.pi fun i ↦ (f i).1)
      commutes' := fun b ↦ (splitBTensorEquiv e T).symm_apply_eq.2 <| funext fun i ↦ by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          splitBTensorEquiv_apply]; simpa using (f i).2 b }
  left_inv p := AlgHom.ext fun c ↦ (splitBTensorEquiv e T).symm_apply_eq.2 <| funext fun _ ↦ rfl
  right_inv f := funext fun i ↦ Subtype.ext <| RingHom.ext fun c ↦ by
    change splitBTensorEquiv e T ((splitBTensorEquiv e T).symm (fun j ↦ (f j).1 c)) i = (f i).1 c
    rw [AlgEquiv.apply_symm_apply]

private def splitFiberTargetEquiv (T : Type*) [CommRing T] [Algebra A T] :
    ((⨂[A] i : ι, SplitFiber e C i) →ₐ[A] T) ≃ (C →ₐ[B] B ⊗[A] T) :=
  (PiTensorProduct.algHomEquivPi (fun i ↦ SplitFiber e C i) T).trans <|
    (Equiv.piCongrRight fun i ↦ splitFiberHomEquiv e C i T).trans (splitPointEquiv e C T).symm

private theorem splitFiberTargetEquiv_comp {T T' : Type*} [CommRing T] [Algebra A T]
    [CommRing T'] [Algebra A T']
    (g : (⨂[A] i : ι, SplitFiber e C i) →ₐ[A] T) (k : T →ₐ[A] T') :
    splitFiberTargetEquiv e C T' (k.comp g) =
      (Algebra.TensorProduct.lTensor (S := B) B k).comp (splitFiberTargetEquiv e C T g) := by
  ext c; apply (splitBTensorEquiv e T').injective
  have hL : splitBTensorEquiv e T' (splitFiberTargetEquiv e C T' (k.comp g) c) =
      fun i ↦ (splitFiberHomEquiv e C i T'
        (PiTensorProduct.algHomEquivPi (fun j ↦ SplitFiber e C j) T' (k.comp g) i)).1 c :=
    AlgEquiv.apply_symm_apply (splitBTensorEquiv e T') _
  have hR : splitBTensorEquiv e T'
      (Algebra.TensorProduct.lTensor (S := B) B k (splitFiberTargetEquiv e C T g c)) =
      fun i ↦ k ((splitFiberHomEquiv e C i T
        (PiTensorProduct.algHomEquivPi (fun j ↦ SplitFiber e C j) T g i)).1 c) :=
    splitBTensorEquiv_lTensor_symm e k _
  rw [AlgHom.comp_apply, hL, hR, PiTensorProduct.algHomEquivPi_comp]; ext i; simp

variable [Module.Finite A B] [Module.Projective A B]

/-- **Weil restriction of a general `B`-algebra along a split finite algebra.** Given a splitting
`e : B ≃ₐ[A] (ι → A)` of a finite projective `A`-algebra `B` and any commutative `B`-algebra `C`
over `A`, `WeilRestriction A B C` is canonically isomorphic as an `A`-algebra to
`⨂[A] i : ι, SplitFiber e C i`. -/
def splitBaseAlgEquiv : WeilRestriction A B C ≃ₐ[A] ⨂[A] i : ι, SplitFiber e C i :=
  let f := (homEquiv A B C _).symm (splitFiberTargetEquiv e C _ (AlgHom.id A _))
  let g := (splitFiberTargetEquiv e C _).symm (homEquiv A B C _ (AlgHom.id A _))
  AlgEquiv.ofAlgHom f g
    ((splitFiberTargetEquiv e C _).injective <| by
      rw [splitFiberTargetEquiv_comp]; simp only [g, Equiv.apply_symm_apply]
      rw [← homEquiv_comp]; simp [f])
    ((homEquiv A B C _).injective <| by
      rw [homEquiv_comp]; simp only [f, Equiv.apply_symm_apply]
      rw [← splitFiberTargetEquiv_comp]; simp [g])

/-- Explicit inverse characterization of `PaperLib.WeilRestriction.splitBaseAlgEquiv` via
`PaperLib.PiTensorProduct.algHomEquivPi` and `PaperLib.WeilRestriction.splitFiberHomEquiv`. -/
theorem splitBaseAlgEquiv_symm_def :
    (splitBaseAlgEquiv e C).symm.toAlgHom =
      (PiTensorProduct.algHomEquivPi (fun i ↦ SplitFiber e C i) (WeilRestriction A B C)).symm
        (fun i ↦ (splitFiberHomEquiv e C i (WeilRestriction A B C)).symm
          ⟨(Algebra.TensorProduct.productMap
              ((Algebra.ofId A (WeilRestriction A B C)).comp (splitEvalAlgHom e i))
              (AlgHom.id A (WeilRestriction A B C))).toRingHom.comp
              (universalPoint A B C).toRingHom,
            fun b ↦ by
              change Algebra.TensorProduct.productMap _ _
                (universalPoint A B C (algebraMap B C b)) = _
              rw [(universalPoint A B C).commutes]; simp⟩) := by
  classical
  apply (PiTensorProduct.algHomEquivPi (fun i ↦ SplitFiber e C i) _).injective
  rw [Equiv.apply_symm_apply]; ext i x; obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [splitBaseAlgEquiv, AlgEquiv.ofAlgHom_symm, AlgEquiv.toAlgHom_ofAlgHom,
    splitFiberTargetEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Equiv.piCongrRight_symm_apply, Pi.map_apply, splitFiberHomEquiv_symm_mk]
  change splitBTensorEquiv e (WeilRestriction A B C)
    (homEquiv A B C (WeilRestriction A B C) (AlgHom.id A _) c) i = _
  have hid : Algebra.TensorProduct.lTensor (S := B) B
      (AlgHom.id A (WeilRestriction A B C)) = AlgHom.id B _ := by ext; simp
  rw [homEquiv_apply, hid, AlgHom.id_comp, splitBTensorEquiv_apply]; rfl

/-- Pointwise evaluation characterization of `PaperLib.WeilRestriction.splitBaseAlgEquiv` on
`T`-points. -/
theorem productMap_homEquiv_comp_splitBaseAlgEquiv {T : Type*} [CommRing T] [Algebra A T]
    (g : (⨂[A] i : ι, SplitFiber e C i) →ₐ[A] T) (i : ι) (c : C) :
    Algebra.TensorProduct.productMap ((Algebra.ofId A T).comp (splitEvalAlgHom e i))
        (AlgHom.id A T) (homEquiv A B C T (g.comp (splitBaseAlgEquiv e C).toAlgHom) c) =
      PiTensorProduct.algHomEquivPi (fun j ↦ SplitFiber e C j) T g i
        (Ideal.Quotient.mk (splitFiberIdeal e C i) c) := by
  have h := splitFiberTargetEquiv_comp e C (AlgHom.id A _) g; rw [AlgHom.comp_id] at h
  have h2 : homEquiv A B C T (g.comp (splitBaseAlgEquiv e C).toAlgHom) =
      splitFiberTargetEquiv e C T g := by
    rw [homEquiv_comp]
    change (Algebra.TensorProduct.lTensor B g).comp (homEquiv A B C _ ((homEquiv A B C _).symm
      (splitFiberTargetEquiv e C _ (AlgHom.id A _)))) = _
    rw [Equiv.apply_symm_apply, ← h]
  rw [h2, ← splitBTensorEquiv_apply]
  change splitBTensorEquiv e T ((splitBTensorEquiv e T).symm _) i = _
  rw [AlgEquiv.apply_symm_apply]; simp

/-- Inverse evaluation of `PaperLib.WeilRestriction.splitBaseAlgEquiv` on the `i`-th factor
inclusion `PiTensorProduct.singleAlgHom i` applied to
`Ideal.Quotient.mk (splitFiberIdeal e C i) c`. -/
@[simp↓, grind =]
theorem splitBaseAlgEquiv_symm_singleAlgHom [DecidableEq ι] (i : ι) (c : C) :
    (splitBaseAlgEquiv e C).symm
        (PiTensorProduct.singleAlgHom i (Ideal.Quotient.mk (splitFiberIdeal e C i) c)) =
      Algebra.TensorProduct.productMap
        ((Algebra.ofId A (WeilRestriction A B C)).comp (splitEvalAlgHom e i))
        (AlgHom.id A (WeilRestriction A B C)) (universalPoint A B C c) := by
  change (splitBaseAlgEquiv e C).symm.toAlgHom
    (PiTensorProduct.singleAlgHom i (Ideal.Quotient.mk (splitFiberIdeal e C i) c)) = _
  rw [splitBaseAlgEquiv_symm_def, PiTensorProduct.algHomEquivPi_symm_singleAlgHom,
    splitFiberHomEquiv_symm_mk]; rfl

/-- Inverse evaluation of `PaperLib.WeilRestriction.splitBaseAlgEquiv` on the `A`-algebra quotient
factor inclusion `PiTensorProduct.singleAlgHom i` applied to `Ideal.Quotient.mkₐ A`. -/
@[simp↓, grind =]
theorem splitBaseAlgEquiv_symm_singleAlgHom_mk [DecidableEq ι] (i : ι) (c : C) :
    (splitBaseAlgEquiv e C).symm
        (PiTensorProduct.singleAlgHom i (Ideal.Quotient.mkₐ A (splitFiberIdeal e C i) c)) =
      Algebra.TensorProduct.productMap
        ((Algebra.ofId A (WeilRestriction A B C)).comp (splitEvalAlgHom e i))
        (AlgHom.id A (WeilRestriction A B C)) (universalPoint A B C c) :=
  splitBaseAlgEquiv_symm_singleAlgHom e C i c

/-- Naturality of `PaperLib.WeilRestriction.splitBaseAlgEquiv` in `C` with respect to a `B`-algebra
homomorphism `φ : C →ₐ[B] C'`. -/
theorem splitBaseAlgEquiv_naturality {C' : Type*} [CommRing C'] [Algebra A C'] [Algebra B C']
    [IsScalarTower A B C'] (φ : C →ₐ[B] C') :
    (splitBaseAlgEquiv e C').toAlgHom.comp (map A B φ) =
      (PiTensorProduct.mapAlgHom fun i ↦ (splitFiberMap e C φ i).restrictScalars A).comp
        (splitBaseAlgEquiv e C).toAlgHom := by
  classical
  apply (homEquiv A B C _).injective; rw [homEquiv_comp_map]; ext c
  apply (splitBTensorEquiv e _).injective; ext i
  rw [AlgHom.comp_apply, splitBTensorEquiv_apply, splitBTensorEquiv_apply]
  have h1 := productMap_homEquiv_comp_splitBaseAlgEquiv e C' (AlgHom.id A _) i (φ c)
  have h2 := productMap_homEquiv_comp_splitBaseAlgEquiv e C
    (PiTensorProduct.mapAlgHom fun j ↦ (splitFiberMap e C φ j).restrictScalars A) i c
  simp only [AlgHom.id_comp, PiTensorProduct.algHomEquivPi_apply, AlgHom.comp_apply,
    PiTensorProduct.mapAlgHom_singleAlgHom, AlgHom.coe_restrictScalars', splitFiberMap_mk] at h1 h2
  exact h1.trans h2.symm

end GeneralSplitEquiv

end SplitFiber

end SplitBase

section GeometricSplitting

variable (K B : Type*) [Field K] [CommRing B] [Algebra K B]

section EtaleTensorHelpers

variable (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [Algebra.Etale K B]

private def bTensorEquivPi (T : Type*) [CommRing T] [Algebra Ω T] [Algebra K T]
    [IsScalarTower K Ω T] : B ⊗[K] T ≃ₐ[K] ((B →ₐ[K] Ω) → T) := by
  have : Module.Finite K B := Algebra.FormallyUnramified.finite_of_free K B
  have := Finite.algHom K B Ω
  classical
  let := Fintype.ofFinite (B →ₐ[K] Ω)
  exact (Algebra.TensorProduct.comm K B T).trans <|
    ((Algebra.TensorProduct.cancelBaseChange K Ω Ω T B).symm.restrictScalars K).trans <|
      (((Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[Ω] T)
        (Algebra.Etale.tensorProductEquivPi K Ω B)).trans
          (Algebra.TensorProduct.piScalarRight Ω Ω T (B →ₐ[K] Ω))).restrictScalars K)

private theorem bTensorEquivPi_tmul {T : Type*} [CommRing T] [Algebra Ω T] [Algebra K T]
    [IsScalarTower K Ω T] (b : B) (t : T) (τ : B →ₐ[K] Ω) :
    bTensorEquivPi K B Ω T (b ⊗ₜ[K] t) τ = algebraMap Ω T (τ b) * t := by
  have : Module.Finite K B := Algebra.FormallyUnramified.finite_of_free K B
  have := Finite.algHom K B Ω
  classical
  let := Fintype.ofFinite (B →ₐ[K] Ω)
  simp [bTensorEquivPi, Algebra.smul_def, mul_comm]

private theorem bTensorEquivPi_apply {T : Type*} [CommRing T] [Algebra Ω T] [Algebra K T]
    [IsScalarTower K Ω T] (z : B ⊗[K] T) (τ : B →ₐ[K] Ω) :
    bTensorEquivPi K B Ω T z τ =
      Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom K Ω T).comp τ)
        (AlgHom.id K T) z := by
  induction z using TensorProduct.inductionOn with
  | tmul b t => simpa using bTensorEquivPi_tmul K B Ω b t τ
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

private theorem bTensorEquivPi_lTensor_symm {T T' : Type*} [CommRing T] [Algebra Ω T] [Algebra K T]
    [IsScalarTower K Ω T] [CommRing T'] [Algebra Ω T'] [Algebra K T'] [IsScalarTower K Ω T']
    (k : T →ₐ[Ω] T') (f : (B →ₐ[K] Ω) → T) :
    bTensorEquivPi K B Ω T'
      (Algebra.TensorProduct.lTensor (S := B) B (k.restrictScalars K)
        ((bTensorEquivPi K B Ω T).symm f)) =
      fun τ ↦ k (f τ) := by
  obtain ⟨z, rfl⟩ := (bTensorEquivPi K B Ω T).surjective f
  rw [AlgEquiv.symm_apply_apply]; ext τ; rw [bTensorEquivPi_apply, bTensorEquivPi_apply]
  induction z using TensorProduct.inductionOn with
  | tmul b t => simp [k.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]

private def tTensorEquivPi (T : Type*) [CommRing T] [Algebra Ω T] [Algebra K T]
    [IsScalarTower K Ω T] : T ⊗[K] B ≃ₐ[K] ((B →ₐ[K] Ω) → T) :=
  (Algebra.TensorProduct.comm K T B).trans (bTensorEquivPi K B Ω T)

private theorem tTensorEquivPi_apply {T : Type*} [CommRing T] [Algebra Ω T] [Algebra K T]
    [IsScalarTower K Ω T] (z : T ⊗[K] B) (τ : B →ₐ[K] Ω) :
    tTensorEquivPi K B Ω T z τ =
      Algebra.TensorProduct.productMap (AlgHom.id K T)
        ((IsScalarTower.toAlgHom K Ω T).comp τ) z := by
  rw [tTensorEquivPi, AlgEquiv.trans_apply, bTensorEquivPi_apply]
  induction z using TensorProduct.inductionOn with
  | tmul t b => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem tTensorEquivPi_map_symm {T T' : Type*} [CommRing T] [Algebra Ω T] [Algebra K T]
    [IsScalarTower K Ω T] [CommRing T'] [Algebra Ω T'] [Algebra K T'] [IsScalarTower K Ω T']
    (k : T →ₐ[Ω] T') (f : (B →ₐ[K] Ω) → T) :
    tTensorEquivPi K B Ω T'
      (Algebra.TensorProduct.map (k.restrictScalars K) (AlgHom.id K B)
        ((tTensorEquivPi K B Ω T).symm f)) =
      fun τ ↦ k (f τ) := by
  obtain ⟨z, rfl⟩ := (tTensorEquivPi K B Ω T).surjective f
  rw [AlgEquiv.symm_apply_apply]; ext τ; rw [tTensorEquivPi_apply, tTensorEquivPi_apply]
  induction z using TensorProduct.inductionOn with
  | tmul t b => simp [k.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]

end EtaleTensorHelpers

section GeometricTensor

variable (D Ω : Type*) [CommRing D] [Algebra K D]
  [Module.Finite K B] [Algebra.Etale K B] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]

private def geomTensorHomPiEquiv (T : Type*) [CommRing T] [Algebra Ω T] [Algebra K T]
    [IsScalarTower K Ω T] :
    (D →ₐ[K] T ⊗[K] B) ≃ ((B →ₐ[K] Ω) → (D →ₐ[K] T)) where
  toFun h τ := (Pi.evalAlgHom K (fun _ : B →ₐ[K] Ω ↦ T) τ).comp
    ((tTensorEquivPi K B Ω T).toAlgHom.comp h)
  invFun f := (tTensorEquivPi K B Ω T).symm.toAlgHom.comp (AlgHom.pi f)
  left_inv h := AlgHom.ext fun d ↦ (tTensorEquivPi K B Ω T).symm_apply_eq.2 <| funext fun _ ↦ rfl
  right_inv f := funext fun τ ↦ AlgHom.ext fun d ↦ by
    change tTensorEquivPi K B Ω T ((tTensorEquivPi K B Ω T).symm (fun τ' ↦ f τ' d)) τ = f τ d
    rw [AlgEquiv.apply_symm_apply]

private def geomTensorTargetEquivAux (T : Type*) [CommRing T] [Algebra Ω T] [Algebra K T]
    [IsScalarTower K Ω T] :
    ((⨂[Ω] (_ : B →ₐ[K] Ω), (Ω ⊗[K] D)) →ₐ[Ω] T) ≃
      (Ω ⊗[K] WeilRestriction K B (B ⊗[K] D) →ₐ[Ω] T) := by
  have := Finite.algHom K B Ω
  exact (PiTensorProduct.algHomEquivPi (fun _ : B →ₐ[K] Ω ↦ Ω ⊗[K] D) T).trans <|
    (Equiv.piCongrRight fun _ ↦ (AlgHom.liftEquiv K Ω D T).symm).trans <|
      (geomTensorHomPiEquiv K B D Ω T).symm.trans <|
        (tensorHomEquiv K B D T).symm.trans <|
          AlgHom.liftEquiv K Ω (WeilRestriction K B (B ⊗[K] D)) T

private def geomTensorTargetEquiv (T : Type*) [CommRing T] [Algebra Ω T] :
    ((⨂[Ω] (_ : B →ₐ[K] Ω), (Ω ⊗[K] D)) →ₐ[Ω] T) ≃
      (Ω ⊗[K] WeilRestriction K B (B ⊗[K] D) →ₐ[Ω] T) := by
  let _ : Algebra K T := Algebra.compHom T (algebraMap K Ω)
  have _ : IsScalarTower K Ω T := .of_algebraMap_eq' rfl
  exact geomTensorTargetEquivAux K B D Ω T

private theorem geomTensorTargetEquivAux_unfold {T : Type*} [CommRing T] [Algebra Ω T]
    [Algebra K T] [IsScalarTower K Ω T] (g : (⨂[Ω] (_ : B →ₐ[K] Ω), (Ω ⊗[K] D)) →ₐ[Ω] T) :
    tensorHomEquiv K B D T ((AlgHom.liftEquiv K Ω (WeilRestriction K B (B ⊗[K] D)) T).symm
        (geomTensorTargetEquivAux K B D Ω T g)) =
      (geomTensorHomPiEquiv K B D Ω T).symm
        (Equiv.piCongrRight (fun _ ↦ (AlgHom.liftEquiv K Ω D T).symm)
          (PiTensorProduct.algHomEquivPi (fun _ : B →ₐ[K] Ω ↦ Ω ⊗[K] D) T g)) := by
  simp only [geomTensorTargetEquivAux, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem geomTensorTargetEquiv_comp {T T' : Type*} [CommRing T] [Algebra Ω T]
    [CommRing T'] [Algebra Ω T']
    (g : (⨂[Ω] (_ : B →ₐ[K] Ω), (Ω ⊗[K] D)) →ₐ[Ω] T) (k : T →ₐ[Ω] T') :
    geomTensorTargetEquiv K B D Ω T' (k.comp g) =
      k.comp (geomTensorTargetEquiv K B D Ω T g) := by
  let _ : Algebra K T := Algebra.compHom T (algebraMap K Ω)
  have _ : IsScalarTower K Ω T := .of_algebraMap_eq' rfl
  let _ : Algebra K T' := Algebra.compHom T' (algebraMap K Ω)
  have _ : IsScalarTower K Ω T' := .of_algebraMap_eq' rfl
  have := Finite.algHom K B Ω; dsimp only [geomTensorTargetEquiv]
  apply (AlgHom.liftEquiv K Ω (WeilRestriction K B (B ⊗[K] D)) T').symm.injective
  apply (tensorHomEquiv K B D T').injective
  have hR : (AlgHom.liftEquiv K Ω (WeilRestriction K B (B ⊗[K] D)) T').symm
      (k.comp (geomTensorTargetEquivAux K B D Ω T g)) = (k.restrictScalars K).comp
        ((AlgHom.liftEquiv K Ω (WeilRestriction K B (B ⊗[K] D)) T).symm
          (geomTensorTargetEquivAux K B D Ω T g)) := rfl
  rw [hR, tensorHomEquiv_comp, geomTensorTargetEquivAux_unfold, geomTensorTargetEquivAux_unfold]
  ext d; apply (tTensorEquivPi K B Ω T').injective
  rw [AlgHom.comp_apply]
  refine (AlgEquiv.apply_symm_apply (tTensorEquivPi K B Ω T') _).trans
    (Eq.trans ?_ (tTensorEquivPi_map_symm K B Ω k _).symm)
  rw [PiTensorProduct.algHomEquivPi_comp]; rfl

/-- **Scalar-extension geometric splitting of a Weil restriction over a separably closed field.**
For a finite étale `K`-algebra `B`, a commutative `K`-algebra `D`, and a separably closed field
extension `Ω` of `K`, the base change `Ω ⊗[K] WeilRestriction K B (B ⊗[K] D)` is canonically
isomorphic as an `Ω`-algebra to `⨂[Ω] (_ : B →ₐ[K] Ω), (Ω ⊗[K] D)`. -/
def geometricSplittingTensorAlgEquiv :
    Ω ⊗[K] WeilRestriction K B (B ⊗[K] D) ≃ₐ[Ω] ⨂[Ω] (_ : B →ₐ[K] Ω), (Ω ⊗[K] D) :=
  let P := ⨂[Ω] (_ : B →ₐ[K] Ω), (Ω ⊗[K] D)
  let W := Ω ⊗[K] WeilRestriction K B (B ⊗[K] D)
  let f : W →ₐ[Ω] P := geomTensorTargetEquiv K B D Ω P (AlgHom.id Ω P)
  let g : P →ₐ[Ω] W := (geomTensorTargetEquiv K B D Ω W).symm (AlgHom.id Ω W)
  AlgEquiv.ofAlgHom f g
    ((geomTensorTargetEquiv K B D Ω P).injective <| by
      rw [geomTensorTargetEquiv_comp, (geomTensorTargetEquiv K B D Ω W).apply_symm_apply,
        AlgHom.comp_id])
    ((geomTensorTargetEquiv_comp K B D Ω (T := P) (T' := W) (AlgHom.id Ω P) g).symm.trans <| by
      rw [AlgHom.comp_id, (geomTensorTargetEquiv K B D Ω W).apply_symm_apply])

/-- Pointwise evaluation characterization of
`PaperLib.WeilRestriction.geometricSplittingTensorAlgEquiv` on `T`-points under
`TauCeti.Algebra.WeilRestriction.tensorHomEquiv` for any `Ω`-algebra `T`. -/
theorem productMap_tensorHomEquiv_comp_geometricSplittingTensorAlgEquiv
    {T : Type*} [CommRing T] [Algebra Ω T] [Algebra K T] [IsScalarTower K Ω T]
    (g : (⨂[Ω] (_ : B →ₐ[K] Ω), (Ω ⊗[K] D)) →ₐ[Ω] T) (τ : B →ₐ[K] Ω) (d : D) :
    Algebra.TensorProduct.productMap (AlgHom.id K T) ((IsScalarTower.toAlgHom K Ω T).comp τ)
        (tensorHomEquiv K B D T
          (((g.comp (geometricSplittingTensorAlgEquiv K B D Ω).toAlgHom).restrictScalars K).comp
            Algebra.TensorProduct.includeRight) d) =
      PiTensorProduct.algHomEquivPi (fun _ : B →ₐ[K] Ω ↦ Ω ⊗[K] D) T g τ ((1 : Ω) ⊗ₜ[K] d) := by
  have := Finite.algHom K B Ω; let P := ⨂[Ω] (_ : B →ₐ[K] Ω), (Ω ⊗[K] D)
  have hcomp : g.comp (geometricSplittingTensorAlgEquiv K B D Ω).toAlgHom =
      geomTensorTargetEquiv K B D Ω T g := by
    have h1 := (geomTensorTargetEquiv_comp K B D Ω (T := P) (T' := T) (AlgHom.id Ω P) g).symm
    rwa [AlgHom.comp_id] at h1
  have halg : Algebra.compHom T (algebraMap K Ω) = ‹Algebra K T› := Algebra.algebra_ext _ _ fun _ ↦
    by rw [Algebra.compHom_algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have haux : geomTensorTargetEquiv K B D Ω T g = geomTensorTargetEquivAux K B D Ω T g := by
    dsimp only [geomTensorTargetEquiv]; congr!
  rw [hcomp, haux, show (((geomTensorTargetEquivAux K B D Ω T g).restrictScalars K).comp
      Algebra.TensorProduct.includeRight : WeilRestriction K B (B ⊗[K] D) →ₐ[K] T) =
    (AlgHom.liftEquiv K Ω (WeilRestriction K B (B ⊗[K] D)) T).symm
      (geomTensorTargetEquivAux K B D Ω T g) from rfl,
    geomTensorTargetEquivAux_unfold, ← tTensorEquivPi_apply]
  change tTensorEquivPi K B Ω T ((tTensorEquivPi K B Ω T).symm _) τ = _
  rw [AlgEquiv.apply_symm_apply]; rfl

/-- Inverse evaluation of `PaperLib.WeilRestriction.geometricSplittingTensorAlgEquiv` on the
`τ`-factor inclusion `PiTensorProduct.singleAlgHom τ (ω ⊗ₜ[K] d)`. -/
@[simp↓, grind =]
theorem geometricSplittingTensorAlgEquiv_symm_singleAlgHom [DecidableEq (B →ₐ[K] Ω)]
    (τ : B →ₐ[K] Ω) (ω : Ω) (d : D) :
    (geometricSplittingTensorAlgEquiv K B D Ω).symm
        (PiTensorProduct.singleAlgHom τ (ω ⊗ₜ[K] d)) =
      ω • Algebra.TensorProduct.comm K (WeilRestriction K B (B ⊗[K] D)) Ω
        (Algebra.TensorProduct.map (AlgHom.id K (WeilRestriction K B (B ⊗[K] D))) τ
          (tensorHomEquiv K B D (WeilRestriction K B (B ⊗[K] D)) (AlgHom.id K _) d)) := by
  have := Finite.algHom K B Ω; let W := Ω ⊗[K] WeilRestriction K B (B ⊗[K] D)
  have halg : Algebra.compHom W (algebraMap K Ω) = (inferInstance : Algebra K W) :=
    Algebra.algebra_ext _ _ fun _ ↦ by
      rw [Algebra.compHom_algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hsymm : (geometricSplittingTensorAlgEquiv K B D Ω).symm.toAlgHom =
      (geomTensorTargetEquivAux K B D Ω W).symm (AlgHom.id Ω W) := by
    change (geomTensorTargetEquiv K B D Ω W).symm (AlgHom.id Ω W) = _
    dsimp only [geomTensorTargetEquiv]; congr!
  have hω : (ω ⊗ₜ[K] d : Ω ⊗[K] D) = ω • ((1 : Ω) ⊗ₜ[K] d) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change (geometricSplittingTensorAlgEquiv K B D Ω).symm.toAlgHom
    (PiTensorProduct.singleAlgHom τ (ω ⊗ₜ[K] d)) = _
  rw [hsymm, hω, map_smul, map_smul]; congr 1
  simp only [geomTensorTargetEquivAux, Equiv.symm_trans_apply, Equiv.symm_symm,
    PiTensorProduct.algHomEquivPi_symm_singleAlgHom, Equiv.piCongrRight_symm_apply, Pi.map_apply]
  have hinc : (AlgHom.liftEquiv K Ω (WeilRestriction K B (B ⊗[K] D)) W).symm (AlgHom.id Ω W) =
      Algebra.TensorProduct.includeRight := rfl
  rw [hinc, show AlgHom.liftEquiv K Ω D W (geomTensorHomPiEquiv K B D Ω W
        (tensorHomEquiv K B D W Algebra.TensorProduct.includeRight) τ) ((1 : Ω) ⊗ₜ[K] d) =
      tTensorEquivPi K B Ω W (tensorHomEquiv K B D W Algebra.TensorProduct.includeRight d) τ by
    simp [geomTensorHomPiEquiv], ← AlgHom.comp_id Algebra.TensorProduct.includeRight,
    tensorHomEquiv_comp, AlgHom.comp_apply, tTensorEquivPi_apply]
  generalize tensorHomEquiv K B D (WeilRestriction K B (B ⊗[K] D)) (AlgHom.id K _) d = u
  induction u using TensorProduct.inductionOn with
  | tmul w b => change ((1 : Ω) ⊗ₜ[K] w) * (τ b ⊗ₜ[K] 1) = τ b ⊗ₜ[K] w; simp
  | add x y hx hy => simp only [map_add, hx, hy]

end GeometricTensor

section GeometricFiber

section ConjugateCarrier

variable (C Ω : Type*) [CommRing C] [Algebra K C] [Algebra B C] [Field Ω] [Algebra K Ω]

/-- Defining ideal of the `τ`-conjugate `Ω`-algebra fiber in `Ω ⊗[K] C`, generated by
`1 ⊗ₜ algebraMap B C b - τ b ⊗ₜ 1` for `b : B`. -/
@[expose]
def geometricConjugateIdeal (τ : B →ₐ[K] Ω) : Ideal (Ω ⊗[K] C) :=
  Ideal.span (Set.range fun b : B ↦ (1 : Ω) ⊗ₜ[K] algebraMap B C b - τ b ⊗ₜ[K] (1 : C))

/-- Defining formula for `PaperLib.WeilRestriction.geometricConjugateIdeal`. -/
theorem geometricConjugateIdeal_def (τ : B →ₐ[K] Ω) :
    geometricConjugateIdeal K B C Ω τ =
      Ideal.span (Set.range fun b : B ↦ (1 : Ω) ⊗ₜ[K] algebraMap B C b - τ b ⊗ₜ[K] (1 : C)) :=
  rfl

/-- The `τ`-conjugate `Ω`-algebra fiber `(Ω ⊗[K] C) ⧸ geometricConjugateIdeal K B C Ω τ` of `C`
along a `K`-algebra embedding `τ : B →ₐ[K] Ω`. -/
abbrev GeometricConjugateFiber (τ : B →ₐ[K] Ω) : Type _ :=
  (Ω ⊗[K] C) ⧸ geometricConjugateIdeal K B C Ω τ

end ConjugateCarrier

variable (C Ω : Type*) [CommRing C] [Algebra K C] [Algebra B C] [IsScalarTower K B C]
  [Field Ω] [Algebra K Ω]

/-- Identification of `geometricConjugateIdeal K B C Ω τ` with the extension along
`id_Ω ⊗_K algebraMap B C : Ω ⊗[K] B → Ω ⊗[K] C` of the kernel `𝔪_τ = ker (p_τ)` of
`p_τ : Ω ⊗[K] B →ₐ[K] Ω` (`ω ⊗ₜ b ↦ ω * τ b`). -/
theorem geometricConjugateIdeal_eq_map_ker (τ : B →ₐ[K] Ω) :
    geometricConjugateIdeal K B C Ω τ =
      (RingHom.ker (Algebra.TensorProduct.productMap (AlgHom.id K Ω) τ).toRingHom).map
        (Algebra.TensorProduct.map (AlgHom.id K Ω) (IsScalarTower.toAlgHom K B C)).toRingHom := by
  let pτ : Ω ⊗[K] B →ₐ[K] Ω := Algebra.TensorProduct.productMap (AlgHom.id K Ω) τ
  have hker : RingHom.ker pτ.toRingHom =
      Ideal.span (Set.range fun b : B ↦ (1 : Ω) ⊗ₜ[K] b - τ b ⊗ₜ[K] (1 : B)) := by
    refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.2 ?_)
    · have hp : pτ x = 0 := hx
      have hdecomp : ∀ w : Ω ⊗[K] B, w - pτ w ⊗ₜ[K] (1 : B) ∈
          Ideal.span (Set.range fun b : B ↦ (1 : Ω) ⊗ₜ[K] b - τ b ⊗ₜ[K] (1 : B)) := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul ω b =>
          have hωb : ω ⊗ₜ[K] b - pτ (ω ⊗ₜ[K] b) ⊗ₜ[K] (1 : B) =
              (ω ⊗ₜ[K] (1 : B)) * ((1 : Ω) ⊗ₜ[K] b - τ b ⊗ₜ[K] (1 : B)) := by simp [pτ, mul_sub]
          exact hωb ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨b, rfl⟩)
        | add y z hy hz =>
          have hadd : y + z - pτ (y + z) ⊗ₜ[K] (1 : B) =
              (y - pτ y ⊗ₜ[K] (1 : B)) + (z - pτ z ⊗ₜ[K] (1 : B)) := by
            rw [map_add, TensorProduct.add_tmul]; abel
          exact hadd ▸ add_mem hy hz
      simpa [hp] using hdecomp x
    · rintro _ ⟨b, rfl⟩; change pτ (1 ⊗ₜ[K] b - τ b ⊗ₜ[K] 1) = 0; simp [pτ]
  rw [geometricConjugateIdeal_def, hker, Ideal.map_span]; congr 1; ext z
  simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, by simpa [map_sub] using hb⟩,
    fun ⟨b, hb⟩ ↦ ⟨b, by simpa [map_sub] using hb⟩⟩

/-- Universal property of `PaperLib.WeilRestriction.GeometricConjugateFiber`: `Ω`-algebra
homomorphisms `GeometricConjugateFiber K B C Ω τ →ₐ[Ω] T` correspond bijectively to ring
homomorphisms `f : C →+* T` extending `τ` along `algebraMap B C` and `algebraMap Ω T`. -/
def geometricConjugateFiberHomEquiv (τ : B →ₐ[K] Ω) (T : Type*) [CommRing T] [Algebra Ω T] :
    (GeometricConjugateFiber K B C Ω τ →ₐ[Ω] T) ≃
      { f : C →+* T // ∀ b : B, f (algebraMap B C b) = algebraMap Ω T (τ b) } where
  toFun g :=
    let g0 : Ω ⊗[K] C →ₐ[Ω] T := g.comp (Ideal.Quotient.mkₐ Ω (geometricConjugateIdeal K B C Ω τ))
    ⟨g0.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom, fun b ↦ by
      have hq : Ideal.Quotient.mkₐ Ω (geometricConjugateIdeal K B C Ω τ)
            ((1 : Ω) ⊗ₜ[K] algebraMap B C b) =
          Ideal.Quotient.mkₐ Ω (geometricConjugateIdeal K B C Ω τ) (τ b ⊗ₜ[K] (1 : C)) :=
        Ideal.Quotient.eq.2 (Ideal.subset_span ⟨b, rfl⟩)
      change g (Ideal.Quotient.mkₐ Ω (geometricConjugateIdeal K B C Ω τ)
        ((1 : Ω) ⊗ₜ[K] algebraMap B C b)) = algebraMap Ω T (τ b)
      rw [hq, show (τ b ⊗ₜ[K] (1 : C)) = algebraMap Ω (Ω ⊗[K] C) (τ b) from rfl,
        AlgHom.commutes, g.commutes]⟩
  invFun f :=
    let hfk : (algebraMap Ω T).comp (algebraMap K Ω) = f.1.comp (algebraMap K C) :=
      RingHom.ext fun k ↦ by
        rw [RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_apply K B C, f.2]; simp
    let lift0 : Ω ⊗[K] C →ₐ[Ω] T :=
      { __ := Algebra.TensorProduct.liftRingHom (algebraMap Ω T) f.1 hfk
        commutes' := fun ω ↦ by
          change Algebra.TensorProduct.liftRingHom (algebraMap Ω T) f.1 hfk (ω ⊗ₜ[K] 1) = _; simp }
    Ideal.Quotient.liftₐ (geometricConjugateIdeal K B C Ω τ) lift0 fun x hx ↦
      RingHom.mem_ker.1 <| by
        refine (show geometricConjugateIdeal K B C Ω τ ≤ RingHom.ker lift0.toRingHom from ?_) hx
        rw [geometricConjugateIdeal_def, Ideal.span_le, Set.range_subset_iff]; intro b
        change Algebra.TensorProduct.liftRingHom (algebraMap Ω T) f.1 hfk
          (1 ⊗ₜ[K] algebraMap B C b - τ b ⊗ₜ[K] 1) = 0
        rw [map_sub]; simp [f.2 b]
  left_inv g := Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul ω c =>
      have hωc : (ω ⊗ₜ[K] c : Ω ⊗[K] C) = ω • ((1 : Ω) ⊗ₜ[K] c) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hωc, map_smul, map_smul]; congr 1
      change Algebra.TensorProduct.liftRingHom (algebraMap Ω T) _ _ (1 ⊗ₜ[K] c) =
        g (Ideal.Quotient.mkₐ Ω (geometricConjugateIdeal K B C Ω τ) (1 ⊗ₜ[K] c)); simp
    | add x y hx hy => simp only [map_add, hx, hy]
  right_inv f := Subtype.ext <| RingHom.ext fun c ↦ by
    change Algebra.TensorProduct.liftRingHom (algebraMap Ω T) f.1 _ (1 ⊗ₜ[K] c) = f.1 c; simp

/-- Forward evaluation of `PaperLib.WeilRestriction.geometricConjugateFiberHomEquiv`: the ring
homomorphism `C →+* T` associated to `g : GeometricConjugateFiber K B C Ω τ →ₐ[Ω] T` evaluates
`g` on the quotient class of `1 ⊗ₜ[K] c`. -/
@[simp, grind =]
theorem geometricConjugateFiberHomEquiv_apply {τ : B →ₐ[K] Ω} {T : Type*} [CommRing T]
    [Algebra Ω T] (g : GeometricConjugateFiber K B C Ω τ →ₐ[Ω] T) (c : C) :
    (geometricConjugateFiberHomEquiv K B C Ω τ T g : C →+* T) c =
      g (Ideal.Quotient.mk (geometricConjugateIdeal K B C Ω τ) ((1 : Ω) ⊗ₜ[K] c)) := by rfl

/-- Inverse evaluation of `PaperLib.WeilRestriction.geometricConjugateFiberHomEquiv` on the
quotient class of a pure tensor `ω ⊗ₜ[K] c`. -/
@[simp, grind =]
theorem geometricConjugateFiberHomEquiv_symm_mk_tmul {τ : B →ₐ[K] Ω} {T : Type*} [CommRing T]
    [Algebra Ω T]
    (f : { f : C →+* T // ∀ b : B, f (algebraMap B C b) = algebraMap Ω T (τ b) })
    (ω : Ω) (c : C) :
    (geometricConjugateFiberHomEquiv K B C Ω τ T).symm f
      (Ideal.Quotient.mk (geometricConjugateIdeal K B C Ω τ) (ω ⊗ₜ[K] c)) =
      algebraMap Ω T ω * f.1 c := by
  change Algebra.TensorProduct.liftRingHom (algebraMap Ω T) f.1 _ (ω ⊗ₜ[K] c) = _; simp

section GeneralGeometricEquiv

variable [Module.Finite K B] [Algebra.Etale K B] [IsSepClosed Ω]

private def bHomEquivPi (T : Type*) [CommRing T] [Algebra Ω T] [Algebra K T]
    [IsScalarTower K Ω T] :
    (C →ₐ[B] B ⊗[K] T) ≃
      (∀ τ : B →ₐ[K] Ω,
        { f : C →+* T // ∀ b : B, f (algebraMap B C b) = algebraMap Ω T (τ b) }) where
  toFun p τ :=
    ⟨(Pi.evalRingHom (fun _ : B →ₐ[K] Ω ↦ T) τ).comp
      ((bTensorEquivPi K B Ω T).toRingEquiv.toRingHom.comp p.toRingHom), fun b ↦ by
        change bTensorEquivPi K B Ω T (p (algebraMap B C b)) τ = algebraMap Ω T (τ b)
        rw [p.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, bTensorEquivPi_tmul, mul_one]⟩
  invFun f :=
    { toRingHom := (bTensorEquivPi K B Ω T).symm.toRingEquiv.toRingHom.comp
        (RingHom.pi fun τ ↦ (f τ).1)
      commutes' := fun b ↦ (bTensorEquivPi K B Ω T).symm_apply_eq.2 <| funext fun τ ↦ by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          bTensorEquivPi_tmul, mul_one, RingHom.pi_apply, (f τ).2 b] }
  left_inv p := AlgHom.ext fun c ↦ (bTensorEquivPi K B Ω T).symm_apply_eq.2 <| funext fun _ ↦ rfl
  right_inv f := funext fun τ ↦ Subtype.ext <| RingHom.ext fun c ↦ by
    change bTensorEquivPi K B Ω T ((bTensorEquivPi K B Ω T).symm (fun τ' ↦ (f τ').1 c)) τ =
      (f τ).1 c
    rw [AlgEquiv.apply_symm_apply]

private def geomTargetEquivAux (T : Type*) [CommRing T] [Algebra Ω T] [Algebra K T]
    [IsScalarTower K Ω T] :
    ((⨂[Ω] (τ : B →ₐ[K] Ω), GeometricConjugateFiber K B C Ω τ) →ₐ[Ω] T) ≃
      (Ω ⊗[K] WeilRestriction K B C →ₐ[Ω] T) := by
  have := Finite.algHom K B Ω
  exact (PiTensorProduct.algHomEquivPi
      (fun τ : B →ₐ[K] Ω ↦ GeometricConjugateFiber K B C Ω τ) T).trans <|
    (Equiv.piCongrRight fun τ ↦ geometricConjugateFiberHomEquiv K B C Ω τ T).trans <|
      (bHomEquivPi K B C Ω T).symm.trans <|
        (homEquiv K B C T).symm.trans (AlgHom.liftEquiv K Ω (WeilRestriction K B C) T)

private def geomTargetEquiv (T : Type*) [CommRing T] [Algebra Ω T] :
    ((⨂[Ω] (τ : B →ₐ[K] Ω), GeometricConjugateFiber K B C Ω τ) →ₐ[Ω] T) ≃
      (Ω ⊗[K] WeilRestriction K B C →ₐ[Ω] T) := by
  let _ : Algebra K T := Algebra.compHom T (algebraMap K Ω)
  have _ : IsScalarTower K Ω T := .of_algebraMap_eq' rfl
  exact geomTargetEquivAux K B C Ω T

private theorem geomTargetEquivAux_unfold {T : Type*} [CommRing T] [Algebra Ω T] [Algebra K T]
    [IsScalarTower K Ω T]
    (g : (⨂[Ω] (τ : B →ₐ[K] Ω), GeometricConjugateFiber K B C Ω τ) →ₐ[Ω] T) :
    homEquiv K B C T ((AlgHom.liftEquiv K Ω (WeilRestriction K B C) T).symm
        (geomTargetEquivAux K B C Ω T g)) =
      (bHomEquivPi K B C Ω T).symm
        (Equiv.piCongrRight (fun τ ↦ geometricConjugateFiberHomEquiv K B C Ω τ T)
          (PiTensorProduct.algHomEquivPi
            (fun τ : B →ₐ[K] Ω ↦ GeometricConjugateFiber K B C Ω τ) T g)) := by
  simp only [geomTargetEquivAux, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem geomTargetEquiv_comp {T T' : Type*} [CommRing T] [Algebra Ω T]
    [CommRing T'] [Algebra Ω T']
    (g : (⨂[Ω] (τ : B →ₐ[K] Ω), GeometricConjugateFiber K B C Ω τ) →ₐ[Ω] T) (k : T →ₐ[Ω] T') :
    geomTargetEquiv K B C Ω T' (k.comp g) = k.comp (geomTargetEquiv K B C Ω T g) := by
  let _ : Algebra K T := Algebra.compHom T (algebraMap K Ω)
  have _ : IsScalarTower K Ω T := .of_algebraMap_eq' rfl
  let _ : Algebra K T' := Algebra.compHom T' (algebraMap K Ω)
  have _ : IsScalarTower K Ω T' := .of_algebraMap_eq' rfl
  have := Finite.algHom K B Ω; dsimp only [geomTargetEquiv]
  apply (AlgHom.liftEquiv K Ω (WeilRestriction K B C) T').symm.injective
  apply (homEquiv K B C T').injective
  have hR : (AlgHom.liftEquiv K Ω (WeilRestriction K B C) T').symm
      (k.comp (geomTargetEquivAux K B C Ω T g)) = (k.restrictScalars K).comp
        ((AlgHom.liftEquiv K Ω (WeilRestriction K B C) T).symm
          (geomTargetEquivAux K B C Ω T g)) := rfl
  rw [hR, homEquiv_comp, geomTargetEquivAux_unfold, geomTargetEquivAux_unfold]
  ext c; apply (bTensorEquivPi K B Ω T').injective
  rw [AlgHom.comp_apply]
  refine (AlgEquiv.apply_symm_apply (bTensorEquivPi K B Ω T') _).trans
    (Eq.trans ?_ (bTensorEquivPi_lTensor_symm K B Ω k _).symm)
  rw [PiTensorProduct.algHomEquivPi_comp]; ext τ; simp

/-- **Coordinate-algebra geometric splitting of a Weil restriction over a separably closed field.**
For a finite étale `K`-algebra `B`, a commutative `B`-algebra `C` over `K`, and a separably closed
field extension `Ω` of `K`, the base change `Ω ⊗[K] WeilRestriction K B C` is canonically
isomorphic as an `Ω`-algebra to the indexed tensor product
`⨂[Ω] (τ : B →ₐ[K] Ω), GeometricConjugateFiber K B C Ω τ` of the `τ`-conjugate coordinate fibers of
`C`. This upgrades `TauCeti.Algebra.WeilRestriction.splittingEquiv` from `Ω`-points to coordinate
algebras. -/
def geometricSplittingAlgEquiv :
    Ω ⊗[K] WeilRestriction K B C ≃ₐ[Ω]
      ⨂[Ω] (τ : B →ₐ[K] Ω), GeometricConjugateFiber K B C Ω τ :=
  let P := ⨂[Ω] (τ : B →ₐ[K] Ω), GeometricConjugateFiber K B C Ω τ
  let W := Ω ⊗[K] WeilRestriction K B C
  let f : W →ₐ[Ω] P := geomTargetEquiv K B C Ω P (AlgHom.id Ω P)
  let g : P →ₐ[Ω] W := (geomTargetEquiv K B C Ω W).symm (AlgHom.id Ω W)
  AlgEquiv.ofAlgHom f g
    ((geomTargetEquiv K B C Ω P).injective <| by
      rw [geomTargetEquiv_comp, (geomTargetEquiv K B C Ω W).apply_symm_apply, AlgHom.comp_id])
    ((geomTargetEquiv_comp K B C Ω (T := P) (T' := W) (AlgHom.id Ω P) g).symm.trans <| by
      rw [AlgHom.comp_id, (geomTargetEquiv K B C Ω W).apply_symm_apply])

/-- Pointwise evaluation characterization of `PaperLib.WeilRestriction.geometricSplittingAlgEquiv`
on `T`-points under `TauCeti.Algebra.WeilRestriction.homEquiv` for any `Ω`-algebra `T`. -/
theorem productMap_homEquiv_comp_geometricSplittingAlgEquiv
    {T : Type*} [CommRing T] [Algebra Ω T] [Algebra K T] [IsScalarTower K Ω T]
    (g : (⨂[Ω] (τ : B →ₐ[K] Ω), GeometricConjugateFiber K B C Ω τ) →ₐ[Ω] T)
    (τ : B →ₐ[K] Ω) (c : C) :
    Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom K Ω T).comp τ) (AlgHom.id K T)
        (homEquiv K B C T
          (((g.comp (geometricSplittingAlgEquiv K B C Ω).toAlgHom).restrictScalars K).comp
            Algebra.TensorProduct.includeRight) c) =
      PiTensorProduct.algHomEquivPi
        (fun τ' : B →ₐ[K] Ω ↦ GeometricConjugateFiber K B C Ω τ') T g τ
        (Ideal.Quotient.mk (geometricConjugateIdeal K B C Ω τ) ((1 : Ω) ⊗ₜ[K] c)) := by
  have := Finite.algHom K B Ω; let P := ⨂[Ω] (τ' : B →ₐ[K] Ω), GeometricConjugateFiber K B C Ω τ'
  have hcomp : g.comp (geometricSplittingAlgEquiv K B C Ω).toAlgHom =
      geomTargetEquiv K B C Ω T g := by
    have h1 := (geomTargetEquiv_comp K B C Ω (T := P) (T' := T) (AlgHom.id Ω P) g).symm
    rwa [AlgHom.comp_id] at h1
  have halg : Algebra.compHom T (algebraMap K Ω) = ‹Algebra K T› := Algebra.algebra_ext _ _ fun _ ↦
    by rw [Algebra.compHom_algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have haux : geomTargetEquiv K B C Ω T g = geomTargetEquivAux K B C Ω T g := by
    dsimp only [geomTargetEquiv]; congr!
  rw [hcomp, haux, show (((geomTargetEquivAux K B C Ω T g).restrictScalars K).comp
      Algebra.TensorProduct.includeRight : WeilRestriction K B C →ₐ[K] T) =
    (AlgHom.liftEquiv K Ω (WeilRestriction K B C) T).symm
      (geomTargetEquivAux K B C Ω T g) from rfl,
    geomTargetEquivAux_unfold, ← bTensorEquivPi_apply]
  change bTensorEquivPi K B Ω T ((bTensorEquivPi K B Ω T).symm _) τ = _
  rw [AlgEquiv.apply_symm_apply]; rfl

/-- Compatibility of `PaperLib.WeilRestriction.geometricSplittingAlgEquiv` on `Ω`-points
(`T = Ω`) with `TauCeti.Algebra.WeilRestriction.splittingEquiv`: for any `Ω`-point
`g : (⨂[Ω] τ, GeometricConjugateFiber K B C Ω τ) →ₐ[Ω] Ω`, the `τ`-component of `splittingEquiv` on
the induced `K`-algebra map `WeilRestriction K B C →ₐ[K] Ω` agrees with the `τ`-factor of `g` under
`geometricConjugateFiberHomEquiv`. -/
theorem splittingEquiv_comp_geometricSplittingAlgEquiv [DecidableEq (B →ₐ[K] Ω)]
    (g : (⨂[Ω] (τ : B →ₐ[K] Ω), GeometricConjugateFiber K B C Ω τ) →ₐ[Ω] Ω)
    (τ : B →ₐ[K] Ω) (c : C) :
    (splittingEquiv K B C Ω
        (((g.comp (geometricSplittingAlgEquiv K B C Ω).toAlgHom).restrictScalars K).comp
          Algebra.TensorProduct.includeRight) τ : C →+* Ω) c =
      g (PiTensorProduct.singleAlgHom τ
        (Ideal.Quotient.mkₐ Ω (geometricConjugateIdeal K B C Ω τ) ((1 : Ω) ⊗ₜ[K] c))) := by
  have := Finite.algHom K B Ω
  have h := productMap_homEquiv_comp_geometricSplittingAlgEquiv K B C Ω g τ c
  have hτ : (IsScalarTower.toAlgHom K Ω Ω).comp τ = τ := by ext; simp
  rw [hτ] at h; rw [splittingEquiv_apply]; simpa using h

/-- Inverse evaluation of `PaperLib.WeilRestriction.geometricSplittingAlgEquiv` on the `τ`-factor
inclusion `PiTensorProduct.singleAlgHom τ (Ideal.Quotient.mk _ (ω ⊗ₜ c))`. -/
@[simp↓, grind =]
theorem geometricSplittingAlgEquiv_symm_singleAlgHom_mk [DecidableEq (B →ₐ[K] Ω)]
    (τ : B →ₐ[K] Ω) (ω : Ω) (c : C) :
    (geometricSplittingAlgEquiv K B C Ω).symm
        (PiTensorProduct.singleAlgHom τ
          (Ideal.Quotient.mk (geometricConjugateIdeal K B C Ω τ) (ω ⊗ₜ[K] c))) =
      ω • Algebra.TensorProduct.map τ (AlgHom.id K (WeilRestriction K B C))
        (universalPoint K B C c) := by
  have := Finite.algHom K B Ω; let W := Ω ⊗[K] WeilRestriction K B C
  have halg : Algebra.compHom W (algebraMap K Ω) = (inferInstance : Algebra K W) :=
    Algebra.algebra_ext _ _ fun _ ↦ by
      rw [Algebra.compHom_algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hsymm : (geometricSplittingAlgEquiv K B C Ω).symm.toAlgHom =
      (geomTargetEquivAux K B C Ω W).symm (AlgHom.id Ω W) := by
    change (geomTargetEquiv K B C Ω W).symm (AlgHom.id Ω W) = _
    dsimp only [geomTargetEquiv]; congr!
  change (geometricSplittingAlgEquiv K B C Ω).symm.toAlgHom
    (PiTensorProduct.singleAlgHom τ
      (Ideal.Quotient.mk (geometricConjugateIdeal K B C Ω τ) (ω ⊗ₜ[K] c))) = _
  rw [hsymm]
  simp only [geomTargetEquivAux, Equiv.symm_trans_apply, Equiv.symm_symm,
    PiTensorProduct.algHomEquivPi_symm_singleAlgHom, Equiv.piCongrRight_symm_apply, Pi.map_apply,
    geometricConjugateFiberHomEquiv_symm_mk_tmul, Algebra.smul_def]
  congr 1
  have hinc : (AlgHom.liftEquiv K Ω (WeilRestriction K B C) W).symm (AlgHom.id Ω W) =
      Algebra.TensorProduct.includeRight := rfl
  rw [hinc]
  change bTensorEquivPi K B Ω W
    (homEquiv K B C W (Algebra.TensorProduct.includeRight : _ →ₐ[K] W) c) τ = _
  rw [homEquiv_apply, AlgHom.comp_apply, bTensorEquivPi_apply]
  generalize universalPoint K B C c = u
  induction u using TensorProduct.inductionOn with
  | tmul b w =>
    change (τ b ⊗ₜ[K] (1 : WeilRestriction K B C)) * ((1 : Ω) ⊗ₜ[K] w) = τ b ⊗ₜ[K] w; simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Inverse evaluation of `PaperLib.WeilRestriction.geometricSplittingAlgEquiv` on the `Ω`-algebra
quotient factor inclusion `PiTensorProduct.singleAlgHom τ` applied to `Ideal.Quotient.mkₐ Ω`. -/
@[simp↓, grind =]
theorem geometricSplittingAlgEquiv_symm_singleAlgHom [DecidableEq (B →ₐ[K] Ω)]
    (τ : B →ₐ[K] Ω) (ω : Ω) (c : C) :
    (geometricSplittingAlgEquiv K B C Ω).symm
        (PiTensorProduct.singleAlgHom τ
          (Ideal.Quotient.mkₐ Ω (geometricConjugateIdeal K B C Ω τ) (ω ⊗ₜ[K] c))) =
      ω • Algebra.TensorProduct.map τ (AlgHom.id K (WeilRestriction K B C))
        (universalPoint K B C c) :=
  geometricSplittingAlgEquiv_symm_singleAlgHom_mk K B C Ω τ ω c

end GeneralGeometricEquiv

end GeometricFiber

end GeometricSplitting

section Witnesses

/-- Domain-authentic nontriviality witness on `A = ℤ`, `B = Fin 2 → ℤ`,
`C = Polynomial (Fin 2 → ℤ)`: each coordinate fiber `SplitFiber AlgEquiv.refl C i` and the Weil
restriction `WeilRestriction ℤ (Fin 2 → ℤ) (Polynomial (Fin 2 → ℤ))` are `Nontrivial`. -/
theorem nontrivial_splitFiber_fin_two_polynomial_int :
    (∀ i : Fin 2, Nontrivial (SplitFiber (AlgEquiv.refl : (Fin 2 → ℤ) ≃ₐ[ℤ] (Fin 2 → ℤ))
        (Polynomial (Fin 2 → ℤ)) i)) ∧
      Nontrivial (WeilRestriction ℤ (Fin 2 → ℤ) (Polynomial (Fin 2 → ℤ))) := by
  let e₀ : (Fin 2 → ℤ) ≃ₐ[ℤ] (Fin 2 → ℤ) := AlgEquiv.refl
  have hfib : ∀ i : Fin 2, SplitFiber e₀ (Polynomial (Fin 2 → ℤ)) i →ₐ[ℤ] ℤ := fun i ↦
    (splitFiberHomEquiv e₀ (Polynomial (Fin 2 → ℤ)) i ℤ).symm
      ⟨Polynomial.eval₂RingHom (splitEvalAlgHom e₀ i).toRingHom 0, fun b ↦ by simp⟩
  refine ⟨fun i ↦ (hfib i).domain_nontrivial, ?_⟩
  exact (((PiTensorProduct.algHomEquivPi _ ℤ).symm hfib).comp
    (splitBaseAlgEquiv e₀ (Polynomial (Fin 2 → ℤ))).toAlgHom).domain_nontrivial

/-- For each coordinate `i : Fin 2`, the coordinate fiber ideal
`splitFiberIdeal AlgEquiv.refl (Polynomial (Fin 2 → ℤ)) i` is nonzero (`≠ ⊥`). -/
theorem splitFiberIdeal_fin_two_polynomial_int_ne_bot (i : Fin 2) :
    splitFiberIdeal (AlgEquiv.refl : (Fin 2 → ℤ) ≃ₐ[ℤ] (Fin 2 → ℤ))
      (Polynomial (Fin 2 → ℤ)) i ≠ ⊥ := by
  let e₀ : (Fin 2 → ℤ) ≃ₐ[ℤ] (Fin 2 → ℤ) := AlgEquiv.refl
  intro hbot
  have hmem : (1 : Polynomial (Fin 2 → ℤ)) -
      algebraMap (Fin 2 → ℤ) (Polynomial (Fin 2 → ℤ)) (e₀.symm (Pi.single i 1)) ∈
      splitFiberIdeal e₀ (Polynomial (Fin 2 → ℤ)) i := by
    rw [splitFiberIdeal_eq_span]; exact Ideal.subset_span rfl
  rw [hbot, Ideal.mem_bot] at hmem
  have hcoeff := congrArg (fun p : Polynomial (Fin 2 → ℤ) ↦ p.coeff 0) hmem
  fin_cases i
  · have h1 := congrFun hcoeff 1; simp [e₀] at h1
  · have h0 := congrFun hcoeff 0; simp [e₀] at h0

/-- For each coordinate `i : Fin 2`, the coordinate fiber ideal
`splitFiberIdeal AlgEquiv.refl (Polynomial (Fin 2 → ℤ)) i` is proper (`≠ ⊤`). -/
theorem splitFiberIdeal_fin_two_polynomial_int_ne_top (i : Fin 2) :
    splitFiberIdeal (AlgEquiv.refl : (Fin 2 → ℤ) ≃ₐ[ℤ] (Fin 2 → ℤ))
      (Polynomial (Fin 2 → ℤ)) i ≠ ⊤ := by
  have := nontrivial_splitFiber_fin_two_polynomial_int.1 i
  exact Ideal.Quotient.nontrivial_iff.mp this

/-- The two coordinate fiber ideals `splitFiberIdeal AlgEquiv.refl (Polynomial (Fin 2 → ℤ)) 0` and
`splitFiberIdeal AlgEquiv.refl (Polynomial (Fin 2 → ℤ)) 1` are distinct. -/
theorem splitFiberIdeal_fin_two_polynomial_int_zero_ne_one :
    splitFiberIdeal (AlgEquiv.refl : (Fin 2 → ℤ) ≃ₐ[ℤ] (Fin 2 → ℤ))
        (Polynomial (Fin 2 → ℤ)) 0 ≠
      splitFiberIdeal (AlgEquiv.refl : (Fin 2 → ℤ) ≃ₐ[ℤ] (Fin 2 → ℤ))
        (Polynomial (Fin 2 → ℤ)) 1 := by
  let e₀ : (Fin 2 → ℤ) ≃ₐ[ℤ] (Fin 2 → ℤ) := AlgEquiv.refl
  intro heq
  have hmem : (1 : Polynomial (Fin 2 → ℤ)) -
      algebraMap (Fin 2 → ℤ) (Polynomial (Fin 2 → ℤ)) (e₀.symm (Pi.single (0 : Fin 2) 1)) ∈
      splitFiberIdeal e₀ (Polynomial (Fin 2 → ℤ)) 1 := by
    rw [← heq, splitFiberIdeal_eq_span]; exact Ideal.subset_span rfl
  let g₁ : SplitFiber e₀ (Polynomial (Fin 2 → ℤ)) 1 →ₐ[ℤ] ℤ :=
    (splitFiberHomEquiv e₀ (Polynomial (Fin 2 → ℤ)) 1 ℤ).symm
      ⟨Polynomial.eval₂RingHom (splitEvalAlgHom e₀ 1).toRingHom 0, fun b ↦ by simp⟩
  have hzero : g₁ (Ideal.Quotient.mk (splitFiberIdeal e₀ (Polynomial (Fin 2 → ℤ)) 1)
      (1 - algebraMap (Fin 2 → ℤ) (Polynomial (Fin 2 → ℤ)) (e₀.symm (Pi.single (0 : Fin 2) 1)))) =
      0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  rw [splitFiberHomEquiv_symm_mk] at hzero
  simp [e₀] at hzero

/-- Domain-authentic nontriviality witness for geometric splitting on `K = ℚ`,
`Ω = AlgebraicClosure ℚ`, `B = Fin 2 → ℚ`, `C = Polynomial (Fin 2 → ℚ)`: each conjugate fiber
`GeometricConjugateFiber ℚ (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ)) (AlgebraicClosure ℚ) τ` and the
base-changed Weil restriction
`AlgebraicClosure ℚ ⊗[ℚ] WeilRestriction ℚ (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ))` are
`Nontrivial`. -/
theorem nontrivial_geometricConjugateFiber_fin_two_polynomial_rat :
    (∀ τ : (Fin 2 → ℚ) →ₐ[ℚ] AlgebraicClosure ℚ,
        Nontrivial (GeometricConjugateFiber ℚ (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ))
          (AlgebraicClosure ℚ) τ)) ∧
      Nontrivial (AlgebraicClosure ℚ ⊗[ℚ]
        WeilRestriction ℚ (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ))) := by
  have hfib : ∀ τ : (Fin 2 → ℚ) →ₐ[ℚ] AlgebraicClosure ℚ,
      GeometricConjugateFiber ℚ (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ)) (AlgebraicClosure ℚ) τ →ₐ[
        AlgebraicClosure ℚ] AlgebraicClosure ℚ := fun τ ↦
    (geometricConjugateFiberHomEquiv ℚ (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ)) (AlgebraicClosure ℚ)
      τ (AlgebraicClosure ℚ)).symm
      ⟨Polynomial.eval₂RingHom τ.toRingHom 0, fun b ↦ by simp⟩
  refine ⟨fun τ ↦ (hfib τ).domain_nontrivial, ?_⟩
  have := Finite.algHom ℚ (Fin 2 → ℚ) (AlgebraicClosure ℚ)
  exact (((PiTensorProduct.algHomEquivPi _ (AlgebraicClosure ℚ)).symm hfib).comp
    (geometricSplittingAlgEquiv ℚ (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ))
      (AlgebraicClosure ℚ)).toAlgHom).domain_nontrivial

/-- The two coordinate embeddings `(Fin 2 → ℚ) →ₐ[ℚ] AlgebraicClosure ℚ` induce distinct conjugate
ideals in `AlgebraicClosure ℚ ⊗[ℚ] Polynomial (Fin 2 → ℚ)`. -/
theorem geometricConjugateIdeal_fin_two_polynomial_rat_zero_ne_one :
    let τ₀ : (Fin 2 → ℚ) →ₐ[ℚ] AlgebraicClosure ℚ :=
      (Algebra.ofId ℚ (AlgebraicClosure ℚ)).comp (Pi.evalAlgHom ℚ (fun _ : Fin 2 ↦ ℚ) 0)
    let τ₁ : (Fin 2 → ℚ) →ₐ[ℚ] AlgebraicClosure ℚ :=
      (Algebra.ofId ℚ (AlgebraicClosure ℚ)).comp (Pi.evalAlgHom ℚ (fun _ : Fin 2 ↦ ℚ) 1)
    geometricConjugateIdeal ℚ (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ)) (AlgebraicClosure ℚ) τ₀ ≠
      geometricConjugateIdeal ℚ (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ)) (AlgebraicClosure ℚ) τ₁ := by
  dsimp only
  set τ₀ : (Fin 2 → ℚ) →ₐ[ℚ] AlgebraicClosure ℚ :=
    (Algebra.ofId ℚ (AlgebraicClosure ℚ)).comp (Pi.evalAlgHom ℚ (fun _ : Fin 2 ↦ ℚ) 0)
  set τ₁ : (Fin 2 → ℚ) →ₐ[ℚ] AlgebraicClosure ℚ :=
    (Algebra.ofId ℚ (AlgebraicClosure ℚ)).comp (Pi.evalAlgHom ℚ (fun _ : Fin 2 ↦ ℚ) 1)
  intro heq
  let b₀ : Fin 2 → ℚ := Pi.single (0 : Fin 2) 1
  have hmem : (1 : AlgebraicClosure ℚ) ⊗ₜ[ℚ]
        algebraMap (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ)) b₀ -
      τ₀ b₀ ⊗ₜ[ℚ] (1 : Polynomial (Fin 2 → ℚ)) ∈
      geometricConjugateIdeal ℚ (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ)) (AlgebraicClosure ℚ) τ₁ := by
    rw [← heq, geometricConjugateIdeal_def]; exact Ideal.subset_span ⟨b₀, rfl⟩
  let g₁ : GeometricConjugateFiber ℚ (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ)) (AlgebraicClosure ℚ)
      τ₁ →ₐ[AlgebraicClosure ℚ] AlgebraicClosure ℚ :=
    (geometricConjugateFiberHomEquiv ℚ (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ)) (AlgebraicClosure ℚ)
      τ₁ (AlgebraicClosure ℚ)).symm
      ⟨Polynomial.eval₂RingHom τ₁.toRingHom 0, fun b ↦ by simp⟩
  have hzero : g₁ (Ideal.Quotient.mk
      (geometricConjugateIdeal ℚ (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ)) (AlgebraicClosure ℚ) τ₁)
      ((1 : AlgebraicClosure ℚ) ⊗ₜ[ℚ] algebraMap (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ)) b₀ -
        τ₀ b₀ ⊗ₜ[ℚ] (1 : Polynomial (Fin 2 → ℚ)))) = 0 := by
    have hq : Ideal.Quotient.mk
        (geometricConjugateIdeal ℚ (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ)) (AlgebraicClosure ℚ) τ₁)
        ((1 : AlgebraicClosure ℚ) ⊗ₜ[ℚ] algebraMap (Fin 2 → ℚ) (Polynomial (Fin 2 → ℚ)) b₀ -
          τ₀ b₀ ⊗ₜ[ℚ] (1 : Polynomial (Fin 2 → ℚ))) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hmem
    rw [hq, map_zero]
  rw [map_sub, map_sub, geometricConjugateFiberHomEquiv_symm_mk_tmul,
    geometricConjugateFiberHomEquiv_symm_mk_tmul] at hzero
  simp [τ₀, τ₁, b₀] at hzero

end Witnesses

end PaperLib.WeilRestriction
