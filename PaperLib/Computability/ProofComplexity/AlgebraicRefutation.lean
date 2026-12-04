/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Ring

/-!
# Product-Degree Nullstellensatz, Dual Designs, and Algebraic Completeness

This module develops the product-degree formulation of Hilbert's Nullstellensatz refutation system,
linear-algebraic duality via degree-`d` dual designs (`DualDesign`), completeness of Polynomial
Calculus Resolution (`PCR`) over arbitrary fields, and unified modular specializations over `ZMod m`
(`1 < m`) and prime fields `ZMod p`, all under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

It builds directly on the `CslibFrontier` algebraic proof-system carriers
(`Cslib.Logic.PL.NS.IsProof`, `Cslib.Logic.PL.NS.RefutableInDegree`, `Cslib.Logic.PL.PC.IsProof`,
`Cslib.Logic.PL.PC.RefutableInDegree`, `Cslib.Logic.PL.Algebraic.boolAxiom`,
`Cslib.Logic.PL.Algebraic.boolAxioms`, and `Cslib.Logic.PL.CNF.toPCRPolys`).

## Main definitions

* `PaperLib.ProofComplexity.ProductDegNSRefutable`: product-degree Nullstellensatz refutability
  in degree `d`, requiring `∑ i, F.get i * P i = 1` with `(F.get i * P i).totalDegree ≤ d` for
  every index `i`.
* `PaperLib.ProofComplexity.DualDesign`: degree-`d` dual design for `F` over a commutative ring
  `R`, i.e., an `R`-linear functional on `MvPolynomial.restrictTotalDegree V R d` mapping `1 ↦ 1`
  and annihilating `g * f` whenever `f ∈ F` and `(g * f).totalDegree ≤ d`.
* `PaperLib.ProofComplexity.DualDesign.eval`, `PaperLib.ProofComplexity.DualDesign.mono`,
  `PaperLib.ProofComplexity.DualDesign.ofSolution`,
  `PaperLib.ProofComplexity.DualDesign.ofZModAddHom`: totalized evaluation, monotonicity,
  common-zero construction, and automatic `ZMod m`-linearity from an `AddMonoidHom`.

## Main results

* `PaperLib.ProofComplexity.ProductDegNSRefutable.mono`,
  `PaperLib.ProofComplexity.ProductDegNSRefutable.exists_eval_ne_zero`,
  `PaperLib.ProofComplexity.ProductDegNSRefutable.not_isBoolSolution`,
  `PaperLib.ProofComplexity.ProductDegNSRefutable.of_nsRefutableInDegree`,
  `PaperLib.ProofComplexity.productDegNSRefutable_iff_nsRefutableInDegree`: monotonicity,
  soundness, and equivalence with `NS.RefutableInDegree` over integral domains.
* `PaperLib.ProofComplexity.DualDesign.not_productDegNSRefutable`,
  `PaperLib.ProofComplexity.DualDesign.not_nsRefutableInDegree`: weak `d`-design duality over
  any nontrivial commutative ring.
* `PaperLib.ProofComplexity.not_productDegNSRefutable_iff_nonempty_dualDesign`,
  `PaperLib.ProofComplexity.not_nsRefutableInDegree_iff_nonempty_dualDesign`: strong `d`-design
  duality over arbitrary fields.
* `PaperLib.ProofComplexity.pcr_refutableInDegree_iff`,
  `PaperLib.ProofComplexity.pcr_ns_refutableInDegree_iff`,
  `PaperLib.ProofComplexity.pcr_exists_refutableInDegree_iff`,
  `PaperLib.ProofComplexity.pcr_exists_ns_refutableInDegree_iff`: soundness and completeness of
  `PCR` and `NS` for `CNF.toPCRPolys` over arbitrary fields.
* `PaperLib.ProofComplexity.ns_sound_zmod`,
  `PaperLib.ProofComplexity.dualDesign_not_nsRefutable_zmod`,
  `PaperLib.ProofComplexity.ns_pc_pcr_complete_zmod`: specializations to `ZMod m` (`1 < m`) and
  prime fields `ZMod p`.

## References

* P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, and P. Pudlák, *Lower bounds on Hilbert's
  Nullstellensatz and propositional proofs*, Proc. London Math. Soc. (3) **73** (1996), no. 1,
  1–26, doi:10.1112/plms/s3-73.1.1.
* S. R. Buss, R. Impagliazzo, J. Krajíček, P. Pudlák, A. A. Razborov, and J. Sgall, *Proof
  complexity in algebraic systems and bounded depth Frege systems with modular counting*,
  Comput. Complexity **6** (1997), no. 3, 256–298, doi:10.1007/bf01294258.
* R. Impagliazzo, P. Pudlák, and J. Sgall, *Lower bounds for the polynomial calculus and the
  Gröbner basis algorithm*, Comput. Complexity **8** (1999), no. 2, 127–144,
  doi:10.1007/s000370050024.
* M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, and A. Wigderson, *Space complexity in
  propositional calculus*, SIAM J. Comput. **31** (2002), no. 4, 1184–1211,
  doi:10.1137/S0097539700366735.
* J. Krajíček, *Proof Complexity*, Cambridge University Press, 2019,
  doi:10.1017/9781108242066, ISBN 978-1-108-41684-9.

## Tags

proof complexity, Nullstellensatz, polynomial calculus, PCR, dual design, finite fields, ZMod
-/

public section

namespace PaperLib.ProofComplexity

open Cslib.Logic.PL Cslib.Logic.PL.Algebraic MvPolynomial

section ProductDegNS

section CommSemiring

variable {V R : Type*} [CommSemiring R]

/-- `F` is **product-degree Nullstellensatz refutable in degree `d`** if there exists a
certificate `P` with `∑ i, F.get i * P i = 1` such that `(F.get i * P i).totalDegree ≤ d` for
every `i`. Over rings with zero divisors, this directly bounds each summand's total degree rather
than `deg(F.get i) + deg(P i)`. -/
@[expose]
def ProductDegNSRefutable (F : List (MvPolynomial V R)) (d : ℕ) : Prop :=
  ∃ P, NS.IsProof F P 1 ∧ ∀ i, (F.get i * P i).totalDegree ≤ d

/-- Product-degree Nullstellensatz refutability is monotone in both the input list `F ⊆ G` and
the degree bound `d ≤ e`, over any commutative semiring. -/
theorem ProductDegNSRefutable.mono {F G : List (MvPolynomial V R)} {d e : ℕ}
    (h : ProductDegNSRefutable F d) (hFG : F ⊆ G) (hde : d ≤ e) :
    ProductDegNSRefutable G e := by
  classical
  obtain ⟨P, hP, hdeg⟩ := h
  choose idx hidx using fun i : Fin F.length ↦ List.get_of_mem (hFG (List.get_mem F i))
  let fiber (j : Fin G.length) : Finset (Fin F.length) := Finset.univ.filter fun i ↦ idx i = j
  let Q (j : Fin G.length) : MvPolynomial V R := ∑ i ∈ fiber j, P i
  refine ⟨Q, ?_, fun j ↦ ?_⟩
  · change (∑ j, G.get j * Q j) = 1
    calc
      (∑ j, G.get j * Q j) = ∑ j, ∑ i ∈ fiber j, F.get i * P i := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Q, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← (Finset.mem_filter.mp hi).right, hidx i]
      _ = ∑ i : Fin F.length, F.get i * P i := Finset.sum_fiberwise Finset.univ idx _
      _ = 1 := hP
  · have hQ : G.get j * Q j = ∑ i ∈ fiber j, F.get i * P i := by
      simp only [Q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← (Finset.mem_filter.mp hi).right, hidx i]
    rw [hQ]
    exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ (hdeg i).trans hde)

/-- Over a nontrivial commutative semiring, a product-degree Nullstellensatz refutation leaves
no common zero of the inputs. -/
theorem ProductDegNSRefutable.exists_eval_ne_zero [Nontrivial R]
    {F : List (MvPolynomial V R)} {d : ℕ} (h : ProductDegNSRefutable F d) (a : V → R) :
    ∃ f ∈ F, MvPolynomial.eval a f ≠ 0 := by
  obtain ⟨P, hP, _⟩ := h
  exact hP.exists_eval_ne_zero a

/-- Over any commutative semiring, formal-degree Nullstellensatz refutability in degree `d`
implies product-degree Nullstellensatz refutability in degree `d`. -/
theorem ProductDegNSRefutable.of_nsRefutableInDegree {F : List (MvPolynomial V R)} {d : ℕ}
    (h : NS.RefutableInDegree F d) : ProductDegNSRefutable F d := by
  obtain ⟨P, hP, hd⟩ := h
  rw [NS.degree_le_iff] at hd
  refine ⟨P, hP, fun i ↦ ?_⟩
  by_cases hPi : P i = 0
  · simp [hPi]
  · exact (totalDegree_mul _ _).trans (hd i hPi)

end CommSemiring

section CommRing

/-- Over a nontrivial commutative ring, a product-degree Nullstellensatz refutation of `F`
together with the Boolean axioms rules out every Boolean solution. -/
theorem ProductDegNSRefutable.not_isBoolSolution {V R : Type*} [CommRing R] [Nontrivial R]
    [Fintype V] {F : List (MvPolynomial V R)} {d : ℕ}
    (h : ProductDegNSRefutable (F ++ boolAxioms V R) d) (x : V → Bool) :
    ¬ IsBoolSolution F x := by
  obtain ⟨P, hP, _⟩ := h
  exact NS.IsProof.not_isBoolSolution hP x

/-- Over an integral domain `R`, product-degree Nullstellensatz refutability in degree `d` is
equivalent to formal-degree Nullstellensatz refutability `NS.RefutableInDegree F d`. (Any zero
entry in `F` contributes nothing to the sum and can be paired with multiplier `0`.) -/
theorem productDegNSRefutable_iff_nsRefutableInDegree {V R : Type*} [CommRing R] [IsDomain R]
    {F : List (MvPolynomial V R)} {d : ℕ} :
    ProductDegNSRefutable F d ↔ NS.RefutableInDegree F d := by
  refine ⟨fun ⟨P, hP, hdeg⟩ ↦ ?_, ProductDegNSRefutable.of_nsRefutableInDegree⟩
  classical
  let Q : Fin F.length → MvPolynomial V R := fun i ↦ if F.get i = 0 then 0 else P i
  refine ⟨Q, ?_, NS.degree_le_iff.2 fun i hQi ↦ ?_⟩
  · change (∑ i, F.get i * Q i) = 1
    calc
      (∑ i, F.get i * Q i) = ∑ i, F.get i * P i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [Q]
        split_ifs with hfi
        · rw [hfi, zero_mul, zero_mul]
        · rfl
      _ = 1 := hP
  · have hfi : F.get i ≠ 0 := fun h0 ↦ hQi (ite_eq_left h0)
    have hQi_eq : Q i = P i := ite_eq_right hfi
    rw [hQi_eq] at hQi
    rw [hQi_eq, ← totalDegree_mul_of_isDomain hfi hQi]
    exact hdeg i

end CommRing

end ProductDegNS

section DualDesigns

section CommRing

/-- A **degree-`d` dual design** for a polynomial list `F` over a commutative ring `R` is an
`R`-linear functional on `MvPolynomial.restrictTotalDegree V R d` mapping `1 ↦ 1` and
annihilating every multiple `g * f` of `f ∈ F` with `(g * f).totalDegree ≤ d`. -/
@[ext]
structure DualDesign (R : Type*) [CommRing R] {V : Type*}
    (F : List (MvPolynomial V R)) (d : ℕ) where
  /-- The underlying `R`-linear functional on polynomials of total degree at most `d`. -/
  toLinearMap : MvPolynomial.restrictTotalDegree V R d →ₗ[R] R
  /-- Normalization condition `L(1) = 1`. -/
  map_one' :
    toLinearMap ⟨1, (MvPolynomial.mem_restrictTotalDegree V d 1).mpr (by simp)⟩ = 1
  /-- Ideal annihilation up to degree `d`: `L(g * f) = 0` for `f ∈ F` and `deg(g * f) ≤ d`. -/
  map_mul_mem' : ∀ f ∈ F, ∀ g : MvPolynomial V R, (hgf : (g * f).totalDegree ≤ d) →
    toLinearMap ⟨g * f, (MvPolynomial.mem_restrictTotalDegree V d _).mpr hgf⟩ = 0

variable {V R : Type*} [CommRing R]

/-- Totalized evaluation of a degree-`d` dual design `L`, returning `0` on polynomials of total
degree strictly greater than `d`. -/
@[expose]
noncomputable def DualDesign.eval {F : List (MvPolynomial V R)} {d : ℕ}
    (L : DualDesign R F d) (p : MvPolynomial V R) : R :=
  @dite _ (p.totalDegree ≤ d) (Classical.propDecidable _)
    (fun hp ↦ L.toLinearMap ⟨p, (MvPolynomial.mem_restrictTotalDegree V d p).mpr hp⟩)
    (fun _ ↦ 0)

/-- On polynomials of total degree at most `d`, `L.eval p` agrees with `L.toLinearMap`. -/
theorem DualDesign.eval_of_le {F : List (MvPolynomial V R)} {d : ℕ}
    (L : DualDesign R F d) {p : MvPolynomial V R} (hp : p.totalDegree ≤ d) :
    L.eval p = L.toLinearMap ⟨p, (MvPolynomial.mem_restrictTotalDegree V d p).mpr hp⟩ := by
  rw [DualDesign.eval]
  exact dite_eq_left hp

/-- On polynomials of total degree strictly greater than `d`, `L.eval p` returns `0`. -/
theorem DualDesign.eval_of_gt {F : List (MvPolynomial V R)} {d : ℕ}
    (L : DualDesign R F d) {p : MvPolynomial V R} (hp : d < p.totalDegree) :
    L.eval p = 0 := by
  rw [DualDesign.eval]
  exact dite_eq_right (Nat.not_le_of_gt hp)

/-- Reading `L.toLinearMap p` through `DualDesign.eval`. -/
@[simp]
theorem DualDesign.toLinearMap_apply {F : List (MvPolynomial V R)} {d : ℕ}
    (L : DualDesign R F d) (p : MvPolynomial.restrictTotalDegree V R d) :
    L.toLinearMap p = L.eval p.val :=
  (L.eval_of_le ((MvPolynomial.mem_restrictTotalDegree V d p.val).mp p.property)).symm

/-- A dual design maps `1` to `1`. -/
@[simp]
theorem DualDesign.eval_one {F : List (MvPolynomial V R)} {d : ℕ} (L : DualDesign R F d) :
    L.eval 1 = 1 := by
  rw [L.eval_of_le (by simp), L.map_one']

/-- A dual design maps `0` to `0`. -/
@[simp]
theorem DualDesign.eval_zero {F : List (MvPolynomial V R)} {d : ℕ} (L : DualDesign R F d) :
    L.eval 0 = 0 := by
  rw [L.eval_of_le (by simp)]
  exact L.toLinearMap.map_zero

/-- A dual design maps every constant polynomial `C c` to `c`. -/
@[simp]
theorem DualDesign.eval_C {F : List (MvPolynomial V R)} {d : ℕ} (L : DualDesign R F d)
    (c : R) : L.eval (MvPolynomial.C c) = c := by
  have hc : (MvPolynomial.C c : MvPolynomial V R).totalDegree ≤ d := by simp
  rw [L.eval_of_le hc]
  have hsub : (⟨MvPolynomial.C c, (MvPolynomial.mem_restrictTotalDegree V d _).mpr hc⟩ :
      MvPolynomial.restrictTotalDegree V R d) =
        c • ⟨1, (MvPolynomial.mem_restrictTotalDegree V d 1).mpr (by simp)⟩ := by
    ext
    simp [Algebra.smul_def]
  rw [hsub, L.toLinearMap.map_smul, L.map_one', smul_eq_mul, mul_one]

/-- Additivity of `DualDesign.eval` on polynomials of total degree at most `d`. -/
theorem DualDesign.eval_add {F : List (MvPolynomial V R)} {d : ℕ} (L : DualDesign R F d)
    {p q : MvPolynomial V R} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    L.eval (p + q) = L.eval p + L.eval q := by
  rw [L.eval_of_le ((MvPolynomial.totalDegree_add p q).trans (max_le hp hq)),
    L.eval_of_le hp, L.eval_of_le hq]
  exact L.toLinearMap.map_add ⟨p, (MvPolynomial.mem_restrictTotalDegree V d p).mpr hp⟩
    ⟨q, (MvPolynomial.mem_restrictTotalDegree V d q).mpr hq⟩

/-- `R`-homogeneity of `DualDesign.eval` on polynomials of total degree at most `d`. -/
theorem DualDesign.eval_smul {F : List (MvPolynomial V R)} {d : ℕ} (L : DualDesign R F d)
    (c : R) {p : MvPolynomial V R} (hp : p.totalDegree ≤ d) :
    L.eval (c • p) = c * L.eval p := by
  rw [L.eval_of_le ((MvPolynomial.totalDegree_smul_le c p).trans hp), L.eval_of_le hp]
  simpa [smul_eq_mul] using
    L.toLinearMap.map_smul c ⟨p, (MvPolynomial.mem_restrictTotalDegree V d p).mpr hp⟩

/-- Finite-sum linearity of `DualDesign.eval` when every summand has total degree at most `d`. -/
theorem DualDesign.eval_sum {ι : Type*} {F : List (MvPolynomial V R)} {d : ℕ}
    (L : DualDesign R F d) (s : Finset ι) (g : ι → MvPolynomial V R)
    (hg : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    L.eval (∑ i ∈ s, g i) = ∑ i ∈ s, L.eval (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsDeg : ∀ i ∈ s, (g i).totalDegree ≤ d := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, L.eval_add (hg a (Finset.mem_insert_self a s))
      (MvPolynomial.totalDegree_finsetSum_le hsDeg), ih hsDeg, Finset.sum_insert ha]

/-- Ideal annihilation on the left: `L.eval (g * f) = 0` when `f ∈ F` and
`(g * f).totalDegree ≤ d`. -/
theorem DualDesign.eval_mul_mem {F : List (MvPolynomial V R)} {d : ℕ} (L : DualDesign R F d)
    {f : MvPolynomial V R} (hf : f ∈ F) (g : MvPolynomial V R)
    (hgf : (g * f).totalDegree ≤ d) : L.eval (g * f) = 0 := by
  rw [L.eval_of_le hgf]
  exact L.map_mul_mem' f hf g hgf

/-- Ideal annihilation on the right: `L.eval (f * g) = 0` when `f ∈ F` and
`(f * g).totalDegree ≤ d`. -/
theorem DualDesign.eval_mem_mul {F : List (MvPolynomial V R)} {d : ℕ} (L : DualDesign R F d)
    {f : MvPolynomial V R} (hf : f ∈ F) (g : MvPolynomial V R)
    (hfg : (f * g).totalDegree ≤ d) : L.eval (f * g) = 0 := by
  rw [mul_comm] at hfg ⊢
  exact L.eval_mul_mem hf g hfg

/-- Restricting a degree-`d` dual design for `G` to a sublist `F ⊆ G` and degree `e ≤ d`. -/
@[expose]
noncomputable def DualDesign.mono {F G : List (MvPolynomial V R)} {e d : ℕ}
    (L : DualDesign R G d) (hFG : F ⊆ G) (hed : e ≤ d) : DualDesign R F e where
  toLinearMap :=
    L.toLinearMap.comp
      (Submodule.inclusion fun p hp ↦
        (MvPolynomial.mem_restrictTotalDegree V d p).mpr
          (((MvPolynomial.mem_restrictTotalDegree V e p).mp hp).trans hed))
  map_one' := by
    change L.toLinearMap ⟨1, _⟩ = 1
    exact L.map_one'
  map_mul_mem' f hf g hgf := by
    change L.toLinearMap ⟨g * f, _⟩ = 0
    exact L.map_mul_mem' f (hFG hf) g (hgf.trans hed)

/-- Action of `DualDesign.mono` on bounded-degree polynomials. -/
@[simp]
theorem DualDesign.mono_toLinearMap_apply {F G : List (MvPolynomial V R)} {e d : ℕ}
    (L : DualDesign R G d) (hFG : F ⊆ G) (hed : e ≤ d)
    (p : MvPolynomial.restrictTotalDegree V R e) :
    (L.mono hFG hed).toLinearMap p =
      L.toLinearMap ⟨p.val, (MvPolynomial.mem_restrictTotalDegree V d p.val).mpr
        (((MvPolynomial.mem_restrictTotalDegree V e p.val).mp p.property).trans hed)⟩ := rfl

/-- Every common zero `a : V → R` of `F` induces a degree-`d` dual design via evaluation. -/
@[expose]
noncomputable def DualDesign.ofSolution {F : List (MvPolynomial V R)} (d : ℕ)
    {a : V → R} (ha : ∀ f ∈ F, MvPolynomial.eval a f = 0) : DualDesign R F d where
  toLinearMap :=
    (MvPolynomial.aeval a).toLinearMap.comp (MvPolynomial.restrictTotalDegree V R d).subtype
  map_one' := by simp
  map_mul_mem' f hf g _ := by
    change MvPolynomial.aeval a (g * f) = 0
    rw [map_mul, MvPolynomial.aeval_eq_eval, ha f hf, mul_zero]

/-- Underlying linear-map evaluation of `DualDesign.ofSolution`. -/
@[simp]
theorem DualDesign.ofSolution_toLinearMap_apply {F : List (MvPolynomial V R)} (d : ℕ)
    {a : V → R} (ha : ∀ f ∈ F, MvPolynomial.eval a f = 0)
    (p : MvPolynomial.restrictTotalDegree V R d) :
    (DualDesign.ofSolution d ha).toLinearMap p = MvPolynomial.eval a p.val := rfl

/-- On polynomials of degree at most `d`, `DualDesign.ofSolution` equals polynomial evaluation. -/
theorem DualDesign.ofSolution_eval_of_le {F : List (MvPolynomial V R)} (d : ℕ)
    {a : V → R} (ha : ∀ f ∈ F, MvPolynomial.eval a f = 0) {p : MvPolynomial V R}
    (hp : p.totalDegree ≤ d) :
    (DualDesign.ofSolution d ha).eval p = MvPolynomial.eval a p :=
  (DualDesign.ofSolution d ha).eval_of_le hp

/-- Over `ZMod m` (`m : ℕ`), any `AddMonoidHom` on `restrictTotalDegree V (ZMod m) d` sending
`1 ↦ 1` and annihilating degree-`≤ d` multiples `g * f` (`f ∈ F`) is automatically `ZMod m`-linear
and therefore defines a `DualDesign (ZMod m) F d`. -/
@[expose]
noncomputable def DualDesign.ofZModAddHom {m : ℕ} {F : List (MvPolynomial V (ZMod m))} {d : ℕ}
    (φ : MvPolynomial.restrictTotalDegree V (ZMod m) d →+ ZMod m)
    (h1 : φ ⟨1, (MvPolynomial.mem_restrictTotalDegree V d 1).mpr (by simp)⟩ = 1)
    (hmul : ∀ f ∈ F, ∀ g : MvPolynomial V (ZMod m), (hgf : (g * f).totalDegree ≤ d) →
      φ ⟨g * f, (MvPolynomial.mem_restrictTotalDegree V d _).mpr hgf⟩ = 0) :
    DualDesign (ZMod m) F d where
  toLinearMap :=
    { toAddHom := φ.toAddHom
      map_smul' := fun c x ↦ by
        cases m with
        | zero => exact φ.toIntLinearMap.map_smul c x
        | succ m' =>
          change φ (c • x) = c * φ x
          conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul (ZMod (m' + 1))]
          rw [map_nsmul φ c.val x, ← Nat.cast_smul_eq_nsmul (ZMod (m' + 1)), smul_eq_mul,
            ZMod.natCast_zmod_val] }
  map_one' := h1
  map_mul_mem' := hmul

/-- Underlying additive-homomorphism evaluation of `DualDesign.ofZModAddHom`. -/
@[simp]
theorem DualDesign.ofZModAddHom_toLinearMap_apply {m : ℕ}
    {F : List (MvPolynomial V (ZMod m))} {d : ℕ}
    (φ : MvPolynomial.restrictTotalDegree V (ZMod m) d →+ ZMod m)
    (h1 : φ ⟨1, (MvPolynomial.mem_restrictTotalDegree V d 1).mpr (by simp)⟩ = 1)
    (hmul : ∀ f ∈ F, ∀ g : MvPolynomial V (ZMod m), (hgf : (g * f).totalDegree ≤ d) →
      φ ⟨g * f, (MvPolynomial.mem_restrictTotalDegree V d _).mpr hgf⟩ = 0)
    (p : MvPolynomial.restrictTotalDegree V (ZMod m) d) :
    (DualDesign.ofZModAddHom φ h1 hmul).toLinearMap p = φ p := rfl

/-- **Weak `d`-Design Theorem**: over any nontrivial commutative ring `R`, a degree-`d` dual
design rules out product-degree Nullstellensatz refutations of degree at most `d`. -/
theorem DualDesign.not_productDegNSRefutable [Nontrivial R]
    {F : List (MvPolynomial V R)} {d : ℕ} (L : DualDesign R F d) :
    ¬ ProductDegNSRefutable F d := by
  rintro ⟨P, hP, hdeg⟩
  refine one_ne_zero (α := R) ?_
  calc
    (1 : R) = L.eval 1 := L.eval_one.symm
    _ = L.eval (∑ i : Fin F.length, F.get i * P i) := by rw [hP]
    _ = ∑ i : Fin F.length, L.eval (F.get i * P i) :=
      L.eval_sum Finset.univ (fun i ↦ F.get i * P i) (fun i _ ↦ hdeg i)
    _ = 0 := Finset.sum_eq_zero fun i _ ↦
      L.eval_mem_mul (List.get_mem F i) (P i) (hdeg i)

/-- Over any nontrivial commutative ring `R`, a degree-`d` dual design rules out formal-degree
Nullstellensatz refutations of degree at most `d`. -/
theorem DualDesign.not_nsRefutableInDegree [Nontrivial R]
    {F : List (MvPolynomial V R)} {d : ℕ} (L : DualDesign R F d) :
    ¬ NS.RefutableInDegree F d :=
  fun h ↦ L.not_productDegNSRefutable (ProductDegNSRefutable.of_nsRefutableInDegree h)

end CommRing

section StrongDuality

variable {V K : Type*} [Field K]

private noncomputable def degreeBoundedIdealSubmodule (F : List (MvPolynomial V K)) (d : ℕ) :
    Submodule K (MvPolynomial.restrictTotalDegree V K d) :=
  Submodule.span K
    { p : MvPolynomial.restrictTotalDegree V K d |
      ∃ f ∈ F, ∃ g : MvPolynomial V K, g * f = p.val }

private lemma one_mem_degreeBoundedIdealSubmodule_iff (F : List (MvPolynomial V K)) (d : ℕ) :
    (⟨1, (MvPolynomial.mem_restrictTotalDegree V d 1).mpr (by simp)⟩ :
      MvPolynomial.restrictTotalDegree V K d) ∈ degreeBoundedIdealSubmodule F d ↔
      ProductDegNSRefutable F d := by
  let oneElem : MvPolynomial.restrictTotalDegree V K d :=
    ⟨1, (MvPolynomial.mem_restrictTotalDegree V d 1).mpr (by simp)⟩
  refine ⟨fun hmem ↦ ?_, fun ⟨P, hP, hdeg⟩ ↦ ?_⟩
  · have hrep : ∀ p ∈ degreeBoundedIdealSubmodule F d,
        ∃ P : Fin F.length → MvPolynomial V K,
          (∑ i, F.get i * P i) = p.val ∧ ∀ i, (F.get i * P i).totalDegree ≤ d := by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro q ⟨f, hf, g, hgf⟩
        obtain ⟨i₀, hi₀⟩ := List.get_of_mem hf
        let P₀ : Fin F.length → MvPolynomial V K := Pi.single i₀ g
        refine ⟨P₀, ?_, fun i ↦ ?_⟩
        · rw [Finset.sum_eq_single i₀]
          · simp only [P₀, Pi.single_eq_same, hi₀, mul_comm f g, hgf]
          · intro i _ hne
            simp [P₀, Pi.single_eq_of_ne hne]
          · intro hmem'
            exact absurd (Finset.mem_univ i₀) hmem'
        · by_cases hi : i = i₀
          · subst hi
            simp only [P₀, Pi.single_eq_same, hi₀, mul_comm f g, hgf]
            exact (MvPolynomial.mem_restrictTotalDegree V d q.val).mp q.property
          · simp [P₀, Pi.single_eq_of_ne hi]
      · refine ⟨0, by simp, fun i ↦ by simp⟩
      · rintro _ _ _ _ ⟨P, hPsum, hPdeg⟩ ⟨Q, hQsum, hQdeg⟩
        refine ⟨fun i ↦ P i + Q i, ?_, fun i ↦ ?_⟩
        · simp only [mul_add, Finset.sum_add_distrib, hPsum, hQsum, Submodule.coe_add]
        · rw [mul_add]
          exact (totalDegree_add _ _).trans (max_le (hPdeg i) (hQdeg i))
      · rintro c _ _ ⟨P, hPsum, hPdeg⟩
        refine ⟨fun i ↦ c • P i, ?_, fun i ↦ ?_⟩
        · simp only [mul_smul_comm, ← Finset.smul_sum, hPsum, SetLike.val_smul]
        · rw [mul_smul_comm]
          exact (totalDegree_smul_le c _).trans (hPdeg i)
    obtain ⟨P, hPsum, hPdeg⟩ := hrep oneElem hmem
    exact ⟨P, hPsum, hPdeg⟩
  · have hmem_term : ∀ i : Fin F.length,
        (⟨F.get i * P i, (MvPolynomial.mem_restrictTotalDegree V d _).mpr (hdeg i)⟩ :
          MvPolynomial.restrictTotalDegree V K d) ∈ degreeBoundedIdealSubmodule F d := by
      intro i
      exact Submodule.subset_span ⟨F.get i, List.get_mem F i, P i, mul_comm (P i) (F.get i)⟩
    have hsum_mem :
        (∑ i : Fin F.length,
          (⟨F.get i * P i, (MvPolynomial.mem_restrictTotalDegree V d _).mpr (hdeg i)⟩ :
            MvPolynomial.restrictTotalDegree V K d)) ∈ degreeBoundedIdealSubmodule F d :=
      Submodule.sum_mem _ fun i _ ↦ hmem_term i
    have heq :
        (∑ i : Fin F.length,
          (⟨F.get i * P i, (MvPolynomial.mem_restrictTotalDegree V d _).mpr (hdeg i)⟩ :
            MvPolynomial.restrictTotalDegree V K d)) = oneElem := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact hP
    change oneElem ∈ degreeBoundedIdealSubmodule F d
    rw [← heq]
    exact hsum_mem

/-- **Strong `d`-Design Duality (product-degree form)**: over any field `K` and arbitrary
variable type `V`, a polynomial list `F` fails to be product-degree Nullstellensatz refutable
in degree `d` if and only if it admits a degree-`d` dual design over `K`. -/
theorem not_productDegNSRefutable_iff_nonempty_dualDesign
    (F : List (MvPolynomial V K)) (d : ℕ) :
    ¬ ProductDegNSRefutable F d ↔ Nonempty (DualDesign K F d) := by
  refine ⟨fun hnot ↦ ?_, fun ⟨L⟩ ↦ L.not_productDegNSRefutable⟩
  classical
  let M := MvPolynomial.restrictTotalDegree V K d
  let S := degreeBoundedIdealSubmodule (V := V) (K := K) F d
  let oneElem : M := ⟨1, (MvPolynomial.mem_restrictTotalDegree V d 1).mpr (by simp)⟩
  have honeNotMem : oneElem ∉ S :=
    fun hmem ↦ hnot ((one_mem_degreeBoundedIdealSubmodule_iff F d).mp hmem)
  have honeNeZero : oneElem ≠ 0 := by
    intro h0
    have h10 : (1 : MvPolynomial V K) = 0 := congrArg Subtype.val h0
    exact one_ne_zero h10
  let L₁ : Submodule K M := Submodule.span K {oneElem}
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (S ⊔ L₁)
  have hcompl : IsCompl L₁ (S ⊔ T) := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      refine eq_bot_iff.mpr fun x hx ↦ ?_
      obtain ⟨hxL, hxST⟩ := Submodule.mem_inf.mp hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxL
      obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp hxST
      have ht_mem : t ∈ (S ⊔ L₁) ⊓ T := by
        refine Submodule.mem_inf.mpr ⟨?_, ht⟩
        have hsub : c • oneElem - s = t := by rw [← hst]; abel
        rw [← hsub]
        exact Submodule.sub_mem _
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩))
          (Submodule.mem_sup_left hs)
      rw [hT.disjoint.eq_bot, Submodule.mem_bot] at ht_mem
      rw [ht_mem, add_zero] at hst
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        apply honeNotMem
        have h1s : oneElem = c⁻¹ • s := by
          rw [hst, smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [h1s]
        exact S.smul_mem c⁻¹ hs
    · rw [codisjoint_iff]
      calc
        L₁ ⊔ (S ⊔ T) = (S ⊔ L₁) ⊔ T := by
          rw [sup_comm L₁ (S ⊔ T), sup_assoc, sup_comm T L₁, ← sup_assoc]
        _ = ⊤ := hT.codisjoint.eq_top
  let proj : M →ₗ[K] L₁ := Submodule.projectionOnto L₁ (S ⊔ T) hcompl
  let iso : K ≃ₗ[K] L₁ := LinearEquiv.toSpanNonzeroSingleton K M oneElem honeNeZero
  let φ : M →ₗ[K] K := iso.symm.toLinearMap.comp proj
  refine ⟨⟨φ, ?_, ?_⟩⟩
  · change iso.symm (proj oneElem) = 1
    have honeL₁ : oneElem ∈ L₁ := Submodule.mem_span_singleton_self oneElem
    have hproj1 : proj oneElem = ⟨oneElem, honeL₁⟩ :=
      Submodule.projectionOnto_apply_left hcompl ⟨oneElem, honeL₁⟩
    rw [hproj1, iso.symm_apply_eq, LinearEquiv.toSpanNonzeroSingleton_apply]
    exact Subtype.ext (one_smul K oneElem).symm
  · intro f hf g hgf
    change iso.symm (proj ⟨g * f, _⟩) = 0
    have hmemS : (⟨g * f, (MvPolynomial.mem_restrictTotalDegree V d _).mpr hgf⟩ : M) ∈ S :=
      Submodule.subset_span ⟨f, hf, g, rfl⟩
    have hproj0 :
        proj ⟨g * f, (MvPolynomial.mem_restrictTotalDegree V d _).mpr hgf⟩ = 0 :=
      Submodule.projectionOnto_apply_right hcompl
        ⟨⟨g * f, (MvPolynomial.mem_restrictTotalDegree V d _).mpr hgf⟩,
          Submodule.mem_sup_left hmemS⟩
    rw [hproj0, map_zero]

/-- **Strong `d`-Design Duality (formal-degree form)**: over any field `K` and arbitrary
variable type `V`, `F` fails to admit a formal-degree Nullstellensatz refutation of degree
at most `d` if and only if `F` admits a degree-`d` dual design over `K`. -/
theorem not_nsRefutableInDegree_iff_nonempty_dualDesign
    (F : List (MvPolynomial V K)) (d : ℕ) :
    ¬ NS.RefutableInDegree F d ↔ Nonempty (DualDesign K F d) := by
  rw [← productDegNSRefutable_iff_nsRefutableInDegree]
  exact not_productDegNSRefutable_iff_nonempty_dualDesign F d

end StrongDuality

end DualDesigns

section PCRAndZMod

section PCR

/-- Product-degree Nullstellensatz soundness for the squarefree `PCR` encoding over any
nontrivial commutative ring. -/
theorem pcr_not_satisfiable_of_productDegNS {V R : Type*} [CommRing R] [Nontrivial R]
    [Fintype V] [DecidableEq V] {φ : CNF V} {d : ℕ}
    (h : ProductDegNSRefutable (φ.toPCRPolys R) d) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨p, hp, hne⟩ := h.exists_eval_ne_zero (Literal.toPolyAssignment R σ)
  exact hne ((CNF.eval_eq_true_iff_forall_eval_toPCRPolys_eq_zero φ σ).1 hσ p hp)

private lemma toPolyAssignment_eq_bitPoint {V R : Type*} [CommRing R] (σ : V → Bool) :
    Literal.toPolyAssignment R σ = Cslib.BitString.bitPoint (fun l ↦ Literal.eval σ l) := by
  funext ⟨v, b⟩
  cases b <;> cases h : σ v <;> simp [Literal.eval, Cslib.BitString.bitVal, h]

private lemma toPCRPolys_split_boolAxioms {V K : Type*} [CommRing K] [Fintype V] [DecidableEq V]
    (φ : CNF V) :
    φ.toPCRPolys K =
      (φ.map (fun c ↦ c.toPCRPoly K) ++ Finset.univ.toList.map PCR.complementAxiom) ++
        boolAxioms (Literal V) K :=
  (List.append_assoc _ _ _).symm

private lemma forall_not_isBoolSolution_pcr_base_iff {V K : Type*} [Field K] [Fintype V]
    [DecidableEq V] (φ : CNF V) :
    (∀ x : Literal V → Bool,
      ¬ IsBoolSolution
        (φ.map (fun c ↦ c.toPCRPoly K) ++ Finset.univ.toList.map PCR.complementAxiom) x) ↔
      ¬ φ.Satisfiable := by
  rw [← not_exists]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    rw [← isBoolSolution_append_boolAxioms, ← toPCRPolys_split_boolAxioms] at hx
    exact (CNF.exists_commonZero_toPCRPolys_iff (K := K) φ).mp ⟨Cslib.BitString.bitPoint x, hx⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun l ↦ Literal.eval σ l, fun p hp ↦ ?_⟩
    rw [← toPolyAssignment_eq_bitPoint]
    have hp' : p ∈ φ.toPCRPolys K := by
      rw [toPCRPolys_split_boolAxioms]
      exact List.mem_append_left _ hp
    exact (CNF.eval_eq_true_iff_forall_eval_toPCRPolys_eq_zero φ σ).mp hσ p hp'

private lemma totalDegree_mem_pcrBase_le {V K : Type*} [Field K] [Fintype V] [DecidableEq V]
    {φ : CNF V} {D : ℕ} (hφ : ∀ c ∈ φ, c.width ≤ D)
    {p : MvPolynomial (Literal V) K}
    (hp : p ∈ φ.map (fun c ↦ c.toPCRPoly K) ++ Finset.univ.toList.map PCR.complementAxiom) :
    p.totalDegree ≤ max D 2 := by
  rcases List.mem_append.mp hp with hclause | hcomp
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hclause
    exact (Clause.totalDegree_toPCRPoly_le c).trans ((hφ c hc).trans (le_max_left D 2))
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hcomp
    exact (PCR.totalDegree_complementAxiom_le v).trans (le_trans (by decide) (le_max_right D 2))

/-- **Nullstellensatz soundness and completeness for `PCR` over any field**: if every clause of
`φ` has width at most `D`, then `φ.toPCRPolys K` has a Nullstellensatz refutation of degree at most
`Fintype.card (Literal V) + max D 2` if and only if `φ` is unsatisfiable. -/
theorem pcr_ns_refutableInDegree_iff {V K : Type*} [Field K] [Fintype V] [DecidableEq V]
    {φ : CNF V} {D : ℕ} (hφ : ∀ c ∈ φ, c.width ≤ D) :
    NS.RefutableInDegree (φ.toPCRPolys K) (Fintype.card (Literal V) + max D 2) ↔
      ¬ φ.Satisfiable := by
  rw [toPCRPolys_split_boolAxioms,
    NS.refutableInDegree_iff (fun _ hp ↦ totalDegree_mem_pcrBase_le hφ hp),
    forall_not_isBoolSolution_pcr_base_iff]

/-- **PCR soundness and completeness over any field**: if every clause of `φ` has width at most
`D`, then `φ.toPCRPolys K` has a Polynomial Calculus refutation of degree at most
`Fintype.card (Literal V) + max D 2` if and only if `φ` is unsatisfiable. -/
theorem pcr_refutableInDegree_iff {V K : Type*} [Field K] [Fintype V] [DecidableEq V]
    {φ : CNF V} {D : ℕ} (hφ : ∀ c ∈ φ, c.width ≤ D) :
    PC.RefutableInDegree (φ.toPCRPolys K) (Fintype.card (Literal V) + max D 2) ↔
      ¬ φ.Satisfiable := by
  rw [toPCRPolys_split_boolAxioms,
    PC.refutableInDegree_iff (fun _ hp ↦ totalDegree_mem_pcrBase_le hφ hp),
    forall_not_isBoolSolution_pcr_base_iff]

/-- Over any field, `φ.toPCRPolys K` admits a Nullstellensatz refutation of some degree if and
only if `φ` is unsatisfiable. -/
theorem pcr_exists_ns_refutableInDegree_iff {V K : Type*} [Field K] [Fintype V] [DecidableEq V]
    (φ : CNF V) :
    (∃ d, NS.RefutableInDegree (φ.toPCRPolys K) d) ↔ ¬ φ.Satisfiable := by
  rw [toPCRPolys_split_boolAxioms, NS.exists_refutableInDegree_iff,
    forall_not_isBoolSolution_pcr_base_iff]

/-- Over any field, `φ.toPCRPolys K` admits a Polynomial Calculus refutation of some degree if
and only if `φ` is unsatisfiable. -/
theorem pcr_exists_refutableInDegree_iff {V K : Type*} [Field K] [Fintype V] [DecidableEq V]
    (φ : CNF V) :
    (∃ d, PC.RefutableInDegree (φ.toPCRPolys K) d) ↔ ¬ φ.Satisfiable := by
  rw [toPCRPolys_split_boolAxioms, PC.exists_refutableInDegree_iff,
    forall_not_isBoolSolution_pcr_base_iff]

end PCR

section ZModSpecializations

/-- Soundness of product-degree Nullstellensatz over `ZMod m` (`1 < m`) with Boolean axioms. -/
theorem ns_sound_zmod {V : Type*} [Fintype V] {m : ℕ} (hm : 1 < m)
    {F : List (MvPolynomial V (ZMod m))} {d : ℕ}
    (h : ProductDegNSRefutable (F ++ boolAxioms V (ZMod m)) d) (x : V → Bool) :
    ¬ IsBoolSolution F x := by
  have hnt : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (Nat.ne_of_gt hm)
  exact h.not_isBoolSolution x

/-- Over `ZMod m` (`1 < m`), a degree-`d` dual design rules out both product-degree and
formal-degree Nullstellensatz refutations of degree at most `d`. -/
theorem dualDesign_not_nsRefutable_zmod {V : Type*} {m : ℕ} (hm : 1 < m)
    {F : List (MvPolynomial V (ZMod m))} {d : ℕ} (L : DualDesign (ZMod m) F d) :
    ¬ ProductDegNSRefutable F d ∧ ¬ NS.RefutableInDegree F d := by
  have hnt : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (Nat.ne_of_gt hm)
  exact ⟨L.not_productDegNSRefutable, L.not_nsRefutableInDegree⟩

/-- Unified completeness over a prime field `ZMod p` for `NS`, `PC`/`PCR`, and dual `d`-designs
on the squarefree `PCR` encoding of any `CNF` formula with clause widths at most `D`. -/
theorem ns_pc_pcr_complete_zmod {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ} [Fact p.Prime]
    {φ : CNF V} {D : ℕ} (hφ : ∀ c ∈ φ, c.width ≤ D) :
    (NS.RefutableInDegree (φ.toPCRPolys (ZMod p)) (Fintype.card (Literal V) + max D 2) ↔
      ¬ φ.Satisfiable) ∧
    (PC.RefutableInDegree (φ.toPCRPolys (ZMod p)) (Fintype.card (Literal V) + max D 2) ↔
      ¬ φ.Satisfiable) ∧
    (Nonempty
        (DualDesign (ZMod p) (φ.toPCRPolys (ZMod p)) (Fintype.card (Literal V) + max D 2)) ↔
      φ.Satisfiable) := by
  refine ⟨pcr_ns_refutableInDegree_iff hφ, pcr_refutableInDegree_iff hφ, ?_⟩
  rw [← not_nsRefutableInDegree_iff_nonempty_dualDesign, pcr_ns_refutableInDegree_iff hφ, not_not]

end ZModSpecializations

end PCRAndZMod

section Witnesses

/-- Any polynomial `f` with a unique degree-`2` monomial of coefficient `1` satisfies
`(g * f).totalDegree ≤ 1 → g = 0` over any commutative ring (even with zero divisors). -/
private lemma eq_zero_of_totalDegree_mul_le_one_of_unique_top_deg2 {V R : Type*} [CommRing R]
    {f g : MvPolynomial V R} (m₀ : V →₀ ℕ) (hm₀_deg : m₀.degree = 2) (hm₀_coeff : f.coeff m₀ = 1)
    (hother : ∀ m ∈ f.support, m ≠ m₀ → m.degree < 2) (hdeg : (g * f).totalDegree ≤ 1) :
    g = 0 := by
  classical
  by_contra hg0
  have hsupp : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg0
  obtain ⟨m₁, hm₁_mem, hm₁_max⟩ := g.support.exists_max_image (fun m ↦ m.degree) hsupp
  have hcoeff : (g * f).coeff (m₁ + m₀) = g.coeff m₁ := by
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (m₁, m₀)]
    · simp only [hm₀_coeff, mul_one]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : a ∈ g.support
      · by_cases hb : b ∈ f.support
        · have ha_le : a.degree ≤ m₁.degree := hm₁_max a ha
          have hsum_deg : a.degree + b.degree = m₁.degree + 2 := by
            rw [← map_add, hab, map_add, hm₀_deg]
          have hb_ge : 2 ≤ b.degree := by omega
          have hb_eq : b = m₀ := by
            by_contra hb_ne
            have := hother b hb hb_ne
            omega
          have ha_eq : a = m₁ := add_right_cancel (hb_eq ▸ hab)
          exact absurd (Prod.ext ha_eq hb_eq) hne
        · rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]
    · intro hnot
      rw [Finset.mem_antidiagonal] at hnot
      exact absurd rfl hnot
  have hm₁_ne : g.coeff m₁ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₁_mem
  have hmem_prod : m₁ + m₀ ∈ (g * f).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact hm₁_ne
  have hle : (m₁ + m₀).degree ≤ (g * f).totalDegree := MvPolynomial.le_totalDegree hmem_prod
  rw [map_add, hm₀_deg] at hle
  omega

private noncomputable def zmod6System : List (MvPolynomial (Fin 2) (ZMod 6)) :=
  [X 0 + X 1 - 1, X 0 * X 1 - 1, boolAxiom 0, boolAxiom 1]

private lemma zmod6System_eval_sub_eq_zero (g : MvPolynomial (Fin 2) (ZMod 6)) :
    MvPolynomial.eval ![2, 5] (g * (X 0 + X 1 - 1)) = 0 := by
  have hlin : MvPolynomial.eval (![2, 5] : Fin 2 → ZMod 6) (X 0 + X 1 - 1) = 0 := by
    simp only [map_sub, map_add, eval_X, map_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    decide
  rw [map_mul, hlin, mul_zero]

private lemma zmod6System_prod_mul_eq_zero {g : MvPolynomial (Fin 2) (ZMod 6)}
    (h : (g * (X 0 * X 1 - 1)).totalDegree ≤ 1) : g = 0 := by
  let m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hm₀_deg : m₀.degree = 2 := by
    simp [m₀, map_add, Finsupp.degree_single]
  have hf_eq : (X 0 * X 1 - 1 : MvPolynomial (Fin 2) (ZMod 6)) =
      MvPolynomial.monomial m₀ 1 - MvPolynomial.monomial 0 1 := by
    simp [m₀, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_zero']
  have hm₀_coeff : (X 0 * X 1 - 1 : MvPolynomial (Fin 2) (ZMod 6)).coeff m₀ = 1 := by
    rw [hf_eq, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    have h0ne : (0 : Fin 2 →₀ ℕ) ≠ m₀ := fun h0 ↦ by
      have : (0 : ℕ) = 2 := by simpa [hm₀_deg] using congrArg Finsupp.degree h0
      omega
    rw [MvPolynomial.coeff_monomial, ite_eq_right h0ne, sub_zero]
  have hother : ∀ m ∈ (X 0 * X 1 - 1 : MvPolynomial (Fin 2) (ZMod 6)).support,
      m ≠ m₀ → m.degree < 2 := by
    intro m hm hne
    rw [hf_eq] at hm
    have hmem := Finset.mem_union.mp (MvPolynomial.support_sub (Fin 2) _ _ hm)
    rcases hmem with hm1 | hm2
    · exact absurd (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm1)) hne
    · have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm2)
      simp [hm0]
  exact eq_zero_of_totalDegree_mul_le_one_of_unique_top_deg2 m₀ hm₀_deg hm₀_coeff hother h

private lemma zmod6System_boolAxiom_mul_eq_zero (i : Fin 2) {g : MvPolynomial (Fin 2) (ZMod 6)}
    (h : (g * boolAxiom i).totalDegree ≤ 1) : g = 0 := by
  let m₀ : Fin 2 →₀ ℕ := Finsupp.single i 2
  have hm₀_deg : m₀.degree = 2 := by simp [m₀, Finsupp.degree_single]
  have hf_eq : (boolAxiom i : MvPolynomial (Fin 2) (ZMod 6)) =
      MvPolynomial.monomial m₀ 1 - MvPolynomial.monomial (Finsupp.single i 1) 1 := by
    rw [boolAxiom, pow_two, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      ← Finsupp.single_add]
  have hm₀_coeff : (boolAxiom i : MvPolynomial (Fin 2) (ZMod 6)).coeff m₀ = 1 := by
    rw [hf_eq, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    have h1ne : Finsupp.single i 1 ≠ m₀ := fun h1 ↦ by
      have : (1 : ℕ) = 2 := by
        simpa [hm₀_deg, Finsupp.degree_single] using congrArg Finsupp.degree h1
      omega
    rw [MvPolynomial.coeff_monomial, ite_eq_right h1ne, sub_zero]
  have hother : ∀ m ∈ (boolAxiom i : MvPolynomial (Fin 2) (ZMod 6)).support,
      m ≠ m₀ → m.degree < 2 := by
    intro m hm hne
    rw [hf_eq] at hm
    have hmem := Finset.mem_union.mp (MvPolynomial.support_sub (Fin 2) _ _ hm)
    rcases hmem with hm1 | hm2
    · exact absurd (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm1)) hne
    · have hm1 : m = Finsupp.single i 1 :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm2)
      simp [hm1, Finsupp.degree_single]
  exact eq_zero_of_totalDegree_mul_le_one_of_unique_top_deg2 m₀ hm₀_deg hm₀_coeff hother h

/-- Concrete non-degenerate degree-`1` dual design over `ZMod 6` (which has zero divisors)
constructed via `DualDesign.ofZModAddHom`, ruling out degree-`1` NS refutations. -/
private noncomputable def zmod6DegreeOneDualDesign : DualDesign (ZMod 6) zmod6System 1 :=
  DualDesign.ofZModAddHom
    ((MvPolynomial.aeval (![2, 5] : Fin 2 → ZMod 6)).toLinearMap.toAddMonoidHom.comp
      (MvPolynomial.restrictTotalDegree (Fin 2) (ZMod 6) 1).subtype.toAddMonoidHom)
    (by simp)
    (fun f hf g hgf ↦ by
      change MvPolynomial.eval (![2, 5] : Fin 2 → ZMod 6) (g * f) = 0
      simp only [zmod6System, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact zmod6System_eval_sub_eq_zero g
      · rw [zmod6System_prod_mul_eq_zero hgf, zero_mul, map_zero]
      · rw [zmod6System_boolAxiom_mul_eq_zero 0 hgf, zero_mul, map_zero]
      · rw [zmod6System_boolAxiom_mul_eq_zero 1 hgf, zero_mul, map_zero])

private theorem zmod6System_not_nsRefutable_one :
    ¬ ProductDegNSRefutable zmod6System 1 ∧ ¬ NS.RefutableInDegree zmod6System 1 :=
  dualDesign_not_nsRefutable_zmod (by decide) zmod6DegreeOneDualDesign

private theorem zmod6System_productDegNSRefutable_two :
    ProductDegNSRefutable zmod6System 2 := by
  have hlen : zmod6System.length = 4 := rfl
  let P : Fin zmod6System.length → MvPolynomial (Fin 2) (ZMod 6) := fun i ↦
    match i.val with
    | 0 => X 0
    | 1 => -1
    | 2 => -1
    | _ => 0
  have hget0 : zmod6System.get ⟨0, by simp [hlen]⟩ = X 0 + X 1 - 1 := rfl
  have hget1 : zmod6System.get ⟨1, by simp [hlen]⟩ = X 0 * X 1 - 1 := rfl
  have hget2 : zmod6System.get ⟨2, by simp [hlen]⟩ = boolAxiom 0 := rfl
  have hget3 : zmod6System.get ⟨3, by simp [hlen]⟩ = boolAxiom 1 := rfl
  refine ⟨P, ?_, fun i ↦ ?_⟩
  · change (∑ i : Fin zmod6System.length, zmod6System.get i * P i) = 1
    rw [← (finCongr hlen).symm.sum_comp, Fin.sum_univ_four]
    change zmod6System.get ⟨0, by simp [hlen]⟩ * X 0 +
      zmod6System.get ⟨1, by simp [hlen]⟩ * (-1) +
      zmod6System.get ⟨2, by simp [hlen]⟩ * (-1) +
      zmod6System.get ⟨3, by simp [hlen]⟩ * 0 = 1
    rw [hget0, hget1, hget2, hget3]
    simp only [boolAxiom]
    ring
  · have hi : i.val < 4 := hlen ▸ i.isLt
    have hX0 : (X 0 : MvPolynomial (Fin 2) (ZMod 6)).totalDegree ≤ 1 := by
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    have hX1 : (X 1 : MvPolynomial (Fin 2) (ZMod 6)).totalDegree ≤ 1 := by
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi3 | hi3
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi3 with hi2 | hi2
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hi1 | hi1
        · have hi0 : i = ⟨0, by simp [hlen]⟩ := Fin.ext (Nat.lt_one_iff.mp hi1)
          subst hi0
          rw [hget0]
          change ((X 0 + X 1 - 1) * X 0 : MvPolynomial (Fin 2) (ZMod 6)).totalDegree ≤ 2
          have h1 : (X 0 + X 1 - 1 : MvPolynomial (Fin 2) (ZMod 6)).totalDegree ≤ 1 :=
            (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le hX0 hX1))
              (by simp))
          exact (totalDegree_mul _ _).trans (Nat.add_le_add h1 hX0)
        · have hi1' : i = ⟨1, by simp [hlen]⟩ := Fin.ext hi1
          subst hi1'
          rw [hget1]
          change ((X 0 * X 1 - 1) * (-1) : MvPolynomial (Fin 2) (ZMod 6)).totalDegree ≤ 2
          rw [mul_neg, mul_one, totalDegree_neg]
          exact (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans
            (Nat.add_le_add hX0 hX1)) (by simp))
      · have hi2' : i = ⟨2, by simp [hlen]⟩ := Fin.ext hi2
        subst hi2'
        rw [hget2]
        change (boolAxiom (R := ZMod 6) (0 : Fin 2) * (-1)).totalDegree ≤ 2
        rw [mul_neg, mul_one, totalDegree_neg]
        exact totalDegree_boolAxiom_le 0
    · have hi3' : i = ⟨3, by simp [hlen]⟩ := Fin.ext hi3
      subst hi3'
      rw [hget3]
      change (boolAxiom (R := ZMod 6) (1 : Fin 2) * 0).totalDegree ≤ 2
      simp

private def unsatOneVarCNF : CNF (Fin 1) :=
  [[(0, true)], [(0, false)]]

private theorem unsatOneVarCNF_not_satisfiable : ¬ unsatOneVarCNF.Satisfiable := by
  rintro ⟨σ, hσ⟩
  cases h0 : σ 0 <;> simp [unsatOneVarCNF, CNF.eval, Clause.eval, Literal.eval, h0] at hσ

private theorem unsatOneVarCNF_pcr_refutable_zmod3 :
    PC.RefutableInDegree (unsatOneVarCNF.toPCRPolys (ZMod 3)) 4 := by
  have hwidth : ∀ c ∈ unsatOneVarCNF, c.width ≤ 1 := by
    intro c hc
    simp only [unsatOneVarCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [Clause.width]
  obtain ⟨_, hpc, _⟩ := ns_pc_pcr_complete_zmod (p := 3) hwidth
  have hcard : Fintype.card (Literal (Fin 1)) + max 1 2 = 4 := by
    simp [Literal]
  rw [← hcard]
  exact hpc.mpr unsatOneVarCNF_not_satisfiable

end Witnesses

end PaperLib.ProofComplexity
