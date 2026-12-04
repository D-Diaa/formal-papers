/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Fintype.Pi
public import TauCeti.FieldTheory.GaloisGroups.Symmetric.Basic
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import PaperLib.FieldTheory.Finite.IrreducibleCount
import TauCeti.FieldTheory.GaloisGroups.Orbits
import TauCeti.FieldTheory.GaloisGroups.Reduction
import TauCeti.RingTheory.Polynomial.FactorDegrees
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Generic Full Symmetric Galois Group of Monic Integer Polynomials

For any fixed degree `d ≥ 1`, almost all monic integer polynomials of degree `d` and height at
most `N` have full symmetric Galois group `S_d` over `ℚ` as `N → ∞` (van der Waerden's density
theorem). More precisely, let `monicIntBox d N` be the finite box of `(2 * N + 1) ^ d` monic
polynomials `f ∈ ℤ[X]` of degree `d` whose non-leading coefficients lie in `[-N, N]`, and let
`monicIntBoxFullSym d N` be the subset of polynomials in `monicIntBox d N` whose image in `ℚ[X]`
has full symmetric Galois group. This module proves unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) that
`((monicIntBoxFullSym d N).card : ℝ) / ((monicIntBox d N).card : ℝ) → 1` as `N → ∞`.

The proof combines Gauss's lower bound on monic irreducible polynomials over finite fields
(`PaperLib.FieldTheory.Finite.IrreducibleCount`), the Dedekind–Jordan reduction criterion
(`TauCeti.FieldTheory.GaloisGroups.Reduction`), and an elementary Chinese Remainder Theorem
box-counting sieve across finite sets of primes.

## Main definitions

* `PaperLib.Polynomial.monicIntBox`: the `Finset ℤ[X]` of monic degree-`d` polynomials with
  non-leading coefficients bounded in absolute value by `N`.
* `PaperLib.Polynomial.monicIntBoxFullSym`: the subset of `PaperLib.Polynomial.monicIntBox d N`
  whose rationalization in `ℚ[X]` satisfies `Polynomial.HasFullSymmetricGaloisGroup`.

## Main results

* `PaperLib.Polynomial.monicIntBox_def`, `PaperLib.Polynomial.mem_monicIntBox`,
  `PaperLib.Polynomial.card_monicIntBox`, `PaperLib.Polynomial.card_monicIntBox_pos`: defining
  formula, membership characterization, exact cardinality `(2 * N + 1) ^ d`, and positivity for
  `PaperLib.Polynomial.monicIntBox`.
* `PaperLib.Polynomial.mem_monicIntBoxFullSym`, `PaperLib.Polynomial.monicIntBoxFullSym_subset`,
  `PaperLib.Polynomial.monicIntBoxFullSym_one`: membership characterization, box inclusion, and
  the degree-one base case `monicIntBoxFullSym 1 N = monicIntBox 1 N`.
* `PaperLib.Polynomial.hasFullSymmetricGaloisGroup_iff_irreducible_and_bijective_galActionHom`:
  characterization of full symmetric Galois group for monic integer polynomials of degree `d ≥ 1`
  as irreducibility over `ℚ` together with bijectivity of the Galois action on complex roots.
* `PaperLib.Polynomial.tendsto_card_monicIntBoxFullSym_div`: van der Waerden's density-one
  theorem, showing that the proportion of polynomials in `monicIntBox d N` with full symmetric
  Galois group converges to `1` as `N → ∞`.

## References

* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics 84, Ch. 7, doi:10.1007/978-1-4757-2103-4, ISBN
  0-387-97329-X.
* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993] (1993), Graduate
  Texts in Mathematics 138, §6.3, doi:10.1007/978-3-662-02945-9.
* [J.-P. Serre, *Topics in Galois Theory*][serre-galois] (2008), Research Notes in Mathematics 1,
  §4.4, ISBN 978-1-56881-412-4, MR2363329.
* B. L. van der Waerden, *Die Seltenheit der reduziblen Gleichungen und der Gleichungen mit
  Affekt*, Monatsh. Math. Phys. 43 (1936), 133–147, doi:10.1007/bf01707594.

## Tags

Galois theory, symmetric group, monic integer polynomial, van der Waerden theorem,
Dedekind reduction, Chinese Remainder Theorem
-/

open Filter Polynomial Topology
open scoped Polynomial

namespace PaperLib.Polynomial

public section

attribute [local instance] Gal.splits_ℚ_ℂ

private lemma monicOfCoeff_injective {d : ℕ} :
    Function.Injective (TauCeti.Polynomial.monicOfCoeff (R := ℤ) (n := d)) :=
  fun _ _ h ↦ (TauCeti.Polynomial.monicOfCoeff_inj _ _).mp h

/-! ### Monic integer polynomial boxes -/

/-- The finite set of monic integer polynomials of degree `d` whose non-leading coefficients
lie in the symmetric interval `[-N, N]`. -/
noncomputable def monicIntBox (d N : ℕ) : Finset ℤ[X] :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)).image
    TauCeti.Polynomial.monicOfCoeff

/-- Definitional formula for `PaperLib.Polynomial.monicIntBox`. -/
theorem monicIntBox_def (d N : ℕ) :
    monicIntBox d N =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)).image
        TauCeti.Polynomial.monicOfCoeff := by
  rfl

/-- Membership characterization for `PaperLib.Polynomial.monicIntBox`. -/
theorem mem_monicIntBox {d N : ℕ} {f : ℤ[X]} :
    f ∈ monicIntBox d N ↔
      f.Monic ∧ f.natDegree = d ∧ ∀ i < d, |f.coeff i| ≤ (N : ℤ) := by
  rw [monicIntBox_def, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨TauCeti.Polynomial.monic_monicOfCoeff a,
      TauCeti.Polynomial.natDegree_monicOfCoeff a, fun i hi ↦ ?_⟩
    have hmem := (Fintype.mem_piFinset.mp ha) ⟨i, hi⟩
    rw [TauCeti.Polynomial.coeff_monicOfCoeff a ⟨i, hi⟩]
    rw [Finset.mem_Icc] at hmem
    exact abs_le.mpr hmem
  · rintro ⟨hmon, hdeg, hcoeff⟩
    refine ⟨fun i : Fin d ↦ f.coeff (i : ℕ), Fintype.mem_piFinset.mpr fun i ↦ ?_,
      TauCeti.Polynomial.monicOfCoeff_coeff hmon hdeg⟩
    rw [Finset.mem_Icc]
    exact abs_le.mp (hcoeff i.1 i.2)

/-- The cardinality of `monicIntBox d N` is `(2 * N + 1) ^ d`. -/
theorem card_monicIntBox (d N : ℕ) : (monicIntBox d N).card = (2 * N + 1) ^ d := by
  rw [monicIntBox_def, Finset.card_image_of_injective _ monicOfCoeff_injective,
    Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  omega

/-- Every monic integer polynomial box is nonempty. -/
theorem card_monicIntBox_pos (d N : ℕ) : 0 < (monicIntBox d N).card := by
  rw [card_monicIntBox]
  positivity

/-- The subset of `monicIntBox d N` consisting of polynomials whose image in `ℚ[X]` has full
symmetric Galois group. -/
noncomputable def monicIntBoxFullSym (d N : ℕ) : Finset ℤ[X] :=
  @Finset.filter ℤ[X]
    (fun f ↦ HasFullSymmetricGaloisGroup (f.map (Int.castRingHom ℚ)))
    (Classical.decPred _) (monicIntBox d N)

/-- Membership characterization for `PaperLib.Polynomial.monicIntBoxFullSym`. -/
theorem mem_monicIntBoxFullSym {d N : ℕ} {f : ℤ[X]} :
    f ∈ monicIntBoxFullSym d N ↔
      f ∈ monicIntBox d N ∧ HasFullSymmetricGaloisGroup (f.map (Int.castRingHom ℚ)) := by
  simp only [monicIntBoxFullSym, Finset.mem_filter]

/-- `monicIntBoxFullSym d N` is a subset of `monicIntBox d N`. -/
theorem monicIntBoxFullSym_subset (d N : ℕ) :
    monicIntBoxFullSym d N ⊆ monicIntBox d N :=
  fun _ hf ↦ (mem_monicIntBoxFullSym.mp hf).1

/-! ### Characterization and degree-one base case -/

/-- A monic integer polynomial of positive degree has full symmetric Galois group over `ℚ`
if and only if it is irreducible over `ℚ` and its Galois action on complex roots is bijective. -/
theorem hasFullSymmetricGaloisGroup_iff_irreducible_and_bijective_galActionHom
    {f : ℤ[X]} (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    HasFullSymmetricGaloisGroup (f.map (Int.castRingHom ℚ)) ↔
      Irreducible (f.map (Int.castRingHom ℚ)) ∧
        Function.Bijective (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ) := by
  set fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hfQ_deg : 0 < fQ.natDegree := by
    rw [hf.natDegree_map]
    omega
  constructor
  · intro h
    have hss := (hasFullSymmetricGaloisGroup_iff_separable_and_surjective_galActionHom ℂ).mp h
    refine ⟨?_, Gal.galActionHom_injective fQ ℂ, hss.2⟩
    have htrans : MulAction.IsPretransitive fQ.Gal (fQ.rootSet ℂ) := by
      classical
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨σ, hσ⟩ := hss.2 (Equiv.swap x y)
      exact ⟨σ, by change (Gal.galActionHom fQ ℂ σ) x = y; rw [hσ, Equiv.swap_apply_left]⟩
    exact (TauCeti.isPretransitive_iff_irreducible ℂ hss.1 hfQ_deg).mp htrans
  · rintro ⟨hirr, hbij⟩
    exact (hasFullSymmetricGaloisGroup_iff_separable_and_surjective_galActionHom ℂ).mpr
      ⟨hirr.separable, hbij.surjective⟩

/-- Every monic linear integer polynomial has full symmetric Galois group `S_1`. -/
theorem monicIntBoxFullSym_one (N : ℕ) :
    monicIntBoxFullSym 1 N = monicIntBox 1 N := by
  ext f
  simp only [mem_monicIntBoxFullSym, and_iff_left_iff_imp]
  intro hf
  obtain ⟨hmon, hdeg, -⟩ := mem_monicIntBox.mp hf
  set fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hfQ_deg : fQ.natDegree = 1 := by
    rw [hmon.natDegree_map, hdeg]
  have hirr : Irreducible fQ := irreducible_of_degree_eq_one
    ((degree_eq_iff_natDegree_eq_of_pos zero_lt_one).mpr hfQ_deg)
  rw [hasFullSymmetricGaloisGroup_iff_natCard_gal_eq_factorial_natDegree hirr.separable,
    hfQ_deg, Nat.factorial_one]
  have hdvd := natCard_gal_dvd_factorial_natDegree fQ
  rw [hfQ_deg, Nat.factorial_one] at hdvd
  exact Nat.dvd_one.mp hdvd

/-! ### Private auxiliary lemmas: CRT box counting -/

/-- The coordinate box `[-N, N]^d` of coefficient tuples in `Fin d → ℤ`. -/
private def coeffBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

private lemma card_filter_Icc_zmod_le {M : ℕ} (N : ℕ) (r : ZMod M) :
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun k : ℤ ↦ (k : ZMod M) = r).card ≤
      (2 * N + 1) / M + 1 := by
  let φ : ℤ → ℕ := fun k ↦ (k + (N : ℤ)).toNat / M
  have hmaps : ∀ k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun k : ℤ ↦ (k : ZMod M) = r,
      φ k ∈ Finset.range ((2 * N + 1) / M + 1) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    have hlt : (k + (N : ℤ)).toNat ≤ 2 * N + 1 := by omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt)
  have hinj : Set.InjOn φ
      (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun k : ℤ ↦ (k : ZMod M) = r) : Set ℤ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    have hcast : (((k₁ + (N : ℤ)).toNat : ℕ) : ZMod M) =
        (((k₂ + (N : ℤ)).toNat : ℕ) : ZMod M) := by
      have h1 : ((k₁ + (N : ℤ)).toNat : ℤ) = k₁ + (N : ℤ) := Int.toNat_of_nonneg (by omega)
      have h2 : ((k₂ + (N : ℤ)).toNat : ℤ) = k₂ + (N : ℤ) := Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast (R := ZMod M) (k₁ + (N : ℤ)).toNat,
        ← Int.cast_natCast (R := ZMod M) (k₂ + (N : ℤ)).toNat, h1, h2]
      push_cast
      rw [hk₁.2, hk₂.2]
    have hmod : (k₁ + (N : ℤ)).toNat % M = (k₂ + (N : ℤ)).toNat % M :=
      (ZMod.natCast_eq_natCast_iff' _ _ M).mp hcast
    have hdiv : (k₁ + (N : ℤ)).toNat / M = (k₂ + (N : ℤ)).toNat / M := heq
    have htoNat : (k₁ + (N : ℤ)).toNat = (k₂ + (N : ℤ)).toNat := by
      rw [← Nat.div_add_mod (k₁ + (N : ℤ)).toNat M, ← Nat.div_add_mod (k₂ + (N : ℤ)).toNat M,
        hdiv, hmod]
    omega
  calc ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun k : ℤ ↦ (k : ZMod M) = r).card
      ≤ (Finset.range ((2 * N + 1) / M + 1)).card :=
        Finset.card_le_card_of_injOn φ hmaps hinj
    _ = (2 * N + 1) / M + 1 := Finset.card_range _

private lemma card_filter_coeffBox_eq_le {M : ℕ} (d N : ℕ) (c : Fin d → ZMod M) :
    ((coeffBox d N).filter fun a ↦ (fun i ↦ (a i : ZMod M)) = c).card ≤
      ((2 * N + 1) / M + 1) ^ d := by
  have heq : (coeffBox d N).filter (fun a ↦ (fun i ↦ (a i : ZMod M)) = c) =
      Fintype.piFinset fun i : Fin d ↦
        (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun k : ℤ ↦ (k : ZMod M) = c i := by
    ext a
    simp only [coeffBox, Finset.mem_filter, Fintype.mem_piFinset, funext_iff, forall_and]
  rw [heq, Fintype.card_piFinset]
  calc ∏ i : Fin d,
          ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun k : ℤ ↦ (k : ZMod M) = c i).card
      ≤ ∏ _i : Fin d, ((2 * N + 1) / M + 1) :=
        Finset.prod_le_prod fun i _ ↦ card_filter_Icc_zmod_le N (c i)
    _ = ((2 * N + 1) / M + 1) ^ d := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_coeffBox_mem_le {M : ℕ} (d N : ℕ)
    (S : Finset (Fin d → ZMod M)) :
    ((coeffBox d N).filter fun a ↦ (fun i ↦ (a i : ZMod M)) ∈ S).card ≤
      S.card * ((2 * N + 1) / M + 1) ^ d := by
  have hsub : (coeffBox d N).filter (fun a ↦ (fun i ↦ (a i : ZMod M)) ∈ S) ⊆
      S.biUnion fun c ↦ (coeffBox d N).filter fun a ↦ (fun i ↦ (a i : ZMod M)) = c := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_biUnion]
    exact ⟨fun i ↦ (a i : ZMod M), ha.2, Finset.mem_filter.mpr ⟨ha.1, rfl⟩⟩
  calc ((coeffBox d N).filter fun a ↦ (fun i ↦ (a i : ZMod M)) ∈ S).card
      ≤ (S.biUnion fun c ↦
          (coeffBox d N).filter fun a ↦ (fun i ↦ (a i : ZMod M)) = c).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ c ∈ S, ((coeffBox d N).filter fun a ↦ (fun i ↦ (a i : ZMod M)) = c).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ S, ((2 * N + 1) / M + 1) ^ d :=
        Finset.sum_le_sum fun c _ ↦ card_filter_coeffBox_eq_le d N c
    _ = S.card * ((2 * N + 1) / M + 1) ^ d := by
        simp only [Finset.sum_const, smul_eq_mul]

private lemma crt_coeffBox_density_le {d : ℕ} (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (B : ∀ p : P, Finset (Fin d → ZMod p.1)) (N : ℕ) :
    (((coeffBox d N).filter fun a ↦ ∀ p : P, (fun i ↦ (a i : ZMod p.1)) ∈ B p).card : ℝ) /
        ((2 * N + 1 : ℝ) ^ d) ≤
      (∏ p : P, ((B p).card : ℝ) / ((p.1 : ℝ) ^ d)) *
        (1 + ((∏ p ∈ P, p : ℕ) : ℝ) / (2 * N + 1 : ℝ)) ^ d := by
  set M : ℕ := ∏ p : P, p.1
  have hMeq : M = ∏ p ∈ P, p := Finset.prod_coe_sort P id
  have hMpos : 0 < M := Finset.prod_pos fun p _ ↦ (hP p.1 p.2).pos
  have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hcop : Pairwise (Function.onFun Nat.Coprime fun p : P ↦ p.1) := by
    intro p q hpq
    have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
    exact (Nat.coprime_primes (hP p.1 p.2) (hP q.1 q.2)).mpr hne
  let e : ZMod M ≃+* ∀ p : P, ZMod p.1 := ZMod.prodEquivPi (fun p : P ↦ p.1) hcop
  let E : (Fin d → ZMod M) ≃ (∀ p : P, Fin d → ZMod p.1) :=
    { toFun := fun c p i ↦ e (c i) p
      invFun := fun b i ↦ e.symm fun p ↦ b p i
      left_inv := fun c ↦ by
        funext i
        exact e.symm_apply_apply (c i)
      right_inv := fun b ↦ by
        funext p i
        exact congrFun (e.apply_symm_apply fun q ↦ b q i) p }
  have hE_cast : ∀ (a : Fin d → ℤ) (p : P) (i : Fin d),
      E (fun j ↦ (a j : ZMod M)) p i = (a i : ZMod p.1) := by
    intro a p i
    change e (a i : ZMod M) p = (a i : ZMod p.1)
    rw [ZMod.prodEquivPi_apply]
    exact map_intCast (ZMod.castHom (Finset.dvd_prod_of_mem _ (Finset.mem_univ p)) (ZMod p.1)) _
  let S : Finset (Fin d → ZMod M) := (Fintype.piFinset B).map E.symm.toEmbedding
  have hS_card : S.card = ∏ p : P, (B p).card := by
    rw [Finset.card_map, Fintype.card_piFinset]
  have hfilter :
      (coeffBox d N).filter (fun a ↦ ∀ p : P, (fun i ↦ (a i : ZMod p.1)) ∈ B p) =
        (coeffBox d N).filter (fun a ↦ (fun i ↦ (a i : ZMod M)) ∈ S) := by
    ext a
    simp only [Finset.mem_filter, S, Finset.mem_map, Equiv.coe_toEmbedding, Fintype.mem_piFinset]
    constructor
    · rintro ⟨ha, hB⟩
      refine ⟨ha, fun p i ↦ (a i : ZMod p.1), hB, ?_⟩
      apply E.injective
      rw [E.apply_symm_apply]
      funext p i
      exact (hE_cast a p i).symm
    · rintro ⟨ha, b, hb, hab⟩
      refine ⟨ha, fun p ↦ ?_⟩
      have hEq : E (fun i ↦ (a i : ZMod M)) = b := by
        rw [← hab, E.apply_symm_apply]
      have hp : (fun i ↦ (a i : ZMod p.1)) = b p := by
        funext i
        rw [← hE_cast a p i, hEq]
      rw [hp]
      exact hb p
  have hcard_nat :
      ((coeffBox d N).filter fun a ↦ ∀ p : P, (fun i ↦ (a i : ZMod p.1)) ∈ B p).card ≤
        S.card * ((2 * N + 1) / M + 1) ^ d := by
    rw [hfilter]
    exact card_filter_coeffBox_mem_le d N S
  have hcard_real :
      (((coeffBox d N).filter fun a ↦ ∀ p : P, (fun i ↦ (a i : ZMod p.1)) ∈ B p).card : ℝ) ≤
        (S.card : ℝ) * (((2 * N + 1) / M + 1 : ℕ) : ℝ) ^ d := by
    exact_mod_cast hcard_nat
  have h2Npos : (0 : ℝ) < (2 * N + 1 : ℝ) := by positivity
  have hdiv_step :
      (((2 * N + 1) / M + 1 : ℕ) : ℝ) / (2 * N + 1 : ℝ) ≤
        (1 + (M : ℝ) / (2 * N + 1 : ℝ)) / (M : ℝ) := by
    have hnat : (((2 * N + 1) / M : ℕ) : ℝ) ≤ (2 * N + 1 : ℝ) / (M : ℝ) := by
      exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 2 * N + 1) (n := M)
    have h1 : (((2 * N + 1) / M + 1 : ℕ) : ℝ) ≤ (2 * N + 1 : ℝ) / (M : ℝ) + 1 := by
      push_cast
      linarith
    rw [div_le_div_iff₀ h2Npos hMreal]
    have h2 : (((2 * N + 1) / M + 1 : ℕ) : ℝ) * (M : ℝ) ≤
        ((2 * N + 1 : ℝ) / (M : ℝ) + 1) * (M : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hMreal.le
    have h3 : ((2 * N + 1 : ℝ) / (M : ℝ) + 1) * (M : ℝ) =
        (1 + (M : ℝ) / (2 * N + 1 : ℝ)) * (2 * N + 1 : ℝ) := by
      field_simp
    linarith
  have hpow_step :
      ((((2 * N + 1) / M + 1 : ℕ) : ℝ) / (2 * N + 1 : ℝ)) ^ d ≤
        ((1 + (M : ℝ) / (2 * N + 1 : ℝ)) / (M : ℝ)) ^ d :=
    pow_le_pow_left₀ (by positivity) hdiv_step d
  have hprod_eq :
      (S.card : ℝ) / (M : ℝ) ^ d = ∏ p : P, ((B p).card : ℝ) / ((p.1 : ℝ) ^ d) := by
    rw [hS_card]
    have hM_cast : (M : ℝ) = ∏ p : P, (p.1 : ℝ) := by
      simp only [M, Nat.cast_prod]
    rw [hM_cast, Finset.prod_div_distrib, ← Finset.prod_pow]
    push_cast
    rfl
  calc (((coeffBox d N).filter fun a ↦ ∀ p : P, (fun i ↦ (a i : ZMod p.1)) ∈ B p).card : ℝ) /
          ((2 * N + 1 : ℝ) ^ d)
      ≤ ((S.card : ℝ) * (((2 * N + 1) / M + 1 : ℕ) : ℝ) ^ d) / ((2 * N + 1 : ℝ) ^ d) :=
        div_le_div_of_nonneg_right hcard_real (by positivity)
    _ = (S.card : ℝ) * ((((2 * N + 1) / M + 1 : ℕ) : ℝ) / (2 * N + 1 : ℝ)) ^ d := by
        rw [mul_div_assoc, div_pow]
    _ ≤ (S.card : ℝ) * ((1 + (M : ℝ) / (2 * N + 1 : ℝ)) / (M : ℝ)) ^ d :=
        mul_le_mul_of_nonneg_left hpow_step (Nat.cast_nonneg _)
    _ = ((S.card : ℝ) / (M : ℝ) ^ d) * (1 + (M : ℝ) / (2 * N + 1 : ℝ)) ^ d := by
        rw [div_pow]
        ring
    _ = (∏ p : P, ((B p).card : ℝ) / ((p.1 : ℝ) ^ d)) *
          (1 + ((∏ p ∈ P, p : ℕ) : ℝ) / (2 * N + 1 : ℝ)) ^ d := by
        rw [hprod_eq, hMeq]

private lemma exists_finset_primes_ge (bound : ℕ) :
    ∀ r : ℕ, ∃ P : Finset ℕ, P.card = r ∧ ∀ p ∈ P, p.Prime ∧ bound ≤ p
  | 0 => ⟨∅, by simp only [Finset.card_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      and_self]⟩
  | r + 1 => by
      obtain ⟨P, hcard, hP⟩ := exists_finset_primes_ge bound r
      let m := max bound (P.sup id + 1)
      obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes m
      have hp_notMem : p ∉ P := by
        intro hmem
        have hle : p ≤ P.sup id := Finset.le_sup (f := id) hmem
        have hlt : P.sup id < p :=
          lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hmp)
        omega
      refine ⟨insert p P, by rw [Finset.card_insert_of_notMem hp_notMem, hcard], ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqP
      · exact ⟨hp, (le_max_left _ _).trans hmp⟩
      · exact hP q hqP

/-! ### Private auxiliary lemmas: local good residue classes modulo primes -/

private def coeffOf (d : ℕ) {R : Type*} [Semiring R] (g : R[X]) : Fin d → R :=
  fun i ↦ g.coeff (i : ℕ)

private lemma monicOfCoeff_coeffOf {d : ℕ} {R : Type*} [CommSemiring R] {g : R[X]}
    (hmon : g.Monic) (hdeg : g.natDegree = d) :
    TauCeti.Polynomial.monicOfCoeff (coeffOf d g) = g :=
  TauCeti.Polynomial.monicOfCoeff_coeff hmon hdeg

private lemma coeffOf_injOn_monic {d : ℕ} {R : Type*} [CommSemiring R]
    {S : Finset R[X]} (hS : ∀ g ∈ S, g.Monic ∧ g.natDegree = d) :
    Set.InjOn (coeffOf d) (S : Set R[X]) := by
  intro g₁ hg₁ g₂ hg₂ heq
  obtain ⟨hm₁, hd₁⟩ := hS g₁ hg₁
  obtain ⟨hm₂, hd₂⟩ := hS g₂ hg₂
  rw [← monicOfCoeff_coeffOf hm₁ hd₁, ← monicOfCoeff_coeffOf hm₂ hd₂, heq]

private lemma map_monicOfCoeff_eq_of_coeffOf_eq {d p : ℕ} {a : Fin d → ℤ} {g : (ZMod p)[X]}
    (hg_mon : g.Monic) (hg_deg : g.natDegree = d)
    (hga : coeffOf d g = fun i ↦ (a i : ZMod p)) :
    (TauCeti.Polynomial.monicOfCoeff a).map (Int.castRingHom (ZMod p)) = g := by
  rw [TauCeti.Polynomial.map_monicOfCoeff]
  change TauCeti.Polynomial.monicOfCoeff (fun i ↦ (a i : ZMod p)) = g
  rw [← hga, monicOfCoeff_coeffOf hg_mon hg_deg]

private lemma irreducible_eval_ne_zero_of_two_le_natDegree {K : Type*} [Field K]
    {g : K[X]} (hg : Irreducible g) (hdeg : 2 ≤ g.natDegree) (a : K) :
    g.eval a ≠ 0 := by
  intro heval
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr heval
  rcases hg.isUnit_or_isUnit hq with hu | hu
  · have hdeg1 : (X - C a).natDegree = 1 := natDegree_X_sub_C a
    have hdeg0 : (X - C a).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    omega
  · have hdegq : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have hg_deg : g.natDegree = 1 := by
      rw [hq, natDegree_mul (X_sub_C_ne_zero a) (hu.ne_zero), natDegree_X_sub_C, hdegq]
    omega

private lemma natDegree_prod_X_sub_C {K : Type*} [Field K] (S : Finset K) :
    (∏ a ∈ S, (X - C a : K[X])).natDegree = S.card := by
  rw [natDegree_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

private lemma separable_prod_X_sub_C {K : Type*} [Field K] (S : Finset K) :
    (∏ a ∈ S, (X - C a : K[X])).Separable := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.prod_empty, separable_one]
  | insert a S ha ih =>
      rw [Finset.prod_insert ha]
      refine (separable_X_sub_C (x := a)).mul ih ?_
      refine IsCoprime.prod_right fun b hb ↦ ?_
      have hne : a - b ≠ 0 := sub_ne_zero.mpr fun h ↦ ha (h ▸ hb)
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr hne)

/-- Good set 1: coefficient tuples of monic irreducible degree-`d` polynomials over `ZMod p`. -/
private noncomputable def goodIrred (d p : ℕ) [Fact p.Prime] : Finset (Fin d → ZMod p) :=
  (monicIrreduciblesFinset (ZMod p) d).image (coeffOf d)

/-- Good set 2: coefficient tuples of `(X - C a) * g` with `g` monic irreducible of
degree `d - 1`. -/
private noncomputable def goodLinearIrred (d p : ℕ) [Fact p.Prime] : Finset (Fin d → ZMod p) :=
  ((Finset.univ : Finset (ZMod p)) ×ˢ monicIrreduciblesFinset (ZMod p) (d - 1)).image
    fun ag ↦ coeffOf d ((X - C ag.1) * ag.2)

/-- Good set 3: coefficient tuples of `q * ∏ a ∈ S, (X - C a)` with `q` monic irreducible
quadratic and `S` a `(d - 2)`-element subset of `ZMod p`. -/
private noncomputable def goodQuadSplit (d p : ℕ) [Fact p.Prime] : Finset (Fin d → ZMod p) :=
  (monicIrreduciblesFinset (ZMod p) 2 ×ˢ
      (Finset.univ : Finset (ZMod p)).powersetCard (d - 2)).image
    fun qS ↦ coeffOf d (qS.1 * ∏ a ∈ qS.2, (X - C a))

private lemma pow_le_const_mul_card_goodIrred {d p : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    p ^ d ≤ (2 ^ d * d.factorial) * (goodIrred d p).card := by
  have hcard : (goodIrred d p).card = monicIrreducibleCount (ZMod p) d := by
    rw [goodIrred, Finset.card_image_of_injOn, card_monicIrreduciblesFinset]
    exact coeffOf_injOn_monic fun g hg ↦
      ⟨(mem_monicIrreduciblesFinset.mp hg).1, (mem_monicIrreduciblesFinset.mp hg).2.2⟩
  rw [hcard]
  have h1 := natCard_pow_le_two_mul_monicIrreducibleCount (K := ZMod p) (by omega : 0 < d)
  rw [Nat.card_eq_fintype_card, ZMod.card] at h1
  have hconst : 2 * d ≤ 2 ^ d * d.factorial := by
    have h2 : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    have hfac : d ≤ d.factorial := Nat.self_le_factorial d
    exact Nat.mul_le_mul h2 hfac
  calc p ^ d ≤ 2 * d * monicIrreducibleCount (ZMod p) d := h1
    _ ≤ (2 ^ d * d.factorial) * monicIrreducibleCount (ZMod p) d :=
        Nat.mul_le_mul_right _ hconst

private lemma pow_le_const_mul_card_goodLinearIrred {d p : ℕ} [Fact p.Prime] (hd : 3 ≤ d) :
    p ^ d ≤ (2 ^ d * d.factorial) * (goodLinearIrred d p).card := by
  have hinj : Set.InjOn (fun ag : ZMod p × (ZMod p)[X] ↦ coeffOf d ((X - C ag.1) * ag.2))
      ↑((Finset.univ : Finset (ZMod p)) ×ˢ monicIrreduciblesFinset (ZMod p) (d - 1)) := by
    rintro ⟨a₁, g₁⟩ h₁ ⟨a₂, g₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      mem_monicIrreduciblesFinset] at h₁ h₂
    have hm₁ : ((X - C a₁) * g₁).Monic := (monic_X_sub_C a₁).mul h₁.1
    have hm₂ : ((X - C a₂) * g₂).Monic := (monic_X_sub_C a₂).mul h₂.1
    have hd₁ : ((X - C a₁) * g₁).natDegree = d := by
      rw [Polynomial.natDegree_mul (X_sub_C_ne_zero a₁) h₁.1.ne_zero, natDegree_X_sub_C, h₁.2.2]
      omega
    have hd₂ : ((X - C a₂) * g₂).natDegree = d := by
      rw [Polynomial.natDegree_mul (X_sub_C_ne_zero a₂) h₂.1.ne_zero, natDegree_X_sub_C, h₂.2.2]
      omega
    have hpoly : (X - C a₁) * g₁ = (X - C a₂) * g₂ := by
      change coeffOf d ((X - C a₁) * g₁) = coeffOf d ((X - C a₂) * g₂) at heq
      rw [← monicOfCoeff_coeffOf hm₁ hd₁, ← monicOfCoeff_coeffOf hm₂ hd₂, heq]
    have heval := congrArg (eval a₁) hpoly
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at heval
    have hg₂_ne : g₂.eval a₁ ≠ 0 :=
      irreducible_eval_ne_zero_of_two_le_natDegree h₂.2.1 (by omega) a₁
    have ha : a₁ = a₂ := sub_eq_zero.mp ((mul_eq_zero.mp heval.symm).resolve_right hg₂_ne)
    subst ha
    have hg : g₁ = g₂ := mul_left_cancel₀ (X_sub_C_ne_zero a₁) hpoly
    exact Prod.ext rfl hg
  have hcard : (goodLinearIrred d p).card = p * monicIrreducibleCount (ZMod p) (d - 1) := by
    rw [goodLinearIrred, Finset.card_image_of_injOn hinj, Finset.card_product,
      Finset.card_univ, ZMod.card, card_monicIrreduciblesFinset]
  rw [hcard]
  have h1 := natCard_pow_le_two_mul_monicIrreducibleCount (K := ZMod p) (by omega : 0 < d - 1)
  rw [Nat.card_eq_fintype_card, ZMod.card] at h1
  have hconst : 2 * (d - 1) ≤ 2 ^ d * d.factorial := by
    have h2 : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    have hfac : d - 1 ≤ d.factorial := (Nat.sub_le d 1).trans (Nat.self_le_factorial d)
    exact Nat.mul_le_mul h2 hfac
  have hp_pow : p ^ d = p * p ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  calc p ^ d = p * p ^ (d - 1) := hp_pow
    _ ≤ p * (2 * (d - 1) * monicIrreducibleCount (ZMod p) (d - 1)) :=
        Nat.mul_le_mul_left p h1
    _ = 2 * (d - 1) * (p * monicIrreducibleCount (ZMod p) (d - 1)) := by ring
    _ ≤ (2 ^ d * d.factorial) * (p * monicIrreducibleCount (ZMod p) (d - 1)) :=
        Nat.mul_le_mul_right _ hconst

private lemma pow_le_const_mul_card_goodQuadSplit {d p : ℕ} [Fact p.Prime]
    (hd : 3 ≤ d) (hp : 2 * d ≤ p) :
    p ^ d ≤ (2 ^ d * d.factorial) * (goodQuadSplit d p).card := by
  have hinj : Set.InjOn
      (fun qS : (ZMod p)[X] × Finset (ZMod p) ↦ coeffOf d (qS.1 * ∏ a ∈ qS.2, (X - C a)))
      ↑(monicIrreduciblesFinset (ZMod p) 2 ×ˢ
          (Finset.univ : Finset (ZMod p)).powersetCard (d - 2)) := by
    rintro ⟨q₁, S₁⟩ h₁ ⟨q₂, S₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, mem_monicIrreduciblesFinset,
      Finset.mem_powersetCard, Finset.subset_univ, true_and] at h₁ h₂
    have hm₁ : (q₁ * ∏ a ∈ S₁, (X - C a)).Monic :=
      h₁.1.1.mul (monic_prod_X_sub_C (fun a ↦ a) S₁)
    have hm₂ : (q₂ * ∏ a ∈ S₂, (X - C a)).Monic :=
      h₂.1.1.mul (monic_prod_X_sub_C (fun a ↦ a) S₂)
    have hd₁ : (q₁ * ∏ a ∈ S₁, (X - C a)).natDegree = d := by
      rw [Polynomial.natDegree_mul h₁.1.1.ne_zero
          (monic_prod_X_sub_C (fun a ↦ a) S₁).ne_zero,
        h₁.1.2.2, natDegree_prod_X_sub_C, h₁.2]
      omega
    have hd₂ : (q₂ * ∏ a ∈ S₂, (X - C a)).natDegree = d := by
      rw [Polynomial.natDegree_mul h₂.1.1.ne_zero
          (monic_prod_X_sub_C (fun a ↦ a) S₂).ne_zero,
        h₂.1.2.2, natDegree_prod_X_sub_C, h₂.2]
      omega
    have hpoly : q₁ * ∏ a ∈ S₁, (X - C a) = q₂ * ∏ a ∈ S₂, (X - C a) := by
      change coeffOf d (q₁ * ∏ a ∈ S₁, (X - C a)) = coeffOf d (q₂ * ∏ a ∈ S₂, (X - C a)) at heq
      rw [← monicOfCoeff_coeffOf hm₁ hd₁, ← monicOfCoeff_coeffOf hm₂ hd₂, heq]
    have hS : S₁ = S₂ := by
      ext x
      have hq₁ : q₁.eval x ≠ 0 :=
        irreducible_eval_ne_zero_of_two_le_natDegree h₁.1.2.1 (by omega) x
      have hq₂ : q₂.eval x ≠ 0 :=
        irreducible_eval_ne_zero_of_two_le_natDegree h₂.1.2.1 (by omega) x
      have heval := congrArg (eval x) hpoly
      simp only [eval_mul, eval_prod, eval_sub, eval_X, eval_C] at heval
      constructor
      · intro hx
        have hzero : (∏ a ∈ S₁, (x - a)) = 0 :=
          Finset.prod_eq_zero hx (sub_self x)
        rw [hzero, mul_zero] at heval
        have hzero₂ : (∏ a ∈ S₂, (x - a)) = 0 := (mul_eq_zero.mp heval.symm).resolve_left hq₂
        obtain ⟨a, haS₂, hxa⟩ := Finset.prod_eq_zero_iff.mp hzero₂
        rwa [sub_eq_zero.mp hxa]
      · intro hx
        have hzero : (∏ a ∈ S₂, (x - a)) = 0 :=
          Finset.prod_eq_zero hx (sub_self x)
        rw [hzero, mul_zero] at heval
        have hzero₁ : (∏ a ∈ S₁, (x - a)) = 0 := (mul_eq_zero.mp heval).resolve_left hq₁
        obtain ⟨a, haS₁, hxa⟩ := Finset.prod_eq_zero_iff.mp hzero₁
        rwa [sub_eq_zero.mp hxa]
    subst hS
    have hq : q₁ = q₂ := mul_right_cancel₀ (monic_prod_X_sub_C id S₁).ne_zero hpoly
    exact Prod.ext hq rfl
  have hcard :
      (goodQuadSplit d p).card = monicIrreducibleCount (ZMod p) 2 * p.choose (d - 2) := by
    rw [goodQuadSplit, Finset.card_image_of_injOn hinj, Finset.card_product,
      card_monicIrreduciblesFinset, Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  have h2q : 2 * monicIrreducibleCount (ZMod p) 2 = p * (p - 1) := by
    have h := two_mul_monicIrreducibleCount_two (K := ZMod p)
    rw [Nat.card_eq_fintype_card, ZMod.card] at h
    rw [h, sq, ← Nat.mul_sub_one]
  have hdesc : (d - 2).factorial * p.choose (d - 2) = p.descFactorial (d - 2) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  have hmul :
      2 * (d - 2).factorial * (goodQuadSplit d p).card = p * (p - 1) * p.descFactorial (d - 2) := by
    rw [hcard]
    calc 2 * (d - 2).factorial * (monicIrreducibleCount (ZMod p) 2 * p.choose (d - 2))
        = (2 * monicIrreducibleCount (ZMod p) 2) * ((d - 2).factorial * p.choose (d - 2)) := by
          ring
      _ = p * (p - 1) * p.descFactorial (d - 2) := by rw [h2q, hdesc]
  have hp2 : p ^ 2 ≤ 2 * (p * (p - 1)) := by
    have h2le : p ≤ 2 * (p - 1) := by omega
    calc p ^ 2 = p * p := sq p
      _ ≤ p * (2 * (p - 1)) := Nat.mul_le_mul_left p h2le
      _ = 2 * (p * (p - 1)) := by ring
  have hdesc_bound : p ^ (d - 2) ≤ 2 ^ (d - 2) * p.descFactorial (d - 2) := by
    rw [Nat.descFactorial_eq_prod_range]
    calc p ^ (d - 2) = ∏ _i ∈ Finset.range (d - 2), p := by
          simp only [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range (d - 2), (2 * (p - i)) := by
          refine Finset.prod_le_prod fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          omega
      _ = 2 ^ (d - 2) * ∏ i ∈ Finset.range (d - 2), (p - i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hfac_le : (d - 2).factorial ≤ d.factorial := Nat.factorial_le (by omega)
  have hpow_d : p ^ d = p ^ 2 * p ^ (d - 2) := by
    rw [← pow_add]
    congr 1
    omega
  have h2pow : 2 ^ d = 2 ^ (d - 2) * 2 * 2 := by
    have : d = (d - 2) + 1 + 1 := by omega
    conv_lhs => rw [this, pow_succ, pow_succ]
  calc p ^ d = p ^ 2 * p ^ (d - 2) := hpow_d
    _ ≤ (2 * (p * (p - 1))) * (2 ^ (d - 2) * p.descFactorial (d - 2)) :=
        Nat.mul_le_mul hp2 hdesc_bound
    _ = 2 ^ (d - 2) * 2 * (p * (p - 1) * p.descFactorial (d - 2)) := by ring
    _ = 2 ^ (d - 2) * 2 * (2 * (d - 2).factorial * (goodQuadSplit d p).card) := by rw [hmul]
    _ = 2 ^ d * (d - 2).factorial * (goodQuadSplit d p).card := by
        rw [h2pow]
        ring
    _ ≤ (2 ^ d * d.factorial) * (goodQuadSplit d p).card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfac_le)

private lemma compl_card_div_le_one_sub {d p : ℕ} [Fact p.Prime]
    {G : Finset (Fin d → ZMod p)} (hG : p ^ d ≤ (2 ^ d * d.factorial) * G.card) :
    ((Gᶜ.card : ℝ) / ((p : ℝ) ^ d)) ≤ 1 - 1 / ((2 ^ d * d.factorial : ℕ) : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ d := by
    have : 0 < p := (Fact.out : p.Prime).pos
    positivity
  have hC_pos : (0 : ℝ) < ((2 ^ d * d.factorial : ℕ) : ℝ) := by
    have : 0 < 2 ^ d * d.factorial := Nat.mul_pos (by positivity) (Nat.factorial_pos d)
    exact Nat.cast_pos.mpr this
  have hcompl : (Gᶜ.card : ℝ) = (p : ℝ) ^ d - (G.card : ℝ) := by
    have hadd : Gᶜ.card + G.card = p ^ d := by
      rw [Finset.card_compl_add_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have haddR : (Gᶜ.card : ℝ) + (G.card : ℝ) = (p : ℝ) ^ d := by exact_mod_cast hadd
    linarith
  have hG_real : (p : ℝ) ^ d ≤ ((2 ^ d * d.factorial : ℕ) : ℝ) * (G.card : ℝ) := by
    exact_mod_cast hG
  have hG_div : 1 / ((2 ^ d * d.factorial : ℕ) : ℝ) ≤ (G.card : ℝ) / ((p : ℝ) ^ d) := by
    rw [div_le_div_iff₀ hC_pos hp_pos]
    linarith
  rw [hcompl, sub_div, div_self hp_pos.ne']
  linarith

/-! ### Private auxiliary lemmas: deducing full symmetric Galois group from reductions -/

private lemma irreducible_map_rat_of_mem_goodIrred {d p : ℕ} [Fact p.Prime] {a : Fin d → ℤ}
    (ha : (fun i ↦ (a i : ZMod p)) ∈ goodIrred d p) :
    Irreducible ((TauCeti.Polynomial.monicOfCoeff a).map (Int.castRingHom ℚ)) := by
  set f : ℤ[X] := TauCeti.Polynomial.monicOfCoeff a
  have hf : f.Monic := TauCeti.Polynomial.monic_monicOfCoeff a
  rw [goodIrred, Finset.mem_image] at ha
  obtain ⟨g, hg, hga⟩ := ha
  obtain ⟨hg_mon, hg_irr, hg_deg⟩ := mem_monicIrreduciblesFinset.mp hg
  have hmap : f.map (Int.castRingHom (ZMod p)) = g :=
    map_monicOfCoeff_eq_of_coeffOf_eq hg_mon hg_deg hga
  have hirr_int : Irreducible f := by
    rw [← hmap] at hg_irr
    exact Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) f hf hg_irr
  exact (hf.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirr_int

private lemma hasFullSymmetricGaloisGroup_two_of_mem_goodIrred {p : ℕ} [Fact p.Prime]
    {a : Fin 2 → ℤ} (ha : (fun i ↦ (a i : ZMod p)) ∈ goodIrred 2 p) :
    HasFullSymmetricGaloisGroup
      ((TauCeti.Polynomial.monicOfCoeff a).map (Int.castRingHom ℚ)) := by
  set f : ℤ[X] := TauCeti.Polynomial.monicOfCoeff a
  set fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hf : f.Monic := TauCeti.Polynomial.monic_monicOfCoeff a
  have hf_deg : f.natDegree = 2 := TauCeti.Polynomial.natDegree_monicOfCoeff a
  have hirrQ : Irreducible fQ := irreducible_map_rat_of_mem_goodIrred ha
  rw [goodIrred, Finset.mem_image] at ha
  obtain ⟨g, hg, hga⟩ := ha
  obtain ⟨hg_mon, hg_irr, hg_deg⟩ := mem_monicIrreduciblesFinset.mp hg
  have hmap : f.map (Int.castRingHom (ZMod p)) = g :=
    map_monicOfCoeff_eq_of_coeffOf_eq hg_mon hg_deg hga
  have hsep_p : (f.map (Int.castRingHom (ZMod p))).Separable := by
    rw [hmap, PerfectField.separable_iff_squarefree]
    exact hg_irr.squarefree
  have hdiscr : ¬ (p : ℤ) ∣ f.discr := (hf.separable_map_zmod_iff_not_dvd_discr p).mp hsep_p
  have hfdeg : f.factorDegrees p = {2} := by
    rw [← hf_deg, hf.factorDegrees_eq_singleton_iff_irreducible p, hmap]
    exact hg_irr
  have hdvd1 : 2 ∣ Nat.card fQ.Gal := by
    have h := TauCeti.lcm_factorDegrees_dvd_natCard_gal hf p hdiscr
    rw [hfdeg] at h
    simpa only [Multiset.lcm_singleton, normalize_eq] using h
  have hdvd2 : Nat.card fQ.Gal ∣ 2 := by
    have h := natCard_gal_dvd_factorial_natDegree fQ
    rw [hf.natDegree_map, hf_deg, Nat.factorial_two] at h
    exact h
  rw [hasFullSymmetricGaloisGroup_iff_natCard_gal_eq_factorial_natDegree hirrQ.separable,
    hf.natDegree_map, hf_deg]
  exact Nat.dvd_antisymm hdvd2 hdvd1

private lemma factorDegrees_of_mem_goodLinearIrred {d p : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {a : Fin d → ℤ} (hmem : (fun i ↦ (a i : ZMod p)) ∈ goodLinearIrred d p) :
    (TauCeti.Polynomial.monicOfCoeff a).factorDegrees p =
      {1, (TauCeti.Polynomial.monicOfCoeff a).natDegree - 1} := by
  set f : ℤ[X] := TauCeti.Polynomial.monicOfCoeff a
  have hf_deg : f.natDegree = d := TauCeti.Polynomial.natDegree_monicOfCoeff a
  rw [goodLinearIrred, Finset.mem_image] at hmem
  obtain ⟨⟨r, g⟩, hg, hga⟩ := hmem
  simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_monicIrreduciblesFinset] at hg
  have hm : ((X - C r) * g).Monic := (monic_X_sub_C r).mul hg.1
  have hdeg : ((X - C r) * g).natDegree = d := by
    rw [(monic_X_sub_C r).natDegree_mul' hg.1.ne_zero, natDegree_X_sub_C, hg.2.2]
    omega
  have hmap : f.map (Int.castRingHom (ZMod p)) = (X - C r) * g :=
    map_monicOfCoeff_eq_of_coeffOf_eq hm hdeg hga
  have hprod :
      f.map (Int.castRingHom (ZMod p)) =
        ((X - C r : (ZMod p)[X]) ::ₘ ({g} : Multiset (ZMod p)[X])).prod := by
    rw [hmap, Multiset.prod_cons, Multiset.prod_singleton]
  have hirr_s :
      ∀ q ∈ ((X - C r : (ZMod p)[X]) ::ₘ ({g} : Multiset (ZMod p)[X])), Irreducible q := by
    intro q hq
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact irreducible_X_sub_C r
    · exact hg.2.1
  rw [factorDegrees_eq_map_natDegree_of_map_eq_prod hirr_s hprod]
  simp only [Multiset.map_cons, natDegree_X_sub_C, Multiset.map_singleton, hg.2.2, hf_deg,
    Multiset.insert_eq_cons]

private lemma not_dvd_discr_and_factorDegrees_of_mem_goodQuadSplit {d p : ℕ} [Fact p.Prime]
    (hd : 3 ≤ d) {a : Fin d → ℤ}
    (hmem : (fun i ↦ (a i : ZMod p)) ∈ goodQuadSplit d p) :
    ¬ (p : ℤ) ∣ (TauCeti.Polynomial.monicOfCoeff a).discr ∧
      ((TauCeti.Polynomial.monicOfCoeff a).factorDegrees p).count 2 = 1 ∧
      ∀ k ∈ (TauCeti.Polynomial.monicOfCoeff a).factorDegrees p, k ≠ 2 → Odd k := by
  set f : ℤ[X] := TauCeti.Polynomial.monicOfCoeff a
  have hf : f.Monic := TauCeti.Polynomial.monic_monicOfCoeff a
  rw [goodQuadSplit, Finset.mem_image] at hmem
  obtain ⟨⟨q, S⟩, hqS, hga⟩ := hmem
  simp only [Finset.mem_product, mem_monicIrreduciblesFinset, Finset.mem_powersetCard,
    Finset.subset_univ, true_and] at hqS
  have hm : (q * ∏ x ∈ S, (X - C x)).Monic :=
    hqS.1.1.mul (monic_prod_X_sub_C (fun x ↦ x) S)
  have hdeg : (q * ∏ x ∈ S, (X - C x)).natDegree = d := by
    rw [hqS.1.1.natDegree_mul' (monic_prod_X_sub_C (fun x ↦ x) S).ne_zero, hqS.1.2.2,
      natDegree_prod_X_sub_C, hqS.2]
    omega
  have hmap : f.map (Int.castRingHom (ZMod p)) = q * ∏ x ∈ S, (X - C x) :=
    map_monicOfCoeff_eq_of_coeffOf_eq hm hdeg hga
  have hsep : (f.map (Int.castRingHom (ZMod p))).Separable := by
    rw [hmap]
    have hq_sep : q.Separable := (PerfectField.separable_iff_squarefree).mpr hqS.1.2.1.squarefree
    have hcop : IsCoprime q (∏ x ∈ S, (X - C x)) := by
      refine IsCoprime.prod_right fun x _ ↦ ?_
      have hne : q.eval x ≠ 0 :=
        irreducible_eval_ne_zero_of_two_le_natDegree hqS.1.2.1 (by omega) x
      exact (isCoprime_X_sub_C_of_isUnit_eval (isUnit_iff_ne_zero.mpr hne)).symm
    exact hq_sep.mul (separable_prod_X_sub_C S) hcop
  have hdiscr : ¬ (p : ℤ) ∣ f.discr := (hf.separable_map_zmod_iff_not_dvd_discr p).mp hsep
  let s : Multiset (ZMod p)[X] := q ::ₘ S.val.map fun x ↦ X - C x
  have hprod : f.map (Int.castRingHom (ZMod p)) = s.prod := by
    rw [hmap, Multiset.prod_cons, Finset.prod_eq_multiset_prod]
  have hirr_s : ∀ g ∈ s, Irreducible g := by
    intro g hg
    simp only [s, Multiset.mem_cons, Multiset.mem_map] at hg
    rcases hg with rfl | ⟨x, _, rfl⟩
    · exact hqS.1.2.1
    · exact irreducible_X_sub_C x
  have hfdeg : f.factorDegrees p = 2 ::ₘ Multiset.replicate (d - 2) 1 := by
    rw [factorDegrees_eq_map_natDegree_of_map_eq_prod hirr_s hprod]
    simp only [s, Multiset.map_cons, hqS.1.2.2, Multiset.map_map]
    congr 1
    have hfun : (Polynomial.natDegree ∘ fun x : ZMod p ↦ X - C x) = fun _ ↦ 1 := by
      funext x
      simp only [Function.comp_apply, natDegree_X_sub_C]
    rw [hfun, Multiset.map_const', Finset.card_val, hqS.2]
  refine ⟨hdiscr, ?_, ?_⟩
  · rw [hfdeg, Multiset.count_cons_self, Multiset.count_replicate]
    simp only [OfNat.one_ne_ofNat, ↓reduceIte]
  · intro k hk hkne
    rw [hfdeg, Multiset.mem_cons] at hk
    rcases hk with rfl | hk
    · exact absurd rfl hkne
    · rw [(Multiset.mem_replicate.mp hk).2]
      exact odd_one

private lemma hasFullSymmetricGaloisGroup_of_three_primes {d : ℕ} (hd : 3 ≤ d)
    {a : Fin d → ℤ}
    {p₁ p₂ p₃ : ℕ} [Fact p₁.Prime] [Fact p₂.Prime] [Fact p₃.Prime]
    (h₁ : (fun i ↦ (a i : ZMod p₁)) ∈ goodIrred d p₁)
    (h₂ : (fun i ↦ (a i : ZMod p₂)) ∈ goodLinearIrred d p₂)
    (h₃ : (fun i ↦ (a i : ZMod p₃)) ∈ goodQuadSplit d p₃) :
    HasFullSymmetricGaloisGroup
      ((TauCeti.Polynomial.monicOfCoeff a).map (Int.castRingHom ℚ)) := by
  have hf : (TauCeti.Polynomial.monicOfCoeff a).Monic := TauCeti.Polynomial.monic_monicOfCoeff a
  have hirrQ : Irreducible ((TauCeti.Polynomial.monicOfCoeff a).map (Int.castRingHom ℚ)) :=
    irreducible_map_rat_of_mem_goodIrred h₁
  have hfdeg₂ := factorDegrees_of_mem_goodLinearIrred (by omega) h₂
  obtain ⟨hdiscr₃, htwo, hodd⟩ := not_dvd_discr_and_factorDegrees_of_mem_goodQuadSplit hd h₃
  have hsurj :=
    TauCeti.surjective_galActionHom_of_factorDegrees hf hirrQ p₂ hfdeg₂ p₃ hdiscr₃ htwo hodd
  exact (hasFullSymmetricGaloisGroup_iff_separable_and_surjective_galActionHom ℂ).mpr
    ⟨hirrQ.separable, hsurj⟩

/-! ### Main density-one theorem -/

private noncomputable def badCoeffBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  @Finset.filter (Fin d → ℤ)
    (fun a ↦ ¬ HasFullSymmetricGaloisGroup
      ((TauCeti.Polynomial.monicOfCoeff a).map (Int.castRingHom ℚ)))
    (Classical.decPred _) (coeffBox d N)

private lemma mem_badCoeffBox {d N : ℕ} {a : Fin d → ℤ} :
    a ∈ badCoeffBox d N ↔
      a ∈ coeffBox d N ∧
        ¬ HasFullSymmetricGaloisGroup
            ((TauCeti.Polynomial.monicOfCoeff a).map (Int.castRingHom ℚ)) := by
  simp only [badCoeffBox, Finset.mem_filter]

private lemma eventually_pow_one_add_div_lt_two (d M : ℕ) :
    ∀ᶠ N : ℕ in atTop, (1 + (M : ℝ) / (2 * N + 1 : ℝ)) ^ d < 2 := by
  have hden : Tendsto (fun N : ℕ ↦ (2 * N + 1 : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact ((h1.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds)
  have hdiv : Tendsto (fun N : ℕ ↦ (M : ℝ) / (2 * N + 1 : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  have hpow : Tendsto (fun N : ℕ ↦ (1 + (M : ℝ) / (2 * N + 1 : ℝ)) ^ d) atTop (nhds 1) := by
    simpa only [add_zero, one_pow] using (tendsto_const_nhds (x := (1 : ℝ)).add hdiv).pow d
  exact hpow.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))

private lemma bad_ratio_eq_one_sub (d N : ℕ) :
    1 - ((monicIntBoxFullSym d N).card : ℝ) / ((monicIntBox d N).card : ℝ) =
      ((badCoeffBox d N).card : ℝ) / ((2 * N + 1 : ℝ) ^ d) := by
  classical
  have hsub := monicIntBoxFullSym_subset d N
  have hbox_card : ((monicIntBox d N).card : ℝ) = (2 * N + 1 : ℝ) ^ d := by
    rw [card_monicIntBox]
    push_cast
    rfl
  have hpos : ((2 * N + 1 : ℝ) ^ d) ≠ 0 := by positivity
  have hsdiff :
      ((monicIntBox d N \ monicIntBoxFullSym d N).card : ℝ) =
        ((monicIntBox d N).card : ℝ) - ((monicIntBoxFullSym d N).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  have himage :
      monicIntBox d N \ monicIntBoxFullSym d N =
        (badCoeffBox d N).image TauCeti.Polynomial.monicOfCoeff := by
    ext f
    simp only [Finset.mem_sdiff, mem_monicIntBoxFullSym, not_and, Finset.mem_image,
      monicIntBox_def, mem_badCoeffBox, coeffBox]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
      exact ⟨a, ⟨ha, hnot ⟨a, ha, rfl⟩⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hnot⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, fun _ ↦ hnot⟩
  have hcard_eq : (monicIntBox d N \ monicIntBoxFullSym d N).card = (badCoeffBox d N).card := by
    rw [himage, Finset.card_image_of_injective _ monicOfCoeff_injective]
  rw [← hcard_eq, hsdiff, hbox_card, sub_div, div_self hpos]

/-- **Van der Waerden's density-one theorem for generic Galois groups.** For every fixed degree
`d ≥ 1`, the proportion of monic integer polynomials of degree `d` and coefficient height at most
`N` whose Galois group over `ℚ` is the full symmetric group `S_d` converges to `1` as `N → ∞`. -/
theorem tendsto_card_monicIntBoxFullSym_div (d : ℕ) (hd : 1 ≤ d) :
    Tendsto
      (fun N : ℕ ↦ ((monicIntBoxFullSym d N).card : ℝ) / ((monicIntBox d N).card : ℝ))
      atTop (nhds 1) := by
  classical
  -- Step 1: handle the linear base case `d = 1`.
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hconst :
        (fun N : ℕ ↦ ((monicIntBoxFullSym 1 N).card : ℝ) / ((monicIntBox 1 N).card : ℝ)) =
          fun _ ↦ (1 : ℝ) := by
      funext N
      rw [monicIntBoxFullSym_one, div_self (Nat.cast_ne_zero.mpr (card_monicIntBox_pos 1 N).ne')]
    rw [hconst]
    exact tendsto_const_nhds
  -- Step 2: choose `r` large primes `P` above `2 * d` and height threshold `N₀`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  set c : ℝ := 1 / ((2 ^ d * d.factorial : ℕ) : ℝ)
  have hc_pos : 0 < c := by
    have : 0 < 2 ^ d * d.factorial := Nat.mul_pos (by positivity) (Nat.factorial_pos d)
    exact div_pos one_pos (Nat.cast_pos.mpr this)
  have hc_le_one : c ≤ 1 := by
    have : 1 ≤ 2 ^ d * d.factorial :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (by positivity) (Nat.factorial_pos d)).ne'
    exact div_le_one_of_le₀ (by exact_mod_cast this) (by positivity)
  have h1c_nonneg : 0 ≤ 1 - c := sub_nonneg.mpr hc_le_one
  have h1c_lt_one : 1 - c < 1 := sub_lt_self 1 hc_pos
  have htend_pow : Tendsto (fun r : ℕ ↦ 3 * (1 - c) ^ r) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h1c_nonneg h1c_lt_one).const_mul 3
  obtain ⟨r, hr⟩ := (htend_pow.eventually (Iio_mem_nhds (half_pos hε))).exists
  obtain ⟨P, hP_card, hP⟩ := exists_finset_primes_ge (2 * d) r
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ (hP p hp).1
  set M : ℕ := ∏ p ∈ P, p
  obtain ⟨N₀, hN₀⟩ := (eventually_pow_one_add_div_lt_two d M).exists_forall_of_atTop
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hle_one :
      ((monicIntBoxFullSym d N).card : ℝ) / ((monicIntBox d N).card : ℝ) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (monicIntBoxFullSym_subset d N)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_one), bad_ratio_eq_one_sub]
  have hM_lt : (1 + (M : ℝ) / (2 * N + 1 : ℝ)) ^ d < 2 := hN₀ N hN
  have hbad_bound :
      ∀ (B : ∀ p : P, Finset (Fin d → ZMod p.1)),
        (∀ p : P, ((B p).card : ℝ) / ((p.1 : ℝ) ^ d) ≤ 1 - c) →
        (((coeffBox d N).filter fun a ↦ ∀ p : P, (fun i ↦ (a i : ZMod p.1)) ∈ B p).card : ℝ) /
            ((2 * N + 1 : ℝ) ^ d) ≤
          (1 - c) ^ r * (1 + (M : ℝ) / (2 * N + 1 : ℝ)) ^ d := by
    intro B hB
    have hcrt := crt_coeffBox_density_le P hP_prime B N
    have hprod_le : (∏ p : P, ((B p).card : ℝ) / ((p.1 : ℝ) ^ d)) ≤ (1 - c) ^ r := by
      calc ∏ p : P, ((B p).card : ℝ) / ((p.1 : ℝ) ^ d)
          ≤ ∏ _p : P, (1 - c) :=
            Finset.prod_le_prod₀ (fun p _ ↦ by positivity) (fun p _ ↦ hB p)
        _ = (1 - c) ^ r := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hP_card]
    exact hcrt.trans (mul_le_mul_of_nonneg_right hprod_le (by positivity))
  -- Step 3: bound `badCoeffBox d N` via CRT sieving across `d = 2` and `d ≥ 3`.
  let B₁ : ∀ p : P, Finset (Fin d → ZMod p.1) := fun p ↦
    have : Fact p.1.Prime := ⟨hP_prime p.1 p.2⟩
    (goodIrred d p.1)ᶜ
  have hB₁ : ∀ p : P, ((B₁ p).card : ℝ) / ((p.1 : ℝ) ^ d) ≤ 1 - c := fun p ↦ by
    have : Fact p.1.Prime := ⟨hP_prime p.1 p.2⟩
    exact compl_card_div_le_one_sub (pow_le_const_mul_card_goodIrred hd)
  rcases eq_or_lt_of_le (show 2 ≤ d by omega) with rfl | hd3
  · have hsub :
        badCoeffBox 2 N ⊆
          (coeffBox 2 N).filter fun a ↦ ∀ p : P, (fun i ↦ (a i : ZMod p.1)) ∈ B₁ p := by
      intro a ha
      rw [mem_badCoeffBox] at ha
      rw [Finset.mem_filter]
      refine ⟨ha.1, fun p ↦ ?_⟩
      have : Fact p.1.Prime := ⟨hP_prime p.1 p.2⟩
      simp only [B₁, Finset.mem_compl]
      intro hgood
      exact ha.2 (hasFullSymmetricGaloisGroup_two_of_mem_goodIrred hgood)
    have h1 :
        ((badCoeffBox 2 N).card : ℝ) / ((2 * N + 1 : ℝ) ^ 2) ≤
          (1 - c) ^ r * (1 + (M : ℝ) / (2 * N + 1 : ℝ)) ^ 2 :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
        (by positivity)).trans (hbad_bound B₁ hB₁)
    have hpow_nonneg : 0 ≤ (1 - c) ^ r := pow_nonneg h1c_nonneg r
    have h2 : (1 - c) ^ r * (1 + (M : ℝ) / (2 * N + 1 : ℝ)) ^ 2 ≤ (1 - c) ^ r * 2 :=
      mul_le_mul_of_nonneg_left hM_lt.le hpow_nonneg
    have h3 : (1 - c) ^ r * 2 < ε := by
      calc (1 - c) ^ r * 2
          ≤ (1 - c) ^ r * 3 := mul_le_mul_of_nonneg_left (by norm_num) hpow_nonneg
        _ = 3 * (1 - c) ^ r := mul_comm _ _
        _ < ε / 2 := hr
        _ < ε := half_lt_self hε
    exact (h1.trans h2).trans_lt h3
  · have hd3' : 3 ≤ d := hd3
    let B₂ : ∀ p : P, Finset (Fin d → ZMod p.1) := fun p ↦
      have : Fact p.1.Prime := ⟨hP_prime p.1 p.2⟩
      (goodLinearIrred d p.1)ᶜ
    let B₃ : ∀ p : P, Finset (Fin d → ZMod p.1) := fun p ↦
      have : Fact p.1.Prime := ⟨hP_prime p.1 p.2⟩
      (goodQuadSplit d p.1)ᶜ
    have hB₂ : ∀ p : P, ((B₂ p).card : ℝ) / ((p.1 : ℝ) ^ d) ≤ 1 - c := fun p ↦ by
      have : Fact p.1.Prime := ⟨hP_prime p.1 p.2⟩
      exact compl_card_div_le_one_sub (pow_le_const_mul_card_goodLinearIrred hd3')
    have hB₃ : ∀ p : P, ((B₃ p).card : ℝ) / ((p.1 : ℝ) ^ d) ≤ 1 - c := fun p ↦ by
      have : Fact p.1.Prime := ⟨hP_prime p.1 p.2⟩
      exact compl_card_div_le_one_sub (pow_le_const_mul_card_goodQuadSplit hd3' (hP p.1 p.2).2)
    let F₁ := (coeffBox d N).filter fun a ↦ ∀ p : P, (fun i ↦ (a i : ZMod p.1)) ∈ B₁ p
    let F₂ := (coeffBox d N).filter fun a ↦ ∀ p : P, (fun i ↦ (a i : ZMod p.1)) ∈ B₂ p
    let F₃ := (coeffBox d N).filter fun a ↦ ∀ p : P, (fun i ↦ (a i : ZMod p.1)) ∈ B₃ p
    have hsub : badCoeffBox d N ⊆ F₁ ∪ (F₂ ∪ F₃) := by
      intro a ha
      rw [mem_badCoeffBox] at ha
      by_contra hnot
      simp only [Finset.mem_union, F₁, F₂, F₃, Finset.mem_filter, not_or, not_and,
        not_forall] at hnot
      obtain ⟨p₁, hp₁⟩ := hnot.1 ha.1
      obtain ⟨p₂, hp₂⟩ := hnot.2.1 ha.1
      obtain ⟨p₃, hp₃⟩ := hnot.2.2 ha.1
      have : Fact p₁.1.Prime := ⟨hP_prime p₁.1 p₁.2⟩
      have : Fact p₂.1.Prime := ⟨hP_prime p₂.1 p₂.2⟩
      have : Fact p₃.1.Prime := ⟨hP_prime p₃.1 p₃.2⟩
      simp only [B₁, B₂, B₃, Finset.mem_compl, not_not] at hp₁ hp₂ hp₃
      exact ha.2 (hasFullSymmetricGaloisGroup_of_three_primes hd3' hp₁ hp₂ hp₃)
    have hcard_union :
        ((badCoeffBox d N).card : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) + (F₃.card : ℝ) := by
      have hnat : (badCoeffBox d N).card ≤ F₁.card + F₂.card + F₃.card := by
        calc (badCoeffBox d N).card ≤ (F₁ ∪ (F₂ ∪ F₃)).card := Finset.card_le_card hsub
          _ ≤ F₁.card + (F₂ ∪ F₃).card := Finset.card_union_le _ _
          _ ≤ F₁.card + (F₂.card + F₃.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = F₁.card + F₂.card + F₃.card := by omega
      exact_mod_cast hnat
    have hsum :
        ((badCoeffBox d N).card : ℝ) / ((2 * N + 1 : ℝ) ^ d) ≤
          3 * (1 - c) ^ r * (1 + (M : ℝ) / (2 * N + 1 : ℝ)) ^ d := by
      have hb₁ := hbad_bound B₁ hB₁
      have hb₂ := hbad_bound B₂ hB₂
      have hb₃ := hbad_bound B₃ hB₃
      have hdiv :=
        div_le_div_of_nonneg_right hcard_union (by positivity : (0 : ℝ) ≤ (2 * N + 1) ^ d)
      rw [add_div, add_div] at hdiv
      linarith
    have h3_nonneg : 0 ≤ 3 * (1 - c) ^ r := mul_nonneg (by norm_num) (pow_nonneg h1c_nonneg r)
    have h2 : 3 * (1 - c) ^ r * (1 + (M : ℝ) / (2 * N + 1 : ℝ)) ^ d ≤ 3 * (1 - c) ^ r * 2 :=
      mul_le_mul_of_nonneg_left hM_lt.le h3_nonneg
    have h3 : 3 * (1 - c) ^ r * 2 < ε := by
      calc 3 * (1 - c) ^ r * 2
          = 2 * (3 * (1 - c) ^ r) := by ring
        _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hr (by norm_num)
        _ = ε := by ring
    exact (hsum.trans h2).trans_lt h3

end

end PaperLib.Polynomial
