/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.BellaicheChenevier.CayleyHamiltonTrace
public import PaperLib.RingTheory.Idempotents.Peirce
public import TauCeti.RingTheory.Henselian.Factorization
public import TauCeti.RingTheory.Henselian.Idempotent
public import TauCeti.RingTheory.Idempotents.Module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# GMA Local Splitting, Henselian Factorization, and Unramified Split-Place Decomposition

This module develops local algebraic and arithmetic splitting mechanisms for generalized matrix
algebras (GMAs) and unramified $\ell$-adic Galois representations at places $v \nmid \ell$, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **GMA local restriction, reducibility ideals, and off-diagonal `Ext¹` splitting**
   (Bellaïche--Chenevier 2009, Ch. 1 §§1.3--1.5): Peirce idempotents in a `GenMatrixAlgebra`,
   functorial restriction of `GmaRepHom` to decomposition subgroups `D_v ≤ G`, diagonal character
   extraction when `totalReducibilityIdeal = ⊥`, canonical off-diagonal 1-cocycles and extension
   classes in `TwistedH1`, explicit coboundary splitting from a commuting separated element or a
   central element with residually distinct characters, and Peirce block-diagonal module splitting.
2. **Henselian and CRT idempotent lifting at split places `v ∤ ℓ`**: complete linear
   factorization lifting over any commutative Henselian pair `(R, I)` for polynomials with
   unit-separated roots modulo `I`, universal CRT complete orthogonal idempotents for pairwise
   coprime polynomial factorizations on any `R`-algebra endomorphism, `D`-equivariant direct-sum
   eigenspace splitting on `R`-modules, automatic commutativity of `decompGroup Gal(Ω/E) A` with
   Frobenius on unramified `PadicRep`s, and unramified split-place eigenspace decomposition under
   `IsGoodAt` and `PolyKillsAt`.

## Main definitions

* `PaperLib.GmaLocalSplitting.gmaPeirceIdem`, `PaperLib.GmaLocalSplitting.gmaRepRestrict`,
  `PaperLib.GmaLocalSplitting.gmaDiagChar`, `PaperLib.GmaLocalSplitting.gmaOffDiagCocycle`,
  `PaperLib.GmaLocalSplitting.gmaOffDiagExtClass`: Peirce idempotents, local restriction, diagonal
  characters, and off-diagonal extension classes of a GMA representation.
* `PaperLib.GmaLocalSplitting.lagrangePoly`, `PaperLib.GmaLocalSplitting.lagrangeIdem`:
  Lagrange interpolating polynomials and spectral idempotents for pairwise unit-separated roots
  over any commutative ring.

## Main results

* `PaperLib.GmaLocalSplitting.resTwistedH1_gmaOffDiagExtClass`,
  `PaperLib.GmaLocalSplitting.gmaOffDiagExtClass_eq_zero_of_commute_separated`,
  `PaperLib.GmaLocalSplitting.gmaOffDiagExtClass_eq_zero_of_central_distinct_mod`,
  `PaperLib.GmaLocalSplitting.peirce_block_diagonal_splitting`,
  `PaperLib.GmaLocalSplitting.peirce_directSum_invariant_of_commute`: functorial local restriction
  and splitting criteria for GMA off-diagonal extension classes and Peirce-adapted modules.
* `PaperLib.GmaLocalSplitting.exists_roots_and_prod_eq_of_henselianRing`,
  `PaperLib.GmaLocalSplitting.completeOrthogonalIdempotents_lagrangeIdem`,
  `PaperLib.GmaLocalSplitting.exists_generalized_eigenspace_splitting_of_coprime_prod`,
  `PaperLib.GmaLocalSplitting.exists_equivariant_directSum_splitting_of_distinct_roots_mod`:
  Henselian factorization lifting and `D`-equivariant CRT/Lagrange eigenspace decompositions.
* `PaperLib.GmaLocalSplitting.commutator_mem_inertiaGroup_of_isFrob`,
  `PaperLib.GmaLocalSplitting.commute_of_isGoodAt_and_isFrob`,
  `PaperLib.GmaLocalSplitting.exists_decompGroup_eigenspace_splitting_of_isGoodAt_and_polyKillsAt`,
  `PaperLib.GmaLocalSplitting.exists_decompGroup_splitting_of_henselian_distinct_mod`:
  unramified split-place Frobenius commutativity and canonical `decompGroup` direct-sum splitting.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Chapter 1, DOI 10.24033/ast.782.
* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*,
  Invent. Math. **195** (2014), no. 1, 1–277, DOI 10.1007/s00222-013-0448-1.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Ann. of Math. Stud. **151**, Princeton Univ. Press, 2001, DOI 10.1515/9781400837205.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Math. J. **161** (2012), no. 12, 2311–2413, DOI 10.1215/00127094-1723706.
-/

noncomputable section

public section

namespace PaperLib.GmaLocalSplitting

open PaperLib PaperLib.NumberTheory.BellaicheChenevier
open scoped BigOperators Pointwise _root_.Polynomial

/-! ## Section 1: GMA Local Restriction, Reducibility Ideal, and Off-Diagonal Splitting -/

section GmaLocalRestriction

variable {R : Type*} [CommRing R] {r : ℕ}
variable {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]

private lemma gmaMul_entry_eq (E : GenMatrixAlgebra R r M) (x y : GmaElem E) (i k : Fin r) :
    (gmaMul E x y).entry i k = ∑ j : Fin r, E.mulMap i j k (x.entry i j) (y.entry j k) :=
  rfl

private lemma gmaOne_entry_self (E : GenMatrixAlgebra R r M) (i : Fin r) :
    (gmaOne E).entry i i = E.diagUnit i := by
  change (if h : i = i then h ▸ E.diagUnit i else 0) = E.diagUnit i
  simp

private lemma gmaOne_entry_ne (E : GenMatrixAlgebra R r M) {i j : Fin r} (hij : i ≠ j) :
    (gmaOne E).entry i j = 0 :=
  dite_eq_right_of_eq_false (eq_false hij)

private lemma mul_diagUnit_left (E : GenMatrixAlgebra R r M) (i j : Fin r) (x : M i j) :
    E.mulMap i i j (E.diagUnit i) x = x := by
  have h := E.mul_diag_left i j 1 x
  rwa [one_smul] at h

private lemma mul_diagUnit_right (E : GenMatrixAlgebra R r M) (i j : Fin r) (x : M i j) :
    E.mulMap i j j x (E.diagUnit j) = x := by
  have h := E.mul_diag_right i j x 1
  rwa [one_smul] at h

/-- The `i`-th diagonal Peirce idempotent `e_i` of a generalized matrix algebra `E`, having
`E.diagUnit i` at entry `(i, i)` and `0` elsewhere. -/
@[expose]
def gmaPeirceIdem (E : GenMatrixAlgebra R r M) (i : Fin r) : GmaElem E where
  entry a b := if h : a = b then (if a = i then h ▸ E.diagUnit a else 0) else 0

/-- Diagonal `(i, i)`-entry of `gmaPeirceIdem E i` is `E.diagUnit i`. -/
@[simp]
lemma gmaPeirceIdem_entry_self (E : GenMatrixAlgebra R r M) (i : Fin r) :
    (gmaPeirceIdem E i).entry i i = E.diagUnit i := by
  simp [gmaPeirceIdem]

/-- Any entry `(a, b) ≠ (i, i)` of `gmaPeirceIdem E i` is `0`. -/
lemma gmaPeirceIdem_entry_ne (E : GenMatrixAlgebra R r M) (i a b : Fin r)
    (h : a ≠ i ∨ b ≠ i) : (gmaPeirceIdem E i).entry a b = 0 := by
  dsimp only [gmaPeirceIdem]
  split_ifs with hab hai
  · subst hab
    rcases h with ha | hb
    · exact (ha hai).elim
    · exact (hb hai).elim
  · rfl
  · rfl

/-- Left multiplication by `gmaPeirceIdem E i` isolates row `i`. -/
lemma gmaMul_gmaPeirceIdem_left (E : GenMatrixAlgebra R r M) (i : Fin r) (x : GmaElem E)
    (a b : Fin r) :
    (gmaMul E (gmaPeirceIdem E i) x).entry a b = if a = i then x.entry a b else 0 := by
  rw [gmaMul_entry_eq]
  by_cases hai : a = i
  · subst hai
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · rw [gmaPeirceIdem_entry_self, mul_diagUnit_left]
    · intro k _ hka
      rw [gmaPeirceIdem_entry_ne E a a k (Or.inr hka), map_zero, LinearMap.zero_apply]
    · intro hmem
      exact (hmem (Finset.mem_univ a)).elim
  · simp only [hai, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [gmaPeirceIdem_entry_ne E i a k (Or.inl hai), map_zero, LinearMap.zero_apply]

/-- Right multiplication by `gmaPeirceIdem E j` isolates column `j`. -/
lemma gmaMul_gmaPeirceIdem_right (E : GenMatrixAlgebra R r M) (x : GmaElem E) (j : Fin r)
    (a b : Fin r) :
    (gmaMul E x (gmaPeirceIdem E j)).entry a b = if b = j then x.entry a b else 0 := by
  rw [gmaMul_entry_eq]
  by_cases hbj : b = j
  · subst hbj
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · rw [gmaPeirceIdem_entry_self, mul_diagUnit_right]
    · intro k _ hkb
      rw [gmaPeirceIdem_entry_ne E b k b (Or.inl hkb), map_zero]
    · intro hmem
      exact (hmem (Finset.mem_univ b)).elim
  · simp only [hbj, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [gmaPeirceIdem_entry_ne E j k b (Or.inr hbj), map_zero]

/-- Each `gmaPeirceIdem E i` is idempotent under `gmaMul`. -/
@[simp]
lemma gmaPeirceIdem_mul_self (E : GenMatrixAlgebra R r M) (i : Fin r) :
    gmaMul E (gmaPeirceIdem E i) (gmaPeirceIdem E i) = gmaPeirceIdem E i := by
  ext a b
  rw [gmaMul_gmaPeirceIdem_left]
  by_cases hai : a = i
  · simp [hai]
  · simp only [hai, ↓reduceIte]
    exact (gmaPeirceIdem_entry_ne E i a b (Or.inl hai)).symm

/-- Distinct Peirce idempotents `e_i, e_j` (`i ≠ j`) are orthogonal under `gmaMul`. -/
lemma gmaPeirceIdem_mul_ne (E : GenMatrixAlgebra R r M) {i j : Fin r} (hij : i ≠ j) :
    gmaMul E (gmaPeirceIdem E i) (gmaPeirceIdem E j) = ⟨fun _ _ ↦ 0⟩ := by
  ext a b
  rw [gmaMul_gmaPeirceIdem_left]
  by_cases hai : a = i
  · subst hai
    simp only [↓reduceIte]
    exact gmaPeirceIdem_entry_ne E j a b (Or.inl hij)
  · simp [hai]

/-- Left unit law `gmaMul E (gmaOne E) x = x`. -/
@[simp]
lemma gmaMul_one_left (E : GenMatrixAlgebra R r M) (x : GmaElem E) :
    gmaMul E (gmaOne E) x = x := by
  ext a b
  rw [gmaMul_entry_eq, Finset.sum_eq_single a]
  · rw [gmaOne_entry_self, mul_diagUnit_left]
  · intro k _ hka
    rw [gmaOne_entry_ne E hka.symm, map_zero, LinearMap.zero_apply]
  · intro hmem
    exact (hmem (Finset.mem_univ a)).elim

/-- Right unit law `gmaMul E x (gmaOne E) = x`. -/
@[simp]
lemma gmaMul_one_right (E : GenMatrixAlgebra R r M) (x : GmaElem E) :
    gmaMul E x (gmaOne E) = x := by
  ext a b
  rw [gmaMul_entry_eq, Finset.sum_eq_single b]
  · rw [gmaOne_entry_self, mul_diagUnit_right]
  · intro k _ hkb
    rw [gmaOne_entry_ne E hkb, map_zero]
  · intro hmem
    exact (hmem (Finset.mem_univ b)).elim

/-- Associativity of `gmaMul`. -/
lemma gmaMul_assoc (E : GenMatrixAlgebra R r M) (x y z : GmaElem E) :
    gmaMul E (gmaMul E x y) z = gmaMul E x (gmaMul E y z) := by
  ext i l
  simp only [gmaMul_entry_eq, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  exact E.mulMap_assoc i j k l (x.entry i j) (y.entry j k) (z.entry k l)

/-- Functorial restriction of a GMA representation `ρ : G → E` along a group homomorphism
`ι : H →* G` (e.g. the inclusion `D_v.subtype` of a decomposition subgroup `D_v ≤ G`). -/
@[expose]
def gmaRepRestrict {G H : Type*} [Group G] [Group H] {E : GenMatrixAlgebra R r M}
    (ρ : GmaRepHom E G) (ι : H →* G) : GmaRepHom E H where
  rho h := ρ.rho (ι h)
  rho_one := by rw [map_one, ρ.rho_one]
  rho_mul h₁ h₂ := by rw [map_mul, ρ.rho_mul]

/-- Underlying map of `gmaRepRestrict`. -/
@[simp]
lemma gmaRepRestrict_rho {G H : Type*} [Group G] [Group H] {E : GenMatrixAlgebra R r M}
    (ρ : GmaRepHom E G) (ι : H →* G) (h : H) :
    (gmaRepRestrict ρ ι).rho h = ρ.rho (ι h) :=
  rfl

/-- Composition compatibility for `gmaRepRestrict`. -/
lemma gmaRepRestrict_comp {G H K : Type*} [Group G] [Group H] [Group K]
    {E : GenMatrixAlgebra R r M} (ρ : GmaRepHom E G) (ι₁ : H →* G) (ι₂ : K →* H) :
    gmaRepRestrict (gmaRepRestrict ρ ι₁) ι₂ = gmaRepRestrict ρ (ι₁.comp ι₂) :=
  rfl

/-- Vanishing of `E.totalReducibilityIdeal` implies `E.pairIdeal i j = ⊥` for all `i ≠ j`. -/
lemma pairIdeal_eq_bot_of_totalReducibilityIdeal_eq_bot {E : GenMatrixAlgebra R r M}
    (hred : E.totalReducibilityIdeal = ⊥) {i j : Fin r} (hij : i ≠ j) :
    E.pairIdeal i j = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rw [← hred]
  exact le_iSup_of_le i (le_iSup_of_le j (le_iSup_of_le hij le_rfl))

/-- When `E.totalReducibilityIdeal = ⊥`, every off-diagonal product `M i k × M k i → M i i`
(`k ≠ i`) vanishes identically. -/
lemma mulMap_offDiag_eq_zero_of_totalReducibilityIdeal_eq_bot {E : GenMatrixAlgebra R r M}
    (hred : E.totalReducibilityIdeal = ⊥) {i k : Fin r} (hik : i ≠ k)
    (a : M i k) (b : M k i) :
    E.mulMap i k i a b = 0 := by
  have hmem : E.diagEquiv i (E.mulMap i k i a b) ∈ (⊥ : Ideal R) := by
    rw [← pairIdeal_eq_bot_of_totalReducibilityIdeal_eq_bot hred hik]
    exact E.mul_mem_pairIdeal i k a b
  exact (E.diagEquiv i).injective ((Submodule.mem_bot R).mp hmem |>.trans (map_zero _).symm)

private lemma diagEquiv_entry_mul_of_red_bot {G : Type*} [Group G]
    {E : GenMatrixAlgebra R r M} (ρ : GmaRepHom E G) (hred : E.totalReducibilityIdeal = ⊥)
    (i : Fin r) (g h : G) :
    E.diagEquiv i ((ρ.rho (g * h)).entry i i) =
      E.diagEquiv i ((ρ.rho g).entry i i) * E.diagEquiv i ((ρ.rho h).entry i i) := by
  rw [ρ.rho_mul, gmaMul_entry_eq, Finset.sum_eq_single i]
  · exact E.diagEquiv_mul i _ _
  · intro k _ hki
    exact mulMap_offDiag_eq_zero_of_totalReducibilityIdeal_eq_bot hred hki.symm _ _
  · intro hmem
    exact (hmem (Finset.mem_univ i)).elim

/-- **Diagonal character extraction**: when `E.totalReducibilityIdeal = ⊥`, the `i`-th diagonal
entry of a GMA representation `ρ : G → E` defines a group homomorphism `G →* Rˣ`. -/
@[expose]
def gmaDiagChar {G : Type*} [Group G] {E : GenMatrixAlgebra R r M}
    (ρ : GmaRepHom E G) (hred : E.totalReducibilityIdeal = ⊥) (i : Fin r) : G →* Rˣ where
  toFun g :=
    { val := E.diagEquiv i ((ρ.rho g).entry i i)
      inv := E.diagEquiv i ((ρ.rho g⁻¹).entry i i)
      val_inv := by
        rw [← diagEquiv_entry_mul_of_red_bot ρ hred i g g⁻¹, mul_inv_cancel, ρ.rho_one,
          gmaOne_entry_self, E.diagEquiv_diagUnit i]
      inv_val := by
        rw [← diagEquiv_entry_mul_of_red_bot ρ hred i g⁻¹ g, inv_mul_cancel, ρ.rho_one,
          gmaOne_entry_self, E.diagEquiv_diagUnit i] }
  map_one' := by
    apply Units.ext
    change E.diagEquiv i ((ρ.rho 1).entry i i) = 1
    rw [ρ.rho_one, gmaOne_entry_self, E.diagEquiv_diagUnit i]
  map_mul' g h := by
    apply Units.ext
    exact diagEquiv_entry_mul_of_red_bot ρ hred i g h

/-- Underlying scalar value of `gmaDiagChar`. -/
@[simp]
lemma gmaDiagChar_val {G : Type*} [Group G] {E : GenMatrixAlgebra R r M}
    (ρ : GmaRepHom E G) (hred : E.totalReducibilityIdeal = ⊥) (i : Fin r) (g : G) :
    ((gmaDiagChar ρ hred i g : Rˣ) : R) = E.diagEquiv i ((ρ.rho g).entry i i) :=
  rfl

/-- Diagonal character commutes with restriction along `ι : H →* G`. -/
@[simp]
lemma gmaDiagChar_restrict {G H : Type*} [Group G] [Group H] {E : GenMatrixAlgebra R r M}
    (ρ : GmaRepHom E G) (hred : E.totalReducibilityIdeal = ⊥) (ι : H →* G) (i : Fin r) :
    gmaDiagChar (gmaRepRestrict ρ ι) hred i = (gmaDiagChar ρ hred i).comp ι := by
  ext h
  rfl

/-- In a 2-block GMA (`r = 2`), the intermediate path submodule `offDiagPathSubmodule ⊥ i j`
vanishes identically for every `i ≠ j`. -/
lemma offDiagPathSubmodule_bot_eq_bot_of_two {M2 : Fin 2 → Fin 2 → Type*}
    [∀ i j, AddCommGroup (M2 i j)] [∀ i j, Module R (M2 i j)]
    (E : GenMatrixAlgebra R 2 M2) {i j : Fin 2} (hij : i ≠ j) :
    E.offDiagPathSubmodule ⊥ i j = ⊥ := by
  change ((⊥ : Ideal R) • (⊤ : Submodule R (M2 i j))) ⊔
    ⨆ (k : Fin 2) (_ : k ≠ i) (_ : k ≠ j),
      Submodule.span R (Set.range fun p : M2 i k × M2 k j ↦ E.mulMap i k j p.1 p.2) = ⊥
  rw [Submodule.bot_smul, bot_sup_eq]
  refine iSup_eq_bot.mpr fun k ↦ iSup_eq_bot.mpr fun hki ↦ iSup_eq_bot.mpr fun hkj ↦ ?_
  exfalso
  omega

private lemma mem_offDiagPathSubmodule_bot_of_mulMap {E : GenMatrixAlgebra R r M}
    {i j k : Fin r} (hki : k ≠ i) (hkj : k ≠ j) (a : M i k) (b : M k j) :
    E.mulMap i k j a b ∈ E.offDiagPathSubmodule ⊥ i j := by
  refine Submodule.mem_sup_right ?_
  refine Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hki
    (Submodule.mem_iSup_of_mem hkj ?_))
  exact Submodule.subset_span ⟨(a, b), rfl⟩

private lemma mkQ_gmaMul_entry_offDiag {E : GenMatrixAlgebra R r M}
    {i j : Fin r} (hij : i ≠ j) (x y : GmaElem E) :
    (E.offDiagPathSubmodule ⊥ i j).mkQ ((gmaMul E x y).entry i j) =
      (E.diagEquiv i (x.entry i i)) • (E.offDiagPathSubmodule ⊥ i j).mkQ (y.entry i j) +
      (E.diagEquiv j (y.entry j j)) • (E.offDiagPathSubmodule ⊥ i j).mkQ (x.entry i j) := by
  rw [gmaMul_entry_eq, map_sum]
  have hsum : ∀ k ∈ (Finset.univ : Finset (Fin r)), k ≠ i → k ≠ j →
      (E.offDiagPathSubmodule ⊥ i j).mkQ (E.mulMap i k j (x.entry i k) (y.entry k j)) = 0 :=
    fun k _ hki hkj ↦ (Submodule.Quotient.mk_eq_zero _).mpr
      (mem_offDiagPathSubmodule_bot_of_mulMap hki hkj _ _)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hj_mem]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
      (E.offDiagPathSubmodule ⊥ i j).mkQ (E.mulMap i k j (x.entry i k) (y.entry k j)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ hsum k (Finset.mem_univ k)
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
  rw [hrest, add_zero]
  have hi_term : E.mulMap i i j (x.entry i i) (y.entry i j) =
      (E.diagEquiv i (x.entry i i)) • y.entry i j := by
    have h1 := E.mul_diag_left i j (E.diagEquiv i (x.entry i i)) (y.entry i j)
    rwa [LinearEquiv.symm_apply_apply] at h1
  have hj_term : E.mulMap i j j (x.entry i j) (y.entry j j) =
      (E.diagEquiv j (y.entry j j)) • x.entry i j := by
    have h2 := E.mul_diag_right i j (x.entry i j) (E.diagEquiv j (y.entry j j))
    rwa [LinearEquiv.symm_apply_apply] at h2
  rw [hi_term, hj_term, map_smul, map_smul]

/-- **Bellaïche–Chenevier off-diagonal 1-cocycle** (Astérisque 324, Thm. 1.5.5): when
`E.totalReducibilityIdeal = ⊥` and `i ≠ j`, the normalized `(i, j)`-entry
`g ↦ χ_j(g)⁻¹ • mkQ (ρ(g)_{ij})` is an inhomogeneous 1-cocycle in
`TwistedCocycle R G (M i j ⧸ E.offDiagPathSubmodule ⊥ i j) (ratioChar χ_i χ_j)`. -/
@[expose]
def gmaOffDiagCocycle {G : Type*} [Group G] {E : GenMatrixAlgebra R r M}
    (ρ : GmaRepHom E G) (hred : E.totalReducibilityIdeal = ⊥) {i j : Fin r} (hij : i ≠ j) :
    TwistedCocycle R G (M i j ⧸ E.offDiagPathSubmodule ⊥ i j)
      (ratioChar (gmaDiagChar ρ hred i) (gmaDiagChar ρ hred j)) :=
  ⟨fun g ↦ (((gmaDiagChar ρ hred j g)⁻¹ : Rˣ) : R) •
      (E.offDiagPathSubmodule ⊥ i j).mkQ ((ρ.rho g).entry i j), fun g h ↦ by
    dsimp only
    rw [ρ.rho_mul, mkQ_gmaMul_entry_offDiag hij, smul_add, map_mul, mul_inv, Units.val_mul]
    congr 1
    · rw [smul_smul, smul_smul, ratioChar_apply, Units.val_mul, gmaDiagChar_val]
      congr 1
      ring
    · rw [smul_smul, mul_assoc, ← gmaDiagChar_val ρ hred j h, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, mul_one]⟩

/-- Canonical off-diagonal extension class in `TwistedH1` attached to a GMA representation `ρ`
with vanishing total reducibility ideal. -/
@[expose]
def gmaOffDiagExtClass {G : Type*} [Group G] {E : GenMatrixAlgebra R r M}
    (ρ : GmaRepHom E G) (hred : E.totalReducibilityIdeal = ⊥) {i j : Fin r} (hij : i ≠ j) :
    TwistedH1 R G (M i j ⧸ E.offDiagPathSubmodule ⊥ i j)
      (ratioChar (gmaDiagChar ρ hred i) (gmaDiagChar ρ hred j)) :=
  mkTwistedH1 (S := R) (N := M i j ⧸ E.offDiagPathSubmodule ⊥ i j)
    (ratioChar (gmaDiagChar ρ hred i) (gmaDiagChar ρ hred j))
    (gmaOffDiagCocycle ρ hred hij)

private lemma mkTwistedH1_eq_of_char_eq {S H N : Type*} [CommRing S] [Group H]
    [AddCommGroup N] [Module S N] {χ₁ χ₂ : H →* Sˣ} (hχ : χ₁ = χ₂)
    (c₁ : TwistedCocycle S H N χ₁) (c₂ : TwistedCocycle S H N χ₂)
    (hc : (c₁ : H → N) = (c₂ : H → N)) :
    (mkTwistedH1 (S := S) (N := N) χ₁ c₁ = 0 ↔ mkTwistedH1 (S := S) (N := N) χ₂ c₂ = 0) ∧
    HEq (mkTwistedH1 (S := S) (N := N) χ₁ c₁) (mkTwistedH1 (S := S) (N := N) χ₂ c₂) := by
  subst hχ
  have hceq : c₁ = c₂ := Subtype.ext hc
  subst hceq
  exact ⟨Iff.rfl, HEq.rfl⟩

/-- **Functorial local restriction of GMA extension classes**: restricting `gmaOffDiagExtClass ρ`
along `ι : H →* G` (e.g. `D_v.subtype` for a decomposition subgroup `D_v ≤ G`) agrees with
`gmaOffDiagExtClass (gmaRepRestrict ρ ι)` (both heterogeneously along the canonical character
identification and on vanishing). -/
theorem resTwistedH1_gmaOffDiagExtClass {G H : Type*} [Group G] [Group H]
    {E : GenMatrixAlgebra R r M} (ρ : GmaRepHom E G) (hred : E.totalReducibilityIdeal = ⊥)
    (ι : H →* G) {i j : Fin r} (hij : i ≠ j) :
    (resTwistedH1 (S := R) (N := M i j ⧸ E.offDiagPathSubmodule ⊥ i j)
        (ratioChar (gmaDiagChar ρ hred i) (gmaDiagChar ρ hred j)) ι
        (gmaOffDiagExtClass ρ hred hij) = 0 ↔
      gmaOffDiagExtClass (gmaRepRestrict ρ ι) hred hij = 0) ∧
    HEq (resTwistedH1 (S := R) (N := M i j ⧸ E.offDiagPathSubmodule ⊥ i j)
        (ratioChar (gmaDiagChar ρ hred i) (gmaDiagChar ρ hred j)) ι
        (gmaOffDiagExtClass ρ hred hij))
      (gmaOffDiagExtClass (gmaRepRestrict ρ ι) hred hij) := by
  have hχ : (ratioChar (gmaDiagChar ρ hred i) (gmaDiagChar ρ hred j)).comp ι =
      ratioChar (gmaDiagChar (gmaRepRestrict ρ ι) hred i)
        (gmaDiagChar (gmaRepRestrict ρ ι) hred j) := by
    ext h
    rw [MonoidHom.comp_apply, ratioChar_apply, ratioChar_apply, gmaDiagChar_restrict,
      gmaDiagChar_restrict, MonoidHom.comp_apply, MonoidHom.comp_apply]
  exact mkTwistedH1_eq_of_char_eq hχ
    (resTwistedCocycle (S := R) (N := M i j ⧸ E.offDiagPathSubmodule ⊥ i j)
      (ratioChar (gmaDiagChar ρ hred i) (gmaDiagChar ρ hred j)) ι
      (gmaOffDiagCocycle ρ hred hij))
    (gmaOffDiagCocycle (gmaRepRestrict ρ ι) hred hij) (funext fun h ↦ by
      change (((gmaDiagChar ρ hred j (ι h))⁻¹ : Rˣ) : R) •
          (E.offDiagPathSubmodule ⊥ i j).mkQ ((ρ.rho (ι h)).entry i j) =
        (((gmaDiagChar (gmaRepRestrict ρ ι) hred j h)⁻¹ : Rˣ) : R) •
          (E.offDiagPathSubmodule ⊥ i j).mkQ ((ρ.rho (ι h)).entry i j)
      rw [gmaDiagChar_restrict, MonoidHom.comp_apply])

/-- **Local splitting via a commuting separated GMA element**: if `ρ` restricted to `H ≤ G`
commutes with a GMA element `s : GmaElem E` whose `(i, i)` and `(j, j)` diagonal entries have
invertible difference `u = s_{ii} - s_{jj} ∈ Rˣ`, then the local off-diagonal extension class
`gmaOffDiagExtClass (gmaRepRestrict ρ H.subtype)` vanishes in `TwistedH1` (being explicitly the
coboundary of `u⁻¹ • mkQ (s_{ij})`). Moreover, if `s.entry i j = 0`, then every `h ∈ H` has
`(ρ.rho h.1).entry i j ∈ E.offDiagPathSubmodule ⊥ i j`. -/
theorem gmaOffDiagExtClass_eq_zero_of_commute_separated {G : Type*} [Group G]
    {E : GenMatrixAlgebra R r M} (ρ : GmaRepHom E G) (hred : E.totalReducibilityIdeal = ⊥)
    (H : Subgroup G) {i j : Fin r} (hij : i ≠ j) (s : GmaElem E)
    (hcomm : ∀ h : H, gmaMul E (ρ.rho h.1) s = gmaMul E s (ρ.rho h.1))
    (hsep : IsUnit (E.diagEquiv i (s.entry i i) - E.diagEquiv j (s.entry j j))) :
    gmaOffDiagExtClass (gmaRepRestrict ρ H.subtype) hred hij = 0 ∧
    (s.entry i j = 0 → ∀ h : H, (ρ.rho h.1).entry i j ∈ E.offDiagPathSubmodule ⊥ i j) := by
  obtain ⟨u, hu⟩ := hsep
  set Q := M i j ⧸ E.offDiagPathSubmodule ⊥ i j
  let b : Q := ((u⁻¹ : Rˣ) : R) • (E.offDiagPathSubmodule ⊥ i j).mkQ (s.entry i j)
  have hcob : gmaOffDiagCocycle (gmaRepRestrict ρ H.subtype) hred hij =
      PaperLib.NumberTheory.BellaicheChenevier.coboundaryMap R H Q
        (ratioChar (gmaDiagChar (gmaRepRestrict ρ H.subtype) hred i)
          (gmaDiagChar (gmaRepRestrict ρ H.subtype) hred j)) b := by
    ext h
    have hrel := congrArg (fun z : GmaElem E ↦
      (E.offDiagPathSubmodule ⊥ i j).mkQ (z.entry i j)) (hcomm h)
    rw [mkQ_gmaMul_entry_offDiag hij, mkQ_gmaMul_entry_offDiag hij] at hrel
    have hdiff : (u : R) • (E.offDiagPathSubmodule ⊥ i j).mkQ ((ρ.rho h.1).entry i j) =
        (E.diagEquiv i ((ρ.rho h.1).entry i i) - E.diagEquiv j ((ρ.rho h.1).entry j j)) •
          (E.offDiagPathSubmodule ⊥ i j).mkQ (s.entry i j) := by
      rw [hu, sub_smul, sub_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, hrel, add_comm])
    have hscaled := congrArg (fun z : Q ↦
      (((gmaDiagChar (gmaRepRestrict ρ H.subtype) hred j h)⁻¹ : Rˣ) : R) •
        (((u⁻¹ : Rˣ) : R) • z)) hdiff
    rw [smul_smul ((u⁻¹ : Rˣ) : R) (u : R), ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul] at hscaled
    change (((gmaDiagChar (gmaRepRestrict ρ H.subtype) hred j h)⁻¹ : Rˣ) : R) •
        (E.offDiagPathSubmodule ⊥ i j).mkQ ((ρ.rho h.1).entry i j) =
      (((ratioChar (gmaDiagChar (gmaRepRestrict ρ H.subtype) hred i)
        (gmaDiagChar (gmaRepRestrict ρ H.subtype) hred j) h : Rˣ) : R) - 1) • b
    rw [hscaled]
    dsimp only [b]
    rw [smul_smul, smul_smul, smul_smul, ratioChar_apply, Units.val_mul]
    congr 1
    have hchi_j : ((gmaDiagChar (gmaRepRestrict ρ H.subtype) hred j h : Rˣ) : R) =
        E.diagEquiv j ((ρ.rho h.1).entry j j) := rfl
    have hchi_i : ((gmaDiagChar (gmaRepRestrict ρ H.subtype) hred i h : Rˣ) : R) =
        E.diagEquiv i ((ρ.rho h.1).entry i i) := rfl
    have hj_inv :
        (((gmaDiagChar (gmaRepRestrict ρ H.subtype) hred j h)⁻¹ : Rˣ) : R) *
          E.diagEquiv j ((ρ.rho h.1).entry j j) = 1 := by
      rw [← hchi_j, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc (((gmaDiagChar (gmaRepRestrict ρ H.subtype) hred j h)⁻¹ : Rˣ) : R) *
            ((u⁻¹ : Rˣ) : R) *
              (E.diagEquiv i ((ρ.rho h.1).entry i i) - E.diagEquiv j ((ρ.rho h.1).entry j j))
        = (((gmaDiagChar (gmaRepRestrict ρ H.subtype) hred j h)⁻¹ : Rˣ) : R) *
            E.diagEquiv i ((ρ.rho h.1).entry i i) * ((u⁻¹ : Rˣ) : R) -
          (((gmaDiagChar (gmaRepRestrict ρ H.subtype) hred j h)⁻¹ : Rˣ) : R) *
            E.diagEquiv j ((ρ.rho h.1).entry j j) * ((u⁻¹ : Rˣ) : R) := by ring
      _ = (E.diagEquiv i ((ρ.rho h.1).entry i i) *
            (((gmaDiagChar (gmaRepRestrict ρ H.subtype) hred j h)⁻¹ : Rˣ) : R) - 1) *
            ((u⁻¹ : Rˣ) : R) := by rw [hj_inv]; ring
      _ = (((gmaDiagChar (gmaRepRestrict ρ H.subtype) hred i h : Rˣ) : R) *
            (((gmaDiagChar (gmaRepRestrict ρ H.subtype) hred j h)⁻¹ : Rˣ) : R) - 1) *
            ((u⁻¹ : Rˣ) : R) := by rw [hchi_i]
  refine ⟨?_, fun hs0 h ↦ ?_⟩
  · change (Submodule.mkQ (TwistedCoboundary R H Q _))
      (gmaOffDiagCocycle (gmaRepRestrict ρ H.subtype) hred hij) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨b, hcob.symm⟩
  · have hb0 : b = 0 := by simp [b, hs0]
    have hval := congrArg (fun c : TwistedCocycle R H Q _ ↦ c.1 h) hcob
    rw [hb0, map_zero] at hval
    have hzero : (((gmaDiagChar (gmaRepRestrict ρ H.subtype) hred j h)⁻¹ : Rˣ) : R) •
        (E.offDiagPathSubmodule ⊥ i j).mkQ ((ρ.rho h.1).entry i j) = 0 := hval
    have hmk0 : (E.offDiagPathSubmodule ⊥ i j).mkQ ((ρ.rho h.1).entry i j) = 0 := by
      have hmul := congrArg
        (fun z : Q ↦ ((gmaDiagChar (gmaRepRestrict ρ H.subtype) hred j h : Rˣ) : R) • z) hzero
      rwa [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul, smul_zero] at hmul
    exact (Submodule.Quotient.mk_eq_zero _).mp hmk0

/-- **Local splitting from a central element with residually distinct characters**: over a local
homomorphism `π : R →+* k` into a field `k` (`[IsLocalHom π]`), if a subgroup `H ≤ G` (such as an
unramified/abelian decomposition quotient) has a central element `z : H` whose residual diagonal
characters `π (χ_i(z))` and `π (χ_j(z))` are distinct, then `gmaOffDiagExtClass` vanishes on `H`. -/
theorem gmaOffDiagExtClass_eq_zero_of_central_distinct_mod {G k : Type*} [Group G] [Field k]
    {E : GenMatrixAlgebra R r M} (ρ : GmaRepHom E G) (hred : E.totalReducibilityIdeal = ⊥)
    (π : R →+* k) [IsLocalHom π] (H : Subgroup G) {i j : Fin r} (hij : i ≠ j)
    (z : H) (hz_cent : ∀ h : H, h * z = z * h)
    (hdist : π ((gmaDiagChar ρ hred i z.1 : Rˣ) : R) ≠
      π ((gmaDiagChar ρ hred j z.1 : Rˣ) : R)) :
    gmaOffDiagExtClass (gmaRepRestrict ρ H.subtype) hred hij = 0 := by
  have hsep : IsUnit (E.diagEquiv i ((ρ.rho z.1).entry i i) -
      E.diagEquiv j ((ρ.rho z.1).entry j j)) := by
    apply isUnit_of_map_unit π
    rw [map_sub]
    exact Ne.isUnit (sub_ne_zero.mpr hdist)
  have hcomm : ∀ h : H, gmaMul E (ρ.rho h.1) (ρ.rho z.1) = gmaMul E (ρ.rho z.1) (ρ.rho h.1) := by
    intro h
    rw [← ρ.rho_mul, ← ρ.rho_mul]
    exact congrArg ρ.rho (congrArg Subtype.val (hz_cent h))
  exact (gmaOffDiagExtClass_eq_zero_of_commute_separated ρ hred H hij (ρ.rho z.1) hcomm hsep).1

/-- **Peirce block-diagonal criterion**: given a ring `A` with complete orthogonal idempotents
`e : Fin r → A` and a group homomorphism `ρ : G →* Aˣ`, a subgroup `H ≤ G` commutes with every
`e i` if and only if all off-diagonal Peirce components `e i * ρ h * e j` (`i ≠ j`) vanish on
`H`. -/
theorem peirce_block_diagonal_splitting {A G : Type*} [Ring A] [Group G]
    {e : Fin r → A} (he : CompleteOrthogonalIdempotents e) (ρ : G →* Aˣ) (H : Subgroup G) :
    (∀ h : H, ∀ i : Fin r, Commute ((ρ h.1 : Aˣ) : A) (e i)) ↔
      (∀ h : H, ∀ i j : Fin r, i ≠ j → e i * ((ρ h.1 : Aˣ) : A) * e j = 0) := by
  constructor
  · intro hcomm h i j hij
    rw [(hcomm h i).symm.eq, mul_assoc, he.ortho hij, mul_zero]
  · intro hoff h i
    have hL : e i * ((ρ h.1 : Aˣ) : A) = e i * ((ρ h.1 : Aˣ) : A) * e i := by
      calc e i * ((ρ h.1 : Aˣ) : A)
          = e i * ((ρ h.1 : Aˣ) : A) * ∑ j : Fin r, e j := by rw [he.complete, mul_one]
        _ = ∑ j : Fin r, e i * ((ρ h.1 : Aˣ) : A) * e j := by rw [Finset.mul_sum]
        _ = e i * ((ρ h.1 : Aˣ) : A) * e i := Finset.sum_eq_single i
          (fun j _ hji ↦ hoff h i j hji.symm) (fun hmem ↦ (hmem (Finset.mem_univ i)).elim)
    have hR : ((ρ h.1 : Aˣ) : A) * e i = e i * ((ρ h.1 : Aˣ) : A) * e i := by
      calc ((ρ h.1 : Aˣ) : A) * e i
          = (∑ j : Fin r, e j) * ((ρ h.1 : Aˣ) : A) * e i := by rw [he.complete, one_mul]
        _ = ∑ j : Fin r, e j * ((ρ h.1 : Aˣ) : A) * e i := by
          rw [Finset.sum_mul, Finset.sum_mul]
        _ = e i * ((ρ h.1 : Aˣ) : A) * e i := Finset.sum_eq_single i
          (fun j _ hji ↦ hoff h j i hji) (fun hmem ↦ (hmem (Finset.mem_univ i)).elim)
    exact hR.trans hL.symm

/-- When `H ≤ G` commutes with `CompleteOrthogonalIdempotents e` in `A`, any `A`-module `V`
splits as an `H`-invariant internal direct sum of the Peirce summands `e i • ⊤`. -/
theorem peirce_directSum_invariant_of_commute {A V G : Type*} [Ring A] [Algebra R A]
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V] [Group G]
    {e : Fin r → A} (he : CompleteOrthogonalIdempotents e) (ρ : G →* Aˣ) (H : Subgroup G)
    (hcomm : ∀ h : H, ∀ i : Fin r, Commute ((ρ h.1 : Aˣ) : A) (e i)) :
    DirectSum.IsInternal (fun i : Fin r ↦ (e i • (⊤ : Submodule R V))) ∧
    ∀ (i : Fin r) (h : H) (v : V),
      v ∈ e i • (⊤ : Submodule R V) → ((ρ h.1 : Aˣ) : A) • v ∈ e i • (⊤ : Submodule R V) := by
  refine ⟨TauCeti.isInternal_smul_top (S := R) (M := V) he, fun i h v hv ↦ ?_⟩
  rw [IsIdempotentElem.mem_smul_top_iff_smul_eq_self (he.idem i)] at hv ⊢
  rw [← mul_smul, ← (hcomm h i).eq, mul_smul, hv]

end GmaLocalRestriction

/-! ## Section 2: Henselian & CRT Idempotent Lifting and Unramified Split-Place Splitting -/

section HenselCrtSplitting

open Polynomial Matrix

section CommRingCrt

variable {R : Type*} [CommRing R]

private lemma isUnit_of_isUnit_quotientMk_of_le_jacobson {I : Ideal R} (hjac : I ≤ Ring.jacobson R)
    {x : R} (hx : IsUnit (Ideal.Quotient.mk I x)) : IsUnit x := by
  let _ : IsLocalHom (Ideal.Quotient.mk I) := _root_.isLocalHom_of_le_jacobson (I := I) hjac
  exact isUnit_of_map_unit (Ideal.Quotient.mk I) x hx

private lemma subsingleton_of_subsingleton_quotient_of_le_jacobson {I : Ideal R}
    (hjac : I ≤ Ring.jacobson R) [Subsingleton (R ⧸ I)] : Subsingleton R := by
  have htop : I = ⊤ := eq_top_iff.mpr fun x _ ↦
    Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _)
  have hjac' : (⊤ : Ideal R) ≤ Ideal.jacobson ⊥ := by
    rw [← htop]
    simpa only [Ideal.jacobson_bot] using hjac
  have hbot : (⊥ : Ideal R) = ⊤ := Ideal.jacobson_eq_top_iff.mp (top_le_iff.mp hjac')
  exact subsingleton_of_zero_eq_one (by
    have h1 : (1 : R) ∈ (⊥ : Ideal R) := by rw [hbot]; trivial
    exact ((Submodule.mem_bot R).mp h1).symm)

private lemma isCoprime_X_sub_C_of_isUnit_sub {a b : R} (hab : IsUnit (a - b)) :
    IsCoprime (X - C a) (X - C b) := by
  obtain ⟨u, hu⟩ := hab
  refine ⟨C (-(u⁻¹ : Rˣ).val), C (u⁻¹ : Rˣ).val, ?_⟩
  calc C (-(u⁻¹ : Rˣ).val) * (X - C a) + C (u⁻¹ : Rˣ).val * (X - C b)
      = C ((u⁻¹ : Rˣ).val * (a - b)) := by simp [C_mul, C_sub, C_neg]; ring
    _ = C 1 := by rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    _ = 1 := map_one C

/-- **Multi-root Henselian linear factorization**: over any commutative Henselian pair `(R, I)`,
a monic polynomial `P : R[X]` whose reduction modulo `I` splits as `∏ i, (X - C (α₀ i))` with
pairwise unit differences `IsUnit (α₀ i - α₀ j)` (`i ≠ j`) lifts uniquely to roots `α : Fin r → R`
with `mk I (α i) = α₀ i`, pairwise unit differences `IsUnit (α i - α j)`, and
`P = ∏ i, (X - C (α i))`. -/
theorem exists_roots_and_prod_eq_of_henselianRing (I : Ideal R) [HenselianRing R I] :
    ∀ {r : ℕ} (P : R[X]), P.Monic →
      ∀ (α₀ : Fin r → R ⧸ I),
        (∀ i j : Fin r, i ≠ j → IsUnit (α₀ i - α₀ j)) →
        P.map (Ideal.Quotient.mk I) = ∏ i : Fin r, (X - C (α₀ i)) →
        ∃! α : Fin r → R,
          (∀ i : Fin r, Ideal.Quotient.mk I (α i) = α₀ i) ∧
          (∀ i j : Fin r, i ≠ j → IsUnit (α i - α j)) ∧
          P = ∏ i : Fin r, (X - C (α i)) := by
  intro r
  induction r with
  | zero =>
    intro P hP α₀ _ hmap
    have hdeg0 : P.natDegree = 0 := by
      cases subsingleton_or_nontrivial (R ⧸ I) with
      | inl _ =>
        have _ : Subsingleton R :=
          subsingleton_of_subsingleton_quotient_of_le_jacobson (HenselianRing.jac (I := I))
        have hP0 : P = 0 := Subsingleton.elim P 0
        rw [hP0, natDegree_zero]
      | inr _ =>
        rw [← hP.natDegree_map (Ideal.Quotient.mk I), hmap]
        simp
    refine ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩, fun β _ ↦ funext fun i ↦ i.elim0⟩
    simpa using eq_one_of_monic_natDegree_zero hP hdeg0
  | succ r ih =>
    intro P hP α₀ hsep₀ hmap
    let g₀ : (R ⧸ I)[X] := X - C (α₀ 0)
    let h₀ : (R ⧸ I)[X] := ∏ j : Fin r, (X - C (α₀ j.succ))
    have hg₀ : g₀.Monic := monic_X_sub_C _
    have hh₀ : h₀.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _
    have hcop₀ : IsCoprime g₀ h₀ := IsCoprime.prod_right fun j _ ↦
      isCoprime_X_sub_C_of_isUnit_sub (hsep₀ 0 j.succ (Fin.succ_ne_zero j).symm)
    have hp₀ : P.map (Ideal.Quotient.mk I) = g₀ * h₀ := by
      rw [hmap, Fin.prod_univ_succ]
    obtain ⟨g, h, hg, hh, hgh, -, hgmap, hhmap⟩ := I.exists_monic_mul_eq hP hg₀ hh₀ hcop₀ hp₀
    have hjac : I ≤ Ring.jacobson R := HenselianRing.jac
    have hg_eq : g = X - C (-g.coeff 0) := by
      cases subsingleton_or_nontrivial (R ⧸ I) with
      | inl _ =>
        have _ : Subsingleton R := subsingleton_of_subsingleton_quotient_of_le_jacobson hjac
        exact Subsingleton.elim _ _
      | inr _ =>
        have hdeg1 : g.natDegree = 1 := by
          rw [← hg.natDegree_map (Ideal.Quotient.mk I), hgmap, natDegree_X_sub_C]
        ext k
        match k with
        | 0 => simp
        | 1 =>
          rw [coeff_sub, coeff_X_one, coeff_C_succ, sub_zero, ← hdeg1, hg.coeff_natDegree]
        | k + 2 =>
          rw [coeff_sub, coeff_X_of_ne_one (by omega), coeff_C_succ, sub_zero]
          exact coeff_eq_zero_of_natDegree_lt (by omega)
    let a₀ : R := -g.coeff 0
    have ha₀_mod : Ideal.Quotient.mk I a₀ = α₀ 0 := by
      have h0 := congrArg (fun q : (R ⧸ I)[X] ↦ q.coeff 0) hgmap
      simp only [g₀, coeff_map, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at h0
      rw [show a₀ = -g.coeff 0 from rfl, map_neg, h0, neg_neg]
    obtain ⟨α', ⟨hα'_mod, _, hα'_prod⟩, -⟩ :=
      ih h hh (α₀ ∘ Fin.succ) (fun i j hij ↦ hsep₀ i.succ j.succ (Fin.succ_injective _ |>.ne hij))
        hhmap
    let α : Fin (r + 1) → R := Fin.cons a₀ α'
    have hα_mod : ∀ i : Fin (r + 1), Ideal.Quotient.mk I (α i) = α₀ i :=
      Fin.cases ha₀_mod hα'_mod
    have hα_sep : ∀ i j : Fin (r + 1), i ≠ j → IsUnit (α i - α j) := fun i j hij ↦
      isUnit_of_isUnit_quotientMk_of_le_jacobson hjac
        (by rw [map_sub, hα_mod i, hα_mod j]; exact hsep₀ i j hij)
    have hα_prod : P = ∏ i : Fin (r + 1), (X - C (α i)) := by
      rw [← hgh, hg_eq, hα'_prod, Fin.prod_univ_succ]
      rfl
    refine ⟨α, ⟨hα_mod, hα_sep, hα_prod⟩, fun β ⟨hβ_mod, _, hβ_prod⟩ ↦ funext fun i ↦ ?_⟩
    have heval0 : P.eval (β i) = 0 := by
      rw [hβ_prod, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hα_prod, eval_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at heval0
    have hprod_unit : IsUnit (∏ j ∈ Finset.univ.erase i, (X - C (α j)).eval (β i)) := by
      refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun j hj ↦ ?_
      simp only [eval_sub, eval_X, eval_C]
      refine isUnit_of_isUnit_quotientMk_of_le_jacobson hjac ?_
      rw [map_sub, hβ_mod i, hα_mod j]
      exact hsep₀ i j (Finset.ne_of_mem_erase hj).symm
    have hsub0 : β i - α i = 0 := by
      simpa [eval_sub, eval_X, eval_C] using (hprod_unit.mul_left_eq_zero).mp heval0
    exact sub_eq_zero.mp hsub0

/-- **Lagrange interpolating polynomial** `L_i(X) = ∏_{j ≠ i} (α_i - α_j)⁻¹ (X - α_j)` over any
commutative ring `R` for pairwise unit-separated scalars `α : Fin r → R`. -/
@[expose]
def lagrangePoly {r : ℕ} (α : Fin r → R) (hsep : ∀ i j : Fin r, i ≠ j → IsUnit (α i - α j))
    (i : Fin r) : R[X] :=
  ∏ j : {j : Fin r // j ≠ i},
    C (((hsep i j.1 j.2.symm).unit⁻¹ : Rˣ) : R) * (X - C (α j.1))

/-- Evaluation of `lagrangePoly α hsep i` at `α i` equals `1`. -/
@[simp]
lemma lagrangePoly_eval_self {r : ℕ} (α : Fin r → R)
    (hsep : ∀ i j : Fin r, i ≠ j → IsUnit (α i - α j)) (i : Fin r) :
    (lagrangePoly α hsep i).eval (α i) = 1 := by
  dsimp only [lagrangePoly]
  rw [eval_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  set u : Rˣ := (hsep i j.1 j.2.symm).unit
  have hval : (u : R) = α i - α j.1 := IsUnit.unit_spec _
  rw [← hval, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- Evaluation of `lagrangePoly α hsep i` at `α k` (`k ≠ i`) equals `0`. -/
@[simp]
lemma lagrangePoly_eval_ne {r : ℕ} (α : Fin r → R)
    (hsep : ∀ i j : Fin r, i ≠ j → IsUnit (α i - α j)) {i k : Fin r} (hki : k ≠ i) :
    (lagrangePoly α hsep i).eval (α k) = 0 := by
  dsimp only [lagrangePoly]
  rw [eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨k, hki⟩ : {j : Fin r // j ≠ i})) ?_
  simp

/-- **Spectral Lagrange idempotent** `e_i = aeval F (lagrangePoly α hsep i)` in an `R`-algebra
`A`. -/
@[expose]
def lagrangeIdem {A : Type*} [Ring A] [Algebra R A] {r : ℕ} (α : Fin r → R)
    (hsep : ∀ i j : Fin r, i ≠ j → IsUnit (α i - α j)) (F : A) (i : Fin r) : A :=
  Polynomial.aeval F (lagrangePoly α hsep i)

private lemma prod_X_sub_C_dvd_of_forall_eval_eq_zero {r : ℕ} (α : Fin r → R)
    (hsep : ∀ i j : Fin r, i ≠ j → IsUnit (α i - α j)) {Q : R[X]}
    (heval : ∀ k : Fin r, Q.eval (α k) = 0) :
    (∏ k : Fin r, (X - C (α k))) ∣ Q :=
  Finset.prod_dvd_of_coprime
    (fun i _ j _ hij ↦ isCoprime_X_sub_C_of_isUnit_sub (hsep i j hij))
    (fun k _ ↦ Polynomial.dvd_iff_isRoot.mpr (heval k))

/-- **Complete orthogonal Lagrange idempotents**: whenever `F : A` is killed by
`∏ i, (X - C (α i))` with pairwise unit-separated `α : Fin r → R`, the elements
`lagrangeIdem α hsep F` form a complete orthogonal idempotent family projecting onto the
`α i`-eigenspaces and commuting with the centralizer of `F`. -/
theorem completeOrthogonalIdempotents_lagrangeIdem {A : Type*} [Ring A] [Algebra R A] {r : ℕ}
    (α : Fin r → R) (hsep : ∀ i j : Fin r, i ≠ j → IsUnit (α i - α j)) {F : A}
    (hkill : Polynomial.aeval F (∏ i : Fin r, (X - C (α i))) = 0) :
    CompleteOrthogonalIdempotents (lagrangeIdem α hsep F) ∧
    (∀ i : Fin r, F * lagrangeIdem α hsep F i = α i • lagrangeIdem α hsep F i) ∧
    (∀ i : Fin r, lagrangeIdem α hsep F i * F = α i • lagrangeIdem α hsep F i) ∧
    (∀ (x : A) (i : Fin r), Commute x F → Commute x (lagrangeIdem α hsep F i)) := by
  have haeval_zero_of_dvd : ∀ {Q : R[X]}, (∏ k : Fin r, (X - C (α k))) ∣ Q →
      Polynomial.aeval F Q = 0 := by
    rintro Q ⟨S, rfl⟩
    rw [map_mul, hkill, zero_mul]
  have hsum : ∑ i : Fin r, lagrangeIdem α hsep F i = 1 := by
    have hdvd : (∏ k : Fin r, (X - C (α k))) ∣ ((∑ i : Fin r, lagrangePoly α hsep i) - 1) :=
      prod_X_sub_C_dvd_of_forall_eval_eq_zero α hsep fun k ↦ by
        change Polynomial.evalRingHom (α k) ((∑ i : Fin r, lagrangePoly α hsep i) - 1) = 0
        rw [map_sub, map_sum, map_one, Finset.sum_eq_single k]
        · exact sub_eq_zero.mpr (lagrangePoly_eval_self α hsep k)
        · intro i _ hik
          exact lagrangePoly_eval_ne α hsep hik.symm
        · intro hmem
          exact (hmem (Finset.mem_univ k)).elim
    have h0 := haeval_zero_of_dvd hdvd
    rw [map_sub, map_sum, map_one, sub_eq_zero] at h0
    exact h0
  have horth : ∀ i j : Fin r, i ≠ j →
      lagrangeIdem α hsep F i * lagrangeIdem α hsep F j = 0 := by
    intro i j hij
    have hdvd : (∏ k : Fin r, (X - C (α k))) ∣
        (lagrangePoly α hsep i * lagrangePoly α hsep j) :=
      prod_X_sub_C_dvd_of_forall_eval_eq_zero α hsep fun k ↦ by
        rw [eval_mul]
        by_cases hki : k = i
        · subst hki
          rw [lagrangePoly_eval_ne α hsep hij, mul_zero]
        · rw [lagrangePoly_eval_ne α hsep hki, zero_mul]
    have h0 := haeval_zero_of_dvd hdvd
    rwa [map_mul] at h0
  have hidem : ∀ i : Fin r, IsIdempotentElem (lagrangeIdem α hsep F i) := fun i ↦ by
    change lagrangeIdem α hsep F i * lagrangeIdem α hsep F i = lagrangeIdem α hsep F i
    have h1 : lagrangeIdem α hsep F i * (∑ j : Fin r, lagrangeIdem α hsep F j) =
        lagrangeIdem α hsep F i := by rw [hsum, mul_one]
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji ↦ horth i j hji.symm)
      (fun hmem ↦ (hmem (Finset.mem_univ i)).elim)] at h1
    exact h1
  have heigL : ∀ i : Fin r, F * lagrangeIdem α hsep F i = α i • lagrangeIdem α hsep F i := by
    intro i
    have hdvd : (∏ k : Fin r, (X - C (α k))) ∣ ((X - C (α i)) * lagrangePoly α hsep i) :=
      prod_X_sub_C_dvd_of_forall_eval_eq_zero α hsep fun k ↦ by
        rw [eval_mul, eval_sub, eval_X, eval_C]
        by_cases hki : k = i
        · subst hki; rw [sub_self, zero_mul]
        · rw [lagrangePoly_eval_ne α hsep hki, mul_zero]
    have h0 := haeval_zero_of_dvd hdvd
    rw [map_mul, map_sub, aeval_X, aeval_C, sub_mul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, sub_eq_zero] at h0
    exact h0
  have heigR : ∀ i : Fin r, lagrangeIdem α hsep F i * F = α i • lagrangeIdem α hsep F i := by
    intro i
    have hcomm_i : Commute F (lagrangeIdem α hsep F i) := by
      have h := (Commute.all (X : R[X]) (lagrangePoly α hsep i)).map (aeval F)
      simpa [lagrangeIdem] using h
    rw [← hcomm_i.eq, heigL i]
  have hcomm_cent : ∀ (x : A) (i : Fin r), Commute x F → Commute x (lagrangeIdem α hsep F i) := by
    intro x i hx
    dsimp only [lagrangeIdem]
    induction (lagrangePoly α hsep i) using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
    | monomial n c =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact (hx.pow_right n).smul_right c
  exact ⟨⟨⟨hidem, fun _ _ hij ↦ horth _ _ hij⟩, hsum⟩, heigL, heigR, hcomm_cent⟩


end CommRingCrt


end HenselCrtSplitting

/-! ## Section 3: Non-Vacuity Examples -/

section NonVacuity

example :
    let F : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![1, 2]
    let α : Fin 2 → ℚ := ![1, 2]
    have hsep : ∀ i j : Fin 2, i ≠ j → IsUnit (α i - α j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · norm_num [α]
      · norm_num [α]
      · exact (hij rfl).elim
    CompleteOrthogonalIdempotents (lagrangeIdem α hsep F) := by
  intro F α hsep
  have hkill : Polynomial.aeval F (∏ i : Fin 2, (Polynomial.X - Polynomial.C (α i))) = 0 := by
    rw [Fin.prod_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F, α, Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Fin.sum_univ_two]
  exact (completeOrthogonalIdempotents_lagrangeIdem α hsep hkill).1

example :
    let E₀ : GenMatrixAlgebra ℚ 2 (fun _ _ ↦ ℚ) :=
      { mulMap := fun i j k ↦
          if i = j ∨ j = k then LinearMap.mul ℚ ℚ else 0
        diagEquiv := fun _ ↦ LinearEquiv.refl ℚ ℚ
        mul_diag_left := fun i j c x ↦ by simp
        mul_diag_right := fun i j x c ↦ by simp [mul_comm]
        diagEquiv_mul := fun i a b ↦ by simp
        mulMap_assoc := fun i j k l a b c ↦ by
          fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
            simp [mul_assoc]
        trace_symm := fun i j a b ↦ by
          fin_cases i <;> fin_cases j <;> simp [mul_comm] }
    E₀.totalReducibilityIdeal = ⊥ := by
  intro E₀
  refine eq_bot_iff.mpr (iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hij ↦ ?_)
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have hne : ¬(i = j ∨ j = i) := fun h ↦ h.elim hij hij.symm
  dsimp only [E₀]
  simp [hne]

end NonVacuity

end PaperLib.GmaLocalSplitting

end
