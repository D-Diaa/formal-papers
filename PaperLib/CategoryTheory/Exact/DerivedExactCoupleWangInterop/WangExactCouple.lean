/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SpectralSequence.ExactCouple
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Wang

import PaperLib.AlgebraicTopology.Singular.WangSequence.MappingTorusWang
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.MappingTorus.Naturality
import TauCeti.AlgebraicTopology.Singular.MappingTorus.Refl
import TauCeti.AlgebraicTopology.Singular.Point

/-!
# Wang Exact Couples, Derived Collapse, and One-Point Fiber Sharpness

This module (in `namespace PaperLib.CategoryTheory.Exact`) packages `ℕ`-graded long exact
triangles of `R`-modules into integer-graded Massey exact couples
`CategoryTheory.ExactCouple.{v} R ℤ 0 0 (-1)` and instantiates the construction on the
singular-homology Wang exact triangle of a mapping torus `TauCeti.MappingTorus φ`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.Exact.natZeroPad`,
  `PaperLib.CategoryTheory.Exact.natZeroPadMap`,
  `PaperLib.CategoryTheory.Exact.natZeroPadShiftDown`:
  zero-padding of `ℕ`-graded `R`-module families and degree-`0` / degree-`(-1)` morphism families
  to `ℤ`.
* `PaperLib.CategoryTheory.Exact.natExactTriangleToExactCouple`,
  `PaperLib.CategoryTheory.Exact.natExactTriangleToExactCoupleHom`:
  functorial packaging of `ℕ`-graded exact triangles and commuting morphism families into
  `CategoryTheory.ExactCouple.{v} R ℤ 0 0 (-1)`.
* `PaperLib.CategoryTheory.Exact.wangTriangleToExactCouple`,
  `PaperLib.CategoryTheory.Exact.wangTriangleToExactCoupleHom`:
  the Wang exact couple of a mapping torus and its semiconjugacy morphisms.
* `PaperLib.CategoryTheory.Exact.uniqueFiberHomologyZeroIso`:
  canonical degree-`0` singular homology isomorphism `H₀(F; M) ≅ M` for a one-point fiber.

## Main results

* `PaperLib.CategoryTheory.Exact.exactCouple_firstDifferential_sq_zero`,
  `PaperLib.CategoryTheory.Exact.exactCouple_triangle_vanishing`,
  `PaperLib.CategoryTheory.Exact.exactCouple_incoming_triple_vanishing`,
  `PaperLib.CategoryTheory.Exact.exactCouple_firstDifferential_naturality`,
  `PaperLib.CategoryTheory.Exact.exactCouple_pageOne_d_eq`,
  `PaperLib.CategoryTheory.Exact.exactCouple_not_isCollapsedFrom_one_of_d_ne_zero`:
  square-zero law, page-`1` differential agreement, vanishing identities, differential naturality,
  and non-collapse criteria for any Massey exact couple.
* `PaperLib.CategoryTheory.Exact.isZero_derivedA_iff_i_eq_zero`,
  `PaperLib.CategoryTheory.Exact.isZero_derivedE_of_i_eq_zero`,
  `PaperLib.CategoryTheory.Exact.derivedCouple_zero_of_i_eq_zero`:
  vanishing of the derived couple and collapse of `toSpectralSequence` from page `2` whenever
  `C.i = 0`.
* `PaperLib.CategoryTheory.Exact.wangδ_comp_fibreInclusion_sq_zero`,
  `PaperLib.CategoryTheory.Exact.wangδ_comp_fibreInclusion_naturality_semiconj`,
  `PaperLib.CategoryTheory.Exact.wangTriangleToExactCoupleHom_id`,
  `PaperLib.CategoryTheory.Exact.wangTriangleToExactCoupleHom_comp`:
  square-zero law and semiconjugacy functoriality on Wang exact couples, derived couples, and
  spectral sequences.
* `PaperLib.CategoryTheory.Exact.wangTriangleToExactCouple_refl_i_eq_zero`,
  `PaperLib.CategoryTheory.Exact.wangTriangleToExactCouple_refl_derived_isZero`,
  `PaperLib.CategoryTheory.Exact.wangTriangleToExactCouple_refl_isCollapsedFrom_two`,
  `PaperLib.CategoryTheory.Exact.isZero_uniqueFiber_homology_succ`,
  `PaperLib.CategoryTheory.Exact.isIso_wangTriangle_refl_d_one_of_unique`,
  `PaperLib.CategoryTheory.Exact.wangTriangleToExactCouple_refl_not_isCollapsedFrom_one_of_unique`:
  page-`2` collapse for the identity monodromy `Homeomorph.refl F`, vanishing of positive-degree
  one-point fiber homology, and sharpness of page-`2` collapse on one-point fibers with nontrivial
  coefficients.

## References

* W. S. Massey, *Exact Couples in Algebraic Topology (Parts I and II)*, Ann. of Math. 56 (1952),
  no. 2, 363–396, doi:10.2307/1969805.
* H.-C. Wang, *The homology groups of the fibre bundles over a sphere*, Duke Math. J. 16 (1949),
  no. 1, 33–43, doi:10.1215/s0012-7094-49-01603-8.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, doi:10.1017/cbo9780511626289,
  ISBN 0-521-56759-9.
* S. Mac Lane, *Homology*, Grundlehren der mathematischen Wissenschaften 114, Springer, 1963,
  doi:10.1007/978-3-642-62029-4.
-/

public section
noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Limits ZeroObject
open PaperLib.AlgebraicTopology.MappingTorusWang
open TauCeti TauCeti.MappingTorus

namespace PaperLib.CategoryTheory.Exact

universe w v u

/-! ### 1. General Exact-Couple Differential, Incoming-Map, and Collapse Lemmas -/

section GeneralExactCouple

variable {R : Type u} [Ring R] {κ : Type w} [AddCommGroup κ] {degI degJ degK : κ}

/-- For any Massey exact couple `C`, the first differential `C.d p` factors as
`C.k p ≫ C.j (p + degK) ≫ eqToHom _`, squares to zero (`C.d p ≫ C.d (p + (degK + degJ)) = 0`),
and coincides with the page-complex differential `C.page.d p (p + (degK + degJ))`. -/
theorem exactCouple_firstDifferential_sq_zero (C : ExactCouple.{v} R κ degI degJ degK) (p : κ) :
    C.d p = C.k p ≫ C.j (p + degK) ≫ eqToHom (congrArg C.E (add_assoc p degK degJ)) ∧
      C.d p ≫ C.d (p + (degK + degJ)) = 0 ∧
      C.page.d p (p + (degK + degJ)) = C.d p :=
  ⟨C.d_def p, C.d_comp_d_shift p, C.page_d_self p⟩

/-- Consecutive two-step composites around any Massey exact couple vanish. -/
theorem exactCouple_triangle_vanishing (C : ExactCouple.{v} R κ degI degJ degK) (p : κ) :
    C.i p ≫ C.j (p + degI) = 0 ∧ C.j p ≫ C.k (p + degJ) = 0 ∧ C.k p ≫ C.i (p + degK) = 0 :=
  ⟨C.i_comp_j p, C.j_comp_k p, C.k_comp_i p⟩

/-- Incoming two-step and three-step composites built from `iIn`, `jIn`, and `kIn` vanish. -/
theorem exactCouple_incoming_triple_vanishing (C : ExactCouple.{v} R κ degI degJ degK) (p : κ) :
    (C.iIn p ≫ C.j p = 0 ∧ C.jIn p ≫ C.k p = 0 ∧ C.kIn p ≫ C.i p = 0) ∧
      (C.iIn p ≫ C.j p ≫ C.k (p + degJ) = 0 ∧ C.kIn p ≫ C.i p ≫ C.j (p + degI) = 0) :=
  ⟨⟨C.iIn_comp_j p, C.jIn_comp_k p, C.kIn_comp_i p⟩,
    ⟨by rw [C.j_comp_k p, comp_zero], by rw [C.i_comp_j p, comp_zero]⟩⟩

/-- Morphisms of exact couples intertwine the first differentials `C₁.d` and `C₂.d`. -/
@[reassoc]
theorem exactCouple_firstDifferential_naturality {C₁ C₂ : ExactCouple.{v} R κ degI degJ degK}
    (f : C₁ ⟶ C₂) (p : κ) :
    f.fE p ≫ C₂.d p = C₁.d p ≫ f.fE (p + (degK + degJ)) :=
  f.fE_comp_d p

private lemma castDegK_d (C : ExactCouple.{v} R κ degI degJ degK) {degK' : κ} (h : degK = degK')
    (p : κ) :
    (C.castDegK h).d p = C.d p ≫ eqToHom (congrArg (fun t ↦ C.E (p + (t + degJ))) h) := by
  subst h
  change (C.k p ≫ eqToHom rfl) ≫ C.j (p + degK) ≫ eqToHom _ = C.d p ≫ eqToHom rfl
  simp [ExactCouple.d_def]

private lemma exactCouple_d_eqToHom (C : ExactCouple.{v} R κ degI degJ degK) {p q : κ} (h : p = q) :
    eqToHom (congrArg C.E h) ≫ C.d q =
      C.d p ≫ eqToHom (congrArg C.E (congrArg (· + (degK + degJ)) h)) := by
  subst h; simp

/-- On page `1` of `C.toSpectralSequence`, the differential at index `p` agrees with `C.d p` up to
the canonical `eqToHom` identifying the shifted target indices. -/
theorem exactCouple_pageOne_d_eq (C : ExactCouple.{v} R κ degI degJ degK) (p : κ) :
    (C.toSpectralSequence.page 1 le_rfl).d p (p + (degK - (1 - 1 : ℤ) • degI + degJ)) =
      C.d p ≫ eqToHom (congrArg C.E (by rw [sub_self, zero_zsmul]; abel)) := by
  have h1 : (C.toSpectralSequence.page 1 le_rfl).d p (p + (degK - (1 - 1 : ℤ) • degI + degJ)) =
      (C.pageCouple 1 le_rfl).d p := ExactCouple.page_d_self (C.pageCouple 1 le_rfl) p
  have h2 := castDegK_d (C.iteratedDerived 0)
    (ExactCouple.nsmul_toNat_eq_zsmul (degI := degI) (degK := degK) le_rfl) p
  have h3 := castDegK_d C (by simp : degK = degK - 0 • degI) p
  rw [h1, show (C.pageCouple 1 le_rfl).d p = _ from h2,
    show (C.iteratedDerived 0).d p = _ from h3, Category.assoc, eqToHom_trans]

/-- If `C.d p ≠ 0` for some index `p`, then `C.toSpectralSequence` does not collapse at page `1`. -/
theorem exactCouple_not_isCollapsedFrom_one_of_d_ne_zero (C : ExactCouple.{v} R κ degI degJ degK)
    {p : κ} (hd : C.d p ≠ 0) :
    ¬ C.toSpectralSequence.IsCollapsedFrom 1 le_rfl := by
  intro hcol
  have hzero := hcol 1 le_rfl p (p + (degK - (1 - 1 : ℤ) • degI + degJ))
  rw [exactCouple_pageOne_d_eq C p] at hzero
  exact hd ((cancel_mono (eqToHom (congrArg C.E (by simp : p + (degK + degJ) =
    p + (degK - (1 - 1 : ℤ) • degI + degJ))))).mp (hzero.trans zero_comp.symm))

/-- The derived module `C.derivedA p` is zero if and only if `C.i p = 0`. -/
theorem isZero_derivedA_iff_i_eq_zero (C : ExactCouple.{v} R κ degI degJ degK) (p : κ) :
    IsZero (C.derivedA p) ↔ C.i p = 0 := by
  constructor
  · intro hA; rw [← C.rangeProj_comp_rangeIncl p, hA.eq_of_tgt (C.rangeProj p) 0, zero_comp]
  · intro hi
    rw [IsZero.iff_id_eq_zero]
    apply ModuleCat.hom_ext; ext x
    obtain ⟨a, ha⟩ := x.2
    exact Subtype.ext (by change x.1 = 0; rw [← ha, hi]; rfl)

/-- If `C.i p = 0` for every index `p`, then every derived page module `C.derived.E p` is zero. -/
theorem isZero_derivedE_of_i_eq_zero (C : ExactCouple.{v} R κ degI degJ degK)
    (hi : ∀ p, C.i p = 0) (p : κ) :
    IsZero (C.derived.E p) := by
  have hA : ∀ q, IsZero (C.derivedA q) := fun q ↦ (isZero_derivedA_iff_i_eq_zero C q).mpr (hi q)
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext; ext x
  have hk0 : (C.derived.k p) x = 0 := by
    rw [(hA (p + (degK - degI))).eq_of_tgt (C.derived.k p) 0]; rfl
  obtain ⟨a, ha⟩ := (C.derived.exact_jIn_k p x).mp hk0
  have hx : x = 0 := by rw [← ha, (hA (p - degJ)).eq_of_src (C.derived.jIn p) 0]; rfl
  simpa using hx

/-- If `C.i p = 0` for every index `p`, then the entire derived exact couple vanishes and
`C.toSpectralSequence` collapses from page `2`. -/
theorem derivedCouple_zero_of_i_eq_zero (C : ExactCouple.{v} R κ degI degJ degK)
    (hi : ∀ p, C.i p = 0) :
    (∀ p, IsZero (C.derivedA p)) ∧ (∀ p, C.derivedI p = 0) ∧ (∀ p, C.derivedJ p = 0) ∧
      (∀ p, C.derivedK p = 0) ∧ (∀ p, IsZero (C.derived.E p)) ∧
      C.toSpectralSequence.IsCollapsedFrom 2 (by lia) := by
  have hA : ∀ p, IsZero (C.derivedA p) := fun p ↦ (isZero_derivedA_iff_i_eq_zero C p).mpr (hi p)
  have hcol : C.toSpectralSequence.IsCollapsedFrom 2 (by lia) := by
    refine ExactCouple.isCollapsedFrom_of_iteratedDerived_k_eq_zero 1 fun p ↦ ?_
    change (C.iteratedDerived 0).derivedK p ≫ _ = 0
    have hA0 : IsZero ((C.iteratedDerived 0).derivedA (p + (degK - 0 • degI - degI))) :=
      (isZero_derivedA_iff_i_eq_zero (C.iteratedDerived 0) _).mpr (hi _)
    rw [hA0.eq_of_tgt ((C.iteratedDerived 0).derivedK p) 0, zero_comp]
  exact ⟨hA, fun p ↦ (hA p).eq_of_src _ _, fun p ↦ (hA p).eq_of_src _ _,
    fun p ↦ (hA (p + (degK - degI))).eq_of_tgt _ _, isZero_derivedE_of_i_eq_zero C hi, hcol⟩

end GeneralExactCouple

/-! ### 2. Packaging `ℕ`-Graded Exact Triangles into `ExactCouple` -/

section NatExactTriangle

variable {R : Type u} [Ring R]

/-- Convert categorical `ShortComplex.Exact` in `ModuleCat.{v} R` into `Function.Exact`. -/
theorem functionExact_of_shortComplex_exact {S : ShortComplex (ModuleCat.{v} R)} (hS : S.Exact) :
    Function.Exact S.f.hom S.g.hom :=
  fun x ↦ ⟨(S.moduleCat_exact_iff.mp hS) x, fun ⟨y, hy⟩ ↦ by
    rw [← hy, ← ModuleCat.comp_apply, S.zero]; rfl⟩

/-- An epimorphism followed by the zero morphism is exact in `ModuleCat.{v} R`. -/
theorem functionExact_of_epi_zero {X Y Z : ModuleCat.{v} R} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Epi f] (hg : g = 0) : Function.Exact f.hom g.hom :=
  fun y ↦ ⟨fun _ ↦ ((ModuleCat.epi_iff_surjective f).mp inferInstance) y,
    fun _ ↦ by rw [hg, ModuleCat.hom_zero, LinearMap.zero_apply]⟩

/-- Any pair of composable morphisms through a zero object is exact in `ModuleCat.{v} R`. -/
theorem functionExact_of_isZero_middle {X Y Z : ModuleCat.{v} R} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hY : IsZero Y) : Function.Exact f.hom g.hom :=
  fun y ↦ ⟨fun _ ↦ ⟨0, by
      rw [map_zero]; simpa using (congrArg (fun φ : Y ⟶ Y ↦ φ y) (hY.eq_of_tgt (𝟙 Y) 0)).symm⟩,
    fun _ ↦ by rw [hY.eq_of_src g 0, ModuleCat.hom_zero, LinearMap.zero_apply]⟩

/-- Postcomposing the first map and precomposing the second with inverse `eqToHom` preserves
`Function.Exact`. -/
theorem functionExact_eqToHom_middle {X Y₁ Y₂ Z : ModuleCat.{v} R} (e : Y₁ = Y₂)
    (f : X ⟶ Y₁) (g : Y₂ ⟶ Z) (h : Function.Exact f.hom (eqToHom e ≫ g).hom) :
    Function.Exact (f ≫ eqToHom e).hom g.hom := by
  subst e; simpa using h

/-- Postcomposing the second map with `eqToHom` preserves `Function.Exact`. -/
theorem functionExact_comp_eqToHom {X Y Z₁ Z₂ : ModuleCat.{v} R} (e : Z₁ = Z₂)
    (f : X ⟶ Y) (g : Y ⟶ Z₁) (h : Function.Exact f.hom g.hom) :
    Function.Exact f.hom (g ≫ eqToHom e).hom := by
  subst e; simpa using h

/-- Extend an `ℕ`-indexed family of `R`-modules to `ℤ` by placing `0` in negative degrees. -/
@[expose] def natZeroPad (X : ℕ → ModuleCat.{v} R) : ℤ → ModuleCat.{v} R
  | .ofNat n => X n | .negSucc _ => (0 : ModuleCat.{v} R)

/-- Definitional characterization of `natZeroPad`. -/
theorem natZeroPad_def (X : ℕ → ModuleCat.{v} R) :
    natZeroPad X = fun p ↦ match p with
      | .ofNat n => X n | .negSucc _ => (0 : ModuleCat.{v} R) := rfl

/-- On nonnegative integers, `natZeroPad X` recovers `X n`. -/
@[simp] theorem natZeroPad_natCast (X : ℕ → ModuleCat.{v} R) (n : ℕ) :
    natZeroPad X (n : ℤ) = X n := rfl

/-- On negative integers `Int.negSucc m`, `natZeroPad X` is `0`. -/
@[simp] theorem natZeroPad_negSucc (X : ℕ → ModuleCat.{v} R) (m : ℕ) :
    natZeroPad X (Int.negSucc m) = (0 : ModuleCat.{v} R) := rfl

/-- Extend a degree-`0` family of module morphisms on `ℕ` to `natZeroPad`. -/
@[expose] def natZeroPadMap {X Y : ℕ → ModuleCat.{v} R} (f : ∀ n, X n ⟶ Y n) :
    ∀ p : ℤ, natZeroPad X p ⟶ natZeroPad Y p
  | .ofNat n => f n | .negSucc _ => 0

/-- Definitional characterization of `natZeroPadMap`. -/
theorem natZeroPadMap_def {X Y : ℕ → ModuleCat.{v} R} (f : ∀ n, X n ⟶ Y n) (p : ℤ) :
    natZeroPadMap f p = match p with | .ofNat n => f n | .negSucc _ => 0 := rfl

/-- On nonnegative integers, `natZeroPadMap f` recovers `f n`. -/
@[simp] theorem natZeroPadMap_natCast {X Y : ℕ → ModuleCat.{v} R} (f : ∀ n, X n ⟶ Y n) (n : ℕ) :
    natZeroPadMap f (n : ℤ) = f n := rfl

/-- On negative integers, `natZeroPadMap f` is `0`. -/
@[simp] theorem natZeroPadMap_negSucc {X Y : ℕ → ModuleCat.{v} R} (f : ∀ n, X n ⟶ Y n) (m : ℕ) :
    natZeroPadMap f (Int.negSucc m) = 0 := rfl

/-- Naturality of `natZeroPadMap` with respect to `eqToHom` index rewrites. -/
theorem natZeroPadMap_eqToHom {X Y : ℕ → ModuleCat.{v} R} (f : ∀ n, X n ⟶ Y n)
    {p q : ℤ} (h : p = q) :
    eqToHom (congrArg (natZeroPad X) h) ≫ natZeroPadMap f q =
      natZeroPadMap f p ≫ eqToHom (congrArg (natZeroPad Y) h) := by
  subst h; simp

/-- Extend a degree-`(-1)` connecting family `k : ∀ n, E (n + 1) ⟶ A n` to `natZeroPad`. -/
@[expose] def natZeroPadShiftDown {A E : ℕ → ModuleCat.{v} R} (k : ∀ n, E (n + 1) ⟶ A n) :
    ∀ p : ℤ, natZeroPad E p ⟶ natZeroPad A (p + (-1))
  | .ofNat 0 => 0
  | .ofNat (n + 1) =>
      k n ≫ eqToHom (congrArg (natZeroPad A)
        (by simp [Int.ofNat_eq_natCast] : (n : ℤ) = Int.ofNat (n + 1) + (-1)))
  | .negSucc _ => 0

/-- Definitional characterization of `natZeroPadShiftDown`. -/
theorem natZeroPadShiftDown_def {A E : ℕ → ModuleCat.{v} R} (k : ∀ n, E (n + 1) ⟶ A n) (p : ℤ) :
    natZeroPadShiftDown k p = match p with
      | .ofNat 0 => 0
      | .ofNat (n + 1) =>
          k n ≫ eqToHom (congrArg (natZeroPad A)
            (by simp [Int.ofNat_eq_natCast] : (n : ℤ) = Int.ofNat (n + 1) + (-1)))
      | .negSucc _ => 0 := rfl

/-- At degree `0`, `natZeroPadShiftDown k` vanishes. -/
@[simp] theorem natZeroPadShiftDown_zero {A E : ℕ → ModuleCat.{v} R} (k : ∀ n, E (n + 1) ⟶ A n) :
    natZeroPadShiftDown k 0 = 0 := rfl

/-- At degree `n + 1`, `natZeroPadShiftDown k` is `k n` followed by the degree-index `eqToHom`. -/
@[simp] theorem natZeroPadShiftDown_natCast_add_one {A E : ℕ → ModuleCat.{v} R}
    (k : ∀ n, E (n + 1) ⟶ A n) (n : ℕ) :
    natZeroPadShiftDown k ((n : ℤ) + 1) =
      k n ≫ eqToHom (congrArg (natZeroPad A) (by omega : (n : ℤ) = ((n : ℤ) + 1) + (-1))) := rfl

/-- On negative integers, `natZeroPadShiftDown k` vanishes. -/
@[simp] theorem natZeroPadShiftDown_negSucc {A E : ℕ → ModuleCat.{v} R} (k : ∀ n, E (n + 1) ⟶ A n)
    (m : ℕ) : natZeroPadShiftDown k (Int.negSucc m) = 0 := rfl

/-- Naturality of `natZeroPadShiftDown` with respect to `eqToHom` index rewrites. -/
theorem natZeroPadShiftDown_eqToHom {A E : ℕ → ModuleCat.{v} R} (k : ∀ n, E (n + 1) ⟶ A n)
    {p q : ℤ} (h : p = q) :
    eqToHom (congrArg (natZeroPad E) h) ≫ natZeroPadShiftDown k q =
      natZeroPadShiftDown k p ≫ eqToHom (congrArg (natZeroPad A) (congrArg (· + (-1)) h)) := by
  subst h; simp

/-- Package an `ℕ`-graded exact triangle `(A, E, i, j, k)` with `Epi (j 0)` into a Massey exact
couple `ExactCouple.{v} R ℤ 0 0 (-1)` vanishing in negative degrees. -/
@[expose] def natExactTriangleToExactCouple
    (A E : ℕ → ModuleCat.{v} R)
    (i : ∀ n, A n ⟶ A n) (j : ∀ n, A n ⟶ E n) (k : ∀ n, E (n + 1) ⟶ A n)
    (h_ij : ∀ n, Function.Exact (i n).hom (j n).hom)
    (h_jk : ∀ n, Function.Exact (j (n + 1)).hom (k n).hom)
    (h_ki : ∀ n, Function.Exact (k n).hom (i n).hom) (hj0 : Epi (j 0)) :
    ExactCouple.{v} R ℤ 0 0 (-1) where
  A := natZeroPad A
  E := natZeroPad E
  i p := natZeroPadMap i p ≫ eqToHom (congrArg (natZeroPad A) (add_zero p).symm)
  j p := natZeroPadMap j p ≫ eqToHom (congrArg (natZeroPad E) (add_zero p).symm)
  k := natZeroPadShiftDown k
  exact_ij p := by
    cases p with
    | ofNat n =>
      refine functionExact_eqToHom_middle (congrArg (natZeroPad A) (add_zero (Int.ofNat n)).symm)
        _ _ ?_
      rw [← Category.assoc, natZeroPadMap_eqToHom j (add_zero (Int.ofNat n)).symm, Category.assoc,
        eqToHom_trans]
      exact functionExact_comp_eqToHom _ (i n) (j n) (h_ij n)
    | negSucc m =>
      exact functionExact_of_isZero_middle _ _
        (by rw [add_zero, natZeroPad_negSucc]; exact Limits.isZero_zero (ModuleCat.{v} R))
  exact_jk p := by
    cases p with
    | ofNat n =>
      cases n with
      | zero =>
        refine functionExact_eqToHom_middle
          (congrArg (natZeroPad E) (add_zero (Int.ofNat 0)).symm) _ _ ?_
        have hzero : eqToHom (congrArg (natZeroPad E) (add_zero (Int.ofNat 0)).symm) ≫
            natZeroPadShiftDown k (Int.ofNat 0 + 0) = 0 := by
          rw [natZeroPadShiftDown_eqToHom k (add_zero (Int.ofNat 0)).symm]
          change natZeroPadShiftDown k 0 ≫ _ = 0; rw [natZeroPadShiftDown_zero, zero_comp]
        exact @functionExact_of_epi_zero _ _ _ _ _ (j 0) _ hj0 hzero
      | succ n =>
        refine functionExact_eqToHom_middle
          (congrArg (natZeroPad E) (add_zero (Int.ofNat (n + 1))).symm) _ _ ?_
        rw [natZeroPadShiftDown_eqToHom k (add_zero (Int.ofNat (n + 1))).symm]
        have hn : (n : ℤ) = Int.ofNat (n + 1) + (-1) := by simp [Int.ofNat_eq_natCast]
        have hcomp : natZeroPadShiftDown k (Int.ofNat (n + 1)) ≫
            eqToHom (congrArg (natZeroPad A)
              (congrArg (· + (-1)) (add_zero (Int.ofNat (n + 1))).symm)) =
            k n ≫ eqToHom (congrArg (natZeroPad A)
              (hn.trans (congrArg (· + (-1)) (add_zero (Int.ofNat (n + 1))).symm))) := by
          change (k n ≫ eqToHom _) ≫ eqToHom _ = _
          exact (Category.assoc _ _ _).trans (congrArg (k n ≫ ·) (eqToHom_trans _ _))
        rw [hcomp]; exact functionExact_comp_eqToHom _ (j (n + 1)) (k n) (h_jk n)
    | negSucc m =>
      exact functionExact_of_isZero_middle _ _
        (by rw [add_zero, natZeroPad_negSucc]; exact Limits.isZero_zero (ModuleCat.{v} R))
  exact_ki p := by
    cases p with
    | ofNat n =>
      cases n with
      | zero =>
        exact functionExact_of_isZero_middle _ _ (by
          have h : Int.ofNat 0 + (-1) = Int.negSucc 0 := rfl
          rw [h, natZeroPad_negSucc]; exact Limits.isZero_zero (ModuleCat.{v} R))
      | succ n =>
        have hn : (n : ℤ) = Int.ofNat (n + 1) + (-1) := by simp [Int.ofNat_eq_natCast]
        refine functionExact_eqToHom_middle (congrArg (natZeroPad A) hn) _ _ ?_
        rw [← Category.assoc, natZeroPadMap_eqToHom i hn, Category.assoc, eqToHom_trans]
        exact functionExact_comp_eqToHom _ (k n) (i n) (h_ki n)
    | negSucc m =>
      exact functionExact_of_isZero_middle _ _ (by
        have h : Int.negSucc m + (-1) = Int.negSucc (m + 1) := by omega
        rw [h, natZeroPad_negSucc]; exact Limits.isZero_zero (ModuleCat.{v} R))

section NatExactTriangleSimp

variable (A E : ℕ → ModuleCat.{v} R)
variable (i : ∀ n, A n ⟶ A n) (j : ∀ n, A n ⟶ E n) (k : ∀ n, E (n + 1) ⟶ A n)
variable (h_ij : ∀ n, Function.Exact (i n).hom (j n).hom)
variable (h_jk : ∀ n, Function.Exact (j (n + 1)).hom (k n).hom)
variable (h_ki : ∀ n, Function.Exact (k n).hom (i n).hom) (hj0 : Epi (j 0))

/-- Definitional characterization of the fields of `natExactTriangleToExactCouple`. -/
theorem natExactTriangleToExactCouple_def :
    (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).A = natZeroPad A ∧
      (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).E = natZeroPad E ∧
      (∀ p, (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).i p =
        natZeroPadMap i p ≫ eqToHom (congrArg (natZeroPad A) (add_zero p).symm)) ∧
      (∀ p, (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).j p =
        natZeroPadMap j p ≫ eqToHom (congrArg (natZeroPad E) (add_zero p).symm)) ∧
      (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).k =
        natZeroPadShiftDown k :=
  ⟨rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩

/-- Nonnegative-degree `A`-component of `natExactTriangleToExactCouple`. -/
@[simp] theorem natExactTriangleToExactCouple_A_natCast (n : ℕ) :
    (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).A (n : ℤ) = A n := rfl

/-- Negative-degree `A`-component of `natExactTriangleToExactCouple`. -/
@[simp] theorem natExactTriangleToExactCouple_A_negSucc (m : ℕ) :
    (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).A (Int.negSucc m) =
      (0 : ModuleCat.{v} R) := rfl

/-- Nonnegative-degree `E`-component of `natExactTriangleToExactCouple`. -/
@[simp] theorem natExactTriangleToExactCouple_E_natCast (n : ℕ) :
    (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).E (n : ℤ) = E n := rfl

/-- Negative-degree `E`-component of `natExactTriangleToExactCouple`. -/
@[simp] theorem natExactTriangleToExactCouple_E_negSucc (m : ℕ) :
    (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).E (Int.negSucc m) =
      (0 : ModuleCat.{v} R) := rfl

/-- Nonnegative-degree `i`-component of `natExactTriangleToExactCouple`. -/
@[simp] theorem natExactTriangleToExactCouple_i_natCast (n : ℕ) :
    (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).i (n : ℤ) =
      i n ≫ eqToHom (congrArg (natZeroPad A) (add_zero (n : ℤ)).symm) := rfl

/-- Negative-degree `i`-component of `natExactTriangleToExactCouple`. -/
@[simp] theorem natExactTriangleToExactCouple_i_negSucc (m : ℕ) :
    (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).i (Int.negSucc m) = 0 := by
  change (0 : (0 : ModuleCat.{v} R) ⟶ (0 : ModuleCat.{v} R)) ≫ _ = 0
  exact zero_comp

/-- Nonnegative-degree `j`-component of `natExactTriangleToExactCouple`. -/
@[simp] theorem natExactTriangleToExactCouple_j_natCast (n : ℕ) :
    (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).j (n : ℤ) =
      j n ≫ eqToHom (congrArg (natZeroPad E) (add_zero (n : ℤ)).symm) := rfl

/-- Negative-degree `j`-component of `natExactTriangleToExactCouple`. -/
@[simp] theorem natExactTriangleToExactCouple_j_negSucc (m : ℕ) :
    (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).j (Int.negSucc m) = 0 := by
  change (0 : (0 : ModuleCat.{v} R) ⟶ (0 : ModuleCat.{v} R)) ≫ _ = 0
  exact zero_comp

/-- Degree-`0` `k`-component of `natExactTriangleToExactCouple`. -/
@[simp] theorem natExactTriangleToExactCouple_k_zero :
    (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).k 0 = 0 := rfl

/-- Positive-degree `k`-component of `natExactTriangleToExactCouple`. -/
@[simp] theorem natExactTriangleToExactCouple_k_natCast_add_one (n : ℕ) :
    (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).k ((n : ℤ) + 1) =
      k n ≫ eqToHom (congrArg (natZeroPad A) (by omega : (n : ℤ) = ((n : ℤ) + 1) + (-1))) := rfl

/-- Negative-degree `k`-component of `natExactTriangleToExactCouple`. -/
@[simp] theorem natExactTriangleToExactCouple_k_negSucc (m : ℕ) :
    (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).k (Int.negSucc m) = 0 := rfl

/-- Degree-`0` differential of `natExactTriangleToExactCouple`. -/
@[simp] theorem natExactTriangleToExactCouple_d_zero :
    (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).d 0 = 0 := by
  rw [ExactCouple.d_def, natExactTriangleToExactCouple_k_zero, zero_comp]

/-- Positive-degree differential of `natExactTriangleToExactCouple`:
`d (n + 1) = (k n ≫ j n) ≫ eqToHom _`. -/
@[simp] theorem natExactTriangleToExactCouple_d_natCast_add_one (n : ℕ) :
    (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).d ((n : ℤ) + 1) =
      (k n ≫ j n) ≫
        eqToHom (congrArg (natZeroPad E) (by omega : (n : ℤ) = ((n : ℤ) + 1) + (-1 + 0))) := by
  rw [ExactCouple.d_def, natExactTriangleToExactCouple_k_natCast_add_one]
  have h1 :
      eqToHom (congrArg (natZeroPad A) (by omega : (n : ℤ) = ((n : ℤ) + 1) + (-1))) ≫
          (natZeroPadMap j (((n : ℤ) + 1) + (-1)) ≫
            eqToHom (congrArg (natZeroPad E) (add_zero (((n : ℤ) + 1) + (-1))).symm)) ≫
          eqToHom (congrArg (natZeroPad E) (add_assoc ((n : ℤ) + 1) (-1) 0)) =
        natZeroPadMap j (n : ℤ) ≫
          eqToHom (congrArg (natZeroPad E) (by omega : (n : ℤ) = ((n : ℤ) + 1) + (-1 + 0))) := by
    rw [← Category.assoc, ← Category.assoc,
      natZeroPadMap_eqToHom j (by omega : (n : ℤ) = ((n : ℤ) + 1) + (-1)),
      Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans]
  exact (Category.assoc _ _ _).trans ((congrArg (k n ≫ ·) h1).trans (Category.assoc _ _ _).symm)

/-- Negative-degree differential of `natExactTriangleToExactCouple`. -/
@[simp] theorem natExactTriangleToExactCouple_d_negSucc (m : ℕ) :
    (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0).d (Int.negSucc m) = 0 := by
  rw [ExactCouple.d_def, natExactTriangleToExactCouple_k_negSucc, zero_comp]

end NatExactTriangleSimp

/-- The exact-triangle differential `k n ≫ j n` squares to zero, deduced via
`exactCouple_firstDifferential_sq_zero`. -/
theorem natExactTriangleToExactCouple_d_comp_d (A E : ℕ → ModuleCat.{v} R)
    (i : ∀ n, A n ⟶ A n) (j : ∀ n, A n ⟶ E n) (k : ∀ n, E (n + 1) ⟶ A n)
    (h_ij : ∀ n, Function.Exact (i n).hom (j n).hom)
    (h_jk : ∀ n, Function.Exact (j (n + 1)).hom (k n).hom)
    (h_ki : ∀ n, Function.Exact (k n).hom (i n).hom) (hj0 : Epi (j 0)) (n : ℕ) :
    (k (n + 1) ≫ j (n + 1)) ≫ (k n ≫ j n) = 0 := by
  let C := natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0
  have hsq := (exactCouple_firstDifferential_sq_zero C (((n + 1 : ℕ) : ℤ) + 1)).2.1
  have h1 := natExactTriangleToExactCouple_d_natCast_add_one A E i j k h_ij h_jk h_ki hj0 (n + 1)
  have h2 := natExactTriangleToExactCouple_d_natCast_add_one A E i j k h_ij h_jk h_ki hj0 n
  have hstep := exactCouple_d_eqToHom C
    (by omega : ((n : ℤ) + 1) = (((n + 1 : ℕ) : ℤ) + 1) + (-1 + 0))
  have hmid :
      eqToHom (congrArg C.E (by omega : ((n : ℤ) + 1) = (((n + 1 : ℕ) : ℤ) + 1) + (-1 + 0))) ≫
          C.d ((((n + 1 : ℕ) : ℤ) + 1) + (-1 + 0)) =
        (k n ≫ j n) ≫ eqToHom (congrArg C.E (by omega :
          (n : ℤ) = (((n + 1 : ℕ) : ℤ) + 1) + (-1 + 0) + (-1 + 0))) := by
    rw [hstep, show C.d ((n : ℤ) + 1) = _ from h2]
    exact (Category.assoc _ _ _).trans (congrArg ((k n ≫ j n) ≫ ·) (eqToHom_trans _ _))
  have hzero : ((k (n + 1) ≫ j (n + 1)) ≫ (k n ≫ j n)) ≫ eqToHom (congrArg C.E (by omega :
      (n : ℤ) = (((n + 1 : ℕ) : ℤ) + 1) + (-1 + 0) + (-1 + 0))) = 0 :=
    (Category.assoc _ _ _).trans ((congrArg ((k (n + 1) ≫ j (n + 1)) ≫ ·) hmid.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ C.d _) h1.symm).trans hsq)))
  exact (cancel_mono (eqToHom (congrArg C.E (by omega :
    (n : ℤ) = (((n + 1 : ℕ) : ℤ) + 1) + (-1 + 0) + (-1 + 0))))).mp (hzero.trans zero_comp.symm)

section NatExactTriangleHom

variable {A₁ E₁ : ℕ → ModuleCat.{v} R}
variable {i₁ : ∀ n, A₁ n ⟶ A₁ n} {j₁ : ∀ n, A₁ n ⟶ E₁ n} {k₁ : ∀ n, E₁ (n + 1) ⟶ A₁ n}
variable {h_ij₁ : ∀ n, Function.Exact (i₁ n).hom (j₁ n).hom}
variable {h_jk₁ : ∀ n, Function.Exact (j₁ (n + 1)).hom (k₁ n).hom}
variable {h_ki₁ : ∀ n, Function.Exact (k₁ n).hom (i₁ n).hom} {hj0₁ : Epi (j₁ 0)}
variable {A₂ E₂ : ℕ → ModuleCat.{v} R}
variable {i₂ : ∀ n, A₂ n ⟶ A₂ n} {j₂ : ∀ n, A₂ n ⟶ E₂ n} {k₂ : ∀ n, E₂ (n + 1) ⟶ A₂ n}
variable {h_ij₂ : ∀ n, Function.Exact (i₂ n).hom (j₂ n).hom}
variable {h_jk₂ : ∀ n, Function.Exact (j₂ (n + 1)).hom (k₂ n).hom}
variable {h_ki₂ : ∀ n, Function.Exact (k₂ n).hom (i₂ n).hom} {hj0₂ : Epi (j₂ 0)}

/-- Morphism of exact couples induced by commuting graded families `fA`, `fE` between two
`ℕ`-graded exact triangles. -/
def natExactTriangleToExactCoupleHom
    (fA : ∀ n, A₁ n ⟶ A₂ n) (fE : ∀ n, E₁ n ⟶ E₂ n)
    (comm_i : ∀ n, i₁ n ≫ fA n = fA n ≫ i₂ n)
    (comm_j : ∀ n, j₁ n ≫ fE n = fA n ≫ j₂ n)
    (comm_k : ∀ n, k₁ n ≫ fA n = fE (n + 1) ≫ k₂ n) :
    natExactTriangleToExactCouple A₁ E₁ i₁ j₁ k₁ h_ij₁ h_jk₁ h_ki₁ hj0₁ ⟶
      natExactTriangleToExactCouple A₂ E₂ i₂ j₂ k₂ h_ij₂ h_jk₂ h_ki₂ hj0₂ where
  fA := natZeroPadMap fA
  fE := natZeroPadMap fE
  comm_i p := by
    cases p with
    | ofNat n =>
      change (natZeroPadMap i₁ (Int.ofNat n) ≫
          eqToHom (congrArg (natZeroPad A₁) (add_zero (Int.ofNat n)).symm)) ≫
          natZeroPadMap fA (Int.ofNat n + 0) =
        natZeroPadMap fA (Int.ofNat n) ≫ natZeroPadMap i₂ (Int.ofNat n) ≫
          eqToHom (congrArg (natZeroPad A₂) (add_zero (Int.ofNat n)).symm)
      rw [Category.assoc, natZeroPadMap_eqToHom fA (add_zero (Int.ofNat n)).symm,
        ← Category.assoc, ← Category.assoc]
      congr 1; exact comm_i n
    | negSucc _ => exact (Limits.isZero_zero (ModuleCat.{v} R)).eq_of_src _ _
  comm_j p := by
    cases p with
    | ofNat n =>
      change (natZeroPadMap j₁ (Int.ofNat n) ≫
          eqToHom (congrArg (natZeroPad E₁) (add_zero (Int.ofNat n)).symm)) ≫
          natZeroPadMap fE (Int.ofNat n + 0) =
        natZeroPadMap fA (Int.ofNat n) ≫ natZeroPadMap j₂ (Int.ofNat n) ≫
          eqToHom (congrArg (natZeroPad E₂) (add_zero (Int.ofNat n)).symm)
      rw [Category.assoc, natZeroPadMap_eqToHom fE (add_zero (Int.ofNat n)).symm,
        ← Category.assoc, ← Category.assoc]
      congr 1; exact comm_j n
    | negSucc _ => exact (Limits.isZero_zero (ModuleCat.{v} R)).eq_of_src _ _
  comm_k p := by
    cases p with
    | ofNat n =>
      cases n with
      | zero =>
        exact (by have h : Int.ofNat 0 + (-1) = Int.negSucc 0 := rfl
                  rw [h, natZeroPad_negSucc]; exact Limits.isZero_zero (ModuleCat.{v} R) :
          IsZero (natZeroPad A₂ (Int.ofNat 0 + (-1)))).eq_of_tgt _ _
      | succ n =>
        have hn : (n : ℤ) = Int.ofNat (n + 1) + (-1) := by simp [Int.ofNat_eq_natCast]
        have hnat := natZeroPadMap_eqToHom fA hn
        exact (Category.assoc _ _ _).trans ((congrArg (k₁ n ≫ ·) hnat).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg
            (· ≫ eqToHom (congrArg (natZeroPad A₂) hn)) (comm_k n)).trans (Category.assoc _ _ _))))
    | negSucc _ => exact (Limits.isZero_zero (ModuleCat.{v} R)).eq_of_src _ _

variable (fA : ∀ n, A₁ n ⟶ A₂ n) (fE : ∀ n, E₁ n ⟶ E₂ n)
variable (comm_i : ∀ n, i₁ n ≫ fA n = fA n ≫ i₂ n)
variable (comm_j : ∀ n, j₁ n ≫ fE n = fA n ≫ j₂ n)
variable (comm_k : ∀ n, k₁ n ≫ fA n = fE (n + 1) ≫ k₂ n)

/-- Definitional characterization of `natExactTriangleToExactCoupleHom`. -/
theorem natExactTriangleToExactCoupleHom_def :
    (natExactTriangleToExactCoupleHom (h_ij₁ := h_ij₁) (h_jk₁ := h_jk₁) (h_ki₁ := h_ki₁)
        (hj0₁ := hj0₁) (h_ij₂ := h_ij₂) (h_jk₂ := h_jk₂) (h_ki₂ := h_ki₂) (hj0₂ := hj0₂)
        fA fE comm_i comm_j comm_k).fA = natZeroPadMap fA ∧
      (natExactTriangleToExactCoupleHom (h_ij₁ := h_ij₁) (h_jk₁ := h_jk₁) (h_ki₁ := h_ki₁)
        (hj0₁ := hj0₁) (h_ij₂ := h_ij₂) (h_jk₂ := h_jk₂) (h_ki₂ := h_ki₂) (hj0₂ := hj0₂)
        fA fE comm_i comm_j comm_k).fE = natZeroPadMap fE :=
  ⟨rfl, rfl⟩

/-- Nonnegative-degree `fA`-component of `natExactTriangleToExactCoupleHom`. -/
@[simp] theorem natExactTriangleToExactCoupleHom_fA_natCast (n : ℕ) :
    (natExactTriangleToExactCoupleHom (h_ij₁ := h_ij₁) (h_jk₁ := h_jk₁) (h_ki₁ := h_ki₁)
      (hj0₁ := hj0₁) (h_ij₂ := h_ij₂) (h_jk₂ := h_jk₂) (h_ki₂ := h_ki₂) (hj0₂ := hj0₂)
      fA fE comm_i comm_j comm_k).fA (n : ℤ) = fA n := by rfl

/-- Negative-degree `fA`-component of `natExactTriangleToExactCoupleHom`. -/
@[simp] theorem natExactTriangleToExactCoupleHom_fA_negSucc (m : ℕ) :
    (natExactTriangleToExactCoupleHom (h_ij₁ := h_ij₁) (h_jk₁ := h_jk₁) (h_ki₁ := h_ki₁)
      (hj0₁ := hj0₁) (h_ij₂ := h_ij₂) (h_jk₂ := h_jk₂) (h_ki₂ := h_ki₂) (hj0₂ := hj0₂)
      fA fE comm_i comm_j comm_k).fA (Int.negSucc m) = 0 := by rfl

/-- Nonnegative-degree `fE`-component of `natExactTriangleToExactCoupleHom`. -/
@[simp] theorem natExactTriangleToExactCoupleHom_fE_natCast (n : ℕ) :
    (natExactTriangleToExactCoupleHom (h_ij₁ := h_ij₁) (h_jk₁ := h_jk₁) (h_ki₁ := h_ki₁)
      (hj0₁ := hj0₁) (h_ij₂ := h_ij₂) (h_jk₂ := h_jk₂) (h_ki₂ := h_ki₂) (hj0₂ := hj0₂)
      fA fE comm_i comm_j comm_k).fE (n : ℤ) = fE n := by rfl

/-- Negative-degree `fE`-component of `natExactTriangleToExactCoupleHom`. -/
@[simp] theorem natExactTriangleToExactCoupleHom_fE_negSucc (m : ℕ) :
    (natExactTriangleToExactCoupleHom (h_ij₁ := h_ij₁) (h_jk₁ := h_jk₁) (h_ki₁ := h_ki₁)
      (hj0₁ := hj0₁) (h_ij₂ := h_ij₂) (h_jk₂ := h_jk₂) (h_ki₂ := h_ki₂) (hj0₂ := hj0₂)
      fA fE comm_i comm_j comm_k).fE (Int.negSucc m) = 0 := by rfl

end NatExactTriangleHom

/-- Identity functoriality of `natExactTriangleToExactCoupleHom`. -/
@[simp] theorem natExactTriangleToExactCoupleHom_id (A E : ℕ → ModuleCat.{v} R)
    (i : ∀ n, A n ⟶ A n) (j : ∀ n, A n ⟶ E n) (k : ∀ n, E (n + 1) ⟶ A n)
    (h_ij : ∀ n, Function.Exact (i n).hom (j n).hom)
    (h_jk : ∀ n, Function.Exact (j (n + 1)).hom (k n).hom)
    (h_ki : ∀ n, Function.Exact (k n).hom (i n).hom) (hj0 : Epi (j 0)) :
    natExactTriangleToExactCoupleHom (h_ij₁ := h_ij) (h_jk₁ := h_jk) (h_ki₁ := h_ki)
      (hj0₁ := hj0) (h_ij₂ := h_ij) (h_jk₂ := h_jk) (h_ki₂ := h_ki) (hj0₂ := hj0)
      (fun n ↦ 𝟙 (A n)) (fun n ↦ 𝟙 (E n)) (fun n ↦ by simp) (fun n ↦ by simp) (fun n ↦ by simp) =
      𝟙 (natExactTriangleToExactCouple A E i j k h_ij h_jk h_ki hj0) := by
  refine ExactCouple.hom_ext (fun p ↦ ?_) (fun p ↦ ?_)
  · cases p with
    | ofNat _ => rfl
    | negSucc _ => exact (Limits.isZero_zero (ModuleCat.{v} R)).eq_of_src _ _
  · cases p with
    | ofNat _ => rfl
    | negSucc _ => exact (Limits.isZero_zero (ModuleCat.{v} R)).eq_of_src _ _

/-- Composition functoriality of `natExactTriangleToExactCoupleHom`. -/
theorem natExactTriangleToExactCoupleHom_comp
    {A₁ E₁ : ℕ → ModuleCat.{v} R} {i₁ : ∀ n, A₁ n ⟶ A₁ n} {j₁ : ∀ n, A₁ n ⟶ E₁ n}
    {k₁ : ∀ n, E₁ (n + 1) ⟶ A₁ n} {h_ij₁ : ∀ n, Function.Exact (i₁ n).hom (j₁ n).hom}
    {h_jk₁ : ∀ n, Function.Exact (j₁ (n + 1)).hom (k₁ n).hom}
    {h_ki₁ : ∀ n, Function.Exact (k₁ n).hom (i₁ n).hom} {hj0₁ : Epi (j₁ 0)}
    {A₂ E₂ : ℕ → ModuleCat.{v} R} {i₂ : ∀ n, A₂ n ⟶ A₂ n} {j₂ : ∀ n, A₂ n ⟶ E₂ n}
    {k₂ : ∀ n, E₂ (n + 1) ⟶ A₂ n} {h_ij₂ : ∀ n, Function.Exact (i₂ n).hom (j₂ n).hom}
    {h_jk₂ : ∀ n, Function.Exact (j₂ (n + 1)).hom (k₂ n).hom}
    {h_ki₂ : ∀ n, Function.Exact (k₂ n).hom (i₂ n).hom} {hj0₂ : Epi (j₂ 0)}
    {A₃ E₃ : ℕ → ModuleCat.{v} R} {i₃ : ∀ n, A₃ n ⟶ A₃ n} {j₃ : ∀ n, A₃ n ⟶ E₃ n}
    {k₃ : ∀ n, E₃ (n + 1) ⟶ A₃ n} {h_ij₃ : ∀ n, Function.Exact (i₃ n).hom (j₃ n).hom}
    {h_jk₃ : ∀ n, Function.Exact (j₃ (n + 1)).hom (k₃ n).hom}
    {h_ki₃ : ∀ n, Function.Exact (k₃ n).hom (i₃ n).hom} {hj0₃ : Epi (j₃ 0)}
    (fA : ∀ n, A₁ n ⟶ A₂ n) (fE : ∀ n, E₁ n ⟶ E₂ n)
    (comm_i₁ : ∀ n, i₁ n ≫ fA n = fA n ≫ i₂ n) (comm_j₁ : ∀ n, j₁ n ≫ fE n = fA n ≫ j₂ n)
    (comm_k₁ : ∀ n, k₁ n ≫ fA n = fE (n + 1) ≫ k₂ n)
    (gA : ∀ n, A₂ n ⟶ A₃ n) (gE : ∀ n, E₂ n ⟶ E₃ n)
    (comm_i₂ : ∀ n, i₂ n ≫ gA n = gA n ≫ i₃ n) (comm_j₂ : ∀ n, j₂ n ≫ gE n = gA n ≫ j₃ n)
    (comm_k₂ : ∀ n, k₂ n ≫ gA n = gE (n + 1) ≫ k₃ n) :
    natExactTriangleToExactCoupleHom (h_ij₁ := h_ij₁) (h_jk₁ := h_jk₁) (h_ki₁ := h_ki₁)
      (hj0₁ := hj0₁) (h_ij₂ := h_ij₃) (h_jk₂ := h_jk₃) (h_ki₂ := h_ki₃) (hj0₂ := hj0₃)
      (fun n ↦ fA n ≫ gA n) (fun n ↦ fE n ≫ gE n)
      (fun n ↦ by rw [← Category.assoc, comm_i₁, Category.assoc, comm_i₂, Category.assoc])
      (fun n ↦ by rw [← Category.assoc, comm_j₁, Category.assoc, comm_j₂, Category.assoc])
      (fun n ↦ by rw [← Category.assoc, comm_k₁, Category.assoc, comm_k₂, Category.assoc]) =
      natExactTriangleToExactCoupleHom (h_ij₁ := h_ij₁) (h_jk₁ := h_jk₁) (h_ki₁ := h_ki₁)
        (hj0₁ := hj0₁) (h_ij₂ := h_ij₂) (h_jk₂ := h_jk₂) (h_ki₂ := h_ki₂) (hj0₂ := hj0₂)
        fA fE comm_i₁ comm_j₁ comm_k₁ ≫
      natExactTriangleToExactCoupleHom (h_ij₁ := h_ij₂) (h_jk₁ := h_jk₂) (h_ki₁ := h_ki₂)
        (hj0₁ := hj0₂) (h_ij₂ := h_ij₃) (h_jk₂ := h_jk₃) (h_ki₂ := h_ki₃) (hj0₂ := hj0₃)
        gA gE comm_i₂ comm_j₂ comm_k₂ := by
  refine ExactCouple.hom_ext (fun p ↦ ?_) (fun p ↦ ?_)
  · cases p with
    | ofNat _ => rfl
    | negSucc _ => exact (Limits.isZero_zero (ModuleCat.{v} R)).eq_of_src _ _
  · cases p with
    | ofNat _ => rfl
    | negSucc _ => exact (Limits.isZero_zero (ModuleCat.{v} R)).eq_of_src _ _

end NatExactTriangle

/-! ### 3. The Wang Exact Couple of a Mapping Torus -/

section WangExactCouple

variable {F : Type w} [TopologicalSpace F] (φ : F ≃ₜ F)
variable {R : Type u} [Ring R] (M : ModuleCat.{v} R) [HasCoproducts.{w} (ModuleCat.{v} R)]

/-- **The Wang exact couple of a mapping torus**: packages the Wang long exact sequence
`H_n(F; M) --(1 - φ_*)--> H_n(F; M) --(i_*)--> H_n(T_φ; M) --(∂)--> H_{n-1}(F; M)`
into `CategoryTheory.ExactCouple.{v} R ℤ 0 0 (-1)` via `natExactTriangleToExactCouple`. -/
@[expose] def wangTriangleToExactCouple : ExactCouple.{v} R ℤ 0 0 (-1) :=
  natExactTriangleToExactCouple
    (fun n ↦ (((singularChainComplexFunctor (ModuleCat.{v} R)).obj M).obj (TopCat.of F)).homology n)
    (fun n ↦ (((singularChainComplexFunctor (ModuleCat.{v} R)).obj M).obj
      (TopCat.of (TauCeti.MappingTorus φ))).homology n)
    (fun n ↦ homologyMap (wangEndomorphism φ M) n)
    (fun n ↦ homologyMap (fibreInclusionChainMap φ M) n)
    (fun n ↦ wangδ φ M n)
    (fun n ↦ functionExact_of_shortComplex_exact (wang_exact₂ φ M n))
    (fun n ↦ functionExact_of_shortComplex_exact (wang_exact₃ φ M n))
    (fun n ↦ functionExact_of_shortComplex_exact (wang_exact₁ φ M n))
    (epi_homologyMap_fibreInclusionChainMap_zero φ M)

/-- Definitional unfolding of `wangTriangleToExactCouple`. -/
theorem wangTriangleToExactCouple_def :
    wangTriangleToExactCouple φ M =
      natExactTriangleToExactCouple
        (fun n ↦ (((singularChainComplexFunctor (ModuleCat.{v} R)).obj M).obj
          (TopCat.of F)).homology n)
        (fun n ↦ (((singularChainComplexFunctor (ModuleCat.{v} R)).obj M).obj
          (TopCat.of (TauCeti.MappingTorus φ))).homology n)
        (fun n ↦ homologyMap (wangEndomorphism φ M) n)
        (fun n ↦ homologyMap (fibreInclusionChainMap φ M) n)
        (fun n ↦ wangδ φ M n)
        (fun n ↦ functionExact_of_shortComplex_exact (wang_exact₂ φ M n))
        (fun n ↦ functionExact_of_shortComplex_exact (wang_exact₃ φ M n))
        (fun n ↦ functionExact_of_shortComplex_exact (wang_exact₁ φ M n))
        (epi_homologyMap_fibreInclusionChainMap_zero φ M) := rfl

/-- Nonnegative-degree `A`-module of `wangTriangleToExactCouple φ M`: `H_n(F; M)`. -/
@[simp] theorem wangTriangleToExactCouple_A_natCast (n : ℕ) :
    (wangTriangleToExactCouple φ M).A (n : ℤ) =
      (((singularChainComplexFunctor (ModuleCat.{v} R)).obj M).obj (TopCat.of F)).homology n := rfl

/-- Negative-degree `A`-module of `wangTriangleToExactCouple φ M` vanishes. -/
@[simp] theorem wangTriangleToExactCouple_A_negSucc (m : ℕ) :
    (wangTriangleToExactCouple φ M).A (Int.negSucc m) = (0 : ModuleCat.{v} R) := rfl

/-- Nonnegative-degree `E`-module of `wangTriangleToExactCouple φ M`: `H_n(T_φ; M)`. -/
@[simp] theorem wangTriangleToExactCouple_E_natCast (n : ℕ) :
    (wangTriangleToExactCouple φ M).E (n : ℤ) =
      (((singularChainComplexFunctor (ModuleCat.{v} R)).obj M).obj
        (TopCat.of (TauCeti.MappingTorus φ))).homology n := rfl

/-- Negative-degree `E`-module of `wangTriangleToExactCouple φ M` vanishes. -/
@[simp] theorem wangTriangleToExactCouple_E_negSucc (m : ℕ) :
    (wangTriangleToExactCouple φ M).E (Int.negSucc m) = (0 : ModuleCat.{v} R) := rfl

/-- Nonnegative-degree `i`-map of `wangTriangleToExactCouple φ M`. -/
@[simp] theorem wangTriangleToExactCouple_i_natCast (n : ℕ) :
    (wangTriangleToExactCouple φ M).i (n : ℤ) =
      homologyMap (wangEndomorphism φ M) n ≫
        eqToHom (congrArg (wangTriangleToExactCouple φ M).A (add_zero (n : ℤ)).symm) := rfl

/-- Negative-degree `i`-map of `wangTriangleToExactCouple φ M` vanishes. -/
@[simp] theorem wangTriangleToExactCouple_i_negSucc (m : ℕ) :
    (wangTriangleToExactCouple φ M).i (Int.negSucc m) = 0 :=
  natExactTriangleToExactCouple_i_negSucc _ _ _ _ _ _ _ _ _ m

/-- Nonnegative-degree `j`-map of `wangTriangleToExactCouple φ M`. -/
@[simp] theorem wangTriangleToExactCouple_j_natCast (n : ℕ) :
    (wangTriangleToExactCouple φ M).j (n : ℤ) =
      homologyMap (fibreInclusionChainMap φ M) n ≫
        eqToHom (congrArg (wangTriangleToExactCouple φ M).E (add_zero (n : ℤ)).symm) := rfl

/-- Negative-degree `j`-map of `wangTriangleToExactCouple φ M` vanishes. -/
@[simp] theorem wangTriangleToExactCouple_j_negSucc (m : ℕ) :
    (wangTriangleToExactCouple φ M).j (Int.negSucc m) = 0 :=
  natExactTriangleToExactCouple_j_negSucc _ _ _ _ _ _ _ _ _ m

/-- Degree-`0` `k`-map of `wangTriangleToExactCouple φ M` vanishes. -/
@[simp] theorem wangTriangleToExactCouple_k_zero :
    (wangTriangleToExactCouple φ M).k 0 = 0 := rfl

/-- Positive-degree `k`-map of `wangTriangleToExactCouple φ M`. -/
@[simp] theorem wangTriangleToExactCouple_k_natCast_add_one (n : ℕ) :
    (wangTriangleToExactCouple φ M).k ((n : ℤ) + 1) =
      wangδ φ M n ≫
        eqToHom (congrArg (wangTriangleToExactCouple φ M).A
          (by omega : (n : ℤ) = ((n : ℤ) + 1) + (-1))) := rfl

/-- Negative-degree `k`-map of `wangTriangleToExactCouple φ M` vanishes. -/
@[simp] theorem wangTriangleToExactCouple_k_negSucc (m : ℕ) :
    (wangTriangleToExactCouple φ M).k (Int.negSucc m) = 0 := rfl

/-- Degree-`0` differential of `wangTriangleToExactCouple φ M` vanishes. -/
@[simp] theorem wangTriangleToExactCouple_d_zero :
    (wangTriangleToExactCouple φ M).d 0 = 0 :=
  natExactTriangleToExactCouple_d_zero _ _ _ _ _ _ _ _ _

/-- Positive-degree differential of `wangTriangleToExactCouple φ M`. -/
@[simp] theorem wangTriangleToExactCouple_d_natCast_add_one (n : ℕ) :
    (wangTriangleToExactCouple φ M).d ((n : ℤ) + 1) =
      (wangδ φ M n ≫ homologyMap (fibreInclusionChainMap φ M) n) ≫
        eqToHom (congrArg (wangTriangleToExactCouple φ M).E
          (by omega : (n : ℤ) = ((n : ℤ) + 1) + (-1 + 0))) :=
  natExactTriangleToExactCouple_d_natCast_add_one _ _ _ _ _ _ _ _ _ n

/-- Negative-degree differential of `wangTriangleToExactCouple φ M` vanishes. -/
@[simp] theorem wangTriangleToExactCouple_d_negSucc (m : ℕ) :
    (wangTriangleToExactCouple φ M).d (Int.negSucc m) = 0 :=
  natExactTriangleToExactCouple_d_negSucc _ _ _ _ _ _ _ _ _ m

/-- **Square-zero law for the Wang differential**: composing `wangδ ≫ fibreInclusion` twice
vanishes, deduced via `natExactTriangleToExactCouple_d_comp_d` (and hence
`exactCouple_firstDifferential_sq_zero`). -/
theorem wangδ_comp_fibreInclusion_sq_zero (n : ℕ) :
    (wangδ φ M (n + 1) ≫ homologyMap (fibreInclusionChainMap φ M) (n + 1)) ≫
      (wangδ φ M n ≫ homologyMap (fibreInclusionChainMap φ M) n) = 0 :=
  natExactTriangleToExactCouple_d_comp_d _ _ _ _ _
    (fun m ↦ functionExact_of_shortComplex_exact (wang_exact₂ φ M m))
    (fun m ↦ functionExact_of_shortComplex_exact (wang_exact₃ φ M m))
    (fun m ↦ functionExact_of_shortComplex_exact (wang_exact₁ φ M m))
    (epi_homologyMap_fibreInclusionChainMap_zero φ M) n

section SemiconjFunctoriality

variable {G : Type w} [TopologicalSpace G] (ψ : G ≃ₜ G)

/-- Morphism of Wang exact couples induced by a continuous map `g : C(F, G)` satisfying
`Function.Semiconj g φ ψ`. -/
def wangTriangleToExactCoupleHom (g : C(F, G)) (h : Function.Semiconj g φ ψ) :
    wangTriangleToExactCouple φ M ⟶ wangTriangleToExactCouple ψ M :=
  natExactTriangleToExactCoupleHom
    (fun n ↦ homologyMap (fibreChainMap M g) n)
    (fun n ↦ homologyMap (mappingTorusChainMap φ M ψ g h) n)
    (fun n ↦ wangEndomorphism_naturality_semiconj φ M ψ g h n)
    (fun n ↦ by
      have hinc := wangInclusion_naturality_semiconj φ M ψ g h n
      rwa [wangInclusion_eq_homologyMap_fibreInclusionChainMap,
        wangInclusion_eq_homologyMap_fibreInclusionChainMap] at hinc)
    (fun n ↦ wangδ_naturality_semiconj φ M ψ g h n)

/-- Definitional characterization of `wangTriangleToExactCoupleHom`. -/
theorem wangTriangleToExactCoupleHom_def (g : C(F, G)) (h : Function.Semiconj g φ ψ) :
    (wangTriangleToExactCoupleHom φ M ψ g h).fA =
        natZeroPadMap (fun n ↦ homologyMap (fibreChainMap M g) n) ∧
      (wangTriangleToExactCoupleHom φ M ψ g h).fE =
        natZeroPadMap (fun n ↦ homologyMap (mappingTorusChainMap φ M ψ g h) n) :=
  ⟨rfl, rfl⟩

/-- Nonnegative-degree `fA`-component of `wangTriangleToExactCoupleHom`. -/
@[simp] theorem wangTriangleToExactCoupleHom_fA_natCast (g : C(F, G))
    (h : Function.Semiconj g φ ψ) (n : ℕ) :
    (wangTriangleToExactCoupleHom φ M ψ g h).fA (n : ℤ) =
      homologyMap (fibreChainMap M g) n := by rfl

/-- Negative-degree `fA`-component of `wangTriangleToExactCoupleHom`. -/
@[simp] theorem wangTriangleToExactCoupleHom_fA_negSucc (g : C(F, G))
    (h : Function.Semiconj g φ ψ) (m : ℕ) :
    (wangTriangleToExactCoupleHom φ M ψ g h).fA (Int.negSucc m) = 0 := by rfl

/-- Nonnegative-degree `fE`-component of `wangTriangleToExactCoupleHom`. -/
@[simp] theorem wangTriangleToExactCoupleHom_fE_natCast (g : C(F, G))
    (h : Function.Semiconj g φ ψ) (n : ℕ) :
    (wangTriangleToExactCoupleHom φ M ψ g h).fE (n : ℤ) =
      homologyMap (mappingTorusChainMap φ M ψ g h) n := by rfl

/-- Negative-degree `fE`-component of `wangTriangleToExactCoupleHom`. -/
@[simp] theorem wangTriangleToExactCoupleHom_fE_negSucc (g : C(F, G))
    (h : Function.Semiconj g φ ψ) (m : ℕ) :
    (wangTriangleToExactCoupleHom φ M ψ g h).fE (Int.negSucc m) = 0 := by rfl

/-- Semiconjugacy naturality of the Wang differential `wangδ ≫ fibreInclusion`, deduced from
`exactCouple_firstDifferential_naturality`. -/
@[reassoc]
theorem wangδ_comp_fibreInclusion_naturality_semiconj (g : C(F, G)) (h : Function.Semiconj g φ ψ)
    (n : ℕ) :
    homologyMap (mappingTorusChainMap φ M ψ g h) (n + 1) ≫
        (wangδ ψ M n ≫ homologyMap (fibreInclusionChainMap ψ M) n) =
      (wangδ φ M n ≫ homologyMap (fibreInclusionChainMap φ M) n) ≫
        homologyMap (mappingTorusChainMap φ M ψ g h) n := by
  have hnat := exactCouple_firstDifferential_naturality
    (wangTriangleToExactCoupleHom φ M ψ g h) ((n : ℤ) + 1)
  rw [wangTriangleToExactCouple_d_natCast_add_one,
    wangTriangleToExactCouple_d_natCast_add_one] at hnat
  have hfE_nat := natZeroPadMap_eqToHom (fun m ↦ homologyMap (mappingTorusChainMap φ M ψ g h) m)
    (by omega : (n : ℤ) = ((n : ℤ) + 1) + (-1 + 0))
  have hcomb :
      (homologyMap (mappingTorusChainMap φ M ψ g h) (n + 1) ≫
          (wangδ ψ M n ≫ homologyMap (fibreInclusionChainMap ψ M) n)) ≫
        eqToHom (congrArg (wangTriangleToExactCouple ψ M).E
          (by omega : (n : ℤ) = ((n : ℤ) + 1) + (-1 + 0))) =
      ((wangδ φ M n ≫ homologyMap (fibreInclusionChainMap φ M) n) ≫
          homologyMap (mappingTorusChainMap φ M ψ g h) n) ≫
        eqToHom (congrArg (wangTriangleToExactCouple ψ M).E
          (by omega : (n : ℤ) = ((n : ℤ) + 1) + (-1 + 0))) :=
    ((Category.assoc _ _ _).trans hnat).trans
      ((Category.assoc _ _ _).trans ((congrArg
        ((wangδ φ M n ≫ homologyMap (fibreInclusionChainMap φ M) n) ≫ ·) hfE_nat).trans
        (Category.assoc _ _ _).symm))
  exact (cancel_mono (eqToHom (congrArg (wangTriangleToExactCouple ψ M).E
    (by omega : (n : ℤ) = ((n : ℤ) + 1) + (-1 + 0))))).mp hcomb

/-- Compatibility of the Wang mapping-cone comparison with semiconjugating maps on homology. -/
theorem wangMappingConeMap_semiconj_homologyMap (g : C(F, G)) (h : Function.Semiconj g φ ψ)
    (n : ℕ) :
    homologyMap (wangMappingConeMapOfSemiconj φ M ψ g h) n ≫
        homologyMap (wangMappingConeMap ψ M) n =
      homologyMap (wangMappingConeMap φ M) n ≫
        (wangTriangleToExactCoupleHom φ M ψ g h).fE (n : ℤ) := by
  change homologyMap (wangMappingConeMapOfSemiconj φ M ψ g h) n ≫
      homologyMap (wangMappingConeMap ψ M) n =
    homologyMap (wangMappingConeMap φ M) n ≫ homologyMap (mappingTorusChainMap φ M ψ g h) n
  rw [← homologyMap_comp, ← homologyMap_comp, wangMappingConeMap_naturality]

/-- Identity functoriality of `wangTriangleToExactCoupleHom`. -/
@[simp] theorem wangTriangleToExactCoupleHom_id :
    wangTriangleToExactCoupleHom φ M φ (ContinuousMap.id F) (fun _ ↦ rfl) =
      𝟙 (wangTriangleToExactCouple φ M) := by
  refine ExactCouple.hom_ext (fun p ↦ ?_) (fun p ↦ ?_)
  · cases p with
    | ofNat n =>
      change homologyMap (fibreChainMap M (ContinuousMap.id F)) n = 𝟙 _
      rw [fibreChainMap_def,
        show ((singularChainComplexFunctor (ModuleCat.{v} R)).obj M).map
          (TopCat.ofHom (ContinuousMap.id F)) = 𝟙 _ from
          ((singularChainComplexFunctor (ModuleCat.{v} R)).obj M).map_id (TopCat.of F),
        homologyMap_id]
    | negSucc _ => exact (Limits.isZero_zero (ModuleCat.{v} R)).eq_of_src _ _
  · cases p with
    | ofNat n =>
      change homologyMap (mappingTorusChainMap φ M φ (ContinuousMap.id F) (fun _ ↦ rfl)) n = 𝟙 _
      rw [mappingTorusChainMap_def φ M φ (ContinuousMap.id F) (fun _ ↦ rfl),
        TauCeti.MappingTorus.map_id,
        show ((singularChainComplexFunctor (ModuleCat.{v} R)).obj M).map
          (TopCat.ofHom (ContinuousMap.id (TauCeti.MappingTorus φ))) = 𝟙 _ from
          ((singularChainComplexFunctor (ModuleCat.{v} R)).obj M).map_id
            (TopCat.of (TauCeti.MappingTorus φ)),
        homologyMap_id]
    | negSucc _ => exact (Limits.isZero_zero (ModuleCat.{v} R)).eq_of_src _ _

/-- Composition functoriality of `wangTriangleToExactCoupleHom`. -/
theorem wangTriangleToExactCoupleHom_comp {H : Type w} [TopologicalSpace H] (χ : H ≃ₜ H)
    (g : C(F, G)) (k : C(G, H)) (hg : Function.Semiconj g φ ψ) (hk : Function.Semiconj k ψ χ) :
    wangTriangleToExactCoupleHom φ M χ (k.comp g) (hk.comp_left hg) =
      wangTriangleToExactCoupleHom φ M ψ g hg ≫ wangTriangleToExactCoupleHom ψ M χ k hk := by
  refine ExactCouple.hom_ext (fun p ↦ ?_) (fun p ↦ ?_)
  · cases p with
    | ofNat n =>
      change homologyMap (fibreChainMap M (k.comp g)) n =
        homologyMap (fibreChainMap M g) n ≫ homologyMap (fibreChainMap M k) n
      rw [← homologyMap_comp, fibreChainMap_def, fibreChainMap_def, fibreChainMap_def,
        ← CategoryTheory.Functor.map_comp]; rfl
    | negSucc _ => exact (Limits.isZero_zero (ModuleCat.{v} R)).eq_of_src _ _
  · cases p with
    | ofNat n =>
      change homologyMap (mappingTorusChainMap φ M χ (k.comp g) (hk.comp_left hg)) n =
        homologyMap (mappingTorusChainMap φ M ψ g hg) n ≫
          homologyMap (mappingTorusChainMap ψ M χ k hk) n
      rw [← homologyMap_comp, mappingTorusChainMap_def, mappingTorusChainMap_def,
        mappingTorusChainMap_def, ← CategoryTheory.Functor.map_comp]
      congr 2
      change TopCat.ofHom (TauCeti.MappingTorus.map φ χ (k.comp g) (hk.comp_left hg)) =
        TopCat.ofHom ((TauCeti.MappingTorus.map ψ χ k hk).comp (TauCeti.MappingTorus.map φ ψ g hg))
      rw [TauCeti.MappingTorus.map_comp φ ψ χ g k hg hk]
    | negSucc _ => exact (Limits.isZero_zero (ModuleCat.{v} R)).eq_of_src _ _

/-- Identity functoriality on derived exact couples for `wangTriangleToExactCoupleHom`. -/
theorem derivedMap_wangTriangleToExactCoupleHom_id :
    ExactCouple.derivedMap
        (wangTriangleToExactCoupleHom φ M φ (ContinuousMap.id F) (fun _ ↦ rfl)) =
      𝟙 (wangTriangleToExactCouple φ M).derived := by
  rw [wangTriangleToExactCoupleHom_id, ExactCouple.derivedMap_id]

/-- Composition functoriality on derived exact couples for `wangTriangleToExactCoupleHom`. -/
theorem derivedMap_wangTriangleToExactCoupleHom_comp {H : Type w} [TopologicalSpace H]
    (χ : H ≃ₜ H) (g : C(F, G)) (k : C(G, H))
    (hg : Function.Semiconj g φ ψ) (hk : Function.Semiconj k ψ χ) :
    ExactCouple.derivedMap (wangTriangleToExactCoupleHom φ M χ (k.comp g) (hk.comp_left hg)) =
      ExactCouple.derivedMap (wangTriangleToExactCoupleHom φ M ψ g hg) ≫
        ExactCouple.derivedMap (wangTriangleToExactCoupleHom ψ M χ k hk) := by
  rw [wangTriangleToExactCoupleHom_comp, ExactCouple.derivedMap_comp]

/-- Identity functoriality on spectral sequences via `ExactCouple.toSpectralSequenceFunctor`. -/
theorem toSpectralSequenceFunctor_map_wangTriangleToExactCoupleHom_id :
    (ExactCouple.toSpectralSequenceFunctor.{v} R ℤ 0 0 (-1)).map
        (wangTriangleToExactCoupleHom φ M φ (ContinuousMap.id F) (fun _ ↦ rfl)) =
      𝟙 ((ExactCouple.toSpectralSequenceFunctor.{v} R ℤ 0 0 (-1)).obj
        (wangTriangleToExactCouple φ M)) := by
  rw [wangTriangleToExactCoupleHom_id, CategoryTheory.Functor.map_id]

/-- Composition functoriality on spectral sequences via `ExactCouple.toSpectralSequenceFunctor`. -/
theorem toSpectralSequenceFunctor_map_wangTriangleToExactCoupleHom_comp
    {H : Type w} [TopologicalSpace H] (χ : H ≃ₜ H) (g : C(F, G)) (k : C(G, H))
    (hg : Function.Semiconj g φ ψ) (hk : Function.Semiconj k ψ χ) :
    (ExactCouple.toSpectralSequenceFunctor.{v} R ℤ 0 0 (-1)).map
        (wangTriangleToExactCoupleHom φ M χ (k.comp g) (hk.comp_left hg)) =
      (ExactCouple.toSpectralSequenceFunctor.{v} R ℤ 0 0 (-1)).map
          (wangTriangleToExactCoupleHom φ M ψ g hg) ≫
        (ExactCouple.toSpectralSequenceFunctor.{v} R ℤ 0 0 (-1)).map
          (wangTriangleToExactCoupleHom ψ M χ k hk) := by
  rw [wangTriangleToExactCoupleHom_comp, CategoryTheory.Functor.map_comp]

end SemiconjFunctoriality

/-! ### 4. Identity-Monodromy Collapse of the Wang Exact Couple -/

/-- For the identity monodromy `Homeomorph.refl F`, the `i`-morphism of the Wang exact couple
vanishes in every integer degree. -/
theorem wangTriangleToExactCouple_refl_i_eq_zero (p : ℤ) :
    (wangTriangleToExactCouple (Homeomorph.refl F) M).i p = 0 := by
  cases p with
  | ofNat n =>
    change (wangTriangleToExactCouple (Homeomorph.refl F) M).i (n : ℤ) = 0
    rw [wangTriangleToExactCouple_i_natCast, wangEndomorphism_refl, homologyMap_zero,
      zero_comp]
    rfl
  | negSucc m => exact wangTriangleToExactCouple_i_negSucc (Homeomorph.refl F) M m

/-- For the identity monodromy `Homeomorph.refl F`, the derived modules `derivedA` and `derived.E`
vanish in every integer degree. -/
theorem wangTriangleToExactCouple_refl_derived_isZero :
    (∀ p, IsZero ((wangTriangleToExactCouple (Homeomorph.refl F) M).derivedA p)) ∧
      (∀ p, IsZero ((wangTriangleToExactCouple (Homeomorph.refl F) M).derived.E p)) := by
  have h := derivedCouple_zero_of_i_eq_zero (wangTriangleToExactCouple (Homeomorph.refl F) M)
    (wangTriangleToExactCouple_refl_i_eq_zero M)
  exact ⟨h.1, h.2.2.2.2.1⟩

/-- For the identity monodromy `Homeomorph.refl F`, the Wang exact-couple spectral sequence
collapses from page `2`. -/
theorem wangTriangleToExactCouple_refl_isCollapsedFrom_two :
    (wangTriangleToExactCouple (Homeomorph.refl F) M).toSpectralSequence.IsCollapsedFrom 2
      (by lia) :=
  (derivedCouple_zero_of_i_eq_zero (wangTriangleToExactCouple (Homeomorph.refl F) M)
    (wangTriangleToExactCouple_refl_i_eq_zero M)).2.2.2.2.2

/-- For the identity monodromy `Homeomorph.refl F`, the short exact sequence formed by the
`j`- and `k`-maps of `wangTriangleToExactCouple` splits on the left iff it splits on the
right. -/
theorem wangTriangleToExactCouple_refl_isSplitMono_iff_isSplitEpi (n : ℕ) :
    IsSplitMono (homologyMap (fibreInclusionChainMap (Homeomorph.refl F) M) (n + 1)) ↔
      IsSplitEpi (wangδ (Homeomorph.refl F) M n) :=
  (shortExact_wang_refl F M n).isSplitMono_f_iff_isSplitEpi_g

end WangExactCouple

/-! ### 5. One-Point Fiber Sharpness and Product Mapping-Torus Witness -/

section ProductWitness

/-- For a one-point fiber `[Unique F]`, degree-`0` singular homology is isomorphic to `M`. -/
def uniqueFiberHomologyZeroIso {F : Type w} [TopologicalSpace F] [Unique F]
    {R : Type u} [Ring R] (M : ModuleCat.{v} R) [HasCoproducts.{w} (ModuleCat.{v} R)] :
    (((singularChainComplexFunctor (ModuleCat.{v} R)).obj M).obj (TopCat.of F)).homology 0 ≅ M where
  hom := TopCat.singularHomology₀ε (TopCat.of F) M
  inv := singularHomology₀Section M (default : F)
  hom_inv_id := singularHomology₀ε_singularHomology₀Section _ _
  inv_hom_id := singularHomology₀Section_singularHomology₀ε _ _

/-- For a one-point fiber `[Unique F]`, positive-degree singular homology vanishes. -/
theorem isZero_uniqueFiber_homology_succ {F : Type w} [TopologicalSpace F] [Unique F]
    {R : Type u} [Ring R] (M : ModuleCat.{v} R) [HasCoproducts.{w} (ModuleCat.{v} R)] (n : ℕ) :
    IsZero ((((singularChainComplexFunctor (ModuleCat.{v} R)).obj M).obj
      (TopCat.of F)).homology (n + 1)) :=
  TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (C := ModuleCat.{v} R)
    (R := M) (X := TopCat.of F) (n := n + 1) (Nat.succ_ne_zero n)

private lemma isIso_homologyMap_fibreInclusionChainMap_refl_zero
    {F : Type w} [TopologicalSpace F]
    {R : Type u} [Ring R] (M : ModuleCat.{v} R) [HasCoproducts.{w} (ModuleCat.{v} R)] :
    IsIso (homologyMap (fibreInclusionChainMap (Homeomorph.refl F) M) 0) :=
  have : Mono (homologyMap (fibreInclusionChainMap (Homeomorph.refl F) M) 0) :=
    mono_homologyMap_fibreInclusionChainMap_refl F M 0
  have : Epi (homologyMap (fibreInclusionChainMap (Homeomorph.refl F) M) 0) :=
    epi_homologyMap_fibreInclusionChainMap_zero (Homeomorph.refl F) M
  isIso_of_mono_of_epi _

/-- For a one-point fiber `[Unique F]` with identity monodromy, the degree-`1` Wang exact-couple
differential `d 1` is an isomorphism. -/
theorem isIso_wangTriangle_refl_d_one_of_unique {F : Type w} [TopologicalSpace F] [Unique F]
    {R : Type u} [Ring R] (M : ModuleCat.{v} R) [HasCoproducts.{w} (ModuleCat.{v} R)] :
    IsIso ((wangTriangleToExactCouple (Homeomorph.refl F) M).d 1) := by
  have hd : (wangTriangleToExactCouple (Homeomorph.refl F) M).d 1 =
      (wangδ (Homeomorph.refl F) M 0 ≫
        homologyMap (fibreInclusionChainMap (Homeomorph.refl F) M) 0) ≫
        eqToHom (congrArg (wangTriangleToExactCouple (Homeomorph.refl F) M).E
          (by omega : (0 : ℤ) = ((0 : ℤ) + 1) + (-1 + 0))) := by
    simpa using wangTriangleToExactCouple_d_natCast_add_one (Homeomorph.refl F) M 0
  rw [hd]
  have hzeroF1 := isZero_uniqueFiber_homology_succ (F := F) M 0
  have : Mono (wangδ (Homeomorph.refl F) M 0) :=
    (wang_exact₃ (Homeomorph.refl F) M 0).mono_g_iff.mpr (hzeroF1.eq_of_src _ _)
  have : Epi (wangδ (Homeomorph.refl F) M 0) := epi_wangδ_refl F M 0
  have : IsIso (wangδ (Homeomorph.refl F) M 0) := isIso_of_mono_of_epi _
  have : IsIso (homologyMap (fibreInclusionChainMap (Homeomorph.refl F) M) 0) :=
    isIso_homologyMap_fibreInclusionChainMap_refl_zero M
  exact ((asIso (wangδ (Homeomorph.refl F) M 0) ≪≫
    asIso (homologyMap (fibreInclusionChainMap (Homeomorph.refl F) M) 0)) ≪≫
    eqToIso (congrArg (wangTriangleToExactCouple (Homeomorph.refl F) M).E
      (by omega : (0 : ℤ) = ((0 : ℤ) + 1) + (-1 + 0)))).isIso_hom

private lemma nontrivial_of_iso {R : Type u} [Ring R] {M N : ModuleCat.{v} R} (e : M ≅ N)
    [Nontrivial N] : Nontrivial M := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne N
  refine ⟨⟨e.inv x, e.inv y, fun h ↦ hxy ?_⟩⟩
  simpa [← ModuleCat.comp_apply] using congrArg e.hom h

/-- For a one-point fiber `[Unique F]` with identity monodromy and a nontrivial coefficient module
`[Nontrivial M]`, the page-`1` modules in degrees `0` and `1` are nontrivial, the differential
`d 1` is nonzero, and the Wang exact-couple spectral sequence does not collapse from page `1`
(showing sharpness of page-`2` collapse). -/
theorem wangTriangleToExactCouple_refl_not_isCollapsedFrom_one_of_unique
    {F : Type w} [TopologicalSpace F] [Unique F]
    {R : Type u} [Ring R] (M : ModuleCat.{v} R)
    [HasCoproducts.{w} (ModuleCat.{v} R)] [Nontrivial M] :
    Nontrivial (((wangTriangleToExactCouple (Homeomorph.refl F) M).toSpectralSequence.page 1
        le_rfl).X 0) ∧
      Nontrivial (((wangTriangleToExactCouple (Homeomorph.refl F) M).toSpectralSequence.page 1
        le_rfl).X 1) ∧
      (wangTriangleToExactCouple (Homeomorph.refl F) M).d 1 ≠ 0 ∧
      ¬ (wangTriangleToExactCouple (Homeomorph.refl F) M).toSpectralSequence.IsCollapsedFrom 1
        le_rfl := by
  set C := wangTriangleToExactCouple (Homeomorph.refl F) M
  have : IsIso (C.d 1) := isIso_wangTriangle_refl_d_one_of_unique (F := F) M
  have : IsIso (homologyMap (fibreInclusionChainMap (Homeomorph.refl F) M) 0) :=
    isIso_homologyMap_fibreInclusionChainMap_refl_zero M
  have hnt0 : Nontrivial ((C.toSpectralSequence.page 1 le_rfl).X 0) :=
    nontrivial_of_iso ((asIso (homologyMap (fibreInclusionChainMap (Homeomorph.refl F) M) 0)).symm
      ≪≫ uniqueFiberHomologyZeroIso (F := F) M)
  have hnt1 : Nontrivial ((C.toSpectralSequence.page 1 le_rfl).X 1) :=
    nontrivial_of_iso (uniqueFiberMappingTorusHomologyOneIso (F := F) (Homeomorph.refl F) M)
  have hd1_ne : C.d 1 ≠ 0 := by
    intro h0
    have hid : 𝟙 (C.E 1) = 0 := by
      have h1 : C.d 1 ≫ inv (C.d 1) = 0 ≫ inv (C.d 1) := congrArg (· ≫ inv (C.d 1)) h0
      rw [IsIso.hom_inv_id, zero_comp] at h1
      exact h1
    obtain ⟨x, y, hxy⟩ := @exists_pair_ne _ hnt1
    have hx : x = 0 := congrArg (fun f : C.E 1 ⟶ C.E 1 ↦ f x) hid
    have hy : y = 0 := congrArg (fun f : C.E 1 ⟶ C.E 1 ↦ f y) hid
    exact hxy (hx.trans hy.symm)
  exact ⟨hnt0, hnt1, hd1_ne, exactCouple_not_isCollapsedFrom_one_of_d_ne_zero C hd1_ne⟩

private theorem identityMappingTorus_exactCouple_witness :
    let C := wangTriangleToExactCouple (Homeomorph.refl PUnit.{1}) (ModuleCat.of ℤ ℤ)
    Nonempty (TauCeti.MappingTorus (Homeomorph.refl PUnit.{1}) ≃ₜ PUnit.{1} × UnitAddCircle) ∧
      (Nontrivial ((C.toSpectralSequence.page 1 le_rfl).X 0) ∧
        Nontrivial ((C.toSpectralSequence.page 1 le_rfl).X 1)) ∧
      (IsIso (C.d 1) ∧ C.d 1 ≠ 0 ∧ ¬ C.toSpectralSequence.IsCollapsedFrom 1 le_rfl) ∧
      ((∀ p, IsZero (C.derivedA p)) ∧ (∀ p, IsZero (C.derived.E p)) ∧
        C.toSpectralSequence.IsCollapsedFrom 2 (by lia)) := by
  intro C
  have hsharp :=
    wangTriangleToExactCouple_refl_not_isCollapsedFrom_one_of_unique (F := PUnit.{1})
      (ModuleCat.of ℤ ℤ)
  have hisoD1 : IsIso (C.d 1) :=
    isIso_wangTriangle_refl_d_one_of_unique (F := PUnit.{1}) (ModuleCat.of ℤ ℤ)
  have hder := wangTriangleToExactCouple_refl_derived_isZero (F := PUnit.{1}) (ModuleCat.of ℤ ℤ)
  exact ⟨⟨TauCeti.MappingTorus.reflHomeomorph⟩, ⟨hsharp.1, hsharp.2.1⟩,
    ⟨hisoD1, hsharp.2.2.1, hsharp.2.2.2⟩,
    ⟨hder.1, hder.2,
      wangTriangleToExactCouple_refl_isCollapsedFrom_two (F := PUnit.{1}) (ModuleCat.of ℤ ℤ)⟩⟩

end ProductWitness

end PaperLib.CategoryTheory.Exact

end
