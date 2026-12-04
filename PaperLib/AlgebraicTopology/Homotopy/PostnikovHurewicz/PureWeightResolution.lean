/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.RepresentationTheory.Homological.GroupHomology.ChangeOfGroups
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerWeightAlgebra

import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Fintype
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Rep.Iso
import TauCeti.RepresentationTheory.Rep.CoinvariantsTensor

/-!
# Chain-Level Power-Map Eigenweight Resolutions for Abelian Groups

This module defines the `PureWeightRes` framework: projective resolutions of the trivial
`R[G]`-module `R` equipped with `R`-linear contracting homotopies, augmentation-preserving lifts
of the `k`-th power endomorphisms `g ↦ g ^ k`, and orthogonal chain-level eigenweight projectors
on the coinvariant complex `(R ⊗ P)_G`.

## Main definitions

* `zpowGroupHom`: the `k`-th power endomorphism `g ↦ g ^ k` of a commutative group `G`.
* `trivialResHom`: canonical identification `Rep.trivial R G R ⟶ Rep.res φ (Rep.trivial R H R)`.
* `groupHomologyZpowMap`: the map induced on `H_n(G, R)` by `zpowGroupHom G k`.
* `PureWeightRes`: a projective resolution of `R` over `R[G]` with finite-rank free terms, an
  `R`-linear contracting homotopy, power-map lifts, and orthogonal chain-level weight projectors
  `π w` whose weight-1 homology vanishes in degrees `q ≥ 2`.
* `PureWeightRes.IsPureDeg`: pure-degree predicate `(∀ w n, w ≠ n → (W.π w).f n = 0)`.
* `pureWeightResPUnit`: pure-weight resolution for the trivial group `PUnit`.

## Main results

* `quasiIso_of_contractingHomotopy`: exactness of an augmented complex of `R[G]`-modules from an
  `R`-linear contracting homotopy.
* `PureWeightRes.aeval_weightAnnPoly_eq_zero`: any group admitting a `PureWeightRes R G` has
  `∏_{w=2}^q ((ψ_k)_* - k^w) = 0` on `H_q(G, R)` for all `q ≥ 2`.
* `PureWeightRes.groupHomologyZpowMap_of_pureDeg`:
  for a pure-degree resolution, `(ψ_k)_* = k ^ q • 𝟙` on `H_q(G, R)`.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Chapters I and III.
-/

public section

noncomputable section

open CategoryTheory Limits ZeroObject Representation
open scoped MonoidAlgebra

universe u

open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerWeightAlgebra

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution

/-! ### 1. Power endomorphisms and group-homology naturality -/

/-- The `k`-th power endomorphism `g ↦ g ^ k` of a commutative group `G`. -/
@[expose]
def zpowGroupHom (G : Type u) [CommGroup G] (k : ℤ) : G →* G where
  toFun g := g ^ k
  map_one' := one_zpow k
  map_mul' a b := mul_zpow a b k

@[simp]
theorem zpowGroupHom_apply {G : Type u} [CommGroup G] (k : ℤ) (g : G) :
    zpowGroupHom G k g = g ^ k := rfl

@[simp]
theorem zpowGroupHom_one (G : Type u) [CommGroup G] : zpowGroupHom G 1 = MonoidHom.id G := by
  ext g
  simp

theorem zpowGroupHom_mul (G : Type u) [CommGroup G] (a b : ℤ) :
    zpowGroupHom G (a * b) = (zpowGroupHom G a).comp (zpowGroupHom G b) := by
  ext g
  simp [zpow_mul']

theorem zpowGroupHom_naturality {G H : Type u} [CommGroup G] [CommGroup H]
    (φ : G →* H) (k : ℤ) :
    φ.comp (zpowGroupHom G k) = (zpowGroupHom H k).comp φ := by
  ext g
  simp [map_zpow]

/-- Canonical identification `Rep.trivial R G R ⟶ Rep.res φ (Rep.trivial R H R)` acting as the
identity on `R`. -/
@[expose]
def trivialResHom (R : Type u) [CommRing R] {G H : Type u} [Group G] [Group H] (φ : G →* H) :
    Rep.trivial R G R ⟶ Rep.res φ (Rep.trivial R H R) :=
  Rep.ofHom
    { toFun := id
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      isIntertwining' _ := rfl }

@[simp]
theorem trivialResHom_apply (R : Type u) [CommRing R] {G H : Type u} [Group G] [Group H]
    (φ : G →* H) (r : R) : (trivialResHom R φ).hom r = r := rfl

theorem trivialResHom_comp (R : Type u) [CommRing R] {G H K : Type u} [Group G] [Group H]
    [Group K] (φ : G →* H) (ψ : H →* K) :
    trivialResHom R φ ≫ (Rep.resFunctor φ).map (trivialResHom R ψ) =
      trivialResHom R (ψ.comp φ) := by
  exact Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl))

/-- Induced map on group homology `H_n(G, R)` by `zpowGroupHom G k` with trivial coefficients. -/
@[expose]
def groupHomologyZpowMap (R : Type u) [CommRing R] (G : Type u) [CommGroup G]
    (k : ℤ) (n : ℕ) :
    groupHomology (Rep.trivial R G R) n ⟶ groupHomology (Rep.trivial R G R) n :=
  groupHomology.map (zpowGroupHom G k) (trivialResHom R (zpowGroupHom G k)) n

theorem groupHomologyZpowMap_naturality (R : Type u) [CommRing R]
    {G H : Type u} [CommGroup G] [CommGroup H] (φ : G →* H) (k : ℤ) (n : ℕ) :
    groupHomologyZpowMap R G k n ≫ groupHomology.map φ (trivialResHom R φ) n =
      groupHomology.map φ (trivialResHom R φ) n ≫ groupHomologyZpowMap R H k n := by
  have h1 : groupHomologyZpowMap R G k n ≫ groupHomology.map φ (trivialResHom R φ) n =
      groupHomology.map (φ.comp (zpowGroupHom G k))
        (trivialResHom R (φ.comp (zpowGroupHom G k))) n := by
    rw [groupHomologyZpowMap, ← groupHomology.map_comp, trivialResHom_comp]
  have h2 : groupHomology.map φ (trivialResHom R φ) n ≫ groupHomologyZpowMap R H k n =
      groupHomology.map ((zpowGroupHom H k).comp φ)
        (trivialResHom R ((zpowGroupHom H k).comp φ)) n := by
    rw [groupHomologyZpowMap, ← groupHomology.map_comp, trivialResHom_comp]
  rw [h1, h2, zpowGroupHom_naturality]

/-! ### 2. Homology-map linearity helpers and contracting-homotopy exactness -/

theorem homologyMap_eq_of_f_eq {R : Type u} [CommRing R]
    {C D : ChainComplex (ModuleCat.{u} R) ℕ} {f g : C ⟶ D} {q : ℕ} (h : f.f q = g.f q) :
    HomologicalComplex.homologyMap f q = HomologicalComplex.homologyMap g q := by
  have hc : HomologicalComplex.cyclesMap f q = HomologicalComplex.cyclesMap g q := by
    rw [← cancel_mono (D.iCycles q), HomologicalComplex.cyclesMap_i,
      HomologicalComplex.cyclesMap_i, h]
  rw [← cancel_epi (C.homologyπ q), HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.homologyπ_naturality, hc]

theorem homologyMap_smul {R : Type u} [CommRing R]
    {C D : ChainComplex (ModuleCat.{u} R) ℕ} (c : R) (f : C ⟶ D) (q : ℕ) :
    HomologicalComplex.homologyMap (c • f) q = c • HomologicalComplex.homologyMap f q := by
  have hc : HomologicalComplex.cyclesMap (c • f) q = c • HomologicalComplex.cyclesMap f q := by
    rw [← cancel_mono (D.iCycles q), HomologicalComplex.cyclesMap_i, Linear.smul_comp,
      HomologicalComplex.cyclesMap_i, HomologicalComplex.smul_f_apply, Linear.comp_smul]
  rw [← cancel_epi (C.homologyπ q), HomologicalComplex.homologyπ_naturality, Linear.comp_smul,
    HomologicalComplex.homologyπ_naturality, ← Linear.smul_comp, hc]

theorem homologyMap_sum {R : Type u} [CommRing R] {ι : Type*} (s : Finset ι)
    {C D : ChainComplex (ModuleCat.{u} R) ℕ} (f : ι → (C ⟶ D)) (q : ℕ) :
    HomologicalComplex.homologyMap (∑ i ∈ s, f i) q =
      ∑ i ∈ s, HomologicalComplex.homologyMap (f i) q := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HomologicalComplex.homologyMap_add, ih]

/-- An augmented chain complex of `R[G]`-modules admitting an `R`-linear contracting homotopy is a
quasi-isomorphism onto `R` concentrated in degree `0`. -/
theorem quasiIso_of_contractingHomotopy {R G : Type u} [CommRing R] [CommGroup G]
    (K : ChainComplex (Rep.{u} R G) ℕ)
    (π : K ⟶ (ChainComplex.single₀ (Rep.{u} R G)).obj (Rep.trivial R G R))
    (s : R →ₗ[R] (K.X 0).V) (h : ∀ n, (K.X n).V →ₗ[R] (K.X (n + 1)).V)
    (ε_s : ∀ r, (π.f 0).hom (s r) = r)
    (dh_zero : ∀ x, (K.d 1 0).hom (h 0 x) + s ((π.f 0).hom x) = x)
    (dh_succ : ∀ n x, (K.d (n + 2) (n + 1)).hom (h (n + 1) x) +
      h n ((K.d (n + 1) n).hom x) = x) :
    QuasiIso π where
  quasiIsoAt m := by
    cases m with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,
        ShortComplex.quasiIso_iff_of_zeros' _ (K.shape 0 0 (by simp)) rfl rfl]
      refine ⟨?_, (Rep.epi_iff_surjective _).2 fun r ↦ ⟨s r, ε_s r⟩⟩
      apply (forget₂ _ (ModuleCat R)).reflects_exact_of_faithful
      rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
      ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨y, rfl⟩
        have hcomp : K.d 1 0 ≫ π.f 0 = 0 := by
          have hc := (π.comm 1 0).symm
          have hd0 : ((ChainComplex.single₀ (Rep.{u} R G)).obj (Rep.trivial R G R)).d 1 0 = 0 :=
            (HomologicalComplex.isZero_single_obj_X _ 0 _ 1 (by omega)).eq_of_src _ _
          rw [hd0, comp_zero] at hc
          exact hc
        exact congrArg (fun f : K.X 1 ⟶ _ ↦ f.hom y) hcomp
      · intro hx
        refine ⟨h 0 x, ?_⟩
        have h1 := dh_zero x
        have hx' : ((π.f 0).hom x : R) = (0 : R) := hx
        rw [hx', map_zero, add_zero] at h1
        exact h1
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
      apply (forget₂ _ (ModuleCat R)).reflects_exact_of_faithful
      rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
      ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨y, rfl⟩
        exact congrArg (fun f : K.X (n + 2) ⟶ K.X n ↦ f.hom y) (K.d_comp_d (n + 2) (n + 1) n)
      · intro hx
        refine ⟨h (n + 1) x, ?_⟩
        have h1 := dh_succ n x
        have hx' : (K.d (n + 1) n).hom x = 0 := hx
        rw [hx', (h n).map_zero, add_zero] at h1
        exact h1

/-! ### 3. Pure-weight projective resolutions -/

/-- A projective resolution of the trivial `R[G]`-module `R` carrying finite-rank free terms, an
`R`-linear contracting homotopy, power-map lifts `α k`, and orthogonal chain-level weight
projectors `π w` on `C = (R ⊗ P)_G` whose weight-1 homology vanishes in degrees `q ≥ 2`. -/
structure PureWeightRes (R : Type u) [CommRing R] (G : Type u) [CommGroup G] where
  /-- Underlying projective resolution of the trivial `R[G]`-module `R`. -/
  P : ProjectiveResolution (Rep.trivial R G R)
  /-- Indexing type of a finite free `R[G]`-basis in each homological degree. -/
  idx : ℕ → Type u
  /-- Finiteness of the free basis index type in each degree. -/
  fintypeIdx : ∀ n, Fintype (idx n)
  /-- Degreewise isomorphism identifying `P.complex.X n` with `Rep.free R G (idx n)`. -/
  freeIso : ∀ n, P.complex.X n ≅ Rep.free R G (idx n)
  /-- `R`-linear section of the augmentation `P.π.f 0 : P₀ → R`. -/
  s : R →ₗ[R] (P.complex.X 0).V
  /-- `R`-linear contracting homotopy on the augmented resolution `P → R`. -/
  h : ∀ n, (P.complex.X n).V →ₗ[R] (P.complex.X (n + 1)).V
  ε_s : ∀ r, (P.π.f 0).hom (s r) = r
  dh_zero : ∀ x, (P.complex.d 1 0).hom (h 0 x) + s ((P.π.f 0).hom x) = x
  dh_succ : ∀ n x, (P.complex.d (n + 2) (n + 1)).hom (h (n + 1) x) +
    h n ((P.complex.d (n + 1) n).hom x) = x
  /-- Semilinear chain lift of the `k`-th power endomorphism `g ↦ g ^ k` on `G`. -/
  α : ∀ k : ℤ, P.complex ⟶
    ((Rep.resFunctor (zpowGroupHom G k)).mapHomologicalComplex _).obj P.complex
  α_zero : ∀ k : ℤ,
    (α k).f 0 ≫ (Rep.resFunctor (zpowGroupHom G k)).map (P.π.f 0) =
      P.π.f 0 ≫ trivialResHom R (zpowGroupHom G k)
  /-- Orthogonal chain-level weight-`w` projector on the coinvariant complex `(R ⊗ P)_G`. -/
  π : ℕ → (P.complex.coinvariantsTensorObj (Rep.trivial R G R) ⟶
    P.complex.coinvariantsTensorObj (Rep.trivial R G R))
  π_eq_zero_of_lt : ∀ w n, n < w → (π w).f n = 0
  π_sum : ∀ n, ∑ w ∈ Finset.range (n + 1), (π w).f n = 𝟙 _
  π_mul : ∀ u v, π u ≫ π v = if u = v then π u else 0
  π_zpow : ∀ (k : ℤ) (n : ℕ),
    ((zpowGroupHom G k).coinvariantsTensorChainMap (trivialResHom R (zpowGroupHom G k))
        (α k)).f n =
      ∑ w ∈ Finset.range (n + 1), (k : R) ^ w • (π w).f n
  /-- Chain-map retraction from `(R ⊗ P)_G` onto the degree-`0` complex `R[0]`. -/
  r₀ : P.complex.coinvariantsTensorObj (Rep.trivial R G R) ⟶
    (ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  /-- Chain-map section from `R[0]` into `(R ⊗ P)_G` splitting `π 0`. -/
  i₀ : (ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R) ⟶
    P.complex.coinvariantsTensorObj (Rep.trivial R G R)
  r₀_comp_i₀ : r₀ ≫ i₀ = π 0
  π_one_homology : ∀ q ≥ 2, HomologicalComplex.homologyMap (π 1) q = 0

/-- A pure-weight resolution has pure degree if its chain-level weight-`w` projector vanishes
outside homological degree `w`. -/
@[expose]
def PureWeightRes.IsPureDeg {R : Type u} [CommRing R] {G : Type u} [CommGroup G]
    (W : PureWeightRes R G) : Prop :=
  ∀ w n, w ≠ n → (W.π w).f n = 0

theorem PureWeightRes.homologyMap_pi_zero {R : Type u} [CommRing R] {G : Type u} [CommGroup G]
    (W : PureWeightRes R G) {q : ℕ} (hq : 1 ≤ q) :
    HomologicalComplex.homologyMap (W.π 0) q = 0 := by
  rw [← W.r₀_comp_i₀, HomologicalComplex.homologyMap_comp]
  have hz : IsZero (((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R)).homology q) :=
    HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 0 (ModuleCat.of R R) q
      (by omega)
  rw [hz.eq_of_tgt (HomologicalComplex.homologyMap W.r₀ q) 0, zero_comp]

private theorem alpha_zero_for_nat {R : Type u} [CommRing R] {G : Type u} [CommGroup G]
    (W : PureWeightRes R G) (k : ℤ) :
    (W.α k).f 0 ≫ (Rep.resFunctor (zpowGroupHom G k)).map (W.P.π.f 0) = W.P.π.f 0 := by
  have h := W.α_zero k
  refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
  exact congrArg (fun f : W.P.complex.X 0 ⟶ _ ↦ f.hom x) h

/-- Any group admitting a `PureWeightRes R G` has `weightAnnPoly R k q` annihilating `(ψ_k)_*`
on `H_q(G, R)` for all `q ≥ 2`. -/
theorem PureWeightRes.aeval_weightAnnPoly_eq_zero {R : Type u} [CommRing R] {G : Type u}
    [CommGroup G] (W : PureWeightRes R G) (k : ℤ) {q : ℕ} (hq : 2 ≤ q) :
    Polynomial.aeval (groupHomologyZpowMap R G k q).hom (weightAnnPoly R k q) = 0 := by
  let C := W.P.complex.coinvariantsTensorObj (Rep.trivial R G R)
  let e := groupHomologyIso (Rep.trivial R G R) q W.P
  let φC : C ⟶ C := (zpowGroupHom G k).coinvariantsTensorChainMap
    (trivialResHom R (zpowGroupHom G k)) (W.α k)
  have hnat : groupHomologyZpowMap R G k q ≫ e.hom =
      e.hom ≫ HomologicalComplex.homologyMap φC q :=
    (zpowGroupHom G k).groupHomologyIso_hom_naturality (trivialResHom R (zpowGroupHom G k))
      W.P W.P (W.α k) (alpha_zero_for_nat W k) q
  have hconj : Polynomial.aeval (groupHomologyZpowMap R G k q).hom (weightAnnPoly R k q) = 0 ↔
      Polynomial.aeval (HomologicalComplex.homologyMap φC q).hom (weightAnnPoly R k q) = 0 := by
    have hc := comp_aeval_of_comm (R := R) e.hom.hom
      (by simpa [ModuleCat.hom_comp] using congrArg ModuleCat.Hom.hom hnat)
      (weightAnnPoly R k q)
    constructor
    · intro h
      rw [h, LinearMap.comp_zero] at hc
      ext x
      have hx := LinearMap.congr_fun hc (e.inv x)
      simpa [LinearMap.comp_apply, show e.hom (e.inv x) = x from
        ConcreteCategory.congr_hom e.inv_hom_id x] using hx.symm
    · intro h
      rw [h, LinearMap.zero_comp] at hc
      ext x
      apply (ModuleCat.mono_iff_injective e.hom).1 inferInstance
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hc x
  rw [hconj]
  let E : ℕ → Module.End R (C.homology q) := fun w ↦ (HomologicalComplex.homologyMap (W.π w) q).hom
  have hE_mul : ∀ u v, E u * E v = if u = v then E u else 0 := fun u v ↦ by
    have h := congrArg (fun f : C ⟶ C ↦ (HomologicalComplex.homologyMap f q).hom) (W.π_mul v u)
    rw [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp] at h
    by_cases huv : u = v
    · subst huv
      simpa [E, Module.End.mul_eq_comp] using h
    · have hvu : v ≠ u := Ne.symm huv
      simpa [E, huv, hvu, Module.End.mul_eq_comp] using h
  have hsplit : Finset.range (q + 1) = insert 0 (insert 1 (Finset.Icc 2 q)) := by
    ext w
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : E 0 = 0 := by simp [E, W.homologyMap_pi_zero (q := q) (by omega)]
  have h1 : E 1 = 0 := by simp [E, W.π_one_homology q hq]
  have hsum_f : ∀ (c : ℕ → R),
      (∑ w ∈ Finset.range (q + 1), c w • W.π w).f q =
        ∑ w ∈ Finset.range (q + 1), c w • (W.π w).f q := fun c ↦ by
    induction Finset.range (q + 1) using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, HomologicalComplex.add_f_apply, ih]
  have hφ_sum : (HomologicalComplex.homologyMap φC q).hom =
      ∑ w ∈ Finset.Icc 2 q, (k : R) ^ w • E w := by
    let S : C ⟶ C := ∑ w ∈ Finset.range (q + 1), (k : R) ^ w • W.π w
    have hEq : HomologicalComplex.homologyMap φC q = HomologicalComplex.homologyMap S q :=
      homologyMap_eq_of_f_eq ((W.π_zpow k q).trans (hsum_f (fun w ↦ (k : R) ^ w)).symm)
    have hS : (HomologicalComplex.homologyMap S q).hom =
        ∑ w ∈ Finset.range (q + 1), (k : R) ^ w • E w := by
      rw [show S = ∑ w ∈ Finset.range (q + 1), (k : R) ^ w • W.π w from rfl, homologyMap_sum,
        ModuleCat.hom_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [homologyMap_smul]
      rfl
    rw [hEq, hS, hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), h0, h1]
    simp
  have hId : (1 : Module.End R (C.homology q)) = ∑ w ∈ Finset.Icc 2 q, E w := by
    let S : C ⟶ C := ∑ w ∈ Finset.range (q + 1), W.π w
    have hEq : HomologicalComplex.homologyMap (𝟙 C) q = HomologicalComplex.homologyMap S q :=
      homologyMap_eq_of_f_eq ((W.π_sum q).symm.trans (by simpa using (hsum_f (fun _ ↦ 1)).symm))
    have hS : (HomologicalComplex.homologyMap S q).hom = ∑ w ∈ Finset.range (q + 1), E w := by
      rw [show S = ∑ w ∈ Finset.range (q + 1), W.π w from rfl, homologyMap_sum, ModuleCat.hom_sum]
    calc (1 : Module.End R (C.homology q))
        = (HomologicalComplex.homologyMap (𝟙 C) q).hom := by simp [Module.End.one_eq_id]
      _ = ∑ w ∈ Finset.range (q + 1), E w := by rw [hEq, hS]
      _ = ∑ w ∈ Finset.Icc 2 q, E w := by
          rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), h0, h1,
            zero_add, zero_add]
  have hmul : ∀ u ∈ Finset.Icc 2 q,
      (HomologicalComplex.homologyMap φC q).hom * E u = (k : R) ^ u • E u := fun u hu ↦ by
    rw [hφ_sum, Finset.sum_mul, Finset.sum_eq_single u]
    · simp [hE_mul]
    · intro v _ hvu
      simp [hE_mul, hvu]
    · intro hnu
      exact absurd hu hnu
  calc Polynomial.aeval (HomologicalComplex.homologyMap φC q).hom (weightAnnPoly R k q)
      = Polynomial.aeval (HomologicalComplex.homologyMap φC q).hom (weightAnnPoly R k q) * 1 :=
        (mul_one _).symm
    _ = ∑ u ∈ Finset.Icc 2 q,
          Polynomial.aeval (HomologicalComplex.homologyMap φC q).hom (weightAnnPoly R k q) *
            E u := by rw [hId, Finset.mul_sum]
    _ = ∑ u ∈ Finset.Icc 2 q,
          (weightAnnPoly R k q).eval ((k : R) ^ u) • E u :=
        Finset.sum_congr rfl fun u hu ↦
          aeval_mul_of_mul_eq_smul (hmul u hu) (weightAnnPoly R k q)
    _ = 0 := Finset.sum_eq_zero fun u hu ↦ by rw [eval_weightAnnPoly_pow hu, zero_smul]

/-- For a pure-degree resolution (`IsPureDeg`), `(ψ_k)_* = k ^ q • 𝟙` on `H_q(G, R)` in every
degree `q`. -/
theorem PureWeightRes.groupHomologyZpowMap_of_pureDeg {R : Type u} [CommRing R]
    {G : Type u} [CommGroup G] (W : PureWeightRes R G) (hp : W.IsPureDeg) (k : ℤ) (q : ℕ) :
    groupHomologyZpowMap R G k q = (k : R) ^ q • 𝟙 (groupHomology (Rep.trivial R G R) q) := by
  let C := W.P.complex.coinvariantsTensorObj (Rep.trivial R G R)
  let e := groupHomologyIso (Rep.trivial R G R) q W.P
  let φC : C ⟶ C := (zpowGroupHom G k).coinvariantsTensorChainMap
    (trivialResHom R (zpowGroupHom G k)) (W.α k)
  have hnat : groupHomologyZpowMap R G k q ≫ e.hom =
      e.hom ≫ HomologicalComplex.homologyMap φC q :=
    (zpowGroupHom G k).groupHomologyIso_hom_naturality (trivialResHom R (zpowGroupHom G k))
      W.P W.P (W.α k) (alpha_zero_for_nat W k) q
  have hφ : φC.f q = ((k : R) ^ q • 𝟙 C).f q := by
    have h1 := W.π_zpow k q
    have h2 := W.π_sum q
    rw [Finset.sum_eq_single q (fun w _ hw ↦ by rw [hp w q hw, smul_zero])
      (fun h ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_self q)) h)] at h1
    rw [Finset.sum_eq_single q (fun w _ hw ↦ hp w q hw)
      (fun h ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_self q)) h)] at h2
    rw [h1, h2]
    rfl
  have hH : HomologicalComplex.homologyMap φC q = (k : R) ^ q • 𝟙 (C.homology q) := by
    rw [homologyMap_eq_of_f_eq hφ, homologyMap_smul, HomologicalComplex.homologyMap_id]
  rw [hH, Linear.comp_smul, Category.comp_id, ← Category.id_comp e.hom, ← Linear.smul_comp] at hnat
  exact (cancel_mono e.hom).1 hnat

/-! ### 4. Standard rank-1 / rank-0 free isomorphisms and the trivial group -/

/-- Identification `Rep.leftRegular R G ≅ Rep.free R G PUnit`. -/
def leftRegularIsoFreePUnit (R G : Type u) [CommRing R] [CommGroup G] :
    Rep.leftRegular R G ≅ Rep.free R G PUnit.{u + 1} :=
  Rep.mkIso <|
    { toLinearEquiv :=
        { toFun x := Finsupp.single PUnit.unit x
          invFun f := f PUnit.unit
          left_inv x := by simp
          right_inv f := by
            ext
            simp
          map_add' x y := by simp
          map_smul' r x := by simp }
      isIntertwining' g := by
        apply LinearMap.ext
        intro x
        simp [Representation.free, Representation.finsupp_single] }

/-- Identification `(0 : Rep R G) ≅ Rep.free R G PEmpty`. -/
def zeroIsoFreePEmpty (R G : Type u) [CommRing R] [CommGroup G] :
    (0 : Rep.{u} R G) ≅ Rep.free R G PEmpty.{u + 1} :=
  have hsub : Subsingleton (0 : Rep.{u} R G).V :=
    ModuleCat.subsingleton_of_isZero
      ((forget₂ (Rep.{u} R G) (ModuleCat R)).map_isZero (isZero_zero _))
  Rep.mkIso <|
    { toLinearEquiv :=
        { toFun _ := 0
          invFun _ := 0
          left_inv _ := hsub.elim _ _
          right_inv _ := Subsingleton.elim _ _
          map_add' _ _ := Subsingleton.elim _ _
          map_smul' _ _ := Subsingleton.elim _ _ }
      isIntertwining' _ := LinearMap.ext fun _ ↦ Subsingleton.elim _ _ }

/-- Pure-weight resolution for the trivial group `PUnit`. -/
def pureWeightResPUnit (R : Type u) [CommRing R] : PureWeightRes R PUnit.{u + 1} :=
  let P : ProjectiveResolution (Rep.trivial R PUnit.{u + 1} R) :=
    { complex :=
        (ChainComplex.single₀ (Rep.{u} R PUnit.{u + 1})).obj (Rep.trivial R PUnit.{u + 1} R)
      projective n := by
        cases n with
        | zero => exact Rep.trivial_projective_of_subsingleton
        | succ n =>
          have hz : IsZero (((ChainComplex.single₀ (Rep.{u} R PUnit.{u + 1})).obj
              (Rep.trivial R PUnit.{u + 1} R)).X (n + 1)) :=
            HomologicalComplex.isZero_single_obj_X _ 0 _ (n + 1) (by omega)
          exact Projective.of_iso (hz.isoZero.trans (zeroIsoFreePEmpty R PUnit.{u + 1})).symm
            inferInstance
      π := 𝟙 _
      quasiIso := inferInstance }
  let e0 : (P.complex.X 0) ≅ Rep.leftRegular R PUnit.{u + 1} :=
    Rep.mkIso <|
      { toLinearEquiv :=
          { toFun r := MonoidAlgebra.single PUnit.unit r
            invFun x := x.coeff PUnit.unit
            left_inv r := by simp
            right_inv x := by
              induction x using MonoidAlgebra.induction_linear with
              | zero => simp
              | add a b ha hb =>
                dsimp only at ha hb ⊢
                rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.single_add, ha, hb]
              | single g r =>
                cases g
                simp
            map_add' a b := MonoidAlgebra.single_add PUnit.unit a b
            map_smul' r a := by simp }
        isIntertwining' g := by
          cases g
          apply LinearMap.ext
          intro r
          change MonoidAlgebra.single PUnit.unit r =
            (Representation.leftRegular R PUnit.{u + 1}) PUnit.unit
              (MonoidAlgebra.single PUnit.unit r)
          simp }
  let C := P.complex.coinvariantsTensorObj (Rep.trivial R PUnit.{u + 1} R)
  let S0 := (ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  have hC_zero : ∀ n : ℕ, IsZero (C.X (n + 1)) := fun n ↦
    ((Rep.coinvariantsTensor R PUnit.{u + 1}).obj _).map_isZero
      (HomologicalComplex.isZero_single_obj_X _ 0 _ (n + 1) (by omega))
  let eC0 : C.X 0 ≅ ModuleCat.of R R :=
    ((Rep.coinvariantsTensor R PUnit.{u + 1}).obj (Rep.trivial R PUnit.{u + 1} R)).mapIso e0 ≪≫
      (coinvariantsTprodLeftRegularLEquiv (Rep.trivial R PUnit.{u + 1} R).ρ).toModuleIso
  let r₀ : C ⟶ S0 :=
    { f n := match n with | 0 => eC0.hom | _ + 1 => 0
      comm' i j h := by
        obtain rfl : j + 1 = i := by simpa using h
        cases j with | zero => exact (hC_zero 0).eq_of_src _ _ | succ j => simp }
  let i₀ : S0 ⟶ C :=
    { f n := match n with | 0 => eC0.inv | _ + 1 => 0
      comm' i j h := by
        obtain rfl : j + 1 = i := by simpa using h
        cases j with
        | zero => exact (HomologicalComplex.isZero_single_obj_X _ 0 _ 1 (by omega)).eq_of_src _ _
        | succ j => simp }
  { P := P
    idx := fun n ↦ match n with | 0 => PUnit.{u + 1} | _ + 1 => PEmpty.{u + 1}
    fintypeIdx := fun n ↦ match n with | 0 => inferInstance | _ + 1 => inferInstance
    freeIso := fun n ↦ match n with
      | 0 => e0 ≪≫ leftRegularIsoFreePUnit R PUnit.{u + 1}
      | n + 1 =>
        (HomologicalComplex.isZero_single_obj_X _ 0 _ (n + 1) (by omega)).isoZero ≪≫
          zeroIsoFreePEmpty R PUnit.{u + 1}
    s := LinearMap.id
    h _ := 0
    ε_s _ := rfl
    dh_zero x := by
      change (0 : (P.complex.X 0).V) + x = x
      exact zero_add x
    dh_succ n _ := by
      have hz : IsZero (P.complex.X (n + 1)) :=
        HomologicalComplex.isZero_single_obj_X _ 0 _ (n + 1) (by omega)
      have _ : Subsingleton (P.complex.X (n + 1)).V :=
        ModuleCat.subsingleton_of_isZero ((forget₂ _ (ModuleCat R)).map_isZero hz)
      exact Subsingleton.elim _ _
    α _ :=
      { f _ := Rep.ofHom
          { toFun := id
            map_add' _ _ := rfl
            map_smul' _ _ := rfl
            isIntertwining' g := by
              cases g
              rfl }
        comm' _ _ _ := by
          ext
          rfl }
    α_zero _ := Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl))
    π w := if w = 0 then 𝟙 _ else 0
    π_eq_zero_of_lt w n h := by
      have hw : w ≠ 0 := by omega
      simp [hw]
    π_sum n := by
      rw [Finset.sum_eq_single 0 (fun w _ hw ↦ by simp [hw]) (by simp)]
      simp
    π_mul u v := by
      by_cases hu : u = 0
      · by_cases hv : v = 0
        · simp [hu, hv]
        · simp [hu, hv, Ne.symm hv]
      · by_cases hv : v = 0
        · simp [hu, hv]
        · by_cases huv : u = v
          · simp [hv, huv]
          · simp [hv, huv]
    π_zpow k n := by
      rw [Finset.sum_eq_single 0 (fun w _ hw ↦ by simp [hw]) (by simp)]
      simp only [pow_zero, one_smul, ↓reduceIte, HomologicalComplex.id_f]
      cases n with
      | zero =>
        refine Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun a c ↦ ?_)
        exact MonoidHom.coinvariantsTensorChainMap_f_mk _ _ _ 0 a c
      | succ n => exact (hC_zero n).eq_of_src _ _
    r₀ := r₀
    i₀ := i₀
    r₀_comp_i₀ := by
      ext n : 1
      cases n with
      | zero => simp [r₀, i₀]
      | succ n => exact (hC_zero n).eq_of_src _ _
    π_one_homology _ _ := by simp }

/-- The trivial-group resolution `pureWeightResPUnit R` has pure degree. -/
theorem pureWeightResPUnit_isPureDeg (R : Type u) [CommRing R] :
    (pureWeightResPUnit R).IsPureDeg := by
  intro w n hwn
  cases n with
  | zero =>
    have hpi : (pureWeightResPUnit R).π w = 0 := by
      dsimp only [pureWeightResPUnit]
      exact ite_eq_right fun h ↦ absurd h hwn
    rw [hpi]
    rfl
  | succ n =>
    have hz : IsZero ((((ChainComplex.single₀ (Rep.{u} R PUnit.{u + 1})).obj
        (Rep.trivial R PUnit.{u + 1} R)).coinvariantsTensorObj
          (Rep.trivial R PUnit.{u + 1} R)).X (n + 1)) :=
      ((Rep.coinvariantsTensor R PUnit.{u + 1}).obj _).map_isZero
        (HomologicalComplex.isZero_single_obj_X _ 0 _ (n + 1) (by omega))
    exact hz.eq_of_src _ _

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution
