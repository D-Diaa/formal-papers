/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Spectra.ChainSpectrum

/-!
# Connective Cover Bousfield–Friedlander Chain Spectra

Levelwise `m`-connective subcomplexes `τ_{≥ m} C` of `ℤ`-graded chain complexes of `R`-modules,
connective cover sequential chain spectra `τ_{≥ p} X` (`connectiveCover X p`) and their functorial
levelwise monomorphic inclusions `ι_{≥ p}^X : τ_{≥ p} X ⟶ X`, induced `R`-linear stable homology
isomorphisms `π_t(τ_{≥ p} X) ≃ₗ[R] π_t(X)` for `t ≥ p` and vanishing for `t < p`, preservation of
`Ω`-fibrancy, and `[Nontrivial R]` separation on the constant Eilenberg–Mac Lane spectrum `H(R)`.
All results are proved under standard Lean axioms.

## Main definitions

All public declarations live in `namespace PaperLib.AlgebraicTopology.ChainSpectrum`:

- `connectiveSubmodule`, `connectiveChainComplex`, `connectiveChainComplexIncl`,
  `connectiveChainComplexMap`: levelwise `m`-connective submodules, subcomplexes `τ_{≥ m} C`,
  monomorphic inclusions, and induced morphisms.
- `connectiveCover`, `connectiveCoverIncl`, `connectiveCoverMap`, `connectiveCoverFunctor`,
  `connectiveCoverInclNatTrans`: connective cover sequential chain spectra `τ_{≥ p} X`, monomorphic
  inclusions `ι_{≥ p}^X : τ_{≥ p} X ⟶ X`, functorial endofunctor, and natural transformation.
- `connectiveCoverStableHomologyEquiv`, `connectiveCoverZeroConstStableHomologyZeroEquiv`:
  canonical `R`-linear stable homology isomorphisms for `t ≥ p` and at `p = t = 0` on `H(R)`.

## Main results

- `instMonoConnectiveChainComplexIncl`, `instMonoConnectiveCoverIncl`: monomorphism instances for
  the connective subcomplex and connective cover inclusions.
- `bijective_stableHomologyMap_connectiveCoverIncl_of_le`,
  `subsingleton_connectiveCover_stableHomology_of_lt`: bijectivity of the induced map on stable
  homology for `t ≥ p` and vanishing for `t < p`.
- `instIsOmegaFibrantConnectiveCover`: preservation of `Ω`-fibrancy by connective covers.
- `nontrivial_connectiveCoverZeroConst_zero_and_subsingleton_neg_one`: separation of
  `τ_{≥ 0} H(R)` from `H(R)` over any `[Nontrivial R]`.

## References

- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994, `doi:10.1017/cbo9781139644136`,
  ISBN 0-521-43500-5.
- J. F. Adams, *Stable Homotopy and Generalised Homology*, University of Chicago Press, 1974.
-/

public section

open CategoryTheory Category HomologicalComplex
open PaperLib.AlgebraicTopology PaperLib.AlgebraicTopology.ChainSpectrum

universe u

namespace PaperLib.AlgebraicTopology.ChainSpectrum

section ConnectiveCover

variable {R : Type u} [CommRing R]

/-! ### Levelwise Connective Subcomplexes -/

/-- The `m`-connective `R`-submodule of `C.X k` (`⊥`, `ker d`, or `⊤`). -/
def connectiveSubmodule (C : ChainComplex (ModuleCat.{u} R) ℤ) (m k : ℤ) : Submodule R ↥(C.X k) :=
  if k < m then ⊥ else if k = m then LinearMap.ker (C.d k (k - 1)).hom else ⊤

/-- Explicit piecewise formula for `connectiveSubmodule C m k`. -/
theorem connectiveSubmodule_def (C : ChainComplex (ModuleCat.{u} R) ℤ) (m k : ℤ) :
    connectiveSubmodule C m k =
      if k < m then ⊥ else if k = m then LinearMap.ker (C.d k (k - 1)).hom else ⊤ := by rfl

/-- Below cutoff `m`, `connectiveSubmodule C m k` is `⊥`. -/
@[simp, grind =] theorem connectiveSubmodule_of_lt (C : ChainComplex (ModuleCat.{u} R) ℤ)
    {m k : ℤ} (h : k < m) : connectiveSubmodule C m k = ⊥ := by simp [connectiveSubmodule, h]

/-- At cutoff `m`, `connectiveSubmodule C m m` is `LinearMap.ker (C.d m (m - 1)).hom`. -/
@[simp, grind =] theorem connectiveSubmodule_self (C : ChainComplex (ModuleCat.{u} R) ℤ) (m : ℤ) :
    connectiveSubmodule C m m = LinearMap.ker (C.d m (m - 1)).hom := by simp [connectiveSubmodule]

/-- Above cutoff `m`, `connectiveSubmodule C m k` is `⊤`. -/
@[simp, grind =] theorem connectiveSubmodule_of_gt (C : ChainComplex (ModuleCat.{u} R) ℤ)
    {m k : ℤ} (h : m < k) : connectiveSubmodule C m k = ⊤ := by
  simp [connectiveSubmodule, not_lt.mpr h.le, h.ne']

/-- Below degree `m`, membership in `connectiveSubmodule C m k` forces vanishing. -/
theorem mem_connectiveSubmodule_of_lt (C : ChainComplex (ModuleCat.{u} R) ℤ) {m k : ℤ} (h : k < m)
    (x : ↥(C.X k)) : x ∈ connectiveSubmodule C m k ↔ x = 0 := by simp [h]

/-- In cutoff degree `m`, `connectiveSubmodule C m m` consists of `m`-cycles. -/
theorem mem_connectiveSubmodule_self (C : ChainComplex (ModuleCat.{u} R) ℤ) (m : ℤ)
    (x : ↥(C.X m)) : x ∈ connectiveSubmodule C m m ↔ (C.d m (m - 1)).hom x = 0 := by simp

/-- Above degree `m`, every `k`-chain lies in `connectiveSubmodule C m k`. -/
theorem mem_connectiveSubmodule_of_gt (C : ChainComplex (ModuleCat.{u} R) ℤ) {m k : ℤ} (h : m < k)
    (x : ↥(C.X k)) : x ∈ connectiveSubmodule C m k := by simp [h]

/-- The differential of `C` maps `connectiveSubmodule C m i` into `connectiveSubmodule C m j`. -/
theorem d_mem_connectiveSubmodule (C : ChainComplex (ModuleCat.{u} R) ℤ) (m i j : ℤ)
    (x : connectiveSubmodule C m i) : (C.d i j).hom x.1 ∈ connectiveSubmodule C m j := by
  by_cases hrel : (ComplexShape.down ℤ).Rel i j
  · have hij : j + 1 = i := hrel
    rcases lt_trichotomy j m with hjm | rfl | hmj
    · rw [mem_connectiveSubmodule_of_lt C hjm]
      rcases lt_or_eq_of_le (show i ≤ m by omega) with him | rfl
      · rw [(mem_connectiveSubmodule_of_lt C him x.1).mp x.2, map_zero]
      · obtain rfl : j = i - 1 := by omega
        exact (mem_connectiveSubmodule_self C i x.1).mp x.2
    · rw [mem_connectiveSubmodule_self]
      change ((C.d i j ≫ C.d j (j - 1)).hom) x.1 = 0
      rw [C.d_comp_d]
      rfl
    · exact mem_connectiveSubmodule_of_gt C hmj _
  · rw [C.shape i j hrel]
    exact (connectiveSubmodule C m j).zero_mem

/-- Every chain map `φ : C ⟶ D` preserves `connectiveSubmodule` in every degree. -/
theorem map_mem_connectiveSubmodule {C D : ChainComplex (ModuleCat.{u} R) ℤ} (φ : C ⟶ D) (m k : ℤ)
    (x : connectiveSubmodule C m k) : (φ.f k).hom x.1 ∈ connectiveSubmodule D m k := by
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · rw [mem_connectiveSubmodule_of_lt D hlt, (mem_connectiveSubmodule_of_lt C hlt x.1).mp x.2,
      map_zero]
  · rw [mem_connectiveSubmodule_self]
    have hcomm : (D.d k (k - 1)).hom ((φ.f k).hom x.1) =
        (φ.f (k - 1)).hom ((C.d k (k - 1)).hom x.1) := congr($(φ.comm k (k - 1)).hom x.1)
    rw [hcomm, (mem_connectiveSubmodule_self C k x.1).mp x.2, map_zero]
  · exact mem_connectiveSubmodule_of_gt D hgt _

/-- The `m`-connective subcomplex `τ_{≥ m} C` of a `ℤ`-graded chain complex `C` of `R`-modules. -/
@[expose] def connectiveChainComplex (C : ChainComplex (ModuleCat.{u} R) ℤ) (m : ℤ) :
    ChainComplex (ModuleCat.{u} R) ℤ where
  X k := ModuleCat.of R (connectiveSubmodule C m k)
  d i j := ModuleCat.ofHom <| LinearMap.codRestrict (connectiveSubmodule C m j)
    ((C.d i j).hom.comp (connectiveSubmodule C m i).subtype) (d_mem_connectiveSubmodule C m i j)
  shape i j h := by
    apply ModuleCat.hom_ext
    ext x
    simp [C.shape i j h]
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    ext x
    change ((C.d i j ≫ C.d j k).hom) x.1 = 0
    rw [C.d_comp_d]
    rfl

/-- The degree-`k` module of `connectiveChainComplex C m` is `connectiveSubmodule C m k`. -/
@[simp, grind =] theorem connectiveChainComplex_X (C : ChainComplex (ModuleCat.{u} R) ℤ)
    (m k : ℤ) : (connectiveChainComplex C m).X k = ModuleCat.of R (connectiveSubmodule C m k) := rfl

/-- The differential of `connectiveChainComplex C m` is the restriction of `C.d i j`. -/
@[simp, grind =] theorem connectiveChainComplex_d (C : ChainComplex (ModuleCat.{u} R) ℤ)
    (m i j : ℤ) : (connectiveChainComplex C m).d i j = ModuleCat.ofHom
      (LinearMap.codRestrict (connectiveSubmodule C m j)
        ((C.d i j).hom.comp (connectiveSubmodule C m i).subtype)
        (d_mem_connectiveSubmodule C m i j)) := rfl

/-- The monomorphic inclusion `τ_{≥ m} C ⟶ C` of the `m`-connective subcomplex. -/
def connectiveChainComplexIncl (C : ChainComplex (ModuleCat.{u} R) ℤ) (m : ℤ) :
    connectiveChainComplex C m ⟶ C where
  f k := ModuleCat.ofHom (connectiveSubmodule C m k).subtype
  comm' _ _ _ := by
    apply ModuleCat.hom_ext
    ext x
    rfl

/-- The degree-`k` component of `connectiveChainComplexIncl C m` is the submodule inclusion. -/
@[simp, grind =] theorem connectiveChainComplexIncl_f (C : ChainComplex (ModuleCat.{u} R) ℤ)
    (m k : ℤ) : (connectiveChainComplexIncl C m).f k =
      ModuleCat.ofHom (connectiveSubmodule C m k).subtype := by rfl

/-- Degreewise monomorphism instance for `connectiveChainComplexIncl`. -/
instance instMonoConnectiveChainComplexInclF (C : ChainComplex (ModuleCat.{u} R) ℤ) (m k : ℤ) :
    Mono ((connectiveChainComplexIncl C m).f k) :=
  (ModuleCat.mono_iff_injective ((connectiveChainComplexIncl C m).f k)).mpr Subtype.val_injective

/-- Chain-complex monomorphism instance for `connectiveChainComplexIncl`. -/
instance instMonoConnectiveChainComplexIncl (C : ChainComplex (ModuleCat.{u} R) ℤ) (m : ℤ) :
    Mono (connectiveChainComplexIncl C m) :=
  mono_of_mono_f (connectiveChainComplexIncl C m) (instMonoConnectiveChainComplexInclF C m)

/-- Induced morphism `τ_{≥ m} C ⟶ τ_{≥ m} D` on `m`-connective subcomplexes for `φ : C ⟶ D`. -/
def connectiveChainComplexMap {C D : ChainComplex (ModuleCat.{u} R) ℤ} (φ : C ⟶ D) (m : ℤ) :
    connectiveChainComplex C m ⟶ connectiveChainComplex D m where
  f k := ModuleCat.ofHom <| LinearMap.codRestrict (connectiveSubmodule D m k)
    ((φ.f k).hom.comp (connectiveSubmodule C m k).subtype) (map_mem_connectiveSubmodule φ m k)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    exact congr($(φ.comm i j).hom x.1)

/-- The degree-`k` component of `connectiveChainComplexMap φ m` is the restriction of `φ.f k`. -/
@[simp, grind =] theorem connectiveChainComplexMap_f {C D : ChainComplex (ModuleCat.{u} R) ℤ}
    (φ : C ⟶ D) (m k : ℤ) : (connectiveChainComplexMap φ m).f k = ModuleCat.ofHom
      (LinearMap.codRestrict (connectiveSubmodule D m k)
        ((φ.f k).hom.comp (connectiveSubmodule C m k).subtype)
        (map_mem_connectiveSubmodule φ m k)) := by rfl

/-- Naturality of `connectiveChainComplexIncl` with respect to chain morphisms. -/
@[simp, grind =] theorem connectiveChainComplexMap_comp_incl
    {C D : ChainComplex (ModuleCat.{u} R) ℤ} (φ : C ⟶ D) (m : ℤ) :
    connectiveChainComplexMap φ m ≫ connectiveChainComplexIncl D m =
      connectiveChainComplexIncl C m ≫ φ := by
  ext k x
  rfl

/-- `connectiveChainComplexMap` preserves identity chain morphisms. -/
@[simp, grind =] theorem connectiveChainComplexMap_id (C : ChainComplex (ModuleCat.{u} R) ℤ)
    (m : ℤ) : connectiveChainComplexMap (𝟙 C) m = 𝟙 (connectiveChainComplex C m) := by
  ext k x
  rfl

/-- `connectiveChainComplexMap` preserves composition of chain morphisms. -/
@[simp, grind =] theorem connectiveChainComplexMap_comp {C D E : ChainComplex (ModuleCat.{u} R) ℤ}
    (φ : C ⟶ D) (ψ : D ⟶ E) (m : ℤ) : connectiveChainComplexMap (φ ≫ ψ) m =
      connectiveChainComplexMap φ m ≫ connectiveChainComplexMap ψ m := by
  ext k x
  rfl

private theorem subsingleton_connectiveChainComplex_X_of_lt (C : ChainComplex (ModuleCat.{u} R) ℤ)
    {m k : ℤ} (h : k < m) : Subsingleton ↥((connectiveChainComplex C m).X k) :=
  ⟨fun a b ↦ Subtype.ext <| ((mem_connectiveSubmodule_of_lt C h a.1).mp a.2).trans
    ((mem_connectiveSubmodule_of_lt C h b.1).mp b.2).symm⟩

private theorem bijective_homologyMap_connectiveChainComplexIncl_of_le
    (C : ChainComplex (ModuleCat.{u} R) ℤ) {m k : ℤ} (hmk : m ≤ k) :
    Function.Bijective (HomologicalComplex.homologyMap (connectiveChainComplexIncl C m) k).hom := by
  -- Step 1: Identify `homologyMap` with the induced map on concrete cycle/boundary quotients.
  have hmem_of_ker : ∀ y : ↥(C.X k), (C.d k (k - 1)).hom y = 0 → y ∈ connectiveSubmodule C m k := by
    intro y hy
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · exact (mem_connectiveSubmodule_self C m y).mpr hy
    · exact mem_connectiveSubmodule_of_gt C hlt y
  have hmem_prev : ∀ z : ↥(C.X (k + 1)), z ∈ connectiveSubmodule C m (k + 1) := fun z ↦
    mem_connectiveSubmodule_of_gt C (by omega : m < k + 1) z
  set S₁ := (connectiveChainComplex C m).sc' (k + 1) k (k - 1)
  set S₂ := C.sc' (k + 1) k (k - 1)
  set φ_sc : S₁ ⟶ S₂ := (shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℤ) (k + 1) k
    (k - 1)).map (connectiveChainComplexIncl C m)
  have hnat : (ChainSpectrum.homologyIsoSc' C k).hom.hom.comp
        (HomologicalComplex.homologyMap (connectiveChainComplexIncl C m) k).hom =
      (ShortComplex.homologyMap φ_sc).hom.comp
        (ChainSpectrum.homologyIsoSc' (connectiveChainComplex C m) k).hom.hom :=
    LinearMap.ext fun z ↦ congr($(homologyMap_comp_homologyIsoSc'_hom
      (connectiveChainComplexIncl C m) k).hom z)
  suffices hbij_sc : Function.Bijective ((shortComplexHomologyConcreteEquiv S₂).toLinearMap.comp
      ((ShortComplex.homologyMap φ_sc).hom.comp
        (shortComplexHomologyConcreteEquiv S₁).symm.toLinearMap)) by
    have hbij_map : Function.Bijective (ShortComplex.homologyMap φ_sc).hom :=
      (Function.Bijective.of_comp_iff _ (shortComplexHomologyConcreteEquiv S₁).symm.bijective).mp
        (((shortComplexHomologyConcreteEquiv S₂).bijective.of_comp_iff' _).mp hbij_sc)
    have hbij_comp : Function.Bijective ((ChainSpectrum.homologyIsoSc' C k).hom.hom.comp
        (HomologicalComplex.homologyMap (connectiveChainComplexIncl C m) k).hom) := by
      rw [hnat]
      exact hbij_map.comp
        (ChainSpectrum.homologyIsoSc' (connectiveChainComplex C m) k).toLinearEquiv.bijective
    exact ((ChainSpectrum.homologyIsoSc' C k).toLinearEquiv.bijective.of_comp_iff' _).mp hbij_comp
  constructor
  · -- Step 2: Injectivity via lifting boundaries from degree `k + 1 > m`.
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    rw [LinearMap.mem_ker] at hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hq
    rw [homologyConcreteEquiv_homologyMap_symm_mk, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range] at hq
    obtain ⟨z, hz⟩ := hq
    have hz_val : (C.d (k + 1) k).hom z = x.1.1 := congrArg Subtype.val hz
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    exact ⟨⟨z, hmem_prev z⟩, Subtype.ext (Subtype.ext hz_val)⟩
  · -- Step 3: Surjectivity since every `k`-cycle of `C` lies in `connectiveSubmodule C m k`.
    intro q
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    let y₁ : ↥S₁.X₂ := (⟨y, hmem_of_ker y (LinearMap.mem_ker.mp hy)⟩ : connectiveSubmodule C m k)
    have hy_ker₁ : y₁ ∈ LinearMap.ker S₁.g.hom :=
      LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hy))
    refine ⟨Submodule.Quotient.mk ⟨y₁, hy_ker₁⟩, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [homologyConcreteEquiv_homologyMap_symm_mk]
    rfl

/-! ### Connective Cover Chain Spectra -/

/-- Degree-shifting bonding maps of `X` preserve levelwise `(p + n)`-connective submodules. -/
theorem bondingMap_mem_connectiveSubmodule (X : ChainSpectrum.{u} R) (p : ℤ) (n : ℕ) (k : ℤ)
    (x : connectiveSubmodule (X.level n) (p + n) k) :
    (X.bondingMap n k).hom x.1 ∈ connectiveSubmodule (X.level (n + 1)) (p + ↑(n + 1)) (k + 1) := by
  rcases lt_trichotomy k (p + n) with hlt | rfl | hgt
  · rw [mem_connectiveSubmodule_of_lt _ (by omega : k + 1 < p + ↑(n + 1)),
      (mem_connectiveSubmodule_of_lt _ hlt x.1).mp x.2, map_zero]
  · rw [show p + ↑(n + 1) = (p + (n : ℤ)) + 1 by omega, mem_connectiveSubmodule_self]
    have hx : ((X.level n).d (p + n) (p + n - 1)).hom x.1 = 0 :=
      (mem_connectiveSubmodule_self _ (p + n) x.1).mp x.2
    exact LinearMap.mem_ker.mp <|
      map_mem_ker_of_shortComplexHom (X.bondingSc'Hom n (p + n)) ⟨x.1, LinearMap.mem_ker.mpr hx⟩
  · exact mem_connectiveSubmodule_of_gt _ (by omega : p + ↑(n + 1) < k + 1) _

private theorem connectiveChainComplex_xIsoOfEq_val (C : ChainComplex (ModuleCat.{u} R) ℤ) (q : ℤ)
    {m k : ℤ} (hm : m = k) (y : ↥((connectiveChainComplex C q).X m)) :
    (((connectiveChainComplex C q).XIsoOfEq hm).hom.hom y).1 = ((C.XIsoOfEq hm).hom.hom y.1) := by
  subst hm
  rfl

/-- Connective cover sequential chain spectrum `τ_{≥ p} X` at integer cutoff `p : ℤ`. -/
@[expose] def connectiveCover (X : ChainSpectrum.{u} R) (p : ℤ) : ChainSpectrum.{u} R where
  level n := connectiveChainComplex (X.level n) (p + n)
  bondingMap n k := ModuleCat.ofHom <| LinearMap.codRestrict
    (connectiveSubmodule (X.level (n + 1)) (p + ↑(n + 1)) (k + 1))
    ((X.bondingMap n k).hom.comp (connectiveSubmodule (X.level n) (p + n) k).subtype)
    (bondingMap_mem_connectiveSubmodule X p n k)
  comm_d n k := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    have hcomm := congr($(X.comm_d n k).hom x.1)
    exact (connectiveChainComplex_xIsoOfEq_val (X.level (n + 1)) (p + ↑(n + 1)) (sub_add_cancel k 1)
      ⟨(X.bondingMap n (k - 1)).hom (((X.level n).d k (k - 1)).hom x.1),
        bondingMap_mem_connectiveSubmodule X p n (k - 1) ⟨((X.level n).d k (k - 1)).hom x.1,
          d_mem_connectiveSubmodule (X.level n) (p + n) k (k - 1) x⟩⟩).trans hcomm

/-- The level-`n` chain complex of `connectiveCover X p` is
`connectiveChainComplex (X.level n) (p + n)`. -/
@[simp, grind =] theorem connectiveCover_level (X : ChainSpectrum.{u} R) (p : ℤ) (n : ℕ) :
    (connectiveCover X p).level n = connectiveChainComplex (X.level n) (p + n) := rfl

/-- The bonding morphism of `connectiveCover X p` is the restriction of `X.bondingMap n k`. -/
@[simp, grind =] theorem connectiveCover_bondingMap (X : ChainSpectrum.{u} R) (p : ℤ) (n : ℕ)
    (k : ℤ) : (connectiveCover X p).bondingMap n k = ModuleCat.ofHom
      (LinearMap.codRestrict (connectiveSubmodule (X.level (n + 1)) (p + ↑(n + 1)) (k + 1))
        ((X.bondingMap n k).hom.comp (connectiveSubmodule (X.level n) (p + n) k).subtype)
        (bondingMap_mem_connectiveSubmodule X p n k)) := rfl

/-- The monomorphic levelwise inclusion `ι_{≥ p}^X : connectiveCover X p ⟶ X`. -/
def connectiveCoverIncl (X : ChainSpectrum.{u} R) (p : ℤ) : connectiveCover X p ⟶ X where
  app n := connectiveChainComplexIncl (X.level n) (p + n)
  comm_bonding _ _ := by
    apply ModuleCat.hom_ext
    ext x
    rfl

/-- Explicit component formula for `connectiveCoverIncl X p`. -/
theorem connectiveCoverIncl_def (X : ChainSpectrum.{u} R) (p : ℤ) : connectiveCoverIncl X p =
    { app := fun n ↦ connectiveChainComplexIncl (X.level n) (p + n),
      comm_bonding := fun _ _ ↦ by
        apply ModuleCat.hom_ext
        ext x
        rfl } := by rfl

/-- The level-`n` component of `connectiveCoverIncl X p` is
`connectiveChainComplexIncl (X.level n) (p + n)`. -/
@[simp, grind =] theorem connectiveCoverIncl_app (X : ChainSpectrum.{u} R) (p : ℤ) (n : ℕ) :
    (connectiveCoverIncl X p).app n = connectiveChainComplexIncl (X.level n) (p + n) := by rfl

/-- Degreewise monomorphism instance for `connectiveCoverIncl`. -/
instance instMonoConnectiveCoverInclF (X : ChainSpectrum.{u} R) (p : ℤ) (n : ℕ) (k : ℤ) :
    Mono (((connectiveCoverIncl X p).app n).f k) :=
  instMonoConnectiveChainComplexInclF (X.level n) (p + n) k

/-- Levelwise chain-complex monomorphism instance for `connectiveCoverIncl`. -/
instance instMonoConnectiveCoverInclApp (X : ChainSpectrum.{u} R) (p : ℤ) (n : ℕ) :
    Mono ((connectiveCoverIncl X p).app n) :=
  instMonoConnectiveChainComplexIncl (X.level n) (p + n)

/-- `connectiveCoverIncl X p : connectiveCover X p ⟶ X` is a monomorphism in `ChainSpectrum R`. -/
instance instMonoConnectiveCoverIncl (X : ChainSpectrum.{u} R) (p : ℤ) :
    Mono (connectiveCoverIncl X p) where
  right_cancellation g h hgh := by
    apply ChainSpectrum.hom_ext
    intro n
    exact (cancel_mono ((connectiveCoverIncl X p).app n)).mp (congrArg (fun φ ↦ φ.app n) hgh)

/-- Induced morphism `τ_{≥ p} f : connectiveCover X p ⟶ connectiveCover Y p` for `f : X ⟶ Y`. -/
def connectiveCoverMap {X Y : ChainSpectrum.{u} R} (f : X ⟶ Y) (p : ℤ) :
    connectiveCover X p ⟶ connectiveCover Y p where
  app n := connectiveChainComplexMap (f.app n) (p + n)
  comm_bonding n k := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    exact congr($(f.comm_bonding n k).hom x.1)

/-- Explicit levelwise formula for `connectiveCoverMap f p`. -/
theorem connectiveCoverMap_def {X Y : ChainSpectrum.{u} R} (f : X ⟶ Y) (p : ℤ) :
    connectiveCoverMap f p =
      { app := fun n ↦ connectiveChainComplexMap (f.app n) (p + n),
        comm_bonding := fun n k ↦ by
          apply ModuleCat.hom_ext
          refine LinearMap.ext fun x ↦ Subtype.ext ?_
          exact congr($(f.comm_bonding n k).hom x.1) } := by rfl

/-- The level-`n` component of `connectiveCoverMap f p` is
`connectiveChainComplexMap (f.app n) (p + n)`. -/
@[simp, grind =] theorem connectiveCoverMap_app {X Y : ChainSpectrum.{u} R} (f : X ⟶ Y) (p : ℤ)
    (n : ℕ) : (connectiveCoverMap f p).app n = connectiveChainComplexMap (f.app n) (p + n) := by rfl

/-- Naturality of `connectiveCoverIncl` with respect to morphisms of chain spectra. -/
@[simp, grind =] theorem connectiveCoverMap_comp_incl {X Y : ChainSpectrum.{u} R} (f : X ⟶ Y)
    (p : ℤ) : connectiveCoverMap f p ≫ connectiveCoverIncl Y p = connectiveCoverIncl X p ≫ f := by
  ext n : 1
  simp

/-- `connectiveCoverMap` preserves identity morphisms of chain spectra. -/
@[simp, grind =] theorem connectiveCoverMap_id (X : ChainSpectrum.{u} R) (p : ℤ) :
    connectiveCoverMap (𝟙 X) p = 𝟙 (connectiveCover X p) := by
  ext n : 1
  simp

/-- `connectiveCoverMap` preserves composition of morphisms of chain spectra. -/
@[simp, grind =] theorem connectiveCoverMap_comp {X Y Z : ChainSpectrum.{u} R} (f : X ⟶ Y)
    (g : Y ⟶ Z) (p : ℤ) :
    connectiveCoverMap (f ≫ g) p = connectiveCoverMap f p ≫ connectiveCoverMap g p := by
  ext n : 1
  simp

variable (R) in
/-- Functorial `p`-connective cover endofunctor `τ_{≥ p} : ChainSpectrum R ⥤ ChainSpectrum R`. -/
@[expose] def connectiveCoverFunctor (p : ℤ) : ChainSpectrum.{u} R ⥤ ChainSpectrum.{u} R where
  obj X := connectiveCover X p
  map f := connectiveCoverMap f p

variable (R) in
/-- On objects, `connectiveCoverFunctor R p` sends `X` to `connectiveCover X p`. -/
@[simp, grind =] theorem connectiveCoverFunctor_obj (p : ℤ) (X : ChainSpectrum.{u} R) :
    (connectiveCoverFunctor R p).obj X = connectiveCover X p := rfl

variable (R) in
/-- On morphisms, `connectiveCoverFunctor R p` sends `f` to `connectiveCoverMap f p`. -/
@[simp, grind =] theorem connectiveCoverFunctor_map (p : ℤ) {X Y : ChainSpectrum.{u} R}
    (f : X ⟶ Y) : (connectiveCoverFunctor R p).map f = connectiveCoverMap f p := rfl

variable (R) in
/-- Natural transformation `ι_{≥ p} : connectiveCoverFunctor R p ⟶ 𝟭 (ChainSpectrum R)`. -/
def connectiveCoverInclNatTrans (p : ℤ) :
    connectiveCoverFunctor R p ⟶ 𝟭 (ChainSpectrum.{u} R) where
  app X := connectiveCoverIncl X p
  naturality _ _ f := connectiveCoverMap_comp_incl f p

variable (R) in
/-- The component of `connectiveCoverInclNatTrans R p` at `X` is `connectiveCoverIncl X p`. -/
@[simp, grind =] theorem connectiveCoverInclNatTrans_app (p : ℤ) (X : ChainSpectrum.{u} R) :
    (connectiveCoverInclNatTrans R p).app X = connectiveCoverIncl X p := by rfl

/-! ### Stable Homology and `Ω`-Fibrancy -/

/-- For every `t ≥ p`, `stableHomologyMap (connectiveCoverIncl X p) t` is bijective. -/
theorem bijective_stableHomologyMap_connectiveCoverIncl_of_le (X : ChainSpectrum.{u} R) {p t : ℤ}
    (hpt : p ≤ t) : Function.Bijective (stableHomologyMap (connectiveCoverIncl X p) t) := by
  let e : ∀ n : ℕ, ↥(((connectiveCover X p).level n).homology (t + n)) ≃ₗ[R]
      ↥((X.level n).homology (t + n)) := fun n ↦
    LinearEquiv.ofBijective (HomologicalComplex.homologyMap ((connectiveCoverIncl X p).app n)
      (t + n)).hom (bijective_homologyMap_connectiveChainComplexIncl_of_le (X.level n)
        (by omega : p + n ≤ t + n))
  have he_sys := intertwine_stepLinearSystem (fun n ↦ (e n).toLinearMap)
    (stemHomologyStep_naturality (connectiveCoverIncl X p) t)
  let Φ : (connectiveCover X p).stableHomology t ≃ₗ[R] X.stableHomology t :=
    Module.DirectLimit.congr e he_sys
  have he : stableHomologyMap (connectiveCoverIncl X p) t = Φ.toLinearMap := by
    apply stableHomology_hom_ext
    intro n
    ext x
    simp only [LinearMap.comp_apply, stableHomologyMap_of]
    exact (Module.DirectLimit.congr_apply_of e he_sys x).symm
  rw [he]
  exact Φ.bijective

/-- Canonical `R`-linear isomorphism `π_t(τ_{≥ p} X) ≃ₗ[R] π_t(X)` induced by
`connectiveCoverIncl X p` for `t ≥ p`. -/
noncomputable def connectiveCoverStableHomologyEquiv (X : ChainSpectrum.{u} R) {p t : ℤ}
    (hpt : p ≤ t) : (connectiveCover X p).stableHomology t ≃ₗ[R] X.stableHomology t :=
  LinearEquiv.ofBijective (stableHomologyMap (connectiveCoverIncl X p) t)
    (bijective_stableHomologyMap_connectiveCoverIncl_of_le X hpt)

/-- Explicit definition of `connectiveCoverStableHomologyEquiv` via `stableHomologyMap`. -/
theorem connectiveCoverStableHomologyEquiv_def (X : ChainSpectrum.{u} R) {p t : ℤ} (hpt : p ≤ t) :
    connectiveCoverStableHomologyEquiv X hpt =
      LinearEquiv.ofBijective (stableHomologyMap (connectiveCoverIncl X p) t)
        (bijective_stableHomologyMap_connectiveCoverIncl_of_le X hpt) := by rfl

/-- Pointwise evaluation of `connectiveCoverStableHomologyEquiv X hpt`. -/
@[simp, grind =] theorem connectiveCoverStableHomologyEquiv_apply (X : ChainSpectrum.{u} R)
    {p t : ℤ} (hpt : p ≤ t) (z : (connectiveCover X p).stableHomology t) :
    connectiveCoverStableHomologyEquiv X hpt z =
      stableHomologyMap (connectiveCoverIncl X p) t z := by
  rfl

/-- For every stem `t < p`, `(connectiveCover X p).stableHomology t` is `Subsingleton` (`= 0`). -/
theorem subsingleton_connectiveCover_stableHomology_of_lt (X : ChainSpectrum.{u} R) {p t : ℤ}
    (htp : t < p) : Subsingleton ((connectiveCover X p).stableHomology t) := by
  have hzero : ∀ z : (connectiveCover X p).stableHomology t, z = 0 := by
    intro z
    obtain ⟨n, x, rfl⟩ := (connectiveCover X p).exists_stableHomologyOf t z
    have : Subsingleton ↥(((connectiveCover X p).level n).X (t + n)) :=
      subsingleton_connectiveChainComplex_X_of_lt (X.level n) (by omega : t + n < p + n)
    have hsubH : Subsingleton ↥(((connectiveCover X p).level n).homology (t + n)) :=
      subsingleton_homology_of_subsingleton_X ((connectiveCover X p).level n) (t + n)
    exact (congrArg ((connectiveCover X p).stableHomologyOf t n) (hsubH.elim x 0)).trans
      (map_zero _)
  exact ⟨fun a b ↦ (hzero a).trans (hzero b).symm⟩

/-- Connective covers preserve `Ω`-fibrancy: `connectiveCover X p` is `Ω`-fibrant when `X` is. -/
instance instIsOmegaFibrantConnectiveCover (X : ChainSpectrum.{u} R) [X.IsOmegaFibrant] (p : ℤ) :
    (connectiveCover X p).IsOmegaFibrant where
  bijective_homologyBondingMap n k := by
    rcases lt_or_ge k (p + n) with hlt | hge
    · have : Subsingleton ↥(((connectiveCover X p).level n).X k) :=
        subsingleton_connectiveChainComplex_X_of_lt (X.level n) hlt
      have hsub_n : Subsingleton ↥(((connectiveCover X p).level n).homology k) :=
        subsingleton_homology_of_subsingleton_X ((connectiveCover X p).level n) k
      have : Subsingleton ↥(((connectiveCover X p).level (n + 1)).X (k + 1)) :=
        subsingleton_connectiveChainComplex_X_of_lt (X.level (n + 1))
          (by omega : k + 1 < p + ↑(n + 1))
      have hsub_s : Subsingleton ↥(((connectiveCover X p).level (n + 1)).homology (k + 1)) :=
        subsingleton_homology_of_subsingleton_X ((connectiveCover X p).level (n + 1)) (k + 1)
      exact ⟨fun a b _ ↦ hsub_n.elim a b, fun b ↦ ⟨0, hsub_s.elim _ b⟩⟩
    · have hbij_n := bijective_homologyMap_connectiveChainComplexIncl_of_le (X.level n) hge
      have hbij_succ := bijective_homologyMap_connectiveChainComplexIncl_of_le (X.level (n + 1))
        (by omega : p + ↑(n + 1) ≤ k + 1)
      have hcomp_bij : Function.Bijective
          (((HomologicalComplex.homologyMap ((connectiveCoverIncl X p).app (n + 1))
            (k + 1)).hom).comp ((connectiveCover X p).homologyBondingMap n k)) := by
        rw [homologyBondingMap_naturality]
        exact (IsOmegaFibrant.bijective_homologyBondingMap n k).comp hbij_n
      exact (Function.Bijective.of_comp_iff' hbij_succ _).mp hcomp_bij

variable (R) in
/-- Canonical `R`-linear isomorphism `π_0(τ_{≥ 0} H(R)) ≃ₗ[R] R`. -/
noncomputable def connectiveCoverZeroConstStableHomologyZeroEquiv :
    (connectiveCover (constChainSpectrum R) 0).stableHomology 0 ≃ₗ[R] R :=
  (connectiveCoverStableHomologyEquiv (constChainSpectrum R) (le_rfl : (0 : ℤ) ≤ 0)) ≪≫ₗ
    constChainSpectrumStableHomologyEquiv R 0

variable (R) in
/-- Explicit definition of `connectiveCoverZeroConstStableHomologyZeroEquiv`. -/
theorem connectiveCoverZeroConstStableHomologyZeroEquiv_def :
    connectiveCoverZeroConstStableHomologyZeroEquiv R =
      (connectiveCoverStableHomologyEquiv (constChainSpectrum R) (le_rfl : (0 : ℤ) ≤ 0)) ≪≫ₗ
        constChainSpectrumStableHomologyEquiv R 0 := by rfl

variable (R) in
/-- Pointwise evaluation of `connectiveCoverZeroConstStableHomologyZeroEquiv R`. -/
@[simp, grind =] theorem connectiveCoverZeroConstStableHomologyZeroEquiv_apply
    (z : (connectiveCover (constChainSpectrum R) 0).stableHomology 0) :
    connectiveCoverZeroConstStableHomologyZeroEquiv R z =
      constChainSpectrumStableHomologyEquiv R 0
        (stableHomologyMap (connectiveCoverIncl (constChainSpectrum R) 0) 0 z) := by rfl

variable (R) in
/-- Over `[Nontrivial R]`, `π_0(τ_{≥ 0} H(R))` is nontrivial while `π_{-1}(τ_{≥ 0} H(R))`
vanishes and `π_{-1}(H(R))` is nontrivial. -/
theorem nontrivial_connectiveCoverZeroConst_zero_and_subsingleton_neg_one [Nontrivial R] :
    Nontrivial ((connectiveCover (constChainSpectrum R) 0).stableHomology 0) ∧
      Subsingleton ((connectiveCover (constChainSpectrum R) 0).stableHomology (-1)) ∧
      Nontrivial ((constChainSpectrum R).stableHomology (-1)) :=
  ⟨(connectiveCoverZeroConstStableHomologyZeroEquiv R).toEquiv.nontrivial,
    subsingleton_connectiveCover_stableHomology_of_lt (constChainSpectrum R)
      (by omega : (-1 : ℤ) < 0), inferInstance⟩

end ConnectiveCover

end PaperLib.AlgebraicTopology.ChainSpectrum
