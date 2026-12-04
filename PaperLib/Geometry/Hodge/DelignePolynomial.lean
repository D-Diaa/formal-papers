/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.NodalCurve
public import PaperLib.Geometry.Hodge.MixedNumber
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Geometry.Hodge.Mixed.Abelian

import TauCeti.LinearAlgebra.Submodule.Prod

/-!
# Short-Exact Additivity and Monoidal Multiplicativity of Hodge–Deligne Polynomials

Building on `PaperLib.Geometry.Hodge.MixedNumber`, this module establishes the categorical,
additive, and monoidal properties of mixed Hodge numbers and Hodge–Deligne $E$-polynomials:

1. **Strictness and exactness on Deligne bigrading pieces**: any morphism `f` of mixed Hodge
   structures restricts to `f.deligneSplittingMap p q` with strict kernel and image formulas; any
   short exact sequence in `MixedHodgeStructureCat` induces a short exact sequence of complex
   vector spaces on every Deligne piece $I^{p, q}$.
2. **Short-exact additivity and non-split mixed Tate witness**: for any short exact sequence
   $0 \to H_1 \to H_2 \to H_3 \to 0$ in `MixedHodgeStructureCat` with finite-dimensional rational
   carrier, `hodgeNumber`, `hodgePolynomial`, `ePolynomial`, `weightPolynomial`,
   `chiYPolynomial`, and `eulerChar` are additive, as are finite-dimensional direct sums
   `X.prod Y`. On the degenerating nodal elliptic curve `nodalCurveMHS τ`, the extension
   $0 \to \mathbb{Z}(0) \to H_\tau \to \mathbb{Z}(-1) \to 0$ is short exact in
   `MixedHodgeStructureCat` and satisfies $E(H_\tau; u, v) = 1 + u v$, including at $\tau = i$
   where $H_i$ is not $\mathbb{R}$-split.
3. **Tate-twist scaling and pure tensor Künneth multiplicativity**: `mhs.tateTwist m` shifts mixed
   Hodge numbers by $(m, m)$ and scales `hodgePolynomial` and `ePolynomial` by $u^{-m} v^{-m}$,
   while pure tensor products satisfy the Künneth formula and multiplicative polynomial laws.

## Main declarations

- `TauCeti.Hodge.MixedHodgeStructure.Hom.deligneSplittingMap`,
  `TauCeti.Hodge.MixedHodgeStructure.Hom.ker_deligneSplittingMap`,
  `TauCeti.Hodge.MixedHodgeStructure.Hom.range_deligneSplittingMap`,
  `TauCeti.Hodge.MixedHodgeStructure.Hom.deligneSplittingEquiv`: functoriality, strictness, and
  isomorphism invariance on Deligne bigrading pieces.
- `TauCeti.Hodge.MixedHodgeStructureCat.shortExact_map_rational`,
  `TauCeti.Hodge.MixedHodgeStructureCat.exact_deligneSplittingMap`,
  `TauCeti.Hodge.MixedHodgeStructureCat.hodgeNumber_eq_add_of_shortExact`,
  `TauCeti.Hodge.MixedHodgeStructureCat.ePolynomial_eq_add_of_shortExact`,
  `TauCeti.Hodge.MixedHodgeStructure.prod_ePolynomial`: short-exact and direct-sum additivity.
- `TauCeti.Hodge.nodalCurveShortComplex`,
  `TauCeti.Hodge.shortExact_nodalCurveShortComplex`,
  `TauCeti.Hodge.nodalCurveMHS_ePolynomial`,
  `TauCeti.Hodge.nodalCurveMHS_I_ePolynomial_and_non_split`: non-split mixed Tate extension witness.
- `TauCeti.Hodge.MixedHodgeStructure.tateTwist_ePolynomial`,
  `TauCeti.Hodge.HodgeStructureOn.tensorProduct_hodgeNumber`,
  `TauCeti.Hodge.MixedHodgeStructure.ofPure_tensorProduct_hodgePolynomial`,
  `TauCeti.Hodge.MixedHodgeStructure.ofPure_tensorProduct_ePolynomial`: Tate-twist monomial scaling
  and pure Künneth multiplicativity.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct DirectSum

namespace TauCeti.Hodge

universe u v w u' v' w'

/-! ### 1. Functoriality, strictness, and isomorphism invariance on Deligne pieces -/

namespace MixedHodgeStructure.Hom

section Functoriality

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable {V'ℤ : Type u'} {V'ℚ : Type v'} {V'ℂ : Type w'}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ] [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ} {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {h'ℚ : IsBaseChange ℚ ι'ℚ} {h'ℂ : IsBaseChange ℂ ι'ℂ}
variable {source : MixedHodgeStructure hℚ hℂ} {target : MixedHodgeStructure h'ℚ h'ℂ}

/-- The $\mathbb{C}$-linear map $f^{p, q} : I^{p, q}(H_1) \to I^{p, q}(H_2)$ induced on Deligne
bigrading pieces by a morphism `f : Hom source target` of mixed Hodge structures. -/
noncomputable def deligneSplittingMap (f : Hom source target) (p q : ℤ) :
    source.deligneSplitting p q →ₗ[ℂ] target.deligneSplitting p q :=
  f.toLinearMap.restrict fun _ hx ↦ f.map_mem_deligneSplitting p q hx

theorem deligneSplittingMap_def (f : Hom source target) (p q : ℤ) :
    f.deligneSplittingMap p q =
      f.toLinearMap.restrict fun _ hx ↦ f.map_mem_deligneSplitting p q hx := by
  rfl

@[simp, grind =]
theorem coe_deligneSplittingMap (f : Hom source target) (p q : ℤ)
    (x : source.deligneSplitting p q) :
    (f.deligneSplittingMap p q x : V'ℂ) = f.toLinearMap x.1 := by
  rw [deligneSplittingMap_def, LinearMap.restrict_apply]

@[simp]
theorem deligneSplittingMap_id (mhs : MixedHodgeStructure hℚ hℂ) (p q : ℤ) :
    (Hom.id mhs).deligneSplittingMap p q = LinearMap.id := by
  ext x
  exact Hom.id_apply x.1

@[simp]
theorem deligneSplittingMap_comp {V''ℤ V''ℚ V''ℂ : Type*}
    [AddCommGroup V''ℤ] [AddCommGroup V''ℚ] [Module ℚ V''ℚ] [AddCommGroup V''ℂ] [Module ℂ V''ℂ]
    {ι''ℚ : V''ℤ →ₗ[ℤ] V''ℚ} {ι''ℂ : V''ℤ →ₗ[ℤ] V''ℂ}
    {h''ℚ : IsBaseChange ℚ ι''ℚ} {h''ℂ : IsBaseChange ℂ ι''ℂ}
    {third : MixedHodgeStructure h''ℚ h''ℂ}
    (g : Hom target third) (f : Hom source target) (p q : ℤ) :
    (g.comp f).deligneSplittingMap p q =
      g.deligneSplittingMap p q ∘ₗ f.deligneSplittingMap p q := by
  ext x
  exact Hom.comp_apply g f x.1

/-- **Kernel formula on Deligne pieces**: $\ker(f^{p, q}) = \ker(f_{\mathbb{C}}) \cap
I^{p, q}(H_1)$. -/
theorem ker_deligneSplittingMap (f : Hom source target) (p q : ℤ) :
    LinearMap.ker (f.deligneSplittingMap p q) =
      (LinearMap.ker f.toLinearMap).comap (source.deligneSplitting p q).subtype := by
  rw [deligneSplittingMap_def, LinearMap.ker_restrict]

/-- **Strictness for individual Deligne pieces**: $\mathrm{im}(f_{\mathbb{C}}) \cap I^{p, q}(H_2)
= f_{\mathbb{C}}(I^{p, q}(H_1))$. -/
theorem range_inf_deligneSplitting_eq_map (f : Hom source target) (p q : ℤ) :
    LinearMap.range f.toLinearMap ⊓ target.deligneSplitting p q =
      (source.deligneSplitting p q).map f.toLinearMap := by
  have hstrict := f.range_inf_iSup_deligneSplittingFamily_eq_map_iSup fun rs ↦ rs = (p, q)
  simpa only [iSup_iSup_eq_left, deligneSplittingFamily_apply] using hstrict

/-- **Strict image formula on Deligne pieces**: $\mathrm{im}(f^{p, q}) = \mathrm{im}(f_{\mathbb{C}})
\cap I^{p, q}(H_2)$ inside $I^{p, q}(H_2)$. -/
theorem range_deligneSplittingMap (f : Hom source target) (p q : ℤ) :
    LinearMap.range (f.deligneSplittingMap p q) =
      (LinearMap.range f.toLinearMap ⊓ target.deligneSplitting p q).comap
        (target.deligneSplitting p q).subtype := by
  ext ⟨y, hy⟩
  rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
    ← Submodule.mem_inf, f.range_inf_deligneSplitting_eq_map p q]
  simp only [LinearMap.mem_range, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.1, x.2, by simpa only [Subtype.ext_iff, coe_deligneSplittingMap] using hx⟩
  · rintro ⟨x, hx, hfx⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩

/-- A morphism of mixed Hodge structures with bijective underlying rational linear map induces a
$\mathbb{C}$-linear equivalence on every Deligne bigrading piece $I^{p, q}$. -/
noncomputable def deligneSplittingEquiv (f : Hom source target)
    (hf : Function.Bijective f.toRatLinearMap) (p q : ℤ) :
    source.deligneSplitting p q ≃ₗ[ℂ] target.deligneSplitting p q :=
  LinearEquiv.ofLinearMap (f.deligneSplittingMap p q)
    ((f.invOfBijective hf).deligneSplittingMap p q)
    (by rw [← deligneSplittingMap_comp, f.comp_invOfBijective hf, deligneSplittingMap_id])
    (by rw [← deligneSplittingMap_comp, f.invOfBijective_comp hf, deligneSplittingMap_id])

@[simp, grind =]
theorem coe_deligneSplittingEquiv_apply (f : Hom source target)
    (hf : Function.Bijective f.toRatLinearMap) (p q : ℤ) (x : source.deligneSplitting p q) :
    (f.deligneSplittingEquiv hf p q x : V'ℂ) = f.toLinearMap x.1 := by
  rw [deligneSplittingEquiv]
  exact f.coe_deligneSplittingMap p q x

@[simp, grind =]
theorem coe_deligneSplittingEquiv_symm_apply (f : Hom source target)
    (hf : Function.Bijective f.toRatLinearMap) (p q : ℤ) (y : target.deligneSplitting p q) :
    ((f.deligneSplittingEquiv hf p q).symm y : Vℂ) = (f.invOfBijective hf).toLinearMap y.1 := by
  rw [deligneSplittingEquiv]
  exact (f.invOfBijective hf).coe_deligneSplittingMap p q y

/-- Isomorphic mixed Hodge structures have identical mixed Hodge numbers in every bidegree. -/
theorem hodgeNumber_eq_of_bijective (f : Hom source target)
    (hf : Function.Bijective f.toRatLinearMap) (p q : ℤ) :
    source.hodgeNumber p q = target.hodgeNumber p q := by
  rw [← source.finrank_deligneSplitting p q, ← target.finrank_deligneSplitting p q]
  exact (f.deligneSplittingEquiv hf p q).finrank_eq

/-- Isomorphic mixed Hodge structures have identical active bidegree support. -/
theorem hodgeSupport_eq_of_bijective (f : Hom source target)
    (hf : Function.Bijective f.toRatLinearMap) :
    source.hodgeSupport = target.hodgeSupport := by
  ext ⟨p, q⟩
  simp [f.hodgeNumber_eq_of_bijective hf p q]

/-- Isomorphic mixed Hodge structures have equal mixed Hodge polynomials. -/
theorem hodgePolynomial_eq_of_bijective (f : Hom source target)
    (hf : Function.Bijective f.toRatLinearMap) :
    source.hodgePolynomial = target.hodgePolynomial := by
  ext ⟨p, q⟩
  simp [f.hodgeNumber_eq_of_bijective hf p q]

/-- Isomorphic mixed Hodge structures have equal Hodge–Deligne $E$-polynomials. -/
theorem ePolynomial_eq_of_bijective (f : Hom source target)
    (hf : Function.Bijective f.toRatLinearMap) :
    source.ePolynomial = target.ePolynomial := by
  ext ⟨p, q⟩
  simp [f.hodgeNumber_eq_of_bijective hf p q]

/-- Isomorphic mixed Hodge structures have equal weight Laurent polynomials. -/
theorem weightPolynomial_eq_of_bijective (f : Hom source target)
    (hf : Function.Bijective f.toRatLinearMap) :
    source.weightPolynomial = target.weightPolynomial := by
  rw [weightPolynomial_def, weightPolynomial_def, f.ePolynomial_eq_of_bijective hf]

/-- Isomorphic mixed Hodge structures have equal Hodge $\chi_y$-polynomials. -/
theorem chiYPolynomial_eq_of_bijective (f : Hom source target)
    (hf : Function.Bijective f.toRatLinearMap) :
    source.chiYPolynomial = target.chiYPolynomial := by
  rw [chiYPolynomial_def, chiYPolynomial_def, f.ePolynomial_eq_of_bijective hf]

/-- Isomorphic mixed Hodge structures have equal signed Euler evaluations. -/
theorem eulerChar_eq_of_bijective (f : Hom source target)
    (hf : Function.Bijective f.toRatLinearMap) :
    source.eulerChar = target.eulerChar := by
  rw [eulerChar_def, eulerChar_def, f.ePolynomial_eq_of_bijective hf]

end Functoriality

end MixedHodgeStructure.Hom

/-! ### 2. Short-exact additivity in `MixedHodgeStructureCat` and direct-sum / non-split APIs -/

namespace MixedHodgeStructureCat

section ShortExact

/-- The rational realization functor `MixedHodgeStructureCat.rational` preserves homology (both
kernels and cokernels). -/
noncomputable instance instPreservesHomologyRational :
    (rational : MixedHodgeStructureCat.{u} ⥤ ModuleCat.{u} ℚ).PreservesHomology where

/-- An isomorphism `X ≅ Y` in `MixedHodgeStructureCat` preserves Hodge–Deligne $E$-polynomials. -/
theorem ePolynomial_eq_of_iso {X Y : MixedHodgeStructureCat.{u}} (e : X ≅ Y) :
    X.hs.ePolynomial = Y.hs.ePolynomial :=
  e.hom.ePolynomial_eq_of_bijective ((isIso_iff_bijective e.hom).mp inferInstance)

/-- An isomorphism `X ≅ Y` in `MixedHodgeStructureCat` preserves mixed Hodge polynomials. -/
theorem hodgePolynomial_eq_of_iso {X Y : MixedHodgeStructureCat.{u}} (e : X ≅ Y) :
    X.hs.hodgePolynomial = Y.hs.hodgePolynomial :=
  e.hom.hodgePolynomial_eq_of_bijective ((isIso_iff_bijective e.hom).mp inferInstance)

variable {S : ShortComplex MixedHodgeStructureCat.{u}}

/-- Rational realization carries short exact sequences in `MixedHodgeStructureCat` to short exact
sequences in `ModuleCat ℚ`. -/
theorem shortExact_map_rational (hS : S.ShortExact) :
    (S.map rational).ShortExact := by
  have := rational.preservesFiniteLimits_of_preservesHomology
  have := rational.preservesFiniteColimits_of_preservesHomology
  exact hS.map_of_exact rational

/-- In a short exact sequence of mixed Hodge structures, `S.f.toRatLinearMap` is injective. -/
theorem injective_toRatLinearMap_of_shortExact (hS : S.ShortExact) :
    Function.Injective S.f.toRatLinearMap :=
  (shortExact_map_rational hS).moduleCat_injective_f

/-- In a short exact sequence of mixed Hodge structures, `S.g.toRatLinearMap` is surjective. -/
theorem surjective_toRatLinearMap_of_shortExact (hS : S.ShortExact) :
    Function.Surjective S.g.toRatLinearMap :=
  (shortExact_map_rational hS).moduleCat_surjective_g

/-- In a short exact sequence of mixed Hodge structures, `S.f.toRatLinearMap` and
`S.g.toRatLinearMap` form an exact pair of `ℚ`-linear maps. -/
theorem exact_toRatLinearMap_of_shortExact (hS : S.ShortExact) :
    Function.Exact S.f.toRatLinearMap S.g.toRatLinearMap :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map rational)).mp
    (shortExact_map_rational hS).exact

private theorem ker_toLinearMap_eq_bot_of_shortExact (hS : S.ShortExact) :
    LinearMap.ker S.f.toLinearMap = ⊥ := by
  rw [S.f.ker_toLinearMap, LinearMap.ker_eq_bot.mpr (injective_toRatLinearMap_of_shortExact hS),
    rationalToComplexSubmodule_bot]

private theorem range_toLinearMap_eq_top_of_shortExact (hS : S.ShortExact) :
    LinearMap.range S.g.toLinearMap = ⊤ := by
  rw [S.g.range_toLinearMap, LinearMap.range_eq_top.mpr
      (surjective_toRatLinearMap_of_shortExact hS),
    rationalToComplexSubmodule_top]

private theorem ker_eq_range_toLinearMap_of_shortExact (hS : S.ShortExact) :
    LinearMap.ker S.g.toLinearMap = LinearMap.range S.f.toLinearMap := by
  rw [S.g.ker_toLinearMap, S.f.range_toLinearMap,
    LinearMap.exact_iff.mp (exact_toRatLinearMap_of_shortExact hS)]

/-- **Exactness on Deligne pieces (left injectivity)**: for any short exact sequence `S` in
`MixedHodgeStructureCat` and `(p, q) : ℤ × ℤ`, `S.f.deligneSplittingMap p q` is injective. -/
theorem injective_deligneSplittingMap (hS : S.ShortExact) (p q : ℤ) :
    Function.Injective (S.f.deligneSplittingMap p q) := by
  rw [← LinearMap.ker_eq_bot, S.f.ker_deligneSplittingMap p q,
    ker_toLinearMap_eq_bot_of_shortExact hS, Submodule.comap_bot, Submodule.ker_subtype]

/-- **Exactness on Deligne pieces (right surjectivity)**: for any short exact sequence `S` in
`MixedHodgeStructureCat` and `(p, q) : ℤ × ℤ`, `S.g.deligneSplittingMap p q` is surjective. -/
theorem surjective_deligneSplittingMap (hS : S.ShortExact) (p q : ℤ) :
    Function.Surjective (S.g.deligneSplittingMap p q) := by
  rw [← LinearMap.range_eq_top, S.g.range_deligneSplittingMap p q,
    range_toLinearMap_eq_top_of_shortExact hS, top_inf_eq, Submodule.comap_subtype_self]

/-- **Exactness on Deligne pieces (middle exactness)**: for any short exact sequence `S` in
`MixedHodgeStructureCat` and `(p, q) : ℤ × ℤ`, `S.f.deligneSplittingMap p q` and
`S.g.deligneSplittingMap p q` form an exact pair of $\mathbb{C}$-linear maps. -/
theorem exact_deligneSplittingMap (hS : S.ShortExact) (p q : ℤ) :
    Function.Exact (S.f.deligneSplittingMap p q) (S.g.deligneSplittingMap p q) := by
  rw [LinearMap.exact_iff, S.g.ker_deligneSplittingMap p q, S.f.range_deligneSplittingMap p q,
    ker_eq_range_toLinearMap_of_shortExact hS]
  ext x
  simp

/-- For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in `MixedHodgeStructureCat`, `X₂` has
finite-dimensional rational carrier if and only if both `X₁` and `X₃` do. -/
theorem finiteDimensional_X₂_iff (hS : S.ShortExact) :
    FiniteDimensional ℚ S.X₂.ratCarrier ↔
      FiniteDimensional ℚ S.X₁.ratCarrier ∧ FiniteDimensional ℚ S.X₃.ratCarrier := by
  have hinj := injective_toRatLinearMap_of_shortExact hS
  have hsurj := surjective_toRatLinearMap_of_shortExact hS
  have hexact := LinearMap.exact_iff.mp (exact_toRatLinearMap_of_shortExact hS)
  refine ⟨fun _ ↦ ⟨FiniteDimensional.of_injective S.f.toRatLinearMap hinj,
    FiniteDimensional.of_surjective S.g.toRatLinearMap hsurj⟩, fun ⟨h1, h3⟩ ↦ ?_⟩
  have hrange : Module.Finite ℚ (LinearMap.range S.f.toRatLinearMap) := inferInstance
  have hker : Module.Finite ℚ (LinearMap.ker S.g.toRatLinearMap) := hexact.symm ▸ hrange
  have hquot : Module.Finite ℚ (S.X₂.ratCarrier ⧸ LinearMap.ker S.g.toRatLinearMap) :=
    Module.Finite.equiv (S.g.toRatLinearMap.quotKerEquivOfSurjective hsurj).symm
  obtain ⟨s₁, hs₁⟩ := hker.fg_top
  obtain ⟨s₃, hs₃⟩ := hquot.fg_top
  classical
  choose liftFn hliftFn using Submodule.mkQ_surjective (LinearMap.ker S.g.toRatLinearMap)
  refine ⟨⟨s₁.image (LinearMap.ker S.g.toRatLinearMap).subtype ∪ s₃.image liftFn,
    eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  have hq : (LinearMap.ker S.g.toRatLinearMap).mkQ x ∈
      Submodule.span ℚ (s₃ : Set (S.X₂.ratCarrier ⧸ LinearMap.ker S.g.toRatLinearMap)) := by
    rw [hs₃]; exact Submodule.mem_top
  have hspan₃ : ∀ u ∈ Submodule.span ℚ
      (s₃ : Set (S.X₂.ratCarrier ⧸ LinearMap.ker S.g.toRatLinearMap)),
      ∃ y ∈ Submodule.span ℚ ((s₃.image liftFn : Finset S.X₂.ratCarrier) : Set S.X₂.ratCarrier),
        (LinearMap.ker S.g.toRatLinearMap).mkQ y = u := by
    intro u hu
    refine Submodule.span_induction (fun z hz ↦ ?_) ⟨0, Submodule.zero_mem _, map_zero _⟩
      (fun a b _ _ ⟨ya, hya, hqa⟩ ⟨yb, hyb, hqb⟩ ↦
        ⟨ya + yb, Submodule.add_mem _ hya hyb, by rw [map_add, hqa, hqb]⟩)
      (fun r a _ ⟨ya, hya, hqa⟩ ↦
        ⟨r • ya, Submodule.smul_mem _ r hya, by rw [map_smul, hqa]⟩) hu
    exact ⟨liftFn z, Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz)),
      hliftFn z⟩
  obtain ⟨y, hy, hqy⟩ := hspan₃ _ hq
  have hdiff : x - y ∈ LinearMap.ker S.g.toRatLinearMap := by
    rw [← Submodule.ker_mkQ (LinearMap.ker S.g.toRatLinearMap), LinearMap.mem_ker, map_sub, hqy,
      sub_self]
  have hk_mem : (⟨x - y, hdiff⟩ : LinearMap.ker S.g.toRatLinearMap) ∈
      Submodule.span ℚ (s₁ : Set (LinearMap.ker S.g.toRatLinearMap)) := by
    rw [hs₁]; exact Submodule.mem_top
  have hmap_ker : x - y ∈ Submodule.span ℚ
      ((s₁.image (LinearMap.ker S.g.toRatLinearMap).subtype : Finset S.X₂.ratCarrier) :
        Set S.X₂.ratCarrier) := by
    rw [Finset.coe_image, ← Submodule.map_span]
    exact ⟨⟨x - y, hdiff⟩, hk_mem, rfl⟩
  rw [Finset.coe_union, Submodule.span_union, show x = (x - y) + y by abel]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hmap_ker) (Submodule.mem_sup_right hy)

/-- **Short-exact additivity of mixed Hodge numbers**: in a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of mixed Hodge structures with `[FiniteDimensional ℚ S.X₂.ratCarrier]`,
$h^{p, q}(X_2) = h^{p, q}(X_1) + h^{p, q}(X_3)$ for every $(p, q) \in \mathbb{Z}^2$. -/
theorem hodgeNumber_eq_add_of_shortExact [FiniteDimensional ℚ S.X₂.ratCarrier]
    (hS : S.ShortExact) (p q : ℤ) :
    S.X₂.hs.hodgeNumber p q = S.X₁.hs.hodgeNumber p q + S.X₃.hs.hodgeNumber p q := by
  obtain ⟨hfd1, hfd3⟩ := (finiteDimensional_X₂_iff hS).mp inferInstance
  have : FiniteDimensional ℂ S.X₁.complexCarrier := Module.Finite.equiv
    (rationalToComplexLinearEquiv S.X₁.isBaseChangeRat S.X₁.isBaseChangeComplex)
  have : FiniteDimensional ℂ S.X₂.complexCarrier := Module.Finite.equiv
    (rationalToComplexLinearEquiv S.X₂.isBaseChangeRat S.X₂.isBaseChangeComplex)
  have : FiniteDimensional ℂ S.X₃.complexCarrier := Module.Finite.equiv
    (rationalToComplexLinearEquiv S.X₃.isBaseChangeRat S.X₃.isBaseChangeComplex)
  rw [← S.X₁.hs.finrank_deligneSplitting p q, ← S.X₂.hs.finrank_deligneSplitting p q,
    ← S.X₃.hs.finrank_deligneSplitting p q]
  have hker_eq := LinearMap.exact_iff.mp (exact_deligneSplittingMap hS p q)
  have hsurj := surjective_deligneSplittingMap hS p q
  have hinj := injective_deligneSplittingMap hS p q
  have hrn := (S.g.deligneSplittingMap p q).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker_eq,
    LinearMap.finrank_range_of_inj hinj, add_comm] at hrn
  exact hrn.symm

/-- **Short-exact additivity of mixed Hodge polynomials**. -/
theorem hodgePolynomial_eq_add_of_shortExact [FiniteDimensional ℚ S.X₂.ratCarrier]
    (hS : S.ShortExact) :
    S.X₂.hs.hodgePolynomial = S.X₁.hs.hodgePolynomial + S.X₃.hs.hodgePolynomial := by
  ext ⟨p, q⟩
  simp [hodgeNumber_eq_add_of_shortExact hS p q]

/-- **Short-exact additivity of Hodge–Deligne $E$-polynomials**. -/
theorem ePolynomial_eq_add_of_shortExact [FiniteDimensional ℚ S.X₂.ratCarrier]
    (hS : S.ShortExact) :
    S.X₂.hs.ePolynomial = S.X₁.hs.ePolynomial + S.X₃.hs.ePolynomial := by
  ext ⟨p, q⟩
  simp [hodgeNumber_eq_add_of_shortExact hS p q, mul_add]

/-- **Short-exact additivity of weight Laurent polynomials**. -/
theorem weightPolynomial_eq_add_of_shortExact [FiniteDimensional ℚ S.X₂.ratCarrier]
    (hS : S.ShortExact) :
    S.X₂.hs.weightPolynomial = S.X₁.hs.weightPolynomial + S.X₃.hs.weightPolynomial := by
  rw [MixedHodgeStructure.weightPolynomial_def, MixedHodgeStructure.weightPolynomial_def,
    MixedHodgeStructure.weightPolynomial_def, ePolynomial_eq_add_of_shortExact hS, map_add]

/-- **Short-exact additivity of Hodge $\chi_y$-Laurent polynomials**. -/
theorem chiYPolynomial_eq_add_of_shortExact [FiniteDimensional ℚ S.X₂.ratCarrier]
    (hS : S.ShortExact) :
    S.X₂.hs.chiYPolynomial = S.X₁.hs.chiYPolynomial + S.X₃.hs.chiYPolynomial := by
  rw [MixedHodgeStructure.chiYPolynomial_def, MixedHodgeStructure.chiYPolynomial_def,
    MixedHodgeStructure.chiYPolynomial_def, ePolynomial_eq_add_of_shortExact hS, map_add]

/-- **Short-exact additivity of signed Euler evaluations**. -/
theorem eulerChar_eq_add_of_shortExact [FiniteDimensional ℚ S.X₂.ratCarrier]
    (hS : S.ShortExact) :
    S.X₂.hs.eulerChar = S.X₁.hs.eulerChar + S.X₃.hs.eulerChar := by
  rw [MixedHodgeStructure.eulerChar_def, MixedHodgeStructure.eulerChar_def,
    MixedHodgeStructure.eulerChar_def, ePolynomial_eq_add_of_shortExact hS, map_add]

end ShortExact

end MixedHodgeStructureCat

namespace MixedHodgeStructure

section DirectSum

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable {V'ℤ : Type u'} {V'ℚ : Type v'} {V'ℂ : Type w'}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ] [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ} {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {h'ℚ : IsBaseChange ℚ ι'ℚ} {h'ℂ : IsBaseChange ℂ ι'ℂ}
variable (X : MixedHodgeStructure hℚ hℂ) (Y : MixedHodgeStructure h'ℚ h'ℂ)

/-- Deligne's bigrading of a direct sum `X.prod Y` is the product of the Deligne bigradings. -/
@[simp]
theorem prod_deligneSplitting (p q : ℤ) :
    (X.prod Y).deligneSplitting p q =
      (X.deligneSplitting p q).prod (Y.deligneSplitting p q) := by
  have hind := (X.prod Y).iSupIndep_deligneSplittingFamily
  have hle : ∀ pq : ℤ × ℤ,
      (X.deligneSplittingFamily pq).prod (Y.deligneSplittingFamily pq) ≤
        (X.prod Y).deligneSplittingFamily pq := fun pq ↦ by
    rw [Submodule.prod_le_iff, ← X.inl_toLinearMap Y, ← X.inr_toLinearMap Y,
      deligneSplittingFamily_apply, deligneSplittingFamily_apply, deligneSplittingFamily_apply]
    exact ⟨(X.inl Y).map_deligneSplitting_le pq.1 pq.2,
      (X.inr Y).map_deligneSplitting_le pq.1 pq.2⟩
  have htop : (⨆ pq : ℤ × ℤ,
      (X.deligneSplittingFamily pq).prod (Y.deligneSplittingFamily pq)) = ⊤ := by
    rw [TauCeti.iSup_prod_submodule, X.iSup_deligneSplittingFamily_eq_top,
      Y.iSup_deligneSplittingFamily_eq_top, Submodule.prod_top]
  simpa only [deligneSplittingFamily_apply] using
    congrFun ((hind.le_iff_eq_of_iSup_eq_top htop).mp hle).symm (p, q)

/-- Mixed Hodge numbers of a direct sum `X.prod Y` on finite-dimensional rational carriers. -/
@[simp]
theorem prod_hodgeNumber [FiniteDimensional ℚ Vℚ] [FiniteDimensional ℚ V'ℚ] (p q : ℤ) :
    (X.prod Y).hodgeNumber p q = X.hodgeNumber p q + Y.hodgeNumber p q := by
  have : FiniteDimensional ℂ Vℂ := Module.Finite.equiv (rationalToComplexLinearEquiv hℚ hℂ)
  have : FiniteDimensional ℂ V'ℂ := Module.Finite.equiv (rationalToComplexLinearEquiv h'ℚ h'ℂ)
  rw [← (X.prod Y).finrank_deligneSplitting p q, ← X.finrank_deligneSplitting p q,
    ← Y.finrank_deligneSplitting p q, X.prod_deligneSplitting Y p q]
  let e : ↥((X.deligneSplitting p q).prod (Y.deligneSplitting p q)) ≃ₗ[ℂ]
      ↥(X.deligneSplitting p q) × ↥(Y.deligneSplitting p q) :=
    { toFun := fun z ↦ (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      invFun := fun z ↦ ⟨(z.1.1, z.2.1), ⟨z.1.2, z.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod]

/-- Direct-sum additivity of `hodgePolynomial`. -/
@[simp]
theorem prod_hodgePolynomial [FiniteDimensional ℚ Vℚ] [FiniteDimensional ℚ V'ℚ] :
    (X.prod Y).hodgePolynomial = X.hodgePolynomial + Y.hodgePolynomial := by
  ext ⟨p, q⟩
  simp

/-- Direct-sum additivity of `ePolynomial`. -/
@[simp]
theorem prod_ePolynomial [FiniteDimensional ℚ Vℚ] [FiniteDimensional ℚ V'ℚ] :
    (X.prod Y).ePolynomial = X.ePolynomial + Y.ePolynomial := by
  ext ⟨p, q⟩
  simp [mul_add]

end DirectSum

end MixedHodgeStructure

section NodalCurveExtension

/-- Morphism $\mathbb{Z}(0) \to H_\tau$ embedding the weight-$0$ sub-mixed Hodge structure into
the rank-$2$ degenerating nodal elliptic curve mixed Hodge structure `nodalCurveMHS τ`. -/
noncomputable def nodalCurveInlHom (τ : ℂ) :
    MixedHodgeStructure.Hom (tateMixed 0) (nodalCurveMHS τ) where
  toRatLinearMap := LinearMap.inl ℚ ℚ ℚ
  map_mem_WQ k q hq := by
    rw [tateMixed_WQ] at hq
    by_cases hk : 0 ≤ k
    · rw [nodalCurveMHS_WQ]
      by_cases hk2 : 2 ≤ k
      · rw [monodromyWeightFiltration_nodalCurveMonodromy_of_two_le hk2]
        exact Submodule.mem_top
      · have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl <;>
          · simp only [monodromyWeightFiltration_nodalCurveMonodromy_zero,
              monodromyWeightFiltration_nodalCurveMonodromy_one]
            exact Submodule.mem_span_singleton.mpr ⟨q, by ext <;> simp⟩
    · rw [concentratedWeightFiltration_of_lt (by omega : k < -2 * 0), Submodule.mem_bot] at hq
      subst hq
      rw [map_zero]
      exact zero_mem _
  map_mem_F p z hz := by
    rw [tateMixed_F, tate_F, neg_zero] at hz
    by_cases hp : p ≤ 0
    · rw [nodalCurveMHS_F, nodalCurveFiltration_of_nonpos τ hp]
      exact Submodule.mem_top
    · simp only [hp, ↓reduceIte, Submodule.mem_bot] at hz
      subst hz; simp

@[simp]
theorem nodalCurveInlHom_toRatLinearMap (τ : ℂ) :
    (nodalCurveInlHom τ).toRatLinearMap = LinearMap.inl ℚ ℚ ℚ := by
  rfl

/-- Morphism $H_\tau \to \mathbb{Z}(-1)$ projecting `nodalCurveMHS τ` onto its weight-$2$ Tate
quotient $\mathbb{Z}(-1)$. -/
noncomputable def nodalCurveSndHom (τ : ℂ) :
    MixedHodgeStructure.Hom (nodalCurveMHS τ) (tateMixed (-1)) where
  toRatLinearMap := LinearMap.snd ℚ ℚ ℚ
  map_mem_WQ k x hx := by
    rw [tateMixed_WQ]
    by_cases hk : 2 ≤ k
    · rw [concentratedWeightFiltration_of_le (by omega : -2 * (-1) ≤ k)]
      exact Submodule.mem_top
    · rw [nodalCurveMHS_WQ] at hx
      by_cases hk0 : k < 0
      · rw [monodromyWeightFiltration_nodalCurveMonodromy_of_neg hk0, Submodule.mem_bot] at hx
        rw [hx]; simp
      · have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl <;>
          · simp only [monodromyWeightFiltration_nodalCurveMonodromy_zero,
              monodromyWeightFiltration_nodalCurveMonodromy_one] at hx
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
            have hx2 : x.2 = 0 := by simpa using (congrArg Prod.snd hc).symm
            simp [hx2]
  map_mem_F p z hz := by
    have hsnd : rationalMapToComplex isBaseChange_nodalCurveRatMap
        isBaseChange_nodalCurveComplexMap (IsBaseChange.linearMap ℤ ℚ)
        isBaseChange_tateLatticeMap (LinearMap.snd ℚ ℚ ℚ) z = z.2 := by
      have hz_eq : z = z.1 • rationalToComplexLinearEquiv isBaseChange_nodalCurveRatMap
            isBaseChange_nodalCurveComplexMap ((1 : ℂ) ⊗ₜ[ℚ] (1, 0)) +
          z.2 • rationalToComplexLinearEquiv isBaseChange_nodalCurveRatMap
            isBaseChange_nodalCurveComplexMap ((1 : ℂ) ⊗ₜ[ℚ] (0, 1)) := by
        rw [rationalToComplexLinearEquiv_nodalCurve_one_tmul,
          rationalToComplexLinearEquiv_nodalCurve_one_tmul]
        ext <;> simp
      conv_lhs => rw [hz_eq]
      rw [map_add, map_smul, map_smul, rationalMapToComplex_rationalToComplexLinearEquiv_tmul,
        rationalMapToComplex_rationalToComplexLinearEquiv_tmul]
      have h10 : rationalToComplexLinearEquiv (IsBaseChange.linearMap ℤ ℚ)
          isBaseChange_tateLatticeMap ((1 : ℂ) ⊗ₜ[ℚ] (0 : ℚ)) = 0 := by simp
      have h01 : rationalToComplexLinearEquiv (IsBaseChange.linearMap ℤ ℚ)
          isBaseChange_tateLatticeMap ((1 : ℂ) ⊗ₜ[ℚ] (1 : ℚ)) = 1 := by
        have h1 : (1 : ℚ) = Algebra.linearMap ℤ ℚ 1 := by simp
        rw [h1, rationalToComplexLinearEquiv_one_tmul_ι (IsBaseChange.linearMap ℤ ℚ)
          isBaseChange_tateLatticeMap 1]
        simp
      simp only [LinearMap.snd_apply, TensorProduct.tmul_zero, map_zero, h01, smul_eq_mul,
        mul_zero, mul_one, zero_add]
    rw [hsnd, tateMixed_F, tate_F, neg_neg]
    by_cases hp : p ≤ 1
    · simp [hp]
    · rw [nodalCurveMHS_F, nodalCurveFiltration_of_two_le τ (by omega : 2 ≤ p),
        Submodule.mem_bot] at hz
      rw [hz]; simp

@[simp]
theorem nodalCurveSndHom_toRatLinearMap (τ : ℂ) :
    (nodalCurveSndHom τ).toRatLinearMap = LinearMap.snd ℚ ℚ ℚ := by
  rfl

/-- Bundled short complex $0 \to \mathbb{Z}(0) \to H_\tau \to \mathbb{Z}(-1) \to 0$ in
`MixedHodgeStructureCat.{0}` associated to `nodalCurveMHS τ`. -/
noncomputable def nodalCurveShortComplex (τ : ℂ) :
    ShortComplex MixedHodgeStructureCat.{0} :=
  ShortComplex.mk
    (X₁ := MixedHodgeStructureCat.of (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
      (tateMixed 0))
    (X₂ := MixedHodgeStructureCat.of isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap
      (nodalCurveMHS τ))
    (X₃ := MixedHodgeStructureCat.of (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
      (tateMixed (-1)))
    (nodalCurveInlHom τ) (nodalCurveSndHom τ)
    (MixedHodgeStructureCat.hom_ext (LinearMap.ext fun x ↦ by simp))

@[simp]
theorem nodalCurveShortComplex_X₁ (τ : ℂ) :
    (nodalCurveShortComplex τ).X₁ =
      MixedHodgeStructureCat.of (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (tateMixed 0) := by
  rfl

@[simp]
theorem nodalCurveShortComplex_X₂ (τ : ℂ) :
    (nodalCurveShortComplex τ).X₂ =
      MixedHodgeStructureCat.of isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap
        (nodalCurveMHS τ) := by
  rfl

@[simp]
theorem nodalCurveShortComplex_X₃ (τ : ℂ) :
    (nodalCurveShortComplex τ).X₃ =
      MixedHodgeStructureCat.of (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (tateMixed (-1)) := by
  rfl

/-- For every $\tau \in \mathbb{C}$, `nodalCurveShortComplex τ` is a short exact sequence in
`MixedHodgeStructureCat.{0}`. -/
theorem shortExact_nodalCurveShortComplex (τ : ℂ) :
    (nodalCurveShortComplex τ).ShortExact := by
  let S₀ : ShortComplex (ModuleCat.{0} ℚ) :=
    ShortComplex.mk (ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ))
      (ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ))
      (ModuleCat.hom_ext (LinearMap.ext fun x ↦ by simp))
  have hS₀ : S₀.ShortExact := by
    refine ModuleCat.shortComplex_shortExact S₀ ?_ LinearMap.inl_injective
      (fun q ↦ ⟨(0, q), rfl⟩)
    change Function.Exact (LinearMap.inl ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)
    rw [LinearMap.exact_iff, LinearMap.ker_snd ℚ ℚ ℚ, LinearMap.range_inl ℚ ℚ ℚ]
  have hrat : ((nodalCurveShortComplex τ).map MixedHodgeStructureCat.rational).ShortExact := by
    have heq : (nodalCurveShortComplex τ).map MixedHodgeStructureCat.rational = S₀ := by
      rw [nodalCurveShortComplex]
      rfl
    exact heq ▸ hS₀
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact ((nodalCurveShortComplex τ).exact_map_iff_of_faithful
      MixedHodgeStructureCat.rational).mp hrat.exact
  · rw [nodalCurveShortComplex]
    exact MixedHodgeStructureCat.mono_iff_injective.mpr LinearMap.inl_injective
  · rw [nodalCurveShortComplex]
    exact MixedHodgeStructureCat.epi_iff_surjective.mpr (fun q ↦ ⟨(0, q), rfl⟩)

/-- Regardless of whether the extension splits ($\tau = 0$) or fails to be $\mathbb{R}$-split
($\tau = i$), `nodalCurveMHS τ` has $E$-polynomial $1 + u v$. -/
@[simp]
theorem nodalCurveMHS_ePolynomial (τ : ℂ) :
    (nodalCurveMHS τ).ePolynomial = 1 + AddMonoidAlgebra.single (1, 1) 1 := by
  have _ : FiniteDimensional ℚ (nodalCurveShortComplex τ).X₂.ratCarrier := by
    rw [nodalCurveShortComplex_X₂]
    exact inferInstanceAs (FiniteDimensional ℚ (ℚ × ℚ))
  have hadd := MixedHodgeStructureCat.ePolynomial_eq_add_of_shortExact
    (shortExact_nodalCurveShortComplex τ)
  rw [nodalCurveShortComplex_X₁, nodalCurveShortComplex_X₂, nodalCurveShortComplex_X₃] at hadd
  change (nodalCurveMHS τ).ePolynomial =
    (tateMixed 0).ePolynomial + (tateMixed (-1)).ePolynomial at hadd
  have hzero : ((0 : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) := rfl
  rw [hadd, tateMixed_ePolynomial 0, tateMixed_ePolynomial (-1), neg_zero, neg_neg, hzero,
    AddMonoidAlgebra.one_def]

/-- Non-split mixed Tate witness: at $\tau = i$, `nodalCurveMHS Complex.I` sits in the short exact
sequence $0 \to \mathbb{Z}(0) \to H_i \to \mathbb{Z}(-1) \to 0$, is not $\mathbb{R}$-split on
$I^{1, 1}$, yet has $E(H_i; u, v) = 1 + u v$ detecting the graded pieces $\mathbb{Z}(0)$ and
$\mathbb{Z}(-1)$. -/
theorem nodalCurveMHS_I_ePolynomial_and_non_split :
    (nodalCurveShortComplex Complex.I).ShortExact ∧
      ((nodalCurveMHS Complex.I).deligneSplitting 1 1).map
          (latticeConj isBaseChange_nodalCurveComplexMap) ≠
        (nodalCurveMHS Complex.I).deligneSplitting 1 1 ∧
      (nodalCurveMHS Complex.I).ePolynomial = 1 + AddMonoidAlgebra.single (1, 1) 1 :=
  ⟨shortExact_nodalCurveShortComplex Complex.I,
    map_latticeConj_deligneSplitting_nodalCurveMHS_I_ne,
    nodalCurveMHS_ePolynomial Complex.I⟩

end NodalCurveExtension

/-! ### 3. Tate-twist scaling and pure tensor-product Künneth multiplicativity -/

namespace MixedHodgeStructure

section TateTwistScaling

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable (mhs : MixedHodgeStructure hℚ hℂ)

/-- **Tate-twist shift of mixed Hodge numbers**: $h^{p, q}(H(m)) = h^{p+m, q+m}(H)$. -/
@[simp]
theorem tateTwist_hodgeNumber (m p q : ℤ) :
    (mhs.tateTwist m).hodgeNumber p q = mhs.hodgeNumber (p + m) (q + m) := by
  rw [← (mhs.tateTwist m).finrank_deligneSplitting p q,
    ← mhs.finrank_deligneSplitting (p + m) (q + m), mhs.deligneSplitting_tateTwist m p q]

/-- Membership in `(mhs.tateTwist m).hodgeSupport` shifts bidegrees by `(m, m)`. -/
theorem mem_hodgeSupport_tateTwist_iff (m : ℤ) {pq : ℤ × ℤ} :
    pq ∈ (mhs.tateTwist m).hodgeSupport ↔ (pq.1 + m, pq.2 + m) ∈ mhs.hodgeSupport := by
  simp [mhs.tateTwist_hodgeNumber m pq.1 pq.2]

/-- **Tate-twist monomial scaling of `hodgePolynomial`**:
$P_{\mathrm{Hodge}}(H(m); u, v) = u^{-m} v^{-m} P_{\mathrm{Hodge}}(H; u, v)$. -/
@[simp]
theorem tateTwist_hodgePolynomial (m : ℤ) :
    (mhs.tateTwist m).hodgePolynomial =
      AddMonoidAlgebra.single (-m, -m) 1 * mhs.hodgePolynomial := by
  ext ⟨p, q⟩
  rw [hodgePolynomial_apply, tateTwist_hodgeNumber, AddMonoidAlgebra.coeff_single_mul_apply,
    one_mul]
  have hidx : -(-m, -m) + (p, q) = (p + m, q + m) := by ext <;> dsimp <;> omega
  rw [hidx, hodgePolynomial_apply]

/-- **Tate-twist monomial scaling of `ePolynomial`**:
$E(H(m); u, v) = u^{-m} v^{-m} E(H; u, v)$. -/
@[simp]
theorem tateTwist_ePolynomial (m : ℤ) :
    (mhs.tateTwist m).ePolynomial =
      AddMonoidAlgebra.single (-m, -m) 1 * mhs.ePolynomial := by
  rw [← (mhs.tateTwist m).hodgeSignRingEquiv_hodgePolynomial, mhs.tateTwist_hodgePolynomial m,
    map_mul, hodgeSignRingEquiv_single, mhs.hodgeSignRingEquiv_hodgePolynomial]
  have heven : Even (-m + -m) := ⟨-m, by ring⟩
  rw [Int.negOnePow_even _ heven, Units.val_one, one_mul]

end TateTwistScaling

end MixedHodgeStructure

namespace HodgeStructureOn

section Kunneth

variable {W₁ : Type u} {W₂ : Type v}
variable [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
variable {ω₁ : Conjugation W₁} {ω₂ : Conjugation W₂} {n₁ n₂ : ℤ}

/-- **Künneth-type formula for pure tensor products** (finite-support `hodgeSupport` form):
on finite-dimensional complex carriers, the `p`-th Hodge number of `hs₁.tensorProduct hs₂` is
$\sum_{r \in \mathrm{Supp}(H_1)} h^{r, n_1 - r}(H_1)\, h^{p - r, n_2 - p + r}(H_2)$. -/
theorem tensorProduct_hodgeNumber [FiniteDimensional ℂ W₁] [FiniteDimensional ℂ W₂]
    (hs₁ : HodgeStructureOn W₁ ω₁ n₁) (hs₂ : HodgeStructureOn W₂ ω₂ n₂) (p : ℤ) :
    (hs₁.tensorProduct hs₂).hodgeNumber p =
      ∑ r ∈ hs₁.hodgeSupport, hs₁.hodgeNumber r * hs₂.hodgeNumber (p - r) := by
  classical
  let A : ℤ × ℤ → Submodule ℂ (W₁ ⊗[ℂ] W₂) := fun rs ↦
    Submodule.map₂ (TensorProduct.mk ℂ W₁ W₂) (hs₁.piece rs.1) (hs₂.piece rs.2)
  have hIntA : DirectSum.IsInternal A :=
    DirectSum.IsInternal.tensorProduct hs₁.piece hs₂.piece hs₁.isInternal_piece hs₂.isInternal_piece
  let _ : DirectSum.Decomposition hs₁.piece := hs₁.isInternal_piece.chooseDecomposition
  let _ : DirectSum.Decomposition hs₂.piece := hs₂.isInternal_piece.chooseDecomposition
  have hinj (r s : ℤ) : Function.Injective (TensorProduct.mapIncl (hs₁.piece r) (hs₂.piece s)) :=
    LinearMap.injective_of_comp_eq_id _
      (TensorProduct.map
        (DirectSum.component ℂ ℤ (fun i ↦ hs₁.piece i) r ∘ₗ
          (DirectSum.decomposeLinearEquiv hs₁.piece).toLinearMap)
        (DirectSum.component ℂ ℤ (fun j ↦ hs₂.piece j) s ∘ₗ
          (DirectSum.decomposeLinearEquiv hs₂.piece).toLinearMap))
      (by ext; simp)
  have hfinA (r s : ℤ) : Module.finrank ℂ (A (r, s)) =
      hs₁.hodgeNumber r * hs₂.hodgeNumber s := by
    have heq : A (r, s) = LinearMap.range (TensorProduct.mapIncl (hs₁.piece r) (hs₂.piece s)) :=
      (TensorProduct.range_mapIncl (hs₁.piece r) (hs₂.piece s)).symm
    rw [heq, LinearMap.finrank_range_of_inj (hinj r s), Module.finrank_tensorProduct,
      hs₁.hodgeNumber_def, hs₂.hodgeNumber_def]
  let B : ℤ → Submodule ℂ (W₁ ⊗[ℂ] W₂) := fun r ↦ A (r, p - r)
  have hB_indep : iSupIndep B := by
    have hemb : Function.Injective (fun r : ℤ ↦ (r, p - r)) := fun r₁ r₂ h ↦ (Prod.mk.inj h).1
    exact hIntA.submodule_iSupIndep.comp hemb
  let S : Finset ℤ := hs₁.hodgeSupport
  have hB_eq_biSup : (⨆ r : ℤ, B r) = ⨆ r : S, B r.1 := by
    refine le_antisymm (iSup_le fun r ↦ ?_) (iSup_le fun r ↦ le_iSup B r.1)
    by_cases hr : r ∈ S
    · exact le_iSup (fun x : S ↦ B x.1) ⟨r, hr⟩
    · have hbot : hs₁.piece r = ⊥ := hs₁.notMem_hodgeSupport_iff.mp hr
      have hBbot : B r = ⊥ := by
        dsimp only [B, A]
        rw [hbot, Submodule.map₂_bot_left]
      rw [hBbot]; exact bot_le
  have hpiece_eq : (hs₁.tensorProduct hs₂).piece p = ⨆ r : S, (B ∘ Subtype.val) r := by
    rw [hs₁.tensorProduct_piece_eq_iSup hs₂ p]
    exact hB_eq_biSup
  rw [hodgeNumber_def, hpiece_eq,
    TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep (hB_indep.comp Subtype.val_injective)]
  change ∑ r : S, Module.finrank ℂ (B r.1) = _
  rw [Finset.sum_coe_sort S (fun r ↦ Module.finrank ℂ (B r))]
  exact Finset.sum_congr rfl fun r _ ↦ hfinA r (p - r)

/-- **Künneth-type formula for pure tensor products** (`finsum` form over all `r : ℤ`). -/
theorem tensorProduct_hodgeNumber_eq_finsum [FiniteDimensional ℂ W₁] [FiniteDimensional ℂ W₂]
    (hs₁ : HodgeStructureOn W₁ ω₁ n₁) (hs₂ : HodgeStructureOn W₂ ω₂ n₂) (p : ℤ) :
    (hs₁.tensorProduct hs₂).hodgeNumber p =
      ∑ᶠ r : ℤ, hs₁.hodgeNumber r * hs₂.hodgeNumber (p - r) := by
  rw [hs₁.tensorProduct_hodgeNumber hs₂ p, eq_comm]
  refine finsum_eq_sum_of_support_subset _ fun r hr ↦ ?_
  rw [Function.mem_support] at hr
  have hr0 : hs₁.hodgeNumber r ≠ 0 := fun h0 ↦ hr (by rw [h0, zero_mul])
  exact hs₁.mem_hodgeSupport_iff.mpr (mt (hs₁.hodgeNumber_eq_zero_iff r).mpr hr0)

end Kunneth

end HodgeStructureOn

namespace MixedHodgeStructure

section PureTensorMultiplicativity

variable {V₁ V₂ V₁ℚ V₂ℚ Vℚ V₁ℂ V₂ℂ : Type*}
variable [AddCommGroup V₁] [AddCommGroup V₂]
variable [AddCommGroup V₁ℚ] [Module ℚ V₁ℚ] [AddCommGroup V₂ℚ] [Module ℚ V₂ℚ]
variable [AddCommGroup Vℚ] [Module ℚ Vℚ]
variable [AddCommGroup V₁ℂ] [Module ℂ V₁ℂ] [AddCommGroup V₂ℂ] [Module ℂ V₂ℂ]
variable {ι₁ℚ : V₁ →ₗ[ℤ] V₁ℚ} {ι₂ℚ : V₂ →ₗ[ℤ] V₂ℚ} {ιℚ : (V₁ ⊗[ℤ] V₂) →ₗ[ℤ] Vℚ}
variable {ι₁ℂ : V₁ →ₗ[ℤ] V₁ℂ} {ι₂ℂ : V₂ →ₗ[ℤ] V₂ℂ}
variable (h₁ℚ : IsBaseChange ℚ ι₁ℚ) (h₂ℚ : IsBaseChange ℚ ι₂ℚ) (hℚ : IsBaseChange ℚ ιℚ)
variable {h₁ℂ : IsBaseChange ℂ ι₁ℂ} {h₂ℂ : IsBaseChange ℂ ι₂ℂ}
variable {n₁ n₂ : ℤ}

/-- **Multiplicativity of `hodgePolynomial` on pure integral tensor products**: for integral pure
Hodge structures `hs₁` (weight `n₁`) and `hs₂` (weight `n₂`) on finite-dimensional complex
carriers, the mixed Hodge polynomial of `hs₁.tensorProduct hs₂` viewed as a mixed Hodge structure
equals the product of the mixed Hodge polynomials of `hs₁` and `hs₂`. -/
theorem ofPure_tensorProduct_hodgePolynomial [FiniteDimensional ℂ V₁ℂ] [FiniteDimensional ℂ V₂ℂ]
    (hs₁ : HodgeStructure h₁ℂ n₁) (hs₂ : HodgeStructure h₂ℂ n₂) :
    (MixedHodgeStructure.ofPure hℚ (isBaseChange_tensorLatticeMap h₁ℂ h₂ℂ)
        (hs₁.tensorProduct hs₂)).hodgePolynomial =
      (MixedHodgeStructure.ofPure h₁ℚ h₁ℂ hs₁).hodgePolynomial *
        (MixedHodgeStructure.ofPure h₂ℚ h₂ℂ hs₂).hodgePolynomial := by
  have hhn (p : ℤ) : (hs₁.tensorProduct hs₂).hodgeNumber p =
      (HodgeStructureOn.tensorProduct hs₁ hs₂).hodgeNumber p := by
    rw [HodgeStructureOn.hodgeNumber_def, HodgeStructureOn.hodgeNumber_def,
      HodgeStructure.tensorProduct_piece]
  rw [ofPure_hodgePolynomial h₁ℚ h₁ℂ hs₁, ofPure_hodgePolynomial h₂ℚ h₂ℂ hs₂, Finset.sum_mul]
  simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
  ext ⟨p, q⟩
  rw [hodgePolynomial_apply, ofPure_hodgeNumber, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases hpq : p + q = n₁ + n₂
  · simp only [hpq, ↓reduceIte]
    rw [hhn p, HodgeStructureOn.tensorProduct_hodgeNumber hs₁ hs₂ p, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.cast_mul]
    by_cases hs_mem : p - r ∈ hs₂.hodgeSupport
    · rw [Finset.sum_eq_single (p - r)]
      · have heq : (r, n₁ - r) + (p - r, n₂ - (p - r)) = (p, q) := by
          ext <;> dsimp <;> omega
        rw [heq, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro s _ hs_ne
        have hne : (p, q) ≠ (r, n₁ - r) + (s, n₂ - s) := fun h ↦
          hs_ne (by have := (Prod.mk.inj h).1; dsimp at this; omega)
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
      · intro hnot
        exact absurd hs_mem hnot
    · rw [Finset.sum_eq_zero]
      · rw [(hs₂.hodgeNumber_eq_zero_iff (p - r)).mpr (hs₂.notMem_hodgeSupport_iff.mp hs_mem),
          Nat.cast_zero, mul_zero]
      · intro s hs
        have hne : (p, q) ≠ (r, n₁ - r) + (s, n₂ - s) := fun h ↦ by
          have hrs : s = p - r := by have := (Prod.mk.inj h).1; dsimp at this; omega
          exact hs_mem (hrs ▸ hs)
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
  · simp only [hpq, ↓reduceIte, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : (p, q) ≠ (r, n₁ - r) + (s, n₂ - s) := fun h ↦ by
      have h1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj h).2
      dsimp at h1 h2
      exact hpq (by omega)
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]

/-- **Multiplicativity of `ePolynomial` on pure integral tensor products**:
$E((H_1 \otimes H_2)_{\mathrm{pure}}; u, v) = E(H_{1, \mathrm{pure}}; u, v) \cdot
E(H_{2, \mathrm{pure}}; u, v)$. -/
theorem ofPure_tensorProduct_ePolynomial [FiniteDimensional ℂ V₁ℂ] [FiniteDimensional ℂ V₂ℂ]
    (hs₁ : HodgeStructure h₁ℂ n₁) (hs₂ : HodgeStructure h₂ℂ n₂) :
    (MixedHodgeStructure.ofPure hℚ (isBaseChange_tensorLatticeMap h₁ℂ h₂ℂ)
        (hs₁.tensorProduct hs₂)).ePolynomial =
      (MixedHodgeStructure.ofPure h₁ℚ h₁ℂ hs₁).ePolynomial *
        (MixedHodgeStructure.ofPure h₂ℚ h₂ℂ hs₂).ePolynomial := by
  rw [← hodgeSignRingEquiv_hodgePolynomial,
    ofPure_tensorProduct_hodgePolynomial h₁ℚ h₂ℚ hℚ hs₁ hs₂, map_mul,
    hodgeSignRingEquiv_hodgePolynomial, hodgeSignRingEquiv_hodgePolynomial]

end PureTensorMultiplicativity

end MixedHodgeStructure

end TauCeti.Hodge
