/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano

import PaperLib.AlgebraicGeometry.Cohomology.KollarComplex
import PaperLib.AlgebraicGeometry.Cohomology.ProperFiniteness
import PaperLib.AlgebraicGeometry.Cohomology.SerreDualityProjective
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.TensorProduct

/-!
# Kollár's Injectivity Theorem and Semi-Ample Divisor Cohomology Transfers

Let `X` be a smooth projective scheme of relative dimension `d` over a field `k` of characteristic
zero, let `L` be a semi-ample invertible sheaf on `X`, and let `I : X.IdealSheafData` define an
effective Cartier divisor `D ⊆ X` dominated by a positive multiple of `L` (`D + E ~ m L` for some
`m > 0` and effective Cartier divisor `E` with ideal sheaf `J`, i.e., `[I] * [J] = [L]⁻¹ ^ m` in
`Pic(X)`). Kollár's injectivity theorem states that for every `q : ℕ`, the sheaf inclusion
`(ω_{X/k} ⊗ (L ⊗ I^∨)) ⊗ I ⟶ ω_{X/k} ⊗ (L ⊗ I^∨)` from `I.effectiveCartierTensorComplex` induces
an injective map `H^q(X, ω_{X/k} ⊗ L) ↪ H^q(X, ω_{X/k} ⊗ L(D))`.

All results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.InvertibleSheaf.IsSemiample`: semi-ampleness of an invertible sheaf
  `L` on a scheme `X` (`∃ m > 0, (L.npow m).IsGloballyGenerated`).

## Main results

Inside `namespace PaperLib.AlgebraicGeometry.InvertibleSheaf`:

* `isSemiample_def`, `isSemiample_iff`, `isSemiample_iff_of_iso`,
  `IsGloballyGenerated.isSemiample`, `isSemiample_trivial`, `IsAmple.isSemiample`,
  `IsSemiample.npow`, `IsSemiample.tensorProduct`: structural closure properties of semi-ampleness.

Inside `namespace PaperLib.AlgebraicGeometry.Cohomology`:

* `injective_cohomologyMap_zero_effectiveCartierTensorComplex`,
  `injective_cohomologyMap_succ_effectiveCartierTensorComplex_iff`,
  `injective_cohomologyMap_one_effectiveCartierTensorComplex_iff`,
  `surjective_globalSections_effectiveCartierTensorComplex_iff`,
  `injective_cohomologyMap_left_of_comp`, `subsingleton_of_injective_cohomologyMap`,
  `finrank_le_of_injective_cohomologyMap`: divisor-restriction cohomology exactness and vanishing /
  dimension transfer along injective cohomology maps.
* `smoothOfRelativeDimension_spec_self`, `kollar_injectivity_spec`,
  `isSemiample_twistingSheaf_projectiveLine_of_nonneg`, `kollar_injectivity_projectiveLine`:
  geometric base cases on `Spec k` (`d = 0`) and `ℙ¹_k` (`d = 1`).
* `exists_effectiveCartier_degree_one_projectiveLine_rat`,
  `kollar_injectivity_sharpness_no_domination_projectiveLine_rat`,
  `not_isSemiample_twistingSheaf_neg_one_projectiveLine_rat`,
  `kollar_injectivity_sharpness_not_semiample_projectiveLine_rat`: hypothesis-sharpness
  counterexamples on `ℙ¹_ℚ`.
* `kollar_injectivity`: Kollár's injectivity theorem over every field of characteristic zero.
* `kollar_injectivity_specializations`, `kollar_extension_surjective`,
  `kollar_vanishing_and_finrank_le`: linear-system, ample, and globally generated specializations,
  all-degree cohomology and global-section extension surjectivity, and vanishing / Betti-number
  transfer.

## References

* J. Kollár, *Higher direct images of dualizing sheaves. I*, Ann. of Math. (2) **123** (1986),
  no. 1, 11–42, Theorem 2.2.
* H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar **20**, Birkhäuser,
  Basel, 1992, Theorem 5.1.
* [R. Hartshorne, *Algebraic Geometry*][har77], Graduate Texts in Mathematics **52**,
  Springer-Verlag, New York–Heidelberg, 1977, Ch. II (§§6–7) & Ch. III (§§2–5), ISBN
  0-387-90244-9, MR463157.
* R. Lazarsfeld, *Positivity in Algebraic Geometry. I. Classical Setting: Line Bundles and Linear
  Series*, Ergebnisse der Mathematik und ihrer Grenzgebiete. 3. Folge **48**, Springer-Verlag,
  Berlin, 2004, Ch. 2 (§2.1.B), ISBN 3-540-22533-1.

## Tags

algebraic geometry, sheaf cohomology, semiample line bundle, Kollár injectivity
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor cohomologyMap
  cohomologyZeroEquiv cohomologyZeroEquiv_cohomologyMap cohomologyδ
  exact_cohomologyMap_cohomologyδ exact_cohomologyδ_cohomologyMap)

universe u

namespace PaperLib

/-! ### 1. Semi-Ampleness of Invertible Sheaves -/

namespace AlgebraicGeometry.InvertibleSheaf

section Semiample

variable {X : Scheme.{u}}

private lemma isGloballyGenerated_npow {L : InvertibleSheaf X}
    (hL : TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGloballyGenerated L) :
    ∀ n : ℕ, TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGloballyGenerated (L.npow n)
  | 0 =>
    TauCeti.AlgebraicGeometry.InvertibleSheaf.npow_zero L ▸
      TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_trivial X
  | n + 1 =>
    TauCeti.AlgebraicGeometry.InvertibleSheaf.npow_succ L n ▸
      TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGloballyGenerated.tensorProduct
        (isGloballyGenerated_npow hL n) hL

/-- An invertible sheaf `L` on a scheme `X` is **semi-ample** if some positive tensor power
`L^{⊗ m}` (`m > 0`) is globally generated. -/
def IsSemiample (L : InvertibleSheaf X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (L.npow m).IsGloballyGenerated

/-- Unfolding identity for `PaperLib.AlgebraicGeometry.InvertibleSheaf.IsSemiample`. -/
theorem isSemiample_def (L : InvertibleSheaf X) :
    IsSemiample L = (∃ m : ℕ, 0 < m ∧ (L.npow m).IsGloballyGenerated) := by
  rfl

/-- Characterization of semi-ampleness: `L` is semi-ample if and only if some positive tensor
power `L^{⊗ m}` (`m > 0`) is globally generated. -/
@[grind =]
theorem isSemiample_iff {L : InvertibleSheaf X} :
    IsSemiample L ↔ ∃ m : ℕ, 0 < m ∧ (L.npow m).IsGloballyGenerated := by
  rfl

/-- Semi-ampleness of invertible sheaves depends only on the underlying `𝒪_X`-module isomorphism
class. -/
theorem isSemiample_iff_of_iso {L K : InvertibleSheaf X} (e : L.obj ≅ K.obj) :
    IsSemiample L ↔ IsSemiample K := by
  have hmk : LineBundleClass.mk L = LineBundleClass.mk K := LineBundleClass.mk_eq_mk_iff.mpr ⟨e⟩
  simp only [isSemiample_iff]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  obtain ⟨em⟩ := LineBundleClass.mk_eq_mk_iff.mp (by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_npow L m,
      TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_npow K m, hmk] :
    LineBundleClass.mk (L.npow m) = LineBundleClass.mk (K.npow m))
  exact TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff_of_iso em

/-- Every globally generated invertible sheaf is semi-ample. -/
theorem IsGloballyGenerated.isSemiample {L : InvertibleSheaf X} (hL : L.IsGloballyGenerated) :
    IsSemiample L :=
  ⟨1, Nat.one_pos, isGloballyGenerated_npow hL 1⟩

/-- The trivial invertible sheaf `𝒪_X` is semi-ample on every scheme `X`. -/
@[simp]
theorem isSemiample_trivial (X : Scheme.{u}) :
    IsSemiample (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X) :=
  IsGloballyGenerated.isSemiample
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_trivial X)

/-- Every ample invertible sheaf is semi-ample. -/
theorem IsAmple.isSemiample {L : InvertibleSheaf X}
    (hL : TauCeti.AlgebraicGeometry.InvertibleSheaf.IsAmple L) : IsSemiample L := by
  obtain ⟨N, hN, hgen⟩ :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.isAmple_iff.mp
      hL).exists_forall_ge_isGloballyGenerated
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X)
  exact ⟨N, hN, (hgen N le_rfl (L.npow N) (by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_npow, LineBundleClass.mk_trivial,
      mul_one])).1⟩

/-- Every nonnegative tensor power `L^{⊗ n}` (`n : ℕ`) of a semi-ample invertible sheaf `L` is
semi-ample. -/
theorem IsSemiample.npow {L : InvertibleSheaf X} (hL : IsSemiample L) (n : ℕ) :
    IsSemiample (L.npow n) := by
  rcases n.eq_zero_or_pos with rfl | _
  · rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.npow_zero]
    exact isSemiample_trivial X
  · obtain ⟨m, hm, hLm⟩ := hL
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (by
      rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_npow,
        TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_npow,
        TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_npow,
        TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_npow, ← pow_mul, ← pow_mul, mul_comm] :
      LineBundleClass.mk ((L.npow n).npow m) = LineBundleClass.mk ((L.npow m).npow n))
    exact ⟨m, hm, (TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff_of_iso e).mpr
      (isGloballyGenerated_npow hLm n)⟩

/-- The tensor product of two semi-ample invertible sheaves is semi-ample. -/
theorem IsSemiample.tensorProduct {L M : InvertibleSheaf X} (hL : IsSemiample L)
    (hM : IsSemiample M) : IsSemiample (L.tensorProduct M) := by
  obtain ⟨m₁, hm₁, h₁⟩ := hL
  obtain ⟨m₂, hm₂, h₂⟩ := hM
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_npow, LineBundleClass.mk_tensorProduct,
      LineBundleClass.mk_tensorProduct, TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_npow,
      TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_npow,
      TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_npow,
      TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_npow,
      mul_pow, ← pow_mul, ← pow_mul, mul_comm m₂ m₁] :
    LineBundleClass.mk ((L.tensorProduct M).npow (m₁ * m₂)) =
      LineBundleClass.mk (((L.npow m₁).npow m₂).tensorProduct ((M.npow m₂).npow m₁)))
  exact ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂,
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff_of_iso e).mpr
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGloballyGenerated.tensorProduct
        (isGloballyGenerated_npow h₁ m₂) (isGloballyGenerated_npow h₂ m₁))⟩

end Semiample

end AlgebraicGeometry.InvertibleSheaf

/-! ### 2. Divisor-Restriction Cohomology Exactness API -/

namespace AlgebraicGeometry.Cohomology

open PaperLib.AlgebraicGeometry

section DivisorRestrictionExactness

private lemma isLocallyFree_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsLocallyFree :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsLocallyFree

private lemma isFiniteType_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsFiniteType :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsFiniteType

private lemma isQuasicoherent_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsQuasicoherent :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  inferInstance

private lemma isLocallyFree_tensor_invertibleObj {X : Scheme.{u}} (L K : InvertibleSheaf X) :
    (L.obj ⊗ K.obj).IsLocallyFree := by
  have _ : L.obj.IsLocallyFree := isLocallyFree_invertibleObj L
  have _ : K.obj.IsLocallyFree := isLocallyFree_invertibleObj K
  exact TauCeti.SheafOfModules.isLocallyFree_tensorObj

private lemma isFiniteType_tensor_invertibleObj {X : Scheme.{u}} (L K : InvertibleSheaf X) :
    (L.obj ⊗ K.obj).IsFiniteType := by
  have _ : (L.tensorProduct K).obj.IsFiniteType := isFiniteType_invertibleObj (L.tensorProduct K)
  exact SheafOfModules.IsFiniteType.of_iso (R := X.ringCatSheaf)
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso L K)

private lemma nonempty_effectiveCartierTensorComplex_X₁_iso {X : Scheme.{u}}
    (M L : InvertibleSheaf X) {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    Nonempty ((I.effectiveCartierTensorComplex
      (M.obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).X₁ ≅ M.obj ⊗ L.obj) := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
      ← LineBundleClass.inv_mk, mul_assoc, inv_mul_cancel, mul_one] :
    LineBundleClass.mk
      ((L.tensorProduct hI.toInvertibleSheaf.dual).tensorProduct hI.toInvertibleSheaf) =
      LineBundleClass.mk L)
  have e' : (L.tensorProduct hI.toInvertibleSheaf.dual).obj ⊗ I.sheaf ≅ L.obj :=
    whiskerLeftIso _ (eqToIso hI.toInvertibleSheaf_obj).symm ≪≫
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso _ hI.toInvertibleSheaf).symm ≪≫
      e
  exact ⟨eqToIso (I.effectiveCartierTensorComplex_X₁ _) ≪≫
    α_ M.obj (L.tensorProduct hI.toInvertibleSheaf.dual).obj I.sheaf ≪≫
    whiskerLeftIso M.obj e'⟩

private lemma injective_cohomologyFunctor_map_iff {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    (q : ℕ) :
    Function.Injective ((cohomologyFunctor X q).map f) ↔
      Function.Injective (cohomologyMap f q) := by
  rw [Scheme.Modules.cohomologyFunctor_map]
  rfl

private lemma surjective_cohomologyFunctor_map_iff {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    (q : ℕ) :
    Function.Surjective ((cohomologyFunctor X q).map f) ↔
      Function.Surjective (cohomologyMap f q) := by
  rw [Scheme.Modules.cohomologyFunctor_map]
  rfl

/-- **Degree-zero divisor-restriction injectivity**: for any ideal sheaf `I : X.IdealSheafData`
and any finite locally free `𝒪_X`-module `F`, the sheaf inclusion `F ⊗ I ⟶ F` in
`I.effectiveCartierTensorComplex F` is injective on `H^0`. -/
theorem injective_cohomologyMap_zero_effectiveCartierTensorComplex {X : Scheme.{u}}
    (I : X.IdealSheafData) (F : X.Modules) [F.IsLocallyFree] [F.IsFiniteType] :
    Function.Injective ((cohomologyFunctor X 0).map (I.effectiveCartierTensorComplex F).f) := by
  have _ : Mono (I.effectiveCartierTensorComplex F).f :=
    (I.shortExact_effectiveCartierTensorComplex F).mono_f
  exact (injective_cohomologyFunctor_map_iff _ 0).mpr
    (Scheme.Modules.cohomologyMap_injective (I.effectiveCartierTensorComplex F).f)

/-- **Higher-degree divisor-restriction exactness**: for any ideal sheaf `I : X.IdealSheafData`,
any finite locally free `𝒪_X`-module `F`, and every `q : ℕ`, the sheaf inclusion `F ⊗ I ⟶ F`
induces an injective map on `H^{q + 1}` if and only if the restriction map `F ⟶ F ⊗ ι_* 𝒪_{V(I)}`
induces a surjective map on `H^q`. -/
theorem injective_cohomologyMap_succ_effectiveCartierTensorComplex_iff {X : Scheme.{u}}
    (I : X.IdealSheafData) (F : X.Modules) [F.IsLocallyFree] [F.IsFiniteType] (q : ℕ) :
    Function.Injective
        ((cohomologyFunctor X (q + 1)).map (I.effectiveCartierTensorComplex F).f) ↔
      Function.Surjective ((cohomologyFunctor X q).map (I.effectiveCartierTensorComplex F).g) := by
  have hS := I.shortExact_effectiveCartierTensorComplex F
  rw [injective_cohomologyFunctor_map_iff, surjective_cohomologyFunctor_map_iff]
  constructor
  · intro hinj y
    refine (exact_cohomologyMap_cohomologyδ hS q (q + 1) rfl y).mp (hinj ?_)
    rw [map_zero]
    exact (exact_cohomologyδ_cohomologyMap hS q (q + 1) rfl).apply_apply_eq_zero y
  · intro hsurj
    refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
    obtain ⟨y, rfl⟩ := (exact_cohomologyδ_cohomologyMap hS q (q + 1) rfl a).mp ha
    obtain ⟨x, rfl⟩ := hsurj y
    exact (exact_cohomologyMap_cohomologyδ hS q (q + 1) rfl).apply_apply_eq_zero x

/-- **Degree-one divisor-restriction exactness**: for any ideal sheaf `I : X.IdealSheafData` and
any finite locally free `𝒪_X`-module `F`, the sheaf inclusion `F ⊗ I ⟶ F` induces an injective map
on `H^1` if and only if the restriction map `F ⟶ F ⊗ ι_* 𝒪_{V(I)}` induces a surjective map on
`H^0`. -/
theorem injective_cohomologyMap_one_effectiveCartierTensorComplex_iff {X : Scheme.{u}}
    (I : X.IdealSheafData) (F : X.Modules) [F.IsLocallyFree] [F.IsFiniteType] :
    Function.Injective ((cohomologyFunctor X 1).map (I.effectiveCartierTensorComplex F).f) ↔
      Function.Surjective ((cohomologyFunctor X 0).map (I.effectiveCartierTensorComplex F).g) :=
  injective_cohomologyMap_succ_effectiveCartierTensorComplex_iff I F 0

/-- **Global-section restriction surjectivity equivalence**: for any ideal sheaf
`I : X.IdealSheafData` and any finite locally free `𝒪_X`-module `F`, the global-section restriction
map `Γ(X, F) → Γ(X, F ⊗ ι_* 𝒪_{V(I)})` is surjective if and only if `H^1(X, F ⊗ I) → H^1(X, F)` is
injective. -/
theorem surjective_globalSections_effectiveCartierTensorComplex_iff {X : Scheme.{u}}
    (I : X.IdealSheafData) (F : X.Modules) [F.IsLocallyFree] [F.IsFiniteType] :
    Function.Surjective ⇑((I.effectiveCartierTensorComplex F).g.app ⊤) ↔
      Function.Injective ((cohomologyFunctor X 1).map (I.effectiveCartierTensorComplex F).f) := by
  rw [injective_cohomologyMap_one_effectiveCartierTensorComplex_iff,
    surjective_cohomologyFunctor_map_iff]
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h (cohomologyZeroEquiv _ y)
    refine ⟨(cohomologyZeroEquiv _).symm x, (cohomologyZeroEquiv _).injective ?_⟩
    rw [cohomologyZeroEquiv_cohomologyMap, AddEquiv.apply_symm_apply, hx]
  · intro h y
    obtain ⟨x, hx⟩ := h ((cohomologyZeroEquiv _).symm y)
    exact ⟨cohomologyZeroEquiv _ x, by
      rw [← cohomologyZeroEquiv_cohomologyMap, hx, AddEquiv.apply_symm_apply]⟩

/-- **Composition cancellation for cohomology injectivity**: if a composite morphism `f ≫ g` of
`𝒪_X`-modules induces an injective map on `H^q`, then so does `f`. -/
theorem injective_cohomologyMap_left_of_comp {X : Scheme.{u}} {M N P : X.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (q : ℕ)
    (h : Function.Injective ((cohomologyFunctor X q).map (f ≫ g))) :
    Function.Injective ((cohomologyFunctor X q).map f) := by
  rw [(cohomologyFunctor X q).map_comp] at h
  exact Function.Injective.of_comp (f := (cohomologyFunctor X q).map g) h

/-- **Vanishing transfer along an injective cohomology map**: if `f : M ⟶ N` induces an injective
map on `H^q` and `H^q(X, N) = 0`, then `H^q(X, M) = 0`. -/
theorem subsingleton_of_injective_cohomologyMap {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) (q : ℕ) (hf : Function.Injective ((cohomologyFunctor X q).map f))
    (hN : Subsingleton (Cohomology N q)) : Subsingleton (Cohomology M q) :=
  @Function.Injective.subsingleton _ _ _ ((injective_cohomologyFunctor_map_iff f q).mp hf) hN

/-- **Dimension bound along an injective cohomology map**: over a field `k`, if `f : M ⟶ N` induces
an injective map on `H^q` and `H^q(X, N)` is finite-dimensional over `k`, then
`dim_k H^q(X, M) ≤ dim_k H^q(X, N)`. -/
theorem finrank_le_of_injective_cohomologyMap (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {M N : X.Modules} (f : M ⟶ N) (q : ℕ)
    [FiniteDimensional k (Cohomology N q)]
    (hf : Function.Injective ((cohomologyFunctor X q).map f)) :
    Module.finrank k (Cohomology M q) ≤ Module.finrank k (Cohomology N q) := by
  refine LinearMap.finrank_le_finrank_of_injective
    (f := Scheme.Modules.cohomologyMapBaseLinear k X f q) ?_
  rw [Scheme.Modules.coe_cohomologyMapBaseLinear]
  exact (injective_cohomologyFunctor_map_iff f q).mp hf

private lemma exists_domination_of_isAmple_of_isIntegral {X : Scheme.{u}} [IsIntegral X]
    {L : InvertibleSheaf X} (hL : TauCeti.AlgebraicGeometry.InvertibleSheaf.IsAmple L)
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    ∃ (m : ℕ) (J : X.IdealSheafData) (hJ : J.IsEffectiveCartier),
      0 < m ∧
        LineBundleClass.mk hI.toInvertibleSheaf * LineBundleClass.mk hJ.toInvertibleSheaf =
          (LineBundleClass.mk L)⁻¹ ^ m := by
  obtain ⟨N, hN, hgen⟩ :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.isAmple_iff.mp
      hL).exists_forall_ge_isGloballyGenerated hI.toInvertibleSheaf
  let E : InvertibleSheaf X := (L.npow N).tensorProduct hI.toInvertibleSheaf
  have hE_mk : LineBundleClass.mk E =
      (LineBundleClass.mk L) ^ N * LineBundleClass.mk hI.toInvertibleSheaf := by
    rw [LineBundleClass.mk_tensorProduct, TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_npow]
  obtain ⟨s, hxs⟩ :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff.mp
      (hgen N le_rfl E hE_mk).1 (Classical.arbitrary X)
  have hs : s ≠ 0 := fun h0 ↦ by rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hxs; exact hxs
  obtain ⟨J, hJ, hJclass⟩ := E.exists_isEffectiveCartier_of_ne_zero s hs
  refine ⟨N, J, hJ, by omega, ?_⟩
  rw [hJclass, hE_mk, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, inv_pow]

end DivisorRestrictionExactness

/-! ### 3. Geometric Base Cases (`Spec k` and `ℙ¹_k`) -/

section BaseCases

/-- The identity structural morphism `Spec k ↘ Spec k` is smooth of relative dimension `0`. -/
theorem smoothOfRelativeDimension_spec_self (k : Type u) [CommRing k] :
    SmoothOfRelativeDimension 0 (Spec (.of k) ↘ Spec (.of k)) := by
  have h : (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
    rw [specOverSpec_over]
    change Spec.map (𝟙 (CommRingCat.of k)) = 𝟙 (Spec (.of k))
    exact Spec.map_id _
  rw [h]
  infer_instance

/-- **Base Case 1 (`X = Spec k`, `d = 0`)**: over an arbitrary field `k`, for every invertible sheaf
`L` on `Spec k`, every effective Cartier divisor `I`, and every degree `q : ℕ`, the
divisor-inclusion map on `H^q(Spec k, -)` in Kollár's injectivity theorem is injective. -/
theorem kollar_injectivity_spec (k : Type u) [Field k]
    (L : InvertibleSheaf (Spec (.of k)))
    (I : (Spec (.of k)).IdealSheafData) (hI : I.IsEffectiveCartier) (q : ℕ) :
    let +zeta _ :=
      have _ := smoothOfRelativeDimension_spec_self k
      SmoothOfRelativeDimension.smooth 0 (Spec (.of k) ↘ Spec (.of k))
    Function.Injective ((cohomologyFunctor (Spec (.of k)) q).map (I.effectiveCartierTensorComplex
      ((canonicalSheaf k (Spec (.of k))).obj ⊗
        (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).f) := by
  have _ := smoothOfRelativeDimension_spec_self k
  let _ : Smooth (Spec (.of k) ↘ Spec (.of k)) :=
    SmoothOfRelativeDimension.smooth 0 (Spec (.of k) ↘ Spec (.of k))
  let F := (canonicalSheaf k (Spec (.of k))).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj
  have _ : F.IsLocallyFree :=
    isLocallyFree_tensor_invertibleObj (canonicalSheaf k (Spec (.of k))) _
  have _ : F.IsFiniteType :=
    isFiniteType_tensor_invertibleObj (canonicalSheaf k (Spec (.of k))) _
  rcases q with _ | q
  · exact injective_cohomologyMap_zero_effectiveCartierTensorComplex I F
  · have _ : (canonicalSheaf k (Spec (.of k))).obj.IsQuasicoherent :=
      isQuasicoherent_invertibleObj _
    have _ : (L.tensorProduct hI.toInvertibleSheaf.dual).obj.IsQuasicoherent :=
      isQuasicoherent_invertibleObj _
    have _ : I.sheaf.IsQuasicoherent :=
      hI.toInvertibleSheaf_obj ▸ isQuasicoherent_invertibleObj hI.toInvertibleSheaf
    have _ : Subsingleton (Cohomology (I.effectiveCartierTensorComplex F).X₁ (q + 1)) := by
      rw [I.effectiveCartierTensorComplex_X₁]
      exact Scheme.Modules.subsingleton_cohomology_succ_of_isAffine (F ⊗ I.sheaf) q
    exact (injective_cohomologyFunctor_map_iff _ (q + 1)).mpr (Function.injective_of_subsingleton _)

section ProjectiveLineBaseCase

private lemma mk_eq_mk_projectiveLine_of_picardDegree_eq {k : Type u} [Field k]
    {L K : InvertibleSheaf (projectiveLine k)}
    (h : projectiveLine.picardDegreeEquiv k (Additive.ofMul (LineBundleClass.mk L)) =
      projectiveLine.picardDegreeEquiv k (Additive.ofMul (LineBundleClass.mk K))) :
    LineBundleClass.mk L = LineBundleClass.mk K :=
  Additive.ofMul.injective ((projectiveLine.picardDegreeEquiv k).injective h)

variable (k : Type u) [Field k]

local notation "𝒜₁" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)

private lemma subsingleton_cohomology_congr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (q : ℕ) : Subsingleton (Cohomology M q) ↔ Subsingleton (Cohomology N q) :=
  ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

private lemma nonempty_twistingSheaf_tensor_iso_p1 (a b : ℤ) :
    Nonempty (Proj.twistingSheaf 𝒜₁ a ⊗ Proj.twistingSheaf 𝒜₁ b ≅
      Proj.twistingSheaf 𝒜₁ (a + b)) := by
  let L₁ : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ a, inferInstance⟩
  let L₂ : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ b, inferInstance⟩
  let L₃ : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ (a + b), inferInstance⟩
  have hmk : LineBundleClass.mk (L₁.tensorProduct L₂) = LineBundleClass.mk L₃ :=
    mk_eq_mk_projectiveLine_of_picardDegree_eq (by
      simp only [LineBundleClass.mk_tensorProduct, ofMul_mul, map_add,
        projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, LineBundleClass.eulerDegree_mk,
        L₁, L₂, L₃, projectiveLine.eulerDegree_twistingSheaf])
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ⟨(TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso L₁ L₂).symm ≪≫ e⟩

/-- On `ℙ¹_k` over any field `k`, every twisting sheaf `𝒪(n)` with `0 ≤ n` is semi-ample. -/
theorem isSemiample_twistingSheaf_projectiveLine_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    InvertibleSheaf.IsSemiample
      (⟨Proj.twistingSheaf 𝒜₁ n, inferInstance⟩ : InvertibleSheaf (projectiveLine k)) := by
  rcases eq_or_lt_of_le hn with rfl | hpos
  · let O0 : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ 0, inferInstance⟩
    have hmk :
        LineBundleClass.mk O0 =
          LineBundleClass.mk (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial _) :=
      mk_eq_mk_projectiveLine_of_picardDegree_eq (by
        simp only [LineBundleClass.mk_trivial, ofMul_one, map_zero,
          projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, LineBundleClass.eulerDegree_mk,
          O0, projectiveLine.eulerDegree_twistingSheaf])
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    exact (InvertibleSheaf.isSemiample_iff_of_iso e).mpr
      (InvertibleSheaf.isSemiample_trivial (projectiveLine k))
  · exact InvertibleSheaf.IsAmple.isSemiample
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.isAmple_iff.mpr
        (projectiveLine.isAmple_twistingSheaf_of_pos k hpos))

/-- **Base Case 2 (`X = ℙ¹_k`, `d = 1`)**: over an arbitrary field `k`, for every twisting sheaf
`L = 𝒪(n)` with `n ≥ 1` (hence semi-ample), every effective Cartier divisor `I` on `ℙ¹_k`, and every
degree `q : ℕ`, the divisor-inclusion map on `H^q(ℙ¹_k, -)` in Kollár's injectivity theorem is
injective. -/
theorem kollar_injectivity_projectiveLine {n : ℤ} (hn : 1 ≤ n)
    (I : (projectiveLine k).IdealSheafData) (hI : I.IsEffectiveCartier) (q : ℕ) :
    let L : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ n, inferInstance⟩
    Function.Injective ((cohomologyFunctor (projectiveLine k) q).map
      (I.effectiveCartierTensorComplex ((canonicalSheaf k (projectiveLine k)).obj ⊗
        (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).f) := by
  intro L
  let F := (canonicalSheaf k (projectiveLine k)).obj ⊗
    (L.tensorProduct hI.toInvertibleSheaf.dual).obj
  have _ : F.IsLocallyFree :=
    isLocallyFree_tensor_invertibleObj (canonicalSheaf k (projectiveLine k)) _
  have _ : F.IsFiniteType :=
    isFiniteType_tensor_invertibleObj (canonicalSheaf k (projectiveLine k)) _
  match q with
  | 0 => exact injective_cohomologyMap_zero_effectiveCartierTensorComplex I F
  | 1 =>
    obtain ⟨eX₁⟩ :=
      nonempty_effectiveCartierTensorComplex_X₁_iso (canonicalSheaf k (projectiveLine k)) L hI
    obtain ⟨eCan⟩ := LineBundleClass.mk_eq_mk_iff.mp (canonicalClass_projectiveLine k)
    obtain ⟨eMul⟩ := nonempty_twistingSheaf_tensor_iso_p1 k (-2) n
    have hIso : (I.effectiveCartierTensorComplex F).X₁ ≅ Proj.twistingSheaf 𝒜₁ (-2 + n) :=
      eX₁ ≪≫ whiskerRightIso eCan L.obj ≪≫ eMul
    have _ : Subsingleton (Cohomology (I.effectiveCartierTensorComplex F).X₁ 1) :=
      (subsingleton_cohomology_congr hIso 1).mpr
        ((Pi.basisFun k (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
          (by simp; omega) Nat.one_pos)
    exact (injective_cohomologyFunctor_map_iff _ 1).mpr (Function.injective_of_subsingleton _)
  | q + 2 =>
    have _ : (canonicalSheaf k (projectiveLine k)).obj.IsQuasicoherent :=
      isQuasicoherent_invertibleObj _
    have _ : (L.tensorProduct hI.toInvertibleSheaf.dual).obj.IsQuasicoherent :=
      isQuasicoherent_invertibleObj _
    have _ : I.sheaf.IsQuasicoherent :=
      hI.toInvertibleSheaf_obj ▸ isQuasicoherent_invertibleObj hI.toInvertibleSheaf
    have _ : Subsingleton (Cohomology (I.effectiveCartierTensorComplex F).X₁ (q + 2)) := by
      rw [I.effectiveCartierTensorComplex_X₁]
      exact (Pi.basisFun k (Fin 2)).subsingleton_cohomology_proj_of_card_le (F ⊗ I.sheaf) (q + 2)
        (by simp)
    exact (injective_cohomologyFunctor_map_iff _ (q + 2)).mpr (Function.injective_of_subsingleton _)

end ProjectiveLineBaseCase

end BaseCases

/-! ### 4. Hypothesis-Sharpness Counterexamples on `ℙ¹_ℚ` -/

section SharpnessCounterexamples

local notation "𝒜ℚ" => TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)

/-- On `ℙ¹_ℚ`, there exists an effective Cartier divisor `I` of degree `1`, i.e., satisfying
`[I] = [𝒪(1)]⁻¹` in `Pic(ℙ¹_ℚ)`. -/
theorem exists_effectiveCartier_degree_one_projectiveLine_rat :
    ∃ (I : (projectiveLine ℚ).IdealSheafData) (hI : I.IsEffectiveCartier),
      LineBundleClass.mk hI.toInvertibleSheaf =
        (LineBundleClass.mk
          (⟨Proj.twistingSheaf 𝒜ℚ 1, inferInstance⟩ : InvertibleSheaf (projectiveLine ℚ)))⁻¹ := by
  let O1 : InvertibleSheaf (projectiveLine ℚ) := ⟨Proj.twistingSheaf 𝒜ℚ 1, inferInstance⟩
  have hfin : Module.finrank ℚ (Cohomology O1.obj 0) = 2 := by
    simpa [O1] using projectiveLine.finrank_cohomology_zero_twistingSheaf ℚ 1
  have _ : Nontrivial (Cohomology O1.obj 0) :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℚ (Cohomology O1.obj 0))
  have _ : Nontrivial Γ(O1.obj, ⊤) := (cohomologyZeroEquiv O1.obj).symm.toEquiv.nontrivial
  obtain ⟨s, hs⟩ := exists_ne (0 : Γ(O1.obj, ⊤))
  exact O1.exists_isEffectiveCartier_of_ne_zero s hs

/-- **Sharpness Counterexample 1 (dropping domination `D + E ~ m L`)**: on smooth projective
`ℙ¹_ℚ` (`d = 1`), the trivial line bundle `L = 𝒪_{ℙ¹_ℚ}` is semi-ample, and there exists an
effective Cartier divisor `I` of degree `1` (`[I] = [𝒪(1)]⁻¹`) such that `D` is not dominated by
any positive multiple of `L` and the map on `H^1` induced by
`(I.effectiveCartierTensorComplex (ω_{ℙ¹_ℚ} ⊗ (L ⊗ I^∨))).f` is **not** injective (mapping
`H^1(𝒪(-2)) ≅ ℚ ≠ 0` to `H^1(𝒪(-1)) = 0`). -/
theorem kollar_injectivity_sharpness_no_domination_projectiveLine_rat :
    let L : InvertibleSheaf (projectiveLine ℚ) :=
      TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial (projectiveLine ℚ)
    InvertibleSheaf.IsSemiample L ∧
      ∃ (I : (projectiveLine ℚ).IdealSheafData) (hI : I.IsEffectiveCartier),
        LineBundleClass.mk hI.toInvertibleSheaf =
          (LineBundleClass.mk
            (⟨Proj.twistingSheaf 𝒜ℚ 1, inferInstance⟩ : InvertibleSheaf (projectiveLine ℚ)))⁻¹ ∧
        (¬ ∃ (m : ℕ) (J : (projectiveLine ℚ).IdealSheafData) (hJ : J.IsEffectiveCartier),
          0 < m ∧
            LineBundleClass.mk hI.toInvertibleSheaf * LineBundleClass.mk hJ.toInvertibleSheaf =
              (LineBundleClass.mk L)⁻¹ ^ m) ∧
        ¬ Function.Injective ((cohomologyFunctor (projectiveLine ℚ) 1).map
          (I.effectiveCartierTensorComplex ((canonicalSheaf ℚ (projectiveLine ℚ)).obj ⊗
            (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).f) := by
  intro L
  refine ⟨InvertibleSheaf.isSemiample_trivial (projectiveLine ℚ), ?_⟩
  obtain ⟨I, hI, hIclass⟩ := exists_effectiveCartier_degree_one_projectiveLine_rat
  refine ⟨I, hI, hIclass, ?_, ?_⟩
  · rintro ⟨m, J, hJ, -, hdom⟩
    have hdegJ_inv :
        0 ≤ LineBundleClass.eulerDegree ℚ (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ := by
      rw [hJ.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth ℚ J default]
      exact Int.natCast_nonneg _
    have hdegJ : LineBundleClass.eulerDegree ℚ (LineBundleClass.mk hJ.toInvertibleSheaf) ≤ 0 := by
      have hinv := congrArg (projectiveLine.picardDegreeEquiv ℚ)
        (ofMul_inv (LineBundleClass.mk hJ.toInvertibleSheaf))
      simp only [map_neg, projectiveLine.picardDegreeEquiv_apply, toMul_ofMul] at hinv
      omega
    dsimp only [L] at hdom
    rw [hIclass, LineBundleClass.mk_trivial, inv_one, one_pow] at hdom
    have hdeg := congrArg (projectiveLine.picardDegreeEquiv ℚ) (congrArg Additive.ofMul hdom)
    rw [ofMul_mul, ofMul_inv, ofMul_one, map_add, map_neg, map_zero] at hdeg
    simp only [projectiveLine.picardDegreeEquiv_apply, toMul_ofMul,
      LineBundleClass.eulerDegree_mk, projectiveLine.eulerDegree_twistingSheaf] at hdeg
    rw [LineBundleClass.eulerDegree_mk] at hdegJ
    omega
  · intro hinj
    let F := (canonicalSheaf ℚ (projectiveLine ℚ)).obj ⊗
      (L.tensorProduct hI.toInvertibleSheaf.dual).obj
    have hX₂_mk : LineBundleClass.mk
        ((canonicalSheaf ℚ (projectiveLine ℚ)).tensorProduct
          (L.tensorProduct hI.toInvertibleSheaf.dual)) =
        LineBundleClass.mk
          (⟨Proj.twistingSheaf 𝒜ℚ (-1), inferInstance⟩ : InvertibleSheaf (projectiveLine ℚ)) :=
      mk_eq_mk_projectiveLine_of_picardDegree_eq (by
        simp only [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
          hIclass, inv_inv, L, LineBundleClass.mk_trivial, one_mul, mk_canonicalSheaf,
          canonicalClass_projectiveLine, ofMul_mul, map_add,
          projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, LineBundleClass.eulerDegree_mk,
          projectiveLine.eulerDegree_twistingSheaf]
        norm_num)
    obtain ⟨eF⟩ := LineBundleClass.mk_eq_mk_iff.mp hX₂_mk
    have hF_iso : (I.effectiveCartierTensorComplex F).X₂ ≅ Proj.twistingSheaf 𝒜ℚ (-1) :=
      eqToIso (I.effectiveCartierTensorComplex_X₂ F) ≪≫
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫ eF
    have hsubF : Subsingleton (Cohomology (I.effectiveCartierTensorComplex F).X₂ 1) :=
      (subsingleton_cohomology_congr hF_iso 1).mpr
        ((Pi.basisFun ℚ (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
          (by simp) Nat.one_pos)
    have hsubX₁ := subsingleton_of_injective_cohomologyMap _ 1 hinj hsubF
    obtain ⟨eX₁⟩ :=
      nonempty_effectiveCartierTensorComplex_X₁_iso (canonicalSheaf ℚ (projectiveLine ℚ)) L hI
    obtain ⟨eCan⟩ := LineBundleClass.mk_eq_mk_iff.mp (canonicalClass_projectiveLine ℚ)
    have hX₁_iso : (I.effectiveCartierTensorComplex F).X₁ ≅ Proj.twistingSheaf 𝒜ℚ (-2) :=
      eX₁ ≪≫
        whiskerLeftIso _ (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit _) ≪≫
        ρ_ _ ≪≫ eCan
    have _ : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜ℚ (-2)) 1) :=
      (subsingleton_cohomology_congr hX₁_iso 1).mp hsubX₁
    have hzero : Module.finrank ℚ (Cohomology (Proj.twistingSheaf 𝒜ℚ (-2)) 1) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hone : Module.finrank ℚ (Cohomology (Proj.twistingSheaf 𝒜ℚ (-2)) 1) = 1 :=
      (Pi.basisFun ℚ (Fin 2)).finrank_cohomology_top_twistingSheaf_canonical (n := 0)
        (Fintype.card_fin 2)
    omega

/-- On `ℙ¹_ℚ`, the negative twisting sheaf `𝒪(-1)` is **not** semi-ample. -/
theorem not_isSemiample_twistingSheaf_neg_one_projectiveLine_rat :
    ¬ InvertibleSheaf.IsSemiample
      (⟨Proj.twistingSheaf 𝒜ℚ (-1), inferInstance⟩ : InvertibleSheaf (projectiveLine ℚ)) := by
  rintro ⟨m, hm, hgg⟩
  let L : InvertibleSheaf (projectiveLine ℚ) := ⟨Proj.twistingSheaf 𝒜ℚ (-1), inferInstance⟩
  let Lm : InvertibleSheaf (projectiveLine ℚ) := ⟨Proj.twistingSheaf 𝒜ℚ (-(m : ℤ)), inferInstance⟩
  have hmk : LineBundleClass.mk (L.npow m) = LineBundleClass.mk Lm :=
    mk_eq_mk_projectiveLine_of_picardDegree_eq (by
      simp only [TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_npow, ofMul_pow, map_nsmul,
        projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, LineBundleClass.eulerDegree_mk,
        L, Lm, projectiveLine.eulerDegree_twistingSheaf]
      ring)
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  obtain ⟨s, hinf⟩ := TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff.mp
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff_of_iso e).mp hgg)
    (projectiveLine.infinity ℚ)
  have hs0 : s = 0 :=
    TauCeti.SymmetricAlgebra.twistingSheaf_top_eq_zero_of_neg (by omega)
      (Pi.basisFun ℚ (Fin 2)) s
  rw [hs0, Scheme.Modules.nonvanishingLocus_zero] at hinf
  exact hinf

/-- **Sharpness Counterexample 2 (dropping semi-ampleness of `L`)**: on smooth projective
`ℙ¹_ℚ` (`d = 1`), `L = 𝒪(-1)` is **not** semi-ample, and for a degree-`1` effective Cartier divisor
`I` (`[I] = [𝒪(1)]⁻¹`), the map on `H^1` induced by
`(I.effectiveCartierTensorComplex (ω_{ℙ¹_ℚ} ⊗ (L ⊗ I^∨))).f` is **not** injective (mapping
`H^1(𝒪(-3)) ≅ ℚ²` into `H^1(𝒪(-2)) ≅ ℚ`). -/
theorem kollar_injectivity_sharpness_not_semiample_projectiveLine_rat :
    let L : InvertibleSheaf (projectiveLine ℚ) := ⟨Proj.twistingSheaf 𝒜ℚ (-1), inferInstance⟩
    ¬ InvertibleSheaf.IsSemiample L ∧
      ∃ (I : (projectiveLine ℚ).IdealSheafData) (hI : I.IsEffectiveCartier),
        LineBundleClass.mk hI.toInvertibleSheaf =
          (LineBundleClass.mk
            (⟨Proj.twistingSheaf 𝒜ℚ 1, inferInstance⟩ : InvertibleSheaf (projectiveLine ℚ)))⁻¹ ∧
        ¬ Function.Injective ((cohomologyFunctor (projectiveLine ℚ) 1).map
          (I.effectiveCartierTensorComplex ((canonicalSheaf ℚ (projectiveLine ℚ)).obj ⊗
            (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).f) := by
  intro L
  refine ⟨not_isSemiample_twistingSheaf_neg_one_projectiveLine_rat, ?_⟩
  obtain ⟨I, hI, hIclass⟩ := exists_effectiveCartier_degree_one_projectiveLine_rat
  refine ⟨I, hI, hIclass, fun hinj ↦ ?_⟩
  let F := (canonicalSheaf ℚ (projectiveLine ℚ)).obj ⊗
    (L.tensorProduct hI.toInvertibleSheaf.dual).obj
  have hX₂_mk : LineBundleClass.mk
      ((canonicalSheaf ℚ (projectiveLine ℚ)).tensorProduct
        (L.tensorProduct hI.toInvertibleSheaf.dual)) =
      LineBundleClass.mk
        (⟨Proj.twistingSheaf 𝒜ℚ (-2), inferInstance⟩ : InvertibleSheaf (projectiveLine ℚ)) :=
    mk_eq_mk_projectiveLine_of_picardDegree_eq (by
      simp only [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
        hIclass, inv_inv, mk_canonicalSheaf, canonicalClass_projectiveLine, ofMul_mul, map_add,
        projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, LineBundleClass.eulerDegree_mk,
        L, projectiveLine.eulerDegree_twistingSheaf]
      norm_num)
  obtain ⟨eF⟩ := LineBundleClass.mk_eq_mk_iff.mp hX₂_mk
  have hF_iso : (I.effectiveCartierTensorComplex F).X₂ ≅ Proj.twistingSheaf 𝒜ℚ (-2) :=
    eqToIso (I.effectiveCartierTensorComplex_X₂ F) ≪≫
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫ eF
  have _ : FiniteDimensional ℚ (Cohomology (Proj.twistingSheaf 𝒜ℚ (-2)) 1) :=
    (Pi.basisFun ℚ (Fin 2)).finite_cohomology_twistingSheaf (-2) 1
  have _ : FiniteDimensional ℚ (Cohomology (I.effectiveCartierTensorComplex F).X₂ 1) :=
    Module.Finite.equiv (Scheme.Modules.cohomologyBaseLinearEquivOfIso ℚ hF_iso.symm 1)
  have hle := finrank_le_of_injective_cohomologyMap ℚ _ 1 hinj
  obtain ⟨eX₁⟩ :=
    nonempty_effectiveCartierTensorComplex_X₁_iso (canonicalSheaf ℚ (projectiveLine ℚ)) L hI
  obtain ⟨eCan⟩ := LineBundleClass.mk_eq_mk_iff.mp (canonicalClass_projectiveLine ℚ)
  obtain ⟨eMul⟩ := nonempty_twistingSheaf_tensor_iso_p1 ℚ (-2) (-1)
  have hX₁_iso : (I.effectiveCartierTensorComplex F).X₁ ≅ Proj.twistingSheaf 𝒜ℚ (-3) :=
    eX₁ ≪≫ whiskerRightIso eCan L.obj ≪≫ eMul
  have hrkX₁ : Module.finrank ℚ (Cohomology (I.effectiveCartierTensorComplex F).X₁ 1) = 2 := by
    rw [(Scheme.Modules.cohomologyBaseLinearEquivOfIso ℚ hX₁_iso 1).finrank_eq]
    simpa using (Pi.basisFun ℚ (Fin 2)).finrank_cohomology_top_twistingSheaf_eq_choose
      (n := 0) (m := -3) (Fintype.card_fin 2) (by omega)
  have hrkF : Module.finrank ℚ (Cohomology (I.effectiveCartierTensorComplex F).X₂ 1) = 1 := by
    rw [(Scheme.Modules.cohomologyBaseLinearEquivOfIso ℚ hF_iso 1).finrank_eq]
    exact (Pi.basisFun ℚ (Fin 2)).finrank_cohomology_top_twistingSheaf_canonical (n := 0)
      (Fintype.card_fin 2)
  change Module.finrank ℚ (Cohomology (I.effectiveCartierTensorComplex F).X₁ 1) ≤
    Module.finrank ℚ (Cohomology (I.effectiveCartierTensorComplex F).X₂ 1) at hle
  omega

end SharpnessCounterexamples

/-! ### 5. Kollár's Injectivity Theorem -/

section KollarInjectivityTheorem

/-- **Kollár's Injectivity Theorem** (Kollár 1986, *Higher direct images of dualizing sheaves. I*,
Ann. of Math. (2) 123(1), 11–42, Theorem 2.2; Esnault–Viehweg 1992, *Lectures on Vanishing
Theorems*, Theorem 5.1): let `k` be a field of characteristic zero, `X` a smooth projective
`k`-scheme of relative dimension `d`, `L` a semi-ample invertible sheaf on `X`, and `I` the ideal
sheaf of an effective Cartier divisor `D ⊆ X` dominated by a positive multiple of `L` (`D + E ~ m L`
for some `m > 0` and effective Cartier divisor `E` with ideal sheaf `J`). Then for every `q : ℕ`,
the sheaf inclusion `(ω_{X/k} ⊗ (L ⊗ I^∨)) ⊗ I ⟶ ω_{X/k} ⊗ (L ⊗ I^∨)` induces an injective map on
cohomology `H^q(X, ω_{X/k} ⊗ L) ↪ H^q(X, ω_{X/k} ⊗ L(D))`. -/
theorem kollar_injectivity (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (L : InvertibleSheaf X) (hL : InvertibleSheaf.IsSemiample L)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (hDom : ∃ (m : ℕ) (J : X.IdealSheafData) (hJ : J.IsEffectiveCartier),
      0 < m ∧
        LineBundleClass.mk hI.toInvertibleSheaf * LineBundleClass.mk hJ.toInvertibleSheaf =
          (LineBundleClass.mk L)⁻¹ ^ m)
    (q : ℕ) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Function.Injective
      ((cohomologyFunctor X q).map
        (I.effectiveCartierTensorComplex
          ((canonicalSheaf k X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).f) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  exact _root_.AlgebraicGeometry.Kollar.kollar_injectivity_of_complex_univ k L
    (InvertibleSheaf.isSemiample_iff.mp hL)
    I hI hDom q fun Y instOver instSm instProj M hM D hD m hm hEq ↦
      @_root_.AlgebraicGeometry.Kollar.kollar_injectivity_complex d Y instOver instSm instProj
        M hM D hD m hm hEq q

end KollarInjectivityTheorem

/-! ### 6. Linear-System Specializations, Extension Surjectivity, and Vanishing Transfer -/

section KollarInjectivityCorollaries

variable (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
  [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]

/-- **Specializations of Kollár's injectivity theorem**: on a smooth projective `k`-scheme `X` of
relative dimension `d` in characteristic zero, for any invertible sheaf `L`, effective Cartier
divisor `I`, and degree `q : ℕ`, the inclusion map
`H^q(X, ω_{X/k} ⊗ L) → H^q(X, ω_{X/k} ⊗ L(D))` is injective under each of the following conditions:
1. `L` is semi-ample and `D ∈ |m L|` (`[I] = [L^{⊗ m}]⁻¹`, `m > 0`);
2. `L` is semi-ample and `s D + E ~ m L` (`[I]^s * [J] = [L]⁻¹ ^ m`, `s, m > 0`);
3. `L` is ample and dominated by a positive multiple (`D + E ~ m L`), or unconditionally when `X`
   is integral;
4. `L` is globally generated and dominated by a positive multiple (`D + E ~ m L`). -/
theorem kollar_injectivity_specializations (L : InvertibleSheaf X)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier) (q : ℕ) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    (InvertibleSheaf.IsSemiample L → ∀ m : ℕ, 0 < m →
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk (L.npow m))⁻¹ →
      Function.Injective ((cohomologyFunctor X q).map (I.effectiveCartierTensorComplex
        ((canonicalSheaf k X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).f)) ∧
    (InvertibleSheaf.IsSemiample L → ∀ (s m : ℕ), 0 < s → 0 < m → ∀ (J : X.IdealSheafData)
      (hJ : J.IsEffectiveCartier),
      LineBundleClass.mk hI.toInvertibleSheaf ^ s * LineBundleClass.mk hJ.toInvertibleSheaf =
        (LineBundleClass.mk L)⁻¹ ^ m →
      Function.Injective ((cohomologyFunctor X q).map (I.effectiveCartierTensorComplex
        ((canonicalSheaf k X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).f)) ∧
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.IsAmple L →
      ((∃ (m : ℕ) (J : X.IdealSheafData) (hJ : J.IsEffectiveCartier),
        0 < m ∧
          LineBundleClass.mk hI.toInvertibleSheaf * LineBundleClass.mk hJ.toInvertibleSheaf =
            (LineBundleClass.mk L)⁻¹ ^ m) →
        Function.Injective ((cohomologyFunctor X q).map (I.effectiveCartierTensorComplex
          ((canonicalSheaf k X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).f)) ∧
      (IsIntegral X →
        Function.Injective ((cohomologyFunctor X q).map (I.effectiveCartierTensorComplex
          ((canonicalSheaf k X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).f))) ∧
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGloballyGenerated L →
      (∃ (m : ℕ) (J : X.IdealSheafData) (hJ : J.IsEffectiveCartier),
        0 < m ∧
          LineBundleClass.mk hI.toInvertibleSheaf * LineBundleClass.mk hJ.toInvertibleSheaf =
            (LineBundleClass.mk L)⁻¹ ^ m) →
      Function.Injective ((cohomologyFunctor X q).map (I.effectiveCartierTensorComplex
        ((canonicalSheaf k X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).f)) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  refine ⟨fun hL m hm hEq ↦ ?_, fun hL s m hs hm J hJ hDom ↦ ?_,
    fun hL ↦ ⟨fun hDom ↦ kollar_injectivity k X d L (InvertibleSheaf.IsAmple.isSemiample hL)
        I hI hDom q,
      fun hInt ↦ have _ : IsIntegral X := hInt
        kollar_injectivity k X d L (InvertibleSheaf.IsAmple.isSemiample hL) I hI
          (exists_domination_of_isAmple_of_isIntegral hL hI) q⟩,
    fun hL hDom ↦ kollar_injectivity k X d L
      (InvertibleSheaf.IsGloballyGenerated.isSemiample hL) I hI hDom q⟩
  · refine kollar_injectivity k X d L hL I hI ⟨m, ⊤, Scheme.IdealSheafData.isEffectiveCartier_top X,
      hm, ?_⟩ q
    rw [LineBundleClass.mk_toInvertibleSheaf_top, mul_one, hEq,
      TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_npow, inv_pow]
  · refine kollar_injectivity k X d L hL I hI ⟨m, I ^ (s - 1) * J,
      TauCeti.isEffectiveCartier_mul (TauCeti.isEffectiveCartier_pow hI (s - 1)) hJ, hm, ?_⟩ q
    rw [LineBundleClass.mk_toInvertibleSheaf_mul (TauCeti.isEffectiveCartier_pow hI (s - 1)) hJ,
      LineBundleClass.mk_toInvertibleSheaf_pow hI (s - 1),
      ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hs, hDom]

/-- **All-degree cohomology and global-section extension surjectivity along `D`**: under the
hypotheses of Kollár's injectivity theorem, the restriction map
`H^q(X, ω_{X/k} ⊗ L(D)) → H^q(X, (ω_{X/k} ⊗ L(D))|_D)` is surjective for every `q : ℕ` (including
`q = 0`), and every global section of `(ω_{X/k} ⊗ L(D))|_D` lifts to `Γ(X, ω_{X/k} ⊗ L(D))`. -/
theorem kollar_extension_surjective (L : InvertibleSheaf X) (hL : InvertibleSheaf.IsSemiample L)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (hDom : ∃ (m : ℕ) (J : X.IdealSheafData) (hJ : J.IsEffectiveCartier),
      0 < m ∧
        LineBundleClass.mk hI.toInvertibleSheaf * LineBundleClass.mk hJ.toInvertibleSheaf =
          (LineBundleClass.mk L)⁻¹ ^ m) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    (∀ q : ℕ, Function.Surjective ((cohomologyFunctor X q).map (I.effectiveCartierTensorComplex
      ((canonicalSheaf k X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).g)) ∧
    Function.Surjective ⇑((I.effectiveCartierTensorComplex
      ((canonicalSheaf k X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).g.app ⊤) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let F := (canonicalSheaf k X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj
  have _ : F.IsLocallyFree := isLocallyFree_tensor_invertibleObj (canonicalSheaf k X) _
  have _ : F.IsFiniteType := isFiniteType_tensor_invertibleObj (canonicalSheaf k X) _
  exact ⟨fun q ↦ (injective_cohomologyMap_succ_effectiveCartierTensorComplex_iff I F q).mp
      (kollar_injectivity k X d L hL I hI hDom (q + 1)),
    (surjective_globalSections_effectiveCartierTensorComplex_iff I F).mpr
      (kollar_injectivity k X d L hL I hI hDom 1)⟩

/-- **Cohomological vanishing transfer and dimension bound**: under the hypotheses of Kollár's
injectivity theorem, for every `q : ℕ`:
1. if `H^q(X, ω_{X/k} ⊗ L(D)) = 0`, then `H^q(X, ω_{X/k} ⊗ L) = 0`;
2. `dim_k H^q(X, ω_{X/k} ⊗ L) ≤ dim_k H^q(X, ω_{X/k} ⊗ L(D))`. -/
theorem kollar_vanishing_and_finrank_le (L : InvertibleSheaf X) (hL : InvertibleSheaf.IsSemiample L)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (hDom : ∃ (m : ℕ) (J : X.IdealSheafData) (hJ : J.IsEffectiveCartier),
      0 < m ∧
        LineBundleClass.mk hI.toInvertibleSheaf * LineBundleClass.mk hJ.toInvertibleSheaf =
          (LineBundleClass.mk L)⁻¹ ^ m)
    (q : ℕ) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    (Subsingleton (Cohomology
        ((canonicalSheaf k X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj) q) →
      Subsingleton (Cohomology ((canonicalSheaf k X).obj ⊗ L.obj) q)) ∧
    Module.finrank k (Cohomology ((canonicalSheaf k X).obj ⊗ L.obj) q) ≤
      Module.finrank k (Cohomology
        ((canonicalSheaf k X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj) q) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let F := (canonicalSheaf k X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj
  have hInj := kollar_injectivity k X d L hL I hI hDom q
  obtain ⟨eX₁⟩ := nonempty_effectiveCartierTensorComplex_X₁_iso (canonicalSheaf k X) L hI
  refine ⟨fun hVan ↦ ?_, ?_⟩
  · have hVanX₂ : Subsingleton (Cohomology (I.effectiveCartierTensorComplex F).X₂ q) := by
      rw [I.effectiveCartierTensorComplex_X₂]; exact hVan
    exact (subsingleton_cohomology_congr eX₁ q).mp
      (subsingleton_of_injective_cohomologyMap _ q hInj hVanX₂)
  · have _ : FiniteDimensional k (Cohomology
        ((canonicalSheaf k X).tensorProduct (L.tensorProduct hI.toInvertibleSheaf.dual)).obj q) :=
      Scheme.Modules.finiteDimensional_cohomology_invertibleSheaf_of_isProper
        ((canonicalSheaf k X).tensorProduct (L.tensorProduct hI.toInvertibleSheaf.dual)) q
    have hFin : FiniteDimensional k (Cohomology F q) :=
      Module.Finite.equiv (Scheme.Modules.cohomologyBaseLinearEquivOfIso k
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso (canonicalSheaf k X)
          (L.tensorProduct hI.toInvertibleSheaf.dual)) q)
    have _ : FiniteDimensional k (Cohomology (I.effectiveCartierTensorComplex F).X₂ q) := by
      rw [I.effectiveCartierTensorComplex_X₂]; exact hFin
    have hle := finrank_le_of_injective_cohomologyMap k _ q hInj
    rw [(Scheme.Modules.cohomologyBaseLinearEquivOfIso k eX₁ q).finrank_eq,
      I.effectiveCartierTensorComplex_X₂] at hle
    exact hle

end KollarInjectivityCorollaries

end AlgebraicGeometry.Cohomology

end PaperLib
