/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomCompare
public import PaperLib.Topology.VectorBundle.AssociatedBundle
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.VectorBundle.FiniteRank.Biproduct
public import TauCeti.Topology.VectorBundle.FiniteRank.Pullback
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.RestrictScalars

import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
import TauCeti.AlgebraicTopology.Cohomology.Local.Cross
import TauCeti.AlgebraicTopology.Cohomology.Local.Linear
import TauCeti.Topology.VectorBundle.Orientation.Whitney
import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv

/-!
# Mod-`ℓ` Complex Top Chern Classes, Whitney Splitting, and Character Line Bundles

This module constructs mod-`ℓ` top Chern / Euler classes for finite-rank complex vector bundles
(`TauCeti.FiniteRankBundleCore ℂ B`) and finite-dimensional complex group representations via
`TauCeti.VectorBundleOrientation.thomClassOfModel` and `eulerClass_thomClassOfModel_prod`,
establishing all properties required for Quillen's (1972) Chern-class construction on
`GL_N(𝔽_q)` without needing `ℂP^∞` or splitting-principle machinery:

1. **Mod-`ℓ` Top Chern Class on `FiniteRankBundleCore ℂ B`**:
   - Inductive local model classes `modLModelClass ℓ n` on `(Fin n → ℂ, (Fin n → ℂ) \ {0})` built
     from a generator of `H²(Fin 1 → ℂ, (Fin 1 → ℂ) \ {0}; ZMod ℓ)` via `complZeroPairCross`.
   - `modLTopChernRing ℓ A : (TopCat.of B).SingularCohomologyRing (ZMod ℓ)` in degree `2 * A.rank`:
     isomorphism invariance (`modLTopChernRing_eq_of_iso`), pullback naturality
     (`modLTopChernRing_pullback`), trivial-bundle vanishing (`modLTopChernRing_trivial_of_pos`),
     and rank-1 Whitney product formula
     `modLTopChernRing ℓ (whitneySum A L) = modLTopChernRing ℓ A * modLTopChernRing ℓ L`.
2. **Representation Top Chern Classes in `CohomologyRing (ZMod ℓ) G`**:
   - `repTopChern ℓ G ρ : CohomologyRing (ZMod ℓ) G` via `associatedFiniteRankBundle` and
     `classifyingSpaceCohomologyRingEquiv`.
   - Conjugation/isomorphism invariance, functoriality under arbitrary group homomorphisms,
     trivial-representation vanishing, and splitting for direct sums of characters.
3. **Character Line Bundles, Nonvanishing, and Primitivity**:
   - Explicit primitive character `primitiveCyclicChar n : CyclicGrp n →* ℂˣ`.
   - Direct `K(ℤ, 1)` quotient-covering proof (`(EC_n × ℂ) / ℤ ≃ L_{χ_n} \ {0}`) that
     `repTopChern ℓ (CyclicGrp n) (Bundle.characterRep (primitiveCyclicChar n)) ≠ 0` whenever
     `ℓ ∣ n`, giving a unit `repChernUnit ℓ n : (ZMod ℓ)ˣ` with
     `repTopChern ℓ (CyclicGrp n) (Bundle.characterRep (primitiveCyclicChar n)) =
       (repChernUnit ℓ n : ZMod ℓ) • cyclicRingX ℓ n`.
   - Direct inhomogeneous 2-cocycle proof that `cyclicRingX ℓ n` is primitive under multiplication
     `C_n × C_n →* C_n`, yielding exact additivity
     `repTopChern ℓ G (Bundle.characterRep (χ₁ * χ₂)) =
       repTopChern ℓ G (Bundle.characterRep χ₁) + repTopChern ℓ G (Bundle.characterRep χ₂)`
     for all characters factoring through `primitiveCyclicChar n`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies **76**,
  Princeton Univ. Press, 1974, §§9–10, §14.
* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–7.
-/

public noncomputable section

open Bundle CategoryTheory Limits MonoidalCategory Module Set Topology TauCeti
  VectorBundleOrientation
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Local Model Classes and Mod-`ℓ` Complex Top Chern Classes -/

section ModelAndBundle

/-- Coefficient object `ModuleCat.of (ZMod ℓ) (ZMod ℓ)`. -/
abbrev modLObj (ℓ : ℕ) : ModuleCat.{0} (ZMod ℓ) := ModuleCat.of (ZMod ℓ) (ZMod ℓ)

/-- Unit pairing `𝟙_ ⟶ 𝟙_ ⊗ 𝟙_` on `ModuleCat.{0} (ZMod ℓ)`. -/
private abbrev modLUnitInv (ℓ : ℕ) : modLObj ℓ ⟶ modLObj ℓ ⊗ modLObj ℓ :=
  (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).inv

/-- Multiplication pairing `𝟙_ ⊗ 𝟙_ ⟶ 𝟙_` on `ModuleCat.{0} (ZMod ℓ)`. -/
private abbrev modLUnitHom (ℓ : ℕ) : modLObj ℓ ⊗ modLObj ℓ ⟶ modLObj ℓ :=
  (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).hom

private lemma finrank_real_fin_complex (n : ℕ) : finrank ℝ (Fin n → ℂ) = 2 * n := by
  rw [finrank_real_eq_two_mul_finrank_complex, Module.finrank_fin_fun]

/-- Chosen generator of `H²(Fin 1 → ℂ, (Fin 1 → ℂ) \ {0}; ZMod ℓ)`. -/
def modLModelClassOne (ℓ : ℕ) :
    (TopPair.ofSubset (X := TopCat.of (Fin 1 → ℂ)) ({0}ᶜ : Set (Fin 1 → ℂ))).singularCohomology
      (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (finrank ℝ (Fin 1 → ℂ)) :=
  Classical.choose
    (exists_span_singularCohomology_complSingleton_eq_top (k := ZMod ℓ)
      (OpenPartialHomeomorph.refl (Fin 1 → ℂ)) (mem_univ (0 : Fin 1 → ℂ)))

private lemma span_modLModelClassOne_eq_top (ℓ : ℕ) :
    Submodule.span (ZMod ℓ) {modLModelClassOne ℓ} = ⊤ :=
  Classical.choose_spec
    (exists_span_singularCohomology_complSingleton_eq_top (k := ZMod ℓ)
      (OpenPartialHomeomorph.refl (Fin 1 → ℂ)) (mem_univ (0 : Fin 1 → ℂ)))

theorem modLModelClassOne_ne_zero (ℓ : ℕ) [Fact ℓ.Prime] :
    modLModelClassOne ℓ ≠ 0 := by
  intro h0
  have htop := span_modLModelClassOne_eq_top ℓ
  rw [h0, Submodule.span_zero_singleton] at htop
  have hzero : ∀ x : (TopPair.ofSubset (X := TopCat.of (Fin 1 → ℂ))
      ({0}ᶜ : Set (Fin 1 → ℂ))).singularCohomology
      (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (finrank ℝ (Fin 1 → ℂ)), x = 0 := fun x ↦ by
    have hx : x ∈ (⊥ : Submodule (ZMod ℓ) _) := htop ▸ Submodule.mem_top
    simpa using hx
  let e := singularCohomologyComplSingletonFinrankEquivSelf (k := ZMod ℓ) (N := modLObj ℓ)
    (OpenPartialHomeomorph.refl (Fin 1 → ℂ)) (mem_univ (0 : Fin 1 → ℂ))
  have h10 : (1 : ZMod ℓ) = 0 := by
    have h : e.symm (1 : ZMod ℓ) = e.symm (0 : ZMod ℓ) := (hzero _).trans (hzero _).symm
    exact e.symm.injective h
  exact one_ne_zero h10

private abbrev castPairCohom {P : TopPair.{0}} (ℓ : ℕ) {a b : ℕ} (h : a = b)
    (x : P.singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) a) :
    P.singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) b :=
  h ▸ x

private abbrev castSpaceCohom {X : TopCat.{0}} (ℓ : ℕ) {a b : ℕ} (h : a = b)
    (x : X.singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) a) :
    X.singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) b :=
  h ▸ x

private def cleRestrictScalars {M₁ M₂ : Type}
    [TopologicalSpace M₁] [AddCommMonoid M₁] [Module ℝ M₁] [Module ℂ M₁] [IsScalarTower ℝ ℂ M₁]
    [TopologicalSpace M₂] [AddCommMonoid M₂] [Module ℝ M₂] [Module ℂ M₂] [IsScalarTower ℝ ℂ M₂]
    (e : M₁ ≃L[ℂ] M₂) : M₁ ≃L[ℝ] M₂ :=
  { e.toLinearEquiv.restrictScalars ℝ with
    continuous_toFun := e.continuous_toFun
    continuous_invFun := e.continuous_invFun }

/-- Inductive local model classes on `(Fin n → ℂ, (Fin n → ℂ) \ {0})` built via
`complZeroPairCross` and `TauCeti.splitCoords`. -/
private def modLModelClass (ℓ : ℕ) :
    ∀ n : ℕ, (TopPair.ofSubset (X := TopCat.of (Fin n → ℂ))
      ({0}ᶜ : Set (Fin n → ℂ))).singularCohomology
      (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (finrank ℝ (Fin n → ℂ))
  | 0 => 0
  | 1 => modLModelClassOne ℓ
  | n + 2 =>
    have hdim : finrank ℝ ((Fin (n + 1) → ℂ) × (Fin 1 → ℂ)) = finrank ℝ (Fin (n + 2) → ℂ) := by
      rw [Module.finrank_prod, finrank_real_fin_complex, finrank_real_fin_complex,
        finrank_real_fin_complex]; ring
    TopPair.singularCohomologyMap
      (cleRestrictScalars (TauCeti.splitCoords (𝕜 := ℂ) (n + 1) 1)).complZeroPairIso.hom
      (finrank ℝ (Fin (n + 2) → ℂ))
      (castPairCohom ℓ hdim
        (complZeroPairCross (ZMod ℓ) (Fin (n + 1) → ℂ) (Fin 1 → ℂ)
          (modLUnitInv ℓ) (modLUnitHom ℓ)
          (finrank ℝ (Fin (n + 1) → ℂ)) (finrank ℝ (Fin 1 → ℂ))
          (finrank ℝ ((Fin (n + 1) → ℂ) × (Fin 1 → ℂ))) Module.finrank_prod.symm
          (modLModelClass ℓ (n + 1)) (modLModelClassOne ℓ)))

private lemma modLModelClass_succ_succ (ℓ n : ℕ) :
    modLModelClass ℓ (n + 2) =
      TopPair.singularCohomologyMap
        (cleRestrictScalars (TauCeti.splitCoords (𝕜 := ℂ) (n + 1) 1)).complZeroPairIso.hom
        (finrank ℝ (Fin (n + 2) → ℂ))
        (castPairCohom ℓ (by rw [Module.finrank_prod, finrank_real_fin_complex,
            finrank_real_fin_complex, finrank_real_fin_complex]; ring)
          (complZeroPairCross (ZMod ℓ) (Fin (n + 1) → ℂ) (Fin 1 → ℂ)
            (modLUnitInv ℓ) (modLUnitHom ℓ)
            (finrank ℝ (Fin (n + 1) → ℂ)) (finrank ℝ (Fin 1 → ℂ))
            (finrank ℝ ((Fin (n + 1) → ℂ) × (Fin 1 → ℂ))) Module.finrank_prod.symm
            (modLModelClass ℓ (n + 1)) (modLModelClassOne ℓ))) := rfl

private lemma singularCohomologyMap_complexEquiv_self {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℂ F] (ℓ d : ℕ) (T : F ≃L[ℂ] F)
    (c : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
      (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) d) :
    TopPair.singularCohomologyMap (cleRestrictScalars T).complZeroPairIso.hom d c = c := by
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  have hdet_pos : 0 < ((cleRestrictScalars T : F ≃L[ℝ] F) : F →L[ℝ] F).det := by
    have hmap : Orientation.map (Fin (2 * finrank ℂ F))
        (cleRestrictScalars T).toLinearEquiv (complexOrientation F) = complexOrientation F := by
      have h0 := T.toLinearEquiv.map_complexOrientation
      simp only [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply] at h0
      exact h0
    have hcard : Fintype.card (Fin (2 * finrank ℂ F)) = finrank ℝ F := by
      rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]
    exact (Orientation.map_eq_iff_det_pos (complexOrientation F)
      (cleRestrictScalars T).toLinearEquiv hcard).1 hmap
  rw [ContinuousLinearEquiv.complZeroPairIso_hom]
  have hact := singularCohomologyMap_continuousLinearMap_compl_zero (k := ZMod ℓ)
    (modLObj ℓ) (modLObj ℓ) ((cleRestrictScalars T : F ≃L[ℝ] F) : F →L[ℝ] F)
    (cleRestrictScalars T).mapsTo_compl_zero d
  have hval := ConcreteCategory.congr_hom hact c
  rw [sign_pos hdet_pos, SignType.coe_one, one_zsmul] at hval
  exact hval

/-- Any complex-linear fibrewise isomorphism `φ : ∀ b', E' b' ≃L[ℂ] E (g b')` between complex
vector bundles with the same model fibre `F` pulls back `thomClassOfModel` to `thomClassOfModel`
for any local model class `c`. -/
private theorem singularCohomologyMap_thomPairMapOfFiberwise_complex {B B' : Type}
    [TopologicalSpace B] [TopologicalSpace B']
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℂ F] [FiniteDimensional ℝ F]
    {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {E' : B' → Type} [TopologicalSpace (TotalSpace F E')] [∀ b, AddCommGroup (E' b)]
    [∀ b, Module ℝ (E' b)] [∀ b, Module ℂ (E' b)] [∀ b, IsScalarTower ℝ ℂ (E' b)]
    [∀ b, TopologicalSpace (E' b)] [FiberBundle F E'] [VectorBundle ℂ F E']
    (ℓ : ℕ) {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℂ] E (g b')}
    (hφ : Continuous fun v : TotalSpace F E' ↦
      TotalSpace.mk' F (g v.proj) (cleRestrictScalars (φ v.proj) v.2))
    (c : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
      (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (finrank ℝ F))
    (hι : Fintype.card (Fin (2 * finrank ℂ F)) = finrank ℝ F) :
    let _ : VectorBundle ℝ F E := VectorBundle.restrictScalars ℝ ℂ F E
    let _ : VectorBundle ℝ F E' := VectorBundle.restrictScalars ℝ ℂ F E'
    TopPair.singularCohomologyMap
        (thomPairMapOfFiberwise (φ := fun b' ↦ cleRestrictScalars (φ b')) hφ) (finrank ℝ F)
        ((VectorBundleOrientation.complex F E).thomClassOfModel hι (complexOrientation F) c) =
      (VectorBundleOrientation.complex F E').thomClassOfModel hι (complexOrientation F) c := by
  let _ : VectorBundle ℝ F E := VectorBundle.restrictScalars ℝ ℂ F E
  let _ : VectorBundle ℝ F E' := VectorBundle.restrictScalars ℝ ℂ F E'
  refine VectorBundleOrientation.eq_thomClassOfModel_of_forall_exists
    (VectorBundleOrientation.complex F E') hι (complexOrientation F) c fun b' ↦ ?_
  let e' := trivializationAt F E' b'
  let e := trivializationAt F E (g b')
  have hb' : b' ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' b'
  have hb : g b' ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (g b')
  have : e'.IsLinear ℝ := Trivialization.isLinear_restrictScalars ℝ ℂ e'
  have : e.IsLinear ℝ := Trivialization.isLinear_restrictScalars ℝ ℂ e
  refine ⟨e', inferInstance, hb', c, Or.inl ⟨?_, rfl⟩, ?_⟩
  · exact VectorBundleOrientation.mapOrientation_complex F E' e' hb'
  · rw [← TopPair.singularCohomologyMap_comp_apply,
      fiberThomPairMap_comp_thomPairMapOfFiberwise hφ b',
      TopPair.singularCohomologyMap_comp_apply,
      singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq
        (VectorBundleOrientation.complex F E) e hb
        (VectorBundleOrientation.mapOrientation_complex F E e hb)]
    let Tℂ : F ≃L[ℂ] F :=
      (e'.continuousLinearEquivAt ℂ b' hb').symm.trans
        ((φ b').trans (e.continuousLinearEquivAt ℂ (g b') hb))
    have hcomp : (cleRestrictScalars (φ b')).trans (e.continuousLinearEquivAt ℝ (g b') hb) =
        (e'.continuousLinearEquivAt ℝ b' hb').trans (cleRestrictScalars Tℂ) := by
      ext v
      change (e.continuousLinearEquivAt ℂ (g b') hb) ((φ b') v) =
        (e.continuousLinearEquivAt ℂ (g b') hb)
          ((φ b') ((e'.continuousLinearEquivAt ℂ b' hb').symm
            ((e'.continuousLinearEquivAt ℂ b' hb') v)))
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [← TopPair.singularCohomologyMap_comp_apply, ← Iso.trans_hom,
      ← ContinuousLinearEquiv.complZeroPairIso_trans, hcomp,
      ContinuousLinearEquiv.complZeroPairIso_trans, Iso.trans_hom,
      TopPair.singularCohomologyMap_comp_apply,
      singularCohomologyMap_complexEquiv_self ℓ (finrank ℝ F) Tℂ c]

/-- Complex-linear fibrewise isomorphism between bundles with possibly different model fibres
`F'` and `F` connected by `eF : F' ≃L[ℂ] F` pulls back `thomClassOfModel` normalized by `c` to
`thomClassOfModel` normalized by `eF^* c`. -/
private theorem singularCohomologyMap_thomPairMapOfFiberwise_complex_equiv {B B' : Type}
    [TopologicalSpace B] [TopologicalSpace B']
    {F F' : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℂ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F'] [IsScalarTower ℝ ℂ F']
    [FiniteDimensional ℂ F'] [FiniteDimensional ℝ F']
    (eF : F' ≃L[ℂ] F)
    {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    {E' : B' → Type} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommGroup (E' b)]
    [∀ b, Module ℝ (E' b)] [∀ b, Module ℂ (E' b)] [∀ b, IsScalarTower ℝ ℂ (E' b)]
    [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℂ F' E']
    (ℓ : ℕ) {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℂ] E (g b')}
    (hφ : Continuous fun v : TotalSpace F' E' ↦
      TotalSpace.mk' F (g v.proj) (cleRestrictScalars (φ v.proj) v.2))
    (c : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
      (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (finrank ℝ F))
    (hdim : finrank ℝ F = finrank ℝ F')
    (hι : Fintype.card (Fin (2 * finrank ℂ F)) = finrank ℝ F)
    (hι' : Fintype.card (Fin (2 * finrank ℂ F')) = finrank ℝ F') :
    let _ : VectorBundle ℝ F E := VectorBundle.restrictScalars ℝ ℂ F E
    let _ : VectorBundle ℝ F' E' := VectorBundle.restrictScalars ℝ ℂ F' E'
    TopPair.singularCohomologyMap
        (thomPairMapOfFiberwise (φ := fun b' ↦ cleRestrictScalars (φ b')) hφ) (finrank ℝ F')
        (castPairCohom ℓ hdim
          ((VectorBundleOrientation.complex F E).thomClassOfModel hι (complexOrientation F) c)) =
      (VectorBundleOrientation.complex F' E').thomClassOfModel hι' (complexOrientation F')
        (TopPair.singularCohomologyMap (cleRestrictScalars eF).complZeroPairIso.hom
          (finrank ℝ F') (castPairCohom ℓ hdim c)) := by
  let _ : VectorBundle ℝ F E := VectorBundle.restrictScalars ℝ ℂ F E
  let _ : VectorBundle ℝ F' E' := VectorBundle.restrictScalars ℝ ℂ F' E'
  refine VectorBundleOrientation.eq_thomClassOfModel_of_forall_exists
    (VectorBundleOrientation.complex F' E') hι' (complexOrientation F') _ fun b' ↦ ?_
  let e' := trivializationAt F' E' b'
  let e := trivializationAt F E (g b')
  have hb' : b' ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' b'
  have hb : g b' ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (g b')
  have : e'.IsLinear ℝ := Trivialization.isLinear_restrictScalars ℝ ℂ e'
  have : e.IsLinear ℝ := Trivialization.isLinear_restrictScalars ℝ ℂ e
  refine ⟨e', inferInstance, hb', _, Or.inl ⟨?_, rfl⟩, ?_⟩
  · exact VectorBundleOrientation.mapOrientation_complex F' E' e' hb'
  · have hcast_map : ∀ {P Q : TopPair.{0}} (f : P ⟶ Q) (n m : ℕ) (hnm : n = m)
        (x : Q.singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) n),
        TopPair.singularCohomologyMap f m (castPairCohom ℓ hnm x) =
          castPairCohom ℓ hnm (TopPair.singularCohomologyMap f n x) := by
      rintro P Q f n _ rfl x; rfl
    rw [← TopPair.singularCohomologyMap_comp_apply,
      fiberThomPairMap_comp_thomPairMapOfFiberwise hφ b',
      TopPair.singularCohomologyMap_comp_apply, hcast_map,
      singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq
        (VectorBundleOrientation.complex F E) e hb
        (VectorBundleOrientation.mapOrientation_complex F E e hb),
      ← hcast_map]
    let Tℂ : F ≃L[ℂ] F :=
      eF.symm.trans ((e'.continuousLinearEquivAt ℂ b' hb').symm.trans
        ((φ b').trans (e.continuousLinearEquivAt ℂ (g b') hb)))
    have hcomp : (cleRestrictScalars (φ b')).trans (e.continuousLinearEquivAt ℝ (g b') hb) =
        ((e'.continuousLinearEquivAt ℝ b' hb').trans (cleRestrictScalars eF)).trans
          (cleRestrictScalars Tℂ) := by
      ext v
      change (e.continuousLinearEquivAt ℂ (g b') hb) ((φ b') v) =
        (e.continuousLinearEquivAt ℂ (g b') hb)
          ((φ b') ((e'.continuousLinearEquivAt ℂ b' hb').symm
            (eF.symm (eF ((e'.continuousLinearEquivAt ℂ b' hb') v)))))
      rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [← TopPair.singularCohomologyMap_comp_apply, ← Iso.trans_hom,
      ← ContinuousLinearEquiv.complZeroPairIso_trans, hcomp,
      ContinuousLinearEquiv.complZeroPairIso_trans, ContinuousLinearEquiv.complZeroPairIso_trans,
      Iso.trans_hom, Iso.trans_hom,
      TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply,
      singularCohomologyMap_complexEquiv_self ℓ (finrank ℝ F') Tℂ (castPairCohom ℓ hdim c)]

/-- Degree-`2 * A.rank` mod-`ℓ` top Chern class of a point-indexed complex bundle core
`A : FiniteRankBundleCore ℂ B`. -/
def modLTopChern {B : Type} [TopologicalSpace B] (ℓ : ℕ) :
    (A : FiniteRankBundleCore ℂ B) →
      (TopCat.of B).singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (2 * A.rank)
  | ⟨0, _, _⟩ => (TopCat.of B).singularCohomologyOne (ZMod ℓ)
  | ⟨n + 1, c, _⟩ =>
    let : VectorBundle ℝ (Fin (n + 1) → ℂ) c.Fiber :=
      VectorBundle.restrictScalars ℝ ℂ (Fin (n + 1) → ℂ) c.Fiber
    have hι : Fintype.card (Fin (2 * finrank ℂ (Fin (n + 1) → ℂ))) =
        finrank ℝ (Fin (n + 1) → ℂ) := by
      rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]
    castSpaceCohom ℓ (finrank_real_fin_complex (n + 1))
      (TauCeti.eulerClass (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (Fin (n + 1) → ℂ) c.Fiber
        (finrank ℝ (Fin (n + 1) → ℂ))
        ((VectorBundleOrientation.complex (Fin (n + 1) → ℂ) c.Fiber).thomClassOfModel
          hι (complexOrientation (Fin (n + 1) → ℂ)) (modLModelClass ℓ (n + 1))))

/-- Homogeneous mod-`ℓ` top Chern class in `(TopCat.of B).SingularCohomologyRing (ZMod ℓ)`. -/
def modLTopChernRing {B : Type} [TopologicalSpace B] (ℓ : ℕ) (A : FiniteRankBundleCore ℂ B) :
    (TopCat.of B).SingularCohomologyRing (ZMod ℓ) :=
  DirectSum.of _ (2 * A.rank) (modLTopChern ℓ A)

/-- For a rank-`1` complex bundle core, vanishing of `modLTopChern ℓ` is equivalent to vanishing of
the Euler class of its complex-oriented Thom class in degree `finrank ℝ (Fin 1 → ℂ)`. -/
theorem modLTopChern_rank_one_eq_zero_iff {B : Type} [TopologicalSpace B] (ℓ : ℕ)
    (c : VectorBundleCore ℂ B (Fin 1 → ℂ) B) (hc : ∀ x, c.indexAt x = x) :
    modLTopChern ℓ ⟨1, c, hc⟩ = 0 ↔
      let _ : VectorBundle ℝ (Fin 1 → ℂ) c.Fiber :=
        VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) c.Fiber
      TauCeti.eulerClass (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (Fin 1 → ℂ) c.Fiber
        (finrank ℝ (Fin 1 → ℂ))
        ((VectorBundleOrientation.complex (Fin 1 → ℂ) c.Fiber).thomClassOfModel
          (by rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex])
          (complexOrientation (Fin 1 → ℂ)) (modLModelClassOne ℓ)) = 0 := by
  have hcast : ∀ (a b : ℕ) (hab : a = b)
      (u : (TopCat.of B).singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) a),
      castSpaceCohom ℓ hab u = 0 ↔ u = 0 := by
    rintro _ _ rfl _; exact Iff.rfl
  exact hcast _ _ (finrank_real_fin_complex 1) _

theorem modLTopChernRing_rank_zero {B : Type} [TopologicalSpace B] (ℓ : ℕ)
    (A : FiniteRankBundleCore ℂ B) (h0 : A.rank = 0) :
    modLTopChernRing ℓ A = 1 := by
  rcases A with ⟨r, c, hc⟩
  dsimp only at h0
  subst h0
  exact (TopCat.singularCohomologyRing_one (TopCat.of B) (ZMod ℓ)).symm

private lemma modLTopChern_eq_of_fiberwise {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    (ℓ : ℕ) (A : FiniteRankBundleCore ℂ B) (A' : FiniteRankBundleCore ℂ B')
    (hr : A'.rank = A.rank) (g : C(B', B))
    (φ : ∀ b', A'.core.Fiber b' ≃L[ℂ] A.core.Fiber (g b'))
    (hφ : Continuous fun v : A'.core.TotalSpace ↦
      TotalSpace.mk' (Fin A.rank → ℂ) (E := A.core.Fiber) (g v.proj)
        (cleRestrictScalars (φ v.proj) v.2)) :
    modLTopChernRing ℓ A' =
      TopCat.singularCohomologyRingMap (ZMod ℓ) (TopCat.ofHom g) (modLTopChernRing ℓ A) := by
  rcases A with ⟨r, c, hc⟩
  rcases A' with ⟨r', c', hc'⟩
  dsimp only at hr
  subst hr
  cases r' with
  | zero =>
    rw [modLTopChernRing_rank_zero ℓ ⟨0, c', hc'⟩ rfl,
      modLTopChernRing_rank_zero ℓ ⟨0, c, hc⟩ rfl, map_one]
  | succ n =>
    unfold modLTopChernRing
    rw [TopCat.singularCohomologyRingMap_of]
    congr 1
    have : VectorBundle ℝ (Fin (n + 1) → ℂ) c.Fiber :=
      VectorBundle.restrictScalars ℝ ℂ (Fin (n + 1) → ℂ) c.Fiber
    have : VectorBundle ℝ (Fin (n + 1) → ℂ) c'.Fiber :=
      VectorBundle.restrictScalars ℝ ℂ (Fin (n + 1) → ℂ) c'.Fiber
    have : FiniteDimensional ℝ (Fin (n + 1) → ℂ) := Module.Finite.trans ℂ (Fin (n + 1) → ℂ)
    have hι : Fintype.card (Fin (2 * finrank ℂ (Fin (n + 1) → ℂ))) =
        finrank ℝ (Fin (n + 1) → ℂ) := by
      rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]
    unfold modLTopChern; dsimp only
    have hthom := singularCohomologyMap_thomPairMapOfFiberwise_complex
      (E := c.Fiber) (E' := c'.Fiber) ℓ hφ (modLModelClass ℓ (n + 1)) hι
    have heul := ConcreteCategory.congr_hom
      (TauCeti.eulerClass_thomPairMapOfFiberwise (R := modLObj ℓ) (k := ZMod ℓ) (M := modLObj ℓ)
        (E := c.Fiber) (E' := c'.Fiber) (φ := fun b' ↦ cleRestrictScalars (φ b')) hφ
        (finrank ℝ (Fin (n + 1) → ℂ)))
      ((VectorBundleOrientation.complex (Fin (n + 1) → ℂ) c.Fiber).thomClassOfModel
        hι (complexOrientation (Fin (n + 1) → ℂ)) (modLModelClass ℓ (n + 1)))
    simp only [ConcreteCategory.comp_apply] at heul
    rw [hthom] at heul
    have hcast : ∀ (a b : ℕ) (hab : a = b)
        (x : (TopCat.of B).singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) a),
        castSpaceCohom ℓ hab (TopCat.singularCohomologyMap (TopCat.ofHom g) a x) =
          TopCat.singularCohomologyMap (TopCat.ofHom g) b (castSpaceCohom ℓ hab x) := by
      rintro _ _ rfl _; rfl
    rw [heul, hcast]

/-- **Isomorphism Invariance**: isomorphic `FiniteRankBundleCore ℂ B` bundles over a nonempty base
have equal mod-`ℓ` top Chern classes in `SingularCohomologyRing (ZMod ℓ)`. -/
theorem modLTopChernRing_eq_of_iso {B : Type} [TopologicalSpace B] [Nonempty B] (ℓ : ℕ)
    {A D : FiniteRankBundleCore ℂ B} (e : A ≅ D) :
    modLTopChernRing ℓ A = modLTopChernRing ℓ D := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have hr : A.rank = D.rank := by
    have hinv_hom : (e.inv.fiberMap b₀).comp (e.hom.fiberMap b₀) =
        ContinuousLinearMap.id ℂ (Fin A.rank → ℂ) := by
      have h := congrArg (fun f : A ⟶ A ↦ f.fiberMap b₀) e.hom_inv_id
      rwa [FiniteRankBundleCore.fiberMap_comp, FiniteRankBundleCore.fiberMap_id] at h
    have hhom_inv : (e.hom.fiberMap b₀).comp (e.inv.fiberMap b₀) =
        ContinuousLinearMap.id ℂ (Fin D.rank → ℂ) := by
      have h := congrArg (fun f : D ⟶ D ↦ f.fiberMap b₀) e.inv_hom_id
      rwa [FiniteRankBundleCore.fiberMap_comp, FiniteRankBundleCore.fiberMap_id] at h
    let φ₀ : (Fin A.rank → ℂ) ≃ₗ[ℂ] (Fin D.rank → ℂ) :=
      LinearEquiv.ofLinearMap (e.hom.fiberMap b₀).toLinearMap (e.inv.fiberMap b₀).toLinearMap
        (congrArg ContinuousLinearMap.toLinearMap hhom_inv)
        (congrArg ContinuousLinearMap.toLinearMap hinv_hom)
    simpa [Module.finrank_fin_fun] using φ₀.finrank_eq
  rcases A with ⟨rA, cA, hcA⟩
  rcases D with ⟨rD, cD, hcD⟩
  dsimp only at hr
  subst hr
  let φ : ∀ b : B, cA.Fiber b ≃L[ℂ] cD.Fiber b := fun b ↦
    ContinuousLinearEquiv.equivOfInverse (e.hom.fiberMap b) (e.inv.fiberMap b)
      (fun v ↦ by
        have h := congrArg (fun f : FiniteRankBundleCore.mk rA cA hcA ⟶ _ ↦ f.fiberMap b v)
          e.hom_inv_id
        rw [FiniteRankBundleCore.fiberMap_comp, FiniteRankBundleCore.fiberMap_id] at h
        exact h)
      (fun v ↦ by
        have h := congrArg (fun f : FiniteRankBundleCore.mk rA cD hcD ⟶ _ ↦ f.fiberMap b v)
          e.inv_hom_id
        rw [FiniteRankBundleCore.fiberMap_comp, FiniteRankBundleCore.fiberMap_id] at h
        exact h)
  have hcont : Continuous fun v : cA.TotalSpace ↦
      TotalSpace.mk' (Fin rA → ℂ) (E := cD.Fiber) v.proj (cleRestrictScalars (φ v.proj) v.2) :=
    e.hom.continuous_totalSpaceMap.congr fun v ↦ by
      rw [VectorBundleCore.CoordinateHom.totalSpaceMap_def]; rfl
  have h := modLTopChern_eq_of_fiberwise ℓ ⟨rA, cD, hcD⟩ ⟨rA, cA, hcA⟩ rfl
    (ContinuousMap.id B) φ hcont
  simpa [TopCat.singularCohomologyRingMap_id] using h

/-- **Pullback Naturality**: `modLTopChernRing ℓ (A.pullback f) = f^* (modLTopChernRing ℓ A)`. -/
theorem modLTopChernRing_pullback {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    (ℓ : ℕ) (A : FiniteRankBundleCore ℂ B) (f : C(B', B)) :
    modLTopChernRing ℓ (A.pullback f) =
      TopCat.singularCohomologyRingMap (ZMod ℓ) (TopCat.ofHom f) (modLTopChernRing ℓ A) :=
  modLTopChern_eq_of_fiberwise ℓ A (A.pullback f) rfl f
    (fun _ ↦ ContinuousLinearEquiv.refl ℂ (Fin A.rank → ℂ))
    ((A.continuous_pullbackLift f).congr fun v ↦ by
      exact TotalSpace.ext (FiniteRankBundleCore.pullbackLift_proj A f v)
        (heq_of_eq (FiniteRankBundleCore.pullbackLift_snd A f v)))

private lemma modLTopChern_eq_zero_of_section {B : Type} [TopologicalSpace B] (ℓ m : ℕ)
    (c : VectorBundleCore ℂ B (Fin (m + 1) → ℂ) B) (hc : ∀ x, c.indexAt x = x)
    (s : B → Fin (m + 1) → ℂ)
    (hsec : Continuous fun b : B ↦ TotalSpace.mk' (Fin (m + 1) → ℂ) (E := c.Fiber) b (s b))
    (hne : ∀ b : B, (s b : c.Fiber b) ≠ 0) :
    modLTopChern ℓ ⟨m + 1, c, hc⟩ = 0 := by
  have : VectorBundle ℝ (Fin (m + 1) → ℂ) c.Fiber :=
    VectorBundle.restrictScalars ℝ ℂ (Fin (m + 1) → ℂ) c.Fiber
  have h0 := TauCeti.eulerClass_eq_zero_of_forall_ne_zero (R := modLObj ℓ) (k := ZMod ℓ)
    (M := modLObj ℓ) (Fin (m + 1) → ℂ) c.Fiber hsec hne (finrank ℝ (Fin (m + 1) → ℂ))
  have hι : Fintype.card (Fin (2 * finrank ℂ (Fin (m + 1) → ℂ))) =
      finrank ℝ (Fin (m + 1) → ℂ) := by
    rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]
  have hev := ConcreteCategory.congr_hom h0
    ((VectorBundleOrientation.complex (Fin (m + 1) → ℂ) c.Fiber).thomClassOfModel hι
      (complexOrientation (Fin (m + 1) → ℂ)) (modLModelClass ℓ (m + 1)))
  unfold modLTopChern
  change castSpaceCohom ℓ _ _ = 0
  rw [hev]
  have hcast0 : ∀ (a b : ℕ) (hab : a = b),
      castSpaceCohom ℓ hab (0 : (TopCat.of B).singularCohomology (modLObj ℓ) (ZMod ℓ)
        (modLObj ℓ) a) = 0 := by
    rintro _ _ rfl; rfl
  exact hcast0 _ _ _

/-- **Trivial Bundle Vanishing**: every trivial complex bundle of positive rank has zero mod-`ℓ`
top Chern class. -/
theorem modLTopChernRing_trivial_of_pos {B : Type} [TopologicalSpace B] (ℓ : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    modLTopChernRing ℓ (FiniteRankBundleCore.trivial ℂ B n) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold modLTopChernRing
  have hz : modLTopChern ℓ (FiniteRankBundleCore.trivial ℂ B (m + 1)) = 0 :=
    modLTopChern_eq_zero_of_section ℓ m (FiniteRankBundleCore.trivial ℂ B (m + 1)).core
      (FiniteRankBundleCore.trivial ℂ B (m + 1)).indexAt_eq (fun _ _ ↦ (1 : ℂ))
      ((FiniteRankBundleCore.continuous_trivial_iff
        (f := fun b : B ↦ TotalSpace.mk' (Fin (m + 1) → ℂ)
          (E := (FiniteRankBundleCore.trivial ℂ B (m + 1)).core.Fiber) b
          (fun _ : Fin (m + 1) ↦ (1 : ℂ)))).2 ⟨continuous_id, continuous_const⟩)
      (fun _ h ↦ one_ne_zero (congrFun h 0))
  rw [hz, map_zero]

/-- **Whitney Product Formula (Line Bundle Summand)**: for any bundle `A` and any rank-`1` bundle
`L` over a nonempty base `B`,
`modLTopChernRing ℓ (whitneySum A L) = modLTopChernRing ℓ A * modLTopChernRing ℓ L`. -/
theorem modLTopChernRing_whitneySum_rank_one {B : Type} [TopologicalSpace B] [Nonempty B] (ℓ : ℕ)
    (A L : FiniteRankBundleCore ℂ B) (hL : L.rank = 1) :
    modLTopChernRing ℓ (FiniteRankBundleCore.whitneySum A L) =
      modLTopChernRing ℓ A * modLTopChernRing ℓ L := by
  rcases L with ⟨rL, cL, hcL⟩
  dsimp only at hL
  subst hL
  set L : FiniteRankBundleCore ℂ B := ⟨1, cL, hcL⟩
  rcases A with ⟨rA, cA, hcA⟩
  cases rA with
  | zero =>
    set A : FiniteRankBundleCore ℂ B := ⟨0, cA, hcA⟩
    rw [modLTopChernRing_rank_zero ℓ A rfl, one_mul]
    let e0 : FiniteRankBundleCore.whitneySum A L ≅ L :=
      { hom := FiniteRankBundleCore.whitneySnd A L
        inv := FiniteRankBundleCore.whitneyInr A L
        hom_inv_id := FiniteRankBundleCore.whitneySum_hom_ext'
          (FiniteRankBundleCore.hom_ext fun _ ↦ ContinuousLinearMap.ext fun v ↦ by
            have hv : v = 0 := Subsingleton.elim (α := Fin 0 → ℂ) v 0
            rw [hv, map_zero, map_zero]) (by simp)
        inv_hom_id := FiniteRankBundleCore.whitneyInr_snd A L }
    exact modLTopChernRing_eq_of_iso ℓ e0
  | succ m =>
    set A : FiniteRankBundleCore ℂ B := ⟨m + 1, cA, hcA⟩
    let F₁ := Fin (m + 1) → ℂ
    let F₂ := Fin 1 → ℂ
    let F := Fin (m + 2) → ℂ
    let cW : VectorBundleCore ℂ B F B := (FiniteRankBundleCore.whitneySum A L).core
    have : VectorBundle ℝ F₁ A.core.Fiber := VectorBundle.restrictScalars ℝ ℂ F₁ A.core.Fiber
    have : VectorBundle ℝ F₂ L.core.Fiber := VectorBundle.restrictScalars ℝ ℂ F₂ L.core.Fiber
    have : VectorBundle ℝ F cW.Fiber := VectorBundle.restrictScalars ℝ ℂ F cW.Fiber
    have : VectorBundle ℝ (F₁ × F₂) (A.core.Fiber ×ᵇ L.core.Fiber) :=
      VectorBundle.restrictScalars ℝ ℂ (F₁ × F₂) (A.core.Fiber ×ᵇ L.core.Fiber)
    have : FiniteDimensional ℝ F₁ := Module.Finite.trans ℂ F₁
    have : FiniteDimensional ℝ F₂ := Module.Finite.trans ℂ F₂
    have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
    have : FiniteDimensional ℝ (F₁ × F₂) := Module.Finite.trans ℂ (F₁ × F₂)
    have hm1 : finrank ℝ F₁ = 2 * (m + 1) := finrank_real_fin_complex (m + 1)
    have hm2 : finrank ℝ F₂ = 2 * 1 := finrank_real_fin_complex 1
    have hmf : finrank ℝ F = 2 * (m + 2) := finrank_real_fin_complex (m + 2)
    have hprod_dim : finrank ℝ (F₁ × F₂) = finrank ℝ F := by
      rw [Module.finrank_prod, hm1, hm2, hmf]; ring
    have _hι1 : Fintype.card (Fin (2 * finrank ℂ F₁)) = finrank ℝ F₁ := by
      rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]
    have _hι2 : Fintype.card (Fin (2 * finrank ℂ F₂)) = finrank ℝ F₂ := by
      rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]
    have hιf : Fintype.card (Fin (2 * finrank ℂ F)) = finrank ℝ F := by
      rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]
    have hιp : Fintype.card (Fin (2 * finrank ℂ (F₁ × F₂))) = finrank ℝ (F₁ × F₂) := by
      rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]
    let g₁ := modLModelClass ℓ (m + 1)
    let g₂ := modLModelClassOne ℓ
    let gP := complZeroPairCross (ZMod ℓ) F₁ F₂ (modLUnitInv ℓ) (modLUnitHom ℓ)
      (finrank ℝ F₁) (finrank ℝ F₂) (finrank ℝ (F₁ × F₂)) Module.finrank_prod.symm g₁ g₂
    -- Step 1: Identify `thomClassOfModel` for `prod` vs `complex` orientation on `E₁ ×ᵇ E₂`.
    have hthom_prod :
        ((VectorBundleOrientation.complex F₁ A.core.Fiber).prod
          (VectorBundleOrientation.complex F₂ L.core.Fiber)
          finrank_real_eq_two_mul_finrank_complex
          finrank_real_eq_two_mul_finrank_complex).thomClassOfModel
          (by rw [Fintype.card_fin, Module.finrank_prod, finrank_real_eq_two_mul_finrank_complex,
            finrank_real_eq_two_mul_finrank_complex])
          ((complexOrientation F₁).prod (complexOrientation F₂)
            finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex) gP =
        (VectorBundleOrientation.complex (F₁ × F₂) (A.core.Fiber ×ᵇ L.core.Fiber)).thomClassOfModel
          hιp (complexOrientation (F₁ × F₂)) gP := by
      refine VectorBundleOrientation.eq_thomClassOfModel_of_forall_exists
        (VectorBundleOrientation.complex (F₁ × F₂) (A.core.Fiber ×ᵇ L.core.Fiber))
        hιp (complexOrientation (F₁ × F₂)) gP fun b ↦ ?_
      let e₁ := trivializationAt F₁ A.core.Fiber b
      let e₂ := trivializationAt F₂ L.core.Fiber b
      have hb₁ : b ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
      have hb₂ : b ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
      have : e₁.IsLinear ℝ := Trivialization.isLinear_restrictScalars ℝ ℂ e₁
      have : e₂.IsLinear ℝ := Trivialization.isLinear_restrictScalars ℝ ℂ e₂
      have hb : b ∈ (e₁.prod e₂).baseSet := ⟨hb₁, hb₂⟩
      have hread_c : (e₁.prod e₂).mapOrientation _ hb
          (VectorBundleOrientation.complex (F₁ × F₂) (A.core.Fiber ×ᵇ L.core.Fiber) b) =
          complexOrientation (F₁ × F₂) := by
        have h := VectorBundleOrientation.prod_complex (F₁ := F₁) (F₂ := F₂)
          (E₁ := A.core.Fiber) (E₂ := L.core.Fiber) b
        have hmap := Trivialization.mapOrientation_prod e₁ e₂ hb₁ hb₂
          (VectorBundleOrientation.complex F₁ A.core.Fiber b)
          (VectorBundleOrientation.complex F₂ L.core.Fiber b)
          finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex
        have hpo : (complexOrientation F₁).prod (complexOrientation F₂)
            finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex =
            Orientation.reindex ℝ (F₁ × F₂) (finCongr (by rw [Module.finrank_prod]; ring))
              (complexOrientation (F₁ × F₂)) :=
          prod_complexOrientation
        rw [VectorBundleOrientation.mapOrientation_complex F₁ A.core.Fiber e₁ hb₁,
          VectorBundleOrientation.mapOrientation_complex F₂ L.core.Fiber e₂ hb₂,
          ← VectorBundleOrientation.prod_apply
            (hm := finrank_real_eq_two_mul_finrank_complex)
            (hn := finrank_real_eq_two_mul_finrank_complex),
          h, Trivialization.mapOrientation_apply, Orientation.map_reindex, hpo] at hmap
        have hfr : 2 * finrank ℂ (F₁ × F₂) = 2 * finrank ℂ F₁ + 2 * finrank ℂ F₂ := by
          rw [Module.finrank_prod]; ring
        have hinj : Function.Injective (Orientation.reindex ℝ (F₁ × F₂) (finCongr hfr)) := by
          intro x y hxy
          have := congrArg (Orientation.reindex ℝ (F₁ × F₂) (finCongr hfr).symm) hxy
          simpa [← Orientation.reindex_trans] using this
        exact hinj (by simpa [Trivialization.mapOrientation_apply] using hmap)
      have hread_p : (e₁.prod e₂).mapOrientation _ hb
          (((VectorBundleOrientation.complex F₁ A.core.Fiber).prod
            (VectorBundleOrientation.complex F₂ L.core.Fiber)
            finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex) b) =
          (complexOrientation F₁).prod (complexOrientation F₂)
            finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex := by
        rw [VectorBundleOrientation.prod_apply, Trivialization.mapOrientation_prod e₁ e₂ hb₁ hb₂
            _ _ finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex,
          VectorBundleOrientation.mapOrientation_complex F₁ A.core.Fiber e₁ hb₁,
          VectorBundleOrientation.mapOrientation_complex F₂ L.core.Fiber e₂ hb₂]
      refine ⟨e₁.prod e₂, inferInstance, hb, gP, Or.inl ⟨hread_c, rfl⟩, ?_⟩
      exact singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq
        _ (e₁.prod e₂) hb hread_p
    -- Step 2: Pull back from `A.core.Fiber ×ᵇ L.core.Fiber` to `cW.Fiber` via
    -- `whitneySumFiberEquiv A L`.
    have : ∀ b : B, IsScalarTower ℝ ℂ ((FiniteRankBundleCore.whitneySum A L).core.Fiber b) :=
      fun _ ↦ inferInstanceAs (IsScalarTower ℝ ℂ F)
    have hcont : Continuous fun v : cW.TotalSpace ↦
        TotalSpace.mk' (F₁ × F₂) (E := A.core.Fiber ×ᵇ L.core.Fiber) v.proj
          (cleRestrictScalars (FiniteRankBundleCore.whitneySumFiberEquiv A L v.proj) v.2) :=
      (FiniteRankBundleCore.whitneySumTotalSpaceHomeomorph A L).continuous.congr fun v ↦ by
        rw [FiniteRankBundleCore.whitneySumTotalSpaceHomeomorph_apply]; rfl
    have hthom_w := singularCohomologyMap_thomPairMapOfFiberwise_complex_equiv
      (E := A.core.Fiber ×ᵇ L.core.Fiber) (E' := cW.Fiber)
      (TauCeti.splitCoords (𝕜 := ℂ) (m + 1) 1) ℓ (g := ContinuousMap.id B)
      (φ := FiniteRankBundleCore.whitneySumFiberEquiv A L) hcont gP hprod_dim hιp hιf
    let φR : ∀ b : B, cW.Fiber b ≃L[ℝ] A.core.Fiber b × L.core.Fiber b :=
      fun b ↦ cleRestrictScalars (M₁ := cW.Fiber b) (M₂ := A.core.Fiber b × L.core.Fiber b)
        (FiniteRankBundleCore.whitneySumFiberEquiv A L b)
    have heul_w := ConcreteCategory.congr_hom
      (TauCeti.eulerClass_thomPairMapOfFiberwise_id (R := modLObj ℓ) (k := ZMod ℓ) (M := modLObj ℓ)
        (E := A.core.Fiber ×ᵇ L.core.Fiber) (E' := cW.Fiber) (φ := φR) hcont (finrank ℝ F))
      (castPairCohom ℓ hprod_dim ((VectorBundleOrientation.complex (F₁ × F₂)
        (A.core.Fiber ×ᵇ L.core.Fiber)).thomClassOfModel hιp (complexOrientation (F₁ × F₂)) gP))
    simp only [ConcreteCategory.comp_apply] at heul_w
    have heul_w' := (congrArg (TauCeti.eulerClass (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) F cW.Fiber
      (finrank ℝ F)) hthom_w).symm.trans heul_w
    -- Step 3: Apply `eulerClass_thomClassOfModel_prod`!
    have hwhit := VectorBundleOrientation.eulerClass_thomClassOfModel_prod
      (VectorBundleOrientation.complex F₁ A.core.Fiber)
      (VectorBundleOrientation.complex F₂ L.core.Fiber)
      finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex
      (complexOrientation F₁) (complexOrientation F₂)
      (modLUnitInv ℓ) (modLUnitHom ℓ) g₁ g₂
    rw [hthom_prod] at hwhit
    -- Step 4: Match in `SingularCohomologyRing (ZMod ℓ)`.
    unfold modLTopChernRing
    rw [TopCat.singularCohomologyRing_of_mul_of]
    have hdeg_eq : 2 * A.rank + 2 * L.rank = 2 * (FiniteRankBundleCore.whitneySum A L).rank := by
      change 2 * (m + 1) + 2 * 1 = 2 * ((m + 1) + 1); ring
    have hof_eq : ∀ (a b : ℕ) (hab : a = b)
        (x : (TopCat.of B).singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) a)
        (y : (TopCat.of B).singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) b),
        castSpaceCohom ℓ hab x = y →
          DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology (modLObj ℓ) (ZMod ℓ)
            (modLObj ℓ) n : Type)) a x =
          DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology (modLObj ℓ) (ZMod ℓ)
            (modLObj ℓ) n : Type)) b y := by
      rintro _ _ rfl _ _ rfl; rfl
    refine (hof_eq _ _ hdeg_eq _ _ ?_).symm
    unfold modLTopChern
    dsimp only [A, L]
    change castSpaceCohom ℓ hdeg_eq ((TopCat.of B).singularCup (ZMod ℓ) (modLUnitInv ℓ)
        (modLUnitHom ℓ) (2 * (m + 1)) (2 * 1) (2 * (m + 1) + 2 * 1) rfl
        (castSpaceCohom ℓ hm1 _) (castSpaceCohom ℓ hm2 _)) =
      castSpaceCohom ℓ hmf (TauCeti.eulerClass (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) F
        cW.Fiber (finrank ℝ F)
        ((VectorBundleOrientation.complex F cW.Fiber).thomClassOfModel hιf (complexOrientation F)
          (modLModelClass ℓ (m + 2))))
    rw [modLModelClass_succ_succ]
    change _ = castSpaceCohom ℓ hmf (TauCeti.eulerClass (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) F
        cW.Fiber (finrank ℝ F) _)
    rw [heul_w']
    have heul_cast : ∀ (a b : ℕ) (hab : a = b)
        (x : (thomPair (F₁ × F₂) (A.core.Fiber ×ᵇ L.core.Fiber)).singularCohomology
          (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) a),
        TauCeti.eulerClass (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (F₁ × F₂)
          (A.core.Fiber ×ᵇ L.core.Fiber) b (castPairCohom ℓ hab x) =
        castSpaceCohom ℓ hab (TauCeti.eulerClass (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (F₁ × F₂)
          (A.core.Fiber ×ᵇ L.core.Fiber) a x) := by
      rintro _ _ rfl _; rfl
    rw [heul_cast _ _ hprod_dim, hwhit]
    have hcup_cast : ∀ (p₁ p₂ q₁ q₂ n₁ n₂ : ℕ)
        (hp : p₁ = p₂) (hq : q₁ = q₂) (hn : n₁ = n₂)
        (h1 : p₁ + q₁ = n₁) (h2 : p₂ + q₂ = n₂)
        (u : (TopCat.of B).singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) p₁)
        (v : (TopCat.of B).singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) q₁),
        (TopCat.of B).singularCup (ZMod ℓ) (modLUnitInv ℓ) (modLUnitHom ℓ) p₂ q₂ n₂ h2
          (castSpaceCohom ℓ hp u) (castSpaceCohom ℓ hq v) =
        castSpaceCohom ℓ hn ((TopCat.of B).singularCup (ZMod ℓ) (modLUnitInv ℓ) (modLUnitHom ℓ)
          p₁ q₁ n₁ h1 u v) := by
      rintro _ _ _ _ _ _ rfl rfl rfl _ _ _ _; rfl
    rw [hcup_cast (finrank ℝ F₁) (2 * (m + 1)) (finrank ℝ F₂) (2 * 1)
      (finrank ℝ (F₁ × F₂)) (2 * (m + 1) + 2 * 1) hm1 hm2
      (by rw [Module.finrank_prod, hm1, hm2]) Module.finrank_prod.symm rfl]
    have htr : ∀ (a b c : ℕ) (h1 : a = b) (h2 : b = c)
        (x : (TopCat.of B).singularCohomology (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) a),
        castSpaceCohom ℓ h2 (castSpaceCohom ℓ h1 x) = castSpaceCohom ℓ (h1.trans h2) x := by
      rintro _ _ _ rfl rfl _; rfl
    rw [htr, htr]
    rfl

end ModelAndBundle

/-! ### 2. Representation Top Chern Classes in `CohomologyRing (ZMod ℓ) G` -/

section RepTopChern

/-- **Mod-`ℓ` Top Chern Class of a Complex Representation** `ρ : G →* GL_n(ℂ)` in
`CohomologyRing (ZMod ℓ) G`, defined via the associated bundle on `BG` and the ring equivalence
`classifyingSpaceCohomologyRingEquiv`. -/
def repTopChern (ℓ : ℕ) (G : Type) [Group G] {n : ℕ}
    (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ) :
    groupCohomology.CohomologyRing (ZMod ℓ) G :=
  classifyingSpaceCohomologyRingEquiv (ZMod ℓ) G
    (modLTopChernRing ℓ
      ((isQuotientCoveringMap_classifyingSpaceProj G).associatedFiniteRankBundle ρ))

theorem repTopChern_eq_zero_iff (ℓ : ℕ) (G : Type) [Group G] {n : ℕ}
    (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ) :
    repTopChern ℓ G ρ = 0 ↔
      modLTopChern ℓ
        ((isQuotientCoveringMap_classifyingSpaceProj G).associatedFiniteRankBundle ρ) = 0 := by
  unfold repTopChern modLTopChernRing
  constructor
  · intro hz
    have hz' := (classifyingSpaceCohomologyRingEquiv (ZMod ℓ) G).injective
      (hz.trans (map_zero _).symm)
    have hcomp := congrArg
      (fun z : (TopCat.of (classifyingSpace G)).SingularCohomologyRing (ZMod ℓ) ↦ z (2 * n)) hz'
    simpa [DirectSum.of_eq_same] using hcomp
  · intro h0
    rw [h0, map_zero, map_zero]

theorem repTopChern_homogeneous (ℓ : ℕ) (G : Type) [Group G] {n : ℕ}
    (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ) :
    repTopChern ℓ G ρ =
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) m : Type)) (2 * n)
        ((repTopChern ℓ G ρ) (2 * n)) := by
  unfold repTopChern modLTopChernRing
  rw [classifyingSpaceCohomologyRingEquiv_of]
  change DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) m : Type))
      (2 * n) _ =
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) m : Type)) (2 * n)
      ((DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) m : Type))
        (2 * n) _) (2 * n))
  rw [DirectSum.of_eq_same]

theorem repTopChern_comm (ℓ : ℕ) (G : Type) [Group G] {n : ℕ}
    (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ)
    (y : groupCohomology.CohomologyRing (ZMod ℓ) G) :
    repTopChern ℓ G ρ * y = y * repTopChern ℓ G ρ := by
  rw [repTopChern_homogeneous ℓ G ρ]
  refine DirectSum.induction_on y (by simp) (fun q β ↦ ?_)
    (fun y₁ y₂ h₁ h₂ ↦ by rw [mul_add, add_mul, h₁, h₂])
  rw [groupCohomology.of_mul_of_gradedComm (2 * n) q,
    show 2 * n * q = 2 * (n * q) by ring, pow_mul, neg_one_sq, one_pow, one_smul]

theorem repTopChern_eq_of_equiv (ℓ : ℕ) (G : Type) [Group G] {n₁ n₂ : ℕ}
    {ρ₁ : G →* ((Fin n₁ → ℂ) →L[ℂ] (Fin n₁ → ℂ))ˣ}
    {ρ₂ : G →* ((Fin n₂ → ℂ) →L[ℂ] (Fin n₂ → ℂ))ˣ}
    (e : (Fin n₁ → ℂ) ≃L[ℂ] (Fin n₂ → ℂ))
    (he : ∀ g : G, e.toContinuousLinearMap.comp (ρ₁ g).val =
      (ρ₂ g).val.comp e.toContinuousLinearMap) :
    repTopChern ℓ G ρ₁ = repTopChern ℓ G ρ₂ := by
  unfold repTopChern
  congr 1
  exact modLTopChernRing_eq_of_iso ℓ
    ((isQuotientCoveringMap_classifyingSpaceProj G).associatedFiniteRankBundleIso e he)

theorem repTopChern_comp (ℓ : ℕ) {G H : Type} [Group G] [Group H] {n : ℕ}
    (φ : H →* G) (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ) :
    repTopChern ℓ H (ρ.comp φ) =
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) φ (repTopChern ℓ G ρ) := by
  unfold repTopChern
  rw [classifyingSpaceCohomologyRingEquiv_naturality φ]
  congr 1
  have hiso := (isQuotientCoveringMap_classifyingSpaceProj H).associatedFiniteRankBundlePullbackIso
    (isQuotientCoveringMap_classifyingSpaceProj G)
    φ.universalGSpaceMap φ.classifyingSpaceMap φ
    (fun y ↦ (φ.classifyingSpaceMap_proj y).symm) φ.universalGSpaceMap_smul ρ
  exact (modLTopChernRing_eq_of_iso ℓ hiso.symm).trans
    (modLTopChernRing_pullback ℓ _ φ.classifyingSpaceMap)

@[simp]
theorem repTopChern_one_zero (ℓ : ℕ) (G : Type) [Group G] :
    repTopChern ℓ G (1 : G →* ((Fin 0 → ℂ) →L[ℂ] (Fin 0 → ℂ))ˣ) = 1 := by
  unfold repTopChern
  rw [modLTopChernRing_rank_zero ℓ _ rfl, map_one]

theorem repTopChern_one_of_pos (ℓ : ℕ) (G : Type) [Group G] {n : ℕ} (hn : 1 ≤ n) :
    repTopChern ℓ G (1 : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ) = 0 := by
  unfold repTopChern
  rw [modLTopChernRing_eq_of_iso ℓ
    ((isQuotientCoveringMap_classifyingSpaceProj G).associatedFiniteRankBundleOneIso n),
    modLTopChernRing_trivial_of_pos ℓ hn, map_zero]

theorem repTopChern_repDirectSum_char (ℓ : ℕ) (G : Type) [Group G] {n : ℕ}
    (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ) (χ : G →* ℂˣ) :
    repTopChern ℓ G (Bundle.repDirectSum ρ (Bundle.characterRep χ)) =
      repTopChern ℓ G ρ * repTopChern ℓ G (Bundle.characterRep χ) := by
  unfold repTopChern
  rw [← map_mul]
  congr 1
  have hiso := (isQuotientCoveringMap_classifyingSpaceProj G).associatedFiniteRankBundleWhitneyIso
    ρ (Bundle.characterRep χ)
  exact (modLTopChernRing_eq_of_iso ℓ hiso).trans
    (modLTopChernRing_whitneySum_rank_one ℓ _ _ rfl)

/-- Diagonal complex representation of a family of `k` characters `χ : Fin k → (G →* ℂˣ)`. -/
def diagCharRep {G : Type} [Group G] :
    ∀ {k : ℕ}, (Fin k → (G →* ℂˣ)) → G →* ((Fin k → ℂ) →L[ℂ] (Fin k → ℂ))ˣ
  | 0, _ => 1
  | _ + 1, χ =>
    Bundle.repDirectSum (diagCharRep (fun i ↦ χ i.castSucc))
      (Bundle.characterRep (χ (Fin.last _)))

theorem diagCharRep_succ {G : Type} [Group G] {k : ℕ} (χ : Fin (k + 1) → (G →* ℂˣ)) :
    diagCharRep χ =
      Bundle.repDirectSum (diagCharRep (fun i ↦ χ i.castSucc))
        (Bundle.characterRep (χ (Fin.last k))) := by
  rfl

theorem diagCharRep_apply {G : Type} [Group G] :
    ∀ {k : ℕ} (χ : Fin k → (G →* ℂˣ)) (g : G) (v : Fin k → ℂ) (i : Fin k),
      (diagCharRep χ g).val v i = ((χ i g : ℂˣ) : ℂ) * v i
  | 0, _, _, _, i => Fin.elim0 i
  | k + 1, χ, g, v, i => by
    rw [diagCharRep_succ]
    have hsplit : (TauCeti.splitCoords (𝕜 := ℂ) k 1)
        ((Bundle.repDirectSum (diagCharRep (fun j ↦ χ j.castSucc))
          (Bundle.characterRep (χ (Fin.last k))) g).val v) =
        ((diagCharRep (fun j ↦ χ j.castSucc) g).val ((TauCeti.splitCoords (𝕜 := ℂ) k 1 v).1),
          (Bundle.characterRep (χ (Fin.last k)) g).val
            ((TauCeti.splitCoords (𝕜 := ℂ) k 1 v).2)) := by
      rw [Bundle.val_repDirectSum, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have h2 := congrArg (fun p ↦ p.2 0) hsplit
      have hidx : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (by simp)
      simpa only [TauCeti.splitCoords_apply, hidx, Bundle.val_characterRep, smul_apply,
        ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul] using h2
    · have h1 := congrArg (fun p ↦ p.1 j) hsplit
      dsimp only at h1
      rw [diagCharRep_apply (fun r ↦ χ r.castSucc) g _ j] at h1
      have hidx : Fin.castAdd 1 j = j.castSucc := Fin.ext rfl
      simpa only [TauCeti.splitCoords_apply, hidx] using h1

theorem repTopChern_diagCharRep (ℓ : ℕ) (G : Type) [Group G] :
    ∀ {k : ℕ} (χ : Fin k → (G →* ℂˣ)),
      repTopChern ℓ G (diagCharRep χ) =
        ((List.finRange k).map fun i ↦ repTopChern ℓ G (Bundle.characterRep (χ i))).prod
  | 0, _ => by simp [diagCharRep, repTopChern_one_zero]
  | k + 1, χ => by
    rw [diagCharRep, repTopChern_repDirectSum_char, repTopChern_diagCharRep ℓ G,
      List.finRange_succ_last, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, List.map_map]
    rfl

end RepTopChern


end PaperLib.Algebra.KTheory.QuillenFiniteField
