module

public import PaperLib.AlgebraicGeometry.Cohomology.SubringSpreadOut
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PolynomialQuotient
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
import Mathlib.RingTheory.Flat.Localization
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Base Change, Flatness, and Spreading Out of Globally Generated Line Bundles on `Proj`

This module provides two tools for spreading out projective schemes and globally generated line
bundles from a field `K` to finitely generated `ℤ`-subrings `R' ⊆ K`:

1. **Base change and flatness for `Proj L.quotientGrading`**: `fjProjQuotientBaseChange`,
   `isPullback_fjProjQuotientBaseChange`, `projQuotientBaseChangePullbackTwistingSheafIso`,
   and `flat_projQuotient_of_flat_quotient`.
2. **Spreading out globally generated line bundles**: `exists_subring_spreadOut_globallyGenerated`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomogeneousLocalization
open MvPolynomial DirectSum
open scoped TensorProduct
open TauCeti.AlgebraicGeometry (InvertibleSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

/-! ### Part 1: Base Change and Flatness for `Proj (L.quotientGrading)` -/

section ProjQuotientBaseChange

/-- The graded ring hom `A[X] ⧸ L_A →+*ᵍ B[X] ⧸ L_B` induced by `φ : A →+* B` when
`L_B = L_A.map (MvPolynomial.map φ)`. -/
private def projQuotientGradedMap {A B : Type u} [CommRing A] [CommRing B] {N : ℕ}
    (φ : A →+* B)
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (L_B : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B))
    (hLB : L_B.toIdeal = L_A.toIdeal.map (MvPolynomial.map φ)) :
    L_A.quotientGrading →+*ᵍ L_B.quotientGrading where
  toRingHom := Ideal.quotientMap L_B.toIdeal (MvPolynomial.map φ) (hLB ▸ Ideal.le_comap_map)
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (MvPolynomial.IsHomogeneous.map hp φ)

private theorem irrelevant_le_map_projQuotientGradedMap {A B : Type u} [CommRing A] [CommRing B]
    {N : ℕ} (φ : A →+* B)
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (L_B : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B))
    (hLB : L_B.toIdeal = L_A.toIdeal.map (MvPolynomial.map φ)) :
    HomogeneousIdeal.irrelevant L_B.quotientGrading ≤
      (HomogeneousIdeal.irrelevant L_A.quotientGrading).map
        (projQuotientGradedMap φ L_A L_B hLB) := by
  change (HomogeneousIdeal.irrelevant L_B.quotientGrading).toIdeal ≤
    (HomogeneousIdeal.irrelevant L_A.quotientGrading).toIdeal.map
      (projQuotientGradedMap φ L_A L_B hLB).toRingHom
  refine L_B.irrelevant_le_span_range_mk_X.trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  dsimp only
  have hXj : Ideal.Quotient.mk L_B.toIdeal (MvPolynomial.X j) =
      projQuotientGradedMap φ L_A L_B hLB (Ideal.Quotient.mk L_A.toIdeal (MvPolynomial.X j)) := by
    change _ = Ideal.Quotient.mk L_B.toIdeal (MvPolynomial.map φ (MvPolynomial.X j))
    rw [MvPolynomial.map_X]
  rw [hXj]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem L_A.quotientGrading
    Nat.one_pos (L_A.mk_X_mem_quotientGrading j))

/-- The base-change morphism `Proj L_B.quotientGrading ⟶ Proj L_A.quotientGrading` induced by a
ring homomorphism `φ : A →+* B` when `L_B.toIdeal = L_A.toIdeal.map (MvPolynomial.map φ)`. -/
def fjProjQuotientBaseChange {A B : Type u} [CommRing A] [CommRing B] {N : ℕ}
    (φ : A →+* B)
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (L_B : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B))
    (hLB : L_B.toIdeal = L_A.toIdeal.map (MvPolynomial.map φ)) :
    Proj L_B.quotientGrading ⟶ Proj L_A.quotientGrading :=
  Proj.map (projQuotientGradedMap φ L_A L_B hLB)
    (irrelevant_le_map_projQuotientGradedMap φ L_A L_B hLB)

/-- The base-change square for `Proj L.quotientGrading` along `Spec B ⟶ Spec A` is cartesian. -/
theorem isPullback_fjProjQuotientBaseChange {A B : Type u} [CommRing A] [CommRing B] {N : ℕ}
    (φ : A →+* B)
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (L_B : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B))
    (hLB : L_B.toIdeal = L_A.toIdeal.map (MvPolynomial.map φ)) :
    IsPullback (fjProjQuotientBaseChange φ L_A L_B hLB)
      (Proj L_B.quotientGrading ↘ Spec (.of B))
      (Proj L_A.quotientGrading ↘ Spec (.of A))
      (Spec.map (CommRingCat.ofHom φ)) := by
  let _ : Algebra A B := φ.toAlgebra
  let f := projQuotientGradedMap φ L_A L_B hLB
  have hfR : ∀ r : A,
      f (algebraMap A (MvPolynomial (Fin (N + 1)) A ⧸ L_A.toIdeal) r) =
        algebraMap A (MvPolynomial (Fin (N + 1)) B ⧸ L_B.toIdeal) r := by
    intro r
    change Ideal.Quotient.mk L_B.toIdeal (MvPolynomial.map φ (MvPolynomial.C r)) =
      Ideal.Quotient.mk L_B.toIdeal (MvPolynomial.C (φ r))
    rw [MvPolynomial.map_C]
  let e : (B ⊗[A] (MvPolynomial (Fin (N + 1)) A ⧸ L_A.toIdeal)) ≃ₐ[B]
      (MvPolynomial (Fin (N + 1)) B ⧸ L_B.toIdeal) :=
    (mvPolynomialQuotientBaseChangeEquiv (A := A) (B := B) L_A.toIdeal).trans
      (Ideal.quotientEquivAlgOfEq B hLB.symm)
  have hbc : IsBaseChange B (AlgHom.mk f.toRingHom hfR).toLinearMap := by
    refine IsBaseChange.of_equiv e.toLinearEquiv fun x ↦ ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.quotientEquivAlgOfEq B hLB.symm
        (mvPolynomialQuotientBaseChangeEquiv L_A.toIdeal
          ((1 : B) ⊗ₜ[A] Ideal.Quotient.mk L_A.toIdeal p)) =
      Ideal.Quotient.mk L_B.toIdeal (MvPolynomial.map φ p)
    rw [mvPolynomialQuotientBaseChangeEquiv_tmul, map_one, one_mul]
    rfl
  have hpb := Proj.isPullback_map_of_isBaseChange L_A.quotientGrading f hfR hbc
  have hmap : fjProjQuotientBaseChange φ L_A L_B hLB =
      Proj.map f (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange
        L_A.quotientGrading f hfR hbc) :=
    Proj.map_congr rfl _ _
  rw [hmap, HomogeneousIdeal.over_proj_quotientGrading, HomogeneousIdeal.over_proj_quotientGrading]
  exact hpb

/-- Pulling back the twisting sheaf `𝒪(m)` along `fjProjQuotientBaseChange` yields `𝒪(m)`. -/
def projQuotientBaseChangePullbackTwistingSheafIso
    {A B : Type u} [CommRing A] [CommRing B] {N : ℕ}
    (φ : A →+* B)
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (L_B : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B))
    (hLB : L_B.toIdeal = L_A.toIdeal.map (MvPolynomial.map φ)) (m : ℤ) :
    (Scheme.Modules.pullback (fjProjQuotientBaseChange φ L_A L_B hLB)).obj
        (Proj.twistingSheaf L_A.quotientGrading m) ≅
      Proj.twistingSheaf L_B.quotientGrading m :=
  Proj.pullbackTwistingSheafIso
    (projQuotientGradedMap φ L_A L_B hLB)
    (irrelevant_le_map_projQuotientGradedMap φ L_A L_B hLB)
    (fun j : Fin (N + 1) ↦ Ideal.Quotient.mk L_A.toIdeal (MvPolynomial.X j))
    L_A.mk_X_mem_quotientGrading
    L_A.iSup_basicOpen_eq_top m

/-- For a degree-`1` element `x` of an `ℕ`-graded `A`-algebra `S` that is flat over `A`, the
degree-`0` homogeneous localization `Away 𝒜 x` is an `A`-module retract of `Localization.Away x`,
hence flat over `A`. -/
private theorem flat_away_of_flat_graded {A S : Type u} [CommRing A] [CommRing S] [Algebra A S]
    (𝒜 : ℕ → Submodule A S) [GradedAlgebra 𝒜] [Module.Flat A S]
    {x : S} (hx : x ∈ 𝒜 1) :
    Module.Flat A (Away 𝒜 x) := by
  have _ : Module.Flat S (Localization.Away x) := IsLocalization.flat _ (Submonoid.powers x)
  have _ : Module.Flat A (Localization.Away x) := Module.Flat.trans A S (Localization.Away x)
  have hpow : ∀ n : ℕ, x ^ n ∈ 𝒜 n := fun n ↦ by simpa using SetLike.pow_mem_graded n hx
  have hcomp_mul : ∀ (n k : ℕ) (s : S),
      (DirectSum.decompose 𝒜 (x ^ n * s) (n + k) : S) =
        x ^ n * (DirectSum.decompose 𝒜 s k : S) := fun n k s ↦
    DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (hpow n)
  let mkPart (s : S) (k : ℕ) : Away 𝒜 x :=
    Away.mk 𝒜 hx k (DirectSum.decompose 𝒜 s k : S) (by simp)
  have hmkPart_eq : ∀ (s₁ s₂ : S) (k₁ k₂ : ℕ), Localization.r (Submonoid.powers x)
      (s₁, ⟨x ^ k₁, k₁, rfl⟩) (s₂, ⟨x ^ k₂, k₂, rfl⟩) →
      mkPart s₁ k₁ = mkPart s₂ k₂ := by
    intro s₁ s₂ k₁ k₂ hr
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := Localization.r_iff_exists.mp hr
    have heq : x ^ (m + k₂) * s₁ = x ^ (m + k₁) * s₂ := by
      simpa only [pow_add, mul_assoc] using hm
    have hdec := congrArg (fun z : S ↦ (DirectSum.decompose 𝒜 z (m + k₁ + k₂) : S)) heq
    rw [show m + k₁ + k₂ = (m + k₂) + k₁ by omega, hcomp_mul,
      show (m + k₂) + k₁ = (m + k₁) + k₂ by omega, hcomp_mul] at hdec
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨⟨x ^ m, m, rfl⟩, by simpa only [pow_add, mul_assoc] using hdec⟩
  let rFun : Localization.Away x → Away 𝒜 x := fun z ↦
    Localization.liftOn z (fun s d ↦ mkPart s d.2.choose) (by
      intro s₁ s₂ d₁ d₂ hr
      have hd₁ : d₁ = ⟨x ^ d₁.2.choose, d₁.2.choose, rfl⟩ :=
        Subtype.ext d₁.2.choose_spec.symm
      have hd₂ : d₂ = ⟨x ^ d₂.2.choose, d₂.2.choose, rfl⟩ :=
        Subtype.ext d₂.2.choose_spec.symm
      rw [hd₁, hd₂] at hr
      exact hmkPart_eq s₁ s₂ d₁.2.choose d₂.2.choose hr)
  have hrFun_mk : ∀ (s : S) (k : ℕ),
      rFun (Localization.mk s ⟨x ^ k, k, rfl⟩) = mkPart s k := fun s k ↦ by
    change mkPart s _ = mkPart s k
    apply hmkPart_eq
    rw [Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    have hspec : x ^ (⟨x ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers x).2.choose = x ^ k :=
      (⟨x ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers x).2.choose_spec
    simp [hspec]
  let r : Localization.Away x →ₗ[A] Away 𝒜 x :=
    { toFun := rFun
      map_add' := fun z₁ z₂ ↦ Localization.induction_on₂ z₁ z₂
          fun ⟨s₁, _, k₁, rfl⟩ ⟨s₂, _, k₂, rfl⟩ ↦ by
        have hadd : Localization.mk s₁ (⟨x ^ k₁, k₁, rfl⟩ : Submonoid.powers x) +
            Localization.mk s₂ (⟨x ^ k₂, k₂, rfl⟩ : Submonoid.powers x) =
            Localization.mk (x ^ k₂ * s₁ + x ^ k₁ * s₂)
              (⟨x ^ (k₁ + k₂), k₁ + k₂, rfl⟩ : Submonoid.powers x) := by
          rw [Localization.add_mk]; congr 1
          · exact add_comm _ _
          · exact Subtype.ext (pow_add x k₁ k₂).symm
        rw [hadd, hrFun_mk, hrFun_mk, hrFun_mk]
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_add, Away.val_mk, Away.val_mk, Away.val_mk,
          Localization.add_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        have hd : (DirectSum.decompose 𝒜 (x ^ k₂ * s₁ + x ^ k₁ * s₂) (k₁ + k₂) : S) =
            x ^ k₂ * (DirectSum.decompose 𝒜 s₁ k₁ : S) +
              x ^ k₁ * (DirectSum.decompose 𝒜 s₂ k₂ : S) := by
          rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
            show k₁ + k₂ = k₂ + k₁ from add_comm k₁ k₂, hcomp_mul,
            show k₂ + k₁ = k₁ + k₂ from add_comm k₂ k₁, hcomp_mul]
        rw [hd]; simp only [Submonoid.coe_mul, OneMemClass.coe_one, one_mul, pow_add]; ring
      map_smul' := fun a z ↦ Localization.induction_on z fun ⟨s, _, k, rfl⟩ ↦ by
        have hsm : a • Localization.mk s (⟨x ^ k, k, rfl⟩ : Submonoid.powers x) =
            Localization.mk (a • s) (⟨x ^ k, k, rfl⟩ : Submonoid.powers x) := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A S (Localization.Away x),
            ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, Algebra.smul_def]
        rw [hsm, RingHom.id_apply, hrFun_mk, hrFun_mk]
        apply HomogeneousLocalization.val_injective
        rw [Algebra.smul_def (r := a) (x := mkPart s k), HomogeneousLocalization.val_mul,
          Away.val_mk, Away.val_mk]
        have hdec : (DirectSum.decompose 𝒜 (a • s) k : S) =
            a • (DirectSum.decompose 𝒜 s k : S) :=
          congrArg (fun f : ⨁ i, 𝒜 i ↦ (f k : S))
            (map_smul (DirectSum.decomposeAlgEquiv 𝒜) a s)
        have halg : (algebraMap A (Away 𝒜 x) a).val = Localization.mk (algebraMap A S a) 1 := by
          change ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers x))
            (algebraMap A (𝒜 0) a)).val = _
          rw [HomogeneousLocalization.val_fromZeroRingHom, SetLike.GradeZero.coe_algebraMap,
            ← Localization.mk_one_eq_algebraMap]
        rw [hdec, Algebra.smul_def, halg, Localization.mk_mul, one_mul] }
  let i : Away 𝒜 x →ₗ[A] Localization.Away x :=
    (Algebra.ofId (Away 𝒜 x) (Localization.Away x)).toLinearMap.restrictScalars A
  refine Module.Flat.of_retract i r (LinearMap.ext fun y ↦ ?_)
  obtain ⟨k, s, hs, rfl⟩ := Away.mk_surjective 𝒜 hx y
  change rFun (Away.mk 𝒜 hx k s hs).val = Away.mk 𝒜 hx k s hs
  rw [Away.val_mk, hrFun_mk]
  have hsk : (DirectSum.decompose 𝒜 s k : S) = s :=
    DirectSum.decompose_of_mem_same 𝒜 (by simpa using hs : s ∈ 𝒜 k)
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, Away.val_mk, hsk]

/-- If the homogeneous coordinate ring `A[X₀, …, X_N] ⧸ L_A` is flat over `A`, then
`Proj L_A.quotientGrading ↘ Spec (.of A)` is a flat morphism of schemes. -/
theorem flat_projQuotient_of_flat_quotient {A : Type u} [CommRing A] {N : ℕ}
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    [Module.Flat A (MvPolynomial (Fin (N + 1)) A ⧸ L_A.toIdeal)] :
    AlgebraicGeometry.Flat (Proj L_A.quotientGrading ↘ Spec (.of A)) := by
  let 𝒰 := Proj.affineOpenCoverOfIrrelevantLESpan L_A.quotientGrading
    (fun j : Fin (N + 1) ↦ Ideal.Quotient.mk L_A.toIdeal (MvPolynomial.X j))
    L_A.mk_X_mem_quotientGrading (fun _ ↦ Nat.one_pos)
    L_A.irrelevant_le_span_range_mk_X
  have _ : ∀ i : 𝒰.openCover.I₀, IsAffine (𝒰.openCover.X i) :=
    fun _ ↦ inferInstanceAs (IsAffine (Spec _))
  refine HasRingHomProperty.of_source_openCover 𝒰.openCover
      (P := @AlgebraicGeometry.Flat) fun j ↦ ?_
  have hflat : AlgebraicGeometry.Flat
      (𝒰.openCover.f j ≫ Proj L_A.quotientGrading ↘ Spec (.of A)) := by
    change AlgebraicGeometry.Flat
      (Proj.awayι L_A.quotientGrading (Ideal.Quotient.mk L_A.toIdeal (MvPolynomial.X j))
        (L_A.mk_X_mem_quotientGrading j) Nat.one_pos ≫ Proj.toSpecCoeff L_A.quotientGrading)
    rw [Proj.awayι_toSpecCoeff, Flat.SpecMap_iff, CommRingCat.hom_ofHom,
      RingHom.flat_algebraMap_iff]
    exact flat_away_of_flat_graded L_A.quotientGrading (L_A.mk_X_mem_quotientGrading j)
  exact Scheme.Hom.flat_appTop _

end ProjQuotientBaseChange

/-! ### Part 2: Spreading Out a Globally Generated Line Bundle -/

section LineBundleSpreadHelpers

/-- `MvPolynomial.map φ` as a graded ring homomorphism between the total-degree gradings. -/
private def mvPolynomialGradedMap {A B : Type u} [CommRing A] [CommRing B] {σ : Type*}
    (φ : A →+* B) :
    MvPolynomial.homogeneousSubmodule σ A →+*ᵍ MvPolynomial.homogeneousSubmodule σ B where
  toRingHom := MvPolynomial.map φ
  map_mem {_ _} hp := MvPolynomial.IsHomogeneous.map hp φ

/-- Open cover of `Proj 𝒜` by `Spec (Away 𝒜 (f i))` when `D₊(f i)` cover `Proj 𝒜`. -/
private def projOpenCoverOfBasicOpen {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {ι : Type*} (f : ι → A)
    {d : ι → ℕ} (hf : ∀ i, f i ∈ 𝒜 (d i)) (hd : ∀ i, 0 < d i)
    (hcov : ⨆ i, Proj.basicOpen 𝒜 (f i) = ⊤) : (Proj 𝒜).OpenCover where
  I₀ := ι
  X i := Spec (.of (Away 𝒜 (f i)))
  f i := Proj.awayι 𝒜 (f i) (hf i) (hd i)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun _ ↦ inferInstance⟩
    obtain ⟨i, hi⟩ :=
      TopologicalSpace.Opens.mem_iSup.mp (hcov.symm ▸ TopologicalSpace.Opens.mem_top x)
    exact ⟨i, by
      change x ∈ (Proj.awayι 𝒜 (f i) (hf i) (hd i)).opensRange
      rwa [Proj.opensRange_awayι]⟩

/-- Pulling back a globally generated invertible sheaf preserves global generation. -/
private theorem isGloballyGenerated_pullback {X Y : Scheme.{u}} (f : Y ⟶ X)
    {L : InvertibleSheaf X} (hL : L.IsGloballyGenerated) :
    ((InvertibleSheaf.pullback f).obj L).IsGloballyGenerated := by
  rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff] at hL ⊢
  intro y
  obtain ⟨s, hs⟩ := hL (f.base y)
  have hnv := TauCeti.AlgebraicGeometry.InvertibleSheaf.nonvanishingLocus_pullbackSections f L ⊤ s
  exact ⟨f.pullbackSections L.obj ⊤ s, hnv.symm ▸ hs⟩

/-- The zero homogeneous ideal `⊥` in `A[Y₀, …, Y_M]`. -/
private abbrev botHomIdeal (A : Type u) [CommRing A] (M : ℕ) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) A) := ⊥

private theorem iSup_basicOpen_ulift_bot (A : Type u) [CommRing A] (M : ℕ) :
    ⨆ i : ULift.{u} (Fin (M + 1)), Proj.basicOpen (botHomIdeal A M).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X i.down)) = ⊤ := by
  rw [← (botHomIdeal A M).iSup_basicOpen_eq_top]
  exact le_antisymm
    (iSup_le fun i ↦ le_iSup (fun j : Fin (M + 1) ↦ Proj.basicOpen
      (botHomIdeal A M).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X j))) i.down)
    (iSup_le fun i ↦ le_iSup (fun j : ULift.{u} (Fin (M + 1)) ↦ Proj.basicOpen
      (botHomIdeal A M).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X j.down))) ⟨i⟩)

/-- The twisting sheaf `𝒪(1)` on `Proj (A[Y₀, …, Y_M] ⧸ ⊥)` as an `InvertibleSheaf`. -/
private def projBotTwistingOne (A : Type u) [CommRing A] (M : ℕ) :
    InvertibleSheaf (Proj (botHomIdeal A M).quotientGrading) :=
  ⟨Proj.twistingSheaf (botHomIdeal A M).quotientGrading 1,
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top
      (fun i : ULift.{u} (Fin (M + 1)) ↦
        Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X i.down))
      (fun i ↦ (botHomIdeal A M).mk_X_mem_quotientGrading i.down)
      (iSup_basicOpen_ulift_bot A M) 1⟩

private theorem isGloballyGenerated_projBotTwistingOne (A : Type u) [CommRing A] (M : ℕ) :
    (projBotTwistingOne A M).IsGloballyGenerated :=
  Proj.isGloballyGenerated_twistingSheaf
    (fun i : ULift.{u} (Fin (M + 1)) ↦
      Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X i.down))
    (fun i ↦ (botHomIdeal A M).mk_X_mem_quotientGrading i.down)
    (iSup_basicOpen_ulift_bot A M) 1

/-- Graded ring hom `(K[Y] ⧸ ⊥) →+*ᵍ Sym_K (Fin (M + 1) → K)` from the standard basis. -/
private def botToSymGradedHom (K : Type u) [CommRing K] (M : ℕ) :
    (botHomIdeal K M).quotientGrading →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (M + 1) → K) where
  toRingHom := ((AlgEquiv.quotientBot K (MvPolynomial (Fin (M + 1)) K)).trans
    (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin (M + 1)))).symm).toRingHom
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    refine (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K _
      (Pi.basisFun K (Fin (M + 1))) d _).mp ?_
    simpa using (MvPolynomial.mem_homogeneousSubmodule d p).mp hp

/-- Every globally generated invertible sheaf `G` on `Proj L_K.quotientGrading` is the pullback of
`projBotTwistingOne K M` along a `Spec K`-morphism into `Proj (botHomIdeal K M).quotientGrading`. -/
private theorem exists_morphism_to_projBot_of_globallyGenerated
    {K : Type u} [Field K] {N : ℕ}
    (L_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    (G : InvertibleSheaf (Proj L_K.quotientGrading)) (hG : G.IsGloballyGenerated) :
    ∃ (M : ℕ) (ψ : Proj L_K.quotientGrading ⟶ Proj (botHomIdeal K M).quotientGrading),
      ψ ≫ (Proj (botHomIdeal K M).quotientGrading ↘ Spec (.of K)) =
        (Proj L_K.quotientGrading ↘ Spec (.of K)) ∧
      Nonempty (((InvertibleSheaf.pullback ψ).obj (projBotTwistingOne K M)).obj ≅ G.obj) := by
  have _ : CompactSpace (Proj L_K.quotientGrading) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj L_K.quotientGrading ↘ Spec (.of K))
  obtain ⟨M, s, hs⟩ := hG.exists_fin_isGeneratingSectionFamily
  let b := Pi.basisFun K (Fin (M + 1))
  let v : (Fin (M + 1) → K) →ₗ[K] Γ(G.obj, ⊤) := b.constr K s
  have hv : G.IsGeneratingLinearMap K v := by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.isGeneratingLinearMap_iff]
    refine top_le_iff.mp fun x _ ↦ ?_
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (hs.symm ▸ TopologicalSpace.Opens.mem_top x)
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨b i, ?_⟩
    simpa [v] using hi
  let ψSym := G.toProjSym K v hv
  let eAlg := (AlgEquiv.quotientBot K (MvPolynomial (Fin (M + 1)) K)).trans
    (SymmetricAlgebra.equivMvPolynomial b).symm
  let fGr := botToSymGradedHom K M
  have hfIrr := HomogeneousIdeal.irrelevant_le_map_of_surjective fGr eAlg.surjective
  let gIso := Proj.map fGr hfIrr
  have hgOver : gIso ≫ (Proj (botHomIdeal K M).quotientGrading ↘ Spec (.of K)) =
      TauCeti.SymmetricAlgebra.projToSpec K (Fin (M + 1) → K) := by
    change Proj.map fGr hfIrr ≫ Proj.toSpecCoeff (botHomIdeal K M).quotientGrading = _
    rw [← Proj.toSpecCoeff_homogeneousSubmodule]
    exact Proj.map_toSpecCoeff (botHomIdeal K M).quotientGrading fGr hfIrr
      fun r ↦ Subtype.ext (eAlg.commutes r)
  refine ⟨M, ψSym ≫ gIso, ?_, ?_⟩
  · rw [Category.assoc, hgOver]; exact G.toProjSym_projToSpec v hv
  · let iso1 := ((Scheme.Modules.pullbackComp ψSym gIso).app (projBotTwistingOne K M).obj).symm
    let iso2 := Proj.pullbackTwistingSheafIso fGr hfIrr
      (fun j : Fin (M + 1) ↦ Ideal.Quotient.mk (botHomIdeal K M).toIdeal (MvPolynomial.X j))
      (botHomIdeal K M).mk_X_mem_quotientGrading (botHomIdeal K M).iSup_basicOpen_eq_top 1
    let eSym := G.pullbackTwistingIsoOfToProjSym K v hv
    let iso3 : (Scheme.Modules.pullback ψSym).obj
        (TauCeti.AlgebraicGeometry.symTwistingOne K (Fin (M + 1) → K)).obj ≅ G.obj :=
      ⟨eSym.hom.hom, eSym.inv.hom, congrArg (·.hom) eSym.hom_inv_id,
        congrArg (·.hom) eSym.inv_hom_id⟩
    exact ⟨iso1 ≪≫ (Scheme.Modules.pullback ψSym).mapIso iso2 ≪≫ iso3⟩

/-- Ring hom `(A[Y] ⧸ ⊥) →+* Away L_A (mk h)` sending `Y_b` to `q b / h^n`. -/
private def botCoordHom {A : Type u} [CommRing A] {N M d : ℕ}
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (h : MvPolynomial (Fin (N + 1)) A)
    (hh : h ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A d)
    (n : ℕ) (q : Fin (M + 1) → MvPolynomial (Fin (N + 1)) A)
    (hq : ∀ b, q b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A (n * d)) :
    (MvPolynomial (Fin (M + 1)) A ⧸ (botHomIdeal A M).toIdeal) →+*
      Away L_A.quotientGrading (Ideal.Quotient.mk L_A.toIdeal h) :=
  (Ideal.Quotient.liftₐ (botHomIdeal A M).toIdeal
    (MvPolynomial.aeval (R := A)
      (S₁ := Away L_A.quotientGrading (Ideal.Quotient.mk L_A.toIdeal h)) fun b ↦
      Away.mk L_A.quotientGrading (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hh) n
        (Ideal.Quotient.mk L_A.toIdeal (q b))
        (by simpa [smul_eq_mul] using
          TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_A.toIdeal (hq b)))
    (by simp)).toRingHom

private theorem botCoordHom_mk_X {A : Type u} [CommRing A] {N M d : ℕ}
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (h : MvPolynomial (Fin (N + 1)) A)
    (hh : h ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A d)
    (n : ℕ) (q : Fin (M + 1) → MvPolynomial (Fin (N + 1)) A)
    (hq : ∀ b, q b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A (n * d))
    (b : Fin (M + 1)) :
    botCoordHom L_A h hh n q hq (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X b)) =
      Away.mk L_A.quotientGrading (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_A.toIdeal hh) n
        (Ideal.Quotient.mk L_A.toIdeal (q b))
        (by simpa [smul_eq_mul] using
          TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_A.toIdeal (hq b)) :=
  MvPolynomial.aeval_X _ b

private theorem botCoordHom_mk_C {A : Type u} [CommRing A] {N M d : ℕ}
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (h : MvPolynomial (Fin (N + 1)) A)
    (hh : h ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A d)
    (n : ℕ) (q : Fin (M + 1) → MvPolynomial (Fin (N + 1)) A)
    (hq : ∀ b, q b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A (n * d)) (c : A) :
    botCoordHom L_A h hh n q hq (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.C c)) =
      algebraMap A (Away L_A.quotientGrading (Ideal.Quotient.mk L_A.toIdeal h)) c :=
  MvPolynomial.aeval_C _ c

private theorem botCoordHom_self_eq_one {A : Type u} [CommRing A] {N M d : ℕ}
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (h : MvPolynomial (Fin (N + 1)) A)
    (hh : h ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A d)
    (n : ℕ) (a : Fin (M + 1)) (q : Fin (M + 1) → MvPolynomial (Fin (N + 1)) A)
    (hq : ∀ b, q b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A (n * d))
    (hself : q a = h ^ n) :
    botCoordHom L_A h hh n q hq (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a)) =
      1 := by
  rw [botCoordHom_mk_X]
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, HomogeneousLocalization.val_one, hself, map_pow]
  exact Localization.mk_self (⟨Ideal.Quotient.mk L_A.toIdeal h ^ n, n, rfl⟩ :
    Submonoid.powers (Ideal.Quotient.mk L_A.toIdeal h))

private theorem isUnit_botCoordHom_self {A : Type u} [CommRing A] {N M d : ℕ}
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (h : MvPolynomial (Fin (N + 1)) A)
    (hh : h ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A d)
    (n : ℕ) (a : Fin (M + 1)) (q : Fin (M + 1) → MvPolynomial (Fin (N + 1)) A)
    (hq : ∀ b, q b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A (n * d))
    (hself : q a = h ^ n) :
    IsUnit (botCoordHom L_A h hh n q hq
      (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a))) :=
  (botCoordHom_self_eq_one L_A h hh n a q hq hself).symm ▸ isUnit_one

/-- Chart morphism `Spec (Away L_A (mk h)) ⟶ Proj (A[Y] ⧸ ⊥)` from `q` with `q a = h^n`. -/
private def botChartMorphism {A : Type u} [CommRing A] {N M d : ℕ}
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (h : MvPolynomial (Fin (N + 1)) A)
    (hh : h ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A d)
    (n : ℕ) (a : Fin (M + 1)) (q : Fin (M + 1) → MvPolynomial (Fin (N + 1)) A)
    (hq : ∀ b, q b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A (n * d))
    (hself : q a = h ^ n) :
    Spec (.of (Away L_A.quotientGrading (Ideal.Quotient.mk L_A.toIdeal h))) ⟶
      Proj (botHomIdeal A M).quotientGrading :=
  Spec.map (CommRingCat.ofHom (Away.lift (botHomIdeal A M).quotientGrading
    (botCoordHom L_A h hh n q hq) (isUnit_botCoordHom_self L_A h hh n a q hq hself))) ≫
  Proj.awayι (botHomIdeal A M).quotientGrading
    (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a))
    ((botHomIdeal A M).mk_X_mem_quotientGrading a) Nat.one_pos

/-- Single-chart extraction: `D₊(h) ≤ ψ⁻¹ D₊(Y_a)` gives
`awayι (mk h) ≫ ψ = botChartMorphism`. -/
private theorem exists_chart_coords_of_basicOpen_le {K : Type u} [Field K] {N M d : ℕ}
    (L_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    (ψ : Proj L_K.quotientGrading ⟶ Proj (botHomIdeal K M).quotientGrading)
    (hψ_over : ψ ≫ (Proj (botHomIdeal K M).quotientGrading ↘ Spec (.of K)) =
      (Proj L_K.quotientGrading ↘ Spec (.of K)))
    (hd : 0 < d) (h : MvPolynomial (Fin (N + 1)) K)
    (hh : h ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K d) (a : Fin (M + 1))
    (hle : Proj.basicOpen L_K.quotientGrading (Ideal.Quotient.mk L_K.toIdeal h) ≤
      ψ ⁻¹ᵁ Proj.basicOpen (botHomIdeal K M).quotientGrading
        (Ideal.Quotient.mk (botHomIdeal K M).toIdeal (MvPolynomial.X a))) :
    ∃ (n : ℕ) (q : Fin (M + 1) → MvPolynomial (Fin (N + 1)) K)
      (hq : ∀ b, q b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (n * d))
      (hself : q a = h ^ n),
      Proj.awayι L_K.quotientGrading (Ideal.Quotient.mk L_K.toIdeal h)
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_K.toIdeal hh) hd ≫ ψ =
        botChartMorphism L_K h hh n a q hq hself := by
  classical
  let hm_h := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_K.toIdeal hh
  let hm_a := (botHomIdeal K M).mk_X_mem_quotientGrading a
  let ψLoc := (Proj.basicOpenIsoSpec L_K.quotientGrading _ hm_h hd).inv ≫
    ψ.resLE _ _ hle ≫
    (Proj.basicOpenIsoSpec (botHomIdeal K M).quotientGrading _ hm_a Nat.one_pos).hom
  have hψLoc : ψLoc ≫ Proj.awayι (botHomIdeal K M).quotientGrading _ hm_a Nat.one_pos =
      Proj.awayι L_K.quotientGrading _ hm_h hd ≫ ψ := by
    dsimp only [ψLoc]
    rw [Category.assoc, Category.assoc, ← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc,
      Scheme.Hom.resLE_comp_ι, Proj.basicOpenIsoSpec_inv_ι_assoc]
  obtain ⟨ρCat, hρCat⟩ := Spec.map_surjective ψLoc
  let ρ : Away (botHomIdeal K M).quotientGrading
        (Ideal.Quotient.mk (botHomIdeal K M).toIdeal (MvPolynomial.X a)) →+*
      Away L_K.quotientGrading (Ideal.Quotient.mk L_K.toIdeal h) := ρCat.hom
  have hρSpec : Spec.map (CommRingCat.ofHom ρ) = ψLoc := hρCat
  have hρAlg : ∀ c : K, ρ (algebraMap K _ c) = algebraMap K _ c := by
    have hspec_eq : Spec.map (CommRingCat.ofHom (ρ.comp (algebraMap K _))) =
        Spec.map (CommRingCat.ofHom (algebraMap K _)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hρSpec,
        ← Proj.awayι_toSpecCoeff (botHomIdeal K M).quotientGrading hm_a Nat.one_pos,
        ← Category.assoc, hψLoc, Category.assoc]
      change Proj.awayι L_K.quotientGrading _ hm_h hd ≫
        ψ ≫ (Proj (botHomIdeal K M).quotientGrading ↘ Spec (.of K)) = _
      rw [hψ_over]
      exact Proj.awayι_toSpecCoeff L_K.quotientGrading hm_h hd
    exact fun c ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hspec_eq)) c
  let uCoord (b : Fin (M + 1)) := Away.mk (botHomIdeal K M).quotientGrading hm_a 1
    (Ideal.Quotient.mk (botHomIdeal K M).toIdeal (MvPolynomial.X b))
    (by simpa using (botHomIdeal K M).mk_X_mem_quotientGrading b)
  have hrep : ∀ b : Fin (M + 1), ∃ (kb : ℕ) (pb : MvPolynomial (Fin (N + 1)) K)
      (hpb : pb ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (kb * d)),
      ρ (uCoord b) = Away.mk L_K.quotientGrading hm_h kb (Ideal.Quotient.mk L_K.toIdeal pb)
        (by
          rw [smul_eq_mul]
          exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_K.toIdeal hpb) := by
    intro b
    obtain ⟨kb, sb, hsb, heq⟩ := Away.mk_surjective L_K.quotientGrading hm_h (ρ (uCoord b))
    rw [smul_eq_mul] at hsb
    obtain ⟨pb, hpb, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ L_K.toIdeal).mp hsb
    exact ⟨kb, pb, hpb, heq.symm⟩
  choose kb pb hpb hρb using hrep
  let n : ℕ := Finset.univ.sup kb
  let q : Fin (M + 1) → MvPolynomial (Fin (N + 1)) K :=
    fun b ↦ if b = a then h ^ n else pb b * h ^ (n - kb b)
  have hq : ∀ b, q b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (n * d) := fun b ↦ by
    dsimp only [q]; split_ifs
    · simpa [smul_eq_mul] using SetLike.pow_mem_graded n hh
    · have hle_k : kb b ≤ n := Finset.le_sup (f := kb) (Finset.mem_univ b)
      have hm1 := SetLike.mul_mem_graded (hpb b)
        (by simpa [smul_eq_mul] using SetLike.pow_mem_graded (n - kb b) hh)
      rwa [← Nat.add_mul, Nat.add_sub_of_le hle_k] at hm1
  have hself : q a = h ^ n := by simp [q]
  refine ⟨n, q, hq, hself, ?_⟩
  rw [← hψLoc, ← hρSpec]
  dsimp only [botChartMorphism]
  congr 2; apply CommRingCat.hom_ext; simp only [CommRingCat.hom_ofHom]
  let eA := ((botHomIdeal K M).awayEquivDehomogenize a).trans
    ((Ideal.quotientEquivAlgOfEq K Ideal.map_bot).trans
      (AlgEquiv.quotientBot K (MvPolynomial (Fin M) K)))
  let liftHom := Away.lift (botHomIdeal K M).quotientGrading (botCoordHom L_K h hh n q hq)
    (isUnit_botCoordHom_self L_K h hh n a q hq hself)
  have hliftAlg : ∀ c : K, liftHom (algebraMap K _ c) = algebraMap K _ c := fun c ↦ by
    change liftHom (HomogeneousLocalization.fromZeroRingHom (botHomIdeal K M).quotientGrading
      (Submonoid.powers _) (algebraMap K ((botHomIdeal K M).quotientGrading 0) c)) = _
    rw [show HomogeneousLocalization.fromZeroRingHom (botHomIdeal K M).quotientGrading _ =
      algebraMap ((botHomIdeal K M).quotientGrading 0) _ from rfl, Away.lift_algebraMap]
    exact botCoordHom_mk_C L_K h hh n q hq c
  let ρAlgHom := (AlgHom.mk ρ hρAlg).comp eA.symm.toAlgHom
  let liftAlgHom := (AlgHom.mk liftHom hliftAlg).comp eA.symm.toAlgHom
  have heq_alg : ρAlgHom = liftAlgHom := by
    apply MvPolynomial.algHom_ext; intro j
    have heAj : eA.symm (MvPolynomial.X j) = uCoord (a.succAbove j) := by
      dsimp only [eA]; rw [AlgEquiv.symm_trans_apply]
      exact (botHomIdeal K M).awayEquivDehomogenize_symm_mk_X a j
    change ρ (eA.symm (MvPolynomial.X j)) = liftHom (eA.symm (MvPolynomial.X j))
    rw [heAj]
    have hne : a.succAbove j ≠ a := Fin.succAbove_ne a j
    dsimp only [liftHom]; rw [Away.lift_mk]
    have hu1 : (isUnit_botCoordHom_self L_K h hh n a q hq hself).unit = 1 :=
      Units.ext (botCoordHom_self_eq_one L_K h hh n a q hq hself)
    rw [hu1, pow_one, inv_one, Units.val_one, mul_one, botCoordHom_mk_X, hρb]
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    have hle_k : kb (a.succAbove j) ≤ n := Finset.le_sup (f := kb) (Finset.mem_univ _)
    simp only [q, hne, ↓reduceIte, map_mul, map_pow, OneMemClass.coe_one, one_mul]
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hle_k, mul_comm]
  refine RingHom.ext fun z ↦ ?_
  simpa [ρAlgHom, liftAlgHom] using AlgHom.congr_fun heq_alg (eA z)

/-- Extract a finite homogeneous cover `D₊(h_α)` of `Proj L_K.quotientGrading` on which
`ψ : Proj L_K.quotientGrading ⟶ Proj (K[Y] ⧸ ⊥)` is given by `botChartMorphism`. -/
private theorem exists_finite_homogeneous_cover_of_morphism {K : Type u} [Field K] {N M : ℕ}
    (L_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    (ψ : Proj L_K.quotientGrading ⟶ Proj (botHomIdeal K M).quotientGrading)
    (hψ_over : ψ ≫ (Proj (botHomIdeal K M).quotientGrading ↘ Spec (.of K)) =
      (Proj L_K.quotientGrading ↘ Spec (.of K))) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (hd : ∀ α, 0 < d α)
      (h : Fin r → MvPolynomial (Fin (N + 1)) K)
      (hh : ∀ α, h α ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (d α))
      (a : Fin r → Fin (M + 1))
      (_ : ⨆ α : Fin r, Proj.basicOpen L_K.quotientGrading
        (Ideal.Quotient.mk L_K.toIdeal (h α)) = ⊤)
      (n : Fin r → ℕ) (q : Fin r → Fin (M + 1) → MvPolynomial (Fin (N + 1)) K)
      (hq : ∀ α b, q α b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (n α * d α))
      (hself : ∀ α, q α (a α) = h α ^ n α),
      ∀ α : Fin r,
        Proj.awayι L_K.quotientGrading (Ideal.Quotient.mk L_K.toIdeal (h α))
            (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_K.toIdeal (hh α)) (hd α) ≫ ψ =
          botChartMorphism L_K (h α) (hh α) (n α) (a α) (q α) (hq α) (hself α) := by
  classical
  have hpoint : ∀ x : Proj L_K.quotientGrading, ∃ (d : ℕ) (_ : 0 < d)
      (h : MvPolynomial (Fin (N + 1)) K)
      (_ : h ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K d) (a : Fin (M + 1)),
      x ∈ Proj.basicOpen L_K.quotientGrading (Ideal.Quotient.mk L_K.toIdeal h) ∧
      Proj.basicOpen L_K.quotientGrading (Ideal.Quotient.mk L_K.toIdeal h) ≤
        ψ ⁻¹ᵁ Proj.basicOpen (botHomIdeal K M).quotientGrading
          (Ideal.Quotient.mk (botHomIdeal K M).toIdeal (MvPolynomial.X a)) := fun x ↦ by
    obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((botHomIdeal K M).iSup_basicOpen_eq_top.symm ▸ TopologicalSpace.Opens.mem_top (ψ.base x))
    have hxa : x ∈ ψ ⁻¹ᵁ Proj.basicOpen (botHomIdeal K M).quotientGrading
        (Ideal.Quotient.mk (botHomIdeal K M).toIdeal (MvPolynomial.X a)) := ha
    obtain ⟨_, ⟨f, rfl⟩, hxf, hUle⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
        (Proj.isBasis_basicOpen L_K.quotientGrading)) hxa
    rw [Proj.basicOpen_eq_iSup_proj] at hxf
    obtain ⟨k, hxk⟩ := TopologicalSpace.Opens.mem_iSup.mp hxf
    have hproj_mem : GradedRing.proj L_K.quotientGrading k f ∈ L_K.quotientGrading k := by
      rw [GradedRing.proj_apply]; exact SetLike.coe_mem _
    obtain ⟨g, hg, hgk⟩ :=
      (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ L_K.toIdeal).mp hproj_mem
    obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (L_K.iSup_basicOpen_eq_top.symm ▸ TopologicalSpace.Opens.mem_top x)
    refine ⟨1 + k, Nat.add_pos_left Nat.one_pos k, MvPolynomial.X i * g,
      SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X K i) hg, a, ?_, ?_⟩
    · rw [map_mul, Proj.basicOpen_mul]; exact ⟨hxi, hgk ▸ hxk⟩
    · rw [map_mul, Proj.basicOpen_mul]
      refine inf_le_right.trans (le_trans ?_ hUle)
      rw [hgk, Proj.basicOpen_eq_iSup_proj L_K.quotientGrading f]
      exact le_iSup (fun j : ℕ ↦ Proj.basicOpen L_K.quotientGrading
        (GradedRing.proj L_K.quotientGrading j f)) k
  choose dx hdx hx hhx ax hmemx hlex using hpoint
  have _ : CompactSpace (Proj L_K.quotientGrading) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj L_K.quotientGrading ↘ Spec (.of K))
  let Ucov : Proj L_K.quotientGrading → Set (Proj L_K.quotientGrading) := fun x ↦
    (Proj.basicOpen L_K.quotientGrading (Ideal.Quotient.mk L_K.toIdeal (hx x)) : Set _)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover Ucov
    (fun x ↦ (Proj.basicOpen L_K.quotientGrading _).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hmemx x⟩)
  let eF := F.equivFin
  let pts : Fin F.card → Proj L_K.quotientGrading := fun α ↦ (eF.symm α).1
  have hcov : ⨆ α : Fin F.card,
      Proj.basicOpen L_K.quotientGrading (Ideal.Quotient.mk L_K.toIdeal (hx (pts α))) = ⊤ := by
    refine top_le_iff.mp fun y _ ↦ ?_
    obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨eF ⟨x, hxF⟩, by simpa [pts, Ucov] using hyx⟩
  choose n q hq hself hchart using fun α : Fin F.card ↦
    exists_chart_coords_of_basicOpen_le L_K ψ hψ_over (hdx (pts α)) (hx (pts α)) (hhx (pts α))
      (ax (pts α)) (hlex (pts α))
  exact ⟨F.card, fun α ↦ dx (pts α), fun α ↦ hdx (pts α), fun α ↦ hx (pts α),
    fun α ↦ hhx (pts α), fun α ↦ ax (pts α), hcov, n, q, hq, hself, hchart⟩

/-- A `PrimeSpectrum` basic open equal to `⊤` comes from a unit. -/
private theorem isUnit_of_primeSpectrum_basicOpen_eq_top {S : Type*} [CommRing S] {s : S}
    (hs : PrimeSpectrum.basicOpen s = ⊤) : IsUnit s := by
  by_contra hnu
  obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal (Ideal.span {s})
    (mt Ideal.span_singleton_eq_top.mp hnu)
  have hm_mem : (⟨m, hm.isPrime⟩ : PrimeSpectrum S) ∈ PrimeSpectrum.basicOpen s :=
    hs.symm ▸ TopologicalSpace.Opens.mem_top _
  exact hm_mem (hsm (Ideal.subset_span (Set.mem_singleton s)))

private theorem mem_specMap_preimage_basicOpen {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (r : R) (p : PrimeSpectrum S) :
    p ∈ Spec.map (CommRingCat.ofHom f) ⁻¹ᵁ PrimeSpectrum.basicOpen r ↔
      p ∈ PrimeSpectrum.basicOpen (f r) :=
  Iff.rfl

/-- Value of `awayMap` on a `botCoordHom` generator `Y_b`. -/
private theorem val_awayMap_botCoordHom {A : Type u} [CommRing A] {N M : ℕ}
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    {d₁ d₂ : ℕ} {h₁ h₂ x : MvPolynomial (Fin (N + 1)) A}
    (hh₁ : h₁ ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A d₁)
    (hh₂ : h₂ ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A d₂)
    (hx : Ideal.Quotient.mk L_A.toIdeal x =
      Ideal.Quotient.mk L_A.toIdeal h₁ * Ideal.Quotient.mk L_A.toIdeal h₂)
    (n : ℕ) (q : Fin (M + 1) → MvPolynomial (Fin (N + 1)) A)
    (hq : ∀ b, q b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A (n * d₁))
    (b : Fin (M + 1)) :
    (HomogeneousLocalization.awayMap L_A.quotientGrading
        (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_A.toIdeal hh₂) hx
        (botCoordHom L_A h₁ hh₁ n q hq
          (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X b)))).val =
      Localization.mk (Ideal.Quotient.mk L_A.toIdeal (q b * h₂ ^ n))
        (⟨Ideal.Quotient.mk L_A.toIdeal x ^ n, n, rfl⟩ :
          Submonoid.powers (Ideal.Quotient.mk L_A.toIdeal x)) := by
  rw [botCoordHom_mk_X, Away.mk, HomogeneousLocalization.val_awayMap_mk]
  simp only [map_mul, map_pow]

/-- Abstract Direction 1: equality of two `Away.lift` morphisms `Spec S ⟶ Proj (A[Y] ⧸ ⊥)`
normalized at `Y_{a₁}` and `Y_{a₂}` implies the algebraic unit and cocycle equations in `S`. -/
private theorem unit_and_cocycle_of_SpecMap_awayLift_eq
    {A S : Type u} [CommRing A] [CommRing S] {M : ℕ}
    (a₁ a₂ : Fin (M + 1))
    (θL θR : (MvPolynomial (Fin (M + 1)) A ⧸ (botHomIdeal A M).toIdeal) →+* S)
    (hL1 : θL (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a₁)) = 1)
    (hR1 : θR (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a₂)) = 1)
    (huL : IsUnit (θL (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a₁))))
    (huR : IsUnit (θR (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a₂))))
    (heq : Spec.map (CommRingCat.ofHom (Away.lift (botHomIdeal A M).quotientGrading θL huL)) ≫
          Proj.awayι (botHomIdeal A M).quotientGrading
            (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a₁))
            ((botHomIdeal A M).mk_X_mem_quotientGrading a₁) Nat.one_pos =
        Spec.map (CommRingCat.ofHom (Away.lift (botHomIdeal A M).quotientGrading θR huR)) ≫
          Proj.awayι (botHomIdeal A M).quotientGrading
            (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a₂))
            ((botHomIdeal A M).mk_X_mem_quotientGrading a₂) Nat.one_pos) :
    let mkB := Ideal.Quotient.mk (botHomIdeal A M).toIdeal
    θL (mkB (MvPolynomial.X a₂)) * θR (mkB (MvPolynomial.X a₁)) = 1 ∧
      ∀ b : Fin (M + 1), θL (mkB (MvPolynomial.X a₂)) * θR (mkB (MvPolynomial.X b)) =
        θL (mkB (MvPolynomial.X b)) := by
  intro mkB
  have huL' : IsUnit (θL (mkB (MvPolynomial.X a₂))) := by
    let D₂ := Proj.basicOpen (botHomIdeal A M).quotientGrading (mkB (MvPolynomial.X a₂))
    have hpre := congrArg (fun f ↦ f ⁻¹ᵁ D₂) heq
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage] at hpre
    have hRHS_top :
        Proj.awayι (botHomIdeal A M).quotientGrading (mkB (MvPolynomial.X a₂))
          ((botHomIdeal A M).mk_X_mem_quotientGrading a₂) Nat.one_pos ⁻¹ᵁ D₂ = ⊤ := by
      refine top_le_iff.mp fun x _ ↦ ?_
      change (Proj.awayι _ _ _ _).base x ∈ D₂
      dsimp only [D₂]
      rw [← Proj.opensRange_awayι (botHomIdeal A M).quotientGrading _
        ((botHomIdeal A M).mk_X_mem_quotientGrading a₂) Nat.one_pos]
      exact ⟨x, rfl⟩
    rw [hRHS_top, Scheme.Hom.preimage_top,
      Proj.awayι_preimage_basicOpen (botHomIdeal A M).quotientGrading
        ((botHomIdeal A M).mk_X_mem_quotientGrading a₁) Nat.one_pos
        ((botHomIdeal A M).mk_X_mem_quotientGrading a₂) Nat.one_pos] at hpre
    have helem : Away.lift (botHomIdeal A M).quotientGrading θL huL
        (Away.isLocalizationElem ((botHomIdeal A M).mk_X_mem_quotientGrading a₁)
          ((botHomIdeal A M).mk_X_mem_quotientGrading a₂)) =
        θL (mkB (MvPolynomial.X a₂)) := by
      have hu1 : huL.unit = 1 := Units.ext hL1
      change Away.lift (botHomIdeal A M).quotientGrading θL huL
        (Away.mk (botHomIdeal A M).quotientGrading
          ((botHomIdeal A M).mk_X_mem_quotientGrading a₁) 1
          (mkB (MvPolynomial.X a₂) ^ 1) _) = _
      simp [Away.lift_mk, hu1]
    refine isUnit_of_primeSpectrum_basicOpen_eq_top (top_le_iff.mp fun p _ ↦ ?_)
    have hp := hpre.symm ▸ TopologicalSpace.Opens.mem_top p
    rw [← helem]
    exact (mem_specMap_preimage_basicOpen _ _ p).mp hp
  rw [Proj.SpecMap_awayLift_awayι_eq θL
    ((botHomIdeal A M).mk_X_mem_quotientGrading a₁) Nat.one_pos
    ((botHomIdeal A M).mk_X_mem_quotientGrading a₂) Nat.one_pos huL huL'] at heq
  obtain ⟨c, hc⟩ := (Proj.SpecMap_awayLift_awayι_eq_iff θL θR
    ((botHomIdeal A M).mk_X_mem_quotientGrading a₂) huL' huR).mp heq
  have hc_val : (c : S) = θR (mkB (MvPolynomial.X a₁)) := by
    have h1 := hc 1 (mkB (MvPolynomial.X a₁)) ((botHomIdeal A M).mk_X_mem_quotientGrading a₁)
    rw [pow_one, hL1, mul_one] at h1
    exact h1.symm
  have hunit : θL (mkB (MvPolynomial.X a₂)) * θR (mkB (MvPolynomial.X a₁)) = 1 := by
    have h1 := hc 1 (mkB (MvPolynomial.X a₂)) ((botHomIdeal A M).mk_X_mem_quotientGrading a₂)
    rw [pow_one, hR1, hc_val] at h1
    rw [mul_comm]
    exact h1.symm
  refine ⟨hunit, fun b ↦ ?_⟩
  have h1 := hc 1 (mkB (MvPolynomial.X b)) ((botHomIdeal A M).mk_X_mem_quotientGrading b)
  rw [pow_one, hc_val] at h1
  calc θL (mkB (MvPolynomial.X a₂)) * θR (mkB (MvPolynomial.X b))
      = θL (mkB (MvPolynomial.X a₂)) *
          (θR (mkB (MvPolynomial.X a₁)) * θL (mkB (MvPolynomial.X b))) := by rw [h1]
    _ = (θL (mkB (MvPolynomial.X a₂)) * θR (mkB (MvPolynomial.X a₁))) *
          θL (mkB (MvPolynomial.X b)) := by ring
    _ = θL (mkB (MvPolynomial.X b)) := by rw [hunit, one_mul]

/-- Abstract Direction 2: if two `A`-algebra coordinate homomorphisms `θL, θR` satisfy the unit
and cocycle equations in `S`, their `Away.lift` morphisms into `Proj (A[Y] ⧸ ⊥)` agree. -/
private theorem SpecMap_awayLift_eq_of_unit_and_cocycle
    {A S : Type u} [CommRing A] [CommRing S] [Algebra A S] {M : ℕ}
    (a₁ a₂ : Fin (M + 1))
    (θL θR : (MvPolynomial (Fin (M + 1)) A ⧸ (botHomIdeal A M).toIdeal) →+* S)
    (hLC : ∀ c : A, θL (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.C c)) =
      algebraMap A S c)
    (hRC : ∀ c : A, θR (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.C c)) =
      algebraMap A S c)
    (huL : IsUnit (θL (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a₁))))
    (huR : IsUnit (θR (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a₂))))
    (hunit : θL (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a₂)) *
        θR (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a₁)) = 1)
    (hcoc : ∀ b : Fin (M + 1),
      θL (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a₂)) *
          θR (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X b)) =
        θL (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X b))) :
    Spec.map (CommRingCat.ofHom (Away.lift (botHomIdeal A M).quotientGrading θL huL)) ≫
        Proj.awayι (botHomIdeal A M).quotientGrading
          (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a₁))
          ((botHomIdeal A M).mk_X_mem_quotientGrading a₁) Nat.one_pos =
      Spec.map (CommRingCat.ofHom (Away.lift (botHomIdeal A M).quotientGrading θR huR)) ≫
        Proj.awayι (botHomIdeal A M).quotientGrading
          (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a₂))
          ((botHomIdeal A M).mk_X_mem_quotientGrading a₂) Nat.one_pos := by
  let mkB := Ideal.Quotient.mk (botHomIdeal A M).toIdeal
  let u : Sˣ := ⟨θL (mkB (MvPolynomial.X a₂)), θR (mkB (MvPolynomial.X a₁)),
    hunit, mul_comm (θL (mkB (MvPolynomial.X a₂))) (θR (mkB (MvPolynomial.X a₁))) ▸ hunit⟩
  have huL' : IsUnit (θL (mkB (MvPolynomial.X a₂))) := u.isUnit
  rw [Proj.SpecMap_awayLift_awayι_eq θL
    ((botHomIdeal A M).mk_X_mem_quotientGrading a₁) Nat.one_pos
    ((botHomIdeal A M).mk_X_mem_quotientGrading a₂) Nat.one_pos huL huL']
  refine (Proj.SpecMap_awayLift_awayι_eq_iff θL θR
    ((botHomIdeal A M).mk_X_mem_quotientGrading a₂) huL' huR).mpr ⟨u⁻¹, fun n z hz ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hz
  have hθL_eval : θL (mkB p) = MvPolynomial.eval₂ (algebraMap A S)
      (fun b ↦ θL (mkB (MvPolynomial.X b))) p :=
    RingHom.congr_fun
      (MvPolynomial.ringHom_ext (f := θL.comp mkB)
        (g := MvPolynomial.eval₂Hom (algebraMap A S) fun b ↦ θL (mkB (MvPolynomial.X b)))
        (fun c ↦ by simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]; exact hLC c)
        (fun b ↦ by simp)) p
  have hθR_eval : θR (mkB p) = MvPolynomial.eval₂ (algebraMap A S)
      (fun b ↦ θR (mkB (MvPolynomial.X b))) p :=
    RingHom.congr_fun
      (MvPolynomial.ringHom_ext (f := θR.comp mkB)
        (g := MvPolynomial.eval₂Hom (algebraMap A S) fun b ↦ θR (mkB (MvPolynomial.X b)))
        (fun c ↦ by simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]; exact hRC c)
        (fun b ↦ by simp)) p
  have hcoord : ∀ b,
      θR (mkB (MvPolynomial.X b)) = (↑u⁻¹ : S) * θL (mkB (MvPolynomial.X b)) := fun b ↦ by
    change θR (mkB (MvPolynomial.X b)) =
      θR (mkB (MvPolynomial.X a₁)) * θL (mkB (MvPolynomial.X b))
    rw [← hcoc b, ← mul_assoc, mul_comm (θR (mkB (MvPolynomial.X a₁))), hunit, one_mul]
  rw [hθR_eval, hθL_eval]
  have hfn : (fun b ↦ θR (mkB (MvPolynomial.X b))) =
      fun b ↦ (↑u⁻¹ : S) * θL (mkB (MvPolynomial.X b)) := funext hcoord
  rw [hfn, ((MvPolynomial.mem_homogeneousSubmodule n p).mp hp).eval₂_const_mul]

/-- Direction 1 (over `K`): on each overlap `D₊(h_α) ∩ D₊(h_β)` of a cover for `ψ`,
the homogeneous coordinates satisfy polynomial unit and cocycle identities modulo `L_K`. -/
private theorem exists_overlap_witnesses_of_morphism {K : Type u} [Field K] {N M : ℕ}
    (L_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    (ψ : Proj L_K.quotientGrading ⟶ Proj (botHomIdeal K M).quotientGrading)
    {r : ℕ} {d : Fin r → ℕ} (hd : ∀ α, 0 < d α)
    (h : Fin r → MvPolynomial (Fin (N + 1)) K)
    (hh : ∀ α, h α ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (d α))
    (a : Fin r → Fin (M + 1)) (n : Fin r → ℕ)
    (q : Fin r → Fin (M + 1) → MvPolynomial (Fin (N + 1)) K)
    (hq : ∀ α b, q α b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (n α * d α))
    (hself : ∀ α, q α (a α) = h α ^ n α)
    (hchart : ∀ α : Fin r,
      Proj.awayι L_K.quotientGrading (Ideal.Quotient.mk L_K.toIdeal (h α))
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_K.toIdeal (hh α)) (hd α) ≫ ψ =
        botChartMorphism L_K (h α) (hh α) (n α) (a α) (q α) (hq α) (hself α))
    (α β : Fin r) :
    (∃ m₁ : ℕ, (h α * h β) ^ m₁ *
      (q α (a β) * q β (a α) - h α ^ n α * h β ^ n β) ∈ L_K.toIdeal) ∧
    (∀ b : Fin (M + 1), ∃ m₂ : ℕ,
      (h α * h β) ^ m₂ * (q α (a β) * q β b - q α b * h β ^ n β) ∈ L_K.toIdeal) := by
  let mkL := Ideal.Quotient.mk L_K.toIdeal
  let mkB := Ideal.Quotient.mk (botHomIdeal K M).toIdeal
  let hmα := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_K.toIdeal (hh α)
  let hmβ := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_K.toIdeal (hh β)
  let jL := HomogeneousLocalization.awayMap L_K.quotientGrading hmβ (map_mul mkL (h α) (h β))
  let jR := HomogeneousLocalization.awayMap L_K.quotientGrading hmα
    ((map_mul mkL (h α) (h β)).trans (mul_comm _ _))
  let θL := jL.comp (botCoordHom L_K (h α) (hh α) (n α) (q α) (hq α))
  let θR := jR.comp (botCoordHom L_K (h β) (hh β) (n β) (q β) (hq β))
  have hL1 : θL (mkB (MvPolynomial.X (a α))) = 1 := by
    rw [RingHom.comp_apply, botCoordHom_self_eq_one L_K _ _ _ _ _ _ (hself α), map_one]
  have hR1 : θR (mkB (MvPolynomial.X (a β))) = 1 := by
    rw [RingHom.comp_apply, botCoordHom_self_eq_one L_K _ _ _ _ _ _ (hself β), map_one]
  have huL : IsUnit (θL (mkB (MvPolynomial.X (a α)))) := hL1.symm ▸ isUnit_one
  have huR : IsUnit (θR (mkB (MvPolynomial.X (a β)))) := hR1.symm ▸ isUnit_one
  have heq_mor :
      Spec.map (CommRingCat.ofHom (Away.lift (botHomIdeal K M).quotientGrading θL huL)) ≫
          Proj.awayι (botHomIdeal K M).quotientGrading (mkB (MvPolynomial.X (a α)))
            ((botHomIdeal K M).mk_X_mem_quotientGrading (a α)) Nat.one_pos =
        Spec.map (CommRingCat.ofHom (Away.lift (botHomIdeal K M).quotientGrading θR huR)) ≫
          Proj.awayι (botHomIdeal K M).quotientGrading (mkB (MvPolynomial.X (a β)))
            ((botHomIdeal K M).mk_X_mem_quotientGrading (a β)) Nat.one_pos := by
    let P := Proj.pullbackAwayιIso L_K.quotientGrading hmα (hd α) hmβ (hd β)
      (map_mul mkL (h α) (h β))
    have hpb := congrArg (fun f ↦ P.inv ≫ f ≫ ψ)
      (pullback.condition (f := Proj.awayι L_K.quotientGrading (mkL (h α)) hmα (hd α))
        (g := Proj.awayι L_K.quotientGrading (mkL (h β)) hmβ (hd β)))
    simp only [Category.assoc] at hpb
    rw [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc,
      hchart α, hchart β] at hpb
    dsimp only [botChartMorphism] at hpb
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, RingHom.comp_homogeneousLocalizationAwayLift,
      RingHom.comp_homogeneousLocalizationAwayLift] at hpb
    exact hpb
  obtain ⟨hunit_eq, hcoc_eq⟩ :=
    unit_and_cocycle_of_SpecMap_awayLift_eq (a α) (a β) θL θR hL1 hR1 huL huR heq_mor
  have hLval := val_awayMap_botCoordHom L_K (hh α) (hh β) (map_mul mkL (h α) (h β))
    (n α) (q α) (hq α)
  have hRval := val_awayMap_botCoordHom L_K (hh β) (hh α)
    ((map_mul mkL (h α) (h β)).trans (mul_comm _ _)) (n β) (q β) (hq β)
  constructor
  · have hv := congrArg HomogeneousLocalization.val hunit_eq
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
      RingHom.comp_apply, RingHom.comp_apply, hLval, hRval, Localization.mk_mul,
      ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := hv
    refine ⟨m + n α + n β, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h0 : mkL (h α * h β) ^ m *
        (mkL (q α (a β) * h β ^ n α) * mkL (q β (a α) * h α ^ n β) -
          mkL (h α * h β) ^ n α * mkL (h α * h β) ^ n β) = 0 := by
      rw [mul_sub]
      exact sub_eq_zero.mpr (by
        simpa only [Submonoid.coe_mul, OneMemClass.coe_one, one_mul, mul_one] using hm)
    have hfac := congrArg (fun z ↦ mkL (h α ^ n α * h β ^ n β) * z) h0
    rw [mul_zero] at hfac
    convert hfac using 1
    simp only [map_sub, map_mul, map_pow, pow_add]; ring
  · intro b
    have hv := congrArg HomogeneousLocalization.val (hcoc_eq b)
    rw [HomogeneousLocalization.val_mul, RingHom.comp_apply, RingHom.comp_apply,
      RingHom.comp_apply, hLval, hRval, hLval, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := hv
    refine ⟨m + 2 * n α + n β, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h0 : mkL (h α * h β) ^ m *
        (mkL (h α * h β) ^ n α *
            (mkL (q α (a β) * h β ^ n α) * mkL (q β b * h α ^ n β)) -
          (mkL (h α * h β) ^ n α * mkL (h α * h β) ^ n β) *
            mkL (q α b * h β ^ n α)) = 0 := by
      rw [mul_sub]
      exact sub_eq_zero.mpr (by simpa only [Submonoid.coe_mul] using hm)
    have hfac := congrArg (fun z ↦ mkL (h α ^ n α * h β ^ n β) * z) h0
    rw [mul_zero] at hfac
    convert hfac using 1
    simp only [map_sub, map_mul, map_pow, pow_add, two_mul]; ring

/-- Direction 2 (over any commutative ring `A`): polynomial unit and cocycle witnesses imply
that the local `botChartMorphism`s agree on the pullback `D₊(h₁) ×_{Proj L_A} D₊(h₂)`. -/
private theorem botChartMorphism_glue_of_overlap_witnesses {A : Type u} [CommRing A] {N M : ℕ}
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (h₁ h₂ : MvPolynomial (Fin (N + 1)) A)
    (hh₁ : h₁ ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A d₁)
    (hh₂ : h₂ ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A d₂)
    (a₁ a₂ : Fin (M + 1)) (n₁ n₂ : ℕ)
    (q₁ q₂ : Fin (M + 1) → MvPolynomial (Fin (N + 1)) A)
    (hq₁ : ∀ b, q₁ b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A (n₁ * d₁))
    (hq₂ : ∀ b, q₂ b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A (n₂ * d₂))
    (hself₁ : q₁ a₁ = h₁ ^ n₁) (hself₂ : q₂ a₂ = h₂ ^ n₂) {m₁ : ℕ}
    (hunit : (h₁ * h₂) ^ m₁ *
      (q₁ a₂ * q₂ a₁ - h₁ ^ n₁ * h₂ ^ n₂) ∈ L_A.toIdeal)
    {m₂ : Fin (M + 1) → ℕ}
    (hcoc : ∀ b, (h₁ * h₂) ^ m₂ b *
      (q₁ a₂ * q₂ b - q₁ b * h₂ ^ n₂) ∈ L_A.toIdeal) :
    pullback.fst
        (Proj.awayι L_A.quotientGrading (Ideal.Quotient.mk L_A.toIdeal h₁)
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_A.toIdeal hh₁) hd₁)
        (Proj.awayι L_A.quotientGrading (Ideal.Quotient.mk L_A.toIdeal h₂)
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_A.toIdeal hh₂) hd₂) ≫
        botChartMorphism L_A h₁ hh₁ n₁ a₁ q₁ hq₁ hself₁ =
      pullback.snd
        (Proj.awayι L_A.quotientGrading (Ideal.Quotient.mk L_A.toIdeal h₁)
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_A.toIdeal hh₁) hd₁)
        (Proj.awayι L_A.quotientGrading (Ideal.Quotient.mk L_A.toIdeal h₂)
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_A.toIdeal hh₂) hd₂) ≫
        botChartMorphism L_A h₂ hh₂ n₂ a₂ q₂ hq₂ hself₂ := by
  let mkL := Ideal.Quotient.mk L_A.toIdeal
  let mkB := Ideal.Quotient.mk (botHomIdeal A M).toIdeal
  let hm₁ := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_A.toIdeal hh₁
  let hm₂ := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_A.toIdeal hh₂
  let jL := HomogeneousLocalization.awayMap L_A.quotientGrading hm₂ (map_mul mkL h₁ h₂)
  let jR := HomogeneousLocalization.awayMap L_A.quotientGrading hm₁
    ((map_mul mkL h₁ h₂).trans (mul_comm _ _))
  let θL := jL.comp (botCoordHom L_A h₁ hh₁ n₁ q₁ hq₁)
  let θR := jR.comp (botCoordHom L_A h₂ hh₂ n₂ q₂ hq₂)
  have hLC : ∀ c : A, θL (mkB (MvPolynomial.C c)) = algebraMap A _ c := fun c ↦ by
    rw [RingHom.comp_apply, botCoordHom_mk_C]
    exact HomogeneousLocalization.awayMap_algebraMap hm₂ (map_mul mkL h₁ h₂) c
  have hRC : ∀ c : A, θR (mkB (MvPolynomial.C c)) = algebraMap A _ c := fun c ↦ by
    rw [RingHom.comp_apply, botCoordHom_mk_C]
    exact HomogeneousLocalization.awayMap_algebraMap hm₁
      ((map_mul mkL h₁ h₂).trans (mul_comm _ _)) c
  have huL : IsUnit (θL (mkB (MvPolynomial.X a₁))) :=
    (isUnit_botCoordHom_self L_A h₁ hh₁ n₁ a₁ q₁ hq₁ hself₁).map jL
  have huR : IsUnit (θR (mkB (MvPolynomial.X a₂))) :=
    (isUnit_botCoordHom_self L_A h₂ hh₂ n₂ a₂ q₂ hq₂ hself₂).map jR
  have hLval := val_awayMap_botCoordHom L_A hh₁ hh₂ (map_mul mkL h₁ h₂) n₁ q₁ hq₁
  have hRval := val_awayMap_botCoordHom L_A hh₂ hh₁
    ((map_mul mkL h₁ h₂).trans (mul_comm _ _)) n₂ q₂ hq₂
  have hunit_eq : θL (mkB (MvPolynomial.X a₂)) * θR (mkB (MvPolynomial.X a₁)) = 1 := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
      RingHom.comp_apply, RingHom.comp_apply, hLval, hRval, Localization.mk_mul,
      ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨⟨mkL (h₁ * h₂) ^ m₁, m₁, rfl⟩, ?_⟩
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hunit
    apply sub_eq_zero.mp
    have hfac := congrArg (fun z ↦ mkL (h₁ ^ n₂ * h₂ ^ n₁) * z) h0
    rw [mul_zero] at hfac
    convert hfac using 1
    simp only [Submonoid.coe_mul, OneMemClass.coe_one, one_mul, mul_one,
      map_sub, map_mul, map_pow]; ring
  have hcoc_eq : ∀ b, θL (mkB (MvPolynomial.X a₂)) * θR (mkB (MvPolynomial.X b)) =
      θL (mkB (MvPolynomial.X b)) := fun b ↦ by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, RingHom.comp_apply, RingHom.comp_apply,
      RingHom.comp_apply, hLval, hRval, hLval, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨⟨mkL (h₁ * h₂) ^ m₂ b, m₂ b, rfl⟩, ?_⟩
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hcoc b)
    apply sub_eq_zero.mp
    have hfac := congrArg (fun z ↦ mkL ((h₁ * h₂) ^ n₁ * h₁ ^ n₂ * h₂ ^ n₁) * z) h0
    rw [mul_zero] at hfac
    convert hfac using 1
    simp only [Submonoid.coe_mul, map_sub, map_mul, map_pow]; ring
  have hspec := SpecMap_awayLift_eq_of_unit_and_cocycle a₁ a₂ θL θR hLC hRC huL huR
    hunit_eq hcoc_eq
  let P := Proj.pullbackAwayιIso L_A.quotientGrading hm₁ hd₁ hm₂ hd₂
    (map_mul mkL h₁ h₂)
  rw [← cancel_epi P.inv, Proj.pullbackAwayιIso_inv_fst_assoc,
    Proj.pullbackAwayιIso_inv_snd_assoc]
  dsimp only [botChartMorphism]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, RingHom.comp_homogeneousLocalizationAwayLift,
    RingHom.comp_homogeneousLocalizationAwayLift]
  exact hspec

/-- Nullstellensatz covering witness (over `K`): if `D₊(h_α)` cover `Proj L_K.quotientGrading`,
then each variable power `(X j)^e` lies in `L_K + (h_α)`. -/
private theorem exists_cover_witnesses_of_iSup_eq_top {K : Type u} [Field K] {N r : ℕ}
    (L_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    {d : Fin r → ℕ} (h : Fin r → MvPolynomial (Fin (N + 1)) K)
    (hh : ∀ α, h α ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (d α))
    (hcov : ⨆ α : Fin r, Proj.basicOpen L_K.quotientGrading
      (Ideal.Quotient.mk L_K.toIdeal (h α)) = ⊤) (j : Fin (N + 1)) :
    ∃ (e : ℕ) (c : Fin r → MvPolynomial (Fin (N + 1)) K) (l : MvPolynomial (Fin (N + 1)) K),
      l ∈ L_K.toIdeal ∧ MvPolynomial.X j ^ e = l + ∑ α : Fin r, c α * h α := by
  let mkL := Ideal.Quotient.mk L_K.toIdeal
  have hrad : mkL (MvPolynomial.X j) ∈ (Ideal.span (Set.range (mkL ∘ h))).radical := by
    refine ProjectiveSpectrum.mem_radical_of_zeroLocus_subset
      (Ideal.homogeneous_span L_K.quotientGrading _ fun _ hx ↦ ?_)
      (HomogeneousIdeal.mem_irrelevant_of_mem L_K.quotientGrading Nat.one_pos
        (L_K.mk_X_mem_quotientGrading j)) fun x hx ↦ ?_
    · rcases hx with ⟨α, rfl⟩
      exact ⟨d α, TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_K.toIdeal (hh α)⟩
    · exfalso
      obtain ⟨α, hα⟩ := TopologicalSpace.Opens.mem_iSup.mp
        (hcov.symm ▸ TopologicalSpace.Opens.mem_top x)
      exact hα (hx (Ideal.subset_span ⟨α, rfl⟩))
  obtain ⟨e, he⟩ := hrad
  obtain ⟨f, hf⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp he
  choose c hc using fun α : Fin r ↦ Ideal.Quotient.mk_surjective (f α)
  have hdiff : MvPolynomial.X j ^ e - ∑ α : Fin r, c α * h α ∈ L_K.toIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_sum]
    refine sub_eq_zero.mpr (hf.symm.trans ?_)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_mul, hc α]; rfl
  exact ⟨e, c, MvPolynomial.X j ^ e - ∑ α : Fin r, c α * h α, hdiff, by ring⟩

/-- Converse covering criterion (over any ring `A`): polynomial witnesses for
`(X j)^e ∈ L_A + (h_α)` imply `⨆ α, D₊(h_α) = ⊤` on `Proj L_A.quotientGrading`. -/
private theorem iSup_basicOpen_eq_top_of_cover_witnesses {A : Type u} [CommRing A] {N r : ℕ}
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (h : Fin r → MvPolynomial (Fin (N + 1)) A)
    (hw : ∀ j : Fin (N + 1), ∃ (e : ℕ) (c : Fin r → MvPolynomial (Fin (N + 1)) A)
      (l : MvPolynomial (Fin (N + 1)) A),
      l ∈ L_A.toIdeal ∧ MvPolynomial.X j ^ e = l + ∑ α : Fin r, c α * h α) :
    ⨆ α : Fin r, Proj.basicOpen L_A.quotientGrading
      (Ideal.Quotient.mk L_A.toIdeal (h α)) = ⊤ := by
  refine top_le_iff.mp fun x _ ↦ ?_
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (L_A.iSup_basicOpen_eq_top.symm ▸ TopologicalSpace.Opens.mem_top x)
  obtain ⟨e, c, l, hl, heq⟩ := hw j
  by_contra hx
  have hall : ∀ α : Fin r,
      Ideal.Quotient.mk L_A.toIdeal (h α) ∈ x.asHomogeneousIdeal := fun α ↦ by
    by_contra hα
    exact hx (TopologicalSpace.Opens.mem_iSup.mpr ⟨α, hα⟩)
  have hpow : Ideal.Quotient.mk L_A.toIdeal (MvPolynomial.X j) ^ e ∈ x.asHomogeneousIdeal := by
    rw [← map_pow, heq, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hl, zero_add, map_sum]
    exact Ideal.sum_mem _ fun α _ ↦ by rw [map_mul]; exact Ideal.mul_mem_left _ _ (hall α)
  exact hj (x.isPrime.mem_of_pow_mem e hpow)

private theorem algebraMap_eq_awayMk_zero {R : Type u} [CommRing R] {N d : ℕ}
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (h : MvPolynomial (Fin (N + 1)) R)
    (hh : h ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R d) (c : R) :
    algebraMap R (Away L.quotientGrading (Ideal.Quotient.mk L.toIdeal h)) c =
      Away.mk L.quotientGrading (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L.toIdeal hh) 0
        (Ideal.Quotient.mk L.toIdeal (MvPolynomial.C c))
        (by
          rw [zero_smul]
          exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L.toIdeal
            (MvPolynomial.isHomogeneous_C _ c)) := by
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk]
  change (HomogeneousLocalization.fromZeroRingHom L.quotientGrading _
    (algebraMap R (L.quotientGrading 0) c)).val = _
  rw [HomogeneousLocalization.val_fromZeroRingHom]
  congr 1

private theorem awayMap_comp_botCoordHom {A B : Type u} [CommRing A] [CommRing B] {N M d : ℕ}
    (φ : A →+* B)
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (L_B : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B))
    (hLB : L_B.toIdeal = L_A.toIdeal.map (MvPolynomial.map φ))
    (hA : MvPolynomial (Fin (N + 1)) A)
    (hhA : hA ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A d)
    (n : ℕ) (qA : Fin (M + 1) → MvPolynomial (Fin (N + 1)) A)
    (hqA : ∀ b, qA b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A (n * d)) :
    (Away.map (projQuotientGradedMap φ L_A L_B hLB) (Ideal.Quotient.mk L_A.toIdeal hA)).comp
        (botCoordHom L_A hA hhA n qA hqA) =
      (botCoordHom L_B (MvPolynomial.map φ hA) (MvPolynomial.IsHomogeneous.map hhA φ) n
        (fun b ↦ MvPolynomial.map φ (qA b))
        (fun b ↦ MvPolynomial.IsHomogeneous.map (hqA b) φ)).comp
        (projQuotientGradedMap φ (botHomIdeal A M) (botHomIdeal B M)
          Ideal.map_bot.symm).toRingHom := by
  let fX := projQuotientGradedMap φ L_A L_B hLB
  let hmA := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_A.toIdeal hhA
  let hhB := MvPolynomial.IsHomogeneous.map hhA φ
  let hqB := fun b ↦ MvPolynomial.IsHomogeneous.map (hqA b) φ
  apply Ideal.Quotient.ringHom_ext; apply MvPolynomial.ringHom_ext
  · intro c
    change Away.map fX (Ideal.Quotient.mk L_A.toIdeal hA)
        (botCoordHom L_A hA hhA n qA hqA
          (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.C c))) =
      botCoordHom L_B (MvPolynomial.map φ hA) hhB n (fun b ↦ MvPolynomial.map φ (qA b)) hqB
        (Ideal.Quotient.mk (botHomIdeal B M).toIdeal (MvPolynomial.map φ (MvPolynomial.C c)))
    rw [MvPolynomial.map_C]
    have h0A : Ideal.Quotient.mk L_A.toIdeal (MvPolynomial.C c) ∈
        L_A.quotientGrading (0 • d) := by
      rw [zero_smul]
      exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_A.toIdeal
        (MvPolynomial.isHomogeneous_C _ c)
    have h1 := congrArg (Away.map fX (Ideal.Quotient.mk L_A.toIdeal hA))
      ((botCoordHom_mk_C L_A hA hhA n qA hqA c).trans (algebraMap_eq_awayMk_zero L_A hA hhA c))
    have h2 := Away.map_mk fX (Ideal.Quotient.mk L_A.toIdeal hA) hmA 0 _ h0A
    have hCeq : fX (Ideal.Quotient.mk L_A.toIdeal (MvPolynomial.C c)) =
        Ideal.Quotient.mk L_B.toIdeal (MvPolynomial.C (φ c)) := by
      change Ideal.Quotient.mk L_B.toIdeal (MvPolynomial.map φ (MvPolynomial.C c)) = _
      rw [MvPolynomial.map_C]
    have hmk0 : ∀ {x y : MvPolynomial (Fin (N + 1)) B ⧸ L_B.toIdeal} (hxy : x = y)
        (hx : x ∈ L_B.quotientGrading (0 • d)) (hy : y ∈ L_B.quotientGrading (0 • d)),
        Away.mk L_B.quotientGrading (fX.map_mem hmA) 0 x hx =
          Away.mk L_B.quotientGrading (fX.map_mem hmA) 0 y hy := by
      intro x y hxy hx hy; subst hxy; rfl
    have h3 := (botCoordHom_mk_C L_B _ hhB n _ hqB (φ c)).trans
      (algebraMap_eq_awayMk_zero L_B _ hhB (φ c))
    exact h1.trans (h2.trans ((hmk0 hCeq _ _).trans h3.symm))
  · intro b
    change Away.map fX (Ideal.Quotient.mk L_A.toIdeal hA)
        (botCoordHom L_A hA hhA n qA hqA
          (Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X b))) =
      botCoordHom L_B (MvPolynomial.map φ hA) hhB n (fun b ↦ MvPolynomial.map φ (qA b)) hqB
        (Ideal.Quotient.mk (botHomIdeal B M).toIdeal (MvPolynomial.map φ (MvPolynomial.X b)))
    rw [MvPolynomial.map_X]
    exact (congrArg (Away.map fX _) (botCoordHom_mk_X L_A hA hhA n qA hqA b)).trans
      ((Away.map_mk fX (Ideal.Quotient.mk L_A.toIdeal hA) hmA n _ _).trans
        (botCoordHom_mk_X L_B _ hhB n _ hqB b).symm)

/-- Base-change compatibility of `botChartMorphism` along `φ : A →+* B`. -/
private theorem botChartMorphism_baseChange {A B : Type u} [CommRing A] [CommRing B] {N M d : ℕ}
    (φ : A →+* B)
    (L_A : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (L_B : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B))
    (hLB : L_B.toIdeal = L_A.toIdeal.map (MvPolynomial.map φ))
    (hA : MvPolynomial (Fin (N + 1)) A)
    (hhA : hA ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A d)
    (n : ℕ) (a : Fin (M + 1)) (qA : Fin (M + 1) → MvPolynomial (Fin (N + 1)) A)
    (hqA : ∀ b, qA b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A (n * d))
    (hselfA : qA a = hA ^ n) :
    let hB := MvPolynomial.map φ hA
    let hhB : hB ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B d :=
      MvPolynomial.IsHomogeneous.map hhA φ
    let qB : Fin (M + 1) → MvPolynomial (Fin (N + 1)) B := fun b ↦ MvPolynomial.map φ (qA b)
    let hqB : ∀ b, qB b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) B (n * d) :=
      fun b ↦ MvPolynomial.IsHomogeneous.map (hqA b) φ
    let hselfB : qB a = hB ^ n := by dsimp only [qB, hB]; rw [hselfA, map_pow]
    Spec.map (CommRingCat.ofHom
        (Away.map (projQuotientGradedMap φ L_A L_B hLB) (Ideal.Quotient.mk L_A.toIdeal hA))) ≫
        botChartMorphism L_A hA hhA n a qA hqA hselfA =
      botChartMorphism L_B hB hhB n a qB hqB hselfB ≫
        fjProjQuotientBaseChange φ (botHomIdeal A M) (botHomIdeal B M) Ideal.map_bot.symm := by
  intro hB hhB qB hqB hselfB
  let fX := projQuotientGradedMap φ L_A L_B hLB
  let fP := projQuotientGradedMap φ (botHomIdeal A M) (botHomIdeal B M) Ideal.map_bot.symm
  let yA := Ideal.Quotient.mk (botHomIdeal A M).toIdeal (MvPolynomial.X a)
  let hyA := (botHomIdeal A M).mk_X_mem_quotientGrading a
  let θB := botCoordHom L_B hB hhB n qB hqB
  have hyEq : Ideal.Quotient.mk (botHomIdeal B M).toIdeal (MvPolynomial.X a) = fP yA := by
    change _ = Ideal.Quotient.mk _ (MvPolynomial.map φ (MvPolynomial.X a)); rw [MvPolynomial.map_X]
  have hRHS : ∀ (y : MvPolynomial (Fin (M + 1)) B ⧸ (botHomIdeal B M).toIdeal)
      (hy : y ∈ (botHomIdeal B M).quotientGrading 1) (hyeq : y = fP yA) (hu : IsUnit (θB y)),
      Spec.map (CommRingCat.ofHom (Away.lift (botHomIdeal B M).quotientGrading θB hu)) ≫
          Proj.awayι (botHomIdeal B M).quotientGrading y hy Nat.one_pos ≫
          Proj.map fP (irrelevant_le_map_projQuotientGradedMap φ (botHomIdeal A M)
            (botHomIdeal B M) Ideal.map_bot.symm) =
        Spec.map (CommRingCat.ofHom (Away.lift (botHomIdeal A M).quotientGrading
            (θB.comp fP.toRingHom)
            (by change IsUnit (θB (fP yA)); rw [← hyeq]; exact hu))) ≫
          Proj.awayι (botHomIdeal A M).quotientGrading yA hyA Nat.one_pos := by
    intro y hy hyeq hu; subst hyeq
    rw [Proj.awayι_comp_map (f := fP) _ Nat.one_pos yA hyA, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp, Away.lift_comp_map]
  dsimp only [botChartMorphism, fjProjQuotientBaseChange]
  rw [Category.assoc, hRHS _ _ hyEq _, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    RingHom.comp_homogeneousLocalizationAwayLift]
  congr 2; apply CommRingCat.hom_ext; simp only [CommRingCat.hom_ofHom]
  have hlift_eq : ∀ {g₁ g₂ :
      (MvPolynomial (Fin (M + 1)) A ⧸ (botHomIdeal A M).toIdeal) →+*
        Away L_B.quotientGrading (fX (Ideal.Quotient.mk L_A.toIdeal hA))}
      (hg : g₁ = g₂) (u₁ : IsUnit (g₁ yA)) (u₂ : IsUnit (g₂ yA)),
      Away.lift (botHomIdeal A M).quotientGrading g₁ u₁ =
        Away.lift (botHomIdeal A M).quotientGrading g₂ u₂ := by
    intro g₁ g₂ hg u₁ u₂; subst hg; rfl
  exact hlift_eq (awayMap_comp_botCoordHom φ L_A L_B hLB hA hhA n qA hqA) _ _

/-- Lift `p ∈ K[X]` with coefficients in `R' ⊆ K` to `R'[X]`, preserving homogeneity. -/
private theorem exists_lift_mvPolynomial_subring {K : Type u} [Field K] (R' : Subring K) {N : ℕ}
    (p : MvPolynomial (Fin (N + 1)) K) (hp : ∀ s ∈ p.support, p.coeff s ∈ R') :
    ∃ q : MvPolynomial (Fin (N + 1)) R', MvPolynomial.map R'.subtype q = p ∧
      (∀ d, p ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K d →
        q ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R' d) := by
  classical
  let q : MvPolynomial (Fin (N + 1)) R' :=
    ∑ s ∈ p.support.attach, MvPolynomial.monomial s.1 ⟨p.coeff s.1, hp s.1 s.2⟩
  have hmap : MvPolynomial.map R'.subtype q = p := by
    rw [map_sum]; conv_rhs => rw [MvPolynomial.as_sum p]; rw [← Finset.sum_attach p.support]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [MvPolynomial.map_monomial]; rfl
  refine ⟨q, hmap, fun d hdeg s hs ↦ hdeg fun h0 ↦ hs ?_⟩
  have := congrArg (fun f ↦ f.coeff s) hmap
  rw [MvPolynomial.coeff_map, h0] at this; exact Subtype.ext this

/-- Express `p ∈ L_R.map (MvPolynomial.map R.subtype)` as a finite `K[X]`-linear combination. -/
private theorem exists_finset_ideal_map_witness {K : Type u} [Field K] {R : Subring K} {N : ℕ}
    {L_R : Ideal (MvPolynomial (Fin (N + 1)) R)} {p : MvPolynomial (Fin (N + 1)) K}
    (hp : p ∈ L_R.map (MvPolynomial.map R.subtype)) :
    ∃ (S : Finset (MvPolynomial (Fin (N + 1)) R))
      (w : MvPolynomial (Fin (N + 1)) R → MvPolynomial (Fin (N + 1)) K),
      (∀ l ∈ S, l ∈ L_R) ∧ p = ∑ l ∈ S, w l * MvPolynomial.map R.subtype l := by
  classical
  obtain ⟨c, hc_supp, hc_sum⟩ := Submodule.mem_span_set.mp hp
  choose pre hpre_mem hpre_eq using fun x : c.support ↦ hc_supp x.2
  refine ⟨c.support.attach.image pre, fun l ↦ c (MvPolynomial.map R.subtype l),
    fun l hl ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hl; exact hpre_mem x, ?_⟩
  rw [Finset.sum_image (fun x _ y _ hxy ↦ Subtype.ext ((hpre_eq x).symm.trans
    (congrArg (MvPolynomial.map R.subtype) hxy |>.trans (hpre_eq y)))),
    ← hc_sum, Finsupp.sum, ← Finset.sum_attach c.support]
  exact Finset.sum_congr rfl fun x _ ↦ by simp only [hpre_eq x, smul_eq_mul]

/-- The finite set of all nonzero coefficients of a multivariate polynomial. -/
private noncomputable def polyCoeffs {K : Type u} [Field K] {N : ℕ}
    (p : MvPolynomial (Fin (N + 1)) K) : Finset K := by classical exact p.support.image p.coeff

private theorem coeff_mem_of_polyCoeffs_subset {K : Type u} [Field K] {N : ℕ} {R' : Subring K}
    {T : Finset K} (hTR' : (T : Set K) ⊆ R') {p : MvPolynomial (Fin (N + 1)) K}
    (hp : polyCoeffs p ⊆ T) : ∀ s ∈ p.support, p.coeff s ∈ R' := by
  classical exact fun s hs ↦ hTR' (hp (Finset.mem_image_of_mem p.coeff hs))

/-- Spread out a `Spec K`-morphism `ψ : Proj L_K.quotientGrading ⟶ Proj (botHomIdeal K M)` to a
finitely generated `ℤ`-subring `R' ⊆ K` containing `R`. -/
private theorem exists_subring_spreadOut_morphism {K : Type u} [Field K]
    (R : Subring K) [Algebra.FiniteType ℤ R] {N M : ℕ}
    (L_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (L_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    (hLK : L_K.toIdeal = L_R.toIdeal.map (MvPolynomial.map R.subtype))
    (ψ : Proj L_K.quotientGrading ⟶ Proj (botHomIdeal K M).quotientGrading)
    (hψ_over : ψ ≫ (Proj (botHomIdeal K M).quotientGrading ↘ Spec (.of K)) =
      (Proj L_K.quotientGrading ↘ Spec (.of K))) :
    ∃ (R' : Subring K) (hRR' : R ≤ R') (_ : Algebra.FiniteType ℤ R')
      (L_R' : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R'))
      (_ : L_R'.toIdeal = L_R.toIdeal.map (MvPolynomial.map (Subring.inclusion hRR')))
      (hLK' : L_K.toIdeal = L_R'.toIdeal.map (MvPolynomial.map R'.subtype))
      (ψ' : Proj L_R'.quotientGrading ⟶ Proj (botHomIdeal R' M).quotientGrading),
      fjProjQuotientBaseChange R'.subtype L_R' L_K hLK' ≫ ψ' =
        ψ ≫ fjProjQuotientBaseChange R'.subtype (botHomIdeal R' M) (botHomIdeal K M)
          Ideal.map_bot.symm := by
  classical
  obtain ⟨r, d, hd, h, hh, a, hcov, n, q, hq, hself, hchart⟩ :=
    exists_finite_homogeneous_cover_of_morphism L_K ψ hψ_over
  choose eCov cCov lCov hlCov_mem hlCov_eq using fun j : Fin (N + 1) ↦
    exists_cover_witnesses_of_iSup_eq_top L_K h hh hcov j
  choose SCov wCov hSCov_mem hwCov_eq using fun j : Fin (N + 1) ↦
    exists_finset_ideal_map_witness (hLK ▸ hlCov_mem j)
  have hov := fun α β : Fin r ↦
    exists_overlap_witnesses_of_morphism L_K ψ hd h hh a n q hq hself hchart α β
  choose mUnit hmUnit using fun α β : Fin r ↦ (hov α β).1
  choose SUnit wUnit hSUnit_mem hwUnit_eq using fun α β : Fin r ↦
    exists_finset_ideal_map_witness (hLK ▸ hmUnit α β)
  choose mCoc hmCoc using fun (α β : Fin r) (b : Fin (M + 1)) ↦ (hov α β).2 b
  choose SCoc wCoc hSCoc_mem hwCoc_eq using fun (α β : Fin r) (b : Fin (M + 1)) ↦
    exists_finset_ideal_map_witness (hLK ▸ hmCoc α β b)
  let T : Finset K :=
    (Finset.univ.biUnion fun α : Fin r ↦ polyCoeffs (h α)) ∪
    (Finset.univ.biUnion fun α : Fin r ↦
      Finset.univ.biUnion fun b : Fin (M + 1) ↦ polyCoeffs (q α b)) ∪
    (Finset.univ.biUnion fun j : Fin (N + 1) ↦
      (Finset.univ.biUnion fun α : Fin r ↦ polyCoeffs (cCov j α)) ∪
        ((SCov j).biUnion fun l ↦ polyCoeffs (wCov j l))) ∪
    (Finset.univ.biUnion fun α : Fin r ↦ Finset.univ.biUnion fun β : Fin r ↦
      (SUnit α β).biUnion fun l ↦ polyCoeffs (wUnit α β l)) ∪
    (Finset.univ.biUnion fun α : Fin r ↦ Finset.univ.biUnion fun β : Fin r ↦
      Finset.univ.biUnion fun b : Fin (M + 1) ↦
        (SCoc α β b).biUnion fun l ↦ polyCoeffs (wCoc α β b l))
  let R' : Subring K := R ⊔ Subring.closure (T : Set K)
  have hRR' : R ≤ R' := le_sup_left
  have hFT' : Algebra.FiniteType ℤ R' := finiteType_sup_closure_finset R T
  have hTR' : (T : Set K) ⊆ R' := fun x hx ↦
    (le_sup_right : Subring.closure (T : Set K) ≤ R') (Subring.subset_closure hx)
  let inc : R →+* R' := Subring.inclusion hRR'
  let L_R' : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R') :=
    L_R.map (mvPolynomialGradedMap inc)
  have hLR'_eq : L_R'.toIdeal = L_R.toIdeal.map (MvPolynomial.map inc) := rfl
  have hLK' : L_K.toIdeal = L_R'.toIdeal.map (MvPolynomial.map R'.subtype) := by
    rw [hLK, hLR'_eq, Ideal.map_map]
    congr 1; exact RingHom.ext fun p ↦ (MvPolynomial.map_map inc R'.subtype p).symm
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin (N + 1)) R'.subtype) :=
    MvPolynomial.map_injective R'.subtype Subtype.val_injective
  have hhLift_ex : ∀ α : Fin r, ∃ h' : MvPolynomial (Fin (N + 1)) R',
      MvPolynomial.map R'.subtype h' = h α ∧
      h' ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R' (d α) := fun α ↦ by
    obtain ⟨h', hm, hdeg⟩ := exists_lift_mvPolynomial_subring R' (h α)
      (coeff_mem_of_polyCoeffs_subset hTR' fun x hx ↦ by
        simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inl (Or.inl ⟨α, hx⟩))))
    exact ⟨h', hm, hdeg (d α) (hh α)⟩
  choose h' hh'_map hh'_deg using hhLift_ex
  have hqLift_ex : ∀ (α : Fin r) (b : Fin (M + 1)), ∃ q' : MvPolynomial (Fin (N + 1)) R',
      MvPolynomial.map R'.subtype q' = q α b ∧
      q' ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R' (n α * d α) := fun α b ↦ by
    obtain ⟨q', hm, hdeg⟩ := exists_lift_mvPolynomial_subring R' (q α b)
      (coeff_mem_of_polyCoeffs_subset hTR' fun x hx ↦ by
        simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨α, b, hx⟩))))
    exact ⟨q', hm, hdeg (n α * d α) (hq α b)⟩
  choose q' hq'_map hq'_deg using hqLift_ex
  have hself' : ∀ α : Fin r, q' α (a α) = h' α ^ n α := fun α ↦ hinj <| by
    rw [hq'_map, map_pow, hh'_map, hself α]
  have hlift_mem : ∀ (p' : MvPolynomial (Fin (N + 1)) R')
      (S : Finset (MvPolynomial (Fin (N + 1)) R))
      (w : MvPolynomial (Fin (N + 1)) R → MvPolynomial (Fin (N + 1)) K),
      (∀ l ∈ S, l ∈ L_R.toIdeal) → (∀ l ∈ S, polyCoeffs (w l) ⊆ T) →
      MvPolynomial.map R'.subtype p' = ∑ l ∈ S, w l * MvPolynomial.map R.subtype l →
      p' ∈ L_R'.toIdeal := by
    intro p' S w hS hw hpeq
    choose w' hw' using fun l : S ↦
      exists_lift_mvPolynomial_subring R' (w l.1) (coeff_mem_of_polyCoeffs_subset hTR' (hw l.1 l.2))
    have hp'_eq : p' = ∑ l ∈ S.attach, w' l * MvPolynomial.map inc l.1 := hinj <| by
      rw [hpeq, map_sum, ← Finset.sum_attach S]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, (hw' l).1, MvPolynomial.map_map]; rfl
    rw [hp'_eq, hLR'_eq]
    exact Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hS l.1 l.2))
  have hcov' : ⨆ α : Fin r, Proj.basicOpen L_R'.quotientGrading
      (Ideal.Quotient.mk L_R'.toIdeal (h' α)) = ⊤ := by
    refine iSup_basicOpen_eq_top_of_cover_witnesses L_R' h' fun j ↦ ?_
    choose c' hc' using fun α : Fin r ↦ exists_lift_mvPolynomial_subring R' (cCov j α)
      (coeff_mem_of_polyCoeffs_subset hTR' fun x hx ↦ by
        simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inr ⟨j, Or.inl ⟨α, hx⟩⟩)))
    let l' := MvPolynomial.X j ^ eCov j - ∑ α : Fin r, c' α * h' α
    have hl'_mem : l' ∈ L_R'.toIdeal :=
      hlift_mem l' (SCov j) (wCov j) (hSCov_mem j) (fun l hl x hx ↦ by
        simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inr ⟨j, Or.inr ⟨l, hl, hx⟩⟩))) (by
          dsimp only [l']
          rw [map_sub, map_pow, MvPolynomial.map_X, map_sum, ← hwCov_eq j, hlCov_eq j]
          have hsum : ∑ α : Fin r, MvPolynomial.map R'.subtype (c' α * h' α) =
              ∑ α : Fin r, cCov j α * h α :=
            Finset.sum_congr rfl fun α _ ↦ by rw [map_mul, (hc' α).1, hh'_map α]
          rw [hsum]; ring)
    exact ⟨eCov j, c', l', hl'_mem, by dsimp only [l']; ring⟩
  have hunit' : ∀ α β : Fin r, (h' α * h' β) ^ mUnit α β *
      (q' α (a β) * q' β (a α) - h' α ^ n α * h' β ^ n β) ∈ L_R'.toIdeal := fun α β ↦
    hlift_mem _ (SUnit α β) (wUnit α β) (hSUnit_mem α β) (fun l hl x hx ↦ by
      simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨α, β, l, hl, hx⟩)) (by
        simp only [map_mul, map_sub, map_pow, hh'_map, hq'_map]; exact hwUnit_eq α β)
  have hcoc' : ∀ (α β : Fin r) (b : Fin (M + 1)), (h' α * h' β) ^ mCoc α β b *
      (q' α (a β) * q' β b - q' α b * h' β ^ n β) ∈ L_R'.toIdeal := fun α β b ↦
    hlift_mem _ (SCoc α β b) (wCoc α β b) (hSCoc_mem α β b) (fun l hl x hx ↦ by
      simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact Or.inr ⟨α, β, b, l, hl, hx⟩) (by
        simp only [map_mul, map_sub, map_pow, hh'_map, hq'_map]; exact hwCoc_eq α β b)
  let 𝒰' := projOpenCoverOfBasicOpen L_R'.quotientGrading
    (fun α : Fin r ↦ Ideal.Quotient.mk L_R'.toIdeal (h' α))
    (fun α ↦ TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_R'.toIdeal (hh'_deg α)) hd hcov'
  let ψ' : Proj L_R'.quotientGrading ⟶ Proj (botHomIdeal R' M).quotientGrading :=
    𝒰'.glueMorphisms
      (fun α ↦ botChartMorphism L_R' (h' α) (hh'_deg α) (n α) (a α)
        (q' α) (hq'_deg α) (hself' α))
      (fun α β ↦ botChartMorphism_glue_of_overlap_witnesses L_R' (hd α) (hd β)
        (h' α) (h' β) (hh'_deg α) (hh'_deg β) (a α) (a β) (n α) (n β)
        (q' α) (q' β) (hq'_deg α) (hq'_deg β) (hself' α) (hself' β)
        (hunit' α β) (hcoc' α β))
  refine ⟨R', hRR', hFT', L_R', hLR'_eq, hLK', ψ', ?_⟩
  let fX := projQuotientGradedMap R'.subtype L_R' L_K hLK'
  let 𝒰K := projOpenCoverOfBasicOpen L_K.quotientGrading
    (fun α : Fin r ↦ fX (Ideal.Quotient.mk L_R'.toIdeal (h' α)))
    (fun α ↦ TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_K.toIdeal
      (MvPolynomial.IsHomogeneous.map (hh'_deg α) R'.subtype)) hd
    (by
      have harg : ∀ α : Fin r, fX (Ideal.Quotient.mk L_R'.toIdeal (h' α)) =
          Ideal.Quotient.mk L_K.toIdeal (h α) := fun α ↦
        congrArg (Ideal.Quotient.mk L_K.toIdeal) (hh'_map α)
      simpa only [harg] using hcov)
  refine 𝒰K.hom_ext _ _ fun α₀ ↦ ?_
  let α : Fin r := α₀
  change Proj.awayι L_K.quotientGrading (fX (Ideal.Quotient.mk L_R'.toIdeal (h' α))) _ (hd α) ≫
      Proj.map fX (irrelevant_le_map_projQuotientGradedMap R'.subtype L_R' L_K hLK') ≫ ψ' =
    Proj.awayι L_K.quotientGrading (fX (Ideal.Quotient.mk L_R'.toIdeal (h' α))) _ (hd α) ≫
      ψ ≫ fjProjQuotientBaseChange R'.subtype (botHomIdeal R' M) (botHomIdeal K M)
        Ideal.map_bot.symm
  rw [← Category.assoc, Proj.awayι_comp_map (f := fX)
    (irrelevant_le_map_projQuotientGradedMap R'.subtype L_R' L_K hLK') (hd α)
    (Ideal.Quotient.mk L_R'.toIdeal (h' α))
    (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_R'.toIdeal (hh'_deg α)), Category.assoc]
  have hglue : Proj.awayι L_R'.quotientGrading (Ideal.Quotient.mk L_R'.toIdeal (h' α))
        (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_R'.toIdeal (hh'_deg α)) (hd α) ≫ ψ' =
      botChartMorphism L_R' (h' α) (hh'_deg α) (n α) (a α) (q' α) (hq'_deg α) (hself' α) :=
    𝒰'.ι_glueMorphisms _ _ α
  rw [hglue, botChartMorphism_baseChange R'.subtype L_R' L_K hLK' (h' α) (hh'_deg α) (n α) (a α)
    (q' α) (hq'_deg α) (hself' α), ← Category.assoc]
  congr 1
  have hcongr : ∀ {h₁ h₂ : MvPolynomial (Fin (N + 1)) K} (hh_eq : h₁ = h₂)
      (hh₁ : h₁ ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (d α))
      (hh₂ : h₂ ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (d α))
      {q₁ q₂ : Fin (M + 1) → MvPolynomial (Fin (N + 1)) K} (hq_eq : q₁ = q₂)
      (hq₁ : ∀ b, q₁ b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (n α * d α))
      (hq₂ : ∀ b, q₂ b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (n α * d α))
      (hs₁ : q₁ (a α) = h₁ ^ n α) (hs₂ : q₂ (a α) = h₂ ^ n α),
      Proj.awayι L_K.quotientGrading (Ideal.Quotient.mk L_K.toIdeal h₂)
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_K.toIdeal hh₂) (hd α) ≫ ψ =
        botChartMorphism L_K h₂ hh₂ (n α) (a α) q₂ hq₂ hs₂ →
      botChartMorphism L_K h₁ hh₁ (n α) (a α) q₁ hq₁ hs₁ =
        Proj.awayι L_K.quotientGrading (Ideal.Quotient.mk L_K.toIdeal h₁)
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L_K.toIdeal hh₁) (hd α) ≫ ψ := by
    intro h₁ h₂ hh_eq hh₁ hh₂ q₁ q₂ hq_eq hq₁ hq₂ hs₁ hs₂ hc
    subst hh_eq; subst hq_eq; exact hc.symm
  exact hcongr (hh'_map α) _ (hh α) (funext (hq'_map α)) _ (hq α) _ (hself α) (hchart α)

end LineBundleSpreadHelpers

/-- **Spreading out a globally generated line bundle.** Let `R ⊆ K` be a finitely generated
`ℤ`-subring of a field `K`, let `L_R ⊆ R[X]` be a homogeneous ideal with base change
`L_K = L_R · K[X]`, and let `G` be a globally generated invertible sheaf on
`Proj L_K.quotientGrading`. Then there exists a finitely generated `ℤ`-subring `R' ⊆ K`
containing `R` and a globally generated invertible sheaf `G'` on `Proj L_R'.quotientGrading`
whose pullback along `fjProjQuotientBaseChange R'.subtype L_R' L_K hLK'` is isomorphic to `G`. -/
theorem exists_subring_spreadOut_globallyGenerated {K : Type u} [Field K]
    (R : Subring K) [Algebra.FiniteType ℤ R] {N : ℕ}
    (L_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (L_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    (hLK : L_K.toIdeal = L_R.toIdeal.map (MvPolynomial.map R.subtype))
    (G : InvertibleSheaf (Proj L_K.quotientGrading)) (hG : G.IsGloballyGenerated) :
    ∃ (R' : Subring K) (hRR' : R ≤ R')
      (_ : Algebra.FiniteType ℤ R')
      (L_R' : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R'))
      (_ : L_R'.toIdeal = L_R.toIdeal.map (MvPolynomial.map (Subring.inclusion hRR')))
      (hLK' : L_K.toIdeal = L_R'.toIdeal.map (MvPolynomial.map R'.subtype))
      (G' : InvertibleSheaf (Proj L_R'.quotientGrading)),
      G'.IsGloballyGenerated ∧
      Nonempty (((InvertibleSheaf.pullback
        (fjProjQuotientBaseChange R'.subtype L_R' L_K hLK')).obj G').obj ≅ G.obj) := by
  obtain ⟨M, ψ, hψ_over, ⟨isoK⟩⟩ :=
    exists_morphism_to_projBot_of_globallyGenerated L_K G hG
  obtain ⟨R', hRR', hFT', L_R', hLR'_eq, hLK', ψ', hcomm⟩ :=
    exists_subring_spreadOut_morphism R L_R L_K hLK ψ hψ_over
  refine ⟨R', hRR', hFT', L_R', hLR'_eq, hLK',
    (InvertibleSheaf.pullback ψ').obj (projBotTwistingOne R' M),
    isGloballyGenerated_pullback ψ' (isGloballyGenerated_projBotTwistingOne R' M), ?_⟩
  let pX := fjProjQuotientBaseChange R'.subtype L_R' L_K hLK'
  let pP := fjProjQuotientBaseChange R'.subtype (botHomIdeal R' M) (botHomIdeal K M)
    Ideal.map_bot.symm
  let L₁ := (projBotTwistingOne R' M).obj
  exact ⟨(Scheme.Modules.pullbackComp pX ψ').app L₁ ≪≫
    eqToIso (congrArg (fun f ↦ (Scheme.Modules.pullback f).obj L₁) hcomm) ≪≫
    ((Scheme.Modules.pullbackComp ψ pP).app L₁).symm ≪≫
    (Scheme.Modules.pullback ψ).mapIso
      (projQuotientBaseChangePullbackTwistingSheafIso R'.subtype (botHomIdeal R' M)
        (botHomIdeal K M) Ideal.map_bot.symm 1) ≪≫ isoK⟩

end AlgebraicGeometry

end
