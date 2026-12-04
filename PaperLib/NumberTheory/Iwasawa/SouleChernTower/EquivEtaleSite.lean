/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.GoingUp
public import TauCeti.AlgebraicGeometry.FiniteEtale.Kummer
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.AlgebraicGeometry.Sites.Etale.Localization
public import TauCeti.AlgebraicGeometry.Sites.Etale.ModuleSheaf
public import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
public import TauCeti.CategoryTheory.Sites.ComparableTopologies
public import TauCeti.CategoryTheory.Sites.EpiMono
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic

/-!
# Small Étale Kummer Sequence, Equivariant Projective Space, and Equivariant Geometric Points

Following A. Grothendieck (SGA 4, Exposés IV & VIII; *Bull. Soc. Math. France* **86** (1958),
137–154) and C. Soulé (*Invent. Math.* **55** (1979), 251–295, §II.2), this module constructs
unconditionally on top of Mathlib and TauCeti:

1. **Small Étale Sheaves $\mathbb{G}_{m, S}$ and $\mu_{n, S}$ and the Exact Kummer Sequence**:
   restricts `Scheme.Gm` and `Scheme.mu` from the big fpqc site to the small étale site
   `(S.Etale, smallEtaleTopology S)`,
   proves kernel exactness (`isLimitEtaleMuKernelFork`), proves local surjectivity of the $n$-th
   power map via `TauCeti.standardTameCover` whenever `IsUnit (n : Γ(S, ⊤))`
   (`shortExact_etaleKummerSequence`), and constructs the Kummer connecting homomorphism
   `etaleKummerDelta : Sheaf.H (gmEtaleSheaf S) q →+ Sheaf.H (muEtaleSheaf S n) (q + 1)` together
   with its long exact sequence and modulus-divisibility transition maps.
2. **Equivariant Projective Space $\mathbb{P}^{N-1}_R = \mathrm{Proj}(\mathrm{Sym}_R(R^N))$**:
   constructs `projSpaceScheme R N`, its proper structural morphism `projSpaceToSpec R N`, the
   canonical `GL (Fin N) R`-action `glProjAction R N` fixing `projSpaceToSpec R N`, functorial
   base change `projSpaceBaseChangeIso R S N`, the standard $N$-chart affine open cover
   `projBasicOpen R N i`, and the explicit $\mathcal{O}(1)$ transition unit $1$-cocycle
   `projO1TransitionUnit R N i j` satisfying the exact Čech cocycle law on triple overlaps.
3. **$H$-Equivariant Conservative Geometric Points**:
   for any discrete group $H$ acting by scheme automorphisms on $X$, constructs the $u$-small
   $H$-equivariant conservative family of geometric points `equivGeomPointHom X ρ` indexed by
   `X × H` and proves conservativity (`jointlyReflectIsomorphisms_equivGeomPointHom`).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open TopologicalSpace TauCeti TauCeti.AlgebraicGeometry.Scheme TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite

universe u w

/-! ### 1. Small Étale Kummer Short Exact Sequence and Connecting Homomorphism -/

section SmallEtaleKummer

variable (S : Scheme.{u})

/-- The over-site étale topology is coarser than the over-site fpqc topology
(`\label{def:sct-ees-kummer}`). -/
theorem etaleTopology_over_le_fpqcTopology_over :
    etaleTopology.over S ≤ fpqcTopology.over S := by
  intro Y R hR
  rw [GrothendieckTopology.mem_over_iff] at hR ⊢
  exact (etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology) Y.left hR

/-- Restriction functor from sheaves on the big fpqc site over `S` to sheaves on the small étale
site `(S.Etale, smallEtaleTopology S)` (`\label{def:sct-ees-kummer}`). -/
@[expose] def fpqcToSmallEtale (A : Type*) [Category* A] :
    Sheaf (fpqcTopology.over S) A ⥤ Sheaf (smallEtaleTopology S) A :=
  have : (𝟭 (Over S)).IsContinuous (etaleTopology.over S) (fpqcTopology.over S) :=
    TauCeti.CategoryTheory.isContinuous_id_of_le (etaleTopology_over_le_fpqcTopology_over S)
  (𝟭 (Over S)).sheafPushforwardContinuous A (etaleTopology.over S) (fpqcTopology.over S) ⋙
    (Etale.forget S).sheafPushforwardContinuous A (smallEtaleTopology S) (etaleTopology.over S)

/-- The multiplicative group sheaf `𝔾_{m, S}` on the small étale site of `S`, sending an étale
`S`-scheme `U ⟶ S` to `Additive Γ(U, ⊤)ˣ` (`\label{def:sct-ees-kummer}`). -/
@[expose] def gmEtaleSheaf : Sheaf (smallEtaleTopology S) AddCommGrpCat.{u} :=
  (fpqcToSmallEtale S AddCommGrpCat.{u}).obj (Gm S)

/-- The sheaf `μ_{n, S}` of `n`-th roots of unity on the small étale site of `S`
(`\label{def:sct-ees-kummer}`). -/
@[expose] def muEtaleSheaf (n : ℕ) : Sheaf (smallEtaleTopology S) AddCommGrpCat.{u} :=
  (fpqcToSmallEtale S AddCommGrpCat.{u}).obj (mu S n)

/-- The `n`-th power endomorphism `𝔾_{m, S} ⟶ 𝔾_{m, S}` on the small étale site
(`\label{def:sct-ees-kummer}`). -/
@[expose] def etalePowHom (n : ℕ) : gmEtaleSheaf S ⟶ gmEtaleSheaf S :=
  (fpqcToSmallEtale S AddCommGrpCat.{u}).map (powHom S n)

/-- The canonical inclusion `μ_{n, S} ⟶ 𝔾_{m, S}` on the small étale site
(`\label{def:sct-ees-kummer}`). -/
@[expose] def etaleMuToGm (n : ℕ) : muEtaleSheaf S n ⟶ gmEtaleSheaf S :=
  (fpqcToSmallEtale S AddCommGrpCat.{u}).map (muToGm S n)

/-- Sections of `gmEtaleSheaf S` over `U : S.Etale` are `Additive Γ(U.left, ⊤)ˣ`
(`\label{def:sct-ees-kummer}`). -/
lemma gmEtaleSheaf_obj (U : S.Etale) :
    (gmEtaleSheaf S).obj.obj (op U) = AddCommGrpCat.of (Additive Γ(U.left, ⊤)ˣ) := rfl

/-- Sections of `muEtaleSheaf S n` over `U : S.Etale` are `Additive (rootsOfUnity n Γ(U.left, ⊤))`
(`\label{def:sct-ees-kummer}`). -/
lemma muEtaleSheaf_obj (n : ℕ) (U : S.Etale) :
    (muEtaleSheaf S n).obj.obj (op U) =
      AddCommGrpCat.of (Additive (rootsOfUnity n Γ(U.left, ⊤))) := rfl

@[simp]
lemma gmEtaleSheaf_map_apply {U V : S.Etale} (f : U ⟶ V) (u : Additive Γ(V.left, ⊤)ˣ) :
    (gmEtaleSheaf S).obj.map f.op u =
      Additive.ofMul (Units.map f.left.appTop.hom.toMonoidHom u.toMul) := rfl

@[simp]
lemma etalePowHom_app_apply (n : ℕ) (U : S.Etale) (u : Additive Γ(U.left, ⊤)ˣ) :
    (etalePowHom S n).hom.app (op U) u = Additive.ofMul (u.toMul ^ n) :=
  powHom_app_apply S n ((Etale.forget S).obj U) u

@[simp]
lemma etaleMuToGm_app_apply (n : ℕ) (U : S.Etale)
    (u : Additive (rootsOfUnity n Γ(U.left, ⊤))) :
    (etaleMuToGm S n).hom.app (op U) u = Additive.ofMul (u.toMul : Γ(U.left, ⊤)ˣ) :=
  muToGm_app_apply S n ((Etale.forget S).obj U) u

@[reassoc (attr := simp)]
theorem etaleMuToGm_comp_etalePowHom (n : ℕ) :
    etaleMuToGm S n ≫ etalePowHom S n = 0 := by
  ext U u
  rcases U with ⟨U⟩
  let u' : Additive (rootsOfUnity n Γ(U.left, ⊤)) := u
  change (etalePowHom S n).hom.app (op U) ((etaleMuToGm S n).hom.app (op U) u') = 0
  rw [etaleMuToGm_app_apply, etalePowHom_app_apply]
  exact congrArg Additive.ofMul ((mem_rootsOfUnity n _).mp u'.toMul.prop)

/-- `μ_{n, S}` is the kernel of the `n`-th power map on the small étale site
(`\label{thm:sct-ees-kummer}`). -/
def isLimitEtaleMuKernelFork (n : ℕ) :
    IsLimit (KernelFork.ofι (etaleMuToGm S n) (etaleMuToGm_comp_etalePowHom S n)) :=
  isLimitOfReflects (sheafToPresheaf _ _) <|
    (KernelFork.isLimitMapConeEquiv _ _).symm <|
      evaluationJointlyReflectsLimits _ fun U ↦
        (KernelFork.isLimitMapConeEquiv _ _).symm <|
          KernelFork.IsLimit.ofι _ (KernelFork.map_condition _ _)
            (fun {A} g hg ↦ AddCommGrpCat.ofHom
              { toFun := fun a ↦
                  let ga : Additive Γ(U.unop.left, ⊤)ˣ := g a
                  Additive.ofMul ⟨ga.toMul, by
                    change ga.toMul ∈ rootsOfUnity n Γ(U.unop.left, ⊤)
                    rw [mem_rootsOfUnity]
                    have hga := ConcreteCategory.congr_hom hg a
                    change (etalePowHom S n).hom.app (op U.unop) ga = 0 at hga
                    rw [etalePowHom_app_apply] at hga
                    exact congrArg Additive.toMul hga⟩
                map_zero' := Subtype.ext g.hom.map_zero
                map_add' := fun a b ↦ Subtype.ext (g.hom.map_add a b) })
            (fun _ _ ↦ by
              ext a
              exact etaleMuToGm_app_apply S n U.unop _)
            (fun g _ m hm ↦ by
              ext a
              have hma := ConcreteCategory.congr_hom hm a
              let ma : Additive (rootsOfUnity n Γ(U.unop.left, ⊤)) := m a
              let ga : Additive Γ(U.unop.left, ⊤)ˣ := g a
              change (etaleMuToGm S n).hom.app (op U.unop) ma = ga at hma
              rw [etaleMuToGm_app_apply] at hma
              exact Subtype.ext (congrArg Additive.toMul hma))

instance mono_etaleMuToGm (n : ℕ) : Mono (etaleMuToGm S n) :=
  mono_of_isLimit_fork (isLimitEtaleMuKernelFork S n)

/-- Modulus-divisibility transition map `μ_{m, S} ⟶ μ_{n, S}` sending `ζ ↦ ζ ^ (m / n)` whenever
`n ∣ m` (`\label{def:sct-ees-kummer}`). -/
@[expose] def etaleMuReduce {n m : ℕ} (h : n ∣ m) : muEtaleSheaf S m ⟶ muEtaleSheaf S n where
  hom :=
    { app := fun U ↦ AddCommGrpCat.ofHom
        { toFun := fun u ↦ Additive.ofMul ⟨u.toMul.1 ^ (m / n), by
            rw [mem_rootsOfUnity, ← pow_mul, Nat.div_mul_cancel h]
            exact (mem_rootsOfUnity m _).mp u.toMul.2⟩
          map_zero' := Subtype.ext (one_pow _)
          map_add' := fun a b ↦ Subtype.ext (mul_pow _ _ _) }
      naturality := fun U V f ↦ by
        ext u
        let u' : Additive (rootsOfUnity m Γ(U.unop.left, ⊤)) := u
        exact Subtype.ext (Units.ext
          (map_pow f.unop.left.appTop.hom (u'.toMul.1 : Γ(U.unop.left, ⊤)) _).symm) }

@[simp]
theorem etaleMuReduce_app_apply {n m : ℕ} (h : n ∣ m) (U : S.Etale)
    (u : Additive (rootsOfUnity m Γ(U.left, ⊤))) :
    (etaleMuReduce S h).hom.app (op U) u =
      (Additive.ofMul ⟨u.toMul.1 ^ (m / n), by
        rw [mem_rootsOfUnity, ← pow_mul, Nat.div_mul_cancel h]
        exact (mem_rootsOfUnity m _).mp u.toMul.2⟩ :
        Additive (rootsOfUnity n Γ(U.left, ⊤))) := rfl

private theorem surjective_specMap_standardTameCover {A : Type u} [CommRing A]
    (t : Aˣ) {n : ℕ} (hn : IsUnit (n : A)) :
    Function.Surjective
      (Spec.map (CommRingCat.ofHom
        (algebraMap A (standardTameCover A (t : A) n)))) := by
  by_cases hnt : Nontrivial A
  · rcases eq_or_ne n 0 with rfl | hn₀
    · have h0 : (0 : A) = 1 := isUnit_zero_iff.mp (by simpa only [Nat.cast_zero] using hn)
      have : Subsingleton A := subsingleton_of_zero_eq_one h0
      intro x
      exact (x.isPrime.ne_top (Subsingleton.elim _ _)).elim
    · have : NeZero n := ⟨hn₀⟩
      have hmon : (Polynomial.X ^ n - Polynomial.C (t : A)).Monic :=
        Polynomial.monic_X_pow_sub_C (t : A) hn₀
      have hint : (algebraMap A (standardTameCover A (t : A) n)).IsIntegral :=
        Algebra.isIntegral_def.mp (Algebra.IsIntegral.of_finite A _)
      have hinj : Function.Injective (algebraMap A (standardTameCover A (t : A) n)) := by
        let pb := AdjoinRoot.powerBasis' hmon
        have hdim : pb.dim = n :=
          (AdjoinRoot.powerBasis'_dim hmon).trans
            (Polynomial.natDegree_X_pow_sub_C (n := n) (a := (t : A)))
        have hpos : 0 < pb.dim := hdim.symm ▸ Nat.pos_of_ne_zero hn₀
        intro a₁ a₂ ha
        have h0 : algebraMap A (standardTameCover A (t : A) n) (a₁ - a₂) = 0 := by
          rw [map_sub, ha, sub_self]
        have h1 : (a₁ - a₂) • (1 : standardTameCover A (t : A) n) = 0 := by
          rwa [Algebra.smul_def, mul_one]
        have h2 := congrArg (fun z ↦ pb.basis.repr z ⟨0, hpos⟩) h1
        rw [map_smul, map_zero, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at h2
        have h1eq : (1 : standardTameCover A (t : A) n) = pb.basis ⟨0, hpos⟩ := by
          simp [pb.coe_basis]
        rw [h1eq, pb.basis.repr_self, Finsupp.single_eq_same, mul_one] at h2
        exact sub_eq_zero.mp h2
      exact hint.comap_surjective hinj
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    intro x
    exact (x.isPrime.ne_top (Subsingleton.elim _ _)).elim

/-- **Epimorphism of the Small Étale `n`-th Power Map** (`\label{thm:sct-ees-kummer}`):
whenever `n` is invertible in `Γ(S, ⊤)`, `etalePowHom S n : 𝔾_{m, S} ⟶ 𝔾_{m, S}` is an epimorphism
in `Sheaf (smallEtaleTopology S) AddCommGrpCat`. -/
theorem epi_etalePowHom (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) :
    Epi (etalePowHom S n) := by
  rw [← CategoryTheory.Sheaf.isLocallySurjective_iff_epi']
  change Presheaf.IsLocallySurjective (smallEtaleTopology S) (etalePowHom S n).hom
  rw [Presheaf.isLocallySurjective_iff_whisker_forget]
  refine ⟨fun {U} u ↦ ?_⟩
  let u' : Additive Γ(U.left, ⊤)ˣ := u
  rw [mem_smallEtaleTopology_iff]
  intro x
  let i := U.left.affineCover.idx x
  let X₀ : Scheme.{u} := U.left.affineCover.X i
  let f₀ : X₀ ⟶ U.left := U.left.affineCover.f i
  let R₀ : CommRingCat.{u} := Γ(X₀, ⊤)
  let f₁ : Spec R₀ ⟶ U.left := X₀.isoSpec.inv ≫ f₀
  have : Etale U.hom := U.prop
  have : IsOpenImmersion f₀ := inferInstance
  have : IsOpenImmersion f₁ := inferInstance
  have : Etale f₁ := inferInstance
  obtain ⟨x₀, hx₀⟩ := U.left.affineCover.covers x
  let x₀' : X₀ := x₀
  let x₁ : Spec R₀ := X₀.isoSpec.hom x₀'
  have hx₁ : f₁ x₁ = x := by
    have h1 : f₁ x₁ = f₀ ((X₀.isoSpec.hom ≫ X₀.isoSpec.inv) x₀') := rfl
    rw [h1, X₀.isoSpec.hom_inv_id]
    exact hx₀
  let g₀ : Γ(U.left, ⊤) ⟶ R₀ := f₁.appTop ≫ (Scheme.ΓSpecIso R₀).hom
  let t : R₀ˣ := Units.map g₀.hom.toMonoidHom u'.toMul
  have hnR : IsUnit (n : R₀) := by
    have hUS : IsUnit (n : Γ(U.left, ⊤)) := by
      simpa only [map_natCast] using hn.map U.hom.appTop.hom
    simpa only [map_natCast] using hUS.map g₀.hom
  let B : Type u := standardTameCover R₀ (t : R₀) n
  have : Algebra.Etale R₀ B := standardTameCover_etale t.isUnit hnR
  let ψ : R₀ ⟶ CommRingCat.of B := CommRingCat.ofHom (R := R₀) (S := CommRingCat.of B)
    (algebraMap R₀ B)
  let q : Spec (.of B) ⟶ Spec R₀ := Spec.map ψ
  have hspec : ψ ≫ (Scheme.ΓSpecIso (.of B)).inv = (Scheme.ΓSpecIso R₀).inv ≫ q.appTop :=
    (congrArg Quiver.Hom.unop (ΓSpec.adjunction.counit.naturality ψ.op)).symm
  have : Etale q :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  obtain ⟨y, hy⟩ := surjective_specMap_standardTameCover t hnR x₁
  let Y : S.Etale := Etale.mk (q ≫ f₁ ≫ U.hom)
  let φ : Y ⟶ U :=
    (Etale.forgetFullyFaithful S).preimage (Over.homMk (q ≫ f₁) (Category.assoc _ _ _))
  refine ⟨Y, φ, y, ?_, ?_⟩
  · change ∃ v : Additive Γ(Y.left, ⊤)ˣ,
      (etalePowHom S n).hom.app (op Y) v = (gmEtaleSheaf S).obj.map φ.op u'
    let wB : B := AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C (t : R₀))
    have hwB_pow : wB ^ n = algebraMap R₀ B (t : R₀) := by
      have hrt : Polynomial.aeval wB (Polynomial.X ^ n - Polynomial.C (t : R₀)) = 0 :=
        (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hrt
      exact hrt
    have hwB_unit : IsUnit wB := by
      rcases eq_or_ne n 0 with rfl | hn₀
      · have h0 : (0 : R₀) = 1 := isUnit_zero_iff.mp (by simpa only [Nat.cast_zero] using hnR)
        have : Subsingleton R₀ := subsingleton_of_zero_eq_one h0
        have : Subsingleton B := Module.subsingleton R₀ B
        exact isUnit_of_subsingleton wB
      · have htn : IsUnit (wB ^ n) := by
          rw [hwB_pow]
          exact t.isUnit.map (algebraMap R₀ B)
        exact (isUnit_pow_iff hn₀).mp htn
    let wU : Γ(Y.left, ⊤)ˣ :=
      Units.map (Scheme.ΓSpecIso (.of B)).inv.hom.toMonoidHom hwB_unit.unit
    refine ⟨Additive.ofMul wU, ?_⟩
    rw [etalePowHom_app_apply, gmEtaleSheaf_map_apply]
    apply congrArg Additive.ofMul
    apply Units.ext
    change (wU : Γ(Y.left, ⊤)) ^ n = φ.left.appTop.hom (u'.toMul : Γ(U.left, ⊤))
    have hL : (wU : Γ(Y.left, ⊤)) ^ n =
        (Scheme.ΓSpecIso (.of B)).inv.hom (algebraMap R₀ B (t : R₀)) := by
      change ((Scheme.ΓSpecIso (.of B)).inv.hom wB) ^ n = _
      rw [← map_pow, hwB_pow]
    rw [hL]
    have hcomp : φ.left = q ≫ f₁ := rfl
    rw [hcomp, Scheme.Hom.comp_appTop]
    have happ := congrArg
      (fun θ : R₀ ⟶ Γ(Spec (.of B), ⊤) ↦ θ.hom (g₀.hom (u'.toMul : Γ(U.left, ⊤)))) hspec
    refine happ.trans ?_
    change q.appTop.hom ((Scheme.ΓSpecIso R₀).inv.hom
      ((Scheme.ΓSpecIso R₀).hom.hom (f₁.appTop.hom (u'.toMul : Γ(U.left, ⊤))))) = _
    have hid := congrArg (fun θ : Γ(Spec R₀, ⊤) ⟶ Γ(Spec R₀, ⊤) ↦
      θ.hom (f₁.appTop.hom (u'.toMul : Γ(U.left, ⊤)))) (Scheme.ΓSpecIso R₀).hom_inv_id
    change q.appTop.hom _ = _
    rw [show (Scheme.ΓSpecIso R₀).inv.hom ((Scheme.ΓSpecIso R₀).hom.hom
        (f₁.appTop.hom (u'.toMul : Γ(U.left, ⊤)))) =
      f₁.appTop.hom (u'.toMul : Γ(U.left, ⊤)) from hid]
    rfl
  · change (q ≫ f₁) y = x
    have hqy : q y = x₁ := hy
    rw [Scheme.Hom.comp_apply, hqy, hx₁]

/-- The small étale Kummer short complex `μ_{n, S} ⟶ 𝔾_{m, S} ⟶ 𝔾_{m, S}`
(`\label{def:sct-ees-kummer}`). -/
@[expose] def etaleKummerShortComplex (n : ℕ) :
    ShortComplex (Sheaf (smallEtaleTopology S) AddCommGrpCat.{u}) :=
  ShortComplex.mk (etaleMuToGm S n) (etalePowHom S n) (etaleMuToGm_comp_etalePowHom S n)

/-- **Small Étale Kummer Short Exact Sequence** (`\label{thm:sct-ees-kummer}`):
for every scheme `S` and natural number `n` invertible in `Γ(S, ⊤)`, the sequence
`0 ⟶ μ_{n, S} ⟶ 𝔾_{m, S} ⟶ 𝔾_{m, S} ⟶ 0` is short exact on the small étale site of `S`. -/
theorem shortExact_etaleKummerSequence (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) :
    (etaleKummerShortComplex S n).ShortExact := by
  have : Epi (etalePowHom S n) := epi_etalePowHom S n hn
  exact
    { exact := ShortComplex.exact_of_f_is_kernel _ (isLimitEtaleMuKernelFork S n)
      mono_f := mono_etaleMuToGm S n
      epi_g := this }

/-- **Small Étale Kummer Connecting Homomorphism** (`\label{def:sct-ees-kummer-delta}`):
`δ_q : H^q_{ét}(S, 𝔾_m) →+ H^{q+1}_{ét}(S, μ_n)` for any `n` invertible on `S`. -/
@[expose]
def etaleKummerDelta [HasExt.{w} (Sheaf (smallEtaleTopology S) AddCommGrpCat.{u})]
    (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) (q : ℕ) :
    Sheaf.H (gmEtaleSheaf S) q →+ Sheaf.H (muEtaleSheaf S n) (q + 1) :=
  Sheaf.H.δ (shortExact_etaleKummerSequence S n hn) q (q + 1) rfl

/-- Exactness of the Kummer long exact sequence at `H^q_{ét}(S, 𝔾_m)` and `H^{q+1}_{ét}(S, μ_n)`
(`\label{thm:sct-ees-kummer-delta}`). -/
theorem exact_etaleKummer_longSequence
    [HasExt.{w} (Sheaf (smallEtaleTopology S) AddCommGrpCat.{u})]
    (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) (q : ℕ) :
    Function.Exact (Sheaf.H.map (etalePowHom S n) q) (etaleKummerDelta S n hn q) ∧
      Function.Exact (etaleKummerDelta S n hn q) (Sheaf.H.map (etaleMuToGm S n) (q + 1)) :=
  ⟨Sheaf.H.exact_map_δ (shortExact_etaleKummerSequence S n hn) q (q + 1) rfl,
   Sheaf.H.exact_δ_map (shortExact_etaleKummerSequence S n hn) q (q + 1) rfl⟩

end SmallEtaleKummer

/-! ### 2. Equivariant Projective Space `ℙ^{N-1}_R`, `GL_N(R)`-Action, and `𝒪(1)` Cocycle -/

section EquivariantProjSpace

variable (R : Type u) [CommRing R]

/-- The projective space `ℙ^{N-1}_R = Proj(Sym_R(R^N))` over any commutative ring `R`
(`\label{def:sct-ees-proj}`). -/
abbrev projSpaceScheme (N : ℕ) : Scheme.{u} :=
  Proj (SymmetricAlgebra.homogeneousSubmodule R (Fin N → R))

/-- The proper structural morphism `π : ℙ^{N-1}_R ⟶ Spec R` (`\label{def:sct-ees-proj}`). -/
@[expose]
def projSpaceToSpec (N : ℕ) : projSpaceScheme R N ⟶ Spec (.of R) :=
  TauCeti.SymmetricAlgebra.projToSpec R (Fin N → R)

instance instIsProperProjSpaceToSpec (N : ℕ) : IsProper (projSpaceToSpec R N) :=
  TauCeti.SymmetricAlgebra.instIsProperProjToSpec R (Fin N → R)

/-- Linear equivalence on `Fin N → R` associated to `g ∈ GL (Fin N) R`
(`\label{def:sct-ees-proj-action}`). -/
@[expose]
def glToLinearEquiv (N : ℕ) : GL (Fin N) R →* ((Fin N → R) ≃ₗ[R] (Fin N → R)) where
  toFun g := LinearEquiv.ofLinearMap (Matrix.toLin' g.1) (Matrix.toLin' g⁻¹.1)
    (LinearMap.ext fun v ↦ funext fun i ↦ by
      change Matrix.mulVec g.1 (Matrix.mulVec g⁻¹.1 v) i = v i
      rw [Matrix.mulVec_mulVec, show g.1 * g⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel g),
        Matrix.one_mulVec])
    (LinearMap.ext fun v ↦ funext fun i ↦ by
      change Matrix.mulVec g⁻¹.1 (Matrix.mulVec g.1 v) i = v i
      rw [Matrix.mulVec_mulVec, show g⁻¹.1 * g.1 = 1 from congrArg Units.val (inv_mul_cancel g),
        Matrix.one_mulVec])
  map_one' := LinearEquiv.ext fun v ↦ by
    change Matrix.mulVec (1 : Matrix (Fin N) (Fin N) R) v = v
    exact Matrix.one_mulVec v
  map_mul' g h := LinearEquiv.ext fun v ↦ by
    change Matrix.mulVec (g.1 * h.1) v = Matrix.mulVec g.1 (Matrix.mulVec h.1 v)
    exact (Matrix.mulVec_mulVec v g.1 h.1).symm

/-- Canonical left action `GL (Fin N) R →* Aut (ℙ^{N-1}_R)` by scheme automorphisms
(`\label{def:sct-ees-proj-action}`). -/
@[expose]
def glProjAction (N : ℕ) : GL (Fin N) R →* Aut (projSpaceScheme R N) :=
  (Proj.symmetricAlgebraAut R (M := Fin N → R)).comp (glToLinearEquiv R N)

/-- Every `g ∈ GL (Fin N) R` acts on `ℙ^{N-1}_R` over `Spec R`, fixing `projSpaceToSpec R N`
(`\label{thm:sct-ees-proj-action}`). -/
@[reassoc (attr := simp)]
theorem glProjAction_hom_projSpaceToSpec (N : ℕ) (g : GL (Fin N) R) :
    (glProjAction R N g).asIso.hom ≫ projSpaceToSpec R N = projSpaceToSpec R N := by
  change (Proj.symmetricAlgebraAut R (glToLinearEquiv R N g)).asIso.hom ≫
      TauCeti.SymmetricAlgebra.projToSpec R (Fin N → R) = _
  rw [Proj.symmetricAlgebraAut_apply]
  exact Proj.symmetricAlgebraMapIso_hom_projToSpec R (glToLinearEquiv R N g).symm

/-- Inverse `GL_N(R)`-automorphisms also fix `projSpaceToSpec R N`
(`\label{thm:sct-ees-proj-action}`). -/
@[reassoc (attr := simp)]
theorem glProjAction_inv_projSpaceToSpec (N : ℕ) (g : GL (Fin N) R) :
    (glProjAction R N g).asIso.inv ≫ projSpaceToSpec R N = projSpaceToSpec R N :=
  (Iso.inv_comp_eq (glProjAction R N g).asIso).mpr (glProjAction_hom_projSpaceToSpec R N g).symm

/-- Coordinate linear equivalence `S ⊗[R] (Fin N → R) ≃ₗ[S] (Fin N → S)`
(`\label{def:sct-ees-proj-basechange}`). -/
@[expose]
def tensorFinLinearEquiv (S : Type u) [CommRing S] [Algebra R S] (N : ℕ) :
    (S ⊗[R] (Fin N → R)) ≃ₗ[S] (Fin N → S) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.AlgebraTensorModule.lift
      { toFun := fun s ↦
          { toFun := fun v i ↦ s * algebraMap R S (v i)
            map_add' := fun v w ↦ funext fun i ↦ by simp [mul_add]
            map_smul' := fun r v ↦ funext fun i ↦ by
              simp [Algebra.smul_def]
              ring }
        map_add' := fun s₁ s₂ ↦ LinearMap.ext fun v ↦ funext fun i ↦ by simp [add_mul]
        map_smul' := fun s₁ s₂ ↦ LinearMap.ext fun v ↦ funext fun i ↦ by
          simp [smul_eq_mul, mul_assoc] })
    { toFun := fun w ↦ ∑ i : Fin N, w i ⊗ₜ[R] Pi.single i (1 : R)
      map_add' := fun w₁ w₂ ↦ by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun s w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, TensorProduct.smul_tmul',
          smul_eq_mul, RingHom.id_apply] }
    (LinearMap.ext fun w ↦ funext fun i ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, map_sum,
        TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hi
        exact absurd (Finset.mem_univ i) hi)
    (TensorProduct.AlgebraTensorModule.ext fun s v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply,
        TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk]
      have hv : v = ∑ i : Fin N, v i • Pi.single i (1 : R) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (s * algebraMap R S (v i)) ⊗ₜ[R] Pi.single i (1 : R) =
        s ⊗ₜ[R] (v i • Pi.single i (1 : R))
      have hsmul : s * algebraMap R S (v i) = v i • s := by
        rw [Algebra.smul_def, mul_comm]
      rw [hsmul, TensorProduct.smul_tmul])

/-- **Base Change Isomorphism for Projective Space** (`\label{thm:sct-ees-proj-basechange}`):
for any `R`-algebra `S`, `ℙ^{N-1}_S ≅ ℙ^{N-1}_R ×_{Spec R} Spec S` over `Spec S`. -/
@[expose]
def projSpaceBaseChangeIso (S : Type u) [CommRing S] [Algebra R S] (N : ℕ) :
    projSpaceScheme S N ≅
      pullback (Proj.toSpecCoeff (SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.symmetricAlgebraMapIso S (tensorFinLinearEquiv R S N) ≪≫
    Proj.symmetricAlgebraBaseChangeIso R S (Fin N → R)

/-- The `i`-th homogeneous coordinate `X_i ∈ Sym_R(R^N)_1` of `ℙ^{N-1}_R`
(`\label{def:sct-ees-proj-charts}`). -/
@[expose]
def projCoord (N : ℕ) (i : Fin N) : _root_.SymmetricAlgebra R (Fin N → R) :=
  _root_.SymmetricAlgebra.ι R (Fin N → R) (Pi.single i 1)

/-- Each homogeneous coordinate `X_i` has degree `1` (`\label{lem:sct-ees-proj-charts}`). -/
theorem projCoord_mem (N : ℕ) (i : Fin N) :
    projCoord R N i ∈ SymmetricAlgebra.homogeneousSubmodule R (Fin N → R) 1 :=
  SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ _

/-- The standard affine open chart `D₊(X_i)` of `ℙ^{N-1}_R` (`\label{def:sct-ees-proj-charts}`). -/
@[expose]
def projBasicOpen (N : ℕ) (i : Fin N) : (projSpaceScheme R N).Opens :=
  Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)) (projCoord R N i)

/-- The `N` standard affine charts `D₊(X_i)` cover `ℙ^{N-1}_R`
(`\label{thm:sct-ees-proj-charts}`). -/
theorem iSup_projBasicOpen_eq_top (N : ℕ) :
    ⨆ i : Fin N, projBasicOpen R N i = ⊤ := by
  refine TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin N → R)
    (fun i : Fin N ↦ Pi.single i (1 : R)) (top_unique fun v _ ↦ ?_)
  have hv : v = ∑ i : Fin N, v i • Pi.single i (1 : R) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Every standard chart `D₊(X_i)` is affine (`\label{thm:sct-ees-proj-charts}`). -/
theorem isAffineOpen_projBasicOpen (N : ℕ) (i : Fin N) :
    IsAffineOpen (projBasicOpen R N i) :=
  Proj.isAffineOpen_basicOpen _ (projCoord R N i) (projCoord_mem R N i) one_pos

private def projRatioSection (N : ℕ) (i j : Fin N) (U : (projSpaceScheme R N).Opens)
    (hi : U ≤ projBasicOpen R N i) : Γ(projSpaceScheme R N, U) :=
  (Proj.sectionsLinearEquivTwistingSheafZero
    (SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)) U).symm
      (Proj.twistingSheaf.const (i := 1) (j := 1) (by omega)
        (projCoord R N j) (projCoord R N i)
        (projCoord_mem R N j) (projCoord_mem R N i) U hi)

private theorem projRatioSection_val (N : ℕ) (i j : Fin N) (U : (projSpaceScheme R N).Opens)
    (hi : U ≤ projBasicOpen R N i) (x : U) :
    ((projRatioSection R N i j U hi).1 x).val =
      Localization.mk (projCoord R N j) ⟨projCoord R N i, hi x.2⟩ :=
  Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val
    (𝒜 := SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)) U _ x

private theorem projRatioSection_mul (N : ℕ) (i j k : Fin N) (U : (projSpaceScheme R N).Opens)
    (hi : U ≤ projBasicOpen R N i) (hj : U ≤ projBasicOpen R N j) :
    projRatioSection R N i j U hi * projRatioSection R N j k U hj =
      projRatioSection R N i k U hi := by
  let e := Proj.sectionsLinearEquivTwistingSheafZero
    (SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)) U
  apply e.injective
  apply Proj.twistingSheaf.ext
  intro x
  have hL : (e (projRatioSection R N i j U hi * projRatioSection R N j k U hj)).1 x =
      ((projRatioSection R N i j U hi).1 x).val * ((projRatioSection R N j k U hj).1 x).val :=
    HomogeneousLocalization.val_mul _ _
  have hR : (e (projRatioSection R N i k U hi)).1 x =
      ((projRatioSection R N i k U hi).1 x).val := rfl
  rw [hL, hR, projRatioSection_val, projRatioSection_val, projRatioSection_val,
    Localization.mk_mul]
  have := x.1.isPrime
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change projCoord R N i * (projCoord R N j * projCoord R N k) =
    (projCoord R N i * projCoord R N j) * projCoord R N k
  ring

private theorem projRatioSection_self (N : ℕ) (i : Fin N) (U : (projSpaceScheme R N).Opens)
    (hi : U ≤ projBasicOpen R N i) :
    projRatioSection R N i i U hi = 1 := by
  let e := Proj.sectionsLinearEquivTwistingSheafZero
    (SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)) U
  apply e.injective
  apply Proj.twistingSheaf.ext
  intro x
  have hL : (e (projRatioSection R N i i U hi)).1 x =
      ((projRatioSection R N i i U hi).1 x).val := rfl
  have hR : (e (1 : Γ(projSpaceScheme R N, U))).1 x = 1 :=
    HomogeneousLocalization.val_one
  rw [hL, hR, projRatioSection_val]
  exact Localization.mk_self ⟨projCoord R N i, hi x.2⟩

private theorem projRatioSection_res (N : ℕ) (i j : Fin N) {U V : (projSpaceScheme R N).Opens}
    (hUV : U ≤ V) (hi : V ≤ projBasicOpen R N i) :
    ((projSpaceScheme R N).presheaf.map (homOfLE hUV).op).hom
      (projRatioSection R N i j V hi) =
      projRatioSection R N i j U (hUV.trans hi) := by
  let e := Proj.sectionsLinearEquivTwistingSheafZero
    (SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)) U
  apply e.injective
  apply Proj.twistingSheaf.ext
  intro x
  exact (projRatioSection_val R N i j V hi ⟨x.1, hUV x.2⟩).trans
    (projRatioSection_val R N i j U (hUV.trans hi) x).symm

/-- Restriction homomorphism on units of sections over open subsets of `ℙ^{N-1}_R`
(`\label{def:sct-ees-o1-cocycle}`). -/
@[expose]
def projUnitRes (N : ℕ) {U V : (projSpaceScheme R N).Opens} (h : U ≤ V) :
    Γ(projSpaceScheme R N, V)ˣ →* Γ(projSpaceScheme R N, U)ˣ :=
  Units.map ((projSpaceScheme R N).presheaf.map (homOfLE h).op).hom.toMonoidHom

/-- **Canonical $\mathcal{O}(1)$ Transition Unit Cocycle** `t_{ij} = X_j / X_i` on
`D₊(X_i) ∩ D₊(X_j)` (`\label{def:sct-ees-o1-cocycle}`). -/
@[expose]
def projO1TransitionUnit (N : ℕ) (i j : Fin N) :
    Γ(projSpaceScheme R N, projBasicOpen R N i ⊓ projBasicOpen R N j)ˣ where
  val :=
    (Proj.sectionsLinearEquivTwistingSheafZero
      (SymmetricAlgebra.homogeneousSubmodule R (Fin N → R))
      (projBasicOpen R N i ⊓ projBasicOpen R N j)).symm
      (Proj.twistingSheaf.const (i := 1) (j := 1) (by omega)
        (projCoord R N j) (projCoord R N i) (projCoord_mem R N j) (projCoord_mem R N i)
        (projBasicOpen R N i ⊓ projBasicOpen R N j) inf_le_left)
  inv :=
    (Proj.sectionsLinearEquivTwistingSheafZero
      (SymmetricAlgebra.homogeneousSubmodule R (Fin N → R))
      (projBasicOpen R N i ⊓ projBasicOpen R N j)).symm
      (Proj.twistingSheaf.const (i := 1) (j := 1) (by omega)
        (projCoord R N i) (projCoord R N j) (projCoord_mem R N i) (projCoord_mem R N j)
        (projBasicOpen R N i ⊓ projBasicOpen R N j) inf_le_right)
  val_inv := by
    exact (projRatioSection_mul R N i j i _ inf_le_left inf_le_right).trans
      (projRatioSection_self R N i _ inf_le_left)
  inv_val := by
    exact (projRatioSection_mul R N j i j _ inf_le_right inf_le_left).trans
      (projRatioSection_self R N j _ inf_le_right)

/-- Exact Čech $1$-cocycle law for `projO1TransitionUnit` on triple overlaps
`D₊(X_i) ∩ D₊(X_j) ∩ D₊(X_k)` (`\label{thm:sct-ees-o1-cocycle}`). -/
theorem projO1TransitionUnit_cocycle (N : ℕ) (i j k : Fin N) :
    projUnitRes R N (U := projBasicOpen R N i ⊓ projBasicOpen R N j ⊓ projBasicOpen R N k)
        inf_le_left (projO1TransitionUnit R N i j) *
      projUnitRes R N (U := projBasicOpen R N i ⊓ projBasicOpen R N j ⊓ projBasicOpen R N k)
        (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (projO1TransitionUnit R N j k) =
      projUnitRes R N (U := projBasicOpen R N i ⊓ projBasicOpen R N j ⊓ projBasicOpen R N k)
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (projO1TransitionUnit R N i k) := by
  apply Units.ext
  change ((projSpaceScheme R N).presheaf.map (homOfLE inf_le_left).op).hom
        (projRatioSection R N i j _ inf_le_left) *
      ((projSpaceScheme R N).presheaf.map
        (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op).hom
        (projRatioSection R N j k _ inf_le_left) =
      ((projSpaceScheme R N).presheaf.map
        (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op).hom
        (projRatioSection R N i k _ inf_le_left)
  rw [projRatioSection_res, projRatioSection_res, projRatioSection_res]
  exact projRatioSection_mul R N i j k _ _ _

/-- Diagonal normalization `t_{ii} = 1` (`\label{thm:sct-ees-o1-cocycle}`). -/
@[simp]
theorem projO1TransitionUnit_self (N : ℕ) (i : Fin N) :
    projO1TransitionUnit R N i i = 1 :=
  Units.ext (projRatioSection_self R N i _ inf_le_left)

end EquivariantProjSpace

/-! ### 3. `H`-Equivariant Conservative Geometric Points on the Small Étale Site -/

section EquivariantGeometricPoints

variable (X : Scheme.{u}) {H : Type u} [Group H] (ρ : H →* Aut X)

/-- Separably closed residue field `κ(x)ˢᵉᵖ` attached to `p = (x, h) : X × H`
(`\label{def:sct-ees-equiv-pts}`). -/
abbrev equivGeomPointField (p : X × H) : Type u :=
  SeparableClosure (X.residueField p.1)

/-- The `u`-small `H`-equivariant family of geometric points of `X`, sending `(x, h)` to
`Spec κ(x)ˢᵉᵖ ⟶ X ⟶^{ρ h} X` (`\label{def:sct-ees-equiv-pts}`). -/
def equivGeomPointHom (p : X × H) : Spec (.of (equivGeomPointField X p)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap (X.residueField p.1) (equivGeomPointField X p))) ≫
    X.fromSpecResidueField p.1 ≫ (ρ p.2).asIso.hom

/-- The `H`-equivariant family of geometric points covers every point of `X`
(`\label{thm:sct-ees-equiv-pts}`). -/
theorem iUnion_range_equivGeomPointHom :
    (⋃ p : X × H, Set.range (equivGeomPointHom X ρ p)) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  let K : Type u := SeparableClosure (X.residueField x)
  let pt : Spec (.of K) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
  refine ⟨(x, 1), pt, ?_⟩
  change (Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) K)) ≫
      X.fromSpecResidueField x ≫ (ρ 1).asIso.hom) pt = x
  rw [map_one]
  change (Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) K)) ≫
      X.fromSpecResidueField x ≫ 𝟙 X) pt = x
  rw [Category.comp_id, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

/-- **Conservativity of `H`-Equivariant Geometric-Point Stalks**
(`\label{thm:sct-ees-equiv-pts}`): stalks at `equivGeomPointHom X ρ` jointly reflect isomorphisms
and test exactness of étale module sheaves on `X`, while supporting the strict left
`H`-translation `(x, h) ↦ (x, g * h)` intertwined with `ρ g`. -/
theorem jointlyReflectIsomorphisms_equivGeomPointHom (Λ : Type u) [Ring Λ] :
    JointlyReflectIsomorphisms fun p : X × H ↦ etaleStalk Λ (equivGeomPointHom X ρ p) :=
  jointlyReflectIsomorphisms_etaleStalk (equivGeomPointHom X ρ)
    (iUnion_range_equivGeomPointHom X ρ)

/-- Strict equivariance of `equivGeomPointHom X ρ` under left `H`-translation on `X × H`
(`\label{thm:sct-ees-equiv-pts}`). -/
@[reassoc (attr := simp)]
theorem equivGeomPointHom_comp (p : X × H) (g : H) :
    equivGeomPointHom X ρ p ≫ (ρ g).asIso.hom =
      equivGeomPointHom X ρ (p.1, g * p.2) := by
  unfold equivGeomPointHom
  rw [Category.assoc, Category.assoc]
  congr 2
  rw [map_mul, Aut.mul_asIso]
  rfl

end EquivariantGeometricPoints

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
