module

public import PaperLib.AlgebraicGeometry.Cohomology.FujitaDevissage
public import TauCeti.AlgebraicGeometry.Frobenius.Basic

import PaperLib.AlgebraicGeometry.VectorBundle.EtaleVectorBundleDescent.FrobeniusPeriodicBundle
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Finite
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.RationalFunctions

/-!
# Positive-Characteristic Fujita Vanishing Theorem

On an integral projective scheme `Y ↪ ℙⁿ_K` over an algebraically closed field `K` of prime
characteristic `p`, choosing a nonzero `K(Y)`-linear splitting of Frobenius on the function field
and clearing denominators on standard affine charts produces a nonzero `𝒪_Y`-module morphism
`ψ : F_* 𝒪_Y ⟶ A_Y^{⊗ (p - 1) b₀}` whose cokernel has strictly smaller support. Iterating
Frobenius twists on the induced cohomology surjection and applying (under standard Lean axioms)
Serre
vanishing to
the ample bundle `A_Y^{⊗ k} ⊗ G` proves Fujita vanishing for globally generated line bundles in
every prime characteristic `p > 0`.

## Main declarations

* `AlgebraicGeometry.exists_frobenius_hom_twisting_with_proper_cokernel`
* `AlgebraicGeometry.fujita_vanishing_globallyGenerated_of_charP`
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)

universe u

namespace AlgebraicGeometry

/-! ### 3. Positive-Characteristic Frobenius Splitting Map and Fujita Vanishing -/

section PositiveChar

private noncomputable def ratioSec {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    (x y : A) (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) :
    Γ(Proj 𝒜, Proj.basicOpen 𝒜 y) :=
  Proj.awayToSection 𝒜 y (HomogeneousLocalization.Away.mk 𝒜 hy 1 x (by simpa using hx))

private lemma basicOpen_ratioSec {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    (x y : A) (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) :
    (Proj 𝒜).basicOpen (ratioSec x y hx hy) = Proj.basicOpen 𝒜 y ⊓ Proj.basicOpen 𝒜 x := by
  rw [ratioSec, Proj.basicOpen_awayToSection_mk, Proj.basicOpen_mul]

private lemma val_ratioSec_apply {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    (x y : A) (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) (q : Proj.basicOpen 𝒜 y) :
    ((ratioSec x y hx hy).1 q).val =
      Localization.mk x ⟨y, fun h ↦ q.2 (by simpa using h)⟩ := by
  simpa [ratioSec] using Proj.val_awayToSection_mk_apply hy 1 x (by simpa using hx) q

private lemma ratioSec_self {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    (x : A) (hx : x ∈ 𝒜 1) : ratioSec x x hx hx = 1 := by
  apply Subtype.ext
  funext q
  apply HomogeneousLocalization.val_injective
  let _ := q.1.isPrime
  have h1 : ((ratioSec x x hx hx).1 q).val =
      Localization.mk x ⟨x, fun h ↦ q.2 (by simpa using h)⟩ :=
    val_ratioSec_apply x x hx hx q
  exact h1.trans ((Localization.mk_self ⟨x, fun h ↦ q.2 (by simpa using h)⟩).trans
    (HomogeneousLocalization.val_one (𝒜 := 𝒜)
      (x := q.1.asHomogeneousIdeal.toIdeal.primeCompl)).symm)

private lemma res_ratioSec_mul {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    (x y z : A) (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) (hz : z ∈ 𝒜 1)
    {U : (Proj 𝒜).Opens} (hUy : U ≤ Proj.basicOpen 𝒜 y) (hUz : U ≤ Proj.basicOpen 𝒜 z) :
    (Proj 𝒜).presheaf.map (homOfLE hUy).op (ratioSec x y hx hy) *
      (Proj 𝒜).presheaf.map (homOfLE hUz).op (ratioSec y z hy hz) =
    (Proj 𝒜).presheaf.map (homOfLE hUz).op (ratioSec x z hx hz) := by
  apply Subtype.ext
  funext q
  apply HomogeneousLocalization.val_injective
  have hlhs : ((((Proj 𝒜).presheaf.map (homOfLE hUy).op (ratioSec x y hx hy) *
      (Proj 𝒜).presheaf.map (homOfLE hUz).op (ratioSec y z hy hz)).1 q)).val =
      ((ratioSec x y hx hy).1 ⟨q.1, hUy q.2⟩).val *
        ((ratioSec y z hy hz).1 ⟨q.1, hUz q.2⟩).val :=
    HomogeneousLocalization.val_mul _ _
  have hrhs : ((((Proj 𝒜).presheaf.map (homOfLE hUz).op (ratioSec x z hx hz)).1 q)).val =
      ((ratioSec x z hx hz).1 ⟨q.1, hUz q.2⟩).val := rfl
  erw [hlhs, hrhs, val_ratioSec_apply, val_ratioSec_apply, val_ratioSec_apply, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change z * (x * y) = (y * z) * x
  ring

private lemma res_ratioSec_pow_smul_chartGenerator_pos {A : Type u} {σ : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    (x y : A) (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) (c : ℕ)
    {U : (Proj 𝒜).Opens} (hUx : U ≤ Proj.basicOpen 𝒜 x) (hUy : U ≤ Proj.basicOpen 𝒜 y) :
    ((Proj 𝒜).presheaf.map (homOfLE hUy).op (ratioSec x y hx hy) ^ c) •
      Proj.twistingSheaf.chartGenerator (c : ℤ) y hy U hUy =
    Proj.twistingSheaf.chartGenerator (c : ℤ) x hx U hUx := by
  apply Proj.twistingSheaf.ext
  intro q
  let _ := q.1.isPrime
  erw [Proj.twistingSheaf.smul_apply]
  have hpow : ((((Proj 𝒜).presheaf.map (homOfLE hUy).op (ratioSec x y hx hy) ^ c).1 q)).val =
      ((ratioSec x y hx hy).1 ⟨q.1, hUy q.2⟩).val ^ c :=
    HomogeneousLocalization.val_pow _ c
  erw [hpow, val_ratioSec_apply, Proj.twistingSheaf.chartGenerator_apply,
    Proj.twistingSheaf.chartGenerator_apply, Localization.mk_pow, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  have h1 : (-(c : ℤ)).toNat = 0 := by omega
  have h2 : (c : ℤ).toNat = c := by omega
  change x ^ (-(c : ℤ)).toNat * (x ^ c * y ^ (c : ℤ).toNat) =
    (y ^ c * y ^ (-(c : ℤ)).toNat) * x ^ (c : ℤ).toNat
  rw [h1, h2]
  ring

private lemma pullback_res_ratioSec_pow_smul_chartGenerator {A : Type u} {σ : Type*}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {Y : Scheme.{u}} (i : Y ⟶ Proj 𝒜)
    (x y : A) (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) (c : ℕ)
    (V : Y.Opens)
    (hVx : V ≤ i ⁻¹ᵁ Proj.basicOpen 𝒜 x) (hVy : V ≤ i ⁻¹ᵁ Proj.basicOpen 𝒜 y) :
    (Y.presheaf.map (homOfLE hVy).op
        (i.app (Proj.basicOpen 𝒜 y) (ratioSec x y hx hy)) ^ c) •
      ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 (c : ℤ))).presheaf.map
        (homOfLE hVy).op
        (i.pullbackSections (Proj.twistingSheaf 𝒜 (c : ℤ)) (Proj.basicOpen 𝒜 y)
          (Proj.twistingSheaf.chartGenerator (c : ℤ) y hy (Proj.basicOpen 𝒜 y) le_rfl)) =
    ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 (c : ℤ))).presheaf.map
      (homOfLE hVx).op
      (i.pullbackSections (Proj.twistingSheaf 𝒜 (c : ℤ)) (Proj.basicOpen 𝒜 x)
        (Proj.twistingSheaf.chartGenerator (c : ℤ) x hx (Proj.basicOpen 𝒜 x) le_rfl)) := by
  let Dx := Proj.basicOpen 𝒜 x
  let Dy := Proj.basicOpen 𝒜 y
  let T : Y.Modules := (Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 (c : ℤ))
  have hD_rel :
      ((Proj 𝒜).presheaf.map (homOfLE inf_le_right).op (ratioSec x y hx hy) ^ c) •
        Proj.twistingSheaf.chartGenerator (c : ℤ) y hy (Dx ⊓ Dy) inf_le_right =
      Proj.twistingSheaf.chartGenerator (c : ℤ) x hx (Dx ⊓ Dy) inf_le_left :=
    res_ratioSec_pow_smul_chartGenerator_pos x y hx hy c inf_le_left inf_le_right
  have hpb_rel :=
    congrArg (i.pullbackSections (Proj.twistingSheaf 𝒜 (c : ℤ)) (Dx ⊓ Dy)) hD_rel
  rw [LinearMap.map_smulₛₗ, map_pow] at hpb_rel
  have hnat_y :=
    (i.pullbackSections_restrict (Proj.twistingSheaf 𝒜 (c : ℤ)) Dy
      (homOfLE (inf_le_right : Dx ⊓ Dy ≤ Dy))
      (Proj.twistingSheaf.chartGenerator (c : ℤ) y hy Dy le_rfl)).symm
  rw [Proj.twistingSheaf.res_chartGenerator] at hnat_y
  have hnat_x :=
    (i.pullbackSections_restrict (Proj.twistingSheaf 𝒜 (c : ℤ)) Dx
      (homOfLE (inf_le_left : Dx ⊓ Dy ≤ Dx))
      (Proj.twistingSheaf.chartGenerator (c : ℤ) x hx Dx le_rfl)).symm
  rw [Proj.twistingSheaf.res_chartGenerator] at hnat_x
  rw [hnat_y, hnat_x] at hpb_rel
  have hnat_ring : (i.app (Dx ⊓ Dy)).hom
      ((Proj 𝒜).presheaf.map (homOfLE inf_le_right).op (ratioSec x y hx hy)) =
      Y.presheaf.map ((Opens.map i.base).map (homOfLE inf_le_right)).op
        (i.app Dy (ratioSec x y hx hy)) := by
    change ((Proj 𝒜).presheaf.map (homOfLE inf_le_right).op ≫ i.app (Dx ⊓ Dy)) _ = _
    rw [i.naturality]; rfl
  rw [hnat_ring] at hpb_rel
  have hVle : V ≤ i ⁻¹ᵁ (Dx ⊓ Dy) := le_inf hVx hVy
  have hres := congrArg (T.presheaf.map (homOfLE hVle).op) hpb_rel
  rw [Scheme.Modules.map_smul, map_pow] at hres
  dsimp only [T] at hres
  have h1 : Y.presheaf.map (homOfLE hVle).op
      (Y.presheaf.map ((Opens.map i.base).map (homOfLE inf_le_right)).op
        (i.app Dy (ratioSec x y hx hy))) =
      Y.presheaf.map (homOfLE hVy).op (i.app Dy (ratioSec x y hx hy)) := by
    rw [← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp]; rfl
  have h2 : ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 (c : ℤ))).presheaf.map
        (homOfLE hVle).op
      (((Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 (c : ℤ))).presheaf.map
        ((Opens.map i.base).map (homOfLE inf_le_right)).op
        (i.pullbackSections (Proj.twistingSheaf 𝒜 (c : ℤ)) Dy
          (Proj.twistingSheaf.chartGenerator (c : ℤ) y hy Dy le_rfl))) =
      ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 (c : ℤ))).presheaf.map
        (homOfLE hVy).op
        (i.pullbackSections (Proj.twistingSheaf 𝒜 (c : ℤ)) Dy
          (Proj.twistingSheaf.chartGenerator (c : ℤ) y hy Dy le_rfl)) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  have h3 : ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 (c : ℤ))).presheaf.map
        (homOfLE hVle).op
      (((Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 (c : ℤ))).presheaf.map
        ((Opens.map i.base).map (homOfLE inf_le_left)).op
        (i.pullbackSections (Proj.twistingSheaf 𝒜 (c : ℤ)) Dx
          (Proj.twistingSheaf.chartGenerator (c : ℤ) x hx Dx le_rfl))) =
      ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 (c : ℤ))).presheaf.map
        (homOfLE hVx).op
        (i.pullbackSections (Proj.twistingSheaf 𝒜 (c : ℤ)) Dx
          (Proj.twistingSheaf.chartGenerator (c : ℤ) x hx Dx le_rfl)) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  rw [h1, h2, h3] at hres
  exact hres

private lemma pullback_chartGenerator_span {A : Type u} {σ : Type*}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {Y : Scheme.{u}} (i : Y ⟶ Proj 𝒜)
    (x : A) (hx : x ∈ 𝒜 1) (c : ℕ)
    (hD : IsAffineOpen (Proj.basicOpen 𝒜 x)) (hU : IsAffineOpen (i ⁻¹ᵁ Proj.basicOpen 𝒜 x))
    (t : Γ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 (c : ℤ)),
      i ⁻¹ᵁ Proj.basicOpen 𝒜 x)) :
    ∃ r : Γ(Y, i ⁻¹ᵁ Proj.basicOpen 𝒜 x),
      r • i.pullbackSections (Proj.twistingSheaf 𝒜 (c : ℤ)) (Proj.basicOpen 𝒜 x)
        (Proj.twistingSheaf.chartGenerator (c : ℤ) x hx (Proj.basicOpen 𝒜 x) le_rfl) = t := by
  let D := Proj.basicOpen 𝒜 x
  let U := i ⁻¹ᵁ D
  let g := Proj.twistingSheaf.chartGenerator (c : ℤ) x hx D le_rfl
  let _ : Algebra Γ(Proj 𝒜, D) Γ(Y, U) := (i.app D).hom.toAlgebra
  let ePb := i.pullbackSectionsEquiv (Proj.twistingSheaf 𝒜 (c : ℤ)) hD hU
  have hePb_gen : ePb ((1 : Γ(Y, U)) ⊗ₜ[Γ(Proj 𝒜, D)] g) =
      i.pullbackSections (Proj.twistingSheaf 𝒜 (c : ℤ)) D g := by
    have h1 := i.pullbackSectionsEquiv_symm_pullbackSections (Proj.twistingSheaf 𝒜 (c : ℤ)) hD hU g
    exact (congrArg ePb h1.symm).trans (ePb.apply_symm_apply _)
  have hsurj_span : ∀ z : TensorProduct Γ(Proj 𝒜, D) Γ(Y, U)
      Γ(Proj.twistingSheaf 𝒜 (c : ℤ), D),
      ∃ r : Γ(Y, U), r • ((1 : Γ(Y, U)) ⊗ₜ[Γ(Proj 𝒜, D)] g) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r s =>
      let eCh := Proj.twistingSheaf.chartSectionsLinearEquiv (c : ℤ) x hx D le_rfl
      let a : Γ(Proj 𝒜, D) := eCh.symm s
      have hs : s = a • g := by
        rw [← Proj.twistingSheaf.chartSectionsLinearEquiv_apply (c : ℤ) x hx D le_rfl a]
        exact (eCh.apply_symm_apply s).symm
      refine ⟨r * i.app D a, ?_⟩
      rw [hs, TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      congr 1
      change (r * i.app D a) * 1 = (i.app D a) * r
      ring
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨r₁, hr₁⟩ := ih₁
      obtain ⟨r₂, hr₂⟩ := ih₂
      exact ⟨r₁ + r₂, by rw [add_smul, hr₁, hr₂]⟩
  obtain ⟨r, hr⟩ := hsurj_span (ePb.symm t)
  refine ⟨r, ?_⟩
  calc r • i.pullbackSections (Proj.twistingSheaf 𝒜 (c : ℤ)) D g
      = r • ePb ((1 : Γ(Y, U)) ⊗ₜ[Γ(Proj 𝒜, D)] g) := by rw [hePb_gen]
    _ = ePb (r • ((1 : Γ(Y, U)) ⊗ₜ[Γ(Proj 𝒜, D)] g)) := (ePb.map_smul r _).symm
    _ = t := by rw [hr, ePb.apply_symm_apply]

private def FrobVec (L : Type u) := L

private def FrobVec.of {L : Type u} (x : L) : FrobVec L := x

private def FrobVec.val {L : Type u} (x : FrobVec L) : L := x

private lemma exists_frobenius_splitting_on_field {L : Type u} [Field L] (p : ℕ)
    [hp : Fact p.Prime] [CharP L p] :
    ∃ Λ : L →+ L, Λ 1 = 1 ∧ ∀ a b : L, Λ (a ^ p * b) = a * Λ b := by
  let _ : AddCommGroup (FrobVec L) := inferInstanceAs (AddCommGroup L)
  let _ : Module L (FrobVec L) := Module.compHom L (frobenius L p)
  have hsmul : ∀ (a : L) (b : FrobVec L), (a • b).val = a ^ p * b.val :=
    fun a b ↦ by change frobenius L p a * b.val = a ^ p * b.val; rw [frobenius_def]
  let oneV : FrobVec L := FrobVec.of 1
  let S : Submodule L (FrobVec L) := Submodule.span L {oneV}
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let f : S →ₗ[L] L :=
    { toFun := fun x ↦ Classical.choose (Submodule.mem_span_singleton.mp x.2)
      map_add' := fun x y ↦ by
        have hx : (Classical.choose (Submodule.mem_span_singleton.mp x.2)) ^ p = x.1.val := by
          have h := congrArg FrobVec.val
            (Classical.choose_spec (Submodule.mem_span_singleton.mp x.2))
          rw [hsmul] at h
          simpa [oneV, FrobVec.of, FrobVec.val] using h
        have hy : (Classical.choose (Submodule.mem_span_singleton.mp y.2)) ^ p = y.1.val := by
          have h := congrArg FrobVec.val
            (Classical.choose_spec (Submodule.mem_span_singleton.mp y.2))
          rw [hsmul] at h
          simpa [oneV, FrobVec.of, FrobVec.val] using h
        have hxy : (Classical.choose (Submodule.mem_span_singleton.mp (x + y).2)) ^ p =
            x.1.val + y.1.val := by
          have h := congrArg FrobVec.val
            (Classical.choose_spec (Submodule.mem_span_singleton.mp (x + y).2))
          have hadd' : (x + y : S).1.val = x.1.val + y.1.val := rfl
          rw [hsmul, hadd'] at h
          simpa [oneV, FrobVec.of, FrobVec.val] using h
        apply frobenius_inj L p
        rw [frobenius_def, frobenius_def, hxy, add_pow_char, hx, hy]
      map_smul' := fun r x ↦ by
        have hx : (Classical.choose (Submodule.mem_span_singleton.mp x.2)) ^ p = x.1.val := by
          have h := congrArg FrobVec.val
            (Classical.choose_spec (Submodule.mem_span_singleton.mp x.2))
          rw [hsmul] at h
          simpa [oneV, FrobVec.of, FrobVec.val] using h
        have hrx : (Classical.choose (Submodule.mem_span_singleton.mp (r • x).2)) ^ p =
            r ^ p * x.1.val := by
          have h := congrArg FrobVec.val
            (Classical.choose_spec (Submodule.mem_span_singleton.mp (r • x).2))
          have h2 : (r • x : S).1.val = r ^ p * x.1.val := hsmul r x.1
          rw [hsmul, h2] at h
          simpa [oneV, FrobVec.of, FrobVec.val] using h
        apply frobenius_inj L p
        rw [frobenius_def, frobenius_def, hrx, RingHom.id_apply, smul_eq_mul, mul_pow, hx] }
  let Λlin : FrobVec L →ₗ[L] L := f.comp (Submodule.projectionOnto S T hST)
  let Λ : L →+ L :=
    { toFun := fun x ↦ Λlin (FrobVec.of x)
      map_zero' := Λlin.map_zero
      map_add' := fun x y ↦ Λlin.map_add (FrobVec.of x) (FrobVec.of y) }
  refine ⟨Λ, ?_, fun a b ↦ ?_⟩
  · have h1 : Submodule.projectionOnto S T hST oneV =
        ⟨oneV, Submodule.subset_span (Set.mem_singleton oneV)⟩ :=
      Submodule.projectionOnto_apply_left hST
        ⟨oneV, Submodule.subset_span (Set.mem_singleton oneV)⟩
    change f (Submodule.projectionOnto S T hST oneV) = 1
    rw [h1]
    have hspec : (Classical.choose (Submodule.mem_span_singleton.mp
        (Submodule.subset_span (Set.mem_singleton oneV) : oneV ∈ S))) ^ p = (1 : L) := by
      have h := congrArg FrobVec.val (Classical.choose_spec (Submodule.mem_span_singleton.mp
        (Submodule.subset_span (Set.mem_singleton oneV) : oneV ∈ S)))
      rw [hsmul] at h
      simpa [oneV, FrobVec.of, FrobVec.val] using h
    apply frobenius_inj L p
    change (Classical.choose (Submodule.mem_span_singleton.mp
      (Submodule.subset_span (Set.mem_singleton oneV) : oneV ∈ S))) ^ p = (1 : L) ^ p
    rw [hspec, one_pow]
  · have hm : Λlin (a • FrobVec.of b) = a * Λlin (FrobVec.of b) := Λlin.map_smul a (FrobVec.of b)
    have hs : a • FrobVec.of b = FrobVec.of (a ^ p * b) := hsmul a (FrobVec.of b)
    change Λlin (FrobVec.of (a ^ p * b)) = a * Λlin (FrobVec.of b)
    rw [← hs]
    exact hm

private lemma exists_finset_span_of_ringHom_finite {A B : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : f.Finite) :
    ∃ (S : Finset B), ∀ b : B, ∃ c : S → A, b = ∑ g ∈ S.attach, f (c g) * g.1 := by
  let _ : Algebra A B := f.toAlgebra
  have hfin : Module.Finite A B := hf
  obtain ⟨S, hS⟩ := hfin.fg_top
  refine ⟨S, fun b ↦ ?_⟩
  have hb : b ∈ Submodule.span A (S : Set B) := hS.symm ▸ trivial
  rw [Submodule.mem_span_finset] at hb
  obtain ⟨c, _, hc⟩ := hb
  refine ⟨fun g ↦ c g.1, ?_⟩
  rw [← hc, ← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun g _ ↦ rfl

private lemma glue_frobenius_pushforward_hom
    {Y : Scheme.{u}} [IsIntegral Y] {p : ℕ} [Fact p.Prime] (hY : (p : Γ(Y, ⊤)) = 0)
    {n : ℕ} (U : Fin (n + 1) → Y.Opens) (hU_cov : ⨆ j, U j = ⊤)
    (T : Y.Modules) (gen : ∀ j, Γ(T, U j))
    (c : ℕ) (ujl : Fin (n + 1) → ∀ l, Γ(Y, U l))
    (hgen_overlap : ∀ (j l : Fin (n + 1)) (V : Y.Opens) (hVj : V ≤ U j) (hVl : V ≤ U l),
      (Y.presheaf.map (homOfLE hVl).op (ujl j l) ^ c) • T.presheaf.map (homOfLE hVl).op (gen l) =
      T.presheaf.map (homOfLE hVj).op (gen j))
    (j₀ : Fin (n + 1)) [Nonempty (U j₀)]
    (hmul_germ : ∀ (j l : Fin (n + 1)) [Nonempty (U j)] [Nonempty (U l)]
      [Nonempty (U j ⊓ U l : Y.Opens)],
      Y.germToFunctionField (U j) (ujl j₀ j) * Y.germToFunctionField (U l) (ujl j l) =
      Y.germToFunctionField (U l) (ujl j₀ l))
    (hujl_self : ujl j₀ j₀ = 1)
    (Λ₁ : Y.functionField →+ Y.functionField)
    (hΛ₁_mul : ∀ a b, Λ₁ (a ^ p * b) = a * Λ₁ b)
    (D₀ : Γ(Y, U j₀)) (hΛ₁_1 : Λ₁ 1 = Y.germToFunctionField (U j₀) D₀)
    (hopen_mem : ∀ (j : Fin (n + 1)) (V : Y.Opens), V ≤ U j →
      ∀ [Nonempty V] [Nonempty (U j)] (s : Γ(Y, V)),
      ∃ t : Γ(Y, V),
        Y.germToFunctionField V t =
          (Y.germToFunctionField (U j) (ujl j₀ j)) ^ c * Λ₁ (Y.germToFunctionField V s)) :
    ∃ ψT : (Scheme.Modules.pushforward (Y.frobenius p hY)).obj (𝟙_ Y.Modules) ⟶ T,
      ψT.app (U j₀) (1 : Γ(Y, (Y.frobenius p hY) ⁻¹ᵁ U j₀)) = D₀ • gen j₀ := by
  let F := Y.frobenius p hY
  classical
  let φ (j : Fin (n + 1)) (V : Y.Opens) (hVU : V ≤ U j) (s : Γ(Y, V)) : Γ(Y, V) :=
    if hne : Nonempty V then
      have _ : Nonempty (U j) := ⟨⟨hne.some.1, hVU hne.some.2⟩⟩
      (hopen_mem j V hVU s).choose
    else 0
  have hφ_germ (j : Fin (n + 1)) (V : Y.Opens) (hVU : V ≤ U j) [hne : Nonempty V] [Nonempty (U j)]
      (s : Γ(Y, V)) :
      Y.germToFunctionField V (φ j V hVU s) =
        (Y.germToFunctionField (U j) (ujl j₀ j)) ^ c * Λ₁ (Y.germToFunctionField V s) := by
    simp only [φ, hne, ↓reduceDIte]
    exact (hopen_mem j V hVU s).choose_spec
  let ψLoc (j : Fin (n + 1)) (V : Y.Opens) (hVU : V ≤ U j) (s : Γ(Y, V)) : Γ(T, V) :=
    (φ j V hVU s) • T.presheaf.map (homOfLE hVU).op (gen j)
  have hsub_empty (V : Y.Opens) (hne : ¬ Nonempty V) : Subsingleton Γ(T, V) := by
    have hV : V = ⊥ := SetLike.ext' (Set.not_nonempty_iff_eq_empty.mp fun h ↦ hne h.to_subtype)
    have hring : Subsingleton Γ(Y, V) :=
      CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty hV)
    refine subsingleton_iff_forall_eq 0 |>.mpr fun t ↦ ?_
    rw [← one_smul Γ(Y, V) t, hring.elim (1 : Γ(Y, V)) 0, zero_smul]
  have hψLoc_overlap (j l : Fin (n + 1)) (V : Y.Opens) (hVj : V ≤ U j) (hVl : V ≤ U l)
      (s : Γ(Y, V)) : ψLoc j V hVj s = ψLoc l V hVl s := by
    by_cases hne : Nonempty V
    · have _ : Nonempty V := hne
      have _ : Nonempty (U j) := ⟨⟨(Classical.arbitrary V).1, hVj (Classical.arbitrary V).2⟩⟩
      have _ : Nonempty (U l) := ⟨⟨(Classical.arbitrary V).1, hVl (Classical.arbitrary V).2⟩⟩
      have _ : Nonempty (U j ⊓ U l : Y.Opens) :=
        ⟨⟨(Classical.arbitrary V).1,
          hVj (Classical.arbitrary V).2, hVl (Classical.arbitrary V).2⟩⟩
      dsimp only [ψLoc]
      rw [← hgen_overlap j l V hVj hVl, smul_smul]
      congr 1
      apply Y.germToFunctionField_injective V
      rw [map_mul, map_pow, hφ_germ j V hVj s, hφ_germ l V hVl s,
        Y.presheaf.germ_res_apply (homOfLE hVl) (genericPoint Y) _ (ujl j l)]
      calc (Y.germToFunctionField (U j) (ujl j₀ j) ^ c * Λ₁ (Y.germToFunctionField V s)) *
            Y.germToFunctionField (U l) (ujl j l) ^ c
          = (Y.germToFunctionField (U j) (ujl j₀ j) * Y.germToFunctionField (U l) (ujl j l)) ^ c *
              Λ₁ (Y.germToFunctionField V s) := by rw [mul_pow]; ring
        _ = Y.germToFunctionField (U l) (ujl j₀ l) ^ c * Λ₁ (Y.germToFunctionField V s) := by
            rw [hmul_germ j l]
    · exact (hsub_empty V hne).elim _ _
  have hψLoc_res (j : Fin (n + 1)) {W V : Y.Opens} (hWV : W ≤ V) (hVU : V ≤ U j) (s : Γ(Y, V)) :
      T.presheaf.map (homOfLE hWV).op (ψLoc j V hVU s) =
      ψLoc j W (hWV.trans hVU) (Y.presheaf.map (homOfLE hWV).op s) := by
    by_cases hne : Nonempty W
    · have _ : Nonempty W := hne
      have _ : Nonempty V := ⟨⟨(Classical.arbitrary W).1, hWV (Classical.arbitrary W).2⟩⟩
      have _ : Nonempty (U j) :=
        ⟨⟨(Classical.arbitrary W).1, hVU (hWV (Classical.arbitrary W).2)⟩⟩
      dsimp only [ψLoc]
      rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← T.presheaf.map_comp]
      congr 1
      apply Y.germToFunctionField_injective W
      rw [Y.presheaf.germ_res_apply (homOfLE hWV) (genericPoint Y) _ _,
        hφ_germ j V hVU s, hφ_germ j W (hWV.trans hVU) _,
        Y.presheaf.germ_res_apply (homOfLE hWV) (genericPoint Y) _ s]
    · exact (hsub_empty W hne).elim _ _
  have hψLoc_add (j : Fin (n + 1)) (V : Y.Opens) (hVU : V ≤ U j) (s₁ s₂ : Γ(Y, V)) :
      ψLoc j V hVU (s₁ + s₂) = ψLoc j V hVU s₁ + ψLoc j V hVU s₂ := by
    by_cases hne : Nonempty V
    · have _ : Nonempty V := hne
      have _ : Nonempty (U j) := ⟨⟨(Classical.arbitrary V).1, hVU (Classical.arbitrary V).2⟩⟩
      dsimp only [ψLoc]
      rw [← add_smul]
      congr 1
      apply Y.germToFunctionField_injective V
      rw [map_add, hφ_germ j V hVU (s₁ + s₂), hφ_germ j V hVU s₁, hφ_germ j V hVU s₂,
        map_add, map_add, mul_add]
    · exact (hsub_empty V hne).elim _ _
  have hψLoc_smul (j : Fin (n + 1)) (V : Y.Opens) (hVU : V ≤ U j) (r s : Γ(Y, V)) :
      ψLoc j V hVU (r ^ p * s) = r • ψLoc j V hVU s := by
    by_cases hne : Nonempty V
    · have _ : Nonempty V := hne
      have _ : Nonempty (U j) := ⟨⟨(Classical.arbitrary V).1, hVU (Classical.arbitrary V).2⟩⟩
      dsimp only [ψLoc]
      rw [smul_smul]
      congr 1
      apply Y.germToFunctionField_injective V
      rw [map_mul, hφ_germ j V hVU (r ^ p * s), hφ_germ j V hVU s,
        map_mul, map_pow, hΛ₁_mul]; ring
    · exact (hsub_empty V hne).elim _ _
  let TSh : TopCat.Sheaf AddCommGrpCat Y := ⟨T.presheaf, T.isSheaf⟩
  have hglue (W : Y.Opens) (s : Γ(Y, W)) :
      ∃! t : Γ(T, W), ∀ j : Fin (n + 1),
        T.presheaf.map (homOfLE (inf_le_left : W ⊓ U j ≤ W)).op t =
        ψLoc j (W ⊓ U j) inf_le_right (Y.presheaf.map (homOfLE inf_le_left).op s) := by
    refine TSh.existsUnique_gluing' (fun j ↦ W ⊓ U j) W (fun j ↦ homOfLE inf_le_left) ?_
      (fun j ↦ ψLoc j (W ⊓ U j) inf_le_right (Y.presheaf.map (homOfLE inf_le_left).op s)) ?_
    · intro y hyW
      obtain ⟨j, hyj⟩ := Opens.mem_iSup.mp (hU_cov.symm ▸ Opens.mem_top y)
      exact Opens.mem_iSup.mpr ⟨j, hyW, hyj⟩
    · intro j l
      change T.presheaf.map (homOfLE (inf_le_left : (W ⊓ U j) ⊓ (W ⊓ U l) ≤ W ⊓ U j)).op _ =
        T.presheaf.map (homOfLE (inf_le_right : (W ⊓ U j) ⊓ (W ⊓ U l) ≤ W ⊓ U l)).op _
      rw [hψLoc_res j (inf_le_left : (W ⊓ U j) ⊓ (W ⊓ U l) ≤ W ⊓ U j) inf_le_right,
        hψLoc_res l (inf_le_right : (W ⊓ U j) ⊓ (W ⊓ U l) ≤ W ⊓ U l) inf_le_right]
      have hres_eq : Y.presheaf.map (homOfLE (inf_le_left : (W ⊓ U j) ⊓ (W ⊓ U l) ≤ W ⊓ U j)).op
            (Y.presheaf.map (homOfLE inf_le_left).op s) =
          Y.presheaf.map (homOfLE (inf_le_right : (W ⊓ U j) ⊓ (W ⊓ U l) ≤ W ⊓ U l)).op
            (Y.presheaf.map (homOfLE inf_le_left).op s) := by
        rw [← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp,
          ← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp]
        rfl
      rw [hres_eq]
      exact hψLoc_overlap j l ((W ⊓ U j) ⊓ (W ⊓ U l)) _ _ _
  let ψApp (W : Y.Opens) (s : Γ(Y, W)) : Γ(T, W) := (hglue W s).choose
  have hψApp_res (W : Y.Opens) (s : Γ(Y, W)) (j : Fin (n + 1)) :
      T.presheaf.map (homOfLE (inf_le_left : W ⊓ U j ≤ W)).op (ψApp W s) =
      ψLoc j (W ⊓ U j) inf_le_right (Y.presheaf.map (homOfLE inf_le_left).op s) :=
    (hglue W s).choose_spec.1 j
  have hψApp_uniq (W : Y.Opens) (s : Γ(Y, W)) (t : Γ(T, W))
      (ht : ∀ j : Fin (n + 1),
        T.presheaf.map (homOfLE (inf_le_left : W ⊓ U j ≤ W)).op t =
        ψLoc j (W ⊓ U j) inf_le_right (Y.presheaf.map (homOfLE inf_le_left).op s)) :
      t = ψApp W s :=
    (hglue W s).choose_spec.2 t ht
  let toOrig (W : Y.Opens) : Γ(Y, F ⁻¹ᵁ W) →+* Γ(Y, W) :=
    (Y.presheaf.map (homOfLE (Scheme.frobenius_preimage hY W).ge).op).hom
  have htoOrig_pow (W : Y.Opens) (r : Γ(Y, W)) : toOrig W (F.app W r) = r ^ p := by
    change F.appLE W W (Scheme.frobenius_preimage hY W).ge r = r ^ p
    rw [Scheme.frobenius_appLE_apply]
    have hid : Y.presheaf.map
        (homOfLE ((Scheme.frobenius_preimage hY W).ge.trans
          (Scheme.frobenius_preimage hY W).le)).op = 𝟙 Γ(Y, W) := by
      rw [Subsingleton.elim (homOfLE _) (𝟙 W), op_id, Y.presheaf.map_id]
    rw [hid]; rfl
  have htoOrig_nat {W₁ W₂ : Y.Opens} (h : W₂ ⟶ W₁) (s : Γ(Y, F ⁻¹ᵁ W₁)) :
      toOrig W₂ (Y.presheaf.map ((Opens.map F.base).map h).op s) =
        Y.presheaf.map h.op (toOrig W₁ s) := by
    change (Y.presheaf.map ((Opens.map F.base).map h).op ≫
        Y.presheaf.map (homOfLE (Scheme.frobenius_preimage hY W₂).ge).op) s =
      (Y.presheaf.map (homOfLE (Scheme.frobenius_preimage hY W₁).ge).op ≫
        Y.presheaf.map h.op) s
    rw [← Y.presheaf.map_comp, ← Y.presheaf.map_comp]
    rfl
  let FPush : _root_.SheafOfModules Y.ringCatSheaf :=
    (Scheme.Modules.pushforward F).obj (𝟙_ Y.Modules)
  let TMod : _root_.SheafOfModules Y.ringCatSheaf := T
  let ψT : (Scheme.Modules.pushforward F).obj (𝟙_ Y.Modules) ⟶ T :=
    ⟨PresheafOfModules.homMk (M₁ := FPush.val) (M₂ := TMod.val)
      { app := fun W ↦ AddCommGrpCat.ofHom
          { toFun := fun s ↦ ψApp W.unop (toOrig W.unop s)
            map_zero' := by
              change ψApp W.unop (toOrig W.unop (0 : Γ(Y, F ⁻¹ᵁ W.unop))) = 0
              rw [map_zero]
              refine (hψApp_uniq W.unop 0 0 fun j ↦ ?_).symm
              rw [map_zero, map_zero]
              have h0 := hψLoc_add j (W.unop ⊓ U j) inf_le_right 0 0
              rw [add_zero] at h0
              exact ((add_sub_cancel_right _ _).symm.trans
                ((congrArg (· - ψLoc j (W.unop ⊓ U j) inf_le_right 0) h0.symm).trans
                  (sub_self _))).symm
            map_add' := fun s₁ s₂ ↦ by
              let s₁' : Γ(Y, F ⁻¹ᵁ W.unop) := s₁
              let s₂' : Γ(Y, F ⁻¹ᵁ W.unop) := s₂
              change ψApp W.unop (toOrig W.unop (s₁' + s₂')) =
                ψApp W.unop (toOrig W.unop s₁') + ψApp W.unop (toOrig W.unop s₂')
              rw [map_add]
              refine (hψApp_uniq W.unop (toOrig W.unop s₁' + toOrig W.unop s₂')
                (ψApp W.unop (toOrig W.unop s₁') + ψApp W.unop (toOrig W.unop s₂'))
                fun j ↦ ?_).symm
              rw [map_add, hψApp_res, hψApp_res, map_add, hψLoc_add] }
        naturality := fun W₁ W₂ h ↦ by
          ext s
          change ψApp W₂.unop
              (toOrig W₂.unop (Y.presheaf.map ((Opens.map F.base).map h.unop).op s)) =
            T.presheaf.map h (ψApp W₁.unop (toOrig W₁.unop s))
          rw [htoOrig_nat h.unop s]
          refine (hψApp_uniq W₂.unop (Y.presheaf.map h (toOrig W₁.unop s))
            (T.presheaf.map h (ψApp W₁.unop (toOrig W₁.unop s))) fun j ↦ ?_).symm
          have hle : W₂.unop ⊓ U j ≤ W₁.unop ⊓ U j := inf_le_inf_right (U j) h.unop.le
          have h1 : T.presheaf.map (homOfLE (inf_le_left : W₂.unop ⊓ U j ≤ W₂.unop)).op
              (T.presheaf.map h (ψApp W₁.unop (toOrig W₁.unop s))) =
              T.presheaf.map (homOfLE hle).op
                (T.presheaf.map (homOfLE (inf_le_left : W₁.unop ⊓ U j ≤ W₁.unop)).op
                  (ψApp W₁.unop (toOrig W₁.unop s))) := by
            rw [← ConcreteCategory.comp_apply, ← T.presheaf.map_comp,
              ← ConcreteCategory.comp_apply, ← T.presheaf.map_comp]
            rfl
          rw [h1, hψApp_res, hψLoc_res j hle inf_le_right]
          congr 1
          rw [← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp,
            ← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp]
          rfl }
      fun W r s ↦ by
        let r' : Γ(Y, W.unop) := r
        let s' : Γ(Y, F ⁻¹ᵁ W.unop) := s
        change ψApp W.unop (toOrig W.unop ((F.app W.unop r') * s')) =
          r' • ψApp W.unop (toOrig W.unop s')
        rw [map_mul, htoOrig_pow W.unop r']
        refine (hψApp_uniq W.unop (r' ^ p * toOrig W.unop s')
          (r' • ψApp W.unop (toOrig W.unop s')) fun j ↦ ?_).symm
        rw [Scheme.Modules.map_smul, hψApp_res, map_mul, map_pow, hψLoc_smul]⟩
  refine ⟨ψT, ?_⟩
  change ψApp (U j₀) (toOrig (U j₀) 1) = D₀ • gen j₀
  rw [map_one]
  refine (hψApp_uniq (U j₀) 1 (D₀ • gen j₀) fun j ↦ ?_).symm
  have hD_eq : D₀ • gen j₀ = ψLoc j₀ (U j₀) le_rfl 1 := by
    dsimp only [ψLoc]
    have h1 : T.presheaf.map (homOfLE (le_rfl : U j₀ ≤ U j₀)).op (gen j₀) = gen j₀ := by
      simp
    rw [h1]
    congr 1
    apply Y.germToFunctionField_injective (U j₀)
    rw [hφ_germ j₀ (U j₀) le_rfl 1, hujl_self, map_one, one_pow, one_mul, hΛ₁_1]
  rw [hD_eq, hψLoc_res j₀ inf_le_left le_rfl 1]
  exact hψLoc_overlap j₀ j (U j₀ ⊓ U j) inf_le_left inf_le_right _

/-- On an integral closed subscheme `i : Y ↪ Proj (Sym_K (Fin (n+1) → K))` over an algebraically
closed field `K` of prime characteristic `p`, there exist `b₀ : ℕ` and an `𝒪_Y`-module morphism
`ψ : F_* 𝒪_Y ⟶ (A_Y.zpow ((p - 1) * b₀)).obj` whose cokernel has strictly smaller support `< ⊤`. -/
theorem exists_frobenius_hom_twisting_with_proper_cokernel
    {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {n : ℕ}
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [IsIntegral Y]
    (i : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)))
    [IsClosedImmersion i] [i.IsOver (Spec (.of K))]
    (hY : (p : Γ(Y, ⊤)) = 0)
    (A : InvertibleSheaf Y)
    (hA : LineBundleClass.mk A =
      LineBundleClass.pullback i (LineBundleClass.mk (symTwistingOne K (Fin (n + 1) → K)))) :
    ∃ (b₀ : ℕ) (ψ : (Scheme.Modules.pushforward (Y.frobenius p hY)).obj (𝟙_ Y.Modules) ⟶
        (A.zpow (((p - 1) * b₀ : ℕ) : ℤ)).obj),
      have _ : IsFinite (Y.frobenius p hY) := by
        have _ : IsLocallyNoetherian (Spec (.of K)) := isLocallyNoetherian_Spec.mpr inferInstance
        have _ : LocallyOfFiniteType (Y ↘ Spec (.of K)) := by
          have : Y ↘ Spec (.of K) = i ≫ TauCeti.SymmetricAlgebra.projToSpec K (Fin (n + 1) → K) :=
            (inferInstance : i.IsOver (Spec (.of K))).1.symm
          rw [this]; infer_instance
        exact Scheme.isFinite_frobenius (Y ↘ Spec (.of K)) hY
      have _ : IsLocallyNoetherian Y := by
        have _ : IsLocallyNoetherian (Spec (.of K)) := isLocallyNoetherian_Spec.mpr inferInstance
        have _ : LocallyOfFiniteType (Y ↘ Spec (.of K)) := by
          have : Y ↘ Spec (.of K) = i ≫ TauCeti.SymmetricAlgebra.projToSpec K (Fin (n + 1) → K) :=
            (inferInstance : i.IsOver (Spec (.of K))).1.symm
          rw [this]; infer_instance
        exact LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
      have _ : ((Scheme.Modules.pushforward (Y.frobenius p hY)).obj (𝟙_ Y.Modules)).IsCoherent :=
        Scheme.Modules.instIsCoherentPushforwardObjOfIsFinite (Y.frobenius p hY) (𝟙_ Y.Modules)
      have _ : (A.zpow (((p - 1) * b₀ : ℕ) : ℤ)).obj.IsCoherent := by
        have _ : (A.zpow (((p - 1) * b₀ : ℕ) : ℤ)).obj.IsFinitePresentation :=
          isFinitePresentation_invertibleObj _
        infer_instance
      have _ : (cokernel ψ).IsCoherent := Scheme.Modules.instIsCoherentCokernel ψ
      ((cokernel ψ).annihilator (coherent_finiteSections (cokernel ψ))).support < ⊤ := by
  let b := Pi.basisFun K (Fin (n + 1))
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)
  let P := Proj 𝒜
  let x : Fin (n + 1) → SymmetricAlgebra K (Fin (n + 1) → K) :=
    fun j ↦ SymmetricAlgebra.ι K (Fin (n + 1) → K) (b j)
  have hx (j : Fin (n + 1)) : x j ∈ 𝒜 1 :=
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin (n + 1) → K) (b j)
  let D : Fin (n + 1) → P.Opens := fun j ↦ Proj.basicOpen 𝒜 (x j)
  let U : Fin (n + 1) → Y.Opens := fun j ↦ i ⁻¹ᵁ D j
  have hD_aff (j : Fin (n + 1)) : IsAffineOpen (D j) :=
    Proj.isAffineOpen_basicOpen 𝒜 (x j) (hx j) one_pos
  have hU_aff (j : Fin (n + 1)) : IsAffineOpen (U j) := (hD_aff j).preimage i
  have hD_cov : ⨆ j : Fin (n + 1), D j = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K (Fin (n + 1) → K) b b.span_eq
  have hU_cov : ⨆ j : Fin (n + 1), U j = ⊤ := by
    rw [← i.iSup_preimage_eq_top hD_cov]
  have _ : LocallyOfFiniteType (Y ↘ Spec (.of K)) := by
    have : Y ↘ Spec (.of K) = i ≫ TauCeti.SymmetricAlgebra.projToSpec K (Fin (n + 1) → K) :=
      (inferInstance : i.IsOver (Spec (.of K))).1.symm
    rw [this]; infer_instance
  have _ : IsLocallyNoetherian Y := by
    have _ : IsLocallyNoetherian (Spec (.of K)) := isLocallyNoetherian_Spec.mpr inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  let F := Y.frobenius p hY
  have _ : IsFinite F := Scheme.isFinite_frobenius (Y ↘ Spec (.of K)) hY
  have hcharL : CharP Y.functionField p := by
    let fK : K →+* Y.functionField :=
      (Y.germToFunctionField ⊤).hom.comp
        (((Y ↘ Spec (.of K)).appTop).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)
    exact charP_of_injective_ringHom fK.injective p
  obtain ⟨Λ, hΛ1, hΛmul⟩ := exists_frobenius_splitting_on_field (L := Y.functionField) p
  -- Pick a nonempty chart `U j₀`
  obtain ⟨j₀, hj₀_mem⟩ := Opens.mem_iSup.mp (hU_cov.symm ▸ Opens.mem_top (genericPoint Y))
  have _ : Nonempty (U j₀) := ⟨⟨genericPoint Y, hj₀_mem⟩⟩
  -- Define ratio functions `ujl j l = i^*(x j / x l) ∈ Γ(Y, U l)`
  let ujl (j l : Fin (n + 1)) : Γ(Y, U l) := i.app (D l) (ratioSec (x j) (x l) (hx j) (hx l))
  have hbasic_u (j l : Fin (n + 1)) : Y.basicOpen (ujl j l) = U l ⊓ U j := by
    change Y.basicOpen (i.app (D l) (ratioSec (x j) (x l) (hx j) (hx l))) = i ⁻¹ᵁ D l ⊓ i ⁻¹ᵁ D j
    rw [← Scheme.preimage_basicOpen, basicOpen_ratioSec]; rfl
  have hujl_self (j : Fin (n + 1)) : ujl j j = 1 := by
    change i.app (D j) (ratioSec (x j) (x j) (hx j) (hx j)) = 1
    rw [ratioSec_self, map_one]
  -- Finiteness of `p`-th power map on each `Γ(Y, U j)`
  have hfin_pow (j : Fin (n + 1)) :
      (TauCeti.powRingHom Γ(Y, U j) p (Scheme.natCast_app_eq_zero hY (U j))).Finite := by
    have hf := IsFinite.finite_app F (U j) (hU_aff j)
    rw [Scheme.Hom.app_eq_appLE, F.appLE_congr _ rfl (Scheme.frobenius_preimage hY (U j))
      (fun g ↦ g.hom.Finite)] at hf
    have hFapp : (F.appLE (U j) (U j) (Scheme.frobenius_preimage hY (U j)).ge).hom =
        TauCeti.powRingHom Γ(Y, U j) p (Scheme.natCast_app_eq_zero hY (U j)) := by
      ext s; simp [F]
    rwa [hFapp] at hf
  -- Clear denominators on a finite `p`-power generating set of `Γ(Y, U j₀)`
  have hclear0 : ∃ D₀ : Γ(Y, U j₀), D₀ ≠ 0 ∧ ∀ a : Γ(Y, U j₀),
      Y.germToFunctionField (U j₀) D₀ * Λ (Y.germToFunctionField (U j₀) a) ∈
        Set.range (Y.germToFunctionField (U j₀)) := by
    obtain ⟨S₀, hS₀⟩ := exists_finset_span_of_ringHom_finite (hfin_pow j₀)
    have _ : IsFractionRing Γ(Y, U j₀) Y.functionField :=
      functionField_isFractionRing_of_isAffineOpen Y (U j₀) (hU_aff j₀)
    have hdenom (g : Γ(Y, U j₀)) : ∃ d : Γ(Y, U j₀), d ≠ 0 ∧
        Y.germToFunctionField (U j₀) d * Λ (Y.germToFunctionField (U j₀) g) ∈
          Set.range (Y.germToFunctionField (U j₀)) := by
      obtain ⟨⟨n_g, d_g⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors Γ(Y, U j₀))
        (Λ (Y.germToFunctionField (U j₀) g))
      refine ⟨d_g.1, nonZeroDivisors.ne_zero d_g.2, n_g, ?_⟩
      change algebraMap Γ(Y, U j₀) Y.functionField n_g =
        algebraMap Γ(Y, U j₀) Y.functionField d_g.1 * Λ (Y.germToFunctionField (U j₀) g)
      rw [mul_comm, ← hnd]
    choose dg hdg_ne hdg_mem using hdenom
    let D₀ : Γ(Y, U j₀) := ∏ g ∈ S₀, dg g
    have hD₀_ne : D₀ ≠ 0 := by
      have _ : IsDomain Γ(Y, U j₀) :=
        Function.Injective.isDomain (Y.germToFunctionField (U j₀)).hom
          (Y.germToFunctionField_injective (U j₀))
      exact Finset.prod_ne_zero_iff.mpr fun g _ ↦ hdg_ne g
    have hD₀_mem : ∀ g ∈ S₀,
        Y.germToFunctionField (U j₀) D₀ * Λ (Y.germToFunctionField (U j₀) g) ∈
          Set.range (Y.germToFunctionField (U j₀)) := fun g hg ↦ by
      classical
      obtain ⟨t, ht⟩ := hdg_mem g
      let rest : Γ(Y, U j₀) := ∏ g' ∈ S₀.erase g, dg g'
      have hprod : D₀ = rest * dg g := (Finset.prod_erase_mul S₀ dg hg).symm
      refine ⟨rest * t, ?_⟩
      rw [map_mul, ht, hprod, map_mul, mul_assoc]
    choose t₀ ht₀ using fun g : S₀ ↦ hD₀_mem g.1 g.2
    refine ⟨D₀, hD₀_ne, fun a ↦ ?_⟩
    obtain ⟨coeff, hcoeff⟩ := hS₀ a
    refine ⟨∑ g ∈ S₀.attach, coeff g * t₀ g, ?_⟩
    rw [hcoeff, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [TauCeti.powRingHom_apply, map_mul, map_pow, hΛmul, ht₀ g]
    ring
  obtain ⟨D₀, hD₀_ne, hD₀_pres⟩ := hclear0
  let Λ₁ : Y.functionField →+ Y.functionField :=
    (AddMonoidHom.mulLeft (Y.germToFunctionField (U j₀) D₀)).comp Λ
  have hΛ₁_1 : Λ₁ 1 = Y.germToFunctionField (U j₀) D₀ := by
    simp [Λ₁, hΛ1]
  have hΛ₁_mul (a b : Y.functionField) : Λ₁ (a ^ p * b) = a * Λ₁ b := by
    change Y.germToFunctionField (U j₀) D₀ * Λ (a ^ p * b) =
      a * (Y.germToFunctionField (U j₀) D₀ * Λ b)
    rw [hΛmul]; ring
  -- Clear poles along `ujl j₀ j` on every nonempty chart `U j`
  have hclear_j (j : Fin (n + 1)) : ∃ b_j : ℕ, ∀ (hne : Nonempty (U j)) (a : Γ(Y, U j)),
      (Y.germToFunctionField (U j) (ujl j₀ j)) ^ b_j * Λ₁ (Y.germToFunctionField (U j) a) ∈
        Set.range (Y.germToFunctionField (U j)) := by
    by_cases hne : Nonempty (U j)
    · have _ : Nonempty (U j) := hne
      have hUjUj0 : Nonempty (U j ⊓ U j₀ : Y.Opens) :=
        ⟨⟨genericPoint Y, Scheme.genericPoint_mem (U j), hj₀_mem⟩⟩
      obtain ⟨Sj, hSj⟩ := exists_finset_span_of_ringHom_finite (hfin_pow j)
      -- Each `g ∈ Γ(Y, U j)` has `Λ₁ (germ g) ∈ range (germ (U j ⊓ U j₀))`, clearing by `ujl j₀ j`
      have hgen_pow (g : Γ(Y, U j)) : ∃ b_g : ℕ,
          (Y.germToFunctionField (U j) (ujl j₀ j)) ^ b_g * Λ₁ (Y.germToFunctionField (U j) g) ∈
            Set.range (Y.germToFunctionField (U j)) := by
        -- Step 1: express `germ g` on `U j ⊓ U j₀ = Y.basicOpen (ujl j j₀)` over `Γ(Y, U j₀)`
        have hΛ₁_prod : ∃ k₀ : ℕ, (Y.germToFunctionField (U j₀) (ujl j j₀)) ^ k₀ *
            Λ₁ (Y.germToFunctionField (U j) g) ∈ Set.range (Y.germToFunctionField (U j₀)) := by
          let _ : Algebra Γ(Y, U j₀) Γ(Y, U j ⊓ U j₀) :=
            (Y.presheaf.map (homOfLE inf_le_right).op).hom.toAlgebra
          have hloc0 : IsLocalization.Away (ujl j j₀) Γ(Y, U j ⊓ U j₀) := by
            have heq : U j ⊓ U j₀ = Y.basicOpen (ujl j j₀) := by rw [hbasic_u, inf_comm]
            exact (hU_aff j₀).isLocalization_of_eq_basicOpen (ujl j j₀) (homOfLE inf_le_right) heq
          let g_int : Γ(Y, U j ⊓ U j₀) := Y.presheaf.map (homOfLE inf_le_left).op g
          obtain ⟨⟨a₀, ⟨_, k₀, rfl⟩⟩, ha₀⟩ :=
            IsLocalization.surj (Submonoid.powers (ujl j j₀)) g_int
          refine ⟨k₀, ?_⟩
          have hgerm_eq : Y.germToFunctionField (U j) g *
              (Y.germToFunctionField (U j₀) (ujl j j₀)) ^ k₀ =
              Y.germToFunctionField (U j₀) a₀ := by
            have h1 := congrArg (Y.germToFunctionField (U j ⊓ U j₀)) ha₀
            have hres1 : Y.germToFunctionField (U j ⊓ U j₀) g_int =
                Y.germToFunctionField (U j) g :=
              Y.presheaf.germ_res_apply (homOfLE inf_le_left) (genericPoint Y) _ g
            have hres2 (s : Γ(Y, U j₀)) :
                Y.germToFunctionField (U j ⊓ U j₀) (algebraMap Γ(Y, U j₀) Γ(Y, U j ⊓ U j₀) s) =
                  Y.germToFunctionField (U j₀) s :=
              Y.presheaf.germ_res_apply (homOfLE inf_le_right) (genericPoint Y) _ s
            rw [map_mul, hres1, hres2, hres2, map_pow] at h1
            exact h1
          have hstep : (Y.germToFunctionField (U j₀) (ujl j j₀)) ^ k₀ *
              Λ₁ (Y.germToFunctionField (U j) g) =
              Λ₁ (Y.germToFunctionField (U j₀) ((ujl j j₀) ^ ((p - 1) * k₀) * a₀)) := by
            rw [← hΛ₁_mul]
            congr 1
            rw [map_mul, map_pow, ← hgerm_eq]
            have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
            calc (Y.germToFunctionField (U j₀) (ujl j j₀) ^ k₀) ^ p * Y.germToFunctionField (U j) g
                = Y.germToFunctionField (U j₀) (ujl j j₀) ^ (p * k₀) *
                    Y.germToFunctionField (U j) g := by
                  rw [← pow_mul, mul_comm k₀ p]
              _ = Y.germToFunctionField (U j₀) (ujl j j₀) ^ ((p - 1) * k₀) *
                  (Y.germToFunctionField (U j) g *
                    Y.germToFunctionField (U j₀) (ujl j j₀) ^ k₀) := by
                  have hpk : p * k₀ = (p - 1) * k₀ + k₀ := by
                    calc p * k₀ = (p - 1 + 1) * k₀ := by rw [hp1]
                      _ = (p - 1) * k₀ + k₀ := by rw [add_mul, one_mul]
                  rw [hpk, pow_add]; ring
          rw [hstep]
          exact hD₀_pres _
        obtain ⟨k₀, t₀, ht₀⟩ := hΛ₁_prod
        -- Restrict `t₀ / (ujl j j₀)^k₀` to `U j ⊓ U j₀`, then clear denominators along `ujl j₀ j`
        let _ : Algebra Γ(Y, U j) Γ(Y, U j ⊓ U j₀) :=
          (Y.presheaf.map (homOfLE inf_le_left).op).hom.toAlgebra
        have hlocj : IsLocalization.Away (ujl j₀ j) Γ(Y, U j ⊓ U j₀) :=
          (hU_aff j).isLocalization_of_eq_basicOpen (ujl j₀ j) (homOfLE inf_le_left)
            (hbasic_u j₀ j).symm
        have hunit : IsUnit
            (Y.presheaf.map (homOfLE inf_le_right : U j ⊓ U j₀ ⟶ U j₀).op (ujl j j₀)) := by
          have heq : U j ⊓ U j₀ = Y.basicOpen (ujl j j₀) := by rw [hbasic_u, inf_comm]
          have hres_eq : Y.presheaf.map (homOfLE inf_le_right : U j ⊓ U j₀ ⟶ U j₀).op (ujl j j₀) =
              Y.presheaf.map (homOfLE heq.le).op
                (Y.presheaf.map (homOfLE (Y.basicOpen_le (ujl j j₀))).op (ujl j j₀)) := by
            symm
            rw [← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp]
            rfl
          rw [hres_eq]
          exact (Y.toRingedSpace.isUnit_res_basicOpen (ujl j j₀)).map _
        let uinv := hunit.unit⁻¹
        let q_int : Γ(Y, U j ⊓ U j₀) :=
          Y.presheaf.map (homOfLE inf_le_right).op t₀ * (uinv : Γ(Y, U j ⊓ U j₀)) ^ k₀
        have hq_germ : Y.germToFunctionField (U j ⊓ U j₀) q_int =
            Λ₁ (Y.germToFunctionField (U j) g) := by
          have hne_u : (Y.germToFunctionField (U j₀) (ujl j j₀)) ^ k₀ ≠ 0 := by
            have h1 : Y.germToFunctionField (U j₀) (ujl j j₀) ≠ 0 := by
              have hu1 := congrArg (Y.germToFunctionField (U j ⊓ U j₀)) hunit.mul_val_inv
              rw [map_mul, map_one, Y.presheaf.germ_res_apply (homOfLE inf_le_right)
                (genericPoint Y) _ (ujl j j₀)] at hu1
              exact left_ne_zero_of_mul_eq_one hu1
            exact pow_ne_zero k₀ h1
          apply mul_left_cancel₀ hne_u
          rw [← ht₀]
          have h1 : Y.germToFunctionField (U j₀) (ujl j j₀) *
              Y.germToFunctionField (U j ⊓ U j₀) (uinv : Γ(Y, U j ⊓ U j₀)) = 1 := by
            have hu1 := congrArg (Y.germToFunctionField (U j ⊓ U j₀)) hunit.mul_val_inv
            rw [map_mul, map_one, Y.presheaf.germ_res_apply (homOfLE inf_le_right)
              (genericPoint Y) _ (ujl j j₀)] at hu1
            exact hu1
          calc (Y.germToFunctionField (U j₀) (ujl j j₀)) ^ k₀ *
                Y.germToFunctionField (U j ⊓ U j₀) q_int
              = ((Y.germToFunctionField (U j₀) (ujl j j₀) *
                  Y.germToFunctionField (U j ⊓ U j₀) (uinv : Γ(Y, U j ⊓ U j₀))) ^ k₀) *
                  Y.germToFunctionField (U j ⊓ U j₀)
                    (Y.presheaf.map (homOfLE inf_le_right).op t₀) := by
                simp only [q_int, map_mul, map_pow, mul_pow]; ring
            _ = Y.germToFunctionField (U j₀) t₀ := by
                rw [h1, one_pow, one_mul,
                  Y.presheaf.germ_res_apply (homOfLE inf_le_right) (genericPoint Y) _ t₀]
        obtain ⟨⟨t_j, ⟨_, b_g, rfl⟩⟩, ht_j⟩ :=
          IsLocalization.surj (Submonoid.powers (ujl j₀ j)) q_int
        refine ⟨b_g, t_j, ?_⟩
        have h1 := congrArg (Y.germToFunctionField (U j ⊓ U j₀)) ht_j
        have hres (s : Γ(Y, U j)) :
            Y.germToFunctionField (U j ⊓ U j₀) (algebraMap Γ(Y, U j) Γ(Y, U j ⊓ U j₀) s) =
              Y.germToFunctionField (U j) s :=
          Y.presheaf.germ_res_apply (homOfLE inf_le_left) (genericPoint Y) _ s
        rw [map_mul, hq_germ, hres, hres, map_pow, mul_comm] at h1
        exact h1.symm
      choose bg hbg using hgen_pow
      let b_j : ℕ := Sj.sup bg
      refine ⟨b_j, fun _ a ↦ ?_⟩
      obtain ⟨coeff, hcoeff⟩ := hSj a
      have htg (g : Sj) : ∃ t : Γ(Y, U j),
          Y.germToFunctionField (U j) t =
            (Y.germToFunctionField (U j) (ujl j₀ j)) ^ b_j *
              Λ₁ (Y.germToFunctionField (U j) g.1) := by
        obtain ⟨t, ht⟩ := hbg g.1
        have hle : bg g.1 ≤ b_j := Finset.le_sup g.2
        refine ⟨(ujl j₀ j) ^ (b_j - bg g.1) * t, ?_⟩
        rw [map_mul, map_pow, ht, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      choose tj htj using htg
      refine ⟨∑ g ∈ Sj.attach, coeff g * tj g, ?_⟩
      rw [hcoeff, map_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp only [TauCeti.powRingHom_apply, map_mul, map_pow, hΛ₁_mul, htj g]
      ring
    · exact ⟨0, fun hne' _ ↦ absurd hne' hne⟩
  choose bj hbj using hclear_j
  let b₀ : ℕ := Finset.univ.sup bj
  let c : ℕ := (p - 1) * b₀
  have hb₀_le_c : ∀ j : Fin (n + 1), bj j ≤ c := fun j ↦ by
    have h1 : bj j ≤ b₀ := Finset.le_sup (Finset.mem_univ j)
    have hp2 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
    calc bj j ≤ b₀ := h1
      _ = 1 * b₀ := (one_mul b₀).symm
      _ ≤ (p - 1) * b₀ := Nat.mul_le_mul_right b₀ hp2
  have hchart_mem (j : Fin (n + 1)) [Nonempty (U j)] (a : Γ(Y, U j)) :
      (Y.germToFunctionField (U j) (ujl j₀ j)) ^ c * Λ₁ (Y.germToFunctionField (U j) a) ∈
        Set.range (Y.germToFunctionField (U j)) := by
    obtain ⟨t, ht⟩ := hbj j ‹_› a
    refine ⟨(ujl j₀ j) ^ (c - bj j) * t, ?_⟩
    rw [map_mul, map_pow, ht, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hb₀_le_c j)]
  -- Extend from `U j` to every nonempty open `V ≤ U j` via local regularity
  have hopen_mem (j : Fin (n + 1)) (V : Y.Opens) (hVU : V ≤ U j) [Nonempty V] [Nonempty (U j)]
      (s : Γ(Y, V)) :
      ∃ t : Γ(Y, V), Y.germToFunctionField V t =
        (Y.germToFunctionField (U j) (ujl j₀ j)) ^ c * Λ₁ (Y.germToFunctionField V s) := by
    refine TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_range
      fun y hyV ↦ ?_
    obtain ⟨h, hWle, hyW⟩ := (hU_aff j).exists_basicOpen_le ⟨y, hyV⟩ (hVU hyV)
    let W := Y.basicOpen h
    have _ : Nonempty W := ⟨⟨y, hyW⟩⟩
    have hlocW : IsLocalization.Away h Γ(Y, W) := (hU_aff j).isLocalization_basicOpen h
    let sW : Γ(Y, W) := Y.presheaf.map (homOfLE hWle).op s
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers h) sW
    have hgerm_s : Y.germToFunctionField V s * (Y.germToFunctionField (U j) h) ^ k =
        Y.germToFunctionField (U j) a := by
      have h1 := congrArg (Y.germToFunctionField W) ha
      have hres1 : Y.germToFunctionField W sW = Y.germToFunctionField V s :=
        Y.presheaf.germ_res_apply (homOfLE hWle) (genericPoint Y) _ s
      have hres2 (z : Γ(Y, U j)) :
          Y.germToFunctionField W (algebraMap Γ(Y, U j) Γ(Y, W) z) =
            Y.germToFunctionField (U j) z :=
        Y.presheaf.germ_res_apply (homOfLE (Y.basicOpen_le h)) (genericPoint Y) _ z
      rw [map_mul, hres1, hres2, hres2, map_pow] at h1
      exact h1
    have hprod_mem : (Y.germToFunctionField (U j) h) ^ k *
        ((Y.germToFunctionField (U j) (ujl j₀ j)) ^ c * Λ₁ (Y.germToFunctionField V s)) ∈
        Set.range (Y.germToFunctionField (U j)) := by
      have heq : (Y.germToFunctionField (U j) h) ^ k *
          ((Y.germToFunctionField (U j) (ujl j₀ j)) ^ c * Λ₁ (Y.germToFunctionField V s)) =
          (Y.germToFunctionField (U j) (ujl j₀ j)) ^ c *
            Λ₁ (Y.germToFunctionField (U j) (h ^ ((p - 1) * k) * a)) := by
        rw [mul_left_comm, ← hΛ₁_mul]
        congr 2
        rw [map_mul, map_pow, ← hgerm_s]
        have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
        calc (Y.germToFunctionField (U j) h ^ k) ^ p * Y.germToFunctionField V s
            = Y.germToFunctionField (U j) h ^ (p * k) * Y.germToFunctionField V s := by
              rw [← pow_mul, mul_comm k p]
          _ = Y.germToFunctionField (U j) h ^ ((p - 1) * k) *
              (Y.germToFunctionField V s * Y.germToFunctionField (U j) h ^ k) := by
              have hpk : p * k = (p - 1) * k + k := by
                calc p * k = (p - 1 + 1) * k := by rw [hp1]
                  _ = (p - 1) * k + k := by rw [add_mul, one_mul]
              rw [hpk, pow_add]; ring
      rw [heq]
      exact hchart_mem j _
    obtain ⟨tU, htU⟩ := hprod_mem
    have hunit_h : IsUnit (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op h) :=
      Y.toRingedSpace.isUnit_res_basicOpen h
    let uinv_h := hunit_h.unit⁻¹
    let tW : Γ(Y, W) :=
      Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op tU * (uinv_h : Γ(Y, W)) ^ k
    refine ⟨Y.presheaf.germ W y hyW tW, ?_⟩
    rw [Scheme.algebraMap_germ_eq_germToFunctionField Y hyW tW]
    have hne_h : (Y.germToFunctionField (U j) h) ^ k ≠ 0 := by
      have hu1 := congrArg (Y.germToFunctionField W) hunit_h.mul_val_inv
      rw [map_mul, map_one, Y.presheaf.germ_res_apply (homOfLE (Y.basicOpen_le h))
        (genericPoint Y) _ h] at hu1
      exact pow_ne_zero k (left_ne_zero_of_mul_eq_one hu1)
    apply mul_left_cancel₀ hne_h
    rw [← htU]
    have h1 : Y.germToFunctionField (U j) h *
        Y.germToFunctionField W (uinv_h : Γ(Y, W)) = 1 := by
      have hu1 := congrArg (Y.germToFunctionField W) hunit_h.mul_val_inv
      rw [map_mul, map_one, Y.presheaf.germ_res_apply (homOfLE (Y.basicOpen_le h))
        (genericPoint Y) _ h] at hu1
      exact hu1
    calc (Y.germToFunctionField (U j) h) ^ k * Y.germToFunctionField W tW
        = ((Y.germToFunctionField (U j) h *
            Y.germToFunctionField W (uinv_h : Γ(Y, W))) ^ k) *
            Y.germToFunctionField W (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op tU) := by
          simp only [tW, map_mul, map_pow, mul_pow]; ring
      _ = Y.germToFunctionField (U j) tU := by
          rw [h1, one_pow, one_mul,
            Y.presheaf.germ_res_apply (homOfLE (Y.basicOpen_le h)) (genericPoint Y) _ tU]
  -- Build local maps into `T := i^* (Proj.twistingSheaf 𝒜 c)` and glue via helper lemma
  let T : Y.Modules := (Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 (c : ℤ))
  let gen (j : Fin (n + 1)) : Γ(T, U j) :=
    i.pullbackSections (Proj.twistingSheaf 𝒜 (c : ℤ)) (D j)
      (Proj.twistingSheaf.chartGenerator (c : ℤ) (x j) (hx j) (D j) le_rfl)
  have hgen_overlap (j l : Fin (n + 1)) (V : Y.Opens) (hVj : V ≤ U j) (hVl : V ≤ U l) :
      (Y.presheaf.map (homOfLE hVl).op (ujl j l) ^ c) • T.presheaf.map (homOfLE hVl).op (gen l) =
      T.presheaf.map (homOfLE hVj).op (gen j) :=
    pullback_res_ratioSec_pow_smul_chartGenerator i (x j) (x l) (hx j) (hx l) c V hVj hVl
  have hmul_germ (j l : Fin (n + 1)) [Nonempty (U j)] [Nonempty (U l)]
      [Nonempty (U j ⊓ U l : Y.Opens)] :
      Y.germToFunctionField (U j) (ujl j₀ j) * Y.germToFunctionField (U l) (ujl j l) =
      Y.germToFunctionField (U l) (ujl j₀ l) := by
    have hDmul := res_ratioSec_mul (x j₀) (x j) (x l) (hx j₀) (hx j) (hx l)
      (U := D j ⊓ D l) inf_le_left inf_le_right
    have hn1 : i.app (D j ⊓ D l)
        (P.presheaf.map (homOfLE inf_le_left).op (ratioSec (x j₀) (x j) (hx j₀) (hx j))) =
        Y.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (ujl j₀ j) := by
      change (P.presheaf.map (homOfLE inf_le_left).op ≫ i.app (D j ⊓ D l)) _ = _
      rw [i.naturality]; rfl
    have hn2 : i.app (D j ⊓ D l)
        (P.presheaf.map (homOfLE inf_le_right).op (ratioSec (x j) (x l) (hx j) (hx l))) =
        Y.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (ujl j l) := by
      change (P.presheaf.map (homOfLE inf_le_right).op ≫ i.app (D j ⊓ D l)) _ = _
      rw [i.naturality]; rfl
    have hn3 : i.app (D j ⊓ D l)
        (P.presheaf.map (homOfLE inf_le_right).op (ratioSec (x j₀) (x l) (hx j₀) (hx l))) =
        Y.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (ujl j₀ l) := by
      change (P.presheaf.map (homOfLE inf_le_right).op ≫ i.app (D j ⊓ D l)) _ = _
      rw [i.naturality]; rfl
    have hYmul :
        Y.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (ujl j₀ j) *
          Y.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (ujl j l) =
        Y.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (ujl j₀ l) := by
      have hraw := congrArg (i.app (D j ⊓ D l)) hDmul
      rw [map_mul, hn1, hn2, hn3] at hraw
      exact hraw
    have hg := congrArg (Y.germToFunctionField (U j ⊓ U l)) hYmul
    rw [map_mul,
      Y.presheaf.germ_res_apply (homOfLE inf_le_left) (genericPoint Y) _ (ujl j₀ j),
      Y.presheaf.germ_res_apply (homOfLE inf_le_right) (genericPoint Y) _ (ujl j l),
      Y.presheaf.germ_res_apply (homOfLE inf_le_right) (genericPoint Y) _ (ujl j₀ l)] at hg
    exact hg
  obtain ⟨ψT, hψT_one⟩ := glue_frobenius_pushforward_hom hY U hU_cov T gen c ujl
    hgen_overlap j₀ hmul_germ (hujl_self j₀) Λ₁ hΛ₁_mul D₀ hΛ₁_1 hopen_mem
  -- Identify `T ≅ (A.zpow c).obj`
  have hcovM : ⨆ v : Fin (n + 1) → K,
      Proj.basicOpen 𝒜 (SymmetricAlgebra.ι K (Fin (n + 1) → K) v) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K (Fin (n + 1) → K) id (by simp)
  have hT_iso : Nonempty (T ≅ (A.zpow (c : ℤ)).obj) := by
    let Oc : InvertibleSheaf P := ⟨Proj.twistingSheaf 𝒜 (c : ℤ), inferInstance⟩
    have hOc : LineBundleClass.mk Oc =
        (LineBundleClass.mk (symTwistingOne K (Fin (n + 1) → K))) ^ (c : ℤ) :=
      Proj.lineBundleClass_twistingSheaf_eq_zpow
        (SymmetricAlgebra.ι K (Fin (n + 1) → K))
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin (n + 1) → K))
        hcovM (c : ℤ)
    have hcl : LineBundleClass.mk ((InvertibleSheaf.pullback i).obj Oc) =
        LineBundleClass.mk (A.zpow (c : ℤ)) := by
      rw [InvertibleSheaf.mk_zpow, hA, ← LineBundleClass.pullback_mk, hOc,
        ← LineBundleClass.pullbackHom_apply, map_zpow, LineBundleClass.pullbackHom_apply]
    exact LineBundleClass.mk_eq_mk_iff.mp hcl
  obtain ⟨eT⟩ := hT_iso
  let ψ : (Scheme.Modules.pushforward F).obj (𝟙_ Y.Modules) ⟶ (A.zpow (c : ℤ)).obj := ψT ≫ eT.hom
  refine ⟨b₀, ψ, ?_⟩
  -- Show `D₀` annihilates `Γ(cokernel ψ, U j₀)`, hence `genericPoint Y ∉ (cokernel ψ).support`
  have _ : ((Scheme.Modules.pushforward F).obj (𝟙_ Y.Modules)).IsCoherent :=
    Scheme.Modules.instIsCoherentPushforwardObjOfIsFinite F (𝟙_ Y.Modules)
  have _ : (A.zpow (c : ℤ)).obj.IsCoherent := by
    have _ : (A.zpow (c : ℤ)).obj.IsFinitePresentation := isFinitePresentation_invertibleObj _
    infer_instance
  have _ : (cokernel ψ).IsCoherent := Scheme.Modules.instIsCoherentCokernel ψ
  let π := cokernel.π ψ
  -- Every section of `T` over `U j₀` is a `Γ(Y, U j₀)`-multiple of `gen j₀`
  have hgen_span (t : Γ(T, U j₀)) : ∃ r : Γ(Y, U j₀), r • gen j₀ = t :=
    pullback_chartGenerator_span i (x j₀) (hx j₀) c (hD_aff j₀) (hU_aff j₀) t
  have hD₀_ann : D₀ ∈ Module.annihilator Γ(Y, U j₀) Γ(cokernel ψ, U j₀) := by
    refine Module.mem_annihilator.mpr fun z ↦ ?_
    obtain ⟨w, rfl⟩ :=
      Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen π (U j₀) (hU_aff j₀) z
    obtain ⟨r, hr⟩ := hgen_span (eT.inv.app (U j₀) w)
    have hw : w = r • eT.hom.app (U j₀) (gen j₀) := by
      have h1 := congrArg (eT.hom.app (U j₀)) hr.symm
      have h2 : eT.hom.app (U j₀) (eT.inv.app (U j₀) w) = w := by
        have := ConcreteCategory.congr_hom
          (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ (U j₀)) eT.inv_hom_id) w
        rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at this
        exact this
      rw [h2, Scheme.Modules.Hom.app_smul] at h1
      exact h1
    let oneF : Γ((Scheme.Modules.pushforward F).obj (𝟙_ Y.Modules), U j₀) :=
      (1 : Γ(Y, F ⁻¹ᵁ U j₀))
    have hD_gen : D₀ • eT.hom.app (U j₀) (gen j₀) = ψ.app (U j₀) oneF := by
      rw [← Scheme.Modules.Hom.app_smul, ← hψT_one]
      rfl
    have hcomp : π.app (U j₀) (ψ.app (U j₀) (r • oneF)) = 0 := by
      have h0 := ConcreteCategory.congr_hom
        (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ (U j₀)) (cokernel.condition ψ))
        (r • oneF)
      change (π.app (U j₀)) (ψ.app (U j₀) (r • oneF)) = 0
      rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app] at h0
      exact h0
    calc D₀ • π.app (U j₀) w
        = π.app (U j₀) (D₀ • (r • eT.hom.app (U j₀) (gen j₀))) := by
          rw [hw, ← Scheme.Modules.Hom.app_smul]
      _ = π.app (U j₀) (r • (D₀ • eT.hom.app (U j₀) (gen j₀))) := by rw [smul_comm]
      _ = π.app (U j₀) (r • ψ.app (U j₀) oneF) := by rw [hD_gen]
      _ = π.app (U j₀) (ψ.app (U j₀) (r • oneF)) := by rw [← Scheme.Modules.Hom.app_smul]
      _ = 0 := hcomp
  refine lt_of_le_of_ne le_top fun htop ↦ ?_
  have hgen_mem : genericPoint Y ∈ ((cokernel ψ).annihilator
      (coherent_finiteSections (cokernel ψ))).support := by
    rw [htop]; trivial
  have hzl := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U j₀, hU_aff j₀⟩) hj₀_mem).mp
    hgen_mem
  rw [Scheme.Modules.annihilator_ideal] at hzl
  have hnot_zl : genericPoint Y ∈ Y.basicOpen D₀ := by
    rw [Scheme.mem_basicOpen Y D₀ (genericPoint Y) hj₀_mem, isUnit_iff_ne_zero]
    exact fun h0 ↦ hD₀_ne (Y.germToFunctionField_injective (U j₀) (h0.trans (map_zero _).symm))
  exact (Scheme.mem_zeroLocus_iff _ _ _).mp hzl D₀ hD₀_ann hnot_zl

/-- **Fujita's Vanishing Theorem in prime characteristic `p > 0`**: over any field `k` of prime
characteristic `p`, for a proper `k`-scheme `X`, an ample invertible sheaf `A`, and a coherent
`𝒪_X`-module `M`, there exists `m₀ : ℤ` such that `H^q(X, (M ⊗ A^{⊗ m}) ⊗ G) = 0` for every
`m ≥ m₀`, every globally generated invertible sheaf `G`, and every `q > 0`. -/
theorem fujita_vanishing_globallyGenerated_of_charP {k : Type u} [Field k]
    {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (A : InvertibleSheaf X) (hA : A.IsAmple)
    (M : X.Modules) [M.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((M ⊗ (A.zpow m).obj) ⊗ G.obj) q) := by
  -- Step 1: pass to a very ample power `A^{⊗ r}`
  obtain ⟨r, hr, hvr⟩ := hA.exists_forall_ge_npow_isVeryAmple k
  have hVA : (A.npow r).IsVeryAmple k := hvr r le_rfl
  refine fujita_vanishing_of_npow A M hr fun j ↦ ?_
  have _ : (A.zpow (j.1 : ℤ)).obj.IsFinitePresentation :=
    isFinitePresentation_invertibleObj (A.zpow (j.1 : ℤ))
  have _ : (M ⊗ (A.zpow (j.1 : ℤ)).obj).IsCoherent :=
    Scheme.Modules.isCoherent_tensorObj_of_left M (A.zpow (j.1 : ℤ)).obj
  -- Step 2: base change to `K := AlgebraicClosure k`
  let K := AlgebraicClosure k
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  refine fujita_vanishing_of_fieldExtension (k := k) (K := K) (A.npow r)
    (M ⊗ (A.zpow (j.1 : ℤ)).obj) ?_
  dsimp only
  let XK := Limits.pullback (X ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  let _ : XK.Over (Spec (.of K)) := ⟨Limits.pullback.snd _ _⟩
  let g : XK ⟶ X := Limits.pullback.fst _ _
  have _ : IsProper (XK ↘ Spec (.of K)) :=
    show IsProper (Limits.pullback.snd _ _) from inferInstance
  have _ : IsLocallyNoetherian XK := by
    have _ : IsLocallyNoetherian (Spec (.of K)) := isLocallyNoetherian_Spec.mpr inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian (XK ↘ Spec (.of K))
  have _ : CompactSpace XK := QuasiCompact.compactSpace_of_compactSpace (XK ↘ Spec (.of K))
  have _ : ((Scheme.Modules.pullback g).obj (M ⊗ (A.zpow (j.1 : ℤ)).obj)).IsCoherent :=
    Scheme.Modules.instIsCoherentPullbackObj g _
  have hVAK : ((InvertibleSheaf.pullback g).obj (A.npow r)).IsVeryAmple K :=
    hVA.baseChange K
  obtain ⟨n, iX, _, _, ⟨eIsoX⟩⟩ :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion (R := K)).mp hVAK
  let b := Pi.basisFun K (Fin (n + 1))
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)
  let eProj := projSymmetricAlgebraIsoProjectiveSpace b
  -- Step 3: Noetherian devissage to integral closed subschemes `jY : Y ↪ XK`
  refine fujita_vanishing_of_integral_step (K := K) XK
    ((InvertibleSheaf.pullback g).obj (A.npow r))
    (fun Y _ _ jY _ _ hC_ih N _ ↦ ?_) _
  let AY := (InvertibleSheaf.pullback jY).obj ((InvertibleSheaf.pullback g).obj (A.npow r))
  let iY : Y ⟶ Proj 𝒜 := jY ≫ iX ≫ eProj.inv
  have _ : IsClosedImmersion iY := inferInstance
  have _ : iY.IsOver (Spec (.of K)) := inferInstance
  have hAY_cl : LineBundleClass.mk AY =
      LineBundleClass.pullback iY (LineBundleClass.mk (symTwistingOne K (Fin (n + 1) → K))) := by
    have he : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj (A.npow r)) =
        LineBundleClass.pullback iX (LineBundleClass.mk (projectiveSpaceTwistingOne K n)) := by
      rw [LineBundleClass.mk_eq_mk_iff.mpr ⟨eIsoX⟩, ← LineBundleClass.pullback_mk]
    dsimp only [AY, iY, eProj]
    rw [← LineBundleClass.pullback_mk, he, projectiveSpaceTwistingOne_def,
      ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
      Category.assoc]
  have hY : (p : Γ(Y, ⊤)) = 0 := by
    have hK0 : (p : Γ(Spec (.of K), ⊤)) = 0 := by
      rw [← map_natCast (Scheme.ΓSpecIso (.of K)).inv.hom p, CharP.cast_eq_zero K p, map_zero]
    have := congrArg (Y ↘ Spec (.of K)).appTop hK0
    simpa using this
  let F := Y.frobenius p hY
  have _ : LocallyOfFiniteType (Y ↘ Spec (.of K)) := by
    have : Y ↘ Spec (.of K) = jY ≫ (XK ↘ Spec (.of K)) :=
      (inferInstance : jY.IsOver (Spec (.of K))).1.symm
    rw [this]; infer_instance
  have _ : IsLocallyNoetherian Y := by
    have _ : IsLocallyNoetherian (Spec (.of K)) := isLocallyNoetherian_Spec.mpr inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  have _ : IsProper (Y ↘ Spec (.of K)) := by
    have : Y ↘ Spec (.of K) = jY ≫ (XK ↘ Spec (.of K)) :=
      (inferInstance : jY.IsOver (Spec (.of K))).1.symm
    rw [this]; infer_instance
  have _ : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of K))
  have _ : IsFinite F := Scheme.isFinite_frobenius (Y ↘ Spec (.of K)) hY
  have hAY_amp : AY.IsAmple := by
    have hVA_Y : AY.IsVeryAmple K :=
      (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion (R := K)).mpr
        ⟨n, jY ≫ iX, inferInstance, inferInstance,
          LineBundleClass.mk_eq_mk_iff.mp <| by
            rw [hAY_cl, projectiveSpaceTwistingOne_def, ← LineBundleClass.pullback_mk,
              ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
            dsimp only [iY, eProj]
            rw [Category.assoc]⟩
    exact hVA_Y.isAmple
  -- Obtain `ψ : F_* 𝒪_Y ⟶ AY^{⊗ (p - 1) b₀}` with `cokernel ψ` of proper support
  obtain ⟨b₀, ψ, hC_lt⟩ := exists_frobenius_hom_twisting_with_proper_cokernel iY hY AY hAY_cl
  let c : ℕ := (p - 1) * b₀
  have _ : ((Scheme.Modules.pushforward F).obj (𝟙_ Y.Modules)).IsCoherent :=
    Scheme.Modules.instIsCoherentPushforwardObjOfIsFinite F (𝟙_ Y.Modules)
  have _ : (AY.zpow (c : ℤ)).obj.IsCoherent := by
    have _ : (AY.zpow (c : ℤ)).obj.IsFinitePresentation := isFinitePresentation_invertibleObj _
    infer_instance
  let C := cokernel ψ
  have _ : C.IsCoherent := Scheme.Modules.instIsCoherentCokernel ψ
  let I := kernel (cokernel.π ψ)
  have _ : I.IsCoherent := Scheme.Modules.instIsCoherentKernel (cokernel.π ψ)
  let S₁ : ShortComplex Y.Modules :=
    ShortComplex.mk (kernel.ι (cokernel.π ψ)) (cokernel.π ψ) (kernel.condition (cokernel.π ψ))
  have hS₁ : S₁.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S₁ (kernelIsKernel _))
      inferInstance inferInstance
  let fψ : (Scheme.Modules.pushforward F).obj (𝟙_ Y.Modules) ⟶ I :=
    kernel.lift (cokernel.π ψ) ψ (cokernel.condition ψ)
  have hfψ_epi : Epi fψ := inferInstanceAs (Epi (Abelian.factorThruImage ψ))
  let Kψ := kernel fψ
  have _ : Kψ.IsCoherent := Scheme.Modules.instIsCoherentKernel fψ
  let S₂ : ShortComplex Y.Modules := ShortComplex.mk (kernel.ι fψ) fψ (kernel.condition fψ)
  have hS₂ : S₂.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S₂ (kernelIsKernel fψ))
      inferInstance hfψ_epi
  -- Helper: cohomology pushforward along finite (hence affine) Frobenius `F`
  have hF_cohom (L : Y.Modules) [L.IsQuasicoherent] (q : ℕ) :
      Subsingleton (Cohomology ((Scheme.Modules.pushforward F).obj L) q) ↔
      Subsingleton (Cohomology L q) := by
    have _ : IsSeparated (terminal.from Y) := by
      rw [← terminal.comp_from (Y ↘ Spec (.of K))]; infer_instance
    let UY : ULift.{u} (Fin (n + 1)) → Y.Opens := fun l ↦
      iY ⁻¹ᵁ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι K (Fin (n + 1) → K) (b l.down))
    have hUY_aff (l : ULift.{u} (Fin (n + 1))) : IsAffineOpen (UY l) :=
      (Proj.isAffineOpen_basicOpen 𝒜 _
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin (n + 1) → K) (b l.down))
        one_pos).preimage iY
    have hUY_cov : ⨆ l : ULift.{u} (Fin (n + 1)), UY l = ⊤ := by
      rw [iSup_ulift]
      exact iY.iSup_preimage_eq_top
        (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K (Fin (n + 1) → K) b b.span_eq)
    exact (F.cohomologyPushforwardIsoOfIsAffineHom
      UY hUY_aff hUY_cov L q).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr
  -- Step 4: Descending induction on `q` from `n + 1` down to `1`
  have hdeg : ∀ (d q : ℕ), 0 < q → n + 1 ≤ q + d →
      ∀ (Q : Y.Modules) [Q.IsCoherent],
        ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf Y), G.IsGloballyGenerated →
          Subsingleton (Cohomology ((Q ⊗ (AY.zpow m).obj) ⊗ G.obj) q) := by
    intro d
    induction d with
    | zero =>
      intro q _ hq Q _
      refine ⟨0, fun m _ G _ ↦ ?_⟩
      have _ : (AY.zpow m).obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV (AY.zpow m)
      have _ : G.obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV G
      have hpush : Subsingleton (Cohomology
          ((Scheme.Modules.pushforward iY).obj ((Q ⊗ (AY.zpow m).obj) ⊗ G.obj)) q) :=
        b.subsingleton_cohomology_proj_of_card_le _ q (by simpa using hq)
      exact ((cohomologyPushforwardIso iY _ q).addCommGroupIsoToAddEquiv.toEquiv
        |>.subsingleton_congr).mp hpush
    | succ d ih =>
      intro q hq hqd Q _
      refine fujita_vanishing_at_deg_of_structureSheaf iY AY hAY_cl q
        (fun N' _ ↦ ih (q + 1) (Nat.succ_pos q) (by omega) N') ?_ Q
      -- Prove uniform vanishing at degree `q` for `𝒪_Y = 𝟙_ Y.Modules` via Frobenius iteration!
      obtain ⟨mC, hmC⟩ := hC_ih C hC_lt
      obtain ⟨mK, hmK⟩ := ih (q + 1) (Nat.succ_pos q) (by omega) Kψ
      let k₀ : ℕ := (max 1 (max (mC - (b₀ : ℤ)) (mK - (b₀ : ℤ)))).toNat
      have hk₀_pos : 1 ≤ k₀ := by omega
      have hk₀_C : mC ≤ (b₀ : ℤ) + (k₀ : ℤ) := by omega
      have hk₀_K : mK ≤ (b₀ : ℤ) + (k₀ : ℤ) := by omega
      -- Single Frobenius step: for any `k ≥ k₀` and globally generated `G`,
      -- `H^q(AY^{p b₀ + p k} ⊗ G^{⊗ p}) = 0 → H^q(AY^{p b₀ + k} ⊗ G) = 0`.
      have hstepF : ∀ (k : ℤ), (k₀ : ℤ) ≤ k →
          ∀ (G : InvertibleSheaf Y), G.IsGloballyGenerated →
            Subsingleton (Cohomology
              ((𝟙_ Y.Modules ⊗ (AY.zpow ((p : ℤ) * (b₀ : ℤ) + (p : ℤ) * k)).obj) ⊗
                (G.npow p).obj) q) →
            Subsingleton (Cohomology
              ((𝟙_ Y.Modules ⊗ (AY.zpow ((p : ℤ) * (b₀ : ℤ) + k)).obj) ⊗ G.obj) q) := by
        intro k hk G hG hFp
        let s : ℤ := (b₀ : ℤ) + k
        have hs_C : mC ≤ s := by dsimp [s]; omega
        have hs_K : mK ≤ s := by dsimp [s]; omega
        have _ : (AY.zpow s).obj.IsLocallyFree := isLocallyFree_invertibleObjFV (AY.zpow s)
        have _ : (AY.zpow s).obj.IsFiniteType := isFiniteType_invertibleObjFV (AY.zpow s)
        have _ : G.obj.IsLocallyFree := isLocallyFree_invertibleObjFV G
        have _ : G.obj.IsFiniteType := isFiniteType_invertibleObjFV G
        have hS₁' : ((S₁.map (tensorRight (AY.zpow s).obj)).map (tensorRight G.obj)).ShortExact :=
          Scheme.Modules.shortExact_map_tensorRight G.obj
            (Scheme.Modules.shortExact_map_tensorRight (AY.zpow s).obj hS₁)
        have hS₂' : ((S₂.map (tensorRight (AY.zpow s).obj)).map (tensorRight G.obj)).ShortExact :=
          Scheme.Modules.shortExact_map_tensorRight G.obj
            (Scheme.Modules.shortExact_map_tensorRight (AY.zpow s).obj hS₂)
        -- Identify `(F_* 𝒪_Y ⊗ AY^s) ⊗ G ≅ F_* (𝒪_Y ⊗ AY^{ps} ⊗ G^{⊗ p})`
        let AsFLF : FiniteLocallyFreeSheaf Y :=
          (InvertibleSheaf.toFiniteLocallyFree Y).obj (AY.zpow s)
        let GFLF : FiniteLocallyFreeSheaf Y := (InvertibleSheaf.toFiniteLocallyFree Y).obj G
        have hF_As : LineBundleClass.mk ((InvertibleSheaf.pullback F).obj (AY.zpow s)) =
            LineBundleClass.mk (AY.zpow ((p : ℤ) * s)) := by
          rw [← LineBundleClass.pullback_mk,
            PaperLib.AlgebraicGeometry.LineBundleClass.pullback_frobenius,
            InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow, ← zpow_natCast, ← zpow_mul, mul_comm]
        obtain ⟨eF_As⟩ := LineBundleClass.mk_eq_mk_iff.mp hF_As
        have hF_G : LineBundleClass.mk ((InvertibleSheaf.pullback F).obj G) =
            LineBundleClass.mk (G.npow p) := by
          rw [← LineBundleClass.pullback_mk,
            PaperLib.AlgebraicGeometry.LineBundleClass.pullback_frobenius,
            InvertibleSheaf.mk_npow]
        obtain ⟨eF_G⟩ := LineBundleClass.mk_eq_mk_iff.mp hF_G
        have hps_eq : (p : ℤ) * s = (p : ℤ) * (b₀ : ℤ) + (p : ℤ) * k := by dsimp [s]; ring
        let eAsObj : ((FiniteLocallyFreeSheaf.pullback F).obj AsFLF).obj ≅
            (AY.zpow ((p : ℤ) * (b₀ : ℤ) + (p : ℤ) * k)).obj :=
          eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj F AsFLF) ≪≫ eF_As ≪≫
            eqToIso (by rw [hps_eq])
        let eGObj : ((FiniteLocallyFreeSheaf.pullback F).obj GFLF).obj ≅ (G.npow p).obj :=
          eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj F GFLF) ≪≫ eF_G
        let e1 : (Scheme.Modules.pushforward F).obj (𝟙_ Y.Modules) ⊗ (AY.zpow s).obj ≅
            (Scheme.Modules.pushforward F).obj
              (𝟙_ Y.Modules ⊗ (AY.zpow ((p : ℤ) * (b₀ : ℤ) + (p : ℤ) * k)).obj) :=
          β_ _ _ ≪≫ (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso F AsFLF).app (𝟙_ Y.Modules) ≪≫
            (Scheme.Modules.pushforward F).mapIso (β_ _ (𝟙_ Y.Modules) ≪≫ whiskerLeftIso _ eAsObj)
        let M1 : Y.Modules := 𝟙_ Y.Modules ⊗ (AY.zpow ((p : ℤ) * (b₀ : ℤ) + (p : ℤ) * k)).obj
        let e2 : ((Scheme.Modules.pushforward F).obj (𝟙_ Y.Modules) ⊗ (AY.zpow s).obj) ⊗ G.obj ≅
            (Scheme.Modules.pushforward F).obj (M1 ⊗ (G.npow p).obj) :=
          whiskerRightIso e1 G.obj ≪≫ β_ _ _ ≪≫
            (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso F GFLF).app M1 ≪≫
            (Scheme.Modules.pushforward F).mapIso (β_ _ M1 ≪≫ whiskerLeftIso M1 eGObj)
        have hF_van : Subsingleton (Cohomology
            (((Scheme.Modules.pushforward F).obj (𝟙_ Y.Modules) ⊗
              (AY.zpow s).obj) ⊗ G.obj) q) := by
          rw [fujita_subsingleton_cohomology_congr e2 q]
          have _ : (AY.zpow ((p : ℤ) * (b₀ : ℤ) + (p : ℤ) * k)).obj.IsQuasicoherent :=
            isQuasicoherent_invertibleObjFV _
          have _ : (G.npow p).obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV _
          exact (hF_cohom (M1 ⊗ (G.npow p).obj) q).mpr hFp
        have hI_van : Subsingleton (Cohomology ((I ⊗ (AY.zpow s).obj) ⊗ G.obj) q) :=
          Scheme.Modules.subsingleton_cohomology_X₃ hS₂' q (q + 1) rfl hF_van (hmK s hs_K G hG)
        have hAc_van : Subsingleton (Cohomology
            (((AY.zpow (c : ℤ)).obj ⊗ (AY.zpow s).obj) ⊗ G.obj) q) :=
          Scheme.Modules.subsingleton_cohomology_X₂ hS₁' q hI_van (hmC s hs_C G hG q hq)
        -- Identify `(AY^c ⊗ AY^s) ⊗ G ≅ (𝒪_Y ⊗ AY^{p b₀ + k}) ⊗ G`
        have hcs : (c : ℤ) + s = (p : ℤ) * (b₀ : ℤ) + k := by
          have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Int.ofNat_sub hp.out.one_le
          dsimp [c, s]
          rw [hp1]; ring
        obtain ⟨ecs⟩ := InvertibleSheaf.nonempty_tensor_zpow_iso AY (c : ℤ) s
        let eEnd : ((AY.zpow (c : ℤ)).obj ⊗ (AY.zpow s).obj) ⊗ G.obj ≅
            (𝟙_ Y.Modules ⊗ (AY.zpow ((p : ℤ) * (b₀ : ℤ) + k)).obj) ⊗ G.obj :=
          whiskerRightIso (ecs ≪≫ eqToIso (by rw [hcs]) ≪≫ (λ_ _).symm) G.obj
        exact (fujita_subsingleton_cohomology_congr eEnd q).mp hAc_van
      -- Iterate `hstepF` `e` times
      have hiter : ∀ (e : ℕ) (k : ℤ), (k₀ : ℤ) ≤ k →
          ∀ (G : InvertibleSheaf Y), G.IsGloballyGenerated →
            Subsingleton (Cohomology
              ((𝟙_ Y.Modules ⊗ (AY.zpow ((p : ℤ) * (b₀ : ℤ) + (p : ℤ) ^ e * k)).obj) ⊗
                (G.npow (p ^ e)).obj) q) →
            Subsingleton (Cohomology
              ((𝟙_ Y.Modules ⊗ (AY.zpow ((p : ℤ) * (b₀ : ℤ) + k)).obj) ⊗ G.obj) q) := by
        intro e
        induction e with
        | zero =>
          intro k _ G _ h0
          have hcl1 : LineBundleClass.mk (G.npow (p ^ 0)) = LineBundleClass.mk G := by
            rw [pow_zero, InvertibleSheaf.mk_npow, pow_one]
          obtain ⟨e1⟩ := LineBundleClass.mk_eq_mk_iff.mp hcl1
          have he0 : (𝟙_ Y.Modules ⊗ (AY.zpow ((p : ℤ) * (b₀ : ℤ) + (p : ℤ) ^ 0 * k)).obj) ⊗
              (G.npow (p ^ 0)).obj ≅
              (𝟙_ Y.Modules ⊗ (AY.zpow ((p : ℤ) * (b₀ : ℤ) + k)).obj) ⊗ G.obj :=
            whiskerLeftIso _ e1 ≪≫ eqToIso (by simp)
          exact (fujita_subsingleton_cohomology_congr he0 q).mp h0
        | succ e ihe =>
          intro k hk G hG hsucc
          refine hstepF k hk G hG ?_
          have hpk_ge : (k₀ : ℤ) ≤ (p : ℤ) * k := by
            have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.out.one_le
            nlinarith
          have hG_p : (G.npow p).IsGloballyGenerated := by
            rw [← LineBundleClass.isGloballyGenerated_mk_iff, InvertibleSheaf.mk_npow]
            exact (LineBundleClass.isGloballyGenerated_mk_iff.mpr hG).pow p
          refine ihe ((p : ℤ) * k) hpk_ge (G.npow p) hG_p ?_
          have hclG : LineBundleClass.mk ((G.npow p).npow (p ^ e)) =
              LineBundleClass.mk (G.npow (p ^ (e + 1))) := by
            rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
              ← pow_mul, ← pow_succ']
          obtain ⟨eGp⟩ := LineBundleClass.mk_eq_mk_iff.mp hclG
          have hexp : (p : ℤ) * (b₀ : ℤ) + (p : ℤ) ^ e * ((p : ℤ) * k) =
              (p : ℤ) * (b₀ : ℤ) + (p : ℤ) ^ (e + 1) * k := by
            rw [pow_succ']; ring
          let eStep : (𝟙_ Y.Modules ⊗ (AY.zpow ((p : ℤ) * (b₀ : ℤ) + (p : ℤ) ^ (e + 1) * k)).obj) ⊗
              (G.npow (p ^ (e + 1))).obj ≅
              (𝟙_ Y.Modules ⊗ (AY.zpow ((p : ℤ) * (b₀ : ℤ) + (p : ℤ) ^ e * ((p : ℤ) * k))).obj) ⊗
              ((G.npow p).npow (p ^ e)).obj :=
            whiskerRightIso (eqToIso (by rw [hexp])) _ ≪≫ whiskerLeftIso _ eGp.symm
          exact (fujita_subsingleton_cohomology_congr eStep q).mp hsucc
      -- Close with (under standard Lean axioms) Serre vanishing for the ample bundle `B := AY^k ⊗
      -- G`!
      refine ⟨(p : ℤ) * (b₀ : ℤ) + (k₀ : ℤ), fun m hm G hG ↦ ?_⟩
      let k : ℤ := m - (p : ℤ) * (b₀ : ℤ)
      have hk_ge : (k₀ : ℤ) ≤ k := by dsimp [k]; omega
      have hk_pos : 0 < k := by omega
      let knat : ℕ := k.toNat
      have hknat : (knat : ℤ) = k := Int.toNat_of_nonneg (by omega)
      have hknat_pos : 0 < knat := by omega
      let B : InvertibleSheaf Y := InvertibleSheaf.tensorProduct (AY.npow knat) G
      have hB_amp : B.IsAmple := by
        rw [InvertibleSheaf.isAmple_iff, LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow]
        exact ((InvertibleSheaf.isAmple_iff.mp hAY_amp).pow hknat_pos).mul_of_isGloballyGenerated hG
      have _ : (AY.zpow ((p : ℤ) * (b₀ : ℤ))).obj.IsCoherent := by
        have _ : (AY.zpow ((p : ℤ) * (b₀ : ℤ))).obj.IsFinitePresentation :=
          isFinitePresentation_invertibleObj _
        infer_instance
      obtain ⟨mB, hmB⟩ := serre_vanishing_of_isProper_isAmple (R := K) B hB_amp
        (AY.zpow ((p : ℤ) * (b₀ : ℤ))).obj
      -- Choose `e : ℕ` so `mB ≤ p^e`
      let e : ℕ := max 0 mB.toNat
      have he_ge : mB ≤ ((p ^ e : ℕ) : ℤ) := by
        have hpe : e < p ^ e := Nat.lt_pow_self hp.out.one_lt
        omega
      have hSerre := hmB ((p ^ e : ℕ) : ℤ) he_ge q hq
      have hcl_final : LineBundleClass.mk
          (InvertibleSheaf.tensorProduct (AY.zpow ((p : ℤ) * (b₀ : ℤ) + (p : ℤ) ^ e * k))
            (G.npow (p ^ e))) =
          LineBundleClass.mk
          (InvertibleSheaf.tensorProduct (AY.zpow ((p : ℤ) * (b₀ : ℤ)))
            (B.zpow ((p ^ e : ℕ) : ℤ))) := by
        rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
          InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow,
          InvertibleSheaf.mk_npow, LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow,
          zpow_add, mul_zpow, ← zpow_natCast (LineBundleClass.mk AY) knat, ← zpow_mul,
          ← zpow_natCast (LineBundleClass.mk G), hknat, mul_assoc]
        congr 2
        · rw [mul_comm ((p : ℤ) ^ e) k, Nat.cast_pow]
      obtain ⟨eFinal⟩ := LineBundleClass.mk_eq_mk_iff.mp hcl_final
      let eIsoFinal :
          (𝟙_ Y.Modules ⊗ (AY.zpow ((p : ℤ) * (b₀ : ℤ) + (p : ℤ) ^ e * k)).obj) ⊗
            (G.npow (p ^ e)).obj ≅
          (AY.zpow ((p : ℤ) * (b₀ : ℤ))).obj ⊗ (B.zpow ((p ^ e : ℕ) : ℤ)).obj :=
        whiskerRightIso (λ_ _) _ ≪≫
          (InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫
          eFinal ≪≫ InvertibleSheaf.tensorProductObjIso _ _
      have hvan_e : Subsingleton (Cohomology
          ((𝟙_ Y.Modules ⊗ (AY.zpow ((p : ℤ) * (b₀ : ℤ) + (p : ℤ) ^ e * k)).obj) ⊗
            (G.npow (p ^ e)).obj) q) :=
        (fujita_subsingleton_cohomology_congr eIsoFinal q).mpr hSerre
      have hm_eq : (p : ℤ) * (b₀ : ℤ) + k = m := by dsimp [k]; omega
      simpa only [hm_eq] using hiter e k hk_ge G hG hvan_e
  -- Combine bounds across `1 ≤ q ≤ n`
  choose mq hmq using fun q : Fin n ↦
    hdeg (n + 1) (q.1 + 1) (Nat.succ_pos q.1) (by omega) N
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨0, fun m _ G _ q hq ↦ ?_⟩
    have _ : (AY.zpow m).obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV (AY.zpow m)
    have _ : G.obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV G
    have hpush : Subsingleton (Cohomology
        ((Scheme.Modules.pushforward iY).obj ((N ⊗ (AY.zpow m).obj) ⊗ G.obj)) q) :=
      b.subsingleton_cohomology_proj_of_card_le _ q (by simp; omega)
    exact ((cohomologyPushforwardIso iY _ q).addCommGroupIsoToAddEquiv.toEquiv
      |>.subsingleton_congr).mp hpush
  · refine ⟨Finset.univ.sup' ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ mq, fun m hm G hG q hq ↦ ?_⟩
    rcases lt_or_ge q (n + 1) with hlt | hge
    · let q' : Fin n := ⟨q - 1, by omega⟩
      have hq' : q'.1 + 1 = q := by dsimp [q']; omega
      have hle : mq q' ≤ m := (Finset.le_sup' mq (Finset.mem_univ q')).trans hm
      simpa only [hq'] using hmq q' m hle G hG
    · have _ : (AY.zpow m).obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV (AY.zpow m)
      have _ : G.obj.IsQuasicoherent := isQuasicoherent_invertibleObjFV G
      have hpush : Subsingleton (Cohomology
          ((Scheme.Modules.pushforward iY).obj ((N ⊗ (AY.zpow m).obj) ⊗ G.obj)) q) :=
        b.subsingleton_cohomology_proj_of_card_le _ q (by simpa using hge)
      exact ((cohomologyPushforwardIso iY _ q).addCommGroupIsoToAddEquiv.toEquiv
        |>.subsingleton_congr).mp hpush

end PositiveChar

end AlgebraicGeometry
