/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Manifold.Algebra.TypeTags
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.MomentMap

import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Orbit Conormal Loci, Moment Zero-Loci, and Contact Annihilators

Let a Lie group `G` with Lie algebra `𝔤 = GroupLieAlgebra IG G` act smoothly on a manifold `M`.
The cotangent-lifted action on `T*M = TauCeti.CotangentBundle I M` has moment map
`⟨μ(x, p), ξ⟩ = p(ξ_M(x))` (`TauCeti.CotangentBundle.momentMap`). The **orbit conormal locus**
`T*_G M` (`PaperLib.Geometry.IndexTheory.orbitConormal`) is its zero level set `μ⁻¹(0) ⊂ T*M`,
the union of the annihilators of the tangent spaces to the `G`-orbits. It is the ambient
transverse-elliptic symbol locus of Atiyah and Berline–Vergne.

Given a smooth one-form `κ` on `M` (`TauCeti.SmoothForm`), pulling the cotangent moment map back
along the section `κ` yields its **infinitesimal moment** `x ↦ (ξ ↦ κ_x(ξ_M(x)))`
(`PaperLib.Geometry.IndexTheory.infinitesimalMoment`) and **moment zero-locus** `C_κ ⊂ M`
(`PaperLib.Geometry.IndexTheory.momentZeroLocus`). For a positive-definite bilinear field `g` on
`TM` and a fixed generator `S ∈ 𝔤`, the one-form `v ↦ g_x(S_M(x), v)` pairs with `S_M` to vanish
precisely on the zero locus `{x | S_M(x) = 0}` of the fundamental vector field.

On a contact manifold `(M, α)` with contact distribution `ξ = ker α`, the **contact annihilator**
`E⁰ = {c α_x | c ∈ ℝ} ⊂ T*M` (`PaperLib.Geometry.IndexTheory.contactAnnihilator`) is the rank-one
subbundle annihilating `ξ`. Every covector splits uniquely into a horizontal part vanishing on the
Reeb vector field `R_α` and a multiple of `α_x`
(`PaperLib.Geometry.IndexTheory.cotangentHorizontal`). Under the parametrization
`(x, t) ↦ (x, t α_x)` (`PaperLib.Geometry.IndexTheory.contactAnnihilatorParam`), the Liouville
one-form pulls back to `t α`
(`PaperLib.Geometry.IndexTheory.mpullback_contactAnnihilatorParam_liouvilleForm_apply`).
Finally, Fitzpatrick's transversal nondegeneracy condition `E⁰ ∩ T*_G M = M × {0}` holds if and
only if at every point `x ∈ M` some fundamental vector field is transverse to `ker α_x`,
equivalently `C_α = ∅`
(`PaperLib.Geometry.IndexTheory.contactAnnihilator_inter_orbitConormal_eq_zeroSection_iff`).

## Main definitions

* `PaperLib.Geometry.IndexTheory.orbitConormal`: the orbit conormal locus `T*_G M = {z | μ(z) = 0}`.
* `PaperLib.Geometry.IndexTheory.orbitConormalFiber`: the conormal subspace of the orbit at `x`.
* `PaperLib.Geometry.IndexTheory.infinitesimalMoment`: the infinitesimal moment of a smooth
  one-form.
* `PaperLib.Geometry.IndexTheory.momentZeroLocus`: the moment zero-locus `C_κ` of a smooth
  one-form.
* `PaperLib.Geometry.IndexTheory.contactAnnihilator`: the contact annihilator `E⁰ ⊂ T*M`.
* `PaperLib.Geometry.IndexTheory.contactAnnihilatorParam`: the smooth parametrization
  `(x, t) ↦ (x, t α_x)` of `E⁰`.
* `PaperLib.Geometry.IndexTheory.cotangentHorizontal`: the canonical Reeb-annihilating horizontal
  cotangent projection.
* `PaperLib.Geometry.IndexTheory.trivialMulAction`,
  `PaperLib.Geometry.IndexTheory.standardReebMulAction`: concrete smooth actions used in positive
  and negative witnesses.

## Main results

* `PaperLib.Geometry.IndexTheory.isClosed_orbitConormal`,
  `PaperLib.Geometry.IndexTheory.smul_mem_orbitConormal_iff`,
  `PaperLib.Geometry.IndexTheory.orbitConormal_mono_hom`,
  `PaperLib.Geometry.IndexTheory.orbitConormal_self_eq_zeroSection`: topological, invariance,
  functoriality, and free-transitive properties of `T*_G M`.
* `PaperLib.Geometry.IndexTheory.isClosed_momentZeroLocus`,
  `PaperLib.Geometry.IndexTheory.pairing_fundamentalVectorField_eq_zero_iff_of_posDef`,
  `PaperLib.Geometry.IndexTheory.momentZeroLocus_eq_zeroLocus_fundamentalVectorField_of_posDef`:
  closedness and positive-definite zero-locus identification for `C_κ`.
* `PaperLib.Geometry.IndexTheory.mpullback_contactAnnihilatorParam_liouvilleForm_apply`,
  `PaperLib.Geometry.IndexTheory.eq_cotangentHorizontal_and_reeb_of_split`,
  `PaperLib.Geometry.IndexTheory.mem_contactAnnihilator_iff_forall_kerDistribution`: Liouville
  pullback, Reeb cotangent splitting uniqueness, and fiber characterization of `E⁰`.
* `PaperLib.Geometry.IndexTheory.contactAnnihilator_inter_orbitConormal_eq_zeroSection_iff`,
  `PaperLib.Geometry.IndexTheory.contactAnnihilator_inter_orbitConormal_iff_momentZeroLocus_empty`:
  Fitzpatrick transversal nondegeneracy equivalences.
* Concrete positive and negative witnesses on `Multiplicative ℝ` and `(ℝ³, dz - x dy)`.

## References

* M. F. Atiyah, *Elliptic Operators and Compact Groups*, Lecture Notes in Mathematics 401,
  Springer, 1974 (`doi:10.1007/bfb0057821`).
* M. F. Atiyah and I. M. Singer, *The Index of Elliptic Operators: I*, Annals of Mathematics
  87 (1968), 484–530 (`doi:10.2307/1970715`).
* N. Berline, E. Getzler, and M. Vergne, *Heat Kernels and Dirac Operators*, Grundlehren der
  mathematischen Wissenschaften 298, Springer, 1992 (`doi:10.1007/978-3-642-58088-8`).
* N. Berline and M. Vergne, *The Chern character of a transversally elliptic symbol and the
  equivariant index*, Inventiones Mathematicae 124 (1996), 11–49 (`doi:10.1007/s002220050045`).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2012 (`doi:10.1007/978-1-4419-9982-5`).
-/

public section

noncomputable section

open Bundle Manifold Set TauCeti
open TauCeti.CotangentBundle
open TauCeti.SmoothForm (degreeOneEquiv degreeOneEquiv_apply_apply_vec mem_kerDistribution)
open scoped ContDiff Manifold

namespace PaperLib.Geometry.IndexTheory

/-! ## Orbit conormal locus -/

section Basic

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]

variable (IG G) in
/-- The **orbit conormal locus** `T*_G M ⊂ T*M` of a `G`-action on `M`: the zero level set of the
cotangent moment map, consisting of covectors that annihilate every fundamental vector field at
their base point. -/
def orbitConormal : Set (CotangentBundle I M) :=
  {z | momentMap IG G z = 0}

theorem orbitConormal_def :
    orbitConormal IG G = {z : CotangentBundle I M | momentMap IG G z = 0} :=
  (rfl)

theorem mem_orbitConormal_iff {z : CotangentBundle I M} :
    z ∈ orbitConormal IG G ↔ momentMap IG G z = 0 :=
  Iff.rfl

@[grind =]
theorem mem_orbitConormal_iff_forall {z : CotangentBundle I M} :
    z ∈ orbitConormal IG G ↔
      ∀ ξ : GroupLieAlgebra IG G, z.2 (fundamentalVectorField I ξ z.proj) = 0 := by
  rw [mem_orbitConormal_iff, LinearMap.ext_iff]
  simp only [momentMap_apply, LinearMap.zero_apply]

theorem mem_orbitConormal_of_snd_eq_zero {z : CotangentBundle I M} (hz : z.2 = 0) :
    z ∈ orbitConormal IG G :=
  mem_orbitConormal_iff_forall.2 fun _ ↦ by simp [hz]

theorem zeroSection_mem_orbitConormal (x : M) :
    zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x ∈ orbitConormal IG G :=
  mem_orbitConormal_of_snd_eq_zero rfl

variable (IG G) in
/-- The **orbit conormal fiber** `(T*_G M)_x ⊂ T*_x M` over `x ∈ M`: the linear subspace of
covectors at `x` annihilating all fundamental vector fields at `x`. -/
def orbitConormalFiber (x : M) : Submodule ℝ (TangentSpace I x →L[ℝ] ℝ) where
  carrier := {p | (TotalSpace.mk' (E →L[ℝ] ℝ) x p : CotangentBundle I M) ∈ orbitConormal IG G}
  zero_mem' := zeroSection_mem_orbitConormal x
  add_mem' {p q} hp hq := mem_orbitConormal_iff_forall.2 fun ξ ↦ by
    change (p + q) (fundamentalVectorField I ξ x) = 0
    rw [add_apply, mem_orbitConormal_iff_forall.1 hp ξ,
      mem_orbitConormal_iff_forall.1 hq ξ, add_zero]
  smul_mem' c p hp := mem_orbitConormal_iff_forall.2 fun ξ ↦ by
    change (c • p) (fundamentalVectorField I ξ x) = 0
    rw [smul_apply, mem_orbitConormal_iff_forall.1 hp ξ, smul_zero]

theorem orbitConormalFiber_def (x : M) :
    (orbitConormalFiber IG G (I := I) x : Set (TangentSpace I x →L[ℝ] ℝ)) =
      {p | (TotalSpace.mk' (E →L[ℝ] ℝ) x p : CotangentBundle I M) ∈ orbitConormal IG G} :=
  (rfl)

@[grind =]
theorem mem_orbitConormalFiber_iff {x : M} {p : TangentSpace I x →L[ℝ] ℝ} :
    p ∈ orbitConormalFiber IG G x ↔
      ∀ ξ : GroupLieAlgebra IG G, p (fundamentalVectorField I ξ x) = 0 :=
  mem_orbitConormal_iff_forall

theorem mem_orbitConormal_iff_mem_orbitConormalFiber {z : CotangentBundle I M} :
    z ∈ orbitConormal IG G ↔ z.2 ∈ orbitConormalFiber IG G z.proj :=
  mem_orbitConormal_iff_forall.trans mem_orbitConormalFiber_iff.symm

theorem add_mem_orbitConormal {x : M} {p q : TangentSpace I x →L[ℝ] ℝ}
    (hp : (TotalSpace.mk' (E →L[ℝ] ℝ) x p : CotangentBundle I M) ∈ orbitConormal IG G)
    (hq : (TotalSpace.mk' (E →L[ℝ] ℝ) x q : CotangentBundle I M) ∈ orbitConormal IG G) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x (p + q) : CotangentBundle I M) ∈ orbitConormal IG G :=
  (orbitConormalFiber IG G x).add_mem hp hq

theorem neg_mem_orbitConormal {x : M} {p : TangentSpace I x →L[ℝ] ℝ}
    (hp : (TotalSpace.mk' (E →L[ℝ] ℝ) x p : CotangentBundle I M) ∈ orbitConormal IG G) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x (-p) : CotangentBundle I M) ∈ orbitConormal IG G :=
  (orbitConormalFiber IG G x).neg_mem hp

theorem smul_mem_orbitConormal (c : ℝ) {x : M} {p : TangentSpace I x →L[ℝ] ℝ}
    (hp : (TotalSpace.mk' (E →L[ℝ] ℝ) x p : CotangentBundle I M) ∈ orbitConormal IG G) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x (c • p) : CotangentBundle I M) ∈ orbitConormal IG G :=
  (orbitConormalFiber IG G x).smul_mem c hp

/-- If every fundamental vector field vanishes identically, the orbit conormal locus is the entire
cotangent bundle. -/
theorem orbitConormal_eq_univ_of_fundamentalVectorField_eq_zero
    (h : ∀ (ξ : GroupLieAlgebra IG G) (x : M), fundamentalVectorField I ξ x = 0) :
    (orbitConormal IG G : Set (CotangentBundle I M)) = univ :=
  eq_univ_iff_forall.2 fun z ↦ mem_orbitConormal_iff_forall.2 fun ξ ↦ by
    rw [h ξ z.proj, map_zero]

/-- For a trivial group action, the orbit conormal locus is the entire cotangent bundle. -/
theorem orbitConormal_eq_univ_of_forall_smul_eq (h : ∀ (g : G) (x : M), g • x = x) :
    (orbitConormal IG G : Set (CotangentBundle I M)) = univ :=
  orbitConormal_eq_univ_of_fundamentalVectorField_eq_zero fun ξ x ↦
    fundamentalVectorField_eq_zero_of_forall_smul_eq (fun g ↦ h g x) ξ

/-- **Functoriality along a homomorphism.** If a group `K` acts on `M` through a homomorphism
`φ : K →* G` differentiable at `1`, then the orbit conormal locus of `G` is contained in that of
`K`. -/
theorem orbitConormal_mono_hom {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} {K : Type*} [TopologicalSpace K]
    [ChartedSpace HK K] [Group K] [MulAction K M] [ContMDiffSMul IG I 1 G M]
    (φ : K →* G) (hφ : MDifferentiableAt IK IG φ 1) (hsmul : ∀ (k : K) (x : M), k • x = φ k • x) :
    (orbitConormal IG G : Set (CotangentBundle I M)) ⊆ orbitConormal IK K := by
  intro z hz
  rw [mem_orbitConormal_iff] at hz ⊢
  rw [← momentMap_comp_groupLieAlgebraMap φ hφ hsmul z, hz, LinearMap.zero_comp]

/-- Each component of the cotangent moment map is continuous for a `C¹` action. -/
theorem continuous_momentMap_apply [IsManifold IG 1 G] [IsManifold I 1 M]
    [ContMDiffSMul IG I 1 G M] (ξ : GroupLieAlgebra IG G) :
    Continuous (fun z : CotangentBundle I M ↦ momentMap IG G z ξ) := by
  have hX : Continuous (fun z : CotangentBundle I M ↦
      (⟨z.proj, fundamentalVectorField I ξ z.proj⟩ : TangentBundle I M)) :=
    (contMDiff_fundamentalVectorField (m := 0) (n := 1) le_rfl ξ).continuous.comp
      (FiberBundle.continuous_proj (E →L[ℝ] ℝ) _)
  have hpair := Continuous.clm_bundle_apply (E₂ := Trivial M ℝ) continuous_id hX
  exact (continuous_snd.comp ((Trivial.homeomorphProd M ℝ).continuous.comp hpair)).congr fun z ↦
    (momentMap_apply z ξ).symm

/-- The orbit conormal locus is a closed subset of the cotangent bundle for any `C¹` action. -/
theorem isClosed_orbitConormal [IsManifold IG 1 G] [IsManifold I 1 M]
    [ContMDiffSMul IG I 1 G M] :
    IsClosed (orbitConormal IG G : Set (CotangentBundle I M)) := by
  have hset : (orbitConormal IG G : Set (CotangentBundle I M)) =
      ⋂ ξ : GroupLieAlgebra IG G, {z | momentMap IG G z ξ = 0} := by
    ext z
    simp [mem_orbitConormal_iff_forall]
  rw [hset]
  exact isClosed_iInter fun ξ ↦
    isClosed_eq (continuous_momentMap_apply (I := I) (M := M) ξ) continuous_const

/-- **Cotangent-lift invariance of the orbit conormal locus.** For a smooth action of a Lie group,
the orbit conormal locus is invariant under the cotangent-lifted `G`-action. -/
theorem smul_mem_orbitConormal_iff [LieGroup IG ∞ G] [IsManifold I ∞ M]
    [ContMDiffSMul IG I ∞ G M] [ContMDiffConstSMul I ∞ G M] (g : G) (z : CotangentBundle I M) :
    g • z ∈ orbitConormal IG G ↔ z ∈ orbitConormal IG G := by
  rw [mem_orbitConormal_iff, mem_orbitConormal_iff, momentMap_smul]
  constructor
  · intro h
    have h' := congrArg (Lie.coadjointRepresentation ℝ IG G g⁻¹) h
    rw [map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self] at h'
    exact h'
  · intro h
    rw [h, map_zero]

end Basic

section SelfAction

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]

/-- For a Lie group acting on itself by left multiplication, the fundamental vector fields span
every tangent space, so the orbit conormal locus reduces to the zero section. -/
theorem orbitConormal_self_eq_zeroSection [ContMDiffMul IG 1 G] :
    (orbitConormal IG G : Set (CotangentBundle IG G)) = {z | z.2 = 0} := by
  ext z
  constructor
  · intro hz
    ext v
    set ξ : GroupLieAlgebra IG G := mfderiv IG IG (fun h : G ↦ h * z.proj⁻¹) z.proj v
    have hcomp : ((fun h : G ↦ h * z.proj) ∘ fun h : G ↦ h * z.proj⁻¹) = id := by
      funext h
      simp
    have hfun : fundamentalVectorField IG ξ z.proj = v := by
      rw [fundamentalVectorField_apply]
      have h1 : MDifferentiableAt IG IG (fun h : G ↦ h * z.proj) 1 :=
        mdifferentiableAt_mul_right
      have h2 : MDifferentiableAt IG IG (fun h : G ↦ h * z.proj⁻¹) z.proj :=
        mdifferentiableAt_mul_right
      have h3 := mfderiv_comp_apply_of_eq (I := IG) (I' := IG) (I'' := IG) z.proj h1 h2
        (mul_inv_cancel z.proj) v
      rw [hcomp, mfderiv_id, ContinuousLinearMap.id_apply] at h3
      exact h3.symm
    have h0 := mem_orbitConormal_iff_forall.1 hz ξ
    rwa [hfun] at h0
  · exact mem_orbitConormal_of_snd_eq_zero

end SelfAction

/-! ## Infinitesimal moment and zero-locus of a smooth one-form -/

section InfinitesimalMoment

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [MulAction G M]

variable (IG G) in
/-- The **infinitesimal moment** of a smooth one-form `κ` at `x ∈ M`, sending a Lie algebra
element `ξ ∈ 𝔤` to the pairing `κ_x(ξ_M(x))` with its fundamental vector field. -/
def infinitesimalMoment (κ : SmoothForm I M ℝ 1) (x : M) :
    Module.Dual ℝ (GroupLieAlgebra IG G) :=
  CotangentBundle.momentMap IG G (TotalSpace.mk' (E →L[ℝ] ℝ) x (degreeOneEquiv κ x))

theorem infinitesimalMoment_def (κ : SmoothForm I M ℝ 1) (x : M) :
    infinitesimalMoment IG G κ x =
      CotangentBundle.momentMap IG G (TotalSpace.mk' (E →L[ℝ] ℝ) x (degreeOneEquiv κ x)) :=
  (rfl)

@[simp, grind =]
theorem infinitesimalMoment_apply (κ : SmoothForm I M ℝ 1) (x : M) (ξ : GroupLieAlgebra IG G) :
    infinitesimalMoment IG G κ x ξ = κ.1 x ![fundamentalVectorField I ξ x] := by
  rw [infinitesimalMoment, CotangentBundle.momentMap_apply, degreeOneEquiv_apply_apply_vec]

@[simp]
theorem infinitesimalMoment_zero (x : M) :
    infinitesimalMoment IG G (0 : SmoothForm I M ℝ 1) x = 0 := by
  ext ξ
  simp

theorem infinitesimalMoment_add (κ₁ κ₂ : SmoothForm I M ℝ 1) (x : M) :
    infinitesimalMoment IG G (κ₁ + κ₂) x =
      infinitesimalMoment IG G κ₁ x + infinitesimalMoment IG G κ₂ x := by
  ext ξ
  simp

theorem infinitesimalMoment_neg (κ : SmoothForm I M ℝ 1) (x : M) :
    infinitesimalMoment IG G (-κ) x = -infinitesimalMoment IG G κ x := by
  ext ξ
  simp

theorem infinitesimalMoment_smul (c : ℝ) (κ : SmoothForm I M ℝ 1) (x : M) :
    infinitesimalMoment IG G (c • κ) x = c • infinitesimalMoment IG G κ x := by
  ext ξ
  simp

variable (IG G) in
/-- The **moment zero-locus** `C_κ ⊂ M` of a smooth one-form `κ`: the set of points where `κ`
annihilates every fundamental vector field of the `G`-action. -/
def momentZeroLocus (κ : SmoothForm I M ℝ 1) : Set M :=
  {x | infinitesimalMoment IG G κ x = 0}

theorem momentZeroLocus_def (κ : SmoothForm I M ℝ 1) :
    momentZeroLocus IG G κ = {x : M | infinitesimalMoment IG G κ x = 0} :=
  (rfl)

theorem mem_momentZeroLocus_iff {κ : SmoothForm I M ℝ 1} {x : M} :
    x ∈ momentZeroLocus IG G κ ↔ infinitesimalMoment IG G κ x = 0 :=
  Iff.rfl

@[grind =]
theorem mem_momentZeroLocus_iff_forall {κ : SmoothForm I M ℝ 1} {x : M} :
    x ∈ momentZeroLocus IG G κ ↔
      ∀ ξ : GroupLieAlgebra IG G, κ.1 x ![fundamentalVectorField I ξ x] = 0 := by
  rw [mem_momentZeroLocus_iff, LinearMap.ext_iff]
  simp only [infinitesimalMoment_apply, LinearMap.zero_apply]

/-- A point `x` lies in the moment zero-locus `C_κ` if and only if the covector `κ_x` lies in the
orbit conormal locus `T*_G M`. -/
theorem mem_momentZeroLocus_iff_section_mem_orbitConormal {κ : SmoothForm I M ℝ 1} {x : M} :
    x ∈ momentZeroLocus IG G κ ↔
      (TotalSpace.mk' (E →L[ℝ] ℝ) x (degreeOneEquiv κ x) : CotangentBundle I M) ∈
        orbitConormal IG G :=
  Iff.rfl

/-- The moment zero-locus `C_κ` of a smooth one-form is closed for any `C¹` action. -/
theorem isClosed_momentZeroLocus [IsManifold IG 1 G] [ContMDiffSMul IG I 1 G M]
    (κ : SmoothForm I M ℝ 1) :
    IsClosed (momentZeroLocus IG G κ) :=
  (isClosed_orbitConormal (IG := IG) (G := G) (I := I) (M := M)).preimage
    (degreeOneEquiv κ).contMDiff.continuous

theorem momentZeroLocus_eq_empty_iff {κ : SmoothForm I M ℝ 1} :
    momentZeroLocus IG G κ = ∅ ↔
      ∀ x : M, ∃ ξ : GroupLieAlgebra IG G, κ.1 x ![fundamentalVectorField I ξ x] ≠ 0 := by
  rw [eq_empty_iff_forall_notMem]
  simp only [mem_momentZeroLocus_iff_forall, not_forall]

/-- **Positive-definite pairing zero-locus.** Given a positive-definite bilinear field `g` on `TM`
and a generator `S ∈ 𝔤`, if a smooth one-form `κ` satisfies `κ_x(v) = g_x(S_M(x), v)`, then the
zero locus of its `S`-moment pairing coincides with the zero locus `{x | S_M(x) = 0}` of the
fundamental vector field `S_M`. -/
theorem pairing_fundamentalVectorField_eq_zero_iff_of_posDef
    (g : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hg : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g x v v)
    (S : GroupLieAlgebra IG G) (κ : SmoothForm I M ℝ 1)
    (hκ : ∀ (x : M) (v : TangentSpace I x), κ.1 x ![v] = g x (fundamentalVectorField I S x) v) :
    {x : M | infinitesimalMoment IG G κ x S = 0} =
      {x : M | fundamentalVectorField I S x = 0} := by
  ext x
  simp only [mem_ofPred_eq, infinitesimalMoment_apply, hκ]
  constructor
  · intro h
    by_contra hv
    exact (hg x _ hv).ne' h
  · intro h
    simp [h]

/-- For a one-form obtained by pairing a fundamental vector field `S_M` through a positive-definite
bilinear field `g`, the moment zero-locus `C_κ` is contained in the zero locus of `S_M`. -/
theorem momentZeroLocus_subset_zeroLocus_fundamentalVectorField_of_posDef
    (g : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hg : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g x v v)
    (S : GroupLieAlgebra IG G) (κ : SmoothForm I M ℝ 1)
    (hκ : ∀ (x : M) (v : TangentSpace I x), κ.1 x ![v] = g x (fundamentalVectorField I S x) v) :
    momentZeroLocus IG G κ ⊆ {x : M | fundamentalVectorField I S x = 0} := by
  rw [← pairing_fundamentalVectorField_eq_zero_iff_of_posDef g hg S κ hκ]
  intro x hx
  rw [mem_ofPred_eq, infinitesimalMoment_apply]
  exact mem_momentZeroLocus_iff_forall.1 hx S

/-- For a one-form obtained by pairing a fundamental vector field `S_M` through a positive-definite
bilinear field `g`, the moment zero-locus `C_κ` equals the zero locus `{x | S_M(x) = 0}` of
`S_M`. -/
theorem momentZeroLocus_eq_zeroLocus_fundamentalVectorField_of_posDef
    (g : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hg : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g x v v)
    (S : GroupLieAlgebra IG G) (κ : SmoothForm I M ℝ 1)
    (hκ : ∀ (x : M) (v : TangentSpace I x), κ.1 x ![v] = g x (fundamentalVectorField I S x) v) :
    momentZeroLocus IG G κ = {x : M | fundamentalVectorField I S x = 0} := by
  refine subset_antisymm
    (momentZeroLocus_subset_zeroLocus_fundamentalVectorField_of_posDef g hg S κ hκ) ?_
  intro x hx
  rw [mem_momentZeroLocus_iff_forall]
  intro ξ
  have hx' : fundamentalVectorField I S x = 0 := hx
  simp [hκ, hx']

end InfinitesimalMoment

/-! ## Contact annihilator, Reeb cotangent splitting, and Fitzpatrick nondegeneracy -/

section ContactAnnihilator

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The **contact annihilator** `E⁰ ⊂ T*M` of a smooth one-form `α`: the set of covectors that are
scalar multiples of `α` at their base point. For a contact form, `E⁰` is the annihilator of the
contact distribution `ker α`. -/
def contactAnnihilator (α : SmoothForm I M ℝ 1) : Set (CotangentBundle I M) :=
  {z | ∃ c : ℝ, z.2 = c • degreeOneEquiv α z.proj}

theorem contactAnnihilator_def (α : SmoothForm I M ℝ 1) :
    contactAnnihilator α = {z : CotangentBundle I M | ∃ c : ℝ, z.2 = c • degreeOneEquiv α z.proj} :=
  (rfl)

@[grind =]
theorem mem_contactAnnihilator_iff {α : SmoothForm I M ℝ 1} {z : CotangentBundle I M} :
    z ∈ contactAnnihilator α ↔ ∃ c : ℝ, z.2 = c • degreeOneEquiv α z.proj :=
  Iff.rfl

theorem mem_contactAnnihilator_of_snd_eq_zero (α : SmoothForm I M ℝ 1) {z : CotangentBundle I M}
    (hz : z.2 = 0) :
    z ∈ contactAnnihilator α :=
  ⟨0, by simp [hz]⟩

theorem zeroSection_mem_contactAnnihilator (α : SmoothForm I M ℝ 1) (x : M) :
    zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x ∈ contactAnnihilator α :=
  mem_contactAnnihilator_of_snd_eq_zero α rfl

theorem add_mem_contactAnnihilator {α : SmoothForm I M ℝ 1} {x : M}
    {p q : TangentSpace I x →L[ℝ] ℝ}
    (hp : (TotalSpace.mk' (E →L[ℝ] ℝ) x p : CotangentBundle I M) ∈ contactAnnihilator α)
    (hq : (TotalSpace.mk' (E →L[ℝ] ℝ) x q : CotangentBundle I M) ∈ contactAnnihilator α) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x (p + q) : CotangentBundle I M) ∈ contactAnnihilator α := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  change p = a • degreeOneEquiv α x at ha
  change q = b • degreeOneEquiv α x at hb
  exact ⟨a + b, by change p + q = _; rw [ha, hb, add_smul]⟩

theorem neg_mem_contactAnnihilator {α : SmoothForm I M ℝ 1} {x : M} {p : TangentSpace I x →L[ℝ] ℝ}
    (hp : (TotalSpace.mk' (E →L[ℝ] ℝ) x p : CotangentBundle I M) ∈ contactAnnihilator α) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x (-p) : CotangentBundle I M) ∈ contactAnnihilator α := by
  obtain ⟨a, ha⟩ := hp
  change p = a • degreeOneEquiv α x at ha
  exact ⟨-a, by change -p = _; rw [ha, neg_smul]⟩

theorem smul_mem_contactAnnihilator {α : SmoothForm I M ℝ 1} (c : ℝ) {x : M}
    {p : TangentSpace I x →L[ℝ] ℝ}
    (hp : (TotalSpace.mk' (E →L[ℝ] ℝ) x p : CotangentBundle I M) ∈ contactAnnihilator α) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x (c • p) : CotangentBundle I M) ∈ contactAnnihilator α := by
  obtain ⟨a, ha⟩ := hp
  change p = a • degreeOneEquiv α x at ha
  exact ⟨c * a, by change c • p = _; rw [ha, mul_smul]⟩

@[simp]
theorem contactAnnihilator_smul {α : SmoothForm I M ℝ 1} {c : ℝ} (hc : c ≠ 0) :
    contactAnnihilator (c • α) = contactAnnihilator α := by
  ext z
  simp only [mem_contactAnnihilator_iff, map_smul, ContMDiffSection.coe_smul, Pi.smul_apply]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a * c, by rw [ha, mul_smul]⟩
  · rintro ⟨a, ha⟩
    exact ⟨a * c⁻¹, by rw [ha, mul_smul, inv_smul_smul₀ hc]⟩

@[simp]
theorem contactAnnihilator_neg (α : SmoothForm I M ℝ 1) :
    contactAnnihilator (-α) = contactAnnihilator α := by
  rw [← neg_one_smul ℝ α, contactAnnihilator_smul (by norm_num)]

/-- **Parametrization of the contact annihilator.** The map `(x, t) ↦ (x, t α_x)` parametrizes
`E⁰ ⊂ T*M` smoothly over `M × ℝ`. -/
def contactAnnihilatorParam (α : SmoothForm I M ℝ 1) (p : M × ℝ) : CotangentBundle I M :=
  TotalSpace.mk' (E →L[ℝ] ℝ) p.1 (p.2 • degreeOneEquiv α p.1)

theorem contactAnnihilatorParam_def (α : SmoothForm I M ℝ 1) (p : M × ℝ) :
    contactAnnihilatorParam α p = TotalSpace.mk' (E →L[ℝ] ℝ) p.1 (p.2 • degreeOneEquiv α p.1) :=
  (rfl)

@[simp, grind =]
theorem proj_contactAnnihilatorParam (α : SmoothForm I M ℝ 1) (p : M × ℝ) :
    (contactAnnihilatorParam α p).proj = p.1 :=
  (rfl)

@[simp, grind =]
theorem contactAnnihilatorParam_snd_apply (α : SmoothForm I M ℝ 1) (p : M × ℝ)
    (v : TangentSpace I p.1) :
    (contactAnnihilatorParam α p).2 v = p.2 * α.1 p.1 ![v] := by
  rw [contactAnnihilatorParam]
  change (p.2 • degreeOneEquiv α p.1) v = p.2 * α.1 p.1 ![v]
  rw [smul_apply, degreeOneEquiv_apply_apply_vec, smul_eq_mul]

@[simp]
theorem range_contactAnnihilatorParam (α : SmoothForm I M ℝ 1) :
    range (contactAnnihilatorParam α) = contactAnnihilator α := by
  ext z
  simp only [mem_range, mem_contactAnnihilator_iff]
  constructor
  · rintro ⟨⟨x, t⟩, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨c, hc⟩
    obtain ⟨x, p⟩ := z
    exact ⟨(x, c), by rw [contactAnnihilatorParam, ← hc]⟩

/-- The parametrization `(x, t) ↦ (x, t α_x)` of the contact annihilator is smooth. -/
theorem contMDiff_contactAnnihilatorParam (α : SmoothForm I M ℝ 1) :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (contactAnnihilatorParam α) :=
  ContMDiff.smul_totalSpace contMDiff_snd ((degreeOneEquiv α).contMDiff.comp contMDiff_fst)

/-- **Nowhere-vanishing transversal nondegeneracy equivalence.** For any nowhere-vanishing smooth
one-form `α`, the intersection of its annihilator line with the orbit conormal locus reduces to the
zero section if and only if at every point some fundamental vector field is not annihilated by
`α`. -/
theorem contactAnnihilator_inter_orbitConormal_eq_zeroSection_iff_of_ne_zero
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    [MulAction G M] {α : SmoothForm I M ℝ 1} (hα : ∀ x : M, α.1 x ≠ 0) :
    contactAnnihilator α ∩ orbitConormal IG G =
        {z : CotangentBundle I M | z.2 = 0} ↔
      ∀ x : M, ∃ ξ : GroupLieAlgebra IG G, α.1 x ![fundamentalVectorField I ξ x] ≠ 0 := by
  constructor
  · intro h x
    by_contra hx
    push Not at hx
    let z : CotangentBundle I M := TotalSpace.mk' (E →L[ℝ] ℝ) x (degreeOneEquiv α x)
    have hzA : z ∈ contactAnnihilator α := ⟨1, by simp [z]⟩
    have hzO : z ∈ orbitConormal IG G :=
      mem_orbitConormal_iff_forall.2 fun ξ ↦ by
        simp [z, hx ξ]
    have hz0 : z.2 = 0 := by
      have hmem : z ∈ ({w : CotangentBundle I M | w.2 = 0} : Set (CotangentBundle I M)) := by
        rw [← h]
        exact ⟨hzA, hzO⟩
      exact hmem
    obtain ⟨v, hv⟩ := RoughForm.exists_apply_ne_zero (hα x)
    have hv0 : α.1 x ![v] = 0 := by
      rw [← degreeOneEquiv_apply_apply_vec]
      exact DFunLike.congr_fun hz0 v
    exact hv hv0
  · intro h
    ext z
    constructor
    · rintro ⟨⟨c, hc⟩, hzO⟩
      obtain ⟨ξ, hξ⟩ := h z.proj
      have h0 : c * α.1 z.proj ![fundamentalVectorField I ξ z.proj] = 0 := by
        have h1 := mem_orbitConormal_iff_forall.1 hzO ξ
        rwa [hc, smul_apply, degreeOneEquiv_apply_apply_vec, smul_eq_mul] at h1
      have hc0 : c = 0 := (mul_eq_zero.1 h0).resolve_right hξ
      simp [hc, hc0]
    · intro hz0
      exact ⟨mem_contactAnnihilator_of_snd_eq_zero α hz0,
        mem_orbitConormal_of_snd_eq_zero hz0⟩

end ContactAnnihilator

section ContactSplitting

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- **Liouville coincidence on the contact annihilator `E⁰`.** Pulling the tautological Liouville
one-form `λ` of `T*M` back along `ψ(x, t) = (x, t α_x)` evaluates on a tangent vector `(v, s)` at
`(x, t)` to `t · α_x(v)`. -/
theorem mpullback_contactAnnihilatorParam_liouvilleForm_apply (α : SmoothForm I M ℝ 1)
    (x : M) (t : ℝ) (v : TangentSpace I x) (s : ℝ) :
    TauCeti.mpullback (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (contactAnnihilatorParam α)
        (CotangentBundle.liouvilleForm I M).1 (x, t)
        ![(Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) (x, t)).symm (v, s)] =
      t * α.1 x ![v] := by
  have hfst : mfderiv (I.prod 𝓘(ℝ)) I Prod.fst (x, t)
      ((Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) (x, t)).symm (v, s)) = v := by
    rw [mfderiv_fst]
    have h := congrArg Prod.fst
      ((Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) (x, t)).apply_symm_apply (v, s))
    rw [Manifold.tangentSpaceProdEquiv_apply] at h
    exact h
  rw [CotangentBundle.mpullback_liouvilleForm_apply_of_proj_comp_eq (g := Prod.fst)
      (fun _ ↦ rfl) ((contMDiff_contactAnnihilatorParam α (x, t)).mdifferentiableAt (by simp)),
    Matrix.cons_val_zero, contactAnnihilatorParam_snd_apply, hfst]

/-- **Fitzpatrick transversal nondegeneracy equivalence.** On a contact manifold `(M, α)` with a
`G`-action, the contact annihilator `E⁰` intersects the orbit conormal locus `T*_G M` only along
the zero section if and only if at every point `x ∈ M` some fundamental vector field is transverse
to the contact hyperplane `ker α_x`. -/
theorem contactAnnihilator_inter_orbitConormal_eq_zeroSection_iff
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    [MulAction G M] {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) :
    contactAnnihilator α ∩ orbitConormal IG G =
        {z : CotangentBundle I M | z.2 = 0} ↔
      ∀ x : M, ∃ ξ : GroupLieAlgebra IG G, α.1 x ![fundamentalVectorField I ξ x] ≠ 0 :=
  contactAnnihilator_inter_orbitConormal_eq_zeroSection_iff_of_ne_zero hα.apply_ne_zero

/-- Fitzpatrick transversal nondegeneracy is equivalent to emptiness of the moment zero-locus
`C_α`. -/
theorem contactAnnihilator_inter_orbitConormal_iff_momentZeroLocus_empty
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    [MulAction G M] {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) :
    contactAnnihilator α ∩ orbitConormal IG G =
        {z : CotangentBundle I M | z.2 = 0} ↔
      momentZeroLocus IG G α = ∅ :=
  (contactAnnihilator_inter_orbitConormal_eq_zeroSection_iff hα).trans
    momentZeroLocus_eq_empty_iff.symm

/-- On a nonempty contact manifold, a trivial group action always fails Fitzpatrick transversal
nondegeneracy. -/
theorem contactAnnihilator_inter_orbitConormal_ne_zeroSection_of_trivial
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    [MulAction G M] [Nonempty M] {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    (htriv : ∀ (g : G) (x : M), g • x = x) :
    contactAnnihilator α ∩ orbitConormal IG G ≠
      {z : CotangentBundle I M | z.2 = 0} := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨ξ, hξ⟩ := (contactAnnihilator_inter_orbitConormal_eq_zeroSection_iff hα).1 h x
  rw [fundamentalVectorField_eq_zero_of_forall_smul_eq (fun g ↦ htriv g x) ξ,
    ← degreeOneEquiv_apply_apply_vec, map_zero] at hξ
  exact hξ rfl

/-- The **horizontal (Reeb-annihilating) cotangent projection** of a covector `z ∈ T*M` relative
to a one-form `α` and its Reeb vector field `R_α`: `z ↦ z - z(R_α) α_x`. -/
def cotangentHorizontal (α : SmoothForm I M ℝ 1) (z : CotangentBundle I M) :
    TangentSpace I z.proj →L[ℝ] ℝ :=
  z.2 - z.2 (α.reebVectorField z.proj) • degreeOneEquiv α z.proj

theorem cotangentHorizontal_def (α : SmoothForm I M ℝ 1) (z : CotangentBundle I M) :
    cotangentHorizontal α z = z.2 - z.2 (α.reebVectorField z.proj) • degreeOneEquiv α z.proj :=
  (rfl)

@[simp, grind =]
theorem cotangentHorizontal_apply (α : SmoothForm I M ℝ 1) (z : CotangentBundle I M)
    (v : TangentSpace I z.proj) :
    cotangentHorizontal α z v = z.2 v - z.2 (α.reebVectorField z.proj) * α.1 z.proj ![v] := by
  simp [cotangentHorizontal]

/-- Every covector splits as its Reeb-horizontal projection plus its Reeb component times `α`. -/
theorem cotangentHorizontal_add_smul_degreeOneEquiv (α : SmoothForm I M ℝ 1)
    (z : CotangentBundle I M) :
    cotangentHorizontal α z + z.2 (α.reebVectorField z.proj) • degreeOneEquiv α z.proj = z.2 :=
  sub_add_cancel _ _

section FiniteDimensional

variable [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}

/-- The horizontal cotangent projection of a contact form annihilates the Reeb vector field. -/
theorem cotangentHorizontal_reebVectorField (hα : α.IsContactForm)
    (z : CotangentBundle I M) :
    cotangentHorizontal α z (α.reebVectorField z.proj) = 0 := by
  rw [cotangentHorizontal_apply, hα.apply_reebVectorField, mul_one, sub_self]

/-- **Uniqueness of the Reeb cotangent splitting.** Any decomposition `z.2 = η + c • α_x` with
`η(R_α(x)) = 0` must have `η = cotangentHorizontal α z` and `c = z.2(R_α(x))`. -/
theorem eq_cotangentHorizontal_and_reeb_of_split (hα : α.IsContactForm)
    {z : CotangentBundle I M} {η : TangentSpace I z.proj →L[ℝ] ℝ} {c : ℝ}
    (hη : η (α.reebVectorField z.proj) = 0)
    (hsplit : z.2 = η + c • degreeOneEquiv α z.proj) :
    η = cotangentHorizontal α z ∧ c = z.2 (α.reebVectorField z.proj) := by
  have hc : c = z.2 (α.reebVectorField z.proj) := by
    have h := DFunLike.congr_fun hsplit (α.reebVectorField z.proj)
    simp only [add_apply, smul_apply, degreeOneEquiv_apply_apply_vec, hη,
      zero_add, hα.apply_reebVectorField, smul_eq_mul, mul_one] at h
    exact h.symm
  refine ⟨?_, hc⟩
  rw [cotangentHorizontal_def, ← hc, hsplit, add_sub_cancel_right]

/-- A covector lies in the contact annihilator `E⁰` if and only if its Reeb-horizontal projection
vanishes. -/
theorem cotangentHorizontal_eq_zero_iff (hα : α.IsContactForm)
    {z : CotangentBundle I M} :
    cotangentHorizontal α z = 0 ↔ z ∈ contactAnnihilator α := by
  constructor
  · intro h
    refine ⟨z.2 (α.reebVectorField z.proj), ?_⟩
    have hsplit := cotangentHorizontal_add_smul_degreeOneEquiv α z
    rw [h, zero_add] at hsplit
    exact hsplit.symm
  · rintro ⟨c, hc⟩
    have h0 : (0 : TangentSpace I z.proj →L[ℝ] ℝ) (α.reebVectorField z.proj) = 0 := rfl
    exact ((eq_cotangentHorizontal_and_reeb_of_split hα h0 (by simpa using hc)).1).symm

/-- **Fiber characterization of the contact annihilator.** On a finite-dimensional contact manifold,
a covector lies in `E⁰` if and only if it annihilates the contact hyperplane `ker α_x`. -/
theorem mem_contactAnnihilator_iff_forall_kerDistribution (hα : α.IsContactForm)
    {z : CotangentBundle I M} :
    z ∈ contactAnnihilator α ↔ ∀ v ∈ α.kerDistribution z.proj, z.2 v = 0 := by
  constructor
  · rintro ⟨c, hc⟩ v hv
    rw [hc, smul_apply, degreeOneEquiv_apply_apply_vec, mem_kerDistribution.1 hv, smul_zero]
  · intro hz
    refine ⟨z.2 (α.reebVectorField z.proj), ContinuousLinearMap.ext fun v ↦ ?_⟩
    have hcompl := hα.isCompl_kerDistribution_span_reebVectorField z.proj
    have hmem : v ∈ α.kerDistribution z.proj ⊔ (ℝ ∙ α.reebVectorField z.proj) := by
      rw [hcompl.codisjoint.eq_top]
      exact Submodule.mem_top
    obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu
    have hαv : α.1 z.proj ![v] = t := by
      rw [← hwu, ← degreeOneEquiv_apply_apply_vec, map_add, map_smul,
        degreeOneEquiv_apply_apply_vec, degreeOneEquiv_apply_apply_vec,
        mem_kerDistribution.1 hw, zero_add, hα.apply_reebVectorField, smul_eq_mul, mul_one]
    rw [smul_apply, degreeOneEquiv_apply_apply_vec, hαv, ← hwu, map_add, map_smul, hz w hw,
      zero_add, smul_eq_mul, smul_eq_mul, mul_comm]

end FiniteDimensional

end ContactSplitting

/-! ## Concrete positive and negative witnesses -/

section Witnesses

/-- The orbit conormal locus of `Multiplicative ℝ` acting on itself by left translation equals the
zero section. -/
theorem orbitConormal_multiplicativeReal_eq_zeroSection :
    (orbitConormal 𝓘(ℝ) (Multiplicative ℝ) :
        Set (CotangentBundle 𝓘(ℝ) (Multiplicative ℝ))) =
      {z | z.2 = 0} :=
  orbitConormal_self_eq_zeroSection

/-- The orbit conormal locus of `Multiplicative ℝ` acting on `ℝ` by its canonical translation
action `t • x = t + x` equals the zero section. -/
theorem orbitConormal_multiplicativeReal_real_eq_zeroSection :
    (orbitConormal 𝓘(ℝ) (Multiplicative ℝ) :
        Set (CotangentBundle 𝓘(ℝ) ℝ)) =
      {z | z.2 = 0} := by
  ext z
  constructor
  · intro hz
    apply ContinuousLinearMap.ext
    intro v
    let ξ : GroupLieAlgebra 𝓘(ℝ) (Multiplicative ℝ) := (v : ℝ)
    have hfun : fundamentalVectorField (I := 𝓘(ℝ)) (G := Multiplicative ℝ) 𝓘(ℝ) ξ z.proj = v := by
      have hf : HasFDerivAt (fun t : ℝ ↦ t + z.proj) (ContinuousLinearMap.id ℝ ℝ) 0 :=
        ((hasFDerivAt_id 0).add (hasFDerivAt_const z.proj 0)).congr_fderiv (by simp)
      rw [fundamentalVectorField_apply]
      have hsmul : (fun g : Multiplicative ℝ ↦ g • z.proj) =
          fun g : Multiplicative ℝ ↦ Multiplicative.toAdd g + z.proj :=
        funext fun _ ↦ rfl
      rw [hsmul]
      change mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ t + z.proj) 0 (v : ℝ) = (v : ℝ)
      rw [mfderiv_eq_fderiv, hf.fderiv]
      rfl
    have h0 := mem_orbitConormal_iff_forall.1 hz ξ
    rwa [hfun] at h0
  · exact mem_orbitConormal_of_snd_eq_zero

/-- The trivial left action of a monoid `G` on a type `M`: `g • x = x`. -/
@[expose, instance_reducible]
def trivialMulAction (G M : Type*) [Monoid G] : MulAction G M where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp]
theorem trivialMulAction_smul (G M : Type*) [Monoid G] (g : G) (x : M) :
    (trivialMulAction G M).smul g x = x :=
  (rfl)

/-- The 1-parameter Reeb translation action of `Multiplicative (Fin 1 → ℝ)` on
`ℝ³ = ℝ × ℝ × ℝ`, shifting the third coordinate: `t • (x, y, z) = (x, y, z + t 0)`. -/
@[expose, instance_reducible]
def standardReebMulAction : MulAction (Multiplicative (Fin 1 → ℝ)) (ℝ × ℝ × ℝ) where
  smul t p := (p.1, p.2.1, p.2.2 + Multiplicative.toAdd t 0)
  one_smul p := Prod.ext rfl (Prod.ext rfl (by
    change p.2.2 + Multiplicative.toAdd (1 : Multiplicative (Fin 1 → ℝ)) 0 = p.2.2
    simp))
  mul_smul s t p := Prod.ext rfl (Prod.ext rfl (by
    change p.2.2 + Multiplicative.toAdd (s * t) 0 =
      p.2.2 + Multiplicative.toAdd t 0 + Multiplicative.toAdd s 0
    rw [toAdd_mul, Pi.add_apply]
    ring))

@[simp]
theorem standardReebMulAction_smul (t : Multiplicative (Fin 1 → ℝ)) (p : ℝ × ℝ × ℝ) :
    standardReebMulAction.smul t p = (p.1, p.2.1, p.2.2 + Multiplicative.toAdd t 0) :=
  (rfl)

/-- **Trivial-action witness on `ℝ`.** Under the trivial action of `Multiplicative (Fin 1 → ℝ)`
on `ℝ`, the action is smooth and the orbit conormal locus is all of `T*ℝ`. -/
theorem orbitConormal_trivialMulAction_real :
    let _inst := trivialMulAction (Multiplicative (Fin 1 → ℝ)) ℝ
    ContMDiffSMul 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ) ∞ (Multiplicative (Fin 1 → ℝ)) ℝ ∧
      (orbitConormal 𝓘(ℝ, Fin 1 → ℝ) (Multiplicative (Fin 1 → ℝ)) :
        Set (CotangentBundle 𝓘(ℝ) ℝ)) = univ :=
  let _inst := trivialMulAction (Multiplicative (Fin 1 → ℝ)) ℝ
  ⟨⟨contMDiff_snd⟩, orbitConormal_eq_univ_of_forall_smul_eq fun _ _ ↦ rfl⟩

/-- **Positive Fitzpatrick witness on `(ℝ³, dz - x dy)` via full translations.** Under the
canonical translation action of `Multiplicative (ℝ × ℝ × ℝ)` on `ℝ³`, the standard contact form
satisfies Fitzpatrick transversal nondegeneracy: `E⁰ ∩ T*_G ℝ³` reduces to the zero section. -/
theorem standardContactForm_fitzpatrick_translation :
    contactAnnihilator standardContactForm ∩
        orbitConormal 𝓘(ℝ, ℝ × ℝ × ℝ) (Multiplicative (ℝ × ℝ × ℝ)) =
      {z : CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) | z.2 = 0} := by
  rw [contactAnnihilator_inter_orbitConormal_eq_zeroSection_iff isContactForm_standardContactForm]
  intro p
  let ξ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (Multiplicative (ℝ × ℝ × ℝ)) := ((0, 0, 1) : ℝ × ℝ × ℝ)
  refine ⟨ξ, ?_⟩
  have hfun : fundamentalVectorField (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (G := Multiplicative (ℝ × ℝ × ℝ))
      𝓘(ℝ, ℝ × ℝ × ℝ) ξ p = standardReebField p := by
    have hf : HasFDerivAt (fun v : ℝ × ℝ × ℝ ↦ v + p)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) 0 :=
      ((hasFDerivAt_id 0).add (hasFDerivAt_const p 0)).congr_fderiv (by simp)
    rw [fundamentalVectorField_apply, standardReebField_apply]
    have hsmul : (fun g : Multiplicative (ℝ × ℝ × ℝ) ↦ g • p) =
        fun g : Multiplicative (ℝ × ℝ × ℝ) ↦ Multiplicative.toAdd g + p :=
      funext fun g ↦ vadd_eq_add _ _
    rw [hsmul]
    change mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun v : ℝ × ℝ × ℝ ↦ v + p) 0
      (((0, 0, 1) : ℝ × ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (0 : ℝ × ℝ × ℝ)) =
      ((0, 0, 1) : ℝ × ℝ × ℝ)
    rw [mfderiv_eq_fderiv, hf.fderiv]
    rfl
  rw [hfun, standardContactForm_apply_standardReebField]
  exact one_ne_zero

/-- **Positive Fitzpatrick witness on `(ℝ³, dz - x dy)` via the 1-parameter Reeb action.**
`standardReebMulAction` is a smooth action of `Multiplicative (Fin 1 → ℝ)` on `ℝ³` satisfying
Fitzpatrick transversal nondegeneracy for `standardContactForm`. -/
theorem standardContactForm_fitzpatrick_reeb :
    let _inst := standardReebMulAction
    ContMDiffSMul 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (Multiplicative (Fin 1 → ℝ)) (ℝ × ℝ × ℝ) ∧
      contactAnnihilator standardContactForm ∩
          orbitConormal 𝓘(ℝ, Fin 1 → ℝ) (Multiplicative (Fin 1 → ℝ)) =
        {z : CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) | z.2 = 0} := by
  let _inst := standardReebMulAction
  refine ⟨⟨?_⟩, ?_⟩
  · change ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun q : Multiplicative (Fin 1 → ℝ) × (ℝ × ℝ × ℝ) ↦
        (q.2.1, q.2.2.1, q.2.2.2 + Multiplicative.toAdd q.1 0))
    have h1 : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ) ∞
        (fun q : Multiplicative (Fin 1 → ℝ) × (ℝ × ℝ × ℝ) ↦ q.2.1) :=
      contDiff_fst.contMDiff.comp contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ) ∞
        (fun q : Multiplicative (Fin 1 → ℝ) × (ℝ × ℝ × ℝ) ↦ q.2.2.1) :=
      (contDiff_fst.comp contDiff_snd).contMDiff.comp contMDiff_snd
    have htoAdd : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, Fin 1 → ℝ) ∞
        (fun q : Multiplicative (Fin 1 → ℝ) × (ℝ × ℝ × ℝ) ↦ Multiplicative.toAdd q.1) :=
      contMDiff_fst
    have h3 : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ) ∞
        (fun q : Multiplicative (Fin 1 → ℝ) × (ℝ × ℝ × ℝ) ↦
          q.2.2.2 + Multiplicative.toAdd q.1 0) :=
      ((contDiff_snd.comp contDiff_snd).contMDiff.comp contMDiff_snd).add
        ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).contMDiff.comp htoAdd)
    exact h1.prodMk_space (h2.prodMk_space h3)
  · rw [contactAnnihilator_inter_orbitConormal_eq_zeroSection_iff isContactForm_standardContactForm]
    intro p
    let ξ : GroupLieAlgebra 𝓘(ℝ, Fin 1 → ℝ) (Multiplicative (Fin 1 → ℝ)) := fun _ ↦ (1 : ℝ)
    refine ⟨ξ, ?_⟩
    have hfun : fundamentalVectorField (I := 𝓘(ℝ, Fin 1 → ℝ))
        (G := Multiplicative (Fin 1 → ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ξ p = standardReebField p := by
      have hf : HasFDerivAt (fun t : Fin 1 → ℝ ↦ (p.1, p.2.1, p.2.2 + t 0))
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1))
            ((0, 0, 1) : ℝ × ℝ × ℝ)) 0 := by
        have h1 : HasFDerivAt (fun _ : Fin 1 → ℝ ↦ p.1) (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) 0 :=
          hasFDerivAt_const p.1 0
        have h2 : HasFDerivAt (fun _ : Fin 1 → ℝ ↦ p.2.1) (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) 0 :=
          hasFDerivAt_const p.2.1 0
        have h3 : HasFDerivAt (fun t : Fin 1 → ℝ ↦ p.2.2 + t 0)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1))
            (0 : Fin 1 → ℝ) :=
          ((hasFDerivAt_const p.2.2 (0 : Fin 1 → ℝ)).add
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ)
              (0 : Fin 1)).hasFDerivAt).congr_fderiv (by simp)
        refine (h1.prodMk (h2.prodMk h3)).congr_fderiv ?_
        ext v <;> simp
      rw [fundamentalVectorField_apply, standardReebField_apply]
      change mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun t : Fin 1 → ℝ ↦ (p.1, p.2.1, p.2.2 + t 0)) 0
        ((fun _ ↦ (1 : ℝ)) : TangentSpace 𝓘(ℝ, Fin 1 → ℝ) (0 : Fin 1 → ℝ)) =
        ((0, 0, 1) : ℝ × ℝ × ℝ)
      rw [mfderiv_eq_fderiv, hf.fderiv]
      change (1 : ℝ) • ((0, 0, 1) : ℝ × ℝ × ℝ) = (0, 0, 1)
      simp
    rw [hfun, standardContactForm_apply_standardReebField]
    exact one_ne_zero

/-- **Negative Fitzpatrick witness on `(ℝ³, dz - x dy)` via diagonal translations.** Even for the
free smooth canonical diagonal translation action `t • (x, y, z) = (t + x, t + y, t + z)` of
`Multiplicative ℝ` on `ℝ³`, Fitzpatrick transversal nondegeneracy fails at `(1, 0, 0)` where
`α(1, 1, 1) = 1 - 1 = 0`. -/
theorem standardContactForm_not_fitzpatrick_diagonal :
    contactAnnihilator standardContactForm ∩
        orbitConormal 𝓘(ℝ) (Multiplicative ℝ) ≠
      {z : CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) | z.2 = 0} := by
  intro h
  obtain ⟨ξ, hξ⟩ :=
    (contactAnnihilator_inter_orbitConormal_eq_zeroSection_iff
      isContactForm_standardContactForm).1 h ((1, 0, 0) : ℝ × ℝ × ℝ)
  let c : ℝ := ξ
  obtain ⟨w, hw⟩ : ∃ w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) ((1, 0, 0) : ℝ × ℝ × ℝ),
      w = ((c, c, c) : ℝ × ℝ × ℝ) := ⟨_, rfl⟩
  have hfun : fundamentalVectorField (I := 𝓘(ℝ)) (G := Multiplicative ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ξ
      ((1, 0, 0) : ℝ × ℝ × ℝ) = w := by
    have hf : HasFDerivAt (fun t : ℝ ↦ (t + (1 : ℝ), t + (0 : ℝ), t + (0 : ℝ)))
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ((1, 1, 1) : ℝ × ℝ × ℝ)) 0 := by
      have h1 : HasFDerivAt (fun t : ℝ ↦ t + (1 : ℝ)) (ContinuousLinearMap.id ℝ ℝ) 0 :=
        ((hasFDerivAt_id 0).add (hasFDerivAt_const 1 0)).congr_fderiv (by simp)
      have h0 : HasFDerivAt (fun t : ℝ ↦ t + (0 : ℝ)) (ContinuousLinearMap.id ℝ ℝ) 0 :=
        ((hasFDerivAt_id 0).add (hasFDerivAt_const 0 0)).congr_fderiv (by simp)
      refine (h1.prodMk (h0.prodMk h0)).congr_fderiv ?_
      ext <;> simp
    rw [fundamentalVectorField_apply, hw]
    let t₀ : TangentSpace 𝓘(ℝ) (0 : ℝ) := c
    change mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun t : ℝ ↦ (t + (1 : ℝ), t + (0 : ℝ), t + (0 : ℝ))) 0 t₀ =
      ((c, c, c) : ℝ × ℝ × ℝ)
    rw [mfderiv_eq_fderiv, hf.fderiv]
    change c • ((1, 1, 1) : ℝ × ℝ × ℝ) = (c, c, c)
    simp
  rw [hfun, standardContactForm_apply, hw] at hξ
  exact hξ (by ring)

/-- **Negative Fitzpatrick witness on `(ℝ³, dz - x dy)` via the trivial action.** Under the smooth
trivial action of `Multiplicative (Fin 1 → ℝ)` on `ℝ³`, the standard contact form fails
Fitzpatrick transversal nondegeneracy. -/
theorem standardContactForm_not_fitzpatrick_trivial :
    let _inst := trivialMulAction (Multiplicative (Fin 1 → ℝ)) (ℝ × ℝ × ℝ)
    ContMDiffSMul 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (Multiplicative (Fin 1 → ℝ)) (ℝ × ℝ × ℝ) ∧
      contactAnnihilator standardContactForm ∩
          orbitConormal 𝓘(ℝ, Fin 1 → ℝ) (Multiplicative (Fin 1 → ℝ)) ≠
        {z : CotangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) | z.2 = 0} :=
  let _inst := trivialMulAction (Multiplicative (Fin 1 → ℝ)) (ℝ × ℝ × ℝ)
  ⟨⟨contMDiff_snd⟩,
    contactAnnihilator_inter_orbitConormal_ne_zeroSection_of_trivial
      (G := Multiplicative (Fin 1 → ℝ)) isContactForm_standardContactForm fun _ _ ↦ rfl⟩

end Witnesses

end PaperLib.Geometry.IndexTheory
