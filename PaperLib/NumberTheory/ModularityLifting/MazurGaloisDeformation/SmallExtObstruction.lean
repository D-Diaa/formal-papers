module

/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.AlgebraicGeometry.DeformationTheory.ObstructionTheory
public import PaperLib.NumberTheory.ModularityLifting.MazurGaloisDeformation.AdjointCohomology
public import PaperLib.NumberTheory.ModularityLifting.MazurGaloisDeformation.ContinuousFramedLift

/-!
# Small-Extension Obstructions in Continuous $H^2_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho})$

Under standard Lean axioms, this module constructs the functorial continuous cohomological
obstruction theory valued in $H^2_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho}) \otimes_k I$ along
annihilated and small extensions $0 \to I \to A' \xrightarrow{p} A \to 0$ in
`TauCeti.Deformation.ArtinLocalAlg O k` for Mazur's continuous framed and unframed Galois
deformation functors, proves completeness and strict-conjugation invariance, deduces
unobstructedness criteria when $H^2_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho}) = 0$, and exhibits
a concrete non-vanishing continuous obstruction witness over $\mathbb{Z}/2\mathbb{Z}$ following
B. Mazur, *Deforming Galois representations*, in *Galois Groups over $\mathbb{Q}$*, MSRI Publ. 16,
Springer (1989), Section 1.6, and G. Böckle, *Deformations of Galois representations*, in *Elliptic
Curves, Hilbert Modular Forms and Galois Deformations*, Birkhäuser (2013), Proposition 1.5 and
Theorem 2.4:

1. **Surjectivity of $\mathrm{GL}_n(p)$ and continuous normalized sections**: for any surjective
   morphism $p : A' \longrightarrow A$ in `ArtinLocalAlg O k`, $\mathrm{GL}_n(p)$ is surjective and
   every $\rho \in D^{\square}_{\bar{\rho}}(A)$ admits a continuous (locally constant) normalized
   section $s : G \to \mathrm{GL}_n(A')$ with $s(1) = 1$ and $\mathrm{GL}_n(p) \circ s = \rho$.
2. **Adjoint tensor-matrix kernel bridge and continuous $2$-cocycle defect**: along any annihilated
   extension $p : A' \longrightarrow A$ ($\mathfrak{m}_{A'} \cdot \ker(p) = 0$) with kernel
   $I = \mathrm{AnnihilatedKer}(p)$, $\ker(\mathrm{GL}_n(p)) = I_n + M_n(I)$ is $G$-equivariantly
   isomorphic via `oneAddAdjointTensor` and `kerGLAnnihilatedMulEquiv` to
   $\mathrm{ad}\,\bar{\rho} \otimes_k I$. For any continuous normalized section $s$, the defect
   $s(g) s(h) s(gh)^{-1} = I_n + c_s(g, h)$ defines `contSectionCocycle p hs` in
   $Z^2_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho} \otimes_k I)$ whose class in
   $H^2_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho}) \otimes_k I$ (via `contH2TensorEquiv`) is
   section-independent, $\widehat{\mathrm{GL}}_n(A)$-invariant, and natural in $p$.
3. **Complete Fantechi–Manetti obstruction theories for $D^{\square}_{\bar{\rho}}$ and
   $D_{\bar{\rho}}$**: `contFramedObstructionTheory` and `contDeformationObstructionTheory` form
   complete `TauCeti.Deformation.ObstructionTheory` structures on
   $V = H^2_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho})$ compatible along $\pi^{\square}$ via
   `LinearMap.id`, yielding `IsUnobstructedFunctor` when
   $H^2_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho})$ is a subsingleton.
4. **Non-vanishing continuous obstruction witness over $\mathbb{Z}/2\mathbb{Z}$**: for
   $G = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$, $k = \mathbb{F}_2$, $\bar{\rho} = 1$, and
   $p = \mathrm{cubeAlgToDualNumbers} : \mathbb{F}_2[X]/(X^3) \to \mathbb{F}_2[\varepsilon]$, the
   character $\rho(g) = 1 + g \varepsilon$ admits no lift to $\mathbb{F}_2[X]/(X^3)$ and has
   nonzero obstruction, witnessing nontriviality of
   $H^2_{\mathrm{cont}}(\mathbb{Z}/2\mathbb{Z}, \mathbb{F}_2)$ and failure of
   `IsUnobstructedFunctor`.

## Main declarations

* `MazurDeformation.instIsDiscreteContGModuleAdjointSmallExt`,
  `MazurDeformation.generalLinearGroup_map_surjective`,
  `MazurDeformation.IsContNormalizedGLSection`, `MazurDeformation.exists_isContNormalizedGLSection`.
* `MazurDeformation.adjointTensorEquivMatrix`, `MazurDeformation.oneAddAdjointTensor`,
  `MazurDeformation.kerGLAnnihilatedMulEquiv`, `MazurDeformation.contSectionCocycle`,
  `MazurDeformation.contSectionCocycle_sub_eq_contD1`,
  `MazurDeformation.contH2Mk_contSectionCocycle_eq`.
* `MazurDeformation.contFramedObstruction`, `MazurDeformation.contFramedObstructionTheory`,
  `MazurDeformation.isComplete_contFramedObstructionTheory`,
  `MazurDeformation.contDeformationObstructionTheory`,
  `MazurDeformation.isComplete_contDeformationObstructionTheory`,
  `MazurDeformation.isCompatible_toContDeformationNatTrans`,
  `MazurDeformation.isUnobstructedFunctor_contFramed_of_subsingleton_contH2`,
  `MazurDeformation.isUnobstructedFunctor_contDeformation_of_subsingleton_contH2`.
* `MazurDeformation.modTwoDualContFramedLift`, `MazurDeformation.modTwoDualContDeformation`,
  `MazurDeformation.not_exists_lift_cubeAlg_modTwoDualContFramedLift`,
  `MazurDeformation.contFramedObstruction_zmodTwo_ne_zero`,
  `MazurDeformation.contDeformationObstruction_zmodTwo_ne_zero`,
  `MazurDeformation.nontrivial_contH2_modTwo_trivial`,
  `MazurDeformation.not_isUnobstructedFunctor_contFramed_modTwo`,
  `MazurDeformation.not_isUnobstructedFunctor_contDeformation_modTwo`.

## References

* B. Mazur, *Deforming Galois representations*, in *Galois Groups over $\mathbb{Q}$*, MSRI Publ.
  16, Springer, 1989, Section 1.6.
* G. Böckle, *Deformations of Galois representations*, in *Elliptic Curves, Hilbert Modular Forms
  and Galois Deformations*, Birkhäuser, 2013, Proposition 1.5 and Theorem 2.4.
-/

@[expose] public section

open CategoryTheory IsLocalRing TauCeti.Deformation
open Matrix (GeneralLinearGroup)
open scoped TensorProduct DualNumber Polynomial

universe u v uG un

namespace MazurDeformation

/-! ### 1. Adjoint Continuity, $\mathrm{GL}_n(p)$ Surjectivity, and Normalized Sections -/

section NormalizedSections

/-- Every `ContinuousResidualRep` equips `GaloisDeformation.AdjointModule ρ₀.hom` with a discrete
continuous `G`-module structure via openness of `ker(ρ₀.hom)`. -/
scoped instance instIsDiscreteContGModuleAdjointSmallExt
    {G : Type uG} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {n : Type un} [Fintype n] [DecidableEq n] {k : Type v} [Field k]
    (ρ₀ : ContinuousResidualRep G n k) :
    IsDiscreteContGModule G (GaloisDeformation.AdjointModule ρ₀.hom) :=
  isDiscreteContGModule_adjointModule_of_isOpen_ker ρ₀.isOpen_ker

/-- Over a finite group `G` and finite-dimensional `k`-module `M`, `ContZ2 k G M` is
finite-dimensional over `k`. -/
theorem moduleFinite_contZ2_of_finite {k G M : Type*} [Field k] [Group G]
    [TopologicalSpace G]
    [Finite G] [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
    [Module.Finite k M] : Module.Finite k (ContZ2 k G M) :=
  Module.Finite.of_fg_top (IsNoetherian.noetherian (⊤ : Submodule k (ContZ2 k G M)))

/-- Over a finite group `G` and finite-dimensional `k`-module `M`, `ContH2 k G M` is
finite-dimensional over `k`. -/
theorem moduleFinite_contH2_of_finite {k G M : Type*} [Field k] [Group G]
    [TopologicalSpace G]
    [IsTopologicalGroup G] [Finite G] [AddCommGroup M] [Module k M] [DistribMulAction G M]
    [SMulCommClass G k M] [IsDiscreteContGModule G M] [Module.Finite k M] :
    Module.Finite k (ContH2 k G M) :=
  let _ : Module.Finite k (ContZ2 k G M) := moduleFinite_contZ2_of_finite
  Module.Finite.of_surjective (contH2Mk k G M) (contH2Mk_surjective k G M)

/-- Over any finite topological group `G`, `ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom)`
is finite-dimensional over `k`. -/
theorem moduleFinite_contH2_adjointModule_of_finite {k : Type v} [Field k] {G : Type uG} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Finite G] {n : Type un} [Fintype n] [DecidableEq n]
    (ρ₀ : ContinuousResidualRep G n k) :
    Module.Finite k (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
  moduleFinite_contH2_of_finite

private theorem isLocallyConstant_comp₂ {X α β γ : Type*} [TopologicalSpace X] {f : X → α}
    {g : X → β} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) (op : α → β → γ) :
    IsLocallyConstant (fun x ↦ op (f x) (g x)) :=
  (IsLocallyConstant.iff_exists_open _).mpr fun x ↦
    let ⟨U, hU, hxU, hfU⟩ := hf.exists_open x
    let ⟨V, hV, hxV, hgV⟩ := hg.exists_open x
    ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, fun y hy ↦ by rw [hfU y hy.1, hgV y hy.2]⟩

private theorem isLocallyConstant_subtype {X α : Type*} [TopologicalSpace X] {P : α → Prop}
    {f : X → α} (hf : IsLocallyConstant f) (hP : ∀ x, P (f x)) :
    IsLocallyConstant (fun x ↦ (⟨f x, hP x⟩ : {a : α // P a})) :=
  (IsLocallyConstant.iff_exists_open _).mpr fun x ↦
    let ⟨U, hU, hxU, hfU⟩ := hf.exists_open x
    ⟨U, hU, hxU, fun y hy ↦ Subtype.ext (hfU y hy)⟩

variable {O : Type u} [CommRing O] {k : Type v} [Field k] [Algebra O k]
  {G : Type uG} [Group G] [TopologicalSpace G] {n : Type un} [Fintype n] [DecidableEq n]

/-- Along any surjective morphism `p : A' ⟶ A` in `ArtinLocalAlg O k`, the induced group
homomorphism `GL_n(p) : GL_n(A') →* GL_n(A)` is surjective. -/
theorem generalLinearGroup_map_surjective_of_surjective {A' A : ArtinLocalAlg O k} (p : A' ⟶ A)
    (hp : Function.Surjective p.hom.left.hom) :
    Function.Surjective (GeneralLinearGroup.map (n := n) p.hom.left.hom.toRingHom) := by
  intro u
  let M' : Matrix n n A'.obj.left :=
    Matrix.of fun i j ↦ (hp ((u : Matrix n n A.obj.left) i j)).choose
  have hM' : p.hom.left.hom.toRingHom.mapMatrix M' = (u : Matrix n n A.obj.left) :=
    Matrix.ext fun i j ↦ (hp ((u : Matrix n n A.obj.left) i j)).choose_spec
  have hdet_aug : A'.augmentation M'.det ≠ 0 := by
    rw [← ArtinLocalAlg.augmentation_hom_apply p M'.det]
    have hmap_det : p.hom.left.hom M'.det = (u : Matrix n n A.obj.left).det := by
      change p.hom.left.hom.toRingHom M'.det = _
      rw [RingHom.map_det, hM']
    rw [hmap_det]
    exact (ArtinLocalAlg.isUnit_iff_augmentation_ne_zero (A := A)).mp
      ((Matrix.isUnit_iff_isUnit_det (u : Matrix n n A.obj.left)).mp u.isUnit)
  have hdet : IsUnit M'.det :=
    (ArtinLocalAlg.isUnit_iff_augmentation_ne_zero (A := A')).mpr hdet_aug
  refine ⟨GeneralLinearGroup.mk'' M' hdet, Units.ext ?_⟩
  change p.hom.left.hom.toRingHom.mapMatrix (GeneralLinearGroup.mk'' M' hdet : Matrix n n _) = _
  rw [GeneralLinearGroup.val_mk'', hM']

/-- Along any annihilated extension `p : A' ⟶ A`, `GL_n(p) : GL_n(A') →* GL_n(A)` is surjective. -/
theorem generalLinearGroup_map_surjective {A' A : ArtinLocalAlg O k} (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] :
    Function.Surjective (GeneralLinearGroup.map (n := n) p.hom.left.hom.toRingHom) :=
  generalLinearGroup_map_surjective_of_surjective p ArtinLocalAlg.IsAnnihilatedHom.surjective

section SectionPredicates
variable {ρ₀ : ContinuousResidualRep G n k} {A' A : ArtinLocalAlg O k}

/-- Continuous (locally constant) normalized set-theoretic section `s : G → GL_n(A')` of a
continuous framed lift `ρ : ContFramedLift ρ₀ A` across `p : A' ⟶ A`. -/
def IsContNormalizedGLSection (p : A' ⟶ A) (ρ : ContFramedLift ρ₀ A)
    (s : G → GeneralLinearGroup n A'.obj.left) : Prop :=
  s 1 = 1 ∧ (∀ g : G, GeneralLinearGroup.map p.hom.left.hom.toRingHom (s g) = ρ.hom g) ∧
    IsLocallyConstant s

/-- Unfolding characterization of `IsContNormalizedGLSection`. -/
@[simp, grind =] theorem isContNormalizedGLSection_iff {p : A' ⟶ A} {ρ : ContFramedLift ρ₀ A}
    {s : G → GeneralLinearGroup n A'.obj.left} :
    IsContNormalizedGLSection p ρ s ↔
      s 1 = 1 ∧ (∀ g : G, GeneralLinearGroup.map p.hom.left.hom.toRingHom (s g) = ρ.hom g) ∧
        IsLocallyConstant s := Iff.rfl

/-- Identity normalization `s 1 = 1` of a continuous normalized section. -/
theorem IsContNormalizedGLSection.map_one {p : A' ⟶ A} {ρ : ContFramedLift ρ₀ A}
    {s : G → GeneralLinearGroup n A'.obj.left} (hs : IsContNormalizedGLSection p ρ s) :
    s 1 = 1 := hs.1

/-- Reduction identity `GL_n(p)(s g) = ρ.hom g` of a continuous normalized section. -/
theorem IsContNormalizedGLSection.map_eq {p : A' ⟶ A} {ρ : ContFramedLift ρ₀ A}
    {s : G → GeneralLinearGroup n A'.obj.left} (hs : IsContNormalizedGLSection p ρ s) (g : G) :
    GeneralLinearGroup.map p.hom.left.hom.toRingHom (s g) = ρ.hom g := hs.2.1 g

/-- Local constancy of a continuous normalized section `s : G → GL_n(A')`. -/
theorem IsContNormalizedGLSection.isLocallyConstant {p : A' ⟶ A} {ρ : ContFramedLift ρ₀ A}
    {s : G → GeneralLinearGroup n A'.obj.left} (hs : IsContNormalizedGLSection p ρ s) :
    IsLocallyConstant s := hs.2.2

/-- Every continuous normalized section `s` of `ρ` reduces modulo `𝔪_{A'}` to `ρ₀.hom`. -/
theorem IsContNormalizedGLSection.map_augmentation {p : A' ⟶ A} {ρ : ContFramedLift ρ₀ A}
    {s : G → GeneralLinearGroup n A'.obj.left} (hs : IsContNormalizedGLSection p ρ s) (g : G) :
    GeneralLinearGroup.map (A'.augmentation : A'.obj.left →+* k) (s g) = ρ₀.hom g := by
  have hcomp : (A.augmentation : A.obj.left →+* k).comp p.hom.left.hom.toRingHom =
      (A'.augmentation : A'.obj.left →+* k) :=
    RingHom.ext fun x ↦ ArtinLocalAlg.augmentation_hom_apply p x
  rw [← hcomp, GeneralLinearGroup.map_comp, MonoidHom.comp_apply, hs.map_eq g,
    ρ.map_augmentation_hom g]

/-- Equivalence between `IsContNormalizedGLSection p ρ s` and topological continuity of `s` into
`GL_n(A')` equipped with `(maximalIdeal A'.obj.left).adicTopology`. -/
theorem isContNormalizedGLSection_iff_continuous_adicTopology (p : A' ⟶ A) (ρ : ContFramedLift ρ₀ A)
    (s : G → GeneralLinearGroup n A'.obj.left) :
    IsContNormalizedGLSection p ρ s ↔
      s 1 = 1 ∧ (∀ g : G, GeneralLinearGroup.map p.hom.left.hom.toRingHom (s g) = ρ.hom g) ∧
        (let _ : TopologicalSpace A'.obj.left := (maximalIdeal A'.obj.left).adicTopology
         Continuous s) := by
  let _ : TopologicalSpace A'.obj.left := (maximalIdeal A'.obj.left).adicTopology
  have : DiscreteTopology A'.obj.left := discreteTopology_maximalIdeal_adicTopology A'
  have : DiscreteTopology (GeneralLinearGroup n A'.obj.left) := inferInstance
  rw [isContNormalizedGLSection_iff, IsLocallyConstant.iff_continuous]

/-- Any continuous framed lift `ρ' : ContFramedLift ρ₀ A'` defines a continuous normalized section
of `ContFramedLift.map p ρ'`. -/
theorem IsContNormalizedGLSection.of_lift [IsTopologicalGroup G] (p : A' ⟶ A)
    (ρ' : ContFramedLift ρ₀ A') :
    IsContNormalizedGLSection p (ContFramedLift.map p ρ') ρ'.hom :=
  ⟨ρ'.hom.map_one, fun g ↦ (ContFramedLift.map_hom_apply p ρ' g).symm,
    (isLocallyConstant_monoidHom_iff_isOpen_ker ρ'.hom).mpr ρ'.isOpen_ker⟩

/-- Pushing a continuous normalized section `s` forward along a commutative square
`φ' ≫ q = p ≫ φ` yields a continuous normalized section of `ContFramedLift.map φ ρ`. -/
theorem IsContNormalizedGLSection.comp_hom [IsTopologicalGroup G] {B' B : ArtinLocalAlg O k}
    {p : A' ⟶ A} {q : B' ⟶ B} (φ' : A' ⟶ B') (φ : A ⟶ B) (hcomm : φ' ≫ q = p ≫ φ)
    {ρ : ContFramedLift ρ₀ A} {s : G → GeneralLinearGroup n A'.obj.left}
    (hs : IsContNormalizedGLSection p ρ s) :
    IsContNormalizedGLSection q (ContFramedLift.map φ ρ)
      (fun g ↦ GeneralLinearGroup.map φ'.hom.left.hom.toRingHom (s g)) := by
  refine ⟨(congrArg (GeneralLinearGroup.map φ'.hom.left.hom.toRingHom) hs.map_one).trans
      (GeneralLinearGroup.map φ'.hom.left.hom.toRingHom).map_one, fun g ↦ ?_,
    hs.isLocallyConstant.comp (fun u ↦ GeneralLinearGroup.map φ'.hom.left.hom.toRingHom u)⟩
  have hring : q.hom.left.hom.toRingHom.comp φ'.hom.left.hom.toRingHom =
      φ.hom.left.hom.toRingHom.comp p.hom.left.hom.toRingHom :=
    RingHom.ext fun x ↦ congrArg (fun ψ ↦ ψ.hom.left.hom x) hcomm
  rw [← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp, hring, GeneralLinearGroup.map_comp,
    MonoidHom.comp_apply, hs.map_eq g, ContFramedLift.map_hom_apply]

/-- Conjugating a continuous normalized section `s` of `ρ` by `u' : kerAugmentationGL n A'` yields
a continuous normalized section of `mapKerAugmentationGL p u' • ρ`. -/
theorem IsContNormalizedGLSection.conj (p : A' ⟶ A) (u' : GaloisDeformation.kerAugmentationGL n A')
    {ρ : ContFramedLift ρ₀ A} {s : G → GeneralLinearGroup n A'.obj.left}
    (hs : IsContNormalizedGLSection p ρ s) :
    IsContNormalizedGLSection p (GaloisDeformation.mapKerAugmentationGL p u' • ρ)
      (fun g ↦ u'.1 * s g * u'.1⁻¹) :=
  ⟨by dsimp only
      rw [hs.1, mul_one, mul_inv_cancel],
   fun g ↦ by
     rw [map_mul, map_mul, map_inv, hs.map_eq g, ContFramedLift.smul_hom_apply,
       GaloisDeformation.coe_mapKerAugmentationGL_apply],
   hs.isLocallyConstant.comp (fun v ↦ u'.1 * v * u'.1⁻¹)⟩

/-- **Existence of Continuous Normalized Sections** (Mazur 1989, §1.6, Böckle 2013, Prop. 1.5):
along any surjective morphism `p : A' ⟶ A` in `ArtinLocalAlg O k`, every `ρ : ContFramedLift ρ₀ A`
admits a continuous normalized set-theoretic section `s : G → GL_n(A')`. -/
theorem exists_isContNormalizedGLSection_of_surjective [IsTopologicalGroup G] (p : A' ⟶ A)
    (hp : Function.Surjective p.hom.left.hom) (ρ : ContFramedLift ρ₀ A) :
    ∃ s : G → GeneralLinearGroup n A'.obj.left, IsContNormalizedGLSection p ρ s := by
  classical
  have hsurj : Function.Surjective (GeneralLinearGroup.map (n := n) p.hom.left.hom.toRingHom) :=
    generalLinearGroup_map_surjective_of_surjective (n := n) p hp
  let σ : GeneralLinearGroup n A.obj.left → GeneralLinearGroup n A'.obj.left :=
    fun u ↦ if u = 1 then 1 else (hsurj u).choose
  refine ⟨fun g ↦ σ (ρ.hom g), by simp [σ], fun g ↦ ?_,
    ((isLocallyConstant_monoidHom_iff_isOpen_ker ρ.hom).mpr ρ.isOpen_ker).comp σ⟩
  dsimp only [σ]
  split_ifs with hg
  · rw [hg, map_one]
  · exact (hsurj (ρ.hom g)).choose_spec

/-- Along any annihilated extension `p : A' ⟶ A` in `ArtinLocalAlg O k`, every continuous framed
lift `ρ : ContFramedLift ρ₀ A` admits a continuous normalized section `s : G → GL_n(A')`. -/
theorem exists_isContNormalizedGLSection [IsTopologicalGroup G] (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] (ρ : ContFramedLift ρ₀ A) :
    ∃ s : G → GeneralLinearGroup n A'.obj.left, IsContNormalizedGLSection p ρ s :=
  exists_isContNormalizedGLSection_of_surjective p ArtinLocalAlg.IsAnnihilatedHom.surjective ρ

end SectionPredicates
end NormalizedSections

/-! ### 2. Adjoint Tensor-Matrix Kernel Bridge and Continuous $2$-Cocycle Defect -/

section AdjointTensorBridge
variable {k : Type v} [Field k] {G : Type uG} [Group G] {n : Type un} [Fintype n] [DecidableEq n]

/-- Canonical basis-free `k`-linear isomorphism `AdjointModule ρ₀ ⊗[k] I ≃ₗ[k] Matrix n n I`
sending `X ⊗ₜ y` to `(i, j) ↦ X_{ij} • y`. -/
def adjointTensorEquivMatrix (ρ₀ : G →* GeneralLinearGroup n k) (I : Type*) [AddCommGroup I]
    [Module k I] : GaloisDeformation.AdjointModule ρ₀ ⊗[k] I ≃ₗ[k] Matrix n n I :=
  let toMat : GaloisDeformation.AdjointModule ρ₀ ⊗[k] I →ₗ[k] Matrix n n I :=
    TensorProduct.lift
      { toFun := fun X ↦
          { toFun := fun y ↦ Matrix.of fun i j ↦ X.toMatrix i j • y
            map_add' := fun y₁ y₂ ↦ Matrix.ext fun i j ↦ smul_add (X.toMatrix i j) y₁ y₂
            map_smul' := fun c y ↦ Matrix.ext fun i j ↦ smul_comm (X.toMatrix i j) c y }
        map_add' := fun X₁ X₂ ↦ LinearMap.ext fun y ↦
          Matrix.ext fun i j ↦ add_smul (X₁.toMatrix i j) (X₂.toMatrix i j) y
        map_smul' := fun c X ↦ LinearMap.ext fun y ↦
          Matrix.ext fun i j ↦ mul_smul c (X.toMatrix i j) y }
  let ofMat : Matrix n n I →ₗ[k] GaloisDeformation.AdjointModule ρ₀ ⊗[k] I :=
    { toFun := fun Y ↦ ∑ i : n, ∑ j : n,
        GaloisDeformation.AdjointModule.ofMatrix (Matrix.single i j (1 : k)) ⊗ₜ[k] Y i j
      map_add' := fun _ _ ↦ by simp_rw [Matrix.add_apply, TensorProduct.tmul_add,
        Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.smul_apply, TensorProduct.tmul_smul] }
  LinearEquiv.ofLinearMap toMat ofMat
    (LinearMap.ext fun Y ↦ Matrix.ext fun r s ↦ by
      change toMat (∑ i : n, ∑ j : n,
        GaloisDeformation.AdjointModule.ofMatrix (Matrix.single i j (1 : k)) ⊗ₜ[k] Y i j) r s =
        Y r s
      rw [map_sum]
      simp_rw [map_sum]
      rw [Matrix.sum_apply]
      simp_rw [Matrix.sum_apply]
      have htmul (i j : n) :
          toMat (GaloisDeformation.AdjointModule.ofMatrix (Matrix.single i j (1 : k)) ⊗ₜ[k]
            Y i j) r s = Matrix.single i j (1 : k) r s • Y i j := rfl
      simp_rw [htmul]
      rw [Finset.sum_eq_single r
        (fun i _ hir ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.single, hir])
        (fun hr ↦ False.elim (hr (Finset.mem_univ r)))]
      rw [Finset.sum_eq_single s (fun j _ hjs ↦ by simp [Matrix.single, hjs])
        (fun hs ↦ False.elim (hs (Finset.mem_univ s)))]
      simp [Matrix.single])
    (TensorProduct.ext' fun X y ↦ by
      change (∑ i : n, ∑ j : n,
        GaloisDeformation.AdjointModule.ofMatrix (Matrix.single i j (1 : k)) ⊗ₜ[k]
          (X.toMatrix i j • y)) = X ⊗ₜ[k] y
      have hterm : (∑ i : n, ∑ j : n,
            GaloisDeformation.AdjointModule.ofMatrix (ρ₀ := ρ₀) (Matrix.single i j (1 : k)) ⊗ₜ[k]
              (X.toMatrix i j • y)) =
          (∑ i : n, ∑ j : n, X.toMatrix i j •
            GaloisDeformation.AdjointModule.ofMatrix (ρ₀ := ρ₀)
              (Matrix.single i j (1 : k))) ⊗ₜ[k] y := by
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun j _ ↦ TensorProduct.tmul_smul (X.toMatrix i j) _ y
      rw [hterm]
      refine congrArg (· ⊗ₜ[k] y) (GaloisDeformation.AdjointModule.ext ?_)
      let toMatLin : GaloisDeformation.AdjointModule ρ₀ →ₗ[k] Matrix n n k :=
        { toFun := fun z ↦ z.toMatrix, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hsingle (i j : n) : X.toMatrix i j • Matrix.single i j (1 : k) =
          Matrix.single i j (X.toMatrix i j) := Matrix.ext fun r s ↦ by simp [Matrix.single]
      have hsum_mat : toMatLin (∑ i : n, ∑ j : n, X.toMatrix i j •
            GaloisDeformation.AdjointModule.ofMatrix (ρ₀ := ρ₀) (Matrix.single i j (1 : k))) =
          ∑ i : n, ∑ j : n, Matrix.single i j (X.toMatrix i j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ (map_smul toMatLin _ _).trans (hsingle i j)
      exact hsum_mat.trans (Matrix.matrix_eq_sum_single X.toMatrix).symm)

/-- Entrywise evaluation of `adjointTensorEquivMatrix` on a pure tensor `X ⊗ₜ y`. -/
@[simp] theorem adjointTensorEquivMatrix_tmul_apply (ρ₀ : G →* GeneralLinearGroup n k)
    {I : Type*} [AddCommGroup I] [Module k I] (X : GaloisDeformation.AdjointModule ρ₀) (y : I)
    (i j : n) : adjointTensorEquivMatrix ρ₀ I (X ⊗ₜ[k] y) i j = X.toMatrix i j • y := rfl

/-- Inverse formula for `adjointTensorEquivMatrix` as a sum over matrix units. -/
theorem adjointTensorEquivMatrix_symm_apply (ρ₀ : G →* GeneralLinearGroup n k)
    {I : Type*} [AddCommGroup I] [Module k I] (Y : Matrix n n I) :
    (adjointTensorEquivMatrix ρ₀ I).symm Y = ∑ i : n, ∑ j : n,
      GaloisDeformation.AdjointModule.ofMatrix (Matrix.single i j (1 : k)) ⊗ₜ[k] Y i j := rfl

/-- Naturality of `adjointTensorEquivMatrix` under `ψ : I →ₗ[k] J`. -/
@[simp] theorem adjointTensorEquivMatrix_lTensor_apply (ρ₀ : G →* GeneralLinearGroup n k)
    {I J : Type*} [AddCommGroup I] [Module k I] [AddCommGroup J] [Module k J] (ψ : I →ₗ[k] J)
    (w : GaloisDeformation.AdjointModule ρ₀ ⊗[k] I) (i j : n) :
    adjointTensorEquivMatrix ρ₀ J
        (LinearMap.lTensor (GaloisDeformation.AdjointModule ρ₀) ψ w) i j =
      ψ (adjointTensorEquivMatrix ρ₀ I w i j) :=
  TensorProduct.inductionOn w (fun X y ↦ (ψ.map_smul (X.toMatrix i j) y).symm)
    (fun _ _ hu hv ↦ by
      rw [map_add, map_add, Matrix.add_apply, map_add, Matrix.add_apply, map_add, hu, hv])

end AdjointTensorBridge

section CongruenceKernelCocycle
variable {O : Type u} [CommRing O] {k : Type v} [Field k] [Algebra O k]
  {G : Type uG} [Group G] [TopologicalSpace G] {n : Type un} [Fintype n] [DecidableEq n]
  {ρ₀ : ContinuousResidualRep G n k} {A' A : ArtinLocalAlg O k}

/-- Matrix in `M_n(A')` with entries in `ker(p)` corresponding to
`w : AdjointModule ρ₀.hom ⊗[k] AnnihilatedKer p`. -/
noncomputable def annihilatedTensorMatrix (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (w : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    Matrix n n A'.obj.left :=
  Matrix.of fun i j ↦ (adjointTensorEquivMatrix ρ₀.hom (ArtinLocalAlg.AnnihilatedKer p) w i j).val

/-- Entrywise evaluation of `annihilatedTensorMatrix`. -/
@[simp] theorem annihilatedTensorMatrix_apply (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (w : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) (i j : n) :
    annihilatedTensorMatrix p w i j =
      (adjointTensorEquivMatrix ρ₀.hom (ArtinLocalAlg.AnnihilatedKer p) w i j).val := rfl

private theorem annihilatedTensorMatrix_zero (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p] :
    annihilatedTensorMatrix (ρ₀ := ρ₀) p 0 = 0 := Matrix.ext fun _ _ ↦ by simp

private theorem annihilatedTensorMatrix_add (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (w₁ w₂ : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    annihilatedTensorMatrix p (w₁ + w₂) =
      annihilatedTensorMatrix p w₁ + annihilatedTensorMatrix p w₂ := Matrix.ext fun _ _ ↦ by simp

private theorem annihilatedTensorMatrix_neg (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (w : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    annihilatedTensorMatrix p (-w) = -annihilatedTensorMatrix p w := Matrix.ext fun _ _ ↦ by simp

private theorem annihilatedTensorMatrix_mem_ker (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (w : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) (i j : n) :
    annihilatedTensorMatrix p w i j ∈ RingHom.ker p.hom.left.hom :=
  (adjointTensorEquivMatrix ρ₀.hom (ArtinLocalAlg.AnnihilatedKer p) w i j).property

private theorem annihilatedTensorMatrix_mul_self (p : A' ⟶ A)
    [hp : ArtinLocalAlg.IsAnnihilatedHom p]
    (w₁ w₂ : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    annihilatedTensorMatrix p w₁ * annihilatedTensorMatrix p w₂ = 0 :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun l _ ↦ Ideal.mem_bot.mp <| hp.maximalIdeal_mul_ker ▸
      Ideal.mul_mem_mul (ArtinLocalAlg.ker_hom_le_maximalIdeal p
        (annihilatedTensorMatrix_mem_ker p w₁ i l)) (annihilatedTensorMatrix_mem_ker p w₂ l j)

/-- Exponential parameterization `I_n + Y ∈ GL_n(A')` (with explicit inverse `I_n - Y`) attached
to `w : AdjointModule ρ₀.hom ⊗[k] AnnihilatedKer p` along an annihilated extension `p : A' ⟶ A`. -/
noncomputable def oneAddAdjointTensor (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (w : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    GeneralLinearGroup n A'.obj.left where
  val := 1 + annihilatedTensorMatrix p w
  inv := 1 - annihilatedTensorMatrix p w
  val_inv := by
    have hsq := annihilatedTensorMatrix_mul_self p w w
    calc (1 + annihilatedTensorMatrix p w) * (1 - annihilatedTensorMatrix p w)
        = 1 - annihilatedTensorMatrix p w + annihilatedTensorMatrix p w -
            annihilatedTensorMatrix p w * annihilatedTensorMatrix p w := by noncomm_ring
      _ = 1 := by rw [hsq, sub_add_cancel, sub_zero]
  inv_val := by
    have hsq := annihilatedTensorMatrix_mul_self p w w
    calc (1 - annihilatedTensorMatrix p w) * (1 + annihilatedTensorMatrix p w)
        = 1 + annihilatedTensorMatrix p w - annihilatedTensorMatrix p w -
            annihilatedTensorMatrix p w * annihilatedTensorMatrix p w := by noncomm_ring
      _ = 1 := by rw [hsq, add_sub_cancel_right, sub_zero]

/-- Underlying matrix of `oneAddAdjointTensor p w`. -/
@[scoped simp] theorem val_oneAddAdjointTensor (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (w : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    ((oneAddAdjointTensor p w : GeneralLinearGroup n A'.obj.left) : Matrix n n A'.obj.left) =
      1 + annihilatedTensorMatrix p w := rfl

/-- Underlying matrix of `(oneAddAdjointTensor p w)⁻¹`. -/
@[scoped simp] theorem val_inv_oneAddAdjointTensor (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (w : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    ((↑(oneAddAdjointTensor p w)⁻¹ : GeneralLinearGroup n A'.obj.left) : Matrix n n A'.obj.left) =
      1 - annihilatedTensorMatrix p w := rfl

/-- Entrywise formula for `oneAddAdjointTensor p w`. -/
@[grind =] theorem oneAddAdjointTensor_apply (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (w : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) (i j : n) :
    (oneAddAdjointTensor p w : Matrix n n A'.obj.left) i j = (1 : Matrix n n A'.obj.left) i j +
      (adjointTensorEquivMatrix ρ₀.hom (ArtinLocalAlg.AnnihilatedKer p) w i j).val := rfl

/-- `oneAddAdjointTensor p` maps `0` to `1 ∈ GL_n(A')`. -/
@[simp, grind =] theorem oneAddAdjointTensor_zero (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p] :
    oneAddAdjointTensor (ρ₀ := ρ₀) p 0 = 1 := by
  apply Units.ext
  rw [val_oneAddAdjointTensor, annihilatedTensorMatrix_zero, add_zero, Units.val_one]

/-- `oneAddAdjointTensor p` sends addition in `AdjointModule ρ₀.hom ⊗[k] AnnihilatedKer p` to
multiplication in `GL_n(A')`. -/
@[simp, grind =] theorem oneAddAdjointTensor_add (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (w₁ w₂ : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    oneAddAdjointTensor p (w₁ + w₂) = oneAddAdjointTensor p w₁ * oneAddAdjointTensor p w₂ := by
  apply Units.ext
  have hsq := annihilatedTensorMatrix_mul_self p w₁ w₂
  rw [val_oneAddAdjointTensor, Units.val_mul, val_oneAddAdjointTensor, val_oneAddAdjointTensor,
    annihilatedTensorMatrix_add]
  calc 1 + (annihilatedTensorMatrix p w₁ + annihilatedTensorMatrix p w₂)
      = 1 + annihilatedTensorMatrix p w₁ + annihilatedTensorMatrix p w₂ +
          annihilatedTensorMatrix p w₁ * annihilatedTensorMatrix p w₂ := by
          rw [hsq, add_zero]
          abel
    _ = (1 + annihilatedTensorMatrix p w₁) * (1 + annihilatedTensorMatrix p w₂) := by noncomm_ring

/-- `oneAddAdjointTensor p` sends negation to group inversion in `GL_n(A')`. -/
@[simp, grind =] theorem oneAddAdjointTensor_neg (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (w : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    oneAddAdjointTensor p (-w) = (oneAddAdjointTensor p w)⁻¹ := by
  apply Units.ext
  rw [val_oneAddAdjointTensor, val_inv_oneAddAdjointTensor, annihilatedTensorMatrix_neg]
  abel

/-- Subtraction identity for `oneAddAdjointTensor p`. -/
theorem oneAddAdjointTensor_sub (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (w₁ w₂ : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    oneAddAdjointTensor p (w₁ - w₂) = oneAddAdjointTensor p w₁ * (oneAddAdjointTensor p w₂)⁻¹ := by
  rw [sub_eq_add_neg, oneAddAdjointTensor_add, oneAddAdjointTensor_neg]

/-- Every element `oneAddAdjointTensor p w` maps to `1` under `GL_n(p)`. -/
@[grind =] theorem map_oneAddAdjointTensor_eq_one (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p]
    (w : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    GeneralLinearGroup.map p.hom.left.hom.toRingHom (oneAddAdjointTensor p w) = 1 := by
  apply Units.ext
  ext i j
  rw [GeneralLinearGroup.map_apply, oneAddAdjointTensor_apply]
  have hker : p.hom.left.hom.toRingHom
      (adjointTensorEquivMatrix ρ₀.hom (ArtinLocalAlg.AnnihilatedKer p) w i j).val = 0 :=
    (adjointTensorEquivMatrix ρ₀.hom (ArtinLocalAlg.AnnihilatedKer p) w i j).property
  simp only [Units.val_one, Matrix.one_apply, map_add, hker, add_zero]
  split_ifs with hij
  · exact map_one p.hom.left.hom.toRingHom
  · exact map_zero p.hom.left.hom.toRingHom

/-- `oneAddAdjointTensor p` is injective. -/
theorem oneAddAdjointTensor_injective (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p] :
    Function.Injective (oneAddAdjointTensor (ρ₀ := ρ₀) p) := by
  intro w₁ w₂ h
  apply (adjointTensorEquivMatrix ρ₀.hom (ArtinLocalAlg.AnnihilatedKer p)).injective
  ext i j : 2
  have hij : (oneAddAdjointTensor p w₁ : Matrix n n A'.obj.left) i j =
      (oneAddAdjointTensor p w₂ : Matrix n n A'.obj.left) i j :=
    congrArg (fun u : GeneralLinearGroup n A'.obj.left ↦ (u : Matrix n n A'.obj.left) i j) h
  rw [oneAddAdjointTensor_apply, oneAddAdjointTensor_apply] at hij
  exact add_left_cancel hij

/-- Equality characterization for `oneAddAdjointTensor p`. -/
@[simp, grind =] theorem oneAddAdjointTensor_inj {p : A' ⟶ A} [ArtinLocalAlg.IsAnnihilatedHom p]
    {w₁ w₂ : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p} :
    oneAddAdjointTensor p w₁ = oneAddAdjointTensor p w₂ ↔ w₁ = w₂ :=
  (oneAddAdjointTensor_injective p).eq_iff

/-- `oneAddAdjointTensor p w = 1` iff `w = 0`. -/
@[simp, grind =] theorem oneAddAdjointTensor_eq_one_iff {p : A' ⟶ A}
    [ArtinLocalAlg.IsAnnihilatedHom p]
    {w : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p} :
    oneAddAdjointTensor p w = 1 ↔ w = 0 := by
  rw [← oneAddAdjointTensor_zero (ρ₀ := ρ₀) p, oneAddAdjointTensor_inj]

private theorem sub_one_mem_ker_of_mem_ker_gl (p : A' ⟶ A) {u : GeneralLinearGroup n A'.obj.left}
    (hu : u ∈ (GeneralLinearGroup.map (n := n) p.hom.left.hom.toRingHom).ker) (i j : n) :
    ((u : Matrix n n A'.obj.left) i j - (1 : Matrix n n A'.obj.left) i j) ∈
      RingHom.ker p.hom.left.hom := by
  rw [RingHom.mem_ker, map_sub, sub_eq_zero]
  have hij := congrArg (fun v : GeneralLinearGroup n A.obj.left ↦
    (v : Matrix n n A.obj.left) i j) (MonoidHom.mem_ker.mp hu)
  rw [GeneralLinearGroup.map_apply] at hij
  refine hij.trans ?_
  simp only [Units.val_one, Matrix.one_apply]
  split_ifs with h
  · exact (map_one p.hom.left.hom).symm
  · exact (map_zero p.hom.left.hom).symm

variable (ρ₀) in
/-- Explicit multiplicative group isomorphism identifying
`Multiplicative (AdjointModule ρ₀.hom ⊗[k] AnnihilatedKer p)` with `ker(GL_n(p))` along any
annihilated extension `p : A' ⟶ A`. -/
noncomputable def kerGLAnnihilatedMulEquiv (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p] :
    Multiplicative (GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) ≃*
      (GeneralLinearGroup.map (n := n) p.hom.left.hom.toRingHom).ker where
  toFun x := ⟨oneAddAdjointTensor p (Multiplicative.toAdd x),
    MonoidHom.mem_ker.mpr (map_oneAddAdjointTensor_eq_one p (Multiplicative.toAdd x))⟩
  invFun u := Multiplicative.ofAdd <|
    (adjointTensorEquivMatrix ρ₀.hom (ArtinLocalAlg.AnnihilatedKer p)).symm
      (Matrix.of fun i j ↦ ⟨(u.1 : Matrix n n A'.obj.left) i j - (1 : Matrix n n A'.obj.left) i j,
        by exact sub_one_mem_ker_of_mem_ker_gl p u.2 i j⟩)
  left_inv x := by
    apply Multiplicative.toAdd.injective
    dsimp only
    rw [toAdd_ofAdd]
    apply (adjointTensorEquivMatrix ρ₀.hom (ArtinLocalAlg.AnnihilatedKer p)).injective
    rw [LinearEquiv.apply_symm_apply]
    ext i j : 2
    simp [Matrix.of_apply, oneAddAdjointTensor_apply]
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    dsimp only
    rw [oneAddAdjointTensor_apply, toAdd_ofAdd, LinearEquiv.apply_symm_apply, Matrix.of_apply]
    exact add_sub_cancel ((1 : Matrix n n A'.obj.left) i j) ((u.1 : Matrix n n A'.obj.left) i j)
  map_mul' x y :=
    Subtype.ext (oneAddAdjointTensor_add p (Multiplicative.toAdd x) (Multiplicative.toAdd y))

/-- Applying `oneAddAdjointTensor p` to `(kerGLAnnihilatedMulEquiv ρ₀ p).symm u` recovers `u.1`. -/
@[grind =] theorem oneAddAdjointTensor_kerGLAnnihilatedMulEquiv_symm (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p]
    (u : (GeneralLinearGroup.map (n := n) p.hom.left.hom.toRingHom).ker) :
    oneAddAdjointTensor p (Multiplicative.toAdd ((kerGLAnnihilatedMulEquiv ρ₀ p).symm u)) = u.1 :=
  congrArg Subtype.val ((kerGLAnnihilatedMulEquiv ρ₀ p).apply_symm_apply u)

/-- **Conjugation Equivariance of `oneAddAdjointTensor`**: if `u' ∈ GL_n(A')` reduces modulo
`𝔪_{A'}` to `ρ₀.hom g`, then `u' * oneAddAdjointTensor p w * u'⁻¹ = oneAddAdjointTensor p (g • w)`.
-/
theorem conj_oneAddAdjointTensor_of_map_augmentation (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    {g : G} {u' : GeneralLinearGroup n A'.obj.left}
    (hu' : GeneralLinearGroup.map (A'.augmentation : A'.obj.left →+* k) u' = ρ₀.hom g)
    (w : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    u' * oneAddAdjointTensor p w * u'⁻¹ = oneAddAdjointTensor p (g • w) := by
  apply Units.ext
  have hmul : (u' : Matrix n n A'.obj.left) * annihilatedTensorMatrix p w *
      (↑u'⁻¹ : Matrix n n A'.obj.left) = annihilatedTensorMatrix p (g • w) := by
    refine TensorProduct.inductionOn w (fun X y ↦ ?_) (fun _ _ hw₁ hw₂ ↦ ?_)
    · ext i j
      let xLift : Matrix n n A'.obj.left :=
        Matrix.of fun s r ↦ (A'.augmentation_surjective (X.toMatrix s r)).choose
      have hxLift (s r : n) : A'.augmentation (xLift s r) = X.toMatrix s r :=
        (A'.augmentation_surjective (X.toMatrix s r)).choose_spec
      have hmat (s r : n) : annihilatedTensorMatrix p (X ⊗ₜ[k] y) s r = xLift s r * y.val :=
        ArtinLocalAlg.AnnihilatedKer.smul_val_of_augmentation p (hxLift s r) y
      have hLHS : ((u' : Matrix n n A'.obj.left) * annihilatedTensorMatrix p (X ⊗ₜ[k] y) *
          (↑u'⁻¹ : Matrix n n A'.obj.left)) i j =
          (∑ r : n, ∑ s : n, (u' : Matrix n n A'.obj.left) i s * xLift s r *
            (↑u'⁻¹ : Matrix n n A'.obj.left) r j) * y.val := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hmat s r]
        ring
      have hinv : GeneralLinearGroup.map (A'.augmentation : A'.obj.left →+* k) u'⁻¹ =
          (ρ₀.hom g)⁻¹ := by rw [map_inv, hu']
      have hu'_entry (a b : n) : A'.augmentation ((u' : Matrix n n A'.obj.left) a b) =
          (ρ₀.hom g : Matrix n n k) a b :=
        congrArg (fun v : GeneralLinearGroup n k ↦ (v : Matrix n n k) a b) hu'
      have hu'inv_entry (a b : n) : A'.augmentation ((↑u'⁻¹ : Matrix n n A'.obj.left) a b) =
          (↑(ρ₀.hom g)⁻¹ : Matrix n n k) a b :=
        congrArg (fun v : GeneralLinearGroup n k ↦ (v : Matrix n n k) a b) hinv
      have haug_sum : A'.augmentation (∑ r : n, ∑ s : n, (u' : Matrix n n A'.obj.left) i s *
            xLift s r * (↑u'⁻¹ : Matrix n n A'.obj.left) r j) = (g • X).toMatrix i j := by
        rw [map_sum]
        simp_rw [map_sum, map_mul, hu'_entry, hxLift, hu'inv_entry]
        rw [GaloisDeformation.AdjointModule.smul_toMatrix, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
      rw [hLHS]
      exact (ArtinLocalAlg.AnnihilatedKer.smul_val_of_augmentation p haug_sum y).symm
    · rw [smul_add, annihilatedTensorMatrix_add, annihilatedTensorMatrix_add, Matrix.mul_add,
        Matrix.add_mul, hw₁, hw₂]
  rw [Units.val_mul, Units.val_mul, val_oneAddAdjointTensor, val_oneAddAdjointTensor]
  calc (u' : Matrix n n A'.obj.left) * (1 + annihilatedTensorMatrix p w) *
        (↑u'⁻¹ : Matrix n n A'.obj.left)
      = (u' : Matrix n n A'.obj.left) * (↑u'⁻¹ : Matrix n n A'.obj.left) +
          (u' : Matrix n n A'.obj.left) * annihilatedTensorMatrix p w *
            (↑u'⁻¹ : Matrix n n A'.obj.left) := by noncomm_ring
    _ = 1 + annihilatedTensorMatrix p (g • w) := by rw [Units.mul_inv, hmul]

/-- Conjugating `oneAddAdjointTensor p w` by `s g` for any continuous normalized section `s`
applies the adjoint action `g • w`. -/
theorem conj_oneAddAdjointTensor_of_section (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    {ρ : ContFramedLift ρ₀ A} {s : G → GeneralLinearGroup n A'.obj.left}
    (hs : IsContNormalizedGLSection p ρ s) (g : G)
    (w : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    s g * oneAddAdjointTensor p w * (s g)⁻¹ = oneAddAdjointTensor p (g • w) :=
  conj_oneAddAdjointTensor_of_map_augmentation p (hs.map_augmentation g) w

/-- Semidirect multiplication identity for `oneAddAdjointTensor` and a normalized section `s`. -/
theorem oneAddAdjointTensor_mul_section_mul (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    {ρ : ContFramedLift ρ₀ A} {s : G → GeneralLinearGroup n A'.obj.left}
    (hs : IsContNormalizedGLSection p ρ s) (g : G)
    (w₁ w₂ : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p)
    (v : GeneralLinearGroup n A'.obj.left) :
    (oneAddAdjointTensor p w₁ * s g) * (oneAddAdjointTensor p w₂ * v) =
      oneAddAdjointTensor p (w₁ + g • w₂) * (s g * v) := by
  calc (oneAddAdjointTensor p w₁ * s g) * (oneAddAdjointTensor p w₂ * v)
      = oneAddAdjointTensor p w₁ * (s g * oneAddAdjointTensor p w₂ * (s g)⁻¹) * (s g * v) := by
          group
    _ = oneAddAdjointTensor p (w₁ + g • w₂) * (s g * v) := by
          rw [conj_oneAddAdjointTensor_of_section p hs g w₂, ← oneAddAdjointTensor_add]

/-- Every congruence element `u' : kerAugmentationGL n A'` acts trivially by conjugation on
`oneAddAdjointTensor p w`. -/
@[scoped simp] theorem conj_oneAddAdjointTensor_kerAugmentationGL (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] (u' : GaloisDeformation.kerAugmentationGL n A')
    (w : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    u'.1 * oneAddAdjointTensor p w * u'.1⁻¹ = oneAddAdjointTensor p w := by
  have hu' : GeneralLinearGroup.map (A'.augmentation : A'.obj.left →+* k) u'.1 = ρ₀.hom 1 := by
    rw [ρ₀.hom.map_one]
    exact GaloisDeformation.mem_kerAugmentationGL_iff_map.mp u'.2
  exact (conj_oneAddAdjointTensor_of_map_augmentation p hu' w).trans
    (congrArg (oneAddAdjointTensor p) (one_smul G w))

/-- Functoriality of `oneAddAdjointTensor` along a commutative square `φ' ≫ q = p ≫ φ` between
annihilated extensions. -/
theorem map_oneAddAdjointTensor_naturality {B' B : ArtinLocalAlg O k} (p : A' ⟶ A) (q : B' ⟶ B)
    [ArtinLocalAlg.IsAnnihilatedHom p] [ArtinLocalAlg.IsAnnihilatedHom q]
    (φ' : A' ⟶ B') (φ : A ⟶ B) (hcomm : φ' ≫ q = p ≫ φ)
    (w : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    GeneralLinearGroup.map φ'.hom.left.hom.toRingHom (oneAddAdjointTensor p w) =
      oneAddAdjointTensor q (LinearMap.lTensor (GaloisDeformation.AdjointModule ρ₀.hom)
        (ArtinLocalAlg.annihilatedKerMap p q φ' φ hcomm) w) := by
  apply Units.ext
  ext i j
  rw [GeneralLinearGroup.map_apply, oneAddAdjointTensor_apply, map_add, oneAddAdjointTensor_apply,
    adjointTensorEquivMatrix_lTensor_apply, ArtinLocalAlg.annihilatedKerMap_apply_val]
  refine congrArg (· + _) ?_
  simp only [Matrix.one_apply]
  split_ifs with h
  · exact map_one φ'.hom.left.hom
  · exact map_zero φ'.hom.left.hom

private theorem mul_inv_mem_ker_gl_of_map_eq (p : A' ⟶ A) {u v : GeneralLinearGroup n A'.obj.left}
    (h : GeneralLinearGroup.map p.hom.left.hom.toRingHom u =
      GeneralLinearGroup.map p.hom.left.hom.toRingHom v) :
    u * v⁻¹ ∈ (GeneralLinearGroup.map (n := n) p.hom.left.hom.toRingHom).ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]

/-- **Continuous $2$-Cocycle Defect of a Normalized Section** (Mazur 1989, §1.6, Böckle 2013,
Prop. 1.5): for any continuous normalized section `s` of `ρ : ContFramedLift ρ₀ A` along an
annihilated extension `p : A' ⟶ A`, the defect `s(g) s(h) s(gh)⁻¹ = I_n + c_s(g, h)` defines an
element of `ContZ2 k G (AdjointModule ρ₀.hom ⊗[k] AnnihilatedKer p)`. -/
noncomputable def contSectionCocycle [IsTopologicalGroup G] (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] {ρ : ContFramedLift ρ₀ A}
    {s : G → GeneralLinearGroup n A'.obj.left} (hs : IsContNormalizedGLSection p ρ s) :
    ContZ2 k G (GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :=
  ⟨fun q ↦ Multiplicative.toAdd ((kerGLAnnihilatedMulEquiv ρ₀ p).symm
      ⟨s q.1 * s q.2 * (s (q.1 * q.2))⁻¹, by
        exact mul_inv_mem_ker_gl_of_map_eq p
          (by rw [map_mul, hs.map_eq, hs.map_eq, hs.map_eq, map_mul])⟩),
    by
      have hmem (q : G × G) : s q.1 * s q.2 * (s (q.1 * q.2))⁻¹ ∈
          (GeneralLinearGroup.map (n := n) p.hom.left.hom.toRingHom).ker :=
        mul_inv_mem_ker_gl_of_map_eq p (by rw [map_mul, hs.map_eq, hs.map_eq, hs.map_eq, map_mul])
      have hs1 : IsLocallyConstant (fun q : G × G ↦ s q.1) :=
        hs.isLocallyConstant.comp_continuous continuous_fst
      have hs2 : IsLocallyConstant (fun q : G × G ↦ s q.2) :=
        hs.isLocallyConstant.comp_continuous continuous_snd
      have hs12 : IsLocallyConstant (fun q : G × G ↦ s (q.1 * q.2)) :=
        hs.isLocallyConstant.comp_continuous (continuous_fst.mul continuous_snd)
      have hprod : IsLocallyConstant (fun q : G × G ↦ s q.1 * s q.2 * (s (q.1 * q.2))⁻¹) :=
        isLocallyConstant_comp₂ (isLocallyConstant_comp₂ hs1 hs2 (· * ·)) hs12 (fun a b ↦ a * b⁻¹)
      refine ⟨(isLocallyConstant_subtype hprod hmem).comp
        (fun u ↦ Multiplicative.toAdd ((kerGLAnnihilatedMulEquiv ρ₀ p).symm u)), fun g h l ↦ ?_⟩
      let c : G × G → GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p :=
        fun q ↦ Multiplicative.toAdd ((kerGLAnnihilatedMulEquiv ρ₀ p).symm ⟨_, hmem q⟩)
      have hc_eq (x y : G) : s x * s y = oneAddAdjointTensor p (c (x, y)) * s (x * y) := by
        rw [oneAddAdjointTensor_kerGLAnnihilatedMulEquiv_symm, inv_mul_cancel_right]
      have hL : (s g * s h) * s l =
          oneAddAdjointTensor p (c (g, h) + c (g * h, l)) * s (g * h * l) := by
        rw [hc_eq g h, mul_assoc, hc_eq (g * h) l, ← mul_assoc, ← oneAddAdjointTensor_add]
      have hR : s g * (s h * s l) =
          oneAddAdjointTensor p (g • c (h, l) + c (g, h * l)) * s (g * h * l) := by
        calc s g * (s h * s l)
            = (oneAddAdjointTensor p 0 * s g) * (oneAddAdjointTensor p (c (h, l)) * s (h * l)) := by
                rw [oneAddAdjointTensor_zero, one_mul, hc_eq h l]
          _ = oneAddAdjointTensor p (0 + g • c (h, l)) * (s g * s (h * l)) :=
                oneAddAdjointTensor_mul_section_mul p hs g 0 (c (h, l)) (s (h * l))
          _ = oneAddAdjointTensor p (g • c (h, l) + c (g, h * l)) * s (g * h * l) := by
                rw [zero_add, hc_eq g (h * l), ← mul_assoc, ← oneAddAdjointTensor_add,
                  mul_assoc g h l]
      have heq : c (g, h) + c (g * h, l) = g • c (h, l) + c (g, h * l) :=
        oneAddAdjointTensor_injective p
          (mul_right_cancel (hL.symm.trans ((mul_assoc (s g) (s h) (s l)).trans hR)))
      change g • c (h, l) - c (g * h, l) + c (g, h * l) - c (g, h) = 0
      calc g • c (h, l) - c (g * h, l) + c (g, h * l) - c (g, h)
          = (g • c (h, l) + c (g, h * l)) - (c (g, h) + c (g * h, l)) := by abel
        _ = 0 := sub_eq_zero.mpr heq.symm⟩

/-- Applying `oneAddAdjointTensor p` to `(contSectionCocycle p hs).1 (g, h)` recovers
`s g * s h * (s (g * h))⁻¹`. -/
@[simp, grind =] theorem oneAddAdjointTensor_contSectionCocycle [IsTopologicalGroup G] (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] {ρ : ContFramedLift ρ₀ A}
    {s : G → GeneralLinearGroup n A'.obj.left} (hs : IsContNormalizedGLSection p ρ s) (g h : G) :
    oneAddAdjointTensor p ((contSectionCocycle p hs).1 (g, h)) = s g * s h * (s (g * h))⁻¹ :=
  oneAddAdjointTensor_kerGLAnnihilatedMulEquiv_symm p _

/-- Multiplicativity defect formula `s g * s h = (I_n + c_s(g, h)) * s (g * h)`. -/
theorem mul_eq_oneAddAdjointTensor_contSectionCocycle [IsTopologicalGroup G] (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] {ρ : ContFramedLift ρ₀ A}
    {s : G → GeneralLinearGroup n A'.obj.left} (hs : IsContNormalizedGLSection p ρ s) (g h : G) :
    s g * s h = oneAddAdjointTensor p ((contSectionCocycle p hs).1 (g, h)) * s (g * h) := by
  rw [oneAddAdjointTensor_contSectionCocycle, inv_mul_cancel_right]

/-- A normalized section has vanishing continuous $2$-cocycle on `(1, g)`. -/
@[scoped simp, grind =] theorem contSectionCocycle_one_left [IsTopologicalGroup G] (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] {ρ : ContFramedLift ρ₀ A}
    {s : G → GeneralLinearGroup n A'.obj.left} (hs : IsContNormalizedGLSection p ρ s) (g : G) :
    (contSectionCocycle p hs).1 (1, g) = 0 :=
  oneAddAdjointTensor_eq_one_iff.mp <| by
    rw [oneAddAdjointTensor_contSectionCocycle, hs.map_one, one_mul, one_mul, mul_inv_cancel]

/-- A normalized section has vanishing continuous $2$-cocycle on `(g, 1)`. -/
@[scoped simp, grind =] theorem contSectionCocycle_one_right [IsTopologicalGroup G] (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] {ρ : ContFramedLift ρ₀ A}
    {s : G → GeneralLinearGroup n A'.obj.left} (hs : IsContNormalizedGLSection p ρ s) (g : G) :
    (contSectionCocycle p hs).1 (g, 1) = 0 :=
  oneAddAdjointTensor_eq_one_iff.mp <| by
    rw [oneAddAdjointTensor_contSectionCocycle, hs.map_one, mul_one, mul_one, mul_inv_cancel]

/-- When `s = ρ'.hom` comes from a genuine homomorphic lift `ρ' : ContFramedLift ρ₀ A'`,
`contSectionCocycle` vanishes identically. -/
@[simp] theorem contSectionCocycle_of_lift [IsTopologicalGroup G] (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] (ρ' : ContFramedLift ρ₀ A') :
    contSectionCocycle p (IsContNormalizedGLSection.of_lift p ρ') = 0 :=
  Subtype.ext <| funext fun ⟨g, h⟩ ↦ oneAddAdjointTensor_eq_one_iff.mp <| by
    rw [oneAddAdjointTensor_contSectionCocycle, ← ρ'.hom.map_mul, mul_inv_cancel]

/-- Continuous $1$-cochain `b ∈ C^1_cont(G, AdjointModule ρ₀.hom ⊗[k] AnnihilatedKer p)` measuring
the ratio `s'(g) s(g)⁻¹ = I_n + b(g)` between two continuous normalized sections. -/
noncomputable def contSectionDiffCochain (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    {ρ : ContFramedLift ρ₀ A} {s s' : G → GeneralLinearGroup n A'.obj.left}
    (hs : IsContNormalizedGLSection p ρ s) (hs' : IsContNormalizedGLSection p ρ s') :
    contOneCochainSubmodule k G
      (GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :=
  ⟨fun g ↦ Multiplicative.toAdd ((kerGLAnnihilatedMulEquiv ρ₀ p).symm ⟨s' g * (s g)⁻¹, by
      exact mul_inv_mem_ker_gl_of_map_eq p ((hs'.map_eq g).trans (hs.map_eq g).symm)⟩),
    by
      have hmem (g : G) :
          s' g * (s g)⁻¹ ∈ (GeneralLinearGroup.map (n := n) p.hom.left.hom.toRingHom).ker :=
        mul_inv_mem_ker_gl_of_map_eq p ((hs'.map_eq g).trans (hs.map_eq g).symm)
      exact (isLocallyConstant_subtype
        (isLocallyConstant_comp₂ hs'.isLocallyConstant hs.isLocallyConstant (fun a b ↦ a * b⁻¹))
        hmem).comp (fun u ↦ Multiplicative.toAdd ((kerGLAnnihilatedMulEquiv ρ₀ p).symm u))⟩

/-- Applying `oneAddAdjointTensor p` to `contSectionDiffCochain p hs hs' g` gives `s' g * (s g)⁻¹`.
-/
@[simp, grind =] theorem oneAddAdjointTensor_contSectionDiffCochain (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] {ρ : ContFramedLift ρ₀ A}
    {s s' : G → GeneralLinearGroup n A'.obj.left} (hs : IsContNormalizedGLSection p ρ s)
    (hs' : IsContNormalizedGLSection p ρ s') (g : G) :
    oneAddAdjointTensor p ((contSectionDiffCochain p hs hs').1 g) = s' g * (s g)⁻¹ :=
  oneAddAdjointTensor_kerGLAnnihilatedMulEquiv_symm p _

/-- Changing the continuous normalized section from `s` to `s'` shifts `contSectionCocycle` by the
continuous $2$-coboundary `contD1LinearMap _ _ _ (contSectionDiffCochain p hs hs')`. -/
theorem contSectionCocycle_sub_eq_contD1 [IsTopologicalGroup G] (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] {ρ : ContFramedLift ρ₀ A}
    {s s' : G → GeneralLinearGroup n A'.obj.left} (hs : IsContNormalizedGLSection p ρ s)
    (hs' : IsContNormalizedGLSection p ρ s') :
    contSectionCocycle p hs' - contSectionCocycle p hs = contD1LinearMap k G
      (GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p)
      (contSectionDiffCochain p hs hs') := by
  apply Subtype.ext
  funext ⟨g, h⟩
  set b := (contSectionDiffCochain p hs hs').1
  set c := (contSectionCocycle p hs).1
  set c' := (contSectionCocycle p hs').1
  have hs'_eq (x : G) : s' x = oneAddAdjointTensor p (b x) * s x := by
    rw [oneAddAdjointTensor_contSectionDiffCochain, inv_mul_cancel_right]
  have h1 : s' g * s' h = oneAddAdjointTensor p (c' (g, h) + b (g * h)) * s (g * h) := by
    rw [mul_eq_oneAddAdjointTensor_contSectionCocycle p hs' g h, hs'_eq (g * h), ← mul_assoc,
      ← oneAddAdjointTensor_add]
  have h2 : s' g * s' h = oneAddAdjointTensor p (b g + g • b h + c (g, h)) * s (g * h) := by
    rw [hs'_eq g, hs'_eq h, oneAddAdjointTensor_mul_section_mul p hs g (b g) (b h) (s h),
      mul_eq_oneAddAdjointTensor_contSectionCocycle p hs g h, ← mul_assoc,
      ← oneAddAdjointTensor_add]
  have heq : c' (g, h) + b (g * h) = b g + g • b h + c (g, h) :=
    oneAddAdjointTensor_injective p (mul_right_cancel (h1.symm.trans h2))
  change c' (g, h) - c (g, h) = g • b h - b (g * h) + b g
  calc c' (g, h) - c (g, h) = (c' (g, h) + b (g * h)) - b (g * h) - c (g, h) := by abel
    _ = (b g + g • b h + c (g, h)) - b (g * h) - c (g, h) := by rw [heq]
    _ = g • b h - b (g * h) + b g := by abel

/-- **Section Independence in `ContH2`**: any two continuous normalized sections of `ρ` define the
same cohomology class in `ContH2 k G (AdjointModule ρ₀.hom ⊗[k] AnnihilatedKer p)`. -/
theorem contH2Mk_contSectionCocycle_eq [IsTopologicalGroup G] (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] {ρ : ContFramedLift ρ₀ A}
    {s s' : G → GeneralLinearGroup n A'.obj.left} (hs : IsContNormalizedGLSection p ρ s)
    (hs' : IsContNormalizedGLSection p ρ s') :
    contH2Mk k G (GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p)
        (contSectionCocycle p hs) =
      contH2Mk k G (GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p)
        (contSectionCocycle p hs') := by
  symm
  rw [contH2Mk_eq_iff, contSectionCocycle_sub_eq_contD1 p hs hs']
  exact LinearMap.mem_range_self _ (contSectionDiffCochain p hs hs')

/-- Conjugating a continuous normalized section `s` by `u' : kerAugmentationGL n A'` leaves
`contSectionCocycle` unchanged on the nose. -/
theorem contSectionCocycle_conj_eq [IsTopologicalGroup G] (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] (u' : GaloisDeformation.kerAugmentationGL n A')
    {ρ : ContFramedLift ρ₀ A} {s : G → GeneralLinearGroup n A'.obj.left}
    (hs : IsContNormalizedGLSection p ρ s) :
    contSectionCocycle p (hs.conj p u') = contSectionCocycle p hs := by
  apply Subtype.ext
  funext ⟨g, h⟩
  apply oneAddAdjointTensor_injective p
  rw [oneAddAdjointTensor_contSectionCocycle,
    ← conj_oneAddAdjointTensor_kerAugmentationGL p u' ((contSectionCocycle p hs).1 (g, h)),
    oneAddAdjointTensor_contSectionCocycle]
  group

/-- Naturality of `contSectionCocycle` along a commutative square `φ' ≫ q = p ≫ φ` between
annihilated extensions. -/
theorem contSectionCocycle_naturality [IsTopologicalGroup G] {B' B : ArtinLocalAlg O k}
    (p : A' ⟶ A) (q : B' ⟶ B) [ArtinLocalAlg.IsAnnihilatedHom p] [ArtinLocalAlg.IsAnnihilatedHom q]
    (φ' : A' ⟶ B') (φ : A ⟶ B) (hcomm : φ' ≫ q = p ≫ φ) {ρ : ContFramedLift ρ₀ A}
    {s : G → GeneralLinearGroup n A'.obj.left} (hs : IsContNormalizedGLSection p ρ s) :
    contSectionCocycle q (hs.comp_hom φ' φ hcomm) =
      contZ2Map (LinearMap.lTensor (GaloisDeformation.AdjointModule ρ₀.hom)
          (ArtinLocalAlg.annihilatedKerMap p q φ' φ hcomm))
        (lTensor_smul_comm (ArtinLocalAlg.annihilatedKerMap p q φ' φ hcomm))
        (contSectionCocycle p hs) := by
  apply Subtype.ext
  funext ⟨g, h⟩
  apply oneAddAdjointTensor_injective q
  rw [oneAddAdjointTensor_contSectionCocycle, coe_contZ2Map_apply,
    ← map_oneAddAdjointTensor_naturality p q φ' φ hcomm, oneAddAdjointTensor_contSectionCocycle,
    map_mul, map_mul, map_inv]

end CongruenceKernelCocycle

/-! ### 3. Complete `ObstructionTheory` for `D^□` and `D`, Compatibility, and Unobstructedness -/

section CompleteObstructionTheories
variable {k : Type v} [Field k] {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {n : Type un} [Fintype n] [DecidableEq n]

section ObstructionMapAPI
variable {O : Type u} [CommRing O] [Algebra O k] {ρ₀ : ContinuousResidualRep G n k}
  {A' A B' B : ArtinLocalAlg O k}

/-- Untensored continuous cohomology obstruction class of `ρ : ContFramedLift ρ₀ A` in
`ContH2 k G (AdjointModule ρ₀.hom ⊗[k] AnnihilatedKer p)`. -/
noncomputable def contFramedObstructionRaw (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (ρ : ContFramedLift ρ₀ A) :
    ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :=
  contH2Mk k G (GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p)
    (contSectionCocycle p (exists_isContNormalizedGLSection p ρ).choose_spec)

/-- Any continuous normalized section `s` of `ρ` computes `contFramedObstructionRaw p ρ`. -/
theorem contFramedObstructionRaw_eq_of_section (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    {ρ : ContFramedLift ρ₀ A} {s : G → GeneralLinearGroup n A'.obj.left}
    (hs : IsContNormalizedGLSection p ρ s) :
    contFramedObstructionRaw p ρ =
      contH2Mk k G (GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p)
        (contSectionCocycle p hs) :=
  contH2Mk_contSectionCocycle_eq p (exists_isContNormalizedGLSection p ρ).choose_spec hs

/-- Tensor-factored continuous obstruction class of `ρ : ContFramedLift ρ₀ A` in
`ContH2 k G (AdjointModule ρ₀.hom) ⊗[k] AnnihilatedKer p` via `contH2TensorEquiv`. -/
noncomputable def contFramedObstruction (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (ρ : ContFramedLift ρ₀ A) :
    ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom) ⊗[k] ArtinLocalAlg.AnnihilatedKer p :=
  contH2TensorEquiv k G (GaloisDeformation.AdjointModule ρ₀.hom) (ArtinLocalAlg.AnnihilatedKer p)
    (contFramedObstructionRaw p ρ)

/-- Any continuous normalized section `s` of `ρ` computes `contFramedObstruction p ρ`. -/
theorem contFramedObstruction_eq_of_section (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    {ρ : ContFramedLift ρ₀ A} {s : G → GeneralLinearGroup n A'.obj.left}
    (hs : IsContNormalizedGLSection p ρ s) :
    contFramedObstruction p ρ = contH2TensorEquiv k G (GaloisDeformation.AdjointModule ρ₀.hom)
      (ArtinLocalAlg.AnnihilatedKer p)
      (contH2Mk k G (GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p)
        (contSectionCocycle p hs)) :=
  congrArg (contH2TensorEquiv k G _ _) (contFramedObstructionRaw_eq_of_section p hs)

/-- **Strict Conjugation Invariance**: conjugating `ρ` by `u : kerAugmentationGL n A` preserves
`contFramedObstruction p ρ`. -/
@[simp] theorem contFramedObstruction_smul (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (u : GaloisDeformation.kerAugmentationGL n A) (ρ : ContFramedLift ρ₀ A) :
    contFramedObstruction p (u • ρ) = contFramedObstruction p ρ := by
  obtain ⟨u', rfl⟩ := GaloisDeformation.mapKerAugmentationGL_surjective_of_surjective (n := n) p
    ArtinLocalAlg.IsAnnihilatedHom.surjective u
  obtain ⟨s, hs⟩ := exists_isContNormalizedGLSection p ρ
  rw [contFramedObstruction_eq_of_section p (hs.conj p u'),
    contFramedObstruction_eq_of_section p hs, contSectionCocycle_conj_eq p u' hs]

/-- Strictly equivalent continuous framed lifts have identical obstruction classes. -/
theorem contFramedObstruction_eq_of_areContStrictlyEquivalent (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] {ρ₁ ρ₂ : ContFramedLift ρ₀ A}
    (h : AreContStrictlyEquivalent ρ₁ ρ₂) :
    contFramedObstruction p ρ₁ = contFramedObstruction p ρ₂ := by
  obtain ⟨u, rfl⟩ := areContStrictlyEquivalent_iff.mp h
  exact (contFramedObstruction_smul p u ρ₁).symm

/-- **Base-Change Naturality of `contFramedObstruction`** along commutative squares
`φ' ≫ q = p ≫ φ` between annihilated extensions. -/
theorem contFramedObstruction_naturality (p : A' ⟶ A) (q : B' ⟶ B)
    [ArtinLocalAlg.IsAnnihilatedHom p] [ArtinLocalAlg.IsAnnihilatedHom q]
    (φ' : A' ⟶ B') (φ : A ⟶ B) (hcomm : φ' ≫ q = p ≫ φ) (ρ : ContFramedLift ρ₀ A) :
    contFramedObstruction q (ContFramedLift.map φ ρ) =
      LinearMap.lTensor (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))
        (ArtinLocalAlg.annihilatedKerMap p q φ' φ hcomm) (contFramedObstruction p ρ) := by
  obtain ⟨s, hs⟩ := exists_isContNormalizedGLSection p ρ
  let ψ := ArtinLocalAlg.annihilatedKerMap p q φ' φ hcomm
  let M := GaloisDeformation.AdjointModule ρ₀.hom
  rw [contFramedObstruction_eq_of_section q (hs.comp_hom φ' φ hcomm),
    contSectionCocycle_naturality p q φ' φ hcomm hs, ← contH2Map_mk,
    contFramedObstruction_eq_of_section p hs]
  exact (DFunLike.congr_fun (contH2TensorEquiv_naturality k G M ψ)
    (contH2Mk k G (M ⊗[k] ArtinLocalAlg.AnnihilatedKer p) (contSectionCocycle p hs))).symm

/-- Soundness: every lifted representation `ContFramedLift.map p ρ'` has zero obstruction. -/
@[simp] theorem contFramedObstruction_map_eq_zero (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (ρ' : ContFramedLift ρ₀ A') : contFramedObstruction p (ContFramedLift.map p ρ') = 0 := by
  rw [contFramedObstruction_eq_of_section p (IsContNormalizedGLSection.of_lift p ρ'),
    contSectionCocycle_of_lift, map_zero, map_zero]

/-- **Exact Lifting Criterion for `ContFramedLift`**: `contFramedObstruction p ρ = 0` if and only if
`ρ` lifts across `p : A' ⟶ A` to a continuous framed representation `ρ' : ContFramedLift ρ₀ A'`. -/
theorem contFramedObstruction_eq_zero_iff_exists_lift (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] (ρ : ContFramedLift ρ₀ A) :
    contFramedObstruction p ρ = 0 ↔
      ∃ ρ' : ContFramedLift ρ₀ A', ContFramedLift.map p ρ' = ρ := by
  refine ⟨fun hob ↦ ?_, fun ⟨ρ', hρ'⟩ ↦ hρ' ▸ contFramedObstruction_map_eq_zero p ρ'⟩
  obtain ⟨s, hs⟩ := exists_isContNormalizedGLSection p ρ
  rw [contFramedObstruction_eq_of_section p hs, LinearEquiv.map_eq_zero_iff,
    contH2Mk_eq_zero_iff, mem_contTwoCoboundarySubmodule_iff] at hob
  obtain ⟨b, hb_lc, hb_eq⟩ := hob
  have hb1 : b 1 = 0 := by
    have h11 := hb_eq 1 1
    rw [one_smul, mul_one, sub_self, zero_add] at h11
    exact h11.trans (contSectionCocycle_one_left p hs 1)
  let f : G → GeneralLinearGroup n A'.obj.left := fun g ↦ oneAddAdjointTensor p (-b g) * s g
  have hf_one : f 1 = 1 := by
    dsimp only [f]
    rw [hb1, neg_zero, oneAddAdjointTensor_zero, hs.map_one, one_mul]
  have hf_mul (g h : G) : f (g * h) = f g * f h := by
    have hsum : -b (g * h) = -b g + g • (-b h) + (contSectionCocycle p hs).1 (g, h) := by
      have hgh : g • b h - b (g * h) + b g = (contSectionCocycle p hs).1 (g, h) := hb_eq g h
      rw [← hgh, smul_neg]
      abel
    dsimp only [f]
    rw [oneAddAdjointTensor_mul_section_mul p hs g (-b g) (-b h) (s h),
      mul_eq_oneAddAdjointTensor_contSectionCocycle p hs g h, ← mul_assoc,
      ← oneAddAdjointTensor_add, ← hsum]
  let hom' : G →* GeneralLinearGroup n A'.obj.left :=
    { toFun := f, map_one' := hf_one, map_mul' := hf_mul }
  have hmap_p (g : G) : GeneralLinearGroup.map p.hom.left.hom.toRingHom (hom' g) = ρ.hom g := by
    change GeneralLinearGroup.map p.hom.left.hom.toRingHom (oneAddAdjointTensor p (-b g) * s g) = _
    rw [map_mul, map_oneAddAdjointTensor_eq_one, one_mul, hs.map_eq g]
  have haug' (g : G) :
      GeneralLinearGroup.map (A'.augmentation : A'.obj.left →+* k) (hom' g) = ρ₀.hom g := by
    have hcomp : (A.augmentation : A.obj.left →+* k).comp p.hom.left.hom.toRingHom =
        (A'.augmentation : A'.obj.left →+* k) :=
      RingHom.ext fun x ↦ ArtinLocalAlg.augmentation_hom_apply p x
    rw [← hcomp, GeneralLinearGroup.map_comp, MonoidHom.comp_apply, hmap_p g,
      ρ.map_augmentation_hom g]
  have hf_lc : IsLocallyConstant hom' :=
    isLocallyConstant_comp₂ (hb_lc.comp fun w ↦ oneAddAdjointTensor p (-w))
      hs.isLocallyConstant (· * ·)
  let ρ' : ContFramedLift ρ₀ A' :=
    { toFramedLift := { hom := hom', augmentation_map := haug' }
      isOpen_ker := (isLocallyConstant_monoidHom_iff_isOpen_ker hom').mp hf_lc }
  exact ⟨ρ', ContFramedLift.ext (MonoidHom.ext fun g ↦
    (ContFramedLift.map_hom_apply p ρ' g).trans (hmap_p g))⟩

end ObstructionMapAPI

/-- **Fantechi–Manetti Obstruction Theory on `contFramedDeformationFunctor`** (Mazur 1989, §1.6,
Böckle 2013, Prop. 1.5) with obstruction space `ContH2 k G (AdjointModule ρ₀.hom)`. -/
noncomputable def contFramedObstructionTheory (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) :
    ObstructionTheory (contFramedDeformationFunctor O ρ₀)
      (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom)) where
  ob p _ ρ := contFramedObstruction p ρ
  naturality p q _ _ φ' φ hcomm ρ := contFramedObstruction_naturality p q φ' φ hcomm ρ
  ob_map_eq_zero p _ ρ' := contFramedObstruction_map_eq_zero p ρ'

/-- Definitional evaluation of `(contFramedObstructionTheory O ρ₀).ob`. -/
theorem contFramedObstructionTheory_ob_def (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) {A' A : ArtinLocalAlg O k} (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] (ρ : ContFramedLift ρ₀ A) :
    (contFramedObstructionTheory O ρ₀).ob p ρ = contFramedObstruction p ρ := rfl

/-- **Completeness of `contFramedObstructionTheory`** (Mazur 1989, §1.6, Böckle 2013, Prop. 1.5). -/
theorem isComplete_contFramedObstructionTheory (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) : (contFramedObstructionTheory O ρ₀).IsComplete :=
  ObstructionTheory.IsComplete.of_exists_of_ob_eq_zero fun p _ ρ hob ↦
    (contFramedObstruction_eq_zero_iff_exists_lift p ρ).mp hob

/-- **Fantechi–Manetti Obstruction Theory on `contDeformationFunctor`** (Mazur 1989, §1.6,
Böckle 2013, Prop. 1.5) descended via strict-equivalence invariance to `D_{ρ₀}`. -/
noncomputable def contDeformationObstructionTheory (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) :
    ObstructionTheory (contDeformationFunctor O ρ₀)
      (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom)) where
  ob p _ := Quotient.lift (contFramedObstruction p)
    fun _ _ h ↦ contFramedObstruction_eq_of_areContStrictlyEquivalent p h
  naturality p q _ _ φ' φ hcomm := ContDeformation.ind fun ρ ↦
    contFramedObstruction_naturality p q φ' φ hcomm ρ
  ob_map_eq_zero p _ := ContDeformation.ind fun ρ' ↦ contFramedObstruction_map_eq_zero p ρ'

/-- Evaluating `(contDeformationObstructionTheory O ρ₀).ob p` on `ContDeformation.mk ρ` equals
`(contFramedObstructionTheory O ρ₀).ob p ρ`. -/
@[scoped simp, grind =] theorem contDeformationObstructionTheory_ob_mk (O : Type u) [CommRing O]
    [Algebra O k] (ρ₀ : ContinuousResidualRep G n k) {A' A : ArtinLocalAlg O k} (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] (ρ : ContFramedLift ρ₀ A) :
    (contDeformationObstructionTheory O ρ₀).ob p (ContDeformation.mk ρ) =
      (contFramedObstructionTheory O ρ₀).ob p ρ := rfl

/-- **Exact Lifting Criterion for `ContDeformation`**: `(contDeformationObstructionTheory O ρ₀).ob p
x = 0` if and only if `x` lifts across `p : A' ⟶ A` to `ContDeformation ρ₀ A'`. -/
theorem contDeformationObstruction_eq_zero_iff_exists_lift {O : Type u} [CommRing O] [Algebra O k]
    {ρ₀ : ContinuousResidualRep G n k} {A' A : ArtinLocalAlg O k} (p : A' ⟶ A)
    [ArtinLocalAlg.IsAnnihilatedHom p] (x : ContDeformation ρ₀ A) :
    (contDeformationObstructionTheory O ρ₀).ob p x = 0 ↔
      ∃ x' : ContDeformation ρ₀ A', ContDeformation.map p x' = x := by
  obtain ⟨ρ, rfl⟩ := ContDeformation.mk_surjective x
  refine ⟨fun hob ↦ ?_, fun ⟨x', hx'⟩ ↦
    (contDeformationObstructionTheory O ρ₀).ob_eq_zero_of_exists_map_eq p ⟨x', hx'⟩⟩
  rw [contDeformationObstructionTheory_ob_mk, contFramedObstructionTheory_ob_def,
    contFramedObstruction_eq_zero_iff_exists_lift] at hob
  obtain ⟨ρ', rfl⟩ := hob
  exact ⟨ContDeformation.mk ρ', rfl⟩

/-- **Completeness of `contDeformationObstructionTheory`** (Mazur 1989, §1.6, Böckle 2013,
Prop. 1.5). -/
theorem isComplete_contDeformationObstructionTheory (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) : (contDeformationObstructionTheory O ρ₀).IsComplete :=
  ObstructionTheory.IsComplete.of_exists_of_ob_eq_zero fun p _ x hob ↦
    (contDeformationObstruction_eq_zero_iff_exists_lift p x).mp hob

/-- Compatibility of `toContDeformationNatTrans O ρ₀` with `LinearMap.id` on
`ContH2 k G (AdjointModule ρ₀.hom)`. -/
theorem isCompatible_toContDeformationNatTrans (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) :
    ObstructionTheory.IsCompatible (contFramedObstructionTheory O ρ₀)
      (contDeformationObstructionTheory O ρ₀) (toContDeformationNatTrans O ρ₀) LinearMap.id :=
  fun {_ _} p _ ρ ↦ by
    let ρ' : ContFramedLift ρ₀ _ := ρ
    change (contDeformationObstructionTheory O ρ₀).ob p (ContDeformation.mk ρ') =
      LinearMap.rTensor (ArtinLocalAlg.AnnihilatedKer p) LinearMap.id
        ((contFramedObstructionTheory O ρ₀).ob p ρ')
    rw [contDeformationObstructionTheory_ob_mk, LinearMap.rTensor_id, LinearMap.id_apply]

/-- **Unobstructedness of `D^□_{ρ₀}` when `H^2_cont(G, ad ρ₀) = 0`**: if
`ContH2 k G (AdjointModule ρ₀.hom)` is a subsingleton, `contFramedDeformationFunctor O ρ₀` is
unobstructed. -/
theorem isUnobstructedFunctor_contFramed_of_subsingleton_contH2 (O : Type u) [CommRing O]
    [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    [Subsingleton (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    IsUnobstructedFunctor (contFramedDeformationFunctor O ρ₀) :=
  (contFramedObstructionTheory O ρ₀).isUnobstructedFunctor_of_isComplete_of_subsingleton
    (isComplete_contFramedObstructionTheory O ρ₀)

/-- **Unobstructedness of `D_{ρ₀}` when `H^2_cont(G, ad ρ₀) = 0`**: if
`ContH2 k G (AdjointModule ρ₀.hom)` is a subsingleton, `contDeformationFunctor O ρ₀` is
unobstructed. -/
theorem isUnobstructedFunctor_contDeformation_of_subsingleton_contH2 (O : Type u) [CommRing O]
    [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    [Subsingleton (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    IsUnobstructedFunctor (contDeformationFunctor O ρ₀) :=
  (contDeformationObstructionTheory O ρ₀).isUnobstructedFunctor_of_isComplete_of_subsingleton
    (isComplete_contDeformationObstructionTheory O ρ₀)

/-- Over a finite discrete group `G` of order invertible in `k`, `contFramedDeformationFunctor O ρ₀`
is unobstructed. -/
theorem isUnobstructedFunctor_contFramed_of_isUnit_card (O : Type u) [CommRing O] [Algebra O k]
    [Fintype G] [DiscreteTopology G] (ρ₀ : ContinuousResidualRep G n k)
    (hcard : IsUnit (Fintype.card G : k)) :
    IsUnobstructedFunctor (contFramedDeformationFunctor O ρ₀) := by
  have : Subsingleton (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
    subsingleton_contH2_of_isUnit_card hcard
  exact isUnobstructedFunctor_contFramed_of_subsingleton_contH2 O ρ₀

/-- Over a finite discrete group `G` of order invertible in `k`, `contDeformationFunctor O ρ₀` is
unobstructed. -/
theorem isUnobstructedFunctor_contDeformation_of_isUnit_card (O : Type u) [CommRing O] [Algebra O k]
    [Fintype G] [DiscreteTopology G] (ρ₀ : ContinuousResidualRep G n k)
    (hcard : IsUnit (Fintype.card G : k)) :
    IsUnobstructedFunctor (contDeformationFunctor O ρ₀) := by
  have : Subsingleton (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
    subsingleton_contH2_of_isUnit_card hcard
  exact isUnobstructedFunctor_contDeformation_of_subsingleton_contH2 O ρ₀

end CompleteObstructionTheories

/-! ### 4. Concrete Non-Vanishing Continuous Obstruction Witness over $\mathbb{Z}/2\mathbb{Z}$ -/

section ModTwoObstructionWitness

private theorem zmod_two_smul_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [h11, zero_smul]

private theorem dual_zmod_two_mul_one_add (a b : ZMod 2) :
    ((1 : (ZMod 2)[ε]) + TrivSqZeroExt.inr a) * ((1 : (ZMod 2)[ε]) + TrivSqZeroExt.inr b) =
      (1 : (ZMod 2)[ε]) + TrivSqZeroExt.inr (a + b) := by
  rw [mul_add, mul_one, add_mul, one_mul, TrivSqZeroExt.inr_mul_inr, add_zero, add_assoc,
    TrivSqZeroExt.inr_add]

/-- The nontrivial continuous dual-number character `ρ(g) = 1 + g ε` in
`ContFramedLift (trivialResidualRep (Multiplicative (ZMod 2)) (Fin 1) (ZMod 2)) (dualNumbers O
(ZMod 2))` over any `(ZMod 2)`-augmented base ring `O`. -/
noncomputable def modTwoDualContFramedLift (O : Type u) [CommRing O] [Algebra O (ZMod 2)] :
    ContFramedLift (trivialResidualRep (Multiplicative (ZMod 2)) (Fin 1) (ZMod 2))
      (ArtinLocalAlg.dualNumbers O (ZMod 2)) :=
  let D := ArtinLocalAlg.dualNumbers O (ZMod 2)
  let m (a : ZMod 2) : D.obj.left := (TrivSqZeroExt.inr a : (ZMod 2)[ε])
  let s (a : ZMod 2) : GaloisDeformation.kerAugmentationGL (Fin 1) D :=
    GaloisDeformation.scalarOneAddMaximal (n := Fin 1) D (m a)
      (ArtinLocalAlg.inr_mem_maximalIdeal_dualNumbers O (ZMod 2) a)
  { toFramedLift :=
      { hom :=
          { toFun := fun g ↦ (s (Multiplicative.toAdd g)).1
            map_one' := by
              dsimp only [s, m]
              rw [toAdd_one]
              have hz : (TrivSqZeroExt.inr (0 : ZMod 2) : D.obj.left) = 0 :=
                TrivSqZeroExt.inr_zero (ZMod 2)
              simp only [hz]
              exact congrArg Subtype.val (GaloisDeformation.scalarOneAddMaximal_zero (n := Fin 1) D)
            map_mul' := fun g h ↦ by
              apply Units.ext
              have hv (a : ZMod 2) : ((s a).1 : Matrix (Fin 1) (Fin 1) D.obj.left) =
                  Matrix.scalar (Fin 1) (1 + m a) :=
                GaloisDeformation.val_coe_scalarOneAddMaximal (n := Fin 1) D (m a) _
              rw [Units.val_mul, hv, hv, hv, ← map_mul (Matrix.scalar (Fin 1)), toAdd_mul]
              exact congrArg (Matrix.scalar (Fin 1))
                (dual_zmod_two_mul_one_add (Multiplicative.toAdd g)
                  (Multiplicative.toAdd h)).symm }
        augmentation_map := fun g ↦
          GaloisDeformation.map_augmentation_kerAugmentationGL (s (Multiplicative.toAdd g)) }
    isOpen_ker := isOpen_discrete _ }

/-- Evaluating `modTwoDualContFramedLift O` at `Multiplicative.ofAdd 1` gives `1 + ε` at `(0, 0)`.
-/
@[scoped simp] theorem modTwoDualContFramedLift_ofAdd_one_apply (O : Type u) [CommRing O]
    [Algebra O (ZMod 2)] :
    ((Units.val ((modTwoDualContFramedLift O).hom (Multiplicative.ofAdd 1))) 0 0 : (ZMod 2)[ε]) =
      1 + DualNumber.eps := by
  let D := ArtinLocalAlg.dualNumbers O (ZMod 2)
  let m1 : D.obj.left := (TrivSqZeroExt.inr (1 : ZMod 2) : (ZMod 2)[ε])
  have h : (GaloisDeformation.scalarOneAddMaximal (n := Fin 1) D m1
      (ArtinLocalAlg.inr_mem_maximalIdeal_dualNumbers O (ZMod 2) 1) :
      GeneralLinearGroup (Fin 1) D.obj.left) 0 0 = Matrix.scalar (Fin 1) (1 + m1) 0 0 :=
    GaloisDeformation.scalarOneAddMaximal_apply (n := Fin 1) D m1 _ 0 0
  exact congrArg (fun x : D.obj.left ↦ (x : (ZMod 2)[ε])) h

/-- Unframed deformation class of `modTwoDualContFramedLift O` over `dualNumbers O (ZMod 2)`. -/
noncomputable def modTwoDualContDeformation (O : Type u) [CommRing O] [Algebra O (ZMod 2)] :
    ContDeformation (trivialResidualRep (Multiplicative (ZMod 2)) (Fin 1) (ZMod 2))
      (ArtinLocalAlg.dualNumbers O (ZMod 2)) := ContDeformation.mk (modTwoDualContFramedLift O)

/-- **Non-Existence of Framed Lift to `𝔽₂[X]/(X³)`**: `modTwoDualContFramedLift O` admits no
continuous framed lift across `ArtinLocalAlg.cubeAlgToDualNumbers O (ZMod 2)`. -/
theorem not_exists_lift_cubeAlg_modTwoDualContFramedLift (O : Type u) [CommRing O]
    [Algebra O (ZMod 2)] :
    ¬ ∃ ρ' : ContFramedLift (trivialResidualRep (Multiplicative (ZMod 2)) (Fin 1) (ZMod 2))
        (ArtinLocalAlg.cubeAlg O (ZMod 2)),
      ContFramedLift.map (ArtinLocalAlg.cubeAlgToDualNumbers O (ZMod 2)) ρ' =
        modTwoDualContFramedLift O := by
  rintro ⟨ρ', hρ'⟩
  let p := ArtinLocalAlg.cubeAlgToDualNumbers O (ZMod 2)
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hgl_sq : ρ'.hom σ * ρ'.hom σ = 1 := by
    rw [← ρ'.hom.map_mul, show σ * σ = 1 by decide, ρ'.hom.map_one]
  let y : (ArtinLocalAlg.cubeAlg O (ZMod 2)).obj.left := Units.val (ρ'.hom σ) 0 0
  have hy_sq : y * y = 1 := by
    have h00 := congrArg (fun u : GeneralLinearGroup (Fin 1) _ ↦ Units.val u 0 0) hgl_sq
    rwa [Units.val_mul, Units.val_one, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.one_apply_eq] at h00
  let r : (ArtinLocalAlg.cubeAlg O (ZMod 2)).obj.left :=
    AdjoinRoot.root ((Polynomial.X : (ZMod 2)[X]) ^ 3)
  have hy_map : (p.hom.left.hom y : (ZMod 2)[ε]) = 1 + DualNumber.eps := by
    have hhom := congrArg (fun ρ ↦ ρ.hom σ) hρ'
    have hmap := congrArg (fun u : GeneralLinearGroup (Fin 1)
        (ArtinLocalAlg.dualNumbers O (ZMod 2)).obj.left ↦ (Units.val u 0 0 : (ZMod 2)[ε])) hhom
    rwa [ContFramedLift.map_hom_apply, GeneralLinearGroup.map_apply,
      modTwoDualContFramedLift_ofAdd_one_apply] at hmap
  have hr_map : (p.hom.left.hom (1 + r) : (ZMod 2)[ε]) = 1 + DualNumber.eps := by
    rw [map_add, map_one]
    exact congrArg ((1 : (ZMod 2)[ε]) + ·)
      (ArtinLocalAlg.cubeAlgToDualNumbers_hom_left_hom_root O (ZMod 2))
  let z : (ArtinLocalAlg.cubeAlg O (ZMod 2)).obj.left := y - (1 + r)
  have hz_ker : z ∈ RingHom.ker p.hom.left.hom := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hy_map.trans hr_map.symm
  have hr_max : r ∈ maximalIdeal (ArtinLocalAlg.cubeAlg O (ZMod 2)).obj.left :=
    ArtinLocalAlg.augmentation_eq_zero_iff.mp (ArtinLocalAlg.augmentation_cubeAlg_root O (ZMod 2))
  have hz_max : z ∈ maximalIdeal (ArtinLocalAlg.cubeAlg O (ZMod 2)).obj.left :=
    ArtinLocalAlg.ker_hom_le_maximalIdeal p hz_ker
  have hrz : r * z = 0 := Ideal.mem_bot.mp <|
    (ArtinLocalAlg.IsAnnihilatedHom.maximalIdeal_mul_ker (f := p)) ▸ Ideal.mul_mem_mul hr_max hz_ker
  have hzz : z * z = 0 := Ideal.mem_bot.mp <|
    (ArtinLocalAlg.IsAnnihilatedHom.maximalIdeal_mul_ker (f := p)) ▸ Ideal.mul_mem_mul hz_max hz_ker
  have htwo : (1 + 1 : (ArtinLocalAlg.cubeAlg O (ZMod 2)).obj.left) = 0 :=
    zmod_two_smul_add_self (1 : AdjoinRoot ((Polynomial.X : (ZMod 2)[X]) ^ 3))
  have hchar (x : (ArtinLocalAlg.cubeAlg O (ZMod 2)).obj.left) : x + x = 0 := by
    calc x + x = (1 + 1) * x := by ring
      _ = 0 := by rw [htwo, zero_mul]
  have hy_decomp : y = 1 + (r + z) := by
    dsimp only [z]
    ring
  have hy_sq' : y * y = 1 + r * r := by
    rw [hy_decomp]
    calc (1 + (r + z)) * (1 + (r + z))
        = 1 + ((r + z) + (r + z)) + (r * r + r * z + z * r + z * z) := by ring
      _ = 1 + r * r := by
          rw [hchar (r + z), hrz, mul_comm z r, hrz, hzz, add_zero, add_zero, add_zero, add_zero]
  have hrr0 : r * r = 0 := add_left_cancel (hy_sq'.symm.trans (hy_sq.trans (add_zero 1).symm))
  exact ArtinLocalAlg.cubeAlg_root_mul_self_ne_zero (ZMod 2) hrr0

/-- **Non-Vanishing Framed Obstruction Witness** (Mazur 1989, §1.6): along
`cubeAlgToDualNumbers O (ZMod 2)`, `modTwoDualContFramedLift O` has nonzero obstruction class. -/
theorem contFramedObstruction_modTwoDual_ne_zero (O : Type u) [CommRing O] [Algebra O (ZMod 2)] :
    (contFramedObstructionTheory O
      (trivialResidualRep (Multiplicative (ZMod 2)) (Fin 1) (ZMod 2))).ob
      (ArtinLocalAlg.cubeAlgToDualNumbers O (ZMod 2)) (modTwoDualContFramedLift O) ≠ 0 :=
  fun hob ↦ not_exists_lift_cubeAlg_modTwoDualContFramedLift O <|
    (contFramedObstruction_eq_zero_iff_exists_lift _ _).mp hob

/-- **Non-Vanishing Unframed Obstruction Witness** (Mazur 1989, §1.6): along
`cubeAlgToDualNumbers O (ZMod 2)`, `modTwoDualContDeformation O` has nonzero obstruction class. -/
theorem contDeformationObstruction_modTwoDual_ne_zero (O : Type u) [CommRing O]
    [Algebra O (ZMod 2)] :
    (contDeformationObstructionTheory O
      (trivialResidualRep (Multiplicative (ZMod 2)) (Fin 1) (ZMod 2))).ob
      (ArtinLocalAlg.cubeAlgToDualNumbers O (ZMod 2)) (modTwoDualContDeformation O) ≠ 0 := by
  rw [modTwoDualContDeformation, contDeformationObstructionTheory_ob_mk]
  exact contFramedObstruction_modTwoDual_ne_zero O

/-- **Non-Existence of Unframed Deformation Lift to `𝔽₂[X]/(X³)`**: `modTwoDualContDeformation O`
admits no lift in `ContDeformation` across `cubeAlgToDualNumbers O (ZMod 2)`. -/
theorem not_exists_lift_cubeAlg_modTwoDualContDeformation (O : Type u) [CommRing O]
    [Algebra O (ZMod 2)] :
    ¬ ∃ x' : ContDeformation (trivialResidualRep (Multiplicative (ZMod 2)) (Fin 1) (ZMod 2))
        (ArtinLocalAlg.cubeAlg O (ZMod 2)),
      ContDeformation.map (ArtinLocalAlg.cubeAlgToDualNumbers O (ZMod 2)) x' =
        modTwoDualContDeformation O :=
  fun hx ↦ contDeformationObstruction_modTwoDual_ne_zero O <|
    (contDeformationObstructionTheory O _).ob_eq_zero_of_exists_map_eq _ hx

/-- Specialization of `contFramedObstruction_modTwoDual_ne_zero` to `O = ZMod 2`. -/
theorem contFramedObstruction_zmodTwo_ne_zero :
    (contFramedObstructionTheory (ZMod 2)
      (trivialResidualRep (Multiplicative (ZMod 2)) (Fin 1) (ZMod 2))).ob
      (ArtinLocalAlg.cubeAlgToDualNumbers (ZMod 2) (ZMod 2))
      (modTwoDualContFramedLift (ZMod 2)) ≠ 0 := contFramedObstruction_modTwoDual_ne_zero (ZMod 2)

/-- Specialization of `contDeformationObstruction_modTwoDual_ne_zero` to `O = ZMod 2`. -/
theorem contDeformationObstruction_zmodTwo_ne_zero :
    (contDeformationObstructionTheory (ZMod 2)
      (trivialResidualRep (Multiplicative (ZMod 2)) (Fin 1) (ZMod 2))).ob
      (ArtinLocalAlg.cubeAlgToDualNumbers (ZMod 2) (ZMod 2))
      (modTwoDualContDeformation (ZMod 2)) ≠ 0 :=
  contDeformationObstruction_modTwoDual_ne_zero (ZMod 2)

/-- `ContH2 (ZMod 2) (Multiplicative (ZMod 2)) (AdjointModule 1)` is nontrivial. -/
theorem nontrivial_contH2_modTwo_trivial :
    Nontrivial (ContH2 (ZMod 2) (Multiplicative (ZMod 2))
      (GaloisDeformation.AdjointModule
        (trivialResidualRep (Multiplicative (ZMod 2)) (Fin 1) (ZMod 2)).hom)) := by
  by_contra hnot
  have : Subsingleton (ContH2 (ZMod 2) (Multiplicative (ZMod 2))
      (GaloisDeformation.AdjointModule
        (trivialResidualRep (Multiplicative (ZMod 2)) (Fin 1) (ZMod 2)).hom)) :=
    not_nontrivial_iff_subsingleton.mp hnot
  exact contFramedObstruction_zmodTwo_ne_zero (Subsingleton.elim _ _)

/-- `contFramedDeformationFunctor O (trivialResidualRep (Multiplicative (ZMod 2)) (Fin 1)
(ZMod 2))` fails `IsUnobstructedFunctor`. -/
theorem not_isUnobstructedFunctor_contFramed_modTwo (O : Type u) [CommRing O] [Algebra O (ZMod 2)] :
    ¬ IsUnobstructedFunctor
      (contFramedDeformationFunctor O
        (trivialResidualRep (Multiplicative (ZMod 2)) (Fin 1) (ZMod 2))) :=
  fun h ↦ not_exists_lift_cubeAlg_modTwoDualContFramedLift O <|
    h.surjective_map_of_isSmallExtension (ArtinLocalAlg.cubeAlgToDualNumbers O (ZMod 2))
      ArtinLocalAlg.isSmallExtension_cubeAlgToDualNumbers (modTwoDualContFramedLift O)

/-- `contDeformationFunctor O (trivialResidualRep (Multiplicative (ZMod 2)) (Fin 1) (ZMod 2))`
fails `IsUnobstructedFunctor`. -/
theorem not_isUnobstructedFunctor_contDeformation_modTwo (O : Type u) [CommRing O]
    [Algebra O (ZMod 2)] :
    ¬ IsUnobstructedFunctor
      (contDeformationFunctor O
        (trivialResidualRep (Multiplicative (ZMod 2)) (Fin 1) (ZMod 2))) :=
  fun h ↦ not_exists_lift_cubeAlg_modTwoDualContDeformation O <|
    h.surjective_map_of_isSmallExtension (ArtinLocalAlg.cubeAlgToDualNumbers O (ZMod 2))
      ArtinLocalAlg.isSmallExtension_cubeAlgToDualNumbers (modTwoDualContDeformation O)

end ModTwoObstructionWitness

end MazurDeformation
