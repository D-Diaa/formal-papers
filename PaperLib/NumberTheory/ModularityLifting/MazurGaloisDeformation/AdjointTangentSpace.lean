module

/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.NumberTheory.GaloisDeformation.CentralizerRigidity
public import PaperLib.NumberTheory.ModularityLifting.MazurGaloisDeformation.AdjointCohomology
public import PaperLib.NumberTheory.ModularityLifting.MazurGaloisDeformation.ContinuousFramedLift

/-!
# Adjoint Galois Tangent Space Identifications and Mazur's $\Phi_p$ Condition $(\mathrm{H}_3)$

Under standard Lean axioms, this module establishes Mazur's canonical $k$-linear tangent space
isomorphisms for the continuous framed and unframed Galois deformation functors on
`TauCeti.Deformation.ArtinLocalAlg`, deduces Schlessinger's condition $(\mathrm{H}_3)$ under
Mazur's finiteness condition $\Phi_p$, computes the relative framing dimension formula, and proves
profinite, coprime-order, and hypothesis-sharpness witnesses following B. Mazur, *Deforming Galois
representations*, in *Galois Groups over $\mathbb{Q}$*, MSRI Publ. 16, Springer (1989), Section 1.2,
Proposition 1, and G. Böckle, *Deformations of Galois representations*, in *Elliptic Curves,
Hilbert Modular Forms and Galois Deformations*, Birkhäuser (2013), Proposition 1.5:

1. **Discrete continuous adjoint module and centralizer invariants**: `IsDiscreteContGModule`
   instance on `GaloisDeformation.AdjointModule ρ₀.hom` and equivalence
   $\dim_k (\mathrm{ad}\,\bar{\rho})^G = 1 \iff \mathrm{HasScalarCentralizer}\,\bar{\rho}$.
2. **Framed tangent space isomorphism**: $\ker(\rho_c) = \ker(\bar{\rho}) \cap c^{-1}(0)$,
   `isOpen_ker_infinitesimalLiftOfCocycle_iff`, and `contFramedTangentLinearEquiv` identifying
   $Z^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho}) \simeq_k t_{D^\square_{\bar{\rho}}}$.
3. **Strict equivalence and unframed tangent space isomorphism**: `dualOneAddEpsKerEquiv`,
   $(I_n + \varepsilon X) \cdot \rho_z = \rho_{z - d^0(X)}$, and `contDeformationTangentLinearEquiv`
   identifying $H^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho}) \simeq_k t_{D_{\bar{\rho}}}$.
4. **Mazur's $\Phi_p$ condition $(\mathrm{H}_3)$ and framing dimension**: `HasSchlessingerH3` under
   `SatisfiesMazurPhiP p G`, $\dim_k t_{D^\square} + \dim_k (\mathrm{ad}\,\bar{\rho})^G =
   \dim_k t_D + |n|^2$, $\dim_k t_{D^\square} = \dim_k t_D + (|n|^2 - 1)$, and discrete bridges.
5. **Non-vacuity and sharpness**: coprime rigidity, failure of $(\mathrm{H}_3)$ on
   $\prod_{i \in \mathbb{N}} \mathbb{Z}/p\mathbb{Z}$, $1$-dimensional tangent spaces on
   $\mathbb{Z}_p$ and $\mathbb{Z}/p\mathbb{Z}$, and $+3$ framing gap on
   $\mathrm{GL}_2(\mathbb{F}_p)$.

## Main declarations

* `MazurDeformation.instIsDiscreteContGModuleAdjointContinuousResidualRep`,
  `MazurDeformation.invariantsAdjointLinearEquivOfHasScalarCentralizer`,
  `MazurDeformation.finrank_invariants_adjointModule_of_hasScalarCentralizer`,
  `MazurDeformation.finrank_invariants_adjointModule_eq_one_iff`.
* `MazurDeformation.isOpen_ker_infinitesimalLiftOfCocycle_iff`,
  `MazurDeformation.contFramedDualLiftOfCocycle`, `MazurDeformation.contFramedTangentLinearEquiv`.
* `MazurDeformation.dualOneAddEpsKerEquiv`,
  `MazurDeformation.areContStrictlyEquivalent_contFramedTangent_iff`,
  `MazurDeformation.contDeformationTangentLinearEquiv`,
  `MazurDeformation.contDeformationTangentLinearEquiv_comp_contH1Mk`.
* `MazurDeformation.hasSchlessingerH3_contFramedDeformationFunctor`,
  `MazurDeformation.hasSchlessingerH3_contDeformationFunctor`,
  `MazurDeformation.finrank_tangentSpace_contFramed_add_invariants`,
  `MazurDeformation.finrank_tangentSpace_contFramed_of_hasScalarCentralizer`.
* `MazurDeformation.subsingleton_tangentSpace_contDeformationFunctor_of_isUnit_card`,
  `MazurDeformation.not_hasSchlessingerH3_contDeformationFunctor_pi_zmod_self`,
  `MazurDeformation.padicTrivialGL1TangentLinearEquiv`,
  `MazurDeformation.zmodTrivialGL1TangentLinearEquiv`,
  `MazurDeformation.gl2ZModFramingDimension_witness`.
-/

@[expose] public section

open CategoryTheory TauCeti.Deformation
open Matrix (GeneralLinearGroup)
open scoped Topology DualNumber

universe u v uG un

namespace MazurDeformation

/-! ### 1. Discrete Continuous Adjoint Module and Centralizer Invariants -/

section AdjointInvariants

/-- Every continuous residual representation `ρ₀ : ContinuousResidualRep G n k` equips
`GaloisDeformation.AdjointModule ρ₀.hom` with a canonical `IsDiscreteContGModule` instance. -/
scoped instance instIsDiscreteContGModuleAdjointContinuousResidualRep
    {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {n : Type un} [Fintype n] [DecidableEq n] {k : Type v} [Field k]
    (ρ₀ : ContinuousResidualRep G n k) :
    IsDiscreteContGModule G (GaloisDeformation.AdjointModule ρ₀.hom) :=
  isDiscreteContGModule_adjointModule_of_isOpen_ker ρ₀.isOpen_ker

variable {k : Type v} [Field k] {G : Type uG} [Group G] {n : Type un} [Fintype n] [DecidableEq n]

/-- An element `x : GaloisDeformation.AdjointModule ρ₀` lies in `invariantsSubmodule` iff its
underlying matrix commutes with `ρ₀ g` for every `g : G`. -/
theorem mem_invariants_adjointModule_iff {ρ₀ : G →* GeneralLinearGroup n k}
    {x : GaloisDeformation.AdjointModule ρ₀} :
    x ∈ invariantsSubmodule k G (GaloisDeformation.AdjointModule ρ₀) ↔
      ∀ g : G, (ρ₀ g : Matrix n n k) * x.toMatrix = x.toMatrix * (ρ₀ g : Matrix n n k) := by
  rw [mem_invariantsSubmodule_iff]
  refine forall_congr' fun g ↦ ?_
  rw [GaloisDeformation.AdjointModule.ext_iff, GaloisDeformation.AdjointModule.smul_toMatrix]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      (ρ₀ g : Matrix n n k) * x.toMatrix = (ρ₀ g : Matrix n n k) * x.toMatrix *
          ((↑(ρ₀ g)⁻¹ : Matrix n n k) * (ρ₀ g : Matrix n n k)) := by
        rw [Units.inv_mul, Matrix.mul_one]
      _ = ((ρ₀ g : Matrix n n k) * x.toMatrix * (↑(ρ₀ g)⁻¹ : Matrix n n k)) *
          (ρ₀ g : Matrix n n k) := by rw [← Matrix.mul_assoc]
      _ = x.toMatrix * (ρ₀ g : Matrix n n k) := by rw [h]
  · calc
      (ρ₀ g : Matrix n n k) * x.toMatrix * (↑(ρ₀ g)⁻¹ : Matrix n n k) =
          x.toMatrix * ((ρ₀ g : Matrix n n k) * (↑(ρ₀ g)⁻¹ : Matrix n n k)) := by
        rw [h, Matrix.mul_assoc]
      _ = x.toMatrix := by rw [Units.mul_inv, Matrix.mul_one]

/-- Scalar inclusion `c ↦ c • I_n` from `k` into the $G$-invariants of `AdjointModule ρ₀`. -/
def scalarAdjointLinearMap (ρ₀ : G →* GeneralLinearGroup n k) :
    k →ₗ[k] invariantsSubmodule k G (GaloisDeformation.AdjointModule ρ₀) where
  toFun c := ⟨GaloisDeformation.AdjointModule.ofMatrix (Matrix.scalar n c),
    mem_invariants_adjointModule_iff.mpr fun g ↦
      (Matrix.scalar_comm c (Commute.all c) (ρ₀ g : Matrix n n k)).symm⟩
  map_add' a b := Subtype.ext (GaloisDeformation.AdjointModule.ext (map_add (Matrix.scalar n) a b))
  map_smul' a b := Subtype.ext <| GaloisDeformation.AdjointModule.ext <| by
    change Matrix.scalar n (a * b) = a • Matrix.scalar n b
    ext i j
    simp only [Matrix.scalar_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

/-- Underlying matrix of `scalarAdjointLinearMap ρ₀ c` is `Matrix.scalar n c`. -/
@[scoped simp] theorem toMatrix_scalarAdjointLinearMap_apply (ρ₀ : G →* GeneralLinearGroup n k)
    (c : k) :
    ((scalarAdjointLinearMap ρ₀ c).1 : GaloisDeformation.AdjointModule ρ₀).toMatrix =
      Matrix.scalar n c := rfl

/-- When `n` is nonempty, `scalarAdjointLinearMap ρ₀` is injective. -/
theorem scalarAdjointLinearMap_injective [Nonempty n] (ρ₀ : G →* GeneralLinearGroup n k) :
    Function.Injective (scalarAdjointLinearMap ρ₀) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  intro c₁ c₂ h
  have hij := congrArg
    (fun x : invariantsSubmodule k G (GaloisDeformation.AdjointModule ρ₀) ↦ x.1.toMatrix i₀ i₀) h
  simpa only [toMatrix_scalarAdjointLinearMap_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq] using hij

/-- `scalarAdjointLinearMap ρ₀` is surjective iff `GaloisDeformation.HasScalarCentralizer ρ₀`. -/
theorem surjective_scalarAdjointLinearMap_iff {ρ₀ : G →* GeneralLinearGroup n k} :
    Function.Surjective (scalarAdjointLinearMap ρ₀) ↔
      GaloisDeformation.HasScalarCentralizer ρ₀ := by
  rw [GaloisDeformation.hasScalarCentralizer_iff]
  refine ⟨fun hsurj X hX ↦ ?_, fun hcent x ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hsurj
      ⟨GaloisDeformation.AdjointModule.ofMatrix X, mem_invariants_adjointModule_iff.mpr hX⟩
    exact ⟨c, (congrArg (fun y ↦ y.1.toMatrix) hc).symm⟩
  · obtain ⟨c, hc⟩ := hcent x.1.toMatrix (mem_invariants_adjointModule_iff.mp x.2)
    exact ⟨c, Subtype.ext (GaloisDeformation.AdjointModule.ext hc.symm)⟩

/-- Under `[Nonempty n]` and `HasScalarCentralizer ρ₀`, `scalarAdjointLinearMap ρ₀` upgrades to a
canonical $k$-linear isomorphism `k ≃ₗ[k] invariantsSubmodule k G (AdjointModule ρ₀)`. -/
noncomputable def invariantsAdjointLinearEquivOfHasScalarCentralizer [Nonempty n]
    {ρ₀ : G →* GeneralLinearGroup n k} (hcent : GaloisDeformation.HasScalarCentralizer ρ₀) :
    k ≃ₗ[k] invariantsSubmodule k G (GaloisDeformation.AdjointModule ρ₀) :=
  LinearEquiv.ofBijective (scalarAdjointLinearMap ρ₀)
    ⟨scalarAdjointLinearMap_injective ρ₀, surjective_scalarAdjointLinearMap_iff.mpr hcent⟩

/-- Forward evaluation of `invariantsAdjointLinearEquivOfHasScalarCentralizer`. -/
@[simp] theorem invariantsAdjointLinearEquivOfHasScalarCentralizer_apply [Nonempty n]
    {ρ₀ : G →* GeneralLinearGroup n k} (hcent : GaloisDeformation.HasScalarCentralizer ρ₀) (c : k) :
    invariantsAdjointLinearEquivOfHasScalarCentralizer hcent c = scalarAdjointLinearMap ρ₀ c := rfl

/-- When `n` is nonempty, $(\mathrm{ad}\,\rho_0)^G$ has $k$-dimension at least $1$. -/
theorem one_le_finrank_invariants_adjointModule [Nonempty n] (ρ₀ : G →* GeneralLinearGroup n k) :
    1 ≤ Module.finrank k (invariantsSubmodule k G (GaloisDeformation.AdjointModule ρ₀)) := by
  have hle := LinearMap.finrank_le_finrank_of_injective (scalarAdjointLinearMap_injective ρ₀)
  rwa [Module.finrank_self] at hle

/-- Under `[Nonempty n]` and `HasScalarCentralizer ρ₀`, $\dim_k (\mathrm{ad}\,\rho_0)^G = 1$. -/
theorem finrank_invariants_adjointModule_of_hasScalarCentralizer [Nonempty n]
    {ρ₀ : G →* GeneralLinearGroup n k} (hcent : GaloisDeformation.HasScalarCentralizer ρ₀) :
    Module.finrank k (invariantsSubmodule k G (GaloisDeformation.AdjointModule ρ₀)) = 1 :=
  (invariantsAdjointLinearEquivOfHasScalarCentralizer hcent).symm.finrank_eq.trans
    (Module.finrank_self k)

/-- Over any nonempty finite index set `n`, $\dim_k (\mathrm{ad}\,\rho_0)^G = 1$ if and only if
`GaloisDeformation.HasScalarCentralizer ρ₀` holds. -/
theorem finrank_invariants_adjointModule_eq_one_iff [Nonempty n]
    {ρ₀ : G →* GeneralLinearGroup n k} :
    Module.finrank k (invariantsSubmodule k G (GaloisDeformation.AdjointModule ρ₀)) = 1 ↔
      GaloisDeformation.HasScalarCentralizer ρ₀ := by
  refine ⟨fun hdim ↦ surjective_scalarAdjointLinearMap_iff.mp ?_,
    finrank_invariants_adjointModule_of_hasScalarCentralizer⟩
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj (scalarAdjointLinearMap_injective ρ₀), Module.finrank_self,
    hdim]

end AdjointInvariants

/-! ### 2. Continuous Dual-Number Lifts and Framed Tangent Space Isomorphism -/

section FramedTangentIso

variable {k : Type v} [Field k]
  {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {n : Type un} [Fintype n] [DecidableEq n]

private theorem dualNumbers_augmentation_toRingHom_eq {O : Type u} [CommRing O] [Algebra O k] :
    ((ArtinLocalAlg.dualNumbers O k).augmentation.toRingHom : k[ε] →+* k) =
      (TrivSqZeroExt.fstHom k k k).toRingHom :=
  congrArg AlgHom.toRingHom (ArtinLocalAlg.augmentation_dualNumbers (Λ := O) (k := k))

private theorem isLocallyConstant_prodMk {X α β : Type*} [TopologicalSpace X]
    {f : X → α} {g : X → β} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    IsLocallyConstant (fun x ↦ (f x, g x)) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨U, hU, hxU, hfU⟩ := hf.exists_open x
  obtain ⟨V, hV, hxV, hgV⟩ := hg.exists_open x
  exact ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, fun y hy ↦ Prod.ext (hfU y hy.1) (hgV y hy.2)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Underlying set of the kernel of `GeneralLinearGroup.infinitesimalLiftOfCocycle hc`:
$\ker(\rho_c) = \ker(\rho_0) \cap c^{-1}(0)$. -/
theorem coe_ker_infinitesimalLiftOfCocycle {ρ₀ : G →* GeneralLinearGroup n k}
    {c : G → Matrix n n k} (hc : GeneralLinearGroup.IsAdjointCocycle ρ₀ c) :
    ((GeneralLinearGroup.infinitesimalLiftOfCocycle hc).ker : Set G) =
      (ρ₀.ker : Set G) ∩ c ⁻¹' {0} := by
  ext g
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff]
  refine ⟨fun hg ↦ ?_, fun ⟨hg0, hc0⟩ ↦ ?_⟩
  · have hρ0 : ρ₀ g = 1 := by
      have hfst := GeneralLinearGroup.map_fstHom_infinitesimalLiftOfCocycle_apply hc g
      rw [hg, map_one] at hfst
      exact hfst.symm
    rw [GeneralLinearGroup.infinitesimalLiftOfCocycle_apply, hρ0, map_one, mul_one] at hg
    exact ⟨hρ0, GeneralLinearGroup.oneAddEps_injective
      (hg.trans GeneralLinearGroup.oneAddEps_zero.symm)⟩
  · rw [GeneralLinearGroup.infinitesimalLiftOfCocycle_apply, hc0,
      GeneralLinearGroup.oneAddEps_zero, hg0, map_one, one_mul]

/-- For a continuous residual representation `ρ₀` and any adjoint $1$-cocycle `c`, the kernel of
`infinitesimalLiftOfCocycle hc` is open in `G` if and only if `c` is locally constant. -/
theorem isOpen_ker_infinitesimalLiftOfCocycle_iff (ρ₀ : ContinuousResidualRep G n k)
    {c : G → Matrix n n k} (hc : GeneralLinearGroup.IsAdjointCocycle ρ₀.hom c) :
    IsOpen ((GeneralLinearGroup.infinitesimalLiftOfCocycle hc).ker : Set G) ↔
      IsLocallyConstant c := by
  refine ⟨fun hopen ↦ ?_, fun hlc ↦ ?_⟩
  · have hlift_lc := (isLocallyConstant_monoidHom_iff_isOpen_ker _).mpr hopen
    have hρ₀_lc := (isLocallyConstant_monoidHom_iff_isOpen_ker ρ₀.hom).mpr ρ₀.isOpen_ker
    rw [← GeneralLinearGroup.adjointCocycleOfLift_infinitesimalLiftOfCocycle hc]
    exact (isLocallyConstant_prodMk hlift_lc hρ₀_lc).comp fun p ↦
      (((p.1 * GeneralLinearGroup.map (TrivSqZeroExt.inlHom k k) p.2⁻¹ :
          GeneralLinearGroup n k[ε]) : Matrix n n k[ε])).map TrivSqZeroExt.snd
  · rw [coe_ker_infinitesimalLiftOfCocycle hc]
    exact ρ₀.isOpen_ker.inter (hlc.isOpen_fiber 0)

omit [IsTopologicalGroup G] in
/-- Every continuous $1$-cocycle `z : ContZ1 k G (AdjointModule ρ₀)` satisfies
`GeneralLinearGroup.IsAdjointCocycle` on underlying matrices. -/
theorem isAdjointCocycle_of_contZ1 {ρ₀ : G →* GeneralLinearGroup n k}
    (z : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀)) :
    GeneralLinearGroup.IsAdjointCocycle ρ₀ (fun g ↦ (z.1 g).toMatrix) :=
  GeneralLinearGroup.isAdjointCocycle_iff.mpr fun g h ↦
    congrArg GaloisDeformation.AdjointModule.toMatrix (z.2.2 g h)

/-- Explicit continuous dual-number framed lift $\rho_z(g) = (I_n + \varepsilon z(g))\bar{\rho}(g)$
associated to `z : ContZ1 k G (AdjointModule ρ₀.hom)`. -/
def contFramedDualLiftOfCocycle (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k)
    (z : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :
    ContFramedLift ρ₀ (ArtinLocalAlg.dualNumbers O k) where
  toFramedLift :=
    { hom := GeneralLinearGroup.infinitesimalLiftOfCocycle (isAdjointCocycle_of_contZ1 z)
      augmentation_map := fun g ↦ by
        rw [dualNumbers_augmentation_toRingHom_eq (O := O)]
        exact GeneralLinearGroup.map_fstHom_infinitesimalLiftOfCocycle_apply _ g }
  isOpen_ker := (isOpen_ker_infinitesimalLiftOfCocycle_iff ρ₀ (isAdjointCocycle_of_contZ1 z)).mpr
    (z.2.1.comp GaloisDeformation.AdjointModule.toMatrix)

/-- Pointwise formula for `(contFramedDualLiftOfCocycle O ρ₀ z).hom g` in `GL_n(k[ε])`. -/
@[scoped simp] theorem contFramedDualLiftOfCocycle_hom_apply (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k)
    (z : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) (g : G) :
    ((contFramedDualLiftOfCocycle O ρ₀ z).hom g : GeneralLinearGroup n k[ε]) =
      GeneralLinearGroup.oneAddEps (z.1 g).toMatrix *
        GeneralLinearGroup.map (TrivSqZeroExt.inlHom k k) (ρ₀.hom g) := rfl

/-- At `z = 0`, `contFramedDualLiftOfCocycle O ρ₀ 0` equals the zero-section lift over `k[ε]`. -/
@[simp] theorem contFramedDualLiftOfCocycle_zero (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) :
    contFramedDualLiftOfCocycle O ρ₀ 0 =
      ContFramedLift.map (ArtinLocalAlg.fromResidueDualNumbers O k)
        (residueContFramedLift O ρ₀) :=
  ContFramedLift.ext <| MonoidHom.ext fun g ↦ Units.ext <| Matrix.ext fun i j ↦ by
    change ((GeneralLinearGroup.oneAddEps (0 : Matrix n n k) *
        GeneralLinearGroup.map (TrivSqZeroExt.inlHom k k) (ρ₀.hom g) :
          GeneralLinearGroup n k[ε]).val i j : k[ε]) =
      (((ContFramedLift.map (ArtinLocalAlg.fromResidueDualNumbers O k)
          (residueContFramedLift O ρ₀)).hom g).val i j : k[ε])
    rw [GeneralLinearGroup.oneAddEps_zero, one_mul, ContFramedLift.map_hom_apply,
      residueContFramedLift_hom_apply]
    exact (ArtinLocalAlg.fromResidueDualNumbers_hom_left_hom_apply (Λ := O) (k := k)
      ((ρ₀.hom g).val i j : (ArtinLocalAlg.residue O k).obj.left)).symm

omit [IsTopologicalGroup G] in
/-- Every continuous framed lift over `ArtinLocalAlg.dualNumbers O k` is an infinitesimal lift of
`ρ₀.hom`. -/
theorem isInfinitesimalLift_contFramedDualLift {O : Type u} [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k)
    (ρ : ContFramedLift ρ₀ (ArtinLocalAlg.dualNumbers O k)) :
    GeneralLinearGroup.IsInfinitesimalLift ρ₀.hom ρ.hom :=
  GeneralLinearGroup.isInfinitesimalLift_iff.mpr fun g ↦ by
    have haug := ρ.augmentation_map g
    rwa [dualNumbers_augmentation_toRingHom_eq (O := O)] at haug

/-- Extracts the continuous adjoint $1$-cocycle `z : ContZ1 k G (AdjointModule ρ₀.hom)` from any
continuous dual-number lift `ρ : ContFramedLift ρ₀ (ArtinLocalAlg.dualNumbers O k)`. -/
def contCocycleOfContFramedDualLift {O : Type u} [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k)
    (ρ : ContFramedLift ρ₀ (ArtinLocalAlg.dualNumbers O k)) :
    ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom) :=
  have hinf := isInfinitesimalLift_contFramedDualLift ρ₀ ρ
  have hc := GeneralLinearGroup.isAdjointCocycle_adjointCocycleOfLift hinf
  have hlc : IsLocallyConstant (GeneralLinearGroup.adjointCocycleOfLift ρ₀.hom ρ.hom) := by
    refine (isOpen_ker_infinitesimalLiftOfCocycle_iff ρ₀ hc).mp ?_
    rw [GeneralLinearGroup.infinitesimalLiftOfCocycle_adjointCocycleOfLift hinf]
    exact ρ.isOpen_ker
  ⟨fun g ↦ GaloisDeformation.AdjointModule.ofMatrix
      (GeneralLinearGroup.adjointCocycleOfLift ρ₀.hom ρ.hom g),
    hlc.comp GaloisDeformation.AdjointModule.ofMatrix,
    fun g h ↦ GaloisDeformation.AdjointModule.ext (hc g h)⟩

/-- Pointwise matrix evaluation of `contCocycleOfContFramedDualLift`. -/
@[scoped simp] theorem toMatrix_contCocycleOfContFramedDualLift_apply {O : Type u} [CommRing O]
    [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    (ρ : ContFramedLift ρ₀ (ArtinLocalAlg.dualNumbers O k)) (g : G) :
    ((contCocycleOfContFramedDualLift ρ₀ ρ).1 g).toMatrix =
      GeneralLinearGroup.adjointCocycleOfLift ρ₀.hom ρ.hom g := rfl

/-- Left inverse: extracting the cocycle of `contFramedDualLiftOfCocycle O ρ₀ z` recovers `z`. -/
@[simp] theorem contCocycleOfContFramedDualLift_contFramedDualLiftOfCocycle {O : Type u}
    [CommRing O] [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    (z : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :
    contCocycleOfContFramedDualLift ρ₀ (contFramedDualLiftOfCocycle O ρ₀ z) = z :=
  Subtype.ext <| funext fun g ↦ GaloisDeformation.AdjointModule.ext <|
    congrFun (GeneralLinearGroup.adjointCocycleOfLift_infinitesimalLiftOfCocycle
      (isAdjointCocycle_of_contZ1 z)) g

/-- Right inverse: rebuilding the lift from `contCocycleOfContFramedDualLift ρ₀ ρ` recovers `ρ`. -/
@[simp] theorem contFramedDualLiftOfCocycle_contCocycleOfContFramedDualLift {O : Type u}
    [CommRing O] [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    (ρ : ContFramedLift ρ₀ (ArtinLocalAlg.dualNumbers O k)) :
    contFramedDualLiftOfCocycle O ρ₀ (contCocycleOfContFramedDualLift ρ₀ ρ) = ρ :=
  ContFramedLift.ext (GeneralLinearGroup.infinitesimalLiftOfCocycle_adjointCocycleOfLift
    (isInfinitesimalLift_contFramedDualLift ρ₀ ρ))

private theorem fst_contFramedDualLiftOfCocycle_apply {O : Type u} [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k)
    (z : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) (g : G) (i j : n) :
    (((contFramedDualLiftOfCocycle O ρ₀ z).hom g).val i j : k[ε]).fst = (ρ₀.hom g).val i j :=
  congrArg (fun M : GeneralLinearGroup n k ↦ M.val i j)
    (GeneralLinearGroup.map_fstHom_infinitesimalLiftOfCocycle_apply
      (isAdjointCocycle_of_contZ1 z) g)

private theorem snd_contFramedDualLiftOfCocycle_apply {O : Type u} [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k)
    (z : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) (g : G) (i j : n) :
    (((contFramedDualLiftOfCocycle O ρ₀ z).hom g).val i j : k[ε]).snd =
      ((z.1 g).toMatrix * (ρ₀.hom g).val) i j := by
  change ((((1 : Matrix n n k[ε]) + (z.1 g).toMatrix.map (TrivSqZeroExt.inr : k → k[ε])) *
      (ρ₀.hom g).val.map (TrivSqZeroExt.inl : k → k[ε])) i j).snd = _
  rw [add_mul, one_mul, Matrix.add_apply, TrivSqZeroExt.snd_add, Matrix.map_apply,
    TrivSqZeroExt.snd_inl, zero_add, Matrix.mul_apply, Matrix.mul_apply, TrivSqZeroExt.snd_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- **Mazur's continuous framed tangent isomorphism**: canonical $k$-linear isomorphism
$Z^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho}) \simeq_k t_{D^\square_{\bar{\rho}}}$ sending $z$
to $\rho_z(g) = (I_n + \varepsilon z(g))\bar{\rho}(g)$. -/
noncomputable def contFramedTangentLinearEquiv (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) :
    ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom) ≃ₗ[k]
      TauCeti.Deformation.TangentSpace (contFramedDeformationFunctor O ρ₀) where
  toFun z := ⟨contFramedDualLiftOfCocycle O ρ₀ z⟩
  invFun v := contCocycleOfContFramedDualLift ρ₀ v.val
  map_add' z₁ z₂ := by
    let F := contFramedDeformationFunctor O ρ₀
    let D := ArtinLocalAlg.dualNumbers O k
    let ρ₁ := contFramedDualLiftOfCocycle O ρ₀ z₁
    let ρ₂ := contFramedDualLiftOfCocycle O ρ₀ z₂
    let v₁ : TangentSpace F := ⟨ρ₁⟩
    let v₂ : TangentSpace F := ⟨ρ₂⟩
    let w := (contFramedPullbackEquiv ρ₀ (ArtinLocalAlg.toResidue D) (ArtinLocalAlg.toResidue D)
      (ArtinLocalAlg.toResidue_surjective D)).symm ⟨(ρ₁, ρ₂), Subsingleton.elim _ _⟩
    have hw₁ : F.map (ArtinLocalAlg.pullbackFst _ _ _) w = v₁.val :=
      contFramedPullbackEquiv_symm_fst ρ₀ _ _ _ ⟨(ρ₁, ρ₂), Subsingleton.elim _ _⟩
    have hw₂ : F.map (ArtinLocalAlg.pullbackSnd _ _ _) w = v₂.val :=
      contFramedPullbackEquiv_symm_snd ρ₀ _ _ _ ⟨(ρ₁, ρ₂), Subsingleton.elim _ _⟩
    have hadd_tan : (v₁ + v₂).val = F.map (ArtinLocalAlg.addDualNumbers O k) w :=
      TangentSpace.add_val_of_map F hw₁ hw₂
    apply TangentSpace.ext
    change contFramedDualLiftOfCocycle O ρ₀ (z₁ + z₂) = (v₁ + v₂).val
    rw [hadd_tan]
    refine ContFramedLift.ext <| MonoidHom.ext fun g ↦ Units.ext <| Matrix.ext fun i j ↦ ?_
    let xpb : (ArtinLocalAlg.dualNumbersPullback O k).obj.left := (w.hom g).val i j
    have h1 : (xpb.1.1 : k[ε]) = ((ρ₁.hom g).val i j : k[ε]) := by
      have hm : (((ContFramedLift.map (ArtinLocalAlg.dualNumbersPullbackFst O k) w).hom g).val
          i j : k[ε]) = (xpb.1.1 : k[ε]) := by
        rw [ContFramedLift.map_hom_apply]
        exact ArtinLocalAlg.dualNumbersPullbackFst_hom_left_hom_apply xpb
      exact hm.symm.trans (congrArg (fun ρ : ContFramedLift ρ₀ D ↦ ((ρ.hom g).val i j : k[ε])) hw₁)
    have h2 : (xpb.1.2 : k[ε]) = ((ρ₂.hom g).val i j : k[ε]) := by
      have hm : (((ContFramedLift.map (ArtinLocalAlg.dualNumbersPullbackSnd O k) w).hom g).val
          i j : k[ε]) = (xpb.1.2 : k[ε]) := by
        rw [ContFramedLift.map_hom_apply]
        exact ArtinLocalAlg.dualNumbersPullbackSnd_hom_left_hom_apply xpb
      exact hm.symm.trans (congrArg (fun ρ : ContFramedLift ρ₀ D ↦ ((ρ.hom g).val i j : k[ε])) hw₂)
    have hadd : (((ContFramedLift.map (ArtinLocalAlg.addDualNumbers O k) w).hom g).val i j : k[ε]) =
        ((ArtinLocalAlg.addDualNumbers O k).hom.left.hom xpb : k[ε]) := by
      rw [ContFramedLift.map_hom_apply]
      rfl
    change ((contFramedDualLiftOfCocycle O ρ₀ (z₁ + z₂)).hom g).val i j =
      ((ContFramedLift.map (ArtinLocalAlg.addDualNumbers O k) w).hom g).val i j
    rw [hadd, ArtinLocalAlg.addDualNumbers_hom_left_hom_apply, h1, h2]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_contFramedDualLiftOfCocycle_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero]
      exact (fst_contFramedDualLiftOfCocycle_apply ρ₀ z₁ g i j).symm
    · rw [snd_contFramedDualLiftOfCocycle_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add]
      change (((z₁.1 g).toMatrix + (z₂.1 g).toMatrix) * (ρ₀.hom g).val) i j = _
      rw [Matrix.add_mul, Matrix.add_apply]
      exact congrArg₂ (· + ·) (snd_contFramedDualLiftOfCocycle_apply ρ₀ z₁ g i j).symm
        (snd_contFramedDualLiftOfCocycle_apply ρ₀ z₂ g i j).symm
  map_smul' c z := by
    let F := contFramedDeformationFunctor O ρ₀
    let v : TangentSpace F := ⟨contFramedDualLiftOfCocycle O ρ₀ z⟩
    have hsmul_tan : (c • v).val = F.map (ArtinLocalAlg.scaleDualNumbers O c) v.val :=
      TangentSpace.smul_val c v
    rw [RingHom.id_apply]
    apply TangentSpace.ext
    change contFramedDualLiftOfCocycle O ρ₀ (c • z) = (c • v).val
    rw [hsmul_tan]
    refine ContFramedLift.ext <| MonoidHom.ext fun g ↦ Units.ext <| Matrix.ext fun i j ↦ ?_
    let xd : (ArtinLocalAlg.dualNumbers O k).obj.left :=
      ((contFramedDualLiftOfCocycle O ρ₀ z).hom g).val i j
    have hsc : (((ContFramedLift.map (ArtinLocalAlg.scaleDualNumbers O c)
        (contFramedDualLiftOfCocycle O ρ₀ z)).hom g).val i j : k[ε]) =
        ((ArtinLocalAlg.scaleDualNumbers O c).hom.left.hom xd : k[ε]) := by
      rw [ContFramedLift.map_hom_apply]
      rfl
    change ((contFramedDualLiftOfCocycle O ρ₀ (c • z)).hom g).val i j =
      ((ContFramedLift.map (ArtinLocalAlg.scaleDualNumbers O c)
        (contFramedDualLiftOfCocycle O ρ₀ z)).hom g).val i j
    rw [hsc, ArtinLocalAlg.scaleDualNumbers_apply_inl_add_inr]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_contFramedDualLiftOfCocycle_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero]
      exact (fst_contFramedDualLiftOfCocycle_apply ρ₀ z g i j).symm
    · rw [snd_contFramedDualLiftOfCocycle_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add]
      change ((c • (z.1 g).toMatrix) * (ρ₀.hom g).val) i j = c * (xd : k[ε]).snd
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      exact congrArg (c * ·) (snd_contFramedDualLiftOfCocycle_apply ρ₀ z g i j).symm
  left_inv := contCocycleOfContFramedDualLift_contFramedDualLiftOfCocycle ρ₀
  right_inv v := TangentSpace.ext (contFramedDualLiftOfCocycle_contCocycleOfContFramedDualLift ρ₀
    v.val)

/-- Underlying dual-number lift of `contFramedTangentLinearEquiv O ρ₀ z`. -/
@[scoped simp] theorem contFramedTangentLinearEquiv_apply_val (O : Type u) [CommRing O]
    [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    (z : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :
    (contFramedTangentLinearEquiv O ρ₀ z).val = contFramedDualLiftOfCocycle O ρ₀ z := rfl

/-- Underlying group homomorphism of `contFramedTangentLinearEquiv O ρ₀ z` at `g : G`. -/
@[scoped simp] theorem contFramedTangentLinearEquiv_apply_hom (O : Type u) [CommRing O]
    [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    (z : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) (g : G) :
    (((contFramedTangentLinearEquiv O ρ₀ z).val :
        ContFramedLift ρ₀ (ArtinLocalAlg.dualNumbers O k)).hom g : GeneralLinearGroup n k[ε]) =
      GeneralLinearGroup.oneAddEps (z.1 g).toMatrix *
        GeneralLinearGroup.map (TrivSqZeroExt.inlHom k k) (ρ₀.hom g) := rfl

/-- Explicit `fromResidueDualNumbers` formula for `contFramedTangentLinearEquiv`. -/
theorem contFramedTangentLinearEquiv_apply_fromResidueDualNumbers (O : Type u) [CommRing O]
    [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    (z : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) (g : G) :
    (((contFramedTangentLinearEquiv O ρ₀ z).val :
        ContFramedLift ρ₀ (ArtinLocalAlg.dualNumbers O k)).hom g : GeneralLinearGroup n k[ε]) =
      GeneralLinearGroup.oneAddEps (z.1 g).toMatrix *
        show GeneralLinearGroup n k[ε] from
          (ContFramedLift.map (ArtinLocalAlg.fromResidueDualNumbers O k)
            (residueContFramedLift O ρ₀)).hom g := by
  rw [contFramedTangentLinearEquiv_apply_hom]
  refine congrArg (GeneralLinearGroup.oneAddEps (z.1 g).toMatrix * ·)
    (Units.ext (Matrix.ext fun r s ↦ ?_))
  have hmap := congrArg (fun M : GeneralLinearGroup n (ArtinLocalAlg.dualNumbers O k).obj.left ↦
      (M.val r s : k[ε]))
    (ContFramedLift.map_hom_apply (ArtinLocalAlg.fromResidueDualNumbers O k)
      (residueContFramedLift O ρ₀) g)
  rw [residueContFramedLift_hom_apply] at hmap
  exact (ArtinLocalAlg.fromResidueDualNumbers_hom_left_hom_apply (Λ := O) (k := k)
    ((ρ₀.hom g).val r s : (ArtinLocalAlg.residue O k).obj.left)).symm.trans hmap.symm

/-- Inverse evaluation of `contFramedTangentLinearEquiv O ρ₀`. -/
@[scoped simp] theorem contFramedTangentLinearEquiv_symm_apply (O : Type u) [CommRing O]
    [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    (v : TauCeti.Deformation.TangentSpace (contFramedDeformationFunctor O ρ₀)) :
    (contFramedTangentLinearEquiv O ρ₀).symm v = contCocycleOfContFramedDualLift ρ₀ v.val := rfl

/-- Pointwise matrix evaluation of `(contFramedTangentLinearEquiv O ρ₀).symm`. -/
theorem toMatrix_contFramedTangentLinearEquiv_symm_apply (O : Type u) [CommRing O]
    [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    (v : TauCeti.Deformation.TangentSpace (contFramedDeformationFunctor O ρ₀)) (g : G) :
    (((contFramedTangentLinearEquiv O ρ₀).symm v).1 g).toMatrix =
      GeneralLinearGroup.adjointCocycleOfLift ρ₀.hom
        (v.val : ContFramedLift ρ₀ (ArtinLocalAlg.dualNumbers O k)).hom g := rfl

end FramedTangentIso

/-! ### 3. Strict Equivalence Characterization and Unframed Tangent Space Isomorphism -/

section UnframedTangentIso

variable {k : Type v} [Field k]
  {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {n : Type un} [Fintype n] [DecidableEq n]

/-- Element $I_n + \varepsilon X \in \widehat{\mathrm{GL}}_n(k[\varepsilon])$ attached to a matrix
`X : Matrix n n k`. -/
def dualOneAddEpsKer (O : Type u) [CommRing O] [Algebra O k] (X : Matrix n n k) :
    GaloisDeformation.kerAugmentationGL n (ArtinLocalAlg.dualNumbers O k) :=
  let uD : GeneralLinearGroup n (ArtinLocalAlg.dualNumbers O k).obj.left :=
    GeneralLinearGroup.oneAddEps X
  ⟨uD, by
    rw [GaloisDeformation.mem_kerAugmentationGL_iff_map]
    change GeneralLinearGroup.map
      ((ArtinLocalAlg.dualNumbers O k).augmentation.toRingHom : k[ε] →+* k)
      (GeneralLinearGroup.oneAddEps X) = 1
    rw [dualNumbers_augmentation_toRingHom_eq (O := O)]
    exact GeneralLinearGroup.map_fstHom_oneAddEps X⟩

/-- Underlying element of `GL_n(k[ε])` for `dualOneAddEpsKer O X` is `oneAddEps X`. -/
@[scoped simp] theorem coe_dualOneAddEpsKer (O : Type u) [CommRing O] [Algebra O k]
    (X : Matrix n n k) :
    ((dualOneAddEpsKer O X :
        GaloisDeformation.kerAugmentationGL n (ArtinLocalAlg.dualNumbers O k)).1 :
      GeneralLinearGroup n k[ε]) = GeneralLinearGroup.oneAddEps X := rfl

/-- Explicit bijection `Matrix n n k ≃ kerAugmentationGL n (ArtinLocalAlg.dualNumbers O k)`
sending $X \mapsto I_n + \varepsilon X$. -/
def dualOneAddEpsKerEquiv (O : Type u) [CommRing O] [Algebra O k] :
    Matrix n n k ≃ GaloisDeformation.kerAugmentationGL n (ArtinLocalAlg.dualNumbers O k) where
  toFun := dualOneAddEpsKer O
  invFun u :=
    let uGL : GeneralLinearGroup n k[ε] := u.1
    (uGL : Matrix n n k[ε]).map TrivSqZeroExt.snd
  left_inv X := GeneralLinearGroup.snd_map_val_oneAddEps X
  right_inv u := by
    apply Subtype.ext
    let uGL : GeneralLinearGroup n k[ε] := u.1
    have hu : GeneralLinearGroup.map (TrivSqZeroExt.fstHom k k k : k[ε] →+* k) uGL = 1 := by
      have hm : GeneralLinearGroup.map
          ((ArtinLocalAlg.dualNumbers O k).augmentation.toRingHom : k[ε] →+* k) uGL = 1 :=
        GaloisDeformation.mem_kerAugmentationGL_iff_map.mp u.2
      rwa [dualNumbers_augmentation_toRingHom_eq (O := O)] at hm
    exact (GeneralLinearGroup.eq_oneAddEps_map_snd_of_map_fstHom_eq_one hu).symm

/-- Forward evaluation of `dualOneAddEpsKerEquiv O`. -/
@[simp] theorem dualOneAddEpsKerEquiv_apply (O : Type u) [CommRing O] [Algebra O k]
    (X : Matrix n n k) : dualOneAddEpsKerEquiv O X = dualOneAddEpsKer O X := rfl

/-- Exact coboundary shift formula for conjugation by $I_n + \varepsilon X$:
$(I_n + \varepsilon X) \cdot \rho_z = \rho_{z - d^0(X)}$. -/
@[scoped simp] theorem dualOneAddEpsKer_smul_contFramedDualLiftOfCocycle (O : Type u) [CommRing O]
    [Algebra O k] (ρ₀ : ContinuousResidualRep G n k) (X : Matrix n n k)
    (z : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :
    dualOneAddEpsKer O X • contFramedDualLiftOfCocycle O ρ₀ z =
      contFramedDualLiftOfCocycle O ρ₀
        (z - contOneCoboundaryLinearMap k G (GaloisDeformation.AdjointModule ρ₀.hom) ⟨X⟩) := by
  refine ContFramedLift.ext <| MonoidHom.ext fun g ↦ ?_
  change ((dualOneAddEpsKer O X • contFramedDualLiftOfCocycle O ρ₀ z).hom g :
      GeneralLinearGroup n k[ε]) =
    ((contFramedDualLiftOfCocycle O ρ₀
        (z - contOneCoboundaryLinearMap k G (GaloisDeformation.AdjointModule ρ₀.hom) ⟨X⟩)).hom g :
      GeneralLinearGroup n k[ε])
  rw [ContFramedLift.smul_hom_apply]
  change GeneralLinearGroup.oneAddEps X *
      (GeneralLinearGroup.oneAddEps (z.1 g).toMatrix *
        GeneralLinearGroup.map (TrivSqZeroExt.inlHom k k) (ρ₀.hom g)) *
      (GeneralLinearGroup.oneAddEps X)⁻¹ = _
  rw [GeneralLinearGroup.inv_oneAddEps, contFramedDualLiftOfCocycle_hom_apply,
    mul_assoc (GeneralLinearGroup.oneAddEps X),
    mul_assoc (GeneralLinearGroup.oneAddEps (z.1 g).toMatrix),
    GeneralLinearGroup.map_inlHom_mul_oneAddEps,
    ← mul_assoc (GeneralLinearGroup.oneAddEps (z.1 g).toMatrix),
    GeneralLinearGroup.oneAddEps_mul_oneAddEps,
    ← mul_assoc (GeneralLinearGroup.oneAddEps X),
    GeneralLinearGroup.oneAddEps_mul_oneAddEps]
  refine congrArg (GeneralLinearGroup.oneAddEps · *
    GeneralLinearGroup.map (TrivSqZeroExt.inlHom k k) (ρ₀.hom g)) ?_
  change X + ((z.1 g).toMatrix +
      (ρ₀.hom g : Matrix n n k) * (-X) * (↑(ρ₀.hom g)⁻¹ : Matrix n n k)) =
    (z.1 g - ((contOneCoboundaryLinearMap k G (GaloisDeformation.AdjointModule ρ₀.hom) ⟨X⟩).1
      g)).toMatrix
  rw [coe_contOneCoboundaryLinearMap_apply, GaloisDeformation.AdjointModule.toMatrix_sub,
    GaloisDeformation.AdjointModule.toMatrix_sub, GaloisDeformation.AdjointModule.smul_toMatrix,
    GaloisDeformation.AdjointModule.toMatrix_ofMatrix, Matrix.mul_neg, Matrix.neg_mul]
  abel

/-- Two continuous dual-number lifts `contFramedDualLiftOfCocycle O ρ₀ z₁` and
`contFramedDualLiftOfCocycle O ρ₀ z₂` are strictly equivalent iff
$z_2 - z_1 \in B^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho})$. -/
theorem areContStrictlyEquivalent_contFramedDualLiftOfCocycle_iff (O : Type u) [CommRing O]
    [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    (z₁ z₂ : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :
    AreContStrictlyEquivalent (contFramedDualLiftOfCocycle O ρ₀ z₁)
        (contFramedDualLiftOfCocycle O ρ₀ z₂) ↔
      z₂ - z₁ ∈ ContB1 k G (GaloisDeformation.AdjointModule ρ₀.hom) := by
  rw [areContStrictlyEquivalent_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · obtain ⟨X, rfl⟩ := (dualOneAddEpsKerEquiv O).surjective u
    rw [dualOneAddEpsKerEquiv_apply, dualOneAddEpsKer_smul_contFramedDualLiftOfCocycle] at hu
    have hz : z₁ - contOneCoboundaryLinearMap k G (GaloisDeformation.AdjointModule ρ₀.hom) ⟨X⟩ =
        z₂ := by
      have hinj := congrArg (contCocycleOfContFramedDualLift ρ₀) hu
      rwa [contCocycleOfContFramedDualLift_contFramedDualLiftOfCocycle,
        contCocycleOfContFramedDualLift_contFramedDualLiftOfCocycle] at hinj
    refine ⟨-⟨X⟩, ?_⟩
    rw [map_neg, ← hz]
    abel
  · refine ⟨dualOneAddEpsKer O (-m.toMatrix), ?_⟩
    rw [dualOneAddEpsKer_smul_contFramedDualLiftOfCocycle]
    refine congrArg (contFramedDualLiftOfCocycle O ρ₀) ?_
    have hm_neg : (⟨-m.toMatrix⟩ : GaloisDeformation.AdjointModule ρ₀.hom) = -m := rfl
    rw [hm_neg, map_neg, sub_neg_eq_add, hm, add_sub_cancel]

/-- Strict equivalence characterization on `contFramedTangentLinearEquiv`. -/
theorem areContStrictlyEquivalent_contFramedTangent_iff (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k)
    (z₁ z₂ : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :
    AreContStrictlyEquivalent (contFramedTangentLinearEquiv O ρ₀ z₁).val
        (contFramedTangentLinearEquiv O ρ₀ z₂).val ↔
      z₂ - z₁ ∈ ContB1 k G (GaloisDeformation.AdjointModule ρ₀.hom) :=
  areContStrictlyEquivalent_contFramedDualLiftOfCocycle_iff O ρ₀ z₁ z₂

/-- The differential `schlessingerDifferential (toContDeformationNatTrans O ρ₀)` is surjective. -/
theorem surjective_schlessingerDifferential_toContDeformation (O : Type u) [CommRing O]
    [Algebra O k] (ρ₀ : ContinuousResidualRep G n k) :
    Function.Surjective (schlessingerDifferential (toContDeformationNatTrans O ρ₀)) :=
  surjective_schlessingerDifferential_of_isFormallySmoothNatTrans (toContDeformationNatTrans O ρ₀)

/-- Kernel of `schlessingerDifferential (toContDeformationNatTrans O ρ₀)` precomposed with
`contFramedTangentLinearEquiv`. -/
theorem ker_toContDeformation_comp_contFramedTangent (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) :
    LinearMap.ker ((schlessingerDifferential (toContDeformationNatTrans O ρ₀)).comp
        (contFramedTangentLinearEquiv O ρ₀).toLinearMap) =
      contOneCoboundarySubmodule k G (GaloisDeformation.AdjointModule ρ₀.hom) := by
  let Φ := (schlessingerDifferential (toContDeformationNatTrans O ρ₀)).comp
    (contFramedTangentLinearEquiv O ρ₀).toLinearMap
  ext z
  rw [LinearMap.mem_ker]
  have h0 : Φ z = 0 ↔ Φ 0 = Φ z := by rw [map_zero, eq_comm]
  rw [h0, TangentSpace.ext_iff]
  change ContDeformation.mk (contFramedDualLiftOfCocycle O ρ₀ 0) =
      ContDeformation.mk (contFramedDualLiftOfCocycle O ρ₀ z) ↔
    z ∈ contOneCoboundarySubmodule k G (GaloisDeformation.AdjointModule ρ₀.hom)
  rw [ContDeformation.mk_eq_mk_iff, areContStrictlyEquivalent_contFramedDualLiftOfCocycle_iff,
    sub_zero]

/-- The kernel of `schlessingerDifferential (toContDeformationNatTrans O ρ₀)` is the image of
$B^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho})$ under `contFramedTangentLinearEquiv`. -/
theorem ker_schlessingerDifferential_toContDeformation (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) :
    LinearMap.ker (schlessingerDifferential (toContDeformationNatTrans O ρ₀)) =
      (contOneCoboundarySubmodule k G (GaloisDeformation.AdjointModule ρ₀.hom)).map
        (contFramedTangentLinearEquiv O ρ₀).toLinearMap := by
  ext v
  obtain ⟨z, rfl⟩ := (contFramedTangentLinearEquiv O ρ₀).surjective v
  rw [LinearMap.mem_ker, Submodule.mem_map]
  refine ⟨fun hv ↦ ⟨z, ?_, rfl⟩, fun ⟨z', hz', heq⟩ ↦ ?_⟩
  · rw [← ker_toContDeformation_comp_contFramedTangent O ρ₀, LinearMap.mem_ker]
    exact hv
  · obtain rfl : z' = z := (contFramedTangentLinearEquiv O ρ₀).injective heq
    rwa [← ker_toContDeformation_comp_contFramedTangent O ρ₀, LinearMap.mem_ker] at hz'

/-- **Mazur's continuous unframed tangent isomorphism**: canonical $k$-linear isomorphism
$H^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho}) \simeq_k t_{D_{\bar{\rho}}}$ descending
`contFramedTangentLinearEquiv` along `contH1Mk` and `toContDeformationNatTrans`. -/
noncomputable def contDeformationTangentLinearEquiv (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) :
    ContH1 k G (GaloisDeformation.AdjointModule ρ₀.hom) ≃ₗ[k]
      TauCeti.Deformation.TangentSpace (contDeformationFunctor O ρ₀) :=
  (Submodule.quotEquivOfEq
    (contOneCoboundarySubmodule k G (GaloisDeformation.AdjointModule ρ₀.hom))
    (LinearMap.ker ((schlessingerDifferential (toContDeformationNatTrans O ρ₀)).comp
      (contFramedTangentLinearEquiv O ρ₀).toLinearMap))
    (ker_toContDeformation_comp_contFramedTangent O ρ₀).symm).trans
    (((schlessingerDifferential (toContDeformationNatTrans O ρ₀)).comp
      (contFramedTangentLinearEquiv O ρ₀).toLinearMap).quotKerEquivOfSurjective
      ((surjective_schlessingerDifferential_toContDeformation O ρ₀).comp
        (contFramedTangentLinearEquiv O ρ₀).surjective))

/-- Evaluation of `contDeformationTangentLinearEquiv O ρ₀` on a cocycle class `contH1Mk ... z`. -/
@[simp] theorem contDeformationTangentLinearEquiv_mk (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k)
    (z : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :
    contDeformationTangentLinearEquiv O ρ₀
        (contH1Mk k G (GaloisDeformation.AdjointModule ρ₀.hom) z) =
      schlessingerDifferential (toContDeformationNatTrans O ρ₀)
        (contFramedTangentLinearEquiv O ρ₀ z) := rfl

/-- Underlying `ContDeformation` value of `contDeformationTangentLinearEquiv O ρ₀` on `[z]`. -/
theorem contDeformationTangentLinearEquiv_mk_val (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k)
    (z : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :
    (contDeformationTangentLinearEquiv O ρ₀
        (contH1Mk k G (GaloisDeformation.AdjointModule ρ₀.hom) z)).val =
      ContDeformation.mk (contFramedDualLiftOfCocycle O ρ₀ z) := rfl

/-- Commutative square intertwining `contH1Mk` and
`schlessingerDifferential (toContDeformationNatTrans O ρ₀)`. -/
theorem contDeformationTangentLinearEquiv_comp_contH1Mk (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) :
    (contDeformationTangentLinearEquiv O ρ₀).toLinearMap.comp
        (contH1Mk k G (GaloisDeformation.AdjointModule ρ₀.hom)) =
      (schlessingerDifferential (toContDeformationNatTrans O ρ₀)).comp
        (contFramedTangentLinearEquiv O ρ₀).toLinearMap :=
  LinearMap.ext fun _ ↦ rfl

/-- Inverse evaluation of `contDeformationTangentLinearEquiv O ρ₀` on `⟨ContDeformation.mk ρ⟩`. -/
@[scoped simp] theorem contDeformationTangentLinearEquiv_symm_mk (O : Type u) [CommRing O]
    [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    (ρ : ContFramedLift ρ₀ (ArtinLocalAlg.dualNumbers O k)) :
    (contDeformationTangentLinearEquiv O ρ₀).symm ⟨ContDeformation.mk ρ⟩ =
      contH1Mk k G (GaloisDeformation.AdjointModule ρ₀.hom)
        ((contFramedTangentLinearEquiv O ρ₀).symm ⟨ρ⟩) := by
  apply (contDeformationTangentLinearEquiv O ρ₀).injective
  rw [LinearEquiv.apply_symm_apply, contDeformationTangentLinearEquiv_mk,
    LinearEquiv.apply_symm_apply]
  rfl

/-- The framing projection `toContDeformationNatTrans O ρ₀` is a miniversal hull if and only if
$B^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho}) = 0$. -/
theorem isMiniversalHull_toContDeformationNatTrans_iff (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) :
    IsMiniversalHull (toContDeformationNatTrans O ρ₀) ↔
      ContB1 k G (GaloisDeformation.AdjointModule ρ₀.hom) = ⊥ := by
  rw [isMiniversalHull_iff]
  refine ⟨fun ⟨_, hbij⟩ ↦ ?_, fun hbot ↦ ⟨inferInstance, ?_,
    surjective_schlessingerDifferential_toContDeformation O ρ₀⟩⟩
  · change contOneCoboundarySubmodule k G (GaloisDeformation.AdjointModule ρ₀.hom) = ⊥
    rw [← ker_toContDeformation_comp_contFramedTangent O ρ₀, LinearMap.ker_eq_bot]
    exact hbij.1.comp (contFramedTangentLinearEquiv O ρ₀).injective
  · have hbot' : contOneCoboundarySubmodule k G (GaloisDeformation.AdjointModule ρ₀.hom) = ⊥ :=
      hbot
    rw [← LinearMap.ker_eq_bot, ker_schlessingerDifferential_toContDeformation, hbot',
      Submodule.map_bot]

end UnframedTangentIso

/-! ### 4. Mazur's $\Phi_p$ Condition $(\mathrm{H}_3)$ and Relative Framing Dimension -/

section ConditionH3AndDimension

variable {k : Type v} [Field k]
  {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {n : Type un} [Fintype n] [DecidableEq n]

/-- Unconditional framed tangent dimension identity:
$\dim_k t_{D^\square_{\bar{\rho}}} = \dim_k Z^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho})$. -/
theorem finrank_tangentSpace_contFramedDeformationFunctor (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) :
    Module.finrank k (TauCeti.Deformation.TangentSpace (contFramedDeformationFunctor O ρ₀)) =
      Module.finrank k (ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
  (contFramedTangentLinearEquiv O ρ₀).symm.finrank_eq

/-- Unconditional unframed tangent dimension identity:
$\dim_k t_{D_{\bar{\rho}}} = \dim_k H^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho})$. -/
theorem finrank_tangentSpace_contDeformationFunctor (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) :
    Module.finrank k (TauCeti.Deformation.TangentSpace (contDeformationFunctor O ρ₀)) =
      Module.finrank k (ContH1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
  (contDeformationTangentLinearEquiv O ρ₀).symm.finrank_eq

/-- `HasSchlessingerH3 (contFramedDeformationFunctor O ρ₀)` holds iff
$Z^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho})$ is finite-dimensional over $k$. -/
theorem hasSchlessingerH3_contFramedDeformationFunctor_iff (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) :
    TauCeti.Deformation.HasSchlessingerH3 (contFramedDeformationFunctor O ρ₀) ↔
      Module.Finite k (ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
  ⟨fun h ↦ by
      have hfin := h.finite_tangentSpace
      exact Module.Finite.equiv (contFramedTangentLinearEquiv O ρ₀).symm,
    fun _ ↦ { finite_tangentSpace := Module.Finite.equiv (contFramedTangentLinearEquiv O ρ₀) }⟩

/-- `HasSchlessingerH3 (contDeformationFunctor O ρ₀)` holds iff
$H^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho})$ is finite-dimensional over $k$. -/
theorem hasSchlessingerH3_contDeformationFunctor_iff (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) :
    TauCeti.Deformation.HasSchlessingerH3 (contDeformationFunctor O ρ₀) ↔
      Module.Finite k (ContH1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
  ⟨fun h ↦ by
      have hfin := h.finite_tangentSpace
      exact Module.Finite.equiv (contDeformationTangentLinearEquiv O ρ₀).symm,
    fun _ ↦ { finite_tangentSpace := Module.Finite.equiv (contDeformationTangentLinearEquiv O ρ₀) }⟩

/-- Because $B^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho})$ is always finite-dimensional over $k$,
`contFramedDeformationFunctor O ρ₀` satisfies $(\mathrm{H}_3)$ iff `contDeformationFunctor O ρ₀`
satisfies $(\mathrm{H}_3)$. -/
theorem hasSchlessingerH3_contFramed_iff_contDeformation (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k) :
    TauCeti.Deformation.HasSchlessingerH3 (contFramedDeformationFunctor O ρ₀) ↔
      TauCeti.Deformation.HasSchlessingerH3 (contDeformationFunctor O ρ₀) := by
  rw [hasSchlessingerH3_contFramedDeformationFunctor_iff,
    hasSchlessingerH3_contDeformationFunctor_iff]
  refine ⟨fun _ ↦ Module.Finite.of_surjective
      (contH1Mk k G (GaloisDeformation.AdjointModule ρ₀.hom))
      (contH1Mk_surjective k G (GaloisDeformation.AdjointModule ρ₀.hom)), fun _ ↦ ?_⟩
  have hfinB : Module.Finite k
      (contOneCoboundarySubmodule k G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
    Module.Finite.range (contOneCoboundaryLinearMap k G (GaloisDeformation.AdjointModule ρ₀.hom))
  exact Module.Finite.of_submodule_quotient
    (contOneCoboundarySubmodule k G (GaloisDeformation.AdjointModule ρ₀.hom))

/-- Whenever $Z^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho})$ is finite-dimensional over $k$,
$\dim_k t_{D^\square_{\bar{\rho}}} + \dim_k (\mathrm{ad}\,\bar{\rho})^G =
\dim_k t_{D_{\bar{\rho}}} + |n|^2$. -/
theorem finrank_tangentSpace_contFramed_add_invariants_of_finite (O : Type u) [CommRing O]
    [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    [Module.Finite k (ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    Module.finrank k (TauCeti.Deformation.TangentSpace (contFramedDeformationFunctor O ρ₀)) +
        Module.finrank k (invariantsSubmodule k G (GaloisDeformation.AdjointModule ρ₀.hom)) =
      Module.finrank k (TauCeti.Deformation.TangentSpace (contDeformationFunctor O ρ₀)) +
        Fintype.card n ^ 2 := by
  rw [finrank_tangentSpace_contFramedDeformationFunctor,
    finrank_tangentSpace_contDeformationFunctor,
    finrank_contZ1_add_finrank_invariants k G (GaloisDeformation.AdjointModule ρ₀.hom),
    finrank_adjointModule ρ₀.hom]

/-- Whenever $Z^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho})$ is finite-dimensional over $k$, `n`
is nonempty, and `HasScalarCentralizer ρ₀.hom` holds,
$\dim_k Z^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho}) =
\dim_k H^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho}) + (|n|^2 - 1)$. -/
theorem finrank_contZ1_adjointModule_of_hasScalarCentralizer [Nonempty n]
    (ρ₀ : ContinuousResidualRep G n k)
    [Module.Finite k (ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom))]
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) :
    Module.finrank k (ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) =
      Module.finrank k (ContH1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) +
        (Fintype.card n ^ 2 - 1) := by
  have hsum := finrank_contZ1_add_finrank_invariants k G (GaloisDeformation.AdjointModule ρ₀.hom)
  rw [finrank_invariants_adjointModule_of_hasScalarCentralizer hcent,
    finrank_adjointModule ρ₀.hom] at hsum
  have hcard_sq : 1 ≤ Fintype.card n ^ 2 := Nat.one_le_pow 2 (Fintype.card n) Fintype.card_pos
  omega

/-- Whenever $Z^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho})$ is finite-dimensional over $k$, `n`
is nonempty, and `HasScalarCentralizer ρ₀.hom` holds,
$\dim_k t_{D^\square_{\bar{\rho}}} = \dim_k t_{D_{\bar{\rho}}} + (|n|^2 - 1)$. -/
theorem finrank_tangentSpace_contFramed_of_hasScalarCentralizer_of_finite [Nonempty n]
    (O : Type u) [CommRing O] [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    [Module.Finite k (ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom))]
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) :
    Module.finrank k (TauCeti.Deformation.TangentSpace (contFramedDeformationFunctor O ρ₀)) =
      Module.finrank k (TauCeti.Deformation.TangentSpace (contDeformationFunctor O ρ₀)) +
        (Fintype.card n ^ 2 - 1) := by
  rw [finrank_tangentSpace_contFramedDeformationFunctor,
    finrank_tangentSpace_contDeformationFunctor]
  exact finrank_contZ1_adjointModule_of_hasScalarCentralizer ρ₀ hcent

section UnderMazurPhiP

variable (O : Type u) [CommRing O] [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
  (p : ℕ) [Fact p.Prime] [CharP k p] [Finite k]

/-- **Mazur's $\Phi_p$ finite-dimensionality for `contFramedDeformationFunctor`**. -/
theorem moduleFinite_tangentSpace_contFramedDeformationFunctor
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) :
    Module.Finite k (TauCeti.Deformation.TangentSpace (contFramedDeformationFunctor O ρ₀)) := by
  have hfinZ : Module.Finite k (ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
    moduleFinite_contZ1_adjointModule_of_satisfiesMazurPhiP p hPhi ρ₀.isOpen_ker
  exact Module.Finite.equiv (contFramedTangentLinearEquiv O ρ₀)

/-- **Mazur's $\Phi_p$ Condition $(\mathrm{H}_3)$ for `contFramedDeformationFunctor`**. -/
theorem hasSchlessingerH3_contFramedDeformationFunctor
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) :
    TauCeti.Deformation.HasSchlessingerH3 (contFramedDeformationFunctor O ρ₀) where
  finite_tangentSpace := moduleFinite_tangentSpace_contFramedDeformationFunctor O ρ₀ p hPhi

/-- **Mazur's $\Phi_p$ finite-dimensionality for `contDeformationFunctor`**. -/
theorem moduleFinite_tangentSpace_contDeformationFunctor
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) :
    Module.Finite k (TauCeti.Deformation.TangentSpace (contDeformationFunctor O ρ₀)) := by
  have hfinH : Module.Finite k (ContH1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
    moduleFinite_contH1_adjointModule_of_satisfiesMazurPhiP p hPhi ρ₀.isOpen_ker
  exact Module.Finite.equiv (contDeformationTangentLinearEquiv O ρ₀)

/-- **Mazur's $\Phi_p$ Condition $(\mathrm{H}_3)$ for `contDeformationFunctor`**. -/
theorem hasSchlessingerH3_contDeformationFunctor
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) :
    TauCeti.Deformation.HasSchlessingerH3 (contDeformationFunctor O ρ₀) where
  finite_tangentSpace := moduleFinite_tangentSpace_contDeformationFunctor O ρ₀ p hPhi

/-- **Mazur's $\Phi_p$ tangent-invariants dimension identity**:
$\dim_k t_{D^\square_{\bar{\rho}}} + \dim_k (\mathrm{ad}\,\bar{\rho})^G =
\dim_k t_{D_{\bar{\rho}}} + |n|^2$. -/
theorem finrank_tangentSpace_contFramed_add_invariants
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) :
    Module.finrank k (TauCeti.Deformation.TangentSpace (contFramedDeformationFunctor O ρ₀)) +
        Module.finrank k (invariantsSubmodule k G (GaloisDeformation.AdjointModule ρ₀.hom)) =
      Module.finrank k (TauCeti.Deformation.TangentSpace (contDeformationFunctor O ρ₀)) +
        Fintype.card n ^ 2 := by
  have hfinZ : Module.Finite k (ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
    moduleFinite_contZ1_adjointModule_of_satisfiesMazurPhiP p hPhi ρ₀.isOpen_ker
  exact finrank_tangentSpace_contFramed_add_invariants_of_finite O ρ₀

/-- **Mazur's relative framing dimension formula under $\Phi_p$ and scalar centralizer**:
$\dim_k t_{D^\square_{\bar{\rho}}} = \dim_k t_{D_{\bar{\rho}}} + (|n|^2 - 1)$. -/
theorem finrank_tangentSpace_contFramed_of_hasScalarCentralizer [Nonempty n]
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G)
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) :
    Module.finrank k (TauCeti.Deformation.TangentSpace (contFramedDeformationFunctor O ρ₀)) =
      Module.finrank k (TauCeti.Deformation.TangentSpace (contDeformationFunctor O ρ₀)) +
        (Fintype.card n ^ 2 - 1) := by
  have hfinZ : Module.Finite k (ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
    moduleFinite_contZ1_adjointModule_of_satisfiesMazurPhiP p hPhi ρ₀.isOpen_ker
  exact finrank_tangentSpace_contFramed_of_hasScalarCentralizer_of_finite O ρ₀ hcent

end UnderMazurPhiP

end ConditionH3AndDimension

/-! ### 5. Compatibility with Discrete Galois Deformation Tangent Spaces -/

section DiscreteComparison

variable {k : Type v} [Field k]
  {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {n : Type un} [Fintype n] [DecidableEq n]

/-- Compatibility of `contFramedTangentLinearEquiv` with forgetting continuity into the discrete
framed tangent space. -/
theorem toFramedLift_contFramedTangentLinearEquiv_apply (O : Type u) [CommRing O] [Algebra O k]
    (ρ₀ : ContinuousResidualRep G n k)
    (z : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :
    (contFramedTangentLinearEquiv O ρ₀ z).val.toFramedLift =
      (GaloisDeformation.framedTangentCohomologyLinearEquiv (Λ := O) ρ₀.hom
        ⟨z.1, NumberTheory.mem_oneCocycleSubmodule_iff.mpr
          (NumberTheory.isOneCocycle_iff.mpr z.2.2)⟩).val := by
  refine GaloisDeformation.FramedLift.ext <| MonoidHom.ext fun g ↦ ?_
  let zd : NumberTheory.oneCocycleSubmodule k G (GaloisDeformation.AdjointModule ρ₀.hom) :=
    ⟨z.1, NumberTheory.mem_oneCocycleSubmodule_iff.mpr (NumberTheory.isOneCocycle_iff.mpr z.2.2)⟩
  have hR := GaloisDeformation.framedTangentCohomologyLinearEquiv_apply_hom (Λ := O) ρ₀.hom zd g
  exact (contFramedTangentLinearEquiv_apply_hom O ρ₀ z g).trans hR.symm

/-- Over a discrete topological group `G`, `contFramedTangentLinearEquiv` agrees on underlying
dual-number lifts with `GaloisDeformation.framedTangentCohomologyLinearEquiv` composed with
`contZ1DiscreteLinearEquiv`. -/
theorem discrete_contFramedTangentLinearEquiv_compat [DiscreteTopology G]
    (O : Type u) [CommRing O] [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    (z : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :
    (forgetContFramedNatTrans O ρ₀).app (ArtinLocalAlg.dualNumbers O k)
        (contFramedTangentLinearEquiv O ρ₀ z).val =
      (GaloisDeformation.framedTangentCohomologyLinearEquiv (Λ := O) ρ₀.hom
        (contZ1DiscreteLinearEquiv k G (GaloisDeformation.AdjointModule ρ₀.hom) z)).val :=
  toFramedLift_contFramedTangentLinearEquiv_apply O ρ₀ z

/-- Over a discrete topological group `G`, `contDeformationTangentLinearEquiv` agrees on underlying
dual-number deformations with `GaloisDeformation.deformationTangentCohomologyLinearEquiv` composed
with `contH1DiscreteLinearEquiv`. -/
theorem discrete_contDeformationTangentLinearEquiv_compat [DiscreteTopology G]
    (O : Type u) [CommRing O] [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    (ξ : ContH1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :
    (forgetContDeformationNatTrans O ρ₀).app (ArtinLocalAlg.dualNumbers O k)
        (contDeformationTangentLinearEquiv O ρ₀ ξ).val =
      (GaloisDeformation.deformationTangentCohomologyLinearEquiv (Λ := O) ρ₀.hom
        (contH1DiscreteLinearEquiv k G (GaloisDeformation.AdjointModule ρ₀.hom) ξ)).val := by
  obtain ⟨z, rfl⟩ := contH1Mk_surjective k G (GaloisDeformation.AdjointModule ρ₀.hom) ξ
  let ρz_tan : GaloisDeformation.FramedLift ρ₀.hom (ArtinLocalAlg.dualNumbers O k) :=
    (GaloisDeformation.framedTangentCohomologyLinearEquiv (Λ := O) ρ₀.hom
      (contZ1DiscreteLinearEquiv k G (GaloisDeformation.AdjointModule ρ₀.hom) z)).val
  have hφz : (GaloisDeformation.toDeformationNatTrans (Λ := O) ρ₀.hom).app
      (ArtinLocalAlg.dualNumbers O k) ρz_tan = GaloisDeformation.Deformation.mk ρz_tan :=
    GaloisDeformation.toDeformationNatTrans_app_apply (Λ := O) ρ₀.hom
      (ArtinLocalAlg.dualNumbers O k) ρz_tan
  rw [contH1DiscreteLinearEquiv_mk,
    GaloisDeformation.deformationTangentCohomologyLinearEquiv_apply_mk,
    tangentLinearMap_apply_toDualNumbers]
  change (ContDeformation.mk (contFramedDualLiftOfCocycle O ρ₀ z)).toDeformation =
    (GaloisDeformation.toDeformationNatTrans (Λ := O) ρ₀.hom).app
      (ArtinLocalAlg.dualNumbers O k) ρz_tan
  rw [hφz, ContDeformation.toDeformation_mk]
  exact congrArg GaloisDeformation.Deformation.mk
    (toFramedLift_contFramedTangentLinearEquiv_apply O ρ₀ z)

end DiscreteComparison

/-! ### 6. Concrete Non-Vacuity Witnesses and $\Phi_p$ Sharpness Counterexample -/

section ConcreteWitnessesAndSharpness

/-- **Coprime-order tangent rigidity**: if $G$ is a finite discrete group with $|G|$ invertible in
$k$, then `TangentSpace (contDeformationFunctor O ρ₀)` is a subsingleton. -/
theorem subsingleton_tangentSpace_contDeformationFunctor_of_isUnit_card
    {k : Type v} [Field k] {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Fintype G] [DiscreteTopology G] {n : Type un} [Fintype n] [DecidableEq n]
    (O : Type u) [CommRing O] [Algebra O k] (ρ₀ : ContinuousResidualRep G n k)
    (hcard : IsUnit (Fintype.card G : k)) :
    Subsingleton (TauCeti.Deformation.TangentSpace (contDeformationFunctor O ρ₀)) := by
  have hsub : Subsingleton (ContH1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
    subsingleton_contH1_of_isUnit_card hcard
  exact (contDeformationTangentLinearEquiv O ρ₀).symm.injective.subsingleton

/-- **Coprime-order tangent vanishing**: if $G$ is a finite discrete group with $|G|$ invertible in
$k$, then $\dim_k t_{D_{\bar{\rho}}} = 0$ and `HasSchlessingerH3 (contDeformationFunctor O ρ₀)`
holds over any residue field $k$. -/
theorem finrank_tangentSpace_contDeformationFunctor_eq_zero_of_isUnit_card
    {O : Type u} [CommRing O] {k : Type v} [Field k] [Algebra O k]
    {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Fintype G] [DiscreteTopology G] {n : Type un} [Fintype n] [DecidableEq n]
    (ρ₀ : ContinuousResidualRep G n k) (hcard : IsUnit (Fintype.card G : k)) :
    Module.finrank k (TauCeti.Deformation.TangentSpace (contDeformationFunctor O ρ₀)) = 0 ∧
      TauCeti.Deformation.HasSchlessingerH3 (contDeformationFunctor O ρ₀) := by
  have hsub : Subsingleton (ContH1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
    subsingleton_contH1_of_isUnit_card hcard
  have hfin : Module.Finite k (ContH1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
    Module.Finite.of_fg_top ⟨∅, by simp [Submodule.eq_bot_of_subsingleton]⟩
  exact ⟨(finrank_tangentSpace_contDeformationFunctor O ρ₀).trans
      Module.finrank_zero_of_subsingleton,
    (hasSchlessingerH3_contDeformationFunctor_iff O ρ₀).mpr hfin⟩

/-- **$\Phi_p$ sharpness counterexample (general coefficient ring `O`)**: for
$G = \prod_{i \in \mathbb{N}} \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ with the product
topology, `contDeformationFunctor O (trivialResidualRep G (Fin 1) (ZMod p))` fails
`HasSchlessingerH3`. -/
theorem not_hasSchlessingerH3_contDeformationFunctor_pi_zmod (p : ℕ) [Fact p.Prime]
    (O : Type u) [CommRing O] [Algebra O (ZMod p)] :
    ¬ TauCeti.Deformation.HasSchlessingerH3
        (contDeformationFunctor O
          (trivialResidualRep (∀ _ : ℕ, Multiplicative (ZMod p)) (Fin 1) (ZMod p))) := by
  rw [hasSchlessingerH3_contDeformationFunctor_iff]
  exact not_moduleFinite_contH1_adjointModule_pi_zmod p

/-- **$\Phi_p$ sharpness counterexample over `O = ZMod p`**: on
$G = \prod_{i \in \mathbb{N}} \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$,
`SatisfiesMazurPhiP p G`, `HasSchlessingerH3` for `contDeformationFunctor`, and
`HasSchlessingerH3` for `contFramedDeformationFunctor` all fail. -/
theorem not_hasSchlessingerH3_contDeformationFunctor_pi_zmod_self (p : ℕ) [Fact p.Prime] :
    ¬ GaloisDeformation.SatisfiesMazurPhiP p (∀ _ : ℕ, Multiplicative (ZMod p)) ∧
      ¬ TauCeti.Deformation.HasSchlessingerH3
          (contDeformationFunctor (ZMod p)
            (trivialResidualRep (∀ _ : ℕ, Multiplicative (ZMod p)) (Fin 1) (ZMod p))) ∧
      ¬ TauCeti.Deformation.HasSchlessingerH3
          (contFramedDeformationFunctor (ZMod p)
            (trivialResidualRep (∀ _ : ℕ, Multiplicative (ZMod p)) (Fin 1) (ZMod p))) := by
  have hnotD := not_hasSchlessingerH3_contDeformationFunctor_pi_zmod p (ZMod p)
  refine ⟨GaloisDeformation.not_satisfiesMazurPhiP_pi_zmod p, hnotD, fun hfr ↦ hnotD ?_⟩
  exact (hasSchlessingerH3_contFramed_iff_contDeformation (ZMod p) _).mp hfr

private theorem smul_trivial_adjointModule_eq_self {k G n : Type*} [Field k] [Group G]
    [TopologicalSpace G] [Fintype n] [DecidableEq n] (g : G)
    (x : GaloisDeformation.AdjointModule (trivialResidualRep G n k).hom) : g • x = x := by
  apply GaloisDeformation.AdjointModule.ext
  have h1 : (trivialResidualRep G n k).hom g = 1 := rfl
  rw [GaloisDeformation.AdjointModule.smul_toMatrix, h1, inv_one, Units.val_one, Matrix.one_mul,
    Matrix.mul_one]

/-- Under `trivialResidualRep G n k`, every continuous $1$-coboundary vanishes. -/
theorem contOneCoboundary_trivialResidualRep_eq_bot (k G n : Type*) [Field k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Fintype n] [DecidableEq n] :
    contOneCoboundarySubmodule k G
      (GaloisDeformation.AdjointModule (trivialResidualRep G n k).hom) = ⊥ :=
  contOneCoboundarySubmodule_eq_bot_of_smul_eq_self smul_trivial_adjointModule_eq_self

/-- On any trivial residual representation, `contH1Mk` upgrades to a $k$-linear isomorphism
$Z^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho}_{\mathrm{triv}}) \simeq_k
H^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho}_{\mathrm{triv}})$. -/
noncomputable def contZ1EquivContH1Trivial (k G n : Type*) [Field k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Fintype n] [DecidableEq n] :
    ContZ1 k G (GaloisDeformation.AdjointModule (trivialResidualRep G n k).hom) ≃ₗ[k]
      ContH1 k G (GaloisDeformation.AdjointModule (trivialResidualRep G n k).hom) :=
  LinearEquiv.ofBijective
    (contH1Mk k G (GaloisDeformation.AdjointModule (trivialResidualRep G n k).hom))
    ⟨LinearMap.ker_eq_bot.mp
        ((ker_contH1Mk k G _).trans (contOneCoboundary_trivialResidualRep_eq_bot k G n)),
      contH1Mk_surjective k G _⟩

private theorem hasScalarCentralizer_fin_one {k G : Type*} [Field k] [Group G]
    (ρ : G →* GeneralLinearGroup (Fin 1) k) : GaloisDeformation.HasScalarCentralizer ρ :=
  GaloisDeformation.hasScalarCentralizer_iff.mpr fun X _ ↦ ⟨X 0 0, Matrix.ext fun i j ↦ by
    fin_cases i
    fin_cases j
    rfl⟩

/-- Given a continuous character `χ : G →* Multiplicative (ZMod p)` and `g₀ : G` with `χ g₀ = 1`
generating `G / G^p`, `ContZ1` of the trivial `GL_1` representation is $1$-dimensional. -/
noncomputable def cyclicQuotTrivialGL1ContZ1LinearEquiv (p : ℕ) [Fact p.Prime] {G : Type uG}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →* Multiplicative (ZMod p))
    (hχ_open : IsOpen (χ.ker : Set G)) (g₀ : G) (hg₀ : Multiplicative.toAdd (χ g₀) = 1)
    (hgen : ∀ g : G, ∃ (r : ℕ) (h : G), g = g₀ ^ r * h ^ p) :
    ZMod p ≃ₗ[ZMod p] ContZ1 (ZMod p) G
      (GaloisDeformation.AdjointModule (trivialResidualRep G (Fin 1) (ZMod p)).hom) where
  toFun c := ⟨fun g ↦ GaloisDeformation.AdjointModule.ofMatrix
      (Matrix.of fun _ _ ↦ c * Multiplicative.toAdd (χ g)),
    ((isLocallyConstant_monoidHom_iff_isOpen_ker χ).mpr hχ_open).comp fun u ↦
      GaloisDeformation.AdjointModule.ofMatrix (Matrix.of fun _ _ ↦ c * Multiplicative.toAdd u),
    fun g h ↦ by
      rw [smul_trivial_adjointModule_eq_self]
      refine GaloisDeformation.AdjointModule.ext <| Matrix.ext fun _ _ ↦ ?_
      change c * Multiplicative.toAdd (χ (g * h)) =
        c * Multiplicative.toAdd (χ g) + c * Multiplicative.toAdd (χ h)
      rw [map_mul, toAdd_mul, mul_add]⟩
  invFun z := (z.1 g₀).toMatrix 0 0
  map_add' a b := Subtype.ext <| funext fun _ ↦ GaloisDeformation.AdjointModule.ext <|
    Matrix.ext fun _ _ ↦ add_mul a b _
  map_smul' a b := Subtype.ext <| funext fun _ ↦ GaloisDeformation.AdjointModule.ext <|
    Matrix.ext fun _ _ ↦ mul_assoc a b _
  left_inv c := by
    change c * Multiplicative.toAdd (χ g₀) = c
    rw [hg₀, mul_one]
  right_inv z := Subtype.ext <| funext fun g ↦ GaloisDeformation.AdjointModule.ext <|
    Matrix.ext fun i j ↦ by
      fin_cases i
      fin_cases j
      let ψ : Additive G →+ ZMod p :=
        { toFun := fun x ↦ (z.1 (Additive.toMul x)).toMatrix 0 0
          map_zero' := by
            change (z.1 1).toMatrix 0 0 = 0
            rw [ContZ1.map_one z]
            rfl
          map_add' := fun a b ↦ by
            have hm := z.2.2 (Additive.toMul a) (Additive.toMul b)
            rw [smul_trivial_adjointModule_eq_self] at hm
            exact congrArg (fun u ↦ u.toMatrix 0 0) hm }
      obtain ⟨r, h, rfl⟩ := hgen g
      have hχ : Multiplicative.toAdd (χ (g₀ ^ r * h ^ p)) = (r : ZMod p) := by
        rw [map_mul, map_pow, map_pow, toAdd_mul, toAdd_pow, toAdd_pow, hg₀, nsmul_one,
          nsmul_eq_mul, ZMod.natCast_self, zero_mul, add_zero]
      have hψ : ψ (Additive.ofMul (g₀ ^ r * h ^ p)) = (r : ZMod p) * ψ (Additive.ofMul g₀) := by
        change ψ (r • Additive.ofMul g₀ + p • Additive.ofMul h) = _
        rw [map_add, map_nsmul, map_nsmul,
          ← Nat.cast_smul_eq_nsmul (ZMod p) p (ψ (Additive.ofMul h)), ZMod.natCast_self,
          zero_smul, add_zero, nsmul_eq_mul]
      change ψ (Additive.ofMul g₀) * Multiplicative.toAdd (χ (g₀ ^ r * h ^ p)) =
        ψ (Additive.ofMul (g₀ ^ r * h ^ p))
      rw [hχ, hψ, mul_comm]

/-- Explicit $\mathbb{F}_p$-linear isomorphism identifying the unframed tangent space of the
trivial $\mathrm{GL}_1(\mathbb{F}_p)$ representation of $\mathrm{Multiplicative}\,\mathbb{Z}_p$
with $\mathbb{F}_p$. -/
noncomputable def padicTrivialGL1TangentLinearEquiv (p : ℕ) [Fact p.Prime]
    (O : Type u) [CommRing O] [Algebra O (ZMod p)] :
    ZMod p ≃ₗ[ZMod p] TauCeti.Deformation.TangentSpace
      (contDeformationFunctor O (trivialResidualRep (Multiplicative ℤ_[p]) (Fin 1) (ZMod p))) :=
  (cyclicQuotTrivialGL1ContZ1LinearEquiv p (padicToZModMulHom p) (isOpen_ker_padicToZModMulHom p)
    (Multiplicative.ofAdd 1) (by
      have hne0 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      exact map_one (PadicInt.toZMod (p := p)))
    (fun g ↦ by
      have hne0 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      let x : ℤ_[p] := Multiplicative.toAdd g
      let r : ℕ := (PadicInt.toZMod x).val
      have hker : x - (r : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
        rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker
      obtain ⟨y, hy⟩ := hker
      refine ⟨r, Multiplicative.ofAdd y, Multiplicative.toAdd.injective ?_⟩
      rw [toAdd_mul, toAdd_pow, toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_one, nsmul_eq_mul]
      exact (sub_eq_iff_eq_add.mp hy).trans (add_comm _ _))).trans
    ((contZ1EquivContH1Trivial (ZMod p) (Multiplicative ℤ_[p]) (Fin 1)).trans
      (contDeformationTangentLinearEquiv O _))

/-- On $\mathrm{Multiplicative}\,\mathbb{Z}_p$, both continuous framed and unframed tangent spaces
of `trivialResidualRep _ (Fin 1) (ZMod p)` have $\mathbb{F}_p$-dimension $1$. -/
theorem finrank_tangentSpace_padic_trivial_gl1 (p : ℕ) [Fact p.Prime]
    (O : Type u) [CommRing O] [Algebra O (ZMod p)] :
    Module.finrank (ZMod p) (TauCeti.Deformation.TangentSpace
        (contDeformationFunctor O (trivialResidualRep (Multiplicative ℤ_[p]) (Fin 1) (ZMod p)))) =
        1 ∧
      Module.finrank (ZMod p) (TauCeti.Deformation.TangentSpace (contFramedDeformationFunctor O
        (trivialResidualRep (Multiplicative ℤ_[p]) (Fin 1) (ZMod p)))) = 1 := by
  have hD := (padicTrivialGL1TangentLinearEquiv p O).symm.finrank_eq.trans
    (Module.finrank_self (ZMod p))
  have hFr := finrank_tangentSpace_contFramed_of_hasScalarCentralizer O
    (trivialResidualRep (Multiplicative ℤ_[p]) (Fin 1) (ZMod p)) p
    (GaloisDeformation.satisfiesMazurPhiP_padicInt p) (hasScalarCentralizer_fin_one _)
  rw [hD, Fintype.card_fin] at hFr
  exact ⟨hD, hFr⟩

/-- Explicit $\mathbb{F}_p$-linear isomorphism identifying the unframed tangent space of the
trivial $\mathrm{GL}_1(\mathbb{F}_p)$ representation of $\mathrm{Multiplicative}(\mathbb{Z}/p)$
with $\mathbb{F}_p$ ($d_1 = 1$ for $G = \mathbb{Z}/2\mathbb{Z}$ over $\mathbb{F}_2$). -/
noncomputable def zmodTrivialGL1TangentLinearEquiv (p : ℕ) [Fact p.Prime]
    (O : Type u) [CommRing O] [Algebra O (ZMod p)] :
    ZMod p ≃ₗ[ZMod p] TauCeti.Deformation.TangentSpace
      (contDeformationFunctor O (trivialResidualRep (Multiplicative (ZMod p)) (Fin 1) (ZMod p))) :=
  (cyclicQuotTrivialGL1ContZ1LinearEquiv p (MonoidHom.id (Multiplicative (ZMod p)))
    (isOpen_discrete _) (Multiplicative.ofAdd 1) rfl (fun g ↦ by
      have hne0 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      refine ⟨(Multiplicative.toAdd g).val, 1, Multiplicative.toAdd.injective ?_⟩
      rw [one_pow, mul_one, toAdd_pow, toAdd_ofAdd, nsmul_one, ZMod.natCast_zmod_val])).trans
    ((contZ1EquivContH1Trivial (ZMod p) (Multiplicative (ZMod p)) (Fin 1)).trans
      (contDeformationTangentLinearEquiv O _))

/-- For $G = \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ acting trivially on
$\mathrm{GL}_1(\mathbb{F}_p)$, both framed and unframed tangent spaces have dimension $1$. -/
theorem finrank_tangentSpace_zmod_trivial_gl1 (p : ℕ) [Fact p.Prime]
    (O : Type u) [CommRing O] [Algebra O (ZMod p)] :
    Module.finrank (ZMod p) (TauCeti.Deformation.TangentSpace (contDeformationFunctor O
        (trivialResidualRep (Multiplicative (ZMod p)) (Fin 1) (ZMod p)))) = 1 ∧
      Module.finrank (ZMod p) (TauCeti.Deformation.TangentSpace (contFramedDeformationFunctor O
        (trivialResidualRep (Multiplicative (ZMod p)) (Fin 1) (ZMod p)))) = 1 := by
  have hne0 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hD := (zmodTrivialGL1TangentLinearEquiv p O).symm.finrank_eq.trans
    (Module.finrank_self (ZMod p))
  have hFr := finrank_tangentSpace_contFramed_of_hasScalarCentralizer O
    (trivialResidualRep (Multiplicative (ZMod p)) (Fin 1) (ZMod p)) p
    (GaloisDeformation.satisfiesMazurPhiP_of_finite p (Multiplicative (ZMod p)))
    (hasScalarCentralizer_fin_one _)
  rw [hD, Fintype.card_fin] at hFr
  exact ⟨hD, hFr⟩

/-- Rank-two positive witness on $G = \mathrm{GL}_2(\mathbb{F}_p)$ with the tautological continuous
residual representation: `SatisfiesMazurPhiP`, `HasScalarCentralizer`, `HasSchlessingerH3`, and
$\dim_{\mathbb{F}_p} t_{D^\square} = \dim_{\mathbb{F}_p} t_D + 3$ all hold simultaneously. -/
theorem gl2ZModFramingDimension_witness (p : ℕ) [Fact p.Prime]
    (O : Type u) [CommRing O] [Algebra O (ZMod p)] :
    let _ : TopologicalSpace (GeneralLinearGroup (Fin 2) (ZMod p)) := ⊥
    let _ : DiscreteTopology (GeneralLinearGroup (Fin 2) (ZMod p)) := discreteTopology_bot _
    let _ : IsTopologicalGroup (GeneralLinearGroup (Fin 2) (ZMod p)) := ⟨⟩
    let ρ₀ := ContinuousResidualRep.ofDiscrete (MonoidHom.id (GeneralLinearGroup (Fin 2) (ZMod p)))
    GaloisDeformation.SatisfiesMazurPhiP p (GeneralLinearGroup (Fin 2) (ZMod p)) ∧
      GaloisDeformation.HasScalarCentralizer ρ₀.hom ∧
      TauCeti.Deformation.HasSchlessingerH3 (contDeformationFunctor O ρ₀) ∧
      Module.finrank (ZMod p)
          (TauCeti.Deformation.TangentSpace (contFramedDeformationFunctor O ρ₀)) =
        Module.finrank (ZMod p)
          (TauCeti.Deformation.TangentSpace (contDeformationFunctor O ρ₀)) + 3 := by
  let _ : TopologicalSpace (GeneralLinearGroup (Fin 2) (ZMod p)) := ⊥
  have hdisc : DiscreteTopology (GeneralLinearGroup (Fin 2) (ZMod p)) := discreteTopology_bot _
  have htopG : IsTopologicalGroup (GeneralLinearGroup (Fin 2) (ZMod p)) := ⟨⟩
  have hne0 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hfinG : Finite (GeneralLinearGroup (Fin 2) (ZMod p)) :=
    Finite.of_injective (Units.val : GeneralLinearGroup (Fin 2) (ZMod p) → _) Units.val_injective
  let ρ₀ := ContinuousResidualRep.ofDiscrete (MonoidHom.id (GeneralLinearGroup (Fin 2) (ZMod p)))
  have hPhi := GaloisDeformation.satisfiesMazurPhiP_of_finite p
    (GeneralLinearGroup (Fin 2) (ZMod p))
  have hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom :=
    GaloisDeformation.hasScalarCentralizer_iff.mpr fun X hX ↦
      GaloisDeformation.hasScalarCentralizer_iff.mp
        (GaloisDeformation.hasScalarCentralizer_standardTwoDimRep (ZMod p)) X
        fun m ↦ hX (GaloisDeformation.standardTwoDimRep (ZMod p) m)
  have hgap := finrank_tangentSpace_contFramed_of_hasScalarCentralizer O ρ₀ p hPhi hcent
  rw [Fintype.card_fin] at hgap
  exact ⟨hPhi, hcent, hasSchlessingerH3_contDeformationFunctor O ρ₀ p hPhi, hgap⟩

end ConcreteWitnessesAndSharpness

end MazurDeformation
