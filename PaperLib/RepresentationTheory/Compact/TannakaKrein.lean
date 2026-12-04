/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import PaperLib.RepresentationTheory.Continuous.RepresentativeHopf
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Topology.ContinuousMap.Ideals
import TauCeti.RepresentationTheory.Compact.FourierPeterWeyl
import TauCeti.RepresentationTheory.Compact.UnitaryModel

/-!
# Compact Tannaka--Krein Spectrum Reconstruction

For any topological group $G$, the complex representative coordinate $*$-algebra
$\mathcal{R}_{\mathbb{C}}(G) \subseteq C(G, \mathbb{C})$ (`TauCeti.representativeStarSubalgebra`)
is a commutative Hopf $*$-algebra (`TauCeti.instHopfAlgebraRepresentativeStarSubalgebra`). This
module develops Krein's $*$-spectrum $\mathrm{Spec}_\star(\mathcal{R}_{\mathbb{C}}(G))$ and proves
the compact Tannaka--Krein reconstruction theorem. Every result in this module is proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `PaperLib.RepresentationTheory.Compact`.

## Main definitions

* `PaperLib.RepresentationTheory.Compact.TannakaSpectrum`: the Tannaka--Krein `⋆`-spectrum
  `Spec_⋆(𝓡_ℂ(G))` of unital `ℂ`-linear `⋆`-algebra homomorphisms
  `representativeStarSubalgebra ℂ G →⋆ₐ[ℂ] ℂ`, equipped with convolution group and pointwise
  convergence topology instances.
* `PaperLib.RepresentationTheory.Compact.TannakaSpectrum.equivStarAlgHom`: canonical equivalence
  between `TannakaSpectrum G` and `representativeStarSubalgebra ℂ G →⋆ₐ[ℂ] ℂ`.
* `PaperLib.RepresentationTheory.Compact.tannakaEval`: canonical continuous evaluation homomorphism
  `G →* TannakaSpectrum G`.
* `PaperLib.RepresentationTheory.Compact.modelMatrixCoeff`,
  `PaperLib.RepresentationTheory.Compact.tannakaModelMatrix`: bundled matrix coefficients of
  irreducible unitary models and their unitary evaluation matrices `U_m(ω)`.
* `PaperLib.RepresentationTheory.Compact.tannakaRightTrans`: right-translation `⋆`-algebra
  endomorphism `R_ω = (id ⊗ ω) ∘ Δ_G` on `representativeStarSubalgebra ℂ G`.
* `PaperLib.RepresentationTheory.Compact.tannakaToCLM`,
  `PaperLib.RepresentationTheory.Compact.tannakaExtend`: continuous linear functional realization
  and unique continuous `⋆`-algebra extension of `ω` to `C(G, ℂ)`.
* `PaperLib.RepresentationTheory.Compact.tannakaEquiv`: canonical topological group isomorphism
  `G ≃ₜ* TannakaSpectrum G` for compact Hausdorff `G`.
* `PaperLib.RepresentationTheory.Compact.circleFourierRep`,
  `PaperLib.RepresentationTheory.Compact.circleFourierBasis`,
  `PaperLib.RepresentationTheory.Compact.circleRadiusTwoAlgHom`: Fourier basis of
  `𝓡_ℂ(S¹)` and explicit non-`⋆`-preserving algebra homomorphism at radius `2`.

## Main results

* `PaperLib.RepresentationTheory.Compact.TannakaSpectrum.instGroup`,
  `PaperLib.RepresentationTheory.Compact.TannakaSpectrum.instT2Space`,
  `PaperLib.RepresentationTheory.Compact.TannakaSpectrum.instIsTopologicalGroup`,
  `PaperLib.RepresentationTheory.Compact.continuous_tannakaEval`: Hausdorff topological group
  structure on `TannakaSpectrum G` and continuity of `tannakaEval`.
* `PaperLib.RepresentationTheory.Compact.tannakaModelMatrix_mem_unitaryGroup`: unitarity of
  `tannakaModelMatrix ω m` for every irreducible unitary model `m`.
* `PaperLib.RepresentationTheory.Compact.tannakaRightTrans_one_eq`,
  `PaperLib.RepresentationTheory.Compact.tannakaRightTrans_mul_eq`,
  `PaperLib.RepresentationTheory.Compact.coe_tannakaRightTrans_apply_one`,
  `PaperLib.RepresentationTheory.Compact.norm_toLp_tannakaRightTrans`: group-action laws,
  evaluation at `1`, and `L²(G, haarProb G)` isometry of `tannakaRightTrans`.
* `PaperLib.RepresentationTheory.Compact.norm_apply_le_norm`,
  `PaperLib.RepresentationTheory.Compact.norm_tannakaExtend_le`,
  `PaperLib.RepresentationTheory.Compact.tannakaExtend_unique`: automatic uniform boundedness of
  every `ω : TannakaSpectrum G` on compact `G` and uniqueness of its extension to `C(G, ℂ)`.
* `PaperLib.RepresentationTheory.Compact.tannakaEval_bijective`,
  `PaperLib.RepresentationTheory.Compact.instCompactSpaceTannakaSpectrum`: compact Tannaka--Krein
  reconstruction and compactness of `TannakaSpectrum G`.
* `PaperLib.RepresentationTheory.Compact.not_map_star_circleRadiusTwoAlgHom`,
  `PaperLib.RepresentationTheory.Compact.circleRadiusTwoAlgHom_ne_eval`,
  `PaperLib.RepresentationTheory.Compact.nontrivial_tannakaSpectrum_circle`: sharpness of
  `⋆`-preservation and nontriviality on `Multiplicative (AddCircle (1 : ℝ))`.

## References

* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis*, Vol. II, Springer-Verlag, 1979
  (originally published 1970), `doi:10.1007/978-1-4419-8638-2`.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer-Verlag, 1985,
  `doi:10.1007/978-3-662-12918-0`.
* K. H. Hofmann and S. A. Morris, *The Structure of Compact Groups*, De Gruyter, 2006,
  `doi:10.1515/9783110199772`.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, Amer. Math. Soc., 1993, `doi:10.1090/cbms/082`.

## Tags

Tannaka--Krein duality, compact group, representative functions, Hopf star-algebra, spectrum
-/

public section

open MeasureTheory Set TauCeti
open scoped InnerProductSpace Matrix TensorProduct

namespace PaperLib.RepresentationTheory.Compact

/-- The Tannaka--Krein `⋆`-spectrum `Spec_⋆(𝓡_ℂ(G))` of unital `ℂ`-linear `⋆`-algebra
homomorphisms `ω : representativeStarSubalgebra ℂ G →⋆ₐ[ℂ] ℂ`. -/
@[ext]
structure TannakaSpectrum (G : Type*) [Group G] [TopologicalSpace G] where
  /-- The underlying unital `ℂ`-linear `⋆`-algebra homomorphism `𝓡_ℂ(G) →⋆ₐ[ℂ] ℂ`. -/
  toStarAlgHom : representativeStarSubalgebra ℂ G →⋆ₐ[ℂ] ℂ

namespace TannakaSpectrum

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- `FunLike` coercion of `TannakaSpectrum G` to functions `𝓡_ℂ(G) → ℂ`. -/
instance instFunLike : FunLike (TannakaSpectrum G) (representativeStarSubalgebra ℂ G) ℂ where
  coe ω := ω.toStarAlgHom
  coe_injective _ _ h := by ext f; exact congrFun h f

/-- Unital `ℂ`-algebra homomorphism class instance on `TannakaSpectrum G`. -/
instance instAlgHomClass :
    AlgHomClass (TannakaSpectrum G) ℂ (representativeStarSubalgebra ℂ G) ℂ where
  map_mul ω := ω.toStarAlgHom.map_mul'
  map_one ω := ω.toStarAlgHom.map_one'
  map_add ω := ω.toStarAlgHom.map_add'
  map_zero ω := ω.toStarAlgHom.map_zero'
  commutes ω := ω.toStarAlgHom.commutes'

/-- `⋆`-homomorphism class instance on `TannakaSpectrum G`. -/
instance instStarHomClass :
    StarHomClass (TannakaSpectrum G) (representativeStarSubalgebra ℂ G) ℂ where
  map_star ω := ω.toStarAlgHom.map_star'

/-- Definitional unfolding of function coercion on `TannakaSpectrum G`. -/
theorem coe_def (ω : TannakaSpectrum G) :
    (ω : representativeStarSubalgebra ℂ G → ℂ) = ⇑ω.toStarAlgHom := (rfl)

/-- Evaluation of `ω.toStarAlgHom` agrees with coercion of `ω : TannakaSpectrum G`. -/
@[simp, grind =] theorem toStarAlgHom_apply (ω : TannakaSpectrum G)
    (f : representativeStarSubalgebra ℂ G) : ω.toStarAlgHom f = ω f := (rfl)

/-- Pointwise evaluation of a `TannakaSpectrum G` element constructed from a `⋆`-algebra
homomorphism. -/
@[simp, grind =] theorem mk_apply (φ : representativeStarSubalgebra ℂ G →⋆ₐ[ℂ] ℂ)
    (f : representativeStarSubalgebra ℂ G) : (⟨φ⟩ : TannakaSpectrum G) f = φ f := (rfl)

/-- Canonical equivalence between `TannakaSpectrum G` and unital `ℂ`-linear `⋆`-algebra
homomorphisms `representativeStarSubalgebra ℂ G →⋆ₐ[ℂ] ℂ`. -/
def equivStarAlgHom :
    TannakaSpectrum G ≃ (representativeStarSubalgebra ℂ G →⋆ₐ[ℂ] ℂ) where
  toFun := toStarAlgHom
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `equivStarAlgHom` extracts `toStarAlgHom`. -/
@[simp, grind =] theorem equivStarAlgHom_apply (ω : TannakaSpectrum G) :
    equivStarAlgHom ω = ω.toStarAlgHom := (rfl)

/-- Inverse evaluation of `equivStarAlgHom` wraps a `⋆`-algebra homomorphism via `mk`. -/
@[simp, grind =] theorem equivStarAlgHom_symm_apply
    (φ : representativeStarSubalgebra ℂ G →⋆ₐ[ℂ] ℂ) :
    equivStarAlgHom.symm φ = ⟨φ⟩ := (rfl)

/-- Convolution multiplication `ω₁ * ω₂` on `TannakaSpectrum G`, defined via comultiplication
`m_ℂ ∘ (ω₁ ⊗ ω₂) ∘ Δ_G`. -/
noncomputable instance instMul : Mul (TannakaSpectrum G) where
  mul ω₁ ω₂ :=
    ⟨{ (Algebra.TensorProduct.lmul' ℂ (S := ℂ)).comp
        ((Algebra.TensorProduct.map ω₁.toStarAlgHom.toAlgHom ω₂.toStarAlgHom.toAlgHom).comp
          (representativeComul ℂ G)) with
      map_star' f := by
        let μ := (Algebra.TensorProduct.lmul' ℂ (S := ℂ)).comp
          (Algebra.TensorProduct.map ω₁.toStarAlgHom.toAlgHom ω₂.toStarAlgHom.toAlgHom)
        have hstar : ∀ z : representativeStarSubalgebra ℂ G ⊗[ℂ] representativeStarSubalgebra ℂ G,
            μ (star z) = star (μ z) :=
          fun z ↦ TensorProduct.inductionOn (motive := fun w ↦ μ (star w) = star (μ w)) z
            (fun a b ↦ by simp [μ, map_star]) (fun u v hu hv ↦ by simp [hu, hv])
        change μ (representativeComul ℂ G (star f)) = star (μ (representativeComul ℂ G f))
        rw [representativeComul_star, hstar] }⟩

/-- Pointwise evaluation of convolution multiplication on `TannakaSpectrum G`. -/
@[simp, grind =] theorem mul_apply (ω₁ ω₂ : TannakaSpectrum G)
    (f : representativeStarSubalgebra ℂ G) :
    (ω₁ * ω₂) f = Algebra.TensorProduct.lmul' ℂ (S := ℂ)
      (Algebra.TensorProduct.map ω₁.toStarAlgHom.toAlgHom ω₂.toStarAlgHom.toAlgHom
        (representativeComul ℂ G f)) := (rfl)

/-- Unit element `1` of `TannakaSpectrum G`, given by the counit `representativeCounit ℂ G`. -/
noncomputable instance instOne : One (TannakaSpectrum G) where
  one := ⟨representativeCounit ℂ G⟩

/-- Definitional unfolding of `1` in `TannakaSpectrum G`. -/
theorem one_def : (1 : TannakaSpectrum G).toStarAlgHom = representativeCounit ℂ G := (rfl)

/-- Pointwise evaluation of the unit element `1 : TannakaSpectrum G` evaluates at `1 : G`. -/
@[simp, grind =] theorem one_apply (f : representativeStarSubalgebra ℂ G) :
    (1 : TannakaSpectrum G) f = (f : C(G, ℂ)) 1 := by
  rw [← toStarAlgHom_apply, one_def, representativeCounit_apply]

private def toConvHom (ω : TannakaSpectrum G) :
    WithConv (representativeStarSubalgebra ℂ G →ₐ[ℂ] ℂ) :=
  WithConv.toConv ω.toStarAlgHom.toAlgHom

private lemma toConvHom_injective : Function.Injective (toConvHom (G := G)) := by
  intro ω₁ ω₂ h; ext f; exact DFunLike.congr_fun (WithConv.toConv.inj h) f

private lemma toConvHom_one : toConvHom (1 : TannakaSpectrum G) = 1 := by
  apply WithConv.ext; ext f; simp [toConvHom, one_def, AlgHom.convOne_def]

private lemma toConvHom_mul (ω₁ ω₂ : TannakaSpectrum G) :
    toConvHom (ω₁ * ω₂) = toConvHom ω₁ * toConvHom ω₂ := by
  apply WithConv.ext; ext f; simp [toConvHom, AlgHom.convMul_def]

/-- Convolution monoid structure on `TannakaSpectrum G`. -/
noncomputable instance instMonoid : Monoid (TannakaSpectrum G) where
  mul_assoc ω₁ ω₂ ω₃ := by
    apply toConvHom_injective
    rw [toConvHom_mul, toConvHom_mul, toConvHom_mul, toConvHom_mul, mul_assoc]
  one_mul ω := by apply toConvHom_injective; rw [toConvHom_mul, toConvHom_one, one_mul]
  mul_one ω := by apply toConvHom_injective; rw [toConvHom_mul, toConvHom_one, mul_one]

/-- Convolution inverse `ω⁻¹` on `TannakaSpectrum G`, given by `ω ∘ representativeAntipode ℂ G`. -/
noncomputable instance instInv [ContinuousInv G] : Inv (TannakaSpectrum G) where
  inv ω := ⟨ω.toStarAlgHom.comp (representativeAntipode ℂ G)⟩

/-- Definitional unfolding of `ω⁻¹` on `TannakaSpectrum G`. -/
theorem inv_def [ContinuousInv G] (ω : TannakaSpectrum G) :
    ω⁻¹.toStarAlgHom = ω.toStarAlgHom.comp (representativeAntipode ℂ G) := (rfl)

/-- Pointwise evaluation of `ω⁻¹` in `TannakaSpectrum G` via `representativeAntipode ℂ G`. -/
@[simp, grind =] theorem inv_apply [ContinuousInv G] (ω : TannakaSpectrum G)
    (f : representativeStarSubalgebra ℂ G) :
    ω⁻¹ f = ω (representativeAntipode ℂ G f) := (rfl)

private lemma toConvHom_inv [ContinuousInv G] (ω : TannakaSpectrum G) :
    toConvHom ω⁻¹ = (toConvHom ω)⁻¹ := by
  apply WithConv.ext; ext f; simp [toConvHom, inv_def]; rfl

/-- Convolution group structure on `TannakaSpectrum G` when `G` has continuous inversion. -/
noncomputable instance instGroup [ContinuousInv G] : Group (TannakaSpectrum G) where
  inv_mul_cancel ω := by
    apply toConvHom_injective; rw [toConvHom_mul, toConvHom_inv, toConvHom_one, inv_mul_cancel]

/-- Pointwise convergence topology on `TannakaSpectrum G`, induced by evaluation into
`representativeStarSubalgebra ℂ G → ℂ`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (TannakaSpectrum G) :=
  TopologicalSpace.induced (fun (ω : TannakaSpectrum G) (f : representativeStarSubalgebra ℂ G) ↦
    ω f) inferInstance

/-- The evaluation map `TannakaSpectrum G → (𝓡_ℂ(G) → ℂ)` is topology-inducing. -/
theorem isInducing_coeFn :
    Topology.IsInducing (fun (ω : TannakaSpectrum G) (f : representativeStarSubalgebra ℂ G) ↦
      ω f) := ⟨rfl⟩

/-- Continuity into `TannakaSpectrum G` is equivalent to coordinatewise continuity at each
representative function. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {φ : X → TannakaSpectrum G} :
    Continuous φ ↔ ∀ f : representativeStarSubalgebra ℂ G, Continuous fun x ↦ φ x f := by
  rw [isInducing_coeFn.continuous_iff, continuous_pi_iff]; rfl

/-- Evaluation at any fixed `f : representativeStarSubalgebra ℂ G` is continuous on
`TannakaSpectrum G`. -/
@[fun_prop]
theorem continuous_eval (f : representativeStarSubalgebra ℂ G) :
    Continuous fun ω : TannakaSpectrum G ↦ ω f :=
  continuous_iff.mp continuous_id f

/-- `TannakaSpectrum G` is a Hausdorff (`T2Space`) space under the pointwise topology. -/
instance instT2Space : T2Space (TannakaSpectrum G) :=
  T2Space.of_injective_continuous DFunLike.coe_injective (continuous_pi fun f ↦ continuous_eval f)

/-- `TannakaSpectrum G` is a topological group under convolution and pointwise convergence. -/
instance instIsTopologicalGroup [ContinuousInv G] : IsTopologicalGroup (TannakaSpectrum G) where
  continuous_mul := continuous_iff.mpr fun f ↦ by
    have hmul : ∀ z : representativeStarSubalgebra ℂ G ⊗[ℂ] representativeStarSubalgebra ℂ G,
        Continuous fun p : TannakaSpectrum G × TannakaSpectrum G ↦
          Algebra.TensorProduct.lmul' ℂ (S := ℂ)
            (Algebra.TensorProduct.map p.1.toStarAlgHom.toAlgHom p.2.toStarAlgHom.toAlgHom z) :=
      fun z ↦ TensorProduct.inductionOn (motive := fun w ↦
        Continuous fun p : TannakaSpectrum G × TannakaSpectrum G ↦
          Algebra.TensorProduct.lmul' ℂ (S := ℂ)
            (Algebra.TensorProduct.map p.1.toStarAlgHom.toAlgHom p.2.toStarAlgHom.toAlgHom w)) z
        (fun a b ↦ (((continuous_eval a).comp continuous_fst).mul
          ((continuous_eval b).comp continuous_snd)).congr fun _ ↦ by simp)
        (fun _ _ hu hv ↦ (hu.add hv).congr fun _ ↦ by simp)
    exact (hmul (representativeComul ℂ G f)).congr fun p ↦ (mul_apply p.1 p.2 f).symm
  continuous_inv := continuous_iff.mpr fun f ↦
    (continuous_eval (representativeAntipode ℂ G f)).congr fun ω ↦ (inv_apply ω f).symm

end TannakaSpectrum

/-- Canonical Tannaka--Krein evaluation homomorphism `ev_G : G →* TannakaSpectrum G` sending
`g : G` to point evaluation `representativeEval g` on `representativeStarSubalgebra ℂ G`. -/
noncomputable def tannakaEval (G : Type*) [Group G] [TopologicalSpace G] :
    G →* TannakaSpectrum G where
  toFun g := ⟨representativeEval g⟩
  map_one' := by ext f; simp
  map_mul' g₁ g₂ := by
    ext f
    rw [TannakaSpectrum.toStarAlgHom_apply, TannakaSpectrum.toStarAlgHom_apply,
      TannakaSpectrum.mk_apply, representativeEval_apply, TannakaSpectrum.mul_apply]
    have hev : ∀ z : representativeStarSubalgebra ℂ G ⊗[ℂ] representativeStarSubalgebra ℂ G,
        Algebra.TensorProduct.lmul' ℂ (S := ℂ)
          (Algebra.TensorProduct.map (representativeEval g₁).toAlgHom
            (representativeEval g₂).toAlgHom z) =
        representativeTensorEval ℂ G z (g₁, g₂) :=
      fun z ↦ TensorProduct.inductionOn (motive := fun w ↦
        Algebra.TensorProduct.lmul' ℂ (S := ℂ)
          (Algebra.TensorProduct.map (representativeEval g₁).toAlgHom
            (representativeEval g₂).toAlgHom w) =
        representativeTensorEval ℂ G w (g₁, g₂)) z
        (fun a b ↦ by simp) (fun u v hu hv ↦ by simp [hu, hv])
    exact (representativeTensorEval_representativeComul f g₁ g₂).symm.trans
      (hev (representativeComul ℂ G f)).symm

/-- Definitional unfolding of `tannakaEval`. -/
theorem tannakaEval_def {G : Type*} [Group G] [TopologicalSpace G] (g : G) :
    (tannakaEval G g).toStarAlgHom = representativeEval g := (rfl)

/-- Evaluation of `tannakaEval G g` on `f : representativeStarSubalgebra ℂ G` is `f g`. -/
@[simp, grind =] theorem tannakaEval_apply_apply {G : Type*} [Group G] [TopologicalSpace G]
    (g : G) (f : representativeStarSubalgebra ℂ G) :
    tannakaEval G g f = (f : C(G, ℂ)) g := by
  rw [← TannakaSpectrum.toStarAlgHom_apply, tannakaEval_def, representativeEval_apply]

/-- Continuity of `tannakaEval G : G →* TannakaSpectrum G`. -/
@[fun_prop]
theorem continuous_tannakaEval (G : Type*) [Group G] [TopologicalSpace G] :
    Continuous (tannakaEval G) :=
  TannakaSpectrum.continuous_iff.mpr fun f ↦
    (f : C(G, ℂ)).continuous.congr fun g ↦ (tannakaEval_apply_apply g f).symm

section UnitaryMatrixAndRightTranslation

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The `(b, a)`-matrix coefficient `c^m_{e_b, e_a}` of an irreducible continuous unitary model
`m : IrrepModel ℂ G`, bundled as an element of `representativeStarSubalgebra ℂ G`. -/
noncomputable def modelMatrixCoeff (m : IrrepModel ℂ G) (b a : Fin m.dim) :
    representativeStarSubalgebra ℂ G :=
  ⟨ContRepresentation.matrixCoeff m.rep m.continuous_rep (m.basis b) (m.basis a),
    (mem_representativeStarSubalgebra_iff).mpr
      (matrixCoeff_mem_representativeSubmodule m.rep m.continuous_rep (m.basis b) (m.basis a))⟩

/-- Definitional unfolding of `modelMatrixCoeff`. -/
theorem modelMatrixCoeff_def (m : IrrepModel ℂ G) (b a : Fin m.dim) :
    modelMatrixCoeff m b a =
      ⟨ContRepresentation.matrixCoeff m.rep m.continuous_rep (m.basis b) (m.basis a),
        (mem_representativeStarSubalgebra_iff).mpr
          (matrixCoeff_mem_representativeSubmodule m.rep m.continuous_rep
            (m.basis b) (m.basis a))⟩ := (rfl)

/-- Coercion of `modelMatrixCoeff m b a` to `C(G, ℂ)` is the continuous matrix coefficient
`c^m_{e_b, e_a}`. -/
@[simp, grind =] theorem coe_modelMatrixCoeff (m : IrrepModel ℂ G) (b a : Fin m.dim) :
    (modelMatrixCoeff m b a : C(G, ℂ)) =
      ContRepresentation.matrixCoeff m.rep m.continuous_rep (m.basis b) (m.basis a) := (rfl)

/-- The `m.dim × m.dim` matrix `U_m(ω)` attached to `ω : TannakaSpectrum G` and an irreducible
continuous unitary model `m : IrrepModel ℂ G`, with `(a, b)`-entry `star (ω c^m_{e_b, e_a})`. -/
noncomputable def tannakaModelMatrix (ω : TannakaSpectrum G) (m : IrrepModel ℂ G) :
    Matrix (Fin m.dim) (Fin m.dim) ℂ :=
  Matrix.of fun a b ↦ star (ω (modelMatrixCoeff m b a))

/-- Definitional unfolding of `tannakaModelMatrix`. -/
theorem tannakaModelMatrix_def (ω : TannakaSpectrum G) (m : IrrepModel ℂ G) :
    tannakaModelMatrix ω m = Matrix.of fun a b ↦ star (ω (modelMatrixCoeff m b a)) := (rfl)

/-- Entrywise evaluation of `tannakaModelMatrix ω m` at `(a, b)`. -/
@[simp, grind =] theorem tannakaModelMatrix_apply (ω : TannakaSpectrum G) (m : IrrepModel ℂ G)
    (a b : Fin m.dim) :
    tannakaModelMatrix ω m a b = star (ω (modelMatrixCoeff m b a)) := (rfl)

/-- Explicit matrix-coefficient unfolding of `tannakaModelMatrix`. -/
theorem tannakaModelMatrix_apply_matrixCoeff (ω : TannakaSpectrum G) (m : IrrepModel ℂ G)
    (a b : Fin m.dim) :
    tannakaModelMatrix ω m a b =
      star (ω ⟨ContRepresentation.matrixCoeff m.rep m.continuous_rep (m.basis b) (m.basis a),
        (mem_representativeStarSubalgebra_iff).mpr
          (matrixCoeff_mem_representativeSubmodule m.rep m.continuous_rep
            (m.basis b) (m.basis a))⟩) := (rfl)

/-- For any topological group `G` (no continuity of group operations needed), every
`ω : TannakaSpectrum G`, and every irreducible continuous unitary model `m : IrrepModel ℂ G`,
`tannakaModelMatrix ω m` is unitary. -/
theorem tannakaModelMatrix_mem_unitaryGroup (ω : TannakaSpectrum G)
    (m : IrrepModel ℂ G) :
    tannakaModelMatrix ω m ∈ Matrix.unitaryGroup (Fin m.dim) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum_rep : ∑ k : Fin m.dim,
      modelMatrixCoeff m k a * star (modelMatrixCoeff m k b) = if a = b then 1 else 0 := by
    ext g
    have hcoe_sum :
        ((∑ k : Fin m.dim, modelMatrixCoeff m k a * star (modelMatrixCoeff m k b) :
          representativeStarSubalgebra ℂ G) : C(G, ℂ)) g =
        ∑ k : Fin m.dim,
          ((modelMatrixCoeff m k a * star (modelMatrixCoeff m k b) :
            representativeStarSubalgebra ℂ G) : C(G, ℂ)) g := by
      change ((representativeStarSubalgebra ℂ G).subtype
        (∑ k : Fin m.dim, modelMatrixCoeff m k a * star (modelMatrixCoeff m k b))) g = _
      rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply]; rfl
    have hstep : ∀ k : Fin m.dim,
        ((modelMatrixCoeff m k a * star (modelMatrixCoeff m k b) :
          representativeStarSubalgebra ℂ G) : C(G, ℂ)) g =
        ContRepresentation.matrixCoeff m.rep m.continuous_rep (m.basis k) (m.basis a) g *
          ContRepresentation.matrixCoeff m.rep m.continuous_rep (m.basis b) (m.basis k) g⁻¹ :=
      fun k ↦ by
        change ContRepresentation.matrixCoeff m.rep m.continuous_rep (m.basis k) (m.basis a) g *
          star (ContRepresentation.matrixCoeff m.rep m.continuous_rep (m.basis k) (m.basis b) g) = _
        rw [RCLike.star_def,
          ← ContRepresentation.matrixCoeff_apply_inv m.continuous_rep m.isUnitary]
    rw [hcoe_sum]
    simp_rw [hstep, ← ContRepresentation.matrixCoeff_apply_mul_eq_sum m.rep m.continuous_rep m.basis
        (m.basis b) (m.basis a) g g⁻¹, mul_inv_cancel, ContRepresentation.matrixCoeff_apply_one,
      orthonormal_iff_ite.mp m.basis.orthonormal b a]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  have happ := congrArg (fun x ↦ star (ω x)) hsum_rep
  simp only [map_sum, map_mul, map_star, star_sum, star_mul, star_star] at happ
  have h_lhs : (∑ x : Fin m.dim, tannakaModelMatrix ω m a x *
      (star (tannakaModelMatrix ω m)) x b) =
      ∑ x : Fin m.dim, ω (modelMatrixCoeff m x b) * star (ω (modelMatrixCoeff m x a)) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [tannakaModelMatrix, Matrix.star_apply, mul_comm]
  rw [h_lhs, happ]; split_ifs <;> simp

/-- Right translation `R_ω = (id ⊗ ω) ∘ Δ_G` on `representativeStarSubalgebra ℂ G` as a unital
`⋆`-algebra endomorphism. -/
noncomputable def tannakaRightTrans (ω : TannakaSpectrum G) :
    representativeStarSubalgebra ℂ G →⋆ₐ[ℂ] representativeStarSubalgebra ℂ G :=
  { (Algebra.TensorProduct.rid ℂ ℂ (representativeStarSubalgebra ℂ G)).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id ℂ (representativeStarSubalgebra ℂ G))
        ω.toStarAlgHom.toAlgHom).comp (representativeComul ℂ G)) with
    map_star' f := by
      let ρ := (Algebra.TensorProduct.rid ℂ ℂ (representativeStarSubalgebra ℂ G)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id ℂ (representativeStarSubalgebra ℂ G))
          ω.toStarAlgHom.toAlgHom)
      have hstar : ∀ z : representativeStarSubalgebra ℂ G ⊗[ℂ] representativeStarSubalgebra ℂ G,
          ρ (star z) = star (ρ z) :=
        fun z ↦ TensorProduct.inductionOn (motive := fun w ↦ ρ (star w) = star (ρ w)) z
          (fun a b ↦ by simp [ρ, map_star, star_smul]) (fun u v hu hv ↦ by simp [hu, hv])
      change ρ (representativeComul ℂ G (star f)) = star (ρ (representativeComul ℂ G f))
      rw [representativeComul_star, hstar] }

/-- Definitional unfolding of `tannakaRightTrans`. -/
theorem tannakaRightTrans_def (ω : TannakaSpectrum G) (f : representativeStarSubalgebra ℂ G) :
    tannakaRightTrans ω f =
      (Algebra.TensorProduct.rid ℂ ℂ (representativeStarSubalgebra ℂ G))
        (Algebra.TensorProduct.map (AlgHom.id ℂ (representativeStarSubalgebra ℂ G))
          ω.toStarAlgHom.toAlgHom (representativeComul ℂ G f)) := (rfl)

private lemma tannakaRightTrans_eq_rid_lTensor (ω : TannakaSpectrum G)
    (f : representativeStarSubalgebra ℂ G) :
    tannakaRightTrans ω f =
      TensorProduct.rid ℂ (representativeStarSubalgebra ℂ G)
        (LinearMap.lTensor (representativeStarSubalgebra ℂ G)
          ω.toStarAlgHom.toAlgHom.toLinearMap (representativeComul ℂ G f)) := by
  rw [tannakaRightTrans_def]
  exact TensorProduct.inductionOn (motive := fun w ↦
    (Algebra.TensorProduct.rid ℂ ℂ (representativeStarSubalgebra ℂ G))
      (Algebra.TensorProduct.map (AlgHom.id ℂ (representativeStarSubalgebra ℂ G))
        ω.toStarAlgHom.toAlgHom w) =
    TensorProduct.rid ℂ (representativeStarSubalgebra ℂ G)
      (LinearMap.lTensor (representativeStarSubalgebra ℂ G)
        ω.toStarAlgHom.toAlgHom.toLinearMap w)) (representativeComul ℂ G f)
    (fun a b ↦ by simp) (fun u v hu hv ↦ by simp [hu, hv])

/-- Right translation by `1 : TannakaSpectrum G` is the identity `⋆`-algebra homomorphism. -/
@[simp, grind =] theorem tannakaRightTrans_one_eq :
    tannakaRightTrans (1 : TannakaSpectrum G) =
      StarAlgHom.id ℂ (representativeStarSubalgebra ℂ G) := by
  ext f g
  rw [tannakaRightTrans_eq_rid_lTensor, TannakaSpectrum.one_def,
    rid_lTensor_representativeCounit_comul]; rfl

/-- Action of `tannakaRightTrans ω` on a model matrix coefficient `c^m_{e_b, e_a}`:
`R_ω(c^m_{e_b, e_a}) = ∑ k, star (U_m(ω)_{k, b}) • c^m_{e_k, e_a}`. -/
theorem tannakaRightTrans_modelMatrixCoeff (ω : TannakaSpectrum G) (m : IrrepModel ℂ G)
    (b a : Fin m.dim) :
    tannakaRightTrans ω (modelMatrixCoeff m b a) =
      ∑ k : Fin m.dim, star (tannakaModelMatrix ω m k b) • modelMatrixCoeff m k a := by
  rw [tannakaRightTrans_eq_rid_lTensor]
  have hcomul : representativeComul ℂ G (modelMatrixCoeff m b a) =
      ∑ k : Fin m.dim, modelMatrixCoeff m k a ⊗ₜ[ℂ] modelMatrixCoeff m b k :=
    representativeComul_matrixCoeff m.rep m.continuous_rep m.basis (m.basis b) (m.basis a)
  rw [hcomul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma tannakaRightTrans_matrixCoeff {V ι : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (ω : TannakaSpectrum G)
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) (e : OrthonormalBasis ι ℂ V) (v w : V) :
    tannakaRightTrans ω ⟨ContRepresentation.matrixCoeff π hπ v w,
      (mem_representativeStarSubalgebra_iff).mpr
        (matrixCoeff_mem_representativeSubmodule π hπ v w)⟩ =
    ∑ k : ι,
      ω ⟨ContRepresentation.matrixCoeff π hπ v (e k),
        (mem_representativeStarSubalgebra_iff).mpr
          (matrixCoeff_mem_representativeSubmodule π hπ v (e k))⟩ •
      ⟨ContRepresentation.matrixCoeff π hπ (e k) w,
        (mem_representativeStarSubalgebra_iff).mpr
          (matrixCoeff_mem_representativeSubmodule π hπ (e k) w)⟩ := by
  rw [tannakaRightTrans_def, representativeComul_matrixCoeff π hπ e v w, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Algebra.TensorProduct.rid_tmul]

/-- Right translation is a group action homomorphism:
`tannakaRightTrans (ω₁ * ω₂) = (tannakaRightTrans ω₁).comp (tannakaRightTrans ω₂)`. -/
theorem tannakaRightTrans_mul_eq (ω₁ ω₂ : TannakaSpectrum G) :
    tannakaRightTrans (ω₁ * ω₂) = (tannakaRightTrans ω₁).comp (tannakaRightTrans ω₂) := by
  let L₁ := (tannakaRightTrans (ω₁ * ω₂)).toAlgHom.toLinearMap
  let L₂ := ((tannakaRightTrans ω₁).comp (tannakaRightTrans ω₂)).toAlgHom.toLinearMap
  have hle : representativeSubmodule ℂ G ≤
      (LinearMap.eqLocus L₁ L₂).map (representativeStarSubalgebra ℂ G).toSubmodule.subtype := by
    rw [representativeSubmodule_eq_span, Submodule.span_le]; intro g hg
    rw [Set.mem_ofPred_eq, isRepresentative_iff] at hg
    obtain ⟨n, π, hπ, v, w, rfl⟩ := hg
    let e := EuclideanSpace.basisFun (Fin n) ℂ
    let c := fun x y : EuclideanSpace ℂ (Fin n) ↦
      (⟨ContRepresentation.matrixCoeff π hπ x y,
        (mem_representativeStarSubalgebra_iff).mpr
          (matrixCoeff_mem_representativeSubmodule π hπ x y)⟩ :
        representativeStarSubalgebra ℂ G)
    refine ⟨c v w, ?_, rfl⟩
    change tannakaRightTrans (ω₁ * ω₂) (c v w) =
      tannakaRightTrans ω₁ (tannakaRightTrans ω₂ (c v w))
    rw [tannakaRightTrans_matrixCoeff (ω₁ * ω₂) π hπ e v w,
      tannakaRightTrans_matrixCoeff ω₂ π hπ e v w, map_sum]
    have hmul_coeff : ∀ k : Fin n,
        (ω₁ * ω₂) (c v (e k)) = ∑ j : Fin n, ω₁ (c (e j) (e k)) * ω₂ (c v (e j)) := fun k ↦ by
      rw [TannakaSpectrum.mul_apply]
      have hc : representativeComul ℂ G (c v (e k)) =
          ∑ j : Fin n, c (e j) (e k) ⊗ₜ[ℂ] c v (e j) :=
        representativeComul_matrixCoeff π hπ e v (e k)
      rw [hc, map_sum, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    calc
      ∑ k : Fin n, (ω₁ * ω₂) (c v (e k)) • c (e k) w
        = ∑ k : Fin n, ∑ j : Fin n, (ω₁ (c (e j) (e k)) * ω₂ (c v (e j))) • c (e k) w :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hmul_coeff k, Finset.sum_smul]
      _ = ∑ j : Fin n, ω₂ (c v (e j)) • ∑ k : Fin n, ω₁ (c (e j) (e k)) • c (e k) w := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, mul_comm]
      _ = ∑ j : Fin n, tannakaRightTrans ω₁ (ω₂ (c v (e j)) • c (e j) w) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [map_smul, tannakaRightTrans_matrixCoeff ω₁ π hπ e (e j) w]
  ext f g
  obtain ⟨f', hf', heq⟩ := hle ((mem_representativeStarSubalgebra_iff).mp f.2)
  exact congrArg (fun h : representativeStarSubalgebra ℂ G ↦ (h : C(G, ℂ)) g)
    (Subtype.ext heq ▸ hf')

/-- Evaluating `tannakaRightTrans ω f` at `1 : G` recovers `ω f`. -/
@[simp, grind =] theorem coe_tannakaRightTrans_apply_one (ω : TannakaSpectrum G)
    (f : representativeStarSubalgebra ℂ G) :
    (tannakaRightTrans ω f : C(G, ℂ)) 1 = ω f := by
  rw [← representativeCounit_apply, tannakaRightTrans_eq_rid_lTensor]
  let R := representativeStarSubalgebra ℂ G
  let L₁ : R ⊗[ℂ] R →ₗ[ℂ] ℂ :=
    (representativeCounit ℂ G).toLinearMap ∘ₗ (TensorProduct.rid ℂ R).toLinearMap ∘ₗ
      LinearMap.lTensor R ω.toStarAlgHom.toAlgHom.toLinearMap
  let L₂ : R ⊗[ℂ] R →ₗ[ℂ] ℂ :=
    ω.toStarAlgHom.toAlgHom.toLinearMap ∘ₗ (TensorProduct.lid ℂ R).toLinearMap ∘ₗ
      LinearMap.rTensor R (representativeCounit ℂ G).toLinearMap
  have h1 : L₁ = L₂ :=
    TensorProduct.ext (LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by
      change L₁ (a ⊗ₜ[ℂ] b) = L₂ (a ⊗ₜ[ℂ] b)
      simp only [L₁, L₂, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        StarAlgHom.coe_toAlgHom, TensorProduct.rid_tmul, TensorProduct.lid_tmul,
        map_smul, smul_eq_mul]
      rw [TannakaSpectrum.toStarAlgHom_apply,
        representativeCounit_apply (a : representativeStarSubalgebra ℂ G), mul_comm])
  change L₁ (representativeComul ℂ G f) = ω f
  rw [h1]; exact congrArg ω (lid_rTensor_representativeCounit_comul f)

private noncomputable def skeletonRepFamily {ι : Type*} (models : ι → IrrepModel ℂ G)
    (x : Σ i : ι, Fin (models i).dim × Fin (models i).dim) :
    representativeStarSubalgebra ℂ G :=
  (Real.sqrt (models x.1).dim : ℂ) • modelMatrixCoeff (models x.1) x.2.1 x.2.2

private noncomputable def peterWeylRepFamily
    (x : Σ i : IrrepClass ℂ G, Fin (IrrepClass.model i).dim × Fin (IrrepClass.model i).dim) :
    representativeStarSubalgebra ℂ G :=
  skeletonRepFamily (IrrepClass.model (𝕜 := ℂ) (G := G)) x

private lemma tannakaRightTrans_peterWeylRepFamily (ω : TannakaSpectrum G)
    (x : Σ i : IrrepClass ℂ G, Fin (IrrepClass.model i).dim × Fin (IrrepClass.model i).dim) :
    tannakaRightTrans ω (peterWeylRepFamily x) =
      ∑ k : Fin (IrrepClass.model x.1).dim,
        star (tannakaModelMatrix ω (IrrepClass.model x.1) k x.2.1) •
          peterWeylRepFamily ⟨x.1, k, x.2.2⟩ := by
  dsimp only [peterWeylRepFamily, skeletonRepFamily]
  rw [map_smul, tannakaRightTrans_modelMatrixCoeff, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

private lemma skeleton_model_matrixCoeff_mem_span
    {ι : Type*} (models : ι → IrrepModel ℂ G) (i : ι)
    (x y : EuclideanSpace ℂ (Fin (models i).dim)) :
    ContRepresentation.matrixCoeff (models i).rep (models i).continuous_rep x y ∈
      (Submodule.span ℂ (Set.range (skeletonRepFamily models))).map
        (representativeStarSubalgebra ℂ G).toSubmodule.subtype := by
  set P := (Submodule.span ℂ (Set.range (skeletonRepFamily models))).map
    (representativeStarSubalgebra ℂ G).toSubmodule.subtype
  have hbase : ∀ b a : Fin (models i).dim,
      ContRepresentation.matrixCoeff (models i).rep (models i).continuous_rep
        ((models i).basis b) ((models i).basis a) ∈ P := fun b a ↦ by
    have hd : (0 : ℝ) < (models i).dim := by exact_mod_cast (models i).dim_pos
    have hne : (Real.sqrt (models i).dim : ℂ) ≠ 0 := by simpa using (Real.sqrt_pos.2 hd).ne'
    let idx : Σ j : ι, Fin (models j).dim × Fin (models j).dim := ⟨i, b, a⟩
    refine ⟨(Real.sqrt (models i).dim : ℂ)⁻¹ • skeletonRepFamily models idx,
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self idx)), ?_⟩
    dsimp only [skeletonRepFamily, idx]; rw [smul_smul, inv_mul_cancel₀ hne, one_smul]; rfl
  rw [((models i).basis.sum_repr' x).symm, ((models i).basis.sum_repr' y).symm,
    ← ContRepresentation.matrixCoeffₛₗ_apply_apply, map_sum]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  rw [map_smul]; refine Submodule.smul_mem _ _ ?_
  rw [map_sum, LinearMap.sum_apply]; refine Submodule.sum_mem _ fun b _ ↦ ?_
  rw [ContRepresentation.matrixCoeffₛₗ_apply_apply, ContRepresentation.matrixCoeff_smul_left]
  exact Submodule.smul_mem _ _ (hbase b a)

private lemma skeleton_irr_matrixCoeff_mem_span
    {ι : Type*} {models : ι → IrrepModel ℂ G} (hskel : IsIrrepSkeleton models)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {ρ : ContRepresentation ℂ G W} (hρ : Continuous ρ)
    (hρu : ContRepresentation.IsUnitary ρ) (hρirr : ρ.toRepresentation.IsIrreducible)
    (x y : W) :
    ContRepresentation.matrixCoeff ρ hρ x y ∈
      (Submodule.span ℂ (Set.range (skeletonRepFamily models))).map
        (representativeStarSubalgebra ℂ G).toSubmodule.subtype := by
  set e := (stdOrthonormalBasis ℂ W).repr
  obtain ⟨i, e', hi⟩ := hskel.exists_congr_eq _
    (ContinuousLinearEquiv.congr e.toContinuousLinearEquiv ρ)
    (ContinuousLinearEquiv.continuous_congr _ hρ) (hρu.congr e)
    (ContinuousLinearEquiv.isIrreducible_congr _ hρirr)
  have heq : ContRepresentation.matrixCoeff ρ hρ x y =
      ContRepresentation.matrixCoeff (models i).rep (models i).continuous_rep
        (e' (e x)) (e' (e y)) := by
    ext g
    have hg : (models i).rep g = ContinuousLinearEquiv.congr e'.toContinuousLinearEquiv
        (ContinuousLinearEquiv.congr e.toContinuousLinearEquiv ρ) g := by rw [hi]
    rw [ContRepresentation.matrixCoeff_apply, ContRepresentation.matrixCoeff_apply, hg]; simp
  rw [heq]; exact skeleton_model_matrixCoeff_mem_span models i _ _

private lemma skeleton_unitary_matrixCoeff_mem_span
    {ι : Type*} {models : ι → IrrepModel ℂ G} (hskel : IsIrrepSkeleton models)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {π : ContRepresentation ℂ G V} (hπ : Continuous π) (hu : ContRepresentation.IsUnitary π)
    (v w : V) :
    ContRepresentation.matrixCoeff π hπ v w ∈
      (Submodule.span ℂ (Set.range (skeletonRepFamily models))).map
        (representativeStarSubalgebra ℂ G).toSubmodule.subtype := by
  set P := (Submodule.span ℂ (Set.range (skeletonRepFamily models))).map
    (representativeStarSubalgebra ℂ G).toSubmodule.subtype
  obtain ⟨n, U, hirr, -, hint, -⟩ := hu.exists_orthogonal_irreducible_decomposition
  let S : Submodule ℂ V :=
    { carrier := {x | ∀ y, ContRepresentation.matrixCoeff π hπ x y ∈ P}
      add_mem' := fun ha hb y ↦ by
        rw [ContRepresentation.matrixCoeff_add_left]; exact add_mem (ha y) (hb y)
      zero_mem' := fun y ↦ by rw [ContRepresentation.matrixCoeff_zero_left]; exact zero_mem _
      smul_mem' := fun c _ ha y ↦ by
        rw [ContRepresentation.matrixCoeff_smul_left]; exact Submodule.smul_mem _ _ (ha y) }
  have hle : ∀ r, (U r).toSubmodule ≤ S := fun r x hx y ↦ by
    have hU : ∀ g, ∀ z ∈ (U r).toSubmodule, π g z ∈ (U r).toSubmodule :=
      fun g z hz ↦ (U r).apply_mem_toSubmodule g hz
    have hirr' : (ContRepresentation.subrepresentation π (U r).toSubmodule
        hU).toRepresentation.IsIrreducible := by
      rw [ContRepresentation.toRepresentation_subrepresentation]; exact hirr r
    have hproj : ContRepresentation.matrixCoeff π hπ x y =
        ContRepresentation.matrixCoeff π hπ x ((U r).toSubmodule.starProjection y) := by
      ext g; rw [ContRepresentation.matrixCoeff_apply, ContRepresentation.matrixCoeff_apply]
      calc ⟪π g x, y⟫_ℂ = ⟪(U r).toSubmodule.starProjection (π g x), y⟫_ℂ := by
            rw [Submodule.starProjection_eq_self_iff.2 (hU g x hx)]
        _ = ⟪π g x, (U r).toSubmodule.starProjection y⟫_ℂ :=
            Submodule.inner_starProjection_left_eq_right _ _ _
    rw [hproj, ← ContRepresentation.matrixCoeff_subrepresentation (π := π) (hπ := hπ) hU
      (⟨x, hx⟩ : (U r).toSubmodule)
      ⟨(U r).toSubmodule.starProjection y, (U r).toSubmodule.starProjection_apply_mem y⟩]
    exact skeleton_irr_matrixCoeff_mem_span hskel
      (ContRepresentation.continuous_subrepresentation hπ) (hu.subrepresentation hU) hirr' _ _
  exact (hint.submodule_iSup_eq_top ▸ iSup_le hle) Submodule.mem_top w

private lemma mem_span_skeleton_of_compact [IsTopologicalGroup G] [CompactSpace G]
    {ι : Type*} {models : ι → IrrepModel ℂ G} (hskel : IsIrrepSkeleton models)
    (f : representativeStarSubalgebra ℂ G) :
    f ∈ Submodule.span ℂ (Set.range (skeletonRepFamily models)) := by
  set P := Submodule.span ℂ (Set.range (skeletonRepFamily models))
  have hrep_le : representativeSubmodule ℂ G ≤
      P.map (representativeStarSubalgebra ℂ G).toSubmodule.subtype := by
    rw [representativeSubmodule_eq_span, Submodule.span_le]; intro g hg
    rw [Set.mem_ofPred_eq, isRepresentative_iff_exists_isUnitary] at hg
    obtain ⟨_, π, hπ, hu, v, w, rfl⟩ := hg
    exact skeleton_unitary_matrixCoeff_mem_span hskel hπ hu v w
  obtain ⟨f', hf', heq⟩ := hrep_le ((mem_representativeStarSubalgebra_iff).mp f.2)
  exact Subtype.ext heq ▸ hf'

end UnitaryMatrixAndRightTranslation

section L2Isometry

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma toLp_peterWeylRepFamily
    (x : Σ i : IrrepClass ℂ G, Fin (IrrepClass.model i).dim × Fin (IrrepClass.model i).dim) :
    ContinuousMap.toLp 2 (haarProb G) ℂ (peterWeylRepFamily x : C(G, ℂ)) =
      peterWeylFamily (IrrepClass.model (𝕜 := ℂ) (G := G)) x := by
  rw [peterWeylFamily_eq_toLp]; rfl

private lemma orthonormal_toLp_tannakaRightTrans_peterWeylRepFamily (ω : TannakaSpectrum G) :
    Orthonormal ℂ (fun x : Σ i : IrrepClass ℂ G,
        Fin (IrrepClass.model i).dim × Fin (IrrepClass.model i).dim ↦
      ContinuousMap.toLp 2 (haarProb G) ℂ
        (tannakaRightTrans ω (peterWeylRepFamily x) : C(G, ℂ))) := by
  classical
  have horth := (isIrrepSkeleton_model ℂ G).orthonormal_peterWeylFamily
  rw [orthonormal_iff_ite] at horth ⊢
  rintro ⟨i₁, b₁, a₁⟩ ⟨i₂, b₂, a₂⟩
  have hexp : ∀ (i : IrrepClass ℂ G) (b a : Fin (IrrepClass.model i).dim),
      ContinuousMap.toLp 2 (haarProb G) ℂ
        (tannakaRightTrans ω (peterWeylRepFamily ⟨i, b, a⟩) : C(G, ℂ)) =
      ∑ k : Fin (IrrepClass.model i).dim,
        star (tannakaModelMatrix ω (IrrepClass.model i) k b) •
          peterWeylFamily (IrrepClass.model (𝕜 := ℂ) (G := G)) ⟨i, k, a⟩ := fun i b a ↦ by
    rw [tannakaRightTrans_peterWeylRepFamily]
    have hcoe : ((∑ k : Fin (IrrepClass.model i).dim,
        star (tannakaModelMatrix ω (IrrepClass.model i) k b) •
          peterWeylRepFamily ⟨i, k, a⟩ : representativeStarSubalgebra ℂ G) : C(G, ℂ)) =
      ∑ k : Fin (IrrepClass.model i).dim,
        star (tannakaModelMatrix ω (IrrepClass.model i) k b) •
          (peterWeylRepFamily ⟨i, k, a⟩ : C(G, ℂ)) :=
      map_sum (representativeStarSubalgebra ℂ G).toSubmodule.subtype _ _
    rw [hcoe, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, toLp_peterWeylRepFamily]
  rw [hexp, hexp, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, horth]
  by_cases hi : i₁ = i₂
  · subst hi
    by_cases ha : a₁ = a₂
    · subst ha
      have hentry := congrArg star (congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp
        (tannakaModelMatrix_mem_unitaryGroup ω (IrrepClass.model i₁))) b₁) b₂)
      rw [Matrix.mul_apply, Matrix.one_apply, star_sum] at hentry
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
        (hentry.trans (by by_cases hb : b₁ = b₂ <;> simp [hb]))
      rw [← Finset.mul_sum]
      have hcollapse : (∑ x_1 : Fin (IrrepClass.model i₁).dim,
          star (tannakaModelMatrix ω (IrrepClass.model i₁) x_1 b₂) *
            if (⟨i₁, k, a₁⟩ : Σ i : IrrepClass ℂ G,
                Fin (IrrepClass.model i).dim × Fin (IrrepClass.model i).dim) =
              ⟨i₁, x_1, a₁⟩ then 1 else 0) =
          star (tannakaModelMatrix ω (IrrepClass.model i₁) k b₂) := by simp
      rw [hcollapse, Matrix.star_apply, star_mul', RCLike.star_def, mul_comm]
    · simp [ha]
  · have hne : ∀ (b : Fin (IrrepClass.model i₁).dim) (b' : Fin (IrrepClass.model i₂).dim)
        (a : Fin (IrrepClass.model i₁).dim) (a' : Fin (IrrepClass.model i₂).dim),
        (⟨i₁, b, a⟩ : Σ i : IrrepClass ℂ G,
          Fin (IrrepClass.model i).dim × Fin (IrrepClass.model i).dim) ≠ ⟨i₂, b', a'⟩ :=
      fun _ _ _ _ h ↦ hi (congrArg Sigma.fst h)
    simp [hne]

/-- **Right-translation `L²`-isometry identity**: for every compact topological group `G`,
every `ω : TannakaSpectrum G`, and every `f : representativeStarSubalgebra ℂ G`,
`tannakaRightTrans ω` preserves the `L²(G, haarProb G)` norm. -/
theorem norm_toLp_tannakaRightTrans (ω : TannakaSpectrum G)
    (f : representativeStarSubalgebra ℂ G) :
    ‖ContinuousMap.toLp 2 (haarProb G) ℂ (tannakaRightTrans ω f : C(G, ℂ))‖ =
      ‖ContinuousMap.toLp 2 (haarProb G) ℂ (f : C(G, ℂ))‖ := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (mem_span_skeleton_of_compact (isIrrepSkeleton_model ℂ G) f)
  let toLpSub : representativeStarSubalgebra ℂ G →ₗ[ℂ] Lp ℂ 2 (haarProb G) :=
    (ContinuousMap.toLp 2 (haarProb G) ℂ).toLinearMap ∘ₗ
      (representativeStarSubalgebra ℂ G).toSubmodule.subtype
  have hmap_lhs :
      ContinuousMap.toLp 2 (haarProb G) ℂ
        (tannakaRightTrans ω (c.sum fun x a ↦ a • peterWeylRepFamily x) : C(G, ℂ)) =
      Finsupp.linearCombination ℂ
        (fun x ↦ ContinuousMap.toLp 2 (haarProb G) ℂ
          (tannakaRightTrans ω (peterWeylRepFamily x) : C(G, ℂ))) c := by
    change toLpSub ((tannakaRightTrans ω).toAlgHom.toLinearMap
      (c.sum fun x a ↦ a • peterWeylRepFamily x)) = _
    rw [Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum]
    exact Finsupp.sum_congr fun x _ ↦ by
      change toLpSub (tannakaRightTrans ω (c x • peterWeylRepFamily x)) = _
      rw [map_smul, map_smul]; rfl
  have hmap_rhs :
      ContinuousMap.toLp 2 (haarProb G) ℂ
        ((c.sum fun x a ↦ a • peterWeylRepFamily x : representativeStarSubalgebra ℂ G) : C(G, ℂ)) =
      Finsupp.linearCombination ℂ
        (fun x ↦ peterWeylFamily (IrrepClass.model (𝕜 := ℂ) (G := G)) x) c := by
    change toLpSub (c.sum fun x a ↦ a • peterWeylRepFamily x) = _
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun x _ ↦ by
      rw [map_smul]; exact congrArg (c x • ·) (toLp_peterWeylRepFamily x)
  have hsq :
      ‖ContinuousMap.toLp 2 (haarProb G) ℂ
        (tannakaRightTrans ω (c.sum fun x a ↦ a • peterWeylRepFamily x) : C(G, ℂ))‖ ^ 2 =
      ‖ContinuousMap.toLp 2 (haarProb G) ℂ
        ((c.sum fun x a ↦ a • peterWeylRepFamily x : representativeStarSubalgebra ℂ G) :
          C(G, ℂ))‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, hmap_lhs, hmap_rhs,
      (orthonormal_toLp_tannakaRightTrans_peterWeylRepFamily ω).inner_finsupp_eq_sum_left,
      (isIrrepSkeleton_model ℂ G).orthonormal_peterWeylFamily.inner_finsupp_eq_sum_left]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end L2Isometry

section BoundednessAndExtension

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Automatic uniform boundedness** of the Tannaka--Krein `⋆`-spectrum on a compact topological
group: every `ω : TannakaSpectrum G` satisfies `‖ω f‖ ≤ ‖(f : C(G, ℂ))‖` for all
`f : representativeStarSubalgebra ℂ G`, with no topological continuity assumption on `ω`. -/
theorem norm_apply_le_norm (ω : TannakaSpectrum G) (f : representativeStarSubalgebra ℂ G) :
    ‖ω f‖ ≤ ‖(f : C(G, ℂ))‖ := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  -- Step 1: Assume `‖f‖ < ‖ω f‖`, pick an intermediate threshold `M`, and find an open set
  -- `U = {x | M < ‖R_ω(f)(x)‖}` of strictly positive Haar measure around `1`.
  by_contra hlt
  obtain ⟨M, hMf, hMω⟩ := exists_between (lt_of_not_ge hlt)
  have hM_pos : 0 < M := (norm_nonneg (f : C(G, ℂ))).trans_lt hMf
  set F : C(G, ℂ) := (tannakaRightTrans ω f : C(G, ℂ))
  let U : Set G := {x : G | M < ‖F x‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_norm.comp F.continuous)
  have hF1 : M < ‖F 1‖ := by simpa [F] using hMω
  have hμU_pos_enn : 0 < haarProb G U := hU_open.measure_pos (haarProb G) ⟨1, hF1⟩
  have hμU_pos : 0 < (haarProb G).real U :=
    ENNReal.toReal_pos hμU_pos_enn.ne' (measure_ne_top (haarProb G) U)
  -- Step 2: Combine Markov's inequality on `U` with the `L²`-isometry of `tannakaRightTrans ω`
  -- applied to `f ^ n` to obtain `M ^ (2 * n) * μ(U) ≤ ‖f‖ ^ (2 * n)` for all `n`.
  have hmass : measureUnivNNReal (haarProb G) = 1 :=
    ENNReal.coe_inj.1 (by simp [coe_measureUnivNNReal])
  have hop : ‖(ContinuousMap.toLp (E := ℂ) 2 (haarProb G) ℂ)‖ ≤ 1 := by
    simpa [hmass] using ContinuousMap.toLp_norm_le (E := ℂ) (p := 2) (𝕜 := ℂ) (haarProb G)
  have hbound_n : ∀ n : ℕ,
      M ^ (2 * n) * (haarProb G).real U ≤ ‖(f : C(G, ℂ))‖ ^ (2 * n) := fun n ↦ by
    have hint : Integrable (fun x : G ↦ ‖F x‖ ^ (2 * n)) (haarProb G) :=
      ((continuous_norm.comp F.continuous).pow (2 * n)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmeas_mono : (haarProb G).real U ≤
        (haarProb G).real {x : G | M ^ (2 * n) ≤ ‖F x‖ ^ (2 * n)} :=
      measureReal_mono (fun _ hx ↦ pow_le_pow_left₀ hM_pos.le (le_of_lt hx) (2 * n))
        (measure_ne_top _ _)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := haarProb G)
      (Filter.Eventually.of_forall fun x ↦ pow_nonneg (norm_nonneg (F x)) (2 * n))
      hint (M ^ (2 * n))
    have hint_eq : ∫ x : G, ‖F x‖ ^ (2 * n) ∂haarProb G =
        ‖ContinuousMap.toLp 2 (haarProb G) ℂ (F ^ n)‖ ^ 2 := by
      rw [@norm_sq_eq_re_inner ℂ,
        congrArg RCLike.re (ContinuousMap.inner_toLp (haarProb G) (F ^ n) (F ^ n))]
      have hpt : ∀ x : G, (F ^ n) x * (starRingEnd ℂ) ((F ^ n) x) =
          Complex.ofReal (‖F x‖ ^ (2 * n)) := fun x ↦ by
        rw [RCLike.mul_conj, ContinuousMap.pow_apply, norm_pow]
        change ((‖F x‖ ^ n : ℝ) : ℂ) ^ 2 = ((‖F x‖ ^ (2 * n) : ℝ) : ℂ)
        norm_cast; rw [← pow_mul, mul_comm]
      simp_rw [hpt, integral_complex_ofReal]; simp
    have hFn_eq : (F ^ n : C(G, ℂ)) = (tannakaRightTrans ω (f ^ n) : C(G, ℂ)) := by
      rw [map_pow]; rfl
    have hl2 : ‖ContinuousMap.toLp 2 (haarProb G) ℂ (F ^ n)‖ ≤ ‖(f : C(G, ℂ))‖ ^ n := by
      rw [hFn_eq, norm_toLp_tannakaRightTrans]
      change ‖ContinuousMap.toLp 2 (haarProb G) ℂ ((f : C(G, ℂ)) ^ n)‖ ≤ _
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul hop (norm_pow_le (f : C(G, ℂ)) n) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _))
    calc
      M ^ (2 * n) * (haarProb G).real U
        ≤ M ^ (2 * n) * (haarProb G).real {x : G | M ^ (2 * n) ≤ ‖F x‖ ^ (2 * n)} :=
          mul_le_mul_of_nonneg_left hmeas_mono (pow_nonneg hM_pos.le _)
      _ ≤ ‖ContinuousMap.toLp 2 (haarProb G) ℂ (F ^ n)‖ ^ 2 := hint_eq ▸ hmarkov
      _ ≤ (‖(f : C(G, ℂ))‖ ^ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hl2 2
      _ = ‖(f : C(G, ℂ))‖ ^ (2 * n) := by rw [← pow_mul, mul_comm]
  -- Step 3: Derive a contradiction as `n → ∞` (immediately if `‖f‖ = 0`, else via Bernoulli's
  -- inequality for `r = M / ‖f‖ > 1`).
  rcases eq_or_lt_of_le (norm_nonneg (f : C(G, ℂ))) with hf0 | hf_pos
  · have h1 := hbound_n 1; rw [← hf0] at h1; norm_num at h1
    exact (mul_pos (pow_pos hM_pos 2) hμU_pos).not_ge h1
  · set r : ℝ := M / ‖(f : C(G, ℂ))‖
    have hr : 1 < r := (one_lt_div hf_pos).mpr hMf
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 - (haarProb G).real U) / ((haarProb G).real U * (r - 1)))
    have hbernoulli : 1 + (n : ℝ) * (r - 1) ≤ r ^ n := by
      simpa using one_add_mul_sub_le_pow (a := r) (by linarith) n
    have hstep := (div_lt_iff₀ (mul_pos hμU_pos (sub_pos.mpr hr))).mp hn
    have hgt1 : 1 < r ^ (2 * n) * (haarProb G).real U :=
      calc (1 : ℝ) < (1 + (n : ℝ) * (r - 1)) * (haarProb G).real U := by linarith
        _ ≤ r ^ n * (haarProb G).real U := mul_le_mul_of_nonneg_right hbernoulli hμU_pos.le
        _ ≤ r ^ (2 * n) * (haarProb G).real U :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr.le (by omega)) hμU_pos.le
    have hle1 : r ^ (2 * n) * (haarProb G).real U ≤ 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_one (pow_pos hf_pos (2 * n))]; exact hbound_n n
    exact hgt1.not_ge hle1

/-- Every `ω : TannakaSpectrum G` on a compact topological group is a continuous linear functional
on `representativeStarSubalgebra ℂ G` of operator norm at most `1`. -/
noncomputable def tannakaToCLM (ω : TannakaSpectrum G) :
    representativeStarSubalgebra ℂ G →L[ℂ] ℂ :=
  LinearMap.mkContinuous ω.toStarAlgHom.toAlgHom.toLinearMap 1 fun f ↦ by
    rw [one_mul]; exact norm_apply_le_norm ω f

/-- Definitional unfolding of `tannakaToCLM`. -/
theorem tannakaToCLM_def (ω : TannakaSpectrum G) :
    (tannakaToCLM ω : representativeStarSubalgebra ℂ G → ℂ) = ⇑ω := (rfl)

/-- Pointwise evaluation of `tannakaToCLM ω` agrees with `ω`. -/
@[simp, grind =] theorem tannakaToCLM_apply (ω : TannakaSpectrum G)
    (f : representativeStarSubalgebra ℂ G) : tannakaToCLM ω f = ω f := (rfl)

private noncomputable def representativeSubtypeCLM :
    representativeStarSubalgebra ℂ G →L[ℂ] C(G, ℂ) :=
  LinearMap.mkContinuous (representativeStarSubalgebra ℂ G).toSubmodule.subtype 1 fun _ ↦ by
    rw [one_mul]; rfl

private lemma denseRange_representativeSubtypeCLM :
    DenseRange (representativeSubtypeCLM (G := G)) := by
  rw [DenseRange]
  have hrange : Set.range (representativeSubtypeCLM (G := G)) =
      (representativeSubmodule ℂ G : Set C(G, ℂ)) :=
    Set.ext fun F ↦ ⟨fun ⟨f, hf⟩ ↦ hf ▸ (mem_representativeStarSubalgebra_iff).mp f.2,
      fun hF ↦ ⟨⟨F, (mem_representativeStarSubalgebra_iff).mpr hF⟩, rfl⟩⟩
  rw [hrange]; exact dense_representativeSubmodule ℂ G

omit [IsTopologicalGroup G] in
private lemma isUniformInducing_representativeSubtypeCLM :
    IsUniformInducing (representativeSubtypeCLM (G := G)) := by
  have hiso : Isometry (representativeSubtypeCLM (G := G)) := Isometry.of_dist_eq fun _ _ ↦ rfl
  exact hiso.isUniformInducing

/-- Unique continuous unital `⋆`-algebra homomorphism extension `tannakaExtend ω : C(G, ℂ) →⋆ₐ[ℂ] ℂ`
of `ω : TannakaSpectrum G` from `representativeStarSubalgebra ℂ G` to `C(G, ℂ)`. -/
noncomputable def tannakaExtend (ω : TannakaSpectrum G) : C(G, ℂ) →⋆ₐ[ℂ] ℂ :=
  let φL : C(G, ℂ) →L[ℂ] ℂ := (tannakaToCLM ω).extend (representativeSubtypeCLM (G := G))
  have h_eq : ∀ f : representativeStarSubalgebra ℂ G, φL (f : C(G, ℂ)) = ω f :=
    fun f ↦ (tannakaToCLM ω).extend_eq denseRange_representativeSubtypeCLM
      isUniformInducing_representativeSubtypeCLM f
  { toFun := φL
    map_one' := by simpa using (h_eq 1).trans (map_one ω)
    map_mul' F₁ F₂ := denseRange_representativeSubtypeCLM.induction_on₂
      (isClosed_eq (φL.continuous.comp continuous_mul)
        ((φL.continuous.comp continuous_fst).mul (φL.continuous.comp continuous_snd)))
      (fun a b ↦ by
        change φL ((a * b : representativeStarSubalgebra ℂ G) : C(G, ℂ)) =
          φL (a : C(G, ℂ)) * φL (b : C(G, ℂ))
        rw [h_eq, h_eq, h_eq, map_mul]) F₁ F₂
    map_zero' := φL.map_zero
    map_add' := φL.map_add
    commutes' c := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul]
      have h1 : φL 1 = 1 := by simpa using (h_eq 1).trans (map_one ω)
      simp [h1]
    map_star' F := denseRange_representativeSubtypeCLM.induction_on F
      (isClosed_eq (φL.continuous.comp continuous_star) (continuous_star.comp φL.continuous))
      fun a ↦ by
        change φL ((star a : representativeStarSubalgebra ℂ G) : C(G, ℂ)) = star (φL (a : C(G, ℂ)))
        rw [h_eq, h_eq, map_star] }

/-- `tannakaExtend ω` restricts to `ω` on `representativeStarSubalgebra ℂ G`. -/
@[simp, grind =] theorem tannakaExtend_coe (ω : TannakaSpectrum G)
    (f : representativeStarSubalgebra ℂ G) : tannakaExtend ω (f : C(G, ℂ)) = ω f :=
  (tannakaToCLM ω).extend_eq denseRange_representativeSubtypeCLM
    isUniformInducing_representativeSubtypeCLM f

/-- `tannakaExtend ω` is continuous on `C(G, ℂ)`. -/
@[fun_prop]
theorem continuous_tannakaExtend (ω : TannakaSpectrum G) : Continuous (tannakaExtend ω) :=
  ((tannakaToCLM ω).extend (representativeSubtypeCLM (G := G))).continuous

/-- `tannakaExtend ω` is `1`-bounded in the supremum norm: `‖tannakaExtend ω F‖ ≤ ‖F‖`. -/
theorem norm_tannakaExtend_le (ω : TannakaSpectrum G) (F : C(G, ℂ)) :
    ‖tannakaExtend ω F‖ ≤ ‖F‖ :=
  denseRange_representativeSubtypeCLM.induction_on F
    (isClosed_le (continuous_norm.comp (continuous_tannakaExtend ω)) continuous_norm) fun f ↦ by
      change ‖tannakaExtend ω (f : C(G, ℂ))‖ ≤ ‖(f : C(G, ℂ))‖
      rw [tannakaExtend_coe]; exact norm_apply_le_norm ω f

/-- Uniqueness of `tannakaExtend ω`: any continuous `⋆`-algebra homomorphism `C(G, ℂ) →⋆ₐ[ℂ] ℂ`
agreeing with `ω` on `representativeStarSubalgebra ℂ G` equals `tannakaExtend ω`. -/
theorem tannakaExtend_unique (ω : TannakaSpectrum G) (ψ : C(G, ℂ) →⋆ₐ[ℂ] ℂ)
    (hψ_cont : Continuous ψ)
    (hψ : ∀ f : representativeStarSubalgebra ℂ G, ψ (f : C(G, ℂ)) = ω f) :
    ψ = tannakaExtend ω := by
  ext F
  exact denseRange_representativeSubtypeCLM.induction_on F
    (isClosed_eq hψ_cont (continuous_tannakaExtend ω)) fun f ↦ by
      change ψ (f : C(G, ℂ)) = tannakaExtend ω (f : C(G, ℂ))
      rw [hψ, tannakaExtend_coe]

end BoundednessAndExtension

section Reconstruction

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

/-- On a compact Hausdorff group `G`, the Tannaka--Krein evaluation map
`tannakaEval G : G →* TannakaSpectrum G` is injective. -/
theorem tannakaEval_injective : Function.Injective (tannakaEval G) := by
  intro g₁ g₂ h; by_contra hne
  obtain ⟨f, hf, hfg⟩ := representativeStarSubalgebra_separatesPoints (𝕜 := ℂ) g₁ g₂ hne
  have hev := congrArg (fun ω : TannakaSpectrum G ↦ ω ⟨f, hf⟩) h
  rw [tannakaEval_apply_apply, tannakaEval_apply_apply] at hev
  exact hfg hev

/-- On a compact Hausdorff group `G`, the Tannaka--Krein evaluation map
`tannakaEval G : G →* TannakaSpectrum G` is surjective. -/
theorem tannakaEval_surjective : Function.Surjective (tannakaEval G) := by
  intro ω
  let φL : C(G, ℂ) →L[ℂ] ℂ :=
    { toLinearMap := (tannakaExtend ω).toAlgHom.toLinearMap, cont := continuous_tannakaExtend ω }
  have hmem : (φL : WeakDual ℂ C(G, ℂ)) ∈ WeakDual.characterSpace ℂ C(G, ℂ) := by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
    exact ⟨(tannakaExtend ω).map_one, (tannakaExtend ω).map_mul⟩
  let χ : WeakDual.characterSpace ℂ C(G, ℂ) := ⟨φL, hmem⟩
  let g : G := (WeakDual.CharacterSpace.homeoEval G ℂ).symm χ
  refine ⟨g, ?_⟩; ext f
  rw [TannakaSpectrum.toStarAlgHom_apply, TannakaSpectrum.toStarAlgHom_apply,
    tannakaEval_apply_apply]
  have hg : WeakDual.CharacterSpace.continuousMapEval G ℂ g = χ :=
    (WeakDual.CharacterSpace.homeoEval G ℂ).apply_symm_apply χ
  have heval := congrArg (fun η : WeakDual.characterSpace ℂ C(G, ℂ) ↦ η (f : C(G, ℂ))) hg
  rw [← WeakDual.CharacterSpace.continuousMapEval_apply_apply G ℂ g, heval]
  exact tannakaExtend_coe ω f

/-- **Compact Tannaka--Krein bijectivity**: on any compact Hausdorff group `G`,
`tannakaEval G : G →* TannakaSpectrum G` is bijective. -/
theorem tannakaEval_bijective : Function.Bijective (tannakaEval G) :=
  ⟨tannakaEval_injective G, tannakaEval_surjective G⟩

/-- **Compact Tannaka--Krein Reconstruction Theorem**: every compact Hausdorff group `G` is
canonically isomorphic as a topological group to its Tannaka--Krein `⋆`-spectrum
`TannakaSpectrum G` via point evaluation `tannakaEval G`. -/
noncomputable def tannakaEquiv : G ≃ₜ* TannakaSpectrum G :=
  let e := MulEquiv.ofBijective (tannakaEval G) (tannakaEval_bijective G)
  { e with
    continuous_toFun := continuous_tannakaEval G
    continuous_invFun :=
      (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
        (continuous_tannakaEval G)).continuous_invFun }

/-- Definitional characterization of `tannakaEquiv` on elements of `G`. -/
@[simp, grind =] theorem tannakaEquiv_apply (g : G) : tannakaEquiv G g = tannakaEval G g := (rfl)

/-- Pointwise evaluation of `tannakaEquiv G g` on `f : representativeStarSubalgebra ℂ G`. -/
theorem tannakaEquiv_apply_apply (g : G) (f : representativeStarSubalgebra ℂ G) :
    tannakaEquiv G g f = (f : C(G, ℂ)) g := by
  rw [tannakaEquiv_apply, tannakaEval_apply_apply]

/-- Evaluating `(tannakaEquiv G).symm ω` against any representative function `f` recovers `ω f`. -/
@[simp, grind =] theorem coe_apply_tannakaEquiv_symm (ω : TannakaSpectrum G)
    (f : representativeStarSubalgebra ℂ G) :
    (f : C(G, ℂ)) ((tannakaEquiv G).symm ω) = ω f := by
  simpa only [tannakaEquiv_apply, tannakaEval_apply_apply] using
    congrArg (fun η : TannakaSpectrum G ↦ η f) ((tannakaEquiv G).apply_symm_apply ω)

/-- Characterization of `(tannakaEquiv G).symm`: `tannakaEval G ((tannakaEquiv G).symm ω) = ω`. -/
@[simp, grind =] theorem tannakaEval_tannakaEquiv_symm (ω : TannakaSpectrum G) :
    tannakaEval G ((tannakaEquiv G).symm ω) = ω :=
  (tannakaEquiv G).apply_symm_apply ω

/-- Left-inverse characterization of `(tannakaEquiv G).symm` on `tannakaEval G g`. -/
@[simp, grind =] theorem tannakaEquiv_symm_tannakaEval (g : G) :
    (tannakaEquiv G).symm (tannakaEval G g) = g :=
  (tannakaEquiv G).symm_apply_apply g

/-- On a compact Hausdorff group `G`, `TannakaSpectrum G` is compact. -/
instance instCompactSpaceTannakaSpectrum : CompactSpace (TannakaSpectrum G) :=
  (tannakaEquiv G).toHomeomorph.compactSpace

end Reconstruction

section CircleSharpness

open AddCircle

private noncomputable def circleFourierContinuousMap (n : ℤ) :
    C(Multiplicative (AddCircle (1 : ℝ)), ℂ) :=
  (fourier n).comp ⟨Multiplicative.toAdd, continuous_id⟩

private lemma circleFourierContinuousMap_eq_character (n : ℤ) :
    circleFourierContinuousMap n =
      ContRepresentation.character (fourierRep (1 : ℝ) n) (continuous_fourierRep (1 : ℝ) n) := by
  ext x; rw [character_fourierRep]; rfl

/-- The `n`-th Fourier monomial `x ↦ fourier n (Multiplicative.toAdd x)` on the compact Hausdorff
circle group `Multiplicative (AddCircle (1 : ℝ))`, bundled as an element of
`representativeStarSubalgebra ℂ (Multiplicative (AddCircle (1 : ℝ)))`. -/
noncomputable def circleFourierRep (n : ℤ) :
    representativeStarSubalgebra ℂ (Multiplicative (AddCircle (1 : ℝ))) :=
  ⟨circleFourierContinuousMap n,
    (mem_representativeStarSubalgebra_iff).mpr <| by
      rw [circleFourierContinuousMap_eq_character]
      exact ContRepresentation.character_mem_representativeSubmodule
        (fourierRep (1 : ℝ) n) (continuous_fourierRep (1 : ℝ) n)⟩

/-- Definitional unfolding of `circleFourierRep`. -/
theorem circleFourierRep_def (n : ℤ) :
    (circleFourierRep n : C(Multiplicative (AddCircle (1 : ℝ)), ℂ)) =
      (fourier n).comp ⟨Multiplicative.toAdd, continuous_id⟩ := (rfl)

/-- Pointwise evaluation of `circleFourierRep n` on `Multiplicative (AddCircle (1 : ℝ))`. -/
@[simp, grind =] theorem coe_circleFourierRep_apply (n : ℤ)
    (x : Multiplicative (AddCircle (1 : ℝ))) :
    (circleFourierRep n : C(Multiplicative (AddCircle (1 : ℝ)), ℂ)) x =
      fourier n (Multiplicative.toAdd x) := (rfl)

/-- The `0`-th Fourier monomial equals `1` in `representativeStarSubalgebra`. -/
@[simp, grind =] theorem circleFourierRep_zero : circleFourierRep 0 = 1 := by
  ext x; exact fourier_zero

/-- Multiplicative law `circleFourierRep (m + n) = circleFourierRep m * circleFourierRep n`. -/
@[simp, grind =] theorem circleFourierRep_add (m n : ℤ) :
    circleFourierRep (m + n) = circleFourierRep m * circleFourierRep n := by
  ext x; exact fourier_add

/-- Complex conjugation maps `circleFourierRep n` to `circleFourierRep (-n)`. -/
@[simp, grind =] theorem star_circleFourierRep (n : ℤ) :
    star (circleFourierRep n) = circleFourierRep (-n) := by
  ext x
  change star (fourier n (Multiplicative.toAdd x)) = fourier (-n) (Multiplicative.toAdd x)
  rw [fourier_neg, RCLike.star_def]

private lemma linearIndependent_circleFourierRep :
    LinearIndependent ℂ circleFourierRep := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let toLpSub :
      representativeStarSubalgebra ℂ (Multiplicative (AddCircle (1 : ℝ))) →ₗ[ℂ]
        Lp ℂ 2 (haarProb (Multiplicative (AddCircle (1 : ℝ)))) :=
    (ContinuousMap.toLp 2 (haarProb (Multiplicative (AddCircle (1 : ℝ)))) ℂ).toLinearMap ∘ₗ
      (representativeStarSubalgebra ℂ
        (Multiplicative (AddCircle (1 : ℝ)))).toSubmodule.subtype
  have hcomp : toLpSub ∘ circleFourierRep =
      fun n : ℤ ↦ ContRepresentation.characterLp (fourierRep (1 : ℝ) n)
        (continuous_fourierRep (1 : ℝ) n) := by
    ext n : 1
    change ContinuousMap.toLp 2 (haarProb (Multiplicative (AddCircle (1 : ℝ)))) ℂ
      (circleFourierContinuousMap n) = _
    rw [circleFourierContinuousMap_eq_character, ContRepresentation.characterLp_def]
  have hli : LinearIndependent ℂ (toLpSub ∘ circleFourierRep) := by
    rw [hcomp]; exact (orthonormal_characterLp_fourierRep (1 : ℝ)).linearIndependent
  exact LinearIndependent.of_comp toLpSub hli

private lemma span_range_circleFourierRep_eq_top :
    Submodule.span ℂ (Set.range circleFourierRep) = ⊤ := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [eq_top_iff]; intro f _
  refine Submodule.span_mono ?_
    (mem_span_skeleton_of_compact (isIrrepSkeleton_fourierIrrepModel (1 : ℝ)) f)
  rintro _ ⟨x, rfl⟩
  let m := fourierIrrepModel (1 : ℝ) x.1
  have hab : x.2.1 = x.2.2 :=
    (finCongr (fourierIrrepModel_dim (1 : ℝ) x.1)).injective (Subsingleton.elim _ _)
  have hsqrt : ((Real.sqrt (m.dim : ℝ) : ℝ) : ℂ) = 1 := by
    rw [show m.dim = 1 from fourierIrrepModel_dim (1 : ℝ) x.1]; norm_num
  have heq : skeletonRepFamily (fourierIrrepModel (1 : ℝ)) x = circleFourierRep (-x.1) := by
    ext g; dsimp only [skeletonRepFamily]
    rw [hsqrt, one_smul, coe_modelMatrixCoeff, ContRepresentation.matrixCoeff_apply,
      fourierIrrepModel_rep_apply, hab, inner_smul_left,
      inner_self_eq_norm_sq_to_K, m.basis.norm_eq_one]
    simpa only [one_pow, RCLike.ofReal_one, mul_one,
      coe_circleFourierRep_apply, fourier_apply] using
      (fourier_neg (n := x.1) (x := Multiplicative.toAdd g)).symm
  rw [heq]; exact Set.mem_range_self (-x.1)

/-- Canonical `ℂ`-linear basis of `representativeStarSubalgebra ℂ (Multiplicative (AddCircle 1))`
given by the Fourier monomials `(circleFourierRep n)_{n : ℤ}`. -/
noncomputable def circleFourierBasis :
    Module.Basis ℤ ℂ (representativeStarSubalgebra ℂ (Multiplicative (AddCircle (1 : ℝ)))) :=
  Module.Basis.mk linearIndependent_circleFourierRep span_range_circleFourierRep_eq_top.ge

/-- The `n`-th basis vector of `circleFourierBasis` is `circleFourierRep n`. -/
@[simp, grind =] theorem circleFourierBasis_apply (n : ℤ) :
    circleFourierBasis n = circleFourierRep n :=
  Module.Basis.mk_apply linearIndependent_circleFourierRep span_range_circleFourierRep_eq_top.ge n

/-- Explicit non-`⋆`-preserving unital `ℂ`-algebra homomorphism
`circleRadiusTwoAlgHom : representativeStarSubalgebra ℂ (Multiplicative (AddCircle 1)) →ₐ[ℂ] ℂ`
sending `circleFourierRep n` to `(2 : ℂ) ^ n` (evaluation at `2 ∈ ℂˣ \ S¹`). -/
noncomputable def circleRadiusTwoAlgHom :
    representativeStarSubalgebra ℂ (Multiplicative (AddCircle (1 : ℝ))) →ₐ[ℂ] ℂ :=
  let φL : representativeStarSubalgebra ℂ (Multiplicative (AddCircle (1 : ℝ))) →ₗ[ℂ] ℂ :=
    circleFourierBasis.constr ℂ fun n : ℤ ↦ (2 : ℂ) ^ n
  have h_apply : ∀ n : ℤ, φL (circleFourierRep n) = (2 : ℂ) ^ n := fun n ↦ by
    rw [← circleFourierBasis_apply]; exact circleFourierBasis.constr_basis ℂ _ n
  have h_one : φL 1 = 1 := by rw [← circleFourierRep_zero, h_apply, zpow_zero]
  have h_mul : ∀ f h, φL (f * h) = φL f * φL h := by
    have hbilin : LinearMap.compr₂ (LinearMap.mul ℂ _) φL =
        LinearMap.compl₂ (LinearMap.mul ℂ ℂ ∘ₗ φL) φL :=
      circleFourierBasis.ext fun m ↦ circleFourierBasis.ext fun n ↦ by
        simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
          LinearMap.mul_apply', circleFourierBasis_apply, ← circleFourierRep_add, h_apply,
          zpow_add₀ (two_ne_zero : (2 : ℂ) ≠ 0)]
    exact fun f h ↦ DFunLike.congr_fun (DFunLike.congr_fun hbilin f) h
  AlgHom.ofLinearMap φL h_one h_mul

/-- `circleRadiusTwoAlgHom` evaluates to `(2 : ℂ) ^ n` on each `circleFourierRep n`. -/
@[simp, grind =] theorem circleRadiusTwoAlgHom_circleFourierRep (n : ℤ) :
    circleRadiusTwoAlgHom (circleFourierRep n) = (2 : ℂ) ^ n := by
  change (circleFourierBasis.constr ℂ fun k : ℤ ↦ (2 : ℂ) ^ k) (circleFourierRep n) = (2 : ℂ) ^ n
  rw [← circleFourierBasis_apply]; exact circleFourierBasis.constr_basis ℂ _ n

/-- **Sharpness of `⋆`-preservation (part 1)**: `circleRadiusTwoAlgHom` does not commute with the
`star` involution on `representativeStarSubalgebra ℂ (Multiplicative (AddCircle (1 : ℝ)))`. -/
theorem not_map_star_circleRadiusTwoAlgHom :
    ∃ f : representativeStarSubalgebra ℂ (Multiplicative (AddCircle (1 : ℝ))),
      circleRadiusTwoAlgHom (star f) ≠ star (circleRadiusTwoAlgHom f) := by
  refine ⟨circleFourierRep 1, ?_⟩
  rw [star_circleFourierRep, circleRadiusTwoAlgHom_circleFourierRep,
    circleRadiusTwoAlgHom_circleFourierRep]; norm_num

/-- **Sharpness of `⋆`-preservation (part 2)**: `circleRadiusTwoAlgHom` is not given by point
evaluation at any element of `Multiplicative (AddCircle (1 : ℝ))`, showing that the
`⋆`-homomorphism condition in compact Tannaka--Krein reconstruction cannot be dropped. -/
theorem circleRadiusTwoAlgHom_ne_eval (x : Multiplicative (AddCircle (1 : ℝ))) :
    ∃ f : representativeStarSubalgebra ℂ (Multiplicative (AddCircle (1 : ℝ))),
      circleRadiusTwoAlgHom f ≠ (f : C(Multiplicative (AddCircle (1 : ℝ)), ℂ)) x := by
  refine ⟨circleFourierRep 1, fun h ↦ ?_⟩
  have hnorm := congrArg norm h
  rw [circleRadiusTwoAlgHom_circleFourierRep, zpow_one, coe_circleFourierRep_apply,
    fourier_apply, Circle.norm_coe] at hnorm
  norm_num at hnorm

/-- Positive nontrivial witness on `Multiplicative (AddCircle (1 : ℝ))`: `TannakaSpectrum` is
nontrivial, witnessed by distinct point evaluations at `0` and `1 / 2`. -/
theorem nontrivial_tannakaSpectrum_circle :
    Nontrivial (TannakaSpectrum (Multiplicative (AddCircle (1 : ℝ)))) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hne : (Multiplicative.ofAdd (0 : AddCircle (1 : ℝ))) ≠
      Multiplicative.ofAdd (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) := fun h ↦ by
    have hval := congrArg (fun x ↦ fourier 1 (Multiplicative.toAdd x)) h
    dsimp only [toAdd_ofAdd] at hval
    rw [show (0 : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) by simp,
      fourier_one_coe_apply, fourier_one_coe_apply,
      show 2 * Real.pi * 0 / 1 = 0 by ring, show 2 * Real.pi * (1 / 2) / 1 = Real.pi by ring,
      Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi] at hval
    norm_num at hval
  exact ⟨⟨tannakaEval _ (Multiplicative.ofAdd (0 : AddCircle (1 : ℝ))),
    tannakaEval _ (Multiplicative.ofAdd (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))),
    fun heq ↦ hne (tannakaEval_injective _ heq)⟩⟩

end CircleSharpness

end PaperLib.RepresentationTheory.Compact
