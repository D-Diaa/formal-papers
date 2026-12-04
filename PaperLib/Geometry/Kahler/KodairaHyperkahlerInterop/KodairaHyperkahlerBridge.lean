/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.Hyperkahler.Basic
public import PaperLib.Geometry.Hodge.DdbarDecomposition
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Hypercomplex
public import PaperLib.Geometry.Symplectic.ParaKahler
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Symplectic.Manifold.KodairaThurston

import PaperLib.Geometry.Symplectic.BiLagrangian
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.AlgebraicTopology.UniversalCover.KodairaThurston
import TauCeti.Geometry.Manifold.DeRham.Basic
import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
import TauCeti.Geometry.Manifold.DeRham.KodairaThurston
import TauCeti.Geometry.Manifold.DeRham.Map
import TauCeti.Geometry.Manifold.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.Distribution
import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
import TauCeti.Geometry.Manifold.Foliation.Basic
import TauCeti.Geometry.Manifold.Instances.KodairaThurston
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Symplectic.Duality
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Symplectic.StandardCompatible

/-!
# Kodaira–Thurston Bi-Lagrangian and Hyperkähler Bridge

Under standard Lean axioms, this module develops three bridges connecting bi-Lagrangian foliations,
the Kodaira–Thurston compact non-Kähler symplectic four-manifold, holomorphic symplectic
real/imaginary pairs, and hyperkähler geometry:

1. **Kodaira–Thurston cover and quotient bi-Lagrangian splitting**
   (`kodairaThurston_cover_biLagrangianSplit`): `coverSymplProdEquiv` identifies
   `(Cover, Cover.symplecticForm)` with `((ℝ × ℝ) × (ℝ × ℝ), stdSymplecticForm.prod ...)`,
   transporting `horizontalProdFoliation` / `verticalProdFoliation` to
   `(coverHorizLagFoliation, coverVertLagFoliation)`. Meanwhile, the `DeckGroup`-equivariant pair
   `(coverConstXZSpanFoliation, coverShearYTSpanFoliation)` descends to an explicit rank-`(2, 2)`
   bi-Lagrangian and para-Kähler splitting on `(TauCeti.KodairaThurston, symplecticForm)`.
2. **Kodaira–Thurston odd `b₁ = 3`, non-`∂∂bar`, and non-hyperkähler obstruction**
   (`kodairaThurston_oddFirstBetti_notHyperkahler`): combines `b₁(KT) = 3`, `H₁(KT; ℤ) ≃+ ℤ³`,
   `¬ SimplyConnectedSpace KT`, and `DdbarDecomposition` (`H¹_dR ≃ₗ[ℝ] H^{0,1}_∂̄`) to rule out
   compact hyperkähler structures up to homeomorphism and `∂∂bar` structures up to diffeomorphism.
3. **Holomorphic symplectic real/imaginary pair and hyperkähler link**
   (`holomorphicSymplectic_realImag_symplecticPair`,
   `linearHyperhermitian_symplecticTriple_and_complexSymplecticForm`): analyzes
   `SmoothForm.mapCoeff Complex.reCLM σ.1.1` and `SmoothForm.mapCoeff Complex.imCLM σ.1.1`,
   proving closedness, `J_X`-anti-invariance, the three-way symplectic equivalence, `U(1)` rotation
   invariance, compact hyperkähler triples `(ω₀, Re σ, Im σ)`, and quaternionic hyperhermitian
   triples `(ω_I, ω_J, ω_K)`.

Corresponds 1-to-1 under labels `\label{ktblhk:*}`.
-/

public section

noncomputable section

open AlgebraicTopology Bundle FiberBundle Filter Function Module Set TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold InnerProductSpace Topology TauCeti.ComplexManifold

namespace Geometry.FloerKodairaKahlerInterop

/-! ### Part 1: Kodaira–Thurston Cover and Quotient Bi-Lagrangian Splitting -/

section KodairaThurstonBiLagrangian

open TauCeti.KodairaThurston TauCeti.KodairaThurston.Cover

private theorem finrank_coverSubmodule_two {S : Submodule ℝ Cover}
    (toPair : S → ℝ × ℝ) (ofPair : ℝ × ℝ → S)
    (hleft : ∀ v, ofPair (toPair v) = v) (hright : ∀ q, toPair (ofPair q) = q)
    (hadd : ∀ u w, toPair (u + w) = toPair u + toPair w)
    (hsmul : ∀ (c : ℝ) (v : S), toPair (c • v) = c • toPair v) : Module.finrank ℝ S = 2 := by
  have e : S ≃ₗ[ℝ] ℝ × ℝ := ⟨⟨⟨toPair, hadd⟩, hsmul⟩, ofPair, hleft, hright⟩
  rw [e.finrank_eq]; simp

private theorem distribution_cast {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (F : Foliation 𝓘(ℝ, Cover) ∞ Cover k₁) (p : Cover) :
    (hk ▸ F).distribution p = F.distribution p := by subst hk; rfl

/-- Continuous linear equivalence identifying `TauCeti.KodairaThurston.Cover` with
`(ℝ × ℝ) × (ℝ × ℝ)` via `p ↦ ((p.x, p.t), (p.y, p.z))`. -/
def coverSymplProdEquiv : Cover ≃L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun p := ((p.x, p.t), (p.y, p.z))
      invFun q := Cover.mk q.1.1 q.2.1 q.2.2 q.1.2
      left_inv p := by ext <;> simp
      right_inv q := by rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp
      map_add' _ _ := by simp
      map_smul' _ _ := by simp }

/-- Definitional formula for `coverSymplProdEquiv`. -/
theorem coverSymplProdEquiv_def (p : Cover) :
    coverSymplProdEquiv p = ((p.x, p.t), (p.y, p.z)) := by rfl

/-- Coordinate evaluation of `coverSymplProdEquiv`. -/
@[simp, grind =]
theorem coverSymplProdEquiv_apply (p : Cover) :
    coverSymplProdEquiv p = ((p.x, p.t), (p.y, p.z)) := by rfl

/-- Coordinate evaluation of `coverSymplProdEquiv.symm`. -/
@[simp, grind =]
theorem coverSymplProdEquiv_symm_apply (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    coverSymplProdEquiv.symm q = Cover.mk q.1.1 q.2.1 q.2.2 q.1.2 := by rfl

/-- `Cover.symplecticForm` decomposes as the sum of two standard symplectic forms on `ℝ × ℝ`
under `coverSymplProdEquiv`. -/
theorem coverSymplecticForm_eq_stdProd (u w : Cover) :
    Cover.symplecticForm u w =
      stdSymplecticForm (V := ℝ) (u.x, u.t) (w.x, w.t) +
        stdSymplecticForm (V := ℝ) (u.y, u.z) (w.y, w.z) := by
  simp only [Cover.symplecticForm_apply, stdSymplecticForm_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- `coverSymplProdEquiv` identifies `Cover.symplecticForm` with
`stdSymplecticForm.prod stdSymplecticForm`. -/
theorem coverSymplecticForm_eq_prod_apply (u w : Cover) :
    Cover.symplecticForm u w =
      ((stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ)))
        (coverSymplProdEquiv u) (coverSymplProdEquiv w) := by
  simpa [SymplecticForm.prod_apply, coverSymplProdEquiv_apply] using
    coverSymplecticForm_eq_stdProd u w

/-- The constant horizontal Lagrangian subspace `span{∂_x, ∂_y} = {v | v.t = 0 ∧ v.z = 0}`. -/
def coverHorizLagSubmodule : Submodule ℝ Cover where
  carrier := {v : Cover | v.t = 0 ∧ v.z = 0}
  add_mem' hu hw := ⟨by simp [hu.1, hw.1], by simp [hu.2, hw.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' _ {_} hv := ⟨by simp [hv.1], by simp [hv.2]⟩

/-- Membership characterization for `coverHorizLagSubmodule`. -/
@[simp, grind =]
theorem mem_coverHorizLagSubmodule_iff {v : Cover} :
    v ∈ coverHorizLagSubmodule ↔ v.t = 0 ∧ v.z = 0 := by rfl

/-- The constant vertical Lagrangian subspace `span{∂_t, ∂_z} = {v | v.x = 0 ∧ v.y = 0}`. -/
def coverVertLagSubmodule : Submodule ℝ Cover where
  carrier := {v : Cover | v.x = 0 ∧ v.y = 0}
  add_mem' hu hw := ⟨by simp [hu.1, hw.1], by simp [hu.2, hw.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' _ {_} hv := ⟨by simp [hv.1], by simp [hv.2]⟩

/-- Membership characterization for `coverVertLagSubmodule`. -/
@[simp, grind =]
theorem mem_coverVertLagSubmodule_iff {v : Cover} :
    v ∈ coverVertLagSubmodule ↔ v.x = 0 ∧ v.y = 0 := by rfl

/-- `coverHorizLagSubmodule` has real dimension `2`. -/
theorem finrank_coverHorizLagSubmodule : Module.finrank ℝ coverHorizLagSubmodule = 2 :=
  finrank_coverSubmodule_two (fun v ↦ (v.1.x, v.1.y))
    (fun q ↦ ⟨Cover.mk q.1 q.2 0 0, mem_coverHorizLagSubmodule_iff.mpr ⟨by simp, by simp⟩⟩)
    (fun v ↦ Subtype.ext <| by have hv := v.2; ext <;> simp [hv.1, hv.2])
    (fun _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- `coverVertLagSubmodule` has real dimension `2`. -/
theorem finrank_coverVertLagSubmodule : Module.finrank ℝ coverVertLagSubmodule = 2 :=
  finrank_coverSubmodule_two (fun v ↦ (v.1.t, v.1.z))
    (fun q ↦ ⟨Cover.mk 0 0 q.2 q.1, mem_coverVertLagSubmodule_iff.mpr ⟨by simp, by simp⟩⟩)
    (fun v ↦ Subtype.ext <| by have hv := v.2; ext <;> simp [hv.1, hv.2])
    (fun _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Constant horizontal Lagrangian foliation `span{∂_x, ∂_y}` of rank `2` on `Cover`. -/
def coverHorizLagFoliation : Foliation 𝓘(ℝ, Cover) ∞ Cover 2 :=
  finrank_coverHorizLagSubmodule ▸ Foliation.ofSubmodule coverHorizLagSubmodule (n := ∞) (by simp)

/-- Constant vertical Lagrangian foliation `span{∂_t, ∂_z}` of rank `2` on `Cover`. -/
def coverVertLagFoliation : Foliation 𝓘(ℝ, Cover) ∞ Cover 2 :=
  finrank_coverVertLagSubmodule ▸ Foliation.ofSubmodule coverVertLagSubmodule (n := ∞) (by simp)

/-- The tangent distribution of `coverHorizLagFoliation` is `coverHorizLagSubmodule` everywhere. -/
@[simp, grind =]
theorem coverHorizLagFoliation_distribution (p : Cover) :
    coverHorizLagFoliation.distribution p = coverHorizLagSubmodule :=
  (distribution_cast finrank_coverHorizLagSubmodule _ p).trans
    (Foliation.ofSubmodule_distribution coverHorizLagSubmodule (by simp) p)

/-- The tangent distribution of `coverVertLagFoliation` is `coverVertLagSubmodule` everywhere. -/
@[simp, grind =]
theorem coverVertLagFoliation_distribution (p : Cover) :
    coverVertLagFoliation.distribution p = coverVertLagSubmodule :=
  (distribution_cast finrank_coverVertLagSubmodule _ p).trans
    (Foliation.ofSubmodule_distribution coverVertLagSubmodule (by simp) p)

/-- Transport compatibility between `coverHorizLagFoliation` and
`SymplecticGeometry.horizontalProdFoliation` under `coverSymplProdEquiv`. -/
theorem coverHorizLagFoliation_transport (p v : Cover) :
    v ∈ coverHorizLagFoliation.distribution p ↔
      (coverSymplProdEquiv v).1 ∈
          SymplecticGeometry.horizontalProdFoliation.distribution (coverSymplProdEquiv p).1 ∧
        (coverSymplProdEquiv v).2 ∈
          SymplecticGeometry.horizontalProdFoliation.distribution (coverSymplProdEquiv p).2 := by
  simp only [coverHorizLagFoliation_distribution,
    SymplecticGeometry.horizontalProdFoliation_distribution,
    coverSymplProdEquiv_apply]
  change v ∈ coverHorizLagSubmodule ↔
    (v.x, v.t) ∈ (⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ) ∧
      (v.y, v.z) ∈ (⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ)
  simp [Submodule.mem_prod]

/-- Transport compatibility between `coverVertLagFoliation` and
`SymplecticGeometry.verticalProdFoliation` under `coverSymplProdEquiv`. -/
theorem coverVertLagFoliation_transport (p v : Cover) :
    v ∈ coverVertLagFoliation.distribution p ↔
      (coverSymplProdEquiv v).1 ∈
          SymplecticGeometry.verticalProdFoliation.distribution (coverSymplProdEquiv p).1 ∧
        (coverSymplProdEquiv v).2 ∈
          SymplecticGeometry.verticalProdFoliation.distribution (coverSymplProdEquiv p).2 := by
  simp only [coverVertLagFoliation_distribution,
    SymplecticGeometry.verticalProdFoliation_distribution,
    coverSymplProdEquiv_apply]
  change v ∈ coverVertLagSubmodule ↔
    (v.x, v.t) ∈ (⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ) ∧
      (v.y, v.z) ∈ (⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ)
  simp [Submodule.mem_prod]

private theorem cover_isIsotropic_of {F : Foliation 𝓘(ℝ, Cover) ∞ Cover 2}
    {S : Cover → Submodule ℝ Cover} (hF : ∀ p, F.distribution p = S p)
    (hvan : ∀ p (u w : Cover), u ∈ S p → w ∈ S p → Cover.symplecticForm u w = 0) (p : Cover) :
    ((SymplecticForm.isSymplectic_constSmooth Cover.symplecticForm).isNondegenerate.symplecticFormAt
        p).IsIsotropic (F.distribution p) := by
  rw [SymplecticForm.isIsotropic_iff]; intro u hu w hw
  rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  let u' : Cover := u; let w' : Cover := w
  rw [hF] at hu hw
  change SmoothBundleForm.eval₂ Cover.symplecticForm.constSmooth p u' w' = 0
  rw [SymplecticForm.constSmooth_apply]
  exact hvan p u' w' hu hw

/-- The constant horizontal and vertical foliations form a bi-Lagrangian pair on `Cover`. -/
theorem isBiLagrangian_coverHoriz_coverVert :
    SymplecticGeometry.IsBiLagrangian
      (SymplecticForm.isSymplectic_constSmooth Cover.symplecticForm).isNondegenerate
      coverHorizLagFoliation coverVertLagFoliation := by
  refine SymplecticGeometry.IsBiLagrangian.of_isIsotropic_of_isCompl _ _ _
    (cover_isIsotropic_of coverHorizLagFoliation_distribution fun _ u w hu hw ↦ by
      rw [Cover.symplecticForm_apply]; simp [hu.1, hu.2, hw.1, hw.2])
    (cover_isIsotropic_of coverVertLagFoliation_distribution fun _ u w hu hw ↦ by
      rw [Cover.symplecticForm_apply]; simp [hu.1, hu.2, hw.1, hw.2]) fun p ↦ ?_
  rw [coverHorizLagFoliation_distribution, coverVertLagFoliation_distribution]
  change IsCompl coverHorizLagSubmodule coverVertLagSubmodule
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨Submodule.ext fun v ↦ ?_, Submodule.ext fun v ↦ ?_⟩
  · simp only [Submodule.mem_inf, mem_coverHorizLagSubmodule_iff, mem_coverVertLagSubmodule_iff,
      Submodule.mem_bot]
    exact ⟨fun ⟨⟨ht, hz⟩, ⟨hx, hy⟩⟩ ↦ by ext <;> simp [hx, hy, hz, ht], fun h ↦ by simp [h]⟩
  · simp only [Submodule.mem_top, iff_true]
    exact Submodule.mem_sup.mpr ⟨Cover.mk v.x v.y 0 0, ⟨by simp, by simp⟩,
      Cover.mk 0 0 v.z v.t, ⟨by simp, by simp⟩, by ext <;> simp⟩

/-- The constant bi-Lagrangian splitting induces a para-Kähler structure on `Cover`. -/
theorem isParaKahler_coverHoriz_coverVert :
    SymplecticGeometry.IsParaKahler Cover.symplecticForm.constSmooth
      isBiLagrangian_coverHoriz_coverVert.toSmoothSplitComplexStructure :=
  isBiLagrangian_coverHoriz_coverVert.isParaKahler_toSmoothSplitComplexStructure
    (SymplecticForm.isSymplectic_constSmooth Cover.symplecticForm).isClosed

/-- The deck-invariant constant subspace `span{∂_x, ∂_z} = {v | v.y = 0 ∧ v.t = 0}` on `Cover`. -/
def coverConstXZSubmodule : Submodule ℝ Cover where
  carrier := {v : Cover | v.y = 0 ∧ v.t = 0}
  add_mem' hu hw := ⟨by simp [hu.1, hw.1], by simp [hu.2, hw.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' _ {_} hv := ⟨by simp [hv.1], by simp [hv.2]⟩

/-- Membership characterization for `coverConstXZSubmodule`. -/
@[simp, grind =]
theorem mem_coverConstXZSubmodule_iff {v : Cover} :
    v ∈ coverConstXZSubmodule ↔ v.y = 0 ∧ v.t = 0 := by rfl

/-- `coverConstXZSubmodule` has real dimension `2`. -/
theorem finrank_coverConstXZSubmodule : Module.finrank ℝ coverConstXZSubmodule = 2 :=
  finrank_coverSubmodule_two (fun v ↦ (v.1.x, v.1.z))
    (fun q ↦ ⟨Cover.mk q.1 0 q.2 0, mem_coverConstXZSubmodule_iff.mpr ⟨by simp, by simp⟩⟩)
    (fun v ↦ Subtype.ext <| by have hv := v.2; ext <;> simp [hv.1, hv.2])
    (fun _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Constant deck-invariant Lagrangian foliation `span{∂_x, ∂_z}` of rank `2` on `Cover`. -/
def coverConstXZSpanFoliation : Foliation 𝓘(ℝ, Cover) ∞ Cover 2 :=
  finrank_coverConstXZSubmodule ▸ Foliation.ofSubmodule coverConstXZSubmodule (n := ∞) (by simp)

/-- The tangent distribution of `coverConstXZSpanFoliation` is `coverConstXZSubmodule`. -/
@[simp, grind =]
theorem coverConstXZSpanFoliation_distribution (p : Cover) :
    coverConstXZSpanFoliation.distribution p = coverConstXZSubmodule :=
  (distribution_cast finrank_coverConstXZSubmodule _ p).trans
    (Foliation.ofSubmodule_distribution coverConstXZSubmodule (by simp) p)

/-- The left-invariant sheared subspace `span{∂_y + p.x ∂_z, ∂_t}` at `p : Cover`. -/
def coverShearYTDistribution (p : Cover) : Submodule ℝ Cover where
  carrier := {v : Cover | v.x = 0 ∧ v.z = p.x * v.y}
  add_mem' hu hw := ⟨by simp [hu.1, hw.1], by simp [hu.2, hw.2]; ring⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' _ {_} hv := ⟨by simp [hv.1], by simp [hv.2]; ring⟩

/-- Membership characterization for `coverShearYTDistribution`. -/
@[simp, grind =]
theorem mem_coverShearYTDistribution_iff (p : Cover) {v : Cover} :
    v ∈ coverShearYTDistribution p ↔ v.x = 0 ∧ v.z = p.x * v.y := by rfl

private def coverShearYTFrame : Fin 2 → Π p : Cover, TangentSpace 𝓘(ℝ, Cover) p
  | 0, p => (NormedSpace.fromTangentSpace p).symm (Cover.mk 0 1 p.x 0)
  | 1, p => (NormedSpace.fromTangentSpace p).symm (Cover.mk 0 0 0 1)

private def coverShearYTTangentDist (p : Cover) : Submodule ℝ (TangentSpace 𝓘(ℝ, Cover) p) :=
  (coverShearYTDistribution p).comap (NormedSpace.fromTangentSpace p).toLinearMap

private theorem isDistributionFrameOn_coverShearYTFrame :
    IsDistributionFrameOn 𝓘(ℝ, Cover) ∞ coverShearYTTangentDist coverShearYTFrame Set.univ := by
  refine ⟨fun i ↦ ?_, fun {p} _ ↦ ?_, fun {p} _ ↦ ?_⟩
  · fin_cases i
    · let xL : Cover →L[ℝ] ℝ :=
        (ContinuousLinearMap.fst ℝ ℝ _).comp Cover.toProd.toContinuousLinearMap
      refine (((contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ, Cover)
          (Cover.mk 0 1 0 0) ∞).contMDiffOn (s := Set.univ)).add_section
        (xL.contMDiff.contMDiffOn.smul_section
          (contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ, Cover)
            (Cover.mk 0 0 1 0) ∞).contMDiffOn)).congr fun p _ ↦ ?_
      change TotalSpace.mk' Cover p (coverShearYTFrame 0 p) = _
      congr 1; apply (NormedSpace.fromTangentSpace p).injective
      change Cover.mk 0 1 p.x 0 = Cover.mk 0 1 0 0 + xL p • Cover.mk 0 0 1 0
      ext <;> simp [xL]
    · exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ, Cover)
        (Cover.mk 0 0 0 1) ∞).contMDiffOn
  · rw [Fintype.linearIndependent_iff]; intro c hc i
    have hsum : c 0 • Cover.mk 0 1 p.x 0 + c 1 • Cover.mk 0 0 0 1 = 0 := by
      simpa [Fin.sum_univ_two, coverShearYTFrame] using congrArg (NormedSpace.fromTangentSpace p) hc
    have hy := congrArg Cover.y hsum; have ht := congrArg Cover.t hsum
    simp only [Cover.y_add, Cover.y_smul, Cover.y_mk, Cover.y_zero, Cover.t_add, Cover.t_smul,
      Cover.t_mk, Cover.t_zero, mul_one, mul_zero, add_zero, zero_add] at hy ht
    fin_cases i <;> assumption
  · refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> exact Submodule.mem_comap.mpr
        ((mem_coverShearYTDistribution_iff p).mpr ⟨by simp [coverShearYTFrame],
          by simp [coverShearYTFrame]⟩)
    · let v' : Cover := NormedSpace.fromTangentSpace p v
      have hv' : v'.x = 0 ∧ v'.z = p.x * v'.y :=
        (mem_coverShearYTDistribution_iff p).mp (Submodule.mem_comap.mp hv)
      have hdecomp : v = v'.y • coverShearYTFrame 0 p + v'.t • coverShearYTFrame 1 p := by
        apply (NormedSpace.fromTangentSpace p).injective
        change v' = v'.y • Cover.mk 0 1 p.x 0 + v'.t • Cover.mk 0 0 0 1
        ext <;> simp [hv'.1, hv'.2]; ring
      rw [hdecomp]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

private theorem isInvolutive_coverShearYTDistribution :
    IsInvolutiveDistribution 𝓘(ℝ, Cover) coverShearYTTangentDist := by
  rw [isInvolutiveDistribution_iff]; intro U hU V W hV hW hVU hWU p hp
  let toC (F : Π q : Cover, TangentSpace 𝓘(ℝ, Cover) q) : Cover → Cover :=
    fun q ↦ NormedSpace.fromTangentSpace q (F q)
  have hdiff {F : Π q : Cover, TangentSpace 𝓘(ℝ, Cover) q}
      (hF : MDifferentiableOn 𝓘(ℝ, Cover) 𝓘(ℝ, Cover).tangent (T% F) U) :
      DifferentiableAt ℝ (toC F) p :=
    mdifferentiableAt_iff_differentiableAt.1 <|
      (((mdifferentiableAt_totalSpace _ _).1
        ((hF p hp).mdifferentiableAt (hU.mem_nhds hp))).2).congr_of_eventuallyEq <|
        Eventually.of_forall fun _ ↦ by
          simp [toC, NormedSpace.fromTangentSpace_apply, trivializationAt]; rfl
  have hVf := hdiff hV; have hWf := hdiff hW
  have hbr : NormedSpace.fromTangentSpace p (VectorField.mlieBracket 𝓘(ℝ, Cover) V W p) =
      fderiv ℝ (toC W) p (toC V p) - fderiv ℝ (toC V) p (toC W p) := by
    have h := TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt
      (v := (NormedSpace.fromTangentSpace p).symm
        (fderiv ℝ (toC W) p (toC V p) - fderiv ℝ (toC V) p (toC W p)))
      ((hV p hp).mdifferentiableAt (hU.mem_nhds hp))
      ((hW p hp).mdifferentiableAt (hU.mem_nhds hp)) (by simp [toC])
    simpa using congrArg (NormedSpace.fromTangentSpace p) h.symm
  let xL : Cover →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ _).comp Cover.toProd.toContinuousLinearMap
  let yL : Cover →L[ℝ] ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)).comp
      Cover.toProd.toContinuousLinearMap
  let zL : Cover →L[ℝ] ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
      (ContinuousLinearMap.snd ℝ ℝ _))).comp Cover.toProd.toContinuousLinearMap
  have hxL (q : Cover) : xL q = q.x := by simp [xL]
  have hyL (q : Cover) : yL q = q.y := by simp [yL]
  have hzL (q : Cover) : zL q = q.z := by simp [zL]
  have hcompL (L : Cover →L[ℝ] ℝ) {F : Cover → Cover} (hF : DifferentiableAt ℝ F p) (u : Cover) :
      L (fderiv ℝ F p u) = fderiv ℝ (fun q ↦ L (F q)) p u :=
    (congrArg (fun T : Cover →L[ℝ] ℝ ↦ T u) (L.hasFDerivAt.comp p hF.hasFDerivAt).fderiv).symm
  have hfx {F : Π q : Cover, TangentSpace 𝓘(ℝ, Cover) q}
      (hFU : ∀ q ∈ U, F q ∈ coverShearYTTangentDist q) :
      fderiv ℝ (fun q : Cover ↦ xL (toC F q)) p = 0 := by
    have heq : (fun q : Cover ↦ xL (toC F q)) =ᶠ[𝓝 p] Function.const Cover (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact (hxL _).trans
        ((mem_coverShearYTDistribution_iff q).mp (Submodule.mem_comap.mp (hFU q hq))).1
    rw [heq.fderiv_eq, fderiv_const]; rfl
  have hfz {F : Π q : Cover, TangentSpace 𝓘(ℝ, Cover) q} (hF : DifferentiableAt ℝ (toC F) p)
      (hFU : ∀ q ∈ U, F q ∈ coverShearYTTangentDist q) {u : Cover} (hu : xL u = 0) :
      fderiv ℝ (fun q : Cover ↦ zL (toC F q)) p u = p.x * yL (fderiv ℝ (toC F) p u) := by
    have heq : (fun q : Cover ↦ zL (toC F q)) =ᶠ[𝓝 p] (⇑xL * (⇑yL ∘ toC F)) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      change zL (toC F q) = xL q * yL (toC F q); rw [hzL, hxL, hyL]
      exact ((mem_coverShearYTDistribution_iff q).mp (Submodule.mem_comap.mp (hFU q hq))).2
    rw [heq.fderiv_eq]
    simpa [hu, hxL p] using congrArg (fun T : Cover →L[ℝ] ℝ ↦ T u)
      (xL.hasFDerivAt.mul (yL.hasFDerivAt.comp p hF.hasFDerivAt)).fderiv
  have hVx : xL (toC V p) = 0 :=
    (hxL _).trans ((mem_coverShearYTDistribution_iff p).mp (Submodule.mem_comap.mp (hVU p hp))).1
  have hWx : xL (toC W p) = 0 :=
    (hxL _).trans ((mem_coverShearYTDistribution_iff p).mp (Submodule.mem_comap.mp (hWU p hp))).1
  refine Submodule.mem_comap.mpr ?_
  change NormedSpace.fromTangentSpace p (VectorField.mlieBracket 𝓘(ℝ, Cover) V W p) ∈
    coverShearYTDistribution p
  rw [hbr, mem_coverShearYTDistribution_iff, ← hxL, ← hzL, ← hyL]
  exact ⟨by rw [map_sub, hcompL xL hWf, hcompL xL hVf, hfx hWU, hfx hVU]; simp,
    by rw [map_sub, map_sub, hcompL zL hWf, hcompL zL hVf, hfz hWf hWU hVx, hfz hVf hVU hWx]; ring⟩

/-- Left-invariant (`DeckGroup`-equivariant) sheared Lagrangian foliation
`p ↦ span{∂_y + p.x ∂_z, ∂_t}` of rank `2` on `Cover`. -/
def coverShearYTSpanFoliation : Foliation 𝓘(ℝ, Cover) ∞ Cover 2 where
  one_le := by simp
  distribution := coverShearYTTangentDist
  isContMDiffDistribution := isContMDiffDistribution_iff.2 fun _ ↦
    ⟨Set.univ, isOpen_univ, trivial, coverShearYTFrame, isDistributionFrameOn_coverShearYTFrame⟩
  isInvolutiveDistribution := isInvolutive_coverShearYTDistribution

/-- The tangent distribution of `coverShearYTSpanFoliation` is `coverShearYTDistribution`. -/
@[simp, grind =]
theorem coverShearYTSpanFoliation_distribution (p : Cover) :
    coverShearYTSpanFoliation.distribution p = coverShearYTDistribution p :=
  Submodule.ext fun _ ↦ Iff.rfl

/-- `coverConstXZSpanFoliation` is `DeckGroup`-equivariant on `Cover`. -/
theorem coverConstXZSpanFoliation_deck_equivariant (γ : DeckGroup) (p : Cover) :
    (coverConstXZSpanFoliation.distribution p).map
        (mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) (γ • · : Cover → Cover) p).toLinearMap =
      coverConstXZSpanFoliation.distribution (γ • p) := by
  simp only [Cover.mfderiv_smul, coverConstXZSpanFoliation_distribution]
  change coverConstXZSubmodule.map (Cover.shear γ.1.x).toLinearMap = coverConstXZSubmodule
  ext v
  simp only [Submodule.mem_map, mem_coverConstXZSubmodule_iff, ContinuousLinearMap.coe_coe,
    Cover.shear_apply]
  exact ⟨fun ⟨_, ⟨hy, ht⟩, huv⟩ ↦ huv ▸ ⟨by simp [hy], by simp [ht]⟩,
    fun ⟨hy, ht⟩ ↦ ⟨v, ⟨hy, ht⟩, by ext <;> simp [hy]⟩⟩

/-- `coverShearYTSpanFoliation` is `DeckGroup`-equivariant on `Cover`. -/
theorem coverShearYTSpanFoliation_deck_equivariant (γ : DeckGroup) (p : Cover) :
    (coverShearYTSpanFoliation.distribution p).map
        (mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) (γ • · : Cover → Cover) p).toLinearMap =
      coverShearYTSpanFoliation.distribution (γ • p) := by
  simp only [Cover.mfderiv_smul, coverShearYTSpanFoliation_distribution]
  change (coverShearYTDistribution p).map (Cover.shear γ.1.x).toLinearMap =
    coverShearYTDistribution (γ • p)
  ext v
  simp only [Submodule.mem_map, mem_coverShearYTDistribution_iff, ContinuousLinearMap.coe_coe,
    Cover.shear_apply, Cover.x_deck_smul]
  exact ⟨fun ⟨_, ⟨hx, hz⟩, hv⟩ ↦ hv ▸
      ⟨by simp [hx], by simp only [Cover.z_mk, Cover.y_mk, hz]; ring⟩,
    fun ⟨hx, hz⟩ ↦ ⟨Cover.mk v.x v.y (v.z - γ.1.x * v.y) v.t,
      ⟨by simp [hx], by simp only [Cover.z_mk, Cover.y_mk, hz]; ring⟩, by ext <;> simp⟩⟩

/-- The left-invariant pair `(coverConstXZSpanFoliation, coverShearYTSpanFoliation)` is
bi-Lagrangian on `Cover`. -/
theorem isBiLagrangian_coverConstXZ_coverShearYT :
    SymplecticGeometry.IsBiLagrangian
      (SymplecticForm.isSymplectic_constSmooth Cover.symplecticForm).isNondegenerate
      coverConstXZSpanFoliation coverShearYTSpanFoliation := by
  refine SymplecticGeometry.IsBiLagrangian.of_isIsotropic_of_isCompl _ _ _
    (cover_isIsotropic_of coverConstXZSpanFoliation_distribution fun _ u w hu hw ↦ by
      rw [Cover.symplecticForm_apply]; simp [hu.1, hu.2, hw.1, hw.2])
    (cover_isIsotropic_of coverShearYTSpanFoliation_distribution fun _ u w hu hw ↦ by
      rw [Cover.symplecticForm_apply, hu.1, hw.1, hu.2, hw.2]; ring) fun p ↦ ?_
  rw [coverConstXZSpanFoliation_distribution, coverShearYTSpanFoliation_distribution]
  change IsCompl coverConstXZSubmodule (coverShearYTDistribution p)
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨Submodule.ext fun v ↦ ?_, Submodule.ext fun v ↦ ?_⟩
  · simp only [Submodule.mem_inf, mem_coverConstXZSubmodule_iff,
      mem_coverShearYTDistribution_iff, Submodule.mem_bot]
    refine ⟨fun ⟨⟨hy, ht⟩, ⟨hx, hz⟩⟩ ↦ ?_, fun h ↦ by simp [h]⟩
    rw [hy, mul_zero] at hz; ext <;> simp [hx, hy, hz, ht]
  · simp only [Submodule.mem_top, iff_true]
    exact Submodule.mem_sup.mpr ⟨Cover.mk v.x 0 (v.z - p.x * v.y) 0, ⟨by simp, by simp⟩,
      Cover.mk 0 v.y (p.x * v.y) v.t, ⟨by simp, by simp⟩, by ext <;> simp⟩

private def descendDeckDistribution (D : Π p : Cover, Submodule ℝ (TangentSpace 𝓘(ℝ, Cover) p))
    (q : KodairaThurston) : Submodule ℝ (TangentSpace 𝓘(ℝ, Cover) q) :=
  (D (Quotient.out q)).map
    (mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) KodairaThurston.mk (Quotient.out q)).toLinearMap

private theorem map_mfderiv_mk_eq_descendDeckDistribution
    (D : Π p : Cover, Submodule ℝ (TangentSpace 𝓘(ℝ, Cover) p))
    (hD : ∀ (γ : DeckGroup) (p : Cover),
      (D p).map (mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) (γ • · : Cover → Cover) p).toLinearMap =
        D (γ • p)) (p : Cover) :
    (D p).map (mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) KodairaThurston.mk p).toLinearMap =
      descendDeckDistribution D (KodairaThurston.mk p) := by
  dsimp only [descendDeckDistribution]
  have hmk := Quotient.out_eq (KodairaThurston.mk p)
  generalize Quotient.out (KodairaThurston.mk p) = p₀ at hmk ⊢
  obtain ⟨γ, rfl⟩ := KodairaThurston.mk_eq_mk_iff.mp hmk
  have hq := (KodairaThurston.isLocalDiffeomorph_mk (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    (x := γ • p)
  rw [← hD γ p]; ext w
  simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨v, hv, hw⟩ ↦ hw ▸ ⟨_, ⟨v, hv, rfl⟩,
      TauCeti.mfderiv_quotientMk_smul_apply (I := 𝓘(ℝ, Cover)) (G := DeckGroup) (M := Cover)
        (n := ∞) (by simp) hq v⟩,
    fun ⟨_, ⟨v, hv, rfl⟩, hw⟩ ↦ hw ▸ ⟨v, hv,
      (TauCeti.mfderiv_quotientMk_smul_apply (I := 𝓘(ℝ, Cover)) (G := DeckGroup) (M := Cover)
        (n := ∞) (by simp) hq v).symm⟩⟩

private def descendDeckFoliation (F : Foliation 𝓘(ℝ, Cover) ∞ Cover 2)
    (hF : ∀ (γ : DeckGroup) (p : Cover),
      (F.distribution p).map
          (mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) (γ • · : Cover → Cover) p).toLinearMap =
        F.distribution (γ • p)) :
    Foliation 𝓘(ℝ, Cover) ∞ KodairaThurston 2 := by
  let D' := descendDeckDistribution F.distribution
  have hiff (p : Cover) (v : TangentSpace 𝓘(ℝ, Cover) p) :
      v ∈ F.distribution p ↔
        mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) KodairaThurston.mk p v ∈ D' (KodairaThurston.mk p) := by
    have hinv := (KodairaThurston.isLocalDiffeomorph_mk (n := ∞)).isInvertible_mfderiv (by simp) p
    have hmap := (map_mfderiv_mk_eq_descendDeckDistribution F.distribution hF p).symm
    change v ∈ F.distribution p ↔ _ ∈ descendDeckDistribution F.distribution (KodairaThurston.mk p)
    rw [hmap, Submodule.mem_map]
    exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨_, hu, huv⟩ ↦ hinv.injective huv ▸ hu⟩
  have hlocal (p : Cover) :
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) Cover KodairaThurston ∞,
        p ∈ Φ.source ∧ Set.EqOn Φ KodairaThurston.mk Φ.source := by
    let hloc := KodairaThurston.isLocalDiffeomorph_mk (n := ∞) p
    refine ⟨hloc.localInverse.symm, hloc.localInverse_mem_target, fun z hz ↦ ?_⟩
    have hrinv := hloc.localInverse_right_inv (hloc.localInverse.map_target hz)
    rwa [hloc.localInverse.right_inv hz, eq_comm] at hrinv
  have hsmooth : IsContMDiffDistribution 𝓘(ℝ, Cover) ∞ 2 D' := by
    rw [isContMDiffDistribution_iff]; intro q
    obtain ⟨p, rfl⟩ := KodairaThurston.mk_surjective q
    obtain ⟨U, hU, hpU, X, hX⟩ := isContMDiffDistribution_iff.1 F.isContMDiffDistribution p
    obtain ⟨Φ, hpΦ, hΦeq⟩ := hlocal p
    have hD'eq : ∀ z ∈ Φ.target, D' z = (F.distribution (Φ.symm z)).comap
        (mfderivWithin 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) Φ.symm Φ.symm.source z).toLinearMap := fun z hz ↦ by
      have hmkz : KodairaThurston.mk (Φ.symm z) = z :=
        (hΦeq (Φ.map_target hz)).symm.trans (Φ.right_inv hz)
      have hcomp_eq : KodairaThurston.mk ∘ Φ.symm =ᶠ[𝓝 z] id := by
        filter_upwards [Φ.open_target.mem_nhds hz] with w hw
        exact (hΦeq (Φ.map_target hw)).symm.trans (Φ.right_inv hw)
      have htot := (mfderiv_comp z
          ((KodairaThurston.isLocalDiffeomorph_mk (n := ∞)).contMDiff.mdifferentiableAt (by simp))
          (Φ.symm.mdifferentiableAt (by simp) hz)).symm.trans
        (hcomp_eq.mfderiv_eq.trans mfderiv_id)
      rw [Φ.symm.mfderivWithin_source hz]; ext w
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hiff (Φ.symm z)]
      have hval : mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) KodairaThurston.mk (Φ.symm z)
          (mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) Φ.symm z w) =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Cover) z) w :=
        congrArg (fun L ↦ L w) htot
      set x₀ := Φ.symm z; clear_value x₀; subst hmkz; rw [hval]; rfl
    have hframe := hX.comap_mfderivWithin Φ.symm (by simp)
    refine ⟨Φ.target ∩ Φ.symm ⁻¹' U, Φ.toOpenPartialHomeomorph.symm.isOpen_inter_preimage hU,
      ⟨hΦeq hpΦ ▸ Φ.map_source hpΦ, by simpa [← hΦeq hpΦ, Φ.left_inv hpΦ] using hpU⟩,
      fun i ↦ VectorField.mpullbackWithin 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) Φ.symm (X i) Φ.symm.source,
      ⟨hframe.contMDiffOn, fun hz ↦ hframe.linearIndependent hz,
        fun {z} hz ↦ hD'eq z hz.1 ▸ hframe.span_eq hz⟩⟩
  have hinv : IsInvolutiveDistribution 𝓘(ℝ, Cover) D' := by
    rw [isInvolutiveDistribution_iff]; intro U hU V W hV hW hVD hWD q hq
    obtain ⟨p, rfl⟩ := KodairaThurston.mk_surjective q
    obtain ⟨Φ, hpΦ, hΦeq⟩ := hlocal p
    have hOn := Φ.isInvolutiveDistributionOn
      (F.isInvolutiveDistribution.isInvolutiveDistributionOn Φ.source) (by simp) fun z hz v ↦ by
        have hfeq : Φ =ᶠ[𝓝 z] KodairaThurston.mk := by
          filter_upwards [Φ.open_source.mem_nhds hz] with w hw; exact hΦeq hw
        rw [hfeq.mfderiv_eq, hΦeq hz]; exact hiff z v
    exact hOn.mlieBracket_mem (hU.inter Φ.open_target) Set.inter_subset_right
      (hV.mono Set.inter_subset_left) (hW.mono Set.inter_subset_left)
      (fun z hz ↦ hVD z hz.1) (fun z hz ↦ hWD z hz.1) ⟨hq, hΦeq hpΦ ▸ Φ.map_source hpΦ⟩
  exact ⟨by simp, D', hsmooth, hinv⟩

/-- Descended rank-`2` Lagrangian foliation on `TauCeti.KodairaThurston` induced by
`coverConstXZSpanFoliation`. -/
def kodairaThurstonConstFoliation : Foliation 𝓘(ℝ, Cover) ∞ KodairaThurston 2 :=
  descendDeckFoliation coverConstXZSpanFoliation coverConstXZSpanFoliation_deck_equivariant

/-- Descended rank-`2` Lagrangian foliation on `TauCeti.KodairaThurston` induced by
`coverShearYTSpanFoliation`. -/
def kodairaThurstonShearFoliation : Foliation 𝓘(ℝ, Cover) ∞ KodairaThurston 2 :=
  descendDeckFoliation coverShearYTSpanFoliation coverShearYTSpanFoliation_deck_equivariant

/-- Pushforward characterization of `kodairaThurstonConstFoliation`. -/
theorem kodairaThurstonConstFoliation_distribution_mk (p : Cover) :
    kodairaThurstonConstFoliation.distribution (KodairaThurston.mk p) =
      (coverConstXZSpanFoliation.distribution p).map
        (mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) KodairaThurston.mk p).toLinearMap :=
  (map_mfderiv_mk_eq_descendDeckDistribution coverConstXZSpanFoliation.distribution
    coverConstXZSpanFoliation_deck_equivariant p).symm

/-- Pushforward characterization of `kodairaThurstonShearFoliation`. -/
theorem kodairaThurstonShearFoliation_distribution_mk (p : Cover) :
    kodairaThurstonShearFoliation.distribution (KodairaThurston.mk p) =
      (coverShearYTSpanFoliation.distribution p).map
        (mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) KodairaThurston.mk p).toLinearMap :=
  (map_mfderiv_mk_eq_descendDeckDistribution coverShearYTSpanFoliation.distribution
    coverShearYTSpanFoliation_deck_equivariant p).symm

private theorem isIsotropic_descend {F : Foliation 𝓘(ℝ, Cover) ∞ Cover 2}
    {Fq : Foliation 𝓘(ℝ, Cover) ∞ KodairaThurston 2}
    (hFq : ∀ p, Fq.distribution (KodairaThurston.mk p) =
      (F.distribution p).map (mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) KodairaThurston.mk p).toLinearMap)
    (hIso : ∀ p,
      ((SymplecticForm.isSymplectic_constSmooth
          Cover.symplecticForm).isNondegenerate.symplecticFormAt
        p).IsIsotropic (F.distribution p)) (q : KodairaThurston) :
    (KodairaThurston.isSymplectic_symplecticForm.isNondegenerate.symplecticFormAt q).IsIsotropic
      (Fq.distribution q) := by
  obtain ⟨p, rfl⟩ := KodairaThurston.mk_surjective q
  rw [SymplecticForm.isIsotropic_iff, hFq]
  rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
  rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  have h := (SymplecticForm.isIsotropic_iff.mp (hIso p)) u hu w hw
  rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply] at h
  let u' : Cover := u; let w' : Cover := w
  change SmoothBundleForm.eval₂ Cover.symplecticForm.constSmooth p u' w' = 0 at h
  rw [SymplecticForm.constSmooth_apply] at h
  change SmoothBundleForm.eval₂ KodairaThurston.symplecticForm (KodairaThurston.mk p)
    (mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) KodairaThurston.mk p u')
    (mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) KodairaThurston.mk p w') = 0
  rw [KodairaThurston.eval₂_symplecticForm_mfderiv_mk, ← Cover.symplecticForm_apply]; exact h

/-- `(kodairaThurstonConstFoliation, kodairaThurstonShearFoliation)` is an explicit bi-Lagrangian
pair on `(TauCeti.KodairaThurston, TauCeti.KodairaThurston.symplecticForm)`. -/
theorem isBiLagrangian_kodairaThurston :
    SymplecticGeometry.IsBiLagrangian
      KodairaThurston.isSymplectic_symplecticForm.isNondegenerate
      kodairaThurstonConstFoliation kodairaThurstonShearFoliation := by
  refine SymplecticGeometry.IsBiLagrangian.of_isIsotropic_of_isCompl _ _ _
    (isIsotropic_descend kodairaThurstonConstFoliation_distribution_mk
      (cover_isIsotropic_of coverConstXZSpanFoliation_distribution fun _ u w hu hw ↦ by
        rw [Cover.symplecticForm_apply]; simp [hu.1, hu.2, hw.1, hw.2]))
    (isIsotropic_descend kodairaThurstonShearFoliation_distribution_mk
      (cover_isIsotropic_of coverShearYTSpanFoliation_distribution fun _ u w hu hw ↦ by
        rw [Cover.symplecticForm_apply, hu.1, hw.1, hu.2, hw.2]; ring)) fun q ↦ ?_
  obtain ⟨p, rfl⟩ := KodairaThurston.mk_surjective q
  rw [kodairaThurstonConstFoliation_distribution_mk,
    kodairaThurstonShearFoliation_distribution_mk]
  have hinv := (KodairaThurston.isLocalDiffeomorph_mk (n := ∞)).isInvertible_mfderiv (by simp) p
  let e : TangentSpace 𝓘(ℝ, Cover) p ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, Cover) (KodairaThurston.mk p) :=
    LinearEquiv.ofBijective (mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) KodairaThurston.mk p).toLinearMap
      ⟨hinv.injective, hinv.surjective⟩
  exact (isBiLagrangian_coverConstXZ_coverShearYT.isCompl p).map (Submodule.orderIsoMapComap e)

/-- The descended bi-Lagrangian pair induces an explicit para-Kähler structure on
`(TauCeti.KodairaThurston, TauCeti.KodairaThurston.symplecticForm)`. -/
theorem isParaKahler_kodairaThurston :
    SymplecticGeometry.IsParaKahler KodairaThurston.symplecticForm
      isBiLagrangian_kodairaThurston.toSmoothSplitComplexStructure :=
  isBiLagrangian_kodairaThurston.isParaKahler_toSmoothSplitComplexStructure
    KodairaThurston.isSymplectic_symplecticForm.isClosed

/-- **Headline Theorem 1 (Kodaira–Thurston Cover and Quotient Bi-Lagrangian Splitting).**
Both the constant product splitting on `Cover` (matching `horizontalProdFoliation` /
`verticalProdFoliation` under `coverSymplProdEquiv`) and the `DeckGroup`-equivariant sheared
splitting descending to `(TauCeti.KodairaThurston, TauCeti.KodairaThurston.symplecticForm)` yield
explicit rank-`(2, 2)` bi-Lagrangian and para-Kähler structures. -/
theorem kodairaThurston_cover_biLagrangianSplit :
    (SymplecticGeometry.IsBiLagrangian
        (SymplecticForm.isSymplectic_constSmooth Cover.symplecticForm).isNondegenerate
        coverHorizLagFoliation coverVertLagFoliation ∧
      SymplecticGeometry.IsParaKahler Cover.symplecticForm.constSmooth
        isBiLagrangian_coverHoriz_coverVert.toSmoothSplitComplexStructure ∧
      (∀ u w : Cover, Cover.symplecticForm u w =
        stdSymplecticForm (V := ℝ) (u.x, u.t) (w.x, w.t) +
          stdSymplecticForm (V := ℝ) (u.y, u.z) (w.y, w.z)) ∧
      (∀ p v : Cover,
        (v ∈ coverHorizLagFoliation.distribution p ↔
          (coverSymplProdEquiv v).1 ∈
              SymplecticGeometry.horizontalProdFoliation.distribution (coverSymplProdEquiv p).1 ∧
            (coverSymplProdEquiv v).2 ∈
              SymplecticGeometry.horizontalProdFoliation.distribution (coverSymplProdEquiv p).2) ∧
        (v ∈ coverVertLagFoliation.distribution p ↔
          (coverSymplProdEquiv v).1 ∈
              SymplecticGeometry.verticalProdFoliation.distribution (coverSymplProdEquiv p).1 ∧
            (coverSymplProdEquiv v).2 ∈
              SymplecticGeometry.verticalProdFoliation.distribution (coverSymplProdEquiv p).2))) ∧
    (SymplecticGeometry.IsBiLagrangian
        (SymplecticForm.isSymplectic_constSmooth Cover.symplecticForm).isNondegenerate
        coverConstXZSpanFoliation coverShearYTSpanFoliation ∧
      (∀ (γ : DeckGroup) (p : Cover),
        (coverConstXZSpanFoliation.distribution p).map
            (mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) (γ • · : Cover → Cover) p).toLinearMap =
          coverConstXZSpanFoliation.distribution (γ • p) ∧
        (coverShearYTSpanFoliation.distribution p).map
            (mfderiv 𝓘(ℝ, Cover) 𝓘(ℝ, Cover) (γ • · : Cover → Cover) p).toLinearMap =
          coverShearYTSpanFoliation.distribution (γ • p)) ∧
      SymplecticGeometry.IsBiLagrangian
        KodairaThurston.isSymplectic_symplecticForm.isNondegenerate
        kodairaThurstonConstFoliation kodairaThurstonShearFoliation ∧
      SymplecticGeometry.IsParaKahler KodairaThurston.symplecticForm
        isBiLagrangian_kodairaThurston.toSmoothSplitComplexStructure) :=
  ⟨⟨isBiLagrangian_coverHoriz_coverVert, isParaKahler_coverHoriz_coverVert,
      coverSymplecticForm_eq_stdProd,
      fun p v ↦ ⟨coverHorizLagFoliation_transport p v, coverVertLagFoliation_transport p v⟩⟩,
    ⟨isBiLagrangian_coverConstXZ_coverShearYT,
      fun γ p ↦ ⟨coverConstXZSpanFoliation_deck_equivariant γ p,
        coverShearYTSpanFoliation_deck_equivariant γ p⟩,
      isBiLagrangian_kodairaThurston, isParaKahler_kodairaThurston⟩⟩

end KodairaThurstonBiLagrangian

/-! ### Part 2: Kodaira–Thurston Odd `b₁ = 3`, Non-`∂∂bar`, and Non-Hyperkähler Obstruction -/

section KodairaThurstonObstruction

universe u v

/-- Any complex manifold homeomorphic to `TauCeti.KodairaThurston` fails to be compact hyperkähler
because `TauCeti.KodairaThurston` is not simply connected. -/
theorem not_isCompactHyperkahler_of_homeomorph_kodairaThurston
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    (Φ : X ≃ₜ TauCeti.KodairaThurston) : ¬ ComplexManifold.IsCompactHyperkahler E X := fun hHK ↦
  let _ := hHK.simplyConnectedSpace
  TauCeti.KodairaThurston.not_simplyConnectedSpace Φ.symm.toHomotopyEquiv.simplyConnectedSpace

/-- Any complex manifold smoothly diffeomorphic to `TauCeti.KodairaThurston` has first de Rham
Betti number `3`, which is odd, and therefore fails to be a `∂∂bar`-manifold. -/
theorem finrank_deRhamCohomology_one_and_not_isDdbar_of_diffeomorph_kodairaThurston
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    (Φ : X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, TauCeti.KodairaThurston.Cover)⟯ TauCeti.KodairaThurston) :
    Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, E) X 1) = 3 ∧
      Odd (Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, E) X 1)) ∧
      ¬ TauCeti.IsDdbarManifold E X := by
  have hfin : Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, E) X 1) = 3 :=
    (deRhamCohomology.equivOfDiffeomorph Φ 1).finrank_eq.symm ▸
      TauCeti.KodairaThurston.finrank_deRhamCohomology_one
  refine ⟨hfin, hfin ▸ ⟨1, rfl⟩, fun _ ↦ ?_⟩
  have hdolb := TauCeti.finrank_deRhamCohomology_one_eq_finrank_real_dolbeault (E := E) (M := X)
  rw [hfin] at hdolb
  have : FiniteDimensional ℝ (TauCeti.dolbeaultCohomology E X ℂ 0 1) :=
    Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℂ (TauCeti.dolbeaultCohomology E X ℂ 0 1) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have hmul := Module.finrank_mul_finrank ℝ ℂ (TauCeti.dolbeaultCohomology E X ℂ 0 1)
  rw [Complex.finrank_real_complex, ← hdolb] at hmul; omega

/-- **Headline Theorem 2 (Kodaira–Thurston Odd `b₁ = 3`, Non-`∂∂bar`, Non-Hyperkähler).**
Under standard Lean axioms, `TauCeti.KodairaThurston` has `b₁ = 3` (odd), `H₁(KT; ℤ) ≃+ ℤ³`, is
not simply connected, admits no compact hyperkähler structure up to homeomorphism (in particular
for any complex chart on `TauCeti.KodairaThurston`), and admits no `∂∂bar` complex structure up to
smooth diffeomorphism. -/
theorem kodairaThurston_oddFirstBetti_notHyperkahler :
    Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, TauCeti.KodairaThurston.Cover)
        TauCeti.KodairaThurston 1) = 3 ∧
      Odd (Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, TauCeti.KodairaThurston.Cover)
        TauCeti.KodairaThurston 1)) ∧
      ¬ SimplyConnectedSpace TauCeti.KodairaThurston ∧
      Nonempty (((singularChains ℤ).obj
        (TopCat.of TauCeti.KodairaThurston)).homology 1 ≃+ ℤ × ℤ × ℤ) ∧
      (∀ (E : Type u) (X : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E]
          [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
          (_Φ : X ≃ₜ TauCeti.KodairaThurston),
          ¬ ComplexManifold.IsCompactHyperkahler E X) ∧
      (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
          [ChartedSpace E TauCeti.KodairaThurston]
          [IsManifold 𝓘(ℂ, E) ∞ TauCeti.KodairaThurston],
          ¬ ComplexManifold.IsCompactHyperkahler E TauCeti.KodairaThurston) ∧
      (∀ (E : Type u) (X : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E]
          [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
          (_Φ : X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, TauCeti.KodairaThurston.Cover)⟯ TauCeti.KodairaThurston),
          Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, E) X 1) = 3 ∧
            Odd (Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, E) X 1)) ∧
            ¬ TauCeti.IsDdbarManifold E X) :=
  ⟨TauCeti.KodairaThurston.finrank_deRhamCohomology_one,
    TauCeti.KodairaThurston.finrank_deRhamCohomology_one ▸ ⟨1, rfl⟩,
    TauCeti.KodairaThurston.not_simplyConnectedSpace,
    ⟨TauCeti.KodairaThurston.firstHomologyAddEquiv⟩,
    fun _ _ _ _ _ _ _ Φ ↦ not_isCompactHyperkahler_of_homeomorph_kodairaThurston Φ,
    fun _ _ _ _ _ ↦ not_isCompactHyperkahler_of_homeomorph_kodairaThurston (Homeomorph.refl _),
    fun _ _ _ _ _ _ _ Φ ↦
      finrank_deRhamCohomology_one_and_not_isDdbar_of_diffeomorph_kodairaThurston Φ⟩

end KodairaThurstonObstruction

/-! ### Part 3: Holomorphic Symplectic Real/Imaginary Symplectic Pair and Hyperkähler Link -/

section HolomorphicSymplecticPair

section ComplexManifoldForms

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- Both `Re σ` and `Im σ` (`SmoothForm.mapCoeff Complex.{reCLM,imCLM} σ.1.1`) of a `d`-closed
holomorphic `2`-form are closed real `2`-forms. -/
theorem isClosed_mapCoeff_re_and_im (σ : ComplexManifold.HolomorphicTwoForm E X)
    (hσ : σ.1.1.IsClosed) :
    (SmoothForm.mapCoeff Complex.reCLM σ.1.1).IsClosed ∧
      (SmoothForm.mapCoeff Complex.imCLM σ.1.1).IsClosed := by
  have hmem := (mem_complexClosedForms_iff_realPart_imaginaryPart (I := 𝓘(ℝ, E)) σ.1.1).mp
    ((mem_complexClosedForms (I := 𝓘(ℝ, E)) σ.1.1).mpr
      ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ.1.1).mp hσ))
  exact ⟨(SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mpr
      ((mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mp hmem.1),
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mpr
      ((mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mp hmem.2)⟩

/-- Evaluating `Re σ` on tangent vectors `(v, w)` extracts `(σ(v, w)).re`. -/
theorem mapCoeff_re_eval₂ (σ : ComplexManifold.HolomorphicTwoForm E X)
    (x : X) (v w : TangentSpace 𝓘(ℝ, E) x) :
    SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.reCLM σ.1.1) x v w =
      (σ.1.1.1 x ![v, w]).re := by
  rw [SmoothBundleForm.eval₂_apply, SmoothForm.coe_mapCoeff]
  exact RoughForm.mapCoeff_apply Complex.reCLM σ.1.1.1 x ![v, w]

/-- Evaluating `Im σ` on tangent vectors `(v, w)` extracts `(σ(v, w)).im`. -/
theorem mapCoeff_im_eval₂ (σ : ComplexManifold.HolomorphicTwoForm E X)
    (x : X) (v w : TangentSpace 𝓘(ℝ, E) x) :
    SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.imCLM σ.1.1) x v w =
      (σ.1.1.1 x ![v, w]).im := by
  rw [SmoothBundleForm.eval₂_apply, SmoothForm.coe_mapCoeff]
  exact RoughForm.mapCoeff_apply Complex.imCLM σ.1.1.1 x ![v, w]

/-- `Im σ(v, w) = -Re σ(v, J_X w)` and `Im σ(v, w) = -Re σ(J_X v, w)`. -/
theorem mapCoeff_im_eval₂_eq_neg_re_apply_J (σ : ComplexManifold.HolomorphicTwoForm E X)
    (x : X) (v w : TangentSpace 𝓘(ℝ, E) x) :
    SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.imCLM σ.1.1) x v w =
        -SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.reCLM σ.1.1) x v
          (ofComplexManifold E X x w) ∧
      SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.imCLM σ.1.1) x v w =
        -SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.reCLM σ.1.1) x
          (ofComplexManifold E X x v) w := by
  simp only [mapCoeff_re_eval₂, mapCoeff_im_eval₂, σ.apply_ofComplexManifold_right,
    σ.apply_ofComplexManifold_left, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, _root_.neg_neg, and_self]

/-- `Re σ(v, w) = Im σ(v, J_X w) = Im σ(J_X v, w)`. -/
theorem mapCoeff_re_eval₂_eq_im_apply_J (σ : ComplexManifold.HolomorphicTwoForm E X)
    (x : X) (v w : TangentSpace 𝓘(ℝ, E) x) :
    SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.reCLM σ.1.1) x v w =
        SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.imCLM σ.1.1) x v
          (ofComplexManifold E X x w) ∧
      SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.reCLM σ.1.1) x v w =
        SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.imCLM σ.1.1) x
          (ofComplexManifold E X x v) w := by
  simp only [mapCoeff_re_eval₂, mapCoeff_im_eval₂, σ.apply_ofComplexManifold_right,
    σ.apply_ofComplexManifold_left, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, and_self]

/-- Both `Re σ` and `Im σ` are `J_X`-anti-invariant: `η(J_X v, J_X w) = -η(v, w)`. -/
theorem mapCoeff_re_and_im_antiInvariant_J (σ : ComplexManifold.HolomorphicTwoForm E X)
    (x : X) (v w : TangentSpace 𝓘(ℝ, E) x) :
    SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.reCLM σ.1.1) x
        (ofComplexManifold E X x v) (ofComplexManifold E X x w) =
      -SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.reCLM σ.1.1) x v w ∧
    SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.imCLM σ.1.1) x
        (ofComplexManifold E X x v) (ofComplexManifold E X x w) =
      -SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.imCLM σ.1.1) x v w := by
  have hJJ : σ.1.1.1 x ![ofComplexManifold E X x v, ofComplexManifold E X x w] =
      -σ.1.1.1 x ![v, w] := by
    rw [σ.apply_ofComplexManifold_left, σ.apply_ofComplexManifold_right, ← mul_assoc,
      Complex.I_mul_I, neg_one_mul]
  simp only [mapCoeff_re_eval₂, mapCoeff_im_eval₂, hJJ, Complex.neg_re, Complex.neg_im, and_self]

/-- Three-way symplectic equivalence: for a `d`-closed holomorphic `2`-form `σ`, `σ` is holomorphic
symplectic iff `Re σ` is symplectic iff `Im σ` is symplectic iff both are symplectic. -/
theorem isHolomorphicSymplectic_iff_re_im_isSymplectic [FiniteDimensional ℂ E]
    (σ : ComplexManifold.HolomorphicTwoForm E X) (hσ : σ.1.1.IsClosed) :
    (ComplexManifold.IsHolomorphicSymplectic σ ↔
        SmoothTwoForm.IsSymplectic (SmoothForm.mapCoeff Complex.reCLM σ.1.1) ∧
          SmoothTwoForm.IsSymplectic (SmoothForm.mapCoeff Complex.imCLM σ.1.1)) ∧
      (ComplexManifold.IsHolomorphicSymplectic σ ↔
        SmoothTwoForm.IsSymplectic (SmoothForm.mapCoeff Complex.reCLM σ.1.1)) ∧
      (ComplexManifold.IsHolomorphicSymplectic σ ↔
        SmoothTwoForm.IsSymplectic (SmoothForm.mapCoeff Complex.imCLM σ.1.1)) := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have hcl := isClosed_mapCoeff_re_and_im σ hσ
  have hRe : ComplexManifold.IsHolomorphicSymplectic σ ↔
      SmoothTwoForm.IsSymplectic (SmoothForm.mapCoeff Complex.reCLM σ.1.1) := by
    rw [ComplexManifold.isHolomorphicSymplectic_iff]
    refine ⟨fun ⟨_, hnd⟩ ↦
        ⟨hcl.1, SmoothTwoForm.isNondegenerate_iff_separatingLeft.mpr fun x v hv ↦
          hnd x v fun w ↦ Complex.ext (by simpa [mapCoeff_re_eval₂] using hv w) ?_⟩,
      fun hs ↦ ⟨hσ, fun x v hv ↦
        SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp hs.isNondegenerate x v fun w ↦ by
          rw [mapCoeff_re_eval₂, hv]; rfl⟩⟩
    have him := (mapCoeff_im_eval₂_eq_neg_re_apply_J σ x v w).1
    rw [hv (ofComplexManifold E X x w), neg_zero] at him
    simpa [mapCoeff_im_eval₂] using him
  have hIm : ComplexManifold.IsHolomorphicSymplectic σ ↔
      SmoothTwoForm.IsSymplectic (SmoothForm.mapCoeff Complex.imCLM σ.1.1) := by
    rw [ComplexManifold.isHolomorphicSymplectic_iff]
    refine ⟨fun ⟨_, hnd⟩ ↦
        ⟨hcl.2, SmoothTwoForm.isNondegenerate_iff_separatingLeft.mpr fun x v hv ↦
          hnd x v fun w ↦ Complex.ext ?_ (by simpa [mapCoeff_im_eval₂] using hv w)⟩,
      fun hs ↦ ⟨hσ, fun x v hv ↦
        SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp hs.isNondegenerate x v fun w ↦ by
          rw [mapCoeff_im_eval₂, hv]; rfl⟩⟩
    have hre := (mapCoeff_re_eval₂_eq_im_apply_J σ x v w).1
    rw [hv (ofComplexManifold E X x w)] at hre
    simpa [mapCoeff_re_eval₂] using hre
  exact ⟨⟨fun h ↦ ⟨hRe.mp h, hIm.mp h⟩, fun h ↦ hRe.mpr h.1⟩, hRe, hIm⟩

/-- `U(1)` phase rotation `exp(iθ) • σ` preserves holomorphic symplecticity and rotates
`(Re σ, Im σ)` by `(cos θ Re σ - sin θ Im σ, sin θ Re σ + cos θ Im σ)`. -/
theorem isHolomorphicSymplectic_phaseRotate [FiniteDimensional ℂ E]
    {σ : ComplexManifold.HolomorphicTwoForm E X}
    (hσ : ComplexManifold.IsHolomorphicSymplectic σ) (θ : ℝ) :
    let c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    ComplexManifold.IsHolomorphicSymplectic (c • σ) ∧
      SmoothForm.mapCoeff Complex.reCLM (c • σ).1.1 =
        Real.cos θ • SmoothForm.mapCoeff Complex.reCLM σ.1.1 -
          Real.sin θ • SmoothForm.mapCoeff Complex.imCLM σ.1.1 ∧
      SmoothForm.mapCoeff Complex.imCLM (c • σ).1.1 =
        Real.sin θ • SmoothForm.mapCoeff Complex.reCLM σ.1.1 +
          Real.cos θ • SmoothForm.mapCoeff Complex.imCLM σ.1.1 ∧
      SmoothTwoForm.IsSymplectic (SmoothForm.mapCoeff Complex.reCLM (c • σ).1.1) ∧
      SmoothTwoForm.IsSymplectic (SmoothForm.mapCoeff Complex.imCLM (c • σ).1.1) := by
  intro c
  have hcσ : ComplexManifold.IsHolomorphicSymplectic (c • σ) := hσ.smul (Complex.exp_ne_zero _)
  have hsym := (isHolomorphicSymplectic_iff_re_im_isSymplectic (c • σ)
    (hσ.isClosed.smul c)).1.mp hcσ
  refine ⟨hcσ, SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_,
    SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_, hsym.1, hsym.2⟩
  · rw [mapCoeff_re_eval₂, SmoothBundleForm.eval₂_apply]
    change (c * σ.1.1.1 x ![v, w]).re = _
    simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ← SmoothBundleForm.eval₂_apply,
      c, Complex.exp_mul_I, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im]
    rw [mapCoeff_re_eval₂, mapCoeff_im_eval₂]
    ring
  · rw [mapCoeff_im_eval₂, SmoothBundleForm.eval₂_apply]
    change (c * σ.1.1.1 x ![v, w]).im = _
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ← SmoothBundleForm.eval₂_apply,
      c, Complex.exp_mul_I, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im]
    rw [mapCoeff_im_eval₂, mapCoeff_re_eval₂]
    ring

/-- Every compact hyperkähler manifold carries a triple `(ω₀, Re σ, Im σ)` of symplectic forms,
with `ω₀` Kähler (`J_X`-compatible and `J_X`-invariant) and `Re σ`, `Im σ` `J_X`-anti-invariant. -/
theorem compactHyperkahler_symplecticTriple
    (hHK : ComplexManifold.IsCompactHyperkahler E X) :
    ∃ (ω₀ : SmoothTwoForm 𝓘(ℝ, E) X) (σ : ComplexManifold.HolomorphicTwoForm E X),
      ComplexManifold.IsHolomorphicSymplectic σ ∧
        ω₀.IsKahler E ∧ ω₀.IsSymplectic ∧ ω₀.Compatible (ofComplexManifold E X) ∧
        ω₀.Invariant (ofComplexManifold E X) ∧
        SmoothTwoForm.IsSymplectic (SmoothForm.mapCoeff Complex.reCLM σ.1.1) ∧
        SmoothTwoForm.IsSymplectic (SmoothForm.mapCoeff Complex.imCLM σ.1.1) ∧
        (∀ x v w,
          SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.reCLM σ.1.1) x
              (ofComplexManifold E X x v) (ofComplexManifold E X x w) =
            -SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.reCLM σ.1.1) x v w ∧
          SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.imCLM σ.1.1) x
              (ofComplexManifold E X x v) (ofComplexManifold E X x w) =
            -SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.imCLM σ.1.1) x v w) := by
  have := hHK.finiteDimensional
  obtain ⟨ω₀, hω₀⟩ := hHK.exists_isKahler
  obtain ⟨σ, hσ, -⟩ := hHK.exists_holomorphicSymplectic
  have hpair := (isHolomorphicSymplectic_iff_re_im_isSymplectic σ hσ.isClosed).1.mp hσ
  exact ⟨ω₀, σ, hσ, hω₀, hω₀.isSymplectic, hω₀.compatible, hω₀.invariant, hpair.1, hpair.2,
    fun x v w ↦ mapCoeff_re_and_im_antiInvariant_J σ x v w⟩

end ComplexManifoldForms

section QuaternionicHyperkahlerLink

/-- The `j`-th standard unit direction on the twistor `2`-sphere in `EuclideanSpace ℝ (Fin 3)`. -/
def twistorAxis (j : Fin 3) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.basisFun (Fin 3) ℝ j, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 j⟩

/-- Coordinate evaluation of `twistorAxis`. -/
@[simp, grind =]
theorem twistorAxis_apply (j k : Fin 3) : (twistorAxis j).1 k = if k = j then 1 else 0 := by
  change (EuclideanSpace.basisFun (Fin 3) ℝ j) k = _; rw [EuclideanSpace.basisFun_apply]
  change (PiLp.single (β := fun _ : Fin 3 ↦ ℝ) (2 : ENNReal) j (1 : ℝ)) k = _
  simp [PiLp.single_apply, eq_comm]

/-- For any hyperhermitian `LinearHypercomplexStructure H` on a finite-dimensional real inner
product space `V`, the three constant Kähler two-forms `ω_I`, `ω_J`, `ω_K` (from
`hH.twistorSymplecticForm`) are symplectic on `V`, `H.complexSymplecticForm` has real part `ω_J`
and imaginary part `ω_K`, both `ω_J` and `ω_K` are `I`-anti-invariant while `ω_I` is
`I`-invariant, and `H.complexSymplecticForm` is `I`-holomorphic. -/
theorem linearHyperhermitian_symplecticTriple_and_complexSymplecticForm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {H : LinearHypercomplexStructure V} (hH : H.IsHyperhermitian) :
    (hH.twistorSymplecticForm (twistorAxis 0)).constSmooth.IsSymplectic ∧
      (hH.twistorSymplecticForm (twistorAxis 1)).constSmooth.IsSymplectic ∧
      (hH.twistorSymplecticForm (twistorAxis 2)).constSmooth.IsSymplectic ∧
      (∀ (x u v : V),
        (hH.twistorSymplecticForm (twistorAxis 0)).constSmooth.eval₂ x u v =
          H.fundamentalFormI u v ∧
        (hH.twistorSymplecticForm (twistorAxis 1)).constSmooth.eval₂ x u v =
          H.fundamentalFormJ u v ∧
        (hH.twistorSymplecticForm (twistorAxis 2)).constSmooth.eval₂ x u v =
          H.fundamentalFormK u v ∧
        (H.complexSymplecticForm u v).re = H.fundamentalFormJ u v ∧
        (H.complexSymplecticForm u v).im = H.fundamentalFormK u v ∧
        H.fundamentalFormI (H.structI u) (H.structI v) = H.fundamentalFormI u v ∧
        H.fundamentalFormJ (H.structI u) (H.structI v) = -H.fundamentalFormJ u v ∧
        H.fundamentalFormK (H.structI u) (H.structI v) = -H.fundamentalFormK u v ∧
        H.complexSymplecticForm (H.structI u) v = Complex.I * H.complexSymplecticForm u v) := by
  refine ⟨SymplecticForm.isSymplectic_constSmooth _, SymplecticForm.isSymplectic_constSmooth _,
    SymplecticForm.isSymplectic_constSmooth _, fun x u v ↦ ?_⟩
  have htw (j : Fin 3) : (hH.twistorSymplecticForm (twistorAxis j)).constSmooth.eval₂ x u v =
      (twistorAxis j).1 0 * H.fundamentalFormI u v + (twistorAxis j).1 1 * H.fundamentalFormJ u v +
        (twistorAxis j).1 2 * H.fundamentalFormK u v := by
    rw [SymplecticForm.constSmooth_apply]
    change H.fundamentalForm (twistorAxis j).1 u v = _
    rw [H.fundamentalForm_eq_linearCombination]; rfl
  refine ⟨by simp [htw 0], by simp [htw 1], by simp [htw 2],
    by rw [H.complexSymplecticForm_re, H.fundamentalFormJ_apply],
    by rw [H.complexSymplecticForm_im, H.fundamentalFormK_apply],
    by rw [H.fundamentalFormI_apply, H.fundamentalFormI_apply, hH.inner_structI],
    by rw [H.fundamentalFormJ_apply, H.fundamentalFormJ_apply, H.structJ_apply_structI,
      inner_neg_left, ← H.structI_apply_structJ, hH.inner_structI],
    ?_, H.complexSymplecticForm_structI_left u v⟩
  rw [H.fundamentalFormK_apply, H.fundamentalFormK_apply, H.structK_apply_structI]
  have h1 := hH.inner_structI (-(H.structK u)) v
  rwa [map_neg, H.structI_apply_structK, _root_.neg_neg, inner_neg_left] at h1

/-- Concrete 4D quaternionic hyperkähler witness on `PiLp 2 (fun _ : Fin 1 ↦ ℍ)` via
`TauCeti.leftQuatHypercomplex (Fin 1)`. -/
theorem leftQuatHypercomplex_fin1_symplecticTriple :
    ((TauCeti.leftQuatHypercomplex_isHyperhermitian (Fin 1)).twistorSymplecticForm
        (twistorAxis 0)).constSmooth.IsSymplectic ∧
      ((TauCeti.leftQuatHypercomplex_isHyperhermitian (Fin 1)).twistorSymplecticForm
        (twistorAxis 1)).constSmooth.IsSymplectic ∧
      ((TauCeti.leftQuatHypercomplex_isHyperhermitian (Fin 1)).twistorSymplecticForm
        (twistorAxis 2)).constSmooth.IsSymplectic :=
  let h := linearHyperhermitian_symplecticTriple_and_complexSymplecticForm
    (TauCeti.leftQuatHypercomplex_isHyperhermitian (Fin 1))
  ⟨h.1, h.2.1, h.2.2.1⟩

end QuaternionicHyperkahlerLink

/-- **Headline Theorem 3 (Holomorphic Symplectic Real/Imaginary Symplectic Pair and Hyperkähler
Link).** Bundles closedness, `J_X`-anti-invariance, the `J_X`-relation, the three-way symplectic
equivalence, and `U(1)` rotation invariance for `Re σ` and `Im σ`. -/
theorem holomorphicSymplectic_realImag_symplecticPair
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    (σ : ComplexManifold.HolomorphicTwoForm E X) (hσ : σ.1.1.IsClosed) :
    ((SmoothForm.mapCoeff Complex.reCLM σ.1.1).IsClosed ∧
      (SmoothForm.mapCoeff Complex.imCLM σ.1.1).IsClosed) ∧
    (∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.reCLM σ.1.1) x
          (ofComplexManifold E X x v) (ofComplexManifold E X x w) =
        -SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.reCLM σ.1.1) x v w ∧
      SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.imCLM σ.1.1) x
          (ofComplexManifold E X x v) (ofComplexManifold E X x w) =
        -SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.imCLM σ.1.1) x v w ∧
      SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.imCLM σ.1.1) x v w =
        -SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.reCLM σ.1.1) x v
          (ofComplexManifold E X x w) ∧
      SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.imCLM σ.1.1) x v w =
        -SmoothBundleForm.eval₂ (SmoothForm.mapCoeff Complex.reCLM σ.1.1) x
          (ofComplexManifold E X x v) w) ∧
    ((ComplexManifold.IsHolomorphicSymplectic σ ↔
        SmoothTwoForm.IsSymplectic (SmoothForm.mapCoeff Complex.reCLM σ.1.1) ∧
          SmoothTwoForm.IsSymplectic (SmoothForm.mapCoeff Complex.imCLM σ.1.1)) ∧
      (ComplexManifold.IsHolomorphicSymplectic σ ↔
        SmoothTwoForm.IsSymplectic (SmoothForm.mapCoeff Complex.reCLM σ.1.1)) ∧
      (ComplexManifold.IsHolomorphicSymplectic σ ↔
        SmoothTwoForm.IsSymplectic (SmoothForm.mapCoeff Complex.imCLM σ.1.1))) ∧
    (ComplexManifold.IsHolomorphicSymplectic σ → ∀ θ : ℝ,
      let c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      ComplexManifold.IsHolomorphicSymplectic (c • σ) ∧
        SmoothForm.mapCoeff Complex.reCLM (c • σ).1.1 =
          Real.cos θ • SmoothForm.mapCoeff Complex.reCLM σ.1.1 -
            Real.sin θ • SmoothForm.mapCoeff Complex.imCLM σ.1.1 ∧
        SmoothForm.mapCoeff Complex.imCLM (c • σ).1.1 =
          Real.sin θ • SmoothForm.mapCoeff Complex.reCLM σ.1.1 +
            Real.cos θ • SmoothForm.mapCoeff Complex.imCLM σ.1.1 ∧
        SmoothTwoForm.IsSymplectic (SmoothForm.mapCoeff Complex.reCLM (c • σ).1.1) ∧
        SmoothTwoForm.IsSymplectic (SmoothForm.mapCoeff Complex.imCLM (c • σ).1.1)) :=
  ⟨isClosed_mapCoeff_re_and_im σ hσ,
    fun x v w ↦ ⟨(mapCoeff_re_and_im_antiInvariant_J σ x v w).1,
      (mapCoeff_re_and_im_antiInvariant_J σ x v w).2,
      (mapCoeff_im_eval₂_eq_neg_re_apply_J σ x v w).1,
      (mapCoeff_im_eval₂_eq_neg_re_apply_J σ x v w).2⟩,
    isHolomorphicSymplectic_iff_re_im_isSymplectic σ hσ,
    fun hsym θ ↦ isHolomorphicSymplectic_phaseRotate hsym θ⟩

end HolomorphicSymplecticPair

end Geometry.FloerKodairaKahlerInterop
