/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P3.BLineSpace
public import PaperLib.Analysis.LocallyCompactQuantumGroups.FubiniTensor.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Topology.Algebra.Ring.Real
public import TauCeti.MeasureTheory.Integral.Prod
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Modulated LCA Group `b`-Line Hardy–Sobolev Spaces and Exact Mellin Diagram

This module formalizes **Theorem 9.2.1.5** for any Hausdorff locally compact `ℝ>0`-modulated
abelian topological group `G` admitting a continuous homomorphic section `τ : ℝ≥0ˣ →ₜ* G` of its
continuous modulus `|·|_G : G →ₜ* ℝ≥0ˣ` with compact kernel `G₁ = ker |·|_G`.

## Mathematical construction

1. **Positive-real carrier `ℝ≥0ˣ` and weighted Haar measure**: Using the canonical topological and
   measurable embedding `posRealVal : ℝ≥0ˣ → ℝ` (with image `Ioi 0`), we transfer the `b`-line
   Hardy–Sobolev measure `bLineSobolevMeasure b N` to a `SigmaFinite` measure
   `bLineSobolevMeasurePos b N` on `ℝ≥0ˣ` with canonical unitary isomorphism
   `bLinePosEquiv b N : Lp ℂ 2 (bLineSobolevMeasurePos b N) ≃ₗᵢ[ℂ] BLineSobolevL2 b N`.
2. **Modulated LCA group `W_b^{2N, 2}(G)`**: Given `M : ModulatedLCAGroup G`, the topological group
   splitting `M.splitting : G ≃ₜ* M.kernel × ℝ≥0ˣ` (from
   `ContinuousMulEquiv.kerProdOfRightInverse`) carries the product measure
   `(TauCeti.haarProb M.kernel).prod (bLineSobolevMeasurePos b N)` forward to the canonical
   weighted Haar measure `M.bLineMeasure b N` on `G`, which is proved independent of the choice of
   continuous homomorphic section `τ` (`bLineMeasure_eq_of_section`). Its `L²` space is
   `ModulatedBLineSobolevL2 M b N := Lp ℂ 2 (M.bLineMeasure b N)`.
3. **Theorem 9.2.1.5**: Via `Lp.compMeasurePreservingₗᵢEquiv` and `HilbertTensor.fubiniIsometry`,
   we construct the canonical isometric isomorphisms
   - `modulatedBLineTensorEquiv`:
     `W_b^{2N, 2}(G) ≃ₗᵢ[ℂ] L²(G₁, μ₁) ⊗̂_σ W_b^{2N, 2}(ℝ_{>0})`,
   - `modulatedBLineMellinEquiv`:
     `W_b^{2N, 2}(G) ≃ₗᵢ[ℂ] L²(G₁, μ₁) ⊗̂_σ L²(mellinVerticalMeasure)`,
   and establish the exact commutative diagram `(9.2.1.22)`
   `M_{[1/a, 1]} W_b^{2N, 2}(G) ↪ M_{(1/a, ∞)} W_b^{2N, 2}(G) ↠ M_{(1, ∞)} W_b^{2N, 2}(G)`,
   showing that the left inclusion is an isometric embedding with closed range, the right
   projection is surjective and open, `range (left) = ker (right)`, and the vertical Mellin arrows
   are isometric isomorphisms intertwining the horizontal operators.
4. **Concrete instantiations**: We instantiate `ModulatedLCAGroup` on `Circle × ℝ≥0ˣ`
   (nontrivial compact kernel `Circle`), on `ℝ≥0ˣ` itself, and on the idele class group
   `NumberField.IdeleClassGroup (𝓞 K) K` of any number field `K`.
-/

public section

open MeasureTheory Set Filter Complex Topology
open scoped ENNReal NNReal InnerProductSpace TensorProduct

namespace MeasureTheory

/-! ### Positive-real group `ℝ≥0ˣ` and transport of `bLineSobolevMeasure` -/

section PositiveRealUnits

/-- Real coercion `ℝ≥0ˣ → ℝ` mapping the positive-real multiplicative group onto `Ioi (0 : ℝ)`. -/
def posRealVal (t : ℝ≥0ˣ) : ℝ := ((t : ℝ≥0) : ℝ)

/-- Every element of `ℝ≥0ˣ` has strictly positive real value. -/
theorem posRealVal_pos (t : ℝ≥0ˣ) : 0 < posRealVal t :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)

/-- `posRealVal` is multiplicative. -/
@[simp]
theorem posRealVal_mul (s t : ℝ≥0ˣ) : posRealVal (s * t) = posRealVal s * posRealVal t := by
  simp [posRealVal]

/-- `posRealVal 1 = 1`. -/
@[simp]
theorem posRealVal_one : posRealVal 1 = 1 := by simp [posRealVal]

/-- `posRealVal t⁻¹ = (posRealVal t)⁻¹`. -/
@[simp]
theorem posRealVal_inv (t : ℝ≥0ˣ) : posRealVal t⁻¹ = (posRealVal t)⁻¹ := by
  simp [posRealVal]

/-- Inverse map from `ℝ` to `ℝ≥0ˣ`, sending `t > 0` to `Units.mk0 ⟨t, t.le⟩` and `t ≤ 0` to `1`. -/
noncomputable def posRealOfReal (t : ℝ) : ℝ≥0ˣ :=
  if h : 0 < t then Units.mk0 ⟨t, h.le⟩ (by intro h0; exact h.ne' (congrArg Subtype.val h0))
  else 1

/-- Left inverse identity `posRealOfReal (posRealVal t) = t` for all `t : ℝ≥0ˣ`. -/
@[simp]
theorem posRealOfReal_posRealVal (t : ℝ≥0ˣ) : posRealOfReal (posRealVal t) = t := by
  have hpos : 0 < posRealVal t := posRealVal_pos t
  rw [posRealOfReal, dite_eq_left hpos]
  ext
  rfl

/-- Right inverse identity `posRealVal (posRealOfReal t) = t` for all `t > 0`. -/
@[simp]
theorem posRealVal_posRealOfReal {t : ℝ} (ht : 0 < t) : posRealVal (posRealOfReal t) = t := by
  rw [posRealOfReal, dite_eq_left ht]
  rfl

/-- `posRealVal : ℝ≥0ˣ → ℝ` is continuous. -/
theorem continuous_posRealVal : Continuous posRealVal :=
  NNReal.continuous_coe.comp Units.continuous_val

/-- `posRealVal : ℝ≥0ˣ → ℝ` is a topological embedding. -/
theorem isEmbedding_posRealVal : Topology.IsEmbedding posRealVal :=
  Topology.IsEmbedding.subtypeVal.comp (Units.isEmbedding_val₀ (G₀ := ℝ≥0))

/-- `ℝ≥0ˣ` is second-countable as a topological subspace of `ℝ`. -/
instance instSecondCountableTopologyNNRealUnits : SecondCountableTopology ℝ≥0ˣ :=
  isEmbedding_posRealVal.secondCountableTopology

/-- `posRealVal : ℝ≥0ˣ → ℝ` is a `MeasurableEmbedding`. -/
theorem measurableEmbedding_posRealVal : MeasurableEmbedding posRealVal := by
  have hval : MeasurableEmbedding (Units.val : ℝ≥0ˣ → ℝ≥0) := by
    refine ⟨Units.val_injective, measurable_iff_comap_le.mpr le_rfl, fun u hu ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := hu
    have hrange : Set.range (Units.val : ℝ≥0ˣ → ℝ≥0) = {x : ℝ≥0 | x ≠ 0} := by
      ext x
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.ne_zero, fun hx ↦ ⟨Units.mk0 x hx, rfl⟩⟩
    rw [Set.image_preimage_eq_inter_range, hrange]
    exact hv.inter (measurableSet_singleton (0 : ℝ≥0)).compl
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ici).comp hval

/-- The `MeasurableSpace` on `ℝ≥0ˣ` coincides with its Borel σ-algebra. -/
instance instBorelSpaceNNRealUnits : BorelSpace ℝ≥0ˣ :=
  measurableEmbedding_posRealVal.borelSpace isEmbedding_posRealVal.isInducing

/-- `posRealOfReal : ℝ → ℝ≥0ˣ` is measurable. -/
theorem measurable_posRealOfReal : Measurable posRealOfReal := by
  refine measurableEmbedding_posRealVal.measurable_comp_iff.mp ?_
  have hfn : posRealVal ∘ posRealOfReal = fun t : ℝ ↦ if 0 < t then t else 1 := by
    ext t
    by_cases ht : 0 < t
    · simp [Function.comp_apply, posRealVal_posRealOfReal ht, ht]
    · simp only [Function.comp_apply, posRealOfReal, dite_eq_right ht, posRealVal_one,
        ite_eq_right ht]
  rw [hfn]
  exact Measurable.ite measurableSet_Ioi measurable_id measurable_const

/-- `bLineSobolevMeasurePos b N` is the `b`-line Hardy–Sobolev weighted Haar measure on `ℝ≥0ˣ`,
defined as the pushforward of `bLineSobolevMeasure b N` along `posRealOfReal`. -/
noncomputable def bLineSobolevMeasurePos (b : ℝ) (N : ℕ) : Measure ℝ≥0ˣ :=
  Measure.map posRealOfReal (bLineSobolevMeasure b N)

/-- `posRealOfReal` is measure-preserving from `bLineSobolevMeasure b N` to
`bLineSobolevMeasurePos b N`. -/
theorem measurePreserving_posRealOfReal (b : ℝ) (N : ℕ) :
    MeasurePreserving posRealOfReal (bLineSobolevMeasure b N) (bLineSobolevMeasurePos b N) :=
  ⟨measurable_posRealOfReal, rfl⟩

/-- `posRealVal` is measure-preserving from `bLineSobolevMeasurePos b N` to
`bLineSobolevMeasure b N`. -/
theorem measurePreserving_posRealVal (b : ℝ) (N : ℕ) :
    MeasurePreserving posRealVal (bLineSobolevMeasurePos b N) (bLineSobolevMeasure b N) := by
  refine ⟨continuous_posRealVal.measurable, ?_⟩
  rw [bLineSobolevMeasurePos, Measure.map_map continuous_posRealVal.measurable
    measurable_posRealOfReal]
  have hae : posRealVal ∘ posRealOfReal =ᵐ[bLineSobolevMeasure b N] id := by
    rw [Filter.EventuallyEq, ae_bLineSobolevMeasure_iff]
    exact TauCeti.ae_pos_multHaar.mono fun t ht ↦ posRealVal_posRealOfReal ht
  rw [Measure.map_congr hae, Measure.map_id]

/-- `bLineSobolevMeasurePos b N` is `SigmaFinite`. -/
instance instSigmaFiniteBLineSobolevMeasurePos (b : ℝ) (N : ℕ) :
    SigmaFinite (bLineSobolevMeasurePos b N) :=
  SigmaFinite.of_map (bLineSobolevMeasurePos b N) continuous_posRealVal.measurable.aemeasurable
    (by rw [(measurePreserving_posRealVal b N).map_eq]; infer_instance)

/-- Canonical unitary isomorphism `Lp ℂ 2 (bLineSobolevMeasurePos b N) ≃ₗᵢ[ℂ] BLineSobolevL2 b N`
identifying the `ℝ≥0ˣ`-carrier and `ℝ`-carrier realizations of `W_b^{2N, 2}(ℝ>0)`. -/
noncomputable def bLinePosEquiv (b : ℝ) (N : ℕ) :
    Lp ℂ 2 (bLineSobolevMeasurePos b N) ≃ₗᵢ[ℂ] BLineSobolevL2 b N :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_posRealOfReal b N)
    (measurePreserving_posRealVal b N)
    (Eventually.of_forall posRealOfReal_posRealVal)

/-- Almost-everywhere evaluation of `bLinePosEquiv b N`. -/
theorem coeFn_bLinePosEquiv (b : ℝ) (N : ℕ) (f : Lp ℂ 2 (bLineSobolevMeasurePos b N)) :
    (bLinePosEquiv b N f : ℝ → ℂ) =ᵐ[bLineSobolevMeasure b N] fun t ↦ f (posRealOfReal t) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_posRealOfReal b N)
    (measurePreserving_posRealVal b N) (Eventually.of_forall posRealOfReal_posRealVal) f

/-- Almost-everywhere evaluation of `(bLinePosEquiv b N).symm`. -/
theorem coeFn_bLinePosEquiv_symm (b : ℝ) (N : ℕ) (φ : BLineSobolevL2 b N) :
    ((bLinePosEquiv b N).symm φ : ℝ≥0ˣ → ℂ) =ᵐ[bLineSobolevMeasurePos b N]
      fun t ↦ φ (posRealVal t) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ (measurePreserving_posRealOfReal b N)
    (measurePreserving_posRealVal b N) (Eventually.of_forall posRealOfReal_posRealVal) φ

end PositiveRealUnits

/-! ### `ℝ>0`-modulated locally compact abelian groups -/

section ModulatedLCAGroup

/-- A Hausdorff locally compact `ℝ>0`-modulated abelian group `G`: a commutative locally compact
Hausdorff topological group equipped with a continuous modulus homomorphism
`modulus : G →ₜ* ℝ≥0ˣ`, a continuous homomorphic section `sectionHom : ℝ≥0ˣ →ₜ* G` right-inverse
to `modulus`, and compact kernel `G₁ = ker modulus`. -/
structure ModulatedLCAGroup (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] where
  /-- The continuous modulus homomorphism `|·|_G : G →ₜ* ℝ≥0ˣ`. -/
  modulus : G →ₜ* ℝ≥0ˣ
  /-- A continuous homomorphic section `τ : ℝ≥0ˣ →ₜ* G` of `modulus`. -/
  sectionHom : ℝ≥0ˣ →ₜ* G
  /-- Right-inverse identity `|τ(t)|_G = t` for all `t : ℝ≥0ˣ`. -/
  modulus_sectionHom : ∀ t : ℝ≥0ˣ, modulus (sectionHom t) = t
  /-- Compactness of the modulus-one kernel `G₁ = ker |·|_G`. -/
  compactKernel : CompactSpace modulus.ker

namespace ModulatedLCAGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] (M : ModulatedLCAGroup G)

/-- The compact modulus-one kernel `G₁ = ker |·|_G` of a modulated LCA group `G`. -/
abbrev kernel : Subgroup G := M.modulus.ker

instance instCompactSpaceKernel : CompactSpace M.kernel := M.compactKernel

/-- Surjectivity of `M.modulus : G →ₜ* ℝ≥0ˣ`. -/
theorem modulus_surjective : Function.Surjective M.modulus :=
  Function.RightInverse.surjective M.modulus_sectionHom

/-- Real-valued modulus `|g|_G ∈ (0, ∞)` of `g : G`. -/
def realModulus (g : G) : ℝ := posRealVal (M.modulus g)

/-- Positivity of `M.realModulus g`. -/
theorem realModulus_pos (g : G) : 0 < M.realModulus g :=
  posRealVal_pos (M.modulus g)

/-- Continuity of `M.realModulus : G → ℝ`. -/
theorem continuous_realModulus : Continuous M.realModulus :=
  continuous_posRealVal.comp M.modulus.continuous

/-- Multiplicativity of `M.realModulus`. -/
@[simp]
theorem realModulus_mul (x y : G) : M.realModulus (x * y) = M.realModulus x * M.realModulus y := by
  simp [realModulus, map_mul]

/-- The canonical topological group splitting `G ≃ₜ* G₁ × ℝ≥0ˣ` determined by `M.sectionHom`. -/
def splitting : G ≃ₜ* M.kernel × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.modulus M.sectionHom M.modulus_sectionHom
    (fun _ ↦ MonoidHom.mem_ker)

/-- The kernel component of `M.splitting x` is `x * (τ |x|_G)⁻¹`. -/
@[simp]
theorem coe_splitting_fst (x : G) :
    ((M.splitting x).1 : G) = x * (M.sectionHom (M.modulus x))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst M.modulus M.sectionHom
    M.modulus_sectionHom (fun _ ↦ MonoidHom.mem_ker) x

/-- The positive-real component of `M.splitting x` is `|x|_G`. -/
@[simp]
theorem splitting_snd (x : G) : (M.splitting x).2 = M.modulus x :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd M.modulus M.sectionHom
    M.modulus_sectionHom (fun _ ↦ MonoidHom.mem_ker) x

/-- The inverse of `M.splitting` multiplies a kernel element by the section value. -/
@[simp]
theorem splitting_symm_apply (p : M.kernel × ℝ≥0ˣ) :
    M.splitting.symm p = (p.1 : G) * M.sectionHom p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply M.modulus M.sectionHom
    M.modulus_sectionHom (fun _ ↦ MonoidHom.mem_ker) p

/-- Splitting determined by any alternative continuous homomorphic section `τ' : ℝ≥0ˣ →ₜ* G`
of `M.modulus`. -/
def splittingOf (τ' : ℝ≥0ˣ →ₜ* G) (hτ' : ∀ t : ℝ≥0ˣ, M.modulus (τ' t) = t) :
    G ≃ₜ* M.kernel × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.modulus τ' hτ' (fun _ ↦ MonoidHom.mem_ker)

/-- The inverse of `M.splittingOf τ' hτ'` multiplies a kernel element by `τ' t`. -/
@[simp]
theorem splittingOf_symm_apply (τ' : ℝ≥0ˣ →ₜ* G) (hτ' : ∀ t : ℝ≥0ˣ, M.modulus (τ' t) = t)
    (p : M.kernel × ℝ≥0ˣ) :
    (M.splittingOf τ' hτ').symm p = (p.1 : G) * τ' p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply M.modulus τ' hτ'
    (fun _ ↦ MonoidHom.mem_ker) p

section MeasureStructure

variable [MeasurableSpace G] [BorelSpace G]

/-- The Haar probability measure `μ₁` on the compact kernel `G₁ = M.kernel`. -/
noncomputable abbrev kernelHaar : Measure M.kernel := TauCeti.haarProb M.kernel

/-- The `b`-line Hardy–Sobolev weighted Haar measure on `G`, transporting
`μ₁ ⊗ (w_{b, 2N}(t) dt/t)` along the homeomorphism `M.splitting.symm : G₁ × ℝ≥0ˣ ≃ₜ* G`. -/
noncomputable def bLineMeasure (b : ℝ) (N : ℕ) : Measure G :=
  Measure.map M.splitting.symm ((M.kernelHaar).prod (bLineSobolevMeasurePos b N))

/-- `M.splitting.symm` is measure-preserving from `μ₁.prod (bLineSobolevMeasurePos b N)` to
`M.bLineMeasure b N`. -/
theorem measurePreserving_splitting_symm (b : ℝ) (N : ℕ) :
    MeasurePreserving M.splitting.symm
      ((M.kernelHaar).prod (bLineSobolevMeasurePos b N)) (M.bLineMeasure b N) :=
  ⟨M.splitting.symm.continuous.measurable, rfl⟩

/-- `M.splitting` is measure-preserving from `M.bLineMeasure b N` to
`μ₁.prod (bLineSobolevMeasurePos b N)`. -/
theorem measurePreserving_splitting (b : ℝ) (N : ℕ) :
    MeasurePreserving M.splitting
      (M.bLineMeasure b N) ((M.kernelHaar).prod (bLineSobolevMeasurePos b N)) := by
  have hm1 : Measurable (M.splitting : G → M.kernel × ℝ≥0ˣ) := M.splitting.continuous.measurable
  have hm2 : Measurable (M.splitting.symm : M.kernel × ℝ≥0ˣ → G) :=
    M.splitting.symm.continuous.measurable
  refine ⟨hm1, ?_⟩
  rw [bLineMeasure, Measure.map_map hm1 hm2]
  have hcomp : (M.splitting : G → M.kernel × ℝ≥0ˣ) ∘ M.splitting.symm = id :=
    funext M.splitting.apply_symm_apply
  rw [hcomp, Measure.map_id]

/-- `M.bLineMeasure b N` is `SigmaFinite`. -/
instance instSigmaFiniteBLineMeasure (b : ℝ) (N : ℕ) : SigmaFinite (M.bLineMeasure b N) :=
  SigmaFinite.of_map (M.bLineMeasure b N) (M.measurePreserving_splitting b N).aemeasurable
    (by rw [(M.measurePreserving_splitting b N).map_eq]; infer_instance)

/-- **Section independence of `M.bLineMeasure b N`**: replacing `M.sectionHom` by any other
continuous homomorphic section `τ'` of `M.modulus` produces the exact same weighted Haar measure
on `G`, because changing sections shifts the `M.kernel` coordinate by a translation depending only
on `t : ℝ≥0ˣ`, which leaves `TauCeti.haarProb M.kernel` invariant. -/
theorem bLineMeasure_eq_of_section (b : ℝ) (N : ℕ) (τ' : ℝ≥0ˣ →ₜ* G)
    (hτ' : ∀ t : ℝ≥0ˣ, M.modulus (τ' t) = t) :
    Measure.map (M.splittingOf τ' hτ').symm ((M.kernelHaar).prod (bLineSobolevMeasurePos b N)) =
      M.bLineMeasure b N := by
  let shift : ℝ≥0ˣ → M.kernel := fun t ↦
    ⟨τ' t * (M.sectionHom t)⁻¹, by
      change M.modulus (τ' t * (M.sectionHom t)⁻¹) = 1
      rw [map_mul, map_inv, hτ' t, M.modulus_sectionHom t, mul_inv_cancel]⟩
  have hshift_cont : Continuous shift :=
    (τ'.continuous.mul M.sectionHom.continuous.inv).subtype_mk _
  let shear : M.kernel × ℝ≥0ˣ → M.kernel × ℝ≥0ˣ := fun p ↦ (p.1 * shift p.2, p.2)
  have hshear_cont : Continuous shear :=
    (continuous_fst.mul (hshift_cont.comp continuous_snd)).prodMk continuous_snd
  have hfactor :
      (M.splittingOf τ' hτ').symm = (M.splitting.symm : M.kernel × ℝ≥0ˣ → G) ∘ shear := by
    ext ⟨g, t⟩
    simp only [Function.comp_apply, splittingOf_symm_apply, splitting_symm_apply, shear, shift,
      Subgroup.coe_mul]
    rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
  have hshear_mp : MeasurePreserving shear
      ((M.kernelHaar).prod (bLineSobolevMeasurePos b N))
      ((M.kernelHaar).prod (bLineSobolevMeasurePos b N)) := by
    refine ⟨hshear_cont.measurable, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply hshear_cont.measurable (hs.prod ht),
      Measure.prod_apply_symm (hshear_cont.measurable (hs.prod ht))]
    have hslice : ∀ r : ℝ≥0ˣ,
        M.kernelHaar ((fun g : M.kernel ↦ (g, r)) ⁻¹' (shear ⁻¹' (s ×ˢ t))) =
          t.indicator (fun _ ↦ M.kernelHaar s) r := by
      intro r
      by_cases hr : r ∈ t
      · rw [Set.indicator_of_mem hr]
        have hpre :
            ((fun g : M.kernel ↦ (g, r)) ⁻¹' (shear ⁻¹' (s ×ˢ t))) = (· * shift r) ⁻¹' s := by
          ext g; simp [shear, hr]
        rw [hpre, measure_preimage_mul_right]
      · rw [Set.indicator_of_notMem hr]
        have hpre : ((fun g : M.kernel ↦ (g, r)) ⁻¹' (shear ⁻¹' (s ×ˢ t))) = ∅ := by
          ext g; simp [shear, hr]
        rw [hpre, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator ht, setLIntegral_const]
  have hm_symm : Measurable (M.splitting.symm : M.kernel × ℝ≥0ˣ → G) :=
    M.splitting.symm.continuous.measurable
  rw [bLineMeasure, hfactor, ← Measure.map_map hm_symm hshear_cont.measurable, hshear_mp.map_eq]

/-- Measure-preserving property of `M.splittingOf τ' hτ'` for any continuous homomorphic section
`τ'` of `M.modulus`. -/
theorem measurePreserving_splittingOf_symm (b : ℝ) (N : ℕ) (τ' : ℝ≥0ˣ →ₜ* G)
    (hτ' : ∀ t : ℝ≥0ˣ, M.modulus (τ' t) = t) :
    MeasurePreserving (M.splittingOf τ' hτ').symm
      ((M.kernelHaar).prod (bLineSobolevMeasurePos b N)) (M.bLineMeasure b N) :=
  ⟨(M.splittingOf τ' hτ').symm.continuous.measurable, M.bLineMeasure_eq_of_section b N τ' hτ'⟩

end MeasureStructure

end ModulatedLCAGroup

end ModulatedLCAGroup

/-! ### Theorem 9.2.1.5: Tensor Factorization, Mellin Isometry, and Exact Diagram `(9.2.1.22)` -/

section Theorem9215

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The `b`-line Hardy–Sobolev Hilbert space `W_b^{2N, 2}(G)` of a modulated LCA group `G`,
defined as `Lp ℂ 2 (M.bLineMeasure b N)`. -/
abbrev ModulatedBLineSobolevL2 (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) : Type _ :=
  Lp ℂ 2 (M.bLineMeasure b N)

/-- The spectral Hilbert tensor product `L²(G₁, μ₁) ⊗̂_σ L²(mellinVerticalMeasure)` representing
`L²(G₁, μ₁) ⊗̂_σ HS_b^{2N, 2}(ℂ)` under the isometric Mellin transform. -/
abbrev ModulatedBLineSpectral (M : ModulatedLCAGroup G) : Type _ :=
  HilbertTensor ℂ (Lp ℂ 2 M.kernelHaar) (Lp ℂ 2 mellinVerticalMeasure)

/-- **Theorem 9.2.1.5 (1) — Hilbert tensor product factorization**:
canonical unitary isomorphism
`W_b^{2N, 2}(G) ≃ₗᵢ[ℂ] L²(G₁, μ₁) ⊗̂_σ W_b^{2N, 2}(ℝ>0)`. -/
noncomputable def modulatedBLineTensorEquiv (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) :
    ModulatedBLineSobolevL2 M b N ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (Lp ℂ 2 M.kernelHaar) (BLineSobolevL2 b N) :=
  ((Lp.compMeasurePreservingₗᵢEquiv ℂ
      (M.measurePreserving_splitting_symm b N)
      (M.measurePreserving_splitting b N)
      (Eventually.of_forall M.splitting.symm_apply_apply)).trans
    (HilbertTensor.fubiniIsometry ℂ M.kernelHaar (bLineSobolevMeasurePos b N)).symm).trans
    (HilbertTensor.congrIsometry (.refl ℂ _) (bLinePosEquiv b N))

/-- **Theorem 9.2.1.5 (2) — Isometric Mellin transform on `W_b^{2N, 2}(G)`**:
canonical unitary isomorphism
`M : W_b^{2N, 2}(G) ≃ₗᵢ[ℂ] L²(G₁, μ₁) ⊗̂_σ HS_b^{2N, 2}(ℂ)`. -/
noncomputable def modulatedBLineMellinEquiv (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) :
    ModulatedBLineSobolevL2 M b N ≃ₗᵢ[ℂ] ModulatedBLineSpectral M :=
  (modulatedBLineTensorEquiv M b N).trans
    (HilbertTensor.congrIsometry (.refl ℂ _) (bLineSobolevMellinEquiv b N))

/-- Action of `modulatedBLineTensorEquiv` on a product function pulled back along `M.splitting`. -/
theorem modulatedBLineTensorEquiv_comp_prodMul (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    (f : Lp ℂ 2 M.kernelHaar) (u : BLineSobolevL2 b N) :
    modulatedBLineTensorEquiv M b N
      (Lp.compMeasurePreserving M.splitting (M.measurePreserving_splitting b N)
        (Lp.prodMul f ((bLinePosEquiv b N).symm u))) =
      HilbertTensor.tmul ℂ f u := by
  have h1 :
      Lp.compMeasurePreservingₗᵢEquiv ℂ (M.measurePreserving_splitting_symm b N)
          (M.measurePreserving_splitting b N)
          (Eventually.of_forall M.splitting.symm_apply_apply)
        (Lp.compMeasurePreserving M.splitting (M.measurePreserving_splitting b N)
          (Lp.prodMul f ((bLinePosEquiv b N).symm u))) =
        Lp.prodMul f ((bLinePosEquiv b N).symm u) := by
    rw [← Lp.compMeasurePreservingₗᵢEquiv_symm_apply ℂ (M.measurePreserving_splitting_symm b N)
      (M.measurePreserving_splitting b N) (Eventually.of_forall M.splitting.symm_apply_apply)]
    exact LinearIsometryEquiv.apply_symm_apply _ _
  have h2 :
      (HilbertTensor.fubiniIsometry ℂ M.kernelHaar (bLineSobolevMeasurePos b N)).symm
        (Lp.prodMul f ((bLinePosEquiv b N).symm u)) =
      HilbertTensor.tmul ℂ f ((bLinePosEquiv b N).symm u) := by
    apply (HilbertTensor.fubiniIsometry ℂ M.kernelHaar (bLineSobolevMeasurePos b N)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, HilbertTensor.fubiniIsometry_tmul]
  simp only [modulatedBLineTensorEquiv, LinearIsometryEquiv.trans_apply, h1, h2,
    HilbertTensor.congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq,
    LinearIsometryEquiv.apply_symm_apply]

/-- Evaluation formula for `modulatedBLineTensorEquiv` in terms of `Lp.compMeasurePreserving`,
`HilbertTensor.fubiniIsometry`, and `bLinePosEquiv`. -/
theorem modulatedBLineTensorEquiv_apply (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    (φ : ModulatedBLineSobolevL2 M b N) :
    modulatedBLineTensorEquiv M b N φ =
      HilbertTensor.congrIsometry (.refl ℂ _) (bLinePosEquiv b N)
        ((HilbertTensor.fubiniIsometry ℂ M.kernelHaar (bLineSobolevMeasurePos b N)).symm
          (Lp.compMeasurePreserving M.splitting.symm
            (M.measurePreserving_splitting_symm b N) φ)) := by
  simp only [modulatedBLineTensorEquiv, LinearIsometryEquiv.trans_apply]
  congr 2
  exact Lp.compMeasurePreservingₗᵢEquiv_apply ℂ (M.measurePreserving_splitting_symm b N)
    (M.measurePreserving_splitting b N) (Eventually.of_forall M.splitting.symm_apply_apply) φ

/-- Evaluation of `(modulatedBLineTensorEquiv M b N).symm` on an elementary tensor `f ⊗ u`
gives almost-everywhere `x ↦ f (M.splitting x).1 * u (M.realModulus x)`. -/
theorem coeFn_modulatedBLineTensorEquiv_symm_tmul (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    (f : Lp ℂ 2 M.kernelHaar) (u : BLineSobolevL2 b N) :
    ((modulatedBLineTensorEquiv M b N).symm (HilbertTensor.tmul ℂ f u) : G → ℂ)
      =ᵐ[M.bLineMeasure b N]
      fun x : G ↦ f (M.splitting x).1 * u (M.realModulus x) := by
  have h1 : (modulatedBLineTensorEquiv M b N).symm (HilbertTensor.tmul ℂ f u) =
      Lp.compMeasurePreserving M.splitting (M.measurePreserving_splitting b N)
        (Lp.prodMul f ((bLinePosEquiv b N).symm u)) := by
    apply (modulatedBLineTensorEquiv M b N).injective
    rw [LinearIsometryEquiv.apply_symm_apply, modulatedBLineTensorEquiv_comp_prodMul]
  rw [h1]
  have hcomp := Lp.coeFn_compMeasurePreserving
    (Lp.prodMul f ((bLinePosEquiv b N).symm u)) (M.measurePreserving_splitting b N)
  have hprod := (M.measurePreserving_splitting b N).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_prodMul f ((bLinePosEquiv b N).symm u))
  have hu_snd :
      ∀ᵐ p : M.kernel × ℝ≥0ˣ ∂(M.kernelHaar).prod (bLineSobolevMeasurePos b N),
        ((bLinePosEquiv b N).symm u) p.2 = u (posRealVal p.2) :=
    TauCeti.ae_of_ae_snd (α := M.kernel) (μ := M.kernelHaar)
      (p := fun t : ℝ≥0ˣ ↦ ((bLinePosEquiv b N).symm u) t = u (posRealVal t))
      (coeFn_bLinePosEquiv_symm b N u)
  have hu := (M.measurePreserving_splitting b N).quasiMeasurePreserving.ae_eq_comp hu_snd
  filter_upwards [hcomp, hprod, hu] with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx1 hx2 hx3
  rw [hx1, hx2, hx3, M.splitting_snd]
  rfl

/-- Indicator multiplication operator on `W_b^{2N, 2}(G)` for a measurable modulus region `S ⊆ ℝ`:
multiplies `φ` by `1_{M.realModulus ⁻¹' S}`. -/
noncomputable def modulatedIndicatorCLM (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    ModulatedBLineSobolevL2 M b N →L[ℂ] ModulatedBLineSobolevL2 M b N :=
  (modulatedBLineTensorEquiv M b N).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (HilbertTensor.mapL (ContinuousLinearMap.id ℂ _) (bLineIndicatorCLM b N hS)) ∘L
    (modulatedBLineTensorEquiv M b N).toLinearIsometry.toContinuousLinearMap

/-- `modulatedIndicatorCLM` is idempotent. -/
theorem modulatedIndicatorCLM_idem (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {S : Set ℝ} (hS : MeasurableSet S) (φ : ModulatedBLineSobolevL2 M b N) :
    modulatedIndicatorCLM M b N hS (modulatedIndicatorCLM M b N hS φ) =
      modulatedIndicatorCLM M b N hS φ := by
  have hmap : HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
        (bLineIndicatorCLM b N hS) ∘L
      HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
        (bLineIndicatorCLM b N hS) =
      HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
        (bLineIndicatorCLM b N hS) := by
    rw [← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp]
    congr 1
    exact ContinuousLinearMap.ext (bLineIndicatorCLM_idem b N hS)
  simp only [modulatedIndicatorCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]
  have := DFunLike.congr_fun hmap (modulatedBLineTensorEquiv M b N φ)
  simpa [ContinuousLinearMap.comp_apply] using
    congrArg (modulatedBLineTensorEquiv M b N).symm this

/-- Almost-everywhere evaluation of `modulatedIndicatorCLM` on `G`: it multiplies `φ x` by the
indicator `(M.realModulus ⁻¹' S).indicator`. -/
theorem coeFn_modulatedIndicatorCLM (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {S : Set ℝ} (hS : MeasurableSet S) (φ : ModulatedBLineSobolevL2 M b N) :
    (modulatedIndicatorCLM M b N hS φ : G → ℂ) =ᵐ[M.bLineMeasure b N]
      (M.realModulus ⁻¹' S).indicator (φ : G → ℂ) := by
  have hpreS : MeasurableSet (M.realModulus ⁻¹' S) := M.continuous_realModulus.measurable hS
  let indOp : ModulatedBLineSobolevL2 M b N →L[ℂ] ModulatedBLineSobolevL2 M b N :=
    LinearMap.mkContinuous
      { toFun := fun ψ ↦ ((Lp.memLp ψ).indicator hpreS.nullMeasurableSet).toLp _
        map_add' := fun ψ₁ ψ₂ ↦ by
          refine Lp.ext ?_
          filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (ψ₁ + ψ₂)).indicator hpreS.nullMeasurableSet),
            Lp.coeFn_add (((Lp.memLp ψ₁).indicator hpreS.nullMeasurableSet).toLp _)
              (((Lp.memLp ψ₂).indicator hpreS.nullMeasurableSet).toLp _),
            MemLp.coeFn_toLp ((Lp.memLp ψ₁).indicator hpreS.nullMeasurableSet),
            MemLp.coeFn_toLp ((Lp.memLp ψ₂).indicator hpreS.nullMeasurableSet),
            Lp.coeFn_add ψ₁ ψ₂] with x h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4]
          by_cases hx : x ∈ M.realModulus ⁻¹' S
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h5,
              Pi.add_apply]
          · simp [hx]
        map_smul' := fun c ψ ↦ by
          refine Lp.ext ?_
          filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • ψ)).indicator hpreS.nullMeasurableSet),
            Lp.coeFn_smul c (((Lp.memLp ψ).indicator hpreS.nullMeasurableSet).toLp _),
            MemLp.coeFn_toLp ((Lp.memLp ψ).indicator hpreS.nullMeasurableSet),
            Lp.coeFn_smul c ψ] with x h1 h2 h3 h4
          simp only [RingHom.id_apply]
          rw [h1, h2, Pi.smul_apply, h3]
          by_cases hx : x ∈ M.realModulus ⁻¹' S <;> simp [hx, h4] }
      1 fun ψ ↦ by
        change ‖((Lp.memLp ψ).indicator hpreS.nullMeasurableSet).toLp _‖ ≤ 1 * ‖ψ‖
        rw [one_mul, Lp.norm_def, Lp.norm_def,
          eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp ψ).indicator hpreS.nullMeasurableSet))]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top ψ) ?_
        exact eLpNorm_mono_ae ((Lp.aestronglyMeasurable ψ).indicator hpreS)
          (ae_of_all _ fun x ↦ by by_cases hx : x ∈ M.realModulus ⁻¹' S <;> simp [hx])
  have hindOp_coe : ∀ ψ : ModulatedBLineSobolevL2 M b N,
      (indOp ψ : G → ℂ) =ᵐ[M.bLineMeasure b N] (M.realModulus ⁻¹' S).indicator (ψ : G → ℂ) :=
    fun ψ ↦ MemLp.coeFn_toLp ((Lp.memLp ψ).indicator hpreS.nullMeasurableSet)
  have heq : modulatedIndicatorCLM M b N hS = indOp := by
    have hconj : (modulatedBLineTensorEquiv M b N).toLinearIsometry.toContinuousLinearMap ∘L
        modulatedIndicatorCLM M b N hS ∘L
        (modulatedBLineTensorEquiv M b N).symm.toLinearIsometry.toContinuousLinearMap =
        (modulatedBLineTensorEquiv M b N).toLinearIsometry.toContinuousLinearMap ∘L
        indOp ∘L
        (modulatedBLineTensorEquiv M b N).symm.toLinearIsometry.toContinuousLinearMap := by
      refine HilbertTensor.hom_ext fun f u ↦ ?_
      apply (modulatedBLineTensorEquiv M b N).symm.injective
      simp only [modulatedIndicatorCLM, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply,
        HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply]
      refine Lp.ext ?_
      have h1 := coeFn_modulatedBLineTensorEquiv_symm_tmul M b N f (bLineIndicatorCLM b N hS u)
      have h2 := coeFn_modulatedBLineTensorEquiv_symm_tmul M b N f u
      have h3 := hindOp_coe ((modulatedBLineTensorEquiv M b N).symm (HilbertTensor.tmul ℂ f u))
      have hu : ∀ᵐ x ∂M.bLineMeasure b N,
          (bLineIndicatorCLM b N hS u) (M.realModulus x) =
            S.indicator (u : ℝ → ℂ) (M.realModulus x) := by
        have h1mp := M.measurePreserving_splitting b N
        have h2mp : MeasurePreserving Prod.snd
            ((M.kernelHaar).prod (bLineSobolevMeasurePos b N)) (bLineSobolevMeasurePos b N) :=
          ⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
        have hmp : MeasurePreserving M.realModulus (M.bLineMeasure b N)
            (bLineSobolevMeasure b N) := by
          have hfn : M.realModulus = posRealVal ∘ Prod.snd ∘ M.splitting := by
            ext x
            simp [ModulatedLCAGroup.realModulus]
          rw [hfn]
          exact (measurePreserving_posRealVal b N).comp (h2mp.comp h1mp)
        exact hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_bLineIndicatorCLM b N hS u)
      filter_upwards [h1, h2, h3, hu] with x hx1 hx2 hx3 hxu
      rw [hx1, hx3, hxu]
      by_cases hx : M.realModulus x ∈ S
      · simp [Set.mem_preimage, hx, hx2]
      · simp [Set.mem_preimage, hx]
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    have := DFunLike.congr_fun hconj (modulatedBLineTensorEquiv M b N ψ)
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply] at this
    exact (modulatedBLineTensorEquiv M b N).injective this
  rw [heq]
  exact hindOp_coe φ

/-- Multiplication by `1_{[1/a, 1]}(|g|_G)` on `W_b^{2N, 2}(G)`. -/
noncomputable def modulatedCompactCutoffCLM (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) (a : ℝ) :
    ModulatedBLineSobolevL2 M b N →L[ℂ] ModulatedBLineSobolevL2 M b N :=
  (modulatedBLineTensorEquiv M b N).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (HilbertTensor.mapL (ContinuousLinearMap.id ℂ _) (bLineCompactCutoffCLM b N a)) ∘L
    (modulatedBLineTensorEquiv M b N).toLinearIsometry.toContinuousLinearMap

/-- Multiplication by `1_{(1/a, ∞)}(|g|_G)` on `W_b^{2N, 2}(G)`. -/
noncomputable def modulatedUpperCutoffCLM (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) (a : ℝ) :
    ModulatedBLineSobolevL2 M b N →L[ℂ] ModulatedBLineSobolevL2 M b N :=
  (modulatedBLineTensorEquiv M b N).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (HilbertTensor.mapL (ContinuousLinearMap.id ℂ _) (bLineUpperCutoffCLM b N a)) ∘L
    (modulatedBLineTensorEquiv M b N).toLinearIsometry.toContinuousLinearMap

/-- Multiplication by `1_{(1, ∞)}(|g|_G)` on `W_b^{2N, 2}(G)`. -/
noncomputable def modulatedTailCutoffCLM (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) :
    ModulatedBLineSobolevL2 M b N →L[ℂ] ModulatedBLineSobolevL2 M b N :=
  (modulatedBLineTensorEquiv M b N).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (HilbertTensor.mapL (ContinuousLinearMap.id ℂ _) (bLineTailCutoffCLM b N)) ∘L
    (modulatedBLineTensorEquiv M b N).toLinearIsometry.toContinuousLinearMap

/-- Idempotence of `modulatedCompactCutoffCLM`. -/
theorem modulatedCompactCutoffCLM_idem (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) (a : ℝ)
    (φ : ModulatedBLineSobolevL2 M b N) :
    modulatedCompactCutoffCLM M b N a (modulatedCompactCutoffCLM M b N a φ) =
      modulatedCompactCutoffCLM M b N a φ := by
  apply (modulatedBLineTensorEquiv M b N).injective
  simp only [modulatedCompactCutoffCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]
  have hmap :
      HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
          (bLineCompactCutoffCLM b N a) ∘L
        HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
          (bLineCompactCutoffCLM b N a) =
        HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
          (bLineCompactCutoffCLM b N a) := by
    rw [← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp, bLineCompactCutoff_comp_self]
  exact DFunLike.congr_fun hmap (modulatedBLineTensorEquiv M b N φ)

/-- Idempotence of `modulatedUpperCutoffCLM`. -/
theorem modulatedUpperCutoffCLM_idem (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) (a : ℝ)
    (φ : ModulatedBLineSobolevL2 M b N) :
    modulatedUpperCutoffCLM M b N a (modulatedUpperCutoffCLM M b N a φ) =
      modulatedUpperCutoffCLM M b N a φ := by
  apply (modulatedBLineTensorEquiv M b N).injective
  simp only [modulatedUpperCutoffCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]
  have hmap :
      HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
          (bLineUpperCutoffCLM b N a) ∘L
        HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
          (bLineUpperCutoffCLM b N a) =
        HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
          (bLineUpperCutoffCLM b N a) := by
    rw [← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp, bLineUpperCutoff_comp_self]
  exact DFunLike.congr_fun hmap (modulatedBLineTensorEquiv M b N φ)

/-- Idempotence of `modulatedTailCutoffCLM`. -/
theorem modulatedTailCutoffCLM_idem (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    (φ : ModulatedBLineSobolevL2 M b N) :
    modulatedTailCutoffCLM M b N (modulatedTailCutoffCLM M b N φ) =
      modulatedTailCutoffCLM M b N φ := by
  apply (modulatedBLineTensorEquiv M b N).injective
  simp only [modulatedTailCutoffCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]
  have hmap :
      HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
          (bLineTailCutoffCLM b N) ∘L
        HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
          (bLineTailCutoffCLM b N) =
        HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
          (bLineTailCutoffCLM b N) := by
    rw [← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp, bLineTailCutoff_comp_self]
  exact DFunLike.congr_fun hmap (modulatedBLineTensorEquiv M b N φ)

/-- Closed subspace `M_{[1/a, 1]} W_b^{2N, 2}(G)` of `W_b^{2N, 2}(G)`. -/
noncomputable def modulatedCompactSubspace (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) (a : ℝ) :
    Submodule ℂ (ModulatedBLineSobolevL2 M b N) :=
  LinearMap.range (modulatedCompactCutoffCLM M b N a).toLinearMap

/-- Closed subspace `M_{(1/a, ∞)} W_b^{2N, 2}(G)` of `W_b^{2N, 2}(G)`. -/
noncomputable def modulatedUpperSubspace (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) (a : ℝ) :
    Submodule ℂ (ModulatedBLineSobolevL2 M b N) :=
  LinearMap.range (modulatedUpperCutoffCLM M b N a).toLinearMap

/-- Closed subspace `M_{(1, ∞)} W_b^{2N, 2}(G)` of `W_b^{2N, 2}(G)`. -/
noncomputable def modulatedTailSubspace (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) :
    Submodule ℂ (ModulatedBLineSobolevL2 M b N) :=
  LinearMap.range (modulatedTailCutoffCLM M b N).toLinearMap

/-- Spectral image of `M_{[1/a, 1]} W_b^{2N, 2}(G)` under `modulatedBLineMellinEquiv`. -/
noncomputable def modulatedSpectralCompactSubspace (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    (a : ℝ) : Submodule ℂ (ModulatedBLineSpectral M) :=
  (modulatedCompactSubspace M b N a).map (modulatedBLineMellinEquiv M b N).toLinearMap

/-- Spectral image of `M_{(1/a, ∞)} W_b^{2N, 2}(G)` under `modulatedBLineMellinEquiv`. -/
noncomputable def modulatedSpectralUpperSubspace (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    (a : ℝ) : Submodule ℂ (ModulatedBLineSpectral M) :=
  (modulatedUpperSubspace M b N a).map (modulatedBLineMellinEquiv M b N).toLinearMap

/-- Spectral image of `M_{(1, ∞)} W_b^{2N, 2}(G)` under `modulatedBLineMellinEquiv`. -/
noncomputable def modulatedSpectralTailSubspace (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) :
    Submodule ℂ (ModulatedBLineSpectral M) :=
  (modulatedTailSubspace M b N).map (modulatedBLineMellinEquiv M b N).toLinearMap

/-- Closedness of the range of any idempotent continuous projection on a Banach space. -/
private lemma isClosed_range_of_idem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : E →L[ℂ] E) (hidem : ∀ x, P (P x) = P x) :
    IsClosed (Set.range P) := by
  have heq : Set.range P = {x : E | P x = x} := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ hidem y, fun hx ↦ ⟨x, hx⟩⟩
  rw [heq]
  exact isClosed_eq P.continuous continuous_id

/-- `modulatedCompactSubspace M b N a` is closed in `W_b^{2N, 2}(G)`. -/
theorem isClosed_modulatedCompactSubspace (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) (a : ℝ) :
    IsClosed (modulatedCompactSubspace M b N a : Set (ModulatedBLineSobolevL2 M b N)) :=
  isClosed_range_of_idem (modulatedCompactCutoffCLM M b N a)
    (modulatedCompactCutoffCLM_idem M b N a)

/-- `modulatedUpperSubspace M b N a` is closed in `W_b^{2N, 2}(G)`. -/
theorem isClosed_modulatedUpperSubspace (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) (a : ℝ) :
    IsClosed (modulatedUpperSubspace M b N a : Set (ModulatedBLineSobolevL2 M b N)) :=
  isClosed_range_of_idem (modulatedUpperCutoffCLM M b N a)
    (modulatedUpperCutoffCLM_idem M b N a)

/-- `modulatedTailSubspace M b N` is closed in `W_b^{2N, 2}(G)`. -/
theorem isClosed_modulatedTailSubspace (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) :
    IsClosed (modulatedTailSubspace M b N : Set (ModulatedBLineSobolevL2 M b N)) :=
  isClosed_range_of_idem (modulatedTailCutoffCLM M b N)
    (modulatedTailCutoffCLM_idem M b N)

/-- Direct-sum decomposition `M_{(1/a, ∞)} = M_{[1/a, 1]} + M_{(1, ∞)}` on `W_b^{2N, 2}(G)`
for `a > 1`. -/
theorem modulatedUpperCutoff_eq_compact_add_tail (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) (φ : ModulatedBLineSobolevL2 M b N) :
    modulatedUpperCutoffCLM M b N a φ =
      modulatedCompactCutoffCLM M b N a φ + modulatedTailCutoffCLM M b N φ := by
  apply (modulatedBLineTensorEquiv M b N).injective
  simp only [modulatedUpperCutoffCLM, modulatedCompactCutoffCLM, modulatedTailCutoffCLM,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply, map_add]
  have hmap : HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
        (bLineUpperCutoffCLM b N a) =
      HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
        (bLineCompactCutoffCLM b N a) +
      HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
        (bLineTailCutoffCLM b N) := by
    refine HilbertTensor.hom_ext fun f u ↦ ?_
    simp only [HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply,
      add_apply, ← HilbertTensor.tmul_add]
    congr 1
    exact bLineUpperCutoff_eq_compact_add_tail b N ha u
  exact DFunLike.congr_fun hmap (modulatedBLineTensorEquiv M b N φ)

/-- Containment `M_{[1/a, 1]} W_b^{2N, 2}(G) ≤ M_{(1/a, ∞)} W_b^{2N, 2}(G)` for `a > 1`. -/
theorem modulatedCompactSubspace_le_upper (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    modulatedCompactSubspace M b N a ≤ modulatedUpperSubspace M b N a := by
  rintro ψ ⟨φ, rfl⟩
  refine ⟨modulatedCompactCutoffCLM M b N a φ, ?_⟩
  apply (modulatedBLineTensorEquiv M b N).injective
  change (modulatedBLineTensorEquiv M b N)
      (modulatedUpperCutoffCLM M b N a (modulatedCompactCutoffCLM M b N a φ)) =
    (modulatedBLineTensorEquiv M b N) (modulatedCompactCutoffCLM M b N a φ)
  simp only [modulatedUpperCutoffCLM, modulatedCompactCutoffCLM,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  have hcomp : HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
        (bLineUpperCutoffCLM b N a) ∘L
      HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
        (bLineCompactCutoffCLM b N a) =
      HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
        (bLineCompactCutoffCLM b N a) := by
    rw [← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp,
      bLineUpperCutoff_comp_compact b N ha]
  exact DFunLike.congr_fun hcomp (modulatedBLineTensorEquiv M b N φ)

/-- Containment `M_{(1, ∞)} W_b^{2N, 2}(G) ≤ M_{(1/a, ∞)} W_b^{2N, 2}(G)` for `a > 1`. -/
theorem modulatedTailSubspace_le_upper (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    modulatedTailSubspace M b N ≤ modulatedUpperSubspace M b N a := by
  rintro ψ ⟨φ, rfl⟩
  refine ⟨modulatedTailCutoffCLM M b N φ, ?_⟩
  apply (modulatedBLineTensorEquiv M b N).injective
  change (modulatedBLineTensorEquiv M b N)
      (modulatedUpperCutoffCLM M b N a (modulatedTailCutoffCLM M b N φ)) =
    (modulatedBLineTensorEquiv M b N) (modulatedTailCutoffCLM M b N φ)
  simp only [modulatedUpperCutoffCLM, modulatedTailCutoffCLM,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  have hcomp : HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
        (bLineUpperCutoffCLM b N a) ∘L
      HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
        (bLineTailCutoffCLM b N) =
      HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
        (bLineTailCutoffCLM b N) := by
    rw [← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp, bLineUpperCutoff_comp_tail b N ha]
  exact DFunLike.congr_fun hcomp (modulatedBLineTensorEquiv M b N φ)

/-- Disjointness of compact and tail cutoffs: `M_{(1, ∞)} ∘ M_{[1/a, 1]} = 0`. -/
theorem modulatedTailCutoff_comp_compact (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) (φ : ModulatedBLineSobolevL2 M b N) :
    modulatedTailCutoffCLM M b N (modulatedCompactCutoffCLM M b N a φ) = 0 := by
  apply (modulatedBLineTensorEquiv M b N).injective
  simp only [modulatedTailCutoffCLM, modulatedCompactCutoffCLM,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply, map_zero]
  have hcomp : HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
        (bLineTailCutoffCLM b N) ∘L
      HilbertTensor.mapL (ContinuousLinearMap.id ℂ (Lp ℂ 2 M.kernelHaar))
        (bLineCompactCutoffCLM b N a) = 0 := by
    rw [← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp, bLineTailCutoff_comp_compact b N ha]
    refine HilbertTensor.hom_ext fun f u ↦ ?_
    simp only [HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply, zero_apply,
      HilbertTensor.tmul_zero]
  exact DFunLike.congr_fun hcomp (modulatedBLineTensorEquiv M b N φ)

/-- Left inclusion in the exact sequence `(9.2.1.22)`:
`M_{[1/a, 1]} W_b^{2N, 2}(G) →L[ℂ] M_{(1/a, ∞)} W_b^{2N, 2}(G)`. -/
noncomputable def modulatedDiagramLeft (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    modulatedCompactSubspace M b N a →L[ℂ] modulatedUpperSubspace M b N a :=
  (Submodule.inclusion (modulatedCompactSubspace_le_upper M b N ha)).mkContinuous 1 fun x ↦ by
    simp

/-- Right projection in the exact sequence `(9.2.1.22)`:
`M_{(1/a, ∞)} W_b^{2N, 2}(G) →L[ℂ] M_{(1, ∞)} W_b^{2N, 2}(G)`. -/
noncomputable def modulatedDiagramRight (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) (a : ℝ) :
    modulatedUpperSubspace M b N a →L[ℂ] modulatedTailSubspace M b N :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨modulatedTailCutoffCLM M b N x.1, ⟨x.1, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    ‖modulatedTailCutoffCLM M b N‖ fun x ↦
      (modulatedTailCutoffCLM M b N).le_opNorm x.1

/-- Vertical isometric Mellin isomorphism on `M_{[1/a, 1]} W_b^{2N, 2}(G)`. -/
noncomputable def modulatedDiagramCompactMellin (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) (a : ℝ) :
    modulatedCompactSubspace M b N a ≃ₗᵢ[ℂ] modulatedSpectralCompactSubspace M b N a :=
  (modulatedBLineMellinEquiv M b N).submoduleMap (modulatedCompactSubspace M b N a)

/-- Vertical isometric Mellin isomorphism on `M_{(1/a, ∞)} W_b^{2N, 2}(G)`. -/
noncomputable def modulatedDiagramUpperMellin (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) (a : ℝ) :
    modulatedUpperSubspace M b N a ≃ₗᵢ[ℂ] modulatedSpectralUpperSubspace M b N a :=
  (modulatedBLineMellinEquiv M b N).submoduleMap (modulatedUpperSubspace M b N a)

/-- Vertical isometric Mellin isomorphism on `M_{(1, ∞)} W_b^{2N, 2}(G)`. -/
noncomputable def modulatedDiagramTailMellin (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) :
    modulatedTailSubspace M b N ≃ₗᵢ[ℂ] modulatedSpectralTailSubspace M b N :=
  (modulatedBLineMellinEquiv M b N).submoduleMap (modulatedTailSubspace M b N)

/-- Spectral-side left inclusion in diagram `(9.2.1.22)`. -/
noncomputable def modulatedSpectralDiagramLeft (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    modulatedSpectralCompactSubspace M b N a →L[ℂ] modulatedSpectralUpperSubspace M b N a :=
  (modulatedDiagramUpperMellin M b N a).toLinearIsometry.toContinuousLinearMap ∘L
    modulatedDiagramLeft M b N ha ∘L
    (modulatedDiagramCompactMellin M b N a).symm.toLinearIsometry.toContinuousLinearMap

/-- Spectral-side right projection in diagram `(9.2.1.22)`. -/
noncomputable def modulatedSpectralDiagramRight (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ) (a : ℝ) :
    modulatedSpectralUpperSubspace M b N a →L[ℂ] modulatedSpectralTailSubspace M b N :=
  (modulatedDiagramTailMellin M b N).toLinearIsometry.toContinuousLinearMap ∘L
    modulatedDiagramRight M b N a ∘L
    (modulatedDiagramUpperMellin M b N a).symm.toLinearIsometry.toContinuousLinearMap

/-- **Theorem 9.2.1.5 — Full exactness, closed-range, open-surjection, and commutativity of
diagram `(9.2.1.22)`**:
1. The left horizontal map `modulatedDiagramLeft` is an isometric embedding with closed range.
2. Exactness in the middle: `Set.range (modulatedDiagramLeft) = {x | modulatedDiagramRight x = 0}`.
3. The right horizontal map `modulatedDiagramRight` is surjective and an open map.
4. Both squares of `(9.2.1.22)` commute with the vertical isometric Mellin isomorphisms, and the
   spectral-side sequence enjoys the exact same closed-range, exactness, surjectivity, and openness
   properties. -/
theorem modulatedDiagram_exact_and_commutes (M : ModulatedLCAGroup G) (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    Isometry (modulatedDiagramLeft M b N ha) ∧
    IsClosed (Set.range (modulatedDiagramLeft M b N ha)) ∧
    Set.range (modulatedDiagramLeft M b N ha) =
      {x : modulatedUpperSubspace M b N a | modulatedDiagramRight M b N a x = 0} ∧
    Function.Surjective (modulatedDiagramRight M b N a) ∧
    IsOpenMap (modulatedDiagramRight M b N a) ∧
    ((modulatedDiagramUpperMellin M b N a).toLinearIsometry.toContinuousLinearMap ∘L
        modulatedDiagramLeft M b N ha =
      modulatedSpectralDiagramLeft M b N ha ∘L
        (modulatedDiagramCompactMellin M b N a).toLinearIsometry.toContinuousLinearMap) ∧
    ((modulatedDiagramTailMellin M b N).toLinearIsometry.toContinuousLinearMap ∘L
        modulatedDiagramRight M b N a =
      modulatedSpectralDiagramRight M b N a ∘L
        (modulatedDiagramUpperMellin M b N a).toLinearIsometry.toContinuousLinearMap) ∧
    IsClosed (Set.range (modulatedSpectralDiagramLeft M b N ha)) ∧
    Function.Surjective (modulatedSpectralDiagramRight M b N a) ∧
    IsOpenMap (modulatedSpectralDiagramRight M b N a) := by
  have : CompleteSpace (modulatedUpperSubspace M b N a) :=
    (isClosed_modulatedUpperSubspace M b N a).completeSpace_coe
  have : CompleteSpace (modulatedTailSubspace M b N) :=
    (isClosed_modulatedTailSubspace M b N).completeSpace_coe
  have hisom : Isometry (modulatedDiagramLeft M b N ha) :=
    AddMonoidHomClass.isometry_of_norm (modulatedDiagramLeft M b N ha) fun _ ↦ rfl
  have hexact : Set.range (modulatedDiagramLeft M b N ha) =
      {x : modulatedUpperSubspace M b N a | modulatedDiagramRight M b N a x = 0} := by
    ext ⟨ψ, hψ⟩
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨φ, hφ⟩, hEq⟩
      have hψ_eq : φ = ψ := congrArg Subtype.val hEq
      have hψ_mem : ψ ∈ modulatedCompactSubspace M b N a := hψ_eq ▸ hφ
      rcases hψ_mem with ⟨u, rfl⟩
      exact Subtype.ext (modulatedTailCutoff_comp_compact M b N ha u)
    · intro hker
      have htail0 : modulatedTailCutoffCLM M b N ψ = 0 := congrArg Subtype.val hker
      rcases hψ with ⟨u, hψ_def⟩
      have hup_idem : modulatedUpperCutoffCLM M b N a (modulatedUpperCutoffCLM M b N a u) =
          modulatedUpperCutoffCLM M b N a u :=
        modulatedUpperCutoffCLM_idem M b N a u
      have hsplit := modulatedUpperCutoff_eq_compact_add_tail M b N ha
        (modulatedUpperCutoffCLM M b N a u)
      have htail_u : modulatedTailCutoffCLM M b N (modulatedUpperCutoffCLM M b N a u) = 0 := by
        simpa [← hψ_def] using htail0
      rw [hup_idem, htail_u, add_zero] at hsplit
      refine ⟨⟨ψ, ⟨modulatedUpperCutoffCLM M b N a u, ?_⟩⟩, Subtype.ext rfl⟩
      simpa [← hψ_def] using hsplit.symm
  have hclosed : IsClosed (Set.range (modulatedDiagramLeft M b N ha)) := by
    rw [hexact]
    exact isClosed_eq (modulatedDiagramRight M b N a).continuous continuous_const
  have hsurj : Function.Surjective (modulatedDiagramRight M b N a) := by
    rintro ⟨y, ⟨u, rfl⟩⟩
    refine ⟨⟨modulatedTailCutoffCLM M b N u,
      modulatedTailSubspace_le_upper M b N ha ⟨u, rfl⟩⟩, Subtype.ext ?_⟩
    exact modulatedTailCutoffCLM_idem M b N u
  have hopen : IsOpenMap (modulatedDiagramRight M b N a) :=
    (modulatedDiagramRight M b N a).isOpenMap hsurj
  have hcommL :
      (modulatedDiagramUpperMellin M b N a).toLinearIsometry.toContinuousLinearMap ∘L
        modulatedDiagramLeft M b N ha =
      modulatedSpectralDiagramLeft M b N ha ∘L
        (modulatedDiagramCompactMellin M b N a).toLinearIsometry.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x ↦ by simp [modulatedSpectralDiagramLeft]
  have hcommR :
      (modulatedDiagramTailMellin M b N).toLinearIsometry.toContinuousLinearMap ∘L
        modulatedDiagramRight M b N a =
      modulatedSpectralDiagramRight M b N a ∘L
        (modulatedDiagramUpperMellin M b N a).toLinearIsometry.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x ↦ by simp [modulatedSpectralDiagramRight]
  have hclosed_spec : IsClosed (Set.range (modulatedSpectralDiagramLeft M b N ha)) := by
    have hrange : Set.range (modulatedSpectralDiagramLeft M b N ha) =
        (modulatedDiagramUpperMellin M b N a) '' Set.range (modulatedDiagramLeft M b N ha) := by
      ext y
      simp only [Set.mem_range, Set.mem_image, modulatedSpectralDiagramLeft,
        ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry]
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨modulatedDiagramLeft M b N ha ((modulatedDiagramCompactMellin M b N a).symm w),
          ⟨_, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨modulatedDiagramCompactMellin M b N a x, by simp⟩
    rw [hrange]
    exact (modulatedDiagramUpperMellin M b N a).toHomeomorph.isClosed_image.mpr hclosed
  have hsurj_spec : Function.Surjective (modulatedSpectralDiagramRight M b N a) := by
    intro y
    obtain ⟨x, hx⟩ := hsurj ((modulatedDiagramTailMellin M b N).symm y)
    refine ⟨modulatedDiagramUpperMellin M b N a x, ?_⟩
    simp [modulatedSpectralDiagramRight, hx]
  have hopen_spec : IsOpenMap (modulatedSpectralDiagramRight M b N a) := by
    have h1 := (modulatedDiagramTailMellin M b N).toHomeomorph.isOpenMap
    have h2 := (modulatedDiagramUpperMellin M b N a).symm.toHomeomorph.isOpenMap
    exact h1.comp (hopen.comp h2)
  exact ⟨hisom, hclosed, hexact, hsurj, hopen, hcommL, hcommR, hclosed_spec, hsurj_spec, hopen_spec⟩

end Theorem9215

/-! ### Concrete Non-Vacuity Instantiations: `Circle × ℝ≥0ˣ`, `ℝ≥0ˣ`, and `IdeleClassGroup` -/

section ConcreteInstances

/-- Canonical `ModulatedLCAGroup` structure on `Circle × ℝ≥0ˣ` with nontrivial compact kernel
`Circle × {1}`. -/
noncomputable def circleProdPosRealModulated : ModulatedLCAGroup (Circle × ℝ≥0ˣ) where
  modulus :=
    { toMonoidHom := MonoidHom.snd Circle ℝ≥0ˣ
      continuous_toFun := continuous_snd }
  sectionHom :=
    { toMonoidHom := MonoidHom.inr Circle ℝ≥0ˣ
      continuous_toFun := continuous_const.prodMk continuous_id }
  modulus_sectionHom _ := rfl
  compactKernel := by
    let e : Circle ≃ₜ (ContinuousMonoidHom.mk (MonoidHom.snd Circle ℝ≥0ˣ) continuous_snd).ker :=
      { toFun := fun z ↦ ⟨(z, 1), rfl⟩
        invFun := fun p ↦ p.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ Subtype.ext (Prod.ext rfl p.2.symm)
        continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
        continuous_invFun := continuous_fst.comp continuous_subtype_val }
    exact e.compactSpace

/-- Canonical `ModulatedLCAGroup` structure on `ℝ≥0ˣ` itself (trivial kernel `{1}`). -/
def posRealModulated : ModulatedLCAGroup ℝ≥0ˣ where
  modulus := ContinuousMonoidHom.id ℝ≥0ˣ
  sectionHom := ContinuousMonoidHom.id ℝ≥0ˣ
  modulus_sectionHom _ := rfl
  compactKernel := by
    have : Subsingleton (ContinuousMonoidHom.id ℝ≥0ˣ).ker :=
      ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
    infer_instance

/-- Canonical `ModulatedLCAGroup` structure on the idele class group
`C_K = IdeleClassGroup (𝓞 K) K` of any number field `K`, using any chosen infinite place
`w : NumberField.InfinitePlace K` for the continuous homomorphic section
`TauCeti.GlobalNumberFields.ideleClassNormSection K w`. -/
noncomputable def ideleClassModulated (K : Type*) [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) :
    ModulatedLCAGroup
      (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K) where
  modulus :=
    { toMonoidHom := TauCeti.GlobalNumberFields.ideleClassNorm
      continuous_toFun := TauCeti.GlobalNumberFields.continuous_ideleClassNorm }
  sectionHom := TauCeti.GlobalNumberFields.ideleClassNormSection K w
  modulus_sectionHom := TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection w
  compactKernel := by
    have heq : (ContinuousMonoidHom.mk TauCeti.GlobalNumberFields.ideleClassNorm
        TauCeti.GlobalNumberFields.continuous_ideleClassNorm).ker =
        TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K :=
      Subgroup.ext fun c ↦
        (TauCeti.GlobalNumberFields.IdeleClassGroup.mem_normOne_iff (x := c)).symm
    let e : TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K ≃ₜ
        (ContinuousMonoidHom.mk TauCeti.GlobalNumberFields.ideleClassNorm
          TauCeti.GlobalNumberFields.continuous_ideleClassNorm).ker :=
      Homeomorph.setCongr (congrArg SetLike.coe heq.symm)
    exact e.compactSpace

end ConcreteInstances

end MeasureTheory
