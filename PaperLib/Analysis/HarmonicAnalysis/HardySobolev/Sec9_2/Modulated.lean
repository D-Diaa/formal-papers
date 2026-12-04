/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.WeightL2Isometry
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Group.Units

/-!
# Modulated Locally Compact Abelian Groups and Hardy–Sobolev Weights

This module develops the foundational structures for $\mathbb{R}_{>0}$-modulated locally compact
abelian groups $(G, |\cdot|_G, \tau)$ and the Hardy–Sobolev weights $w_{I,s}$ on $G$:

1. **Positive-reals Haar measure (`HarmonicAnalysis.posRealVal`, `HarmonicAnalysis.expPosRealEquiv`,
   `HarmonicAnalysis.posRealHaar`)**: canonical isomorphism
   $\exp : \mathrm{Multiplicative}\,\mathbb{R} \simeqₜ* \mathbb{R}_{>0}$ and multiplicative Haar
   measure `posRealHaar` pushing forward to `TauCeti.multHaar` ($dt/t$).
2. **Modulated LCA groups (`HarmonicAnalysis.ModulatedGroup`)**: a commutative locally compact
   Hausdorff second-countable topological group $G$ equipped with a continuous proper surjective
   module homomorphism `normHom : G →ₜ* ℝ≥0ˣ` and a continuous homomorphic section `sectionHom :
   ℝ≥0ˣ →ₜ* G`. This yields the canonical topological-group splitting $G \simeqₜ* G_1 \times
   \mathbb{R}_{>0}$ with compact kernel $G_1 = \ker(|\cdot|_G)$, exact Haar-measure factorization
   against `haarProb G₁ × posRealHaar`, and concrete instantiations on `ℝ≥0ˣ`, on `K × ℝ≥0ˣ` for
   any compact abelian group $K$, and on the idele class group `IdeleClassGroup (𝓞 K) K` of any
   number field $K$.
3. **Hardy–Sobolev weights (`HarmonicAnalysis.hardySobolevWeight`,
   `HarmonicAnalysis.hardySobolevSmoothWeight`, `HarmonicAnalysis.hardySobolevInvWeight`)**:
   for $a \le b$ and $s \in \mathbb{R}$,
   $$w_{[a,b],s}(g) = \max\{|g|_G^{2a}, |g|_G^{2b}\}\,(1 + (\log |g|_G)^2)^{s/2}$$
   and its smooth equivalent
   $$\tilde w_{[a,b],s}(g) = (|g|_G^{2a} + |g|_G^{2b})\,(1 + (\log |g|_G)^2)^{s/2},$$
   with strict positivity, continuity, measurability, two-sided comparison
   $w_{[a,b],s} \le \tilde w_{[a,b],s} \le 2\,w_{[a,b],s}$, and weighted-$L^2$ measures
   `hardySobolevMeasure` and `hardySobolevDualMeasure`.
4. **Hardy–Sobolev spaces (`HarmonicAnalysis.HardySobolevSpace`,
   `HarmonicAnalysis.HardySobolevDualSpace`)**:
   weighted $L^2$ Hilbert spaces `Lp ℂ 2 (hardySobolevMeasure M μ a b s)` and
   `Lp ℂ 2 (hardySobolevDualMeasure M μ a b s)` on $G$, isometric weight-removal equivalences onto
   `Lp ℂ 2 μ`, equivalence with the smooth-weight space, and exact norm-square integral formulas
   for compact intervals $I = [a, b]$ and half-lines $I = [a, \infty)$, $I = (-\infty, b]$.

## Main declarations

- `HarmonicAnalysis.posRealVal`, `HarmonicAnalysis.expPosRealEquiv`, `HarmonicAnalysis.posRealHaar`
- `HarmonicAnalysis.ModulatedGroup`, `HarmonicAnalysis.ModulatedGroup.kernel`,
  `HarmonicAnalysis.ModulatedGroup.prodEquiv`, `HarmonicAnalysis.ModulatedGroup.compactSpace_kernel`
- `HarmonicAnalysis.ModulatedGroup.haarProductMeasure`,
  `HarmonicAnalysis.ModulatedGroup.measure_eq_haarScalarFactor_smul_haarProductMeasure`
- `HarmonicAnalysis.ModulatedGroup.nnrealUnits`, `HarmonicAnalysis.ModulatedGroup.prodCompact`,
  `HarmonicAnalysis.ModulatedGroup.ideleClassGroup`
- `HarmonicAnalysis.hardySobolevWeight`, `HarmonicAnalysis.hardySobolevSmoothWeight`,
  `HarmonicAnalysis.hardySobolevInvWeight`
- `HarmonicAnalysis.hardySobolevMeasure`, `HarmonicAnalysis.hardySobolevSmoothMeasure`,
  `HarmonicAnalysis.hardySobolevDualMeasure`
- `HarmonicAnalysis.HardySobolevSpace`, `HarmonicAnalysis.HardySobolevDualSpace`,
  `HarmonicAnalysis.hardySobolevWeightEquiv`, `HarmonicAnalysis.hardySobolevDualWeightEquiv`
- `HarmonicAnalysis.hardySobolevNormSq_compact`, `HarmonicAnalysis.hardySobolevNormSq_Ici`,
  `HarmonicAnalysis.hardySobolevNormSq_Iic`

## Source correspondence

Foundational modulated-group, weight, and norm-identity layer for Section 9.2
(Lemma 9.2.2.10(2)-(3) and Proposition 9.2.2.11 weights).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology Filter
open scoped NNReal ENNReal InnerProductSpace

namespace HarmonicAnalysis

/-! ### Multiplicative positive reals `ℝ≥0ˣ` and Haar measure `dt / t` -/

section PosRealHaar

/-- Borel measurable space on `ℝ≥0ˣ`. -/
instance instMeasurableSpaceNNRealUnits : MeasurableSpace ℝ≥0ˣ := borel ℝ≥0ˣ

/-- `ℝ≥0ˣ` carries its Borel $\sigma$-algebra. -/
instance instBorelSpaceNNRealUnits : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

/-- Coercion from `ℝ≥0ˣ` to `ℝ`, taking values in `(0, ∞)`. -/
def posRealVal (t : ℝ≥0ˣ) : ℝ := ((t : ℝ≥0) : ℝ)

/-- Definitional unfolding of `posRealVal`. -/
theorem posRealVal_def (t : ℝ≥0ˣ) : posRealVal t = ((t : ℝ≥0) : ℝ) := rfl

@[simp]
theorem posRealVal_pos (t : ℝ≥0ˣ) : 0 < posRealVal t :=
  NNReal.coe_pos.mpr (Units.zero_lt t)

@[simp]
theorem posRealVal_ne_zero (t : ℝ≥0ˣ) : posRealVal t ≠ 0 :=
  (posRealVal_pos t).ne'

@[simp]
theorem posRealVal_nonneg (t : ℝ≥0ˣ) : 0 ≤ posRealVal t :=
  (posRealVal_pos t).le

@[simp, grind =]
theorem posRealVal_one : posRealVal 1 = 1 := by
  simp [posRealVal_def]

@[simp, grind =]
theorem posRealVal_mul (s t : ℝ≥0ˣ) : posRealVal (s * t) = posRealVal s * posRealVal t := by
  simp [posRealVal_def]

@[simp, grind =]
theorem posRealVal_inv (t : ℝ≥0ˣ) : posRealVal t⁻¹ = (posRealVal t)⁻¹ := by
  simp [posRealVal_def]

/-- Continuity of `posRealVal : ℝ≥0ˣ → ℝ`. -/
@[fun_prop]
theorem continuous_posRealVal : Continuous posRealVal :=
  NNReal.continuous_coe.comp Units.continuous_val

/-- Measurability of `posRealVal : ℝ≥0ˣ → ℝ`. -/
@[fun_prop]
theorem measurable_posRealVal : Measurable posRealVal :=
  continuous_posRealVal.measurable

/-- `posRealVal` is injective. -/
theorem posRealVal_injective : Function.Injective posRealVal := fun _ _ h ↦
  Units.ext (NNReal.eq h)

/-- Helper sending `u : ℝ` to `exp u` as a positive unit in `ℝ≥0ˣ`. -/
def expToPosReal (u : ℝ) : ℝ≥0ˣ :=
  Units.mk0 ⟨Real.exp u, (Real.exp_pos u).le⟩
    (by
      intro h
      exact Real.exp_ne_zero u (congrArg NNReal.toReal h))

@[simp, grind =]
theorem posRealVal_expToPosReal (u : ℝ) : posRealVal (expToPosReal u) = Real.exp u := by
  rfl

/-- Continuity of `expToPosReal : ℝ → ℝ≥0ˣ`. -/
@[fun_prop]
theorem continuous_expToPosReal : Continuous expToPosReal := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · have h1 : (Units.val ∘ expToPosReal) = fun x : ℝ ↦ (Real.exp x).toNNReal := by
      ext x
      change posRealVal (expToPosReal x) = ((Real.exp x).toNNReal : ℝ)
      rw [posRealVal_expToPosReal, Real.coe_toNNReal _ (Real.exp_pos x).le]
    rw [h1]
    exact continuous_real_toNNReal.comp Real.continuous_exp
  · have hinv : (fun x : ℝ ↦ Units.val (expToPosReal x)⁻¹) =
        fun x : ℝ ↦ (Real.exp (-x)).toNNReal := by
      ext x
      change posRealVal (expToPosReal x)⁻¹ = ((Real.exp (-x)).toNNReal : ℝ)
      rw [posRealVal_inv, posRealVal_expToPosReal, Real.exp_neg,
        Real.coe_toNNReal _ (by positivity)]
    rw [hinv]
    exact continuous_real_toNNReal.comp (Real.continuous_exp.comp continuous_neg)

/-- Continuous group isomorphism `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ` given by `x ↦ exp x`. -/
def expPosRealEquiv : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ where
  toFun x := expToPosReal x.toAdd
  invFun t := Multiplicative.ofAdd (Real.log (posRealVal t))
  left_inv x := by
    change Multiplicative.ofAdd (Real.log (posRealVal (expToPosReal x.toAdd))) = x
    rw [posRealVal_expToPosReal, Real.log_exp]
    rfl
  right_inv t := posRealVal_injective <| by
    change posRealVal (expToPosReal (Real.log (posRealVal t))) = posRealVal t
    rw [posRealVal_expToPosReal, Real.exp_log (posRealVal_pos t)]
  map_mul' x y := posRealVal_injective <| by
    change posRealVal (expToPosReal (x.toAdd + y.toAdd)) =
      posRealVal (expToPosReal x.toAdd) * posRealVal (expToPosReal y.toAdd)
    rw [posRealVal_expToPosReal, posRealVal_expToPosReal, posRealVal_expToPosReal, Real.exp_add]
  continuous_toFun := continuous_expToPosReal
  continuous_invFun := continuous_posRealVal.log fun t ↦ posRealVal_ne_zero t

@[simp, grind =]
theorem posRealVal_expPosRealEquiv (x : Multiplicative ℝ) :
    posRealVal (expPosRealEquiv x) = Real.exp x.toAdd :=
  posRealVal_expToPosReal x.toAdd

@[simp, grind =]
theorem expPosRealEquiv_symm_apply (t : ℝ≥0ˣ) :
    (expPosRealEquiv.symm t).toAdd = Real.log (posRealVal t) := rfl

/-- `expToPosReal` is a homeomorphism `ℝ ≃ₜ ℝ≥0ˣ`. -/
def expToPosRealHomeomorph : ℝ ≃ₜ ℝ≥0ˣ where
  toFun := expToPosReal
  invFun t := Real.log (posRealVal t)
  left_inv u := by dsimp only; rw [posRealVal_expToPosReal, Real.log_exp]
  right_inv t := posRealVal_injective <| by
    dsimp only; rw [posRealVal_expToPosReal, Real.exp_log (posRealVal_pos t)]
  continuous_toFun := continuous_expToPosReal
  continuous_invFun := continuous_posRealVal.log fun t ↦ posRealVal_ne_zero t

@[simp, grind =]
theorem expToPosRealHomeomorph_apply (u : ℝ) :
    expToPosRealHomeomorph u = expToPosReal u := rfl

@[simp, grind =]
theorem expToPosRealHomeomorph_symm_apply (t : ℝ≥0ˣ) :
    expToPosRealHomeomorph.symm t = Real.log (posRealVal t) := rfl

/-- The positive-reals group `ℝ≥0ˣ` is second-countable. -/
instance instSecondCountableTopologyNNRealUnits : SecondCountableTopology ℝ≥0ˣ :=
  expToPosRealHomeomorph.symm.isInducing.secondCountableTopology

/-- The positive-reals group `ℝ≥0ˣ` is locally compact. -/
instance instLocallyCompactSpaceNNRealUnits : LocallyCompactSpace ℝ≥0ˣ :=
  (expToPosRealHomeomorph.locallyCompactSpace_iff).mp inferInstance

/-- The canonical multiplicative Haar measure on `ℝ≥0ˣ`, transported from Lebesgue measure on `ℝ`
via `expToPosReal`. Under `posRealVal`, its pushforward to `ℝ` is `TauCeti.multHaar` (`dt / t`). -/
def posRealHaar : Measure ℝ≥0ˣ :=
  Measure.map expToPosReal volume

/-- Definitional unfolding of `posRealHaar`. -/
theorem posRealHaar_def : posRealHaar = Measure.map expToPosReal volume := rfl

/-- `expToPosReal` is measure-preserving from `(ℝ, volume)` to `(ℝ≥0ˣ, posRealHaar)`. -/
theorem measurePreserving_expToPosReal :
    MeasurePreserving expToPosReal volume posRealHaar :=
  ⟨continuous_expToPosReal.measurable, rfl⟩

/-- `Real.log ∘ posRealVal` is measure-preserving from `(ℝ≥0ˣ, posRealHaar)` to `(ℝ, volume)`. -/
theorem measurePreserving_log_posRealVal :
    MeasurePreserving (fun t : ℝ≥0ˣ ↦ Real.log (posRealVal t)) posRealHaar volume := by
  have hmeas : Measurable (fun t : ℝ≥0ˣ ↦ Real.log (posRealVal t)) :=
    (continuous_posRealVal.log fun t ↦ posRealVal_ne_zero t).measurable
  refine ⟨hmeas, ?_⟩
  rw [posRealHaar_def, Measure.map_map hmeas continuous_expToPosReal.measurable]
  have hid : ((fun t : ℝ≥0ˣ ↦ Real.log (posRealVal t)) ∘ expToPosReal) = id := by
    ext u
    simp [Real.log_exp]
  rw [hid, Measure.map_id]

/-- Pushing `posRealHaar` forward along `posRealVal` recovers `TauCeti.multHaar` (`dt / t`). -/
theorem map_posRealVal_posRealHaar :
    posRealHaar.map posRealVal = TauCeti.multHaar := by
  rw [posRealHaar_def, Measure.map_map measurable_posRealVal continuous_expToPosReal.measurable]
  have hcomp : posRealVal ∘ expToPosReal = Real.exp := funext posRealVal_expToPosReal
  rw [hcomp]
  exact TauCeti.map_volume_exp

/-- `posRealHaar` is left-invariant under multiplication in `ℝ≥0ˣ`. -/
instance instIsMulLeftInvariantPosRealHaar : posRealHaar.IsMulLeftInvariant where
  map_mul_left_eq_self a := by
    have hmul : Measurable (fun x : ℝ≥0ˣ ↦ a * x) := (continuous_const.mul continuous_id).measurable
    rw [posRealHaar_def, Measure.map_map hmul continuous_expToPosReal.measurable]
    have hcomp : ((a * ·) ∘ expToPosReal) = expToPosReal ∘ (Real.log (posRealVal a) + ·) := by
      funext u
      apply posRealVal_injective
      simp [Real.exp_add, Real.exp_log (posRealVal_pos a)]
    rw [hcomp, ← Measure.map_map continuous_expToPosReal.measurable (measurable_const_add _),
      map_add_left_eq_self]

/-- `posRealHaar` is a multiplicative Haar measure on `ℝ≥0ˣ`. -/
instance instIsHaarMeasurePosRealHaar : posRealHaar.IsHaarMeasure := by
  have hfin : IsFiniteMeasureOnCompacts posRealHaar := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [posRealHaar_def, Measure.map_apply continuous_expToPosReal.measurable hK.measurableSet]
    exact (expToPosRealHomeomorph.isClosedEmbedding.isCompact_preimage hK).measure_lt_top
  have hopen : Measure.IsOpenPosMeasure posRealHaar := by
    refine ⟨fun U hU hne ↦ ?_⟩
    rw [posRealHaar_def, Measure.map_apply continuous_expToPosReal.measurable hU.measurableSet]
    exact (hU.preimage continuous_expToPosReal).measure_ne_zero volume
      (hne.preimage expToPosRealHomeomorph.surjective)
  exact ⟨⟩

/-- `posRealHaar` is $\sigma$-finite. -/
instance instSigmaFinitePosRealHaar : SigmaFinite posRealHaar := inferInstance

/-- Integration against `posRealHaar` equals integration against Lebesgue measure after pulling
back by `expToPosReal`. -/
theorem integral_posRealHaar_eq_integral_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ≥0ˣ → E) :
    ∫ t, f t ∂posRealHaar = ∫ u : ℝ, f (expToPosReal u) := by
  rw [posRealHaar_def]
  exact expToPosRealHomeomorph.measurableEmbedding.integral_map f

/-- Lebesgue integration against `posRealHaar` equals Lebesgue integration after pulling back by
`expToPosReal`. -/
theorem lintegral_posRealHaar_eq_lintegral_exp (f : ℝ≥0ˣ → ℝ≥0∞) :
    ∫⁻ t, f t ∂posRealHaar = ∫⁻ u : ℝ, f (expToPosReal u) := by
  rw [posRealHaar_def]
  exact expToPosRealHomeomorph.measurableEmbedding.lintegral_map f

end PosRealHaar

/-! ### $\mathbb{R}_{>0}$-modulated locally compact abelian groups -/

section ModulatedGroupDef

/-- An **$\mathbb{R}_{>0}$-modulated locally compact abelian group** structure on a commutative
topological group `G`: a continuous proper surjective module homomorphism `normHom : G →ₜ* ℝ≥0ˣ`
together with a continuous homomorphic section `sectionHom : ℝ≥0ˣ →ₜ* G`.

The properness of `normHom` implies that its kernel $G_1 = \ker(|\cdot|_G)$ is compact, and the
continuous section induces a canonical isomorphism of topological groups
$G \simeqₜ* G_1 \times \mathbb{R}_{>0}$. -/
structure ModulatedGroup (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] where
  /-- The module homomorphism `|·|_G : G →ₜ* ℝ≥0ˣ`. -/
  normHom : G →ₜ* ℝ≥0ˣ
  /-- A continuous homomorphic section `τ : ℝ≥0ˣ →ₜ* G` of `normHom`. -/
  sectionHom : ℝ≥0ˣ →ₜ* G
  /-- `normHom` is a proper map (in particular its kernel $G_1 = \ker(|\cdot|_G)$ is compact). -/
  isProperMap_normHom : IsProperMap normHom
  /-- `sectionHom` is a right inverse to `normHom`. -/
  normHom_sectionHom : Function.RightInverse sectionHom normHom

namespace ModulatedGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : ModulatedGroup G)

/-- Real-valued module `|g|_G : ℝ` of an element `g : G`, always strictly positive. -/
def absVal (g : G) : ℝ := posRealVal (M.normHom g)

/-- Definitional unfolding of `ModulatedGroup.absVal`. -/
theorem absVal_def (g : G) : M.absVal g = posRealVal (M.normHom g) := rfl

@[simp]
theorem absVal_pos (g : G) : 0 < M.absVal g :=
  posRealVal_pos (M.normHom g)

@[simp]
theorem absVal_ne_zero (g : G) : M.absVal g ≠ 0 :=
  (M.absVal_pos g).ne'

@[simp]
theorem absVal_nonneg (g : G) : 0 ≤ M.absVal g :=
  (M.absVal_pos g).le

@[simp, grind =]
theorem absVal_one : M.absVal 1 = 1 := by
  simp [absVal_def]

@[simp, grind =]
theorem absVal_mul (g h : G) : M.absVal (g * h) = M.absVal g * M.absVal h := by
  simp [absVal_def]

@[simp, grind =]
theorem absVal_inv (g : G) : M.absVal g⁻¹ = (M.absVal g)⁻¹ := by
  simp [absVal_def]

@[simp, grind =]
theorem absVal_sectionHom (t : ℝ≥0ˣ) : M.absVal (M.sectionHom t) = posRealVal t := by
  simp [absVal_def, M.normHom_sectionHom t]

@[fun_prop]
theorem continuous_absVal : Continuous M.absVal :=
  continuous_posRealVal.comp M.normHom.continuous

@[fun_prop]
theorem measurable_absVal [MeasurableSpace G] [BorelSpace G] : Measurable M.absVal :=
  M.continuous_absVal.measurable

/-- `normHom` is surjective because `sectionHom` is a right inverse. -/
theorem normHom_surjective : Function.Surjective M.normHom :=
  M.normHom_sectionHom.surjective

/-- The norm-one kernel subgroup $G_1 = \ker(|\cdot|_G) \le G$. -/
def kernel : Subgroup G := M.normHom.toMonoidHom.ker

/-- Membership in `M.kernel` means `M.normHom g = 1`. -/
@[simp, grind =]
theorem mem_kernel_iff {g : G} : g ∈ M.kernel ↔ M.normHom g = 1 := Iff.rfl

/-- Membership in `M.kernel` is equivalent to `M.absVal g = 1`. -/
theorem mem_kernel_iff_absVal {g : G} : g ∈ M.kernel ↔ M.absVal g = 1 := by
  rw [mem_kernel_iff, absVal_def]
  exact ⟨fun h ↦ by simp [h], fun h ↦ posRealVal_injective (by simpa using h)⟩

/-- `M.kernel` is a compact subset of `G` (by properness of `M.normHom`). -/
theorem isCompact_kernel : IsCompact (M.kernel : Set G) := by
  have hset : (M.kernel : Set G) = M.normHom ⁻¹' ({1} : Set ℝ≥0ˣ) := rfl
  rw [hset]
  exact M.isProperMap_normHom.isCompact_preimage isCompact_singleton

/-- The norm-one kernel subgroup `M.kernel` is a compact topological group. -/
instance compactSpace_kernel : CompactSpace M.kernel :=
  isCompact_iff_compactSpace.mp M.isCompact_kernel

/-- The norm-one kernel subgroup `M.kernel` is closed in `G`. -/
theorem isClosed_kernel : IsClosed (M.kernel : Set G) :=
  isClosed_singleton.preimage M.normHom.continuous

/-- **Canonical topological group splitting $G \simeqₜ* G_1 \times \mathbb{R}_{>0}$** induced by
the continuous section `M.sectionHom`. -/
def prodEquiv : G ≃ₜ* M.kernel × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.normHom M.sectionHom M.normHom_sectionHom
    (fun _ ↦ Iff.rfl)

@[simp, grind =]
theorem coe_prodEquiv_fst (g : G) :
    ((M.prodEquiv g).1 : G) = g * (M.sectionHom (M.normHom g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst M.normHom M.sectionHom
    M.normHom_sectionHom (fun _ ↦ Iff.rfl) g

@[simp, grind =]
theorem prodEquiv_snd (g : G) :
    (M.prodEquiv g).2 = M.normHom g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd M.normHom M.sectionHom
    M.normHom_sectionHom (fun _ ↦ Iff.rfl) g

@[simp, grind =]
theorem prodEquiv_symm_apply (p : M.kernel × ℝ≥0ˣ) :
    M.prodEquiv.symm p = (p.1 : G) * M.sectionHom p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply M.normHom M.sectionHom
    M.normHom_sectionHom (fun _ ↦ Iff.rfl) p

@[grind =]
theorem absVal_prodEquiv_symm (p : M.kernel × ℝ≥0ˣ) :
    M.absVal (M.prodEquiv.symm p) = posRealVal p.2 := by
  have hp1 : M.absVal (p.1 : G) = 1 := (M.mem_kernel_iff_absVal).mp p.1.2
  rw [prodEquiv_symm_apply, absVal_mul, hp1, one_mul, absVal_sectionHom]

/-- Underlying homeomorphism $G \simeqₜ G_1 \times \mathbb{R}$ sending
$g \mapsto (g\,\tau(|g|_G)^{-1}, \log|g|_G)$. -/
def prodRealHomeomorph : G ≃ₜ M.kernel × ℝ where
  toFun g := ((M.prodEquiv g).1, Real.log (M.absVal g))
  invFun p := (p.1 : G) * M.sectionHom (expToPosReal p.2)
  left_inv g := by
    dsimp only
    have h1 : expToPosReal (Real.log (M.absVal g)) = M.normHom g := posRealVal_injective <| by
      rw [posRealVal_expToPosReal, Real.exp_log (M.absVal_pos g), absVal_def]
    rw [h1, M.coe_prodEquiv_fst, inv_mul_cancel_right]
  right_inv p := by
    dsimp only
    have hnorm : M.normHom ((p.1 : G) * M.sectionHom (expToPosReal p.2)) = expToPosReal p.2 := by
      rw [map_mul, M.mem_kernel_iff.mp p.1.2, one_mul, M.normHom_sectionHom]
    ext
    · dsimp only
      rw [M.coe_prodEquiv_fst, hnorm, mul_inv_cancel_right]
    · dsimp only
      rw [absVal_def, hnorm, posRealVal_expToPosReal, Real.log_exp]
  continuous_toFun :=
    (continuous_fst.comp M.prodEquiv.continuous).prodMk
      (M.continuous_absVal.log fun g ↦ M.absVal_ne_zero g)
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_fst).mul
      (M.sectionHom.continuous.comp (continuous_expToPosReal.comp continuous_snd))

@[simp, grind =]
theorem prodRealHomeomorph_apply_fst (g : G) :
    (M.prodRealHomeomorph g).1 = (M.prodEquiv g).1 := rfl

@[simp, grind =]
theorem prodRealHomeomorph_apply_snd (g : G) :
    (M.prodRealHomeomorph g).2 = Real.log (M.absVal g) := rfl

@[simp, grind =]
theorem prodRealHomeomorph_symm_apply (p : M.kernel × ℝ) :
    M.prodRealHomeomorph.symm p = (p.1 : G) * M.sectionHom (expToPosReal p.2) := rfl

@[grind =]
theorem absVal_prodRealHomeomorph_symm (p : M.kernel × ℝ) :
    M.absVal (M.prodRealHomeomorph.symm p) = Real.exp p.2 := by
  have hp1 : M.absVal (p.1 : G) = 1 := (M.mem_kernel_iff_absVal).mp p.1.2
  rw [prodRealHomeomorph_symm_apply, absVal_mul, hp1, one_mul,
    absVal_sectionHom, posRealVal_expToPosReal]

section HaarProduct

variable [MeasurableSpace G] [BorelSpace G]

/-- The canonical product Haar measure on $G$, obtained by transporting
$\mathrm{haarProb}(G_1) \otimes \mathrm{posRealHaar}$ along `M.prodEquiv.symm`. -/
def haarProductMeasure : Measure G :=
  Measure.map M.prodEquiv.symm ((TauCeti.haarProb M.kernel).prod posRealHaar)

/-- Definitional unfolding of `ModulatedGroup.haarProductMeasure`. -/
theorem haarProductMeasure_def :
    M.haarProductMeasure =
      Measure.map M.prodEquiv.symm ((TauCeti.haarProb M.kernel).prod posRealHaar) := rfl

/-- `M.prodEquiv.symm` is measure-preserving from `haarProb G₁ × posRealHaar` to
`M.haarProductMeasure`. -/
theorem measurePreserving_prodEquiv_symm :
    MeasurePreserving M.prodEquiv.symm
      ((TauCeti.haarProb M.kernel).prod posRealHaar) M.haarProductMeasure :=
  ⟨M.prodEquiv.symm.continuous.measurable, rfl⟩

/-- `M.prodEquiv` is measure-preserving from `M.haarProductMeasure` to
`haarProb G₁ × posRealHaar`. -/
theorem measurePreserving_prodEquiv :
    MeasurePreserving M.prodEquiv
      M.haarProductMeasure ((TauCeti.haarProb M.kernel).prod posRealHaar) := by
  refine ⟨M.prodEquiv.continuous.measurable, ?_⟩
  rw [haarProductMeasure_def, Measure.map_map (f := ⇑M.prodEquiv.symm) (g := ⇑M.prodEquiv)
    M.prodEquiv.continuous.measurable M.prodEquiv.symm.continuous.measurable]
  have hid : (M.prodEquiv ∘ M.prodEquiv.symm) = id := funext M.prodEquiv.apply_symm_apply
  rw [hid, Measure.map_id]

/-- `M.prodRealHomeomorph.symm` is measure-preserving from `haarProb G₁ × volume` to
`M.haarProductMeasure`. -/
theorem measurePreserving_prodRealHomeomorph_symm :
    MeasurePreserving M.prodRealHomeomorph.symm
      ((TauCeti.haarProb M.kernel).prod (volume : Measure ℝ)) M.haarProductMeasure := by
  have h1 : MeasurePreserving (Prod.map (id : M.kernel → M.kernel) expToPosReal)
      ((TauCeti.haarProb M.kernel).prod (volume : Measure ℝ))
      ((TauCeti.haarProb M.kernel).prod posRealHaar) :=
    (MeasurePreserving.id _).prod measurePreserving_expToPosReal
  have hcomp : M.prodEquiv.symm ∘ Prod.map (id : M.kernel → M.kernel) expToPosReal =
      M.prodRealHomeomorph.symm := by
    ext ⟨k, u⟩
    simp [prodRealHomeomorph_symm_apply, prodEquiv_symm_apply]
  rw [← hcomp]
  exact M.measurePreserving_prodEquiv_symm.comp h1

/-- `M.prodRealHomeomorph` is measure-preserving from `M.haarProductMeasure` to
`haarProb G₁ × volume`. -/
theorem measurePreserving_prodRealHomeomorph :
    MeasurePreserving M.prodRealHomeomorph
      M.haarProductMeasure ((TauCeti.haarProb M.kernel).prod (volume : Measure ℝ)) := by
  have h1 : MeasurePreserving
      (Prod.map (id : M.kernel → M.kernel) (fun t : ℝ≥0ˣ ↦ Real.log (posRealVal t)))
      ((TauCeti.haarProb M.kernel).prod posRealHaar)
      ((TauCeti.haarProb M.kernel).prod (volume : Measure ℝ)) :=
    (MeasurePreserving.id _).prod measurePreserving_log_posRealVal
  have hcomp :
      (Prod.map (id : M.kernel → M.kernel) (fun t : ℝ≥0ˣ ↦ Real.log (posRealVal t))) ∘
        M.prodEquiv = M.prodRealHomeomorph := by
    ext g
    · rfl
    · simp [prodRealHomeomorph_apply_snd, prodEquiv_snd, absVal_def]
  rw [← hcomp]
  exact h1.comp M.measurePreserving_prodEquiv

/-- Pushing `M.haarProductMeasure` forward along `M.normHom` yields `posRealHaar`. -/
theorem map_normHom_haarProductMeasure :
    M.haarProductMeasure.map M.normHom = posRealHaar := by
  have hcomp : (M.normHom : G → ℝ≥0ˣ) = Prod.snd ∘ M.prodEquiv :=
    funext fun g ↦ (M.prodEquiv_snd g).symm
  rw [hcomp, ← Measure.map_map (f := ⇑M.prodEquiv) (g := Prod.snd) measurable_snd
    M.prodEquiv.continuous.measurable,
    M.measurePreserving_prodEquiv.map_eq, Measure.map_snd_prod, measure_univ, one_smul]

/-- Pushing `M.haarProductMeasure` forward along `M.absVal` yields `TauCeti.multHaar` (`dt / t`). -/
theorem map_absVal_haarProductMeasure :
    M.haarProductMeasure.map M.absVal = TauCeti.multHaar := by
  have hcomp : M.absVal = posRealVal ∘ M.normHom := rfl
  rw [hcomp, ← Measure.map_map (f := ⇑M.normHom) (g := posRealVal) measurable_posRealVal
    M.normHom.continuous.measurable,
    M.map_normHom_haarProductMeasure, map_posRealVal_posRealHaar]

/-- Integration against `M.haarProductMeasure` disintegrates as an iterated integral over
$G_1 \times \mathbb{R}$ via `M.prodRealHomeomorph.symm`. -/
theorem integral_haarProductMeasure_eq_integral_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : G → E) :
    ∫ g, f g ∂M.haarProductMeasure =
      ∫ p : M.kernel × ℝ, f (M.prodRealHomeomorph.symm p)
        ∂((TauCeti.haarProb M.kernel).prod (volume : Measure ℝ)) := by
  rw [← M.measurePreserving_prodRealHomeomorph_symm.integral_comp
    M.prodRealHomeomorph.symm.measurableEmbedding]

section HaarProductSC

variable [SecondCountableTopology G]

/-- `M.haarProductMeasure` is a Haar measure on `G`. -/
instance instIsHaarMeasureHaarProductMeasure : M.haarProductMeasure.IsHaarMeasure := by
  rw [haarProductMeasure_def]
  exact M.prodEquiv.symm.isHaarMeasure_map ((TauCeti.haarProb M.kernel).prod posRealHaar)

/-- `M.haarProductMeasure` is $\sigma$-finite. -/
instance instSigmaFiniteHaarProductMeasure [LocallyCompactSpace G] :
    SigmaFinite M.haarProductMeasure := inferInstance

/-- Every Haar measure `μ` on `G` is a positive finite scalar multiple of `M.haarProductMeasure`. -/
theorem measure_eq_haarScalarFactor_smul_haarProductMeasure [LocallyCompactSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] :
    μ = Measure.haarScalarFactor μ M.haarProductMeasure • M.haarProductMeasure :=
  Measure.isMulLeftInvariant_eq_smul μ M.haarProductMeasure

end HaarProductSC

end HaarProduct

/-! ### Canonical instances of `ModulatedGroup` -/

/-- Canonical $\mathbb{R}_{>0}$-modulated structure on `ℝ≥0ˣ` itself, with `normHom = id` and
`sectionHom = id`. -/
def nnrealUnits : ModulatedGroup ℝ≥0ˣ where
  normHom := ContinuousMonoidHom.id ℝ≥0ˣ
  sectionHom := ContinuousMonoidHom.id ℝ≥0ˣ
  isProperMap_normHom := isProperMap_id
  normHom_sectionHom _ := rfl

@[simp, grind =]
theorem nnrealUnits_absVal (t : ℝ≥0ˣ) : nnrealUnits.absVal t = posRealVal t := rfl

/-- Canonical $\mathbb{R}_{>0}$-modulated structure on `K × ℝ≥0ˣ` for any compact commutative
topological group `K`. -/
def prodCompact (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] : ModulatedGroup (K × ℝ≥0ˣ) where
  normHom :=
    { toFun := Prod.snd
      map_one' := rfl
      map_mul' _ _ := rfl
      continuous_toFun := continuous_snd }
  sectionHom :=
    { toFun t := (1, t)
      map_one' := rfl
      map_mul' _ _ := by simp
      continuous_toFun := continuous_const.prodMk continuous_id }
  isProperMap_normHom := isProperMap_snd_of_compactSpace
  normHom_sectionHom _ := rfl

@[simp, grind =]
theorem prodCompact_absVal {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] (p : K × ℝ≥0ˣ) : (prodCompact K).absVal p = posRealVal p.2 := rfl

/-- Canonical $\mathbb{R}_{>0}$-modulated structure on the idele class group
`IdeleClassGroup (𝓞 K) K` of any number field `K`, using the idele class norm and the section at
an infinite place `w : NumberField.InfinitePlace K`. -/
def ideleClassGroup (K : Type*) [Field K] [NumberField K] (w : NumberField.InfinitePlace K) :
    ModulatedGroup (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K) where
  normHom :=
    { toMonoidHom := TauCeti.GlobalNumberFields.ideleClassNorm
      continuous_toFun := TauCeti.GlobalNumberFields.continuous_ideleClassNorm }
  sectionHom := TauCeti.GlobalNumberFields.ideleClassNormSection K w
  isProperMap_normHom := by
    let e := TauCeti.GlobalNumberFields.normOneProdEquiv (K := K) w
    have hcomp :
        (fun c : NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K ↦
            TauCeti.GlobalNumberFields.ideleClassNorm c) =
          Prod.snd ∘ e := funext fun c ↦ by simp [e]
    change IsProperMap (fun c ↦ TauCeti.GlobalNumberFields.ideleClassNorm c)
    rw [hcomp]
    exact isProperMap_snd_of_compactSpace.comp e.toHomeomorph.isProperMap
  normHom_sectionHom := TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection w

end ModulatedGroup

end ModulatedGroupDef

/-! ### Hardy–Sobolev weights and weighted $L^2$ measures on a modulated group -/

section HardySobolevWeights

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : ModulatedGroup G)

/-- The **Hardy–Sobolev weight** on a modulated group `G` associated with the compact interval
`I = [a, b]` and regularity index `s : ℝ`:
$$w_{[a,b],s}(g) = \max(|g|_G^{2a}, |g|_G^{2b}) \cdot (1 + (\log |g|_G)^2)^{s/2}.$$
For symmetric intervals `I = [-α, α]` (`a = -α`, `b = α`), this specializes directly to
$\max(|g|_G^{-2\alpha}, |g|_G^{2\alpha}) (1 + (\log |g|_G)^2)^{s/2}$. -/
def hardySobolevWeight (a b s : ℝ) (g : G) : ℝ :=
  max (M.absVal g ^ (2 * a)) (M.absVal g ^ (2 * b)) *
    (1 + (Real.log (M.absVal g)) ^ 2) ^ (s / 2)

/-- Definitional unfolding of `hardySobolevWeight`. -/
theorem hardySobolevWeight_def (a b s : ℝ) (g : G) :
    hardySobolevWeight M a b s g =
      max (M.absVal g ^ (2 * a)) (M.absVal g ^ (2 * b)) *
        (1 + (Real.log (M.absVal g)) ^ 2) ^ (s / 2) := rfl

/-- The **smooth Hardy–Sobolev weight** on a modulated group `G`:
$$\tilde w_{[a,b],s}(g) = (|g|_G^{2a} + |g|_G^{2b}) \cdot (1 + (\log |g|_G)^2)^{s/2}.$$ -/
def hardySobolevSmoothWeight (a b s : ℝ) (g : G) : ℝ :=
  (M.absVal g ^ (2 * a) + M.absVal g ^ (2 * b)) *
    (1 + (Real.log (M.absVal g)) ^ 2) ^ (s / 2)

/-- Definitional unfolding of `hardySobolevSmoothWeight`. -/
theorem hardySobolevSmoothWeight_def (a b s : ℝ) (g : G) :
    hardySobolevSmoothWeight M a b s g =
      (M.absVal g ^ (2 * a) + M.absVal g ^ (2 * b)) *
        (1 + (Real.log (M.absVal g)) ^ 2) ^ (s / 2) := rfl

/-- The **dual (reciprocal) Hardy–Sobolev weight** $w_{[a,b],s}(g)^{-1}$, which defines the
negative-regularity dual space $W_{[a,b]}^{-s}(G)$ in Proposition 9.2.2.11. -/
def hardySobolevInvWeight (a b s : ℝ) (g : G) : ℝ :=
  (hardySobolevWeight M a b s g)⁻¹

/-- Definitional unfolding of `hardySobolevInvWeight`. -/
theorem hardySobolevInvWeight_def (a b s : ℝ) (g : G) :
    hardySobolevInvWeight M a b s g = (hardySobolevWeight M a b s g)⁻¹ := rfl

/-- Strict positivity of `1 + (log |g|_G)^2`. -/
theorem one_add_log_absVal_sq_pos (g : G) :
    0 < 1 + (Real.log (M.absVal g)) ^ 2 := by
  positivity

/-- Strict positivity of the Hardy–Sobolev weight $w_{[a,b],s}(g)$ everywhere on $G$. -/
theorem hardySobolevWeight_pos (a b s : ℝ) (g : G) :
    0 < hardySobolevWeight M a b s g := by
  rw [hardySobolevWeight_def]
  refine mul_pos ?_ (Real.rpow_pos_of_pos (one_add_log_absVal_sq_pos M g) _)
  exact lt_max_of_lt_left (Real.rpow_pos_of_pos (M.absVal_pos g) _)

/-- Nonnegativity of `hardySobolevWeight`. -/
theorem hardySobolevWeight_nonneg (a b s : ℝ) (g : G) :
    0 ≤ hardySobolevWeight M a b s g :=
  (hardySobolevWeight_pos M a b s g).le

/-- Strict positivity of the smooth Hardy–Sobolev weight $\tilde w_{[a,b],s}(g)$. -/
theorem hardySobolevSmoothWeight_pos (a b s : ℝ) (g : G) :
    0 < hardySobolevSmoothWeight M a b s g := by
  rw [hardySobolevSmoothWeight_def]
  exact mul_pos (add_pos (Real.rpow_pos_of_pos (M.absVal_pos g) _)
    (Real.rpow_pos_of_pos (M.absVal_pos g) _))
    (Real.rpow_pos_of_pos (one_add_log_absVal_sq_pos M g) _)

/-- Strict positivity of the dual Hardy–Sobolev weight $w_{[a,b],s}(g)^{-1}$. -/
theorem hardySobolevInvWeight_pos (a b s : ℝ) (g : G) :
    0 < hardySobolevInvWeight M a b s g :=
  inv_pos.mpr (hardySobolevWeight_pos M a b s g)

/-- Two-sided equivalence between the max-weight and the smooth weight:
$$w_{[a,b],s}(g) \le \tilde w_{[a,b],s}(g) \le 2\,w_{[a,b],s}(g).$$ -/
theorem hardySobolevWeight_le_smoothWeight (a b s : ℝ) (g : G) :
    hardySobolevWeight M a b s g ≤ hardySobolevSmoothWeight M a b s g := by
  rw [hardySobolevWeight_def, hardySobolevSmoothWeight_def]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (one_add_log_absVal_sq_pos M g).le _)
  exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg (M.absVal_nonneg g) _))
    (le_add_of_nonneg_left (Real.rpow_nonneg (M.absVal_nonneg g) _))

/-- Upper comparison $\tilde w_{[a,b],s}(g) \le 2\,w_{[a,b],s}(g)$. -/
theorem hardySobolevSmoothWeight_le_two_mul_weight (a b s : ℝ) (g : G) :
    hardySobolevSmoothWeight M a b s g ≤ 2 * hardySobolevWeight M a b s g := by
  rw [hardySobolevSmoothWeight_def, hardySobolevWeight_def, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (one_add_log_absVal_sq_pos M g).le _)
  linarith [le_max_left (M.absVal g ^ (2 * a)) (M.absVal g ^ (2 * b)),
    le_max_right (M.absVal g ^ (2 * a)) (M.absVal g ^ (2 * b))]

/-- Monotonicity of `hardySobolevWeight` in the regularity parameter `s`. -/
theorem hardySobolevWeight_mono_s {a b s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (g : G) :
    hardySobolevWeight M a b s₁ g ≤ hardySobolevWeight M a b s₂ g := by
  rw [hardySobolevWeight_def, hardySobolevWeight_def]
  refine mul_le_mul_of_nonneg_left ?_
    (le_max_of_le_left (Real.rpow_nonneg (M.absVal_nonneg g) _))
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (Real.log (M.absVal g))])
    (by linarith)

/-- Monotonicity of `hardySobolevWeight` under interval enlargement $[a, b] \subseteq [a', b']$:
if $a' \le a \le b \le b'$, then $w_{[a,b],s}(g) \le w_{[a',b'],s}(g)$. -/
theorem hardySobolevWeight_mono_interval {a b a' b' s : ℝ}
    (ha : a' ≤ a) (hab : a ≤ b) (hb : b ≤ b') (g : G) :
    hardySobolevWeight M a b s g ≤ hardySobolevWeight M a' b' s g := by
  rw [hardySobolevWeight_def, hardySobolevWeight_def]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (one_add_log_absVal_sq_pos M g).le _)
  rcases le_or_gt 1 (M.absVal g) with hg | hg
  · refine max_le ?_ ?_
    · exact (Real.rpow_le_rpow_of_exponent_le hg (by linarith)).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le hg (by linarith)).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · exact (Real.rpow_le_rpow_of_exponent_ge (M.absVal_pos g) hg.le (by linarith)).trans
        (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge (M.absVal_pos g) hg.le (by linarith)).trans
        (le_max_left _ _)

/-- For any $\sigma \in [a, b]$, $|g|_G^{2\sigma} \le \max(|g|_G^{2a}, |g|_G^{2b})$. -/
theorem absVal_rpow_le_max_of_mem_Icc {a b σ : ℝ} (hσ : σ ∈ Set.Icc a b) (g : G) :
    M.absVal g ^ (2 * σ) ≤ max (M.absVal g ^ (2 * a)) (M.absVal g ^ (2 * b)) := by
  rcases le_or_gt 1 (M.absVal g) with hg | hg
  · exact (Real.rpow_le_rpow_of_exponent_le hg (by linarith [hσ.2])).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge (M.absVal_pos g) hg.le (by linarith [hσ.1])).trans
      (le_max_left _ _)

/-- Exact identity for the product of the weight and its reciprocal:
$w_{[a,b],s}(g) \cdot w_{[a,b],s}(g)^{-1} = 1$. -/
@[simp]
theorem hardySobolevWeight_mul_invWeight (a b s : ℝ) (g : G) :
    hardySobolevWeight M a b s g * hardySobolevInvWeight M a b s g = 1 :=
  mul_inv_cancel₀ (hardySobolevWeight_pos M a b s g).ne'

/-- Explicit formula for the reciprocal weight:
$w_{[a,b],s}(g)^{-1} = \min(|g|_G^{-2a}, |g|_G^{-2b}) \cdot (1 + (\log |g|_G)^2)^{-s/2}$. -/
theorem hardySobolevInvWeight_eq_min (a b s : ℝ) (g : G) :
    hardySobolevInvWeight M a b s g =
      min (M.absVal g ^ (-(2 * a))) (M.absVal g ^ (-(2 * b))) *
        (1 + (Real.log (M.absVal g)) ^ 2) ^ (-(s / 2)) := by
  rw [hardySobolevInvWeight_def, hardySobolevWeight_def, mul_inv,
    ← Real.rpow_neg (one_add_log_absVal_sq_pos M g).le]
  congr 1
  rw [Real.rpow_neg (M.absVal_nonneg g), Real.rpow_neg (M.absVal_nonneg g)]
  rcases le_total (M.absVal g ^ (2 * a)) (M.absVal g ^ (2 * b)) with h | h
  · rw [max_eq_right h, min_eq_right (inv_anti₀ (Real.rpow_pos_of_pos (M.absVal_pos g) _) h)]
  · rw [max_eq_left h, min_eq_left (inv_anti₀ (Real.rpow_pos_of_pos (M.absVal_pos g) _) h)]

/-- Continuity of `hardySobolevWeight M a b s`. -/
@[fun_prop]
theorem continuous_hardySobolevWeight (a b s : ℝ) :
    Continuous (hardySobolevWeight M a b s) := by
  unfold hardySobolevWeight
  have h1 : Continuous fun g : G ↦ M.absVal g ^ (2 * a) :=
    M.continuous_absVal.rpow_const fun g ↦ Or.inl (M.absVal_ne_zero g)
  have h2 : Continuous fun g : G ↦ M.absVal g ^ (2 * b) :=
    M.continuous_absVal.rpow_const fun g ↦ Or.inl (M.absVal_ne_zero g)
  have h3 : Continuous fun g : G ↦ (1 + (Real.log (M.absVal g)) ^ 2) ^ (s / 2) :=
    (continuous_const.add ((M.continuous_absVal.log fun g ↦ M.absVal_ne_zero g).pow 2)).rpow_const
      fun g ↦ Or.inl (one_add_log_absVal_sq_pos M g).ne'
  exact (h1.max h2).mul h3

/-- Continuity of `hardySobolevSmoothWeight M a b s`. -/
@[fun_prop]
theorem continuous_hardySobolevSmoothWeight (a b s : ℝ) :
    Continuous (hardySobolevSmoothWeight M a b s) := by
  unfold hardySobolevSmoothWeight
  have h1 : Continuous fun g : G ↦ M.absVal g ^ (2 * a) :=
    M.continuous_absVal.rpow_const fun g ↦ Or.inl (M.absVal_ne_zero g)
  have h2 : Continuous fun g : G ↦ M.absVal g ^ (2 * b) :=
    M.continuous_absVal.rpow_const fun g ↦ Or.inl (M.absVal_ne_zero g)
  have h3 : Continuous fun g : G ↦ (1 + (Real.log (M.absVal g)) ^ 2) ^ (s / 2) :=
    (continuous_const.add ((M.continuous_absVal.log fun g ↦ M.absVal_ne_zero g).pow 2)).rpow_const
      fun g ↦ Or.inl (one_add_log_absVal_sq_pos M g).ne'
  exact (h1.add h2).mul h3

/-- Continuity of `hardySobolevInvWeight M a b s`. -/
@[fun_prop]
theorem continuous_hardySobolevInvWeight (a b s : ℝ) :
    Continuous (hardySobolevInvWeight M a b s) :=
  (continuous_hardySobolevWeight M a b s).inv₀ fun g ↦ (hardySobolevWeight_pos M a b s g).ne'

/-- Measurability of `hardySobolevWeight M a b s`. -/
@[fun_prop]
theorem measurable_hardySobolevWeight [MeasurableSpace G] [BorelSpace G] (a b s : ℝ) :
    Measurable (hardySobolevWeight M a b s) :=
  (continuous_hardySobolevWeight M a b s).measurable

/-- Measurability of `hardySobolevSmoothWeight M a b s`. -/
@[fun_prop]
theorem measurable_hardySobolevSmoothWeight [MeasurableSpace G] [BorelSpace G] (a b s : ℝ) :
    Measurable (hardySobolevSmoothWeight M a b s) :=
  (continuous_hardySobolevSmoothWeight M a b s).measurable

/-- Measurability of `hardySobolevInvWeight M a b s`. -/
@[fun_prop]
theorem measurable_hardySobolevInvWeight [MeasurableSpace G] [BorelSpace G] (a b s : ℝ) :
    Measurable (hardySobolevInvWeight M a b s) :=
  (continuous_hardySobolevInvWeight M a b s).measurable

/-! ### Weighted measures and Hardy–Sobolev spaces $W_{[a,b]}^s(G)$ -/

section WeightedMeasures

variable [MeasurableSpace G] (μ : Measure G)

/-- Weighted measure $w_{[a,b],s}(g)\,d\mu(g)$ defining the Hardy–Sobolev space $W_{[a,b]}^s(G)$. -/
def hardySobolevMeasure (a b s : ℝ) : Measure G :=
  μ.withDensity fun g ↦ ENNReal.ofReal (hardySobolevWeight M a b s g)

/-- Definitional unfolding of `hardySobolevMeasure`. -/
theorem hardySobolevMeasure_def (a b s : ℝ) :
    hardySobolevMeasure M μ a b s =
      μ.withDensity fun g ↦ ENNReal.ofReal (hardySobolevWeight M a b s g) := rfl

/-- Weighted measure $\tilde w_{[a,b],s}(g)\,d\mu(g)$ using the smooth Hardy–Sobolev weight. -/
def hardySobolevSmoothMeasure (a b s : ℝ) : Measure G :=
  μ.withDensity fun g ↦ ENNReal.ofReal (hardySobolevSmoothWeight M a b s g)

/-- Definitional unfolding of `hardySobolevSmoothMeasure`. -/
theorem hardySobolevSmoothMeasure_def (a b s : ℝ) :
    hardySobolevSmoothMeasure M μ a b s =
      μ.withDensity fun g ↦ ENNReal.ofReal (hardySobolevSmoothWeight M a b s g) := rfl

/-- Weighted measure $w_{[a,b],s}(g)^{-1}\,d\mu(g)$ defining the dual Hardy–Sobolev space
$W_{[a,b]}^{-s}(G)$ of Proposition 9.2.2.11. -/
def hardySobolevDualMeasure (a b s : ℝ) : Measure G :=
  μ.withDensity fun g ↦ ENNReal.ofReal (hardySobolevInvWeight M a b s g)

/-- Definitional unfolding of `hardySobolevDualMeasure`. -/
theorem hardySobolevDualMeasure_def (a b s : ℝ) :
    hardySobolevDualMeasure M μ a b s =
      μ.withDensity fun g ↦ ENNReal.ofReal (hardySobolevInvWeight M a b s g) := rfl

/-- The **Hardy–Sobolev Hilbert space** $W_{[a,b]}^s(G) = L^2(G, w_{[a,b],s}\,d\mu)$ for a compact
interval $[a, b]$ and regularity $s \in \mathbb{R}$. -/
abbrev HardySobolevSpace (a b s : ℝ) : Type _ :=
  Lp ℂ 2 (hardySobolevMeasure M μ a b s)

/-- The **smooth-weight Hardy–Sobolev Hilbert space** $L^2(G, \tilde w_{[a,b],s}\,d\mu)$. -/
abbrev HardySobolevSmoothSpace (a b s : ℝ) : Type _ :=
  Lp ℂ 2 (hardySobolevSmoothMeasure M μ a b s)

/-- The **dual Hardy–Sobolev Hilbert space** $W_{[a,b]}^{-s}(G) = L^2(G, w_{[a,b],s}^{-1}\,d\mu)$
from Proposition 9.2.2.11. -/
abbrev HardySobolevDualSpace (a b s : ℝ) : Type _ :=
  Lp ℂ 2 (hardySobolevDualMeasure M μ a b s)

/-- Exact $L^2$ norm comparison between the max-weight and smooth-weight Hardy–Sobolev seminorms:
`eLpNorm f 2 (hardySobolevMeasure M μ a b s) ≤
  eLpNorm f 2 (hardySobolevSmoothMeasure M μ a b s)`. -/
theorem eLpNorm_hardySobolev_le_smooth (a b s : ℝ) {f : G → ℂ} :
    eLpNorm f 2 (hardySobolevMeasure M μ a b s) ≤
      eLpNorm f 2 (hardySobolevSmoothMeasure M μ a b s) := by
  refine eLpNorm_mono_measure f (withDensity_mono ?_)
  exact ae_of_all _ fun g ↦ ENNReal.ofReal_le_ofReal (hardySobolevWeight_le_smoothWeight M a b s g)

/-- Extended-real Hardy–Sobolev energy on $[a, b]$:
$$\mathcal{E}_{[a,b],s}(\phi) = \int_G |\phi(g)|^2\,w_{[a,b],s}(g)\,d\mu(g).$$ -/
def hardySobolevEnergy (a b s : ℝ) (φ : G → ℂ) : ℝ≥0∞ :=
  ∫⁻ g : G, ENNReal.ofReal (‖φ g‖ ^ 2 * hardySobolevWeight M a b s g) ∂μ

/-- Definitional unfolding of `hardySobolevEnergy`. -/
theorem hardySobolevEnergy_def (a b s : ℝ) (φ : G → ℂ) :
    hardySobolevEnergy M μ a b s φ =
      ∫⁻ g : G, ENNReal.ofReal (‖φ g‖ ^ 2 * hardySobolevWeight M a b s g) ∂μ := rfl

/-- Single-abscissa Hardy–Sobolev energy at $\sigma \in \mathbb{R}$:
$$\mathcal{E}_{\sigma,s}(\phi) = \int_G |\phi(g)|^2 |g|_G^{2\sigma}
  (1 + (\log |g|_G)^2)^{s/2}\,d\mu(g).$$ -/
def hardySobolevLineEnergy (σ s : ℝ) (φ : G → ℂ) : ℝ≥0∞ :=
  hardySobolevEnergy M μ σ σ s φ

/-- Pointwise formula for the single-abscissa energy. -/
theorem hardySobolevLineEnergy_eq (σ s : ℝ) (φ : G → ℂ) :
    hardySobolevLineEnergy M μ σ s φ =
      ∫⁻ g : G, ENNReal.ofReal (‖φ g‖ ^ 2 *
        (M.absVal g ^ (2 * σ) * (1 + (Real.log (M.absVal g)) ^ 2) ^ (s / 2))) ∂μ := by
  simp [hardySobolevLineEnergy, hardySobolevEnergy_def, hardySobolevWeight_def]

/-- Lower comparison on any compact interval $[a, b]$:
$\sup_{\sigma \in [a, b]} \mathcal{E}_{\sigma,s}(\phi) \le \mathcal{E}_{[a,b],s}(\phi)$. -/
theorem iSup_lineEnergy_le_hardySobolevEnergy {a b s : ℝ} (φ : G → ℂ) :
    (⨆ σ : Set.Icc a b, hardySobolevLineEnergy M μ σ.1 s φ) ≤
      hardySobolevEnergy M μ a b s φ := by
  refine iSup_le fun ⟨σ, hσ⟩ ↦ ?_
  rw [hardySobolevLineEnergy_eq, hardySobolevEnergy_def]
  refine lintegral_mono fun g ↦ ENNReal.ofReal_le_ofReal ?_
  rw [hardySobolevWeight_def]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (absVal_rpow_le_max_of_mem_Icc M hσ g)
      (Real.rpow_nonneg (one_add_log_absVal_sq_pos M g).le _))
    (sq_nonneg _)

/-- Half-line energy comparison for $I = [a, +\infty)$ (Lemma 9.2.2.10(3a)). -/
theorem hardySobolevNormSq_Ici (a s : ℝ) (φ : G → ℂ) :
    (⨆ σ : Set.Ici a, hardySobolevLineEnergy M μ σ.1 s φ) ≤
      (⨆ σ : Set.Ici a, hardySobolevEnergy M μ a σ.1 s φ) := by
  refine iSup_le fun ⟨σ, hσ⟩ ↦ ?_
  refine le_iSup_of_le ⟨σ, hσ⟩ ?_
  exact le_trans (le_iSup_of_le ⟨σ, ⟨hσ, le_rfl⟩⟩ le_rfl)
    (iSup_lineEnergy_le_hardySobolevEnergy M μ φ)

/-- Half-line energy comparison for $I = (-\infty, b]$ (Lemma 9.2.2.10(3b)). -/
theorem hardySobolevNormSq_Iic (b s : ℝ) (φ : G → ℂ) :
    (⨆ σ : Set.Iic b, hardySobolevLineEnergy M μ σ.1 s φ) ≤
      (⨆ σ : Set.Iic b, hardySobolevEnergy M μ σ.1 b s φ) := by
  refine iSup_le fun ⟨σ, hσ⟩ ↦ ?_
  refine le_iSup_of_le ⟨σ, hσ⟩ ?_
  exact le_trans (le_iSup_of_le ⟨σ, ⟨le_rfl, hσ⟩⟩ le_rfl)
    (iSup_lineEnergy_le_hardySobolevEnergy M μ φ)

end WeightedMeasures

section WeightedSpaces

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G)

/-- Because $w_{[a,b],s} > 0$ everywhere on $G$, `hardySobolevMeasure` has the same null sets as
`μ`. -/
theorem ae_hardySobolevMeasure_iff {a b s : ℝ} {p : G → Prop} :
    (∀ᵐ g ∂hardySobolevMeasure M μ a b s, p g) ↔ ∀ᵐ g ∂μ, p g := by
  rw [hardySobolevMeasure_def,
    ae_withDensity_iff (measurable_hardySobolevWeight M a b s).ennreal_ofReal]
  refine ⟨fun h ↦ h.mono fun g hg ↦ hg (ENNReal.ofReal_pos.mpr
    (hardySobolevWeight_pos M a b s g)).ne', fun h ↦ h.mono fun _ hg _ ↦ hg⟩

/-- Because $w_{[a,b],s}^{-1} > 0$ everywhere on $G$, `hardySobolevDualMeasure` has the same null
sets as `μ`. -/
theorem ae_hardySobolevDualMeasure_iff {a b s : ℝ} {p : G → Prop} :
    (∀ᵐ g ∂hardySobolevDualMeasure M μ a b s, p g) ↔ ∀ᵐ g ∂μ, p g := by
  rw [hardySobolevDualMeasure_def,
    ae_withDensity_iff (measurable_hardySobolevInvWeight M a b s).ennreal_ofReal]
  refine ⟨fun h ↦ h.mono fun g hg ↦ hg (ENNReal.ofReal_pos.mpr
    (hardySobolevInvWeight_pos M a b s g)).ne', fun h ↦ h.mono fun _ hg _ ↦ hg⟩

/-- Because $\tilde w_{[a,b],s} > 0$ everywhere on $G$, `hardySobolevSmoothMeasure` has the same
null sets as `μ`. -/
theorem ae_hardySobolevSmoothMeasure_iff {a b s : ℝ} {p : G → Prop} :
    (∀ᵐ g ∂hardySobolevSmoothMeasure M μ a b s, p g) ↔ ∀ᵐ g ∂μ, p g := by
  rw [hardySobolevSmoothMeasure_def,
    ae_withDensity_iff (measurable_hardySobolevSmoothWeight M a b s).ennreal_ofReal]
  refine ⟨fun h ↦ h.mono fun g hg ↦ hg (ENNReal.ofReal_pos.mpr
    (hardySobolevSmoothWeight_pos M a b s g)).ne', fun h ↦ h.mono fun _ hg _ ↦ hg⟩

/-- Isometric weight-removal equivalence $W_{[a,b]}^s(G) \simeqₗᵢ[ℂ] L^2(G, \mu)$ sending
$f \mapsto \sqrt{w_{[a,b],s}} \cdot f$. -/
def hardySobolevWeightEquiv (a b s : ℝ) :
    HardySobolevSpace M μ a b s ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  TauCeti.weightL2Isometry ℂ μ (hardySobolevWeight M a b s)
    (ae_of_all _ (hardySobolevWeight_pos M a b s))
    (measurable_hardySobolevWeight M a b s).aemeasurable

/-- Almost-everywhere evaluation of `hardySobolevWeightEquiv`. -/
theorem coeFn_hardySobolevWeightEquiv (a b s : ℝ) (f : HardySobolevSpace M μ a b s) :
    (hardySobolevWeightEquiv M μ a b s f : G → ℂ) =ᵐ[μ]
      fun g : G ↦ Real.sqrt (hardySobolevWeight M a b s g) • (f : G → ℂ) g :=
  TauCeti.coeFn_weightL2Isometry ℂ μ (hardySobolevWeight M a b s)
    (ae_of_all _ (hardySobolevWeight_pos M a b s))
    (measurable_hardySobolevWeight M a b s).aemeasurable f

/-- Isometric weight-removal equivalence $W_{[a,b]}^{-s}(G) \simeqₗᵢ[ℂ] L^2(G, \mu)$ sending
$f \mapsto w_{[a,b],s}^{-1/2} \cdot f$. -/
def hardySobolevDualWeightEquiv (a b s : ℝ) :
    HardySobolevDualSpace M μ a b s ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  TauCeti.weightL2Isometry ℂ μ (hardySobolevInvWeight M a b s)
    (ae_of_all _ (hardySobolevInvWeight_pos M a b s))
    (measurable_hardySobolevInvWeight M a b s).aemeasurable

/-- Almost-everywhere evaluation of `hardySobolevDualWeightEquiv`. -/
theorem coeFn_hardySobolevDualWeightEquiv (a b s : ℝ) (f : HardySobolevDualSpace M μ a b s) :
    (hardySobolevDualWeightEquiv M μ a b s f : G → ℂ) =ᵐ[μ]
      fun g : G ↦ Real.sqrt (hardySobolevInvWeight M a b s g) • (f : G → ℂ) g :=
  TauCeti.coeFn_weightL2Isometry ℂ μ (hardySobolevInvWeight M a b s)
    (ae_of_all _ (hardySobolevInvWeight_pos M a b s))
    (measurable_hardySobolevInvWeight M a b s).aemeasurable f

/-- Isometric weight-removal equivalence for the smooth-weight space onto $L^2(G, \mu)$. -/
def hardySobolevSmoothWeightEquiv (a b s : ℝ) :
    HardySobolevSmoothSpace M μ a b s ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  TauCeti.weightL2Isometry ℂ μ (hardySobolevSmoothWeight M a b s)
    (ae_of_all _ (hardySobolevSmoothWeight_pos M a b s))
    (measurable_hardySobolevSmoothWeight M a b s).aemeasurable

/-- Upper comparison between the smooth-weight and max-weight Hardy–Sobolev seminorms:
`eLpNorm f 2 (hardySobolevSmoothMeasure M μ a b s) ≤
  ENNReal.ofReal (Real.sqrt 2) * eLpNorm f 2 (hardySobolevMeasure M μ a b s)`. -/
theorem eLpNorm_hardySobolevSmooth_le (a b s : ℝ) {f : G → ℂ} :
    eLpNorm f 2 (hardySobolevSmoothMeasure M μ a b s) ≤
      ENNReal.ofReal (Real.sqrt 2) * eLpNorm f 2 (hardySobolevMeasure M μ a b s) := by
  have hle : hardySobolevSmoothMeasure M μ a b s ≤
      (2 : ℝ≥0∞) • hardySobolevMeasure M μ a b s := by
    rw [hardySobolevSmoothMeasure_def, hardySobolevMeasure_def,
      ← withDensity_smul _ (measurable_hardySobolevWeight M a b s).ennreal_ofReal]
    refine withDensity_mono (ae_of_all _ fun g ↦ ?_)
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (hardySobolevWeight M a b s g) =
        ENNReal.ofReal (2 * hardySobolevWeight M a b s g) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    simpa only [Pi.smul_apply, smul_eq_mul, h2] using
      ENNReal.ofReal_le_ofReal (hardySobolevSmoothWeight_le_two_mul_weight M a b s g)
  refine (eLpNorm_mono_measure f hle).trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  change (2 : ℝ≥0∞) ^ ((1 / 2 : ℝ≥0∞).toReal) * eLpNorm f 2 (hardySobolevMeasure M μ a b s) = _
  congr 1
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [hhalf, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
private lemma norm_sq_Lp_eq_integral (u : Lp ℂ 2 μ) :
    ‖u‖ ^ 2 = ∫ g : G, ‖(u : G → ℂ) g‖ ^ 2 ∂μ := by
  have h := L2.inner_def (𝕜 := ℂ) u u
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
  have h1 : (fun g : G ↦ ⟪(u : G → ℂ) g, (u : G → ℂ) g⟫_ℂ) =
      fun g : G ↦ ((‖(u : G → ℂ) g‖ ^ 2 : ℝ) : ℂ) := by
    ext g
    simp
  rw [h1, integral_complex_ofReal] at h
  have hre := congrArg Complex.re h
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre

/-- Exact integral formula for the squared norm of an element `f ∈ W_{[a,b]}^s(G)`
(Lemma 9.2.2.10(2)):
$$\|f\|_{[a,b],s}^2 = \int_G |f(g)|^2 \max(|g|_G^{2a}, |g|_G^{2b})
  (1 + (\log |g|_G)^2)^{s/2}\,d\mu(g).$$ -/
theorem hardySobolevNormSq_compact (a b s : ℝ) (f : HardySobolevSpace M μ a b s) :
    ‖f‖ ^ 2 = ∫ g : G, ‖(f : G → ℂ) g‖ ^ 2 * hardySobolevWeight M a b s g ∂μ := by
  rw [← (hardySobolevWeightEquiv M μ a b s).norm_map f, norm_sq_Lp_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hardySobolevWeightEquiv M μ a b s f] with g hg
  rw [hg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hardySobolevWeight_nonneg M a b s g), mul_comm]

/-- Exact integral formula for the squared norm of an element `f ∈ W_{[a,b]}^{-s}(G)`
(Proposition 9.2.2.11):
$$\|f\|_{[a,b],-s}^2 = \int_G |f(g)|^2\,w_{[a,b],s}(g)^{-1}\,d\mu(g).$$ -/
theorem hardySobolevDualNormSq_compact (a b s : ℝ) (f : HardySobolevDualSpace M μ a b s) :
    ‖f‖ ^ 2 = ∫ g : G, ‖(f : G → ℂ) g‖ ^ 2 * hardySobolevInvWeight M a b s g ∂μ := by
  rw [← (hardySobolevDualWeightEquiv M μ a b s).norm_map f, norm_sq_Lp_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hardySobolevDualWeightEquiv M μ a b s f] with g hg
  rw [hg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hardySobolevInvWeight_pos M a b s g).le, mul_comm]

/-- Upper bound $\mathcal{E}_{[a,b],s}(\phi) \le \mathcal{E}_{a,s}(\phi) + \mathcal{E}_{b,s}(\phi)$
when $\phi$ is measurable. -/
theorem hardySobolevEnergy_le_add_endpoints {a b s : ℝ} {φ : G → ℂ}
    (hφ : Measurable φ) :
    hardySobolevEnergy M μ a b s φ ≤
      hardySobolevLineEnergy M μ a s φ + hardySobolevLineEnergy M μ b s φ := by
  rw [hardySobolevEnergy_def, hardySobolevLineEnergy_eq, hardySobolevLineEnergy_eq,
    ← lintegral_add_left]
  · refine lintegral_mono fun g ↦ ?_
    have hnn_a : 0 ≤ ‖φ g‖ ^ 2 * (M.absVal g ^ (2 * a) *
        (1 + (Real.log (M.absVal g)) ^ 2) ^ (s / 2)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg (M.absVal_nonneg g) _)
        (Real.rpow_nonneg (one_add_log_absVal_sq_pos M g).le _))
    have hnn_b : 0 ≤ ‖φ g‖ ^ 2 * (M.absVal g ^ (2 * b) *
        (1 + (Real.log (M.absVal g)) ^ 2) ^ (s / 2)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg (M.absVal_nonneg g) _)
        (Real.rpow_nonneg (one_add_log_absVal_sq_pos M g).le _))
    rw [← ENNReal.ofReal_add hnn_a hnn_b]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle := hardySobolevWeight_le_smoothWeight M a b s g
    rw [hardySobolevSmoothWeight_def] at hle
    calc ‖φ g‖ ^ 2 * hardySobolevWeight M a b s g
        ≤ ‖φ g‖ ^ 2 * ((M.absVal g ^ (2 * a) + M.absVal g ^ (2 * b)) *
            (1 + (Real.log (M.absVal g)) ^ 2) ^ (s / 2)) :=
          mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = ‖φ g‖ ^ 2 * (M.absVal g ^ (2 * a) * (1 + (Real.log (M.absVal g)) ^ 2) ^ (s / 2)) +
          ‖φ g‖ ^ 2 * (M.absVal g ^ (2 * b) * (1 + (Real.log (M.absVal g)) ^ 2) ^ (s / 2)) := by
          ring
  · exact ((hφ.norm.pow_const 2).mul
      ((M.measurable_absVal.pow_const _).mul
        ((measurable_const.add
          ((M.measurable_absVal.log).pow_const 2)).pow_const _))).ennreal_ofReal

/-- Upper comparison for $I = [a, +\infty)$ (Lemma 9.2.2.10(3a)). -/
theorem hardySobolevNormSq_Ici_le (a s : ℝ) {φ : G → ℂ} (hφ : Measurable φ) :
    (⨆ σ : Set.Ici a, hardySobolevEnergy M μ a σ.1 s φ) ≤
      2 * (⨆ σ : Set.Ici a, hardySobolevLineEnergy M μ σ.1 s φ) := by
  refine iSup_le fun ⟨σ, hσ⟩ ↦ ?_
  refine (hardySobolevEnergy_le_add_endpoints M μ hφ).trans ?_
  have h1 : hardySobolevLineEnergy M μ a s φ ≤
      ⨆ τ : Set.Ici a, hardySobolevLineEnergy M μ τ.1 s φ :=
    le_iSup_of_le ⟨a, le_rfl⟩ le_rfl
  have h2 : hardySobolevLineEnergy M μ σ s φ ≤
      ⨆ τ : Set.Ici a, hardySobolevLineEnergy M μ τ.1 s φ :=
    le_iSup_of_le ⟨σ, hσ⟩ le_rfl
  calc hardySobolevLineEnergy M μ a s φ + hardySobolevLineEnergy M μ σ s φ
      ≤ (⨆ τ : Set.Ici a, hardySobolevLineEnergy M μ τ.1 s φ) +
          (⨆ τ : Set.Ici a, hardySobolevLineEnergy M μ τ.1 s φ) := add_le_add h1 h2
    _ = 2 * (⨆ τ : Set.Ici a, hardySobolevLineEnergy M μ τ.1 s φ) := (two_mul _).symm

/-- Upper comparison for $I = (-\infty, b]$ (Lemma 9.2.2.10(3b)). -/
theorem hardySobolevNormSq_Iic_le (b s : ℝ) {φ : G → ℂ} (hφ : Measurable φ) :
    (⨆ σ : Set.Iic b, hardySobolevEnergy M μ σ.1 b s φ) ≤
      2 * (⨆ σ : Set.Iic b, hardySobolevLineEnergy M μ σ.1 s φ) := by
  refine iSup_le fun ⟨σ, hσ⟩ ↦ ?_
  refine (hardySobolevEnergy_le_add_endpoints M μ hφ).trans ?_
  have h1 : hardySobolevLineEnergy M μ σ s φ ≤
      ⨆ τ : Set.Iic b, hardySobolevLineEnergy M μ τ.1 s φ :=
    le_iSup_of_le ⟨σ, hσ⟩ le_rfl
  have h2 : hardySobolevLineEnergy M μ b s φ ≤
      ⨆ τ : Set.Iic b, hardySobolevLineEnergy M μ τ.1 s φ :=
    le_iSup_of_le ⟨b, le_rfl⟩ le_rfl
  calc hardySobolevLineEnergy M μ σ s φ + hardySobolevLineEnergy M μ b s φ
      ≤ (⨆ τ : Set.Iic b, hardySobolevLineEnergy M μ τ.1 s φ) +
          (⨆ τ : Set.Iic b, hardySobolevLineEnergy M μ τ.1 s φ) := add_le_add h1 h2
    _ = 2 * (⨆ τ : Set.Iic b, hardySobolevLineEnergy M μ τ.1 s φ) := (two_mul _).symm

end WeightedSpaces

end HardySobolevWeights

end HarmonicAnalysis
