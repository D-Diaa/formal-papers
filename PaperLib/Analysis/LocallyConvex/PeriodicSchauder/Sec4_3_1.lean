/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.Maps.Proper.Basic
public import PaperLib.MeasureTheory.Measure.ChoksiContent
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
public import TauCeti.RepresentationTheory.Continuous.Unitary.OneParameter
public import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous

import Mathlib.LinearAlgebra.Countable
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Strong Continuity and Unitarity for Modulated Locally Compact Abelian Groups

Let $G$ be a second-countable locally compact Hausdorff abelian group equipped with a continuous
proper surjective module homomorphism $|\cdot|_G : G \to \mathbb{R}_{>0}$ (`ℝ≥0ˣ`), with compact
kernel $G_1 = \ker |\cdot|_G$, and a Haar measure $\nu$ on $G$.

This file develops the Hilbert-space and representation-theoretic foundations for the left-regular
representation $\rho_G$ of $G$ on $L^2(G, \nu)$ and its $G_1$-isotypic subspaces:

1. **$\mathbb{R}_{>0}$-modulated groups** (`HarmonicAnalysis.IsModulatedHom`): a continuous
   proper surjective homomorphism $m : G \to \mathbb{R}_{>0}$ whose kernel $G_1 = \ker m$ is
   compact, together with the topological group splitting $G \simeq G_1 \times \mathbb{R}_{>0}$
   induced by any continuous homomorphic section $\tau : \mathbb{R}_{>0} \to G$, and the converse
   criterion from compactness of $\ker m$ and existence of a continuous section.
2. **Regularity and $\sigma$-finiteness of Haar measure**: on any second-countable locally compact
   Hausdorff Borel group $G$, every Haar measure $\nu$ is regular, inner regular, Radon Borel
   (`MeasureTheory.IsRadonBorelMeasure`), finite on compact sets, and $\sigma$-finite.
3. **Compactly supported continuous functions inside $L^2(G, \nu)$**: the canonical
   $\mathbb{C}$-linear embedding `HarmonicAnalysis.ccToL2` of $C_c(G, \mathbb{C})$ into
   $L^2(G, \nu)$ is injective with dense range, and intertwines left translation
   `HarmonicAnalysis.leftTranslateCc` on $C_c(G, \mathbb{C})$ with
   `MeasureTheory.Measure.leftRegular`.
4. **Strong continuity, unitarity, and unique extension**:
   - $L^2(G, \nu)$ is a nontrivial separable, second-countable complex Hilbert space;
   - left translation preserves the $L^2$ inner product and $L^2$ norm, has operator norm $1$, and
     extends uniquely by density from $C_c(G, \mathbb{C})$ to a strongly continuous unitary
     representation $\rho_G = \nu.\mathrm{leftRegular}\ \mathbb{C}\ \mathbb{C}\ 2$ which is
     continuous into the strong operator topology (`PointwiseConvergenceCLM`) and jointly
     continuous on $G \times L^2(G, \nu)$;
   - any continuous homomorphic section $\tau : \mathbb{R}_{>0} \to G$ induces a strongly
     continuous, SOT-continuous, and jointly continuous unitary representation
     `HarmonicAnalysis.sectionLeftRegular` of $\mathbb{R}_{>0}$, together with the associated
     unitary one-parameter $C_0$-group via $\exp : \mathbb{R} \xrightarrow{\sim} \mathbb{R}_{>0}$.
5. **$G_1$-isotypic subspaces**: for any subgroup $G_1 \le G$ and continuous character
   $\omega \in \widehat{G_1}$, the isotypic subspace `HarmonicAnalysis.isotypicSubspace`
   $$R(G)(\omega) = \{\phi \in L^2(G, \nu) : \forall g \in G_1,\ \rho_G(g)\phi = \omega(g)\phi\}$$
   is a closed, $G$-invariant, complete, separable complex Hilbert subspace carrying strongly
   continuous unitary restrictions of $\rho_G$ and $U_{G,\tau}$, and distinct characters yield
   mutually orthogonal subspaces.
6. **Concrete arithmetic and geometric instances**:
   - $\mathbb{R}_{>0}$ (`ℝ≥0ˣ`) with the identity module;
   - $\mathbb{T} \times \mathbb{R}_{>0}$ (`Circle × ℝ≥0ˣ`) with explicit nontrivial isotypic
     vectors for every character $z \mapsto z^n$ ($n \in \mathbb{Z}$);
   - the idele class group $C_K = \mathrm{IdeleClassGroup}\ (\mathcal{O}_K)\ K$ of every number
     field $K$, proving `secondCountableTopology_ideleClassGroup`, `isModulatedHom_ideleClassNorm`,
     and existence of continuous sections via `TauCeti.GlobalNumberFields.ideleClassNormSection`.

## Main definitions

* `HarmonicAnalysis.IsModulatedHom`: predicate stating that a continuous homomorphism
  $m : G \to \mathbb{R}_{>0}$ is proper and surjective.
* `HarmonicAnalysis.ccToL2`: canonical $\mathbb{C}$-linear embedding
  $C_c(G, \mathbb{C}) \to L^2(G, \nu)$.
* `HarmonicAnalysis.leftTranslateCc`: left-translation action of $G$ on $C_c(G, \mathbb{C})$.
* `HarmonicAnalysis.sectionLeftRegular`: the induced unitary representation $U_{G,\tau}$ of
  $\mathbb{R}_{>0}$ along a continuous homomorphic section $\tau : \mathbb{R}_{>0} \to G$.
* `HarmonicAnalysis.expToPosReal`: the continuous isomorphism `Multiplicative ℝ →ₜ* ℝ≥0ˣ`
  given by $x \mapsto \exp x$.
* `HarmonicAnalysis.isotypicSubspace`: the closed $G_1$-isotypic subspace $R(G)(\omega)$ inside
  $L^2(G, \nu)$ for a continuous character $\omega : \widehat{G_1}$.
* `HarmonicAnalysis.isotypicLeftRegular`, `HarmonicAnalysis.isotypicSectionLeftRegular`:
  restrictions of $\rho_G$ and $U_{G,\tau}$ to $R(G)(\omega)$.

## Main statements

* `HarmonicAnalysis.isCompact_ker_of_isModulatedHom`,
  `HarmonicAnalysis.isModulatedHom_of_compact_ker_of_rightInverse`: equivalence between
  properness/surjectivity of $m$ and compactness of $\ker m$ in the presence of a section.
* `HarmonicAnalysis.regular_haar`, `HarmonicAnalysis.isRadonBorelMeasure_haar`,
  `HarmonicAnalysis.sigmaFinite_haar`: regularity, Radon, and $\sigma$-finiteness of Haar measure.
* `HarmonicAnalysis.injective_ccToL2`, `HarmonicAnalysis.denseRange_ccToL2`: $C_c(G, \mathbb{C})$
  embeds injectively with dense range in $L^2(G, \nu)$.
* `HarmonicAnalysis.separableSpace_L2_haar`, `HarmonicAnalysis.nontrivial_L2_haar`:
  separability and nontriviality of $L^2(G, \nu)$.
* `HarmonicAnalysis.inner_leftRegular_apply`, `HarmonicAnalysis.opNorm_leftRegular_eq_one`,
  `HarmonicAnalysis.continuous_toPointwiseConvergenceCLM_leftRegular`,
  `HarmonicAnalysis.continuous_leftRegular_prod`,
  `HarmonicAnalysis.existsUnique_leftRegular_extension`: unitarity, operator norm, strong/SOT/joint
  continuity, and unique extension from $C_c(G, \mathbb{C})$.
* `HarmonicAnalysis.isUnitary_sectionLeftRegular`,
  `HarmonicAnalysis.continuous_sectionLeftRegular_apply`,
  `HarmonicAnalysis.continuous_toPointwiseConvergenceCLM_sectionLeftRegular`,
  `HarmonicAnalysis.continuous_sectionLeftRegular_prod`,
  `HarmonicAnalysis.isUnitary_sectionOneParameterGroup`: strong continuity and unitarity of
  $U_{G,\tau}$ and its one-parameter $C_0$-group.
* `HarmonicAnalysis.isClosed_isotypicSubspace`, `HarmonicAnalysis.completeSpace_isotypicSubspace`,
  `HarmonicAnalysis.separableSpace_isotypicSubspace`,
  `HarmonicAnalysis.inner_eq_zero_of_mem_isotypicSubspace_of_ne`: Hilbert-space and orthogonality
  properties of $R(G)(\omega)$.
* `HarmonicAnalysis.secondCountableTopology_ideleClassGroup`,
  `HarmonicAnalysis.isModulatedHom_ideleClassNorm`: the idele class group of any number field is a
  second-countable $\mathbb{R}_{>0}$-modulated group with continuous homomorphic sections.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped CompactlySupported ENNReal InnerProductSpace NNReal Pointwise

namespace HarmonicAnalysis

/-! ### $\mathbb{R}_{>0}$-modulated locally compact abelian groups -/

section ModulatedGroup

/-- A continuous homomorphism `m : G →ₜ* ℝ≥0ˣ` is a **modulation** (making `G` an
$\mathbb{R}_{>0}$-modulated group) when it is proper and surjective. -/
class IsModulatedHom {G : Type*} [Group G] [TopologicalSpace G] (m : G →ₜ* ℝ≥0ˣ) : Prop where
  /-- The module homomorphism is a proper map. -/
  isProperMap : IsProperMap m
  /-- The module homomorphism is surjective onto $\mathbb{R}_{>0}$. -/
  surjective : Function.Surjective m

section GeneralGroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The norm-one kernel of a continuous homomorphism `m : G →ₜ* ℝ≥0ˣ` is closed in `G`. -/
theorem isClosed_ker_moduleHom (m : G →ₜ* ℝ≥0ˣ) : IsClosed (m.ker : Set G) :=
  m.isClosed_ker

/-- The norm-one kernel `G₁ = ker m` of a proper homomorphism `m : G →ₜ* ℝ≥0ˣ` is compact. -/
theorem isCompact_ker_of_isModulatedHom (m : G →ₜ* ℝ≥0ˣ) [hm : IsModulatedHom m] :
    IsCompact (m.ker : Set G) := by
  have hker : (m.ker : Set G) = m ⁻¹' {1} := by
    ext g
    simp [MonoidHom.mem_ker]
  rw [hker]
  exact hm.isProperMap.isCompact_preimage isCompact_singleton

/-- The norm-one subgroup `m.ker` of a modulated group is a compact space. -/
theorem compactSpace_ker_of_isModulatedHom (m : G →ₜ* ℝ≥0ˣ) [IsModulatedHom m] :
    CompactSpace m.ker :=
  isCompact_iff_compactSpace.mp (isCompact_ker_of_isModulatedHom m)

end GeneralGroup

section CommutativeSplitting

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A continuous homomorphism `m : G →ₜ* ℝ≥0ˣ` from a commutative topological group with a compact
kernel and a continuous homomorphic section `τ : ℝ≥0ˣ →ₜ* G` is proper and surjective, hence a
modulation. -/
theorem isModulatedHom_of_compact_ker_of_rightInverse (m : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ m) (hK : IsCompact (m.ker : Set G)) :
    IsModulatedHom m where
  isProperMap := by
    have _ : CompactSpace m.ker := isCompact_iff_compactSpace.mp hK
    let e : G ≃ₜ* m.ker × ℝ≥0ˣ :=
      ContinuousMulEquiv.kerProdOfRightInverse m τ hτ fun _ ↦ Iff.rfl
    have hcomp : (m : G → ℝ≥0ˣ) = Prod.snd ∘ e := funext fun g ↦
      (ContinuousMulEquiv.kerProdOfRightInverse_apply_snd m τ hτ (fun _ ↦ Iff.rfl) g).symm
    rw [hcomp]
    exact isProperMap_snd_of_compactSpace.comp e.toHomeomorph.isProperMap
  surjective := hτ.surjective

/-- The topological group splitting `G ≃ₜ* (m : G →* ℝ≥0ˣ).ker × ℝ≥0ˣ` determined by a continuous
homomorphic section `τ` of `m`. -/
def modulatedProdEquiv (m : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ m) :
    G ≃ₜ* (m : G →* ℝ≥0ˣ).ker × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse m τ hτ fun _ ↦ Iff.rfl

@[simp]
theorem modulatedProdEquiv_snd (m : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ m) (g : G) :
    (modulatedProdEquiv m τ hτ g).2 = m g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd m τ hτ (fun _ ↦ Iff.rfl) g

@[simp]
theorem modulatedProdEquiv_symm_apply (m : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ m) (p : (m : G →* ℝ≥0ˣ).ker × ℝ≥0ˣ) :
    (modulatedProdEquiv m τ hτ).symm p = (p.1 : G) * τ p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply m τ hτ (fun _ ↦ Iff.rfl) p

end CommutativeSplitting

end ModulatedGroup

/-! ### Regularity, Radon property, and $\sigma$-finiteness of Haar measure -/

section HaarMeasure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure]

/-- Every Haar measure on a second-countable locally compact Hausdorff Borel group is regular. -/
theorem regular_haar : ν.Regular := by
  have _ : MetrizableSpace G := TopologicalSpace.metrizableSpace_of_t3_secondCountable G
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν

/-- Every Haar measure on a second-countable locally compact Hausdorff Borel group is inner
regular. -/
theorem innerRegular_haar : ν.InnerRegular := by
  have _ : ν.Regular := regular_haar ν
  infer_instance

/-- Every Haar measure on a second-countable locally compact Hausdorff Borel group is inner
regular by compacts on finite-measure sets. -/
theorem innerRegularCompactLTTop_haar : ν.InnerRegularCompactLTTop := by
  have _ : ν.Regular := regular_haar ν
  infer_instance

/-- Every Haar measure on a second-countable locally compact Hausdorff Borel group is a Radon
Borel measure (`BorelSpace`, locally finite, and inner regular). -/
theorem isRadonBorelMeasure_haar : MeasureTheory.IsRadonBorelMeasure ν :=
  ⟨inferInstance, inferInstance, innerRegular_haar ν⟩

omit [T2Space G] [BorelSpace G] in
/-- Every Haar measure on a second-countable locally compact group is $\sigma$-finite. -/
theorem sigmaFinite_haar : SigmaFinite ν :=
  inferInstance

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] in
/-- Every Haar measure on a locally compact group is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_haar : IsFiniteMeasureOnCompacts ν :=
  inferInstance

end HaarMeasure

/-! ### Embedding of $C_c(G, \mathbb{C})$ into $L^2(G, \nu)$ and left translation -/

section LeftTranslateCc

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Left translation of compactly supported continuous functions:
`(leftTranslateCc g f) x = f (g⁻¹ * x)`. -/
def leftTranslateCc (g : G) : C_c(G, ℂ) →ₗ[ℂ] C_c(G, ℂ) where
  toFun f :=
    { toFun := fun x ↦ f (g⁻¹ * x)
      continuous_toFun := f.continuous.comp (continuous_const.mul continuous_id)
      hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g⁻¹) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem leftTranslateCc_apply (g : G) (f : C_c(G, ℂ)) (x : G) :
    leftTranslateCc g f x = f (g⁻¹ * x) :=
  rfl

@[simp]
theorem leftTranslateCc_one (f : C_c(G, ℂ)) : leftTranslateCc (1 : G) f = f := by
  ext x
  simp

@[simp]
theorem leftTranslateCc_mul (g₁ g₂ : G) (f : C_c(G, ℂ)) :
    leftTranslateCc (g₁ * g₂) f = leftTranslateCc g₁ (leftTranslateCc g₂ f) := by
  ext x
  simp [mul_assoc]

end LeftTranslateCc

section CompactlySupportedToL2

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure]

/-- The canonical $\mathbb{C}$-linear map sending a compactly supported continuous function
$\phi \in C_c(G, \mathbb{C})$ to its equivalence class in $L^2(G, \nu)$. -/
noncomputable def ccToL2 : C_c(G, ℂ) →ₗ[ℂ] Lp ℂ 2 ν where
  toFun f :=
    (f.continuous.memLp_of_hasCompactSupport (p := 2) (μ := ν) f.hasCompactSupport).toLp
      (f : G → ℂ)
  map_add' f g := by
    refine Lp.ext ?_
    have hmem (u : C_c(G, ℂ)) : MemLp (u : G → ℂ) 2 ν :=
      u.continuous.memLp_of_hasCompactSupport (p := 2) (μ := ν) u.hasCompactSupport
    filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
      Lp.coeFn_add ((hmem f).toLp (f : G → ℂ)) ((hmem g).toLp (g : G → ℂ))] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3]
    rfl
  map_smul' c f := by
    refine Lp.ext ?_
    have hmem (u : C_c(G, ℂ)) : MemLp (u : G → ℂ) 2 ν :=
      u.continuous.memLp_of_hasCompactSupport (p := 2) (μ := ν) u.hasCompactSupport
    filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
      Lp.coeFn_smul c ((hmem f).toLp (f : G → ℂ))] with x h1 h2 h3
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2]
    rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- The `L^2` class `ccToL2 ν f` is represented almost everywhere by `f`. -/
theorem coeFn_ccToL2 (f : C_c(G, ℂ)) : ccToL2 ν f =ᵐ[ν] (f : G → ℂ) :=
  MemLp.coeFn_toLp
    (f.continuous.memLp_of_hasCompactSupport (p := 2) (μ := ν) f.hasCompactSupport)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- The `L^2` inner product of two compactly supported continuous functions is the integral
$\int_G \overline{\phi_1(g)} \phi_2(g)\,d\nu(g)$. -/
theorem inner_ccToL2 (f₁ f₂ : C_c(G, ℂ)) :
    ⟪ccToL2 ν f₁, ccToL2 ν f₂⟫_ℂ = ∫ x : G, ⟪f₁ x, f₂ x⟫_ℂ ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ccToL2 ν f₁, coeFn_ccToL2 ν f₂] with x hx₁ hx₂
  rw [hx₁, hx₂]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- The squared `L^2` norm of `ccToL2 ν f` equals $\int_G \|f(x)\|^2\,d\nu(x)$. -/
theorem norm_ccToL2_sq (f : C_c(G, ℂ)) :
    ‖ccToL2 ν f‖ ^ 2 = ∫ x : G, ‖f x‖ ^ 2 ∂ν := by
  have hre := congrArg (RCLike.re (K := ℂ)) (inner_ccToL2 ν f f)
  rw [inner_self_eq_norm_sq] at hre
  have hint : Integrable (fun x : G ↦ ⟪f x, f x⟫_ℂ) ν := by
    refine (L2.integrable_inner (ccToL2 ν f) (ccToL2 ν f)).congr ?_
    filter_upwards [coeFn_ccToL2 ν f] with x hx
    rw [hx]
  rw [← integral_re hint] at hre
  rw [hre]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (f x)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Because a Haar measure is strictly positive on nonempty open sets, the canonical map
`ccToL2 ν : C_c(G, ℂ) →ₗ[ℂ] Lp ℂ 2 ν` is injective. -/
theorem injective_ccToL2 : Function.Injective (ccToL2 ν) := by
  intro f₁ f₂ h
  have hae : (f₁ : G → ℂ) =ᵐ[ν] (f₂ : G → ℂ) := by
    have heq : (ccToL2 ν f₁ : G → ℂ) =ᵐ[ν] (ccToL2 ν f₂ : G → ℂ) := by rw [h]
    exact (coeFn_ccToL2 ν f₁).symm.trans (heq.trans (coeFn_ccToL2 ν f₂))
  exact DFunLike.coe_injective (f₁.continuous.ae_eq_iff_eq ν f₂.continuous |>.mp hae)

/-- Compactly supported continuous functions have dense image in $L^2(G, \nu)$. -/
theorem denseRange_ccToL2 : DenseRange (ccToL2 ν) := by
  have _ : ν.Regular := regular_haar ν
  rw [Metric.denseRange_iff]
  intro ξ ε hε
  obtain ⟨g, hg_cs, hg_dist, hg_cont, -⟩ :=
    (Lp.memLp ξ).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
      (show ENNReal.ofReal (ε / 2) ≠ 0 by positivity)
  let f : C_c(G, ℂ) := ⟨⟨g, hg_cont⟩, hg_cs⟩
  refine ⟨f, ?_⟩
  rw [dist_eq_norm, Lp.norm_def]
  have hsub_ae : ((ξ - ccToL2 ν f : Lp ℂ 2 ν) : G → ℂ) =ᵐ[ν] fun x ↦ ξ x - g x := by
    filter_upwards [Lp.coeFn_sub ξ (ccToL2 ν f), coeFn_ccToL2 ν f] with x hsub hf
    rw [hsub, Pi.sub_apply, hf]
    rfl
  have heq : eLpNorm ((ξ - ccToL2 ν f : Lp ℂ 2 ν) : G → ℂ) 2 ν ≤ ENNReal.ofReal (ε / 2) := by
    rw [eLpNorm_congr_ae hsub_ae]
    exact hg_dist
  calc ENNReal.toReal (eLpNorm ((ξ - ccToL2 ν f : Lp ℂ 2 ν) : G → ℂ) 2 ν)
      ≤ ENNReal.toReal (ENNReal.ofReal (ε / 2)) :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top heq
    _ = ε / 2 := ENNReal.toReal_ofReal (by positivity)
    _ < ε := half_lt_self hε

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- The embedding `ccToL2 ν` intertwines `leftTranslateCc` with `Measure.leftRegular`. -/
theorem leftRegular_ccToL2 (g : G) (f : C_c(G, ℂ)) :
    ν.leftRegular ℂ ℂ 2 g (ccToL2 ν f) = ccToL2 ν (leftTranslateCc g f) := by
  refine Lp.ext ?_
  have h1 := ν.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) 2 g (ccToL2 ν f)
  have h2 := (measurePreserving_mul_left ν g⁻¹).quasiMeasurePreserving.ae_eq_comp
    (coeFn_ccToL2 ν f)
  have h3 := coeFn_ccToL2 ν (leftTranslateCc g f)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  exact hx1.trans (hx2.trans hx3.symm)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Left translation on $C_c(G, \mathbb{C})$ preserves the $L^2(G, \nu)$ inner product. -/
theorem inner_ccToL2_leftTranslateCc (g : G) (f₁ f₂ : C_c(G, ℂ)) :
    ⟪ccToL2 ν (leftTranslateCc g f₁), ccToL2 ν (leftTranslateCc g f₂)⟫_ℂ =
      ⟪ccToL2 ν f₁, ccToL2 ν f₂⟫_ℂ := by
  rw [← leftRegular_ccToL2, ← leftRegular_ccToL2]
  exact ν.isUnitary_leftRegular.inner_map_map g _ _

end CompactlySupportedToL2

/-! ### Separability, nontriviality, strong continuity, unitarity, and uniqueness -/

section LeftRegularProperties

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure]

omit [T2Space G] in
/-- On a second-countable locally compact Borel group with Haar measure $\nu$,
$L^2(G, \nu)$ is second-countable. -/
theorem secondCountableTopology_L2_haar : SecondCountableTopology (Lp ℂ 2 ν) := by
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

omit [T2Space G] in
/-- On a second-countable locally compact Borel group with Haar measure $\nu$,
$L^2(G, \nu)$ is a separable Hilbert space. -/
theorem separableSpace_L2_haar : SeparableSpace (Lp ℂ 2 ν) := by
  have _ : SecondCountableTopology (Lp ℂ 2 ν) := secondCountableTopology_L2_haar ν
  infer_instance

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
/-- On a locally compact Hausdorff group with Haar measure $\nu$, $L^2(G, \nu)$ is nontrivial:
the indicator of any compact neighborhood of $1$ yields a nonzero element. -/
theorem nontrivial_L2_haar : Nontrivial (Lp ℂ 2 ν) := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_lt : ν K < ∞ := hK_comp.measure_lt_top
  have hK_pos : 0 < ν K := by
    obtain ⟨U, hUK, hU_open, h1U⟩ := mem_nhds_iff.mp hK_nhds
    exact (hU_open.measure_pos ν ⟨1, h1U⟩).trans_le (measure_mono hUK)
  let φ : Lp ℂ 2 ν := indicatorConstLp 2 hK_meas hK_lt.ne (1 : ℂ)
  refine nontrivial_of_ne φ 0 fun hzero ↦ ?_
  have hnorm : ‖φ‖ = 0 := by rw [hzero, Lp.norm_zero]
  rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top] at hnorm
  have hreal_pos : 0 < ν.real K := ENNReal.toReal_pos hK_pos.ne' hK_lt.ne
  have hpos : 0 < ‖(1 : ℂ)‖ * ν.real K ^ (1 / (2 : ℝ≥0∞).toReal) := by
    rw [norm_one, one_mul]
    exact Real.rpow_pos_of_pos hreal_pos _
  linarith

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Left translation on $L^2(G, \nu)$ preserves the Hermitian inner product. -/
theorem inner_leftRegular_apply (g : G) (ϕ₁ ϕ₂ : Lp ℂ 2 ν) :
    ⟪ν.leftRegular ℂ ℂ 2 g ϕ₁, ν.leftRegular ℂ ℂ 2 g ϕ₂⟫_ℂ = ⟪ϕ₁, ϕ₂⟫_ℂ :=
  ν.isUnitary_leftRegular.inner_map_map g ϕ₁ ϕ₂

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Each left-translation operator on $L^2(G, \nu)$ has operator norm at most $1$. -/
theorem opNorm_leftRegular_le_one (g : G) : ‖ν.leftRegular ℂ ℂ 2 g‖ ≤ 1 :=
  ν.isUnitary_leftRegular.norm_le_one g

omit [SecondCountableTopology G] in
/-- Each left-translation operator on $L^2(G, \nu)$ has operator norm exactly $1$. -/
theorem opNorm_leftRegular_eq_one (g : G) : ‖ν.leftRegular ℂ ℂ 2 g‖ = 1 := by
  have _ : Nontrivial (Lp ℂ 2 ν) := nontrivial_L2_haar ν
  exact (ν.leftRegular ℂ ℂ 2 g).homothety_norm (a := 1) fun ϕ ↦ by
    rw [one_mul]
    exact ν.norm_leftRegular_apply 2 g ϕ

/-- Strong continuity of the left-regular representation on $L^2(G, \nu)$: every orbit
$g \mapsto \rho_G(g)\phi$ is continuous. -/
theorem continuous_leftRegular_apply_haar (ϕ : Lp ℂ 2 ν) :
    Continuous fun g : G ↦ ν.leftRegular ℂ ℂ 2 g ϕ := by
  have _ : ν.InnerRegularCompactLTTop := innerRegularCompactLTTop_haar ν
  exact ν.continuous_leftRegular_apply (p := 2) ENNReal.ofNat_ne_top ϕ

/-- The left-regular representation on $L^2(G, \nu)$ is continuous into the strong operator
topology (`PointwiseConvergenceCLM`). -/
theorem continuous_toPointwiseConvergenceCLM_leftRegular :
    Continuous fun g : G ↦
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
        (Lp ℂ 2 ν) (Lp ℂ 2 ν) (ν.leftRegular ℂ ℂ 2 g) :=
  PointwiseConvergenceCLM.continuous_of_continuous_eval fun ϕ ↦
    continuous_leftRegular_apply_haar ν ϕ

/-- Joint continuity of the left-regular action $G \times L^2(G, \nu) \to L^2(G, \nu)$. -/
theorem continuous_leftRegular_prod :
    Continuous fun p : G × Lp ℂ 2 ν ↦ ν.leftRegular ℂ ℂ 2 p.1 p.2 :=
  ν.isUnitary_leftRegular.continuous_apply_prod (continuous_leftRegular_apply_haar ν)

/-- For each fixed $g \in G$, any bounded linear operator on $L^2(G, \nu)$ that agrees with left
translation on $C_c(G, \mathbb{C})$ equals $\rho_G(g)$. -/
theorem eq_leftRegular_of_eq_on_ccToL2 (g : G) (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    (hT : ∀ f : C_c(G, ℂ), T (ccToL2 ν f) = ccToL2 ν (leftTranslateCc g f)) :
    T = ν.leftRegular ℂ ℂ 2 g := by
  ext1 ϕ
  have hfun : (T : Lp ℂ 2 ν → Lp ℂ 2 ν) = (ν.leftRegular ℂ ℂ 2 g : Lp ℂ 2 ν → Lp ℂ 2 ν) :=
    (denseRange_ccToL2 ν).equalizer T.continuous (ν.leftRegular ℂ ℂ 2 g).continuous
      (funext fun f ↦ (hT f).trans (leftRegular_ccToL2 ν g f).symm)
  exact congrFun hfun ϕ

/-- **Existence and uniqueness of the left-regular extension from $C_c(G, \mathbb{C})$**:
there exists a unique continuous representation $\rho$ of $G$ on $L^2(G, \nu)$ extending left
translation on $C_c(G, \mathbb{C})$, and it is unitary, strongly continuous, SOT-continuous, and
jointly continuous. -/
theorem existsUnique_leftRegular_extension :
    ∃! ρ : ContRepresentation ℂ G (Lp ℂ 2 ν),
      (∀ g (f : C_c(G, ℂ)), ρ g (ccToL2 ν f) = ccToL2 ν (leftTranslateCc g f)) ∧
        ρ.IsUnitary ∧ (∀ ϕ, Continuous fun g ↦ ρ g ϕ) := by
  refine ⟨ν.leftRegular ℂ ℂ 2,
    ⟨leftRegular_ccToL2 ν, ν.isUnitary_leftRegular, continuous_leftRegular_apply_haar ν⟩, ?_⟩
  rintro ρ ⟨hρ_cc, -, -⟩
  exact DFunLike.ext ρ (ν.leftRegular ℂ ℂ 2) fun g ↦
    eq_leftRegular_of_eq_on_ccToL2 ν g (ρ g) (hρ_cc g)

end LeftRegularProperties

/-! ### Induced unitary representation along a section $\tau : \mathbb{R}_{>0} \to G$ -/

section ExpToPosReal

/-- Continuous group isomorphism `Multiplicative ℝ →ₜ* ℝ≥0ˣ` given by $x \mapsto \exp x$. -/
noncomputable def expToPosReal : Multiplicative ℝ →ₜ* ℝ≥0ˣ where
  toFun x :=
    { val := ⟨Real.exp (Multiplicative.toAdd x), (Real.exp_pos _).le⟩
      inv := ⟨Real.exp (-Multiplicative.toAdd x), (Real.exp_pos _).le⟩
      val_inv := Subtype.ext <| by
        change Real.exp (Multiplicative.toAdd x) * Real.exp (-Multiplicative.toAdd x) = 1
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      inv_val := Subtype.ext <| by
        change Real.exp (-Multiplicative.toAdd x) * Real.exp (Multiplicative.toAdd x) = 1
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] }
  map_one' := Units.ext <| Subtype.ext <| by
    change Real.exp (Multiplicative.toAdd (1 : Multiplicative ℝ)) = 1
    simp
  map_mul' x y := Units.ext <| Subtype.ext <| by
    change Real.exp (Multiplicative.toAdd (x * y)) =
      Real.exp (Multiplicative.toAdd x) * Real.exp (Multiplicative.toAdd y)
    simp [Real.exp_add]
  continuous_toFun := Units.continuous_iff.mpr
    ⟨(Real.continuous_exp.comp continuous_toAdd).subtype_mk _,
      (Real.continuous_exp.comp continuous_toAdd.neg).subtype_mk _⟩

@[simp]
theorem coe_expToPosReal (x : Multiplicative ℝ) :
    ((expToPosReal x : ℝ≥0) : ℝ) = Real.exp (Multiplicative.toAdd x) :=
  rfl

end ExpToPosReal

section SectionRepresentation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure]

/-- The induced representation $U_{G,\tau}(t) := \rho_G(\tau(t))$ of $\mathbb{R}_{>0}$ (`ℝ≥0ˣ`)
on $L^2(G, \nu)$ along a continuous homomorphic section $\tau : \mathbb{R}_{>0} \to G$. -/
noncomputable def sectionLeftRegular (τ : ℝ≥0ˣ →ₜ* G) :
    ContRepresentation ℂ ℝ≥0ˣ (Lp ℂ 2 ν) :=
  (ν.leftRegular ℂ ℂ 2).restrict τ.toMonoidHom

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
@[simp]
theorem sectionLeftRegular_apply (τ : ℝ≥0ˣ →ₜ* G) (t : ℝ≥0ˣ) (ϕ : Lp ℂ 2 ν) :
    sectionLeftRegular ν τ t ϕ = ν.leftRegular ℂ ℂ 2 (τ t) ϕ :=
  rfl

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- The induced representation $U_{G,\tau}$ on $L^2(G, \nu)$ is unitary. -/
theorem isUnitary_sectionLeftRegular (τ : ℝ≥0ˣ →ₜ* G) :
    (sectionLeftRegular ν τ).IsUnitary :=
  ν.isUnitary_leftRegular.restrict τ.toMonoidHom

/-- The induced representation $U_{G,\tau}$ on $L^2(G, \nu)$ is strongly continuous. -/
theorem continuous_sectionLeftRegular_apply (τ : ℝ≥0ˣ →ₜ* G) (ϕ : Lp ℂ 2 ν) :
    Continuous fun t : ℝ≥0ˣ ↦ sectionLeftRegular ν τ t ϕ :=
  (continuous_leftRegular_apply_haar ν ϕ).comp τ.continuous

/-- The induced representation $U_{G,\tau}$ is continuous into the strong operator topology. -/
theorem continuous_toPointwiseConvergenceCLM_sectionLeftRegular (τ : ℝ≥0ˣ →ₜ* G) :
    Continuous fun t : ℝ≥0ˣ ↦
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
        (Lp ℂ 2 ν) (Lp ℂ 2 ν) (sectionLeftRegular ν τ t) :=
  PointwiseConvergenceCLM.continuous_of_continuous_eval fun ϕ ↦
    continuous_sectionLeftRegular_apply ν τ ϕ

/-- The induced action $\mathbb{R}_{>0} \times L^2(G, \nu) \to L^2(G, \nu)$ is jointly
continuous. -/
theorem continuous_sectionLeftRegular_prod (τ : ℝ≥0ˣ →ₜ* G) :
    Continuous fun p : ℝ≥0ˣ × Lp ℂ 2 ν ↦ sectionLeftRegular ν τ p.1 p.2 :=
  (isUnitary_sectionLeftRegular ν τ).continuous_apply_prod
    (continuous_sectionLeftRegular_apply ν τ)

/-- Composing $U_{G,\tau}$ with $\exp : \mathbb{R} \xrightarrow{\sim} \mathbb{R}_{>0}$ yields a
unitary one-parameter $C_0$-group (`TauCeti.Semigroups.StronglyContinuousGroup`) on
$L^2(G, \nu)$. -/
theorem isUnitary_sectionOneParameterGroup (τ : ℝ≥0ˣ →ₜ* G) :
    (((sectionLeftRegular ν τ).restrict expToPosReal.toMonoidHom).toStronglyContinuousGroup
      (fun ϕ ↦ (continuous_sectionLeftRegular_apply ν τ ϕ).comp
        expToPosReal.continuous)).IsUnitary :=
  ((isUnitary_sectionLeftRegular ν τ).restrict
    expToPosReal.toMonoidHom).isUnitary_toStronglyContinuousGroup
    (fun ϕ ↦ (continuous_sectionLeftRegular_apply ν τ ϕ).comp expToPosReal.continuous)

end SectionRepresentation

/-! ### $G_1$-isotypic subspaces $R(G)(\omega)$ -/

section IsotypicSubspaces

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure]

/-- For a subgroup $G_1 \le G$ and a continuous character $\omega \in \widehat{G_1}$, the
**$G_1$-isotypic subspace** of $L^2(G, \nu)$ is
$$R(G)(\omega) = \{\phi \in L^2(G, \nu) : \forall g \in G_1,\ \rho_G(g)\phi = \omega(g)\phi\},$$
packaged as a `ClosedSubmodule` of `Lp ℂ 2 ν`. -/
noncomputable def isotypicSubspace (G₁ : Subgroup G) (ω : PontryaginDual G₁) :
    ClosedSubmodule ℂ (Lp ℂ 2 ν) where
  carrier := {ϕ : Lp ℂ 2 ν | ∀ g : G₁, ν.leftRegular ℂ ℂ 2 (g : G) ϕ = (ω g : ℂ) • ϕ}
  add_mem' {ϕ₁ ϕ₂} h₁ h₂ g := by rw [map_add, h₁ g, h₂ g, smul_add]
  zero_mem' g := by rw [map_zero, smul_zero]
  smul_mem' c {ϕ} h g := by rw [map_smul, h g, smul_comm]
  isClosed' := by
    have hset : {ϕ : Lp ℂ 2 ν | ∀ g : G₁, ν.leftRegular ℂ ℂ 2 (g : G) ϕ = (ω g : ℂ) • ϕ} =
        ⋂ g : G₁, {ϕ : Lp ℂ 2 ν | ν.leftRegular ℂ ℂ 2 (g : G) ϕ = (ω g : ℂ) • ϕ} := by
      ext ϕ
      simp
    rw [hset]
    exact isClosed_iInter fun g ↦
      isClosed_eq (ν.leftRegular ℂ ℂ 2 (g : G)).continuous (continuous_const_smul (ω g : ℂ))

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
@[simp]
theorem mem_isotypicSubspace_iff (G₁ : Subgroup G) (ω : PontryaginDual G₁) (ϕ : Lp ℂ 2 ν) :
    ϕ ∈ isotypicSubspace ν G₁ ω ↔
      ∀ g : G₁, ν.leftRegular ℂ ℂ 2 (g : G) ϕ = (ω g : ℂ) • ϕ :=
  Iff.rfl

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- The $G_1$-isotypic subspace $R(G)(\omega)$ is closed in $L^2(G, \nu)$. -/
theorem isClosed_isotypicSubspace (G₁ : Subgroup G) (ω : PontryaginDual G₁) :
    IsClosed (isotypicSubspace ν G₁ ω : Set (Lp ℂ 2 ν)) :=
  (isotypicSubspace ν G₁ ω).isClosed

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Each $G_1$-isotypic subspace $R(G)(\omega)$ is a complete complex Hilbert space. -/
theorem completeSpace_isotypicSubspace (G₁ : Subgroup G) (ω : PontryaginDual G₁) :
    CompleteSpace (isotypicSubspace ν G₁ ω) :=
  (isClosed_isotypicSubspace ν G₁ ω).completeSpace_coe

omit [T2Space G] in
/-- Each $G_1$-isotypic subspace $R(G)(\omega)$ is a separable Hilbert space. -/
theorem separableSpace_isotypicSubspace (G₁ : Subgroup G) (ω : PontryaginDual G₁) :
    SeparableSpace (isotypicSubspace ν G₁ ω) := by
  have _ : SecondCountableTopology (Lp ℂ 2 ν) := secondCountableTopology_L2_haar ν
  infer_instance

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Each $G_1$-isotypic subspace admits an orthogonal projection. -/
theorem hasOrthogonalProjection_isotypicSubspace (G₁ : Subgroup G) (ω : PontryaginDual G₁) :
    (isotypicSubspace ν G₁ ω).toSubmodule.HasOrthogonalProjection := by
  have _ : CompleteSpace (isotypicSubspace ν G₁ ω).toSubmodule :=
    completeSpace_isotypicSubspace ν G₁ ω
  infer_instance

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Because $G$ is abelian, every $G_1$-isotypic subspace $R(G)(\omega)$ is invariant under the
left-regular representation of $G$. -/
theorem leftRegular_mem_isotypicSubspace (G₁ : Subgroup G) (ω : PontryaginDual G₁)
    (h : G) {ϕ : Lp ℂ 2 ν} (hϕ : ϕ ∈ isotypicSubspace ν G₁ ω) :
    ν.leftRegular ℂ ℂ 2 h ϕ ∈ isotypicSubspace ν G₁ ω := by
  rw [mem_isotypicSubspace_iff] at hϕ ⊢
  intro g
  calc ν.leftRegular ℂ ℂ 2 (g : G) (ν.leftRegular ℂ ℂ 2 h ϕ)
      = ν.leftRegular ℂ ℂ 2 ((g : G) * h) ϕ := by
        rw [map_mul, mul_apply_eq_comp]
    _ = ν.leftRegular ℂ ℂ 2 (h * (g : G)) ϕ := by rw [mul_comm]
    _ = ν.leftRegular ℂ ℂ 2 h (ν.leftRegular ℂ ℂ 2 (g : G) ϕ) := by
        rw [map_mul, mul_apply_eq_comp]
    _ = (ω g : ℂ) • ν.leftRegular ℂ ℂ 2 h ϕ := by rw [hϕ g, map_smul]

/-- Restriction of the left-regular representation of $G$ to the $G_1$-isotypic subspace
$R(G)(\omega)$. -/
noncomputable def isotypicLeftRegular (G₁ : Subgroup G) (ω : PontryaginDual G₁) :
    ContRepresentation ℂ G (isotypicSubspace ν G₁ ω) :=
  (ν.leftRegular ℂ ℂ 2).subrepresentation (isotypicSubspace ν G₁ ω).toSubmodule
    fun g _ hϕ ↦ leftRegular_mem_isotypicSubspace ν G₁ ω g hϕ

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
@[simp]
theorem coe_isotypicLeftRegular_apply (G₁ : Subgroup G) (ω : PontryaginDual G₁) (g : G)
    (ϕ : isotypicSubspace ν G₁ ω) :
    ((isotypicLeftRegular ν G₁ ω g ϕ : isotypicSubspace ν G₁ ω) : Lp ℂ 2 ν) =
      ν.leftRegular ℂ ℂ 2 g (ϕ : Lp ℂ 2 ν) :=
  ContRepresentation.coe_subrepresentation_apply g ϕ

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- The restricted left-regular representation on $R(G)(\omega)$ is unitary. -/
theorem isUnitary_isotypicLeftRegular (G₁ : Subgroup G) (ω : PontryaginDual G₁) :
    (isotypicLeftRegular ν G₁ ω).IsUnitary :=
  ν.isUnitary_leftRegular.subrepresentation _

/-- The restricted left-regular representation on $R(G)(\omega)$ is strongly continuous. -/
theorem continuous_isotypicLeftRegular_apply (G₁ : Subgroup G) (ω : PontryaginDual G₁)
    (ϕ : isotypicSubspace ν G₁ ω) :
    Continuous fun g : G ↦ isotypicLeftRegular ν G₁ ω g ϕ :=
  ContRepresentation.continuous_subrepresentation_apply (continuous_leftRegular_apply_haar ν) ϕ

/-- The restricted left-regular action $G \times R(G)(\omega) \to R(G)(\omega)$ is jointly
continuous. -/
theorem continuous_isotypicLeftRegular_prod (G₁ : Subgroup G) (ω : PontryaginDual G₁) :
    Continuous fun p : G × isotypicSubspace ν G₁ ω ↦ isotypicLeftRegular ν G₁ ω p.1 p.2 :=
  (isUnitary_isotypicLeftRegular ν G₁ ω).continuous_apply_prod
    (continuous_isotypicLeftRegular_apply ν G₁ ω)

/-- Restriction of the section action $U_{G,\tau}$ to the $G_1$-isotypic subspace
$R(G)(\omega)$. -/
noncomputable def isotypicSectionLeftRegular (G₁ : Subgroup G) (ω : PontryaginDual G₁)
    (τ : ℝ≥0ˣ →ₜ* G) : ContRepresentation ℂ ℝ≥0ˣ (isotypicSubspace ν G₁ ω) :=
  (isotypicLeftRegular ν G₁ ω).restrict τ.toMonoidHom

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- The restricted section representation $U_{G,\tau}$ on $R(G)(\omega)$ is unitary. -/
theorem isUnitary_isotypicSectionLeftRegular (G₁ : Subgroup G) (ω : PontryaginDual G₁)
    (τ : ℝ≥0ˣ →ₜ* G) : (isotypicSectionLeftRegular ν G₁ ω τ).IsUnitary :=
  (isUnitary_isotypicLeftRegular ν G₁ ω).restrict τ.toMonoidHom

/-- The restricted section representation $U_{G,\tau}$ on $R(G)(\omega)$ is strongly
continuous. -/
theorem continuous_isotypicSectionLeftRegular_apply (G₁ : Subgroup G) (ω : PontryaginDual G₁)
    (τ : ℝ≥0ˣ →ₜ* G) (ϕ : isotypicSubspace ν G₁ ω) :
    Continuous fun t : ℝ≥0ˣ ↦ isotypicSectionLeftRegular ν G₁ ω τ t ϕ :=
  (continuous_isotypicLeftRegular_apply ν G₁ ω ϕ).comp τ.continuous

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- Distinct characters $\omega_1 \ne \omega_2 \in \widehat{G_1}$ yield mutually orthogonal
isotypic subspaces $R(G)(\omega_1) \perp R(G)(\omega_2)$. -/
theorem inner_eq_zero_of_mem_isotypicSubspace_of_ne (G₁ : Subgroup G)
    {ω₁ ω₂ : PontryaginDual G₁} (hne : ω₁ ≠ ω₂) {ϕ₁ ϕ₂ : Lp ℂ 2 ν}
    (h₁ : ϕ₁ ∈ isotypicSubspace ν G₁ ω₁) (h₂ : ϕ₂ ∈ isotypicSubspace ν G₁ ω₂) :
    ⟪ϕ₁, ϕ₂⟫_ℂ = 0 := by
  have hex : ∃ g : G₁, ω₁ g ≠ ω₂ g := by
    by_contra hall
    push Not at hall
    exact hne (PontryaginDual.ext hall)
  obtain ⟨g, hg⟩ := hex
  have hinner : ⟪ϕ₁, ϕ₂⟫_ℂ = (starRingEnd ℂ (ω₁ g : ℂ) * (ω₂ g : ℂ)) * ⟪ϕ₁, ϕ₂⟫_ℂ := by
    calc ⟪ϕ₁, ϕ₂⟫_ℂ
        = ⟪ν.leftRegular ℂ ℂ 2 (g : G) ϕ₁, ν.leftRegular ℂ ℂ 2 (g : G) ϕ₂⟫_ℂ :=
          (inner_leftRegular_apply ν (g : G) ϕ₁ ϕ₂).symm
      _ = ⟪(ω₁ g : ℂ) • ϕ₁, (ω₂ g : ℂ) • ϕ₂⟫_ℂ := by rw [h₁ g, h₂ g]
      _ = (starRingEnd ℂ (ω₁ g : ℂ) * (ω₂ g : ℂ)) * ⟪ϕ₁, ϕ₂⟫_ℂ := by
          rw [inner_smul_left, inner_smul_right, mul_assoc]
  have hfactor : starRingEnd ℂ (ω₁ g : ℂ) * (ω₂ g : ℂ) ≠ 1 := by
    intro heq
    apply hg
    apply Subtype.ext
    have hmul := congrArg ((ω₁ g : ℂ) * ·) heq
    have hnorm : (ω₁ g : ℂ) * starRingEnd ℂ (ω₁ g : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    rw [← mul_assoc, hnorm, one_mul, mul_one] at hmul
    exact hmul.symm
  have hzero : (starRingEnd ℂ (ω₁ g : ℂ) * (ω₂ g : ℂ) - 1) * ⟪ϕ₁, ϕ₂⟫_ℂ = 0 := by
    linear_combination -hinner
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hfactor)

end IsotypicSubspaces

/-! ### Concrete instances: $\mathbb{R}_{>0}$ and $\mathbb{T} \times \mathbb{R}_{>0}$ -/

section ConcreteInstances

/-- The identity homomorphism makes $\mathbb{R}_{>0}$ (`ℝ≥0ˣ`) an $\mathbb{R}_{>0}$-modulated
group. -/
instance isModulatedHom_id_posReal :
    IsModulatedHom (ContinuousMonoidHom.id ℝ≥0ˣ) where
  isProperMap := isProperMap_id
  surjective := Function.surjective_id

/-- The second projection `Circle × ℝ≥0ˣ →ₜ* ℝ≥0ˣ`. -/
noncomputable def circleProdPosRealModule : Circle × ℝ≥0ˣ →ₜ* ℝ≥0ˣ :=
  ContinuousMonoidHom.snd Circle ℝ≥0ˣ

/-- The canonical section `ℝ≥0ˣ →ₜ* Circle × ℝ≥0ˣ` sending $t \mapsto (1, t)$. -/
noncomputable def circleProdPosRealSection : ℝ≥0ˣ →ₜ* Circle × ℝ≥0ˣ where
  toFun t := (1, t)
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  continuous_toFun := continuous_const.prodMk continuous_id

@[simp]
theorem circleProdPosRealModule_section (t : ℝ≥0ˣ) :
    circleProdPosRealModule (circleProdPosRealSection t) = t :=
  rfl

/-- `Circle × ℝ≥0ˣ` is an $\mathbb{R}_{>0}$-modulated second-countable LCA group with compact
kernel $\mathbb{T} \times \{1\}$. -/
instance isModulatedHom_circleProdPosReal :
    IsModulatedHom circleProdPosRealModule where
  isProperMap := isProperMap_snd_of_compactSpace
  surjective t := ⟨(1, t), rfl⟩

/-- The $n$-th Fourier character on the kernel of `circleProdPosRealModule`, given by
$(z, 1) \mapsto z^n$. -/
noncomputable def circleKernelChar (n : ℤ) :
    PontryaginDual (circleProdPosRealModule : Circle × ℝ≥0ˣ →* ℝ≥0ˣ).ker where
  toFun g := g.1.1 ^ n
  map_one' := one_zpow n
  map_mul' x y := mul_zpow x.1.1 y.1.1 n
  continuous_toFun :=
    (continuous_zpow n).comp (continuous_fst.comp continuous_subtype_val)

@[simp]
theorem circleKernelChar_apply (n : ℤ)
    (g : (circleProdPosRealModule : Circle × ℝ≥0ˣ →* ℝ≥0ˣ).ker) :
    circleKernelChar n g = g.1.1 ^ n :=
  rfl

/-- The canonical measurable space on $\mathbb{R}_{>0}$ (`ℝ≥0ˣ`) coincides with its Borel
$\sigma$-algebra. -/
instance borelSpace_posReal : BorelSpace ℝ≥0ˣ where
  measurable_eq := by
    rw [(Units.isEmbedding_val₀ (G₀ := ℝ≥0)).isInducing.eq_induced, borel_comap,
      ← BorelSpace.measurable_eq (α := ℝ≥0)]
    rfl

/-- Intended-domain non-vacuity of isotypic subspaces: for every $n \in \mathbb{Z}$, the
$G_1$-isotypic subspace of $L^2(\mathbb{T} \times \mathbb{R}_{>0}, \nu)$ for the character
$\omega_n(z, 1) = z^n$ contains a nonzero compactly supported continuous function, hence is
nontrivial. -/
theorem nontrivial_isotypicSubspace_circleProdPosReal
    (ν : Measure (Circle × ℝ≥0ˣ)) [ν.IsHaarMeasure] (n : ℤ) :
    Nontrivial
      (isotypicSubspace ν (circleProdPosRealModule : Circle × ℝ≥0ˣ →* ℝ≥0ˣ).ker
        (circleKernelChar n)) := by
  obtain ⟨ψ, hψ_one, -, hψ_cs, -⟩ :=
    exists_continuous_one_zero_of_isCompact (X := ℝ≥0ˣ)
      (isCompact_singleton (x := (1 : ℝ≥0ˣ))) isClosed_empty (disjoint_empty _)
  -- Construct a compactly supported continuous function `f (z, t) = z^(-n) * ψ(t)`.
  let f : C_c(Circle × ℝ≥0ˣ, ℂ) :=
    { toFun := fun p ↦ ((p.1 ^ (-n) : Circle) : ℂ) * (ψ p.2 : ℂ)
      continuous_toFun :=
        (continuous_subtype_val.comp
          ((continuous_zpow (G := Circle) (-n)).comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp (ψ.continuous.comp continuous_snd))
      hasCompactSupport' := by
        have hsub : Function.support (fun p : Circle × ℝ≥0ˣ ↦
            ((p.1 ^ (-n) : Circle) : ℂ) * (ψ p.2 : ℂ)) ⊆
            (Set.univ : Set Circle) ×ˢ tsupport ψ := by
          intro p hp
          refine ⟨trivial, subset_tsupport ψ ?_⟩
          intro hzero
          exact hp (by simp [hzero])
        exact HasCompactSupport.of_support_subset_isCompact (isCompact_univ.prod hψ_cs) hsub }
  have hf_ne : f ≠ 0 := by
    intro hzero
    have hval := congrArg (fun h : C_c(Circle × ℝ≥0ˣ, ℂ) ↦ h ((1 : Circle), (1 : ℝ≥0ˣ))) hzero
    have hψ1 : ψ (1 : ℝ≥0ˣ) = 1 := hψ_one (Set.mem_singleton 1)
    simp [f, hψ1] at hval
  have hmem : ccToL2 ν f ∈
      isotypicSubspace ν (circleProdPosRealModule : Circle × ℝ≥0ˣ →* ℝ≥0ˣ).ker
        (circleKernelChar n) := by
    rw [mem_isotypicSubspace_iff]
    intro g
    rw [leftRegular_ccToL2, ← map_smul]
    congr 1
    ext p
    have hg2 : g.1.2 = 1 := g.2
    simp only [leftTranslateCc_apply, CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, f,
      circleKernelChar_apply]
    change (((g.1.1⁻¹ * p.1) ^ (-n) : Circle) : ℂ) * (ψ (g.1.2⁻¹ * p.2) : ℂ) =
      ((g.1.1 ^ n : Circle) : ℂ) * (((p.1 ^ (-n) : Circle) : ℂ) * (ψ p.2 : ℂ))
    rw [hg2, inv_one, one_mul, mul_zpow, inv_zpow, zpow_neg, inv_inv, Circle.coe_mul, mul_assoc]
  have hne : ccToL2 ν f ≠ 0 := by
    intro h0
    exact hf_ne (injective_ccToL2 ν (h0.trans (map_zero (ccToL2 ν)).symm))
  exact nontrivial_of_ne ⟨ccToL2 ν f, hmem⟩ 0 fun h0 ↦ hne (congrArg Subtype.val h0)

end ConcreteInstances

/-! ### Number-field idele class groups as second-countable $\mathbb{R}_{>0}$-modulated groups -/

section NumberFieldIdeleClassGroup

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped Filter RestrictedProduct

variable (K : Type*) [Field K] [NumberField K]

/-- Every number field has countably many finite places (`HeightOneSpectrum (𝓞 K)`). -/
private theorem countable_heightOneSpectrum :
    Countable (HeightOneSpectrum (𝓞 K)) := by
  have _ : Countable (𝓞 K) := Countable.of_moduleFinite (R := ℤ)
  have hfin : ∀ n : ℕ,
      Countable {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm v.asIdeal = n} := by
    intro n
    have hset : ({v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n}).Finite := by
      rcases eq_or_ne n 0 with rfl | hn
      · refine Set.Finite.subset Set.finite_empty fun v hv ↦ ?_
        have hpos : 0 < Ideal.absNorm v.asIdeal :=
          Ideal.absNorm_pos_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
        exact hpos.ne' hv
      · have hfn := Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n
        have hinj : Function.Injective
            (fun v : HeightOneSpectrum (𝓞 K) ↦ v.asIdeal) := fun v₁ v₂ h ↦ by
          cases v₁; cases v₂; simpa using h
        exact (hfn.preimage hinj.injOn).subset fun v hv ↦ hv
    exact hset.countable.to_subtype
  exact Countable.of_equiv
    (Σ n : ℕ, {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm v.asIdeal = n})
    { toFun := fun p ↦ p.2.1
      invFun := fun v ↦ ⟨Ideal.absNorm v.asIdeal, ⟨v, rfl⟩⟩
      left_inv := fun ⟨n, ⟨v, hv⟩⟩ ↦ by subst hv; rfl
      right_inv := fun _ ↦ rfl }

/-- The finite adele ring of a number field is second-countable. -/
theorem secondCountableTopology_finiteAdeleRing :
    SecondCountableTopology (FiniteAdeleRing (𝓞 K) K) := by
  classical
  have _ : Countable (HeightOneSpectrum (𝓞 K)) := countable_heightOneSpectrum K
  have hopen : ∀ v : HeightOneSpectrum (𝓞 K),
      IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := fun v ↦
    Valued.isOpen_valuationSubring _
  have hsc_comp : ∀ v : HeightOneSpectrum (𝓞 K),
      SecondCountableTopology (v.adicCompletion K) := fun v ↦ by
    have _ : IsNonarchimedeanLocalField (v.adicCompletion K) := inferInstance
    exact TauCeti.instSecondCountableTopologyOfIsNonarchimedeanLocalField
  have hle (S : Finset (HeightOneSpectrum (𝓞 K))) :
      Filter.cofinite ≤ 𝓟 (S : Set (HeightOneSpectrum (𝓞 K)))ᶜ :=
    Filter.le_principal_iff.mpr (Filter.mem_cofinite.mpr (by simp))
  let U (S : Finset (HeightOneSpectrum (𝓞 K))) : Set (FiniteAdeleRing (𝓞 K) K) :=
    Set.range (RestrictedProduct.inclusion (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
      (fun v ↦ v.adicCompletionIntegers K) (hle S))
  have hU_open (S : Finset (HeightOneSpectrum (𝓞 K))) : IsOpen (U S) :=
    (RestrictedProduct.isOpenEmbedding_inclusion_principal hopen (hle S)).isOpen_range
  have hU_sc (S : Finset (HeightOneSpectrum (𝓞 K))) : SecondCountableTopology (U S) := by
    have _ : SecondCountableTopology
        (Πʳ v : HeightOneSpectrum (𝓞 K),
          [v.adicCompletion K, v.adicCompletionIntegers K]_[𝓟 (S : Set _)ᶜ]) :=
      RestrictedProduct.isEmbedding_coe_of_principal.secondCountableTopology
    exact (RestrictedProduct.isOpenEmbedding_inclusion_principal hopen
      (hle S)).toHomeomorph.symm.secondCountableTopology
  have hU_cover : ⋃ S : Finset (HeightOneSpectrum (𝓞 K)), U S = Set.univ := by
    refine Set.eq_univ_of_forall fun a ↦ Set.mem_iUnion.mpr ?_
    have hfin : {v : HeightOneSpectrum (𝓞 K) | a v ∉ v.adicCompletionIntegers K}.Finite := a.2
    refine ⟨hfin.toFinset, ?_⟩
    have hmem : ∀ v ∈ (hfin.toFinset : Set (HeightOneSpectrum (𝓞 K)))ᶜ,
        a v ∈ v.adicCompletionIntegers K := by
      intro v hv
      by_contra hnot
      exact hv (hfin.mem_toFinset.mpr hnot)
    exact RestrictedProduct.exists_inclusion_eq_of_eventually
      (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
      (fun v ↦ v.adicCompletionIntegers K) (hle hfin.toFinset) hmem
  exact secondCountableTopology_of_countable_cover hU_open hU_cover

/-- The full adele ring of a number field is second-countable. -/
theorem secondCountableTopology_adeleRing :
    SecondCountableTopology (AdeleRing (𝓞 K) K) := by
  have _ : SecondCountableTopology (InfiniteAdeleRing K) :=
    (InfiniteAdeleRing.homeomorphMixedSpace K).secondCountableTopology
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K) :=
    secondCountableTopology_finiteAdeleRing K
  exact inferInstanceAs <| SecondCountableTopology (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)

/-- The idele group of a number field is second-countable. -/
theorem secondCountableTopology_ideleGroup :
    SecondCountableTopology (IdeleGroup (𝓞 K) K) := by
  have _ : SecondCountableTopology (AdeleRing (𝓞 K) K) :=
    secondCountableTopology_adeleRing K
  have _ : SecondCountableTopology (AdeleRing (𝓞 K) K)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact (Units.isEmbedding_embedProduct (M := AdeleRing (𝓞 K) K)).secondCountableTopology

/-- **The idele class group of any number field is second-countable.** -/
theorem secondCountableTopology_ideleClassGroup :
    SecondCountableTopology (IdeleClassGroup (𝓞 K) K) := by
  have _ : SecondCountableTopology (IdeleGroup (𝓞 K) K) :=
    secondCountableTopology_ideleGroup K
  exact QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology

/-- The idele class norm `ideleClassNorm : IdeleClassGroup (𝓞 K) K →ₜ* ℝ≥0ˣ` bundled as a
continuous monoid homomorphism. -/
noncomputable def ideleClassNormHom : IdeleClassGroup (𝓞 K) K →ₜ* ℝ≥0ˣ :=
  ContinuousMonoidHom.mk ideleClassNorm continuous_ideleClassNorm

@[simp]
theorem ideleClassNormHom_apply (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassNormHom K c = ideleClassNorm c :=
  rfl

/-- **The idele class group of any number field is an $\mathbb{R}_{>0}$-modulated group**:
`ideleClassNormHom K` is continuous, proper, and surjective onto $\mathbb{R}_{>0}$, and admits
a continuous homomorphic section at every infinite place. -/
theorem isModulatedHom_ideleClassNorm :
    IsModulatedHom (ideleClassNormHom K) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hker : ((ideleClassNormHom K).ker : Set (IdeleClassGroup (𝓞 K) K)) =
      (IdeleClassGroup.normOne K : Set (IdeleClassGroup (𝓞 K) K)) := by
    ext c
    simp [MonoidHom.mem_ker]
  refine isModulatedHom_of_compact_ker_of_rightInverse
    (ideleClassNormHom K) (ideleClassNormSection K w)
    (ideleClassNorm_ideleClassNormSection w) ?_
  rw [hker]
  exact IdeleClassGroup.isCompact_normOne K

end NumberFieldIdeleClassGroup

end HarmonicAnalysis
