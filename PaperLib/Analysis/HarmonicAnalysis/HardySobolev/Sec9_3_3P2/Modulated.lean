module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.MeasureTheory.Function.WeightL2Isometry
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Modulated Locally Compact Abelian Groups, Hardy–Sobolev Weights, and Cut-Off Integrals

This module defines $\mathbb{R}_{>0}$-modulated locally compact abelian groups
(`MeasureTheory.ModulatedLCA`), their compact norm-one kernel subgroup and continuous section
splitting $G \simeq_{t*} G_1 \times \mathbb{R}_{>0}$, the matched product Haar measure
$\mu_G = \mu_1 \otimes (dt/t)$, Hardy–Sobolev weights
$w_{I,s}(g) = \max(|g|^{-2\alpha}, |g|^{2\alpha})(1 + (\log|g|)^2)^{s/2}$ and their equivalent
smooth counterparts (`MeasureTheory.hardySobolevWeightFun`,
`MeasureTheory.hardySobolevSmoothWeightFun`, `MeasureTheory.ModulatedLCA.HardySobolevL2`),
quasi-character twists $\phi \mapsto |\cdot|_G^b\,\phi$ intertwining
$W_{b + I}^{s,2}(G) \simeq W_I^{s,2}(G)$, and the asymptotic evaluation of the smoothed cut-off
diagonal integral $\int_G \varphi(1)\,\rho_\Lambda(g)\,d\mu_G(g)$ as $\Lambda \to +\infty$ with
$\varepsilon(\Lambda)\Lambda = o(1)$.

## Main declarations

- `MeasureTheory.nnrealUnitsLogEquiv`, `MeasureTheory.nnrealUnitsHaar`,
  `MeasureTheory.integral_nnrealUnitsHaar_eq_setIntegral`: the multiplicative group isomorphism
  $\mathbb{R}_{>0} \simeq_{t*} \mathrm{Multiplicative}\,\mathbb{R}$, its canonical Haar measure
  $dt/t$, and the Lebesgue set-integral formula.
- `MeasureTheory.ModulatedLCA`, `MeasureTheory.ModulatedLCA.normOneSubgroup`,
  `MeasureTheory.ModulatedLCA.kerProdEquiv`, `MeasureTheory.ModulatedLCA.productHaarMeasure`:
  $\mathbb{R}_{>0}$-modulated LCA groups, compact norm-one kernel $G_1$, section splitting
  $G \simeq_{t*} G_1 \times \mathbb{R}_{>0}$, and Haar measure disintegration matching
  $\mu_1 \otimes (dt/t)$.
- `MeasureTheory.hardySobolevWeightFun`, `MeasureTheory.hardySobolevSmoothWeightFun`,
  `MeasureTheory.hardySobolevIntervalWeightFun`, `MeasureTheory.ModulatedLCA.HardySobolevL2`,
  `MeasureTheory.ModulatedLCA.quasiCharTwistEquiv`: Hardy–Sobolev weights (symmetric and general
  intervals), smooth weight equivalence, weighted $L^2$ Hilbert spaces $W_I^{s,2}(G)$, and the
  quasi-character shift isometry $W_{b + I}^{s,2}(G) \simeq W_I^{s,2}(G)$.
- `MeasureTheory.ModulatedLCA.integral_cutoff_eq_three_terms`,
  `MeasureTheory.ModulatedLCA.norm_cutoff_shell_integrals_le`,
  `MeasureTheory.tendsto_cutoff_log_shell_error`,
  `MeasureTheory.tendsto_cutoff_log_core_sub_two_log`,
  `MeasureTheory.ModulatedLCA.tendsto_cutoff_integral_sub_two_log_mul`: exact three-term shell
  decomposition, shell bound, logarithmic asymptotics, and the trace-integral asymptotic
  $2\mu_1(G_1)\varphi(1)\log\Lambda + o(1)$.

## Source correspondence

Corresponds to the modulated-group splitting, cut-off diagonal integral evaluation, and
quasi-character interval-shift reduction of Section 9.3.3.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Multiplicative Haar measure on `ℝ≥0ˣ` -/

section MultHaarUnits

/-- The positive-real value of a unit `t : ℝ≥0ˣ` is strictly positive. -/
private lemma nnrealUnits_coe_pos (t : ℝ≥0ˣ) : (0 : ℝ) < ((t : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt

/-- Construct a unit in `ℝ≥0ˣ` from a strictly positive real number. -/
def nnrealUnitsOfPos {r : ℝ} (hr : 0 < r) : ℝ≥0ˣ :=
  Units.mk0 (⟨r, hr.le⟩ : ℝ≥0) (by intro h; exact hr.ne' (congrArg NNReal.toReal h))

/-- Coercion of `nnrealUnitsOfPos hr` back to `ℝ` equals `r`. -/
@[simp, grind =]
theorem coe_nnrealUnitsOfPos {r : ℝ} (hr : 0 < r) :
    ((nnrealUnitsOfPos hr : ℝ≥0) : ℝ) = r := rfl

/-- Round-trip identity `nnrealUnitsOfPos hr = t` when `hr : 0 < ((t : ℝ≥0) : ℝ)`. -/
@[simp, grind =]
theorem nnrealUnitsOfPos_coe (t : ℝ≥0ˣ) (hr : (0 : ℝ) < ((t : ℝ≥0) : ℝ)) :
    nnrealUnitsOfPos hr = t := by
  ext; rfl

/-- Continuous group isomorphism `(ℝ≥0ˣ) ≃ₜ* Multiplicative ℝ` given by `Real.log`. -/
def nnrealUnitsLogEquiv : ℝ≥0ˣ ≃ₜ* Multiplicative ℝ where
  toFun t := Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ))
  invFun x := nnrealUnitsOfPos (Real.exp_pos (Multiplicative.toAdd x))
  left_inv t := by
    ext
    exact Real.exp_log (nnrealUnits_coe_pos t)
  right_inv x := by
    change Multiplicative.ofAdd (Real.log (Real.exp (Multiplicative.toAdd x))) = x
    rw [Real.log_exp]
    rfl
  map_mul' s t := by
    change Multiplicative.ofAdd (Real.log (((s : ℝ≥0) : ℝ) * ((t : ℝ≥0) : ℝ))) =
      Multiplicative.ofAdd (Real.log ((s : ℝ≥0) : ℝ) + Real.log ((t : ℝ≥0) : ℝ))
    rw [Real.log_mul (nnrealUnits_coe_pos s).ne' (nnrealUnits_coe_pos t).ne']
  continuous_toFun := by
    have hpos : ∀ t : ℝ≥0ˣ, ((t : ℝ≥0) : ℝ) ≠ 0 := fun t ↦ (nnrealUnits_coe_pos t).ne'
    exact continuous_ofAdd.comp ((NNReal.continuous_coe.comp Units.continuous_val).log hpos)
  continuous_invFun := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact (Real.continuous_exp.comp continuous_toAdd).subtype_mk _
    · have hinv : (fun x : Multiplicative ℝ ↦
          (((nnrealUnitsOfPos (Real.exp_pos (Multiplicative.toAdd x)))⁻¹ : ℝ≥0ˣ) : ℝ≥0)) =
          fun x ↦ (⟨Real.exp (-Multiplicative.toAdd x), (Real.exp_pos _).le⟩ : ℝ≥0) := by
        funext x
        apply NNReal.eq
        change ((nnrealUnitsOfPos (Real.exp_pos (Multiplicative.toAdd x)) : ℝ≥0) : ℝ)⁻¹ =
          Real.exp (-Multiplicative.toAdd x)
        rw [coe_nnrealUnitsOfPos, Real.exp_neg]
      rw [hinv]
      exact (Real.continuous_exp.comp continuous_toAdd.neg).subtype_mk _

/-- Evaluative formula for `nnrealUnitsLogEquiv`. -/
@[simp, grind =]
theorem nnrealUnitsLogEquiv_apply (t : ℝ≥0ˣ) :
    Multiplicative.toAdd (nnrealUnitsLogEquiv t) = Real.log ((t : ℝ≥0) : ℝ) := rfl

/-- Evaluative formula for `nnrealUnitsLogEquiv.symm`. -/
@[simp, grind =]
theorem coe_nnrealUnitsLogEquiv_symm_apply (x : Multiplicative ℝ) :
    ((nnrealUnitsLogEquiv.symm x : ℝ≥0ˣ) : ℝ) = Real.exp (Multiplicative.toAdd x) := rfl

/-- `ℝ≥0ˣ` is second-countable because it is homeomorphic to `ℝ`. -/
instance instSecondCountableTopologyNnrealUnits : SecondCountableTopology ℝ≥0ˣ :=
  nnrealUnitsLogEquiv.toHomeomorph.secondCountableTopology

/-- The coercion `ℝ≥0ˣ → ℝ` is an open topological embedding onto `(0, ∞)`. -/
theorem isOpenEmbedding_nnrealUnits_coe :
    Topology.IsOpenEmbedding (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) := by
  have hinj : Function.Injective (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
    NNReal.coe_injective.comp fun _ _ h ↦ Units.ext h
  have hrange : Set.range (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) = Ioi (0 : ℝ) := by
    ext r
    simp only [Set.mem_range, mem_Ioi]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ nnrealUnits_coe_pos t, fun hr ↦ ⟨nnrealUnitsOfPos hr, rfl⟩⟩
  have hcont : Continuous (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp Units.continuous_val
  have hind : Topology.IsInducing (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) := by
    let g : Ioi (0 : ℝ) → ℝ≥0ˣ :=
      fun r ↦ nnrealUnitsLogEquiv.symm (Multiplicative.ofAdd (Real.log (r : ℝ)))
    have hg_cont : Continuous g :=
      nnrealUnitsLogEquiv.symm.continuous.comp <|
        continuous_ofAdd.comp (continuous_subtype_val.log fun r ↦ r.2.ne')
    have hgt (u : ℝ≥0ˣ) : g ⟨((u : ℝ≥0) : ℝ), mem_Ioi.2 (nnrealUnits_coe_pos u)⟩ = u := by
      ext
      change Real.exp (Real.log ((u : ℝ≥0) : ℝ)) = ((u : ℝ≥0) : ℝ)
      exact Real.exp_log (nnrealUnits_coe_pos u)
    refine Topology.isInducing_iff_nhds.2 fun t ↦
      le_antisymm (hcont.continuousAt.tendsto.le_comap) ?_
    intro s hs
    let pt : Ioi (0 : ℝ) := ⟨((t : ℝ≥0) : ℝ), mem_Ioi.2 (nnrealUnits_coe_pos t)⟩
    have hpre : g ⁻¹' s ∈ 𝓝 pt := by
      refine hg_cont.continuousAt.preimage_mem_nhds ?_
      rw [hgt t]
      exact hs
    rw [nhds_subtype_eq_comap] at hpre
    obtain ⟨U, hU, hUs⟩ := Filter.mem_comap.1 hpre
    refine Filter.mem_comap.2
      ⟨U ∩ Ioi (0 : ℝ), Filter.inter_mem hU (isOpen_Ioi.mem_nhds (nnrealUnits_coe_pos t)), ?_⟩
    intro u hu
    have hmem : g ⟨((u : ℝ≥0) : ℝ), hu.2⟩ ∈ s := hUs hu.1
    rwa [hgt u] at hmem
  exact ⟨⟨hind, hinj⟩, hrange ▸ isOpen_Ioi⟩

/-- `ℝ≥0ˣ` carries the Borel σ-algebra (matching `Units.instMeasurableSpace`). -/
instance instBorelSpaceNnrealUnits : BorelSpace ℝ≥0ˣ := by
  refine ⟨?_⟩
  have h1 : Units.instMeasurableSpace (M := ℝ≥0) =
      MeasurableSpace.comap (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ))
        (inferInstance : MeasurableSpace ℝ) := by
    change MeasurableSpace.comap Units.val (MeasurableSpace.comap Subtype.val _) = _
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [h1, Real.borelSpace.measurable_eq, ← borel_comap,
    isOpenEmbedding_nnrealUnits_coe.isInducing.eq_induced]

/-- The coercion `ℝ≥0ˣ → ℝ` is a measurable embedding. -/
theorem measurableEmbedding_nnrealUnits_coe :
    MeasurableEmbedding (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
  isOpenEmbedding_nnrealUnits_coe.measurableEmbedding

/-- The canonical multiplicative Haar measure `dt / t` on `ℝ≥0ˣ`, constructed as the pushforward of
Lebesgue measure along `x ↦ exp x`. -/
def nnrealUnitsHaar : Measure ℝ≥0ˣ :=
  (volume : Measure ℝ).map (fun x : ℝ ↦ nnrealUnitsLogEquiv.symm (Multiplicative.ofAdd x))

/-- Definitional formula for `nnrealUnitsHaar`. -/
theorem nnrealUnitsHaar_def :
    nnrealUnitsHaar =
      (volume : Measure ℝ).map (fun x : ℝ ↦ nnrealUnitsLogEquiv.symm (Multiplicative.ofAdd x)) :=
  rfl

/-- `nnrealUnitsHaar` pushes forward under the coercion `ℝ≥0ˣ → ℝ` to `TauCeti.multHaar`. -/
theorem map_coe_nnrealUnitsHaar :
    nnrealUnitsHaar.map (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) = TauCeti.multHaar := by
  have hmeas1 : Measurable (fun x : ℝ ↦ nnrealUnitsLogEquiv.symm (Multiplicative.ofAdd x)) :=
    (nnrealUnitsLogEquiv.symm.continuous.comp continuous_ofAdd).measurable
  have hmeas2 : Measurable (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.comp Units.continuous_val).measurable
  rw [nnrealUnitsHaar_def, Measure.map_map hmeas2 hmeas1]
  have hcomp : ((fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) ∘
      fun x : ℝ ↦ nnrealUnitsLogEquiv.symm (Multiplicative.ofAdd x)) = Real.exp := by
    ext x
    simp
  rw [hcomp, TauCeti.map_volume_exp]

instance instIsMulLeftInvariantNnrealUnitsHaar : nnrealUnitsHaar.IsMulLeftInvariant where
  map_mul_left_eq_self a := by
    have hmeas_exp : Measurable (fun x : ℝ ↦ nnrealUnitsLogEquiv.symm (Multiplicative.ofAdd x)) :=
      (nnrealUnitsLogEquiv.symm.continuous.comp continuous_ofAdd).measurable
    have hmeas_mul : Measurable (fun t : ℝ≥0ˣ ↦ a * t) :=
      (continuous_const.mul continuous_id).measurable
    rw [nnrealUnitsHaar_def, Measure.map_map hmeas_mul hmeas_exp]
    have hcomp : ((a * ·) ∘ fun x : ℝ ↦ nnrealUnitsLogEquiv.symm (Multiplicative.ofAdd x)) =
        (fun x : ℝ ↦ nnrealUnitsLogEquiv.symm (Multiplicative.ofAdd x)) ∘
          (Real.log ((a : ℝ≥0) : ℝ) + ·) := by
      ext x
      simp only [Function.comp_apply, Units.val_mul, NNReal.coe_mul,
        coe_nnrealUnitsLogEquiv_symm_apply, toAdd_ofAdd, Real.exp_add,
        Real.exp_log (nnrealUnits_coe_pos a)]
    rw [hcomp, ← Measure.map_map hmeas_exp (measurable_const_add _), map_add_left_eq_self]

instance instIsHaarMeasureNnrealUnitsHaar : nnrealUnitsHaar.IsHaarMeasure := by
  let he : Homeomorph ℝ ℝ≥0ˣ :=
    { toFun := fun x ↦ nnrealUnitsLogEquiv.symm (Multiplicative.ofAdd x)
      invFun := fun t ↦ Multiplicative.toAdd (nnrealUnitsLogEquiv t)
      left_inv := fun x ↦ by
        change Real.log (Real.exp x) = x
        exact Real.log_exp x
      right_inv := fun t ↦ by
        ext
        exact Real.exp_log (nnrealUnits_coe_pos t)
      continuous_toFun := nnrealUnitsLogEquiv.symm.continuous.comp continuous_ofAdd
      continuous_invFun := continuous_toAdd.comp nnrealUnitsLogEquiv.continuous }
  have hdef : nnrealUnitsHaar = (volume : Measure ℝ).map he := rfl
  refine { toIsMulLeftInvariant := inferInstance, lt_top_of_isCompact := ?_, open_pos := ?_ }
  · intro K hK
    rw [hdef, Measure.map_apply he.continuous.measurable hK.measurableSet]
    exact (he.isCompact_preimage.mpr hK).measure_lt_top
  · intro U hU hUne
    rw [hdef, Measure.map_apply he.continuous.measurable hU.measurableSet]
    obtain ⟨t, ht⟩ := hUne
    exact ((hU.preimage he.continuous).measure_pos volume ⟨he.symm t, by simpa using ht⟩).ne'

instance instSigmaFiniteNnrealUnitsHaar : SigmaFinite nnrealUnitsHaar := by
  have : LocallyCompactSpace ℝ≥0ˣ := isOpenEmbedding_nnrealUnits_coe.locallyCompactSpace
  infer_instance

/-- Integrating a function on `ℝ≥0ˣ` against `nnrealUnitsHaar` equals integrating `t⁻¹ • f t`
over `(0, ∞)` with respect to Lebesgue measure. -/
theorem integral_nnrealUnitsHaar_eq_setIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ t : ℝ≥0ˣ, f ((t : ℝ≥0) : ℝ) ∂nnrealUnitsHaar =
      ∫ r in Ioi (0 : ℝ), r⁻¹ • f r := by
  rw [← TauCeti.integral_multHaar_eq_setIntegral, ← map_coe_nnrealUnitsHaar,
    measurableEmbedding_nnrealUnits_coe.integral_map]

/-- Integrability with respect to `nnrealUnitsHaar` is equivalent to integrability of `r⁻¹ • f r`
on `(0, ∞)`. -/
theorem integrable_nnrealUnitsHaar_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} :
    Integrable (fun t : ℝ≥0ˣ ↦ f ((t : ℝ≥0) : ℝ)) nnrealUnitsHaar ↔
      IntegrableOn (fun r : ℝ ↦ r⁻¹ • f r) (Ioi 0) volume := by
  rw [← TauCeti.integrable_multHaar_iff, ← map_coe_nnrealUnitsHaar,
    measurableEmbedding_nnrealUnits_coe.integrable_map_iff]
  rfl

end MultHaarUnits

/-! ### `ℝ>0`-modulated locally compact abelian groups -/

section ModulatedLCA

/-- An **$\mathbb{R}_{>0}$-modulated locally compact abelian group**: a second-countable locally
compact Hausdorff abelian group `G` equipped with a continuous proper surjective module
homomorphism `modHom : G →ₜ* ℝ≥0ˣ` and a continuous homomorphic section `sectionHom : ℝ≥0ˣ →ₜ* G`.
-/
structure ModulatedLCA (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] where
  /-- The continuous module homomorphism `| · |_G : G → ℝ>0`. -/
  modHom : G →ₜ* ℝ≥0ˣ
  /-- Properness of `modHom` (so the norm-one kernel `G₁` is compact). -/
  isProperMap_modHom : IsProperMap modHom
  /-- A continuous homomorphic section `τ : ℝ>0 → G` of `modHom`. -/
  sectionHom : ℝ≥0ˣ →ₜ* G
  /-- Right-inverse property `|τ(t)|_G = t`. -/
  modHom_sectionHom : ∀ t : ℝ≥0ˣ, modHom (sectionHom t) = t

namespace ModulatedLCA

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (M : ModulatedLCA G)

/-- The positive real modulus `|g|_G ∈ ℝ` of an element `g : G`. -/
def modulus (g : G) : ℝ := ((M.modHom g : ℝ≥0) : ℝ)

/-- Definitional formula for `ModulatedLCA.modulus`. -/
theorem modulus_def (g : G) : M.modulus g = ((M.modHom g : ℝ≥0) : ℝ) := rfl

/-- The modulus is strictly positive everywhere on `G`. -/
theorem modulus_pos (g : G) : 0 < M.modulus g := nnrealUnits_coe_pos (M.modHom g)

/-- The modulus is nonzero everywhere on `G`. -/
theorem modulus_ne_zero (g : G) : M.modulus g ≠ 0 := (M.modulus_pos g).ne'

/-- The modulus is continuous on `G`. -/
theorem continuous_modulus : Continuous M.modulus :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp M.modHom.continuous)

@[simp, grind =]
theorem modulus_one : M.modulus 1 = 1 := by
  simp [modulus_def]

@[simp, grind =]
theorem modulus_mul (g h : G) : M.modulus (g * h) = M.modulus g * M.modulus h := by
  simp [modulus_def]

@[simp, grind =]
theorem modulus_inv (g : G) : M.modulus g⁻¹ = (M.modulus g)⁻¹ := by
  simp [modulus_def]

@[simp, grind =]
theorem modulus_sectionHom (t : ℝ≥0ˣ) : M.modulus (M.sectionHom t) = ((t : ℝ≥0) : ℝ) := by
  simp [modulus_def, M.modHom_sectionHom t]

/-- `modHom` is surjective onto `ℝ≥0ˣ`. -/
theorem surjective_modHom : Function.Surjective M.modHom :=
  fun t ↦ ⟨M.sectionHom t, M.modHom_sectionHom t⟩

/-- The norm-one kernel subgroup `G₁ = ker | · |_G ≤ G`. -/
def normOneSubgroup : Subgroup G := M.modHom.toMonoidHom.ker

/-- Membership in `normOneSubgroup`. -/
@[simp, grind =]
theorem mem_normOneSubgroup_iff {g : G} : g ∈ M.normOneSubgroup ↔ M.modHom g = 1 :=
  Iff.rfl

/-- `G₁ = ker | · |_G` is compact because `modHom` is proper. -/
theorem isCompact_normOneSubgroup : IsCompact (M.normOneSubgroup : Set G) := by
  have heq : (M.normOneSubgroup : Set G) = M.modHom ⁻¹' {1} := by
    ext g; simp
  rw [heq]
  exact M.isProperMap_modHom.isCompact_preimage isCompact_singleton

/-- Compactness instance on the norm-one kernel `G₁`. -/
instance instCompactSpaceNormOneSubgroup : CompactSpace M.normOneSubgroup :=
  isCompact_iff_compactSpace.mp M.isCompact_normOneSubgroup

/-- The norm-one kernel `G₁` is closed in `G`. -/
theorem isClosed_normOneSubgroup : IsClosed (M.normOneSubgroup : Set G) :=
  M.isCompact_normOneSubgroup.isClosed

/-- Continuous topological group splitting `G ≃ₜ* G₁ × ℝ>0` induced by `sectionHom`. -/
def kerProdEquiv : G ≃ₜ* M.normOneSubgroup × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.modHom M.sectionHom M.modHom_sectionHom
    (fun _ ↦ Iff.rfl)

/-- The inverse of `kerProdEquiv` sends `(g₀, t)` to `g₀ * τ(t)`. -/
@[simp, grind =]
theorem kerProdEquiv_symm_apply (p : M.normOneSubgroup × ℝ≥0ˣ) :
    M.kerProdEquiv.symm p = (p.1 : G) * M.sectionHom p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply M.modHom M.sectionHom
    M.modHom_sectionHom (fun _ ↦ Iff.rfl) p

/-- The second component of `kerProdEquiv` is `modHom`. -/
@[simp, grind =]
theorem kerProdEquiv_apply_snd (g : G) : (M.kerProdEquiv g).2 = M.modHom g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd M.modHom M.sectionHom
    M.modHom_sectionHom (fun _ ↦ Iff.rfl) g

/-- The norm-one component of `kerProdEquiv`. -/
@[simp, grind =]
theorem coe_kerProdEquiv_apply_fst (g : G) :
    ((M.kerProdEquiv g).1 : G) = g * (M.sectionHom (M.modHom g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst M.modHom M.sectionHom
    M.modHom_sectionHom (fun _ ↦ Iff.rfl) g

/-- Measurable equivalence `G ≃ᵐ G₁ × ℝ>0` underlying `kerProdEquiv`. -/
def kerProdMeasurableEquiv [MeasurableSpace G] [BorelSpace G] :
    G ≃ᵐ M.normOneSubgroup × ℝ≥0ˣ :=
  M.kerProdEquiv.toHomeomorph.toMeasurableEquiv

/-- The underlying function of `kerProdMeasurableEquiv.symm` equals `kerProdEquiv.symm`. -/
theorem coe_kerProdMeasurableEquiv_symm [MeasurableSpace G] [BorelSpace G] :
    (M.kerProdMeasurableEquiv.symm : M.normOneSubgroup × ℝ≥0ˣ → G) = M.kerProdEquiv.symm := rfl

/-- The product Haar measure on `G` obtained by pushing forward `μ₁ ⊗ (dt/t)` along
`(g₀, t) ↦ g₀ * τ(t)`. -/
def productHaarMeasure [MeasurableSpace G] (μ₁ : Measure M.normOneSubgroup) :
    Measure G :=
  (μ₁.prod nnrealUnitsHaar).map M.kerProdEquiv.symm

/-- Definitional formula for `productHaarMeasure`. -/
theorem productHaarMeasure_def [MeasurableSpace G]
    (μ₁ : Measure M.normOneSubgroup) :
    M.productHaarMeasure μ₁ = (μ₁.prod nnrealUnitsHaar).map M.kerProdEquiv.symm := rfl

/-- `kerProdEquiv.symm` is measure-preserving from `μ₁ ⊗ (dt/t)` to `productHaarMeasure μ₁`. -/
theorem measurePreserving_kerProdEquiv_symm [MeasurableSpace G] [BorelSpace G]
    (μ₁ : Measure M.normOneSubgroup) :
    MeasurePreserving M.kerProdEquiv.symm (μ₁.prod nnrealUnitsHaar) (M.productHaarMeasure μ₁) :=
  ⟨M.kerProdEquiv.symm.continuous.measurable, rfl⟩

/-- `kerProdEquiv` is measure-preserving from `productHaarMeasure μ₁` to `μ₁ ⊗ (dt/t)`. -/
theorem measurePreserving_kerProdEquiv [MeasurableSpace G] [BorelSpace G]
    (μ₁ : Measure M.normOneSubgroup) :
    MeasurePreserving M.kerProdEquiv (M.productHaarMeasure μ₁) (μ₁.prod nnrealUnitsHaar) := by
  have hm1 : Measurable (⇑M.kerProdEquiv) := M.kerProdEquiv.continuous.measurable
  have hm2 : Measurable (⇑M.kerProdEquiv.symm) := M.kerProdEquiv.symm.continuous.measurable
  refine ⟨hm1, ?_⟩
  rw [productHaarMeasure_def, Measure.map_map hm1 hm2]
  have hcomp : ((⇑M.kerProdEquiv) ∘ ⇑M.kerProdEquiv.symm) = id := by
    funext p
    exact M.kerProdEquiv.apply_symm_apply p
  rw [hcomp, Measure.map_id]

/-- `productHaarMeasure μ₁` is a Haar measure on `G` whenever `μ₁` is a Haar measure on `G₁`. -/
instance instIsHaarMeasureProductHaarMeasure [MeasurableSpace G] [BorelSpace G]
    (μ₁ : Measure M.normOneSubgroup) [μ₁.IsHaarMeasure] :
    (M.productHaarMeasure μ₁).IsHaarMeasure := by
  have : (μ₁.prod nnrealUnitsHaar).IsHaarMeasure := inferInstance
  exact M.kerProdEquiv.symm.isHaarMeasure_map (μ₁.prod nnrealUnitsHaar)

/-- Fubini disintegration of integrals on `G` with respect to `productHaarMeasure μ₁`:
`∫ g, f g ∂μ_G = ∫ t in (0, ∞), t⁻¹ • ∫ g₀, f (τ(t) * g₀) ∂μ₁`. -/
theorem integral_productHaarMeasure [MeasurableSpace G] [BorelSpace G]
    (μ₁ : Measure M.normOneSubgroup) [SFinite μ₁]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G → E} (hf : Integrable f (M.productHaarMeasure μ₁)) :
    ∫ g, f g ∂(M.productHaarMeasure μ₁) =
      ∫ t : ℝ≥0ˣ, (∫ g₀ : M.normOneSubgroup, f (M.sectionHom t * (g₀ : G)) ∂μ₁)
        ∂nnrealUnitsHaar := by
  have hemb : MeasurableEmbedding M.kerProdEquiv.symm :=
    M.kerProdMeasurableEquiv.symm.measurableEmbedding
  have hcomp : Integrable (fun p : M.normOneSubgroup × ℝ≥0ˣ ↦ f (M.kerProdEquiv.symm p))
      (μ₁.prod nnrealUnitsHaar) :=
    ((M.measurePreserving_kerProdEquiv_symm μ₁).integrable_comp_emb hemb).2 hf
  rw [productHaarMeasure_def, hemb.integral_map, integral_prod_symm _ hcomp]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  refine integral_congr_ae (.of_forall fun g₀ ↦ ?_)
  dsimp only
  rw [kerProdEquiv_symm_apply, mul_comm]

/-- For a finite Haar measure `μ₁` on `G₁`, any function `g ↦ h(|g|_G)` depends only on the
radial coordinate and integrates to `μ₁.real univ • ∫ r in Ioi 0, r⁻¹ • h r`. -/
theorem integral_comp_modulus_productHaarMeasure [MeasurableSpace G] [BorelSpace G]
    (μ₁ : Measure M.normOneSubgroup) [IsFiniteMeasure μ₁]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {h : ℝ → E} (hh : IntegrableOn (fun r : ℝ ↦ r⁻¹ • h r) (Ioi 0) volume) :
    ∫ g, h (M.modulus g) ∂(M.productHaarMeasure μ₁) =
      (μ₁.real Set.univ) • ∫ r in Ioi (0 : ℝ), r⁻¹ • h r := by
  have hemb : MeasurableEmbedding M.kerProdEquiv.symm :=
    M.kerProdMeasurableEquiv.symm.measurableEmbedding
  have hint_t : Integrable (fun t : ℝ≥0ˣ ↦ h ((t : ℝ≥0) : ℝ)) nnrealUnitsHaar :=
    integrable_nnrealUnitsHaar_iff.2 hh
  have hint_prod : Integrable (fun p : M.normOneSubgroup × ℝ≥0ˣ ↦ h ((p.2 : ℝ≥0) : ℝ))
      (μ₁.prod nnrealUnitsHaar) :=
    hint_t.comp_snd μ₁
  have hint_G : Integrable (fun g : G ↦ h (M.modulus g)) (M.productHaarMeasure μ₁) := by
    refine ((M.measurePreserving_kerProdEquiv_symm μ₁).integrable_comp_emb hemb).1 ?_
    refine hint_prod.congr (.of_forall fun p ↦ ?_)
    have hmod : M.modulus (M.kerProdEquiv.symm p) = ((p.2 : ℝ≥0) : ℝ) := by
      rw [kerProdEquiv_symm_apply, modulus_mul,
        show M.modulus (p.1 : G) = 1 by simp [modulus_def, M.mem_normOneSubgroup_iff.1 p.1.2],
        one_mul, modulus_sectionHom]
    exact congrArg h hmod.symm
  rw [M.integral_productHaarMeasure μ₁ hint_G]
  have hinner (t : ℝ≥0ˣ) :
      ∫ g₀ : M.normOneSubgroup, h (M.modulus (M.sectionHom t * (g₀ : G))) ∂μ₁ =
        μ₁.real Set.univ • h ((t : ℝ≥0) : ℝ) := by
    have hconst : (fun g₀ : M.normOneSubgroup ↦ h (M.modulus (M.sectionHom t * (g₀ : G)))) =
        fun _ ↦ h ((t : ℝ≥0) : ℝ) := by
      ext g₀
      rw [modulus_mul, modulus_sectionHom,
        show M.modulus (g₀ : G) = 1 by simp [modulus_def, M.mem_normOneSubgroup_iff.1 g₀.2],
        mul_one]
    rw [hconst, integral_const]
  simp_rw [hinner, integral_smul, integral_nnrealUnitsHaar_eq_setIntegral]

end ModulatedLCA

end ModulatedLCA

/-! ### Hardy–Sobolev weights and weighted $L^2$ spaces $W_I^{s,2}(G)$ -/

section HardySobolevWeights

/-- The canonical Hardy–Sobolev weight on $(0, \infty)$ for symmetric interval
$I = [-\alpha, \alpha]$ and Sobolev order $s \in \mathbb{R}$:
$w_{\alpha, s}(t) = \max(t^{-2\alpha}, t^{2\alpha}) (1 + (\log t)^2)^{s/2}$. -/
def hardySobolevWeightFun (α s t : ℝ) : ℝ :=
  max (t ^ (-2 * α)) (t ^ (2 * α)) * (1 + (Real.log t) ^ 2) ^ (s / 2)

/-- Definitional formula for `hardySobolevWeightFun`. -/
theorem hardySobolevWeightFun_def (α s t : ℝ) :
    hardySobolevWeightFun α s t =
      max (t ^ (-2 * α)) (t ^ (2 * α)) * (1 + (Real.log t) ^ 2) ^ (s / 2) := rfl

/-- The equivalent smooth Hardy–Sobolev weight on $(0, \infty)$:
$w^{\mathrm{sm}}_{\alpha, s}(t) = (t^{-2\alpha} + t^{2\alpha}) (1 + (\log t)^2)^{s/2}$. -/
def hardySobolevSmoothWeightFun (α s t : ℝ) : ℝ :=
  (t ^ (-2 * α) + t ^ (2 * α)) * (1 + (Real.log t) ^ 2) ^ (s / 2)

/-- Definitional formula for `hardySobolevSmoothWeightFun`. -/
theorem hardySobolevSmoothWeightFun_def (α s t : ℝ) :
    hardySobolevSmoothWeightFun α s t =
      (t ^ (-2 * α) + t ^ (2 * α)) * (1 + (Real.log t) ^ 2) ^ (s / 2) := rfl

/-- The general-interval Hardy–Sobolev weight on $(0, \infty)$ for $I = [a, b]$ and order $s$:
$w_{[a,b], s}(t) = \max(t^{2a}, t^{2b}) (1 + (\log t)^2)^{s/2}$. -/
def hardySobolevIntervalWeightFun (a b s t : ℝ) : ℝ :=
  max (t ^ (2 * a)) (t ^ (2 * b)) * (1 + (Real.log t) ^ 2) ^ (s / 2)

/-- Definitional formula for `hardySobolevIntervalWeightFun`. -/
theorem hardySobolevIntervalWeightFun_def (a b s t : ℝ) :
    hardySobolevIntervalWeightFun a b s t =
      max (t ^ (2 * a)) (t ^ (2 * b)) * (1 + (Real.log t) ^ 2) ^ (s / 2) := rfl

/-- On symmetric intervals $[-\alpha, \alpha]$, `hardySobolevIntervalWeightFun` agrees with
`hardySobolevWeightFun`. -/
@[simp, grind =]
theorem hardySobolevIntervalWeightFun_neg (α s t : ℝ) :
    hardySobolevIntervalWeightFun (-α) α s t = hardySobolevWeightFun α s t := by
  simp [hardySobolevIntervalWeightFun_def, hardySobolevWeightFun_def]

/-- Positivity of `hardySobolevIntervalWeightFun` for `t > 0`. -/
theorem hardySobolevIntervalWeightFun_pos (a b s : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < hardySobolevIntervalWeightFun a b s t := by
  rw [hardySobolevIntervalWeightFun_def]
  exact mul_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos ht _) (le_max_left _ _))
    (Real.rpow_pos_of_pos (by positivity) _)

/-- Positivity of `hardySobolevWeightFun` for `t > 0`. -/
theorem hardySobolevWeightFun_pos (α s : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < hardySobolevWeightFun α s t :=
  hardySobolevIntervalWeightFun_neg α s t ▸ hardySobolevIntervalWeightFun_pos (-α) α s ht

/-- Positivity of `hardySobolevSmoothWeightFun` for `t > 0`. -/
theorem hardySobolevSmoothWeightFun_pos (α s : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < hardySobolevSmoothWeightFun α s t := by
  rw [hardySobolevSmoothWeightFun_def]
  exact mul_pos (add_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos ht _))
    (Real.rpow_pos_of_pos (by positivity) _)

/-- Lower equivalence bound: `w_{α, s}(t) ≤ w^{sm}_{α, s}(t)` for `t > 0`. -/
theorem hardySobolevWeightFun_le_smooth (α s : ℝ) {t : ℝ} (ht : 0 < t) :
    hardySobolevWeightFun α s t ≤ hardySobolevSmoothWeightFun α s t := by
  rw [hardySobolevWeightFun_def, hardySobolevSmoothWeightFun_def]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
  exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg ht.le _))
    (le_add_of_nonneg_left (Real.rpow_nonneg ht.le _))

/-- Upper equivalence bound: `w^{sm}_{α, s}(t) ≤ 2 * w_{α, s}(t)` for `t > 0`. -/
theorem hardySobolevSmoothWeightFun_le_two_mul (α s t : ℝ) :
    hardySobolevSmoothWeightFun α s t ≤ 2 * hardySobolevWeightFun α s t := by
  rw [hardySobolevWeightFun_def, hardySobolevSmoothWeightFun_def, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
  linarith [le_max_left (t ^ (-2 * α)) (t ^ (2 * α)), le_max_right (t ^ (-2 * α)) (t ^ (2 * α))]

/-- Shift covariance of `hardySobolevIntervalWeightFun`: shifting the interval `[a, b]` by `c`
multiplies the weight by `t ^ (2 * c)` for `t > 0`. -/
theorem hardySobolevIntervalWeightFun_shift (a b c s : ℝ) {t : ℝ} (ht : 0 < t) :
    hardySobolevIntervalWeightFun (c + a) (c + b) s t =
      t ^ (2 * c) * hardySobolevIntervalWeightFun a b s t := by
  rw [hardySobolevIntervalWeightFun_def, hardySobolevIntervalWeightFun_def, ← mul_assoc]
  congr 1
  have h1 : t ^ (2 * (c + a)) = t ^ (2 * c) * t ^ (2 * a) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have h2 : t ^ (2 * (c + b)) = t ^ (2 * c) * t ^ (2 * b) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  rw [h1, h2, mul_max_of_nonneg _ _ (Real.rpow_nonneg ht.le _)]

/-- Continuity of `hardySobolevIntervalWeightFun a b s` on `(0, ∞)`. -/
theorem continuousOn_hardySobolevIntervalWeightFun (a b s : ℝ) :
    ContinuousOn (hardySobolevIntervalWeightFun a b s) (Ioi 0) := by
  unfold hardySobolevIntervalWeightFun
  refine ContinuousOn.mul ?_ ?_
  · exact ContinuousOn.sup
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (mem_Ioi.1 ht).ne')
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (mem_Ioi.1 ht).ne')
  · refine ContinuousOn.rpow_const ?_ (fun t _ ↦ Or.inl (by positivity))
    exact continuousOn_const.add ((Real.continuousOn_log.mono fun _ ht ↦ (mem_Ioi.1 ht).ne').pow 2)

namespace ModulatedLCA

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (M : ModulatedLCA G)

/-- Hardy–Sobolev weight on `G` for interval `[a, b]` and Sobolev order `s`. -/
def hardySobolevWeight (a b s : ℝ) (g : G) : ℝ :=
  hardySobolevIntervalWeightFun a b s (M.modulus g)

/-- Continuity of `M.hardySobolevWeight a b s` on `G`. -/
theorem continuous_hardySobolevWeight (a b s : ℝ) : Continuous (M.hardySobolevWeight a b s) :=
  (continuousOn_hardySobolevIntervalWeightFun a b s).comp_continuous M.continuous_modulus
    M.modulus_pos

/-- Positivity of `M.hardySobolevWeight a b s` everywhere on `G`. -/
theorem hardySobolevWeight_pos (a b s : ℝ) (g : G) : 0 < M.hardySobolevWeight a b s g :=
  hardySobolevIntervalWeightFun_pos a b s (M.modulus_pos g)

/-- The weighted Haar measure `w_{[a,b], s} · μ` on `G`. -/
def hardySobolevMeasure [MeasurableSpace G] (μ : Measure G) (a b s : ℝ) : Measure G :=
  μ.withDensity fun g ↦ ENNReal.ofReal (M.hardySobolevWeight a b s g)

/-- The Hardy–Sobolev Hilbert space `W_{[a,b]}^{s,2}(G) = L²(G, w_{[a,b], s} · μ; ℂ)`. -/
abbrev HardySobolevL2 [MeasurableSpace G] (μ : Measure G) (a b s : ℝ) : Type _ :=
  Lp ℂ 2 (M.hardySobolevMeasure μ a b s)

/-- The isometric identification `W_{[a,b]}^{s,2}(G) ≃ₗᵢ[ℂ] L²(G, μ; ℂ)` via multiplication by
`√(w_{[a,b], s})`. -/
def hardySobolevToL2Equiv [MeasurableSpace G] [BorelSpace G] (μ : Measure G) (a b s : ℝ) :
    M.HardySobolevL2 μ a b s ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  TauCeti.weightL2Isometry ℂ μ (M.hardySobolevWeight a b s)
    (.of_forall fun g ↦ M.hardySobolevWeight_pos a b s g)
    (M.continuous_hardySobolevWeight a b s).measurable.aemeasurable

/-- The quasi-character shift isometry `W_{[c+a, c+b]}^{s,2}(G) ≃ₗᵢ[ℂ] W_{[a, b]}^{s,2}(G)`
sending `φ ↦ | · |_G ^ c · φ`. -/
def quasiCharTwistEquiv [MeasurableSpace G] [BorelSpace G] (μ : Measure G) (a b c s : ℝ) :
    M.HardySobolevL2 μ (c + a) (c + b) s ≃ₗᵢ[ℂ] M.HardySobolevL2 μ a b s :=
  (M.hardySobolevToL2Equiv μ (c + a) (c + b) s).trans (M.hardySobolevToL2Equiv μ a b s).symm

/-- Almost-everywhere formula for `quasiCharTwistEquiv`: multiplication by `|g|_G ^ c`. -/
theorem coeFn_quasiCharTwistEquiv [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    (a b c s : ℝ) (φ : M.HardySobolevL2 μ (c + a) (c + b) s) :
    M.quasiCharTwistEquiv μ a b c s φ =ᵐ[μ]
      fun g ↦ ((M.modulus g ^ c : ℝ) : ℂ) * φ g := by
  have h1 := TauCeti.coeFn_weightL2Isometry_symm (𝕜 := ℂ) μ (M.hardySobolevWeight a b s)
    (.of_forall fun g ↦ M.hardySobolevWeight_pos a b s g)
    (M.continuous_hardySobolevWeight a b s).measurable.aemeasurable
    (M.hardySobolevToL2Equiv μ (c + a) (c + b) s φ)
  have h2 := TauCeti.coeFn_weightL2Isometry (𝕜 := ℂ) μ (M.hardySobolevWeight (c + a) (c + b) s)
    (.of_forall fun g ↦ M.hardySobolevWeight_pos (c + a) (c + b) s g)
    (M.continuous_hardySobolevWeight (c + a) (c + b) s).measurable.aemeasurable φ
  filter_upwards [h1, h2] with g hg1 hg2
  change ((TauCeti.weightL2Isometry ℂ μ (M.hardySobolevWeight a b s) _ _).symm
    (M.hardySobolevToL2Equiv μ (c + a) (c + b) s φ)) g = _
  rw [hg1]
  change (√(M.hardySobolevWeight a b s g))⁻¹ •
    ((TauCeti.weightL2Isometry ℂ μ (M.hardySobolevWeight (c + a) (c + b) s) _ _) φ) g = _
  rw [hg2, smul_smul, Complex.real_smul]
  congr 1
  have hshift : M.hardySobolevWeight (c + a) (c + b) s g =
      M.modulus g ^ (2 * c) * M.hardySobolevWeight a b s g :=
    hardySobolevIntervalWeightFun_shift a b c s (M.modulus_pos g)
  have hsqrt : √(M.hardySobolevWeight (c + a) (c + b) s g) =
      M.modulus g ^ c * √(M.hardySobolevWeight a b s g) := by
    rw [hshift, Real.sqrt_mul (Real.rpow_nonneg (M.modulus_pos g).le _)]
    congr 1
    rw [show (2 * c : ℝ) = c * 2 by ring, Real.rpow_mul (M.modulus_pos g).le, Real.rpow_two,
      Real.sqrt_sq (Real.rpow_nonneg (M.modulus_pos g).le _)]
  rw [hsqrt, ← mul_assoc, mul_comm (√(M.hardySobolevWeight a b s g))⁻¹, mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.2 (M.hardySobolevWeight_pos a b s g)).ne', mul_one]

/-- Conjugation by a continuous linear equivalence preserves the trace-class ideal and the
canonical operator trace of any trace-class endomorphism. -/
theorem operatorTrace_conj_continuousLinearEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃L[ℂ] H₂) (T : H₁ →L[ℂ] H₁)
    (hT : T.nuclearENorm < ⊤) :
    (U.toContinuousLinearMap ∘L T ∘L U.symm.toContinuousLinearMap).operatorTrace =
      T.operatorTrace := by
  have hTU : (T ∘L U.symm.toContinuousLinearMap).nuclearENorm < ⊤ :=
    (ContinuousLinearMap.nuclearENorm_comp_comp_le (ContinuousLinearMap.id ℂ H₁) T
      U.symm.toContinuousLinearMap).trans_lt <| by
        simpa using ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hT) eNorm_lt_top
  rw [ContinuousLinearMap.operatorTrace_comp_comm hTU U.toContinuousLinearMap,
    ContinuousLinearMap.comp_assoc]
  have hinv : U.symm.toContinuousLinearMap ∘L U.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ H₁ := by
    ext x; simp
  rw [hinv, ContinuousLinearMap.comp_id]

end ModulatedLCA

end HardySobolevWeights

/-! ### Cut-off diagonal integral splitting and `2 log Λ + o(1)` asymptotics -/

section CutoffAsymptotics

/-- The logarithmic shell error `log((Λ⁻¹ + ε) / Λ⁻¹) + log(Λ / (Λ - ε))` tends to `0` as
`Λ → +∞` whenever `0 ≤ ε(Λ)` and `ε(Λ) * Λ → 0`. -/
theorem tendsto_cutoff_log_shell_error {ε : ℝ → ℝ}
    (hε_nn : ∀ᶠ Λ in atTop, 0 ≤ ε Λ)
    (hε_mul : Tendsto (fun Λ : ℝ ↦ ε Λ * Λ) atTop (𝓝 0)) :
    Tendsto (fun Λ : ℝ ↦ Real.log ((Λ⁻¹ + ε Λ) / Λ⁻¹) + Real.log (Λ / (Λ - ε Λ)))
      atTop (𝓝 0) := by
  have hterm1 : Tendsto (fun Λ : ℝ ↦ Real.log ((Λ⁻¹ + ε Λ) / Λ⁻¹)) atTop (𝓝 0) := by
    have harg : Tendsto (fun Λ : ℝ ↦ 1 + ε Λ * Λ) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hε_mul
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp harg
    rw [Real.log_one] at hlog
    refine hlog.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    change Real.log (1 + ε Λ * Λ) = Real.log ((Λ⁻¹ + ε Λ) / Λ⁻¹)
    congr 1
    field_simp [hΛ.ne']
  have hterm2 : Tendsto (fun Λ : ℝ ↦ Real.log (Λ / (Λ - ε Λ))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun Λ : ℝ ↦ ε Λ / Λ) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hε_mul
      · filter_upwards [hε_nn, eventually_gt_atTop (0 : ℝ)] with Λ h1 h2
        exact div_nonneg h1 h2.le
      · filter_upwards [hε_nn, eventually_ge_atTop (1 : ℝ)] with Λ h1 h2
        rw [div_le_iff₀ (zero_lt_one.trans_le h2)]
        have hΛ2 : 1 ≤ Λ * Λ := by nlinarith
        nlinarith
    have hden : Tendsto (fun Λ : ℝ ↦ 1 - ε Λ / Λ) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    have hinv : Tendsto (fun Λ : ℝ ↦ (1 - ε Λ / Λ)⁻¹) atTop (𝓝 1) := by
      simpa using hden.inv₀ one_ne_zero
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hinv
    rw [Real.log_one] at hlog
    refine hlog.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hden.eventually (Ioi_mem_nhds zero_lt_one)] with
      Λ hΛ hden_pos
    change Real.log (1 - ε Λ / Λ)⁻¹ = Real.log (Λ / (Λ - ε Λ))
    congr 1
    have hsub_ne : Λ - ε Λ ≠ 0 := by
      intro h0
      have : 1 - ε Λ / Λ = 0 := by field_simp [hΛ.ne']; linarith
      linarith [mem_Ioi.1 hden_pos]
    field_simp [hΛ.ne', hsub_ne]
  simpa using hterm1.add hterm2

/-- The core logarithmic factor `log((Λ - ε(Λ)) / (Λ⁻¹ + ε(Λ))) - 2 * log Λ` tends to `0` as
`Λ → +∞` whenever `0 ≤ ε(Λ)` and `ε(Λ) * Λ → 0`. -/
theorem tendsto_cutoff_log_core_sub_two_log {ε : ℝ → ℝ}
    (hε_nn : ∀ᶠ Λ in atTop, 0 ≤ ε Λ)
    (hε_mul : Tendsto (fun Λ : ℝ ↦ ε Λ * Λ) atTop (𝓝 0)) :
    Tendsto (fun Λ : ℝ ↦ Real.log ((Λ - ε Λ) / (Λ⁻¹ + ε Λ)) - 2 * Real.log Λ)
      atTop (𝓝 0) := by
  have hshell := tendsto_cutoff_log_shell_error hε_nn hε_mul
  have hneg : Tendsto (fun Λ : ℝ ↦ -(Real.log ((Λ⁻¹ + ε Λ) / Λ⁻¹) + Real.log (Λ / (Λ - ε Λ))))
      atTop (𝓝 0) := by simpa using hshell.neg
  refine hneg.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hε_nn,
    hε_mul.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with Λ hΛ1 hε0 hεΛ
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ1
  have hε_lt : ε Λ < Λ := by
    have h1 : ε Λ * Λ < 1 / 2 := mem_Iio.1 hεΛ
    nlinarith
  have hsub_pos : 0 < Λ - ε Λ := sub_pos.2 hε_lt
  have hadd_pos : 0 < Λ⁻¹ + ε Λ := add_pos_of_pos_of_nonneg (inv_pos.2 hΛ0) hε0
  rw [Real.log_div hadd_pos.ne' (inv_pos.2 hΛ0).ne', Real.log_inv,
    Real.log_div hΛ0.ne' hsub_pos.ne', Real.log_div hsub_pos.ne' hadd_pos.ne']
  ring

namespace ModulatedLCA

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G]
  (M : ModulatedLCA G)

/-- Radial slice average of a function `f : G → ℂ` at radius `r ∈ ℝ` (defined via
`nnrealUnitsOfPos` for `r > 0` and `0` for `r ≤ 0`): `r ↦ ∫ g₀ ∈ G₁, f (τ(r) * g₀) ∂μ₁`. -/
def radialSliceIntegral (μ₁ : Measure M.normOneSubgroup) (f : G → ℂ) (r : ℝ) : ℂ :=
  if hr : 0 < r then
    ∫ g₀ : M.normOneSubgroup, f (M.sectionHom (nnrealUnitsOfPos hr) * (g₀ : G)) ∂μ₁
  else 0

/-- Definitional characterization of `radialSliceIntegral` at positive radius `r > 0`. -/
theorem radialSliceIntegral_of_pos (μ₁ : Measure M.normOneSubgroup) (f : G → ℂ) {r : ℝ}
    (hr : 0 < r) :
    M.radialSliceIntegral μ₁ f r =
      ∫ g₀ : M.normOneSubgroup, f (M.sectionHom (nnrealUnitsOfPos hr) * (g₀ : G)) ∂μ₁ := by
  simp [radialSliceIntegral, hr]

/-- On `t : ℝ≥0ˣ`, `radialSliceIntegral` agrees with integrating `f (τ(t) * g₀)` over `G₁`. -/
theorem radialSliceIntegral_coe (μ₁ : Measure M.normOneSubgroup) (f : G → ℂ) (t : ℝ≥0ˣ) :
    M.radialSliceIntegral μ₁ f ((t : ℝ≥0) : ℝ) =
      ∫ g₀ : M.normOneSubgroup, f (M.sectionHom t * (g₀ : G)) ∂μ₁ := by
  rw [M.radialSliceIntegral_of_pos μ₁ f (nnrealUnits_coe_pos t), nnrealUnitsOfPos_coe]

variable [BorelSpace G]

/-- Disintegration of `∫ g, f g ∂μ_G` as a Lebesgue integral over `(0, ∞)` of
`r⁻¹ • radialSliceIntegral μ₁ f r`. -/
theorem integral_productHaarMeasure_eq_setIntegral_radialSlice
    (μ₁ : Measure M.normOneSubgroup) [SFinite μ₁]
    {f : G → ℂ} (hf : Integrable f (M.productHaarMeasure μ₁)) :
    ∫ g, f g ∂(M.productHaarMeasure μ₁) =
      ∫ r in Ioi (0 : ℝ), r⁻¹ • M.radialSliceIntegral μ₁ f r := by
  rw [M.integral_productHaarMeasure μ₁ hf, ← integral_nnrealUnitsHaar_eq_setIntegral]
  exact integral_congr_ae (.of_forall fun t ↦ (M.radialSliceIntegral_coe μ₁ f t).symm)

/-- Integrability of `r ↦ r⁻¹ • radialSliceIntegral μ₁ f r` on `(0, ∞)` for `f ∈ L¹(μ_G)`. -/
theorem integrableOn_radialSlice (μ₁ : Measure M.normOneSubgroup) [SFinite μ₁]
    {f : G → ℂ} (hf : Integrable f (M.productHaarMeasure μ₁)) :
    IntegrableOn (fun r : ℝ ↦ r⁻¹ • M.radialSliceIntegral μ₁ f r) (Ioi 0) volume := by
  rw [← integrable_nnrealUnitsHaar_iff]
  have hemb : MeasurableEmbedding M.kerProdEquiv.symm :=
    M.kerProdMeasurableEquiv.symm.measurableEmbedding
  have hcomp : Integrable (fun p : M.normOneSubgroup × ℝ≥0ˣ ↦ f (M.kerProdEquiv.symm p))
      (μ₁.prod nnrealUnitsHaar) :=
    ((M.measurePreserving_kerProdEquiv_symm μ₁).integrable_comp_emb hemb).2 hf
  refine hcomp.integral_prod_right.congr (.of_forall fun t ↦ ?_)
  dsimp only
  rw [M.radialSliceIntegral_coe μ₁ f t]
  refine integral_congr_ae (.of_forall fun g₀ ↦ ?_)
  dsimp only
  rw [kerProdEquiv_symm_apply, mul_comm]

/-- Exact three-term radial splitting (9.3.3.16)–(9.3.3.20): if `ρ : G → ℂ` vanishes outside
`Λ⁻¹ ≤ |g|_G ≤ Λ` and equals `1` on `Λ⁻¹ + ε ≤ |g|_G ≤ Λ - ε` (with `Λ > 1`, `0 ≤ ε`,
`Λ⁻¹ + ε ≤ Λ - ε`), then
`∫ g, c * ρ g ∂μ_G = c * (lower shell + core + upper shell)` where the core integral evaluates to
`log ((Λ - ε) / (Λ⁻¹ + ε)) * μ₁.real univ`. -/
theorem integral_cutoff_eq_three_terms (μ₁ : Measure M.normOneSubgroup) [IsFiniteMeasure μ₁]
    {Λ ε : ℝ} (hΛ : 1 < Λ) (hε : 0 ≤ ε) (hmid : Λ⁻¹ + ε ≤ Λ - ε)
    (c : ℂ) {ρ : G → ℂ} (hρ_int : Integrable ρ (M.productHaarMeasure μ₁))
    (hρ_supp : ∀ g, M.modulus g < Λ⁻¹ ∨ Λ < M.modulus g → ρ g = 0)
    (hρ_one : ∀ g, Λ⁻¹ + ε ≤ M.modulus g → M.modulus g ≤ Λ - ε → ρ g = 1) :
    ∫ g, c * ρ g ∂(M.productHaarMeasure μ₁) =
      c * ((∫ r in Ioc Λ⁻¹ (Λ⁻¹ + ε), r⁻¹ • M.radialSliceIntegral μ₁ ρ r) +
        ((Real.log ((Λ - ε) / (Λ⁻¹ + ε)) * μ₁.real Set.univ : ℝ) : ℂ) +
        (∫ r in Ioc (Λ - ε) Λ, r⁻¹ • M.radialSliceIntegral μ₁ ρ r)) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  have hinv_pos : 0 < Λ⁻¹ := inv_pos.2 hΛ0
  have h1 : Λ⁻¹ ≤ Λ⁻¹ + ε := le_add_of_nonneg_right hε
  have h2 : Λ - ε ≤ Λ := sub_le_self Λ hε
  have hadd_pos : 0 < Λ⁻¹ + ε := hinv_pos.trans_le h1
  have hsub_pos : 0 < Λ - ε := hadd_pos.trans_le hmid
  rw [integral_const_mul, M.integral_productHaarMeasure_eq_setIntegral_radialSlice μ₁ hρ_int]
  congr 1
  have hint := M.integrableOn_radialSlice μ₁ hρ_int
  have hsub_Icc : Icc Λ⁻¹ Λ ⊆ Ioi (0 : ℝ) := fun r hr ↦ hinv_pos.trans_le hr.1
  have hzero_out : ∀ r ∈ Ioi (0 : ℝ) \ Icc Λ⁻¹ Λ,
      r⁻¹ • M.radialSliceIntegral μ₁ ρ r = 0 := by
    intro r ⟨hr, hnot⟩
    have hr_pos : 0 < r := mem_Ioi.1 hr
    have hcases : r < Λ⁻¹ ∨ Λ < r := by
      simp only [mem_Icc, not_and_or, not_le] at hnot
      exact hnot
    rw [M.radialSliceIntegral_of_pos μ₁ ρ hr_pos]
    have hfn : (fun g₀ : M.normOneSubgroup ↦
        ρ (M.sectionHom (nnrealUnitsOfPos hr_pos) * (g₀ : G))) = 0 := by
      ext g₀
      apply hρ_supp
      rw [modulus_mul, modulus_sectionHom, coe_nnrealUnitsOfPos,
        show M.modulus (g₀ : G) = 1 by simp [modulus_def, M.mem_normOneSubgroup_iff.1 g₀.2],
        mul_one]
      exact hcases
    simp [hfn]
  have hrestrict_Icc :
      ∫ r in Ioi (0 : ℝ), r⁻¹ • M.radialSliceIntegral μ₁ ρ r =
        ∫ r in Icc Λ⁻¹ Λ, r⁻¹ • M.radialSliceIntegral μ₁ ρ r := by
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    by_cases hr1 : r ∈ Icc Λ⁻¹ Λ
    · rw [Set.indicator_of_mem hr1, Set.indicator_of_mem (hsub_Icc hr1)]
    · rw [Set.indicator_of_notMem hr1]
      by_cases hr2 : r ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hr2, hzero_out r ⟨hr2, hr1⟩]
      · rw [Set.indicator_of_notMem hr2]
  rw [hrestrict_Icc, integral_Icc_eq_integral_Ioc]
  have hIoc_sub1 : Ioc Λ⁻¹ (Λ⁻¹ + ε) ⊆ Ioi (0 : ℝ) := fun r hr ↦ hinv_pos.trans hr.1
  have hIoc_sub2 : Ioc (Λ⁻¹ + ε) (Λ - ε) ⊆ Ioi (0 : ℝ) := fun r hr ↦ hadd_pos.trans hr.1
  have hIoc_sub3 : Ioc (Λ - ε) Λ ⊆ Ioi (0 : ℝ) := fun r hr ↦ hsub_pos.trans hr.1
  have hIoc_12 : Ioc Λ⁻¹ (Λ - ε) = Ioc Λ⁻¹ (Λ⁻¹ + ε) ∪ Ioc (Λ⁻¹ + ε) (Λ - ε) :=
    (Ioc_union_Ioc_eq_Ioc h1 hmid).symm
  have hIoc_123 : Ioc Λ⁻¹ Λ = Ioc Λ⁻¹ (Λ - ε) ∪ Ioc (Λ - ε) Λ :=
    (Ioc_union_Ioc_eq_Ioc (h1.trans hmid) h2).symm
  rw [hIoc_123, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hint.mono_set (fun r hr ↦ hinv_pos.trans hr.1)) (hint.mono_set hIoc_sub3),
    hIoc_12, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hint.mono_set hIoc_sub1) (hint.mono_set hIoc_sub2)]
  congr 1; congr 1
  have hcore_eq : EqOn (fun r : ℝ ↦ r⁻¹ • M.radialSliceIntegral μ₁ ρ r)
      (fun r : ℝ ↦ ((r⁻¹ * μ₁.real Set.univ : ℝ) : ℂ)) (Ioc (Λ⁻¹ + ε) (Λ - ε)) := by
    intro r hr
    have hr_pos : 0 < r := hadd_pos.trans hr.1
    dsimp only
    rw [M.radialSliceIntegral_of_pos μ₁ ρ hr_pos]
    have hfn : (fun g₀ : M.normOneSubgroup ↦
        ρ (M.sectionHom (nnrealUnitsOfPos hr_pos) * (g₀ : G))) = fun _ ↦ (1 : ℂ) := by
      ext g₀
      refine hρ_one _ ?_ ?_ <;>
        rw [modulus_mul, modulus_sectionHom, coe_nnrealUnitsOfPos,
          show M.modulus (g₀ : G) = 1 by simp [modulus_def, M.mem_normOneSubgroup_iff.1 g₀.2],
          mul_one]
      · exact hr.1.le
      · exact hr.2
    rw [hfn, integral_const, Complex.real_smul, Complex.real_smul, mul_one]
    push_cast
    rfl
  rw [setIntegral_congr_fun measurableSet_Ioc hcore_eq,
    ← intervalIntegral.integral_of_le hmid]
  have hcast : (∫ r in (Λ⁻¹ + ε)..(Λ - ε), ((r⁻¹ * μ₁.real Set.univ : ℝ) : ℂ)) =
      (((∫ r in (Λ⁻¹ + ε)..(Λ - ε), r⁻¹ * μ₁.real Set.univ) : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hcast, intervalIntegral.integral_mul_const, integral_inv_of_pos hadd_pos hsub_pos]

omit [BorelSpace G] in
/-- Quantitative upper bound (9.3.3.21) on the sum of the two boundary-shell integrals when
`‖ρ g‖ ≤ 1` everywhere:
`‖c * lower_shell + c * upper_shell‖ ≤ ‖c‖ * μ₁.real univ * (log((Λ⁻¹ + ε)/Λ⁻¹) + log(Λ/(Λ - ε)))`.
-/
theorem norm_cutoff_shell_integrals_le (μ₁ : Measure M.normOneSubgroup) [IsFiniteMeasure μ₁]
    {Λ ε : ℝ} (hΛ : 1 < Λ) (hε : 0 ≤ ε) (hmid : Λ⁻¹ + ε ≤ Λ - ε)
    (c : ℂ) {ρ : G → ℂ} (hρ_bound : ∀ g, ‖ρ g‖ ≤ 1) :
    ‖c * (∫ r in Ioc Λ⁻¹ (Λ⁻¹ + ε), r⁻¹ • M.radialSliceIntegral μ₁ ρ r) +
      c * (∫ r in Ioc (Λ - ε) Λ, r⁻¹ • M.radialSliceIntegral μ₁ ρ r)‖ ≤
      ‖c‖ * μ₁.real Set.univ *
        (Real.log ((Λ⁻¹ + ε) / Λ⁻¹) + Real.log (Λ / (Λ - ε))) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  have hinv_pos : 0 < Λ⁻¹ := inv_pos.2 hΛ0
  have h1 : Λ⁻¹ ≤ Λ⁻¹ + ε := le_add_of_nonneg_right hε
  have h2 : Λ - ε ≤ Λ := sub_le_self Λ hε
  have hadd_pos : 0 < Λ⁻¹ + ε := hinv_pos.trans_le h1
  have hsub_pos : 0 < Λ - ε := hadd_pos.trans_le hmid
  have hslice_bound (r : ℝ) : ‖M.radialSliceIntegral μ₁ ρ r‖ ≤ μ₁.real Set.univ := by
    by_cases hr : 0 < r
    · rw [M.radialSliceIntegral_of_pos μ₁ ρ hr]
      have hle := norm_integral_le_of_norm_le_const (μ := μ₁)
        (f := fun g₀ : M.normOneSubgroup ↦ ρ (M.sectionHom (nnrealUnitsOfPos hr) * (g₀ : G)))
        (C := (1 : ℝ)) (.of_forall fun g₀ ↦ hρ_bound _)
      simpa using hle
    · simp [radialSliceIntegral, hr, measureReal_nonneg]
  have hshell_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      ‖∫ r in Ioc a b, r⁻¹ • M.radialSliceIntegral μ₁ ρ r‖ ≤
        μ₁.real Set.univ * Real.log (b / a) := by
    have hint_inv : IntegrableOn (fun r : ℝ ↦ r⁻¹ * μ₁.real Set.univ) (Ioc a b) volume := by
      have hcont : ContinuousOn (fun r : ℝ ↦ r⁻¹ * μ₁.real Set.univ) (Icc a b) :=
        (continuousOn_id.inv₀ fun r (hr : r ∈ Icc a b) ↦ (ha.trans_le hr.1).ne').mul
          continuousOn_const
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnorm_le := norm_integral_le_of_norm_le
      (μ := volume.restrict (Ioc a b))
      (f := fun r : ℝ ↦ r⁻¹ • M.radialSliceIntegral μ₁ ρ r) hint_inv
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ by
        have hr_pos : 0 < r := ha.trans hr.1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr_pos)]
        exact mul_le_mul_of_nonneg_left (hslice_bound r) (inv_pos.2 hr_pos).le)
    refine hnorm_le.trans_eq ?_
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_mul_const,
      integral_inv_of_pos ha (ha.trans_le hab), mul_comm]
  have hb1 := hshell_bound hinv_pos h1
  have hb2 := hshell_bound hsub_pos h2
  calc
    ‖c * (∫ r in Ioc Λ⁻¹ (Λ⁻¹ + ε), r⁻¹ • M.radialSliceIntegral μ₁ ρ r) +
        c * (∫ r in Ioc (Λ - ε) Λ, r⁻¹ • M.radialSliceIntegral μ₁ ρ r)‖
      ≤ ‖c * (∫ r in Ioc Λ⁻¹ (Λ⁻¹ + ε), r⁻¹ • M.radialSliceIntegral μ₁ ρ r)‖ +
          ‖c * (∫ r in Ioc (Λ - ε) Λ, r⁻¹ • M.radialSliceIntegral μ₁ ρ r)‖ :=
        norm_add_le _ _
    _ = ‖c‖ * ‖∫ r in Ioc Λ⁻¹ (Λ⁻¹ + ε), r⁻¹ • M.radialSliceIntegral μ₁ ρ r‖ +
          ‖c‖ * ‖∫ r in Ioc (Λ - ε) Λ, r⁻¹ • M.radialSliceIntegral μ₁ ρ r‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ ‖c‖ * (μ₁.real Set.univ * Real.log ((Λ⁻¹ + ε) / Λ⁻¹)) +
          ‖c‖ * (μ₁.real Set.univ * Real.log (Λ / (Λ - ε))) :=
        add_le_add (mul_le_mul_of_nonneg_left hb1 (norm_nonneg c))
          (mul_le_mul_of_nonneg_left hb2 (norm_nonneg c))
    _ = ‖c‖ * μ₁.real Set.univ *
          (Real.log ((Λ⁻¹ + ε) / Λ⁻¹) + Real.log (Λ / (Λ - ε))) := by ring

/-- **Main diagonal-integral asymptotic (9.3.3.9) & (9.3.3.23)**:
for a family of integrable cut-off functions `ρ Λ : G → ℂ` satisfying `‖ρ Λ g‖ ≤ 1`,
`ρ Λ g = 0` outside `|g|_G ∈ [Λ⁻¹, Λ]`, and `ρ Λ g = 1` on `|g|_G ∈ [Λ⁻¹ + ε Λ, Λ - ε Λ]`
with `0 ≤ ε Λ` and `ε Λ * Λ → 0` as `Λ → +∞`,
`∫ g, c * ρ Λ g ∂μ_G - 2 * c * μ₁.real univ * log Λ → 0` as `Λ → +∞`. -/
theorem tendsto_cutoff_integral_sub_two_log_mul (μ₁ : Measure M.normOneSubgroup)
    [IsFiniteMeasure μ₁] {ε : ℝ → ℝ}
    (hε_nn : ∀ᶠ Λ in atTop, 0 ≤ ε Λ)
    (hε_mul : Tendsto (fun Λ : ℝ ↦ ε Λ * Λ) atTop (𝓝 0))
    (c : ℂ) (ρ : ℝ → G → ℂ)
    (hρ_int : ∀ᶠ Λ in atTop, Integrable (ρ Λ) (M.productHaarMeasure μ₁))
    (hρ_bound : ∀ᶠ Λ in atTop, ∀ g, ‖ρ Λ g‖ ≤ 1)
    (hρ_supp : ∀ᶠ Λ in atTop, ∀ g, M.modulus g < Λ⁻¹ ∨ Λ < M.modulus g → ρ Λ g = 0)
    (hρ_one : ∀ᶠ Λ in atTop, ∀ g, Λ⁻¹ + ε Λ ≤ M.modulus g → M.modulus g ≤ Λ - ε Λ → ρ Λ g = 1) :
    Tendsto
      (fun Λ : ℝ ↦
        (∫ g, c * ρ Λ g ∂(M.productHaarMeasure μ₁)) -
          c * ((2 * Real.log Λ * μ₁.real Set.univ : ℝ) : ℂ))
      atTop (𝓝 0) := by
  have hshell_lim := tendsto_cutoff_log_shell_error hε_nn hε_mul
  have hcore_lim := tendsto_cutoff_log_core_sub_two_log hε_nn hε_mul
  have hbound_lim : Tendsto
      (fun Λ : ℝ ↦ ‖c‖ * μ₁.real Set.univ *
        (Real.log ((Λ⁻¹ + ε Λ) / Λ⁻¹) + Real.log (Λ / (Λ - ε Λ))) +
        ‖c‖ * μ₁.real Set.univ * |Real.log ((Λ - ε Λ) / (Λ⁻¹ + ε Λ)) - 2 * Real.log Λ|)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun Λ : ℝ ↦ ‖c‖ * μ₁.real Set.univ *
        (Real.log ((Λ⁻¹ + ε Λ) / Λ⁻¹) + Real.log (Λ / (Λ - ε Λ)))) atTop (𝓝 0) := by
      simpa using hshell_lim.const_mul (‖c‖ * μ₁.real Set.univ)
    have h2 : Tendsto (fun Λ : ℝ ↦ ‖c‖ * μ₁.real Set.univ *
        |Real.log ((Λ - ε Λ) / (Λ⁻¹ + ε Λ)) - 2 * Real.log Λ|) atTop (𝓝 0) := by
      simpa using hcore_lim.abs.const_mul (‖c‖ * μ₁.real Set.univ)
    simpa using h1.add h2
  refine squeeze_zero_norm' ?_ hbound_lim
  filter_upwards [eventually_gt_atTop (2 : ℝ), hε_nn,
    hε_mul.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    hρ_int, hρ_bound, hρ_supp, hρ_one] with Λ hΛ2 hε0 hεΛ hint hbd hsupp hone
  have hΛ1 : 1 < Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hε_lt : ε Λ < 1 / 4 := by
    have h1 : ε Λ * Λ < 1 / 2 := mem_Iio.1 hεΛ
    nlinarith
  have hinv_lt : Λ⁻¹ < 1 / 2 := by
    rw [inv_lt_iff_one_lt_mul₀ hΛ0]; linarith
  have hmid : Λ⁻¹ + ε Λ ≤ Λ - ε Λ := by linarith
  rw [M.integral_cutoff_eq_three_terms μ₁ hΛ1 hε0 hmid c hint hsupp hone]
  set S₁ := ∫ r in Ioc Λ⁻¹ (Λ⁻¹ + ε Λ), r⁻¹ • M.radialSliceIntegral μ₁ (ρ Λ) r
  set S₂ := ∫ r in Ioc (Λ - ε Λ) Λ, r⁻¹ • M.radialSliceIntegral μ₁ (ρ Λ) r
  have hrew :
      c * (S₁ + ((Real.log ((Λ - ε Λ) / (Λ⁻¹ + ε Λ)) * μ₁.real Set.univ : ℝ) : ℂ) + S₂) -
          c * ((2 * Real.log Λ * μ₁.real Set.univ : ℝ) : ℂ) =
        (c * S₁ + c * S₂) +
          c * (((Real.log ((Λ - ε Λ) / (Λ⁻¹ + ε Λ)) - 2 * Real.log Λ) *
            μ₁.real Set.univ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hrew]
  refine (norm_add_le _ _).trans (add_le_add
    (M.norm_cutoff_shell_integrals_le μ₁ hΛ1 hε0 hmid c hbd) ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
  linarith [le_refl (‖c‖ * μ₁.real Set.univ *
    |Real.log ((Λ - ε Λ) / (Λ⁻¹ + ε Λ)) - 2 * Real.log Λ|)]

end ModulatedLCA

end CutoffAsymptotics

end MeasureTheory
