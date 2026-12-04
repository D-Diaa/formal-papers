/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Units

/-!
# ℝ>0-Modulated Locally Compact Abelian Groups

An $\mathbb{R}_{>0}$-modulated locally compact abelian group (`HarmonicAnalysis.ModulatedGroup`)
consists of a locally compact Hausdorff commutative topological group $G$ equipped with a
continuous, proper, surjective group homomorphism $\mathrm{mod} \colon G \to \mathbb{R}_{>0}$
(implemented using `ℝ≥0ˣ`, the canonical positive-real multiplicative group used by TauCeti's
idelic norm `TauCeti.GlobalNumberFields.ideleClassNorm`) together with a continuous homomorphic
section $\tau \colon \mathbb{R}_{>0} \to G$.

The kernel $G^1 = \ker(\mathrm{mod})$ is a compact Hausdorff commutative topological group, the
section $\tau$ induces a canonical topological group splitting
$G \simeq G^1 \times \mathbb{R}_{>0} \simeq G^1 \times \mathrm{Multiplicative}\,\mathbb{R}$,
and pushing forward the product of the normalized Haar probability measure on $G^1$ with Lebesgue
measure on $\mathbb{R}$ defines the canonical Haar measure $\mu_G$ on $G$ (matching the Haar
normalization giving $G^1$ volume $1$ and $\mathbb{R}_{>0}$ measure $\mathrm{d}t/t$).

## Main declarations

* `HarmonicAnalysis.posRealMulEquivReal`: canonical topological group isomorphism
  `ℝ≥0ˣ ≃ₜ* Multiplicative ℝ` via `Real.log` and `Real.exp`.
* `HarmonicAnalysis.ModulatedGroup`: structure bundling the module homomorphism
  `moduleHom : G →ₜ* ℝ≥0ˣ`, its properness and surjectivity, and a continuous section
  `sectionHom : ℝ≥0ˣ →ₜ* G`.
* `HarmonicAnalysis.ModulatedGroup.logMod`: the real logarithm $\log |g|_G \in \mathbb{R}$ of the
  module.
* `HarmonicAnalysis.ModulatedGroup.kerOne`: the compact kernel $G^1 = \ker(|\cdot|_G)$.
* `HarmonicAnalysis.ModulatedGroup.splitEquiv`, `HarmonicAnalysis.ModulatedGroup.splitRealEquiv`:
  topological group splittings $G \simeq G^1 \times \mathbb{R}_{>0}$ and
  $G \simeq G^1 \times \mathrm{Multiplicative}\,\mathbb{R}$.
* `HarmonicAnalysis.ModulatedGroup.canonicalHaar`: the canonical Haar measure on $G$, proven to
  be `IsHaarMeasure`, `IsMulRightInvariant`, and `SigmaFinite` (under
  `SecondCountableTopology G`).
* `HarmonicAnalysis.ModulatedGroup.measurePreserving_splitRealHomeo`,
  `HarmonicAnalysis.ModulatedGroup.integral_canonicalHaar_eq_prod`,
  `HarmonicAnalysis.ModulatedGroup.integrable_comp_logMod_iff`: change-of-variables and
  disintegration identities against `canonicalHaar`.
* `HarmonicAnalysis.ModulatedGroup.ofPosReal`, `HarmonicAnalysis.ModulatedGroup.ofCompactProd`,
  `HarmonicAnalysis.ModulatedGroup.ofIdeleClassGroup`: canonical non-degenerate instances on
  $\mathbb{R}_{>0}$, $K \times \mathbb{R}_{>0}$, and the idele class group $C_K$ of any number
  field $K$.

## Source correspondence

Foundational infrastructure for modulated LCA groups, matching the module, section, kernel, and
canonical Haar measure conventions of Chapter 9 (Section 9.1).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HarmonicAnalysis

/-! ### Topological group isomorphism `ℝ≥0ˣ ≃ₜ* Multiplicative ℝ` -/

section PosRealEquiv

/-- The real value of a positive real unit `t : ℝ≥0ˣ` is strictly positive. -/
private theorem posReal_coe_pos (t : ℝ≥0ˣ) : (0 : ℝ) < ((t : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr t.ne_zero.bot_lt

/-- The real value of a positive real unit `t : ℝ≥0ˣ` is nonzero. -/
private theorem posReal_coe_ne_zero (t : ℝ≥0ˣ) : ((t : ℝ≥0) : ℝ) ≠ 0 :=
  (posReal_coe_pos t).ne'

/-- Coercing `t : ℝ≥0ˣ` to `ℝ` is continuous. -/
@[fun_prop]
theorem continuous_posReal_coe : Continuous (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
  NNReal.continuous_coe.comp Units.continuous_val

/-- `⟨Real.exp x, _⟩ : ℝ≥0` is nonzero. -/
theorem nnreal_exp_ne_zero (x : ℝ) :
    (⟨Real.exp x, (Real.exp_pos x).le⟩ : ℝ≥0) ≠ 0 := by
  intro h
  exact (Real.exp_pos x).ne' (congrArg NNReal.toReal h)

/-- The positive real unit `Real.exp x` as an element of `ℝ≥0ˣ`. -/
def expPosReal (x : ℝ) : ℝ≥0ˣ :=
  Units.mk0 ⟨Real.exp x, (Real.exp_pos x).le⟩ (nnreal_exp_ne_zero x)

/-- Definitional unfolding of `expPosReal`. -/
theorem expPosReal_def (x : ℝ) :
    expPosReal x = Units.mk0 ⟨Real.exp x, (Real.exp_pos x).le⟩ (nnreal_exp_ne_zero x) := rfl

@[simp, grind =]
theorem coe_expPosReal (x : ℝ) : ((expPosReal x : ℝ≥0) : ℝ) = Real.exp x := rfl

@[simp, grind =]
theorem expPosReal_zero : expPosReal 0 = 1 := by
  apply Units.ext
  apply NNReal.eq
  simp [coe_expPosReal]

@[simp, grind =]
theorem expPosReal_add (x y : ℝ) : expPosReal (x + y) = expPosReal x * expPosReal y := by
  apply Units.ext
  apply NNReal.eq
  simp [coe_expPosReal, Real.exp_add]

@[simp, grind =]
theorem expPosReal_neg (x : ℝ) : expPosReal (-x) = (expPosReal x)⁻¹ := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_expPosReal, Units.val_inv_eq_inv_val, NNReal.coe_inv, coe_expPosReal, Real.exp_neg]

@[simp, grind =]
theorem expPosReal_log (t : ℝ≥0ˣ) : expPosReal (Real.log ((t : ℝ≥0) : ℝ)) = t := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_expPosReal]
  exact Real.exp_log (posReal_coe_pos t)

/-- `Real.log (expPosReal x) = x`. -/
theorem log_coe_expPosReal (x : ℝ) : Real.log ((expPosReal x : ℝ≥0) : ℝ) = x := by
  rw [coe_expPosReal, Real.log_exp]

/-- `expPosReal` is continuous into `ℝ≥0ˣ`. -/
@[fun_prop]
theorem continuous_expPosReal : Continuous expPosReal := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact Continuous.subtype_mk Real.continuous_exp _
  · have h : (fun x : ℝ ↦ ((((expPosReal x)⁻¹ : ℝ≥0ˣ) : ℝ≥0))) =
        fun x ↦ (expPosReal (-x) : ℝ≥0) := by
      funext x
      rw [← expPosReal_neg]
    change Continuous (fun x : ℝ ↦ ((((expPosReal x)⁻¹ : ℝ≥0ˣ) : ℝ≥0)))
    rw [h]
    exact Continuous.subtype_mk (Real.continuous_exp.comp continuous_neg) _

/-- `t ↦ Real.log (t : ℝ)` is continuous on `ℝ≥0ˣ`. -/
@[fun_prop]
theorem continuous_log_posReal : Continuous (fun t : ℝ≥0ˣ ↦ Real.log ((t : ℝ≥0) : ℝ)) :=
  continuous_posReal_coe.log posReal_coe_ne_zero

/-- Canonical topological group isomorphism `ℝ≥0ˣ ≃ₜ* Multiplicative ℝ` sending `t ↦ ofAdd (log t)`
with inverse `ofAdd x ↦ expPosReal x`. -/
def posRealMulEquivReal : ℝ≥0ˣ ≃ₜ* Multiplicative ℝ where
  toFun t := Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ))
  invFun x := expPosReal (Multiplicative.toAdd x)
  left_inv t := by simp
  right_inv x := by simp
  map_mul' t₁ t₂ := by
    change Multiplicative.ofAdd (Real.log (((t₁ : ℝ≥0) : ℝ) * ((t₂ : ℝ≥0) : ℝ))) =
      Multiplicative.ofAdd (Real.log ((t₁ : ℝ≥0) : ℝ) + Real.log ((t₂ : ℝ≥0) : ℝ))
    rw [Real.log_mul (posReal_coe_ne_zero t₁) (posReal_coe_ne_zero t₂)]
  continuous_toFun := continuous_log_posReal
  continuous_invFun := continuous_expPosReal

@[simp, grind =]
theorem posRealMulEquivReal_apply (t : ℝ≥0ˣ) :
    posRealMulEquivReal t = Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ)) := rfl

@[simp, grind =]
theorem posRealMulEquivReal_symm_apply (x : Multiplicative ℝ) :
    posRealMulEquivReal.symm x = expPosReal (Multiplicative.toAdd x) := rfl

/-- `ℝ≥0ˣ` is a locally compact, second-countable topological group. -/
instance instLocallyCompactSpacePosReal : LocallyCompactSpace ℝ≥0ˣ :=
  posRealMulEquivReal.toHomeomorph.isClosedEmbedding.locallyCompactSpace

instance instSecondCountableTopologyPosReal : SecondCountableTopology ℝ≥0ˣ :=
  posRealMulEquivReal.toHomeomorph.secondCountableTopology

/-- `ℝ≥0ˣ` has a Borel σ-algebra (the units topology is induced by `Units.val : ℝ≥0ˣ → ℝ≥0`,
because inversion on `ℝ≥0` is continuous away from `0`). -/
instance instBorelSpacePosReal : BorelSpace ℝ≥0ˣ := by
  have hind : Topology.IsInducing (Units.val : ℝ≥0ˣ → ℝ≥0) := by
    rw [Topology.isInducing_iff_nhds]
    intro t
    refine le_antisymm Units.continuous_val.continuousAt.tendsto.le_comap ?_
    have hcont : ContinuousAt (fun r : ℝ≥0 ↦ expPosReal (Real.log (r : ℝ))) (t : ℝ≥0) :=
      continuous_expPosReal.continuousAt.comp
        ((Real.continuousAt_log (posReal_coe_ne_zero t)).comp NNReal.continuous_coe.continuousAt)
    have hle : Filter.comap (Units.val : ℝ≥0ˣ → ℝ≥0) (𝓝 (t : ℝ≥0)) ≤
        Filter.comap (fun u : ℝ≥0ˣ ↦ expPosReal (Real.log ((u : ℝ≥0) : ℝ))) (𝓝 t) := by
      have h1 : Filter.comap (fun r : ℝ≥0 ↦ expPosReal (Real.log (r : ℝ)))
          (𝓝 (expPosReal (Real.log ((t : ℝ≥0) : ℝ)))) ≥ 𝓝 (t : ℝ≥0) :=
        hcont.tendsto.le_comap
      rw [expPosReal_log] at h1
      calc Filter.comap (Units.val : ℝ≥0ˣ → ℝ≥0) (𝓝 (t : ℝ≥0))
          ≤ Filter.comap (Units.val : ℝ≥0ˣ → ℝ≥0)
              (Filter.comap (fun r : ℝ≥0 ↦ expPosReal (Real.log (r : ℝ))) (𝓝 t)) :=
            Filter.comap_mono h1
        _ = Filter.comap (fun u : ℝ≥0ˣ ↦ expPosReal (Real.log ((u : ℝ≥0) : ℝ))) (𝓝 t) :=
            Filter.comap_comap
    have hid : (fun u : ℝ≥0ˣ ↦ expPosReal (Real.log ((u : ℝ≥0) : ℝ))) = id := by
      funext u; exact expPosReal_log u
    rw [hid, Filter.comap_id] at hle
    exact hle
  constructor
  change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace ℝ≥0) = borel ℝ≥0ˣ
  rw [BorelSpace.measurable_eq (α := ℝ≥0), ← borel_comap, ← hind.eq_induced]

/-- Canonical Haar measure on `ℝ≥0ˣ` obtained as the pushforward of Lebesgue measure on `ℝ`
under `expPosReal`. Under `ℝ≥0ˣ → ℝ`, this corresponds to `dt / t` (`TauCeti.multHaar`). -/
def posRealHaar : Measure ℝ≥0ˣ :=
  (volume : Measure ℝ).map expPosReal

/-- Definitional unfolding of `posRealHaar`. -/
theorem posRealHaar_def : posRealHaar = (volume : Measure ℝ).map expPosReal := rfl

/-- `expPosReal` is measure-preserving from `(ℝ, volume)` to `(ℝ≥0ˣ, posRealHaar)`. -/
theorem measurePreserving_expPosReal :
    MeasurePreserving expPosReal (volume : Measure ℝ) posRealHaar :=
  ⟨continuous_expPosReal.measurable, rfl⟩

/-- `t ↦ Real.log (t : ℝ)` is measure-preserving from `(ℝ≥0ˣ, posRealHaar)` to `(ℝ, volume)`. -/
theorem measurePreserving_log_posReal :
    MeasurePreserving (fun t : ℝ≥0ˣ ↦ Real.log ((t : ℝ≥0) : ℝ)) posRealHaar (volume : Measure ℝ) :=
  ⟨continuous_log_posReal.measurable, by
    rw [posRealHaar_def, Measure.map_map continuous_log_posReal.measurable
      continuous_expPosReal.measurable]
    have hcomp : (fun t : ℝ≥0ˣ ↦ Real.log ((t : ℝ≥0) : ℝ)) ∘ expPosReal = id := by
      funext x; simp
    rw [hcomp, Measure.map_id]⟩

/-- Pushing `posRealHaar` into `ℝ` via coercion produces `TauCeti.multHaar` (`dt / t`). -/
theorem map_coe_posRealHaar :
    posRealHaar.map (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) = TauCeti.multHaar := by
  rw [posRealHaar_def, Measure.map_map continuous_posReal_coe.measurable
    continuous_expPosReal.measurable, ← TauCeti.map_volume_exp]
  rfl

/-- `posRealHaar` is a Haar measure on `ℝ≥0ˣ`. -/
instance isHaarMeasure_posRealHaar : posRealHaar.IsHaarMeasure := by
  let ν : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  have _ : ν.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)
  have heq : posRealHaar = ν.map posRealMulEquivReal.symm := by
    rw [posRealHaar_def]; rfl
  rw [heq]
  exact posRealMulEquivReal.symm.isHaarMeasure_map ν

/-- `posRealHaar` is σ-finite. -/
instance sigmaFinite_posRealHaar : SigmaFinite posRealHaar := by
  infer_instance

end PosRealEquiv

/-! ### `ℝ>0`-modulated locally compact abelian groups -/

/-- An $\mathbb{R}_{>0}$-modulated locally compact abelian group structure on a commutative
topological group `G`: a continuous, proper, surjective homomorphism `moduleHom : G →ₜ* ℝ≥0ˣ`
together with a continuous homomorphic section `sectionHom : ℝ≥0ˣ →ₜ* G`. -/
@[ext]
structure ModulatedGroup (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] where
  /-- The continuous module homomorphism `|·|_G : G →ₜ* ℝ≥0ˣ`. -/
  moduleHom : G →ₜ* ℝ≥0ˣ
  /-- Properness of the module homomorphism (equivalently, compactness of the kernel `G¹`). -/
  isProperMap_moduleHom : IsProperMap moduleHom
  /-- Surjectivity of the module homomorphism onto `ℝ≥0ˣ`. -/
  surjective_moduleHom : Function.Surjective moduleHom
  /-- A chosen continuous homomorphic section `τ : ℝ≥0ˣ →ₜ* G` of `moduleHom`. -/
  sectionHom : ℝ≥0ˣ →ₜ* G
  /-- Right-inverse property `|τ(t)|_G = t`. -/
  moduleHom_sectionHom : ∀ t : ℝ≥0ˣ, moduleHom (sectionHom t) = t

namespace ModulatedGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

section Basic

variable (M : ModulatedGroup G)

/-- The positive real module value `|g|_G ∈ ℝ` (`> 0`). -/
def modVal (g : G) : ℝ :=
  ((M.moduleHom g : ℝ≥0) : ℝ)

/-- Definitional unfolding of `modVal`. -/
theorem modVal_def (g : G) : M.modVal g = ((M.moduleHom g : ℝ≥0) : ℝ) := rfl

/-- The module value `|g|_G` is strictly positive for all `g : G`. -/
theorem modVal_pos (g : G) : 0 < M.modVal g :=
  posReal_coe_pos (M.moduleHom g)

/-- The module value `|g|_G` is nonzero for all `g : G`. -/
theorem modVal_ne_zero (g : G) : M.modVal g ≠ 0 :=
  (M.modVal_pos g).ne'

/-- The module value `|g|_G` is nonnegative. -/
theorem modVal_nonneg (g : G) : 0 ≤ M.modVal g :=
  (M.modVal_pos g).le

@[simp, grind =]
theorem modVal_one : M.modVal 1 = 1 := by
  simp [modVal_def]

@[simp, grind =]
theorem modVal_mul (g h : G) : M.modVal (g * h) = M.modVal g * M.modVal h := by
  simp [modVal_def]

@[simp, grind =]
theorem modVal_inv (g : G) : M.modVal g⁻¹ = (M.modVal g)⁻¹ := by
  simp [modVal_def]

@[simp, grind =]
theorem modVal_sectionHom (t : ℝ≥0ˣ) : M.modVal (M.sectionHom t) = ((t : ℝ≥0) : ℝ) := by
  simp [modVal_def, M.moduleHom_sectionHom]

@[fun_prop]
theorem continuous_modVal : Continuous M.modVal :=
  continuous_posReal_coe.comp M.moduleHom.continuous

/-- The logarithmic module `log |g|_G : G → ℝ`. -/
def logMod (g : G) : ℝ :=
  Real.log (M.modVal g)

/-- Definitional unfolding of `logMod`. -/
theorem logMod_def (g : G) : M.logMod g = Real.log (M.modVal g) := rfl

@[simp, grind =]
theorem logMod_one : M.logMod 1 = 0 := by
  simp [logMod_def]

@[simp, grind =]
theorem logMod_mul (g h : G) : M.logMod (g * h) = M.logMod g + M.logMod h := by
  rw [logMod_def, modVal_mul, Real.log_mul (M.modVal_ne_zero g) (M.modVal_ne_zero h)]
  rfl

@[simp, grind =]
theorem logMod_inv (g : G) : M.logMod g⁻¹ = -M.logMod g := by
  rw [logMod_def, modVal_inv, Real.log_inv]
  rfl

@[simp, grind =]
theorem logMod_sectionHom (t : ℝ≥0ˣ) : M.logMod (M.sectionHom t) = Real.log ((t : ℝ≥0) : ℝ) := by
  simp [logMod_def]

/-- `logMod (sectionHom (expPosReal x)) = x`. -/
theorem logMod_sectionHom_expPosReal (x : ℝ) : M.logMod (M.sectionHom (expPosReal x)) = x := by
  simp [logMod_def]

@[fun_prop]
theorem continuous_logMod : Continuous M.logMod :=
  M.continuous_modVal.log M.modVal_ne_zero

/-- The real exponential section `x ↦ τ(exp x)` from `ℝ` to `G`. -/
def expSection (x : ℝ) : G :=
  M.sectionHom (expPosReal x)

/-- Definitional unfolding of `expSection`. -/
theorem expSection_def (x : ℝ) : M.expSection x = M.sectionHom (expPosReal x) := rfl

@[simp, grind =]
theorem expSection_zero : M.expSection 0 = 1 := by
  simp [expSection_def]

@[simp, grind =]
theorem expSection_add (x y : ℝ) : M.expSection (x + y) = M.expSection x * M.expSection y := by
  simp [expSection_def, map_mul]

@[simp, grind =]
theorem expSection_neg (x : ℝ) : M.expSection (-x) = (M.expSection x)⁻¹ := by
  simp [expSection_def]

@[simp, grind =]
theorem modVal_expSection (x : ℝ) : M.modVal (M.expSection x) = Real.exp x := by
  simp [expSection_def]

@[simp, grind =]
theorem logMod_expSection (x : ℝ) : M.logMod (M.expSection x) = x := by
  simp [expSection_def]

@[fun_prop]
theorem continuous_expSection : Continuous M.expSection :=
  M.sectionHom.continuous.comp continuous_expPosReal

/-- The kernel subgroup `G¹ = ker(|·|_G)` of elements of module `1`. -/
def kerOne : Subgroup G :=
  M.moduleHom.toMonoidHom.ker

/-- Definitional unfolding of `kerOne`. -/
theorem kerOne_def : M.kerOne = M.moduleHom.toMonoidHom.ker := rfl

@[simp, grind =]
theorem mem_kerOne_iff {g : G} : g ∈ M.kerOne ↔ M.moduleHom g = 1 :=
  MonoidHom.mem_ker

theorem mem_kerOne_iff_modVal {g : G} : g ∈ M.kerOne ↔ M.modVal g = 1 := by
  rw [mem_kerOne_iff, modVal_def]
  constructor
  · intro h; simp [h]
  · intro h
    apply Units.ext
    apply NNReal.eq
    exact h

theorem mem_kerOne_iff_logMod {g : G} : g ∈ M.kerOne ↔ M.logMod g = 0 := by
  rw [mem_kerOne_iff_modVal, logMod_def, Real.log_eq_zero]
  constructor
  · intro h; exact Or.inr (Or.inl h)
  · rintro (h | h | h)
    · exact absurd h (M.modVal_ne_zero g)
    · exact h
    · linarith [M.modVal_pos g]

/-- The kernel `G¹` is a closed subgroup of `G`. -/
theorem isClosed_kerOne : IsClosed (M.kerOne : Set G) :=
  isClosed_singleton.preimage M.moduleHom.continuous

/-- The kernel `G¹` is compact, being the fiber over `1` of the proper map `moduleHom`. -/
theorem isCompact_kerOne : IsCompact (M.kerOne : Set G) := by
  have hset : (M.kerOne : Set G) = M.moduleHom ⁻¹' ({1} : Set ℝ≥0ˣ) := by
    ext g; simp
  rw [hset]
  exact M.isProperMap_moduleHom.isCompact_preimage isCompact_singleton

/-- `G¹` is a compact space. -/
instance compactSpace_kerOne : CompactSpace M.kerOne :=
  isCompact_iff_compactSpace.mp M.isCompact_kerOne

/-- `G¹` is a T2 topological commutative group. -/
instance t2Space_kerOne : T2Space M.kerOne := inferInstance

/-- Right-inverse property packaged as `Function.RightInverse`. -/
theorem rightInverse_sectionHom : Function.RightInverse M.sectionHom M.moduleHom :=
  M.moduleHom_sectionHom

/-- The topological group splitting `G ≃ₜ* G¹ × ℝ≥0ˣ` induced by `sectionHom`. -/
def splitEquiv : G ≃ₜ* M.kerOne × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.moduleHom M.sectionHom
    M.rightInverse_sectionHom (fun _ ↦ M.mem_kerOne_iff)

@[simp, grind =]
theorem coe_splitEquiv_fst (g : G) :
    ((M.splitEquiv g).1 : G) = g * (M.sectionHom (M.moduleHom g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst _ _ _ _ g

@[simp, grind =]
theorem splitEquiv_snd (g : G) :
    (M.splitEquiv g).2 = M.moduleHom g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd _ _ _ _ g

@[simp, grind =]
theorem splitEquiv_symm_apply (p : M.kerOne × ℝ≥0ˣ) :
    M.splitEquiv.symm p = (p.1 : G) * M.sectionHom p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply _ _ _ _ p

/-- The topological group splitting `G ≃ₜ* G¹ × Multiplicative ℝ` induced by `sectionHom` and
`Real.log`. -/
def splitRealEquiv : G ≃ₜ* M.kerOne × Multiplicative ℝ where
  toFun g := ((M.splitEquiv g).1, Multiplicative.ofAdd (M.logMod g))
  invFun p := (p.1 : G) * M.expSection (Multiplicative.toAdd p.2)
  left_inv g := by
    change ((M.splitEquiv g).1 : G) * M.expSection (M.logMod g) = g
    rw [coe_splitEquiv_fst, expSection_def, logMod_def, modVal_def, expPosReal_log,
      inv_mul_cancel_right]
  right_inv p := by
    ext
    · change ((M.splitEquiv ((p.1 : G) * M.expSection (Multiplicative.toAdd p.2))).1 : G) =
        (p.1 : G)
      rw [coe_splitEquiv_fst, map_mul, M.mem_kerOne_iff.mp p.1.2, one_mul, expSection_def,
        M.moduleHom_sectionHom, mul_inv_cancel_right]
    · change Multiplicative.ofAdd (M.logMod ((p.1 : G) * M.expSection (Multiplicative.toAdd p.2))) =
        p.2
      rw [logMod_mul, M.mem_kerOne_iff_logMod.mp p.1.2, zero_add, logMod_expSection]
      rfl
  map_mul' g h := by
    ext
    · change ((M.splitEquiv (g * h)).1 : G) = ((M.splitEquiv g).1 : G) * ((M.splitEquiv h).1 : G)
      rw [coe_splitEquiv_fst, coe_splitEquiv_fst, coe_splitEquiv_fst, map_mul, map_mul, mul_inv]
      exact mul_mul_mul_comm g h _ _
    · change Multiplicative.ofAdd (M.logMod (g * h)) =
        Multiplicative.ofAdd (M.logMod g) * Multiplicative.ofAdd (M.logMod h)
      rw [logMod_mul, ofAdd_add]
  continuous_toFun :=
    (continuous_fst.comp M.splitEquiv.continuous).prodMk M.continuous_logMod
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_fst).mul (M.continuous_expSection.comp continuous_snd)

@[simp, grind =]
theorem coe_splitRealEquiv_fst (g : G) :
    ((M.splitRealEquiv g).1 : G) = g * (M.sectionHom (M.moduleHom g))⁻¹ :=
  M.coe_splitEquiv_fst g

@[simp, grind =]
theorem splitRealEquiv_snd (g : G) :
    (M.splitRealEquiv g).2 = Multiplicative.ofAdd (M.logMod g) := rfl

@[simp, grind =]
theorem splitRealEquiv_symm_apply (p : M.kerOne × Multiplicative ℝ) :
    M.splitRealEquiv.symm p = (p.1 : G) * M.expSection (Multiplicative.toAdd p.2) := rfl

/-- The coordinate homeomorphism `G ≃ₜ G¹ × ℝ` sending `g ↦ (g · τ(|g|)⁻¹, log |g|)`. -/
def splitRealHomeo : G ≃ₜ M.kerOne × ℝ where
  toFun g := ((M.splitEquiv g).1, M.logMod g)
  invFun p := (p.1 : G) * M.expSection p.2
  left_inv g := by
    change ((M.splitEquiv g).1 : G) * M.expSection (M.logMod g) = g
    rw [coe_splitEquiv_fst, expSection_def, logMod_def, modVal_def, expPosReal_log,
      inv_mul_cancel_right]
  right_inv p := by
    ext
    · change ((M.splitEquiv ((p.1 : G) * M.expSection p.2)).1 : G) = (p.1 : G)
      rw [coe_splitEquiv_fst, map_mul, M.mem_kerOne_iff.mp p.1.2, one_mul, expSection_def,
        M.moduleHom_sectionHom, mul_inv_cancel_right]
    · change M.logMod ((p.1 : G) * M.expSection p.2) = p.2
      rw [logMod_mul, M.mem_kerOne_iff_logMod.mp p.1.2, zero_add, logMod_expSection]
  continuous_toFun :=
    (continuous_fst.comp M.splitEquiv.continuous).prodMk M.continuous_logMod
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_fst).mul (M.continuous_expSection.comp continuous_snd)

@[simp, grind =]
theorem coe_splitRealHomeo_fst (g : G) :
    ((M.splitRealHomeo g).1 : G) = g * (M.sectionHom (M.moduleHom g))⁻¹ :=
  M.coe_splitEquiv_fst g

@[simp, grind =]
theorem splitRealHomeo_snd (g : G) :
    (M.splitRealHomeo g).2 = M.logMod g := rfl

@[simp, grind =]
theorem splitRealHomeo_symm_apply (p : M.kerOne × ℝ) :
    M.splitRealHomeo.symm p = (p.1 : G) * M.expSection p.2 := rfl

/-- Elements of `G¹` have module value `1`. -/
@[simp, grind =]
theorem modVal_coe_kerOne (k : M.kerOne) : M.modVal (k : G) = 1 :=
  M.mem_kerOne_iff_modVal.mp k.2

/-- Elements of `G¹` have logarithmic module `0`. -/
@[simp, grind =]
theorem logMod_coe_kerOne (k : M.kerOne) : M.logMod (k : G) = 0 :=
  M.mem_kerOne_iff_logMod.mp k.2

/-- Left translation by an element of `G¹` leaves `logMod` invariant. -/
theorem logMod_kerOne_mul (k : M.kerOne) (g : G) : M.logMod ((k : G) * g) = M.logMod g := by
  rw [logMod_mul, M.logMod_coe_kerOne, zero_add]

/-- Left translation by an element of `G¹` leaves `modVal` invariant. -/
theorem modVal_kerOne_mul (k : M.kerOne) (g : G) : M.modVal ((k : G) * g) = M.modVal g := by
  rw [modVal_mul, M.modVal_coe_kerOne, one_mul]

/-- The `kerOne` component of `g` transforms by left multiplication under `G¹`. -/
theorem splitRealHomeo_symm_mul_kerOne (k : M.kerOne) (p : M.kerOne × ℝ) :
    (k : G) * M.splitRealHomeo.symm p = M.splitRealHomeo.symm (k * p.1, p.2) := by
  simp [mul_assoc]

end Basic

/-! ### Canonical Haar measure and disintegration -/

section CanonicalHaar

variable [MeasurableSpace G] [BorelSpace G] (M : ModulatedGroup G)

/-- The canonical Haar probability measure `μ₁` on the compact kernel `G¹`. -/
def haarKerOne : Measure M.kerOne :=
  TauCeti.haarProb M.kerOne

/-- Definitional unfolding of `haarKerOne`. -/
theorem haarKerOne_def : M.haarKerOne = TauCeti.haarProb M.kerOne := rfl

instance isProbabilityMeasure_haarKerOne : IsProbabilityMeasure M.haarKerOne := by
  rw [haarKerOne_def]; infer_instance

instance isHaarMeasure_haarKerOne : M.haarKerOne.IsHaarMeasure := by
  rw [haarKerOne_def]; infer_instance

instance isMulRightInvariant_haarKerOne : M.haarKerOne.IsMulRightInvariant := by
  rw [haarKerOne_def]; infer_instance

instance isInvInvariant_haarKerOne : M.haarKerOne.IsInvInvariant := by
  rw [haarKerOne_def]; infer_instance

/-- The canonical Haar measure `μ_G` on a modulated LCA group `G`, defined as the pushforward of
`haarKerOne × volume` along `splitRealHomeo.symm : G¹ × ℝ → G`. Equivalently, under
`G ≃ G¹ × ℝ>0`, this is `μ₁ ⊗ (dt / t)` with `μ₁(G¹) = 1`. -/
def canonicalHaar : Measure G :=
  (M.haarKerOne.prod (volume : Measure ℝ)).map M.splitRealHomeo.symm

/-- Definitional unfolding of `canonicalHaar`. -/
theorem canonicalHaar_def :
    M.canonicalHaar = (M.haarKerOne.prod (volume : Measure ℝ)).map M.splitRealHomeo.symm := rfl

/-- `splitRealHomeo.symm` is measure-preserving from `(G¹ × ℝ, μ₁ × volume)` to
`(G, canonicalHaar)`. -/
theorem measurePreserving_splitRealHomeo_symm :
    MeasurePreserving M.splitRealHomeo.symm
      (M.haarKerOne.prod (volume : Measure ℝ)) M.canonicalHaar :=
  ⟨M.splitRealHomeo.symm.continuous.measurable, rfl⟩

/-- `splitRealHomeo` is measure-preserving from `(G, canonicalHaar)` to
`(G¹ × ℝ, μ₁ × volume)`. -/
theorem measurePreserving_splitRealHomeo :
    MeasurePreserving M.splitRealHomeo
      M.canonicalHaar (M.haarKerOne.prod (volume : Measure ℝ)) :=
  ⟨M.splitRealHomeo.continuous.measurable, by
    rw [canonicalHaar_def, Measure.map_map M.splitRealHomeo.continuous.measurable
      M.splitRealHomeo.symm.continuous.measurable]
    have hcomp : (M.splitRealHomeo : G → M.kerOne × ℝ) ∘ M.splitRealHomeo.symm = id := by
      funext p; exact M.splitRealHomeo.apply_symm_apply p
    rw [hcomp, Measure.map_id]⟩

/-- The pushforward of `canonicalHaar` under `logMod : G → ℝ` is Lebesgue measure `volume`. -/
theorem map_logMod_canonicalHaar :
    M.canonicalHaar.map M.logMod = (volume : Measure ℝ) := by
  have hcomp : M.logMod = Prod.snd ∘ M.splitRealHomeo := rfl
  rw [hcomp, ← Measure.map_map continuous_snd.measurable M.splitRealHomeo.continuous.measurable,
    M.measurePreserving_splitRealHomeo.map_eq, Measure.map_snd_prod,
    measure_univ (μ := M.haarKerOne), one_smul]

/-- `logMod : G → ℝ` is measure-preserving from `(G, canonicalHaar)` to `(ℝ, volume)`. -/
theorem measurePreserving_logMod :
    MeasurePreserving M.logMod M.canonicalHaar (volume : Measure ℝ) :=
  ⟨M.continuous_logMod.measurable, M.map_logMod_canonicalHaar⟩

/-- The pushforward of `canonicalHaar` under `moduleHom : G → ℝ≥0ˣ` is `posRealHaar`. -/
theorem map_moduleHom_canonicalHaar :
    M.canonicalHaar.map M.moduleHom = posRealHaar := by
  have hcomp : (M.moduleHom : G → ℝ≥0ˣ) = expPosReal ∘ M.logMod := by
    funext g; simp [logMod_def, modVal_def]
  rw [hcomp, ← Measure.map_map continuous_expPosReal.measurable M.continuous_logMod.measurable,
    M.map_logMod_canonicalHaar, posRealHaar_def]

/-- `canonicalHaar` is a genuine Haar measure on `G`. -/
instance isHaarMeasure_canonicalHaar : M.canonicalHaar.IsHaarMeasure := by
  let ν : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  have _ : ν.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)
  have _ : SigmaFinite ν := (inferInstance : SigmaFinite (volume : Measure ℝ))
  have hprod : M.canonicalHaar = (M.haarKerOne.prod ν).map M.splitRealEquiv.symm := by
    rw [canonicalHaar_def]; rfl
  rw [hprod]
  have _ : (M.haarKerOne.prod ν).IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure M.haarKerOne ν
  exact M.splitRealEquiv.symm.isHaarMeasure_map (M.haarKerOne.prod ν)

/-- `canonicalHaar` is σ-finite when `G` is second-countable. -/
instance sigmaFinite_canonicalHaar [SecondCountableTopology G] : SigmaFinite M.canonicalHaar := by
  infer_instance

/-- `canonicalHaar` is right-invariant (since `G` is abelian). -/
instance isMulRightInvariant_canonicalHaar : M.canonicalHaar.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have h : (· * g) = (g * ·) := funext fun x ↦ mul_comm x g
    rw [h]
    exact map_mul_left_eq_self M.canonicalHaar g

/-- Every Haar measure `μ` on a second-countable modulated LCA group `G` is a positive finite
constant multiple of `M.canonicalHaar`. -/
theorem exists_pos_smul_canonicalHaar [SecondCountableTopology G]
    (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ μ = (c : ℝ≥0∞) • M.canonicalHaar := by
  refine ⟨Measure.haarScalarFactor μ M.canonicalHaar,
    Measure.haarScalarFactor_pos_of_isHaarMeasure μ M.canonicalHaar,
    Measure.isMulLeftInvariant_eq_smul μ M.canonicalHaar⟩

/-- Change-of-variables for Bochner integrals against `canonicalHaar` into `G¹ × ℝ`. -/
theorem integral_canonicalHaar_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : G → E) :
    ∫ g, f g ∂M.canonicalHaar =
      ∫ p : M.kerOne × ℝ, f ((p.1 : G) * M.expSection p.2) ∂(M.haarKerOne.prod volume) := by
  rw [← M.measurePreserving_splitRealHomeo_symm.integral_comp'
    (f := M.splitRealHomeo.symm.toMeasurableEquiv) (g := f)]
  rfl

/-- Pullback integrability criterion: a function `φ ∘ logMod` on `G` is integrable with respect to
`canonicalHaar` if and only if `φ` is Lebesgue integrable on `ℝ`. -/
theorem integrable_comp_logMod_iff {E : Type*} [NormedAddCommGroup E]
    {φ : ℝ → E} (hφ : AEStronglyMeasurable φ volume) :
    Integrable (fun g : G ↦ φ (M.logMod g)) M.canonicalHaar ↔ Integrable φ volume := by
  have h := integrable_map_measure (μ := M.canonicalHaar) (f := M.logMod) (g := φ)
    (by rwa [M.map_logMod_canonicalHaar]) M.continuous_logMod.aemeasurable
  rw [M.map_logMod_canonicalHaar] at h
  exact h.symm

/-- Integral of a `G¹`-invariant function `φ (log |g|_G)` against `canonicalHaar` equals
`∫ x : ℝ, φ x`. -/
theorem integral_comp_logMod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} (hφ : AEStronglyMeasurable φ volume) :
    ∫ g : G, φ (M.logMod g) ∂M.canonicalHaar = ∫ x : ℝ, φ x := by
  rw [← M.map_logMod_canonicalHaar]
  exact (integral_map M.continuous_logMod.aemeasurable
    (by rwa [M.map_logMod_canonicalHaar])).symm

/-- Lintegral of a `G¹`-invariant nonnegative function `φ (log |g|_G)` against `canonicalHaar`
equals `∫⁻ x : ℝ, φ x`. -/
theorem lintegral_comp_logMod {φ : ℝ → ℝ≥0∞} (hφ : AEMeasurable φ volume) :
    ∫⁻ g : G, φ (M.logMod g) ∂M.canonicalHaar = ∫⁻ x : ℝ, φ x := by
  rw [← M.map_logMod_canonicalHaar]
  exact (lintegral_map' (by rwa [M.map_logMod_canonicalHaar])
    M.continuous_logMod.aemeasurable).symm

end CanonicalHaar

/-! ### Concrete non-degenerate instances -/

section Instances

/-- The positive reals `ℝ≥0ˣ` form an `ℝ>0`-modulated LCA group with identity module and section. -/
def ofPosReal : ModulatedGroup ℝ≥0ˣ where
  moduleHom := ContinuousMonoidHom.id ℝ≥0ˣ
  isProperMap_moduleHom := isProperMap_id
  surjective_moduleHom := Function.surjective_id
  sectionHom := ContinuousMonoidHom.id ℝ≥0ˣ
  moduleHom_sectionHom _ := rfl

@[simp, grind =]
theorem ofPosReal_moduleHom : ofPosReal.moduleHom = ContinuousMonoidHom.id ℝ≥0ˣ := rfl

@[simp, grind =]
theorem ofPosReal_modVal (t : ℝ≥0ˣ) : ofPosReal.modVal t = ((t : ℝ≥0) : ℝ) := rfl

@[simp, grind =]
theorem ofPosReal_logMod (t : ℝ≥0ˣ) : ofPosReal.logMod t = Real.log ((t : ℝ≥0) : ℝ) := rfl

/-- Any product `K × ℝ≥0ˣ` with `K` a compact Hausdorff commutative topological group is an
`ℝ>0`-modulated LCA group. -/
def ofCompactProd (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] : ModulatedGroup (K × ℝ≥0ˣ) where
  moduleHom := ContinuousMonoidHom.snd K ℝ≥0ˣ
  isProperMap_moduleHom := isProperMap_snd_of_compactSpace
  surjective_moduleHom := Prod.snd_surjective
  sectionHom :=
    { toFun t := (1, t)
      map_one' := rfl
      map_mul' _ _ := by simp
      continuous_toFun := continuous_const.prodMk continuous_id }
  moduleHom_sectionHom _ := rfl

@[simp, grind =]
theorem ofCompactProd_modVal (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] (p : K × ℝ≥0ˣ) :
    (ofCompactProd K).modVal p = ((p.2 : ℝ≥0) : ℝ) := rfl

@[simp, grind =]
theorem ofCompactProd_logMod (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] (p : K × ℝ≥0ˣ) :
    (ofCompactProd K).logMod p = Real.log ((p.2 : ℝ≥0) : ℝ) := rfl

/-- The idele class group `C_K = 𝕀_K / Kˣ` of any number field `K`, equipped with the idele class
norm and the continuous section at a chosen infinite place `w`, is a canonical `ℝ>0`-modulated
locally compact abelian group. -/
def ofIdeleClassGroup (K : Type*) [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) :
    ModulatedGroup (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K) where
  moduleHom :=
    { toMonoidHom := TauCeti.GlobalNumberFields.ideleClassNorm
      continuous_toFun := TauCeti.GlobalNumberFields.continuous_ideleClassNorm }
  isProperMap_moduleHom := by
    have hcomp : (fun c : NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K ↦
        TauCeti.GlobalNumberFields.ideleClassNorm c) =
        Prod.snd ∘ (TauCeti.GlobalNumberFields.normOneProdEquiv w) := by
      funext c; simp
    change IsProperMap (fun c ↦ TauCeti.GlobalNumberFields.ideleClassNorm c)
    rw [hcomp]
    exact isProperMap_snd_of_compactSpace.comp
      (TauCeti.GlobalNumberFields.normOneProdEquiv w).toHomeomorph.isProperMap
  surjective_moduleHom := TauCeti.GlobalNumberFields.ideleClassNorm_surjective
  sectionHom := TauCeti.GlobalNumberFields.ideleClassNormSection K w
  moduleHom_sectionHom := TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection w

@[simp, grind =]
theorem ofIdeleClassGroup_moduleHom (K : Type*) [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K)
    (c : NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K) :
    (ofIdeleClassGroup K w).moduleHom c = TauCeti.GlobalNumberFields.ideleClassNorm c := rfl

end Instances

end ModulatedGroup

end HarmonicAnalysis
