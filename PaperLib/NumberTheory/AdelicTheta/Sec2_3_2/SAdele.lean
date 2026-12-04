module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_4.SAdelicGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Geometry.Lie.Exponential.Units.Complex
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Places.Connected
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
public import TauCeti.NumberTheory.NumberField.SUnits.Lattice
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# The `S`-Adele Ring, `S`-Idele Group, Compactness of `J_{F,S}¹`, and 1-Parameter Subgroups

Let `F` be a number field and `S` a finite set of finite places of `F` (so the full set of places
under consideration consists of all Archimedean places together with `S`). This module builds on
the canonical `S`-adele ring `NumberField.AdelicTheta.SUnitDecay.SAdeleRing F S` and `S`-idele
group `NumberField.AdelicTheta.SUnitDecay.SIdeleGroup F S` from
`PaperLib.NumberTheory.AdelicTheta.Sec2_4.SAdelicGroup`, providing transparent compatibility
aliases, mixed-space identifications, the explicit compact fundamental-set covering for norm-one
`S`-ideles, and the smooth classification of continuous 1-parameter subgroups
`γ : ℝ≥0ˣ →ₜ* GL₁(𝔸_{F,S})`.

## Main definitions

* `NumberField.AdelicTheta.SLocalFiniteAdeleRing F S`: the finite part `∏_{v ∈ S} F_v` of
  `SUnitDecay.SAdeleRing F S`.
* `NumberField.AdelicTheta.sIdeleInf`, `NumberField.AdelicTheta.sIdeleFin`,
  `NumberField.AdelicTheta.sIdeleInfCoord`, `NumberField.AdelicTheta.sIdeleFinCoord`:
  component and coordinate projections on `SUnitDecay.SIdeleGroup F S`.
* `NumberField.AdelicTheta.toMixedSpace`, `NumberField.AdelicTheta.sAdeleHomeomorphMixed`,
  `NumberField.AdelicTheta.sIdeleMixed`: Minkowski mixed-space identifications.
* `NumberField.AdelicTheta.sAdeleDiag`, `NumberField.AdelicTheta.sIdeleClassNorm`,
  `NumberField.AdelicTheta.sIdeleClassNormOne`: transparent compatibility forwarders to
  `NumberField.AdelicTheta.SUnitDecay`.
* `NumberField.AdelicTheta.oneParamGenerator`, `NumberField.AdelicTheta.oneParamMixedCurve`:
  the infinitesimal generator in `mixedSpace F` and exponential Archimedean curve associated to
  any continuous 1-parameter subgroup `γ : ℝ≥0ˣ →ₜ* SUnitDecay.SIdeleGroup F S`.

## Main results

* `NumberField.AdelicTheta.exists_isCompact_forall_sIdeleNorm_eq_one`: every norm-one `S`-idele
  translates by an `S`-unit into a fixed compact subset of `GL₁(𝔸_{F,S})`.
* `NumberField.AdelicTheta.oneParam_finite_eq_one`: every continuous 1-parameter subgroup
  `γ : ℝ≥0ˣ →ₜ* GL₁(𝔸_{F,S})` is identically `1` at every finite place `v ∈ S`.
* `NumberField.AdelicTheta.hasDerivAt_oneParamMixedCurve`: the Archimedean component of `γ(t)` in
  `mixedSpace F` is smooth in `t > 0` and explicitly given by coordinatewise exponentials
  `exp (log t * A_w)`, with derivative `oneParamGenerator γ` at `t = 1`.
-/

public section

noncomputable section

open Filter IsDedekindDomain HeightOneSpectrum MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set Topology
open scoped NNReal Real NumberField.AdelicTheta.SUnitDecay

namespace NumberField.AdelicTheta

variable {F : Type*} [Field F] [NumberField F]

/-! ### Compatibility forwarders and finite `S`-adele carrier -/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
private abbrev _compatForwardShimSAdeleRing := @SUnitDecay.SAdeleRing

variable (F) in
/-- The finite part `∏_{v ∈ S} F_v` of the canonical `S`-adele ring
`SUnitDecay.SAdeleRing F S`. -/
abbrev SLocalFiniteAdeleRing (S : Finset (HeightOneSpectrum (𝓞 F))) : Type _ :=
  ∀ v : S, v.1.adicCompletion F

section TopologyInstances

variable (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- Each finite adic completion `F_v` of a number field is a non-Archimedean local field. -/
scoped instance instIsNonarchimedeanLocalFieldAdicCompletion (v : HeightOneSpectrum (𝓞 F)) :
    IsNonarchimedeanLocalField (v.adicCompletion F) :=
  v.isNonarchimedeanLocalField_adicCompletion

/-- Each finite adic completion `F_v` of a number field is a proper metric space. -/
scoped instance instProperSpaceAdicCompletion (v : HeightOneSpectrum (𝓞 F)) :
    ProperSpace (v.adicCompletion F) := by
  let _ : NontriviallyNormedField (v.adicCompletion F) := by
    refine ⟨?_⟩
    obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
    refine ⟨(algebraMap F (v.adicCompletion F) ϖ)⁻¹, ?_⟩
    have hϖ0 : (ϖ : F) ≠ 0 := by
      intro h
      rw [h, map_zero] at hϖ
      exact WithZero.exp_ne_zero hϖ.symm
    have hnorm : ‖algebraMap F (v.adicCompletion F) ϖ‖ < 1 := by
      rw [FinitePlace.norm_def, HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply, hϖ,
        WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp]
      push_cast
      rw [zpow_neg_one]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
    have hpos : 0 < ‖algebraMap F (v.adicCompletion F) ϖ‖ :=
      norm_pos_iff.mpr <|
        ((algebraMap F (v.adicCompletion F)).injective.ne_iff' (map_zero _)).mpr hϖ0
    rw [norm_inv]
    exact (one_lt_inv₀ hpos).mpr hnorm
  exact ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace (v.adicCompletion F)

scoped instance instLocallyCompactSpaceSFiniteAdeleRing :
    LocallyCompactSpace (SLocalFiniteAdeleRing F S) :=
  inferInstance

scoped instance instLocallyCompactSpaceSAdeleRing :
    LocallyCompactSpace (SUnitDecay.SAdeleRing F S) :=
  inferInstance

scoped instance instLocallyCompactSpaceSIdeleGroup :
    LocallyCompactSpace (SUnitDecay.SIdeleGroup F S) :=
  inferInstance

scoped instance instSecondCountableTopologySFiniteAdeleRing :
    SecondCountableTopology (SLocalFiniteAdeleRing F S) :=
  inferInstance

scoped instance instSecondCountableTopologySAdeleRing :
    SecondCountableTopology (SUnitDecay.SAdeleRing F S) := by
  have : SecondCountableTopology (InfiniteAdeleRing F) :=
    (InfiniteAdeleRing.homeomorphMixedSpace F).secondCountableTopology
  infer_instance

scoped instance instSecondCountableTopologySIdeleGroup :
    SecondCountableTopology (SUnitDecay.SIdeleGroup F S) :=
  SUnitDecay.instSecondCountableTopologySIdeleGroup S

scoped instance instTotallyDisconnectedSpaceSFiniteAdeleRing :
    TotallyDisconnectedSpace (SLocalFiniteAdeleRing F S) :=
  inferInstance

end TopologyInstances

/-! ### Coordinate projections and mixed-space identification -/

/-- The infinite component `g_∞ ∈ F_∞ˣ` of an `S`-idele. -/
def sIdeleInf {S : Finset (HeightOneSpectrum (𝓞 F))} :
    SUnitDecay.SIdeleGroup F S →* (InfiniteAdeleRing F)ˣ :=
  Units.map (MonoidHom.fst (InfiniteAdeleRing F) (SLocalFiniteAdeleRing F S))

/-- The finite component `g_f ∈ (∏_{v ∈ S} F_v)ˣ` of an `S`-idele. -/
def sIdeleFin {S : Finset (HeightOneSpectrum (𝓞 F))} :
    SUnitDecay.SIdeleGroup F S →* (SLocalFiniteAdeleRing F S)ˣ :=
  Units.map (MonoidHom.snd (InfiniteAdeleRing F) (SLocalFiniteAdeleRing F S))

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The coordinate of an `S`-idele at an infinite place `w`, forwarding transparently to
`SUnitDecay.sIdeleInfiniteCoord`. -/
abbrev sIdeleInfCoord {S : Finset (HeightOneSpectrum (𝓞 F))} (w : InfinitePlace F) :
    SUnitDecay.SIdeleGroup F S →* w.Completionˣ :=
  SUnitDecay.sIdeleInfiniteCoord w

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The coordinate of an `S`-idele at a finite place `v ∈ S`, forwarding transparently to
`SUnitDecay.sIdeleFiniteCoord`. -/
abbrev sIdeleFinCoord {S : Finset (HeightOneSpectrum (𝓞 F))} (v : S) :
    SUnitDecay.SIdeleGroup F S →* (v.1.adicCompletion F)ˣ :=
  SUnitDecay.sIdeleFiniteCoord v

@[simp]
theorem coe_sIdeleInf {S : Finset (HeightOneSpectrum (𝓞 F))} (g : SUnitDecay.SIdeleGroup F S) :
    (sIdeleInf g : InfiniteAdeleRing F) = (g : SUnitDecay.SAdeleRing F S).1 :=
  (rfl)

@[simp]
theorem coe_sIdeleFin {S : Finset (HeightOneSpectrum (𝓞 F))} (g : SUnitDecay.SIdeleGroup F S) :
    (sIdeleFin g : SLocalFiniteAdeleRing F S) = (g : SUnitDecay.SAdeleRing F S).2 :=
  (rfl)

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SUnitDecay.coe_sIdeleInfiniteCoord`. -/
theorem coe_sIdeleInfCoord {S : Finset (HeightOneSpectrum (𝓞 F))} (w : InfinitePlace F)
    (g : SUnitDecay.SIdeleGroup F S) :
    (sIdeleInfCoord w g : w.Completion) = (g : SUnitDecay.SAdeleRing F S).1 w :=
  SUnitDecay.coe_sIdeleInfiniteCoord w g

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SUnitDecay.coe_sIdeleFiniteCoord`. -/
theorem coe_sIdeleFinCoord {S : Finset (HeightOneSpectrum (𝓞 F))} (v : S)
    (g : SUnitDecay.SIdeleGroup F S) :
    (sIdeleFinCoord v g : v.1.adicCompletion F) = (g : SUnitDecay.SAdeleRing F S).2 v :=
  SUnitDecay.coe_sIdeleFiniteCoord v g

@[continuity, fun_prop]
theorem continuous_sIdeleInf {S : Finset (HeightOneSpectrum (𝓞 F))} :
    Continuous (sIdeleInf (F := F) (S := S)) :=
  continuous_fst.units_map _

@[continuity, fun_prop]
theorem continuous_sIdeleFin {S : Finset (HeightOneSpectrum (𝓞 F))} :
    Continuous (sIdeleFin (F := F) (S := S)) :=
  continuous_snd.units_map _

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Continuity of `sIdeleInfCoord w`, forwarded from `SUnitDecay.continuous_sIdeleInfiniteCoord`. -/
@[continuity, fun_prop]
theorem continuous_sIdeleInfCoord {S : Finset (HeightOneSpectrum (𝓞 F))} (w : InfinitePlace F) :
    Continuous (sIdeleInfCoord (F := F) (S := S) w) :=
  SUnitDecay.continuous_sIdeleInfiniteCoord w

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Continuity of `sIdeleFinCoord v`, forwarded from `SUnitDecay.continuous_sIdeleFiniteCoord`. -/
@[continuity, fun_prop]
theorem continuous_sIdeleFinCoord {S : Finset (HeightOneSpectrum (𝓞 F))} (v : S) :
    Continuous (sIdeleFinCoord (F := F) (S := S) v) :=
  SUnitDecay.continuous_sIdeleFiniteCoord v

/-- The Archimedean component of an `S`-adele viewed in the Minkowski `mixedSpace F`. -/
def toMixedSpace {S : Finset (HeightOneSpectrum (𝓞 F))} (x : SUnitDecay.SAdeleRing F S) :
    mixedSpace F :=
  InfiniteAdeleRing.ringEquiv_mixedSpace F x.1

/-- Homeomorphism identifying `𝔸_{F,S}` with `mixedSpace F × ∏_{v ∈ S} F_v`. -/
def sAdeleHomeomorphMixed {S : Finset (HeightOneSpectrum (𝓞 F))} :
    SUnitDecay.SAdeleRing F S ≃ₜ mixedSpace F × SLocalFiniteAdeleRing F S :=
  (InfiniteAdeleRing.homeomorphMixedSpace F).prodCongr (Homeomorph.refl _)

@[simp]
theorem sAdeleHomeomorphMixed_apply {S : Finset (HeightOneSpectrum (𝓞 F))}
    (x : SUnitDecay.SAdeleRing F S) :
    sAdeleHomeomorphMixed x = (toMixedSpace x, x.2) :=
  Prod.ext (InfiniteAdeleRing.homeomorphMixedSpace_apply F x.1) rfl

@[simp]
theorem toMixedSpace_mul {S : Finset (HeightOneSpectrum (𝓞 F))}
    (x y : SUnitDecay.SAdeleRing F S) :
    toMixedSpace (x * y) = toMixedSpace x * toMixedSpace y :=
  map_mul (InfiniteAdeleRing.ringEquiv_mixedSpace F) x.1 y.1

@[simp]
theorem toMixedSpace_zero {S : Finset (HeightOneSpectrum (𝓞 F))} :
    toMixedSpace (0 : SUnitDecay.SAdeleRing F S) = 0 :=
  map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F)

@[continuity, fun_prop]
theorem continuous_toMixedSpace {S : Finset (HeightOneSpectrum (𝓞 F))} :
    Continuous (toMixedSpace (F := F) (S := S)) :=
  (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp continuous_fst

/-- An `S`-idele mapped to the units of `mixedSpace F`. -/
def sIdeleMixed {S : Finset (HeightOneSpectrum (𝓞 F))} :
    SUnitDecay.SIdeleGroup F S →* (mixedSpace F)ˣ :=
  Units.map ((InfiniteAdeleRing.ringEquiv_mixedSpace F).toMonoidHom.comp
    (MonoidHom.fst (InfiniteAdeleRing F) (SLocalFiniteAdeleRing F S)))

@[simp]
theorem coe_sIdeleMixed {S : Finset (HeightOneSpectrum (𝓞 F))} (g : SUnitDecay.SIdeleGroup F S) :
    (sIdeleMixed g : mixedSpace F) = toMixedSpace (g : SUnitDecay.SAdeleRing F S) :=
  (rfl)

@[continuity, fun_prop]
theorem continuous_sIdeleMixed {S : Finset (HeightOneSpectrum (𝓞 F))} :
    Continuous (sIdeleMixed (F := F) (S := S)) :=
  continuous_toMixedSpace.units_map _

/-! ### Diagonal embeddings of `F` and `𝒪_{F,S}ˣ` -/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The diagonal ring homomorphism `F →+* 𝔸_{F,S}`, forwarding transparently to
`SUnitDecay.sAdeleRingAlgebraMap`. -/
abbrev sAdeleDiag (S : Finset (HeightOneSpectrum (𝓞 F))) : F →+* SUnitDecay.SAdeleRing F S :=
  SUnitDecay.sAdeleRingAlgebraMap

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Infinite component of `sAdeleDiag`, forwarded from `SUnitDecay.sAdeleRingAlgebraMap_fst`. -/
theorem sAdeleDiag_fst (S : Finset (HeightOneSpectrum (𝓞 F))) (a : F) :
    (sAdeleDiag S a).1 = algebraMap F (InfiniteAdeleRing F) a :=
  SUnitDecay.sAdeleRingAlgebraMap_fst S a

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Finite component of `sAdeleDiag`, forwarded from `SUnitDecay.sAdeleRingAlgebraMap_snd`. -/
theorem sAdeleDiag_snd (S : Finset (HeightOneSpectrum (𝓞 F))) (a : F) (v : S) :
    (sAdeleDiag S a).2 v = algebraMap F (v.1.adicCompletion F) a :=
  SUnitDecay.sAdeleRingAlgebraMap_snd S a v

@[simp]
theorem toMixedSpace_sAdeleDiag (S : Finset (HeightOneSpectrum (𝓞 F))) (a : F) :
    toMixedSpace (sAdeleDiag S a) = mixedEmbedding F a := by
  rw [toMixedSpace, sAdeleDiag_fst]
  exact (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp (K := F) (x := a)).symm

theorem sAdeleDiag_injective (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Function.Injective (sAdeleDiag S) := by
  intro a b h
  have h1 := congrArg toMixedSpace h
  rw [toMixedSpace_sAdeleDiag, toMixedSpace_sAdeleDiag] at h1
  exact mixedEmbedding_injective F h1

/-- Coercion of an embedded `S`-unit `SUnitDecay.sUnitEmbedding u` to `SUnitDecay.SAdeleRing F S`
agrees with `sAdeleDiag S u`. -/
@[simp]
theorem coe_sUnitEmbedding_eq_sAdeleDiag (S : Finset (HeightOneSpectrum (𝓞 F)))
    (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    (SUnitDecay.sUnitEmbedding (S := S) u : SUnitDecay.SAdeleRing F S) =
      sAdeleDiag S ((u : Fˣ) : F) := by
  refine Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ ?_)
  · rw [← SUnitDecay.coe_sIdeleInfiniteCoord, SUnitDecay.coe_sIdeleInfiniteCoord_sUnitEmbedding,
      sAdeleDiag_fst]
    rfl
  · rw [← SUnitDecay.coe_sIdeleFiniteCoord, SUnitDecay.coe_sIdeleFiniteCoord_sUnitEmbedding,
      sAdeleDiag_snd]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Infinite coordinate of an embedded `S`-unit, forwarded from
`SUnitDecay.coe_sIdeleInfiniteCoord_sUnitEmbedding`. -/
theorem coe_sIdeleInfCoord_sUnitEmbedding (S : Finset (HeightOneSpectrum (𝓞 F)))
    (w : InfinitePlace F) (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    (sIdeleInfCoord w (SUnitDecay.sUnitEmbedding (S := S) u) : w.Completion) =
      algebraMap F w.Completion ((u : Fˣ) : F) :=
  SUnitDecay.coe_sIdeleInfiniteCoord_sUnitEmbedding w u

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Finite coordinate of an embedded `S`-unit, forwarded from
`SUnitDecay.coe_sIdeleFiniteCoord_sUnitEmbedding`. -/
theorem coe_sIdeleFinCoord_sUnitEmbedding (S : Finset (HeightOneSpectrum (𝓞 F)))
    (v : S) (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    (sIdeleFinCoord v (SUnitDecay.sUnitEmbedding (S := S) u) : v.1.adicCompletion F) =
      algebraMap F (v.1.adicCompletion F) ((u : Fˣ) : F) :=
  SUnitDecay.coe_sIdeleFiniteCoord_sUnitEmbedding v u

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Membership criterion for `SUnitDecay.sUnitSubgroup`, forwarded from
`SUnitDecay.mem_sUnitSubgroup_iff`. -/
theorem mem_sUnitSubgroup_iff {S : Finset (HeightOneSpectrum (𝓞 F))}
    {g : SUnitDecay.SIdeleGroup F S} :
    g ∈ SUnitDecay.sUnitSubgroup F S ↔
      ∃ u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F, SUnitDecay.sUnitEmbedding (S := S) u = g :=
  SUnitDecay.mem_sUnitSubgroup_iff

/-! ### The `S`-idele norm and `S`-idele class group -/

private lemma norm_algebraMap_adicCompletion_eq_finitePlace (v : HeightOneSpectrum (𝓞 F)) (a : F) :
    ‖algebraMap F (v.adicCompletion F) a‖ = FinitePlace.mk v a := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, ← FinitePlace.norm_embedding]
  congr 1

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Inclusion of `SUnitDecay.sUnitSubgroup` into `ker SUnitDecay.sIdeleNorm`, forwarded from
`SUnitDecay.sUnitSubgroup_le_ker_sIdeleNorm`. -/
theorem sUnitSubgroup_le_ker_sIdeleNorm (S : Finset (HeightOneSpectrum (𝓞 F))) :
    SUnitDecay.sUnitSubgroup F S ≤ (SUnitDecay.sIdeleNorm (F := F) (S := S)).toMonoidHom.ker :=
  SUnitDecay.sUnitSubgroup_le_ker_sIdeleNorm S

scoped instance instLocallyCompactSpaceSIdeleClassGroup (S : Finset (HeightOneSpectrum (𝓞 F))) :
    LocallyCompactSpace (SUnitDecay.SIdeleClassGroup F S) :=
  inferInstance

scoped instance instSecondCountableTopologySIdeleClassGroup
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    SecondCountableTopology (SUnitDecay.SIdeleClassGroup F S) :=
  (QuotientGroup.isOpenQuotientMap_mk).secondCountableTopology

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The `S`-idele norm descended to `J_{F,S}`, forwarding transparently to
`SUnitDecay.sIdeleClassNorm`. -/
abbrev sIdeleClassNorm {S : Finset (HeightOneSpectrum (𝓞 F))} :
    SUnitDecay.SIdeleClassGroup F S →ₜ* ℝ≥0ˣ :=
  SUnitDecay.sIdeleClassNorm

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SUnitDecay.sIdeleClassNorm_mk`. -/
theorem sIdeleClassNorm_mk {S : Finset (HeightOneSpectrum (𝓞 F))}
    (g : SUnitDecay.SIdeleGroup F S) :
    sIdeleClassNorm (g : SUnitDecay.SIdeleClassGroup F S) = SUnitDecay.sIdeleNorm g :=
  SUnitDecay.sIdeleClassNorm_mk g

variable (F) in
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The norm-one `S`-idele class group `J_{F,S}¹ = ker(|·|_{F,S} : J_{F,S} → ℝ>0)`, forwarding
transparently to `SUnitDecay.sIdeleClassNormOne`. -/
abbrev sIdeleClassNormOne (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Subgroup (SUnitDecay.SIdeleClassGroup F S) :=
  SUnitDecay.sIdeleClassNormOne F S

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SUnitDecay.mem_sIdeleClassNormOne_iff`. -/
theorem mem_sIdeleClassNormOne_iff {S : Finset (HeightOneSpectrum (𝓞 F))}
    {c : SUnitDecay.SIdeleClassGroup F S} :
    c ∈ sIdeleClassNormOne F S ↔ sIdeleClassNorm c = 1 :=
  SUnitDecay.mem_sIdeleClassNormOne_iff

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Closedness of `J_{F,S}¹` in `J_{F,S}`, forwarded from
`SUnitDecay.isClosed_sIdeleClassNormOne`. -/
theorem isClosed_sIdeleClassNormOne (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsClosed (sIdeleClassNormOne F S : Set (SUnitDecay.SIdeleClassGroup F S)) :=
  SUnitDecay.isClosed_sIdeleClassNormOne S

/-! ### Compactness of `J_{F,S}¹` via Dirichlet's `S`-unit theorem -/

/-- Every norm-one `S`-idele can be translated by an `S`-unit into a fixed compact subset of
`GL₁(𝔸_{F,S})`. -/
theorem exists_isCompact_forall_sIdeleNorm_eq_one (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ K : Set (SUnitDecay.SIdeleGroup F S), IsCompact K ∧
      ∀ g : SUnitDecay.SIdeleGroup F S, SUnitDecay.sIdeleNorm g = 1 →
        ∃ u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
          SUnitDecay.sUnitEmbedding (S := S) u * g ∈ K := by
  classical
  obtain ⟨R, hR, happrox⟩ := TauCeti.NumberField.SUnit.exists_forall_abs_log_sub_le (K := F) S
  let Binf (w : InfinitePlace F) : Set w.Completion :=
    Metric.closedBall 0 (Real.exp R) ∩ {x | Real.exp (-R) ≤ ‖x‖ ^ w.mult}
  have hBinf_compact (w : InfinitePlace F) : IsCompact (Binf w) := by
    have hcb : IsCompact (Metric.closedBall (0 : w.Completion) (Real.exp R)) := by
      by_cases hw : w.IsReal
      · let e := Completion.isometryEquivRealOfIsReal hw
        have he0 : e 0 = 0 := map_zero (Completion.extensionEmbeddingOfIsReal hw)
        have heq : Metric.closedBall (0 : w.Completion) (Real.exp R) =
            e ⁻¹' Metric.closedBall (0 : ℝ) (Real.exp R) := by
          ext x
          simp only [Metric.mem_closedBall, Set.mem_preimage, ← he0, e.dist_eq]
        rw [heq]
        exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall 0 (Real.exp R))
      · let e := Completion.isometryEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hw)
        have he0 : e 0 = 0 := map_zero (Completion.extensionEmbedding w)
        have heq : Metric.closedBall (0 : w.Completion) (Real.exp R) =
            e ⁻¹' Metric.closedBall (0 : ℂ) (Real.exp R) := by
          ext x
          simp only [Metric.mem_closedBall, Set.mem_preimage, ← he0, e.dist_eq]
        rw [heq]
        exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall 0 (Real.exp R))
    exact hcb.inter_right (isClosed_le continuous_const (continuous_norm.pow w.mult))
  let Bfin (v : S) : Set (v.1.adicCompletion F) :=
    Metric.closedBall 0 (Real.exp R) ∩ {x | Real.exp (-R) ≤ ‖x‖}
  have hBfin_compact (v : S) : IsCompact (Bfin v) :=
    (isCompact_closedBall (0 : v.1.adicCompletion F) (Real.exp R)).inter_right
      (isClosed_le continuous_const continuous_norm)
  let C : Set (SUnitDecay.SAdeleRing F S) := (Set.univ.pi Binf) ×ˢ (Set.univ.pi Bfin)
  have hC_compact : IsCompact C :=
    (isCompact_univ_pi hBinf_compact).prod (isCompact_univ_pi hBfin_compact)
  let K : Set (SUnitDecay.SIdeleGroup F S) :=
    {g | (g : SUnitDecay.SAdeleRing F S) ∈ C ∧
      ((g⁻¹ : SUnitDecay.SIdeleGroup F S) : SUnitDecay.SAdeleRing F S) ∈ C}
  have hK_compact : IsCompact K :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hC_compact.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hC_compact))
  refine ⟨K, hK_compact, fun g hg ↦ ?_⟩
  let z : InfinitePlace F → ℝ := fun w ↦ -(w.mult * Real.log ‖(sIdeleInfCoord w g : w.Completion)‖)
  let z' : HeightOneSpectrum (𝓞 F) → ℝ := fun v ↦
    if hv : v ∈ S then -Real.log ‖(sIdeleFinCoord ⟨v, hv⟩ g : v.adicCompletion F)‖ else 0
  have hsum : ∑ w : InfinitePlace F, z w + ∑ v ∈ S, z' v = 0 := by
    have hnorm : ((SUnitDecay.sIdeleNorm g : ℝ≥0) : ℝ) = 1 := by simp [hg]
    have hlog := congrArg Real.log hnorm
    rw [Real.log_one, SUnitDecay.coe_sIdeleNorm] at hlog
    have hne1 :
        (∏ w : InfinitePlace F, completionNormalizedAbsValue w (sIdeleInfCoord w g)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun w _ ↦ by
        rw [completionNormalizedAbsValue_apply]
        exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sIdeleInfCoord w g).ne_zero)
    have hne2 : (∏ v : S, ‖(sIdeleFinCoord v g : v.1.adicCompletion F)‖) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ ↦ norm_ne_zero_iff.mpr (sIdeleFinCoord v g).ne_zero
    rw [Real.log_mul hne1 hne2,
      Real.log_prod fun w _ ↦ by
        rw [completionNormalizedAbsValue_apply]
        exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sIdeleInfCoord w g).ne_zero),
      Real.log_prod fun v _ ↦ norm_ne_zero_iff.mpr (sIdeleFinCoord v g).ne_zero] at hlog
    have hfin_sum : ∑ v ∈ S, z' v =
        -∑ v : S, Real.log ‖(sIdeleFinCoord v g : v.1.adicCompletion F)‖ := by
      rw [← Finset.sum_coe_sort S, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [z', v.2]
    have hinf_sum : ∑ w : InfinitePlace F, z w =
        -∑ w : InfinitePlace F,
          Real.log (completionNormalizedAbsValue w (sIdeleInfCoord w g)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp [z, completionNormalizedAbsValue_apply, Real.log_pow]
    rw [hinf_sum, hfin_sum]
    linarith
  obtain ⟨u, hu_inf, hu_fin⟩ := happrox z z' hsum
  refine ⟨u, ?_⟩
  set g' := SUnitDecay.sUnitEmbedding (S := S) u * g
  have hmem_inf (w : InfinitePlace F) :
      (g' : SUnitDecay.SAdeleRing F S).1 w ∈ Binf w ∧
        ((g'⁻¹ : SUnitDecay.SIdeleGroup F S) : SUnitDecay.SAdeleRing F S).1 w ∈ Binf w := by
    have hpos : 0 < ‖(sIdeleInfCoord w g' : w.Completion)‖ :=
      norm_pos_iff.mpr (sIdeleInfCoord w g').ne_zero
    have hpos_g : 0 < ‖(sIdeleInfCoord w g : w.Completion)‖ :=
      norm_pos_iff.mpr (sIdeleInfCoord w g).ne_zero
    have hpos_u : 0 < w ((u : Fˣ) : F) := InfinitePlace.pos_iff.mpr (u : Fˣ).ne_zero
    have hnorm_g' : ‖(sIdeleInfCoord w g' : w.Completion)‖ =
        w ((u : Fˣ) : F) * ‖(sIdeleInfCoord w g : w.Completion)‖ := by
      rw [show sIdeleInfCoord w g' =
          sIdeleInfCoord w (SUnitDecay.sUnitEmbedding (S := S) u) * sIdeleInfCoord w g
        from map_mul _ _ _, Units.val_mul, norm_mul, coe_sIdeleInfCoord_sUnitEmbedding,
        Completion.norm_algebraMap]
    have habs : |w.mult * Real.log ‖(sIdeleInfCoord w g' : w.Completion)‖| ≤ R := by
      have := hu_inf w
      rw [hnorm_g', Real.log_mul hpos_u.ne' hpos_g.ne', mul_add]
      simpa [z, sub_neg_eq_add] using this
    rw [abs_le] at habs
    have hm_pos : (1 : ℝ) ≤ w.mult := by exact_mod_cast Nat.pos_of_ne_zero w.mult_ne_zero
    have hnorm_le : ‖(sIdeleInfCoord w g' : w.Completion)‖ ≤ Real.exp R := by
      have hlog_le : Real.log ‖(sIdeleInfCoord w g' : w.Completion)‖ ≤ R := by
        by_cases h0 : 0 ≤ Real.log ‖(sIdeleInfCoord w g' : w.Completion)‖
        · nlinarith
        · linarith
      exact (Real.log_le_iff_le_exp hpos).mp hlog_le
    have hpow_ge : Real.exp (-R) ≤ ‖(sIdeleInfCoord w g' : w.Completion)‖ ^ w.mult := by
      rw [← Real.log_le_log_iff (Real.exp_pos _) (pow_pos hpos _), Real.log_exp, Real.log_pow]
      exact habs.1
    have hinv_norm : ‖((g'⁻¹ : SUnitDecay.SIdeleGroup F S) : SUnitDecay.SAdeleRing F S).1 w‖ =
        ‖(sIdeleInfCoord w g' : w.Completion)‖⁻¹ := by
      have hmul : (g'⁻¹ : SUnitDecay.SIdeleGroup F S).val.1 w *
          (sIdeleInfCoord w g' : w.Completion) = 1 := by
        rw [← coe_sIdeleInfCoord, map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hnm := congrArg norm hmul
      rw [norm_mul, norm_one] at hnm
      exact eq_inv_of_mul_eq_one_left hnm
    have hinv_le :
        ‖((g'⁻¹ : SUnitDecay.SIdeleGroup F S) : SUnitDecay.SAdeleRing F S).1 w‖ ≤ Real.exp R := by
      rw [hinv_norm, inv_le_comm₀ hpos (Real.exp_pos _), ← Real.exp_neg]
      have hlog_ge : -R ≤ Real.log ‖(sIdeleInfCoord w g' : w.Completion)‖ := by
        by_cases h0 : Real.log ‖(sIdeleInfCoord w g' : w.Completion)‖ ≤ 0
        · nlinarith
        · linarith
      exact (Real.le_log_iff_exp_le hpos).mp hlog_ge
    have hinv_pow_ge :
        Real.exp (-R) ≤
          ‖((g'⁻¹ : SUnitDecay.SIdeleGroup F S) : SUnitDecay.SAdeleRing F S).1 w‖ ^ w.mult := by
      rw [hinv_norm, inv_pow, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (pow_pos hpos _),
        ← Real.log_le_log_iff (pow_pos hpos _) (Real.exp_pos _), Real.log_exp, Real.log_pow]
      exact habs.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, hinv_pow_ge⟩⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le
    · simpa [coe_sIdeleInfCoord] using hpow_ge
    · simpa [Metric.mem_closedBall, dist_zero_right] using hinv_le
  have hmem_fin (v : S) :
      (g' : SUnitDecay.SAdeleRing F S).2 v ∈ Bfin v ∧
        ((g'⁻¹ : SUnitDecay.SIdeleGroup F S) : SUnitDecay.SAdeleRing F S).2 v ∈ Bfin v := by
    have hpos : 0 < ‖(sIdeleFinCoord v g' : v.1.adicCompletion F)‖ :=
      norm_pos_iff.mpr (sIdeleFinCoord v g').ne_zero
    have hpos_g : 0 < ‖(sIdeleFinCoord v g : v.1.adicCompletion F)‖ :=
      norm_pos_iff.mpr (sIdeleFinCoord v g).ne_zero
    have hpos_u : 0 < FinitePlace.mk v.1 ((u : Fˣ) : F) :=
      FinitePlace.pos_iff.mpr (u : Fˣ).ne_zero
    have hnorm_g' : ‖(sIdeleFinCoord v g' : v.1.adicCompletion F)‖ =
        FinitePlace.mk v.1 ((u : Fˣ) : F) * ‖(sIdeleFinCoord v g : v.1.adicCompletion F)‖ := by
      rw [show sIdeleFinCoord v g' =
          sIdeleFinCoord v (SUnitDecay.sUnitEmbedding (S := S) u) * sIdeleFinCoord v g
        from map_mul _ _ _, Units.val_mul, norm_mul, coe_sIdeleFinCoord_sUnitEmbedding,
        norm_algebraMap_adicCompletion_eq_finitePlace]
    have habs : |Real.log ‖(sIdeleFinCoord v g' : v.1.adicCompletion F)‖| ≤ R := by
      have := hu_fin v.1 v.2
      rw [hnorm_g', Real.log_mul hpos_u.ne' hpos_g.ne']
      simpa [z', v.2, sub_neg_eq_add] using this
    rw [abs_le] at habs
    have hnorm_le : ‖(sIdeleFinCoord v g' : v.1.adicCompletion F)‖ ≤ Real.exp R :=
      (Real.log_le_iff_le_exp hpos).mp habs.2
    have hnorm_ge : Real.exp (-R) ≤ ‖(sIdeleFinCoord v g' : v.1.adicCompletion F)‖ :=
      (Real.le_log_iff_exp_le hpos).mp habs.1
    have hinv_norm : ‖((g'⁻¹ : SUnitDecay.SIdeleGroup F S) : SUnitDecay.SAdeleRing F S).2 v‖ =
        ‖(sIdeleFinCoord v g' : v.1.adicCompletion F)‖⁻¹ := by
      have hmul :
          (g'⁻¹ : SUnitDecay.SIdeleGroup F S).val.2 v *
            (sIdeleFinCoord v g' : v.1.adicCompletion F) = 1 := by
        rw [← coe_sIdeleFinCoord, map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hnm := congrArg norm hmul
      rw [norm_mul, norm_one] at hnm
      exact eq_inv_of_mul_eq_one_left hnm
    have hinv_le :
        ‖((g'⁻¹ : SUnitDecay.SIdeleGroup F S) : SUnitDecay.SAdeleRing F S).2 v‖ ≤ Real.exp R := by
      rw [hinv_norm, inv_le_comm₀ hpos (Real.exp_pos _), ← Real.exp_neg]
      exact hnorm_ge
    have hinv_ge :
        Real.exp (-R) ≤
          ‖((g'⁻¹ : SUnitDecay.SIdeleGroup F S) : SUnitDecay.SAdeleRing F S).2 v‖ := by
      rw [hinv_norm, Real.exp_neg]
      exact inv_anti₀ hpos hnorm_le
    refine ⟨⟨?_, ?_⟩, ⟨?_, hinv_ge⟩⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le
    · simpa [coe_sIdeleFinCoord] using hnorm_ge
    · simpa [Metric.mem_closedBall, dist_zero_right] using hinv_le
  exact ⟨⟨fun w _ ↦ (hmem_inf w).1, fun v _ ↦ (hmem_fin v).1⟩,
    ⟨fun w _ ↦ (hmem_inf w).2, fun v _ ↦ (hmem_fin v).2⟩⟩

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- **Compactness of the norm-one `S`-idele class group `J_{F,S}¹`**, forwarded from
`SUnitDecay.isCompact_sIdeleClassNormOne`. -/
theorem isCompact_sIdeleClassNormOne (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsCompact (sIdeleClassNormOne F S : Set (SUnitDecay.SIdeleClassGroup F S)) :=
  SUnitDecay.isCompact_sIdeleClassNormOne S

/-! ### Continuous 1-parameter subgroups `γ : ℝ>0 →ₜ* GL₁(𝔸_{F,S})` -/

/-- Convert a positive real `t > 0` to `ℝ≥0ˣ`. -/
def posRealToNNRealUnits (t : ℝ) (ht : 0 < t) : ℝ≥0ˣ :=
  Units.mk0 ⟨t, ht.le⟩ (fun h ↦ ht.ne' (congrArg Subtype.val h))

@[simp]
theorem coe_posRealToNNRealUnits (t : ℝ) (ht : 0 < t) :
    ((posRealToNNRealUnits t ht : ℝ≥0) : ℝ) = t :=
  (rfl)

@[simp]
theorem posRealToNNRealUnits_one : posRealToNNRealUnits 1 zero_lt_one = 1 :=
  Units.ext (NNReal.eq rfl)

/-- Continuous group isomorphism `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ` given by `s ↦ exp s`. -/
def mulRealEquivNNRealUnits : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ where
  toFun s := posRealToNNRealUnits (Real.exp (Multiplicative.toAdd s)) (Real.exp_pos _)
  invFun t := Multiplicative.ofAdd (Real.log (t : ℝ≥0))
  left_inv s := by
    change Multiplicative.ofAdd (Real.log (Real.exp (Multiplicative.toAdd s))) = s
    simp
  right_inv t := Units.ext (NNReal.eq (Real.exp_log (NNReal.coe_pos.mpr t.ne_zero.bot_lt)))
  map_mul' s₁ s₂ := Units.ext (NNReal.eq <| by
    change Real.exp (Multiplicative.toAdd s₁ + Multiplicative.toAdd s₂) =
      Real.exp (Multiplicative.toAdd s₁) * Real.exp (Multiplicative.toAdd s₂)
    exact Real.exp_add _ _)
  continuous_toFun := by
    refine Units.isInducing_embedProduct.continuous_iff.mpr (Continuous.prodMk ?_ ?_)
    · exact Continuous.subtype_mk (Real.continuous_exp.comp continuous_id) _
    · refine MulOpposite.continuous_op.comp (Continuous.subtype_mk ?_ _)
      exact (Real.continuous_exp.comp continuous_neg).congr fun s ↦ by
        change Real.exp (-(Multiplicative.toAdd s)) = ((Real.exp (Multiplicative.toAdd s))⁻¹ : ℝ)
        exact Real.exp_neg _
  continuous_invFun := Real.continuousOn_log.comp_continuous
    (NNReal.continuous_coe.comp Units.continuous_val)
    (fun t ↦ (NNReal.coe_pos.mpr t.ne_zero.bot_lt).ne')

@[simp]
theorem coe_mulRealEquivNNRealUnits (s : ℝ) :
    ((mulRealEquivNNRealUnits (Multiplicative.ofAdd s) : ℝ≥0) : ℝ) = Real.exp s :=
  (rfl)

@[simp]
theorem mulRealEquivNNRealUnits_symm_apply (t : ℝ≥0ˣ) :
    Multiplicative.toAdd (mulRealEquivNNRealUnits.symm t) = Real.log (t : ℝ≥0) :=
  (rfl)

/-- The positive reals `ℝ≥0ˣ` form a connected topological space, via `Real.exp : ℝ ≃ₜ ℝ≥0ˣ`. -/
scoped instance instConnectedSpaceNNRealUnits : ConnectedSpace ℝ≥0ˣ := by
  let e : ℝ ≃ₜ ℝ≥0ˣ :=
    { toFun := fun s ↦ mulRealEquivNNRealUnits (Multiplicative.ofAdd s)
      invFun := fun t ↦ Multiplicative.toAdd (mulRealEquivNNRealUnits.symm t)
      left_inv := fun s ↦ by
        change Multiplicative.toAdd (mulRealEquivNNRealUnits.symm
          (mulRealEquivNNRealUnits (Multiplicative.ofAdd s))) = s
        simp
      right_inv := fun t ↦ by
        exact mulRealEquivNNRealUnits.apply_symm_apply t
      continuous_toFun := mulRealEquivNNRealUnits.continuous.comp continuous_id
      continuous_invFun := mulRealEquivNNRealUnits.symm.continuous }
  exact e.connectedSpace_iff.mp inferInstance

/-- **Vanishing of finite components of 1-parameter subgroups.** Because every finite completion
`F_v` (`v ∈ S`) is totally disconnected while `ℝ>0` is connected, any continuous homomorphism
`γ : ℝ>0 →ₜ* GL₁(𝔸_{F,S})` is identically `1` at every finite place `v ∈ S`. -/
theorem oneParam_finite_eq_one {S : Finset (HeightOneSpectrum (𝓞 F))}
    (γ : ℝ≥0ˣ →ₜ* SUnitDecay.SIdeleGroup F S) (t : ℝ≥0ˣ) :
    sIdeleFin (γ t) = 1 := by
  have hconst : ∀ s : ℝ≥0ˣ, (sIdeleFin (γ s) : SLocalFiniteAdeleRing F S) =
      (sIdeleFin (γ 1) : SLocalFiniteAdeleRing F S) := by
    intro s
    have hcont : Continuous (fun r : ℝ≥0ˣ ↦ (sIdeleFin (γ r) : SLocalFiniteAdeleRing F S)) :=
      Units.continuous_val.comp (continuous_sIdeleFin.comp γ.continuous)
    have hconn : IsPreconnected (Set.range (fun r : ℝ≥0ˣ ↦
        (sIdeleFin (γ r) : SLocalFiniteAdeleRing F S))) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image _ hcont.continuousOn
    exact TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (Set.subset_univ _) hconn
      ⟨s, rfl⟩ ⟨1, rfl⟩
  exact Units.ext (by simpa using hconst t)

@[simp]
theorem oneParam_snd_eq_one {S : Finset (HeightOneSpectrum (𝓞 F))}
    (γ : ℝ≥0ˣ →ₜ* SUnitDecay.SIdeleGroup F S) (t : ℝ≥0ˣ) :
    (γ t : SUnitDecay.SAdeleRing F S).2 = 1 := by
  have h := congrArg Units.val (oneParam_finite_eq_one γ t)
  simpa using h

/-- Classification of continuous 1-parameter subgroups of `ℝˣ`: every continuous homomorphism
`φ : Multiplicative ℝ →ₜ* ℝˣ` has the form `s ↦ exp (s * a)` for a unique `a : ℝ`. -/
private theorem existsUnique_real_oneParam (φ : Multiplicative ℝ →ₜ* ℝˣ) :
    ∃! a : ℝ, ∀ s : ℝ, (φ (Multiplicative.ofAdd s) : ℝ) = Real.exp (s * a) := by
  let ι : ℝˣ →ₜ* ℂˣ :=
    { toMonoidHom := Units.map Complex.ofRealHom.toMonoidHom
      continuous_toFun := Complex.continuous_ofReal.units_map _ }
  obtain ⟨z, hz, hz_uniq⟩ := TauCeti.existsUnique_eq_expUnitHom_complex (ι.comp φ)
  have hreal (s : ℝ) : Complex.exp (s * z) = ((φ (Multiplicative.ofAdd s) : ℝ) : ℂ) := by
    have h := congrArg (fun ψ : Multiplicative ℝ →ₜ* ℂˣ ↦ (ψ (Multiplicative.ofAdd s) : ℂ)) hz
    rw [TauCeti.coe_expUnitHom_complex] at h
    exact h.symm
  have him : z.im = 0 := by
    by_contra hne
    have hsin := congrArg Complex.im (hreal (Real.pi / (2 * z.im)))
    simp only [Complex.ofReal_im, Complex.exp_im, Complex.mul_re, Complex.ofReal_re,
      zero_mul, sub_zero, Complex.mul_im, add_zero] at hsin
    have harg : Real.pi / (2 * z.im) * z.im = Real.pi / 2 := by field_simp
    rw [harg, Real.sin_pi_div_two, mul_one] at hsin
    exact (Real.exp_pos _).ne' hsin
  refine ⟨z.re, fun s ↦ ?_, fun a ha ↦ ?_⟩
  · have hre := congrArg Complex.re (hreal s)
    simp only [Complex.ofReal_re, Complex.exp_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.mul_im, him, mul_zero, add_zero, Real.cos_zero, mul_one] at hre
    exact hre.symm
  · have hcz : (a : ℂ) = z := by
      refine hz_uniq (a : ℂ) ?_
      ext s
      have hs := ha (Multiplicative.toAdd s)
      change ((φ s : ℝ) : ℂ) = (TauCeti.expUnitHom (a : ℂ) s : ℂ)
      rw [← ofAdd_toAdd s, TauCeti.coe_expUnitHom_complex, hs, ← Complex.ofReal_mul,
        Complex.ofReal_exp]
    exact (congrArg Complex.re hcz)

/-- Helper bundling the coordinate 1-parameter subgroup at a real infinite place `w`. -/
private def oneParamRealCoordHom {S : Finset (HeightOneSpectrum (𝓞 F))}
    (γ : ℝ≥0ˣ →ₜ* SUnitDecay.SIdeleGroup F S) (w : {w : InfinitePlace F // w.IsReal}) :
    Multiplicative ℝ →ₜ* ℝˣ where
  toMonoidHom :=
    (Units.map (Completion.continuousMulEquivRealOfIsReal w.2).toMonoidHom).comp
      ((sIdeleInfCoord w.1).comp (γ.toMonoidHom.comp mulRealEquivNNRealUnits.toMonoidHom))
  continuous_toFun :=
    ((Completion.continuousMulEquivRealOfIsReal w.2).continuous.units_map _).comp
      ((continuous_sIdeleInfCoord w.1).comp
        (γ.continuous.comp mulRealEquivNNRealUnits.continuous))

/-- Helper bundling the coordinate 1-parameter subgroup at a complex infinite place `w`. -/
private def oneParamComplexCoordHom {S : Finset (HeightOneSpectrum (𝓞 F))}
    (γ : ℝ≥0ˣ →ₜ* SUnitDecay.SIdeleGroup F S) (w : {w : InfinitePlace F // w.IsComplex}) :
    Multiplicative ℝ →ₜ* ℂˣ where
  toMonoidHom :=
    (Units.map (Completion.continuousMulEquivComplexOfIsComplex w.2).toMonoidHom).comp
      ((sIdeleInfCoord w.1).comp (γ.toMonoidHom.comp mulRealEquivNNRealUnits.toMonoidHom))
  continuous_toFun :=
    ((Completion.continuousMulEquivComplexOfIsComplex w.2).continuous.units_map _).comp
      ((continuous_sIdeleInfCoord w.1).comp
        (γ.continuous.comp mulRealEquivNNRealUnits.continuous))

/-- Real coordinate of the infinitesimal generator of `γ` at a real infinite place `w`. -/
def oneParamGenReal {S : Finset (HeightOneSpectrum (𝓞 F))}
    (γ : ℝ≥0ˣ →ₜ* SUnitDecay.SIdeleGroup F S) (w : {w : InfinitePlace F // w.IsReal}) : ℝ :=
  Classical.choose (existsUnique_real_oneParam (oneParamRealCoordHom γ w))

/-- Complex coordinate of the infinitesimal generator of `γ` at a complex infinite place `w`. -/
def oneParamGenComplex {S : Finset (HeightOneSpectrum (𝓞 F))}
    (γ : ℝ≥0ˣ →ₜ* SUnitDecay.SIdeleGroup F S) (w : {w : InfinitePlace F // w.IsComplex}) : ℂ :=
  Classical.choose (TauCeti.existsUnique_eq_expUnitHom_complex (oneParamComplexCoordHom γ w))

/-- The infinitesimal generator `A_γ ∈ mixedSpace F` of a continuous 1-parameter subgroup
`γ : ℝ>0 →ₜ* GL₁(𝔸_{F,S})`. -/
def oneParamGenerator {S : Finset (HeightOneSpectrum (𝓞 F))}
    (γ : ℝ≥0ˣ →ₜ* SUnitDecay.SIdeleGroup F S) : mixedSpace F :=
  (fun w ↦ oneParamGenReal γ w, fun w ↦ oneParamGenComplex γ w)

/-- Explicit formula for the real coordinates of `γ(t)` in `mixedSpace F`. -/
theorem oneParam_mixed_fst {S : Finset (HeightOneSpectrum (𝓞 F))}
    (γ : ℝ≥0ˣ →ₜ* SUnitDecay.SIdeleGroup F S) (t : ℝ≥0ˣ) (w : {w : InfinitePlace F // w.IsReal}) :
    (toMixedSpace (γ t : SUnitDecay.SAdeleRing F S)).1 w =
      Real.exp (Real.log (t : ℝ≥0) * (oneParamGenerator γ).1 w) := by
  have hspec :=
    (Classical.choose_spec (existsUnique_real_oneParam (oneParamRealCoordHom γ w))).1
      (Real.log (t : ℝ≥0))
  have hmul : mulRealEquivNNRealUnits (Multiplicative.ofAdd (Real.log (t : ℝ≥0))) = t :=
    Units.ext (NNReal.eq (Real.exp_log (NNReal.coe_pos.mpr t.ne_zero.bot_lt)))
  have hval : (toMixedSpace (γ t : SUnitDecay.SAdeleRing F S)).1 w =
      (oneParamRealCoordHom γ w (Multiplicative.ofAdd (Real.log (t : ℝ≥0))) : ℝ) := by
    change Completion.extensionEmbeddingOfIsReal w.2 ((γ t : SUnitDecay.SAdeleRing F S).1 w.1) =
      Completion.continuousMulEquivRealOfIsReal w.2
        (sIdeleInfCoord w.1
          (γ (mulRealEquivNNRealUnits (Multiplicative.ofAdd (Real.log (t : ℝ≥0))))) :
          w.1.Completion)
    rw [hmul, coe_sIdeleInfCoord, Completion.continuousMulEquivRealOfIsReal_apply]
  rw [hval]
  exact hspec

/-- Explicit formula for the complex coordinates of `γ(t)` in `mixedSpace F`. -/
theorem oneParam_mixed_snd {S : Finset (HeightOneSpectrum (𝓞 F))}
    (γ : ℝ≥0ˣ →ₜ* SUnitDecay.SIdeleGroup F S) (t : ℝ≥0ˣ)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    (toMixedSpace (γ t : SUnitDecay.SAdeleRing F S)).2 w =
      Complex.exp ((Real.log (t : ℝ≥0) : ℂ) * (oneParamGenerator γ).2 w) := by
  have hspec :=
    (Classical.choose_spec
      (TauCeti.existsUnique_eq_expUnitHom_complex (oneParamComplexCoordHom γ w))).1
  have hmul : mulRealEquivNNRealUnits (Multiplicative.ofAdd (Real.log (t : ℝ≥0))) = t :=
    Units.ext (NNReal.eq (Real.exp_log (NNReal.coe_pos.mpr t.ne_zero.bot_lt)))
  have hval : (toMixedSpace (γ t : SUnitDecay.SAdeleRing F S)).2 w =
      (oneParamComplexCoordHom γ w (Multiplicative.ofAdd (Real.log (t : ℝ≥0))) : ℂ) := by
    change Completion.extensionEmbedding w.1 ((γ t : SUnitDecay.SAdeleRing F S).1 w.1) =
      Completion.continuousMulEquivComplexOfIsComplex w.2
        (sIdeleInfCoord w.1
          (γ (mulRealEquivNNRealUnits (Multiplicative.ofAdd (Real.log (t : ℝ≥0))))) :
          w.1.Completion)
    rw [hmul, coe_sIdeleInfCoord, Completion.continuousMulEquivComplexOfIsComplex_apply]
  rw [hval]
  have h2 := congrArg (fun ψ : Multiplicative ℝ →ₜ* ℂˣ ↦
      (ψ (Multiplicative.ofAdd (Real.log (t : ℝ≥0))) : ℂ)) hspec
  rw [TauCeti.coe_expUnitHom_complex] at h2
  exact h2

/-- The curve `t ↦ toMixedSpace (γ (posRealToNNRealUnits t _))` expressed via exponentials so it
is defined for all `t : ℝ` and smooth on `t > 0`. -/
def oneParamMixedCurve {S : Finset (HeightOneSpectrum (𝓞 F))}
    (γ : ℝ≥0ˣ →ₜ* SUnitDecay.SIdeleGroup F S) (t : ℝ) : mixedSpace F :=
  (fun w ↦ Real.exp (Real.log t * (oneParamGenerator γ).1 w),
   fun w ↦ Complex.exp ((Real.log t : ℂ) * (oneParamGenerator γ).2 w))

theorem oneParamMixedCurve_eq_toMixedSpace {S : Finset (HeightOneSpectrum (𝓞 F))}
    (γ : ℝ≥0ˣ →ₜ* SUnitDecay.SIdeleGroup F S) {t : ℝ} (ht : 0 < t) :
    oneParamMixedCurve γ t =
      toMixedSpace (γ (posRealToNNRealUnits t ht) : SUnitDecay.SAdeleRing F S) := by
  ext w
  · simp [oneParamMixedCurve, oneParam_mixed_fst]
  · simp [oneParamMixedCurve, oneParam_mixed_snd]

@[simp]
theorem oneParamMixedCurve_one {S : Finset (HeightOneSpectrum (𝓞 F))}
    (γ : ℝ≥0ˣ →ₜ* SUnitDecay.SIdeleGroup F S) :
    oneParamMixedCurve γ 1 = 1 := by
  ext w <;> simp [oneParamMixedCurve]

/-- Derivative of `oneParamMixedCurve γ` at any `t > 0`:
`d/dt (γ_∞(t)) = t⁻¹ • (oneParamGenerator γ * γ_∞(t))`. -/
theorem hasDerivAt_oneParamMixedCurve {S : Finset (HeightOneSpectrum (𝓞 F))}
    (γ : ℝ≥0ˣ →ₜ* SUnitDecay.SIdeleGroup F S) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (oneParamMixedCurve γ)
      (t⁻¹ • (oneParamGenerator γ * oneParamMixedCurve γ t)) t := by
  classical
  have ht0 : t ≠ 0 := ht.ne'
  have hf1 : HasDerivAt (fun s : ℝ ↦ (oneParamMixedCurve γ s).1)
      ((t⁻¹ • (oneParamGenerator γ * oneParamMixedCurve γ t)).1) t := by
    rw [hasDerivAt_pi]
    intro w
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log s * (oneParamGenerator γ).1 w)
        (t⁻¹ * (oneParamGenerator γ).1 w) t :=
      (Real.hasDerivAt_log ht0).mul_const _
    have hexp := hlog.exp
    refine hexp.congr_deriv ?_
    change rexp (Real.log t * (oneParamGenerator γ).1 w) * (t⁻¹ * (oneParamGenerator γ).1 w) =
      t⁻¹ * ((oneParamGenerator γ).1 w * rexp (Real.log t * (oneParamGenerator γ).1 w))
    ring
  have hf2 : HasDerivAt (fun s : ℝ ↦ (oneParamMixedCurve γ s).2)
      ((t⁻¹ • (oneParamGenerator γ * oneParamMixedCurve γ t)).2) t := by
    rw [hasDerivAt_pi]
    intro w
    have hlog : HasDerivAt (fun s : ℝ ↦ ((Real.log s : ℝ) : ℂ) * (oneParamGenerator γ).2 w)
        ((t⁻¹ : ℂ) * (oneParamGenerator γ).2 w) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ((Real.log s : ℝ) : ℂ)) (t⁻¹ : ℂ) t := by
        simpa using (Real.hasDerivAt_log ht0).ofReal_comp
      exact h1.mul_const _
    have hexp : HasDerivAt
        (fun s : ℝ ↦ Complex.exp ((Real.log s : ℂ) * (oneParamGenerator γ).2 w))
        (Complex.exp ((Real.log t : ℂ) * (oneParamGenerator γ).2 w) *
          ((t⁻¹ : ℂ) * (oneParamGenerator γ).2 w)) t :=
      hlog.cexp
    refine hexp.congr_deriv ?_
    change Complex.exp ((Real.log t : ℂ) * (oneParamGenerator γ).2 w) *
        ((t⁻¹ : ℂ) * (oneParamGenerator γ).2 w) =
      ((t⁻¹ : ℝ) : ℂ) * ((oneParamGenerator γ).2 w *
        Complex.exp ((Real.log t : ℂ) * (oneParamGenerator γ).2 w))
    push_cast
    ring
  exact hf1.prodMk hf2

/-- At `t = 1`, `oneParamMixedCurve γ` has derivative `oneParamGenerator γ`. -/
theorem hasDerivAt_oneParamMixedCurve_one {S : Finset (HeightOneSpectrum (𝓞 F))}
    (γ : ℝ≥0ˣ →ₜ* SUnitDecay.SIdeleGroup F S) :
    HasDerivAt (oneParamMixedCurve γ) (oneParamGenerator γ) 1 := by
  simpa using hasDerivAt_oneParamMixedCurve γ zero_lt_one

/-- Infinite coordinate of `SUnitDecay.sIdeleNormSection` at its own place `w`. -/
theorem coe_sIdeleInfCoord_sIdeleNormSection_same (S : Finset (HeightOneSpectrum (𝓞 F)))
    (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    (sIdeleInfCoord w (SUnitDecay.sIdeleNormSection (S := S) w t) : w.Completion) =
      (completionNormSection w t : w.Completion) := by
  rw [sIdeleInfCoord, SUnitDecay.sIdeleInfiniteCoord_sIdeleNormSection_self]

/-- Infinite coordinate of `SUnitDecay.sIdeleNormSection` at a distinct place `w' ≠ w`. -/
theorem coe_sIdeleInfCoord_sIdeleNormSection_ne (S : Finset (HeightOneSpectrum (𝓞 F)))
    {w w' : InfinitePlace F} (hw : w' ≠ w) (t : ℝ≥0ˣ) :
    (sIdeleInfCoord w' (SUnitDecay.sIdeleNormSection (S := S) w t) : w'.Completion) = 1 := by
  rw [sIdeleInfCoord, SUnitDecay.sIdeleInfiniteCoord_sIdeleNormSection_ne hw, Units.val_one]

/-- The Minkowski mixed-space norm at an infinite place `w` equals the completion norm `‖x.1 w‖`. -/
theorem normAtPlace_toMixedSpace {S : Finset (HeightOneSpectrum (𝓞 F))}
    (w : InfinitePlace F) (x : SUnitDecay.SAdeleRing F S) :
    normAtPlace w (toMixedSpace x) = ‖x.1 w‖ := by
  rw [toMixedSpace, InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  by_cases hw : w.IsReal
  · rw [normAtPlace_apply_of_isReal hw]
    exact (Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero (map_zero _)
      (x.1 w)
  · have hwc : w.IsComplex := not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hwc]
    exact (Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) (x.1 w)

end NumberField.AdelicTheta
