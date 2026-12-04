module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Distance
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Pullback

import PaperLib.MeasureTheory.Measure.Atomless
import PaperLib.MeasureTheory.Measure.AtomlessBorelIsomorphism
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Combinatorics.DenseGraphLimits.AEEqFun.Basic
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Triangle
import TauCeti.Combinatorics.DenseGraphLimits.Kernel.CutNorm

/-!
# Almost Measure-Preserving Graphon Pullbacks and Interval Scaling

Pulling back a graphon `U` on `(Ω, μ)` along a map `φ : Ω' → Ω` that is almost measure preserving
(`φ_* μ' ≪ μ` with `d(φ_* μ')/dμ ≤ 1 + ε` `μ`-a.e.) preserves measurable graphon representatives
up to null sets and distorts the cut distance by at most `2 * ε`. The metric bound is proved on
`(Ω × ℝ, μ ⊗ vol)` by comparing `Ω × [0, 1)` against `{(x, t) | 0 ≤ t < D(x)}` for a Borel
representative `D` of `d(φ_* μ')/dμ`, gluing the identity on their intersection with an atomless
standard Borel isomorphism between their symmetric differences.

## Main declarations

- `DenseGraphLimits.nullMeasurable_uncurry_comap_of_aemeasurable`,
  `DenseGraphLimits.nullMeasurable_uncurry_comap`,
  `DenseGraphLimits.exists_graphon_ae_eq_of_nullMeasurable_ae`,
  `DenseGraphLimits.exists_graphon_ae_eq_of_nullMeasurable`,
  `DenseGraphLimits.exists_graphon_ae_eq_comap_of_nullMeasurable`: null-measurable pullback
  stability and canonical Borel graphon representatives.
- `DenseGraphLimits.cutDist_comap_le_of_rnDeriv_le`,
  `DenseGraphLimits.cutDist_comap_ae_eq_le_of_rnDeriv_le`,
  `DenseGraphLimits.cutDist_comap_mk_le_of_rnDeriv_le`,
  `DenseGraphLimits.cutDist_comap_nullMeasurable_le_of_rnDeriv_le`,
  `DenseGraphLimits.cutDist_le_of_aeEq_comap_of_rnDeriv_le`,
  `DenseGraphLimits.cutDist_comap_eq_zero_of_rnDeriv_le_one`: quantitative `2 * ε` pullback bound.
- `DenseGraphLimits.cutDist_comap_subtype_le`: subspace-deletion bound on standard Borel spaces.
- `DenseGraphLimits.scaleMap`, `DenseGraphLimits.map_volume_scaleMap`,
  `DenseGraphLimits.cutDist_comap_scale_le`, `DenseGraphLimits.cutDist_comap_scale_one`:
  unit-interval contraction `x ↦ s * x`, its `2 * (s⁻¹ - 1)` bound, and sharp `s = 1` equality.

## References

- L. Lovász, *Large Networks and Graph Limits*, AMS Colloquium Publications 60 (2012), §13.1.
- D. L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser, 2013, Propositions 1.5.2 and 2.2.5.
-/

public section

noncomputable section

open MeasureTheory Filter Set Function TauCeti.DenseGraphLimits
open scoped ENNReal unitInterval

namespace DenseGraphLimits

/-! ### Null-measurable composition and canonical graphon representatives -/

section NullMeasurableComap

/-- Pulling back a `NullMeasurable` two-variable real function along an `AEMeasurable` map `φ`
whose pushforward is absolutely continuous with respect to `μ` preserves null-measurability on the
product measure `μ'.prod μ'`. -/
theorem nullMeasurable_uncurry_comap_of_aemeasurable {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [SFinite μ] [SFinite μ'] {U : Ω → Ω → ℝ}
    (hU : NullMeasurable (Function.uncurry U) (μ.prod μ))
    {φ : Ω' → Ω} (hφ : AEMeasurable φ μ') (hac : μ'.map φ ≪ μ) :
    NullMeasurable (fun p : Ω' × Ω' ↦ U (φ p.1) (φ p.2)) (μ'.prod μ') := by
  let ψ : Ω' → Ω := hφ.mk φ
  have hψm : Measurable ψ := hφ.measurable_mk
  have hψae : φ =ᵐ[μ'] ψ := hφ.ae_eq_mk
  have hV_aem := hU.aemeasurable
  let V : Ω × Ω → ℝ := hV_aem.mk (Function.uncurry U)
  have hprod_ac : (μ'.prod μ').map (Prod.map ψ ψ) ≪ μ.prod μ := by
    rw [← Measure.map_prod_map μ' μ' hψm hψm, Measure.map_congr hψae.symm]
    exact hac.prod hac
  have hV_comp_ae : (fun p : Ω' × Ω' ↦ V (ψ p.1, ψ p.2)) =ᵐ[μ'.prod μ']
      fun p : Ω' × Ω' ↦ U (ψ p.1) (ψ p.2) :=
    ae_of_ae_map (hψm.prodMap hψm).aemeasurable (hprod_ac.ae_eq hV_aem.ae_eq_mk.symm)
  have hfull_ae : (fun p : Ω' × Ω' ↦ V (ψ p.1, ψ p.2)) =ᵐ[μ'.prod μ']
      fun p : Ω' × Ω' ↦ U (φ p.1) (φ p.2) := by
    filter_upwards [hV_comp_ae, Measure.quasiMeasurePreserving_fst.ae hψae,
      Measure.quasiMeasurePreserving_snd.ae hψae] with p hp h1 h2
    rw [hp, h1, h2]
  exact (hV_aem.measurable_mk.comp (hψm.prodMap hψm)).nullMeasurable.congr hfull_ae

/-- Pulling back a `NullMeasurable` two-variable real function along a `NullMeasurable` map `φ`
into a countably generated measurable space whose pushforward is absolutely continuous with respect
to `μ` preserves null-measurability on `μ'.prod μ'`. -/
theorem nullMeasurable_uncurry_comap {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [SFinite μ] [SFinite μ'] {U : Ω → Ω → ℝ}
    (hU : NullMeasurable (Function.uncurry U) (μ.prod μ))
    {φ : Ω' → Ω} (hφ : NullMeasurable φ μ') (hac : μ'.map φ ≪ μ) :
    NullMeasurable (fun p : Ω' × Ω' ↦ U (φ p.1) (φ p.2)) (μ'.prod μ') :=
  nullMeasurable_uncurry_comap_of_aemeasurable hU hφ.aemeasurable hac

/-- Every `(μ.prod μ)`-a.e. symmetric, `(μ.prod μ)`-a.e. `[0, 1]`-valued `NullMeasurable`
function `U : Ω → Ω → ℝ` agrees `(μ.prod μ)`-a.e. with a canonical Borel `Graphon Ω μ`. -/
theorem exists_graphon_ae_eq_of_nullMeasurable_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → Ω → ℝ}
    (hU : NullMeasurable (Function.uncurry U) (μ.prod μ))
    (hsymm : ∀ᵐ p ∂(μ.prod μ), U p.1 p.2 = U p.2 p.1)
    (hmem : ∀ᵐ p ∂(μ.prod μ), U p.1 p.2 ∈ Set.Icc (0 : ℝ) 1) :
    ∃ W : Graphon Ω μ, ∀ᵐ p ∂(μ.prod μ), W p.1 p.2 = U p.1 p.2 := by
  have hVaem := hU.aemeasurable
  let V : Ω → Ω → ℝ := Function.curry (hVaem.mk (Function.uncurry U))
  have hVm : Measurable (Function.uncurry V) := by
    simpa only [V, Function.uncurry_curry] using hVaem.measurable_mk
  have hVae : Function.uncurry U =ᵐ[μ.prod μ] Function.uncurry V := by
    simpa only [V, Function.uncurry_curry] using hVaem.ae_eq_mk
  have hVswap : (fun p : Ω × Ω ↦ V p.2 p.1) =ᵐ[μ.prod μ] fun p ↦ U p.2 p.1 :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hVae.symm
  refine ⟨Graphon.clampSymm μ V hVm, ?_⟩
  filter_upwards [hVae, hVswap, hsymm, hmem] with p hp hps hUs hUm
  have hp' : U p.1 p.2 = V p.1 p.2 := hp
  have hVs : V p.1 p.2 = V p.2 p.1 := by rw [← hp', hUs, hps]
  exact (Graphon.clampSymm_apply_of_symm_of_mem μ V hVm hVs (hp' ▸ hUm)).trans hp'.symm

/-- Every pointwise symmetric, `[0, 1]`-valued `NullMeasurable` function `U : Ω → Ω → ℝ` agrees
`(μ.prod μ)`-almost everywhere with a canonical Borel `Graphon Ω μ`. -/
theorem exists_graphon_ae_eq_of_nullMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → Ω → ℝ}
    (hU : NullMeasurable (Function.uncurry U) (μ.prod μ))
    (hsymm : ∀ x y, U x y = U y x) (hmem : ∀ x y, U x y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ W : Graphon Ω μ, ∀ᵐ p ∂(μ.prod μ), W p.1 p.2 = U p.1 p.2 :=
  exists_graphon_ae_eq_of_nullMeasurable_ae hU
    (ae_of_all _ fun p ↦ hsymm p.1 p.2) (ae_of_all _ fun p ↦ hmem p.1 p.2)

/-- Pulling back a `Graphon Ω μ` along a `NullMeasurable` map `φ : Ω' → Ω` into a countably
generated space with `μ'.map φ ≪ μ` agrees `(μ'.prod μ')`-almost everywhere with a canonical Borel
`Graphon Ω' μ'`. -/
theorem exists_graphon_ae_eq_comap_of_nullMeasurable {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (U : Graphon Ω μ) {φ : Ω' → Ω} (hφ : NullMeasurable φ μ') (hac : μ'.map φ ≪ μ) :
    ∃ W : Graphon Ω' μ', ∀ᵐ p ∂(μ'.prod μ'), W p.1 p.2 = U (φ p.1) (φ p.2) :=
  exists_graphon_ae_eq_of_nullMeasurable
    (nullMeasurable_uncurry_comap U.measurable.nullMeasurable hφ hac)
    (fun x y ↦ U.symm (φ x) (φ y)) (fun x y ↦ U.mem_Icc (φ x) (φ y))

end NullMeasurableComap

/-! ### Cut distance under almost measure-preserving maps -/

section AlmostMeasurePreserving

private def retypeGraphon {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (U : Graphon Ω μ) (ν : Measure Ω) [IsProbabilityMeasure ν] :
    Graphon Ω ν where
  toSymmKernel := SymmKernel.mk U U.symm U.measurable U.exists_bound
  mem01' x y := U.mem_Icc x y

private lemma retypeGraphon_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (U : Graphon Ω μ) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (x y : Ω) : retypeGraphon U ν x y = U x y := rfl

private lemma measurableSet_sub_region {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → ℝ} (hg : Measurable g) :
    MeasurableSet {p : Ω × ℝ | 0 ≤ p.2 ∧ p.2 < g p.1} := by
  simpa only [mem_Ico, mem_univ, true_and] using
    measurableSet_region_between_co (measurable_const (a := (0 : ℝ))) hg MeasurableSet.univ

private lemma prod_volume_sub_region_inter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℝ} (hg : Measurable g) {A : Set Ω} (hA : MeasurableSet A) :
    (μ.prod (volume : Measure ℝ)) ({p : Ω × ℝ | 0 ≤ p.2 ∧ p.2 < g p.1} ∩ Prod.fst ⁻¹' A) =
      (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) A := by
  have hS_eq : {p : Ω × ℝ | 0 ≤ p.2 ∧ p.2 < g p.1} ∩ Prod.fst ⁻¹' A =
      {p : Ω × ℝ | p.1 ∈ A ∧ p.2 ∈ Ico 0 (g p.1)} := by
    ext p; simp [mem_Ico, and_comm, and_left_comm]
  have hSm : MeasurableSet {p : Ω × ℝ | p.1 ∈ A ∧ p.2 ∈ Ico 0 (g p.1)} :=
    measurableSet_region_between_co measurable_const hg hA
  rw [hS_eq, Measure.prod_apply hSm, withDensity_apply _ hA]
  have hslice : (fun x ↦ (volume : Measure ℝ)
        (Prod.mk x ⁻¹' {p : Ω × ℝ | p.1 ∈ A ∧ p.2 ∈ Ico 0 (g p.1)})) =
      A.indicator (fun x ↦ ENNReal.ofReal (g x)) := by
    funext x; by_cases hx : x ∈ A
    · have hpre : Prod.mk x ⁻¹' {p : Ω × ℝ | p.1 ∈ A ∧ p.2 ∈ Ico 0 (g p.1)} = Ico 0 (g x) := by
        ext y; simp [hx]
      rw [hpre, Real.volume_Ico, sub_zero, indicator_of_mem hx]
    · have hpre : Prod.mk x ⁻¹' {p : Ω × ℝ | p.1 ∈ A ∧ p.2 ∈ Ico 0 (g p.1)} = ∅ := by
        ext y; simp [hx]
      rw [hpre, measure_empty, indicator_of_notMem hx]
  rw [hslice, lintegral_indicator hA]

private lemma measurePreserving_fst_comap_sub_region {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℝ} (hg : Measurable g) :
    let S : Set (Ω × ℝ) := {p : Ω × ℝ | 0 ≤ p.2 ∧ p.2 < g p.1}
    MeasurePreserving (Prod.fst ∘ (Subtype.val : S → Ω × ℝ))
      ((μ.prod (volume : Measure ℝ)).comap Subtype.val)
      (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
  intro S
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_sub_region hg)
  refine ⟨measurable_fst.comp measurable_subtype_coe, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_fst.comp measurable_subtype_coe) hA, hemb.comap_apply]
  have himg : (Subtype.val : S → Ω × ℝ) '' ((Prod.fst ∘ Subtype.val) ⁻¹' A) =
      S ∩ Prod.fst ⁻¹' A := by
    ext p; exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ ⟨q.2, hq⟩, fun ⟨hpS, hpA⟩ ↦ ⟨⟨p, hpS⟩, hpA, rfl⟩⟩
  rw [himg]; exact prod_volume_sub_region_inter hg hA

private lemma exists_measurableEquiv_glue_on_inter {α : Type*} [MeasurableSpace α]
    (P : Measure α) {Ω₁ ΩD : Set α} (hΩ₁m : MeasurableSet Ω₁) (hΩDm : MeasurableSet ΩD)
    (e₀ : ↥(ΩD \ (Ω₁ ∩ ΩD)) ≃ᵐ ↥(Ω₁ \ (Ω₁ ∩ ΩD)))
    (he₀ : MeasurePreserving e₀ (P.comap Subtype.val) (P.comap Subtype.val)) :
    ∃ ψ : ΩD ≃ᵐ Ω₁, MeasurePreserving ψ (P.comap Subtype.val) (P.comap Subtype.val) ∧
      ∀ p : ΩD, p.1 ∈ Ω₁ ∩ ΩD → (ψ p).1 = p.1 := by
  classical
  let X : Set α := Ω₁ ∩ ΩD
  let A : Set α := ΩD \ X
  let A' : Set α := Ω₁ \ X
  have hXm := hΩ₁m.inter hΩDm
  have hAm := hΩDm.diff hXm
  have hA'm := hΩ₁m.diff hXm
  let DX : Set ΩD := Subtype.val ⁻¹' X
  let OX : Set Ω₁ := Subtype.val ⁻¹' X
  have hDXm : MeasurableSet DX := measurable_subtype_coe hXm
  have hOXm : MeasurableSet OX := measurable_subtype_coe hXm
  let fDX : DX → Ω₁ := fun p ↦ ⟨p.1.1, p.2.1⟩
  let gDX : (DXᶜ : Set ΩD) → Ω₁ := fun p ↦
    ⟨(e₀ ⟨p.1.1, p.1.2, p.2⟩).1, (e₀ ⟨p.1.1, p.1.2, p.2⟩).2.1⟩
  let fOX : OX → ΩD := fun q ↦ ⟨q.1.1, q.2.2⟩
  let gOX : (OXᶜ : Set Ω₁) → ΩD := fun q ↦
    ⟨(e₀.symm ⟨q.1.1, q.1.2, q.2⟩).1, (e₀.symm ⟨q.1.1, q.1.2, q.2⟩).2.1⟩
  let ψ_to : ΩD → Ω₁ := fun p ↦ if hp : p ∈ DX then fDX ⟨p, hp⟩ else gDX ⟨p, hp⟩
  let ψ_inv : Ω₁ → ΩD := fun q ↦ if hq : q ∈ OX then fOX ⟨q, hq⟩ else gOX ⟨q, hq⟩
  have hψ_to_mem (p : ΩD) (hp : p.1 ∈ X) : ψ_to p = ⟨p.1, hp.1⟩ := dite_eq_left (hp : p ∈ DX)
  have hψ_to_notMem (p : ΩD) (hp : p.1 ∉ X) :
      ψ_to p = ⟨(e₀ ⟨p.1, p.2, hp⟩).1, (e₀ ⟨p.1, p.2, hp⟩).2.1⟩ := dite_eq_right (hp : p ∉ DX)
  have hψ_inv_mem (q : Ω₁) (hq : q.1 ∈ X) : ψ_inv q = ⟨q.1, hq.2⟩ := dite_eq_left (hq : q ∈ OX)
  have hψ_inv_notMem (q : Ω₁) (hq : q.1 ∉ X) :
      ψ_inv q = ⟨(e₀.symm ⟨q.1, q.2, hq⟩).1, (e₀.symm ⟨q.1, q.2, hq⟩).2.1⟩ :=
    dite_eq_right (hq : q ∉ OX)
  have hψ_left : LeftInverse ψ_inv ψ_to := fun p ↦ by
    by_cases hp : p.1 ∈ X
    · rw [hψ_to_mem p hp, hψ_inv_mem _ hp]
    · have hy_not : (e₀ ⟨p.1, p.2, hp⟩).1 ∉ X := (e₀ ⟨p.1, p.2, hp⟩).2.2
      rw [hψ_to_notMem p hp, hψ_inv_notMem _ hy_not]
      refine Subtype.ext ?_; dsimp only
      rw [show (⟨(e₀ ⟨p.1, p.2, hp⟩).1, (e₀ ⟨p.1, p.2, hp⟩).2.1, hy_not⟩ : A') =
          e₀ ⟨p.1, p.2, hp⟩ from rfl, e₀.symm_apply_apply]
  have hψ_right : RightInverse ψ_inv ψ_to := fun q ↦ by
    by_cases hq : q.1 ∈ X
    · rw [hψ_inv_mem q hq, hψ_to_mem _ hq]
    · have hx_not : (e₀.symm ⟨q.1, q.2, hq⟩).1 ∉ X := (e₀.symm ⟨q.1, q.2, hq⟩).2.2
      rw [hψ_inv_notMem q hq, hψ_to_notMem _ hx_not]
      refine Subtype.ext ?_; dsimp only
      rw [show (⟨(e₀.symm ⟨q.1, q.2, hq⟩).1, (e₀.symm ⟨q.1, q.2, hq⟩).2.1, hx_not⟩ : A) =
          e₀.symm ⟨q.1, q.2, hq⟩ from rfl, e₀.apply_symm_apply]
  have hψ_to_m : Measurable ψ_to := Measurable.dite (f := fDX) (g := gDX)
    ((measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk)
    ((measurable_subtype_coe.comp (e₀.measurable.comp
      ((measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk))).subtype_mk) hDXm
  have hψ_inv_m : Measurable ψ_inv := Measurable.dite (f := fOX) (g := gOX)
    ((measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk)
    ((measurable_subtype_coe.comp (e₀.symm.measurable.comp
      ((measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk))).subtype_mk) hOXm
  let ψ : ΩD ≃ᵐ Ω₁ := ⟨⟨ψ_to, ψ_inv, hψ_left, hψ_right⟩, hψ_to_m, hψ_inv_m⟩
  have hψ_mp : MeasurePreserving ψ (P.comap Subtype.val) (P.comap Subtype.val) := by
    refine ⟨ψ.measurable, ?_⟩
    ext B hBm
    rw [Measure.map_apply ψ.measurable hBm, ← measure_inter_add_sdiff (ψ ⁻¹' B) hDXm,
      ← measure_inter_add_sdiff B hOXm]
    have hembD := MeasurableEmbedding.subtype_coe hΩDm
    have hemb₁ := MeasurableEmbedding.subtype_coe hΩ₁m
    have hembA := MeasurableEmbedding.subtype_coe hAm
    have hembA' := MeasurableEmbedding.subtype_coe hA'm
    have h1 : (P.comap Subtype.val) (ψ ⁻¹' B ∩ DX) = (P.comap Subtype.val) (B ∩ OX) := by
      rw [hembD.comap_apply, hemb₁.comap_apply]; congr 1; ext p; constructor
      · rintro ⟨⟨x, hxD⟩, ⟨hxB, hxX⟩, rfl⟩
        exact ⟨⟨x, hxX.1⟩, ⟨hψ_to_mem ⟨x, hxD⟩ hxX ▸ hxB, hxX⟩, rfl⟩
      · rintro ⟨⟨x, hx₁⟩, ⟨hxB, hxX⟩, rfl⟩
        refine ⟨⟨x, hxX.2⟩, ⟨?_, hxX⟩, rfl⟩
        change ψ_to ⟨x, hxX.2⟩ ∈ B; rwa [hψ_to_mem ⟨x, hxX.2⟩ hxX]
    have h2 : (P.comap Subtype.val) (ψ ⁻¹' B \ DX) = (P.comap Subtype.val) (B \ OX) := by
      let BA' : Set A' := Subtype.val ⁻¹' (Subtype.val '' B ∩ A')
      have hBA'm : MeasurableSet BA' :=
        measurable_subtype_coe ((hemb₁.measurableSet_image.mpr hBm).inter hA'm)
      have hLHS : (P.comap Subtype.val) (e₀ ⁻¹' BA') = (P.comap Subtype.val) (ψ ⁻¹' B \ DX) := by
        rw [hembA.comap_apply, hembD.comap_apply]; congr 1; ext p; constructor
        · rintro ⟨⟨x, hxA⟩, hxBA', rfl⟩
          obtain ⟨q, hqB, hqe⟩ := hxBA'.1
          have hqeq : ψ ⟨x, hxA.1⟩ = q :=
            Subtype.ext ((congrArg Subtype.val (hψ_to_notMem ⟨x, hxA.1⟩ hxA.2)).trans hqe.symm)
          refine ⟨⟨x, hxA.1⟩, ⟨?_, hxA.2⟩, rfl⟩
          change ψ ⟨x, hxA.1⟩ ∈ B; rwa [hqeq]
        · rintro ⟨⟨x, hxD⟩, ⟨hxB, hxX⟩, rfl⟩
          refine ⟨⟨x, hxD, hxX⟩, ⟨⟨ψ ⟨x, hxD⟩, hxB, ?_⟩, (e₀ ⟨x, hxD, hxX⟩).2⟩, rfl⟩
          exact congrArg Subtype.val (hψ_to_notMem ⟨x, hxD⟩ hxX)
      have hRHS : (P.comap Subtype.val) BA' = (P.comap Subtype.val) (B \ OX) := by
        rw [hembA'.comap_apply, hemb₁.comap_apply]; congr 1; ext p; constructor
        · rintro ⟨⟨x, hxA'⟩, ⟨⟨⟨y, hy₁⟩, hyB, rfl⟩, _⟩, rfl⟩
          exact ⟨⟨y, hy₁⟩, ⟨hyB, hxA'.2⟩, rfl⟩
        · rintro ⟨⟨x, hx₁⟩, ⟨hxB, hxX⟩, rfl⟩
          exact ⟨⟨x, hx₁, hxX⟩, ⟨⟨⟨x, hx₁⟩, hxB, rfl⟩, hx₁, hxX⟩, rfl⟩
      rw [← hLHS, ← hRHS, he₀.measure_preimage hBA'm.nullMeasurableSet]
    rw [h1, h2]
  exact ⟨ψ, hψ_mp, fun p hp ↦ congrArg Subtype.val (hψ_to_mem p hp)⟩

/-- **Almost measure-preserving pullback bound**: if `φ : Ω' → Ω` is measurable, pushes `μ'`
forward to a measure `μ'.map φ ≪ μ` whose Radon–Nikodym derivative satisfies
`(μ'.map φ).rnDeriv μ ≤ ENNReal.ofReal (1 + ε)` `μ`-almost everywhere (for `ε ≥ 0`), and `μ` is a
standard Borel probability measure, then `cutDist U (U.comap φ hφ μ') ≤ 2 * ε`. -/
theorem cutDist_comap_le_of_rnDeriv_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (U : Graphon Ω μ) {φ : Ω' → Ω} (hφ : Measurable φ) (hac : μ'.map φ ≪ μ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hrn : ∀ᵐ x ∂μ, (μ'.map φ).rnDeriv μ x ≤ ENNReal.ofReal (1 + ε)) :
    cutDist U (U.comap φ hφ μ') ≤ 2 * ε := by
  classical
  let μφ : Measure Ω := μ'.map φ
  have hμφ_prob : IsProbabilityMeasure μφ :=
    ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let f : Ω → ℝ≥0∞ := μφ.rnDeriv μ
  have hf_meas : Measurable f := Measure.measurable_rnDeriv μφ μ
  let D : Ω → ℝ := fun x ↦ if f x ≤ ENNReal.ofReal (1 + ε) then (f x).toReal else 1
  have hDm : Measurable D := Measurable.ite (measurableSet_le hf_meas measurable_const)
    hf_meas.ennreal_toReal measurable_const
  have hD_le : ∀ x, D x ≤ 1 + ε := fun x ↦ by
    dsimp only [D]; split_ifs with hfx
    · have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfx
      rwa [ENNReal.toReal_ofReal (by linarith)] at h1
    · linarith
  have hD_ae : (fun x ↦ ENNReal.ofReal (D x)) =ᵐ[μ] f := by
    filter_upwards [hrn] with x hx
    dsimp only [D, f, μφ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    exact ENNReal.ofReal_toReal (lt_of_le_of_lt hx ENNReal.ofReal_lt_top).ne
  have hwd_eq : μ.withDensity (fun x ↦ ENNReal.ofReal (D x)) = μφ :=
    (withDensity_congr_ae hD_ae).trans (Measure.withDensity_rnDeriv_eq μφ μ hac)
  let P : Measure (Ω × ℝ) := μ.prod (volume : Measure ℝ)
  let Ω₁ : Set (Ω × ℝ) := {p : Ω × ℝ | 0 ≤ p.2 ∧ p.2 < 1}
  let ΩD : Set (Ω × ℝ) := {p : Ω × ℝ | 0 ≤ p.2 ∧ p.2 < D p.1}
  have hΩ₁m : MeasurableSet Ω₁ := measurableSet_sub_region measurable_const
  have hΩDm := measurableSet_sub_region hDm
  have hmp₁ : MeasurePreserving (Prod.fst ∘ (Subtype.val : Ω₁ → Ω × ℝ))
      (P.comap Subtype.val) μ := by
    simpa [P, Ω₁, ENNReal.ofReal_one, withDensity_one] using
      measurePreserving_fst_comap_sub_region (μ := μ) (g := fun _ : Ω ↦ (1 : ℝ)) measurable_const
  have hmpD : MeasurePreserving (Prod.fst ∘ (Subtype.val : ΩD → Ω × ℝ))
      (P.comap Subtype.val) μφ := by
    simpa [P, ΩD, hwd_eq] using measurePreserving_fst_comap_sub_region (μ := μ) hDm
  let ν₁ : Measure Ω₁ := P.comap Subtype.val
  let νD : Measure ΩD := P.comap Subtype.val
  have hν₁_prob : IsProbabilityMeasure ν₁ := ⟨by
    change (P.comap Subtype.val) Set.univ = 1
    rw [← preimage_univ (f := Prod.fst ∘ (Subtype.val : Ω₁ → Ω × ℝ)),
      hmp₁.measure_preimage MeasurableSet.univ.nullMeasurableSet, measure_univ]⟩
  have hνD_prob : IsProbabilityMeasure νD := ⟨by
    change (P.comap Subtype.val) Set.univ = 1
    rw [← preimage_univ (f := Prod.fst ∘ (Subtype.val : ΩD → Ω × ℝ)),
      hmpD.measure_preimage MeasurableSet.univ.nullMeasurableSet, hμφ_prob.measure_univ]⟩
  have hPΩ₁ : P Ω₁ = 1 := by simpa [image_univ] using
    ((MeasurableEmbedding.subtype_coe hΩ₁m).comap_apply P Set.univ).symm.trans hν₁_prob.measure_univ
  have hPΩD : P ΩD = 1 := by simpa [image_univ] using
    ((MeasurableEmbedding.subtype_coe hΩDm).comap_apply P Set.univ).symm.trans hνD_prob.measure_univ
  let X : Set (Ω × ℝ) := Ω₁ ∩ ΩD
  have hXm := hΩ₁m.inter hΩDm
  let A : Set (Ω × ℝ) := ΩD \ X
  let A' : Set (Ω × ℝ) := Ω₁ \ X
  have hPA_eq_PA' : P A = P A' := by
    have hPX_ne_top : P X ≠ ∞ :=
      ((measure_mono inter_subset_left).trans_eq hPΩ₁).trans_lt ENNReal.one_lt_top |>.ne
    rw [measure_sdiff inter_subset_right hXm.nullMeasurableSet hPX_ne_top,
      measure_sdiff inter_subset_left hXm.nullMeasurableSet hPX_ne_top, hPΩD, hPΩ₁]
  have hPA_le : P A ≤ ENNReal.ofReal ε := by
    have hA_sub : A ⊆ Set.univ ×ˢ Ico (1 : ℝ) (1 + ε) := by
      rintro ⟨x, t⟩ ⟨⟨ht0, htD⟩, hx⟩
      refine ⟨mem_univ x, ?_, lt_of_lt_of_le htD (hD_le x)⟩
      by_contra ht1; exact hx ⟨⟨ht0, lt_of_not_ge ht1⟩, ⟨ht0, htD⟩⟩
    calc P A ≤ P (Set.univ ×ˢ Ico (1 : ℝ) (1 + ε)) := measure_mono hA_sub
      _ = μ Set.univ * (volume : Measure ℝ) (Ico (1 : ℝ) (1 + ε)) := Measure.prod_prod _ _
      _ = ENNReal.ofReal ε := by simp [Real.volume_Ico]
  by_cases hA0 : P A = 0
  · have hΩ_ae : ΩD =ᵐ[P] Ω₁ := ae_iff.mpr (measure_mono_null (fun p hp ↦ by
      by_cases hpD : p ∈ ΩD <;> by_cases hp₁ : p ∈ Ω₁
      · exact False.elim (hp ⟨fun _ ↦ hp₁, fun _ ↦ hpD⟩)
      · exact Or.inl ⟨hpD, fun h ↦ hp₁ h.1⟩
      · exact Or.inr ⟨hp₁, fun h ↦ hpD h.2⟩
      · exact False.elim (hp ⟨fun h ↦ False.elim (hpD h), fun h ↦ False.elim (hp₁ h)⟩))
      (measure_union_null hA0 (hPA_eq_PA'.symm.trans hA0)))
    have hμφ_eq : μφ = μ := by
      ext s hs
      have h1 := prod_volume_sub_region_inter (μ := μ) hDm hs
      have h2 := prod_volume_sub_region_inter (μ := μ) (g := fun _ ↦ (1 : ℝ)) measurable_const hs
      simp only [hwd_eq] at h1; simp only [ENNReal.ofReal_one] at h2
      change _ = (μ.withDensity 1) s at h2; rw [withDensity_one] at h2
      rw [← h1, ← h2]; exact measure_congr (hΩ_ae.inter EventuallyEqSet.rfl)
    rw [cutDist_comap_right U U ⟨hφ, hμφ_eq⟩, cutDist_self]
    exact mul_nonneg zero_le_two hε
  · have hApos : 0 < P A := pos_iff_ne_zero.mpr hA0
    have hPA_lt_top : P A < ∞ := (measure_mono sdiff_subset).trans_lt (hPΩD ▸ ENNReal.one_lt_top)
    have : IsAtomless P := isAtomless_iff_nullSingletonClass.mpr inferInstance
    obtain ⟨e₀, he₀, _⟩ := exists_measurableEquiv_measurePreserving_restrict
      P P (hΩDm.diff hXm) (hΩ₁m.diff hXm) hApos hPA_lt_top hPA_eq_PA'
    obtain ⟨ψ, hψ_mp, hψ_fix⟩ := exists_measurableEquiv_glue_on_inter P hΩ₁m hΩDm e₀ he₀
    let U₁ : Graphon Ω₁ ν₁ :=
      U.comap (Prod.fst ∘ Subtype.val) (measurable_fst.comp measurable_subtype_coe) ν₁
    let U₁_ψ : Graphon ΩD νD := U₁.comap ψ ψ.measurable νD
    let Uφ : Graphon Ω μφ := retypeGraphon U μφ
    let U_D : Graphon ΩD νD :=
      Uφ.comap (Prod.fst ∘ Subtype.val) (measurable_fst.comp measurable_subtype_coe) νD
    have hU_zero : cutDist U U₁_ψ = 0 := by
      rw [cutDist_comap_right U U₁ hψ_mp, cutDist_comap_right U U hmp₁, cutDist_self]
    have hcomap_eq : U.comap φ hφ μ' = Uφ.comap φ hφ μ' := by
      ext x y; rw [Graphon.comap_apply, Graphon.comap_apply, retypeGraphon_apply]
    have h_dist_eq : cutDist U (U.comap φ hφ μ') = cutDist U₁_ψ U_D := by
      rw [cutDist_congr_left hU_zero (U.comap φ hφ μ'), hcomap_eq,
        cutDist_comap_right U₁_ψ Uφ ⟨hφ, rfl⟩, ← cutDist_comap_right U₁_ψ Uφ hmpD]
    let DX : Set ΩD := Subtype.val ⁻¹' X
    have hDXm : MeasurableSet DX := measurable_subtype_coe hXm
    have hνD_DX : νD DXᶜ ≤ ENNReal.ofReal ε := by
      rw [(MeasurableEmbedding.subtype_coe hΩDm).comap_apply]
      have himg : (Subtype.val : ΩD → Ω × ℝ) '' DXᶜ = A := by
        ext p; exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ ⟨q.2, hq⟩, fun ⟨hpD, hpX⟩ ↦ ⟨⟨p, hpD⟩, hpX, rfl⟩⟩
      rwa [himg]
    let S : Set (ΩD × ΩD) := (DX ×ˢ DX)ᶜ
    have hSm : MeasurableSet S := (hDXm.prod hDXm).compl
    have hpoint : ∀ p : ΩD × ΩD,
        |(U₁_ψ.toSymmKernel - U_D.toSymmKernel) p.1 p.2| ≤ S.indicator (fun _ ↦ (1 : ℝ)) p := by
      intro p
      have hsub : (U₁_ψ.toSymmKernel - U_D.toSymmKernel) p.1 p.2 =
          U₁_ψ p.1 p.2 - U_D p.1 p.2 := by
        simp [SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel]
      rw [hsub]
      by_cases hp : p ∈ DX ×ˢ DX
      · have heq : U₁_ψ p.1 p.2 = U_D p.1 p.2 := by
          dsimp only [U₁_ψ, U₁, U_D]
          rw [Graphon.comap_apply, Graphon.comap_apply, Graphon.comap_apply,
            Function.comp_apply, Function.comp_apply, Function.comp_apply,
            Function.comp_apply, hψ_fix p.1 hp.1, hψ_fix p.2 hp.2, retypeGraphon_apply]
        rw [heq, sub_self, abs_zero, indicator_of_notMem (notMem_compl_iff.mpr hp)]
      · rw [indicator_of_mem hp]
        exact abs_le.mpr ⟨by linarith [(U₁_ψ.mem_Icc p.1 p.2).1, (U_D.mem_Icc p.1 p.2).2],
          by linarith [(U₁_ψ.mem_Icc p.1 p.2).2, (U_D.mem_Icc p.1 p.2).1]⟩
    have hint_le : ∫ p, |(U₁_ψ.toSymmKernel - U_D.toSymmKernel) p.1 p.2| ∂(νD.prod νD) ≤ 2 * ε := by
      have hint1 : Integrable (fun p : ΩD × ΩD ↦ |(U₁_ψ.toSymmKernel - U_D.toSymmKernel) p.1 p.2|)
          (νD.prod νD) := (U₁_ψ.toSymmKernel - U_D.toSymmKernel).integrable_uncurry.abs
      have hint2 : Integrable (S.indicator (fun _ : ΩD × ΩD ↦ (1 : ℝ))) (νD.prod νD) :=
        (integrable_const (1 : ℝ)).indicator hSm
      have hS_meas : (νD.prod νD) S ≤ ENNReal.ofReal (2 * ε) := by
        dsimp only [S]; rw [Set.compl_prod_eq_union]
        refine (measure_union_le _ _).trans ?_
        rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul, ← two_mul,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        gcongr
      calc ∫ p, |(U₁_ψ.toSymmKernel - U_D.toSymmKernel) p.1 p.2| ∂(νD.prod νD)
          ≤ ∫ p, S.indicator (fun _ ↦ (1 : ℝ)) p ∂(νD.prod νD) := integral_mono hint1 hint2 hpoint
        _ = (νD.prod νD).real S := integral_indicator_one hSm
        _ ≤ 2 * ε := by
            rw [measureReal_def]
            exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_meas).trans_eq
              (ENNReal.toReal_ofReal (by linarith))
    calc cutDist U (U.comap φ hφ μ') = cutDist U₁_ψ U_D := h_dist_eq
      _ ≤ cutNorm νD (U₁_ψ.toSymmKernel - U_D.toSymmKernel) := cutDist_le_cutNorm_sub U₁_ψ U_D
      _ ≤ ∫ p, |(U₁_ψ.toSymmKernel - U_D.toSymmKernel) p.1 p.2| ∂(νD.prod νD) :=
          cutNorm_le_integral_abs νD _
      _ ≤ 2 * ε := hint_le

/-- **Almost measure-preserving pullback bound for an a.e. measurable modification**: if
`ψ : Ω' → Ω` is measurable and `μ'`-a.e. equal to `φ : Ω' → Ω`, with `μ'.map φ ≪ μ` and
`(μ'.map φ).rnDeriv μ ≤ ENNReal.ofReal (1 + ε)` `μ`-almost everywhere, then
`cutDist U (U.comap ψ hψ μ') ≤ 2 * ε`. -/
theorem cutDist_comap_ae_eq_le_of_rnDeriv_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (U : Graphon Ω μ) {φ ψ : Ω' → Ω} (hψ : Measurable ψ) (hψφ : ψ =ᵐ[μ'] φ)
    (hac : μ'.map φ ≪ μ) {ε : ℝ} (hε : 0 ≤ ε)
    (hrn : ∀ᵐ x ∂μ, (μ'.map φ).rnDeriv μ x ≤ ENNReal.ofReal (1 + ε)) :
    cutDist U (U.comap ψ hψ μ') ≤ 2 * ε := by
  have hmap : μ'.map ψ = μ'.map φ := Measure.map_congr hψφ
  exact cutDist_comap_le_of_rnDeriv_le U hψ (hmap ▸ hac) hε (by simpa [hmap] using hrn)

/-- **Almost measure-preserving pullback bound (`AEMeasurable` version)**: if `φ : Ω' → Ω` is
`AEMeasurable` with `μ'.map φ ≪ μ` and `(μ'.map φ).rnDeriv μ ≤ ENNReal.ofReal (1 + ε)` `μ`-a.e.,
then `cutDist U (U.comap (hφ.mk φ) hφ.measurable_mk μ') ≤ 2 * ε`. -/
theorem cutDist_comap_mk_le_of_rnDeriv_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (U : Graphon Ω μ) {φ : Ω' → Ω} (hφ : AEMeasurable φ μ') (hac : μ'.map φ ≪ μ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hrn : ∀ᵐ x ∂μ, (μ'.map φ).rnDeriv μ x ≤ ENNReal.ofReal (1 + ε)) :
    cutDist U (U.comap (hφ.mk φ) hφ.measurable_mk μ') ≤ 2 * ε :=
  cutDist_comap_ae_eq_le_of_rnDeriv_le U hφ.measurable_mk hφ.ae_eq_mk.symm hac hε hrn

/-- **Almost measure-preserving pullback bound (`NullMeasurable` version)**: if `φ : Ω' → Ω` is
`NullMeasurable` with `μ'.map φ ≪ μ` and `(μ'.map φ).rnDeriv μ ≤ ENNReal.ofReal (1 + ε)` `μ`-a.e.,
then `cutDist U (U.comap (hφ.aemeasurable.mk φ) hφ.aemeasurable.measurable_mk μ') ≤ 2 * ε`. -/
theorem cutDist_comap_nullMeasurable_le_of_rnDeriv_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (U : Graphon Ω μ) {φ : Ω' → Ω} (hφ : NullMeasurable φ μ') (hac : μ'.map φ ≪ μ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hrn : ∀ᵐ x ∂μ, (μ'.map φ).rnDeriv μ x ≤ ENNReal.ofReal (1 + ε)) :
    cutDist U (U.comap (hφ.aemeasurable.mk φ) hφ.aemeasurable.measurable_mk μ') ≤ 2 * ε :=
  cutDist_comap_mk_le_of_rnDeriv_le U hφ.aemeasurable hac hε hrn

/-- **Cut distance to any a.e. pullback graphon**: if `W : Graphon Ω' μ'` satisfies
`W p.1 p.2 = U (φ p.1) (φ p.2)` `(μ'.prod μ')`-a.e. for a `NullMeasurable` map `φ` with
`μ'.map φ ≪ μ` and `(μ'.map φ).rnDeriv μ ≤ ENNReal.ofReal (1 + ε)` `μ`-a.e., then
`cutDist U W ≤ 2 * ε`. -/
theorem cutDist_le_of_aeEq_comap_of_rnDeriv_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (U : Graphon Ω μ) (W : Graphon Ω' μ') {φ : Ω' → Ω} (hφ : NullMeasurable φ μ')
    (hac : μ'.map φ ≪ μ) {ε : ℝ} (hε : 0 ≤ ε)
    (hrn : ∀ᵐ x ∂μ, (μ'.map φ).rnDeriv μ x ≤ ENNReal.ofReal (1 + ε))
    (hW : ∀ᵐ p ∂(μ'.prod μ'), W p.1 p.2 = U (φ p.1) (φ p.2)) :
    cutDist U W ≤ 2 * ε := by
  let ψ := hφ.aemeasurable.mk φ
  have hW_comap : ∀ᵐ p ∂(μ'.prod μ'),
      W p.1 p.2 = (U.comap ψ hφ.aemeasurable.measurable_mk μ') p.1 p.2 := by
    filter_upwards [hW, Measure.quasiMeasurePreserving_fst.ae hφ.aemeasurable.ae_eq_mk,
      Measure.quasiMeasurePreserving_snd.ae hφ.aemeasurable.ae_eq_mk] with p hp h1 h2
    rw [hp, h1, h2, Graphon.comap_apply]
  rw [cutDist_congr_ae_right hW_comap]
  exact cutDist_comap_nullMeasurable_le_of_rnDeriv_le U hφ hac hε hrn

/-- Sharp `ε = 0` specialization: when `(μ'.map φ).rnDeriv μ ≤ 1` `μ`-almost everywhere, the cut
distance between `U` and `U.comap φ hφ μ'` vanishes. -/
theorem cutDist_comap_eq_zero_of_rnDeriv_le_one {Ω Ω' : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (U : Graphon Ω μ) {φ : Ω' → Ω} (hφ : Measurable φ) (hac : μ'.map φ ≪ μ)
    (hrn : ∀ᵐ x ∂μ, (μ'.map φ).rnDeriv μ x ≤ 1) :
    cutDist U (U.comap φ hφ μ') = 0 := by
  refine le_antisymm ?_ (cutDist_nonneg _ _)
  simpa using cutDist_comap_le_of_rnDeriv_le U hφ hac le_rfl (by simpa using hrn)

private lemma rnDeriv_ae_le_of_le_smul {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [SigmaFinite μ] {c : ℝ≥0∞} (hle : ν ≤ c • μ) :
    ν.rnDeriv μ ≤ᵐ[μ] fun _ ↦ c := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ν μ)
    fun s _ _ ↦ ?_
  calc ∫⁻ x in s, ν.rnDeriv μ x ∂μ
      ≤ ν s := Measure.setLIntegral_rnDeriv_le s
    _ ≤ (c • μ) s := hle s
    _ = ∫⁻ _ in s, c ∂μ := by rw [smul_apply, smul_eq_mul, setLIntegral_const]

/-- **Subset-deletion bound on general carriers**: restricting a standard Borel graphon `U` to a
positive-measure measurable subset `A ⊆ Ω` equipped with the normalized subspace measure
`μ_A = (μ A)⁻¹ • (μ.comap Subtype.val)` changes the cut distance by at most
`2 * ((μ.real A)⁻¹ - 1)`. -/
theorem cutDist_comap_subtype_le {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (U : Graphon Ω μ) {A : Set Ω} (hA : MeasurableSet A) (hpos : 0 < μ A) :
    let μA : Measure A := (μ A)⁻¹ • (μ.comap Subtype.val)
    have : IsProbabilityMeasure μA := ⟨by
      have hemb := MeasurableEmbedding.subtype_coe hA
      change (μ A)⁻¹ * (μ.comap Subtype.val) Set.univ = 1
      rw [hemb.comap_apply, image_univ, Subtype.range_coe_subtype]
      exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top μ A)⟩
    cutDist U (U.comap (Subtype.val : A → Ω) measurable_subtype_coe μA) ≤
      2 * ((μ.real A)⁻¹ - 1) := by
  intro μA hμA
  have hfin := measure_ne_top μ A
  have hemb := MeasurableEmbedding.subtype_coe hA
  have hmap : μA.map (Subtype.val : A → Ω) = (μ A)⁻¹ • (μ.restrict A) := by
    ext s hs
    rw [Measure.map_apply measurable_subtype_coe hs, smul_apply, hemb.comap_apply, smul_apply,
      Measure.restrict_apply hs, Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype,
      Set.ofPred_mem_eq]
  have hle_smul : μA.map (Subtype.val : A → Ω) ≤ (μ A)⁻¹ • μ := by
    rw [hmap]; exact smul_mono_right _ Measure.restrict_le_self
  have hac : μA.map (Subtype.val : A → Ω) ≪ μ :=
    Measure.AbsolutelyContinuous.mk fun s _ hμs ↦
      nonpos_iff_eq_zero.mp ((hle_smul s).trans (by simp [hμs]))
  have hreal_pos : 0 < μ.real A := ENNReal.toReal_pos hpos.ne' hfin
  have hreal_le : μ.real A ≤ 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one, ← measure_univ (μ := μ)]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ A))
  have hrn_eq : ENNReal.ofReal (1 + ((μ.real A)⁻¹ - 1)) = (μ A)⁻¹ := by
    rw [add_sub_cancel, ENNReal.ofReal_inv_of_pos hreal_pos, measureReal_def,
      ENNReal.ofReal_toReal hfin]
  exact cutDist_comap_le_of_rnDeriv_le U measurable_subtype_coe hac
    (sub_nonneg.mpr ((one_le_inv₀ hreal_pos).mpr hreal_le))
    (hrn_eq ▸ rnDeriv_ae_le_of_le_smul hle_smul)

end AlmostMeasurePreserving

/-! ### Unit-interval contraction and vertex deletion -/

section UnitIntervalScaling

/-- Scaling map `x ↦ s * x` on the unit interval `I = [0, 1]` for `0 ≤ s ≤ 1`. -/
@[expose] def scaleMap {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : I) : I :=
  ⟨s * x, mul_nonneg hs0 x.2.1, (mul_le_of_le_one_left x.2.1 hs1).trans x.2.2⟩

/-- Coercing `scaleMap` to `ℝ` evaluates to `s * x`. -/
@[simp]
theorem scaleMap_apply {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : I) :
    ((scaleMap hs0 hs1 x : I) : ℝ) = s * x := rfl

/-- At `s = 1`, `scaleMap` is the identity on `I`. -/
theorem scaleMap_one : scaleMap zero_le_one le_rfl = id := by ext x; simp

/-- At `s = 0`, `scaleMap` is constantly `0 : I`. -/
theorem scaleMap_zero (x : I) : scaleMap le_rfl zero_le_one x = 0 := by ext; simp

/-- `scaleMap` is continuous on the unit interval. -/
theorem continuous_scaleMap {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Continuous (scaleMap hs0 hs1) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- `scaleMap` is Borel measurable on the unit interval. -/
theorem measurable_scaleMap {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Measurable (scaleMap hs0 hs1) :=
  (continuous_scaleMap hs0 hs1).measurable

/-- For `0 < s ≤ 1`, pushing forward Lebesgue measure on `[0, 1]` along `x ↦ s * x` yields the
uniform probability measure on `[0, s]`, i.e., `ENNReal.ofReal s⁻¹ • volume.restrict [0, s]`. -/
theorem map_volume_scaleMap {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (volume : Measure I).map (scaleMap hs0.le hs1) =
      ENNReal.ofReal s⁻¹ • ((volume : Measure I).restrict (Set.Icc 0 ⟨s, hs0.le, hs1⟩)) := by
  ext B hBm
  rw [Measure.map_apply (measurable_scaleMap hs0.le hs1) hBm, smul_apply, smul_eq_mul,
    unitInterval.volume_apply, Measure.restrict_apply hBm, unitInterval.volume_apply]
  have heq : Subtype.val '' (scaleMap hs0.le hs1 ⁻¹' B) =
      (s * ·) ⁻¹' (Subtype.val '' (B ∩ Icc 0 ⟨s, hs0.le, hs1⟩)) := by
    ext x; constructor
    · rintro ⟨x₀, hx₀, rfl⟩
      exact ⟨scaleMap hs0.le hs1 x₀, ⟨hx₀, mul_nonneg hs0.le x₀.2.1,
        mul_le_of_le_one_right hs0.le x₀.2.2⟩, rfl⟩
    · rintro ⟨y, ⟨hyB, hy0, hys⟩, hxy⟩
      have hy0' : (0 : ℝ) ≤ y := Subtype.coe_le_coe.mp hy0
      have hys' : (y : ℝ) ≤ s := Subtype.coe_le_coe.mp hys
      have hxy' : s * x = (y : ℝ) := hxy.symm
      have hx0 : 0 ≤ x := by nlinarith
      have hx1 : x ≤ 1 := by nlinarith
      refine ⟨⟨x, hx0, hx1⟩, ?_, rfl⟩
      rw [mem_preimage, show scaleMap hs0.le hs1 ⟨x, hx0, hx1⟩ = y from Subtype.ext hxy.symm]
      exact hyB
  rw [heq, Real.volume_preimage_mul_left hs0.ne', abs_of_nonneg (inv_nonneg.mpr hs0.le)]

/-- **Unit-interval scaling / prefix-deletion lemma**: for any graphon `U` on `([0, 1], volume)`
and any `s ∈ (0, 1]`, pulling `U` back along `x ↦ s * x` changes its cut distance by at most
`2 * (s⁻¹ - 1)`. -/
theorem cutDist_comap_scale_le (U : Graphon I (volume : Measure I))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    cutDist U (U.comap (scaleMap hs0.le hs1) (measurable_scaleMap hs0.le hs1) volume) ≤
      2 * (s⁻¹ - 1) := by
  have hle_smul : (volume : Measure I).map (scaleMap hs0.le hs1) ≤
      ENNReal.ofReal s⁻¹ • (volume : Measure I) := by
    rw [map_volume_scaleMap hs0 hs1]; exact smul_mono_right _ Measure.restrict_le_self
  have hac : (volume : Measure I).map (scaleMap hs0.le hs1) ≪ (volume : Measure I) :=
    Measure.AbsolutelyContinuous.mk fun B _ hB0 ↦
      nonpos_iff_eq_zero.mp ((hle_smul B).trans (by simp [hB0]))
  have hrn : ∀ᵐ x ∂(volume : Measure I),
      ((volume : Measure I).map (scaleMap hs0.le hs1)).rnDeriv volume x ≤
        ENNReal.ofReal (1 + (s⁻¹ - 1)) := by
    rw [add_sub_cancel]; exact rnDeriv_ae_le_of_le_smul hle_smul
  exact cutDist_comap_le_of_rnDeriv_le U (measurable_scaleMap hs0.le hs1) hac
    (sub_nonneg.mpr ((one_le_inv₀ hs0).mpr hs1)) hrn

/-- Sharp `s = 1` equality: scaling by `1` leaves `U` at cut distance `0`. -/
theorem cutDist_comap_scale_one (U : Graphon I (volume : Measure I)) :
    cutDist U (U.comap (scaleMap zero_le_one le_rfl)
      (measurable_scaleMap zero_le_one le_rfl) volume) = 0 := by
  rw [show U.comap (scaleMap zero_le_one le_rfl)
      (measurable_scaleMap zero_le_one le_rfl) volume = U by ext x y; simp [scaleMap_one]]
  exact cutDist_self U

end UnitIntervalScaling

end DenseGraphLimits
