module

public import TauCeti.MeasureTheory.Function.DecreasingRearrangement
public import PaperLib.MeasureTheory.Function.LorentzBanach
public import PaperLib.MeasureTheory.Function.LorentzEmbedding

import PaperLib.MeasureTheory.Function.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Decreasing Rearrangement and Lorentz Space Interoperability Bridge

This module establishes the foundational cross-stack interoperability bridge connecting
`TauCeti.MeasureTheory.Function.DecreasingRearrangement`
(`MeasureTheory.Measure.decreasingRearrangement`), distribution functions, and `PaperLib`'s
Lorentz `L^{p,q}` functional and Banach-space theory (`eLorentzNorm`, `eMaximalLorentzNorm`,
`MemLorentz`, and `Lorentz`).

## Main declarations

1. **Distribution Functions, Equimeasurability, and Rearrangement Idempotence**:
   - `MeasureTheory.RearrangementInterop.enormDistribution` defines the strict superlevel
     distribution function `t ↦ μ {x | t < ‖f x‖ₑ}` on arbitrary measure spaces.
   - `MeasureTheory.RearrangementInterop.distributionFn_decreasingRearrangement_eq` proves exact
     preservation of the distribution function under `μ.decreasingRearrangement` on `((0, ∞), ds)`.
   - `MeasureTheory.RearrangementInterop.decreasingRearrangement_decreasingRearrangement_eq` proves
     global idempotence `(f*)* = f*` on all of `ℝ`, and transfers `eLorentzNorm`,
     `eMaximalLorentzNorm`, and `MemLorentz` to `((0, ∞), ds)`.
   - `MeasureTheory.RearrangementInterop.realDecreasingRearrangement` packages the nonnegative
     real-valued decreasing rearrangement `(μ.decreasingRearrangement (‖f ·‖ₑ) s).toReal` together
     with pointwise finiteness for `s > 0` whenever `eLorentzNorm f p q μ < ∞`.
2. **Rearrangement Integrals, Layer-Cake Distribution Formula, and Calderón Equivalence**:
   - `MeasureTheory.RearrangementInterop.lorentzQuasinorm_eq_rearrangement_integral` and
     `MeasureTheory.RearrangementInterop.lorentz_carrier_quasinorm_eq_rearrangement_integral`
     identify `eLorentzNorm` on raw functions and on `Lorentz E p q μ` with one-dimensional
     rearrangement integrals, including the real Bochner integral formula when finite.
   - `MeasureTheory.RearrangementInterop.eLorentzNorm_rpow_eq_distribution_lintegral` expresses
     `eLorentzNorm f p q μ ^ q.toReal` directly in terms of `enormDistribution` for all
     `0 < p, q < ∞`.
   - `MeasureTheory.RearrangementInterop.calderon_norm_equiv_rearrangement_bounds` records sharp
     two-sided equivalence bounds between the Banach Calderón norm `‖u‖` on `Lorentz E p q μ` and
     the rearrangement quasinorm `(eLorentzNorm u p q μ).toReal`.
3. **Diagonal `L^{p,p} = L^p` Coincidence and Weak-`L^p` Chebyshev Characterization**:
   - `MeasureTheory.RearrangementInterop.lorentz_pp_eq_lp_norm_bridge`,
     `MeasureTheory.RearrangementInterop.lorentz_carrier_pp_norm_eq_lp_norm`, and
     `MeasureTheory.RearrangementInterop.memLorentz_one_one_iff_integrable` unify `L^{p,p}` with
     `L^p` across `[0, ∞]`, on Banach `Lorentz E p p μ` via `Lorentz.equivLp`, and at the `p = 1`
     Bochner integrability endpoint.
   - `MeasureTheory.RearrangementInterop.eLorentzNorm_top_le_iff_enormDistribution_le`,
     `MeasureTheory.RearrangementInterop.memLorentz_top_iff_exists_chebyshev_bound`, and
     `MeasureTheory.RearrangementInterop.chebyshev_enormDistribution_le_eLpNorm` characterize
     weak-`L^p` (`L^{p,∞}`) via Chebyshev tail bounds on `enormDistribution`.
4. **Hardy–Littlewood Rearrangement Inequality and Peetre `K`-Functional Identity**:
   - `MeasureTheory.RearrangementInterop.hardyLittlewood_rearrangement_integral_le`,
     `MeasureTheory.RearrangementInterop.hardyLittlewood_bochner_integral_norm_le`, and
     `MeasureTheory.RearrangementInterop.hardyLittlewood_abs_integral_mul_le` establish both
     extended-norm and signed/normed Bochner integral forms of the Hardy–Littlewood rearrangement
     inequality.
   - `MeasureTheory.RearrangementInterop.ofReal_mul_maximalRearrangement_eq_iInf_eLpNorm` bridges
     `Measure.maximalRearrangement` directly to the `(L¹, L^∞)` Peetre `K`-functional.
5. **Non-Vacuity and Sharpness Witnesses**:
   - Concrete witnesses separating `L^{2,∞}((0, ∞))` from `L²((0, ∞))` and demonstrating strict
     inequality in the Bochner Hardy–Littlewood inequality on `Fin 2`.

All results are proved under standard Lean axioms.
-/

public noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory.RearrangementInterop

/-! ### Section 1: Distribution Functions, Equimeasurability, and Rearrangement Idempotence -/

section DistributionAndRearrangement

variable {α β E E₁ E₂ : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **extended-norm distribution function** `t ↦ μ {x | t < ‖f x‖ₑ}` of `f : α → E` with
respect to a measure `μ` on `α`. -/
def enormDistribution [ENorm E] (f : α → E) (μ : Measure α) (t : ℝ≥0∞) : ℝ≥0∞ :=
  μ {x | t < ‖f x‖ₑ}

/-- Definitional unfolding of `MeasureTheory.RearrangementInterop.enormDistribution`. -/
theorem enormDistribution_def [ENorm E] (f : α → E) (μ : Measure α) :
    enormDistribution f μ = fun t ↦ μ {x | t < ‖f x‖ₑ} :=
  (rfl)

/-- Pointwise evaluation of `MeasureTheory.RearrangementInterop.enormDistribution`. -/
@[simp, grind =]
theorem enormDistribution_apply [ENorm E] (f : α → E) (μ : Measure α) (t : ℝ≥0∞) :
    enormDistribution f μ t = μ {x | t < ‖f x‖ₑ} :=
  (rfl)

/-- The distribution function of the zero mapping vanishes identically. -/
@[grind =]
theorem enormDistribution_zero [TopologicalSpace E] [ESeminormedAddMonoid E]
    (μ : Measure α) (t : ℝ≥0∞) :
    enormDistribution (0 : α → E) μ t = 0 := by
  simp [enormDistribution]

/-- The distribution function with respect to the zero measure vanishes identically. -/
theorem enormDistribution_zero_measure [ENorm E] (f : α → E) (t : ℝ≥0∞) :
    enormDistribution f (0 : Measure α) t = 0 := by
  simp [enormDistribution]

/-- For every mapping `f : α → E`, `enormDistribution f μ` is antitone on `ℝ≥0∞`. -/
theorem antitone_enormDistribution [ENorm E] (f : α → E) (μ : Measure α) :
    Antitone (enormDistribution f μ) := fun _ _ hle ↦
  measure_mono (ofPred_subset_ofPred.2 fun _ hx ↦ hle.trans_lt hx)

/-- Because `enormDistribution f μ` is antitone on `ℝ≥0∞`, it is Borel measurable. -/
@[fun_prop]
theorem measurable_enormDistribution [ENorm E] (f : α → E) (μ : Measure α) :
    Measurable (enormDistribution f μ) :=
  (antitone_enormDistribution f μ).measurable

/-- Almost-everywhere equal mappings have identical extended-norm distribution functions. -/
theorem enormDistribution_congr_ae [ENorm E] {μ : Measure α} {f g : α → E}
    (h : f =ᵐ[μ] g) :
    enormDistribution f μ = enormDistribution g μ := by
  ext t
  exact (EquimeasurableENorm.of_ae_eq h).measure_setOf_lt_enorm_eq t

/-- Pointwise a.e. extended-norm domination implies pointwise domination of distribution
functions. -/
theorem enormDistribution_mono_ae [ENorm E₁] [ENorm E₂] {μ : Measure α}
    {f : α → E₁} {g : α → E₂} (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) (t : ℝ≥0∞) :
    enormDistribution f μ t ≤ enormDistribution g μ t := by
  refine measure_mono_ae ?_
  filter_upwards [h] with x hx ht
  exact ht.trans_le hx

/-- Scalar rescaling formula for `enormDistribution` under a nonzero scalar `k : 𝕜`. -/
theorem enormDistribution_const_smul {𝕜 : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {k : 𝕜} (hk : k ≠ 0)
    (f : α → E) (μ : Measure α) (t : ℝ≥0∞) :
    enormDistribution (k • f) μ t = enormDistribution f μ (t / ‖k‖ₑ) := by
  have hk0 : ‖k‖ₑ ≠ 0 := eNorm_ne_zero.2 hk
  simp only [enormDistribution_apply, Pi.smul_apply, eNorm_smul]
  congr 1; ext x
  simp only [mem_ofPred_eq, ENNReal.div_lt_iff (Or.inl hk0) (Or.inl eNorm_ne_top), mul_comm ‖k‖ₑ]

/-- Distribution function of an indicator `A.indicator (fun _ ↦ v)` on an arbitrary subset `A`. -/
theorem enormDistribution_indicator [TopologicalSpace E] [ESeminormedAddMonoid E]
    (A : Set α) (v : E) (μ : Measure α) (t : ℝ≥0∞) :
    enormDistribution (A.indicator fun _ ↦ v) μ t = if t < ‖v‖ₑ then μ A else 0 := by
  simp only [enormDistribution_apply]
  split_ifs with htv
  · congr 1; ext x
    by_cases hx : x ∈ A <;> simp [hx, htv]
  · have hemp : {x | t < ‖A.indicator (fun _ ↦ v) x‖ₑ} = ∅ := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx, htv]
    rw [hemp, measure_empty]

/-- Norm-equimeasurability is equivalent to equality of extended-norm distribution functions. -/
theorem equimeasurableENorm_iff_enormDistribution_eq [ENorm E₁] [ENorm E₂]
    {f : α → E₁} {μ : Measure α} {g : β → E₂} {ν : Measure β} :
    EquimeasurableENorm f μ g ν ↔ enormDistribution f μ = enormDistribution g ν := by
  rw [equimeasurableENorm_iff, funext_iff]
  rfl

/-- Equality of extended-norm distribution functions implies identical rearrangement and Calderón
maximal Lorentz functionals across all exponents `p, q : ℝ≥0∞`. -/
theorem eLorentzNorm_eq_of_enormDistribution_eq [ENorm E₁] [ENorm E₂]
    {f : α → E₁} {μ : Measure α} {g : β → E₂} {ν : Measure β}
    (h : enormDistribution f μ = enormDistribution g ν) (p q : ℝ≥0∞) :
    eLorentzNorm f p q μ = eLorentzNorm g p q ν ∧
      eMaximalLorentzNorm f p q μ = eMaximalLorentzNorm g p q ν :=
  let heq := equimeasurableENorm_iff_enormDistribution_eq.2 h
  ⟨heq.eLorentzNorm_eq p q, heq.eMaximalLorentzNorm_eq p q⟩

/-- **Exact Banach-norm isometry of `Lorentz` under measure-preserving maps.** If
`MeasurePreserving T μ ν`, then the induced composition operator `Lorentz.compOfMapLeSmul` on
`Lorentz E p q ν` (`1 < p ≤ ∞`, `1 ≤ q ≤ ∞`) preserves both `eLorentzNorm` and the Calderón
Banach norm `‖·‖` isometrically. -/
theorem measurePreserving_lorentz_isometry {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p q : ℝ≥0∞} [Fact (1 < p)] [Fact (1 ≤ q)]
    {μ : Measure α} {ν : Measure β} {T : α → β} (hT : MeasurePreserving T μ ν)
    (u : Lorentz E p q ν) :
    let hmap : μ.map T ≤ (1 : ℝ≥0∞) • ν := by rw [hT.map_eq, one_smul]
    eLorentzNorm (Lorentz.compOfMapLeSmul (𝕜 := 𝕜) T hT.measurable ENNReal.one_ne_top hmap u)
        p q μ = eLorentzNorm u p q ν ∧
      ‖Lorentz.compOfMapLeSmul (𝕜 := 𝕜) T hT.measurable ENNReal.one_ne_top hmap u‖ = ‖u‖ := by
  intro hmap
  have hcoe := Lorentz.coeFn_compOfMapLeSmul (𝕜 := 𝕜) T hT.measurable ENNReal.one_ne_top hmap u
  have heq : EquimeasurableENorm (⇑u ∘ T) μ u ν :=
    hT.equimeasurableENorm_comp_of_aemeasurable (Lorentz.aestronglyMeasurable u).eNorm
  refine ⟨(eLorentzNorm_congr_ae hcoe p q).trans (heq.eLorentzNorm_eq p q), ?_⟩
  rw [Lorentz.norm_def, Lorentz.norm_def, eMaximalLorentzNorm_congr_ae hcoe p q,
    heq.eMaximalLorentzNorm_eq p q]

/-- **Exact equimeasurability of the decreasing rearrangement (`distributionFn` identity).**
On `((0, ∞), ds)`, the decreasing rearrangement `μ.decreasingRearrangement (‖f ·‖ₑ)` has the
exact same distribution function as `f : α → E` on `(α, μ)`. -/
theorem distributionFn_decreasingRearrangement_eq [ENorm E]
    (f : α → E) (μ : Measure α) (t : ℝ≥0∞) :
    enormDistribution (μ.decreasingRearrangement (‖f ·‖ₑ)) (volume.restrict (Ioi (0 : ℝ))) t =
      enormDistribution f μ t := by
  simp only [enormDistribution_apply, eNorm_eq_self]
  exact μ.volume_restrict_setOf_lt_decreasingRearrangement (‖f ·‖ₑ) t

/-- **Global idempotence of the decreasing rearrangement (`(g*)* = g*`).** For any function
`g : α → ℝ≥0∞`, taking the decreasing rearrangement on `((0, ∞), ds)` of
`μ.decreasingRearrangement g` recovers `μ.decreasingRearrangement g` at every `s : ℝ`. -/
@[simp]
theorem decreasingRearrangement_decreasingRearrangement_eq
    (μ : Measure α) (g : α → ℝ≥0∞) (s : ℝ) :
    (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement (μ.decreasingRearrangement g) s =
      μ.decreasingRearrangement g s := by
  rw [Measure.decreasingRearrangement_def, Measure.decreasingRearrangement_def]
  refine iSup_congr fun c ↦ ?_
  rw [μ.volume_restrict_setOf_lt_decreasingRearrangement g c]

/-- The Lorentz functional of `μ.decreasingRearrangement (‖f ·‖ₑ)` on `((0, ∞), ds)` equals
`eLorentzNorm f p q μ` for all `p, q : ℝ≥0∞`. -/
@[simp]
theorem eLorentzNorm_decreasingRearrangement_eq [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (μ.decreasingRearrangement (‖f ·‖ₑ)) p q (volume.restrict (Ioi (0 : ℝ))) =
      eLorentzNorm f p q μ :=
  (equimeasurableENorm_decreasingRearrangement f μ).eLorentzNorm_eq p q

/-- The Calderón maximal Lorentz functional of `μ.decreasingRearrangement (‖f ·‖ₑ)` on
`((0, ∞), ds)` equals `eMaximalLorentzNorm f p q μ` for all `p, q : ℝ≥0∞`. -/
@[simp]
theorem eMaximalLorentzNorm_decreasingRearrangement_eq [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eMaximalLorentzNorm (μ.decreasingRearrangement (‖f ·‖ₑ)) p q (volume.restrict (Ioi (0 : ℝ))) =
      eMaximalLorentzNorm f p q μ :=
  (equimeasurableENorm_decreasingRearrangement f μ).eMaximalLorentzNorm_eq p q

/-- Because `μ.decreasingRearrangement (‖f ·‖ₑ)` is unconditionally Borel measurable, its
membership in `MemLorentz · p q (volume.restrict (Ioi 0))` is equivalent to finiteness of
`eLorentzNorm f p q μ` (and to `MemLorentz f p q μ` when `f` is a.e. strongly measurable). -/
theorem memLorentz_decreasingRearrangement_iff [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    MemLorentz (μ.decreasingRearrangement (‖f ·‖ₑ)) p q (volume.restrict (Ioi (0 : ℝ))) ↔
      eLorentzNorm f p q μ < ∞ := by
  rw [memLorentz_iff, eLorentzNorm_decreasingRearrangement_eq,
    and_iff_right (μ.measurable_decreasingRearrangement (‖f ·‖ₑ)).aestronglyMeasurable]

/-- **Pointwise finiteness of `f*(s)` on `(0, ∞)`.** Whenever `p ≠ 0`, `q ≠ 0`, `p = ∞ → q = ∞`,
and `eLorentzNorm f p q μ < ∞`, the decreasing rearrangement satisfies
`μ.decreasingRearrangement (‖f ·‖ₑ) s < ∞` at every `s > 0`. -/
theorem decreasingRearrangement_lt_top_of_lorentz [ENorm E]
    {f : α → E} {p q : ℝ≥0∞} {μ : Measure α}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hpq : p = ∞ → q = ∞)
    (hfin : eLorentzNorm f p q μ < ∞) {s : ℝ} (hs : 0 < s) :
    μ.decreasingRearrangement (‖f ·‖ₑ) s < ∞ := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · obtain rfl := hpq rfl
    rw [eLorentzNorm_top_top_eq_eLpNormEssSup, eLpNormEssSup_eq_essSup_eNorm] at hfin
    exact (μ.decreasingRearrangement_le_essSup (‖f ·‖ₑ) s).trans_lt hfin
  · have htop_fin : eLorentzNorm f p ∞ μ < ∞ :=
      (eLorentzNorm_le_of_exponent_le f hp0 hptop hq0 le_top μ).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
    rw [eLorentzNorm_top_right f hp0 μ] at htop_fin
    have hmul_lt :
        ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s < ∞ :=
      (le_iSup₂_of_le s hs le_rfl).trans_lt htop_fin
    have ha0 : ENNReal.ofReal s ^ (p⁻¹).toReal ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hs) ENNReal.ofReal_ne_top).ne'
    by_contra h_eq
    rw [not_lt_top_iff] at h_eq
    rw [h_eq, ENNReal.mul_top ha0] at hmul_lt
    exact lt_irrefl ∞ hmul_lt

/-- The **real-valued decreasing rearrangement** `s ↦ (μ.decreasingRearrangement (‖f ·‖ₑ) s).toReal`
of an extended-normed mapping `f : α → E`. -/
def realDecreasingRearrangement [ENorm E] (f : α → E) (μ : Measure α) (s : ℝ) : ℝ :=
  (μ.decreasingRearrangement (‖f ·‖ₑ) s).toReal

/-- Definitional unfolding of `MeasureTheory.RearrangementInterop.realDecreasingRearrangement`. -/
theorem realDecreasingRearrangement_def [ENorm E] (f : α → E) (μ : Measure α) :
    realDecreasingRearrangement f μ = fun s ↦ (μ.decreasingRearrangement (‖f ·‖ₑ) s).toReal :=
  (rfl)

/-- Pointwise evaluation of `MeasureTheory.RearrangementInterop.realDecreasingRearrangement`. -/
@[simp, grind =]
theorem realDecreasingRearrangement_apply [ENorm E] (f : α → E) (μ : Measure α) (s : ℝ) :
    realDecreasingRearrangement f μ s = (μ.decreasingRearrangement (‖f ·‖ₑ) s).toReal :=
  (rfl)

/-- Nonnegativity of `realDecreasingRearrangement`. -/
theorem realDecreasingRearrangement_nonneg [ENorm E] (f : α → E) (μ : Measure α) (s : ℝ) :
    0 ≤ realDecreasingRearrangement f μ s :=
  ENNReal.toReal_nonneg

/-- Borel measurability of `realDecreasingRearrangement`. -/
@[fun_prop]
theorem measurable_realDecreasingRearrangement [ENorm E] (f : α → E) (μ : Measure α) :
    Measurable (realDecreasingRearrangement f μ) :=
  (μ.measurable_decreasingRearrangement (‖f ·‖ₑ)).ennreal_toReal

/-- Almost-everywhere congruence invariance of `realDecreasingRearrangement`. -/
theorem realDecreasingRearrangement_congr_ae [ENorm E] {μ : Measure α} {f g : α → E}
    (h : f =ᵐ[μ] g) :
    realDecreasingRearrangement f μ = realDecreasingRearrangement g μ := by
  ext s
  simp only [realDecreasingRearrangement_apply]
  rw [μ.decreasingRearrangement_congr_ae (h.mono fun _ hx ↦ by rw [hx])]

/-- Whenever `eLorentzNorm f p q μ < ∞` (`p ≠ 0`, `q ≠ 0`, `p = ∞ → q = ∞`),
`ENNReal.ofReal (realDecreasingRearrangement f μ s)` recovers
`μ.decreasingRearrangement (‖f ·‖ₑ) s` for every `s > 0`. -/
theorem ofReal_realDecreasingRearrangement [ENorm E]
    {f : α → E} {p q : ℝ≥0∞} {μ : Measure α}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hpq : p = ∞ → q = ∞)
    (hfin : eLorentzNorm f p q μ < ∞) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (realDecreasingRearrangement f μ s) =
      μ.decreasingRearrangement (‖f ·‖ₑ) s :=
  ENNReal.ofReal_toReal
    (decreasingRearrangement_lt_top_of_lorentz hp0 hq0 hpq hfin hs).ne

/-- Antitonicity of `realDecreasingRearrangement f μ` on `(0, ∞)` whenever
`eLorentzNorm f p q μ < ∞` (`p ≠ 0`, `q ≠ 0`, `p = ∞ → q = ∞`). -/
theorem antitoneOn_realDecreasingRearrangement [ENorm E]
    {f : α → E} {p q : ℝ≥0∞} {μ : Measure α}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hpq : p = ∞ → q = ∞)
    (hfin : eLorentzNorm f p q μ < ∞) :
    AntitoneOn (realDecreasingRearrangement f μ) (Ioi (0 : ℝ)) := fun _ hs _ _ hst ↦
  ENNReal.toReal_mono
    (decreasingRearrangement_lt_top_of_lorentz hp0 hq0 hpq hfin hs).ne
    (μ.antitone_decreasingRearrangement (‖f ·‖ₑ) hst)

end DistributionAndRearrangement

/-! ### Section 2: Rearrangement Integrals, Distribution Layer-Cake, and Calderón Bounds -/

section RearrangementIntegrals

variable {α E : Type*} [MeasurableSpace α]

/-- **Rearrangement integral representation of the Lorentz quasinorm (`0 < q < ∞`, `p ≠ 0`).**
Expresses `eLorentzNorm f p q μ` directly as the `1/q`-th power of the one-dimensional Haar
rearrangement integral `∫⁻ s in (0, ∞), s ^ (q/p - 1) * f*(s) ^ q`. -/
theorem lorentzQuasinorm_eq_rearrangement_integral [ENorm E]
    (f : α → E) {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (μ : Measure α) :
    eLorentzNorm f p q μ =
      (∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (q.toReal * (p⁻¹).toReal - 1)) *
          μ.decreasingRearrangement (‖f ·‖ₑ) s ^ q.toReal) ^ (q⁻¹).toReal := by
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  rw [eLorentzNorm_eq_lintegral_rpow f hp0 hq0 hqtop μ]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, mul_comm (p⁻¹).toReal,
    ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_inv_of_pos hs, mul_right_comm,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_neg_one,
    ← Real.rpow_add hs, sub_eq_add_neg]

/-- Carrier-level rearrangement integral representation on `Lorentz E p q μ` (`0 < q < ∞`,
`p ≠ 0`). -/
theorem lorentz_carrier_quasinorm_eq_rearrangement_integral [NormedAddCommGroup E]
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hqtop : q ≠ ∞) {μ : Measure α}
    (u : Lorentz E p q μ) :
    eLorentzNorm u p q μ =
      (∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (q.toReal * (p⁻¹).toReal - 1)) *
          μ.decreasingRearrangement (‖u ·‖ₑ) s ^ q.toReal) ^ (q⁻¹).toReal :=
  lorentzQuasinorm_eq_rearrangement_integral u hp0 hq0 hqtop μ

/-- **Real Bochner rearrangement integral identity for finite Lorentz quasinorms.** If `0 < p < ∞`,
`0 < q < ∞`, and `eLorentzNorm f p q μ < ∞`, then `s ↦ s ^ (q/p - 1) * f*(s) ^ q` is Bochner
integrable on `(0, ∞)` and its integral equals `((eLorentzNorm f p q μ).toReal) ^ q.toReal`. -/
theorem real_lorentzQuasinorm_rpow_eq_integral [ENorm E]
    {f : α → E} {p q : ℝ≥0∞} {μ : Measure α}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    (hfin : eLorentzNorm f p q μ < ∞) :
    IntegrableOn
        (fun s : ℝ ↦ s ^ (q.toReal * (p⁻¹).toReal - 1) *
          realDecreasingRearrangement f μ s ^ q.toReal)
        (Ioi (0 : ℝ)) volume ∧
      (∫ s in Ioi (0 : ℝ),
          s ^ (q.toReal * (p⁻¹).toReal - 1) *
            realDecreasingRearrangement f μ s ^ q.toReal) =
        (eLorentzNorm f p q μ).toReal ^ q.toReal := by
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hpq : p = ∞ → q = ∞ := fun h ↦ (hptop h).elim
  let G : ℝ → ℝ := fun s ↦
    s ^ (q.toReal * (p⁻¹).toReal - 1) * realDecreasingRearrangement f μ s ^ q.toReal
  have hG_meas : Measurable G :=
    (measurable_id.pow_const _).mul ((measurable_realDecreasingRearrangement f μ).pow_const _)
  have hG_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] G :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦
      mul_nonneg (Real.rpow_nonneg hs.le _)
        (Real.rpow_nonneg (realDecreasingRearrangement_nonneg f μ s) _)
  have hlint_eq : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (G s) =
      eLorentzNorm f p q μ ^ q.toReal := by
    rw [lorentzQuasinorm_eq_rearrangement_integral f hp0 hq0 hqtop μ, ← ENNReal.rpow_mul,
      ENNReal.toReal_inv q, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    dsimp [G]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
      ← ENNReal.ofReal_rpow_of_nonneg (realDecreasingRearrangement_nonneg f μ s) hq.le,
      ofReal_realDecreasingRearrangement hp0 hq0 hpq hfin hs]
  have hlint_ne_top : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (G s)) ≠ ∞ := by
    rw [hlint_eq]
    exact ENNReal.rpow_ne_top_of_nonneg hq.le hfin.ne
  have hint : IntegrableOn G (Ioi (0 : ℝ)) volume :=
    (lintegral_ofReal_ne_top_iff_integrable hG_meas.aestronglyMeasurable hG_nn).1 hlint_ne_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hG_nn hG_meas.aestronglyMeasurable, hlint_eq,
    ENNReal.toReal_rpow]

/-- **Layer-cake distribution-function representation of Lorentz functionals (`0 < p, q < ∞`).**
For any function `f : α → E`,
`eLorentzNorm f p q μ ^ q.toReal = p.toReal * ∫⁻ t in (0, ∞), t ^ (q - 1) * d_f(t) ^ (q / p)`. -/
theorem eLorentzNorm_rpow_eq_distribution_lintegral [ENorm E]
    (f : α → E) {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (μ : Measure α) :
    eLorentzNorm f p q μ ^ q.toReal =
      ENNReal.ofReal p.toReal *
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (q.toReal - 1)) *
            enormDistribution f μ (ENNReal.ofReal t) ^ (q.toReal / p.toReal) := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  let R : ℝ → ℝ≥0∞ := μ.decreasingRearrangement (‖f ·‖ₑ)
  have hRm : Measurable R := μ.measurable_decreasingRearrangement _
  rw [lorentzQuasinorm_eq_rearrangement_integral f hp0 hq0 hqtop μ, ← ENNReal.rpow_mul,
    ENNReal.toReal_inv q, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one, ENNReal.toReal_inv p,
    ← div_eq_mul_inv]
  have hRq : ∀ s, R s ^ q.toReal =
      ENNReal.ofReal q.toReal * ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal t < R s}.indicator
          (fun t ↦ ENNReal.ofReal (t ^ (q.toReal - 1))) t := fun s ↦ by
    have hI := TauCeti.lintegral_indicator_ofReal_rpow_Ioi (s := q.toReal - 1)
      (by linarith) one_pos (R s)
    simp only [one_mul, sub_add_cancel, Real.one_rpow, one_div] at hI
    rw [hI, ← mul_assoc, ← ENNReal.ofReal_mul hq.le, mul_inv_cancel₀ hq.ne',
      ENNReal.ofReal_one, one_mul]
  let G : ℝ → ℝ → ℝ≥0∞ := fun s t ↦
    ENNReal.ofReal (s ^ (q.toReal / p.toReal - 1)) *
      ({t : ℝ | ENNReal.ofReal t < R s}.indicator
        (fun t ↦ ENNReal.ofReal (t ^ (q.toReal - 1))) t)
  have hGm : Measurable (Function.uncurry G) := by
    have hset : MeasurableSet {z : ℝ × ℝ | ENNReal.ofReal z.2 < R z.1} :=
      measurableSet_lt (ENNReal.continuous_ofReal.measurable.comp measurable_snd)
        (hRm.comp measurable_fst)
    have h1 : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal (z.1 ^ (q.toReal / p.toReal - 1)) :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_fst.pow_const _)
    have h2 : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal (z.2 ^ (q.toReal - 1)) :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_snd.pow_const _)
    have hfun : Function.uncurry G = fun z : ℝ × ℝ ↦
        ENNReal.ofReal (z.1 ^ (q.toReal / p.toReal - 1)) *
          (if ENNReal.ofReal z.2 < R z.1 then ENNReal.ofReal (z.2 ^ (q.toReal - 1)) else 0) := by
      ext ⟨s, t⟩; simp [G, indicator_apply]
    rw [hfun]
    exact h1.mul (Measurable.ite hset h2 measurable_const)
  calc ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (q.toReal / p.toReal - 1)) * R s ^ q.toReal
      = ENNReal.ofReal q.toReal *
          ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), G s t ∂volume ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        rw [hRq s, mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal q.toReal *
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), G s t ∂volume ∂volume := by
        congr 1
        exact lintegral_lintegral_swap hGm.aemeasurable
    _ = ENNReal.ofReal q.toReal *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q.toReal - 1)) *
            (ENNReal.ofReal (p.toReal / q.toReal) *
              enormDistribution f μ (ENNReal.ofReal t) ^ (q.toReal / p.toReal)) := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        have hswap : ∫⁻ s in Ioi (0 : ℝ), G s t ∂volume =
            ENNReal.ofReal (t ^ (q.toReal - 1)) *
              ∫⁻ s in Ioi (0 : ℝ),
                {s : ℝ | ENNReal.ofReal (1 * s) <
                  enormDistribution f μ (ENNReal.ofReal t)}.indicator
                  (fun s ↦ ENNReal.ofReal (s ^ (q.toReal / p.toReal - 1))) s := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          dsimp only [G, enormDistribution]
          have hiff : ENNReal.ofReal t < R s ↔
              ENNReal.ofReal s < μ {y | ENNReal.ofReal t < ‖f y‖ₑ} :=
            μ.lt_decreasingRearrangement_iff
          by_cases hlt : ENNReal.ofReal t < R s
          · simp [hlt, hiff.1 hlt, mul_comm]
          · have hnot : ¬ ENNReal.ofReal s < μ {y | ENNReal.ofReal t < ‖f y‖ₑ} :=
              fun h ↦ hlt (hiff.2 h)
            simp [hlt, hnot]
        rw [hswap, TauCeti.lintegral_indicator_ofReal_rpow_Ioi
          (s := q.toReal / p.toReal - 1) (by have := div_pos hq hp; linarith) one_pos _]
        simp only [sub_add_cancel, Real.one_rpow, one_div_div]
    _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        have hcanc :
            ENNReal.ofReal q.toReal * ENNReal.ofReal (p.toReal / q.toReal) =
              ENNReal.ofReal p.toReal := by
          rw [← ENNReal.ofReal_mul hq.le, mul_div_cancel₀ _ hq.ne']
        calc ENNReal.ofReal q.toReal *
                (ENNReal.ofReal (t ^ (q.toReal - 1)) *
                  (ENNReal.ofReal (p.toReal / q.toReal) *
                    enormDistribution f μ (ENNReal.ofReal t) ^ (q.toReal / p.toReal)))
            = (ENNReal.ofReal q.toReal * ENNReal.ofReal (p.toReal / q.toReal)) *
                (ENNReal.ofReal (t ^ (q.toReal - 1)) *
                  enormDistribution f μ (ENNReal.ofReal t) ^ (q.toReal / p.toReal)) := by ring
          _ = ENNReal.ofReal p.toReal *
                (ENNReal.ofReal (t ^ (q.toReal - 1)) *
                  enormDistribution f μ (ENNReal.ofReal t) ^ (q.toReal / p.toReal)) := by
                rw [hcanc]

/-- **Two-sided equivalence between the Banach Calderón norm and rearrangement quasinorm** on
`Lorentz E p q μ` for `1 < p ≤ ∞` and `1 ≤ q ≤ ∞`. -/
theorem calderon_norm_equiv_rearrangement_bounds [NormedAddCommGroup E]
    {p q : ℝ≥0∞} [Fact (1 < p)] [Fact (1 ≤ q)] {μ : Measure α} (u : Lorentz E p q μ) :
    (eLorentzNorm u p q μ).toReal ≤ ‖u‖ ∧
      ‖u‖ ≤ (if p = ∞ then 1 else p.toReal / (p.toReal - 1)) *
        (eLorentzNorm u p q μ).toReal := by
  refine ⟨?_, ?_⟩
  · rw [Lorentz.norm_def]
    exact ENNReal.toReal_mono (Lorentz.eMaximalLorentzNorm_ne_top u)
      (eLorentzNorm_le_eMaximalLorentzNorm u p q μ)
  · rw [Lorentz.norm_def]
    have hC : 0 ≤ (if p = ∞ then (1 : ℝ) else p.toReal / (p.toReal - 1)) := by
      split_ifs with h
      · exact zero_le_one
      · have hp : 1 < p.toReal := ENNReal.toReal_one ▸
          (ENNReal.toReal_lt_toReal ENNReal.one_ne_top h).2 Fact.out
        exact div_nonneg (zero_le_one.trans hp.le) (sub_nonneg.2 hp.le)
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC ENNReal.toReal_nonneg) ?_
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal (Lorentz.eLorentzNorm_ne_top u)]
    refine (eMaximalLorentzNorm_le_const_mul_eLorentzNorm
      (Fact.out : 1 < p) (Fact.out : 1 ≤ q) u μ).trans_eq ?_
    congr 1; split_ifs <;> simp

end RearrangementIntegrals

/-! ### Section 3: Diagonal `L^{p,p} = L^p` Coincidence and Weak-`L^p` Chebyshev Bridge -/

section DiagonalAndWeakLpBridge

variable {α 𝕜 E : Type*} [MeasurableSpace α]

/-- **Unified diagonal bridge `L^{p,p}(μ) = L^p(μ)` and rearrangement equimeasurability.**
For any `μ`-a.e. strongly measurable `f : α → E`, `eLorentzNorm f p p μ`, `eLpNorm f p μ`, and
the `L^p((0, ∞), ds)` seminorm of `μ.decreasingRearrangement (‖f ·‖ₑ)` all coincide, and
membership `MemLorentz f p p μ ↔ MemLp f p μ` holds unconditionally. -/
theorem lorentz_pp_eq_lp_norm_bridge [TopologicalSpace E] [ContinuousENorm E]
    {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ) (p : ℝ≥0∞) :
    eLorentzNorm f p p μ = eLpNorm f p μ ∧
      eLpNorm (μ.decreasingRearrangement (‖f ·‖ₑ)) p (volume.restrict (Ioi (0 : ℝ))) =
        eLpNorm f p μ ∧
      (MemLorentz f p p μ ↔ MemLp f p μ) :=
  ⟨eLorentzNorm_same_eq_eLpNorm hf p,
    (equimeasurableENorm_decreasingRearrangement f μ).eLpNorm_eq
      (μ.measurable_decreasingRearrangement _).aestronglyMeasurable hf p,
    memLorentz_same_iff_memLp f p μ⟩

/-- **Carrier-level diagonal norm identity via `Lorentz.equivLp`.** For `1 < p ≤ ∞` and
`u : Lorentz E p p μ`, the rearrangement quasinorm `(eLorentzNorm u p p μ).toReal` equals the
Banach `L^p` norm `‖Lorentz.equivLp 𝕜 E p μ u‖`, while the Calderón norm `‖u‖` satisfies sharp
two-sided equivalence bounds against `‖Lorentz.equivLp 𝕜 E p μ u‖`. -/
theorem lorentz_carrier_pp_norm_eq_lp_norm [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : ℝ≥0∞) [Fact (1 < p)] {μ : Measure α} (u : Lorentz E p p μ) :
    (eLorentzNorm u p p μ).toReal = ‖Lorentz.equivLp 𝕜 E p μ u‖ ∧
      ‖Lorentz.equivLp 𝕜 E p μ u‖ ≤ ‖u‖ ∧
      ‖u‖ ≤ (if p = ∞ then 1 else p.toReal / (p.toReal - 1)) *
        ‖Lorentz.equivLp 𝕜 E p μ u‖ := by
  have heq : (eLorentzNorm u p p μ).toReal = ‖Lorentz.equivLp 𝕜 E p μ u‖ := by
    rw [Lp.norm_def, Lorentz.coeFn_equivLp,
      eLorentzNorm_same_eq_eLpNorm (Lorentz.aestronglyMeasurable u) p]
  have hcal := calderon_norm_equiv_rearrangement_bounds u
  exact ⟨heq, heq ▸ hcal.1, heq ▸ hcal.2⟩

/-- **Endpoint `L^{1,1}` rearrangement identity (`p = q = 1`).** For `μ`-a.e. strongly measurable
`f : α → E`, `eLorentzNorm f 1 1 μ = ∫⁻ x, ‖f x‖ₑ ∂μ`. -/
theorem eLorentzNorm_one_one_eq_lintegral_enorm [TopologicalSpace E] [ContinuousENorm E]
    {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm f 1 1 μ = ∫⁻ x, ‖f x‖ₑ ∂μ := by
  rw [eLorentzNorm_same_eq_eLpNorm hf 1, eLpNorm_one_eq_lintegral_eNorm hf]

/-- **Unconditional `L^{1,1}(μ) = L¹(μ)` Bochner integrability equivalence.** A mapping
`f : α → E` into a normed additive commutative group belongs to `MemLorentz f 1 1 μ` if and only
if `Integrable f μ`. -/
theorem memLorentz_one_one_iff_integrable [NormedAddCommGroup E]
    (f : α → E) (μ : Measure α) :
    MemLorentz f 1 1 μ ↔ Integrable f μ := by
  rw [memLorentz_same_iff_memLp, memLp_one_iff_integrable]

/-- **Weak-`L^p` (`L^{p,∞}`) Chebyshev tail characterization of norm bounds (`0 < p < ∞`).**
For any `C : ℝ≥0∞`, `eLorentzNorm f p ∞ μ ≤ C` holds if and only if
`ENNReal.ofReal t * d_f(t) ^ (1/p) ≤ C` for every threshold `t > 0`, and equivalently
`d_f(t) ≤ (C / t) ^ p` for every `t > 0`. -/
theorem eLorentzNorm_top_le_iff_enormDistribution_le [ENorm E]
    (f : α → E) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (μ : Measure α) (C : ℝ≥0∞) :
    eLorentzNorm f p ∞ μ ≤ C ↔
      ∀ t : ℝ, 0 < t →
        enormDistribution f μ (ENNReal.ofReal t) ≤ (C / ENNReal.ofReal t) ^ p.toReal := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt f hp0 hptop μ]
  have hpoint : ∀ {t : ℝ}, 0 < t →
      (ENNReal.ofReal t * μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (p⁻¹).toReal ≤ C ↔
        enormDistribution f μ (ENNReal.ofReal t) ≤ (C / ENNReal.ofReal t) ^ p.toReal) := by
    intro t ht
    have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.rpow_le_rpow_iff hp, ← ENNReal.rpow_mul, ENNReal.toReal_inv,
      inv_mul_cancel₀ hp.ne', ENNReal.rpow_one, enormDistribution_apply]
  exact ⟨fun h t ht ↦ (hpoint ht).1 ((le_iSup₂_of_le t ht le_rfl).trans h),
    fun h ↦ iSup₂_le fun t ht ↦ (hpoint ht).2 (h t ht)⟩

/-- **Weak-`L^p` membership iff finite Chebyshev tail constant (`0 < p < ∞`).** -/
theorem memLorentz_top_iff_exists_chebyshev_bound [TopologicalSpace E] [ENorm E]
    {f : α → E} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) {μ : Measure α} :
    MemLorentz f p ∞ μ ↔
      AEStronglyMeasurable f μ ∧
        ∃ C : ℝ≥0, ∀ t : ℝ, 0 < t →
          enormDistribution f μ (ENNReal.ofReal t) ≤
            ((C : ℝ≥0∞) / ENNReal.ofReal t) ^ p.toReal := by
  rw [memLorentz_iff]
  refine and_congr_right fun _ ↦ ⟨fun hlt ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · lift eLorentzNorm f p ∞ μ to ℝ≥0 using hlt.ne with C hC
    exact ⟨C, (eLorentzNorm_top_le_iff_enormDistribution_le f hp0 hptop μ C).1 hC.symm.le⟩
  · exact ((eLorentzNorm_top_le_iff_enormDistribution_le f hp0 hptop μ C).2 hC).trans_lt
      ENNReal.coe_lt_top

/-- **Markov–Chebyshev tail bound via weak-`L^p` inclusion (`0 < p < ∞`).** For any `μ`-a.e.
strongly measurable `f : α → E` and `t > 0`,
`enormDistribution f μ (ENNReal.ofReal t) ≤ (eLpNorm f p μ / ENNReal.ofReal t) ^ p.toReal`. -/
theorem chebyshev_enormDistribution_le_eLpNorm [TopologicalSpace E] [ContinuousENorm E]
    {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) {t : ℝ} (ht : 0 < t) :
    enormDistribution f μ (ENNReal.ofReal t) ≤
      (eLpNorm f p μ / ENNReal.ofReal t) ^ p.toReal :=
  (eLorentzNorm_top_le_iff_enormDistribution_le f hp0 hptop μ (eLpNorm f p μ)).1
    ((eLorentzNorm_top_right_le_same f p μ).trans_eq (eLorentzNorm_same_eq_eLpNorm hf p)) t ht

end DiagonalAndWeakLpBridge

/-! ### Section 4: Hardy–Littlewood Rearrangement Inequality and Peetre `K`-Functional Bridge -/

section HardyLittlewoodAndPeetre

variable {α E E₁ E₂ : Type*} [MeasurableSpace α]

/-- **Hardy–Littlewood rearrangement inequality on arbitrary measure spaces.** For any `μ`-a.e.
strongly measurable `f : α → E₁` and `g : α → E₂` into topological spaces with continuous
extended norms, `∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ ∫⁻ s in (0, ∞), f*(s) * g*(s)`. -/
theorem hardyLittlewood_rearrangement_integral_le
    [TopologicalSpace E₁] [ContinuousENorm E₁]
    [TopologicalSpace E₂] [ContinuousENorm E₂]
    {f : α → E₁} {g : α → E₂} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤
      ∫⁻ s in Ioi (0 : ℝ),
        μ.decreasingRearrangement (‖f ·‖ₑ) s * μ.decreasingRearrangement (‖g ·‖ₑ) s :=
  lintegral_enorm_mul_le_lintegral_decreasingRearrangement_mul hf hg

/-- If `f : α → E₁` and `g : α → E₂` are `μ`-a.e. strongly measurable and the lower rearrangement
product integral `∫⁻ s in (0, ∞), f*(s) * g*(s)` is finite, then `x ↦ ‖f x‖ * ‖g x‖` is Bochner
integrable with respect to `μ`. -/
theorem integrable_norm_mul_of_rearrangement_lintegral_lt_top
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    {f : α → E₁} {g : α → E₂} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfin : (∫⁻ s in Ioi (0 : ℝ),
      μ.decreasingRearrangement (‖f ·‖ₑ) s * μ.decreasingRearrangement (‖g ·‖ₑ) s) < ∞) :
    Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ := by
  refine ⟨hf.norm.mul hg.norm, ?_⟩
  have hle : (∫⁻ x, ‖‖f x‖ * ‖g x‖‖ₑ ∂μ) ≤
      ∫⁻ s in Ioi (0 : ℝ),
        μ.decreasingRearrangement (‖f ·‖ₑ) s * μ.decreasingRearrangement (‖g ·‖ₑ) s := by
    refine (lintegral_congr fun x ↦ ?_).trans_le
      (hardyLittlewood_rearrangement_integral_le hf hg)
    rw [Real.eNorm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  exact hle.trans_lt hfin

/-- **Bochner Hardy–Littlewood rearrangement inequality for normed-space mappings.** Whenever
`f : α → E₁` and `g : α → E₂` are `μ`-a.e. strongly measurable and
`∫⁻ s in (0, ∞), f*(s) * g*(s) < ∞`, the real rearrangement product is integrable on `(0, ∞)` and
`∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ ∫ s in (0, ∞), realDecreasingRearrangement f μ s *
realDecreasingRearrangement g μ s`. -/
theorem hardyLittlewood_bochner_integral_norm_le
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    {f : α → E₁} {g : α → E₂} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfin : (∫⁻ s in Ioi (0 : ℝ),
      μ.decreasingRearrangement (‖f ·‖ₑ) s * μ.decreasingRearrangement (‖g ·‖ₑ) s) < ∞) :
    IntegrableOn
        (fun s : ℝ ↦ realDecreasingRearrangement f μ s * realDecreasingRearrangement g μ s)
        (Ioi (0 : ℝ)) volume ∧
      (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤
        ∫ s in Ioi (0 : ℝ),
          realDecreasingRearrangement f μ s * realDecreasingRearrangement g μ s := by
  let P : ℝ → ℝ≥0∞ := fun s ↦
    μ.decreasingRearrangement (‖f ·‖ₑ) s * μ.decreasingRearrangement (‖g ·‖ₑ) s
  have hPm : Measurable P :=
    (μ.measurable_decreasingRearrangement _).mul (μ.measurable_decreasingRearrangement _)
  have hP_toReal : (fun s : ℝ ↦ (P s).toReal) =
      fun s ↦ realDecreasingRearrangement f μ s * realDecreasingRearrangement g μ s := by
    ext s; simp [P, realDecreasingRearrangement, ENNReal.toReal_mul]
  have hint_rearr : IntegrableOn
      (fun s : ℝ ↦ realDecreasingRearrangement f μ s * realDecreasingRearrangement g μ s)
      (Ioi (0 : ℝ)) volume := by
    rw [IntegrableOn, ← hP_toReal]
    exact integrable_toReal_of_lintegral_ne_top hPm.aemeasurable hfin.ne
  refine ⟨hint_rearr, ?_⟩
  have hlhs : (∫ x, ‖f x‖ * ‖g x‖ ∂μ) = (∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (hf.norm.mul hg.norm)]
    congr 1
    exact lintegral_congr fun x ↦ by
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  have hrhs : (∫ s in Ioi (0 : ℝ),
        realDecreasingRearrangement f μ s * realDecreasingRearrangement g μ s) =
      (∫⁻ s in Ioi (0 : ℝ), P s).toReal := by
    rw [← hP_toReal, integral_toReal hPm.aemeasurable (ae_lt_top hPm hfin.ne)]
  rw [hlhs, hrhs]
  exact ENNReal.toReal_mono hfin.ne (hardyLittlewood_rearrangement_integral_le hf hg)

/-- **Signed real Bochner Hardy–Littlewood rearrangement inequality.** For `μ`-a.e. strongly
measurable real functions `u, v : α → ℝ` with finite rearrangement product integral,
`|∫ x, u x * v x ∂μ| ≤ ∫ s in (0, ∞), |u|*(s) * |v|*(s)`. -/
theorem hardyLittlewood_abs_integral_mul_le
    {u v : α → ℝ} {μ : Measure α}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hfin : (∫⁻ s in Ioi (0 : ℝ),
      μ.decreasingRearrangement (‖u ·‖ₑ) s * μ.decreasingRearrangement (‖v ·‖ₑ) s) < ∞) :
    |∫ x, u x * v x ∂μ| ≤
      ∫ s in Ioi (0 : ℝ),
        realDecreasingRearrangement u μ s * realDecreasingRearrangement v μ s := by
  calc |∫ x, u x * v x ∂μ|
      = ‖∫ x, u x * v x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖u x * v x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖u x‖ * ‖v x‖ ∂μ := integral_congr_ae (Eventually.of_forall fun _ ↦ norm_mul _ _)
    _ ≤ _ := (hardyLittlewood_bochner_integral_norm_le hu hv hfin).2

/-- **Holmstedt–Peetre `K`-functional identity for `maximalRearrangement`.** For any `μ`-a.e.
strongly measurable `f : α → E` into a real normed space and any `t : ℝ`,
`ENNReal.ofReal t * f**(t)` equals the `(L¹, L^∞)` Peetre `K`-functional
`⨅ (f₀ + f₁ = f), ‖f₀‖_{L¹(μ)} + t ‖f₁‖_{L^∞(μ)}`. -/
theorem ofReal_mul_maximalRearrangement_eq_iInf_eLpNorm [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ) (t : ℝ) :
    ENNReal.ofReal t * μ.maximalRearrangement (‖f ·‖ₑ) t =
      ⨅ (f₀ : α → E) (f₁ : α → E) (_ : f₀ + f₁ = f),
        eLpNorm f₀ 1 μ + ENNReal.ofReal t * eLpNorm f₁ ∞ μ := by
  rw [μ.ofReal_mul_maximalRearrangement (‖f ·‖ₑ) t]
  exact μ.lintegral_decreasingRearrangement_enorm_eq_iInf_eLpNorm hf t

end HardyLittlewoodAndPeetre

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Weak-`L²` Chebyshev witness strictly outside `L²` on `((0, ∞), dx)`.** The canonical profile
`x ↦ x ^ (-1/2)` satisfies the Chebyshev tail bound `d_f(t) ≤ t⁻²` for all `t > 0` and belongs to
`MemLorentz · 2 ∞ (volume.restrict (Ioi 0))` while failing `MemLp · 2 (volume.restrict (Ioi 0))`. -/
theorem exists_weakLp_chebyshev_not_memLp_witness :
    ∃ f : ℝ → ℝ,
      MemLorentz f 2 ∞ (volume.restrict (Ioi (0 : ℝ))) ∧
        ¬ MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) ∧
        ∀ t : ℝ, 0 < t →
          enormDistribution f (volume.restrict (Ioi (0 : ℝ))) (ENNReal.ofReal t) ≤
            (1 / ENNReal.ofReal t) ^ (2 : ℝ) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let f := weakLpPowerProfile 2
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have hptop : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have htop_eq : eLorentzNorm f 2 ∞ ν = 1 := eLorentzNorm_weakLpPowerProfile_top hp0 hptop
  have hnot_lp : ¬ MemLp f 2 ν := by
    rw [← memLorentz_same_iff_memLp]
    exact not_memLorentz_weakLpPowerProfile hp0 hptop hp0 hptop
  have hcheb : ∀ t : ℝ, 0 < t →
      enormDistribution f ν (ENNReal.ofReal t) ≤ (1 / ENNReal.ofReal t) ^ (2 : ℝ) := by
    simpa [ENNReal.toReal_ofNat] using
      (eLorentzNorm_top_le_iff_enormDistribution_le f hp0 hptop ν 1).1 htop_eq.le
  exact ⟨f, memLorentz_weakLpPowerProfile_top hp0 hptop, hnot_lp, hcheb⟩

/-- **Strictness witness for the real Bochner Hardy–Littlewood rearrangement inequality.** On
`Fin 2` with counting measure, the disjoint real indicator functions `1_{0}` and `1_{1}` satisfy
`∫ x, ‖f x‖ * ‖g x‖ ∂count = 0 < 1 = ∫ s in (0, ∞), f*(s) * g*(s)`. -/
theorem exists_bochner_hardyLittlewood_strict_lt_witness :
    ∃ f g : Fin 2 → ℝ,
      AEStronglyMeasurable f Measure.count ∧
        AEStronglyMeasurable g Measure.count ∧
        (∫ x : Fin 2, ‖f x‖ * ‖g x‖ ∂Measure.count) = 0 ∧
        (∫ s in Ioi (0 : ℝ),
          realDecreasingRearrangement f Measure.count s *
            realDecreasingRearrangement g Measure.count s) = 1 ∧
        (∫ x : Fin 2, ‖f x‖ * ‖g x‖ ∂Measure.count) <
          ∫ s in Ioi (0 : ℝ),
            realDecreasingRearrangement f Measure.count s *
              realDecreasingRearrangement g Measure.count s := by
  let f : Fin 2 → ℝ := ({0} : Set (Fin 2)).indicator 1
  let g : Fin 2 → ℝ := ({1} : Set (Fin 2)).indicator 1
  have hfe : (‖f ·‖ₑ) = finTwoIndicatorZero := by
    ext x; fin_cases x <;> simp [f]
  have hge : (‖g ·‖ₑ) = finTwoIndicatorOne := by
    ext x; fin_cases x <;> simp [g]
  have hf_meas : AEStronglyMeasurable f Measure.count :=
    Measurable.of_discrete.aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g Measure.count :=
    Measurable.of_discrete.aestronglyMeasurable
  have hint0 : (∫ x : Fin 2, ‖f x‖ * ‖g x‖ ∂Measure.count) = 0 := by
    have hzero : (fun x : Fin 2 ↦ ‖f x‖ * ‖g x‖) = 0 := by
      ext x; fin_cases x <;> simp [f, g]
    rw [hzero, Pi.zero_def, integral_zero]
  have hrearr_eq :
      (∫ s in Ioi (0 : ℝ),
        realDecreasingRearrangement f Measure.count s *
          realDecreasingRearrangement g Measure.count s) = 1 := by
    let P : ℝ → ℝ≥0∞ := fun s ↦
      (Measure.count : Measure (Fin 2)).decreasingRearrangement finTwoIndicatorZero s *
        (Measure.count : Measure (Fin 2)).decreasingRearrangement finTwoIndicatorOne s
    have hPm : Measurable P :=
      ((Measure.count : Measure (Fin 2)).measurable_decreasingRearrangement _).mul
        ((Measure.count : Measure (Fin 2)).measurable_decreasingRearrangement _)
    have hP_lint : (∫⁻ s in Ioi (0 : ℝ), P s) = 1 :=
      lintegral_decreasingRearrangement_finTwoIndicatorZero_mul_finTwoIndicatorOne
    have hP_toReal :
        (fun s : ℝ ↦ realDecreasingRearrangement f Measure.count s *
          realDecreasingRearrangement g Measure.count s) = fun s ↦ (P s).toReal := by
      ext s
      simp [realDecreasingRearrangement, hfe, hge, P, ENNReal.toReal_mul]
    rw [hP_toReal, integral_toReal hPm.aemeasurable
      (ae_lt_top hPm (hP_lint ▸ ENNReal.one_ne_top)), hP_lint, ENNReal.toReal_one]
  exact ⟨f, g, hf_meas, hg_meas, hint0, hrearr_eq, by rw [hint0, hrearr_eq]; exact zero_lt_one⟩

end Witnesses

end MeasureTheory.RearrangementInterop
