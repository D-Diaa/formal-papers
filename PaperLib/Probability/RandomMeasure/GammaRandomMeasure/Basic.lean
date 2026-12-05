module

public import PaperLib.Probability.RandomMeasure.StickBreaking
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.Moments.MarkovKrein.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.RandomMeasure.Law

/-!
# Gamma Random Measures, Gamma–Dirichlet Factorization, and Existence Constructions

Kingman's gamma random measures on arbitrary measurable spaces `(X, 𝒳)` with finite nonzero base
measure `α`: marginal and disjoint-partition Gamma laws, exact Laplace functional, uniqueness in law
and permanence calculus, normalized total-mass/Dirichlet-process factorization, and universal
existence via both Tsilevich–Vershik–Yor Gamma–Dirichlet products and Kondratiev–da Silva–Streit–Us
Poisson Lévy–Itô jump integrals.

## Main declarations

- `ProbabilityTheory.IsGammaRandomMeasure`, `ProbabilityTheory.isGammaRandomMeasure_def`,
  `ProbabilityTheory.isGammaRandomMeasure_iff`,
  `ProbabilityTheory.IsGammaRandomMeasure.hasLaw_partition_fin`,
  `ProbabilityTheory.IsGammaRandomMeasure.hasLaw_partition`
- `ProbabilityTheory.IsGammaRandomMeasure.laplaceFunctional_eq_expNeg`,
  `ProbabilityTheory.IsGammaRandomMeasure.integral_exp_neg_integral_eq`,
  `ProbabilityTheory.IsGammaRandomMeasure.integral_exp_neg_integral_bcf_eq`
- `ProbabilityTheory.IsGammaRandomMeasure.map_eq`,
  `ProbabilityTheory.IsGammaRandomMeasure.of_identDistrib`,
  `ProbabilityTheory.IdentDistrib.isGammaRandomMeasure_iff`,
  `ProbabilityTheory.IsGammaRandomMeasure.congr`, `ProbabilityTheory.IsGammaRandomMeasure.map`
- `ProbabilityTheory.normalizeMeasure`, `ProbabilityTheory.measurable_normalizeMeasure`,
  `ProbabilityTheory.IsGammaRandomMeasure.isDirichletProcess_normalizeMeasure`,
  `ProbabilityTheory.IsGammaRandomMeasure.indepFun_real_univ_normalizeMeasure`
- `ProbabilityTheory.IndepFun.isGammaRandomMeasure_smul`,
  `ProbabilityTheory.gammaDirichletLaw`,
  `ProbabilityTheory.isGammaRandomMeasure_id_gammaDirichletLaw`,
  `ProbabilityTheory.exists_isGammaRandomMeasure`
- `ProbabilityTheory.standardGammaLevyDensity`, `ProbabilityTheory.standardGammaLevyMeasure`,
  `ProbabilityTheory.gammaPointIntensity`,
  `ProbabilityTheory.laplaceFunctional_levyItoJumpMeasure_gammaPointIntensity`,
  `ProbabilityTheory.isGammaRandomMeasure_levyItoJumpMeasure`,
  `ProbabilityTheory.map_levyItoJumpMeasure_eq_gammaDirichletLaw`
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal BoundedContinuousFunction ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Definition, basic projections, and joint partition laws -/

section Definition

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- A map `G : Ω → Measure X` is a **gamma random measure** with base measure `α` under `P` if `P`
is a probability measure, `G` is Giry-measurable, `α` is a finite nonzero measure on `X`, almost
every realization `G ω` is a finite measure, every `α`-null measurable set is almost surely
`G ω`-null, `G` is a completely random measure, and every measurable set `B` with `0 < α.real B` has
real mass `(G ω).real B` distributed as `gammaMeasure (α.real B) 1`. -/
def IsGammaRandomMeasure (P : Measure Ω) (G : Ω → Measure X) (α : Measure X) : Prop :=
  IsProbabilityMeasure P ∧ Measurable G ∧ (α univ ≠ 0 ∧ α univ < ∞) ∧
    (∀ᵐ ω ∂P, IsFiniteMeasure (G ω)) ∧
    (∀ B : Set X, MeasurableSet B → α B = 0 → ∀ᵐ ω ∂P, G ω B = 0) ∧
    IsCompletelyRandomMeasure P G ∧
    ∀ B : Set X, MeasurableSet B → 0 < α.real B →
      HasLaw (fun ω ↦ (G ω).real B) (gammaMeasure (α.real B) 1) P

/-- Defining equation for `ProbabilityTheory.IsGammaRandomMeasure`. -/
theorem isGammaRandomMeasure_def (P : Measure Ω) (G : Ω → Measure X) (α : Measure X) :
    IsGammaRandomMeasure P G α = (IsProbabilityMeasure P ∧ Measurable G ∧
      (α univ ≠ 0 ∧ α univ < ∞) ∧ (∀ᵐ ω ∂P, IsFiniteMeasure (G ω)) ∧
      (∀ B : Set X, MeasurableSet B → α B = 0 → ∀ᵐ ω ∂P, G ω B = 0) ∧
      IsCompletelyRandomMeasure P G ∧ ∀ B : Set X, MeasurableSet B → 0 < α.real B →
        HasLaw (fun ω ↦ (G ω).real B) (gammaMeasure (α.real B) 1) P) := rfl

/-- Logical characterization of `ProbabilityTheory.IsGammaRandomMeasure`. -/
@[simp, grind =]
theorem isGammaRandomMeasure_iff {P : Measure Ω} {G : Ω → Measure X} {α : Measure X} :
    IsGammaRandomMeasure P G α ↔ IsProbabilityMeasure P ∧ Measurable G ∧
      (α univ ≠ 0 ∧ α univ < ∞) ∧ (∀ᵐ ω ∂P, IsFiniteMeasure (G ω)) ∧
      (∀ B : Set X, MeasurableSet B → α B = 0 → ∀ᵐ ω ∂P, G ω B = 0) ∧
      IsCompletelyRandomMeasure P G ∧ ∀ B : Set X, MeasurableSet B → 0 < α.real B →
        HasLaw (fun ω ↦ (G ω).real B) (gammaMeasure (α.real B) 1) P := Iff.rfl

section Projections
variable {P : Measure Ω} {G : Ω → Measure X} {α : Measure X}

/-- The sample-space measure of a gamma random measure is a probability measure. -/
theorem IsGammaRandomMeasure.isProbabilityMeasure (h : IsGammaRandomMeasure P G α) :
    IsProbabilityMeasure P := h.1

/-- A gamma random measure is Giry-measurable. -/
@[fun_prop] theorem IsGammaRandomMeasure.measurable (h : IsGammaRandomMeasure P G α) :
    Measurable G := h.2.1

/-- The base measure of a gamma random measure has nonzero total mass. -/
theorem IsGammaRandomMeasure.base_univ_ne_zero (h : IsGammaRandomMeasure P G α) : α univ ≠ 0 :=
  h.2.2.1.1

/-- The base measure of a gamma random measure has finite total mass. -/
theorem IsGammaRandomMeasure.base_univ_lt_top (h : IsGammaRandomMeasure P G α) : α univ < ∞ :=
  h.2.2.1.2

/-- The base measure of a gamma random measure is a finite measure. -/
theorem IsGammaRandomMeasure.isFiniteMeasure_base (h : IsGammaRandomMeasure P G α) :
    IsFiniteMeasure α := ⟨h.base_univ_lt_top⟩

/-- The base measure of a gamma random measure is nonzero. -/
theorem IsGammaRandomMeasure.neZero_base (h : IsGammaRandomMeasure P G α) : NeZero α :=
  ⟨fun h0 ↦ h.base_univ_ne_zero (by simp [h0])⟩

/-- The real total base mass `α.real Set.univ` is strictly positive. -/
theorem IsGammaRandomMeasure.real_univ_pos (h : IsGammaRandomMeasure P G α) : 0 < α.real univ :=
  ENNReal.toReal_pos h.base_univ_ne_zero h.base_univ_lt_top.ne

/-- Almost every realization of a gamma random measure is a finite measure. -/
theorem IsGammaRandomMeasure.ae_isFiniteMeasure (h : IsGammaRandomMeasure P G α) :
    ∀ᵐ ω ∂P, IsFiniteMeasure (G ω) := h.2.2.2.1

/-- Every measurable set of zero base measure has zero random mass almost surely. -/
theorem IsGammaRandomMeasure.ae_apply_eq_zero (h : IsGammaRandomMeasure P G α) {B : Set X}
    (hB : MeasurableSet B) (hαB : α B = 0) : ∀ᵐ ω ∂P, G ω B = 0 := h.2.2.2.2.1 B hB hαB

/-- Every measurable set of zero base measure has zero real-valued random mass almost surely. -/
theorem IsGammaRandomMeasure.ae_real_apply_eq_zero (h : IsGammaRandomMeasure P G α) {B : Set X}
    (hB : MeasurableSet B) (hαB : α B = 0) : (fun ω ↦ (G ω).real B) =ᵐ[P] 0 :=
  (h.ae_apply_eq_zero hB hαB).mono fun _ hω ↦ by simp [measureReal_def, hω]

/-- A gamma random measure is completely random. -/
theorem IsGammaRandomMeasure.isCompletelyRandomMeasure (h : IsGammaRandomMeasure P G α) :
    IsCompletelyRandomMeasure P G := h.2.2.2.2.2.1

/-- On any measurable set `B` with `0 < α.real B`, `(G ω).real B` has law
`gammaMeasure (α.real B) 1`. -/
theorem IsGammaRandomMeasure.hasLaw_real_apply (h : IsGammaRandomMeasure P G α) {B : Set X}
    (hB : MeasurableSet B) (hpos : 0 < α.real B) :
    HasLaw (fun ω ↦ (G ω).real B) (gammaMeasure (α.real B) 1) P := h.2.2.2.2.2.2 B hB hpos

/-- The total real mass `ω ↦ (G ω).real Set.univ` has law `gammaMeasure (α.real Set.univ) 1`. -/
theorem IsGammaRandomMeasure.hasLaw_univ (h : IsGammaRandomMeasure P G α) :
    HasLaw (fun ω ↦ (G ω).real univ) (gammaMeasure (α.real univ) 1) P :=
  h.hasLaw_real_apply MeasurableSet.univ h.real_univ_pos

/-- Almost every realization of a gamma random measure has strictly positive real total mass. -/
theorem IsGammaRandomMeasure.ae_real_univ_pos (h : IsGammaRandomMeasure P G α) :
    ∀ᵐ ω ∂P, 0 < (G ω).real univ :=
  (ae_map_iff h.hasLaw_univ.aemeasurable measurableSet_Ioi).mp
    (h.hasLaw_univ.map_eq ▸ ae_pos_gammaMeasure (α.real univ) 1)

/-- Almost every realization of a gamma random measure has strictly positive total mass. -/
theorem IsGammaRandomMeasure.ae_univ_pos (h : IsGammaRandomMeasure P G α) :
    ∀ᵐ ω ∂P, 0 < G ω univ :=
  h.ae_real_univ_pos.mono fun _ hω ↦ pos_iff_ne_zero.mpr fun h0 ↦
    hω.ne' (by simp [measureReal_def, h0])

/-- Almost every realization of a gamma random measure assigns finite mass to any set `B`. -/
theorem IsGammaRandomMeasure.ae_apply_ne_top (h : IsGammaRandomMeasure P G α) (B : Set X) :
    ∀ᵐ ω ∂P, G ω B ≠ ⊤ :=
  h.ae_isFiniteMeasure.mono fun ω hω ↦ by let _ := hω; exact measure_ne_top (G ω) B

/-- For every measurable set `A`, the real evaluation `ω ↦ (G ω).real A` is measurable. -/
@[fun_prop] theorem IsGammaRandomMeasure.measurable_real_apply (h : IsGammaRandomMeasure P G α)
    {A : Set X} (hA : MeasurableSet A) : Measurable fun ω ↦ (G ω).real A :=
  ENNReal.measurable_toReal.comp ((Measure.measurable_coe hA).comp h.measurable)

/-- Joint Gamma law of evaluations on any `Fin k`-indexed pairwise disjoint measurable family with
strictly positive real base masses. -/
theorem IsGammaRandomMeasure.hasLaw_partition_fin (h : IsGammaRandomMeasure P G α)
    {k : ℕ} {A : Fin k → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) (hpos : ∀ i, 0 < α.real (A i)) :
    HasLaw (fun ω i ↦ (G ω).real (A i)) (Measure.pi fun i ↦ gammaMeasure (α.real (A i)) 1) P := by
  let _ := h.isProbabilityMeasure
  let _ (i : Fin k) : IsProbabilityMeasure (gammaMeasure (α.real (A i)) 1) :=
    isProbabilityMeasure_gammaMeasure (hpos i) one_pos
  exact ((h.isCompletelyRandomMeasure.iIndepFun hA hd).comp (fun _ ↦ ENNReal.toReal)
    (fun _ ↦ ENNReal.measurable_toReal)).hasLaw_pi fun i ↦ h.hasLaw_real_apply (hA i) (hpos i)

/-- Joint Gamma law of evaluations on any finite-type pairwise disjoint measurable family with
strictly positive real base masses. -/
theorem IsGammaRandomMeasure.hasLaw_partition {ι : Type*} [Fintype ι]
    (h : IsGammaRandomMeasure P G α) {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) (hpos : ∀ i, 0 < α.real (A i)) :
    HasLaw (fun ω i ↦ (G ω).real (A i)) (Measure.pi fun i ↦ gammaMeasure (α.real (A i)) 1) P := by
  let _ := h.isProbabilityMeasure
  let _ (i : ι) : IsProbabilityMeasure (gammaMeasure (α.real (A i)) 1) :=
    isProbabilityMeasure_gammaMeasure (hpos i) one_pos
  let e := Fintype.equivFin ι
  exact (((h.isCompletelyRandomMeasure.iIndepFun (A := fun j ↦ A (e.symm j)) (fun j ↦ hA _)
    fun _ _ hij ↦ hd (e.symm.injective.ne hij)).of_precomp e.symm.surjective).comp
      (fun _ ↦ ENNReal.toReal) (fun _ ↦ ENNReal.measurable_toReal)).hasLaw_pi
      fun i ↦ h.hasLaw_real_apply (hA i) (hpos i)

end Projections
end Definition

/-! ### Laplace functional of a gamma random measure -/

section LaplaceFunctional

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {G : Ω → Measure X} {α : Measure X}

private lemma expNeg_ofReal_eq_ofReal_exp {t : ℝ} (ht : 0 ≤ t) :
    (ENNReal.expNeg (ENNReal.ofReal t) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-t)) := by
  rw [← ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, ENNReal.expNeg_coe,
    show ((ENNReal.ofReal t).toNNReal : ℝ) = t from ENNReal.toReal_ofReal ht]
  rfl

private lemma laplaceFunctional_indicator_ofReal_gamma
    (h : IsGammaRandomMeasure P G α) {A : Set X} (hA : MeasurableSet A) {c : ℝ} (hc : 0 ≤ c) :
    P.laplaceFunctional G (A.indicator fun _ ↦ ENNReal.ofReal c) =
      (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (Real.log (1 + A.indicator (fun _ ↦ c) x)) ∂α) :
        ℝ≥0∞) := by
  let _ := h.isProbabilityMeasure
  let _ := h.isFiniteMeasure_base
  have hlog_eq : (fun x ↦ ENNReal.ofReal (Real.log (1 + A.indicator (fun _ ↦ c) x))) =
      A.indicator fun _ ↦ ENNReal.ofReal (Real.log (1 + c)) := by
    ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [Measure.laplaceFunctional_indicator_const _ _ hA, hlog_eq, lintegral_indicator_const hA,
    mul_comm]
  by_cases hαA : α A = 0
  · have hae : (fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal c * G ω A) : ℝ≥0∞)) =ᵐ[P]
        fun _ ↦ 1 := (h.ae_apply_eq_zero hA hαA).mono fun ω hω ↦ by simp [hω]
    rw [lintegral_congr_ae hae, lintegral_const, one_mul, measure_univ, hαA, zero_mul,
      ENNReal.expNeg_zero, ENNReal.coe_one]
  · have hpos : 0 < α.real A := ENNReal.toReal_pos hαA (measure_ne_top α A)
    let _ := isProbabilityMeasure_gammaMeasure hpos one_pos
    have hae : (fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal c * G ω A) : ℝ≥0∞)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (Real.exp (-c * (G ω).real A)) := by
      filter_upwards [h.ae_apply_ne_top A] with ω hω
      rw [← ofReal_measureReal (s := A) (μ := G ω), ← ENNReal.ofReal_mul hc,
        expNeg_ofReal_eq_ofReal_exp (mul_nonneg hc measureReal_nonneg), neg_mul]
    rw [lintegral_congr_ae hae, (h.hasLaw_real_apply hA hpos).lintegral_comp
        (f := fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-c * y))) (by fun_prop)]
    have hint : Integrable (fun y : ℝ ↦ Real.exp (-c * y)) (gammaMeasure (α.real A) 1) :=
      Integrable.of_bound (by fun_prop) 1 <| (ae_pos_gammaMeasure (α.real A) 1).mono fun y hy ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]; nlinarith [hy.le]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    have hmgf := TauCeti.Probability.mgf_id_gammaMeasure hpos one_pos (t := -c) (by linarith)
    simp only [mgf, id_eq, div_one] at hmgf
    rw [hmgf, show (1 - -c) = 1 + c by ring, Real.rpow_def_of_pos (by linarith),
      show Real.log (1 + c) * -(α.real A) = -(α.real A * Real.log (1 + c)) by ring,
      ← expNeg_ofReal_eq_ofReal_exp (mul_nonneg measureReal_nonneg (Real.log_nonneg (by linarith))),
      ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]

private lemma laplaceFunctional_simpleFunc_gamma
    (h : IsGammaRandomMeasure P G α) (s : SimpleFunc X ℝ≥0∞) (hs : ∀ x, s x ≠ ⊤) :
    P.laplaceFunctional G s =
      (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (Real.log (1 + (s x).toReal)) ∂α) : ℝ≥0∞) := by
  classical
  let e := s.range.equivFin
  let v : Fin s.range.card → ℝ≥0∞ := fun i ↦ (e.symm i).1
  let A : Fin s.range.card → Set X := fun i ↦ s ⁻¹' {v i}
  have hA (i : Fin s.range.card) : MeasurableSet (A i) := s.measurableSet_preimage {v i}
  have hd : Pairwise (Disjoint on A) := fun i j hij ↦
    (Set.disjoint_singleton.mpr fun heq ↦ hij (e.symm.injective (Subtype.ext heq))).preimage s
  have hs_eq (x : X) :
      s x = ∑ i, (A i).indicator (fun _ ↦ ENNReal.ofReal (v i).toReal) x := by
    let i₀ := e ⟨s x, s.mem_range_self x⟩
    have hv0 : v i₀ = s x := by simp [v, i₀]
    rw [Finset.sum_eq_single i₀]
    · simp only [A, hv0, mem_preimage, mem_singleton_iff, indicator_of_mem]
      exact (ENNReal.ofReal_toReal (hs x)).symm
    · intro j _ hj
      simp [show x ∉ A j from fun hm ↦ hj (e.symm.injective (Subtype.ext (hv0.trans hm))).symm]
    · simp
  have hlog_eq (x : X) :
      ENNReal.ofReal (Real.log (1 + (s x).toReal)) =
        ∑ i, ENNReal.ofReal (Real.log (1 + (A i).indicator (fun _ ↦ (v i).toReal) x)) := by
    let i₀ := e ⟨s x, s.mem_range_self x⟩
    have hv0 : v i₀ = s x := by simp [v, i₀]
    rw [Finset.sum_eq_single i₀]
    · simp [A, hv0]
    · intro j _ hj
      simp [show x ∉ A j from fun hm ↦ hj (e.symm.injective (Subtype.ext (hv0.trans hm))).symm]
    · simp
  conv_lhs =>
    rw [show (s : X → ℝ≥0∞) =
        fun x ↦ ∑ i, (A i).indicator (fun _ ↦ ENNReal.ofReal (v i).toReal) x from funext hs_eq]
  rw [h.isCompletelyRandomMeasure.laplaceFunctional_sum_indicator hA hd fun _ ↦ measurable_const]
  simp_rw [laplaceFunctional_indicator_ofReal_gamma h (hA _) ENNReal.toReal_nonneg]
  rw [← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum]
  congr 2
  rw [lintegral_congr hlog_eq, ← lintegral_finsetSum
    (f := fun i x ↦ ENNReal.ofReal (Real.log (1 + (A i).indicator (fun _ ↦ (v i).toReal) x)))
    Finset.univ fun i _ ↦ ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
      (measurable_const.add (measurable_const.indicator (hA i))))]

/-- **Laplace functional of a gamma random measure.** For any measurable nonnegative test function
`f : X → ℝ`,
`∫⁻ ω, expNeg (∫⁻ x, ofReal (f x) ∂G ω) ∂P = expNeg (∫⁻ x, ofReal (log (1 + f x)) ∂α)`. -/
theorem IsGammaRandomMeasure.laplaceFunctional_eq_expNeg (h : IsGammaRandomMeasure P G α)
    {f : X → ℝ} (hf : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫⁻ ω, (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (f x) ∂G ω) : ℝ≥0∞) ∂P =
      (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (Real.log (1 + f x)) ∂α) : ℝ≥0∞) := by
  let _ := h.isProbabilityMeasure
  let g : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  let fn : ℕ → SimpleFunc X ℝ≥0∞ := SimpleFunc.eapprox g
  have hfn_m (n : ℕ) : Measurable (fn n : X → ℝ≥0∞) := (fn n).measurable
  have hfn_mono : Monotone (fun n x ↦ (fn n x : ℝ≥0∞)) := SimpleFunc.monotone_eapprox g
  have hfn_sup : (fun x ↦ ⨆ n, (fn n x : ℝ≥0∞)) = g :=
    funext (SimpleFunc.iSup_eapprox_apply hf.ennreal_ofReal)
  have hfn_ne_top (n : ℕ) (x : X) : fn n x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_iSup (fun m ↦ (fn m x : ℝ≥0∞)) n).trans_eq (congrFun hfn_sup x))
  have hlim_lhs : Tendsto (fun n ↦ P.laplaceFunctional G (fn n)) atTop
      (𝓝 (P.laplaceFunctional G g)) := by
    simpa only [hfn_sup] using Measure.tendsto_laplaceFunctional_iSup h.measurable hfn_m hfn_mono
  have hlog_m (n : ℕ) : Measurable fun x ↦ ENNReal.ofReal (Real.log (1 + (fn n x).toReal)) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_log.comp (measurable_const.add (fn n).measurable.ennreal_toReal))
  have hlog_mono : Monotone fun n x ↦ ENNReal.ofReal (Real.log (1 + (fn n x).toReal)) :=
    fun m n hmn x ↦ ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity)
      (by linarith [ENNReal.toReal_mono (hfn_ne_top n x) (hfn_mono hmn x)]))
  have hlog_sup (x : X) : ⨆ n, ENNReal.ofReal (Real.log (1 + (fn n x).toReal)) =
      ENNReal.ofReal (Real.log (1 + f x)) := by
    refine tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hlog_mono hmn x) ?_
    have htoReal : Tendsto (fun n ↦ (fn n x).toReal) atTop (𝓝 (g x).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp <| by
        change Tendsto (fun n ↦ (fn n x : ℝ≥0∞)) atTop (𝓝 (g x))
        rw [← congrFun hfn_sup x]; exact tendsto_atTop_iSup fun m n hmn ↦ hfn_mono hmn x
    rw [ENNReal.toReal_ofReal (hf_nn x)] at htoReal
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuousAt_log (by linarith [hf_nn x])).tendsto.comp
        (tendsto_const_nhds.add htoReal))
  have hlim_rhs : Tendsto
      (fun n ↦ (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (Real.log (1 + (fn n x).toReal)) ∂α) : ℝ≥0∞))
      atTop (𝓝 (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (Real.log (1 + f x)) ∂α) : ℝ≥0∞)) := by
    refine (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp ?_
    rw [show (fun x ↦ ENNReal.ofReal (Real.log (1 + f x))) =
        fun x ↦ ⨆ n, ENNReal.ofReal (Real.log (1 + (fn n x).toReal)) from (funext hlog_sup).symm,
      lintegral_iSup hlog_m fun _ _ hmn x ↦ hlog_mono hmn x]
    exact tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono fun x ↦ hlog_mono hmn x
  simp_rw [fun n ↦ laplaceFunctional_simpleFunc_gamma h (fn n) (hfn_ne_top n)] at hlim_lhs
  rw [Measure.laplaceFunctional_def] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- **Bochner Laplace functional of a gamma random measure.** For any bounded nonnegative
measurable function `f : X → ℝ`,
`∫ ω, Real.exp (-∫ x, f x ∂G ω) ∂P = Real.exp (-∫ x, Real.log (1 + f x) ∂α)`. -/
theorem IsGammaRandomMeasure.integral_exp_neg_integral_eq (h : IsGammaRandomMeasure P G α)
    {f : X → ℝ} (hf : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) {C : ℝ} (hfb : ∀ x, f x ≤ C) :
    ∫ ω, Real.exp (-∫ x, f x ∂G ω) ∂P = Real.exp (-∫ x, Real.log (1 + f x) ∂α) := by
  let _ := h.isProbabilityMeasure
  let _ := h.isFiniteMeasure_base
  have hL := h.laplaceFunctional_eq_expNeg hf hf_nn
  have hlog_int : Integrable (fun x ↦ Real.log (1 + f x)) α :=
    Integrable.of_bound (Real.measurable_log.comp (measurable_const.add hf)).aestronglyMeasurable
      (Real.log (1 + max C 0)) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [hf_nn x]))]
        exact Real.log_le_log (by linarith [hf_nn x]) (by linarith [hfb x, le_max_left C 0]))
  have hlog_nn : ∀ᵐ x ∂α, 0 ≤ Real.log (1 + f x) :=
    ae_of_all _ fun x ↦ Real.log_nonneg (by linarith [hf_nn x])
  have hlhs_int : Integrable (fun ω ↦ Real.exp (-∫ x, f x ∂G ω)) P :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp
        ((PaperLib.ProbabilityTheory.measurable_integral_real hf).comp
          h.measurable).neg).aestronglyMeasurable
      1 <| h.ae_isFiniteMeasure.mono fun ω hω ↦ by
        let _ := hω
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
        exact integral_nonneg hf_nn
  have hae_lhs : (fun ω ↦ (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (f x) ∂G ω) : ℝ≥0∞)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (Real.exp (-∫ x, f x ∂G ω)) := by
    filter_upwards [h.ae_isFiniteMeasure] with ω hω
    let _ := hω
    have hfi : Integrable f (G ω) := Integrable.of_bound hf.aestronglyMeasurable (max C 0)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hf_nn x)]; exact (hfb x).trans (le_max_left C 0))
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf_nn),
      expNeg_ofReal_eq_ofReal_exp (integral_nonneg hf_nn)]
  rw [lintegral_congr_ae hae_lhs, ← ofReal_integral_eq_lintegral_ofReal hlhs_int
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hlog_int hlog_nn,
    expNeg_ofReal_eq_ofReal_exp (integral_nonneg_of_ae hlog_nn)] at hL
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)
    (Real.exp_nonneg _)).mp hL

/-- **Bochner Laplace functional for nonnegative bounded continuous test functions.** -/
theorem IsGammaRandomMeasure.integral_exp_neg_integral_bcf_eq [TopologicalSpace X]
    [OpensMeasurableSpace X] (h : IsGammaRandomMeasure P G α) (f : X →ᵇ ℝ)
    (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ ω, Real.exp (-∫ x, f x ∂G ω) ∂P = Real.exp (-∫ x, Real.log (1 + f x) ∂α) :=
  h.integral_exp_neg_integral_eq f.continuous.measurable hf_nn fun x ↦
    (le_abs_self _).trans (f.norm_coe_le_norm x)

end LaplaceFunctional

/-! ### Uniqueness in law and permanence calculus -/

section UniquenessAndPermanence

variable {Ω Ω' X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace Y]

/-- The Giry event `{μ : Measure X | IsFiniteMeasure μ}` is measurable. -/
theorem measurableSet_isFiniteMeasure :
    MeasurableSet {μ : Measure X | IsFiniteMeasure μ} := by
  have heq : {μ : Measure X | IsFiniteMeasure μ} = {μ : Measure X | μ univ < ∞} := by
    ext μ; exact ⟨fun h ↦ h.measure_univ_lt_top, fun h ↦ ⟨h⟩⟩
  exact heq ▸ measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const

/-- **Uniqueness in law of gamma random measures.** On any measurable space `(X, 𝒳)`, two gamma
random measures `G₁` and `G₂` with the same base measure `α` have the same Giry law on `Measure X`.
-/
theorem IsGammaRandomMeasure.map_eq {P₁ : Measure Ω} {P₂ : Measure Ω'}
    {G₁ : Ω → Measure X} {G₂ : Ω' → Measure X} {α : Measure X}
    (h₁ : IsGammaRandomMeasure P₁ G₁ α) (h₂ : IsGammaRandomMeasure P₂ G₂ α) :
    P₁.map G₁ = P₂.map G₂ := by
  classical
  let _ := h₁.isProbabilityMeasure
  let _ := h₂.isProbabilityMeasure
  let _ := h₁.isFiniteMeasure_base
  refine (Measure.map_eq_iff_forall_map_eval_eq_of_pairwise_disjoint
    h₁.measurable.aemeasurable h₂.measurable.aemeasurable).mpr fun n A hA hd ↦ ?_
  have hmarg (i : Fin n) :
      P₁.map (fun ω ↦ G₁ ω (A i)) = P₂.map (fun ω ↦ G₂ ω (A i)) := by
    by_cases hα0 : α (A i) = 0
    · have h1 : (fun ω ↦ G₁ ω (A i)) =ᵐ[P₁] fun _ ↦ 0 := h₁.ae_apply_eq_zero (hA i) hα0
      have h2 : (fun ω ↦ G₂ ω (A i)) =ᵐ[P₂] fun _ ↦ 0 := h₂.ae_apply_eq_zero (hA i) hα0
      rw [Measure.map_congr h1, Measure.map_const, measure_univ, one_smul,
        Measure.map_congr h2, Measure.map_const, measure_univ, one_smul]
    · have hpos : 0 < α.real (A i) := ENNReal.toReal_pos hα0 (measure_ne_top α (A i))
      have h1 : (fun ω ↦ G₁ ω (A i)) =ᵐ[P₁] fun ω ↦ ENNReal.ofReal ((G₁ ω).real (A i)) :=
        (h₁.ae_apply_ne_top (A i)).mono fun ω hω ↦ by
          dsimp only; rw [measureReal_def, ENNReal.ofReal_toReal hω]
      have h2 : (fun ω ↦ G₂ ω (A i)) =ᵐ[P₂] fun ω ↦ ENNReal.ofReal ((G₂ ω).real (A i)) :=
        (h₂.ae_apply_ne_top (A i)).mono fun ω hω ↦ by
          dsimp only; rw [measureReal_def, ENNReal.ofReal_toReal hω]
      rw [Measure.map_congr h1, Measure.map_congr h2,
        show (fun ω ↦ ENNReal.ofReal ((G₁ ω).real (A i))) =
          ENNReal.ofReal ∘ fun ω ↦ (G₁ ω).real (A i) from rfl,
        show (fun ω ↦ ENNReal.ofReal ((G₂ ω).real (A i))) =
          ENNReal.ofReal ∘ fun ω ↦ (G₂ ω).real (A i) from rfl,
        ← Measure.map_map ENNReal.measurable_ofReal (h₁.measurable_real_apply (hA i)),
        ← Measure.map_map ENNReal.measurable_ofReal (h₂.measurable_real_apply (hA i)),
        (h₁.hasLaw_real_apply (hA i) hpos).map_eq, (h₂.hasLaw_real_apply (hA i) hpos).map_eq]
  have h1 : P₁.map (fun ω i ↦ G₁ ω (A i)) =
      Measure.pi fun i ↦ P₁.map (fun ω ↦ G₁ ω (A i)) :=
    (h₁.isCompletelyRandomMeasure.iIndepFun hA hd).map_fun_eq_pi_map fun i ↦
      ((Measure.measurable_coe (hA i)).comp h₁.measurable).aemeasurable
  have h2 : P₂.map (fun ω i ↦ G₂ ω (A i)) =
      Measure.pi fun i ↦ P₂.map (fun ω ↦ G₂ ω (A i)) :=
    (h₂.isCompletelyRandomMeasure.iIndepFun hA hd).map_fun_eq_pi_map fun i ↦
      ((Measure.measurable_coe (hA i)).comp h₂.measurable).aemeasurable
  rw [h1, h2]
  exact congrArg Measure.pi (funext hmarg)

/-- Distributional invariance of gamma random measures. -/
theorem IsGammaRandomMeasure.of_identDistrib {P : Measure Ω} {P' : Measure Ω'}
    {G : Ω → Measure X} {G' : Ω' → Measure X} {α : Measure X}
    (h : IsGammaRandomMeasure P G α) (hG' : Measurable G') (hLaw : IdentDistrib G G' P P') :
    IsGammaRandomMeasure P' G' α := by
  let _ := h.isProbabilityMeasure
  let _ : IsProbabilityMeasure P' :=
    (hLaw.hasLaw (hasLaw_map h.measurable.aemeasurable)).isProbabilityMeasure
  refine ⟨inferInstance, hG', ⟨h.base_univ_ne_zero, h.base_univ_lt_top⟩,
    hLaw.ae_snd measurableSet_isFiniteMeasure h.ae_isFiniteMeasure,
    fun B hB hαB ↦ (hLaw.comp (Measure.measurable_coe hB)).ae_snd (measurableSet_singleton 0)
      (h.ae_apply_eq_zero hB hαB),
    h.isCompletelyRandomMeasure.of_identDistrib hG' hLaw, fun B hB hpos ↦
      (hLaw.comp (ENNReal.measurable_toReal.comp (Measure.measurable_coe hB))).hasLaw
        (h.hasLaw_real_apply hB hpos)⟩

/-- Identically distributed measurable random measures share `IsGammaRandomMeasure`. -/
theorem IdentDistrib.isGammaRandomMeasure_iff {P : Measure Ω} {P' : Measure Ω'}
    {G : Ω → Measure X} {G' : Ω' → Measure X} {α : Measure X}
    (hLaw : IdentDistrib G G' P P') (hG : Measurable G) (hG' : Measurable G') :
    IsGammaRandomMeasure P G α ↔ IsGammaRandomMeasure P' G' α :=
  ⟨fun h ↦ h.of_identDistrib hG' hLaw, fun h ↦ h.of_identDistrib hG hLaw.symm⟩

/-- Almost-sure congruence for gamma random measures. -/
theorem IsGammaRandomMeasure.congr {P : Measure Ω} {G G' : Ω → Measure X} {α : Measure X}
    (h : IsGammaRandomMeasure P G α) (hG' : Measurable G') (hGG' : G =ᵐ[P] G') :
    IsGammaRandomMeasure P G' α :=
  h.of_identDistrib hG' (.of_ae_eq h.measurable.aemeasurable hGG')

/-- Pushforward coarsening of a gamma random measure along a measurable map `q : X → Y`. -/
theorem IsGammaRandomMeasure.map {P : Measure Ω} {G : Ω → Measure X} {α : Measure X}
    (h : IsGammaRandomMeasure P G α) {q : X → Y} (hq : Measurable q) :
    IsGammaRandomMeasure P (fun ω ↦ (G ω).map q) (α.map q) := by
  have huniv : (α.map q) univ = α univ := by
    rw [Measure.map_apply hq MeasurableSet.univ, preimage_univ]
  refine ⟨h.isProbabilityMeasure, (Measure.measurable_map q hq).comp h.measurable,
    ⟨huniv ▸ h.base_univ_ne_zero, huniv ▸ h.base_univ_lt_top⟩,
    h.ae_isFiniteMeasure.mono fun ω hω ↦ ⟨by
      let _ := hω
      rw [Measure.map_apply hq MeasurableSet.univ, preimage_univ]
      exact measure_lt_top (G ω) univ⟩,
    fun B hB hαB ↦ by
      rw [Measure.map_apply hq hB] at hαB
      filter_upwards [h.ae_apply_eq_zero (hq hB) hαB] with ω hω
      rw [Measure.map_apply hq hB, hω],
    h.isCompletelyRandomMeasure.map hq, fun B hB hpos ↦ by
      have hpre_base : (α.map q).real B = α.real (q ⁻¹' B) := map_measureReal_apply hq hB
      rw [hpre_base] at hpos ⊢
      refine (h.hasLaw_real_apply (hq hB) hpos).congr (.of_forall fun ω ↦ ?_)
      dsimp only; exact map_measureReal_apply hq hB⟩

end UniquenessAndPermanence

/-! ### Measure normalization and Gamma–Dirichlet factorization -/

section Factorization

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- Normalization of a measure by its total mass: `normalizeMeasure μ = (μ Set.univ)⁻¹ • μ`. -/
def normalizeMeasure (μ : Measure X) : Measure X := (μ univ)⁻¹ • μ

/-- Defining equation for `ProbabilityTheory.normalizeMeasure`. -/
theorem normalizeMeasure_def (μ : Measure X) : normalizeMeasure μ = (μ univ)⁻¹ • μ := rfl

/-- Set evaluation formula for `ProbabilityTheory.normalizeMeasure`. -/
@[simp, grind =] theorem normalizeMeasure_apply (μ : Measure X) (A : Set X) :
    normalizeMeasure μ A = (μ univ)⁻¹ * μ A := by
  rw [normalizeMeasure_def, smul_apply, smul_eq_mul]

/-- Real-valued set evaluation formula for `ProbabilityTheory.normalizeMeasure`. -/
theorem normalizeMeasure_real_apply (μ : Measure X) (A : Set X) :
    (normalizeMeasure μ).real A = μ.real A / μ.real univ := by
  rw [measureReal_def, normalizeMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, div_eq_mul_inv, mul_comm]

/-- A finite nonzero measure normalizes to a probability measure. -/
theorem isProbabilityMeasure_normalizeMeasure {μ : Measure X} (h0 : μ univ ≠ 0)
    (htop : μ univ < ∞) : IsProbabilityMeasure (normalizeMeasure μ) :=
  ⟨by rw [normalizeMeasure_apply, ENNReal.inv_mul_cancel h0 htop.ne]⟩

/-- Normalization `μ ↦ normalizeMeasure μ` is Giry-measurable on `Measure X`. -/
@[fun_prop] theorem measurable_normalizeMeasure : Measurable (normalizeMeasure (X := X)) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [normalizeMeasure_apply]
    exact ((Measure.measurable_coe .univ).inv).mul (Measure.measurable_coe hs)

/-- Scaling by a finite nonzero scalar leaves `normalizeMeasure` invariant. -/
theorem normalizeMeasure_smul {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞) (μ : Measure X) :
    normalizeMeasure (c • μ) = normalizeMeasure μ := by
  ext A _
  rw [normalizeMeasure_apply, normalizeMeasure_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop), mul_comm c⁻¹, mul_assoc,
    ← mul_assoc c⁻¹, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

/-- Normalization leaves probability measures unchanged. -/
@[simp, grind =] theorem normalizeMeasure_of_isProbabilityMeasure (μ : Measure X)
    [IsProbabilityMeasure μ] : normalizeMeasure μ = μ := by
  ext A _; simp [normalizeMeasure_apply]

/-- Normalization commutes with pushforward along any measurable map. -/
theorem normalizeMeasure_map {q : X → Y} (hq : Measurable q) (μ : Measure X) :
    normalizeMeasure (μ.map q) = (normalizeMeasure μ).map q := by
  ext B hB
  rw [normalizeMeasure_apply, Measure.map_apply hq MeasurableSet.univ, preimage_univ,
    Measure.map_apply hq hB, Measure.map_apply hq hB, normalizeMeasure_apply]

private lemma exists_pos_partition_of_cover {κ : Type*} [Finite κ] {α : Measure X}
    [IsFiniteMeasure α] (hα_pos : 0 < α.real univ) {C : κ → Set X}
    (hCm : ∀ k, MeasurableSet (C k)) (hCd : Pairwise (Disjoint on C)) (hCu : (⋃ k, C k) = univ) :
    let Ipos := {k : κ // 0 < α.real (C k)}
    ∃ (_ : Nonempty Ipos) (Nset : Set X) (A : Ipos → Set X),
      MeasurableSet Nset ∧ α Nset = 0 ∧ (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧
      (⋃ i, A i) = univ ∧ (∀ i, 0 < α.real (A i)) ∧
      ∀ (μ : Measure X), μ Nset = 0 → ∀ i : Ipos, μ (A i) = μ (C i.1) := by
  classical
  let _ := Fintype.ofFinite κ
  intro Ipos
  have hIpos : Nonempty Ipos := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have hsum : ∑ k : κ, α.real (C k) = α.real univ := by
      rw [← hCu, measureReal_iUnion_fintype hCd hCm fun k ↦ measure_ne_top α (C k)]
    have h0 : ∑ k : κ, α.real (C k) = 0 := Finset.sum_eq_zero fun k _ ↦
      le_antisymm (not_lt.mp fun hp ↦ isEmptyElim (⟨k, hp⟩ : Ipos)) measureReal_nonneg
    linarith
  let ε₀ : Ipos := Classical.arbitrary Ipos
  let Nset : Set X := ⋃ (k : κ) (_ : α (C k) = 0), C k
  have hNm : MeasurableSet Nset :=
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hCm _
  have hα_zero (k : κ) (hnot : ¬ 0 < α.real (C k)) : α (C k) = 0 :=
    by_contra fun hne ↦ hnot (ENNReal.toReal_pos hne (measure_ne_top α (C k)))
  have hN_null : α Nset = 0 := measure_iUnion_null fun _ ↦ measure_iUnion_null fun h0 ↦ h0
  let A (i : Ipos) : Set X := if i = ε₀ then C i.1 ∪ Nset else C i.1
  have hAm (i : Ipos) : MeasurableSet (A i) := by
    dsimp [A]; split_ifs; exacts [(hCm i.1).union hNm, hCm i.1]
  have hC_disj_N (i : Ipos) : Disjoint (C i.1) Nset :=
    Set.disjoint_iUnion₂_right.mpr fun k h0 ↦ hCd fun heq ↦
      i.2.ne' (by rw [heq, measureReal_def, h0, ENNReal.toReal_zero])
  have hAd : Pairwise (Disjoint on A) := fun i j hij ↦ by
    dsimp [A, Function.onFun]; split_ifs with hi hj hj
    · exact absurd (hi.trans hj.symm) hij
    · exact Disjoint.union_left (hCd (Subtype.val_injective.ne hij)) (hC_disj_N j).symm
    · exact Disjoint.union_right (hCd (Subtype.val_injective.ne hij)) (hC_disj_N i)
    · exact hCd (Subtype.val_injective.ne hij)
  have hAu : (⋃ i : Ipos, A i) = univ := eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hCu.symm ▸ mem_univ x)
    by_cases hpos : 0 < α.real (C k)
    · refine mem_iUnion.mpr ⟨⟨k, hpos⟩, ?_⟩; dsimp [A]; split_ifs; exacts [Or.inl hxk, hxk]
    · exact mem_iUnion.mpr ⟨ε₀, by
        dsimp [A]; rw [ite_eq_left rfl]; exact Or.inr (mem_iUnion₂.mpr ⟨k, hα_zero k hpos, hxk⟩)⟩
  have hμ_eq (μ : Measure X) (hμN : μ Nset = 0) (i : Ipos) : μ (A i) = μ (C i.1) := by
    dsimp [A]; split_ifs
    · rw [measure_union (hC_disj_N i) hNm, hμN, add_zero]
    · rfl
  have hA_pos (i : Ipos) : 0 < α.real (A i) := by
    simpa [measureReal_def, hμ_eq α hN_null i] using i.2
  exact ⟨hIpos, Nset, A, hNm, hN_null, hAm, hAd, hAu, hA_pos, hμ_eq⟩

/-- **Gamma–Dirichlet Factorization, Part 1 (Dirichlet Marginal).** Normalizing any gamma random
measure `G` with base measure `α` yields a Dirichlet process with base measure `α`. -/
theorem IsGammaRandomMeasure.isDirichletProcess_normalizeMeasure {P : Measure Ω}
    {G : Ω → Measure X} {α : Measure X} (h : IsGammaRandomMeasure P G α) :
    IsDirichletProcess P (fun ω ↦ normalizeMeasure (G ω)) α := by
  let _ := h.isProbabilityMeasure
  let _ := h.isFiniteMeasure_base
  refine isDirichletProcess_iff.mpr
    ⟨inferInstance, measurable_normalizeMeasure.comp h.measurable,
      ⟨h.base_univ_ne_zero, h.base_univ_lt_top⟩,
      (h.ae_univ_pos.and h.ae_isFiniteMeasure).mono fun ω ⟨hpos, hfin⟩ ↦ by
        let _ := hfin
        exact isProbabilityMeasure_normalizeMeasure hpos.ne' (measure_lt_top (G ω) univ),
      fun B hB hαB ↦ (h.ae_apply_eq_zero hB hαB).mono fun ω hω ↦ by
        simp [normalizeMeasure_apply, hω],
      fun k _ A hA hd hu hpos ↦ ?_⟩
  have hind : iIndepFun (fun i ω ↦ (G ω).real (A i)) P :=
    (h.isCompletelyRandomMeasure.iIndepFun hA hd).comp
      (fun _ ↦ ENNReal.toReal) (fun _ ↦ ENNReal.measurable_toReal)
  refine (TauCeti.Probability.hasLaw_dirichletNormalize_gammaMeasure_of_iIndepFun
    hpos one_pos hind (fun i ↦ h.hasLaw_real_apply (hA i) (hpos i))).congr ?_
  filter_upwards [h.ae_isFiniteMeasure] with ω hfin
  let _ := hfin
  ext i
  have hsum : ∑ j : Fin k, (G ω).real (A j) = (G ω).real univ := by
    rw [← hu, measureReal_iUnion_fintype hd hA (fun j ↦ measure_ne_top (G ω) (A j))]
  simp [dirichletNormalize_apply, normalizeMeasure_real_apply, hsum]

/-- **Gamma–Dirichlet Factorization, Part 2 (Independence of Total Mass and Normalized Profile).**
For any gamma random measure `G`, its total real mass `ω ↦ (G ω).real Set.univ` is independent of
its normalized random probability measure `ω ↦ normalizeMeasure (G ω)`. -/
theorem IsGammaRandomMeasure.indepFun_real_univ_normalizeMeasure {P : Measure Ω}
    {G : Ω → Measure X} {α : Measure X} (h : IsGammaRandomMeasure P G α) :
    IndepFun (fun ω ↦ (G ω).real univ) (fun ω ↦ normalizeMeasure (G ω)) P := by
  classical
  let _ := h.isProbabilityMeasure
  let _ := h.isFiniteMeasure_base
  let D : Ω → Measure X := fun ω ↦ normalizeMeasure (G ω)
  have hproc : IndepFun (fun ω ↦ (G ω).real univ)
      (fun ω (B : {B : Set X // MeasurableSet B}) ↦ D ω B.val) P := by
    refine IndepFun.indepFun_process (h.measurable_real_apply MeasurableSet.univ)
      (fun B ↦ (Measure.measurable_coe B.property).comp
        (measurable_normalizeMeasure.comp h.measurable))
      fun J ↦ ?_
    let c : X → (J → Bool) := fun x B ↦ decide (x ∈ B.val.val)
    have hc : Measurable c := TauCeti.measurable_pi_decide_mem fun B ↦ B.val.property
    let C (ε : J → Bool) : Set X := c ⁻¹' {ε}
    have hCm (ε : J → Bool) : MeasurableSet (C ε) := hc (measurableSet_singleton ε)
    have hCd : Pairwise (Disjoint on C) := fun _ _ hne ↦ (pairwise_disjoint_fiber c) hne
    have hCu : (⋃ ε, C ε) = univ := eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ⟨c x, rfl⟩
    obtain ⟨hIpos, Nset, A, hNm, hN_null, hAm, hAd, hAu, hA_pos, hμ_eq⟩ :=
      exists_pos_partition_of_cover h.real_univ_pos hCm hCd hCu
    let Ipos := {ε : J → Bool // 0 < α.real (C ε)}
    have hind_A : iIndepFun (fun (i : Ipos) ω ↦ (G ω).real (A i)) P :=
      ((h.isCompletelyRandomMeasure.iIndepFun (A := fun j ↦ A ((Fintype.equivFin Ipos).symm j))
        (fun j ↦ hAm _)
        fun _ _ hij ↦ hAd ((Fintype.equivFin Ipos).symm.injective.ne hij)).of_precomp
          (Fintype.equivFin Ipos).symm.surjective).comp
        (fun _ ↦ ENNReal.toReal) (fun _ ↦ ENNReal.measurable_toReal)
    have hind_norm := TauCeti.Probability.indepFun_dirichletNormalize_sum_of_hasLaw_gammaMeasure
      hA_pos one_pos hind_A (fun i ↦ h.hasLaw_real_apply (hAm i) (hA_pos i))
    let Φ : EuclideanSpace ℝ Ipos → (J → ℝ≥0∞) := fun z B ↦
      ∑ i : Ipos with i.1 B = true, ENNReal.ofReal (z i)
    have hΦ : Measurable Φ := Measurable.of_eval fun B ↦
      Finset.measurable_fun_sum _ fun i _ ↦
        ENNReal.measurable_ofReal.comp (EuclideanSpace.proj i).continuous.measurable
    have hae_sum : (fun ω ↦ ∑ i : Ipos, (G ω).real (A i)) =ᵐ[P] fun ω ↦ (G ω).real univ :=
      h.ae_isFiniteMeasure.mono fun ω hfin ↦ by
        let _ := hfin
        dsimp only
        rw [← hAu, measureReal_iUnion_fintype hAd hAm fun i ↦ measure_ne_top (G ω) _]
    have hα_zero (ε : J → Bool) (hnot : ¬ 0 < α.real (C ε)) : α (C ε) = 0 :=
      by_contra fun hne ↦ hnot (ENNReal.toReal_pos hne (measure_ne_top α (C ε)))
    have hae0 : ∀ᵐ ω ∂P, ∀ ε : J → Bool, ¬ 0 < α.real (C ε) → D ω (C ε) = 0 :=
      ae_all_iff.mpr fun ε ↦ if hp : 0 < α.real (C ε) then ae_of_all _ fun _ h ↦ absurd hp h
        else ((h.ae_apply_eq_zero (hCm ε) (hα_zero ε hp)).mono fun ω hω ↦ by
          simp [D, normalizeMeasure_apply, hω]).mono fun _ h _ ↦ h
    have hae_D_N : ∀ᵐ ω ∂P, D ω Nset = 0 :=
      (h.ae_apply_eq_zero hNm hN_null).mono fun ω hω ↦ by
        dsimp only [D]; rw [normalizeMeasure_apply, hω, mul_zero]
    have hae_D : (fun ω ↦ Φ (dirichletNormalize fun i : Ipos ↦ (G ω).real (A i))) =ᵐ[P]
        fun ω (B : J) ↦ D ω B.val.val := by
      filter_upwards [h.ae_isFiniteMeasure,
        h.isDirichletProcess_normalizeMeasure.ae_isProbabilityMeasure, hae_D_N, hae0] with
        ω hGfin hDprob hDN hDC
      let _ := hGfin; let _ := hDprob
      have hsumG : ∑ i : Ipos, (G ω).real (A i) = (G ω).real univ := by
        rw [← hAu, measureReal_iUnion_fintype hAd hAm fun i ↦ measure_ne_top (G ω) (A i)]
      have hDA (i : Ipos) :
          D ω (C i.1) = ENNReal.ofReal ((G ω).real (A i) / ∑ j, (G ω).real (A j)) := by
        rw [← hμ_eq (D ω) hDN i, ← ofReal_measureReal (s := A i) (μ := D ω),
          show D ω = normalizeMeasure (G ω) from rfl, normalizeMeasure_real_apply, hsumG]
      funext B; dsimp only [Φ]
      simp_rw [show ∀ i : Ipos, ((dirichletNormalize fun j : Ipos ↦ (G ω).real (A j)) i) =
          (G ω).real (A i) / ∑ j, (G ω).real (A j) from fun i ↦ dirichletNormalize_apply _ i]
      rw [(D ω).apply_eq_sum_mem_partition (fun D' : J ↦ D'.val.property) B,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun ε : J → Bool ↦ ε B = true)
          (fun ε ↦ 0 < α.real (C ε)),
        Finset.sum_eq_zero (fun ε hε ↦ hDC ε (Finset.mem_filter.mp hε).2), add_zero]
      exact Finset.sum_nbij Subtype.val
        (fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, i.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun ε hε ↦ ⟨⟨ε, (Finset.mem_filter.mp hε).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hε).1).2⟩, rfl⟩)
        (fun i _ ↦ (hDA i).symm)
    exact (hind_norm.symm.comp measurable_id hΦ).congr hae_sum hae_D
  exact indep_of_indep_of_le hproc le_rfl (Measure.measurableSpace_comap_eq_comap_eval D).le

end Factorization

/-! ### Existence Construction 1: Tsilevich–Vershik–Yor Gamma–Dirichlet product -/

section GammaDirichletProduct

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

private lemma hasLaw_smul_partition_of_indepFun {P : Measure Ω} {Γ : Ω → ℝ} {D : Ω → Measure X}
    {α : Measure X} (hΓm : Measurable Γ) (hind : IndepFun Γ D P)
    (hΓ : HasLaw Γ (gammaMeasure (α.real univ) 1) P) (hD : IsDirichletProcess P D α)
    {J : Type*} [Fintype J] [Nonempty J] {C : J → Set X}
    (hCm : ∀ j, MeasurableSet (C j)) (hCd : Pairwise (Disjoint on C))
    (hCu : (⋃ j, C j) = univ) (hC_pos : ∀ j, 0 < α.real (C j)) :
    HasLaw (fun ω j ↦ (ENNReal.ofReal (Γ ω) • D ω).real (C j))
      (Measure.pi fun j ↦ gammaMeasure (α.real (C j)) 1) P := by
  let _ := hD.isProbabilityMeasure
  let _ := hD.isFiniteMeasure_base
  let a : J → ℝ := fun j ↦ α.real (C j)
  have hsum_a : ∑ j, a j = α.real univ := by
    rw [← hCu, measureReal_iUnion_fintype hCd hCm fun j ↦ measure_ne_top α (C j)]
  let _ (j : J) : IsProbabilityMeasure (gammaMeasure (a j) 1) :=
    isProbabilityMeasure_gammaMeasure (hC_pos j) one_pos
  let _ := isProbabilityMeasure_dirichletMeasure hC_pos
  let _ := isProbabilityMeasure_gammaMeasure hD.real_univ_pos one_pos
  let Y : Ω → EuclideanSpace ℝ J :=
    fun ω ↦ (EuclideanSpace.equiv J ℝ).symm fun j ↦ (D ω).real (C j)
  have hind_YΓ : IndepFun Y Γ P :=
    hind.symm.comp ((EuclideanSpace.equiv J ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun j ↦ ENNReal.measurable_toReal.comp (Measure.measurable_coe (hCm j))))
      measurable_id
  have hpair_law : HasLaw (fun ω ↦ (Y ω, Γ ω))
      ((dirichletMeasure a).prod (gammaMeasure (∑ j, a j) 1)) P :=
    hsum_a.symm ▸ hind_YΓ.hasLaw_prod (hD.hasLaw_partition hCm hCd hCu hC_pos) hΓ
  let ψ : EuclideanSpace ℝ J × ℝ → (J → ℝ) := fun p j ↦ p.2 * p.1 j
  have hψ_m : Measurable ψ := Measurable.of_eval fun j ↦
    measurable_snd.mul ((EuclideanSpace.proj j).continuous.measurable.comp measurable_fst)
  have hmap_ψ : ((dirichletMeasure a).prod (gammaMeasure (∑ j, a j) 1)).map ψ =
      Measure.pi fun j ↦ gammaMeasure (a j) 1 := by
    rw [← TauCeti.Probability.map_dirichletNormalize_sum_pi_gammaMeasure hC_pos one_pos,
      Measure.map_map hψ_m (by fun_prop)]
    have hae_id : (ψ ∘ fun x : J → ℝ ↦ (dirichletNormalize x, ∑ j, x j)) =ᵐ[Measure.pi fun j ↦
        gammaMeasure (a j) 1] id := by
      filter_upwards [TauCeti.Probability.ae_pos_sum_pi_gammaMeasure a fun _ ↦ 1] with x hx
      ext j; simp only [ψ, Function.comp_apply, id_eq, dirichletNormalize_apply]
      exact mul_div_cancel₀ _ hx.ne'
    rw [Measure.map_congr hae_id, Measure.map_id]
  have hΓ_pos : ∀ᵐ ω ∂P, 0 < Γ ω :=
    (ae_map_iff hΓm.aemeasurable measurableSet_Ioi).mp
      (hΓ.map_eq ▸ ae_pos_gammaMeasure (α.real univ) 1)
  refine ((⟨hψ_m.aemeasurable, hmap_ψ⟩ : HasLaw ψ _ _).fun_comp hpair_law).congr ?_
  filter_upwards [hΓ_pos, hD.ae_isProbabilityMeasure] with ω hωΓ hωD
  let _ := hωD
  ext j
  change (ENNReal.ofReal (Γ ω) • D ω).real (C j) = Γ ω * (D ω).real (C j)
  rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hωΓ.le, measureReal_def]

/-- **Converse Gamma–Dirichlet Factorization.** Scaling an independent Dirichlet process `D ~ DP(α)`
by `Γ ~ Gamma(α(X), 1)` produces a gamma random measure with base measure `α`. -/
theorem IndepFun.isGammaRandomMeasure_smul {P : Measure Ω} {Γ : Ω → ℝ} {D : Ω → Measure X}
    {α : Measure X} (hΓm : Measurable Γ) (hind : IndepFun Γ D P)
    (hΓ : HasLaw Γ (gammaMeasure (α.real univ) 1) P) (hD : IsDirichletProcess P D α) :
    IsGammaRandomMeasure P (fun ω ↦ ENNReal.ofReal (Γ ω) • D ω) α := by
  classical
  let _ := hD.isProbabilityMeasure
  let _ := hD.isFiniteMeasure_base
  let G : Ω → Measure X := fun ω ↦ ENNReal.ofReal (Γ ω) • D ω
  have hGm : Measurable G := Measure.measurable_measure.mpr fun s hs ↦ by
    simp_rw [G, smul_apply, smul_eq_mul]
    exact (ENNReal.measurable_ofReal.comp hΓm).mul ((Measure.measurable_coe hs).comp hD.measurable)
  have hfin : ∀ᵐ ω ∂P, IsFiniteMeasure (G ω) :=
    hD.ae_isProbabilityMeasure.mono fun ω hωD ↦ by
      let _ := hωD; exact ⟨by simp [G, smul_apply, smul_eq_mul]⟩
  have hnull : ∀ B : Set X, MeasurableSet B → α B = 0 → ∀ᵐ ω ∂P, G ω B = 0 := fun B hB hαB ↦
    (hD.ae_apply_eq_zero hB hαB).mono fun ω hω ↦ by simp [G, smul_apply, smul_eq_mul, hω]
  have hlaw_disjoint : ∀ {n : ℕ} {A : Fin n → Set X}, (∀ i, MeasurableSet (A i)) →
      Pairwise (Disjoint on A) → (∀ i, 0 < α.real (A i)) →
      HasLaw (fun ω i ↦ (G ω).real (A i)) (Measure.pi fun i ↦ gammaMeasure (α.real (A i)) 1) P :=
    fun {n} {A} hA hd hApos ↦ by
      let R : Set X := (⋃ i : Fin n, A i)ᶜ
      have hRm : MeasurableSet R := (MeasurableSet.iUnion hA).compl
      let C₀ : Option (Fin n) → Set X := fun o ↦ Option.elim o R A
      have hC₀m (o : Option (Fin n)) : MeasurableSet (C₀ o) := Option.casesOn o hRm hA
      have hC₀d : Pairwise (Disjoint on C₀) := fun o₁ o₂ hne ↦ by
        cases o₁ with
        | none => cases o₂ with
          | none => exact absurd rfl hne
          | some j => exact disjoint_compl_left.mono_right (subset_iUnion A j)
        | some i => cases o₂ with
          | none => exact disjoint_compl_right.mono_left (subset_iUnion A i)
          | some j => exact hd (fun h ↦ hne (congrArg some h))
      have hC₀u : (⋃ o, C₀ o) = univ := eq_univ_iff_forall.mpr fun x ↦ by
        by_cases hx : x ∈ ⋃ i, A i
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx; exact mem_iUnion.mpr ⟨some i, hi⟩
        · exact mem_iUnion.mpr ⟨none, hx⟩
      obtain ⟨_, Nset, C, hNm, hN_null, hCm, hCd, hCu, hC_pos, hμ_eq⟩ :=
        exists_pos_partition_of_cover hD.real_univ_pos hC₀m hC₀d hC₀u
      have hpi := hasLaw_smul_partition_of_indepFun hΓm hind hΓ hD hCm hCd hCu hC_pos
      let _ (j : {o : Option (Fin n) // 0 < α.real (C₀ o)}) :
          IsProbabilityMeasure (gammaMeasure (α.real (C j)) 1) :=
        isProbabilityMeasure_gammaMeasure (hC_pos j) one_pos
      let _ (i : Fin n) : IsProbabilityMeasure (gammaMeasure (α.real (A i)) 1) :=
        isProbabilityMeasure_gammaMeasure (hApos i) one_pos
      have hinj : Injective (fun i : Fin n ↦ (⟨some i, hApos i⟩ :
          {o : Option (Fin n) // 0 < α.real (C₀ o)})) := fun i j hij ↦
        Option.some.inj (Subtype.ext_iff.mp hij)
      have hm_ev (i : Fin n) :
          Measurable fun ω ↦ (G ω).real (C ⟨some i, hApos i⟩) :=
        ENNReal.measurable_toReal.comp ((Measure.measurable_coe (hCm _)).comp hGm)
      have hind_sub : iIndepFun (fun (i : Fin n) ω ↦ (G ω).real (C ⟨some i, hApos i⟩)) P := by
        have hm_C (j : {o : Option (Fin n) // 0 < α.real (C₀ o)}) :
            Measurable fun ω ↦ (G ω).real (C j) :=
          ENNReal.measurable_toReal.comp ((Measure.measurable_coe (hCm j)).comp hGm)
        have hmarg_C (j : {o : Option (Fin n) // 0 < α.real (C₀ o)}) :
            P.map (fun ω ↦ (G ω).real (C j)) = gammaMeasure (α.real (C j)) 1 :=
          ((measurePreserving_eval (fun k ↦ gammaMeasure (α.real (C k)) 1) j).hasLaw.comp
            hpi).map_eq
        have hind_C :
            iIndepFun (fun j ω ↦ (G ω).real (C j)) P := by
          refine (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hm_C j).aemeasurable).mpr ?_
          simpa only [hmarg_C] using hpi.map_eq
        exact hind_C.precomp hinj
      have hlaw_sub : HasLaw (fun ω (i : Fin n) ↦ (G ω).real (C ⟨some i, hApos i⟩))
          (Measure.pi fun i ↦ gammaMeasure (α.real (A i)) 1) P := by
        refine hind_sub.hasLaw_pi fun i ↦ ?_
        have hCi_real : α.real (C ⟨some i, hApos i⟩) = α.real (A i) := by
          rw [measureReal_def, hμ_eq α hN_null ⟨some i, hApos i⟩]; rfl
        have hCi : HasLaw (fun ω ↦ (G ω).real (C ⟨some i, hApos i⟩))
            (gammaMeasure (α.real (C ⟨some i, hApos i⟩)) 1) P :=
          (measurePreserving_eval (fun k ↦ gammaMeasure (α.real (C k)) 1)
            ⟨some i, hApos i⟩).hasLaw.comp hpi
        rwa [hCi_real] at hCi
      refine hlaw_sub.congr ?_
      filter_upwards [hnull Nset hNm hN_null] with ω hN0
      ext i
      rw [measureReal_def, measureReal_def, hμ_eq (G ω) hN0 ⟨some i, hApos i⟩]; rfl
  have hlaw_set : ∀ B : Set X, MeasurableSet B → 0 < α.real B →
      HasLaw (fun ω ↦ (G ω).real B) (gammaMeasure (α.real B) 1) P := fun B hB hBpos ↦ by
    have hpi := hlaw_disjoint (A := fun _ : Fin 1 ↦ B) (fun _ ↦ hB)
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ ↦ hBpos)
    let _ := isProbabilityMeasure_gammaMeasure hBpos one_pos
    exact ((measurePreserving_eval (fun _ : Fin 1 ↦ gammaMeasure (α.real B) 1) 0).hasLaw.comp
      hpi).congr (.of_forall fun _ ↦ rfl)
  have hcrm : IsCompletelyRandomMeasure P G := by
    refine isCompletelyRandomMeasure_iff.mpr ⟨inferInstance, hGm, fun n A hA hd ↦ ?_⟩
    let Ipos := {i : Fin n // 0 < α.real (A i)}
    have hind_Ipos : iIndepFun (fun (i : Ipos) ω ↦ G ω (A i.1)) P := by
      let e := Fintype.equivFin Ipos
      have hpi := hlaw_disjoint (A := fun j ↦ A (e.symm j).1) (fun j ↦ hA _)
        (fun _ _ hij ↦ hd (Subtype.val_injective.ne (e.symm.injective.ne hij)))
        fun j ↦ (e.symm j).2
      let _ (j : Fin (Fintype.card Ipos)) :
          IsProbabilityMeasure (gammaMeasure (α.real (A (e.symm j).1)) 1) :=
        isProbabilityMeasure_gammaMeasure (e.symm j).2 one_pos
      have hmarg (j : Fin (Fintype.card Ipos)) :
          P.map (fun ω ↦ (G ω).real (A (e.symm j).1)) = gammaMeasure (α.real (A (e.symm j).1)) 1 :=
        ((measurePreserving_eval (fun k ↦ gammaMeasure (α.real (A (e.symm k).1)) 1) j).hasLaw.comp
          hpi).map_eq
      have hm_ev (j : Fin (Fintype.card Ipos)) : Measurable fun ω ↦ (G ω).real (A (e.symm j).1) :=
        ENNReal.measurable_toReal.comp ((Measure.measurable_coe (hA _)).comp hGm)
      have hind_fin : iIndepFun (fun j ω ↦ (G ω).real (A (e.symm j).1)) P := by
        refine (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hm_ev j).aemeasurable).mpr ?_
        simpa only [hmarg] using hpi.map_eq
      refine ((hind_fin.of_precomp (f := fun (i : Ipos) ω ↦ (G ω).real (A i.1))
        e.symm.surjective).comp (fun _ ↦ ENNReal.ofReal)
        (fun _ ↦ ENNReal.measurable_ofReal)).congr fun i ↦ ?_
      filter_upwards [hfin] with ω hωfin
      let _ := hωfin; exact ofReal_measureReal
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hα_zero (i : Fin n) (hnot : ¬ 0 < α.real (A i)) : α (A i) = 0 :=
      by_contra fun hne ↦ hnot (ENNReal.toReal_pos hne (measure_ne_top α (A i)))
    let Spos : Finset Ipos := Finset.univ.filter fun i : Ipos ↦ i.1 ∈ S
    have heq_pos : ∏ i ∈ Spos, P ((fun ω ↦ G ω (A i.1)) ⁻¹' sets i.1) =
        ∏ i ∈ S with 0 < α.real (A i), P ((fun ω ↦ G ω (A i)) ⁻¹' sets i) :=
      Finset.prod_nbij Subtype.val
        (fun i hi ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    by_cases hbad : ∃ i ∈ S, ¬ 0 < α.real (A i) ∧ (0 : ℝ≥0∞) ∉ sets i
    · obtain ⟨i₀, hi₀, hnot, h0⟩ := hbad
      have hnull0 : P ((fun ω ↦ G ω (A i₀)) ⁻¹' sets i₀) = 0 :=
        measure_mono_null (t := {ω | ¬ G ω (A i₀) = 0})
          (fun ω hω heq ↦ h0 (heq ▸ hω))
          (ae_iff.mp (hnull (A i₀) (hA i₀) (hα_zero i₀ hnot)))
      rw [measure_mono_null (Set.iInter₂_subset i₀ hi₀) hnull0, Finset.prod_eq_zero hi₀ hnull0]
    · push Not at hbad
      have hfull (i : Fin n) (hi : i ∈ S) (hnot : ¬ 0 < α.real (A i)) :
          P ((fun ω ↦ G ω (A i)) ⁻¹' sets i) = 1 :=
        (measure_congr (ae_eq_univ.mpr ((hnull (A i) (hA i) (hα_zero i hnot)).mono
          fun ω hω ↦ by
            change G ω (A i) ∈ sets i; rw [hω]; exact hbad i hi (le_of_not_gt hnot)))).trans
          measure_univ
      have hae_inter : (⋂ i ∈ S, (fun ω ↦ G ω (A i)) ⁻¹' sets i : Set Ω) =ᵐ[P]
          (⋂ i ∈ Spos, (fun ω ↦ G ω (A i.1)) ⁻¹' sets i.1 : Set Ω) := by
        have hae_not : ∀ᵐ ω ∂P, ∀ i ∈ S, ¬ 0 < α.real (A i) → G ω (A i) ∈ sets i :=
          (ae_ball_iff S.countable_toSet).mpr fun i hi ↦
            if hp : 0 < α.real (A i) then ae_of_all _ fun _ h ↦ absurd hp h
            else (hnull (A i) (hA i) (hα_zero i hp)).mono fun ω hω _ ↦ by
              rw [hω]; exact hbad i hi (le_of_not_gt hp)
        filter_upwards [hae_not] with ω hω
        simp only [mem_iInter, mem_preimage]
        refine ⟨fun h i hi ↦ h i.1 (Finset.mem_filter.mp hi).2, fun h i hi ↦ ?_⟩
        by_cases hp : 0 < α.real (A i)
        · exact h ⟨i, hp⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        · exact hω i hi hp
      rw [measure_congr hae_inter,
        (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_Ipos) Spos (sets := fun i ↦ sets i.1)
          (fun i hi ↦ hsets i.1 (Finset.mem_filter.mp hi).2),
        heq_pos, ← Finset.prod_filter_mul_prod_filter_not S (fun i ↦ 0 < α.real (A i)),
        Finset.prod_eq_one (fun i hi ↦ hfull i (Finset.mem_filter.mp hi).1
          (Finset.mem_filter.mp hi).2), mul_one]
  exact ⟨inferInstance, hGm, ⟨hD.base_univ_ne_zero, hD.base_univ_lt_top⟩, hfin, hnull, hcrm,
    hlaw_set⟩

/-- Canonical Tsilevich–Vershik–Yor Gamma–Dirichlet product law on `Measure X` associated with
base measure `α`: the pushforward of `Gamma(α(X), 1) ⊗ DP(α)` along `(γ, η) ↦ ofReal γ • η`. -/
def gammaDirichletLaw (α : Measure X) : Measure (Measure X) :=
  ((gammaMeasure (α.real univ) 1).prod
    ((sethuramanSampleLaw α).map fun p ↦ sethuramanMeasure p.1 p.2)).map
      fun p : ℝ × Measure X ↦ ENNReal.ofReal p.1 • p.2

/-- Defining equation for `ProbabilityTheory.gammaDirichletLaw`. -/
theorem gammaDirichletLaw_def (α : Measure X) : gammaDirichletLaw α =
    ((gammaMeasure (α.real univ) 1).prod
      ((sethuramanSampleLaw α).map fun p ↦ sethuramanMeasure p.1 p.2)).map
        fun p : ℝ × Measure X ↦ ENNReal.ofReal p.1 • p.2 := rfl

private lemma measurable_ofReal_smul :
    Measurable fun p : ℝ × Measure X ↦ ENNReal.ofReal p.1 • p.2 :=
  Measure.measurable_measure.mpr fun s hs ↦ by
    simp_rw [smul_apply, smul_eq_mul]
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((Measure.measurable_coe hs).comp measurable_snd)

/-- For any finite nonzero measure `α`, `gammaDirichletLaw α` is a probability measure on
`Measure X`. -/
theorem isProbabilityMeasure_gammaDirichletLaw {α : Measure X} (hα0 : α univ ≠ 0)
    (hαfin : α univ < ∞) : IsProbabilityMeasure (gammaDirichletLaw α) := by
  have hαpos : 0 < α.real univ := ENNReal.toReal_pos hα0 hαfin.ne
  let _ := isProbabilityMeasure_sethuramanSampleLaw hα0 hαfin
  let _ := isProbabilityMeasure_gammaMeasure hαpos one_pos
  let _ : IsProbabilityMeasure ((sethuramanSampleLaw α).map fun p ↦ sethuramanMeasure p.1 p.2) :=
    (Measure.isProbabilityMeasure_map_iff measurable_sethuramanMeasure.aemeasurable).mpr
      inferInstance
  rw [gammaDirichletLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_ofReal_smul.aemeasurable).mpr inferInstance

/-- **Canonical Tsilevich–Vershik–Yor Existence Theorem.** For any measurable space `(X, 𝒳)` and
finite nonzero base measure `α`, the identity map on `Measure X` under `gammaDirichletLaw α` is a
gamma random measure with base measure `α`. -/
theorem isGammaRandomMeasure_id_gammaDirichletLaw {α : Measure X} (hα0 : α univ ≠ 0)
    (hαfin : α univ < ∞) : IsGammaRandomMeasure (gammaDirichletLaw α) id α := by
  have hαpos : 0 < α.real univ := ENNReal.toReal_pos hα0 hαfin.ne
  let _ := isProbabilityMeasure_sethuramanSampleLaw hα0 hαfin
  let _ := isProbabilityMeasure_gammaMeasure hαpos one_pos
  let _ : IsProbabilityMeasure ((sethuramanSampleLaw α).map fun p ↦ sethuramanMeasure p.1 p.2) :=
    (Measure.isProbabilityMeasure_map_iff measurable_sethuramanMeasure.aemeasurable).mpr
      inferInstance
  let μD : Measure (Measure X) :=
    (sethuramanSampleLaw α).map fun p ↦ sethuramanMeasure p.1 p.2
  let Pprod := (gammaMeasure (α.real univ) 1).prod μD
  have hDP_μD : IsDirichletProcess μD id α :=
    (isDirichletProcess_canonical_sethuramanMeasure hα0 hαfin).of_identDistrib measurable_id
      ⟨measurable_sethuramanMeasure.aemeasurable, measurable_id.aemeasurable,
        by rw [Measure.map_id]⟩
  have hDP_snd : IsDirichletProcess Pprod Prod.snd α :=
    hDP_μD.of_identDistrib measurable_snd
      ⟨measurable_id.aemeasurable, measurable_snd.aemeasurable, by
        rw [Measure.map_id]
        exact (Measure.map_snd_prod (μ := gammaMeasure (α.real univ) 1) (ν := μD)).trans
          (by rw [measure_univ, one_smul]) |>.symm⟩
  have hΓ : HasLaw Prod.fst (gammaMeasure (α.real univ) 1) Pprod :=
    (MeasureTheory.measurePreserving_fst (μ := gammaMeasure (α.real univ) 1) (ν := μD)).hasLaw
  exact ((indepFun_prod measurable_id measurable_id).isGammaRandomMeasure_smul measurable_fst hΓ
    hDP_snd).of_identDistrib measurable_id ⟨measurable_ofReal_smul.aemeasurable,
      measurable_id.aemeasurable, by rw [Measure.map_id]; rfl⟩

end GammaDirichletProduct

/-- **Universal Existence of Gamma Random Measures.** For every measurable space `(X, 𝒳)` and
every finite nonzero measure `α : Measure X`, there exists a probability space `(Ω, P)` and a
gamma random measure `G` with base measure `α` under `P`. -/
theorem exists_isGammaRandomMeasure.{u} {X : Type u} [MeasurableSpace X] {α : Measure X}
    (hα0 : α univ ≠ 0) (hαfin : α univ < ∞) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (G : Ω → Measure X),
      IsGammaRandomMeasure P G α :=
  ⟨Measure X, inferInstance, gammaDirichletLaw α, id,
    isGammaRandomMeasure_id_gammaDirichletLaw hα0 hαfin⟩

/-! ### Existence Construction 2: Kondratiev–da Silva–Streit–Us Poisson Lévy–Itô jump integral -/

section LevyItoPoisson

variable {X : Type*} [MeasurableSpace X]

/-- Standard unit-rate Gamma Lévy density `x⁻¹ exp (-x)` on `(0, ∞)` (zero elsewhere). -/
def standardGammaLevyDensity (x : ℝ) : ℝ :=
  if 0 < x then x⁻¹ * Real.exp (-x) else 0

/-- Defining equation for `ProbabilityTheory.standardGammaLevyDensity`. -/
theorem standardGammaLevyDensity_def (x : ℝ) :
    standardGammaLevyDensity x = if 0 < x then x⁻¹ * Real.exp (-x) else 0 := rfl

/-- On `(0, ∞)`, `standardGammaLevyDensity x = x⁻¹ * exp (-x)`. -/
@[simp, grind =] theorem standardGammaLevyDensity_of_pos {x : ℝ} (hx : 0 < x) :
    standardGammaLevyDensity x = x⁻¹ * Real.exp (-x) := ite_eq_left hx

/-- On `(-∞, 0]`, `standardGammaLevyDensity x = 0`. -/
@[simp, grind =] theorem standardGammaLevyDensity_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    standardGammaLevyDensity x = 0 := ite_eq_right (not_lt_of_ge hx)

/-- `standardGammaLevyDensity` is everywhere nonnegative. -/
theorem standardGammaLevyDensity_nonneg (x : ℝ) : 0 ≤ standardGammaLevyDensity x := by
  rw [standardGammaLevyDensity_def]; split_ifs <;> positivity

/-- `standardGammaLevyDensity` is Borel measurable. -/
@[fun_prop] theorem measurable_standardGammaLevyDensity :
    Measurable standardGammaLevyDensity :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Standard unit-rate Gamma Lévy measure `s⁻¹ e⁻ˢ 1_{(0,∞)}(s) ds` on `ℝ`. -/
def standardGammaLevyMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (standardGammaLevyDensity x)

/-- Defining equation for `ProbabilityTheory.standardGammaLevyMeasure`. -/
theorem standardGammaLevyMeasure_def :
    standardGammaLevyMeasure =
      volume.withDensity fun x ↦ ENNReal.ofReal (standardGammaLevyDensity x) :=
  rfl

/-- `standardGammaLevyMeasure` assigns zero mass to `(-∞, 0]`. -/
theorem standardGammaLevyMeasure_Iic_zero : standardGammaLevyMeasure (Iic 0) = 0 := by
  rw [standardGammaLevyMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
      rw [standardGammaLevyDensity_of_nonpos hx, ENNReal.ofReal_zero], lintegral_zero]

/-- For every `c > 0`, `standardGammaLevyMeasure` assigns finite mass to `[c, ∞)`. -/
theorem standardGammaLevyMeasure_Ici_lt_top {c : ℝ} (hc : 0 < c) :
    standardGammaLevyMeasure (Ici c) < ∞ := by
  have hint : IntegrableOn (fun x : ℝ ↦ c⁻¹ * Real.exp (-x)) (Ici c) := by
    have h0 : IntegrableOn (fun x : ℝ ↦ c⁻¹ * Real.exp ((-1 : ℝ) * x)) (Ici c) :=
      ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
        (integrableOn_exp_mul_Ioi (by norm_num) c)).const_mul c⁻¹
    exact h0.congr_fun (fun x _ ↦ by ring_nf) measurableSet_Ici
  have hlt : ∫⁻ x in Ici c, ENNReal.ofReal (standardGammaLevyDensity x) < ∞ := by
    refine (setLIntegral_mono_ae (g := fun x : ℝ ↦ ‖c⁻¹ * Real.exp (-x)‖ₑ) (by fun_prop) <|
      ae_of_all _ fun x (hx : c ≤ x) ↦ ?_).trans_lt hint.2
    rw [standardGammaLevyDensity_of_pos (hc.trans_le hx),
      Real.eNorm_eq_ofReal (mul_nonneg (inv_nonneg.mpr hc.le) (Real.exp_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (inv_anti₀ hc hx) (Real.exp_nonneg _))
  rw [standardGammaLevyMeasure_def, withDensity_apply _ measurableSet_Ici]
  exact hlt

/-- The first moment of `standardGammaLevyMeasure` on `(0, 1)` is finite. -/
theorem lintegral_Ioo_standardGammaLevyMeasure_lt_top :
    ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal y ∂standardGammaLevyMeasure < ∞ := by
  rw [standardGammaLevyMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul _
    measurable_standardGammaLevyDensity.ennreal_ofReal ENNReal.measurable_ofReal measurableSet_Ioo]
  have hle : ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (standardGammaLevyDensity y) * ENNReal.ofReal y ≤
      ∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) := by
    refine setLIntegral_mono_ae aemeasurable_const <|
      ae_of_all _ fun y (hy : y ∈ Ioo (0 : ℝ) 1) ↦ ?_
    rw [standardGammaLevyDensity_of_pos hy.1,
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hy.1.le) (Real.exp_nonneg _)),
      show y⁻¹ * Real.exp (-y) * y = Real.exp (-y) by field_simp [hy.1.ne'], ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith [hy.1]))
  refine hle.trans_lt ?_
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
  exact ENNReal.one_lt_top

private lemma integral_one_sub_exp_standardGammaLevyMeasure {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ x, (1 - Real.exp (-(lam * x))) ∂standardGammaLevyMeasure = Real.log (1 + lam) := by
  have hzero := standardGammaLevyMeasure_Iic_zero
  have hres : standardGammaLevyMeasure.restrict (Ioi (0 : ℝ)) = standardGammaLevyMeasure :=
    Measure.restrict_eq_self_of_ae_mem
      (mem_ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_lt.mp hx) hzero))
  have hftc {x : ℝ} (hx : 0 < x) :
      ∫⁻ u in Ioo (0 : ℝ) lam, ENNReal.ofReal (x * Real.exp (-u * x)) =
        ENNReal.ofReal (1 - Real.exp (-lam * x)) := by
    have hderiv (u : ℝ) :
        HasDerivAt (fun v : ℝ ↦ -Real.exp (-v * x)) (x * Real.exp (-u * x)) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ -v * x) (-x) u := by
        simpa using ((hasDerivAt_id u).neg).mul_const x
      convert (h1.exp).neg using 1; ring
    have hcont : Continuous fun u : ℝ ↦ x * Real.exp (-u * x) := by fun_prop
    have hint : ∫ u in (0 : ℝ)..lam, x * Real.exp (-u * x) = 1 - Real.exp (-lam * x) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
        (hcont.intervalIntegrable _ _)]
      simp [sub_eq_add_neg, add_comm]
    rw [← hint, intervalIntegral.integral_of_le hlam, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Ioc.mono_set Ioo_subset_Ioc_self)
        (ae_of_all _ fun _ ↦ mul_nonneg hx.le (Real.exp_nonneg _))]
  let F : ℝ → ℝ → ℝ≥0∞ :=
    fun x u ↦ ENNReal.ofReal (x * standardGammaLevyDensity x * Real.exp (-u * x))
  have hpm : Measurable (uncurry F) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_fst.mul (measurable_standardGammaLevyDensity.comp measurable_fst)).mul
        (Real.continuous_exp.measurable.comp (measurable_snd.neg.mul measurable_fst))))
  have htonelli : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-lam * x)) *
      standardGammaLevyDensity x) = ∫⁻ u in Ioo (0 : ℝ) lam, ∫⁻ x in Ioi (0 : ℝ), F x u := by
    rw [← lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := volume.restrict (Ioo (0 : ℝ) lam)) hpm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hmul (u : ℝ) : F x u = ENNReal.ofReal (standardGammaLevyDensity x) *
        ENNReal.ofReal (x * Real.exp (-u * x)) := by
      dsimp only [F]; rw [← ENNReal.ofReal_mul (standardGammaLevyDensity_nonneg x)]; congr 1; ring
    simp_rw [hmul]
    rw [lintegral_const_mul _ (by fun_prop), hftc hx,
      ← ENNReal.ofReal_mul (standardGammaLevyDensity_nonneg x), mul_comm]
  have hinner (u : ℝ) (hu : 0 < u) :
      ∫⁻ x in Ioi (0 : ℝ), F x u = ENNReal.ofReal (1 / (u + 1)) := by
    have hrate : 0 < u + 1 := by positivity
    have hform (x : ℝ) (hx : 0 < x) :
        x * standardGammaLevyDensity x * Real.exp (-u * x) = Real.exp (-(u + 1) * x) := by
      rw [standardGammaLevyDensity_of_pos hx]
      calc x * (x⁻¹ * Real.exp (-x)) * Real.exp (-u * x)
          = (x * x⁻¹) * (Real.exp (-x) * Real.exp (-u * x)) := by ring
        _ = Real.exp (-(u + 1) * x) := by
            rw [mul_inv_cancel₀ hx.ne', one_mul, ← Real.exp_add]; congr 1; ring
    have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-(u + 1) * x)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hval : ∫ x in Ioi (0 : ℝ), Real.exp (-(u + 1) * x) = 1 / (u + 1) := by
      rw [integral_exp_mul_Ioi (by linarith) 0]
      simp only [mul_zero, Real.exp_zero, one_div]
      field_simp
    rw [setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ congrArg ENNReal.ofReal (hform x hx),
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _), hval]
  have houter : ∫⁻ u in Ioo (0 : ℝ) lam, ENNReal.ofReal (1 / (u + 1)) =
      ENNReal.ofReal (Real.log (1 + lam)) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ 1 / (u + 1)) (Icc 0 lam) :=
      continuousOn_const.div (continuousOn_id.add continuousOn_const) fun u hu ↦ by linarith [hu.1]
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) lam,
        HasDerivAt (fun v : ℝ ↦ Real.log (v + 1)) (1 / (u + 1)) u := fun u hu ↦ by
      rw [uIcc_of_le hlam] at hu
      simpa only [id_eq, one_div] using
        ((hasDerivAt_id u).add_const (1 : ℝ)).log (by linarith [hu.1] : u + 1 ≠ 0)
    have hint_outer : ∫ u in (0 : ℝ)..lam, 1 / (u + 1) = Real.log (1 + lam) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable_of_Icc hlam), zero_add, Real.log_one, sub_zero, add_comm]
    rw [← hint_outer, intervalIntegral.integral_of_le hlam, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            change (0 : ℝ) ≤ 1 / (u + 1)
            have : 0 < u + 1 := by linarith [hu.1]
            positivity)]
  have hnn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      (0 : ℝ) ≤ (1 - Real.exp (-lam * x)) * standardGammaLevyDensity x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le])))
      (standardGammaLevyDensity_nonneg x)
  rw [← hres, standardGammaLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul
      measurable_standardGammaLevyDensity.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (standardGammaLevyDensity_nonneg _), smul_eq_mul,
    mul_comm (standardGammaLevyDensity _)]
  simp_rw [← neg_mul]
  rw [integral_eq_lintegral_of_nonneg_ae hnn (by fun_prop), htonelli,
    setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ hinner u hu.1, houter,
    ENNReal.toReal_ofReal (Real.log_nonneg (by linarith))]

/-- Product intensity `α ⊗ standardGammaLevyMeasure.map toNNReal` on `X × ℝ≥0` driving the
Lévy–Itô Poisson point-process construction of a gamma random measure. -/
def gammaPointIntensity (α : Measure X) : Measure (X × ℝ≥0) :=
  α.prod (standardGammaLevyMeasure.map Real.toNNReal)

/-- Defining equation for `ProbabilityTheory.gammaPointIntensity`. -/
theorem gammaPointIntensity_def (α : Measure X) :
    gammaPointIntensity α = α.prod (standardGammaLevyMeasure.map Real.toNNReal) := rfl

/-- The pushed-forward standard gamma Lévy measure on `ℝ≥0` is `σ`-finite. -/
instance instSigmaFiniteMapToNNRealStandardGammaLevyMeasure :
    SigmaFinite (standardGammaLevyMeasure.map Real.toNNReal) := by
  refine ⟨⟨{
    set := fun n : ℕ ↦ ({0} : Set ℝ≥0) ∪ Ici (((n : ℝ≥0) + 1)⁻¹)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ (measure_union_le _ _).trans_lt ?_
    spanning := by
      ext u; simp only [mem_iUnion, mem_union, mem_singleton_iff, mem_Ici, mem_univ, iff_true]
      by_cases hu : u = 0
      · exact ⟨0, Or.inl hu⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu))
        exact ⟨n, Or.inr (by exact_mod_cast (by simpa [one_div] using hn.le :
          ((n : ℝ) + 1)⁻¹ ≤ (u : ℝ)))⟩ }⟩⟩
  have h0 : (standardGammaLevyMeasure.map Real.toNNReal) ({0} : Set ℝ≥0) = 0 := by
    rw [Measure.map_apply measurable_real_toNNReal (measurableSet_singleton 0),
      show Real.toNNReal ⁻¹' ({0} : Set ℝ≥0) = Iic (0 : ℝ) by ext x; simp,
      standardGammaLevyMeasure_Iic_zero]
  have htail : (standardGammaLevyMeasure.map Real.toNNReal) (Ici (((n : ℝ≥0) + 1)⁻¹)) < ∞ := by
    rw [Measure.map_apply measurable_real_toNNReal measurableSet_Ici,
      show Real.toNNReal ⁻¹' Ici (((n : ℝ≥0) + 1)⁻¹) = Ici (((n : ℝ) + 1)⁻¹) by
        ext x; simp only [mem_preimage, mem_Ici, ← NNReal.coe_le_coe, NNReal.coe_inv,
          NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
        exact ⟨fun h ↦ by
          by_contra hlt; push Not at hlt
          have hpos : (0 : ℝ) < x.toNNReal := lt_of_lt_of_le (by positivity) h
          have h0x : 0 ≤ x := by by_contra hle; simp [(not_le.mp hle).le] at hpos
          rw [Real.coe_toNNReal x h0x] at h; linarith,
          fun h ↦ by rw [Real.coe_toNNReal x (le_trans (by positivity) h)]; exact h⟩]
    exact standardGammaLevyMeasure_Ici_lt_top (by positivity)
  rw [h0, zero_add]; exact htail

/-- `gammaPointIntensity α` is `σ`-finite whenever `α` is `σ`-finite. -/
instance instSigmaFiniteGammaPointIntensity (α : Measure X) [SigmaFinite α] :
    SigmaFinite (gammaPointIntensity α) := by
  rw [gammaPointIntensity_def]; infer_instance

private lemma integrable_one_sub_exp_neg_mul_standardGammaLevyMeasure {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun y : ℝ ↦ 1 - Real.exp (-(lam * y))) standardGammaLevyMeasure := by
  have hmeas : Measurable (fun y : ℝ ↦ 1 - Real.exp (-(lam * y))) := by fun_prop
  have hIic : IntegrableOn (fun y : ℝ ↦ 1 - Real.exp (-(lam * y))) (Iic 0)
      standardGammaLevyMeasure := by
    simp [IntegrableOn, Measure.restrict_eq_zero.mpr standardGammaLevyMeasure_Iic_zero]
  have hIoo : IntegrableOn (fun y : ℝ ↦ 1 - Real.exp (-(lam * y))) (Ioo 0 1)
      standardGammaLevyMeasure := by
    have hmin : IntegrableOn (fun y : ℝ ↦ lam * y) (Ioo 0 1) standardGammaLevyMeasure := by
      refine ⟨(measurable_const.mul measurable_id).aestronglyMeasurable, ?_⟩
      calc ∫⁻ y in Ioo (0 : ℝ) 1, ‖lam * y‖ₑ ∂standardGammaLevyMeasure
          = ENNReal.ofReal lam *
              ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal y ∂standardGammaLevyMeasure := by
            rw [← lintegral_const_mul _ ENNReal.measurable_ofReal]
            exact setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
              rw [Real.eNorm_eq_ofReal (mul_nonneg hlam hy.1.le), ENNReal.ofReal_mul hlam]
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            lintegral_Ioo_standardGammaLevyMeasure_lt_top
    refine hmin.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hy.1])))]
    linarith [Real.add_one_le_exp (-(lam * y))]
  have hIci : IntegrableOn (fun y : ℝ ↦ 1 - Real.exp (-(lam * y))) (Ici 1)
      standardGammaLevyMeasure := by
    have hfin : IsFiniteMeasure (standardGammaLevyMeasure.restrict (Ici 1)) :=
      isFiniteMeasure_restrict.mpr (standardGammaLevyMeasure_Ici_lt_top one_pos).ne
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    have hy1 : (1 : ℝ) ≤ y := hy
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
    linarith [Real.exp_pos (-(lam * y))]
  rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ (Ioo 0 1 ∪ Ici 1) by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ioo, mem_Ici, true_iff]
    by_cases h0 : x ≤ 0
    · exact Or.inl h0
    · exact if h1 : x < 1 then Or.inr (Or.inl ⟨not_le.mp h0, h1⟩)
        else Or.inr (Or.inr (not_lt.mp h1))]
  exact hIic.union (hIoo.union hIci)

/-- Exact Laplace functional of `Measure.levyItoJumpMeasure 0` under
`(gammaPointIntensity α).poissonLaw`. -/
theorem laplaceFunctional_levyItoJumpMeasure_gammaPointIntensity (α : Measure X) [SigmaFinite α]
    {f : X → ℝ} (hf : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    (gammaPointIntensity α).poissonLaw.laplaceFunctional (Measure.levyItoJumpMeasure 0)
        (fun x ↦ ENNReal.ofReal (f x)) =
      (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (Real.log (1 + f x)) ∂α) : ℝ≥0∞) := by
  have hpois := TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun g hg ↦ Measure.laplaceFunctional_poissonLaw (gammaPointIntensity α) hg
  have hL := hpois.laplaceFunctional_levyItoJumpMeasure 0 hf.ennreal_ofReal
  simp only [id_eq, lintegral_zero_measure, zero_add] at hL
  rw [hL]; congr 2
  rw [gammaPointIntensity_def, lintegral_prod
    (fun p : X × ℝ≥0 ↦ 1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * ENNReal.ofReal (f p.1)) : ℝ≥0∞))
    (measurable_const.sub (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp ((measurable_coe_nnreal_ennreal.comp measurable_snd).mul
        (hf.ennreal_ofReal.comp measurable_fst))))).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  dsimp only
  rw [lintegral_map (f := fun y : ℝ≥0 ↦ 1 - (ENNReal.expNeg ((y : ℝ≥0∞) * ENNReal.ofReal (f x)) :
        ℝ≥0∞))
      (measurable_const.sub (measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp (measurable_coe_nnreal_ennreal.mul_const _))))
      measurable_real_toNNReal]
  have hpos_ae : ∀ᵐ y ∂standardGammaLevyMeasure, 0 < y := by
    rw [ae_iff]; exact measure_mono_null (fun y hy ↦ not_lt.mp hy) standardGammaLevyMeasure_Iic_zero
  have hae : (fun y : ℝ ↦ 1 - (ENNReal.expNeg ((y.toNNReal : ℝ≥0∞) * ENNReal.ofReal (f x)) :
      ℝ≥0∞)) =ᵐ[standardGammaLevyMeasure] fun y ↦ ENNReal.ofReal (1 - Real.exp (-(f x * y))) :=
    hpos_ae.mono fun y hy ↦ by
      dsimp only
      rw [show (y.toNNReal : ℝ≥0∞) = ENNReal.ofReal y from rfl, mul_comm (ENNReal.ofReal y),
        ← ENNReal.ofReal_mul (hf_nn x), expNeg_ofReal_eq_ofReal_exp (mul_nonneg (hf_nn x) hy.le),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_one_sub_exp_neg_mul_standardGammaLevyMeasure (hf_nn x))
      (hpos_ae.mono fun y _ ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hf_nn x]))),
    integral_one_sub_exp_standardGammaLevyMeasure (hf_nn x)]

/-- **Kondratiev–da Silva–Streit–Us Lévy–Itô Existence Theorem.** Under
`(gammaPointIntensity α).poissonLaw`, the zero-drift Lévy–Itô jump-integral random measure
`ω ↦ Measure.levyItoJumpMeasure 0 ω` is a gamma random measure with base measure `α`. -/
theorem isGammaRandomMeasure_levyItoJumpMeasure {α : Measure X} [IsFiniteMeasure α]
    (hα0 : α univ ≠ 0) :
    IsGammaRandomMeasure (gammaPointIntensity α).poissonLaw (Measure.levyItoJumpMeasure 0) α := by
  have hαfin : α univ < ∞ := measure_lt_top α univ
  let P := (gammaPointIntensity α).poissonLaw
  let G : Measure (X × ℝ≥0) → Measure X := Measure.levyItoJumpMeasure 0
  have hpois := TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun g hg ↦ Measure.laplaceFunctional_poissonLaw (gammaPointIntensity α) hg
  have hGm : Measurable G := Measure.measurable_levyItoJumpMeasure 0
  have hfin : ∀ᵐ ω ∂P, IsFiniteMeasure (G ω) := by
    have hSm : MeasurableSet {ω : Measure (X × ℝ≥0) | G ω univ < ∞} :=
      measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp hGm) measurable_const
    let c (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
    have hc_pos (k : ℕ) : 0 < c k := by positivity
    have hlog_lim :
        Tendsto (fun k : ℕ ↦ α univ * ENNReal.ofReal (Real.log (1 + c k))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ c k) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlog0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (Real.log (1 + c k))) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.log_one] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            ((Real.continuousAt_log one_pos.ne').tendsto.comp <|
              by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0)
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlog0 (Or.inr hαfin.ne)
    have hrhs_lim : Tendsto
        (fun k : ℕ ↦ (ENNReal.expNeg (α univ * ENNReal.ofReal (Real.log (1 + c k))) : ℝ≥0∞))
        atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp hlog_lim
    have hlhs_lim : Tendsto (fun k : ℕ ↦ P.laplaceFunctional G fun _ ↦ ENNReal.ofReal (c k))
        atTop (𝓝 (P {ω | G ω univ < ∞})) := by
      rw [← lintegral_indicator_one hSm]
      simp_rw [Measure.laplaceFunctional_def]
      refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
        (fun k ↦ Measure.measurable_expNeg_lintegral hGm measurable_const)
        (fun _ ↦ ae_of_all _ fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
        (by rw [lintegral_const, one_mul]; exact (measure_lt_top P univ).ne)
        (ae_of_all _ fun ω ↦ ?_)
      simp_rw [lintegral_const]
      by_cases hω : G ω univ < ∞
      · rw [indicator_of_mem hω, Pi.one_apply]
        have hc0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (c k)) atTop (𝓝 0) := by
          simpa [Function.comp_def, c] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have hprod0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (c k) * G ω univ) atTop (𝓝 0) := by
          simpa only [zero_mul] using ENNReal.Tendsto.mul_const hc0 (Or.inr hω.ne)
        simpa only [Function.comp_def, ENNReal.expNeg_zero, ENNReal.coe_one] using
          (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp hprod0
      · rw [indicator_of_notMem hω, show (fun k : ℕ ↦ (ENNReal.expNeg (ENNReal.ofReal (c k) *
            G ω univ) : ℝ≥0∞)) = fun _ ↦ 0 from funext fun k ↦ by
          rw [top_unique (le_of_not_gt hω), ENNReal.mul_top (ENNReal.ofReal_pos.mpr
            (hc_pos k)).ne', ENNReal.expNeg_top, ENNReal.coe_zero]]
        exact tendsto_const_nhds
    simp_rw [fun k : ℕ ↦ show P.laplaceFunctional G (fun _ ↦ ENNReal.ofReal (c k)) =
        (ENNReal.expNeg (α univ * ENNReal.ofReal (Real.log (1 + c k))) : ℝ≥0∞) by
      simpa [mul_comm] using laplaceFunctional_levyItoJumpMeasure_gammaPointIntensity α
        measurable_const (fun _ ↦ (hc_pos k).le)] at hlhs_lim
    filter_upwards [(prob_compl_eq_zero_iff hSm).mpr (tendsto_nhds_unique hlhs_lim hrhs_lim)]
      with ω hω; exact ⟨hω⟩
  have hnull : ∀ B : Set X, MeasurableSet B → α B = 0 → ∀ᵐ ω ∂P, G ω B = 0 := fun B hB hαB ↦ by
    have hL := laplaceFunctional_levyItoJumpMeasure_gammaPointIntensity α
      (f := B.indicator fun _ ↦ 1) (measurable_const.indicator hB) fun x ↦ by
        by_cases hx : x ∈ B <;> simp [hx]
    have hlog_eq : (fun x ↦ ENNReal.ofReal (Real.log (1 + B.indicator (fun _ ↦ (1 : ℝ)) x))) =
        B.indicator fun _ ↦ ENNReal.ofReal (Real.log 2) := by
      ext x; by_cases hx : x ∈ B <;> simp [hx]; norm_num
    have hofReal_eq : (fun x ↦ ENNReal.ofReal (B.indicator (fun _ ↦ 1) x)) =
        B.indicator fun _ ↦ (1 : ℝ≥0∞) := by ext x; by_cases hx : x ∈ B <;> simp [hx]
    rw [Measure.laplaceFunctional_def, hlog_eq, hofReal_eq, lintegral_indicator_const hB,
      mul_comm, hαB, zero_mul, ENNReal.expNeg_zero, ENNReal.coe_one] at hL
    have hm : Measurable fun ω ↦ (ENNReal.expNeg (G ω B) : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        ((Measure.measurable_coe hB).comp hGm))
    have hL' : ∫⁻ ω, (ENNReal.expNeg (G ω B) : ℝ≥0∞) ∂P = 1 := by
      simpa only [lintegral_indicator_const hB, one_mul] using hL
    have hsub0 : ∫⁻ ω, (1 - (ENNReal.expNeg (G ω B) : ℝ≥0∞)) ∂P = 0 := by
      rw [lintegral_sub hm (hL' ▸ ENNReal.one_ne_top) (ae_of_all _ fun _ ↦
        ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)), lintegral_const, one_mul,
        measure_univ, hL', tsub_self]
    filter_upwards [(lintegral_eq_zero_iff' (measurable_const.sub hm).aemeasurable).mp hsub0]
      with ω hω
    by_contra hne
    exact (ENNReal.expNeg_lt_one hne).ne <| le_antisymm
      (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)) (tsub_eq_zero_iff_le.mp hω)
  have hlaw : ∀ B : Set X, MeasurableSet B → 0 < α.real B →
      HasLaw (fun ω ↦ (G ω).real B) (gammaMeasure (α.real B) 1) P := fun B hB hBpos ↦ by
    let Z : Measure (X × ℝ≥0) → ℝ := fun ω ↦ (G ω).real B
    have hZm : Measurable Z := ENNReal.measurable_toReal.comp ((Measure.measurable_coe hB).comp hGm)
    let _ := isProbabilityMeasure_gammaMeasure hBpos one_pos
    let μZ : Measure ℝ := P.map Z
    have hμZ_prob : IsProbabilityMeasure μZ :=
      (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).mpr inferInstance
    have hμZ_nn : ∀ᵐ x ∂μZ, 0 ≤ x :=
      (ae_map_iff hZm.aemeasurable measurableSet_Ici).mpr (ae_of_all _ fun _ ↦ measureReal_nonneg)
    have hγ_nn : ∀ᵐ x ∂gammaMeasure (α.real B) 1, 0 ≤ x :=
      (ae_pos_gammaMeasure (α.real B) 1).mono fun _ h ↦ h.le
    have hmap_nn : μZ.map Real.toNNReal = (gammaMeasure (α.real B) 1).map Real.toNNReal := by
      refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun lam hlam ↦ ?_
      have hcont : Continuous fun x : ℝ≥0 ↦ Real.exp (-lam * (x : ℝ)) :=
        Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
      rw [integral_map measurable_real_toNNReal.aemeasurable hcont.aestronglyMeasurable,
        integral_map measurable_real_toNNReal.aemeasurable hcont.aestronglyMeasurable,
        integral_congr_ae
          (hμZ_nn.mono fun x hx ↦ congrArg Real.exp (by rw [Real.coe_toNNReal x hx])),
        integral_congr_ae
          (hγ_nn.mono fun x hx ↦ congrArg Real.exp (by rw [Real.coe_toNNReal x hx])),
        integral_map hZm.aemeasurable (by fun_prop)]
      have hmgf := TauCeti.Probability.mgf_id_gammaMeasure hBpos one_pos (t := -lam) (by linarith)
      simp only [mgf, id_eq, div_one] at hmgf
      rw [hmgf, show (1 - -lam) = 1 + lam by ring, Real.rpow_def_of_pos (by linarith),
        show Real.log (1 + lam) * -(α.real B) = -(α.real B * Real.log (1 + lam)) by ring]
      have hL := laplaceFunctional_levyItoJumpMeasure_gammaPointIntensity α
        (f := B.indicator fun _ ↦ lam) (measurable_const.indicator hB) fun x ↦ by
          by_cases hx : x ∈ B <;> simp [hx, hlam]
      have hlog_eq : (fun x ↦ ENNReal.ofReal (Real.log (1 + B.indicator (fun _ ↦ lam) x))) =
          B.indicator fun _ ↦ ENNReal.ofReal (Real.log (1 + lam)) := by
        ext x; by_cases hx : x ∈ B <;> simp [hx]
      have hofReal_eq : (fun x ↦ ENNReal.ofReal (B.indicator (fun _ ↦ lam) x)) =
          B.indicator fun _ ↦ ENNReal.ofReal lam := by ext x; by_cases hx : x ∈ B <;> simp [hx]
      rw [hlog_eq, hofReal_eq, Measure.laplaceFunctional_indicator_const _ _ hB,
        lintegral_indicator_const hB, mul_comm (ENNReal.ofReal (Real.log (1 + lam))),
        ← ofReal_measureReal (s := B) (μ := α), ← ENNReal.ofReal_mul measureReal_nonneg,
        expNeg_ofReal_eq_ofReal_exp (mul_nonneg measureReal_nonneg (Real.log_nonneg (by linarith)))]
        at hL
      have hae_lhs : (fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal lam * G ω B) : ℝ≥0∞)) =ᵐ[P]
          fun ω ↦ ENNReal.ofReal (Real.exp (-lam * Z ω)) :=
        hfin.mono fun ω hωfin ↦ by
          let _ := hωfin; dsimp only
          rw [← ofReal_measureReal (s := B) (μ := G ω), ← ENNReal.ofReal_mul hlam,
            expNeg_ofReal_eq_ofReal_exp (mul_nonneg hlam measureReal_nonneg), neg_mul]
      have hintZ : Integrable (fun ω ↦ Real.exp (-lam * Z ω)) P :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
          nlinarith [measureReal_nonneg (μ := G ω) (s := B)])
      rw [lintegral_congr_ae hae_lhs, ← ofReal_integral_eq_lintegral_ofReal hintZ
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _)] at hL
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)
        (Real.exp_nonneg _)).mp hL
    have hback (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) :
        (ρ.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = ρ := by
      rw [Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
      exact (Measure.map_congr (hρ.mono fun x hx ↦ Real.coe_toNNReal x hx)).trans Measure.map_id
    refine ⟨hZm.aemeasurable, ?_⟩
    change P.map Z = gammaMeasure (α.real B) 1
    change μZ = gammaMeasure (α.real B) 1
    rw [← hback μZ hμZ_nn, hmap_nn, hback (gammaMeasure (α.real B) 1) hγ_nn]
  exact ⟨inferInstance, hGm, ⟨hα0, hαfin⟩, hfin, hnull,
    hpois.isCompletelyRandomMeasure_levyItoJumpMeasure 0, hlaw⟩

/-- **Equivalence in Giry Law of Both Existence Constructions.** The Poisson Lévy–Itô jump-integral
construction has the exact same Giry distribution on `Measure X` as `gammaDirichletLaw α`. -/
theorem map_levyItoJumpMeasure_eq_gammaDirichletLaw {α : Measure X} [IsFiniteMeasure α]
    (hα0 : α univ ≠ 0) :
    (gammaPointIntensity α).poissonLaw.map (Measure.levyItoJumpMeasure 0) =
      gammaDirichletLaw α := by
  have h1 := isGammaRandomMeasure_levyItoJumpMeasure hα0
  have h2 := isGammaRandomMeasure_id_gammaDirichletLaw hα0 (measure_lt_top α univ)
  simpa using h1.map_eq h2

end LevyItoPoisson

end ProbabilityTheory
