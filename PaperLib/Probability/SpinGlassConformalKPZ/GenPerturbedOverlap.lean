module

public import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedOverlap

import TauCeti.MeasureTheory.Integral.Bind

/-!
# Generalized Perturbed Replica Overlap Law

Generalizes the quenched perturbed Gibbs measure (`pertExtGibbsMeasure`) and overlap law
(`pertExtOverlapLawAt`) from the SK Hamiltonian to any measurable base Hamiltonian
`H₀ : Ω₀ → S → ℝ` on a finite state space `S` equipped with an Ising projection
`restr : S → (Fin N → Bool)`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal InnerProductSpace

namespace ProbabilityTheory

section GenPerturbedOverlap

/-- Generalized perturbed partition function
`∑ σ : S, exp (H₀ q₀ σ + pertHamiltonian s u z (restr σ))`. -/
noncomputable def genPertPartition {N : ℕ} {Ω₀ S : Type*} [Fintype S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin N → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) : ℝ :=
  ∑ σ : S, Real.exp (H₀ q₀ σ + pertHamiltonian s u z (restr σ))

lemma genPertPartition_def {N : ℕ} {Ω₀ S : Type*} [Fintype S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin N → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) :
    genPertPartition H₀ restr s u q₀ z =
      ∑ σ : S, Real.exp (H₀ q₀ σ + pertHamiltonian s u z (restr σ)) := rfl

theorem genPertPartition_pos {N : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin N → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) :
    0 < genPertPartition H₀ restr s u q₀ z :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Generalized perturbed Gibbs weight on `S`. -/
noncomputable def genPertWeight {N : ℕ} {Ω₀ S : Type*} [Fintype S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin N → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) (σ : S) : ℝ :=
  Real.exp (H₀ q₀ σ + pertHamiltonian s u z (restr σ)) /
    genPertPartition H₀ restr s u q₀ z

lemma genPertWeight_def {N : ℕ} {Ω₀ S : Type*} [Fintype S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin N → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) (σ : S) :
    genPertWeight H₀ restr s u q₀ z σ =
      Real.exp (H₀ q₀ σ + pertHamiltonian s u z (restr σ)) /
        genPertPartition H₀ restr s u q₀ z := rfl

lemma genPertWeight_nonneg {N : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin N → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) (σ : S) :
    0 ≤ genPertWeight H₀ restr s u q₀ z σ :=
  div_nonneg (Real.exp_pos _).le (genPertPartition_pos H₀ restr s u q₀ z).le

lemma sum_genPertWeight {N : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin N → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) :
    ∑ σ : S, genPertWeight H₀ restr s u q₀ z σ = 1 := by
  simp only [genPertWeight, ← Finset.sum_div, ← genPertPartition_def]
  exact div_self (genPertPartition_pos H₀ restr s u q₀ z).ne'

lemma prod_genPertWeight_le_one {N : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin N → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) {r : ℕ} (τ : Fin r → S) :
    ∏ i : Fin r, genPertWeight H₀ restr s u q₀ z (τ i) ≤ 1 := by
  have hle1 (σ : S) : genPertWeight H₀ restr s u q₀ z σ ≤ 1 := by
    rw [← sum_genPertWeight H₀ restr s u q₀ z]
    exact Finset.single_le_sum (fun σ' _ ↦ genPertWeight_nonneg H₀ restr s u q₀ z σ')
      (Finset.mem_univ σ)
  exact (Finset.prod_induction (fun i ↦ genPertWeight H₀ restr s u q₀ z (τ i))
    (fun x ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦ ⟨mul_nonneg ha0 hb0, by nlinarith⟩)
    ⟨zero_le_one, le_rfl⟩
    fun i _ ↦ ⟨genPertWeight_nonneg H₀ restr s u q₀ z (τ i), hle1 (τ i)⟩).2

lemma continuous_genPertWeight_z {N : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin N → ℝ)
    (q₀ : Ω₀) (σ : S) :
    Continuous (fun z : PertSpinIdx N N → ℝ ↦ genPertWeight H₀ restr s u q₀ z σ) := by
  have hnum (τ : S) :
      Continuous (fun z : PertSpinIdx N N → ℝ ↦
        Real.exp (H₀ q₀ τ + pertHamiltonian s u z (restr τ))) := by
    refine Real.continuous_exp.comp (continuous_const.add ?_)
    simp_rw [pertHamiltonian_def]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
      continuous_const.mul (continuous_pertTermField p (restr τ)))
  refine (hnum σ).div (continuous_finsetSum Finset.univ fun τ _ ↦ hnum τ) fun z ↦ ?_
  exact (genPertPartition_pos H₀ restr s u q₀ z).ne'

lemma continuous_genPertWeight_u {N : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) (σ : S) :
    Continuous (fun u : Fin N → ℝ ↦ genPertWeight H₀ restr s u q₀ z σ) := by
  have hnum (τ : S) :
      Continuous (fun u : Fin N → ℝ ↦
        Real.exp (H₀ q₀ τ + pertHamiltonian s u z (restr τ))) := by
    refine Real.continuous_exp.comp (continuous_const.add ?_)
    simp_rw [pertHamiltonian_def]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
      (continuous_const.mul (continuous_apply p)).mul continuous_const)
  refine (hnum σ).div (continuous_finsetSum Finset.univ fun τ _ ↦ hnum τ) fun u ↦ ?_
  exact (genPertPartition_pos H₀ restr s u q₀ z).ne'

lemma measurable_genPertWeight_qz {N : ℕ} {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    [Fintype S] (H₀ : Ω₀ → S → ℝ)
    (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin N → ℝ) (σ : S) :
    Measurable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
      genPertWeight H₀ restr s u q.1 q.2 σ) := by
  have hnum (τ : S) :
      Measurable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
        Real.exp (H₀ q.1 τ + pertHamiltonian s u q.2 (restr τ))) := by
    refine Real.continuous_exp.measurable.comp (((hH₀ τ).comp measurable_fst).add ?_)
    have hc : Continuous (fun z : PertSpinIdx N N → ℝ ↦ pertHamiltonian s u z (restr τ)) := by
      simp_rw [pertHamiltonian_def]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
        continuous_const.mul (continuous_pertTermField p (restr τ)))
    exact hc.measurable.comp measurable_snd
  exact (hnum σ).div (Finset.measurable_sum Finset.univ fun τ _ ↦ hnum τ)

private lemma sum_smul_dirac_apply_gen {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (w : ι → ℝ≥0) (x : ι → α) {t : Set α} (ht : MeasurableSet t) :
    (∑ i ∈ s, w i • Measure.dirac (x i)) t =
      ∑ i ∈ s, (w i : ℝ≥0∞) * Set.indicator t (fun _ ↦ (1 : ℝ≥0∞)) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply,
      Measure.coe_nnreal_smul_apply, Measure.dirac_apply' _ ht, ih]
    rfl

private lemma sum_ofReal_smul_dirac_apply_gen {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (w : ι → ℝ) (x : ι → α) {t : Set α} (ht : MeasurableSet t) :
    (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) t =
      ∑ i ∈ s, ENNReal.ofReal (w i) * Set.indicator t (fun _ ↦ (1 : ℝ≥0∞)) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ ht, ih]
    rfl

/-- Quenched Gibbs probability measure on the closed unit ball of `EuclideanSpace ℝ (Fin N)`
for the generalized perturbed Hamiltonian. -/
noncomputable def genPertGibbsMeasure {N : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin N → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) :
    ProbabilityMeasure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :=
  ⟨∑ σ : S, (genPertWeight H₀ restr s u q₀ z σ).toNNReal •
      Measure.dirac (pertSpinBallVec N (restr σ)),
    TauCeti.isProbabilityMeasure_sum_smul_dirac (by
      rw [← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_one]
      simp only [Real.coe_toNNReal _ (genPertWeight_nonneg H₀ restr s u q₀ z _)]
      exact sum_genPertWeight H₀ restr s u q₀ z)
      (fun σ ↦ pertSpinBallVec N (restr σ))⟩

lemma genPertGibbsMeasure_toMeasure_eq {N : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin N → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) :
    (genPertGibbsMeasure H₀ restr s u q₀ z :
        Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) =
      ∑ σ : S, ENNReal.ofReal (genPertWeight H₀ restr s u q₀ z σ) •
        Measure.dirac (pertSpinBallVec N (restr σ)) := by
  refine Measure.ext fun t ht ↦ ?_
  change (∑ σ : S, (genPertWeight H₀ restr s u q₀ z σ).toNNReal •
      Measure.dirac (pertSpinBallVec N (restr σ))) t = _
  rw [sum_smul_dirac_apply_gen _ _ _ ht, sum_ofReal_smul_dirac_apply_gen _ _ _ ht]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (genPertWeight_nonneg H₀ restr s u q₀ z σ)]

lemma measurable_genPertGibbsMeasureAt {N : ℕ} {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    [Fintype S] [Nonempty S] (H₀ : Ω₀ → S → ℝ)
    (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin N → ℝ) :
    Measurable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
      genPertGibbsMeasure H₀ restr s u q.1 q.2) := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_)
  have heq : (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
      (genPertGibbsMeasure H₀ restr s u q.1 q.2 :
        Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) t) =
      fun q ↦ ∑ σ : S, ENNReal.ofReal (genPertWeight H₀ restr s u q.1 q.2 σ) *
        Set.indicator t (fun _ ↦ (1 : ℝ≥0∞)) (pertSpinBallVec N (restr σ)) := by
    ext q
    rw [genPertGibbsMeasure_toMeasure_eq, sum_ofReal_smul_dirac_apply_gen _ _ _ ht]
  change Measurable fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
    (genPertGibbsMeasure H₀ restr s u q.1 q.2 :
      Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) t
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
  exact (ENNReal.measurable_ofReal.comp
    (measurable_genPertWeight_qz H₀ hH₀ restr s u σ)).mul measurable_const

/-- `(P₀ × pertCouplingMeasure)`-averaged replica overlap law of the generalized perturbed
Gibbs measure at fixed perturbation parameter vector `u : Fin N → ℝ`. -/
noncomputable def genPertOverlapLawAt (N : ℕ) {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (u : Fin N → ℝ) :
    ProbabilityMeasure OverlapArray :=
  gibbsOverlapLaw (P₀.prod (pertCouplingMeasure N N))
    (fun q ↦ genPertGibbsMeasure H₀ restr (pertScale N) u q.1 q.2)
    (measurable_genPertGibbsMeasureAt H₀ hH₀ restr (pertScale N) u)

@[simp] lemma genPertWeight_zero_scale {N : ℕ} {Ω₀ S : Type*} [Fintype S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (u : Fin N → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N N → ℝ) (σ : S) :
    genPertWeight H₀ restr 0 u q₀ z σ =
      Real.exp (H₀ q₀ σ) / ∑ τ : S, Real.exp (H₀ q₀ τ) := by
  simp [genPertWeight_def, genPertPartition_def, pertHamiltonian_def]

theorem isReplicaOverlapLaw_genPertOverlapLawAt (N : ℕ) {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (u : Fin N → ℝ) :
    IsReplicaOverlapLaw (genPertOverlapLawAt N P₀ H₀ hH₀ restr u) :=
  isReplicaOverlapLaw_gibbsOverlapLaw _ _ _

theorem genPertOverlapLawAt_unitPsdOverlapCone_eq_one {N : ℕ} (hN : 1 ≤ N)
    {Ω₀ S : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    [Fintype S] [Nonempty S] (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (u : Fin N → ℝ) :
    (genPertOverlapLawAt N P₀ H₀ hH₀ restr u : Measure OverlapArray) unitPsdOverlapCone = 1 := by
  refine gibbsOverlapLaw_unitPsdOverlapCone_eq_one _ _ _ (.of_forall fun q ↦ ?_)
  rw [genPertGibbsMeasure_toMeasure_eq]
  let B : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    {v | ‖(v : EuclideanSpace ℝ (Fin N))‖ = 1}
  have hB_meas : MeasurableSet B :=
    (isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const).measurableSet
  change (∑ σ : S, ENNReal.ofReal (genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ) •
      Measure.dirac (pertSpinBallVec N (restr σ))) B = 1
  rw [sum_ofReal_smul_dirac_apply_gen _ _ _ hB_meas]
  have hdirac (σ : S) :
      ENNReal.ofReal (genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ) *
          Set.indicator B (fun _ ↦ (1 : ℝ≥0∞)) (pertSpinBallVec N (restr σ)) =
        ENNReal.ofReal (genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ) := by
    rw [Set.indicator_of_mem (pertSpinBallVec_norm hN (restr σ)), mul_one]
  simp_rw [hdirac]
  rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ genPertWeight_nonneg _ _ _ _ _ _ _,
    sum_genPertWeight, ENNReal.ofReal_one]

private lemma integral_pi_fin_sum_dirac_gen {E S : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Fintype S]
    {μ : Measure E} [IsProbabilityMeasure μ] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (e : S → E)
    (hμ : μ = ∑ s : S, ENNReal.ofReal (w s) • Measure.dirac (e s)) :
    ∀ (r : ℕ) (Ψ : (Fin r → E) → ℝ),
      Measurable Ψ → (∃ M : ℝ, ∀ x, |Ψ x| ≤ M) →
      ∫ x : Fin r → E, Ψ x ∂(Measure.pi fun _ : Fin r ↦ μ) =
        ∑ τ : Fin r → S, (∏ i : Fin r, w (τ i)) * Ψ (fun i ↦ e (τ i))
  | 0, Ψ, _, _ => by
    have huniq : Unique (Fin 0 → S) := Pi.uniqueOfIsEmpty _
    have huniv : (Finset.univ : Finset (Fin 0 → S)) = {default} := Finset.univ_unique
    have hconst : ∀ x : Fin 0 → E, Ψ x = Ψ default := fun x ↦ by
      congr 1; exact Subsingleton.elim x default
    simp_rw [hconst]
    rw [integral_const, Measure.real_def, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one,
      one_smul, huniv, Finset.sum_singleton, Fin.prod_univ_zero, one_mul]
  | r + 1, Ψ, hΨm, ⟨M, hΨM⟩ => by
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ μ) 0).symm
    rw [← hmp.integral_comp']
    have hprod_eq : (∫ p : E × (Fin r → E),
        Ψ (Fin.cons p.1 p.2) ∂(μ.prod (Measure.pi fun _ : Fin r ↦ μ))) =
        ∫ x₀ : E, (∫ x' : Fin r → E,
          Ψ (Fin.cons x₀ x') ∂(Measure.pi fun _ : Fin r ↦ μ)) ∂μ := by
      have hcons_m : Measurable (fun p : E × (Fin r → E) ↦ Ψ (Fin.cons p.1 p.2)) :=
        hΨm.comp (Measurable.of_eval fun i ↦
          Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i)
      have hint_prod : Integrable (fun p : E × (Fin r → E) ↦ Ψ (Fin.cons p.1 p.2))
          (μ.prod (Measure.pi fun _ : Fin r ↦ μ)) :=
        Integrable.of_bound hcons_m.aestronglyMeasurable M
          (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hΨM _)
      exact integral_prod _ hint_prod
    have hcons_meas (x₀ : E) : Measurable (fun x' : Fin r → E ↦ Ψ (Fin.cons x₀ x')) :=
      hΨm.comp (Measurable.of_eval fun i ↦
        Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) i)
    have hih (x₀ : E) :
        (∫ x' : Fin r → E, Ψ (Fin.cons x₀ x') ∂(Measure.pi fun _ : Fin r ↦ μ)) =
          ∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons x₀ (fun i ↦ e (τ' i))) :=
      integral_pi_fin_sum_dirac_gen hw e hμ r _ (hcons_meas x₀) ⟨M, fun x' ↦ hΨM _⟩
    have hstep1 :
        (∫ x₀ : E, (∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons x₀ (fun i ↦ e (τ' i)))) ∂μ) =
          ∑ s₀ : S, w s₀ * ∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons (e s₀) (fun i ↦ e (τ' i))) := by
      rw [hμ, ← Measure.sum_fintype, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top),
        tsum_fintype]
      refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hw s₀)]
    calc ∫ p : E × (Fin r → E), Ψ ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ E) 0).symm p)
          ∂(μ.prod (Measure.pi fun _ : Fin r ↦ μ))
        = ∫ p : E × (Fin r → E), Ψ (Fin.cons p.1 p.2)
            ∂(μ.prod (Measure.pi fun _ : Fin r ↦ μ)) := by
          refine integral_congr_ae (.of_forall fun p ↦ congrArg Ψ ?_)
          ext i
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      _ = ∫ x₀ : E, (∫ x' : Fin r → E, Ψ (Fin.cons x₀ x')
            ∂(Measure.pi fun _ : Fin r ↦ μ)) ∂μ := hprod_eq
      _ = ∫ x₀ : E, (∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons x₀ (fun i ↦ e (τ' i)))) ∂μ := by
          refine integral_congr_ae (.of_forall fun x₀ ↦ hih x₀)
      _ = ∑ s₀ : S, w s₀ * ∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons (e s₀) (fun i ↦ e (τ' i))) := hstep1
      _ = ∑ τ : Fin (r + 1) → S,
            (∏ i : Fin (r + 1), w (τ i)) * Ψ (fun i ↦ e (τ i)) := by
          let eqv : (Fin (r + 1) → S) ≃ (S × (Fin r → S)) :=
            ⟨fun τ ↦ (τ 0, Fin.tail τ), fun p ↦ Fin.cons p.1 p.2,
              fun τ ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i,
              fun p ↦ by ext <;> simp⟩
          symm
          rw [Fintype.sum_equiv eqv _ (fun p : S × (Fin r → S) ↦
            (w p.1 * ∏ i : Fin r, w (p.2 i)) * Ψ (Fin.cons (e p.1) (fun i ↦ e (p.2 i))))
            (fun τ ↦ ?_), Fintype.sum_prod_type]
          · refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun τ' _ ↦ by rw [mul_assoc]
          · rw [Fin.prod_univ_succ]
            congr 2
            ext i
            refine Fin.cases rfl (fun _ ↦ rfl) i

lemma integral_genPertOverlapLawAt_principal {N : ℕ} (hN : 1 ≤ N)
    {Ω₀ S : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    [Fintype S] [Nonempty S] (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (u : Fin N → ℝ) (r : ℕ)
    {Φ : (Fin r × Fin r → Set.Icc (-1 : ℝ) 1) → ℝ}
    (hΦm : Measurable Φ) (hΦb : ∃ M : ℝ, ∀ A, |Φ A| ≤ M) :
    (∫ Q, Φ (overlapPrincipal r Q)
        ∂(genPertOverlapLawAt N P₀ H₀ hH₀ restr u : Measure OverlapArray)) =
      ∫ q : Ω₀ × (PertSpinIdx N N → ℝ),
        ∑ τ : Fin r → S,
          (∏ i : Fin r, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            Φ (fun p ↦ ⟨siteOverlap Finset.univ
                (isingSpin ∘ restr (τ p.1))
                (isingSpin ∘ restr (τ p.2)),
              siteOverlap_ising_mem_Icc _ _⟩)
        ∂(P₀.prod (pertCouplingMeasure N N)) := by
  obtain ⟨M, hM⟩ := hΦb
  let H := EuclideanSpace ℝ (Fin N)
  let X := Metric.closedBall (0 : H) 1
  let G : (Ω₀ × (PertSpinIdx N N → ℝ)) → ProbabilityMeasure X :=
    fun q ↦ genPertGibbsMeasure H₀ restr (pertScale N) u q.1 q.2
  have hG : Measurable G := measurable_genPertGibbsMeasureAt H₀ hH₀ restr (pertScale N) u
  let Ψ' : (Fin r → X) → ℝ := fun v ↦
    Φ (fun p ↦ ⟨⟪(v p.1 : H), (v p.2 : H)⟫_ℝ, by
      have hu : ‖(v p.1 : H)‖ ≤ 1 := mem_closedBall_zero_iff.mp (v p.1).2
      have hw : ‖(v p.2 : H)‖ ≤ 1 := mem_closedBall_zero_iff.mp (v p.2).2
      exact abs_le.mp ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (by linarith)))⟩)
  have hΨ'c : Continuous (fun v : Fin r → X ↦
      (fun p : Fin r × Fin r ↦ (⟨⟪(v p.1 : H), (v p.2 : H)⟫_ℝ, by
        have hu : ‖(v p.1 : H)‖ ≤ 1 := mem_closedBall_zero_iff.mp (v p.1).2
        have hw : ‖(v p.2 : H)‖ ≤ 1 := mem_closedBall_zero_iff.mp (v p.2).2
        exact abs_le.mp ((abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (by linarith)))⟩ :
        Set.Icc (-1 : ℝ) 1))) :=
    continuous_pi fun p ↦ Continuous.subtype_mk
      (Continuous.inner (continuous_subtype_val.comp (continuous_apply p.1))
        (continuous_subtype_val.comp (continuous_apply p.2))) _
  have hΨ'm : Measurable Ψ' := hΦm.comp hΨ'c.measurable
  let prefixProj : (ℕ → X) → (Fin r → X) := fun v i ↦ v i.1
  have hprojm : Measurable prefixProj := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hmap_eq :
      (∫ Q, Φ (overlapPrincipal r Q)
          ∂(genPertOverlapLawAt N P₀ H₀ hH₀ restr u : Measure OverlapArray)) =
        ∫ v : ℕ → X, Ψ' (prefixProj v)
          ∂(gibbsReplicaInfiniteLaw (P₀.prod (pertCouplingMeasure N N)) G hG :
            Measure (ℕ → X)) := by
    rw [genPertOverlapLawAt, gibbsOverlapLaw_toMeasure]
    have hmeas_int : AEStronglyMeasurable (fun Q : OverlapArray ↦ Φ (overlapPrincipal r Q))
        (Measure.map hilbertOverlapMap
          (gibbsReplicaInfiniteLaw (P₀.prod (pertCouplingMeasure N N)) G hG :
            Measure (ℕ → X))) :=
      (hΦm.comp (measurable_overlapPrincipal r)).aestronglyMeasurable
    rw [integral_map measurable_hilbertOverlapMap.aemeasurable hmeas_int]
    refine integral_congr_ae (.of_forall fun v ↦ congrArg Φ ?_)
    ext p
    simp [overlapPrincipal_apply, hilbertOverlapMap_coe_apply, prefixProj]
  have hint_inf : Integrable (fun v : ℕ → X ↦ Ψ' (prefixProj v))
      ((P₀.prod (pertCouplingMeasure N N)).bind fun q ↦
        Measure.infinitePi fun _ : ℕ ↦ (G q : Measure X)) := by
    rw [← gibbsReplicaInfiniteLaw_def (P₀.prod (pertCouplingMeasure N N)) G hG]
    exact Integrable.of_bound (hΨ'm.comp hprojm).aestronglyMeasurable M
      (.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM _)
  have hbind := Measure.integral_bind
    (μ := P₀.prod (pertCouplingMeasure N N))
    (K := fun q ↦ Measure.infinitePi fun _ : ℕ ↦ (G q : Measure X))
    (f := fun v : ℕ → X ↦ Ψ' (prefixProj v))
    (TauCeti.MeasureTheory.measurable_infinitePi_const.comp hG).aemeasurable hint_inf
  rw [hmap_eq, gibbsReplicaInfiniteLaw_def, hbind]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  dsimp only
  have hmap_inf :
      (∫ v : ℕ → X, Ψ' (prefixProj v)
          ∂(Measure.infinitePi fun _ : ℕ ↦ (G q : Measure X))) =
        ∫ x : Fin r → X, Ψ' x ∂(Measure.pi fun _ : Fin r ↦ (G q : Measure X)) := by
    rw [← integral_map hprojm.aemeasurable hΨ'm.aestronglyMeasurable,
      TauCeti.MeasureTheory.map_prefixProj_infinitePi_const (G q) r]
  rw [hmap_inf, integral_pi_fin_sum_dirac_gen
    (fun σ ↦ genPertWeight_nonneg _ _ _ _ _ _ _)
    (fun σ ↦ pertSpinBallVec N (restr σ))
    (genPertGibbsMeasure_toMeasure_eq H₀ restr (pertScale N) u q.1 q.2)
    r Ψ' hΨ'm ⟨M, fun _ ↦ hM _⟩]
  simp only [Ψ', inner_pertSpinBallVec hN]

private noncomputable def genPertCoordProdIntegrand {N k : ℕ} {Ω₀ S : Type*} [Fintype S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool))
    (idx : Fin k → ℕ × ℕ) (r : ℕ) (hlt1 : ∀ j, (idx j).1 < r)
    (hlt2 : ∀ j, (idx j).2 < r) (u : Fin N → ℝ)
    (q : Ω₀ × (PertSpinIdx N N → ℝ)) : ℝ :=
  ∑ τ : Fin r → S,
    (∏ i : Fin r, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
      ∏ j : Fin k, siteOverlap Finset.univ
        (isingSpin ∘ restr (τ ⟨(idx j).1, hlt1 j⟩))
        (isingSpin ∘ restr (τ ⟨(idx j).2, hlt2 j⟩))

private lemma continuous_genPertCoordProdIntegrand_u {N k : ℕ} {Ω₀ S : Type*}
    [Fintype S] [Nonempty S] (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool))
    (idx : Fin k → ℕ × ℕ) (r : ℕ) (hlt1 : ∀ j, (idx j).1 < r)
    (hlt2 : ∀ j, (idx j).2 < r) (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
    Continuous (fun u : Fin N → ℝ ↦
      genPertCoordProdIntegrand H₀ restr idx r hlt1 hlt2 u q) := by
  unfold genPertCoordProdIntegrand
  exact continuous_finsetSum Finset.univ fun τ _ ↦
    (continuous_finsetProd Finset.univ fun i _ ↦
      continuous_genPertWeight_u H₀ restr (pertScale N) q.1 q.2 (τ i)).mul continuous_const

private lemma measurable_genPertCoordProdIntegrand_q {N k : ℕ} {Ω₀ S : Type*}
    [MeasurableSpace Ω₀] [Fintype S] (H₀ : Ω₀ → S → ℝ)
    (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ) (restr : S → (Fin N → Bool))
    (idx : Fin k → ℕ × ℕ) (r : ℕ) (hlt1 : ∀ j, (idx j).1 < r)
    (hlt2 : ∀ j, (idx j).2 < r) (u : Fin N → ℝ) :
    Measurable (fun q : Ω₀ × (PertSpinIdx N N → ℝ) ↦
      genPertCoordProdIntegrand H₀ restr idx r hlt1 hlt2 u q) := by
  unfold genPertCoordProdIntegrand
  exact Finset.measurable_sum Finset.univ fun τ _ ↦
    (Finset.measurable_prod Finset.univ fun i _ ↦
      measurable_genPertWeight_qz H₀ hH₀ restr (pertScale N) u (τ i)).mul measurable_const

private lemma norm_genPertCoordProdIntegrand_le_one {N k : ℕ} {Ω₀ S : Type*}
    [Fintype S] [Nonempty S] (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool))
    (idx : Fin k → ℕ × ℕ) (r : ℕ) (hlt1 : ∀ j, (idx j).1 < r)
    (hlt2 : ∀ j, (idx j).2 < r) (u : Fin N → ℝ) (q : Ω₀ × (PertSpinIdx N N → ℝ)) :
    ‖genPertCoordProdIntegrand H₀ restr idx r hlt1 hlt2 u q‖ ≤ 1 := by
  unfold genPertCoordProdIntegrand
  rw [Real.norm_eq_abs]
  have hprod_le (τ : Fin r → S) :
      |∏ j : Fin k, siteOverlap Finset.univ
          (isingSpin ∘ restr (τ ⟨(idx j).1, hlt1 j⟩))
          (isingSpin ∘ restr (τ ⟨(idx j).2, hlt2 j⟩))| ≤ 1 := by
    rw [abs_prod]
    calc ∏ j : Fin k, |siteOverlap Finset.univ
            (isingSpin ∘ restr (τ ⟨(idx j).1, hlt1 j⟩))
            (isingSpin ∘ restr (τ ⟨(idx j).2, hlt2 j⟩))|
        ≤ ∏ _j : Fin k, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
            abs_le.mpr (siteOverlap_ising_mem_Icc _ _)
      _ = 1 := by simp
  calc |∑ τ : Fin r → S,
          (∏ i : Fin r, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            ∏ j : Fin k, siteOverlap Finset.univ
              (isingSpin ∘ restr (τ ⟨(idx j).1, hlt1 j⟩))
              (isingSpin ∘ restr (τ ⟨(idx j).2, hlt2 j⟩))|
      ≤ ∑ τ : Fin r → S,
          (∏ i : Fin r, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) *
            |∏ j : Fin k, siteOverlap Finset.univ
              (isingSpin ∘ restr (τ ⟨(idx j).1, hlt1 j⟩))
              (isingSpin ∘ restr (τ ⟨(idx j).2, hlt2 j⟩))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun τ _ ↦ by
          rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
            genPertWeight_nonneg _ _ _ _ _ _ _)]
    _ ≤ ∑ τ : Fin r → S,
          (∏ i : Fin r, genPertWeight H₀ restr (pertScale N) u q.1 q.2 (τ i)) :=
        Finset.sum_le_sum fun τ _ ↦ mul_le_of_le_one_right
          (Finset.prod_nonneg fun i _ ↦ genPertWeight_nonneg _ _ _ _ _ _ _) (hprod_le τ)
    _ = 1 := by
        rw [← Fintype.sum_pow (fun σ ↦ genPertWeight H₀ restr (pertScale N) u q.1 q.2 σ) r]
        simp [sum_genPertWeight]

theorem continuous_genPertOverlapLawAt (N : ℕ) {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) :
    Continuous (genPertOverlapLawAt N P₀ H₀ hH₀ restr) := by
  rw [continuous_iff_seqContinuous]
  intro uₙ u₀ hu
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hfun : (fun k ↦ genPertOverlapLawAt 0 P₀ H₀ hH₀ restr (uₙ k)) =
        fun _ ↦ genPertOverlapLawAt 0 P₀ H₀ hH₀ restr u₀ := by
      ext1 k
      congr 1
      exact Subsingleton.elim (uₙ k) u₀
    change Tendsto (fun k ↦ genPertOverlapLawAt 0 P₀ H₀ hH₀ restr (uₙ k)) atTop
      (𝓝 (genPertOverlapLawAt 0 P₀ H₀ hH₀ restr u₀))
    rw [hfun]
    exact tendsto_const_nhds
  · refine ((tfae_tendsto_probabilityMeasure_overlapArray
        (fun k ↦ genPertOverlapLawAt N P₀ H₀ hH₀ restr (uₙ k))
        (genPertOverlapLawAt N P₀ H₀ hH₀ restr u₀)).out 3 1).mp
      fun k idx ↦ ?_
    let r : ℕ := (Finset.univ.sup fun j : Fin k ↦ max (idx j).1 (idx j).2) + 1
    have hlt1 (j : Fin k) : (idx j).1 < r := Nat.lt_succ_of_le <|
      (le_max_left _ _).trans (Finset.le_sup (f := fun i : Fin k ↦ max (idx i).1 (idx i).2)
        (Finset.mem_univ j))
    have hlt2 (j : Fin k) : (idx j).2 < r := Nat.lt_succ_of_le <|
      (le_max_right _ _).trans (Finset.le_sup (f := fun i : Fin k ↦ max (idx i).1 (idx i).2)
        (Finset.mem_univ j))
    let Φ : (Fin r × Fin r → Set.Icc (-1 : ℝ) 1) → ℝ :=
      fun A ↦ ∏ j : Fin k, (A (⟨(idx j).1, hlt1 j⟩, ⟨(idx j).2, hlt2 j⟩) : ℝ)
    have hΦc : Continuous Φ := continuous_finsetProd Finset.univ fun j _ ↦
      continuous_subtype_val.comp (continuous_apply _)
    have hΦb : ∀ A, |Φ A| ≤ 1 := fun A ↦ by
      rw [abs_prod]
      calc ∏ j : Fin k, |(A (⟨(idx j).1, hlt1 j⟩, ⟨(idx j).2, hlt2 j⟩) : ℝ)|
          ≤ ∏ _j : Fin k, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
              abs_le.mpr (A (⟨(idx j).1, hlt1 j⟩, ⟨(idx j).2, hlt2 j⟩)).2
        _ = 1 := by simp
    have heval (u : Fin N → ℝ) :
        (∫ Q, (∏ j : Fin k, overlapCoord (idx j).1 (idx j).2 Q)
          ∂(genPertOverlapLawAt N P₀ H₀ hH₀ restr u : Measure OverlapArray)) =
          ∫ q, genPertCoordProdIntegrand H₀ restr idx r hlt1 hlt2 u q
            ∂(P₀.prod (pertCouplingMeasure N N)) := by
      have hcomp : (fun Q : OverlapArray ↦ ∏ j : Fin k, overlapCoord (idx j).1 (idx j).2 Q) =
          fun Q ↦ Φ (overlapPrincipal r Q) := by
        ext Q
        simp only [Φ, overlapPrincipal_apply, overlapCoord_apply]
      rw [hcomp]
      exact integral_genPertOverlapLawAt_principal hN P₀ H₀ hH₀ restr u r
        hΦc.measurable ⟨1, hΦb⟩
    simp_rw [heval]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun j ↦ (measurable_genPertCoordProdIntegrand_q H₀ hH₀ restr idx r hlt1 hlt2
        (uₙ j)).aestronglyMeasurable)
      (integrable_const 1)
      (fun j ↦ .of_forall fun q ↦
        norm_genPertCoordProdIntegrand_le_one H₀ restr idx r hlt1 hlt2 (uₙ j) q)
      (.of_forall fun q ↦
        ((continuous_genPertCoordProdIntegrand_u H₀ restr idx r hlt1 hlt2 q).tendsto u₀).comp hu)

end GenPerturbedOverlap

end ProbabilityTheory
