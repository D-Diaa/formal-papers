module

public import PaperLib.InformationTheory.Quantum.Measurement.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Concentration Inequalities for Quantum Measurements

Probability measures, ensemble-average density matrices, and Hoeffding-type concentration bounds
for independent and identically distributed quantum measurements under standard Lean axioms:

- Ensemble-average density matrices `PaperLib.Matrix.ensembleAvg`, convexity closure
  `PaperLib.Matrix.IsDensityMatrix.ensembleAvg`, and Born-rule / expectation linearity
  (`PaperLib.Matrix.POVM.prob_ensembleAvg`, `PaperLib.Matrix.POVM.expectation_ensembleAvg`).
- Identification of the outcome law of `n`-fold tensor-product POVM measurements
  `PaperLib.Matrix.POVM.piKronecker` on `ρ^{\otimes n}` (and of measuring `n` i.i.d. random
  density matrices drawn from an ensemble `p`) with the product measure
  `PaperLib.Matrix.POVM.iidMeasure`.
- One-sided and two-sided quantum Hoeffding bounds
  (`PaperLib.Matrix.POVM.measure_empiricalMean_sub_expectation_ge_le`,
  `PaperLib.Matrix.POVM.measure_expectation_sub_empiricalMean_ge_le`,
  `PaperLib.Matrix.POVM.measure_abs_empiricalMean_sub_expectation_ge_le`,
  `PaperLib.Matrix.POVM.measure_abs_empiricalMean_sub_expectation_ge_le_half`,
  `PaperLib.Matrix.POVM.iidEnsemble_abs_empiricalMean_sub_expectation_ge_le_half`).

## Main definitions

- `PaperLib.Matrix.ensembleAvg`
- `PaperLib.Matrix.POVM.iidEnsembleJointPMF`
- `PaperLib.Matrix.POVM.iidMeasure`

## Main results

- `PaperLib.Matrix.posSemidef_ensembleAvg`, `PaperLib.Matrix.trace_ensembleAvg`,
  `PaperLib.Matrix.IsDensityMatrix.ensembleAvg`
- `PaperLib.Matrix.POVM.prob_ensembleAvg`, `PaperLib.Matrix.POVM.expectation_ensembleAvg`
- `PaperLib.Matrix.POVM.map_snd_iidEnsembleJointPMF`,
  `PaperLib.Matrix.POVM.piKronecker_pmf_toMeasure_eq_pi`,
  `PaperLib.Matrix.POVM.piKronecker_pmf_toMeasure_eq_iidMeasure`,
  `PaperLib.Matrix.POVM.toMeasure_map_snd_iidEnsembleJointPMF`
- `PaperLib.Matrix.POVM.measure_empiricalMean_sub_expectation_ge_le`,
  `PaperLib.Matrix.POVM.measure_expectation_sub_empiricalMean_ge_le`,
  `PaperLib.Matrix.POVM.measure_abs_empiricalMean_sub_expectation_ge_le`,
  `PaperLib.Matrix.POVM.measure_abs_empiricalMean_sub_expectation_ge_le_half`,
  `PaperLib.Matrix.POVM.iidEnsemble_abs_empiricalMean_sub_expectation_ge_le_half`

## References

- A. S. Holevo, *Probabilistic and Statistical Aspects of Quantum Theory*, Edizioni della Normale
  (2011), doi:10.1007/978-88-7642-378-9.
- W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, J. Amer. Statist.
  Assoc. 58, 13–30 (1963), doi:10.1080/01621459.1963.10500830.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), doi:10.1093/acprof:oso/9780199535255.001.0001.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ComplexOrder ENNReal NNReal

namespace PaperLib.Matrix

open _root_.Matrix

private lemma sum_pmf_fintype {α : Type*} [Fintype α] (q : PMF α) : ∑ a : α, q a = 1 := by
  have h1 : q.toOuterMeasure Set.univ = 1 :=
    (q.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  have h2 : q.toOuterMeasure Set.univ = ∑ a : α, q a := by simp
  exact h2.symm.trans h1

section EnsembleAverage

variable {𝕜 d Ω : Type*} [RCLike 𝕜] [Fintype Ω]

/-- Ensemble-average operator `∑ ω, p(ω) • σ(ω)` of a finite family of matrices weighted by a
probability mass function `p : PMF Ω`. -/
def ensembleAvg (p : PMF Ω) (σ : Ω → Matrix d d 𝕜) : Matrix d d 𝕜 :=
  ∑ ω : Ω, (p ω).toReal • σ ω

/-- Definitional expansion of `PaperLib.Matrix.ensembleAvg`. -/
theorem ensembleAvg_def (p : PMF Ω) (σ : Ω → Matrix d d 𝕜) :
    ensembleAvg p σ = ∑ ω : Ω, (p ω).toReal • σ ω := by
  rfl

private lemma sum_toReal_pmf (p : PMF Ω) : ∑ ω : Ω, (p ω).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun ω _ ↦ p.apply_ne_top ω), sum_pmf_fintype p, ENNReal.toReal_one]

/-- Convex combinations of positive semidefinite matrices weighted by `p : PMF Ω` are positive
semidefinite. -/
theorem posSemidef_ensembleAvg (p : PMF Ω) {σ : Ω → Matrix d d 𝕜}
    (hσ : ∀ ω, (σ ω).PosSemidef) :
    (ensembleAvg p σ).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun ω _ ↦ (hσ ω).smul ENNReal.toReal_nonneg

/-- Convex combinations of unit-trace matrices weighted by `p : PMF Ω` have unit trace. -/
theorem trace_ensembleAvg [Fintype d] (p : PMF Ω) {σ : Ω → Matrix d d 𝕜}
    (hσ : ∀ ω, (σ ω).trace = 1) :
    (ensembleAvg p σ).trace = 1 := by
  simp only [ensembleAvg, Matrix.trace_sum, Matrix.trace_smul, hσ,
    RCLike.real_smul_eq_coe_mul, mul_one, ← RCLike.ofReal_sum, sum_toReal_pmf p, RCLike.ofReal_one]

/-- The ensemble average of density matrices weighted by `p : PMF Ω` is a density matrix. -/
theorem IsDensityMatrix.ensembleAvg [Fintype d] (p : PMF Ω) {σ : Ω → Matrix d d 𝕜}
    (hσ : ∀ ω, (σ ω).IsDensityMatrix) :
    (PaperLib.Matrix.ensembleAvg p σ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨posSemidef_ensembleAvg p (fun ω ↦ (hσ ω).posSemidef),
      trace_ensembleAvg p (fun ω ↦ (hσ ω).trace)⟩

end EnsembleAverage

namespace POVM

section EnsembleLinearity

variable {𝕜 d V Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d] [Fintype V] [Fintype Ω]

/-- Born-rule linearity: the outcome probability of `M` on `ensembleAvg p σ` equals the `p`-average
of the outcome probabilities on `σ ω`. -/
theorem prob_ensembleAvg (M : POVM d V 𝕜) (p : PMF Ω) (σ : Ω → Matrix d d 𝕜) (v : V) :
    M.prob (ensembleAvg p σ) v = ∑ ω : Ω, (p ω).toReal * M.prob (σ ω) v := by
  simp only [prob_def, ensembleAvg, Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, map_sum, RCLike.re_ofReal_mul]

/-- Expectation linearity: the expectation value of `(M, val)` in `ensembleAvg p σ` equals the
`p`-average of its expectation values in `σ ω`. -/
theorem expectation_ensembleAvg (M : POVM d V 𝕜) (val : V → ℝ) (p : PMF Ω)
    (σ : Ω → Matrix d d 𝕜) :
    M.expectation val (ensembleAvg p σ) = ∑ ω : Ω, (p ω).toReal * M.expectation val (σ ω) := by
  simp only [expectation_def, prob_ensembleAvg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

end EnsembleLinearity

section JointEnsemblePMF

variable {𝕜 d V Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d] [Fintype V] [Fintype Ω]

/-- Joint probability mass function on `(Fin n → Ω) × (Fin n → V)` of sampling `n` i.i.d. states
`σ (ω i)` with `ω i ~ p` and measuring each with `M`. -/
def iidEnsembleJointPMF (M : POVM d V 𝕜) (p : PMF Ω)
    {σ : Ω → Matrix d d 𝕜} (hσ : ∀ ω, (σ ω).IsDensityMatrix) (n : ℕ) :
    PMF ((Fin n → Ω) × (Fin n → V)) :=
  PMF.ofFintype (fun x ↦ ∏ i : Fin n, p (x.1 i) * (M.pmf (hσ (x.1 i))) (x.2 i)) (by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ ω : Fin n → Ω,
        (∑ v : Fin n → V, ∏ i : Fin n, p (ω i) * (M.pmf (hσ (ω i))) (v i)) =
        ∏ i : Fin n, p (ω i) := by
      intro ω
      rw [← Fintype.prod_sum fun (i : Fin n) (u : V) ↦ p (ω i) * (M.pmf (hσ (ω i))) u]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, sum_pmf_fintype (M.pmf (hσ (ω i))), mul_one]
    simp_rw [h1]
    rw [← Fintype.prod_sum fun (i : Fin n) (ω₀ : Ω) ↦ p ω₀]
    simp [sum_pmf_fintype p])

@[simp]
theorem iidEnsembleJointPMF_apply (M : POVM d V 𝕜) (p : PMF Ω)
    {σ : Ω → Matrix d d 𝕜} (hσ : ∀ ω, (σ ω).IsDensityMatrix) (n : ℕ)
    (x : (Fin n → Ω) × (Fin n → V)) :
    iidEnsembleJointPMF M p hσ n x =
      ∏ i : Fin n, p (x.1 i) * (M.pmf (hσ (x.1 i))) (x.2 i) := by
  rfl

/-- The outcome marginal of `iidEnsembleJointPMF` equals the `n`-fold tensor-product POVM
distribution on the ensemble-average density matrix `ensembleAvg p σ`. -/
theorem map_snd_iidEnsembleJointPMF (M : POVM d V 𝕜) (p : PMF Ω)
    {σ : Ω → Matrix d d 𝕜} (hσ : ∀ ω, (σ ω).IsDensityMatrix) (n : ℕ) :
    (iidEnsembleJointPMF M p hσ n).map Prod.snd =
      (POVM.piKronecker (fun _ : Fin n ↦ M)).pmf
        (PaperLib.Matrix.IsDensityMatrix.piKronecker
          (fun _ : Fin n ↦ IsDensityMatrix.ensembleAvg p hσ)) := by
  classical
  rw [iidEnsembleJointPMF, PMF.map_ofFintype]
  ext v
  simp only [PMF.ofFintype_apply, Finset.sum_filter, Fintype.sum_prod_type, pmf_apply]
  have hsum_ω : (∑ ω : Fin n → Ω, ∑ v' : Fin n → V,
      if v' = v then ∏ i : Fin n, p (ω i) * ENNReal.ofReal (M.prob (σ (ω i)) (v' i))
      else (0 : ℝ≥0∞)) =
      ∑ ω : Fin n → Ω, ∏ i : Fin n, p (ω i) * ENNReal.ofReal (M.prob (σ (ω i)) (v i)) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.sum_eq_single v]
    · simp
    · intro v' _ hv'
      simp [hv']
    · intro hv
      exact absurd (Finset.mem_univ v) hv
  rw [hsum_ω]
  rw [← Fintype.prod_sum fun (i : Fin n) (ω₀ : Ω) ↦
    p ω₀ * ENNReal.ofReal (M.prob (σ ω₀) (v i))]
  simp only [prob_piKronecker _ (fun _ ↦ (IsDensityMatrix.ensembleAvg p hσ).posSemidef)]
  rw [ENNReal.ofReal_prod_of_nonneg
    (fun i _ ↦ M.prob_nonneg (IsDensityMatrix.ensembleAvg p hσ).posSemidef (v i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [M.prob_ensembleAvg, ENNReal.ofReal_sum_of_nonneg
    (fun ω₀ _ ↦ mul_nonneg ENNReal.toReal_nonneg (M.prob_nonneg (hσ ω₀).posSemidef (v i)))]
  refine Finset.sum_congr rfl fun ω₀ _ ↦ ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top ω₀)]

end JointEnsemblePMF

section ProductMeasureAndHoeffding

/-- Measuring a product density matrix `Matrix.piKronecker ρ` with a multi-factor product POVM
`PaperLib.Matrix.POVM.piKronecker M` induces the product measure of the coordinate outcome
laws. -/
theorem piKronecker_pmf_toMeasure_eq_pi {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {d V : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Fintype (V i)]
    [∀ i, MeasurableSpace (V i)] [∀ i, MeasurableSingletonClass (V i)]
    (M : ∀ i, POVM (d i) (V i) 𝕜) {ρ : ∀ i, Matrix (d i) (d i) 𝕜}
    (hρ : ∀ i, (ρ i).IsDensityMatrix) :
    ((POVM.piKronecker M).pmf (PaperLib.Matrix.IsDensityMatrix.piKronecker hρ)).toMeasure =
      Measure.pi (fun i ↦ ((M i).pmf (hρ i)).toMeasure) := by
  symm
  refine Measure.pi_eq (μ := fun i ↦ ((M i).pmf (hρ i)).toMeasure) fun s _ ↦ ?_
  rw [PMF.toMeasure_apply_fintype]
  have hind : ∀ v : ∀ i, V i,
      (Set.univ.pi s).indicator
        (fun v ↦ ((POVM.piKronecker M).pmf
          (PaperLib.Matrix.IsDensityMatrix.piKronecker hρ)) v) v =
      ∏ i : ι, (s i).indicator (fun u ↦ ENNReal.ofReal ((M i).prob (ρ i) u)) (v i) := by
    intro v
    by_cases hv : v ∈ Set.univ.pi s
    · have hvi : ∀ i, v i ∈ s i := fun i ↦ hv i (Set.mem_univ i)
      simp only [Set.indicator_of_mem hv, pmf_apply,
        prob_piKronecker _ (fun i ↦ (hρ i).posSemidef)]
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (M i).prob_nonneg (hρ i).posSemidef (v i))]
      exact Finset.prod_congr rfl fun i _ ↦
        (Set.indicator_of_mem (hvi i) (fun u ↦ ENNReal.ofReal ((M i).prob (ρ i) u))).symm
    · simp only [Set.indicator_of_notMem hv]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hv
      obtain ⟨i₀, hi₀⟩ := hv
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  simp_rw [hind, ← Fintype.prod_sum fun (i : ι) (u : V i) ↦
    (s i).indicator (fun u ↦ ENNReal.ofReal ((M i).prob (ρ i) u)) u]
  refine (Finset.prod_congr rfl fun i _ ↦ ?_).symm
  rw [PMF.toMeasure_apply_fintype]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ s i <;> simp [hu, pmf_apply]

variable {𝕜 d V : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d] [Fintype V] [MeasurableSpace V]

/-- The `n`-fold i.i.d. product probability measure on `Fin n → V` induced by measuring state `ρ`
with POVM `M`. -/
def iidMeasure (M : POVM d V 𝕜) {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) (n : ℕ) :
    Measure (Fin n → V) :=
  Measure.pi (fun _ : Fin n ↦ (M.pmf hρ).toMeasure)

/-- Definitional expansion of `PaperLib.Matrix.POVM.iidMeasure`. -/
theorem iidMeasure_def (M : POVM d V 𝕜) {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) (n : ℕ) :
    iidMeasure M hρ n = Measure.pi (fun _ : Fin n ↦ (M.pmf hρ).toMeasure) := by
  rfl

/-- `iidMeasure M hρ n` is a probability measure. -/
instance instIsProbabilityMeasureIidMeasure (M : POVM d V 𝕜) {ρ : Matrix d d 𝕜}
    (hρ : ρ.IsDensityMatrix) (n : ℕ) : IsProbabilityMeasure (iidMeasure M hρ n) := by
  dsimp [iidMeasure]
  infer_instance

variable [MeasurableSingletonClass V]

/-- Measuring `ρ^{\otimes n}` with the `n`-fold tensor-product POVM `M^{\otimes n}` induces the
exact same probability measure on `Fin n → V` as `iidMeasure M hρ n`. -/
theorem piKronecker_pmf_toMeasure_eq_iidMeasure
    (M : POVM d V 𝕜) {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) (n : ℕ) :
    ((POVM.piKronecker (fun _ : Fin n ↦ M)).pmf
      (PaperLib.Matrix.IsDensityMatrix.piKronecker (fun _ : Fin n ↦ hρ))).toMeasure =
    iidMeasure M hρ n :=
  piKronecker_pmf_toMeasure_eq_pi (fun _ : Fin n ↦ M) (fun _ : Fin n ↦ hρ)

/-- The outcome marginal measure of `iidEnsembleJointPMF` on `Fin n → V` equals
`iidMeasure M (IsDensityMatrix.ensembleAvg p hσ) n`. -/
theorem toMeasure_map_snd_iidEnsembleJointPMF {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (M : POVM d V 𝕜) (p : PMF Ω) {σ : Ω → Matrix d d 𝕜} (hσ : ∀ ω, (σ ω).IsDensityMatrix)
    (n : ℕ) :
    (iidEnsembleJointPMF M p hσ n).toMeasure.map Prod.snd =
      iidMeasure M (IsDensityMatrix.ensembleAvg p hσ) n := by
  rw [PMF.toMeasure_map Prod.snd (iidEnsembleJointPMF M p hσ n) measurable_snd,
    map_snd_iidEnsembleJointPMF, piKronecker_pmf_toMeasure_eq_iidMeasure]

omit [Fintype V] in
private lemma measurable_of_finite_discrete [Finite V] {β : Type*} [MeasurableSpace β]
    (f : V → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

/-- **One-sided quantum Hoeffding inequality (upper tail)**: for `n ≥ 1` independent measurements of
state `ρ` with POVM `M` and outcome values `val : V → ℝ` bounded in `[a, b]` (`a < b`),
`ℙ((1 / n) ∑ i, val (v i) - ⟨M⟩_ρ ≥ t) ≤ exp (-2 n t^2 / (b - a)^2)`. -/
theorem measure_empiricalMean_sub_expectation_ge_le
    (M : POVM d V 𝕜) {val : V → ℝ} {a b : ℝ} (hab : a < b) (hval : ∀ v, val v ∈ Set.Icc a b)
    {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (iidMeasure M hρ n).real
        {v : Fin n → V | t ≤ (∑ i : Fin n, val (v i)) / n - M.expectation val ρ} ≤
      Real.exp (-2 * n * t ^ 2 / (b - a) ^ 2) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  let μ₀ : Measure V := (M.pmf hρ).toMeasure
  have hmean : μ₀[val] = M.expectation val ρ := by
    rw [PMF.integral_eq_sum]
    simp only [M.expectation_def, pmf_apply, smul_eq_mul, mul_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [ENNReal.toReal_ofReal (M.prob_nonneg hρ.posSemidef u)]
  let g : V → ℝ := fun u ↦ val u - M.expectation val ρ
  have hg_meas : Measurable g := measurable_of_finite_discrete g
  have hg_subG : HasSubgaussianMGF g ((‖b - a‖₊ / 2) ^ 2) μ₀ := by
    have h0 := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
      (measurable_of_finite_discrete val).aemeasurable (ae_of_all μ₀ hval)
    simpa [g, hmean] using h0
  have hX_indep : iIndepFun (fun (i : Fin n) (v : Fin n → V) ↦ g (v i)) (iidMeasure M hρ n) :=
    ProbabilityTheory.iIndepFun_pi (fun _ : Fin n ↦ hg_meas.aemeasurable)
  have hX_subG : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (fun v : Fin n → V ↦ g (v i)) ((‖b - a‖₊ / 2) ^ 2)
        (iidMeasure M hρ n) := by
    intro i _
    refine HasSubgaussianMGF.of_map (X := g) (Y := fun v : Fin n → V ↦ v i)
      (measurable_pi_apply i).aemeasurable ?_
    have hmap : (iidMeasure M hρ n).map (fun v : Fin n → V ↦ v i) = μ₀ :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ₀) i).map_eq
    rw [hmap]
    exact hg_subG
  have hset :
      {v : Fin n → V | t ≤ (∑ i : Fin n, val (v i)) / n - M.expectation val ρ} =
      {v : Fin n → V | (n : ℝ) * t ≤ ∑ i : Fin n, g (v i)} := by
    ext v
    simp only [Set.mem_ofPred_eq, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    rw [← le_div_iff₀' hn_pos, sub_div, mul_div_cancel_left₀ _ hn_pos.ne']
  rw [hset]
  have hhoeff := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hX_indep hX_subG (mul_nonneg hn_pos.le ht)
  refine hhoeff.trans_eq ?_
  congr 1
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  push_cast
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hab.le)]
  field_simp [hn_pos.ne', hba_ne]

/-- **One-sided quantum Hoeffding inequality (lower tail)**: for `n ≥ 1` independent measurements of
state `ρ` with POVM `M` and outcome values `val : V → ℝ` bounded in `[a, b]` (`a < b`),
`ℙ(⟨M⟩_ρ - (1 / n) ∑ i, val (v i) ≥ t) ≤ exp (-2 n t^2 / (b - a)^2)`. -/
theorem measure_expectation_sub_empiricalMean_ge_le
    (M : POVM d V 𝕜) {val : V → ℝ} {a b : ℝ} (hab : a < b) (hval : ∀ v, val v ∈ Set.Icc a b)
    {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (iidMeasure M hρ n).real
        {v : Fin n → V | t ≤ M.expectation val ρ - (∑ i : Fin n, val (v i)) / n} ≤
      Real.exp (-2 * n * t ^ 2 / (b - a) ^ 2) := by
  have hneg : ∀ v, (-val) v ∈ Set.Icc (-b) (-a) :=
    fun v ↦ ⟨neg_le_neg (hval v).2, neg_le_neg (hval v).1⟩
  have h := M.measure_empiricalMean_sub_expectation_ge_le (neg_lt_neg hab) hneg hρ hn ht
  have hexp : M.expectation (-val) ρ = -M.expectation val ρ := by
    simp [expectation_def, Finset.sum_neg_distrib]
  have hset :
      {v : Fin n → V | t ≤ M.expectation val ρ - (∑ i : Fin n, val (v i)) / n} =
      {v : Fin n → V | t ≤ (∑ i : Fin n, (-val) (v i)) / n - M.expectation (-val) ρ} := by
    ext v
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib, neg_div, hexp,
      sub_neg_eq_add]
    rw [sub_eq_add_neg, add_comm]
  rw [hset]
  refine h.trans_eq ?_
  congr 1
  ring

/-- **Two-sided quantum Hoeffding inequality (tight exponent)**: for `n ≥ 1` and `a < b`,
`ℙ(|(1 / n) ∑ i, val (v i) - ⟨M⟩_ρ| ≥ t) ≤ 2 * exp (-2 n t^2 / (b - a)^2)`. -/
theorem measure_abs_empiricalMean_sub_expectation_ge_le
    (M : POVM d V 𝕜) {val : V → ℝ} {a b : ℝ} (hab : a < b) (hval : ∀ v, val v ∈ Set.Icc a b)
    {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (iidMeasure M hρ n).real
        {v : Fin n → V | t ≤ |(∑ i : Fin n, val (v i)) / n - M.expectation val ρ|} ≤
      2 * Real.exp (-2 * n * t ^ 2 / (b - a) ^ 2) := by
  let S₁ : Set (Fin n → V) :=
    {v | t ≤ (∑ i : Fin n, val (v i)) / n - M.expectation val ρ}
  let S₂ : Set (Fin n → V) :=
    {v | t ≤ M.expectation val ρ - (∑ i : Fin n, val (v i)) / n}
  have hsub :
      {v : Fin n → V | t ≤ |(∑ i : Fin n, val (v i)) / n - M.expectation val ρ|} ⊆ S₁ ∪ S₂ := by
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    rcases le_abs'.mp hv with h | h
    · exact Or.inr (show t ≤ M.expectation val ρ - (∑ i : Fin n, val (v i)) / n by linarith)
    · exact Or.inl h
  calc (iidMeasure M hρ n).real
        {v : Fin n → V | t ≤ |(∑ i : Fin n, val (v i)) / n - M.expectation val ρ|}
      ≤ (iidMeasure M hρ n).real (S₁ ∪ S₂) := measureReal_mono hsub
    _ ≤ (iidMeasure M hρ n).real S₁ + (iidMeasure M hρ n).real S₂ := measureReal_union_le S₁ S₂
    _ ≤ Real.exp (-2 * n * t ^ 2 / (b - a) ^ 2) + Real.exp (-2 * n * t ^ 2 / (b - a) ^ 2) :=
        add_le_add (M.measure_empiricalMean_sub_expectation_ge_le hab hval hρ hn ht)
          (M.measure_expectation_sub_empiricalMean_ge_le hab hval hρ hn ht)
    _ = 2 * Real.exp (-2 * n * t ^ 2 / (b - a) ^ 2) := (two_mul _).symm

/-- **Two-sided quantum Hoeffding inequality (Ahlswede–Winter exponent `n t^2 / (2 (b - a)^2)`)**:
for `n ≥ 1` and `a < b`,
`ℙ(|(1 / n) ∑ i, val (v i) - ⟨M⟩_ρ| ≥ t) ≤ 2 * exp (-n t^2 / (2 * (b - a)^2))`. -/
theorem measure_abs_empiricalMean_sub_expectation_ge_le_half
    (M : POVM d V 𝕜) {val : V → ℝ} {a b : ℝ} (hab : a < b) (hval : ∀ v, val v ∈ Set.Icc a b)
    {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (iidMeasure M hρ n).real
        {v : Fin n → V | t ≤ |(∑ i : Fin n, val (v i)) / n - M.expectation val ρ|} ≤
      2 * Real.exp (-n * t ^ 2 / (2 * (b - a) ^ 2)) := by
  refine (M.measure_abs_empiricalMean_sub_expectation_ge_le hab hval hρ hn ht).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hq : 0 ≤ (n : ℝ) * t ^ 2 / (b - a) ^ 2 := by positivity
  have h1 : -2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2 = -2 * ((n : ℝ) * t ^ 2 / (b - a) ^ 2) := by
    field_simp [hba_ne]
  have h2 : -(n : ℝ) * t ^ 2 / (2 * (b - a) ^ 2) =
      -(1 / 2 : ℝ) * ((n : ℝ) * t ^ 2 / (b - a) ^ 2) := by
    field_simp [hba_ne]
  rw [h1, h2]
  nlinarith

/-- **Quantum Chernoff–Hoeffding inequality for i.i.d. random density matrices**: if `n ≥ 1` i.i.d.
random density matrices `σ (ω i)` (`ω i ~ p`) with ensemble average `ρbar = ensembleAvg p σ`
are measured independently with `M` and outcome values `val : V → ℝ` in `[a, b]` (`a < b`), then
for all `t ≥ 0`,
`ℙ(|(1 / n) ∑ i, val (v i) - ⟨M⟩_{ρbar}| ≥ t) ≤ 2 * exp (-n t^2 / (2 * (b - a)^2))`. -/
theorem iidEnsemble_abs_empiricalMean_sub_expectation_ge_le_half
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (M : POVM d V 𝕜) {val : V → ℝ} {a b : ℝ} (hab : a < b) (hval : ∀ v, val v ∈ Set.Icc a b)
    (p : PMF Ω) {σ : Ω → Matrix d d 𝕜} (hσ : ∀ ω, (σ ω).IsDensityMatrix)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    ((iidEnsembleJointPMF M p hσ n).toMeasure).real
        {x : (Fin n → Ω) × (Fin n → V) |
          t ≤ |(∑ i : Fin n, val (x.2 i)) / n - M.expectation val (ensembleAvg p σ)|} ≤
      2 * Real.exp (-n * t ^ 2 / (2 * (b - a) ^ 2)) := by
  have hmeas : MeasurableSet
      {v : Fin n → V | t ≤ |(∑ i : Fin n, val (v i)) / n - M.expectation val (ensembleAvg p σ)|} :=
    (Set.toFinite _).measurableSet
  have hmap :
      ((iidEnsembleJointPMF M p hσ n).toMeasure).real
        {x : (Fin n → Ω) × (Fin n → V) |
          t ≤ |(∑ i : Fin n, val (x.2 i)) / n - M.expectation val (ensembleAvg p σ)|} =
      (iidMeasure M (IsDensityMatrix.ensembleAvg p hσ) n).real
        {v : Fin n → V |
          t ≤ |(∑ i : Fin n, val (v i)) / n - M.expectation val (ensembleAvg p σ)|} := by
    simp only [measureReal_def]
    rw [← toMeasure_map_snd_iidEnsembleJointPMF M p hσ n, Measure.map_apply measurable_snd hmeas]
    rfl
  rw [hmap]
  exact M.measure_abs_empiricalMean_sub_expectation_ge_le_half hab hval
    (IsDensityMatrix.ensembleAvg p hσ) hn ht

end ProductMeasureAndHoeffding

end POVM

end PaperLib.Matrix
