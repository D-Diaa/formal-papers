module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Int.GCD
public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import PaperLib.Probability.BranchingProcess.MultitypeKesten

/-!
# Multitype Progeny Generating Functions, Extinction, and Common Periodicity

Structural properties of the weighted progeny distribution and complex generating functions of a
critical, irreducible, nondegenerate multitype Bienaymé–Galton–Watson (BGW) tree, proved entirely
under standard Lean axioms:

1. **Weighted progeny probabilities and complex generating functions**:
   `PaperLib.weightedProgenyProb`, `PaperLib.multitypeComplexPGF`, `PaperLib.progenyGenFun`,
   and the exact finite-tree summation formula `PaperLib.weightedProgenyProb_eq_tsum`.
2. **Left Perron eigenvector and spectral decomposition**:
   `PaperLib.exists_left_perron_vec`, `PaperLib.ker_sub_meanMatrix_complex`, and the nondegeneracy
   consequences `PaperLib.exists_length_ge_two_and_exists_nil`.
3. **Functional equation and almost-sure extinction**:
   `PaperLib.progenyGenFun_eq_pow_mul_complexPGF` and `PaperLib.hasSum_weightedProgenyProb_one`.
4. **Common positive lattice span and residue classes**:
   `PaperLib.exists_common_span_weightedProgenyProb`.

## Main declarations

- `PaperLib.weightedProgenyProb`, `PaperLib.multitypeComplexPGF`, `PaperLib.progenyGenFun`.
- `PaperLib.exists_left_perron_vec`, `PaperLib.ker_sub_meanMatrix_complex`,
  `PaperLib.exists_length_ge_two_and_exists_nil`.
- `PaperLib.progenyGenFun_eq_pow_mul_complexPGF`, `PaperLib.hasSum_weightedProgenyProb_one`.
- `PaperLib.exists_common_span_weightedProgenyProb`.

## References

- K. B. Athreya and P. E. Ney, *Branching Processes*, Grundlehren Math. Wiss. 196,
  Springer-Verlag (1972), Chapter V, Sections 2–3.
- R. Stephenson, *Local convergence of large critical multi-type Galton–Watson trees and
  applications to random maps*, J. Theor. Probab. 31 (2018), 159–205, Section 2.1, Lemma 2.1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace PaperLib

/-! ### 1. Weighted progeny probabilities and complex generating functions -/

section WeightedProgenyDefs

/-- Weighted total progeny probability
$p_i(q) = \mathbb{P}(\mathcal{T}^{(i)}\text{ finite},\, \sum_l \gamma_l N_l = q)$. -/
noncomputable def weightedProgenyProb {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) (q : ℕ) : ℝ :=
  (multitypeBGWMeasure ζ i
    {T : MultitypePlaneTree ι | T.IsFinite ∧ ∑ l : ι, γ l * T.typeCount l = q}).toReal

theorem weightedProgenyProb_def {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) (q : ℕ) :
    weightedProgenyProb ζ γ i q =
      (multitypeBGWMeasure ζ i
        {T : MultitypePlaneTree ι | T.IsFinite ∧ ∑ l : ι, γ l * T.typeCount l = q}).toReal := by
  rfl

/-- Complex multivariate offspring probability generating function
$\Phi_i(s) = \sum_{w} \zeta^{(i)}(w) \prod_{j \in \iota} s_j^{\mathrm{count}_j(w)}$.
-/
noncomputable def multitypeComplexPGF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (i : ι) (s : ι → ℂ) : ℂ :=
  ∑' w : List ι, ((ζ i w).toReal : ℂ) * ∏ j : ι, (s j) ^ (w.count j)

theorem multitypeComplexPGF_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (i : ι) (s : ι → ℂ) :
    multitypeComplexPGF ζ i s =
      ∑' w : List ι, ((ζ i w).toReal : ℂ) * ∏ j : ι, (s j) ^ (w.count j) := by
  rfl

/-- Complex weighted progeny generating function
$y_i(z) = \sum_{q = 0}^{\infty} p_i(q) z^q$. -/
noncomputable def progenyGenFun {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) (z : ℂ) : ℂ :=
  ∑' q : ℕ, (weightedProgenyProb ζ γ i q : ℂ) * z ^ q

theorem progenyGenFun_def {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) (z : ℂ) :
    progenyGenFun ζ γ i z = ∑' q : ℕ, (weightedProgenyProb ζ γ i q : ℂ) * z ^ q := by
  rfl

/-- Weighted vertex count $\sum_{l \in \iota} \gamma_l N_l(F)$ of a finite multitype tree `F`. -/
noncomputable def finiteTreeWeightCost {ι : Type*} [Fintype ι] (γ : ι → ℕ)
    (F : FiniteMultitypeTree ι) : ℕ :=
  ∑ l : ι, γ l * F.typeCount l

theorem finiteTreeWeightCost_def {ι : Type*} [Fintype ι] (γ : ι → ℕ)
    (F : FiniteMultitypeTree ι) :
    finiteTreeWeightCost γ F = ∑ l : ι, γ l * F.typeCount l := by
  rfl

@[simp]
theorem progenyGenFun_zero {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) :
    progenyGenFun ζ γ i 0 = (weightedProgenyProb ζ γ i 0 : ℂ) := by
  rw [progenyGenFun, tsum_eq_single 0]
  · simp
  · intro q hq
    simp [hq]

@[simp]
theorem finiteTreeWeightCost_zero {ι : Type*} [Fintype ι] (F : FiniteMultitypeTree ι) :
    finiteTreeWeightCost (fun _ ↦ 0) F = 0 := by
  simp [finiteTreeWeightCost]

theorem weightedProgenyProb_nonneg {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) (q : ℕ) :
    0 ≤ weightedProgenyProb ζ γ i q :=
  ENNReal.toReal_nonneg

theorem ofReal_weightedProgenyProb {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) (q : ℕ) :
    ENNReal.ofReal (weightedProgenyProb ζ γ i q) =
      multitypeBGWMeasure ζ i
        {T : MultitypePlaneTree ι | T.IsFinite ∧ ∑ l : ι, γ l * T.typeCount l = q} := by
  rw [weightedProgenyProb, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem treeWeight_le_one {ι : Type*} (ζ : ι → PMF (List ι)) (F : FiniteMultitypeTree ι) :
    treeWeight ζ F ≤ 1 := by
  rw [treeWeight_def]
  exact Finset.prod_le_one fun u _ ↦ (ζ _).coe_le_one _

theorem treeWeight_ne_top {ι : Type*} (ζ : ι → PMF (List ι)) (F : FiniteMultitypeTree ι) :
    treeWeight ζ F ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (treeWeight_le_one ζ F)

theorem weightedProgenyProb_eq_tsum {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) (q : ℕ) :
    weightedProgenyProb ζ γ i q =
      ∑' F : FiniteMultitypeTree ι,
        if F.rootType = i ∧ finiteTreeWeightCost γ F = q then (treeWeight ζ F).toReal else 0 := by
  classical
  have hset : {T : MultitypePlaneTree ι | T.IsFinite ∧ ∑ l : ι, γ l * T.typeCount l = q} =
      {T | ∃ F : FiniteMultitypeTree ι,
        F.toMultitypePlaneTree = T ∧ finiteTreeWeightCost γ F = q} := by
    ext T; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hfin, hcost⟩
      obtain ⟨F, rfl⟩ := (MultitypePlaneTree.isFinite_iff_exists_finiteMultitypeTree T).mp hfin
      exact ⟨F, rfl, by simpa [finiteTreeWeightCost] using hcost⟩
    · rintro ⟨F, rfl, hcost⟩
      exact ⟨F.isFinite_toMultitypePlaneTree, by simpa [finiteTreeWeightCost] using hcost⟩
  rw [weightedProgenyProb, hset, multitypeBGWMeasure_setOf_finite_eq_tsum]
  have hne : ∀ F : FiniteMultitypeTree ι,
      (if F.rootType = i ∧ finiteTreeWeightCost γ F = q then treeWeight ζ F else 0) ≠ ⊤ := by
    intro F; split_ifs
    · exact treeWeight_ne_top ζ F
    · exact ENNReal.zero_ne_top
  rw [ENNReal.tsum_toReal_eq hne]
  exact tsum_congr fun F ↦ by split_ifs <;> simp

theorem summable_treeWeight_rootType {ι : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (i : ι) :
    Summable fun F : {F : FiniteMultitypeTree ι // F.rootType = i} ↦
      (treeWeight ζ F.1).toReal := by
  classical
  have hle : (∑' F : {F : FiniteMultitypeTree ι // F.rootType = i}, treeWeight ζ F.1) ≤ 1 := by
    have h1 : (∑' F : FiniteMultitypeTree ι, if F.rootType = i ∧ True then treeWeight ζ F else 0) =
        multitypeBGWMeasure ζ i
          {T | ∃ F : FiniteMultitypeTree ι, F.toMultitypePlaneTree = T ∧ True} :=
      (multitypeBGWMeasure_setOf_finite_eq_tsum ζ i (fun _ ↦ True)).symm
    have h2 : (∑' F : {F : FiniteMultitypeTree ι // F.rootType = i}, treeWeight ζ F.1) =
        ∑' F : FiniteMultitypeTree ι, if F.rootType = i ∧ True then treeWeight ζ F else 0 := by
      change (∑' F : {F : FiniteMultitypeTree ι | F.rootType = i}, treeWeight ζ F.1) = _
      rw [tsum_subtype {F : FiniteMultitypeTree ι | F.rootType = i} (treeWeight ζ)]
      refine tsum_congr fun F ↦ ?_
      by_cases h : F.rootType = i <;> simp [Set.indicator, h]
    rw [h2, h1]
    exact prob_le_one
  have hne : (∑' F : {F : FiniteMultitypeTree ι // F.rootType = i}, treeWeight ζ F.1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hsum_nn : Summable fun F : {F : FiniteMultitypeTree ι // F.rootType = i} ↦
      (treeWeight ζ F.1).toNNReal := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    simpa [ENNReal.coe_toNNReal (treeWeight_ne_top ζ _)] using hne
  exact NNReal.summable_coe.mpr hsum_nn

private lemma weightedProgenyProb_eq_tsum_fiber {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) (q : ℕ) :
    weightedProgenyProb ζ γ i q =
      ∑' b : (fun F : {F : FiniteMultitypeTree ι // F.rootType = i} ↦
        finiteTreeWeightCost γ F.1) ⁻¹' {q}, (treeWeight ζ b.1.1).toReal := by
  classical
  rw [weightedProgenyProb_eq_tsum]
  have h1 : (∑' F : {F : FiniteMultitypeTree ι // F.rootType = i},
      if finiteTreeWeightCost γ F.1 = q then (treeWeight ζ F.1).toReal else 0) =
      ∑' F : FiniteMultitypeTree ι,
        if F.rootType = i ∧ finiteTreeWeightCost γ F = q then (treeWeight ζ F).toReal else 0 := by
    change (∑' F : {F : FiniteMultitypeTree ι | F.rootType = i},
      if finiteTreeWeightCost γ F.1 = q then (treeWeight ζ F.1).toReal else 0) = _
    rw [tsum_subtype {F : FiniteMultitypeTree ι | F.rootType = i}
      (fun F ↦ if finiteTreeWeightCost γ F = q then (treeWeight ζ F).toReal else 0)]
    refine tsum_congr fun F ↦ ?_
    by_cases h1 : F.rootType = i <;> by_cases h2 : finiteTreeWeightCost γ F = q <;>
      simp [Set.indicator, h1, h2]
  rw [← h1, tsum_subtype ((fun F : {F : FiniteMultitypeTree ι // F.rootType = i} ↦
    finiteTreeWeightCost γ F.1) ⁻¹' {q}) (fun F ↦ (treeWeight ζ F.1).toReal)]
  refine tsum_congr fun F ↦ ?_
  by_cases h : finiteTreeWeightCost γ F.1 = q <;> simp [Set.indicator, h]

theorem summable_weightedProgenyProb {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) :
    Summable (weightedProgenyProb ζ γ i) := by
  classical
  have hsub := summable_treeWeight_rootType ζ i
  have hfib := hsub.hasSum.tsum_fiberwise (fun F : {F : FiniteMultitypeTree ι // F.rootType = i} ↦
    finiteTreeWeightCost γ F.1)
  exact (hfib.congr_fun fun q ↦ weightedProgenyProb_eq_tsum_fiber ζ γ i q).summable

theorem tsum_weightedProgenyProb_le_one {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) :
    ∑' q : ℕ, weightedProgenyProb ζ γ i q ≤ 1 := by
  classical
  have hsub := summable_treeWeight_rootType ζ i
  have hfib := hsub.hasSum.tsum_fiberwise (fun F : {F : FiniteMultitypeTree ι // F.rootType = i} ↦
    finiteTreeWeightCost γ F.1)
  have hEq : ∑' q : ℕ, weightedProgenyProb ζ γ i q =
      ∑' F : {F : FiniteMultitypeTree ι // F.rootType = i}, (treeWeight ζ F.1).toReal := by
    rw [← hfib.tsum_eq]
    exact tsum_congr fun q ↦ weightedProgenyProb_eq_tsum_fiber ζ γ i q
  have htoReal : (∑' F : {F : FiniteMultitypeTree ι // F.rootType = i}, (treeWeight ζ F.1).toReal) =
      (∑' F : {F : FiniteMultitypeTree ι // F.rootType = i}, treeWeight ζ F.1).toReal :=
    (ENNReal.tsum_toReal_eq (f := fun F : {F : FiniteMultitypeTree ι // F.rootType = i} ↦
      treeWeight ζ F.1) (fun F ↦ treeWeight_ne_top ζ F.1)).symm
  rw [hEq, htoReal]
  have hle : (∑' F : {F : FiniteMultitypeTree ι // F.rootType = i}, treeWeight ζ F.1) ≤ 1 := by
    have h1 : (∑' F : FiniteMultitypeTree ι, if F.rootType = i ∧ True then treeWeight ζ F else 0) =
        multitypeBGWMeasure ζ i
          {T | ∃ F : FiniteMultitypeTree ι, F.toMultitypePlaneTree = T ∧ True} :=
      (multitypeBGWMeasure_setOf_finite_eq_tsum ζ i (fun _ ↦ True)).symm
    have h2 : (∑' F : {F : FiniteMultitypeTree ι // F.rootType = i}, treeWeight ζ F.1) =
        ∑' F : FiniteMultitypeTree ι, if F.rootType = i ∧ True then treeWeight ζ F else 0 := by
      change (∑' F : {F : FiniteMultitypeTree ι | F.rootType = i}, treeWeight ζ F.1) = _
      rw [tsum_subtype {F : FiniteMultitypeTree ι | F.rootType = i} (treeWeight ζ)]
      refine tsum_congr fun F ↦ ?_
      by_cases h : F.rootType = i <;> simp [Set.indicator, h]
    rw [h2, h1]; exact prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

theorem summable_progenyGenFun {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun q : ℕ ↦ (weightedProgenyProb ζ γ i q : ℂ) * z ^ q := by
  refine Summable.of_norm_bounded (summable_weightedProgenyProb ζ γ i) fun q ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weightedProgenyProb_nonneg ζ γ i q),
    norm_pow]
  exact mul_le_of_le_one_right (weightedProgenyProb_nonneg ζ γ i q)
    (pow_le_one₀ (norm_nonneg _) hz)

theorem norm_progenyGenFun_le_one {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖progenyGenFun ζ γ i z‖ ≤ 1 := by
  calc ‖progenyGenFun ζ γ i z‖
      ≤ ∑' q : ℕ, ‖(weightedProgenyProb ζ γ i q : ℂ) * z ^ q‖ :=
        norm_tsum_le_tsum_norm (summable_progenyGenFun ζ γ i hz).norm
    _ ≤ ∑' q : ℕ, weightedProgenyProb ζ γ i q := by
        refine (summable_progenyGenFun ζ γ i hz).norm.tsum_le_tsum (fun q ↦ ?_)
          (summable_weightedProgenyProb ζ γ i)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weightedProgenyProb_nonneg ζ γ i q),
          norm_pow]
        exact mul_le_of_le_one_right (weightedProgenyProb_nonneg ζ γ i q)
          (pow_le_one₀ (norm_nonneg _) hz)
    _ ≤ 1 := tsum_weightedProgenyProb_le_one ζ γ i

theorem continuousOn_progenyGenFun {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) :
    ContinuousOn (progenyGenFun ζ γ i) (Metric.closedBall 0 1) := by
  refine continuousOn_tsum (fun q ↦ (continuous_const.mul (continuous_pow q)).continuousOn)
    (summable_weightedProgenyProb ζ γ i) fun q z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weightedProgenyProb_nonneg ζ γ i q),
    norm_pow]
  exact mul_le_of_le_one_right (weightedProgenyProb_nonneg ζ γ i q) (pow_le_one₀ (norm_nonneg _) hz)

end WeightedProgenyDefs

/-! ### 2. Left Perron eigenvector, spectral decomposition, and nondegeneracy -/

section PerronSpectral

/-- Existence of a strictly positive left Perron eigenvector $l > 0$ normalized by $l^\top r = 1$
for a critical irreducible multitype offspring family $\zeta$. -/
theorem exists_left_perron_vec {ι : Type*} [Fintype ι] [DecidableEq ι] (hne : Nonempty ι)
    {ζ : ι → PMF (List ι)} (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ) :
    ∃ l : ι → ℝ, (∀ i, 0 < l i) ∧
      (l ⬝ᵥ multitypeRightPerronVec ζ = 1) ∧
      (l ᵥ* multitypeMeanMatrix ζ = l) := by
  have hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal :=
    ((isCriticalMultitype_iff ζ).mp hcrit).1
  have hρ1 : Matrix.perronRoot (multitypeMeanMatrix ζ) = 1 :=
    ((isCriticalMultitype_iff ζ).mp hcrit).2
  have hM : (multitypeMeanMatrix ζ).IsIrreducible := hirr.isIrreducible_multitypeMeanMatrix hsum
  obtain ⟨ρ, hρ, v, hv, hMv⟩ := hM.transpose.exists_mulVec_eq_smul
  have hρ_eq : ρ = 1 := by
    have h1 := Matrix.perronRoot_eq_of_isIrreducible_mulVec hM.transpose hρ.le hv hMv
    rw [Matrix.perronRoot_transpose, hρ1] at h1
    exact h1.symm
  subst hρ_eq
  rw [one_smul, Matrix.mulVec_transpose] at hMv
  have hr : ∀ i, 0 < multitypeRightPerronVec ζ i :=
    multitypeRightPerronVec_pos_of_isCritical hcrit hirr
  set S : ℝ := v ⬝ᵥ multitypeRightPerronVec ζ
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (hr i)) Finset.univ_nonempty
  refine ⟨S⁻¹ • v, fun i ↦ mul_pos (inv_pos.mpr hS_pos) (hv i), ?_, ?_⟩
  · rw [smul_dotProduct, smul_eq_mul]
    exact inv_mul_cancel₀ hS_pos.ne'
  · rw [Matrix.smul_vecMul, hMv]

/-- Over $\mathbb{C}$, the fixed-point subspace $\ker_{\mathbb{C}}(I - M)$ of a critical
irreducible mean matrix $M$ is one-dimensional and spanned by `multitypeRightPerronVec ζ`. -/
theorem ker_sub_meanMatrix_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ι → PMF (List ι)} (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    {v : ι → ℂ} (hv : ∀ i, ∑ j : ι, ((multitypeMeanMatrix ζ i j : ℝ) : ℂ) * v j = v i) :
    ∃ c : ℂ, ∀ i, v i = c * (multitypeRightPerronVec ζ i : ℂ) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨0, fun i ↦ isEmptyElim i⟩
  | inr hne =>
    obtain ⟨i₀⟩ := hne
    have hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal :=
      ((isCriticalMultitype_iff ζ).mp hcrit).1
    have hM_irr : (multitypeMeanMatrix ζ).IsIrreducible :=
      hirr.isIrreducible_multitypeMeanMatrix hsum
    have hM_nn : ∀ i j, 0 ≤ multitypeMeanMatrix ζ i j := fun i j ↦ by
      rw [multitypeMeanMatrix_apply]
      exact tsum_nonneg fun w ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    obtain ⟨l, hl_pos, _, hlM⟩ := exists_left_perron_vec ⟨i₀⟩ hcrit hirr
    set u : ι → ℝ := fun i ↦ ‖v i‖
    have hu_le : ∀ i, u i ≤ (multitypeMeanMatrix ζ *ᵥ u) i := fun i ↦ by
      dsimp only [u]
      rw [← hv i]
      calc ‖∑ j : ι, ((multitypeMeanMatrix ζ i j : ℝ) : ℂ) * v j‖
          ≤ ∑ j : ι, ‖((multitypeMeanMatrix ζ i j : ℝ) : ℂ) * v j‖ := norm_sum_le _ _
        _ = (multitypeMeanMatrix ζ *ᵥ u) i := by
            simp only [Matrix.mulVec, dotProduct, u, norm_mul, Complex.norm_real]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [Real.norm_of_nonneg (hM_nn i j)]
    have hsum_eq : ∑ i : ι, l i * (multitypeMeanMatrix ζ *ᵥ u) i = ∑ i : ι, l i * u i := by
      have h1 : l ⬝ᵥ (multitypeMeanMatrix ζ *ᵥ u) = (l ᵥ* multitypeMeanMatrix ζ) ⬝ᵥ u :=
        Matrix.dotProduct_mulVec l (multitypeMeanMatrix ζ) u
      rw [hlM] at h1
      exact h1
    have hu_eq : multitypeMeanMatrix ζ *ᵥ u = u := by
      ext i
      by_contra hne_i
      have hlt_i : u i < (multitypeMeanMatrix ζ *ᵥ u) i := lt_of_le_of_ne (hu_le i) (Ne.symm hne_i)
      have hstrict : ∑ k : ι, l k * u k < ∑ k : ι, l k * (multitypeMeanMatrix ζ *ᵥ u) k :=
        Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hu_le k) (hl_pos k).le)
          ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt_i (hl_pos i)⟩
      linarith
    by_cases hv0 : v = 0
    · exact ⟨0, fun i ↦ by simp [hv0]⟩
    · have hu_ne0 : u ≠ 0 := by
        intro h; apply hv0; ext i
        exact norm_eq_zero.mp (congrFun h i)
      obtain ⟨j₀, hj₀_pos⟩ : ∃ j₀, 0 < u j₀ := by
        by_contra hall; push Not at hall
        apply hu_ne0; ext i
        exact le_antisymm (hall i) (norm_nonneg _)
      have hu_pos : ∀ i, 0 < u i := fun i ↦ by
        obtain ⟨p, hp, hpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hM_nn).mp hM_irr i j₀
        have hpow_eq : (multitypeMeanMatrix ζ ^ p) *ᵥ u = u := by
          clear hpos hp
          induction p with
          | zero => simp
          | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hu_eq, ih]
        rw [← congrFun hpow_eq i, Matrix.mulVec, dotProduct]
        have hpow_nn : ∀ a b, 0 ≤ (multitypeMeanMatrix ζ ^ p) a b := by
          clear hpos hp hpow_eq
          induction p with
          | zero => intro a b; simp [Matrix.one_apply]; split_ifs <;> norm_num
          | succ n ih =>
            intro a b; rw [pow_succ, Matrix.mul_apply]
            exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih a k) (hM_nn k b)
        exact lt_of_lt_of_le (mul_pos hpos hj₀_pos)
          (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hpow_nn i k) (norm_nonneg _))
            (Finset.mem_univ j₀))
      obtain ⟨a, ha_pos, hu_smul⟩ := eq_smul_multitypeRightPerronVec_of_pos hirr hsum hu_pos
        (by simpa using hu_eq : multitypeMeanMatrix ζ *ᵥ u = (1 : ℝ) • u)
      set r := multitypeRightPerronVec ζ
      have hr_pos : ∀ i, 0 < r i := multitypeRightPerronVec_pos_of_isCritical hcrit hirr
      set z : ι → ℂ := fun i ↦ v i / (r i : ℂ)
      have hz_norm : ∀ i, ‖z i‖ = a := fun i ↦ by
        simp only [z, norm_div, Complex.norm_real, Real.norm_of_nonneg (hr_pos i).le]
        have h1 : ‖v i‖ = a * r i := congrFun hu_smul i
        rw [h1, mul_div_cancel_right₀ a (hr_pos i).ne']
      have hz_avg : ∀ i,
          ∑ j : ι, ((multitypeMeanMatrix ζ i j * r j / r i : ℝ) : ℂ) * z j = z i := by
        intro i
        have h1 : ∑ j : ι, ((multitypeMeanMatrix ζ i j * r j / r i : ℝ) : ℂ) * z j =
            (∑ j : ι, ((multitypeMeanMatrix ζ i j : ℝ) : ℂ) * v j) / (r i : ℂ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hrj : (r j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos j).ne'
          simp only [z, Complex.ofReal_div, Complex.ofReal_mul]
          field_simp [hrj]
        rw [h1, hv i]
      have hstep : ∀ i j, 0 < multitypeMeanMatrix ζ i j → z j = z i := by
        intro i j hMij
        have hsum_p : ∑ k : ι, multitypeMeanMatrix ζ i k * r k / r i = 1 := by
          rw [← Finset.sum_div]
          have hMr := congrFun (multitypeMeanMatrix_mulVec_multitypeRightPerronVec_of_isCritical
            hcrit hirr) i
          simpa [Matrix.mulVec, dotProduct, r] using div_eq_one_iff_eq (hr_pos i).ne' |>.mpr hMr
        have hre_le : ∀ k : ι, (starRingEnd ℂ (z i) * z k).re ≤ a ^ 2 := fun k ↦ by
          calc (starRingEnd ℂ (z i) * z k).re
              ≤ ‖starRingEnd ℂ (z i) * z k‖ := Complex.re_le_norm _
            _ = a ^ 2 := by rw [norm_mul, Complex.norm_conj, hz_norm i, hz_norm k, sq]
        have hre_sum : ∑ k : ι, (multitypeMeanMatrix ζ i k * r k / r i) *
            (starRingEnd ℂ (z i) * z k).re = a ^ 2 := by
          have hmul : starRingEnd ℂ (z i) * z i =
              ∑ k : ι, ((multitypeMeanMatrix ζ i k * r k / r i : ℝ) : ℂ) *
                (starRingEnd ℂ (z i) * z k) := by
            conv_lhs => enter [2]; rw [← hz_avg i]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          have hre := congrArg Complex.re hmul
          rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, hz_norm i] at hre
          rw [hre, Complex.re_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.re_ofReal_mul]
        have hre_eq : (starRingEnd ℂ (z i) * z j).re = a ^ 2 := by
          by_contra hne_re
          have hlt : (starRingEnd ℂ (z i) * z j).re < a ^ 2 := lt_of_le_of_ne (hre_le j) hne_re
          have hp_pos : 0 < multitypeMeanMatrix ζ i j * r j / r i :=
            div_pos (mul_pos hMij (hr_pos j)) (hr_pos i)
          have hstrict : ∑ k : ι, (multitypeMeanMatrix ζ i k * r k / r i) *
              (starRingEnd ℂ (z i) * z k).re <
              ∑ k : ι, (multitypeMeanMatrix ζ i k * r k / r i) * a ^ 2 :=
            Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hre_le k)
              (div_nonneg (mul_nonneg (hM_nn i k) (hr_pos k).le) (hr_pos i).le))
              ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hlt hp_pos⟩
          rw [← Finset.sum_mul, hsum_p, one_mul] at hstrict
          linarith
        have hnorm_sq : ‖z j - z i‖ ^ 2 = 0 := by
          have h1 : ‖z j - z i‖ ^ 2 =
              ‖z j‖ ^ 2 + ‖z i‖ ^ 2 - 2 * (starRingEnd ℂ (z i) * z j).re := by
            rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
            simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
              Complex.conj_re, Complex.conj_im]
            ring
          rw [h1, hz_norm j, hz_norm i, hre_eq]; ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
      have hz_const : ∀ j, z j = z i₀ := fun j ↦ by
        obtain ⟨p, -⟩ := hM_irr.connected i₀ j
        clear hM_irr
        induction p with
        | nil => rfl
        | cons _ e ih => exact (hstep _ _ e.down).trans ih
      refine ⟨z i₀, fun i ↦ ?_⟩
      have h1 : v i / (r i : ℂ) = z i₀ := hz_const i
      have hri : (r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos i).ne'
      exact (div_eq_iff hri).mp h1

/-- Nondegeneracy together with criticality and irreducibility guarantees both a branching word
of length at least $2$ and a leaf (empty offspring word) with positive probability. -/
theorem exists_length_ge_two_and_exists_nil {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ι → PMF (List ι)} (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ) :
    (∃ i : ι, ∃ w : List ι, 2 ≤ w.length ∧ ζ i w ≠ 0) ∧ (∃ i : ι, ζ i [] ≠ 0) := by
  obtain ⟨i_nd, w_nd, hlen_nd, hw_nd⟩ := (isNondegenerateMultitype_iff ζ).mp hnondeg
  have hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal :=
    ((isCriticalMultitype_iff ζ).mp hcrit).1
  obtain ⟨l, hl_pos, _, hlM⟩ := exists_left_perron_vec ⟨i_nd⟩ hcrit hirr
  have hcount_sum (w : List ι) : ∑ j : ι, (w.count j : ℝ) = (w.length : ℝ) := by
    induction w with
    | nil => simp
    | cons a rest ih =>
      simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Finset.sum_add_distrib, ih,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 : ∑ j : ι, ((if a = j then 1 else 0 : ℕ) : ℝ) = 1 := by
        trans ∑ j : ι, if j = a then (1 : ℝ) else 0
        · exact Finset.sum_congr rfl fun j _ ↦ by
            by_cases h : j = a
            · subst h; simp
            · simp [h, Ne.symm h]
        · simp
      rw [h1]
  have hrow_sum (i : ι) : ∑ j : ι, multitypeMeanMatrix ζ i j =
      ∑' w : List ι, (w.length : ℝ) * (ζ i w).toReal := by
    have h1 := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) ↦ (hsum i j).hasSum
    have hfun : (fun w : List ι ↦ ∑ j : ι, (w.count j : ℝ) * (ζ i w).toReal) =
        fun w : List ι ↦ (w.length : ℝ) * (ζ i w).toReal := funext fun w ↦ by
      rw [← Finset.sum_mul, hcount_sum w]
    rw [hfun] at h1
    simp_rw [multitypeMeanMatrix_apply]
    exact h1.tsum_eq.symm
  have hsum_len (i : ι) : Summable fun w : List ι ↦ (w.length : ℝ) * (ζ i w).toReal := by
    have h1 := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) ↦ (hsum i j).hasSum
    refine (h1.congr_fun fun w ↦ ?_).summable
    rw [← Finset.sum_mul, hcount_sum w]
  have hsum_pmf (i : ι) : HasSum (fun w : List ι ↦ (ζ i w).toReal) 1 := by
    have h1 : HasSum (fun w ↦ ((ζ i w).toNNReal : ℝ≥0∞)) ((1 : ℝ≥0) : ℝ≥0∞) := by
      simpa [ENNReal.coe_toNNReal ((ζ i).apply_ne_top _)] using (ζ i).hasSum_coe_one
    exact NNReal.hasSum_coe.mpr (ENNReal.hasSum_coe.mp h1)
  have hl_row : ∑ i : ι, l i * (∑ j : ι, multitypeMeanMatrix ζ i j) = ∑ i : ι, l i := by
    calc ∑ i : ι, l i * (∑ j : ι, multitypeMeanMatrix ζ i j)
        = ∑ j : ι, (l ᵥ* multitypeMeanMatrix ζ) j := by
          simp_rw [Finset.mul_sum, Matrix.vecMul, dotProduct]
          exact Finset.sum_comm
      _ = ∑ j : ι, l j := by rw [hlM]
  constructor
  · by_contra hno2; push Not at hno2
    have hlen_le (i : ι) (w : List ι) : (w.length : ℝ) * (ζ i w).toReal ≤ (ζ i w).toReal := by
      by_cases hw0 : ζ i w = 0
      · simp [hw0]
      · have hlt2 : w.length < 2 := by
          by_contra hge; exact hw0 (hno2 i w (Nat.le_of_not_lt hge))
        have hle1 : (w.length : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hlt2
        exact mul_le_of_le_one_left ENNReal.toReal_nonneg hle1
    have hrow_le (i : ι) : ∑ j : ι, multitypeMeanMatrix ζ i j ≤ 1 := by
      rw [hrow_sum i, ← (hsum_pmf i).tsum_eq]
      exact (hsum_len i).tsum_le_tsum (hlen_le i) (hsum_pmf i).summable
    have hw_nd_nil : w_nd.length = 0 := by
      have hlt2 : w_nd.length < 2 := by
        by_contra hge; exact hw_nd (hno2 i_nd w_nd (Nat.le_of_not_lt hge))
      omega
    have hrow_lt : ∑ j : ι, multitypeMeanMatrix ζ i_nd j < 1 := by
      rw [hrow_sum i_nd, ← (hsum_pmf i_nd).tsum_eq]
      refine (hsum_len i_nd).tsum_lt_tsum (i := w_nd) (hlen_le i_nd) ?_ (hsum_pmf i_nd).summable
      rw [hw_nd_nil]; simp only [Nat.cast_zero, zero_mul]
      exact ENNReal.toReal_pos hw_nd ((ζ i_nd).apply_ne_top w_nd)
    have hstrict : ∑ i : ι, l i * (∑ j : ι, multitypeMeanMatrix ζ i j) < ∑ i : ι, l i * 1 :=
      Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hrow_le i) (hl_pos i).le)
        ⟨i_nd, Finset.mem_univ i_nd, mul_lt_mul_of_pos_left hrow_lt (hl_pos i_nd)⟩
    simp only [mul_one] at hstrict
    linarith
  · by_contra hno0; push Not at hno0
    have hlen_ge (i : ι) (w : List ι) : (ζ i w).toReal ≤ (w.length : ℝ) * (ζ i w).toReal := by
      by_cases hw0 : ζ i w = 0
      · simp [hw0]
      · have hne0 : w.length ≠ 0 := fun h ↦ hw0 (by rw [List.length_eq_zero_iff.mp h]; exact hno0 i)
        have hge1 : (1 : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne0
        exact le_mul_of_one_le_left ENNReal.toReal_nonneg hge1
    have hrow_ge (i : ι) : 1 ≤ ∑ j : ι, multitypeMeanMatrix ζ i j := by
      rw [hrow_sum i, ← (hsum_pmf i).tsum_eq]
      exact (hsum_pmf i).summable.tsum_le_tsum (hlen_ge i) (hsum_len i)
    have hw_nd_ge2 : 2 ≤ w_nd.length := by
      have hne0 : w_nd.length ≠ 0 :=
        fun h ↦ hw_nd (by rw [List.length_eq_zero_iff.mp h]; exact hno0 i_nd)
      omega
    have hrow_gt : 1 < ∑ j : ι, multitypeMeanMatrix ζ i_nd j := by
      rw [hrow_sum i_nd, ← (hsum_pmf i_nd).tsum_eq]
      refine (hsum_pmf i_nd).summable.tsum_lt_tsum (i := w_nd) (hlen_ge i_nd) ?_ (hsum_len i_nd)
      have hpos : 0 < (ζ i_nd w_nd).toReal :=
        ENNReal.toReal_pos hw_nd ((ζ i_nd).apply_ne_top w_nd)
      have hgt1 : (1 : ℝ) < (w_nd.length : ℝ) := by exact_mod_cast (by omega : 1 < w_nd.length)
      nlinarith
    have hstrict : ∑ i : ι, l i * 1 < ∑ i : ι, l i * (∑ j : ι, multitypeMeanMatrix ζ i j) :=
      Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hrow_ge i) (hl_pos i).le)
        ⟨i_nd, Finset.mem_univ i_nd, mul_lt_mul_of_pos_left hrow_gt (hl_pos i_nd)⟩
    simp only [mul_one] at hstrict
    linarith

end PerronSpectral

/-! ### 3. Functional equation and almost-sure extinction -/

section FunctionalEquationAndExtinction

private def rootSubtree {ι : Type*} (F : FiniteMultitypeTree ι) (k : Fin (F.outdegree [])) :
    FiniteMultitypeTree ι where
  vertices := (F.vertices.filter fun v ↦ v.head? = some k.1).image List.tail
  nil_mem := Finset.mem_image.mpr
    ⟨[k.1], Finset.mem_filter.mpr ⟨(F.singleton_mem_vertices_iff k.1).mpr k.2, rfl⟩, rfl⟩
  prefix_mem {u v} huv hv := by
    rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨hwV, hwh⟩
    cases w with
    | nil => simp at hwh
    | cons m w' =>
      simp only [List.head?_cons, Option.some.injEq] at hwh; subst hwh
      simp only [List.tail_cons] at huv
      refine Finset.mem_image.mpr ⟨k.1 :: u, Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
      rcases huv with ⟨z, rfl⟩
      exact F.prefix_mem ⟨z, by simp⟩ hwV
  exists_outdegree u hu := by
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨hwV, hwh⟩
    cases w with
    | nil => simp at hwh
    | cons m w' =>
      simp only [List.head?_cons, Option.some.injEq] at hwh; subst hwh
      simp only [List.tail_cons]
      refine ⟨F.outdegree (k.1 :: w'), fun m ↦ ?_⟩
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨hvV, hvh⟩, hvtail⟩
        cases v with
        | nil => simp at hvh
        | cons c v' =>
          simp only [List.head?_cons, Option.some.injEq] at hvh; subst hvh
          simp only [List.tail_cons] at hvtail; subst hvtail
          exact (F.snoc_mem_vertices_iff (k.1 :: w') m).mp (by simpa using hvV)
      · intro hm
        exact ⟨k.1 :: (w' ++ [m]),
          ⟨(F.snoc_mem_vertices_iff (k.1 :: w') m).mpr hm, rfl⟩, rfl⟩
  label u := F.label (k.1 :: u)
  label_isSome_iff u := by
    rw [F.label_isSome_iff (k.1 :: u)]
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · intro h; exact ⟨k.1 :: u, ⟨h, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨hwV, hwh⟩, rfl⟩
      cases w with
      | nil => simp at hwh
      | cons m w' =>
        simp only [List.head?_cons, Option.some.injEq] at hwh; subst hwh
        exact hwV

private lemma rootType_rootSubtree {ι : Type*} (F : FiniteMultitypeTree ι)
    (k : Fin (F.outdegree [])) :
    (rootSubtree F k).rootType = (F.childrenTypes [])[k.1]'(by simp [k.2]) := by
  have h1 : (rootSubtree F k).label [] = some (rootSubtree F k).rootType :=
    (rootSubtree F k).label_nil
  have h2 : (F.childrenTypes [])[k.1]? = F.label [k.1] := by
    simpa using F.getElem?_childrenTypes [] k.1
  rw [List.getElem?_eq_getElem (by simp [k.2])] at h2
  change F.label [k.1] = some (rootSubtree F k).rootType at h1
  rw [h1] at h2
  exact (Option.some.inj h2).symm

private def rootSubtreeList {ι : Type*} (F : FiniteMultitypeTree ι) :
    List (FiniteMultitypeTree ι) :=
  List.ofFn (rootSubtree F)

private lemma map_rootType_rootSubtreeList {ι : Type*} (F : FiniteMultitypeTree ι) :
    (rootSubtreeList F).map FiniteMultitypeTree.rootType = F.childrenTypes [] := by
  refine List.ext_getElem (by simp [rootSubtreeList]) fun k hk₁ hk₂ ↦ ?_
  simp only [rootSubtreeList, List.getElem_map, List.getElem_ofFn]
  have hk' : k < F.outdegree [] := by simpa [rootSubtreeList] using hk₁
  exact rootType_rootSubtree F ⟨k, hk'⟩

private lemma ofRootChildren_rootSubtreeList {ι : Type*} (F : FiniteMultitypeTree ι) :
    FiniteMultitypeTree.ofRootChildren F.rootType (rootSubtreeList F) = F := by
  apply FiniteMultitypeTree.ext; intro u
  cases u with
  | nil => simp
  | cons k rest =>
    rw [FiniteMultitypeTree.label_ofRootChildren_cons]
    by_cases hk : k < F.outdegree []
    · have hk' : k < (rootSubtreeList F).length := by simpa [rootSubtreeList] using hk
      rw [List.getElem?_eq_getElem hk']
      simp [rootSubtreeList, rootSubtree]
    · have hk' : (rootSubtreeList F).length ≤ k := by
        simpa [rootSubtreeList] using Nat.le_of_not_lt hk
      rw [List.getElem?_eq_none hk', Option.bind_none, eq_comm, F.label_eq_none_iff]
      intro hm
      have h1 : [k] ∈ F.vertices := F.prefix_mem ⟨rest, rfl⟩ hm
      exact hk ((F.singleton_mem_vertices_iff k).mp h1)

private def rootDecompEquiv {ι : Type*} (i : ι) :
    {F : FiniteMultitypeTree ι // F.rootType = i} ≃
      Σ w : List ι, {L : List (FiniteMultitypeTree ι) //
        L.map FiniteMultitypeTree.rootType = w} where
  toFun F := ⟨F.1.childrenTypes [], ⟨rootSubtreeList F.1, map_rootType_rootSubtreeList F.1⟩⟩
  invFun p := ⟨FiniteMultitypeTree.ofRootChildren i p.2.1,
    FiniteMultitypeTree.rootType_ofRootChildren i p.2.1⟩
  left_inv F := by
    apply Subtype.ext
    simpa [F.2] using ofRootChildren_rootSubtreeList F.1
  right_inv p := by
    rcases p with ⟨w, ⟨L, hL⟩⟩
    have hL_eq : rootSubtreeList (FiniteMultitypeTree.ofRootChildren i L) = L := by
      have hlen : (rootSubtreeList (FiniteMultitypeTree.ofRootChildren i L)).length = L.length := by
        simp [rootSubtreeList]
      refine List.ext_getElem hlen fun k hk₁ hk₂ ↦ ?_
      apply FiniteMultitypeTree.ext; intro u
      simp only [rootSubtreeList, List.getElem_ofFn, rootSubtree,
        FiniteMultitypeTree.label_ofRootChildren_cons, List.getElem?_eq_getElem hk₂,
        Option.bind_some]
    have hw : (FiniteMultitypeTree.ofRootChildren i L).childrenTypes [] = w := by
      rw [FiniteMultitypeTree.childrenTypes_ofRootChildren_nil, hL]
    refine Sigma.ext hw ?_
    subst hL
    have h_heq : ∀ {w₁ w₂ : List ι} (_ : w₁ = w₂)
        (x₁ : {M : List (FiniteMultitypeTree ι) // M.map FiniteMultitypeTree.rootType = w₁})
        (x₂ : {M : List (FiniteMultitypeTree ι) // M.map FiniteMultitypeTree.rootType = w₂}),
        x₁.1 = x₂.1 → x₁ ≍ x₂ := by
      rintro _ _ rfl ⟨_, _⟩ ⟨_, _⟩ h; exact heq_of_eq (Subtype.ext h)
    exact h_heq hw _ _ hL_eq

private lemma finiteTreeWeightCost_ofRootChildren {ι : Type*} [Fintype ι]
    (γ : ι → ℕ) (i : ι) (L : List (FiniteMultitypeTree ι)) :
    finiteTreeWeightCost γ (FiniteMultitypeTree.ofRootChildren i L) =
      γ i + (L.map (finiteTreeWeightCost γ)).sum := by
  classical
  simp only [finiteTreeWeightCost, FiniteMultitypeTree.typeCount_ofRootChildren, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · trans ∑ l : ι, if i = l then γ l else 0
    · exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
    · simp
  · induction L with
    | nil => simp
    | cons S rest ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
      rfl

private lemma prod_list_map_eq_prod_pow_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : List ι) (s : ι → ℂ) :
    (w.map s).prod = ∏ j : ι, (s j) ^ (w.count j) := by
  induction w with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.count_cons, beq_iff_eq]
    have hsplit : ∏ j : ι, s j ^ (rest.count j + if a = j then 1 else 0) =
        (∏ j : ι, s j ^ rest.count j) * ∏ j : ι, s j ^ (if a = j then 1 else 0) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ pow_add _ _ _
    rw [hsplit, mul_comm (s a)]
    congr 1
    have h1 : ∏ j : ι, s j ^ (if a = j then 1 else 0) = ∏ j : ι, if j = a then s j else 1 :=
      Finset.prod_congr rfl fun j _ ↦ by
        by_cases h : j = a
        · subst h; simp
        · simp [h, Ne.symm h]
    rw [h1, Finset.prod_ite_eq']
    simp

private lemma progenyGenFun_eq_tsum_trees {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    progenyGenFun ζ γ i z =
      ∑' F : {F : FiniteMultitypeTree ι // F.rootType = i},
        ((treeWeight ζ F.1).toReal : ℂ) * z ^ (finiteTreeWeightCost γ F.1) := by
  classical
  have hsum_F : Summable fun F : {F : FiniteMultitypeTree ι // F.rootType = i} ↦
      ((treeWeight ζ F.1).toReal : ℂ) * z ^ (finiteTreeWeightCost γ F.1) := by
    refine Summable.of_norm_bounded (summable_treeWeight_rootType ζ i) fun F ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_pow]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ (norm_nonneg _) hz)
  have hfib := hsum_F.hasSum.tsum_fiberwise (fun F : {F : FiniteMultitypeTree ι // F.rootType = i} ↦
    finiteTreeWeightCost γ F.1)
  rw [← hfib.tsum_eq, progenyGenFun]
  refine tsum_congr fun q ↦ ?_
  have hconst : (fun F : (fun F : {F : FiniteMultitypeTree ι // F.rootType = i} ↦
      finiteTreeWeightCost γ F.1) ⁻¹' {q} ↦
      ((treeWeight ζ F.1.1).toReal : ℂ) * z ^ (finiteTreeWeightCost γ F.1.1)) =
      fun F ↦ ((treeWeight ζ F.1.1).toReal : ℂ) * z ^ q := funext fun F ↦ by
    have hq : finiteTreeWeightCost γ F.1.1 = q := F.2
    rw [hq]
  rw [hconst, tsum_mul_right, weightedProgenyProb_eq_tsum_fiber, Complex.ofReal_tsum]

private lemma tsum_list_trees_eq_prod {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) (w : List ι) :
    (∑' L : {L : List (FiniteMultitypeTree ι) // L.map FiniteMultitypeTree.rootType = w},
        (L.1.map fun S ↦ ((treeWeight ζ S).toReal : ℂ) * z ^ (finiteTreeWeightCost γ S)).prod) =
      (w.map fun j ↦ progenyGenFun ζ γ j z).prod ∧
    Summable (fun L : {L : List (FiniteMultitypeTree ι) //
        L.map FiniteMultitypeTree.rootType = w} ↦
        ‖(L.1.map fun S ↦ ((treeWeight ζ S).toReal : ℂ) *
          z ^ (finiteTreeWeightCost γ S)).prod‖) := by
  classical
  induction w with
  | nil =>
    have hsub : ∀ L : {L : List (FiniteMultitypeTree ι) //
        L.map FiniteMultitypeTree.rootType = []}, L = ⟨[], rfl⟩ :=
      fun ⟨L, hL⟩ ↦ Subtype.ext (List.map_eq_nil_iff.mp hL)
    constructor
    · rw [tsum_eq_single ⟨[], rfl⟩ (fun L hL ↦ (hL (hsub L)).elim)]
      simp
    · exact summable_of_ne_finset_zero (s := {⟨[], rfl⟩})
        fun L hL ↦ (hL (Finset.mem_singleton.mpr (hsub L))).elim
  | cons a rest ih =>
    let e : {T : FiniteMultitypeTree ι // T.rootType = a} ×
        {L : List (FiniteMultitypeTree ι) // L.map FiniteMultitypeTree.rootType = rest} ≃
        {L : List (FiniteMultitypeTree ι) // L.map FiniteMultitypeTree.rootType = a :: rest} :=
      { toFun := fun ⟨T, L⟩ ↦ ⟨T.1 :: L.1, by simp [T.2, L.2]⟩
        invFun := fun ⟨L, hL⟩ ↦ by
          cases L with
          | nil => simp at hL
          | cons T restL =>
            simp only [List.map_cons, List.cons.injEq] at hL
            exact ⟨⟨T, hL.1⟩, ⟨restL, hL.2⟩⟩
        left_inv := fun ⟨⟨T, hT⟩, ⟨L, hL⟩⟩ ↦ rfl
        right_inv := fun ⟨L, hL⟩ ↦ by
          cases L with
          | nil => simp at hL
          | cons T restL => rfl }
    have hsum_a : Summable fun T : {T : FiniteMultitypeTree ι // T.rootType = a} ↦
        ‖((treeWeight ζ T.1).toReal : ℂ) * z ^ (finiteTreeWeightCost γ T.1)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun T ↦ ?_)
        (summable_treeWeight_rootType ζ a)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_pow]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ (norm_nonneg _) hz)
    have hprod_norm : Summable fun p : {T : FiniteMultitypeTree ι // T.rootType = a} ×
        {L : List (FiniteMultitypeTree ι) // L.map FiniteMultitypeTree.rootType = rest} ↦
        ‖((treeWeight ζ p.1.1).toReal : ℂ) * z ^ (finiteTreeWeightCost γ p.1.1)‖ *
        ‖(p.2.1.map fun S ↦ ((treeWeight ζ S).toReal : ℂ) * z ^ (finiteTreeWeightCost γ S)).prod‖ :=
      hsum_a.mul_of_nonneg ih.2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hsum_new : Summable fun L : {L : List (FiniteMultitypeTree ι) //
        L.map FiniteMultitypeTree.rootType = a :: rest} ↦
        ‖(L.1.map fun S ↦ ((treeWeight ζ S).toReal : ℂ) *
          z ^ (finiteTreeWeightCost γ S)).prod‖ := by
      rw [← e.summable_iff]
      refine hprod_norm.congr fun p ↦ ?_
      simp only [Function.comp_apply, e, Equiv.coe_fn_mk, List.map_cons, List.prod_cons, norm_mul]
    refine ⟨?_, hsum_new⟩
    rw [← e.tsum_eq]
    have hterm : ∀ p : {T : FiniteMultitypeTree ι // T.rootType = a} ×
        {L : List (FiniteMultitypeTree ι) // L.map FiniteMultitypeTree.rootType = rest},
        ((e p).1.map fun S ↦ ((treeWeight ζ S).toReal : ℂ) *
          z ^ (finiteTreeWeightCost γ S)).prod =
        (((treeWeight ζ p.1.1).toReal : ℂ) * z ^ (finiteTreeWeightCost γ p.1.1)) *
        (p.2.1.map fun S ↦ ((treeWeight ζ S).toReal : ℂ) *
          z ^ (finiteTreeWeightCost γ S)).prod := fun _ ↦ rfl
    simp_rw [hterm]
    rw [tsum_mul_tsum_of_summable_norm hsum_a ih.2 |>.symm, ← progenyGenFun_eq_tsum_trees ζ γ a hz,
      ih.1, List.map_cons, List.prod_cons]

/-- Fundamental functional equation of the multitype weighted progeny generating function on the
closed unit disc $\|z\| \le 1$:
$y_i(z) = z^{\gamma_i} \Phi_i(y(z))$. -/
theorem progenyGenFun_eq_pow_mul_complexPGF {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    progenyGenFun ζ γ i z =
      z ^ (γ i) * multitypeComplexPGF ζ i (fun j ↦ progenyGenFun ζ γ j z) := by
  rw [progenyGenFun_eq_tsum_trees ζ γ i hz, ← (rootDecompEquiv i).symm.tsum_eq]
  have hsum_F : Summable fun F : {F : FiniteMultitypeTree ι // F.rootType = i} ↦
      ((treeWeight ζ F.1).toReal : ℂ) * z ^ (finiteTreeWeightCost γ F.1) := by
    refine Summable.of_norm_bounded (summable_treeWeight_rootType ζ i) fun F ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_pow]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ (norm_nonneg _) hz)
  have hsum_sig : Summable fun p : Σ w : List ι,
      {L : List (FiniteMultitypeTree ι) // L.map FiniteMultitypeTree.rootType = w} ↦
      ((treeWeight ζ ((rootDecompEquiv i).symm p).1).toReal : ℂ) *
        z ^ (finiteTreeWeightCost γ ((rootDecompEquiv i).symm p).1) :=
    (rootDecompEquiv i).symm.summable_iff.mpr hsum_F
  rw [hsum_sig.tsum_sigma' (fun w ↦ hsum_sig.comp_injective sigma_mk_injective),
    multitypeComplexPGF, ← tsum_mul_left]
  refine tsum_congr fun w ↦ ?_
  have hterm : ∀ L : {L : List (FiniteMultitypeTree ι) // L.map FiniteMultitypeTree.rootType = w},
      ((treeWeight ζ ((rootDecompEquiv i).symm ⟨w, L⟩).1).toReal : ℂ) *
        z ^ (finiteTreeWeightCost γ ((rootDecompEquiv i).symm ⟨w, L⟩).1) =
      (z ^ (γ i) * ((ζ i w).toReal : ℂ)) *
        (L.1.map fun S ↦ ((treeWeight ζ S).toReal : ℂ) *
          z ^ (finiteTreeWeightCost γ S)).prod := by
    rintro ⟨L, hL⟩
    simp only [rootDecompEquiv, Equiv.coe_fn_symm_mk, treeWeight_ofRootChildren, hL,
      finiteTreeWeightCost_ofRootChildren, pow_add]
    have hprod_toReal : ((ζ i w * (L.map (treeWeight ζ)).prod).toReal : ℂ) =
        ((ζ i w).toReal : ℂ) * (L.map fun S ↦ ((treeWeight ζ S).toReal : ℂ)).prod := by
      rw [ENNReal.toReal_mul, Complex.ofReal_mul]
      congr 1
      clear hL
      induction L with
      | nil => simp
      | cons S rest ih =>
        simp only [List.map_cons, List.prod_cons, ENNReal.toReal_mul, Complex.ofReal_mul, ih]
    have hpow_sum : z ^ (L.map (finiteTreeWeightCost γ)).sum =
        (L.map fun S ↦ z ^ (finiteTreeWeightCost γ S)).prod := by
      clear hL hprod_toReal
      induction L with
      | nil => simp
      | cons S rest ih => simp [pow_add, ih]
    have hprod_mul : (L.map fun S ↦ ((treeWeight ζ S).toReal : ℂ)).prod *
        (L.map fun S ↦ z ^ (finiteTreeWeightCost γ S)).prod =
        (L.map fun S ↦ ((treeWeight ζ S).toReal : ℂ) * z ^ (finiteTreeWeightCost γ S)).prod := by
      clear hL hprod_toReal hpow_sum
      induction L with
      | nil => simp
      | cons S rest ih => simp only [List.map_cons, List.prod_cons, ← ih]; ring
    rw [hprod_toReal, hpow_sum]
    calc ((ζ i w).toReal : ℂ) * (L.map fun S ↦ ((treeWeight ζ S).toReal : ℂ)).prod *
          (z ^ γ i * (L.map fun S ↦ z ^ finiteTreeWeightCost γ S).prod)
        = (z ^ γ i * ((ζ i w).toReal : ℂ)) *
          ((L.map fun S ↦ ((treeWeight ζ S).toReal : ℂ)).prod *
            (L.map fun S ↦ z ^ finiteTreeWeightCost γ S).prod) := by ring
      _ = _ := by rw [hprod_mul]
  simp_rw [hterm]
  rw [tsum_mul_left, (tsum_list_trees_eq_prod ζ γ hz w).1, prod_list_map_eq_prod_pow_count]
  ring

private lemma real_list_prod_le_one {l : List ℝ} (h0 : ∀ x ∈ l, 0 ≤ x) (h1 : ∀ x ∈ l, x ≤ 1) :
    l.prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.prod_cons]
    have ha0 : 0 ≤ a := h0 a (by simp)
    have ha1 : a ≤ 1 := h1 a (by simp)
    have hr0 : 0 ≤ rest.prod := List.prod_nonneg fun x hx ↦ h0 x (by simp [hx])
    have hr1 : rest.prod ≤ 1 := ih (fun x hx ↦ h0 x (by simp [hx])) (fun x hx ↦ h1 x (by simp [hx]))
    nlinarith

private lemma real_finset_prod_le_one {α : Type*} {s : Finset α} {f : α → ℝ}
    (h0 : ∀ a ∈ s, 0 ≤ f a) (h1 : ∀ a ∈ s, f a ≤ 1) : ∏ a ∈ s, f a ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ x ∈ t, f x :=
      Finset.prod_nonneg fun x hx ↦ h0 x (Finset.mem_insert_of_mem hx)
    have ht1 : ∏ x ∈ t, f x ≤ 1 :=
      ih (fun x hx ↦ h0 x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma one_sub_prod_le_sum_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) (w : List ι) :
    1 - ∏ j : ι, (q j) ^ (w.count j) ≤ ∑ j : ι, (w.count j : ℝ) * (1 - q j) := by
  have hprod : ∀ l : List ι, ∏ j : ι, (q j) ^ (l.count j) = (l.map q).prod := fun l ↦ by
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, ← ih, List.count_cons, beq_iff_eq]
      have hsplit : ∏ j : ι, q j ^ (rest.count j + if a = j then 1 else 0) =
          (∏ j : ι, q j ^ rest.count j) * ∏ j : ι, q j ^ (if a = j then 1 else 0) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ pow_add _ _ _
      rw [hsplit, mul_comm (q a)]
      congr 1
      have h1 : ∏ j : ι, q j ^ (if a = j then 1 else 0) = ∏ j : ι, if j = a then q j else 1 :=
        Finset.prod_congr rfl fun j _ ↦ by
          by_cases h : j = a
          · subst h; simp
          · simp [h, Ne.symm h]
      rw [h1, Finset.prod_ite_eq']; simp
  have hsum : ∀ l : List ι, ∑ j : ι, (l.count j : ℝ) * (1 - q j) =
      (l.map fun j ↦ 1 - q j).sum := fun l ↦ by
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, ← ih, List.count_cons, beq_iff_eq]
      have hsplit : ∑ j : ι, ((rest.count j + if a = j then 1 else 0 : ℕ) : ℝ) * (1 - q j) =
          (∑ j : ι, (rest.count j : ℝ) * (1 - q j)) +
          ∑ j : ι, (if j = a then (1 - q j) else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          by_cases h : j = a
          · subst h; simp [add_mul]
          · have hne : a ≠ j := Ne.symm h
            simp [h, hne]
      rw [hsplit, Finset.sum_ite_eq']; simp [add_comm]
  rw [hprod w, hsum w]
  clear hprod hsum
  induction w with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hp_le : (rest.map q).prod ≤ 1 :=
      real_list_prod_le_one (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact hq0 j)
        (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact hq1 j)
    have h1 : 1 - q a * (rest.map q).prod ≤ (1 - q a) + (1 - (rest.map q).prod) := by
      nlinarith [hq0 a, hq1 a, hp_le]
    linarith

private lemma one_sub_prod_lt_sum_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j < 1) {w : List ι} (hw : 2 ≤ w.length) :
    1 - ∏ j : ι, (q j) ^ (w.count j) < ∑ j : ι, (w.count j : ℝ) * (1 - q j) := by
  cases w with
  | nil => simp at hw
  | cons a rest =>
    cases rest with
    | nil => simp at hw
    | cons b tail =>
      have hprod : ∀ l : List ι, ∏ j : ι, (q j) ^ (l.count j) = (l.map q).prod := fun l ↦ by
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.prod_cons, ← ih, List.count_cons, beq_iff_eq]
          have hsplit : ∏ j : ι, q j ^ (xs.count j + if x = j then 1 else 0) =
              (∏ j : ι, q j ^ xs.count j) * ∏ j : ι, q j ^ (if x = j then 1 else 0) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun j _ ↦ pow_add _ _ _
          rw [hsplit, mul_comm (q x)]
          congr 1
          have h1 : ∏ j : ι, q j ^ (if x = j then 1 else 0) =
              ∏ j : ι, if j = x then q j else 1 :=
            Finset.prod_congr rfl fun j _ ↦ by
              by_cases h : j = x
              · subst h; simp
              · simp [h, Ne.symm h]
          rw [h1, Finset.prod_ite_eq']; simp
      have hsum : ∀ l : List ι, ∑ j : ι, (l.count j : ℝ) * (1 - q j) =
          (l.map fun j ↦ 1 - q j).sum := fun l ↦ by
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, ← ih, List.count_cons, beq_iff_eq]
          have hsplit : ∑ j : ι, ((xs.count j + if x = j then 1 else 0 : ℕ) : ℝ) * (1 - q j) =
              (∑ j : ι, (xs.count j : ℝ) * (1 - q j)) +
              ∑ j : ι, (if j = x then (1 - q j) else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by
              by_cases h : j = x
              · subst h; simp [add_mul]
              · have hne : x ≠ j := Ne.symm h
                simp [h, hne]
          rw [hsplit, Finset.sum_ite_eq']; simp [add_comm]
      rw [hprod, hsum]
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have htail_le : (tail.map q).prod ≤ 1 :=
        real_list_prod_le_one
          (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact hq0 j)
          (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact (hq1 j).le)
      have hbt_lt : q b * (tail.map q).prod < 1 := by
        calc q b * (tail.map q).prod ≤ q b * 1 := mul_le_mul_of_nonneg_left htail_le (hq0 b)
          _ = q b := mul_one _
          _ < 1 := hq1 b
      have hstrict : 1 - q a * (q b * (tail.map q).prod) <
          (1 - q a) + (1 - q b * (tail.map q).prod) := by
        nlinarith [hq1 a, hbt_lt]
      have hrest : 1 - q b * (tail.map q).prod ≤ (1 - q b) + (tail.map fun j ↦ 1 - q j).sum := by
        have h2 := one_sub_prod_le_sum_one_sub q hq0 (fun j ↦ (hq1 j).le) (b :: tail)
        rw [hprod, hsum] at h2
        simpa [List.map_cons, List.prod_cons, List.sum_cons] using h2
      linarith

/-- Almost-sure extinction of a critical, irreducible, nondegenerate multitype BGW tree:
$\sum_{q = 0}^{\infty} p_i(q) = 1$ for every root type $i \in \iota$. -/
theorem hasSum_weightedProgenyProb_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (γ : ι → ℕ) (i : ι) :
    HasSum (weightedProgenyProb ζ γ i) 1 := by
  have hsum_M : ∀ a b, Summable fun w : List ι ↦ (w.count b : ℝ) * (ζ a w).toReal :=
    ((isCriticalMultitype_iff ζ).mp hcrit).1
  set q : ι → ℝ := fun a ↦ ∑' n : ℕ, weightedProgenyProb ζ γ a n
  have hq0 : ∀ a, 0 ≤ q a := fun a ↦ tsum_nonneg fun n ↦ weightedProgenyProb_nonneg ζ γ a n
  have hq1 : ∀ a, q a ≤ 1 := fun a ↦ tsum_weightedProgenyProb_le_one ζ γ a
  have hq_fix : ∀ a, q a = multitypePGF ζ a q := fun a ↦ by
    have h1 := progenyGenFun_eq_pow_mul_complexPGF ζ γ a (z := 1) (by simp)
    simp only [progenyGenFun, one_pow, mul_one, one_mul, multitypeComplexPGF] at h1
    have hL : (∑' n : ℕ, (weightedProgenyProb ζ γ a n : ℂ)) = (q a : ℂ) := by
      rw [← Complex.ofReal_tsum]
    have hR : (∑' w : List ι, ((ζ a w).toReal : ℂ) *
        ∏ j : ι, (∑' n : ℕ, (weightedProgenyProb ζ γ j n : ℂ)) ^ w.count j) =
        (multitypePGF ζ a q : ℂ) := by
      rw [multitypePGF_def, Complex.ofReal_tsum]
      refine tsum_congr fun w ↦ ?_
      rw [Complex.ofReal_mul, Complex.ofReal_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Complex.ofReal_pow, ← Complex.ofReal_tsum]
    rw [hL, hR] at h1
    exact Complex.ofReal_injective h1
  have hsum_pmf (a : ι) : HasSum (fun w : List ι ↦ (ζ a w).toReal) 1 := by
    have h1 : HasSum (fun w ↦ ((ζ a w).toNNReal : ℝ≥0∞)) ((1 : ℝ≥0) : ℝ≥0∞) := by
      simpa [ENNReal.coe_toNNReal ((ζ a).apply_ne_top _)] using (ζ a).hasSum_coe_one
    exact NNReal.hasSum_coe.mpr (ENNReal.hasSum_coe.mp h1)
  have hq_all_one : ∀ a, q a = 1 := by
    by_contra hnot; push Not at hnot
    obtain ⟨i₁, hi₁_ne⟩ := hnot
    have hi₁_lt : q i₁ < 1 := lt_of_le_of_ne (hq1 i₁) hi₁_ne
    have hq_lt : ∀ a, q a < 1 := fun a ↦ by
      by_contra hge; push Not at hge
      have hqa1 : q a = 1 := le_antisymm (hq1 a) hge
      have hstep : ∀ x y, 0 < multitypeIncidenceMatrix ζ x y → q x = 1 → q y = 1 := by
        intro x y hxy hqx
        rw [multitypeIncidenceMatrix_pos_iff] at hxy
        obtain ⟨w, hwy, hzw⟩ := hxy
        by_contra hqy
        have hqy_lt : q y < 1 := lt_of_le_of_ne (hq1 y) hqy
        have hprod_lt : ∏ j : ι, (q j) ^ w.count j < 1 := by
          have hle_y : ∏ j : ι, (q j) ^ w.count j ≤ (q y) ^ w.count y := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y)]
            exact mul_le_of_le_one_right (pow_nonneg (hq0 y) _)
              (real_finset_prod_le_one (fun j _ ↦ pow_nonneg (hq0 j) _)
                (fun j _ ↦ pow_le_one₀ (hq0 j) (hq1 j)))
          calc ∏ j : ι, (q j) ^ w.count j ≤ (q y) ^ w.count y := hle_y
            _ ≤ q y := pow_le_of_le_one (hq0 y) (hq1 y) hwy.ne'
            _ < 1 := hqy_lt
        have hsum_pgf := summable_multitypePGF_of_abs_le_one ζ x (b := q)
          (fun j ↦ by rw [abs_of_nonneg (hq0 j)]; exact hq1 j)
        have hlt1 : multitypePGF ζ x q < 1 := by
          rw [multitypePGF_def, ← (hsum_pmf x).tsum_eq]
          refine hsum_pgf.tsum_lt_tsum (i := w) (fun u ↦ mul_le_of_le_one_right
            ENNReal.toReal_nonneg (real_finset_prod_le_one (fun j _ ↦ pow_nonneg (hq0 j) _)
              (fun j _ ↦ pow_le_one₀ (hq0 j) (hq1 j)))) ?_ (hsum_pmf x).summable
          have hpos : 0 < (ζ x w).toReal := ENNReal.toReal_pos hzw ((ζ x).apply_ne_top w)
          nlinarith
        linarith [hq_fix x]
      obtain ⟨p, -⟩ := ((isIrreducibleMultitype_iff ζ).mp hirr).connected a i₁
      have hqi1 : q i₁ = 1 := by
        clear hi₁_ne hi₁_lt
        induction p with
        | nil => exact hqa1
        | cons _ e ih => exact hstep _ _ e.down ih
      linarith
    obtain ⟨l, hl_pos, _, hlM⟩ := exists_left_perron_vec ⟨i⟩ hcrit hirr
    obtain ⟨⟨i₀, w₀, hw₀_len, hw₀_nz⟩, _⟩ := exists_length_ge_two_and_exists_nil hnondeg hcrit hirr
    set x : ι → ℝ := fun a ↦ 1 - q a
    have hMx_eq (a : ι) : (multitypeMeanMatrix ζ *ᵥ x) a =
        ∑' w : List ι, (ζ a w).toReal * ∑ j : ι, (w.count j : ℝ) * x j := by
      have hhs := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) ↦
        ((hsum_M a j).hasSum.mul_right (x j))
      have h1 : (multitypeMeanMatrix ζ *ᵥ x) a =
          ∑ j : ι, (∑' w : List ι, (w.count j : ℝ) * (ζ a w).toReal) * x j := by
        simp only [Matrix.mulVec, dotProduct, multitypeMeanMatrix_apply]
      rw [h1, ← hhs.tsum_eq]
      refine tsum_congr fun w ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_Mx (a : ι) : Summable fun w : List ι ↦
        (ζ a w).toReal * ∑ j : ι, (w.count j : ℝ) * x j := by
      have hhs := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) ↦
        ((hsum_M a j).hasSum.mul_right (x j))
      refine (hhs.congr_fun fun w ↦ ?_).summable
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hx_eq_tsum (a : ι) : x a =
        ∑' w : List ι, (ζ a w).toReal * (1 - ∏ j : ι, (q j) ^ w.count j) := by
      have hsum_pgf := summable_multitypePGF_of_abs_le_one ζ a (b := q)
        (fun j ↦ by rw [abs_of_nonneg (hq0 j)]; exact hq1 j)
      simp only [x]
      conv_lhs =>
        rw [hq_fix a, multitypePGF_def, ← (hsum_pmf a).tsum_eq,
          ← (hsum_pmf a).summable.tsum_sub hsum_pgf]
      exact tsum_congr fun w ↦ by ring
    have hsum_x (a : ι) : Summable fun w : List ι ↦
        (ζ a w).toReal * (1 - ∏ j : ι, (q j) ^ w.count j) :=
      (((hsum_pmf a).summable.sub (summable_multitypePGF_of_abs_le_one ζ a (b := q)
        (fun j ↦ by rw [abs_of_nonneg (hq0 j)]; exact hq1 j))).congr fun w ↦ by ring)
    have hx_le (a : ι) : x a ≤ (multitypeMeanMatrix ζ *ᵥ x) a := by
      rw [hx_eq_tsum a, hMx_eq a]
      exact (hsum_x a).tsum_le_tsum (fun w ↦ mul_le_mul_of_nonneg_left
        (one_sub_prod_le_sum_one_sub q hq0 hq1 w) ENNReal.toReal_nonneg) (hsum_Mx a)
    have hx_lt : x i₀ < (multitypeMeanMatrix ζ *ᵥ x) i₀ := by
      rw [hx_eq_tsum i₀, hMx_eq i₀]
      refine (hsum_x i₀).tsum_lt_tsum (i := w₀) (fun w ↦ mul_le_mul_of_nonneg_left
        (one_sub_prod_le_sum_one_sub q hq0 hq1 w) ENNReal.toReal_nonneg) ?_ (hsum_Mx i₀)
      exact mul_lt_mul_of_pos_left (one_sub_prod_lt_sum_one_sub q hq0 hq_lt hw₀_len)
        (ENNReal.toReal_pos hw₀_nz ((ζ i₀).apply_ne_top w₀))
    have hstrict : ∑ a : ι, l a * x a < ∑ a : ι, l a * (multitypeMeanMatrix ζ *ᵥ x) a :=
      Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hx_le a) (hl_pos a).le)
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hx_lt (hl_pos i₀)⟩
    have hEq : ∑ a : ι, l a * (multitypeMeanMatrix ζ *ᵥ x) a = ∑ a : ι, l a * x a := by
      have h1 : l ⬝ᵥ (multitypeMeanMatrix ζ *ᵥ x) = (l ᵥ* multitypeMeanMatrix ζ) ⬝ᵥ x :=
        Matrix.dotProduct_mulVec l (multitypeMeanMatrix ζ) x
      rw [hlM] at h1; exact h1
    linarith
  simpa [q, hq_all_one i] using (summable_weightedProgenyProb ζ γ i).hasSum

end FunctionalEquationAndExtinction

/-! ### 4. Common lattice span and residue classes -/

section CommonSpan

theorem weightedProgenyProb_pos_iff {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (i : ι) (q : ℕ) :
    0 < weightedProgenyProb ζ γ i q ↔
      ∃ F : FiniteMultitypeTree ι,
        F.rootType = i ∧ finiteTreeWeightCost γ F = q ∧ 0 < (treeWeight ζ F).toReal := by
  classical
  rw [weightedProgenyProb_eq_tsum]
  constructor
  · intro hpos
    by_contra hnot; push Not at hnot
    have h0 : ∀ F : FiniteMultitypeTree ι,
        (if F.rootType = i ∧ finiteTreeWeightCost γ F = q then (treeWeight ζ F).toReal else 0) =
        0 := fun F ↦ by
      split_ifs with h
      · exact le_antisymm (hnot F h.1 h.2) ENNReal.toReal_nonneg
      · rfl
    rw [tsum_congr h0, tsum_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨F, hroot, hcost, hwt⟩
    have hsum : Summable fun G : FiniteMultitypeTree ι ↦
        if G.rootType = i ∧ finiteTreeWeightCost γ G = q then (treeWeight ζ G).toReal else 0 := by
      have hsub : Summable ({G : FiniteMultitypeTree ι | G.rootType = i}.indicator
          (fun G ↦ (treeWeight ζ G).toReal)) :=
        (summable_subtype_iff_indicator (s := {G : FiniteMultitypeTree ι | G.rootType = i})
          (f := fun G ↦ (treeWeight ζ G).toReal)).mp (summable_treeWeight_rootType ζ i)
      refine Summable.of_nonneg_of_le (fun G ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; rfl])
        (fun G ↦ ?_) hsub
      by_cases h1 : G.rootType = i <;> by_cases h2 : finiteTreeWeightCost γ G = q <;>
        simp [Set.indicator, h1, h2, ENNReal.toReal_nonneg]
    refine lt_of_lt_of_le (by simpa [hroot, hcost] using hwt) (hsum.le_tsum F fun G _ ↦ ?_)
    split_ifs <;> [exact ENNReal.toReal_nonneg; rfl]

private lemma exists_pos_tree_of_rootType {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (γ : ι → ℕ) (i : ι) :
    ∃ F : FiniteMultitypeTree ι, F.rootType = i ∧ 0 < (treeWeight ζ F).toReal := by
  have h1 : ∑' q : ℕ, weightedProgenyProb ζ γ i q = 1 :=
    (hasSum_weightedProgenyProb_one ζ hnondeg hcrit hirr γ i).tsum_eq
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 0 < weightedProgenyProb ζ γ i q := by
    by_contra hall; push Not at hall
    have h0 : ∀ q, weightedProgenyProb ζ γ i q = 0 :=
      fun q ↦ le_antisymm (hall q) (weightedProgenyProb_nonneg ζ γ i q)
    rw [tsum_congr h0, tsum_zero] at h1
    norm_num at h1
  obtain ⟨F, hroot, _, hwt⟩ := (weightedProgenyProb_pos_iff ζ γ i q).mp hq
  exact ⟨F, hroot, hwt⟩

private lemma exists_shift_support_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (γ : ι → ℕ) {i k : ι} (hik : 0 < multitypeIncidenceMatrix ζ i k) :
    ∃ c : ℕ, ∀ q : ℕ, 0 < weightedProgenyProb ζ γ k q →
      0 < weightedProgenyProb ζ γ i (c + q) := by
  rw [multitypeIncidenceMatrix_pos_iff] at hik
  obtain ⟨w, hwk, hzw⟩ := hik
  have hk_mem : k ∈ w := List.count_pos_iff.mp hwk
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hk_mem
  have hchoose : ∀ t : ι, ∃ F : FiniteMultitypeTree ι,
      F.rootType = t ∧ 0 < (treeWeight ζ F).toReal :=
    fun t ↦ exists_pos_tree_of_rootType ζ hnondeg hcrit hirr γ t
  choose T hT_root hT_wt using hchoose
  let c : ℕ := γ i + ((u.map fun t ↦ finiteTreeWeightCost γ (T t)).sum +
    (v.map fun t ↦ finiteTreeWeightCost γ (T t)).sum)
  refine ⟨c, fun q hq ↦ ?_⟩
  obtain ⟨S, hS_root, hS_cost, hS_wt⟩ := (weightedProgenyProb_pos_iff ζ γ k q).mp hq
  let L : List (FiniteMultitypeTree ι) := u.map T ++ S :: v.map T
  let G : FiniteMultitypeTree ι := FiniteMultitypeTree.ofRootChildren i L
  rw [weightedProgenyProb_pos_iff]
  refine ⟨G, FiniteMultitypeTree.rootType_ofRootChildren i L, ?_, ?_⟩
  · simp only [G, L, c, finiteTreeWeightCost_ofRootChildren, List.map_append, List.map_cons,
      List.map_map, List.sum_append, List.sum_cons, hS_cost]
    change γ i + ((List.map (fun x ↦ finiteTreeWeightCost γ (T x)) u).sum +
      (q + (List.map (fun x ↦ finiteTreeWeightCost γ (T x)) v).sum)) = _
    omega
  · simp only [G, treeWeight_ofRootChildren]
    have hmap : L.map FiniteMultitypeTree.rootType = u ++ k :: v := by
      simp only [L, List.map_append, List.map_cons, List.map_map, hS_root]
      congr 1
      · exact List.map_id'' hT_root u
      · congr 1; exact List.map_id'' hT_root v
    rw [hmap]
    have hprod_pos : ∀ M : List (FiniteMultitypeTree ι),
        (∀ X ∈ M, 0 < (treeWeight ζ X).toReal) →
        0 < ((M.map (treeWeight ζ)).prod).toReal := by
      intro M hM
      induction M with
      | nil => simp
      | cons X rest ih =>
        simp only [List.map_cons, List.prod_cons, ENNReal.toReal_mul]
        exact mul_pos (hM X (by simp)) (ih fun Y hY ↦ hM Y (by simp [hY]))
    have hL_pos : ∀ X ∈ L, 0 < (treeWeight ζ X).toReal := by
      intro X hX
      simp only [L, List.mem_append, List.mem_cons, List.mem_map] at hX
      rcases hX with ⟨t, _, rfl⟩ | rfl | ⟨t, _, rfl⟩
      · exact hT_wt t
      · exact hS_wt
      · exact hT_wt t
    rw [ENNReal.toReal_mul]
    exact mul_pos (ENNReal.toReal_pos hzw ((ζ i).apply_ne_top _)) (hprod_pos L hL_pos)

private lemma exists_shift_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (γ : ι → ℕ) (i i' : ι) :
    ∃ c : ℕ, ∀ q : ℕ, 0 < weightedProgenyProb ζ γ i' q →
      0 < weightedProgenyProb ζ γ i (c + q) := by
  obtain ⟨p, -⟩ := ((isIrreducibleMultitype_iff ζ).mp hirr).connected i i'
  induction p with
  | nil => exact ⟨0, fun q hq ↦ by simpa using hq⟩
  | cons _ e ih =>
    obtain ⟨c₁, hc₁⟩ := ih
    obtain ⟨c₂, hc₂⟩ := exists_shift_support_step ζ hnondeg hcrit hirr γ e.down
    exact ⟨c₁ + c₂, fun q hq ↦ by rw [add_assoc]; exact hc₁ _ (hc₂ q hq)⟩

private lemma exists_infinite_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (γ : ι → ℕ) (hγ : ∃ l : ι, 0 < γ l) (i : ι) :
    ∀ N : ℕ, ∃ q : ℕ, N < q ∧ 0 < weightedProgenyProb ζ γ i q := by
  obtain ⟨i₁, hγ_pos⟩ := hγ
  obtain ⟨⟨i₀, w₀, hw₀_len, hw₀_nz⟩, _⟩ := exists_length_ge_two_and_exists_nil hnondeg hcrit hirr
  cases w₀ with
  | nil => simp at hw₀_len
  | cons a rest =>
    cases rest with
    | nil => simp at hw₀_len
    | cons b tail =>
      have hchoose : ∀ t : ι, ∃ F : FiniteMultitypeTree ι,
          F.rootType = t ∧ 0 < (treeWeight ζ F).toReal :=
        fun t ↦ exists_pos_tree_of_rootType ζ hnondeg hcrit hirr γ t
      choose T hT_root hT_wt using hchoose
      obtain ⟨c_ai0, hc_ai0⟩ := exists_shift_support ζ hnondeg hcrit hirr γ a i₀
      obtain ⟨c_bi1, hc_bi1⟩ := exists_shift_support ζ hnondeg hcrit hirr γ b i₁
      have hF₁_cost_pos : 0 < finiteTreeWeightCost γ (T i₁) := by
        have h1 : 0 < (T i₁).typeCount i₁ := by
          rw [FiniteMultitypeTree.typeCount_def]
          exact Finset.card_pos.mpr ⟨[], Finset.mem_filter.mpr
            ⟨(T i₁).nil_mem, by rw [(T i₁).label_nil, hT_root i₁]⟩⟩
        have hle : γ i₁ * (T i₁).typeCount i₁ ≤ finiteTreeWeightCost γ (T i₁) :=
          Finset.single_le_sum (f := fun l ↦ γ l * (T i₁).typeCount l) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i₁)
        exact lt_of_lt_of_le (Nat.mul_pos hγ_pos h1) hle
      have hq_b : 0 < weightedProgenyProb ζ γ b (c_bi1 + finiteTreeWeightCost γ (T i₁)) :=
        hc_bi1 _ ((weightedProgenyProb_pos_iff ζ γ i₁ _).mpr ⟨T i₁, hT_root i₁, rfl, hT_wt i₁⟩)
      obtain ⟨Fb, hFb_root, hFb_cost, hFb_wt⟩ := (weightedProgenyProb_pos_iff ζ γ b _).mp hq_b
      have hstep_i0 : ∃ Δ > 0, ∀ q : ℕ, 0 < weightedProgenyProb ζ γ i₀ q →
          0 < weightedProgenyProb ζ γ i₀ (Δ + q) := by
        let Δ : ℕ := γ i₀ + c_ai0 + (c_bi1 + finiteTreeWeightCost γ (T i₁)) +
          (tail.map fun t ↦ finiteTreeWeightCost γ (T t)).sum
        refine ⟨Δ, by omega, fun q hq ↦ ?_⟩
        have hqa : 0 < weightedProgenyProb ζ γ a (c_ai0 + q) := hc_ai0 q hq
        obtain ⟨Fa, hFa_root, hFa_cost, hFa_wt⟩ := (weightedProgenyProb_pos_iff ζ γ a _).mp hqa
        let L : List (FiniteMultitypeTree ι) := Fa :: Fb :: tail.map T
        let G : FiniteMultitypeTree ι := FiniteMultitypeTree.ofRootChildren i₀ L
        rw [weightedProgenyProb_pos_iff]
        refine ⟨G, FiniteMultitypeTree.rootType_ofRootChildren i₀ L, ?_, ?_⟩
        · simp only [G, L, Δ, finiteTreeWeightCost_ofRootChildren, List.map_cons, List.map_map,
            List.sum_cons, hFa_cost, hFb_cost]
          change γ i₀ + (c_ai0 + q + (c_bi1 + finiteTreeWeightCost γ (T i₁) +
            (List.map (fun x ↦ finiteTreeWeightCost γ (T x)) tail).sum)) = _
          omega
        · simp only [G, treeWeight_ofRootChildren]
          have hmap : L.map FiniteMultitypeTree.rootType = a :: b :: tail := by
            simp only [L, List.map_cons, List.map_map, hFa_root, hFb_root]
            congr 2; exact List.map_id'' hT_root tail
          rw [hmap]
          have hprod_pos : ∀ M : List (FiniteMultitypeTree ι),
              (∀ X ∈ M, 0 < (treeWeight ζ X).toReal) →
              0 < ((M.map (treeWeight ζ)).prod).toReal := by
            intro M hM
            induction M with
            | nil => simp
            | cons X xs ih =>
              simp only [List.map_cons, List.prod_cons, ENNReal.toReal_mul]
              exact mul_pos (hM X (by simp)) (ih fun Y hY ↦ hM Y (by simp [hY]))
          rw [ENNReal.toReal_mul]
          refine mul_pos (ENNReal.toReal_pos hw₀_nz ((ζ i₀).apply_ne_top _)) (hprod_pos L ?_)
          intro X hX
          simp only [L, List.mem_cons, List.mem_map] at hX
          rcases hX with rfl | rfl | ⟨t, _, rfl⟩
          · exact hFa_wt
          · exact hFb_wt
          · exact hT_wt t
      obtain ⟨Δ, hΔ_pos, hΔ⟩ := hstep_i0
      have hq0 : 0 < weightedProgenyProb ζ γ i₀ (finiteTreeWeightCost γ (T i₀)) :=
        (weightedProgenyProb_pos_iff ζ γ i₀ _).mpr ⟨T i₀, hT_root i₀, rfl, hT_wt i₀⟩
      have hiter : ∀ m : ℕ,
          0 < weightedProgenyProb ζ γ i₀ (m * Δ + finiteTreeWeightCost γ (T i₀)) := by
        intro m
        induction m with
        | zero => simpa using hq0
        | succ n ih =>
          have h1 := hΔ _ ih
          rwa [show Δ + (n * Δ + finiteTreeWeightCost γ (T i₀)) =
            (n + 1) * Δ + finiteTreeWeightCost γ (T i₀) by ring] at h1
      obtain ⟨c_ii0, hc_ii0⟩ := exists_shift_support ζ hnondeg hcrit hirr γ i i₀
      intro N
      refine ⟨c_ii0 + ((N + 1) * Δ + finiteTreeWeightCost γ (T i₀)), ?_, hc_ii0 _ (hiter (N + 1))⟩
      have h1 : N + 1 ≤ (N + 1) * Δ := Nat.le_mul_of_pos_right (N + 1) hΔ_pos
      omega

/-- Common positive lattice span $d \ge 1$ and residue classes $a : \iota \to \mathbb{N}$ of the
weighted progeny distributions $(p_i)_{i \in \iota}$:
1. $0 < p_i(a_i)$ for every $i \in \iota$.
2. $p_i(q) = 0$ whenever $q \not\equiv a_i \pmod d$.
3. The additive subgroup of $\mathbb{Z}$ generated by $\{q_1 - q_2 : p_i(q_1) > 0, p_i(q_2) > 0\}$
   equals $d\mathbb{Z}$ for every $i \in \iota$. -/
theorem exists_common_span_weightedProgenyProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hnondeg : IsNondegenerateMultitype ζ)
    (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (γ : ι → ℕ) (hγ : ∃ l : ι, 0 < γ l) :
    ∃ (d : ℕ) (a : ι → ℕ), 0 < d ∧
      (∀ i, 0 < weightedProgenyProb ζ γ i (a i)) ∧
      (∀ i q, q % d ≠ a i % d → weightedProgenyProb ζ γ i q = 0) ∧
      (∀ i, AddSubgroup.closure
          {z : ℤ | ∃ q₁ q₂ : ℕ, 0 < weightedProgenyProb ζ γ i q₁ ∧
            0 < weightedProgenyProb ζ γ i q₂ ∧ z = (q₁ : ℤ) - (q₂ : ℤ)} =
          AddSubgroup.zmultiples (d : ℤ)) := by
  classical
  obtain ⟨i₀, hi₀_γ⟩ := hγ
  have hγ' : ∃ l : ι, 0 < γ l := ⟨i₀, hi₀_γ⟩
  let G : ι → AddSubgroup ℤ := fun i ↦ AddSubgroup.closure
    {z : ℤ | ∃ q₁ q₂ : ℕ, 0 < weightedProgenyProb ζ γ i q₁ ∧
      0 < weightedProgenyProb ζ γ i q₂ ∧ z = (q₁ : ℤ) - (q₂ : ℤ)}
  have hG_le : ∀ i i', G i' ≤ G i := fun i i' ↦ by
    obtain ⟨c, hc⟩ := exists_shift_support ζ hnondeg hcrit hirr γ i i'
    rw [AddSubgroup.closure_le]
    rintro z ⟨q₁, q₂, h1, h2, rfl⟩
    refine AddSubgroup.subset_closure ⟨c + q₁, c + q₂, hc q₁ h1, hc q₂ h2, ?_⟩
    push_cast; ring
  have hG_eq : ∀ i, G i = G i₀ := fun i ↦ le_antisymm (hG_le i₀ i) (hG_le i i₀)
  have hpos_ex : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ G i₀ := by
    obtain ⟨q₁, _, hq₁⟩ := exists_infinite_support ζ hnondeg hcrit hirr γ hγ' i₀ 0
    obtain ⟨q₂, hq₂_gt, hq₂⟩ := exists_infinite_support ζ hnondeg hcrit hirr γ hγ' i₀ q₁
    refine ⟨q₂ - q₁, by omega, ?_⟩
    have hcast : ((q₂ - q₁ : ℕ) : ℤ) = (q₂ : ℤ) - (q₁ : ℤ) := Int.ofNat_sub hq₂_gt.le
    rw [hcast]
    exact AddSubgroup.subset_closure ⟨q₂, q₁, hq₂, hq₁, rfl⟩
  let d : ℕ := Nat.find hpos_ex
  have hd_spec : 0 < d ∧ (d : ℤ) ∈ G i₀ := Nat.find_spec hpos_ex
  have hd_pos : 0 < d := hd_spec.1
  have hd_zmult : G i₀ = AddSubgroup.zmultiples (d : ℤ) := by
    ext z
    rw [AddSubgroup.mem_zmultiples_iff]
    constructor
    · intro hz
      have hed : (d : ℤ) * (z / (d : ℤ)) + z % (d : ℤ) = z := Int.mul_ediv_add_emod z (d : ℤ)
      have hrem_mem : (z % (d : ℤ)) ∈ G i₀ := by
        have hdiv : z % (d : ℤ) = z - (z / (d : ℤ)) • (d : ℤ) := by
          rw [zsmul_eq_mul, Int.cast_id, mul_comm]; linarith
        rw [hdiv]
        exact (G i₀).sub_mem hz ((G i₀).zsmul_mem hd_spec.2 _)
      have hrem_nn : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hd_pos.ne')
      have hrem_lt : z % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hd_pos)
      have hrem_zero : z % (d : ℤ) = 0 := by
        by_contra hne
        have hr_pos : 0 < (z % (d : ℤ)).toNat := by omega
        have hr_lt : (z % (d : ℤ)).toNat < d := by omega
        have hr_mem : ((z % (d : ℤ)).toNat : ℤ) ∈ G i₀ := by
          rwa [Int.toNat_of_nonneg hrem_nn]
        exact Nat.find_min hpos_ex hr_lt ⟨hr_pos, hr_mem⟩
      refine ⟨z / (d : ℤ), ?_⟩
      rw [zsmul_eq_mul, Int.cast_id, mul_comm]
      linarith
    · rintro ⟨k, rfl⟩
      exact (G i₀).zsmul_mem hd_spec.2 k
  have ha_ex : ∀ i : ι, ∃ n : ℕ, 0 < weightedProgenyProb ζ γ i n := fun i ↦ by
    obtain ⟨q, _, hq⟩ := exists_infinite_support ζ hnondeg hcrit hirr γ hγ' i 0
    exact ⟨q, hq⟩
  choose a ha using ha_ex
  refine ⟨d, a, hd_pos, ha, fun i q hmod ↦ ?_, fun i ↦ (hG_eq i).trans hd_zmult⟩
  by_contra hne
  have hpos : 0 < weightedProgenyProb ζ γ i q :=
    lt_of_le_of_ne (weightedProgenyProb_nonneg ζ γ i q) (Ne.symm hne)
  have hmem : ((q : ℤ) - (a i : ℤ)) ∈ AddSubgroup.zmultiples (d : ℤ) := by
    rw [← hd_zmult, ← hG_eq i]
    exact AddSubgroup.subset_closure ⟨q, a i, hpos, ha i, rfl⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have hdvd : (d : ℤ) ∣ (q : ℤ) - (a i : ℤ) := ⟨k, by simpa [zsmul_eq_mul, mul_comm] using hk.symm⟩
  have heq_mod : ((q : ℤ) % (d : ℤ)) = ((a i : ℤ) % (d : ℤ)) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  have heq_nat : q % d = a i % d := by
    exact_mod_cast heq_mod
  exact hmod heq_nat

end CommonSpan

end PaperLib
