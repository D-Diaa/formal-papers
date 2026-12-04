module

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.Concentration.MDependent

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Bernstein Block-Splitting Bounds and the Hoeffding–Robbins `m₀`-Dependent Central Limit Theorem

For finite-range dependent families (`ProbabilityTheory.IsMDependent`) and infinite `m₀`-dependent
sequences (`ProbabilityTheory.IsMDependentSeq`), S. N. Bernstein's block-splitting decomposition
partitions indices modulo a block period `b > m₀` into mutually independent long blocks of length
`b - m₀` separated by short buffer blocks of length `m₀`. Keeping every step quantitative at a
single sample size `d` yields a distribution-free characteristic-function approximation error
depending only on `(d, m₀, b, M, t)`, from which triangular-array weak convergence and both the
univariate and multivariate Hoeffding–Robbins (1948) central limit theorems follow under standard
Lean axioms.

## Main declarations

* `ProbabilityTheory.IsMDependent.iIndepFun_blocks`,
  `ProbabilityTheory.IsMDependent.iIndepFun_blocks_comp`: mutual independence of pairwise
  `> m₀`-separated finite index blocks and measurable block functionals.
* `ProbabilityTheory.IsMDependent.covariance_eq_zero_of_gt`,
  `ProbabilityTheory.IsMDependent.integral_mul_eq_mul_integral_of_gt`,
  `ProbabilityTheory.IsMDependent.integral_mul_eq_zero_of_gt`,
  `ProbabilityTheory.IsMDependent.integral_sum_sq_le_mul_add_one`,
  `ProbabilityTheory.IsMDependent.integral_sum_sq_le`,
  `ProbabilityTheory.IsMDependent.integral_sum_sq_le_of_ae_abs_le`: lag-`m₀` orthogonality and
  sharp centered sum second-moment bounds.
* `ProbabilityTheory.isMDependent_window_of_iIndepFun`,
  `ProbabilityTheory.isMDependent_adjPair_of_iIndepFun`: `(m₀ + 1)`-sliding-window and
  adjacent-pair constructions from mutually independent innovations.
* `ProbabilityTheory.IsMDependent.norm_charFun_sum_sub_exp_le`,
  `ProbabilityTheory.IsMDependent.norm_charFun_sum_sub_exp_le_of_mul_sq_le`,
  `ProbabilityTheory.IsMDependent.tendsto_charFun_sum_sub_exp`,
  `ProbabilityTheory.IsMDependent.tendsto_charFun_sum`,
  `ProbabilityTheory.IsMDependent.tendstoInDistribution_sum`: quantitative Bernstein
  block-splitting characteristic-function bound and triangular-array `m₀`-dependent CLT.
* `ProbabilityTheory.IsMDependentSeq`, `ProbabilityTheory.isMDependentSeq_iff`,
  `ProbabilityTheory.isMDependentSeq_window_of_iIndepFun`,
  `ProbabilityTheory.isMDependentSeq_adjPair_of_iIndepFun`: infinite `m₀`-dependent sequences.
* `ProbabilityTheory.tendsto_inv_mul_variance_sum_of_isMDependentSeq`,
  `ProbabilityTheory.nonneg_asymptoticVariance_of_isMDependentSeq`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub_of_isMDependentSeq`: univariate
  Hoeffding–Robbins central limit theorem.
* `ProbabilityTheory.posSemidef_asymptoticCovMatrix_of_isMDependentSeq`: positive semidefiniteness
  of the Hoeffding–Robbins asymptotic covariance matrix, paired with the multivariate CLT
  `tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian_of_isMDependentSeq`.
* `ProbabilityTheory.exists_mDependent_clt_witness`: concrete `1`-dependent moving-sum Rademacher
  witness on `ℕ → ℝ` converging to `gaussianReal 0 4` while failing `0`-dependence.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Block Mutual Independence, Second-Moment Bounds, and Sliding Windows -/

section BlocksAndWindows

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

private lemma memLp_two_of_ae_abs_le {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {M : ℝ}
    (hmeas : AEMeasurable Y P) (hbdd : ∀ᵐ ω ∂P, |Y ω| ≤ M) : MemLp Y 2 P :=
  (memLp_top_of_bound hmeas.aestronglyMeasurable M
    (hbdd.mono fun _ hω ↦ by rwa [Real.norm_eq_abs])).mono_exponent le_top

private lemma integral_sq_le_sq_of_ae_abs_le {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    {M : ℝ} (hmeas : AEMeasurable Y P) (hM : 0 ≤ M) (hbdd : ∀ᵐ ω ∂P, |Y ω| ≤ M) :
    ∫ ω, Y ω ^ 2 ∂P ≤ M ^ 2 := by
  have hLp : MemLp Y 2 P := memLp_two_of_ae_abs_le hmeas hbdd
  refine (integral_mono_ae hLp.integrable_sq (integrable_const (M ^ 2)) ?_).trans_eq (by simp)
  exact hbdd.mono fun ω hω ↦ sq_le_sq.mpr (by rwa [abs_of_nonneg hM] : |Y ω| ≤ |M|)

private lemma integral_sum_sq_eq_sum_integral_sq {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {Y : ι → Ω → ℝ} (hind : iIndepFun (fun i : s ↦ Y i.1) P) (hLp : ∀ i ∈ s, MemLp (Y i) 2 P)
    (hmean : ∀ i ∈ s, ∫ ω, Y i ω ∂P = 0) :
    ∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂P = ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂P := by
  classical
  have hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ Y i ω * Y j ω) P :=
    fun i hi j hj ↦ (hLp i hi).integrable_mul (hLp j hj)
  have hpt : (fun ω ↦ (∑ i ∈ s, Y i ω) ^ 2) = fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, Y i ω * Y j ω := by
    ext ω; rw [sq, Finset.sum_mul_sum]
  rw [hpt, integral_finsetSum s fun i hi ↦ integrable_finsetSum s fun j hj ↦ hint i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum s fun j hj ↦ hint i hi j hj, ← Finset.add_sum_erase s _ hi]
  have hdiag : ∫ ω, Y i ω * Y i ω ∂P = ∫ ω, Y i ω ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun _ ↦ (sq _).symm)
  have hoff : ∑ j ∈ s.erase i, ∫ ω, Y i ω * Y j ω ∂P = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjs : j ∈ s := (Finset.mem_erase.mp hj).2
    have hij_ind : IndepFun (Y i) (Y j) P :=
      hind.indepFun (i := ⟨i, hi⟩) (j := ⟨j, hjs⟩) fun h_eq ↦ hji (congrArg Subtype.val h_eq).symm
    have hmul := hij_ind.integral_mul_eq_mul_integral
      (hLp i hi).aestronglyMeasurable (hLp j hjs).aestronglyMeasurable
    change ∫ ω, (Y i * Y j) ω ∂P = 0
    rw [hmul, hmean i hi, zero_mul]
  rw [hdiag, hoff, add_zero]

/-- **Block mutual independence for `IsMDependent`**: on a probability space, for any family of
finite index blocks `S : ι → Finset (Fin d)` whose distinct blocks are pairwise separated by more
than `m₀`, the block coordinate tuples `ω ↦ (X i ω)_{i ∈ S r}` are mutually independent. -/
theorem IsMDependent.iIndepFun_blocks {ι : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {m₀ d : ℕ} {X : Fin d → Ω → α} (h : IsMDependent P m₀ X) (S : ι → Finset (Fin d))
    (hsep : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ i ∈ S r₁, ∀ j ∈ S r₂, m₀ < ((i : ℤ) - (j : ℤ)).natAbs) :
    iIndepFun (fun r ω (i : S r) ↦ X i.1 ω) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T sets hsets
  induction T using Finset.induction_on with
  | empty => simp
  | @insert r₀ U hr₀ ih =>
    let A : Finset (Fin d) := S r₀
    let B : Finset (Fin d) := U.biUnion S
    have hAB : ∀ i ∈ A, ∀ j ∈ B, m₀ < ((i : ℤ) - (j : ℤ)).natAbs := by
      intro i hi j hj
      rcases Finset.mem_biUnion.mp hj with ⟨r, hrU, hjr⟩
      exact hsep r₀ r (fun h_eq ↦ hr₀ (h_eq ▸ hrU)) i hi j hjr
    let Er : ι → Set (B → α) := fun r ↦
      ⋂ (hr : r ∈ U),
        (fun (g : B → α) (i : S r) ↦ g ⟨i.1, Finset.mem_biUnion.mpr ⟨r, hr, i.2⟩⟩) ⁻¹' sets r
    have hEr_meas : ∀ r ∈ U, MeasurableSet (Er r) := fun r _ ↦
      MeasurableSet.iInter fun hr ↦
        (Measurable.of_eval fun i : S r ↦
          measurable_pi_apply (⟨i.1, Finset.mem_biUnion.mpr ⟨r, hr, i.2⟩⟩ : B))
          (hsets r (Finset.mem_insert_of_mem hr))
    let EB : Set (B → α) := ⋂ r ∈ U, Er r
    have hEB_meas : MeasurableSet EB := Finset.measurableSet_biInter U hEr_meas
    have hEB_pre : (fun ω (j : B) ↦ X j.1 ω) ⁻¹' EB =
        ⋂ r ∈ U, (fun ω (i : S r) ↦ X i.1 ω) ⁻¹' sets r := by ext ω; simp [EB, Er]
    have hinter : (⋂ r ∈ insert r₀ U, (fun ω (i : S r) ↦ X i.1 ω) ⁻¹' sets r) =
        (fun ω (i : A) ↦ X i.1 ω) ⁻¹' sets r₀ ∩ (fun ω (j : B) ↦ X j.1 ω) ⁻¹' EB := by
      rw [hEB_pre]; ext ω; simp [A]
    rw [hinter, Finset.prod_insert hr₀,
      (h.indepFun_finset hAB).measure_inter_preimage_eq_mul (sets r₀) EB
        (hsets r₀ (Finset.mem_insert_self r₀ U)) hEB_meas,
      hEB_pre, ih (fun r hr ↦ hsets r (Finset.mem_insert_of_mem hr))]

/-- Measurable functionals of pairwise `> m₀`-separated finite blocks of an `m₀`-dependent family
are mutually independent. -/
theorem IsMDependent.iIndepFun_blocks_comp {ι : Type*} {γ : ι → Type*}
    [∀ r, MeasurableSpace (γ r)] {P : Measure Ω} [IsProbabilityMeasure P] {m₀ d : ℕ}
    {X : Fin d → Ω → α} (h : IsMDependent P m₀ X) (S : ι → Finset (Fin d))
    (hsep : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ i ∈ S r₁, ∀ j ∈ S r₂, m₀ < ((i : ℤ) - (j : ℤ)).natAbs)
    {f : (r : ι) → (S r → α) → γ r} (hf : ∀ r, Measurable (f r)) :
    iIndepFun (fun r ω ↦ f r (fun i : S r ↦ X i.1 ω)) P := by
  have hblk := h.iIndepFun_blocks S hsep
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hblk ⊢
  intro T sets hsets
  exact hblk T fun r hr ↦ hf r (hsets r hr)

/-- Coordinates separated by more than `m₀` in a square-integrable `m₀`-dependent family have zero
covariance. -/
theorem IsMDependent.covariance_eq_zero_of_gt {P : Measure Ω}
    {m₀ d : ℕ} {X : Fin d → Ω → ℝ} (h : IsMDependent P m₀ X) {i j : Fin d}
    (hij : m₀ < ((i : ℤ) - (j : ℤ)).natAbs) (hXi : MemLp (X i) 2 P) (hXj : MemLp (X j) 2 P) :
    cov[X i, X j; P] = 0 :=
  (h.indepFun hij).covariance_eq_zero hXi hXj

/-- Coordinates separated by more than `m₀` in an `m₀`-dependent family have factorized product
expectation. -/
theorem IsMDependent.integral_mul_eq_mul_integral_of_gt {P : Measure Ω}
    {m₀ d : ℕ} {X : Fin d → Ω → ℝ} (h : IsMDependent P m₀ X) {i j : Fin d}
    (hij : m₀ < ((i : ℤ) - (j : ℤ)).natAbs) (hXi : AEStronglyMeasurable (X i) P)
    (hXj : AEStronglyMeasurable (X j) P) :
    ∫ ω, X i ω * X j ω ∂P = (∫ ω, X i ω ∂P) * (∫ ω, X j ω ∂P) :=
  (h.indepFun hij).integral_mul_eq_mul_integral hXi hXj

/-- Coordinates separated by more than `m₀` in an `m₀`-dependent family are orthogonal in `L²`
whenever either coordinate has expectation zero. -/
theorem IsMDependent.integral_mul_eq_zero_of_gt {P : Measure Ω}
    {m₀ d : ℕ} {X : Fin d → Ω → ℝ} (h : IsMDependent P m₀ X) {i j : Fin d}
    (hij : m₀ < ((i : ℤ) - (j : ℤ)).natAbs) (hXi : AEStronglyMeasurable (X i) P)
    (hXj : AEStronglyMeasurable (X j) P)
    (hmean : ∫ ω, X i ω ∂P = 0 ∨ ∫ ω, X j ω ∂P = 0) :
    ∫ ω, X i ω * X j ω ∂P = 0 := by
  rw [h.integral_mul_eq_mul_integral_of_gt hij hXi hXj]
  rcases hmean with hi | hj
  · rw [hi, zero_mul]
  · rw [hj, mul_zero]

/-- **Sharp `(m₀ + 1)` sum second-moment bound for centered `m₀`-dependent families**: partitioning
`Fin d` into `m₀ + 1` mutually independent residue classes bounds `∫ (∑ i, X i)^2 ∂P` by
`(m₀ + 1) * ∑ i, ∫ (X i)^2 ∂P`. -/
theorem IsMDependent.integral_sum_sq_le_mul_add_one {P : Measure Ω} [IsProbabilityMeasure P]
    {m₀ d : ℕ} {X : Fin d → Ω → ℝ} (h : IsMDependent P m₀ X) (hLp : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) :
    ∫ ω, (∑ i : Fin d, X i ω) ^ 2 ∂P ≤ ((m₀ : ℝ) + 1) * ∑ i : Fin d, ∫ ω, X i ω ^ 2 ∂P := by
  let C : Fin (m₀ + 1) → Finset (Fin d) :=
    fun r ↦ Finset.univ.filter (fun k : Fin d ↦ k.1 % (m₀ + 1) = r.1)
  have hC_eq : ∀ r : Fin (m₀ + 1),
      Finset.univ.filter
        (fun k : Fin d ↦
          (⟨k.1 % (m₀ + 1), Nat.mod_lt _ (Nat.succ_pos m₀)⟩ : Fin (m₀ + 1)) = r) = C r := by
    intro r; ext k; simp [C, Fin.ext_iff]
  have hpart : ∀ ω, ∑ i : Fin d, X i ω = ∑ r : Fin (m₀ + 1), ∑ i ∈ C r, X i ω := by
    intro ω
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun k : Fin d ↦ (⟨k.1 % (m₀ + 1), Nat.mod_lt _ (Nat.succ_pos m₀)⟩ : Fin (m₀ + 1)))
      (fun _ _ ↦ Finset.mem_univ _)]
    simp_rw [hC_eq]
  have hcs : ∀ ω, (∑ i : Fin d, X i ω) ^ 2 ≤
      ((m₀ : ℝ) + 1) * ∑ r : Fin (m₀ + 1), (∑ i ∈ C r, X i ω) ^ 2 := fun ω ↦ by
    rw [hpart ω]
    simpa [Nat.cast_add, Nat.cast_one] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m₀ + 1)))
        (fun _ ↦ (1 : ℝ)) (fun r ↦ ∑ i ∈ C r, X i ω)
  have hsum_Lp : MemLp (fun ω ↦ ∑ i : Fin d, X i ω) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ hLp i
  have hCr_Lp : ∀ r, MemLp (fun ω ↦ ∑ i ∈ C r, X i ω) 2 P :=
    fun r ↦ memLp_finsetSum (C r) fun i _ ↦ hLp i
  refine (integral_mono hsum_Lp.integrable_sq
    ((integrable_finsetSum Finset.univ fun r _ ↦ (hCr_Lp r).integrable_sq).const_mul
      ((m₀ : ℝ) + 1)) hcs).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦ (hCr_Lp r).integrable_sq]
  congr 1
  have hCr_eq : ∀ r : Fin (m₀ + 1),
      ∫ ω, (∑ i ∈ C r, X i ω) ^ 2 ∂P = ∑ i ∈ C r, ∫ ω, X i ω ^ 2 ∂P := fun r ↦
    integral_sum_sq_eq_sum_integral_sq (C r) (h.iIndepFun_mod r)
      (fun i _ ↦ hLp i) (fun i _ ↦ hmean i)
  simp_rw [hCr_eq, ← hC_eq]
  exact Finset.sum_fiberwise_of_maps_to
    (g := fun k : Fin d ↦ (⟨k.1 % (m₀ + 1), Nat.mod_lt _ (Nat.succ_pos m₀)⟩ : Fin (m₀ + 1)))
    (fun _ _ ↦ Finset.mem_univ _) _

/-- **Sum second-moment bound for centered `m₀`-dependent families**: if `X` is `m₀`-dependent,
square-integrable, and centered under `P`, then
`∫ ω, (∑ i, X i ω)^2 ∂P ≤ (2 * m₀ + 1) * ∑ i, ∫ ω, (X i ω)^2 ∂P`. -/
theorem IsMDependent.integral_sum_sq_le {P : Measure Ω} [IsProbabilityMeasure P] {m₀ d : ℕ}
    {X : Fin d → Ω → ℝ} (h : IsMDependent P m₀ X) (hLp : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) :
    ∫ ω, (∑ i : Fin d, X i ω) ^ 2 ∂P ≤ (2 * (m₀ : ℝ) + 1) * ∑ i : Fin d, ∫ ω, X i ω ^ 2 ∂P :=
  (h.integral_sum_sq_le_mul_add_one hLp hmean).trans <|
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) m₀])
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Bounded sum second-moment inequality for centered `m₀`-dependent families**: when each `X i`
is a.e. bounded in absolute value by `M ≥ 0`, `∫ (∑ i, X i)^2 ∂P ≤ (2 * m₀ + 1) * d * M^2`. -/
theorem IsMDependent.integral_sum_sq_le_of_ae_abs_le {P : Measure Ω} [IsProbabilityMeasure P]
    {m₀ d : ℕ} {X : Fin d → Ω → ℝ} {M : ℝ} (h : IsMDependent P m₀ X)
    (hmeas : ∀ i, AEMeasurable (X i) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hM : 0 ≤ M)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ M) :
    ∫ ω, (∑ i : Fin d, X i ω) ^ 2 ∂P ≤ (2 * (m₀ : ℝ) + 1) * (d : ℝ) * M ^ 2 := by
  have hLp : ∀ i, MemLp (X i) 2 P := fun i ↦ memLp_two_of_ae_abs_le (hmeas i) (hbdd i)
  refine (h.integral_sum_sq_le hLp hmean).trans ?_
  have hsum_le : ∑ i : Fin d, ∫ ω, X i ω ^ 2 ∂P ≤ (d : ℝ) * M ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦
      integral_sq_le_sq_of_ae_abs_le (hmeas i) hM (hbdd i)).trans_eq (by simp)
  have hfac := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 2 * (m₀ : ℝ) + 1 by positivity)
  linarith

/-- **Sliding-window `(m₀ + 1)`-dependence construction**: measurable functions applied to length
`m₀ + 1` windows `(Z i, Z (i + 1), …, Z (i + m₀))` of mutually independent innovations
`Z : Fin (d + m₀) → Ω → α` form an `m₀`-dependent family. -/
theorem isMDependent_window_of_iIndepFun {P : Measure Ω} {m₀ d : ℕ}
    {Z : Fin (d + m₀) → Ω → α} (hind : iIndepFun Z P) (hZ : ∀ k, AEMeasurable (Z k) P)
    {f : Fin d → (Fin (m₀ + 1) → α) → β} (hf : ∀ i, Measurable (f i)) :
    IsMDependent P m₀
      (fun (i : Fin d) ω ↦ f i (fun s : Fin (m₀ + 1) ↦ Z ⟨i.1 + s.1, by omega⟩ ω)) := by
  classical
  refine isMDependent_iff.mpr fun A B hsep ↦ ?_
  let win : Fin d → Finset (Fin (d + m₀)) := fun i ↦
    Finset.univ.image fun s : Fin (m₀ + 1) ↦ (⟨i.1 + s.1, by omega⟩ : Fin (d + m₀))
  let A' : Finset (Fin (d + m₀)) := A.biUnion win
  let B' : Finset (Fin (d + m₀)) := B.biUnion win
  have hdisj : Disjoint A' B' := by
    refine Finset.disjoint_left.mpr fun k hkA hkB ↦ ?_
    rcases Finset.mem_biUnion.mp hkA with ⟨i, hiA, hki⟩
    rcases Finset.mem_image.mp hki with ⟨s, _, rfl⟩
    rcases Finset.mem_biUnion.mp hkB with ⟨j, hjB, hkj⟩
    rcases Finset.mem_image.mp hkj with ⟨t, _, htk⟩
    have hval : j.1 + t.1 = i.1 + s.1 := Fin.mk.inj htk
    have hgt := hsep i hiA j hjB
    omega
  have hindAB := hind.indepFun_finset₀ A' B' hdisj hZ
  have hmemA : ∀ (i : A) (s : Fin (m₀ + 1)), (⟨i.1.1 + s.1, by omega⟩ : Fin (d + m₀)) ∈ A' :=
    fun i s ↦ Finset.mem_biUnion.mpr ⟨i.1, i.2, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩
  have hmemB : ∀ (j : B) (t : Fin (m₀ + 1)), (⟨j.1.1 + t.1, by omega⟩ : Fin (d + m₀)) ∈ B' :=
    fun j t ↦ Finset.mem_biUnion.mpr ⟨j.1, j.2, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
  exact hindAB.comp
    (Measurable.of_eval fun i : A ↦ (hf i.1).comp
      (Measurable.of_eval fun s : Fin (m₀ + 1) ↦ measurable_pi_apply ⟨_, hmemA i s⟩))
    (Measurable.of_eval fun j : B ↦ (hf j.1).comp
      (Measurable.of_eval fun t : Fin (m₀ + 1) ↦ measurable_pi_apply ⟨_, hmemB j t⟩))

/-- **Adjacent-pair `1`-dependence construction**: applying jointly measurable binary maps to
adjacent pairs `(Z i.castSucc, Z i.succ)` of mutually independent innovations
`Z : Fin (d + 1) → Ω → α` yields a `1`-dependent family. -/
theorem isMDependent_adjPair_of_iIndepFun {P : Measure Ω} {d : ℕ}
    {Z : Fin (d + 1) → Ω → α} (hind : iIndepFun Z P) (hZ : ∀ k, AEMeasurable (Z k) P)
    {f : Fin d → α → α → β} (hf : ∀ i, Measurable (Function.uncurry (f i))) :
    IsMDependent P 1 (fun (i : Fin d) ω ↦ f i (Z i.castSucc ω) (Z i.succ ω)) := by
  let F : Fin d → (Fin 2 → α) → β :=
    fun i ↦ Function.uncurry (f i) ∘ fun w : Fin 2 → α ↦ (w 0, w 1)
  have hF : ∀ i, Measurable (F i) := fun i ↦
    (hf i).comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  refine (isMDependent_window_of_iIndepFun (m₀ := 1) hind hZ hF).congr fun i ↦ .of_forall fun ω ↦ ?_
  dsimp only [F, Function.comp_apply]
  rw [Function.uncurry_apply_pair]
  congr 1

end BlocksAndWindows

/-! ### 2. Bernstein Block-Splitting Characteristic-Function Bounds and Triangular-Array CLT -/

section BlockSplittingCharFun

private lemma norm_exp_ofReal_mul_I_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  rw [mul_comm (x : ℂ) Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (zero_lt_two' ℝ)]
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (zero_lt_two' ℝ)] at hsin
  linarith

private lemma norm_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖Complex.exp (-(x : ℂ)) - Complex.exp (-(y : ℂ))‖ ≤ |x - y| := by
  wlog hle : x ≤ y generalizing x y
  · rw [norm_sub_rev, abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hle)
  have hcast : Complex.exp (-(x : ℂ)) - Complex.exp (-(y : ℂ)) =
      ((Real.exp (-x) - Real.exp (-y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_neg]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hexp_le : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hexp_le), abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 1 - Real.exp (x - y) ≤ y - x := by linarith [Real.add_one_le_exp (x - y)]
  have h3 : 0 ≤ 1 - Real.exp (x - y) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hfact : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (x - y)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  rw [hfact]
  exact (mul_le_mul_of_nonneg_right h1 h3).trans (by simpa using h2)

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Ω → ℝ} (hV : MemLp V 2 P) :
    ∫ ω, |V ω| ∂P ≤ √(∫ ω, V ω ^ 2 ∂P) := by
  set s : ℝ := √(∫ ω, V ω ^ 2 ∂P)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = ∫ ω, V ω ^ 2 ∂P := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let r : ℝ := s + δ
  have hr_pos : 0 < r := by positivity
  have hpt : ∀ ω, |V ω| ≤ (V ω ^ 2 + r ^ 2) / (2 * r) := fun ω ↦ by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|V ω| - r), sq_abs (V ω)]
  have hint_rhs : Integrable (fun ω ↦ (V ω ^ 2 + r ^ 2) / (2 * r)) P :=
    (hV.integrable_sq.add (integrable_const (r ^ 2))).div_const (2 * r)
  have hle : ∫ ω, |V ω| ∂P ≤ ((∫ ω, V ω ^ 2 ∂P) + r ^ 2) / (2 * r) := by
    refine (integral_mono (hV.integrable one_le_two).abs hint_rhs hpt).trans_eq ?_
    rw [integral_div, integral_add hV.integrable_sq (integrable_const (r ^ 2)),
      integral_const, probReal_univ, one_smul]
  refine hle.trans_lt ?_
  rw [← hs_sq, div_lt_iff₀ (by positivity)]
  dsimp only [r]; nlinarith

private lemma abs_integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    |∫ ω, U ω * V ω ∂P| ≤ √(∫ ω, U ω ^ 2 ∂P) * √(∫ ω, V ω ^ 2 ∂P) := by
  set su : ℝ := √(∫ ω, U ω ^ 2 ∂P)
  set sv : ℝ := √(∫ ω, V ω ^ 2 ∂P)
  have hsu_nn : 0 ≤ su := Real.sqrt_nonneg _
  have hsv_nn : 0 ≤ sv := Real.sqrt_nonneg _
  have hsu_sq : su ^ 2 = ∫ ω, U ω ^ 2 ∂P := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsv_sq : sv ^ 2 = ∫ ω, V ω ^ 2 ∂P := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have habs_le : |∫ ω, U ω * V ω ∂P| ≤ ∫ ω, |U ω * V ω| ∂P :=
    (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun _ ↦ Real.norm_eq_abs _))
  refine habs_le.trans (le_of_forall_pos_lt_add fun δ hδ ↦ ?_)
  let η : ℝ := min (1 / 2) (δ / (2 * (su + sv + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_δ : η * (2 * (su + sv + 1)) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let a : ℝ := su + η
  let b : ℝ := sv + η
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hpt : ∀ ω, |U ω * V ω| ≤ (a * b / 2) * (U ω ^ 2 / a ^ 2 + V ω ^ 2 / b ^ 2) := fun ω ↦ by
    have h1 : 2 * (|U ω * V ω| * (a * b)) ≤ U ω ^ 2 * b ^ 2 + V ω ^ 2 * a ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|U ω| * b - |V ω| * a), sq_abs (U ω), sq_abs (V ω)]
    have h2 : (a * b / 2) * (U ω ^ 2 / a ^ 2 + V ω ^ 2 / b ^ 2) =
        (U ω ^ 2 * b ^ 2 + V ω ^ 2 * a ^ 2) / (2 * (a * b)) := by field_simp
    rw [h2, le_div_iff₀ (by positivity)]; linarith
  have hint_rhs :
      Integrable (fun ω ↦ (a * b / 2) * (U ω ^ 2 / a ^ 2 + V ω ^ 2 / b ^ 2)) P :=
    ((hU.integrable_sq.div_const (a ^ 2)).add (hV.integrable_sq.div_const (b ^ 2))).const_mul _
  have hint_int : ∫ ω, |U ω * V ω| ∂P ≤
      (a * b / 2) * ((∫ ω, U ω ^ 2 ∂P) / a ^ 2 + (∫ ω, V ω ^ 2 ∂P) / b ^ 2) := by
    refine (integral_mono (hU.integrable_mul hV).abs hint_rhs hpt).trans_eq ?_
    rw [integral_const_mul, integral_add (hU.integrable_sq.div_const _)
      (hV.integrable_sq.div_const _), integral_div, integral_div]
  have hqa : (∫ ω, U ω ^ 2 ∂P) / a ^ 2 ≤ 1 := by
    rw [← hsu_sq, div_le_one (sq_pos_of_pos ha)]; nlinarith
  have hqb : (∫ ω, V ω ^ 2 ∂P) / b ^ 2 ≤ 1 := by
    rw [← hsv_sq, div_le_one (sq_pos_of_pos hb)]; nlinarith
  have hprod_le :
      (a * b / 2) * ((∫ ω, U ω ^ 2 ∂P) / a ^ 2 + (∫ ω, V ω ^ 2 ∂P) / b ^ 2) ≤ a * b := by
    have := mul_le_mul_of_nonneg_left (add_le_add hqa hqb) (show 0 ≤ a * b / 2 by positivity)
    linarith
  have hab_lt : a * b < su * sv + δ := by dsimp only [a, b]; nlinarith
  linarith

private lemma norm_charFun_add_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) (t : ℝ) :
    ‖charFun (P.map (fun ω ↦ U ω + V ω)) t - charFun (P.map U) t‖ ≤
      |t| * √(∫ ω, V ω ^ 2 ∂P) := by
  let φ : ℝ → ℂ := fun x ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hcharUV : charFun (P.map (fun ω ↦ U ω + V ω)) t = ∫ ω, φ (U ω + V ω) ∂P := by
    rw [charFun_apply_real]
    exact integral_map (hU.aemeasurable.add hV.aemeasurable) hφ_cont.aestronglyMeasurable
  have hcharU : charFun (P.map U) t = ∫ ω, φ (U ω) ∂P := by
    rw [charFun_apply_real]
    exact integral_map hU.aemeasurable hφ_cont.aestronglyMeasurable
  have hφ_norm : ∀ x : ℝ, ‖φ x‖ = 1 := fun x ↦ by
    dsimp only [φ]
    rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (t * x)
  have hintUV : Integrable (fun ω ↦ φ (U ω + V ω)) P :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (hφ_cont.comp_aestronglyMeasurable (hU.aestronglyMeasurable.add hV.aestronglyMeasurable))
      (.of_forall fun ω ↦ (hφ_norm _).le)
  have hintU : Integrable (fun ω ↦ φ (U ω)) P :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (hφ_cont.comp_aestronglyMeasurable hU.aestronglyMeasurable)
      (.of_forall fun ω ↦ (hφ_norm _).le)
  rw [hcharUV, hcharU, ← integral_sub hintUV hintU]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ ω, ‖φ (U ω + V ω) - φ (U ω)‖ ≤ |t| * |V ω| := fun ω ↦ by
    have hsplit : φ (U ω + V ω) - φ (U ω) =
        φ (U ω) * (Complex.exp (((t * V ω : ℝ) : ℂ) * Complex.I) - 1) := by
      dsimp only [φ]
      rw [mul_sub, mul_one, ← Complex.exp_add]
      refine congrArg (· - _) (congrArg Complex.exp ?_)
      push_cast; ring
    rw [hsplit, norm_mul, hφ_norm (U ω), one_mul, ← abs_mul]
    exact norm_exp_ofReal_mul_I_sub_one_le (t * V ω)
  refine (integral_mono (hintUV.sub hintU).norm ((hV.integrable one_le_two).abs.const_mul |t|)
    hpt).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_integral_sq hV) (abs_nonneg t)

private lemma norm_charFun_map_sub_exp_le_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {B : ℝ} (hmeas : AEMeasurable Y P)
    (hmean : ∫ ω, Y ω ∂P = 0) (hB : 0 ≤ B) (hbdd : ∀ᵐ ω ∂P, |Y ω| ≤ B) (t : ℝ) :
    ‖charFun (P.map Y) t - Complex.exp (-(t ^ 2 * (∫ ω, Y ω ^ 2 ∂P) / 2))‖ ≤
      |t| ^ 3 * B * (∫ ω, Y ω ^ 2 ∂P) / 6 + t ^ 4 * (∫ ω, Y ω ^ 2 ∂P) ^ 2 / 8 := by
  have hLp : MemLp Y 2 P := memLp_two_of_ae_abs_le hmeas hbdd
  set τ : ℝ := ∫ ω, Y ω ^ 2 ∂P
  have hτ_nn : 0 ≤ τ := integral_nonneg fun _ ↦ sq_nonneg _
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let η : ℝ := δ / (|t| ^ 3 * τ + 1)
  have hη : 0 < η := by positivity
  have hε : 0 < B + η := by positivity
  have hnull : P {ω | B + η < |Y ω|} = 0 :=
    measure_mono_null (fun ω (hω : B + η < |Y ω|) ↦ show ¬ |Y ω| ≤ B by linarith)
      (ae_iff.mp hbdd)
  have htail : ∫ ω in {ω | B + η < |Y ω|}, Y ω ^ 2 ∂P = 0 := by
    rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
  have hstep := norm_charFun_map_sub_exp_le hLp hmean t hε
  rw [htail, mul_zero, add_zero] at hstep
  refine hstep.trans_lt ?_
  have hη_mul : η * (|t| ^ 3 * τ + 1) = δ := div_mul_cancel₀ δ (by positivity)
  nlinarith [show 0 ≤ η by positivity, show 0 ≤ |t| ^ 3 * τ by positivity]

private lemma integral_finset_subsum_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m₀ : ℕ} {X : Fin d → Ω → ℝ} {M : ℝ}
    (hdep : IsMDependent P m₀ X) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hM : 0 ≤ M) (hbdd : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ M)
    (A : Finset (Fin d)) :
    ∫ ω, (∑ i ∈ A, X i ω) ^ 2 ∂P ≤ ((m₀ : ℝ) + 1) * (A.card : ℝ) * M ^ 2 := by
  classical
  have hLp : ∀ i, MemLp (X i) 2 P := fun i ↦ memLp_two_of_ae_abs_le (hmeas i) (hbdd i)
  let XA : Fin d → Ω → ℝ := fun i ω ↦ if i ∈ A then X i ω else 0
  have hXA_dep : IsMDependent P m₀ XA :=
    hdep.comp (f := fun i x ↦ if i ∈ A then x else 0) fun i ↦ by
      by_cases hi : i ∈ A
      · simp only [hi, ↓reduceIte]; exact measurable_id
      · simp only [hi, ↓reduceIte]; exact measurable_const
  have hXA_Lp : ∀ i, MemLp (XA i) 2 P := fun i ↦ by
    by_cases hi : i ∈ A
    · simpa [XA, hi] using hLp i
    · simp only [XA, hi, ↓reduceIte]; exact memLp_const (0 : ℝ)
  have hXA_mean : ∀ i, ∫ ω, XA i ω ∂P = 0 := fun i ↦ by
    by_cases hi : i ∈ A <;> simp [XA, hi, hmean i]
  have hsum_XA : ∫ ω, (∑ i ∈ A, X i ω) ^ 2 ∂P = ∫ ω, (∑ i : Fin d, XA i ω) ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only [XA]; simp)
  rw [hsum_XA]
  refine (hXA_dep.integral_sum_sq_le_mul_add_one hXA_Lp hXA_mean).trans ?_
  have hA_sum : ∑ i : Fin d, ∫ ω, XA i ω ^ 2 ∂P ≤ (A.card : ℝ) * M ^ 2 := by
    have h1 : ∑ i : Fin d, ∫ ω, XA i ω ^ 2 ∂P = ∑ i ∈ A, ∫ ω, X i ω ^ 2 ∂P := by
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_; simp [XA, hi]
      · intro i _ hi; simp [XA, hi]
    rw [h1]
    exact (Finset.sum_le_sum fun i _ ↦
      integral_sq_le_sq_of_ae_abs_le (hmeas i) hM (hbdd i)).trans_eq (by simp)
  have hfac := mul_le_mul_of_nonneg_left hA_sum (show (0 : ℝ) ≤ (m₀ : ℝ) + 1 by positivity)
  linarith

private lemma norm_exp_sq_diff_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} {A B : ℝ} (hU_Lp : MemLp U 2 P)
    (hV_Lp : MemLp V 2 P) (hU_sq : ∫ ω, U ω ^ 2 ∂P ≤ A) (hV_sq : ∫ ω, V ω ^ 2 ∂P ≤ B)
    (t : ℝ) :
    ‖Complex.exp (-(t ^ 2 * (∫ ω, U ω ^ 2 ∂P) / 2)) -
        Complex.exp (-(t ^ 2 * (∫ ω, (U ω + V ω) ^ 2 ∂P) / 2))‖ ≤
      (t ^ 2 / 2) * (2 * √A * √B + B) := by
  have hcast_exp : ∀ s : ℝ, Complex.exp (-(t ^ 2 * (s : ℂ) / 2)) =
      Complex.exp (-((t ^ 2 * s / 2 : ℝ) : ℂ)) := fun s ↦ by push_cast; ring_nf
  rw [hcast_exp (∫ ω, U ω ^ 2 ∂P), hcast_exp (∫ ω, (U ω + V ω) ^ 2 ∂P)]
  have hnn1 : 0 ≤ t ^ 2 * (∫ ω, U ω ^ 2 ∂P) / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg t) (integral_nonneg fun _ ↦ sq_nonneg _)) (by norm_num)
  have hnn2 : 0 ≤ t ^ 2 * (∫ ω, (U ω + V ω) ^ 2 ∂P) / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg t) (integral_nonneg fun _ ↦ sq_nonneg _)) (by norm_num)
  refine (norm_exp_neg_sub_exp_neg_le hnn1 hnn2).trans ?_
  have hsub_eq : t ^ 2 * (∫ ω, U ω ^ 2 ∂P) / 2 - t ^ 2 * (∫ ω, (U ω + V ω) ^ 2 ∂P) / 2 =
      -(t ^ 2 / 2) * ((∫ ω, (U ω + V ω) ^ 2 ∂P) - ∫ ω, U ω ^ 2 ∂P) := by ring
  rw [hsub_eq, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hUV_sq : Integrable (fun ω ↦ (U ω + V ω) ^ 2) P := (hU_Lp.add hV_Lp).integrable_sq
  have hUV_mul : Integrable (fun ω ↦ U ω * V ω) P := hU_Lp.integrable_mul hV_Lp
  have hdiff_int : (∫ ω, (U ω + V ω) ^ 2 ∂P) - ∫ ω, U ω ^ 2 ∂P =
      2 * (∫ ω, U ω * V ω ∂P) + ∫ ω, V ω ^ 2 ∂P := by
    rw [← integral_sub hUV_sq hU_Lp.integrable_sq]
    have halg : (fun ω ↦ (U ω + V ω) ^ 2 - U ω ^ 2) =
        fun ω ↦ 2 * (U ω * V ω) + V ω ^ 2 := by ext ω; ring
    rw [halg, integral_add (hUV_mul.const_mul 2) hV_Lp.integrable_sq, integral_const_mul]
  rw [hdiff_int]
  have hV2_nn : 0 ≤ ∫ ω, V ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg (V ω)
  have habs_add : |2 * (∫ ω, U ω * V ω ∂P) + ∫ ω, V ω ^ 2 ∂P| ≤
      2 * |∫ ω, U ω * V ω ∂P| + ∫ ω, V ω ^ 2 ∂P := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (zero_lt_two' ℝ), abs_of_nonneg hV2_nn]
  have hcs_uv : |∫ ω, U ω * V ω ∂P| ≤ √A * √B :=
    (abs_integral_mul_le_sqrt_mul_sqrt hU_Lp hV_Lp).trans
      (mul_le_mul (Real.sqrt_le_sqrt hU_sq) (Real.sqrt_le_sqrt hV_sq)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  linarith

/-- **Quantitative Bernstein block-splitting characteristic-function bound**: for any probability
space `(Ω, P)`, sample size `d`, dependence lag `m₀`, block period `b > m₀`, uniform bound `M ≥ 0`,
and centered `m₀`-dependent family `X : Fin d → Ω → ℝ` with `|X i| ≤ M` `P`-a.e., the distance
between the characteristic function of `∑ i, X i` and `exp(-t^2 * E[(∑ i, X i)^2] / 2)` is bounded
by an explicit deterministic function of `(d, m₀, b, M, t)` independent of `P` and `X`. -/
theorem IsMDependent.norm_charFun_sum_sub_exp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m₀ b : ℕ} {X : Fin d → Ω → ℝ} {M : ℝ}
    (hdep : IsMDependent P m₀ X) (hb : m₀ < b) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hM : 0 ≤ M) (hbdd : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ M) (t : ℝ) :
    ‖charFun (P.map (fun ω ↦ ∑ i : Fin d, X i ω)) t -
        Complex.exp (-(t ^ 2 * (∫ ω, (∑ i : Fin d, X i ω) ^ 2 ∂P) / 2))‖ ≤
      |t| * √(((m₀ : ℝ) + 1) * (m₀ : ℝ) * ((d : ℝ) * M ^ 2 / (b : ℝ) + M ^ 2)) +
        |t| ^ 3 * ((m₀ : ℝ) + 1) * (b : ℝ) * ((d : ℝ) * M ^ 2) * M / 6 +
        t ^ 4 * ((m₀ : ℝ) + 1) ^ 2 * (b : ℝ) * ((d : ℝ) * M ^ 2) * M ^ 2 / 8 +
        (t ^ 2 / 2) *
          (2 * √(((m₀ : ℝ) + 1) * ((d : ℝ) * M ^ 2)) *
              √(((m₀ : ℝ) + 1) * (m₀ : ℝ) * ((d : ℝ) * M ^ 2 / (b : ℝ) + M ^ 2)) +
            ((m₀ : ℝ) + 1) * (m₀ : ℝ) * ((d : ℝ) * M ^ 2 / (b : ℝ) + M ^ 2)) := by
  classical
  have hb_pos : 0 < b := by omega
  have hLp : ∀ i, MemLp (X i) 2 P := fun i ↦ memLp_two_of_ae_abs_le (hmeas i) (hbdd i)
  let Ibig : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ i.1 % b + m₀ < b)
  let Irem : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ ¬ (i.1 % b + m₀ < b))
  let q : ℕ := d / b + 1
  let S : Fin q → Finset (Fin d) :=
    fun r ↦ Finset.univ.filter (fun i : Fin d ↦ i.1 / b = r.1 ∧ i.1 % b + m₀ < b)
  let B : Fin q → Ω → ℝ := fun r ω ↦ ∑ i ∈ S r, X i ω
  let U : Ω → ℝ := fun ω ↦ ∑ r : Fin q, B r ω
  let V : Ω → ℝ := fun ω ↦ ∑ i ∈ Irem, X i ω
  have hS_fib : ∀ r : Fin q,
      Ibig.filter (fun i : Fin d ↦
        (⟨i.1 / b, Nat.lt_succ_of_le (Nat.div_le_div_right i.2.le)⟩ : Fin q) = r) = S r := by
    intro r; ext i; simp [Ibig, S, Fin.ext_iff, and_comm]
  have hU_eq_Ibig : ∀ ω, U ω = ∑ i ∈ Ibig, X i ω := fun ω ↦ by
    dsimp only [U, B]; simp_rw [← hS_fib]
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun i : Fin d ↦ (⟨i.1 / b, Nat.lt_succ_of_le (Nat.div_le_div_right i.2.le)⟩ : Fin q))
      (fun _ _ ↦ Finset.mem_univ _) _
  have htot_eq : (fun ω ↦ ∑ i : Fin d, X i ω) = fun ω ↦ U ω + V ω := by
    ext ω; rw [hU_eq_Ibig ω]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin d ↦ i.1 % b + m₀ < b) (fun i ↦ X i ω)).symm
  have hS_sep : ∀ r₁ r₂ : Fin q, r₁ ≠ r₂ →
      ∀ i ∈ S r₁, ∀ j ∈ S r₂, m₀ < ((i : ℤ) - (j : ℤ)).natAbs := by
    intro r₁ r₂ hr i hi j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hdiv_i := Nat.div_add_mod i.1 b; have hdiv_j := Nat.div_add_mod j.1 b
    rw [hi.1] at hdiv_i; rw [hj.1] at hdiv_j
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr) with hlt | hgt
    · have hmul : b * r₁.1 + b ≤ b * r₂.1 := by
        simpa [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left b hlt
      omega
    · have hmul : b * r₂.1 + b ≤ b * r₁.1 := by
        simpa [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left b hgt
      omega
  have hB_ind : iIndepFun B P :=
    (hdep.iIndepFun_blocks_comp S hS_sep (f := fun r (g : S r → ℝ) ↦ ∑ i : S r, g i)
      (fun _ ↦ Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)).congr
      fun r ↦ .of_forall fun ω ↦ Finset.sum_coe_sort (S r) (fun i ↦ X i ω)
  have hB_meas : ∀ r, AEMeasurable (B r) P :=
    fun r ↦ Finset.aemeasurable_fun_sum (S r) fun i _ ↦ hmeas i
  have hB_Lp : ∀ r, MemLp (B r) 2 P := fun r ↦ memLp_finsetSum (S r) fun i _ ↦ hLp i
  have hB_mean : ∀ r, ∫ ω, B r ω ∂P = 0 := fun r ↦ by
    rw [integral_finsetSum (S r) fun i _ ↦ (hLp i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ ↦ hmean i
  have hSr_card : ∀ r : Fin q, (S r).card ≤ b := fun r ↦ by
    let g : Fin d → Fin b := fun i ↦ ⟨i.1 % b, Nat.mod_lt _ hb_pos⟩
    have hinj : Set.InjOn g (S r) := fun i hi j hj hij ↦ by
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      apply Fin.ext
      rw [← Nat.div_add_mod i.1 b, ← Nat.div_add_mod j.1 b, hi.1, hj.1, Fin.mk.inj hij]
    exact (Finset.card_image_of_injOn hinj).symm.trans_le
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin b))
  have hB_bdd : ∀ r, ∀ᵐ ω ∂P, |B r ω| ≤ (b : ℝ) * M := fun r ↦
    ((ae_ball_iff (S r).countable_toSet).mpr fun i _ ↦ hbdd i).mono fun ω hω ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum hω).trans <| by
        simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hSr_card r)) hM
  have hτ_le : ∀ r : Fin q, ∫ ω, B r ω ^ 2 ∂P ≤ ((m₀ : ℝ) + 1) * (b : ℝ) * M ^ 2 := fun r ↦
    (integral_finset_subsum_sq_le hdep hmeas hmean hM hbdd (S r)).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hSr_card r)) (by positivity)) (sq_nonneg M)
  have hU_Lp : MemLp U 2 P := memLp_finsetSum Finset.univ fun r _ ↦ hB_Lp r
  have hV_Lp : MemLp V 2 P := memLp_finsetSum Irem fun i _ ↦ hLp i
  have hB_ind_univ : iIndepFun (fun r : (Finset.univ : Finset (Fin q)) ↦ B r.1) P :=
    iIndepFun.precomp (g := Subtype.val) Subtype.val_injective hB_ind
  have hU_sq_eq : ∫ ω, U ω ^ 2 ∂P = ∑ r : Fin q, ∫ ω, B r ω ^ 2 ∂P :=
    integral_sum_sq_eq_sum_integral_sq Finset.univ hB_ind_univ
      (fun r _ ↦ hB_Lp r) (fun r _ ↦ hB_mean r)
  have hU_sq_le : ∫ ω, U ω ^ 2 ∂P ≤ ((m₀ : ℝ) + 1) * ((d : ℝ) * M ^ 2) := by
    rw [show ∫ ω, U ω ^ 2 ∂P = ∫ ω, (∑ i ∈ Ibig, X i ω) ^ 2 ∂P from
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hU_eq_Ibig ω])]
    refine (integral_finset_subsum_sq_le hdep hmeas hmean hM hbdd Ibig).trans ?_
    have hcard : (Ibig.card : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (Finset.card_le_univ Ibig).trans_eq (Fintype.card_fin d)
    have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (sq_nonneg M))
      (show (0 : ℝ) ≤ (m₀ : ℝ) + 1 by positivity)
    linarith
  have hIrem_card : Irem.card ≤ q * m₀ := by
    let emb : Irem → Fin q × Fin m₀ := fun i ↦
      (⟨i.1.1 / b, Nat.lt_succ_of_le (Nat.div_le_div_right i.1.2.le)⟩,
        ⟨i.1.1 % b - (b - m₀), by
          have := (Finset.mem_filter.mp i.2).2; have := Nat.mod_lt i.1.1 hb_pos; omega⟩)
    have hemb_inj : Function.Injective emb := fun i j hij ↦ by
      have hdiv : i.1.1 / b = j.1.1 / b := congrArg (fun p ↦ p.1.1) hij
      have hsub : i.1.1 % b - (b - m₀) = j.1.1 % b - (b - m₀) := congrArg (fun p ↦ p.2.1) hij
      have := (Finset.mem_filter.mp i.2).2; have := (Finset.mem_filter.mp j.2).2
      have hmod : i.1.1 % b = j.1.1 % b := by omega
      apply Subtype.ext; apply Fin.ext
      rw [← Nat.div_add_mod i.1.1 b, ← Nat.div_add_mod j.1.1 b, hdiv, hmod]
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective emb hemb_inj
  set remBnd : ℝ := ((m₀ : ℝ) + 1) * (m₀ : ℝ) * ((d : ℝ) * M ^ 2 / (b : ℝ) + M ^ 2)
  have hV_sq_le : ∫ ω, V ω ^ 2 ∂P ≤ remBnd := by
    refine (integral_finset_subsum_sq_le hdep hmeas hmean hM hbdd Irem).trans ?_
    have hq_le : ((q : ℕ) : ℝ) * M ^ 2 ≤ (d : ℝ) * M ^ 2 / (b : ℝ) + M ^ 2 := by
      have hdiv_le : ((d / b : ℕ) : ℝ) ≤ (d : ℝ) / (b : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hb_pos)]
        exact_mod_cast Nat.div_mul_le_self d b
      dsimp only [q]; push_cast; rw [add_mul, one_mul, mul_div_right_comm]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg M)) (M ^ 2)
    have hc : (Irem.card : ℝ) ≤ (q : ℝ) * (m₀ : ℝ) := by exact_mod_cast hIrem_card
    have hc2 : (Irem.card : ℝ) * M ^ 2 ≤ (m₀ : ℝ) * ((d : ℝ) * M ^ 2 / (b : ℝ) + M ^ 2) :=
      (mul_le_mul_of_nonneg_right hc (sq_nonneg M)).trans <|
        (by ring : ((q : ℝ) * (m₀ : ℝ)) * M ^ 2 = (m₀ : ℝ) * (((q : ℕ) : ℝ) * M ^ 2)).trans_le
          (mul_le_mul_of_nonneg_left hq_le (Nat.cast_nonneg m₀))
    have hfac := mul_le_mul_of_nonneg_left hc2 (show (0 : ℝ) ≤ (m₀ : ℝ) + 1 by positivity)
    dsimp only [remBnd]; linarith
  have hP1 : ‖charFun (P.map (fun ω ↦ ∑ i : Fin d, X i ω)) t - charFun (P.map U) t‖ ≤
      |t| * √remBnd := by
    rw [htot_eq]
    exact (norm_charFun_add_sub_le hU_Lp hV_Lp t).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV_sq_le) (abs_nonneg t))
  have hP2 : ‖charFun (P.map U) t - Complex.exp (-(t ^ 2 * (∫ ω, U ω ^ 2 ∂P) / 2))‖ ≤
      |t| ^ 3 * ((m₀ : ℝ) + 1) * (b : ℝ) * ((d : ℝ) * M ^ 2) * M / 6 +
        t ^ 4 * ((m₀ : ℝ) + 1) ^ 2 * (b : ℝ) * ((d : ℝ) * M ^ 2) * M ^ 2 / 8 := by
    have hind_res : iIndepFun ((Finset.univ : Finset (Fin q)).restrict B) P := hB_ind_univ
    have hprod_char : charFun (P.map U) t = ∏ r : Fin q, charFun (P.map (B r)) t := by
      simpa [U, Finset.prod_apply] using
        congr_fun (hind_res.charFun_map_fun_finsetSum_eq_prod fun r _ ↦ hB_meas r) t
    have hprod_exp : Complex.exp (-(t ^ 2 * (∫ ω, U ω ^ 2 ∂P) / 2)) =
        ∏ r : Fin q, Complex.exp (-(t ^ 2 * (∫ ω, B r ω ^ 2 ∂P) / 2)) := by
      rw [hU_sq_eq, ← Complex.exp_sum]; congr 1; push_cast
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    rw [hprod_char, hprod_exp]
    have hexp_norm : ∀ r ∈ (Finset.univ : Finset (Fin q)),
        ‖Complex.exp (-(t ^ 2 * (∫ ω, B r ω ^ 2 ∂P) / 2))‖ ≤ 1 := fun r _ ↦ by
      have hcast : Complex.exp (-(t ^ 2 * (∫ ω, B r ω ^ 2 ∂P) / 2)) =
          ((Real.exp (-(t ^ 2 * (∫ ω, B r ω ^ 2 ∂P) / 2)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [sq_nonneg t, show 0 ≤ ∫ ω, B r ω ^ 2 ∂P from integral_nonneg fun _ ↦ sq_nonneg _]
    refine (TauCeti.norm_prod_sub_prod_le_sum_norm_sub Finset.univ
      (fun _ _ ↦ norm_charFun_le_one t) hexp_norm).trans ?_
    refine (Finset.sum_le_sum fun r _ ↦
      norm_charFun_map_sub_exp_le_of_ae_abs_le (hB_meas r) (hB_mean r)
        (by positivity) (hB_bdd r) t).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div,
      ← Finset.mul_sum]
    have hsum_τ : ∑ r : Fin q, ∫ ω, B r ω ^ 2 ∂P ≤ ((m₀ : ℝ) + 1) * ((d : ℝ) * M ^ 2) :=
      hU_sq_eq ▸ hU_sq_le
    have hsum_τ_sq : ∑ r : Fin q, (∫ ω, B r ω ^ 2 ∂P) ^ 2 ≤
        ((m₀ : ℝ) + 1) ^ 2 * (b : ℝ) * ((d : ℝ) * M ^ 2) * M ^ 2 := by
      have hle1 : ∑ r : Fin q, (∫ ω, B r ω ^ 2 ∂P) ^ 2 ≤
          (((m₀ : ℝ) + 1) * (b : ℝ) * M ^ 2) * ∑ r : Fin q, ∫ ω, B r ω ^ 2 ∂P := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun r _ ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hτ_le r) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hle2 := mul_le_mul_of_nonneg_left hsum_τ
        (show 0 ≤ ((m₀ : ℝ) + 1) * (b : ℝ) * M ^ 2 by positivity)
      linarith
    have hc1 := mul_le_mul_of_nonneg_left hsum_τ (show 0 ≤ |t| ^ 3 * ((b : ℝ) * M) by positivity)
    have hc2 := mul_le_mul_of_nonneg_left hsum_τ_sq (show 0 ≤ t ^ 4 by positivity)
    linarith
  have htot_sq : ∫ ω, (∑ i : Fin d, X i ω) ^ 2 ∂P = ∫ ω, (U ω + V ω) ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [congr_fun htot_eq ω])
  have hP3 : ‖Complex.exp (-(t ^ 2 * (∫ ω, U ω ^ 2 ∂P) / 2)) -
        Complex.exp (-(t ^ 2 * (∫ ω, (∑ i : Fin d, X i ω) ^ 2 ∂P) / 2))‖ ≤
      (t ^ 2 / 2) * (2 * √(((m₀ : ℝ) + 1) * ((d : ℝ) * M ^ 2)) * √remBnd + remBnd) := by
    rw [htot_sq]
    exact norm_exp_sq_diff_le hU_Lp hV_Lp hU_sq_le hV_sq_le t
  have htri1 := norm_sub_le_norm_sub_add_norm_sub
    (charFun (P.map (fun ω ↦ ∑ i : Fin d, X i ω)) t) (charFun (P.map U) t)
    (Complex.exp (-(t ^ 2 * (∫ ω, (∑ i : Fin d, X i ω) ^ 2 ∂P) / 2)))
  have htri2 := norm_sub_le_norm_sub_add_norm_sub (charFun (P.map U) t)
    (Complex.exp (-(t ^ 2 * (∫ ω, U ω ^ 2 ∂P) / 2)))
    (Complex.exp (-(t ^ 2 * (∫ ω, (∑ i : Fin d, X i ω) ^ 2 ∂P) / 2)))
  linarith

/-- **Dimension-free `K`-uniform Bernstein block-splitting bound**: under `(d : ℝ) * M ^ 2 ≤ K`,
the characteristic-function error in `ProbabilityTheory.IsMDependent.norm_charFun_sum_sub_exp_le`
is bounded uniformly by an expression depending only on `(m₀, b, K, M, t)`. -/
theorem IsMDependent.norm_charFun_sum_sub_exp_le_of_mul_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m₀ b : ℕ} {X : Fin d → Ω → ℝ} {M K : ℝ}
    (hdep : IsMDependent P m₀ X) (hb : m₀ < b) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hM : 0 ≤ M) (hbdd : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ M)
    (hK : (d : ℝ) * M ^ 2 ≤ K) (t : ℝ) :
    ‖charFun (P.map (fun ω ↦ ∑ i : Fin d, X i ω)) t -
        Complex.exp (-(t ^ 2 * (∫ ω, (∑ i : Fin d, X i ω) ^ 2 ∂P) / 2))‖ ≤
      |t| * √(((m₀ : ℝ) + 1) * (m₀ : ℝ) * (K / (b : ℝ) + M ^ 2)) +
        |t| ^ 3 * ((m₀ : ℝ) + 1) * (b : ℝ) * K * M / 6 +
        t ^ 4 * ((m₀ : ℝ) + 1) ^ 2 * (b : ℝ) * K * M ^ 2 / 8 +
        (t ^ 2 / 2) *
          (2 * √(((m₀ : ℝ) + 1) * K) *
              √(((m₀ : ℝ) + 1) * (m₀ : ℝ) * (K / (b : ℝ) + M ^ 2)) +
            ((m₀ : ℝ) + 1) * (m₀ : ℝ) * (K / (b : ℝ) + M ^ 2)) := by
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hrem_le : ((m₀ : ℝ) + 1) * (m₀ : ℝ) * ((d : ℝ) * M ^ 2 / (b : ℝ) + M ^ 2) ≤
      ((m₀ : ℝ) + 1) * (m₀ : ℝ) * (K / (b : ℝ) + M ^ 2) :=
    mul_le_mul_of_nonneg_left
      (add_le_add_left (div_le_div_of_nonneg_right hK hb_nn) (M ^ 2)) (by positivity)
  have hU_le : ((m₀ : ℝ) + 1) * ((d : ℝ) * M ^ 2) ≤ ((m₀ : ℝ) + 1) * K :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  refine (hdep.norm_charFun_sum_sub_exp_le hb hmeas hmean hM hbdd t).trans ?_
  have ht1 : |t| * √(((m₀ : ℝ) + 1) * (m₀ : ℝ) * ((d : ℝ) * M ^ 2 / (b : ℝ) + M ^ 2)) ≤
      |t| * √(((m₀ : ℝ) + 1) * (m₀ : ℝ) * (K / (b : ℝ) + M ^ 2)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrem_le) (abs_nonneg t)
  have ht2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hK (show 0 ≤ |t| ^ 3 * ((m₀ : ℝ) + 1) * (b : ℝ) by positivity)) hM
  have ht3 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hK
      (show 0 ≤ t ^ 4 * ((m₀ : ℝ) + 1) ^ 2 * (b : ℝ) by positivity)) (sq_nonneg M)
  have hp := mul_le_mul (Real.sqrt_le_sqrt hU_le) (Real.sqrt_le_sqrt hrem_le)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ht4 : (t ^ 2 / 2) *
        (2 * √(((m₀ : ℝ) + 1) * ((d : ℝ) * M ^ 2)) *
            √(((m₀ : ℝ) + 1) * (m₀ : ℝ) * ((d : ℝ) * M ^ 2 / (b : ℝ) + M ^ 2)) +
          ((m₀ : ℝ) + 1) * (m₀ : ℝ) * ((d : ℝ) * M ^ 2 / (b : ℝ) + M ^ 2)) ≤
      (t ^ 2 / 2) *
        (2 * √(((m₀ : ℝ) + 1) * K) *
            √(((m₀ : ℝ) + 1) * (m₀ : ℝ) * (K / (b : ℝ) + M ^ 2)) +
          ((m₀ : ℝ) + 1) * (m₀ : ℝ) * (K / (b : ℝ) + M ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **Triangular-array characteristic-function approximation for bounded `m₀`-dependent sums**: if
`X n : Fin (k n) → Ω n → ℝ` are centered `m₀`-dependent families bounded a.e. by `M n → 0` with
`(k n : ℝ) * (M n) ^ 2` uniformly bounded, then the difference between the characteristic function
of `∑ i, X n i` and `exp(-t^2 * E[(∑ i, X n i)^2] / 2)` converges to `0` for every `t : ℝ`. -/
theorem IsMDependent.tendsto_charFun_sum_sub_exp {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ} {m₀ : ℕ}
    {X : (n : ℕ) → Fin (k n) → Ω n → ℝ} {M : ℕ → ℝ}
    (hdep : ∀ n, IsMDependent (P n) m₀ (X n))
    (hmeas : ∀ n i, AEMeasurable (X n i) (P n))
    (hmean : ∀ n i, ∫ ω, X n i ω ∂P n = 0)
    (hM_nn : ∀ n, 0 ≤ M n)
    (hbdd : ∀ n i, ∀ᵐ ω ∂P n, |X n i ω| ≤ M n)
    (hM : Tendsto M atTop (𝓝 0))
    (hK : ∃ K, ∀ n, (k n : ℝ) * (M n) ^ 2 ≤ K) (t : ℝ) :
    Tendsto
      (fun n ↦ charFun ((P n).map (fun ω ↦ ∑ i : Fin (k n), X n i ω)) t -
        Complex.exp (-(t ^ 2 * (∫ ω, (∑ i : Fin (k n), X n i ω) ^ 2 ∂P n) / 2)))
      atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := hK
  let E : ℕ → ℝ → ℝ := fun b m ↦
    |t| * √(((m₀ : ℝ) + 1) * (m₀ : ℝ) * (K / (b : ℝ) + m ^ 2)) +
      |t| ^ 3 * ((m₀ : ℝ) + 1) * (b : ℝ) * K * m / 6 +
      t ^ 4 * ((m₀ : ℝ) + 1) ^ 2 * (b : ℝ) * K * m ^ 2 / 8 +
      (t ^ 2 / 2) *
        (2 * √(((m₀ : ℝ) + 1) * K) *
            √(((m₀ : ℝ) + 1) * (m₀ : ℝ) * (K / (b : ℝ) + m ^ 2)) +
          ((m₀ : ℝ) + 1) * (m₀ : ℝ) * (K / (b : ℝ) + m ^ 2))
  have hE_cont : ∀ b : ℕ, Continuous (E b) := fun b ↦ by dsimp [E]; fun_prop
  let F0 : ℝ → ℝ := fun u ↦
    |t| * √(((m₀ : ℝ) + 1) * (m₀ : ℝ) * (u + 0 ^ 2)) +
      (t ^ 2 / 2) *
        (2 * √(((m₀ : ℝ) + 1) * K) * √(((m₀ : ℝ) + 1) * (m₀ : ℝ) * (u + 0 ^ 2)) +
          ((m₀ : ℝ) + 1) * (m₀ : ℝ) * (u + 0 ^ 2))
  have hF0_cont : Continuous F0 := by dsimp [F0]; fun_prop
  have hF0_zero : F0 0 = 0 := by simp [F0]
  have hE0_eq : ∀ b : ℕ, E b 0 = F0 (K / (b : ℝ)) := fun b ↦ by dsimp [E, F0]; ring
  have hdiv_zero : Tendsto (fun j : ℕ ↦ K / ((j + (m₀ + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (m₀ + 1)))
  have hEb0_tendsto : Tendsto (fun j : ℕ ↦ E (j + (m₀ + 1)) 0) atTop (𝓝 0) := by
    have hcomp := (hF0_cont.tendsto 0).comp hdiv_zero
    rw [hF0_zero] at hcomp
    exact hcomp.congr fun j ↦ (hE0_eq (j + (m₀ + 1))).symm
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨j, hj⟩ := ((tendsto_order.mp hEb0_tendsto).2 (ε / 2) (half_pos hε)).exists
  let b : ℕ := j + (m₀ + 1)
  have hb : m₀ < b := by omega
  have hEM : Tendsto (fun n ↦ E b (M n)) atTop (𝓝 (E b 0)) :=
    ((hE_cont b).tendsto 0).comp hM
  filter_upwards [(tendsto_order.mp hEM).2 ε (hj.trans (half_lt_self hε))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact ((hdep n).norm_charFun_sum_sub_exp_le_of_mul_sq_le hb (hmeas n) (hmean n) (hM_nn n)
    (hbdd n) (hK n) t).trans_lt hn

/-- **Pointwise characteristic-function convergence for bounded `m₀`-dependent triangular arrays**:
under the hypotheses of `ProbabilityTheory.IsMDependent.tendsto_charFun_sum_sub_exp`, if
`∫ (∑ i, X n i)^2 ∂P n → v` (`v : ℝ≥0`), then `charFun ((P n).map (∑ i, X n i)) t` converges to
`charFun (gaussianReal 0 v) t`. -/
theorem IsMDependent.tendsto_charFun_sum {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ} {m₀ : ℕ}
    {X : (n : ℕ) → Fin (k n) → Ω n → ℝ} {M : ℕ → ℝ} {v : ℝ≥0}
    (hdep : ∀ n, IsMDependent (P n) m₀ (X n))
    (hmeas : ∀ n i, AEMeasurable (X n i) (P n))
    (hmean : ∀ n i, ∫ ω, X n i ω ∂P n = 0)
    (hM_nn : ∀ n, 0 ≤ M n)
    (hbdd : ∀ n i, ∀ᵐ ω ∂P n, |X n i ω| ≤ M n)
    (hM : Tendsto M atTop (𝓝 0))
    (hK : ∃ K, ∀ n, (k n : ℝ) * (M n) ^ 2 ≤ K)
    (hvar : Tendsto (fun n ↦ ∫ ω, (∑ i : Fin (k n), X n i ω) ^ 2 ∂P n) atTop (𝓝 (v : ℝ)))
    (t : ℝ) :
    Tendsto (fun n ↦ charFun ((P n).map (fun ω ↦ ∑ i : Fin (k n), X n i ω)) t)
      atTop (𝓝 (charFun (gaussianReal 0 v) t)) := by
  have hdiff := IsMDependent.tendsto_charFun_sum_sub_exp hdep hmeas hmean hM_nn hbdd hM hK t
  have hcont : Continuous fun x : ℝ ↦ Complex.exp (-(t ^ 2 * (x : ℂ) / 2)) := by fun_prop
  have hexp : Tendsto
      (fun n ↦ Complex.exp (-(t ^ 2 * ((∫ ω, (∑ i : Fin (k n), X n i ω) ^ 2 ∂P n : ℝ) : ℂ) / 2)))
      atTop (𝓝 (Complex.exp (-(t ^ 2 * ((v : ℝ) : ℂ) / 2)))) :=
    (hcont.tendsto (v : ℝ)).comp hvar
  have hgauss : charFun (gaussianReal 0 v) t = Complex.exp (-(t ^ 2 * ((v : ℝ) : ℂ) / 2)) := by
    rw [charFun_gaussianReal]; simp [mul_comm]
  rw [hgauss]
  simpa using hdiff.add hexp

/-- **Triangular-array `m₀`-dependent central limit theorem (`TendstoInDistribution` form)**: under
row-wise `m₀`-dependence, zero means, uniform row bounds `M n → 0` with `(k n) * (M n)^2 ≤ K`, and
row sum second-moment convergence to `v : ℝ≥0`, the row sums converge in distribution to any `Z`
with law `gaussianReal 0 v`. -/
theorem IsMDependent.tendstoInDistribution_sum {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ → ℕ} {m₀ : ℕ} {X : (n : ℕ) → Fin (k n) → Ω n → ℝ} {M : ℕ → ℝ}
    {Z : Ω' → ℝ} {v : ℝ≥0}
    (hdep : ∀ n, IsMDependent (P n) m₀ (X n))
    (hmeas : ∀ n i, AEMeasurable (X n i) (P n))
    (hmean : ∀ n i, ∫ ω, X n i ω ∂P n = 0)
    (hM_nn : ∀ n, 0 ≤ M n)
    (hbdd : ∀ n i, ∀ᵐ ω ∂P n, |X n i ω| ≤ M n)
    (hM : Tendsto M atTop (𝓝 0))
    (hK : ∃ K, ∀ n, (k n : ℝ) * (M n) ^ 2 ≤ K)
    (hvar : Tendsto (fun n ↦ ∫ ω, (∑ i : Fin (k n), X n i ω) ^ 2 ∂P n) atTop (𝓝 (v : ℝ)))
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n ω ↦ ∑ i : Fin (k n), X n i ω) atTop Z P P' := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hmeas n i) hZ.aemeasurable
    fun t ↦ ?_
  rw [hZ.map_eq]
  exact IsMDependent.tendsto_charFun_sum hdep hmeas hmean hM_nn hbdd hM hK hvar t

end BlockSplittingCharFun

/-! ### 3. Infinite `m₀`-Dependent Sequences and Hoeffding–Robbins Central Limit Theorems -/

section InfiniteSequence

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- An infinite sequence `X : ℕ → Ω → α` is `m₀`-dependent under `P` if every finite prefix
`(X 0, …, X (n - 1))` is `m₀`-dependent in the sense of `ProbabilityTheory.IsMDependent`. -/
@[expose]
def IsMDependentSeq (P : Measure Ω) (m₀ : ℕ) (X : ℕ → Ω → α) : Prop :=
  ∀ n : ℕ, IsMDependent P m₀ (fun i : Fin n ↦ X i.1)

lemma isMDependentSeq_def (P : Measure Ω) (m₀ : ℕ) (X : ℕ → Ω → α) :
    IsMDependentSeq P m₀ X = ∀ n : ℕ, IsMDependent P m₀ (fun i : Fin n ↦ X i.1) := rfl

@[simp, grind =]
lemma isMDependentSeq_iff {P : Measure Ω} {m₀ : ℕ} {X : ℕ → Ω → α} :
    IsMDependentSeq P m₀ X ↔ ∀ n : ℕ, IsMDependent P m₀ (fun i : Fin n ↦ X i.1) := Iff.rfl

/-- Every finite prefix `(X 0, …, X (n - 1))` of an `m₀`-dependent sequence is `m₀`-dependent. -/
theorem IsMDependentSeq.prefix {P : Measure Ω} {m₀ : ℕ} {X : ℕ → Ω → α}
    (h : IsMDependentSeq P m₀ X) (n : ℕ) : IsMDependent P m₀ (fun i : Fin n ↦ X i.1) :=
  h n

/-- Any two terms separated by more than `m₀` in an `m₀`-dependent sequence are independent. -/
theorem IsMDependentSeq.indepFun {P : Measure Ω} {m₀ : ℕ} {X : ℕ → Ω → α}
    (h : IsMDependentSeq P m₀ X) {i j : ℕ} (hij : m₀ < ((i : ℤ) - (j : ℤ)).natAbs) :
    IndepFun (X i) (X j) P :=
  (h.prefix (max i j + 1)).indepFun (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) hij

/-- Monotonicity of `IsMDependentSeq` in the dependence lag `m₀`. -/
theorem IsMDependentSeq.mono {P : Measure Ω} {m₀ m₁ : ℕ} {X : ℕ → Ω → α}
    (h : IsMDependentSeq P m₀ X) (hle : m₀ ≤ m₁) : IsMDependentSeq P m₁ X :=
  fun n ↦ (h n).mono hle

/-- Almost-everywhere coordinatewise congruence for `IsMDependentSeq`. -/
theorem IsMDependentSeq.congr {P : Measure Ω} {m₀ : ℕ} {X Y : ℕ → Ω → α}
    (h : IsMDependentSeq P m₀ X) (hXY : ∀ i, X i =ᵐ[P] Y i) : IsMDependentSeq P m₀ Y :=
  fun n ↦ (h n).congr fun i ↦ hXY i.1

/-- Coordinatewise measurable postcomposition preserves `IsMDependentSeq`. -/
theorem IsMDependentSeq.comp {P : Measure Ω} {m₀ : ℕ} {X : ℕ → Ω → α}
    (h : IsMDependentSeq P m₀ X) {f : ℕ → α → β} (hf : ∀ i, Measurable (f i)) :
    IsMDependentSeq P m₀ (fun i ω ↦ f i (X i ω)) :=
  fun n ↦ (h n).comp (f := fun i : Fin n ↦ f i.1) fun i ↦ hf i.1

/-- Any mutually independent sequence of a.e.-measurable random variables is `0`-dependent. -/
theorem IsMDependentSeq.of_iIndepFun {P : Measure Ω} {X : ℕ → Ω → α}
    (hind : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) : IsMDependentSeq P 0 X :=
  fun n ↦ IsMDependent.of_iIndepFun (d := n) (hind.precomp Fin.val_injective) fun i ↦ hX i.1

/-- Sliding `(m₀ + 1)`-window functionals of mutually independent innovations form an
`m₀`-dependent sequence. -/
theorem isMDependentSeq_window_of_iIndepFun {P : Measure Ω} {m₀ : ℕ} {Z : ℕ → Ω → α}
    (hind : iIndepFun Z P) (hZ : ∀ k, AEMeasurable (Z k) P)
    {f : ℕ → (Fin (m₀ + 1) → α) → β} (hf : ∀ i, Measurable (f i)) :
    IsMDependentSeq P m₀ (fun i ω ↦ f i (fun s : Fin (m₀ + 1) ↦ Z (i + s.1) ω)) :=
  fun n ↦ isMDependent_window_of_iIndepFun
    (Z := fun k : Fin (n + m₀) ↦ Z k.1) (hind.precomp Fin.val_injective) (fun k ↦ hZ k.1)
    (f := fun i : Fin n ↦ f i.1) (fun i ↦ hf i.1)

/-- Adjacent-pair functionals `f i (Z i ω) (Z (i + 1) ω)` of mutually independent innovations form
a `1`-dependent sequence. -/
theorem isMDependentSeq_adjPair_of_iIndepFun {P : Measure Ω} {Z : ℕ → Ω → α}
    (hind : iIndepFun Z P) (hZ : ∀ k, AEMeasurable (Z k) P)
    {f : ℕ → α → α → β} (hf : ∀ i, Measurable (Function.uncurry (f i))) :
    IsMDependentSeq P 1 (fun i ω ↦ f i (Z i ω) (Z (i + 1) ω)) := by
  let F : ℕ → (Fin 2 → α) → β :=
    fun i ↦ Function.uncurry (f i) ∘ fun w : Fin 2 → α ↦ (w 0, w 1)
  have hF : ∀ i, Measurable (F i) := fun i ↦
    (hf i).comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  refine (isMDependentSeq_window_of_iIndepFun (m₀ := 1) hind hZ hF).congr fun i ↦
    .of_forall fun ω ↦ ?_
  dsimp only [F, Function.comp_apply]
  rw [Function.uncurry_apply_pair]
  simp

end InfiniteSequence

section HoeffdingRobbins

/-- **Cesàro variance limit for `m₀`-dependent sequences**: if `X : ℕ → Ω → ℝ` is `m₀`-dependent
in `L²(P)` with lag-`d` autocovariance `cov[X i, X (i + d); P] = γ d` for all `d ≤ m₀`, then
`n⁻¹ * Var[∑_{i < n} X i; P]` converges as `n → ∞` to `γ 0 + 2 * ∑_{d ∈ Icc 1 m₀} γ d`. -/
theorem tendsto_inv_mul_variance_sum_of_isMDependentSeq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m₀ : ℕ} {X : ℕ → Ω → ℝ} {γ : ℕ → ℝ}
    (hdep : IsMDependentSeq P m₀ X) (hLp : ∀ i, MemLp (X i) 2 P)
    (hcov : ∀ i, ∀ d ≤ m₀, cov[X i, X (i + d); P] = γ d) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Var[fun ω ↦ ∑ i ∈ Finset.range n, X i ω; P])
      atTop (𝓝 (γ 0 + 2 * ∑ d ∈ Finset.Icc 1 m₀, γ d)) := by
  let S : ℕ → ℝ := fun n ↦ Var[fun ω ↦ ∑ i ∈ Finset.range n, X i ω; P]
  let v : ℝ := γ 0 + 2 * ∑ d ∈ Finset.Icc 1 m₀, γ d
  have hS_sum : ∀ n, S n = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, cov[X i, X j; P] := by
    intro n; dsimp only [S]
    rw [show (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) = ∑ i ∈ Finset.range n, X i by ext ω; simp,
      variance_sum' fun i _ ↦ hLp i]
  have hstep : ∀ n ≥ m₀, S (n + 1) = S n + v := by
    intro n hn
    rw [hS_sum (n + 1), hS_sum n, Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]
    have hdiag : cov[X n, X n; P] = γ 0 := by simpa using hcov n 0 (Nat.zero_le m₀)
    have hsymm : ∑ j ∈ Finset.range n, cov[X n, X j; P] =
        ∑ i ∈ Finset.range n, cov[X i, X n; P] :=
      Finset.sum_congr rfl fun i _ ↦ covariance_comm (X n) (X i)
    have hrow : ∑ i ∈ Finset.range n, cov[X i, X n; P] = ∑ d ∈ Finset.Icc 1 m₀, γ d := by
      have hsub : Finset.Ico (n - m₀) n ⊆ Finset.range n := fun i hi ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_nbij' (fun i ↦ n - i) (fun d ↦ n - d)
          (fun i hi ↦ ?_) (fun d hd ↦ ?_) (fun i hi ↦ ?_) (fun d hd ↦ ?_) (fun i hi ↦ ?_)
        · rw [Finset.mem_Ico] at hi; rw [Finset.mem_Icc]; omega
        · rw [Finset.mem_Icc] at hd; rw [Finset.mem_Ico]; omega
        · rw [Finset.mem_Ico] at hi; omega
        · rw [Finset.mem_Icc] at hd; omega
        · rw [Finset.mem_Ico] at hi
          have hadd : i + (n - i) = n := by omega
          conv_lhs => rw [← hadd]
          exact hcov i (n - i) (by omega)
      · intro i hi hnot
        rw [Finset.mem_range] at hi
        rw [Finset.mem_Ico, not_and_or] at hnot
        exact (hdep.indepFun (by omega)).covariance_eq_zero (hLp i) (hLp n)
    rw [hdiag, hsymm, hrow]; dsimp only [v]; ring
  have hS_explicit : ∀ k : ℕ, S (m₀ + k) = S m₀ + (k : ℝ) * v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, hstep (m₀ + k) (Nat.le_add_right m₀ k), ih]; push_cast; ring
  have hlim_aux : Tendsto (fun n : ℕ ↦ (S m₀ - (m₀ : ℝ) * v) * (n : ℝ)⁻¹ + v) atTop (𝓝 v) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      |>.const_mul (S m₀ - (m₀ : ℝ) * v)).add tendsto_const_nhds
  refine hlim_aux.congr' ?_
  filter_upwards [eventually_ge_atTop (max m₀ 1)] with n hn
  have hm₀_le : m₀ ≤ n := le_of_max_le_left hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_of_max_le_right hn)
  have hSn : S n = S m₀ + ((n : ℝ) - (m₀ : ℝ)) * v := by
    have hk := hS_explicit (n - m₀)
    rwa [Nat.add_sub_of_le hm₀_le, Nat.cast_sub hm₀_le] at hk
  dsimp only [S] at hSn ⊢
  rw [hSn]; field_simp; ring

/-- **Nonnegativity of the Hoeffding–Robbins asymptotic variance**: under the hypotheses of
`ProbabilityTheory.tendsto_inv_mul_variance_sum_of_isMDependentSeq`,
`0 ≤ γ 0 + 2 * ∑ d ∈ Finset.Icc 1 m₀, γ d`. -/
theorem nonneg_asymptoticVariance_of_isMDependentSeq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m₀ : ℕ} {X : ℕ → Ω → ℝ} {γ : ℕ → ℝ}
    (hdep : IsMDependentSeq P m₀ X) (hLp : ∀ i, MemLp (X i) 2 P)
    (hcov : ∀ i, ∀ d ≤ m₀, cov[X i, X (i + d); P] = γ d) :
    0 ≤ γ 0 + 2 * ∑ d ∈ Finset.Icc 1 m₀, γ d :=
  ge_of_tendsto' (tendsto_inv_mul_variance_sum_of_isMDependentSeq hdep hLp hcov) fun n ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (variance_nonneg _ P)

/-- **Univariate Hoeffding–Robbins (1948) central limit theorem**: for an a.e.-measurable,
uniformly bounded `m₀`-dependent sequence `X : ℕ → Ω → ℝ` with common mean `μ` and stationary
autocovariances `cov[X i, X (i + d); P] = γ d` (`d ≤ m₀`), the `(√n)⁻¹`-normalized centered
partial sums converge in distribution to `gaussianReal 0 v.toNNReal`, where
`v = γ 0 + 2 * ∑ d ∈ Finset.Icc 1 m₀, γ d ≥ 0`. -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_sub_of_isMDependentSeq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m₀ : ℕ} {X : ℕ → Ω → ℝ} {μ : ℝ} {γ : ℕ → ℝ} {Z : Ω' → ℝ}
    (hdep : IsMDependentSeq P m₀ X)
    (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbdd : ∃ C, ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ C)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hcov : ∀ i, ∀ d ≤ m₀, cov[X i, X (i + d); P] = γ d)
    (hZ : HasLaw Z (gaussianReal 0 (γ 0 + 2 * ∑ d ∈ Finset.Icc 1 m₀, γ d).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * μ))
      atTop Z (fun _ ↦ P) P' := by
  obtain ⟨C, hC⟩ := hbdd
  have hC_nn : 0 ≤ C := by
    obtain ⟨ω₀, hω₀⟩ := (hC 0).exists; exact (abs_nonneg _).trans hω₀
  have hLp : ∀ i, MemLp (X i) 2 P := fun i ↦ memLp_two_of_ae_abs_le (hmeas i) (hC i)
  have hμ_le : |μ| ≤ C := by
    rw [← hmean 0]
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae ((hLp 0).integrable one_le_two).norm
      (integrable_const C) ?_).trans_eq (by simp)
    exact (hC 0).mono fun _ hω ↦ by dsimp only; rwa [Real.norm_eq_abs]
  let Y : (n : ℕ) → Fin n → Ω → ℝ := fun n i ω ↦ (√(n : ℝ))⁻¹ * (X i.1 ω - μ)
  let M : ℕ → ℝ := fun n ↦ (√(n : ℝ))⁻¹ * (2 * C)
  have hY_sum : ∀ (n : ℕ) ω,
      ∑ i : Fin n, Y n i ω = (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * μ) := by
    intro n ω; dsimp only [Y]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) n]
  have hY_dep : ∀ n, IsMDependent P m₀ (Y n) := fun n ↦
    (hdep.prefix n).comp (f := fun _ x ↦ (√(n : ℝ))⁻¹ * (x - μ)) fun _ ↦ by fun_prop
  have hY_meas : ∀ n i, AEMeasurable (Y n i) P := fun n i ↦
    ((hmeas i.1).sub_const μ).const_mul _
  have hY_mean : ∀ n i, ∫ ω, Y n i ω ∂P = 0 := fun n i ↦ by
    dsimp only [Y]
    rw [integral_const_mul, integral_sub ((hLp i.1).integrable one_le_two) (integrable_const μ),
      hmean i.1, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hM_nn : ∀ n, 0 ≤ M n := fun n ↦ by dsimp [M]; positivity
  have hY_bdd : ∀ n i, ∀ᵐ ω ∂P, |Y n i ω| ≤ M n := fun n i ↦
    (hC i.1).mono fun ω hω ↦ by
      dsimp only [Y, M]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hM_zero : Tendsto M atTop (𝓝 0) := by
    dsimp only [M]
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const (2 * C)
  have hK : ∃ K, ∀ n : ℕ, (n : ℝ) * (M n) ^ 2 ≤ K := by
    refine ⟨(2 * C) ^ 2, fun n ↦ ?_⟩
    by_cases hn : n = 0
    · subst hn; rw [Nat.cast_zero, zero_mul]; exact sq_nonneg (2 * C)
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      dsimp only [M]
      rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne',
        one_mul]
  let v : ℝ := γ 0 + 2 * ∑ d ∈ Finset.Icc 1 m₀, γ d
  have hv_nn : 0 ≤ v := nonneg_asymptoticVariance_of_isMDependentSeq hdep hLp hcov
  have hvar : Tendsto (fun n : ℕ ↦ ∫ ω, (∑ i : Fin n, Y n i ω) ^ 2 ∂P)
      atTop (𝓝 (v.toNNReal : ℝ)) := by
    rw [Real.coe_toNNReal v hv_nn]
    refine (tendsto_inv_mul_variance_sum_of_isMDependentSeq hdep hLp hcov).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hsum_mean : ∫ ω, (∑ i ∈ Finset.range n, X i ω) ∂P = (n : ℝ) * μ := by
      rw [integral_finsetSum (Finset.range n) fun i _ ↦ (hLp i).integrable one_le_two]
      simp [hmean]
    have hvar_eq : Var[fun ω ↦ ∑ i ∈ Finset.range n, X i ω; P] =
        ∫ ω, (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * μ) ^ 2 ∂P := by
      rw [variance_eq_integral (memLp_finsetSum (Finset.range n) fun i _ ↦ hLp i).aemeasurable,
        hsum_mean]
    have hpt : ∀ ω, (∑ i : Fin n, Y n i ω) ^ 2 =
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * μ) ^ 2 := fun ω ↦ by
      rw [hY_sum n ω, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp_rw [hpt]; rw [integral_const_mul, hvar_eq]
  simpa only [hY_sum] using IsMDependent.tendstoInDistribution_sum hY_dep hY_meas hY_mean hM_nn
    hY_bdd hM_zero hK hvar hZ

private lemma isMDependentSeq_inner {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m₀ : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {μ : EuclideanSpace ℝ ι} {Γ₀ : ℕ → Matrix ι ι ℝ}
    (hdep : IsMDependentSeq P m₀ X)
    (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbdd : ∃ C, ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ C)
    (hmean : ∀ i a, ∫ ω, X i ω a ∂P = μ a)
    (hcov : ∀ i, ∀ d ≤ m₀, ∀ a b : ι,
      cov[fun ω ↦ X i ω a, fun ω ↦ X (i + d) ω b; P] = Γ₀ d a b)
    (u : EuclideanSpace ℝ ι) :
    IsMDependentSeq P m₀ (fun i ω ↦ ⟪X i ω, u⟫) ∧
      (∀ i, AEMeasurable (fun ω ↦ ⟪X i ω, u⟫) P) ∧
      (∃ C, ∀ i, ∀ᵐ ω ∂P, |⟪X i ω, u⟫| ≤ C) ∧
      (∀ i, ∫ ω, ⟪X i ω, u⟫ ∂P = ⟪μ, u⟫) ∧
      (∀ i, ∀ d ≤ m₀,
        cov[fun ω ↦ ⟪X i ω, u⟫, fun ω ↦ ⟪X (i + d) ω, u⟫; P] =
          ∑ a : ι, ∑ b : ι, u a * u b * Γ₀ d a b) := by
  obtain ⟨C, hC⟩ := hbdd
  have hcoord_meas : ∀ i a, AEMeasurable (fun ω ↦ X i ω a) P := fun i a ↦
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) a).measurable).comp_aemeasurable (hmeas i)
  have hcoord_bdd : ∀ i a, ∀ᵐ ω ∂P, |X i ω a| ≤ C := fun i a ↦
    (hC i).mono fun ω hω ↦ by
      have hle : ‖X i ω a‖ ≤ ‖X i ω‖ := PiLp.norm_apply_le (X i ω) a
      rw [Real.norm_eq_abs] at hle; exact hle.trans hω
  have hcoord_Lp : ∀ i a, MemLp (fun ω ↦ X i ω a) 2 P := fun i a ↦
    memLp_two_of_ae_abs_le (hcoord_meas i a) (hcoord_bdd i a)
  refine ⟨hdep.comp fun _ ↦ (continuous_id.inner continuous_const).measurable,
    fun i ↦ ((continuous_id.inner continuous_const).measurable).comp_aemeasurable (hmeas i),
    ⟨C * ‖u‖, fun i ↦ (hC i).mono fun ω hω ↦
      (abs_real_inner_le_norm (X i ω) u).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg u))⟩,
    fun i ↦ ?_, fun i d hd ↦ ?_⟩
  · have hexp : (fun ω ↦ ⟪X i ω, u⟫) = fun ω ↦ ∑ a : ι, u a * X i ω a := by
      ext ω; simp [PiLp.inner_apply]
    rw [hexp, integral_finsetSum Finset.univ fun a _ ↦
      ((hcoord_Lp i a).integrable one_le_two).const_mul (u a)]
    simp_rw [integral_const_mul, hmean i]; simp [PiLp.inner_apply]
  · have hexp : ∀ k, (fun ω ↦ ⟪X k ω, u⟫) = ∑ a : ι, fun ω ↦ u a * X k ω a := by
      intro k; ext ω; simp [PiLp.inner_apply]
    rw [hexp i, hexp (i + d), covariance_sum_sum (fun a ↦ (hcoord_Lp i a).const_mul (u a))
      (fun b ↦ (hcoord_Lp (i + d) b).const_mul (u b))]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov i d hd a b]; ring

private lemma dotProduct_asymptoticCovMatrix_mulVec {ι : Type*} [Fintype ι] (m₀ : ℕ)
    (Γ₀ : ℕ → Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (Matrix.of fun a b : ι ↦
      Γ₀ 0 a b + ∑ d ∈ Finset.Icc 1 m₀, (Γ₀ d a b + Γ₀ d b a)).mulVec x =
      (∑ a : ι, ∑ b : ι, x a * x b * Γ₀ 0 a b) +
        2 * ∑ d ∈ Finset.Icc 1 m₀, ∑ a : ι, ∑ b : ι, x a * x b * Γ₀ d a b := by
  have h1 : x ⬝ᵥ (Matrix.of fun a b : ι ↦
      Γ₀ 0 a b + ∑ d ∈ Finset.Icc 1 m₀, (Γ₀ d a b + Γ₀ d b a)).mulVec x =
      (∑ a : ι, ∑ b : ι, x a * x b * Γ₀ 0 a b) +
        ∑ a : ι, ∑ b : ι, ∑ d ∈ Finset.Icc 1 m₀, x a * x b * (Γ₀ d a b + Γ₀ d b a) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
    have hpt : ∀ a : ι, x a * (∑ b : ι, (Γ₀ 0 a b +
        ∑ d ∈ Finset.Icc 1 m₀, (Γ₀ d a b + Γ₀ d b a)) * x b) =
        (∑ b : ι, x a * x b * Γ₀ 0 a b) +
          ∑ b : ι, ∑ d ∈ Finset.Icc 1 m₀, x a * x b * (Γ₀ d a b + Γ₀ d b a) := fun a ↦ by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun d _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib]
  rw [h1]
  congr 1
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Icc 1 m₀)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hsplit : ∀ a b : ι, x a * x b * (Γ₀ d a b + Γ₀ d b a) =
      x a * x b * Γ₀ d a b + x a * x b * Γ₀ d b a := fun _ _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have htr : ∑ a : ι, ∑ b : ι, x a * x b * Γ₀ d b a =
      ∑ a : ι, ∑ b : ι, x a * x b * Γ₀ d a b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [htr]; ring

/-- **Positive semidefiniteness of the Hoeffding–Robbins asymptotic covariance matrix**: for a
uniformly bounded `m₀`-dependent sequence `X : ℕ → Ω → EuclideanSpace ℝ ι` with stationary lag-`d`
cross-covariances `Γ₀ d` (`d ≤ m₀`), the matrix
`Γ a b = Γ₀ 0 a b + ∑ d ∈ Finset.Icc 1 m₀, (Γ₀ d a b + Γ₀ d b a)` is symmetric positive
semidefinite. -/
theorem posSemidef_asymptoticCovMatrix_of_isMDependentSeq {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m₀ : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {Γ₀ : ℕ → Matrix ι ι ℝ}
    (hdep : IsMDependentSeq P m₀ X)
    (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbdd : ∃ C, ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ C)
    (hmean : ∀ i a, ∫ ω, X i ω a ∂P = μ a)
    (hcov : ∀ i, ∀ d ≤ m₀, ∀ a b : ι,
      cov[fun ω ↦ X i ω a, fun ω ↦ X (i + d) ω b; P] = Γ₀ d a b) :
    (Matrix.of fun a b : ι ↦
      Γ₀ 0 a b + ∑ d ∈ Finset.Icc 1 m₀, (Γ₀ d a b + Γ₀ d b a)).PosSemidef := by
  let Γ : Matrix ι ι ℝ :=
    Matrix.of fun a b ↦ Γ₀ 0 a b + ∑ d ∈ Finset.Icc 1 m₀, (Γ₀ d a b + Γ₀ d b a)
  have hsymm : Γ.IsHermitian := by
    ext a b
    simp only [Γ, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    have h0 : Γ₀ 0 b a = Γ₀ 0 a b := by
      rw [← hcov 0 0 (Nat.zero_le m₀) b a, ← hcov 0 0 (Nat.zero_le m₀) a b,
        covariance_comm (fun ω ↦ X 0 ω b) (fun ω ↦ X 0 ω a)]
    have hsum : ∑ d ∈ Finset.Icc 1 m₀, (Γ₀ d b a + Γ₀ d a b) =
        ∑ d ∈ Finset.Icc 1 m₀, (Γ₀ d a b + Γ₀ d b a) :=
      Finset.sum_congr rfl fun _ _ ↦ add_comm _ _
    rw [h0, hsum]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  obtain ⟨hdep_u, hmeas_u, ⟨Cu, hCu⟩, _, hcov_u⟩ :=
    isMDependentSeq_inner hdep hmeas hbdd hmean hcov u
  have hLp_u : ∀ i, MemLp (fun ω ↦ ⟪X i ω, u⟫) 2 P :=
    fun i ↦ memLp_two_of_ae_abs_le (hmeas_u i) (hCu i)
  have hnn := nonneg_asymptoticVariance_of_isMDependentSeq hdep_u hLp_u hcov_u
  change 0 ≤ star x ⬝ᵥ Γ.mulVec x
  rw [star_trivial]
  dsimp only [Γ]
  rw [dotProduct_asymptoticCovMatrix_mulVec m₀ Γ₀ x]
  exact hnn

/-- **Multivariate Hoeffding–Robbins (1948) central limit theorem**: for an a.e.-measurable,
uniformly norm-bounded `m₀`-dependent sequence `X : ℕ → Ω → EuclideanSpace ℝ ι` with mean vector
`μ` and stationary lag-`d` cross-covariances `Γ₀ d` (`d ≤ m₀`), the `(√n)⁻¹`-normalized centered
partial sums converge in distribution to `multivariateGaussian 0 Γ`, where
`Γ a b = Γ₀ 0 a b + ∑ d ∈ Finset.Icc 1 m₀, (Γ₀ d a b + Γ₀ d b a)`. -/
theorem tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian_of_isMDependentSeq
    {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m₀ : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι}
    {Γ₀ : ℕ → Matrix ι ι ℝ} {Z : Ω' → EuclideanSpace ℝ ι}
    (hdep : IsMDependentSeq P m₀ X)
    (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbdd : ∃ C, ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ C)
    (hmean : ∀ i a, ∫ ω, X i ω a ∂P = μ a)
    (hcov : ∀ i, ∀ d ≤ m₀, ∀ a b : ι,
      cov[fun ω ↦ X i ω a, fun ω ↦ X (i + d) ω b; P] = Γ₀ d a b)
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (Matrix.of fun a b : ι ↦
          Γ₀ 0 a b + ∑ d ∈ Finset.Icc 1 m₀, (Γ₀ d a b + Γ₀ d b a))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • (∑ i ∈ Finset.range n, X i ω - (n : ℝ) • μ))
      atTop Z (fun _ ↦ P) P' := by
  let Γ : Matrix ι ι ℝ :=
    Matrix.of fun a b ↦ Γ₀ 0 a b + ∑ d ∈ Finset.Icc 1 m₀, (Γ₀ d a b + Γ₀ d b a)
  have hΓ_psd : Γ.PosSemidef :=
    posSemidef_asymptoticCovMatrix_of_isMDependentSeq hdep hmeas hbdd hmean hcov
  have hmeas_norm : ∀ n : ℕ,
      AEMeasurable (fun ω ↦ (√(n : ℝ))⁻¹ • (∑ i ∈ Finset.range n, X i ω - (n : ℝ) • μ)) P :=
    fun n ↦ (measurable_const_smul (√(n : ℝ))⁻¹).comp_aemeasurable
      ((Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦ hmeas i).sub_const _)
  rw [tendstoInDistribution_multivariateGaussian_iff hΓ_psd hmeas_norm hZ]
  intro u
  obtain ⟨hdep_u, hmeas_u, hbdd_u, hmean_u, hcov_u⟩ :=
    isMDependentSeq_inner hdep hmeas hbdd hmean hcov u
  let γu : ℕ → ℝ := fun d ↦ ∑ a : ι, ∑ b : ι, u a * u b * Γ₀ d a b
  have hquad : u.ofLp ⬝ᵥ Γ.mulVec u.ofLp = γu 0 + 2 * ∑ d ∈ Finset.Icc 1 m₀, γu d :=
    dotProduct_asymptoticCovMatrix_mulVec m₀ Γ₀ u.ofLp
  let νu : ℝ≥0 := ⟨u.ofLp ⬝ᵥ Γ.mulVec u.ofLp, hΓ_psd.dotProduct_mulVec_nonneg u.ofLp⟩
  have hνu_eq : (γu 0 + 2 * ∑ d ∈ Finset.Icc 1 m₀, γu d).toNNReal = νu := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (hquad ▸ hΓ_psd.dotProduct_mulVec_nonneg u.ofLp)]
    exact hquad.symm
  have hlaw_id :
      HasLaw (id : ℝ → ℝ) (gaussianReal 0 (γu 0 + 2 * ∑ d ∈ Finset.Icc 1 m₀, γu d).toNNReal)
        (gaussianReal ⟪(0 : EuclideanSpace ℝ ι), u⟫ νu) := by
    rw [inner_zero_left, hνu_eq]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hproj_eq : (fun (n : ℕ) ω ↦
        ⟪(√(n : ℝ))⁻¹ • (∑ i ∈ Finset.range n, X i ω - (n : ℝ) • μ), u⟫) =
      fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, ⟪X i ω, u⟫ - (n : ℝ) * ⟪μ, u⟫) := by
    ext n ω
    rw [real_inner_smul_left, inner_sub_left, sum_inner, real_inner_smul_left]
  rw [hproj_eq]
  exact tendstoInDistribution_inv_sqrt_mul_sum_sub_of_isMDependentSeq hdep_u hmeas_u hbdd_u
    hmean_u hcov_u hlaw_id

end HoeffdingRobbins

/-! ### 4. Concrete Non-Vacuity and Sharpness Witness -/

section Witness

/-- **Concrete `1`-dependent moving-sum Rademacher CLT witness**: on `ℕ → ℝ` equipped with the
infinite product of `TauCeti.Probability.rademacherMeasure`, the adjacent moving sums
`X i ω = ω i + ω (i + 1)` form a `1`-dependent sequence that is not `0`-dependent, has zero mean,
lag-`0` variance `2`, lag-`1` covariance `1`, and asymptotic variance `2 + 2 · 1 = 4 > 0`, with
`(√n)⁻¹ * ∑_{i < n} X i` converging in distribution to `gaussianReal 0 4`. -/
theorem exists_mDependent_clt_witness :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsMDependentSeq P 1 X ∧
      ¬ IsMDependentSeq P 0 X ∧
      (∀ i, AEMeasurable (X i) P) ∧
      (∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ 2) ∧
      (∀ i, ∫ ω, X i ω ∂P = 0) ∧
      (∀ i, cov[X i, X i; P] = 2) ∧
      (∀ i, cov[X i, X (i + 1); P] = 1) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, X i ω)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 4) := by
  let ν : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ Z i ω + Z (i + 1) ω
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ measurable_pi_apply k
  have hZ_ind : iIndepFun Z P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hZ_map : ∀ k, P.map (Z k) = ν :=
    fun k ↦ (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ ν) k).map_eq
  have hZ_bdd : ∀ k, ∀ᵐ ω ∂P, |Z k ω| ≤ 1 := fun k ↦
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hZ_map k)).mono
      fun ω hω ↦ by rcases hω with h1 | h1 <;> simp [h1]
  have hZ_Lp : ∀ k, MemLp (Z k) 2 P :=
    fun k ↦ memLp_two_of_ae_abs_le (hZ_meas k).aemeasurable (hZ_bdd k)
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = 0 := fun k ↦ by
    have h1 := integral_map (hZ_meas k).aemeasurable aestronglyMeasurable_id (μ := P)
    dsimp only [id] at h1
    rw [hZ_map k, TauCeti.Probability.integral_id_rademacherMeasure] at h1
    exact h1.symm
  have hZ_var : ∀ k, Var[Z k; P] = 1 := fun k ↦ by
    have h1 := variance_map aemeasurable_id (hZ_meas k).aemeasurable (μ := P)
    rw [hZ_map k, TauCeti.Probability.variance_id_rademacherMeasure] at h1
    exact h1.symm
  have hZ_cov_ne : ∀ {j k : ℕ}, j ≠ k → cov[Z j, Z k; P] = 0 := fun {j k} hjk ↦
    (hZ_ind.indepFun hjk).covariance_eq_zero (hZ_Lp j) (hZ_Lp k)
  have hX_dep1 : IsMDependentSeq P 1 X :=
    isMDependentSeq_adjPair_of_iIndepFun hZ_ind (fun k ↦ (hZ_meas k).aemeasurable)
      (f := fun _ a b ↦ a + b) fun _ ↦ measurable_add
  have hX_meas : ∀ i, AEMeasurable (X i) P :=
    fun i ↦ ((hZ_meas i).add (hZ_meas (i + 1))).aemeasurable
  have hX_bdd : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ 2 := fun i ↦
    ((hZ_bdd i).and (hZ_bdd (i + 1))).mono fun ω ⟨h1, h2⟩ ↦
      (abs_add_le _ _).trans (by linarith)
  have hX_Lp : ∀ i, MemLp (X i) 2 P := fun i ↦ memLp_two_of_ae_abs_le (hX_meas i) (hX_bdd i)
  have hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
    rw [integral_add ((hZ_Lp i).integrable one_le_two) ((hZ_Lp (i + 1)).integrable one_le_two),
      hZ_mean i, hZ_mean (i + 1), add_zero]
  have hX_cov0 : ∀ i, cov[X i, X i; P] = 2 := fun i ↦ by
    change cov[Z i + Z (i + 1), Z i + Z (i + 1); P] = 2
    rw [covariance_add_left (hZ_Lp i) (hZ_Lp (i + 1)) ((hZ_Lp i).add (hZ_Lp (i + 1))),
      covariance_add_right (hZ_Lp i) (hZ_Lp i) (hZ_Lp (i + 1)),
      covariance_add_right (hZ_Lp (i + 1)) (hZ_Lp i) (hZ_Lp (i + 1)),
      covariance_self (hZ_meas i).aemeasurable, covariance_self (hZ_meas (i + 1)).aemeasurable,
      hZ_var i, hZ_var (i + 1), hZ_cov_ne (by omega), hZ_cov_ne (by omega)]
    norm_num
  have hX_cov1 : ∀ i, cov[X i, X (i + 1); P] = 1 := fun i ↦ by
    change cov[Z i + Z (i + 1), Z (i + 1) + Z (i + 2); P] = 1
    rw [covariance_add_left (hZ_Lp i) (hZ_Lp (i + 1)) ((hZ_Lp (i + 1)).add (hZ_Lp (i + 2))),
      covariance_add_right (hZ_Lp i) (hZ_Lp (i + 1)) (hZ_Lp (i + 2)),
      covariance_add_right (hZ_Lp (i + 1)) (hZ_Lp (i + 1)) (hZ_Lp (i + 2)),
      covariance_self (hZ_meas (i + 1)).aemeasurable, hZ_var (i + 1),
      hZ_cov_ne (by omega), hZ_cov_ne (by omega), hZ_cov_ne (by omega)]
    norm_num
  have hX_not0 : ¬ IsMDependentSeq P 0 X := fun h0 ↦ by
    have hzero := (h0.indepFun (i := 0) (j := 1) (by decide)).covariance_eq_zero
      (hX_Lp 0) (hX_Lp 1)
    linarith [hX_cov1 0]
  let γ : ℕ → ℝ := fun d ↦ if d = 0 then 2 else 1
  have hγ : ∀ i, ∀ d ≤ 1, cov[X i, X (i + d); P] = γ d := by
    intro i d hd; interval_cases d
    · simpa [γ] using hX_cov0 i
    · simpa [γ] using hX_cov1 i
  have hv4 : (γ 0 + 2 * ∑ d ∈ Finset.Icc 1 1, γ d).toNNReal = (4 : ℝ≥0) := by
    apply NNReal.coe_injective; simp [γ]; norm_num
  have hZ_law : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 (γ 0 + 2 * ∑ d ∈ Finset.Icc 1 1, γ d).toNNReal) (gaussianReal 0 4) := by
    rw [hv4]; exact ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨P, inferInstance, X, hX_dep1, hX_not0, hX_meas, hX_bdd, hX_mean, hX_cov0, hX_cov1, ?_⟩
  simpa using tendstoInDistribution_inv_sqrt_mul_sum_sub_of_isMDependentSeq hX_dep1 hX_meas
    ⟨2, hX_bdd⟩ hX_mean hγ hZ_law

end Witness

end ProbabilityTheory
