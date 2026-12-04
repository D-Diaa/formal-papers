/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Probability.SkorokhodSpace.IntervalUniform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
import PaperLib.Probability.SPDE.GaussianIncrementIndependence
import PaperLib.Probability.SPDE.GaussianProjectiveProcess
import PaperLib.Probability.SPDE.KolmogorovIccModification
import PaperLib.Probability.SPDE.NuclearOUGaussian
import PaperLib.Probability.SPDE.NuclearOUKernel
import PaperLib.Probability.SPDE.NuclearOULadder
import PaperLib.Probability.SPDE.NuclearOUMartingale
import PaperLib.Probability.SPDE.SkorokhodRiemannL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic

/-!
# Generalized Ornstein–Uhlenbeck Martingale Problem on Nuclear Fréchet Duals

Unconditional construction under standard Lean axioms of a Borel probability law on
`SkorokhodIcc T (StrongDual ℝ N)` (supported on continuous paths) solving the generalized
Ornstein–Uhlenbeck martingale problem on the strong dual of an arbitrary real nuclear Fréchet
space `N`.

## Main declarations

- `PaperLib.ProbabilityTheory.exists_nuclearOU_law`: existence of a Borel probability measure on
  `SkorokhodIcc T (StrongDual ℝ N)` supported on continuous paths solving the generalized
  Ornstein–Uhlenbeck martingale problem.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace NNReal ProbabilityTheory

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Finite-Sum and Hilbert-Basis Helpers -/

section HilbertBasisHelpers

private lemma exists_finset_exhaustion {ι : Type*} [Countable ι] :
    ∃ F : ℕ → Finset ι, ∀ i : ι, ∃ N : ℕ, ∀ n ≥ N, i ∈ F n := by
  classical
  by_cases hne : Nonempty ι
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    refine ⟨fun n ↦ (Finset.range (n + 1)).image e, fun i ↦ ?_⟩
    obtain ⟨N, rfl⟩ := he i
    exact ⟨N, fun n hn ↦ Finset.mem_image.mpr ⟨N, Finset.mem_range.mpr (by omega), rfl⟩⟩
  · refine ⟨fun _ ↦ ∅, fun i ↦ (hne ⟨i⟩).elim⟩

private lemma memLp_finset_sum_real {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_real {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self _ _))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_finset_sum_ennreal {κ : Type*} (s : Finset κ) {f : κ → ℕ → ℝ≥0∞}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h := (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [add_zero] using h

private lemma tendsto_tsum_tail_sq {ι : Type*} [DecidableEq ι] {c : ι → ℝ}
    (hc : Summable (fun i : ι ↦ c i ^ 2))
    (F : ℕ → Finset ι) (hF : ∀ i : ι, ∃ N : ℕ, ∀ n ≥ N, i ∈ F n) :
    Tendsto (fun n ↦ ∑' i : ι, if i ∈ F n then (0 : ℝ) else c i ^ 2) atTop (𝓝 0) := by
  have hfin_tend : Tendsto (fun n ↦ ∑ i ∈ F n, c i ^ 2) atTop (𝓝 (∑' i : ι, c i ^ 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hc.hasSum ε hε
    choose N hN using hF
    refine ⟨s.sup N, fun n hn ↦ ?_⟩
    have hsub : s ⊆ F n := fun i hi ↦ hN i n ((Finset.le_sup hi).trans hn)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hc.sum_le_tsum (F n) fun _ _ ↦ sq_nonneg _)),
      neg_sub]
    have hle := hc.sum_le_tsum s fun _ _ ↦ sq_nonneg _
    have hmono : ∑ i ∈ s, c i ^ 2 ≤ ∑ i ∈ F n, c i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hs' := hs s le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hs'
    linarith
  have hrew : ∀ n, (∑' i : ι, if i ∈ F n then (0 : ℝ) else c i ^ 2) =
      (∑' i : ι, c i ^ 2) - ∑ i ∈ F n, c i ^ 2 := fun n ↦ by
    have hfin : Summable (fun i : ι ↦ if i ∈ F n then c i ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := F n) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
    have hrem : Summable (fun i : ι ↦ if i ∈ F n then (0 : ℝ) else c i ^ 2) :=
      (hc.sub hfin).congr fun i ↦ by by_cases hi : i ∈ F n <;> simp [hi]
    have hadd := hfin.tsum_add hrem
    have hsum_eq : ∑' i : ι, ((if i ∈ F n then c i ^ 2 else 0) +
        (if i ∈ F n then 0 else c i ^ 2)) = ∑' i : ι, c i ^ 2 := by
      congr 1; ext i; by_cases hi : i ∈ F n <;> simp [hi]
    have hfin_eq : ∑' i : ι, (if i ∈ F n then c i ^ 2 else 0) = ∑ i ∈ F n, c i ^ 2 := by
      rw [tsum_eq_sum (s := F n) (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi)]
      exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
    linarith
  simp_rw [hrew]
  have hsub := (tendsto_const_nhds (x := ∑' i : ι, c i ^ 2)).sub hfin_tend
  rwa [sub_self] at hsub

private lemma tendsto_basis_partial_sum {ι H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    (b : HilbertBasis ι ℝ H₁) (F : ℕ → Finset ι)
    (hF : ∀ i : ι, ∃ N : ℕ, ∀ n ≥ N, i ∈ F n) (z : H₁) :
    Tendsto (fun n ↦ ∑ i ∈ F n, (b.repr z i) • b i) atTop (𝓝 z) := by
  classical
  have hcsq : Summable (fun i : ι ↦ (b.repr z i) ^ 2) := by
    have hm := lp.memℓp (b.repr z)
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hm
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hm
  have hnorm_sq : ∀ n, ‖(∑ i ∈ F n, (b.repr z i) • b i) - z‖ ^ 2 =
      ∑' j : ι, if j ∈ F n then (0 : ℝ) else (b.repr z j) ^ 2 := by
    intro n
    let v : lp (fun _ : ι ↦ ℝ) 2 := b.repr ((∑ i ∈ F n, (b.repr z i) • b i) - z)
    have hv_norm : ‖(∑ i ∈ F n, (b.repr z i) • b i) - z‖ ^ 2 = ∑' j : ι, (v j) ^ 2 := by
      rw [← b.repr.norm_map]
      have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) v
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
    rw [hv_norm]
    congr 1; ext j
    have hvj : v j = if j ∈ F n then 0 else -(b.repr z j) := by
      have hsub : v = (∑ i ∈ F n, (b.repr z i) • b.repr (b i)) - b.repr z := by
        simp [v, map_sub, map_sum, map_smul]
      rw [hsub]
      change (∑ i ∈ F n, (b.repr z i) • b.repr (b i)) j - b.repr z j = _
      have hsum_apply : (∑ i ∈ F n, (b.repr z i) • b.repr (b i)) j =
          ∑ i ∈ F n, (b.repr z i) * b.repr (b i) j := by
        induction F n using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change ((b.repr z a) • b.repr (b a)) j + (∑ i ∈ s, (b.repr z i) • b.repr (b i)) j = _
          rw [ih]; rfl
      rw [hsum_apply]
      have hdelta : ∀ i : ι, b.repr (b i) j = if i = j then 1 else 0 := fun i ↦ by
        rw [b.repr_self]
        by_cases hij : i = j
        · subst hij; simp [lp.single_apply]
        · simp [lp.single_apply, hij, Ne.symm hij]
      simp_rw [hdelta, mul_ite, mul_one, mul_zero]
      by_cases hj : j ∈ F n
      · rw [Finset.sum_ite_eq' (F n) j (fun i ↦ b.repr z i),
          ite_eq_left_iff.mpr fun h ↦ absurd hj h, sub_self,
          ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      · rw [Finset.sum_ite_eq' (F n) j (fun i ↦ b.repr z i),
          ite_eq_right_iff.mpr fun h ↦ absurd h hj, zero_sub,
          ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    rw [hvj]
    split_ifs <;> simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq0 : Tendsto (fun n ↦ ‖(∑ i ∈ F n, (b.repr z i) • b i) - z‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_sq]
    exact tendsto_tsum_tail_sq hcsq F hF
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
  simp only [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

private lemma aemeasurable_hilbertBasisProcess {ι H₁ : Type*} [Countable ι]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [MeasurableSpace H₁] [BorelSpace H₁] [SecondCountableTopology H₁]
    {T : ℝ} (b : HilbertBasis ι ℝ H₁)
    {K : (Set.Icc (0 : ℝ) T × ι) → (Set.Icc (0 : ℝ) T × ι) → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset (Set.Icc (0 : ℝ) T × ι)) (c : I → ℝ),
      0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hK_var : ∀ (t : Set.Icc (0 : ℝ) T) (i : ι), K (t, i) (t, i) ≤ C₀ * w i)
    (t : Set.Icc (0 : ℝ) T) :
    AEMeasurable (hilbertBasisProcess b t) (centeredGaussianProcessMeasure K hK_symm hK_psd) := by
  classical
  obtain ⟨F, hF⟩ := exists_finset_exhaustion (ι := ι)
  have hS_meas : ∀ s : Finset ι,
      Measurable (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦ ∑ i ∈ s, ω (t, i) • b i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (measurable_const : Measurable (fun _ : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦ (0 : H₁)))
    | insert a s ha ih =>
      have hterm : Measurable (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦ ω (t, a) • b a) :=
        continuous_smul.measurable.comp ((measurable_pi_apply (t, a)).prodMk measurable_const)
      have hadd : Measurable (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦
          ω (t, a) • b a + ∑ i ∈ s, ω (t, i) • b i) :=
        continuous_add.measurable.comp (hterm.prodMk ih)
      simpa only [Finset.sum_insert ha] using hadd
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hS_meas (F n)).aemeasurable) ?_
  filter_upwards [ae_memLp_hilbertBasisProcess hK_symm hK_psd hC₀ hw_nn hw_sum hK_var t] with ω hω
  rw [hilbertBasisProcess_of_memLp b t ω hω]
  let z : H₁ := b.repr.symm ⟨fun i ↦ ω (t, i), hω⟩
  have hrepr : ∀ i : ι, b.repr z i = ω (t, i) := fun i ↦ by
    change (b.repr (b.repr.symm ⟨fun i ↦ ω (t, i), hω⟩)) i = ω (t, i)
    rw [LinearIsometryEquiv.apply_symm_apply]
  exact (tendsto_basis_partial_sum b F hF z).congr fun n ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [hrepr i]

private lemma integral_inner_hilbertBasisProcess_zero {ι H₁ : Type*} [Countable ι]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    {T : ℝ} (b : HilbertBasis ι ℝ H₁)
    {K : (Set.Icc (0 : ℝ) T × ι) → (Set.Icc (0 : ℝ) T × ι) → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset (Set.Icc (0 : ℝ) T × ι)) (c : I → ℝ),
      0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hK_var : ∀ (t : Set.Icc (0 : ℝ) T) (i : ι), K (t, i) (t, i) ≤ C₀ * w i)
    (t : Set.Icc (0 : ℝ) T) (u : H₁) :
    ∫ ω, ⟪hilbertBasisProcess b t ω, u⟫_ℝ
      ∂(centeredGaussianProcessMeasure K hK_symm hK_psd) = 0 := by
  let P := centeredGaussianProcessMeasure K hK_symm hK_psd
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_centeredGaussianProcessMeasure hK_symm hK_psd
  obtain ⟨F, hF⟩ := exists_finset_exhaustion (ι := ι)
  have hL2 := tendsto_L2_inner_hilbertBasisProcess b hK_symm hK_psd hC₀ hw_nn hw_sum hK_var F hF t u
  have hSn_mem : ∀ n, MemLp (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦
      ∑ i ∈ F n, (b.repr u i) * ω (t, i)) 2 P := fun n ↦
    memLp_finset_sum_real (F n) fun i _ ↦ by
      let I : Finset (Set.Icc (0 : ℝ) T × ι) := {(t, i)}
      exact (((hasGaussianLaw_restrict_centeredGaussianProcessMeasure hK_symm hK_psd I).map
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
          ⟨(t, i), Finset.mem_singleton_self _⟩)).memLp_two).const_mul _
  have htend := SkorokhodRiemann.tendsto_integral_of_tendsto_L2 hSn_mem hL2.2.1 hL2.2.2
  have h0 : ∀ n, ∫ ω, (∑ i ∈ F n, (b.repr u i) * ω (t, i)) ∂P = 0 := fun n ↦ by
    rw [integral_finset_sum_real (F n) fun i _ ↦ by
      let I : Finset (Set.Icc (0 : ℝ) T × ι) := {(t, i)}
      have hm : MemLp (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦ ω (t, i)) 2 P :=
        ((hasGaussianLaw_restrict_centeredGaussianProcessMeasure hK_symm hK_psd I).map
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
            ⟨(t, i), Finset.mem_singleton_self _⟩)).memLp_two
      exact (hm.integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, integral_eval_centeredGaussianProcessMeasure, mul_zero]
  simp_rw [h0] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private lemma integral_mul_inner_hilbertBasisProcess_eq {ι H₁ : Type*} [Countable ι]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    {T : ℝ} (b : HilbertBasis ι ℝ H₁)
    {K : (Set.Icc (0 : ℝ) T × ι) → (Set.Icc (0 : ℝ) T × ι) → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset (Set.Icc (0 : ℝ) T × ι)) (c : I → ℝ),
      0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hK_var : ∀ (t : Set.Icc (0 : ℝ) T) (i : ι), K (t, i) (t, i) ≤ C₀ * w i)
    (s t : Set.Icc (0 : ℝ) T) (BL : H₁ →L[ℝ] H₁ →L[ℝ] ℝ)
    (hBL : ∀ i j : ι, K (s, i) (t, j) = BL (b i) (b j)) (u v : H₁) :
    ∫ ω, ⟪hilbertBasisProcess b s ω, u⟫_ℝ * ⟪hilbertBasisProcess b t ω, v⟫_ℝ
      ∂(centeredGaussianProcessMeasure K hK_symm hK_psd) = BL u v := by
  let P := centeredGaussianProcessMeasure K hK_symm hK_psd
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_centeredGaussianProcessMeasure hK_symm hK_psd
  obtain ⟨F, hF⟩ := exists_finset_exhaustion (ι := ι)
  have hL2s := tendsto_L2_inner_hilbertBasisProcess b hK_symm hK_psd hC₀ hw_nn hw_sum hK_var
    F hF s u
  have hL2t := tendsto_L2_inner_hilbertBasisProcess b hK_symm hK_psd hC₀ hw_nn hw_sum hK_var
    F hF t v
  have hpair_mem : ∀ (r : Set.Icc (0 : ℝ) T) (k : ι),
      MemLp (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦ ω (r, k)) 2 P := fun r k ↦ by
    let I : Finset (Set.Icc (0 : ℝ) T × ι) := {(r, k)}
    exact ((hasGaussianLaw_restrict_centeredGaussianProcessMeasure hK_symm hK_psd I).map
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
        ⟨(r, k), Finset.mem_singleton_self _⟩)).memLp_two
  have hSn_mem : ∀ (r : Set.Icc (0 : ℝ) T) (z : H₁) (n : ℕ),
      MemLp (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦ ∑ i ∈ F n, (b.repr z i) * ω (r, i)) 2 P :=
    fun r z n ↦ memLp_finset_sum_real (F n) fun i _ ↦ (hpair_mem r i).const_mul _
  have htend := SkorokhodRiemann.tendsto_integral_mul_of_tendsto_L2 (hSn_mem s u) (hSn_mem t v)
    hL2s.2.1 hL2t.2.1 hL2s.2.2 hL2t.2.2
  have hfin : ∀ n, ∫ ω, (∑ i ∈ F n, (b.repr u i) * ω (s, i)) *
        (∑ j ∈ F n, (b.repr v j) * ω (t, j)) ∂P =
      BL (∑ i ∈ F n, (b.repr u i) • b i) (∑ j ∈ F n, (b.repr v j) • b j) := by
    intro n
    have hint_ij : ∀ i j : ι, Integrable (fun ω : (Set.Icc (0 : ℝ) T × ι) → ℝ ↦
        (b.repr u i) * (b.repr v j) * (ω (s, i) * ω (t, j))) P := fun i j ↦
      ((hpair_mem s i).integrable_mul (hpair_mem t j)).const_mul _
    have hprod_eq : ∀ ω : (Set.Icc (0 : ℝ) T × ι) → ℝ,
        (∑ i ∈ F n, (b.repr u i) * ω (s, i)) * (∑ j ∈ F n, (b.repr v j) * ω (t, j)) =
          ∑ i ∈ F n, ∑ j ∈ F n, (b.repr u i) * (b.repr v j) * (ω (s, i) * ω (t, j)) := by
      intro ω; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hprod_eq]
    rw [integral_finset_sum_real (F n) fun i _ ↦
      integrable_finset_sum_real (F n) fun j _ ↦ hint_ij i j]
    have hinner : ∀ i ∈ F n,
        ∫ ω, (∑ j ∈ F n, (b.repr u i) * (b.repr v j) * (ω (s, i) * ω (t, j))) ∂P =
          ∑ j ∈ F n, (b.repr u i) * (b.repr v j) * BL (b i) (b j) := by
      intro i _
      rw [integral_finset_sum_real (F n) fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_mul_eval_centeredGaussianProcessMeasure, hBL]
    rw [Finset.sum_congr rfl hinner]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hBL_tend : Tendsto (fun n ↦
      BL (∑ i ∈ F n, (b.repr u i) • b i) (∑ j ∈ F n, (b.repr v j) • b j)) atTop (𝓝 (BL u v)) := by
    let un : ℕ → H₁ := fun n ↦ ∑ i ∈ F n, (b.repr u i) • b i
    let vn : ℕ → H₁ := fun n ↦ ∑ j ∈ F n, (b.repr v j) • b j
    have hun : Tendsto (fun n ↦ ‖un n - u‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_basis_partial_sum b F hF u)
    have hvn : Tendsto (fun n ↦ ‖vn n - v‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_basis_partial_sum b F hF v)
    have hvn_norm : Tendsto (fun n ↦ ‖vn n‖) atTop (𝓝 ‖v‖) :=
      (tendsto_basis_partial_sum b F hF v).norm
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Tendsto (fun n ↦ ‖BL‖ * ‖un n - u‖ * ‖vn n‖ + ‖BL‖ * ‖u‖ * ‖vn n - v‖)
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul hun).mul hvn_norm).add (tendsto_const_nhds.mul hvn)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hupper
    have hsplit : BL (un n) (vn n) - BL u v = BL (un n - u) (vn n) + BL u (vn n - v) := by
      simp only [map_sub, sub_apply]; ring
    rw [hsplit]
    calc ‖BL (un n - u) (vn n) + BL u (vn n - v)‖
        ≤ ‖BL (un n - u) (vn n)‖ + ‖BL u (vn n - v)‖ := norm_add_le _ _
      _ ≤ ‖BL‖ * ‖un n - u‖ * ‖vn n‖ + ‖BL‖ * ‖u‖ * ‖vn n - v‖ :=
          add_le_add (BL.le_opNorm₂ _ _) (BL.le_opNorm₂ _ _)
  simp_rw [hfin] at htend
  exact tendsto_nhds_unique htend hBL_tend

private lemma hasGaussianLaw_inner_hilbertBasisProcess {ι H₁ : Type*} [Countable ι]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    {T : ℝ} (b : HilbertBasis ι ℝ H₁)
    {K : (Set.Icc (0 : ℝ) T × ι) → (Set.Icc (0 : ℝ) T × ι) → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset (Set.Icc (0 : ℝ) T × ι)) (c : I → ℝ),
      0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hK_var : ∀ (t : Set.Icc (0 : ℝ) T) (i : ι), K (t, i) (t, i) ≤ C₀ * w i)
    (k : ℕ) (ts : Fin k → Set.Icc (0 : ℝ) T) (us : Fin k → H₁) :
    HasGaussianLaw (fun ω (j : Fin k) ↦ ⟪hilbertBasisProcess b (ts j) ω, us j⟫_ℝ)
      (centeredGaussianProcessMeasure K hK_symm hK_psd) := by
  classical
  let P := centeredGaussianProcessMeasure K hK_symm hK_psd
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_centeredGaussianProcessMeasure hK_symm hK_psd
  obtain ⟨F, hF⟩ := exists_finset_exhaustion (ι := ι)
  have hL2 : ∀ j : Fin k, _ := fun j ↦
    tendsto_L2_inner_hilbertBasisProcess b hK_symm hK_psd hC₀ hw_nn hw_sum hK_var F hF (ts j) (us j)
  let Xn : ℕ → ((Set.Icc (0 : ℝ) T × ι) → ℝ) → Fin k → ℝ := fun n ω j ↦
    ∑ i ∈ F n, (b.repr (us j) i) * ω (ts j, i)
  have hXn_gauss : ∀ n : ℕ, HasGaussianLaw (Xn n) P := by
    intro n
    let I : Finset (Set.Icc (0 : ℝ) T × ι) :=
      Finset.univ.biUnion fun j : Fin k ↦ (F n).image fun i ↦ (ts j, i)
    let L : (I → ℝ) →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.pi fun j : Fin k ↦
      ∑ i ∈ F n,
        (b.repr (us j) i) •
          (if hi : (ts j, i) ∈ I then
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨(ts j, i), hi⟩
          else 0)
    have hcomp : Xn n = fun ω ↦ L (I.restrict ω) := by
      ext ω j
      simp only [Xn, L, ContinuousLinearMap.pi_apply, FunLike.coe_sum,
        Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hmem : (ts j, i) ∈ I :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
      simp [hmem]
    rw [hcomp]
    exact (hasGaussianLaw_restrict_centeredGaussianProcessMeasure hK_symm hK_psd I).map_fun L
  have hY_meas : AEMeasurable (fun ω (j : Fin k) ↦ ⟪hilbertBasisProcess b (ts j) ω, us j⟫_ℝ) P :=
    aemeasurable_pi_iff.mpr fun j ↦ (hL2 j).1.aemeasurable
  have hY_mem : MemLp (fun ω (j : Fin k) ↦ ⟪hilbertBasisProcess b (ts j) ω, us j⟫_ℝ) 2 P := by
    change eLpNorm (fun ω (j : Fin k) ↦ ⟪hilbertBasisProcess b (ts j) ω, us j⟫_ℝ) 2 P < ∞
    exact lt_of_le_of_lt (SkorokhodRiemann.eLpNorm_pi_le_sum fun j ↦ (hL2 j).1)
      (ENNReal.sum_lt_top.mpr fun j _ ↦ (hL2 j).2.1)
  have hSn_meas : ∀ n j, AEStronglyMeasurable (fun ω ↦ Xn n ω j) P := fun n j ↦
    (Finset.measurable_sum (F n) fun i _ ↦
      measurable_const.mul (measurable_pi_apply (ts j, i))).aestronglyMeasurable
  have htend : Tendsto (fun n ↦
      eLpNorm (fun ω ↦ Xn n ω - fun j ↦ ⟪hilbertBasisProcess b (ts j) ω, us j⟫_ℝ) 2 P)
      atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun n ↦ ∑ j : Fin k,
        eLpNorm (fun ω ↦ Xn n ω j - ⟪hilbertBasisProcess b (ts j) ω, us j⟫_ℝ) 2 P)
        atTop (𝓝 0) :=
      tendsto_finset_sum_ennreal Finset.univ fun j _ ↦ (hL2 j).2.2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum0 (fun _ ↦ bot_le)
      fun n ↦ SkorokhodRiemann.eLpNorm_pi_le_sum fun j ↦ (hSn_meas n j).sub (hL2 j).1
  exact GaussianProjective.hasGaussianLaw_of_tendsto_L2 hXn_gauss hY_meas hY_mem htend

end HilbertBasisHelpers

/-! ### Part 2: Main Existence Theorem for Generalized Nuclear OU Processes -/

section NuclearOUExistence

private lemma nuclearOU_law_properties_of_gaussian_path
    {N Ω : Type*} [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [ContinuousSMul ℝ N]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N}
    (hS0 : S 0 = ContinuousLinearMap.id ℝ N)
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    (hSduhamel : ∀ (x : N) (φ : StrongDual ℝ N) (t : ℝ), 0 ≤ t →
      φ (S t x) - φ x = ∫ r in (0 : ℝ)..t, φ (S r (A x)))
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    (hB_symm : ∀ x y : N, B x y = B y x) (hQ₀_symm : ∀ x y : N, Q₀ x y = Q₀ y x)
    {p₀ h₀ : Seminorm ℝ N} (hp₀_cont : Continuous p₀)
    (hp₀Q : ∀ x y : N, |Q₀ x y| ≤ p₀ x * p₀ y) (hp₀B : ∀ x y : N, |B x y| ≤ p₀ x * p₀ y)
    (hSdom : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x : N, p₀ (S r x) ≤ h₀ x)
    (Φ : Ω → SkorokhodIcc T (StrongDual ℝ N)) (hΦ_meas : Measurable Φ)
    (hΦ_cont : ∀ ω, Φ ω ∈ Set.range (SkorokhodIcc.ofContinuous :
      C(Set.Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N)))
    (hZ'_cont : ∀ (x : N) (ω : Ω), Continuous (fun t : Set.Icc (0 : ℝ) T ↦ Φ ω t x))
    (hZ'_joint : ∀ x : N, Measurable (Function.uncurry fun t ω ↦ Φ ω t x))
    (hZ'_mem : ∀ (t : Set.Icc (0 : ℝ) T) (x : N), MemLp (fun ω ↦ Φ ω t x) 2 P)
    (hZ'_mean : ∀ (t : Set.Icc (0 : ℝ) T) (x : N), ∫ ω, Φ ω t x ∂P = 0)
    (hZ'_cov : ∀ (s t : Set.Icc (0 : ℝ) T) (x y : N),
      ∫ ω, Φ ω s x * Φ ω t y ∂P = nuclearOUKernel S B Q₀ s t x y)
    (hZ'_gauss : ∀ (k : ℕ) (ts : Fin k → Set.Icc (0 : ℝ) T) (xs : Fin k → N),
      HasGaussianLaw (fun ω (j : Fin k) ↦ Φ ω (ts j) (xs j)) P)
    (hZ'_inc : ∀ (x : N) (s t : Set.Icc (0 : ℝ) T),
      ∫ ω, (Φ ω s x - Φ ω t x) ^ 2 ∂P ≤ (1 + T + T ^ 2) * h₀ x ^ 2 * |(s : ℝ) - (t : ℝ)|) :
    ∃ ν : MeasureTheory.ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)),
      (ν.toMeasure (Set.range (SkorokhodIcc.ofContinuous :
        C(Set.Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))) = 1) ∧
      (∀ x : N, ν.toMeasure.map (fun Y ↦ Y ⟨0, le_rfl, hT.le⟩ x) =
        gaussianReal 0 (Real.toNNReal (Q₀ x x))) ∧
      (∀ (x : N) (t : Set.Icc (0 : ℝ) T),
        Integrable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦
          Y t x - Y ⟨0, le_rfl, hT.le⟩ x -
            ∫ r in (0 : ℝ)..(t : ℝ), Set.IccExtend hT.le (fun u ↦ Y u (A x)) r) ν.toMeasure ∧
        Integrable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦
          (Y t x - Y ⟨0, le_rfl, hT.le⟩ x -
            ∫ r in (0 : ℝ)..(t : ℝ), Set.IccExtend hT.le (fun u ↦ Y u (A x)) r) ^ 2 -
            (t : ℝ) * B x x) ν.toMeasure) ∧
      (∀ (x : N) (s t : Set.Icc (0 : ℝ) T), s ≤ t →
        ∀ (m : ℕ) (τ : Fin m → Set.Icc (0 : ℝ) T), (∀ i, τ i ≤ s) →
          ∀ (v : Fin m → N) (Ψ : (Fin m → ℝ) →ᵇ ℝ),
            let M := fun (u : Set.Icc (0 : ℝ) T) (Y : SkorokhodIcc T (StrongDual ℝ N)) ↦
              Y u x - Y ⟨0, le_rfl, hT.le⟩ x -
                ∫ r in (0 : ℝ)..(u : ℝ), Set.IccExtend hT.le (fun w ↦ Y w (A x)) r
            (∫ Y, Ψ (fun i ↦ Y (τ i) (v i)) * (M t Y - M s Y) ∂ν.toMeasure = 0) ∧
            (∫ Y, Ψ (fun i ↦ Y (τ i) (v i)) *
              ((M t Y ^ 2 - (t : ℝ) * B x x) - (M s Y ^ 2 - (s : ℝ) * B x x))
              ∂ν.toMeasure = 0)) := by
  have _ : IsProbabilityMeasure (P.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr inferInstance
  let ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)) := ⟨P.map Φ, inferInstance⟩
  let Z' : Set.Icc (0 : ℝ) T → N → Ω → ℝ := fun t x ω ↦ Φ ω t x
  have hC₁ : 0 ≤ 1 + T + T ^ 2 := by nlinarith
  have hZ'_meas : ∀ (t : Set.Icc (0 : ℝ) T) (x : N), Measurable (Z' t x) := fun t x ↦
    (hZ'_joint x).comp (measurable_const.prodMk measurable_id)
  have hSkor_eval_meas : ∀ (u : Set.Icc (0 : ℝ) T) (x : N),
      Measurable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y u x) := fun u x ↦
    (SkorokhodIcc.measurable_eval u).comp (SkorokhodIcc.measurable_evalDual x)
  have hSkor_int_meas : ∀ (u : Set.Icc (0 : ℝ) T) (x : N),
      Measurable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦
        ∫ r in (0 : ℝ)..(u : ℝ), Set.IccExtend hT.le (fun w ↦ Y w x) r) := fun u x ↦
    (SkorokhodRiemann.measurable_intervalIntegral_skorokhodIcc hT u).comp
      (SkorokhodIcc.measurable_evalDual x)
  refine ⟨ν, ?_, ?_, ?_, ?_⟩
  · have hpre : Φ ⁻¹' (Set.range (SkorokhodIcc.ofContinuous :
        C(Set.Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))) = Set.univ :=
      Set.eq_univ_iff_forall.mpr hΦ_cont
    have hle : (1 : ℝ≥0∞) ≤ ν.toMeasure (Set.range (SkorokhodIcc.ofContinuous :
        C(Set.Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))) := by
      calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
        _ = P (Φ ⁻¹' Set.range SkorokhodIcc.ofContinuous) := by rw [hpre]
        _ ≤ (P.map Φ) (Set.range SkorokhodIcc.ofContinuous) :=
            Measure.le_map_apply hΦ_meas.aemeasurable _
    exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) hle
  · intro x
    change (P.map Φ).map (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y ⟨0, le_rfl, hT.le⟩ x) =
      gaussianReal 0 (Real.toNNReal (Q₀ x x))
    rw [Measure.map_map (hSkor_eval_meas ⟨0, le_rfl, hT.le⟩ x) hΦ_meas]
    have hG1 : HasGaussianLaw (Z' ⟨0, le_rfl, hT.le⟩ x) P := by
      simpa using (hZ'_gauss 1 (fun _ ↦ ⟨0, le_rfl, hT.le⟩) (fun _ ↦ x)).map_fun
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
    have hlaw := hG1.map_eq_gaussianReal
    have hmean0 : P[Z' ⟨0, le_rfl, hT.le⟩ x] = 0 := hZ'_mean ⟨0, le_rfl, hT.le⟩ x
    have hvar0 : Var[Z' ⟨0, le_rfl, hT.le⟩ x; P] = Q₀ x x := by
      rw [variance_eq_sub (hZ'_mem ⟨0, le_rfl, hT.le⟩ x), hmean0, zero_pow two_ne_zero, sub_zero]
      have hsq : ∫ ω, (Z' ⟨0, le_rfl, hT.le⟩ x ω) ^ 2 ∂P = nuclearOUKernel S B Q₀ 0 0 x x := by
        simp_rw [sq]; exact hZ'_cov ⟨0, le_rfl, hT.le⟩ ⟨0, le_rfl, hT.le⟩ x x
      change (∫ ω, (Z' ⟨0, le_rfl, hT.le⟩ x ω) ^ 2 ∂P) = Q₀ x x
      rw [hsq, nuclearOUKernel_zero_zero hS0]
    rwa [hmean0, hvar0] at hlaw
  · intro x t
    let M_skor : SkorokhodIcc T (StrongDual ℝ N) → ℝ := fun Y ↦
      Y t x - Y ⟨0, le_rfl, hT.le⟩ x -
        ∫ r in (0 : ℝ)..(t : ℝ), Set.IccExtend hT.le (fun u ↦ Y u (A x)) r
    have hM_skor_meas : Measurable M_skor :=
      ((hSkor_eval_meas t x).sub (hSkor_eval_meas ⟨0, le_rfl, hT.le⟩ x)).sub
        (hSkor_int_meas t (A x))
    have hM_mem : MemLp (M_skor ∘ Φ) 2 P :=
      (nuclearOU_increment_moments hT hS0 hScont hSduhamel hB_symm hQ₀_symm hp₀_cont hp₀Q hp₀B
        hSdom Z' hZ'_cont hZ'_joint hZ'_mem hZ'_mean hZ'_cov hZ'_inc x t t le_rfl).1
    constructor
    · exact (integrable_map_measure hM_skor_meas.aestronglyMeasurable hΦ_meas.aemeasurable).mpr
        (hM_mem.integrable one_le_two)
    · have hsq_meas : Measurable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦
          M_skor Y ^ 2 - (t : ℝ) * B x x) := (hM_skor_meas.pow_const 2).sub measurable_const
      exact (integrable_map_measure hsq_meas.aestronglyMeasurable hΦ_meas.aemeasurable).mpr
        (hM_mem.integrable_sq.sub (integrable_const _))
  · intro x s t hst m τ hτ v Ψ
    dsimp only
    let M_skor : Set.Icc (0 : ℝ) T → SkorokhodIcc T (StrongDual ℝ N) → ℝ := fun u Y ↦
      Y u x - Y ⟨0, le_rfl, hT.le⟩ x -
        ∫ r in (0 : ℝ)..(u : ℝ), Set.IccExtend hT.le (fun w ↦ Y w (A x)) r
    have hM_skor_meas : ∀ u, Measurable (M_skor u) := fun u ↦
      ((hSkor_eval_meas u x).sub (hSkor_eval_meas ⟨0, le_rfl, hT.le⟩ x)).sub
        (hSkor_int_meas u (A x))
    have hP_skor_meas : Measurable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦
        Ψ (fun i : Fin m ↦ Y (τ i) (v i))) :=
      Ψ.continuous.measurable.comp (measurable_pi_iff.mpr fun i ↦ hSkor_eval_meas (τ i) (v i))
    let Ms : Ω → ℝ := M_skor s ∘ Φ
    let Mt : Ω → ℝ := M_skor t ∘ Φ
    let ΔM : Ω → ℝ := fun ω ↦ Z' t x ω - Z' s x ω -
      ∫ r in (s : ℝ)..(t : ℝ), Set.IccExtend hT.le (fun w ↦ Z' w (A x) ω) r
    let Pvec : Ω → Fin m → ℝ := fun ω i ↦ Z' (τ i) (v i) ω
    have hΔM_eq : ∀ ω, Mt ω - Ms ω = ΔM ω := fun ω ↦ by
      have hc : Continuous (Set.IccExtend hT.le (fun w ↦ Z' w (A x) ω)) :=
        (hZ'_cont (A x) ω).comp continuous_projIcc
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (a := (0 : ℝ)) (b := (s : ℝ)) (μ := volume))
        (hc.intervalIntegrable (a := (s : ℝ)) (b := (t : ℝ)) (μ := volume))
      dsimp only [Mt, Ms, ΔM, Function.comp_apply, M_skor, Z'] at hadd ⊢
      linarith
    obtain ⟨hMs_mem, hΔM_mem, hΔM_mean, horth_past, horth_Ms, hΔM_sq⟩ :=
      nuclearOU_increment_moments hT hS0 hScont hSduhamel hB_symm hQ₀_symm hp₀_cont hp₀Q hp₀B
        hSdom Z' hZ'_cont hZ'_joint hZ'_mem hZ'_mean hZ'_cov hZ'_inc x s t hst
    have hindep_ΔM :
        IndepFun (fun (ω : Ω) (i : Option (Fin m)) ↦ Option.elim i (Ms ω) (Pvec ω)) ΔM P :=
      nuclearOU_increment_indep hT Z' hZ'_cont hZ'_joint hZ'_mem hZ'_gauss x
        (mul_nonneg hC₁ (sq_nonneg _)) (hZ'_inc (A x)) s t hst m τ v
        hΔM_mean (fun i ↦ horth_past (τ i) (hτ i) (v i)) horth_Ms
    have hindep_Pvec : IndepFun Pvec ΔM P :=
      hindep_ΔM.comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (some k)) measurable_id
    have hPsi_Pvec_meas : Measurable (fun ω ↦ Ψ (Pvec ω)) :=
      Ψ.continuous.measurable.comp (measurable_pi_iff.mpr fun k ↦ hZ'_meas (τ k) (v k))
    have hMs_meas : Measurable Ms := (hM_skor_meas s).comp hΦ_meas
    have hΔM_meas : Measurable ΔM := by
      have hfun : ΔM = fun ω ↦ Mt ω - Ms ω := funext fun ω ↦ (hΔM_eq ω).symm
      rw [hfun]
      exact ((hM_skor_meas t).comp hΦ_meas).sub hMs_meas
    constructor
    · have hmeas_all : Measurable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦
          Ψ (fun i ↦ Y (τ i) (v i)) * (M_skor t Y - M_skor s Y)) :=
        hP_skor_meas.mul ((hM_skor_meas t).sub (hM_skor_meas s))
      change ∫ Y, Ψ (fun i ↦ Y (τ i) (v i)) * (M_skor t Y - M_skor s Y) ∂(P.map Φ) = 0
      rw [integral_map hΦ_meas.aemeasurable hmeas_all.aestronglyMeasurable]
      change ∫ ω, Ψ (Pvec ω) * (Mt ω - Ms ω) ∂P = 0
      simp_rw [hΔM_eq]
      have hind1 : IndepFun (fun ω ↦ Ψ (Pvec ω)) ΔM P :=
        hindep_Pvec.comp Ψ.continuous.measurable measurable_id
      rw [hind1.integral_fun_mul_eq_mul_integral hPsi_Pvec_meas.aestronglyMeasurable
        hΔM_mem.aestronglyMeasurable, hΔM_mean, mul_zero]
    · have hmeas_all : Measurable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦
          Ψ (fun i ↦ Y (τ i) (v i)) *
            ((M_skor t Y ^ 2 - (t : ℝ) * B x x) - (M_skor s Y ^ 2 - (s : ℝ) * B x x))) :=
        hP_skor_meas.mul
          ((((hM_skor_meas t).pow_const 2).sub measurable_const).sub
            (((hM_skor_meas s).pow_const 2).sub measurable_const))
      change ∫ Y, Ψ (fun i ↦ Y (τ i) (v i)) *
          ((M_skor t Y ^ 2 - (t : ℝ) * B x x) - (M_skor s Y ^ 2 - (s : ℝ) * B x x))
        ∂(P.map Φ) = 0
      rw [integral_map hΦ_meas.aemeasurable hmeas_all.aestronglyMeasurable]
      change ∫ ω, Ψ (Pvec ω) *
          ((Mt ω ^ 2 - (t : ℝ) * B x x) - (Ms ω ^ 2 - (s : ℝ) * B x x)) ∂P = 0
      have hdecomp : ∀ ω, Ψ (Pvec ω) *
            ((Mt ω ^ 2 - (t : ℝ) * B x x) - (Ms ω ^ 2 - (s : ℝ) * B x x)) =
          (2 * Ψ (Pvec ω) * Ms ω) * ΔM ω +
            Ψ (Pvec ω) * (ΔM ω ^ 2 - ((t : ℝ) - (s : ℝ)) * B x x) := fun ω ↦ by
        have hmt : Mt ω = Ms ω + ΔM ω := by linarith [hΔM_eq ω]
        rw [hmt]; ring
      simp_rw [hdecomp]
      have hterm1_int : Integrable (fun ω ↦ (2 * Ψ (Pvec ω) * Ms ω) * ΔM ω) P := by
        refine ((hMs_mem.integrable_mul hΔM_mem).norm.const_mul (2 * ‖Ψ‖)).mono'
          (((measurable_const.mul hPsi_Pvec_meas).mul hMs_meas).mul hΔM_meas).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        change ‖(2 * Ψ (Pvec ω) * Ms ω) * ΔM ω‖ ≤ 2 * ‖Ψ‖ * ‖Ms ω * ΔM ω‖
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos two_pos,
          mul_assoc (2 * ‖Ψ (Pvec ω)‖)]
        have h1 : ‖Ψ (Pvec ω)‖ ≤ ‖Ψ‖ := Ψ.norm_coe_le_norm _
        gcongr
      have hterm2_int : Integrable (fun ω ↦
          Ψ (Pvec ω) * (ΔM ω ^ 2 - ((t : ℝ) - (s : ℝ)) * B x x)) P := by
        refine ((hΔM_mem.integrable_sq.sub
            (integrable_const (((t : ℝ) - (s : ℝ)) * B x x))).norm.const_mul ‖Ψ‖).mono'
          (hPsi_Pvec_meas.mul ((hΔM_meas.pow_const 2).sub measurable_const)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        change ‖Ψ (Pvec ω) * (ΔM ω ^ 2 - ((t : ℝ) - (s : ℝ)) * B x x)‖ ≤
          ‖Ψ‖ * ‖ΔM ω ^ 2 - ((t : ℝ) - (s : ℝ)) * B x x‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (Ψ.norm_coe_le_norm _) (norm_nonneg _)
      rw [integral_add hterm1_int hterm2_int]
      have hI1 : ∫ ω, (2 * Ψ (Pvec ω) * Ms ω) * ΔM ω ∂P = 0 := by
        let g₁ : (Option (Fin m) → ℝ) → ℝ := fun u ↦ 2 * Ψ (fun k ↦ u (some k)) * u none
        have hg₁_meas : Measurable g₁ :=
          (measurable_const.mul (Ψ.continuous.measurable.comp
            (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (some k)))).mul
            (measurable_pi_apply none)
        have hind1 : IndepFun (fun ω ↦ 2 * Ψ (Pvec ω) * Ms ω) ΔM P :=
          hindep_ΔM.comp hg₁_meas measurable_id
        rw [hind1.integral_fun_mul_eq_mul_integral
          ((measurable_const.mul hPsi_Pvec_meas).mul hMs_meas).aestronglyMeasurable
          hΔM_mem.aestronglyMeasurable, hΔM_mean, mul_zero]
      have hI2 : ∫ ω, Ψ (Pvec ω) * (ΔM ω ^ 2 - ((t : ℝ) - (s : ℝ)) * B x x) ∂P = 0 := by
        let g₂ : ℝ → ℝ := fun r ↦ r ^ 2 - ((t : ℝ) - (s : ℝ)) * B x x
        have hg₂_meas : Measurable g₂ := (measurable_id.pow_const 2).sub measurable_const
        have hind2 : IndepFun (fun ω ↦ Ψ (Pvec ω))
            (fun ω ↦ ΔM ω ^ 2 - ((t : ℝ) - (s : ℝ)) * B x x) P :=
          hindep_Pvec.comp Ψ.continuous.measurable hg₂_meas
        have hmean2 : ∫ ω, (ΔM ω ^ 2 - ((t : ℝ) - (s : ℝ)) * B x x) ∂P = 0 := by
          rw [integral_sub hΔM_mem.integrable_sq (integrable_const _), integral_const,
            Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, hΔM_sq, sub_self]
        rw [hind2.integral_fun_mul_eq_mul_integral hPsi_Pvec_meas.aestronglyMeasurable
          ((hΔM_meas.pow_const 2).sub measurable_const).aestronglyMeasurable, hmean2, mul_zero]
      rw [hI1, hI2, add_zero]

/-- **Existence of a continuous-path generalized Ornstein–Uhlenbeck law on a nuclear Fréchet
strong dual**: given a strongly continuous family `S` of continuous linear operators on `[0, ∞)`
with `S 0 = id` and continuous operator `A` satisfying the weak Duhamel identity and symmetric
positive-semidefinite continuous bilinear forms `B, Q₀` on a real nuclear Fréchet space `N`, there
exists a Borel probability measure `ν` on `SkorokhodIcc T (StrongDual ℝ N)` supported on continuous
paths whose time-`0` projections have centered Gaussian law $\mathcal{N}(0, Q_0(x, x))$ and which
solves the generalized Ornstein–Uhlenbeck martingale problem under standard Lean axioms. -/
theorem exists_nuclearOU_law
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N}
    (hS0 : S 0 = ContinuousLinearMap.id ℝ N)
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    (hSduhamel : ∀ (x : N) (φ : StrongDual ℝ N) (t : ℝ), 0 ≤ t →
      φ (S t x) - φ x = ∫ r in (0 : ℝ)..t, φ (S r (A x)))
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    (hB_symm : ∀ x y : N, B x y = B y x) (hB_nn : ∀ x : N, 0 ≤ B x x)
    (hQ₀_symm : ∀ x y : N, Q₀ x y = Q₀ y x) (hQ₀_nn : ∀ x : N, 0 ≤ Q₀ x x) :
    ∃ ν : MeasureTheory.ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)),
      (ν.toMeasure (Set.range (SkorokhodIcc.ofContinuous :
        C(Set.Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))) = 1) ∧
      (∀ x : N, ν.toMeasure.map (fun Y ↦ Y ⟨0, le_rfl, hT.le⟩ x) =
        gaussianReal 0 (Real.toNNReal (Q₀ x x))) ∧
      (∀ (x : N) (t : Set.Icc (0 : ℝ) T),
        Integrable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦
          Y t x - Y ⟨0, le_rfl, hT.le⟩ x -
            ∫ r in (0 : ℝ)..(t : ℝ), Set.IccExtend hT.le (fun u ↦ Y u (A x)) r) ν.toMeasure ∧
        Integrable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦
          (Y t x - Y ⟨0, le_rfl, hT.le⟩ x -
            ∫ r in (0 : ℝ)..(t : ℝ), Set.IccExtend hT.le (fun u ↦ Y u (A x)) r) ^ 2 -
            (t : ℝ) * B x x) ν.toMeasure) ∧
      (∀ (x : N) (s t : Set.Icc (0 : ℝ) T), s ≤ t →
        ∀ (m : ℕ) (τ : Fin m → Set.Icc (0 : ℝ) T), (∀ i, τ i ≤ s) →
          ∀ (v : Fin m → N) (Ψ : (Fin m → ℝ) →ᵇ ℝ),
            let M := fun (u : Set.Icc (0 : ℝ) T) (Y : SkorokhodIcc T (StrongDual ℝ N)) ↦
              Y u x - Y ⟨0, le_rfl, hT.le⟩ x -
                ∫ r in (0 : ℝ)..(u : ℝ), Set.IccExtend hT.le (fun w ↦ Y w (A x)) r
            (∫ Y, Ψ (fun i ↦ Y (τ i) (v i)) * (M t Y - M s Y) ∂ν.toMeasure = 0) ∧
            (∫ Y, Ψ (fun i ↦ Y (τ i) (v i)) *
              ((M t Y ^ 2 - (t : ℝ) * B x x) - (M s Y ^ 2 - (s : ℝ) * B x x))
              ∂ν.toMeasure = 0)) := by
  have _ : IsUniformAddGroup N := IsFrechetSpace.isUniformAddGroup ℝ
  -- Step 1: Hilbert–Schmidt seminorm ladder and countable orthonormal basis
  obtain ⟨p₀, p₁, h₀, h₁, hp₀_cont, _, _, hh₁_cont, _, hp1h0, hh01,
    hp₀Q, hp₀B, hp₁_dom, hh₀_hilb, hh₁_hilb, hnuc, hsep⟩ :=
    exists_nuclearOU_hilbert_ladder (T := T) (A := A) (S := S)
      (fun x ↦ (hScont x).mono fun _ ht ↦ ht.1) B Q₀
  let _ : InnerProductSpace ℝ h₀.LocalCompletion :=
    Seminorm.LocalCompletion.innerProductSpace hh₀_hilb
  let _ : InnerProductSpace ℝ h₁.LocalCompletion :=
    Seminorm.LocalCompletion.innerProductSpace hh₁_hilb
  have _ : TopologicalSpace.SeparableSpace h₁.LocalCompletion := hsep
  have _ : SecondCountableTopology h₁.LocalCompletion :=
    UniformSpace.secondCountable_of_separable h₁.LocalCompletion
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ h₁.LocalCompletion
  have _ : Countable ι := b.orthonormal.countable_of_separableSpace
  let J : h₁.LocalCompletion →L[ℝ] h₀.LocalCompletion := Seminorm.localLinkingOfLe hh01
  have hSdom : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x : N, p₀ (S r x) ≤ h₀ x := fun r hr x ↦
    (hp₁_dom r hr x).1.trans (hp1h0 x)
  have hSAdom : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x : N, p₀ (S r (A x)) ≤ h₀ x := fun r hr x ↦
    (hp₁_dom r hr x).2.trans (hp1h0 x)
  -- Step 2: Coordinate Gaussian kernel K on [0, T] × ι and Hilbert-space process X
  let KL := nuclearOUKernelLift hT hScont hp₀_cont hp₀Q hp₀B hSdom
  let K : (Set.Icc (0 : ℝ) T × ι) → (Set.Icc (0 : ℝ) T × ι) → ℝ :=
    fun a c ↦ KL a.1 c.1 (J (b a.2)) (J (b c.2))
  let w : ι → ℝ := fun i ↦ ‖J (b i)‖ ^ 2
  have hw_nn : ∀ i, 0 ≤ w i := fun _ ↦ sq_nonneg _
  have hw_sum : Summable w := PaperLib.summable_norm_sq_of_mem_nuclearOperators hnuc b.orthonormal
  have hK_symm : ∀ a c, K a c = K c a := fun a c ↦
    nuclearOUKernelLift_symm hT hScont hp₀_cont hB_symm hQ₀_symm hp₀Q hp₀B hSdom a.1 c.1 _ _
  have hK_psd : ∀ (I : Finset (Set.Icc (0 : ℝ) T × ι)) (c : I → ℝ),
      0 ≤ ∑ a : I, ∑ d : I, c a * c d * K a.1 d.1 := fun I c ↦ by
    have h := nuclearOUKernelLift_sum_nonneg hT hScont hB_nn hQ₀_nn hp₀_cont
      hp₀Q hp₀B hSdom (fun a : I ↦ a.1.1) (fun a : I ↦ c a • J (b a.1.2))
    simpa only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      mul_left_comm, mul_comm, K, KL] using h
  have hC₀ : 0 ≤ 1 + T := by linarith
  have hC₁ : 0 ≤ 1 + T + T ^ 2 := by nlinarith
  have hK_var : ∀ (t : Set.Icc (0 : ℝ) T) (i : ι), K (t, i) (t, i) ≤ (1 + T) * w i := fun t i ↦ by
    have h := (le_abs_self _).trans
      (abs_nuclearOUKernelLift_le hT hScont hp₀_cont hp₀Q hp₀B hSdom t t (J (b i)) (J (b i)))
    simpa [K, KL, w, sq, mul_assoc] using h
  have hK_inc : ∀ (s t : Set.Icc (0 : ℝ) T) (i : ι),
      K (s, i) (s, i) - 2 * K (s, i) (t, i) + K (t, i) (t, i) ≤
        (1 + T + T ^ 2) * |(s : ℝ) - (t : ℝ)| * w i := fun s t i ↦ by
    have h := nuclearOUKernelLift_increment_le hT hScont hSduhamel hB_symm hQ₀_symm hp₀_cont
      hp₀Q hp₀B hSdom hSAdom s t (J (b i))
    have hrew : K (s, i) (s, i) - 2 * K (s, i) (t, i) + K (t, i) (t, i) =
        KL t t (J (b i)) (J (b i)) - 2 * KL s t (J (b i)) (J (b i)) +
          KL s s (J (b i)) (J (b i)) := by dsimp [K]; ring
    rw [hrew, abs_sub_comm]; exact h
  let Ω := (Set.Icc (0 : ℝ) T × ι) → ℝ
  let P : Measure Ω := centeredGaussianProcessMeasure K hK_symm hK_psd
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_centeredGaussianProcessMeasure hK_symm hK_psd
  let X : Set.Icc (0 : ℝ) T → Ω → h₁.LocalCompletion := hilbertBasisProcess b
  obtain ⟨Y, hXY_ae, hY_cont⟩ := exists_continuous_modification_kolmogorov_Icc_four_two hT
    (aemeasurable_edist_hilbertBasisProcess b hK_symm hK_psd hC₀ hw_nn hw_sum hK_var)
    (lintegral_edist_pow_four_hilbertBasisProcess_le b hK_symm hK_psd hC₀ hC₁ hw_nn hw_sum
      hK_var hK_inc)
  -- Step 3: Strictly measurable continuous-path map into SkorokhodIcc T (StrongDual ℝ N)
  have _ : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  let d : ℕ → Set.Icc (0 : ℝ) T := TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) T)
  have hd_dense : DenseRange d := TopologicalSpace.denseRange_denseSeq (Set.Icc (0 : ℝ) T)
  let _ : MeasurableSpace h₁.LocalCompletion := borel h₁.LocalCompletion
  have _ : BorelSpace h₁.LocalCompletion := ⟨rfl⟩
  have hX_ae_meas : ∀ t : Set.Icc (0 : ℝ) T, AEMeasurable (X t) P :=
    aemeasurable_hilbertBasisProcess b hK_symm hK_psd hC₀ hw_nn hw_sum hK_var
  let Xm : ℕ → Ω → h₁.LocalCompletion := fun n ↦ (hX_ae_meas (d n)).mk (X (d n))
  have hXm_meas : ∀ n, Measurable (Xm n) := fun n ↦ (hX_ae_meas (d n)).measurable_mk
  have hYXm_ae : ∀ᵐ ω ∂P, ∀ n : ℕ, Y (d n) ω = Xm n ω :=
    ae_all_iff.mpr fun n ↦ (hXY_ae (d n)).symm.trans (hX_ae_meas (d n)).ae_eq_mk
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hYXm_ae)
  let G₀ : Set Ω := N₀ᶜ
  have hG₀_meas : MeasurableSet G₀ := hN₀_meas.compl
  have hG₀_ae : ∀ᵐ ω ∂P, ω ∈ G₀ := by rw [ae_iff]; simpa [G₀] using hN₀_zero
  classical
  let Ψm : Ω → C(Set.Icc (0 : ℝ) T, h₁.LocalCompletion) := fun ω ↦
    if ω ∈ G₀ then ⟨fun t ↦ Y t ω, hY_cont ω⟩ else ContinuousMap.const _ 0
  have hΨm_meas : @Measurable Ω C(Set.Icc (0 : ℝ) T, h₁.LocalCompletion) _
      (borel C(Set.Icc (0 : ℝ) T, h₁.LocalCompletion)) Ψm := by
    refine SkorokhodRiemann.measurable_continuousMap_of_dense_eval d hd_dense Ψm fun n ↦ ?_
    have heq : (fun ω ↦ Ψm ω (d n)) = fun ω ↦ if ω ∈ G₀ then Xm n ω else 0 := by
      ext ω
      by_cases hω : ω ∈ G₀
      · simp only [Ψm, ite_eq_left_iff.mpr fun h ↦ absurd hω h, ContinuousMap.coe_mk]
        have hnot2 : ω ∉ {ω : Ω | ¬∀ k : ℕ, Y (d k) ω = Xm k ω} := fun h ↦ hω (hN₀_sub h)
        simp only [Set.mem_ofPred_eq, not_not] at hnot2
        exact hnot2 n
      · simp [Ψm, hω]
    rw [heq]
    exact Measurable.ite hG₀_meas (hXm_meas n) measurable_const
  let ιDual : h₁.LocalCompletion →L[ℝ] StrongDual ℝ N :=
    PaperLib.localCompletionToStrongDual h₁ hh₁_cont hh₁_hilb
  let toSkor : C(Set.Icc (0 : ℝ) T, h₁.LocalCompletion) → SkorokhodIcc T (StrongDual ℝ N) :=
    SkorokhodIcc.ofContinuous ∘ ContinuousMap.comp ⟨ιDual, ιDual.continuous⟩
  have htoSkor_meas : @Measurable C(Set.Icc (0 : ℝ) T, h₁.LocalCompletion)
      (SkorokhodIcc T (StrongDual ℝ N)) (borel C(Set.Icc (0 : ℝ) T, h₁.LocalCompletion)) _
      toSkor := by
    let _ : MeasurableSpace C(Set.Icc (0 : ℝ) T, h₁.LocalCompletion) :=
      borel C(Set.Icc (0 : ℝ) T, h₁.LocalCompletion)
    have _ : BorelSpace C(Set.Icc (0 : ℝ) T, h₁.LocalCompletion) := ⟨rfl⟩
    exact (SkorokhodIcc.continuous_ofContinuous.comp
      (ContinuousMap.continuous_postcomp ⟨ιDual, ιDual.continuous⟩)).measurable
  let Φ : Ω → SkorokhodIcc T (StrongDual ℝ N) := toSkor ∘ Ψm
  have hΦ_meas : Measurable Φ := htoSkor_meas.comp hΨm_meas
  -- Step 4: Evaluated process Z' t x ω = Φ ω t x and its Gaussian / covariance properties
  let Z' : Set.Icc (0 : ℝ) T → N → Ω → ℝ := fun t x ω ↦ Φ ω t x
  have hZ'_eq_inner : ∀ (t : Set.Icc (0 : ℝ) T) (x : N) (ω : Ω),
      Z' t x ω = ⟪Ψm ω t, h₁.toLocalCompletion x⟫_ℝ := fun t x ω ↦ by
    change (SkorokhodIcc.ofContinuous (ContinuousMap.comp ⟨ιDual, ιDual.continuous⟩ (Ψm ω))) t x = _
    simp [ιDual]
  have hZ'_ae_X : ∀ (t : Set.Icc (0 : ℝ) T) (x : N),
      Z' t x =ᵐ[P] fun ω ↦ ⟪X t ω, h₁.toLocalCompletion x⟫_ℝ := fun t x ↦ by
    filter_upwards [hG₀_ae, hXY_ae t] with ω hωG hωXY
    have hXY_eq : X t ω = Y t ω := hωXY
    rw [hZ'_eq_inner, show Ψm ω t = Y t ω by simp [Ψm, hωG], hXY_eq]
  have hZ'_cont : ∀ (x : N) (ω : Ω), Continuous (fun t : Set.Icc (0 : ℝ) T ↦ Z' t x ω) :=
    fun x ω ↦ by simp_rw [hZ'_eq_inner]; exact (Ψm ω).continuous.inner continuous_const
  have hZ'_joint : ∀ x : N, Measurable (Function.uncurry fun t ω ↦ Z' t x ω) := fun x ↦ by
    let _ : MeasurableSpace C(Set.Icc (0 : ℝ) T, h₁.LocalCompletion) :=
      borel C(Set.Icc (0 : ℝ) T, h₁.LocalCompletion)
    have _ : BorelSpace C(Set.Icc (0 : ℝ) T, h₁.LocalCompletion) := ⟨rfl⟩
    have heval : Continuous (fun p : Set.Icc (0 : ℝ) T × C(Set.Icc (0 : ℝ) T, h₁.LocalCompletion) ↦
        ⟪p.2 p.1, h₁.toLocalCompletion x⟫_ℝ) :=
      (continuous_eval.comp (continuous_snd.prodMk continuous_fst)).inner continuous_const
    have hfun : (Function.uncurry fun t ω ↦ Z' t x ω) =
        (fun p : Set.Icc (0 : ℝ) T × C(Set.Icc (0 : ℝ) T, h₁.LocalCompletion) ↦
          ⟪p.2 p.1, h₁.toLocalCompletion x⟫_ℝ) ∘ (fun p : Set.Icc (0 : ℝ) T × Ω ↦ (p.1,
            Ψm p.2)) := by
      ext ⟨t, ω⟩; exact hZ'_eq_inner t x ω
    rw [hfun]
    exact heval.measurable.comp (measurable_fst.prodMk (hΨm_meas.comp measurable_snd))
  have hZ'_mem : ∀ (t : Set.Icc (0 : ℝ) T) (x : N), MemLp (Z' t x) 2 P := fun t x ↦ by
    obtain ⟨F, hF⟩ := exists_finset_exhaustion (ι := ι)
    exact (tendsto_L2_inner_hilbertBasisProcess b hK_symm hK_psd hC₀ hw_nn hw_sum hK_var
      F hF t (h₁.toLocalCompletion x)).2.1.ae_eq (hZ'_ae_X t x).symm
  have hZ'_mean : ∀ (t : Set.Icc (0 : ℝ) T) (x : N), ∫ ω, Z' t x ω ∂P = 0 := fun t x ↦ by
    rw [integral_congr_ae (hZ'_ae_X t x)]
    exact integral_inner_hilbertBasisProcess_zero b hK_symm hK_psd hC₀ hw_nn hw_sum hK_var
      t (h₁.toLocalCompletion x)
  have hZ'_cov : ∀ (s t : Set.Icc (0 : ℝ) T) (x y : N),
      ∫ ω, Z' s x ω * Z' t y ω ∂P = nuclearOUKernel S B Q₀ s t x y := fun s t x y ↦ by
    rw [integral_congr_ae ((hZ'_ae_X s x).mp ((hZ'_ae_X t y).mono fun ω h2 h1 ↦ by rw [h1, h2]))]
    let BL : h₁.LocalCompletion →L[ℝ] h₁.LocalCompletion →L[ℝ] ℝ :=
      ((ContinuousLinearMap.compL ℝ h₁.LocalCompletion h₀.LocalCompletion ℝ).flip J).comp
        ((KL s t).comp J)
    have hBL_eq : ∀ u v : h₁.LocalCompletion, BL u v = KL s t (J u) (J v) := fun _ _ ↦ rfl
    have hcov := integral_mul_inner_hilbertBasisProcess_eq b hK_symm hK_psd hC₀ hw_nn hw_sum hK_var
      s t BL (fun i j ↦ rfl) (h₁.toLocalCompletion x) (h₁.toLocalCompletion y)
    rw [hcov, hBL_eq]
    dsimp only [J, KL]
    rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion hh01 x,
      Seminorm.localLinkingOfLe_apply_toLocalCompletion hh01 y,
      nuclearOUKernelLift_apply_toLocalCompletion]
  have hZ'_gauss : ∀ (k : ℕ) (ts : Fin k → Set.Icc (0 : ℝ) T) (xs : Fin k → N),
      HasGaussianLaw (fun ω (j : Fin k) ↦ Z' (ts j) (xs j) ω) P := fun k ts xs ↦ by
    have hG := hasGaussianLaw_inner_hilbertBasisProcess b hK_symm hK_psd hC₀ hw_nn hw_sum hK_var
      k ts (fun j ↦ h₁.toLocalCompletion (xs j))
    have hae : (fun ω (j : Fin k) ↦ ⟪X (ts j) ω, h₁.toLocalCompletion (xs j)⟫_ℝ) =ᵐ[P]
        (fun ω (j : Fin k) ↦ Z' (ts j) (xs j) ω) := by
      have hall : ∀ᵐ ω ∂P, ∀ j : Fin k,
          ⟪X (ts j) ω, h₁.toLocalCompletion (xs j)⟫_ℝ = Z' (ts j) (xs j) ω :=
        ae_all_iff.mpr fun j ↦ (hZ'_ae_X (ts j) (xs j)).symm
      filter_upwards [hall] with ω hω
      exact funext hω
    exact hG.congr hae
  have hZ'_inc : ∀ (x : N) (s t : Set.Icc (0 : ℝ) T),
      ∫ ω, (Z' s x ω - Z' t x ω) ^ 2 ∂P ≤ (1 + T + T ^ 2) * h₀ x ^ 2 * |(s : ℝ) - (t : ℝ)| := by
    intro x s t
    have hexp : ∀ ω, (Z' s x ω - Z' t x ω) ^ 2 =
        Z' s x ω * Z' s x ω - 2 * (Z' s x ω * Z' t x ω) + Z' t x ω * Z' t x ω := fun _ ↦ by ring
    simp_rw [hexp]
    rw [integral_add
        (f := fun ω ↦ Z' s x ω * Z' s x ω - 2 * (Z' s x ω * Z' t x ω))
        (g := fun ω ↦ Z' t x ω * Z' t x ω)
        (((hZ'_mem s x).integrable_mul (hZ'_mem s x)).sub
          (((hZ'_mem s x).integrable_mul (hZ'_mem t x)).const_mul 2))
        ((hZ'_mem t x).integrable_mul (hZ'_mem t x)),
      integral_sub (f := fun ω ↦ Z' s x ω * Z' s x ω)
        (g := fun ω ↦ 2 * (Z' s x ω * Z' t x ω))
        ((hZ'_mem s x).integrable_mul (hZ'_mem s x))
        (((hZ'_mem s x).integrable_mul (hZ'_mem t x)).const_mul 2),
      integral_const_mul, hZ'_cov, hZ'_cov, hZ'_cov]
    have hlift := nuclearOUKernelLift_increment_le hT hScont hSduhamel hB_symm hQ₀_symm hp₀_cont
      hp₀Q hp₀B hSdom hSAdom s t (h₀.toLocalCompletion x)
    simp only [nuclearOUKernelLift_apply_toLocalCompletion,
      Seminorm.norm_toLocalCompletion] at hlift
    rw [abs_sub_comm] at hlift
    linarith
  exact nuclearOU_law_properties_of_gaussian_path hT hS0 hScont hSduhamel hB_symm hQ₀_symm
    hp₀_cont hp₀Q hp₀B hSdom Φ hΦ_meas (fun ω ↦ ⟨_, rfl⟩)
    hZ'_cont hZ'_joint hZ'_mem hZ'_mean hZ'_cov hZ'_gauss hZ'_inc

end NuclearOUExistence

end PaperLib.ProbabilityTheory
