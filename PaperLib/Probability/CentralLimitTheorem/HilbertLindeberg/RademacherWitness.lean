module

public import PaperLib.Probability.CentralLimitTheorem.HilbertLindeberg.Condition
public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.CentralLimitTheorem.HilbertLindeberg.NormSqCdf
import TauCeti.Probability.Independence.InfinitePi

/-!
# Positive and Sharpness Rademacher Witnesses for the Hilbert-Space Lindeberg CLT

Concrete Rademacher constructions on `ℓ²(ℕ, ℝ)` establish non-vacuity and sharpness for the
Hilbert-space triangular-array Lindeberg central limit theorem and its norm-squared CDF
regularity:
1. A positive Rademacher block array along the canonical basis of `ℓ²(ℕ, ℝ)` with dyadic trace-class
   covariance `lam j = 2 ^ (-(j + 1))` satisfies all hypotheses of
   `ProbabilityTheory.tendstoInDistribution_hilbertGaussian_of_lindeberg` and converges in
   distribution to `hilbertGaussian 0 C` with continuous, strictly increasing squared-norm CDF on
   `[0, ∞)`.
2. A single-coordinate escaping Rademacher array `Y n m ω = ((√((n : ℝ) + 1))⁻¹ * ω m) • b n`
   (`k n = n + 1`) satisfies row-wise independence, zero means, `IsHilbertLindebergArray`, and
   coordinatewise covariance convergence to `0`, yet fails `TendstoInDistribution` to
   `hilbertGaussian 0 0 = Measure.dirac 0` because its total row variance stays `1 ≠ 0`.
3. For `C = 0`, `(hilbertGaussian (0 : H) 0).map (‖·‖ ^ 2) = Measure.dirac 0`, so its cumulative
   distribution function fails continuity at `0` and fails strict monotonicity on `[0, ∞)`.

## Main declarations

* `ProbabilityTheory.exists_hilbertLindeberg_rademacher_witness_l2Nat`: positive Rademacher witness
  on `ℓ²(ℕ, ℝ)` with nonzero trace-class covariance `C ≠ 0`.
* `ProbabilityTheory.exists_not_tendstoInDistribution_of_hilbertLindeberg_zero_cov_l2Nat`:
  trace-tightness counterexample on `ℓ²(ℕ, ℝ)` showing coordinatewise covariance convergence alone
  is insufficient without trace convergence.
* `ProbabilityTheory.not_continuousAt_zero_cdf_map_norm_sq_hilbertGaussian_zero`: degenerate
  `C = 0` sharpness witness showing `C ≠ 0` is essential for continuity and strict monotonicity of
  the squared-norm CDF.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace lp

namespace ProbabilityTheory

section HilbertRademacherWitness

private lemma rademacherInfPi_integral_eval {α : Type*} (i : α) :
    ∫ ω : α → ℝ, ω i ∂(Measure.infinitePi fun _ : α ↦ TauCeti.Probability.rademacherMeasure) =
      0 := by
  let P : Measure (α → ℝ) := Measure.infinitePi fun _ : α ↦ TauCeti.Probability.rademacherMeasure
  have heval := Measure.infinitePi_map_eval (fun _ : α ↦ TauCeti.Probability.rademacherMeasure) i
  have hmap : ∫ x : ℝ, x ∂(P.map fun ω : α → ℝ ↦ ω i) = ∫ ω : α → ℝ, ω i ∂P :=
    integral_map (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id
  rw [← hmap, heval, TauCeti.Probability.integral_id_rademacherMeasure]

private lemma rademacherInfPi_integral_sq_eval {α : Type*} (i : α) :
    ∫ ω : α → ℝ, ω i ^ 2 ∂(Measure.infinitePi fun _ : α ↦ TauCeti.Probability.rademacherMeasure) =
      1 := by
  have hae := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (Measure.infinitePi_map_eval (fun _ : α ↦ TauCeti.Probability.rademacherMeasure) i)
  have h1 : (fun ω : α → ℝ ↦ ω i ^ 2) =ᵐ[Measure.infinitePi fun _ : α ↦
      TauCeti.Probability.rademacherMeasure] fun _ ↦ (1 : ℝ) :=
    hae.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
  rw [integral_congr_ae h1, integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma rademacherInfPi_ae_abs_eval_eq_one {α : Type*} (i : α) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : α ↦ TauCeti.Probability.rademacherMeasure), |ω i| = 1 := by
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (Measure.infinitePi_map_eval (fun _ : α ↦ TauCeti.Probability.rademacherMeasure) i)] with
    ω hω
  rcases hω with h | h <;> simp [h]

private lemma eventually_inv_sqrt_add_one_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (√((n : ℝ) + 1))⁻¹ ≤ ε := by
  filter_upwards [eventually_gt_atTop ⌊ε⁻¹ ^ 2⌋₊] with n hn
  have hgt : ε⁻¹ ^ 2 < (n : ℝ) + 1 := (Nat.lt_floor_add_one _).trans_le <| by
    have : (⌊ε⁻¹ ^ 2⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
    linarith
  refine ((inv_lt_comm₀ hε (Real.sqrt_pos.mpr (by positivity))).mp ?_).le
  rw [← Real.sqrt_sq (inv_nonneg.mpr hε.le)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt

private lemma tendsto_sum_setIntegral_of_ae_norm_le_inv_sqrt {α : Type*}
    {Z : ℕ → ℕ → (α → ℝ) → ℝ} {k : ℕ → ℕ}
    (hZ : ∀ n m : ℕ, ∀ᵐ ω ∂(Measure.infinitePi fun _ : α ↦
      TauCeti.Probability.rademacherMeasure), |Z n m ω| ≤ (√((n : ℝ) + 1))⁻¹)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω in {ω | ε < |Z n m ω|}, Z n m ω ^ 2
        ∂(Measure.infinitePi fun _ : α ↦ TauCeti.Probability.rademacherMeasure)) atTop (𝓝 0) := by
  let P : Measure (α → ℝ) := Measure.infinitePi fun _ : α ↦ TauCeti.Probability.rademacherMeasure
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_inv_sqrt_add_one_le hε] with n hscale
  symm; refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hae : ∀ᵐ ω ∂P, |Z n m ω| ≤ ε := (hZ n m).mono fun _ h ↦ h.trans hscale
  rw [Measure.restrict_eq_zero.mpr (measure_mono_null (fun ω hω ↦ not_le.mpr hω) (ae_iff.mp hae)),
    integral_zero_measure]

/-- **Positive Hilbert-space Lindeberg CLT witness on `ℓ²(ℕ, ℝ)`**: taking the trace-class
diagonal operator `C` with eigenvalues `lam j = 2 ^ (-(j + 1))` (`C ≠ 0`, `C.operatorTrace = 1`)
and independent Rademacher blocks `X n m ω = (√(lam (m / (n + 1)) / (n + 1)) * ω (m / (n + 1),
m % (n + 1))) • b (m / (n + 1))` with row lengths `(n + 1) ^ 2` satisfies all hypotheses of
`ProbabilityTheory.tendstoInDistribution_hilbertGaussian_of_lindeberg`, converges in distribution
to `hilbertGaussian 0 C`, and yields norm-squared convergence to a continuous, strictly increasing
CDF on `[0, ∞)`. -/
theorem exists_hilbertLindeberg_rademacher_witness_l2Nat :
    let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    let b : HilbertBasis ℕ ℝ ℓ^2(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ^2(ℕ, ℝ))
    let P : Measure ((ℕ × ℕ) → ℝ) :=
      Measure.infinitePi fun _ : ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure
    ∃ (C : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) (X : ℕ → ℕ → ((ℕ × ℕ) → ℝ) → ℓ^2(ℕ, ℝ)) (k : ℕ → ℕ),
      C.IsPositive ∧
      C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧ C ≠ 0 ∧
      (∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) P) ∧
      (∀ n, ∀ m < k n, ∫ ω, X n m ω ∂P = 0) ∧ IsHilbertLindebergArray b X k (fun _ ↦ P) ∧
      TendstoInDistribution (fun n ω ↦ ∑ m ∈ Finset.range (k n), X n m ω)
        atTop (id : ℓ^2(ℕ, ℝ) → ℓ^2(ℕ, ℝ)) (fun _ ↦ P) (hilbertGaussian 0 C) ∧
      TendstoInDistribution (fun n ω ↦ ‖∑ m ∈ Finset.range (k n), X n m ω‖ ^ 2)
        atTop (fun z : ℓ^2(ℕ, ℝ) ↦ ‖z‖ ^ 2) (fun _ ↦ P) (hilbertGaussian 0 C) ∧
      Continuous (cdf ((hilbertGaussian (0 : ℓ^2(ℕ, ℝ)) C).map fun z : ℓ^2(ℕ, ℝ) ↦ ‖z‖ ^ 2)) ∧
      StrictMonoOn (cdf ((hilbertGaussian (0 : ℓ^2(ℕ, ℝ)) C).map fun z : ℓ^2(ℕ, ℝ) ↦ ‖z‖ ^ 2))
        (Set.Ici 0) := by
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
  have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
  let b : HilbertBasis ℕ ℝ ℓ^2(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ^2(ℕ, ℝ))
  let P : Measure ((ℕ × ℕ) → ℝ) :=
    Measure.infinitePi fun _ : ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure
  let lam : ℕ → ℝ := fun j ↦ ((2 : ℝ)⁻¹) ^ (j + 1)
  have hlam_pos (j : ℕ) : 0 < lam j := by positivity
  have hlam_sum_abs : Summable fun j : ℕ ↦ |lam j| :=
    ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
      (2 : ℝ)⁻¹).congr fun j ↦ by rw [abs_of_pos (hlam_pos j)]; dsimp only [lam]; ring
  have hlam_sum : Summable lam := .of_norm <| by simpa only [Real.norm_eq_abs] using hlam_sum_abs
  let C : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := hilbertBasisDiagCLM b lam
  have hC_pos : C.IsPositive := isPositive_hilbertBasisDiagCLM b fun j ↦ (hlam_pos j).le
  have hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule := hilbertBasisDiagCLM_mem_traceClass b hlam_sum_abs
  have hlam_bdd : Memℓp lam ∞ := memℓp_infty_iff.mpr ⟨∑' i, |lam i|, fun _ ⟨i, hi⟩ ↦ hi ▸ by
    simpa only [Real.norm_eq_abs] using hlam_sum_abs.le_tsum i fun _ _ ↦ abs_nonneg _⟩
  have hC_apply (j : ℕ) : C (b j) = lam j • b j := hilbertBasisDiagCLM_apply_basis b hlam_bdd j
  have hC_ne : C ≠ 0 := fun h0 ↦ by
    have h1 : lam 0 • b 0 = 0 := by rw [← hC_apply 0, h0]; simp
    rcases smul_eq_zero.mp h1 with h | h
    · exact (hlam_pos 0).ne' h
    · have hn := b.orthonormal.1 0; simp [h] at hn
  let k : ℕ → ℕ := fun n ↦ (n + 1) * (n + 1)
  let X : ℕ → ℕ → ((ℕ × ℕ) → ℝ) → ℓ^2(ℕ, ℝ) := fun n m ω ↦
    (√(lam (m / (n + 1)) / ((n : ℝ) + 1)) * ω (m / (n + 1), m % (n + 1))) • b (m / (n + 1))
  have hX_lp (n m : ℕ) : MemLp (X n m) 2 P := by
    refine MemLp.of_bound (by fun_prop) (√(lam (m / (n + 1)) / ((n : ℝ) + 1))) ?_
    filter_upwards [rademacherInfPi_ae_abs_eval_eq_one (m / (n + 1), m % (n + 1))] with ω hω
    simp only [X, norm_smul, b.orthonormal.1, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), hω, mul_one, le_refl]
  have hindep (n : ℕ) : iIndepFun ((Finset.range (k n)).restrict (X n)) P := by
    let φ : ↥(Finset.range (k n)) → ℕ × ℕ := fun m ↦ (m.1 / (n + 1), m.1 % (n + 1))
    have hφ_inj : Function.Injective φ := fun a c hac ↦ Subtype.ext <| by
      have h1 : a.1 / (n + 1) = c.1 / (n + 1) := congrArg Prod.fst hac
      have h2 : a.1 % (n + 1) = c.1 % (n + 1) := congrArg Prod.snd hac
      rw [← Nat.div_add_mod a.1 (n + 1), ← Nat.div_add_mod c.1 (n + 1), h1, h2]
    exact ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure)).precomp hφ_inj).comp
      (fun (m : ↥(Finset.range (k n))) (u : ℝ) ↦
        (√(lam (m.1 / (n + 1)) / ((n : ℝ) + 1)) * u) • b (m.1 / (n + 1))) fun _ ↦ by fun_prop
  have hmean (n m : ℕ) (_ : m < k n) : ∫ ω, X n m ω ∂P = 0 := by
    rw [show (fun ω ↦ X n m ω) = fun ω ↦ (ω (m / (n + 1), m % (n + 1))) •
        (√(lam (m / (n + 1)) / ((n : ℝ) + 1)) • b (m / (n + 1))) by
      ext ω; simp [X, smul_smul, mul_comm],
      integral_smul_const, rademacherInfPi_integral_eval, zero_smul]
  have hlind : IsHilbertLindebergArray b X k (fun _ ↦ P) := by
    refine isHilbertLindebergArray_of_norm b (fun n m _ ↦ hX_lp n m) fun ε hε ↦ ?_
    have hZ : ∀ n m : ℕ, ∀ᵐ ω ∂P, |‖X n m ω‖| ≤ (√((n : ℝ) + 1))⁻¹ := fun n m ↦ by
      filter_upwards [rademacherInfPi_ae_abs_eval_eq_one (m / (n + 1), m % (n + 1))] with ω hω
      simp only [X, norm_smul, b.orthonormal.1, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), hω, mul_one]
      have hlam1 : lam (m / (n + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlam1 (by positivity))).trans_eq
        (by rw [one_div, Real.sqrt_inv])
    simpa only [sq_abs, abs_norm] using
      tendsto_sum_setIntegral_of_ae_norm_le_inv_sqrt (k := k) hZ hε
  have hsum_bij (n : ℕ) (f : ℕ → ℕ → ℝ) :
      ∑ m ∈ Finset.range (k n), f (m / (n + 1)) (m % (n + 1)) =
        ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1), f i r := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun m _ ↦ (m / (n + 1), m % (n + 1))) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro m hm; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨(Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr (Finset.mem_range.mp hm),
        Nat.mod_lt m (Nat.succ_pos n)⟩
    · intro a _ c _ hac
      have h1 : a / (n + 1) = c / (n + 1) := congrArg Prod.fst hac
      have h2 : a % (n + 1) = c % (n + 1) := congrArg Prod.snd hac
      rw [← Nat.div_add_mod a (n + 1), ← Nat.div_add_mod c (n + 1), h1, h2]
    · intro ⟨i, r⟩ hir; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hir
      refine ⟨i * (n + 1) + r, Finset.mem_range.mpr (by
        calc i * (n + 1) + r < i * (n + 1) + (n + 1) := Nat.add_lt_add_left hir.2 _
          _ = (i + 1) * (n + 1) := by ring
          _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ hir.1), ?_⟩
      rw [add_comm (i * (n + 1)) r, mul_comm i (n + 1), Nat.add_mul_div_left _ _ (Nat.succ_pos n),
        Nat.div_eq_of_lt hir.2, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hir.2]
  have hcov_term (n m i j : ℕ) : ∫ ω, ⟪X n m ω, b i⟫_ℝ * ⟪X n m ω, b j⟫_ℝ ∂P =
      if m / (n + 1) = i ∧ m / (n + 1) = j then lam i / ((n : ℝ) + 1) else 0 := by
    have hpt (ω : (ℕ × ℕ) → ℝ) : ⟪X n m ω, b i⟫_ℝ * ⟪X n m ω, b j⟫_ℝ =
        if m / (n + 1) = i ∧ m / (n + 1) = j then
          (lam i / ((n : ℝ) + 1)) * ω (m / (n + 1), m % (n + 1)) ^ 2 else 0 := by
      simp only [X, inner_smul_left, RCLike.conj_to_real]
      by_cases hi : m / (n + 1) = i <;> by_cases hj : m / (n + 1) = j
      · have hij : i = j := hi.symm.trans hj; subst hij
        simp only [hi, and_self, ite_true, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow,
          mul_one]
        have hsq : √(lam i / ((n : ℝ) + 1)) ^ 2 = lam i / ((n : ℝ) + 1) :=
          Real.sq_sqrt (div_nonneg (hlam_pos i).le (by positivity))
        linear_combination (ω (i, m % (n + 1)) ^ 2) * hsq
      · rw [ite_eq_right (fun h ↦ hj h.2), hi, b.orthonormal.2 (fun h ↦ hj (hi.trans h)),
          mul_zero, mul_zero]
      · rw [ite_eq_right (fun h ↦ hi h.1), hj, b.orthonormal.2 (fun h ↦ hi (hj.trans h)),
          mul_zero, zero_mul]
      · rw [ite_eq_right (fun h ↦ hi h.1), b.orthonormal.2 hi, mul_zero, zero_mul]
    rw [integral_congr_ae (.of_forall hpt)]
    split_ifs
    · rw [integral_const_mul, rademacherInfPi_integral_sq_eval, mul_one]
    · simp
  have hcov (i j : ℕ) : Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω, ⟪X n m ω, b i⟫_ℝ * ⟪X n m ω, b j⟫_ℝ ∂P) atTop (𝓝 ⟪C (b i), b j⟫_ℝ) := by
    have hC_ij : ⟪C (b i), b j⟫_ℝ = if i = j then lam i else 0 := by
      rw [hC_apply i, inner_smul_left, RCLike.conj_to_real]
      by_cases hij : i = j
      · subst hij; simp [b.orthonormal.1]
      · simp [hij, b.orthonormal.2 hij]
    rw [hC_ij]; by_cases hij : i = j
    · subst hij; simp only [ite_true]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop i] with n hn
      simp_rw [hcov_term n _ i i, and_self]
      rw [hsum_bij n (fun q _ ↦ if q = i then lam i / ((n : ℝ) + 1) else 0),
        Finset.sum_eq_single i (fun q _ hqi ↦ by simp [hqi])
          (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn)) hnot)]
      simp only [ite_true, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
    · simp only [hij, ite_false]; refine tendsto_const_nhds.congr fun n ↦ ?_
      symm; refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [hcov_term]; split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hij
      · rfl
  have htrace : Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n), ∫ ω, ‖X n m ω‖ ^ 2 ∂P) atTop
      (𝓝 C.operatorTrace) := by
    have hterm (n m : ℕ) : ∫ ω, ‖X n m ω‖ ^ 2 ∂P = lam (m / (n + 1)) / ((n : ℝ) + 1) := by
      have hpt (ω : (ℕ × ℕ) → ℝ) : ‖X n m ω‖ ^ 2 =
          (lam (m / (n + 1)) / ((n : ℝ) + 1)) * ω (m / (n + 1), m % (n + 1)) ^ 2 := by
        simp only [X, norm_smul, b.orthonormal.1, mul_one, Real.norm_eq_abs, sq_abs, mul_pow]
        congr 1; exact Real.sq_sqrt (div_nonneg (hlam_pos _).le (by positivity))
      rw [integral_congr_ae (.of_forall hpt), integral_const_mul,
        rademacherInfPi_integral_sq_eval, mul_one]
    have hsum_eq (n : ℕ) :
        ∑ m ∈ Finset.range (k n), ∫ ω, ‖X n m ω‖ ^ 2 ∂P = ∑ i ∈ Finset.range (n + 1), lam i := by
      simp_rw [hterm]; rw [hsum_bij n (fun i _ ↦ lam i / ((n : ℝ) + 1))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
    simp_rw [hsum_eq]; rw [operatorTrace_hilbertBasisDiagCLM b hlam_sum_abs]
    exact (hlam_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  exact ⟨C, X, k, hC_pos, hC_tc, hC_ne, hindep, hmean, hlind,
    tendstoInDistribution_hilbertGaussian_of_lindeberg hC_pos hC_tc hindep hmean hlind hcov htrace,
    tendstoInDistribution_norm_sq_hilbertGaussian hC_pos hC_tc hindep hmean hlind hcov htrace,
    continuous_cdf_map_norm_sq_hilbertGaussian hC_pos hC_tc hC_ne,
    strictMonoOn_cdf_map_norm_sq_hilbertGaussian hC_pos hC_tc hC_ne⟩

/-- **Trace-tightness sharpness counterexample on `ℓ²(ℕ, ℝ)`**: the Rademacher array
`Y n m ω = ((√((n : ℝ) + 1))⁻¹ * ω m) • b n` with row lengths `k n = n + 1` satisfies
row-wise independence, zero means, `IsHilbertLindebergArray`, and coordinatewise covariance
convergence to `⟪0 (b i), b j⟫_ℝ = 0`, yet fails `TendstoInDistribution` to
`hilbertGaussian 0 0 = Measure.dirac 0` because its total variance remains
`1 ≠ 0 = (0 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)).operatorTrace`. -/
theorem exists_not_tendstoInDistribution_of_hilbertLindeberg_zero_cov_l2Nat :
    let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    let b : HilbertBasis ℕ ℝ ℓ^2(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ^2(ℕ, ℝ))
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
    ∃ (Y : ℕ → ℕ → (ℕ → ℝ) → ℓ^2(ℕ, ℝ)) (k : ℕ → ℕ),
      (∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) P) ∧
      (∀ n, ∀ m < k n, ∫ ω, Y n m ω ∂P = 0) ∧ IsHilbertLindebergArray b Y k (fun _ ↦ P) ∧
      (∀ i j : ℕ, Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
        ∫ ω, ⟪Y n m ω, b i⟫_ℝ * ⟪Y n m ω, b j⟫_ℝ ∂P) atTop
          (𝓝 ⟪(0 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) (b i), b j⟫_ℝ)) ∧
      (∀ n, ∑ m ∈ Finset.range (k n), ∫ ω, ‖Y n m ω‖ ^ 2 ∂P = 1) ∧
      ¬ TendstoInDistribution (fun n ω ↦ ∑ m ∈ Finset.range (k n), Y n m ω)
        atTop (id : ℓ^2(ℕ, ℝ) → ℓ^2(ℕ, ℝ)) (fun _ ↦ P) (hilbertGaussian 0 0) := by
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
  have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
  let b : HilbertBasis ℕ ℝ ℓ^2(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ^2(ℕ, ℝ))
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let k : ℕ → ℕ := fun n ↦ n + 1
  let Y : ℕ → ℕ → (ℕ → ℝ) → ℓ^2(ℕ, ℝ) := fun n m ω ↦ ((√((n : ℝ) + 1))⁻¹ * ω m) • b n
  have hY_lp (n m : ℕ) : MemLp (Y n m) 2 P :=
    MemLp.of_bound (by fun_prop) (√((n : ℝ) + 1))⁻¹ <| by
      filter_upwards [rademacherInfPi_ae_abs_eval_eq_one m] with ω hω
      simp only [Y, norm_smul, b.orthonormal.1, mul_one, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_nonneg (Real.sqrt_nonneg _), hω, mul_one, le_refl]
  have hindep (n : ℕ) : iIndepFun ((Finset.range (k n)).restrict (Y n)) P :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)).precomp Subtype.val_injective).comp
      (fun (_ : ↥(Finset.range (k n))) (u : ℝ) ↦ ((√((n : ℝ) + 1))⁻¹ * u) • b n)
      fun _ ↦ by fun_prop
  have hmean (n m : ℕ) (_ : m < k n) : ∫ ω, Y n m ω ∂P = 0 := by
    rw [show (fun ω ↦ Y n m ω) = fun ω ↦ (ω m) • ((√((n : ℝ) + 1))⁻¹ • b n) by
      ext ω; simp [Y, smul_smul, mul_comm],
      integral_smul_const, rademacherInfPi_integral_eval, zero_smul]
  have hlind : IsHilbertLindebergArray b Y k (fun _ ↦ P) := by
    refine isHilbertLindebergArray_iff.mpr ⟨fun n m _ ↦ hY_lp n m, fun i _ _ ↦
      tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop i] with n hn
    symm; refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp_rw [show ∀ ω : ℕ → ℝ, ⟪Y n m ω, b i⟫_ℝ ^ 2 = 0 from fun ω ↦ by
      simp [Y, inner_smul_left, b.orthonormal.2 hn.ne'], integral_zero]
  have hcov (i j : ℕ) : Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω, ⟪Y n m ω, b i⟫_ℝ * ⟪Y n m ω, b j⟫_ℝ ∂P) atTop
        (𝓝 ⟪(0 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) (b i), b j⟫_ℝ) := by
    simp only [zero_apply, inner_zero_left]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    symm; refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp_rw [show ∀ ω : ℕ → ℝ, ⟪Y n m ω, b i⟫_ℝ * ⟪Y n m ω, b j⟫_ℝ = 0 from fun ω ↦ by
      simp [Y, inner_smul_left, b.orthonormal.2 hn.ne'], integral_zero]
  have htot (n : ℕ) : ∑ m ∈ Finset.range (k n), ∫ ω, ‖Y n m ω‖ ^ 2 ∂P = 1 := by
    have hsq : (√((n : ℝ) + 1))⁻¹ ^ 2 = ((n : ℝ) + 1)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hterm (m : ℕ) : ∫ ω, ‖Y n m ω‖ ^ 2 ∂P = ((n : ℝ) + 1)⁻¹ := by
      have hpt (ω : ℕ → ℝ) : ‖Y n m ω‖ ^ 2 = ((n : ℝ) + 1)⁻¹ * ω m ^ 2 := by
        rw [norm_smul, b.orthonormal.1 n, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, hsq]
      rw [integral_congr_ae (.of_forall hpt), integral_const_mul,
        rademacherInfPi_integral_sq_eval, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, k]
    push_cast; exact mul_inv_cancel₀ (by positivity)
  have hfail : ¬ TendstoInDistribution (fun n ω ↦ ∑ m ∈ Finset.range (k n), Y n m ω)
      atTop (id : ℓ^2(ℕ, ℝ) → ℓ^2(ℕ, ℝ)) (fun _ ↦ P) (hilbertGaussian 0 0) := by
    intro hclt
    have hnorm_clt := hclt.continuous_comp continuous_norm
    let W : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n m ω ↦ (√((n : ℝ) + 1))⁻¹ * ω m
    have hW_lp (n m : ℕ) : MemLp (W n m) 2 P :=
      MemLp.of_bound (by fun_prop) (√((n : ℝ) + 1))⁻¹ <| by
        filter_upwards [rademacherInfPi_ae_abs_eval_eq_one m] with ω hω
        simp [W, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hω]
    have hW_lind : IsLindebergArray W k (fun _ ↦ P) :=
      isLindebergArray_iff.mpr ⟨fun n m _ ↦ hW_lp n m, fun ε hε ↦
        tendsto_sum_setIntegral_of_ae_norm_le_inv_sqrt (k := k) (fun n m ↦ by
          filter_upwards [rademacherInfPi_ae_abs_eval_eq_one m] with ω hω
          simp [W, abs_of_nonneg (Real.sqrt_nonneg _), hω]) hε⟩
    have hW_indep (n : ℕ) : iIndepFun ((Finset.range (k n)).restrict (W n)) P :=
      ((TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)).precomp Subtype.val_injective).comp
        (fun _ u ↦ (√((n : ℝ) + 1))⁻¹ * u) fun _ ↦ by fun_prop
    have hW_var : Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n), ∫ ω, W n m ω ^ 2 ∂P) atTop
        (𝓝 ((1 : ℝ≥0) : ℝ)) := by
      refine tendsto_const_nhds.congr fun n ↦ ?_; symm
      have hsq : (√((n : ℝ) + 1))⁻¹ ^ 2 = ((n : ℝ) + 1)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (by positivity)]
      have hterm (m : ℕ) : ∫ ω, W n m ω ^ 2 ∂P = ((n : ℝ) + 1)⁻¹ := by
        rw [integral_congr_ae (.of_forall fun ω ↦ show W n m ω ^ 2 = ((n : ℝ) + 1)⁻¹ * ω m ^ 2 by
          simp only [W, mul_pow, hsq]), integral_const_mul, rademacherInfPi_integral_sq_eval,
          mul_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, k]
      push_cast; rw [mul_inv_cancel₀ (by positivity)]
    have hW_clt := (hW_lind.tendstoInDistribution_sum hW_indep
      (fun n m _ ↦ by
        rw [show (fun ω ↦ W n m ω) = fun ω ↦ (√((n : ℝ) + 1))⁻¹ * ω m from rfl,
          integral_const_mul, rademacherInfPi_integral_eval, mul_zero])
      hW_var (HasLaw.id (μ := gaussianReal 0 1))).continuous_comp continuous_abs
    have hnorm_eq : (fun n ↦ (fun a : ℓ^2(ℕ, ℝ) ↦ ‖a‖) ∘ fun ω ↦ ∑ m ∈ Finset.range (k n),
        Y n m ω) = fun n ↦ abs ∘ fun ω ↦ ∑ m ∈ Finset.range (k n), W n m ω := by
      ext n ω; change ‖∑ m ∈ Finset.range (k n), Y n m ω‖ = |∑ m ∈ Finset.range (k n), W n m ω|
      rw [show ∑ m ∈ Finset.range (k n), Y n m ω = (∑ m ∈ Finset.range (k n), W n m ω) • b n by
        simp only [Y, W, ← Finset.sum_smul], norm_smul, b.orthonormal.1 n, mul_one,
        Real.norm_eq_abs]
    rw [hnorm_eq] at hnorm_clt
    have hlaw_eq := tendstoInDistribution_unique _ hnorm_clt hW_clt
    simp only [Function.comp_id] at hlaw_eq
    have hzero_lhs : (hilbertGaussian (0 : ℓ^2(ℕ, ℝ)) 0).map (fun z : ℓ^2(ℕ, ℝ) ↦ ‖z‖) {0} = 1 := by
      rw [hilbertGaussian_zero, Measure.map_dirac' continuous_norm.measurable, norm_zero,
        Measure.dirac_apply' _ (measurableSet_singleton 0)]; simp
    have hzero_rhs : (gaussianReal 0 1).map (|·|) {0} = 0 := by
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      rw [Measure.map_apply continuous_abs.measurable (measurableSet_singleton 0),
        show (|·| : ℝ → ℝ) ⁻¹' {0} = {0} by ext x; simp, measure_singleton]
    have heval := congrArg (fun ν : Measure ℝ ↦ ν {0}) hlaw_eq
    rw [hzero_lhs, hzero_rhs] at heval; exact one_ne_zero heval
  exact ⟨Y, k, hindep, hmean, hlind, hcov, htot, hfail⟩

/-- **Degenerate covariance sharpness witness**: for `C = 0`, `(hilbertGaussian 0 0).map (‖·‖ ^ 2)`
equals `Measure.dirac 0`, so its cumulative distribution function fails continuity at `0` and fails
strict monotonicity on `[0, ∞)`. -/
theorem not_continuousAt_zero_cdf_map_norm_sq_hilbertGaussian_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] :
    ¬ ContinuousAt (cdf ((hilbertGaussian (0 : H) 0).map fun z : H ↦ ‖z‖ ^ 2)) 0 ∧
      ¬ StrictMonoOn (cdf ((hilbertGaussian (0 : H) 0).map fun z : H ↦ ‖z‖ ^ 2)) (Set.Ici 0) := by
  have hmap : (hilbertGaussian (0 : H) 0).map (fun z : H ↦ ‖z‖ ^ 2) = Measure.dirac 0 := by
    rw [hilbertGaussian_zero, Measure.map_dirac' (by fun_prop), norm_zero, zero_pow two_ne_zero]
  have hcdf (t : ℝ) : cdf ((hilbertGaussian (0 : H) 0).map fun z : H ↦ ‖z‖ ^ 2) t =
      if 0 ≤ t then 1 else 0 := by
    rw [hmap, cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases ht : (0 : ℝ) ≤ t <;> simp [ht]
  refine ⟨fun hcont ↦ ?_, fun hmono ↦ ?_⟩
  · have hlim : Tendsto (fun t : ℝ ↦ cdf ((hilbertGaussian (0 : H) 0).map fun z : H ↦ ‖z‖ ^ 2) t)
        (nhdsWithin 0 (Iio 0)) (𝓝 0) := tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦ by
        dsimp only; rw [hcdf t, ite_eq_right (not_le.mpr ht)])
    have heq := tendsto_nhds_unique hlim (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    rw [hcdf 0, ite_eq_left le_rfl] at heq; exact zero_ne_one heq
  · have hlt := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
      (show (1 : ℝ) ∈ Set.Ici 0 from zero_le_one) zero_lt_one
    rw [hcdf 0, hcdf 1, ite_eq_left le_rfl, ite_eq_left zero_le_one] at hlt; exact lt_irrefl 1 hlt

end HilbertRademacherWitness

end ProbabilityTheory
