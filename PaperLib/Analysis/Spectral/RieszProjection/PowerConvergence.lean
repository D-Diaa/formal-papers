module

public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Cesàro Ergodicity, Power Convergence, Spectral Splitting, and Koliha's Theorem

This module develops reusable operator-theoretic and spectral infrastructure for Cesàro means,
mean and uniform ergodicity, strong and uniform power convergence, direct-sum hyperplane spectral
splittings, and Koliha's simple-pole theorem under standard Lean axioms.

## Main declarations

- `ContinuousLinearMap.operatorCesaroMean`, `ContinuousLinearMap.IsMeanErgodicOp`,
  `ContinuousLinearMap.IsUniformlyErgodicOp`, `ContinuousLinearMap.IsStronglyPowerConvergentOp`,
  `ContinuousLinearMap.IsUniformlyPowerConvergentOp`, `ContinuousLinearMap.ergodicProjection`,
  `ContinuousLinearMap.powerLimit`, and the Cesàro implication chain
  (`IsUniformlyPowerConvergentOp` ⇒ `IsUniformlyErgodicOp` / `IsStronglyPowerConvergentOp` ⇒
  `IsMeanErgodicOp`).
- Unconditional ergodic projection algebra (`IsMeanErgodicOp.tendsto_inv_nsmul_pow_zero`,
  `mul_ergodicProjection`, `ergodicProjection_mul`, `ergodicProjection_mul_self`,
  `apply_eq_self_iff_ergodicProjection_eq`, `range_ergodicProjection_eq_ker`), their `powerLimit`
  counterparts, and positivity preservation (`isPositiveLinearMap_ergodicProjection`,
  `isPositiveLinearMap_powerLimit`).
- Direct-sum hyperplane spectral splitting: `ContinuousLinearMap.restrictKerDual`,
  `spectrum_restrictKerDual_subset`, `mem_spectrum_restrictKerDual_of_ne_one`,
  `range_powerLimit_eq_span_iff`, `tendsto_pow_restrictKerDual_zero`,
  `gelfandRadius_restrictKerDual_lt_one`, `one_notMem_spectrum_restrictKerDual`, and
  `spectrum_eq_insert_one_restrictKerDual`.
- Koliha's simple-pole theorem: `IsUniformlyPowerConvergentOp.isIsolatedSpectralPoint_one`,
  `IsUniformlyPowerConvergentOp.pointRieszProjection_one_eq_powerLimit`, and
  `IsUniformlyPowerConvergentOp.isSimpleSpectralPole_one`.
- Concrete witnesses and sharpness counterexamples on `Fin 2 → ℂ`: `coordProj0FinTwo`,
  `coordProj0_fin_two_complex_witness`, `neg_one_fin_two_complex_witness`, and
  `two_smul_one_fin_two_complex_witness`.
-/

public section

open Filter Metric Set Topology TauCeti.Contour
open scoped ENNReal NNReal Real

namespace ContinuousLinearMap

/-! ### Part 1: Cesàro Means, Ergodicity, and Power Convergence -/

section CesaroAndErgodicDefs

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The `n`-th Cesàro mean `(n : 𝕜)⁻¹ • ∑ i ∈ Finset.range n, T ^ i` of a bounded linear
endomorphism `T : E →L[𝕜] E`. -/
noncomputable def operatorCesaroMean (T : E →L[𝕜] E) (n : ℕ) : E →L[𝕜] E :=
  ((n : 𝕜)⁻¹) • ∑ i ∈ Finset.range n, T ^ i

/-- Definitional unfolding of `ContinuousLinearMap.operatorCesaroMean`. -/
theorem operatorCesaroMean_def (T : E →L[𝕜] E) (n : ℕ) :
    T.operatorCesaroMean n = ((n : 𝕜)⁻¹) • ∑ i ∈ Finset.range n, T ^ i := by rfl

@[simp, grind =] theorem operatorCesaroMean_zero (T : E →L[𝕜] E) : T.operatorCesaroMean 0 = 0 := by
  simp [operatorCesaroMean_def]

@[simp, grind =] theorem operatorCesaroMean_one (T : E →L[𝕜] E) : T.operatorCesaroMean 1 = 1 := by
  simp [operatorCesaroMean_def]

@[simp, grind =] theorem operatorCesaroMean_apply (T : E →L[𝕜] E) (n : ℕ) (x : E) :
    T.operatorCesaroMean n x = ((n : 𝕜)⁻¹) • ∑ i ∈ Finset.range n, (T ^ i) x := by
      simp [operatorCesaroMean_def]

/-- `T : E →L[𝕜] E` is *mean ergodic* if there exists a bounded linear operator `P : E →L[𝕜] E`
such that `T.operatorCesaroMean n x → P x` for every `x : E`. -/
def IsMeanErgodicOp (T : E →L[𝕜] E) : Prop :=
  ∃ P : E →L[𝕜] E, ∀ x : E, Tendsto (fun n : ℕ ↦ T.operatorCesaroMean n x) atTop (𝓝 (P x))

theorem isMeanErgodicOp_def (T : E →L[𝕜] E) :
    T.IsMeanErgodicOp =
      ∃ P : E →L[𝕜] E, ∀ x : E, Tendsto (fun n : ℕ ↦ T.operatorCesaroMean n x) atTop (𝓝 (P x)) := by
        rfl

@[simp, grind =] theorem isMeanErgodicOp_iff {T : E →L[𝕜] E} :
    T.IsMeanErgodicOp ↔
      ∃ P : E →L[𝕜] E, ∀ x : E, Tendsto (fun n : ℕ ↦ T.operatorCesaroMean n x) atTop (𝓝 (P x)) := by
        rfl

/-- `T : E →L[𝕜] E` is *uniformly ergodic* if there exists `P : E →L[𝕜] E` such that
`T.operatorCesaroMean n → P` in the operator norm topology. -/
def IsUniformlyErgodicOp (T : E →L[𝕜] E) : Prop :=
  ∃ P : E →L[𝕜] E, Tendsto (fun n : ℕ ↦ T.operatorCesaroMean n) atTop (𝓝 P)

theorem isUniformlyErgodicOp_def (T : E →L[𝕜] E) :
    T.IsUniformlyErgodicOp =
      ∃ P : E →L[𝕜] E, Tendsto (fun n : ℕ ↦ T.operatorCesaroMean n) atTop (𝓝 P) := by
  rfl

@[simp, grind =] theorem isUniformlyErgodicOp_iff {T : E →L[𝕜] E} :
    T.IsUniformlyErgodicOp ↔
      ∃ P : E →L[𝕜] E, Tendsto (fun n : ℕ ↦ T.operatorCesaroMean n) atTop (𝓝 P) := by
  rfl

/-- `T : E →L[𝕜] E` is *strongly power convergent* if there exists `P : E →L[𝕜] E` such that
`(T ^ n) x → P x` for every `x : E`. -/
def IsStronglyPowerConvergentOp (T : E →L[𝕜] E) : Prop :=
  ∃ P : E →L[𝕜] E, ∀ x : E, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 (P x))

theorem isStronglyPowerConvergentOp_def (T : E →L[𝕜] E) :
    T.IsStronglyPowerConvergentOp =
      ∃ P : E →L[𝕜] E, ∀ x : E, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 (P x)) := by rfl

@[simp, grind =] theorem isStronglyPowerConvergentOp_iff {T : E →L[𝕜] E} :
    T.IsStronglyPowerConvergentOp ↔
      ∃ P : E →L[𝕜] E, ∀ x : E, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 (P x)) := by rfl

/-- `T : E →L[𝕜] E` is *uniformly power convergent* if there exists `P : E →L[𝕜] E` such that
`T ^ n → P` in the operator norm topology. -/
def IsUniformlyPowerConvergentOp (T : E →L[𝕜] E) : Prop :=
  ∃ P : E →L[𝕜] E, Tendsto (fun n : ℕ ↦ T ^ n) atTop (𝓝 P)

theorem isUniformlyPowerConvergentOp_def (T : E →L[𝕜] E) :
    T.IsUniformlyPowerConvergentOp = ∃ P : E →L[𝕜] E, Tendsto (fun n : ℕ ↦ T ^ n) atTop (𝓝 P) := by
  rfl

@[simp, grind =] theorem isUniformlyPowerConvergentOp_iff {T : E →L[𝕜] E} :
    T.IsUniformlyPowerConvergentOp ↔ ∃ P : E →L[𝕜] E, Tendsto (fun n : ℕ ↦ T ^ n) atTop (𝓝 P) := by
  rfl

/-- The ergodic projection `P : E →L[𝕜] E` of a mean ergodic operator (defaulting to `0` if not
mean ergodic). -/
noncomputable def ergodicProjection (T : E →L[𝕜] E) : E →L[𝕜] E := by
  classical exact if h : T.IsMeanErgodicOp then (isMeanErgodicOp_iff.mp h).choose else 0

/-- The strong/uniform power limit `P : E →L[𝕜] E` of a strongly power convergent operator
(defaulting to `0` if not strongly power convergent). -/
noncomputable def powerLimit (T : E →L[𝕜] E) : E →L[𝕜] E := by
  classical exact if h : T.IsStronglyPowerConvergentOp then
    (isStronglyPowerConvergentOp_iff.mp h).choose else 0

theorem ergodicProjection_def (T : E →L[𝕜] E) :
    T.ergodicProjection = @dite _ T.IsMeanErgodicOp (Classical.propDecidable _)
      (fun h ↦ (isMeanErgodicOp_iff.mp h).choose) (fun _ ↦ 0) := by rw [ergodicProjection]

theorem powerLimit_def (T : E →L[𝕜] E) :
    T.powerLimit = @dite _ T.IsStronglyPowerConvergentOp (Classical.propDecidable _)
      (fun h ↦ (isStronglyPowerConvergentOp_iff.mp h).choose) (fun _ ↦ 0) := by rw [powerLimit]

/-- For a mean ergodic operator `T`, the Cesàro means `T.operatorCesaroMean n x` converge
strongly to `T.ergodicProjection x`. -/
theorem tendsto_cesaroMean_ergodicProjection {T : E →L[𝕜] E} (hT : T.IsMeanErgodicOp) (x : E) :
    Tendsto (fun n : ℕ ↦ T.operatorCesaroMean n x) atTop (𝓝 (T.ergodicProjection x)) := by
  classical
  rw [ergodicProjection_def, dite_eq_left hT]; exact (isMeanErgodicOp_iff.mp hT).choose_spec x

/-- Uniqueness characterization of `T.ergodicProjection` from pointwise Cesàro convergence. -/
theorem ergodicProjection_eq_of_tendsto {T P : E →L[𝕜] E}
    (hP : ∀ x : E, Tendsto (fun n : ℕ ↦ T.operatorCesaroMean n x) atTop (𝓝 (P x))) :
    T.ergodicProjection = P :=
  ext fun x ↦ tendsto_nhds_unique
    (tendsto_cesaroMean_ergodicProjection (isMeanErgodicOp_iff.mpr ⟨P, hP⟩) x) (hP x)

/-- For a strongly power convergent operator `T`, the powers `(T ^ n) x` converge strongly to
`T.powerLimit x`. -/
theorem tendsto_pow_powerLimit {T : E →L[𝕜] E} (hT : T.IsStronglyPowerConvergentOp) (x : E) :
    Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 (T.powerLimit x)) := by
  classical
  rw [powerLimit_def, dite_eq_left hT]; exact (isStronglyPowerConvergentOp_iff.mp hT).choose_spec x

/-- Uniqueness characterization of `T.powerLimit` from pointwise power convergence. -/
theorem powerLimit_eq_of_tendsto {T P : E →L[𝕜] E}
    (hP : ∀ x : E, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 (P x))) : T.powerLimit = P :=
  ext fun x ↦ tendsto_nhds_unique
    (tendsto_pow_powerLimit (isStronglyPowerConvergentOp_iff.mpr ⟨P, hP⟩) x) (hP x)

end CesaroAndErgodicDefs

section CesaroConvergence

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma tendsto_cesaro_seq_zero_of_tendsto_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {a : ℕ → F} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((n : 𝕜)⁻¹) • ∑ i ∈ Finset.range n, a i) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp ha (ε / 2) (half_pos hε))
  let C : ℝ := ∑ i ∈ Finset.range N, ‖a i‖
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / ε)
  refine Filter.eventually_atTop.mpr ⟨max (max N M) 1, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N M).trans ((le_max_left _ 1).trans hn)
  have hnM : M ≤ n := (le_max_right N M).trans ((le_max_left _ 1).trans hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right _ 1).trans hn)
  rw [dist_zero_right, norm_smul, norm_inv, RCLike.norm_natCast]
  have hsplit : Finset.range n = Finset.range N ∪ Finset.Ico N n := by
    ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range N) (Finset.Ico N n) := by
    rw [Finset.disjoint_left]; intro i h1 h2; rw [Finset.mem_range] at h1
    rw [Finset.mem_Ico] at h2; omega
  have hsum_norm : ‖∑ i ∈ Finset.range n, a i‖ ≤ C + (n : ℝ) * (ε / 2) := by
    calc ‖∑ i ∈ Finset.range n, a i‖ ≤ ∑ i ∈ Finset.range n, ‖a i‖ := norm_sum_le _ _
      _ = (∑ i ∈ Finset.range N, ‖a i‖) + ∑ i ∈ Finset.Ico N n, ‖a i‖ := by
            rw [hsplit, Finset.sum_union hdisj]
      _ ≤ C + ∑ _i ∈ Finset.Ico N n, (ε / 2) :=
            add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ by
              simpa [dist_zero_right] using (hN i (Finset.mem_Ico.mp hi).1).le)
      _ = C + ((n - N : ℕ) : ℝ) * (ε / 2) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ C + (n : ℝ) * (ε / 2) := by gcongr; exact Nat.cast_le.mpr (Nat.sub_le n N)
  have hterm1 : (n : ℝ)⁻¹ * C < ε / 2 := by
    have hM_lt : 2 * C / ε < (n : ℝ) := hM.trans_le (Nat.cast_le.mpr hnM)
    rw [div_lt_iff₀ hε] at hM_lt; rw [inv_mul_lt_iff₀ hn_pos]; linarith
  calc (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n, a i‖
      ≤ (n : ℝ)⁻¹ * (C + (n : ℝ) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hn_pos.le)
    _ = (n : ℝ)⁻¹ * C + ε / 2 := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    _ < ε := by linarith

private lemma tendsto_cesaro_seq_of_tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {a : ℕ → F} {c : F} (ha : Tendsto a atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ ((n : 𝕜)⁻¹) • ∑ i ∈ Finset.range n, a i) atTop (𝓝 c) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((n : 𝕜)⁻¹) • ∑ i ∈ Finset.range n, (a i - c)) atTop (𝓝 0) :=
    tendsto_cesaro_seq_zero_of_tendsto_zero
      (by simpa [sub_self] using ha.sub (tendsto_const_nhds (x := c)))
  have h1 : Tendsto (fun n : ℕ ↦ (((n : 𝕜)⁻¹) • ∑ i ∈ Finset.range n, (a i - c)) + c)
      atTop (𝓝 c) := by simpa [zero_add] using h0.add (tendsto_const_nhds (x := c))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ hn0, one_smul, sub_add_cancel]

/-- Every strongly power convergent operator is mean ergodic. -/
theorem IsStronglyPowerConvergentOp.isMeanErgodicOp {T : E →L[𝕜] E}
    (hT : T.IsStronglyPowerConvergentOp) : T.IsMeanErgodicOp := by
  obtain ⟨P, hP⟩ := isStronglyPowerConvergentOp_iff.mp hT
  refine isMeanErgodicOp_iff.mpr ⟨P, fun x ↦ ?_⟩
  simpa only [operatorCesaroMean_apply] using tendsto_cesaro_seq_of_tendsto (hP x)

/-- For a strongly power convergent operator `T`, `T.ergodicProjection = T.powerLimit`. -/
theorem IsStronglyPowerConvergentOp.ergodicProjection_eq_powerLimit {T : E →L[𝕜] E}
    (hT : T.IsStronglyPowerConvergentOp) : T.ergodicProjection = T.powerLimit :=
  ergodicProjection_eq_of_tendsto fun x ↦ by
    simpa only [operatorCesaroMean_apply] using
      tendsto_cesaro_seq_of_tendsto (tendsto_pow_powerLimit hT x)

/-- Every uniformly power convergent operator is uniformly ergodic. -/
theorem IsUniformlyPowerConvergentOp.isUniformlyErgodicOp {T : E →L[𝕜] E}
    (hT : T.IsUniformlyPowerConvergentOp) : T.IsUniformlyErgodicOp := by
  obtain ⟨P, hP⟩ := isUniformlyPowerConvergentOp_iff.mp hT
  exact isUniformlyErgodicOp_iff.mpr
    ⟨P, by simpa only [operatorCesaroMean_def] using tendsto_cesaro_seq_of_tendsto hP⟩

/-- Every uniformly power convergent operator is strongly power convergent. -/
theorem IsUniformlyPowerConvergentOp.isStronglyPowerConvergentOp {T : E →L[𝕜] E}
    (hT : T.IsUniformlyPowerConvergentOp) : T.IsStronglyPowerConvergentOp := by
  obtain ⟨P, hP⟩ := isUniformlyPowerConvergentOp_iff.mp hT
  exact isStronglyPowerConvergentOp_iff.mpr
    ⟨P, fun x ↦ (apply 𝕜 E x).continuous.tendsto P |>.comp hP⟩

/-- Every uniformly ergodic operator is mean ergodic. -/
theorem IsUniformlyErgodicOp.isMeanErgodicOp {T : E →L[𝕜] E}
    (hT : T.IsUniformlyErgodicOp) : T.IsMeanErgodicOp := by
  obtain ⟨P, hP⟩ := isUniformlyErgodicOp_iff.mp hT
  exact isMeanErgodicOp_iff.mpr ⟨P, fun x ↦ (apply 𝕜 E x).continuous.tendsto P |>.comp hP⟩

/-- If `T` is uniformly power convergent, then `T ^ n → T.powerLimit` in operator norm. -/
theorem IsUniformlyPowerConvergentOp.tendsto_powerLimit {T : E →L[𝕜] E}
    (hT : T.IsUniformlyPowerConvergentOp) :
    Tendsto (fun n : ℕ ↦ T ^ n) atTop (𝓝 T.powerLimit) := by
  obtain ⟨P, hP⟩ := isUniformlyPowerConvergentOp_iff.mp hT
  rwa [powerLimit_eq_of_tendsto fun x ↦ (apply 𝕜 E x).continuous.tendsto P |>.comp hP]

/-- If `T` is uniformly ergodic, then `T.operatorCesaroMean n → T.ergodicProjection` in
operator norm. -/
theorem IsUniformlyErgodicOp.tendsto_ergodicProjection {T : E →L[𝕜] E}
    (hT : T.IsUniformlyErgodicOp) :
    Tendsto (fun n : ℕ ↦ T.operatorCesaroMean n) atTop (𝓝 T.ergodicProjection) := by
  obtain ⟨P, hP⟩ := isUniformlyErgodicOp_iff.mp hT
  rwa [ergodicProjection_eq_of_tendsto fun x ↦ (apply 𝕜 E x).continuous.tendsto P |>.comp hP]

end CesaroConvergence

/-! ### Part 2: Ergodic Projection Algebra and Positivity Preservation -/

section ErgodicProjectionAlgebra

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma tendsto_inv_natCast_zero :
    Tendsto (fun n : ℕ ↦ ((n : 𝕜)⁻¹)) atTop (𝓝 (0 : 𝕜)) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <|
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ by simp

private lemma cesaroMean_sub_comp_cesaroMean (T : E →L[𝕜] E) (n : ℕ) :
    T * T.operatorCesaroMean n - T.operatorCesaroMean n = ((n : 𝕜)⁻¹) • (T ^ n - 1) := by
  rw [operatorCesaroMean_def, mul_smul_comm, ← smul_sub, Finset.mul_sum]; congr 1
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← pow_succ']
    have h1 : (∑ x ∈ Finset.range k, T * T ^ x) + T ^ (k + 1) -
        ((∑ x ∈ Finset.range k, T ^ x) + T ^ k) =
        ((∑ x ∈ Finset.range k, T * T ^ x) - ∑ x ∈ Finset.range k, T ^ x) +
          (T ^ (k + 1) - T ^ k) := by abel
    rw [h1, ih]; abel

private lemma comp_cesaroMean_sub_cesaroMean (T : E →L[𝕜] E) (n : ℕ) :
    T.operatorCesaroMean n * T - T.operatorCesaroMean n = ((n : 𝕜)⁻¹) • (T ^ n - 1) := by
  rw [operatorCesaroMean_def, smul_mul_assoc, ← smul_sub, Finset.sum_mul]
  simp_rw [show ∀ i : ℕ, T ^ i * T = T * T ^ i from fun i ↦ by rw [← pow_succ, ← pow_succ']]
  rw [← Finset.mul_sum, smul_sub, ← mul_smul_comm, ← operatorCesaroMean_def,
    cesaroMean_sub_comp_cesaroMean]

/-- For every mean ergodic operator `T`, `(n : 𝕜)⁻¹ • (T ^ n) x → 0` unconditionally for every
`x : E`. -/
theorem IsMeanErgodicOp.tendsto_inv_nsmul_pow_zero {T : E →L[𝕜] E}
    (hT : T.IsMeanErgodicOp) (x : E) :
    Tendsto (fun n : ℕ ↦ ((n : 𝕜)⁻¹) • (T ^ n) x) atTop (𝓝 0) := by
  have hces := tendsto_cesaroMean_ergodicProjection hT x
  have hces_succ := (tendsto_add_atTop_iff_nat 1).mpr hces
  have hscalar : Tendsto (fun n : ℕ ↦ (1 : 𝕜) + (n : 𝕜)⁻¹) atTop (𝓝 (1 : 𝕜)) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_natCast_zero (𝕜 := 𝕜))
  have hprod : Tendsto (fun n : ℕ ↦ ((1 : 𝕜) + (n : 𝕜)⁻¹) • T.operatorCesaroMean (n + 1) x -
      T.operatorCesaroMean n x) atTop (𝓝 0) := by
    simpa [one_smul, sub_self] using (hscalar.smul hces_succ).sub hces
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hcoeff : ((1 : 𝕜) + (n : 𝕜)⁻¹) * (((n + 1 : ℕ) : 𝕜)⁻¹) = (n : 𝕜)⁻¹ := by
    push_cast; field_simp [hn0]
  rw [operatorCesaroMean_apply, operatorCesaroMean_apply, smul_smul, hcoeff, Finset.sum_range_succ,
    smul_add,
    add_sub_cancel_left]

/-- For every mean ergodic operator `T`, the ergodic projection `P = T.ergodicProjection` satisfies
`T * P = P`. -/
theorem IsMeanErgodicOp.mul_ergodicProjection {T : E →L[𝕜] E} (hT : T.IsMeanErgodicOp) :
    T * T.ergodicProjection = T.ergodicProjection := by
  ext x
  have h1 : Tendsto (fun n : ℕ ↦ (T * T.operatorCesaroMean n) x) atTop
      (𝓝 (T (T.ergodicProjection x))) :=
    ((T.continuous.tendsto _).comp (tendsto_cesaroMean_ergodicProjection hT x)).congr
      fun n ↦ (mul_apply_eq_comp T (T.operatorCesaroMean n) x).symm
  have h2 : Tendsto (fun n : ℕ ↦ (T * T.operatorCesaroMean n -
    T.operatorCesaroMean n) x) atTop (𝓝 0) := by
    have heq : ∀ n : ℕ, (T * T.operatorCesaroMean n - T.operatorCesaroMean n) x =
        ((n : 𝕜)⁻¹) • (T ^ n) x - ((n : 𝕜)⁻¹) • x := fun n ↦ by
      simpa [smul_sub] using DFunLike.congr_fun (cesaroMean_sub_comp_cesaroMean T n) x
    simp_rw [heq]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : 𝕜)⁻¹) • x) atTop (𝓝 0) := by
      simpa using (tendsto_inv_natCast_zero (𝕜 := 𝕜)).smul_const x
    simpa using (hT.tendsto_inv_nsmul_pow_zero x).sub hinv
  have h3 : Tendsto (fun n : ℕ ↦ T.operatorCesaroMean n x) atTop (𝓝 (T (T.ergodicProjection x)))
    := by
    simpa [sub_sub_cancel] using (h1.sub h2)
  exact tendsto_nhds_unique h3 (tendsto_cesaroMean_ergodicProjection hT x)

/-- For every mean ergodic operator `T`, the ergodic projection `P = T.ergodicProjection` satisfies
`P * T = P`. -/
theorem IsMeanErgodicOp.ergodicProjection_mul {T : E →L[𝕜] E} (hT : T.IsMeanErgodicOp) :
    T.ergodicProjection * T = T.ergodicProjection := by
  ext x
  have h1 : Tendsto (fun n : ℕ ↦ (T.operatorCesaroMean n * T) x) atTop
      (𝓝 (T.ergodicProjection (T x))) :=
    (tendsto_cesaroMean_ergodicProjection hT (T x)).congr
      fun n ↦ (mul_apply_eq_comp (T.operatorCesaroMean n) T x).symm
  have h2 : Tendsto (fun n : ℕ ↦ (T.operatorCesaroMean n * T) x) atTop (𝓝 (T.ergodicProjection x))
    := by
    have hmul : ∀ n : ℕ, (T.operatorCesaroMean n * T) x = (T * T.operatorCesaroMean n) x :=
      fun n ↦ by
      have hdiff : T.operatorCesaroMean n * T - T.operatorCesaroMean n =
        T * T.operatorCesaroMean n - T.operatorCesaroMean n := by
        rw [comp_cesaroMean_sub_cesaroMean, cesaroMean_sub_comp_cesaroMean]
      exact DFunLike.congr_fun (sub_left_injective hdiff) x
    simp_rw [hmul]
    have ht : Tendsto (fun n : ℕ ↦ (T * T.operatorCesaroMean n) x) atTop
        (𝓝 (T (T.ergodicProjection x))) :=
      ((T.continuous.tendsto _).comp (tendsto_cesaroMean_ergodicProjection hT x)).congr
        fun n ↦ (mul_apply_eq_comp T (T.operatorCesaroMean n) x).symm
    rwa [show T (T.ergodicProjection x) = T.ergodicProjection x from
      DFunLike.congr_fun hT.mul_ergodicProjection x] at ht
  exact tendsto_nhds_unique h1 h2

/-- For every mean ergodic operator `T`, `P = T.ergodicProjection` is idempotent (`P * P = P`). -/
theorem IsMeanErgodicOp.ergodicProjection_mul_self {T : E →L[𝕜] E} (hT : T.IsMeanErgodicOp) :
    T.ergodicProjection * T.ergodicProjection = T.ergodicProjection := by
  have hP_pow : ∀ i : ℕ, (T ^ i) * T.ergodicProjection = T.ergodicProjection := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_assoc, hT.mul_ergodicProjection, ih]
  have hcesP : ∀ n : ℕ, 1 ≤ n →
    T.operatorCesaroMean n * T.ergodicProjection = T.ergodicProjection := by
    intro n hn
    have hn0 : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    rw [operatorCesaroMean_def, smul_mul_assoc, Finset.sum_mul]
    simp_rw [hP_pow]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
      inv_mul_cancel₀ hn0, one_smul]
  ext x
  have hlim : Tendsto (fun n : ℕ ↦ (T.operatorCesaroMean n * T.ergodicProjection) x) atTop
      (𝓝 (T.ergodicProjection (T.ergodicProjection x))) :=
    (tendsto_cesaroMean_ergodicProjection hT (T.ergodicProjection x)).congr
      fun n ↦ (mul_apply_eq_comp (T.operatorCesaroMean n) T.ergodicProjection x).symm
  have hconst : Tendsto (fun n : ℕ ↦ (T.operatorCesaroMean n * T.ergodicProjection) x) atTop
      (𝓝 (T.ergodicProjection x)) :=
    tendsto_const_nhds.congr' <| Filter.eventually_atTop.mpr
      ⟨1, fun n hn ↦ (DFunLike.congr_fun (hcesP n hn) x).symm⟩
  exact tendsto_nhds_unique hlim hconst

/-- Fixed points of a mean ergodic operator `T` coincide with fixed points of
`T.ergodicProjection`. -/
theorem IsMeanErgodicOp.apply_eq_self_iff_ergodicProjection_eq {T : E →L[𝕜] E}
    (hT : T.IsMeanErgodicOp) (x : E) : T x = x ↔ T.ergodicProjection x = x := by
  constructor
  · intro hx
    have hpow_x : ∀ i : ℕ, (T ^ i) x = x := fun i ↦ by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', mul_apply_eq_comp]; change T ((T ^ i) x) = x; rw [ih, hx]
    have hces : ∀ n : ℕ, 1 ≤ n → T.operatorCesaroMean n x = x := fun n hn ↦ by
      have hn0 : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
      rw [operatorCesaroMean_apply]; simp_rw [hpow_x]
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
        inv_mul_cancel₀ hn0, one_smul]
    exact tendsto_nhds_unique (tendsto_cesaroMean_ergodicProjection hT x) <|
      tendsto_const_nhds.congr' <| Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (hces n hn).symm⟩
  · intro hx
    have hTP : T (T.ergodicProjection x) = T.ergodicProjection x :=
      DFunLike.congr_fun hT.mul_ergodicProjection x
    rwa [hx] at hTP

/-- For every mean ergodic operator `T`, the range of `T.ergodicProjection` equals the fixed-point
subspace `ker (T - 1)`. -/
theorem IsMeanErgodicOp.range_ergodicProjection_eq_ker {T : E →L[𝕜] E} (hT : T.IsMeanErgodicOp) :
    LinearMap.range T.ergodicProjection.toLinearMap =
      LinearMap.ker (T - (1 : E →L[𝕜] E)).toLinearMap := by
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  change (∃ u : E, T.ergodicProjection u = x) ↔ T x - x = 0
  rw [sub_eq_zero]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ DFunLike.congr_fun hT.mul_ergodicProjection u,
    fun hx ↦ ⟨x, (hT.apply_eq_self_iff_ergodicProjection_eq x).mp hx⟩⟩

/-- For a strongly power convergent operator `T`, `(n : 𝕜)⁻¹ • (T ^ n) x → 0` automatically. -/
theorem IsStronglyPowerConvergentOp.tendsto_inv_nsmul_pow_zero {T : E →L[𝕜] E}
    (hT : T.IsStronglyPowerConvergentOp) (x : E) :
    Tendsto (fun n : ℕ ↦ ((n : 𝕜)⁻¹) • (T ^ n) x) atTop (𝓝 0) :=
  hT.isMeanErgodicOp.tendsto_inv_nsmul_pow_zero x

/-- For a strongly power convergent operator `T`, `T.powerLimit * T.powerLimit = T.powerLimit`. -/
theorem IsStronglyPowerConvergentOp.powerLimit_mul_self {T : E →L[𝕜] E}
    (hT : T.IsStronglyPowerConvergentOp) : T.powerLimit * T.powerLimit = T.powerLimit := by
  rw [← hT.ergodicProjection_eq_powerLimit]; exact hT.isMeanErgodicOp.ergodicProjection_mul_self

/-- For a strongly power convergent operator `T`, `T * T.powerLimit = T.powerLimit`. -/
theorem IsStronglyPowerConvergentOp.mul_powerLimit {T : E →L[𝕜] E}
    (hT : T.IsStronglyPowerConvergentOp) : T * T.powerLimit = T.powerLimit := by
  rw [← hT.ergodicProjection_eq_powerLimit]; exact hT.isMeanErgodicOp.mul_ergodicProjection

/-- For a strongly power convergent operator `T`, `T.powerLimit * T = T.powerLimit`. -/
theorem IsStronglyPowerConvergentOp.powerLimit_mul {T : E →L[𝕜] E}
    (hT : T.IsStronglyPowerConvergentOp) : T.powerLimit * T = T.powerLimit := by
  rw [← hT.ergodicProjection_eq_powerLimit]; exact hT.isMeanErgodicOp.ergodicProjection_mul

/-- Fixed-point characterization for `T.powerLimit`. -/
theorem IsStronglyPowerConvergentOp.apply_eq_self_iff_powerLimit_eq {T : E →L[𝕜] E}
    (hT : T.IsStronglyPowerConvergentOp) (x : E) : T x = x ↔ T.powerLimit x = x := by
  rw [← hT.ergodicProjection_eq_powerLimit]
  exact hT.isMeanErgodicOp.apply_eq_self_iff_ergodicProjection_eq x

/-- `LinearMap.range T.powerLimit.toLinearMap = LinearMap.ker (T - 1).toLinearMap`. -/
theorem IsStronglyPowerConvergentOp.range_powerLimit_eq_ker {T : E →L[𝕜] E}
    (hT : T.IsStronglyPowerConvergentOp) :
    LinearMap.range T.powerLimit.toLinearMap =
      LinearMap.ker (T - (1 : E →L[𝕜] E)).toLinearMap := by
  rw [← hT.ergodicProjection_eq_powerLimit]
  exact hT.isMeanErgodicOp.range_ergodicProjection_eq_ker

end ErgodicProjectionAlgebra

section ErgodicPositivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E]

/-- If `T : E →L[ℝ] E` is positive, `{x : E | 0 ≤ x}` is closed, and `T` is mean ergodic, then
`T.ergodicProjection` is positive. -/
theorem IsMeanErgodicOp.isPositiveLinearMap_ergodicProjection {T : E →L[ℝ] E}
    (hT : T.IsMeanErgodicOp) (hpos : IsPositiveLinearMap T)
    (hclosed : IsClosed {x : E | 0 ≤ x}) : IsPositiveLinearMap T.ergodicProjection := by
  have hpow_pos : ∀ i : ℕ, IsPositiveLinearMap (T ^ i) := fun i ↦ by
    induction i with
    | zero => intro x hx; simpa using hx
    | succ i ih => intro x hx; rw [pow_succ', mul_apply_eq_comp]; exact hpos (ih hx)
  refine (isPositiveLinearMap_iff _).mpr fun x hx ↦
    hclosed.mem_of_tendsto (tendsto_cesaroMean_ergodicProjection hT x) <|
      Filter.Eventually.of_forall fun n ↦ ?_
  change 0 ≤ T.operatorCesaroMean n x; rw [operatorCesaroMean_apply]
  exact smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ (isPositiveLinearMap_iff _).mp (hpow_pos i) hx)

/-- If `T : E →L[ℝ] E` is positive, `{x : E | 0 ≤ x}` is closed, and `T` is strongly power
convergent, then `T.powerLimit` is positive. -/
theorem IsStronglyPowerConvergentOp.isPositiveLinearMap_powerLimit {T : E →L[ℝ] E}
    (hT : T.IsStronglyPowerConvergentOp) (hpos : IsPositiveLinearMap T)
    (hclosed : IsClosed {x : E | 0 ≤ x}) : IsPositiveLinearMap T.powerLimit := by
  rw [← hT.ergodicProjection_eq_powerLimit]
  exact hT.isMeanErgodicOp.isPositiveLinearMap_ergodicProjection hpos hclosed

end ErgodicPositivity

/-! ### Part 3: Direct-Sum Hyperplane Spectral Splitting -/

section DirectSumSplitting

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Restriction of a bounded operator `T : E →L[𝕜] E` to the closed `T`-invariant hyperplane
`ker μ` whenever `∀ x, μ (T x) = μ x`. -/
def restrictKerDual (T : E →L[𝕜] E) (μ : StrongDual 𝕜 E) (hμT : ∀ x, μ (T x) = μ x) :
    LinearMap.ker μ.toLinearMap →L[𝕜] LinearMap.ker μ.toLinearMap :=
  (T.comp (LinearMap.ker μ.toLinearMap).subtypeL).codRestrict (LinearMap.ker μ.toLinearMap)
    fun x ↦ by change μ (T (x : E)) = 0; rw [hμT (x : E)]; exact x.2

/-- Definitional unfolding of `ContinuousLinearMap.restrictKerDual`. -/
theorem restrictKerDual_def (T : E →L[𝕜] E) (μ : StrongDual 𝕜 E) (hμT : ∀ x, μ (T x) = μ x) :
    T.restrictKerDual μ hμT =
      (T.comp (LinearMap.ker μ.toLinearMap).subtypeL).codRestrict (LinearMap.ker μ.toLinearMap)
        (fun x ↦ by change μ (T (x : E)) = 0; rw [hμT (x : E)]; exact x.2) := by rfl

@[simp, grind =]
theorem coe_restrictKerDual_apply (T : E →L[𝕜] E) (μ : StrongDual 𝕜 E)
    (hμT : ∀ x, μ (T x) = μ x) (x : LinearMap.ker μ.toLinearMap) :
    ((T.restrictKerDual μ hμT x : LinearMap.ker μ.toLinearMap) : E) = T (x : E) := by rfl

@[simp, grind =]
theorem coe_restrictKerDual_pow_apply (T : E →L[𝕜] E) (μ : StrongDual 𝕜 E)
    (hμT : ∀ x, μ (T x) = μ x) (n : ℕ) (x : LinearMap.ker μ.toLinearMap) :
    (((T.restrictKerDual μ hμT ^ n) x : LinearMap.ker μ.toLinearMap) : E) = (T ^ n) (x : E) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change ((T.restrictKerDual μ hμT ((T.restrictKerDual μ hμT ^ n) x) :
      LinearMap.ker μ.toLinearMap) : E) = T ((T ^ n) (x : E))
    rw [coe_restrictKerDual_apply, ih]

/-- **Spectral inclusion**: for `T ℓ = ℓ`, `μ ℓ = 1`, and `μ ∘ T = μ`, the spectrum of
`T.restrictKerDual μ hμT` on `ker μ` is contained in `spectrum 𝕜 T`. -/
theorem spectrum_restrictKerDual_subset {T : E →L[𝕜] E} {ℓ : E} (hTℓ : T ℓ = ℓ)
    {μ : StrongDual 𝕜 E} (hμℓ : μ ℓ = 1) (hμT : ∀ x, μ (T x) = μ x) :
    spectrum 𝕜 (T.restrictKerDual μ hμT) ⊆ spectrum 𝕜 T := by
  let H := LinearMap.ker μ.toLinearMap
  let TH := T.restrictKerDual μ hμT
  intro τ hτ; by_contra hnot
  obtain ⟨S, hS⟩ : IsUnit (algebraMap 𝕜 (E →L[𝕜] E) τ - T) :=
    not_not.mp (spectrum.mem_iff.not.mp hnot)
  let U : E →L[𝕜] E := ↑S⁻¹
  have hTS : ∀ x : E, (τ • (1 : E →L[𝕜] E) - T) (U x) = x := fun x ↦ by
    have h := DFunLike.congr_fun S.mul_inv x
    rw [hS, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp] at h; exact h
  have hST : ∀ x : E, U ((τ • (1 : E →L[𝕜] E) - T) x) = x := fun x ↦ by
    have h := DFunLike.congr_fun S.inv_mul x
    rw [hS, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp] at h; exact h
  have hU_inv : ∀ x : E, x ∈ H → U x ∈ H := fun x hx ↦ by
    have h1 : μ (τ • U x - T (U x)) = 0 := by
      have h := congrArg μ (hTS x); rwa [show μ x = 0 from hx] at h
    rw [map_sub, map_smul, hμT, smul_eq_mul] at h1
    have hfac : (τ - 1) * μ (U x) = 0 := by rw [sub_mul, one_mul]; exact h1
    rcases mul_eq_zero.mp hfac with hτ1 | hμUx
    · exfalso
      have h1' : (τ • (1 : E →L[𝕜] E) - T) ℓ = 0 := by
        change τ • ℓ - T ℓ = 0; rw [sub_eq_zero.mp hτ1, one_smul, hTℓ, sub_self]
      have hℓ0 : ℓ = 0 := by have h := (hST ℓ).symm; rwa [h1', map_zero] at h
      rw [hℓ0, map_zero] at hμℓ; exact zero_ne_one hμℓ
    · exact hμUx
  let UH : H →L[𝕜] H := (U.comp H.subtypeL).codRestrict H fun x ↦ hU_inv x x.2
  have hright : (algebraMap 𝕜 (H →L[𝕜] H) τ - TH) * UH = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]; ext x
    change τ • U (x : E) - T (U (x : E)) = (x : E); exact hTS (x : E)
  have hleft : UH * (algebraMap 𝕜 (H →L[𝕜] H) τ - TH) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]; ext x
    change U (τ • (x : E) - T (x : E)) = (x : E); exact hST (x : E)
  exact hτ (spectrum.mem_resolventSet_of_left_right_inverse hright hleft)

/-- **Punctured spectrum inclusion**: every spectral value `κ ≠ 1` of `T` belongs to
`spectrum 𝕜 (T.restrictKerDual μ hμT)`. -/
theorem mem_spectrum_restrictKerDual_of_ne_one {T : E →L[𝕜] E} {ℓ : E} (hTℓ : T ℓ = ℓ)
    {μ : StrongDual 𝕜 E} (hμℓ : μ ℓ = 1) (hμT : ∀ x, μ (T x) = μ x)
    {κ : 𝕜} (hκ : κ ∈ spectrum 𝕜 T) (hκ1 : κ ≠ 1) :
    κ ∈ spectrum 𝕜 (T.restrictKerDual μ hμT) := by
  let H := LinearMap.ker μ.toLinearMap
  let TH := T.restrictKerDual μ hμT
  by_contra hnot
  obtain ⟨S, hS⟩ : IsUnit (algebraMap 𝕜 (H →L[𝕜] H) κ - TH) :=
    not_not.mp (spectrum.mem_iff.not.mp hnot)
  let V : H →L[𝕜] H := ↑S⁻¹
  have hTS : ∀ x : H, (κ • (1 : H →L[𝕜] H) - TH) (V x) = x := fun x ↦ by
    have h := DFunLike.congr_fun S.mul_inv x
    rw [hS, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp] at h; exact h
  have hST : ∀ x : H, V ((κ • (1 : H →L[𝕜] H) - TH) x) = x := fun x ↦ by
    have h := DFunLike.congr_fun S.inv_mul x
    rw [hS, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp] at h; exact h
  let Q : E →L[𝕜] H := ((1 : E →L[𝕜] E) - μ.smulRight ℓ).codRestrict H fun x ↦ by
    change μ (x - μ x • ℓ) = 0; simp [hμℓ]
  let W : E →L[𝕜] E := (κ - 1)⁻¹ • μ.smulRight ℓ + H.subtypeL.comp (V.comp Q)
  have hκ1' : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ1
  have hright : (algebraMap 𝕜 (E →L[𝕜] E) κ - T) * W = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]; ext x
    have hV1 : κ • (V (Q x) : E) - T (V (Q x) : E) = (Q x : E) := congrArg Subtype.val (hTS (Q x))
    have hL1 : (κ • (1 : E →L[𝕜] E) - T) (((κ - 1)⁻¹ * μ x) • ℓ) = μ x • ℓ := by
      change κ • (((κ - 1)⁻¹ * μ x) • ℓ) - T (((κ - 1)⁻¹ * μ x) • ℓ) = μ x • ℓ
      rw [map_smul, hTℓ, smul_smul, ← sub_smul]; congr 1; field_simp [hκ1']
    have hW_app : W x = ((κ - 1)⁻¹ * μ x) • ℓ + (V (Q x) : E) := by simp [W, smul_smul]
    calc ((κ • (1 : E →L[𝕜] E) - T) * W) x = (κ • (1 : E →L[𝕜] E) - T) (W x) := by
          rw [mul_apply_eq_comp]
      _ = (κ • (1 : E →L[𝕜] E) - T) (((κ - 1)⁻¹ * μ x) • ℓ) +
            (κ • (V (Q x) : E) - T (V (Q x) : E)) := by rw [hW_app, map_add]; rfl
      _ = μ x • ℓ + (x - μ x • ℓ) := by rw [hL1, hV1]; rfl
      _ = x := by abel
  have hleft : W * (algebraMap 𝕜 (E →L[𝕜] E) κ - T) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]; ext x
    have hμTx : μ (κ • x - T x) = (κ - 1) * μ x := by
      rw [map_sub, map_smul, smul_eq_mul, hμT]; ring
    have hQTx : Q (κ • x - T x) = (κ • (1 : H →L[𝕜] H) - TH) (Q x) := by
      apply Subtype.ext
      change (κ • x - T x) - μ (κ • x - T x) • ℓ = κ • (x - μ x • ℓ) - T (x - μ x • ℓ)
      rw [hμTx, map_sub, map_smul, hTℓ]; module
    have hV2 : ((V (Q (κ • x - T x)) : H) : E) = x - μ x • ℓ := by rw [hQTx, hST]; rfl
    calc (W * (κ • (1 : E →L[𝕜] E) - T)) x = W (κ • x - T x) := by rw [mul_apply_eq_comp]; rfl
      _ = ((κ - 1)⁻¹ * μ (κ • x - T x)) • ℓ + ((V (Q (κ • x - T x)) : H) : E) := by
            simp [W, smul_smul]
      _ = μ x • ℓ + (x - μ x • ℓ) := by
            rw [hμTx, ← mul_assoc, inv_mul_cancel₀ hκ1', one_mul, hV2]
      _ = x := by abel
  exact hκ (spectrum.mem_resolventSet_of_left_right_inverse hright hleft)

/-- Characterization of `LinearMap.range T.powerLimit.toLinearMap = Submodule.span 𝕜 {ℓ}` as
`∀ x, T.powerLimit x = μ x • ℓ` when `T` is strongly power convergent with `T ℓ = ℓ`, `μ ℓ = 1`,
and `μ ∘ T = μ`. -/
theorem range_powerLimit_eq_span_iff {T : E →L[𝕜] E} (hT : T.IsStronglyPowerConvergentOp)
    {ℓ : E} (hTℓ : T ℓ = ℓ) {μ : StrongDual 𝕜 E} (hμℓ : μ ℓ = 1) (hμT : ∀ x, μ (T x) = μ x) :
    LinearMap.range T.powerLimit.toLinearMap = Submodule.span 𝕜 {ℓ} ↔
      ∀ x : E, T.powerLimit x = μ x • ℓ := by
  have hPℓ : T.powerLimit ℓ = ℓ := (hT.apply_eq_self_iff_powerLimit_eq ℓ).mp hTℓ
  have hμP : ∀ x : E, μ (T.powerLimit x) = μ x := fun x ↦ by
    have heq : ∀ n : ℕ, μ ((T ^ n) x) = μ x := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp]; change μ (T ((T ^ n) x)) = μ x; rw [hμT, ih]
    exact tendsto_nhds_unique
      (((μ.continuous.tendsto _).comp (tendsto_pow_powerLimit hT x)).congr heq) tendsto_const_nhds
  constructor
  · intro hrange x
    have hmem : T.powerLimit x ∈ Submodule.span 𝕜 ({ℓ} : Set E) :=
      hrange ▸ LinearMap.mem_range_self T.powerLimit.toLinearMap x
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hceq : c = μ x := by
      rw [← show μ (c • ℓ) = c by rw [map_smul, hμℓ, smul_eq_mul, mul_one], hc, hμP x]
    rw [← hc, hceq]
  · intro hP; ext x; constructor
    · rintro ⟨u, rfl⟩
      change T.powerLimit u ∈ Submodule.span 𝕜 ({ℓ} : Set E)
      rw [hP u]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · intro hx; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      exact ⟨c • ℓ, by simp [map_smul, hPℓ]⟩

/-- If `T` is uniformly power convergent with rank-one limit `P x = μ x • ℓ`, then the powers of
`T.restrictKerDual μ hμT` converge to `0` in operator norm. -/
theorem tendsto_pow_restrictKerDual_zero {T : E →L[𝕜] E}
    (hT : T.IsUniformlyPowerConvergentOp) {ℓ : E} {μ : StrongDual 𝕜 E}
    (hμT : ∀ x, μ (T x) = μ x) (hP : ∀ x : E, T.powerLimit x = μ x • ℓ) :
    Tendsto (fun n : ℕ ↦ T.restrictKerDual μ hμT ^ n) atTop (𝓝 0) := by
  let TH := T.restrictKerDual μ hμT
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hT.tendsto_powerLimit (ε / 2) (half_pos hε))
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  have hnorm_le : ‖TH ^ n‖ ≤ ‖T ^ n - T.powerLimit‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have heq : ((TH ^ n) x : E) = (T ^ n - T.powerLimit) (x : E) := by
      change (((T.restrictKerDual μ hμT ^ n) x : LinearMap.ker μ.toLinearMap) : E) =
        (T ^ n) (x : E) - T.powerLimit (x : E)
      rw [hP (x : E), show μ (x : E) = 0 from x.2, zero_smul, sub_zero,
        coe_restrictKerDual_pow_apply]
    calc ‖(TH ^ n) x‖ = ‖(T ^ n - T.powerLimit) (x : E)‖ := by rw [← heq]; rfl
      _ ≤ ‖T ^ n - T.powerLimit‖ * ‖x‖ := (T ^ n - T.powerLimit).le_opNorm (x : E)
  have hlt : ‖T ^ n - T.powerLimit‖ < ε / 2 := by simpa [dist_eq_norm] using hN n hn
  linarith

private lemma gelfandRadius_lt_one_of_tendsto_pow_zero {A : Type*} [NormedRing A]
    {a : A} (ha : Tendsto (fun n : ℕ ↦ a ^ n) atTop (𝓝 0)) : gelfandRadius a < 1 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp ha (1 / 2) (by norm_num))
  have haN : ‖a ^ max N 1‖ < 1 / 2 := by
    simpa [dist_zero_right] using hN (max N 1) (le_max_left N 1)
  have hle : gelfandRadius a ^ max N 1 ≤ ‖a ^ max N 1‖ := by
    rw [← gelfandRadius_pow_of_ne_zero a (by omega : max N 1 ≠ 0)]
    exact gelfandRadius_le_norm (a ^ max N 1)
  by_contra hge; push Not at hge; linarith [one_le_pow₀ (n := max N 1) hge]

/-- Under uniform power convergence with rank-one limit `P x = μ x • ℓ`, the Gelfand spectral
radius of `T.restrictKerDual μ hμT` is strictly less than `1`. -/
theorem gelfandRadius_restrictKerDual_lt_one {T : E →L[𝕜] E}
    (hT : T.IsUniformlyPowerConvergentOp) {ℓ : E} {μ : StrongDual 𝕜 E}
    (hμT : ∀ x, μ (T x) = μ x) (hP : ∀ x : E, T.powerLimit x = μ x • ℓ) :
    gelfandRadius (T.restrictKerDual μ hμT) < 1 :=
  gelfandRadius_lt_one_of_tendsto_pow_zero (tendsto_pow_restrictKerDual_zero hT hμT hP)

private lemma isUnit_one_sub_of_tendsto_pow_zero {A : Type*} [NormedRing A] [CompleteSpace A]
    {a : A} (ha : Tendsto (fun n : ℕ ↦ a ^ n) atTop (𝓝 0)) : IsUnit (1 - a) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp ha (1 / 2) (by norm_num))
  let m := max N 1
  have ha_lt : ‖a ^ m‖ < 1 := by
    have h := hN m (le_max_left N 1); rw [dist_zero_right] at h; exact h.trans (by norm_num)
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one ha_lt
  let s : A := ∑ i ∈ Finset.range m, a ^ i
  have hfac : (1 - a) * s = 1 - a ^ m := by
    dsimp only [s]; rw [sub_mul, one_mul, Finset.mul_sum]
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← pow_succ']
      have h1 : (∑ x ∈ Finset.range k, a ^ x) + a ^ k -
          ((∑ x ∈ Finset.range k, a * a ^ x) + a ^ (k + 1)) =
          ((∑ x ∈ Finset.range k, a ^ x) - ∑ x ∈ Finset.range k, a * a ^ x) +
            (a ^ k - a ^ (k + 1)) := by abel
      rw [h1, ih]; abel
  have hcomm : s * (1 - a) = 1 - a ^ m := by
    dsimp only [s]; rw [mul_sub, mul_one, Finset.sum_mul]
    simp_rw [show ∀ i : ℕ, a ^ i * a = a * a ^ i from fun i ↦ by rw [← pow_succ, ← pow_succ']]
    rw [← Finset.mul_sum]; simpa only [s, sub_mul, one_mul] using hfac
  have hright : (1 - a) * (s * ↑u⁻¹) = 1 := by rw [← mul_assoc, hfac, ← hu, u.mul_inv]
  have hleft : (↑u⁻¹ * s) * (1 - a) = 1 := by rw [mul_assoc, hcomm, ← hu, u.inv_mul]
  have heq_inv : s * ↑u⁻¹ = ↑u⁻¹ * s := by
    calc s * ↑u⁻¹ = ((↑u⁻¹ * s) * (1 - a)) * (s * ↑u⁻¹) := by rw [hleft, one_mul]
      _ = (↑u⁻¹ * s) * ((1 - a) * (s * ↑u⁻¹)) := by rw [mul_assoc]
      _ = ↑u⁻¹ * s := by rw [hright, mul_one]
  exact ⟨⟨1 - a, s * ↑u⁻¹, hright, heq_inv ▸ hleft⟩, rfl⟩

variable [CompleteSpace E]

/-- Under uniform power convergence with rank-one limit `P x = μ x • ℓ`, `1` does not belong to
`spectrum 𝕜 (T.restrictKerDual μ hμT)`. -/
theorem one_notMem_spectrum_restrictKerDual {T : E →L[𝕜] E}
    (hT : T.IsUniformlyPowerConvergentOp) {ℓ : E} {μ : StrongDual 𝕜 E}
    (hμT : ∀ x, μ (T x) = μ x) (hP : ∀ x : E, T.powerLimit x = μ x • ℓ) :
    (1 : 𝕜) ∉ spectrum 𝕜 (T.restrictKerDual μ hμT) := by
  have : CompleteSpace (LinearMap.ker μ.toLinearMap) := μ.isClosed_ker.completeSpace_coe
  rw [spectrum.mem_iff, not_not, map_one]
  exact isUnit_one_sub_of_tendsto_pow_zero (tendsto_pow_restrictKerDual_zero hT hμT hP)

/-- **Direct-sum hyperplane spectral splitting**: if `T ℓ = ℓ`, `μ ℓ = 1`, `μ ∘ T = μ`, and `T` is
uniformly power convergent with rank-one limit `P x = μ x • ℓ`, then
`spectrum 𝕜 T = insert 1 (spectrum 𝕜 (T.restrictKerDual μ hμT))` with `1` outside
`spectrum 𝕜 (T.restrictKerDual μ hμT)`. -/
theorem spectrum_eq_insert_one_restrictKerDual {T : E →L[𝕜] E}
    (hT : T.IsUniformlyPowerConvergentOp) {ℓ : E} (hTℓ : T ℓ = ℓ)
    {μ : StrongDual 𝕜 E} (hμℓ : μ ℓ = 1) (hμT : ∀ x, μ (T x) = μ x)
    (hP : ∀ x : E, T.powerLimit x = μ x • ℓ) :
    spectrum 𝕜 T = insert 1 (spectrum 𝕜 (T.restrictKerDual μ hμT)) ∧
      (1 : 𝕜) ∉ spectrum 𝕜 (T.restrictKerDual μ hμT) := by
  refine ⟨?_, one_notMem_spectrum_restrictKerDual hT hμT hP⟩
  have hℓ0 : ℓ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hμℓ; exact zero_ne_one hμℓ
  have h1T : (1 : 𝕜) ∈ spectrum 𝕜 T := by
    rw [spectrum.mem_iff, map_one]; rintro ⟨u, hu⟩
    have hker : ((1 : E →L[𝕜] E) - T) ℓ = 0 := by change ℓ - T ℓ = 0; rw [hTℓ, sub_self]
    have h := DFunLike.congr_fun u.inv_mul ℓ
    rw [hu, mul_apply_eq_comp] at h
    change (↑u⁻¹ : E →L[𝕜] E) (((1 : E →L[𝕜] E) - T) ℓ) = ℓ at h
    rw [hker, map_zero, eq_comm] at h; exact hℓ0 h
  ext κ; simp only [Set.mem_insert_iff]; constructor
  · intro hκ; by_cases hκ1 : κ = 1
    · exact Or.inl hκ1
    · exact Or.inr (mem_spectrum_restrictKerDual_of_ne_one hTℓ hμℓ hμT hκ hκ1)
  · rintro (rfl | hκH)
    · exact h1T
    · exact spectrum_restrictKerDual_subset hTℓ hμℓ hμT hκH

end DirectSumSplitting

/-! ### Part 4: Koliha's Simple-Pole Theorem -/

section KolihaSimplePole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private noncomputable def restrictKerPowerLimit {T : E →L[ℂ] E}
    (hT : T.IsUniformlyPowerConvergentOp) :
    LinearMap.ker T.powerLimit.toLinearMap →L[ℂ] LinearMap.ker T.powerLimit.toLinearMap :=
  (T.comp (LinearMap.ker T.powerLimit.toLinearMap).subtypeL).codRestrict _ fun x ↦ by
    change T.powerLimit (T (x : E)) = 0
    have hPT : T.powerLimit (T (x : E)) = T.powerLimit (x : E) :=
      DFunLike.congr_fun hT.isStronglyPowerConvergentOp.powerLimit_mul (x : E)
    rw [hPT]; exact x.2

private noncomputable def projKerPowerLimit {T : E →L[ℂ] E}
    (hT : T.IsUniformlyPowerConvergentOp) :
    E →L[ℂ] LinearMap.ker T.powerLimit.toLinearMap :=
  ((1 : E →L[ℂ] E) - T.powerLimit).codRestrict _ fun x ↦ by
    change T.powerLimit (x - T.powerLimit x) = 0
    have h : T.powerLimit (T.powerLimit x) = T.powerLimit x :=
      DFunLike.congr_fun hT.isStronglyPowerConvergentOp.powerLimit_mul_self x
    rw [map_sub, h, sub_self]

private lemma coe_restrictKerPowerLimit_pow_apply {T : E →L[ℂ] E}
    (hT : T.IsUniformlyPowerConvergentOp) (n : ℕ) (x : LinearMap.ker T.powerLimit.toLinearMap) :
    (((restrictKerPowerLimit hT ^ n) x : LinearMap.ker T.powerLimit.toLinearMap) : E) =
      (T ^ n) (x : E) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change T (((restrictKerPowerLimit hT ^ n) x : LinearMap.ker T.powerLimit.toLinearMap) : E) =
      T ((T ^ n) (x : E)); rw [ih]

private lemma restrictKerPowerLimit_pow_tendsto_zero {T : E →L[ℂ] E}
    (hT : T.IsUniformlyPowerConvergentOp) :
    Tendsto (fun n : ℕ ↦ restrictKerPowerLimit hT ^ n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hT.tendsto_powerLimit (ε / 2) (half_pos hε))
  refine Filter.eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  have hle : ‖restrictKerPowerLimit hT ^ n‖ ≤ ‖T ^ n - T.powerLimit‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have heq : (((restrictKerPowerLimit hT ^ n) x : LinearMap.ker T.powerLimit.toLinearMap) : E) =
        (T ^ n - T.powerLimit) (x : E) := by
      change (((restrictKerPowerLimit hT ^ n) x : LinearMap.ker T.powerLimit.toLinearMap) : E) =
        (T ^ n) (x : E) - T.powerLimit (x : E)
      rw [show T.powerLimit (x : E) = 0 from x.2, sub_zero, coe_restrictKerPowerLimit_pow_apply]
    calc ‖(restrictKerPowerLimit hT ^ n) x‖ = ‖(T ^ n - T.powerLimit) (x : E)‖ := by rw [← heq]; rfl
      _ ≤ ‖T ^ n - T.powerLimit‖ * ‖x‖ := (T ^ n - T.powerLimit).le_opNorm (x : E)
  have hlt : ‖T ^ n - T.powerLimit‖ < ε / 2 := by simpa [dist_eq_norm] using hK n hn
  linarith

private lemma mul_resolvent_ker_right {T : E →L[ℂ] E} (hT : T.IsUniformlyPowerConvergentOp)
    {z : ℂ} (hz1 : z ≠ 1) {VN : LinearMap.ker T.powerLimit.toLinearMap →L[ℂ]
      LinearMap.ker T.powerLimit.toLinearMap}
    (hUV : ∀ y, (z • (1 : LinearMap.ker T.powerLimit.toLinearMap →L[ℂ]
        LinearMap.ker T.powerLimit.toLinearMap) - restrictKerPowerLimit hT) (VN y) = y) :
    (algebraMap ℂ (E →L[ℂ] E) z - T) *
      ((z - 1)⁻¹ • T.powerLimit +
        (LinearMap.ker T.powerLimit.toLinearMap).subtypeL.comp
          (VN.comp (projKerPowerLimit hT))) = 1 := by
  have hTP := hT.isStronglyPowerConvergentOp.mul_powerLimit
  rw [Algebra.algebraMap_eq_smul_one]; ext x
  have hPx : (z • (1 : E →L[ℂ] E) - T) (T.powerLimit x) = (z - 1) • T.powerLimit x := by
    change z • T.powerLimit x - T (T.powerLimit x) = (z - 1) • T.powerLimit x
    rw [show T (T.powerLimit x) = T.powerLimit x from DFunLike.congr_fun hTP x, sub_smul, one_smul]
  have hNx : (z • (1 : E →L[ℂ] E) - T) (VN (projKerPowerLimit hT x) : E) =
      (projKerPowerLimit hT x : E) := congrArg Subtype.val (hUV (projKerPowerLimit hT x))
  calc ((z • (1 : E →L[ℂ] E) - T) * ((z - 1)⁻¹ • T.powerLimit +
          (LinearMap.ker T.powerLimit.toLinearMap).subtypeL.comp
            (VN.comp (projKerPowerLimit hT)))) x
      = (z • (1 : E →L[ℂ] E) - T)
          ((z - 1)⁻¹ • T.powerLimit x + (VN (projKerPowerLimit hT x) : E)) := by
          rw [mul_apply_eq_comp]; rfl
    _ = (z - 1)⁻¹ • (z • (1 : E →L[ℂ] E) - T) (T.powerLimit x) +
          (z • (1 : E →L[ℂ] E) - T) (VN (projKerPowerLimit hT x) : E) := by rw [map_add, map_smul]
    _ = T.powerLimit x + (x - T.powerLimit x) := by
          rw [hPx, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hz1), one_smul, hNx]; rfl
    _ = x := by abel

private lemma isUnit_sub_smul_of_mem_resolventSet_ker {T : E →L[ℂ] E}
    (hT : T.IsUniformlyPowerConvergentOp) {z : ℂ} (hz1 : z ≠ 1)
    (hzN : z ∈ resolventSet ℂ (restrictKerPowerLimit hT)) : z ∈ resolventSet ℂ T := by
  let P := T.powerLimit; let N := LinearMap.ker P.toLinearMap
  let TN := restrictKerPowerLimit hT; have hS := hT.isStronglyPowerConvergentOp
  obtain ⟨U, hU⟩ := hzN; let VN : N →L[ℂ] N := ↑U⁻¹
  have hUV : ∀ y : N, (z • (1 : N →L[ℂ] N) - TN) (VN y) = y := fun y ↦ by
    have h := DFunLike.congr_fun U.mul_inv y
    rw [hU, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp] at h; exact h
  have hVU : ∀ y : N, VN ((z • (1 : N →L[ℂ] N) - TN) y) = y := fun y ↦ by
    have h := DFunLike.congr_fun U.inv_mul y
    rw [hU, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp] at h; exact h
  let R : E →L[ℂ] E := (z - 1)⁻¹ • P + N.subtypeL.comp (VN.comp (projKerPowerLimit hT))
  have hleft : R * (algebraMap ℂ (E →L[ℂ] E) z - T) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]; ext x
    have hPTx : P (T x) = P x := DFunLike.congr_fun hS.powerLimit_mul x
    have hTPx : T (P x) = P x := DFunLike.congr_fun hS.mul_powerLimit x
    have hP_sub : P ((z • (1 : E →L[ℂ] E) - T) x) = (z - 1) • P x := by
      change P (z • x - T x) = (z - 1) • P x; rw [map_sub, map_smul, hPTx, sub_smul, one_smul]
    have hQN_sub : projKerPowerLimit hT ((z • (1 : E →L[ℂ] E) - T) x) =
        (z • (1 : N →L[ℂ] N) - TN) (projKerPowerLimit hT x) := by
      apply Subtype.ext
      change (z • x - T x) - P (z • x - T x) = z • (x - P x) - T (x - P x)
      rw [map_sub, map_smul, hPTx, map_sub, hTPx]; module
    have hVN_sub : ((VN (projKerPowerLimit hT ((z • (1 : E →L[ℂ] E) - T) x)) : N) : E) =
        x - P x := by rw [hQN_sub, hVU]; rfl
    calc (R * (z • (1 : E →L[ℂ] E) - T)) x = R ((z • (1 : E →L[ℂ] E) - T) x) := by
            rw [mul_apply_eq_comp]
      _ = (z - 1)⁻¹ • P ((z • (1 : E →L[ℂ] E) - T) x) +
            ((VN (projKerPowerLimit hT ((z • (1 : E →L[ℂ] E) - T) x)) : N) : E) := rfl
      _ = P x + (x - P x) := by
            rw [hP_sub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hz1), one_smul, hVN_sub]
      _ = x := by abel
  exact spectrum.mem_resolventSet_of_left_right_inverse (mul_resolvent_ker_right hT hz1 hUV) hleft

private lemma one_mem_spectrum_of_powerLimit_ne_zero {T : E →L[ℂ] E}
    (hT : T.IsUniformlyPowerConvergentOp) (hP0 : T.powerLimit ≠ 0) : (1 : ℂ) ∈ spectrum ℂ T := by
  obtain ⟨x, hx⟩ : ∃ x : E, T.powerLimit x ≠ 0 := by
    by_contra hall; push Not at hall; exact hP0 (ext hall)
  rw [spectrum.mem_iff, map_one]; rintro ⟨u, hu⟩
  have hker : ((1 : E →L[ℂ] E) - T) (T.powerLimit x) = 0 := by
    change T.powerLimit x - T (T.powerLimit x) = 0
    rw [show T (T.powerLimit x) = T.powerLimit x from
      DFunLike.congr_fun hT.isStronglyPowerConvergentOp.mul_powerLimit x, sub_self]
  have h := DFunLike.congr_fun u.inv_mul (T.powerLimit x)
  rw [hu, mul_apply_eq_comp] at h
  change (↑u⁻¹ : E →L[ℂ] E) (((1 : E →L[ℂ] E) - T) (T.powerLimit x)) = T.powerLimit x at h
  rw [hker, map_zero, eq_comm] at h; exact hx h

variable [CompleteSpace E]

private lemma one_notMem_spectrum_restrictKerPowerLimit {T : E →L[ℂ] E}
    (hT : T.IsUniformlyPowerConvergentOp) : (1 : ℂ) ∉ spectrum ℂ (restrictKerPowerLimit hT) := by
  have : CompleteSpace (LinearMap.ker T.powerLimit.toLinearMap) :=
    T.powerLimit.isClosed_ker.completeSpace_coe
  rw [spectrum.mem_iff, not_not, map_one]
  exact isUnit_one_sub_of_tendsto_pow_zero (restrictKerPowerLimit_pow_tendsto_zero hT)

/-- **Koliha's simple-pole theorem (spectral isolation)**: if `T : E →L[ℂ] E` is uniformly power
convergent with nonzero limit `T.powerLimit ≠ 0`, then `1` is an isolated point of
`(T.toLinearMap.toPMap ⊤).spectrum`. -/
theorem IsUniformlyPowerConvergentOp.isIsolatedSpectralPoint_one {T : E →L[ℂ] E}
    (hT : T.IsUniformlyPowerConvergentOp) (hP0 : T.powerLimit ≠ 0) :
    (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint 1 := by
  let TN := restrictKerPowerLimit hT
  have : CompleteSpace (LinearMap.ker T.powerLimit.toLinearMap) :=
    T.powerLimit.isClosed_ker.completeSpace_coe
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (spectrum.isClosed (𝕜 := ℂ) TN).isOpen_compl 1
    (one_notMem_spectrum_restrictKerPowerLimit hT)
  refine LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨r, hr, ?_⟩
  rw [ContinuousLinearMap.spectrum_toPMap_top]; ext z
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hz_ball, hz_spec⟩; by_contra hz1
    exact hz_spec (isUnit_sub_smul_of_mem_resolventSet_ker hT hz1 (not_not.mp (hball hz_ball)))
  · rintro rfl; exact ⟨Metric.mem_ball_self hr, one_mem_spectrum_of_powerLimit_ne_zero hT hP0⟩

/-- **Koliha's simple-pole theorem (Riesz projection equality)**: for uniformly power convergent
`T : E →L[ℂ] E` with `T.powerLimit ≠ 0`, the canonical point Riesz projection at `1` equals
`T.powerLimit`. -/
theorem IsUniformlyPowerConvergentOp.pointRieszProjection_one_eq_powerLimit {T : E →L[ℂ] E}
    (hT : T.IsUniformlyPowerConvergentOp) (hP0 : T.powerLimit ≠ 0) :
    (T.toLinearMap.toPMap ⊤).pointRieszProjection 1 = T.powerLimit := by
  let P := T.powerLimit; let N := LinearMap.ker P.toLinearMap
  let TN := restrictKerPowerLimit hT
  have : CompleteSpace N := P.isClosed_ker.completeSpace_coe
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (spectrum.isClosed (𝕜 := ℂ) TN).isOpen_compl 1
    (one_notMem_spectrum_restrictKerPowerLimit hT)
  have hball_res : ∀ z ∈ Metric.ball (1 : ℂ) r, z ∈ resolventSet ℂ TN :=
    fun z hz ↦ not_not.mp (hball hz)
  have hiso : Metric.ball (1 : ℂ) r ∩ (T.toLinearMap.toPMap ⊤).spectrum = {1} := by
    rw [ContinuousLinearMap.spectrum_toPMap_top]; ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨hz_ball, hz_spec⟩; by_contra hz1
      exact hz_spec (isUnit_sub_smul_of_mem_resolventSet_ker hT hz1 (hball_res z hz_ball))
    · rintro rfl; exact ⟨Metric.mem_ball_self hr, one_mem_spectrum_of_powerLimit_ne_zero hT hP0⟩
  set ρ := r / 2; have hρ0 : 0 < ρ := half_pos hr; have hρr : ρ < r := half_lt_self hr
  let Γ := circleCycle 1 ρ
  rw [LinearPMap.pointRieszProjection_eq_circleCycle hiso hρ0 hρr,
    LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]
  have htr_sub : Cycle.trace Γ ⊆ Metric.ball (1 : ℂ) r \ {1} := by
    rw [Cycle.trace_circleCycle, abs_of_pos hρ0]; intro z hz
    have hdist : dist z 1 = ρ := Metric.mem_sphere.mp hz
    refine ⟨Metric.mem_ball.mpr (hdist.trans_lt hρr), fun h ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp h, dist_self] at hdist; linarith
  let Φ : (N →L[ℂ] N) →L[ℂ] (E →L[ℂ] E) :=
    (ContinuousLinearMap.compL ℂ E N E N.subtypeL).comp
      ((ContinuousLinearMap.compL ℂ E N N).flip (projKerPowerLimit hT))
  let H : ℂ → E →L[ℂ] E := fun z ↦ Φ ((TN.toLinearMap.toPMap ⊤).resolvent z)
  have hres_eq : ∀ z ∈ Metric.ball (1 : ℂ) r \ {1},
      (T.toLinearMap.toPMap ⊤).resolvent z = (z - 1)⁻¹ • P + H z := by
    intro z hz
    have hz_resN : z ∈ resolventSet ℂ TN := hball_res z hz.1
    have hz_res : z ∈ resolventSet ℂ T := isUnit_sub_smul_of_mem_resolventSet_ker hT hz.2 hz_resN
    rw [ContinuousLinearMap.resolvent_toPMap_top T hz_res,
      show H z = Φ (resolvent TN z) from by
        dsimp only [H]; rw [ContinuousLinearMap.resolvent_toPMap_top TN hz_resN]]
    obtain ⟨U, hU⟩ := hz_resN
    have hUV : ∀ y : N, (z • (1 : N →L[ℂ] N) - TN) (resolvent TN z y) = y := fun y ↦ by
      rw [resolvent, ← hU, Ring.inverse_unit]
      have h := DFunLike.congr_fun U.mul_inv y
      rw [hU, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp] at h; exact h
    have hmul : (algebraMap ℂ (E →L[ℂ] E) z - T) * ((z - 1)⁻¹ • P + Φ (resolvent TN z)) = 1 :=
      mul_resolvent_ker_right hT hz.2 hUV
    obtain ⟨u, hu⟩ := hz_res
    rw [resolvent, ← hu, Ring.inverse_unit]; rw [← hu] at hmul
    simpa [← mul_assoc, u.inv_mul] using (congrArg (fun A ↦ (↑u⁻¹ : E →L[ℂ] E) * A) hmul).symm
  have hcongr : Cycle.integral (fun s ↦ (1 : ℂ) • (T.toLinearMap.toPMap ⊤).resolvent s) Γ =
      Cycle.integral (fun s ↦ (s - 1)⁻¹ • P + H s) Γ :=
    Cycle.integral_congr fun s hs ↦ by rw [one_smul, hres_eq s (htr_sub hs)]
  have hH_diff : DifferentiableOn ℂ H (Metric.ball (1 : ℂ) r) := by
    intro z hz
    have hz_resN : z ∈ (TN.toLinearMap.toPMap ⊤).resolventSet := by
      by_contra hnot
      have hspec : z ∈ (TN.toLinearMap.toPMap ⊤).spectrum :=
        (LinearPMap.mem_spectrum_iff _ _).mpr hnot
      rw [ContinuousLinearMap.spectrum_toPMap_top] at hspec; exact hball hz hspec
    exact (Φ.differentiableAt.comp z
      ((TN.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent z hz_resN).differentiableAt)
        |>.differentiableWithinAt
  have hH_zero : Cycle.integral H Γ = 0 :=
    Cycle.homologyCauchyTheorem Metric.isOpen_ball
      (Cycle.isIn_iff.mpr fun s hs ↦ (htr_sub hs).1) hH_diff
      (Cycle.isNullHomologous_iff.mpr fun z hz ↦
        Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le
          (hρr.trans_le (not_lt.mp fun h ↦ hz (Metric.mem_ball.mpr h))))
  have hI_P : Cycle.integral (fun s ↦ (s - 1)⁻¹ • P) Γ = (2 * (Real.pi : ℂ) * Complex.I) • P := by
    rw [Cycle.integral_smul_const, Cycle.integral_circleCycle,
      circleIntegral.integral_sub_center_inv 1 hρ0.ne']
  have hP_cont : ContinuousOn (fun s ↦ (s - 1)⁻¹ • P) (Cycle.trace Γ) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs ↦
      sub_ne_zero.mpr (htr_sub hs).2).smul continuousOn_const
  rw [hcongr, Cycle.integral_add hP_cont (hH_diff.continuousOn.mono fun s hs ↦ (htr_sub hs).1),
    hH_zero, add_zero, hI_P, smul_smul,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]

/-- **Koliha's simple-pole theorem**: if `T : E →L[ℂ] E` is uniformly power convergent with nonzero
limit `T.powerLimit ≠ 0`, then `1` is a simple spectral pole of `T.toLinearMap.toPMap ⊤` with
canonical point Riesz projection `T.powerLimit`. -/
theorem IsUniformlyPowerConvergentOp.isSimpleSpectralPole_one {T : E →L[ℂ] E}
    (hT : T.IsUniformlyPowerConvergentOp) (hP0 : T.powerLimit ≠ 0) :
    (T.toLinearMap.toPMap ⊤).IsSimpleSpectralPole 1 := by
  refine LinearPMap.isSimpleSpectralPole_iff.mpr ⟨hT.isIsolatedSpectralPoint_one hP0, fun x ↦ ?_⟩
  rw [hT.pointRieszProjection_one_eq_powerLimit hP0]
  have hTPx : T (T.powerLimit x) = (1 : ℂ) • T.powerLimit x := by
    rw [one_smul]; exact DFunLike.congr_fun hT.isStronglyPowerConvergentOp.mul_powerLimit x
  change (T.powerLimit x, (1 : ℂ) • T.powerLimit x) ∈ (T.toLinearMap.toPMap ⊤).graph
  rw [← hTPx]; exact (T.toLinearMap.toPMap ⊤).mem_graph ⟨T.powerLimit x, Submodule.mem_top⟩

end KolihaSimplePole

/-! ### Part 5: Concrete Witnesses and Sharpness Counterexamples on `Fin 2 → ℂ` -/

section Witnesses

/-- First-coordinate projection `(z₀, z₁) ↦ (z₀, 0)` on `Fin 2 → ℂ`. -/
noncomputable def coordProj0FinTwo : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![v 0, 0]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }

/-- Definitional unfolding of `ContinuousLinearMap.coordProj0FinTwo`. -/
theorem coordProj0FinTwo_def :
    coordProj0FinTwo = LinearMap.toContinuousLinearMap
      { toFun := fun v : Fin 2 → ℂ ↦ ![v 0, 0]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp } := by rfl

@[simp, grind =]
theorem coordProj0FinTwo_apply_zero (v : Fin 2 → ℂ) : coordProj0FinTwo v 0 = v 0 := by rfl

@[simp, grind =]
theorem coordProj0FinTwo_apply_one (v : Fin 2 → ℂ) : coordProj0FinTwo v 1 = 0 := by rfl

/-- Positive witness for `IsUniformlyPowerConvergentOp`, `IsSimpleSpectralPole 1`, and direct-sum
splitting: `coordProj0FinTwo` on `Fin 2 → ℂ` satisfies all hypotheses and conclusions of Koliha's
theorem and hyperplane spectral splitting, with `spectrum ℂ coordProj0FinTwo = {0, 1}`. -/
theorem coordProj0_fin_two_complex_witness :
    coordProj0FinTwo.IsUniformlyPowerConvergentOp ∧
      coordProj0FinTwo.powerLimit = coordProj0FinTwo ∧
      coordProj0FinTwo.powerLimit ≠ 0 ∧
      (coordProj0FinTwo.toLinearMap.toPMap ⊤).IsSimpleSpectralPole 1 ∧
      (coordProj0FinTwo.toLinearMap.toPMap ⊤).pointRieszProjection 1 = coordProj0FinTwo ∧
      spectrum ℂ coordProj0FinTwo = {0, 1} := by
  let T := coordProj0FinTwo
  have hT2 : T * T = T := by ext v i; rw [mul_apply_eq_comp]; fin_cases i <;> simp [T]
  have hTpow : ∀ n : ℕ, 1 ≤ n → T ^ n = T := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ih (by omega), hT2]
  have hconv : Tendsto (fun n : ℕ ↦ T ^ n) atTop (𝓝 T) :=
    tendsto_const_nhds.congr' <| Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (hTpow n hn).symm⟩
  have hUPC : T.IsUniformlyPowerConvergentOp := isUniformlyPowerConvergentOp_iff.mpr ⟨T, hconv⟩
  have hP_eq : T.powerLimit = T := powerLimit_eq_of_tendsto fun x ↦
    (apply ℂ (Fin 2 → ℂ) x).continuous.tendsto T |>.comp hconv
  have hP0 : T.powerLimit ≠ 0 := fun h0 ↦ by
    have h := DFunLike.congr_fun h0 (![1, 0] : Fin 2 → ℂ); rw [hP_eq] at h
    exact one_ne_zero (congrFun h 0)
  let ℓ : Fin 2 → ℂ := ![1, 0]
  have hTℓ : T ℓ = ℓ := by ext i; fin_cases i <;> simp [T, ℓ]
  let μ : StrongDual ℂ (Fin 2 → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hμℓ : μ ℓ = 1 := by simp [μ, ℓ]
  have hμT : ∀ x, μ (T x) = μ x := fun x ↦ by simp [μ, T]
  have hPx : ∀ x, T.powerLimit x = μ x • ℓ := fun x ↦ by
    rw [hP_eq]; ext i; fin_cases i <;> simp [T, μ, ℓ]
  obtain ⟨hspec_eq, _⟩ := spectrum_eq_insert_one_restrictKerDual hUPC hTℓ hμℓ hμT hPx
  have hTH0 : T.restrictKerDual μ hμT = 0 := by
    ext x i; have hx0 : (x : Fin 2 → ℂ) 0 = 0 := x.2
    change (T (x : Fin 2 → ℂ)) i = 0; fin_cases i <;> simp [T, hx0]
  have hspecH : spectrum ℂ (T.restrictKerDual μ hμT) = {0} := by
    rw [hTH0]; ext z
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, sub_zero, Set.mem_singleton_iff]
    constructor
    · intro hnot; by_contra hne
      have hmul : (z • (1 : LinearMap.ker μ.toLinearMap →L[ℂ] LinearMap.ker μ.toLinearMap)) *
          (z⁻¹ • 1) = 1 := by rw [smul_mul_smul_comm, mul_inv_cancel₀ hne, one_smul, mul_one]
      have hmul' : (z⁻¹ • (1 : LinearMap.ker μ.toLinearMap →L[ℂ] LinearMap.ker μ.toLinearMap)) *
          (z • 1) = 1 := by rw [smul_mul_smul_comm, inv_mul_cancel₀ hne, one_smul, mul_one]
      exact hnot ⟨⟨z • 1, z⁻¹ • 1, hmul, hmul'⟩, rfl⟩
    · rintro rfl ⟨u, hu0⟩; rw [zero_smul] at hu0
      have h1 := DFunLike.congr_fun u.inv_mul ⟨![0, 1], rfl⟩
      rw [hu0, mul_apply_eq_comp] at h1
      change (↑u⁻¹ : LinearMap.ker μ.toLinearMap →L[ℂ] LinearMap.ker μ.toLinearMap) 0 =
        ⟨![0, 1], rfl⟩ at h1
      rw [map_zero] at h1; exact one_ne_zero (congrFun (congrArg Subtype.val h1.symm) 1)
  refine ⟨hUPC, hP_eq, hP0, hUPC.isSimpleSpectralPole_one hP0,
    by rw [hUPC.pointRieszProjection_one_eq_powerLimit hP0, hP_eq], ?_⟩
  rw [hspec_eq, hspecH, Set.pair_comm]

/-- Sharpness witness separating `IsUniformlyErgodicOp` from `IsStronglyPowerConvergentOp`:
`-1` on `Fin 2 → ℂ` is uniformly ergodic (`operatorCesaroMean` averages to `0`) yet not strongly or
uniformly power convergent. -/
theorem neg_one_fin_two_complex_witness :
    (-1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)).IsUniformlyErgodicOp ∧
      (-1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)).ergodicProjection = 0 ∧
      ¬ (-1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)).IsStronglyPowerConvergentOp := by
  let T : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := -1
  have hpow : ∀ n : ℕ, T ^ n = ((-1 : ℂ) ^ n) • (1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, show T = -1 from rfl, smul_mul_assoc, mul_neg, mul_one, smul_neg,
        pow_succ, mul_neg, mul_one, neg_smul]
  have hUE_tendsto : Tendsto (fun n : ℕ ↦ T.operatorCesaroMean n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hsum_norm : ‖∑ i ∈ Finset.range n, ((-1 : ℂ) ^ i)‖ ≤ 1 := by
      have hgeom : (∑ i ∈ Finset.range n, (-1 : ℂ) ^ i) * (-2 : ℂ) = (-1 : ℂ) ^ n - 1 := by
        simpa [show (-1 : ℂ) - 1 = -2 by norm_num] using geom_sum_mul (-1 : ℂ) n
      have hnorm_eq : ‖∑ i ∈ Finset.range n, (-1 : ℂ) ^ i‖ * 2 = ‖(-1 : ℂ) ^ n - 1‖ := by
        have h := congrArg norm hgeom; rwa [norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num] at h
      have htri : ‖(-1 : ℂ) ^ n - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by norm_num)
      linarith
    have hces_eq : T.operatorCesaroMean n =
        (((n : ℂ)⁻¹ * ∑ i ∈ Finset.range n, (-1 : ℂ) ^ i) •
          (1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))) := by
      rw [operatorCesaroMean_def, show ∑ i ∈ Finset.range n, T ^ i =
        (∑ i ∈ Finset.range n, (-1 : ℂ) ^ i) • (1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) from by
          simp_rw [hpow, ← Finset.sum_smul], smul_smul]
    rw [dist_zero_right, hces_eq, norm_smul, norm_mul, norm_inv, Complex.norm_natCast]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hbound : (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n, (-1 : ℂ) ^ i‖ *
        ‖(1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))‖ ≤ (n : ℝ)⁻¹ :=
      (mul_le_of_le_one_right (by positivity) norm_id_le).trans
        (mul_le_of_le_one_right (inv_nonneg.mpr hn_pos.le) hsum_norm)
    have hlt : (n : ℝ)⁻¹ < ε := by
      have hN_lt : 2 / ε < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hnN)
      rw [div_lt_iff₀ hε] at hN_lt; rw [← one_div, div_lt_iff₀ hn_pos]; linarith
    exact hbound.trans_lt hlt
  refine ⟨isUniformlyErgodicOp_iff.mpr ⟨0, hUE_tendsto⟩, ?_, fun hSPC ↦ ?_⟩
  · exact ergodicProjection_eq_of_tendsto fun x ↦
      (apply ℂ (Fin 2 → ℂ) x).continuous.tendsto (0 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))
        |>.comp hUE_tendsto
  · obtain ⟨P, hP⟩ := isStronglyPowerConvergentOp_iff.mp hSPC
    have h1 := (hP (![1, 0] : Fin 2 → ℂ)).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩ : Tendsto (2 * ·) atTop atTop)
    have h2 := (hP (![1, 0] : Fin 2 → ℂ)).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩ :
        Tendsto (fun n ↦ 2 * n + 1) atTop atTop)
    have hev : ∀ n : ℕ, (T ^ (2 * n)) (![1, 0] : Fin 2 → ℂ) = ![1, 0] := fun n ↦ by
      rw [hpow, pow_mul]; change ((-1 : ℂ) ^ 2) ^ n • (![1, 0] : Fin 2 → ℂ) = ![1, 0]; norm_num
    have hod : ∀ n : ℕ, (T ^ (2 * n + 1)) (![1, 0] : Fin 2 → ℂ) = -![1, 0] := fun n ↦ by
      rw [hpow, pow_succ, pow_mul]
      change (((-1 : ℂ) ^ 2) ^ n * (-1)) • (![1, 0] : Fin 2 → ℂ) = -![1, 0]; norm_num
    have h0 := congrFun ((tendsto_nhds_unique tendsto_const_nhds (h1.congr hev)).trans
      (tendsto_nhds_unique tendsto_const_nhds (h2.congr hod)).symm) 0
    simp at h0; norm_num at h0

/-- Negative witness: `(2 : ℂ) • 1` on `Fin 2 → ℂ` fails `IsMeanErgodicOp`. -/
theorem two_smul_one_fin_two_complex_witness :
    ¬ ((2 : ℂ) • (1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))).IsMeanErgodicOp := by
  intro hME; obtain ⟨P, hP⟩ := isMeanErgodicOp_iff.mp hME
  have hlim := (hP (![1, 0] : Fin 2 → ℂ)).norm
  have hnorm_ge : ∀ n : ℕ, 1 ≤ n → ((2 : ℝ) ^ n - 1) / n ≤
      ‖((2 : ℂ) • (1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))).operatorCesaroMean n ![1, 0]‖ := by
    intro n _
    have hpow : ∀ i : ℕ, (((2 : ℂ) • (1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))) ^ i) ![1, 0] =
        ((2 : ℂ) ^ i) • (![1, 0] : Fin 2 → ℂ) := fun i ↦ by rw [smul_pow, one_pow]; rfl
    rw [operatorCesaroMean_apply]; simp_rw [hpow, ← Finset.sum_smul, smul_smul]
    have hnorm1 : ‖(![1, 0] : Fin 2 → ℂ)‖ = 1 :=
      le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp)
        (by simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℂ) 0)
    rw [norm_smul, hnorm1, mul_one, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_eq : ∑ i ∈ Finset.range n, (2 : ℂ) ^ i = (2 : ℂ) ^ n - 1 := by
      have h := geom_sum_mul (2 : ℂ) n; rwa [show (2 : ℂ) - 1 = 1 by norm_num, mul_one] at h
    have hsum_real : ‖∑ i ∈ Finset.range n, (2 : ℂ) ^ i‖ = (2 : ℝ) ^ n - 1 := by
      rw [hsum_eq, show (2 : ℂ) ^ n - 1 = (((2 : ℝ) ^ n - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))]
    rw [hsum_real, div_eq_inv_mul]
  have h2pow : ∀ n : ℕ, (n + 5 : ℕ) ^ 2 + 1 ≤ 2 ^ (n + 5) := fun n ↦ by
    induction n with
    | zero => decide
    | succ k ih =>
      have hk1 : 2 * (k + 5) + 1 ≤ (k + 5) ^ 2 + 1 := by nlinarith
      calc (k + 1 + 5) ^ 2 + 1 = ((k + 5) ^ 2 + 1) + (2 * (k + 5) + 1) := by ring
        _ ≤ 2 ^ (k + 5) + 2 ^ (k + 5) := add_le_add ih (hk1.trans ih)
        _ = 2 ^ (k + 1 + 5) := by rw [show k + 1 + 5 = (k + 5) + 1 by omega, pow_succ]; ring
  have hge_pow : ∀ n : ℕ, (n : ℝ) ≤ ((2 : ℝ) ^ (n + 5) - 1) / (n + 5 : ℕ) := fun n ↦ by
    have h2r : ((n + 5 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n + 5) - 1 := by
      have h := (Nat.cast_le (α := ℝ)).mpr (h2pow n); push_cast at h ⊢; linarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n + 5 : ℕ))]
    have : (n : ℝ) ≤ (n + 5 : ℕ) := by push_cast; linarith
    nlinarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim 1 zero_lt_one)
  obtain ⟨M, hM⟩ := exists_nat_gt (‖P ![1, 0]‖ + 2)
  let k := max N M
  have hkM : (M : ℝ) ≤ k := Nat.cast_le.mpr (le_max_right N M)
  have hdist := hN (k + 5) ((le_max_left N M).trans (by omega))
  rw [Real.dist_eq, abs_lt] at hdist
  have h1 : (k : ℝ) ≤ ‖((2 : ℂ) • (1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))).operatorCesaroMean (k + 5)
      ![1, 0]‖ := (hge_pow k).trans (hnorm_ge (k + 5) (by omega))
  linarith

end Witnesses

end ContinuousLinearMap

end
