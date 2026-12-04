module

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Mathlib.InformationTheory.Hamming

/-!
# Expected Hitting Times for the Simple Random Walk on the Hypercube

This module defines the simple random walk kernel `ProbabilityTheory.hypercubeWalk m` on the
`m`-dimensional binary hypercube `Fin m → Bool` (flipping one uniformly chosen coordinate per step)
and determines the exact expected hitting time `𝔼_x[H_⊥]` of the all-`false` vertex `⊥` from every
vertex `x : Fin m → Bool` (Levin–Peres–Wilmer, *Markov Chains and Mixing Times*; Palacios).

By coordinate symmetry, the expected hitting time depends only on the Hamming weight
`k = hammingDist x ⊥` and equals the unique solution `hypercubeHittingProfile m k` of the
birth-and-death boundary-value problem
`h(0) = 0`, `h(k) = 1 + (k / m) h(k - 1) + ((m - k) / m) h(k + 1)` (`1 ≤ k ≤ m`),
given explicitly by
`h(k) = ∑ j ∈ range k, (choose (m - 1) j)⁻¹ * ∑ i ∈ Icc (j + 1) m, choose m i`.

In particular, the minimum nonzero expected hitting time (attained at Hamming weight `1`) is
`2 ^ m - 1`, the maximum (attained at the antipodal vertex `⊤` of Hamming weight `m`) is
`hypercubeHittingProfile m m`, and uniformly over all nonzero starting vertices `x ≠ ⊥` the
normalized hitting time `𝔼_x[H_⊥] / 2 ^ m` converges to `1` as `m → ∞` (in particular, both
`min_{x ≠ ⊥} 𝔼_x[H_⊥] / 2 ^ m → 1` and `max_{x ≠ ⊥} 𝔼_x[H_⊥] / 2 ^ m → 1`).

## Main declarations

* `ProbabilityTheory.hypercubeWalk`: simple random walk Markov kernel on `Fin m → Bool`, with
  `hypercubeWalk_def`, `hypercubeWalk_apply`, `hypercubeWalk_zero`, `hypercubeWalk_apply_of_pos`,
  `instIsMarkovKernelHypercubeWalk`, `lintegral_hypercubeWalk`, and
  `hypercubeWalk_pow_apply_bot_pos`.
* `ProbabilityTheory.hypercubeHittingStep`, `ProbabilityTheory.hypercubeHittingProfile`: explicit
  binomial first-difference step and cumulative expected hitting time profile at Hamming weight `k`,
  with `hypercubeHittingProfile_zero`, `hypercubeHittingProfile_one`,
  `hypercubeHittingProfile_nonneg`, `hypercubeHittingProfile_strictMonoOn`,
  `hypercubeHittingProfile_recurrence`, and `eq_hypercubeHittingProfile_of_recurrence`.
* `ProbabilityTheory.hypercubeWalk_meanHittingTime_eq_ofReal`,
  `ProbabilityTheory.toReal_hypercubeWalk_meanHittingTime`,
  `ProbabilityTheory.toReal_hypercubeWalk_meanHittingTime_eq_two_pow_sub_one`: exact evaluation of
  `(hypercubeWalk m).meanHittingTime x ⊥` via `Kernel.eq_meanSetHittingTime_of_finite`.
* `ProbabilityTheory.tendsto_hypercubeHittingProfile_one_div_two_pow`,
  `ProbabilityTheory.tendsto_hypercubeHittingProfile_top_div_two_pow`,
  `ProbabilityTheory.tendsto_toReal_hypercubeWalk_meanHittingTime_div_two_pow`,
  `ProbabilityTheory.sInf_toReal_hypercubeWalk_meanHittingTime_nonzero`,
  `ProbabilityTheory.sSup_toReal_hypercubeWalk_meanHittingTime_nonzero`,
  `ProbabilityTheory.tendsto_sInf_hypercubeWalk_meanHittingTime_div_two_pow`,
  `ProbabilityTheory.tendsto_sSup_hypercubeWalk_meanHittingTime_div_two_pow`: universal `2 ^ m`
  asymptotic scaling for minimum, maximum, and arbitrary nonzero starting vertices.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Simple random walk kernel on the hypercube `Fin m → Bool` -/

section HypercubeWalk

/-- The **simple random walk Markov kernel** on the `m`-dimensional hypercube `Fin m → Bool`:
for `m ≥ 1`, from `x` it picks a coordinate `i : Fin m` uniformly at random and flips bit `i`;
for `m = 0`, it stays at the unique vertex via `Measure.dirac x`. -/
noncomputable def hypercubeWalk (m : ℕ) : Kernel (Fin m → Bool) (Fin m → Bool) :=
  Kernel.ofFunOfCountable fun x ↦
    if m = 0 then Measure.dirac x
    else ∑ i : Fin m, (m : ℝ≥0∞)⁻¹ • Measure.dirac (Function.update x i (!x i))

/-- Definitional expansion of `ProbabilityTheory.hypercubeWalk`. -/
theorem hypercubeWalk_def (m : ℕ) :
    hypercubeWalk m = Kernel.ofFunOfCountable fun x ↦
      if m = 0 then Measure.dirac x
      else ∑ i : Fin m, (m : ℝ≥0∞)⁻¹ • Measure.dirac (Function.update x i (!x i)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.hypercubeWalk`. -/
theorem hypercubeWalk_apply (m : ℕ) (x : Fin m → Bool) :
    hypercubeWalk m x =
      if m = 0 then Measure.dirac x
      else ∑ i : Fin m, (m : ℝ≥0∞)⁻¹ • Measure.dirac (Function.update x i (!x i)) := rfl

/-- For `m = 0`, `hypercubeWalk 0` is the identity (Dirac) kernel. -/
@[simp, grind =]
theorem hypercubeWalk_zero (x : Fin 0 → Bool) : hypercubeWalk 0 x = Measure.dirac x := by
  rw [hypercubeWalk_apply]
  simp

/-- For `m ≥ 1`, `hypercubeWalk m x` is the uniform average of Dirac masses over single-bit flips
of `x`. -/
@[simp, grind =]
theorem hypercubeWalk_apply_of_pos {m : ℕ} (hm : 1 ≤ m) (x : Fin m → Bool) :
    hypercubeWalk m x =
      ∑ i : Fin m, (m : ℝ≥0∞)⁻¹ • Measure.dirac (Function.update x i (!x i)) := by
  rw [hypercubeWalk_apply]
  have hne : m ≠ 0 := by omega
  simp [hne]

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma lintegral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

/-- `hypercubeWalk m` is a Markov kernel for every dimension `m : ℕ`. -/
instance instIsMarkovKernelHypercubeWalk (m : ℕ) : IsMarkovKernel (hypercubeWalk m) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  by_cases hm : m = 0
  · subst hm; simp
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    rw [hypercubeWalk_apply_of_pos hm1, finset_sum_measure_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm) (ENNReal.natCast_ne_top m)

/-- Lebesgue integral against one step of `hypercubeWalk m` for `m ≥ 1`. -/
theorem lintegral_hypercubeWalk {m : ℕ} (hm : 1 ≤ m) (x : Fin m → Bool)
    (f : (Fin m → Bool) → ℝ≥0∞) :
    ∫⁻ y, f y ∂(hypercubeWalk m x) =
      (m : ℝ≥0∞)⁻¹ * ∑ i : Fin m, f (Function.update x i (!x i)) := by
  rw [hypercubeWalk_apply_of_pos hm, lintegral_finset_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul]
  rw [Finset.mul_sum]

private lemma hammingDist_update_flip_bot {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    hammingDist (Function.update x i (!x i)) ⊥ =
      if x i = true then hammingDist x ⊥ - 1 else hammingDist x ⊥ + 1 := by
  have hcard : ∀ y : Fin m → Bool,
      hammingDist y ⊥ = (Finset.univ.filter fun j : Fin m ↦ y j = true).card := fun y ↦ by
    simp only [hammingDist, Pi.bot_apply]
    congr 1
    ext j
    cases y j <;> simp
  rw [hcard, hcard]
  set S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ x j = true
  set S' : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ Function.update x i (!x i) j = true
  by_cases hxi : x i = true
  · have hmem : i ∈ S := by simp [S, hxi]
    have hEq : S' = S.erase i := by
      ext j
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hji : j = i
      · subst hji; simp [hxi]
      · simp [hji]
    rw [hEq, Finset.card_erase_of_mem hmem]
    simp [hxi]
  · have hxf : x i = false := Bool.eq_false_iff.mpr hxi
    have hnot : i ∉ S := by simp [S, hxf]
    have hEq : S' = insert i S := by
      ext j
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji; simp [hxf]
      · simp [hji]
    rw [hEq, Finset.card_insert_of_notMem hnot]
    simp [hxf]

/-- From any vertex `x : Fin m → Bool`, the simple random walk reaches `⊥` in `hammingDist x ⊥`
steps with strictly positive probability. -/
theorem hypercubeWalk_pow_apply_bot_pos {m : ℕ} (hm : 1 ≤ m) (x : Fin m → Bool) :
    0 < (hypercubeWalk m ^ hammingDist x ⊥) x {⊥} := by
  suffices h : ∀ k : ℕ, ∀ x : Fin m → Bool, hammingDist x ⊥ = k →
      0 < (hypercubeWalk m ^ k) x {⊥} from h (hammingDist x ⊥) x rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    have hxbot : x = ⊥ := hammingDist_eq_zero.mp hx
    subst hxbot
    simp [Kernel.one_def, Kernel.id_apply]
  | succ k ih =>
    intro x hx
    have hne : x ≠ ⊥ := fun h ↦ by simp [h] at hx
    have hex : ∃ i : Fin m, x i = true := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      exact Bool.eq_false_iff.mpr (hall i)
    obtain ⟨i, hi⟩ := hex
    set y : Fin m → Bool := Function.update x i (!x i)
    have hy : hammingDist y ⊥ = k := by
      rw [hammingDist_update_flip_bot, hi, hx]
      simp
    have hstep : 0 < hypercubeWalk m x {y} := by
      rw [hypercubeWalk_apply_of_pos hm, finset_sum_measure_apply]
      have hsingle : ((m : ℝ≥0∞)⁻¹ • Measure.dirac y) {y} ≤
          ∑ j : Fin m, ((m : ℝ≥0∞)⁻¹ • Measure.dirac (Function.update x j (!x j))) {y} :=
        Finset.single_le_sum (f := fun j : Fin m ↦
          ((m : ℝ≥0∞)⁻¹ • Measure.dirac (Function.update x j (!x j))) {y})
          (fun _ _ ↦ zero_le) (Finset.mem_univ i)
      refine lt_of_lt_of_le ?_ hsingle
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y),
        Set.indicator_of_mem (Set.mem_singleton y), Pi.one_apply, mul_one]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top m)
    have hpow_le : (hypercubeWalk m ^ 1) x {y} * (hypercubeWalk m ^ k) y {⊥} ≤
        (hypercubeWalk m ^ (1 + k)) x {⊥} :=
      Kernel.pow_apply_singleton_mul_le_pow_add_apply (hypercubeWalk m) 1 k x y
    rw [pow_one, Nat.add_comm 1 k] at hpow_le
    exact lt_of_lt_of_le (ENNReal.mul_pos hstep.ne' (ih y hy).ne') hpow_le

end HypercubeWalk

/-! ### 2. Exact birth-and-death hitting-time profile and uniqueness -/

section ExactProfile

/-- The `j`-th forward difference step
`Δ_m(j) = (choose (m - 1) j)⁻¹ * ∑ i ∈ Icc (j + 1) m, choose m i`
in the expected hitting time of `⊥` on the `m`-dimensional hypercube. -/
noncomputable def hypercubeHittingStep (m j : ℕ) : ℝ :=
  ((Nat.choose (m - 1) j : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (j + 1) m, (Nat.choose m i : ℝ)

/-- Definitional expansion of `ProbabilityTheory.hypercubeHittingStep`. -/
theorem hypercubeHittingStep_def (m j : ℕ) :
    hypercubeHittingStep m j =
      ((Nat.choose (m - 1) j : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (j + 1) m, (Nat.choose m i : ℝ) := rfl

/-- The exact expected hitting time of `⊥` from any vertex of Hamming weight `k` on the
`m`-dimensional hypercube: `hypercubeHittingProfile m k = ∑ j ∈ range k, hypercubeHittingStep m j`.
-/
noncomputable def hypercubeHittingProfile (m k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, hypercubeHittingStep m j

/-- Definitional expansion of `ProbabilityTheory.hypercubeHittingProfile`. -/
theorem hypercubeHittingProfile_def (m k : ℕ) :
    hypercubeHittingProfile m k = ∑ j ∈ Finset.range k, hypercubeHittingStep m j := rfl

/-- The hitting-time profile vanishes at Hamming weight `0`. -/
@[simp, grind =]
theorem hypercubeHittingProfile_zero (m : ℕ) : hypercubeHittingProfile m 0 = 0 := by
  simp [hypercubeHittingProfile_def]

/-- Each forward step `hypercubeHittingStep m j` is nonnegative. -/
theorem hypercubeHittingStep_nonneg (m j : ℕ) : 0 ≤ hypercubeHittingStep m j := by
  unfold hypercubeHittingStep
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- For `j < m`, the forward step `hypercubeHittingStep m j` is strictly positive. -/
theorem hypercubeHittingStep_pos {m j : ℕ} (hj : j < m) : 0 < hypercubeHittingStep m j := by
  unfold hypercubeHittingStep
  have hch_pos : (0 : ℝ) < (Nat.choose (m - 1) j : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : j ≤ m - 1)
  have hsum_pos : (0 : ℝ) < ∑ i ∈ Finset.Icc (j + 1) m, (Nat.choose m i : ℝ) := by
    have hm_mem : m ∈ Finset.Icc (j + 1) m := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hle : (Nat.choose m m : ℝ) ≤ ∑ i ∈ Finset.Icc (j + 1) m, (Nat.choose m i : ℝ) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hm_mem
    have h1 : (0 : ℝ) < (Nat.choose m m : ℝ) := by simp
    exact lt_of_lt_of_le h1 hle
  exact mul_pos (inv_pos.mpr hch_pos) hsum_pos

/-- The hitting-time profile is nonnegative everywhere. -/
theorem hypercubeHittingProfile_nonneg (m k : ℕ) : 0 ≤ hypercubeHittingProfile m k :=
  Finset.sum_nonneg fun _ _ ↦ hypercubeHittingStep_nonneg m _

/-- Step-up identity `h(k + 1) = h(k) + Δ(k)`. -/
theorem hypercubeHittingProfile_succ (m k : ℕ) :
    hypercubeHittingProfile m (k + 1) = hypercubeHittingProfile m k + hypercubeHittingStep m k :=
  Finset.sum_range_succ _ k

/-- The hitting-time profile is strictly increasing on `{0, 1, …, m}`. -/
theorem hypercubeHittingProfile_strictMonoOn (m : ℕ) :
    StrictMonoOn (hypercubeHittingProfile m) (Set.Iic m) := by
  intro a _ b hb hab
  have hdiff : hypercubeHittingProfile m b - hypercubeHittingProfile m a =
      ∑ j ∈ Finset.Ico a b, hypercubeHittingStep m j := by
    unfold hypercubeHittingProfile
    rw [← Finset.sum_range_add_sum_Ico _ hab.le]
    ring
  have ha_mem : a ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨le_rfl, hab⟩
  have hpos : 0 < ∑ j ∈ Finset.Ico a b, hypercubeHittingStep m j :=
    lt_of_lt_of_le (hypercubeHittingStep_pos (lt_of_lt_of_le hab hb))
      (Finset.single_le_sum (f := hypercubeHittingStep m)
        (fun _ _ ↦ hypercubeHittingStep_nonneg m _) ha_mem)
  linarith

/-- The hitting-time profile at Hamming weight `1` is `2 ^ m - 1`. -/
@[simp, grind =]
theorem hypercubeHittingProfile_one (m : ℕ) :
    hypercubeHittingProfile m 1 = (2 : ℝ) ^ m - 1 := by
  rw [hypercubeHittingProfile_def, Finset.range_one, Finset.sum_singleton,
    hypercubeHittingStep_def]
  simp only [Nat.choose_zero_right, Nat.cast_one, inv_one, one_mul, zero_add]
  have htot : ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) = (2 : ℝ) ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  have hsplit : ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) =
      (Nat.choose m 0 : ℝ) + ∑ i ∈ Finset.Icc 1 m, (Nat.choose m i : ℝ) := by
    have hIcc : Finset.Icc 1 m = (Finset.range (m + 1)).erase 0 := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
    rw [hIcc, Finset.add_sum_erase (Finset.range (m + 1)) (fun i ↦ (Nat.choose m i : ℝ))
      (Finset.mem_range.mpr (Nat.zero_lt_succ m))]
  simp only [Nat.choose_zero_right, Nat.cast_one] at hsplit
  linarith

private lemma choose_mul_eq_left {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (k : ℝ) * (Nat.choose m k : ℝ) = (m : ℝ) * (Nat.choose (m - 1) (k - 1) : ℝ) := by
  rcases m with _ | m
  · omega
  rcases k with _ | k
  · omega
  have hnat : (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k := by
    have := Nat.add_one_mul_choose_eq m k
    linarith
  exact_mod_cast hnat

private lemma choose_mul_eq_right {m k : ℕ} (hkm : k < m) :
    ((m - k : ℕ) : ℝ) * (Nat.choose m k : ℝ) = (m : ℝ) * (Nat.choose (m - 1) k : ℝ) := by
  rcases m with _ | m
  · omega
  have hnat : (m + 1 - k) * Nat.choose (m + 1) k = (m + 1) * Nat.choose m k := by
    have hsym := Nat.add_one_mul_choose_eq m (m - k)
    have h1 : m - k + 1 = m + 1 - k := by omega
    have h2 : Nat.choose (m + 1) (m + 1 - k) = Nat.choose (m + 1) k :=
      Nat.choose_symm (by omega)
    have h3 : Nat.choose m (m - k) = Nat.choose m k :=
      Nat.choose_symm (by omega)
    rw [h1, h2, h3] at hsym
    linarith
  exact_mod_cast hnat

/-- The exact hitting-time profile satisfies the hypercube birth-and-death recurrence for every
`1 ≤ k ≤ m`. -/
theorem hypercubeHittingProfile_recurrence {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    hypercubeHittingProfile m k =
      1 + ((k : ℝ) / (m : ℝ)) * hypercubeHittingProfile m (k - 1) +
        (((m - k : ℕ) : ℝ) / (m : ℝ)) * hypercubeHittingProfile m (k + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hprev : hypercubeHittingProfile m k - hypercubeHittingProfile m (k - 1) =
      hypercubeHittingStep m (k - 1) := by
    have hk_eq : (k - 1) + 1 = k := by omega
    rw [← hk_eq, hypercubeHittingProfile_succ]
    simp
  have hnext : hypercubeHittingProfile m (k + 1) - hypercubeHittingProfile m k =
      hypercubeHittingStep m k := by
    rw [hypercubeHittingProfile_succ]; ring
  have hch_pos : (0 : ℝ) < (Nat.choose m k : ℝ) := by exact_mod_cast Nat.choose_pos hkm
  have hch_ne : (Nat.choose m k : ℝ) ≠ 0 := hch_pos.ne'
  have hleft_step :
      (Nat.choose (m - 1) (k - 1) : ℝ) * hypercubeHittingStep m (k - 1) =
        ∑ i ∈ Finset.Icc k m, (Nat.choose m i : ℝ) := by
    unfold hypercubeHittingStep
    have hpos : (Nat.choose (m - 1) (k - 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : k - 1 ≤ m - 1)).ne'
    have hidx : k - 1 + 1 = k := by omega
    rw [hidx, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  have hright_step :
      (Nat.choose (m - 1) k : ℝ) * hypercubeHittingStep m k =
        ∑ i ∈ Finset.Icc (k + 1) m, (Nat.choose m i : ℝ) := by
    by_cases hlt : k < m
    · unfold hypercubeHittingStep
      have hpos : (Nat.choose (m - 1) k : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : k ≤ m - 1)).ne'
      rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
    · have hkm_eq : k = m := by omega
      rw [hkm_eq]
      have h0 : Nat.choose (m - 1) m = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hemp : Finset.Icc (m + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
      rw [h0, hemp]
      simp
  have hIcc_split : ∑ i ∈ Finset.Icc k m, (Nat.choose m i : ℝ) =
      (Nat.choose m k : ℝ) + ∑ i ∈ Finset.Icc (k + 1) m, (Nat.choose m i : ℝ) := by
    have hEq : Finset.Icc k m = insert k (Finset.Icc (k + 1) m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hEq, Finset.sum_insert (by simp)]
  have hdiff_id :
      (Nat.choose (m - 1) (k - 1) : ℝ) * hypercubeHittingStep m (k - 1) -
        (Nat.choose (m - 1) k : ℝ) * hypercubeHittingStep m k = (Nat.choose m k : ℝ) := by
    rw [hleft_step, hright_step, hIcc_split]; ring
  have hmul_m :
      (k : ℝ) * hypercubeHittingStep m (k - 1) -
        ((m - k : ℕ) : ℝ) * hypercubeHittingStep m k = (m : ℝ) := by
    have h1 : (k : ℝ) * (Nat.choose m k : ℝ) * hypercubeHittingStep m (k - 1) =
        (m : ℝ) * ((Nat.choose (m - 1) (k - 1) : ℝ) * hypercubeHittingStep m (k - 1)) := by
      rw [choose_mul_eq_left hk hkm]; ring
    have h2 : ((m - k : ℕ) : ℝ) * (Nat.choose m k : ℝ) * hypercubeHittingStep m k =
        (m : ℝ) * ((Nat.choose (m - 1) k : ℝ) * hypercubeHittingStep m k) := by
      by_cases hlt : k < m
      · rw [choose_mul_eq_right hlt]; ring
      · have hkm_eq : k = m := by omega
        rw [hkm_eq]
        have h0 : Nat.choose (m - 1) m = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [h0]
        simp
    have h3 : (Nat.choose m k : ℝ) *
        ((k : ℝ) * hypercubeHittingStep m (k - 1) -
          ((m - k : ℕ) : ℝ) * hypercubeHittingStep m k) =
        (Nat.choose m k : ℝ) * (m : ℝ) := by
      calc
        _ = (k : ℝ) * (Nat.choose m k : ℝ) * hypercubeHittingStep m (k - 1) -
            ((m - k : ℕ) : ℝ) * (Nat.choose m k : ℝ) * hypercubeHittingStep m k := by ring
        _ = (m : ℝ) * ((Nat.choose (m - 1) (k - 1) : ℝ) * hypercubeHittingStep m (k - 1) -
            (Nat.choose (m - 1) k : ℝ) * hypercubeHittingStep m k) := by rw [h1, h2]; ring
        _ = (Nat.choose m k : ℝ) * (m : ℝ) := by rw [hdiff_id]; ring
    exact mul_left_cancel₀ hch_ne h3
  have hk_add : (k : ℝ) + ((m - k : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast (by omega : k + (m - k) = m)
  field_simp [hm_ne]
  have hmul_sub : (k : ℝ) * (hypercubeHittingProfile m k - hypercubeHittingProfile m (k - 1)) -
      ((m - k : ℕ) : ℝ) * (hypercubeHittingProfile m (k + 1) - hypercubeHittingProfile m k) =
      (m : ℝ) := by
    rw [hprev, hnext]
    exact hmul_m
  linear_combination hmul_sub + hypercubeHittingProfile m k * hk_add.symm

/-- **Uniqueness of the birth-and-death recurrence.** Any sequence `h : ℕ → ℝ` with `h 0 = 0`
satisfying `h k = 1 + (k / m) * h (k - 1) + ((m - k) / m) * h (k + 1)` for all `1 ≤ k ≤ m`
coincides with `hypercubeHittingProfile m` on `{0, …, m}`. -/
theorem eq_hypercubeHittingProfile_of_recurrence {m : ℕ} {h : ℕ → ℝ}
    (h0 : h 0 = 0)
    (hrec : ∀ k, 1 ≤ k → k ≤ m →
      h k = 1 + ((k : ℝ) / (m : ℝ)) * h (k - 1) +
        (((m - k : ℕ) : ℝ) / (m : ℝ)) * h (k + 1)) :
    ∀ k ≤ m, h k = hypercubeHittingProfile m k := by
  have hstep_eq : ∀ r : ℕ, r < m →
      h (m - r) - h (m - r - 1) = hypercubeHittingStep m (m - r - 1) := by
    intro r
    induction r with
    | zero =>
      intro hm
      have hrm := hrec m (by omega) le_rfl
      simp only [Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, add_zero] at hrm
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_self hm_ne, one_mul] at hrm
      have hstep_top : hypercubeHittingStep m (m - 1) = 1 := by
        unfold hypercubeHittingStep
        have hm1 : m - 1 + 1 = m := by omega
        rw [hm1, Finset.Icc_self, Finset.sum_singleton]
        simp
      simp only [Nat.sub_zero]
      linarith
    | succ r ih =>
      intro hr
      set k : ℕ := m - (r + 1)
      have hk1 : 1 ≤ k := by omega
      have hkm : k < m := by omega
      have hkr : k + 1 = m - r := by omega
      have hih : h (k + 1) - h k = hypercubeHittingStep m k := by
        have := ih (by omega)
        have h1 : m - r - 1 = k := by omega
        rw [h1, ← hkr] at this
        exact this
      have hrec_k := hrec k hk1 hkm.le
      have hprof_k := hypercubeHittingProfile_recurrence hk1 hkm.le
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hprof_prev : hypercubeHittingProfile m k - hypercubeHittingProfile m (k - 1) =
          hypercubeHittingStep m (k - 1) := by
        have hk_eq : (k - 1) + 1 = k := by omega
        rw [← hk_eq, hypercubeHittingProfile_succ]
        simp
      have hprof_next : hypercubeHittingProfile m (k + 1) - hypercubeHittingProfile m k =
          hypercubeHittingStep m k := by
        rw [hypercubeHittingProfile_succ]; ring
      have hk_add : (k : ℝ) + ((m - k : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast (by omega : k + (m - k) = m)
      have hmul_h : (k : ℝ) * (h k - h (k - 1)) - ((m - k : ℕ) : ℝ) * (h (k + 1) - h k) =
          (m : ℝ) := by
        have hcleared := congrArg (fun x ↦ (m : ℝ) * x) hrec_k
        field_simp [hm_ne] at hcleared
        linear_combination hcleared + h k * hk_add
      have hmul_p : (k : ℝ) * hypercubeHittingStep m (k - 1) -
          ((m - k : ℕ) : ℝ) * hypercubeHittingStep m k = (m : ℝ) := by
        have hcleared := congrArg (fun x ↦ (m : ℝ) * x) hprof_k
        field_simp [hm_ne] at hcleared
        rw [← hprof_prev, ← hprof_next]
        linear_combination hcleared + hypercubeHittingProfile m k * hk_add
      have hcancel : (k : ℝ) * (h k - h (k - 1)) = (k : ℝ) * hypercubeHittingStep m (k - 1) := by
        linear_combination hmul_h - hmul_p + ((m - k : ℕ) : ℝ) * hih
      exact mul_left_cancel₀ hk_ne hcancel
  intro k hkm
  induction k with
  | zero => rw [h0, hypercubeHittingProfile_zero]
  | succ k ih =>
    have hdiff := hstep_eq (m - (k + 1)) (by omega)
    have h1 : m - (m - (k + 1)) = k + 1 := by omega
    have h2 : k + 1 - 1 = k := by omega
    rw [h1, h2] at hdiff
    rw [hypercubeHittingProfile_succ, ← ih (by omega)]
    linarith

end ExactProfile

/-! ### 3. Evaluation of `(hypercubeWalk m).meanHittingTime x ⊥` -/

section MeanHittingEvaluation

/-- **Exact expected hitting time on the hypercube (`ℝ≥0∞`-valued).** For every `m ≥ 1` and
every vertex `x : Fin m → Bool`, the mean hitting time of `⊥` under `hypercubeWalk m` equals
`ENNReal.ofReal (hypercubeHittingProfile m (hammingDist x ⊥))`. -/
theorem hypercubeWalk_meanHittingTime_eq_ofReal {m : ℕ} (hm : 1 ≤ m) (x : Fin m → Bool) :
    (hypercubeWalk m).meanHittingTime x ⊥ =
      ENNReal.ofReal (hypercubeHittingProfile m (hammingDist x ⊥)) := by
  let g : (Fin m → Bool) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (hypercubeHittingProfile m (hammingDist y ⊥))
  have hEq : g x = (hypercubeWalk m).meanSetHittingTime {⊥} x := by
    refine (hypercubeWalk m).eq_meanSetHittingTime_of_finite (g := g) (measurableSet_singleton ⊥)
      Measurable.of_discrete (fun _ ↦ ENNReal.ofReal_ne_top) ?_ ?_ ?_ x
    · intro y hy
      have hy' : y = ⊥ := Set.mem_singleton_iff.mp hy
      subst hy'
      simp [g]
    · intro y hy
      have hyne : y ≠ ⊥ := Set.notMem_singleton_iff.mp hy
      set k : ℕ := hammingDist y ⊥
      have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (mt hammingDist_eq_zero.mp hyne)
      have hk_le : k ≤ m := by
        simpa [k] using hammingDist_le_card_fintype (x := y) (y := (⊥ : Fin m → Bool))
      rw [lintegral_hypercubeWalk hm y g]
      set S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ y i = true
      have hScard : S.card = k := by
        simp only [k, S, hammingDist, Pi.bot_apply]
        congr 1
        ext j
        cases y j <;> simp
      have hSccard : (Finset.univ \ S).card = m - k := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
      have hsum_split :
          ∑ i : Fin m, g (Function.update y i (!y i)) =
            (k : ℝ≥0∞) * ENNReal.ofReal (hypercubeHittingProfile m (k - 1)) +
              ((m - k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (hypercubeHittingProfile m (k + 1)) := by
        have hpart : ∑ i : Fin m, g (Function.update y i (!y i)) =
            (∑ i ∈ S, g (Function.update y i (!y i))) +
              ∑ i ∈ Finset.univ \ S, g (Function.update y i (!y i)) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
        rw [hpart]
        have hSsum : ∑ i ∈ S, g (Function.update y i (!y i)) =
            (k : ℝ≥0∞) * ENNReal.ofReal (hypercubeHittingProfile m (k - 1)) := by
          have hcongr : ∀ i ∈ S, g (Function.update y i (!y i)) =
              ENNReal.ofReal (hypercubeHittingProfile m (k - 1)) := fun i hi ↦ by
            have hyi : y i = true := (Finset.mem_filter.mp hi).2
            dsimp only [g]
            rw [hammingDist_update_flip_bot]
            simp [hyi, k]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hScard, nsmul_eq_mul]
        have hScsum : ∑ i ∈ Finset.univ \ S, g (Function.update y i (!y i)) =
            ((m - k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (hypercubeHittingProfile m (k + 1)) := by
          have hcongr : ∀ i ∈ Finset.univ \ S, g (Function.update y i (!y i)) =
              ENNReal.ofReal (hypercubeHittingProfile m (k + 1)) := fun i hi ↦ by
            have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
            have hyi : y i ≠ true := by simpa [S] using hnot
            dsimp only [g]
            rw [hammingDist_update_flip_bot]
            simp [hyi, k]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hSccard, nsmul_eq_mul]
        rw [hSsum, hScsum]
      rw [hsum_split, mul_add]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hterm1 : (m : ℝ≥0∞)⁻¹ *
          ((k : ℝ≥0∞) * ENNReal.ofReal (hypercubeHittingProfile m (k - 1))) =
          ENNReal.ofReal (((k : ℝ) / (m : ℝ)) * hypercubeHittingProfile m (k - 1)) := by
        rw [div_eq_mul_inv, mul_comm (k : ℝ), mul_assoc,
          ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (Nat.cast_nonneg k),
          ENNReal.ofReal_inv_of_pos hm_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      have hterm2 : (m : ℝ≥0∞)⁻¹ *
          (((m - k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (hypercubeHittingProfile m (k + 1))) =
          ENNReal.ofReal ((((m - k : ℕ) : ℝ) / (m : ℝ)) * hypercubeHittingProfile m (k + 1)) := by
        rw [div_eq_mul_inv, mul_comm ((m - k : ℕ) : ℝ), mul_assoc,
          ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (Nat.cast_nonneg (m - k)),
          ENNReal.ofReal_inv_of_pos hm_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      have hnn1 : 0 ≤ ((k : ℝ) / (m : ℝ)) * hypercubeHittingProfile m (k - 1) :=
        mul_nonneg (by positivity) (hypercubeHittingProfile_nonneg m _)
      have hnn2 : 0 ≤ (((m - k : ℕ) : ℝ) / (m : ℝ)) * hypercubeHittingProfile m (k + 1) :=
        mul_nonneg (by positivity) (hypercubeHittingProfile_nonneg m _)
      rw [hterm1, hterm2, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add hnn1 hnn2,
        ← ENNReal.ofReal_add (by norm_num) (add_nonneg hnn1 hnn2)]
      have hrec := hypercubeHittingProfile_recurrence hk_pos hk_le
      dsimp only [g]
      rw [← add_assoc, ← hrec]
    · intro y
      exact ⟨hammingDist y ⊥, hypercubeWalk_pow_apply_bot_pos hm y⟩
  rw [Kernel.meanHittingTime_def]
  exact hEq.symm

/-- **Exact expected hitting time on the hypercube (real-valued).** For every `m ≥ 1` and every
vertex `x : Fin m → Bool`, `((hypercubeWalk m).meanHittingTime x ⊥).toReal` equals
`hypercubeHittingProfile m (hammingDist x ⊥)`. -/
theorem toReal_hypercubeWalk_meanHittingTime {m : ℕ} (hm : 1 ≤ m) (x : Fin m → Bool) :
    ((hypercubeWalk m).meanHittingTime x ⊥).toReal =
      hypercubeHittingProfile m (hammingDist x ⊥) := by
  rw [hypercubeWalk_meanHittingTime_eq_ofReal hm x,
    ENNReal.toReal_ofReal (hypercubeHittingProfile_nonneg m _)]

/-- From any neighbor of `⊥` (`hammingDist x ⊥ = 1`), the expected hitting time of `⊥` is
exactly `2 ^ m - 1`. -/
theorem toReal_hypercubeWalk_meanHittingTime_eq_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m)
    {x : Fin m → Bool} (hx : hammingDist x ⊥ = 1) :
    ((hypercubeWalk m).meanHittingTime x ⊥).toReal = (2 : ℝ) ^ m - 1 := by
  rw [toReal_hypercubeWalk_meanHittingTime hm x, hx, hypercubeHittingProfile_one]

end MeanHittingEvaluation

/-! ### 4. Universal `2 ^ m` asymptotics for hypercube hitting times -/

section Asymptotics

private lemma choose_two_le_choose {n j : ℕ} (hj1 : 2 ≤ j) (hj2 : j + 2 ≤ n) :
    Nat.choose n 2 ≤ Nat.choose n j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases hjeq2 : j = 2
    · subst hjeq2; exact le_rfl
    · by_cases hjeqn : j + 2 = n + 1
      · have hsym : Nat.choose (n + 1) j = Nat.choose (n + 1) 2 := by
          have : n + 1 - j = 2 := by omega
          rw [← this]
          exact (Nat.choose_symm (by omega)).symm
        rw [hsym]
      · have hj3 : 3 ≤ j := by omega
        have hjn : j + 2 ≤ n := by omega
        have hn3 : 3 ≤ n := by omega
        have h1 : Nat.choose n 1 ≤ Nat.choose n (j - 1) := by
          have h12 : Nat.choose n 1 ≤ Nat.choose n 2 := by
            rw [Nat.choose_one_right, Nat.choose_two_right]
            have : 2 * n ≤ n * (n - 1) := by
              have hle : 2 ≤ n - 1 := by omega
              exact (mul_comm n 2).symm ▸ Nat.mul_le_mul_left n hle
            exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
          exact h12.trans (ih (by omega) (by omega))
        have h2 : Nat.choose n 2 ≤ Nat.choose n j := ih (by omega) hjn
        have hsucc_j : Nat.choose (n + 1) j = Nat.choose n (j - 1) + Nat.choose n j := by
          have hj_eq : (j - 1) + 1 = j := by omega
          rw [← hj_eq, Nat.choose_succ_succ]
          simp
        rw [hsucc_j, Nat.choose_succ_succ]
        exact Nat.add_le_add h1 h2

/-- Explicit upper bound on the antipodal hitting time `hypercubeHittingProfile m m` for `m ≥ 5`.
-/
theorem hypercubeHittingProfile_le_upper_bound {m : ℕ} (hm : 5 ≤ m) :
    hypercubeHittingProfile m m ≤
      (2 : ℝ) ^ m * (1 + ((m : ℝ) - 1)⁻¹ + 2 * ((m : ℝ) - 2)⁻¹) + 2 := by
  have hm1 : 1 ≤ m := by omega
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hsum_le_two_pow : ∀ a : ℕ,
      ∑ i ∈ Finset.Icc a m, (Nat.choose m i : ℝ) ≤ (2 : ℝ) ^ m := fun a ↦ by
    have hsub : Finset.Icc a m ⊆ Finset.range (m + 1) := fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
    calc
      ∑ i ∈ Finset.Icc a m, (Nat.choose m i : ℝ)
        ≤ ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      _ = (2 : ℝ) ^ m := by exact_mod_cast Nat.sum_range_choose m
  have hd0 : hypercubeHittingStep m 0 = (2 : ℝ) ^ m - 1 := by
    have h1 := hypercubeHittingProfile_one m
    rw [hypercubeHittingProfile_def, Finset.range_one, Finset.sum_singleton] at h1
    exact h1
  have hd1 : hypercubeHittingStep m 1 ≤ (2 : ℝ) ^ m * ((m : ℝ) - 1)⁻¹ := by
    rw [hypercubeHittingStep_def, Nat.choose_one_right, Nat.cast_sub hm1, Nat.cast_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hsum_le_two_pow 2) (inv_nonneg.mpr hm1_pos.le)
  have hd_last : hypercubeHittingStep m (m - 1) = 1 := by
    rw [hypercubeHittingStep_def, Nat.choose_self]
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq, Finset.Icc_self, Finset.sum_singleton]
    simp
  have hd_penult : hypercubeHittingStep m (m - 2) ≤ 2 := by
    rw [hypercubeHittingStep_def]
    have hch : Nat.choose (m - 1) (m - 2) = m - 1 := by
      have hsym := Nat.choose_symm (n := m - 1) (k := 1) (by omega)
      have hsub : m - 1 - 1 = m - 2 := by omega
      rw [hsub, Nat.choose_one_right] at hsym
      exact hsym
    have hIcc : Finset.Icc (m - 2 + 1) m = {m - 1, m} := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hch, hIcc, Finset.sum_pair (by omega : m - 1 ≠ m), Nat.choose_self]
    have hch_m : Nat.choose m (m - 1) = m := by
      have hsym := Nat.choose_symm (n := m) (k := 1) (by omega)
      rw [Nat.choose_one_right] at hsym
      exact hsym
    rw [hch_m, Nat.cast_sub hm1, Nat.cast_one]
    have hm_cast : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [inv_mul_le_iff₀ hm1_pos]
    linarith
  have hd_mid : ∀ j ∈ Finset.Icc 2 (m - 3),
      hypercubeHittingStep m j ≤
        (2 : ℝ) / (((m : ℝ) - 1) * ((m : ℝ) - 2)) * (2 : ℝ) ^ m := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    rw [hypercubeHittingStep_def]
    have hch_ge : (Nat.choose (m - 1) 2 : ℝ) ≤ (Nat.choose (m - 1) j : ℝ) := by
      exact_mod_cast choose_two_le_choose hj1 (by omega)
    have hch2_eq : (Nat.choose (m - 1) 2 : ℝ) = ((m : ℝ) - 1) * ((m : ℝ) - 2) / 2 := by
      have hnat : 2 * Nat.choose (m - 1) 2 = (m - 1) * (m - 2) := by
        rw [Nat.choose_two_right]
        have hsub : m - 1 - 1 = m - 2 := by omega
        rw [hsub]
        have heven : 2 ∣ (m - 1) * (m - 2) := by
          rcases Nat.even_or_odd (m - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact ⟨r * (m - 2), by rw [hr]; ring⟩
          · refine ⟨(m - 1) * r, ?_⟩
            have : m - 2 = 2 * r := by omega
            rw [this]; ring
        exact Nat.mul_div_cancel' heven
      have hreal : (2 : ℝ) * (Nat.choose (m - 1) 2 : ℝ) = ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
        have hm2 : 2 ≤ m := by omega
        have := congrArg (fun t : ℕ ↦ (t : ℝ)) hnat
        simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm1, Nat.cast_sub hm2,
          Nat.cast_one] at this
        exact this
      linarith
    have hch2_pos : (0 : ℝ) < (Nat.choose (m - 1) 2 : ℝ) := by
      rw [hch2_eq]; positivity
    have hinv_le : ((Nat.choose (m - 1) j : ℝ))⁻¹ ≤
        (2 : ℝ) / (((m : ℝ) - 1) * ((m : ℝ) - 2)) := by
      have h1 : ((Nat.choose (m - 1) j : ℝ))⁻¹ ≤ ((Nat.choose (m - 1) 2 : ℝ))⁻¹ :=
        inv_anti₀ hch2_pos hch_ge
      rw [hch2_eq, inv_div] at h1
      exact h1
    exact mul_le_mul hinv_le (hsum_le_two_pow (j + 1))
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
  have hsum_mid : ∑ j ∈ Finset.Icc 2 (m - 3), hypercubeHittingStep m j ≤
      (2 : ℝ) ^ m * (2 * ((m : ℝ) - 2)⁻¹) := by
    calc
      ∑ j ∈ Finset.Icc 2 (m - 3), hypercubeHittingStep m j
        ≤ ∑ _j ∈ Finset.Icc 2 (m - 3),
            ((2 : ℝ) / (((m : ℝ) - 1) * ((m : ℝ) - 2)) * (2 : ℝ) ^ m) :=
            Finset.sum_le_sum hd_mid
      _ = ((Finset.Icc 2 (m - 3)).card : ℝ) *
            ((2 : ℝ) / (((m : ℝ) - 1) * ((m : ℝ) - 2)) * (2 : ℝ) ^ m) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m : ℝ) - 1) * ((2 : ℝ) / (((m : ℝ) - 1) * ((m : ℝ) - 2)) * (2 : ℝ) ^ m) := by
            have hcard_le : ((Finset.Icc 2 (m - 3)).card : ℝ) ≤ (m : ℝ) - 1 := by
              rw [Nat.card_Icc]
              have hnat : m - 3 + 1 - 2 ≤ m - 1 := by omega
              have hreal : ((m - 3 + 1 - 2 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
                exact_mod_cast hnat
              rwa [Nat.cast_sub hm1, Nat.cast_one] at hreal
            exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (2 : ℝ) ^ m * (2 * ((m : ℝ) - 2)⁻¹) := by
            field_simp [hm1_pos.ne', hm2_pos.ne']
  have hrange_split :
      hypercubeHittingProfile m m =
        hypercubeHittingStep m 0 + hypercubeHittingStep m 1 +
          (∑ j ∈ Finset.Icc 2 (m - 3), hypercubeHittingStep m j) +
          hypercubeHittingStep m (m - 2) + hypercubeHittingStep m (m - 1) := by
    unfold hypercubeHittingProfile
    have hm_decomp : Finset.range m =
        insert 0 (insert 1 (insert (m - 2) (insert (m - 1) (Finset.Icc 2 (m - 3))))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hm_decomp,
      Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega)]
    ring
  rw [hrange_split, hd0, hd_last]
  linarith [hd1, hsum_mid, hd_penult]

private lemma tendsto_inv_two_pow_zero :
    Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) := by
  simpa only [inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)

/-- The minimum nonzero expected hitting time `h_m(1) = 2 ^ m - 1` satisfies
`h_m(1) / 2 ^ m → 1` as `m → ∞`. -/
theorem tendsto_hypercubeHittingProfile_one_div_two_pow :
    Tendsto (fun m : ℕ ↦ hypercubeHittingProfile m 1 / (2 : ℝ) ^ m) atTop (𝓝 1) := by
  have hev : (fun m : ℕ ↦ hypercubeHittingProfile m 1 / (2 : ℝ) ^ m) =ᶠ[atTop]
      fun m : ℕ ↦ 1 - ((2 : ℝ) ^ m)⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [hypercubeHittingProfile_one, sub_div, div_self (by positivity), one_div]
  refine Filter.Tendsto.congr' hev.symm ?_
  simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_inv_two_pow_zero

/-- The antipodal expected hitting time `h_m(m)` satisfies `h_m(m) / 2 ^ m → 1` as `m → ∞`. -/
theorem tendsto_hypercubeHittingProfile_top_div_two_pow :
    Tendsto (fun m : ℕ ↦ hypercubeHittingProfile m m / (2 : ℝ) ^ m) atTop (𝓝 1) := by
  have hupper_tend :
      Tendsto (fun m : ℕ ↦ 1 + ((m : ℝ) - 1)⁻¹ + 2 * ((m : ℝ) - 2)⁻¹ + 2 * ((2 : ℝ) ^ m)⁻¹)
        atTop (𝓝 1) := by
    have hinv1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hinv2 : Tendsto (fun m : ℕ ↦ ((m : ℝ) - 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ)).add hinv1).add
      (tendsto_const_nhds (x := (2 : ℝ)).mul hinv2)).add
      (tendsto_const_nhds (x := (2 : ℝ)).mul tendsto_inv_two_pow_zero)
    simpa using hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_hypercubeHittingProfile_one_div_two_pow hupper_tend ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (hypercubeHittingProfile_strictMonoOn m).monotoneOn hm (le_rfl : m ≤ m) hm
  · filter_upwards [Filter.eventually_ge_atTop 5] with m hm
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [div_le_iff₀ hpos]
    calc
      hypercubeHittingProfile m m
        ≤ (2 : ℝ) ^ m * (1 + ((m : ℝ) - 1)⁻¹ + 2 * ((m : ℝ) - 2)⁻¹) + 2 :=
            hypercubeHittingProfile_le_upper_bound hm
      _ = (1 + ((m : ℝ) - 1)⁻¹ + 2 * ((m : ℝ) - 2)⁻¹ + 2 * ((2 : ℝ) ^ m)⁻¹) * (2 : ℝ) ^ m := by
            field_simp [hpos.ne']

/-- **Universal `2 ^ m` asymptotics for arbitrary nonzero starting vertices.** For any sequence
`x m : Fin m → Bool` with `x m ≠ ⊥` for all `m ≥ 1`, the normalized expected hitting time
`𝔼_{x m}[H_⊥] / 2 ^ m` converges to `1` as `m → ∞`. -/
theorem tendsto_toReal_hypercubeWalk_meanHittingTime_div_two_pow
    (x : ∀ m : ℕ, Fin m → Bool) (hx : ∀ m, 1 ≤ m → x m ≠ ⊥) :
    Tendsto (fun m : ℕ ↦ ((hypercubeWalk m).meanHittingTime (x m) ⊥).toReal / (2 : ℝ) ^ m)
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_hypercubeHittingProfile_one_div_two_pow
    tendsto_hypercubeHittingProfile_top_div_two_pow ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [toReal_hypercubeWalk_meanHittingTime hm]
    have hk1 : 1 ≤ hammingDist (x m) ⊥ :=
      Nat.one_le_iff_ne_zero.mpr (mt hammingDist_eq_zero.mp (hx m hm))
    have hkm : hammingDist (x m) ⊥ ≤ m := by
      simpa using hammingDist_le_card_fintype (x := x m) (y := (⊥ : Fin m → Bool))
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (hypercubeHittingProfile_strictMonoOn m).monotoneOn hm hkm hk1
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [toReal_hypercubeWalk_meanHittingTime hm]
    have hkm : hammingDist (x m) ⊥ ≤ m := by
      simpa using hammingDist_le_card_fintype (x := x m) (y := (⊥ : Fin m → Bool))
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (hypercubeHittingProfile_strictMonoOn m).monotoneOn hkm (le_rfl : m ≤ m) hkm

/-- For `m ≥ 1`, the minimum expected hitting time of `⊥` over all nonzero vertices `x ≠ ⊥` is
`2 ^ m - 1`. -/
theorem sInf_toReal_hypercubeWalk_meanHittingTime_nonzero {m : ℕ} (hm : 1 ≤ m) :
    sInf ((fun x : Fin m → Bool ↦ ((hypercubeWalk m).meanHittingTime x ⊥).toReal) ''
        {x : Fin m → Bool | x ≠ ⊥}) = (2 : ℝ) ^ m - 1 := by
  set S : Set ℝ :=
    (fun x : Fin m → Bool ↦ ((hypercubeWalk m).meanHittingTime x ⊥).toReal) ''
      {x : Fin m → Bool | x ≠ ⊥}
  let e0 : Fin m → Bool := Function.update ⊥ ⟨0, by omega⟩ true
  have he0_dist : hammingDist e0 ⊥ = 1 := by
    have h := hammingDist_update_flip_bot (⊥ : Fin m → Bool) ⟨0, by omega⟩
    simpa [e0] using h
  have he0_ne : e0 ≠ ⊥ := fun h ↦ by simp [h] at he0_dist
  have hmem : (2 : ℝ) ^ m - 1 ∈ S :=
    ⟨e0, he0_ne, toReal_hypercubeWalk_meanHittingTime_eq_two_pow_sub_one hm he0_dist⟩
  have hlb : ∀ r ∈ S, (2 : ℝ) ^ m - 1 ≤ r := by
    rintro r ⟨x, hx, rfl⟩
    dsimp only
    rw [toReal_hypercubeWalk_meanHittingTime hm x, ← hypercubeHittingProfile_one]
    have hk1 : 1 ≤ hammingDist x ⊥ := Nat.one_le_iff_ne_zero.mpr (mt hammingDist_eq_zero.mp hx)
    have hkm : hammingDist x ⊥ ≤ m := by
      simpa using hammingDist_le_card_fintype (x := x) (y := (⊥ : Fin m → Bool))
    exact (hypercubeHittingProfile_strictMonoOn m).monotoneOn hm hkm hk1
  exact le_antisymm (csInf_le ⟨(2 : ℝ) ^ m - 1, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-- For `m ≥ 1`, the maximum expected hitting time of `⊥` over all nonzero vertices `x ≠ ⊥` is
`hypercubeHittingProfile m m`. -/
theorem sSup_toReal_hypercubeWalk_meanHittingTime_nonzero {m : ℕ} (hm : 1 ≤ m) :
    sSup ((fun x : Fin m → Bool ↦ ((hypercubeWalk m).meanHittingTime x ⊥).toReal) ''
        {x : Fin m → Bool | x ≠ ⊥}) = hypercubeHittingProfile m m := by
  set S : Set ℝ :=
    (fun x : Fin m → Bool ↦ ((hypercubeWalk m).meanHittingTime x ⊥).toReal) ''
      {x : Fin m → Bool | x ≠ ⊥}
  have htop_dist : hammingDist (⊤ : Fin m → Bool) ⊥ = m := by
    simp [hammingDist]
  have htop_ne : (⊤ : Fin m → Bool) ≠ ⊥ := fun h ↦ by
    have : m = 0 := by simpa [h] using htop_dist.symm
    omega
  have hmem : hypercubeHittingProfile m m ∈ S :=
    ⟨⊤, htop_ne, by dsimp only; rw [toReal_hypercubeWalk_meanHittingTime hm ⊤, htop_dist]⟩
  have hub : ∀ r ∈ S, r ≤ hypercubeHittingProfile m m := by
    rintro r ⟨x, _, rfl⟩
    dsimp only
    rw [toReal_hypercubeWalk_meanHittingTime hm x]
    have hkm : hammingDist x ⊥ ≤ m := by
      simpa using hammingDist_le_card_fintype (x := x) (y := (⊥ : Fin m → Bool))
    exact (hypercubeHittingProfile_strictMonoOn m).monotoneOn hkm (le_rfl : m ≤ m) hkm
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨hypercubeHittingProfile m m, hub⟩ hmem)

/-- The minimum nonzero expected hitting time on the `m`-dimensional hypercube satisfies
`min_{x ≠ ⊥} 𝔼_x[H_⊥] / 2 ^ m → 1` as `m → ∞`. -/
theorem tendsto_sInf_hypercubeWalk_meanHittingTime_div_two_pow :
    Tendsto (fun m : ℕ ↦
      sInf ((fun x : Fin m → Bool ↦ ((hypercubeWalk m).meanHittingTime x ⊥).toReal) ''
          {x : Fin m → Bool | x ≠ ⊥}) / (2 : ℝ) ^ m) atTop (𝓝 1) := by
  refine Filter.Tendsto.congr' ?_ tendsto_hypercubeHittingProfile_one_div_two_pow
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  rw [hypercubeHittingProfile_one, sInf_toReal_hypercubeWalk_meanHittingTime_nonzero hm]

/-- The maximum nonzero expected hitting time on the `m`-dimensional hypercube satisfies
`max_{x ≠ ⊥} 𝔼_x[H_⊥] / 2 ^ m → 1` as `m → ∞`. -/
theorem tendsto_sSup_hypercubeWalk_meanHittingTime_div_two_pow :
    Tendsto (fun m : ℕ ↦
      sSup ((fun x : Fin m → Bool ↦ ((hypercubeWalk m).meanHittingTime x ⊥).toReal) ''
          {x : Fin m → Bool | x ≠ ⊥}) / (2 : ℝ) ^ m) atTop (𝓝 1) := by
  refine Filter.Tendsto.congr' ?_ tendsto_hypercubeHittingProfile_top_div_two_pow
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  rw [sSup_toReal_hypercubeWalk_meanHittingTime_nonzero hm]

end Asymptotics

/-! ### 5. Concrete low-dimensional witnesses -/

section Witnesses

/-- Concrete evaluation on the `2`-cube (`m = 2`): hitting `⊥` takes `3` steps in expectation from
an adjacent vertex and `4` steps from the antipodal vertex `⊤`. -/
example : hypercubeHittingProfile 2 1 = 3 ∧ hypercubeHittingProfile 2 2 = 4 := by
  constructor
  · rw [hypercubeHittingProfile_one]
    norm_num
  · rw [hypercubeHittingProfile_succ, hypercubeHittingProfile_one,
      hypercubeHittingStep_def]
    simp only [Nat.reduceSub, Nat.choose_self, Nat.cast_one, inv_one, one_mul, Nat.reduceAdd,
      Finset.Icc_self, Finset.sum_singleton]
    norm_num

/-- Concrete evaluation on the `3`-cube (`m = 3`): hitting `⊥` takes `7`, `9`, and `10` steps in
expectation from Hamming weights `1`, `2`, and `3` respectively. -/
example : hypercubeHittingProfile 3 1 = 7 ∧
    hypercubeHittingProfile 3 2 = 9 ∧
    hypercubeHittingProfile 3 3 = 10 := by
  have h1 : hypercubeHittingProfile 3 1 = 7 := by
    rw [hypercubeHittingProfile_one]; norm_num
  have h2 : hypercubeHittingProfile 3 2 = 9 := by
    rw [hypercubeHittingProfile_succ, h1, hypercubeHittingStep_def]
    have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
    rw [hIcc, Finset.sum_pair (by omega : 2 ≠ 3)]
    norm_num [Nat.choose]
  have h3 : hypercubeHittingProfile 3 3 = 10 := by
    rw [hypercubeHittingProfile_succ, h2, hypercubeHittingStep_def]
    norm_num [Nat.choose]
  exact ⟨h1, h2, h3⟩

end Witnesses

end ProbabilityTheory
