module

public import PaperLib.Probability.Combinatorics.RandomIntersectionGraph.Inhomogeneous.PGF

/-!
# Inhomogeneous Random Intersection Graphs: Bounded-Weight PGF Convergence

This module proves the bounded-weight core of **Theorem A** (Bloznelis–Damarackas 2013,
Theorem 1(ii)): when the feature weight law $P_1$ is supported on $[0, M]$ and the vertex weight
law $P_2$ is supported on $[0, K]$ with $n_i \to \infty$ and $m_i / n_i \to \beta > 0$ along an
arbitrary filter `l`, the probability generating function of
`inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) ⟨0, _⟩` at every $t \in (0, 1)$ converges to the
closed-form limit PGF `pgf_inhomogeneousRIGLimitLaw`.

## Main declarations

- `ProbabilityTheory.tendsto_pgf_inhomogeneousRIGDegreeLaw_of_bounded`: bounded-weight PGF
  convergence for inhomogeneous random intersection graphs.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat Topology

namespace ProbabilityTheory

section BoundedCase

private lemma ae_mem_Icc_of_null {P : Measure ℝ} {M : ℝ} (h0 : P (Set.Iio 0) = 0)
    (hM : P (Set.Ioi M) = 0) : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) M := by
  have h1 : ∀ᵐ x ∂P, 0 ≤ x := by rw [ae_iff]; convert h0 using 2; ext x; simp
  have h2 : ∀ᵐ x ∂P, x ≤ M := by rw [ae_iff]; convert hM using 2; ext x; simp
  exact h1.and h2

private lemma integral_indicator_sq_le {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    ∫ u : Fin m → ℝ, (∑ i : Fin m, if u i < p i then (1 : ℝ) else 0) ^ 2
        ∂(Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1) ≤
      (∑ i : Fin m, p i) + (∑ i : Fin m, p i) ^ 2 := by
  let μU : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let ind : Fin m → (Fin m → ℝ) → ℝ := fun i u ↦ if u i < p i then (1 : ℝ) else 0
  have hind_meas (i : Fin m) : Measurable (ind i) :=
    Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  have hmul_int (i j : Fin m) :
      Integrable (fun u ↦ ind i u * ind j u) (Measure.pi fun _ : Fin m ↦ μU) :=
    Integrable.of_bound ((hind_meas i).mul (hind_meas j)).aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by dsimp only [ind]; split_ifs <;> simp)
  have hexpand : (fun u : Fin m → ℝ ↦ (∑ i : Fin m, ind i u) ^ 2) =
      fun u ↦ ∑ i : Fin m, ∑ j : Fin m, ind i u * ind j u := by
    funext u; rw [sq, Finset.sum_mul_sum]
  change ∫ u : Fin m → ℝ, (∑ i : Fin m, ind i u) ^ 2 ∂(Measure.pi fun _ : Fin m ↦ μU) ≤ _
  rw [hexpand]
  have hint_sum : ∀ (s : Finset (Fin m)) (f : Fin m → (Fin m → ℝ) → ℝ),
      (∀ i ∈ s, Integrable (f i) (Measure.pi fun _ : Fin m ↦ μU)) →
      Integrable (fun u ↦ ∑ i ∈ s, f i u) (Measure.pi fun _ : Fin m ↦ μU) ∧
        ∫ u, (∑ i ∈ s, f i u) ∂(Measure.pi fun _ : Fin m ↦ μU) =
          ∑ i ∈ s, ∫ u, f i u ∂(Measure.pi fun _ : Fin m ↦ μU) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hfa : Integrable (f a) (Measure.pi fun _ : Fin m ↦ μU) :=
        hf a (Finset.mem_insert_self a s)
      obtain ⟨hfs, hfs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      refine ⟨?_, ?_⟩
      · have hadd : (fun u ↦ ∑ i ∈ insert a s, f i u) = f a + fun u ↦ ∑ i ∈ s, f i u := by
          funext u; simp [Finset.sum_insert ha]
        rw [hadd]; exact hfa.add hfs
      · simp only [Finset.sum_insert ha]
        rw [integral_add hfa hfs, hfs_eq]
  rw [(hint_sum Finset.univ (fun i u ↦ ∑ j : Fin m, ind i u * ind j u)
      (fun i _ ↦ (hint_sum Finset.univ (fun j u ↦ ind i u * ind j u)
        (fun j _ ↦ hmul_int i j)).1)).2]
  simp_rw [fun i ↦ (hint_sum Finset.univ (fun j u ↦ ind i u * ind j u)
    (fun j _ ↦ hmul_int i j)).2]
  have hsingle (i : Fin m) :
      ∫ u : Fin m → ℝ, ind i u ∂(Measure.pi fun _ : Fin m ↦ μU) = p i := by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ μU) i
    have hcomp : ind i = (Set.Iio (p i)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ∘ fun u ↦ u i := by
      funext u; simp [ind, Set.indicator_apply]
    rw [hcomp]
    dsimp only [Function.comp_apply]
    rw [← integral_map (measurable_pi_apply i).aemeasurable
        ((measurable_const.indicator measurableSet_Iio).aestronglyMeasurable),
      hmp.map_eq, integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_one]
    exact uniformMeasure_zero_one_real_Iio (hp i) (hp1 i)
  have hpair (i j : Fin m) :
      ∫ u : Fin m → ℝ, ind i u * ind j u ∂(Measure.pi fun _ : Fin m ↦ μU) =
        if i = j then p i else p i * p j := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsq : (fun u ↦ ind i u * ind i u) = ind i := by
        funext u; dsimp only [ind]; split_ifs <;> ring
      rw [hsq, hsingle i]
    · simp only [hij, ↓reduceIte]
      let f : Fin m → ℝ → ℝ := fun k x ↦
        if k = i then (if x < p i then 1 else 0)
        else if k = j then (if x < p j then 1 else 0)
        else 1
      have hprod_eq : (fun u : Fin m → ℝ ↦ ind i u * ind j u) =
          fun u ↦ ∏ k : Fin m, f k (u k) := by
        funext u
        have hsplit : ∏ k : Fin m, f k (u k) =
            f i (u i) * (f j (u j) * ∏ k ∈ (Finset.univ.erase i).erase j, f k (u k)) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ f k (u k)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ f k (u k))
              (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        rw [hsplit]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, f k (u k) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [f, hki, hkj]
        rw [hrest, mul_one]
        simp [f, ind, Ne.symm hij]
      rw [hprod_eq, integral_fintype_prod_eq_prod]
      have hsplit2 : ∏ k : Fin m, ∫ x, f k x ∂μU =
          (∫ x, f i x ∂μU) * ((∫ x, f j x ∂μU) *
            ∏ k ∈ (Finset.univ.erase i).erase j, ∫ x, f k x ∂μU) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ∫ x, f k x ∂μU) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ ∫ x, f k x ∂μU)
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      rw [hsplit2]
      have hrest2 : ∏ k ∈ (Finset.univ.erase i).erase j, ∫ x, f k x ∂μU = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [f, hki, hkj]
      rw [hrest2, mul_one]
      have hint_one (k : Fin m) :
          ∫ x : ℝ, (if x < p k then (1 : ℝ) else 0) ∂μU = p k := by
        have : (fun x : ℝ ↦ if x < p k then (1 : ℝ) else 0) =
            (Set.Iio (p k)).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
          funext x; simp [Set.indicator_apply]
        rw [this, integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_one]
        exact uniformMeasure_zero_one_real_Iio (hp k) (hp1 k)
      have hfi : ∫ x, f i x ∂μU = p i := by simp only [f, ↓reduceIte]; exact hint_one i
      have hfj : ∫ x, f j x ∂μU = p j := by
        simp only [f, Ne.symm hij, ↓reduceIte]; exact hint_one j
      rw [hfi, hfj]
  simp_rw [hpair]
  have hsum_le : ∑ i : Fin m, ∑ j : Fin m, (if i = j then p i else p i * p j) ≤
      ∑ i : Fin m, ∑ j : Fin m, ((if i = j then p i else 0) + p i * p j) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs
    · have : 0 ≤ p i * p j := mul_nonneg (hp i) (hp j); linarith
    · simp
  refine hsum_le.trans_eq ?_
  have hdiag (i : Fin m) : ∑ j : Fin m, ((if i = j then p i else 0) + p i * p j) =
      p i + ∑ j : Fin m, p i * p j := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp
  simp_rw [hdiag]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul_sum, ← sq]

/-- Pointwise surrogate approximation for bounded-weight finite-$n$ conditional PGFs. -/
private lemma abs_condPGF_sub_exp_le {P₂ : Measure ℝ} [IsProbabilityMeasure P₂]
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hP₂0 : P₂ (Set.Iio 0) = 0) (hP₂K : P₂ (Set.Ioi K) = 0)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hMK : M * K ≤ Real.sqrt ((n : ℝ) * (m : ℝ)))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {x : Fin m → ℝ} {y₀ : ℝ} {u₀ : Fin m → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) M) :
    let b₁ : ℝ := ∫ y : ℝ, y ∂P₂
    let c : ℝ := ((n - 1 : ℕ) : ℝ) * (1 - t) * b₁ / Real.sqrt ((n : ℝ) * (m : ℝ))
    let linSum : ℝ :=
      ∑ i : Fin m, if u₀ i < inhomogeneousEdgeProb (x i) y₀ n m then x i else 0
    let actCount : ℝ :=
      ∑ i : Fin m, if u₀ i < inhomogeneousEdgeProb (x i) y₀ n m then (1 : ℝ) else 0
    |(1 - (1 - t) * inhomogeneousRIGCondAdjProb P₂ n m x y₀ u₀) ^ (n - 1) -
        Real.exp (-(c * linSum))| ≤
      ((n : ℝ) / ((n : ℝ) * (m : ℝ))) * (2 * M ^ 2 * K ^ 2 * actCount ^ 2) := by
  intro b₁ c linSum actCount
  have h2_int : Integrable (fun y : ℝ ↦ y) P₂ :=
    Integrable.of_mem_Icc 0 K aemeasurable_id (ae_mem_Icc_of_null hP₂0 hP₂K)
  have hb₁_nn : 0 ≤ b₁ :=
    integral_nonneg_of_ae ((ae_mem_Icc_of_null hP₂0 hP₂K).mono fun _ h ↦ h.1)
  have hb₁_le : b₁ ≤ K := by
    calc b₁ ≤ ∫ _ : ℝ, K ∂P₂ :=
          integral_mono_ae h2_int (integrable_const K)
            ((ae_mem_Icc_of_null hP₂0 hP₂K).mono fun _ h ↦ h.2)
      _ = K := by simp
  have hnm_pos : 0 < (n : ℝ) * (m : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm)
  have hsq_pos : 0 < Real.sqrt ((n : ℝ) * (m : ℝ)) := Real.sqrt_pos.mpr hnm_pos
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  set q : ℝ := inhomogeneousRIGCondAdjProb P₂ n m x y₀ u₀
  have hq := inhomogeneousRIGCondAdjProb_mem_Icc hP₂0 n m (fun i ↦ (hx i).1) y₀ u₀
  have hu0 : 0 ≤ (1 - t) * q := mul_nonneg (by linarith) hq.1
  have hu1 : (1 - t) * q ≤ 1 := by nlinarith [hq.2]
  have hstep1 := abs_one_sub_pow_sub_exp_le hu0 hu1 (n - 1)
  let A : Finset (Fin m) := Finset.univ.filter fun i ↦ u₀ i < inhomogeneousEdgeProb (x i) y₀ n m
  have hA_card : (A.card : ℝ) = actCount := by
    dsimp only [A, actCount]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hlin_eq_A : linSum = ∑ i ∈ A, x i := by
    dsimp only [linSum, A]; rw [Finset.sum_filter]
  have hlin_le : linSum ≤ M * actCount := by
    calc linSum = ∑ i ∈ A, x i := hlin_eq_A
      _ ≤ ∑ _i ∈ A, M := Finset.sum_le_sum fun i _ ↦ (hx i).2
      _ = (A.card : ℝ) * M := by simp
      _ = M * actCount := by rw [hA_card]; ring
  have hlin_nn : 0 ≤ linSum := by
    rw [hlin_eq_A]; exact Finset.sum_nonneg fun i _ ↦ (hx i).1
  have hint_q : Integrable (fun y : ℝ ↦ 1 - ∏ i : Fin m,
      if u₀ i < inhomogeneousEdgeProb (x i) y₀ n m then
        1 - inhomogeneousEdgeProb (x i) y n m
      else 1) P₂ := by
    refine Integrable.of_mem_Icc 0 1 ?_ ((ae_mem_Icc_of_null hP₂0 hP₂K).mono fun y hy ↦ ?_)
    · refine (measurable_const.sub (Finset.measurable_prod Finset.univ fun i _ ↦ ?_)).aemeasurable
      by_cases hi : u₀ i < inhomogeneousEdgeProb (x i) y₀ n m
      · simp only [hi, ↓reduceIte]
        exact measurable_const.sub ((measurable_inhomogeneousEdgeProb n m).comp
          (measurable_const.prodMk measurable_id))
      · simp only [hi, ↓reduceIte]; exact measurable_const
    · have hnn : 0 ≤ ∏ i : Fin m,
          if u₀ i < inhomogeneousEdgeProb (x i) y₀ n m then
            1 - inhomogeneousEdgeProb (x i) y n m
          else 1 := Finset.prod_nonneg fun i _ ↦ by
        split_ifs
        · exact sub_nonneg.mpr (inhomogeneousEdgeProb_le_one _ _ _ _)
        · exact zero_le_one
      have hle : ∏ i : Fin m,
          (if u₀ i < inhomogeneousEdgeProb (x i) y₀ n m then
            1 - inhomogeneousEdgeProb (x i) y n m
          else 1) ≤ 1 := Finset.prod_le_one₀
        (fun i _ ↦ by
          split_ifs
          · exact sub_nonneg.mpr (inhomogeneousEdgeProb_le_one _ _ _ _)
          · exact zero_le_one)
        (fun i _ ↦ by
          split_ifs
          · linarith [inhomogeneousEdgeProb_nonneg (hx i).1 hy.1 (n := n) (m := m)]
          · exact le_rfl)
      exact ⟨by linarith, by linarith⟩
  have hsum_lin (y : ℝ) :
      ∑ i ∈ A, x i * y / Real.sqrt ((n : ℝ) * (m : ℝ)) =
        (y / Real.sqrt ((n : ℝ) * (m : ℝ))) * linSum := by
    rw [hlin_eq_A, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hq_le_lin : q ≤ b₁ / Real.sqrt ((n : ℝ) * (m : ℝ)) * linSum := by
    have hbound_y : ∀ᵐ y ∂P₂,
        (1 - ∏ i : Fin m,
          if u₀ i < inhomogeneousEdgeProb (x i) y₀ n m then
            1 - inhomogeneousEdgeProb (x i) y n m
          else 1) ≤ (y / Real.sqrt ((n : ℝ) * (m : ℝ))) * linSum :=
      (ae_mem_Icc_of_null hP₂0 hP₂K).mono fun y hy ↦ by
        have hprod_A : ∏ i : Fin m,
            (if u₀ i < inhomogeneousEdgeProb (x i) y₀ n m then
              1 - inhomogeneousEdgeProb (x i) y n m
            else 1) = ∏ i ∈ A, (1 - inhomogeneousEdgeProb (x i) y n m) := by
          rw [Finset.prod_filter]
        rw [hprod_A]
        have hle1 := one_sub_prod_le_sum A
          (fun i _ ↦ inhomogeneousEdgeProb_nonneg (hx i).1 hy.1)
          (fun i _ ↦ inhomogeneousEdgeProb_le_one (x i) y n m)
        refine hle1.trans ?_
        rw [← hsum_lin y]
        exact Finset.sum_le_sum fun i _ ↦ inhomogeneousEdgeProb_le_mul_div_sqrt (x i) y n m
    calc q ≤ ∫ y : ℝ, (y / Real.sqrt ((n : ℝ) * (m : ℝ))) * linSum ∂P₂ :=
          integral_mono_ae hint_q ((h2_int.div_const _).mul_const _) hbound_y
      _ = b₁ / Real.sqrt ((n : ℝ) * (m : ℝ)) * linSum := by
          rw [integral_mul_const, integral_div]
  have hq_diff : |q - b₁ / Real.sqrt ((n : ℝ) * (m : ℝ)) * linSum| ≤
      M ^ 2 * K ^ 2 * actCount ^ 2 / ((n : ℝ) * (m : ℝ)) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hq_le_lin)]
    have hlower_y : ∀ᵐ y ∂P₂,
        (y / Real.sqrt ((n : ℝ) * (m : ℝ))) * linSum -
          M ^ 2 * K ^ 2 * actCount ^ 2 / ((n : ℝ) * (m : ℝ)) ≤
        1 - ∏ i : Fin m,
          if u₀ i < inhomogeneousEdgeProb (x i) y₀ n m then
            1 - inhomogeneousEdgeProb (x i) y n m
          else 1 := (ae_mem_Icc_of_null hP₂0 hP₂K).mono fun y hy ↦ by
      have hprod_A : ∏ i : Fin m,
          (if u₀ i < inhomogeneousEdgeProb (x i) y₀ n m then
            1 - inhomogeneousEdgeProb (x i) y n m
          else 1) = ∏ i ∈ A, (1 - inhomogeneousEdgeProb (x i) y n m) := by
        rw [Finset.prod_filter]
      rw [hprod_A]
      have hge := sum_sub_sq_le_one_sub_prod A
        (fun i _ ↦ inhomogeneousEdgeProb_nonneg (hx i).1 hy.1)
        (fun i _ ↦ inhomogeneousEdgeProb_le_one (x i) y n m)
      have hsum_exact : ∑ i ∈ A, inhomogeneousEdgeProb (x i) y n m =
          (y / Real.sqrt ((n : ℝ) * (m : ℝ))) * linSum := by
        have h1 : ∀ i ∈ A, inhomogeneousEdgeProb (x i) y n m =
            x i * y / Real.sqrt ((n : ℝ) * (m : ℝ)) := fun i _ ↦ by
          rw [inhomogeneousEdgeProb_def]
          exact min_eq_right ((div_le_one hsq_pos).mpr
            ((mul_le_mul (hx i).2 hy.2 hy.1 hM).trans hMK))
        rw [Finset.sum_congr rfl h1, hsum_lin y]
      have hsq_le : ((y / Real.sqrt ((n : ℝ) * (m : ℝ))) * linSum) ^ 2 ≤
          M ^ 2 * K ^ 2 * actCount ^ 2 / ((n : ℝ) * (m : ℝ)) := by
        have h1 : (y / Real.sqrt ((n : ℝ) * (m : ℝ))) * linSum ≤
            K * M * actCount / Real.sqrt ((n : ℝ) * (m : ℝ)) := by
          have h2 : y * linSum ≤ K * (M * actCount) := mul_le_mul hy.2 hlin_le hlin_nn hK
          calc (y / Real.sqrt ((n : ℝ) * (m : ℝ))) * linSum
              = (y * linSum) / Real.sqrt ((n : ℝ) * (m : ℝ)) := by ring
            _ ≤ (K * (M * actCount)) / Real.sqrt ((n : ℝ) * (m : ℝ)) :=
                div_le_div_of_nonneg_right h2 hsq_pos.le
            _ = K * M * actCount / Real.sqrt ((n : ℝ) * (m : ℝ)) := by ring
        have hnn : 0 ≤ (y / Real.sqrt ((n : ℝ) * (m : ℝ))) * linSum :=
          mul_nonneg (div_nonneg hy.1 hsq_pos.le) hlin_nn
        calc ((y / Real.sqrt ((n : ℝ) * (m : ℝ))) * linSum) ^ 2
            ≤ (K * M * actCount / Real.sqrt ((n : ℝ) * (m : ℝ))) ^ 2 := by nlinarith
          _ = M ^ 2 * K ^ 2 * actCount ^ 2 / ((n : ℝ) * (m : ℝ)) := by
              rw [div_pow, Real.sq_sqrt hnm_pos.le]; ring
      rw [hsum_exact] at hge
      linarith
    have hint_l : Integrable (fun y : ℝ ↦ (y / Real.sqrt ((n : ℝ) * (m : ℝ))) * linSum -
        M ^ 2 * K ^ 2 * actCount ^ 2 / ((n : ℝ) * (m : ℝ))) P₂ :=
      ((h2_int.div_const _).mul_const _).sub (integrable_const _)
    have hmono := integral_mono_ae hint_l hint_q hlower_y
    rw [integral_sub ((h2_int.div_const _).mul_const _) (integrable_const _),
      integral_mul_const, integral_div, integral_const, probReal_univ, one_smul] at hmono
    change b₁ / Real.sqrt ((n : ℝ) * (m : ℝ)) * linSum -
        M ^ 2 * K ^ 2 * actCount ^ 2 / ((n : ℝ) * (m : ℝ)) ≤ q at hmono
    linarith
  have hexp_lip : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
    intro a b ha hb
    wlog hab : a ≤ b generalizing a b
    · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
    have hle : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hab)
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonpos (sub_nonpos.mpr hab)]
    have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by linarith [Real.add_one_le_exp (-(b - a))]
    have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    have h4 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
    nlinarith
  have hstep2 : |Real.exp (-(((n - 1 : ℕ) : ℝ) * ((1 - t) * q))) - Real.exp (-(c * linSum))| ≤
      ((n - 1 : ℕ) : ℝ) * (1 - t) * (M ^ 2 * K ^ 2 * actCount ^ 2 / ((n : ℝ) * (m : ℝ))) := by
    have ha_nn : 0 ≤ ((n - 1 : ℕ) : ℝ) * ((1 - t) * q) := by positivity
    have hb_nn : 0 ≤ c * linSum := mul_nonneg hc_nn hlin_nn
    have harg_eq : ((n - 1 : ℕ) : ℝ) * ((1 - t) * q) - c * linSum =
        ((n - 1 : ℕ) : ℝ) * (1 - t) * (q - b₁ / Real.sqrt ((n : ℝ) * (m : ℝ)) * linSum) := by
      dsimp only [c]; ring
    calc |Real.exp (-(((n - 1 : ℕ) : ℝ) * ((1 - t) * q))) - Real.exp (-(c * linSum))|
        ≤ |((n - 1 : ℕ) : ℝ) * ((1 - t) * q) - c * linSum| := hexp_lip ha_nn hb_nn
      _ = ((n - 1 : ℕ) : ℝ) * (1 - t) * |q - b₁ / Real.sqrt ((n : ℝ) * (m : ℝ)) * linSum| := by
          rw [harg_eq, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ((n - 1 : ℕ) : ℝ) * (1 - t) * (M ^ 2 * K ^ 2 * actCount ^ 2 / ((n : ℝ) * (m : ℝ))) := by
          gcongr
  have hq_sq : ((1 - t) * q) ^ 2 ≤ M ^ 2 * K ^ 2 * actCount ^ 2 / ((n : ℝ) * (m : ℝ)) := by
    have h1 : (1 - t) * q ≤ K * M * actCount / Real.sqrt ((n : ℝ) * (m : ℝ)) := by
      have hlin_bound : b₁ / Real.sqrt ((n : ℝ) * (m : ℝ)) * linSum ≤
          K * M * actCount / Real.sqrt ((n : ℝ) * (m : ℝ)) := by
        calc b₁ / Real.sqrt ((n : ℝ) * (m : ℝ)) * linSum
            = (b₁ * linSum) / Real.sqrt ((n : ℝ) * (m : ℝ)) := by ring
          _ ≤ (K * (M * actCount)) / Real.sqrt ((n : ℝ) * (m : ℝ)) :=
              div_le_div_of_nonneg_right (mul_le_mul hb₁_le hlin_le hlin_nn hK) hsq_pos.le
          _ = K * M * actCount / Real.sqrt ((n : ℝ) * (m : ℝ)) := by ring
      have h2 : (1 - t) * q ≤ q := by nlinarith [hq.1]
      exact h2.trans (hq_le_lin.trans hlin_bound)
    calc ((1 - t) * q) ^ 2 ≤ (K * M * actCount / Real.sqrt ((n : ℝ) * (m : ℝ))) ^ 2 := by
          nlinarith
      _ = M ^ 2 * K ^ 2 * actCount ^ 2 / ((n : ℝ) * (m : ℝ)) := by
          rw [div_pow, Real.sq_sqrt hnm_pos.le]; ring
  have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hterm1 : |(1 - (1 - t) * q) ^ (n - 1) - Real.exp (-(((n - 1 : ℕ) : ℝ) * ((1 - t) * q)))| ≤
      (n : ℝ) * (M ^ 2 * K ^ 2 * actCount ^ 2 / ((n : ℝ) * (m : ℝ))) :=
    hstep1.trans (mul_le_mul hn1_le hq_sq (sq_nonneg _) (Nat.cast_nonneg _))
  have hterm2 : |Real.exp (-(((n - 1 : ℕ) : ℝ) * ((1 - t) * q))) - Real.exp (-(c * linSum))| ≤
      (n : ℝ) * (M ^ 2 * K ^ 2 * actCount ^ 2 / ((n : ℝ) * (m : ℝ))) := by
    have hcoef : ((n - 1 : ℕ) : ℝ) * (1 - t) ≤ (n : ℝ) := by
      have : ((n - 1 : ℕ) : ℝ) * (1 - t) ≤ ((n - 1 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith
    exact hstep2.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
  have htri := abs_sub_le ((1 - (1 - t) * q) ^ (n - 1))
    (Real.exp (-(((n - 1 : ℕ) : ℝ) * ((1 - t) * q)))) (Real.exp (-(c * linSum)))
  have hsum : (n : ℝ) * (M ^ 2 * K ^ 2 * actCount ^ 2 / ((n : ℝ) * (m : ℝ))) +
      (n : ℝ) * (M ^ 2 * K ^ 2 * actCount ^ 2 / ((n : ℝ) * (m : ℝ))) =
      ((n : ℝ) / ((n : ℝ) * (m : ℝ))) * (2 * M ^ 2 * K ^ 2 * actCount ^ 2) := by ring
  linarith

/-- Product factorization identity for the linearized exponential surrogate PGF. -/
private lemma integral_exp_linSum_eq {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {M K : ℝ} (hP₁0 : P₁ (Set.Iio 0) = 0) (hP₁M : P₁ (Set.Ioi M) = 0)
    (hP₂0 : P₂ (Set.Iio 0) = 0) (hP₂K : P₂ (Set.Ioi K) = 0)
    (n m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    let μU : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let μBase : Measure ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) :=
      (Measure.pi fun _ : Fin m ↦ P₁).prod (P₂.prod (Measure.pi fun _ : Fin m ↦ μU))
    ∫ p : (Fin m → ℝ) × ℝ × (Fin m → ℝ),
        Real.exp (-(c * ∑ i : Fin m,
          if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m then p.1 i else 0)) ∂μBase =
      ∫ y₀ : ℝ, (1 + ∫ x : ℝ, inhomogeneousEdgeProb x y₀ n m *
        (Real.exp (-(c * x)) - 1) ∂P₁) ^ m ∂P₂ := by
  intro μU μBase
  let μX : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ P₁
  let μU0 : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ μU
  let gExp : (Fin m → ℝ) × ℝ × (Fin m → ℝ) → ℝ := fun p ↦
    Real.exp (-(c * ∑ i : Fin m,
      if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m then p.1 i else 0))
  let toBase : ℝ × (Fin m → ℝ × ℝ) → (Fin m → ℝ) × ℝ × (Fin m → ℝ) :=
    fun w ↦ (fun i ↦ (w.2 i).1, w.1, fun i ↦ (w.2 i).2)
  have htoBase_meas : Measurable toBase := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
      (Measurable.prodMk measurable_fst (measurable_pi_iff.mpr fun i ↦ ?_))
    · exact measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
    · exact measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)
  have htoBase_mp : MeasurePreserving toBase
      (P₂.prod (Measure.pi fun _ : Fin m ↦ P₁.prod μU)) μBase := by
    refine ⟨htoBase_meas, ?_⟩
    let splitXU : (Fin m → ℝ × ℝ) → (Fin m → ℝ) × (Fin m → ℝ) :=
      fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
    have hsplit : MeasurePreserving splitXU
        (Measure.pi fun _ : Fin m ↦ P₁.prod μU) (μX.prod μU0) :=
      measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m) (fun _ ↦ P₁) (fun _ ↦ μU)
    let rearr : ℝ × ((Fin m → ℝ) × (Fin m → ℝ)) → (Fin m → ℝ) × ℝ × (Fin m → ℝ) :=
      fun a ↦ (a.2.1, a.1, a.2.2)
    have hrearr_mp : MeasurePreserving rearr (P₂.prod (μX.prod μU0)) μBase := by
      have h1 := (Measure.measurePreserving_swap (μ := P₂) (ν := μX)).prod
        (MeasurePreserving.id μU0)
      have h2 := (measurePreserving_prodAssoc P₂ μX μU0).symm
      have h3 := measurePreserving_prodAssoc μX P₂ μU0
      have hcomp : rearr =
          (MeasurableEquiv.prodAssoc (α := Fin m → ℝ) (β := ℝ) (γ := Fin m → ℝ)) ∘
          Prod.map Prod.swap id ∘
          (MeasurableEquiv.prodAssoc (α := ℝ) (β := Fin m → ℝ) (γ := Fin m → ℝ)).symm := by
        funext ⟨y, x, u⟩; rfl
      rw [hcomp]
      exact (h3.comp h1).comp h2
    have hcomp2 : toBase = rearr ∘ Prod.map id splitXU := by funext ⟨y, f⟩; rfl
    rw [hcomp2]
    exact (hrearr_mp.comp ((MeasurePreserving.id P₂).prod hsplit)).map_eq
  have hlin_meas : Measurable fun p : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦
      ∑ i : Fin m, if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m then p.1 i else 0 := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have h1 : Measurable fun p : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦
        inhomogeneousEdgeProb (p.1 i) p.2.1 n m :=
      (measurable_inhomogeneousEdgeProb n m).comp
        (show Measurable fun p : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦ (p.1 i, p.2.1) by fun_prop)
    exact Measurable.ite
      (measurableSet_lt
        (show Measurable fun p : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦ p.2.2 i by fun_prop) h1)
      (show Measurable fun p : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦ p.1 i by fun_prop)
      measurable_const
  have hgExp_meas : Measurable gExp := Real.measurable_exp.comp (hlin_meas.const_mul c).neg
  have hX_ae : ∀ᵐ p ∂μBase, ∀ i : Fin m, p.1 i ∈ Set.Icc (0 : ℝ) M := by
    have hsetX : MeasurableSet {x : Fin m → ℝ | ∀ i : Fin m, x i ∈ Set.Icc (0 : ℝ) M} := by
      have : {x : Fin m → ℝ | ∀ i : Fin m, x i ∈ Set.Icc (0 : ℝ) M} =
          ⋂ i : Fin m, (fun x : Fin m → ℝ ↦ x i) ⁻¹' Set.Icc 0 M := by ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage (measurable_pi_apply i)
    have hX : ∀ᵐ x ∂μX, ∀ i : Fin m, x i ∈ Set.Icc (0 : ℝ) M := by
      rw [ae_all_iff]
      intro i
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ P₁) i
      exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Icc).mp
        (hmp.map_eq.symm ▸ ae_mem_Icc_of_null hP₁0 hP₁M)
    exact (ae_map_iff measurable_fst.aemeasurable hsetX).mp
      ((measurePreserving_fst (μ := μX) (ν := P₂.prod μU0)).map_eq.symm ▸ hX)
  have hgExp_int : Integrable gExp μBase :=
    Integrable.of_bound hgExp_meas.aestronglyMeasurable 1 (hX_ae.mono fun p hpX ↦ by
      have hnn : 0 ≤ ∑ i : Fin m,
          if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m then p.1 i else 0 :=
        Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact (hpX i).1; exact le_rfl]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hnn)))
  change ∫ p, gExp p ∂μBase = _
  rw [← htoBase_mp.map_eq, integral_map htoBase_meas.aemeasurable
    (htoBase_mp.map_eq ▸ hgExp_meas.aestronglyMeasurable)]
  have hint_pull : Integrable (fun w : ℝ × (Fin m → ℝ × ℝ) ↦ gExp (toBase w))
      (P₂.prod (Measure.pi fun _ : Fin m ↦ P₁.prod μU)) :=
    htoBase_mp.integrable_comp_of_integrable hgExp_int
  rw [integral_prod _ hint_pull]
  refine integral_congr_ae ((ae_mem_Icc_of_null hP₂0 hP₂K).mono fun y₀ hy₀ ↦ ?_)
  let g : (ℝ × ℝ) → ℝ := fun xu ↦
    if xu.2 < inhomogeneousEdgeProb xu.1 y₀ n m then Real.exp (-(c * xu.1)) else 1
  have hprod_exp : (fun f : Fin m → ℝ × ℝ ↦ gExp (toBase (y₀, f))) =
      fun f ↦ ∏ i : Fin m, g (f i) := by
    funext f
    dsimp only [gExp, toBase, g]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  dsimp only
  rw [hprod_exp,
    integral_fintype_prod_eq_prod (fun _ : Fin m ↦ g) (μ := fun _ : Fin m ↦ P₁.prod μU),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  let h1 : ℝ × ℝ → ℝ := fun xu ↦
    if xu.2 < inhomogeneousEdgeProb xu.1 y₀ n m then Real.exp (-(c * xu.1)) else 1
  have hh1_meas : Measurable h1 :=
    Measurable.ite
      (measurableSet_lt measurable_snd
        ((measurable_inhomogeneousEdgeProb n m).comp
          (show Measurable fun xu : ℝ × ℝ ↦ (xu.1, y₀) by fun_prop)))
      (Real.measurable_exp.comp ((measurable_fst.const_mul c).neg))
      measurable_const
  have hh1_int : Integrable h1 (P₁.prod μU) := by
    have hae_x : ∀ᵐ xu ∂(P₁.prod μU), 0 ≤ xu.1 :=
      (ae_map_iff measurable_fst.aemeasurable
        (measurableSet_le measurable_const measurable_id)).mp
        ((measurePreserving_fst (μ := P₁) (ν := μU)).map_eq.symm ▸
          ((ae_mem_Icc_of_null hP₁0 hP₁M).mono fun _ h ↦ h.1))
    refine Integrable.of_bound hh1_meas.aestronglyMeasurable 1 (hae_x.mono fun xu hxu ↦ ?_)
    dsimp only [h1]
    split_ifs
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hxu))
    · simp
  rw [integral_prod h1 hh1_int]
  have hinner_u : ∀ᵐ x ∂P₁, ∫ u : ℝ, h1 (x, u) ∂μU =
      1 + inhomogeneousEdgeProb x y₀ n m * (Real.exp (-(c * x)) - 1) :=
    (ae_mem_Icc_of_null hP₁0 hP₁M).mono fun x hx ↦ by
      have hsplit : (fun u : ℝ ↦ h1 (x, u)) = fun u ↦
          1 + (Set.Iio (inhomogeneousEdgeProb x y₀ n m)).indicator
            (fun _ : ℝ ↦ Real.exp (-(c * x)) - 1) u := by
        funext u; simp only [h1, Set.indicator_apply, Set.mem_Iio]; split_ifs <;> ring
      rw [hsplit, integral_add (integrable_const (1 : ℝ))
          ((integrable_const _).indicator measurableSet_Iio),
        integral_const, probReal_univ, one_smul,
        integral_indicator_const _ measurableSet_Iio, smul_eq_mul,
        uniformMeasure_zero_one_real_Iio
          (inhomogeneousEdgeProb_nonneg hx.1 hy₀.1)
          (inhomogeneousEdgeProb_le_one x y₀ n m)]
  rw [integral_congr_ae hinner_u]
  have hint_term : Integrable (fun x : ℝ ↦
      inhomogeneousEdgeProb x y₀ n m * (Real.exp (-(c * x)) - 1)) P₁ := by
    have hm : Measurable fun x : ℝ ↦
        inhomogeneousEdgeProb x y₀ n m * (Real.exp (-(c * x)) - 1) :=
      ((measurable_inhomogeneousEdgeProb n m).comp
        (measurable_id.prodMk measurable_const)).mul
        ((Real.measurable_exp.comp ((measurable_id.const_mul c).neg)).sub measurable_const)
    refine Integrable.of_bound hm.aestronglyMeasurable 1
      ((ae_mem_Icc_of_null hP₁0 hP₁M).mono fun x hx ↦ ?_)
    have hp0 := inhomogeneousEdgeProb_nonneg hx.1 hy₀.1 (n := n) (m := m)
    have hp1 := inhomogeneousEdgeProb_le_one x y₀ n m
    have he1 : Real.exp (-(c * x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hx.1))
    have he0 : 0 < Real.exp (-(c * x)) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0, abs_of_nonpos (by linarith)]
    nlinarith
  rw [integral_add (integrable_const (1 : ℝ)) hint_term, integral_const, probReal_univ, one_smul]

/-- Sequential core of `tendsto_pgf_inhomogeneousRIGDegreeLaw_of_bounded` along `ℕ`. -/
private lemma tendsto_pgf_inhomogeneousRIGDegreeLaw_of_bounded_seq {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hP₁0 : P₁ (Set.Iio 0) = 0) (hP₁M : P₁ (Set.Ioi M) = 0)
    (hP₂0 : P₂ (Set.Iio 0) = 0) (hP₂K : P₂ (Set.Ioi K) = 0)
    {n m : ℕ → ℕ} (hn_pos : ∀ k, 0 < n k)
    (hn_top : Tendsto n atTop atTop)
    {β : ℝ} (hβ : 0 < β)
    (hβ_lim : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 β))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto
      (fun k ↦ TauCeti.Probability.pgf id
        (inhomogeneousRIGDegreeLaw P₁ P₂ (n k) (m k) ⟨0, hn_pos k⟩) t)
      atTop
      (𝓝 (TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw P₁ P₂ β) t)) := by
  have h1_int : Integrable (fun x : ℝ ↦ x) P₁ :=
    Integrable.of_mem_Icc 0 M aemeasurable_id (ae_mem_Icc_of_null hP₁0 hP₁M)
  have h2_int : Integrable (fun y : ℝ ↦ y) P₂ :=
    Integrable.of_mem_Icc 0 K aemeasurable_id (ae_mem_Icc_of_null hP₂0 hP₂K)
  set b₁ : ℝ := ∫ y : ℝ, y ∂P₂
  have hm_top : Tendsto m atTop atTop := by
    have hmul : Tendsto (fun k ↦ ((m k : ℝ) / (n k : ℝ)) * (n k : ℝ)) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop hβ hβ_lim (tendsto_natCast_atTop_atTop.comp hn_top)
    have hev : (fun k ↦ (m k : ℝ)) =ᶠ[atTop]
        fun k ↦ ((m k : ℝ) / (n k : ℝ)) * (n k : ℝ) :=
      Eventually.of_forall fun k ↦ by
        have hne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos k).ne'
        field_simp
    exact tendsto_natCast_atTop_iff.mp (hmul.congr' hev.symm)
  have hnm_top : Tendsto (fun k ↦ (n k : ℝ) * (m k : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_mul_atTop₀ (tendsto_natCast_atTop_atTop.comp hn_top)
      (tendsto_natCast_atTop_atTop.comp hm_top)
  have hsqrt_nm_top : Tendsto (fun k ↦ Real.sqrt ((n k : ℝ) * (m k : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hnm_top
  have hm_over_sqrt : Tendsto (fun k ↦ (m k : ℝ) / Real.sqrt ((n k : ℝ) * (m k : ℝ))) atTop
      (𝓝 (Real.sqrt β)) := by
    have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt ((m k : ℝ) / (n k : ℝ))) atTop
        (𝓝 (Real.sqrt β)) := (Real.continuous_sqrt.tendsto β).comp hβ_lim
    refine hsqrt_lim.congr' ?_
    filter_upwards [hm_top.eventually_gt_atTop 0] with k hm_pos
    have hm_nn : (0 : ℝ) ≤ (m k : ℝ) := Nat.cast_nonneg _
    have hn_nn : (0 : ℝ) ≤ (n k : ℝ) := Nat.cast_nonneg _
    rw [Real.sqrt_div hm_nn, Real.sqrt_mul hn_nn]
    have hsm_pos : 0 < Real.sqrt (m k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)
    have hsn_pos : 0 < Real.sqrt (n k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hn_pos k))
    have hmul : Real.sqrt (m k : ℝ) * Real.sqrt (m k : ℝ) = (m k : ℝ) := Real.mul_self_sqrt hm_nn
    field_simp [hsm_pos.ne', hsn_pos.ne']
    linarith
  let c : ℕ → ℝ := fun k ↦ ((n k - 1 : ℕ) : ℝ) * (1 - t) * b₁ / Real.sqrt ((n k : ℝ) * (m k : ℝ))
  let E : ℕ → ℝ := fun k ↦
    ∫ y₀ : ℝ, (1 + ∫ x : ℝ, inhomogeneousEdgeProb x y₀ (n k) (m k) *
      (Real.exp (-(c k * x)) - 1) ∂P₁) ^ (m k) ∂P₂
  have hb₁_nn : 0 ≤ b₁ :=
    integral_nonneg_of_ae ((ae_mem_Icc_of_null hP₂0 hP₂K).mono fun _ h ↦ h.1)
  have hdiff_zero : Tendsto (fun k ↦
      TauCeti.Probability.pgf id
        (inhomogeneousRIGDegreeLaw P₁ P₂ (n k) (m k) ⟨0, hn_pos k⟩) t - E k) atTop (𝓝 0) := by
    let μU : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    have hev_large : ∀ᶠ k in atTop,
        0 < m k ∧ M * K ≤ Real.sqrt ((n k : ℝ) * (m k : ℝ)) :=
      (hm_top.eventually_gt_atTop 0).and (hsqrt_nm_top.eventually_ge_atTop (M * K))
    have hev_bound : ∀ᶠ k in atTop,
        |TauCeti.Probability.pgf id
            (inhomogeneousRIGDegreeLaw P₁ P₂ (n k) (m k) ⟨0, hn_pos k⟩) t - E k| ≤
          ((n k : ℝ) / ((n k : ℝ) * (m k : ℝ))) *
            (2 * M ^ 2 * K ^ 2 *
              (((m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) +
                ((m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) ^ 2)) := by
      filter_upwards [hev_large] with k ⟨hm_pos, hMK_le⟩
      have hsq_pos : 0 < Real.sqrt ((n k : ℝ) * (m k : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (hn_pos k)) (Nat.cast_pos.mpr hm_pos))
      let μX : Measure (Fin (m k) → ℝ) := Measure.pi fun _ : Fin (m k) ↦ P₁
      let μU0 : Measure (Fin (m k) → ℝ) := Measure.pi fun _ : Fin (m k) ↦ μU
      let μBase : Measure ((Fin (m k) → ℝ) × ℝ × (Fin (m k) → ℝ)) := μX.prod (P₂.prod μU0)
      let gReal : (Fin (m k) → ℝ) × ℝ × (Fin (m k) → ℝ) → ℝ := fun p ↦
        (1 - (1 - t) * inhomogeneousRIGCondAdjProb P₂ (n k) (m k) p.1 p.2.1 p.2.2) ^ (n k - 1)
      let gExp : (Fin (m k) → ℝ) × ℝ × (Fin (m k) → ℝ) → ℝ := fun p ↦
        Real.exp (-(c k * ∑ i : Fin (m k),
          if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 (n k) (m k) then p.1 i else 0))
      let actCount : (Fin (m k) → ℝ) × ℝ × (Fin (m k) → ℝ) → ℝ := fun p ↦
        ∑ i : Fin (m k), if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 (n k) (m k)
          then (1 : ℝ) else 0
      have hc_nn : 0 ≤ c k := by dsimp only [c]; positivity
      have hpgf_eq := pgf_inhomogeneousRIGDegreeLaw_eq hP₁0 hP₂0 (hn_pos k) (m k) t
      have hE_eq := integral_exp_linSum_eq hP₁0 hP₁M hP₂0 hP₂K (n k) (m k) hc_nn
      have hX_ae : ∀ᵐ x ∂μX, ∀ i : Fin (m k), x i ∈ Set.Icc (0 : ℝ) M := by
        rw [ae_all_iff]
        intro i
        have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin (m k) ↦ P₁) i
        exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Icc).mp
          (hmp.map_eq.symm ▸ ae_mem_Icc_of_null hP₁0 hP₁M)
      have hae_base : ∀ᵐ p ∂μBase, ∀ i : Fin (m k), p.1 i ∈ Set.Icc (0 : ℝ) M := by
        have hsetX : MeasurableSet
            {x : Fin (m k) → ℝ | ∀ i : Fin (m k), x i ∈ Set.Icc (0 : ℝ) M} := by
          have : {x : Fin (m k) → ℝ | ∀ i : Fin (m k), x i ∈ Set.Icc (0 : ℝ) M} =
              ⋂ i : Fin (m k), (fun x : Fin (m k) → ℝ ↦ x i) ⁻¹' Set.Icc 0 M := by ext x; simp
          rw [this]
          exact MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage (measurable_pi_apply i)
        exact (ae_map_iff measurable_fst.aemeasurable hsetX).mp
          ((measurePreserving_fst (μ := μX) (ν := P₂.prod μU0)).map_eq.symm ▸ hX_ae)
      have hgReal_int : Integrable gReal μBase := by
        have hm : Measurable gReal :=
          (measurable_const.sub (measurable_const.mul
            (measurable_inhomogeneousRIGCondAdjProb P₂ (n k) (m k)))).pow_const _
        refine Integrable.of_bound hm.aestronglyMeasurable 1 (hae_base.mono fun p hpX ↦ ?_)
        have hq := inhomogeneousRIGCondAdjProb_mem_Icc hP₂0 (n k) (m k)
          (fun i ↦ (hpX i).1) p.2.1 p.2.2
        have hu0 : 0 ≤ (1 - t) * inhomogeneousRIGCondAdjProb P₂ (n k) (m k) p.1 p.2.1 p.2.2 :=
          mul_nonneg (by linarith) hq.1
        have hu1 : (1 - t) * inhomogeneousRIGCondAdjProb P₂ (n k) (m k) p.1 p.2.1 p.2.2 ≤ 1 := by
          nlinarith [hq.2]
        rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
        exact pow_le_one₀ (by linarith) (by linarith)
      have hgExp_int : Integrable gExp μBase := by
        have hlin_meas : Measurable fun p : (Fin (m k) → ℝ) × ℝ × (Fin (m k) → ℝ) ↦
            ∑ i : Fin (m k), if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 (n k) (m k)
              then p.1 i else 0 := by
          refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
          have h1 : Measurable fun p : (Fin (m k) → ℝ) × ℝ × (Fin (m k) → ℝ) ↦
              inhomogeneousEdgeProb (p.1 i) p.2.1 (n k) (m k) :=
            (measurable_inhomogeneousEdgeProb (n k) (m k)).comp
              (show Measurable fun p : (Fin (m k) → ℝ) × ℝ × (Fin (m k) → ℝ) ↦
                (p.1 i, p.2.1) by fun_prop)
          exact Measurable.ite
            (measurableSet_lt (show Measurable fun p : (Fin (m k) → ℝ) × ℝ × (Fin (m k) → ℝ) ↦
              p.2.2 i by fun_prop) h1)
            (show Measurable fun p : (Fin (m k) → ℝ) × ℝ × (Fin (m k) → ℝ) ↦ p.1 i by fun_prop)
            measurable_const
        refine Integrable.of_bound
          (Real.measurable_exp.comp (hlin_meas.const_mul (c k)).neg).aestronglyMeasurable 1
          (hae_base.mono fun p hpX ↦ ?_)
        have hnn : 0 ≤ ∑ i : Fin (m k),
            if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 (n k) (m k) then p.1 i else 0 :=
          Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact (hpX i).1; exact le_rfl]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc_nn hnn))
      have hact_meas : Measurable actCount := by
        refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
        have h1 : Measurable fun p : (Fin (m k) → ℝ) × ℝ × (Fin (m k) → ℝ) ↦
            inhomogeneousEdgeProb (p.1 i) p.2.1 (n k) (m k) :=
          (measurable_inhomogeneousEdgeProb (n k) (m k)).comp
            (show Measurable fun p : (Fin (m k) → ℝ) × ℝ × (Fin (m k) → ℝ) ↦
              (p.1 i, p.2.1) by fun_prop)
        exact Measurable.ite
          (measurableSet_lt (show Measurable fun p : (Fin (m k) → ℝ) × ℝ × (Fin (m k) → ℝ) ↦
            p.2.2 i by fun_prop) h1)
          measurable_const measurable_const
      have hact_sq_int : Integrable (fun p ↦ actCount p ^ 2) μBase :=
        Integrable.of_bound (hact_meas.pow_const 2).aestronglyMeasurable ((m k : ℝ) ^ 2)
          (ae_of_all _ fun p ↦ by
            have h0 : 0 ≤ actCount p := Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
            have hle : actCount p ≤ (m k : ℝ) := by
              calc actCount p ≤ ∑ _i : Fin (m k), (1 : ℝ) :=
                    Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
                _ = (m k : ℝ) := by simp
            rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith)
      have hE_eq' : ∫ p, gExp p ∂μBase = E k :=
        integral_exp_linSum_eq hP₁0 hP₁M hP₂0 hP₂K (n k) (m k) hc_nn
      rw [hpgf_eq, ← hE_eq', ← integral_sub hgReal_int hgExp_int]
      have hpt : ∀ᵐ p ∂μBase, |gReal p - gExp p| ≤
          ((n k : ℝ) / ((n k : ℝ) * (m k : ℝ))) * (2 * M ^ 2 * K ^ 2 * actCount p ^ 2) :=
        hae_base.mono fun p hpX ↦
          abs_condPGF_sub_exp_le hM hK hP₂0 hP₂K (hn_pos k) hm_pos hMK_le ht0 ht1 hpX
      have hint_abs : |∫ p, (gReal p - gExp p) ∂μBase| ≤
          ((n k : ℝ) / ((n k : ℝ) * (m k : ℝ))) *
            (2 * M ^ 2 * K ^ 2 * ∫ p, actCount p ^ 2 ∂μBase) := by
        calc |∫ p, (gReal p - gExp p) ∂μBase|
            ≤ ∫ p, |gReal p - gExp p| ∂μBase := abs_integral_le_integral_abs
          _ ≤ ∫ p, ((n k : ℝ) / ((n k : ℝ) * (m k : ℝ))) *
                (2 * M ^ 2 * K ^ 2 * actCount p ^ 2) ∂μBase :=
              integral_mono_ae (hgReal_int.sub hgExp_int).abs
                ((hact_sq_int.const_mul _).const_mul _) hpt
          _ = ((n k : ℝ) / ((n k : ℝ) * (m k : ℝ))) *
                (2 * M ^ 2 * K ^ 2 * ∫ p, actCount p ^ 2 ∂μBase) := by
              rw [integral_const_mul, integral_const_mul]
      have hact_bound : ∫ p, actCount p ^ 2 ∂μBase ≤
          ((m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) +
            ((m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) ^ 2 := by
        rw [integral_prod _ hact_sq_int]
        have houter : ∀ᵐ x ∂μX,
            ∫ yu : ℝ × (Fin (m k) → ℝ), actCount (x, yu) ^ 2 ∂(P₂.prod μU0) ≤
              ((m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) +
                ((m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) ^ 2 :=
          hX_ae.mono fun x hx ↦ by
            have hint_yu : Integrable (fun yu : ℝ × (Fin (m k) → ℝ) ↦ actCount (x, yu) ^ 2)
                (P₂.prod μU0) :=
              Integrable.of_bound
                ((hact_meas.comp (measurable_const.prodMk measurable_id)).pow_const
                  2).aestronglyMeasurable
                ((m k : ℝ) ^ 2) (ae_of_all _ fun yu ↦ by
                  have h0 : 0 ≤ actCount (x, yu) :=
                    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
                  have hle : actCount (x, yu) ≤ (m k : ℝ) := by
                    calc actCount (x, yu) ≤ ∑ _i : Fin (m k), (1 : ℝ) :=
                          Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
                      _ = (m k : ℝ) := by simp
                  rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith)
            rw [integral_prod _ hint_yu]
            have hinner_y : ∀ᵐ y₀ ∂P₂, ∫ u₀ : Fin (m k) → ℝ, actCount (x, y₀, u₀) ^ 2 ∂μU0 ≤
                ((m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) +
                  ((m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) ^ 2 :=
              (ae_mem_Icc_of_null hP₂0 hP₂K).mono fun y₀ hy₀ ↦ by
                have h1 := integral_indicator_sq_le
                  (p := fun i ↦ inhomogeneousEdgeProb (x i) y₀ (n k) (m k))
                  (fun i ↦ inhomogeneousEdgeProb_nonneg (hx i).1 hy₀.1)
                  (fun i ↦ inhomogeneousEdgeProb_le_one (x i) y₀ (n k) (m k))
                have hsum_le : ∑ i : Fin (m k), inhomogeneousEdgeProb (x i) y₀ (n k) (m k) ≤
                    (m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ)) := by
                  calc ∑ i : Fin (m k), inhomogeneousEdgeProb (x i) y₀ (n k) (m k)
                      ≤ ∑ _i : Fin (m k), (M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) :=
                        Finset.sum_le_sum fun i _ ↦
                          (inhomogeneousEdgeProb_le_mul_div_sqrt (x i) y₀ (n k) (m k)).trans
                            (div_le_div_of_nonneg_right
                              (mul_le_mul (hx i).2 hy₀.2 hy₀.1 hM) hsq_pos.le)
                    _ = (m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ)) := by
                        simp [mul_div_assoc, mul_assoc]
                have hsum_nn : 0 ≤ ∑ i : Fin (m k), inhomogeneousEdgeProb (x i) y₀ (n k) (m k) :=
                  Finset.sum_nonneg fun i _ ↦ inhomogeneousEdgeProb_nonneg (hx i).1 hy₀.1
                have hsq : (∑ i : Fin (m k), inhomogeneousEdgeProb (x i) y₀ (n k) (m k)) ^ 2 ≤
                    ((m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) ^ 2 := by nlinarith
                exact h1.trans (add_le_add hsum_le hsq)
            calc ∫ y₀ : ℝ, (∫ u₀ : Fin (m k) → ℝ, actCount (x, y₀, u₀) ^ 2 ∂μU0) ∂P₂
                ≤ ∫ _y₀ : ℝ, (((m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) +
                    ((m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) ^ 2) ∂P₂ :=
                  integral_mono_ae hint_yu.integral_prod_left (integrable_const _) hinner_y
              _ = _ := by simp
        calc ∫ x : Fin (m k) → ℝ,
                (∫ yu : ℝ × (Fin (m k) → ℝ), actCount (x, yu) ^ 2 ∂(P₂.prod μU0)) ∂μX
            ≤ ∫ _x : Fin (m k) → ℝ, (((m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) +
                ((m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) ^ 2) ∂μX :=
              integral_mono_ae hact_sq_int.integral_prod_left (integrable_const _) houter
          _ = _ := by simp
      refine hint_abs.trans ?_
      gcongr
    have hrhs_tend : Tendsto (fun k ↦
        ((n k : ℝ) / ((n k : ℝ) * (m k : ℝ))) *
          (2 * M ^ 2 * K ^ 2 *
            (((m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) +
              ((m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) ^ 2))) atTop (𝓝 0) := by
      have hinv_m : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) * (m k : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ ((m k : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm_top)
        refine h1.congr' (Eventually.of_forall fun k ↦ ?_)
        have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos k).ne'
        field_simp
      have hterm : Tendsto (fun k ↦ (m k : ℝ) * M * K / Real.sqrt ((n k : ℝ) * (m k : ℝ))) atTop
          (𝓝 (Real.sqrt β * (M * K))) :=
        (hm_over_sqrt.mul_const (M * K)).congr fun k ↦ by ring
      have hfac := (hterm.add (hterm.pow 2)).const_mul (2 * M ^ 2 * K ^ 2)
      simpa using hinv_m.mul hfac
    exact squeeze_zero_norm' (hev_bound.mono fun k hk ↦ by simpa [Real.norm_eq_abs] using hk)
      hrhs_tend
  have hE_tend : Tendsto E atTop
      (𝓝 (TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw P₁ P₂ β) t)) := by
    rw [pgf_inhomogeneousRIGLimitLaw hP₁0 hP₂0 h1_int h2_int hβ ht0.le ht1.le]
    have hc_tend : Tendsto c atTop (𝓝 ((1 - t) * b₁ / Real.sqrt β)) := by
      have h1 : Tendsto (fun k ↦ ((n k - 1 : ℕ) : ℝ) / Real.sqrt ((n k : ℝ) * (m k : ℝ))) atTop
          (𝓝 (1 / Real.sqrt β)) := by
        have hsub : Tendsto (fun k ↦ ((n k - 1 : ℕ) : ℝ) / (n k : ℝ)) atTop (𝓝 1) := by
          have hinv : Tendsto (fun k ↦ (1 : ℝ) - ((n k : ℝ))⁻¹) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.comp hn_top))
          rw [sub_zero] at hinv
          refine hinv.congr' (Eventually.of_forall fun k ↦ ?_)
          dsimp only
          have hle : 1 ≤ n k := hn_pos k
          rw [Nat.cast_sub hle, Nat.cast_one]
          have hne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos k).ne'
          field_simp
        have hinv_sqrt : Tendsto (fun k ↦ (Real.sqrt ((m k : ℝ) / (n k : ℝ)))⁻¹) atTop
            (𝓝 ((Real.sqrt β)⁻¹)) :=
          ((Real.continuous_sqrt.tendsto β).comp hβ_lim).inv₀ (Real.sqrt_pos.mpr hβ).ne'
        have hprod := hsub.mul hinv_sqrt
        rw [one_mul, ← one_div] at hprod
        refine hprod.congr' ?_
        filter_upwards [hm_top.eventually_gt_atTop 0] with k hm_pos
        have hn_pos' : 0 < (n k : ℝ) := Nat.cast_pos.mpr (hn_pos k)
        have hm_pos' : 0 < (m k : ℝ) := Nat.cast_pos.mpr hm_pos
        rw [Real.sqrt_div hm_pos'.le, Real.sqrt_mul hn_pos'.le]
        have hsn : Real.sqrt (n k : ℝ) * Real.sqrt (n k : ℝ) = (n k : ℝ) :=
          Real.mul_self_sqrt hn_pos'.le
        have hsn_ne : Real.sqrt (n k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos').ne'
        have hsm_ne : Real.sqrt (m k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos').ne'
        field_simp [hn_pos'.ne', hsn_ne, hsm_ne]
        nlinarith [hsn]
      have h2 := h1.mul_const ((1 - t) * b₁)
      have hlim : 1 / Real.sqrt β * ((1 - t) * b₁) = (1 - t) * b₁ / Real.sqrt β := by ring
      rw [hlim] at h2
      exact h2.congr fun k ↦ by dsimp only [c]; ring
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      (fun k ↦ by
        have hm_in : Measurable fun y₀ : ℝ ↦ ∫ x : ℝ,
            inhomogeneousEdgeProb x y₀ (n k) (m k) * (Real.exp (-(c k * x)) - 1) ∂P₁ := by
          have hm2 : Measurable fun p : ℝ × ℝ ↦
              inhomogeneousEdgeProb p.2 p.1 (n k) (m k) * (Real.exp (-(c k * p.2)) - 1) :=
            ((measurable_inhomogeneousEdgeProb (n k) (m k)).comp measurable_swap).mul
              ((Real.measurable_exp.comp ((measurable_snd.const_mul (c k)).neg)).sub
                measurable_const)
          exact hm2.stronglyMeasurable.integral_prod_right.measurable
        exact (measurable_const.add hm_in).pow_const (m k) |>.aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun k ↦ (ae_mem_Icc_of_null hP₂0 hP₂K).mono fun y₀ hy₀ ↦ by
        have hc_nn : 0 ≤ c k := by dsimp only [c]; positivity
        have hsub_le : ∀ᵐ x ∂P₁, inhomogeneousEdgeProb x y₀ (n k) (m k) *
            (Real.exp (-(c k * x)) - 1) ∈ Set.Icc (-1 : ℝ) 0 :=
          (ae_mem_Icc_of_null hP₁0 hP₁M).mono fun x hx ↦ by
            have hp0 := inhomogeneousEdgeProb_nonneg hx.1 hy₀.1 (n := n k) (m := m k)
            have hp1 := inhomogeneousEdgeProb_le_one x y₀ (n k) (m k)
            have he1 : Real.exp (-(c k * x)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc_nn hx.1))
            have he0 : 0 < Real.exp (-(c k * x)) := Real.exp_pos _
            exact ⟨by nlinarith, by nlinarith⟩
        have hint_x : Integrable (fun x : ℝ ↦
            inhomogeneousEdgeProb x y₀ (n k) (m k) * (Real.exp (-(c k * x)) - 1)) P₁ := by
          have hm : Measurable fun x : ℝ ↦
              inhomogeneousEdgeProb x y₀ (n k) (m k) * (Real.exp (-(c k * x)) - 1) :=
            ((measurable_inhomogeneousEdgeProb (n k) (m k)).comp
              (measurable_id.prodMk measurable_const)).mul
              ((Real.measurable_exp.comp ((measurable_id.const_mul (c k)).neg)).sub
                measurable_const)
          exact Integrable.of_mem_Icc (-1) 0 hm.aemeasurable hsub_le
        have hI_nonpos : ∫ x : ℝ,
            inhomogeneousEdgeProb x y₀ (n k) (m k) * (Real.exp (-(c k * x)) - 1) ∂P₁ ≤ 0 :=
          integral_nonpos_of_ae (hsub_le.mono fun _ h ↦ h.2)
        have hI_ge : -1 ≤ ∫ x : ℝ,
            inhomogeneousEdgeProb x y₀ (n k) (m k) * (Real.exp (-(c k * x)) - 1) ∂P₁ := by
          calc (-1 : ℝ) = ∫ _ : ℝ, (-1 : ℝ) ∂P₁ := by simp
            _ ≤ _ := integral_mono_ae (integrable_const _) hint_x (hsub_le.mono fun _ h ↦ h.1)
        rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
        exact pow_le_one₀ (by linarith) (by linarith))
      ((ae_mem_Icc_of_null hP₂0 hP₂K).mono fun y₀ hy₀ ↦ ?_)
    set L : ℝ := y₀ * Real.sqrt β *
      ∫ x : ℝ, x * (Real.exp ((t - 1) * x * b₁ / Real.sqrt β) - 1) ∂P₁
    let a : ℕ → ℝ := fun k ↦ (m k : ℝ) *
      ∫ x : ℝ, inhomogeneousEdgeProb x y₀ (n k) (m k) * (Real.exp (-(c k * x)) - 1) ∂P₁
    have ha_tend : Tendsto a atTop (𝓝 L) := by
      have hint_tend : Tendsto (fun k ↦ ∫ x : ℝ, x * (Real.exp (-(c k * x)) - 1) ∂P₁) atTop
          (𝓝 (∫ x : ℝ, x * (Real.exp ((t - 1) * x * b₁ / Real.sqrt β) - 1) ∂P₁)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ M)
          (fun k ↦ (by fun_prop : Measurable fun x : ℝ ↦
            x * (Real.exp (-(c k * x)) - 1)).aestronglyMeasurable)
          (integrable_const M)
          (fun k ↦ (ae_mem_Icc_of_null hP₁0 hP₁M).mono fun x hx ↦ by
            have hc_nn : 0 ≤ c k := by dsimp only [c]; positivity
            have he1 : Real.exp (-(c k * x)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc_nn hx.1))
            have he0 : 0 < Real.exp (-(c k * x)) := Real.exp_pos _
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1, abs_of_nonpos (by linarith)]
            nlinarith [hx.2])
          (ae_of_all _ fun x ↦ by
            have harg : -(((1 - t) * b₁ / Real.sqrt β) * x) =
                (t - 1) * x * b₁ / Real.sqrt β := by ring
            rw [← harg]
            exact tendsto_const_nhds.mul
              (((Real.continuous_exp.tendsto _).comp ((hc_tend.mul_const x).neg)).sub
                tendsto_const_nhds))
      have hprod_tend : Tendsto (fun k ↦ y₀ * ((m k : ℝ) / Real.sqrt ((n k : ℝ) * (m k : ℝ))) *
          ∫ x : ℝ, x * (Real.exp (-(c k * x)) - 1) ∂P₁) atTop (𝓝 L) :=
        (tendsto_const_nhds.mul hm_over_sqrt).mul hint_tend
      refine hprod_tend.congr' ?_
      filter_upwards [hsqrt_nm_top.eventually_ge_atTop (M * K), hm_top.eventually_gt_atTop 0] with
        k hMK_le hm_pos
      have hsq_pos : 0 < Real.sqrt ((n k : ℝ) * (m k : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (hn_pos k)) (Nat.cast_pos.mpr hm_pos))
      have hae_eq : (fun x : ℝ ↦
            inhomogeneousEdgeProb x y₀ (n k) (m k) * (Real.exp (-(c k * x)) - 1)) =ᵐ[P₁]
          fun x ↦ (y₀ / Real.sqrt ((n k : ℝ) * (m k : ℝ))) *
            (x * (Real.exp (-(c k * x)) - 1)) :=
        (ae_mem_Icc_of_null hP₁0 hP₁M).mono fun x hx ↦ by
          dsimp only
          have hp : inhomogeneousEdgeProb x y₀ (n k) (m k) =
              x * y₀ / Real.sqrt ((n k : ℝ) * (m k : ℝ)) := by
            rw [inhomogeneousEdgeProb_def]
            exact min_eq_right ((div_le_one hsq_pos).mpr
              ((mul_le_mul hx.2 hy₀.2 hy₀.1 hM).trans hMK_le))
          rw [hp]; ring
      dsimp only [a]
      rw [integral_congr_ae hae_eq, integral_const_mul]
      ring
    have hexp_tend : Tendsto (fun k ↦ Real.exp (a k)) atTop (𝓝 (Real.exp L)) :=
      (Real.continuous_exp.tendsto L).comp ha_tend
    have hpow_diff : Tendsto (fun k ↦
        (1 + ∫ x : ℝ, inhomogeneousEdgeProb x y₀ (n k) (m k) *
          (Real.exp (-(c k * x)) - 1) ∂P₁) ^ (m k) - Real.exp (a k)) atTop (𝓝 0) := by
      have ha_bdd : ∀ᶠ k in atTop, |a k| ≤ |L| + 1 := by
        filter_upwards [(Metric.tendsto_nhds.mp ha_tend) 1 zero_lt_one] with k hk
        rw [Real.dist_eq] at hk
        have := abs_sub_abs_le_abs_sub (a k) L
        linarith
      have hev_m : ∀ᶠ k in atTop,
          0 < m k ∧ |a k| ≤ |L| + 1 ∧ 2 * (|L| + 1) ≤ (m k : ℝ) :=
        (hm_top.eventually_gt_atTop 0).and
          (ha_bdd.and ((tendsto_natCast_atTop_atTop.comp hm_top).eventually_ge_atTop
            (2 * (|L| + 1))))
      have hev_bound : ∀ᶠ k in atTop,
          |(1 + ∫ x : ℝ, inhomogeneousEdgeProb x y₀ (n k) (m k) *
              (Real.exp (-(c k * x)) - 1) ∂P₁) ^ (m k) - Real.exp (a k)| ≤
            (|L| + 1) ^ 2 / (m k : ℝ) := by
        filter_upwards [hev_m] with k ⟨hm_pos, ha_le, hm_ge⟩
        have hm_pos' : 0 < (m k : ℝ) := Nat.cast_pos.mpr hm_pos
        set I : ℝ := ∫ x : ℝ, inhomogeneousEdgeProb x y₀ (n k) (m k) *
          (Real.exp (-(c k * x)) - 1) ∂P₁
        have hI_eq : I = a k / (m k : ℝ) := by
          have ha_eq : a k = (m k : ℝ) * I := rfl
          rw [ha_eq]; field_simp
        have hI_nonpos : I ≤ 0 := by
          have hc_nn : 0 ≤ c k := by dsimp only [c]; positivity
          refine integral_nonpos_of_ae ((ae_mem_Icc_of_null hP₁0 hP₁M).mono fun x hx ↦ ?_)
          exact mul_nonpos_of_nonneg_of_nonpos
            (inhomogeneousEdgeProb_nonneg hx.1 hy₀.1)
            (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc_nn hx.1))))
        have hI_abs : |I| ≤ 1 / 2 := by
          rw [hI_eq, abs_div, abs_of_pos hm_pos', div_le_iff₀ hm_pos']; linarith
        have h1I_nn : 0 ≤ 1 + I := by linarith [(abs_le.mp hI_abs).1]
        have h1I_le : 1 + I ≤ 1 := by linarith
        have hexp_nn : 0 ≤ Real.exp I := (Real.exp_pos _).le
        have hexp_le : Real.exp I ≤ 1 := Real.exp_le_one_iff.mpr hI_nonpos
        have hpow_exp : Real.exp (a k) = (Real.exp I) ^ (m k) := by
          rw [← Real.exp_nat_mul]
        rw [hpow_exp]
        calc |(1 + I) ^ (m k) - (Real.exp I) ^ (m k)|
            ≤ (m k : ℝ) * |(1 + I) - Real.exp I| :=
              abs_pow_sub_pow_le h1I_nn h1I_le hexp_nn hexp_le (m k)
          _ ≤ (m k : ℝ) * I ^ 2 :=
              mul_le_mul_of_nonneg_left (abs_one_add_sub_exp_le_sq hI_abs) hm_pos'.le
          _ = (a k) ^ 2 / (m k : ℝ) := by rw [hI_eq]; field_simp
          _ ≤ (|L| + 1) ^ 2 / (m k : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hm_pos'.le
              rw [← sq_abs (a k)]
              nlinarith [abs_nonneg (a k)]
      have hzero : Tendsto (fun k ↦ (|L| + 1) ^ 2 / (m k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm_top)
      exact squeeze_zero_norm' (hev_bound.mono fun k hk ↦ by simpa [Real.norm_eq_abs] using hk)
        hzero
    simpa only [sub_add_cancel, zero_add] using hpow_diff.add hexp_tend
  simpa only [sub_add_cancel, zero_add] using hdiff_zero.add hE_tend

/-- **Bounded-weight PGF convergence for inhomogeneous RIGs**: when $P_1$ is supported on $[0, M]$
and $P_2$ is supported on $[0, K]$ with $n_i \to \infty$ and $m_i / n_i \to \beta > 0$ along an
arbitrary filter `l`, the degree PGF at every $t \in (0, 1)$ converges to
`pgf_inhomogeneousRIGLimitLaw`. -/
theorem tendsto_pgf_inhomogeneousRIGDegreeLaw_of_bounded {ι : Type*} {l : Filter ι}
    {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hP₁0 : P₁ (Set.Iio 0) = 0) (hP₁M : P₁ (Set.Ioi M) = 0)
    (hP₂0 : P₂ (Set.Iio 0) = 0) (hP₂K : P₂ (Set.Ioi K) = 0)
    {n m : ι → ℕ} (hn_pos : ∀ i, 0 < n i)
    (hn_top : Tendsto n l atTop)
    {β : ℝ} (hβ : 0 < β)
    (hβ_lim : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto
      (fun i ↦ TauCeti.Probability.pgf id
        (inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) ⟨0, hn_pos i⟩) t)
      l
      (𝓝 (TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw P₁ P₂ β) t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  have hfreq : ∃ᶠ i in l, ε ≤
      dist (TauCeti.Probability.pgf id
          (inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) ⟨0, hn_pos i⟩) t)
        (TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw P₁ P₂ β) t) := by
    rw [Filter.Frequently]
    intro hev
    exact hnot (hev.mono fun i hi ↦ lt_of_not_ge hi)
  have hpick : ∀ k : ℕ, ∃ i : ι, k ≤ n i ∧
      dist ((m i : ℝ) / (n i : ℝ)) β < 1 / ((k : ℝ) + 1) ∧
      ε ≤ dist (TauCeti.Probability.pgf id
          (inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) ⟨0, hn_pos i⟩) t)
        (TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw P₁ P₂ β) t) := fun k ↦ by
    have h1 : ∀ᶠ i in l, k ≤ n i := hn_top.eventually_ge_atTop k
    have h2 : ∀ᶠ i in l, dist ((m i : ℝ) / (n i : ℝ)) β < 1 / ((k : ℝ) + 1) :=
      (Metric.tendsto_nhds.mp hβ_lim) (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨i, hi_bad, hi1, hi2⟩ := (hfreq.and_eventually (h1.and h2)).exists
    exact ⟨i, hi1, hi2, hi_bad⟩
  choose idx hidx_n hidx_β hidx_bad using hpick
  have hn'_top : Tendsto (fun k ↦ n (idx k)) atTop atTop :=
    tendsto_atTop_mono hidx_n tendsto_id
  have hβ'_lim : Tendsto (fun k ↦ (m (idx k) : ℝ) / (n (idx k) : ℝ)) atTop (𝓝 β) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [(Metric.tendsto_nhds.mp hinv) δ hδ] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk
    exact (hidx_β k).trans hk
  have hseq := tendsto_pgf_inhomogeneousRIGDegreeLaw_of_bounded_seq hM hK hP₁0 hP₁M hP₂0 hP₂K
    (fun k ↦ hn_pos (idx k)) hn'_top hβ hβ'_lim ht0 ht1
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hseq) ε hε).exists
  exact not_lt_of_ge (hidx_bad k) hk

end BoundedCase

end ProbabilityTheory
