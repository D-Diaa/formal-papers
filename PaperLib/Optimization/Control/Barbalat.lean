module

public import PaperLib.Optimization.Control.OutputGain
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Barbalat's Lemma for Continuous-Time Signals

Asymptotic convergence to zero for uniformly continuous real-valued signals on $[0, \infty)$ that
belong to $\mathcal{L}_1[0, \infty)$ or $\mathcal{L}_2[0, \infty)$, together with the standard
bounded-derivative corollary used in Lyapunov-based adaptive control.

## Main declarations

- `Dynamics.tendsto_zero_of_uniformContinuousOn_of_integrableOn`: Barbalat's lemma for uniformly
  continuous $\mathcal{L}_1[0, \infty)$ signals.
- `Dynamics.tendsto_zero_of_uniformContinuousOn_of_integrableOn_sq`: Barbalat's lemma for uniformly
  continuous square-integrable signals on $[0, \infty)$.
- `Dynamics.tendsto_zero_of_hasDerivAt_bounded_of_integrableOn_sq`: asymptotic convergence to zero
  for differentiable signals on $[0, \infty)$ with bounded derivative and finite $\mathcal{L}_2$
  energy.
- `Dynamics.IsL2Signal.tendsto_zero_of_uniformContinuousOn`: bridge from `Dynamics.IsL2Signal` and
  uniform continuity on $[0, \infty)$ to convergence at $+\infty$.
-/

public section

namespace Dynamics

private lemma not_integrableOn_of_disjoint_lower_bound {g : ℝ → ℝ}
    (hg : MeasureTheory.IntegrableOn g (Set.Ici (0 : ℝ)) MeasureTheory.volume)
    (hg_nonneg : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ g s)
    {δ c : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 < c)
    {t : ℕ → ℝ} (ht0 : 0 ≤ t 0) (ht_step : ∀ n : ℕ, t n + 1 ≤ t (n + 1))
    (hlow : ∀ n : ℕ, ∀ s ∈ Set.Ioc (t n) (t n + δ), c ≤ g s) : False := by
  have ht_nonneg : ∀ n : ℕ, 0 ≤ t n := by
    intro n
    induction n with
    | zero => exact ht0
    | succ n ih => linarith [ht_step n]
  let I : ℕ → Set ℝ := fun n ↦ Set.Ioc (t n) (t n + δ)
  have hI_meas : ∀ n : ℕ, MeasurableSet (I n) := fun _ ↦ measurableSet_Ioc
  have hI_sub : ∀ n : ℕ, I n ⊆ Set.Ici (0 : ℝ) := fun n s hs ↦
    le_trans (ht_nonneg n) (le_of_lt hs.1)
  have hI_disj : Pairwise fun m n ↦ Disjoint (I m) (I n) := by
    intro m n hmn
    have hmono : Monotone t := monotone_nat_of_le_succ fun k ↦ by linarith [ht_step k]
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have htm_le : t m + 1 ≤ t n := le_trans (ht_step m) (hmono (Nat.succ_le_of_lt hlt))
      rw [Set.disjoint_left]; intro s hsm hsn; linarith [hsm.2, hsn.1]
    · exact absurd rfl hmn
    · have htn_le : t n + 1 ≤ t m := le_trans (ht_step n) (hmono (Nat.succ_le_of_lt hgt))
      rw [Set.disjoint_left]; intro s hsm hsn; linarith [hsm.1, hsn.2]
  have h_bound : ∀ N : ℕ, (N : ℝ) * (δ * c) ≤ ∫ s in Set.Ici (0 : ℝ), g s := by
    intro N
    let U : ℕ → Set ℝ := fun k ↦ ⋃ n ∈ Finset.range k, I n
    have hU_sub : ∀ k : ℕ, U k ⊆ Set.Ici (0 : ℝ) := fun k ↦
      Set.iUnion₂_subset fun n _ ↦ hI_sub n
    have hU_meas : ∀ k : ℕ, MeasurableSet (U k) := fun k ↦
      Finset.measurableSet_biUnion (Finset.range k) fun n _ ↦ hI_meas n
    have hsum_eq : ∀ k : ℕ, ∫ s in U k, g s = ∑ n ∈ Finset.range k, ∫ s in I n, g s := by
      intro k
      induction k with
      | zero => simp [U]
      | succ k ih =>
        have hUk_eq : U (k + 1) = U k ∪ I k := by
          ext s
          simp only [U, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, le_iff_lt_or_eq,
            exists_prop, Set.mem_union]
          constructor
          · rintro ⟨n, hlt | rfl, hs⟩
            · exact Or.inl ⟨n, hlt, hs⟩
            · exact Or.inr hs
          · rintro (⟨n, hlt, hs⟩ | hs)
            · exact ⟨n, Or.inl hlt, hs⟩
            · exact ⟨k, Or.inr rfl, hs⟩
        have hdisj : Disjoint (U k) (I k) := by
          rw [Set.disjoint_iUnion₂_left]
          intro n hn
          exact hI_disj (Nat.ne_of_lt (Finset.mem_range.mp hn))
        rw [hUk_eq, MeasureTheory.setIntegral_union hdisj (hI_meas k)
          (hg.mono_set (hU_sub k)) (hg.mono_set (hI_sub k)), ih, Finset.sum_range_succ]
    have hterm_ge : ∀ n : ℕ, δ * c ≤ ∫ s in I n, g s := by
      intro n
      have hIn_int : MeasureTheory.IntegrableOn g (I n) MeasureTheory.volume :=
        hg.mono_set (hI_sub n)
      have hIn_fin : MeasureTheory.volume (I n) ≠ ⊤ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      have hconst_int : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ c) (I n) MeasureTheory.volume :=
        MeasureTheory.integrableOn_const hIn_fin
      have hle := MeasureTheory.setIntegral_mono_on hconst_int hIn_int (hI_meas n) (hlow n)
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
        Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal (le_of_lt hδ0)] at hle
      exact hle
    have hsum_ge : (N : ℝ) * (δ * c) ≤ ∫ s in U N, g s := by
      rw [hsum_eq N]
      calc (N : ℝ) * (δ * c)
          = ∑ _n ∈ Finset.range N, (δ * c) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.range N, ∫ s in I n, g s :=
            Finset.sum_le_sum fun n _ ↦ hterm_ge n
    have hU_le : ∫ s in U N, g s ≤ ∫ s in Set.Ici (0 : ℝ), g s :=
      MeasureTheory.setIntegral_mono_set hg
        (Filter.Eventually.mono (MeasureTheory.ae_restrict_mem measurableSet_Ici) hg_nonneg)
        (Filter.Eventually.of_forall (hU_sub N))
    exact le_trans hsum_ge hU_le
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ s in Set.Ici (0 : ℝ), g s) / (δ * c))
  have hN' : ∫ s in Set.Ici (0 : ℝ), g s < (N : ℝ) * (δ * c) :=
    (div_lt_iff₀ (mul_pos hδ0 hc)).mp hN
  linarith [h_bound N]

private lemma exists_separated_large_times {f : ℝ → ℝ}
    (hnot : ¬ Filter.Tendsto f Filter.atTop (nhds 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ t : ℕ → ℝ, 0 ≤ t 0 ∧
      (∀ n : ℕ, t n + 1 ≤ t (n + 1)) ∧ (∀ n : ℕ, ε ≤ |f (t n)|) := by
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have h_step : ∀ N : ℝ, ∃ s : ℝ, max N 0 ≤ s ∧ ε ≤ |f s| := by
    intro N
    obtain ⟨s, hs, hdist⟩ := hfreq (max N 0)
    rw [Real.dist_eq, sub_zero] at hdist
    exact ⟨s, hs, hdist⟩
  classical
  let t : ℕ → ℝ := Nat.rec (Classical.choose (h_step 0))
    fun _ prev ↦ Classical.choose (h_step (prev + 1))
  refine ⟨ε, hε, t, ?_, ?_, ?_⟩
  · have h0 := (Classical.choose_spec (h_step 0)).1
    exact le_trans (le_max_right 0 0) h0
  · intro n
    have hn := (Classical.choose_spec (h_step (t n + 1))).1
    exact le_trans (le_max_left (t n + 1) 0) hn
  · intro n
    cases n with
    | zero => exact (Classical.choose_spec (h_step 0)).2
    | succ n => exact (Classical.choose_spec (h_step (t n + 1))).2

/-- **Barbalat's Lemma ($\mathcal{L}_1$ form).** If $f : \mathbb{R} \to \mathbb{R}$ is uniformly
continuous on $[0, \infty)$ and Lebesgue integrable on $[0, \infty)$, then $f(t) \to 0$ as
$t \to \infty$. -/
theorem tendsto_zero_of_uniformContinuousOn_of_integrableOn {f : ℝ → ℝ}
    (huc : UniformContinuousOn f (Set.Ici (0 : ℝ)))
    (hint : MeasureTheory.IntegrableOn f (Set.Ici (0 : ℝ)) MeasureTheory.volume) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  by_contra hnot
  obtain ⟨ε, hε, t, ht0, ht_step, hlarge⟩ := exists_separated_large_times hnot
  obtain ⟨δ₀, hδ₀, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by linarith)
  let δ : ℝ := min (δ₀ / 2) 1
  have hδ0 : 0 < δ := lt_min (half_pos hδ₀) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
  have ht_nonneg : ∀ n : ℕ, 0 ≤ t n := by
    intro n; induction n with
    | zero => exact ht0
    | succ n ih => linarith [ht_step n]
  refine not_integrableOn_of_disjoint_lower_bound hint.norm
    (fun _ _ ↦ norm_nonneg _) hδ0 hδ1 (half_pos hε) ht0 ht_step ?_
  intro n s hs
  have hdist : dist s (t n) < δ₀ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    linarith [hs.2]
  have hf_diff : |f s - f (t n)| < ε / 2 := by
    simpa [Real.dist_eq] using hmod s (le_trans (ht_nonneg n) (le_of_lt hs.1))
      (t n) (ht_nonneg n) hdist
  have htri : |f (t n)| ≤ |f s| + |f s - f (t n)| := by
    calc |f (t n)| = |(f (t n) - f s) + f s| := by ring_nf
      _ ≤ |f (t n) - f s| + |f s| := abs_add_le _ _
      _ = |f s| + |f s - f (t n)| := by rw [abs_sub_comm, add_comm]
  rw [Real.norm_eq_abs]
  linarith [hlarge n]

/-- **Barbalat's Lemma ($\mathcal{L}_2$ form).** If $f : \mathbb{R} \to \mathbb{R}$ is uniformly
continuous on $[0, \infty)$ and $t \mapsto f(t)^2$ is Lebesgue integrable on $[0, \infty)$, then
$f(t) \to 0$ as $t \to \infty$. -/
theorem tendsto_zero_of_uniformContinuousOn_of_integrableOn_sq {f : ℝ → ℝ}
    (huc : UniformContinuousOn f (Set.Ici (0 : ℝ)))
    (hint : MeasureTheory.IntegrableOn (fun t ↦ (f t) ^ 2) (Set.Ici (0 : ℝ))
      MeasureTheory.volume) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  by_contra hnot
  obtain ⟨ε, hε, t, ht0, ht_step, hlarge⟩ := exists_separated_large_times hnot
  obtain ⟨δ₀, hδ₀, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by linarith)
  let δ : ℝ := min (δ₀ / 2) 1
  have hδ0 : 0 < δ := lt_min (half_pos hδ₀) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
  have ht_nonneg : ∀ n : ℕ, 0 ≤ t n := by
    intro n; induction n with
    | zero => exact ht0
    | succ n ih => linarith [ht_step n]
  refine not_integrableOn_of_disjoint_lower_bound hint
    (fun s _ ↦ sq_nonneg (f s)) hδ0 hδ1 (sq_pos_of_pos (half_pos hε)) ht0 ht_step ?_
  intro n s hs
  have hdist : dist s (t n) < δ₀ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    linarith [hs.2]
  have hf_diff : |f s - f (t n)| < ε / 2 := by
    simpa [Real.dist_eq] using hmod s (le_trans (ht_nonneg n) (le_of_lt hs.1))
      (t n) (ht_nonneg n) hdist
  have htri : |f (t n)| ≤ |f s| + |f s - f (t n)| := by
    calc |f (t n)| = |(f (t n) - f s) + f s| := by ring_nf
      _ ≤ |f (t n) - f s| + |f s| := abs_add_le _ _
      _ = |f s| + |f s - f (t n)| := by rw [abs_sub_comm, add_comm]
  have habs_ge : ε / 2 ≤ |f s| := by linarith [hlarge n]
  have hsq : (ε / 2) ^ 2 ≤ |f s| ^ 2 := by nlinarith [half_pos hε]
  rwa [sq_abs] at hsq

/-- **Bounded-derivative corollary of Barbalat's Lemma.** If $f : \mathbb{R} \to \mathbb{R}$ is
differentiable on $[0, \infty)$ with bounded derivative and $t \mapsto f(t)^2$ is Lebesgue
integrable on $[0, \infty)$, then $f(t) \to 0$ as $t \to \infty$. -/
theorem tendsto_zero_of_hasDerivAt_bounded_of_integrableOn_sq {f f' : ℝ → ℝ} {M : ℝ}
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Set.Ici (0 : ℝ), |f' t| ≤ M)
    (hint : MeasureTheory.IntegrableOn (fun t ↦ (f t) ^ 2) (Set.Ici (0 : ℝ))
      MeasureTheory.volume) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (f' 0)) (hbound 0 le_rfl)
  have huc : UniformContinuousOn f (Set.Ici (0 : ℝ)) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨ε / (M + 1), div_pos hε (by linarith), fun x hx y hy hxy ↦ ?_⟩
    have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hderiv t ht).hasDerivWithinAt)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using hbound t ht) hy hx
    rw [Real.dist_eq] at hxy ⊢
    have hlt : M * |x - y| < ε := by
      calc M * |x - y| ≤ (M + 1) * |x - y| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hxy (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)
    exact lt_of_le_of_lt hmvt hlt
  exact tendsto_zero_of_uniformContinuousOn_of_integrableOn_sq huc hint

/-- **Bridge from `Dynamics.IsL2Signal` to Barbalat's Lemma.** Any uniformly continuous
$\mathcal{L}_2[0, \infty)$ signal converges to $0$ as $t \to \infty$. -/
theorem IsL2Signal.tendsto_zero_of_uniformContinuousOn {f : ℝ → ℝ} (hf : IsL2Signal f)
    (huc : UniformContinuousOn f (Set.Ici (0 : ℝ))) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  refine tendsto_zero_of_uniformContinuousOn_of_integrableOn_sq huc ?_
  refine ⟨hf.1.pow 2, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun t ↦ sq_nonneg (f t))]
  exact hf.2

end Dynamics
