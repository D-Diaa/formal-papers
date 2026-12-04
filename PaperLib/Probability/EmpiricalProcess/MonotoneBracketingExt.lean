module

public import PaperLib.Probability.EmpiricalProcess.Bracketing
public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Topology.Order.IsLUB

/-!
# Pólya Uniform Convergence, Monotone $L^1(\mu)$ Bracketing, and Finite-Support $L^1$ Entropy

Constructive uniform-convergence and $L^1(\mu)$-bracketing theory for monotone functions and
monotone parametric function classes:

1. **Pólya's Uniform Convergence Theorem**:
   `Real.tendstoUniformlyOn_of_monotoneOn_tendsto_continuousOn`
   (and its `AntitoneOn` and supremum-norm corollaries) upgrading pointwise convergence of monotone
   functions on `[a, b]` with a continuous limit to uniform convergence on `[a, b]`.
2. **Constructive $L^1(\mu)$ Bracketing for Monotone Parametric Classes**:
   `ProbabilityTheory.exists_isBracketingCover_monotone`,
   `ProbabilityTheory.bracketingNumber_monotone_le`,
   `ProbabilityTheory.exists_isBracketingCover_sub_monotone`,
   `ProbabilityTheory.bracketingNumber_sub_monotone_le`, and Glivenko–Cantelli corollaries via
   countable-inf/sup endpoint limits along `[0, ∫ H dμ]` partitions and dominated convergence.
3. **$L^1(\mu)$ Covering Numbers and Finite-Support $L^1$ Entropy**:
   `ProbabilityTheory.IsL1Covering` and `ProbabilityTheory.coveringNumberL1`, midpoint reduction
   from bracketing covers (`ProbabilityTheory.exists_isL1Covering_of_isBracketingCover`,
   `ProbabilityTheory.coveringNumberL1_le_bracketingNumber`), empirical Rademacher complexity
   bounds from empirical $L^1$ coverings and monotone bracketing, and explicit finite-support $L^1$
   entropy bounds (`ProbabilityTheory.coveringNumberL1_le_of_finite_support`).
4. **Sharpness and Separation Examples**:
   `Real.exists_nontrivial_polya_convergence_separation` (active Pólya convergence vs $x^n$
   step-function failure) and `ProbabilityTheory.exists_nontrivial_monotoneBracketing_separation`
   (monotone indicator class $\mathbf{1}_{[0, \theta]}$ vs `finiteIndicatorClass`).

## Main declarations

- `Real.tendstoUniformlyOn_of_monotoneOn_tendsto_continuousOn`,
  `Real.tendstoUniformlyOn_of_antitoneOn_tendsto_continuousOn`,
  `Real.tendsto_sSup_abs_sub_Icc_of_monotoneOn_tendsto_continuousOn`,
  `Real.tendsto_sSup_abs_sub_Icc_of_antitoneOn_tendsto_continuousOn`.
- `ProbabilityTheory.exists_isBracketingCover_monotone`,
  `ProbabilityTheory.bracketingNumber_monotone_le`,
  `ProbabilityTheory.exists_isBracketingCover_antitone`,
  `ProbabilityTheory.bracketingNumber_antitone_le`,
  `ProbabilityTheory.exists_isBracketingCover_monotone_of_bdd`,
  `ProbabilityTheory.bracketingNumber_monotone_le_of_bdd`,
  `ProbabilityTheory.IsBracketingCover.sub`, `ProbabilityTheory.bracketingNumber_image2_sub_le`,
  `ProbabilityTheory.exists_isBracketingCover_diff_monotone`,
  `ProbabilityTheory.bracketingNumber_diff_monotone_le`,
  `ProbabilityTheory.exists_isBracketingCover_sub_monotone`,
  `ProbabilityTheory.bracketingNumber_sub_monotone_le`,
  `ProbabilityTheory.isGlivenkoCantelli_of_monotone`,
  `ProbabilityTheory.isGlivenkoCantelli_sub_monotone`.
- `ProbabilityTheory.IsL1Covering`, `ProbabilityTheory.coveringNumberL1`,
  `ProbabilityTheory.exists_isL1Covering_of_isBracketingCover`,
  `ProbabilityTheory.exists_measurable_isL1Covering_of_isBracketingCover`,
  `ProbabilityTheory.coveringNumberL1_le_bracketingNumber`,
  `ProbabilityTheory.exists_isL1Covering_monotone`,
  `ProbabilityTheory.coveringNumberL1_monotone_le`,
  `ProbabilityTheory.coveringNumberL1_sub_monotone_le`,
  `ProbabilityTheory.absEmpiricalRademacherComplexity_le_of_isL1Covering_empiricalMeasure`,
  `ProbabilityTheory.empiricalRademacherComplexity_le_of_isL1Covering_empiricalMeasure`,
  `ProbabilityTheory.absEmpiricalRademacherComplexity_monotone_le`,
  `ProbabilityTheory.coveringNumberL1_le_of_finite_support`.
- `Real.exists_nontrivial_polya_convergence_separation`,
  `ProbabilityTheory.exists_nontrivial_monotoneBracketing_separation`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Pólya's Uniform Convergence Theorem on `[a, b]` -/

namespace Real

/-- **Pólya's Uniform Convergence Theorem**: if $f_n : \mathbb{R} \to \mathbb{R}$ are monotone on
$[a, b]$ ($a \le b$) and converge pointwise on $[a, b]$ to a function $g$ continuous on $[a, b]$,
then $f_n \to g$ uniformly on $[a, b]$. -/
theorem tendstoUniformlyOn_of_monotoneOn_tendsto_continuousOn
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_mono : ∀ n, MonotoneOn (f n) (Set.Icc a b))
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (htend : ∀ x ∈ Set.Icc a b, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    TendstoUniformlyOn f g atTop (Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases hab.eq_or_lt with rfl | hab_lt
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (htend a ⟨le_rfl, le_rfl⟩) ε hε
    refine eventually_atTop.2 ⟨N, fun n hn x hx ↦ ?_⟩
    have hxa : x = a := le_antisymm hx.2 hx.1
    subst hxa
    simpa [dist_comm] using hN n hn
  have hg_mono : MonotoneOn g (Set.Icc a b) := fun x hx y hy hxy ↦
    le_of_tendsto_of_tendsto (htend x hx) (htend y hy)
      (Eventually.of_forall fun n ↦ hf_mono n hx hy hxy)
  have huc : UniformContinuousOn g (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 3) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt ((b - a) / δ)
  set step : ℝ := (b - a) / (K + 1 : ℝ)
  have hstep_pos : 0 < step := by positivity
  have hstep_lt : step < δ := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < K + 1)]
    exact ((div_lt_iff₀ hδ).1 (hK.trans (by linarith))).trans_eq (mul_comm _ _)
  let t : ℕ → ℝ := fun i ↦ a + (i : ℝ) * step
  have ht_mem : ∀ i ≤ K + 1, t i ∈ Set.Icc a b := fun i hi ↦ by
    refine ⟨by simp only [t]; nlinarith [Nat.cast_nonneg (α := ℝ) i], ?_⟩
    have hi' : (i : ℝ) ≤ K + 1 := by exact_mod_cast hi
    have hmul : (i : ℝ) * step ≤ (K + 1 : ℝ) * step := mul_le_mul_of_nonneg_right hi' hstep_pos.le
    have htop : (K + 1 : ℝ) * step = b - a := by
      simp only [step]; field_simp
    simp only [t]; linarith
  have hfin : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (K + 2), |f n (t i) - g (t i)| < ε / 3 :=
    (Filter.eventually_all_finset (Finset.range (K + 2))).2 fun i hi ↦
      (eventually_atTop.2 (Metric.tendsto_atTop.1
        (htend (t i) (ht_mem i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
        (ε / 3) (by positivity))).mono fun _ hn ↦ by simpa [Real.dist_eq] using hn
  refine hfin.mono fun n hn x hx ↦ ?_
  set i : ℕ := min K ⌊(x - a) / step⌋₊
  have hi_le : i ≤ K := min_le_left _ _
  have htx_lo : t i ≤ x := by
    have hmul : (i : ℝ) * step ≤ x - a := (le_div_iff₀ hstep_pos).1
      ((Nat.cast_le.2 (min_le_right K _)).trans
        (Nat.floor_le (div_nonneg (sub_nonneg.2 hx.1) hstep_pos.le)))
    simp only [t]; linarith
  have htx_hi : x ≤ t (i + 1) := by
    by_cases hcap : K ≤ ⌊(x - a) / step⌋₊
    · have htop : t (K + 1) = b := by
        simp only [t, step, Nat.cast_add, Nat.cast_one]; field_simp; ring
      dsimp only [i]; rw [min_eq_left hcap, htop]; exact hx.2
    · push Not at hcap
      have hmul : x - a < ((i : ℝ) + 1) * step := (div_lt_iff₀ hstep_pos).1
        (by dsimp only [i]; rw [min_eq_right hcap.le]; exact Nat.lt_floor_add_one _)
      simp only [t, Nat.cast_add, Nat.cast_one]; linarith
  have hgap : t (i + 1) - t i = step := by
    simp only [t, Nat.cast_add, Nat.cast_one]; ring
  have hti_mem : t i ∈ Set.Icc a b := ht_mem i (by omega)
  have hti1_mem : t (i + 1) ∈ Set.Icc a b := ht_mem (i + 1) (by omega)
  have huc_step : g (t (i + 1)) - g (t i) < ε / 3 := by
    have hd := hδ_uc (t (i + 1)) hti1_mem (t i) hti_mem (by
      rw [Real.dist_eq, hgap, abs_of_pos hstep_pos]; exact hstep_lt)
    rw [Real.dist_eq] at hd
    exact (le_abs_self _).trans_lt hd
  have hpt_lo := hn i (Finset.mem_range.2 (by omega))
  have hpt_hi := hn (i + 1) (Finset.mem_range.2 (by omega))
  have hf_lo : f n (t i) ≤ f n x := hf_mono n hti_mem hx htx_lo
  have hf_hi : f n x ≤ f n (t (i + 1)) := hf_mono n hx hti1_mem htx_hi
  have hg_lo : g (t i) ≤ g x := hg_mono hti_mem hx htx_lo
  have hg_hi : g x ≤ g (t (i + 1)) := hg_mono hx hti1_mem htx_hi
  rw [dist_comm, Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.1 hpt_lo).1], by linarith [(abs_lt.1 hpt_hi).2]⟩

/-- **Pólya's Uniform Convergence Theorem (Antitone Case)**: if $f_n : \mathbb{R} \to \mathbb{R}$
are antitone on $[a, b]$ ($a \le b$) and converge pointwise on $[a, b]$ to a function $g$ continuous
on $[a, b]$, then $f_n \to g$ uniformly on $[a, b]$. -/
theorem tendstoUniformlyOn_of_antitoneOn_tendsto_continuousOn
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_anti : ∀ n, AntitoneOn (f n) (Set.Icc a b))
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (htend : ∀ x ∈ Set.Icc a b, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    TendstoUniformlyOn f g atTop (Set.Icc a b) := by
  have hunif : TendstoUniformlyOn (fun n x ↦ -f n x) (fun x ↦ -g x) atTop (Set.Icc a b) :=
    tendstoUniformlyOn_of_monotoneOn_tendsto_continuousOn hab
      (fun n x hx y hy hxy ↦ neg_le_neg (hf_anti n hx hy hxy))
      hg_cont.neg (fun x hx ↦ (htend x hx).neg)
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with n hn x hx
  simpa [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hn x hx

private lemma tendsto_sSup_abs_sub_Icc_of_tendstoUniformlyOn
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hunif : TendstoUniformlyOn f g atTop (Set.Icc a b)) :
    Tendsto (fun n ↦ sSup ((fun x ↦ |f n x - g x|) '' Set.Icc a b)) atTop (𝓝 0) := by
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hunif (ε / 2) (half_pos hε)] with n hn
  have hne : ((fun x ↦ |f n x - g x|) '' Set.Icc a b).Nonempty :=
    ⟨|f n a - g a|, a, ⟨le_rfl, hab⟩, rfl⟩
  have hnn : 0 ≤ sSup ((fun x ↦ |f n x - g x|) '' Set.Icc a b) :=
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hle : sSup ((fun x ↦ |f n x - g x|) '' Set.Icc a b) ≤ ε / 2 :=
    csSup_le hne (by
      rintro _ ⟨x, hx, rfl⟩
      simpa [Real.dist_eq, abs_sub_comm] using (hn x hx).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith [half_lt_self hε]

/-- Supremum-norm formulation of Pólya's theorem on $[a, b]$ (monotone case):
$\sup_{x \in [a, b]} |f_n(x) - g(x)| \to 0$. -/
theorem tendsto_sSup_abs_sub_Icc_of_monotoneOn_tendsto_continuousOn
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_mono : ∀ n, MonotoneOn (f n) (Set.Icc a b))
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (htend : ∀ x ∈ Set.Icc a b, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ sSup ((fun x ↦ |f n x - g x|) '' Set.Icc a b)) atTop (𝓝 0) :=
  tendsto_sSup_abs_sub_Icc_of_tendstoUniformlyOn hab
    (tendstoUniformlyOn_of_monotoneOn_tendsto_continuousOn hab hf_mono hg_cont htend)

/-- Supremum-norm formulation of Pólya's theorem on $[a, b]$ (antitone case):
$\sup_{x \in [a, b]} |f_n(x) - g(x)| \to 0$. -/
theorem tendsto_sSup_abs_sub_Icc_of_antitoneOn_tendsto_continuousOn
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_anti : ∀ n, AntitoneOn (f n) (Set.Icc a b))
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (htend : ∀ x ∈ Set.Icc a b, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ sSup ((fun x ↦ |f n x - g x|) '' Set.Icc a b)) atTop (𝓝 0) :=
  tendsto_sSup_abs_sub_Icc_of_tendstoUniformlyOn hab
    (tendstoUniformlyOn_of_antitoneOn_tendsto_continuousOn hab hf_anti hg_cont htend)

end Real

/-! ### 2. Constructive $L^1(\mu)$ Bracketing for Monotone Parametric Classes -/

namespace ProbabilityTheory

section MonotoneBracketing

private lemma exists_antitone_seq_mem_tendsto_sInf_and_le {S : Set ℝ} (hS : S.Nonempty)
    (hbdd : BddBelow S) :
    ∃ θ : ℕ → ℝ, (∀ n, θ n ∈ S) ∧ Antitone θ ∧ Tendsto θ atTop (𝓝 (sInf S)) ∧
      ∀ t ∈ S, ∃ n, θ n ≤ t := by
  by_cases hs : sInf S ∈ S
  · exact ⟨fun _ ↦ sInf S, fun _ ↦ hs, fun _ _ _ ↦ le_rfl, tendsto_const_nhds,
      fun t ht ↦ ⟨0, csInf_le hbdd ht⟩⟩
  · obtain ⟨θ, hθ_anti, hθ_tend, hθ_mem⟩ := exists_seq_tendsto_sInf hS hbdd
    refine ⟨θ, hθ_mem, hθ_anti, hθ_tend, fun t ht ↦ ?_⟩
    have hlt : sInf S < t := lt_of_le_of_ne (csInf_le hbdd ht) (fun h ↦ hs (h ▸ ht))
    obtain ⟨N, hN⟩ := (tendsto_order.mp hθ_tend).2 t hlt |>.exists
    exact ⟨N, hN.le⟩

private lemma exists_monotone_seq_mem_tendsto_sSup_and_ge {S : Set ℝ} (hS : S.Nonempty)
    (hbdd : BddAbove S) :
    ∃ η : ℕ → ℝ, (∀ n, η n ∈ S) ∧ Monotone η ∧ Tendsto η atTop (𝓝 (sSup S)) ∧
      ∀ t ∈ S, ∃ n, t ≤ η n := by
  by_cases hs : sSup S ∈ S
  · exact ⟨fun _ ↦ sSup S, fun _ ↦ hs, fun _ _ _ ↦ le_rfl, tendsto_const_nhds,
      fun t ht ↦ ⟨0, le_csSup hbdd ht⟩⟩
  · obtain ⟨η, hη_mono, hη_tend, hη_mem⟩ := exists_seq_tendsto_sSup hS hbdd
    refine ⟨η, hη_mem, hη_mono, hη_tend, fun t ht ↦ ?_⟩
    have hlt : t < sSup S := lt_of_le_of_ne (le_csSup hbdd ht) (fun h ↦ hs (h.symm ▸ ht))
    obtain ⟨N, hN⟩ := (tendsto_order.mp hη_tend).1 t hlt |>.exists
    exact ⟨N, hN.le⟩

private lemma exists_isBracketingCover_monotone_aux {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a b : ℝ} (hab : a ≤ b) {g : ℝ → α → ℝ}
    (hg_meas : ∀ θ ∈ Set.Icc a b, Measurable (g θ))
    (hg_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g θ₁ x ≤ g θ₂ x)
    {H : α → ℝ} (hH_int : Integrable H μ)
    (hg_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g θ x ∧ g θ x ≤ H x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Finset ((α → ℝ) × (α → ℝ)),
      IsBracketingCover μ ε (g '' Set.Icc a b) J ∧
      (∀ p ∈ J, Measurable p.1 ∧ Measurable p.2 ∧ ∀ x, 0 ≤ p.1 x ∧ p.2 x ≤ H x) ∧
      J.card ≤ 2 * Nat.ceil ((∫ x, H x ∂μ) / ε) + 1 ∧ J.Nonempty := by
  classical
  have hg_int : ∀ θ ∈ Set.Icc a b, Integrable (g θ) μ := fun θ hθ ↦
    hH_int.mono' (hg_meas θ hθ).aestronglyMeasurable (ae_of_all μ fun x ↦ by
      rw [Real.norm_of_nonneg (hg_bdd θ hθ x).1]; exact (hg_bdd θ hθ x).2)
  set M : ℝ := ∫ x, H x ∂μ
  let φ : ℝ → ℝ := fun θ ↦ ∫ x, g θ x ∂μ
  have hφ_bdd : ∀ θ ∈ Set.Icc a b, 0 ≤ φ θ ∧ φ θ ≤ M := fun θ hθ ↦
    ⟨integral_nonneg fun x ↦ (hg_bdd θ hθ x).1,
     integral_mono (hg_int θ hθ) hH_int fun x ↦ (hg_bdd θ hθ x).2⟩
  set N₀ : ℕ := Nat.ceil (M / ε)
  set K : ℕ := 2 * N₀ + 1
  have hM_le_K : M ≤ (2 * (N₀ : ℝ)) * (ε / 2) := by
    calc M = (M / ε) * ε := by field_simp [hε.ne']
      _ ≤ (N₀ : ℝ) * ε := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hε.le
      _ = (2 * (N₀ : ℝ)) * (ε / 2) := by ring
  let I : Fin K → Set ℝ := fun k ↦
    {θ ∈ Set.Icc a b | (k : ℝ) * (ε / 2) ≤ φ θ ∧ φ θ ≤ ((k : ℝ) + 1) * (ε / 2)}
  have hI_cov : ∀ θ ∈ Set.Icc a b, ∃ k : Fin K, θ ∈ I k := fun θ hθ ↦ by
    have hφ_mem := hφ_bdd θ hθ
    have hq_nn : 0 ≤ φ θ / (ε / 2) := div_nonneg hφ_mem.1 (by positivity)
    have hq_lt : φ θ / (ε / 2) < (K : ℝ) := by
      have h1 : φ θ / (ε / 2) ≤ 2 * (N₀ : ℝ) := (div_le_iff₀ (half_pos hε)).2
        (hφ_mem.2.trans hM_le_K)
      simp only [K]; push_cast; linarith
    refine ⟨⟨⌊φ θ / (ε / 2)⌋₊, (Nat.floor_lt hq_nn).2 hq_lt⟩, hθ,
      (le_div_iff₀ (half_pos hε)).1 (Nat.floor_le hq_nn),
      ((div_lt_iff₀ (half_pos hε)).1 (Nat.lt_floor_add_one _)).le⟩
  have hbuild : ∀ k : Fin K, (I k).Nonempty →
      ∃ p : (α → ℝ) × (α → ℝ),
        IsL1Bracket μ ε p.1 p.2 ∧ Measurable p.1 ∧ Measurable p.2 ∧
        (∀ x, 0 ≤ p.1 x ∧ p.2 x ≤ H x) ∧ (∀ θ ∈ I k, g θ ∈ functionBracket p.1 p.2) := by
    intro k hk_ne
    obtain ⟨θs, hθs_mem, hθs_anti, _, hθs_le⟩ :=
      exists_antitone_seq_mem_tendsto_sInf_and_le hk_ne ⟨a, fun _ h ↦ h.1.1⟩
    obtain ⟨ηs, hηs_mem, hηs_mono, _, hηs_ge⟩ :=
      exists_monotone_seq_mem_tendsto_sSup_and_ge hk_ne ⟨b, fun _ h ↦ h.1.2⟩
    let l : α → ℝ := fun x ↦ ⨅ n, g (θs n) x
    let u : α → ℝ := fun x ↦ ⨆ n, g (ηs n) x
    have hl_bdd : ∀ x, BddBelow (Set.range fun n ↦ g (θs n) x) := fun x ↦
      ⟨0, Set.forall_mem_range.2 fun n ↦ (hg_bdd _ (hθs_mem n).1 x).1⟩
    have hu_bdd : ∀ x, BddAbove (Set.range fun n ↦ g (ηs n) x) := fun x ↦
      ⟨H x, Set.forall_mem_range.2 fun n ↦ (hg_bdd _ (hηs_mem n).1 x).2⟩
    have hl_tend : ∀ x, Tendsto (fun n ↦ g (θs n) x) atTop (𝓝 (l x)) := fun x ↦
      tendsto_atTop_ciInf (fun _ _ hmn ↦ hg_mono _ (hθs_mem _).1 _ (hθs_mem _).1 (hθs_anti hmn) x)
        (hl_bdd x)
    have hu_tend : ∀ x, Tendsto (fun n ↦ g (ηs n) x) atTop (𝓝 (u x)) := fun x ↦
      tendsto_atTop_ciSup (fun _ _ hmn ↦ hg_mono _ (hηs_mem _).1 _ (hηs_mem _).1 (hηs_mono hmn) x)
        (hu_bdd x)
    have hl_meas : Measurable l :=
      measurable_of_tendsto_metrizable (fun n ↦ hg_meas _ (hθs_mem n).1) (tendsto_pi_nhds.2 hl_tend)
    have hu_meas : Measurable u :=
      measurable_of_tendsto_metrizable (fun n ↦ hg_meas _ (hηs_mem n).1) (tendsto_pi_nhds.2 hu_tend)
    have hl_bdd_pt : ∀ x, 0 ≤ l x ∧ l x ≤ H x := fun x ↦
      ⟨le_ciInf fun n ↦ (hg_bdd _ (hθs_mem n).1 x).1,
       (ciInf_le (hl_bdd x) 0).trans (hg_bdd _ (hθs_mem 0).1 x).2⟩
    have hu_bdd_pt : ∀ x, 0 ≤ u x ∧ u x ≤ H x := fun x ↦
      ⟨(hg_bdd _ (hηs_mem 0).1 x).1.trans (le_ciSup (hu_bdd x) 0),
       ciSup_le fun n ↦ (hg_bdd _ (hηs_mem n).1 x).2⟩
    have hl_int : Integrable l μ := hH_int.mono' hl_meas.aestronglyMeasurable
      (ae_of_all μ fun x ↦ by rw [Real.norm_of_nonneg (hl_bdd_pt x).1]; exact (hl_bdd_pt x).2)
    have hu_int : Integrable u μ := hH_int.mono' hu_meas.aestronglyMeasurable
      (ae_of_all μ fun x ↦ by rw [Real.norm_of_nonneg (hu_bdd_pt x).1]; exact (hu_bdd_pt x).2)
    have hcov_k : ∀ θ ∈ I k, g θ ∈ functionBracket l u := fun θ hθ x ↦ by
      obtain ⟨n₁, hn₁⟩ := hθs_le θ hθ; obtain ⟨n₂, hn₂⟩ := hηs_ge θ hθ
      exact ⟨(ciInf_le (hl_bdd x) n₁).trans (hg_mono _ (hθs_mem n₁).1 _ hθ.1 hn₁ x),
        (hg_mono _ hθ.1 _ (hηs_mem n₂).1 hn₂ x).trans (le_ciSup (hu_bdd x) n₂)⟩
    have hlu_le : ∀ x, l x ≤ u x := fun x ↦
      let ⟨θ₀, hθ₀⟩ := hk_ne; (hcov_k θ₀ hθ₀ x).1.trans (hcov_k θ₀ hθ₀ x).2
    have hdct : ∀ (s : ℕ → ℝ) (lim : α → ℝ), (∀ n, s n ∈ I k) →
        (∀ x, Tendsto (fun n ↦ g (s n) x) atTop (𝓝 (lim x))) →
        Tendsto (fun n ↦ ∫ x, g (s n) x ∂μ) atTop (𝓝 (∫ x, lim x ∂μ)) :=
      fun s lim hs ht ↦ tendsto_integral_of_dominated_convergence H
        (fun n ↦ (hg_meas _ (hs n).1).aestronglyMeasurable) hH_int
        (fun n ↦ ae_of_all μ fun x ↦ by
          rw [Real.norm_of_nonneg (hg_bdd _ (hs n).1 x).1]; exact (hg_bdd _ (hs n).1 x).2)
        (ae_of_all μ ht)
    have hil_ge : ((k : ℝ) * (ε / 2)) ≤ ∫ x, l x ∂μ :=
      ge_of_tendsto (hdct θs l hθs_mem hl_tend) (Eventually.of_forall fun n ↦ (hθs_mem n).2.1)
    have hiu_le : ∫ x, u x ∂μ ≤ ((k : ℝ) + 1) * (ε / 2) :=
      le_of_tendsto (hdct ηs u hηs_mem hu_tend) (Eventually.of_forall fun n ↦ (hηs_mem n).2.2)
    have hgap : ∫ x, (u x - l x) ∂μ ≤ ε := by rw [integral_sub hu_int hl_int]; linarith
    exact ⟨(l, u), ⟨hl_int, hu_int, hlu_le, hgap⟩, hl_meas, hu_meas,
      fun x ↦ ⟨(hl_bdd_pt x).1, (hu_bdd_pt x).2⟩, hcov_k⟩
  let bracket : Fin K → (α → ℝ) × (α → ℝ) := fun k ↦
    if hk : (I k).Nonempty then Classical.choose (hbuild k hk) else (0, 0)
  let act : Finset (Fin K) := (Finset.univ : Finset (Fin K)).filter fun k ↦ (I k).Nonempty
  have hact_ne : act.Nonempty := by
    obtain ⟨k₀, hk₀⟩ := hI_cov a ⟨le_rfl, hab⟩
    exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, a, hk₀⟩⟩
  refine ⟨act.image bracket, ⟨fun p hp ↦ ?_, ?_⟩, fun p hp ↦ ?_, ?_, hact_ne.image bracket⟩
  · obtain ⟨k, hk_act, rfl⟩ := Finset.mem_image.mp hp
    have hk : (I k).Nonempty := (Finset.mem_filter.mp hk_act).2
    simpa [bracket, hk] using (Classical.choose_spec (hbuild k hk)).1
  · rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨k, hθk⟩ := hI_cov θ hθ
    have hk : (I k).Nonempty := ⟨θ, hθk⟩
    have hmem : bracket k ∈ act.image bracket :=
      Finset.mem_image_of_mem bracket (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    refine ⟨bracket k, hmem, ?_⟩
    simpa [bracket, hk] using (Classical.choose_spec (hbuild k hk)).2.2.2.2 θ hθk
  · obtain ⟨k, hk_act, rfl⟩ := Finset.mem_image.mp hp
    have hk : (I k).Nonempty := (Finset.mem_filter.mp hk_act).2
    have hspec := Classical.choose_spec (hbuild k hk)
    simpa [bracket, hk] using ⟨hspec.2.1, hspec.2.2.1, hspec.2.2.2.1⟩
  · exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin K))

/-- Constructive finite measurable $L^1(\mu)$ $\varepsilon$-bracketing cover for a monotone
parametric family $g : \mathbb{R} \to \alpha \to \mathbb{R}$ over $[a, b]$ dominated by
$0 \le g_\theta(x) \le H(x)$ with $H \in L^1(\mu)$: there exists a measurable cover $J$ of
cardinality at most $2 \lceil (\int H\,d\mu) / \varepsilon \rceil + 3$. -/
theorem exists_isBracketingCover_monotone {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a b : ℝ} (hab : a ≤ b) {g : ℝ → α → ℝ}
    (hg_meas : ∀ θ ∈ Set.Icc a b, Measurable (g θ))
    (hg_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g θ₁ x ≤ g θ₂ x)
    {H : α → ℝ} (hH_int : Integrable H μ)
    (hg_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g θ x ∧ g θ x ≤ H x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Finset ((α → ℝ) × (α → ℝ)),
      IsBracketingCover μ ε (g '' Set.Icc a b) J ∧
      (∀ p ∈ J, Measurable p.1 ∧ Measurable p.2) ∧
      J.card ≤ 2 * Nat.ceil ((∫ x, H x ∂μ) / ε) + 3 := by
  obtain ⟨J, hcov, hmeas, hcard, _⟩ :=
    exists_isBracketingCover_monotone_aux hab hg_meas hg_mono hH_int hg_bdd hε
  exact ⟨J, hcov, fun p hp ↦ ⟨(hmeas p hp).1, (hmeas p hp).2.1⟩, by omega⟩

/-- Constructive $L^1(\mu)$ bracketing number bound for a monotone parametric family on $[a, b]$:
$N_{[\,]}(\varepsilon, \{g_\theta : \theta \in [a, b]\}, L^1(\mu)) \le
2 \lceil (\int H\,d\mu) / \varepsilon \rceil + 3$. -/
theorem bracketingNumber_monotone_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a b : ℝ} (hab : a ≤ b) {g : ℝ → α → ℝ}
    (hg_meas : ∀ θ ∈ Set.Icc a b, Measurable (g θ))
    (hg_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g θ₁ x ≤ g θ₂ x)
    {H : α → ℝ} (hH_int : Integrable H μ)
    (hg_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g θ x ∧ g θ x ≤ H x)
    {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber μ ε (g '' Set.Icc a b) ≤
      ((2 * Nat.ceil ((∫ x, H x ∂μ) / ε) + 3 : ℕ) : ℕ∞) := by
  obtain ⟨J, hcov, _, hcard⟩ :=
    exists_isBracketingCover_monotone hab hg_meas hg_mono hH_int hg_bdd hε
  exact (bracketingNumber_le_card hcov).trans (Nat.cast_le.mpr hcard)

/-- Constructive finite measurable $L^1(\mu)$ $\varepsilon$-bracketing cover for an antitone
parametric family $g : \mathbb{R} \to \alpha \to \mathbb{R}$ over $[a, b]$. -/
theorem exists_isBracketingCover_antitone {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a b : ℝ} (hab : a ≤ b) {g : ℝ → α → ℝ}
    (hg_meas : ∀ θ ∈ Set.Icc a b, Measurable (g θ))
    (hg_anti : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g θ₂ x ≤ g θ₁ x)
    {H : α → ℝ} (hH_int : Integrable H μ)
    (hg_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g θ x ∧ g θ x ≤ H x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Finset ((α → ℝ) × (α → ℝ)),
      IsBracketingCover μ ε (g '' Set.Icc a b) J ∧
      (∀ p ∈ J, Measurable p.1 ∧ Measurable p.2) ∧
      J.card ≤ 2 * Nat.ceil ((∫ x, H x ∂μ) / ε) + 3 := by
  let g' : ℝ → α → ℝ := fun θ ↦ g (-θ)
  have himg : g' '' Set.Icc (-b) (-a) = g '' Set.Icc a b := by
    ext f; simp only [Set.mem_image, Set.mem_Icc, g']
    exact ⟨fun ⟨θ, hθ, hf⟩ ↦ ⟨-θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, hf⟩,
      fun ⟨θ, hθ, hf⟩ ↦ ⟨-θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, by simpa using hf⟩⟩
  rw [← himg]
  exact exists_isBracketingCover_monotone (neg_le_neg hab)
    (fun θ hθ ↦ hg_meas (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
    (fun θ₁ h₁ θ₂ h₂ hle x ↦ hg_anti (-θ₂) ⟨by linarith [h₂.2], by linarith [h₂.1]⟩
      (-θ₁) ⟨by linarith [h₁.2], by linarith [h₁.1]⟩ (neg_le_neg hle) x)
    hH_int (fun θ hθ x ↦ hg_bdd (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ x) hε

/-- Constructive $L^1(\mu)$ bracketing number bound for an antitone parametric family on $[a, b]$.
-/
theorem bracketingNumber_antitone_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a b : ℝ} (hab : a ≤ b) {g : ℝ → α → ℝ}
    (hg_meas : ∀ θ ∈ Set.Icc a b, Measurable (g θ))
    (hg_anti : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g θ₂ x ≤ g θ₁ x)
    {H : α → ℝ} (hH_int : Integrable H μ)
    (hg_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g θ x ∧ g θ x ≤ H x)
    {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber μ ε (g '' Set.Icc a b) ≤
      ((2 * Nat.ceil ((∫ x, H x ∂μ) / ε) + 3 : ℕ) : ℕ∞) := by
  obtain ⟨J, hcov, _, hcard⟩ :=
    exists_isBracketingCover_antitone hab hg_meas hg_anti hH_int hg_bdd hε
  exact (bracketingNumber_le_card hcov).trans (Nat.cast_le.mpr hcard)

/-- Finite-measure specialization of `exists_isBracketingCover_monotone` for uniformly bounded
monotone families $0 \le g_\theta(x) \le M$. -/
theorem exists_isBracketingCover_monotone_of_bdd {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) {g : ℝ → α → ℝ}
    (hg_meas : ∀ θ ∈ Set.Icc a b, Measurable (g θ))
    (hg_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g θ₁ x ≤ g θ₂ x)
    {M : ℝ} (hg_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g θ x ∧ g θ x ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Finset ((α → ℝ) × (α → ℝ)),
      IsBracketingCover μ ε (g '' Set.Icc a b) J ∧
      (∀ p ∈ J, Measurable p.1 ∧ Measurable p.2) ∧
      J.card ≤ 2 * Nat.ceil (M * μ.real Set.univ / ε) + 3 := by
  simpa [integral_const, smul_eq_mul, mul_comm] using
    exists_isBracketingCover_monotone hab hg_meas hg_mono (integrable_const M) hg_bdd hε

/-- Finite-measure specialization of `bracketingNumber_monotone_le` for uniformly bounded
monotone families $0 \le g_\theta(x) \le M$. -/
theorem bracketingNumber_monotone_le_of_bdd {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) {g : ℝ → α → ℝ}
    (hg_meas : ∀ θ ∈ Set.Icc a b, Measurable (g θ))
    (hg_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g θ₁ x ≤ g θ₂ x)
    {M : ℝ} (hg_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g θ x ∧ g θ x ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber μ ε (g '' Set.Icc a b) ≤
      ((2 * Nat.ceil (M * μ.real Set.univ / ε) + 3 : ℕ) : ℕ∞) := by
  obtain ⟨J, hcov, _, hcard⟩ :=
    exists_isBracketingCover_monotone_of_bdd μ hab hg_meas hg_mono hg_bdd hε
  exact (bracketingNumber_le_card hcov).trans (Nat.cast_le.mpr hcard)

/-- Pointwise difference of two finite bracketing covers: $(l_1 - u_2, u_1 - l_2)$ covers
$f_1 - f_2$ at width $\varepsilon_1 + \varepsilon_2$. -/
theorem IsBracketingCover.sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ε₁ ε₂ : ℝ} {ℱ₁ ℱ₂ : Set (α → ℝ)} {B₁ B₂ : Finset ((α → ℝ) × (α → ℝ))}
    [DecidableEq ((α → ℝ) × (α → ℝ))]
    (h₁ : IsBracketingCover μ ε₁ ℱ₁ B₁) (h₂ : IsBracketingCover μ ε₂ ℱ₂ B₂) :
    IsBracketingCover μ (ε₁ + ε₂) (Set.image2 (fun f₁ f₂ x ↦ f₁ x - f₂ x) ℱ₁ ℱ₂)
      ((B₁ ×ˢ B₂).image fun pq ↦ (fun x ↦ pq.1.1 x - pq.2.2 x, fun x ↦ pq.1.2 x - pq.2.1 x)) := by
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · obtain ⟨⟨p₁, p₂⟩, hpq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hpq
    have hb₁ := h₁.1 p₁ hp₁
    have hb₂ := h₂.1 p₂ hp₂
    refine ⟨hb₁.integrable_left.sub hb₂.integrable_right,
      hb₁.integrable_right.sub hb₂.integrable_left,
      fun x ↦ sub_le_sub (hb₁.le x) (hb₂.le x), ?_⟩
    have hi₁ : Integrable (fun x ↦ p₁.2 x - p₁.1 x) μ :=
      hb₁.integrable_right.sub hb₁.integrable_left
    have hi₂ : Integrable (fun x ↦ p₂.2 x - p₂.1 x) μ :=
      hb₂.integrable_right.sub hb₂.integrable_left
    have hrew : (fun x ↦ (p₁.2 x - p₂.1 x) - (p₁.1 x - p₂.2 x)) =
        fun x ↦ (p₁.2 x - p₁.1 x) + (p₂.2 x - p₂.1 x) := by ext x; ring
    rw [hrew, integral_add hi₁ hi₂]
    exact add_le_add hb₁.integral_sub_le hb₂.integral_sub_le
  · rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    obtain ⟨p₁, hp₁, hmem₁⟩ := h₁.2 f₁ hf₁
    obtain ⟨p₂, hp₂, hmem₂⟩ := h₂.2 f₂ hf₂
    refine ⟨(fun x ↦ p₁.1 x - p₂.2 x, fun x ↦ p₁.2 x - p₂.1 x),
      Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_product.mpr ⟨hp₁, hp₂⟩, rfl⟩,
      fun x ↦ ⟨sub_le_sub (hmem₁ x).1 (hmem₂ x).2, sub_le_sub (hmem₁ x).2 (hmem₂ x).1⟩⟩

/-- Submultiplicativity of `bracketingNumber` under pointwise set differences. -/
theorem bracketingNumber_image2_sub_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ε₁ ε₂ : ℝ) (ℱ₁ ℱ₂ : Set (α → ℝ)) :
    bracketingNumber μ (ε₁ + ε₂) (Set.image2 (fun f₁ f₂ x ↦ f₁ x - f₂ x) ℱ₁ ℱ₂) ≤
      bracketingNumber μ ε₁ ℱ₁ * bracketingNumber μ ε₂ ℱ₂ := by
  classical
  rcases eq_top_or_lt_top (bracketingNumber μ ε₁ ℱ₁) with h₁ | h₁
  · rcases eq_zero_or_pos (bracketingNumber μ ε₂ ℱ₂) with h₂0 | h₂pos
    · have hℱ₂ : ℱ₂ = ∅ := bracketingNumber_eq_zero_iff.mp h₂0
      simp [hℱ₂]
    · rw [h₁, ENat.top_mul (ne_of_gt h₂pos)]; exact le_top
  rcases eq_top_or_lt_top (bracketingNumber μ ε₂ ℱ₂) with h₂ | h₂
  · rcases eq_zero_or_pos (bracketingNumber μ ε₁ ℱ₁) with h₁0 | h₁pos
    · have hℱ₁ : ℱ₁ = ∅ := bracketingNumber_eq_zero_iff.mp h₁0
      simp [hℱ₁]
    · rw [h₂, ENat.mul_top (ne_of_gt h₁pos)]; exact le_top
  obtain ⟨B₁, hB₁, hcard₁⟩ := exists_isBracketingCover_card_eq h₁
  obtain ⟨B₂, hB₂, hcard₂⟩ := exists_isBracketingCover_card_eq h₂
  exact (bracketingNumber_le_card (hB₁.sub hB₂)).trans
    ((Nat.cast_le.mpr (Finset.card_image_le.trans (Finset.card_product B₁ B₂).le)).trans_eq
      (by push_cast; rw [hcard₁, hcard₂]))

private lemma two_mul_ceil_div_half_add_three_le (M ε : ℝ) :
    2 * Nat.ceil (M / (ε / 2)) + 3 ≤ 4 * Nat.ceil (M / ε) + 4 := by
  have hceil : Nat.ceil (M / (ε / 2)) ≤ 2 * Nat.ceil (M / ε) := by
    refine Nat.ceil_le.2 ?_
    have h1 : M / (ε / 2) = 2 * (M / ε) := by ring
    have h2 : M / ε ≤ (Nat.ceil (M / ε) : ℝ) := Nat.le_ceil _
    rw [h1]; push_cast; linarith
  omega

/-- Constructive finite measurable $L^1(\mu)$ $\varepsilon$-bracketing cover for the pairwise
difference of two monotone bounded classes over $[a, b]$. -/
theorem exists_isBracketingCover_diff_monotone {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a b : ℝ} (hab : a ≤ b) {g₁ g₂ : ℝ → α → ℝ}
    (hg₁_meas : ∀ θ ∈ Set.Icc a b, Measurable (g₁ θ))
    (hg₂_meas : ∀ θ ∈ Set.Icc a b, Measurable (g₂ θ))
    (hg₁_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g₁ θ₁ x ≤ g₁ θ₂ x)
    (hg₂_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g₂ θ₁ x ≤ g₂ θ₂ x)
    {H : α → ℝ} (hH_int : Integrable H μ)
    (hg₁_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g₁ θ x ∧ g₁ θ x ≤ H x)
    (hg₂_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g₂ θ x ∧ g₂ θ x ≤ H x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Finset ((α → ℝ) × (α → ℝ)),
      IsBracketingCover μ ε
        (Set.image2 (fun f₁ f₂ x ↦ f₁ x - f₂ x) (g₁ '' Set.Icc a b) (g₂ '' Set.Icc a b)) J ∧
      (∀ p ∈ J, Measurable p.1 ∧ Measurable p.2) ∧
      J.card ≤ (4 * Nat.ceil ((∫ x, H x ∂μ) / ε) + 4) ^ 2 := by
  classical
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨B₁, hB₁, hm₁, hc₁⟩ :=
    exists_isBracketingCover_monotone hab hg₁_meas hg₁_mono hH_int hg₁_bdd hε2
  obtain ⟨B₂, hB₂, hm₂, hc₂⟩ :=
    exists_isBracketingCover_monotone hab hg₂_meas hg₂_mono hH_int hg₂_bdd hε2
  let J := (B₁ ×ˢ B₂).image fun pq ↦ (fun x ↦ pq.1.1 x - pq.2.2 x, fun x ↦ pq.1.2 x - pq.2.1 x)
  have hcov : IsBracketingCover μ ε
      (Set.image2 (fun f₁ f₂ x ↦ f₁ x - f₂ x) (g₁ '' Set.Icc a b) (g₂ '' Set.Icc a b)) J := by
    have hsub := hB₁.sub hB₂
    rwa [add_halves] at hsub
  refine ⟨J, hcov, fun p hp ↦ ?_, ?_⟩
  · obtain ⟨⟨p₁, p₂⟩, hpq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hpq
    exact ⟨(hm₁ p₁ hp₁).1.sub (hm₂ p₂ hp₂).2, (hm₁ p₁ hp₁).2.sub (hm₂ p₂ hp₂).1⟩
  · have h₁ : B₁.card ≤ 4 * Nat.ceil ((∫ x, H x ∂μ) / ε) + 4 :=
      hc₁.trans (two_mul_ceil_div_half_add_three_le _ _)
    have h₂ : B₂.card ≤ 4 * Nat.ceil ((∫ x, H x ∂μ) / ε) + 4 :=
      hc₂.trans (two_mul_ceil_div_half_add_three_le _ _)
    exact (Finset.card_image_le.trans (Finset.card_product B₁ B₂).le).trans
      ((Nat.mul_le_mul h₁ h₂).trans_eq (sq _).symm)

/-- $L^1(\mu)$ bracketing number bound for the pairwise difference of two monotone bounded classes
over $[a, b]$. -/
theorem bracketingNumber_diff_monotone_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a b : ℝ} (hab : a ≤ b) {g₁ g₂ : ℝ → α → ℝ}
    (hg₁_meas : ∀ θ ∈ Set.Icc a b, Measurable (g₁ θ))
    (hg₂_meas : ∀ θ ∈ Set.Icc a b, Measurable (g₂ θ))
    (hg₁_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g₁ θ₁ x ≤ g₁ θ₂ x)
    (hg₂_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g₂ θ₁ x ≤ g₂ θ₂ x)
    {H : α → ℝ} (hH_int : Integrable H μ)
    (hg₁_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g₁ θ x ∧ g₁ θ x ≤ H x)
    (hg₂_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g₂ θ x ∧ g₂ θ x ≤ H x)
    {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber μ ε
        (Set.image2 (fun f₁ f₂ x ↦ f₁ x - f₂ x) (g₁ '' Set.Icc a b) (g₂ '' Set.Icc a b)) ≤
      (((4 * Nat.ceil ((∫ x, H x ∂μ) / ε) + 4) ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨J, hcov, _, hcard⟩ := exists_isBracketingCover_diff_monotone hab hg₁_meas hg₂_meas
    hg₁_mono hg₂_mono hH_int hg₁_bdd hg₂_bdd hε
  exact (bracketingNumber_le_card hcov).trans (Nat.cast_le.mpr hcard)

/-- Constructive finite measurable $L^1(\mu)$ $\varepsilon$-bracketing cover for the difference
class $\theta \mapsto (x \mapsto g_1(\theta, x) - g_2(\theta, x))$ ($\theta \in [a, b]$) of two
monotone bounded families dominated by $H \in L^1(\mu)$, of cardinality at most
$(4 \lceil (\int H\,d\mu) / \varepsilon \rceil + 4)^2$. -/
theorem exists_isBracketingCover_sub_monotone {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a b : ℝ} (hab : a ≤ b) {g₁ g₂ : ℝ → α → ℝ}
    (hg₁_meas : ∀ θ ∈ Set.Icc a b, Measurable (g₁ θ))
    (hg₂_meas : ∀ θ ∈ Set.Icc a b, Measurable (g₂ θ))
    (hg₁_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g₁ θ₁ x ≤ g₁ θ₂ x)
    (hg₂_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g₂ θ₁ x ≤ g₂ θ₂ x)
    {H : α → ℝ} (hH_int : Integrable H μ)
    (hg₁_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g₁ θ x ∧ g₁ θ x ≤ H x)
    (hg₂_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g₂ θ x ∧ g₂ θ x ≤ H x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Finset ((α → ℝ) × (α → ℝ)),
      IsBracketingCover μ ε ((fun θ x ↦ g₁ θ x - g₂ θ x) '' Set.Icc a b) J ∧
      (∀ p ∈ J, Measurable p.1 ∧ Measurable p.2) ∧
      J.card ≤ (4 * Nat.ceil ((∫ x, H x ∂μ) / ε) + 4) ^ 2 := by
  obtain ⟨J, hcov, hmeas, hcard⟩ := exists_isBracketingCover_diff_monotone hab hg₁_meas hg₂_meas
    hg₁_mono hg₂_mono hH_int hg₁_bdd hg₂_bdd hε
  have hsub : (fun θ x ↦ g₁ θ x - g₂ θ x) '' Set.Icc a b ⊆
      Set.image2 (fun f₁ f₂ x ↦ f₁ x - f₂ x) (g₁ '' Set.Icc a b) (g₂ '' Set.Icc a b) := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨g₁ θ, ⟨θ, hθ, rfl⟩, g₂ θ, ⟨θ, hθ, rfl⟩, rfl⟩
  exact ⟨J, hcov.mono_set hsub, hmeas, hcard⟩

/-- $L^1(\mu)$ bracketing number bound for $\theta \mapsto (x \mapsto g_1(\theta, x) -
g_2(\theta, x))$ ($\theta \in [a, b]$): $N_{[\,]}(\varepsilon, \mathcal{F}, L^1(\mu)) \le
(4 \lceil (\int H\,d\mu) / \varepsilon \rceil + 4)^2$. -/
theorem bracketingNumber_sub_monotone_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a b : ℝ} (hab : a ≤ b) {g₁ g₂ : ℝ → α → ℝ}
    (hg₁_meas : ∀ θ ∈ Set.Icc a b, Measurable (g₁ θ))
    (hg₂_meas : ∀ θ ∈ Set.Icc a b, Measurable (g₂ θ))
    (hg₁_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g₁ θ₁ x ≤ g₁ θ₂ x)
    (hg₂_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g₂ θ₁ x ≤ g₂ θ₂ x)
    {H : α → ℝ} (hH_int : Integrable H μ)
    (hg₁_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g₁ θ x ∧ g₁ θ x ≤ H x)
    (hg₂_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g₂ θ x ∧ g₂ θ x ≤ H x)
    {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber μ ε ((fun θ x ↦ g₁ θ x - g₂ θ x) '' Set.Icc a b) ≤
      (((4 * Nat.ceil ((∫ x, H x ∂μ) / ε) + 4) ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨J, hcov, _, hcard⟩ := exists_isBracketingCover_sub_monotone hab hg₁_meas hg₂_meas
    hg₁_mono hg₂_mono hH_int hg₁_bdd hg₂_bdd hε
  exact (bracketingNumber_le_card hcov).trans (Nat.cast_le.mpr hcard)

/-- Any measurable monotone bounded parametric family on $[a, b]$ dominated by $H \in L^1(P)$
is $P$-Glivenko–Cantelli. -/
theorem isGlivenkoCantelli_of_monotone {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {a b : ℝ} (hab : a ≤ b) {g : ℝ → α → ℝ}
    (hg_meas : ∀ θ ∈ Set.Icc a b, Measurable (g θ))
    (hg_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g θ₁ x ≤ g θ₂ x)
    {H : α → ℝ} (hH_int : Integrable H P)
    (hg_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g θ x ∧ g θ x ≤ H x) :
    IsGlivenkoCantelli P (g '' Set.Icc a b) := by
  refine isGlivenkoCantelli_of_forall_exists_measurable_isBracketingCover P ?_ fun ε hε ↦ ?_
  · rintro _ ⟨θ, hθ, rfl⟩; exact (hg_meas θ hθ).aemeasurable
  · obtain ⟨J, hcov, hm, _⟩ :=
      exists_isBracketingCover_monotone hab hg_meas hg_mono hH_int hg_bdd hε
    exact ⟨J, hcov, hm⟩

/-- The difference of two measurable monotone bounded parametric families on $[a, b]$ dominated by
$H \in L^1(P)$ is $P$-Glivenko–Cantelli. -/
theorem isGlivenkoCantelli_sub_monotone {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {a b : ℝ} (hab : a ≤ b) {g₁ g₂ : ℝ → α → ℝ}
    (hg₁_meas : ∀ θ ∈ Set.Icc a b, Measurable (g₁ θ))
    (hg₂_meas : ∀ θ ∈ Set.Icc a b, Measurable (g₂ θ))
    (hg₁_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g₁ θ₁ x ≤ g₁ θ₂ x)
    (hg₂_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g₂ θ₁ x ≤ g₂ θ₂ x)
    {H : α → ℝ} (hH_int : Integrable H P)
    (hg₁_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g₁ θ x ∧ g₁ θ x ≤ H x)
    (hg₂_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g₂ θ x ∧ g₂ θ x ≤ H x) :
    IsGlivenkoCantelli P ((fun θ x ↦ g₁ θ x - g₂ θ x) '' Set.Icc a b) := by
  refine isGlivenkoCantelli_of_forall_exists_measurable_isBracketingCover P ?_ fun ε hε ↦ ?_
  · rintro _ ⟨θ, hθ, rfl⟩; exact ((hg₁_meas θ hθ).sub (hg₂_meas θ hθ)).aemeasurable
  · obtain ⟨J, hcov, hm, _⟩ := exists_isBracketingCover_sub_monotone hab hg₁_meas hg₂_meas
      hg₁_mono hg₂_mono hH_int hg₁_bdd hg₂_bdd hε
    exact ⟨J, hcov, hm⟩

end MonotoneBracketing

/-! ### 3. $L^1(\mu)$ Covering Numbers from Bracketing and Finite-Support $L^1$ Entropy -/

section L1Covering

variable {α : Type*} [MeasurableSpace α]

/-- A finite external $L^1(\mu)$ $\varepsilon$-covering of $\mathcal{F}$: every $f \in
\mathcal{F}$ lies within strict $L^1(\mu)$ distance $\varepsilon$ of some $g \in C$, with
$f - g \in L^1(\mu)$. -/
def IsL1Covering (ε : ℝ) (ℱ : Set (α → ℝ)) (μ : Measure α) (C : Finset (α → ℝ)) : Prop :=
  ∀ f ∈ ℱ, ∃ g ∈ C, Integrable (fun x ↦ f x - g x) μ ∧ ∫ x, |f x - g x| ∂μ < ε

/-- Definitional expansion of `IsL1Covering`. -/
lemma isL1Covering_def (ε : ℝ) (ℱ : Set (α → ℝ)) (μ : Measure α) (C : Finset (α → ℝ)) :
    IsL1Covering ε ℱ μ C =
      (∀ f ∈ ℱ, ∃ g ∈ C, Integrable (fun x ↦ f x - g x) μ ∧ ∫ x, |f x - g x| ∂μ < ε) := rfl

/-- Characterization of `IsL1Covering`. -/
theorem isL1Covering_iff {ε : ℝ} {ℱ : Set (α → ℝ)} {μ : Measure α}
    {C : Finset (α → ℝ)} :
    IsL1Covering ε ℱ μ C ↔
      ∀ f ∈ ℱ, ∃ g ∈ C, Integrable (fun x ↦ f x - g x) μ ∧ ∫ x, |f x - g x| ∂μ < ε := Iff.rfl

/-- The empty finset $L^1(\mu)$-covers the empty class at every scale $\varepsilon$. -/
theorem isL1Covering_empty_both (ε : ℝ) (μ : Measure α) :
    IsL1Covering ε (∅ : Set (α → ℝ)) μ ∅ := by simp [isL1Covering_iff]

/-- The empty finset $L^1(\mu)$-covers $\mathcal{F}$ iff $\mathcal{F} = \emptyset$. -/
@[simp] theorem isL1Covering_empty_right {ε : ℝ} {ℱ : Set (α → ℝ)} {μ : Measure α} :
    IsL1Covering ε ℱ μ ∅ ↔ ℱ = ∅ :=
  ⟨fun hcov ↦ eq_empty_iff_forall_notMem.mpr fun f hf ↦
    let ⟨_, hg, _⟩ := hcov f hf; Finset.notMem_empty _ hg,
    fun h ↦ by rw [h]; exact isL1Covering_empty_both ε μ⟩

/-- Any $L^1(\mu)$ covering of a nonempty class $\mathcal{F}$ is nonempty. -/
theorem IsL1Covering.nonempty_of_nonempty {ε : ℝ} {ℱ : Set (α → ℝ)} {μ : Measure α}
    {C : Finset (α → ℝ)} (hC : IsL1Covering ε ℱ μ C) (hℱ : ℱ.Nonempty) : C.Nonempty :=
  let ⟨f, hf⟩ := hℱ; let ⟨g, hg, _⟩ := hC f hf; ⟨g, hg⟩

/-- Any $L^1(\mu)$ covering of a nonempty class forces $0 < \varepsilon$. -/
theorem IsL1Covering.eps_pos_of_nonempty {ε : ℝ} {ℱ : Set (α → ℝ)} {μ : Measure α}
    {C : Finset (α → ℝ)} (hC : IsL1Covering ε ℱ μ C) (hℱ : ℱ.Nonempty) : 0 < ε :=
  let ⟨f, hf⟩ := hℱ
  let ⟨_, _, _, hlt⟩ := hC f hf
  (integral_nonneg fun _ ↦ abs_nonneg _).trans_lt hlt

/-- Enlarging $\varepsilon_1 \le \varepsilon_2$ preserves `IsL1Covering`. -/
theorem IsL1Covering.mono_eps {ε₁ ε₂ : ℝ} {ℱ : Set (α → ℝ)} {μ : Measure α}
    {C : Finset (α → ℝ)} (hC : IsL1Covering ε₁ ℱ μ C) (hε : ε₁ ≤ ε₂) :
    IsL1Covering ε₂ ℱ μ C := fun f hf ↦
  let ⟨g, hg, hint, hlt⟩ := hC f hf; ⟨g, hg, hint, hlt.trans_le hε⟩

/-- Restricting to a subclass $\mathcal{F} \subseteq \mathcal{G}$ preserves `IsL1Covering`. -/
theorem IsL1Covering.mono_set {ε : ℝ} {ℱ 𝒢 : Set (α → ℝ)} {μ : Measure α}
    {C : Finset (α → ℝ)} (hC : IsL1Covering ε 𝒢 μ C) (hsub : ℱ ⊆ 𝒢) :
    IsL1Covering ε ℱ μ C := fun f hf ↦ hC f (hsub hf)

/-- Union of finite $L^1(\mu)$ $\varepsilon$-coverings of $\mathcal{F}$ and $\mathcal{G}$. -/
theorem IsL1Covering.union {ε : ℝ} {ℱ 𝒢 : Set (α → ℝ)} {μ : Measure α}
    {C₁ C₂ : Finset (α → ℝ)} [DecidableEq (α → ℝ)]
    (h₁ : IsL1Covering ε ℱ μ C₁) (h₂ : IsL1Covering ε 𝒢 μ C₂) :
    IsL1Covering ε (ℱ ∪ 𝒢) μ (C₁ ∪ C₂) := fun f hf ↦ hf.elim
  (fun hf₁ ↦ let ⟨g, hg, hint, hlt⟩ := h₁ f hf₁
    ⟨g, Finset.mem_union_left C₂ hg, hint, hlt⟩)
  (fun hf₂ ↦ let ⟨g, hg, hint, hlt⟩ := h₂ f hf₂
    ⟨g, Finset.mem_union_right C₁ hg, hint, hlt⟩)

/-- The external $L^1(\mu)$ $\varepsilon$-covering number $N_1(\varepsilon, \mathcal{F}, \mu)
\in \mathbb{N} \cup \{\infty\}$ ($\top$ when no finite $L^1(\mu)$ $\varepsilon$-covering exists).
-/
def coveringNumberL1 (ε : ℝ) (ℱ : Set (α → ℝ)) (μ : Measure α) : ℕ∞ :=
  sInf ((fun C : Finset (α → ℝ) ↦ (C.card : ℕ∞)) '' {C | IsL1Covering ε ℱ μ C})

/-- Definitional expansion of `coveringNumberL1`. -/
lemma coveringNumberL1_def (ε : ℝ) (ℱ : Set (α → ℝ)) (μ : Measure α) :
    coveringNumberL1 ε ℱ μ =
      sInf ((fun C : Finset (α → ℝ) ↦ (C.card : ℕ∞)) '' {C | IsL1Covering ε ℱ μ C}) := rfl

/-- Every finite $L^1(\mu)$ $\varepsilon$-covering $C$ gives `coveringNumberL1 ≤ C.card`. -/
theorem coveringNumberL1_le_card {ε : ℝ} {ℱ : Set (α → ℝ)} {μ : Measure α}
    {C : Finset (α → ℝ)} (hC : IsL1Covering ε ℱ μ C) :
    coveringNumberL1 ε ℱ μ ≤ C.card := csInf_le (OrderBot.bddBelow _) ⟨C, hC, rfl⟩

/-- The $L^1(\mu)$ covering number of the empty class is `0`. -/
@[simp, grind =] theorem coveringNumberL1_empty (ε : ℝ) (μ : Measure α) :
    coveringNumberL1 ε (∅ : Set (α → ℝ)) μ = 0 :=
  nonpos_iff_eq_zero.mp (by simpa using coveringNumberL1_le_card (isL1Covering_empty_both ε μ))

/-- `coveringNumberL1 ε ℱ μ` vanishes iff $\mathcal{F} = \emptyset$. -/
@[simp] theorem coveringNumberL1_eq_zero_iff {ε : ℝ} {ℱ : Set (α → ℝ)} {μ : Measure α} :
    coveringNumberL1 ε ℱ μ = 0 ↔ ℱ = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ coveringNumberL1_empty ε μ⟩
  by_contra hne
  have hone : (1 : ℕ∞) ≤ coveringNumberL1 ε ℱ μ := by
    rw [coveringNumberL1_def]
    refine le_sInf fun _ ⟨C, hC, hEq⟩ ↦ hEq ▸ Nat.cast_le.mpr
      (Nat.succ_le_of_lt (hC.nonempty_of_nonempty (nonempty_iff_ne_empty.mpr hne)).card_pos)
  exact absurd (hone.trans_eq h0) (by simp)

/-- `coveringNumberL1 ε ℱ μ` is strictly positive iff $\mathcal{F}$ is nonempty. -/
theorem coveringNumberL1_pos_iff {ε : ℝ} {ℱ : Set (α → ℝ)} {μ : Measure α} :
    0 < coveringNumberL1 ε ℱ μ ↔ ℱ.Nonempty := by
  rw [pos_iff_ne_zero, ne_eq, coveringNumberL1_eq_zero_iff, nonempty_iff_ne_empty]

/-- `coveringNumberL1 ε ℱ μ ≠ ⊤` iff a finite $L^1(\mu)$ $\varepsilon$-covering exists. -/
theorem coveringNumberL1_ne_top_iff {ε : ℝ} {ℱ : Set (α → ℝ)} {μ : Measure α} :
    coveringNumberL1 ε ℱ μ ≠ ⊤ ↔ ∃ C, IsL1Covering ε ℱ μ C := by
  rw [coveringNumberL1_def]
  refine ⟨fun hne ↦ ?_, fun ⟨C, hC⟩ ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top C.card) (coveringNumberL1_le_card hC)⟩
  by_contra! hall
  have hemp : ((fun C : Finset (α → ℝ) ↦ (C.card : ℕ∞)) '' {C | IsL1Covering ε ℱ μ C}) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨C, hC, _⟩ ↦ hall C hC
  exact hne (by rw [hemp, sInf_empty])

/-- `coveringNumberL1 ε ℱ μ < ⊤` iff a finite $L^1(\mu)$ $\varepsilon$-covering exists. -/
theorem coveringNumberL1_lt_top_iff {ε : ℝ} {ℱ : Set (α → ℝ)} {μ : Measure α} :
    coveringNumberL1 ε ℱ μ < ⊤ ↔ ∃ C, IsL1Covering ε ℱ μ C :=
  lt_top_iff_ne_top.trans coveringNumberL1_ne_top_iff

/-- `coveringNumberL1 ε ℱ μ = ⊤` iff no finite $L^1(\mu)$ $\varepsilon$-covering exists. -/
theorem coveringNumberL1_eq_top_iff {ε : ℝ} {ℱ : Set (α → ℝ)} {μ : Measure α} :
    coveringNumberL1 ε ℱ μ = ⊤ ↔ ∀ C, ¬ IsL1Covering ε ℱ μ C := by
  rw [← not_iff_not, ← ne_eq, coveringNumberL1_ne_top_iff]; push Not; rfl

/-- Attainment of minimum cardinality whenever `coveringNumberL1 ε ℱ μ < ⊤`. -/
theorem exists_isL1Covering_card_eq {ε : ℝ} {ℱ : Set (α → ℝ)} {μ : Measure α}
    (h : coveringNumberL1 ε ℱ μ < ⊤) :
    ∃ C, IsL1Covering ε ℱ μ C ∧ (C.card : ℕ∞) = coveringNumberL1 ε ℱ μ := by
  obtain ⟨C₀, hC₀⟩ := coveringNumberL1_lt_top_iff.mp h
  exact csInf_mem (s := (fun C : Finset (α → ℝ) ↦ (C.card : ℕ∞)) '' {C | IsL1Covering ε ℱ μ C})
    ⟨C₀.card, C₀, hC₀, rfl⟩

/-- A singleton $\{f\}$ has $L^1(\mu)$ covering number $1$ for every $\varepsilon > 0$. -/
@[simp] theorem coveringNumberL1_singleton {ε : ℝ} (hε : 0 < ε) (f : α → ℝ) (μ : Measure α) :
    coveringNumberL1 ε {f} μ = 1 := by
  classical
  have hcov : IsL1Covering ε {f} μ {f} := fun g hg ↦ by
    rw [mem_singleton_iff.mp hg]
    exact ⟨f, Finset.mem_singleton_self f, by simp, by simpa using hε⟩
  exact le_antisymm (by simpa using coveringNumberL1_le_card hcov)
    (Order.one_le_iff_pos.mpr (coveringNumberL1_pos_iff.mpr (singleton_nonempty f)))

/-- `coveringNumberL1` is monotone in $\mathcal{F}$ and antitone in $\varepsilon$. -/
theorem coveringNumberL1_anti_eps_mono_set {ε₁ ε₂ : ℝ} {ℱ 𝒢 : Set (α → ℝ)} {μ : Measure α}
    (hsub : ℱ ⊆ 𝒢) (hε : ε₁ ≤ ε₂) :
    coveringNumberL1 ε₂ ℱ μ ≤ coveringNumberL1 ε₁ 𝒢 μ := by
  rcases eq_top_or_lt_top (coveringNumberL1 ε₁ 𝒢 μ) with htop | hlt
  · simp [htop]
  · obtain ⟨C, hC, hcard⟩ := exists_isL1Covering_card_eq hlt
    exact hcard ▸ coveringNumberL1_le_card ((hC.mono_set hsub).mono_eps hε)

/-- Monotonicity of `coveringNumberL1` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem coveringNumberL1_mono_set (ε : ℝ) {ℱ 𝒢 : Set (α → ℝ)} (μ : Measure α) (hsub : ℱ ⊆ 𝒢) :
    coveringNumberL1 ε ℱ μ ≤ coveringNumberL1 ε 𝒢 μ :=
  coveringNumberL1_anti_eps_mono_set hsub le_rfl

/-- Antitonicity of `coveringNumberL1` under $\varepsilon_1 \le \varepsilon_2$. -/
theorem coveringNumberL1_anti_eps {ε₁ ε₂ : ℝ} (ℱ : Set (α → ℝ)) (μ : Measure α) (hε : ε₁ ≤ ε₂) :
    coveringNumberL1 ε₂ ℱ μ ≤ coveringNumberL1 ε₁ ℱ μ :=
  coveringNumberL1_anti_eps_mono_set Subset.rfl hε

/-- Subadditivity of `coveringNumberL1` over binary unions $\mathcal{F} \cup \mathcal{G}$. -/
theorem coveringNumberL1_union_le (ε : ℝ) (ℱ 𝒢 : Set (α → ℝ)) (μ : Measure α) :
    coveringNumberL1 ε (ℱ ∪ 𝒢) μ ≤ coveringNumberL1 ε ℱ μ + coveringNumberL1 ε 𝒢 μ := by
  classical
  rcases eq_top_or_lt_top (coveringNumberL1 ε ℱ μ) with h₁ | h₁
  · simp [h₁]
  rcases eq_top_or_lt_top (coveringNumberL1 ε 𝒢 μ) with h₂ | h₂
  · simp [h₂]
  obtain ⟨C₁, hC₁, hcard₁⟩ := exists_isL1Covering_card_eq h₁
  obtain ⟨C₂, hC₂, hcard₂⟩ := exists_isL1Covering_card_eq h₂
  exact (coveringNumberL1_le_card (hC₁.union hC₂)).trans
    ((Nat.cast_le.mpr (Finset.card_union_le C₁ C₂)).trans_eq (by push_cast; rw [hcard₁, hcard₂]))

private lemma isL1Covering_midpoint_image [DecidableEq (α → ℝ)] {μ : Measure α} {ε : ℝ}
    (hε : 0 < ε) {ℱ : Set (α → ℝ)} {B : Finset ((α → ℝ) × (α → ℝ))}
    (hcov : IsBracketingCover μ ε ℱ B) (hmeas : ∀ f ∈ ℱ, AEMeasurable f μ) :
    IsL1Covering ε ℱ μ (B.image fun p x ↦ (p.1 x + p.2 x) / 2) := by
  intro f hf
  obtain ⟨p, hp, hmem⟩ := hcov.2 f hf
  have hbr := hcov.1 p hp
  have hf_int : Integrable f μ := integrable_of_mem_functionBracket hbr (hmeas f hf) hmem
  have hmid_int : Integrable (fun x ↦ (p.1 x + p.2 x) / 2) μ :=
    (hbr.integrable_left.add hbr.integrable_right).div_const 2
  refine ⟨fun x ↦ (p.1 x + p.2 x) / 2, Finset.mem_image_of_mem _ hp, hf_int.sub hmid_int, ?_⟩
  have hpt : ∀ x, |f x - (p.1 x + p.2 x) / 2| ≤ (p.2 x - p.1 x) / 2 := fun x ↦
    abs_le.2 ⟨by linarith [(hmem x).1], by linarith [(hmem x).2]⟩
  calc ∫ x, |f x - (p.1 x + p.2 x) / 2| ∂μ
      ≤ ∫ x, (p.2 x - p.1 x) / 2 ∂μ :=
        integral_mono (hf_int.sub hmid_int).abs
          ((hbr.integrable_right.sub hbr.integrable_left).div_const 2) hpt
    _ = (∫ x, (p.2 x - p.1 x) ∂μ) / 2 := integral_div 2 _
    _ ≤ ε / 2 := div_le_div_of_nonneg_right hbr.integral_sub_le zero_le_two
    _ < ε := half_lt_self hε

/-- Any finite $L^1(\mu)$ $\varepsilon$-bracketing cover ($\varepsilon > 0$) of a class of
$\mu$-a.e. measurable functions induces an external $L^1(\mu)$ $\varepsilon$-covering via
bracket midpoints $x \mapsto (l(x) + u(x)) / 2$, of cardinality at most $|B|$. -/
theorem exists_isL1Covering_of_isBracketingCover {μ : Measure α} {ε : ℝ} (hε : 0 < ε)
    {ℱ : Set (α → ℝ)} {B : Finset ((α → ℝ) × (α → ℝ))}
    (hcov : IsBracketingCover μ ε ℱ B) (hmeas : ∀ f ∈ ℱ, AEMeasurable f μ) :
    ∃ C : Finset (α → ℝ), IsL1Covering ε ℱ μ C ∧ C.card ≤ B.card := by
  classical
  exact ⟨_, isL1Covering_midpoint_image hε hcov hmeas, Finset.card_image_le⟩

/-- Measurable-center refinement of `exists_isL1Covering_of_isBracketingCover`. -/
theorem exists_measurable_isL1Covering_of_isBracketingCover {μ : Measure α} {ε : ℝ} (hε : 0 < ε)
    {ℱ : Set (α → ℝ)} {B : Finset ((α → ℝ) × (α → ℝ))}
    (hcov : IsBracketingCover μ ε ℱ B) (hmB : ∀ p ∈ B, Measurable p.1 ∧ Measurable p.2)
    (hmeas : ∀ f ∈ ℱ, AEMeasurable f μ) :
    ∃ C : Finset (α → ℝ),
      IsL1Covering ε ℱ μ C ∧ (∀ g ∈ C, Measurable g) ∧ C.card ≤ B.card := by
  classical
  refine ⟨_, isL1Covering_midpoint_image hε hcov hmeas, fun g hg ↦ ?_, Finset.card_image_le⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
  exact ((hmB p hp).1.add (hmB p hp).2).div_const 2

/-- External $L^1(\mu)$ covering number is bounded above by the $L^1(\mu)$ bracketing number for
$\mu$-a.e. measurable classes at every scale $\varepsilon > 0$. -/
theorem coveringNumberL1_le_bracketingNumber {μ : Measure α} {ε : ℝ} (hε : 0 < ε)
    {ℱ : Set (α → ℝ)} (hmeas : ∀ f ∈ ℱ, AEMeasurable f μ) :
    coveringNumberL1 ε ℱ μ ≤ bracketingNumber μ ε ℱ := by
  rcases eq_top_or_lt_top (bracketingNumber μ ε ℱ) with htop | hlt
  · simp [htop]
  · obtain ⟨B, hB, hcard⟩ := exists_isBracketingCover_card_eq hlt
    obtain ⟨C, hC, hCB⟩ := exists_isL1Covering_of_isBracketingCover hε hB hmeas
    exact (coveringNumberL1_le_card hC).trans ((Nat.cast_le.mpr hCB).trans_eq hcard)

/-- Constructive measurable $L^1(\mu)$ $\varepsilon$-covering for a monotone bounded parametric
family over $[a, b]$. -/
theorem exists_isL1Covering_monotone {μ : Measure α} {a b : ℝ} (hab : a ≤ b) {g : ℝ → α → ℝ}
    (hg_meas : ∀ θ ∈ Set.Icc a b, Measurable (g θ))
    (hg_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g θ₁ x ≤ g θ₂ x)
    {H : α → ℝ} (hH_int : Integrable H μ)
    (hg_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g θ x ∧ g θ x ≤ H x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset (α → ℝ), IsL1Covering ε (g '' Set.Icc a b) μ C ∧
      (∀ f ∈ C, Measurable f) ∧ C.card ≤ 2 * Nat.ceil ((∫ x, H x ∂μ) / ε) + 3 := by
  obtain ⟨B, hcov, hm, hcard⟩ :=
    exists_isBracketingCover_monotone hab hg_meas hg_mono hH_int hg_bdd hε
  obtain ⟨C, hC, hCm, hCB⟩ := exists_measurable_isL1Covering_of_isBracketingCover hε hcov hm
    (by rintro _ ⟨θ, hθ, rfl⟩; exact (hg_meas θ hθ).aemeasurable)
  exact ⟨C, hC, hCm, hCB.trans hcard⟩

/-- External $L^1(\mu)$ covering number bound for a monotone bounded parametric family on $[a, b]$.
-/
theorem coveringNumberL1_monotone_le {μ : Measure α} {a b : ℝ} (hab : a ≤ b) {g : ℝ → α → ℝ}
    (hg_meas : ∀ θ ∈ Set.Icc a b, Measurable (g θ))
    (hg_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g θ₁ x ≤ g θ₂ x)
    {H : α → ℝ} (hH_int : Integrable H μ)
    (hg_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g θ x ∧ g θ x ≤ H x)
    {ε : ℝ} (hε : 0 < ε) :
    coveringNumberL1 ε (g '' Set.Icc a b) μ ≤
      ((2 * Nat.ceil ((∫ x, H x ∂μ) / ε) + 3 : ℕ) : ℕ∞) :=
  (coveringNumberL1_le_bracketingNumber hε
    (by rintro _ ⟨θ, hθ, rfl⟩; exact (hg_meas θ hθ).aemeasurable)).trans
      (bracketingNumber_monotone_le hab hg_meas hg_mono hH_int hg_bdd hε)

/-- External $L^1(\mu)$ covering number bound for the difference of two monotone bounded parametric
families on $[a, b]$. -/
theorem coveringNumberL1_sub_monotone_le {μ : Measure α} {a b : ℝ} (hab : a ≤ b)
    {g₁ g₂ : ℝ → α → ℝ}
    (hg₁_meas : ∀ θ ∈ Set.Icc a b, Measurable (g₁ θ))
    (hg₂_meas : ∀ θ ∈ Set.Icc a b, Measurable (g₂ θ))
    (hg₁_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g₁ θ₁ x ≤ g₁ θ₂ x)
    (hg₂_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ x, g₂ θ₁ x ≤ g₂ θ₂ x)
    {H : α → ℝ} (hH_int : Integrable H μ)
    (hg₁_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g₁ θ x ∧ g₁ θ x ≤ H x)
    (hg₂_bdd : ∀ θ ∈ Set.Icc a b, ∀ x, 0 ≤ g₂ θ x ∧ g₂ θ x ≤ H x)
    {ε : ℝ} (hε : 0 < ε) :
    coveringNumberL1 ε ((fun θ x ↦ g₁ θ x - g₂ θ x) '' Set.Icc a b) μ ≤
      (((4 * Nat.ceil ((∫ x, H x ∂μ) / ε) + 4) ^ 2 : ℕ) : ℕ∞) :=
  (coveringNumberL1_le_bracketingNumber hε
    (by rintro _ ⟨θ, hθ, rfl⟩; exact ((hg₁_meas θ hθ).sub (hg₂_meas θ hθ)).aemeasurable)).trans
      (bracketingNumber_sub_monotone_le hab hg₁_meas hg₂_meas hg₁_mono hg₂_mono hH_int
        hg₁_bdd hg₂_bdd hε)

section EmpiricalAndFiniteSupport

omit [MeasurableSpace α] in
private lemma rad_abs_sub_le_empiricalExpectation {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → α) (f g : α → ℝ) (σ : κ → ℤˣ) :
    |((Fintype.card κ : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * f (x i)) -
        ((Fintype.card κ : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * g (x i))| ≤
      empiricalExpectation x (fun a ↦ |f a - g a|) := by
  have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hp),
    empiricalExpectation_def]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
    (inv_nonneg.mpr hp.le)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, abs_mul]
  rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]

private lemma sup'_eq_csSup_image {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (q : ι → ℝ) :
    s.sup' hs q = sSup (q '' (s : Set ι)) :=
  le_antisymm
    (Finset.sup'_le hs q fun i hi ↦ le_csSup (s.finite_toSet.image q).bddAbove ⟨i, hi, rfl⟩)
    (csSup_le ((Finset.coe_nonempty.mpr hs).image q)
      (by rintro _ ⟨i, hi, rfl⟩; exact Finset.le_sup' q hi))

/-- Empirical $L^1(\hat{P}_x)$ covering bound on `absEmpiricalRademacherComplexity`: if $C$ is a
nonempty finite measurable $L^1(\hat{P}_x)$ $\varepsilon$-covering of $\mathcal{F}$ ($\varepsilon
\ge 0$) uniformly bounded by $M \ge 0$ on the sample $x : \kappa \to \alpha$, then
$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{F}) \le \varepsilon +
M \sqrt{2 \log(2 |C|) / |\kappa|}$. -/
theorem absEmpiricalRademacherComplexity_le_of_isL1Covering_empiricalMeasure
    {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → α) {ℱ : Set (α → ℝ)}
    {C : Finset (α → ℝ)} (hC : C.Nonempty) {ε M : ℝ} (hε : 0 ≤ ε)
    (hcov : IsL1Covering ε ℱ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) C)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) (hC_meas : ∀ g ∈ C, Measurable g)
    (hM : 0 ≤ M) (hC_bdd : ∀ g ∈ C, ∀ i : κ, |g (x i)| ≤ M) :
    absEmpiricalRademacherComplexity ℱ x ≤
      ε + M * √(2 * Real.log (2 * (C.card : ℝ)) / Fintype.card κ) := by
  let _ := Classical.decEq κ
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp only [absEmpiricalRademacherComplexity_empty]; positivity
  · have h_sup : ∀ σ : κ → ℤˣ,
        sSup ((fun f : α → ℝ ↦
            |((Fintype.card κ : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * f (x i))|) '' ℱ) ≤
          ε + C.sup' hC (fun g ↦ |((Fintype.card κ : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * g (x i))|) :=
      fun σ ↦ csSup_le (hℱ.image _) (by
        rintro _ ⟨f, hf, rfl⟩
        obtain ⟨g, hgC, _, hlt⟩ := hcov f hf
        have hm_fg : StronglyMeasurable (fun a ↦ |f a - g a|) :=
          (continuous_abs.measurable.comp ((hℱ_meas f hf).sub (hC_meas g hgC))).stronglyMeasurable
        have hexp : empiricalExpectation x (fun a ↦ |f a - g a|) < ε := by
          rwa [← integral_empiricalMeasureOfFintype_eq_empiricalExpectation hm_fg]
        have hdiff := rad_abs_sub_le_empiricalExpectation x f g σ
        have hle_sup := Finset.le_sup' (s := C)
          (fun h ↦ |((Fintype.card κ : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * h (x i))|) hgC
        linarith [abs_sub_abs_le_abs_sub
          ((Fintype.card κ : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * f (x i))
          ((Fintype.card κ : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * g (x i))])
    have hexp_le : absEmpiricalRademacherComplexity ℱ x ≤
        ε + absEmpiricalRademacherComplexity (C : Set (α → ℝ)) x := by
      rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def]
      have hcongr := Finset.expect_le_expect (s := (Finset.univ : Finset (κ → ℤˣ)))
        fun σ _ ↦ (h_sup σ).trans_eq (by rw [sup'_eq_csSup_image])
      rwa [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty] at hcongr
    have hfin := absEmpiricalRademacherComplexity_finset_le C hC x hM hC_bdd
    exact hexp_le.trans (by gcongr)

/-- One-sided empirical $L^1(\hat{P}_x)$ covering bound on `empiricalRademacherComplexity`. -/
theorem empiricalRademacherComplexity_le_of_isL1Covering_empiricalMeasure
    {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → α) {ℱ : Set (α → ℝ)}
    {C : Finset (α → ℝ)} (hC : C.Nonempty) {ε M : ℝ} (hε : 0 ≤ ε)
    (hcov : IsL1Covering ε ℱ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) C)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) (hC_meas : ∀ g ∈ C, Measurable g)
    (hM : 0 ≤ M) (hC_bdd : ∀ g ∈ C, ∀ i : κ, |g (x i)| ≤ M) :
    empiricalRademacherComplexity ℱ x ≤
      ε + M * √(2 * Real.log (C.card : ℝ) / Fintype.card κ) := by
  let _ := Classical.decEq κ
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp only [empiricalRademacherComplexity_empty]
    have hlog : 0 ≤ Real.log (C.card : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Finset.one_le_card.mpr hC)
    positivity
  · have h_sup : ∀ σ : κ → ℤˣ,
        sSup ((fun f : α → ℝ ↦
            (Fintype.card κ : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * f (x i)) '' ℱ) ≤
          ε + C.sup' hC (fun g ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * g (x i)) :=
      fun σ ↦ csSup_le (hℱ.image _) (by
        rintro _ ⟨f, hf, rfl⟩
        obtain ⟨g, hgC, _, hlt⟩ := hcov f hf
        have hm_fg : StronglyMeasurable (fun a ↦ |f a - g a|) :=
          (continuous_abs.measurable.comp ((hℱ_meas f hf).sub (hC_meas g hgC))).stronglyMeasurable
        have hexp : empiricalExpectation x (fun a ↦ |f a - g a|) < ε := by
          rwa [← integral_empiricalMeasureOfFintype_eq_empiricalExpectation hm_fg]
        have hdiff := (le_abs_self _).trans (rad_abs_sub_le_empiricalExpectation x f g σ)
        have hle_sup := Finset.le_sup' (s := C)
          (fun h ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * h (x i)) hgC
        linarith)
    have hexp_le : empiricalRademacherComplexity ℱ x ≤
        ε + empiricalRademacherComplexity (C : Set (α → ℝ)) x := by
      rw [empiricalRademacherComplexity_def, empiricalRademacherComplexity_def]
      have hcongr := Finset.expect_le_expect (s := (Finset.univ : Finset (κ → ℤˣ)))
        fun σ _ ↦ (h_sup σ).trans_eq (by rw [sup'_eq_csSup_image])
      rwa [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty] at hcongr
    have hfin := empiricalRademacherComplexity_finset_le C hC x hM hC_bdd
    exact hexp_le.trans (by gcongr)

/-- Sample-size-independent empirical Rademacher complexity bound for a uniformly bounded
monotone parametric class $g : [a, b] \to (\alpha \to [0, M])$: for every $\varepsilon > 0$
and every nonempty finite sample $x : \kappa \to \alpha$,
$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(g([a, b])) \le \varepsilon +
M \sqrt{2 \log(2 (2 \lceil M / \varepsilon \rceil + 3)) / |\kappa|}$. -/
theorem absEmpiricalRademacherComplexity_monotone_le {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → α) {a b : ℝ} (hab : a ≤ b) {g : ℝ → α → ℝ}
    (hg_meas : ∀ θ ∈ Set.Icc a b, Measurable (g θ))
    (hg_mono : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, θ₁ ≤ θ₂ → ∀ y, g θ₁ y ≤ g θ₂ y)
    {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ θ ∈ Set.Icc a b, ∀ y, 0 ≤ g θ y ∧ g θ y ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    absEmpiricalRademacherComplexity (g '' Set.Icc a b) x ≤
      ε + M * √(2 * Real.log (2 * ((2 * Nat.ceil (M / ε) + 3 : ℕ) : ℝ)) / Fintype.card κ) := by
  classical
  let μ : Measure α := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α)
  have hMint_val : ∫ _ : α, M ∂μ = M := by rw [integral_const, probReal_univ, one_smul]
  obtain ⟨B, hBcov, hBm, hBcard, hBne⟩ := exists_isBracketingCover_monotone_aux
    (μ := μ) hab hg_meas hg_mono (integrable_const M) hg_bdd hε
  let mid : (α → ℝ) × (α → ℝ) → α → ℝ := fun p y ↦ (p.1 y + p.2 y) / 2
  let C : Finset (α → ℝ) := B.image mid
  have hCcov : IsL1Covering ε (g '' Set.Icc a b) μ C := isL1Covering_midpoint_image hε hBcov
    (by rintro _ ⟨θ, hθ, rfl⟩; exact (hg_meas θ hθ).aemeasurable)
  have hC_ne : C.Nonempty := hBne.image mid
  have hC_meas : ∀ h ∈ C, Measurable h := fun h hh ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
    exact ((hBm p hp).1.add (hBm p hp).2.1).div_const 2
  have hC_bdd : ∀ h ∈ C, ∀ i : κ, |h (x i)| ≤ M := fun h hh i ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
    have hbounds := (hBm p hp).2.2 (x i)
    have hlu := (hBcov.1 p hp).le (x i)
    exact abs_le.2 ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hbound := absEmpiricalRademacherComplexity_le_of_isL1Covering_empiricalMeasure
    x hC_ne hε.le hCcov (by rintro _ ⟨θ, hθ, rfl⟩; exact hg_meas θ hθ) hC_meas hM hC_bdd
  have hC_card_le : (C.card : ℝ) ≤ ((2 * Nat.ceil (M / ε) + 3 : ℕ) : ℝ) := by
    have hB' : B.card ≤ 2 * Nat.ceil (M / ε) + 1 := by simpa [hMint_val] using hBcard
    exact_mod_cast Finset.card_image_le.trans (hB'.trans (by omega))
  have hlog_le : Real.log (2 * (C.card : ℝ)) ≤
      Real.log (2 * ((2 * Nat.ceil (M / ε) + 3 : ℕ) : ℝ)) := by
    refine Real.log_le_log ?_ (mul_le_mul_of_nonneg_left hC_card_le zero_le_two)
    have : (1 : ℝ) ≤ C.card := by exact_mod_cast hC_ne.card_pos
    positivity
  refine hbound.trans ?_; gcongr

/-- **Finite-Support $L^1(\mu)$ Entropy Bound**: if $\mu$ is a finite measure supported on a
finite set $s : \mathrm{Finset}\,\alpha$ ($\mu(s^c) = 0$), every $f \in \mathcal{F}$ is
$\mu$-a.e. measurable and bounded in $[-M, M]$ on $s$, and singletons are
measurable, then for every $\varepsilon > 0$,
$N_1(\varepsilon, \mathcal{F}, \mu) \le
(2 \lceil 2 M \mu_{\mathbb{R}}(s) / \varepsilon \rceil + 1)^{|s|}$. -/
theorem coveringNumberL1_le_of_finite_support [MeasurableSingletonClass α]
    {μ : Measure α} [IsFiniteMeasure μ] {s : Finset α} (hs : μ (s : Set α)ᶜ = 0)
    {ℱ : Set (α → ℝ)} (hmeas : ∀ f ∈ ℱ, AEMeasurable f μ) {M : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ a ∈ s, |f a| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    coveringNumberL1 ε ℱ μ ≤
      (((2 * Nat.ceil (2 * M * μ.real (s : Set α) / ε) + 1) ^ s.card : ℕ) : ℕ∞) := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp
  have hμs_nn : 0 ≤ μ.real (s : Set α) := MeasureTheory.measureReal_nonneg
  rcases hμs_nn.eq_or_lt with hμs0 | hμs_pos
  · have hμs_zero : μ (s : Set α) = 0 :=
      (MeasureTheory.measureReal_eq_zero_iff (measure_ne_top μ _)).1 hμs0.symm
    have hμ_zero : μ = 0 := Measure.measure_univ_eq_zero.1 <| le_antisymm
      ((measure_mono (by simp : (Set.univ : Set α) ⊆ (s : Set α) ∪ (s : Set α)ᶜ)).trans
        ((measure_union_le _ _).trans (by rw [hμs_zero, hs, add_zero]))) bot_le
    have hcov0 : IsL1Covering ε ℱ μ {0} := fun f hf ↦ ⟨0, Finset.mem_singleton_self 0,
      by rw [hμ_zero]; exact integrable_zero_measure, by rw [hμ_zero]; simpa using hε⟩
    have hpow_ge : 1 ≤ (2 * Nat.ceil (2 * M * μ.real (s : Set α) / ε) + 1) ^ s.card :=
      Nat.one_le_pow _ _ (by omega)
    exact (coveringNumberL1_le_card hcov0).trans (by exact_mod_cast hpow_ge)
  · let δ : ℝ := ε / (2 * μ.real (s : Set α))
    have hδ : 0 < δ := div_pos hε (by positivity)
    let N : ℕ := Nat.ceil (M / δ)
    have hN_eq : N = Nat.ceil (2 * M * μ.real (s : Set α) / ε) := by
      dsimp only [N, δ]; congr 1; field_simp [hμs_pos.ne', hε.ne']
    let gridVal : Fin (2 * N + 1) → ℝ := fun j ↦ (-(N : ℝ) + (j : ℝ)) * δ
    let gridFun : (↥s → Fin (2 * N + 1)) → (α → ℝ) := fun c a ↦
      ∑ x : ↥s, ({(x : α)} : Set α).indicator (fun _ ↦ gridVal (c x)) a
    have hgridFun_apply : ∀ (c : ↥s → Fin (2 * N + 1)) (a : α),
        gridFun c a = if ha : a ∈ s then gridVal (c ⟨a, ha⟩) else 0 := fun c a ↦ by
      dsimp [gridFun]
      split_ifs with ha
      · rw [Finset.sum_eq_single ⟨a, ha⟩]
        · simp
        · intro b _ hba; simp [show a ≠ (b : α) from fun h ↦ hba (Subtype.ext h.symm)]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · exact Finset.sum_eq_zero fun b _ ↦ by simp [show a ≠ (b : α) from fun h ↦ ha (h ▸ b.2)]
    have hgridFun_meas : ∀ c : ↥s → Fin (2 * N + 1), Measurable (gridFun c) := fun c ↦
      Finset.measurable_sum Finset.univ fun x _ ↦
        measurable_const.indicator (MeasurableSet.singleton (x : α))
    let C : Finset (α → ℝ) := (Finset.univ : Finset (↥s → Fin (2 * N + 1))).image gridFun
    have hC_card : C.card ≤ (2 * N + 1) ^ s.card := Finset.card_image_le.trans
      (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe])
    have hC_cov : IsL1Covering ε ℱ μ C := fun f hf ↦ by
      have hM_le : M ≤ (N : ℝ) * δ := by
        calc M = (M / δ) * δ := by field_simp [hδ.ne']
          _ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hδ.le
      have hcoord : ∀ x : ↥s, ∃ j : Fin (2 * N + 1), |f (x : α) - gridVal j| ≤ δ := fun x ↦ by
        have hfx := abs_le.mp (hbdd f hf (x : α) x.2)
        have hq_nn : 0 ≤ (f (x : α) + (N : ℝ) * δ) / δ := div_nonneg (by linarith) hδ.le
        have hq_lt : (f (x : α) + (N : ℝ) * δ) / δ < ((2 * N + 1 : ℕ) : ℝ) := by
          have hdiv : (f (x : α) + (N : ℝ) * δ) / δ ≤ 2 * (N : ℝ) :=
            (div_le_iff₀ hδ).2 (by linarith)
          push_cast; linarith
        let k : ℕ := ⌊(f (x : α) + (N : ℝ) * δ) / δ⌋₊
        refine ⟨⟨k, (Nat.floor_lt hq_nn).2 hq_lt⟩, ?_⟩
        have hlo : (k : ℝ) * δ ≤ f (x : α) + (N : ℝ) * δ := (le_div_iff₀ hδ).1 (Nat.floor_le hq_nn)
        have hhi : f (x : α) + (N : ℝ) * δ < ((k : ℝ) + 1) * δ :=
          (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)
        exact abs_le.2 ⟨by dsimp [gridVal]; linarith, by dsimp [gridVal]; linarith⟩
      choose c hc using hcoord
      have hf_int : Integrable f μ := by
        refine Integrable.of_bound (hmeas f hf).aestronglyMeasurable M ?_
        rw [ae_iff]
        refine measure_mono_null (t := (s : Set α)ᶜ) (fun a ha has ↦ ha ?_) hs
        simpa [Real.norm_eq_abs] using hbdd f hf a has
      have hc_int : Integrable (gridFun c) μ := by
        refine Integrable.of_bound (hgridFun_meas c).aestronglyMeasurable (((N : ℝ) + 1) * δ) ?_
        refine ae_of_all μ fun a ↦ ?_
        rw [Real.norm_eq_abs, hgridFun_apply]
        split_ifs with ha
        · dsimp [gridVal]
          have hj_le : ((c ⟨a, ha⟩ : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
            exact_mod_cast Nat.lt_succ_iff.mp (c ⟨a, ha⟩).2
          have h1 : -((N : ℝ) + 1) * δ ≤ (-(N : ℝ) + ((c ⟨a, ha⟩ : ℕ) : ℝ)) * δ := by
            nlinarith [Nat.cast_nonneg (α := ℝ) (c ⟨a, ha⟩ : ℕ)]
          have h2 : (-(N : ℝ) + ((c ⟨a, ha⟩ : ℕ) : ℝ)) * δ ≤ ((N : ℝ) + 1) * δ := by nlinarith
          exact abs_le.2 ⟨by linarith, h2⟩
        · rw [abs_zero]; positivity
      refine ⟨gridFun c, Finset.mem_image_of_mem gridFun (Finset.mem_univ c), hf_int.sub hc_int, ?_⟩
      have hae_le : ∀ᵐ a ∂μ, |f a - gridFun c a| ≤ (s : Set α).indicator (fun _ ↦ δ) a := by
        rw [ae_iff]
        refine measure_mono_null (t := (s : Set α)ᶜ) (fun a ha has ↦ ha ?_) hs
        rw [Set.indicator_of_mem has, hgridFun_apply]
        split_ifs with h'
        · exact hc ⟨a, has⟩
        · exact (h' has).elim
      have hind_int : Integrable ((s : Set α).indicator (fun _ ↦ δ)) μ :=
        (integrable_const δ).indicator s.measurableSet
      calc ∫ a, |f a - gridFun c a| ∂μ
          ≤ ∫ a, (s : Set α).indicator (fun _ ↦ δ) a ∂μ :=
            integral_mono_ae (hf_int.sub hc_int).abs hind_int hae_le
        _ = μ.real (s : Set α) * δ := by
            rw [integral_indicator s.measurableSet, setIntegral_const, smul_eq_mul]
        _ = ε / 2 := by dsimp [δ]; field_simp [hμs_pos.ne']
        _ < ε := half_lt_self hε
    exact (coveringNumberL1_le_card hC_cov).trans (by rw [← hN_eq]; exact Nat.cast_le.mpr hC_card)

end EmpiricalAndFiniteSupport

end L1Covering

end ProbabilityTheory

/-! ### 4. `[Nontrivial]` Separation and Active Witnesses -/

namespace Real

/-- Concrete `[Nontrivial]` separation witness for Pólya's uniform convergence theorem on
$[0, 1]$:
1. $f_n(x) = x + x^n / (n + 1)$ is monotone on $[0, 1]$ and converges uniformly on $[0, 1]$ to the
   non-constant continuous limit $x \mapsto x$ (and $x^n \to 0$ uniformly on $[0, 1 / 2]$).
2. $h_n(x) = x^n$ is monotone on $[0, 1]$ and converges pointwise on $[0, 1]$ to the step function
   $\mathbf{1}_{\{1\}}$, yet fails uniform convergence on $[0, 1]$ (`ContinuousOn` cannot be
   dropped).
3. $q_n(x) = \mathbf{1}_{(0, (n + 1)^{-1}]}(x)$ converges pointwise to $0$ on $[0, 1]$, yet fails
   uniform convergence on $[0, 1]$ (`MonotoneOn` cannot be dropped). -/
theorem exists_nontrivial_polya_convergence_separation :
    let f : ℕ → ℝ → ℝ := fun n x ↦ x + x ^ n / ((n : ℝ) + 1)
    let h : ℕ → ℝ → ℝ := fun n x ↦ x ^ n
    let step : ℝ → ℝ := fun x ↦ if x < 1 then 0 else 1
    let q : ℕ → ℝ → ℝ := fun n x ↦ if 0 < x ∧ x ≤ ((n : ℝ) + 1)⁻¹ then 1 else 0
    Nontrivial ℝ ∧
      (∀ n, MonotoneOn (f n) (Set.Icc 0 1)) ∧
      TendstoUniformlyOn f id atTop (Set.Icc 0 1) ∧
      TendstoUniformlyOn h 0 atTop (Set.Icc 0 (1 / 2)) ∧
      (∀ n, MonotoneOn (h n) (Set.Icc 0 1)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n ↦ h n x) atTop (𝓝 (step x))) ∧
      ¬ TendstoUniformlyOn h step atTop (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n ↦ q n x) atTop (𝓝 0)) ∧
      ¬ TendstoUniformlyOn q 0 atTop (Set.Icc 0 1) := by
  let f : ℕ → ℝ → ℝ := fun n x ↦ x + x ^ n / ((n : ℝ) + 1)
  let h : ℕ → ℝ → ℝ := fun n x ↦ x ^ n
  let step : ℝ → ℝ := fun x ↦ if x < 1 then 0 else 1
  let q : ℕ → ℝ → ℝ := fun n x ↦ if 0 < x ∧ x ≤ ((n : ℝ) + 1)⁻¹ then 1 else 0
  have hf_mono : ∀ n, MonotoneOn (f n) (Set.Icc 0 1) := fun n x hx y hy hxy ↦ by
    dsimp [f]; gcongr; exact hx.1
  have hh_mono : ∀ n, MonotoneOn (h n) (Set.Icc 0 1) := fun n x hx y hy hxy ↦
    pow_le_pow_left₀ hx.1 hxy n
  have hf_tend : ∀ x ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n ↦ f n x) atTop (𝓝 (id x)) := by
    intro x hx
    have hpow_bdd : ∀ n, |x ^ n| ≤ 1 := fun n ↦ by
      rw [abs_of_nonneg (pow_nonneg hx.1 n)]; exact pow_le_one₀ hx.1 hx.2
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hterm : Tendsto (fun n : ℕ ↦ x ^ n / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hinv ε hε
      refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      rw [Real.dist_eq, sub_zero, div_eq_mul_inv, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹)]
      exact (mul_le_mul_of_nonneg_right (hpow_bdd n) (by positivity)).trans_lt (by simpa using h1)
    simpa [f] using tendsto_const_nhds.add hterm
  have hf_unif : TendstoUniformlyOn f id atTop (Set.Icc 0 1) :=
    tendstoUniformlyOn_of_monotoneOn_tendsto_continuousOn zero_le_one hf_mono
      continuous_id.continuousOn hf_tend
  have hh_half_unif : TendstoUniformlyOn h 0 atTop (Set.Icc 0 (1 / 2)) :=
    tendstoUniformlyOn_of_monotoneOn_tendsto_continuousOn (by norm_num)
      (fun n x hx y hy hxy ↦ pow_le_pow_left₀ hx.1 hxy n) continuousOn_const fun x hx ↦
        tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 (hx.2.trans_lt (by norm_num))
  have hh_step_tend : ∀ x ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n ↦ h n x) atTop (𝓝 (step x)) := by
    intro x hx
    rcases hx.2.eq_or_lt with rfl | hx_lt
    · simp [h, step]
    · simp only [step, hx_lt, ↓reduceIte]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 hx_lt
  have hh_not_unif : ¬ TendstoUniformlyOn h step atTop (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    simp only [Filter.eventually_atTop]
    push Not
    refine ⟨1 / 2, by norm_num, fun N ↦ ⟨N, le_rfl, ?_⟩⟩
    let x_n : ℝ := 1 - (2 * ((N : ℝ) + 1))⁻¹
    have hinv_le : (2 * ((N : ℝ) + 1))⁻¹ ≤ 1 / 2 :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith)).trans_eq (by norm_num)
    have hxn_pos : 0 < x_n := by dsimp [x_n]; linarith
    have hxn_lt : x_n < 1 := by
      have : 0 < (2 * ((N : ℝ) + 1))⁻¹ := by positivity
      dsimp [x_n]; linarith
    refine ⟨x_n, ⟨hxn_pos.le, hxn_lt.le⟩, ?_⟩
    have hbern : 1 / 2 ≤ x_n ^ (N + 1) := by
      have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(2 * ((N : ℝ) + 1))⁻¹) (N + 1)
      have hrhs : ((N + 1 : ℕ) : ℝ) * -(2 * ((N : ℝ) + 1))⁻¹ = -(1 / 2) := by
        push_cast; field_simp
      dsimp [x_n]
      rw [sub_eq_add_neg]
      linarith [hb, hrhs]
    have hpow_ge : x_n ^ (N + 1) ≤ x_n ^ N := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hxn_pos.le N) hxn_lt.le
    rw [Real.dist_eq, show step x_n = 0 by simp [step, hxn_lt], zero_sub, abs_neg,
      abs_of_nonneg (pow_nonneg hxn_pos.le N)]
    exact hbern.trans hpow_ge
  have hq_tend : ∀ x ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n ↦ q n x) atTop (𝓝 0) := by
    intro x _
    by_cases hx : 0 < x
    · obtain ⟨N, hN⟩ := exists_nat_gt x⁻¹
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hinv : ((n : ℝ) + 1)⁻¹ < x := by
        rw [inv_lt_comm₀ (by positivity) hx]
        exact hN.trans (by exact_mod_cast (by omega : N < n + 1))
      simp [q, not_le.mpr hinv]
    · simp [q, hx]
  have hq_not_unif : ¬ TendstoUniformlyOn q 0 atTop (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    simp only [Filter.eventually_atTop]
    push Not
    refine ⟨1 / 2, by norm_num, fun N ↦ ⟨N, le_rfl, ?_⟩⟩
    let x_n : ℝ := ((N : ℝ) + 1)⁻¹
    have hxn_pos : 0 < x_n := by dsimp [x_n]; positivity
    have hxn_le : x_n ≤ 1 := by
      dsimp [x_n]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
    refine ⟨x_n, ⟨hxn_pos.le, hxn_le⟩, ?_⟩
    simp [q, x_n, hxn_pos]; norm_num
  exact ⟨inferInstance, hf_mono, hf_unif, hh_half_unif, hh_mono, hh_step_tend, hh_not_unif,
    hq_tend, hq_not_unif⟩

end Real

namespace ProbabilityTheory

/-- Concrete `[Nontrivial]` separation witness on $(\mathbb{R}, \lambda|_{[0, 1]})$ for
constructive monotone bracketing and $L^1(P)$ covering numbers:
1. The monotone indicator class $\mathcal{F}_{\mathrm{mono}} =
   \{\mathbf{1}_{[0, \theta]} : \theta \in [0, 1]\}$ is nontrivial, has $N_1(1/4,
   \mathcal{F}_{\mathrm{mono}}, P) > 1$ and $N_{[\,]}(1/4, \mathcal{F}_{\mathrm{mono}}, L^1(P))
   > 1$, satisfies $N_1(\varepsilon, \mathcal{F}_{\mathrm{mono}}, P) \le N_{[\,]}(\varepsilon,
   \mathcal{F}_{\mathrm{mono}}, L^1(P)) \le 2 \lceil 1 / \varepsilon \rceil + 3 < \infty$ for
   all $\varepsilon > 0$, and is $P$-Glivenko–Cantelli.
2. In contrast, `finiteIndicatorClass ℝ` satisfies $N_1(\varepsilon,
   \mathcal{F}_{\mathrm{fin}}, P) = 1$ for every $\varepsilon > 0$, yet has
   $N_{[\,]}(1/2, \mathcal{F}_{\mathrm{fin}}, L^1(P)) = \infty$ and fails $P$-Glivenko–Cantelli.
-/
theorem exists_nontrivial_monotoneBracketing_separation :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let g : ℝ → ℝ → ℝ := fun θ ↦ (Set.Icc (0 : ℝ) θ).indicator 1
    let ℱ_mono : Set (ℝ → ℝ) := g '' Set.Icc 0 1
    Nontrivial ℝ ∧ IsProbabilityMeasure P ∧ ℱ_mono.Nontrivial ∧
      (1 : ℕ∞) < coveringNumberL1 (1 / 4) ℱ_mono P ∧
      (1 : ℕ∞) < bracketingNumber P (1 / 4) ℱ_mono ∧
      (∀ ε > 0, bracketingNumber P ε ℱ_mono ≤ ((2 * Nat.ceil (1 / ε) + 3 : ℕ) : ℕ∞)) ∧
      (∀ ε > 0, coveringNumberL1 ε ℱ_mono P ≤ ((2 * Nat.ceil (1 / ε) + 3 : ℕ) : ℕ∞)) ∧
      IsGlivenkoCantelli P ℱ_mono ∧
      (∀ ε > 0, coveringNumberL1 ε (finiteIndicatorClass ℝ) P = 1) ∧
      bracketingNumber P (1 / 2) (finiteIndicatorClass ℝ) = ⊤ ∧
      ¬ IsGlivenkoCantelli P (finiteIndicatorClass ℝ) := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP : IsProbabilityMeasure P :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let g : ℝ → ℝ → ℝ := fun θ ↦ (Set.Icc (0 : ℝ) θ).indicator 1
  let ℱ_mono : Set (ℝ → ℝ) := g '' Set.Icc 0 1
  have hg_meas : ∀ θ ∈ Set.Icc (0 : ℝ) 1, Measurable (g θ) := fun _ _ ↦
    measurable_one.indicator measurableSet_Icc
  have hg_mono : ∀ θ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ θ₂ ∈ Set.Icc (0 : ℝ) 1,
      θ₁ ≤ θ₂ → ∀ x, g θ₁ x ≤ g θ₂ x := fun θ₁ _ θ₂ _ hle x ↦ by
    dsimp [g]
    by_cases h1 : x ∈ Set.Icc (0 : ℝ) θ₁
    · simp [h1, show x ∈ Set.Icc (0 : ℝ) θ₂ from ⟨h1.1, h1.2.trans hle⟩]
    · by_cases h2 : x ∈ Set.Icc (0 : ℝ) θ₂ <;> simp [h1, h2]
  have hg_bdd : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ x, 0 ≤ g θ x ∧ g θ x ≤ (1 : ℝ) := fun θ _ x ↦ by
    dsimp [g]; by_cases h : x ∈ Set.Icc (0 : ℝ) θ <;> simp [h]
  have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) P := integrable_const 1
  have h1_val : ∫ _ : ℝ, (1 : ℝ) ∂P = 1 := by simp
  have hnt : ℱ_mono.Nontrivial :=
    ⟨g 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, g 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, fun h ↦ by
      have h1 := congrFun h (1 : ℝ); simp [g] at h1⟩
  have hg0_int : ∫ x, g 0 x ∂P = 0 := by
    have : g 0 =ᵐ[P] 0 := by
      have hs : P {0} = 0 := by simp [P]
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hs
      by_cases hx0 : x = 0
      · exact hx0
      · exact False.elim (hx (by dsimp [g]; simp [hx0]))
    rw [integral_congr_ae this]; simp
  have hg1_int : ∫ x, g 1 x ∂P = 1 := by
    rw [show g 1 = (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) from rfl,
      integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
    norm_num
  have hg0_intable : Integrable (g 0) P :=
    h1_int.mono' (hg_meas 0 ⟨le_rfl, zero_le_one⟩).aestronglyMeasurable (ae_of_all P fun x ↦ by
      rw [Real.norm_of_nonneg (hg_bdd 0 ⟨le_rfl, zero_le_one⟩ x).1]
      exact (hg_bdd 0 ⟨le_rfl, zero_le_one⟩ x).2)
  have hg1_intable : Integrable (g 1) P :=
    h1_int.mono' (hg_meas 1 ⟨zero_le_one, le_rfl⟩).aestronglyMeasurable (ae_of_all P fun x ↦ by
      rw [Real.norm_of_nonneg (hg_bdd 1 ⟨zero_le_one, le_rfl⟩ x).1]
      exact (hg_bdd 1 ⟨zero_le_one, le_rfl⟩ x).2)
  have hcov_gt : (1 : ℕ∞) < coveringNumberL1 (1 / 4) ℱ_mono P := by
    by_contra! hle
    obtain ⟨C, hC, hcard⟩ := exists_isL1Covering_card_eq (hle.trans_lt (ENat.natCast_lt_top 1))
    obtain ⟨c₀, hc₀, h0_int, h0_lt⟩ := hC (g 0) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    obtain ⟨c₁, hc₁, h1_int', h1_lt⟩ := hC (g 1) ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hc_eq : c₀ = c₁ :=
      Finset.card_le_one.mp (Nat.cast_le.mp (hcard.symm ▸ hle)) c₀ hc₀ c₁ hc₁
    subst hc_eq
    have hdiff_int : Integrable (fun x ↦ g 1 x - g 0 x) P := hg1_intable.sub hg0_intable
    have htri : ∀ x, |g 1 x - g 0 x| ≤ |g 1 x - c₀ x| + |g 0 x - c₀ x| := fun x ↦ by
      rw [abs_sub_comm (g 0 x) (c₀ x)]; exact abs_sub_le (g 1 x) (c₀ x) (g 0 x)
    have h_le1 : ∫ x, |g 1 x - g 0 x| ∂P ≤
        ∫ x, |g 1 x - c₀ x| ∂P + ∫ x, |g 0 x - c₀ x| ∂P :=
      (integral_mono hdiff_int.abs (h1_int'.abs.add h0_int.abs) htri).trans_eq
        (integral_add h1_int'.abs h0_int.abs)
    have h_ge1 : (1 : ℝ) ≤ ∫ x, |g 1 x - g 0 x| ∂P := by
      have h10 : (1 : ℝ) = ∫ x, (g 1 x - g 0 x) ∂P := by
        rw [integral_sub hg1_intable hg0_intable, hg1_int, hg0_int, sub_zero]
      conv_lhs => rw [h10]
      exact integral_mono (f := fun x ↦ g 1 x - g 0 x) hdiff_int hdiff_int.abs
        fun x ↦ le_abs_self _
    linarith
  have hbr_gt : (1 : ℕ∞) < bracketingNumber P (1 / 4) ℱ_mono :=
    hcov_gt.trans_le (coveringNumberL1_le_bracketingNumber (by norm_num)
      (by rintro _ ⟨θ, hθ, rfl⟩; exact (hg_meas θ hθ).aemeasurable))
  have hfin_cov : ∀ ε > 0, coveringNumberL1 ε (finiteIndicatorClass ℝ) P = 1 := fun ε hε ↦ by
    have hcov0 : IsL1Covering ε (finiteIndicatorClass ℝ) P {0} := fun f hf ↦ by
      refine ⟨0, Finset.mem_singleton_self 0, ?_, ?_⟩
      · have hint_f : Integrable f P := (integrable_const (1 : ℝ)).mono'
          (measurable_of_mem_finiteIndicatorClass hf).aestronglyMeasurable
          (ae_of_all P fun a ↦ by
            rw [Real.norm_of_nonneg (mem_Icc_of_mem_finiteIndicatorClass hf a).1]
            exact (mem_Icc_of_mem_finiteIndicatorClass hf a).2)
        simpa using hint_f
      · have hnn : ∀ a, |f a - (0 : ℝ)| = f a := fun a ↦ by
          rw [sub_zero, abs_of_nonneg (mem_Icc_of_mem_finiteIndicatorClass hf a).1]
        simp_rw [Pi.zero_apply, hnn, integral_eq_zero_of_mem_finiteIndicatorClass P hf]
        exact hε
    exact le_antisymm (by simpa using coveringNumberL1_le_card hcov0)
      (Order.one_le_iff_pos.mpr (coveringNumberL1_pos_iff.mpr (finiteIndicatorClass_nonempty ℝ)))
  exact ⟨inferInstance, hP, hnt, hcov_gt, hbr_gt,
    fun ε hε ↦ by simpa [h1_val] using
      bracketingNumber_monotone_le zero_le_one hg_meas hg_mono h1_int hg_bdd hε,
    fun ε hε ↦ by simpa [h1_val] using
      coveringNumberL1_monotone_le zero_le_one hg_meas hg_mono h1_int hg_bdd hε,
    isGlivenkoCantelli_of_monotone P zero_le_one hg_meas hg_mono h1_int hg_bdd,
    hfin_cov, bracketingNumber_finiteIndicatorClass_eq_top P (by norm_num),
    not_isGlivenkoCantelli_finiteIndicatorClass P⟩

end ProbabilityTheory

