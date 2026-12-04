module

public import PaperLib.Probability.LevyProcess.ConvSemigroup
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.InfinitePi

/-!
# Compound Poisson Processes, Jump Times, and Independent Families

This module develops foundational pathwise and probabilistic infrastructure for compound Poisson
processes and finite families of independent compound Poisson drivers on top of
`PaperLib.Probability.LevyProcess.ConvSemigroup` and `TauCeti.Probability`:

1. **Poisson counting processes (`ProbabilityTheory.IsPoissonCountingProcess`)**: characterizes
   rate-$r$ càdlàg Poisson counting processes $(N_t)_{t \in \mathbb{R}_{\ge 0}}$ on a probability
   space $(\Omega, P)$ via initial vanishing, monotone right-continuous paths, stationary Poisson
   marginals and increments, and increment independence against the full past history. Proves
   every-path càdlàg regularity, joint independence of finite increment partitions, almost-sure unit
   jump sizes (`poissonCountingJumpTime` strict monotonicity), and `poissonCountingProcess`
   instantiation on `unitExpSeqLaw`.
2. **Jump arrival times (`ProbabilityTheory.poissonCountingJumpTime`)**, **compound Poisson paths
   (`ProbabilityTheory.compoundPoissonPath`)**, and **Poisson random jump measures
   (`ProbabilityTheory.poissonJumpMeasure`)**: defines jump times $\tau_k = \inf\{t \ge 0 \mid
   k + 1 \le N_t\}$, establishes the equivalence $k < N_t \iff \tau_k \le t$ on bounded
   intervals, proves compound Poisson marginal laws `HasLaw (compoundPoissonPath N Y t)
   (compoundPoissonMeasure (r * t) μ) P`, and matches $\mathbb{E}[N_t(U)] = r t\,\mu(U \setminus
   \{0\})$.
3. **Independent compound Poisson families (`ProbabilityTheory.IsIndepCompoundPoissonFamily`) and
   canonical realization (`ProbabilityTheory.canonicalCompoundPoissonMeasure`)**: bundles $d$
   independent compound Poisson processes $(N_j, Y_j)_{j \in \iota}$, proves almost-sure pairwise
   disjointness of jump times across distinct coordinates, constructs the concrete product-space
   realization `canonicalCompoundPoissonMeasure`, and records positive and negative witnesses.

## Main declarations

* `ProbabilityTheory.IsPoissonCountingProcess`, `ProbabilityTheory.isPoissonCountingProcess_iff`,
  `ProbabilityTheory.isPoissonCountingProcess_poissonCountingProcess`.
* `ProbabilityTheory.IsPoissonCountingProcess.isCadlag`,
  `ProbabilityTheory.IsPoissonCountingProcess.iIndepFun_increments`,
  `ProbabilityTheory.IsPoissonCountingProcess.ae_strictMonoOn_poissonCountingJumpTime`.
* `ProbabilityTheory.poissonCountingJumpTime`,
  `ProbabilityTheory.poissonCountingJumpTime_le_iff_of_lt`,
  `ProbabilityTheory.measurable_poissonCountingJumpTime`.
* `ProbabilityTheory.compoundPoissonPath`, `ProbabilityTheory.hasLaw_compoundPoissonPath`.
* `ProbabilityTheory.poissonJumpMeasure`, `ProbabilityTheory.jumpIntensityMeasure`,
  `ProbabilityTheory.integral_poissonJumpMeasure_eq`.
* `ProbabilityTheory.IsIndepCompoundPoissonFamily`,
  `ProbabilityTheory.IsIndepCompoundPoissonFamily.ae_disjoint_poissonCountingJumpTimes`.
* `ProbabilityTheory.canonicalCompoundPoissonMeasure`, `ProbabilityTheory.canonicalCounting`,
  `ProbabilityTheory.canonicalJumps`,
  `ProbabilityTheory.isIndepCompoundPoissonFamily_canonical`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### Poisson counting processes and jump arrival times -/

section PoissonCountingProcess

/-- Predicate characterizing a rate-$r$ càdlàg Poisson counting process
$(N_t)_{t \in \mathbb{R}_{\ge 0}}$ on a measurable space $(\Omega, P)$. -/
structure IsPoissonCountingProcess {Ω : Type*} [MeasurableSpace Ω]
    (N : ℝ≥0 → Ω → ℕ) (r : ℝ≥0) (P : Measure Ω) : Prop where
  zero_apply : ∀ ω, N 0 ω = 0
  monotone_path : ∀ ω, Monotone fun t ↦ N t ω
  rightContinuous_path : ∀ ω, IsRightContinuous fun t ↦ N t ω
  measurable_eval : ∀ t, Measurable (N t)
  hasLaw_eval : ∀ t, HasLaw (N t) (poissonMeasure (r * t)) P
  hasLaw_sub : ∀ {s t}, s ≤ t →
    HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (r * (t - s))) P
  indepFun_sub_history : ∀ {s t}, s ≤ t →
    IndepFun (fun ω ↦ N t ω - N s ω) (fun ω (u : Set.Iic s) ↦ N u.1 ω) P

/-- Unfolding equivalence for `ProbabilityTheory.IsPoissonCountingProcess`. -/
theorem isPoissonCountingProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    (N : ℝ≥0 → Ω → ℕ) (r : ℝ≥0) (P : Measure Ω) :
    IsPoissonCountingProcess N r P ↔
      (∀ ω, N 0 ω = 0) ∧
      (∀ ω, Monotone fun t ↦ N t ω) ∧
      (∀ ω, IsRightContinuous fun t ↦ N t ω) ∧
      (∀ t, Measurable (N t)) ∧
      (∀ t, HasLaw (N t) (poissonMeasure (r * t)) P) ∧
      (∀ {s t}, s ≤ t → HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (r * (t - s))) P) ∧
      (∀ {s t}, s ≤ t →
        IndepFun (fun ω ↦ N t ω - N s ω) (fun ω (u : Set.Iic s) ↦ N u.1 ω) P) :=
  ⟨fun h ↦ ⟨h.zero_apply, h.monotone_path, h.rightContinuous_path, h.measurable_eval,
    h.hasLaw_eval, h.hasLaw_sub, h.indepFun_sub_history⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Every measure carrying a `IsPoissonCountingProcess` is a probability measure. -/
theorem IsPoissonCountingProcess.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} {P : Measure Ω} (hN : IsPoissonCountingProcess N r P) :
    IsProbabilityMeasure P :=
  (hN.hasLaw_eval 0).isProbabilityMeasure_iff.mpr inferInstance

/-- Every sample path of `IsPoissonCountingProcess` is càdlàg on $\mathbb{R}_{\ge 0}$. -/
theorem IsPoissonCountingProcess.isCadlag {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} {P : Measure Ω} (hN : IsPoissonCountingProcess N r P)
    (ω : Ω) : IsCadlag fun t ↦ N t ω := by
  refine ⟨hN.rightContinuous_path ω, fun t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · refine ⟨0, ?_⟩
    have hempty : Set.Iio (0 : ℝ≥0) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt_of_ge (bot_le : (0 : ℝ≥0) ≤ x) hx
    rw [nhdsWithin, hempty, Filter.principal_empty, inf_bot_eq]
    exact tendsto_bot
  · let f : ℝ≥0 → ℕ := fun s ↦ N s ω
    have h0lt : (0 : ℝ≥0) < t := lt_of_le_of_ne bot_le ht.symm
    have hne : (f '' Set.Iio t).Nonempty := ⟨f 0, 0, h0lt, rfl⟩
    have hfin : (f '' Set.Iio t).Finite :=
      (Set.finite_Iic (f t)).subset (by
        rintro _ ⟨s, hs, rfl⟩
        exact hN.monotone_path ω (le_of_lt hs))
    let S : Finset ℕ := hfin.toFinset
    have hSne : S.Nonempty := by simpa only [S, Set.Finite.toFinset_nonempty] using hne
    have hmax_mem : S.max' hSne ∈ f '' Set.Iio t :=
      (hfin.mem_toFinset).mp (Finset.max'_mem S hSne)
    obtain ⟨s₀, hs₀_lt, hs₀_eq⟩ := hmax_mem
    refine ⟨f s₀, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hs₀_lt] with s hs
    have hle : f s ≤ f s₀ := by
      rw [hs₀_eq]
      exact Finset.le_max' S (f s) (hfin.mem_toFinset.mpr ⟨s, hs.2, rfl⟩)
    exact (le_antisymm hle (hN.monotone_path ω hs.1.le)).symm

/-- The increment $N_t - N_s$ is independent of $N_s$ for $s \le t$. -/
theorem IsPoissonCountingProcess.indepFun_sub {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} {P : Measure Ω} (hN : IsPoissonCountingProcess N r P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (fun ω ↦ N t ω - N s ω) (N s) P := by
  have hcomp := (hN.indepFun_sub_history hst).comp measurable_id
    (measurable_pi_apply (⟨s, le_rfl⟩ : Set.Iic s))
  exact hcomp.congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ rfl)

/-- Mutual independence of the increments $N_{a_{k+1}} - N_{a_k}$ along any monotone grid
$a_0 \le a_1 \le \dots \le a_m$. -/
theorem IsPoissonCountingProcess.iIndepFun_increments {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} {P : Measure Ω} (hN : IsPoissonCountingProcess N r P)
    {m : ℕ} {a : Fin (m + 1) → ℝ≥0} (ha : Monotone a) :
    iIndepFun (fun (k : Fin m) ω ↦ N (a k.succ) ω - N (a k.castSucc) ω) P := by
  let _ : IsProbabilityMeasure P := hN.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  have h_univ : ∀ {n : ℕ} {b : Fin (n + 1) → ℝ≥0}, Monotone b →
      ∀ (s : Fin n → Set ℕ), (∀ k, MeasurableSet (s k)) →
      P (⋂ k : Fin n, (fun ω ↦ N (b k.succ) ω - N (b k.castSucc) ω) ⁻¹' s k) =
        ∏ k : Fin n, P ((fun ω ↦ N (b k.succ) ω - N (b k.castSucc) ω) ⁻¹' s k) := by
    intro n
    induction n with
    | zero => intro _ _ _ _; simp
    | succ n ih =>
      intro b hb s _
      let b' : Fin (n + 1) → ℝ≥0 := fun j ↦ b j.castSucc
      have hb' : Monotone b' := fun i j hij ↦ hb (Fin.castSucc_le_castSucc_iff.mpr hij)
      have h_split :
          (⋂ k : Fin (n + 1), (fun ω ↦ N (b k.succ) ω - N (b k.castSucc) ω) ⁻¹' s k) =
            (⋂ k : Fin n, (fun ω ↦ N (b' k.succ) ω - N (b' k.castSucc) ω) ⁻¹' s k.castSucc) ∩
              ((fun ω ↦ N (b (Fin.last (n + 1))) ω - N (b (Fin.last n).castSucc) ω) ⁻¹'
                s (Fin.last n)) := by
        ext ω
        simp only [mem_inter_iff, mem_iInter, mem_preimage, b']
        rw [Fin.forall_fin_succ']
        rfl
      have hle_last : b (Fin.last n).castSucc ≤ b (Fin.last (n + 1)) :=
        hb (Fin.le_last _)
      have hk_succ_le (k : Fin n) : b' k.succ ≤ b (Fin.last n).castSucc :=
        hb (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last k.succ))
      have hk_cast_le (k : Fin n) : b' k.castSucc ≤ b (Fin.last n).castSucc :=
        hb (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last k.castSucc))
      have h_hist :
          (⋂ k : Fin n, (fun ω ↦ N (b' k.succ) ω - N (b' k.castSucc) ω) ⁻¹' s k.castSucc) =
            (fun ω (u : Set.Iic (b (Fin.last n).castSucc)) ↦ N u.1 ω) ⁻¹'
              {f | ∀ k : Fin n,
                f ⟨b' k.succ, hk_succ_le k⟩ - f ⟨b' k.castSucc, hk_cast_le k⟩ ∈ s k.castSucc} := by
        ext ω
        simp only [mem_iInter, mem_preimage, mem_ofPred_eq]
      have hind := hN.indepFun_sub_history hle_last
      have hm_A : MeasurableSet
          {f : Set.Iic (b (Fin.last n).castSucc) → ℕ | ∀ k : Fin n,
            f ⟨b' k.succ, hk_succ_le k⟩ - f ⟨b' k.castSucc, hk_cast_le k⟩ ∈ s k.castSucc} := by
        rw [Set.ofPred_forall]
        refine MeasurableSet.iInter fun k ↦ ?_
        have hsub_m : Measurable (fun f : Set.Iic (b (Fin.last n).castSucc) → ℕ ↦
            f ⟨b' k.succ, hk_succ_le k⟩ - f ⟨b' k.castSucc, hk_cast_le k⟩) :=
          Measurable.sub (measurable_pi_apply _) (measurable_pi_apply _)
        exact hsub_m MeasurableSet.of_discrete
      rw [h_split, h_hist, inter_comm,
        hind.measure_inter_preimage_eq_mul _ _ MeasurableSet.of_discrete hm_A,
        mul_comm, ← h_hist, ih hb' (fun k ↦ s k.castSucc) (fun _ ↦ MeasurableSet.of_discrete)]
      rw [Fin.prod_univ_castSucc]
      rfl
  intro S sets _
  classical
  let s : Fin m → Set ℕ := fun k ↦ if k ∈ S then sets k else Set.univ
  have heq_lhs : (⋂ k ∈ S, (fun ω ↦ N (a k.succ) ω - N (a k.castSucc) ω) ⁻¹' sets k) =
      ⋂ k : Fin m, (fun ω ↦ N (a k.succ) ω - N (a k.castSucc) ω) ⁻¹' s k := by
    ext ω
    simp [s]
  have heq_rhs : (∏ k ∈ S, P ((fun ω ↦ N (a k.succ) ω - N (a k.castSucc) ω) ⁻¹' sets k)) =
      ∏ k : Fin m, P ((fun ω ↦ N (a k.succ) ω - N (a k.castSucc) ω) ⁻¹' s k) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    have h1 : (∏ k ∈ Finset.univ.filter (· ∈ S),
        P ((fun ω ↦ N (a k.succ) ω - N (a k.castSucc) ω) ⁻¹' s k)) =
        ∏ k ∈ S, P ((fun ω ↦ N (a k.succ) ω - N (a k.castSucc) ω) ⁻¹' sets k) := by
      refine Finset.prod_bij (fun k _ ↦ k) (fun k hk ↦ (Finset.mem_filter.mp hk).2)
        (fun _ _ _ _ h ↦ h) (fun k hk ↦ ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)
        (fun k hk ↦ ?_)
      simp [s, (Finset.mem_filter.mp hk).2]
    have h2 : (∏ k ∈ Finset.univ.filter (fun k ↦ k ∉ S),
        P ((fun ω ↦ N (a k.succ) ω - N (a k.castSucc) ω) ⁻¹' s k)) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        simp [s, (Finset.mem_filter.mp hk).2]
    rw [h1, h2, mul_one]
  rw [heq_lhs, heq_rhs]
  exact h_univ ha s fun _ ↦ MeasurableSet.of_discrete

/-- The canonical rate-$r$ càdlàg Poisson counting process `poissonCountingProcess r` on
`unitExpSeqLaw` satisfies `IsPoissonCountingProcess`. -/
theorem isPoissonCountingProcess_poissonCountingProcess (r : ℝ≥0) :
    IsPoissonCountingProcess (poissonCountingProcess r) r unitExpSeqLaw where
  zero_apply := poissonCountingProcess_zero_time r
  monotone_path := monotone_poissonCountingProcess r
  rightContinuous_path := rightContinuous_poissonCountingProcess r
  measurable_eval := measurable_poissonCountingProcess r
  hasLaw_eval := hasLaw_poissonCountingProcess r
  hasLaw_sub := hasLaw_poissonCountingProcess_sub r
  indepFun_sub_history := indepFun_poissonCountingProcess_sub_history r

/-- The $(k + 1)$-st jump arrival time $\tau_k(\omega) = \inf\{t \ge 0 \mid k + 1 \le N_t(\omega)\}$
of a counting process $(N_t)$. Returns `0` when fewer than `k + 1` jumps ever occur. -/
def poissonCountingJumpTime {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ≥0 :=
  sInf {t : ℝ≥0 | k + 1 ≤ N t ω}

/-- Defining equation for `ProbabilityTheory.poissonCountingJumpTime`. -/
theorem poissonCountingJumpTime_def {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (k : ℕ) (ω : Ω) :
    poissonCountingJumpTime N k ω = sInf {t : ℝ≥0 | k + 1 ≤ N t ω} := rfl

/-- If `k < N t ω` (equivalently `k + 1 ≤ N t ω`), then `poissonCountingJumpTime N k ω ≤ t`. -/
theorem poissonCountingJumpTime_le {Ω : Type*} {N : ℝ≥0 → Ω → ℕ} {k : ℕ} {t : ℝ≥0} {ω : Ω}
    (hk : k < N t ω) : poissonCountingJumpTime N k ω ≤ t :=
  csInf_le (OrderBot.bddBelow _) hk

/-- At the jump time $\tau_k(\omega)$, a right-continuous counting process has already reached at
least $k + 1$, provided the hitting set $\{t \mid k + 1 \le N_t(\omega)\}$ is nonempty. -/
theorem le_apply_poissonCountingJumpTime {Ω : Type*} {N : ℝ≥0 → Ω → ℕ}
    (hrc : ∀ ω, IsRightContinuous fun t ↦ N t ω) {k : ℕ} {ω : Ω}
    (hne : {t : ℝ≥0 | k + 1 ≤ N t ω}.Nonempty) :
    k + 1 ≤ N (poissonCountingJumpTime N k ω) ω := by
  set τ := poissonCountingJumpTime N k ω
  have hcont : ContinuousWithinAt (fun t ↦ N t ω) (Set.Ici τ) τ :=
    continuousWithinAt_Ioi_iff_Ici.mp (hrc ω τ)
  have hev : ∀ᶠ s in 𝓝[≥] τ, N s ω = N τ ω := by
    have hmem : {n : ℕ | n = N τ ω} ∈ 𝓝 (N τ ω) := by
      simp [nhds_discrete]
    exact hcont hmem
  have hico : ∃ u > τ, Set.Ico τ u ⊆ {s | N s ω = N τ ω} := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    refine ⟨τ + ε.toNNReal, lt_add_of_pos_right τ (Real.toNNReal_pos.mpr hε), fun s hs ↦ ?_⟩
    refine hball ?_ hs.1
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1))]
    have hlt : (s : ℝ) < (τ : ℝ) + ε := by
      calc (s : ℝ) < ((τ + ε.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.mpr hs.2
        _ = (τ : ℝ) + ε := by simp [Real.coe_toNNReal _ hε.le]
    linarith
  obtain ⟨u, hτu, hIco⟩ := hico
  obtain ⟨s, hs_mem, hsu⟩ := (csInf_lt_iff (OrderBot.bddBelow _) hne).mp hτu
  have hs_ico : s ∈ Set.Ico τ u := ⟨csInf_le (OrderBot.bddBelow _) hs_mem, hsu⟩
  rw [← hIco hs_ico]
  exact hs_mem

/-- Every jump arrival time occurring by some finite time is strictly positive whenever `N 0 ω = 0`
and paths are right-continuous. -/
theorem poissonCountingJumpTime_pos_of_mem {Ω : Type*} {N : ℝ≥0 → Ω → ℕ}
    (h0 : ∀ ω, N 0 ω = 0) (hrc : ∀ ω, IsRightContinuous fun t ↦ N t ω) {k : ℕ} {ω : Ω}
    (hne : {t : ℝ≥0 | k + 1 ≤ N t ω}.Nonempty) :
    0 < poissonCountingJumpTime N k ω := by
  refine lt_of_le_of_ne bot_le fun hzero ↦ ?_
  have hle := le_apply_poissonCountingJumpTime hrc hne
  rw [← hzero, h0 ω] at hle
  omega

/-- Exact equivalence `poissonCountingJumpTime N k ω ≤ t ↔ k < N t ω` whenever `k < N T ω` for some
horizon `T` (so `poissonCountingJumpTime` is realized). -/
theorem poissonCountingJumpTime_le_iff_of_lt {Ω : Type*} {N : ℝ≥0 → Ω → ℕ}
    (hmono : ∀ ω, Monotone fun t ↦ N t ω) (hrc : ∀ ω, IsRightContinuous fun t ↦ N t ω)
    {k : ℕ} {t T : ℝ≥0} {ω : Ω} (hkT : k < N T ω) :
    poissonCountingJumpTime N k ω ≤ t ↔ k < N t ω := by
  refine ⟨fun hτt ↦ ?_, poissonCountingJumpTime_le⟩
  exact (le_apply_poissonCountingJumpTime hrc ⟨T, hkT⟩).trans (hmono ω hτt)

/-- Jump times are monotone in `k` whenever the upper index is reached at some finite time. -/
theorem monotone_poissonCountingJumpTime_of_mem {Ω : Type*} {N : ℝ≥0 → Ω → ℕ}
    {k₁ k₂ : ℕ} {ω : Ω} (hk : k₁ ≤ k₂) (hne : {t : ℝ≥0 | k₂ + 1 ≤ N t ω}.Nonempty) :
    poissonCountingJumpTime N k₁ ω ≤ poissonCountingJumpTime N k₂ ω :=
  csInf_le_csInf (OrderBot.bddBelow _) hne fun _ ht ↦ Nat.le_trans (Nat.succ_le_succ hk) ht

/-- Every `poissonCountingJumpTime N k` is measurable whenever `N` has monotone, right-continuous,
measurable paths. -/
@[fun_prop]
theorem measurable_poissonCountingJumpTime {Ω : Type*} [MeasurableSpace Ω] {N : ℝ≥0 → Ω → ℕ}
    (hmono : ∀ ω, Monotone fun t ↦ N t ω) (hrc : ∀ ω, IsRightContinuous fun t ↦ N t ω)
    (hmeas : ∀ t, Measurable (N t)) (k : ℕ) :
    Measurable (poissonCountingJumpTime N k) := by
  refine measurable_of_Iic fun t ↦ ?_
  have hset : (poissonCountingJumpTime N k) ⁻¹' Set.Iic t =
      {ω | k + 1 ≤ N t ω} ∪ ⋂ m : ℕ, {ω | N m ω < k + 1} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq, mem_iInter]
    constructor
    · intro hle
      by_cases hex : ∃ m : ℕ, k + 1 ≤ N (m : ℝ≥0) ω
      · left
        obtain ⟨m, hm⟩ := hex
        exact (le_apply_poissonCountingJumpTime hrc ⟨(m : ℝ≥0), hm⟩).trans (hmono ω hle)
      · right
        push Not at hex
        exact hex
    · rintro (ht | hempty)
      · exact csInf_le (OrderBot.bddBelow _) ht
      · have he : {s : ℝ≥0 | k + 1 ≤ N s ω} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun s hs ↦ ?_
          obtain ⟨m, hm⟩ := exists_nat_ge (s : ℝ)
          have hsm : s ≤ (m : ℝ≥0) := NNReal.coe_le_coe.mp (by simpa using hm)
          exact Nat.not_lt.mpr (hs.trans (hmono ω hsm)) (hempty m)
        have he' : {s : ℝ≥0 | k < N s ω} = ∅ := he
        simp [poissonCountingJumpTime, he']
  rw [hset]
  exact (measurableSet_le measurable_const (hmeas t)).union
    (MeasurableSet.iInter fun m ↦ measurableSet_lt (hmeas m) measurable_const)

private lemma real_poissonMeasure_Ici_two_le (α : ℝ≥0) :
    (poissonMeasure α).real {n : ℕ | 2 ≤ n} ≤ (α : ℝ) ^ 2 / 2 := by
  have hcompl : ({n : ℕ | 2 ≤ n} : Set ℕ)ᶜ = ({0, 1} : Set ℕ) := by
    ext n; simp only [mem_compl_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]; omega
  have hdisj : Disjoint ({0} : Set ℕ) {1} := by simp
  have h01 : ({0, 1} : Set ℕ) = {0} ∪ {1} := rfl
  have hp01 : (poissonMeasure α).real {0, 1} =
      Real.exp (-(α : ℝ)) + Real.exp (-(α : ℝ)) * (α : ℝ) := by
    rw [h01, measureReal_union hdisj MeasurableSet.of_discrete]
    simp [poissonMeasure_real_singleton]
  have hcomp_eq : (poissonMeasure α).real {n : ℕ | 2 ≤ n} =
      1 - Real.exp (-(α : ℝ)) - Real.exp (-(α : ℝ)) * (α : ℝ) := by
    have hprob := measureReal_compl (μ := poissonMeasure α) (s := {n : ℕ | 2 ≤ n})
      MeasurableSet.of_discrete
    rw [hcompl, hp01, probReal_univ] at hprob
    linarith
  rw [hcomp_eq]
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - (1 - Real.exp (-x) - Real.exp (-x) * x)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (x * (1 - Real.exp (-x))) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using ((hasDerivAt_neg x).exp).congr_deriv (by simp)
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) * t)
        ((-Real.exp (-x)) * x + Real.exp (-x) * 1) x := h2.mul (hasDerivAt_id x)
    exact (h1.sub (((hasDerivAt_const x 1).sub h2).sub h3)).congr_deriv (by ring)
  have hf_mono : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      rw [interior_Ici] at hx
      rw [(hf_deriv x).deriv]
      exact mul_nonneg hx.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)))
  have hle := hf_mono (self_mem_Ici (a := (0 : ℝ)))
    (Set.mem_Ici.mpr (NNReal.coe_nonneg α)) (NNReal.coe_nonneg α)
  dsimp only [f] at hle
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, sub_self, mul_zero] at hle
  linarith

private lemma real_poissonMeasure_Ici_one_le (α : ℝ≥0) :
    (poissonMeasure α).real {n : ℕ | 1 ≤ n} ≤ (α : ℝ) := by
  have hcompl : ({n : ℕ | 1 ≤ n} : Set ℕ)ᶜ = ({0} : Set ℕ) := by
    ext n; simp
  have hprob := measureReal_compl (μ := poissonMeasure α) (s := {n : ℕ | 1 ≤ n})
    MeasurableSet.of_discrete
  rw [hcompl, probReal_univ, poissonMeasure_real_singleton_zero] at hprob
  have hexp : 1 - (α : ℝ) ≤ Real.exp (-(α : ℝ)) := by
    linarith [Real.add_one_le_exp (-(α : ℝ))]
  linarith

/-- Almost surely, every Poisson counting process has strictly increasing jump arrival times (no
simultaneous jumps of size $\ge 2$ ever occur). -/
theorem IsPoissonCountingProcess.ae_strictMonoOn_poissonCountingJumpTime
    {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} {P : Measure Ω} (hN : IsPoissonCountingProcess N r P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ ⦃k₁ k₂ : ℕ⦄, k₁ < k₂ → k₂ < N t ω →
      poissonCountingJumpTime N k₁ ω < poissonCountingJumpTime N k₂ ω := by
  let _ : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hT : ∀ T : ℕ, ∀ᵐ ω ∂P, ∀ ⦃k₁ k₂ : ℕ⦄, k₁ < k₂ → k₂ < N (T : ℝ≥0) ω →
      poissonCountingJumpTime N k₁ ω < poissonCountingJumpTime N k₂ ω := by
    intro T
    let Bad : Set Ω := {ω | ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ k₂ < N (T : ℝ≥0) ω ∧
      poissonCountingJumpTime N k₂ ω ≤ poissonCountingJumpTime N k₁ ω}
    have hBad_sub : ∀ (m : ℕ), 0 < m →
        Bad ⊆ ⋃ j : Fin m,
          {ω | 2 ≤ N ((((j : ℕ) + 1 : ℕ) : ℝ≥0) * ((T : ℝ≥0) / m)) ω -
            N (((j : ℕ) : ℝ≥0) * ((T : ℝ≥0) / m)) ω} := by
      intro m hm ω ⟨k₁, k₂, hk12, hk2T, hle⟩
      have hmono_k : poissonCountingJumpTime N k₁ ω ≤ poissonCountingJumpTime N k₂ ω :=
        monotone_poissonCountingJumpTime_of_mem hk12.le ⟨(T : ℝ≥0), hk2T⟩
      have heq_τ : poissonCountingJumpTime N k₁ ω = poissonCountingJumpTime N k₂ ω :=
        le_antisymm hmono_k hle
      have hpos_τ : 0 < poissonCountingJumpTime N k₁ ω :=
        poissonCountingJumpTime_pos_of_mem hN.zero_apply hN.rightContinuous_path
          ⟨(T : ℝ≥0), hk12.trans hk2T⟩
      have hle_τ : poissonCountingJumpTime N k₁ ω ≤ (T : ℝ≥0) :=
        poissonCountingJumpTime_le (hk12.trans hk2T)
      have hTpos : (0 : ℝ≥0) < T := by
        by_contra hT0
        have hT0' : (T : ℝ≥0) = 0 := le_antisymm (not_lt.mp hT0) bot_le
        rw [hT0', hN.zero_apply] at hk2T
        omega
      let δ : ℝ≥0 := (T : ℝ≥0) / m
      have hδpos : 0 < δ := div_pos hTpos (Nat.cast_pos.mpr hm)
      let u : ℝ := (poissonCountingJumpTime N k₁ ω : ℝ) / (δ : ℝ)
      have hu_pos : 0 < u := div_pos (NNReal.coe_pos.mpr hpos_τ) (NNReal.coe_pos.mpr hδpos)
      have hceil_pos : 0 < Nat.ceil u := Nat.ceil_pos.mpr hu_pos
      let jNat : ℕ := Nat.ceil u - 1
      have hj_lt : jNat < m := by
        have hdiv : u ≤ m := by
          have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          have hTpos' : (0 : ℝ) < T := by exact_mod_cast hTpos
          calc u = (poissonCountingJumpTime N k₁ ω : ℝ) / ((T : ℝ) / (m : ℝ)) := by
                simp only [u, δ, NNReal.coe_div, NNReal.coe_natCast]
            _ ≤ (T : ℝ) / ((T : ℝ) / (m : ℝ)) := by
                gcongr; exact NNReal.coe_le_coe.mpr hle_τ
            _ = (m : ℝ) := by field_simp
        have hceil := Nat.ceil_le.mpr hdiv
        omega
      let j : Fin m := ⟨jNat, hj_lt⟩
      refine mem_iUnion.mpr ⟨j, ?_⟩
      have hlt_left : ((j : ℕ) : ℝ≥0) * δ < poissonCountingJumpTime N k₁ ω := by
        have h1 : (jNat : ℝ) < u := by
          have hnot : ¬ u ≤ jNat := fun hle' ↦ by
            have := Nat.ceil_le.mpr hle'
            omega
          exact lt_of_not_ge hnot
        have h2 : (jNat : ℝ) * (δ : ℝ) < poissonCountingJumpTime N k₁ ω :=
          (lt_div_iff₀ (NNReal.coe_pos.mpr hδpos)).mp h1
        exact_mod_cast h2
      have hle_right : poissonCountingJumpTime N k₁ ω ≤ (((j : ℕ) + 1 : ℕ) : ℝ≥0) * δ := by
        have h1 : u ≤ (jNat + 1 : ℕ) := by
          calc u ≤ Nat.ceil u := Nat.le_ceil _
            _ = (jNat + 1 : ℕ) := by norm_cast; omega
        have h2 : (poissonCountingJumpTime N k₁ ω : ℝ) ≤ ((jNat + 1 : ℕ) : ℝ) * (δ : ℝ) :=
          (div_le_iff₀ (NNReal.coe_pos.mpr hδpos)).mp h1
        exact_mod_cast h2
      have hleft_lt : N (((j : ℕ) : ℝ≥0) * δ) ω < k₁ + 1 := by
        by_contra hnot
        exact hlt_left.not_ge (csInf_le (OrderBot.bddBelow _) (not_lt.mp hnot))
      have hright_ge : k₂ + 1 ≤ N ((((j : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω := by
        refine (le_apply_poissonCountingJumpTime hN.rightContinuous_path ⟨(T : ℝ≥0), hk2T⟩).trans ?_
        rw [← heq_τ]
        exact hN.monotone_path ω hle_right
      change 2 ≤ N ((((j : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω - N (((j : ℕ) : ℝ≥0) * δ) ω
      omega
    have hPBad0 : P.real Bad = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨m, hm⟩ := exists_nat_gt ((r : ℝ) ^ 2 * (T : ℝ) ^ 2 / (2 * ε))
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
        rw [hm0', Nat.cast_zero] at hm
        have hnn : 0 ≤ (r : ℝ) ^ 2 * (T : ℝ) ^ 2 / (2 * ε) := by positivity
        linarith
      let δ : ℝ≥0 := (T : ℝ≥0) / m
      have hbound : P.real Bad ≤ (m : ℝ) * ((r : ℝ) * (δ : ℝ)) ^ 2 / 2 := by
        have hsub_u : P.real Bad ≤ P.real (⋃ j : Fin m,
            {ω | 2 ≤ N ((((j : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω -
              N (((j : ℕ) : ℝ≥0) * δ) ω}) :=
          measureReal_mono (hBad_sub m hm_pos) (measure_ne_top P _)
        have hunion := measureReal_iUnion_fintype_le (μ := P)
          (fun j : Fin m ↦ {ω | 2 ≤ N ((((j : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω -
            N (((j : ℕ) : ℝ≥0) * δ) ω})
        have hterm (j : Fin m) : P.real
            {ω | 2 ≤ N ((((j : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω -
              N (((j : ℕ) : ℝ≥0) * δ) ω} ≤ ((r : ℝ) * (δ : ℝ)) ^ 2 / 2 := by
          have hjle : (((j : ℕ) : ℝ≥0) * δ) ≤ ((((j : ℕ) + 1 : ℕ) : ℝ≥0) * δ) := by
            gcongr; omega
          have hsub_eq : ((((j : ℕ) + 1 : ℕ) : ℝ≥0) * δ) - (((j : ℕ) : ℝ≥0) * δ) = δ := by
            apply NNReal.coe_injective
            rw [NNReal.coe_sub hjle]
            push_cast
            ring
          have hlaw := hN.hasLaw_sub hjle
          rw [hsub_eq] at hlaw
          have hpre : {ω | 2 ≤ N ((((j : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω -
              N (((j : ℕ) : ℝ≥0) * δ) ω} =
              (fun ω ↦ N ((((j : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω -
                N (((j : ℕ) : ℝ≥0) * δ) ω) ⁻¹' {n : ℕ | 2 ≤ n} := rfl
          have hm_sub : Measurable (fun ω ↦ N ((((j : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω -
              N (((j : ℕ) : ℝ≥0) * δ) ω) :=
            (hN.measurable_eval _).sub (hN.measurable_eval _)
          rw [hpre, measureReal_def, ← Measure.map_apply hm_sub MeasurableSet.of_discrete,
            hlaw.map_eq, ← measureReal_def]
          simpa only [NNReal.coe_mul] using real_poissonMeasure_Ici_two_le (r * δ)
        calc P.real Bad ≤ (∑ j : Fin m, P.real
            {ω | 2 ≤ N ((((j : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω -
              N (((j : ℕ) : ℝ≥0) * δ) ω}) := hsub_u.trans hunion
          _ ≤ ∑ _j : Fin m, ((r : ℝ) * (δ : ℝ)) ^ 2 / 2 :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (m : ℝ) * ((r : ℝ) * (δ : ℝ)) ^ 2 / 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hsmall : (m : ℝ) * ((r : ℝ) * (δ : ℝ)) ^ 2 / 2 ≤ ε := by
        have hmpos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        have hrew : (m : ℝ) * ((r : ℝ) * (δ : ℝ)) ^ 2 / 2 =
            ((r : ℝ) ^ 2 * (T : ℝ) ^ 2) / (2 * (m : ℝ)) := by
          simp only [δ, NNReal.coe_div, NNReal.coe_natCast]
          field_simp
        rw [hrew, div_le_iff₀ (by positivity)]
        have hm_mul := (div_lt_iff₀ (by positivity : 0 < 2 * ε)).mp hm
        linarith
      exact hbound.trans hsmall
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_)
      ((measureReal_eq_zero_iff (measure_ne_top P Bad)).mp hPBad0)
    push Not at hω
    obtain ⟨k₁, k₂, hk12, hk2T, hle⟩ := hω
    exact ⟨k₁, k₂, hk12, hk2T, hle⟩
  filter_upwards [ae_all_iff.mpr hT] with ω hω t k₁ k₂ hk12 hk2t
  obtain ⟨T, hT'⟩ := exists_nat_ge (t : ℝ)
  have htT : t ≤ (T : ℝ≥0) := NNReal.coe_le_coe.mp (by simpa using hT')
  exact hω T hk12 (lt_of_lt_of_le hk2t (hN.monotone_path ω htT))

end PoissonCountingProcess

/-! ### Compound Poisson paths and Poisson random jump measures -/

section CompoundPoissonPath

/-- The compound Poisson sample path $Z_t(\omega) = \sum_{k < N_t(\omega)} Y_k(\omega)$ built
from a counting process $(N_t)$ and jump sequence $(Y_k)$. -/
def compoundPoissonPath {Ω E : Type*} [AddCommMonoid E]
    (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → E) (t : ℝ≥0) (ω : Ω) : E :=
  ∑ k ∈ Finset.range (N t ω), Y k ω

/-- Defining equation for `ProbabilityTheory.compoundPoissonPath`. -/
theorem compoundPoissonPath_def {Ω E : Type*} [AddCommMonoid E]
    (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → E) (t : ℝ≥0) (ω : Ω) :
    compoundPoissonPath N Y t ω = ∑ k ∈ Finset.range (N t ω), Y k ω := rfl

/-- When $N_0(\omega) = 0$, the compound Poisson path vanishes at $t = 0$. -/
@[simp, grind =]
theorem compoundPoissonPath_zero_time {Ω E : Type*} [AddCommMonoid E]
    {N : ℝ≥0 → Ω → ℕ} (h0 : ∀ ω, N 0 ω = 0) (Y : ℕ → Ω → E) (ω : Ω) :
    compoundPoissonPath N Y 0 ω = 0 := by
  simp [compoundPoissonPath_def, h0 ω]

/-- A compound Poisson path at any fixed time `t` is measurable when `N t` and all `Y k` are
measurable. -/
@[fun_prop]
theorem measurable_compoundPoissonPath {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [AddCommMonoid E] [MeasurableAdd₂ E] {N : ℝ≥0 → Ω → ℕ} {Y : ℕ → Ω → E}
    (hN : ∀ t, Measurable (N t)) (hY : ∀ k, Measurable (Y k)) (t : ℝ≥0) :
    Measurable (compoundPoissonPath N Y t) := by
  have hsum : Measurable (fun p : ℕ × (ℕ → E) ↦ ∑ k ∈ Finset.range p.1, p.2 k) :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun k _ ↦ measurable_pi_apply k
  exact hsum.comp ((hN t).prodMk (measurable_pi_iff.mpr hY))

/-- If $N$ is a rate-$r$ Poisson counting process, $Y$ is an i.i.d. sequence with law
$\mu$, and $N_t$ is independent of $(Y_k)_{k \in \mathbb{N}}$, then `compoundPoissonPath N Y t`
has the compound Poisson law `compoundPoissonMeasure (r * t) μ`. -/
theorem hasLaw_compoundPoissonPath {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [AddCommMonoid E] [MeasurableAdd₂ E] {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {Y : ℕ → Ω → E}
    {r : ℝ≥0} {μ : Measure E}
    (hN : IsPoissonCountingProcess N r P) (hY_ind : iIndepFun Y P)
    (hY_law : ∀ k, HasLaw (Y k) μ P) (hNY : ∀ t, IndepFun (N t) (fun ω k ↦ Y k ω) P)
    (t : ℝ≥0) :
    HasLaw (compoundPoissonPath N Y t) (compoundPoissonMeasure (r * t) μ) P := by
  let _ : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have h := hY_ind.hasLaw_sum_range_bind hY_law (hN.hasLaw_eval t) (hNY t)
  rw [← compoundPoissonMeasure_def] at h
  exact h

/-- The Poisson random jump measure $N_t(\omega, \cdot)$ on $E \setminus \{0\}$ associated with a
counting process $(N_t)$ and jump sequence $(Y_k)$. -/
def poissonJumpMeasure {Ω E : Type*} [MeasurableSpace E] [Zero E]
    (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → E) (t : ℝ≥0) (ω : Ω) : Measure E :=
  (∑ k ∈ Finset.range (N t ω), Measure.dirac (Y k ω)).restrict ({0}ᶜ)

/-- Defining equation for `ProbabilityTheory.poissonJumpMeasure`. -/
theorem poissonJumpMeasure_def {Ω E : Type*} [MeasurableSpace E] [Zero E]
    (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → E) (t : ℝ≥0) (ω : Ω) :
    poissonJumpMeasure N Y t ω =
      (∑ k ∈ Finset.range (N t ω), Measure.dirac (Y k ω)).restrict ({0}ᶜ) := rfl

/-- Evaluation of `poissonJumpMeasure N Y t ω` on a measurable set `U` counts the indices
`k < N t ω` with `Y k ω ∈ U \ {0}`. -/
theorem poissonJumpMeasure_apply {Ω E : Type*} [MeasurableSpace E] [Zero E]
    [MeasurableSingletonClass E]
    (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → E) (t : ℝ≥0) (ω : Ω) {U : Set E} (hU : MeasurableSet U) :
    poissonJumpMeasure N Y t ω U =
      ∑ k ∈ Finset.range (N t ω), (U \ {0}).indicator (fun _ ↦ (1 : ℝ≥0∞)) (Y k ω) := by
  rw [poissonJumpMeasure_def, Measure.restrict_apply hU]
  have hsum : ∀ (n : ℕ),
      (∑ k ∈ Finset.range n, Measure.dirac (Y k ω)) (U ∩ ({0}ᶜ : Set E)) =
        ∑ k ∈ Finset.range n, (U \ {0}).indicator (fun _ ↦ (1 : ℝ≥0∞)) (Y k ω) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_apply, ih, Finset.sum_range_succ,
        Measure.dirac_apply' _ (hU.inter (measurableSet_singleton 0).compl)]
      rfl
  exact hsum (N t ω)

/-- Real-valued evaluation of `poissonJumpMeasure N Y t ω` on a measurable set `U`. -/
theorem poissonJumpMeasure_real_apply {Ω E : Type*} [MeasurableSpace E] [Zero E]
    [MeasurableSingletonClass E]
    (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → E) (t : ℝ≥0) (ω : Ω) {U : Set E} (hU : MeasurableSet U) :
    (poissonJumpMeasure N Y t ω).real U =
      ∑ k ∈ Finset.range (N t ω), (U \ {0}).indicator (fun _ ↦ (1 : ℝ)) (Y k ω) := by
  rw [measureReal_def, poissonJumpMeasure_apply N Y t ω hU]
  rw [ENNReal.toReal_sum fun k _ ↦ by
    by_cases hmem : Y k ω ∈ U \ {0} <;> simp [hmem]]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hmem : Y k ω ∈ U \ {0} <;> simp [hmem]

/-- The Lévy jump intensity measure $\nu = r \cdot \mu|_{\{0\}^c}$ associated with rate $r$ and
jump distribution $\mu$. -/
def jumpIntensityMeasure {E : Type*} [MeasurableSpace E] [Zero E]
    (r : ℝ≥0) (μ : Measure E) : Measure E :=
  (r : ℝ≥0∞) • μ.restrict ({0}ᶜ)

/-- Defining equation for `ProbabilityTheory.jumpIntensityMeasure`. -/
theorem jumpIntensityMeasure_def {E : Type*} [MeasurableSpace E] [Zero E]
    (r : ℝ≥0) (μ : Measure E) :
    jumpIntensityMeasure r μ = (r : ℝ≥0∞) • μ.restrict ({0}ᶜ) := rfl

/-- When $\mu(\{0\}) = 0$, `jumpIntensityMeasure r μ` simplifies to `(r : ℝ≥0∞) • μ`. -/
@[simp, grind =]
theorem jumpIntensityMeasure_of_singleton_zero {E : Type*} [MeasurableSpace E] [Zero E]
    (r : ℝ≥0) {μ : Measure E} (hμ0 : μ {0} = 0) :
    jumpIntensityMeasure r μ = (r : ℝ≥0∞) • μ := by
  rw [jumpIntensityMeasure_def]
  congr 1
  ext s hs
  rw [Measure.restrict_apply hs, show s ∩ ({0}ᶜ : Set E) = s \ {0} from rfl]
  exact measure_sdiff_null hμ0

/-- `jumpIntensityMeasure r μ` is a finite measure whenever `μ` is finite. -/
instance isFiniteMeasure_jumpIntensityMeasure {E : Type*} [MeasurableSpace E] [Zero E]
    (r : ℝ≥0) (μ : Measure E) [IsFiniteMeasure μ] :
    IsFiniteMeasure (jumpIntensityMeasure r μ) := by
  rw [jumpIntensityMeasure_def]
  exact ⟨by
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩

/-- The expected Poisson random jump count $\mathbb{E}[N_t(U)]$ equals the scaled intensity
$r t \cdot \mu(U \setminus \{0\}) = t \cdot \nu(U)$. -/
theorem integral_poissonJumpMeasure_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Zero E] [MeasurableSingletonClass E] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {Y : ℕ → Ω → E} {r : ℝ≥0} {μ : Measure E}
    (hN : IsPoissonCountingProcess N r P) (hY_law : ∀ k, HasLaw (Y k) μ P)
    (hNY : ∀ t, IndepFun (N t) (fun ω k ↦ Y k ω) P) (t : ℝ≥0)
    {U : Set E} (hU : MeasurableSet U) :
    ∫ ω, (poissonJumpMeasure N Y t ω).real U ∂P =
      (t : ℝ) * (jumpIntensityMeasure r μ).real U := by
  let _ : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let _ : IsProbabilityMeasure μ := (hY_law 0).isProbabilityMeasure_iff.mp inferInstance
  let ind : E → ℝ := (U \ {0}).indicator fun _ ↦ (1 : ℝ)
  have hind_meas : Measurable ind :=
    measurable_const.indicator (hU.diff (measurableSet_singleton 0))
  let Fsum : ℕ × (ℕ → E) → ℝ := fun p ↦ ∑ k ∈ Finset.range p.1, ind (p.2 k)
  have hmeas_sum : Measurable Fsum :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun k _ ↦ hind_meas.comp (measurable_pi_apply k)
  have hrew : (fun ω ↦ (poissonJumpMeasure N Y t ω).real U) =
      fun ω ↦ Fsum (N t ω, fun k ↦ Y k ω) := by
    ext ω; exact poissonJumpMeasure_real_apply N Y t ω hU
  rw [hrew]
  let ρ := P.map (fun ω k ↦ Y k ω)
  have hY_seq_aemeas : AEMeasurable (fun ω k ↦ Y k ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hY_law k).aemeasurable
  have h_prod : P.map (fun ω ↦ (N t ω, fun k ↦ Y k ω)) =
      (poissonMeasure (r * t)).prod ρ := by
    rw [(hNY t).map_prod_eq_prod_map_map (hN.measurable_eval t).aemeasurable hY_seq_aemeas,
      (hN.hasLaw_eval t).map_eq]
  have h_int_prod : Integrable Fsum ((poissonMeasure (r * t)).prod ρ) := by
    have hnat : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure (r * t)) := by
      simpa using integrable_natCast_rpow_poissonMeasure (r * t) zero_le_one
    refine (hnat.comp_fst ρ).mono' hmeas_sum.aestronglyMeasurable (ae_of_all _ fun ⟨n, y⟩ ↦ ?_)
    rw [Real.norm_eq_abs]
    have hle1 (x : E) : |ind x| ≤ 1 := by
      dsimp only [ind]
      by_cases hx : x ∈ U \ {0} <;> simp [hx]
    calc |∑ k ∈ Finset.range n, ind (y k)|
        ≤ ∑ k ∈ Finset.range n, |ind (y k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hle1 (y k)
      _ = (n : ℝ) := by simp
  change ∫ ω, Fsum ((fun ω ↦ (N t ω, fun k ↦ Y k ω)) ω) ∂P =
    (t : ℝ) * (jumpIntensityMeasure r μ).real U
  rw [← integral_map ((hN.measurable_eval t).aemeasurable.prodMk hY_seq_aemeas)
    hmeas_sum.aestronglyMeasurable, h_prod, integral_prod _ h_int_prod]
  have hinner (n : ℕ) : (∫ y : ℕ → E, Fsum (n, y) ∂ρ) = (n : ℝ) * μ.real (U \ {0}) := by
    have heval (k : ℕ) : (∫ y : ℕ → E, ind (y k) ∂ρ) = μ.real (U \ {0}) := by
      dsimp only [ρ]
      change ∫ y : ℕ → E, (ind ∘ fun f : ℕ → E ↦ f k) y ∂P.map (fun ω k ↦ Y k ω) = _
      rw [integral_map hY_seq_aemeas (hind_meas.comp (measurable_pi_apply k)).aestronglyMeasurable]
      change ∫ ω, ind (Y k ω) ∂P = μ.real (U \ {0})
      rw [← integral_map (hY_law k).aemeasurable hind_meas.aestronglyMeasurable,
        (hY_law k).map_eq]
      dsimp only [ind]
      rw [integral_indicator (hU.diff (measurableSet_singleton 0)), setIntegral_const, smul_eq_mul,
        mul_one]
    have hint_k (k : ℕ) : Integrable (fun y : ℕ → E ↦ ind (y k)) ρ :=
      Integrable.of_bound (hind_meas.comp (measurable_pi_apply k)).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by
          dsimp only [ind]
          rw [Real.norm_eq_abs]
          by_cases hx : y k ∈ U \ {0} <;> simp [hx])
    dsimp only [Fsum]
    rw [integral_finsetSum _ fun k _ ↦ hint_k k]
    simp_rw [heval, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [hinner]
  rw [integral_mul_const, integral_natCast_poissonMeasure]
  simp only [jumpIntensityMeasure_def, measureReal_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply hU, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mul]
  have hinter : U ∩ ({0}ᶜ : Set E) = U \ {0} := by ext x; simp [Set.sdiff_eq]
  rw [hinter]
  ring

end CompoundPoissonPath

/-! ### Independent compound Poisson families and canonical realization -/

section IndependentFamily

/-- A finite family $(N_j, Y_j)_{j \in \iota}$ of independent compound Poisson processes on
$(\Omega, P)$ with jump rates $r_j \in \mathbb{R}_{\ge 0}$ and jump distributions $\mu_j$. -/
structure IsIndepCompoundPoissonFamily {ι Ω E : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace E]
    (N : ι → ℝ≥0 → Ω → ℕ) (Y : ι → ℕ → Ω → E)
    (r : ι → ℝ≥0) (μ : ι → Measure E) (P : Measure Ω) : Prop where
  countingProcess : ∀ j, IsPoissonCountingProcess (N j) (r j) P
  hasLaw_jump : ∀ j k, HasLaw (Y j k) (μ j) P
  indep_counting_jump : IndepFun (fun ω j t ↦ N j t ω) (fun ω j k ↦ Y j k ω) P
  iIndepFun_counting : iIndepFun (fun j ω t ↦ N j t ω) P
  iIndepFun_jump : iIndepFun (fun (p : ι × ℕ) ω ↦ Y p.1 p.2 ω) P

/-- Coordinate projection: in an independent compound Poisson family, each jump sequence `(Y j k)_k`
is mutually independent. -/
theorem IsIndepCompoundPoissonFamily.iIndepFun_jump_coord {ι Ω E : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace E]
    {N : ι → ℝ≥0 → Ω → ℕ} {Y : ι → ℕ → Ω → E} {r : ι → ℝ≥0} {μ : ι → Measure E} {P : Measure Ω}
    (h : IsIndepCompoundPoissonFamily N Y r μ P) (j : ι) :
    iIndepFun (Y j) P :=
  h.iIndepFun_jump.precomp (g := fun k : ℕ ↦ (j, k)) fun _ _ heq ↦ (Prod.mk.inj heq).2

/-- Coordinate projection: in an independent compound Poisson family, `N j t` is independent of the
jump sequence `(Y j k)_k` for each `j` and `t`. -/
theorem IsIndepCompoundPoissonFamily.indepFun_eval_jump {ι Ω E : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace E]
    {N : ι → ℝ≥0 → Ω → ℕ} {Y : ι → ℕ → Ω → E} {r : ι → ℝ≥0} {μ : ι → Measure E} {P : Measure Ω}
    (h : IsIndepCompoundPoissonFamily N Y r μ P) (j : ι) (t : ℝ≥0) :
    IndepFun (N j t) (fun ω k ↦ Y j k ω) P :=
  h.indep_counting_jump.comp ((measurable_pi_apply t).comp (measurable_pi_apply j))
    (measurable_pi_apply j)

/-- Every coordinate compound Poisson path in an independent family has marginal law
`compoundPoissonMeasure (r j * t) (μ j)`. -/
theorem IsIndepCompoundPoissonFamily.hasLaw_compoundPoissonPath {ι Ω E : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]
    {N : ι → ℝ≥0 → Ω → ℕ} {Y : ι → ℕ → Ω → E} {r : ι → ℝ≥0} {μ : ι → Measure E} {P : Measure Ω}
    (h : IsIndepCompoundPoissonFamily N Y r μ P) (j : ι) (t : ℝ≥0) :
    HasLaw (compoundPoissonPath (N j) (Y j) t) (compoundPoissonMeasure (r j * t) (μ j)) P :=
  ProbabilityTheory.hasLaw_compoundPoissonPath (h.countingProcess j) (h.iIndepFun_jump_coord j)
    (h.hasLaw_jump j) (h.indepFun_eval_jump j) t

/-- Every probability space carrying `IsIndepCompoundPoissonFamily` on a nonempty index type is a
probability measure. -/
theorem IsIndepCompoundPoissonFamily.isProbabilityMeasure {ι Ω E : Type*} [Fintype ι]
    [Nonempty ι] [MeasurableSpace Ω] [MeasurableSpace E]
    {N : ι → ℝ≥0 → Ω → ℕ} {Y : ι → ℕ → Ω → E} {r : ι → ℝ≥0} {μ : ι → Measure E} {P : Measure Ω}
    (h : IsIndepCompoundPoissonFamily N Y r μ P) :
    IsProbabilityMeasure P :=
  (h.countingProcess (Classical.arbitrary ι)).isProbabilityMeasure

/-- Almost surely in an independent compound Poisson family, distinct coordinates never jump at the
same time. -/
theorem IsIndepCompoundPoissonFamily.ae_disjoint_poissonCountingJumpTimes
    {ι Ω E : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace E]
    {N : ι → ℝ≥0 → Ω → ℕ} {Y : ι → ℕ → Ω → E}
    {r : ι → ℝ≥0} {μ : ι → Measure E} {P : Measure Ω}
    (h : IsIndepCompoundPoissonFamily N Y r μ P) :
    ∀ᵐ ω ∂P, ∀ j₁ j₂ : ι, j₁ ≠ j₂ → ∀ t : ℝ≥0,
      ∀ k₁ < N j₁ t ω, ∀ k₂ < N j₂ t ω,
        poissonCountingJumpTime (N j₁) k₁ ω ≠ poissonCountingJumpTime (N j₂) k₂ ω := by
  let _ : IsProbabilityMeasure P := h.iIndepFun_counting.isProbabilityMeasure
  have hpair : ∀ (j₁ j₂ : ι), j₁ ≠ j₂ → ∀ (T : ℕ), ∀ᵐ ω ∂P,
      ∀ k₁ < N j₁ (T : ℝ≥0) ω, ∀ k₂ < N j₂ (T : ℝ≥0) ω,
        poissonCountingJumpTime (N j₁) k₁ ω ≠ poissonCountingJumpTime (N j₂) k₂ ω := by
    intro j₁ j₂ hj T
    let Bad : Set Ω := {ω | ∃ k₁ < N j₁ (T : ℝ≥0) ω, ∃ k₂ < N j₂ (T : ℝ≥0) ω,
      poissonCountingJumpTime (N j₁) k₁ ω = poissonCountingJumpTime (N j₂) k₂ ω}
    have hBad_sub : ∀ (m : ℕ), 0 < m →
        Bad ⊆ ⋃ i : Fin m,
          {ω | 1 ≤ N j₁ ((((i : ℕ) + 1 : ℕ) : ℝ≥0) * ((T : ℝ≥0) / m)) ω -
            N j₁ (((i : ℕ) : ℝ≥0) * ((T : ℝ≥0) / m)) ω ∧
               1 ≤ N j₂ ((((i : ℕ) + 1 : ℕ) : ℝ≥0) * ((T : ℝ≥0) / m)) ω -
            N j₂ (((i : ℕ) : ℝ≥0) * ((T : ℝ≥0) / m)) ω} := by
      intro m hm ω ⟨k₁, hk1T, k₂, hk2T, heq⟩
      have hpos_τ : 0 < poissonCountingJumpTime (N j₁) k₁ ω :=
        poissonCountingJumpTime_pos_of_mem (h.countingProcess j₁).zero_apply
          (h.countingProcess j₁).rightContinuous_path ⟨(T : ℝ≥0), hk1T⟩
      have hle_τ : poissonCountingJumpTime (N j₁) k₁ ω ≤ (T : ℝ≥0) :=
        poissonCountingJumpTime_le hk1T
      have hTpos : (0 : ℝ≥0) < T := by
        by_contra hT0
        have hT0' : (T : ℝ≥0) = 0 := le_antisymm (not_lt.mp hT0) bot_le
        rw [hT0', (h.countingProcess j₁).zero_apply] at hk1T
        omega
      let δ : ℝ≥0 := (T : ℝ≥0) / m
      have hδpos : 0 < δ := div_pos hTpos (Nat.cast_pos.mpr hm)
      let u : ℝ := (poissonCountingJumpTime (N j₁) k₁ ω : ℝ) / (δ : ℝ)
      have hu_pos : 0 < u := div_pos (NNReal.coe_pos.mpr hpos_τ) (NNReal.coe_pos.mpr hδpos)
      have hceil_pos : 0 < Nat.ceil u := Nat.ceil_pos.mpr hu_pos
      let iNat : ℕ := Nat.ceil u - 1
      have hi_lt : iNat < m := by
        have hdiv : u ≤ m := by
          have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          have hTpos' : (0 : ℝ) < T := by exact_mod_cast hTpos
          calc u = (poissonCountingJumpTime (N j₁) k₁ ω : ℝ) / ((T : ℝ) / (m : ℝ)) := by
                simp only [u, δ, NNReal.coe_div, NNReal.coe_natCast]
            _ ≤ (T : ℝ) / ((T : ℝ) / (m : ℝ)) := by
                gcongr; exact NNReal.coe_le_coe.mpr hle_τ
            _ = (m : ℝ) := by field_simp
        have hceil := Nat.ceil_le.mpr hdiv
        omega
      let i : Fin m := ⟨iNat, hi_lt⟩
      refine mem_iUnion.mpr ⟨i, ?_⟩
      have hlt_left : ((i : ℕ) : ℝ≥0) * δ < poissonCountingJumpTime (N j₁) k₁ ω := by
        have h1 : (iNat : ℝ) < u := by
          have hnot : ¬ u ≤ iNat := fun hle' ↦ by
            have := Nat.ceil_le.mpr hle'
            omega
          exact lt_of_not_ge hnot
        have h2 : (iNat : ℝ) * (δ : ℝ) < poissonCountingJumpTime (N j₁) k₁ ω :=
          (lt_div_iff₀ (NNReal.coe_pos.mpr hδpos)).mp h1
        exact_mod_cast h2
      have hle_right : poissonCountingJumpTime (N j₁) k₁ ω ≤ (((i : ℕ) + 1 : ℕ) : ℝ≥0) * δ := by
        have h1 : u ≤ (iNat + 1 : ℕ) := by
          calc u ≤ Nat.ceil u := Nat.le_ceil _
            _ = (iNat + 1 : ℕ) := by norm_cast; omega
        have h2 : (poissonCountingJumpTime (N j₁) k₁ ω : ℝ) ≤ ((iNat + 1 : ℕ) : ℝ) * (δ : ℝ) :=
          (div_le_iff₀ (NNReal.coe_pos.mpr hδpos)).mp h1
        exact_mod_cast h2
      have h1L : N j₁ (((i : ℕ) : ℝ≥0) * δ) ω < k₁ + 1 := by
        by_contra hnot
        exact hlt_left.not_ge (csInf_le (OrderBot.bddBelow _) (not_lt.mp hnot))
      have h1R : k₁ + 1 ≤ N j₁ ((((i : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω := by
        refine (le_apply_poissonCountingJumpTime (h.countingProcess j₁).rightContinuous_path
          ⟨(T : ℝ≥0), hk1T⟩).trans ((h.countingProcess j₁).monotone_path ω hle_right)
      have h2L : N j₂ (((i : ℕ) : ℝ≥0) * δ) ω < k₂ + 1 := by
        by_contra hnot
        have hlt2 : ((i : ℕ) : ℝ≥0) * δ < poissonCountingJumpTime (N j₂) k₂ ω := heq ▸ hlt_left
        exact hlt2.not_ge (csInf_le (OrderBot.bddBelow _) (not_lt.mp hnot))
      have h2R : k₂ + 1 ≤ N j₂ ((((i : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω := by
        refine (le_apply_poissonCountingJumpTime (h.countingProcess j₂).rightContinuous_path
          ⟨(T : ℝ≥0), hk2T⟩).trans ?_
        rw [← heq]
        exact (h.countingProcess j₂).monotone_path ω hle_right
      change 1 ≤ N j₁ ((((i : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω - N j₁ (((i : ℕ) : ℝ≥0) * δ) ω ∧
        1 ≤ N j₂ ((((i : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω - N j₂ (((i : ℕ) : ℝ≥0) * δ) ω
      exact ⟨by omega, by omega⟩
    have hPBad0 : P.real Bad = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨m, hm⟩ := exists_nat_gt ((r j₁ : ℝ) * (r j₂ : ℝ) * (T : ℝ) ^ 2 / ε)
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
        rw [hm0', Nat.cast_zero] at hm
        have hnn : 0 ≤ (r j₁ : ℝ) * (r j₂ : ℝ) * (T : ℝ) ^ 2 / ε := by positivity
        linarith
      let δ : ℝ≥0 := (T : ℝ≥0) / m
      have hsub_u : P.real Bad ≤ P.real (⋃ i : Fin m,
          {ω | 1 ≤ N j₁ ((((i : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω -
            N j₁ (((i : ℕ) : ℝ≥0) * δ) ω ∧
               1 ≤ N j₂ ((((i : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω -
            N j₂ (((i : ℕ) : ℝ≥0) * δ) ω}) :=
        measureReal_mono (hBad_sub m hm_pos) (measure_ne_top P _)
      have hunion := measureReal_iUnion_fintype_le (μ := P)
        (fun i : Fin m ↦
          {ω | 1 ≤ N j₁ ((((i : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω - N j₁ (((i : ℕ) : ℝ≥0) * δ) ω ∧
               1 ≤ N j₂ ((((i : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω - N j₂ (((i : ℕ) : ℝ≥0) * δ) ω})
      have hterm (i : Fin m) : P.real
          {ω | 1 ≤ N j₁ ((((i : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω - N j₁ (((i : ℕ) : ℝ≥0) * δ) ω ∧
               1 ≤ N j₂ ((((i : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω - N j₂ (((i : ℕ) : ℝ≥0) * δ) ω} ≤
          ((r j₁ : ℝ) * (δ : ℝ)) * ((r j₂ : ℝ) * (δ : ℝ)) := by
        let t₁ : ℝ≥0 := ((i : ℕ) : ℝ≥0) * δ
        let t₂ : ℝ≥0 := (((i : ℕ) + 1 : ℕ) : ℝ≥0) * δ
        have hle : t₁ ≤ t₂ := by dsimp [t₁, t₂]; gcongr; omega
        have hdiff : t₂ - t₁ = δ := by
          apply NNReal.coe_injective
          rw [NNReal.coe_sub hle]
          dsimp [t₁, t₂]
          push_cast
          ring
        have hind12 : IndepFun (fun ω ↦ N j₁ t₂ ω - N j₁ t₁ ω)
            (fun ω ↦ N j₂ t₂ ω - N j₂ t₁ ω) P := by
          have hφ : Measurable (fun g : ℝ≥0 → ℕ ↦ g t₂ - g t₁) :=
            (measurable_pi_apply t₂).sub (measurable_pi_apply t₁)
          exact (h.iIndepFun_counting.indepFun hj).comp hφ hφ
        have hinter_eq :
            {ω | 1 ≤ N j₁ t₂ ω - N j₁ t₁ ω ∧ 1 ≤ N j₂ t₂ ω - N j₂ t₁ ω} =
              (fun ω ↦ N j₁ t₂ ω - N j₁ t₁ ω) ⁻¹' {n : ℕ | 1 ≤ n} ∩
                (fun ω ↦ N j₂ t₂ ω - N j₂ t₁ ω) ⁻¹' {n : ℕ | 1 ≤ n} := rfl
        rw [hinter_eq, measureReal_def,
          hind12.measure_inter_preimage_eq_mul _ _ MeasurableSet.of_discrete
            MeasurableSet.of_discrete,
          ENNReal.toReal_mul]
        have hprob_bd (j : ι) :
            (P ((fun ω ↦ N j t₂ ω - N j t₁ ω) ⁻¹' {n : ℕ | 1 ≤ n})).toReal ≤
              (r j : ℝ) * (δ : ℝ) := by
          have hlaw := (h.countingProcess j).hasLaw_sub hle
          rw [hdiff] at hlaw
          have hm_sub : Measurable (fun ω ↦ N j t₂ ω - N j t₁ ω) :=
            ((h.countingProcess j).measurable_eval t₂).sub
              ((h.countingProcess j).measurable_eval t₁)
          rw [← Measure.map_apply hm_sub MeasurableSet.of_discrete, hlaw.map_eq,
            ← measureReal_def]
          simpa only [NNReal.coe_mul] using real_poissonMeasure_Ici_one_le (r j * δ)
        exact mul_le_mul (hprob_bd j₁) (hprob_bd j₂) ENNReal.toReal_nonneg (by positivity)
      have hsmall : (m : ℝ) * (((r j₁ : ℝ) * (δ : ℝ)) * ((r j₂ : ℝ) * (δ : ℝ))) ≤ ε := by
        have hmpos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        have hrew : (m : ℝ) * (((r j₁ : ℝ) * (δ : ℝ)) * ((r j₂ : ℝ) * (δ : ℝ))) =
            (r j₁ : ℝ) * (r j₂ : ℝ) * (T : ℝ) ^ 2 / (m : ℝ) := by
          simp only [δ, NNReal.coe_div, NNReal.coe_natCast]
          field_simp
        rw [hrew, div_le_iff₀ hmpos']
        have hm_mul := (div_lt_iff₀ hε).mp hm
        linarith
      calc P.real Bad ≤ (∑ i : Fin m, P.real
          {ω | 1 ≤ N j₁ ((((i : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω - N j₁ (((i : ℕ) : ℝ≥0) * δ) ω ∧
               1 ≤ N j₂ ((((i : ℕ) + 1 : ℕ) : ℝ≥0) * δ) ω - N j₂ (((i : ℕ) : ℝ≥0) * δ) ω}) :=
          hsub_u.trans hunion
        _ ≤ ∑ _i : Fin m, ((r j₁ : ℝ) * (δ : ℝ)) * ((r j₂ : ℝ) * (δ : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (m : ℝ) * (((r j₁ : ℝ) * (δ : ℝ)) * ((r j₂ : ℝ) * (δ : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ε := hsmall
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_)
      ((measureReal_eq_zero_iff (measure_ne_top P Bad)).mp hPBad0)
    push Not at hω
    obtain ⟨k₁, hk1T, k₂, hk2T, heq⟩ := hω
    exact ⟨k₁, hk1T, k₂, hk2T, heq⟩
  have hpair_all : ∀ᵐ ω ∂P, ∀ j₁ j₂ : ι, j₁ ≠ j₂ → ∀ T : ℕ,
      ∀ k₁ < N j₁ (T : ℝ≥0) ω, ∀ k₂ < N j₂ (T : ℝ≥0) ω,
        poissonCountingJumpTime (N j₁) k₁ ω ≠ poissonCountingJumpTime (N j₂) k₂ ω :=
    ae_all_iff.mpr fun j₁ ↦ ae_all_iff.mpr fun j₂ ↦ by
      by_cases hij : j₁ = j₂
      · exact ae_of_all _ fun _ h _ _ _ _ _ ↦ absurd hij h
      · filter_upwards [ae_all_iff.mpr (hpair j₁ j₂ hij)] with ω hω _ T k₁ hk₁ k₂ hk₂
        exact hω T k₁ hk₁ k₂ hk₂
  filter_upwards [hpair_all] with ω hω j₁ j₂ hij t k₁ hk₁ k₂ hk₂
  obtain ⟨T, hT'⟩ := exists_nat_ge (t : ℝ)
  have htT : t ≤ (T : ℝ≥0) := NNReal.coe_le_coe.mp (by simpa using hT')
  exact hω j₁ j₂ hij T k₁ (lt_of_lt_of_le hk₁ ((h.countingProcess j₁).monotone_path ω htT))
    k₂ (lt_of_lt_of_le hk₂ ((h.countingProcess j₂).monotone_path ω htT))

/-- The canonical product probability measure realizing a finite family of independent compound
Poisson processes with jump distributions `(μ j)_{j ∈ ι}` on
`(ι → ℕ → ℝ≥0) × (ι × ℕ → E)`. -/
def canonicalCompoundPoissonMeasure {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (μ : ι → Measure E) : Measure ((ι → ℕ → ℝ≥0) × (ι × ℕ → E)) :=
  (Measure.pi fun _ : ι ↦ unitExpSeqLaw).prod (Measure.infinitePi fun p : ι × ℕ ↦ μ p.1)

/-- Defining equation for `ProbabilityTheory.canonicalCompoundPoissonMeasure`. -/
theorem canonicalCompoundPoissonMeasure_def {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (μ : ι → Measure E) :
    canonicalCompoundPoissonMeasure μ =
      (Measure.pi fun _ : ι ↦ unitExpSeqLaw).prod
        (Measure.infinitePi fun p : ι × ℕ ↦ μ p.1) := rfl

/-- `canonicalCompoundPoissonMeasure μ` is a probability measure whenever each `μ j` is a
probability measure. -/
instance isProbabilityMeasure_canonicalCompoundPoissonMeasure {ι E : Type*} [Fintype ι]
    [MeasurableSpace E] (μ : ι → Measure E) [∀ j, IsProbabilityMeasure (μ j)] :
    IsProbabilityMeasure (canonicalCompoundPoissonMeasure μ) := by
  rw [canonicalCompoundPoissonMeasure_def]
  infer_instance

/-- Coordinate counting process on the canonical product space
`(ι → ℕ → ℝ≥0) × (ι × ℕ → E)`. -/
def canonicalCounting {ι E : Type*} (r : ι → ℝ≥0) (j : ι) (t : ℝ≥0)
    (ω : (ι → ℕ → ℝ≥0) × (ι × ℕ → E)) : ℕ :=
  poissonCountingProcess (r j) t (ω.1 j)

/-- Coordinate jump sequence on the canonical product space `(ι → ℕ → ℝ≥0) × (ι × ℕ → E)`. -/
def canonicalJumps {ι E : Type*} (j : ι) (k : ℕ)
    (ω : (ι → ℕ → ℝ≥0) × (ι × ℕ → E)) : E :=
  ω.2 (j, k)

/-- Evaluation formula for `ProbabilityTheory.canonicalCounting`. -/
@[simp, grind =]
theorem canonicalCounting_apply {ι E : Type*} (r : ι → ℝ≥0) (j : ι) (t : ℝ≥0)
    (ω : (ι → ℕ → ℝ≥0) × (ι × ℕ → E)) :
    canonicalCounting r j t ω = poissonCountingProcess (r j) t (ω.1 j) := rfl

/-- Evaluation formula for `ProbabilityTheory.canonicalJumps`. -/
@[simp, grind =]
theorem canonicalJumps_apply {ι E : Type*} (j : ι) (k : ℕ)
    (ω : (ι → ℕ → ℝ≥0) × (ι × ℕ → E)) :
    canonicalJumps j k ω = ω.2 (j, k) := rfl

/-- The canonical product realization `(canonicalCounting r, canonicalJumps)` on
`canonicalCompoundPoissonMeasure μ` satisfies `IsIndepCompoundPoissonFamily`. -/
theorem isIndepCompoundPoissonFamily_canonical {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (r : ι → ℝ≥0) (μ : ι → Measure E) [∀ j, IsProbabilityMeasure (μ j)] :
    IsIndepCompoundPoissonFamily (canonicalCounting r) (canonicalJumps (E := E)) r μ
      (canonicalCompoundPoissonMeasure μ) := by
  let P₁ : Measure (ι → ℕ → ℝ≥0) := Measure.pi fun _ : ι ↦ unitExpSeqLaw
  let P₂ : Measure (ι × ℕ → E) := Measure.infinitePi fun p : ι × ℕ ↦ μ p.1
  let P := canonicalCompoundPoissonMeasure μ
  have hcoord (j : ι) :
      MeasurePreserving (fun ω : (ι → ℕ → ℝ≥0) × (ι × ℕ → E) ↦ ω.1 j) P unitExpSeqLaw :=
    (MeasureTheory.measurePreserving_eval (fun _ : ι ↦ unitExpSeqLaw) j).comp
      MeasureTheory.measurePreserving_fst
  have hcnt (j : ι) : IsPoissonCountingProcess (canonicalCounting r j) (r j) P := by
    have h0 := isPoissonCountingProcess_poissonCountingProcess (r j)
    refine ⟨fun ω ↦ h0.zero_apply (ω.1 j), fun ω ↦ h0.monotone_path (ω.1 j),
      fun ω ↦ h0.rightContinuous_path (ω.1 j), fun t ↦ ?_, fun t ↦ ?_, fun {s t} hst ↦ ?_,
      fun {s t} hst ↦ ?_⟩
    · exact (h0.measurable_eval t).comp (hcoord j).measurable
    · exact (h0.hasLaw_eval t).comp ⟨(hcoord j).measurable.aemeasurable, (hcoord j).map_eq⟩
    · exact (h0.hasLaw_sub hst).comp ⟨(hcoord j).measurable.aemeasurable, (hcoord j).map_eq⟩
    · have hind := h0.indepFun_sub_history hst
      have hmap : P.map (fun ω ↦ ω.1 j) = unitExpSeqLaw := (hcoord j).map_eq
      rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
      intro A B hA hB
      let f₁ : (ℕ → ℝ≥0) → ℕ := fun w ↦ poissonCountingProcess (r j) t w -
        poissonCountingProcess (r j) s w
      let f₂ : (ℕ → ℝ≥0) → (Set.Iic s → ℕ) := fun w u ↦ poissonCountingProcess (r j) u.1 w
      have hf₁ : Measurable f₁ := (h0.measurable_eval t).sub (h0.measurable_eval s)
      have hf₂ : Measurable f₂ := measurable_pi_iff.mpr fun u ↦ h0.measurable_eval u.1
      simp only [canonicalCounting_apply]
      change P ((fun ω ↦ ω.1 j) ⁻¹' (f₁ ⁻¹' A ∩ f₂ ⁻¹' B)) =
        P ((fun ω ↦ ω.1 j) ⁻¹' (f₁ ⁻¹' A)) * P ((fun ω ↦ ω.1 j) ⁻¹' (f₂ ⁻¹' B))
      rw [← Measure.map_apply (hcoord j).measurable ((hf₁ hA).inter (hf₂ hB)),
        ← Measure.map_apply (hcoord j).measurable (hf₁ hA),
        ← Measure.map_apply (hcoord j).measurable (hf₂ hB), hmap]
      exact hind A B hA hB
  have hlaw (j : ι) (k : ℕ) : HasLaw (canonicalJumps (E := E) j k) (μ j) P := by
    have hev : MeasurePreserving (fun y : ι × ℕ → E ↦ y (j, k)) P₂ (μ j) :=
      measurePreserving_eval_infinitePi (fun p : ι × ℕ ↦ μ p.1) (j, k)
    exact (hev.comp MeasureTheory.measurePreserving_snd).hasLaw
  have hcj : IndepFun (fun ω j t ↦ canonicalCounting r j t ω)
      (fun ω j k ↦ canonicalJumps (E := E) j k ω) P := by
    have hprod : IndepFun (fun ω : (ι → ℕ → ℝ≥0) × (ι × ℕ → E) ↦ ω.1)
        (fun ω ↦ ω.2) P :=
      indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    have hφ : Measurable
        (fun (x : ι → ℕ → ℝ≥0) j (t : ℝ≥0) ↦ poissonCountingProcess (r j) t (x j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun t ↦
        (measurable_poissonCountingProcess (r j) t).comp (measurable_pi_apply j)
    have hψ : Measurable (fun (y : ι × ℕ → E) j (k : ℕ) ↦ y (j, k)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (j, k)
    exact hprod.comp hφ hψ
  have hi_cnt : iIndepFun (fun j ω t ↦ canonicalCounting r j t ω) P := by
    have hi_fst : iIndepFun (fun j (ω : (ι → ℕ → ℝ≥0) × (ι × ℕ → E)) ↦ ω.1 j) P := by
      rw [iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hcoord j).measurable.aemeasurable]
      have h_fst_map : P.map Prod.fst = P₁ := by
        dsimp only [P, canonicalCompoundPoissonMeasure, P₁, P₂]
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      change P.map (Prod.fst : (ι → ℕ → ℝ≥0) × (ι × ℕ → E) → (ι → ℕ → ℝ≥0)) =
        Measure.pi fun i ↦ P.map (fun ω ↦ ω.1 i)
      rw [h_fst_map]
      have hcoord_map : (fun i ↦ P.map fun ω : (ι → ℕ → ℝ≥0) × (ι × ℕ → E) ↦ ω.1 i) =
          fun _ ↦ unitExpSeqLaw := funext fun i ↦ (hcoord i).map_eq
      rw [hcoord_map]
    exact hi_fst.comp (fun j w t ↦ poissonCountingProcess (r j) t w)
      fun j ↦ measurable_pi_iff.mpr fun t ↦ measurable_poissonCountingProcess (r j) t
  have hi_jmp : iIndepFun (fun (p : ι × ℕ) ω ↦ canonicalJumps (E := E) p.1 p.2 ω) P := by
    have hi_pi : iIndepFun (fun (p : ι × ℕ) (y : ι × ℕ → E) ↦ y p) P₂ :=
      iIndepFun_eval_infinitePi fun p : ι × ℕ ↦ μ p.1
    have hsnd : MeasurePreserving Prod.snd P P₂ := MeasureTheory.measurePreserving_snd
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi_pi ⊢
    intro S sets hS
    simp only [canonicalJumps_apply]
    have hpre : (⋂ p ∈ S, (fun ω : (ι → ℕ → ℝ≥0) × (ι × ℕ → E) ↦ ω.2 p) ⁻¹' sets p) =
        Prod.snd ⁻¹' (⋂ p ∈ S, (fun y : ι × ℕ → E ↦ y p) ⁻¹' sets p) := by
      ext ω; simp
    have hm1 : MeasurableSet (⋂ p ∈ S, (fun y : ι × ℕ → E ↦ y p) ⁻¹' sets p) :=
      MeasurableSet.biInter S.countable_toSet fun p hp ↦ (measurable_pi_apply p) (hS p hp)
    rw [hpre, ← Measure.map_apply measurable_snd hm1, hsnd.map_eq, hi_pi S hS]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [show (fun ω : (ι → ℕ → ℝ≥0) × (ι × ℕ → E) ↦ ω.2 p) ⁻¹' sets p =
      Prod.snd ⁻¹' ((fun y : ι × ℕ → E ↦ y p) ⁻¹' sets p) from rfl,
      ← Measure.map_apply measurable_snd ((measurable_pi_apply p) (hS p hp)), hsnd.map_eq]
  exact ⟨hcnt, hlaw, hcj, hi_cnt, hi_jmp⟩

end IndependentFamily

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete positive witness: a 2-dimensional independent compound Poisson family with unit jump
rates and deterministic Dirac jump laws $\delta_1$ and $\delta_{-1}$ exists on
`canonicalCompoundPoissonMeasure`. -/
theorem exists_isIndepCompoundPoissonFamily_fin_two :
    IsIndepCompoundPoissonFamily
      (canonicalCounting (E := ℝ) (fun _ : Fin 2 ↦ (1 : ℝ≥0)))
      (canonicalJumps (ι := Fin 2) (E := ℝ))
      (fun _ : Fin 2 ↦ (1 : ℝ≥0))
      (![Measure.dirac (1 : ℝ), Measure.dirac (-1)])
      (canonicalCompoundPoissonMeasure (![Measure.dirac (1 : ℝ), Measure.dirac (-1)])) := by
  let μ : Fin 2 → Measure ℝ := ![Measure.dirac (1 : ℝ), Measure.dirac (-1)]
  have : ∀ j : Fin 2, IsProbabilityMeasure (μ j) := fun j ↦ match j with
    | ⟨0, _⟩ => inferInstanceAs (IsProbabilityMeasure (Measure.dirac (1 : ℝ)))
    | ⟨1, _⟩ => inferInstanceAs (IsProbabilityMeasure (Measure.dirac (-1 : ℝ)))
  exact isIndepCompoundPoissonFamily_canonical (fun _ : Fin 2 ↦ (1 : ℝ≥0)) μ

/-- Concrete negative witness: the constant process `N _ _ := 1` fails to be a
`IsPoissonCountingProcess` because it violates initial vanishing `N 0 = 0`. -/
theorem not_isPoissonCountingProcess_const_one {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    (r : ℝ≥0) (P : Measure Ω) :
    ¬ IsPoissonCountingProcess (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℕ)) r P := by
  intro h
  have := h.zero_apply (Classical.arbitrary Ω)
  omega

end Witnesses

end ProbabilityTheory
