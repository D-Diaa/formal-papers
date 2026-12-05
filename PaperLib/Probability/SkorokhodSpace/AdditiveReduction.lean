module

public import PaperLib.Probability.SkorokhodSpace.Convergence

/-!
# Additive Reduction, Truncation Convergence, and Step Paths on $D([0, \infty), E)$

Develops reusable additive-perturbation and truncation tools for convergence in distribution on the
half-line Skorokhod space `ProbabilityTheory.SkorokhodSpace` ($D([0, \infty), E)$), together with
metric diagonal subsequence extraction and canonical càdlàg step-path constructors.

## Main declarations

- **Diagonal extraction**: `Metric.exists_monotone_tendsto_atTop_tendsto_diag`,
  `Metric.exists_monotone_tendsto_atTop_tendsto_diag_witness`.
- **Supremum-norm & additive / truncation reduction**: `SkorokhodSpace.lt_supNormAt_iff`,
  `SkorokhodSpace.le_supNormAt_of_exists`, `SkorokhodSpace.supNormAt_add_le`,
  `SkorokhodSpace.supNormAt_neg`, `SkorokhodSpace.supNormAt_sub_le`,
  `SkorokhodSpace.supNormAt_smul`, `tendstoInDistribution_skorokhod_of_dist_truncation`,
  `tendstoInDistribution_skorokhod_of_truncation`,
  `tendstoInDistribution_skorokhod_of_truncation_supNormAt`,
  `tendstoInDistribution_add_of_tendsto_sup_norm_gt`,
  `tendstoInDistribution_add_of_tendsto_sup_norm_ge`,
  `tendstoInDistribution_add_of_tendsto_supNormAt_gt`,
  `tendstoInDistribution_add_of_tendsto_supNormAt_ge`,
  `tendstoInDistribution_add_of_tendsto_measureReal_supNormAt_gt`,
  `tendstoInDistribution_add_of_tendsto_measureReal_supNormAt_ge`,
  `tendstoInDistribution_sub_of_tendsto_sup_norm_gt`,
  `tendstoInDistribution_add_of_tendsto_sup_norm_gt_witness`,
  `not_tendstoInDistribution_add_of_pointwise_tendsto_zero`.
- **Step paths & real measurability**: `isCadlag_comp_nat_timeChange`, `timeChangeStepPath`,
  `continuous_timeChangeStepPath`, `measurable_timeChangeStepPath`,
  `aemeasurable_timeChangeStepPath`, `natStepPath`, `natStepPath_add`, `natStepPath_sub`,
  `natStepPath_smul`, `continuous_natStepPath`, `measurable_natStepPath`,
  `measurable_natStepPath_eval`, `aemeasurable_natStepPath`, `supNormAt_natStepPath_eq`,
  `supNormAt_natStepPath_le`, `lt_supNormAt_natStepPath_iff`, `measurable_of_eval_real`,
  `measurable_add_real`, `aemeasurable_add_real`.
-/
@[expose] public section
open Filter Set MeasureTheory TopologicalSpace
open scoped NNReal ENNReal Topology

/-! ### 1. Metric Diagonal Subsequence Extraction -/
namespace Metric

/-- Given a double sequence $a_{m, n}$ in a pseudometric space such that $a_{m, n} \to a^\infty_m$
as $n \to \infty$ for each $m$ and $a^\infty_m \to l$ as $m \to \infty$, there exists a monotone
divergent index schedule $b : \mathbb{N} \to \mathbb{N}$ such that $a_{b(n), n} \to l$. -/
theorem exists_monotone_tendsto_atTop_tendsto_diag {E : Type*} [PseudoMetricSpace E]
    {a : ℕ → ℕ → E} {aInf : ℕ → E} {l : E}
    (hrow : ∀ m, Tendsto (fun n ↦ a m n) atTop (𝓝 (aInf m))) (hcol : Tendsto aInf atTop (𝓝 l)) :
    ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
      Tendsto (fun n ↦ a (b n) n) atTop (𝓝 l) := by
  choose M hM using fun k : ℕ ↦ Metric.tendsto_atTop.mp hcol ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  let m : ℕ → ℕ := Nat.rec (M 0) fun k prev ↦ max (prev + 1) (M (k + 1))
  have hm_s : StrictMono m := strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left _ _)
  have hm_ge : ∀ k, M k ≤ m k := fun k ↦ by cases k <;> [exact le_rfl; exact le_max_right _ _]
  choose N hN using fun k : ℕ ↦
    Metric.tendsto_atTop.mp (hrow (m k)) ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  let n : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hn_s : StrictMono n := strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left _ _)
  have hn_ge : ∀ k, N k ≤ n k := fun k ↦ by cases k <;> [exact le_rfl; exact le_max_right _ _]
  have hex : ∀ i, {k : ℕ | i < n k}.Nonempty := fun i ↦ ⟨i + 1, hn_s.id_le (i + 1)⟩
  let K : ℕ → ℕ := fun i ↦ sInf {k : ℕ | i < n k}
  have hK_spec : ∀ i, i < n (K i) := fun i ↦ Nat.sInf_mem (hex i)
  let idx : ℕ → ℕ := fun i ↦ K i - 1
  have hidx_mono : Monotone idx := fun i j hij ↦
    Nat.sub_le_sub_right (Nat.sInf_le (lt_of_le_of_lt hij (hK_spec j))) 1
  have hidx_ge : ∀ {k i : ℕ}, n k ≤ i → k ≤ idx i := fun {k i} hki ↦ Nat.le_sub_one_of_lt <| by
    by_contra! hle; exact not_lt_of_ge ((hn_s.monotone hle).trans hki) (hK_spec i)
  have hidx_le : ∀ {i : ℕ}, n 0 ≤ i → n (idx i) ≤ i := fun {i} hi0 ↦ by
    have hpos : 0 < K i := Nat.pos_of_ne_zero fun h0 ↦ not_lt_of_ge hi0 (h0 ▸ hK_spec i)
    by_contra! hlt; exact absurd (Nat.sInf_le hlt) (not_le_of_gt (Nat.sub_lt hpos Nat.zero_lt_one))
  refine ⟨fun i ↦ m (idx i), hm_s.monotone.comp hidx_mono, tendsto_atTop_atTop.mpr
    fun B ↦ ⟨n B, fun i hi ↦ (hm_s.id_le _).trans (hm_s.monotone (hidx_ge hi))⟩, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n r, fun i hi ↦ ?_⟩
  have hpow : (1 / 2 : ℝ) ^ (idx i + 1) ≤ (1 / 2 : ℝ) ^ (r + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ (hidx_ge hi))
  have hhalf : (1 / 2 : ℝ) ^ (r + 1) + (1 / 2 : ℝ) ^ (r + 1) = (1 / 2 : ℝ) ^ r := by ring
  exact (dist_triangle _ (aInf (m (idx i))) _).trans_lt (lt_trans (add_lt_add
    ((hN (idx i) i ((hn_ge (idx i)).trans
      (hidx_le ((hn_s.monotone (Nat.zero_le r)).trans hi)))).trans_le hpow)
    ((hM (idx i) (m (idx i)) (hm_ge (idx i))).trans_le hpow)) (hhalf ▸ hr))

/-- Concrete witness and sharpness check on $\mathbb{R}$ for
`Metric.exists_monotone_tendsto_atTop_tendsto_diag`. -/
theorem exists_monotone_tendsto_atTop_tendsto_diag_witness :
    let a : ℕ → ℕ → ℝ := fun m n ↦ 1 / ((m : ℝ) + 1) + ((m : ℝ) + 1) / ((n : ℝ) + 1)
    (∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
      Tendsto (fun n ↦ a (b n) n) atTop (𝓝 0)) ∧ Tendsto (fun n ↦ a n n) atTop (𝓝 1) := by
  intro a
  refine ⟨exists_monotone_tendsto_atTop_tendsto_diag (fun m ↦ by
    have h0 : Tendsto (fun n : ℕ ↦ ((m : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simp_rw [div_eq_mul_inv]
      simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [a] using tendsto_const_nhds.add h0) tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  have heq : (fun n : ℕ ↦ a n n) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) + 1 := by
    ext n; dsimp only [a]; rw [div_self (by positivity)]
  rw [heq]; simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add tendsto_const_nhds

end Metric

/-! ### 2. Supremum-Norm API and Step-Path Constructors on $D([0, \infty), E)$ -/

namespace ProbabilityTheory.SkorokhodSpace

section SupNormAPI
variable {E : Type*} [SeminormedAddCommGroup E]

/-- Strict-inequality characterization of `supNormAt T x`. -/
lemma lt_supNormAt_iff {T : ℝ≥0} {x : SkorokhodSpace E} {ε : ℝ} :
    ε < supNormAt T x ↔ ∃ t ≤ T, ε < ‖x t‖ :=
  ⟨fun h ↦ by by_contra! hle; exact not_lt_of_ge (supNormAt_le hle) h,
    fun ⟨_, ht, hxt⟩ ↦ hxt.trans_le (norm_le_supNormAt ht x)⟩

/-- Lower-bound witness criterion for `supNormAt T x`. -/
lemma le_supNormAt_of_exists {T : ℝ≥0} {x : SkorokhodSpace E} {ε : ℝ}
    (h : ∃ t ≤ T, ε ≤ ‖x t‖) : ε ≤ supNormAt T x :=
  let ⟨_, ht, hxt⟩ := h; hxt.trans (norm_le_supNormAt ht x)

/-- Subadditivity of `supNormAt T` under pointwise addition of paths. -/
lemma supNormAt_add_le (T : ℝ≥0) (x y : SkorokhodSpace E) :
    supNormAt T (x + y) ≤ supNormAt T x + supNormAt T y :=
  supNormAt_le fun t ht ↦ (norm_add_le (x t) (y t)).trans
    (add_le_add (norm_le_supNormAt ht x) (norm_le_supNormAt ht y))

@[simp] lemma supNormAt_neg (T : ℝ≥0) (x : SkorokhodSpace E) :
    supNormAt T (-x) = supNormAt T x := by simp [supNormAt_def]

/-- Triangle inequality for `supNormAt T` under pointwise subtraction. -/
lemma supNormAt_sub_le (T : ℝ≥0) (x y : SkorokhodSpace E) :
    supNormAt T (x - y) ≤ supNormAt T x + supNormAt T y := by
  rw [sub_eq_add_neg]; exact (supNormAt_add_le T x (-y)).trans_eq (by rw [supNormAt_neg])

/-- Homogeneity of `supNormAt T` under scalar multiplication. -/
lemma supNormAt_smul {R : Type*} [NormedField R] [NormedSpace R E]
    (T : ℝ≥0) (c : R) (x : SkorokhodSpace E) : supNormAt T (c • x) = ‖c‖ * supNormAt T x := by
  refine le_antisymm (supNormAt_le fun t ht ↦ ?_) ?_
  · rw [smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_le_supNormAt ht x) (norm_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [← le_div_iff₀' (norm_pos_iff.mpr hc)]; refine supNormAt_le fun t ht ↦ ?_
      rw [le_div_iff₀' (norm_pos_iff.mpr hc), ← norm_smul, ← smul_apply]
      exact norm_le_supNormAt ht (c • x)
end SupNormAPI

section StepPaths

section TopologicalStep

variable {E : Type*} [TopologicalSpace E]

/-- Composing a sequence $x : \mathbb{N} \to E$ with a monotone right-continuous clock
$\tau : \mathbb{R}_{\ge 0} \to \mathbb{N}$ yields a càdlàg path on $\mathbb{R}_{\ge 0}$. -/
theorem isCadlag_comp_nat_timeChange (x : ℕ → E) (τ : ℝ≥0 → ℕ) (hτ_mono : Monotone τ)
    (hτ_rc : ∀ t : ℝ≥0, ∀ᶠ s in 𝓝[>] t, τ s = τ t) : IsCadlag (fun t : ℝ≥0 ↦ x (τ t)) where
  isRightContinuous t := tendsto_const_nhds.congr' <| by
    filter_upwards [hτ_rc t] with s hs; rw [hs]
  tendsto_nhdsLT t := by
    classical
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · exact ⟨x (τ 0), by
        rw [show Iio (0 : ℝ≥0) = ∅ by ext; simp, nhdsWithin_empty]; exact tendsto_bot⟩
    · let S : Finset ℕ := (Finset.range (τ t + 1)).filter fun k ↦ ∃ s < t, τ s = k
      have h0S : τ 0 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hτ_mono (zero_le : (0 : ℝ≥0) ≤ t))), 0, ht, rfl⟩
      let k₀ : ℕ := S.max' ⟨τ 0, h0S⟩
      obtain ⟨s₀, hs₀_lt, hs₀_eq⟩ := (Finset.mem_filter.mp (S.max'_mem ⟨τ 0, h0S⟩)).2
      refine ⟨x k₀, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hs₀_lt] with s hs
      exact congrArg x (le_antisymm (hs₀_eq.symm.trans_le (hτ_mono hs.1.le))
        (Finset.le_max' S (τ s) <| Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hτ_mono hs.2.le)), s, hs.2, rfl⟩))

/-- Time-changed càdlàg step path $t \mapsto x(\tau(n t))$ in `SkorokhodSpace E` for a
monotone right-continuous clock $\tau : \mathbb{R}_{\ge 0} \to \mathbb{N}$ and scale `n`. -/
noncomputable def timeChangeStepPath (τ : ℝ≥0 → ℕ) (hτ_mono : Monotone τ)
    (hτ_rc : ∀ t : ℝ≥0, ∀ᶠ s in 𝓝[>] t, τ s = τ t) (n : ℕ) (x : ℕ → E) : SkorokhodSpace E :=
  ⟨fun t ↦ x (τ ((n : ℝ≥0) * t)), isCadlag_comp_nat_timeChange x (fun t ↦ τ ((n : ℝ≥0) * t))
    (fun _ _ h ↦ hτ_mono (mul_le_mul_of_nonneg_left h zero_le)) fun t ↦ by
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
      · simp
      · exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_const.mul continuous_id).continuousAt.continuousWithinAt
          (eventually_nhdsWithin_of_forall fun _ hs ↦
            mul_lt_mul_of_pos_left hs (by exact_mod_cast hn : (0 : ℝ≥0) < (n : ℝ≥0)))).eventually
            (hτ_rc ((n : ℝ≥0) * t))⟩

lemma timeChangeStepPath_def (τ : ℝ≥0 → ℕ) (hτ_mono : Monotone τ)
    (hτ_rc : ∀ t : ℝ≥0, ∀ᶠ s in 𝓝[>] t, τ s = τ t) (n : ℕ) (x : ℕ → E) :
    timeChangeStepPath τ hτ_mono hτ_rc n x =
      ⟨fun t ↦ x (τ ((n : ℝ≥0) * t)), (timeChangeStepPath τ hτ_mono hτ_rc n x).isCadlag⟩ := rfl

@[simp, grind =] lemma timeChangeStepPath_apply (τ : ℝ≥0 → ℕ) (hτ_mono : Monotone τ)
    (hτ_rc : ∀ t : ℝ≥0, ∀ᶠ s in 𝓝[>] t, τ s = τ t) (n : ℕ) (x : ℕ → E) (t : ℝ≥0) :
    timeChangeStepPath τ hτ_mono hτ_rc n x t = x (τ ((n : ℝ≥0) * t)) := rfl

/-- Canonical càdlàg step path $t \mapsto x_{\lfloor n t \rfloor}$ in `SkorokhodSpace E`. -/
noncomputable def natStepPath (n : ℕ) (x : ℕ → E) : SkorokhodSpace E :=
  ⟨fun t ↦ x ⌊(n : ℝ) * (t : ℝ)⌋₊, isCadlag_floor_mul x (Nat.cast_nonneg n)⟩

lemma natStepPath_def (n : ℕ) (x : ℕ → E) :
    natStepPath n x = ⟨fun t ↦ x ⌊(n : ℝ) * (t : ℝ)⌋₊, isCadlag_floor_mul x (Nat.cast_nonneg n)⟩ :=
  rfl

@[simp, grind =] lemma natStepPath_apply (n : ℕ) (x : ℕ → E) (t : ℝ≥0) :
    natStepPath n x t = x ⌊(n : ℝ) * (t : ℝ)⌋₊ := rfl

lemma natStepPath_eq_timeChangeStepPath (n : ℕ) (hmono : Monotone (fun t : ℝ≥0 ↦ ⌊(t : ℝ)⌋₊))
    (hrc : ∀ t : ℝ≥0, ∀ᶠ (s : ℝ≥0) in 𝓝[>] t, ⌊(s : ℝ)⌋₊ = ⌊(t : ℝ)⌋₊) :
    (natStepPath n : (ℕ → E) → SkorokhodSpace E) =
      timeChangeStepPath (fun t : ℝ≥0 ↦ ⌊(t : ℝ)⌋₊) hmono hrc n := by ext x t; rfl
end TopologicalStep

section StepAlgebra
variable {E : Type*} [TopologicalSpace E]
@[simp] lemma natStepPath_zero [Zero E] (n : ℕ) : natStepPath n (0 : ℕ → E) = 0 := rfl

lemma natStepPath_add [Add E] [ContinuousAdd E] (n : ℕ) (x y : ℕ → E) :
    natStepPath n (x + y) = natStepPath n x + natStepPath n y := rfl

lemma natStepPath_neg [Neg E] [ContinuousNeg E] (n : ℕ) (x : ℕ → E) :
    natStepPath n (-x) = -natStepPath n x := rfl

lemma natStepPath_sub [Sub E] [ContinuousSub E] (n : ℕ) (x y : ℕ → E) :
    natStepPath n (x - y) = natStepPath n x - natStepPath n y := rfl

lemma natStepPath_smul {R : Type*} [SMul R E] [ContinuousConstSMul R E]
    (n : ℕ) (c : R) (x : ℕ → E) : natStepPath n (c • x) = c • natStepPath n x := rfl
end StepAlgebra

section StepContinuityAndMeasurability
variable {E : Type*} [PseudoMetricSpace E]

/-- `timeChangeStepPath τ hτ_mono hτ_rc n : (ℕ → E) → SkorokhodSpace E` is continuous. -/
@[continuity, fun_prop] theorem continuous_timeChangeStepPath (τ : ℝ≥0 → ℕ) (hτ_mono : Monotone τ)
    (hτ_rc : ∀ t : ℝ≥0, ∀ᶠ s in 𝓝[>] t, τ s = τ t) (n : ℕ) :
    Continuous (timeChangeStepPath τ hτ_mono hτ_rc n : (ℕ → E) → SkorokhodSpace E) := by
  rw [continuous_iff_continuousAt]; intro x; refine tendsto_of_uniformOn_Iic fun T ε hε ↦ ?_
  let M : ℕ := τ ((n : ℝ≥0) * T)
  have hmem : ∀ k ∈ Finset.range (M + 1), {y : ℕ → E | dist (y k) (x k) < ε} ∈ 𝓝 x :=
    fun k _ ↦ (continuous_apply k).continuousAt.tendsto (Metric.ball_mem_nhds (x k) hε)
  filter_upwards [(Filter.biInter_finset_mem (Finset.range (M + 1))).mpr hmem] with y hy t ht
  simp only [mem_iInter, mem_ofPred_eq] at hy
  exact hy (τ ((n : ℝ≥0) * t))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hτ_mono (mul_le_mul_of_nonneg_left ht zero_le))))

/-- `natStepPath n : (ℕ → E) → SkorokhodSpace E` is continuous. -/
@[continuity, fun_prop] theorem continuous_natStepPath (n : ℕ) :
    Continuous (natStepPath n : (ℕ → E) → SkorokhodSpace E) := by
  have hmono : Monotone (fun t : ℝ≥0 ↦ ⌊(t : ℝ)⌋₊) :=
    fun _ _ h ↦ Nat.floor_mono (NNReal.coe_le_coe.mpr h)
  have hrc : ∀ t : ℝ≥0, ∀ᶠ (s : ℝ≥0) in 𝓝[>] t, ⌊(s : ℝ)⌋₊ = ⌊(t : ℝ)⌋₊ := fun t ↦ by
    filter_upwards [Ioo_mem_nhdsGT (show t < (⌊(t : ℝ)⌋₊ : ℝ≥0) + 1 by
      exact_mod_cast Nat.lt_floor_add_one (t : ℝ))] with s hs
    exact (Nat.floor_eq_iff (NNReal.coe_nonneg s)).mpr
      ⟨(Nat.floor_le (NNReal.coe_nonneg t)).trans (NNReal.coe_le_coe.mpr hs.1.le),
        by exact_mod_cast hs.2⟩
  rw [natStepPath_eq_timeChangeStepPath n hmono hrc]
  exact continuous_timeChangeStepPath _ hmono hrc n

variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- Borel measurability of `timeChangeStepPath τ hτ_mono hτ_rc n`. -/
@[fun_prop] theorem measurable_timeChangeStepPath (τ : ℝ≥0 → ℕ) (hτ_mono : Monotone τ)
    (hτ_rc : ∀ t : ℝ≥0, ∀ᶠ s in 𝓝[>] t, τ s = τ t) (n : ℕ) :
    Measurable (timeChangeStepPath τ hτ_mono hτ_rc n : (ℕ → E) → SkorokhodSpace E) :=
  (continuous_timeChangeStepPath τ hτ_mono hτ_rc n).measurable

/-- Almost-everywhere measurability of `fun ω ↦ timeChangeStepPath τ hτ_mono hτ_rc n (X · ω)`. -/
theorem aemeasurable_timeChangeStepPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (τ : ℝ≥0 → ℕ) (hτ_mono : Monotone τ) (hτ_rc : ∀ t : ℝ≥0, ∀ᶠ s in 𝓝[>] t, τ s = τ t)
    {n : ℕ} {X : ℕ → Ω → E} (hX : ∀ k, AEMeasurable (X k) P) :
    AEMeasurable (fun ω ↦ timeChangeStepPath τ hτ_mono hτ_rc n (fun k ↦ X k ω)) P :=
  (measurable_timeChangeStepPath τ hτ_mono hτ_rc n).comp_aemeasurable (AEMeasurable.of_eval hX)

/-- Borel measurability of `natStepPath n : (ℕ → E) → SkorokhodSpace E`. -/
@[fun_prop] theorem measurable_natStepPath (n : ℕ) :
    Measurable (natStepPath n : (ℕ → E) → SkorokhodSpace E) :=
  (continuous_natStepPath n).measurable

/-- Borel measurability of `fun ω ↦ natStepPath n (fun k ↦ X k ω)`. -/
theorem measurable_natStepPath_eval {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {X : ℕ → Ω → E}
    (hX : ∀ k, Measurable (X k)) : Measurable (fun ω ↦ natStepPath n (fun k ↦ X k ω)) :=
  (measurable_natStepPath n).comp (Measurable.of_eval hX)

/-- Almost-everywhere measurability of `fun ω ↦ natStepPath n (fun k ↦ X k ω)`. -/
theorem aemeasurable_natStepPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : ℕ → Ω → E} (hX : ∀ k, AEMeasurable (X k) P) :
    AEMeasurable (fun ω ↦ natStepPath n (fun k ↦ X k ω)) P :=
  (measurable_natStepPath n).comp_aemeasurable (AEMeasurable.of_eval hX)
end StepContinuityAndMeasurability

section StepSupNorm
variable {E : Type*} [SeminormedAddCommGroup E]

/-- Exact finite-maximum formula for `supNormAt T (natStepPath n x)`. -/
theorem supNormAt_natStepPath_eq (n : ℕ) (x : ℕ → E) (T : ℝ≥0) :
    supNormAt T (natStepPath n x) = (Finset.range (⌊(n : ℝ) * (T : ℝ)⌋₊ + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (fun k ↦ ‖x k‖) := by
  refine le_antisymm (supNormAt_le fun t ht ↦ Finset.le_sup' (fun k ↦ ‖x k‖)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (Nat.cast_nonneg n))))))
    (Finset.sup'_le _ _ fun k hk ↦ ?_)
  have hk_le : k ≤ ⌊(n : ℝ) * (T : ℝ)⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, zero_mul, Nat.floor_zero, Nat.le_zero] at hk_le; subst hk_le
    simpa [natStepPath_apply] using norm_le_supNormAt (zero_le : (0 : ℝ≥0) ≤ T) (natStepPath 0 x)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let t : ℝ≥0 := Real.toNNReal ((k : ℝ) / (n : ℝ))
    have ht_coe : (t : ℝ) = (k : ℝ) / (n : ℝ) := Real.coe_toNNReal _ (by positivity)
    have ht_le : t ≤ T := by
      rw [← NNReal.coe_le_coe, ht_coe, div_le_iff₀ hn_pos]
      exact (Nat.cast_le.mpr hk_le).trans ((Nat.floor_le (by positivity)).trans_eq (mul_comm _ _))
    have hfloor : ⌊(n : ℝ) * (t : ℝ)⌋₊ = k := by
      rw [ht_coe, mul_div_cancel₀ _ hn_pos.ne', Nat.floor_natCast]
    simpa [natStepPath_apply, hfloor] using norm_le_supNormAt ht_le (natStepPath n x)

/-- Upper bound for `supNormAt T (natStepPath n x)` from bounds on indices `k ≤ ⌊n * T⌋₊`. -/
theorem supNormAt_natStepPath_le {n : ℕ} {x : ℕ → E} {T : ℝ≥0} {C : ℝ}
    (hC : ∀ k ≤ ⌊(n : ℝ) * (T : ℝ)⌋₊, ‖x k‖ ≤ C) : supNormAt T (natStepPath n x) ≤ C := by
  rw [supNormAt_natStepPath_eq]
  exact Finset.sup'_le _ _ fun k hk ↦ hC k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Strict-inequality characterization of `supNormAt T (natStepPath n x)`. -/
lemma lt_supNormAt_natStepPath_iff {n : ℕ} {x : ℕ → E} {T : ℝ≥0} {ε : ℝ} :
    ε < supNormAt T (natStepPath n x) ↔ ∃ k ≤ ⌊(n : ℝ) * (T : ℝ)⌋₊, ε < ‖x k‖ :=
  ⟨fun h ↦ by by_contra! hle; exact not_lt_of_ge (supNormAt_natStepPath_le hle) h,
    fun ⟨_, hk, hxk⟩ ↦ by
      rw [supNormAt_natStepPath_eq]
      exact hxk.trans_le (Finset.le_sup' (fun j ↦ ‖x j‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))⟩
end StepSupNorm

section RealMeasurability
/-- A map into `SkorokhodSpace ℝ` is Borel measurable iff coordinate evaluations are measurable. -/
theorem measurable_of_eval_real {Ω : Type*} [MeasurableSpace Ω] {f : Ω → SkorokhodSpace ℝ} :
    Measurable f ↔ ∀ t : ℝ≥0, Measurable (fun ω ↦ f ω t) := by
  refine ⟨fun hf t ↦ (measurable_eval t).comp hf, fun hf ↦ ?_⟩
  have h_eq : instMeasurableSpace = cylindricalMeasurableSpace :=
    instMeasurableSpace_eq_cylindricalMeasurableSpace
  rw [measurable_iff_comap_le, h_eq, cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_; rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (hf t)

/-- Pointwise addition on `SkorokhodSpace ℝ × SkorokhodSpace ℝ` is jointly Borel measurable. -/
theorem measurable_add_real :
    Measurable (fun p : SkorokhodSpace ℝ × SkorokhodSpace ℝ ↦ p.1 + p.2) :=
  measurable_of_eval_real.mpr fun t ↦
    ((measurable_eval t).comp measurable_fst).add ((measurable_eval t).comp measurable_snd)

/-- Pointwise subtraction on `SkorokhodSpace ℝ × SkorokhodSpace ℝ` is jointly Borel measurable. -/
theorem measurable_sub_real :
    Measurable (fun p : SkorokhodSpace ℝ × SkorokhodSpace ℝ ↦ p.1 - p.2) :=
  measurable_of_eval_real.mpr fun t ↦
    ((measurable_eval t).comp measurable_fst).sub ((measurable_eval t).comp measurable_snd)

/-- Almost-everywhere measurability of the sum of two `SkorokhodSpace ℝ`-valued random maps. -/
theorem aemeasurable_add_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → SkorokhodSpace ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    AEMeasurable (fun ω ↦ X ω + Y ω) P := measurable_add_real.comp_aemeasurable (hX.prodMk hY)

/-- Almost-everywhere measurability of the difference of two `SkorokhodSpace ℝ` random maps. -/
theorem aemeasurable_sub_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → SkorokhodSpace ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    AEMeasurable (fun ω ↦ X ω - Y ω) P := measurable_sub_real.comp_aemeasurable (hX.prodMk hY)
end RealMeasurability
end StepPaths
end ProbabilityTheory.SkorokhodSpace

/-! ### 3. Truncation Convergence and Additive Perturbation Reduction on $D([0, \infty), E)$ -/

namespace ProbabilityTheory
open SkorokhodSpace

section AdditiveReduction

private noncomputable def uniformThickening {E : Type*} [PseudoMetricSpace E]
    (F : Set (SkorokhodSpace E)) (k : ℕ) : Set (SkorokhodSpace E) :=
  closure {z : SkorokhodSpace E | ∃ y ∈ F, ∀ t ≤ (k : ℝ≥0), dist (y t) (z t) < 1 / ((k : ℝ) + 1)}

private lemma antitone_uniformThickening {E : Type*} [PseudoMetricSpace E]
    (F : Set (SkorokhodSpace E)) : Antitone (uniformThickening F) := fun _ _ hk ↦
  closure_mono fun _ ⟨y, hyF, hyz⟩ ↦ ⟨y, hyF, fun t ht ↦
    (hyz t (ht.trans (by exact_mod_cast hk))).trans_le
      (one_div_le_one_div_of_le (by positivity) (by gcongr))⟩

private lemma iInter_uniformThickening_eq {E : Type*} [PseudoMetricSpace E]
    {F : Set (SkorokhodSpace E)} (hF : IsClosed F) : (⋂ k : ℕ, uniformThickening F k) = F := by
  refine Subset.antisymm (fun z hz ↦ ?_) (subset_iInter fun k y hyF ↦ subset_closure
    ⟨y, hyF, fun _ _ ↦ by rw [dist_self]; exact one_div_pos.mpr (by positivity)⟩)
  rw [← hF.closure_eq, mem_closure_iff_nhds_basis (nhds_hasBasis z)]
  rintro ⟨T, ε⟩ hε
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge T; obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt (half_pos hε)
  let k : ℕ := max k₁ k₂
  have hTk : T ≤ (k : ℝ≥0) := hk₁.trans (Nat.cast_le.mpr (le_max_left k₁ k₂))
  have hkε : 1 / ((k : ℝ) + 1) < ε / 2 :=
    (one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_right k₁ k₂)).trans_lt hk₂
  have hzk : z ∈ uniformThickening F k := mem_iInter.mp hz k
  rw [uniformThickening, mem_closure_iff_nhds_basis (nhds_hasBasis z)] at hzk
  obtain ⟨w, ⟨y, hyF, hyw⟩, ⟨γ, hγ⟩⟩ := hzk ((k : ℝ≥0), 1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨y, hyF, ⟨γ, max_lt (((ciSup_le fun t ↦ abs_coe_sub_le_timeDistortion γ
    (t.2.trans hTk)).trans (le_max_left _ _)).trans_lt (hγ.trans (hkε.trans (half_lt_self hε))))
      ?_⟩⟩
  have hds : distSupAt z y γ T ≤ distSupAt z w γ (k : ℝ≥0) + 1 / ((k : ℝ) + 1) :=
    ciSup_le fun t ↦ (dist_triangle _ (w t.1) _).trans (add_le_add
      (dist_le_distSupAt z w γ (t.2.trans hTk))
      (by rw [dist_comm]; exact (hyw t.1 (t.2.trans hTk)).le))
  linarith [show distSupAt z w γ (k : ℝ≥0) < 1 / ((k : ℝ) + 1) from (le_max_right _ _).trans_lt hγ]

private lemma limsup_add_coe (f : ℕ → ℝ≥0∞) (c : ℝ≥0) :
    limsup (fun n ↦ f n + (c : ℝ≥0∞)) atTop = limsup f atTop + (c : ℝ≥0∞) :=
  (Monotone.map_limsup_of_continuousAt (F := atTop) (fun _ _ h ↦ add_le_add h le_rfl) f
    (continuous_id.add continuous_const).continuousAt).symm

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Truncation convergence criterion on `SkorokhodSpace E` for an arbitrary pseudometric space. -/
theorem tendstoInDistribution_skorokhod_of_dist_truncation {E : Type*} [PseudoMetricSpace E]
    {X : (n : ℕ) → Ω n → SkorokhodSpace E} {Y : ℕ → (n : ℕ) → Ω n → SkorokhodSpace E}
    {Lseq : ℕ → Ω' → SkorokhodSpace E} {L : Ω' → SkorokhodSpace E}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hY : ∀ m, TendstoInDistribution (Y m) atTop (Lseq m) P P')
    (hL : TendstoInDistribution Lseq atTop L (fun _ ↦ P') P')
    (htail : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ (η : ℝ≥0∞), 0 < η → ∃ m₀, ∀ m ≥ m₀,
      ∀ᶠ n in atTop, (P n) {ω | ∃ t ≤ T, ε < dist (X n ω t) (Y m n ω t)} < η) :
    TendstoInDistribution X atTop L P P' := by
  refine ⟨hX, hL.aemeasurable_limit, tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_⟩
  have hAk_closed : ∀ k, IsClosed (uniformThickening F k) := fun _ ↦ isClosed_closure
  have hAk_tendsto : Tendsto (fun k ↦ (P'.map L) (uniformThickening F k))
      atTop (𝓝 ((P'.map L) F)) := by
    simpa only [iInter_uniformThickening_eq hF, Function.comp_def] using
      tendsto_measure_iInter_atTop (fun k ↦ (hAk_closed k).measurableSet.nullMeasurableSet)
        (antitone_uniformThickening F) ⟨0, measure_ne_top (P'.map L) _⟩
  refine ge_of_tendsto hAk_tendsto (Eventually.of_forall fun k ↦
    ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_)
  obtain ⟨m₀, hm₀⟩ := htail (k : ℝ≥0) (1 / ((k : ℝ) + 2)) (by positivity) (δ : ℝ≥0∞)
    (ENNReal.coe_pos.mpr hδ)
  have h_ev_m : ∀ m ≥ m₀, limsup (fun n ↦ ((P n).map (X n)) F) atTop ≤
      (P'.map (Lseq m)) (uniformThickening F k) + (δ : ℝ≥0∞) := fun m hm ↦ by
    have h_ev_n : ∀ᶠ n in atTop, ((P n).map (X n)) F ≤
        ((P n).map (Y m n)) (uniformThickening F k) + (δ : ℝ≥0∞) := by
      filter_upwards [hm₀ m hm] with n hn
      rw [Measure.map_apply_of_aemeasurable (hX n) hF.measurableSet,
        Measure.map_apply_of_aemeasurable ((hY m).forall_aemeasurable n)
          (hAk_closed k).measurableSet]
      have hsub : X n ⁻¹' F ⊆ (Y m n) ⁻¹' uniformThickening F k ∪
          {ω | ∃ t ≤ (k : ℝ≥0), 1 / ((k : ℝ) + 2) < dist (X n ω t) (Y m n ω t)} := fun ω hω ↦ by
        by_cases hbad : ∃ t ≤ (k : ℝ≥0), 1 / ((k : ℝ) + 2) < dist (X n ω t) (Y m n ω t)
        · exact Or.inr hbad
        · push Not at hbad
          exact Or.inl (subset_closure ⟨X n ω, hω, fun t ht ↦ (hbad t ht).trans_lt
            (one_div_lt_one_div_of_lt (by positivity) (by linarith))⟩)
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by gcongr))
    exact (limsup_le_limsup h_ev_n).trans ((limsup_add_coe _ δ).trans_le (by
      gcongr; exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hY m).tendsto
        (hAk_closed k)))
  calc limsup (fun n ↦ ((P n).map (X n)) F) atTop
    _ = limsup (fun _ : ℕ ↦ limsup (fun n ↦ ((P n).map (X n)) F) atTop) atTop :=
      (limsup_const (f := atTop) _).symm
    _ ≤ limsup (fun m ↦ (P'.map (Lseq m)) (uniformThickening F k)) atTop + (δ : ℝ≥0∞) :=
      (limsup_le_limsup (eventually_atTop.mpr ⟨m₀, h_ev_m⟩)).trans_eq (limsup_add_coe _ δ)
    _ ≤ (P'.map L) (uniformThickening F k) + (δ : ℝ≥0∞) := by
      gcongr; exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hL.tendsto
        (hAk_closed k)

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Truncation convergence theorem on `SkorokhodSpace E` for a seminormed group `E`. -/
theorem tendstoInDistribution_skorokhod_of_truncation
    {X : (n : ℕ) → Ω n → SkorokhodSpace E} {Y : ℕ → (n : ℕ) → Ω n → SkorokhodSpace E}
    {Lseq : ℕ → Ω' → SkorokhodSpace E} {L : Ω' → SkorokhodSpace E}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hY : ∀ m, TendstoInDistribution (Y m) atTop (Lseq m) P P')
    (hL : TendstoInDistribution Lseq atTop L (fun _ ↦ P') P')
    (htail : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ (η : ℝ≥0∞), 0 < η → ∃ m₀, ∀ m ≥ m₀,
      ∀ᶠ n in atTop, (P n) {ω | ∃ t ≤ T, ε < ‖X n ω t - Y m n ω t‖} < η) :
    TendstoInDistribution X atTop L P P' :=
  tendstoInDistribution_skorokhod_of_dist_truncation hX hY hL fun T ε hε η hη ↦ by
    simpa only [dist_eq_norm] using htail T ε hε η hη

/-- `supNormAt` formulation of `tendstoInDistribution_skorokhod_of_truncation`. -/
theorem tendstoInDistribution_skorokhod_of_truncation_supNormAt
    {X : (n : ℕ) → Ω n → SkorokhodSpace E} {Y : ℕ → (n : ℕ) → Ω n → SkorokhodSpace E}
    {Lseq : ℕ → Ω' → SkorokhodSpace E} {L : Ω' → SkorokhodSpace E}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hY : ∀ m, TendstoInDistribution (Y m) atTop (Lseq m) P P')
    (hL : TendstoInDistribution Lseq atTop L (fun _ ↦ P') P')
    (htail : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ (η : ℝ≥0∞), 0 < η → ∃ m₀, ∀ m ≥ m₀,
      ∀ᶠ n in atTop, (P n) {ω | ε < supNormAt T (X n ω - Y m n ω)} < η) :
    TendstoInDistribution X atTop L P P' :=
  tendstoInDistribution_skorokhod_of_truncation hX hY hL fun T ε hε η hη ↦ by
    simpa only [lt_supNormAt_iff, SkorokhodSpace.sub_apply] using htail T ε hε η hη

variable {Y Z : (n : ℕ) → Ω n → SkorokhodSpace E} {L : Ω' → SkorokhodSpace E}

/-- Additive Skorokhod $J_1$ perturbation lemma on $D([0, \infty), E)$ (Jacod–Shiryaev). -/
theorem tendstoInDistribution_add_of_tendsto_sup_norm_gt
    (hYZ : ∀ n, AEMeasurable (fun ω ↦ Y n ω + Z n ω) (P n))
    (hY : TendstoInDistribution Y atTop L P P') (hZ : ∀ (N : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n) {ω | ∃ s ≤ N, ε < ‖Z n ω s‖}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ Y n ω + Z n ω) atTop L P P' :=
  tendstoInDistribution_skorokhod_of_truncation (Y := fun _ ↦ Y) (Lseq := fun _ ↦ L)
    hYZ (fun _ ↦ hY) (tendstoInDistribution_const hY.aemeasurable_limit) fun T ε hε _ hη ↦
      ⟨0, fun _ _ ↦ by
        simpa only [SkorokhodSpace.add_apply, add_sub_cancel_left] using
          (hZ T ε hε).eventually (Iio_mem_nhds hη)⟩

/-- Non-strict tail-bound variant of `tendstoInDistribution_add_of_tendsto_sup_norm_gt`. -/
theorem tendstoInDistribution_add_of_tendsto_sup_norm_ge
    (hYZ : ∀ n, AEMeasurable (fun ω ↦ Y n ω + Z n ω) (P n))
    (hY : TendstoInDistribution Y atTop L P P') (hZ : ∀ (N : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n) {ω | ∃ s ≤ N, ε ≤ ‖Z n ω s‖}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ Y n ω + Z n ω) atTop L P P' :=
  tendstoInDistribution_add_of_tendsto_sup_norm_gt hYZ hY fun N ε hε ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hZ N ε hε)
      (fun _ ↦ bot_le) (fun _ ↦ measure_mono fun _ ⟨s, hs, hlt⟩ ↦ ⟨s, hs, hlt.le⟩)

/-- `supNormAt` strict variant of `tendstoInDistribution_add_of_tendsto_sup_norm_gt`. -/
theorem tendstoInDistribution_add_of_tendsto_supNormAt_gt
    (hYZ : ∀ n, AEMeasurable (fun ω ↦ Y n ω + Z n ω) (P n))
    (hY : TendstoInDistribution Y atTop L P P') (hZ : ∀ (N : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n) {ω | ε < supNormAt N (Z n ω)}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ Y n ω + Z n ω) atTop L P P' :=
  tendstoInDistribution_add_of_tendsto_sup_norm_gt hYZ hY fun N ε hε ↦ by
    simpa only [lt_supNormAt_iff] using hZ N ε hε

/-- `supNormAt` non-strict variant of `tendstoInDistribution_add_of_tendsto_sup_norm_gt`. -/
theorem tendstoInDistribution_add_of_tendsto_supNormAt_ge
    (hYZ : ∀ n, AEMeasurable (fun ω ↦ Y n ω + Z n ω) (P n))
    (hY : TendstoInDistribution Y atTop L P P') (hZ : ∀ (N : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n) {ω | ε ≤ supNormAt N (Z n ω)}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ Y n ω + Z n ω) atTop L P P' :=
  tendstoInDistribution_add_of_tendsto_supNormAt_gt hYZ hY fun N ε hε ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hZ N ε hε)
      (fun _ ↦ bot_le) (fun _ ↦ measure_mono fun _ (h : ε < supNormAt N _) ↦ h.le)

private lemma tendsto_measure_zero_of_tendsto_measureReal_zero {S : (n : ℕ) → Set (Ω n)}
    (h : Tendsto (fun n ↦ (P n).real (S n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n) (S n)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Measure.real_def, ENNReal.ofReal_zero,
    ENNReal.ofReal_toReal (measure_ne_top (P _) _)] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

/-- `Measure.real` strict `supNormAt` variant. -/
theorem tendstoInDistribution_add_of_tendsto_measureReal_supNormAt_gt
    (hYZ : ∀ n, AEMeasurable (fun ω ↦ Y n ω + Z n ω) (P n))
    (hY : TendstoInDistribution Y atTop L P P') (hZ : ∀ (N : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε < supNormAt N (Z n ω)}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ Y n ω + Z n ω) atTop L P P' :=
  tendstoInDistribution_add_of_tendsto_supNormAt_gt hYZ hY fun N ε hε ↦
    tendsto_measure_zero_of_tendsto_measureReal_zero (hZ N ε hε)

/-- `Measure.real` non-strict `supNormAt` variant. -/
theorem tendstoInDistribution_add_of_tendsto_measureReal_supNormAt_ge
    (hYZ : ∀ n, AEMeasurable (fun ω ↦ Y n ω + Z n ω) (P n))
    (hY : TendstoInDistribution Y atTop L P P') (hZ : ∀ (N : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ supNormAt N (Z n ω)}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ Y n ω + Z n ω) atTop L P P' :=
  tendstoInDistribution_add_of_tendsto_supNormAt_ge hYZ hY fun N ε hε ↦
    tendsto_measure_zero_of_tendsto_measureReal_zero (hZ N ε hε)

/-- Subtractive Skorokhod $J_1$ perturbation lemma on $D([0, \infty), E)$. -/
theorem tendstoInDistribution_sub_of_tendsto_sup_norm_gt
    (hYZ : ∀ n, AEMeasurable (fun ω ↦ Y n ω - Z n ω) (P n))
    (hY : TendstoInDistribution Y atTop L P P') (hZ : ∀ (N : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n) {ω | ∃ s ≤ N, ε < ‖Z n ω s‖}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ Y n ω - Z n ω) atTop L P P' := by
  simpa only [sub_eq_add_neg] using
    tendstoInDistribution_add_of_tendsto_sup_norm_gt (Z := fun n ω ↦ -Z n ω)
      (by simpa only [sub_eq_add_neg] using hYZ) hY fun N ε hε ↦ by
        simpa only [SkorokhodSpace.neg_apply, norm_neg] using hZ N ε hε
end Seminormed
end AdditiveReduction

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `SkorokhodSpace ℝ` -/

section Witnesses
open SkorokhodSpace

/-- Non-vacuity witness on `SkorokhodSpace ℝ` for `tendstoInDistribution_add_of_tendsto_sup_norm_gt`
with a discontinuous random Rademacher jump limit $L$ and perturbations $Z_n$ of global norm $1$
whose compact-horizon norms vanish as $n \to \infty$. -/
theorem tendstoInDistribution_add_of_tendsto_sup_norm_gt_witness :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let _ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
    let L : Bool → SkorokhodSpace ℝ := fun b ↦
      natStepPath 1 fun k ↦ if 1 ≤ k then (if b then 1 else -1) else 0
    let Z : ℕ → Bool → SkorokhodSpace ℝ := fun n b ↦
      natStepPath 1 fun k ↦ if n + 1 ≤ k then 1 else (if b then 1 / ((n : ℝ) + 1) else 0)
    (∀ ω, ¬ Continuous (L ω)) ∧ (∀ n ω, supNormAt (n + 1 : ℕ) (Z n ω) = 1) ∧
      TendstoInDistribution (fun n ω ↦ L ω + Z n ω) atTop L (fun _ ↦ μ) μ := by
  intro μ _ L Z; refine ⟨fun ω hc ↦ ?_, fun n ω ↦ ?_, ?_⟩
  · have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) =
          (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) ∘ (fun k : ℕ ↦ k + 1) := by
        ext k; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      rw [heq]; exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
    have hseq : Tendsto (fun k : ℕ ↦ Real.toNNReal (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using continuous_real_toNNReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
    have hval : ∀ k : ℕ, L ω (Real.toNNReal (1 - 1 / ((k : ℝ) + 2))) = 0 := fun k ↦ by
      have hpos : 0 ≤ 1 - 1 / ((k : ℝ) + 2) := by
        linarith [show 1 / ((k : ℝ) + 2) ≤ 1 from div_le_one_of_le₀ (by linarith) (by positivity)]
      have hfl : ⌊((1 : ℕ) : ℝ) * (Real.toNNReal (1 - 1 / ((k : ℝ) + 2)) : ℝ)⌋₊ = 0 := by
        rw [Nat.cast_one, one_mul, Nat.floor_eq_zero, Real.coe_toNNReal _ hpos]
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
      dsimp only [L]; rw [natStepPath_apply, hfl]; simp
    have h01 := tendsto_nhds_unique
      (((hc.continuousAt (x := 1)).tendsto.comp hseq).congr hval) tendsto_const_nhds
    simp only [L, natStepPath_apply, Nat.cast_one, NNReal.coe_one, mul_one, Nat.floor_one,
      le_refl, ↓reduceIte] at h01
    cases ω <;> norm_num at h01
  · refine le_antisymm (supNormAt_natStepPath_le fun k _ ↦ by
      split_ifs
      · simp
      · exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (by positivity)).trans_le
          (div_le_one_of_le₀ (by linarith) (by positivity)))
      · simp) (le_supNormAt_of_exists ⟨(n + 1 : ℕ), le_rfl, ?_⟩)
    have hfl : ⌊((1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ≥0) : ℝ)⌋₊ = n + 1 := by
      simp only [Nat.cast_one, one_mul, NNReal.coe_natCast, Nat.floor_natCast]
    dsimp only [Z]; rw [natStepPath_apply, hfl]; simp
  · refine tendstoInDistribution_add_of_tendsto_sup_norm_gt
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
      (tendstoInDistribution_const Measurable.of_discrete.aemeasurable) fun N ε hε ↦ ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hε; obtain ⟨n₁, hn₁⟩ := exists_nat_ge N
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (max n₀ n₁)).mono fun n hn ↦ ?_)
    have hN_le : ⌊(1 : ℝ) * (N : ℝ)⌋₊ ≤ n := by
      rw [one_mul]; exact Nat.floor_le_of_le (by exact_mod_cast hn₁.trans (Nat.cast_le.mpr
        ((le_max_right n₀ n₁).trans hn)))
    have hle_eps : ‖1 / ((n : ℝ) + 1)‖ ≤ ε := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact ((one_div_le_one_div_of_le (by positivity)
        (by gcongr; exact (le_max_left n₀ n₁).trans hn)).trans_lt hn₀).le
    have hempty : {ω | ∃ s ≤ N, ε < ‖Z n ω s‖} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s hs
      have hfl_lt : ⌊((1 : ℕ) : ℝ) * (s : ℝ)⌋₊ < n + 1 := by
        simpa using Nat.lt_succ_of_le ((Nat.floor_mono (mul_le_mul_of_nonneg_left
          (NNReal.coe_le_coe.mpr hs) zero_le_one)).trans hN_le)
      simp only [Z, natStepPath_apply, not_le.mpr hfl_lt, ↓reduceIte]
      cases ω <;> [simp [hε.le]; exact not_lt_of_ge hle_eps]
    dsimp only; rw [hempty, measure_empty]

/-- Sharpness witness for `tendstoInDistribution_add_of_tendsto_sup_norm_gt`: pointwise convergence
of $Z_n(t) \to 0$ for every fixed $t \in \mathbb{R}_{\ge 0}$ is insufficient in `SkorokhodSpace ℝ`.
-/
theorem not_tendstoInDistribution_add_of_pointwise_tendsto_zero :
    let P : Measure Unit := Measure.dirac ()
    let Z : ℕ → Unit → SkorokhodSpace ℝ := fun n _ ↦
      natStepPath (n + 1) fun k ↦ if k = 1 then 1 else 0
    (∀ t : ℝ≥0, Tendsto (fun n ↦ Z n () t) atTop (𝓝 0)) ∧
    ¬ TendstoInDistribution (fun n ω ↦ (0 : SkorokhodSpace ℝ) + Z n ω) atTop
        (fun _ ↦ (0 : SkorokhodSpace ℝ)) (fun _ ↦ P) P := by
  intro P Z; refine ⟨fun t ↦ ?_, fun hconv ↦ ?_⟩
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · simp [Z, natStepPath_apply]
    · obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (t : ℝ) / 2 by positivity)
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop n₀).mono fun n hn ↦ ?_)
      have h1 : 1 / ((n : ℝ) + 1) < (t : ℝ) / 2 :=
        (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans_lt hn₀
      have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (t : ℝ) := by
        push_cast
        linarith [mul_le_mul_of_nonneg_left h1.le (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
          mul_one_div_cancel (by positivity : (n : ℝ) + 1 ≠ 0)]
      have hne : ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊ ≠ 1 :=
        Nat.ne_of_gt (lt_of_lt_of_le Nat.one_lt_two (Nat.le_floor h2))
      simp only [Z, natStepPath_apply, hne, ↓reduceIte]
  · let G : Set (SkorokhodSpace ℝ) := interior {x : SkorokhodSpace ℝ | supNormAt 1 x < 1 / 2}
    have hG : MeasurableSet G := isOpen_interior.measurableSet
    have h0G : (0 : SkorokhodSpace ℝ) ∈ G := mem_interior_iff_mem_nhds.mpr <|
      (continuousAt_supNormAt_of_continuous 1 continuous_const).tendsto (Iio_mem_nhds (by simp))
    have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv.tendsto
      (G := G) isOpen_interior
    have hLHS : (P.map (fun _ ↦ (0 : SkorokhodSpace ℝ))) G = 1 := by
      have hpre0 : (fun _ : Unit ↦ (0 : SkorokhodSpace ℝ)) ⁻¹' G = Set.univ := by ext; simp [h0G]
      rw [Measure.map_apply measurable_const hG, hpre0, measure_univ]
    have hRHS : ∀ n, (P.map (fun ω ↦ (0 : SkorokhodSpace ℝ) + Z n ω)) G = 0 := fun n ↦ by
      have hnot : Z n () ∉ G := fun hmem ↦ by
        have hlt : supNormAt 1 (Z n ()) < 1 / 2 := by simpa using interior_subset hmem
        have hge : (1 : ℝ) ≤ supNormAt 1 (Z n ()) := by
          let t₀ : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩
          refine le_supNormAt_of_exists ⟨t₀, by
            rw [← NNReal.coe_le_coe]; exact div_le_one_of_le₀ (by linarith) (by positivity), ?_⟩
          have hfl : ⌊((n + 1 : ℕ) : ℝ) * (t₀ : ℝ)⌋₊ = 1 := by
            change ⌊((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1))⌋₊ = 1
            push_cast; rw [mul_one_div_cancel (by positivity), Nat.floor_one]
          dsimp only [Z]; rw [natStepPath_apply, hfl]; simp
        linarith
      have hpre : (fun ω : Unit ↦ (0 : SkorokhodSpace ℝ) + Z n ω) ⁻¹' G = ∅ := by
        ext ω; cases ω; simp [hnot]
      rw [Measure.map_apply Measurable.of_discrete hG, hpre, measure_empty]
    simp only [ProbabilityMeasure.coe_mk, hLHS, hRHS, liminf_const] at hlim
    exact one_ne_zero (le_antisymm hlim bot_le)
end Witnesses
end ProbabilityTheory
