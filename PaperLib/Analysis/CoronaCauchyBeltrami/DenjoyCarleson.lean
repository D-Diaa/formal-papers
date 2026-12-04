module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyCauchy
import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyPotential
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Denjoy Carleson Embedding Theorem

We prove the Carleson embedding theorem for bounded holomorphic functions on real Denjoy domains
$\mathbb{C} \setminus E$ ($E \subset \mathbb{R}$ compact, $|E| > 0$) with respect to any finite
Carleson measure $\mu$ on $\mathbb{C}_+$ supported $\mu$-a.e. on $\{w \in \mathbb{C}_+ :
\omega(E, w) \ge \varepsilon_1\}$:
$$\int_{\mathbb{C}} \|H(w)\|\,d\mu(w)
  \le C(\varepsilon_1)\,M \left(\int_E \|H_+(x)\|\,dx + \int_E \|H_-(x)\|\,dx\right).$$

The proof proceeds in two stages:
1. **Discrete Carleson measures** via the Peter Jones reproducing kernel built from the cube of
   the localized Ahlfors function `ahlforsFn` and the Hahn–Banach dual potential exponential
   `exists_denjoy_potential_exp`, combined with a dyadic shell decomposition and exponential
   telescoping.
2. **General finite Carleson measures** by approximating $\mu$ on compact strips
   $K_R = [-R, R] \times [1/R, R]$ by discrete grid-averaged measures with Carleson constant $3M$,
   letting the grid mesh tend to $0$, and passing $R \to \infty$ by dominated convergence.

## Main results

- `Complex.Denjoy.denjoy_carleson_embedding`: the Carleson embedding theorem on real Denjoy
  domains.
-/

open Complex Filter Function MeasureTheory PaperLib.Analysis.Complex Set Topology
open scoped ENNReal

namespace Complex.Denjoy

/-! ### Section 1: Discrete measures and exponential telescoping -/

private noncomputable def discreteMeasure {m : ℕ} (s : Finset (Fin m)) (ζ : Fin m → ℂ)
    (c : Fin m → ℝ) : Measure ℂ :=
  ∑ k ∈ s, ENNReal.ofReal (c k) • Measure.dirac (ζ k)

private lemma dirac_apply_of_notMem {a : ℂ} {A : Set ℂ} (ha : a ∉ A) :
    Measure.dirac a A = 0 :=
  le_antisymm
    ((measure_mono (Set.subset_compl_singleton_iff.2 ha)).trans_eq
      (by rw [Measure.dirac_apply' a (measurableSet_singleton a).compl]; simp))
    zero_le

private lemma discreteMeasure_apply_le {m : ℕ} (s : Finset (Fin m)) (ζ : Fin m → ℂ)
    (c : Fin m → ℝ) (A : Set ℂ) :
    discreteMeasure s ζ c A ≤ ∑ k ∈ s, ENNReal.ofReal (c k) * Measure.dirac (ζ k) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [discreteMeasure]
  | insert a s ha ih =>
    rw [discreteMeasure, Finset.sum_insert ha, add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.sum_insert ha]
    exact add_le_add le_rfl ih

private lemma discreteMeasure_apply {m : ℕ} (s : Finset (Fin m)) (ζ : Fin m → ℂ)
    (c : Fin m → ℝ) {A : Set ℂ} (hA : MeasurableSet A) :
    discreteMeasure s ζ c A = ∑ k ∈ s, ENNReal.ofReal (c k) * A.indicator 1 (ζ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [discreteMeasure]
  | insert a s ha ih =>
    rw [discreteMeasure, Finset.sum_insert ha, add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA, Finset.sum_insert ha]
    exact congrArg _ ih

private lemma measurableSet_carlesonTent (a b : ℝ) : MeasurableSet (carlesonTent a b) := by
  rw [carlesonTent_def]
  exact (measurableSet_le measurable_const Complex.continuous_re.measurable).inter
    ((measurableSet_le Complex.continuous_re.measurable measurable_const).inter
      ((measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
        (measurableSet_le Complex.continuous_im.measurable measurable_const)))

private lemma isFiniteMeasure_discreteMeasure {m : ℕ} (s : Finset (Fin m)) (ζ : Fin m → ℂ)
    (c : Fin m → ℝ) : IsFiniteMeasure (discreteMeasure s ζ c) := by
  refine ⟨?_⟩
  rw [discreteMeasure_apply s ζ c MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top

private lemma integrable_discreteMeasure {m : ℕ} (s : Finset (Fin m)) (ζ : Fin m → ℂ)
    (c : Fin m → ℝ) (f : ℂ → ℝ) :
    Integrable f (discreteMeasure s ζ c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [discreteMeasure]
  | insert a s ha ih =>
    rw [discreteMeasure, Finset.sum_insert ha]
    refine Integrable.add_measure ?_ ih
    exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

private lemma integral_discreteMeasure {m : ℕ} (s : Finset (Fin m)) (ζ : Fin m → ℂ)
    (c : Fin m → ℝ) (hc : ∀ k ∈ s, 0 ≤ c k) (f : ℂ → ℝ) :
    ∫ w, f w ∂(discreteMeasure s ζ c) = ∑ k ∈ s, c k * f (ζ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [discreteMeasure]
  | insert a s ha ih =>
    have hca : 0 ≤ c a := hc a (Finset.mem_insert_self a s)
    have hcs : ∀ k ∈ s, 0 ≤ c k := fun k hk ↦ hc k (Finset.mem_insert_of_mem hk)
    rw [discreteMeasure, Finset.sum_insert ha, Finset.sum_insert ha]
    have hia : Integrable f (ENNReal.ofReal (c a) • Measure.dirac (ζ a)) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have his : Integrable f (discreteMeasure s ζ c) := integrable_discreteMeasure s ζ c f
    change ∫ w, f w ∂(ENNReal.ofReal (c a) • Measure.dirac (ζ a) + discreteMeasure s ζ c) = _
    rw [integral_add_measure hia his, integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal hca, ih hcs]

private lemma shiftedPoissonPotential_discrete {m : ℕ} (s : Finset (Fin m)) (ζ : Fin m → ℂ)
    (c : Fin m → ℝ) (hc : ∀ k ∈ s, 0 ≤ c k) (w : ℂ) (x : ℝ) :
    shiftedPoissonPotential (discreteMeasure s ζ c) w x =
      ∑ k ∈ s, c k * ((w.im / (‖ζ k - w‖ + w.im)) * poissonKernelUHP (ζ k) x) := by
  rw [shiftedPoissonPotential_def]
  exact integral_discreteMeasure s ζ c hc _

private lemma ae_discreteMeasure_of_forall {m : ℕ} (s : Finset (Fin m)) (ζ : Fin m → ℂ)
    (c : Fin m → ℝ) {P : ℂ → Prop} (hP : ∀ k ∈ s, P (ζ k)) :
    ∀ᵐ w ∂(discreteMeasure s ζ c), P w := by
  rw [ae_iff]
  have hle := discreteMeasure_apply_le s ζ c {w : ℂ | ¬P w}
  have hzero : ∑ k ∈ s, ENNReal.ofReal (c k) * Measure.dirac (ζ k) {w : ℂ | ¬P w} = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hmem : ζ k ∉ {w : ℂ | ¬P w} := fun h ↦ h (hP k hk)
    rw [dirac_apply_of_notMem hmem, mul_zero]
  exact le_antisymm (hle.trans_eq hzero) zero_le

private lemma discreteMeasure_le_of_subset {m : ℕ} {s₁ s₂ : Finset (Fin m)} (hsub : s₁ ⊆ s₂)
    (ζ : Fin m → ℂ) (c : Fin m → ℝ) :
    discreteMeasure s₁ ζ c ≤ discreteMeasure s₂ ζ c := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [discreteMeasure_apply s₁ ζ c hA, discreteMeasure_apply s₂ ζ c hA]
  exact Finset.sum_le_sum_of_subset hsub

private lemma isCarlesonMeasureUHP_of_le {μ₁ μ₂ : Measure ℂ} {M : ℝ}
    (hle : μ₁ ≤ μ₂) (hCarl : IsCarlesonMeasureUHP μ₂ M) :
    IsCarlesonMeasureUHP μ₁ M := by
  rw [isCarlesonMeasureUHP_def] at hCarl ⊢
  refine ⟨hCarl.1, le_antisymm ((hle _).trans_eq hCarl.2.1) zero_le, fun a b hab ↦ ?_⟩
  exact (hle _).trans (hCarl.2.2 a b hab)

private lemma finset_sum_mul_exp_neg_prefix_le (n : ℕ) (a : ℕ → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∑ j ∈ Finset.range n, a j * Real.exp (-lam * ∑ k ∈ Finset.range (j + 1), a k) ≤ 1 / lam := by
  let S : ℕ → ℝ := fun j ↦ ∑ k ∈ Finset.range j, a k
  have hstep : ∀ j : ℕ,
      lam * (a j * Real.exp (-lam * S (j + 1))) ≤
        Real.exp (-lam * S j) - Real.exp (-lam * S (j + 1)) := fun j ↦ by
    have hSj : S (j + 1) = S j + a j := Finset.sum_range_succ a j
    have hexp := Real.add_one_le_exp (lam * a j)
    have hpos : 0 < Real.exp (-lam * S (j + 1)) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right (by linarith : lam * a j ≤ Real.exp (lam * a j) - 1)
      hpos.le
    have hcomb : Real.exp (lam * a j) * Real.exp (-lam * S (j + 1)) = Real.exp (-lam * S j) := by
      rw [← Real.exp_add, hSj]; congr 1; ring
    linarith
  have hsum : lam * ∑ j ∈ Finset.range n, a j * Real.exp (-lam * S (j + 1)) ≤
      Real.exp (-lam * S 0) - Real.exp (-lam * S n) := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range n, lam * (a j * Real.exp (-lam * S (j + 1)))
        ≤ ∑ j ∈ Finset.range n, (Real.exp (-lam * S j) - Real.exp (-lam * S (j + 1))) :=
          Finset.sum_le_sum fun j _ ↦ hstep j
      _ = Real.exp (-lam * S 0) - Real.exp (-lam * S n) :=
          Finset.sum_range_sub' (fun j ↦ Real.exp (-lam * S j)) n
  have hS0 : Real.exp (-lam * S 0) = 1 := by simp [S]
  have hSn : 0 < Real.exp (-lam * S n) := Real.exp_pos _
  rw [le_div_iff₀' hlam]
  linarith

private lemma exists_dyadic_shell {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1) :
    ∃ r : ℕ, (1 / 2 : ℝ) ^ (r + 1) < t ∧ t ≤ (1 / 2 : ℝ) ^ r := by
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < t := (hlim.eventually (gt_mem_nhds ht_pos)).exists
  classical
  let n₀ : ℕ := Nat.find hex
  have hn₀_lt : (1 / 2 : ℝ) ^ n₀ < t := Nat.find_spec hex
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have hn0 : n₀ = 0 := by omega
    rw [hn0, pow_zero] at hn₀_lt; linarith
  refine ⟨n₀ - 1, ?_, ?_⟩
  · rwa [Nat.sub_add_cancel hn₀_pos]
  · exact not_lt.1 (Nat.find_min hex (Nat.sub_lt hn₀_pos zero_lt_one))

private lemma sum_geom_half_le (N : ℕ) : ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have h1 : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by ring
  rw [h1]
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma invSucc_pos_carl (n : ℕ) : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity

private lemma tendsto_invSucc_carl :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall invSucc_pos_carl)

/-! ### Section 2: Discrete Carleson embedding via the Peter Jones kernel -/

private lemma isBoundedHolomorphicOn_dslope {E : Set ℝ} (hE : IsCompact E) {F : ℂ → ℂ}
    {ζ : ℂ} (hζ : 0 < ζ.im) (hF : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ F) :
    IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ (dslope F ζ) := by
  obtain ⟨M_F, hMF_nn, hMF⟩ := hF.exists_norm_le
  have hΩ_open : IsOpen (Complex.ofReal '' E)ᶜ :=
    (hE.image Complex.continuous_ofReal).isClosed.isOpen_compl
  have hζΩ : ζ ∈ (Complex.ofReal '' E)ᶜ := by
    rintro ⟨t, _, ht⟩; have := congrArg Complex.im ht; simp at this; linarith
  have hd_diff : DifferentiableOn ℂ (dslope F ζ) (Complex.ofReal '' E)ᶜ :=
    (Complex.differentiableOn_dslope (hΩ_open.mem_nhds hζΩ)).2 hF.differentiableOn
  set r : ℝ := ζ.im / 2
  have hr : 0 < r := by positivity
  have hball_sub : Metric.closedBall ζ r ⊆ (Complex.ofReal '' E)ᶜ := by
    rintro z hz ⟨t, _, rfl⟩
    have him : ζ.im ≤ ‖(t : ℂ) - ζ‖ := by
      simpa [Complex.sub_im, abs_of_pos hζ] using Complex.abs_im_le_norm ((t : ℂ) - ζ)
    have hdist : ‖(t : ℂ) - ζ‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    dsimp [r] at hdist; linarith
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall ζ r).exists_bound_of_continuousOn
    (hd_diff.continuousOn.mono hball_sub)
  refine ⟨hd_diff, max (max M₁ 0) ((2 * M_F) / r),
    le_trans (le_max_right M₁ 0) (le_max_left _ _), fun z hz ↦ ?_⟩
  by_cases hnear : z ∈ Metric.closedBall ζ r
  · exact (hM₁ z hnear).trans ((le_max_left M₁ 0).trans (le_max_left _ _))
  · have hdist_gt : r < ‖z - ζ‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hnear
    have hne : z ≠ ζ := fun h ↦ by subst h; simp at hdist_gt; linarith
    rw [dslope_of_ne F hne, slope_def_module, norm_smul, norm_inv]
    have hle : ‖z - ζ‖⁻¹ * (2 * M_F) ≤ (2 * M_F) / r := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hr hdist_gt.le) (by positivity)
    exact (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (by linarith [hMF z hz, hMF ζ hζΩ])) (inv_nonneg.2 (norm_nonneg _)))
      |>.trans (hle.trans (le_max_right _ _))

private lemma denjoy_carleson_embedding_discrete {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Set ℝ), IsCompact E → 0 < volume E →
        ∀ (m : ℕ) (ζ : Fin m → ℂ) (c : Fin m → ℝ) (M : ℝ),
          0 < M → (∀ j : Fin m, 0 ≤ c j) →
          (∀ j : Fin m, 0 < (ζ j).im ∧ ε₁ ≤ harmonicMeasureUHP E (ζ j)) →
          IsCarlesonMeasureUHP (discreteMeasure Finset.univ ζ c) M →
          ∀ (H : ℂ → ℂ) (H_plus H_minus : ℝ → ℂ),
            IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H →
            HasL2BoundaryValues E H H_plus H_minus →
            ∑ j : Fin m, c j * ‖H (ζ j)‖ ≤
              C * M * ((∫ x in E, ‖H_plus x‖) + ∫ x in E, ‖H_minus x‖) := by
  obtain ⟨C_B, hCB, hexp⟩ := exists_denjoy_potential_exp hε₁ hε₁_lt
  obtain ⟨C₃, hC₃, hcube⟩ := ahlforsFn_cube_boundary_le hε₁ hε₁_lt
  set L : ℝ := 4 / (Real.pi * ε₁)
  set c₀ : ℝ := ε₁ / (2 * (1 + Real.exp (2 / (Real.pi * ε₁))))
  have hc₀ : 0 < c₀ := by positivity
  set C_disc : ℝ := (16 * Real.exp 1 * C₃ * C_B) / (2 * Real.pi * c₀ ^ 3)
  refine ⟨C_disc, by positivity, ?_⟩
  intro E hE hE_pos m ζ₀ c₀_w M hM hc₀_nn hζ₀ hCarl₀ H H_plus H_minus hH hH_bv
  have hfinE : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top⟩
  let σ : Equiv.Perm (Fin m) := Tuple.sort (fun j : Fin m ↦ (ζ₀ j).im)
  let ζ : Fin m → ℂ := fun j ↦ ζ₀ (σ j)
  let c : Fin m → ℝ := fun j ↦ c₀_w (σ j)
  have hmono : ∀ i j : Fin m, i ≤ j → (ζ i).im ≤ (ζ j).im := fun i j hij ↦
    Tuple.monotone_sort (fun k : Fin m ↦ (ζ₀ k).im) hij
  have hc_nn : ∀ j : Fin m, 0 ≤ c j := fun j ↦ hc₀_nn (σ j)
  have hζ : ∀ j : Fin m, 0 < (ζ j).im ∧ ε₁ ≤ harmonicMeasureUHP E (ζ j) := fun j ↦ hζ₀ (σ j)
  have hμ_eq : discreteMeasure Finset.univ ζ c = discreteMeasure Finset.univ ζ₀ c₀_w := by
    dsimp [discreteMeasure, ζ, c]
    exact Equiv.sum_comp σ (fun k : Fin m ↦ ENNReal.ofReal (c₀_w k) • Measure.dirac (ζ₀ k))
  have hCarl : IsCarlesonMeasureUHP (discreteMeasure Finset.univ ζ c) M := by
    rwa [hμ_eq]
  have hsum_eq : ∑ j : Fin m, c j * ‖H (ζ j)‖ = ∑ j : Fin m, c₀_w j * ‖H (ζ₀ j)‖ :=
    Equiv.sum_comp σ (fun k : Fin m ↦ c₀_w k * ‖H (ζ₀ k)‖)
  rw [← hsum_eq]
  set α : ℝ := 1 / (C_B * M)
  have hα : 0 < α := by positivity
  let sPref : Fin m → Finset (Fin m) := fun j ↦ Finset.univ.filter (fun k : Fin m ↦ k.1 ≤ j.1)
  let μPref : Fin m → Measure ℂ := fun j ↦ discreteMeasure (sPref j) ζ c
  have hper_j : ∀ j : Fin m, ∃ Kp Km : ℝ → ℂ,
      (2 * Real.pi * Complex.I * H (ζ j) = ∫ x in E, (H_plus x * Kp x - H_minus x * Km x)) ∧
      (IntegrableOn (fun x : ℝ ↦ H_plus x * Kp x) E volume) ∧
      (IntegrableOn (fun x : ℝ ↦ H_minus x * Km x) E volume) ∧
      ∀ᵐ x ∂(volume.restrict E),
        ‖Kp x‖ ≤ (Real.exp 1 * C₃ / c₀ ^ 3) * ((ζ j).im / ‖(x : ℂ) - ζ j‖) ^ 2 *
          poissonKernelUHP (ζ j) x * Real.exp (-α * shiftedPoissonPotential (μPref j) (ζ j) x) ∧
        ‖Km x‖ ≤ (Real.exp 1 * C₃ / c₀ ^ 3) * ((ζ j).im / ‖(x : ℂ) - ζ j‖) ^ 2 *
          poissonKernelUHP (ζ j) x * Real.exp (-α * shiftedPoissonPotential (μPref j) (ζ j) x) :=
    fun j ↦ by
      have hμj_fin : IsFiniteMeasure (μPref j) := isFiniteMeasure_discreteMeasure _ _ _
      have hμj_carl : IsCarlesonMeasureUHP (μPref j) M :=
        isCarlesonMeasureUHP_of_le
          (discreteMeasure_le_of_subset (Finset.subset_univ _) ζ c) hCarl
      have hμj_ae : ∀ᵐ w ∂(μPref j), 0 < w.im ∧ ε₁ ≤ harmonicMeasureUHP E w :=
        ae_discreteMeasure_of_forall _ _ _ fun k _ ↦ hζ k
      have hΦj_eq : ∀ x : ℝ, shiftedPoissonPotential (μPref j) (ζ j) x =
          ∑ k ∈ sPref j, c k * (((ζ j).im / (‖ζ k - ζ j‖ + (ζ j).im)) *
            poissonKernelUHP (ζ k) x) := fun x ↦
        shiftedPoissonPotential_discrete (sPref j) ζ c (fun k _ ↦ hc_nn k) (ζ j) x
      have hΦj_cont : Continuous (shiftedPoissonPotential (μPref j) (ζ j)) := by
        change Continuous (fun x : ℝ ↦ shiftedPoissonPotential (μPref j) (ζ j) x)
        simp_rw [hΦj_eq]
        have hterm : ∀ k : Fin m, Continuous (fun x : ℝ ↦
            c k * (((ζ j).im / (‖ζ k - ζ j‖ + (ζ j).im)) * poissonKernelUHP (ζ k) x)) :=
          fun k ↦ by
            refine continuous_const.mul (continuous_const.mul ?_)
            change Continuous (fun x : ℝ ↦ poissonKernelUHP (ζ k) x)
            simp_rw [poissonKernelUHP_def]
            exact continuous_const.mul (continuous_const.div
              (((continuous_const.sub continuous_id).pow 2).add continuous_const)
              fun _ ↦ by have := (hζ k).1; positivity)
        classical
        induction sPref j using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hterm a).add ih
      have hΦj_bd : ∃ B_Φ : ℝ, ∀ x ∈ E, |shiftedPoissonPotential (μPref j) (ζ j) x| ≤ B_Φ := by
        obtain ⟨B_Φ, hB⟩ := hE.exists_bound_of_continuousOn hΦj_cont.continuousOn
        exact ⟨B_Φ, fun x hx ↦ by simpa [Real.norm_eq_abs] using hB x hx⟩
      obtain ⟨Gj, Gpj, Gmj, hGj_bh, hGj_ζ, hGj_bd, hGj_bv, hGj_ae⟩ :=
        hexp E hE hE_pos (ζ j) (hζ j).1 (μPref j) M hμj_fin hμj_carl hM hμj_ae
          hΦj_cont.aestronglyMeasurable hΦj_bd
      set Kζj : Set ℝ := E ∩ Set.Icc ((ζ j).re - L * (ζ j).im) ((ζ j).re + L * (ζ j).im)
      have hKζj : IsCompact Kζj := hE.inter_right isClosed_Icc
      let Aj : ℂ → ℂ := ahlforsFn Kζj
      have hAj_bh : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ Aj := by
        have hsub : (Complex.ofReal '' E)ᶜ ⊆ (Complex.ofReal '' Kζj)ᶜ :=
          Set.compl_subset_compl.2 (Set.image_mono Set.inter_subset_left)
        exact ⟨(differentiableOn_ahlforsFn hKζj).mono hsub, 1, zero_le_one,
          fun z _ ↦ norm_ahlforsFn_le_one hKζj z⟩
      obtain ⟨Apj, Amj, _, _, hAj_bv, _⟩ :=
        exists_Hinfty_boundary_values hE zero_le_one hAj_bh fun z _ ↦ norm_ahlforsFn_le_one hKζj z
      have hAj_low : c₀ ≤ ‖Aj (ζ j)‖ :=
        ahlforsFn_lower_at_zeta hE hε₁ hε₁_lt (hζ j).1 (hζ j).2
      have hAj_ne : Aj (ζ j) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hc₀ hAj_low)
      have hAj_cube := hcube E hE (ζ j) (hζ j).1 Apj Amj hAj_bv
      let Fj : ℂ → ℂ := fun z ↦ (Aj z / Aj (ζ j)) ^ 3 * Gj z
      let Fpj : ℝ → ℂ := fun x ↦ (Apj x / Aj (ζ j)) ^ 3 * Gpj x
      let Fmj : ℝ → ℂ := fun x ↦ (Amj x / Aj (ζ j)) ^ 3 * Gmj x
      have hFj_bh : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ Fj := by
        have h1 : DifferentiableOn ℂ Fj (Complex.ofReal '' E)ᶜ :=
          ((hAj_bh.differentiableOn.div_const (Aj (ζ j))).pow 3).mul hGj_bh.differentiableOn
        refine ⟨h1, (c₀⁻¹) ^ 3 * Real.exp 1, by positivity, fun z hz ↦ ?_⟩
        dsimp [Fj]; rw [norm_mul, norm_pow, norm_div]
        have hq : ‖Aj z‖ / ‖Aj (ζ j)‖ ≤ c₀⁻¹ := by
          rw [div_eq_mul_inv]
          calc ‖Aj z‖ * ‖Aj (ζ j)‖⁻¹ ≤ 1 * ‖Aj (ζ j)‖⁻¹ :=
                mul_le_mul_of_nonneg_right (norm_ahlforsFn_le_one hKζj z)
                  (inv_nonneg.2 (norm_nonneg _))
            _ = ‖Aj (ζ j)‖⁻¹ := one_mul _
            _ ≤ c₀⁻¹ := inv_anti₀ hc₀ hAj_low
        exact mul_le_mul (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (norm_nonneg _)) hq 3)
          (hGj_bd z hz) (norm_nonneg _) (by positivity)
      have hFj_bv : HasL2BoundaryValues E Fj Fpj Fmj := by
        let q : ℂ → ℂ := fun z ↦ (Aj (ζ j))⁻¹ * Aj z
        have hq_le : ∀ z : ℂ, ‖q z‖ ≤ ‖(Aj (ζ j))⁻¹‖ := fun z ↦ by
          dsimp [q]; rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (norm_ahlforsFn_le_one hKζj z)
        have hq_bh : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ q :=
          ⟨hAj_bh.differentiableOn.const_mul _, ‖(Aj (ζ j))⁻¹‖, norm_nonneg _, fun z _ ↦ hq_le z⟩
        have hq_bv : HasL2BoundaryValues E q (fun x ↦ (Aj (ζ j))⁻¹ * Apj x)
            (fun x ↦ (Aj (ζ j))⁻¹ * Amj x) := hasL2BoundaryValues_smul (Aj (ζ j))⁻¹ hAj_bv
        have hq2_bh : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ (fun z ↦ q z * q z) :=
          ⟨hq_bh.differentiableOn.mul hq_bh.differentiableOn,
            ‖(Aj (ζ j))⁻¹‖ * ‖(Aj (ζ j))⁻¹‖, by positivity, fun z _ ↦ by
              rw [norm_mul]
              exact mul_le_mul (hq_le z) (hq_le z) (norm_nonneg _) (norm_nonneg _)⟩
        have hq2_bv := hasL2BoundaryValues_mul hE hq_bh hq_bh hq_bv hq_bv
        have hq3_bh : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ
            (fun z ↦ (q z * q z) * q z) := by
          obtain ⟨M2, hM2, h2⟩ := hq2_bh.exists_norm_le
          obtain ⟨M1, hM1, h1⟩ := hq_bh.exists_norm_le
          exact ⟨hq2_bh.differentiableOn.mul hq_bh.differentiableOn, M2 * M1, mul_nonneg hM2 hM1,
            fun z hz ↦ by rw [norm_mul]; exact mul_le_mul (h2 z hz) (h1 z hz) (norm_nonneg _) hM2⟩
        have hq3_bv := hasL2BoundaryValues_mul hE hq2_bh hq_bh hq2_bv hq_bv
        have hprod_bv := hasL2BoundaryValues_mul hE hq3_bh hGj_bh hq3_bv hGj_bv
        have hfeq : (fun z ↦ (q z * q z) * q z * Gj z) = Fj := by
          ext z; dsimp [q, Fj]; rw [div_eq_mul_inv]; ring
        have hpeq : (fun x ↦ ((Aj (ζ j))⁻¹ * Apj x * ((Aj (ζ j))⁻¹ * Apj x)) *
            ((Aj (ζ j))⁻¹ * Apj x) * Gpj x) = Fpj := by
          ext x; dsimp [Fpj]; rw [div_eq_mul_inv]; ring
        have hmeq : (fun x ↦ ((Aj (ζ j))⁻¹ * Amj x * ((Aj (ζ j))⁻¹ * Amj x)) *
            ((Aj (ζ j))⁻¹ * Amj x) * Gmj x) = Fmj := by
          ext x; dsimp [Fmj]; rw [div_eq_mul_inv]; ring
        rwa [hfeq, hpeq, hmeq] at hprod_bv
      have hFj_ζ : Fj (ζ j) = 1 := by simp [Fj, div_self hAj_ne, hGj_ζ]
      let Kj : ℂ → ℂ := fun z ↦ Fj z * (z - ζ j)⁻¹
      let K₁j : ℂ → ℂ := dslope Fj (ζ j)
      have hK₁j_bh : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ K₁j :=
        isBoundedHolomorphicOn_dslope hE (hζ j).1 hFj_bh
      obtain ⟨M₁, hM₁_nn, hM₁⟩ := hK₁j_bh.exists_norm_le
      obtain ⟨K₁pj, K₁mj, _, _, hK₁j_bv, _⟩ :=
        exists_Hinfty_boundary_values hE hM₁_nn hK₁j_bh hM₁
      have hKj_eq : ∀ z ∈ (Complex.ofReal '' E)ᶜ, z ≠ ζ j → Kj z = K₁j z + (z - ζ j)⁻¹ :=
        fun z _ hne ↦ by
          dsimp [Kj, K₁j]
          rw [dslope_of_ne Fj hne, slope_def_module, smul_eq_mul, hFj_ζ]
          ring
      have hKj_decay : ∃ C_K R_K : ℝ, ∀ z : ℂ, R_K ≤ ‖z‖ → ‖Kj z‖ ≤ C_K / ‖z‖ ^ 2 := by
        have hA_lim := tendsto_mul_ahlforsFn_cocompact hKζj
        obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, ∀ z : ℂ, R₁ ≤ ‖z‖ →
            ‖z * Aj z‖ ≤ volume.real Kζj / 4 + 1 := by
          have hlt_norm : ‖(-((volume.real Kζj / 4 : ℝ) : ℂ))‖ < volume.real Kζj / 4 + 1 := by
            rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
          have hev := (hA_lim.norm).eventually (gt_mem_nhds hlt_norm)
          obtain ⟨K_c, hKc_comp, hKc_sub⟩ := Filter.mem_cocompact.1 hev
          obtain ⟨R₁, hR₁⟩ := hKc_comp.isBounded.subset_closedBall (0 : ℂ)
          refine ⟨R₁ + 1, fun z hz ↦ ?_⟩
          have hz_not : z ∉ K_c := fun hmem ↦ by
            have hball : ‖z‖ ≤ R₁ := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hR₁ hmem
            linarith
          exact le_of_lt (hKc_sub hz_not)
        obtain ⟨R_E, hRE⟩ := hE.isBounded.subset_closedBall (0 : ℝ)
        set R_K : ℝ := max (max R₁ (2 * ‖ζ j‖ + 1)) (max R_E 0 + 1)
        refine ⟨(volume.real Kζj / 4 + 1) * (c₀⁻¹) ^ 3 * Real.exp 1 * 2, R_K, fun z hz ↦ ?_⟩
        have hz_pos : 0 < ‖z‖ := by
          have : 1 ≤ R_K := by
            refine le_trans ?_ (le_max_right _ _)
            linarith [le_max_right R_E 0]
          linarith
        have hz_R₁ : R₁ ≤ ‖z‖ :=
          le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
        have hz_ζ : 2 * ‖ζ j‖ + 1 ≤ ‖z‖ :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
        have hz_Ω : z ∈ (Complex.ofReal '' E)ᶜ := by
          rintro ⟨t, ht, rfl⟩
          have htR : |t| ≤ R_E := by simpa [Metric.mem_closedBall, dist_eq_norm] using hRE ht
          have hRE_le : max R_E 0 + 1 ≤ ‖(t : ℂ)‖ := le_trans (le_max_right _ _) hz
          rw [Complex.norm_real, Real.norm_eq_abs] at hRE_le
          linarith [le_max_left R_E 0]
        have hAz_le : ‖Aj z‖ ≤ (volume.real Kζj / 4 + 1) / ‖z‖ := by
          have h1 := hR₁ z hz_R₁
          rw [norm_mul] at h1
          rwa [le_div_iff₀' hz_pos]
        have hAz3 : ‖Aj z‖ ^ 3 ≤ (volume.real Kζj / 4 + 1) / ‖z‖ := by
          have h1 := norm_ahlforsFn_le_one hKζj z
          calc ‖Aj z‖ ^ 3 = ‖Aj z‖ * (‖Aj z‖ * ‖Aj z‖) := by ring
            _ ≤ ‖Aj z‖ * (1 * 1) := by gcongr
            _ = ‖Aj z‖ := by ring
            _ ≤ (volume.real Kζj / 4 + 1) / ‖z‖ := hAz_le
        have hden : ‖z‖ / 2 ≤ ‖z - ζ j‖ := by
          have htri := norm_sub_norm_le z (ζ j); linarith
        have hden_pos : 0 < ‖z - ζ j‖ := by linarith
        dsimp [Kj, Fj]
        rw [norm_mul, norm_mul, norm_pow, norm_div, norm_inv]
        have hinv_A : ‖Aj (ζ j)‖⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ hAj_low
        have hinv_z : ‖z - ζ j‖⁻¹ ≤ 2 / ‖z‖ := by
          rw [le_div_iff₀ hz_pos, inv_mul_le_iff₀ hden_pos]; linarith
        calc (‖Aj z‖ / ‖Aj (ζ j)‖) ^ 3 * ‖Gj z‖ * ‖z - ζ j‖⁻¹
            = ‖Aj z‖ ^ 3 * (‖Aj (ζ j)‖⁻¹) ^ 3 * ‖Gj z‖ * ‖z - ζ j‖⁻¹ := by
              rw [div_pow, div_eq_mul_inv, inv_pow]
          _ ≤ ((volume.real Kζj / 4 + 1) / ‖z‖) * (c₀⁻¹) ^ 3 * Real.exp 1 * (2 / ‖z‖) := by
              gcongr
              exact hGj_bd z hz_Ω
          _ = (volume.real Kζj / 4 + 1) * (c₀⁻¹) ^ 3 * Real.exp 1 * 2 / ‖z‖ ^ 2 := by
              field_simp [hz_pos.ne']
      have hpair := cauchy_residue_boundary_pairing hE (hζ j).1 hH hH_bv hK₁j_bh hK₁j_bv
        hKj_eq hKj_decay
      obtain ⟨ns1, hns1, hFp_seq, hFm_seq⟩ :=
        exists_seq_ae_tendsto_of_hasL2BoundaryValues hE hFj_bv invSucc_pos_carl tendsto_invSucc_carl
      obtain ⟨ns2, hns2, hK1p_seq, hK1m_seq⟩ :=
        exists_seq_ae_tendsto_of_hasL2BoundaryValues hE hK₁j_bv
          (fun k ↦ invSucc_pos_carl (ns1 k)) (tendsto_invSucc_carl.comp hns1.tendsto_atTop)
      have hK_bv_eq : ∀ᵐ x ∂(volume : Measure ℝ),
          K₁pj x + ((x : ℂ) - ζ j)⁻¹ = Fpj x * ((x : ℂ) - ζ j)⁻¹ ∧
          K₁mj x + ((x : ℂ) - ζ j)⁻¹ = Fmj x * ((x : ℂ) - ζ j)⁻¹ := by
        have hstep : ∀ (x : ℝ) (f_lim k1_lim : ℂ) (s : ℝ),
            Tendsto (fun k ↦ Fj ((x : ℂ) + (s * (1 / ((ns1 (ns2 k) : ℝ) + 1)) : ℂ) * I))
              atTop (𝓝 f_lim) →
            Tendsto (fun k ↦ K₁j ((x : ℂ) + (s * (1 / ((ns1 (ns2 k) : ℝ) + 1)) : ℂ) * I))
              atTop (𝓝 k1_lim) →
            k1_lim + ((x : ℂ) - ζ j)⁻¹ = f_lim * ((x : ℂ) - ζ j)⁻¹ :=
          fun x f_lim k1_lim s hFlim hK1lim ↦ by
            let zn : ℕ → ℂ := fun k ↦ (x : ℂ) + (s * (1 / ((ns1 (ns2 k) : ℝ) + 1)) : ℂ) * I
            have hxz_ne : (x : ℂ) - ζ j ≠ 0 := fun h0 ↦ by
              have := congrArg Complex.im h0; simp at this; linarith [(hζ j).1]
            have hz_lim : Tendsto zn atTop (𝓝 (x : ℂ)) := by
              have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((ns1 (ns2 k) : ℝ) + 1)) atTop (𝓝 0) :=
                tendsto_one_div_add_atTop_nhds_zero_nat.comp
                  (hns1.comp hns2).tendsto_atTop
              have h0c : Tendsto (fun k : ℕ ↦
                  (s * (1 / ((ns1 (ns2 k) : ℝ) + 1)) : ℂ) * I) atTop (𝓝 0) := by
                have h1 : Tendsto (fun k : ℕ ↦
                    ((s * (1 / ((ns1 (ns2 k) : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝 0) := by
                  have h1' := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp
                    (by simpa using h0.const_mul s)
                  rw [Complex.ofReal_zero] at h1'
                  exact h1'.congr fun k ↦ by simp [Function.comp_apply, one_div]
                have h2 : Tendsto (fun k : ℕ ↦
                    ((s * (1 / ((ns1 (ns2 k) : ℝ) + 1)) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
                  simpa using h1.mul_const I
                refine h2.congr fun k ↦ ?_; push_cast; ring
              simpa [zn] using tendsto_const_nhds.add h0c
            have hinv_lim : Tendsto (fun k : ℕ ↦ (zn k - ζ j)⁻¹)
                atTop (𝓝 (((x : ℂ) - ζ j)⁻¹)) :=
              (hz_lim.sub_const (ζ j)).inv₀ hxz_ne
            have hL := hK1lim.add hinv_lim
            have hR := hFlim.mul hinv_lim
            have hev : ∀ᶠ k in atTop,
                K₁j (zn k) + (zn k - ζ j)⁻¹ = Fj (zn k) * (zn k - ζ j)⁻¹ := by
              have hne_ev := (hz_lim.sub_const (ζ j)).eventually_ne hxz_ne
              filter_upwards [hne_ev] with k hk
              have hne : zn k ≠ ζ j := sub_ne_zero.1 hk
              dsimp [K₁j]
              rw [dslope_of_ne Fj hne, slope_def_module, smul_eq_mul, hFj_ζ]
              ring
            exact tendsto_nhds_unique (hL.congr' hev) hR
        filter_upwards [hFp_seq, hFm_seq, hK1p_seq, hK1m_seq] with x hFp hFm hK1p hK1m
        refine ⟨hstep x (Fpj x) (K₁pj x) 1 ?_ ?_, hstep x (Fmj x) (K₁mj x) (-1) ?_ ?_⟩
        · refine (hFp.comp hns2.tendsto_atTop).congr fun k ↦ ?_
          dsimp only [Function.comp_apply]; congr 1; push_cast; ring
        · refine hK1p.congr fun k ↦ ?_; congr 1; push_cast; ring
        · refine (hFm.comp hns2.tendsto_atTop).congr fun k ↦ ?_
          dsimp only [Function.comp_apply]; congr 1; push_cast; ring
        · refine hK1m.congr fun k ↦ ?_; congr 1; push_cast; ring
      have hpair' : 2 * Real.pi * Complex.I * H (ζ j) =
          ∫ x in E, (H_plus x * (Fpj x * ((x : ℂ) - ζ j)⁻¹) -
            H_minus x * (Fmj x * ((x : ℂ) - ζ j)⁻¹)) := by
        rw [hpair]
        refine integral_congr_ae ?_
        filter_upwards [hK_bv_eq.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)]
          with x hx
        rw [hx.1, hx.2]
      have hH_mem : MemLp H_plus 2 (volume.restrict E) ∧ MemLp H_minus 2 (volume.restrict E) := by
        obtain ⟨M_H, _, hHM⟩ := hH.exists_norm_le
        have hbd := hasL2BoundaryValues_ae_norm_le hE hH_bv hHM
        obtain ⟨cH, ψH, hmemH, _, hupH, hloH⟩ := (hasL2BoundaryValues_def ..).1 hH_bv
        have hHp_sm : AEStronglyMeasurable H_plus (volume.restrict E) :=
          (((aestronglyMeasurable_const.add
            (hmemH.aestronglyMeasurable.const_mul _)).add
            ((Lp.aestronglyMeasurable (hilbertTransform1D (hmemH.toLp _))).const_mul _)).congr
            (hupH.mono fun _ h ↦ h.symm)).restrict
        have hHm_sm : AEStronglyMeasurable H_minus (volume.restrict E) :=
          (((aestronglyMeasurable_const.sub
            (hmemH.aestronglyMeasurable.const_mul _)).add
            ((Lp.aestronglyMeasurable (hilbertTransform1D (hmemH.toLp _))).const_mul _)).congr
            (hloH.mono fun _ h ↦ h.symm)).restrict
        have hbdE := hbd.filter_mono (MeasureTheory.ae_mono (Measure.restrict_le_self (s := E)))
        exact ⟨MemLp.of_bound hHp_sm M_H (hbdE.mono fun _ h ↦ h.1),
          MemLp.of_bound hHm_sm M_H (hbdE.mono fun _ h ↦ h.2)⟩
      have hK_mem : MemLp (fun x : ℝ ↦ Fpj x * ((x : ℂ) - ζ j)⁻¹) 2 (volume.restrict E) ∧
          MemLp (fun x : ℝ ↦ Fmj x * ((x : ℂ) - ζ j)⁻¹) 2 (volume.restrict E) := by
        obtain ⟨M_F, hM_F, hFM⟩ := hFj_bh.exists_norm_le
        have hFbd := hasL2BoundaryValues_ae_norm_le hE hFj_bv hFM
        obtain ⟨cF, ψF, hmemF, _, hupF, hloF⟩ := (hasL2BoundaryValues_def ..).1 hFj_bv
        have hFp_sm : AEStronglyMeasurable Fpj (volume.restrict E) :=
          (((aestronglyMeasurable_const.add
            (hmemF.aestronglyMeasurable.const_mul _)).add
            ((Lp.aestronglyMeasurable (hilbertTransform1D (hmemF.toLp _))).const_mul _)).congr
            (hupF.mono fun _ h ↦ h.symm)).restrict
        have hFm_sm : AEStronglyMeasurable Fmj (volume.restrict E) :=
          (((aestronglyMeasurable_const.sub
            (hmemF.aestronglyMeasurable.const_mul _)).add
            ((Lp.aestronglyMeasurable (hilbertTransform1D (hmemF.toLp _))).const_mul _)).congr
            (hloF.mono fun _ h ↦ h.symm)).restrict
        have hinv_sm : AEStronglyMeasurable (fun x : ℝ ↦ ((x : ℂ) - ζ j)⁻¹) (volume.restrict E) :=
          (Complex.continuous_ofReal.measurable.sub measurable_const).inv.aestronglyMeasurable
        have hdist_lo : ∀ x : ℝ, (ζ j).im ≤ ‖(x : ℂ) - ζ j‖ := fun x ↦ by
          simpa [Complex.sub_im, abs_of_pos (hζ j).1] using Complex.abs_im_le_norm ((x : ℂ) - ζ j)
        refine ⟨MemLp.of_bound (hFp_sm.mul hinv_sm) (M_F * (ζ j).im⁻¹) ?_,
          MemLp.of_bound (hFm_sm.mul hinv_sm) (M_F * (ζ j).im⁻¹) ?_⟩
        · filter_upwards [hFbd.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)]
            with x hx
          rw [norm_mul, norm_inv]
          exact mul_le_mul hx.1 (inv_anti₀ (hζ j).1 (hdist_lo x))
            (inv_nonneg.2 (norm_nonneg _)) hM_F
        · filter_upwards [hFbd.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)]
            with x hx
          rw [norm_mul, norm_inv]
          exact mul_le_mul hx.2 (inv_anti₀ (hζ j).1 (hdist_lo x))
            (inv_nonneg.2 (norm_nonneg _)) hM_F
      refine ⟨fun x ↦ Fpj x * ((x : ℂ) - ζ j)⁻¹, fun x ↦ Fmj x * ((x : ℂ) - ζ j)⁻¹, hpair',
        (hK_mem.1.integrable_mul hH_mem.1).congr (.of_forall fun _ ↦ mul_comm _ _),
        (hK_mem.2.integrable_mul hH_mem.2).congr (.of_forall fun _ ↦ mul_comm _ _), ?_⟩
      filter_upwards [hAj_cube.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self), hGj_ae]
        with x hAc hG
      have hpt : ∀ (a_v g_v : ℂ),
          ‖a_v‖ ^ 3 / ‖(x : ℂ) - ζ j‖ ≤
            C₃ * ((ζ j).im / ‖(x : ℂ) - ζ j‖) ^ 2 * poissonKernelUHP (ζ j) x →
          ‖g_v‖ ≤ Real.exp (1 - α * shiftedPoissonPotential (μPref j) (ζ j) x) →
          ‖(a_v / Aj (ζ j)) ^ 3 * g_v * ((x : ℂ) - ζ j)⁻¹‖ ≤
            (Real.exp 1 * C₃ / c₀ ^ 3) * ((ζ j).im / ‖(x : ℂ) - ζ j‖) ^ 2 *
              poissonKernelUHP (ζ j) x *
              Real.exp (-α * shiftedPoissonPotential (μPref j) (ζ j) x) := fun a_v g_v h1 h2 ↦ by
        rw [norm_mul, norm_mul, norm_pow, norm_div, norm_inv, div_pow]
        have hrearr : ‖a_v‖ ^ 3 / ‖Aj (ζ j)‖ ^ 3 * ‖g_v‖ * ‖(x : ℂ) - ζ j‖⁻¹ =
            (‖a_v‖ ^ 3 / ‖(x : ℂ) - ζ j‖) * (‖Aj (ζ j)‖ ^ 3)⁻¹ * ‖g_v‖ := by ring
        rw [hrearr]
        have hinv3 : (‖Aj (ζ j)‖ ^ 3)⁻¹ ≤ (c₀ ^ 3)⁻¹ :=
          inv_anti₀ (pow_pos hc₀ 3) (pow_le_pow_left₀ hc₀.le hAj_low 3)
        have hexp_split : Real.exp (1 - α * shiftedPoissonPotential (μPref j) (ζ j) x) =
            Real.exp 1 * Real.exp (-α * shiftedPoissonPotential (μPref j) (ζ j) x) := by
          rw [← Real.exp_add]; congr 1; ring
        have hC3_nn : 0 ≤ C₃ * ((ζ j).im / ‖(x : ℂ) - ζ j‖) ^ 2 * poissonKernelUHP (ζ j) x :=
          mul_nonneg (mul_nonneg hC₃.le (sq_nonneg _)) (poissonKernelUHP_nonneg (hζ j).1 x)
        calc (‖a_v‖ ^ 3 / ‖(x : ℂ) - ζ j‖) * (‖Aj (ζ j)‖ ^ 3)⁻¹ * ‖g_v‖
            ≤ (C₃ * ((ζ j).im / ‖(x : ℂ) - ζ j‖) ^ 2 * poissonKernelUHP (ζ j) x) *
                (c₀ ^ 3)⁻¹ *
                (Real.exp 1 * Real.exp (-α * shiftedPoissonPotential (μPref j) (ζ j) x)) := by
              rw [← hexp_split]
              gcongr
          _ = (Real.exp 1 * C₃ / c₀ ^ 3) * ((ζ j).im / ‖(x : ℂ) - ζ j‖) ^ 2 *
                poissonKernelUHP (ζ j) x *
                Real.exp (-α * shiftedPoissonPotential (μPref j) (ζ j) x) := by ring
      exact ⟨hpt (Apj x) (Gpj x) hAc.1 hG.1, hpt (Amj x) (Gmj x) hAc.2 hG.2⟩
  choose Kp Km hpair hKp_int hKm_int hK_ae using hper_j
  have hsum_bd : ∀ x : ℝ,
      ∑ j : Fin m, c j * ((Real.exp 1 * C₃ / c₀ ^ 3) * ((ζ j).im / ‖(x : ℂ) - ζ j‖) ^ 2 *
        poissonKernelUHP (ζ j) x * Real.exp (-α * shiftedPoissonPotential (μPref j) (ζ j) x)) ≤
      (2 * Real.pi * C_disc) * M := fun x ↦ by
    have hratio : ∀ j : Fin m, 0 < (ζ j).im / ‖(x : ℂ) - ζ j‖ ∧
        (ζ j).im / ‖(x : ℂ) - ζ j‖ ≤ 1 := fun j ↦ by
      have hdist : (ζ j).im ≤ ‖(x : ℂ) - ζ j‖ := by
        simpa [Complex.sub_im, abs_of_pos (hζ j).1] using Complex.abs_im_le_norm ((x : ℂ) - ζ j)
      have hpos : 0 < ‖(x : ℂ) - ζ j‖ := lt_of_lt_of_le (hζ j).1 hdist
      exact ⟨div_pos (hζ j).1 hpos, (div_le_one hpos).2 hdist⟩
    choose r_of hr_lo hr_hi using fun j : Fin m ↦ exists_dyadic_shell (hratio j).1 (hratio j).2
    let R_max : ℕ := (Finset.univ.image r_of).sup id + 1
    have hr_mem : ∀ j ∈ (Finset.univ : Finset (Fin m)), r_of j ∈ Finset.range R_max := fun j _ ↦ by
      rw [Finset.mem_range]
      have hle : r_of j ≤ (Finset.univ.image r_of).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem r_of (Finset.mem_univ j))
      omega
    let term : Fin m → ℝ := fun j ↦
      c j * (((ζ j).im / ‖(x : ℂ) - ζ j‖) ^ 2 * poissonKernelUHP (ζ j) x *
        Real.exp (-α * shiftedPoissonPotential (μPref j) (ζ j) x))
    have hfactor : ∑ j : Fin m, c j * ((Real.exp 1 * C₃ / c₀ ^ 3) *
          ((ζ j).im / ‖(x : ℂ) - ζ j‖) ^ 2 * poissonKernelUHP (ζ j) x *
          Real.exp (-α * shiftedPoissonPotential (μPref j) (ζ j) x)) =
        (Real.exp 1 * C₃ / c₀ ^ 3) * ∑ j : Fin m, term j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [term]; ring
    rw [hfactor]
    have hshell : ∀ r ∈ Finset.range R_max,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ r_of j = r), term j ≤
          (8 / α) * (1 / 2 : ℝ) ^ r := fun r _ ↦ by
      set B_r : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ r_of j = r)
      set lam : ℝ := α * (1 / 2 : ℝ) ^ (r + 3)
      have hlam : 0 < lam := by positivity
      let a : ℕ → ℝ := fun i ↦
        if hi : i < m then
          if ⟨i, hi⟩ ∈ B_r then c ⟨i, hi⟩ * poissonKernelUHP (ζ ⟨i, hi⟩) x else 0
        else 0
      have ha_nn : ∀ i : ℕ, 0 ≤ a i := fun i ↦ by
        dsimp [a]; split_ifs
        · exact mul_nonneg (hc_nn _) (poissonKernelUHP_nonneg (hζ _).1 x)
        · exact le_rfl
        · exact le_rfl
      have hΦ_ge : ∀ j ∈ B_r,
          (1 / 2 : ℝ) ^ (r + 3) * ∑ i ∈ Finset.range (j.1 + 1), a i ≤
            shiftedPoissonPotential (μPref j) (ζ j) x := fun j hj ↦ by
        rw [shiftedPoissonPotential_discrete (sPref j) ζ c (fun k _ ↦ hc_nn k) (ζ j) x]
        have hsub : B_r.filter (fun k : Fin m ↦ k.1 ≤ j.1) ⊆ sPref j := fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sPref] at hk ⊢; exact hk.2
        have hsum_a : ∑ i ∈ Finset.range (j.1 + 1), a i =
            ∑ k ∈ B_r.filter (fun k : Fin m ↦ k.1 ≤ j.1), c k * poissonKernelUHP (ζ k) x := by
          have hfin : ∑ i ∈ Finset.range (j.1 + 1), a i =
              ∑ k ∈ sPref j, if k ∈ B_r then c k * poissonKernelUHP (ζ k) x else 0 := by
            refine Finset.sum_bij (fun i hi ↦ ⟨i, by
              have : i < j.1 + 1 := Finset.mem_range.1 hi; omega⟩) ?_ ?_ ?_ ?_
            · intro i hi
              simp only [sPref, Finset.mem_filter, Finset.mem_univ, true_and]
              have : i < j.1 + 1 := Finset.mem_range.1 hi; omega
            · intro i₁ _ i₂ _ heq; exact congrArg Fin.val heq
            · intro k hk
              simp only [sPref, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact ⟨k.1, Finset.mem_range.2 (by omega), rfl⟩
            · intro i hi
              have hi_lt : i < m := by have := Finset.mem_range.1 hi; omega
              simp [a, hi_lt]
          rw [hfin, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext k; simp [sPref, and_comm]
        rw [hsum_a, Finset.mul_sum]
        calc ∑ k ∈ B_r.filter (fun k : Fin m ↦ k.1 ≤ j.1),
              (1 / 2 : ℝ) ^ (r + 3) * (c k * poissonKernelUHP (ζ k) x)
            ≤ ∑ k ∈ B_r.filter (fun k : Fin m ↦ k.1 ≤ j.1),
                c k * (((ζ j).im / (‖ζ k - ζ j‖ + (ζ j).im)) * poissonKernelUHP (ζ k) x) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkB : k ∈ B_r := (Finset.mem_filter.1 hk).1
              have hkj : k ≤ j := (Finset.mem_filter.1 hk).2
              have hkr : r_of k = r := (Finset.mem_filter.1 hkB).2
              have hjr : r_of j = r := (Finset.mem_filter.1 hj).2
              have hxk : ‖(x : ℂ) - ζ k‖ ≤ 2 ^ (r + 1) * (ζ k).im := by
                have h1 := hr_lo k; rw [hkr, one_div_pow] at h1
                have hpos : 0 < ‖(x : ℂ) - ζ k‖ :=
                  lt_of_lt_of_le (hζ k).1 (by
                    simpa [Complex.sub_im, abs_of_pos (hζ k).1] using
                      Complex.abs_im_le_norm ((x : ℂ) - ζ k))
                rw [div_lt_div_iff₀ (by positivity) hpos] at h1
                linarith
              have hxj : ‖(x : ℂ) - ζ j‖ ≤ 2 ^ (r + 1) * (ζ j).im := by
                have h1 := hr_lo j; rw [hjr, one_div_pow] at h1
                have hpos : 0 < ‖(x : ℂ) - ζ j‖ :=
                  lt_of_lt_of_le (hζ j).1 (by
                    simpa [Complex.sub_im, abs_of_pos (hζ j).1] using
                      Complex.abs_im_le_norm ((x : ℂ) - ζ j))
                rw [div_lt_div_iff₀ (by positivity) hpos] at h1
                linarith
              have him_le : (ζ k).im ≤ (ζ j).im := hmono k j hkj
              have hdist_kj : ‖ζ k - ζ j‖ ≤ 2 ^ (r + 2) * (ζ j).im := by
                have htri : ‖ζ k - ζ j‖ ≤ ‖(x : ℂ) - ζ k‖ + ‖(x : ℂ) - ζ j‖ := by
                  have h1 : ζ k - ζ j = -((x : ℂ) - ζ k) + ((x : ℂ) - ζ j) := by ring
                  rw [h1]; exact (norm_add_le _ _).trans (by rw [norm_neg])
                have h2 : (2 : ℝ) ^ (r + 1) * (ζ k).im ≤ 2 ^ (r + 1) * (ζ j).im := by gcongr
                have hpow : (2 : ℝ) ^ (r + 2) = 2 * 2 ^ (r + 1) := by ring
                rw [hpow]; linarith
              have hfrac : (1 / 2 : ℝ) ^ (r + 3) ≤ (ζ j).im / (‖ζ k - ζ j‖ + (ζ j).im) := by
                rw [one_div_pow,
                  div_le_div_iff₀ (by positivity) (by have := (hζ j).1; positivity)]
                have hpow : (2 : ℝ) ^ (r + 3) = 2 * 2 ^ (r + 2) := by ring
                have h1le : (1 : ℝ) ≤ 2 ^ (r + 2) := one_le_pow₀ (by norm_num)
                nlinarith [(hζ j).1]
              have hnn : 0 ≤ c k * poissonKernelUHP (ζ k) x :=
                mul_nonneg (hc_nn k) (poissonKernelUHP_nonneg (hζ k).1 x)
              have heq1 : (1 / 2 : ℝ) ^ (r + 3) * (c k * poissonKernelUHP (ζ k) x) =
                  (c k * poissonKernelUHP (ζ k) x) * (1 / 2 : ℝ) ^ (r + 3) := by ring
              have heq2 : c k * (((ζ j).im / (‖ζ k - ζ j‖ + (ζ j).im)) *
                    poissonKernelUHP (ζ k) x) =
                  (c k * poissonKernelUHP (ζ k) x) * ((ζ j).im / (‖ζ k - ζ j‖ + (ζ j).im)) := by
                ring
              rw [heq1, heq2]
              exact mul_le_mul_of_nonneg_left hfrac hnn
          _ ≤ ∑ k ∈ sPref j,
                c k * (((ζ j).im / (‖ζ k - ζ j‖ + (ζ j).im)) * poissonKernelUHP (ζ k) x) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
                mul_nonneg (hc_nn k) (mul_nonneg (div_nonneg (hζ j).1.le (by
                  have := (hζ j).1; positivity)) (poissonKernelUHP_nonneg (hζ k).1 x))
      have htele := finset_sum_mul_exp_neg_prefix_le m a hlam
      have hBr_le : ∑ j ∈ B_r, term j ≤
          ((1 / 2 : ℝ) ^ r) ^ 2 *
            ∑ i ∈ Finset.range m, a i * Real.exp (-lam * ∑ k ∈ Finset.range (i + 1), a k) := by
        have hbij : ∑ j ∈ B_r, c j * poissonKernelUHP (ζ j) x *
              Real.exp (-lam * ∑ k ∈ Finset.range (j.1 + 1), a k) =
            ∑ i ∈ Finset.range m, a i * Real.exp (-lam * ∑ k ∈ Finset.range (i + 1), a k) := by
          rw [← Fin.sum_univ_eq_sum_range]
          have h1 : ∑ j : Fin m, a j.1 * Real.exp (-lam * ∑ k ∈ Finset.range (j.1 + 1), a k) =
              ∑ j ∈ B_r, a j.1 * Real.exp (-lam * ∑ k ∈ Finset.range (j.1 + 1), a k) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjB ↦ ?_
            simp [a, j.2, hjB]
          rw [h1]
          refine Finset.sum_congr rfl fun j hjB ↦ ?_
          simp [a, j.2, hjB]
        rw [← hbij, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hjB ↦ ?_
        have hjr : r_of j = r := (Finset.mem_filter.1 hjB).2
        have hrat_sq : ((ζ j).im / ‖(x : ℂ) - ζ j‖) ^ 2 ≤ ((1 / 2 : ℝ) ^ r) ^ 2 :=
          pow_le_pow_left₀ (hratio j).1.le (by rw [← hjr]; exact hr_hi j) 2
        have hexp_le : Real.exp (-α * shiftedPoissonPotential (μPref j) (ζ j) x) ≤
            Real.exp (-lam * ∑ k ∈ Finset.range (j.1 + 1), a k) := by
          refine Real.exp_le_exp.2 ?_
          have h1 := hΦ_ge j hjB
          dsimp [lam]
          nlinarith
        dsimp [term]
        have hnn_cp : 0 ≤ c j * poissonKernelUHP (ζ j) x :=
          mul_nonneg (hc_nn j) (poissonKernelUHP_nonneg (hζ j).1 x)
        calc c j * (((ζ j).im / ‖(x : ℂ) - ζ j‖) ^ 2 * poissonKernelUHP (ζ j) x *
              Real.exp (-α * shiftedPoissonPotential (μPref j) (ζ j) x))
            = ((ζ j).im / ‖(x : ℂ) - ζ j‖) ^ 2 * (c j * poissonKernelUHP (ζ j) x) *
                Real.exp (-α * shiftedPoissonPotential (μPref j) (ζ j) x) := by ring
          _ ≤ ((1 / 2 : ℝ) ^ r) ^ 2 * (c j * poissonKernelUHP (ζ j) x) *
                Real.exp (-lam * ∑ k ∈ Finset.range (j.1 + 1), a k) := by gcongr
          _ = ((1 / 2 : ℝ) ^ r) ^ 2 * (c j * poissonKernelUHP (ζ j) x *
                Real.exp (-lam * ∑ k ∈ Finset.range (j.1 + 1), a k)) := by ring
      calc ∑ j ∈ B_r, term j
          ≤ ((1 / 2 : ℝ) ^ r) ^ 2 * (1 / lam) :=
            hBr_le.trans (mul_le_mul_of_nonneg_left htele (by positivity))
        _ = (8 / α) * (1 / 2 : ℝ) ^ r := by
            dsimp [lam]
            rw [pow_add]
            field_simp [hα.ne']
            ring
    have hsum_term : ∑ j : Fin m, term j ≤ 16 / α := by
      rw [← Finset.sum_fiberwise_of_maps_to hr_mem]
      calc ∑ r ∈ Finset.range R_max, ∑ j ∈ Finset.univ.filter (fun j ↦ r_of j = r), term j
          ≤ ∑ r ∈ Finset.range R_max, (8 / α) * (1 / 2 : ℝ) ^ r := Finset.sum_le_sum hshell
        _ = (8 / α) * ∑ r ∈ Finset.range R_max, (1 / 2 : ℝ) ^ r := (Finset.mul_sum _ _ _).symm
        _ ≤ (8 / α) * 2 := mul_le_mul_of_nonneg_left (sum_geom_half_le R_max) (by positivity)
        _ = 16 / α := by ring
    calc (Real.exp 1 * C₃ / c₀ ^ 3) * ∑ j : Fin m, term j
        ≤ (Real.exp 1 * C₃ / c₀ ^ 3) * (16 / α) :=
          mul_le_mul_of_nonneg_left hsum_term (by positivity)
      _ = (2 * Real.pi * C_disc) * M := by
          dsimp [C_disc, α]; field_simp [Real.pi_ne_zero, hc₀.ne', hCB.ne', hM.ne']
  have hH_int_norm : IntegrableOn (fun x : ℝ ↦ ‖H_plus x‖) E volume ∧
      IntegrableOn (fun x : ℝ ↦ ‖H_minus x‖) E volume := by
    obtain ⟨M_H, _, hHM⟩ := hH.exists_norm_le
    have hbd := hasL2BoundaryValues_ae_norm_le hE hH_bv hHM
    obtain ⟨cH, ψH, hmemH, _, hupH, hloH⟩ := (hasL2BoundaryValues_def ..).1 hH_bv
    have hHp_sm : AEStronglyMeasurable H_plus (volume.restrict E) :=
      (((aestronglyMeasurable_const.add
        (hmemH.aestronglyMeasurable.const_mul _)).add
        ((Lp.aestronglyMeasurable (hilbertTransform1D (hmemH.toLp _))).const_mul _)).congr
        (hupH.mono fun _ h ↦ h.symm)).restrict
    have hHm_sm : AEStronglyMeasurable H_minus (volume.restrict E) :=
      (((aestronglyMeasurable_const.sub
        (hmemH.aestronglyMeasurable.const_mul _)).add
        ((Lp.aestronglyMeasurable (hilbertTransform1D (hmemH.toLp _))).const_mul _)).congr
        (hloH.mono fun _ h ↦ h.symm)).restrict
    exact ⟨(MemLp.of_bound hHp_sm M_H
        (hbd.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self) |>.mono fun _ h ↦ h.1)
        |>.integrable one_le_two).norm,
      (MemLp.of_bound hHm_sm M_H
        (hbd.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self) |>.mono fun _ h ↦ h.2)
        |>.integrable one_le_two).norm⟩
  have h2pi_sum : 2 * Real.pi * ∑ j : Fin m, c j * ‖H (ζ j)‖ ≤
      (2 * Real.pi * C_disc) * M * ((∫ x in E, ‖H_plus x‖) + ∫ x in E, ‖H_minus x‖) := by
    have hterm_le : ∀ j : Fin m, 2 * Real.pi * (c j * ‖H (ζ j)‖) ≤
        (∫ x in E, ‖H_plus x‖ * (c j * ‖Kp j x‖)) + ∫ x in E, ‖H_minus x‖ * (c j * ‖Km j x‖) :=
      fun j ↦ by
        have hnorm : 2 * Real.pi * ‖H (ζ j)‖ =
            ‖∫ x in E, (H_plus x * Kp j x - H_minus x * Km j x)‖ := by
          rw [← hpair j, norm_mul, norm_mul, norm_mul, norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
        have h1 : 2 * Real.pi * ‖H (ζ j)‖ ≤
            (∫ x in E, ‖H_plus x‖ * ‖Kp j x‖) + ∫ x in E, ‖H_minus x‖ * ‖Km j x‖ := by
          rw [hnorm, ← integral_add ((hKp_int j).norm.congr (.of_forall fun _ ↦ norm_mul _ _))
            ((hKm_int j).norm.congr (.of_forall fun _ ↦ norm_mul _ _))]
          refine (norm_integral_le_integral_norm _).trans ?_
          refine integral_mono_ae ((hKp_int j).sub (hKm_int j)).norm
            (((hKp_int j).norm.congr (.of_forall fun _ ↦ norm_mul _ _)).add
              ((hKm_int j).norm.congr (.of_forall fun _ ↦ norm_mul _ _)))
            (.of_forall fun x ↦ ?_)
          dsimp only [Pi.add_apply]
          exact (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
        have h2 := mul_le_mul_of_nonneg_left h1 (hc_nn j)
        have hl : c j * (2 * Real.pi * ‖H (ζ j)‖) = 2 * Real.pi * (c j * ‖H (ζ j)‖) := by ring
        have hr1 : c j * ∫ x in E, ‖H_plus x‖ * ‖Kp j x‖ =
            ∫ x in E, ‖H_plus x‖ * (c j * ‖Kp j x‖) := by
          rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
        have hr2 : c j * ∫ x in E, ‖H_minus x‖ * ‖Km j x‖ =
            ∫ x in E, ‖H_minus x‖ * (c j * ‖Km j x‖) := by
          rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
        linarith
    have hKp_int' : ∀ j : Fin m,
        IntegrableOn (fun x : ℝ ↦ ‖H_plus x‖ * (c j * ‖Kp j x‖)) E volume := fun j ↦
      (((hKp_int j).norm.congr (.of_forall fun _ ↦ norm_mul _ _)).const_mul (c j)).congr
        (.of_forall fun _ ↦ by ring)
    have hKm_int' : ∀ j : Fin m,
        IntegrableOn (fun x : ℝ ↦ ‖H_minus x‖ * (c j * ‖Km j x‖)) E volume := fun j ↦
      (((hKm_int j).norm.congr (.of_forall fun _ ↦ norm_mul _ _)).const_mul (c j)).congr
        (.of_forall fun _ ↦ by ring)
    have hK_all_ae : ∀ᵐ x ∂(volume.restrict E), ∀ j : Fin m,
        ‖Kp j x‖ ≤ (Real.exp 1 * C₃ / c₀ ^ 3) * ((ζ j).im / ‖(x : ℂ) - ζ j‖) ^ 2 *
          poissonKernelUHP (ζ j) x * Real.exp (-α * shiftedPoissonPotential (μPref j) (ζ j) x) ∧
        ‖Km j x‖ ≤ (Real.exp 1 * C₃ / c₀ ^ 3) * ((ζ j).im / ‖(x : ℂ) - ζ j‖) ^ 2 *
          poissonKernelUHP (ζ j) x * Real.exp (-α * shiftedPoissonPotential (μPref j) (ζ j) x) :=
      ae_all_iff.2 hK_ae
    have hint_sum : ∀ (f : Fin m → ℝ → ℝ), (∀ j : Fin m, IntegrableOn (f j) E volume) →
        IntegrableOn (fun x : ℝ ↦ ∑ j : Fin m, f j x) E volume ∧
          (∑ j : Fin m, ∫ x in E, f j x) = ∫ x in E, ∑ j : Fin m, f j x := fun f hf ↦ by
      have hgen : ∀ s : Finset (Fin m),
          IntegrableOn (fun x : ℝ ↦ ∑ j ∈ s, f j x) E volume ∧
            (∑ j ∈ s, ∫ x in E, f j x) = ∫ x in E, ∑ j ∈ s, f j x := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact ⟨(hf a).add ih.1, by rw [integral_add (hf a) ih.1, ih.2]⟩
      exact hgen Finset.univ
    have hKp_sum := hint_sum (fun j x ↦ ‖H_plus x‖ * (c j * ‖Kp j x‖)) hKp_int'
    have hKm_sum := hint_sum (fun j x ↦ ‖H_minus x‖ * (c j * ‖Km j x‖)) hKm_int'
    rw [Finset.mul_sum]
    calc ∑ j : Fin m, 2 * Real.pi * (c j * ‖H (ζ j)‖)
        ≤ ∑ j : Fin m, ((∫ x in E, ‖H_plus x‖ * (c j * ‖Kp j x‖)) +
            ∫ x in E, ‖H_minus x‖ * (c j * ‖Km j x‖)) := Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = (∫ x in E, ∑ j : Fin m, ‖H_plus x‖ * (c j * ‖Kp j x‖)) +
            ∫ x in E, ∑ j : Fin m, ‖H_minus x‖ * (c j * ‖Km j x‖) := by
          rw [Finset.sum_add_distrib, hKp_sum.2, hKm_sum.2]
      _ ≤ (∫ x in E, ((2 * Real.pi * C_disc) * M) * ‖H_plus x‖) +
            ∫ x in E, ((2 * Real.pi * C_disc) * M) * ‖H_minus x‖ := by
          refine add_le_add ?_ ?_
          · refine integral_mono_ae hKp_sum.1 (hH_int_norm.1.const_mul _) ?_
            filter_upwards [hK_all_ae] with x hx
            rw [← Finset.mul_sum, mul_comm ((2 * Real.pi * C_disc) * M)]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact (Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hx j).1 (hc_nn j)).trans (hsum_bd x)
          · refine integral_mono_ae hKm_sum.1 (hH_int_norm.2.const_mul _) ?_
            filter_upwards [hK_all_ae] with x hx
            rw [← Finset.mul_sum, mul_comm ((2 * Real.pi * C_disc) * M)]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact (Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hx j).2 (hc_nn j)).trans (hsum_bd x)
      _ = (2 * Real.pi * C_disc) * M * ((∫ x in E, ‖H_plus x‖) + ∫ x in E, ‖H_minus x‖) := by
          rw [integral_const_mul, integral_const_mul]; ring
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  exact le_of_mul_le_mul_left (by linarith) h2pi_pos

/-! ### Section 3: Grid approximation and general Carleson embedding -/

private lemma partition_Icc_disjoint_union {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    let step : ℝ := (b - a) / (N : ℝ)
    let I : Fin N → Set ℝ := fun i ↦
      if i.1 + 1 = N then Set.Icc (a + (i.1 : ℝ) * step) (a + ((i.1 : ℝ) + 1) * step)
      else Set.Ico (a + (i.1 : ℝ) * step) (a + ((i.1 : ℝ) + 1) * step)
    (∀ i : Fin N, MeasurableSet (I i)) ∧
    Pairwise (Disjoint on I) ∧
    (⋃ i : Fin N, I i) = Set.Icc a b ∧
    (∀ i : Fin N, ∀ x ∈ I i, ∀ y ∈ I i, |x - y| ≤ step) := by
  intro step I
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hstep_pos : 0 < step := div_pos (sub_pos.2 hab) hN_pos
  have hN_step : a + (N : ℝ) * step = b := by
    dsimp [step]; field_simp [hN_pos.ne']; ring
  refine ⟨fun i ↦ by dsimp [I]; split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico],
    ?_, ?_, ?_⟩
  · intro i j hij
    have hlt : ∀ p q : Fin N, p.1 < q.1 → Disjoint (I p) (I q) := fun p q hpq ↦ by
      have hp_ne : p.1 + 1 ≠ N := by omega
      have hle : (p.1 : ℝ) + 1 ≤ (q.1 : ℝ) := by exact_mod_cast hpq
      rw [Set.disjoint_left]
      intro x hxp hxq
      dsimp [I] at hxp hxq
      simp only [hp_ne, ↓reduceIte] at hxp
      have hxq_lo : a + (q.1 : ℝ) * step ≤ x := by split_ifs at hxq <;> exact hxq.1
      have hmid : a + ((p.1 : ℝ) + 1) * step ≤ a + (q.1 : ℝ) * step := by nlinarith
      linarith [hxp.2]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  · ext x
    simp only [Set.mem_iUnion, Set.mem_Icc]
    constructor
    · rintro ⟨i, hxi⟩
      dsimp [I] at hxi
      have hlo : a + (i.1 : ℝ) * step ≤ x := by split_ifs at hxi <;> exact hxi.1
      have hhi : x ≤ a + ((i.1 : ℝ) + 1) * step := by
        split_ifs at hxi <;> [exact hxi.2; exact hxi.2.le]
      have hi1 : ((i.1 : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast i.2
      exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) i.1], by nlinarith⟩
    · rintro ⟨hax, hxb⟩
      by_cases htop : x = b
      · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_⟩
        have hlast : N - 1 + 1 = N := Nat.sub_add_cancel hN
        dsimp [I]; simp only [hlast, ↓reduceIte]
        have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hlast
        refine ⟨?_, ?_⟩
        · rw [htop, ← hN_step, ← hcast]; nlinarith
        · rw [htop, hcast, hN_step]
      · have hxlt : x < b := lt_of_le_of_ne hxb htop
        let k : ℕ := Nat.floor ((x - a) / step)
        have hk_lt : k < N := by
          have h1 : (x - a) / step < (N : ℝ) := by
            rw [div_lt_iff₀ hstep_pos]
            have : (N : ℝ) * step = b - a := by linarith
            linarith
          exact (Nat.floor_lt (div_nonneg (by linarith) hstep_pos.le)).2 h1
        refine ⟨⟨k, hk_lt⟩, ?_⟩
        have hk_lo : a + (k : ℝ) * step ≤ x := by
          have := Nat.floor_le (div_nonneg (by linarith : 0 ≤ x - a) hstep_pos.le)
          rw [le_div_iff₀ hstep_pos] at this; linarith
        have hk_hi : x < a + ((k : ℝ) + 1) * step := by
          have := Nat.lt_floor_add_one ((x - a) / step)
          rw [div_lt_iff₀ hstep_pos] at this; linarith
        dsimp [I]; split_ifs
        · exact ⟨hk_lo, hk_hi.le⟩
        · exact ⟨hk_lo, hk_hi⟩
  · intro i x hx y hy
    dsimp [I] at hx hy
    have hxlo : a + (i.1 : ℝ) * step ≤ x := by split_ifs at hx <;> exact hx.1
    have hxhi : x ≤ a + ((i.1 : ℝ) + 1) * step := by
      split_ifs at hx <;> [exact hx.2; exact hx.2.le]
    have hylo : a + (i.1 : ℝ) * step ≤ y := by split_ifs at hy <;> exact hy.1
    have hyhi : y ≤ a + ((i.1 : ℝ) + 1) * step := by
      split_ifs at hy <;> [exact hy.2; exact hy.2.le]
    rw [abs_le]; constructor <;> linarith

private lemma measure_eq_zero_of_isCarlesonMeasureUHP_zero {μ : Measure ℂ}
    (hCarl : IsCarlesonMeasureUHP μ 0) : μ = 0 := by
  rw [isCarlesonMeasureUHP_def] at hCarl
  rw [← Measure.measure_univ_eq_zero]
  have huniv : (Set.univ : Set ℂ) = {z : ℂ | z.im ≤ 0} ∪ {z : ℂ | 0 < z.im} := by
    ext z; simp [le_or_gt]
  have hpos_sub : {z : ℂ | 0 < z.im} ⊆ ⋃ n : ℕ, carlesonTent (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    intro z hz
    simp only [Set.mem_iUnion, carlesonTent_def]
    obtain ⟨n, hn⟩ := exists_nat_gt (max |z.re| z.im)
    refine ⟨n, ?_, ?_, hz, ?_⟩
    · have h1 : |z.re| ≤ (n : ℝ) + 1 := by linarith [le_max_left |z.re| z.im]
      linarith [(abs_le.1 h1).1]
    · have h1 : |z.re| ≤ (n : ℝ) + 1 := by linarith [le_max_left |z.re| z.im]
      linarith [(abs_le.1 h1).2]
    · linarith [le_max_right |z.re| z.im]
  have hpos_zero : μ {z : ℂ | 0 < z.im} = 0 := by
    refine measure_mono_null hpos_sub (measure_iUnion_null fun n ↦ ?_)
    have hlt : -((n : ℝ) + 1) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle := hCarl.2.2 _ _ hlt
    rw [zero_mul, ENNReal.ofReal_zero] at hle
    exact le_antisymm hle zero_le
  rw [huniv]
  exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hCarl.2.1, hpos_zero, add_zero]))
    zero_le

public section

/-- **Denjoy Carleson Embedding Theorem**: for every $0 < \varepsilon_1 < 1$, there exists a
constant $C(\varepsilon_1) > 0$ such that for every compact set $E \subset \mathbb{R}$ with
$|E| > 0$, every finite Carleson measure $\mu$ on $\mathbb{C}_+$ with constant $M$ supported
$\mu$-a.e. on $\{w \in \mathbb{C}_+ : \omega(E, w) \ge \varepsilon_1\}$, and every
$H \in H^\infty(\mathbb{C} \setminus E)$ with $L^2$ boundary traces $H_\pm$,
$$\int_{\mathbb{C}} \|H(w)\|\,d\mu(w)
  \le C(\varepsilon_1)\,M \left(\int_E \|H_+(x)\|\,dx + \int_E \|H_-(x)\|\,dx\right).$$ -/
theorem denjoy_carleson_embedding {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Set ℝ), IsCompact E → 0 < volume E →
        ∀ (μ : Measure ℂ) (M : ℝ), IsFiniteMeasure μ → IsCarlesonMeasureUHP μ M →
          (∀ᵐ w ∂μ, 0 < w.im ∧ ε₁ ≤ harmonicMeasureUHP E w) →
          ∀ (H : ℂ → ℂ) (H_plus H_minus : ℝ → ℂ),
            IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H →
            HasL2BoundaryValues E H H_plus H_minus →
            ∫ w, ‖H w‖ ∂μ ≤
              C * M * ((∫ x in E, ‖H_plus x‖) + ∫ x in E, ‖H_minus x‖) := by
  obtain ⟨C_disc, hC_disc, hdisc⟩ := denjoy_carleson_embedding_discrete hε₁ hε₁_lt
  refine ⟨3 * C_disc, by positivity, ?_⟩
  intro E hE hE_pos μ M hμ_fin hCarl hμ_ae H H_plus H_minus hH hH_bv
  have hM_nn : 0 ≤ M := ((isCarlesonMeasureUHP_def μ M).1 hCarl).1
  by_cases hM0 : M = 0
  · subst hM0
    rw [measure_eq_zero_of_isCarlesonMeasureUHP_zero hCarl, integral_zero_measure, mul_zero,
      zero_mul]
  have hM : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
  let K : ℝ → Set ℂ := fun R ↦ {z : ℂ | -R ≤ z.re ∧ z.re ≤ R ∧ 1 / R ≤ z.im ∧ z.im ≤ R}
  have hK_compact : ∀ {R : ℝ}, 1 ≤ R → IsCompact (K R) := fun {R} _ ↦ by
    have hpre : K R = Complex.equivRealProdCLM ⁻¹' (Set.Icc (-R) R ×ˢ Set.Icc (1 / R) R) := by
      ext z; simp [K, Complex.equivRealProdCLM_apply]; tauto
    rw [hpre]
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2
      (isCompact_Icc.prod isCompact_Icc)
  have hK_sub : ∀ {R : ℝ}, 1 ≤ R → K R ⊆ (Complex.ofReal '' E)ᶜ := fun {R} hR z hz ↦ by
    rintro ⟨t, _, rfl⟩
    have : 0 < (1 : ℝ) / R := by positivity
    have h1 := hz.2.2.1; simp at h1; linarith
  have hstrip_le : ∀ {R : ℝ}, 1 < R →
      ∫ w in K R, ‖H w‖ ∂μ ≤
        (3 * C_disc) * M * ((∫ x in E, ‖H_plus x‖) + ∫ x in E, ‖H_minus x‖) := fun {R} hR ↦ by
    have hR_ge : 1 ≤ R := hR.le
    have hR_pos : 0 < R := by linarith
    have hKR_comp : IsCompact (K R) := hK_compact hR_ge
    have hH_norm_cont : ContinuousOn (fun w : ℂ ↦ ‖H w‖) (K R) :=
      (hH.differentiableOn.continuousOn.mono (hK_sub hR_ge)).norm
    have hH_unif := hKR_comp.uniformContinuousOn_of_continuous hH_norm_cont
    refine le_of_forall_pos_le_add fun ε_tol hε_tol ↦ ?_
    set η : ℝ := ε_tol / (μ.real Set.univ + 1)
    have hη : 0 < η := div_pos hε_tol (by positivity)
    rw [Metric.uniformContinuousOn_iff] at hH_unif
    obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := hH_unif η hη
    let N : ℕ := max 1 (Nat.ceil (2 * R * max (3 / δ₀) (2 * R)) + 1)
    have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    set sx : ℝ := (R - -R) / (N : ℝ)
    set sy : ℝ := (R - 1 / R) / (N : ℝ)
    have hR_inv : 1 / R < R := by rw [div_lt_iff₀ hR_pos]; nlinarith
    have hsx_pos : 0 < sx := div_pos (by linarith) hN_pos_r
    have hsy_le_sx : sy ≤ sx := div_le_div_of_nonneg_right (by
      have : 0 < 1 / R := by positivity
      linarith) hN_pos_r.le
    have hN_ge : 2 * R * max (3 / δ₀) (2 * R) < (N : ℝ) := by
      have h1 : (Nat.ceil (2 * R * max (3 / δ₀) (2 * R)) : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast le_max_right 1 _
      linarith [Nat.le_ceil (2 * R * max (3 / δ₀) (2 * R))]
    have hsx_lt_δ : 2 * sx < δ₀ := by
      have h1 : 2 * R * (3 / δ₀) < (N : ℝ) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) hN_ge
      have h2 : sx = 2 * R / (N : ℝ) := by dsimp [sx]; ring
      rw [h2]
      have h3 : 2 * (2 * R / (N : ℝ)) = (4 * R) / (N : ℝ) := by ring
      rw [h3, div_lt_iff₀ hN_pos_r]
      have h4 : 2 * R * 3 < δ₀ * (N : ℝ) := by
        rwa [mul_div_assoc', div_lt_iff₀ hδ₀, mul_comm (N : ℝ) δ₀] at h1
      linarith
    have hsx_le_inv : sx ≤ 1 / (2 * R) := by
      have h1 : 2 * R * (2 * R) < (N : ℝ) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)) hN_ge
      have h2 : sx = 2 * R / (N : ℝ) := by dsimp [sx]; ring
      rw [h2, div_le_div_iff₀ hN_pos_r (by linarith)]
      linarith
    obtain ⟨hIx_meas, hIx_disj, hIx_union, hIx_diam⟩ :=
      partition_Icc_disjoint_union (by linarith : -R < R) hN_pos
    obtain ⟨hIy_meas, hIy_disj, hIy_union, hIy_diam⟩ :=
      partition_Icc_disjoint_union hR_inv hN_pos
    let Ix : Fin N → Set ℝ := fun i ↦
      if i.1 + 1 = N then Set.Icc (-R + (i.1 : ℝ) * sx) (-R + ((i.1 : ℝ) + 1) * sx)
      else Set.Ico (-R + (i.1 : ℝ) * sx) (-R + ((i.1 : ℝ) + 1) * sx)
    let Iy : Fin N → Set ℝ := fun j ↦
      if j.1 + 1 = N then Set.Icc (1 / R + (j.1 : ℝ) * sy) (1 / R + ((j.1 : ℝ) + 1) * sy)
      else Set.Ico (1 / R + (j.1 : ℝ) * sy) (1 / R + ((j.1 : ℝ) + 1) * sy)
    let cell : Fin N × Fin N → Set ℂ := fun p ↦ {w : ℂ | w.re ∈ Ix p.1 ∧ w.im ∈ Iy p.2}
    have hcell_meas : ∀ p, MeasurableSet (cell p) := fun p ↦
      (Complex.continuous_re.measurable (hIx_meas p.1)).inter
        (Complex.continuous_im.measurable (hIy_meas p.2))
    have hcell_disj : Pairwise (Disjoint on cell) := fun p q hpq ↦ by
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro w hwp hwq
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext h1 h)
        exact Set.disjoint_left.1 (hIy_disj h2) hwp.2 hwq.2
      · exact Set.disjoint_left.1 (hIx_disj h1) hwp.1 hwq.1
    have hcell_union : (⋃ p : Fin N × Fin N, cell p) = K R := by
      ext w
      simp only [Set.mem_iUnion, cell, K]
      constructor
      · rintro ⟨⟨i, j⟩, hre, him⟩
        have h1 : w.re ∈ Set.Icc (-R) R := hIx_union ▸ Set.mem_iUnion.2 ⟨i, hre⟩
        have h2 : w.im ∈ Set.Icc (1 / R) R := hIy_union ▸ Set.mem_iUnion.2 ⟨j, him⟩
        exact ⟨h1.1, h1.2, h2.1, h2.2⟩
      · rintro ⟨h1, h2, h3, h4⟩
        have h12 : w.re ∈ Set.Icc (-R) R := ⟨h1, h2⟩
        have h34 : w.im ∈ Set.Icc (1 / R) R := ⟨h3, h4⟩
        rw [← hIx_union] at h12
        rw [← hIy_union] at h34
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h12
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h34
        exact ⟨⟨i, j⟩, hi, hj⟩
    have hcell_diam : ∀ p, ∀ z ∈ cell p, ∀ w ∈ cell p, dist z w < δ₀ := fun p z hz w hw ↦ by
      have hre : |z.re - w.re| ≤ sx := hIx_diam p.1 z.re hz.1 w.re hw.1
      have him : |z.im - w.im| ≤ sy := hIy_diam p.2 z.im hz.2 w.im hw.2
      rw [dist_eq_norm]
      have htri : ‖z - w‖ ≤ |z.re - w.re| + |z.im - w.im| := by
        have h := norm_add_le (((z.re - w.re : ℝ) : ℂ)) (((z.im - w.im : ℝ) : ℂ) * I)
        rw [show ((z.re - w.re : ℝ) : ℂ) + ((z.im - w.im : ℝ) : ℂ) * I = z - w by
          apply Complex.ext <;> simp, Complex.norm_real, Real.norm_eq_abs, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at h
        exact h
      linarith
    let A : Set ℂ := K R ∩ {w : ℂ | 0 < w.im ∧ ε₁ ≤ harmonicMeasureUHP E w}
    have hω_meas : Measurable (harmonicMeasureUHP E) := by
      have h1 : (fun w : ℂ ↦ ∫ t in E, poissonKernelUHP w t) = harmonicMeasureUHP E := by
        ext w; rw [harmonicMeasureUHP_def]
      rw [← h1]
      have hP_sm : StronglyMeasurable (Function.uncurry fun w : ℂ ↦ fun t : ℝ ↦
          poissonKernelUHP w t) := by
        have hm : Measurable (fun p : ℂ × ℝ ↦ poissonKernelUHP p.1 p.2) := by
          simp_rw [poissonKernelUHP_def]
          exact measurable_const.mul ((Complex.continuous_im.comp continuous_fst).measurable.div
            ((((Complex.continuous_re.comp continuous_fst).measurable.sub
              measurable_snd).pow_const 2).add
              ((Complex.continuous_im.comp continuous_fst).measurable.pow_const 2)))
        exact hm.stronglyMeasurable
      exact (hP_sm.integral_prod_right (ν := volume.restrict E)).measurable
    have hA_meas : MeasurableSet A :=
      hKR_comp.measurableSet.inter
        ((measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
          (measurableSet_le measurable_const hω_meas))
    have hA_diff_zero : μ (K R \ A) = 0 := by
      have hsub : K R \ A ⊆ {w : ℂ | ¬(0 < w.im ∧ ε₁ ≤ harmonicMeasureUHP E w)} := fun w hw ↦
        fun h ↦ hw.2 ⟨hw.1, h⟩
      exact measure_mono_null hsub (ae_iff.1 hμ_ae)
    classical
    let active : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ (cell p ∩ A).Nonempty
    let e : active ≃ Fin active.card := active.equivFin
    let m : ℕ := active.card
    let p_of : Fin m → Fin N × Fin N := fun j ↦ (e.symm j).1
    have hp_ne : ∀ j : Fin m, (cell (p_of j) ∩ A).Nonempty := fun j ↦
      (Finset.mem_filter.1 (e.symm j).2).2
    let ζ : Fin m → ℂ := fun j ↦ (hp_ne j).some
    let c : Fin m → ℝ := fun j ↦ (μ (cell (p_of j) ∩ A)).toReal
    have hζ_mem : ∀ j : Fin m, ζ j ∈ cell (p_of j) ∩ A := fun j ↦ (hp_ne j).some_mem
    have hc_nn : ∀ j : Fin m, 0 ≤ c j := fun _ ↦ ENNReal.toReal_nonneg
    have hζ_prop : ∀ j : Fin m, 0 < (ζ j).im ∧ ε₁ ≤ harmonicMeasureUHP E (ζ j) := fun j ↦
      (hζ_mem j).2.2
    have hν_carl : IsCarlesonMeasureUHP (discreteMeasure Finset.univ ζ c) (3 * M) := by
      rw [isCarlesonMeasureUHP_def]
      refine ⟨by positivity, ?_, fun a b hab ↦ ?_⟩
      · have hae := ae_discreteMeasure_of_forall Finset.univ ζ c
          (P := fun w : ℂ ↦ 0 < w.im) fun j _ ↦ (hζ_prop j).1
        rw [ae_iff] at hae
        simpa only [not_lt] using hae
      · set len : ℝ := b - a
        have hlen : 0 < len := sub_pos.2 hab
        by_cases hsmall : len < sx
        · have hzero : discreteMeasure Finset.univ ζ c (carlesonTent a b) = 0 := by
            rw [discreteMeasure_apply Finset.univ ζ c (measurableSet_carlesonTent a b)]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hnot : ζ j ∉ carlesonTent a b := fun hmem ↦ by
              rw [carlesonTent_def] at hmem
              have him_ge : 1 / R ≤ (ζ j).im := (hζ_mem j).2.1.2.2.1
              have hinv_lt : 1 / (2 * R) < 1 / R := by
                rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
              linarith [hmem.2.2.2, hsx_le_inv]
            rw [Set.indicator_of_notMem hnot, mul_zero]
          rw [hzero]; exact zero_le
        · push Not at hsmall
          let J : Finset (Fin m) := Finset.univ.filter fun j ↦ ζ j ∈ carlesonTent a b
          have hν_eq : discreteMeasure Finset.univ ζ c (carlesonTent a b) =
              ∑ j ∈ J, μ (cell (p_of j) ∩ A) := by
            rw [discreteMeasure_apply Finset.univ ζ c (measurableSet_carlesonTent a b)]
            have h1 : ∀ j : Fin m,
                ENNReal.ofReal (c j) * (carlesonTent a b).indicator 1 (ζ j) =
                if ζ j ∈ carlesonTent a b then μ (cell (p_of j) ∩ A) else 0 := fun j ↦ by
              by_cases hj : ζ j ∈ carlesonTent a b
              · simp only [hj, ↓reduceIte, Set.indicator_of_mem hj, Pi.one_apply, mul_one]
                exact ENNReal.ofReal_toReal (measure_ne_top μ _)
              · simp only [hj, ↓reduceIte, Set.indicator_of_notMem hj, mul_zero]
            simp_rw [h1, ← Finset.sum_filter]; rfl
          have hsub_tent : (⋃ j ∈ J, (cell (p_of j) ∩ A)) ⊆ carlesonTent (a - len) (b + len) := by
            rintro w hw
            simp only [Set.mem_iUnion, exists_prop] at hw
            rcases hw with ⟨j, hjJ, hw_cell, hwA⟩
            have hj_tent : ζ j ∈ carlesonTent a b := (Finset.mem_filter.1 hjJ).2
            rw [carlesonTent_def] at hj_tent ⊢
            have hre_diff : |w.re - (ζ j).re| ≤ sx :=
              hIx_diam (p_of j).1 w.re hw_cell.1 (ζ j).re (hζ_mem j).1.1
            have him_diff : |w.im - (ζ j).im| ≤ sy :=
              hIy_diam (p_of j).2 w.im hw_cell.2 (ζ j).im (hζ_mem j).1.2
            refine ⟨by linarith [(abs_le.1 hre_diff).1, hj_tent.1],
              by linarith [(abs_le.1 hre_diff).2, hj_tent.2.1], hwA.2.1, ?_⟩
            have h3 : (b + len) - (a - len) = 3 * len := by dsimp [len]; ring
            linarith [(abs_le.1 him_diff).2, hj_tent.2.2.2, hsy_le_sx, h3]
          have hdisj_J : (J : Set (Fin m)).PairwiseDisjoint (fun j ↦ cell (p_of j) ∩ A) :=
            fun j₁ _ j₂ _ hne ↦ by
              have hp_ne' : p_of j₁ ≠ p_of j₂ := fun heq ↦
                hne (e.symm.injective (Subtype.ext heq))
              exact (hcell_disj hp_ne').mono Set.inter_subset_left Set.inter_subset_left
          have hsum_eq_u : ∑ j ∈ J, μ (cell (p_of j) ∩ A) =
              μ (⋃ j ∈ J, (cell (p_of j) ∩ A)) :=
            (measure_biUnion_finset hdisj_J fun j _ ↦ (hcell_meas (p_of j)).inter hA_meas).symm
          have hCarl_big := ((isCarlesonMeasureUHP_def μ M).1 hCarl).2.2 (a - len) (b + len)
            (by linarith)
          rw [hν_eq, hsum_eq_u]
          calc μ (⋃ j ∈ J, (cell (p_of j) ∩ A))
              ≤ μ (carlesonTent (a - len) (b + len)) := measure_mono hsub_tent
            _ ≤ ENNReal.ofReal (M * ((b + len) - (a - len))) := hCarl_big
            _ = ENNReal.ofReal (3 * M * (b - a)) := by congr 1; dsimp [len]; ring
    have hdisc_bd := hdisc E hE hE_pos m ζ c (3 * M) (by positivity) hc_nn hζ_prop hν_carl
      H H_plus H_minus hH hH_bv
    have hH_int_KR : IntegrableOn (fun w : ℂ ↦ ‖H w‖) (K R) μ :=
      hH_norm_cont.integrableOn_compact' hKR_comp hKR_comp.measurableSet
    have hInt_KR_eq : ∫ w in K R, ‖H w‖ ∂μ = ∫ w in A, ‖H w‖ ∂μ := by
      have hA_sub_KR : A ⊆ K R := Set.inter_subset_left
      rw [← setIntegral_congr_set (by
        rw [ae_eq_set]
        exact ⟨hA_diff_zero, measure_mono_null (Set.sdiff_eq_empty.2 hA_sub_KR).subset
          measure_empty⟩ : (K R : Set ℂ) =ᵐ[μ] A)]
    have hA_union : A = ⋃ j : Fin m, (cell (p_of j) ∩ A) := by
      ext w
      simp only [Set.mem_iUnion]
      constructor
      · intro hw
        obtain ⟨p, hp⟩ := Set.mem_iUnion.1 (hcell_union.symm ▸ hw.1)
        have hp_act : p ∈ active := Finset.mem_filter.2 ⟨Finset.mem_univ p, ⟨w, hp, hw⟩⟩
        exact ⟨e ⟨p, hp_act⟩, by simpa [p_of] using ⟨hp, hw⟩⟩
      · rintro ⟨j, _, hwA⟩; exact hwA
    have hdisj_all : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
        (fun j ↦ cell (p_of j) ∩ A) :=
      fun j₁ _ j₂ _ hne ↦ by
        have hp_ne' : p_of j₁ ≠ p_of j₂ := fun heq ↦ hne (e.symm.injective (Subtype.ext heq))
        exact (hcell_disj hp_ne').mono Set.inter_subset_left Set.inter_subset_left
    have hInt_A_sum : ∫ w in A, ‖H w‖ ∂μ = ∑ j : Fin m, ∫ w in cell (p_of j) ∩ A, ‖H w‖ ∂μ := by
      have hA_fin : A = ⋃ j ∈ (Finset.univ : Finset (Fin m)), (cell (p_of j) ∩ A) := by
        simpa using hA_union
      calc ∫ w in A, ‖H w‖ ∂μ
          = ∫ w in ⋃ j ∈ (Finset.univ : Finset (Fin m)), (cell (p_of j) ∩ A), ‖H w‖ ∂μ := by
              rw [← hA_fin]
        _ = ∑ j : Fin m, ∫ w in cell (p_of j) ∩ A, ‖H w‖ ∂μ :=
            integral_biUnion_finset Finset.univ
              (fun j _ ↦ (hcell_meas (p_of j)).inter hA_meas) hdisj_all
              (fun j _ ↦ hH_int_KR.mono_set (Set.inter_subset_right.trans Set.inter_subset_left))
    have hcell_est : ∀ j : Fin m,
        ∫ w in cell (p_of j) ∩ A, ‖H w‖ ∂μ ≤ c j * ‖H (ζ j)‖ + η * c j := fun j ↦ by
      have hint_j : IntegrableOn (fun w : ℂ ↦ ‖H w‖) (cell (p_of j) ∩ A) μ :=
        hH_int_KR.mono_set (Set.inter_subset_right.trans Set.inter_subset_left)
      have hint_c : IntegrableOn (fun _ : ℂ ↦ ‖H (ζ j)‖ + η) (cell (p_of j) ∩ A) μ :=
        integrableOn_const (measure_ne_top μ _)
      calc ∫ w in cell (p_of j) ∩ A, ‖H w‖ ∂μ
          ≤ ∫ _ in cell (p_of j) ∩ A, (‖H (ζ j)‖ + η) ∂μ := by
            refine setIntegral_mono_on hint_j hint_c ((hcell_meas (p_of j)).inter hA_meas)
              fun w hw ↦ ?_
            have hd := hδ₀_spec w hw.2.1 (ζ j) (hζ_mem j).2.1
              (hcell_diam (p_of j) w hw.1 (ζ j) (hζ_mem j).1)
            rw [Real.dist_eq] at hd
            linarith [(abs_le.1 hd.le).2]
        _ = (μ (cell (p_of j) ∩ A)).toReal * (‖H (ζ j)‖ + η) := by
            rw [setIntegral_const, smul_eq_mul]; rfl
        _ = c j * ‖H (ζ j)‖ + η * c j := by dsimp [c]; ring
    have hsum_c : ∑ j : Fin m, c j ≤ μ.real Set.univ := by
      have h1 : ENNReal.ofReal (∑ j : Fin m, c j) ≤ μ Set.univ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hc_nn j]
        have h2 : ∑ j : Fin m, ENNReal.ofReal (c j) = ∑ j : Fin m, μ (cell (p_of j) ∩ A) :=
          Finset.sum_congr rfl fun j _ ↦ ENNReal.ofReal_toReal (measure_ne_top μ _)
        rw [h2, ← measure_biUnion_finset hdisj_all fun j _ ↦ (hcell_meas (p_of j)).inter hA_meas]
        exact measure_mono (Set.subset_univ _)
      have h2 := ENNReal.toReal_mono (measure_ne_top μ Set.univ) h1
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ hc_nn j)] at h2
    have hη_err : η * ∑ j : Fin m, c j ≤ ε_tol := by
      calc η * ∑ j : Fin m, c j ≤ η * (μ.real Set.univ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hη.le
        _ = ε_tol := by dsimp [η]; field_simp [(by positivity : (0 : ℝ) < μ.real Set.univ + 1).ne']
    calc ∫ w in K R, ‖H w‖ ∂μ
        = ∑ j : Fin m, ∫ w in cell (p_of j) ∩ A, ‖H w‖ ∂μ := hInt_KR_eq.trans hInt_A_sum
      _ ≤ ∑ j : Fin m, (c j * ‖H (ζ j)‖ + η * c j) := Finset.sum_le_sum fun j _ ↦ hcell_est j
      _ = (∑ j : Fin m, c j * ‖H (ζ j)‖) + η * ∑ j : Fin m, c j := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ C_disc * (3 * M) * ((∫ x in E, ‖H_plus x‖) + ∫ x in E, ‖H_minus x‖) + ε_tol := by
          linarith [hdisc_bd, hη_err]
      _ = (3 * C_disc) * M * ((∫ x in E, ‖H_plus x‖) + ∫ x in E, ‖H_minus x‖) + ε_tol := by ring
  obtain ⟨B_H, hBH_nn, hBH⟩ := hH.exists_norm_le
  have hΩ_open : IsOpen (Complex.ofReal '' E)ᶜ :=
    (hE.image Complex.continuous_ofReal).isClosed.isOpen_compl
  have hμ_Ω : ∀ᵐ w ∂μ, w ∈ (Complex.ofReal '' E)ᶜ := by
    filter_upwards [hμ_ae] with w hw
    rintro ⟨t, _, rfl⟩; simp at hw
  have hH_aesm : AEStronglyMeasurable (fun w : ℂ ↦ ‖H w‖) μ := by
    have hres : μ.restrict (Complex.ofReal '' E)ᶜ = μ :=
      Measure.restrict_eq_self_of_ae_mem hμ_Ω
    rw [← hres]
    exact hH.differentiableOn.continuousOn.norm.aestronglyMeasurable hΩ_open.measurableSet
  have hdom : Tendsto (fun n : ℕ ↦ ∫ w, (K ((n : ℝ) + 2)).indicator (fun w ↦ ‖H w‖) w ∂μ)
      atTop (𝓝 (∫ w, ‖H w‖ ∂μ)) := by
    have hK_meas : ∀ n : ℕ, MeasurableSet (K ((n : ℝ) + 2)) := fun n ↦
      (hK_compact (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 2)).measurableSet
    refine tendsto_integral_of_dominated_convergence (fun _ : ℂ ↦ B_H)
      (fun n ↦ hH_aesm.indicator (hK_meas n)) (integrable_const B_H) (fun n ↦ ?_) ?_
    · filter_upwards [hμ_Ω] with w hw
      by_cases hmem : w ∈ K ((n : ℝ) + 2)
      · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hBH w hw
      · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hBH_nn
    · filter_upwards [hμ_ae] with w hw
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max |w.re| (max w.im (1 / w.im)))
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
      have hn_r : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hwK : w ∈ K ((n : ℝ) + 2) := by
        have h1 : |w.re| ≤ (n : ℝ) + 2 := by
          linarith [le_max_left |w.re| (max w.im (1 / w.im))]
        have h2 : w.im ≤ (n : ℝ) + 2 := by
          linarith [le_trans (le_max_left w.im (1 / w.im)) (le_max_right |w.re| _)]
        have h3 : 1 / w.im ≤ (n : ℝ) + 2 := by
          linarith [le_trans (le_max_right w.im (1 / w.im)) (le_max_right |w.re| _)]
        have h4 : 1 / ((n : ℝ) + 2) ≤ w.im := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ hw.1] at h3
          linarith
        exact ⟨(abs_le.1 h1).1, (abs_le.1 h1).2, h4, h2⟩
      exact Set.indicator_of_mem hwK _
  refine le_of_tendsto hdom (.of_forall fun n ↦ ?_)
  rw [integral_indicator (hK_compact (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)).measurableSet]
  exact hstrip_le (by linarith : (1 : ℝ) < (n : ℝ) + 2)

end

end Complex.Denjoy
