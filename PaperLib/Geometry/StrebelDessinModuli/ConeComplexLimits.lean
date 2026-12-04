module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Complex Analysis Limit Primitives on Disks

Provides self-contained (under standard Lean axioms) versions of Montel's theorem on the unit disk
(`montel_ball_zero`),
Hurwitz's injectivity theorem on the unit disk (`hurwitz_injOn_ball`), and a quantitative
holomorphic inverse function theorem near the identity (`local_inverse_near_id`).
-/

public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped NNReal

namespace TauCeti.RiemannSurface

private lemma holomorphic_lipschitz_on_closedBall {f : ℂ → ℂ} {C r : ℝ} (_hr0 : 0 < r) (hr1 : r < 1)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hbd : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ C)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ closedBall (0 : ℂ) r) (hw₂ : w₂ ∈ closedBall (0 : ℂ) r) :
    ‖f w₁ - f w₂‖ ≤ (2 * C / (1 - r)) * ‖w₁ - w₂‖ := by
  have hρ_pos : 0 < (1 - r) / 2 := by linarith
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
  have hdiff_at : ∀ w ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ f w := fun w hw ↦
    hf.differentiableAt (isOpen_ball.mem_nhds (hsub hw))
  have hder_bd : ∀ w ∈ closedBall (0 : ℂ) r, ‖deriv f w‖ ≤ 2 * C / (1 - r) := by
    intro w hw
    have hcb : closedBall w ((1 - r) / 2) ⊆ ball (0 : ℂ) 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hw hz
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
        _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
        _ ≤ (1 - r) / 2 + r := add_le_add hz (by simpa using hw)
        _ < 1 := by linarith
    have hdc : DiffContOnCl ℂ f (ball w ((1 - r) / 2)) :=
      ⟨hf.mono (ball_subset_closedBall.trans hcb),
        (hf.mono hcb).continuousOn.mono (by rw [closure_ball w hρ_pos.ne'])⟩
    have hsph : ∀ z ∈ sphere w ((1 - r) / 2), ‖f z‖ ≤ C := fun z hz ↦
      hbd z (hcb (sphere_subset_closedBall hz))
    have hle := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ_pos hdc hsph
    rwa [div_div_eq_mul_div, mul_comm C 2] at hle
  exact (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le hdiff_at hder_bd hw₂ hw₁

private lemma exists_dense_seq_ball :
    ∃ e : ℕ → ℂ, (∀ m, e m ∈ ball (0 : ℂ) 1) ∧ ball (0 : ℂ) 1 ⊆ closure (Set.range e) := by
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℚ × ℚ)
  let e : ℕ → ℂ := fun m ↦
    let z : ℂ := ((g m).1 : ℂ) + ((g m).2 : ℂ) * I
    if ‖z‖ < 1 then z else 0
  refine ⟨e, fun m ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only [e]
    split_ifs with h
    · simpa [Metric.mem_ball, dist_zero_right] using h
    · simp
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    set δ : ℝ := min (ε / 2) ((1 - ‖z‖) / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by linarith)
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self z.re hδ)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (sub_lt_self z.im hδ)
    obtain ⟨m, hm⟩ := hg (q₁, q₂)
    let w : ℂ := (q₁ : ℂ) + (q₂ : ℂ) * I
    have hzw : ‖z - w‖ < 2 * δ := by
      have hre : |z.re - (q₁ : ℝ)| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      have him : |z.im - (q₂ : ℝ)| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      calc ‖z - w‖ ≤ ‖((z.re - (q₁ : ℝ)) : ℂ)‖ + ‖((z.im - (q₂ : ℝ)) : ℂ) * I‖ := by
            have hdecomp : z - w = ((z.re - (q₁ : ℝ)) : ℂ) + ((z.im - (q₂ : ℝ)) : ℂ) * I := by
              apply Complex.ext <;> simp [w]
            rw [hdecomp]
            exact norm_add_le _ _
        _ = |z.re - (q₁ : ℝ)| + |z.im - (q₂ : ℝ)| := by
            rw [Complex.norm_mul, Complex.norm_I, mul_one,
              ← Complex.ofReal_sub, ← Complex.ofReal_sub,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ < δ + δ := add_lt_add hre him
        _ = 2 * δ := by ring
    have hw1 : ‖w‖ < 1 := by
      have h1 : 2 * δ ≤ 1 - ‖z‖ := by linarith [min_le_right (ε / 2) ((1 - ‖z‖) / 2)]
      have h2 : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
        calc ‖w‖ = ‖z - (z - w)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖z - w‖ := norm_sub_le _ _
      linarith
    have hem : e m = w := by
      dsimp only [e]
      rw [hm]
      change (if ‖w‖ < 1 then w else 0) = w
      simp [hw1]
    refine ⟨e m, ⟨m, rfl⟩, ?_⟩
    rw [hem, dist_eq_norm]
    exact hzw.trans_le (by linarith [min_le_left (ε / 2) ((1 - ‖z‖) / 2)])

/-- Montel's theorem on the open unit disk: a uniformly bounded sequence of holomorphic functions
on `ball 0 1` admits a locally uniformly convergent subsequence with holomorphic limit. -/
theorem montel_ball_zero {h : ℕ → ℂ → ℂ} {C : ℝ}
    (hdiff : ∀ n, DifferentiableOn ℂ (h n) (ball 0 1))
    (hbd : ∀ n, ∀ w ∈ ball (0 : ℂ) 1, ‖h n w‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (hStar : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ hStar (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun k ↦ h (φ k)) hStar atTop (ball 0 1) := by
  have hC : 0 ≤ C := (norm_nonneg (h 0 0)).trans (hbd 0 0 (mem_ball_self one_pos))
  obtain ⟨e, he_ball, he_dense⟩ := exists_dense_seq_ball
  have hstep : ∀ (ψ : ℕ → ℕ) (m : ℕ), StrictMono ψ →
      ∃ α : ℕ → ℕ, StrictMono α ∧ ∃ l : ℂ, Tendsto (fun k ↦ h (ψ (α k)) (e m)) atTop (𝓝 l) := by
    intro ψ m _
    have hmem : ∀ k, h (ψ k) (e m) ∈ closedBall (0 : ℂ) C := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hbd (ψ k) (e m) (he_ball m)
    obtain ⟨l, _, α, hα, hl⟩ := (isCompact_closedBall (0 : ℂ) C).tendsto_subseq hmem
    exact ⟨α, hα, l, hl⟩
  let nextSub : (m : ℕ) → {ψ : ℕ → ℕ // StrictMono ψ} → {ψ : ℕ → ℕ // StrictMono ψ} :=
    fun m ⟨ψ, hψ⟩ ↦
      ⟨ψ ∘ (hstep ψ m hψ).choose, hψ.comp (hstep ψ m hψ).choose_spec.1⟩
  let seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m cur ↦ nextSub m cur
  have hseq_sub : ∀ m k, ∃ j ≥ k, (seq (m + 1)).1 k = (seq m).1 j := fun m k ↦
    ⟨(hstep (seq m).1 m (seq m).2).choose k,
      (hstep (seq m).1 m (seq m).2).choose_spec.1.id_le k, rfl⟩
  have hseq_sub_le : ∀ {m n} (_hmn : m ≤ n) (k : ℕ), ∃ j ≥ k, (seq n).1 k = (seq m).1 j := by
    intro m n hmn
    induction hmn with
    | refl => intro k; exact ⟨k, le_rfl, rfl⟩
    | @step n _ ih =>
      intro k
      obtain ⟨j₁, hj₁, h1⟩ := hseq_sub n k
      obtain ⟨j₂, hj₂, h2⟩ := ih j₁
      exact ⟨j₂, hj₁.trans hj₂, h1.trans h2⟩
  let φ : ℕ → ℕ := fun k ↦ (seq k).1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    obtain ⟨j, hj, hjk⟩ := hseq_sub k (k + 1)
    change (seq k).1 k < (seq (k + 1)).1 (k + 1)
    rw [hjk]
    exact (seq k).2 (by omega)
  have hconv_e : ∀ m, ∃ l : ℂ, Tendsto (fun k ↦ h (φ k) (e m)) atTop (𝓝 l) := by
    intro m
    obtain ⟨l, hl⟩ := (hstep (seq m).1 m (seq m).2).choose_spec.2
    refine ⟨l, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl ε hε
    refine ⟨max (m + 1) N, fun k hk ↦ ?_⟩
    obtain ⟨j, hj, hjk⟩ := hseq_sub_le (le_trans (le_max_left (m + 1) N) hk) k
    have hjk' : φ k = (seq (m + 1)).1 j := hjk
    rw [hjk']
    exact hN j (le_trans (le_max_right (m + 1) N) (hk.trans hj))
  have hcauchy_ball : ∀ r : ℝ, 0 < r → r < 1 →
      ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N, ∀ w ∈ closedBall (0 : ℂ) r,
        ‖h (φ k) w - h (φ l) w‖ < ε := by
    intro r hr0 hr1 ε hε
    set r₁ : ℝ := (1 + r) / 2 with hr₁_def
    have hr₁0 : 0 < r₁ := by linarith
    have hr₁1 : r₁ < 1 := by linarith
    set L : ℝ := 2 * C / (1 - r₁)
    have hL : 0 ≤ L := div_nonneg (by linarith) (by linarith)
    set δ : ℝ := min (ε / (3 * (L + 1))) ((1 - r) / 2) with hδ_def
    have hδ : 0 < δ := lt_min (by positivity) (by linarith)
    have hcov : closedBall (0 : ℂ) r ⊆ ⋃ m : ℕ, ball (e m) δ := by
      intro w hw
      have hwb : w ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hw
      obtain ⟨_, ⟨m, rfl⟩, hdw⟩ := Metric.mem_closure_iff.mp (he_dense hwb) δ hδ
      exact Set.mem_iUnion.mpr ⟨m, by simpa [Metric.mem_ball, dist_comm] using hdw⟩
    obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : ℂ) r).elim_finite_subcover
      (fun m ↦ ball (e m) δ) (fun _ ↦ isOpen_ball) hcov
    have hN_ex : ∀ m ∈ t, ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N, ‖h (φ k) (e m) - h (φ l) (e m)‖ < ε / 3 := by
      intro m _
      obtain ⟨lim_m, hlim⟩ := hconv_e m
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 6) (by positivity)
      refine ⟨N, fun k hk l hl ↦ ?_⟩
      have h1 := hN k hk
      have h2 := hN l hl
      rw [dist_eq_norm] at h1 h2
      calc ‖h (φ k) (e m) - h (φ l) (e m)‖
          = ‖(h (φ k) (e m) - lim_m) - (h (φ l) (e m) - lim_m)‖ := by ring_nf
        _ ≤ ‖h (φ k) (e m) - lim_m‖ + ‖h (φ l) (e m) - lim_m‖ := norm_sub_le _ _
        _ < ε / 6 + ε / 6 := add_lt_add h1 h2
        _ = ε / 3 := by ring
    choose Nf hNf using hN_ex
    let N : ℕ := t.attach.sup fun m ↦ Nf m.1 m.2
    refine ⟨N, fun k hk l hl w hw ↦ ?_⟩
    obtain ⟨m, hmt, hwm⟩ := Set.mem_iUnion₂.mp (ht hw)
    have hNm : Nf m hmt ≤ N :=
      Finset.le_sup (f := fun x : t ↦ Nf x.1 x.2) (Finset.mem_attach _ ⟨m, hmt⟩)
    have hdw : ‖w - e m‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hwm
    have hw_r₁ : w ∈ closedBall (0 : ℂ) r₁ := closedBall_subset_closedBall (by linarith) hw
    have hem_r₁ : e m ∈ closedBall (0 : ℂ) r₁ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hwr : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have hδr : δ ≤ (1 - r) / 2 := min_le_right _ _
      calc ‖e m‖ = ‖w - (w - e m)‖ := by ring_nf
        _ ≤ ‖w‖ + ‖w - e m‖ := norm_sub_le _ _
        _ ≤ r + δ := add_le_add hwr hdw.le
        _ ≤ r₁ := by linarith
    have hlip_k := holomorphic_lipschitz_on_closedBall hr₁0 hr₁1 (hdiff (φ k)) (hbd (φ k))
      hw_r₁ hem_r₁
    have hlip_l := holomorphic_lipschitz_on_closedBall hr₁0 hr₁1 (hdiff (φ l)) (hbd (φ l))
      hw_r₁ hem_r₁
    have hLδ : L * ‖w - e m‖ < ε / 3 := by
      have hδ1 : δ ≤ ε / (3 * (L + 1)) := min_le_left _ _
      have h1 : L * ‖w - e m‖ ≤ L * δ := mul_le_mul_of_nonneg_left hdw.le hL
      have h2 : L * δ ≤ L * (ε / (3 * (L + 1))) := mul_le_mul_of_nonneg_left hδ1 hL
      have h3 : L * (ε / (3 * (L + 1))) < ε / 3 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hmid := hNf m hmt k (hNm.trans hk) l (hNm.trans hl)
    calc ‖h (φ k) w - h (φ l) w‖
        = ‖(h (φ k) w - h (φ k) (e m)) + (h (φ k) (e m) - h (φ l) (e m)) -
            (h (φ l) w - h (φ l) (e m))‖ := by ring_nf
      _ ≤ ‖(h (φ k) w - h (φ k) (e m)) + (h (φ k) (e m) - h (φ l) (e m))‖ +
            ‖h (φ l) w - h (φ l) (e m)‖ := norm_sub_le _ _
      _ ≤ ‖h (φ k) w - h (φ k) (e m)‖ + ‖h (φ k) (e m) - h (φ l) (e m)‖ +
            ‖h (φ l) w - h (φ l) (e m)‖ := by gcongr; exact norm_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hconv_pt : ∀ w ∈ ball (0 : ℂ) 1, ∃ l : ℂ, Tendsto (fun k ↦ h (φ k) w) atTop (𝓝 l) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    set r : ℝ := (‖w‖ + 1) / 2 with hr_def
    have hr0 : 0 < r := by linarith [norm_nonneg w]
    have hr1 : r < 1 := by linarith
    have hwr : w ∈ closedBall (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := hcauchy_ball r hr0 hr1 ε hε
    exact ⟨N, fun k hk l hl ↦ by simpa [dist_eq_norm] using hN k hk l hl w hwr⟩
  let hStar : ℂ → ℂ := fun w ↦ limUnder atTop (fun k ↦ h (φ k) w)
  have htend_pt : ∀ w ∈ ball (0 : ℂ) 1, Tendsto (fun k ↦ h (φ k) w) atTop (𝓝 (hStar w)) := by
    intro w hw
    obtain ⟨l, hl⟩ := hconv_pt w hw
    simpa only [hStar, hl.limUnder_eq] using hl
  have htend_unif_r : ∀ r : ℝ, 0 < r → r < 1 →
      TendstoUniformlyOn (fun k ↦ h (φ k)) hStar atTop (closedBall 0 r) := by
    intro r hr0 hr1
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_ball r hr0 hr1 (ε / 2) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop N] with k hk w hw
    have hle : ‖h (φ k) w - hStar w‖ ≤ ε / 2 := by
      have ht : Tendsto (fun l ↦ ‖h (φ k) w - h (φ l) w‖) atTop (𝓝 ‖h (φ k) w - hStar w‖) :=
        (tendsto_const_nhds.sub (htend_pt w (closedBall_subset_ball hr1 hw))).norm
      refine le_of_tendsto ht ?_
      filter_upwards [Filter.eventually_ge_atTop N] with l hl
      exact (hN k hk l hl w hw).le
    rw [dist_comm, dist_eq_norm]
    linarith
  have htend_loc : TendstoLocallyUniformlyOn (fun k ↦ h (φ k)) hStar atTop (ball 0 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [TendstoUniformlyOn]
    · obtain ⟨w₀, hw₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
      have hw₀1 : ‖w₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hK_sub hw₀
      set r : ℝ := (‖w₀‖ + 1) / 2 with hr_def
      have hK_cb : K ⊆ closedBall (0 : ℂ) r := fun w hw ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hle : ‖w‖ ≤ ‖w₀‖ := hmax hw
        linarith
      exact (htend_unif_r r (by linarith [norm_nonneg w₀]) (by linarith)).mono hK_cb
  have hdiff_star : DifferentiableOn ℂ hStar (ball 0 1) :=
    htend_loc.differentiableOn (Eventually.of_forall fun k ↦ hdiff (φ k)) isOpen_ball
  exact ⟨φ, hStar, hφ_mono, hdiff_star, htend_loc⟩

/-- Hurwitz's theorem for injective holomorphic functions on the open unit disk: a non-constant
locally uniform limit of injective holomorphic functions on `ball 0 1` is injective on `ball 0 1`.
-/
theorem hurwitz_injOn_ball {h : ℕ → ℂ → ℂ} {hStar : ℂ → ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (h n) (ball 0 1))
    (hinj : ∀ n, InjOn (h n) (ball 0 1))
    (htend : TendstoLocallyUniformlyOn h hStar atTop (ball 0 1))
    (hnc : ¬ ∀ w ∈ ball (0 : ℂ) 1, hStar w = hStar 0) :
    InjOn hStar (ball 0 1) := by
  have hdiff_star : DifferentiableOn ℂ hStar (ball 0 1) :=
    htend.differentiableOn (Eventually.of_forall hdiff) isOpen_ball
  intro w₁ hw₁ w₂ hw₂ heq
  by_contra hne
  have han : AnalyticOnNhd ℂ (fun w ↦ hStar w - hStar w₁) (ball 0 1) :=
    (hdiff_star.analyticOnNhd isOpen_ball).sub analyticOnNhd_const
  have hnot_zero : ¬ ∀ᶠ w in 𝓝 w₂, hStar w - hStar w₁ = 0 := by
    intro hev
    have hall : EqOn (fun w ↦ hStar w - hStar w₁) 0 (ball 0 1) :=
      han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball 0 1).isPreconnected
        hw₂ hev
    apply hnc
    intro w hw
    have h1 : hStar w = hStar w₁ := sub_eq_zero.mp (hall hw)
    have h0 : hStar 0 = hStar w₁ := sub_eq_zero.mp (hall (mem_ball_self one_pos))
    exact h1.trans h0.symm
  have hev_ne : ∀ᶠ w in 𝓝[≠] w₂, hStar w - hStar w₁ ≠ 0 :=
    (han w₂ hw₂).eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot_zero
  rw [Filter.Eventually, mem_nhdsWithin_iff] at hev_ne
  obtain ⟨r₁, hr₁, hsub₁⟩ := hev_ne
  have hw₂_1 : ‖w₂‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw₂
  set ρ : ℝ := min (min (r₁ / 2) ((1 - ‖w₂‖) / 2)) (‖w₁ - w₂‖ / 2)
  have hρ_pos : 0 < ρ := lt_min (lt_min (by positivity) (by linarith))
    (by have := norm_pos_iff.mpr (sub_ne_zero.mpr hne); positivity)
  have hcb_ball : closedBall w₂ ρ ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_zero_right]
    have hρ1 : ρ ≤ (1 - ‖w₂‖) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have htri : ‖w‖ ≤ ‖w - w₂‖ + ‖w₂‖ := by
      calc ‖w‖ = ‖(w - w₂) + w₂‖ := by ring_nf
        _ ≤ ‖w - w₂‖ + ‖w₂‖ := norm_add_le _ _
    linarith
  have hw₁_not_cb : w₁ ∉ closedBall w₂ ρ := by
    intro hmem
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have hρ2 : ρ ≤ ‖w₁ - w₂‖ / 2 := min_le_right _ _
    have hpos : 0 < ‖w₁ - w₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    linarith
  have hsph_ne : ∀ w ∈ sphere w₂ ρ, hStar w - hStar w₁ ≠ 0 := by
    intro w hw
    apply hsub₁
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hρ0 : ρ ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      linarith
    · intro h0
      rw [Metric.mem_sphere, h0, dist_self] at hw
      linarith
  have hcont_sph : ContinuousOn (fun w ↦ ‖hStar w - hStar w₁‖) (sphere w₂ ρ) :=
    ((hdiff_star.continuousOn.mono (sphere_subset_closedBall.trans hcb_ball)).sub
      continuousOn_const).norm
  obtain ⟨w_min, hw_min_sph, hmin⟩ := (isCompact_sphere w₂ ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hρ_pos.le) hcont_sph
  set m : ℝ := ‖hStar w_min - hStar w₁‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hsph_ne w_min hw_min_sph)
  have hunif : TendstoUniformlyOn h hStar atTop (closedBall w₂ ρ) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp htend _ hcb_ball
      (isCompact_closedBall w₂ ρ)
  have hev_cb : ∀ᶠ n in atTop, ∀ w ∈ closedBall w₂ ρ, ‖h n w - hStar w‖ < m / 4 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (m / 4) (by positivity)] with n hn w hw
    simpa [dist_eq_norm, norm_sub_rev] using hn w hw
  have hev_w₁ : ∀ᶠ n in atTop, ‖h n w₁ - hStar w₁‖ < m / 4 := by
    have ht := Metric.tendsto_atTop.mp (htend.tendsto_at hw₁) (m / 4) (by positivity)
    obtain ⟨N, hN⟩ := ht
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    simpa [dist_eq_norm] using hN n hn
  have hev_w₂ : ∀ᶠ n in atTop, ‖h n w₂ - h n w₁‖ < m / 2 := by
    have ht : Tendsto (fun n ↦ h n w₂ - h n w₁) atTop (𝓝 (hStar w₂ - hStar w₁)) :=
      (htend.tendsto_at hw₂).sub (htend.tendsto_at hw₁)
    rw [heq, sub_self] at ht
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (m / 2) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    simpa [dist_zero_right] using hN n hn
  obtain ⟨n, hcb_n, hw₁_n, hw₂_n⟩ := (hev_cb.and (hev_w₁.and hev_w₂)).exists
  have hne_cb : ∀ w ∈ closedBall w₂ ρ, h n w - h n w₁ ≠ 0 := fun w hw h0 ↦
    hw₁_not_cb ((hinj n (hcb_ball hw) hw₁ (sub_eq_zero.mp h0)) ▸ hw)
  let F : ℂ → ℂ := fun w ↦ (h n w - h n w₁)⁻¹
  have hF_diff : DiffContOnCl ℂ F (ball w₂ ρ) := by
    have hd : DifferentiableOn ℂ F (closedBall w₂ ρ) :=
      ((hdiff n).mono hcb_ball |>.sub (differentiableOn_const _)).inv hne_cb
    exact ⟨hd.mono ball_subset_closedBall,
      hd.continuousOn.mono (by rw [closure_ball w₂ hρ_pos.ne'])⟩
  have hF_front : ∀ w ∈ frontier (ball w₂ ρ), ‖F w‖ ≤ 2 / m := by
    intro w hw
    have hws : w ∈ sphere w₂ ρ := frontier_ball_subset_sphere hw
    have hmw : m ≤ ‖hStar w - hStar w₁‖ := hmin hws
    have hlb : m / 2 ≤ ‖h n w - h n w₁‖ := by
      have h1 := hcb_n w (sphere_subset_closedBall hws)
      have htri : ‖hStar w - hStar w₁‖ ≤
          ‖hStar w - h n w‖ + ‖h n w - h n w₁‖ + ‖h n w₁ - hStar w₁‖ := by
        calc ‖hStar w - hStar w₁‖
            = ‖(hStar w - h n w) + (h n w - h n w₁) + (h n w₁ - hStar w₁)‖ := by ring_nf
          _ ≤ ‖(hStar w - h n w) + (h n w - h n w₁)‖ + ‖h n w₁ - hStar w₁‖ := norm_add_le _ _
          _ ≤ ‖hStar w - h n w‖ + ‖h n w - h n w₁‖ + ‖h n w₁ - hStar w₁‖ := by
              gcongr; exact norm_add_le _ _
      rw [norm_sub_rev] at h1
      linarith
    rw [norm_inv]
    have hpos : 0 < ‖h n w - h n w₁‖ := by linarith
    rw [inv_le_iff_one_le_mul₀ hpos]
    calc (1 : ℝ) = (2 / m) * (m / 2) := by field_simp [hm_pos.ne']
      _ ≤ (2 / m) * ‖h n w - h n w₁‖ := mul_le_mul_of_nonneg_left hlb (by positivity)
  have hmax_w₂ := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hF_diff hF_front
    (subset_closure (mem_ball_self hρ_pos))
  rw [norm_inv] at hmax_w₂
  have hpos_w₂ : 0 < ‖h n w₂ - h n w₁‖ :=
    norm_pos_iff.mpr (hne_cb w₂ (mem_closedBall_self hρ_pos.le))
  have hcontr : m / 2 ≤ ‖h n w₂ - h n w₁‖ := by
    have h1 := (inv_le_iff_one_le_mul₀ hpos_w₂).mp hmax_w₂
    have h2 : (m / 2) * 1 ≤ (m / 2) * (2 / m * ‖h n w₂ - h n w₁‖) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (m / 2) * (2 / m * ‖h n w₂ - h n w₁‖) = ‖h n w₂ - h n w₁‖ := by
      field_simp [hm_pos.ne']
    linarith
  linarith

/-- Quantitative holomorphic inverse function theorem near the identity on a disk centered at `0`.
-/
theorem local_inverse_near_id {R' R'' R₂ : ℝ} (hR'0 : 0 < R') (hR' : R' < R'')
    (hR'' : R'' < R₂) {Ψ : ℂ → ℂ} (hdiff : DifferentiableOn ℂ Ψ (ball 0 R₂)) (hΨ0 : Ψ 0 = 0)
    (hclose : ∀ w ∈ closedBall (0 : ℂ) R'', ‖Ψ w - w‖ ≤ (R'' - R') / 2)
    (hder : ∀ w ∈ closedBall (0 : ℂ) R'', ‖deriv Ψ w - 1‖ ≤ 1 / 2) :
    ∃ Γ : ℂ → ℂ, MapsTo Γ (ball 0 R') (ball 0 R'') ∧
      (∀ u ∈ ball (0 : ℂ) R', Ψ (Γ u) = u) ∧
      (∀ w ∈ closedBall (0 : ℂ) R'', Ψ w ∈ ball (0 : ℂ) R' → Γ (Ψ w) = w) ∧
      Γ 0 = 0 ∧ DifferentiableOn ℂ Γ (ball 0 R') ∧ InjOn Γ (ball 0 R') ∧
      ∀ u ∈ ball (0 : ℂ) R', HasDerivAt Γ (deriv Ψ (Γ u))⁻¹ u := by
  have hcb_sub : closedBall (0 : ℂ) R'' ⊆ ball (0 : ℂ) R₂ := closedBall_subset_ball hR''
  have hR''0 : 0 < R'' := lt_trans hR'0 hR'
  have hT_lip : ∀ u : ℂ, LipschitzOnWith (1 / 2 : ℝ≥0) (fun w ↦ u + w - Ψ w)
      (closedBall (0 : ℂ) R'') := by
    intro u
    refine (convex_closedBall (0 : ℂ) R'').lipschitzOnWith_of_nnNorm_deriv_le ?_ ?_
    · intro w hw
      exact ((differentiableAt_const u).add differentiableAt_id).sub
        (hdiff.differentiableAt (isOpen_ball.mem_nhds (hcb_sub hw)))
    · intro w hw
      have hd : HasDerivAt (fun t ↦ u + t - Ψ t) (1 - deriv Ψ w) w := by
        simpa using ((hasDerivAt_const w u).fun_add (hasDerivAt_id w)).fun_sub
          (hdiff.differentiableAt (isOpen_ball.mem_nhds (hcb_sub hw))).hasDerivAt
      rw [hd.deriv]
      change (‖1 - deriv Ψ w‖ : ℝ) ≤ (1 / 2 : ℝ)
      rw [norm_sub_rev]
      exact hder w hw
  have hT_maps : ∀ u ∈ ball (0 : ℂ) R',
      MapsTo (fun w ↦ u + w - Ψ w) (closedBall (0 : ℂ) R'') (closedBall (0 : ℂ) R'') := by
    intro u hu w hw
    rw [Metric.mem_ball, dist_zero_right] at hu
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖u + w - Ψ w‖ = ‖u - (Ψ w - w)‖ := by ring_nf
      _ ≤ ‖u‖ + ‖Ψ w - w‖ := norm_sub_le _ _
      _ ≤ R' + (R'' - R') / 2 := add_le_add hu.le (hclose w hw)
      _ ≤ R'' := by linarith
  have hex : ∀ u ∈ ball (0 : ℂ) R', ∃ w ∈ closedBall (0 : ℂ) R'', Ψ w = u := by
    intro u hu
    have hcontr : ContractingWith (1 / 2 : ℝ≥0)
        ((hT_maps u hu).restrict (fun w ↦ u + w - Ψ w) _ _) := by
      refine ⟨by norm_num, ?_⟩
      intro x y
      exact hT_lip u x.2 y.2
    obtain ⟨w, hw_cb, hfix, -, -⟩ := hcontr.exists_fixedPoint' (isClosed_closedBall.isComplete)
      (hT_maps u hu) (mem_closedBall_self hR''0.le) (edist_ne_top _ _)
    refine ⟨w, hw_cb, ?_⟩
    have hfix' : u + w - Ψ w = w := hfix
    linear_combination -hfix'
  have huniq : ∀ w₁ ∈ closedBall (0 : ℂ) R'', ∀ w₂ ∈ closedBall (0 : ℂ) R'',
      Ψ w₁ = Ψ w₂ → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hlip := hT_lip 0 hw₁ hw₂
    have hdist : ‖w₁ - w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
      have h1 : w₁ - Ψ w₁ - (w₂ - Ψ w₂) = w₁ - w₂ := by
        rw [heq]; ring
      simpa [edist_dist, dist_eq_norm, h1] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (edist_ne_top _ _)) hlip
    have h0 : ‖w₁ - w₂‖ ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  classical
  let Γ : ℂ → ℂ := fun u ↦ if hu : u ∈ ball (0 : ℂ) R' then (hex u hu).choose else 0
  have hΓ_cb : ∀ u ∈ ball (0 : ℂ) R', Γ u ∈ closedBall (0 : ℂ) R'' := fun u hu ↦ by
    simp only [Γ, hu, ↓reduceDIte]; exact (hex u hu).choose_spec.1
  have hΓ_right : ∀ u ∈ ball (0 : ℂ) R', Ψ (Γ u) = u := fun u hu ↦ by
    simp only [Γ, hu, ↓reduceDIte]; exact (hex u hu).choose_spec.2
  have hΓ_ball : MapsTo Γ (ball 0 R') (ball 0 R'') := by
    intro u hu
    have hun : ‖u‖ < R' := by simpa [Metric.mem_ball, dist_zero_right] using hu
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖Γ u‖ = ‖u - (Ψ (Γ u) - Γ u)‖ := by rw [hΓ_right u hu]; ring_nf
      _ ≤ ‖u‖ + ‖Ψ (Γ u) - Γ u‖ := norm_sub_le _ _
      _ < R' + (R'' - R') / 2 := add_lt_add_of_lt_of_le hun (hclose (Γ u) (hΓ_cb u hu))
      _ < R'' := by linarith
  have hΓ_left : ∀ w ∈ closedBall (0 : ℂ) R'', Ψ w ∈ ball (0 : ℂ) R' → Γ (Ψ w) = w := by
    intro w hw hΨw
    exact huniq (Γ (Ψ w)) (hΓ_cb _ hΨw) w hw (hΓ_right _ hΨw)
  have hΓ0 : Γ 0 = 0 := by
    have h0' : Ψ 0 ∈ ball (0 : ℂ) R' := by rw [hΨ0]; exact mem_ball_self hR'0
    simpa [hΨ0] using hΓ_left 0 (mem_closedBall_self hR''0.le) h0'
  have hΓ_lip : ∀ u₁ ∈ ball (0 : ℂ) R', ∀ u₂ ∈ ball (0 : ℂ) R',
      ‖Γ u₁ - Γ u₂‖ ≤ 2 * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    have hlip := hT_lip 0 (hΓ_cb u₁ hu₁) (hΓ_cb u₂ hu₂)
    have h1 : ‖(Γ u₁ - u₁) - (Γ u₂ - u₂)‖ ≤ (1 / 2 : ℝ) * ‖Γ u₁ - Γ u₂‖ := by
      simpa [edist_dist, dist_eq_norm, hΓ_right u₁ hu₁, hΓ_right u₂ hu₂] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (edist_ne_top _ _)) hlip
    have h2 : ‖Γ u₁ - Γ u₂‖ ≤ ‖(Γ u₁ - u₁) - (Γ u₂ - u₂)‖ + ‖u₁ - u₂‖ := by
      calc ‖Γ u₁ - Γ u₂‖ = ‖((Γ u₁ - u₁) - (Γ u₂ - u₂)) + (u₁ - u₂)‖ := by ring_nf
        _ ≤ ‖(Γ u₁ - u₁) - (Γ u₂ - u₂)‖ + ‖u₁ - u₂‖ := norm_add_le _ _
    linarith
  have hΓ_hasDeriv : ∀ u ∈ ball (0 : ℂ) R', HasDerivAt Γ (deriv Ψ (Γ u))⁻¹ u := by
    intro u hu
    have hcont : ContinuousAt Γ u := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball u hu
      refine ⟨min r (ε / 2), lt_min hr (by positivity), fun x hx ↦ ?_⟩
      have hxb : x ∈ ball (0 : ℂ) R' := hsub (lt_of_lt_of_le hx (min_le_left _ _))
      have hle := hΓ_lip x hxb u hu
      rw [dist_eq_norm] at hx ⊢
      have hx2 : ‖x - u‖ < ε / 2 := lt_of_lt_of_le hx (min_le_right _ _)
      linarith
    have hdΨ : HasDerivAt Ψ (deriv Ψ (Γ u)) (Γ u) :=
      (hdiff.differentiableAt (isOpen_ball.mem_nhds (hcb_sub (hΓ_cb u hu)))).hasDerivAt
    have hdΨ_ne : deriv Ψ (Γ u) ≠ 0 := by
      intro h0
      have := hder (Γ u) (hΓ_cb u hu)
      rw [h0, zero_sub, norm_neg, norm_one] at this
      linarith
    exact hdΨ.of_local_left_inverse hcont hdΨ_ne
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) hΓ_right)
  refine ⟨Γ, hΓ_ball, hΓ_right, hΓ_left, hΓ0,
    fun u hu ↦ (hΓ_hasDeriv u hu).differentiableAt.differentiableWithinAt,
    fun u₁ hu₁ u₂ hu₂ h ↦ by rw [← hΓ_right u₁ hu₁, ← hΓ_right u₂ hu₂, h],
    hΓ_hasDeriv⟩

end TauCeti.RiemannSurface
