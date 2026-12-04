module

public import PaperLib.Probability.HypoellipticDiffusion.SobolevBootstrap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Global Smooth Density and Coordinate Transport for Hörmander Diffusions

This module patches the local smooth densities obtained in `SobolevBootstrap` into a global
$C^\infty$ nonnegative unit-integral Lebesgue density on `EuclideanSpace ℝ (Fin n)`, and transports
the theorem across the canonical volume-preserving coordinate equivalence
`(ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι))` to establish
`ProbabilityTheory.hormander_exists_smooth_density_proof`.

## Main declarations

- `ProbabilityTheory.exists_smooth_density_euclideanSpace`: global smooth nonnegative
  unit-integral Lebesgue density for any infinitesimally invariant probability measure of a smooth
  Hörmander diffusion on `EuclideanSpace ℝ (Fin n)`.
- `ProbabilityTheory.hormander_exists_smooth_density_proof`: full coordinate-space version on
  `ι → ℝ` for arbitrary finite index types `ι` and `κ`.
-/

@[expose] public section

noncomputable section

open scoped Real ContDiff ENNReal
open MeasureTheory Filter Topology Real Set

universe u v

namespace ProbabilityTheory

/-! ### Local positivity, finite telescoping partitions, and open-set approximation -/

private lemma nonneg_of_nonneg_integral_ball {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hint : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → tsupport φ ⊆ Metric.ball x₀ r → 0 ≤ ∫ x, φ x * f x) :
    ∀ y ∈ Metric.ball x₀ r, 0 ≤ f y := by
  intro y hy
  by_contra hlt
  push Not at hlt
  have hnhds : Metric.ball x₀ r ∩ f ⁻¹' Set.Iio (f y / 2) ∈ 𝓝 y :=
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy)
      ((isOpen_Iio.preimage hf).mem_nhds (show f y < f y / 2 by linarith))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let φ := ballCutoff y (δ / 4) (δ / 2) (by positivity) (by linarith)
  have hφ_sub : tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ Metric.ball x₀ r := by
    rw [tsupport_ballCutoff_eq]
    exact (Metric.closedBall_subset_ball (by linarith)).trans (hδ_sub.trans inter_subset_left)
  have hnonneg : 0 ≤ ∫ x, φ x * f x :=
    hint φ φ.smooth' (hasCompactSupport_ballCutoff _ _) (ballCutoff_nonneg _ _) hφ_sub
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -(φ x * f x)
  have hg_cont : Continuous g := (φ.smooth'.continuous.mul hf).neg
  have hg_supp : HasCompactSupport g :=
    ((hasCompactSupport_ballCutoff (x₀ := y) (rIn := δ / 4) (rOut := δ / 2)
      (by positivity) (by linarith)).mul_right).neg
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    by_cases hx : x ∈ Metric.closedBall y (δ / 2)
    · have hfx : f x < f y / 2 := (hδ_sub (Metric.closedBall_subset_ball (by linarith) hx)).2
      have hφx : 0 ≤ φ x := ballCutoff_nonneg _ _ x
      nlinarith
    · have hφ0 : φ x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rwa [tsupport_ballCutoff_eq]
      rw [hφ0, zero_mul, neg_zero]
  set s := Metric.ball y (δ / 4)
  have hs_meas : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have hs_pos : 0 < (volume s).toReal :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      ⟨y, Metric.mem_ball_self (by positivity)⟩).ne' measure_ball_lt_top.ne
  have hconst_le : ∫ _ in s, (-f y / 2) ≤ ∫ x in s, g x := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      hg_int.integrableOn hs_meas fun x hx ↦ ?_
    have hφ1 : φ x = 1 :=
      ballCutoff_apply_of_mem_closedBall _ _ (Metric.ball_subset_closedBall hx)
    have hfx : f x < f y / 2 :=
      (hδ_sub (Metric.ball_subset_ball (by linarith) hx)).2
    dsimp only [g]
    rw [hφ1, one_mul]
    linarith
  have hpos_int : 0 < ∫ x, g x := by
    have h1 : 0 < ∫ _ in s, (-f y / 2) := by
      rw [setIntegral_const, Measure.real, smul_eq_mul]
      exact mul_pos hs_pos (by linarith)
    exact h1.trans_le (hconst_le.trans (setIntegral_le_integral hg_int (.of_forall hg_nn)))
  have hneg_eq : ∫ x, g x = -(∫ x, φ x * f x) := integral_neg (fun x ↦ φ x * f x)
  linarith

private lemma sum_telescoping_prod {α : Type*} (b : ℕ → α → ℝ) (m : ℕ) (x : α) :
    ∑ j ∈ Finset.range m, b j x * ∏ i ∈ Finset.range j, (1 - b i x) =
      1 - ∏ i ∈ Finset.range m, (1 - b i x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]
    ring

private lemma exists_smooth_approx_open {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) :
    ∃ g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiff ℝ ∞ (g m)) ∧
      (∀ m, HasCompactSupport (g m)) ∧
      (∀ m x, 0 ≤ g m x ∧ g m x ≤ 1) ∧
      (∀ m x, g m x ≤ g (m + 1) x) ∧
      (∀ m, tsupport (g m) ⊆ U) ∧
      (∀ x, ⨆ m, ENNReal.ofReal (g m x) = U.indicator 1 x) := by
  classical
  obtain ⟨c, hc_dense⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin n))
  let f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦
    let p := Nat.unpair k
    let y := c p.1
    let r : ℝ := 1 / ((p.2 : ℝ) + 1)
    if Metric.closedBall y (2 * r) ⊆ U then
      (ballCutoff y r (2 * r) (by positivity) (lt_two_mul_self (by positivity)) :
        EuclideanSpace ℝ (Fin n) → ℝ)
    else
      0
  have hf_smooth : ∀ k, ContDiff ℝ ∞ (f k) := fun k ↦ by
    dsimp only [f]
    split_ifs
    · exact (ballCutoff _ _ _ _ _).smooth'
    · exact contDiff_const
  have hf_supp : ∀ k, HasCompactSupport (f k) := fun k ↦ by
    dsimp only [f]
    split_ifs
    · exact hasCompactSupport_ballCutoff _ _
    · exact HasCompactSupport.zero
  have hf_bounds : ∀ k x, 0 ≤ f k x ∧ f k x ≤ 1 := fun k x ↦ by
    dsimp only [f]
    split_ifs
    · exact ⟨ballCutoff_nonneg _ _ x, ballCutoff_le_one _ _ x⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hf_sub : ∀ k, tsupport (f k) ⊆ U := fun k ↦ by
    dsimp only [f]
    split_ifs with h
    · rwa [tsupport_ballCutoff_eq]
    · simp
  have hf_cover : ∀ x ∈ U, ∃ k, f k x = 1 := fun x hx ↦ by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨j, hj⟩ := exists_nat_gt (3 / δ)
    set r : ℝ := 1 / ((j : ℝ) + 1)
    have hr_pos : 0 < r := by positivity
    have h3r : 3 * r < δ := by
      have hj1 : 3 / δ < (j : ℝ) + 1 := by linarith
      have hmul : 3 < ((j : ℝ) + 1) * δ := by
        have := (div_lt_iff₀ hδ_pos).mp hj1
        linarith
      dsimp only [r]
      rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
      linarith
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hc_dense x r hr_pos
    refine ⟨Nat.pair i j, ?_⟩
    dsimp only [f]
    rw [Nat.unpair_pair]
    have hball_sub : Metric.closedBall (c i) (2 * r) ⊆ U := fun z hz ↦ by
      refine hδ_sub (Metric.mem_ball.mpr ?_)
      calc dist z x ≤ dist z (c i) + dist (c i) x := dist_triangle z (c i) x
        _ ≤ 2 * r + dist x (c i) := by
            rw [dist_comm (c i) x]; exact add_le_add (Metric.mem_closedBall.mp hz) le_rfl
        _ < 2 * r + r := by linarith [hi]
        _ = 3 * r := by ring
        _ < δ := h3r
    have hball_sub' : Metric.closedBall (c i) (2 * (1 / ((j : ℝ) + 1))) ⊆ U := hball_sub
    simp only [hball_sub', ↓reduceIte]
    exact ballCutoff_apply_of_mem_closedBall _ _ (Metric.mem_closedBall.mpr hi.le)
  let g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun m x ↦ 1 - ∏ k ∈ Finset.range m, (1 - f k x)
  have hprod_bounds : ∀ m x,
      0 ≤ ∏ k ∈ Finset.range m, (1 - f k x) ∧ ∏ k ∈ Finset.range m, (1 - f k x) ≤ 1 :=
    fun m x ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ]
        have hf1 := (hf_bounds m x).1
        have hf2 := (hf_bounds m x).2
        exact ⟨mul_nonneg ih.1 (by linarith), by nlinarith⟩
  have hg_tsupp : ∀ m, tsupport (g m) ⊆ ⋃ k ∈ Finset.range m, tsupport (f k) := fun m ↦ by
    have hclosed : IsClosed (⋃ k ∈ Finset.range m, tsupport (f k)) :=
      (Finset.finite_toSet _).isClosed_biUnion fun k _ ↦ isClosed_tsupport _
    refine closure_minimal (fun x hx ↦ ?_) hclosed
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have hprod1 : ∏ k ∈ Finset.range m, (1 - f k x) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        rw [image_eq_zero_of_notMem_tsupport (hnot k hk), sub_zero]
    exact hx (by dsimp only [g]; rw [hprod1, sub_self])
  have hprod_smooth : ∀ m, ContDiff ℝ ∞ (fun x ↦ ∏ k ∈ Finset.range m, (1 - f k x)) := fun m ↦ by
    induction m with
    | zero => simpa using contDiff_const
    | succ m ih =>
      have hpt : (fun x ↦ ∏ k ∈ Finset.range (m + 1), (1 - f k x)) =
          fun x ↦ (∏ k ∈ Finset.range m, (1 - f k x)) * (1 - f m x) := by
        ext x; exact Finset.prod_range_succ _ m
      rw [hpt]
      exact ih.mul (contDiff_const.sub (hf_smooth m))
  refine ⟨g, fun m ↦ ?_, fun m ↦ ?_, fun m x ↦ ?_, fun m x ↦ ?_, fun m ↦ ?_, fun x ↦ ?_⟩
  · exact contDiff_const.sub (hprod_smooth m)
  · have hcomp : IsCompact (⋃ k ∈ Finset.range m, tsupport (f k)) :=
      (Finset.finite_toSet _).isCompact_biUnion fun k _ ↦ hf_supp k
    exact hcomp.of_isClosed_subset (isClosed_tsupport _) (hg_tsupp m)
  · exact ⟨by linarith [(hprod_bounds m x).2], by linarith [(hprod_bounds m x).1]⟩
  · dsimp only [g]
    rw [Finset.prod_range_succ]
    have h1 := (hprod_bounds m x).1
    have h2 := (hf_bounds m x).1
    nlinarith
  · exact (hg_tsupp m).trans (Set.iUnion₂_subset fun k _ ↦ hf_sub k)
  · by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      obtain ⟨k₀, hk₀⟩ := hf_cover x hx
      refine le_antisymm
        (iSup_le fun m ↦ ENNReal.ofReal_le_one.mpr (by linarith [(hprod_bounds m x).1])) ?_
      refine le_iSup_of_le (k₀ + 1) ?_
      have hprod0 : ∏ k ∈ Finset.range (k₀ + 1), (1 - f k x) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self k₀)) (by rw [hk₀, sub_self])
      dsimp only [g]
      rw [hprod0, sub_zero, ENNReal.ofReal_one]
    · rw [Set.indicator_of_notMem hx]
      refine le_antisymm (iSup_le fun m ↦ ?_) zero_le
      have h0 : g m x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun hmem ↦ hx ((hg_tsupp m).trans (Set.iUnion₂_subset fun k _ ↦ hf_sub k) hmem)
      rw [h0, ENNReal.ofReal_zero]

/-! ### Global smooth density on `EuclideanSpace ℝ (Fin n)` -/

/-- Global smooth nonnegative unit-integral Lebesgue density for any infinitesimally invariant
probability measure of a smooth Hörmander diffusion on `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_smooth_density_euclideanSpace {n : ℕ} {κ : Type*} [Fintype κ]
    {V₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : κ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    [IsHormanderDiffusion V₀ V]
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsInfinitesimallyInvariantProbMeasure V₀ V μ) :
    ∃ ρ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      ∫ x, ρ x = 1 ∧ μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  choose r hr_pos ρ_loc hρ_smooth hρ_int using
    fun x₀ : EuclideanSpace ℝ (Fin n) ↦ exists_local_smooth_density_hormander hμ x₀
  -- Overlap agreement of local smooth densities
  have hoverlap : ∀ x₁ x₂ y : EuclideanSpace ℝ (Fin n),
      y ∈ Metric.ball x₁ (r x₁) → y ∈ Metric.ball x₂ (r x₂) → ρ_loc x₁ y = ρ_loc x₂ y := by
    intro x₁ x₂ y hy₁ hy₂
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp
      (Metric.isOpen_ball.inter Metric.isOpen_ball) y ⟨hy₁, hy₂⟩
    have hdiff_nn : ∀ a b : EuclideanSpace ℝ (Fin n),
        Metric.ball y δ ⊆ Metric.ball a (r a) → Metric.ball y δ ⊆ Metric.ball b (r b) →
        0 ≤ ρ_loc a y - ρ_loc b y := fun a b ha hb ↦ by
      refine nonneg_of_nonneg_integral_ball ((hρ_smooth a).continuous.sub (hρ_smooth b).continuous)
        (fun φ hφ_sm hφ_supp _ hφ_sub ↦ ?_) y (Metric.mem_ball_self hδ_pos)
      have hint_a : Integrable (fun x ↦ φ x * ρ_loc a x) :=
        (hφ_sm.continuous.mul (hρ_smooth a).continuous).integrable_of_hasCompactSupport
          hφ_supp.mul_right
      have hint_b : Integrable (fun x ↦ φ x * ρ_loc b x) :=
        (hφ_sm.continuous.mul (hρ_smooth b).continuous).integrable_of_hasCompactSupport
          hφ_supp.mul_right
      have hpt : (fun x ↦ φ x * (ρ_loc a - ρ_loc b) x) =
          fun x ↦ φ x * ρ_loc a x - φ x * ρ_loc b x := by ext x; simp only [Pi.sub_apply]; ring
      rw [hpt, integral_sub hint_a hint_b, ← hρ_int a φ hφ_sm hφ_supp (hφ_sub.trans ha),
        ← hρ_int b φ hφ_sm hφ_supp (hφ_sub.trans hb), sub_self]
    have h1 := hdiff_nn x₁ x₂ (hδ_sub.trans inter_subset_left) (hδ_sub.trans inter_subset_right)
    have h2 := hdiff_nn x₂ x₁ (hδ_sub.trans inter_subset_right) (hδ_sub.trans inter_subset_left)
    linarith
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ρ_loc x x
  have hρ_eq_loc : ∀ x₀ y, y ∈ Metric.ball x₀ (r x₀) → ρ y = ρ_loc x₀ y := fun x₀ y hy ↦
    hoverlap y x₀ y (Metric.mem_ball_self (hr_pos y)) hy
  have hρ_contDiff : ContDiff ℝ ∞ ρ := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    refine (hρ_smooth x₀).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr_pos x₀))] with y hy
    exact hρ_eq_loc x₀ y hy
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦ by
    refine nonneg_of_nonneg_integral_ball (hρ_smooth x).continuous
      (fun φ hφ_sm hφ_supp hφ_nn hφ_sub ↦ ?_) x (Metric.mem_ball_self (hr_pos x))
    rw [← hρ_int x φ hφ_sm hφ_supp hφ_sub]
    exact integral_nonneg hφ_nn
  -- Global integration against all C_c^∞ test functions via telescoping finite cover
  have hglobal_int : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, φ x ∂μ = ∫ x, φ x * ρ x := by
    intro φ hφ_sm hφ_supp
    have hcov : tsupport φ ⊆ ⋃ x : EuclideanSpace ℝ (Fin n), Metric.ball x (r x / 2) :=
      fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by linarith [hr_pos x])⟩
    obtain ⟨S, hS⟩ := hφ_supp.elim_finite_subcover (fun x ↦ Metric.ball x (r x / 2))
      (fun _ ↦ Metric.isOpen_ball) hcov
    let m : ℕ := Fintype.card S
    let eS : Fin m ≃ S := (Fintype.equivFin S).symm
    let b : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun j ↦
      if h : j < m then
        let x := (eS ⟨j, h⟩ : EuclideanSpace ℝ (Fin n))
        (ballCutoff x (r x / 2) (3 * r x / 4) (by linarith [hr_pos x])
          (by linarith [hr_pos x]) : EuclideanSpace ℝ (Fin n) → ℝ)
      else 0
    let ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun j z ↦ b j z * ∏ i ∈ Finset.range j, (1 - b i z)
    have hb_sm : ∀ j, ContDiff ℝ ∞ (b j) := fun j ↦ by
      dsimp only [b]; split_ifs
      · exact (ballCutoff _ _ _ _ _).smooth'
      · exact contDiff_const
    have hprod_b_sm : ∀ j, ContDiff ℝ ∞ (fun z ↦ ∏ i ∈ Finset.range j, (1 - b i z)) := fun j ↦ by
      induction j with
      | zero => simpa using contDiff_const
      | succ j ih =>
        have hpt : (fun z ↦ ∏ i ∈ Finset.range (j + 1), (1 - b i z)) =
            fun z ↦ (∏ i ∈ Finset.range j, (1 - b i z)) * (1 - b j z) := by
          ext z; exact Finset.prod_range_succ _ j
        rw [hpt]
        exact ih.mul (contDiff_const.sub (hb_sm j))
    have hψ_sm : ∀ j, ContDiff ℝ ∞ (ψ j) := fun j ↦ (hb_sm j).mul (hprod_b_sm j)
    have hφ_decomp : ∀ z, φ z = ∑ j ∈ Finset.range m, φ z * ψ j z := fun z ↦ by
      rw [← Finset.mul_sum]
      by_cases hz : z ∈ tsupport φ
      · obtain ⟨x, hxS, hzx⟩ := Set.mem_iUnion₂.mp (hS hz)
        let j₀ : Fin m := eS.symm ⟨x, hxS⟩
        have hbj₀ : b j₀.1 z = 1 := by
          dsimp only [b]
          simp only [j₀.2, ↓reduceDIte]
          have heq : (eS ⟨j₀.1, j₀.2⟩ : EuclideanSpace ℝ (Fin n)) = x := by
            change (eS j₀ : EuclideanSpace ℝ (Fin n)) = x
            simp [j₀]
          rw [heq]
          exact ballCutoff_apply_of_mem_closedBall _ _ (Metric.ball_subset_closedBall hzx)
        have hsum1 : ∑ j ∈ Finset.range m, ψ j z = 1 := by
          dsimp only [ψ]
          rw [sum_telescoping_prod]
          have hprod0 : ∏ i ∈ Finset.range m, (1 - b i z) = 0 :=
            Finset.prod_eq_zero (Finset.mem_range.mpr j₀.2) (by rw [hbj₀, sub_self])
          rw [hprod0, sub_zero]
        rw [hsum1, mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    have hpiece : ∀ j ∈ Finset.range m,
        ∫ z, φ z * ψ j z ∂μ = ∫ z, (φ z * ψ j z) * ρ z := fun j hj ↦ by
      have hjm : j < m := Finset.mem_range.mp hj
      set x := (eS ⟨j, hjm⟩ : EuclideanSpace ℝ (Fin n))
      have htsupp_sub : tsupport (fun z ↦ φ z * ψ j z) ⊆ Metric.ball x (r x) := by
        have h1 : tsupport (fun z ↦ φ z * ψ j z) ⊆ tsupport (b j) := by
          refine closure_mono fun z hz hb0 ↦ hz ?_
          dsimp only [ψ]; rw [hb0, zero_mul, mul_zero]
        have h2 : tsupport (b j) = Metric.closedBall x (3 * r x / 4) := by
          dsimp only [b]; simp only [hjm, ↓reduceDIte]; exact tsupport_ballCutoff_eq _ _
        exact h1.trans (h2 ▸ Metric.closedBall_subset_ball (by linarith [hr_pos x]))
      rw [hρ_int x (fun z ↦ φ z * ψ j z) (hφ_sm.mul (hψ_sm j)) hφ_supp.mul_right htsupp_sub]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      by_cases hz : z ∈ tsupport (fun w ↦ φ w * ψ j w)
      · rw [hρ_eq_loc x z (htsupp_sub hz)]
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
    have hint_μ : ∀ j ∈ Finset.range m, Integrable (fun z ↦ φ z * ψ j z) μ := fun j _ ↦
      (hφ_sm.continuous.mul (hψ_sm j).continuous).integrable_of_hasCompactSupport hφ_supp.mul_right
    have hint_vol : ∀ j ∈ Finset.range m, Integrable (fun z ↦ (φ z * ψ j z) * ρ z) := fun j _ ↦
      ((hφ_sm.continuous.mul (hψ_sm j).continuous).mul
        hρ_contDiff.continuous).integrable_of_hasCompactSupport hφ_supp.mul_right.mul_right
    have hlhs : ∫ z, φ z ∂μ = ∑ j ∈ Finset.range m, ∫ z, φ z * ψ j z ∂μ := by
      rw [← integral_finsetSum _ hint_μ]
      exact integral_congr_ae (.of_forall hφ_decomp)
    have hrhs : ∫ z, φ z * ρ z = ∑ j ∈ Finset.range m, ∫ z, (φ z * ψ j z) * ρ z := by
      rw [← integral_finsetSum _ hint_vol]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [← Finset.sum_mul, ← hφ_decomp z]
    rw [hlhs, hrhs]
    exact Finset.sum_congr rfl hpiece
  -- Equal measures on all open sets via monotone convergence
  have hopen : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U →
      μ U = (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) U := by
    intro U hU
    obtain ⟨g, hg_sm, hg_supp, hg_bd, hg_mono, _, hg_sup⟩ := exists_smooth_approx_open hU
    have hstep : ∀ m : ℕ,
        ∫⁻ x, ENNReal.ofReal (g m x) ∂μ =
          ∫⁻ x, ENNReal.ofReal (g m x) * ENNReal.ofReal (ρ x) ∂volume := fun m ↦ by
      have hint_μ : Integrable (g m) μ :=
        (hg_sm m).continuous.integrable_of_hasCompactSupport (hg_supp m)
      have hint_v : Integrable (fun x ↦ g m x * ρ x) volume :=
        ((hg_sm m).continuous.mul hρ_contDiff.continuous).integrable_of_hasCompactSupport
          (hg_supp m).mul_right
      rw [← ofReal_integral_eq_lintegral_ofReal hint_μ (.of_forall fun x ↦ (hg_bd m x).1),
        hglobal_int (g m) (hg_sm m) (hg_supp m),
        ofReal_integral_eq_lintegral_ofReal hint_v
          (.of_forall fun x ↦ mul_nonneg (hg_bd m x).1 (hρ_nn x))]
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.ofReal_mul (hg_bd m x).1]
    have hlhs : μ U = ⨆ m, ∫⁻ x, ENNReal.ofReal (g m x) ∂μ := by
      rw [← lintegral_iSup (fun m ↦ (hg_sm m).continuous.measurable.ennreal_ofReal)
        (monotone_nat_of_le_succ fun m x ↦ ENNReal.ofReal_le_ofReal (hg_mono m x))]
      simp_rw [hg_sup]
      rw [lintegral_indicator_one hU.measurableSet]
    have hrhs : (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) U =
        ⨆ m, ∫⁻ x, ENNReal.ofReal (g m x) * ENNReal.ofReal (ρ x) ∂volume := by
      rw [← lintegral_iSup
        (f := fun m x ↦ ENNReal.ofReal (g m x) * ENNReal.ofReal (ρ x))
        (fun m ↦ Measurable.mul (hg_sm m).continuous.measurable.ennreal_ofReal
          hρ_contDiff.continuous.measurable.ennreal_ofReal)
        (monotone_nat_of_le_succ fun m x ↦
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hg_mono m x)) zero_le),
        withDensity_apply _ hU.measurableSet, ← lintegral_indicator hU.measurableSet]
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.iSup_mul, hg_sup]
      by_cases hx : x ∈ U
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    rw [hlhs, hrhs]
    exact iSup_congr hstep
  have hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) :=
    ext_of_generate_finite {U | IsOpen U} BorelSpace.measurable_eq isPiSystem_isOpen
      hopen (hopen Set.univ isOpen_univ)
  have hint_one : ∫ x, ρ x = 1 := by
    have hlint : ∫⁻ x, ENNReal.ofReal (ρ x) ∂volume = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hμ_eq, measure_univ]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hρ_nn)
      hρ_contDiff.continuous.aestronglyMeasurable, hlint, ENNReal.toReal_one]
  exact ⟨ρ, hρ_contDiff, hρ_nn, hint_one, hμ_eq⟩

/-! ### Coordinate transport across continuous linear equivalences -/

private def pushVecField {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E ≃L[ℝ] F) (W : E → E) : F → F :=
  fun y ↦ Φ (W (Φ.symm y))

private lemma contDiff_pushVecField {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E ≃L[ℝ] F) {W : E → E} (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (pushVecField Φ W) :=
  Φ.contDiff.comp (hW.comp Φ.symm.contDiff)

private lemma vecFieldAct_pushVecField {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E ≃L[ℝ] F) (W : E → E) (G : F → ℝ) (y : F) :
    vecFieldAct (pushVecField Φ W) G y = vecFieldAct W (G ∘ Φ) (Φ.symm y) := by
  simp only [vecFieldAct_apply, lineDeriv, pushVecField]
  congr 1
  ext t
  simp only [Function.comp_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]

private lemma stratonovichDiffusionOp_pushVecField {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type*} [Fintype κ]
    (Φ : E ≃L[ℝ] F) (V₀ : E → E) (V : κ → E → E) (G : F → ℝ) (y : F) :
    stratonovichDiffusionOp (pushVecField Φ V₀) (fun k ↦ pushVecField Φ (V k)) G y =
      stratonovichDiffusionOp V₀ V (G ∘ Φ) (Φ.symm y) := by
  simp only [stratonovichDiffusionOp_apply, vecFieldAct_pushVecField]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomp : (vecFieldAct (pushVecField Φ (V k)) G) ∘ Φ = vecFieldAct (V k) (G ∘ Φ) := by
    ext x
    simp [Function.comp_apply, vecFieldAct_pushVecField]
  rw [hcomp]

private lemma lieBracket_pushVecField {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E ≃L[ℝ] F) {V W : E → E}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    VectorField.lieBracket ℝ (pushVecField Φ V) (pushVecField Φ W) =
      pushVecField Φ (VectorField.lieBracket ℝ V W) := by
  ext y
  have hdV : DifferentiableAt ℝ V (Φ.symm y) := (hV.differentiable (by simp)) (Φ.symm y)
  have hdW : DifferentiableAt ℝ W (Φ.symm y) := (hW.differentiable (by simp)) (Φ.symm y)
  have hfV : fderiv ℝ (pushVecField Φ V) y =
      Φ.toContinuousLinearMap.comp ((fderiv ℝ V (Φ.symm y)).comp Φ.symm.toContinuousLinearMap) := by
    have h1 : HasFDerivAt (pushVecField Φ V)
        (Φ.toContinuousLinearMap.comp
          ((fderiv ℝ V (Φ.symm y)).comp Φ.symm.toContinuousLinearMap)) y :=
      Φ.hasFDerivAt.comp y (hdV.hasFDerivAt.comp y Φ.symm.hasFDerivAt)
    exact h1.fderiv
  have hfW : fderiv ℝ (pushVecField Φ W) y =
      Φ.toContinuousLinearMap.comp ((fderiv ℝ W (Φ.symm y)).comp Φ.symm.toContinuousLinearMap) := by
    have h1 : HasFDerivAt (pushVecField Φ W)
        (Φ.toContinuousLinearMap.comp
          ((fderiv ℝ W (Φ.symm y)).comp Φ.symm.toContinuousLinearMap)) y :=
      Φ.hasFDerivAt.comp y (hdW.hasFDerivAt.comp y Φ.symm.hasFDerivAt)
    exact h1.fderiv
  rw [VectorField.lieBracket_eq, pushVecField, VectorField.lieBracket_eq]
  dsimp only
  rw [hfV, hfW]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, pushVecField,
    ContinuousLinearEquiv.symm_apply_apply, map_sub]

private lemma contDiff_of_mem_iteratedBracketSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ : Type*} {V₀ : E → E} {V : κ → E → E}
    (hV₀ : ContDiff ℝ ∞ V₀) (hV : ∀ k, ContDiff ℝ ∞ (V k)) :
    ∀ r : ℕ, ∀ W ∈ iteratedBracketSet V₀ V r, ContDiff ℝ ∞ W
  | 0, _, ⟨k, rfl⟩ => hV k
  | r + 1, W, Or.inl hW => contDiff_of_mem_iteratedBracketSet hV₀ hV r W hW
  | r + 1, _, Or.inr ⟨Y, hY, Or.inl ⟨k, rfl⟩⟩ => by
    have hY_sm := contDiff_of_mem_iteratedBracketSet hV₀ hV r Y hY
    rw [VectorField.lieBracket_eq]
    exact ((hY_sm.fderiv_right (m := ∞) (by simp)).clm_apply (hV k)).sub
      (((hV k).fderiv_right (m := ∞) (by simp)).clm_apply hY_sm)
  | r + 1, _, Or.inr ⟨Y, hY, Or.inr rfl⟩ => by
    have hY_sm := contDiff_of_mem_iteratedBracketSet hV₀ hV r Y hY
    rw [VectorField.lieBracket_eq]
    exact ((hY_sm.fderiv_right (m := ∞) (by simp)).clm_apply hV₀).sub
      ((hV₀.fderiv_right (m := ∞) (by simp)).clm_apply hY_sm)

private lemma pushVecField_mem_iteratedBracketSet {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type*}
    (Φ : E ≃L[ℝ] F) {V₀ : E → E} {V : κ → E → E}
    (hV₀ : ContDiff ℝ ∞ V₀) (hV : ∀ k, ContDiff ℝ ∞ (V k)) :
    ∀ r : ℕ, ∀ W ∈ iteratedBracketSet V₀ V r,
      pushVecField Φ W ∈ iteratedBracketSet (pushVecField Φ V₀) (fun k ↦ pushVecField Φ (V k)) r
  | 0, _, ⟨k, rfl⟩ => ⟨k, rfl⟩
  | r + 1, W, Or.inl hW => Or.inl (pushVecField_mem_iteratedBracketSet Φ hV₀ hV r W hW)
  | r + 1, _, Or.inr ⟨Y, hY, Or.inl ⟨k, rfl⟩⟩ => by
    have hY_sm := contDiff_of_mem_iteratedBracketSet hV₀ hV r Y hY
    refine Or.inr ⟨pushVecField Φ Y, pushVecField_mem_iteratedBracketSet Φ hV₀ hV r Y hY,
      Or.inl ⟨k, ?_⟩⟩
    exact (lieBracket_pushVecField Φ (hV k) hY_sm).symm
  | r + 1, _, Or.inr ⟨Y, hY, Or.inr rfl⟩ => by
    have hY_sm := contDiff_of_mem_iteratedBracketSet hV₀ hV r Y hY
    refine Or.inr ⟨pushVecField Φ Y, pushVecField_mem_iteratedBracketSet Φ hV₀ hV r Y hY,
      Or.inr ?_⟩
    exact (lieBracket_pushVecField Φ hV₀ hY_sm).symm

private lemma isHormanderDiffusion_pushVecField {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type*}
    (Φ : E ≃L[ℝ] F) {V₀ : E → E} {V : κ → E → E} [hDiff : IsHormanderDiffusion V₀ V] :
    IsHormanderDiffusion (pushVecField Φ V₀) (fun k ↦ pushVecField Φ (V k)) where
  contDiff_drift := contDiff_pushVecField Φ hDiff.contDiff_drift
  contDiff_diffusion k := contDiff_pushVecField Φ (hDiff.contDiff_diffusion k)
  hormander y := by
    obtain ⟨r, hr⟩ := hDiff.hormander (Φ.symm y)
    refine ⟨r, eq_top_iff.mpr fun v _ ↦ ?_⟩
    have hmem : Φ.symm v ∈ iteratedBracketSpanAt V₀ V r (Φ.symm y) := by rw [hr]; trivial
    have hmap : Submodule.map Φ.toLinearMap (iteratedBracketSpanAt V₀ V r (Φ.symm y)) ≤
        iteratedBracketSpanAt (pushVecField Φ V₀) (fun k ↦ pushVecField Φ (V k)) r y := by
      rw [iteratedBracketSpanAt_apply, Submodule.map_span, iteratedBracketSpanAt_apply,
        Submodule.span_le]
      rintro _ ⟨_, ⟨W, hW, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨pushVecField Φ W,
        pushVecField_mem_iteratedBracketSet Φ hDiff.contDiff_drift hDiff.contDiff_diffusion r W hW,
        rfl⟩
    have hv : v ∈ Submodule.map Φ.toLinearMap (iteratedBracketSpanAt V₀ V r (Φ.symm y)) :=
      ⟨Φ.symm v, hmem, Φ.apply_symm_apply v⟩
    exact hmap hv

private lemma isInfinitesimallyInvariantProbMeasure_map_pushVecField {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {κ : Type*} [Fintype κ] (Φ : E ≃L[ℝ] F) {V₀ : E → E} {V : κ → E → E}
    [hDiff : IsHormanderDiffusion V₀ V] {μ : Measure E}
    (hμ : IsInfinitesimallyInvariantProbMeasure V₀ V μ) :
    IsInfinitesimallyInvariantProbMeasure (pushVecField Φ V₀) (fun k ↦ pushVecField Φ (V k))
      (μ.map Φ) := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  rw [isInfinitesimallyInvariantProbMeasure_iff]
  refine ⟨⟨by rw [Measure.map_apply Φ.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩, fun G hG_sm hG_supp ↦ ?_⟩
  have hGΦ_sm : ContDiff ℝ ∞ (G ∘ Φ) := hG_sm.comp Φ.contDiff
  have hGΦ_supp : HasCompactSupport (G ∘ Φ) := hG_supp.comp_homeomorph Φ.toHomeomorph
  have hLG_sm : ContDiff ℝ ∞
      (stratonovichDiffusionOp (pushVecField Φ V₀) (fun k ↦ pushVecField Φ (V k)) G) := by
    rw [stratonovichDiffusionOp_def]
    refine (contDiff_vecFieldAct (contDiff_pushVecField Φ hDiff.contDiff_drift) hG_sm).add
      (contDiff_const.mul (ContDiff.sum fun k _ ↦
        contDiff_vecFieldAct (contDiff_pushVecField Φ (hDiff.contDiff_diffusion k))
          (contDiff_vecFieldAct (contDiff_pushVecField Φ (hDiff.contDiff_diffusion k)) hG_sm)))
  have hcomp : (stratonovichDiffusionOp (pushVecField Φ V₀)
      (fun k ↦ pushVecField Φ (V k)) G) ∘ Φ = stratonovichDiffusionOp V₀ V (G ∘ Φ) := by
    ext x
    simp only [Function.comp_apply, stratonovichDiffusionOp_pushVecField,
      ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨hint, hzero⟩ := hμ.2 (G ∘ Φ) hGΦ_sm hGΦ_supp
  refine ⟨(integrable_map_measure hLG_sm.continuous.aestronglyMeasurable
      Φ.continuous.measurable.aemeasurable).mpr (by rwa [hcomp]), ?_⟩
  rw [integral_map Φ.continuous.measurable.aemeasurable hLG_sm.continuous.aestronglyMeasurable]
  have hpt : (fun x ↦ stratonovichDiffusionOp (pushVecField Φ V₀)
      (fun k ↦ pushVecField Φ (V k)) G (Φ x)) = stratonovichDiffusionOp V₀ V (G ∘ Φ) := hcomp
  rw [hpt, hzero]

/-- **Hörmander's hypoellipticity theorem for infinitesimally invariant probability measures on
`ι → ℝ`:** every infinitesimally invariant probability measure of a smooth Hörmander diffusion
admits a smooth nonnegative unit-integral Lebesgue density. -/
theorem hormander_exists_smooth_density_proof {ι : Type u} {κ : Type v}
    [Fintype ι] [Fintype κ]
    {V₀ : (ι → ℝ) → (ι → ℝ)} {V : κ → (ι → ℝ) → (ι → ℝ)}
    [IsHormanderDiffusion V₀ V]
    {μ : Measure (ι → ℝ)}
    (hμ : IsInfinitesimallyInvariantProbMeasure V₀ V μ) :
    ∃ ρ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x = 1 ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  let n : ℕ := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let Φ_pi : (ι → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e
  let Φ : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Φ_pi.trans (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hDiff' : IsHormanderDiffusion (pushVecField Φ V₀) (fun k ↦ pushVecField Φ (V k)) :=
    isHormanderDiffusion_pushVecField Φ
  have hμ' : IsInfinitesimallyInvariantProbMeasure (pushVecField Φ V₀)
      (fun k ↦ pushVecField Φ (V k)) (μ.map Φ) :=
    isInfinitesimallyInvariantProbMeasure_map_pushVecField Φ hμ
  obtain ⟨ρ_E, hρ_E_sm, hρ_E_nn, _, hμ'_eq⟩ :=
    @exists_smooth_density_euclideanSpace n κ _ _ _ hDiff' (μ.map Φ) hμ'
  let ρ : (ι → ℝ) → ℝ := ρ_E ∘ Φ
  have hρ_sm : ContDiff ℝ ∞ ρ := hρ_E_sm.comp Φ.contDiff
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦ hρ_E_nn (Φ x)
  have hmp : MeasurePreserving Φ volume volume :=
    (PiLp.volume_preserving_toLp (Fin n)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) e)
  have hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
    ext s hs
    have hΦ_emb : MeasurableEmbedding Φ := Φ.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have himg_meas : MeasurableSet (Φ '' s) := hΦ_emb.measurableSet_image.mpr hs
    have hpre : Φ ⁻¹' (Φ '' s) = s := Set.preimage_image_eq s Φ.injective
    calc μ s = μ (Φ ⁻¹' (Φ '' s)) := by rw [hpre]
      _ = (μ.map Φ) (Φ '' s) := (Measure.map_apply Φ.continuous.measurable himg_meas).symm
      _ = (volume.withDensity (fun y ↦ ENNReal.ofReal (ρ_E y))) (Φ '' s) := by rw [hμ'_eq]
      _ = ∫⁻ y in Φ '' s, ENNReal.ofReal (ρ_E y) ∂volume := withDensity_apply _ himg_meas
      _ = ∫⁻ x in s, ENNReal.ofReal (ρ_E (Φ x)) ∂volume :=
          (hmp.setLIntegral_comp_emb hΦ_emb (fun y ↦ ENNReal.ofReal (ρ_E y)) s).symm
      _ = (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) s := (withDensity_apply _ hs).symm
  have hint_one : ∫ x, ρ x = 1 := by
    have hlint : ∫⁻ x, ENNReal.ofReal (ρ x) ∂volume = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hμ_eq, measure_univ]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hρ_nn)
      hρ_sm.continuous.aestronglyMeasurable, hlint, ENNReal.toReal_one]
  exact ⟨ρ, hρ_sm, hρ_nn, hint_one, hμ_eq⟩

end ProbabilityTheory
