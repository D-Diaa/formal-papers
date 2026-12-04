module

public import PaperLib.Analysis.CoronaCauchyBeltrami.ConjugateCollar
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Exterior Domain Geometry, Discrete Equicontinuity, and Morera Telescoping

Auxiliary lemmas for the continuum limit in `NeumannLimit`:
1. Exterior open domain `VOpen d := ball 0 1 \ ⋃ q ∈ S_Ω, Q(q)`, reference point `zRef d`,
   floor grid projection `gridCell`, and path-connectedness `joinedIn_VOpen_zRef`.
2. Local interior discrete harmonicity and uniform Lipschitz equicontinuity for `(W, v)` on closed
   balls inside `VOpen d` (`local_discrete_lipschitz`).
3. Countable Cantor diagonal extraction (`exists_subseq_forall_tendsto`), exact 4-corner discrete
   Cauchy–Riemann telescoping (`discrete_rect_sum_bound`), and Riemann-sum grid comparison
   (`riemann_sum_grid_approx`).
-/

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal Real Interval

namespace Complex

/-! ### Section 1: Exterior Domain `VOpen`, Grid Cell Projection, and Path-Connectedness -/

/-- Exterior open domain `𝔻 \ ⋃_{q ∈ S_Ω} Q(q)` where the Neumann potential and its harmonic
conjugate converge to a holomorphic function `Φ`. -/
@[expose] public def VOpen {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) : Set ℂ :=
  ball (0 : ℂ) 1 \ ⋃ q ∈ d.cc.sOmega, dyadicSquare q.1 q.2

/-- Reference point `((d.r₀ + 1) / 2 : ℝ)` in the outer annulus `{d.r₀ < ‖z‖ < 1} ⊆ VOpen d`. -/
@[expose] public def zRef {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) : ℂ :=
  (((d.r₀ + 1) / 2 : ℝ) : ℂ)

/-- Floor projection of `z ∈ ℂ` to a level-`k` integer grid cell. -/
@[expose] public def gridCell (k : ℕ) (z : ℂ) : ℤ × ℤ :=
  (⌊z.re * (2 : ℝ) ^ k⌋, ⌊z.im * (2 : ℝ) ^ k⌋)

public lemma zRef_def {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) :
    zRef d = (((d.r₀ + 1) / 2 : ℝ) : ℂ) := rfl

public lemma gridCell_def (k : ℕ) (z : ℂ) :
    gridCell k z = (⌊z.re * (2 : ℝ) ^ k⌋, ⌊z.im * (2 : ℝ) ^ k⌋) := rfl

public lemma two_pow_mul_dyadicSide (k : ℕ) : (2 : ℝ) ^ k * dyadicSide k = 1 := by
  simp only [dyadicSide_def]; rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]

public lemma mem_dyadicSquare_gridCell (k : ℕ) (z : ℂ) :
    z ∈ dyadicSquare k (gridCell k z) := by
  have hη : 0 < dyadicSide k := dyadicSide_pos k
  have hmul : (2 : ℝ) ^ k * dyadicSide k = 1 := two_pow_mul_dyadicSide k
  have hre1 : (⌊z.re * (2 : ℝ) ^ k⌋ : ℝ) ≤ z.re * (2 : ℝ) ^ k := Int.floor_le _
  have hre2 : z.re * (2 : ℝ) ^ k < (⌊z.re * (2 : ℝ) ^ k⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have him1 : (⌊z.im * (2 : ℝ) ^ k⌋ : ℝ) ≤ z.im * (2 : ℝ) ^ k := Int.floor_le _
  have him2 : z.im * (2 : ℝ) ^ k < (⌊z.im * (2 : ℝ) ^ k⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hre1 hη.le
    simpa [gridCell, mul_assoc, hmul] using this
  · have := mul_le_mul_of_nonneg_right hre2.le hη.le
    simpa [gridCell, mul_assoc, hmul] using this
  · have := mul_le_mul_of_nonneg_right him1 hη.le
    simpa [gridCell, mul_assoc, hmul] using this
  · have := mul_le_mul_of_nonneg_right him2.le hη.le
    simpa [gridCell, mul_assoc, hmul] using this

public lemma gridCell_dyadicCenter (k : ℕ) (p : ℤ × ℤ) :
    gridCell k (dyadicCenter k p) = p := by
  have hmul : dyadicSide k * (2 : ℝ) ^ k = 1 := by
    rw [mul_comm]; exact two_pow_mul_dyadicSide k
  have hfl : ∀ n : ℤ, ⌊((n : ℝ) + 1 / 2) * dyadicSide k * (2 : ℝ) ^ k⌋ = n := fun n ↦ by
    rw [mul_assoc, hmul, mul_one, Int.floor_eq_iff]
    constructor <;> linarith
  exact Prod.ext (hfl p.1) (hfl p.2)

public lemma norm_dyadicCenter_gridCell_sub (k : ℕ) (z : ℂ) :
    ‖dyadicCenter k (gridCell k z) - z‖ ≤ dyadicSide k := by
  have hz := mem_dyadicSquare_gridCell k z
  set p := gridCell k z
  have hre : |(dyadicCenter k p).re - z.re| ≤ dyadicSide k / 2 := by
    rw [abs_le]; dsimp only [wCenter_def]
    constructor <;> linarith [hz.1, hz.2.1]
  have him : |(dyadicCenter k p).im - z.im| ≤ dyadicSide k / 2 := by
    rw [abs_le]; dsimp only [wCenter_def]
    constructor <;> linarith [hz.2.2.1, hz.2.2.2]
  have hsq : ‖dyadicCenter k p - z‖ ^ 2 ≤ (dyadicSide k) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    have h1 : ((dyadicCenter k p).re - z.re) ^ 2 ≤ (dyadicSide k / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
    have h2 : ((dyadicCenter k p).im - z.im) ^ 2 ≤ (dyadicSide k / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
    nlinarith [sq_nonneg (dyadicSide k)]
  nlinarith [norm_nonneg (dyadicCenter k p - z), dyadicSide_pos k]

public lemma norm_dyadicCenter_sub_le (k : ℕ) (p q : ℤ × ℤ) :
    ‖dyadicCenter k p - dyadicCenter k q‖ ≤
      ((|p.1 - q.1| : ℝ) + (|p.2 - q.2| : ℝ)) * dyadicSide k := by
  have hη : 0 < dyadicSide k := dyadicSide_pos k
  have hre : (dyadicCenter k p - dyadicCenter k q).re = ((p.1 - q.1 : ℤ) : ℝ) * dyadicSide k := by
    simp only [Complex.sub_re, wCenter_def, Int.cast_sub]; ring
  have him : (dyadicCenter k p - dyadicCenter k q).im = ((p.2 - q.2 : ℤ) : ℝ) * dyadicSide k := by
    simp only [Complex.sub_im, wCenter_def, Int.cast_sub]; ring
  calc ‖dyadicCenter k p - dyadicCenter k q‖
      ≤ |(dyadicCenter k p - dyadicCenter k q).re| + |(dyadicCenter k p - dyadicCenter k q).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |((p.1 - q.1 : ℤ) : ℝ)| * dyadicSide k + |((p.2 - q.2 : ℤ) : ℝ)| * dyadicSide k := by
        rw [hre, him, abs_mul, abs_mul, abs_of_pos hη]
    _ = ((|p.1 - q.1| : ℝ) + (|p.2 - q.2| : ℝ)) * dyadicSide k := by push_cast; ring

public lemma isOpen_VOpen {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) : IsOpen (VOpen d) := by
  refine isOpen_ball.sdiff ?_
  exact (d.cc.sOmega.isCompact_biUnion fun q _ ↦ isCompact_dyadicSquare q.1 q.2).isClosed

public lemma outerAnnulus_subset_VOpen {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) {z : ℂ} (hz1 : d.r₀ < ‖z‖) (hz2 : ‖z‖ < 1) :
    z ∈ VOpen d := by
  refine ⟨mem_ball_zero_iff.mpr hz2, fun hmem ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp hmem with ⟨q, hq, hzq⟩
  linarith [d.cc.hS_Ω_rad q hq z hzq]

public lemma zRef_mem_VOpen {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) : zRef d ∈ VOpen d := by
  have hn : ‖zRef d‖ = (d.r₀ + 1) / 2 := by
    unfold zRef
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [d.hr₀_nonneg])]
  exact outerAnnulus_subset_VOpen d (by rw [hn]; linarith [d.hr₀_lt])
    (by rw [hn]; linarith [d.hr₀_lt])

public lemma dyadicSquare_subset_VOpen_of_A2 {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ}
    {A₂ : Finset ℂ} (d : CarlesonContour δ u₁ u₂ A₁ A₂) (j : Fin d.cc.N)
    {w : ℕ × ℤ × ℤ} (hw : w ∈ d.cc.A2 j) : dyadicSquare w.1 w.2 ⊆ VOpen d := by
  intro z hz
  have hz_U : z ∈ gridThickening d.cc.M₀ (d.cc.fillCells j) :=
    d.cc.hU_sup j (Set.mem_biUnion (d.cc.hA2_sub j hw) hz)
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    have hrad : ‖z‖ ≤ (d.r₀ + 1) / 2 := mem_closedBall_zero_iff.mp (d.cc.hU_rad j hz_U)
    exact mem_ball_zero_iff.mpr (by linarith [d.hr₀_lt])
  refine ⟨hz_ball, fun hmem ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp hmem with ⟨q, hq, hzq⟩
  have hsep := d.cc.hA2_sep_Ω j w hw z hz q hq z hzq
  rw [sub_self, norm_zero] at hsep
  linarith [dyadicSide_pos w.1]

private lemma joinedIn_of_seg_sub {U : Set ℂ} {z w : ℂ} (h : segment ℝ z w ⊆ U) :
    JoinedIn U z w :=
  ⟨⟨⟨fun t : unitInterval ↦ (1 - (t : ℝ)) • z + (t : ℝ) • w, by fun_prop⟩,
    by simp, by simp⟩, fun t ↦ h ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.2.2, t.2.1,
      sub_add_cancel _ _, rfl⟩⟩

private lemma joinedIn_outerAnnulus {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) {z : ℂ} (hz1 : d.r₀ < ‖z‖) (hz2 : ‖z‖ < 1) :
    JoinedIn (VOpen d) z (zRef d) := by
  have hz_pos : 0 < ‖z‖ := by linarith [d.hr₀_nonneg]
  let w : ℂ := (((d.r₀ + 1) / 2 / ‖z‖ : ℝ) : ℂ) * z
  have hw_norm : ‖w‖ = (d.r₀ + 1) / 2 := by
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := d.hr₀_nonneg; positivity),
      div_mul_cancel₀ _ hz_pos.ne']
  have hseg1 : JoinedIn (VOpen d) z w := by
    refine joinedIn_of_seg_sub fun u hu ↦ ?_
    rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
    have hu_eq : a • z + b • w = ((a + b * ((d.r₀ + 1) / 2 / ‖z‖) : ℝ) : ℂ) * z := by
      dsimp [w]; push_cast; ring
    have hc_nn : 0 ≤ a + b * ((d.r₀ + 1) / 2 / ‖z‖) := by
      have := d.hr₀_nonneg; positivity
    have hun : ‖a • z + b • w‖ = a * ‖z‖ + b * ((d.r₀ + 1) / 2) := by
      rw [hu_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nn, add_mul, mul_assoc,
        div_mul_cancel₀ _ hz_pos.ne']
    exact outerAnnulus_subset_VOpen d (by rw [hun]; nlinarith [d.hr₀_lt])
      (by rw [hun]; nlinarith [d.hr₀_lt])
  have hw_eq : w = (((d.r₀ + 1) / 2 : ℝ) : ℂ) * Complex.exp ((Complex.arg w : ℂ) * I) := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm] at h; exact h.symm
  have hseg2 : JoinedIn (VOpen d) w (zRef d) := by
    let γ : unitInterval → ℂ := fun t ↦
      (((d.r₀ + 1) / 2 : ℝ) : ℂ) * Complex.exp (((1 - (t : ℝ)) * Complex.arg w : ℂ) * I)
    refine ⟨⟨⟨γ, by fun_prop⟩, ?_, ?_⟩, fun t ↦ ?_⟩
    · dsimp [γ]; simp only [sub_zero, one_mul]; exact hw_eq.symm
    · dsimp [γ]; simp [zRef]
    · have hn : ‖γ t‖ = (d.r₀ + 1) / 2 := by
        dsimp [γ]
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [d.hr₀_nonneg]),
          show (((1 - (t : ℝ)) * Complex.arg w : ℂ) * I) =
            (((1 - (t : ℝ)) * Complex.arg w : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      exact outerAnnulus_subset_VOpen d (by change d.r₀ < ‖γ t‖; rw [hn]; linarith [d.hr₀_lt])
        (by change ‖γ t‖ < 1; rw [hn]; linarith [d.hr₀_lt])
  exact hseg1.trans hseg2

private lemma biUnion_S_Ω_eq_M0 {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) :
    (⋃ q ∈ d.cc.sOmega, dyadicSquare q.1 q.2) =
      ⋃ p ∈ gridRefine d.cc.M₀ d.cc.sOmega, dyadicSquare d.cc.M₀ p :=
  (biUnion_gridRefine_eq (fun q hq ↦ by have := d.cc.hM q (d.cc.hS_Ω_sub hq); omega)).symm

private lemma exists_nudge_nonint (x s ε : ℝ) (hs : 0 < s) (hε : 0 < ε) :
    ∃ δx : ℝ, 0 < δx ∧ δx < min ε (s / 2) ∧ ∀ n : ℤ, (x + δx) ≠ (n : ℝ) * s := by
  set d₁ : ℝ := min ε (s / 2) / 3
  set d₂ : ℝ := 2 * min ε (s / 2) / 3
  have hd_pos : 0 < min ε (s / 2) := lt_min hε (by positivity)
  by_cases h1 : ∀ n : ℤ, x + d₁ ≠ (n : ℝ) * s
  · exact ⟨d₁, by positivity, by dsimp [d₁]; linarith, h1⟩
  · push Not at h1
    obtain ⟨n₁, hn₁⟩ := h1
    refine ⟨d₂, by positivity, by dsimp [d₂]; linarith, fun n₂ hn₂ ↦ ?_⟩
    have hdiff : ((n₂ - n₁ : ℤ) : ℝ) * s = d₂ - d₁ := by push_cast; linarith
    have hpos : (0 : ℝ) < ((n₂ - n₁ : ℤ) : ℝ) * s := by
      rw [hdiff]; dsimp [d₁, d₂]; linarith
    have hlt : ((n₂ - n₁ : ℤ) : ℝ) * s < s := by
      rw [hdiff]; dsimp [d₁, d₂]; linarith [min_le_right ε (s / 2)]
    have h1' : (0 : ℤ) < n₂ - n₁ := by
      have : (0 : ℝ) < ((n₂ - n₁ : ℤ) : ℝ) := by nlinarith
      exact_mod_cast this
    have h2' : n₂ - n₁ < 1 := by
      have : ((n₂ - n₁ : ℤ) : ℝ) < 1 := by nlinarith
      exact_mod_cast this
    omega

private lemma escape_endpoint_norm_gt {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) {t : ℤ × ℤ}
    (ht : d.cc.R + 3 ≤ max |t.1| |t.2|) :
    (d.r₀ + 1) / 2 < ‖dyadicCenter d.cc.M₀ t‖ := by
  by_contra hle; push Not at hle
  have hc_rad : ‖dyadicCenter d.cc.M₀ t‖ ≤ (d.r₀ + 7) / 8 := by linarith [d.hr₀_lt]
  have hc_ball : dyadicCenter d.cc.M₀ t ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (by linarith [d.hr₀_lt])
  obtain ⟨n, p, hW, hmem⟩ := exists_isWhitneySub_mem (contourSubdiv δ) hc_ball
  have hqW : (n, p) ∈ d.cc.wAll :=
    d.cc.hW_cov (n, p) hW ⟨dyadicCenter d.cc.M₀ t, hmem, mem_closedBall_zero_iff.mpr hc_rad⟩
  have hnM : n ≤ d.cc.M₀ := by have := d.cc.hM (n, p) hqW; omega
  rw [← biUnion_gridRefineSquare_eq hnM p] at hmem
  rcases Set.mem_iUnion₂.mp hmem with ⟨r, hr, hcr⟩
  have hrt : r = t := by
    have hs : 0 < dyadicSide d.cc.M₀ := dyadicSide_pos d.cc.M₀
    have hre1 : (r.1 : ℝ) * dyadicSide d.cc.M₀ ≤ ((t.1 : ℝ) + 1 / 2) * dyadicSide d.cc.M₀ :=
      hcr.1
    have hre2 : ((t.1 : ℝ) + 1 / 2) * dyadicSide d.cc.M₀ ≤
        ((r.1 : ℝ) + 1) * dyadicSide d.cc.M₀ := hcr.2.1
    have him1 : (r.2 : ℝ) * dyadicSide d.cc.M₀ ≤ ((t.2 : ℝ) + 1 / 2) * dyadicSide d.cc.M₀ :=
      hcr.2.2.1
    have him2 : ((t.2 : ℝ) + 1 / 2) * dyadicSide d.cc.M₀ ≤
        ((r.2 : ℝ) + 1) * dyadicSide d.cc.M₀ := hcr.2.2.2
    have hx1 : (r.1 : ℝ) ≤ (t.1 : ℝ) + 1 / 2 := by nlinarith
    have hx2 : (t.1 : ℝ) + 1 / 2 ≤ (r.1 : ℝ) + 1 := by nlinarith
    have hy1 : (r.2 : ℝ) ≤ (t.2 : ℝ) + 1 / 2 := by nlinarith
    have hy2 : (t.2 : ℝ) + 1 / 2 ≤ (r.2 : ℝ) + 1 := by nlinarith
    have hrx : r.1 = t.1 := by
      have : r.1 ≤ t.1 := by
        by_contra h; push Not at h
        have : (t.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast h
        linarith
      have : t.1 ≤ r.1 := by
        by_contra h; push Not at h
        have : (r.1 : ℝ) + 1 ≤ (t.1 : ℝ) := by exact_mod_cast h
        linarith
      omega
    have hry : r.2 = t.2 := by
      have : r.2 ≤ t.2 := by
        by_contra h; push Not at h
        have : (t.2 : ℝ) + 1 ≤ (r.2 : ℝ) := by exact_mod_cast h
        linarith
      have : t.2 ≤ r.2 := by
        by_contra h; push Not at h
        have : (r.2 : ℝ) + 1 ≤ (t.2 : ℝ) := by exact_mod_cast h
        linarith
      omega
    exact Prod.ext hrx hry
  subst hrt
  have hleR := d.cc.hW_R (n, p) hqW r hr
  omega

private lemma seg_adj4_subset_VOpen {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) {p q : ℤ × ℤ}
    (hp : p ∉ gridRefine d.cc.M₀ d.cc.sOmega) (hq : q ∉ gridRefine d.cc.M₀ d.cc.sOmega)
    (hadj : gridAdj4 p q) (hpn : ‖dyadicCenter d.cc.M₀ p‖ ≤ (d.r₀ + 1) / 2) :
    segment ℝ (dyadicCenter d.cc.M₀ p) (dyadicCenter d.cc.M₀ q) ⊆ VOpen d := by
  set M₀ := d.cc.M₀; set s := dyadicSide M₀
  have hs : 0 < s := dyadicSide_pos M₀
  intro u hu
  rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
  have hdist : ‖dyadicCenter M₀ q - dyadicCenter M₀ p‖ = s := by
    rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have h1 : dyadicCenter M₀ q - dyadicCenter M₀ p =
          ((((q.1 - p.1 : ℤ) : ℝ) * s : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [wCenter_def, s]; ring
        · simp [wCenter_def, hy, s]
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hs]
      have hq' : |q.1 - p.1| = 1 := by rw [abs_sub_comm]; exact hx
      have : |((q.1 - p.1 : ℤ) : ℝ)| = 1 := by exact_mod_cast hq'
      rw [this, one_mul]
    · have h1 : dyadicCenter M₀ q - dyadicCenter M₀ p =
          ((((q.2 - p.2 : ℤ) : ℝ) * s : ℝ) : ℂ) * I := by
        apply Complex.ext
        · simp [wCenter_def, hx, s]
        · simp [wCenter_def, s]; ring
      rw [h1, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos hs]
      have hq' : |q.2 - p.2| = 1 := by rw [abs_sub_comm]; exact hy
      have : |((q.2 - p.2 : ℤ) : ℝ)| = 1 := by exact_mod_cast hq'
      rw [this, one_mul]
  have hun : ‖a • dyadicCenter M₀ p + b • dyadicCenter M₀ q‖ < 1 := by
    have heq : a • dyadicCenter M₀ p + b • dyadicCenter M₀ q =
        dyadicCenter M₀ p + b • (dyadicCenter M₀ q - dyadicCenter M₀ p) := by
      have ha' : a = 1 - b := by linarith
      rw [ha', sub_smul, one_smul, smul_sub]; abel
    rw [heq]
    calc ‖dyadicCenter M₀ p + b • (dyadicCenter M₀ q - dyadicCenter M₀ p)‖
        ≤ ‖dyadicCenter M₀ p‖ + ‖b • (dyadicCenter M₀ q - dyadicCenter M₀ p)‖ := norm_add_le _ _
      _ = ‖dyadicCenter M₀ p‖ + b * s := by
          rw [norm_smul, Real.norm_of_nonneg hb, hdist]
      _ ≤ (d.r₀ + 1) / 2 + s := by nlinarith [hs]
      _ < 1 := by linarith [d.cc.hM_small, d.hr₀_lt]
  refine ⟨mem_ball_zero_iff.mpr hun, fun hmem ↦ ?_⟩
  rw [biUnion_S_Ω_eq_M0] at hmem
  rcases Set.mem_iUnion₂.mp hmem with ⟨r, hr, hur⟩
  have hure : (a • dyadicCenter M₀ p + b • dyadicCenter M₀ q).re =
      (a * ((p.1 : ℝ) + 1 / 2) + b * ((q.1 : ℝ) + 1 / 2)) * s := by
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, wCenter_def, s]; ring
  have huim : (a • dyadicCenter M₀ p + b • dyadicCenter M₀ q).im =
      (a * ((p.2 : ℝ) + 1 / 2) + b * ((q.2 : ℝ) + 1 / 2)) * s := by
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, wCenter_def, s]; ring
  have hx1 : (r.1 : ℝ) ≤ a * ((p.1 : ℝ) + 1 / 2) + b * ((q.1 : ℝ) + 1 / 2) := by
    nlinarith [hur.1, hure, hs]
  have hx2 : a * ((p.1 : ℝ) + 1 / 2) + b * ((q.1 : ℝ) + 1 / 2) ≤ (r.1 : ℝ) + 1 := by
    nlinarith [hur.2.1, hure, hs]
  have hy1 : (r.2 : ℝ) ≤ a * ((p.2 : ℝ) + 1 / 2) + b * ((q.2 : ℝ) + 1 / 2) := by
    nlinarith [hur.2.2.1, huim, hs]
  have hy2 : a * ((p.2 : ℝ) + 1 / 2) + b * ((q.2 : ℝ) + 1 / 2) ≤ (r.2 : ℝ) + 1 := by
    nlinarith [hur.2.2.2, huim, hs]
  rcases hadj with ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩
  · have hreq : r.2 = p.2 := by
      have hcomb : a * ((p.2 : ℝ) + 1 / 2) + b * ((q.2 : ℝ) + 1 / 2) = (p.2 : ℝ) + 1 / 2 := by
        rw [← hdy]; linear_combination ((p.2 : ℝ) + 1 / 2) * hab
      rw [hcomb] at hy1 hy2
      have h1 : r.2 ≤ p.2 := by
        by_contra h; push Not at h
        have : (p.2 : ℝ) + 1 ≤ (r.2 : ℝ) := by exact_mod_cast h
        linarith
      have h2 : p.2 ≤ r.2 := by
        by_contra h; push Not at h
        have : (r.2 : ℝ) + 1 ≤ (p.2 : ℝ) := by exact_mod_cast h
        linarith
      omega
    have hpx : r.1 = p.1 ∨ r.1 = q.1 := by
      have hlo : (min p.1 q.1 : ℝ) + 1 / 2 ≤ a * ((p.1 : ℝ) + 1 / 2) + b * ((q.1 : ℝ) + 1 / 2) := by
        have hp1 : (min p.1 q.1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast min_le_left p.1 q.1
        have hq1 : (min p.1 q.1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast min_le_right p.1 q.1
        have h1 := mul_le_mul_of_nonneg_left (show (min p.1 q.1 : ℝ) + 1 / 2 ≤ (p.1 : ℝ) + 1 / 2
          by linarith) ha
        have h2 := mul_le_mul_of_nonneg_left (show (min p.1 q.1 : ℝ) + 1 / 2 ≤ (q.1 : ℝ) + 1 / 2
          by linarith) hb
        have h3 : a * ((min p.1 q.1 : ℝ) + 1 / 2) + b * ((min p.1 q.1 : ℝ) + 1 / 2) =
            (min p.1 q.1 : ℝ) + 1 / 2 := by linear_combination ((min p.1 q.1 : ℝ) + 1 / 2) * hab
        linarith
      have hhi : a * ((p.1 : ℝ) + 1 / 2) + b * ((q.1 : ℝ) + 1 / 2) ≤ (max p.1 q.1 : ℝ) + 1 / 2 := by
        have hp1 : (p.1 : ℝ) ≤ (max p.1 q.1 : ℝ) := by exact_mod_cast le_max_left p.1 q.1
        have hq1 : (q.1 : ℝ) ≤ (max p.1 q.1 : ℝ) := by exact_mod_cast le_max_right p.1 q.1
        have h1 := mul_le_mul_of_nonneg_left (show (p.1 : ℝ) + 1 / 2 ≤ (max p.1 q.1 : ℝ) + 1 / 2
          by linarith) ha
        have h2 := mul_le_mul_of_nonneg_left (show (q.1 : ℝ) + 1 / 2 ≤ (max p.1 q.1 : ℝ) + 1 / 2
          by linarith) hb
        have h3 : a * ((max p.1 q.1 : ℝ) + 1 / 2) + b * ((max p.1 q.1 : ℝ) + 1 / 2) =
            (max p.1 q.1 : ℝ) + 1 / 2 := by linear_combination ((max p.1 q.1 : ℝ) + 1 / 2) * hab
        linarith
      have h1 : min p.1 q.1 ≤ r.1 := by
        by_contra h; push Not at h
        have : (r.1 : ℝ) + 1 ≤ (min p.1 q.1 : ℝ) := by exact_mod_cast h
        linarith
      have h2 : r.1 ≤ max p.1 q.1 := by
        by_contra h; push Not at h
        have : (max p.1 q.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast h
        linarith
      have : p.1 - q.1 = 1 ∨ p.1 - q.1 = -1 := abs_eq (by norm_num) |>.mp hdx
      omega
    rcases hpx with h1 | h1
    · exact hp (by rwa [show p = r from Prod.ext h1.symm hreq.symm])
    · exact hq (by rwa [show q = r from Prod.ext h1.symm (by omega)])
  · have hreq : r.1 = p.1 := by
      have hcomb : a * ((p.1 : ℝ) + 1 / 2) + b * ((q.1 : ℝ) + 1 / 2) = (p.1 : ℝ) + 1 / 2 := by
        rw [← hdx]; linear_combination ((p.1 : ℝ) + 1 / 2) * hab
      rw [hcomb] at hx1 hx2
      have h1 : r.1 ≤ p.1 := by
        by_contra h; push Not at h
        have : (p.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast h
        linarith
      have h2 : p.1 ≤ r.1 := by
        by_contra h; push Not at h
        have : (r.1 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast h
        linarith
      omega
    have hpy : r.2 = p.2 ∨ r.2 = q.2 := by
      have hlo : (min p.2 q.2 : ℝ) + 1 / 2 ≤ a * ((p.2 : ℝ) + 1 / 2) + b * ((q.2 : ℝ) + 1 / 2) := by
        have hp2 : (min p.2 q.2 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast min_le_left p.2 q.2
        have hq2 : (min p.2 q.2 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast min_le_right p.2 q.2
        have h1 := mul_le_mul_of_nonneg_left (show (min p.2 q.2 : ℝ) + 1 / 2 ≤ (p.2 : ℝ) + 1 / 2
          by linarith) ha
        have h2 := mul_le_mul_of_nonneg_left (show (min p.2 q.2 : ℝ) + 1 / 2 ≤ (q.2 : ℝ) + 1 / 2
          by linarith) hb
        have h3 : a * ((min p.2 q.2 : ℝ) + 1 / 2) + b * ((min p.2 q.2 : ℝ) + 1 / 2) =
            (min p.2 q.2 : ℝ) + 1 / 2 := by linear_combination ((min p.2 q.2 : ℝ) + 1 / 2) * hab
        linarith
      have hhi : a * ((p.2 : ℝ) + 1 / 2) + b * ((q.2 : ℝ) + 1 / 2) ≤ (max p.2 q.2 : ℝ) + 1 / 2 := by
        have hp2 : (p.2 : ℝ) ≤ (max p.2 q.2 : ℝ) := by exact_mod_cast le_max_left p.2 q.2
        have hq2 : (q.2 : ℝ) ≤ (max p.2 q.2 : ℝ) := by exact_mod_cast le_max_right p.2 q.2
        have h1 := mul_le_mul_of_nonneg_left (show (p.2 : ℝ) + 1 / 2 ≤ (max p.2 q.2 : ℝ) + 1 / 2
          by linarith) ha
        have h2 := mul_le_mul_of_nonneg_left (show (q.2 : ℝ) + 1 / 2 ≤ (max p.2 q.2 : ℝ) + 1 / 2
          by linarith) hb
        have h3 : a * ((max p.2 q.2 : ℝ) + 1 / 2) + b * ((max p.2 q.2 : ℝ) + 1 / 2) =
            (max p.2 q.2 : ℝ) + 1 / 2 := by linear_combination ((max p.2 q.2 : ℝ) + 1 / 2) * hab
        linarith
      have h1 : min p.2 q.2 ≤ r.2 := by
        by_contra h; push Not at h
        have : (r.2 : ℝ) + 1 ≤ (min p.2 q.2 : ℝ) := by exact_mod_cast h
        linarith
      have h2 : r.2 ≤ max p.2 q.2 := by
        by_contra h; push Not at h
        have : (max p.2 q.2 : ℝ) + 1 ≤ (r.2 : ℝ) := by exact_mod_cast h
        linarith
      have : p.2 - q.2 = 1 ∨ p.2 - q.2 = -1 := abs_eq (by norm_num) |>.mp hdy
      omega
    rcases hpy with h1 | h1
    · exact hp (by rwa [show p = r from Prod.ext hreq.symm h1.symm])
    · exact hq (by rwa [show q = r from Prod.ext (by omega) h1.symm])

public lemma joinedIn_VOpen_zRef {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) {z : ℂ} (hz : z ∈ VOpen d) :
    JoinedIn (VOpen d) z (zRef d) := by
  by_cases hout : d.r₀ < ‖z‖
  · exact joinedIn_outerAnnulus d hout (mem_ball_zero_iff.mp hz.1)
  · push Not at hout
    set M₀ := d.cc.M₀; set s := dyadicSide M₀
    have hs : 0 < s := dyadicSide_pos M₀
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp (isOpen_VOpen d) z hz
    set ε : ℝ := min (ε₀ / 2) ((1 - d.r₀) / 32)
    have hε : 0 < ε := lt_min (by positivity) (by linarith [d.hr₀_lt])
    obtain ⟨δx, hδx0, hδx1, hnx⟩ := exists_nudge_nonint z.re s (ε / 2) hs (by positivity)
    obtain ⟨δy, hδy0, hδy1, hny⟩ := exists_nudge_nonint z.im s (ε / 2) hs (by positivity)
    let z' : ℂ := ((z.re + δx : ℝ) : ℂ) + ((z.im + δy : ℝ) : ℂ) * I
    have hz'_dist : ‖z' - z‖ < ε := by
      have h1 : ‖z' - z‖ ≤ |(z' - z).re| + |(z' - z).im| := Complex.norm_le_abs_re_add_abs_im _
      have hre : (z' - z).re = δx := by dsimp [z']; simp
      have him : (z' - z).im = δy := by dsimp [z']; simp
      rw [hre, him, abs_of_pos hδx0, abs_of_pos hδy0] at h1
      linarith [min_le_left (ε / 2) (s / 2)]
    have hz'_sub : segment ℝ z z' ⊆ VOpen d := fun u hu ↦ by
      rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
      refine hball (mem_ball.mpr ?_)
      rw [dist_eq_norm]
      have heq : a • z + b • z' - z = b • (z' - z) := by
        have ha' : a = 1 - b := by linarith
        rw [ha', sub_smul, one_smul, smul_sub]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg hb]
      have hε_le : ε ≤ ε₀ / 2 := min_le_left _ _
      nlinarith [hz'_dist, hε]
    have hj1 : JoinedIn (VOpen d) z z' := joinedIn_of_seg_sub hz'_sub
    have hz'_V : z' ∈ VOpen d := hz'_sub (right_mem_segment ℝ z z')
    set p₀ := gridCell M₀ z'
    have hz'_strict : (p₀.1 : ℝ) * s < z'.re ∧ z'.re < ((p₀.1 : ℝ) + 1) * s ∧
        (p₀.2 : ℝ) * s < z'.im ∧ z'.im < ((p₀.2 : ℝ) + 1) * s := by
      have hsq := mem_dyadicSquare_gridCell M₀ z'
      have hre_eq : z'.re = z.re + δx := by dsimp [z']; simp
      have him_eq : z'.im = z.im + δy := by dsimp [z']; simp
      refine ⟨lt_of_le_of_ne hsq.1 (Ne.symm (by rw [hre_eq]; exact hnx p₀.1)),
        lt_of_le_of_ne hsq.2.1 (by rw [hre_eq]; exact_mod_cast hnx (p₀.1 + 1)),
        lt_of_le_of_ne hsq.2.2.1 (Ne.symm (by rw [him_eq]; exact hny p₀.2)),
        lt_of_le_of_ne hsq.2.2.2 (by rw [him_eq]; exact_mod_cast hny (p₀.2 + 1))⟩
    have hp₀_not : p₀ ∉ gridRefine M₀ d.cc.sOmega := fun hp₀ ↦ hz'_V.2 <| by
      rw [biUnion_S_Ω_eq_M0]; exact Set.mem_biUnion hp₀ (mem_dyadicSquare_gridCell M₀ z')
    have hc_p₀_norm : ‖dyadicCenter M₀ p₀‖ ≤ (d.r₀ + 1) / 2 := by
      have h1 : ‖dyadicCenter M₀ p₀ - z'‖ ≤ s := norm_dyadicCenter_gridCell_sub M₀ z'
      have h2 : ‖z'‖ ≤ d.r₀ + ε := by
        have := norm_sub_norm_le z' z; linarith [hz'_dist]
      have h3 : ‖dyadicCenter M₀ p₀‖ ≤ ‖z'‖ + s := by
        have := norm_sub_norm_le (dyadicCenter M₀ p₀) z'; linarith
      linarith [min_le_right (ε₀ / 2) ((1 - d.r₀) / 32), d.cc.hM_small, d.hr₀_lt]
    have hj2 : JoinedIn (VOpen d) z' (dyadicCenter M₀ p₀) := by
      refine joinedIn_of_seg_sub fun u hu ↦ ?_
      rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
      have hun : ‖a • z' + b • dyadicCenter M₀ p₀‖ < 1 := by
        have h2 : ‖z'‖ ≤ (d.r₀ + 1) / 2 := by
          have := norm_sub_norm_le z' z
          linarith [hz'_dist, min_le_right (ε₀ / 2) ((1 - d.r₀) / 32), d.hr₀_lt]
        have hm1 := mul_le_mul_of_nonneg_left h2 ha
        have hm2 := mul_le_mul_of_nonneg_left hc_p₀_norm hb
        have hsum : a * ((d.r₀ + 1) / 2) + b * ((d.r₀ + 1) / 2) = (d.r₀ + 1) / 2 := by
          linear_combination ((d.r₀ + 1) / 2) * hab
        calc ‖a • z' + b • dyadicCenter M₀ p₀‖
            ≤ a * ‖z'‖ + b * ‖dyadicCenter M₀ p₀‖ := by
              simpa [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
                norm_add_le (a • z') (b • dyadicCenter M₀ p₀)
          _ ≤ (d.r₀ + 1) / 2 := by linarith
          _ < 1 := by linarith [d.hr₀_lt]
      refine ⟨mem_ball_zero_iff.mpr hun, fun hmem ↦ ?_⟩
      rw [biUnion_S_Ω_eq_M0] at hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨r, hr, hur⟩
      have hstrict_comb : ∀ {l x y u : ℝ}, l < x → x < u → l < y → y < u →
          l < a * x + b * y ∧ a * x + b * y < u := fun {l x y u} hlx hxu hly hyu ↦ by
        have hlo : l < a * x + b * y := by
          rcases ha.eq_or_lt with rfl | ha'
          · have hb1 : b = 1 := by linarith
            rw [hb1]; linarith
          · have h1 := mul_lt_mul_of_pos_left hlx ha'
            have h2 := mul_le_mul_of_nonneg_left hly.le hb
            have h3 : a * l + b * l = l := by linear_combination l * hab
            linarith
        have hhi : a * x + b * y < u := by
          rcases ha.eq_or_lt with rfl | ha'
          · have hb1 : b = 1 := by linarith
            rw [hb1]; linarith
          · have h1 := mul_lt_mul_of_pos_left hxu ha'
            have h2 := mul_le_mul_of_nonneg_left hyu.le hb
            have h3 : a * u + b * u = u := by linear_combination u * hab
            linarith
        exact ⟨hlo, hhi⟩
      have hure : (p₀.1 : ℝ) * s < (a • z' + b • dyadicCenter M₀ p₀).re ∧
          (a • z' + b • dyadicCenter M₀ p₀).re < ((p₀.1 : ℝ) + 1) * s := by
        have hc : (dyadicCenter M₀ p₀).re = ((p₀.1 : ℝ) + 1 / 2) * s := rfl
        have hu' : (a • z' + b • dyadicCenter M₀ p₀).re =
            a * z'.re + b * (dyadicCenter M₀ p₀).re := by simp
        rw [hu', hc]
        exact hstrict_comb hz'_strict.1 hz'_strict.2.1 (by nlinarith) (by nlinarith)
      have huim : (p₀.2 : ℝ) * s < (a • z' + b • dyadicCenter M₀ p₀).im ∧
          (a • z' + b • dyadicCenter M₀ p₀).im < ((p₀.2 : ℝ) + 1) * s := by
        have hc : (dyadicCenter M₀ p₀).im = ((p₀.2 : ℝ) + 1 / 2) * s := rfl
        have hu' : (a • z' + b • dyadicCenter M₀ p₀).im =
            a * z'.im + b * (dyadicCenter M₀ p₀).im := by simp
        rw [hu', hc]
        exact hstrict_comb hz'_strict.2.2.1 hz'_strict.2.2.2 (by nlinarith) (by nlinarith)
      have hrx : r.1 = p₀.1 := by
        have h1 : (r.1 : ℝ) < (p₀.1 : ℝ) + 1 := by nlinarith [hur.1, hure.2, hs]
        have h2 : (p₀.1 : ℝ) < (r.1 : ℝ) + 1 := by nlinarith [hur.2.1, hure.1, hs]
        have : r.1 < p₀.1 + 1 := by exact_mod_cast h1
        have : p₀.1 < r.1 + 1 := by exact_mod_cast h2
        omega
      have hry : r.2 = p₀.2 := by
        have h1 : (r.2 : ℝ) < (p₀.2 : ℝ) + 1 := by nlinarith [hur.2.2.1, huim.2, hs]
        have h2 : (p₀.2 : ℝ) < (r.2 : ℝ) + 1 := by nlinarith [hur.2.2.2, huim.1, hs]
        have : r.2 < p₀.2 + 1 := by exact_mod_cast h1
        have : p₀.2 < r.2 + 1 := by exact_mod_cast h2
        omega
      exact hp₀_not (by rwa [show p₀ = r from Prod.ext hrx.symm hry.symm])
    obtain ⟨t, htR, hpath⟩ := d.cc.hS_Ω_escape p₀ hp₀_not
    have ht_gt : (d.r₀ + 1) / 2 < ‖dyadicCenter M₀ t‖ := escape_endpoint_norm_gt d htR
    have hwalk : ∀ {p : ℤ × ℤ}, GridPath4 (fun x ↦ x ∉ gridRefine M₀ d.cc.sOmega) p t →
        ‖dyadicCenter M₀ p‖ ≤ (d.r₀ + 1) / 2 →
        ∃ q : ℤ × ℤ, dyadicCenter M₀ q ∈ VOpen d ∧ d.r₀ < ‖dyadicCenter M₀ q‖ ∧
          JoinedIn (VOpen d) (dyadicCenter M₀ p) (dyadicCenter M₀ q) := by
      intro p hp
      refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
      · intro hle; linarith
      · intro a b hab _ ih han
        have hseg := seg_adj4_subset_VOpen d hab.1 hab.2.1 hab.2.2 han
        have hjab : JoinedIn (VOpen d) (dyadicCenter M₀ a) (dyadicCenter M₀ b) :=
          joinedIn_of_seg_sub hseg
        by_cases hbn : ‖dyadicCenter M₀ b‖ ≤ (d.r₀ + 1) / 2
        · obtain ⟨q, hqV, hqn, hjbq⟩ := ih hbn
          exact ⟨q, hqV, hqn, hjab.trans hjbq⟩
        · push Not at hbn
          exact ⟨b, hseg (right_mem_segment ℝ _ _), by linarith [d.hr₀_lt], hjab⟩
    obtain ⟨q, hqV, hqn, hj3⟩ := hwalk hpath hc_p₀_norm
    exact (hj1.trans (hj2.trans hj3)).trans
      (joinedIn_outerAnnulus d hqn (mem_ball_zero_iff.mp hqV.1))

/-! ### Section 2: Local Discrete Harmonicity, Exact Discrete CR, and Equicontinuity -/

public lemma discLap_add_of_vGrid_interior {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ}
    {A₂ : Finset ℂ} (d : CarlesonContour δ u₁ u₂ A₁ A₂) {k : ℕ}
    {U F : ℤ × ℤ → ℝ} (hF_lap : ∀ p ∈ vGrid d k, discLapNeu (omegaGrid d k) F p = -discLap U p)
    {p : ℤ × ℤ} (hp : p ∈ vGrid d k)
    (h1 : (p.1 + 1, p.2) ∉ omegaGrid d k) (h2 : (p.1 - 1, p.2) ∉ omegaGrid d k)
    (h3 : (p.1, p.2 + 1) ∉ omegaGrid d k) (h4 : (p.1, p.2 - 1) ∉ omegaGrid d k) :
    discLap (fun q ↦ U q + F q) p = 0 := by
  have hneu : discLapNeu (omegaGrid d k) F p = discLap F p := by
    simp only [discLapNeu_def, nbrsNeu_def]
    have hfilt : (nbrs4 p).filter (fun q ↦ q ∉ omegaGrid d k) = nbrs4 p := by
      refine Finset.filter_true_of_mem fun q hq ↦ ?_
      simp only [nbrs4_def, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
    rw [hfilt, discLap_def]
  rw [discLap_add, ← hneu, hF_lap p hp]; ring

public lemma cell_not_mem_omegaGrid_of_VOpen {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ}
    {A₂ : Finset ℂ} (d : CarlesonContour δ u₁ u₂ A₁ A₂) {k : ℕ} (hk : d.cc.M₀ ≤ k)
    {p : ℤ × ℤ} (hp : dyadicCenter k p ∈ VOpen d) : p ∈ vGrid d k := by
  refine Finset.mem_sdiff.mpr ⟨mem_diskGrid_iff.mpr hp.1, fun hpΩ ↦ hp.2 ?_⟩
  have h1 : dyadicCenter k p ∈ ⋃ r ∈ omegaGrid d k, dyadicSquare k r :=
    Set.mem_biUnion hpΩ (dyadicCenter_mem_square k p)
  simp only [omegaGrid_def] at h1
  rwa [biUnion_gridRefineSet_eq hk, biUnion_gridRefine_eq (fun q hq ↦ by
    have := d.cc.hM q (d.cc.hS_Ω_sub hq); omega)] at h1

public lemma local_discrete_lipschitz {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) {k : ℕ} (hk : d.cc.M₀ ≤ k)
    {U F : ℤ × ℤ → ℝ} {M_W : ℝ} (hMW : 0 ≤ M_W)
    (hF_lap : ∀ p ∈ vGrid d k, discLapNeu (omegaGrid d k) F p = -discLap U p)
    (hdiv : ∀ p ∈ diskGrid k, discDiv (discFluxX (omegaGrid d k) U F)
      (discFluxY (omegaGrid d k) U F) p = 0)
    (hW_bd : ∀ p ∈ diskGrid k, |U p + F p| ≤ M_W)
    {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall z₀ (3 * ρ) ⊆ VOpen d)
    (hη_small : dyadicSide k ≤ ρ / 16) :
    let W : ℤ × ℤ → ℝ := fun p ↦ U p + F p
    let v : ℤ × ℤ → ℝ := discConj (discFluxX (omegaGrid d k) U F) (discFluxY (omegaGrid d k) U F)
    ∀ z₁ ∈ closedBall z₀ ρ, ∀ z₂ ∈ closedBall z₀ ρ,
      |W (gridCell k z₂) - W (gridCell k z₁)| ≤
        (240000 * M_W / ρ) * (‖z₂ - z₁‖ + dyadicSide k) ∧
      |v (gridCell k z₂) - v (gridCell k z₁)| ≤
        (240000 * M_W / ρ) * (‖z₂ - z₁‖ + dyadicSide k) := by
  intro W v z₁ hz₁ z₂ hz₂
  set η := dyadicSide k
  have hη : 0 < η := dyadicSide_pos k
  set R : ℤ := ⌊ρ / (4 * η)⌋
  have hR_ge : 4 ≤ R := by
    refine Int.le_floor.mpr ?_
    rw [le_div_iff₀ (by positivity : 0 < 4 * η)]; push_cast; linarith
  have hR_le : (R : ℝ) * η ≤ ρ / 4 := by
    have hfl : (R : ℝ) ≤ ρ / (4 * η) := Int.floor_le _
    have := mul_le_mul_of_nonneg_right hfl hη.le
    calc (R : ℝ) * η ≤ ρ / (4 * η) * η := this
      _ = ρ / 4 := by field_simp [hη.ne']
  have hR_lb : ρ / (8 * η) ≤ (R : ℝ) := by
    have hfl : ρ / (4 * η) - 1 < (R : ℝ) := by linarith [Int.lt_floor_add_one (ρ / (4 * η))]
    have h1 : (1 : ℝ) ≤ ρ / (8 * η) := by rw [one_le_div (by positivity)]; linarith
    have heq : ρ / (4 * η) = ρ / (8 * η) + ρ / (8 * η) := by ring
    linarith
  have hB_le : 15000 * M_W / (R : ℝ) ≤ 120000 * M_W / ρ * η := by
    have h1 : 15000 * M_W / (R : ℝ) ≤ 15000 * M_W / (ρ / (8 * η)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hR_lb
    have heq : 15000 * M_W / (ρ / (8 * η)) = 120000 * M_W / ρ * η := by
      field_simp [hρ.ne', hη.ne']; ring
    linarith
  set B : ℝ := 120000 * M_W / ρ * η
  have hstep_W : ∀ r : ℤ × ℤ, ‖dyadicCenter k r - z₀‖ ≤ (5 / 2 : ℝ) * ρ - 2 * η →
      |discDx W r| ≤ B ∧ |discDy W r| ≤ B := fun r hr ↦ by
    have hbox_sub : ∀ s ∈ discBox r R,
        s ∈ vGrid d k ∧ (s.1 + 1, s.2) ∉ omegaGrid d k ∧ (s.1 - 1, s.2) ∉ omegaGrid d k ∧
        (s.1, s.2 + 1) ∉ omegaGrid d k ∧ (s.1, s.2 - 1) ∉ omegaGrid d k := fun s hs ↦ by
      rcases Finset.mem_product.mp hs with ⟨hx, hy⟩
      rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
      rcases Finset.mem_Icc.mp hy with ⟨hy1, hy2⟩
      have hsr : ‖dyadicCenter k s - dyadicCenter k r‖ ≤ 2 * (R : ℝ) * η := by
        have h1 := norm_dyadicCenter_sub_le k s r
        have hax : (|s.1 - r.1| : ℝ) ≤ (R : ℝ) := by
          exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |s.1 - r.1| ≤ R)
        have hay : (|s.2 - r.2| : ℝ) ≤ (R : ℝ) := by
          exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |s.2 - r.2| ≤ R)
        nlinarith
      have hmemV : ∀ t : ℤ × ℤ, |t.1 - s.1| + |t.2 - s.2| ≤ 1 → t ∈ vGrid d k := fun t ht ↦ by
        have hts : ‖dyadicCenter k t - dyadicCenter k s‖ ≤ η := by
          have h1 := norm_dyadicCenter_sub_le k t s
          have h2 : (|t.1 - s.1| : ℝ) + (|t.2 - s.2| : ℝ) ≤ 1 := by exact_mod_cast ht
          nlinarith
        have htz : dyadicCenter k t ∈ closedBall z₀ (3 * ρ) := by
          rw [mem_closedBall, dist_eq_norm]
          have htri := norm_add_le (dyadicCenter k t - dyadicCenter k s)
            (dyadicCenter k s - dyadicCenter k r + (dyadicCenter k r - z₀))
          have htri2 := norm_add_le (dyadicCenter k s - dyadicCenter k r) (dyadicCenter k r - z₀)
          have heq : dyadicCenter k t - z₀ = (dyadicCenter k t - dyadicCenter k s) +
              (dyadicCenter k s - dyadicCenter k r + (dyadicCenter k r - z₀)) := by ring
          rw [heq]; linarith
        exact cell_not_mem_omegaGrid_of_VOpen d hk (hball htz)
      refine ⟨hmemV s (by simp),
        (Finset.mem_sdiff.mp (hmemV (s.1 + 1, s.2) (by norm_num))).2,
        (Finset.mem_sdiff.mp (hmemV (s.1 - 1, s.2) (by norm_num))).2,
        (Finset.mem_sdiff.mp (hmemV (s.1, s.2 + 1) (by norm_num))).2,
        (Finset.mem_sdiff.mp (hmemV (s.1, s.2 - 1) (by norm_num))).2⟩
    have hbd : ∀ s ∈ discBox r R, |W s| ≤ M_W := fun s hs ↦
      hW_bd s (Finset.mem_sdiff.mp (hbox_sub s hs).1).1
    have hlap : ∀ s ∈ discBox r R, discLap W s = 0 := fun s hs ↦ by
      obtain ⟨h0, h1, h2, h3, h4⟩ := hbox_sub s hs
      exact discLap_add_of_vGrid_interior d hF_lap h0 h1 h2 h3 h4
    exact ⟨(abs_discDx_le_of_discLap_zero (by omega) hMW hbd hlap).trans hB_le,
      (abs_discDy_le_of_discLap_zero (by omega) hMW hbd hlap).trans hB_le⟩
  set p₁ := gridCell k z₁; set p₂ := gridCell k z₂
  have hp₁_z : ‖dyadicCenter k p₁ - z₁‖ ≤ η := norm_dyadicCenter_gridCell_sub k z₁
  have hp₂_z : ‖dyadicCenter k p₂ - z₂‖ ≤ η := norm_dyadicCenter_gridCell_sub k z₂
  have h1z₀ : ‖z₁ - z₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hz₁
  have h2z₀ : ‖z₂ - z₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hz₂
  have hcell_dist : ∀ x y : ℤ, min p₁.1 p₂.1 ≤ x → x ≤ max p₁.1 p₂.1 →
      min p₁.2 p₂.2 ≤ y → y ≤ max p₁.2 p₂.2 →
      ‖dyadicCenter k (x, y) - z₀‖ ≤ 2 * ρ + 2 * η := fun x y hx1 hx2 hy1 hy2 ↦ by
    have hre_bd : ∀ p : ℤ × ℤ, ‖dyadicCenter k p - z₀‖ ≤ ρ + η →
        |(dyadicCenter k p).re - z₀.re| ≤ ρ + η := fun p hp ↦
      (Complex.abs_re_le_norm (dyadicCenter k p - z₀)).trans hp
    have him_bd : ∀ p : ℤ × ℤ, ‖dyadicCenter k p - z₀‖ ≤ ρ + η →
        |(dyadicCenter k p).im - z₀.im| ≤ ρ + η := fun p hp ↦
      (Complex.abs_im_le_norm (dyadicCenter k p - z₀)).trans hp
    have hp1n : ‖dyadicCenter k p₁ - z₀‖ ≤ ρ + η := by
      have := norm_add_le (dyadicCenter k p₁ - z₁) (z₁ - z₀)
      simpa [sub_add_sub_cancel] using this.trans (by linarith)
    have hp2n : ‖dyadicCenter k p₂ - z₀‖ ≤ ρ + η := by
      have := norm_add_le (dyadicCenter k p₂ - z₂) (z₂ - z₀)
      simpa [sub_add_sub_cancel] using this.trans (by linarith)
    have hre_xy : |(dyadicCenter k (x, y)).re - z₀.re| ≤ ρ + η := by
      have h1 := abs_le.mp (hre_bd p₁ hp1n); have h2 := abs_le.mp (hre_bd p₂ hp2n)
      rcases le_total p₁.1 p₂.1 with h | h
      · have hx1' : (p₁.1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : p₁.1 ≤ x)
        have hx2' : (x : ℝ) ≤ (p₂.1 : ℝ) := by exact_mod_cast (by omega : x ≤ p₂.1)
        dsimp only [wCenter_def] at h1 h2 ⊢
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      · have hx1' : (p₂.1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : p₂.1 ≤ x)
        have hx2' : (x : ℝ) ≤ (p₁.1 : ℝ) := by exact_mod_cast (by omega : x ≤ p₁.1)
        dsimp only [wCenter_def] at h1 h2 ⊢
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have him_xy : |(dyadicCenter k (x, y)).im - z₀.im| ≤ ρ + η := by
      have h1 := abs_le.mp (him_bd p₁ hp1n); have h2 := abs_le.mp (him_bd p₂ hp2n)
      rcases le_total p₁.2 p₂.2 with h | h
      · have hy1' : (p₁.2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : p₁.2 ≤ y)
        have hy2' : (y : ℝ) ≤ (p₂.2 : ℝ) := by exact_mod_cast (by omega : y ≤ p₂.2)
        dsimp only [wCenter_def] at h1 h2 ⊢
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      · have hy1' : (p₂.2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : p₂.2 ≤ y)
        have hy2' : (y : ℝ) ≤ (p₁.2 : ℝ) := by exact_mod_cast (by omega : y ≤ p₁.2)
        dsimp only [wCenter_def] at h1 h2 ⊢
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hsum : |(dyadicCenter k (x, y) - z₀).re| + |(dyadicCenter k (x, y) - z₀).im| ≤
        2 * (ρ + η) := by
      simpa [Complex.sub_re, Complex.sub_im] using
        (add_le_add hre_xy him_xy).trans_eq (by ring)
    exact (Complex.norm_le_abs_re_add_abs_im (dyadicCenter k (x, y) - z₀)).trans
      (by linarith)
  have hsteps_le : ((|p₂.1 - p₁.1| : ℝ) + (|p₂.2 - p₁.2| : ℝ)) * η ≤
      2 * (‖z₂ - z₁‖ + η) := by
    have hre1 : |(p₂.1 - p₁.1 : ℝ) * η| ≤ |z₂.re - z₁.re| + η := by
      have h1 := mem_dyadicSquare_gridCell k z₁
      have h2 := mem_dyadicSquare_gridCell k z₂
      rw [abs_le]
      have ha : |z₂.re - z₁.re| ≥ z₂.re - z₁.re ∧ |z₂.re - z₁.re| ≥ z₁.re - z₂.re :=
        ⟨le_abs_self _, by rw [abs_sub_comm]; exact le_abs_self _⟩
      constructor <;> linarith [h1.1, h1.2.1, h2.1, h2.2.1, ha.1, ha.2]
    have him1 : |(p₂.2 - p₁.2 : ℝ) * η| ≤ |z₂.im - z₁.im| + η := by
      have h1 := mem_dyadicSquare_gridCell k z₁
      have h2 := mem_dyadicSquare_gridCell k z₂
      rw [abs_le]
      have ha : |z₂.im - z₁.im| ≥ z₂.im - z₁.im ∧ |z₂.im - z₁.im| ≥ z₁.im - z₂.im :=
        ⟨le_abs_self _, by rw [abs_sub_comm]; exact le_abs_self _⟩
      constructor <;> linarith [h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2, ha.1, ha.2]
    rw [abs_mul, abs_of_pos hη] at hre1 him1
    have hre2 : |z₂.re - z₁.re| ≤ ‖z₂ - z₁‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z₂ - z₁)
    have him2 : |z₂.im - z₁.im| ≤ ‖z₂ - z₁‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (z₂ - z₁)
    rw [add_mul]; linarith
  have hB_scale : ((|p₂.1 - p₁.1| : ℝ) + (|p₂.2 - p₁.2| : ℝ)) * B ≤
      (240000 * M_W / ρ) * (‖z₂ - z₁‖ + η) := by
    have heq : ((|p₂.1 - p₁.1| : ℝ) + (|p₂.2 - p₁.2| : ℝ)) * B =
        (120000 * M_W / ρ) * (((|p₂.1 - p₁.1| : ℝ) + (|p₂.2 - p₁.2| : ℝ)) * η) := by
      dsimp [B]; ring
    have heq2 : (120000 * M_W / ρ) * (2 * (‖z₂ - z₁‖ + η)) =
        (240000 * M_W / ρ) * (‖z₂ - z₁‖ + η) := by ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hsteps_le (by positivity : 0 ≤ 120000 * M_W / ρ)
    linarith
  have hW_horiz : |W (p₂.1, p₁.2) - W p₁| ≤ (|p₂.1 - p₁.1| : ℝ) * B := by
    rw [← sumInt_telescope (fun x ↦ W (x, p₁.2)) p₁.1 p₂.1]
    refine abs_sumInt_le fun x hx1 hx2 ↦ ?_
    have hdist := hcell_dist x p₁.2 hx1 (by omega) (min_le_left _ _) (le_max_left _ _)
    exact (hstep_W (x, p₁.2) (by linarith)).1
  have hW_vert : |W p₂ - W (p₂.1, p₁.2)| ≤ (|p₂.2 - p₁.2| : ℝ) * B := by
    rw [← sumInt_telescope (fun y ↦ W (p₂.1, y)) p₁.2 p₂.2]
    refine abs_sumInt_le fun y hy1 hy2 ↦ ?_
    have hdist := hcell_dist p₂.1 y (min_le_right _ _) (le_max_right _ _) hy1 (by omega)
    exact (hstep_W (p₂.1, y) (by linarith)).2
  have hV_horiz : |v (p₂.1, p₁.2) - v p₁| ≤ (|p₂.1 - p₁.1| : ℝ) * B := by
    have h := abs_discConj_sub_horiz (x₁ := p₁.1) (x₂ := p₂.1) (y := p₁.2) hdiv (B := B)
      fun i hi1 hi2 ↦ by
        have hdist := hcell_dist i p₁.2 (by omega) hi2 (min_le_left _ _) (le_max_left _ _)
        have hci : dyadicCenter k (i, p₁.2) ∈ closedBall z₀ (3 * ρ) := by
          rw [mem_closedBall, dist_eq_norm]; linarith
        have hci2 : dyadicCenter k (i, p₁.2 + 1) ∈ closedBall z₀ (3 * ρ) := by
          rw [mem_closedBall, dist_eq_norm]
          have h1 := norm_dyadicCenter_sub_le k (i, p₁.2 + 1) (i, p₁.2)
          have h2 : ‖dyadicCenter k (i, p₁.2 + 1) - dyadicCenter k (i, p₁.2)‖ ≤ η := by
            simpa using h1
          have htri := norm_add_le (dyadicCenter k (i, p₁.2 + 1) - dyadicCenter k (i, p₁.2))
            (dyadicCenter k (i, p₁.2) - z₀)
          simpa [sub_add_sub_cancel] using htri.trans (by linarith)
        have hvi := cell_not_mem_omegaGrid_of_VOpen d hk (hball hci)
        have hvi2 := cell_not_mem_omegaGrid_of_VOpen d hk (hball hci2)
        have hJy : discFluxY (omegaGrid d k) U F (i, p₁.2) = discDy W (i, p₁.2) := by
          dsimp [discFluxY_def, discDy_def, W]
          simp only [(Finset.mem_sdiff.mp hvi).2, (Finset.mem_sdiff.mp hvi2).2, or_self,
            ↓reduceIte]; ring
        exact ⟨(Finset.mem_sdiff.mp hvi).1, by rw [hJy]; exact (hstep_W (i, p₁.2) (by linarith)).2⟩
    simpa [v] using h
  have hV_vert : |v p₂ - v (p₂.1, p₁.2)| ≤ (|p₂.2 - p₁.2| : ℝ) * B := by
    have h := abs_discConj_sub_vert (Jx := discFluxX (omegaGrid d k) U F)
      (Jy := discFluxY (omegaGrid d k) U F) (x := p₂.1) (y₁ := p₁.2) (y₂ := p₂.2) (B := B)
      fun j hj1 hj2 ↦ by
        have hdist := hcell_dist p₂.1 j (min_le_right _ _) (le_max_right _ _) (by omega) hj2
        have hcj : dyadicCenter k (p₂.1, j) ∈ closedBall z₀ (3 * ρ) := by
          rw [mem_closedBall, dist_eq_norm]; linarith
        have hcj2 : dyadicCenter k (p₂.1 + 1, j) ∈ closedBall z₀ (3 * ρ) := by
          rw [mem_closedBall, dist_eq_norm]
          have h1 := norm_dyadicCenter_sub_le k (p₂.1 + 1, j) (p₂.1, j)
          have h2 : ‖dyadicCenter k (p₂.1 + 1, j) - dyadicCenter k (p₂.1, j)‖ ≤ η := by
            simpa using h1
          have htri := norm_add_le (dyadicCenter k (p₂.1 + 1, j) - dyadicCenter k (p₂.1, j))
            (dyadicCenter k (p₂.1, j) - z₀)
          simpa [sub_add_sub_cancel] using htri.trans (by linarith)
        have hvj := cell_not_mem_omegaGrid_of_VOpen d hk (hball hcj)
        have hvj2 := cell_not_mem_omegaGrid_of_VOpen d hk (hball hcj2)
        have hJx : discFluxX (omegaGrid d k) U F (p₂.1, j) = discDx W (p₂.1, j) := by
          dsimp [discFluxX_def, discDx_def, W]
          simp only [(Finset.mem_sdiff.mp hvj).2, (Finset.mem_sdiff.mp hvj2).2, or_self,
            ↓reduceIte]; ring
        rw [hJx]; exact (hstep_W (p₂.1, j) (by linarith)).1
    simpa [v] using h
  have hW_tri := abs_add_le (W p₂ - W (p₂.1, p₁.2)) (W (p₂.1, p₁.2) - W p₁)
  have hV_tri := abs_add_le (v p₂ - v (p₂.1, p₁.2)) (v (p₂.1, p₁.2) - v p₁)
  rw [sub_add_sub_cancel] at hW_tri hV_tri
  exact ⟨by linarith [hB_scale], by linarith [hB_scale]⟩

/-! ### Section 3: Countable Diagonal Extraction and Discrete Morera Telescoping -/

/-- Cantor diagonal extraction for a countable family of bounded complex sequences. -/
public lemma exists_subseq_forall_tendsto {α : Type*} [Countable α]
    (F : α → ℕ → ℂ) (hbdd : ∀ a : α, ∃ M : ℝ, ∀ n, ‖F a n‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a : α, ∃ L : ℂ, Tendsto (fun n ↦ F a (φ n)) atTop (𝓝 L) := by
  by_cases hne : Nonempty α
  · obtain ⟨e, he⟩ := exists_surjective_nat α
    have hstep : ∀ (m : ℕ) (g : {f : ℕ → ℕ // StrictMono f}),
        ∃ g' : {f : ℕ → ℕ // StrictMono f},
          (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ g'.1 = g.1 ∘ ψ) ∧
          ∃ L : ℂ, Tendsto (fun n ↦ F (e m) (g'.1 n)) atTop (𝓝 L) := fun m g ↦ by
      obtain ⟨M, hM⟩ := hbdd (e m)
      have hmem : ∀ n, F (e m) (g.1 n) ∈ closedBall (0 : ℂ) M := fun n ↦ by
        rw [mem_closedBall_zero_iff]; exact hM (g.1 n)
      obtain ⟨L, _, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall hmem
      exact ⟨⟨g.1 ∘ ψ, g.2.comp hψ⟩, ⟨ψ, hψ, rfl⟩, L, hlim⟩
    let seq : ℕ → {f : ℕ → ℕ // StrictMono f} :=
      Nat.rec ⟨id, strictMono_id⟩ fun m g ↦ Classical.choose (hstep m g)
    have hseq_sub : ∀ m, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (seq (m + 1)).1 = (seq m).1 ∘ ψ :=
      fun m ↦ (Classical.choose_spec (hstep m (seq m))).1
    have hseq_lim : ∀ m, ∃ L : ℂ, Tendsto (fun n ↦ F (e m) ((seq (m + 1)).1 n)) atTop (𝓝 L) :=
      fun m ↦ (Classical.choose_spec (hstep m (seq m))).2
    have hfactor : ∀ m d : ℕ, ∃ h : ℕ → ℕ, StrictMono h ∧ (seq (m + d)).1 = (seq m).1 ∘ h := by
      intro m d
      induction d with
      | zero => exact ⟨id, strictMono_id, rfl⟩
      | succ d ih =>
        obtain ⟨h, hh, heq⟩ := ih
        obtain ⟨ψ, hψ, hstep_eq⟩ := hseq_sub (m + d)
        refine ⟨h ∘ ψ, hh.comp hψ, ?_⟩
        rw [← Nat.add_assoc, hstep_eq, heq, Function.comp_assoc]
    let φ : ℕ → ℕ := fun n ↦ (seq n).1 n
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
      obtain ⟨ψ, hψ, heq⟩ := hseq_sub n
      change (seq n).1 n < (seq (n + 1)).1 (n + 1)
      rw [heq, Function.comp_apply]
      exact (seq n).2 (lt_of_le_of_lt (hψ.id_le n) (hψ (Nat.lt_succ_self n)))
    refine ⟨φ, hφ_mono, fun a ↦ ?_⟩
    obtain ⟨m, rfl⟩ := he a
    obtain ⟨L, hL⟩ := hseq_lim m
    refine ⟨L, ?_⟩
    let r : ℕ → ℕ := fun n ↦
      if m + 1 ≤ n then Classical.choose (hfactor (m + 1) (n - (m + 1))) n else 0
    have hr_ge : ∀ n, m + 1 ≤ n → n ≤ r n ∧ φ n = (seq (m + 1)).1 (r n) := fun n hn ↦ by
      have hspec := Classical.choose_spec (hfactor (m + 1) (n - (m + 1)))
      have heq_n : m + 1 + (n - (m + 1)) = n := by omega
      have hval : r n = Classical.choose (hfactor (m + 1) (n - (m + 1))) n := by
        dsimp [r]; simp only [hn, ↓reduceIte]
      rw [hval]
      refine ⟨hspec.1.id_le n, ?_⟩
      dsimp [φ]
      exact (congrArg (fun t ↦ (seq t).1 n) heq_n.symm).trans (congrFun hspec.2 n)
    have hr_top : Tendsto r atTop atTop :=
      tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨m + 1, fun n hn ↦ (hr_ge n hn).1⟩)
        tendsto_id
    refine (hL.comp hr_top).congr' ?_
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    simp only [Function.comp_apply, (hr_ge n hn).2]
  · exact ⟨id, strictMono_id, fun a ↦ (hne ⟨a⟩).elim⟩

/-- Exact 4-corner discrete Cauchy–Riemann telescoping on an integer rectangle
`[i₁, i₂] × [j₁, j₂]`. -/
public lemma discrete_rect_sum_bound {W v : ℤ × ℤ → ℝ} {i₁ i₂ j₁ j₂ : ℤ} {M_W : ℝ}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂)
    (hCRx : ∀ x ∈ Finset.Ico i₁ i₂, ∀ y ∈ Finset.Ico j₁ j₂,
      v (x + 1, y) - v (x, y) = -(W (x + 1, y + 1) - W (x + 1, y)))
    (hCRy : ∀ x ∈ Finset.Ico i₁ i₂, ∀ y ∈ Finset.Ico j₁ j₂,
      v (x, y + 1) - v (x, y) = W (x + 1, y + 1) - W (x, y + 1))
    (hW : |W (i₁, j₁)| ≤ M_W ∧ |W (i₂, j₁)| ≤ M_W ∧ |W (i₁, j₂)| ≤ M_W ∧ |W (i₂, j₂)| ≤ M_W) :
    let Φ_d : ℤ × ℤ → ℂ := fun p ↦ (W p : ℂ) + (v p : ℂ) * I
    ‖(∑ x ∈ Finset.Ico i₁ i₂, Φ_d (x, j₁)) - (∑ x ∈ Finset.Ico i₁ i₂, Φ_d (x, j₂)) +
      I * (∑ y ∈ Finset.Ico j₁ j₂, Φ_d (i₂, y)) - I * (∑ y ∈ Finset.Ico j₁ j₂, Φ_d (i₁, y))‖ ≤
      8 * M_W := by
  intro Φ_d
  have htel : ∀ (g : ℤ → ℝ) {a b : ℤ}, a ≤ b →
      ∑ t ∈ Finset.Ico a b, (g (t + 1) - g t) = g b - g a := fun g {a b} hab ↦ by
    have := sumInt_telescope g a b
    simp only [sumInt_def] at this; simpa only [hab, ↓reduceIte] using this
  set S : ℂ := (∑ x ∈ Finset.Ico i₁ i₂, Φ_d (x, j₁)) - (∑ x ∈ Finset.Ico i₁ i₂, Φ_d (x, j₂)) +
      I * (∑ y ∈ Finset.Ico j₁ j₂, Φ_d (i₂, y)) - I * (∑ y ∈ Finset.Ico j₁ j₂, Φ_d (i₁, y))
  have hS_re : S.re = (W (i₂, j₂) - W (i₁, j₂)) - (W (i₂, j₁) - W (i₁, j₁)) := by
    have h1 : S.re = (∑ x ∈ Finset.Ico i₁ i₂, (W (x, j₁) - W (x, j₂))) +
        ∑ y ∈ Finset.Ico j₁ j₂, (-(v (i₂, y) - v (i₁, y))) := by
      simp [S, Φ_d, Finset.sum_sub_distrib]
      ring
    have h2 : ∑ y ∈ Finset.Ico j₁ j₂, (-(v (i₂, y) - v (i₁, y))) =
        ∑ x ∈ Finset.Ico i₁ i₂, (W (x + 1, j₂) - W (x + 1, j₁)) := by
      calc ∑ y ∈ Finset.Ico j₁ j₂, (-(v (i₂, y) - v (i₁, y)))
          = ∑ y ∈ Finset.Ico j₁ j₂, -(∑ x ∈ Finset.Ico i₁ i₂, (v (x + 1, y) - v (x, y))) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [htel (fun x ↦ v (x, y)) hi]
        _ = ∑ y ∈ Finset.Ico j₁ j₂, ∑ x ∈ Finset.Ico i₁ i₂, (W (x + 1, y + 1) - W (x + 1, y)) := by
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [hCRx x hx y hy, neg_neg]
        _ = ∑ x ∈ Finset.Ico i₁ i₂, ∑ y ∈ Finset.Ico j₁ j₂, (W (x + 1, y + 1) - W (x + 1, y)) :=
            Finset.sum_comm
        _ = ∑ x ∈ Finset.Ico i₁ i₂, (W (x + 1, j₂) - W (x + 1, j₁)) :=
            Finset.sum_congr rfl fun x _ ↦ htel (fun y ↦ W (x + 1, y)) hj
    rw [h1, h2, ← Finset.sum_add_distrib]
    have h3 : ∑ x ∈ Finset.Ico i₁ i₂, ((W (x, j₁) - W (x, j₂)) + (W (x + 1, j₂) - W (x + 1, j₁))) =
        (∑ x ∈ Finset.Ico i₁ i₂, (W (x + 1, j₂) - W (x, j₂))) -
        (∑ x ∈ Finset.Ico i₁ i₂, (W (x + 1, j₁) - W (x, j₁))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h3, htel (fun x ↦ W (x, j₂)) hi, htel (fun x ↦ W (x, j₁)) hi]
  have hS_im : S.im = (W (i₂, j₁) - W (i₂, j₂)) - (W (i₁, j₁) - W (i₁, j₂)) := by
    have h1 : S.im = (∑ x ∈ Finset.Ico i₁ i₂, (-(v (x, j₂) - v (x, j₁)))) +
        ∑ y ∈ Finset.Ico j₁ j₂, (W (i₂, y) - W (i₁, y)) := by
      simp [S, Φ_d, Finset.sum_sub_distrib]
      ring
    have h2 : ∑ x ∈ Finset.Ico i₁ i₂, (-(v (x, j₂) - v (x, j₁))) =
        ∑ y ∈ Finset.Ico j₁ j₂, (-(W (i₂, y + 1) - W (i₁, y + 1))) := by
      calc ∑ x ∈ Finset.Ico i₁ i₂, (-(v (x, j₂) - v (x, j₁)))
          = ∑ x ∈ Finset.Ico i₁ i₂, -(∑ y ∈ Finset.Ico j₁ j₂, (v (x, y + 1) - v (x, y))) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [htel (fun y ↦ v (x, y)) hj]
        _ = ∑ x ∈ Finset.Ico i₁ i₂, ∑ y ∈ Finset.Ico j₁ j₂,
              (-(W (x + 1, y + 1) - W (x, y + 1))) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun y hy ↦ by rw [hCRy x hx y hy]
        _ = ∑ y ∈ Finset.Ico j₁ j₂, ∑ x ∈ Finset.Ico i₁ i₂,
              (-(W (x + 1, y + 1) - W (x, y + 1))) := Finset.sum_comm
        _ = ∑ y ∈ Finset.Ico j₁ j₂, (-(W (i₂, y + 1) - W (i₁, y + 1))) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_neg_distrib, htel (fun x ↦ W (x, y + 1)) hi]
    rw [h1, h2, ← Finset.sum_add_distrib]
    have h3 : ∑ y ∈ Finset.Ico j₁ j₂,
          (-(W (i₂, y + 1) - W (i₁, y + 1)) + (W (i₂, y) - W (i₁, y))) =
        (∑ y ∈ Finset.Ico j₁ j₂, (W (i₁, y + 1) - W (i₁, y))) -
        (∑ y ∈ Finset.Ico j₁ j₂, (W (i₂, y + 1) - W (i₂, y))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h3, htel (fun y ↦ W (i₁, y)) hj, htel (fun y ↦ W (i₂, y)) hj]; ring
  have hre_bd : |S.re| ≤ 4 * M_W := by
    rw [hS_re]
    have t1 := abs_sub (W (i₂, j₂) - W (i₁, j₂)) (W (i₂, j₁) - W (i₁, j₁))
    have t2 := abs_sub (W (i₂, j₂)) (W (i₁, j₂))
    have t3 := abs_sub (W (i₂, j₁)) (W (i₁, j₁))
    linarith [hW.1, hW.2.1, hW.2.2.1, hW.2.2.2]
  have him_bd : |S.im| ≤ 4 * M_W := by
    rw [hS_im]
    have t1 := abs_sub (W (i₂, j₁) - W (i₂, j₂)) (W (i₁, j₁) - W (i₁, j₂))
    have t2 := abs_sub (W (i₂, j₁)) (W (i₂, j₂))
    have t3 := abs_sub (W (i₁, j₁)) (W (i₁, j₂))
    linarith [hW.1, hW.2.1, hW.2.2.1, hW.2.2.2]
  exact (Complex.norm_le_abs_re_add_abs_im S).trans (by linarith)

/-- Riemann-sum comparison between a continuous complex interval integral on `[a₁, a₂]` and a
uniform dyadic grid sum over `Ico ⌊a₁ * 2^k⌋ ⌊a₂ * 2^k⌋`. -/
public lemma riemann_sum_grid_approx {a₁ a₂ ρ M_f δ₀ : ℝ} {k : ℕ}
    (ha : a₁ ≤ a₂) (hηρ : dyadicSide k ≤ ρ) (hMf : 0 ≤ M_f) (hδ₀ : 0 ≤ δ₀)
    {f : ℝ → ℂ} {g : ℤ → ℂ}
    (hf_cont : ContinuousOn f (Icc (a₁ - ρ) (a₂ + ρ)))
    (hf_bd : ∀ t ∈ Icc (a₁ - ρ) (a₂ + ρ), ‖f t‖ ≤ M_f)
    (hfg : ∀ x ∈ Finset.Ico ⌊a₁ * (2 : ℝ) ^ k⌋ ⌊a₂ * (2 : ℝ) ^ k⌋,
      ∀ t ∈ Icc ((x : ℝ) * dyadicSide k) (((x + 1 : ℤ) : ℝ) * dyadicSide k), ‖f t - g x‖ ≤ δ₀) :
    ‖(∫ t in a₁..a₂, f t) -
      (dyadicSide k : ℂ) * ∑ x ∈ Finset.Ico ⌊a₁ * (2 : ℝ) ^ k⌋ ⌊a₂ * (2 : ℝ) ^ k⌋, g x‖ ≤
      (a₂ - a₁ + dyadicSide k) * δ₀ + 2 * M_f * dyadicSide k := by
  set η := dyadicSide k
  have hη : 0 < η := dyadicSide_pos k
  have hmul : (2 : ℝ) ^ k * η = 1 := two_pow_mul_dyadicSide k
  set i₁ := ⌊a₁ * (2 : ℝ) ^ k⌋; set i₂ := ⌊a₂ * (2 : ℝ) ^ k⌋
  have hi : i₁ ≤ i₂ := Int.floor_mono (mul_le_mul_of_nonneg_right ha (by positivity))
  have ha1_lo : (i₁ : ℝ) * η ≤ a₁ := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (a₁ * (2 : ℝ) ^ k)) hη.le
    simpa [i₁, mul_assoc, hmul] using this
  have ha1_hi : a₁ - η ≤ (i₁ : ℝ) * η := by
    have := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (a₁ * (2 : ℝ) ^ k)).le hη.le
    have h2 : a₁ ≤ (i₁ : ℝ) * η + η := by simpa [i₁, add_mul, mul_assoc, hmul] using this
    linarith
  have ha2_lo : (i₂ : ℝ) * η ≤ a₂ := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (a₂ * (2 : ℝ) ^ k)) hη.le
    simpa [i₂, mul_assoc, hmul] using this
  have ha2_hi : a₂ - η ≤ (i₂ : ℝ) * η := by
    have := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (a₂ * (2 : ℝ) ^ k)).le hη.le
    have h2 : a₂ ≤ (i₂ : ℝ) * η + η := by simpa [i₂, add_mul, mul_assoc, hmul] using this
    linarith
  have hint_sub : ∀ u v : ℝ, a₁ - ρ ≤ u → u ≤ a₂ + ρ → a₁ - ρ ≤ v → v ≤ a₂ + ρ →
      IntervalIntegrable f volume u v := fun u v hu1 hu2 hv1 hv2 ↦
    (hf_cont.mono (by
      intro t ht; rw [mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩)).intervalIntegrable
  have hsum_int : ∫ t in (i₁ : ℝ) * η..(i₂ : ℝ) * η, f t =
      ∑ x ∈ Finset.Ico i₁ i₂, ∫ t in (x : ℝ) * η..((x + 1 : ℤ) : ℝ) * η, f t := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, i₂ = i₁ + n := ⟨(i₂ - i₁).toNat, by omega⟩
    have hrec : ∀ m : ℕ, (m : ℤ) ≤ i₂ - i₁ →
        ∫ t in (i₁ : ℝ) * η..((i₁ + m : ℤ) : ℝ) * η, f t =
        ∑ x ∈ Finset.Ico i₁ (i₁ + m), ∫ t in (x : ℝ) * η..((x + 1 : ℤ) : ℝ) * η, f t := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hico : Finset.Ico i₁ (i₁ + (m + 1 : ℕ)) =
            insert (i₁ + m) (Finset.Ico i₁ (i₁ + m)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hcast : ((i₁ + (m + 1 : ℕ) : ℤ) : ℝ) = (((i₁ + m : ℤ) + 1 : ℤ) : ℝ) := by
          push_cast; ring
        rw [hico, Finset.sum_insert (by simp), ← ih (by omega), hcast]
        refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm.trans (add_comm _ _)
        · refine hint_sub _ _ (by linarith) (by linarith) ?_ ?_
          · have : (i₁ : ℝ) ≤ ((i₁ + m : ℤ) : ℝ) := by exact_mod_cast (by omega : i₁ ≤ i₁ + m)
            nlinarith
          · have : ((i₁ + m : ℤ) : ℝ) ≤ (i₂ : ℝ) := by exact_mod_cast (by omega : i₁ + m ≤ i₂)
            nlinarith
        · refine hint_sub _ _ ?_ ?_ ?_ ?_
          · have : (i₁ : ℝ) ≤ ((i₁ + m : ℤ) : ℝ) := by exact_mod_cast (by omega : i₁ ≤ i₁ + m)
            nlinarith
          · have : ((i₁ + m : ℤ) : ℝ) ≤ (i₂ : ℝ) := by exact_mod_cast (by omega : i₁ + m ≤ i₂)
            nlinarith
          · have : (i₁ : ℝ) ≤ ((i₁ + m + 1 : ℤ) : ℝ) := by
              exact_mod_cast (by omega : i₁ ≤ i₁ + m + 1)
            nlinarith
          · have : ((i₁ + m + 1 : ℤ) : ℝ) ≤ (i₂ : ℝ) := by
              exact_mod_cast (by omega : i₁ + m + 1 ≤ i₂)
            nlinarith
    have := hrec n (by omega)
    simpa [← hn] using this
  have hmain_err : ‖(∫ t in (i₁ : ℝ) * η..(i₂ : ℝ) * η, f t) -
      (η : ℂ) * ∑ x ∈ Finset.Ico i₁ i₂, g x‖ ≤ (a₂ - a₁ + η) * δ₀ := by
    rw [hsum_int, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ x ∈ Finset.Ico i₁ i₂,
        ‖(∫ t in (x : ℝ) * η..((x + 1 : ℤ) : ℝ) * η, f t) - (η : ℂ) * g x‖ ≤ δ₀ * η := by
      intro x hx
      have hx1 : (i₁ : ℝ) ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hx).1
      have hx2 : ((x + 1 : ℤ) : ℝ) ≤ (i₂ : ℝ) := by
        exact_mod_cast (by have := (Finset.mem_Ico.mp hx).2; omega : x + 1 ≤ i₂)
      have hlen : ((x + 1 : ℤ) : ℝ) * η - (x : ℝ) * η = η := by push_cast; ring
      have hconst : (η : ℂ) * g x = ∫ _t in (x : ℝ) * η..((x + 1 : ℤ) : ℝ) * η, g x := by
        rw [intervalIntegral.integral_const, hlen, Complex.real_smul]
      rw [hconst, ← intervalIntegral.integral_sub (hint_sub _ _ (by nlinarith) (by nlinarith)
        (by nlinarith) (by nlinarith)) intervalIntegrable_const]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := δ₀)
        (a := (x : ℝ) * η) (b := ((x + 1 : ℤ) : ℝ) * η) (f := fun t ↦ f t - g x)
        fun t ht ↦ by
          rw [uIoc_of_le (by linarith)] at ht
          exact hfg x hx t ⟨ht.1.le, ht.2⟩
      rwa [hlen, abs_of_pos hη] at hbd
    calc ∑ x ∈ Finset.Ico i₁ i₂,
            ‖(∫ t in (x : ℝ) * η..((x + 1 : ℤ) : ℝ) * η, f t) - (η : ℂ) * g x‖
        ≤ ∑ _x ∈ Finset.Ico i₁ i₂, (δ₀ * η) := Finset.sum_le_sum hterm
      _ = ((i₂ - i₁ : ℤ) : ℝ) * (δ₀ * η) := by
          rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
          have : ((i₂ - i₁).toNat : ℤ) = i₂ - i₁ := by omega
          congr 1; exact_mod_cast this
      _ = ((i₂ : ℝ) * η - (i₁ : ℝ) * η) * δ₀ := by push_cast; ring
      _ ≤ (a₂ - a₁ + η) * δ₀ := mul_le_mul_of_nonneg_right (by linarith) hδ₀
  have hsplit : (∫ t in a₁..a₂, f t) - (∫ t in (i₁ : ℝ) * η..(i₂ : ℝ) * η, f t) =
      (∫ t in (i₂ : ℝ) * η..a₂, f t) - (∫ t in (i₁ : ℝ) * η..a₁, f t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub ((i₁ : ℝ) * η) a₁ (by linarith) (by linarith) (by linarith) (by linarith))
      (hint_sub a₁ a₂ (by linarith) (by linarith) (by linarith) (by linarith))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub ((i₁ : ℝ) * η) ((i₂ : ℝ) * η) (by linarith) (by linarith) (by linarith)
        (by linarith))
      (hint_sub ((i₂ : ℝ) * η) a₂ (by linarith) (by linarith) (by linarith) (by linarith))
    linear_combination h1 - h2
  have hend1 : ‖∫ t in (i₁ : ℝ) * η..a₁, f t‖ ≤ M_f * η := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_f)
      (a := (i₁ : ℝ) * η) (b := a₁) (f := f) fun t ht ↦ by
        rw [uIoc_of_le ha1_lo] at ht; exact hf_bd t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [abs_of_nonneg (sub_nonneg.mpr ha1_lo)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hMf)
  have hend2 : ‖∫ t in (i₂ : ℝ) * η..a₂, f t‖ ≤ M_f * η := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_f)
      (a := (i₂ : ℝ) * η) (b := a₂) (f := f) fun t ht ↦ by
        rw [uIoc_of_le ha2_lo] at ht; exact hf_bd t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [abs_of_nonneg (sub_nonneg.mpr ha2_lo)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hMf)
  have hrew : (∫ t in a₁..a₂, f t) - (η : ℂ) * ∑ x ∈ Finset.Ico i₁ i₂, g x =
      ((∫ t in a₁..a₂, f t) - (∫ t in (i₁ : ℝ) * η..(i₂ : ℝ) * η, f t)) +
      ((∫ t in (i₁ : ℝ) * η..(i₂ : ℝ) * η, f t) - (η : ℂ) * ∑ x ∈ Finset.Ico i₁ i₂, g x) := by
    ring
  rw [hrew]
  have htri1 := norm_add_le
    ((∫ t in a₁..a₂, f t) - (∫ t in (i₁ : ℝ) * η..(i₂ : ℝ) * η, f t))
    ((∫ t in (i₁ : ℝ) * η..(i₂ : ℝ) * η, f t) - (η : ℂ) * ∑ x ∈ Finset.Ico i₁ i₂, g x)
  have htri2 : ‖(∫ t in a₁..a₂, f t) - (∫ t in (i₁ : ℝ) * η..(i₂ : ℝ) * η, f t)‖ ≤
      2 * M_f * η := by
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by linarith)
  linarith

/-- Counterclockwise rectangular boundary integral of `f` around `[a₁, a₂] × [b₁, b₂]`. -/
@[expose] public def rectBoundaryInt (a₁ a₂ b₁ b₂ : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x in a₁..a₂, f (x + b₁ * I)) - (∫ x in a₁..a₂, f (x + b₂ * I)) +
    I * (∫ y in b₁..b₂, f (a₂ + y * I)) - I * (∫ y in b₁..b₂, f (a₁ + y * I))

public lemma rectBoundaryInt_def (a₁ a₂ b₁ b₂ : ℝ) (f : ℂ → ℂ) :
    rectBoundaryInt a₁ a₂ b₁ b₂ f =
      (∫ x in a₁..a₂, f (x + b₁ * I)) - (∫ x in a₁..a₂, f (x + b₂ * I)) +
        I * (∫ y in b₁..b₂, f (a₂ + y * I)) - I * (∫ y in b₁..b₂, f (a₁ + y * I)) := rfl

@[simp] public lemma rectBoundaryInt_same_re (a b₁ b₂ : ℝ) (f : ℂ → ℂ) :
    rectBoundaryInt a a b₁ b₂ f = 0 := by simp [rectBoundaryInt]

public lemma rectBoundaryInt_swap_re (a₁ a₂ b₁ b₂ : ℝ) (f : ℂ → ℂ) :
    rectBoundaryInt a₂ a₁ b₁ b₂ f = -rectBoundaryInt a₁ a₂ b₁ b₂ f := by
  unfold rectBoundaryInt
  rw [intervalIntegral.integral_symm a₁ a₂, intervalIntegral.integral_symm a₁ a₂]; ring

public lemma rectBoundaryInt_swap_im (a₁ a₂ b₁ b₂ : ℝ) (f : ℂ → ℂ) :
    rectBoundaryInt a₁ a₂ b₂ b₁ f = -rectBoundaryInt a₁ a₂ b₁ b₂ f := by
  unfold rectBoundaryInt
  rw [intervalIntegral.integral_symm b₁ b₂, intervalIntegral.integral_symm b₁ b₂]; ring

end Complex
