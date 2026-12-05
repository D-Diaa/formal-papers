module

public import PaperLib.Analysis.CoronaCauchyBeltrami.ContourCollar
public import PaperLib.Analysis.CoronaCauchyBeltrami.PolarContour
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.Contour.Primitive
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Carleson Contour Data for Finite Blaschke Pairs

Given a finite Blaschke pair `(B₁, B₂)` with corona lower bound `δ ≤ ‖B₁ z‖ + ‖B₂ z‖` on
`ball (0 : ℂ) 1` (`0 < δ ≤ 1`), this module combines the polar stopping-time contour
(`PolarContour.exists_polarContour_boxes`) with the per-component simply connected collar
machinery (`ContourCollar.exists_component_collars`) to construct `CarlesonContour`:

* `S_Ω` (hole-filled `W_m`-union covering all zeros of `B₂` and `{‖B₂‖ < ε₁ / 2}`),
* pairwise disjoint simply connected open collars `U_j = gridThickening M₀ (c_fill j)` on which
  `‖B₂‖ < 2 ε`, `‖B₁‖ ≥ (7 / 8) δ`, and `B₁ = exp ∘ L` for a holomorphic logarithm `L`,
* uniform lower bound `‖B₂‖ ≥ ε₁ / 4` on every exterior square `q ∈ W_all \ S_Ω` (and on `A2`),
* smooth cutoff `χ_A` with `supp (fderiv ℝ χ_A) ⊆ K_{A2}` and `‖fderiv ℝ χ_A z‖ ≤ C(δ) / (1 - ‖z‖)`,
* disk Carleson bound `IsDiskCarlesonWith (contourCarlesonConst δ)` for the weighted area measure
  `(volume.restrict K_{A2}).withDensity (fun z ↦ ENNReal.ofReal (1 / (1 - ‖z‖)))`.
-/

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology TauCeti
open PaperLib.Analysis.CoronaCauchyBeltrami
open scoped NNReal ENNReal Real

namespace Complex

/-! ### Section 1: Parameters, Holomorphic Oscillation, and Polar Geometry -/

/-- Stopping-time modulus threshold `ε = δ / 16`. -/
@[expose] public def contourEps (δ : ℝ) : ℝ := δ / 16

/-- Halving-level threshold `ε₁ = (δ / 16) ^ 200000` (factored to keep kernel WHNF depth tiny). -/
@[expose] public def contourEps1 (δ : ℝ) : ℝ :=
  ((((contourEps δ) ^ (20 : ℕ)) ^ (20 : ℕ)) ^ (20 : ℕ)) ^ (25 : ℕ)

/-- Whitney subdivision depth `m(δ)` ensuring `2^m > 128 / ε₁`. -/
@[expose] public def contourSubdiv (δ : ℝ) : ℕ :=
  Nat.log 2 (Nat.ceil (128 / contourEps1 δ)) + 1

/-- Explicit disk Carleson constant `K_car(δ)` for the weighted `A2`-collar measure. -/
@[expose] public def contourCarlesonConst (δ : ℝ) : ℝ≥0 :=
  Real.toNNReal
    (64 * (64 + 400 * (28 + 320000000 / (contourEps1 δ) ^ 2)) +
      400 * 3 * (28 + 320000000 / (contourEps1 δ) ^ 2) * 12)

/-- Weighted area measure `1 / (1 - ‖z‖) dA` restricted to a set `K ⊆ ℂ`. -/
@[expose] public def invDistAreaMeasure (K : Set ℂ) : Measure ℂ :=
  (volume.restrict K).withDensity (fun z ↦ ENNReal.ofReal (1 / (1 - ‖z‖)))

public lemma contourEps_def (δ : ℝ) : contourEps δ = δ / 16 := rfl

public lemma invDistAreaMeasure_def (K : Set ℂ) :
    invDistAreaMeasure K =
      (volume.restrict K).withDensity (fun z ↦ ENNReal.ofReal (1 / (1 - ‖z‖))) := rfl

@[simp] public lemma invDistAreaMeasure_empty : invDistAreaMeasure ∅ = 0 := by
  simp [invDistAreaMeasure]

public lemma contourEps_pos {δ : ℝ} (hδ : 0 < δ) : 0 < contourEps δ := by
  unfold contourEps; linarith

public lemma contourEps_le {δ : ℝ} (hδ1 : δ ≤ 1) : contourEps δ ≤ 1 / 16 := by
  unfold contourEps; linarith

public lemma contourEps1_eq (δ : ℝ) : contourEps1 δ = (contourEps δ) ^ (200000 : ℕ) := by
  unfold contourEps1; simp only [← pow_mul]

public lemma contourEps1_pos {δ : ℝ} (hδ : 0 < δ) : 0 < contourEps1 δ := by
  rw [contourEps1_eq]; exact pow_pos (contourEps_pos hδ) _

public lemma contourEps1_le_eps {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    contourEps1 δ ≤ contourEps δ := by
  rw [contourEps1_eq]
  have h0 := (contourEps_pos hδ0).le
  have h1 : contourEps δ ≤ 1 := (contourEps_le hδ1).trans (by norm_num)
  calc (contourEps δ) ^ (200000 : ℕ)
      = contourEps δ * (contourEps δ) ^ (199999 : ℕ) := by rw [← pow_succ']
    _ ≤ contourEps δ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1) h0
    _ = contourEps δ := mul_one _

public lemma contourSubdiv_pow_gt (δ : ℝ) :
    128 / contourEps1 δ < (2 : ℝ) ^ contourSubdiv δ := by
  have hnat : Nat.ceil (128 / contourEps1 δ) < 2 ^ contourSubdiv δ :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
  have hreal : (Nat.ceil (128 / contourEps1 δ) : ℝ) < (2 : ℝ) ^ contourSubdiv δ := by
    exact_mod_cast hnat
  exact (Nat.le_ceil _).trans_lt hreal

public lemma contourSubdiv_pow_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (128 : ℝ) ≤ (2 : ℝ) ^ contourSubdiv δ := by
  have h1 : contourEps1 δ ≤ 1 :=
    (contourEps1_le_eps hδ0 hδ1).trans ((contourEps_le hδ1).trans (by norm_num))
  have hdiv : (128 : ℝ) ≤ 128 / contourEps1 δ := by
    rw [le_div_iff₀ (contourEps1_pos hδ0)]; nlinarith
  exact hdiv.trans (contourSubdiv_pow_gt δ).le

/-- Cauchy derivative estimate on the unit disk: if `f` is holomorphic on `ball 0 1` with
`‖f‖ ≤ 1`, then `‖deriv f z‖ ≤ 2 / (1 - ‖z‖)` for every `z ∈ ball 0 1`. -/
public lemma norm_deriv_le_two_div_of_holo_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfb : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv f z‖ ≤ 2 / (1 - ‖z‖) := by
  have hr : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hsub : ball z (1 - ‖z‖) ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hw
    have htri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
      have := norm_add_le z (w - z); rwa [add_sub_cancel] at this
    linarith
  refine Complex.norm_deriv_le_div_of_mapsTo_ball (hf.mono hsub) (fun w hw ↦ ?_) hr
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hfb w (hsub hw), hfb z hz])

/-- Quantitative Lipschitz oscillation on a half-radius ball inside `ball (0 : ℂ) 1`. -/
public lemma norm_sub_le_of_holo_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfb : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ 1)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hd : ‖w - z‖ ≤ (1 - ‖z‖) / 2) :
    ‖f w - f z‖ ≤ (4 / (1 - ‖z‖)) * ‖w - z‖ := by
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  let γ : ℝ → ℂ := fun t ↦ z + (t : ℂ) * (w - z)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 ∧ (1 - ‖z‖) / 2 ≤ 1 - ‖γ t‖ := by
    intro t ht
    have hnorm : ‖γ t - z‖ ≤ (1 - ‖z‖) / 2 := by
      have hsub : γ t - z = (t : ℂ) * (w - z) := by dsimp [γ]; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg (w - z)]
    have htri : ‖γ t‖ ≤ ‖z‖ + ‖γ t - z‖ := by
      have := norm_add_le z (γ t - z); rwa [add_sub_cancel] at this
    exact ⟨mem_ball_zero_iff.mpr (by linarith), by linarith⟩
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (w - z) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (w - z)) (1 * (w - z)) t :=
      Complex.ofRealCLM.hasDerivAt.mul_const (w - z)
    have h2 : HasDerivAt (fun s : ℝ ↦ z + (s : ℂ) * (w - z)) (0 + 1 * (w - z)) t :=
      (hasDerivAt_const t z).add h1
    simpa [γ] using h2
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (f ∘ γ) t := fun t ht ↦ by
    have hfd : DifferentiableAt ℂ f (γ t) :=
      (hf (γ t) (hγ_mem t ht).1).differentiableAt (isOpen_ball.mem_nhds (hγ_mem t ht).1)
    exact (hfd.restrictScalars ℝ).comp t (hγ_deriv t).differentiableAt
  have hder_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (f ∘ γ) t‖ ≤ (4 / (1 - ‖z‖)) * ‖w - z‖ := by
    intro t ht
    have hfd : HasDerivAt f (deriv f (γ t)) (γ t) :=
      ((hf (γ t) (hγ_mem t ht).1).differentiableAt
        (isOpen_ball.mem_nhds (hγ_mem t ht).1)).hasDerivAt
    have hcomp : HasDerivAt (f ∘ γ) ((w - z) * deriv f (γ t)) t := hfd.scomp t (hγ_deriv t)
    rw [hcomp.deriv, norm_mul, mul_comm]
    have hdb := norm_deriv_le_two_div_of_holo_ball hf hfb (hγ_mem t ht).1
    have hinv : 2 / (1 - ‖γ t‖) ≤ 4 / (1 - ‖z‖) := by
      rw [div_le_div_iff₀ (by linarith [(hγ_mem t ht).2]) h1z]
      linarith [(hγ_mem t ht).2]
    exact mul_le_mul_of_nonneg_right (hdb.trans hinv) (norm_nonneg _)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hder_le
    (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have h0 : (f ∘ γ) 0 = f z := by simp [γ]
  have h1 : (f ∘ γ) 1 = f w := by simp [γ]
  rw [h0, h1, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0)] at hmvt
  linarith

/-- On any `W_m`-square (`m = contourSubdiv δ`), a unit-disk holomorphic function with `‖f‖ ≤ 1`
oscillates by at most `contourEps1 δ / 128`. -/
public lemma norm_sub_le_on_whitneySub {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfb : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ 1)
    {q : ℕ × ℤ × ℤ} (hq : IsWhitneySub (contourSubdiv δ) q.1 q.2)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ dyadicSquare q.1 q.2) (hz₂ : z₂ ∈ dyadicSquare q.1 q.2) :
    ‖f z₂ - f z₁‖ ≤ contourEps1 δ / 128 := by
  have hz₁_b : z₁ ∈ ball (0 : ℂ) 1 := isWhitneySub_subset_ball hq hz₁
  have h1z : 0 < 1 - ‖z₁‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz₁_b)
  have hlow := (isWhitneySub_bounds hq hz₁).1
  have hdist : ‖z₂ - z₁‖ ≤ (3 / 2 : ℝ) * dyadicSide q.1 := dist_le_of_mem_dyadicSquare hz₂ hz₁
  have h2m_ge : (128 : ℝ) ≤ (2 : ℝ) ^ contourSubdiv δ := contourSubdiv_pow_ge hδ0 hδ1
  have h2m_gt : 128 / contourEps1 δ < (2 : ℝ) ^ contourSubdiv δ := contourSubdiv_pow_gt δ
  have hd_half : ‖z₂ - z₁‖ ≤ (1 - ‖z₁‖) / 2 := by
    nlinarith only [hlow, hdist, h2m_ge, dyadicSide_pos q.1]
  have hosc := norm_sub_le_of_holo_ball hf hfb hz₁_b hd_half
  have hbound : (4 / (1 - ‖z₁‖)) * ‖z₂ - z₁‖ ≤ contourEps1 δ / 128 := by
    have hstep1 :
        (4 / (1 - ‖z₁‖)) * ‖z₂ - z₁‖ ≤ (4 / (1 - ‖z₁‖)) * ((3 / 2 : ℝ) * dyadicSide q.1) :=
      mul_le_mul_of_nonneg_left hdist (by positivity)
    have hstep2 : (4 / (1 - ‖z₁‖)) * ((3 / 2 : ℝ) * dyadicSide q.1) ≤
        6 / (7 * (2 : ℝ) ^ contourSubdiv δ) := by
      have hpos1 : 0 < 7 * (2 : ℝ) ^ contourSubdiv δ := by positivity
      have hmul_eq : (4 / (1 - ‖z₁‖)) * ((3 / 2 : ℝ) * dyadicSide q.1) =
          (6 * dyadicSide q.1) / (1 - ‖z₁‖) := by ring
      rw [hmul_eq, div_le_div_iff₀ h1z hpos1]
      nlinarith only [hlow, dyadicSide_pos q.1]
    have hstep3 : 6 / (7 * (2 : ℝ) ^ contourSubdiv δ) ≤ contourEps1 δ / 128 := by
      have hpos1 : 0 < 7 * (2 : ℝ) ^ contourSubdiv δ := by positivity
      rw [div_le_div_iff₀ hpos1 (by norm_num : (0 : ℝ) < 128)]
      have hmul : 128 < contourEps1 δ * (2 : ℝ) ^ contourSubdiv δ := by
        rwa [div_lt_iff₀ (contourEps1_pos hδ0), mul_comm] at h2m_gt
      nlinarith only [hmul]
    exact hstep1.trans (hstep2.trans hstep3)
  exact hosc.trans hbound

/-- A straight segment from a point inside a closed set `S` to a point outside `S` meets
`frontier S`. -/
private lemma exists_mem_frontier_segment {S : Set ℂ} (hS : IsClosed S)
    {z₀ z₁ : ℂ} (hz₀ : z₀ ∈ S) (hz₁ : z₁ ∉ S) :
    ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • z₀ + t • z₁ ∈ frontier S := by
  let γ : ℝ → ℂ := fun t ↦ (1 - t) • z₀ + t • z₁
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ S}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hz₀⟩
  have hA_bdd : BddAbove A := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hA_cl : IsClosed A := isClosed_Icc.inter (hS.preimage hγ_cont)
  let t₀ : ℝ := sSup A
  have ht₀_mem : t₀ ∈ A := hA_cl.csSup_mem ⟨0, h0A⟩ hA_bdd
  have ht₀_lt1 : t₀ < 1 := by
    refine lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ hz₁ ?_
    have h1 : γ 1 ∈ S := heq ▸ ht₀_mem.2
    simpa [γ] using h1
  refine ⟨t₀, ht₀_mem.1, subset_closure ht₀_mem.2, ?_⟩
  intro hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let s : ℝ := min ((1 - t₀) / 2) (r / (2 * (‖z₁ - z₀‖ + 1)))
  have hs_pos : 0 < s := lt_min (by linarith) (div_pos hr (by positivity))
  have hs_le1 : s ≤ (1 - t₀) / 2 := min_le_left _ _
  have hs_le2 : s ≤ r / (2 * (‖z₁ - z₀‖ + 1)) := min_le_right _ _
  have ht'_not : t₀ + s ∉ A := fun hm ↦ by
    have := le_csSup hA_bdd hm; linarith
  have ht'_notS : γ (t₀ + s) ∉ S := fun hmem ↦
    ht'_not ⟨⟨by linarith [ht₀_mem.1.1], by linarith⟩, hmem⟩
  refine ht'_notS (hball ?_)
  rw [mem_ball, dist_eq_norm]
  have hdiff : γ (t₀ + s) - γ t₀ = s • (z₁ - z₀) := by
    apply Complex.ext <;> simp [γ] <;> ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg hs_pos.le]
  have hden : 0 < 2 * (‖z₁ - z₀‖ + 1) := by positivity
  have hmul : s * (2 * (‖z₁ - z₀‖ + 1)) ≤ r := (le_div_iff₀ hden).mp hs_le2
  nlinarith only [hmul, hs_pos, norm_nonneg (z₁ - z₀)]

/-- Bound on `‖exp (I * x) - exp (I * y)‖ ≤ |x - y|` for real `x, y`. -/
private lemma norm_exp_mul_I_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hgd : ∀ t : ℝ, HasDerivAt g (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    simpa [g, mul_comm] using h1.cexp
  have hdiff : ∀ t ∈ (univ : Set ℝ), DifferentiableAt ℝ g t := fun t _ ↦ (hgd t).differentiableAt
  have hder : ∀ t ∈ (univ : Set ℝ), ‖deriv g t‖ ≤ 1 := fun t _ ↦ by
    rw [(hgd t).deriv, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hder convex_univ (mem_univ y)
    (mem_univ x)
  simpa [g, one_mul, Real.norm_eq_abs] using hmvt

/-- Every point of `polarBox k j` (`3 ≤ k`) lies within `(17 / 4) * polarLen k` of its center. -/
private lemma dist_polarBoxCenter_le {k j : ℕ} (hk : 3 ≤ k) {z : ℂ} (hz : z ∈ polarBox k j) :
    ‖z - polarBoxCenter k j‖ ≤ (17 / 4 : ℝ) * polarLen k := by
  rcases hz with ⟨r, t, hr1, hr2, ht1, ht2, rfl⟩
  set L : ℝ := polarLen k
  have hL_pos : 0 < L := polarLen_pos k
  have hL_le : L ≤ 1 / 8 := polarLen_le_one_eighth hk
  rw [polarLen_succ] at hr2
  set rc : ℝ := 1 - (3 / 4 : ℝ) * L
  set tc : ℝ := ((j : ℝ) + 1 / 2) * L
  have hrc_pos : 0 ≤ rc := by dsimp [rc]; linarith
  have hrc_le1 : rc ≤ 1 := by dsimp [rc]; linarith
  have hsplit :
      (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I) - polarBoxCenter k j =
      ((r - rc : ℝ) : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I) +
      (rc : ℂ) * (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((2 * Real.pi * tc : ℝ) : ℂ) * Complex.I)) := by
    simp only [polarBoxCenter_def]; dsimp [rc, tc, L]; push_cast; ring
  rw [hsplit]
  have hterm1 : ‖((r - rc : ℝ) : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ ≤ L / 4 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (2 : ℂ) * Real.pi * t * Complex.I = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, abs_le]
    constructor <;> dsimp [rc] <;> linarith
  have hterm2 :
      ‖(rc : ℂ) * (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((2 * Real.pi * tc : ℝ) : ℂ) * Complex.I))‖ ≤ 4 * L := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrc_pos]
    have hdiff : |2 * Real.pi * t - 2 * Real.pi * tc| ≤ 4 * L := by
      have htd : |t - tc| ≤ L / 2 := by
        rw [abs_le]; dsimp [tc]; push_cast at ht2; constructor <;> linarith
      rw [show 2 * Real.pi * t - 2 * Real.pi * tc = 2 * Real.pi * (t - tc) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hpi4 : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
      nlinarith [hpi4, Real.pi_pos, htd]
    have h1 := (norm_exp_mul_I_sub_le (2 * Real.pi * t) (2 * Real.pi * tc)).trans hdiff
    nlinarith [norm_nonneg (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((2 * Real.pi * tc : ℝ) : ℂ) * Complex.I))]
  exact (norm_add_le _ _).trans (by linarith)

/-- Weighted area bound on the neighborhood of a single polar box. -/
private lemma lintegral_inv_one_sub_norm_polarBall_le (k j : ℕ) :
    ∫⁻ z in ball (polarBoxCenter k j) (6 * polarLen k) ∩
        {w : ℂ | (3 / 8 : ℝ) * polarLen k ≤ 1 - ‖w‖},
      ENNReal.ofReal (1 / (1 - ‖z‖)) ∂volume ≤ ENNReal.ofReal (400 * polarLen k) := by
  set L : ℝ := polarLen k
  have hL_pos : 0 < L := polarLen_pos k
  set E : Set ℂ := ball (polarBoxCenter k j) (6 * L) ∩ {w : ℂ | (3 / 8 : ℝ) * L ≤ 1 - ‖w‖}
  have hle_pt : ∀ z ∈ E, ENNReal.ofReal (1 / (1 - ‖z‖)) ≤ ENNReal.ofReal (8 / (3 * L)) := by
    intro z hz
    have hzw : (3 / 8 : ℝ) * L ≤ 1 - ‖z‖ := hz.2
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  calc ∫⁻ z in E, ENNReal.ofReal (1 / (1 - ‖z‖)) ∂volume
      ≤ ∫⁻ _z in E, ENNReal.ofReal (8 / (3 * L)) ∂volume := setLIntegral_mono_ae'
          (measurableSet_ball.inter (isClosed_le continuous_const
            (continuous_const.sub continuous_norm)).measurableSet)
          (Filter.Eventually.of_forall hle_pt)
    _ = ENNReal.ofReal (8 / (3 * L)) * volume E := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal (8 / (3 * L)) * volume (ball (polarBoxCenter k j) (6 * L)) :=
        mul_le_mul_right (measure_mono inter_subset_left) _
    _ = ENNReal.ofReal (8 / (3 * L)) * (ENNReal.ofReal (6 * L) ^ 2 * NNReal.pi) := by
        rw [Complex.volume_ball]
    _ ≤ ENNReal.ofReal (400 * L) := by
        have hpi4 : Real.pi ≤ 4 := le_trans Real.pi_lt_d2.le (by norm_num)
        have hpi : (NNReal.pi : ℝ≥0∞) ≤ ENNReal.ofReal 4 := by
          rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hpi4
        have hsq : ENNReal.ofReal (6 * L) ^ 2 = ENNReal.ofReal ((6 * L) ^ 2) := by
          rw [sq, sq, ← ENNReal.ofReal_mul (by positivity)]
        rw [hsq]
        calc ENNReal.ofReal (8 / (3 * L)) * (ENNReal.ofReal ((6 * L) ^ 2) * NNReal.pi)
            ≤ ENNReal.ofReal (8 / (3 * L)) * (ENNReal.ofReal ((6 * L) ^ 2) * ENNReal.ofReal 4) :=
              mul_le_mul_right (mul_le_mul_right hpi _) _
          _ = ENNReal.ofReal (8 / (3 * L) * ((6 * L) ^ 2 * 4)) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal (400 * L) := by
              apply ENNReal.ofReal_le_ofReal
              have heq : 8 / (3 * L) * ((6 * L) ^ 2 * 4) = 384 * L := by
                field_simp [hL_pos.ne']; ring
              linarith

/-- Any `t : UnitAddCircle` admits a representative `t_rep ∈ [j * polarLen k, (j + 1) * polarLen k]`
for some `j < 2 ^ k`. -/
private lemma exists_dyadic_unitAddCircle_rep (t : UnitAddCircle) (k : ℕ) :
    ∃ j : ℕ, j < 2 ^ k ∧ ∃ t_rep : ℝ, (t_rep : UnitAddCircle) = t ∧
      (j : ℝ) * polarLen k ≤ t_rep ∧ t_rep ≤ ((j + 1 : ℕ) : ℝ) * polarLen k := by
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective t
  set t_rep : ℝ := Int.fract u
  have ht0 : 0 ≤ t_rep := Int.fract_nonneg u
  have ht1 : t_rep < 1 := Int.fract_lt_one u
  have hmk : (t_rep : UnitAddCircle) = t := by
    rw [← hu]
    change QuotientAddGroup.mk (u - (⌊u⌋ : ℝ)) = QuotientAddGroup.mk u
    rw [QuotientAddGroup.mk_sub, sub_eq_self]
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      (by rw [AddSubgroup.mem_zmultiples_iff]; exact ⟨⌊u⌋, by rw [zsmul_eq_mul, mul_one]⟩)
  set j : ℕ := ⌊t_rep * (2 : ℝ) ^ k⌋₊
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hinv : (2 : ℝ) ^ k * polarLen k = 1 := by
    simp only [polarLen_def]; rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have hj_lt : j < 2 ^ k := by
    have h1 : t_rep * (2 : ℝ) ^ k < ((2 ^ k : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact (Nat.floor_lt (by positivity)).mpr h1
  have hlo : (j : ℝ) ≤ t_rep * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
  have hhi : t_rep * (2 : ℝ) ^ k ≤ ((j + 1 : ℕ) : ℝ) := by
    push_cast; exact (Nat.lt_floor_add_one _).le
  refine ⟨j, hj_lt, t_rep, hmk, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hlo (polarLen_pos k).le
    rwa [mul_assoc, hinv, mul_one] at this
  · have := mul_le_mul_of_nonneg_right hhi (polarLen_pos k).le
    rwa [mul_assoc, hinv, mul_one] at this

/-! ### Section 2: `CarlesonContour` and Main Existence Theorem -/

/-- Weighted area bound on the interior disk `closedBall 0 (15 / 16)`. -/
private lemma lintegral_inv_one_sub_norm_interior_le :
    ∫⁻ z in closedBall (0 : ℂ) (15 / 16 : ℝ),
      ENNReal.ofReal (1 / (1 - ‖z‖)) ∂volume ≤ ENNReal.ofReal 64 := by
  have hle_pt : ∀ z ∈ closedBall (0 : ℂ) (15 / 16 : ℝ),
      ENNReal.ofReal (1 / (1 - ‖z‖)) ≤ ENNReal.ofReal 16 := by
    intro z hz
    have hzn : ‖z‖ ≤ 15 / 16 := mem_closedBall_zero_iff.mp hz
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (by linarith)]
    linarith
  calc ∫⁻ z in closedBall (0 : ℂ) (15 / 16 : ℝ), ENNReal.ofReal (1 / (1 - ‖z‖)) ∂volume
      ≤ ∫⁻ _z in closedBall (0 : ℂ) (15 / 16 : ℝ), ENNReal.ofReal 16 ∂volume :=
        setLIntegral_mono_ae' measurableSet_closedBall (Filter.Eventually.of_forall hle_pt)
    _ = ENNReal.ofReal 16 * volume (closedBall (0 : ℂ) (15 / 16 : ℝ)) := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal 16 * volume (ball (0 : ℂ) 1) :=
        mul_le_mul_right (measure_mono (closedBall_subset_ball (by norm_num))) _
    _ = ENNReal.ofReal 16 * (ENNReal.ofReal 1 ^ 2 * NNReal.pi) := by
        rw [Complex.volume_ball]
    _ ≤ ENNReal.ofReal 64 := by
        have hpi4 : Real.pi ≤ 4 := le_trans Real.pi_lt_d2.le (by norm_num)
        have hpi : (NNReal.pi : ℝ≥0∞) ≤ ENNReal.ofReal 4 := by
          rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hpi4
        rw [ENNReal.ofReal_one, one_pow, one_mul]
        calc ENNReal.ofReal 16 * NNReal.pi
            ≤ ENNReal.ofReal 16 * ENNReal.ofReal 4 := mul_le_mul_right hpi _
          _ = ENNReal.ofReal 64 := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num

/-- Finite union subadditivity for set Lebesgue integrals. -/
private lemma setLIntegral_biUnion_finset_le {ι : Type*}
    (s : Finset ι) (A : ι → Set ℂ) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z in ⋃ i ∈ s, A i, f z ∂volume ≤ ∑ i ∈ s, ∫⁻ z in A i, f z ∂volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    have hun : (⋃ i ∈ insert a t, A i) = A a ∪ ⋃ i ∈ t, A i := by
      ext z; simp only [mem_iUnion, Finset.mem_insert, mem_union, exists_prop]
      exact ⟨by rintro ⟨i, rfl | hi, h⟩; exacts [Or.inl h, Or.inr ⟨i, hi, h⟩],
        by rintro (h | ⟨i, hi, h⟩); exacts [⟨a, Or.inl rfl, h⟩, ⟨i, Or.inr hi, h⟩]⟩
    rw [hun]
    exact (lintegral_union_le f (A a) (⋃ i ∈ t, A i)).trans (add_le_add le_rfl ih)

/-- Subadditivity of nonnegative sums over finite unions. -/
private lemma sum_union_le_nonneg {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

/-- Subadditivity of nonnegative sums over finite indexed unions. -/
private lemma sum_biUnion_le_nonneg {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (g : ι → Finset κ) (f : κ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion g, f x ≤ ∑ i ∈ s, ∑ x ∈ g i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hat]
    exact (sum_union_le_nonneg _ _ f hf).trans (add_le_add le_rfl ih)

/-- Closed dyadic squares lie in the closure of their open interiors. -/
private lemma dyadicSquare_subset_closure_open (n : ℕ) (p : ℤ × ℤ) :
    dyadicSquare n p ⊆ closure (dyadicOpenSquare n p) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  set c : ℂ := dyadicCenter n p
  have hc : c ∈ dyadicOpenSquare n p := dyadicCenter_mem_openSquare n p
  set t : ℝ := min (1 / 2) (ε / (2 * (‖c - z‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set w : ℂ := (1 - t) • z + t • c
  refine ⟨w, ?_, ?_⟩
  · have hre : w.re = (1 - t) * z.re + t * c.re := by simp [w]
    have him : w.im = (1 - t) * z.im + t * c.im := by simp [w]
    exact ⟨by rw [hre]; nlinarith [hz.1, hc.1, ht_pos, ht_lt1],
      by rw [hre]; nlinarith [hz.2.1, hc.2.1, ht_pos, ht_lt1],
      by rw [him]; nlinarith [hz.2.2.1, hc.2.2.1, ht_pos, ht_lt1],
      by rw [him]; nlinarith [hz.2.2.2, hc.2.2.2, ht_pos, ht_lt1]⟩
  · have hzw : z - w = (-t) • (c - z) := by apply Complex.ext <;> simp [w] <;> ring
    rw [dist_eq_norm, hzw, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
    have hmul : t * (2 * (‖c - z‖ + 1)) ≤ ε :=
      (le_div_iff₀ (by positivity : 0 < 2 * (‖c - z‖ + 1))).mp (min_le_right _ _)
    nlinarith only [hmul, ht_pos, norm_nonneg (c - z)]

/-- If a closed set `K ⊆ ball 0 1` satisfies the polar-box dichotomy with respect to a Carleson
family `S_cov ⊆ polarGrid K_max`, then `invDistAreaMeasure K` is a disk Carleson measure. -/
private lemma isDiskCarlesonWith_of_polarCover {δ : ℝ} {K_max : ℕ}
    {S_cov : Finset (ℕ × ℕ)} (hS_grid : ∀ b ∈ S_cov, b ∈ polarGrid K_max)
    (hS_car : ∀ I₀ : ℕ × ℕ, 3 ≤ I₀.1 → I₀.2 < 2 ^ I₀.1 →
      ∑ b ∈ S_cov.filter (fun b ↦ IsDesc b I₀), polarLen b.1 ≤
        (28 + 320000000 / (contourEps1 δ) ^ 2) * polarLen I₀.1)
    {K : Set ℂ}
    (hK_dich : ∀ z ∈ K, ‖z‖ ≤ 15 / 16 ∨
      ∃ b ∈ S_cov, ∃ z_p ∈ polarBox b.1 b.2, ‖z - z_p‖ ≤ (1 / 128 : ℝ) * (1 - ‖z‖)) :
    IsDiskCarlesonWith (contourCarlesonConst δ) (invDistAreaMeasure K) := by
  classical
  set M_car : ℝ := 28 + 320000000 / (contourEps1 δ) ^ 2
  have hM_nonneg : 0 ≤ M_car := by dsimp [M_car]; positivity
  set E : (ℕ × ℕ) → Set ℂ := fun b ↦
    ball (polarBoxCenter b.1 b.2) (6 * polarLen b.1) ∩
      {w : ℂ | (3 / 8 : ℝ) * polarLen b.1 ≤ 1 - ‖w‖}
  have hE_mem : ∀ {b : ℕ × ℕ} (_hb : b ∈ S_cov) {z z_p : ℂ},
      z_p ∈ polarBox b.1 b.2 → ‖z - z_p‖ ≤ (1 / 128 : ℝ) * (1 - ‖z‖) →
      z ∈ E b ∧ (3 / 8 : ℝ) * polarLen b.1 ≤ 1 - ‖z‖ := by
    intro b hb z z_p hzp hdist
    have hb3 : 3 ≤ b.1 := (mem_polarGrid_iff.mp (hS_grid b hb)).1
    have hnb := polarBox_norm_bounds hb3 hzp
    rw [polarLen_succ] at hnb
    have h1zp : 1 - ‖z_p‖ ≤ 1 - ‖z‖ + ‖z - z_p‖ := by
      have := norm_sub_norm_le z z_p; linarith
    have h1z_le : 1 - ‖z‖ - ‖z - z_p‖ ≤ 1 - ‖z_p‖ := by
      have := norm_sub_norm_le z_p z; rw [norm_sub_rev] at this; linarith
    have hlow : (3 / 8 : ℝ) * polarLen b.1 ≤ 1 - ‖z‖ := by
      nlinarith only [hnb.2, h1zp, hdist, polarLen_pos b.1]
    have hup : 1 - ‖z‖ ≤ (128 / 127 : ℝ) * polarLen b.1 := by
      nlinarith only [hnb.1, h1z_le, hdist, polarLen_pos b.1]
    have hdzp : ‖z - z_p‖ ≤ polarLen b.1 / 4 := by
      nlinarith only [hdist, hup, polarLen_pos b.1]
    have hdpc : ‖z_p - polarBoxCenter b.1 b.2‖ ≤ (17 / 4 : ℝ) * polarLen b.1 :=
      dist_polarBoxCenter_le hb3 hzp
    have hball : z ∈ ball (polarBoxCenter b.1 b.2) (6 * polarLen b.1) := by
      rw [mem_ball, dist_eq_norm]
      have htri : ‖z - polarBoxCenter b.1 b.2‖ ≤ ‖z - z_p‖ + ‖z_p - polarBoxCenter b.1 b.2‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - z_p) (z_p - polarBoxCenter b.1 b.2)
      nlinarith only [htri, hdzp, hdpc, polarLen_pos b.1]
    exact ⟨⟨hball, hlow⟩, hlow⟩
  have hE_sum_le : ∀ F : Finset (ℕ × ℕ),
      ∫⁻ z in ⋃ b ∈ F, E b, ENNReal.ofReal (1 / (1 - ‖z‖)) ∂volume ≤
        ENNReal.ofReal (400 * ∑ b ∈ F, polarLen b.1) := by
    intro F
    calc ∫⁻ z in ⋃ b ∈ F, E b, ENNReal.ofReal (1 / (1 - ‖z‖)) ∂volume
        ≤ ∑ b ∈ F, ∫⁻ z in E b, ENNReal.ofReal (1 / (1 - ‖z‖)) ∂volume :=
          setLIntegral_biUnion_finset_le F E _
      _ ≤ ∑ b ∈ F, ENNReal.ofReal (400 * polarLen b.1) :=
          Finset.sum_le_sum fun b _ ↦ lintegral_inv_one_sub_norm_polarBall_le b.1 b.2
      _ = ENNReal.ofReal (∑ b ∈ F, 400 * polarLen b.1) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦ by linarith [polarLen_pos b.1]]
      _ = ENNReal.ofReal (400 * ∑ b ∈ F, polarLen b.1) := by rw [← Finset.mul_sum]
  have hKcar_ge1 :
      64 * (64 + 400 * M_car) ≤ (contourCarlesonConst δ : ℝ) := by
    unfold contourCarlesonConst
    refine le_trans ?_ (Real.le_coe_toNNReal _)
    have hnn : 0 ≤ 400 * 3 * M_car * 12 := by positivity
    dsimp [M_car] at hnn ⊢; linarith
  have hKcar_ge2 :
      400 * 3 * M_car * 12 ≤ (contourCarlesonConst δ : ℝ) := by
    unfold contourCarlesonConst
    refine le_trans ?_ (Real.le_coe_toNNReal _)
    have hnn : 0 ≤ 64 * (64 + 400 * M_car) := by positivity
    dsimp [M_car] at hnn ⊢; linarith
  intro t h hh
  have hbox_meas : MeasurableSet (diskCarlesonBox t h) := by
    have heq : diskCarlesonBox t h =
        ball (0 : ℂ) 1 ∩ (diskAngle ⁻¹' ball t h) ∩ {z : ℂ | 1 - ‖z‖ < 2 * h} := by
      ext z; simp [diskCarlesonBox_def, mem_ball]; tauto
    rw [heq]
    exact (measurableSet_ball.inter (measurable_diskAngle measurableSet_ball)).inter
      (isOpen_lt (continuous_const.sub continuous_norm) continuous_const).measurableSet
  have hmeas_eq : invDistAreaMeasure K (diskCarlesonBox t h) =
      ∫⁻ z in K ∩ diskCarlesonBox t h, ENNReal.ofReal (1 / (1 - ‖z‖)) ∂volume := by
    unfold invDistAreaMeasure
    rw [withDensity_apply _ hbox_meas, Measure.restrict_restrict hbox_meas, inter_comm]
  rw [hmeas_eq]
  by_cases hh_big : 1 / 64 ≤ h
  · -- Case 1: `h ≥ 1 / 64`, bound by the total weighted mass on `K`.
    have hK_sub : K ∩ diskCarlesonBox t h ⊆
        closedBall (0 : ℂ) (15 / 16 : ℝ) ∪ ⋃ b ∈ S_cov, E b := by
      intro z hz
      rcases hK_dich z hz.1 with hrad | ⟨b, hb, z_p, hzp, hdist⟩
      · exact Or.inl (mem_closedBall_zero_iff.mpr hrad)
      · exact Or.inr (Set.mem_biUnion hb (hE_mem hb hzp hdist).1)
    have hS_sum : ∑ b ∈ S_cov, polarLen b.1 ≤ M_car := by
      have hsub_u : S_cov ⊆ (Finset.range 8).biUnion
          (fun j ↦ S_cov.filter (fun b ↦ IsDesc b (3, j))) := by
        intro b hb
        obtain ⟨hb3, _, hbj⟩ := mem_polarGrid_iff.mp (hS_grid b hb)
        have hanc_lt : (polarAnc b 3).2 < 8 := by
          simpa using polarAnc_lt_pow hbj hb3
        refine Finset.mem_biUnion.mpr ⟨(polarAnc b 3).2, Finset.mem_range.mpr hanc_lt,
          Finset.mem_filter.mpr ⟨hb, ?_⟩⟩
        have heq : (3, (polarAnc b 3).2) = polarAnc b 3 := Prod.ext rfl rfl
        rw [heq]; exact isDesc_polarAnc hb3
      calc ∑ b ∈ S_cov, polarLen b.1
          ≤ ∑ b ∈ (Finset.range 8).biUnion
              (fun j ↦ S_cov.filter (fun b ↦ IsDesc b (3, j))), polarLen b.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun b _ _ ↦ (polarLen_pos b.1).le
        _ ≤ ∑ j ∈ Finset.range 8,
              ∑ b ∈ S_cov.filter (fun b ↦ IsDesc b (3, j)), polarLen b.1 :=
            sum_biUnion_le_nonneg _ _ _ fun _ ↦ (polarLen_pos _).le
        _ ≤ ∑ _j ∈ Finset.range 8, M_car * polarLen 3 :=
            Finset.sum_le_sum fun j hj ↦
              hS_car (3, j) le_rfl (by simpa using Finset.mem_range.mp hj)
        _ = 8 * (M_car * polarLen 3) := by simp
        _ = M_car := by simp only [polarLen_def]; ring
    have hint_le :
        ∫⁻ z in K ∩ diskCarlesonBox t h, ENNReal.ofReal (1 / (1 - ‖z‖)) ∂volume ≤
          ENNReal.ofReal (64 + 400 * M_car) := by
      calc ∫⁻ z in K ∩ diskCarlesonBox t h, ENNReal.ofReal (1 / (1 - ‖z‖)) ∂volume
          ≤ ∫⁻ z in closedBall (0 : ℂ) (15 / 16 : ℝ) ∪ ⋃ b ∈ S_cov, E b,
              ENNReal.ofReal (1 / (1 - ‖z‖)) ∂volume := lintegral_mono_set hK_sub
        _ ≤ (∫⁻ z in closedBall (0 : ℂ) (15 / 16 : ℝ), ENNReal.ofReal (1 / (1 - ‖z‖)) ∂volume) +
              ∫⁻ z in ⋃ b ∈ S_cov, E b, ENNReal.ofReal (1 / (1 - ‖z‖)) ∂volume :=
            lintegral_union_le _ _ _
        _ ≤ ENNReal.ofReal 64 + ENNReal.ofReal (400 * ∑ b ∈ S_cov, polarLen b.1) :=
            add_le_add lintegral_inv_one_sub_norm_interior_le (hE_sum_le S_cov)
        _ ≤ ENNReal.ofReal 64 + ENNReal.ofReal (400 * M_car) :=
            add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
        _ = ENNReal.ofReal (64 + 400 * M_car) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
    have hvol : ENNReal.ofReal (1 / 64) ≤ volume (ball t h) :=
      (ENNReal.ofReal_le_ofReal (le_min (by norm_num) hh_big)).trans
        (volume_ball_unitAddCircle_ge t hh)
    calc ∫⁻ z in K ∩ diskCarlesonBox t h, ENNReal.ofReal (1 / (1 - ‖z‖)) ∂volume
        ≤ ENNReal.ofReal (64 + 400 * M_car) := hint_le
      _ = ENNReal.ofReal (64 * (64 + 400 * M_car)) * ENNReal.ofReal (1 / 64) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ (contourCarlesonConst δ : ℝ≥0∞) * volume (ball t h) := by
          refine mul_le_mul' ?_ hvol
          rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hKcar_ge1
  · -- Case 2: `0 < h < 1 / 64`, localize to descendants of 3 adjacent level-`k₀` intervals.
    push Not at hh_big
    set N₀ : ℕ := ⌊1 / (6 * h)⌋₊
    set k₀ : ℕ := Nat.log 2 N₀
    have hN₀_ge8 : 8 ≤ N₀ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (by positivity : 0 < 6 * h)]
      norm_num; linarith
    have hk₀_ge3 : 3 ≤ k₀ := by
      have hlog3 : 3 = Nat.log 2 (2 ^ 3) := (Nat.log_pow (by norm_num : 1 < 2) 3).symm
      rw [hlog3]; exact Nat.log_mono_right hN₀_ge8
    have h2k_inv : (2 : ℝ) ^ k₀ * polarLen k₀ = 1 := by
      simp only [polarLen_def]; rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    have h6h_le : 6 * h ≤ polarLen k₀ := by
      have h1 : (2 : ℝ) ^ k₀ ≤ (N₀ : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N₀ ≠ 0)
      have h2 : (N₀ : ℝ) ≤ 1 / (6 * h) := Nat.floor_le (by positivity)
      have h3 : (2 : ℝ) ^ k₀ * (6 * h) ≤ 1 := by
        have := (le_div_iff₀ (by positivity : 0 < 6 * h)).mp (h1.trans h2); linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (polarLen_pos k₀).le
      rw [show (2 : ℝ) ^ k₀ * (6 * h) * polarLen k₀ =
        6 * h * ((2 : ℝ) ^ k₀ * polarLen k₀) by ring, h2k_inv, mul_one, one_mul] at h4
      exact h4
    have hlen_lt12h : polarLen k₀ < 12 * h := by
      have h1 : (N₀ : ℝ) + 1 ≤ (2 : ℝ) ^ (k₀ + 1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N₀)
      have h2 : 1 / (6 * h) < (N₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : 1 < (2 : ℝ) ^ (k₀ + 1) * (6 * h) := by
        have := (div_lt_iff₀ (by positivity : 0 < 6 * h)).mp (h2.trans_le h1); linarith
      have h4 : (2 : ℝ) ^ (k₀ + 1) = 2 * (2 : ℝ) ^ k₀ := by rw [pow_succ]; ring
      have h5 := mul_lt_mul_of_pos_right h3 (polarLen_pos k₀)
      rw [h4, show 2 * (2 : ℝ) ^ k₀ * (6 * h) * polarLen k₀ =
        12 * h * ((2 : ℝ) ^ k₀ * polarLen k₀) by ring, h2k_inv, mul_one, one_mul] at h5
      exact h5
    obtain ⟨j₀, hj₀_lt, t_rep, ht_mk, ht_lo, ht_hi⟩ := exists_dyadic_unitAddCircle_rep t k₀
    let S_hit : Finset (ℕ × ℕ) := S_cov.filter fun b ↦
      IsDesc b (k₀, j₀) ∨ IsDesc b (k₀, polarLeftNbr k₀ j₀) ∨ IsDesc b (k₀, polarRightNbr k₀ j₀)
    have hbox_sub : K ∩ diskCarlesonBox t h ⊆ ⋃ b ∈ S_hit, E b := by
      intro z ⟨hzK, _hz_ball, hz_ang, hz_rad⟩
      have hzn_big : 15 / 16 < ‖z‖ := by linarith
      rcases hK_dich z hzK with hle | ⟨b, hb, z_p, hzp, hdist⟩
      · exfalso; linarith
      have hEm := hE_mem hb hzp hdist
      have hb_grid := mem_polarGrid_iff.mp (hS_grid b hb)
      have hlen_b_lt : polarLen b.1 < polarLen k₀ := by linarith [hEm.2, hz_rad, h6h_le]
      have hk₀_le_b : k₀ ≤ b.1 := by
        by_contra hlt
        push Not at hlt
        have hge : polarLen k₀ ≤ polarLen b.1 := by
          rw [polarLen_eq_pow_mul hlt.le]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k₀ - b.1) := one_le_pow₀ (by norm_num)
          nlinarith [polarLen_pos k₀]
        linarith
      set jb : ℕ := (polarAnc b k₀).2
      have hjb_lt : jb < 2 ^ k₀ := polarAnc_lt_pow hb_grid.2.2 hk₀_le_b
      have hdesc_jb : IsDesc b (k₀, jb) := by
        have heq : (k₀, jb) = polarAnc b k₀ := Prod.ext rfl rfl
        rw [heq]; exact isDesc_polarAnc hk₀_le_b
      have hjb_mem : jb = j₀ ∨ jb = polarLeftNbr k₀ j₀ ∨ jb = polarRightNbr k₀ j₀ := by
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨hne0, hneL, hneR⟩
        rcases hzp with ⟨r_p, t_p, hr1, _hr2, ht1, ht2, hzp_eq⟩
        have hr_ge : 3 / 4 ≤ r_p := by
          have := polarLen_le_one_eighth hb_grid.1; linarith
        have hr_pos : 0 < r_p := by linarith
        have htp_sub := isDesc_interval_subset hdesc_jb
        have htp_lo : (jb : ℝ) * polarLen k₀ ≤ t_p := htp_sub.1.trans ht1
        have htp_hi : t_p ≤ ((jb + 1 : ℕ) : ℝ) * polarLen k₀ := ht2.trans htp_sub.2
        have hd_ge : polarLen k₀ ≤ dist (t_rep : UnitAddCircle) (t_p : UnitAddCircle) :=
          dist_unitAddCircle_ge_of_not_nbr hk₀_ge3 hj₀_lt hjb_lt hne0 hneL hneR
            ht_lo ht_hi htp_lo htp_hi
        have hang_zp : diskAngle z_p = (t_p : UnitAddCircle) := by
          rw [hzp_eq]; exact diskAngle_polarBox_eq hr_pos
        have hzp_norm : 3 / 4 ≤ ‖z_p‖ := by
          rw [hzp_eq, norm_polarBox_eq hr_pos.le]; exact hr_ge
        have hd_zzp : dist (diskAngle z) (diskAngle z_p) ≤ h := by
          have h1 := dist_diskAngle_le_of_norm_ge (by linarith : (3 / 4 : ℝ) ≤ ‖z‖) hzp_norm
          linarith [h1, hdist, hz_rad]
        have hd_lt : dist t (diskAngle z_p) < 2 * h := by
          calc dist t (diskAngle z_p)
              ≤ dist t (diskAngle z) + dist (diskAngle z) (diskAngle z_p) := dist_triangle _ _ _
            _ = dist (diskAngle z) t + dist (diskAngle z) (diskAngle z_p) := by rw [dist_comm]
            _ < h + h := add_lt_add_of_lt_of_le hz_ang hd_zzp
            _ = 2 * h := by ring
        rw [ht_mk, ← hang_zp] at hd_ge
        linarith
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨hb, ?_⟩) hEm.1
      rcases hjb_mem with h1 | h2 | h3
      · rw [h1] at hdesc_jb; exact Or.inl hdesc_jb
      · rw [h2] at hdesc_jb; exact Or.inr (Or.inl hdesc_jb)
      · rw [h3] at hdesc_jb; exact Or.inr (Or.inr hdesc_jb)
    have hS_hit_sum : ∑ b ∈ S_hit, polarLen b.1 ≤ 3 * M_car * polarLen k₀ := by
      have hsub_u : S_hit ⊆
          S_cov.filter (fun b ↦ IsDesc b (k₀, j₀)) ∪
          (S_cov.filter (fun b ↦ IsDesc b (k₀, polarLeftNbr k₀ j₀)) ∪
           S_cov.filter (fun b ↦ IsDesc b (k₀, polarRightNbr k₀ j₀))) := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbS, h1 | h2 | h3⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbS, h1⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbS, h2⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbS, h3⟩))
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_u
        fun b _ _ ↦ (polarLen_pos b.1).le
      have h2 := sum_union_le_nonneg
        (S_cov.filter (fun b ↦ IsDesc b (k₀, j₀)))
        (S_cov.filter (fun b ↦ IsDesc b (k₀, polarLeftNbr k₀ j₀)) ∪
          S_cov.filter (fun b ↦ IsDesc b (k₀, polarRightNbr k₀ j₀)))
        (fun b ↦ polarLen b.1) (fun _ ↦ (polarLen_pos _).le)
      have h3 := sum_union_le_nonneg
        (S_cov.filter (fun b ↦ IsDesc b (k₀, polarLeftNbr k₀ j₀)))
        (S_cov.filter (fun b ↦ IsDesc b (k₀, polarRightNbr k₀ j₀)))
        (fun b ↦ polarLen b.1) (fun _ ↦ (polarLen_pos _).le)
      have hc0 := hS_car (k₀, j₀) hk₀_ge3 hj₀_lt
      have hcL := hS_car (k₀, polarLeftNbr k₀ j₀) hk₀_ge3 (polarLeftNbr_lt k₀ j₀)
      have hcR := hS_car (k₀, polarRightNbr k₀ j₀) hk₀_ge3 (polarRightNbr_lt k₀ j₀)
      linarith
    have hvol : ENNReal.ofReal h ≤ volume (ball t h) := by
      have hmin : min 1 h = h := min_eq_right (by linarith)
      simpa [hmin] using volume_ball_unitAddCircle_ge t hh
    calc ∫⁻ z in K ∩ diskCarlesonBox t h, ENNReal.ofReal (1 / (1 - ‖z‖)) ∂volume
        ≤ ∫⁻ z in ⋃ b ∈ S_hit, E b, ENNReal.ofReal (1 / (1 - ‖z‖)) ∂volume :=
          lintegral_mono_set hbox_sub
      _ ≤ ENNReal.ofReal (400 * ∑ b ∈ S_hit, polarLen b.1) := hE_sum_le S_hit
      _ ≤ ENNReal.ofReal (400 * (3 * M_car * polarLen k₀)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (400 * 3 * M_car * 12 * h) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [hlen_lt12h, hM_nonneg])
      _ = ENNReal.ofReal (400 * 3 * M_car * 12) * ENNReal.ofReal h := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ (contourCarlesonConst δ : ℝ≥0∞) * volume (ball t h) := by
          refine mul_le_mul' ?_ hvol
          rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hKcar_ge2

/-- Oscillation bound for a holomorphic function with `‖deriv L z‖ ≤ (16 / (7 * δ)) / (1 - ‖z‖)`
across a `W_m`-square (or a subsquare of a `W_m`-square). -/
private lemma norm_sub_le_of_deriv_bound_on_sq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {L : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hLd : DifferentiableOn ℂ L U)
    (hLder : ∀ z ∈ U, ‖deriv L z‖ ≤ (16 / (7 * δ)) / (1 - ‖z‖))
    {q w : ℕ × ℤ × ℤ} (hq : IsWhitneySub (contourSubdiv δ) q.1 q.2)
    (hwq : dyadicSquare w.1 w.2 ⊆ dyadicSquare q.1 q.2)
    (hwU : dyadicSquare w.1 w.2 ⊆ U)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ dyadicSquare w.1 w.2) (hz₂ : z₂ ∈ dyadicSquare w.1 w.2) :
    ‖L z₂ - L z₁‖ ≤ 1 / 16 := by
  let γ : ℝ → ℂ := fun t ↦ z₁ + (t : ℂ) * (z₂ - z₁)
  have hγ_sq : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ dyadicSquare w.1 w.2 := by
    intro t ht
    have hre : (γ t).re = (1 - t) * z₁.re + t * z₂.re := by simp [γ]; ring
    have him : (γ t).im = (1 - t) * z₁.im + t * z₂.im := by simp [γ]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hre]; nlinarith [ht.1, ht.2, hz₁.1, hz₂.1]
    · rw [hre]; nlinarith [ht.1, ht.2, hz₁.2.1, hz₂.2.1]
    · rw [him]; nlinarith [ht.1, ht.2, hz₁.2.2.1, hz₂.2.2.1]
    · rw [him]; nlinarith [ht.1, ht.2, hz₁.2.2.2, hz₂.2.2.2]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (z₂ - z₁) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (z₂ - z₁)) (1 * (z₂ - z₁)) t :=
      Complex.ofRealCLM.hasDerivAt.mul_const (z₂ - z₁)
    have h2 : HasDerivAt (fun s : ℝ ↦ z₁ + (s : ℂ) * (z₂ - z₁)) (0 + 1 * (z₂ - z₁)) t :=
      (hasDerivAt_const t z₁).add h1
    simpa [γ] using h2
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (L ∘ γ) t := fun t ht ↦ by
    have hUmem : γ t ∈ U := hwU (hγ_sq t ht)
    exact ((hLd (γ t) hUmem).differentiableAt (hU.mem_nhds hUmem)).restrictScalars ℝ
      |>.comp t (hγ_deriv t).differentiableAt
  have hdist : ‖z₂ - z₁‖ ≤ (3 / 2 : ℝ) * dyadicSide q.1 :=
    dist_le_of_mem_dyadicSquare (hwq hz₂) (hwq hz₁)
  have h2m_gt : 2048 / δ < (2 : ℝ) ^ contourSubdiv δ := by
    have h1 := contourSubdiv_pow_gt δ
    have h2 : contourEps1 δ ≤ δ / 16 := contourEps1_le_eps hδ0 hδ1
    have h3 : 2048 / δ ≤ 128 / contourEps1 δ := by
      rw [div_le_div_iff₀ hδ0 (contourEps1_pos hδ0)]; linarith
    exact h3.trans_lt h1
  have hder_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (L ∘ γ) t‖ ≤ 1 / 16 := by
    intro t ht
    have hUmem : γ t ∈ U := hwU (hγ_sq t ht)
    have hfd : HasDerivAt L (deriv L (γ t)) (γ t) :=
      ((hLd (γ t) hUmem).differentiableAt (hU.mem_nhds hUmem)).hasDerivAt
    have hcomp : HasDerivAt (L ∘ γ) ((z₂ - z₁) * deriv L (γ t)) t := hfd.scomp t (hγ_deriv t)
    rw [hcomp.deriv, norm_mul, mul_comm]
    have hdb := hLder (γ t) hUmem
    have hlow := (isWhitneySub_bounds hq (hwq (hγ_sq t ht))).1
    have h1z : 0 < 1 - ‖γ t‖ := sub_pos.mpr (mem_ball_zero_iff.mp
      (isWhitneySub_subset_ball hq (hwq (hγ_sq t ht))))
    have hprod_le : ‖deriv L (γ t)‖ * ‖z₂ - z₁‖ ≤
        ((16 / (7 * δ)) / (1 - ‖γ t‖)) * ((3 / 2 : ℝ) * dyadicSide q.1) :=
      mul_le_mul hdb hdist (norm_nonneg _) (by positivity)
    have hstep2 : ((16 / (7 * δ)) / (1 - ‖γ t‖)) * ((3 / 2 : ℝ) * dyadicSide q.1) ≤ 1 / 16 := by
      have hmul_eq : ((16 / (7 * δ)) / (1 - ‖γ t‖)) * ((3 / 2 : ℝ) * dyadicSide q.1) =
          (24 * dyadicSide q.1) / (7 * δ * (1 - ‖γ t‖)) := by
        field_simp [hδ0.ne', h1z.ne']; ring
      rw [hmul_eq, div_le_iff₀ (by positivity)]
      have hmul2 : 2048 < δ * (2 : ℝ) ^ contourSubdiv δ := by
        rwa [div_lt_iff₀ hδ0, mul_comm] at h2m_gt
      have hlow2 : 7 * (δ * (2 : ℝ) ^ contourSubdiv δ) * dyadicSide q.1 ≤
          δ * (1 - ‖γ t‖) := by
        have := mul_le_mul_of_nonneg_left hlow hδ0.le
        linarith
      nlinarith only [hmul2, hlow2, dyadicSide_pos q.1]
    exact hprod_le.trans hstep2
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hder_le
    (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have h0 : (L ∘ γ) 0 = L z₁ := by simp [γ]
  have h1 : (L ∘ γ) 1 = L z₂ := by simp [γ]
  rw [h0, h1, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0)] at hmvt
  linarith

/-- Complete packaged Carleson contour, simply connected collars, holomorphic logarithm `L` of `B₁`,
modulus bounds, and weighted area Carleson bound for a finite Blaschke corona pair `(B₁, B₂)`. -/
public structure CarlesonContour (δ : ℝ) (u₁ u₂ : Circle)
    (A₁ : Multiset ℂ) (A₂ : Finset ℂ) where
  /-- Outer radius enclosing the hole-filled contour family `cc.sOmega`. -/
  r₀ : ℝ
  hr₀ : 0 ≤ r₀ ∧ r₀ < 1
  /-- Initial Whitney subdivision squares where `‖B₂‖` is small. -/
  sInit : Finset (ℕ × ℤ × ℤ)
  /-- Simply connected per-component collars around `sInit`. -/
  cc : ComponentCollars (contourSubdiv δ) r₀ sInit
  /-- Holomorphic logarithm of `B₁` defined on each component collar. -/
  L : ℂ → ℂ
  hL_holo :
    (∀ j, DifferentiableOn ℂ L (gridThickening cc.M₀ (cc.fillCells j))) ∧
    (∀ j, ∀ z ∈ gridThickening cc.M₀ (cc.fillCells j),
      Complex.exp (L z) = blaschkeProduct u₁ A₁ z) ∧
    (∀ j, ∀ z ∈ gridThickening cc.M₀ (cc.fillCells j),
      (L z).re = Real.log ‖blaschkeProduct u₁ A₁ z‖) ∧
    (∀ j, ∀ z ∈ gridThickening cc.M₀ (cc.fillCells j),
      -Real.log (4 / δ) ≤ (L z).re ∧ (L z).re ≤ 0) ∧
    (∀ j, ∀ z ∈ gridThickening cc.M₀ (cc.fillCells j),
      ‖deriv L z‖ ≤ (16 / (7 * δ)) / (1 - ‖z‖))
  hL_osc :
    (∀ j, ∀ q ∈ cc.T j, ∀ z₁ ∈ dyadicSquare q.1 q.2, ∀ z₂ ∈ dyadicSquare q.1 q.2,
      ‖L z₂ - L z₁‖ ≤ 1 / 16) ∧
    (∀ j, ∀ w ∈ cc.cFill j, ∀ z₁ ∈ dyadicSquare w.1 w.2, ∀ z₂ ∈ dyadicSquare w.1 w.2,
      ‖L z₂ - L z₁‖ ≤ 1 / 16) ∧
    (∀ j, ∀ w ∈ cc.A2 j, ∃ q₀ ∈ cc.T j, sqTouch (parent8 w) q₀ ∧
      ∀ x ∈ dyadicSquare w.1 w.2, ∀ q' ∈ cc.T j, sqTouch q' q₀ →
        ∀ z₀ ∈ dyadicSquare q'.1 q'.2, ‖L x - L z₀‖ ≤ 1)
  hB_in :
    (∀ q ∈ cc.sOmega, ∀ z ∈ dyadicSquare q.1 q.2,
      ‖blaschkeProduct u₂ A₂.val z‖ ≤ (3 / 2 : ℝ) * contourEps δ) ∧
    (∀ q ∈ cc.wAll, (∃ q' ∈ cc.sOmega, sqTouch q q') → ∀ z ∈ dyadicSquare q.1 q.2,
      ‖blaschkeProduct u₂ A₂.val z‖ < 2 * contourEps δ ∧
      (7 / 8 : ℝ) * δ ≤ ‖blaschkeProduct u₁ A₁ z‖) ∧
    (∀ q ∈ cc.wAll, (∃ q' ∈ cc.sOmega, sqTouch q q') → ∀ z ∈ dyadicDilateQuarter q.1 q.2,
      z ∈ ball (0 : ℂ) 1 ∧ (3 / 4 : ℝ) * δ ≤ ‖blaschkeProduct u₁ A₁ z‖) ∧
    (∀ j, ∀ z ∈ gridThickening cc.M₀ (cc.fillCells j),
      ‖blaschkeProduct u₂ A₂.val z‖ < 2 * contourEps δ ∧
      (7 / 8 : ℝ) * δ ≤ ‖blaschkeProduct u₁ A₁ z‖)
  hB_out :
    (∀ a ∈ A₂, ∃ q ∈ cc.sOmega, a ∈ dyadicSquare q.1 q.2) ∧
    (∀ z ∈ ball (0 : ℂ) 1, z ∉ (⋃ q ∈ cc.sOmega, dyadicSquare q.1 q.2) →
      contourEps1 δ / 2 ≤ ‖blaschkeProduct u₂ A₂.val z‖) ∧
    (∀ q ∈ cc.wAll \ cc.sOmega, ∀ z ∈ dyadicSquare q.1 q.2,
      contourEps1 δ / 4 ≤ ‖blaschkeProduct u₂ A₂.val z‖) ∧
    (∀ j, ∀ w ∈ cc.A2 j, ∀ z ∈ dyadicSquare w.1 w.2,
      contourEps1 δ / 4 ≤ ‖blaschkeProduct u₂ A₂.val z‖)
  hcar : IsDiskCarlesonWith (contourCarlesonConst δ)
    (invDistAreaMeasure (⋃ j : Fin cc.N, ⋃ w ∈ cc.A2 j, dyadicSquare w.1 w.2))

section ContourAccessors

variable {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
variable (d : CarlesonContour δ u₁ u₂ A₁ A₂)

public lemma CarlesonContour.hr₀_nonneg : 0 ≤ d.r₀ := d.hr₀.1

public lemma CarlesonContour.hr₀_lt : d.r₀ < 1 := d.hr₀.2

public lemma CarlesonContour.hL_diff :
    ∀ j, DifferentiableOn ℂ d.L (gridThickening d.cc.M₀ (d.cc.fillCells j)) := d.hL_holo.1

public lemma CarlesonContour.hL_exp :
    ∀ j, ∀ z ∈ gridThickening d.cc.M₀ (d.cc.fillCells j),
      Complex.exp (d.L z) = blaschkeProduct u₁ A₁ z := d.hL_holo.2.1

public lemma CarlesonContour.hL_re_eq :
    ∀ j, ∀ z ∈ gridThickening d.cc.M₀ (d.cc.fillCells j),
      (d.L z).re = Real.log ‖blaschkeProduct u₁ A₁ z‖ := d.hL_holo.2.2.1

public lemma CarlesonContour.hL_re_bound :
    ∀ j, ∀ z ∈ gridThickening d.cc.M₀ (d.cc.fillCells j),
      -Real.log (4 / δ) ≤ (d.L z).re ∧ (d.L z).re ≤ 0 := d.hL_holo.2.2.2.1

public lemma CarlesonContour.hL_deriv :
    ∀ j, ∀ z ∈ gridThickening d.cc.M₀ (d.cc.fillCells j),
      ‖deriv d.L z‖ ≤ (16 / (7 * δ)) / (1 - ‖z‖) := d.hL_holo.2.2.2.2

public lemma CarlesonContour.hL_T_osc :
    ∀ j, ∀ q ∈ d.cc.T j, ∀ z₁ ∈ dyadicSquare q.1 q.2, ∀ z₂ ∈ dyadicSquare q.1 q.2,
      ‖d.L z₂ - d.L z₁‖ ≤ 1 / 16 := d.hL_osc.1

public lemma CarlesonContour.hL_C_osc :
    ∀ j, ∀ w ∈ d.cc.cFill j, ∀ z₁ ∈ dyadicSquare w.1 w.2, ∀ z₂ ∈ dyadicSquare w.1 w.2,
      ‖d.L z₂ - d.L z₁‖ ≤ 1 / 16 := d.hL_osc.2.1

public lemma CarlesonContour.hL_A2_anchor :
    ∀ j, ∀ w ∈ d.cc.A2 j, ∃ q₀ ∈ d.cc.T j, sqTouch (parent8 w) q₀ ∧
      ∀ x ∈ dyadicSquare w.1 w.2, ∀ q' ∈ d.cc.T j, sqTouch q' q₀ →
        ∀ z₀ ∈ dyadicSquare q'.1 q'.2, ‖d.L x - d.L z₀‖ ≤ 1 := d.hL_osc.2.2

public lemma CarlesonContour.hB₂_Ω :
    ∀ q ∈ d.cc.sOmega, ∀ z ∈ dyadicSquare q.1 q.2,
      ‖blaschkeProduct u₂ A₂.val z‖ ≤ (3 / 2 : ℝ) * contourEps δ := d.hB_in.1

public lemma CarlesonContour.hB₂_touch :
    ∀ q ∈ d.cc.wAll, (∃ q' ∈ d.cc.sOmega, sqTouch q q') → ∀ z ∈ dyadicSquare q.1 q.2,
      ‖blaschkeProduct u₂ A₂.val z‖ < 2 * contourEps δ ∧
      (7 / 8 : ℝ) * δ ≤ ‖blaschkeProduct u₁ A₁ z‖ := d.hB_in.2.1

public lemma CarlesonContour.hB₁_touch_dilate :
    ∀ q ∈ d.cc.wAll, (∃ q' ∈ d.cc.sOmega, sqTouch q q') → ∀ z ∈ dyadicDilateQuarter q.1 q.2,
      z ∈ ball (0 : ℂ) 1 ∧ (3 / 4 : ℝ) * δ ≤ ‖blaschkeProduct u₁ A₁ z‖ := d.hB_in.2.2.1

public lemma CarlesonContour.hB₂_U :
    ∀ j, ∀ z ∈ gridThickening d.cc.M₀ (d.cc.fillCells j),
      ‖blaschkeProduct u₂ A₂.val z‖ < 2 * contourEps δ ∧
      (7 / 8 : ℝ) * δ ≤ ‖blaschkeProduct u₁ A₁ z‖ := d.hB_in.2.2.2

public lemma CarlesonContour.hA₂_sub_Ω :
    ∀ a ∈ A₂, ∃ q ∈ d.cc.sOmega, a ∈ dyadicSquare q.1 q.2 := d.hB_out.1

public lemma CarlesonContour.hB₂_out :
    ∀ z ∈ ball (0 : ℂ) 1, z ∉ (⋃ q ∈ d.cc.sOmega, dyadicSquare q.1 q.2) →
      contourEps1 δ / 2 ≤ ‖blaschkeProduct u₂ A₂.val z‖ := d.hB_out.2.1

public lemma CarlesonContour.hB₂_ext_sq :
    ∀ q ∈ d.cc.wAll \ d.cc.sOmega, ∀ z ∈ dyadicSquare q.1 q.2,
      contourEps1 δ / 4 ≤ ‖blaschkeProduct u₂ A₂.val z‖ := d.hB_out.2.2.1

public lemma CarlesonContour.hB₂_A2 :
    ∀ j, ∀ w ∈ d.cc.A2 j, ∀ z ∈ dyadicSquare w.1 w.2,
      contourEps1 δ / 4 ≤ ‖blaschkeProduct u₂ A₂.val z‖ := d.hB_out.2.2.2

/-- The smooth collar cutoff `χ_A` associated to `CarlesonContour`. -/
@[expose] public def CarlesonContour.chiA : ℂ → ℝ :=
  collarCutoff (Finset.univ.biUnion fun j ↦ subdiv8 (d.cc.T j) ∪ d.cc.A1 j)

public lemma CarlesonContour.contDiff_chiA : ContDiff ℝ (⊤ : ℕ∞) d.chiA :=
  contDiff_collarCutoff _

public lemma CarlesonContour.chiA_mem_Icc (z : ℂ) : d.chiA z ∈ Icc (0 : ℝ) 1 :=
  collarCutoff_mem_Icc _ z

public lemma CarlesonContour.chiA_eq_one_of_mem_T_or_A1
    (j : Fin d.cc.N) {w : ℕ × ℤ × ℤ} (hw : w ∈ subdiv8 (d.cc.T j) ∪ d.cc.A1 j)
    {z : ℂ} (hz : z ∈ dyadicSquare w.1 w.2) : d.chiA z = 1 :=
  collarCutoff_eq_one_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hw⟩) hz

public lemma CarlesonContour.chiA_eq_zero_of_not_mem_C_fill
    {z : ℂ} (hz : z ∉ ⋃ j : Fin d.cc.N, ⋃ w ∈ d.cc.cFill j, dyadicSquare w.1 w.2) :
    d.chiA z = 0 := by
  refine collarCutoff_eq_zero_of_not_mem fun w hw hdil ↦ hz ?_
  rcases Finset.mem_biUnion.mp hw with ⟨j, _, hwj⟩
  exact Set.mem_iUnion.mpr ⟨j, d.cc.hA1_dilate_sub j w hwj hdil⟩

public lemma CarlesonContour.fderiv_chiA_supp {z : ℂ} (hz : fderiv ℝ d.chiA z ≠ 0) :
    ∃ j : Fin d.cc.N, ∃ w ∈ d.cc.A2 j, z ∈ dyadicSquare w.1 w.2 :=
  d.cc.hfderiv_supp z hz

end ContourAccessors

public lemma CarlesonContour.exists_norm_fderiv_chiA_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
      (d : CarlesonContour δ u₁ u₂ A₁ A₂), ∀ z ∈ ball (0 : ℂ) 1,
        ‖fderiv ℝ d.chiA z‖ ≤ C * (2 : ℝ) ^ (contourSubdiv δ + 8) / (1 - ‖z‖) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_fderiv_collarCutoff_le
  refine ⟨C, hC, fun {δ _ _ _ _} d z hz ↦
    hbound (contourSubdiv δ + 8) _ (fun w hw ↦ ?_) z hz⟩
  rcases Finset.mem_biUnion.mp hw with ⟨j, _, hwj⟩
  have hwC : w ∈ d.cc.cFill j := by
    rw [d.cc.hC_eq j]; exact Finset.mem_union_left _ hwj
  exact isWhitneySub_of_mem_subdiv8 d.cc.hW (d.cc.hC_sub j hwC)

/-- **Main Carleson Contour Existence Theorem**: every finite Blaschke corona pair `(B₁, B₂)` with
`0 < δ ≤ 1` admits a complete `CarlesonContour δ u₁ u₂ A₁ A₂`. -/
public theorem exists_carlesonContourData {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (u₁ u₂ : Circle) {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (hA₁ : ∀ a ∈ A₁, ‖a‖ < 1) (hA₂ : ∀ a ∈ A₂, ‖a‖ < 1)
    (hcor : ∀ z ∈ ball (0 : ℂ) 1,
      δ ≤ ‖blaschkeProduct u₁ A₁ z‖ + ‖blaschkeProduct u₂ A₂.val z‖) :
    Nonempty (CarlesonContour δ u₁ u₂ A₁ A₂) := by
  classical
  set B₁ : ℂ → ℂ := blaschkeProduct u₁ A₁
  set B₂ : ℂ → ℂ := blaschkeProduct u₂ A₂.val
  set ε : ℝ := contourEps δ
  set ε₁ : ℝ := contourEps1 δ
  set m : ℕ := contourSubdiv δ
  have hε0 : 0 < ε := contourEps_pos hδ0
  have hε1 : ε ≤ 1 / 16 := contourEps_le hδ1
  have hε₁0 : 0 < ε₁ := contourEps1_pos hδ0
  have hε₁_le : ε₁ ≤ ε := contourEps1_le_eps hδ0 hδ1
  have h2m_ge : (128 : ℝ) ≤ (2 : ℝ) ^ m := contourSubdiv_pow_ge hδ0 hδ1
  have hA₁' : IsUnitDiscBlaschkeZeros A₁ := isUnitDiscBlaschkeZeros_iff.mpr hA₁
  have hA₂_ms : ∀ a ∈ A₂.val, ‖a‖ < 1 := fun a ha ↦ hA₂ a (Finset.mem_val.mp ha)
  have hA₂' : IsUnitDiscBlaschkeZeros A₂.val := isUnitDiscBlaschkeZeros_iff.mpr hA₂_ms
  have hB₁_diff : DifferentiableOn ℂ B₁ (ball (0 : ℂ) 1) :=
    differentiableOn_blaschkeProduct_ball u₁ hA₁'
  have hB₂_diff : DifferentiableOn ℂ B₂ (ball (0 : ℂ) 1) :=
    differentiableOn_blaschkeProduct_ball u₂ hA₂'
  have hB₁_le1 : ∀ z ∈ ball (0 : ℂ) 1, ‖B₁ z‖ ≤ 1 := fun z hz ↦
    norm_blaschkeProduct_le_one u₁ hA₁' hz
  have hB₂_le1 : ∀ z ∈ ball (0 : ℂ) 1, ‖B₂ z‖ ≤ 1 := fun z hz ↦
    norm_blaschkeProduct_le_one u₂ hA₂' hz
  -- Step 1: Polar stopping-time contour for `B₂` at level `ε = δ / 16`.
  obtain ⟨K_max, hK3, hK_big, S_in, S_bdry, S_mix, hS_in_mem, hS_bdry_mem, hS_mix_mem,
      hS_in_lt, hS_cov, hfront, hcar_bdry, hcar_mix⟩ :=
    exists_polarContour_boxes u₂ hA₂_ms hε0 (hε1.trans (by norm_num))
  rw [show ε ^ (200000 : ℕ) = ε₁ from (contourEps1_eq δ).symm] at hS_cov hcar_mix
  -- Step 2: Build the initial `W_m`-family `S_init ⊆ closedBall 0 r₀`.
  set r_pre : ℝ := 1 - polarLen K_max
  set r₀ : ℝ := 1 - polarLen K_max / 2
  have hr_pre_lt : r_pre < 1 := by dsimp [r_pre]; linarith [polarLen_pos K_max]
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith [polarLen_pos K_max]
  have hr₀_nonneg : 0 ≤ r₀ := by
    dsimp [r₀]; linarith [polarLen_le_one_eighth hK3]
  obtain ⟨W_pre, hW_pre, hW_pre_cov⟩ := exists_finset_isWhitneySub_of_norm_le m hr_pre_lt
  let S_init : Finset (ℕ × ℤ × ℤ) := W_pre.filter fun q ↦
    (dyadicSquare q.1 q.2 ∩ ⋃ b ∈ S_in, polarBox b.1 b.2).Nonempty ∨
    ∃ z ∈ dyadicSquare q.1 q.2, ‖B₂ z‖ < ε₁ / 2
  have hS_init_sub : ∀ q ∈ S_init, IsWhitneySub m q.1 q.2 :=
    fun q hq ↦ hW_pre q (Finset.mem_filter.mp hq).1
  have hS_in_rad : ∀ b ∈ S_in, ∀ z ∈ polarBox b.1 b.2, ‖z‖ ≤ r_pre := by
    intro b hb z hz
    have hbg := mem_polarGrid_iff.mp ((hS_in_mem b).mp hb).1
    have hnb := polarBox_norm_bounds hbg.1 hz
    have hlen_le : polarLen K_max ≤ polarLen (b.1 + 1) := by
      have hle : b.1 + 1 ≤ K_max := by omega
      rw [polarLen_eq_pow_mul hle]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (K_max - (b.1 + 1)) := one_le_pow₀ (by norm_num)
      nlinarith [polarLen_pos K_max]
    dsimp [r_pre]; linarith [hnb.2]
  have hsq_rad_of_meet : ∀ q : ℕ × ℤ × ℤ, IsWhitneySub m q.1 q.2 →
      (∃ z₁ ∈ dyadicSquare q.1 q.2, ‖z₁‖ ≤ r_pre) →
      ∀ z ∈ dyadicSquare q.1 q.2, ‖z‖ ≤ r₀ := by
    intro q hq ⟨z₁, hz₁, hz₁_r⟩ z hz
    have hlow := (isWhitneySub_bounds hq hz₁).1
    have hdist := dist_le_of_mem_dyadicSquare hz hz₁
    have htri : ‖z‖ ≤ ‖z₁‖ + ‖z - z₁‖ := by
      have := norm_add_le z₁ (z - z₁); rwa [add_sub_cancel] at this
    have hd_half : ‖z - z₁‖ ≤ (1 - ‖z₁‖) / 2 := by
      nlinarith only [hlow, hdist, h2m_ge, dyadicSide_pos q.1]
    dsimp [r₀, r_pre] at hz₁_r ⊢; linarith
  have hS_init_r : ∀ q ∈ S_init, ∀ z ∈ dyadicSquare q.1 q.2, ‖z‖ ≤ r₀ := by
    intro q hq z hz
    have hqsub := hS_init_sub q hq
    refine hsq_rad_of_meet q hqsub ?_ z hz
    rcases (Finset.mem_filter.mp hq).2 with ⟨z₁, hz₁q, hz₁u⟩ | ⟨z₁, hz₁q, hz₁lt⟩
    · rcases Set.mem_iUnion₂.mp hz₁u with ⟨b, hb, hz₁b⟩
      exact ⟨z₁, hz₁q, hS_in_rad b hb z₁ hz₁b⟩
    · have hz₁b : z₁ ∈ ball (0 : ℂ) 1 := isWhitneySub_subset_ball hqsub hz₁q
      refine ⟨z₁, hz₁q, ?_⟩
      by_contra hgt; push Not at hgt
      have hge := hK_big z₁ hz₁b (by dsimp [r_pre] at hgt; linarith)
      linarith
  have hB₂_init : ∀ q ∈ S_init, ∀ z ∈ dyadicSquare q.1 q.2, ‖B₂ z‖ ≤ (3 / 2 : ℝ) * ε := by
    intro q hq z hz
    have hqsub := hS_init_sub q hq
    have hbase : ∃ z₁ ∈ dyadicSquare q.1 q.2, ‖B₂ z₁‖ < ε := by
      rcases (Finset.mem_filter.mp hq).2 with ⟨z₁, hz₁q, hz₁u⟩ | ⟨z₁, hz₁q, hz₁lt⟩
      · rcases Set.mem_iUnion₂.mp hz₁u with ⟨b, hb, hz₁b⟩
        exact ⟨z₁, hz₁q, hS_in_lt b hb z₁ hz₁b⟩
      · exact ⟨z₁, hz₁q, by linarith⟩
    rcases hbase with ⟨z₁, hz₁q, hz₁_lt⟩
    have hosc := norm_sub_le_on_whitneySub hδ0 hδ1 hB₂_diff hB₂_le1 hqsub hz₁q hz
    have htri : ‖B₂ z‖ ≤ ‖B₂ z₁‖ + ‖B₂ z - B₂ z₁‖ := by
      have := norm_add_le (B₂ z₁) (B₂ z - B₂ z₁); rwa [add_sub_cancel] at this
    linarith
  -- Step 3: Build per-component simply connected collars via `exists_component_collars`.
  obtain ⟨cc⟩ := exists_component_collars m hr₀_lt S_init hS_init_sub hS_init_r
  have hM' : ∀ q ∈ cc.wAll, q.1 ≤ cc.M₀ := fun q hq ↦ by have := cc.hM q hq; omega
  -- Step 4: Modulus bounds on `S_Ω`, touching squares, dilates, `U_j`, and exterior.
  have hB₂_Ω : ∀ q ∈ cc.sOmega, ∀ z ∈ dyadicSquare q.1 q.2, ‖B₂ z‖ ≤ (3 / 2 : ℝ) * ε := by
    have hs_init_R : ∀ p ∈ gridRefine cc.M₀ S_init, max |p.1| |p.2| ≤ cc.R := by
      intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hpq⟩
      exact cc.hW_R q (cc.hS_Ω_sub (cc.hS_init_sub hq)) p hpq
    have hs_init_rad : ∀ p ∈ gridRefine cc.M₀ S_init, ∀ w ∈ dyadicSquare cc.M₀ p, ‖w‖ ≤ r₀ := by
      intro p hp w hw; rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hpq⟩
      have hwq : w ∈ dyadicSquare q.1 q.2 := by
        rw [← biUnion_gridRefineSquare_eq (hM' q (cc.hS_Ω_sub (cc.hS_init_sub hq)))]
        exact Set.mem_biUnion hpq hw
      exact hS_init_r q hq w hwq
    have hs_init_B₂ : ∀ p ∈ gridRefine cc.M₀ S_init, ∀ w ∈ dyadicSquare cc.M₀ p,
        ‖B₂ w‖ ≤ (3 / 2 : ℝ) * ε := by
      intro p hp w hw; rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hpq⟩
      have hwq : w ∈ dyadicSquare q.1 q.2 := by
        rw [← biUnion_gridRefineSquare_eq (hM' q (cc.hS_Ω_sub (cc.hS_init_sub hq)))]
        exact Set.mem_biUnion hpq hw
      exact hB₂_init q hq w hwq
    intro q hq z hz
    have hzq : z ∈ ⋃ p ∈ gridRefineSquare cc.M₀ q.1 q.2, dyadicSquare cc.M₀ p := by
      rwa [biUnion_gridRefineSquare_eq (hM' q (cc.hS_Ω_sub hq))]
    rcases Set.mem_iUnion₂.mp hzq with ⟨p, hpq, hzp⟩
    have hp_fill : p ∈ fillHoles4 (gridRefine cc.M₀ S_init) cc.R := by
      rw [← cc.hS_Ω_fill]; exact Finset.mem_biUnion.mpr ⟨q, hq, hpq⟩
    exact fillHoles4_max_modulus cc.hR_nonneg hs_init_R hr₀_lt hs_init_rad hB₂_diff hs_init_B₂
      hp_fill hzp
  have hB₂_touch : ∀ q ∈ cc.wAll, (∃ q' ∈ cc.sOmega, sqTouch q q') → ∀ z ∈ dyadicSquare q.1 q.2,
      ‖B₂ z‖ < 2 * ε ∧ (7 / 8 : ℝ) * δ ≤ ‖B₁ z‖ := by
    intro q hqW ⟨q', hq'Ω, z₀, hz₀q, hz₀q'⟩ z hz
    have hB₂z₀ := hB₂_Ω q' hq'Ω z₀ hz₀q'
    have hosc := norm_sub_le_on_whitneySub hδ0 hδ1 hB₂_diff hB₂_le1 (cc.hW q hqW) hz₀q hz
    have htri : ‖B₂ z‖ ≤ ‖B₂ z₀‖ + ‖B₂ z - B₂ z₀‖ := by
      have := norm_add_le (B₂ z₀) (B₂ z - B₂ z₀); rwa [add_sub_cancel] at this
    have hlt : ‖B₂ z‖ < 2 * ε := by linarith
    have hzb : z ∈ ball (0 : ℂ) 1 := isWhitneySub_subset_ball (cc.hW q hqW) hz
    have hc := hcor z hzb
    have hε_def : ε = δ / 16 := rfl
    exact ⟨hlt, by linarith⟩
  have hB₁_touch_dilate : ∀ q ∈ cc.wAll, (∃ q' ∈ cc.sOmega, sqTouch q q') →
      ∀ z ∈ dyadicDilateQuarter q.1 q.2, z ∈ ball (0 : ℂ) 1 ∧ (3 / 4 : ℝ) * δ ≤ ‖B₁ z‖ := by
    intro q hqW ht z hz
    set c : ℂ := dyadicCenter q.1 q.2
    have hcq : c ∈ dyadicSquare q.1 q.2 := dyadicCenter_mem_square q.1 q.2
    have hcb : c ∈ ball (0 : ℂ) 1 := isWhitneySub_subset_ball (cc.hW q hqW) hcq
    have h1c : 0 < 1 - ‖c‖ := sub_pos.mpr (mem_ball_zero_iff.mp hcb)
    have hlow := (isWhitneySub_bounds (cc.hW q hqW) hcq).1
    have hdist : ‖z - c‖ ≤ (3 / 2 : ℝ) * dyadicSide q.1 := by
      have hd : 0 < dyadicSide q.1 := dyadicSide_pos q.1
      have hsq : ‖z - c‖ ^ 2 ≤ ((3 / 2 : ℝ) * dyadicSide q.1) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, c, wCenter_def]
        have hre1 : -((3 / 4 : ℝ) * dyadicSide q.1) ≤
            z.re - ((q.2.1 : ℝ) + 1 / 2) * dyadicSide q.1 := by linarith [hz.1]
        have hre2 : z.re - ((q.2.1 : ℝ) + 1 / 2) * dyadicSide q.1 ≤
            (3 / 4 : ℝ) * dyadicSide q.1 := by linarith [hz.2.1]
        have him1 : -((3 / 4 : ℝ) * dyadicSide q.1) ≤
            z.im - ((q.2.2 : ℝ) + 1 / 2) * dyadicSide q.1 := by linarith [hz.2.2.1]
        have him2 : z.im - ((q.2.2 : ℝ) + 1 / 2) * dyadicSide q.1 ≤
            (3 / 4 : ℝ) * dyadicSide q.1 := by linarith [hz.2.2.2]
        nlinarith only [hre1, hre2, him1, him2, hd]
      nlinarith only [hsq, norm_nonneg (z - c), hd]
    have hd_half : ‖z - c‖ ≤ (1 - ‖c‖) / 2 := by
      nlinarith only [hlow, hdist, h2m_ge, dyadicSide_pos q.1]
    have hzb : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      have htri : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
        have := norm_add_le c (z - c); rwa [add_sub_cancel] at this
      linarith
    have hosc := norm_sub_le_of_holo_ball hB₁_diff hB₁_le1 hcb hd_half
    have hosc_le : (4 / (1 - ‖c‖)) * ‖z - c‖ ≤ ε₁ / 128 := by
      have hstep1 :
          (4 / (1 - ‖c‖)) * ‖z - c‖ ≤ (4 / (1 - ‖c‖)) * ((3 / 2 : ℝ) * dyadicSide q.1) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
      have hstep2 : (4 / (1 - ‖c‖)) * ((3 / 2 : ℝ) * dyadicSide q.1) ≤
          6 / (7 * (2 : ℝ) ^ m) := by
        have hpos1 : 0 < 7 * (2 : ℝ) ^ m := by positivity
        have hmul_eq : (4 / (1 - ‖c‖)) * ((3 / 2 : ℝ) * dyadicSide q.1) =
            (6 * dyadicSide q.1) / (1 - ‖c‖) := by ring
        rw [hmul_eq, div_le_div_iff₀ h1c hpos1]
        nlinarith only [hlow, dyadicSide_pos q.1]
      have hstep3 : 6 / (7 * (2 : ℝ) ^ m) ≤ ε₁ / 128 := by
        have hpos1 : 0 < 7 * (2 : ℝ) ^ m := by positivity
        rw [div_le_div_iff₀ hpos1 (by norm_num : (0 : ℝ) < 128)]
        have hmul : 128 < ε₁ * (2 : ℝ) ^ m := by
          have := contourSubdiv_pow_gt δ
          rwa [div_lt_iff₀ hε₁0, mul_comm] at this
        nlinarith only [hmul]
      exact hstep1.trans (hstep2.trans hstep3)
    have hB₁c := (hB₂_touch q hqW ht c hcq).2
    have htri : ‖B₁ c‖ ≤ ‖B₁ z‖ + ‖B₁ z - B₁ c‖ := by
      have := norm_add_le (B₁ z) (B₁ c - B₁ z)
      rw [add_sub_cancel, norm_sub_rev] at this; exact this
    have hε_def : ε = δ / 16 := rfl
    exact ⟨hzb, by linarith⟩
  have hB₂_U : ∀ j, ∀ z ∈ gridThickening cc.M₀ (cc.fillCells j),
      ‖B₂ z‖ < 2 * ε ∧ (7 / 8 : ℝ) * δ ≤ ‖B₁ z‖ := by
    intro j z hz
    obtain ⟨q, hqW, hzq, q', hq'T, hqt⟩ := cc.hU_touch j z hz
    exact hB₂_touch q hqW ⟨q', cc.hT_sub j hq'T, hqt⟩ z hzq
  have hB₂_out : ∀ z ∈ ball (0 : ℂ) 1, z ∉ (⋃ q ∈ cc.sOmega, dyadicSquare q.1 q.2) →
      ε₁ / 2 ≤ ‖B₂ z‖ := by
    intro z hz hnot
    by_contra hlt; push Not at hlt
    have hz_rpre : ‖z‖ ≤ r_pre := by
      by_contra hgt; push Not at hgt
      have hge := hK_big z hz (by dsimp [r_pre] at hgt; linarith)
      linarith
    obtain ⟨n, p, hsub, hmem⟩ := exists_isWhitneySub_mem m hz
    have hq_pre : (n, p) ∈ W_pre :=
      hW_pre_cov n p hsub ⟨z, hmem, mem_closedBall_zero_iff.mpr hz_rpre⟩
    have hq_init : (n, p) ∈ S_init :=
      Finset.mem_filter.mpr ⟨hq_pre, Or.inr ⟨z, hmem, hlt⟩⟩
    exact hnot (Set.mem_biUnion (cc.hS_init_sub hq_init) hmem)
  have hA₂_sub_Ω : ∀ a ∈ A₂, ∃ q ∈ cc.sOmega, a ∈ dyadicSquare q.1 q.2 := by
    intro a ha
    have hab : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hA₂ a ha)
    have hzero : B₂ a = 0 :=
      (blaschkeProduct_eq_zero_iff u₂ hA₂' hab).mpr (Finset.mem_val.mpr ha)
    by_contra hno; push Not at hno
    have hge := hB₂_out a hab (by simpa [Set.mem_iUnion] using hno)
    rw [hzero, norm_zero] at hge; linarith
  have hB₂_ext_sq : ∀ q ∈ cc.wAll \ cc.sOmega, ∀ z ∈ dyadicSquare q.1 q.2,
      ε₁ / 4 ≤ ‖B₂ z‖ := by
    intro q hq z hz
    rcases Finset.mem_sdiff.mp hq with ⟨hqW, hq_not_Ω⟩
    set c : ℂ := dyadicCenter q.1 q.2
    have hcq : c ∈ dyadicSquare q.1 q.2 := dyadicCenter_mem_square q.1 q.2
    have hcb : c ∈ ball (0 : ℂ) 1 := isWhitneySub_subset_ball (cc.hW q hqW) hcq
    have hc_not_Ω : c ∉ ⋃ q' ∈ cc.sOmega, dyadicSquare q'.1 q'.2 := by
      intro hc
      rcases Set.mem_iUnion₂.mp hc with ⟨q', hq'Ω, hcq'⟩
      have hne : q ≠ q' := fun h ↦ hq_not_Ω (h ▸ hq'Ω)
      have hdisj := isWhitneySub_disjoint_open (cc.hW q hqW) (cc.hW q' (cc.hS_Ω_sub hq'Ω)) hne
      have hopen_c : c ∈ dyadicOpenSquare q.1 q.2 := dyadicCenter_mem_openSquare q.1 q.2
      have hcl_sub : dyadicSquare q'.1 q'.2 ⊆ closure (dyadicOpenSquare q'.1 q'.2) :=
        fun w hw ↦ dyadicSquare_subset_closure_open q'.1 q'.2 hw
      exact Set.disjoint_left.mp
        (hdisj.closure_right (isOpen_dyadicOpenSquare q.1 q.2))
        hopen_c (hcl_sub hcq')
    have hB₂c := hB₂_out c hcb hc_not_Ω
    have hosc := norm_sub_le_on_whitneySub hδ0 hδ1 hB₂_diff hB₂_le1 (cc.hW q hqW) hcq hz
    have htri : ‖B₂ c‖ ≤ ‖B₂ z‖ + ‖B₂ z - B₂ c‖ := by
      have := norm_add_le (B₂ z) (B₂ c - B₂ z)
      rw [add_sub_cancel, norm_sub_rev] at this; exact this
    linarith
  have hB₂_A2 : ∀ j, ∀ w ∈ cc.A2 j, ∀ z ∈ dyadicSquare w.1 w.2, ε₁ / 4 ≤ ‖B₂ z‖ := by
    intro j w hw z hz
    have hw_sub : w ∈ subdiv8 cc.wAll := cc.hC_sub j (cc.hA2_sub j hw)
    rcases Finset.mem_biUnion.mp hw_sub with ⟨q, hqW, hwq⟩
    have hpar : parent8 w = q := parent8_of_mem_subdiv8Square hwq
    have hq_ext : q ∈ cc.wAll \ cc.sOmega := hpar ▸ cc.hA2_parent_not_Ω j w hw
    exact hB₂_ext_sq q hq_ext z (dyadicSquare_subset_parent8 hwq hz)
  -- Step 5: Holomorphic logarithm `L` of `B₁` on each simply connected collar `U_j`.
  have hL_exists : ∀ j : Fin cc.N, ∃ Lj : ℂ → ℂ,
      DifferentiableOn ℂ Lj (gridThickening cc.M₀ (cc.fillCells j)) ∧
      EqOn (Complex.exp ∘ Lj) B₁ (gridThickening cc.M₀ (cc.fillCells j)) := by
    intro j
    have hU_open : IsOpen (gridThickening cc.M₀ (cc.fillCells j)) :=
      isOpen_gridThickening cc.M₀ (cc.fillCells j)
    have hU_ball : gridThickening cc.M₀ (cc.fillCells j) ⊆ ball (0 : ℂ) 1 :=
      (cc.hU_rad j).trans (closedBall_subset_ball (by linarith))
    refine TauCeti.Contour.exists_differentiableOn_eqOn_exp_comp_of_filledHull_subset
      hU_open (cc.hU_filledHull j).subset (hB₁_diff.mono hU_ball) ?_
    rintro ⟨z, hzU, hz0⟩
    have hlow := (hB₂_U j z hzU).2
    rw [hz0, norm_zero] at hlow; linarith
  choose L_fam hL_fam_diff hL_fam_exp using hL_exists
  let L : ℂ → ℂ := fun z ↦
    if h : ∃ j : Fin cc.N, z ∈ gridThickening cc.M₀ (cc.fillCells j) then L_fam h.choose z else 0
  have hL_eqOn : ∀ j : Fin cc.N, EqOn L (L_fam j) (gridThickening cc.M₀ (cc.fillCells j)) := by
    intro j z hz
    have hex : ∃ k : Fin cc.N, z ∈ gridThickening cc.M₀ (cc.fillCells k) := ⟨j, hz⟩
    have hchoose : hex.choose = j := by
      by_contra hne
      exact Set.disjoint_left.mp (cc.hU_disj hex.choose j hne) hex.choose_spec hz
    simp only [L, hex, ↓reduceDIte, hchoose]
  have hL_diff : ∀ j, DifferentiableOn ℂ L (gridThickening cc.M₀ (cc.fillCells j)) := fun j ↦
    (hL_fam_diff j).congr (hL_eqOn j)
  have hL_exp : ∀ j, ∀ z ∈ gridThickening cc.M₀ (cc.fillCells j), Complex.exp (L z) = B₁ z := by
    intro j z hz; rw [hL_eqOn j hz]; exact hL_fam_exp j hz
  have hL_re_eq : ∀ j, ∀ z ∈ gridThickening cc.M₀ (cc.fillCells j),
      (L z).re = Real.log ‖B₁ z‖ := by
    intro j z hz
    have hexp := congrArg norm (hL_exp j z hz)
    rw [Complex.norm_exp] at hexp
    rw [← hexp, Real.log_exp]
  have hL_re_bound : ∀ j, ∀ z ∈ gridThickening cc.M₀ (cc.fillCells j),
      -Real.log (4 / δ) ≤ (L z).re ∧ (L z).re ≤ 0 := by
    intro j z hz
    rw [hL_re_eq j z hz]
    have hzb : z ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (cc.hU_rad j hz)).trans_lt (by linarith))
    have hlow := (hB₂_U j z hz).2
    have hhi := hB₁_le1 z hzb
    have hneg : -Real.log (4 / δ) = Real.log (δ / 4) := by
      rw [← Real.log_inv, inv_div]
    constructor
    · rw [hneg]; exact Real.log_le_log (by positivity) (by linarith)
    · exact Real.log_nonpos (norm_nonneg _) hhi
  have hL_deriv : ∀ j, ∀ z ∈ gridThickening cc.M₀ (cc.fillCells j),
      ‖deriv L z‖ ≤ (16 / (7 * δ)) / (1 - ‖z‖) := by
    intro j z hz
    have hU_open : IsOpen (gridThickening cc.M₀ (cc.fillCells j)) :=
      isOpen_gridThickening cc.M₀ (cc.fillCells j)
    have hzb : z ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (cc.hU_rad j hz)).trans_lt (by linarith))
    have hLda : HasDerivAt L (deriv L z) z :=
      ((hL_diff j z hz).differentiableAt (hU_open.mem_nhds hz)).hasDerivAt
    have hexp_d : HasDerivAt (fun w ↦ Complex.exp (L w)) (Complex.exp (L z) * deriv L z) z :=
      hLda.cexp
    have hB₁_d : HasDerivAt B₁ (deriv B₁ z) z :=
      ((hB₁_diff z hzb).differentiableAt (isOpen_ball.mem_nhds hzb)).hasDerivAt
    have heq_ev : (fun w ↦ Complex.exp (L w)) =ᶠ[𝓝 z] B₁ :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨gridThickening cc.M₀ (cc.fillCells j), hU_open.mem_nhds hz, fun w hw ↦ hL_exp j w hw⟩
    have hder_eq : Complex.exp (L z) * deriv L z = deriv B₁ z :=
      (hexp_d.congr_of_eventuallyEq heq_ev.symm).unique hB₁_d
    rw [hL_exp j z hz] at hder_eq
    have hlow := (hB₂_U j z hz).2
    have hB₁_pos : 0 < ‖B₁ z‖ := by linarith
    have hmul_norm : ‖B₁ z‖ * ‖deriv L z‖ = ‖deriv B₁ z‖ := by
      rw [← norm_mul, hder_eq]
    have hder_B₁ := norm_deriv_le_two_div_of_holo_ball hB₁_diff hB₁_le1 hzb
    have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hzb)
    have hmul_le : (7 / 8 : ℝ) * δ * ‖deriv L z‖ ≤ 2 / (1 - ‖z‖) := by
      calc (7 / 8 : ℝ) * δ * ‖deriv L z‖
          ≤ ‖B₁ z‖ * ‖deriv L z‖ := mul_le_mul_of_nonneg_right hlow (norm_nonneg _)
        _ = ‖deriv B₁ z‖ := hmul_norm
        _ ≤ 2 / (1 - ‖z‖) := hder_B₁
    have hdiv_eq : (16 / (7 * δ)) / (1 - ‖z‖) = (2 / (1 - ‖z‖)) / ((7 / 8 : ℝ) * δ) := by
      field_simp [hδ0.ne', h1z.ne']; ring
    rw [hdiv_eq, le_div_iff₀ (by positivity)]
    linarith
  have hL_T_osc : ∀ j, ∀ q ∈ cc.T j, ∀ z₁ ∈ dyadicSquare q.1 q.2,
      ∀ z₂ ∈ dyadicSquare q.1 q.2, ‖L z₂ - L z₁‖ ≤ 1 / 16 := by
    intro j q hq z₁ hz₁ z₂ hz₂
    exact norm_sub_le_of_deriv_bound_on_sq hδ0 hδ1 (isOpen_gridThickening cc.M₀ (cc.fillCells j))
      (hL_diff j) (hL_deriv j) (cc.hW q (cc.hS_Ω_sub (cc.hT_sub j hq))) Subset.rfl
      ((Set.subset_biUnion_of_mem hq).trans (cc.hK_Ω_sub_U j)) hz₁ hz₂
  have hL_C_osc : ∀ j, ∀ w ∈ cc.cFill j, ∀ z₁ ∈ dyadicSquare w.1 w.2,
      ∀ z₂ ∈ dyadicSquare w.1 w.2, ‖L z₂ - L z₁‖ ≤ 1 / 16 := by
    intro j w hw z₁ hz₁ z₂ hz₂
    rcases Finset.mem_biUnion.mp (cc.hC_sub j hw) with ⟨q, hqW, hwq⟩
    exact norm_sub_le_of_deriv_bound_on_sq hδ0 hδ1 (isOpen_gridThickening cc.M₀ (cc.fillCells j))
      (hL_diff j) (hL_deriv j) (cc.hW q hqW) (dyadicSquare_subset_parent8 hwq)
      ((Set.subset_biUnion_of_mem hw).trans (cc.hU_sup j)) hz₁ hz₂
  have hL_A2_anchor : ∀ j, ∀ w ∈ cc.A2 j, ∃ q₀ ∈ cc.T j, sqTouch (parent8 w) q₀ ∧
      ∀ x ∈ dyadicSquare w.1 w.2, ∀ q' ∈ cc.T j, sqTouch q' q₀ →
        ∀ z₀ ∈ dyadicSquare q'.1 q'.2, ‖L x - L z₀‖ ≤ 1 := by
    intro j w hw
    obtain ⟨q₀, hq₀T, hpar_t, u, k, hk12, hu0, huk, huC, hu_t⟩ := cc.hA2_chain j w hw
    refine ⟨q₀, hq₀T, hpar_t, fun x hx q' hq'T hq'q₀ z₀ hz₀ ↦ ?_⟩
    have hchain : ∀ i ≤ k, ∃ y ∈ dyadicSquare (u i).1 (u i).2,
        ‖L x - L y‖ ≤ (i : ℝ) / 16 := by
      intro i
      induction i with
      | zero =>
        intro _
        exact ⟨x, hu0.symm ▸ hx, by simp⟩
      | succ n ih =>
        intro hn1
        obtain ⟨y, hy, hxy⟩ := ih (by omega)
        obtain ⟨p, hpn, hpn1⟩ := hu_t n (by omega)
        have hyp : ‖L y - L p‖ ≤ 1 / 16 := by
          rw [norm_sub_rev]; exact hL_C_osc j (u n) (huC n (by omega)) y hy p hpn
        refine ⟨p, hpn1, ?_⟩
        have htri : ‖L x - L p‖ ≤ ‖L x - L y‖ + ‖L y - L p‖ := by
          have h := norm_add_le (L x - L y) (L y - L p); rwa [sub_add_sub_cancel] at h
        push_cast; linarith
    obtain ⟨yk, hyk_u, hxyk⟩ := hchain k le_rfl
    have hyk_q₀ : yk ∈ dyadicSquare q₀.1 q₀.2 := dyadicSquare_subset_parent8 huk hyk_u
    obtain ⟨z_m, hzm_q', hzm_q₀⟩ := hq'q₀
    have h1 : ‖L yk - L z_m‖ ≤ 1 / 16 := by
      rw [norm_sub_rev]; exact hL_T_osc j q₀ hq₀T yk hyk_q₀ z_m hzm_q₀
    have h2 : ‖L z_m - L z₀‖ ≤ 1 / 16 := by
      rw [norm_sub_rev]; exact hL_T_osc j q' hq'T z_m hzm_q' z₀ hz₀
    have htri1 : ‖L x - L z_m‖ ≤ ‖L x - L yk‖ + ‖L yk - L z_m‖ := by
      have h := norm_add_le (L x - L yk) (L yk - L z_m); rwa [sub_add_sub_cancel] at h
    have htri2 : ‖L x - L z₀‖ ≤ ‖L x - L z_m‖ + ‖L z_m - L z₀‖ := by
      have h := norm_add_le (L x - L z_m) (L z_m - L z₀); rwa [sub_add_sub_cancel] at h
    have hk_real : (k : ℝ) ≤ 12 := by exact_mod_cast hk12
    linarith
  -- Step 6: Disk Carleson bound for `invDistAreaMeasure K_A2`.
  let K_A2 : Set ℂ := ⋃ j : Fin cc.N, ⋃ w ∈ cc.A2 j, dyadicSquare w.1 w.2
  let S_cov : Finset (ℕ × ℕ) := S_bdry ∪ S_mix
  have hS_cov_grid : ∀ b ∈ S_cov, b ∈ polarGrid K_max := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb1 | hb2
    · exact ((hS_bdry_mem b).mp hb1).1
    · exact ((hS_mix_mem b).mp hb2).1
  have hS_cov_car : ∀ I₀ : ℕ × ℕ, 3 ≤ I₀.1 → I₀.2 < 2 ^ I₀.1 →
      ∑ b ∈ S_cov.filter (fun b ↦ IsDesc b I₀), polarLen b.1 ≤
        (28 + 320000000 / (contourEps1 δ) ^ 2) * polarLen I₀.1 := by
    intro I₀ hI3 hIj
    have hsub : S_cov.filter (fun b ↦ IsDesc b I₀) ⊆
        S_bdry.filter (fun b ↦ IsDesc b I₀) ∪ S_mix.filter (fun b ↦ IsDesc b I₀) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbU, hd⟩
      rcases Finset.mem_union.mp hbU with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hd⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hd⟩)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ (polarLen_pos b.1).le
    have h2 := sum_union_le_nonneg
      (S_bdry.filter (fun b ↦ IsDesc b I₀))
      (S_mix.filter (fun b ↦ IsDesc b I₀))
      (fun b ↦ polarLen b.1) (fun _ ↦ (polarLen_pos _).le)
    have hcb := hcar_bdry I₀ hI3 hIj
    have hcm := hcar_mix I₀ hI3 hIj
    linarith
  have hK_A2_dich : ∀ z ∈ K_A2, ‖z‖ ≤ 15 / 16 ∨
      ∃ b ∈ S_cov, ∃ z_p ∈ polarBox b.1 b.2, ‖z - z_p‖ ≤ (1 / 128 : ℝ) * (1 - ‖z‖) := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨j, hzj⟩
    rcases Set.mem_iUnion₂.mp hzj with ⟨w, hwA2, hzw⟩
    set q : ℕ × ℤ × ℤ := parent8 w
    have hw_sub : w ∈ subdiv8 cc.wAll := cc.hC_sub j (cc.hA2_sub j hwA2)
    have hq_ext : q ∈ cc.wAll \ cc.sOmega := cc.hA2_parent_not_Ω j w hwA2
    have hqW : q ∈ cc.wAll := (Finset.mem_sdiff.mp hq_ext).1
    have hq_not_Ω : q ∉ cc.sOmega := (Finset.mem_sdiff.mp hq_ext).2
    have hzq : z ∈ dyadicSquare q.1 q.2 := by
      rcases Finset.mem_biUnion.mp hw_sub with ⟨q₁, _, hwq₁⟩
      have hpar : q = q₁ := parent8_of_mem_subdiv8Square hwq₁
      rw [hpar]; exact dyadicSquare_subset_parent8 hwq₁ hzw
    obtain ⟨q_T, hq_T, htouch⟩ := cc.hA2_parent_touch j w hwA2
    have hq'_ex : ∃ q' ∈ S_init, sqTouch q q' := by
      rcases cc.hbridge j q hq_ext q_T hq_T htouch with
        ⟨q', _, hq'in, _, hedge⟩ | ⟨_, _, hq_Tin, _, _⟩
      · exact ⟨q', hq'in, sqTouch_of_edgeTouch hedge⟩
      · exact ⟨q_T, hq_Tin, htouch⟩
    obtain ⟨q', hq'in, z_m, hzm_q, hzm_q'⟩ := hq'_ex
    have hq'sub : IsWhitneySub m q'.1 q'.2 := hS_init_sub q' hq'in
    have hside_le : dyadicSide q'.1 ≤ 2 * dyadicSide q.1 := by
      have hadj := isWhitneySub_adj_level (cc.hW q hqW) hq'sub ⟨z_m, hzm_q, hzm_q'⟩
      by_cases hle : q.1 ≤ q'.1
      · exact (dyadicSide_anti hle).trans (by linarith [dyadicSide_pos q.1])
      · have heq : q.1 = q'.1 + 1 := by omega
        rw [heq, dyadicSide_succ]; ring_nf; exact le_rfl
    have hdist_q' : ∀ u ∈ dyadicSquare q'.1 q'.2, ‖u - z‖ ≤ (1 / 128 : ℝ) * (1 - ‖z‖) := by
      intro u hu
      have h1 : ‖u - z_m‖ ≤ (3 / 2 : ℝ) * dyadicSide q'.1 := dist_le_of_mem_dyadicSquare hu hzm_q'
      have h2 : ‖z_m - z‖ ≤ (3 / 2 : ℝ) * dyadicSide q.1 := dist_le_of_mem_dyadicSquare hzm_q hzq
      have htri : ‖u - z‖ ≤ ‖u - z_m‖ + ‖z_m - z‖ := by
        have h := norm_add_le (u - z_m) (z_m - z); rwa [sub_add_sub_cancel] at h
      have hlow := (isWhitneySub_bounds (cc.hW q hqW) hzq).1
      nlinarith only [htri, h1, h2, hside_le, hlow, h2m_ge, dyadicSide_pos q.1]
    have hSin_closed : IsClosed (⋃ b ∈ S_in, polarBox b.1 b.2) :=
      Set.Finite.isClosed_biUnion S_in.finite_toSet fun b _ ↦ (isCompact_polarBox b.1 b.2).isClosed
    have hcenter_not_Sin : dyadicCenter q.1 q.2 ∉ ⋃ b ∈ S_in, polarBox b.1 b.2 := by
      intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨b, hb, hcb⟩
      have hc_rad : ‖dyadicCenter q.1 q.2‖ ≤ r_pre := hS_in_rad b hb _ hcb
      have hq_pre : q ∈ W_pre := hW_pre_cov q.1 q.2 (cc.hW q hqW)
        ⟨dyadicCenter q.1 q.2, dyadicCenter_mem_square q.1 q.2,
          mem_closedBall_zero_iff.mpr hc_rad⟩
      have hq_in : q ∈ S_init := Finset.mem_filter.mpr
        ⟨hq_pre, Or.inl ⟨dyadicCenter q.1 q.2, dyadicCenter_mem_square q.1 q.2, hmem⟩⟩
      exact hq_not_Ω (cc.hS_init_sub hq_in)
    have hbdry_of_in : ∀ z_in ∈ dyadicSquare q'.1 q'.2,
        z_in ∈ (⋃ b ∈ S_in, polarBox b.1 b.2) →
        ∃ b ∈ S_cov, ∃ z_p ∈ polarBox b.1 b.2, ‖z - z_p‖ ≤ (1 / 128 : ℝ) * (1 - ‖z‖) := by
      intro z_in hz_in_q' hz_in_u
      obtain ⟨s, hs, hfr⟩ := exists_mem_frontier_segment hSin_closed hz_in_u hcenter_not_Sin
      set z_p : ℂ := (1 - s) • z_in + s • dyadicCenter q.1 q.2
      rcases Set.mem_iUnion₂.mp (hfront hfr) with ⟨b, hb, hzp_b⟩
      refine ⟨b, Finset.mem_union_left _ hb, z_p, hzp_b, ?_⟩
      have hd1 : ‖z_in - z‖ ≤ (1 / 128 : ℝ) * (1 - ‖z‖) := hdist_q' z_in hz_in_q'
      have hd2 : ‖dyadicCenter q.1 q.2 - z‖ ≤ (1 / 128 : ℝ) * (1 - ‖z‖) := by
        have h1 := dist_le_of_mem_dyadicSquare (dyadicCenter_mem_square q.1 q.2) hzq
        have hlow := (isWhitneySub_bounds (cc.hW q hqW) hzq).1
        nlinarith only [h1, hlow, h2m_ge, dyadicSide_pos q.1]
      have hsplit : z_p - z = (1 - s) • (z_in - z) + s • (dyadicCenter q.1 q.2 - z) := by
        apply Complex.ext <;> simp [z_p] <;> ring
      rw [norm_sub_rev, hsplit]
      have htri := norm_add_le ((1 - s) • (z_in - z)) (s • (dyadicCenter q.1 q.2 - z))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]),
        Real.norm_of_nonneg hs.1] at htri
      nlinarith only [htri, hd1, hd2, hs.1, hs.2]
    rcases (Finset.mem_filter.mp hq'in).2 with ⟨z_in, hz_in_q', hz_in_u⟩ | ⟨z_sm, hz_sm_q', hB₂sm⟩
    · exact Or.inr (hbdry_of_in z_in hz_in_q' hz_in_u)
    · by_cases h78 : 7 / 8 ≤ ‖z_sm‖
      · have hz_sm_b : z_sm ∈ ball (0 : ℂ) 1 := isWhitneySub_subset_ball hq'sub hz_sm_q'
        obtain ⟨b, hbU, hzb⟩ := hS_cov z_sm hz_sm_b h78 hB₂sm
        rcases Finset.mem_union.mp hbU with hb_in | hb_mix
        · exact Or.inr (hbdry_of_in z_sm hz_sm_q' (Set.mem_biUnion hb_in hzb))
        · refine Or.inr ⟨b, Finset.mem_union_right _ hb_mix, z_sm, hzb, ?_⟩
          rw [norm_sub_rev]; exact hdist_q' z_sm hz_sm_q'
      · push Not at h78
        refine Or.inl ?_
        have hd := hdist_q' z_sm hz_sm_q'
        have htri : ‖z‖ ≤ ‖z_sm‖ + ‖z_sm - z‖ := by
          have := norm_add_le z_sm (z - z_sm)
          rw [add_sub_cancel, norm_sub_rev] at this; exact this
        linarith
  have hcar : IsDiskCarlesonWith (contourCarlesonConst δ) (invDistAreaMeasure K_A2) :=
    isDiskCarlesonWith_of_polarCover hS_cov_grid hS_cov_car hK_A2_dich
  exact ⟨⟨r₀, ⟨hr₀_nonneg, hr₀_lt⟩, S_init, cc, L,
    ⟨hL_diff, hL_exp, hL_re_eq, hL_re_bound, hL_deriv⟩,
    ⟨hL_T_osc, hL_C_osc, hL_A2_anchor⟩,
    ⟨hB₂_Ω, hB₂_touch, hB₁_touch_dilate, hB₂_U⟩,
    ⟨hA₂_sub_Ω, hB₂_out, hB₂_ext_sq, hB₂_A2⟩,
    hcar⟩⟩

end Complex
