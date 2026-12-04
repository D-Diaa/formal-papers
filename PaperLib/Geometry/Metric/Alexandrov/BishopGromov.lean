module

public import PaperLib.Geometry.Metric.Alexandrov.Basic
public import PaperLib.Geometry.Metric.SmallRoughAngle
public import PaperLib.Topology.MetricSpace.Doubling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Synthetic Bishop–Gromov Hausdorff Measure Comparison, Doubling, and Angular Total Boundedness

This module develops radial geodesic contraction, synthetic Bishop–Gromov Hausdorff measure
comparison, single-ball-to-global volume propagation, uniform separated-set packing bounds,
metric doubling, and uniform angular total boundedness (`ATB(ε)`) for geodesic $\mathrm{CBB}(k)$
spaces ($k \le 0$).

## Main declarations

- `Metric.HasPosFiniteBallHausdorffMeasure`, `Metric.hasPosFiniteBallHausdorffMeasure_def`,
  `Metric.hasPosFiniteBallHausdorffMeasure_iff`,
  `Metric.HasPosFiniteBallHausdorffMeasure.dimH_univ_eq`: positive finite $n$-dimensional
  Hausdorff measure on balls and Hausdorff dimension equality.
- `Metric.cbbRadialFactor`, `Metric.cbbRadialFactor_pos`, `Metric.cbbRadialFactor_le_one`,
  `Metric.cbbRadialFactor_anti_R`: hyperbolic radial distortion factor
  $(\sqrt{-k} R / \sinh(\sqrt{-k} R))^2$ ($k < 0$) and $1$ ($k \ge 0$).
- `Metric.exists_radial_contraction_of_isCBB_zero`,
  `Metric.exists_radial_contraction_of_isCBB_of_neg`,
  `Metric.exists_radial_contraction_ball_of_isCBB`: radial geodesic contraction in $\mathrm{CBB}(k)$
  ($k \le 0$).
- `Metric.hausdorffMeasure_le_image_of_mul_dist_le`, `Metric.hausdorffMeasure_ball_le_of_isCBB`,
  `Metric.hasPosFiniteBallHausdorffMeasure_of_exists_ball_of_isCBB`,
  `Metric.dimH_univ_eq_of_exists_ball_of_isCBB`: synthetic Bishop–Gromov comparison and
  single-ball-to-global propagation.
- `Metric.card_cast_le_of_subset_closedBall_of_isCBB`,
  `Metric.card_le_of_subset_closedBall_of_isCBB`, `Metric.card_le_of_subset_ball_of_isCBB`,
  `Metric.isDoublingWith_of_isCBB_zero_of_hasPosFiniteBallHausdorffMeasure`,
  `Metric.cbbBallDoublingConst`,
  `Metric.isDoublingWith_ball_of_isCBB_of_hasPosFiniteBallHausdorffMeasure`: uniform packing and
  global/ball metric doubling.
- `Metric.cbbZeroAtbConst`, `Metric.isATBWith_of_isCBB_zero_of_hasPosFiniteBallHausdorffMeasure`,
  `Metric.isATB_of_isCBB_zero_of_hasPosFiniteBallHausdorffMeasure`, `Metric.cbbNegAtbConst`,
  `Metric.isATBAtWith_of_isCBB_of_neg_of_hasPosFiniteBallHausdorffMeasure`,
  `Metric.exists_isATBAtWith_of_isCBB_of_hasPosFiniteBallHausdorffMeasure`,
  `Metric.isLocallyATB_of_isCBB_of_hasPosFiniteBallHausdorffMeasure`: uniform global and local
  `ATB(ε)`.
- `Metric.hasPosFiniteBallHausdorffMeasure_real`,
  `Metric.hasPosFiniteBallHausdorffMeasure_euclideanSpace`,
  `Metric.not_hasPosFiniteBallHausdorffMeasure_real_of_ne_one`: nontrivial witnesses.
-/

public section

open Filter Set MeasureTheory
open scoped MeasureTheory ENNReal NNReal Topology

namespace Metric

/-! ### 1. Positive Finite Ball Hausdorff Measure -/

section PosFiniteBallHausdorff

/-- A metric space $X$ has *positive finite $n$-dimensional Hausdorff measure on open balls* if
every open ball $B(x, r)$ of radius $r > 0$ satisfies $0 < \mathcal{H}^n(B(x, r)) < \infty$ with
respect to the Borel $\sigma$-algebra on $X$. -/
def HasPosFiniteBallHausdorffMeasure (n : ℕ) (X : Type*) [MetricSpace X] : Prop :=
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  ∀ (x : X) {r : ℝ}, 0 < r → 0 < μH[(n : ℝ)] (ball x r) ∧ μH[(n : ℝ)] (ball x r) < ⊤

/-- Explicit equational unfolding of `Metric.HasPosFiniteBallHausdorffMeasure`. -/
lemma hasPosFiniteBallHausdorffMeasure_def (n : ℕ) (X : Type*) [MetricSpace X] :
    HasPosFiniteBallHausdorffMeasure n X =
      (let _ : MeasurableSpace X := borel X
       have _ : BorelSpace X := ⟨rfl⟩
       ∀ (x : X) {r : ℝ}, 0 < r → 0 < μH[(n : ℝ)] (ball x r) ∧ μH[(n : ℝ)] (ball x r) < ⊤) := by
  rfl

/-- Characterization of `Metric.HasPosFiniteBallHausdorffMeasure` using any Borel measurable space
instance on `X`. -/
@[simp, grind =]
lemma hasPosFiniteBallHausdorffMeasure_iff {n : ℕ} {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    HasPosFiniteBallHausdorffMeasure n X ↔
      ∀ (x : X) {r : ℝ}, 0 < r → 0 < μH[(n : ℝ)] (ball x r) ∧ μH[(n : ℝ)] (ball x r) < ⊤ := by
  borelize X; rfl

lemma HasPosFiniteBallHausdorffMeasure.hausdorffMeasure_ball_pos {n : ℕ} {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : HasPosFiniteBallHausdorffMeasure n X) (x : X) {r : ℝ} (hr : 0 < r) :
    0 < μH[(n : ℝ)] (ball x r) := (hasPosFiniteBallHausdorffMeasure_iff.mp h x hr).1

lemma HasPosFiniteBallHausdorffMeasure.hausdorffMeasure_ball_lt_top {n : ℕ} {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : HasPosFiniteBallHausdorffMeasure n X) (x : X) {r : ℝ} (hr : 0 < r) :
    μH[(n : ℝ)] (ball x r) < ⊤ := (hasPosFiniteBallHausdorffMeasure_iff.mp h x hr).2

/-- A nonempty metric space with positive finite $n$-dimensional Hausdorff measure on every open
ball has global Hausdorff dimension equal to $n$. -/
theorem HasPosFiniteBallHausdorffMeasure.dimH_univ_eq {n : ℕ} {X : Type*} [MetricSpace X]
    [Nonempty X] (h : HasPosFiniteBallHausdorffMeasure n X) :
    dimH (Set.univ : Set X) = (n : ℝ≥0∞) := by
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨p₀⟩ := ‹Nonempty X›
  have huniv : (Set.univ : Set X) = ⋃ m : ℕ, ball p₀ ((m : ℝ) + 1) := by
    ext x; simp only [mem_univ, mem_iUnion, mem_ball, true_iff]
    obtain ⟨m, hm⟩ := exists_nat_gt (dist x p₀); exact ⟨m, by linarith⟩
  refine le_antisymm ?_ ?_
  · rw [huniv, dimH_iUnion]
    exact iSup_le fun m ↦ dimH_le_of_hausdorffMeasure_ne_top (d := (n : ℝ≥0))
      (by simpa using (h.hausdorffMeasure_ball_lt_top p₀ (by positivity : (0 : ℝ) < m + 1)).ne)
  · have hpos : 0 < μH[(n : ℝ)] (Set.univ : Set X) :=
      (h.hausdorffMeasure_ball_pos p₀ zero_lt_one).trans_le (measure_mono (subset_univ _))
    exact le_dimH_of_hausdorffMeasure_ne_zero (d := (n : ℝ≥0)) (by simpa using hpos.ne')

end PosFiniteBallHausdorff

/-! ### 2. Hyperbolic Radial Factor and Geodesic Contraction -/

section RadialFactor

/-- Radial distortion factor for geodesic contraction on $B(p, R)$ in a $\mathrm{CBB}(k)$ space:
$(\sqrt{-k} R / \sinh(\sqrt{-k} R))^2$ when $k < 0$, and $1$ when $k \ge 0$. -/
noncomputable def cbbRadialFactor (k R : ℝ) : ℝ :=
  if k < 0 then (Real.sqrt (-k) * R / Real.sinh (Real.sqrt (-k) * R)) ^ 2 else 1

lemma cbbRadialFactor_def (k R : ℝ) :
    cbbRadialFactor k R =
      if k < 0 then (Real.sqrt (-k) * R / Real.sinh (Real.sqrt (-k) * R)) ^ 2 else 1 := by
  rfl

@[simp, grind =]
lemma cbbRadialFactor_of_nonneg {k : ℝ} (hk : 0 ≤ k) (R : ℝ) : cbbRadialFactor k R = 1 := by
  rw [cbbRadialFactor_def]; simp [not_lt.mpr hk]

@[grind =]
lemma cbbRadialFactor_zero (R : ℝ) : cbbRadialFactor 0 R = 1 :=
  cbbRadialFactor_of_nonneg le_rfl R

lemma cbbRadialFactor_of_neg {k : ℝ} (hk : k < 0) (R : ℝ) :
    cbbRadialFactor k R = (Real.sqrt (-k) * R / Real.sinh (Real.sqrt (-k) * R)) ^ 2 := by
  rw [cbbRadialFactor_def]; simp [hk]

private lemma id_le_sinh_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  simpa [Real.sinh_zero] using Real.sinh_sub_id_strictMono.monotone hu

private lemma sinh_div_self_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    Real.sinh u / u ≤ Real.sinh v / v := by
  let g : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hgd t : HasDerivAt g (t * Real.sinh t) t := by
    convert ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t) using 1
    ring
  have hg_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g t :=
    (by simp [g] : g 0 = 0) ▸ monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun x _ ↦ (hgd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hgd x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hgd x).deriv, interior_Icc] at *
        exact mul_nonneg hx.1.le (Real.sinh_nonneg_iff.mpr hx.1.le))
      (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hf {t : ℝ} (ht : t ∈ Icc u v) : HasDerivAt (fun x ↦ Real.sinh x / x) (g t / t ^ 2) t := by
    convert (Real.hasDerivAt_sinh t).div (hasDerivAt_id' t) (hu.trans_le ht.1).ne' using 1
    simp [g, mul_comm]
  exact monotoneOn_of_deriv_nonneg (convex_Icc u v)
    (fun _ hx ↦ (hf hx).continuousAt.continuousWithinAt)
    (fun _ hx ↦ (hf (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      have hx' := interior_subset hx; rw [(hf hx').deriv]
      exact div_nonneg (hg_nn (hu.le.trans hx'.1)) (sq_nonneg x))
    (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv

private lemma sinh_le_mul_of_le {u U : ℝ} (hu : 0 ≤ u) (huU : u ≤ U) :
    Real.sinh u ≤ (Real.sinh U / U) * u := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  · exact (div_le_iff₀ hu_pos).mp (sinh_div_self_mono hu_pos huU)

/-- Positivity of `Metric.cbbRadialFactor k R` for every `0 < R`. -/
lemma cbbRadialFactor_pos {k R : ℝ} (hR : 0 < R) : 0 < cbbRadialFactor k R := by
  rw [cbbRadialFactor_def]; split_ifs with hk
  · have hκR := mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hk)) hR
    exact sq_pos_of_pos (div_pos hκR (Real.sinh_pos_iff.mpr hκR))
  · exact zero_lt_one

/-- `Metric.cbbRadialFactor k R ≤ 1` for every `0 < R`. -/
lemma cbbRadialFactor_le_one {k R : ℝ} (hR : 0 < R) : cbbRadialFactor k R ≤ 1 := by
  rw [cbbRadialFactor_def]; split_ifs with hk
  · have hκR := mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hk)) hR
    have hdiv := (div_le_one (Real.sinh_pos_iff.mpr hκR)).mpr (id_le_sinh_of_nonneg hκR.le)
    have hnn := div_nonneg hκR.le (Real.sinh_nonneg_iff.mpr hκR.le)
    nlinarith
  · exact le_rfl

/-- Antitonicity of `Metric.cbbRadialFactor k R` in the radius `R > 0`. -/
lemma cbbRadialFactor_anti_R {k R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (h12 : R₁ ≤ R₂) :
    cbbRadialFactor k R₂ ≤ cbbRadialFactor k R₁ := by
  rw [cbbRadialFactor_def, cbbRadialFactor_def]; split_ifs with hk
  · have hκ := Real.sqrt_pos.mpr (neg_pos.mpr hk)
    have hu₁ := mul_pos hκ hR₁; have hu₂ := mul_pos hκ (hR₁.trans_le h12)
    have hmono := sinh_div_self_mono hu₁ (mul_le_mul_of_nonneg_left h12 hκ.le)
    have hinv : Real.sqrt (-k) * R₂ / Real.sinh (Real.sqrt (-k) * R₂) ≤
        Real.sqrt (-k) * R₁ / Real.sinh (Real.sqrt (-k) * R₁) := by
      rw [div_le_div_iff₀ (Real.sinh_pos_iff.mpr hu₂) (Real.sinh_pos_iff.mpr hu₁)]
      linarith [(div_le_div_iff₀ hu₁ hu₂).mp hmono]
    exact sq_le_sq' (by linarith [div_nonneg hu₂.le (Real.sinh_nonneg_iff.mpr hu₂.le)]) hinv
  · exact le_rfl

end RadialFactor

section RadialContraction

variable {X : Type*} [MetricSpace X]

private noncomputable def chooseGeodesic [TauCeti.IsGeodesicSpace X] (p x : X) : ℝ → X :=
  (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p x).choose

private lemma chooseGeodesic_spec [TauCeti.IsGeodesicSpace X] (p x : X) :
    TauCeti.IsGeodesicSegment (chooseGeodesic p x) p x :=
  (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p x).choose_spec

private lemma chooseGeodesic_self [TauCeti.IsGeodesicSpace X] (p : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : chooseGeodesic p p t = p := by
  have hd := (chooseGeodesic_spec p p).dist_source_apply ht
  rw [dist_self, mul_zero] at hd; exact (dist_eq_zero.mp hd).symm

private lemma sinh_half_sq_eq_of_comparisonAngleK {k : ℝ} (hk : k < 0) (p x y : X) :
    Real.sinh (Real.sqrt (-k) * dist x y / 2) ^ 2 =
      Real.sinh (Real.sqrt (-k) * (dist p x - dist p y) / 2) ^ 2 +
        Real.sinh (Real.sqrt (-k) * dist p x) * Real.sinh (Real.sqrt (-k) * dist p y) *
          Real.sin (comparisonAngleK k p x y / 2) ^ 2 := by
  set κ := Real.sqrt (-k); set a := κ * dist p x; set b := κ * dist p y
  set d := κ * dist x y; set θ := comparisonAngleK k p x y
  have hlaw := cosh_mul_dist_eq_of_comparisonAngleK hk p x y
  have hcosh_double (u : ℝ) : Real.cosh u = 1 + 2 * Real.sinh (u / 2) ^ 2 := by
    have h1 := Real.cosh_two_mul (u / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h1
    linarith [Real.cosh_sq_sub_sinh_sq (u / 2)]
  have hcos_double : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h1
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [show κ * (dist p x - dist p y) / 2 = (a - b) / 2 by dsimp [a, b]; ring]
  change Real.cosh d = Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b * Real.cos θ at hlaw
  rw [hcos_double] at hlaw
  linarith [hlaw, Real.cosh_sub a b, hcosh_double d, hcosh_double (a - b)]

/-- **Radial geodesic contraction in $\mathrm{CBB}(0)$**: in a $\mathrm{CBB}(0)$ geodesic space,
scaling along minimizing geodesics from `p` by factor `λ ∈ (0, 1]` satisfies
`λ * dist x y ≤ dist (ρ x) (ρ y)` globally on `X`. -/
theorem exists_radial_contraction_of_isCBB_zero [TauCeti.IsGeodesicSpace X] (h : IsCBB 0 X)
    (p : X) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ ρ : X → X, ρ p = p ∧ (∀ x : X, dist p (ρ x) = lam * dist p x) ∧
      ∀ x y : X, lam * dist x y ≤ dist (ρ x) (ρ y) := by
  let ρ : X → X := fun x ↦ chooseGeodesic p x lam
  have hlamI : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam0.le, hlam1⟩
  have hdist : ∀ x : X, dist p (ρ x) = lam * dist p x := fun x ↦
    (chooseGeodesic_spec p x).dist_source_apply hlamI
  refine ⟨ρ, chooseGeodesic_self p hlamI, hdist, fun x y ↦ ?_⟩
  by_cases hx : x = p; · rw [hx, show ρ p = p from chooseGeodesic_self p hlamI, hdist y]
  by_cases hy : y = p
  · rw [hy, show ρ p = p from chooseGeodesic_self p hlamI, dist_comm (ρ x) p,
      hdist x, dist_comm x p]
  have hγ := chooseGeodesic_spec p x; have hσ := chooseGeodesic_spec p y
  have hcos := h.comparisonCosK_mono le_rfl hx hy hγ hσ ⟨hlam0, hlam1⟩ ⟨zero_lt_one, le_rfl⟩
    ⟨hlam0, hlam1⟩ ⟨zero_lt_one, le_rfl⟩ hlam1 hlam1
  rw [comparisonCosK_zero, comparisonCosK_zero, hγ.target, hσ.target] at hcos
  have hsq1 := dist_sq_eq_of_comparisonAngle p (ρ x) (ρ y)
  have hsq2 := dist_sq_eq_of_comparisonAngle p x y
  rw [cos_comparisonAngle, hdist x, hdist y] at hsq1; rw [cos_comparisonAngle] at hsq2
  exact (sq_le_sq₀ (mul_nonneg hlam0.le dist_nonneg) dist_nonneg).mp
    (by nlinarith [hcos, hsq1, hsq2, show 0 ≤ 2 * lam ^ 2 * dist p x * dist p y by positivity])

/-- **Radial geodesic contraction in $\mathrm{CBB}(k)$ ($k < 0$)**: in a $\mathrm{CBB}(k)$ geodesic
space, radial scaling by `λ ∈ (0, 1]` on `ball p R` satisfies
`λ * cbbRadialFactor k R * dist x y ≤ dist (ρ x) (ρ y)` for all `x, y ∈ ball p R`. -/
theorem exists_radial_contraction_of_isCBB_of_neg [TauCeti.IsGeodesicSpace X] {k : ℝ}
    (hk : k < 0) (h : IsCBB k X) (p : X) {R lam : ℝ} (hR : 0 < R) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) :
    ∃ ρ : X → X, ρ p = p ∧ (∀ x : X, dist p (ρ x) = lam * dist p x) ∧
      ∀ x ∈ ball p R, ∀ y ∈ ball p R,
        lam * cbbRadialFactor k R * dist x y ≤ dist (ρ x) (ρ y) := by
  let ρ : X → X := fun x ↦ chooseGeodesic p x lam
  have hlamI : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam0.le, hlam1⟩
  have hdist : ∀ x : X, dist p (ρ x) = lam * dist p x := fun x ↦
    (chooseGeodesic_spec p x).dist_source_apply hlamI
  refine ⟨ρ, chooseGeodesic_self p hlamI, hdist, fun x hxR y hyR ↦ ?_⟩
  have hfac_le := cbbRadialFactor_le_one (k := k) hR
  by_cases hx : x = p
  · rw [hx, show ρ p = p from chooseGeodesic_self p hlamI, hdist y]
    calc lam * cbbRadialFactor k R * dist p y
        = (lam * dist p y) * cbbRadialFactor k R := by ring
      _ ≤ (lam * dist p y) * 1 := mul_le_mul_of_nonneg_left hfac_le (by positivity)
      _ = lam * dist p y := mul_one _
  by_cases hy : y = p
  · rw [hy, show ρ p = p from chooseGeodesic_self p hlamI, dist_comm (ρ x) p, hdist x,
      dist_comm x p]
    calc lam * cbbRadialFactor k R * dist p x
        = (lam * dist p x) * cbbRadialFactor k R := by ring
      _ ≤ (lam * dist p x) * 1 := mul_le_mul_of_nonneg_left hfac_le (by positivity)
      _ = lam * dist p x := mul_one _
  set κ := Real.sqrt (-k); have hκ : 0 < κ := Real.sqrt_pos.mpr (neg_pos.mpr hk)
  have ha : dist p x ≤ R := by rw [dist_comm]; exact (mem_ball.mp hxR).le
  have hb : dist p y ≤ R := by rw [dist_comm]; exact (mem_ball.mp hyR).le
  set M := Real.sinh (κ * R) / (κ * R)
  have hM : 0 < M := zero_lt_one.trans_le
    ((one_le_div (mul_pos hκ hR)).mpr (id_le_sinh_of_nonneg (mul_pos hκ hR).le))
  have hsh_scale {u : ℝ} (hu0 : 0 ≤ u) (huR : u ≤ κ * R) :
      (lam / M) * Real.sinh u ≤ Real.sinh (lam * u) := by
    have h3 : Real.sinh u / M ≤ u := (div_le_iff₀ hM).mpr (by linarith [sinh_le_mul_of_le hu0 huR])
    exact (by ring : (lam / M) * Real.sinh u = lam * (Real.sinh u / M)) ▸
      (mul_le_mul_of_nonneg_left h3 hlam0.le).trans (id_le_sinh_of_nonneg (mul_nonneg hlam0.le hu0))
  have hupper : Real.sinh (κ * dist (ρ x) (ρ y) / 2) ^ 2 ≤
      M ^ 2 * (κ * dist (ρ x) (ρ y) / 2) ^ 2 := by
    have htri : dist (ρ x) (ρ y) ≤ 2 * R := by
      have := dist_triangle_left (ρ x) (ρ y) p; rw [hdist x, hdist y] at this
      nlinarith [dist_nonneg (x := p) (y := x), dist_nonneg (x := p) (y := y)]
    have hle : κ * dist (ρ x) (ρ y) / 2 ≤ κ * R := by
      have hmul := mul_le_mul_of_nonneg_left htri hκ.le; linarith
    simpa only [mul_pow] using (sq_le_sq₀ (Real.sinh_nonneg_iff.mpr (by positivity))
      (by positivity)).mpr (sinh_le_mul_of_le (u := κ * dist (ρ x) (ρ y) / 2) (by positivity) hle)
  have hterm1 : (lam / M) ^ 2 * Real.sinh (κ * (dist p x - dist p y) / 2) ^ 2 ≤
      Real.sinh (κ * (dist p (ρ x) - dist p (ρ y)) / 2) ^ 2 := by
    have habs_le : κ * |dist p x - dist p y| / 2 ≤ κ * R := by
      have : |dist p x - dist p y| ≤ R := abs_sub_le_iff.mpr
        ⟨by linarith [dist_nonneg (x := p) (y := y)], by linarith [dist_nonneg (x := p) (y := x)]⟩
      nlinarith
    have hsq_abs (t : ℝ) : Real.sinh t ^ 2 = Real.sinh |t| ^ 2 := by
      rcases le_total 0 t with ht | ht <;> simp [abs_of_nonneg, abs_of_nonpos, ht]
    have hsq := (sq_le_sq₀
      (mul_nonneg (div_nonneg hlam0.le hM.le) (Real.sinh_nonneg_iff.mpr (by positivity)))
      (Real.sinh_nonneg_iff.mpr (by positivity))).mpr (hsh_scale (by positivity) habs_le)
    rw [mul_pow] at hsq
    rw [hsq_abs (κ * (dist p (ρ x) - dist p (ρ y)) / 2), hsq_abs (κ * (dist p x - dist p y) / 2),
      hdist x, hdist y,
      show κ * (lam * dist p x - lam * dist p y) / 2 = lam * (κ * (dist p x - dist p y) / 2) by
        ring, abs_mul, abs_of_pos hlam0, abs_div, abs_mul, abs_of_pos hκ, abs_two]
    exact hsq
  have hγ := chooseGeodesic_spec p x; have hσ := chooseGeodesic_spec p y
  have hang : comparisonAngleK k p x y ≤ comparisonAngleK k p (ρ x) (ρ y) := by
    simpa [hγ.target, hσ.target] using h.comparisonAngleK_anti hk.le hx hy hγ hσ
      ⟨hlam0, hlam1⟩ ⟨zero_lt_one, le_rfl⟩ ⟨hlam0, hlam1⟩ ⟨zero_lt_one, le_rfl⟩ hlam1 hlam1
  have hsin : Real.sin (comparisonAngleK k p x y / 2) ≤
      Real.sin (comparisonAngleK k p (ρ x) (ρ y) / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [comparisonAngleK_nonneg k p x y, Real.pi_pos])
      (by linarith [comparisonAngleK_le_pi k p (ρ x) (ρ y)]) (by linarith)
  have hsin_nn : 0 ≤ Real.sin (comparisonAngleK k p x y / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [comparisonAngleK_nonneg k p x y])
      (by linarith [comparisonAngleK_le_pi k p x y, Real.pi_pos])
  have hsh_a : (lam / M) * Real.sinh (κ * dist p x) ≤ Real.sinh (κ * dist p (ρ x)) := by
    rw [hdist x, show κ * (lam * dist p x) = lam * (κ * dist p x) by ring]
    exact hsh_scale (by positivity) (mul_le_mul_of_nonneg_left ha hκ.le)
  have hsh_b : (lam / M) * Real.sinh (κ * dist p y) ≤ Real.sinh (κ * dist p (ρ y)) := by
    rw [hdist y, show κ * (lam * dist p y) = lam * (κ * dist p y) by ring]
    exact hsh_scale (by positivity) (mul_le_mul_of_nonneg_left hb hκ.le)
  have hterm2 : (lam / M) ^ 2 * (Real.sinh (κ * dist p x) * Real.sinh (κ * dist p y) *
      Real.sin (comparisonAngleK k p x y / 2) ^ 2) ≤
      Real.sinh (κ * dist p (ρ x)) * Real.sinh (κ * dist p (ρ y)) *
        Real.sin (comparisonAngleK k p (ρ x) (ρ y) / 2) ^ 2 := by
    have hprod := mul_le_mul hsh_a hsh_b
      (mul_nonneg (div_nonneg hlam0.le hM.le) (Real.sinh_nonneg_iff.mpr (by positivity)))
      (Real.sinh_nonneg_iff.mpr (by positivity))
    have hprod' : (lam / M) ^ 2 * (Real.sinh (κ * dist p x) * Real.sinh (κ * dist p y)) ≤
        Real.sinh (κ * dist p (ρ x)) * Real.sinh (κ * dist p (ρ y)) := by nlinarith
    have hstep := mul_le_mul hprod' ((sq_le_sq₀ hsin_nn (hsin_nn.trans hsin)).mpr hsin)
      (sq_nonneg _) (mul_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))
        (Real.sinh_nonneg_iff.mpr (by positivity)))
    linarith [mul_assoc ((lam / M) ^ 2) (Real.sinh (κ * dist p x) * Real.sinh (κ * dist p y))
      (Real.sin (comparisonAngleK k p x y / 2) ^ 2)]
  have hlow_d := (sq_le_sq₀ (by positivity) (Real.sinh_nonneg_iff.mpr (by positivity))).mpr
    (id_le_sinh_of_nonneg (u := κ * dist x y / 2) (by positivity))
  have hchain : (lam / M) ^ 2 * (κ * dist x y / 2) ^ 2 ≤
      M ^ 2 * (κ * dist (ρ x) (ρ y) / 2) ^ 2 := by
    calc (lam / M) ^ 2 * (κ * dist x y / 2) ^ 2
        ≤ (lam / M) ^ 2 * Real.sinh (κ * dist x y / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hlow_d (sq_nonneg _)
      _ ≤ Real.sinh (κ * dist (ρ x) (ρ y) / 2) ^ 2 := by
          rw [sinh_half_sq_eq_of_comparisonAngleK hk p x y,
            sinh_half_sq_eq_of_comparisonAngleK hk p (ρ x) (ρ y), mul_add]; linarith
      _ ≤ M ^ 2 * (κ * dist (ρ x) (ρ y) / 2) ^ 2 := hupper
  have hdivM : (lam * M⁻¹ ^ 2 * (κ * dist x y / 2)) ^ 2 ≤ (κ * dist (ρ x) (ρ y) / 2) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hchain (sq_nonneg M⁻¹)
    have h2 : M⁻¹ ^ 2 * (M ^ 2 * (κ * dist (ρ x) (ρ y) / 2) ^ 2) =
        (κ * dist (ρ x) (ρ y) / 2) ^ 2 := by field_simp [hM.ne']
    linarith [show M⁻¹ ^ 2 * ((lam / M) ^ 2 * (κ * dist x y / 2) ^ 2) =
      (lam * M⁻¹ ^ 2 * (κ * dist x y / 2)) ^ 2 by ring]
  have hroot := (sq_le_sq₀ (by positivity) (by positivity)).mp hdivM
  rw [cbbRadialFactor_of_neg hk, show (κ * R / Real.sinh (κ * R)) ^ 2 = M⁻¹ ^ 2 by
    dsimp [M]; rw [inv_div]]
  exact le_of_mul_le_mul_left (by linarith : (κ / 2) * (lam * M⁻¹ ^ 2 * dist x y) ≤ _) (half_pos hκ)

/-- **Unified radial geodesic contraction in $\mathrm{CBB}(k)$ ($k \le 0$)**: for `0 < r ≤ R`,
there exists a map `ρ : X → X` sending `ball p R` into `ball p r` with lower distance distortion
at least `(r / R) * cbbRadialFactor k R`. -/
theorem exists_radial_contraction_ball_of_isCBB [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0)
    (h : IsCBB k X) (p : X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∃ ρ : X → X, ρ p = p ∧ (∀ x ∈ ball p R, ρ x ∈ ball p r) ∧
      ∀ x ∈ ball p R, ∀ y ∈ ball p R,
        (r / R) * cbbRadialFactor k R * dist x y ≤ dist (ρ x) (ρ y) := by
  have hR : 0 < R := hr.trans_le hrR
  have hlam0 : 0 < r / R := div_pos hr hR
  have hlam1 : r / R ≤ 1 := (div_le_one hR).mpr hrR
  have hmaps {ρ : X → X} (hdist : ∀ x : X, dist p (ρ x) = (r / R) * dist p x) :
      ∀ x ∈ ball p R, ρ x ∈ ball p r := fun x hx ↦ by
    rw [mem_ball, dist_comm, hdist x]
    have hx' : dist p x < R := by rw [dist_comm]; exact mem_ball.mp hx
    calc (r / R) * dist p x < (r / R) * R := mul_lt_mul_of_pos_left hx' hlam0
      _ = r := div_mul_cancel₀ r hR.ne'
  rcases hk.eq_or_lt with rfl | hk_neg
  · obtain ⟨ρ, hρp, hdist, hlip⟩ := exists_radial_contraction_of_isCBB_zero h p hlam0 hlam1
    exact ⟨ρ, hρp, hmaps hdist, fun x _ y _ ↦ by simpa [cbbRadialFactor_zero] using hlip x y⟩
  · obtain ⟨ρ, hρp, hdist, hlip⟩ :=
      exists_radial_contraction_of_isCBB_of_neg hk_neg h p hR hlam0 hlam1
    exact ⟨ρ, hρp, hmaps hdist, hlip⟩

end RadialContraction

/-! ### 3. Synthetic Bishop–Gromov Hausdorff Measure Comparison and Propagation -/

section BishopGromov

/-- Hausdorff measure lower bound for a map expanding distances by at least `c > 0` on a subset
`s` of a metric space. -/
theorem hausdorffMeasure_le_image_of_mul_dist_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} {s : Set X} {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (hf : ∀ x ∈ s, ∀ y ∈ s, c * dist x y ≤ dist (f x) (f y)) :
    ENNReal.ofReal (c ^ d) * μH[d] s ≤ μH[d] (f '' s) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · simp
  have hinj : s.InjOn f := fun x hx y hy hxy ↦ by
    have h1 := hf x hx y hy; rw [hxy, dist_self] at h1
    exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h1 hc) dist_nonneg)
  let g : Y → X := fun y ↦ if hy : ∃ x ∈ s, f x = y then hy.choose else x₀
  have hgf : ∀ x ∈ s, g (f x) = x := fun x hx ↦ by
    have hex : ∃ x' ∈ s, f x' = f x := ⟨x, hx, rfl⟩
    dsimp [g]; rw [dite_eq_iff]; left; exact ⟨hex, hinj hex.choose_spec.1 hx hex.choose_spec.2⟩
  have himg : g '' (f '' s) = s := by
    ext x; refine ⟨?_, fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, hgf x hx⟩⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [hgf u hu]
  have hlip : LipschitzOnWith c⁻¹.toNNReal g (f '' s) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hgf x hx, hgf y hy, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le)]
    exact (le_inv_mul_iff₀ hc).mpr (hf x hx y hy)
  have hle : μH[d] s ≤ (c⁻¹.toNNReal : ℝ≥0∞) ^ d * μH[d] (f '' s) := by
    simpa only [himg] using hlip.hausdorffMeasure_image_le hd
  have hcoe : ENNReal.ofReal (c ^ d) = (c.toNNReal : ℝ≥0∞) ^ d := by
    rw [← ENNReal.ofReal_rpow_of_pos hc, ENNReal.ofReal]
  have hinv_coe : (c⁻¹.toNNReal : ℝ≥0∞) ^ d = ((c.toNNReal : ℝ≥0∞) ^ d)⁻¹ := by
    rw [← ENNReal.inv_rpow, Real.toNNReal_inv, ENNReal.coe_inv (Real.toNNReal_pos.mpr hc).ne']
  rw [hcoe]
  calc (c.toNNReal : ℝ≥0∞) ^ d * μH[d] s
      ≤ (c.toNNReal : ℝ≥0∞) ^ d * ((c⁻¹.toNNReal : ℝ≥0∞) ^ d * μH[d] (f '' s)) :=
        mul_le_mul_right hle _
    _ = ((c.toNNReal : ℝ≥0∞) ^ d * ((c.toNNReal : ℝ≥0∞) ^ d)⁻¹) * μH[d] (f '' s) := by
        rw [hinv_coe, mul_assoc]
    _ = μH[d] (f '' s) := by
        rw [ENNReal.mul_inv_cancel (by simp [(Real.toNNReal_pos.mpr hc).ne'])
          (ENNReal.rpow_ne_top_of_nonneg hd ENNReal.coe_ne_top), one_mul]

/-- **Synthetic Bishop–Gromov Hausdorff measure comparison**: in a $\mathrm{CBB}(k)$ geodesic
space ($k \le 0$), for every $n \in \mathbb{N}$, $p \in X$, and $0 < r \le R$,
$$\Bigl(\frac{r}{R} \cdot \mathrm{cbbRadialFactor}(k, R)\Bigr)^n \, \mathcal{H}^n(B(p, R))
  \le \mathcal{H}^n(B(p, r)).$$ -/
theorem hausdorffMeasure_ball_le_of_isCBB {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0) (h : IsCBB k X) (n : ℕ)
    (p : X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ENNReal.ofReal (((r / R) * cbbRadialFactor k R) ^ n) * μH[(n : ℝ)] (ball p R) ≤
      μH[(n : ℝ)] (ball p r) := by
  have hR := hr.trans_le hrR
  have hc := mul_pos (div_pos hr hR) (cbbRadialFactor_pos (k := k) hR)
  obtain ⟨ρ, -, hmaps, hlip⟩ := exists_radial_contraction_ball_of_isCBB hk h p hr hrR
  have hmeas := hausdorffMeasure_le_image_of_mul_dist_le hc (Nat.cast_nonneg n) hlip
  rw [Real.rpow_natCast] at hmeas
  exact hmeas.trans (measure_mono (image_subset_iff.mpr hmaps))

/-- **Single-ball-to-global Hausdorff measure propagation**: in a $\mathrm{CBB}(k)$ geodesic space
($k \le 0$), if a single open ball $B(p_0, \rho)$ ($\rho > 0$) has positive finite
$n$-dimensional Hausdorff measure, then every open ball in $X$ has positive finite
$n$-dimensional Hausdorff measure. -/
theorem hasPosFiniteBallHausdorffMeasure_of_exists_ball_of_isCBB {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0)
    (h : IsCBB k X) {n : ℕ} {p₀ : X} {ρ : ℝ} (hρ : 0 < ρ)
    (hpos : 0 < μH[(n : ℝ)] (ball p₀ ρ)) (hfin : μH[(n : ℝ)] (ball p₀ ρ) < ⊤) :
    HasPosFiniteBallHausdorffMeasure n X := by
  rw [hasPosFiniteBallHausdorffMeasure_iff]; intro x r hr; constructor
  · set R₁ := max r (dist x p₀ + ρ); have hR₁ : 0 < R₁ := hr.trans_le (le_max_left _ _)
    have hsub₁ : ball p₀ ρ ⊆ ball x R₁ := fun z hz ↦ by
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z p₀ x, dist_comm p₀ x, le_max_right r (dist x p₀ + ρ)]
    have hc_pos := ENNReal.ofReal_pos.mpr
      (pow_pos (mul_pos (div_pos hr hR₁) (cbbRadialFactor_pos (k := k) hR₁)) n)
    exact (ENNReal.mul_pos hc_pos.ne' (hpos.trans_le (measure_mono hsub₁)).ne').trans_le
      (hausdorffMeasure_ball_le_of_isCBB hk h n x hr (le_max_left _ _))
  · set R₂ := max ρ (dist x p₀ + r); have hR₂ : 0 < R₂ := hρ.trans_le (le_max_left _ _)
    have hsub₂ : ball x r ⊆ ball p₀ R₂ := fun z hz ↦ by
      rw [mem_ball] at hz ⊢; linarith [dist_triangle z x p₀, le_max_right ρ (dist x p₀ + r)]
    have hbg := hausdorffMeasure_ball_le_of_isCBB hk h n p₀ hρ (R := R₂) (le_max_left _ _)
    have hc_ne0 := (ENNReal.ofReal_pos.mpr
      (pow_pos (mul_pos (div_pos hρ hR₂) (cbbRadialFactor_pos (k := k) hR₂)) n)).ne'
    have hbig_lt : μH[(n : ℝ)] (ball p₀ R₂) < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.mul_top hc_ne0] at hbg
      exact hfin.not_ge hbg
    exact (measure_mono hsub₂).trans_lt hbig_lt

/-- If a $\mathrm{CBB}(k)$ geodesic space ($k \le 0$) has a single open ball of positive finite
$n$-dimensional Hausdorff measure, then its global Hausdorff dimension equals $n$. -/
theorem dimH_univ_eq_of_exists_ball_of_isCBB {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0) (h : IsCBB k X) {n : ℕ}
    {p₀ : X} {ρ : ℝ} (hρ : 0 < ρ) (hpos : 0 < μH[(n : ℝ)] (ball p₀ ρ))
    (hfin : μH[(n : ℝ)] (ball p₀ ρ) < ⊤) :
    dimH (Set.univ : Set X) = (n : ℝ≥0∞) := by
  have _ : Nonempty X := ⟨p₀⟩
  exact (hasPosFiniteBallHausdorffMeasure_of_exists_ball_of_isCBB hk h hρ hpos hfin).dimH_univ_eq

end BishopGromov

/-! ### 4. Uniform Packing, Metric Doubling, and Angular Total Boundedness -/

section PackingAndDoubling

variable {X : Type*} [MetricSpace X]

/-- **Uniform separated-set packing bound on closed balls in $\mathrm{CBB}(k)$ ($k \le 0$)**:
any finite `s`-separated subset `S ⊆ closedBall p R` (`0 < s ≤ 2 * R`) has cardinality at most
`((6 * R / s) / cbbRadialFactor k (3 * R)) ^ n`. -/
theorem card_cast_le_of_subset_closedBall_of_isCBB [TauCeti.IsGeodesicSpace X] {k : ℝ}
    (hk : k ≤ 0) (h : IsCBB k X) {n : ℕ} (hμ : HasPosFiniteBallHausdorffMeasure n X) (p : X)
    {R s : ℝ} (hs : 0 < s) (hsR : s ≤ 2 * R) {S : Finset X}
    (hS_sub : (S : Set X) ⊆ closedBall p R)
    (hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → s ≤ dist x y) :
    (S.card : ℝ) ≤ ((6 * R / s) / cbbRadialFactor k (3 * R)) ^ n := by
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  have hR : 0 < R := by linarith
  have hs2 : 0 < s / 2 := half_pos hs; have h3R : 0 < 3 * R := by linarith
  set c := (s / 2 / (3 * R)) * cbbRadialFactor k (3 * R)
  have hc_pos : 0 < c := mul_pos (div_pos hs2 h3R) (cbbRadialFactor_pos h3R)
  have hdisj : Set.PairwiseDisjoint (S : Set X) (fun x ↦ ball x (s / 2)) := by
    intro x hx y hy hxy; rw [Function.onFun, Set.disjoint_left]; intro z hzx hzy
    rw [mem_ball] at hzx hzy
    have hsep := hS_sep x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
    have htri := dist_triangle x z y; rw [dist_comm x z] at htri; linarith
  have hunion_sub : (⋃ x ∈ S, ball x (s / 2)) ⊆ ball p (2 * R) :=
    iUnion₂_subset fun x hx z hz ↦ by
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z x p, mem_closedBall.mp (hS_sub (Finset.mem_coe.mp hx))]
  have hsum_le : ∑ x ∈ S, μH[(n : ℝ)] (ball x (s / 2)) ≤ μH[(n : ℝ)] (ball p (2 * R)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    exact measure_mono hunion_sub
  have hterm : ∀ x ∈ S,
      ENNReal.ofReal (c ^ n) * μH[(n : ℝ)] (ball p (2 * R)) ≤ μH[(n : ℝ)] (ball x (s / 2)) := by
    intro x hx
    have hsub : ball p (2 * R) ⊆ ball x (3 * R) := fun z hz ↦ by
      rw [mem_ball] at hz ⊢
      have hxp : dist p x ≤ R := by rw [dist_comm]; exact mem_closedBall.mp (hS_sub hx)
      linarith [dist_triangle z p x]
    exact (mul_le_mul_right (measure_mono hsub) _).trans
      (hausdorffMeasure_ball_le_of_isCBB hk h n x hs2 (by linarith))
  have htot : ((S.card : ℝ≥0∞) * ENNReal.ofReal (c ^ n)) * μH[(n : ℝ)] (ball p (2 * R)) ≤
      1 * μH[(n : ℝ)] (ball p (2 * R)) := by
    calc ((S.card : ℝ≥0∞) * ENNReal.ofReal (c ^ n)) * μH[(n : ℝ)] (ball p (2 * R))
        = ∑ _x ∈ S, (ENNReal.ofReal (c ^ n) * μH[(n : ℝ)] (ball p (2 * R))) := by
          rw [mul_assoc]; simp
      _ ≤ ∑ x ∈ S, μH[(n : ℝ)] (ball x (s / 2)) := Finset.sum_le_sum hterm
      _ ≤ 1 * μH[(n : ℝ)] (ball p (2 * R)) := by simpa using hsum_le
  have hcard_enn : (S.card : ℝ≥0∞) * ENNReal.ofReal (c ^ n) ≤ 1 :=
    (ENNReal.mul_le_mul_iff_left (hμ.hausdorffMeasure_ball_pos p (by linarith)).ne'
      (hμ.hausdorffMeasure_ball_lt_top p (by linarith)).ne).mp htot
  have hcard_real : (S.card : ℝ) * c ^ n ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp <| by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    exact hcard_enn
  have hinv : c⁻¹ = (6 * R / s) / cbbRadialFactor k (3 * R) := by
    dsimp [c]; field_simp [hs.ne', hR.ne', (cbbRadialFactor_pos (k := k) h3R).ne']; ring
  calc (S.card : ℝ) ≤ 1 / c ^ n := (le_div_iff₀ (pow_pos hc_pos n)).mpr hcard_real
    _ = (c⁻¹) ^ n := by rw [one_div, inv_pow]
    _ = ((6 * R / s) / cbbRadialFactor k (3 * R)) ^ n := by rw [hinv]

/-- `ℕ`-valued uniform separated-set packing bound on closed balls in $\mathrm{CBB}(k)$ ($k \le 0$).
-/
theorem card_le_of_subset_closedBall_of_isCBB [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0)
    (h : IsCBB k X) {n : ℕ} (hμ : HasPosFiniteBallHausdorffMeasure n X) (p : X) {R s : ℝ}
    (hs : 0 < s) (hsR : s ≤ 2 * R) {S : Finset X} (hS_sub : (S : Set X) ⊆ closedBall p R)
    (hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → s ≤ dist x y) :
    S.card ≤ ⌊((6 * R / s) / cbbRadialFactor k (3 * R)) ^ n⌋₊ :=
  Nat.le_floor (card_cast_le_of_subset_closedBall_of_isCBB hk h hμ p hs hsR hS_sub hS_sep)

/-- `ℕ`-valued uniform separated-set packing bound on open balls in $\mathrm{CBB}(k)$ ($k \le 0$).
-/
theorem card_le_of_subset_ball_of_isCBB [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0)
    (h : IsCBB k X) {n : ℕ} (hμ : HasPosFiniteBallHausdorffMeasure n X) (p : X) {R s : ℝ}
    (hs : 0 < s) (hsR : s ≤ 2 * R) {S : Finset X} (hS_sub : (S : Set X) ⊆ ball p R)
    (hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → s ≤ dist x y) :
    S.card ≤ ⌊((6 * R / s) / cbbRadialFactor k (3 * R)) ^ n⌋₊ :=
  card_le_of_subset_closedBall_of_isCBB hk h hμ p hs hsR
    (hS_sub.trans ball_subset_closedBall) hS_sep

/-- Maximal separated-net covering: if every finite `s`-separated subset of `A` has cardinality at
most `M`, then `A` is covered by at most `M` open `s`-balls centered in `A`. -/
private lemma exists_finset_ball_cover_of_sep_card_le {M : ℕ} {s : ℝ} (hs : 0 < s) {A : Set X}
    (hM : ∀ S : Finset X, (S : Set X) ⊆ A →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → s ≤ dist x y) → S.card ≤ M) :
    ∃ S : Finset X, (S : Set X) ⊆ A ∧ S.card ≤ M ∧ A ⊆ ⋃ y ∈ S, ball y s := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ S : Finset X, (S : Set X) ⊆ A ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → s ≤ dist x y) ∧ S.card = m
  let K : Finset ℕ := (Finset.range (M + 1)).filter P
  have hK_ne : K.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos M), ⟨∅, by simp, by simp, rfl⟩⟩⟩
  set m₀ := K.max' hK_ne
  have hm₀_mem := Finset.max'_mem K hK_ne
  obtain ⟨S, hS_sub, hS_sep, hS_card⟩ := (Finset.mem_filter.mp hm₀_mem).2
  have hm₀_le : m₀ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm₀_mem).1)
  refine ⟨S, hS_sub, hS_card.le.trans hm₀_le, fun z hz ↦ ?_⟩
  by_contra hnot
  have hfar : ∀ y ∈ S, s ≤ dist z y := fun y hy ↦ by
    by_contra hlt; exact hnot (mem_iUnion₂.mpr ⟨y, hy, mem_ball.mpr (not_le.mp hlt)⟩)
  have hz_notMem : z ∉ S := fun hzS ↦ by linarith [hfar z hzS, dist_self z]
  let S' : Finset X := insert z S
  have hS'_sub : (S' : Set X) ⊆ A := by rw [Finset.coe_insert]; exact Set.insert_subset hz hS_sub
  have hS'_sep : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → s ≤ dist x y := by
    intro x hx y hy hxy; simp only [S', Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · exact hfar y hy
    · rw [dist_comm]; exact hfar x hx
    · exact hS_sep x hx y hy hxy
  have hS'_card : S'.card = m₀ + 1 := by rw [Finset.card_insert_of_notMem hz_notMem, hS_card]
  have hm1_mem : m₀ + 1 ∈ K := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hS'_card ▸ hM S' hS'_sub hS'_sep)),
      ⟨S', hS'_sub, hS'_sep, hS'_card⟩⟩
  have := Finset.le_max' K (m₀ + 1) hm1_mem; omega

/-- **Uniform global metric doubling for $\mathrm{CBB}(0)$**: every $\mathrm{CBB}(0)$ geodesic
space with positive finite $n$-dimensional Hausdorff measure on open balls is metric doubling with
explicit constant $12^n$ (independent of the space). -/
theorem isDoublingWith_of_isCBB_zero_of_hasPosFiniteBallHausdorffMeasure
    [TauCeti.IsGeodesicSpace X] (h : IsCBB 0 X) {n : ℕ}
    (hμ : HasPosFiniteBallHausdorffMeasure n X) :
    IsDoublingWith (12 ^ n) X := by
  rw [isDoublingWith_iff]; intro x r hr
  have hM : ∀ S : Finset X, (S : Set X) ⊆ closedBall x r →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → r / 2 ≤ dist u v) → S.card ≤ 12 ^ n := fun S hS_sub hS_sep ↦ by
    have hpack := card_le_of_subset_closedBall_of_isCBB le_rfl h hμ x (half_pos hr) (by linarith)
      hS_sub hS_sep
    have hval : ((6 * r / (r / 2)) / cbbRadialFactor 0 (3 * r)) ^ n = ((12 ^ n : ℕ) : ℝ) := by
      rw [cbbRadialFactor_zero, div_one, show 6 * r / (r / 2) = 12 by field_simp [hr.ne']; ring]
      norm_cast
    rwa [hval, Nat.floor_natCast] at hpack
  obtain ⟨S, -, hS_card, hS_cov⟩ := exists_finset_ball_cover_of_sep_card_le (half_pos hr) hM
  exact ⟨S, hS_card, hS_cov.trans (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall)⟩

/-- Qualitative global metric doubling for $\mathrm{CBB}(0)$ geodesic spaces with positive finite
$n$-dimensional Hausdorff measure on open balls. -/
theorem isDoubling_of_isCBB_zero_of_hasPosFiniteBallHausdorffMeasure
    [TauCeti.IsGeodesicSpace X] (h : IsCBB 0 X) {n : ℕ}
    (hμ : HasPosFiniteBallHausdorffMeasure n X) :
    IsDoubling X :=
  (isDoublingWith_of_isCBB_zero_of_hasPosFiniteBallHausdorffMeasure h hμ).isDoubling

/-- Explicit uniform metric doubling constant on an open ball $B(p, R)$ in a $\mathrm{CBB}(k)$
geodesic space ($k \le 0$) with positive finite $n$-dimensional Hausdorff measure on open balls. -/
noncomputable def cbbBallDoublingConst (n : ℕ) (k R : ℝ) : ℕ :=
  ⌊(12 / cbbRadialFactor k (12 * R)) ^ n⌋₊

lemma cbbBallDoublingConst_def (n : ℕ) (k R : ℝ) :
    cbbBallDoublingConst n k R = ⌊(12 / cbbRadialFactor k (12 * R)) ^ n⌋₊ := by
  rfl

/-- **Uniform ball metric doubling for $\mathrm{CBB}(k)$ ($k \le 0$)**: for any `R > 0` and
`p : X`, the open ball `ball p R` is metric doubling with explicit constant
`cbbBallDoublingConst n k R` depending only on `(n, k, R)`. -/
theorem isDoublingWith_ball_of_isCBB_of_hasPosFiniteBallHausdorffMeasure
    [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0) (h : IsCBB k X) {n : ℕ}
    (hμ : HasPosFiniteBallHausdorffMeasure n X) (p : X) {R : ℝ} (hR : 0 < R) :
    IsDoublingWith (cbbBallDoublingConst n k R) (ball p R) := by
  classical
  rw [isDoublingWith_iff]; intro x r hr
  have hfac12_pos := cbbRadialFactor_pos (k := k) (show 0 < 12 * R by positivity)
  have h1_le_base : (1 : ℝ) ≤ 12 / cbbRadialFactor k (12 * R) :=
    (one_le_div hfac12_pos).mpr
      (by linarith [cbbRadialFactor_le_one (k := k) (show 0 < 12 * R by positivity)])
  by_cases hr4 : 4 * R ≤ r
  · refine ⟨{x}, by
      rw [Finset.card_singleton, cbbBallDoublingConst_def]
      exact Nat.le_floor (by simpa using one_le_pow₀ h1_le_base (n := n)), fun z _ ↦ ?_⟩
    refine mem_iUnion₂.mpr ⟨x, Finset.mem_singleton_self x, ?_⟩
    rw [mem_closedBall, Subtype.dist_eq]
    have htri := dist_triangle z.1 p x.1; rw [dist_comm p x.1] at htri
    linarith [mem_ball.mp z.2, mem_ball.mp x.2]
  · push Not at hr4
    have hM : ∀ S : Finset X, (S : Set X) ⊆ ball p R ∩ closedBall x.1 r →
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → r / 2 ≤ dist u v) →
        S.card ≤ cbbBallDoublingConst n k R := fun S hS_sub hS_sep ↦ by
      have hpack := card_cast_le_of_subset_closedBall_of_isCBB hk h hμ x.1 (half_pos hr)
        (by linarith) (hS_sub.trans inter_subset_right) hS_sep
      have h3r_pos := cbbRadialFactor_pos (k := k) (show 0 < 3 * r by positivity)
      have hratio : (6 * r / (r / 2)) / cbbRadialFactor k (3 * r) ≤
          12 / cbbRadialFactor k (12 * R) := by
        rw [show 6 * r / (r / 2) = 12 by field_simp [hr.ne']; ring]
        exact div_le_div_of_nonneg_left (by norm_num) hfac12_pos
          (cbbRadialFactor_anti_R (by positivity) (by linarith))
      rw [cbbBallDoublingConst_def]
      exact Nat.le_floor (hpack.trans
        (pow_le_pow_left₀ (div_nonneg (by positivity) h3r_pos.le) hratio n))
    obtain ⟨S, hS_sub, hS_card, hS_cov⟩ :=
      exists_finset_ball_cover_of_sep_card_le (half_pos hr) hM
    let f : {y // y ∈ S} ↪ ball p R :=
      ⟨fun y ↦ ⟨y.1, (hS_sub (Finset.mem_coe.mpr y.2)).1⟩,
        fun _ _ heq ↦ Subtype.ext (congrArg (fun z : ball p R ↦ z.1) heq)⟩
    refine ⟨S.attach.map f, by simpa using hS_card, fun z hz ↦ ?_⟩
    have hz_ball : z.1 ∈ closedBall x.1 r := by
      simpa only [mem_closedBall, Subtype.dist_eq] using hz
    obtain ⟨y, hyS, hzy⟩ := mem_iUnion₂.mp (hS_cov ⟨z.2, hz_ball⟩)
    refine mem_iUnion₂.mpr ⟨f ⟨y, hyS⟩, Finset.mem_map.mpr ⟨⟨y, hyS⟩, Finset.mem_attach _ _, rfl⟩,
      ball_subset_closedBall ?_⟩
    rw [mem_ball, Subtype.dist_eq]; exact mem_ball.mp hzy

/-- Qualitative ball metric doubling for $\mathrm{CBB}(k)$ geodesic spaces ($k \le 0$) with
positive finite $n$-dimensional Hausdorff measure on open balls. -/
theorem isDoubling_ball_of_isCBB_of_hasPosFiniteBallHausdorffMeasure
    [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0) (h : IsCBB k X) {n : ℕ}
    (hμ : HasPosFiniteBallHausdorffMeasure n X) (p : X) {R : ℝ} (hR : 0 < R) :
    IsDoubling (ball p R) :=
  (isDoublingWith_ball_of_isCBB_of_hasPosFiniteBallHausdorffMeasure hk h hμ p hR).isDoubling

end PackingAndDoubling

/-! ### 5. Uniform Angular Total Boundedness (`ATB(ε)`) -/

section UniformATB

variable {X : Type*} [MetricSpace X]

private lemma dist_ge_two_mul_sin_half_of_equal_dist {p z₁ z₂ : X} {t θ : ℝ} (ht : 0 < t)
    (hz₁ : dist p z₁ = t) (hz₂ : dist p z₂ = t) (hθ0 : 0 ≤ θ) (hθ : θ ≤ comparisonAngle p z₁ z₂) :
    2 * t * Real.sin (θ / 2) ≤ dist z₁ z₂ := by
  have hsq := dist_sq_eq_of_comparisonAngle p z₁ z₂; rw [hz₁, hz₂] at hsq
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (comparisonAngle_le_pi p z₁ z₂) hθ
  have hhalf : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h1
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [hθ.trans (comparisonAngle_le_pi p z₁ z₂), Real.pi_pos])
  have hsq_le : (2 * t * Real.sin (θ / 2)) ^ 2 ≤ dist z₁ z₂ ^ 2 := by
    have h1 : 2 * t ^ 2 * (1 - Real.cos θ) ≤ dist z₁ z₂ ^ 2 := by nlinarith [sq_nonneg t]
    rw [hhalf] at h1
    linarith [show (2 * t * Real.sin (θ / 2)) ^ 2 = 2 * t ^ 2 * (2 * Real.sin (θ / 2) ^ 2) by ring]
  exact (sq_le_sq₀ (by positivity) dist_nonneg).mp hsq_le

/-- Common radial-projection packing bound for `ATB` proofs: projecting `L` points in `X \ {p}` to
their minimum distance `t > 0` yields an `s`-separated `Finset` in `closedBall p t` of size `L`. -/
private lemma atb_card_le_of_sin_lower_bound [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0)
    (h : IsCBB k X) {n L : ℕ} (hμ : HasPosFiniteBallHausdorffMeasure n X) (hL : 0 < L) (p : X)
    {y : Fin L → X} (hy : ∀ i, y i ≠ p) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ (t : ℝ), 0 < t → (∀ i, t ≤ dist p (y i)) →
      ∀ i j : Fin L, i ≠ j →
        δ ≤ Real.sin (comparisonAngle p
          (chooseGeodesic p (y i) (t / dist p (y i)))
          (chooseGeodesic p (y j) (t / dist p (y j))) / 2)) :
    ∃ t : ℝ, 0 < t ∧ (∀ i : Fin L, t ≤ dist p (y i)) ∧
      (L : ℝ) ≤ ((3 / δ) / cbbRadialFactor k (3 * t)) ^ n := by
  classical
  have huniv_ne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  set t := Finset.univ.inf' huniv_ne (fun i : Fin L ↦ dist p (y i))
  have ht_pos : 0 < t := (Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ dist_pos.mpr (hy i).symm
  have ht_le : ∀ i : Fin L, t ≤ dist p (y i) := fun i ↦
    Finset.inf'_le (fun j : Fin L ↦ dist p (y j)) (Finset.mem_univ i)
  let z : Fin L → X := fun i ↦ chooseGeodesic p (y i) (t / dist p (y i))
  have hz_dist : ∀ i : Fin L, dist p (z i) = t := fun i ↦ by
    have hI : t / dist p (y i) ∈ Icc (0 : ℝ) 1 := ⟨(div_pos ht_pos (dist_pos.mpr (hy i).symm)).le,
      (div_le_one (dist_pos.mpr (hy i).symm)).mpr (ht_le i)⟩
    have h1 := (chooseGeodesic_spec p (y i)).dist_source_apply hI
    rwa [div_mul_cancel₀ t (dist_pos.mpr (hy i).symm).ne'] at h1
  set s := 2 * t * δ; have hs_pos : 0 < s := by positivity
  have hz_sep : ∀ i j : Fin L, i ≠ j → s ≤ dist (z i) (z j) := fun i j hij ↦
    (mul_le_mul_of_nonneg_left (hsep t ht_pos ht_le i j hij) (by positivity)).trans
      (dist_ge_two_mul_sin_half_of_equal_dist ht_pos (hz_dist i) (hz_dist j)
        (comparisonAngle_nonneg p (z i) (z j)) le_rfl)
  have hz_inj : Function.Injective z := fun i j heq ↦ by
    by_contra hij; have h1 := hz_sep i j hij; rw [heq, dist_self] at h1; linarith
  let S : Finset X := Finset.univ.image z
  have hS_card : S.card = L := by
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_fin]
  have hS_sub : (S : Set X) ⊆ closedBall p t := fun _ hx ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rw [mem_closedBall, dist_comm, hz_dist i]
  have hS_sep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → s ≤ dist u v := fun u hu v hv huv ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    exact hz_sep i j fun hij ↦ huv (congrArg z hij)
  have hpack := card_cast_le_of_subset_closedBall_of_isCBB hk h hμ p hs_pos (by nlinarith)
    hS_sub hS_sep
  rw [hS_card, show 6 * t / s = 3 / δ by dsimp [s]; field_simp [ht_pos.ne', hδ0.ne']; ring] at hpack
  exact ⟨t, ht_pos, ht_le, hpack⟩

/-- Explicit uniform `ATB(ε)` cardinality constant for $\mathrm{CBB}(0)$ geodesic spaces with
positive finite $n$-dimensional Hausdorff measure on open balls. -/
noncomputable def cbbZeroAtbConst (n : ℕ) (ε : ℝ) : ℕ :=
  ⌊(3 / Real.sin (min ε Real.pi / 2)) ^ n⌋₊ + 1

lemma cbbZeroAtbConst_def (n : ℕ) (ε : ℝ) :
    cbbZeroAtbConst n ε = ⌊(3 / Real.sin (min ε Real.pi / 2)) ^ n⌋₊ + 1 := by rfl

/-- **Uniform global `ATB(ε)` in $\mathrm{CBB}(0)$**: every $\mathrm{CBB}(0)$ geodesic space with
positive finite $n$-dimensional Hausdorff measure on open balls satisfies
`Metric.IsATBWith ε (cbbZeroAtbConst n ε) X` for every `ε > 0`. -/
theorem isATBWith_of_isCBB_zero_of_hasPosFiniteBallHausdorffMeasure
    [TauCeti.IsGeodesicSpace X] (h : IsCBB 0 X) {n : ℕ}
    (hμ : HasPosFiniteBallHausdorffMeasure n X) {ε : ℝ} (hε : 0 < ε) :
    IsATBWith ε (cbbZeroAtbConst n ε) X := by
  set ε' := min ε Real.pi; have hε'0 : 0 < ε' := lt_min hε Real.pi_pos
  have hsin_pos : 0 < Real.sin (ε' / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hε'0) (by linarith [min_le_right ε Real.pi, Real.pi_pos])
  suffices h' : IsATBWith ε' (cbbZeroAtbConst n ε) X from h'.mono (min_le_left ε Real.pi) le_rfl
  rw [isATBWith_iff]; intro p y hy; by_contra hcontra; push Not at hcontra
  obtain ⟨t, -, -, hpack⟩ := atb_card_le_of_sin_lower_bound le_rfl h hμ
    (by rw [cbbZeroAtbConst_def]; exact Nat.succ_pos _) p hy hsin_pos (Real.sin_le_one _)
    (fun t ht_pos ht_le i j hij ↦ by
      have hγ := chooseGeodesic_spec p (y i); have hσ := chooseGeodesic_spec p (y j)
      have hIi : t / dist p (y i) ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht_pos (dist_pos.mpr (hy i).symm),
        (div_le_one (dist_pos.mpr (hy i).symm)).mpr (ht_le i)⟩
      have hIj : t / dist p (y j) ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht_pos (dist_pos.mpr (hy j).symm),
        (div_le_one (dist_pos.mpr (hy j).symm)).mpr (ht_le j)⟩
      have hang := h.comparisonAngleK_anti le_rfl (hy i) (hy j) hγ hσ hIi ⟨zero_lt_one, le_rfl⟩
        hIj ⟨zero_lt_one, le_rfl⟩ hIi.2 hIj.2
      rw [comparisonAngleK_zero, comparisonAngleK_zero, hγ.target, hσ.target] at hang
      have hhi : comparisonAngle p (chooseGeodesic p (y i) (t / dist p (y i)))
          (chooseGeodesic p (y j) (t / dist p (y j))) / 2 ≤ Real.pi / 2 := by
        linarith [comparisonAngle_le_pi p (chooseGeodesic p (y i) (t / dist p (y i)))
          (chooseGeodesic p (y j) (t / dist p (y j)))]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hε'0, Real.pi_pos]) hhi
        (by linarith [hcontra i j hij]))
  rw [cbbRadialFactor_zero, div_one] at hpack
  have hfloor := Nat.le_floor hpack; rw [cbbZeroAtbConst_def] at hfloor; dsimp only [ε'] at hfloor
  omega

/-- Qualitative global `ATB(ε)` in $\mathrm{CBB}(0)$ geodesic spaces with positive finite
$n$-dimensional Hausdorff measure on open balls. -/
theorem isATB_of_isCBB_zero_of_hasPosFiniteBallHausdorffMeasure
    [TauCeti.IsGeodesicSpace X] (h : IsCBB 0 X) {n : ℕ}
    (hμ : HasPosFiniteBallHausdorffMeasure n X) {ε : ℝ} (hε : 0 < ε) :
    IsATB ε X :=
  (isATBWith_of_isCBB_zero_of_hasPosFiniteBallHausdorffMeasure h hμ hε).isATB

/-- Explicit uniform `ATB(ε)` cardinality constant at scale $r = 1 / \sqrt{-k}$ for
$\mathrm{CBB}(k)$ ($k < 0$) geodesic spaces with positive finite $n$-dimensional Hausdorff
measure on open balls. -/
noncomputable def cbbNegAtbConst (n : ℕ) (ε : ℝ) : ℕ :=
  ⌊(Real.sinh 1 * Real.sinh 3 ^ 2 / (3 * Real.sin (min ε Real.pi / 2))) ^ n⌋₊ + 1

lemma cbbNegAtbConst_def (n : ℕ) (ε : ℝ) :
    cbbNegAtbConst n ε =
      ⌊(Real.sinh 1 * Real.sinh 3 ^ 2 / (3 * Real.sin (min ε Real.pi / 2))) ^ n⌋₊ + 1 := by rfl

/-- **Uniform pointwise `ATB(ε)` in $\mathrm{CBB}(k)$ ($k < 0$)**: in a $\mathrm{CBB}(k)$
geodesic space with positive finite $n$-dimensional Hausdorff measure on open balls, every point
`p : X` satisfies `Metric.IsATBAtWith ε (cbbNegAtbConst n ε) (1 / Real.sqrt (-k)) p` for every
`ε > 0`. -/
theorem isATBAtWith_of_isCBB_of_neg_of_hasPosFiniteBallHausdorffMeasure
    [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k < 0) (h : IsCBB k X) {n : ℕ}
    (hμ : HasPosFiniteBallHausdorffMeasure n X) {ε : ℝ} (hε : 0 < ε) (p : X) :
    IsATBAtWith ε (cbbNegAtbConst n ε) (1 / Real.sqrt (-k)) p := by
  set ε' := min ε Real.pi; have hε'0 : 0 < ε' := lt_min hε Real.pi_pos
  have hsin_pos : 0 < Real.sin (ε' / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hε'0) (by linarith [min_le_right ε Real.pi, Real.pi_pos])
  have hκ : 0 < Real.sqrt (-k) := Real.sqrt_pos.mpr (neg_pos.mpr hk)
  set r := 1 / Real.sqrt (-k); have hr : 0 < r := one_div_pos.mpr hκ
  have hκr : Real.sqrt (-k) * r = 1 := mul_one_div_cancel hκ.ne'
  have hsh1_gt : 1 < Real.sinh 1 := by
    have h1 : Real.sinh 0 - 0 < Real.sinh 1 - 1 := Real.sinh_sub_id_strictMono zero_lt_one
    rw [Real.sinh_zero, sub_zero] at h1; linarith
  have hsh1_pos : 0 < Real.sinh 1 := zero_lt_one.trans hsh1_gt
  have hsh3_pos : 0 < Real.sinh 3 := Real.sinh_pos_iff.mpr (by norm_num)
  suffices h' : IsATBAtWith ε' (cbbNegAtbConst n ε) r p from
    h'.mono (min_le_left ε Real.pi) le_rfl le_rfl
  rw [isATBAtWith_iff]; intro y hy; by_contra hcontra; push Not at hcontra
  have hL_pos : 0 < cbbNegAtbConst n ε := by rw [cbbNegAtbConst_def]; exact Nat.succ_pos _
  obtain ⟨t, ht_pos, ht_le, hpack⟩ := atb_card_le_of_sin_lower_bound hk.le h hμ hL_pos p
    (fun i ↦ (hy i).2) (div_pos hsin_pos hsh1_pos)
    ((div_le_one hsh1_pos).mpr ((Real.sin_le_one _).trans hsh1_gt.le))
    (fun t ht_pos ht_le i j hij ↦ by
      have hγ := chooseGeodesic_spec p (y i); have hσ := chooseGeodesic_spec p (y j)
      let zi := chooseGeodesic p (y i) (t / dist p (y i))
      let zj := chooseGeodesic p (y j) (t / dist p (y j))
      have hIi : t / dist p (y i) ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht_pos (dist_pos.mpr (hy i).2.symm),
        (div_le_one (dist_pos.mpr (hy i).2.symm)).mpr (ht_le i)⟩
      have hIj : t / dist p (y j) ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht_pos (dist_pos.mpr (hy j).2.symm),
        (div_le_one (dist_pos.mpr (hy j).2.symm)).mpr (ht_le j)⟩
      have hsin_cmp := sin_comparisonAngle_div_two_le_of_neg hk hr
        (show dist p (y i) ≤ r by rw [dist_comm]; exact (hy i).1.le)
        (show dist p (y j) ≤ r by rw [dist_comm]; exact (hy j).1.le)
      rw [hκr, div_one] at hsin_cmp
      have hsin_eps : Real.sin (ε' / 2) ≤ Real.sin (comparisonAngle p (y i) (y j) / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hε'0, Real.pi_pos])
          (by linarith [comparisonAngle_le_pi p (y i) (y j)]) (by linarith [hcontra i j hij])
      have hang_k : comparisonAngleK k p (y i) (y j) ≤ comparisonAngleK k p zi zj := by
        simpa [zi, zj, hγ.target, hσ.target] using h.comparisonAngleK_anti hk.le
          (hy i).2 (hy j).2 hγ hσ hIi ⟨zero_lt_one, le_rfl⟩ hIj ⟨zero_lt_one, le_rfl⟩ hIi.2 hIj.2
      have hang_euc := comparisonAngleK_le_comparisonAngle_of_nonpos hk.le p zi zj
      have hsin_z : Real.sin (comparisonAngleK k p (y i) (y j) / 2) ≤
          Real.sin (comparisonAngle p zi zj / 2) := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [comparisonAngleK_nonneg k p (y i) (y j), Real.pi_pos])
        (by linarith [comparisonAngle_le_pi p zi zj]) (by linarith)
      exact ((div_le_iff₀ hsh1_pos).mpr (by linarith)).trans hsin_z)
  have ht_lt_r : t < r :=
    (ht_le ⟨0, hL_pos⟩).trans_lt (by rw [dist_comm]; exact (hy ⟨0, hL_pos⟩).1)
  have hfac_3r : cbbRadialFactor k (3 * r) = (3 / Real.sinh 3) ^ 2 := by
    rw [cbbRadialFactor_of_neg hk,
      show Real.sqrt (-k) * (3 * r) = 3 by rw [← mul_assoc, mul_comm _ 3, mul_assoc, hκr, mul_one]]
  have hfac_anti : (3 / Real.sinh 3) ^ 2 ≤ cbbRadialFactor k (3 * t) :=
    hfac_3r ▸ cbbRadialFactor_anti_R (by positivity) (by linarith)
  have hbase_le : (3 / (Real.sin (ε' / 2) / Real.sinh 1)) / cbbRadialFactor k (3 * t) ≤
      Real.sinh 1 * Real.sinh 3 ^ 2 / (3 * Real.sin (ε' / 2)) := by
    have h1 := div_le_div_of_nonneg_left (show 0 ≤ 3 / (Real.sin (ε' / 2) / Real.sinh 1) by
      positivity) (sq_pos_of_pos (div_pos (by norm_num) hsh3_pos)) hfac_anti
    have h2 : (3 / (Real.sin (ε' / 2) / Real.sinh 1)) / (3 / Real.sinh 3) ^ 2 =
        Real.sinh 1 * Real.sinh 3 ^ 2 / (3 * Real.sin (ε' / 2)) := by
      field_simp [hsin_pos.ne', hsh1_pos.ne', hsh3_pos.ne']
    linarith
  have hpow := pow_le_pow_left₀
    (div_nonneg (by positivity) (cbbRadialFactor_pos (k := k) (show 0 < 3 * t by positivity)).le)
    hbase_le n
  have hfloor := Nat.le_floor (hpack.trans hpow)
  rw [cbbNegAtbConst_def] at hfloor; dsimp only [ε'] at hfloor; omega

/-- Unified uniform pointwise `ATB(ε)` in any $\mathrm{CBB}(k)$ geodesic space ($k \le 0$) with
positive finite $n$-dimensional Hausdorff measure on open balls. -/
theorem exists_isATBAtWith_of_isCBB_of_hasPosFiniteBallHausdorffMeasure
    [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0) (h : IsCBB k X) {n : ℕ}
    (hμ : HasPosFiniteBallHausdorffMeasure n X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (r : ℝ), 0 < r ∧ ∀ p : X, IsATBAtWith ε L r p := by
  rcases hk.eq_or_lt with rfl | hk_neg
  · exact ⟨cbbZeroAtbConst n ε, 1, zero_lt_one, fun p ↦
      (isATBWith_of_isCBB_zero_of_hasPosFiniteBallHausdorffMeasure h hμ hε).isATBAtWith 1 p⟩
  · exact ⟨cbbNegAtbConst n ε, 1 / Real.sqrt (-k),
      one_div_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hk_neg)),
      isATBAtWith_of_isCBB_of_neg_of_hasPosFiniteBallHausdorffMeasure hk_neg h hμ hε⟩

/-- Every $\mathrm{CBB}(k)$ geodesic space ($k \le 0$) with positive finite $n$-dimensional
Hausdorff measure on open balls is locally `ATB(ε)` for every `ε > 0`. -/
theorem isLocallyATB_of_isCBB_of_hasPosFiniteBallHausdorffMeasure
    [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0) (h : IsCBB k X) {n : ℕ}
    (hμ : HasPosFiniteBallHausdorffMeasure n X) {ε : ℝ} (hε : 0 < ε) :
    IsLocallyATB ε X := by
  rw [isLocallyATB_iff]
  obtain ⟨L, r, hr, hATB⟩ :=
    exists_isATBAtWith_of_isCBB_of_hasPosFiniteBallHausdorffMeasure hk h hμ hε
  exact fun _ ↦ ⟨L, r, hr, fun p _ ↦ hATB p⟩

end UniformATB

/-! ### 6. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `ℝ` has positive finite $1$-dimensional Hausdorff measure on all open balls.
-/
theorem hasPosFiniteBallHausdorffMeasure_real : HasPosFiniteBallHausdorffMeasure 1 ℝ := by
  rw [hasPosFiniteBallHausdorffMeasure_iff]; intro x r hr
  rw [Nat.cast_one, MeasureTheory.hausdorffMeasure_real, Real.ball_eq_Ioo, Real.volume_Ioo]
  exact ⟨ENNReal.ofReal_pos.mpr (by linarith), ENNReal.ofReal_lt_top⟩

/-- Positive witness: `EuclideanSpace ℝ (Fin n)` has positive finite $n$-dimensional Hausdorff
measure on all open balls for every $n \in \mathbb{N}$. -/
theorem hasPosFiniteBallHausdorffMeasure_euclideanSpace (n : ℕ) :
    HasPosFiniteBallHausdorffMeasure n (EuclideanSpace ℝ (Fin n)) := by
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel (EuclideanSpace ℝ (Fin n))
  have _ : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
  rw [hasPosFiniteBallHausdorffMeasure_iff]; intro x r hr
  have hpos : 0 < μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)] (ball x r) :=
    isOpen_ball.measure_pos _ ⟨x, mem_ball_self hr⟩
  have hlt : μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)] (ball x r) < ⊤ :=
    measure_ball_lt_top
  rw [finrank_euclideanSpace_fin] at hpos hlt; exact ⟨hpos, hlt⟩

/-- Negative witness: `ℝ` does not have positive finite $n$-dimensional Hausdorff measure on open
balls for any $n \ne 1$. -/
theorem not_hasPosFiniteBallHausdorffMeasure_real_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    ¬ HasPosFiniteBallHausdorffMeasure n ℝ := by
  intro h; have hdim := h.dimH_univ_eq; rw [Real.dimH_univ] at hdim
  have h1 : (1 : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) := by simp
  rw [h1, Nat.cast_inj] at hdim; exact hn hdim.symm

end Witnesses

end Metric

end
