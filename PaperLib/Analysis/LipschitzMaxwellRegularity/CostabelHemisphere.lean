/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelReverseHolder
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Six Coordinate Hemisphere Charts and Surface/Harmonic Measure Pullback

This file equips every `SmoothStarDomain` with six bi-Lipschitz coordinate hemisphere charts
`D.hemiBdryMap idx : EuclideanSpace ℝ (Fin 2) → Euclid3`, establishes exact change-of-variables
formulas for `(volume : Measure Euclid3).toSphere`, `D.surfaceMeasure`, and `D.harmonicMeasure`,
and provides local chart containment and finite Euclidean 2D ball grid covers.
-/

namespace MeasureTheory

public section

open Metric Set Real Filter
open scoped Topology ENNReal NNReal InnerProductSpace
open InnerProductSpace

/-! ## Section 1: Six Coordinate Hemisphere Charts and Sphere Measure Pullback -/

/-- Coordinate-2 sign flip isometry on `Euclid3`. -/
def hemiFlipZ (s : Bool) : Euclid3 ≃ₗᵢ[ℝ] Euclid3 :=
  { toFun := fun v ↦ WithLp.toLp 2 ![v.ofLp 0, v.ofLp 1, (if s then (1 : ℝ) else -1) * v.ofLp 2]
    invFun := fun v ↦ WithLp.toLp 2 ![v.ofLp 0, v.ofLp 1, (if s then (1 : ℝ) else -1) * v.ofLp 2]
    map_add' := fun v w ↦ by
      ext i; fin_cases i <;> simp [mul_add]
    map_smul' := fun c v ↦ by
      ext i; fin_cases i <;> simp [mul_left_comm]
    left_inv := fun v ↦ by
      ext i; fin_cases i <;> cases s <;> simp
    right_inv := fun v ↦ by
      ext i; fin_cases i <;> cases s <;> simp
    norm_map' := fun v ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      cases s <;> simp }

@[simp]
lemma hemiFlipZ_apply (s : Bool) (v : Euclid3) :
    hemiFlipZ s v = WithLp.toLp 2 ![v.ofLp 0, v.ofLp 1, (if s then (1 : ℝ) else -1) * v.ofLp 2] :=
  by rfl

/-- The six orthogonal coordinate symmetries of `Euclid3` mapping the north pole `(0, 0, 1)` to
each of the six signed coordinate axes `±e_i`. -/
noncomputable def hemiSymm (idx : Fin 3 × Bool) : Euclid3 ≃ₗᵢ[ℝ] Euclid3 :=
  (hemiFlipZ idx.2).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap idx.1 2))

lemma hemiSymm_def (idx : Fin 3 × Bool) :
    hemiSymm idx =
      (hemiFlipZ idx.2).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap idx.1 2)) := by
  rfl

/-- North-hemisphere graph map `u ↦ (u₀, u₁, √(1 - ‖u‖²))` from `ℝ²` into `ℝ³`. -/
noncomputable def northChartVec (u : EuclideanSpace ℝ (Fin 2)) : Euclid3 :=
  WithLp.toLp 2 ![u.ofLp 0, u.ofLp 1, Real.sqrt (1 - ‖u‖ ^ 2)]

lemma northChartVec_def (u : EuclideanSpace ℝ (Fin 2)) :
    northChartVec u = WithLp.toLp 2 ![u.ofLp 0, u.ofLp 1, Real.sqrt (1 - ‖u‖ ^ 2)] := by rfl

/-- The six coordinate hemisphere charts `u ↦ hemiSymm idx (northChartVec u)` into `Euclid3`. -/
noncomputable def hemiChart (idx : Fin 3 × Bool) (u : EuclideanSpace ℝ (Fin 2)) : Euclid3 :=
  hemiSymm idx (northChartVec u)

lemma hemiChart_def (idx : Fin 3 × Bool) (u : EuclideanSpace ℝ (Fin 2)) :
    hemiChart idx u = hemiSymm idx (northChartVec u) := by rfl

/-- Boundary chart map `u ↦ D.ρ (hemiChart idx u) • hemiChart idx u` onto `frontier D.openSet`. -/
noncomputable def SmoothStarDomain.hemiBdryMap (D : SmoothStarDomain) (idx : Fin 3 × Bool)
    (u : EuclideanSpace ℝ (Fin 2)) : Euclid3 :=
  D.ρ (hemiChart idx u) • hemiChart idx u

lemma SmoothStarDomain.hemiBdryMap_def (D : SmoothStarDomain) (idx : Fin 3 × Bool)
    (u : EuclideanSpace ℝ (Fin 2)) :
    D.hemiBdryMap idx u = D.ρ (hemiChart idx u) • hemiChart idx u := by rfl

lemma norm_northChartVec {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ 1) :
    ‖northChartVec u‖ = 1 := by
  have h1 : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp only [northChartVec_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Real.norm_eq_abs, sq_abs]
  have hsq : Real.sqrt (1 - ‖u‖ ^ 2) ^ 2 = 1 - ‖u‖ ^ 2 := Real.sq_sqrt h1
  have hu_sq : ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  change (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + Real.sqrt (1 - ‖u‖ ^ 2) ^ 2 = 1
  linarith

lemma norm_hemiChart (idx : Fin 3 × Bool) {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ 1) :
    ‖hemiChart idx u‖ = 1 := by
  rw [hemiChart_def, (hemiSymm idx).norm_map, norm_northChartVec hu]

lemma hemiChart_mem_sphere (idx : Fin 3 × Bool) {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ 1) :
    hemiChart idx u ∈ sphere (0 : Euclid3) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_hemiChart idx hu)

lemma SmoothStarDomain.hemiBdryMap_eq_bdryMap (D : SmoothStarDomain) (idx : Fin 3 × Bool)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ 1) :
    D.hemiBdryMap idx u = D.bdryMap ⟨hemiChart idx u, hemiChart_mem_sphere idx hu⟩ := by
  rw [D.hemiBdryMap_def, D.bdryMap_apply]

lemma hemiChart_dist_lower (idx : Fin 3 × Bool) (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖u - v‖ ≤ ‖hemiChart idx u - hemiChart idx v‖ := by
  rw [hemiChart_def, hemiChart_def, ← map_sub, (hemiSymm idx).norm_map]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, northChartVec_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (Real.sqrt (1 - ‖u‖ ^ 2) - Real.sqrt (1 - ‖v‖ ^ 2))]

lemma hemiChart_dist_upper (idx : Fin 3 × Bool) {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10))
    (hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) :
    ‖hemiChart idx u - hemiChart idx v‖ ≤ 4 * ‖u - v‖ := by
  rw [hemiChart_def, hemiChart_def, ← map_sub, (hemiSymm idx).norm_map]
  have hun : ‖u‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hu
  have hvn : ‖v‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hv
  have hsu : 1 / 3 ≤ Real.sqrt (1 - ‖u‖ ^ 2) := by
    rw [show (1 / 3 : ℝ) = Real.sqrt (1 / 9) by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg u])
  have hsv : 1 / 3 ≤ Real.sqrt (1 - ‖v‖ ^ 2) := by
    rw [show (1 / 3 : ℝ) = Real.sqrt (1 / 9) by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg v])
  have hsum_pos : 2 / 3 ≤ Real.sqrt (1 - ‖u‖ ^ 2) + Real.sqrt (1 - ‖v‖ ^ 2) := by linarith
  have hdiff : |Real.sqrt (1 - ‖u‖ ^ 2) - Real.sqrt (1 - ‖v‖ ^ 2)| ≤ 3 * ‖u - v‖ := by
    have hmul : (Real.sqrt (1 - ‖u‖ ^ 2) - Real.sqrt (1 - ‖v‖ ^ 2)) *
        (Real.sqrt (1 - ‖u‖ ^ 2) + Real.sqrt (1 - ‖v‖ ^ 2)) = ‖v‖ ^ 2 - ‖u‖ ^ 2 := by
      have h1 : Real.sqrt (1 - ‖u‖ ^ 2) ^ 2 = 1 - ‖u‖ ^ 2 :=
        Real.sq_sqrt (by nlinarith [norm_nonneg u])
      have h2 : Real.sqrt (1 - ‖v‖ ^ 2) ^ 2 = 1 - ‖v‖ ^ 2 :=
        Real.sq_sqrt (by nlinarith [norm_nonneg v])
      nlinarith
    have h1 : |Real.sqrt (1 - ‖u‖ ^ 2) - Real.sqrt (1 - ‖v‖ ^ 2)| *
        (Real.sqrt (1 - ‖u‖ ^ 2) + Real.sqrt (1 - ‖v‖ ^ 2)) = |‖v‖ ^ 2 - ‖u‖ ^ 2| := by
      rw [← abs_of_pos (by linarith : 0 < Real.sqrt (1 - ‖u‖ ^ 2) + Real.sqrt (1 - ‖v‖ ^ 2)),
        ← abs_mul, hmul]
    have h2 : |‖v‖ ^ 2 - ‖u‖ ^ 2| ≤ (9 / 5) * ‖u - v‖ := by
      have hfac : ‖v‖ ^ 2 - ‖u‖ ^ 2 = (‖v‖ + ‖u‖) * (‖v‖ - ‖u‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
      have hsub : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
        rw [norm_sub_rev]; exact abs_norm_sub_norm_le v u
      nlinarith [norm_nonneg u, norm_nonneg v, abs_nonneg (‖v‖ - ‖u‖)]
    nlinarith [abs_nonneg (Real.sqrt (1 - ‖u‖ ^ 2) - Real.sqrt (1 - ‖v‖ ^ 2))]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, northChartVec_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  have hsq_d : (Real.sqrt (1 - ‖u‖ ^ 2) - Real.sqrt (1 - ‖v‖ ^ 2)) ^ 2 ≤ 9 * ‖u - v‖ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [sq_abs] at this; linarith
  have hu2 : ‖u - v‖ ^ 2 = (u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  nlinarith

lemma continuous_northChartVec : Continuous northChartVec := by
  have hc : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
      ![u.ofLp 0, u.ofLp 1, Real.sqrt (1 - ‖u‖ ^ 2)]) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous
    · exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hc

lemma continuous_hemiChart (idx : Fin 3 × Bool) : Continuous (hemiChart idx) :=
  (hemiSymm idx).continuous.comp continuous_northChartVec

lemma injOn_hemiChart (idx : Fin 3 × Bool) :
    InjOn (hemiChart idx) (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) := fun u _ v _ heq ↦ by
  have h := hemiChart_dist_lower idx u v
  rw [heq, sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Every point on the unit sphere `S²` lies in the `closedBall 0 (5 / 6)` image of one of the
six coordinate hemisphere charts. -/
theorem exists_hemiChart_mem_closedBall (θ : sphere (0 : Euclid3) 1) :
    ∃ idx : Fin 3 × Bool, ∃ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 6),
      hemiChart idx u = (θ : Euclid3) := by
  have hθ_sq : (θ.1.ofLp 0) ^ 2 + (θ.1.ofLp 1) ^ 2 + (θ.1.ofLp 2) ^ 2 = 1 := by
    have h1 := mem_sphere_zero_iff_norm.mp θ.2
    have h2 : ‖(θ : Euclid3)‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa only [Real.norm_eq_abs, sq_abs] using h2
  have hex_i : ∃ i : Fin 3, (1 / 3 : ℝ) ≤ (θ.1.ofLp i) ^ 2 := by
    by_contra! hlt
    have h0 := hlt 0; have h1 := hlt 1; have h2 := hlt 2
    linarith
  obtain ⟨i, hi⟩ := hex_i
  let s : Bool := decide (0 ≤ θ.1.ofLp i)
  let w : Euclid3 := (hemiSymm (i, s)).symm (θ : Euclid3)
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w.ofLp 0, w.ofLp 1]
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]; rw [(hemiSymm (i, s)).symm.norm_map]; exact mem_sphere_zero_iff_norm.mp θ.2
  have hw2_eq : w.ofLp 2 = |θ.1.ofLp i| := by
    have hswap : ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i 2)).symm θ.1).ofLp 2 =
        θ.1.ofLp i := by
      simp [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
        Equiv.piCongrLeft'_apply]
    have h1 : w.ofLp 2 = (if s then (1 : ℝ) else -1) * θ.1.ofLp i := by
      change (hemiFlipZ s
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i 2)).symm θ.1)).ofLp 2 = _
      rw [hemiFlipZ_apply]
      simpa only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
        congrArg ((if s then (1 : ℝ) else -1) * ·) hswap
    rw [h1]
    by_cases hnn : 0 ≤ θ.1.ofLp i
    · simp [s, hnn, abs_of_nonneg hnn]
    · simp [s, hnn, abs_of_neg (not_le.mp hnn)]
  have hw_sq : (w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2 + (w.ofLp 2) ^ 2 = 1 := by
    have h2 : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa only [Real.norm_eq_abs, sq_abs] using h2
  have hu_sq : ‖u‖ ^ 2 = 1 - (w.ofLp 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    linarith
  have hu_mem : u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 6) := by
    rw [mem_closedBall_zero_iff]
    rw [← sq_le_sq₀ (norm_nonneg u) (by norm_num), hu_sq, hw2_eq, sq_abs]
    linarith
  have hnc : northChartVec u = w := by
    ext j; fin_cases j
    · simp [northChartVec_def, u]
    · simp [northChartVec_def, u]
    · change Real.sqrt (1 - ‖u‖ ^ 2) = w.ofLp 2
      rw [hu_sq, show 1 - (1 - (w.ofLp 2) ^ 2) = (w.ofLp 2) ^ 2 by ring,
        Real.sqrt_sq (hw2_eq ▸ abs_nonneg _)]
  refine ⟨(i, s), u, hu_mem, ?_⟩
  rw [hemiChart_def, hnc]
  exact (hemiSymm (i, s)).apply_symm_apply _

lemma measurableSet_northChartVec_image
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) :
    MeasurableSet (northChartVec '' A) := by
  let proj : Euclid3 → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![p.ofLp 0, p.ofLp 1]
  have hproj_c : Continuous proj :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun j ↦ by
      fin_cases j
      · exact (EuclideanSpace.proj (0 : Fin 3)).continuous
      · exact (EuclideanSpace.proj (1 : Fin 3)).continuous)
  have hnorth_eq : northChartVec '' A =
      {p : Euclid3 | proj p ∈ A ∧ ‖p‖ = 1 ∧ 0 < p.ofLp 2} := by
    ext p; constructor
    · rintro ⟨u, huA, rfl⟩
      have hun : ‖u‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hA_sub huA
      refine ⟨?_, norm_northChartVec (by linarith), ?_⟩
      · convert huA; ext j; fin_cases j <;> rfl
      · exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg u])
    · rintro ⟨hpA, hpnorm, hp2⟩
      refine ⟨proj p, hpA, ?_⟩
      have hp_sq : (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 + (p.ofLp 2) ^ 2 = 1 := by
        have h1 : ‖p‖ ^ 2 = 1 := by rw [hpnorm, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
        simpa only [Real.norm_eq_abs, sq_abs] using h1
      have hproj_sq : ‖proj p‖ ^ 2 = (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [proj]
      ext j; fin_cases j
      · rfl
      · rfl
      · change Real.sqrt (1 - ‖proj p‖ ^ 2) = p.ofLp 2
        rw [hproj_sq, show 1 - ((p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2) = (p.ofLp 2) ^ 2 by linarith,
          Real.sqrt_sq hp2.le]
  rw [hnorth_eq]
  have h2_meas : Measurable (fun p : Euclid3 ↦ p.ofLp 2) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable
  exact (hA_meas.preimage hproj_c.measurable).inter
    ((measurableSet_singleton 1 |>.preimage continuous_norm.measurable).inter
      (isOpen_Ioi.measurableSet.preimage h2_meas))

lemma measurableSet_hemiChart_image (idx : Fin 3 × Bool)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) :
    MeasurableSet (hemiChart idx '' A) := by
  have hhemi_eq : hemiChart idx '' A = (hemiSymm idx).symm ⁻¹' (northChartVec '' A) := by
    ext p; simp only [mem_image, mem_preimage, hemiChart_def]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by simp⟩
    · rintro ⟨u, hu, h⟩; exact ⟨u, hu, by rw [h]; simp⟩
  rw [hhemi_eq]
  exact (measurableSet_northChartVec_image hA_meas hA_sub).preimage
    (hemiSymm idx).symm.continuous.measurable

/-- Linear isometry splitting `Euclid3 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)`. -/
private def euclid3SplitEquiv : Euclid3 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) where
  toFun p := WithLp.toLp 2 (WithLp.toLp 2 ![p.ofLp 0, p.ofLp 1], p.ofLp 2)
  invFun q := WithLp.toLp 2 ![(q.ofLp.1).ofLp 0, (q.ofLp.1).ofLp 1, q.ofLp.2]
  map_add' p q := by
    apply WithLp.ofLp_injective; ext1
    · ext i; fin_cases i <;> rfl
    · rfl
  map_smul' c p := by
    apply WithLp.ofLp_injective; ext1
    · ext i; fin_cases i <;> rfl
    · rfl
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv q := by
    apply WithLp.ofLp_injective; ext1
    · ext i; fin_cases i <;> rfl
    · rfl
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    simp

private lemma measurePreserving_euclid3Split :
    MeasurePreserving (fun p : Euclid3 ↦ (WithLp.toLp 2 ![p.ofLp 0, p.ofLp 1], p.ofLp 2))
      (volume : Measure Euclid3)
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume : Measure ℝ)) :=
  (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 2)) ℝ).comp
    (LinearIsometryEquiv.measurePreserving euclid3SplitEquiv)

/-- Exact change-of-variables formula for `(volume : Measure Euclid3).toSphere` on every
hemisphere chart `hemiChart idx` over `ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)`. -/
theorem lintegral_toSphere_hemiChart (idx : Fin 3 × Bool)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10))
    {F : Euclid3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ θ : sphere (0 : Euclid3) 1,
        (hemiChart idx '' A).indicator F (θ : Euclid3) ∂(volume : Measure Euclid3).toSphere =
      ∫⁻ u in A, F (hemiChart idx u) *
        ENNReal.ofReal (1 / Real.sqrt (1 - ‖u‖ ^ 2)) ∂volume := by
  suffices hnorth : ∀ {G : Euclid3 → ℝ≥0∞}, Measurable G →
      ∫⁻ θ : sphere (0 : Euclid3) 1,
          (northChartVec '' A).indicator G (θ : Euclid3) ∂(volume : Measure Euclid3).toSphere =
        ∫⁻ u in A, G (northChartVec u) *
          ENNReal.ofReal (1 / Real.sqrt (1 - ‖u‖ ^ 2)) ∂volume by
    let symSph : sphere (0 : Euclid3) 1 → sphere (0 : Euclid3) 1 :=
      Subtype.map (hemiSymm idx) fun x hx ↦ by
        simpa [mem_sphere_zero_iff_norm, (hemiSymm idx).norm_map] using hx
    have hmap_vol : (volume : Measure Euclid3).map (hemiSymm idx) = volume :=
      (LinearIsometryEquiv.measurePreserving (hemiSymm idx)).map_eq
    have hmap_sph : (volume : Measure Euclid3).toSphere.map symSph =
        (volume : Measure Euclid3).toSphere := by
      rw [LinearIsometryEquiv.map_toSphere (hemiSymm idx) volume, hmap_vol]
    have hsym_meas : Measurable symSph := (hemiSymm idx).continuous.measurable.subtype_map _
    have hA_im : MeasurableSet (hemiChart idx '' A) :=
      measurableSet_hemiChart_image idx hA_meas hA_sub
    have hind_meas : Measurable fun θ : sphere (0 : Euclid3) 1 ↦
        (hemiChart idx '' A).indicator F (θ : Euclid3) :=
      (hF.indicator hA_im).comp measurable_subtype_coe
    rw [← hmap_sph, lintegral_map hind_meas hsym_meas]
    have hcomp : (fun θ : sphere (0 : Euclid3) 1 ↦
        (hemiChart idx '' A).indicator F ((symSph θ : sphere (0 : Euclid3) 1) : Euclid3)) =
        fun θ : sphere (0 : Euclid3) 1 ↦
          (northChartVec '' A).indicator (F ∘ hemiSymm idx) (θ : Euclid3) := by
      funext θ
      have hiff : hemiSymm idx θ.1 ∈ hemiChart idx '' A ↔ θ.1 ∈ northChartVec '' A := by
        constructor
        · rintro ⟨u, hu, h⟩
          exact ⟨u, hu, (hemiSymm idx).injective (by rwa [← hemiChart_def])⟩
        · rintro ⟨u, hu, h⟩
          exact ⟨u, hu, by rw [hemiChart_def, h]⟩
      by_cases hθ : θ.1 ∈ northChartVec '' A
      · change (hemiChart idx '' A).indicator F (hemiSymm idx θ.1) = _
        rw [indicator_of_mem (hiff.mpr hθ), indicator_of_mem hθ]; rfl
      · change (hemiChart idx '' A).indicator F (hemiSymm idx θ.1) = _
        rw [indicator_of_notMem (mt hiff.mp hθ), indicator_of_notMem hθ]
    rw [hcomp]
    exact hnorth (hF.comp (hemiSymm idx).continuous.measurable)
  intro G hG
  let Ψ : Euclid3 → Euclid3 := fun p ↦
    (p.ofLp 2 * p.ofLp 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    (p.ofLp 2 * p.ofLp 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
    (p.ofLp 2 * Real.sqrt (1 - ((p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2))) •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let split : Euclid3 → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun p ↦ (WithLp.toLp 2 ![p.ofLp 0, p.ofLp 1], p.ofLp 2)
  let S : Set Euclid3 := split ⁻¹' (A ×ˢ Ioo (1 / 2 : ℝ) 1)
  have hsplit_mp := measurePreserving_euclid3Split
  have hS_meas : MeasurableSet S :=
    (hA_meas.prod measurableSet_Ioo).preimage hsplit_mp.measurable
  have hΨ_eq : ∀ p : Euclid3, Ψ p = p.ofLp 2 • northChartVec (split p).1 := fun p ↦ by
    have hnsq : ‖(split p).1‖ ^ 2 = (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [split]
    ext i; fin_cases i <;> simp [Ψ, northChartVec_def, split, hnsq]
  have hΨ_inj : InjOn Ψ S := fun p hp q hq heq ↦ by
    have hp_u : ‖(split p).1‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hA_sub hp.1
    have hq_u : ‖(split q).1‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hA_sub hq.1
    have hp2 : 0 < p.ofLp 2 := by linarith [hp.2.1]
    have hq2 : 0 < q.ofLp 2 := by linarith [hq.2.1]
    have hnp : ‖Ψ p‖ = p.ofLp 2 := by
      rw [hΨ_eq, norm_smul, Real.norm_of_nonneg hp2.le,
        norm_northChartVec (by linarith), mul_one]
    have hnq : ‖Ψ q‖ = q.ofLp 2 := by
      rw [hΨ_eq, norm_smul, Real.norm_of_nonneg hq2.le,
        norm_northChartVec (by linarith), mul_one]
    have ht : p.ofLp 2 = q.ofLp 2 := by rw [← hnp, ← hnq, heq]
    have h0 : p.ofLp 2 * p.ofLp 0 = q.ofLp 2 * q.ofLp 0 := by
      have := congrArg (fun v : Euclid3 ↦ v.ofLp 0) heq; simpa [Ψ] using this
    have h1 : p.ofLp 2 * p.ofLp 1 = q.ofLp 2 * q.ofLp 1 := by
      have := congrArg (fun v : Euclid3 ↦ v.ofLp 1) heq; simpa [Ψ] using this
    rw [ht] at h0 h1
    ext i; fin_cases i
    · exact mul_left_cancel₀ hq2.ne' h0
    · exact mul_left_cancel₀ hq2.ne' h1
    · exact ht
  let L_of (p : Euclid3) : Euclid3 →L[ℝ] Euclid3 :=
    let s := Real.sqrt (1 - ((p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2))
    let d0 : Euclid3 →L[ℝ] ℝ :=
      p.ofLp 2 • EuclideanSpace.proj (0 : Fin 3) + p.ofLp 0 • EuclideanSpace.proj (2 : Fin 3)
    let d1 : Euclid3 →L[ℝ] ℝ :=
      p.ofLp 2 • EuclideanSpace.proj (1 : Fin 3) + p.ofLp 1 • EuclideanSpace.proj (2 : Fin 3)
    let d2 : Euclid3 →L[ℝ] ℝ :=
      (-(p.ofLp 2 * p.ofLp 0 / s)) • EuclideanSpace.proj (0 : Fin 3) +
      (-(p.ofLp 2 * p.ofLp 1 / s)) • EuclideanSpace.proj (1 : Fin 3) +
      s • EuclideanSpace.proj (2 : Fin 3)
    d0.smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    d1.smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
    d2.smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hΨ_fd : ∀ p ∈ S, HasFDerivWithinAt Ψ (L_of p) S p := fun p hp ↦ by
    have hp_u : ‖(split p).1‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hA_sub hp.1
    have hnsq : (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 = ‖(split p).1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [split]
    have hrad_pos : 0 < 1 - ((p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2) := by
      rw [hnsq]; nlinarith [norm_nonneg (split p).1]
    set s := Real.sqrt (1 - ((p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2)) with hs_def
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
    let pr : Fin 3 → Euclid3 →L[ℝ] ℝ := fun j ↦ EuclideanSpace.proj j
    have hpr := fun j : Fin 3 ↦ (pr j).hasFDerivAt (x := p)
    have hf0 := (hpr 2).mul (hpr 0)
    have hf1 := (hpr 2).mul (hpr 1)
    have hsq_rad := (hasFDerivAt_const (1 : ℝ) p).sub (((hpr 0).pow 2).add ((hpr 1).pow 2))
    have hsqrt_fd := (Real.hasDerivAt_sqrt hrad_pos.ne').comp_hasFDerivAt p hsq_rad
    have hf2 := (hpr 2).mul hsqrt_fd
    have hsum := ((hf0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
      (hf1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
      (hf2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    refine (hsum.congr_fderiv ?_).hasFDerivWithinAt
    ext v i
    fin_cases i
    · simp [L_of, pr]
    · simp [L_of, pr]
    · simp [L_of, pr, ← hs_def]; field_simp [hs_pos.ne']; ring
  have hdet_L : ∀ p ∈ S,
      |(L_of p).det| = (p.ofLp 2) ^ 2 / Real.sqrt (1 - ‖(split p).1‖ ^ 2) := fun p hp ↦ by
    have hp_u : ‖(split p).1‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hA_sub hp.1
    have hnsq : ‖(split p).1‖ ^ 2 = (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [split]
    set s := Real.sqrt (1 - ((p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2)) with hs_def
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by rw [← hnsq]; nlinarith [norm_nonneg (split p).1])
    have hs_sq : s ^ 2 = 1 - ((p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2) :=
      Real.sq_sqrt (by rw [← hnsq]; nlinarith [norm_nonneg (split p).1])
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have hdet_eq : (L_of p).det = (LinearMap.toMatrix b b (L_of p).toLinearMap).det :=
      (LinearMap.det_toMatrix b (L_of p).toLinearMap).symm
    have hentry : ∀ i j : Fin 3,
        LinearMap.toMatrix b b (L_of p).toLinearMap i j =
          (L_of p (EuclideanSpace.single j (1 : ℝ))).ofLp i := fun i j ↦ by
      rw [LinearMap.toMatrix_apply]
      simp [b, EuclideanSpace.basisFun_apply]
    have hdet_val : (LinearMap.toMatrix b b (L_of p).toLinearMap).det = (p.ofLp 2) ^ 2 / s := by
      rw [Matrix.det_fin_three]
      simp only [hentry, L_of, FunLike.coe_add, ContinuousLinearMap.smulRight_apply,
        FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
        EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero,
        zero_add, sub_zero, ← hs_def]
      field_simp [hs_pos.ne']
      nlinarith [hs_sq]
    rw [hdet_eq, hdet_val, abs_of_nonneg (div_nonneg (sq_nonneg _) hs_pos.le), hnsq]
  let G_rad : Euclid3 → ℝ≥0∞ := fun x ↦ G (‖x‖⁻¹ • x)
  have hGrad_meas : Measurable G_rad :=
    hG.comp ((continuous_norm.measurable.inv).smul measurable_id)
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure Euclid3)) hS_meas hΨ_fd hΨ_inj G_rad
  have hΨS_eq : Ψ '' S =
      {x : Euclid3 | ‖x‖ ∈ Ioo (1 / 2 : ℝ) 1 ∧ (‖x‖⁻¹ • x) ∈ northChartVec '' A} := by
    ext x; constructor
    · rintro ⟨p, hp, rfl⟩
      have hp_u : ‖(split p).1‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hA_sub hp.1
      have hp2 : 0 < p.ofLp 2 := by linarith [hp.2.1]
      have hn : ‖Ψ p‖ = p.ofLp 2 := by
        rw [hΨ_eq, norm_smul, Real.norm_of_nonneg hp2.le, norm_northChartVec (by linarith), mul_one]
      refine ⟨hn ▸ hp.2, (split p).1, hp.1, ?_⟩
      rw [hn, hΨ_eq, smul_smul, inv_mul_cancel₀ hp2.ne', one_smul]
    · rintro ⟨hxI, u, huA, hu_eq⟩
      have hx_pos : 0 < ‖x‖ := by linarith [hxI.1]
      let p : Euclid3 := WithLp.toLp 2 ![u.ofLp 0, u.ofLp 1, ‖x‖]
      have hp_split : split p = (u, ‖x‖) := by
        ext1
        · ext j; fin_cases j <;> rfl
        · rfl
      refine ⟨p, ?_, ?_⟩
      · change split p ∈ A ×ˢ Ioo (1 / 2 : ℝ) 1
        rw [hp_split]; exact ⟨huA, hxI⟩
      · rw [hΨ_eq, show (split p).1 = u from congrArg Prod.fst hp_split,
          show p.ofLp 2 = ‖x‖ from rfl, hu_eq, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
  have hΨS_meas : MeasurableSet (Ψ '' S) := by
    rw [hΨS_eq]
    exact (measurableSet_Ioo.preimage continuous_norm.measurable).inter
      ((measurableSet_northChartVec_image hA_meas hA_sub).preimage
        ((continuous_norm.measurable.inv).smul measurable_id))
  have hlhs_pol : ∫⁻ x in Ψ '' S, G_rad x ∂volume =
      ENNReal.ofReal (7 / 24 : ℝ) *
        ∫⁻ θ : sphere (0 : Euclid3) 1,
          (northChartVec '' A).indicator G (θ : Euclid3) ∂(volume : Measure Euclid3).toSphere := by
    rw [← lintegral_indicator hΨS_meas,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (hGrad_meas.indicator hΨS_meas)]
    have hfin : Module.finrank ℝ Euclid3 - 1 = 2 := by simp
    rw [hfin, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun θ ↦ ?_
    have hθ_norm : ‖(θ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    by_cases hθ : (θ : Euclid3) ∈ northChartVec '' A
    · rw [indicator_of_mem hθ]
      have hrad : ∀ r ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ 2) * (Ψ '' S).indicator G_rad (r • (θ : Euclid3)) =
            (Ioo (1 / 2 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal (r ^ 2) * G (θ : Euclid3)) r := by
        intro r hr
        have hr0 : 0 < r := mem_Ioi.mp hr
        have hnr : ‖r • (θ : Euclid3)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr0.le, hθ_norm, mul_one]
        have hun : ‖r • (θ : Euclid3)‖⁻¹ • (r • (θ : Euclid3)) = (θ : Euclid3) := by
          rw [hnr, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
        by_cases hrI : r ∈ Ioo (1 / 2 : ℝ) 1
        · have hmem : r • (θ : Euclid3) ∈ Ψ '' S := by
            rw [hΨS_eq]; exact ⟨hnr.symm ▸ hrI, hun.symm ▸ hθ⟩
          rw [indicator_of_mem hmem, indicator_of_mem hrI]; simp [G_rad, hun]
        · have hnot : r • (θ : Euclid3) ∉ Ψ '' S := by
            rw [hΨS_eq]; rintro ⟨h1, _⟩; exact hrI (hnr ▸ h1)
          rw [indicator_of_notMem hnot, mul_zero, indicator_of_notMem hrI]
      rw [setLIntegral_congr_fun measurableSet_Ioi hrad, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (fun r hr ↦ mem_Ioi.mpr (by linarith [hr.1])),
        lintegral_mul_const _ (continuous_pow 2).measurable.ennreal_ofReal]
      congr 1
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((continuous_pow 2 : Continuous fun r : ℝ ↦ r ^ 2).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self) (ae_of_all _ fun r ↦ sq_nonneg r),
        MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num), integral_pow]
      norm_num
    · rw [indicator_of_notMem hθ, mul_zero]
      refine (setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_).trans lintegral_zero
      have hr0 : 0 < r := mem_Ioi.mp hr
      have hnr : ‖r • (θ : Euclid3)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, hθ_norm, mul_one]
      have hun : ‖r • (θ : Euclid3)‖⁻¹ • (r • (θ : Euclid3)) = (θ : Euclid3) := by
        rw [hnr, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
      have hnot : r • (θ : Euclid3) ∉ Ψ '' S := by
        rw [hΨS_eq]; rintro ⟨_, h2⟩; exact hθ (hun ▸ h2)
      rw [indicator_of_notMem hnot, mul_zero]
  have hrhs_fub : ∫⁻ p in S, ENNReal.ofReal |(L_of p).det| * G_rad (Ψ p) ∂volume =
      ENNReal.ofReal (7 / 24 : ℝ) *
        ∫⁻ u in A, G (northChartVec u) *
          ENNReal.ofReal (1 / Real.sqrt (1 - ‖u‖ ^ 2)) ∂volume := by
    have hcongr : ∀ p ∈ S,
        ENNReal.ofReal |(L_of p).det| * G_rad (Ψ p) =
          (ENNReal.ofReal ((split p).2 ^ 2) *
            (G (northChartVec (split p).1) *
              ENNReal.ofReal (1 / Real.sqrt (1 - ‖(split p).1‖ ^ 2)))) := fun p hp ↦ by
      have hp_u : ‖(split p).1‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hA_sub hp.1
      have hp2 : 0 < p.ofLp 2 := by linarith [hp.2.1]
      have hnp : ‖Ψ p‖ = p.ofLp 2 := by
        rw [hΨ_eq, norm_smul, Real.norm_of_nonneg hp2.le,
          norm_northChartVec (by linarith), mul_one]
      have hGrad_val : G_rad (Ψ p) = G (northChartVec (split p).1) := by
        dsimp only [G_rad]
        rw [hnp, hΨ_eq, smul_smul, inv_mul_cancel₀ hp2.ne', one_smul]
      rw [hdet_L p hp, hGrad_val, show (p.ofLp 2) ^ 2 / Real.sqrt (1 - ‖(split p).1‖ ^ 2) =
          (split p).2 ^ 2 * (1 / Real.sqrt (1 - ‖(split p).1‖ ^ 2)) by simp [split]; ring,
        ENNReal.ofReal_mul (sq_nonneg _)]
      ring
    rw [setLIntegral_congr_fun hS_meas hcongr]
    let f2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞ := fun q ↦
      ENNReal.ofReal (q.2 ^ 2) *
        (G (northChartVec q.1) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖q.1‖ ^ 2)))
    have hf2_meas : Measurable f2 :=
      ((measurable_snd.pow_const 2).ennreal_ofReal).mul
        ((hG.comp continuous_northChartVec.measurable).comp measurable_fst |>.mul
          ((measurable_const.div (Real.continuous_sqrt.measurable.comp
            (measurable_const.sub (continuous_norm.measurable.pow_const 2)))).ennreal_ofReal.comp
            measurable_fst))
    have hpush : ∫⁻ p in S, f2 (split p) ∂volume =
        ∫⁻ q in A ×ˢ Ioo (1 / 2 : ℝ) 1, f2 q ∂(volume.prod volume) := by
      rw [← lintegral_indicator hS_meas, ← lintegral_indicator (hA_meas.prod measurableSet_Ioo),
        ← hsplit_mp.lintegral_comp (hf2_meas.indicator (hA_meas.prod measurableSet_Ioo))]
      refine lintegral_congr fun p ↦ ?_
      by_cases hp : split p ∈ A ×ˢ Ioo (1 / 2 : ℝ) 1
      · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ S from hp)]
      · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ S from hp)]
    rw [hpush, ← Measure.prod_restrict, lintegral_prod _ hf2_meas.aemeasurable]
    have hinner : ∀ u, ∫⁻ t in Ioo (1 / 2 : ℝ) 1, f2 (u, t) ∂volume =
        ENNReal.ofReal (7 / 24 : ℝ) *
          (G (northChartVec u) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖u‖ ^ 2))) := fun u ↦ by
      dsimp only [f2]
      rw [lintegral_mul_const _ (continuous_pow 2).measurable.ennreal_ofReal]
      congr 1
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((continuous_pow 2 : Continuous fun r : ℝ ↦ r ^ 2).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self) (ae_of_all _ fun r ↦ sq_nonneg r),
        MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num), integral_pow]
      norm_num
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have heq_all : ENNReal.ofReal (7 / 24 : ℝ) *
      ∫⁻ θ : sphere (0 : Euclid3) 1,
        (northChartVec '' A).indicator G (θ : Euclid3) ∂(volume : Measure Euclid3).toSphere =
      ENNReal.ofReal (7 / 24 : ℝ) *
        ∫⁻ u in A, G (northChartVec u) *
          ENNReal.ofReal (1 / Real.sqrt (1 - ‖u‖ ^ 2)) ∂volume := by
    rw [← hlhs_pol, hcov, hrhs_fub]
  have h724_ne0 : ENNReal.ofReal (7 / 24 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  exact (ENNReal.mul_right_inj h724_ne0 ENNReal.ofReal_ne_top).mp heq_all

/-- Bi-Lipschitz lower bound for `D.hemiBdryMap idx` on `ball 0 (9 / 10)`. -/
lemma SmoothStarDomain.hemiBdryMap_dist_lower (D : SmoothStarDomain) (idx : Fin 3 × Bool)
    {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10))
    (hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) :
    D.rMin * ‖u - v‖ ≤ ‖D.hemiBdryMap idx u - D.hemiBdryMap idx v‖ := by
  have hu1 : ‖u‖ ≤ 1 := by
    have : ‖u‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hu
    linarith
  have hv1 : ‖v‖ ≤ 1 := by
    have : ‖v‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hv
    linarith
  let θ₁ : sphere (0 : Euclid3) 1 := ⟨hemiChart idx u, hemiChart_mem_sphere idx hu1⟩
  let θ₂ : sphere (0 : Euclid3) 1 := ⟨hemiChart idx v, hemiChart_mem_sphere idx hv1⟩
  calc D.rMin * ‖u - v‖
      ≤ D.rMin * ‖(θ₁ : Euclid3) - (θ₂ : Euclid3)‖ :=
        mul_le_mul_of_nonneg_left (hemiChart_dist_lower idx u v) D.hrMin_pos.le
    _ ≤ ‖D.bdryMap θ₁ - D.bdryMap θ₂‖ := D.bdryMap_dist_lower θ₁ θ₂
    _ = ‖D.hemiBdryMap idx u - D.hemiBdryMap idx v‖ := by
        rw [D.hemiBdryMap_eq_bdryMap idx hu1, D.hemiBdryMap_eq_bdryMap idx hv1]

/-- Bi-Lipschitz upper bound for `D.hemiBdryMap idx` on `ball 0 (9 / 10)`. -/
lemma SmoothStarDomain.hemiBdryMap_dist_upper (D : SmoothStarDomain) (idx : Fin 3 × Bool)
    {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10))
    (hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) :
    ‖D.hemiBdryMap idx u - D.hemiBdryMap idx v‖ ≤ (8 * D.M + 8 * D.rMax) * ‖u - v‖ := by
  have hu1 : ‖u‖ ≤ 1 := by
    have : ‖u‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hu
    linarith
  have hv1 : ‖v‖ ≤ 1 := by
    have : ‖v‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hv
    linarith
  let θ₁ : sphere (0 : Euclid3) 1 := ⟨hemiChart idx u, hemiChart_mem_sphere idx hu1⟩
  let θ₂ : sphere (0 : Euclid3) 1 := ⟨hemiChart idx v, hemiChart_mem_sphere idx hv1⟩
  calc ‖D.hemiBdryMap idx u - D.hemiBdryMap idx v‖
      = ‖D.bdryMap θ₁ - D.bdryMap θ₂‖ := by
        rw [D.hemiBdryMap_eq_bdryMap idx hu1, D.hemiBdryMap_eq_bdryMap idx hv1]
    _ ≤ (2 * D.M + 2 * D.rMax) * ‖(θ₁ : Euclid3) - (θ₂ : Euclid3)‖ := D.bdryMap_dist_upper θ₁ θ₂
    _ ≤ (2 * D.M + 2 * D.rMax) * (4 * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left (hemiChart_dist_upper idx hu hv)
          (by positivity [D.hM_nonneg, D.rMax_pos])
    _ = (8 * D.M + 8 * D.rMax) * ‖u - v‖ := by ring

lemma SmoothStarDomain.hemiBdryMap_mem_frontier (D : SmoothStarDomain) (idx : Fin 3 × Bool)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ 1) :
    D.hemiBdryMap idx u ∈ frontier D.openSet := by
  rw [D.hemiBdryMap_eq_bdryMap idx hu]
  exact D.bdryMap_mem_frontier ⟨hemiChart idx u, hemiChart_mem_sphere idx hu⟩

lemma SmoothStarDomain.continuousOn_hemiBdryMap (D : SmoothStarDomain) (idx : Fin 3 × Bool) :
    ContinuousOn (D.hemiBdryMap idx) (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) := by
  have hc_sph : ContinuousOn (fun u ↦ hemiChart idx u)
      (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) := (continuous_hemiChart idx).continuousOn
  have hne : ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10),
      hemiChart idx u ≠ 0 := fun u hu ↦ by
    have hu1 : ‖u‖ ≤ 1 := by
      have : ‖u‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hu
      linarith
    intro h0; have := norm_hemiChart idx hu1; rw [h0, norm_zero] at this; norm_num at this
  exact ((D.hρ_contDiffOn.continuousOn.comp hc_sph fun u hu ↦ hne u hu).smul hc_sph)

lemma SmoothStarDomain.injOn_hemiBdryMap (D : SmoothStarDomain) (idx : Fin 3 × Bool) :
    InjOn (D.hemiBdryMap idx) (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) :=
  fun u hu v hv heq ↦ by
    have h := D.hemiBdryMap_dist_lower idx hu hv
    rw [heq, sub_self, norm_zero] at h
    have h0 : ‖u - v‖ ≤ 0 := nonpos_of_mul_nonpos_right h D.hrMin_pos
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

lemma SmoothStarDomain.measurableSet_hemiBdryMap_image (D : SmoothStarDomain)
    (idx : Fin 3 × Bool) {A : Set (EuclideanSpace ℝ (Fin 2))} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) :
    MeasurableSet (D.hemiBdryMap idx '' A) := by
  let B : Set (sphere (0 : Euclid3) 1) := Subtype.val ⁻¹' (hemiChart idx '' A)
  have hB_meas : MeasurableSet B :=
    (measurableSet_hemiChart_image idx hA_meas hA_sub).preimage measurable_subtype_coe
  have him_eq : D.hemiBdryMap idx '' A = D.bdryMap '' B := by
    ext Q; constructor
    · rintro ⟨u, huA, rfl⟩
      have hu1 : ‖u‖ ≤ 1 := by
        have : ‖u‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hA_sub huA
        linarith
      exact ⟨⟨hemiChart idx u, hemiChart_mem_sphere idx hu1⟩, ⟨u, huA, rfl⟩,
        (D.hemiBdryMap_eq_bdryMap idx hu1).symm⟩
    · rintro ⟨θ, ⟨u, huA, hu_eq⟩, rfl⟩
      exact ⟨u, huA, by rw [D.hemiBdryMap_def, D.bdryMap_apply, hu_eq]⟩
  rw [him_eq]
  exact D.measurableEmbedding_bdryMap.measurableSet_image.mpr hB_meas

/-! ## Section 2: Surface and Harmonic Measure Pullback onto Hemisphere Charts -/

/-- Pullback Jacobian density of `D.surfaceMeasure` under `D.hemiBdryMap idx`. -/
noncomputable def SmoothStarDomain.hemiJacobian (D : SmoothStarDomain) (idx : Fin 3 × Bool)
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if h : ‖u‖ ≤ 1 then
    D.surfaceJacobian ⟨hemiChart idx u, hemiChart_mem_sphere idx h⟩ /
      Real.sqrt (1 - ‖u‖ ^ 2)
  else 0

lemma SmoothStarDomain.hemiJacobian_def (D : SmoothStarDomain) (idx : Fin 3 × Bool)
    (u : EuclideanSpace ℝ (Fin 2)) :
    D.hemiJacobian idx u =
      if h : ‖u‖ ≤ 1 then
        D.surfaceJacobian ⟨hemiChart idx u, hemiChart_mem_sphere idx h⟩ /
          Real.sqrt (1 - ‖u‖ ^ 2)
      else 0 := by rfl

lemma SmoothStarDomain.hemiJacobian_ge (D : SmoothStarDomain) (idx : Fin 3 × Bool)
    {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) :
    D.rMin ^ 3 / D.rMax ≤ D.hemiJacobian idx u := by
  have hun : ‖u‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hu
  have hu1 : ‖u‖ ≤ 1 := by linarith
  have hs_pos : 0 < Real.sqrt (1 - ‖u‖ ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [norm_nonneg u])
  have hs_le : Real.sqrt (1 - ‖u‖ ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖u‖])
  simp only [hemiJacobian_def, hu1, ↓reduceDIte]
  have hJ := D.surfaceJacobian_ge ⟨hemiChart idx u, hemiChart_mem_sphere idx hu1⟩
  have h1 : D.rMin ^ 3 / D.rMax ≤
      D.surfaceJacobian ⟨hemiChart idx u, hemiChart_mem_sphere idx hu1⟩ := hJ
  have h2 : D.surfaceJacobian ⟨hemiChart idx u, hemiChart_mem_sphere idx hu1⟩ ≤
      D.surfaceJacobian ⟨hemiChart idx u, hemiChart_mem_sphere idx hu1⟩ /
        Real.sqrt (1 - ‖u‖ ^ 2) := by
    rw [le_div_iff₀ hs_pos]
    exact mul_le_of_le_one_right (D.surfaceJacobian_pos _).le hs_le
  exact h1.trans h2

lemma SmoothStarDomain.hemiJacobian_pos (D : SmoothStarDomain) (idx : Fin 3 × Bool)
    {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) :
    0 < D.hemiJacobian idx u :=
  (div_pos (pow_pos D.hrMin_pos 3) D.rMax_pos).trans_le (D.hemiJacobian_ge idx hu)

lemma SmoothStarDomain.hemiJacobian_le (D : SmoothStarDomain) (idx : Fin 3 × Bool)
    {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) :
    D.hemiJacobian idx u ≤
      3 * D.rMax ^ 3 * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2 := by
  have hun : ‖u‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hu
  have hu1 : ‖u‖ ≤ 1 := by linarith
  have hs_ge : 1 / 3 ≤ Real.sqrt (1 - ‖u‖ ^ 2) := by
    rw [show (1 / 3 : ℝ) = Real.sqrt (1 / 9) by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg u])
  have hs_pos : 0 < Real.sqrt (1 - ‖u‖ ^ 2) := by linarith
  simp only [hemiJacobian_def, hu1, ↓reduceDIte]
  rw [div_le_iff₀ hs_pos]
  have hJ := D.surfaceJacobian_le ⟨hemiChart idx u, hemiChart_mem_sphere idx hu1⟩
  have h1 : D.rMax ^ 3 * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2 ≤
      3 * D.rMax ^ 3 * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2 *
        Real.sqrt (1 - ‖u‖ ^ 2) := by
    have hnn : 0 ≤ 3 * D.rMax ^ 3 * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2 := by
      have hrm := D.rMax_pos
      have hrn := D.hrMin_pos
      positivity
    calc D.rMax ^ 3 * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2
        = (3 * D.rMax ^ 3 * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2) * (1 / 3) := by ring
      _ ≤ (3 * D.rMax ^ 3 * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2) *
            Real.sqrt (1 - ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hs_ge hnn
  exact hJ.trans h1

/-- Indicator of a function that is continuous on a measurable set is Borel measurable. -/
lemma measurable_indicator_of_continuousOn
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Zero Y]
    {S : Set X} (hS : MeasurableSet S) {f : X → Y} (hf : ContinuousOn f S) :
    Measurable (S.indicator f) := by
  refine measurable_of_isOpen fun t ht ↦ ?_
  obtain ⟨u, hu_open, hu_eq⟩ := continuousOn_iff'.mp hf t ht
  by_cases h0 : (0 : Y) ∈ t
  · have hpre : (S.indicator f) ⁻¹' t = Sᶜ ∪ (f ⁻¹' t ∩ S) := by
      ext x
      by_cases hxS : x ∈ S
      · simp [hxS]
      · simp [hxS, h0]
    rw [hpre, hu_eq]
    exact hS.compl.union (hu_open.measurableSet.inter hS)
  · have hpre : (S.indicator f) ⁻¹' t = f ⁻¹' t ∩ S := by
      ext x
      by_cases hxS : x ∈ S
      · simp [hxS]
      · simp [hxS, h0]
    rw [hpre, hu_eq]
    exact hu_open.measurableSet.inter hS

/-- Exact change-of-variables formula for `D.surfaceMeasure` on `D.hemiBdryMap idx '' A`. -/
theorem SmoothStarDomain.lintegral_surfaceMeasure_hemiBdryMap (D : SmoothStarDomain)
    (idx : Fin 3 × Bool) {A : Set (EuclideanSpace ℝ (Fin 2))} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10))
    {f : Euclid3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Q in D.hemiBdryMap idx '' A, f Q ∂D.surfaceMeasure =
      ∫⁻ u in A, f (D.hemiBdryMap idx u) * ENNReal.ofReal (D.hemiJacobian idx u) ∂volume := by
  have him_meas := D.measurableSet_hemiBdryMap_image idx hA_meas hA_sub
  rw [← lintegral_indicator him_meas, D.lintegral_surfaceMeasure (hf.indicator him_meas)]
  let F : Euclid3 → ℝ≥0∞ :=
    ({0}ᶜ : Set Euclid3).indicator fun z ↦
      ENNReal.ofReal (D.ρ z ^ 3 * ‖gradReal D.gauge z‖) * f (D.ρ z • z)
  have hF_meas : Measurable F := by
    have hρ_c : ContinuousOn D.ρ ({0}ᶜ : Set Euclid3) := D.hρ_contDiffOn.continuousOn
    have hg_c : ContinuousOn (gradReal D.gauge) ({0}ᶜ : Set Euclid3) :=
      (contDiffOn_gradReal (m := 1) isOpen_compl_singleton D.contDiffOn_gauge
        (by norm_num)).continuousOn
    have hjac_meas : Measurable (({0}ᶜ : Set Euclid3).indicator fun z ↦
        ENNReal.ofReal (D.ρ z ^ 3 * ‖gradReal D.gauge z‖)) :=
      measurable_indicator_of_continuousOn isOpen_compl_singleton.measurableSet
        (ENNReal.continuous_ofReal.comp_continuousOn ((hρ_c.pow 3).mul hg_c.norm))
    have hmap_meas : Measurable (({0}ᶜ : Set Euclid3).indicator fun z ↦ D.ρ z • z) :=
      measurable_indicator_of_continuousOn isOpen_compl_singleton.measurableSet
        (hρ_c.smul continuousOn_id)
    have hF_eq : F = fun z ↦
        (({0}ᶜ : Set Euclid3).indicator
          (fun w ↦ ENNReal.ofReal (D.ρ w ^ 3 * ‖gradReal D.gauge w‖)) z) *
          f (({0}ᶜ : Set Euclid3).indicator (fun w ↦ D.ρ w • w) z) := by
      funext z
      by_cases hz : z ∈ ({0}ᶜ : Set Euclid3)
      · simp [F, indicator_of_mem hz]
      · simp [F, indicator_of_notMem hz]
    rw [hF_eq]
    exact hjac_meas.mul (hf.comp hmap_meas)
  have hcongr_sph : ∀ θ : sphere (0 : Euclid3) 1,
      ENNReal.ofReal (D.surfaceJacobian θ) *
          (D.hemiBdryMap idx '' A).indicator f (D.bdryMap θ) =
        (hemiChart idx '' A).indicator F (θ : Euclid3) := fun θ ↦ by
    have hθ0 : (θ : Euclid3) ∈ ({0}ᶜ : Set Euclid3) := by
      intro h0
      have := mem_sphere_zero_iff_norm.mp θ.2
      rw [h0, norm_zero] at this; norm_num at this
    have hiff : D.bdryMap θ ∈ D.hemiBdryMap idx '' A ↔ (θ : Euclid3) ∈ hemiChart idx '' A := by
      constructor
      · rintro ⟨u, huA, hu_eq⟩
        have hu1 : ‖u‖ ≤ 1 := by
          have : ‖u‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hA_sub huA
          linarith
        let θ' : sphere (0 : Euclid3) 1 := ⟨hemiChart idx u, hemiChart_mem_sphere idx hu1⟩
        have hbd : D.bdryMap θ' = D.bdryMap θ := by
          rw [← D.hemiBdryMap_eq_bdryMap idx hu1]; exact hu_eq
        have hθ_eq : θ' = θ := D.injective_bdryMap hbd
        exact ⟨u, huA, congrArg Subtype.val hθ_eq⟩
      · rintro ⟨u, huA, hu_eq⟩
        exact ⟨u, huA, by rw [D.hemiBdryMap_def, D.bdryMap_apply, hu_eq]⟩
    by_cases hθ : (θ : Euclid3) ∈ hemiChart idx '' A
    · rw [indicator_of_mem (hiff.mpr hθ), indicator_of_mem hθ]
      simp [F, indicator_of_mem hθ0, D.surfaceJacobian_apply, SmoothStarDomain.bdryMap_apply]
    · rw [indicator_of_notMem (mt hiff.mp hθ), mul_zero, indicator_of_notMem hθ]
  rw [lintegral_congr hcongr_sph, lintegral_toSphere_hemiChart idx hA_meas hA_sub hF_meas]
  refine setLIntegral_congr_fun hA_meas fun u huA ↦ ?_
  have hun : ‖u‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hA_sub huA
  have hu1 : ‖u‖ ≤ 1 := by linarith
  have hne : hemiChart idx u ∈ ({0}ᶜ : Set Euclid3) := by
    intro h0
    have := norm_hemiChart idx hu1
    rw [h0, norm_zero] at this; norm_num at this
  have hJ_nn : 0 ≤ D.surfaceJacobian ⟨hemiChart idx u, hemiChart_mem_sphere idx hu1⟩ :=
    (D.surfaceJacobian_pos _).le
  simp only [F, indicator_of_mem hne, SmoothStarDomain.hemiBdryMap_def,
    SmoothStarDomain.hemiJacobian_def, hu1, ↓reduceDIte]
  rw [← D.surfaceJacobian_apply ⟨hemiChart idx u, hemiChart_mem_sphere idx hu1⟩,
    show D.surfaceJacobian ⟨hemiChart idx u, hemiChart_mem_sphere idx hu1⟩ /
        Real.sqrt (1 - ‖u‖ ^ 2) =
      D.surfaceJacobian ⟨hemiChart idx u, hemiChart_mem_sphere idx hu1⟩ *
        (1 / Real.sqrt (1 - ‖u‖ ^ 2)) by ring,
    ENNReal.ofReal_mul hJ_nn]
  ring

/-- Pullback formula for `D.harmonicMeasure x` on `D.hemiBdryMap idx '' A`. -/
theorem SmoothStarDomain.harmonicMeasure_hemiBdryMap_eq (D : SmoothStarDomain)
    (idx : Fin 3 × Bool) {x : Euclid3} (hx : x ∈ D.openSet)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) :
    D.harmonicMeasure x (D.hemiBdryMap idx '' A) =
      ∫⁻ u in A, ENNReal.ofReal (D.poissonKernel x (D.hemiBdryMap idx u)) *
        ENNReal.ofReal (D.hemiJacobian idx u) ∂volume := by
  have him_meas := D.measurableSet_hemiBdryMap_image idx hA_meas hA_sub
  rw [D.harmonicMeasure_def, withDensity_apply _ him_meas]
  let f : Euclid3 → ℝ≥0∞ :=
    (frontier D.openSet).indicator fun Q ↦ ENNReal.ofReal (D.poissonKernel x Q)
  have hf_meas : Measurable f :=
    measurable_indicator_of_continuousOn isClosed_frontier.measurableSet
      (ENNReal.continuous_ofReal.comp_continuousOn (D.poissonKernel_continuousOn hx))
  have hcongr : ∀ Q ∈ D.hemiBdryMap idx '' A,
      ENNReal.ofReal (D.poissonKernel x Q) = f Q := by
    rintro Q ⟨u, huA, rfl⟩
    have hu1 : ‖u‖ ≤ 1 := by
      have : ‖u‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hA_sub huA
      linarith
    dsimp only [f]
    rw [indicator_of_mem (D.hemiBdryMap_mem_frontier idx hu1)]
  rw [setLIntegral_congr_fun him_meas hcongr,
    D.lintegral_surfaceMeasure_hemiBdryMap idx hA_meas hA_sub hf_meas]
  refine setLIntegral_congr_fun hA_meas fun u huA ↦ ?_
  have hu1 : ‖u‖ ≤ 1 := by
    have : ‖u‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hA_sub huA
    linarith
  dsimp only [f]
  rw [indicator_of_mem (D.hemiBdryMap_mem_frontier idx hu1)]

/-! ## Section 3: Local Chart Containment and Euclidean 2D Ball Grid Cover -/

/-- Any boundary ball of radius `r' ≤ (D.rMin / 8) * ρ` centered at `D.hemiBdryMap idx y_i`
(`y_i ∈ ball y ρ`, `ball y (2 * ρ) ⊆ ball 0 (17 / 20)`) lies inside the chart image of
`ball y (2 * ρ)`. -/
lemma SmoothStarDomain.frontier_inter_ball_subset_hemiBdryMap (D : SmoothStarDomain)
    (idx : Fin 3 × Bool) {y y_i : EuclideanSpace ℝ (Fin 2)} {ρ r' : ℝ}
    (hρ : 0 < ρ) (hsub : ball y (2 * ρ) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20))
    (hyi : y_i ∈ ball y ρ) (hr' : r' ≤ (D.rMin / 8) * ρ) :
    frontier D.openSet ∩ ball (D.hemiBdryMap idx y_i) r' ⊆
      D.hemiBdryMap idx '' ball y (2 * ρ) := by
  have hyi_sub : y_i ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20) :=
    hsub (ball_subset_ball (by linarith) hyi)
  have hyi_norm : ‖y_i‖ < 17 / 20 := by simpa [mem_ball_zero_iff] using hyi_sub
  have hyi_le1 : ‖y_i‖ ≤ 1 := by linarith
  have hρ_lt1 : ρ < 1 := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hp : y + ρ • e₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20) :=
      hsub (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hρ.le, he₀, mul_one]; linarith)
    have hm : y - ρ • e₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20) :=
      hsub (by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hρ.le, he₀, mul_one]; linarith)
    have h1 : ‖y + ρ • e₀‖ < 17 / 20 := by simpa [mem_ball_zero_iff] using hp
    have h2 : ‖y - ρ • e₀‖ < 17 / 20 := by simpa [mem_ball_zero_iff] using hm
    have hdiff : (2 * ρ) • e₀ = (y + ρ • e₀) - (y - ρ • e₀) := by module
    have h3 : 2 * ρ ≤ ‖y + ρ • e₀‖ + ‖y - ρ • e₀‖ := by
      have := norm_sub_le (y + ρ • e₀) (y - ρ • e₀)
      rw [← hdiff, norm_smul, Real.norm_of_nonneg (by linarith), he₀, mul_one] at this
      exact this
    linarith
  rintro Q ⟨hQ_fr, hQ_ball⟩
  have hQ_range : Q ∈ range D.bdryMap := by rwa [D.range_bdryMap]
  obtain ⟨θ, rfl⟩ := hQ_range
  let θ_i : sphere (0 : Euclid3) 1 := ⟨hemiChart idx y_i, hemiChart_mem_sphere idx hyi_le1⟩
  have hdist_Q : ‖D.bdryMap θ - D.bdryMap θ_i‖ < r' := by
    rw [← D.hemiBdryMap_eq_bdryMap idx hyi_le1]
    simpa [mem_ball, dist_eq_norm] using hQ_ball
  have hdist_θ : ‖(θ : Euclid3) - hemiChart idx y_i‖ < ρ / 8 := by
    have hlo := D.bdryMap_dist_lower θ θ_i
    have h1 : D.rMin * ‖(θ : Euclid3) - hemiChart idx y_i‖ < (D.rMin / 8) * ρ :=
      lt_of_le_of_lt hlo (lt_of_lt_of_le hdist_Q hr')
    nlinarith [D.hrMin_pos]
  let w : Euclid3 := (hemiSymm idx).symm (θ : Euclid3)
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]; rw [(hemiSymm idx).symm.norm_map]; exact mem_sphere_zero_iff_norm.mp θ.2
  have hw_dist : ‖w - northChartVec y_i‖ < ρ / 8 := by
    have h1 : (hemiSymm idx).symm (hemiChart idx y_i) = northChartVec y_i := by
      rw [hemiChart_def, (hemiSymm idx).symm_apply_apply]
    rw [← h1, ← map_sub, (hemiSymm idx).symm.norm_map]
    exact hdist_θ
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w.ofLp 0, w.ofLp 1]
  have hu_dist_yi : ‖u - y_i‖ ≤ ‖w - northChartVec y_i‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [u, PiLp.sub_apply, northChartVec_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (w.ofLp 2 - Real.sqrt (1 - ‖y_i‖ ^ 2))]
  have hu_mem : u ∈ ball y (2 * ρ) := by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖y_i - y‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hyi
    have htri : ‖u - y‖ ≤ ‖u - y_i‖ + ‖y_i - y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (u - y_i) (y_i - y)
    linarith
  have hw2_pos : 0 ≤ w.ofLp 2 := by
    have hdiff2 : |w.ofLp 2 - Real.sqrt (1 - ‖y_i‖ ^ 2)| ≤ ‖w - northChartVec y_i‖ := by
      have hcomp := PiLp.norm_apply_le (w - northChartVec y_i) (2 : Fin 3)
      simpa [northChartVec_def, Real.norm_eq_abs] using hcomp
    have hsq_ge : 1 / 2 ≤ Real.sqrt (1 - ‖y_i‖ ^ 2) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg y_i])
    have hab := (abs_sub_le_iff.mp (hdiff2.trans hw_dist.le)).2
    linarith
  have hw_sq : (w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2 + (w.ofLp 2) ^ 2 = 1 := by
    have h1 : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  have hu_sq : ‖u‖ ^ 2 = (w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u]
  have hnc : northChartVec u = w := by
    ext j; fin_cases j
    · simp [northChartVec_def, u]
    · simp [northChartVec_def, u]
    · change Real.sqrt (1 - ‖u‖ ^ 2) = w.ofLp 2
      rw [hu_sq, show 1 - ((w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2) = (w.ofLp 2) ^ 2 by linarith,
        Real.sqrt_sq hw2_pos]
  refine ⟨u, hu_mem, ?_⟩
  have hhc : hemiChart idx u = (θ : Euclid3) := by
    rw [hemiChart_def, hnc]
    exact (hemiSymm idx).apply_symm_apply _
  rw [D.hemiBdryMap_def, D.bdryMap_apply, hhc]

/-- Covering a 2D Euclidean ball `ball y ρ` by explicitly `(2 * (⌈4 / c⌉ + 1) + 1) ^ 2` smaller
balls of radius `c * ρ` centered inside `ball y ρ`. -/
lemma exists_euclid2_ball_grid_cover {c : ℝ} (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ centers : Fin ((2 * (Nat.ceil (4 / c) + 1) + 1) ^ 2) → EuclideanSpace ℝ (Fin 2),
      (∀ i, centers i ∈ ball y ρ) ∧
      ball y ρ ⊆ ⋃ i, ball (centers i) (c * ρ) := by
  let k : ℕ := Nat.ceil (4 / c) + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_gt : 4 / c < (k : ℝ) := by
    have hceil : 4 / c ≤ (Nat.ceil (4 / c) : ℝ) := Nat.le_ceil (4 / c)
    have : (k : ℝ) = (Nat.ceil (4 / c) : ℝ) + 1 := by simp [k]
    linarith
  have h2k_lt : 2 / (k : ℝ) < c / 2 := by
    rw [div_lt_iff₀ hk_pos]
    have h1 : 4 < (k : ℝ) * c := (div_lt_iff₀ hc).mp hk_gt
    linarith
  let δ : ℝ := min (1 / 2) (c / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_le : δ ≤ c / 4 := min_le_right _ _
  let raw : Fin (2 * k + 1) × Fin (2 * k + 1) → EuclideanSpace ℝ (Fin 2) := fun ab ↦
    WithLp.toLp 2 ![(((ab.1 : ℕ) : ℝ) - (k : ℝ)) / (k : ℝ),
      (((ab.2 : ℕ) : ℝ) - (k : ℝ)) / (k : ℝ)]
  let projUnit : Fin (2 * k + 1) × Fin (2 * k + 1) → EuclideanSpace ℝ (Fin 2) := fun ab ↦
    if ‖raw ab‖ < 1 then raw ab else (1 - δ) • (‖raw ab‖⁻¹ • raw ab)
  have hproj_mem : ∀ ab, projUnit ab ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun ab ↦ by
    rw [mem_ball_zero_iff]
    dsimp only [projUnit]
    split_ifs with hlt
    · exact hlt
    · push Not at hlt
      have hpos : 0 < ‖raw ab‖ := by linarith
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', mul_one]
      linarith
  have hproj_cover : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ ab : Fin (2 * k + 1) × Fin (2 * k + 1), z ∈ ball (projUnit ab) c := fun z hz ↦ by
    have hzn : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
    have hcoord : ∀ j : Fin 2, |z.ofLp j| < 1 := fun j ↦
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j) hzn
    have hmk : ∀ t : ℝ, |t| < 1 →
        ∃ m : Fin (2 * k + 1), |(((m : ℕ) : ℝ) - (k : ℝ)) / (k : ℝ) - t| ≤ 1 / (k : ℝ) := by
      intro t ht
      have ht_lo : -1 < t := (abs_lt.mp ht).1
      have ht_hi : t < 1 := (abs_lt.mp ht).2
      let m_nat : ℕ := Nat.floor ((k : ℝ) * (t + 1))
      have hm_lt : m_nat < 2 * k + 1 := by
        have hle : (m_nat : ℝ) ≤ (k : ℝ) * (t + 1) := Nat.floor_le (by nlinarith)
        have hlt_r : (m_nat : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith
        exact Nat.cast_lt.mp hlt_r
      refine ⟨⟨m_nat, hm_lt⟩, ?_⟩
      have hfl_le : (m_nat : ℝ) ≤ (k : ℝ) * (t + 1) := Nat.floor_le (by nlinarith)
      have hfl_gt : (k : ℝ) * (t + 1) < (m_nat : ℝ) + 1 := Nat.lt_floor_add_one _
      have hsub : (((m_nat : ℝ) - (k : ℝ)) / (k : ℝ)) - t =
          ((m_nat : ℝ) - (k : ℝ) * (t + 1)) / (k : ℝ) := by
        field_simp [hk_pos.ne']; ring
      rw [hsub, abs_div, abs_of_pos hk_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hk_pos.le
    obtain ⟨a, ha⟩ := hmk (z.ofLp 0) (hcoord 0)
    obtain ⟨b, hb⟩ := hmk (z.ofLp 1) (hcoord 1)
    refine ⟨(a, b), ?_⟩
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    have hraw_dist : ‖raw (a, b) - z‖ < c / 2 := by
      have hsq : ‖raw (a, b) - z‖ ^ 2 ≤ (2 / (k : ℝ)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [raw, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
        have h1 : |(((a : ℕ) : ℝ) - (k : ℝ)) / (k : ℝ) - z.ofLp 0| ^ 2 ≤ (1 / (k : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) ha 2
        have h2 : |(((b : ℕ) : ℝ) - (k : ℝ)) / (k : ℝ) - z.ofLp 1| ^ 2 ≤ (1 / (k : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hb 2
        have h4 : (2 / (k : ℝ)) ^ 2 = 4 * (1 / (k : ℝ)) ^ 2 := by ring
        nlinarith [sq_nonneg (1 / (k : ℝ))]
      have hle : ‖raw (a, b) - z‖ ≤ 2 / (k : ℝ) := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]; exact hsq
      exact hle.trans_lt h2k_lt
    dsimp only [projUnit]
    split_ifs with hlt
    · exact hraw_dist.trans (by linarith)
    · push Not at hlt
      let g := raw (a, b)
      have hg_pos : 0 < ‖g‖ := by linarith
      let q : EuclideanSpace ℝ (Fin 2) := ‖g‖⁻¹ • g
      have hq_norm : ‖q‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
      have hg_eq : g = ‖g‖ • q := by
        dsimp only [q]; rw [smul_smul, mul_inv_cancel₀ hg_pos.ne', one_smul]
      have hq_le_g : ‖q - z‖ ≤ ‖g - z‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
          hq_norm, one_pow]
        have hin_g : ⟪g, z⟫_ℝ = ‖g‖ * ⟪q, z⟫_ℝ := by
          conv_lhs => rw [hg_eq]
          rw [inner_smul_left, conj_trivial]
        have hin_le : ⟪q, z⟫_ℝ ≤ 1 := by
          have := real_inner_le_norm q z
          rw [hq_norm, one_mul] at this
          linarith
        rw [hin_g]
        nlinarith
      have hpq : ‖(1 - δ) • q - q‖ = δ := by
        rw [show (1 - δ) • q - q = (-δ) • q by module, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos hδ_pos, hq_norm, mul_one]
      have htri : ‖(1 - δ) • q - z‖ ≤ ‖(1 - δ) • q - q‖ + ‖q - z‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le ((1 - δ) • q - q) (q - z)
      calc ‖(1 - δ) • q - z‖
          ≤ δ + ‖g - z‖ := by linarith [htri, hpq, hq_le_g]
        _ < c / 4 + c / 2 := by linarith
        _ < c := by linarith
  let e : Fin ((2 * k + 1) ^ 2) ≃ Fin (2 * k + 1) × Fin (2 * k + 1) :=
    (Fintype.equivFinOfCardEq (by simp [sq])).symm
  refine ⟨fun i ↦ y + ρ • projUnit (e i), fun i ↦ ?_, fun u hu ↦ ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    have h1 : ‖projUnit (e i)‖ < 1 := by simpa [mem_ball_zero_iff] using hproj_mem (e i)
    nlinarith
  · let z : EuclideanSpace ℝ (Fin 2) := ρ⁻¹ • (u - y)
    have hz_mem : z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
      have hu_d : ‖u - y‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hu
      rw [inv_mul_lt_iff₀ hρ, mul_one]; exact hu_d
    obtain ⟨ab, hab⟩ := hproj_cover z hz_mem
    refine mem_iUnion.mpr ⟨e.symm ab, ?_⟩
    simp only [mem_ball, dist_eq_norm, Equiv.apply_symm_apply]
    have hdiff : u - (y + ρ • projUnit ab) = ρ • (z - projUnit ab) := by
      dsimp only [z]; rw [smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg hρ.le]
    have hab_d : ‖z - projUnit ab‖ < c := by simpa [mem_ball, dist_eq_norm] using hab
    nlinarith


end

end MeasureTheory
