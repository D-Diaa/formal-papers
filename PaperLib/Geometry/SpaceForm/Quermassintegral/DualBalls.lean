module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.HyperbolicProfiles

/-!
# Space-Form Quermassintegrals: Hyperbolic and de Sitter Polar Duality of Balls and Slices

Characterizations (under standard Lean axioms) of the polar duals `hypDeSitterDual` and
`deSitterHypDual` on hyperbolic geodesic balls and isometric de Sitter slices.

## Main declarations

* `SpaceForm.hypDeSitterDual_geodesicBall_origin`, `SpaceForm.hypDeSitterDual_geodesicBall`
* `SpaceForm.deSitterHypDual_of_isIsometricSlice`
-/

public section
open PaperLib.Geometry.Hyperboloid
noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped RealInnerProductSpace Topology

namespace SpaceForm

private lemma fst_toHyperboloid_eq_cosh_dist {n : ℕ} (p : HypAmbient n) :
    (p.toHyperboloid : DeSitterAmbient n).1 = Real.cosh (dist p HyperbolicSpace.origin) := by
  have hc : (-1 : ℝ) < 0 := by norm_num
  have h := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc p HyperbolicSpace.origin
  simp only [neg_neg, Real.sqrt_one, one_mul, HyperbolicSpace.coe_toHyperboloid_origin,
    TauCeti.lorentzForm_apply, inner_zero_right, zero_sub, neg_neg, mul_one] at h
  exact h.symm

private lemma norm_snd_toHyperboloid_eq_sinh_dist {n : ℕ} (p : HypAmbient n) :
    ‖(p.toHyperboloid : DeSitterAmbient n).2‖ = Real.sinh (dist p HyperbolicSpace.origin) := by
  have hmem := p.val.time_sq
  rw [← HyperbolicSpace.toHyperboloid_def, fst_toHyperboloid_eq_cosh_dist p] at hmem
  have hsq : ‖(p.toHyperboloid : DeSitterAmbient n).2‖ ^ 2 =
      Real.sinh (dist p HyperbolicSpace.origin) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (dist p HyperbolicSpace.origin)]
  have hsinh_nn : 0 ≤ Real.sinh (dist p HyperbolicSpace.origin) :=
    Real.sinh_nonneg_iff.mpr dist_nonneg
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hsinh_nn]

private lemma coe_toHyperboloid_symm_beltramiBoostHyp {n : ℕ} (z x : HypAmbient n) :
    (((beltramiBoostHyp z).symm x).toHyperboloid : DeSitterAmbient n) =
      beltramiBoost (hypReflect z) (x.toHyperboloid : DeSitterAmbient n) := by
  have hx_eq : beltramiBoostHyp z ((beltramiBoostHyp z).symm x) = x :=
    (beltramiBoostHyp z).apply_symm_apply x
  have h1 := congrArg (fun p : HypAmbient n ↦ (p.toHyperboloid : DeSitterAmbient n)) hx_eq
  rw [coe_toHyperboloid_beltramiBoostHyp] at h1
  calc (((beltramiBoostHyp z).symm x).toHyperboloid : DeSitterAmbient n)
      = beltramiBoost (hypReflect z)
          (beltramiBoost z (((beltramiBoostHyp z).symm x).toHyperboloid : DeSitterAmbient n)) :=
        (beltramiBoost_hypReflect_apply z _).symm
    _ = beltramiBoost (hypReflect z) (x.toHyperboloid : DeSitterAmbient n) := by rw [h1]

private lemma radial_hypPt_toHyperboloid {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (θ : Metric.sphere (0 : EuclideanAmbient n) 1) :
    let p : HypAmbient n :=
      (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm
        (Real.sinh r • (θ : EuclideanAmbient n))
    (p.toHyperboloid : DeSitterAmbient n) =
        (Real.cosh r, Real.sinh r • (θ : EuclideanAmbient n)) ∧
      dist p HyperbolicSpace.origin = r := by
  intro p
  have hnorm : ‖Real.sinh r • (θ : EuclideanAmbient n)‖ = Real.sinh r := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sinh_nonneg_iff.mpr hr), norm_eq_of_mem_sphere θ,
      mul_one]
  have hsqrt : Real.sqrt (1 + ‖Real.sinh r • (θ : EuclideanAmbient n)‖ ^ 2) =
      Real.cosh r := by
    rw [hnorm, show 1 + Real.sinh r ^ 2 = Real.cosh r ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq r], Real.sqrt_sq (Real.cosh_pos r).le]
  have htoH : (p.toHyperboloid : DeSitterAmbient n) =
      (Real.cosh r, Real.sinh r • (θ : EuclideanAmbient n)) := by
    dsimp only [p]
    rw [HyperbolicSpace.coe_homeomorphEuclidean_symm_apply, hsqrt]
  have hcosh : Real.cosh (dist p HyperbolicSpace.origin) = Real.cosh r := by
    rw [← fst_toHyperboloid_eq_cosh_dist p, htoH]
  have hdist : dist p HyperbolicSpace.origin = r := by
    have hle : dist p HyperbolicSpace.origin ≤ r := by
      have h1 := Real.cosh_le_cosh.mp hcosh.le
      rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hr] at h1
    have hge : r ≤ dist p HyperbolicSpace.origin := by
      have h1 := Real.cosh_le_cosh.mp hcosh.symm.le
      rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hr] at h1
    exact le_antisymm hle hge
  exact ⟨htoH, hdist⟩

private lemma deSitter_polar_decomp {n : ℕ} {y : DeSitterAmbient n}
    (hy : y ∈ deSitterSpace (EuclideanAmbient n)) :
    ∃ (s : ℝ) (θ : Metric.sphere (0 : EuclideanAmbient n) 1),
      Real.sinh s = y.1 ∧ y = deSitterCoordPt s θ := by
  let s : ℝ := Real.arsinh y.1
  have hsinh_s : Real.sinh s = y.1 := Real.sinh_arsinh y.1
  have hnorm_y2 : ‖y.2‖ = Real.cosh s := by
    have hsq := norm_snd_sq_eq_one_add_fst_sq hy
    rw [← hsinh_s, show 1 + Real.sinh s ^ 2 = Real.cosh s ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq s]] at hsq
    rw [← Real.sqrt_sq (norm_nonneg y.2), hsq, Real.sqrt_sq (Real.cosh_pos s).le]
  let θ : Metric.sphere (0 : EuclideanAmbient n) 1 :=
    ⟨(Real.cosh s)⁻¹ • y.2, by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos s).le),
        hnorm_y2, inv_mul_cancel₀ (Real.cosh_pos s).ne']⟩
  refine ⟨s, θ, hsinh_s, ?_⟩
  rw [deSitterCoordPt_def]
  refine Prod.ext hsinh_s.symm ?_
  change y.2 = Real.cosh s • ((Real.cosh s)⁻¹ • y.2)
  rw [smul_smul, mul_inv_cancel₀ (Real.cosh_pos s).ne', one_smul]

private lemma exists_lorentzForm_nonneg_origin_iff {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {y : DeSitterAmbient n}
    (hy : y ∈ deSitterSpace (EuclideanAmbient n)) :
    (∃ x ∈ hypGeodesicBall (HyperbolicSpace.origin : HypAmbient n) r,
      0 ≤ TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) y) ↔
      y.1 ≤ Real.sinh r := by
  obtain ⟨s, θ, hs_eq, rfl⟩ := deSitter_polar_decomp hy
  rw [← hs_eq]
  constructor
  · rintro ⟨(x : HypAmbient n), hx, hlorentz⟩
    rw [hypGeodesicBall_def, Metric.mem_closedBall] at hx
    set d : ℝ := dist x HyperbolicSpace.origin
    have hin : ⟪(x.toHyperboloid : DeSitterAmbient n).2, (θ : EuclideanAmbient n)⟫ ≤
        Real.sinh d := by
      have hcs := real_inner_le_norm (x.toHyperboloid : DeSitterAmbient n).2
        (θ : EuclideanAmbient n)
      rwa [norm_snd_toHyperboloid_eq_sinh_dist x, norm_eq_of_mem_sphere θ, mul_one] at hcs
    have hle_sinh : TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n)
        (deSitterCoordPt s θ) ≤ Real.sinh (d - s) := by
      rw [deSitterCoordPt_def, TauCeti.lorentzForm_apply, fst_toHyperboloid_eq_cosh_dist x,
        real_inner_smul_right, Real.sinh_sub]
      nlinarith [(Real.cosh_pos s).le]
    have hds : s ≤ d := by
      have h0 : 0 ≤ Real.sinh (d - s) := hlorentz.trans hle_sinh
      linarith [Real.sinh_nonneg_iff.mp h0]
    exact Real.sinh_le_sinh.mpr (hds.trans hx)
  · intro hle
    have hsr : s ≤ r := Real.sinh_le_sinh.mp hle
    let p : HypAmbient n :=
      (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm
        (Real.sinh r • (θ : EuclideanAmbient n))
    have hp := radial_hypPt_toHyperboloid hr θ
    have hp_mem : p ∈ hypGeodesicBall (HyperbolicSpace.origin : HypAmbient n) r := by
      rw [hypGeodesicBall_def, Metric.mem_closedBall]
      exact hp.2.le
    refine ⟨p, hp_mem, ?_⟩
    rw [hp.1, deSitterCoordPt_def, TauCeti.lorentzForm_apply, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere θ, one_pow,
      mul_one]
    dsimp only
    rw [← Real.sinh_sub, Real.sinh_nonneg_iff]
    linarith

/-- Exact bounded de Sitter polar dual of a hyperbolic geodesic ball centered at `e₀`
(`(B_r(e_0))^* = B_r^*` for `r ≥ 0`). -/
theorem hypDeSitterDual_geodesicBall_origin (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    hypDeSitterDual (hypGeodesicBall (HyperbolicSpace.origin : HypAmbient n) r) =
      deSitterCoordSlabConst n r := by
  ext y
  rw [mem_hypDeSitterDual_iff, deSitterCoordSlabConst_def, deSitterCoordSlab_def]
  constructor
  · rintro ⟨hy, hex⟩
    have hle := (exists_lorentzForm_nonneg_origin_iff hr hy.1).mp hex
    obtain ⟨s, θ, hs_eq, hy_eq⟩ := deSitter_polar_decomp hy.1
    exact ⟨θ, s, Real.sinh_nonneg_iff.mp (hs_eq.symm ▸ hy.2),
      Real.sinh_le_sinh.mp (hs_eq.symm ▸ hle), hy_eq⟩
  · rintro ⟨θ, s, hs0, hsr, rfl⟩
    have hy_cl : deSitterCoordPt s θ ∈ deSitterUpperClosure n :=
      deSitterCoordPt_mem_deSitterUpperClosure_iff.mpr hs0
    refine ⟨hy_cl, (exists_lorentzForm_nonneg_origin_iff hr hy_cl.1).mpr ?_⟩
    rw [deSitterCoordPt_def]
    exact Real.sinh_le_sinh.mpr hsr

private lemma dist_origin_lt_of_mem_interior_geodesicBall {n : ℕ} {z : HypAmbient n} {r : ℝ}
    (hr : 0 < r)
    (horig : (HyperbolicSpace.origin : HypAmbient n) ∈ interior (hypGeodesicBall z r)) :
    dist z HyperbolicSpace.origin < r := by
  have hle : dist z HyperbolicSpace.origin ≤ r := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp (interior_subset horig)
  refine lt_of_le_of_ne hle ?_
  intro heq
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ horig
  let t : ℝ := min (ε / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hε) zero_lt_one
  have ht_lt : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  set z2 : EuclideanAmbient n := (z.toHyperboloid : DeSitterAmbient n).2
  have hz2_norm : ‖z2‖ = Real.sinh r := by
    rw [norm_snd_toHyperboloid_eq_sinh_dist z, heq]
  have hz2_pos : 0 < ‖z2‖ := by
    rw [hz2_norm]; exact Real.sinh_pos_iff.mpr hr
  let θ : Metric.sphere (0 : EuclideanAmbient n) 1 :=
    ⟨-(‖z2‖⁻¹ • z2), by
      rw [mem_sphere_zero_iff_norm, norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hz2_pos.le), inv_mul_cancel₀ hz2_pos.ne']⟩
  let p : HypAmbient n :=
    (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm
      (Real.sinh t • (θ : EuclideanAmbient n))
  have hp := radial_hypPt_toHyperboloid ht_pos.le θ
  have hp_in : p ∈ hypGeodesicBall z r :=
    interior_subset (hball (Metric.mem_ball.mpr (by rw [hp.2]; exact ht_lt)))
  have hp_dist : dist p z ≤ r := by
    rw [hypGeodesicBall_def, Metric.mem_closedBall] at hp_in; exact hp_in
  have hc : (-1 : ℝ) < 0 := by norm_num
  have hcosh := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc p z
  simp only [neg_neg, Real.sqrt_one, one_mul] at hcosh
  have hlor : TauCeti.lorentzForm (p.toHyperboloid : DeSitterAmbient n)
      (z.toHyperboloid : DeSitterAmbient n) = -Real.cosh (t + r) := by
    rw [hp.1, TauCeti.lorentzForm_apply, fst_toHyperboloid_eq_cosh_dist z, heq]
    have hin : ⟪(θ : EuclideanAmbient n), z2⟫ = -Real.sinh r := by
      dsimp only [θ]
      rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, inv_mul_eq_div,
        sq, mul_div_cancel_left₀ _ hz2_pos.ne', hz2_norm]
    have hin2 : ⟪Real.sinh t • (θ : EuclideanAmbient n), z2⟫ = -Real.sinh t * Real.sinh r := by
      rw [real_inner_smul_left, hin]; ring
    change ⟪Real.sinh t • (θ : EuclideanAmbient n), z2⟫ - Real.cosh t * Real.cosh r =
      -Real.cosh (t + r)
    rw [hin2, Real.cosh_add]; ring
  rw [hlor, neg_neg] at hcosh
  have hle_cosh := Real.cosh_le_cosh.mp hcosh.symm.le
  rw [abs_of_nonneg (by positivity), abs_of_nonneg dist_nonneg] at hle_cosh
  linarith

private lemma strictMono_boost_radial_fst {n : ℕ} (z : HypAmbient n)
    (θ : Metric.sphere (0 : EuclideanAmbient n) 1) :
    StrictMono (fun t : ℝ ↦ (beltramiBoost (hypReflect z) (deSitterCoordPt t θ)).1) := by
  let d : ℝ := dist z HyperbolicSpace.origin
  let z2 : EuclideanAmbient n := (z.toHyperboloid : DeSitterAmbient n).2
  let c : ℝ := ⟪z2, (θ : EuclideanAmbient n)⟫
  have hz1 : (z.toHyperboloid : DeSitterAmbient n).1 = Real.cosh d :=
    fst_toHyperboloid_eq_cosh_dist z
  have hz2 : ‖z2‖ = Real.sinh d := norm_snd_toHyperboloid_eq_sinh_dist z
  have hc_le : |c| ≤ Real.sinh d := by
    have hcs := abs_real_inner_le_norm z2 (θ : EuclideanAmbient n)
    rwa [hz2, norm_eq_of_mem_sphere θ, mul_one] at hcs
  have hfun : (fun t : ℝ ↦ (beltramiBoost (hypReflect z) (deSitterCoordPt t θ)).1) =
      fun t : ℝ ↦ Real.cosh d * Real.sinh t - c * Real.cosh t := by
    ext t
    simp only [beltramiBoost_apply, coe_toHyperboloid_hypReflect, deSitterCoordPt_def,
      inner_neg_left, real_inner_smul_right]
    rw [hz1]
    change Real.cosh d * Real.sinh t + -(Real.cosh t * c) = _
    ring
  rw [hfun]
  refine strictMono_of_deriv_pos fun t ↦ ?_
  have hd : HasDerivAt (fun u : ℝ ↦ Real.cosh d * Real.sinh u - c * Real.cosh u)
      (Real.cosh d * Real.cosh t - c * Real.sinh t) t := by
    simpa using ((Real.hasDerivAt_sinh t).const_mul (Real.cosh d)).fun_sub
      ((Real.hasDerivAt_cosh t).const_mul c)
  rw [hd.deriv]
  have hlt_sinh_d : Real.sinh d < Real.cosh d := by
    nlinarith [Real.cosh_sq_sub_sinh_sq d, Real.cosh_pos d]
  have hlt_sinh_t : |Real.sinh t| < Real.cosh t := by
    have h1 : Real.sinh t ^ 2 < Real.cosh t ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq t]
    have h2 : |Real.sinh t| ^ 2 < Real.cosh t ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (Real.sinh t), Real.cosh_pos t]
  have hprod : |c * Real.sinh t| ≤ Real.sinh d * |Real.sinh t| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)
  have hbound : Real.sinh d * |Real.sinh t| < Real.cosh d * Real.cosh t := by
    rcases (Real.sinh_nonneg_iff.mpr (dist_nonneg (x := z)
        (y := (HyperbolicSpace.origin : HypAmbient n)))).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact mul_pos (Real.cosh_pos d) (Real.cosh_pos t)
    · exact mul_lt_mul' hlt_sinh_d.le hlt_sinh_t (abs_nonneg _) (Real.cosh_pos d)
  linarith [(abs_lt.mp (hprod.trans_lt hbound)).2]

/-- Characterization of the upper graph of the bounded de Sitter polar dual of a hyperbolic
geodesic ball `hypGeodesicBall z r` containing `origin` in its interior (`0 < r`). -/
theorem hypDeSitterDual_geodesicBall {n : ℕ} {z : HypAmbient n} {r : ℝ} (hr : 0 < r)
    (horig : (HyperbolicSpace.origin : HypAmbient n) ∈ interior (hypGeodesicBall z r)) :
    deSitterUpperGraph (deSitterRadialHeight (hypDeSitterDual (hypGeodesicBall z r))) =
      beltramiBoost z '' deSitterCoordSlice n r := by
  have hd_lt : dist z HyperbolicSpace.origin < r :=
    dist_origin_lt_of_mem_interior_geodesicBall hr horig
  let d : ℝ := dist z HyperbolicSpace.origin
  let z2 : EuclideanAmbient n := (z.toHyperboloid : DeSitterAmbient n).2
  have hz1 : (z.toHyperboloid : DeSitterAmbient n).1 = Real.cosh d :=
    fst_toHyperboloid_eq_cosh_dist z
  have hz2 : ‖z2‖ = Real.sinh d := norm_snd_toHyperboloid_eq_sinh_dist z
  have hheight_eq : ∀ (θ : Metric.sphere (0 : EuclideanAmbient n) 1),
      ∃ t₀ : ℝ, 0 < t₀ ∧
        deSitterRadialHeight (hypDeSitterDual (hypGeodesicBall z r)) θ = t₀ ∧
        (beltramiBoost (hypReflect z) (deSitterCoordPt t₀ θ)).1 = Real.sinh r := by
    intro θ
    let g : ℝ → ℝ := fun t ↦ (beltramiBoost (hypReflect z) (deSitterCoordPt t θ)).1
    have hg_mono : StrictMono g := strictMono_boost_radial_fst z θ
    have hc_abs : |⟪z2, (θ : EuclideanAmbient n)⟫| ≤ Real.sinh d := by
      have hcs := abs_real_inner_le_norm z2 (θ : EuclideanAmbient n)
      rwa [hz2, norm_eq_of_mem_sphere θ, mul_one] at hcs
    have hg_eq : ∀ t : ℝ,
        g t = Real.cosh d * Real.sinh t - ⟪z2, (θ : EuclideanAmbient n)⟫ * Real.cosh t := by
      intro t
      simp only [g, beltramiBoost_apply, coe_toHyperboloid_hypReflect, deSitterCoordPt_def,
        inner_neg_left, real_inner_smul_right, hz1]
      change Real.cosh d * Real.sinh t + -(Real.cosh t * ⟪z2, (θ : EuclideanAmbient n)⟫) = _
      ring
    have hg_cont : Continuous g := by
      rw [show g = fun t ↦
          Real.cosh d * Real.sinh t - ⟪z2, (θ : EuclideanAmbient n)⟫ * Real.cosh t from
        funext hg_eq]
      fun_prop
    have hg0 : g 0 < Real.sinh r := by
      rw [hg_eq 0, Real.sinh_zero, mul_zero, zero_sub, Real.cosh_zero, mul_one]
      have hle1 : -⟪z2, (θ : EuclideanAmbient n)⟫ ≤ Real.sinh d :=
        neg_le.mp (abs_le.mp hc_abs).1
      exact hle1.trans_lt (Real.sinh_strictMono hd_lt)
    let T : ℝ := r + d + 1
    have hT0 : 0 ≤ T := by positivity
    have hgT : Real.sinh r < g T := by
      rw [hg_eq T]
      have h1 : ⟪z2, (θ : EuclideanAmbient n)⟫ * Real.cosh T ≤ Real.sinh d * Real.cosh T :=
        mul_le_mul_of_nonneg_right (abs_le.mp hc_abs).2 (Real.cosh_pos T).le
      have h2 : Real.sinh (T - d) ≤
          Real.cosh d * Real.sinh T - ⟪z2, (θ : EuclideanAmbient n)⟫ * Real.cosh T := by
        rw [Real.sinh_sub]; linarith
      have h3 : Real.sinh r < Real.sinh (T - d) :=
        Real.sinh_strictMono (by dsimp only [T]; linarith)
      linarith
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc hT0 hg_cont.continuousOn
      ⟨hg0.le, hgT.le⟩
    have ht₀_pos : 0 < t₀ := by
      refine lt_of_le_of_ne ht₀_mem.1 ?_
      intro h0
      rw [← h0] at ht₀_eq
      linarith
    have hset : {t : ℝ | 0 ≤ t ∧ deSitterCoordPt t θ ∈ hypDeSitterDual (hypGeodesicBall z r)} =
        Icc 0 t₀ := by
      ext t
      simp only [mem_ofPred_eq, mem_hypDeSitterDual_iff, mem_Icc]
      constructor
      · rintro ⟨ht0, _, x, hx, hlor⟩
        refine ⟨ht0, ?_⟩
        let x' : HypAmbient n := (beltramiBoostHyp z).symm x
        have hx' : x' ∈ hypGeodesicBall (HyperbolicSpace.origin : HypAmbient n) r := by
          rw [← beltramiBoostHyp_image_geodesicBall_origin z r] at hx
          rcases hx with ⟨q, hq, hqx⟩
          have hqx' : q = x' := by
            dsimp only [x']; rw [← hqx]; exact ((beltramiBoostHyp z).symm_apply_apply q).symm
          exact hqx' ▸ hq
        have hx'_coe : (x'.toHyperboloid : DeSitterAmbient n) =
            beltramiBoost (hypReflect z) (x.toHyperboloid : DeSitterAmbient n) :=
          coe_toHyperboloid_symm_beltramiBoostHyp z x
        have hlor' : 0 ≤ TauCeti.lorentzForm (x'.toHyperboloid : DeSitterAmbient n)
            (beltramiBoost (hypReflect z) (deSitterCoordPt t θ)) := by
          rw [hx'_coe, lorentzForm_beltramiBoost]; exact hlor
        have hy'_mem : beltramiBoost (hypReflect z) (deSitterCoordPt t θ) ∈
            deSitterSpace (EuclideanAmbient n) :=
          (beltramiBoost_mem_deSitterSpace_iff _ _).mpr (deSitterCoordPt_mem_deSitterSpace t θ)
        have hle_sinh := (exists_lorentzForm_nonneg_origin_iff hr.le hy'_mem).mp ⟨x', hx', hlor'⟩
        change g t ≤ Real.sinh r at hle_sinh
        rw [← ht₀_eq] at hle_sinh
        exact hg_mono.le_iff_le.mp hle_sinh
      · rintro ⟨ht0, htt₀⟩
        refine ⟨ht0, deSitterCoordPt_mem_deSitterUpperClosure_iff.mpr ht0, ?_⟩
        have hy'_mem : beltramiBoost (hypReflect z) (deSitterCoordPt t θ) ∈
            deSitterSpace (EuclideanAmbient n) :=
          (beltramiBoost_mem_deSitterSpace_iff _ _).mpr (deSitterCoordPt_mem_deSitterSpace t θ)
        have hle_sinh : (beltramiBoost (hypReflect z) (deSitterCoordPt t θ)).1 ≤ Real.sinh r := by
          change g t ≤ Real.sinh r
          rw [← ht₀_eq]
          exact hg_mono.le_iff_le.mpr htt₀
        obtain ⟨x', hx', hlor'⟩ :=
          (exists_lorentzForm_nonneg_origin_iff hr.le hy'_mem).mpr hle_sinh
        refine ⟨beltramiBoostHyp z x', ?_, ?_⟩
        · rw [← beltramiBoostHyp_image_geodesicBall_origin z r]
          exact mem_image_of_mem _ hx'
        · rw [coe_toHyperboloid_beltramiBoostHyp, ← lorentzForm_beltramiBoost (hypReflect z),
            beltramiBoost_hypReflect_apply]
          exact hlor'
    refine ⟨t₀, ht₀_pos, ?_, ht₀_eq⟩
    rw [deSitterRadialHeight_def, hset, csSup_Icc ht₀_pos.le]
  ext y
  constructor
  · intro hy
    rw [deSitterUpperGraph_def] at hy
    rcases hy with ⟨θ, rfl⟩
    obtain ⟨t₀, _, ht₀_eq, hfst⟩ := hheight_eq θ
    rw [ht₀_eq]
    let y' : DeSitterAmbient n := beltramiBoost (hypReflect z) (deSitterCoordPt t₀ θ)
    have hy'_mem : y' ∈ deSitterSpace (EuclideanAmbient n) :=
      (beltramiBoost_mem_deSitterSpace_iff _ _).mpr (deSitterCoordPt_mem_deSitterSpace t₀ θ)
    have hy'_slice : y' ∈ deSitterCoordSlice n r := by
      have hnorm : ‖y'.2‖ = Real.cosh r := by
        have hsq := norm_snd_sq_eq_one_add_fst_sq hy'_mem
        rw [show y'.1 = Real.sinh r from hfst, show 1 + Real.sinh r ^ 2 = Real.cosh r ^ 2 by
          linarith [Real.cosh_sq_sub_sinh_sq r]] at hsq
        rw [← Real.sqrt_sq (norm_nonneg y'.2), hsq, Real.sqrt_sq (Real.cosh_pos r).le]
      let θ' : Metric.sphere (0 : EuclideanAmbient n) 1 :=
        ⟨(Real.cosh r)⁻¹ • y'.2, by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos r).le),
            hnorm, inv_mul_cancel₀ (Real.cosh_pos r).ne']⟩
      refine ⟨θ', ?_⟩
      rw [deSitterCoordPt_def]
      refine Prod.ext hfst ?_
      change y'.2 = Real.cosh r • ((Real.cosh r)⁻¹ • y'.2)
      rw [smul_smul, mul_inv_cancel₀ (Real.cosh_pos r).ne', one_smul]
    refine ⟨y', hy'_slice, ?_⟩
    exact beltramiBoost_apply_hypReflect z (deSitterCoordPt t₀ θ)
  · rintro ⟨y', ⟨θ', rfl⟩, rfl⟩
    have hy'_mem : deSitterCoordPt r θ' ∈ deSitterSpace (EuclideanAmbient n) :=
      deSitterCoordPt_mem_deSitterSpace r θ'
    have hy_mem : beltramiBoost z (deSitterCoordPt r θ') ∈
        deSitterSpace (EuclideanAmbient n) :=
      (beltramiBoost_mem_deSitterSpace_iff z _).mpr hy'_mem
    obtain ⟨t, θ, _, hy_eq⟩ := deSitter_polar_decomp hy_mem
    obtain ⟨t₀, _, ht₀_eq, hfst⟩ := hheight_eq θ
    have ht_eq : t = t₀ := by
      have hg_eq : (beltramiBoost (hypReflect z) (deSitterCoordPt t θ)).1 =
          (beltramiBoost (hypReflect z) (deSitterCoordPt t₀ θ)).1 := by
        rw [← hy_eq, beltramiBoost_hypReflect_apply, deSitterCoordPt_def, hfst]
      exact (strictMono_boost_radial_fst z θ).injective hg_eq
    rw [deSitterUpperGraph_def]
    exact ⟨θ, by rw [ht₀_eq, ← ht_eq, hy_eq]⟩

/-- The hyperbolic dual body of a de Sitter domain whose upper graph is a `beltramiBoost z`
image of `deSitterCoordSlice n s` (`s > 0`) equals the hyperbolic geodesic ball
`hypGeodesicBall z s`. -/
theorem deSitterHypDual_of_isIsometricSlice {n : ℕ} (z : HypAmbient n) {s : ℝ}
    (hs : 0 < s) {K : Set (DeSitterAmbient n)}
    (hgr : deSitterUpperGraph (deSitterRadialHeight K) =
      beltramiBoost z '' deSitterCoordSlice n s) :
    deSitterHypDual K = hypGeodesicBall z s := by
  ext x
  rw [mem_deSitterHypDual_iff, hgr]
  have hiff : (∀ y ∈ beltramiBoost z '' deSitterCoordSlice n s,
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) y ≤ 0) ↔
      ∀ y' ∈ deSitterCoordSlice n s,
        TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (beltramiBoost z y') ≤ 0 := by
    constructor
    · intro h y' hy'
      exact h _ (mem_image_of_mem _ hy')
    · rintro h y ⟨y', hy', rfl⟩
      exact h y' hy'
  rw [hiff]
  let x' : HypAmbient n := (beltramiBoostHyp z).symm x
  have hx'_coe : (x'.toHyperboloid : DeSitterAmbient n) =
      beltramiBoost (hypReflect z) (x.toHyperboloid : DeSitterAmbient n) :=
    coe_toHyperboloid_symm_beltramiBoostHyp z x
  have hlor_iff : (∀ y' ∈ deSitterCoordSlice n s,
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (beltramiBoost z y') ≤ 0) ↔
      ∀ y' ∈ deSitterCoordSlice n s,
        TauCeti.lorentzForm (x'.toHyperboloid : DeSitterAmbient n) y' ≤ 0 := by
    refine forall₂_congr fun y' _ ↦ ?_
    rw [hx'_coe, ← lorentzForm_beltramiBoost (hypReflect z) (x.toHyperboloid : DeSitterAmbient n),
      beltramiBoost_hypReflect_apply]
  have hx_ball : x ∈ hypGeodesicBall z s ↔ x' ∈ hypGeodesicBall HyperbolicSpace.origin s := by
    rw [← beltramiBoostHyp_image_geodesicBall_origin z s]
    constructor
    · rintro ⟨q, hq, hqx⟩
      have hqx' : q = x' := by
        dsimp only [x']; rw [← hqx]; exact ((beltramiBoostHyp z).symm_apply_apply q).symm
      exact hqx' ▸ hq
    · intro hx'
      exact ⟨x', hx', (beltramiBoostHyp z).apply_symm_apply x⟩
  rw [hlor_iff, hx_ball]
  let d : ℝ := dist x' HyperbolicSpace.origin
  have hfst : (x'.toHyperboloid : DeSitterAmbient n).1 = Real.cosh d :=
    fst_toHyperboloid_eq_cosh_dist x'
  have hsnd : ‖(x'.toHyperboloid : DeSitterAmbient n).2‖ = Real.sinh d :=
    norm_snd_toHyperboloid_eq_sinh_dist x'
  rw [hypGeodesicBall_def, Metric.mem_closedBall]
  constructor
  · intro h
    by_cases h0 : (x'.toHyperboloid : DeSitterAmbient n).2 = 0
    · have hd0 : Real.sinh d = 0 := by rw [← hsnd, h0, norm_zero]
      have hd_eq : d = 0 := Real.sinh_eq_zero.mp hd0
      change d ≤ s
      linarith
    · have hnorm_pos : 0 < ‖(x'.toHyperboloid : DeSitterAmbient n).2‖ := norm_pos_iff.mpr h0
      let θ : Metric.sphere (0 : EuclideanAmbient n) 1 :=
        ⟨‖(x'.toHyperboloid : DeSitterAmbient n).2‖⁻¹ •
            (x'.toHyperboloid : DeSitterAmbient n).2, by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
            inv_mul_cancel₀ hnorm_pos.ne']⟩
      have hθ := h (deSitterCoordPt s θ) ⟨θ, rfl⟩
      rw [deSitterCoordPt_def, TauCeti.lorentzForm_apply, hfst, real_inner_smul_right] at hθ
      have hin : ⟪(x'.toHyperboloid : DeSitterAmbient n).2, (θ : EuclideanAmbient n)⟫ =
          Real.sinh d := by
        dsimp only [θ]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
          mul_div_cancel_left₀ _ hnorm_pos.ne', hsnd]
      rw [hin] at hθ
      have hsinh_le : Real.sinh (d - s) ≤ 0 := by
        rw [Real.sinh_sub]
        change Real.cosh s * Real.sinh d - Real.cosh d * Real.sinh s ≤ 0 at hθ
        linarith
      have hds : d - s ≤ 0 := Real.sinh_nonpos_iff.mp hsinh_le
      change d ≤ s
      linarith
  · rintro hd y' ⟨θ, hy'⟩
    rw [hy', deSitterCoordPt_def, TauCeti.lorentzForm_apply, hfst, real_inner_smul_right]
    have hin : ⟪(x'.toHyperboloid : DeSitterAmbient n).2, (θ : EuclideanAmbient n)⟫ ≤
        Real.sinh d := by
      have hcs := real_inner_le_norm (x'.toHyperboloid : DeSitterAmbient n).2
        (θ : EuclideanAmbient n)
      rwa [hsnd, norm_eq_of_mem_sphere θ, mul_one] at hcs
    have hsinh_le : Real.sinh (d - s) ≤ 0 := Real.sinh_nonpos_iff.mpr (sub_nonpos.mpr hd)
    rw [Real.sinh_sub] at hsinh_le
    nlinarith [(Real.cosh_pos s).le]

end SpaceForm
