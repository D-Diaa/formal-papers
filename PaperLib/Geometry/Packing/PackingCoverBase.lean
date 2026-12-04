module

public import PaperLib.Geometry.Packing.PackingRegionCovering

/-!
# Base Point and Local Segment Tools for Developing Packing Covering Multiplicity

Constructs a base point `z₀ ∈ unitDisk \ packingSkeleton M d_out c` with
`coverCount M d_out c z₀ = 1` for any developing circle packing `(c, r)` of a finite triangulation
with boundary `(M, d_out)`, and establishes the 1D local constancy lemma, generic parabola
line-avoidance lemma, and open-segment boundary disjointness lemmas used in `PackingCoverCount`.
-/

public section

namespace PaperLib.CirclePacking

open Equiv Equiv.Perm PlanarPacking

section BasePoint

lemma exists_dart_of_fst {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) (v : V) :
    ∃ d : G.Dart, d.fst = v := by
  let _ := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hdeg : 2 ≤ G.degree v := hT.isVertexConnected_two.two_le_degree_of_two v
  have hne : (G.neighborFinset v).Nonempty :=
    Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega)
  obtain ⟨w, hw⟩ := hne
  exact ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩, rfl⟩

lemma facePerm_ne_self {V : Type*} {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (e : G.Dart) : M.facePerm e ≠ e := by
  intro h
  have hfst : (M.facePerm e).fst = e.fst := congrArg (fun d : G.Dart ↦ d.fst) h
  rw [M.facePerm_fst] at hfst
  exact G.ne_of_adj e.adj hfst.symm

lemma facePerm_sq_ne_self {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) (e : G.Dart) :
    M.facePerm (M.facePerm e) ≠ e := by
  let _ := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  intro h
  have h1 : (M.facePerm e).fst = e.snd := M.facePerm_fst e
  have h2 : (M.facePerm e).snd = e.fst := by
    have := congrArg (fun d : G.Dart ↦ d.fst) h
    rwa [M.facePerm_fst] at this
  have hsymm : M.facePerm e = e.symm := SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
  have hfix : M.rot e.symm = e.symm := by
    have hfp : M.facePerm e = M.rot e.symm := by simp [SimpleGraph.PlanarMap.facePerm_def]
    rw [← hfp, hsymm]
  have hinv_fix : M.rot⁻¹ e.symm = e.symm := (M.rot.eq_symm_apply.mpr hfix).symm
  have hall : ∀ d : G.Dart, d.fst = e.snd → d = e.symm := by
    intro d hd
    obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq e.symm d hd.symm
    have hpow : ∀ n : ℤ, (M.rot ^ n) e.symm = e.symm := fun n ↦
      Int.induction_on n (by simp)
        (fun _ ih ↦ by rw [zpow_add_one, Perm.mul_apply, hfix, ih])
        (fun _ ih ↦ by rw [zpow_sub_one, Perm.mul_apply, hinv_fix, ih])
    rw [← hk, hpow k]
  have hdeg : 2 ≤ G.degree e.snd := hT.isVertexConnected_two.two_le_degree_of_two e.snd
  have hcard : 1 < (G.neighborFinset e.snd).card := by
    rw [G.card_neighborFinset_eq_degree]; omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hcard
  have hd1 := hall ⟨(e.snd, w₁), (G.mem_neighborFinset _ _).mp hw₁⟩ rfl
  have hd2 := hall ⟨(e.snd, w₂), (G.mem_neighborFinset _ _).mp hw₂⟩ rfl
  exact hne (congrArg (fun d : G.Dart ↦ d.snd) (hd1.trans hd2.symm))

private lemma exp_div_unitDir_of_ccwAngle {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hnu : ‖u‖ = 1) (hnv : ‖v‖ = 1) :
    v / u = Complex.exp ((ccwAngle u v : ℝ) * Complex.I) := by
  have h := unitDir_div_eq_exp_ccwAngle hu hv
  have hu' : unitDir u = u := by simp [unitDir_def, hu, hnu]
  have hv' : unitDir v = v := by simp [unitDir_def, hv, hnv]
  rwa [hu', hv'] at h

private lemma norm_exp_ofReal_mul_I (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
  simp

private lemma cross2_of_exp_angle {u v : ℂ} {θ : ℝ} (hu : ‖u‖ = 1)
    (hdiv : v = u * Complex.exp ((θ : ℂ) * Complex.I)) :
    cross2 u v = Real.sin θ := by
  have h1 : starRingEnd ℂ u * u = 1 := by
    rw [Complex.conj_mul', hu]; norm_num
  have hmul : starRingEnd ℂ u * v = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [hdiv, ← mul_assoc, h1, one_mul]
  rw [cross2_def, hmul, Complex.exp_ofReal_mul_I_im]

private lemma cross2_openCap_edge_formula (a b t : ℝ) (w₀ w₁ u : ℂ) :
    cross2 (((a : ℝ) : ℂ) * w₀ - ((b : ℝ) : ℂ) * w₁)
        (((t : ℝ) : ℂ) * u - ((b : ℝ) : ℂ) * w₁) =
      t * (a * cross2 w₀ u - b * cross2 w₁ u) - a * b * cross2 w₀ w₁ := by
  simp only [cross2_expand, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma exists_lt_one_not_mem_openCap_of_angle_lt {V : Type*} {G : SimpleGraph V}
    {c : V → ℂ} {e : G.Dart} {u_mid : ℂ}
    (hc0 : c e.fst ≠ 0) (hc1 : c e.snd ≠ 0) (ha1 : ‖c e.fst‖ < 1) (hb1 : ‖c e.snd‖ < 1)
    (hu_mid_norm : ‖u_mid‖ = 1)
    (hφ_pos : 0 < ccwAngle (unitDir (c e.fst)) (unitDir (c e.snd)))
    (hφ_lt_ψ : ccwAngle (unitDir (c e.fst)) (unitDir (c e.snd)) <
      ccwAngle (unitDir (c e.fst)) u_mid) :
    ∃ t_e : ℝ, t_e < 1 ∧
      ∀ t : ℝ, t_e < t → t < 1 → ((t : ℝ) : ℂ) * u_mid ∉ openCap c e := by
  set w₀ := unitDir (c e.fst)
  set w₁ := unitDir (c e.snd)
  set φ := ccwAngle w₀ w₁
  set ψ := ccwAngle w₀ u_mid
  set a := ‖c e.fst‖
  set b := ‖c e.snd‖
  have ha : 0 < a := norm_pos_iff.mpr hc0
  have hb : 0 < b := norm_pos_iff.mpr hc1
  have hw0_norm : ‖w₀‖ = 1 := norm_unitDir (c e.fst)
  have hw1_norm : ‖w₁‖ = 1 := norm_unitDir (c e.snd)
  have hw0_ne : w₀ ≠ 0 := unitDir_ne_zero (c e.fst)
  have hw1_ne : w₁ ≠ 0 := unitDir_ne_zero (c e.snd)
  have hu_ne : u_mid ≠ 0 := by intro h; simp [h] at hu_mid_norm
  have hca : c e.fst = ((a : ℝ) : ℂ) * w₀ := (mul_unitDir_eq_self (c e.fst)).symm
  have hcb : c e.snd = ((b : ℝ) : ℂ) * w₁ := (mul_unitDir_eq_self (c e.snd)).symm
  have hψ_lt : ψ < 2 * Real.pi := ccwAngle_lt_two_pi w₀ u_mid
  have hw1_eq : w₁ = w₀ * Complex.exp ((φ : ℂ) * Complex.I) := by
    have h := exp_div_unitDir_of_ccwAngle hw0_ne hw1_ne hw0_norm hw1_norm
    exact ((div_eq_iff hw0_ne).mp h).trans (mul_comm _ _)
  have hum_eq : u_mid = w₀ * Complex.exp ((ψ : ℂ) * Complex.I) := by
    have h := exp_div_unitDir_of_ccwAngle hw0_ne hu_ne hw0_norm hu_mid_norm
    exact ((div_eq_iff hw0_ne).mp h).trans (mul_comm _ _)
  have hum_eq1 : u_mid = w₁ * Complex.exp (((ψ - φ : ℝ) : ℂ) * Complex.I) := by
    rw [hw1_eq, mul_assoc, ← Complex.exp_add, hum_eq]
    congr 2; push_cast; ring
  have hsin_φ : cross2 w₀ w₁ = Real.sin φ := cross2_of_exp_angle hw0_norm hw1_eq
  have hsin_ψ : cross2 w₀ u_mid = Real.sin ψ := cross2_of_exp_angle hw0_norm hum_eq
  have hsin_diff : cross2 w₁ u_mid = Real.sin (ψ - φ) := cross2_of_exp_angle hw1_norm hum_eq1
  by_cases hlt : φ < Real.pi
  · refine ⟨0, by norm_num, fun t ht0 _ hmem ↦ ?_⟩
    rw [openCap_def] at hmem; dsimp only at hmem
    have hlt' : ccwAngle (unitDir (c e.fst)) (unitDir (c e.snd)) < Real.pi := hlt
    simp only [hlt', ↓reduceIte] at hmem
    have h0 : 0 < t * Real.sin ψ := by
      have h := (isPosOrientedTriple_iff_cross2 0 w₀ (((t : ℝ) : ℂ) * u_mid)).mp hmem.2.2.1
      simpa only [sub_zero, cross2_smul_right, hsin_ψ] using h
    have h1 : 0 < -(t * Real.sin (ψ - φ)) := by
      have h := (isPosOrientedTriple_iff_cross2 0 (((t : ℝ) : ℂ) * u_mid) w₁).mp hmem.2.2.2
      simp only [sub_zero] at h
      rw [cross2_anticomm, cross2_smul_right, hsin_diff] at h
      linarith
    have hsinψ_pos : 0 < Real.sin ψ := pos_of_mul_pos_right h0 ht0.le
    have hψ_lt_pi : ψ < Real.pi := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with hpi | hgt
      · rw [← hpi] at hsinψ_pos; simp at hsinψ_pos
      · linarith [sin_neg_of_pi_lt_of_lt_two_pi hgt hψ_lt]
    have hsd_pos : 0 < Real.sin (ψ - φ) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hφ_lt_ψ) (by linarith)
    nlinarith
  · by_cases heq : φ = Real.pi
    · refine ⟨0, by norm_num, fun t ht0 _ hmem ↦ ?_⟩
      rw [openCap_def] at hmem; dsimp only at hmem
      have heq' : ccwAngle (unitDir (c e.fst)) (unitDir (c e.snd)) = Real.pi := heq
      simp only [heq', lt_irrefl, ↓reduceIte] at hmem
      have hw1_neg : w₁ = -w₀ := unitDir_eq_neg_of_ccwAngle_eq_pi (c e.fst) (c e.snd) heq
      have hpos := (isPosOrientedTriple_iff_cross2 (c e.snd) (c e.fst)
        (((t : ℝ) : ℂ) * u_mid)).mp hmem.2
      rw [hca, hcb, hw1_neg, openCap_cross2_edge_pi, cross2_smul_right, hsin_ψ] at hpos
      have hsinψ_neg : Real.sin ψ < 0 :=
        sin_neg_of_pi_lt_of_lt_two_pi (heq ▸ hφ_lt_ψ) hψ_lt
      nlinarith [mul_neg_of_pos_of_neg ht0 hsinψ_neg]
    · have hgt : Real.pi < φ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      set α := 2 * Real.pi - ψ
      set β := ψ - φ
      have hα_pos : 0 < α := by linarith
      have hα_lt : α < Real.pi := by linarith
      have hβ_pos : 0 < β := by linarith
      have hβ_lt : β < Real.pi := by linarith
      have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
      have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
      have hsinψ_eq : Real.sin ψ = -Real.sin α := by
        have : ψ = 2 * Real.pi - α := by ring
        rw [this, Real.sin_two_pi_sub]
      have hsinφ_eq : Real.sin φ = -Real.sin (α + β) := by
        have : φ = 2 * Real.pi - (α + β) := by ring
        rw [this, Real.sin_two_pi_sub]
      have hsin_sum_le : Real.sin (α + β) ≤ Real.sin α + Real.sin β := by
        rw [Real.sin_add]
        have hcα : Real.cos α ≤ 1 := Real.cos_le_one α
        have hcβ : Real.cos β ≤ 1 := Real.cos_le_one β
        nlinarith
      have hdenom_pos : 0 < a * Real.sin α + b * Real.sin β := by positivity
      have hnum_lt : a * b * Real.sin (α + β) < a * Real.sin α + b * Real.sin β := by
        have h1 : a * b * Real.sin α < a * Real.sin α := by nlinarith [mul_pos ha hsα]
        have h2 : a * b * Real.sin β < b * Real.sin β := by nlinarith [mul_pos hb hsβ]
        have h3 : a * b * Real.sin (α + β) ≤ a * b * (Real.sin α + Real.sin β) :=
          mul_le_mul_of_nonneg_left hsin_sum_le (mul_pos ha hb).le
        linarith
      set t_e := max 0 ((a * b * Real.sin (α + β)) / (a * Real.sin α + b * Real.sin β))
      have ht_e_lt : t_e < 1 := max_lt (by norm_num) ((div_lt_one hdenom_pos).mpr hnum_lt)
      refine ⟨t_e, ht_e_lt, fun t htt _ hmem ↦ ?_⟩
      have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) htt
      have htr : (a * b * Real.sin (α + β)) / (a * Real.sin α + b * Real.sin β) < t :=
        lt_of_le_of_lt (le_max_right _ _) htt
      rw [openCap_def] at hmem; dsimp only at hmem
      have hlt' : ¬ ccwAngle (unitDir (c e.fst)) (unitDir (c e.snd)) < Real.pi := hlt
      have heq' : ccwAngle (unitDir (c e.fst)) (unitDir (c e.snd)) ≠ Real.pi := heq
      simp only [hlt', heq', ↓reduceIte] at hmem
      rcases hmem.2 with he | h0 | h1
      · have hpos := (isPosOrientedTriple_iff_cross2 (c e.snd) (c e.fst)
          (((t : ℝ) : ℂ) * u_mid)).mp he
        rw [hca, hcb, cross2_openCap_edge_formula, hsin_ψ, hsin_diff, hsin_φ,
          hsinψ_eq, hsinφ_eq] at hpos
        have hmul_lt := (div_lt_iff₀ hdenom_pos).mp htr
        linarith
      · have hpos := (isPosOrientedTriple_iff_cross2 0 w₀ (((t : ℝ) : ℂ) * u_mid)).mp h0
        simp only [sub_zero, cross2_smul_right, hsin_ψ, hsinψ_eq] at hpos
        nlinarith
      · have hpos := (isPosOrientedTriple_iff_cross2 0 (((t : ℝ) : ℂ) * u_mid) w₁).mp h1
        simp only [sub_zero] at hpos
        rw [cross2_anticomm, cross2_smul_right, hsin_diff] at hpos
        nlinarith

/-- Base-point lemma: there exists `z₀ ∈ unitDisk \ packingSkeleton M d_out c` with
`coverCount M d_out c z₀ = 1`. -/
lemma exists_basePoint_coverCount_eq_one {V : Type*} [Finite V] {G : SimpleGraph V}
    [Fintype G.Dart] {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi) :
    ∃ z₀ ∈ unitDisk, z₀ ∉ packingSkeleton M d_out c ∧
      coverCount M d_out c z₀ = 1 := by
  classical
  cases nonempty_fintype V
  obtain ⟨horient, hc_ne0, hu_inj⟩ :=
    respectsPlanarMapOrientation_of_isDevelopingPacking hT hdev hs_outer hs_sum
  have hc_lt1 : ∀ v : V, ‖c v‖ < 1 := fun v ↦ by
    linarith [hdev.r_pos v, hdev.norm_add_r_le_one v]
  set e₀ := d_out
  set u₀ := unitDir (c e₀.fst)
  set u₁ := unitDir (c e₀.snd)
  have hu0_norm : ‖u₀‖ = 1 := norm_unitDir (c e₀.fst)
  have hu1_norm : ‖u₁‖ = 1 := norm_unitDir (c e₀.snd)
  have hu0_ne : u₀ ≠ 0 := unitDir_ne_zero (c e₀.fst)
  have hu1_ne : u₁ ≠ 0 := unitDir_ne_zero (c e₀.snd)
  have hsf_fp : ∀ e : G.Dart, M.SameFace d_out e → M.SameFace d_out (M.facePerm e) :=
    fun _ he ↦ he.trans ⟨1, by simp⟩
  have he0_sf : M.SameFace d_out e₀ := Perm.SameCycle.refl _ _
  have hu_ne_of_outer : ∀ e : G.Dart, M.SameFace d_out e →
      unitDir (c e.fst) ≠ unitDir (c e.snd) := by
    intro e he heq
    have hsf1 : M.SameFace d_out (M.facePerm e) := hsf_fp e he
    rw [← M.facePerm_fst e] at heq
    exact facePerm_ne_self M e (hu_inj he hsf1 heq).symm
  set φ₀ := ccwAngle u₀ u₁
  have hφ0_pos : 0 < φ₀ := by
    refine lt_of_le_of_ne (ccwAngle_nonneg u₀ u₁) (fun h0 ↦ hu_ne_of_outer e₀ he0_sf ?_)
    have h := (ccwAngle_eq_zero_iff_unitDir_eq hu0_ne hu1_ne).mp h0.symm
    simpa only [u₀, u₁, unitDir_unitDir] using h
  have hφ0_lt : φ₀ < 2 * Real.pi := ccwAngle_lt_two_pi u₀ u₁
  set u_mid : ℂ := u₀ * Complex.exp (((φ₀ / 2 : ℝ) : ℂ) * Complex.I)
  have hum_norm : ‖u_mid‖ = 1 := by
    simp only [u_mid, norm_mul, hu0_norm, norm_exp_ofReal_mul_I, mul_one]
  have hum_ne : u_mid ≠ 0 := by intro h; simp [h] at hum_norm
  have hu1_eq : u₁ = u₀ * Complex.exp ((φ₀ : ℂ) * Complex.I) := by
    have h := exp_div_unitDir_of_ccwAngle hu0_ne hu1_ne hu0_norm hu1_norm
    exact ((div_eq_iff hu0_ne).mp h).trans (mul_comm _ _)
  have hum_eq_u1 : u₁ = u_mid * Complex.exp (((φ₀ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [hu1_eq, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hccw_u0_um : ccwAngle u₀ u_mid = φ₀ / 2 := by
    apply ccwAngle_eq_of_exp_eq hu0_ne hum_ne (by linarith) (by linarith)
    have h1 : unitDir u₀ = u₀ := by simp [unitDir_def, hu0_ne, hu0_norm]
    have h2 : unitDir u_mid = u_mid := by simp [unitDir_def, hum_ne, hum_norm]
    rw [h1, h2, mul_div_cancel_left₀ _ hu0_ne]
  -- Angle inequality for every outer dart `e ≠ e₀`
  have hangle_other : ∀ e : G.Dart, M.SameFace d_out e → e ≠ e₀ →
      ccwAngle (unitDir (c e.fst)) (unitDir (c e.snd)) <
        ccwAngle (unitDir (c e.fst)) u_mid := by
    intro e he hne0
    set w₀ := unitDir (c e.fst)
    set w₁ := unitDir (c e.snd)
    have hw0_norm : ‖w₀‖ = 1 := norm_unitDir (c e.fst)
    have hw0_ne : w₀ ≠ 0 := unitDir_ne_zero (c e.fst)
    by_cases h1 : e = M.facePerm e₀
    · have hw0_eq : w₀ = u₁ := by dsimp only [w₀, u₁]; rw [h1, M.facePerm_fst]
      have hfp_ne : M.facePerm e ≠ e₀ := by rw [h1]; exact facePerm_sq_ne_self hT e₀
      have hlt_u0 : ccwAngle w₀ w₁ < ccwAngle w₀ u₀ := by
        have := horient.outer_ccw he he0_sf hne0.symm hfp_ne.symm
        rwa [M.facePerm_fst] at this
      have hccw_u1_u0 : ccwAngle u₁ u₀ = 2 * Real.pi - φ₀ :=
        ccwAngle_rev_eq hu0_ne hu1_ne (by
          rw [unitDir_unitDir, unitDir_unitDir]; exact hu_ne_of_outer e₀ he0_sf)
      have hccw_u1_um : ccwAngle u₁ u_mid = 2 * Real.pi - φ₀ / 2 := by
        apply ccwAngle_eq_of_exp_eq hu1_ne hum_ne (by linarith) (by linarith)
        have h1' : unitDir u₁ = u₁ := by simp [unitDir_def, hu1_ne, hu1_norm]
        have h2' : unitDir u_mid = u_mid := by simp [unitDir_def, hum_ne, hum_norm]
        rw [h1', h2', hum_eq_u1, div_mul_eq_div_div, div_self hum_ne, one_div]
        have h2pi : Complex.exp ((2 * Real.pi : ℂ) * Complex.I) = 1 := Complex.exp_two_pi_mul_I
        calc (Complex.exp (((φ₀ / 2 : ℝ) : ℂ) * Complex.I))⁻¹
            = Complex.exp (-(((φ₀ / 2 : ℝ) : ℂ) * Complex.I)) *
                Complex.exp ((2 * Real.pi : ℂ) * Complex.I) := by
              rw [h2pi, mul_one, Complex.exp_neg]
          _ = Complex.exp (((2 * Real.pi - φ₀ / 2 : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hw0_eq] at hlt_u0 ⊢
      linarith
    · have hgt_φ0 : φ₀ < ccwAngle u₀ w₀ := by
        have := horient.outer_ccw he0_sf he hne0 h1
        rwa [M.facePerm_fst] at this
      have hw0_ne_u0 : w₀ ≠ u₀ := fun h ↦ hne0 (hu_inj he he0_sf h)
      have hrev : ccwAngle w₀ u₀ = 2 * Real.pi - ccwAngle u₀ w₀ :=
        ccwAngle_rev_eq hu0_ne hw0_ne (by
          rw [unitDir_unitDir, unitDir_unitDir]; exact hw0_ne_u0.symm)
      have hsum_lt : ccwAngle w₀ u₀ + φ₀ / 2 < 2 * Real.pi := by linarith
      have hccw_w0_um : ccwAngle w₀ u_mid = ccwAngle w₀ u₀ + φ₀ / 2 := by
        apply ccwAngle_eq_of_exp_eq hw0_ne hum_ne
          (add_nonneg (ccwAngle_nonneg w₀ u₀) (by linarith)) hsum_lt
        have h1' : unitDir w₀ = w₀ := by simp [unitDir_def, hw0_ne, hw0_norm]
        have h2' : unitDir u_mid = u_mid := by simp [unitDir_def, hum_ne, hum_norm]
        have hu0_div : u₀ / w₀ = Complex.exp ((ccwAngle w₀ u₀ : ℝ) * Complex.I) :=
          exp_div_unitDir_of_ccwAngle hw0_ne hu0_ne hw0_norm hu0_norm
        rw [h1', h2']
        calc u_mid / w₀
            = (u₀ / w₀) * Complex.exp (((φ₀ / 2 : ℝ) : ℂ) * Complex.I) := by
              dsimp only [u_mid]; ring
          _ = Complex.exp ((ccwAngle w₀ u₀ : ℝ) * Complex.I) *
                Complex.exp (((φ₀ / 2 : ℝ) : ℂ) * Complex.I) := by rw [hu0_div]
          _ = Complex.exp (((ccwAngle w₀ u₀ + φ₀ / 2 : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hle_u0 : ccwAngle w₀ w₁ ≤ ccwAngle w₀ u₀ := by
        by_cases hfp : M.facePerm e = e₀
        · have : w₁ = u₀ := by simp [w₁, u₀, ← M.facePerm_fst e, hfp]
          rw [this]
        · have := horient.outer_ccw he he0_sf hne0.symm (Ne.symm hfp)
          rw [M.facePerm_fst] at this
          exact this.le
      linarith
  have hum_ne_outer : ∀ e : G.Dart, M.SameFace d_out e → u_mid ≠ unitDir (c e.fst) := by
    intro e he heq
    by_cases h0 : e = e₀
    · rw [h0] at heq
      have hzero : ccwAngle u₀ u_mid = 0 := by
        rw [heq]; exact (ccwAngle_eq_zero_iff_unitDir_eq hu0_ne hu0_ne).mpr rfl
      linarith
    · have hlt := hangle_other e he h0
      have hzero : ccwAngle (unitDir (c e.fst)) u_mid = 0 := by
        rw [heq]
        exact (ccwAngle_eq_zero_iff_unitDir_eq
          (unitDir_ne_zero (c e.fst)) (unitDir_ne_zero (c e.fst))).mpr rfl
      rw [hzero] at hlt
      have := ccwAngle_nonneg (unitDir (c e.fst)) (unitDir (c e.snd))
      linarith
  have ht_exists : ∀ e : G.Dart, M.SameFace d_out e → e ≠ e₀ →
      ∃ t_e : ℝ, t_e < 1 ∧
        ∀ t : ℝ, t_e < t → t < 1 → ((t : ℝ) : ℂ) * u_mid ∉ openCap c e := by
    intro e he hne0
    have hφ_pos : 0 < ccwAngle (unitDir (c e.fst)) (unitDir (c e.snd)) := by
      refine lt_of_le_of_ne (ccwAngle_nonneg _ _) (fun h0 ↦ hu_ne_of_outer e he ?_)
      have h := (ccwAngle_eq_zero_iff_unitDir_eq
        (unitDir_ne_zero (c e.fst)) (unitDir_ne_zero (c e.snd))).mp h0.symm
      simpa only [unitDir_unitDir] using h
    have hc1 : c e.snd ≠ 0 := by
      simpa only [M.facePerm_fst] using hc_ne0 (M.facePerm e) (hsf_fp e he)
    exact exists_lt_one_not_mem_openCap_of_angle_lt
      (hc_ne0 e he) hc1 (hc_lt1 e.fst) (hc_lt1 e.snd) hum_norm hφ_pos (hangle_other e he hne0)
  let tCap : G.Dart → ℝ := fun e ↦
    if h : M.SameFace d_out e ∧ e ≠ e₀ then Classical.choose (ht_exists e h.1 h.2) else 0
  have htCap_lt : ∀ e : G.Dart, tCap e < 1 := by
    intro e; dsimp only [tCap]; split_ifs with h
    · exact (Classical.choose_spec (ht_exists e h.1 h.2)).1
    · norm_num
  set M_v : ℝ := Finset.univ.sup' ⟨e₀.fst, Finset.mem_univ _⟩ (fun v : V ↦ ‖c v‖)
  set M_c : ℝ := Finset.univ.sup' ⟨e₀, Finset.mem_univ _⟩ tCap
  have hMv_lt : M_v < 1 := (Finset.sup'_lt_iff _).mpr fun v _ ↦ hc_lt1 v
  have hMc_lt : M_c < 1 := (Finset.sup'_lt_iff _).mpr fun e _ ↦ htCap_lt e
  set t₀ : ℝ := (1 + max (max M_v M_c) 0) / 2
  have ht0_pos : 0 < t₀ := by dsimp only [t₀]; linarith [le_max_right (max M_v M_c) (0 : ℝ)]
  have ht0_lt1 : t₀ < 1 := by
    have : max (max M_v M_c) 0 < 1 := max_lt (max_lt hMv_lt hMc_lt) (by norm_num)
    dsimp only [t₀]; linarith
  have ht0_gt_v : ∀ v : V, ‖c v‖ < t₀ := fun v ↦ by
    have hle : ‖c v‖ ≤ M_v := Finset.le_sup' (fun v : V ↦ ‖c v‖) (Finset.mem_univ v)
    have hm1 : M_v ≤ max (max M_v M_c) 0 := le_trans (le_max_left _ _) (le_max_left _ _)
    have hm2 : max (max M_v M_c) 0 < 1 := max_lt (max_lt hMv_lt hMc_lt) (by norm_num)
    dsimp only [t₀]; linarith
  have ht0_gt_cap : ∀ e : G.Dart, tCap e < t₀ := fun e ↦ by
    have hle : tCap e ≤ M_c := Finset.le_sup' tCap (Finset.mem_univ e)
    have hm1 : M_c ≤ max (max M_v M_c) 0 := le_trans (le_max_right _ _) (le_max_left _ _)
    have hm2 : max (max M_v M_c) 0 < 1 := max_lt (max_lt hMv_lt hMc_lt) (by norm_num)
    dsimp only [t₀]; linarith
  set z₀ : ℂ := ((t₀ : ℝ) : ℂ) * u_mid
  have hz0_norm : ‖z₀‖ = t₀ := by
    simp only [z₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0_pos.le, hum_norm, mul_one]
  have hz0_disk : z₀ ∈ unitDisk := by rw [mem_unitDisk, hz0_norm]; exact ht0_lt1
  have hz0_not_skel : z₀ ∉ packingSkeleton M d_out c := by
    rw [packingSkeleton_def]
    rintro (h | h)
    · rw [Set.mem_iUnion] at h
      obtain ⟨d, hd⟩ := h
      obtain ⟨s, hs0, hs1, hEq⟩ := (mem_segment_iff_complex _ _ z₀).mp hd
      set M_d := max ‖c d.fst‖ ‖c d.snd‖
      have hnorm_le : ‖z₀‖ ≤ M_d := by
        rw [hEq]
        calc ‖((1 - s : ℝ) : ℂ) * c d.fst + (s : ℂ) * c d.snd‖
            ≤ ‖((1 - s : ℝ) : ℂ) * c d.fst‖ + ‖(s : ℂ) * c d.snd‖ := norm_add_le _ _
          _ = (1 - s) * ‖c d.fst‖ + s * ‖c d.snd‖ := by
              simp only [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (sub_nonneg.mpr hs1), Real.norm_of_nonneg hs0]
          _ ≤ (1 - s) * M_d + s * M_d := by
              gcongr
              · exact le_max_left _ _
              · exact le_max_right _ _
          _ = M_d := by ring
      rw [hz0_norm] at hnorm_le
      linarith [max_lt (ht0_gt_v d.fst) (ht0_gt_v d.snd)]
    · rw [Set.mem_iUnion] at h
      obtain ⟨⟨e, he⟩, hseg⟩ := h
      obtain ⟨s, hs0, hs1, hEq⟩ := (mem_segment_iff_complex _ _ z₀).mp hseg
      set a := ‖c e.fst‖
      set u_e := unitDir (c e.fst)
      have ha : 0 < a := norm_pos_iff.mpr (hc_ne0 e he)
      have hca : c e.fst = ((a : ℝ) : ℂ) * u_e := (mul_unitDir_eq_self (c e.fst)).symm
      set lam := (1 - s) * a + s
      have hlam_pos : 0 < lam := by
        dsimp only [lam]
        rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · linarith
        · nlinarith [mul_nonneg (sub_nonneg.mpr hs1) ha.le]
      have hEq' : z₀ = ((lam : ℝ) : ℂ) * u_e := by
        calc z₀ = ((1 - s : ℝ) : ℂ) * c e.fst + (s : ℂ) * u_e := hEq
          _ = ((1 - s : ℝ) : ℂ) * (((a : ℝ) : ℂ) * u_e) + (s : ℂ) * u_e := by rw [hca]
          _ = ((lam : ℝ) : ℂ) * u_e := by push_cast [lam]; ring
      have hlam_eq : lam = t₀ := by
        have hn := congrArg norm hEq'
        rw [hz0_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le,
          norm_unitDir, mul_one] at hn
        exact hn.symm
      have hum_eq : u_mid = u_e := by
        have : ((t₀ : ℝ) : ℂ) * u_mid = ((t₀ : ℝ) : ℂ) * u_e := by
          rw [hlam_eq] at hEq'; exact hEq'
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht0_pos.ne') this
      exact hum_ne_outer e he hum_eq
  have hz0_no_tri : ∀ q : Quotient (Perm.SameCycle.setoid M.facePerm),
      q ≠ Quotient.mk _ d_out → z₀ ∉ openTri M c q := by
    intro q hq hmem
    rw [openTri_def, openTriOfDart_def] at hmem
    set e := Quotient.out q
    have he : ¬ M.SameFace e d_out := by
      intro hsf
      apply hq
      rw [← Quotient.out_eq q]
      exact Quotient.sound hsf
    have hpos : IsPosOrientedTriple (c e.snd) (c e.fst) (c (M.facePerm e).snd) := by
      have h := hdev.pos_inner e.symm (by simpa only [SimpleGraph.Dart.symm_symm] using he)
      have hfp : M.rot e.symm = M.facePerm e := by simp [SimpleGraph.PlanarMap.facePerm_def]
      change IsPosOrientedTriple (c e.symm.fst) (c e.symm.snd) (c (M.facePerm e).snd)
      rwa [hfp] at h
    have hle := norm_le_max_of_mem_openTri hpos hmem.1 hmem.2.1 hmem.2.2
    rw [hz0_norm] at hle
    linarith [max_lt (max_lt (ht0_gt_v e.snd) (ht0_gt_v e.fst)) (ht0_gt_v (M.facePerm e).snd)]
  have hz0_in_e0 : z₀ ∈ openCap c e₀ := by
    set a₀ := ‖c e₀.fst‖
    set b₀ := ‖c e₀.snd‖
    set θ := φ₀ / 2
    have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
    have hθ_lt : θ < Real.pi := by dsimp only [θ]; linarith
    have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hca0 : c e₀.fst = ((a₀ : ℝ) : ℂ) * u₀ := (mul_unitDir_eq_self (c e₀.fst)).symm
    have hcb0 : c e₀.snd = ((b₀ : ℝ) : ℂ) * u₁ := (mul_unitDir_eq_self (c e₀.snd)).symm
    have h0_pos : IsPosOrientedTriple 0 u₀ z₀ := by
      rw [isPosOrientedTriple_iff_cross2]; simp only [sub_zero]
      rw [cross2_smul_right, cross2_of_exp_angle hu0_norm rfl]
      exact mul_pos ht0_pos hsinθ
    have h1_pos : IsPosOrientedTriple 0 z₀ u₁ := by
      rw [isPosOrientedTriple_iff_cross2]; simp only [sub_zero]
      rw [cross2_smul_left, cross2_of_exp_angle hum_norm hum_eq_u1]
      exact mul_pos ht0_pos hsinθ
    have hedge_pos : IsPosOrientedTriple (c e₀.snd) (c e₀.fst) z₀ := by
      rw [isPosOrientedTriple_iff_cross2, hca0, hcb0, cross2_openCap_edge_formula]
      have hcr1 : cross2 u₀ u_mid = Real.sin θ := cross2_of_exp_angle hu0_norm rfl
      have hcr2 : cross2 u₁ u_mid = -Real.sin θ := by
        rw [cross2_anticomm, cross2_of_exp_angle hum_norm hum_eq_u1]
      have hcr0 : cross2 u₀ u₁ = Real.sin (2 * θ) := by
        have : 2 * θ = φ₀ := by dsimp only [θ]; ring
        rw [this, cross2_of_exp_angle hu0_norm hu1_eq]
      rw [hcr1, hcr2, hcr0, Real.sin_two_mul]
      have ha0 : 0 < a₀ := norm_pos_iff.mpr (hc_ne0 e₀ he0_sf)
      have hb0 : 0 < b₀ := norm_pos_iff.mpr
        (by simpa only [M.facePerm_fst] using hc_ne0 (M.facePerm e₀) (hsf_fp e₀ he0_sf))
      have hta : a₀ < t₀ := ht0_gt_v e₀.fst
      have htb : b₀ < t₀ := ht0_gt_v e₀.snd
      have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
      have hfac : t₀ * (a₀ * Real.sin θ - b₀ * -Real.sin θ) -
          a₀ * b₀ * (2 * Real.sin θ * Real.cos θ) =
          Real.sin θ * (t₀ * (a₀ + b₀) - 2 * a₀ * b₀ * Real.cos θ) := by ring
      rw [hfac]
      exact mul_pos hsinθ (by nlinarith [mul_pos ha0 hb0])
    rw [openCap_def]; dsimp only; split_ifs
    · exact ⟨hz0_disk, hedge_pos, h0_pos, h1_pos⟩
    · exact ⟨hz0_disk, hedge_pos⟩
    · exact ⟨hz0_disk, Or.inl hedge_pos⟩
  have hz0_no_other_cap :
      ∀ e : G.Dart, M.SameFace d_out e → e ≠ e₀ → z₀ ∉ openCap c e := by
    intro e he hne0
    have hlt := ht0_gt_cap e
    have htcap_eq : tCap e = Classical.choose (ht_exists e he hne0) := by
      dsimp only [tCap]
      split_ifs with h
      · rfl
      · exact absurd ⟨he, hne0⟩ h
    rw [htcap_eq] at hlt
    exact (Classical.choose_spec (ht_exists e he hne0)).2 t₀ hlt ht0_lt1
  refine ⟨z₀, hz0_disk, hz0_not_skel, ?_⟩
  rw [coverCount_eq_card_add_card]
  have htri_empty : Finset.univ.filter
      (fun q : Quotient (Perm.SameCycle.setoid M.facePerm) ↦
        q ≠ Quotient.mk _ d_out ∧ z₀ ∈ openTri M c q) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro q _ ⟨hq, hmem⟩
    exact hz0_no_tri q hq hmem
  have hcap_single : Finset.univ.filter
      (fun e : G.Dart ↦ M.SameFace d_out e ∧ z₀ ∈ openCap c e) = {e₀} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨he, hmem⟩ ↦ ?_, fun h ↦ h ▸ ⟨he0_sf, hz0_in_e0⟩⟩
    by_contra hne
    exact hz0_no_other_cap e he hne hmem
  rw [htri_empty, hcap_single, Finset.card_empty, Finset.card_singleton]

end BasePoint

section SegmentTools

/-- If `f : ℝ → ℕ` is locally constant on `[0, 1] \ S` for a finite set `S` missing `0, 1`,
and `f (t + ε) = f (t - ε)` for small `ε > 0` at every `t ∈ S ∩ (0, 1)`, then `f 0 = f 1`. -/
lemma eq_of_locally_const_except_finset {f : ℝ → ℕ} {S : Finset ℝ}
    (h0 : (0 : ℝ) ∉ S) (h1 : (1 : ℝ) ∉ S)
    (hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ S → ∀ᶠ s in nhds t, f s = f t)
    (hjump : ∀ t ∈ S, 0 < t → t < 1 →
      ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → f (t + ε) = f (t - ε)) :
    f 0 = f 1 := by
  classical
  have hlocal_val : ∀ t ∈ S, 0 < t → t < 1 →
      ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧
        ∀ s, s ≠ t → |s - t| < δ → f s = c := by
    intro t ht ht0 ht1
    obtain ⟨δ₀, hδ0, hsym⟩ := hjump t ht ht0 ht1
    have hclosed : IsClosed ((S.erase t : Finset ℝ) : Set ℝ) :=
      (Finset.finite_toSet _).isClosed
    have hnotmem : t ∉ ((S.erase t : Finset ℝ) : Set ℝ) := by simp
    obtain ⟨δ₁, hδ1, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl t hnotmem
    set δ := min (min δ₀ δ₁) (min t (1 - t))
    have hδ : 0 < δ := lt_min (lt_min hδ0 hδ1) (lt_min ht0 (sub_pos.mpr ht1))
    have hconst_right : ∀ s ∈ Set.Ioo t (t + δ), f s = f (t + δ / 2) := by
      set c := f (t + δ / 2)
      set U := {x : ℝ | ∀ᶠ y in nhds x, f y = c}
      set W := {x : ℝ | ∀ᶠ y in nhds x, f y ≠ c}
      have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx ↦ hx.eventually_nhds
      have hW : IsOpen W := isOpen_iff_mem_nhds.mpr fun x hx ↦ hx.eventually_nhds
      have hsub : Set.Ioo t (t + δ) ⊆ U ∪ W := by
        intro x hx
        have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := by
          have : δ ≤ 1 - t := le_trans (min_le_right _ _) (min_le_right _ _)
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hx_notS : x ∉ S := by
          intro hxS
          have hx_ne : x ≠ t := ne_of_gt hx.1
          have hx_er : x ∈ ((S.erase t : Finset ℝ) : Set ℝ) :=
            Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx_ne, hxS⟩)
          have hdist : dist x t < δ₁ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
            have : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_right _ _)
            linarith [hx.2]
          exact hball hdist hx_er
        have hfx := hloc x hx_Icc hx_notS
        by_cases hxc : f x = c
        · left; exact hfx.mono fun y hy ↦ hy.trans hxc
        · right; exact hfx.mono fun y hy ↦ by rwa [hy]
      have hdisj : Disjoint U W :=
        Set.disjoint_iff.mpr fun _ ⟨hxU, hxW⟩ ↦ hxW.self_of_nhds hxU.self_of_nhds
      have hmid_mem : t + δ / 2 ∈ Set.Ioo t (t + δ) := ⟨by linarith, by linarith⟩
      have hmid_U : t + δ / 2 ∈ U := by
        rcases hsub hmid_mem with h | h
        · exact h
        · exact absurd rfl h.self_of_nhds
      have hsubU : Set.Ioo t (t + δ) ⊆ U :=
        isPreconnected_Ioo.subset_left_of_subset_union hU hW hdisj
          hsub ⟨t + δ / 2, hmid_mem, hmid_U⟩
      intro s hs
      exact (hsubU hs).self_of_nhds
    refine ⟨δ, f (t + δ / 2), hδ, fun s hsne hdist ↦ ?_⟩
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · set ε := t - s
      have hε0 : 0 < ε := sub_pos.mpr hlt
      have hε_lt : ε < δ := by
        rw [abs_of_neg (sub_neg.mpr hlt)] at hdist; linarith
      have hε_lt0 : ε < δ₀ :=
        lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_left _ _))
      have hs_eq : s = t - ε := by ring
      rw [hs_eq, ← hsym ε hε0 hε_lt0]
      exact hconst_right (t + ε) ⟨by linarith, by linarith⟩
    · exact hconst_right s ⟨hgt, by rw [abs_of_pos (sub_pos.mpr hgt)] at hdist; linarith⟩
  let g : ℝ → ℕ := fun t ↦
    if h : t ∈ S ∧ 0 < t ∧ t < 1 then
      Classical.choose (Classical.choose_spec (hlocal_val t h.1 h.2.1 h.2.2))
    else f t
  have hg_loc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ s in nhds t, g s = g t := by
    intro t ht
    by_cases htS : t ∈ S
    · have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h ↦ h0 (h ▸ htS))
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun h ↦ h1 (h ▸ htS))
      set δ := Classical.choose (hlocal_val t htS ht0 ht1)
      have hspec := Classical.choose_spec (Classical.choose_spec (hlocal_val t htS ht0 ht1))
      have hclosed : IsClosed ((S.erase t : Finset ℝ) : Set ℝ) :=
        (Finset.finite_toSet _).isClosed
      obtain ⟨δ₁, hδ1, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl t (by simp)
      set δ' := min δ δ₁
      have hδ' : 0 < δ' := lt_min hspec.1 hδ1
      filter_upwards [Metric.ball_mem_nhds t hδ'] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      by_cases hst : s = t
      · rw [hst]
      · have hs_notS : s ∉ S := fun hsS ↦
          hball (by rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_right _ _))
            (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hst, hsS⟩))
        have hg_s : g s = f s := by
          dsimp only [g]; exact dite_eq_right_iff.mpr fun h ↦ absurd h.1 hs_notS
        have hg_t : g t = Classical.choose (Classical.choose_spec (hlocal_val t htS ht0 ht1)) := by
          dsimp only [g]; split_ifs with h
          · rfl
          · exact absurd ⟨htS, ht0, ht1⟩ h
        rw [hg_s, hg_t]
        exact hspec.2 s hst (lt_of_lt_of_le hs (min_le_left _ _))
    · have hclosed : IsClosed (S : Set ℝ) := (Finset.finite_toSet _).isClosed
      filter_upwards [hclosed.isOpen_compl.mem_nhds htS, hloc t ht htS] with s hs hfs
      have hg_s : g s = f s := by
        dsimp only [g]; exact dite_eq_right_iff.mpr fun h ↦ absurd h.1 hs
      have hg_t : g t = f t := by
        dsimp only [g]; exact dite_eq_right_iff.mpr fun h ↦ absurd h.1 htS
      rw [hg_s, hg_t, hfs]
  set U := {x : ℝ | ∀ᶠ y in nhds x, g y = g 0}
  set W := {x : ℝ | ∀ᶠ y in nhds x, g y ≠ g 0}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx ↦ hx.eventually_nhds
  have hW : IsOpen W := isOpen_iff_mem_nhds.mpr fun x hx ↦ hx.eventually_nhds
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ U ∪ W := by
    intro x hx
    by_cases hgx : g x = g 0
    · left; exact (hg_loc x hx).mono fun y hy ↦ hy.trans hgx
    · right; exact (hg_loc x hx).mono fun y hy ↦ by rwa [hy]
  have hdisj : Disjoint U W :=
    Set.disjoint_iff.mpr fun _ ⟨hxU, hxW⟩ ↦ hxW.self_of_nhds hxU.self_of_nhds
  have h0U : (0 : ℝ) ∈ U := hg_loc 0 ⟨le_rfl, by norm_num⟩
  have hsubU : Set.Icc (0 : ℝ) 1 ⊆ U :=
    isPreconnected_Icc.subset_left_of_subset_union hU hW hdisj
      hsub ⟨0, ⟨le_rfl, by norm_num⟩, h0U⟩
  have hg1 : g 1 = g 0 := (hsubU ⟨by norm_num, le_rfl⟩).self_of_nhds
  have hg0_eq : g 0 = f 0 := by
    dsimp only [g]; exact dite_eq_right_iff.mpr fun h ↦ absurd h.1 h0
  have hg1_eq : g 1 = f 1 := by
    dsimp only [g]; exact dite_eq_right_iff.mpr fun h ↦ absurd h.1 h1
  rw [← hg0_eq, ← hg1_eq, hg1]

/-- Given finitely many affine lines `{z | cross2 v (z - a) = 0}` with `v ≠ 0`, there exists a
point `z ∈ unitDisk` avoiding all of them. -/
lemma exists_mem_unitDisk_avoiding_lines (L : Finset (ℂ × ℂ)) (hL : ∀ p ∈ L, p.2 ≠ 0) :
    ∃ z ∈ unitDisk, ∀ p ∈ L, cross2 p.2 (z - p.1) ≠ 0 := by
  let γ : ℝ → ℂ := fun t ↦ (t : ℂ) + Complex.I * ((t ^ 2 : ℝ) : ℂ)
  have hfin_one : ∀ p ∈ L, Set.Finite {t : ℝ | cross2 p.2 (γ t - p.1) = 0} := by
    intro ⟨a, v⟩ hp
    have hv : v ≠ 0 := hL (a, v) hp
    by_contra hinf
    have hinf' : Set.Infinite {t : ℝ | cross2 v (γ t - a) = 0} := hinf
    obtain ⟨t₁, ht₁⟩ := hinf'.nonempty
    obtain ⟨t₂, ht₂, h21⟩ := (hinf'.sdiff (Set.finite_singleton t₁)).nonempty
    obtain ⟨t₃, ht₃, h312⟩ := (hinf'.sdiff (Set.finite_singleton t₁ |>.union
      (Set.finite_singleton t₂))).nonempty
    have hne12 : t₁ ≠ t₂ := Ne.symm (by simpa using h21)
    have hne13 : t₁ ≠ t₃ := Ne.symm (fun h ↦ h312 (Or.inl (by simpa using h)))
    have hne23 : t₂ ≠ t₃ := Ne.symm (fun h ↦ h312 (Or.inr (by simpa using h)))
    have hq : ∀ t : ℝ, cross2 v (γ t - a) = 0 →
        v.re * t ^ 2 - v.im * t + (v.im * a.re - v.re * a.im) = 0 := by
      intro t ht
      simp only [γ, cross2_expand, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im] at ht
      linarith
    have e1 := hq t₁ ht₁
    have e2 := hq t₂ ht₂
    have e3 := hq t₃ ht₃
    have h12 : v.re * (t₁ + t₂) - v.im = 0 := by
      have : (t₁ - t₂) * (v.re * (t₁ + t₂) - v.im) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne12)
    have h13 : v.re * (t₁ + t₃) - v.im = 0 := by
      have : (t₁ - t₃) * (v.re * (t₁ + t₃) - v.im) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne13)
    have hre0 : v.re = 0 := by
      have : v.re * (t₂ - t₃) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne23)
    have him0 : v.im = 0 := by rw [hre0] at h12; linarith
    exact hv (Complex.ext hre0 him0)
  have hfin_all : Set.Finite (⋃ p ∈ L, {t : ℝ | cross2 p.2 (γ t - p.1) = 0}) :=
    L.finite_toSet.biUnion hfin_one
  have hIoo_inf : (Set.Ioo (0 : ℝ) (1 / 2)).Infinite := Set.Ioo_infinite (by norm_num)
  obtain ⟨t, ⟨ht0, ht1⟩, hnot⟩ := (hIoo_inf.sdiff hfin_all).nonempty
  refine ⟨γ t, ?_, fun p hp h0 ↦ hnot (Set.mem_biUnion hp h0)⟩
  rw [mem_unitDisk]
  have hsq : ‖γ t‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [γ, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]
    have ht2 : t * t < 1 / 4 := by nlinarith
    have ht4 : t ^ 2 * t ^ 2 < 1 / 16 := by nlinarith [sq_nonneg t]
    linarith
  nlinarith [norm_nonneg (γ t)]

lemma indicator_diff_of_cross2 {a b z₁ z₂ : ℂ} {t₀ : ℝ}
    {P : ℂ → Prop} [DecidablePred P]
    (hγ_eq : ∀ᶠ z in nhds (((1 - t₀ : ℝ) : ℂ) * z₁ + (t₀ : ℂ) * z₂),
      P z ↔ IsPosOrientedTriple a b z)
    (hcol : cross2 (b - a) ((((1 - t₀ : ℝ) : ℂ) * z₁ + (t₀ : ℂ) * z₂) - a) = 0)
    (hdir : cross2 (b - a) (z₂ - z₁) ≠ 0) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      ((if P (((1 - (t₀ + ε) : ℝ) : ℂ) * z₁ + ((t₀ + ε : ℝ) : ℂ) * z₂)
          then (1 : ℤ) else 0) -
       (if P (((1 - (t₀ - ε) : ℝ) : ℂ) * z₁ + ((t₀ - ε : ℝ) : ℂ) * z₂)
          then (1 : ℤ) else 0)) =
        if 0 < cross2 (b - a) (z₂ - z₁) then 1 else -1 := by
  let γ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂
  have hcont : Continuous γ := by fun_prop
  have hnhds : ∀ᶠ t in nhds t₀, P (γ t) ↔ IsPosOrientedTriple a b (γ t) :=
    hcont.continuousAt.eventually hγ_eq
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  refine ⟨δ, hδ, fun ε hε0 hεδ ↦ ?_⟩
  have hplus := hball (y := t₀ + ε) (by
    rw [Real.dist_eq]; simp [abs_of_pos hε0, hεδ])
  have hminus := hball (y := t₀ - ε) (by
    rw [Real.dist_eq]; simp [abs_of_pos hε0, hεδ])
  have hval : ∀ s : ℝ,
      cross2 (b - a) (γ (t₀ + s) - a) = s * cross2 (b - a) (z₂ - z₁) := by
    intro s
    have hdiff : γ (t₀ + s) - a = (γ t₀ - a) + (s : ℂ) * (z₂ - z₁) := by
      dsimp only [γ]; push_cast; ring
    rw [hdiff, cross2_add_right, hcol, zero_add, cross2_smul_right]
  have hval_p : cross2 (b - a) (γ (t₀ + ε) - a) = ε * cross2 (b - a) (z₂ - z₁) := hval ε
  have hval_m : cross2 (b - a) (γ (t₀ - ε) - a) = -ε * cross2 (b - a) (z₂ - z₁) := by
    have := hval (-ε)
    simpa only [sub_eq_add_neg, neg_mul] using this
  have hP_p : P (γ (t₀ + ε)) ↔ 0 < ε * cross2 (b - a) (z₂ - z₁) := by
    rw [hplus, isPosOrientedTriple_iff_cross2, hval_p]
  have hP_m : P (γ (t₀ - ε)) ↔ 0 < -ε * cross2 (b - a) (z₂ - z₁) := by
    rw [hminus, isPosOrientedTriple_iff_cross2, hval_m]
  change (if P (γ (t₀ + ε)) then (1 : ℤ) else 0) -
    (if P (γ (t₀ - ε)) then (1 : ℤ) else 0) = _
  rcases lt_or_gt_of_ne hdir with hneg | hpos
  · have hnot : ¬ 0 < cross2 (b - a) (z₂ - z₁) := not_lt.mpr hneg.le
    have hp_false : ¬ P (γ (t₀ + ε)) := fun h ↦ by
      have := hP_p.mp h; nlinarith
    have hm_true : P (γ (t₀ - ε)) := hP_m.mpr (by nlinarith)
    simp only [hnot, hp_false, hm_true, ↓reduceIte]; ring
  · have hp_true : P (γ (t₀ + ε)) := hP_p.mpr (mul_pos hε0 hpos)
    have hm_false : ¬ P (γ (t₀ - ε)) := fun h ↦ by
      have := hP_m.mp h; nlinarith
    simp only [hpos, hp_true, hm_false, ↓reduceIte]; ring

lemma indicator_diff_of_const {z₁ z₂ : ℂ} {t₀ : ℝ}
    {P : ℂ → Prop} [DecidablePred P]
    (hconst : ∀ᶠ z in nhds (((1 - t₀ : ℝ) : ℂ) * z₁ + (t₀ : ℂ) * z₂),
      P z ↔ P (((1 - t₀ : ℝ) : ℂ) * z₁ + (t₀ : ℂ) * z₂)) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      ((if P (((1 - (t₀ + ε) : ℝ) : ℂ) * z₁ + ((t₀ + ε : ℝ) : ℂ) * z₂)
          then (1 : ℤ) else 0) -
       (if P (((1 - (t₀ - ε) : ℝ) : ℂ) * z₁ + ((t₀ - ε : ℝ) : ℂ) * z₂)
          then (1 : ℤ) else 0)) =
        0 := by
  let γ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂
  have hcont : Continuous γ := by fun_prop
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hcont.continuousAt.eventually hconst)
  refine ⟨δ, hδ, fun ε hε0 hεδ ↦ ?_⟩
  have h1 := hball (y := t₀ + ε) (by rw [Real.dist_eq]; simp [abs_of_pos hε0, hεδ])
  have h2 := hball (y := t₀ - ε) (by rw [Real.dist_eq]; simp [abs_of_pos hε0, hεδ])
  have h12 : P (γ (t₀ + ε)) ↔ P (γ (t₀ - ε)) := h1.trans h2.symm
  change (if P (γ (t₀ + ε)) then (1 : ℤ) else 0) -
    (if P (γ (t₀ - ε)) then (1 : ℤ) else 0) = 0
  by_cases h : P (γ (t₀ - ε))
  · have h' : P (γ (t₀ + ε)) := h12.mpr h
    simp only [h, h', ↓reduceIte, sub_self]
  · have h' : ¬ P (γ (t₀ + ε)) := fun hp ↦ h (h12.mp hp)
    simp only [h, h', ↓reduceIte, sub_self]

lemma openSegment_cap_disjoint_edge_u0 {a b : ℝ} {u₀ u₁ : ℂ}
    (ha0 : 0 < a) (hb0 : 0 < b) (ha1 : a < 1) (_hb1 : b < 1)
    (hu0 : ‖u₀‖ = 1) (hu1 : ‖u₁‖ = 1) (hne : u₀ ≠ u₁)
    {p : ℂ} (hp_e : p ∈ openSegment ℝ (((a : ℝ) : ℂ) * u₀) (((b : ℝ) : ℂ) * u₁))
    (hp_0 : p ∈ openSegment ℝ (((a : ℝ) : ℂ) * u₀) u₀) : False := by
  obtain ⟨t, ht0, ht1, hEq_e⟩ := (mem_openSegment_iff_complex _ _ p).mp hp_e
  obtain ⟨s, hs0, hs1, hEq_0⟩ := (mem_openSegment_iff_complex _ _ p).mp hp_0
  have hEq_0' : p = (((1 - s) * a + s : ℝ) : ℂ) * u₀ := by rw [hEq_0]; push_cast; ring
  have hcr : cross2 u₀ p = 0 := by rw [hEq_0', cross2_smul_right, cross2_self, mul_zero]
  rw [hEq_e, openCap_cross2_u0_on_seg] at hcr
  have hcr0 : cross2 u₀ u₁ = 0 := by
    rcases mul_eq_zero.mp hcr with h1 | h2
    · exact absurd h1 (mul_pos ht0 hb0).ne'
    · exact h2
  have hu0_ne : u₀ ≠ 0 := by intro h; simp [h] at hu0
  obtain ⟨r, hr⟩ := exists_real_mul_of_cross2_zero hu0_ne hcr0
  have hr_abs : |r| = 1 := by
    have := congrArg norm hr
    simpa only [hu1, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu0, mul_one] using this.symm
  rcases eq_or_eq_neg_of_abs_eq hr_abs with rfl | hr_neg
  · exact hne (by simpa using hr.symm)
  · have hu1_neg : u₁ = -u₀ := by rw [hr, hr_neg]; simp
    have hp_e' : p = (((1 - t) * a - t * b : ℝ) : ℂ) * u₀ := by
      rw [hEq_e, hu1_neg]; push_cast; ring
    have hcoeff : ((1 - t) * a - t * b : ℝ) = (1 - s) * a + s := by
      have hsub := hEq_0'.symm.trans hp_e'
      have h0 : ((((1 - s) * a + s - ((1 - t) * a - t * b) : ℝ) : ℂ)) * u₀ = 0 := by
        rw [Complex.ofReal_sub, sub_mul, sub_eq_zero]; exact hsub
      have h1 := (mul_eq_zero.mp h0).resolve_right hu0_ne
      exact (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h1)).symm
    nlinarith

lemma openSegment_cap_disjoint_edge_u1 {a b : ℝ} {u₀ u₁ : ℂ}
    (ha0 : 0 < a) (hb0 : 0 < b) (ha1 : a < 1) (hb1 : b < 1)
    (hu0 : ‖u₀‖ = 1) (hu1 : ‖u₁‖ = 1) (hne : u₀ ≠ u₁)
    {p : ℂ} (hp_e : p ∈ openSegment ℝ (((a : ℝ) : ℂ) * u₀) (((b : ℝ) : ℂ) * u₁))
    (hp_1 : p ∈ openSegment ℝ (((b : ℝ) : ℂ) * u₁) u₁) : False := by
  rw [openSegment_symm] at hp_e
  exact openSegment_cap_disjoint_edge_u0 hb0 ha0 hb1 ha1 hu1 hu0 hne.symm hp_e hp_1

lemma openSegment_cap_disjoint_u0_u1 {a b : ℝ} {u₀ u₁ : ℂ}
    (ha0 : 0 < a) (hb0 : 0 < b) (hu0 : ‖u₀‖ = 1) (hu1 : ‖u₁‖ = 1) (hne : u₀ ≠ u₁)
    {p : ℂ} (hp_0 : p ∈ openSegment ℝ (((a : ℝ) : ℂ) * u₀) u₀)
    (hp_1 : p ∈ openSegment ℝ (((b : ℝ) : ℂ) * u₁) u₁) : False := by
  obtain ⟨s₀, hs0, hs0', hEq0⟩ := (mem_openSegment_iff_complex _ _ p).mp hp_0
  obtain ⟨s₁, hs1, hs1', hEq1⟩ := (mem_openSegment_iff_complex _ _ p).mp hp_1
  set l₀ := (1 - s₀) * a + s₀
  set l₁ := (1 - s₁) * b + s₁
  have hl0 : 0 < l₀ := by nlinarith
  have hl1 : 0 < l₁ := by nlinarith
  have h0 : p = ((l₀ : ℝ) : ℂ) * u₀ := by rw [hEq0]; push_cast [l₀]; ring
  have h1 : p = ((l₁ : ℝ) : ℂ) * u₁ := by rw [hEq1]; push_cast [l₁]; ring
  have hnorm : l₀ = l₁ := by
    have := congrArg norm (h0.symm.trans h1)
    simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le,
      Real.norm_of_nonneg hl1.le, hu0, hu1, mul_one] using this
  have : ((l₀ : ℝ) : ℂ) * u₀ = ((l₀ : ℝ) : ℂ) * u₁ := by rw [← h0, h1, ← hnorm]
  exact hne (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hl0.ne') this)

end SegmentTools

end PaperLib.CirclePacking
