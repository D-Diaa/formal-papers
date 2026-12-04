module

public import PaperLib.Topology.SurfaceMappingClass.InnermostBigon
public import PaperLib.Topology.SurfaceMappingClass.BigonElimination

/-!
# Planar Hulls, Innermost Bigon Structure, and Enlarged Bigon Construction

This module collects the geometric and topological building blocks for relative bigon elimination
on `HyperbolicSurface g hg` (`2 ≤ g`):

1. **Planar filled-hull containment**:
   - `exists_thickening_filledHull_subset`: any Jordan curve sufficiently close to `filledHull J`
     keeps its filled hull inside a given open neighborhood `U ⊇ filledHull J`.
   - `filledHull_subset_halfPlane_of_subset`: half-plane containment for filled hulls.
2. **Innermost bigon structure**:
   - `innermostBigon_structure`: an innermost bigon `(δ, t₁, t₂, s₁, s₂)` has `t₂ - t₁ < 1`,
     `|s₂ - s₁| < ℓ`, `Set.InjOn (hyperbolicSurfaceProj g hg) F_B`, and exact boundary traces.
   - `disjoint_closedGeodesic_filledHull_bigon`: any closed geodesic disjoint from `Set.range f ∪ G`
     is disjoint from the projection of every bigon disk.
3. **Planar enlarged bigon** (`exists_enlarged_bigon_complex`):
   given a bigon Jordan curve `J` in `ℂ` along the imaginary axis and a transverse curve `c`
   entering `{sg * z.re > 0}` past both endpoints, constructs an enlarged Jordan bigon
   `α_s ∪ β_s` with `β_s ⊆ {sg * z.re = δ_x}` satisfying all hypotheses of
   `exists_ambientIsotopy_complex_bigon_eliminate`.
-/

@[expose] public section

open scoped Real Topology UpperHalfPlane unitInterval MatrixGroups Pointwise OnePoint
open Set Filter Metric UpperHalfPlane TauCeti TauCeti.UpperHalfPlane
open Matrix.SpecialLinearGroup (dilation)

namespace TopologicalSpace

/-! ### Section 1: Planar Hull Containment -/

section PlanarHulls

/-- If `J` is a Jordan curve in `ℂ` with `filledHull J ⊆ U` (`U` open), then every Jordan curve
`J'` sufficiently close to `filledHull J` also satisfies `filledHull J' ⊆ U`. -/
theorem exists_thickening_filledHull_subset {J U : Set ℂ}
    (hJ : IsJordanCurve J) (hU : IsOpen U) (hsub : filledHull J ⊆ U) :
    ∃ ρ > 0, ∀ {J' : Set ℂ}, IsJordanCurve J' →
      J' ⊆ Metric.thickening ρ (filledHull J) → filledHull J' ⊆ U := by
  classical
  obtain ⟨R, hR_pos, hR_ball⟩ : ∃ R : ℝ, 0 < R ∧ filledHull J ⊆ Metric.ball (0 : ℂ) R := by
    obtain ⟨R₀, hR₀⟩ := hJ.isCompact_filledHull.isBounded.subset_closedBall (0 : ℂ)
    exact ⟨max R₀ 0 + 1, by linarith [le_max_right R₀ 0], fun z hz ↦ by
      rw [Metric.mem_ball]; exact (Metric.mem_closedBall.mp (hR₀ hz)).trans_lt
        (by linarith [le_max_left R₀ 0])⟩
  let x₀ : ℂ := ((R + 1 : ℝ) : ℂ)
  have hx₀_out : x₀ ∈ (Metric.ball (0 : ℂ) R)ᶜ := by
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R + 1), x₀]
    linarith
  have hcompl_sub : (Metric.ball (0 : ℂ) R)ᶜ ⊆ jordanOutside J := fun z hz ↦
    mem_jordanOutside_iff.mpr fun hmem ↦ hz (hR_ball hmem)
  have hcompl_conn : IsConnected (Metric.ball (0 : ℂ) R)ᶜ := by
    have hsp_sub : Metric.sphere (0 : ℂ) (R + 1) ⊆ (Metric.ball (0 : ℂ) R)ᶜ := fun z hz ↦ by
      simp only [Set.mem_compl_iff, Metric.mem_ball, Metric.mem_sphere, dist_zero_right] at hz ⊢
      linarith
    have hx₀_sp : x₀ ∈ Metric.sphere (0 : ℂ) (R + 1) := by
      rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    have hpath_sp : IsPathConnected (Metric.sphere (0 : ℂ) (R + 1)) := by
      let f : ℝ → ℂ := fun θ ↦ ((R + 1 : ℝ) : ℂ) * (Circle.exp θ : ℂ)
      have hf_cont : Continuous f :=
        continuous_const.mul (continuous_subtype_val.comp Circle.exp.continuous)
      have hsp_eq : Metric.sphere (0 : ℂ) (R + 1) = Set.range f := by
        ext u; simp only [Metric.mem_sphere, dist_zero_right, Set.mem_range, f]
        constructor
        · intro hu
          have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; linarith
          have hu_unit : ‖u / (‖u‖ : ℂ)‖ = 1 := by
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hu0),
              div_self (norm_ne_zero_iff.mpr hu0)]
          obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨u / (‖u‖ : ℂ),
            mem_sphere_zero_iff_norm.mpr hu_unit⟩
          refine ⟨θ, ?_⟩
          have hcoe : (Circle.exp θ : ℂ) = u / (‖u‖ : ℂ) := congrArg Subtype.val hθ
          rw [hcoe, hu]
          have hR1 : ((R + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show R + 1 ≠ 0 by linarith)
          exact mul_div_cancel₀ u hR1
        · rintro ⟨θ, rfl⟩
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
            Circle.norm_coe, mul_one]
      rw [hsp_eq, ← Set.image_univ]
      exact isPathConnected_univ.image' hf_cont.continuousOn
    have hray : ∀ z ∈ (Metric.ball (0 : ℂ) R)ᶜ, JoinedIn (Metric.ball (0 : ℂ) R)ᶜ z x₀ := by
      intro z hz
      have hnorm : R ≤ ‖z‖ := by
        simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hz; exact hz
      have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith
      let w : ℂ := ((R + 1) / ‖z‖ : ℝ) • z
      have hw_sp : w ∈ Metric.sphere (0 : ℂ) (R + 1) := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz0)]
      have hzw : JoinedIn (Metric.ball (0 : ℂ) R)ᶜ z w := by
        let γ : Path z w :=
          ⟨⟨fun t ↦ ((1 - (t : ℝ)) + (t : ℝ) * ((R + 1) / ‖z‖)) • z, by fun_prop⟩,
            by simp, by simp [w]⟩
        refine ⟨γ, fun t ↦ ?_⟩
        simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, γ, Path.coe_mk_mk]
        have hc_pos : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * ((R + 1) / ‖z‖) := by
          have : 0 ≤ (t : ℝ) * ((R + 1) / ‖z‖) := mul_nonneg t.2.1 (by positivity)
          linarith [t.2.2]
        rw [norm_smul, Real.norm_of_nonneg hc_pos, add_mul, mul_assoc,
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz0)]
        nlinarith [t.2.1, t.2.2]
      exact hzw.trans ((hpath_sp.joinedIn w hw_sp x₀ hx₀_sp).mono hsp_sub)
    exact IsPathConnected.isConnected ⟨x₀, hx₀_out, fun y hy ↦ (hray y hy).symm⟩
  have hS_comp : IsCompact (Uᶜ ∩ Metric.closedBall (0 : ℂ) R) :=
    (isCompact_closedBall (0 : ℂ) R).inter_left hU.isClosed_compl
  have hS_out : Uᶜ ∩ Metric.closedBall (0 : ℂ) R ⊆ jordanOutside J := fun z ⟨hzU, _⟩ ↦
    mem_jordanOutside_iff.mpr fun hmem ↦ hzU (hsub hmem)
  have hout_path : IsPathConnected (jordanOutside J) :=
    (hJ.isOpen_jordanOutside.isConnected_iff_isPathConnected).mp hJ.isConnected_jordanOutside
  have hex_x : ∀ x ∈ Uᶜ ∩ Metric.closedBall (0 : ℂ) R,
      ∃ (r : ℝ) (γ : Path x x₀), 0 < r ∧ Metric.closedBall x r ⊆ jordanOutside J ∧
        Set.range γ ⊆ jordanOutside J := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ.isOpen_jordanOutside x (hS_out hx)
    obtain ⟨γ, hγ⟩ := hout_path.joinedIn x (hS_out hx) x₀ (hcompl_sub hx₀_out)
    refine ⟨r / 2, γ, by linarith, (Metric.closedBall_subset_ball (by linarith)).trans hball, ?_⟩
    rintro _ ⟨t, rfl⟩; exact hγ t
  choose r_of γ_of hr_pos hcb_out hγ_out using fun x (hx : x ∈ Uᶜ ∩ Metric.closedBall (0 : ℂ) R) ↦
    hex_x x hx
  have hcov : Uᶜ ∩ Metric.closedBall (0 : ℂ) R ⊆
      ⋃ x : ↥(Uᶜ ∩ Metric.closedBall (0 : ℂ) R), Metric.ball x.1 (r_of x.1 x.2) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩
  obtain ⟨F, hF_cov⟩ := hS_comp.elim_finite_subcover
    (fun x : ↥(Uᶜ ∩ Metric.closedBall (0 : ℂ) R) ↦ Metric.ball x.1 (r_of x.1 x.2))
    (fun _ ↦ Metric.isOpen_ball) hcov
  let K_P : Set ℂ :=
    (⋃ x ∈ F, Metric.closedBall x.1 (r_of x.1 x.2)) ∪ (⋃ x ∈ F, Set.range (γ_of x.1 x.2))
  let P : Set ℂ := K_P ∪ (Metric.ball (0 : ℂ) R)ᶜ
  have hKP_comp : IsCompact K_P :=
    (F.isCompact_biUnion fun x _ ↦ isCompact_closedBall _ _).union
      (F.isCompact_biUnion fun x _ ↦ isCompact_range (γ_of x.1 x.2).continuous)
  have hP_closed : IsClosed P := hKP_comp.isClosed.union Metric.isOpen_ball.isClosed_compl
  have hP_sub_out : P ⊆ jordanOutside J := by
    rintro z ((h1 | h2) | h3)
    · obtain ⟨x, _, hx⟩ := Set.mem_iUnion₂.mp h1; exact hcb_out x.1 x.2 hx
    · obtain ⟨x, _, hx⟩ := Set.mem_iUnion₂.mp h2; exact hγ_out x.1 x.2 hx
    · exact hcompl_sub h3
  have hfill_sub_Pc : filledHull J ⊆ Pᶜ := fun z hz hP ↦
    mem_jordanOutside_iff.mp (hP_sub_out hP) hz
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
    hJ.isCompact_filledHull.exists_thickening_subset_open hP_closed.isOpen_compl hfill_sub_Pc
  have hU_sub_P : Uᶜ ⊆ P := fun z hzU ↦ by
    by_cases hball : z ∈ Metric.ball (0 : ℂ) R
    · have hzS : z ∈ Uᶜ ∩ Metric.closedBall (0 : ℂ) R := ⟨hzU, Metric.ball_subset_closedBall hball⟩
      obtain ⟨x, hxF, hxb⟩ := Set.mem_iUnion₂.mp (hF_cov hzS)
      exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨x, hxF, Metric.ball_subset_closedBall hxb⟩))
    · exact Or.inr hball
  have hP_conn : IsConnected P := by
    refine ⟨⟨x₀, Or.inr hx₀_out⟩, ?_⟩
    let S_fam : Set (Set ℂ) :=
      {(Metric.ball (0 : ℂ) R)ᶜ} ∪
        {T : Set ℂ | ∃ x ∈ F,
          T = Metric.closedBall x.1 (r_of x.1 x.2) ∪ Set.range (γ_of x.1 x.2)}
    have hP_eq : P = ⋃₀ S_fam := by
      ext z; simp only [P, K_P, S_fam, Set.mem_union, Set.mem_iUnion, Set.mem_sUnion,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ((⟨x, hxF, hx⟩ | ⟨x, hxF, hx⟩) | h3)
        · exact ⟨_, Or.inr ⟨x, hxF, rfl⟩, Or.inl hx⟩
        · exact ⟨_, Or.inr ⟨x, hxF, rfl⟩, Or.inr hx⟩
        · exact ⟨_, Or.inl rfl, h3⟩
      · rintro ⟨_, rfl | ⟨x, hxF, rfl⟩, hz⟩
        · exact Or.inr hz
        · exact hz.elim (fun h1 ↦ Or.inl (Or.inl ⟨x, hxF, h1⟩))
            (fun h2 ↦ Or.inl (Or.inr ⟨x, hxF, h2⟩))
    rw [hP_eq]
    refine isPreconnected_sUnion x₀ S_fam ?_ ?_
    · rintro T (rfl | ⟨x, _, rfl⟩)
      · exact hx₀_out
      · exact Or.inr ⟨1, (γ_of x.1 x.2).target⟩
    · rintro T (rfl | ⟨x, _, rfl⟩)
      · exact hcompl_conn.isPreconnected
      · have hcb_c : IsPreconnected (Metric.closedBall x.1 (r_of x.1 x.2)) :=
          (convex_closedBall x.1 (r_of x.1 x.2)).isPreconnected
        have hγ_c : IsPreconnected (Set.range (γ_of x.1 x.2)) := by
          rw [← Set.image_univ]
          exact isPreconnected_univ.image _ (γ_of x.1 x.2).continuous.continuousOn
        exact hcb_c.union' ⟨x.1, Metric.mem_closedBall_self (hr_pos x.1 x.2).le,
          ⟨0, (γ_of x.1 x.2).source⟩⟩ hγ_c
  have hP_unbdd : ¬ Bornology.IsBounded P := fun hb ↦ by
    obtain ⟨M, hM⟩ := hb.subset_closedBall (0 : ℂ)
    let zM : ℂ := ((max M R + 1 : ℝ) : ℂ)
    have hzM_P : zM ∈ P := Or.inr (by
      simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, zM, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right M R] : 0 < max M R + 1)]
      linarith [le_max_right M R])
    have hle := Metric.mem_closedBall.mp (hM hzM_P)
    simp only [dist_zero_right, zM, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [le_max_right M R] : 0 < max M R + 1)] at hle
    linarith [le_max_left M R]
  refine ⟨ρ, hρ_pos, fun {J'} hJ' hJ'_th ↦ ?_⟩
  have hP_disj : Disjoint P J' := Set.disjoint_left.mpr fun z hzP hzJ' ↦ hρ_sub (hJ'_th hzJ') hzP
  have hP_out : P ⊆ jordanOutside J' := by
    rcases hJ'.subset_jordanInside_or_jordanOutside hP_conn.isPreconnected hP_disj with
      hIn | hOut
    · exact absurd (hJ'.isBounded_jordanInside.subset hIn) hP_unbdd
    · exact hOut
  intro z hzF
  by_contra hzU
  exact mem_jordanOutside_iff.mp (hP_out (hU_sub_P hzU)) hzF

/-- If a Jordan curve `J ⊆ ℂ` lies strictly in the half-plane `{z | sg * z.re < M}`
(`sg = 1 ∨ sg = -1`), then so does its entire filled hull `filledHull J`. -/
theorem filledHull_subset_halfPlane_of_subset {J : Set ℂ} (hJ : IsJordanCurve J)
    {sg M : ℝ} (hsg : sg = 1 ∨ sg = -1) (hsub : ∀ z ∈ J, sg * z.re < M) :
    ∀ z ∈ filledHull J, sg * z.re < M := by
  let H : Set ℂ := {z : ℂ | M ≤ sg * z.re}
  have hH_conv : Convex ℝ H := fun a ha b hb u v hu hv huv ↦ by
    simp only [H, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ha hb ⊢
    calc M = (u + v) * M := by rw [huv, one_mul]
      _ = u * M + v * M := add_mul u v M
      _ ≤ u * (sg * a.re) + v * (sg * b.re) :=
        add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)
      _ = sg * (u * a.re + v * b.re) := by ring
  have hH_ne : H.Nonempty := ⟨((sg * M : ℝ) : ℂ), by
    simp only [H, Set.mem_ofPred_eq, Complex.ofReal_re]
    rcases hsg with rfl | rfl <;> nlinarith⟩
  have hH_conn : IsConnected H := hH_conv.isConnected hH_ne
  have hH_disj : Disjoint H J :=
    Set.disjoint_left.mpr fun z hzH hzJ ↦ not_lt_of_ge hzH (hsub z hzJ)
  have hH_unbdd : ¬ Bornology.IsBounded H := fun hb ↦ by
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
    let t : ℝ := max (|M|) (|R|) + 1
    let z : ℂ := ((sg * t : ℝ) : ℂ)
    have hzH : z ∈ H := by
      simp only [H, Set.mem_ofPred_eq, z, Complex.ofReal_re]
      rcases hsg with rfl | rfl <;> nlinarith [le_max_left (|M|) (|R|), le_abs_self M,
        neg_le_abs M]
    have hle := Metric.mem_closedBall.mp (hR hzH)
    simp only [dist_zero_right, z, Complex.norm_real, Real.norm_eq_abs, abs_mul] at hle
    have hsg_abs : |sg| = 1 := by rcases hsg with rfl | rfl <;> norm_num
    rw [hsg_abs, one_mul, abs_of_pos (by positivity)] at hle
    linarith [le_max_right (|M|) (|R|), le_abs_self R]
  have hH_out : H ⊆ jordanOutside J := by
    rcases hJ.subset_jordanInside_or_jordanOutside hH_conn.isPreconnected hH_disj with
      hIn | hOut
    · exact absurd (hJ.isBounded_jordanInside.subset hIn) hH_unbdd
    · exact hOut
  intro z hzF
  by_contra hge; push Not at hge
  exact mem_jordanOutside_iff.mp (hH_out hge) hzF

end PlanarHulls

/-! ### Section 2: Innermost Bigon Structural Properties -/

section InnermostStructure

private lemma smul_halfPlanes_of_mem_axisStabilizer {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) {μ : PSL(2, ℝ)}
    (hμ : μ ∈ axisStabilizer g hg γ hγ hne) :
    μ • leftHalfPlane (hyperbolicAxisFrame g hg γ hγ hne) =
      leftHalfPlane (hyperbolicAxisFrame g hg γ hγ hne) ∧
    μ • rightHalfPlane (hyperbolicAxisFrame g hg γ hγ hne) =
      rightHalfPlane (hyperbolicAxisFrame g hg γ hγ hne) := by
  set h := hyperbolicAxisFrame g hg γ hγ hne
  obtain ⟨s, hs⟩ := exists_eq_conj_dilation_of_mem_axisStabilizer hg hγ hne hμ
  have hre_dil : ∀ z : ℍ, (((dilation s : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ • z).re =
      Real.exp (-s) * z.re := fun z ↦ by
    rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv, UpperHalfPlane.pslMk_smul]
    have hre := congrArg Complex.re (coe_dilation_smul (-s) z)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact hre
  have hdil_L : ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • leftHalfPlane 1 = leftHalfPlane 1 := by
    ext z; rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [mem_leftHalfPlane_iff, inv_one, one_smul, hre_dil]
    exact ⟨fun h1 ↦ by nlinarith [Real.exp_pos (-s)], fun h1 ↦ by nlinarith [Real.exp_pos (-s)]⟩
  have hdil_R : ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • rightHalfPlane 1 = rightHalfPlane 1 := by
    ext z; rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [mem_rightHalfPlane_iff, inv_one, one_smul, hre_dil]
    exact ⟨fun h1 ↦ by nlinarith [Real.exp_pos (-s)], fun h1 ↦ by nlinarith [Real.exp_pos (-s)]⟩
  constructor
  · rw [hs, show leftHalfPlane h = h • leftHalfPlane 1 by rw [smul_leftHalfPlane, mul_one],
      mul_smul, mul_smul, inv_smul_smul, hdil_L]
  · rw [hs, show rightHalfPlane h = h • rightHalfPlane 1 by rw [smul_rightHalfPlane, mul_one],
      mul_smul, mul_smul, inv_smul_smul, hdil_R]

/-- **Innermost bigon structural properties**: for an innermost bigon `(δ, t₁, t₂, s₁, s₂)` whose
open interior meets no translate of `L` or `Set.range c`, the open arc `c '' Ioo t₁ t₂` misses
every translate `δ' • L`, the parameter spans satisfy `t₂ - t₁ < 1` and `|s₂ - s₁| < ℓ`, the
covering projection `hyperbolicSurfaceProj` is injective on the compact filled bigon `F_B`, and
the traces of `p ⁻¹' Set.range f` and `p ⁻¹' G` on `F_B` are precisely the two boundary arcs. -/
theorem innermostBigon_structure {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t)
    (htrans : IsTransverseToGeodesicLifts hg γ.2 hne c)
    {δ : hyperbolicSurfaceGroup g hg} {t₁ t₂ s₁ s₂ : ℝ}
    (ht : t₁ < t₂)
    (hs₁ : c t₁ = geodesicLine ((δ : PSL(2, ℝ)) *
      hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) s₁)
    (hs₂ : c t₂ = geodesicLine ((δ : PSL(2, ℝ)) *
      hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) s₂)
    (hopen : ∀ t ∈ Set.Ioo t₁ t₂,
      c t ∉ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne)
    (hdisj_L : ∀ δ' : hyperbolicSurfaceGroup g hg,
      Disjoint ((δ' : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne)
        (UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe ''
          (c '' Set.Icc t₁ t₂ ∪
            geodesicLine ((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) ''
              Set.uIcc s₁ s₂))))
    (hdisj_c : ∀ η : hyperbolicSurfaceGroup g hg,
      Disjoint ((η : PSL(2, ℝ)) • Set.range c)
        (UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe ''
          (c '' Set.Icc t₁ t₂ ∪
            geodesicLine ((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) ''
              Set.uIcc s₁ s₂)))) :
    let h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
    let L := hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne
    let G := closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne
    let J_ℍ : Set ℍ := c '' Set.Icc t₁ t₂ ∪ geodesicLine ((δ : PSL(2, ℝ)) * h) '' Set.uIcc s₁ s₂
    let F_B : Set ℍ := UpperHalfPlane.coe ⁻¹' filledHull (UpperHalfPlane.coe '' J_ℍ)
    (∀ t ∈ Set.Ioo t₁ t₂, ∀ δ' : hyperbolicSurfaceGroup g hg, c t ∉ (δ' : PSL(2, ℝ)) • L) ∧
    t₂ - t₁ < 1 ∧
    |s₂ - s₁| < hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne ∧
    Set.InjOn (hyperbolicSurfaceProj g hg) F_B ∧
    F_B ∩ hyperbolicSurfaceProj g hg ⁻¹' Set.range f = c '' Set.Icc t₁ t₂ ∧
    F_B ∩ hyperbolicSurfaceProj g hg ⁻¹' G =
      geodesicLine ((δ : PSL(2, ℝ)) * h) '' Set.uIcc s₁ s₂ := by
  classical
  intro h L G J_ℍ F_B
  set ℓ := hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg (γ : PSL(2, ℝ)) γ.2 hne
  have hc_inj : Function.Injective c :=
    injective_equivariant_lift_of_injective_circleMap hg hf_inj hne hproj hper
  have hprim : IsPrimitiveHyp g hg (γ : PSL(2, ℝ)) :=
    isPrimitiveHyp_of_injective_circleMap hg hf_inj hne hproj hper
  have hax_disj := axis_disjoint_of_injective_circleMap hg hf_inj hne hproj hper
  have hopen_rg : ∀ t ∈ Set.Ioo t₁ t₂, c t ∉ Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h)) := by
    intro t ht'; rw [← smul_hyperbolicAxis_eq_range_geodesicLine]; exact hopen t ht'
  obtain ⟨hJ, hhalf⟩ := isJordanCurve_bigon hc_inj ht hs₁ hs₂ hopen_rg
  let I_B : Set ℍ := UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' J_ℍ)
  have hIB_conn : IsConnected I_B := isConnected_preimage_jordanInside hJ
  have hFB_comp : IsCompact F_B := isCompact_preimage_filledHull hJ
  -- (1) Open arc `c '' Ioo t₁ t₂` misses every deck translate `δ' • L`
  have hopen_all : ∀ t ∈ Set.Ioo t₁ t₂, ∀ δ' : hyperbolicSurfaceGroup g hg,
      c t ∉ (δ' : PSL(2, ℝ)) • L := by
    intro t htI δ' hmem
    have hIB_cov : I_B ⊆
        leftHalfPlane ((δ' : PSL(2, ℝ)) * h) ∪ rightHalfPlane ((δ' : PSL(2, ℝ)) * h) := by
      intro w hw
      have hnotL' : w ∉ (δ' : PSL(2, ℝ)) • L := fun h1 ↦ Set.disjoint_left.mp (hdisj_L δ') h1 hw
      rw [smul_hyperbolicAxis_eq_range_geodesicLine, mem_range_geodesicLine_iff] at hnotL'
      rcases lt_or_gt_of_ne hnotL' with hlt | hgt
      · exact Or.inl ((mem_leftHalfPlane_iff _ _).mpr hlt)
      · exact Or.inr ((mem_rightHalfPlane_iff _ _).mpr hgt)
    have hIB_side : I_B ⊆ leftHalfPlane ((δ' : PSL(2, ℝ)) * h) ∨
        I_B ⊆ rightHalfPlane ((δ' : PSL(2, ℝ)) * h) := by
      by_contra hboth; push Not at hboth
      obtain ⟨z₁, hz₁, hz₁nL⟩ := Set.not_subset.mp hboth.1
      obtain ⟨z₂, hz₂, hz₂nR⟩ := Set.not_subset.mp hboth.2
      obtain ⟨w, _, hwL, hwR⟩ := hIB_conn.isPreconnected _ _
        (isOpen_leftHalfPlane _) (isOpen_rightHalfPlane _) hIB_cov
        ⟨z₂, hz₂, (hIB_cov hz₂).resolve_right hz₂nR⟩
        ⟨z₁, hz₁, (hIB_cov hz₁).resolve_left hz₁nL⟩
      exact absurd ((mem_leftHalfPlane_iff _ w).mp hwL)
        (not_lt.mpr ((mem_rightHalfPlane_iff _ w).mp hwR).le)
    obtain ⟨ε', hε', hcr'⟩ :=
      exists_halfPlane_crossing_of_isTransverseToGeodesicLifts hg htrans hmem
    set ε'' : ℝ := min (ε' / 2) (min ((t - t₁) / 2) ((t₂ - t) / 2))
    have hε'' : 0 < ε'' :=
      lt_min (by linarith) (lt_min (by linarith [htI.1]) (by linarith [htI.2]))
    have hε''_1 : ε'' ≤ (t - t₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε''_2 : ε'' ≤ (t₂ - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hcl_arc : ∀ r ∈ Set.Icc t₁ t₂, c r ∈ closure I_B := fun r hr ↦ by
      have hmem_fr : (c r : ℂ) ∈ frontier (jordanInside (UpperHalfPlane.coe '' J_ℍ)) := by
        rw [hJ.frontier_jordanInside]; exact ⟨c r, Or.inl ⟨r, hr, rfl⟩, rfl⟩
      rw [_root_.mem_closure_iff]; intro V hV hrV
      obtain ⟨z, ⟨w, hwV, rfl⟩, hzI⟩ := _root_.mem_closure_iff.mp hmem_fr.1 _
        (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap V hV) ⟨c r, hrV, rfl⟩
      exact ⟨w, hwV, hzI⟩
    have htL : t - ε'' ∈ Set.Ioo (t - ε') t ∧ t - ε'' ∈ Set.Icc t₁ t₂ :=
      ⟨⟨by linarith [min_le_left (ε' / 2) (min ((t - t₁) / 2) ((t₂ - t) / 2))], by linarith⟩,
       ⟨by linarith, by linarith [htI.2]⟩⟩
    have htR : t + ε'' ∈ Set.Ioo t (t + ε') ∧ t + ε'' ∈ Set.Icc t₁ t₂ :=
      ⟨⟨by linarith, by linarith [min_le_left (ε' / 2) (min ((t - t₁) / 2) ((t₂ - t) / 2))]⟩,
       ⟨by linarith [htI.1], by linarith⟩⟩
    rcases hIB_side with hI_L | hI_R <;> rcases hcr' with ⟨hL, hR⟩ | ⟨hR, hL⟩
    · exact (mem_closure_leftHalfPlane_iff _ _).mp (closure_mono hI_L (hcl_arc _ htR.2))
        |>.not_gt ((mem_rightHalfPlane_iff _ _).mp (hR _ htR.1))
    · exact (mem_closure_leftHalfPlane_iff _ _).mp (closure_mono hI_L (hcl_arc _ htL.2))
        |>.not_gt ((mem_rightHalfPlane_iff _ _).mp (hR _ htL.1))
    · exact (mem_closure_rightHalfPlane_iff _ _).mp (closure_mono hI_R (hcl_arc _ htL.2))
        |>.not_gt ((mem_leftHalfPlane_iff _ _).mp (hL _ htL.1))
    · exact (mem_closure_rightHalfPlane_iff _ _).mp (closure_mono hI_R (hcl_arc _ htR.2))
        |>.not_gt ((mem_leftHalfPlane_iff _ _).mp (hL _ htR.1))
  -- (2) `t₂ - t₁ < 1`
  have ht_diff : t₂ - t₁ < 1 := by
    by_contra hge; push Not at hge
    have hct1_mem : c t₁ ∈ (δ : PSL(2, ℝ)) • L := by
      rw [smul_hyperbolicAxis_eq_range_geodesicLine]; exact ⟨s₁, hs₁.symm⟩
    have hct1_1 : c (t₁ + 1) ∈ ((γ * δ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • L := by
      rw [hper t₁, Subgroup.smul_def]
      obtain ⟨w, hwL, hweq⟩ := hct1_mem
      exact ⟨w, hwL, by dsimp only; rw [← hweq, Subgroup.coe_mul, mul_smul]⟩
    rcases lt_or_eq_of_le (show t₁ + 1 ≤ t₂ by linarith) with hlt | heq
    · exact hopen_all (t₁ + 1) ⟨by linarith, hlt⟩ (γ * δ) hct1_1
    · have hct2_mem : c t₂ ∈ (δ : PSL(2, ℝ)) • L := by
        rw [smul_hyperbolicAxis_eq_range_geodesicLine]; exact ⟨s₂, hs₂.symm⟩
      have hconj_stab : ((δ⁻¹ * γ * δ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) ∈
          axisStabilizer g hg (γ : PSL(2, ℝ)) γ.2 hne := by
        refine ⟨(δ⁻¹ * γ * δ).2, ?_⟩
        rcases hax_disj ((δ⁻¹ * γ * δ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ))
            (δ⁻¹ * γ * δ).2 with hst | hdj
        · exact hst
        · exfalso
          have h1 : (δ : PSL(2, ℝ))⁻¹ • c t₂ ∈
              ((δ⁻¹ * γ * δ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • L := by
            rw [← heq] at *; obtain ⟨w, hwL, hweq⟩ := hct1_1
            exact ⟨w, hwL, by
              rw [← hweq]; simp [Subgroup.coe_mul, mul_smul]⟩
          have h2 : (δ : PSL(2, ℝ))⁻¹ • c t₂ ∈ L := by
            obtain ⟨w, hwL, hweq⟩ := hct2_mem; rw [← hweq, inv_smul_smul]; exact hwL
          exact Set.disjoint_left.mp hdj h1 h2
      have hγ_pres :
          (γ : PSL(2, ℝ)) • leftHalfPlane ((δ : PSL(2, ℝ)) * h) =
            leftHalfPlane ((δ : PSL(2, ℝ)) * h) ∧
          (γ : PSL(2, ℝ)) • rightHalfPlane ((δ : PSL(2, ℝ)) * h) =
            rightHalfPlane ((δ : PSL(2, ℝ)) * h) := by
        obtain ⟨hL_st, hR_st⟩ := smul_halfPlanes_of_mem_axisStabilizer hg γ.2 hne hconj_stab
        have heq_γ : (γ : PSL(2, ℝ)) * (δ : PSL(2, ℝ)) =
            (δ : PSL(2, ℝ)) * ((δ⁻¹ * γ * δ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) := by
          simp [Subgroup.coe_mul, mul_assoc]
        constructor
        · rw [← smul_leftHalfPlane, ← mul_smul, heq_γ, mul_smul, hL_st]
        · rw [← smul_rightHalfPlane, ← mul_smul, heq_γ, mul_smul, hR_st]
      obtain ⟨ε', hε', hcr'⟩ :=
        exists_halfPlane_crossing_of_isTransverseToGeodesicLifts hg htrans hct1_mem
      set δt : ℝ := min (ε' / 2) (1 / 4)
      have hδt : 0 < δt := lt_min (by linarith) (by norm_num)
      have hδt_lt : δt < ε' := (min_le_left _ _).trans_lt (by linarith)
      have hδt_le : δt ≤ 1 / 4 := min_le_right _ _
      have hmem1 : t₁ + δt ∈ Set.Ioo t₁ t₂ := ⟨by linarith, by linarith⟩
      have hmem2 : t₂ - δt ∈ Set.Ioo t₁ t₂ := ⟨by linarith, by linarith⟩
      have hshift : c (t₂ - δt) = (γ : PSL(2, ℝ)) • c (t₁ - δt) := by
        rw [← heq, show t₁ + 1 - δt = (t₁ - δt) + 1 by ring, hper]; rfl
      have hdisj_LR : Disjoint (leftHalfPlane ((δ : PSL(2, ℝ)) * h))
          (rightHalfPlane ((δ : PSL(2, ℝ)) * h)) :=
        Set.disjoint_left.mpr fun z hL hR ↦
          absurd ((mem_leftHalfPlane_iff _ z).mp hL)
            (not_lt.mpr ((mem_rightHalfPlane_iff _ z).mp hR).le)
      rcases hhalf with ⟨_, hAL⟩ | ⟨_, hAR⟩ <;> rcases hcr' with ⟨hL, hR⟩ | ⟨hR, hL⟩
      · exact Set.disjoint_left.mp hdisj_LR
          (hAL ⟨t₁ + δt, hmem1, rfl⟩) (hR (t₁ + δt) ⟨by linarith, by linarith⟩)
      · have hR2 : c (t₂ - δt) ∈ rightHalfPlane ((δ : PSL(2, ℝ)) * h) := by
          rw [hshift, ← hγ_pres.2]
          exact Set.smul_mem_smul_set (hR (t₁ - δt) ⟨by linarith, by linarith⟩)
        exact Set.disjoint_left.mp hdisj_LR (hAL ⟨t₂ - δt, hmem2, rfl⟩) hR2
      · have hL2 : c (t₂ - δt) ∈ leftHalfPlane ((δ : PSL(2, ℝ)) * h) := by
          rw [hshift, ← hγ_pres.1]
          exact Set.smul_mem_smul_set (hL (t₁ - δt) ⟨by linarith, by linarith⟩)
        exact Set.disjoint_left.mp hdisj_LR hL2 (hAR ⟨t₂ - δt, hmem2, rfl⟩)
      · exact Set.disjoint_left.mp hdisj_LR
          (hL (t₁ + δt) ⟨by linarith, by linarith⟩) (hAR ⟨t₁ + δt, hmem1, rfl⟩)
  -- (3) No translate `η • Set.range c` meets the open geodesic edge `Ioo (min s₁ s₂) (max s₁ s₂)`
  have hno_c_openGeo : ∀ (η : hyperbolicSurfaceGroup g hg) (r : ℝ) (s : ℝ),
      s ∈ Set.Ioo (min s₁ s₂) (max s₁ s₂) →
      (η : PSL(2, ℝ)) • c r ≠ geodesicLine ((δ : PSL(2, ℝ)) * h) s := by
    intro η r s hs heq
    have hcr_mem : c r ∈ ((η⁻¹ * δ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • L := by
      rw [smul_hyperbolicAxis_eq_range_geodesicLine]
      refine ⟨s, ?_⟩
      have h1 := congrArg ((η : PSL(2, ℝ))⁻¹ • ·) heq
      rw [inv_smul_smul, smul_geodesicLine] at h1
      simpa [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using h1.symm
    obtain ⟨ε', hε', hcr'⟩ :=
      exists_halfPlane_crossing_of_isTransverseToGeodesicLifts hg htrans hcr_mem
    have hη_side : ∀ {t : ℝ},
        (c t ∈ leftHalfPlane (((η⁻¹ * δ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) * h) →
          (η : PSL(2, ℝ)) • c t ∈ leftHalfPlane ((δ : PSL(2, ℝ)) * h)) ∧
        (c t ∈ rightHalfPlane (((η⁻¹ * δ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) * h) →
          (η : PSL(2, ℝ)) • c t ∈ rightHalfPlane ((δ : PSL(2, ℝ)) * h)) := fun {t} ↦ by
      have hm : (η : PSL(2, ℝ)) * (((η⁻¹ * δ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) * h) =
          (δ : PSL(2, ℝ)) * h := by simp [Subgroup.coe_mul, mul_assoc]
      exact ⟨fun hL ↦ by
          have := Set.smul_mem_smul_set (a := (η : PSL(2, ℝ))) hL
          rwa [smul_leftHalfPlane, hm] at this,
        fun hR ↦ by
          have := Set.smul_mem_smul_set (a := (η : PSL(2, ℝ))) hR
          rwa [smul_rightHalfPlane, hm] at this⟩
    set k : PSL(2, ℝ) := ((δ : PSL(2, ℝ)) * h)⁻¹
    set z_s : ℍ := geodesicLine ((δ : PSL(2, ℝ)) * h) s
    have hzs_not_arc : z_s ∉ c '' Set.Icc t₁ t₂ := by
      rintro ⟨t, ⟨ht1, ht2⟩, hteq⟩
      rcases eq_or_lt_of_le ht1 with rfl | h1
      · have hs1 : s₁ = s := (isometry_geodesicLine _).injective (hs₁.symm.trans hteq)
        rcases le_total s₁ s₂ with h12 | h21
        · linarith [hs.1, min_eq_left h12]
        · linarith [hs.2, max_eq_left h21]
      · rcases eq_or_lt_of_le ht2 with rfl | h2
        · have hs2 : s₂ = s := (isometry_geodesicLine _).injective (hs₂.symm.trans hteq)
          rcases le_total s₁ s₂ with h12 | h21
          · linarith [hs.2, max_eq_right h12]
          · linarith [hs.1, min_eq_right h21]
        · exact hopen_rg t ⟨h1, h2⟩ ⟨s, hteq.symm⟩
    have harc_cl : IsClosed (UpperHalfPlane.coe '' (k • (c '' Set.Icc t₁ t₂))) :=
      (((isCompact_Icc.image c.continuous).image (continuous_const_smul k)).image
        UpperHalfPlane.continuous_coe).isClosed
    have hkz_not_arc : ((k • z_s : ℍ) : ℂ) ∉ UpperHalfPlane.coe '' (k • (c '' Set.Icc t₁ t₂)) := by
      rintro ⟨_, ⟨w, hw, rfl⟩, hweq⟩
      exact hzs_not_arc (MulAction.injective k (UpperHalfPlane.coe_injective hweq) ▸ hw)
    obtain ⟨ρ₁, hρ₁, hB_arc⟩ := Metric.isOpen_iff.mp harc_cl.isOpen_compl _ hkz_not_arc
    obtain ⟨ρ₂, hρ₂, _⟩ := Metric.isOpen_iff.mp
      (UpperHalfPlane.isOpenEmbedding_coe.isOpen_range) ((k • z_s : ℍ) : ℂ) ⟨k • z_s, rfl⟩
    set ρ : ℝ := min ρ₁ ρ₂
    have hρ : 0 < ρ := lt_min hρ₁ hρ₂
    obtain ⟨hJk, hIk, _⟩ := smul_jordan_upperHalfPlane k hJ
    have hkz_mem_Jk : ((k • z_s : ℍ) : ℂ) ∈ UpperHalfPlane.coe '' (k • J_ℍ) :=
      ⟨k • z_s, ⟨z_s, Or.inr ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩, rfl⟩, rfl⟩
    have hball_half : ∀ sg : ℝ, sg = 1 ∨ sg = -1 →
        (UpperHalfPlane.coe '' (k • I_B) ⊆ {w : ℂ | sg * w.re < 0}) →
        ∀ w ∈ Metric.ball ((k • z_s : ℍ) : ℂ) ρ, sg * w.re < 0 →
          w ∈ jordanInside (UpperHalfPlane.coe '' (k • J_ℍ)) := by
      intro sg hsg hI_sg w hwB hw_neg
      let B_neg : Set ℂ := Metric.ball ((k • z_s : ℍ) : ℂ) ρ ∩ {u : ℂ | sg * u.re < 0}
      have hBn_conv : Convex ℝ B_neg := (convex_ball _ _).inter fun a ha b hb u v hu hv huv ↦ by
        simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ha hb ⊢
        rcases eq_or_lt_of_le hu with rfl | hu'
        · have hv1 : v = 1 := by linarith
          subst hv1; nlinarith
        · rcases eq_or_lt_of_le hv with rfl | hv'
          · have hu1 : u = 1 := by linarith
            subst hu1; nlinarith
          · nlinarith
      have hBn_conn : IsConnected B_neg := hBn_conv.isConnected ⟨w, hwB, hw_neg⟩
      have hBn_disj : Disjoint B_neg (UpperHalfPlane.coe '' (k • J_ℍ)) := by
        rw [Set.disjoint_left]; rintro u ⟨huB, hu_neg⟩ ⟨_, ⟨v, hvJ, rfl⟩, rfl⟩
        rcases hvJ with hvC | ⟨s', _, rfl⟩
        · exact hB_arc (Metric.ball_subset_ball (min_le_left _ _) huB) ⟨k • v, ⟨v, hvC, rfl⟩, rfl⟩
        · have hre0 : ((k • geodesicLine ((δ : PSL(2, ℝ)) * h) s' : ℍ) : ℂ).re = 0 := by
            rw [smul_geodesicLine, inv_mul_cancel, geodesicLine_one_apply]
          change sg * ((k • geodesicLine ((δ : PSL(2, ℝ)) * h) s' : ℍ) : ℂ).re < 0 at hu_neg
          rw [hre0, mul_zero] at hu_neg; exact lt_irrefl 0 hu_neg
      rcases hJk.subset_jordanInside_or_jordanOutside hBn_conn.isPreconnected hBn_disj with
        hIn | hOut
      · exact hIn ⟨hwB, hw_neg⟩
      · exfalso
        have hmem_fr : ((k • z_s : ℍ) : ℂ) ∈
            frontier (jordanInside (UpperHalfPlane.coe '' (k • J_ℍ))) := by
          rw [hJk.frontier_jordanInside]; exact hkz_mem_Jk
        obtain ⟨u, huB, huIn⟩ := _root_.mem_closure_iff.mp hmem_fr.1
          (Metric.ball ((k • z_s : ℍ) : ℂ) ρ) Metric.isOpen_ball (Metric.mem_ball_self hρ)
        have hu_neg : sg * u.re < 0 := hI_sg (hIk.symm ▸ huIn)
        exact Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _)
          huIn (hOut ⟨huB, hu_neg⟩)
    have hcont_k : Continuous (fun t : ℝ ↦ ((k • ((η : PSL(2, ℝ)) • c t) : ℍ) : ℂ)) :=
      UpperHalfPlane.continuous_coe.comp
        ((continuous_const_smul k).comp ((continuous_const_smul _).comp c.continuous))
    obtain ⟨δr, hδr, hδr_ball⟩ := Metric.continuousAt_iff.mp hcont_k.continuousAt ρ hρ
    set τ : ℝ := min (ε' / 2) (δr / 2)
    have hτ : 0 < τ := lt_min (by linarith) (by linarith)
    have hball_t : ∀ t : ℝ, |t - r| < δr →
        ((k • ((η : PSL(2, ℝ)) • c t) : ℍ) : ℂ) ∈ Metric.ball ((k • z_s : ℍ) : ℂ) ρ := fun t ht ↦ by
      rw [Metric.mem_ball, show ((k • z_s : ℍ) : ℂ) = ((k • ((η : PSL(2, ℝ)) • c r) : ℍ) : ℂ) by
        rw [heq]]
      exact hδr_ball (by simpa [Real.dist_eq] using ht)
    have hcontra_t : ∀ (sg : ℝ), sg = 1 ∨ sg = -1 →
        (UpperHalfPlane.coe '' (k • I_B) ⊆ {w : ℂ | sg * w.re < 0}) →
        ∀ t : ℝ, |t - r| < δr → sg * ((k • ((η : PSL(2, ℝ)) • c t) : ℍ) : ℂ).re < 0 → False := by
      intro sg hsg hI_sg t ht hneg
      have hIn := hball_half sg hsg hI_sg _ (hball_t t ht) hneg
      rw [← hIk] at hIn
      obtain ⟨_, ⟨w, hwIB, rfl⟩, hweq⟩ := hIn
      have hw_eq : w = (η : PSL(2, ℝ)) • c t :=
        MulAction.injective k (UpperHalfPlane.coe_injective hweq)
      have hwIB' : (η : PSL(2, ℝ)) • c t ∈ I_B := hw_eq ▸ hwIB
      exact Set.disjoint_left.mp (hdisj_c η) ⟨c t, ⟨t, rfl⟩, rfl⟩ hwIB'
    rcases hhalf with ⟨hIL, _⟩ | ⟨hIR, _⟩
    · have hI_sg : UpperHalfPlane.coe '' (k • I_B) ⊆ {w : ℂ | (1 : ℝ) * w.re < 0} := by
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        change (1 : ℝ) * ((k • w : ℍ) : ℂ).re < 0
        rw [one_mul]; exact (mem_leftHalfPlane_iff _ w).mp (hIL hw)
      rcases hcr' with ⟨hL, _⟩ | ⟨_, hL⟩
      · exact hcontra_t 1 (Or.inl rfl) hI_sg (r - τ)
          (by rw [show r - τ - r = -τ by ring, abs_neg, abs_of_pos hτ]
              exact (min_le_right _ _).trans_lt (by linarith))
          (by rw [one_mul]; exact (mem_leftHalfPlane_iff _ _).mp
                ((hη_side).1 (hL (r - τ)
                  ⟨by linarith [min_le_left (ε' / 2) (δr / 2)], by linarith⟩)))
      · exact hcontra_t 1 (Or.inl rfl) hI_sg (r + τ)
          (by rw [show r + τ - r = τ by ring, abs_of_pos hτ]
              exact (min_le_right _ _).trans_lt (by linarith))
          (by rw [one_mul]; exact (mem_leftHalfPlane_iff _ _).mp
                ((hη_side).1 (hL (r + τ)
                  ⟨by linarith, by linarith [min_le_left (ε' / 2) (δr / 2)]⟩)))
    · have hI_sg : UpperHalfPlane.coe '' (k • I_B) ⊆ {w : ℂ | (-1 : ℝ) * w.re < 0} := by
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        change (-1 : ℝ) * ((k • w : ℍ) : ℂ).re < 0
        have hpos : 0 < ((k • w : ℍ) : ℂ).re := (mem_rightHalfPlane_iff _ w).mp (hIR hw)
        linarith
      rcases hcr' with ⟨_, hR⟩ | ⟨hR, _⟩
      · exact hcontra_t (-1) (Or.inr rfl) hI_sg (r + τ)
          (by rw [show r + τ - r = τ by ring, abs_of_pos hτ]
              exact (min_le_right _ _).trans_lt (by linarith))
          (by have hpos : 0 < ((k • ((η : PSL(2, ℝ)) • c (r + τ)) : ℍ) : ℂ).re :=
                (mem_rightHalfPlane_iff _ _).mp
                  ((hη_side).2 (hR (r + τ)
                    ⟨by linarith, by linarith [min_le_left (ε' / 2) (δr / 2)]⟩))
              linarith)
      · exact hcontra_t (-1) (Or.inr rfl) hI_sg (r - τ)
          (by rw [show r - τ - r = -τ by ring, abs_neg, abs_of_pos hτ]
              exact (min_le_right _ _).trans_lt (by linarith))
          (by have hpos : 0 < ((k • ((η : PSL(2, ℝ)) • c (r - τ)) : ℍ) : ℂ).re :=
                (mem_rightHalfPlane_iff _ _).mp
                  ((hη_side).2 (hR (r - τ)
                    ⟨by linarith [min_le_left (ε' / 2) (δr / 2)], by linarith⟩))
              linarith)
  -- (4) `|s₂ - s₁| < ℓ`
  have hs_diff : |s₂ - s₁| < ℓ := by
    by_contra hge; push Not at hge
    let γ_δ : hyperbolicSurfaceGroup g hg := δ * γ * δ⁻¹
    have hγδ_geo : ∀ s : ℝ, (γ_δ : PSL(2, ℝ)) • geodesicLine ((δ : PSL(2, ℝ)) * h) s =
        geodesicLine ((δ : PSL(2, ℝ)) * h) (s + ℓ) := fun s ↦ by
      have h1 : (γ : PSL(2, ℝ)) • geodesicLine h s = geodesicLine h (s + ℓ) :=
        smul_geodesicLine_hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne s
      rw [← smul_geodesicLine, ← mul_smul,
        show (γ_δ : PSL(2, ℝ)) * (δ : PSL(2, ℝ)) = (δ : PSL(2, ℝ)) * (γ : PSL(2, ℝ)) by
          simp [γ_δ, Subgroup.coe_mul, mul_assoc],
        mul_smul, h1, smul_geodesicLine]
    have hnot_eq_end : ∀ (η : hyperbolicSurfaceGroup g hg) (a b : ℝ),
        a ∈ Set.Icc t₁ t₂ → b ∈ Set.Icc t₁ t₂ → a ≠ b →
        (η : PSL(2, ℝ)) • c a ≠ c b := by
      intro η a b ha hb hab heq
      have hp : f (Circle.exp (2 * Real.pi * a)) = f (Circle.exp (2 * Real.pi * b)) := by
        rw [← hproj a, ← hproj b, ← heq]; exact (hyperbolicSurfaceProj_smul g hg η (c a)).symm
      obtain ⟨m, hm⟩ := circleExp2Pi_eq_iff.mp (hf_inj hp)
      have hm0 : m = 0 := by
        have h1 : |(m : ℝ)| < 1 := by
          rw [show (m : ℝ) = a - b by linarith, abs_lt]
          exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
        have h3 : (-1 : ℤ) < m := by exact_mod_cast (abs_lt.mp h1).1
        have h4 : m < (1 : ℤ) := by exact_mod_cast (abs_lt.mp h1).2
        omega
      rw [hm0, Int.cast_zero, add_zero] at hm; exact hab hm
    rcases le_total s₁ s₂ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hge
      rcases lt_or_eq_of_le (show s₁ + ℓ ≤ s₂ by linarith) with hlt | heq
      · exact hno_c_openGeo γ_δ t₁ (s₁ + ℓ)
          ⟨by rw [min_eq_left hle]; linarith, by rw [max_eq_right hle]; exact hlt⟩
          (by rw [hs₁, hγδ_geo])
      · exact hnot_eq_end γ_δ t₁ t₂ ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.ne
          (by rw [hs₁, hγδ_geo, heq, ← hs₂])
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hge
      rcases lt_or_eq_of_le (show s₂ + ℓ ≤ s₁ by linarith) with hlt | heq
      · exact hno_c_openGeo γ_δ t₂ (s₂ + ℓ)
          ⟨by rw [min_eq_right hle]; linarith, by rw [max_eq_left hle]; exact hlt⟩
          (by rw [hs₂, hγδ_geo])
      · exact hnot_eq_end γ_δ t₂ t₁ ⟨ht.le, le_rfl⟩ ⟨le_rfl, ht.le⟩ ht.ne.symm
          (by rw [hs₂, hγδ_geo, heq, ← hs₁])
  -- (5) Axis stabilizer is `zpowers γ` (since `γ` is primitive)
  have hstab_zpow : ∀ μ : hyperbolicSurfaceGroup g hg,
      (μ : PSL(2, ℝ)) • L = L → ∃ m : ℤ, (μ : PSL(2, ℝ)) = (γ : PSL(2, ℝ)) ^ m := by
    intro μ hμL
    obtain ⟨δ₀, _, hgen, k, hk1, hk_eq⟩ :=
      exists_primitive_generator_axisStabilizer hg γ.2 hne
    have hk1' : k = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ k := by omega
      have hδ₀_mem : δ₀ ∈ hyperbolicSurfaceGroup g hg :=
        axisStabilizer_le_hyperbolicSurfaceGroup g hg (γ : PSL(2, ℝ)) γ.2 hne
          (hgen ▸ Subgroup.mem_zpowers δ₀)
      exact hprim.2.2 δ₀ hδ₀_mem k hge2 hk_eq
    rw [hk1', pow_one] at hk_eq; subst hk_eq
    have hmem : (μ : PSL(2, ℝ)) ∈ Subgroup.zpowers (γ : PSL(2, ℝ)) := hgen ▸ ⟨μ.2, hμL⟩
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
    exact ⟨m, hm.symm⟩
  -- (6) `F_B ∩ p⁻¹(range f) = c '' Icc t₁ t₂` and `F_B ∩ p⁻¹(G) = geo '' uIcc s₁ s₂`
  have hF_inter_c : F_B ∩ hyperbolicSurfaceProj g hg ⁻¹' Set.range f = c '' Set.Icc t₁ t₂ := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_range]
    constructor
    · rintro ⟨hzF, u, hu⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      set r := θ / (2 * Real.pi)
      have hpr : hyperbolicSurfaceProj g hg (c r) = hyperbolicSurfaceProj g hg z := by
        rw [hproj r, show 2 * Real.pi * r = θ by dsimp [r]; field_simp [h2pi], hu]
      obtain ⟨η, hη⟩ := (hyperbolicSurfaceProj_eq_iff g hg z (c r)).mp hpr.symm
      have hz_eq : z = (η : PSL(2, ℝ)) • c r := hη.symm
      have hz_notIB : z ∉ I_B := fun hzIB ↦
        Set.disjoint_left.mp (hdisj_c η) ⟨c r, ⟨r, rfl⟩, hz_eq.symm⟩ hzIB
      have hzJ : z ∈ J_ℍ := by
        have hF_eq : (z : ℂ) ∈ jordanInside (UpperHalfPlane.coe '' J_ℍ) ∪
            UpperHalfPlane.coe '' J_ℍ := by rw [jordanInside_union_self]; exact hzF
        rcases hF_eq with hzI | ⟨w, hwJ, hweq⟩
        · exact absurd hzI hz_notIB
        · exact UpperHalfPlane.coe_injective hweq ▸ hwJ
      rcases hzJ with hC | ⟨s, hs_uIcc, rfl⟩
      · exact hC
      · by_cases h1 : s = s₁
        · rw [h1, ← hs₁]; exact ⟨t₁, ⟨le_rfl, ht.le⟩, rfl⟩
        · by_cases h2 : s = s₂
          · rw [h2, ← hs₂]; exact ⟨t₂, ⟨ht.le, le_rfl⟩, rfl⟩
          · exfalso
            have hs_oo : s ∈ Set.Ioo (min s₁ s₂) (max s₁ s₂) := by
              rw [Set.mem_uIcc] at hs_uIcc
              have hsne : s₁ ≠ s₂ := fun h0 ↦ ht.ne (hc_inj (hs₁.trans (h0 ▸ hs₂.symm)))
              rcases lt_or_gt_of_ne hsne with hlt | hgt
              · rw [min_eq_left hlt.le, max_eq_right hlt.le]
                rcases hs_uIcc with ⟨a1, a2⟩ | ⟨a1, a2⟩
                · exact ⟨lt_of_le_of_ne a1 (Ne.symm h1), lt_of_le_of_ne a2 h2⟩
                · linarith
              · rw [min_eq_right hgt.le, max_eq_left hgt.le]
                rcases hs_uIcc with ⟨a1, a2⟩ | ⟨a1, a2⟩
                · linarith
                · exact ⟨lt_of_le_of_ne a1 (Ne.symm h2), lt_of_le_of_ne a2 h1⟩
            exact hno_c_openGeo η r s hs_oo hz_eq.symm
    · rintro ⟨t, htI, rfl⟩
      exact ⟨subset_filledHull ⟨c t, Or.inl ⟨t, htI, rfl⟩, rfl⟩, _, (hproj t).symm⟩
  have hF_inter_G : F_B ∩ hyperbolicSurfaceProj g hg ⁻¹' G =
      geodesicLine ((δ : PSL(2, ℝ)) * h) '' Set.uIcc s₁ s₂ := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hzF, hzG⟩
      dsimp only [G] at hzG; rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hzG
      obtain ⟨w, hwL, hweq⟩ := hzG
      obtain ⟨δ', hδ'⟩ := (hyperbolicSurfaceProj_eq_iff g hg z w).mp hweq.symm
      have hzL' : z ∈ (δ' : PSL(2, ℝ)) • L := ⟨w, hwL, hδ'⟩
      have hz_notIB : z ∉ I_B := fun hzIB ↦ Set.disjoint_left.mp (hdisj_L δ') hzL' hzIB
      have hzJ : z ∈ J_ℍ := by
        have hF_eq : (z : ℂ) ∈ jordanInside (UpperHalfPlane.coe '' J_ℍ) ∪
            UpperHalfPlane.coe '' J_ℍ := by rw [jordanInside_union_self]; exact hzF
        rcases hF_eq with hzI | ⟨v, hvJ, hveq⟩
        · exact absurd hzI hz_notIB
        · exact UpperHalfPlane.coe_injective hveq ▸ hvJ
      rcases hzJ with ⟨t, ⟨ht1, ht2⟩, rfl⟩ | hgeo
      · rcases eq_or_lt_of_le ht1 with rfl | h1
        · exact ⟨s₁, Set.left_mem_uIcc, hs₁.symm⟩
        · rcases eq_or_lt_of_le ht2 with rfl | h2
          · exact ⟨s₂, Set.right_mem_uIcc, hs₂.symm⟩
          · exact absurd hzL' (hopen_all t ⟨h1, h2⟩ δ')
      · exact hgeo
    · rintro ⟨s, hs, rfl⟩
      refine ⟨subset_filledHull ⟨_, Or.inr ⟨s, hs, rfl⟩, rfl⟩, ?_⟩
      dsimp only [G]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]
      refine ⟨geodesicLine h s, ⟨s, rfl⟩, ?_⟩
      rw [← smul_geodesicLine]; exact (hyperbolicSurfaceProj_smul g hg δ _).symm
  -- (7) `Set.InjOn (hyperbolicSurfaceProj g hg) F_B`
  have hF_inj : Set.InjOn (hyperbolicSurfaceProj g hg) F_B := by
    intro z₁ hz₁ z₂ hz₂ hp
    obtain ⟨μ, hμ⟩ := (hyperbolicSurfaceProj_eq_iff g hg z₂ z₁).mp hp.symm
    by_cases hμ1 : μ = 1
    · rw [hμ1, one_smul] at hμ; exact hμ
    · exfalso
      have hμ_ne1 : (μ : PSL(2, ℝ)) ≠ 1 := fun h1 ↦ hμ1 (Subtype.ext h1)
      have hμ_coe : (μ : PSL(2, ℝ)) • z₁ = z₂ := hμ
      have hnot_IB : z₁ ∉ I_B := by
        intro hz₁I
        have hμIB_ne : ((μ : PSL(2, ℝ)) • I_B ∩ I_B).Nonempty := by
          have hz₂I : z₂ ∈ I_B := by
            have hF_eq : (z₂ : ℂ) ∈ jordanInside (UpperHalfPlane.coe '' J_ℍ) ∪
                UpperHalfPlane.coe '' J_ℍ := by rw [jordanInside_union_self]; exact hz₂
            rcases hF_eq with hI | ⟨w, hwJ, hweq⟩
            · exact hI
            · exfalso
              have hw_eq : z₂ = w := UpperHalfPlane.coe_injective hweq.symm
              have hz₁_eq : z₁ = (μ : PSL(2, ℝ))⁻¹ • w := by
                rw [← hw_eq, ← hμ_coe, inv_smul_smul]
              rcases hwJ with ⟨t, _, rfl⟩ | ⟨s, _, rfl⟩
              · exact Set.disjoint_left.mp (hdisj_c μ⁻¹) ⟨c t, ⟨t, rfl⟩, hz₁_eq.symm⟩ hz₁I
              · exact Set.disjoint_left.mp (hdisj_L (μ⁻¹ * δ))
                  ⟨geodesicLine h s, ⟨s, rfl⟩, by
                    rw [hz₁_eq, ← smul_geodesicLine, ← mul_smul]; rfl⟩ hz₁I
          exact ⟨z₂, ⟨z₁, hz₁I, hμ_coe⟩, hz₂I⟩
        obtain ⟨hJμ, hIμ, _⟩ := smul_jordan_upperHalfPlane (μ : PSL(2, ℝ)) hJ
        have hIB_disj_Jμ : Disjoint (UpperHalfPlane.coe '' I_B)
            (UpperHalfPlane.coe '' ((μ : PSL(2, ℝ)) • J_ℍ)) := by
          rw [Set.disjoint_left]
          rintro _ ⟨w₁, hw₁I, rfl⟩ ⟨_, ⟨w₂, hw₂J, rfl⟩, heq⟩
          have hw_eq : w₁ = (μ : PSL(2, ℝ)) • w₂ := UpperHalfPlane.coe_injective heq.symm
          rcases hw₂J with ⟨t, _, rfl⟩ | ⟨s, _, rfl⟩
          · exact Set.disjoint_left.mp (hdisj_c μ) ⟨c t, ⟨t, rfl⟩, hw_eq.symm⟩ hw₁I
          · exact Set.disjoint_left.mp (hdisj_L (μ * δ))
              ⟨geodesicLine h s, ⟨s, rfl⟩, by
                rw [hw_eq, ← smul_geodesicLine, ← mul_smul]; simp [Subgroup.coe_mul]⟩ hw₁I
        have hIB_sub_μ : I_B ⊆ (μ : PSL(2, ℝ)) • I_B := by
          have hconn_c : IsConnected (UpperHalfPlane.coe '' I_B) :=
            hIB_conn.image _ UpperHalfPlane.continuous_coe.continuousOn
          rcases hJμ.subset_jordanInside_or_jordanOutside hconn_c.isPreconnected hIB_disj_Jμ with
            hIn | hOut
          · intro w hw
            have hwμ := hIn ⟨w, hw, rfl⟩; rw [← hIμ] at hwμ
            obtain ⟨_, ⟨v, hvI, rfl⟩, hveq⟩ := hwμ
            exact ⟨v, hvI, UpperHalfPlane.coe_injective hveq⟩
          · exfalso
            obtain ⟨w, hw1, hw2⟩ := hμIB_ne
            exact Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _)
              (hIμ ▸ ⟨w, hw1, rfl⟩) (hOut ⟨w, hw2, rfl⟩)
        have hμ_sub_IB : (μ : PSL(2, ℝ)) • I_B ⊆ I_B := by
          have hconn_c : IsConnected (UpperHalfPlane.coe '' ((μ : PSL(2, ℝ)) • I_B)) :=
            (hIB_conn.image _ (continuous_const_smul _).continuousOn).image _
              UpperHalfPlane.continuous_coe.continuousOn
          have hdisj_J : Disjoint (UpperHalfPlane.coe '' ((μ : PSL(2, ℝ)) • I_B))
              (UpperHalfPlane.coe '' J_ℍ) := by
            rw [Set.disjoint_left]
            rintro _ ⟨_, ⟨w₁, hw₁I, rfl⟩, rfl⟩ ⟨w₂, hw₂J, heq⟩
            have hw_eq : w₁ = (μ : PSL(2, ℝ))⁻¹ • w₂ := by
              have h1 : (μ : PSL(2, ℝ)) • w₁ = w₂ := UpperHalfPlane.coe_injective heq.symm
              rw [← h1, inv_smul_smul]
            rcases hw₂J with ⟨t, _, rfl⟩ | ⟨s, _, rfl⟩
            · exact Set.disjoint_left.mp (hdisj_c μ⁻¹) ⟨c t, ⟨t, rfl⟩, hw_eq.symm⟩ hw₁I
            · exact Set.disjoint_left.mp (hdisj_L (μ⁻¹ * δ))
                ⟨geodesicLine h s, ⟨s, rfl⟩, by
                  rw [hw_eq, ← smul_geodesicLine, ← mul_smul]; rfl⟩ hw₁I
          rcases hJ.subset_jordanInside_or_jordanOutside hconn_c.isPreconnected hdisj_J with
            hIn | hOut
          · intro w hw; exact hIn ⟨w, hw, rfl⟩
          · exfalso
            obtain ⟨w, hw1, hw2⟩ := hμIB_ne
            exact Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _)
              hw2 (hOut ⟨w, hw1, rfl⟩)
        have hμ_eq : (μ : PSL(2, ℝ)) • I_B = I_B := Subset.antisymm hμ_sub_IB hIB_sub_μ
        have hpow_IB : ∀ n : ℕ, ((μ ^ n : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • z₁ ∈ I_B := by
          intro n; induction n with
          | zero => simpa using hz₁I
          | succ n ih =>
            rw [pow_succ', Subgroup.coe_mul, mul_smul, ← hμ_eq]
            exact Set.smul_mem_smul_set ih
        have hfin_G : ({η : hyperbolicSurfaceGroup g hg |
            (η • ({z₁} : Set ℍ) ∩ F_B).Nonempty}).Finite :=
          (ProperlyDiscontinuousSMul.finite_disjoint_inter_image
            (Γ := hyperbolicSurfaceGroup g hg) isCompact_singleton hFB_comp).subset fun η hη ↦ by
              simpa [Set.nonempty_iff_ne_empty] using hη
        have hpow_inj : Function.Injective (fun n : ℕ ↦ μ ^ n) := fun a b hab ↦ by
          by_contra hne_ab
          have hab' : μ ^ a = μ ^ b := hab
          have h1 : (μ : PSL(2, ℝ)) ^ ((a : ℤ) - (b : ℤ)) = 1 := by
            have : μ ^ ((a : ℤ) - (b : ℤ)) = 1 := by
              rw [zpow_sub, zpow_natCast, zpow_natCast, hab', mul_inv_cancel]
            simpa using congrArg Subtype.val this
          exact zpow_ne_one_of_mem_hyperbolicSurfaceGroup hg μ.2 hμ_ne1
            (sub_ne_zero.mpr (by exact_mod_cast hne_ab)) h1
        have hinf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
        have hsub_fin : (Set.univ : Set ℕ) ⊆ (fun n : ℕ ↦ μ ^ n) ⁻¹'
            {η : hyperbolicSurfaceGroup g hg | (η • ({z₁} : Set ℍ) ∩ F_B).Nonempty} := fun n _ ↦
          ⟨(μ ^ n) • z₁, ⟨z₁, rfl, rfl⟩, jordanInside_subset_filledHull _ (hpow_IB n)⟩
        exact hinf ((hfin_G.preimage hpow_inj.injOn).subset hsub_fin)
      have hz₁J : z₁ ∈ J_ℍ := by
        have hF_eq : (z₁ : ℂ) ∈ jordanInside (UpperHalfPlane.coe '' J_ℍ) ∪
            UpperHalfPlane.coe '' J_ℍ := by rw [jordanInside_union_self]; exact hz₁
        rcases hF_eq with hI | ⟨w, hwJ, hweq⟩
        · exact absurd hI hnot_IB
        · exact UpperHalfPlane.coe_injective hweq ▸ hwJ
      rcases hz₁J with ⟨a, haI, rfl⟩ | ⟨sa, hsa, rfl⟩
      · have hz₂_c : z₂ ∈ c '' Set.Icc t₁ t₂ := by
          rw [← hF_inter_c]; refine ⟨hz₂, ?_⟩
          change hyperbolicSurfaceProj g hg z₂ ∈ Set.range f
          rw [← hp]; exact ⟨_, (hproj a).symm⟩
        obtain ⟨b, hbI, rfl⟩ := hz₂_c
        have hp_f : f (Circle.exp (2 * Real.pi * a)) = f (Circle.exp (2 * Real.pi * b)) := by
          rw [← hproj a, ← hproj b, hp]
        obtain ⟨m, hm⟩ := circleExp2Pi_eq_iff.mp (hf_inj hp_f)
        have hm0 : m = 0 := by
          have h1 : |(m : ℝ)| < 1 := by
            rw [show (m : ℝ) = a - b by linarith, abs_lt]
            exact ⟨by linarith [haI.1, hbI.2], by linarith [haI.2, hbI.1]⟩
          have h2 : (-1 : ℤ) < m := by exact_mod_cast (abs_lt.mp h1).1
          have h3 : m < (1 : ℤ) := by exact_mod_cast (abs_lt.mp h1).2
          omega
        rw [hm0, Int.cast_zero, add_zero] at hm; subst hm
        exact hμ1 ((Subgroup.eq_bot_iff_forall _).mp
          (stabilizer_hyperbolicSurfaceGroup_eq_bot g hg (c a)) μ hμ)
      · have hz₂_G : z₂ ∈ geodesicLine ((δ : PSL(2, ℝ)) * h) '' Set.uIcc s₁ s₂ := by
          rw [← hF_inter_G]; refine ⟨hz₂, ?_⟩
          change hyperbolicSurfaceProj g hg z₂ ∈ G
          rw [← hp]; dsimp only [G]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]
          refine ⟨geodesicLine h sa, ⟨sa, rfl⟩, ?_⟩
          rw [← smul_geodesicLine]; exact (hyperbolicSurfaceProj_smul g hg δ _).symm
        obtain ⟨sb, hsb, rfl⟩ := hz₂_G
        have hconj_eq : ((δ⁻¹ * μ * δ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) •
            geodesicLine h sa = geodesicLine h sb := by
          have h1 := congrArg ((δ : PSL(2, ℝ))⁻¹ • ·) hμ_coe
          rw [← smul_geodesicLine (δ : PSL(2, ℝ)) h sb, inv_smul_smul] at h1
          rw [← h1, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, mul_smul,
            smul_geodesicLine]
        have hconj_L : ((δ⁻¹ * μ * δ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • L = L := by
          rcases hax_disj ((δ⁻¹ * μ * δ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ))
              (δ⁻¹ * μ * δ).2 with hst | hdj
          · exact hst
          · exfalso
            exact Set.disjoint_left.mp hdj ⟨geodesicLine h sa, ⟨sa, rfl⟩, hconj_eq⟩ ⟨sb, rfl⟩
        obtain ⟨m, hm⟩ := hstab_zpow (δ⁻¹ * μ * δ) hconj_L
        have hm_ne : m ≠ 0 := fun h0 ↦ by
          rw [h0, zpow_zero] at hm
          have h1 : (μ : PSL(2, ℝ)) = 1 := by
            have := congrArg (fun x : PSL(2, ℝ) ↦ (δ : PSL(2, ℝ)) * x * (δ : PSL(2, ℝ))⁻¹) hm
            simpa [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using this
          exact hμ_ne1 h1
        have hsb_eq : sb = sa + (m : ℝ) * ℓ := by
          have h1 : geodesicLine h sb = ((γ : PSL(2, ℝ)) ^ m) • geodesicLine h sa := by
            rw [← hm, hconj_eq]
          rw [zpow_smul_geodesicLine_hyperbolicAxisFrame hg γ.2 hne m sa] at h1
          exact (isometry_geodesicLine h).injective h1
        have hdiff_le : |sb - sa| ≤ |s₂ - s₁| := by
          rw [Set.mem_uIcc] at hsa hsb; rw [abs_le]
          rcases le_total s₁ s₂ with h12 | h12
          · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
            rcases hsa with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hsb with ⟨_, _⟩ | ⟨_, _⟩ <;>
              constructor <;> linarith
          · rw [abs_of_nonpos (sub_nonpos.mpr h12)]
            rcases hsa with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hsb with ⟨_, _⟩ | ⟨_, _⟩ <;>
              constructor <;> linarith
        have hdiff_ge : ℓ ≤ |sb - sa| := by
          rw [hsb_eq, add_sub_cancel_left, abs_mul, abs_of_pos hℓ]
          have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
          nlinarith
        linarith
  exact ⟨hopen_all, ht_diff, hs_diff, hF_inj, hF_inter_c, hF_inter_G⟩

/-- Any closed geodesic `closedGeodesicSet hg γ'` disjoint from `Set.range f ∪ G` is automatically
disjoint from the surface projection of any bigon filled hull between `c` and `δ • L`. -/
theorem disjoint_closedGeodesic_filledHull_bigon {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)}
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    {δ : hyperbolicSurfaceGroup g hg} {t₁ t₂ s₁ s₂ : ℝ}
    (hJ : IsJordanCurve (UpperHalfPlane.coe '' (c '' Set.Icc t₁ t₂ ∪
      geodesicLine ((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) ''
        Set.uIcc s₁ s₂)))
    {γ' : PSL(2, ℝ)} (hγ' : γ' ∈ hyperbolicSurfaceGroup g hg) (hne' : γ' ≠ 1)
    (hdisj_f : Disjoint (closedGeodesicSet hg γ' hγ' hne') (Set.range f))
    (hdisj_G : Disjoint (closedGeodesicSet hg γ' hγ' hne')
      (closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne)) :
    Disjoint (closedGeodesicSet hg γ' hγ' hne')
      (hyperbolicSurfaceProj g hg '' (UpperHalfPlane.coe ⁻¹' filledHull (UpperHalfPlane.coe ''
        (c '' Set.Icc t₁ t₂ ∪
          geodesicLine ((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) ''
            Set.uIcc s₁ s₂)))) := by
  set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
  set J_ℍ := c '' Set.Icc t₁ t₂ ∪ geodesicLine ((δ : PSL(2, ℝ)) * h) '' Set.uIcc s₁ s₂
  rw [Set.disjoint_left]
  rintro x hxG' ⟨z, hzF, rfl⟩
  rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxG'
  obtain ⟨w, hwL', hweq⟩ := hxG'
  obtain ⟨η, hη⟩ := (hyperbolicSurfaceProj_eq_iff g hg z w).mp hweq.symm
  set h' := hyperbolicAxisFrame g hg γ' hγ' hne'
  let A' : Set ℂ := UpperHalfPlane.coe '' Set.range (geodesicLine ((η : PSL(2, ℝ)) * h'))
  have hA'_conn : IsConnected A' := by
    have hrg : IsConnected (Set.range (geodesicLine ((η : PSL(2, ℝ)) * h'))) := by
      rw [← Set.image_univ]
      exact isConnected_univ.image _ (isometry_geodesicLine _).continuous.continuousOn
    exact hrg.image _ UpperHalfPlane.continuous_coe.continuousOn
  have hA'_disj : Disjoint A' (UpperHalfPlane.coe '' J_ℍ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩ ⟨v, hvJ, hveq⟩
    have hv_eq : geodesicLine ((η : PSL(2, ℝ)) * h') u = v :=
      UpperHalfPlane.coe_injective hveq.symm
    have hp_G' : hyperbolicSurfaceProj g hg v ∈ closedGeodesicSet hg γ' hγ' hne' := by
      rw [← hv_eq, closedGeodesicSet_eq_image_hyperbolicAxis]
      refine ⟨geodesicLine h' u, ⟨u, rfl⟩, ?_⟩
      rw [← smul_geodesicLine]; exact (hyperbolicSurfaceProj_smul g hg η _).symm
    rcases hvJ with ⟨t, _, rfl⟩ | ⟨s, _, rfl⟩
    · exact Set.disjoint_left.mp hdisj_f hp_G' ⟨_, (hproj t).symm⟩
    · refine Set.disjoint_left.mp hdisj_G hp_G' ?_
      rw [closedGeodesicSet_eq_image_hyperbolicAxis]
      refine ⟨geodesicLine h s, ⟨s, rfl⟩, ?_⟩
      rw [← smul_geodesicLine]; exact (hyperbolicSurfaceProj_smul g hg δ _).symm
  have hz_A' : (z : ℂ) ∈ A' := by
    rw [hyperbolicAxis_def] at hwL'; obtain ⟨u, rfl⟩ := hwL'
    have hη' : (η : PSL(2, ℝ)) • geodesicLine h' u = z := hη
    exact ⟨z, ⟨u, by rw [← hη', smul_geodesicLine]⟩, rfl⟩
  rcases hJ.subset_jordanInside_or_jordanOutside hA'_conn.isPreconnected hA'_disj with hIn | hOut
  · have hK : IsCompact (UpperHalfPlane.coe ⁻¹' filledHull (UpperHalfPlane.coe '' J_ℍ)) :=
      isCompact_preimage_filledHull hJ
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (geodesicLine ((η : PSL(2, ℝ)) * h') 0)
    have hmem : geodesicLine ((η : PSL(2, ℝ)) * h') (max R 0 + 1) ∈
        UpperHalfPlane.coe ⁻¹' filledHull (UpperHalfPlane.coe '' J_ℍ) :=
      jordanInside_subset_filledHull _ (hIn ⟨_, ⟨max R 0 + 1, rfl⟩, rfl⟩)
    have hle := Metric.mem_closedBall.mp (hR hmem)
    rw [(isometry_geodesicLine _).dist_eq, Real.dist_eq, sub_zero,
      abs_of_pos (by linarith [le_max_right R 0])] at hle
    linarith [le_max_left R 0]
  · exact mem_jordanOutside_iff.mp (hOut hz_A') hzF

end InnermostStructure

/-! ### Section 3: Planar Enlarged Bigon Construction -/

section EnlargedBigon

/-- **Planar enlarged bigon**: given an injective continuous curve `cK : C(ℝ, ℂ)` forming a Jordan
bigon `JK = cK '' Icc t₁ t₂ ∪ verticalSegment` along the imaginary axis with interior on
`{sg * z.re < 0}` and transverse extensions into `{sg * z.re > 0}` on `(t₁ - ε₀, t₁)` and
`(t₂, t₂ + ε₀)`, constructs an enlarged Jordan bigon `α_s ∪ β_s` inside any open
`U₀ ⊇ filledHull JK` with `β_s = segment ℝ (cK a_s) (cK b_s) ⊆ {sg * z.re = δ_x}` (`δ_x > 0`),
isolating `C_cl \ α_s` from `filledHull (α_s ∪ β_s)`. -/
theorem exists_enlarged_bigon_complex
    {cK : C(ℝ, ℂ)} (hcK_inj : Function.Injective cK)
    {t₁ t₂ y₁ y₂ sg ε₀ : ℝ} (ht : t₁ < t₂) (hε₀ : 0 < ε₀) (hy_ne : y₁ ≠ y₂)
    (hsg : sg = 1 ∨ sg = -1)
    (hcK_t₁_re : (cK t₁).re = 0) (hcK_t₂_re : (cK t₂).re = 0)
    (hcK_t₁_im : (cK t₁).im = y₁) (hcK_t₂_im : (cK t₂).im = y₂)
    (hcK_Ioo_sg : ∀ t ∈ Set.Ioo t₁ t₂, sg * (cK t).re < 0)
    (htr_left : ∀ t ∈ Set.Ico (t₁ - ε₀) t₁, 0 < sg * (cK t).re)
    (htr_right : ∀ t ∈ Set.Ioc t₂ (t₂ + ε₀), 0 < sg * (cK t).re)
    (hε₀_L : ∀ t ∈ Set.Icc (t₁ - ε₀) t₁, |(cK t).im - y₁| < |y₂ - y₁| / 4)
    (hε₀_R : ∀ t ∈ Set.Icc t₂ (t₂ + ε₀), |(cK t).im - y₂| < |y₂ - y₁| / 4)
    {JK U₀ C_cl : Set ℂ} (hJK : IsJordanCurve JK) (hU₀_open : IsOpen U₀)
    (hFK_U₀ : filledHull JK ⊆ U₀)
    (hct₁_fill : cK t₁ ∈ filledHull JK) (hct₂_fill : cK t₂ ∈ filledHull JK)
    (harc_fill : ∀ t ∈ Set.Icc t₁ t₂, cK t ∈ filledHull JK)
    (hvert_fill : ∀ y ∈ Set.Icc (min y₁ y₂) (max y₁ y₂),
      ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ filledHull JK)
    (hCcl_closed : IsClosed C_cl)
    (hCfar_closed : IsClosed (C_cl \ cK '' Set.Ioo (t₁ - ε₀) (t₂ + ε₀)))
    (hU₀_no_Cfar : Disjoint U₀ (C_cl \ cK '' Set.Ioo (t₁ - ε₀) (t₂ + ε₀))) :
    ∃ (a_s b_s δ_x : ℝ),
      a_s ∈ Set.Ioo (t₁ - ε₀) t₁ ∧ b_s ∈ Set.Ioo t₂ (t₂ + ε₀) ∧ 0 < δ_x ∧
      cK a_s ≠ cK b_s ∧
      let α_s : Set ℂ := cK '' Set.Icc a_s b_s
      let β_s : Set ℂ := segment ℝ (cK a_s) (cK b_s)
      IsJordanCurve (α_s ∪ β_s) ∧
      filledHull (α_s ∪ β_s) ⊆ U₀ ∧
      α_s ∩ β_s = {cK a_s, cK b_s} ∧
      (∀ z ∈ β_s, sg * z.re = δ_x) ∧
      closure (C_cl \ α_s) ∩ filledHull (α_s ∪ β_s) ⊆ {cK a_s, cK b_s} := by
  classical
  obtain ⟨ρ, hρ, hρ_hull⟩ := exists_thickening_filledHull_subset hJK hU₀_open hFK_U₀
  have hε₁_ex : ∃ ε₁ > 0, ε₁ < ε₀ ∧
      (∀ t ∈ Set.Icc (t₁ - ε₁) t₁, dist (cK t) (cK t₁) < ρ / 2) ∧
      (∀ t ∈ Set.Icc t₂ (t₂ + ε₁), dist (cK t) (cK t₂) < ρ / 2) := by
    obtain ⟨d₁, hd₁, hB₁⟩ :=
      Metric.continuousAt_iff.mp cK.continuous.continuousAt (ρ / 2) (by linarith)
    obtain ⟨d₂, hd₂, hB₂⟩ :=
      Metric.continuousAt_iff.mp cK.continuous.continuousAt (ρ / 2) (by linarith)
    set ε₁ : ℝ := min (ε₀ / 2) (min (d₁ / 2) (d₂ / 2))
    have hd1 : ε₁ ≤ d₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hd2 : ε₁ ≤ d₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨ε₁, lt_min (by linarith) (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans_lt (by linarith),
      fun t htI ↦ hB₁ (by rw [Real.dist_eq, abs_lt]
                          exact ⟨by linarith [htI.1], by linarith [htI.2]⟩),
      fun t htI ↦ hB₂ (by rw [Real.dist_eq, abs_lt]
                          exact ⟨by linarith [htI.1], by linarith [htI.2]⟩)⟩
  obtain ⟨ε₁, hε₁, hε₁_lt, hε₁_L, hε₁_R⟩ := hε₁_ex
  let f_re : ℝ → ℝ := fun t ↦ sg * (cK t).re
  have hfre_cont : Continuous f_re :=
    continuous_const.mul (Complex.continuous_re.comp cK.continuous)
  have hband : ∀ ε > 0, ε < ε₀ → ∃ M > 0,
      (∀ t ∈ Set.Icc (t₁ - ε₀) (t₁ - ε), M ≤ f_re t) ∧
      (∀ t ∈ Set.Icc (t₂ + ε) (t₂ + ε₀), M ≤ f_re t) := fun ε hε hε_lt ↦ by
    obtain ⟨a₁, ha₁, hmin₁⟩ := (isCompact_Icc (a := t₁ - ε₀) (b := t₁ - ε)).exists_isMinOn
      ⟨t₁ - ε, by linarith, le_rfl⟩ hfre_cont.continuousOn
    obtain ⟨a₂, ha₂, hmin₂⟩ := (isCompact_Icc (a := t₂ + ε) (b := t₂ + ε₀)).exists_isMinOn
      ⟨t₂ + ε, le_rfl, by linarith⟩ hfre_cont.continuousOn
    exact ⟨min (f_re a₁) (f_re a₂),
      lt_min (htr_left a₁ ⟨ha₁.1, by linarith [ha₁.2]⟩) (htr_right a₂ ⟨by linarith [ha₂.1], ha₂.2⟩),
      fun t htI ↦ (min_le_left _ _).trans (hmin₁ htI),
      fun t htI ↦ (min_le_right _ _).trans (hmin₂ htI)⟩
  obtain ⟨M₁, hM₁, hM₁_L, hM₁_R⟩ := hband ε₁ hε₁ hε₁_lt
  have hε₂_ex : ∃ ε₂ > 0, ε₂ < ε₁ ∧
      (∀ t ∈ Set.Icc (t₁ - ε₂) t₁, f_re t < M₁) ∧ (∀ t ∈ Set.Icc t₂ (t₂ + ε₂), f_re t < M₁) := by
    have ho : IsOpen (f_re ⁻¹' Set.Iio M₁) := isOpen_Iio.preimage hfre_cont
    obtain ⟨d₁, hd₁, hB₁⟩ := Metric.isOpen_iff.mp ho t₁ (by simp [f_re, hcK_t₁_re, hM₁])
    obtain ⟨d₂, hd₂, hB₂⟩ := Metric.isOpen_iff.mp ho t₂ (by simp [f_re, hcK_t₂_re, hM₁])
    set ε₂ : ℝ := min (ε₁ / 2) (min (d₁ / 2) (d₂ / 2))
    have hd1 : ε₂ ≤ d₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hd2 : ε₂ ≤ d₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨ε₂, lt_min (by linarith) (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans_lt (by linarith),
      fun t htI ↦ hB₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                          exact ⟨by linarith [htI.1], by linarith [htI.2]⟩),
      fun t htI ↦ hB₂ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                          exact ⟨by linarith [htI.1], by linarith [htI.2]⟩)⟩
  obtain ⟨ε₂, hε₂, hε₂_lt, hε₂_L, hε₂_R⟩ := hε₂_ex
  obtain ⟨M₂, hM₂, hM₂_L, hM₂_R⟩ := hband ε₂ hε₂ (hε₂_lt.trans hε₁_lt)
  set δ_x : ℝ := min (min (M₂ / 2) (M₁ / 2)) (ρ / 2)
  have hδx : 0 < δ_x := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hδx_M₂ : δ_x < M₂ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hδx_M₁ : δ_x < M₁ := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hδx_ρ : δ_x ≤ ρ / 2 := min_le_right _ _
  let T₁ : Set ℝ := Set.Icc (t₁ - ε₂) t₁ ∩ f_re ⁻¹' {δ_x}
  let T₂ : Set ℝ := Set.Icc t₂ (t₂ + ε₂) ∩ f_re ⁻¹' {δ_x}
  have hT₁_comp : IsCompact T₁ :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hfre_cont)
  have hT₂_comp : IsCompact T₂ :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hfre_cont)
  have hT₁_ne : T₁.Nonempty := by
    have h0 : f_re t₁ = 0 := by simp [f_re, hcK_t₁_re]
    have hhi : δ_x ≤ f_re (t₁ - ε₂) := hδx_M₂.le.trans (hM₂_L (t₁ - ε₂) ⟨by linarith, le_rfl⟩)
    obtain ⟨t, htI, hteq⟩ := intermediate_value_Icc' (show t₁ - ε₂ ≤ t₁ by linarith)
      hfre_cont.continuousOn ⟨by linarith, hhi⟩
    exact ⟨t, htI, hteq⟩
  have hT₂_ne : T₂.Nonempty := by
    have h0 : f_re t₂ = 0 := by simp [f_re, hcK_t₂_re]
    have hhi : δ_x ≤ f_re (t₂ + ε₂) := hδx_M₂.le.trans (hM₂_R (t₂ + ε₂) ⟨le_rfl, by linarith⟩)
    obtain ⟨t, htI, hteq⟩ := intermediate_value_Icc (show t₂ ≤ t₂ + ε₂ by linarith)
      hfre_cont.continuousOn ⟨by linarith, hhi⟩
    exact ⟨t, htI, hteq⟩
  have hab_ex : ∃ (a_s b_s : ℝ),
      a_s ∈ Set.Ioo (t₁ - ε₂) t₁ ∧ b_s ∈ Set.Ioo t₂ (t₂ + ε₂) ∧
      f_re a_s = δ_x ∧ f_re b_s = δ_x ∧ (cK a_s).im ≠ (cK b_s).im ∧
      ∀ t ∈ Set.Icc (t₁ - ε₂) t₁ ∪ Set.Icc t₂ (t₂ + ε₂),
        f_re t = δ_x →
        (cK t).im ∉ Set.Ioo (min (cK a_s).im (cK b_s).im) (max (cK a_s).im (cK b_s).im) := by
    have hT₁_oo : ∀ t ∈ T₁, t ∈ Set.Ioo (t₁ - ε₂) t₁ := fun t ⟨⟨h1, h2⟩, hteq⟩ ↦
      ⟨lt_of_le_of_ne h1 fun h ↦ by
          have := hM₂_L (t₁ - ε₂) ⟨by linarith, le_rfl⟩
          rw [← h, Set.mem_preimage, Set.mem_singleton_iff] at hteq; linarith,
       lt_of_le_of_ne h2 fun h ↦ by
          rw [h, Set.mem_preimage, Set.mem_singleton_iff] at hteq
          simp [f_re, hcK_t₁_re] at hteq; linarith⟩
    have hT₂_oo : ∀ t ∈ T₂, t ∈ Set.Ioo t₂ (t₂ + ε₂) := fun t ⟨⟨h1, h2⟩, hteq⟩ ↦
      ⟨lt_of_le_of_ne h1 fun h ↦ by
          rw [← h, Set.mem_preimage, Set.mem_singleton_iff] at hteq
          simp [f_re, hcK_t₂_re] at hteq; linarith,
       lt_of_le_of_ne h2 fun h ↦ by
          have := hM₂_R (t₂ + ε₂) ⟨le_rfl, by linarith⟩
          rw [h, Set.mem_preimage, Set.mem_singleton_iff] at hteq; linarith⟩
    rcases lt_or_gt_of_ne hy_ne with h12 | h21
    · obtain ⟨a_s, haT, haMax⟩ := hT₁_comp.exists_isMaxOn hT₁_ne
        (Complex.continuous_im.comp cK.continuous).continuousOn
      obtain ⟨b_s, hbT, hbMin⟩ := hT₂_comp.exists_isMinOn hT₂_ne
        (Complex.continuous_im.comp cK.continuous).continuousOn
      have ha_im := hε₀_L a_s ⟨by linarith [haT.1.1], haT.1.2⟩
      have hb_im := hε₀_R b_s ⟨hbT.1.1, by linarith [hbT.1.2]⟩
      rw [abs_of_pos (sub_pos.mpr h12)] at ha_im hb_im
      have him_lt : (cK a_s).im < (cK b_s).im := by
        linarith [(abs_lt.mp ha_im).2, (abs_lt.mp hb_im).1]
      refine ⟨a_s, b_s, hT₁_oo a_s haT, hT₂_oo b_s hbT, haT.2, hbT.2, him_lt.ne,
        fun t htU hteq ↦ ?_⟩
      rw [min_eq_left him_lt.le, max_eq_right him_lt.le]
      rintro ⟨hlo, hhi⟩
      rcases htU with hL | hR
      · exact not_lt_of_ge (haMax ⟨hL, hteq⟩) hlo
      · exact not_lt_of_ge (hbMin ⟨hR, hteq⟩) hhi
    · obtain ⟨a_s, haT, haMin⟩ := hT₁_comp.exists_isMinOn hT₁_ne
        (Complex.continuous_im.comp cK.continuous).continuousOn
      obtain ⟨b_s, hbT, hbMax⟩ := hT₂_comp.exists_isMaxOn hT₂_ne
        (Complex.continuous_im.comp cK.continuous).continuousOn
      have ha_im := hε₀_L a_s ⟨by linarith [haT.1.1], haT.1.2⟩
      have hb_im := hε₀_R b_s ⟨hbT.1.1, by linarith [hbT.1.2]⟩
      rw [abs_of_neg (sub_neg.mpr h21)] at ha_im hb_im
      have him_gt : (cK b_s).im < (cK a_s).im := by
        linarith [(abs_lt.mp ha_im).1, (abs_lt.mp hb_im).2]
      refine ⟨a_s, b_s, hT₁_oo a_s haT, hT₂_oo b_s hbT, haT.2, hbT.2, him_gt.ne',
        fun t htU hteq ↦ ?_⟩
      rw [min_eq_right him_gt.le, max_eq_left him_gt.le]
      rintro ⟨hlo, hhi⟩
      rcases htU with hL | hR
      · exact not_lt_of_ge (haMin ⟨hL, hteq⟩) hhi
      · exact not_lt_of_ge (hbMax ⟨hR, hteq⟩) hlo
  obtain ⟨a_s, b_s, ha_oo, hb_oo, ha_re, hb_re, hab_im_ne, hno_seg_hit⟩ := hab_ex
  have hab_lt : a_s < b_s := by linarith [ha_oo.2, hb_oo.1]
  let p_s : ℂ := cK a_s
  let q_s : ℂ := cK b_s
  have hpq_ne : p_s ≠ q_s := fun h0 ↦ hab_im_ne (congrArg Complex.im h0)
  let α_s : Set ℂ := cK '' Set.Icc a_s b_s
  let β_s : Set ℂ := segment ℝ p_s q_s
  have hβ_re : ∀ z ∈ β_s, sg * z.re = δ_x := by
    rintro z ⟨u, v, hu, hv, huv, rfl⟩
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    calc sg * (u * p_s.re + v * q_s.re) = u * f_re a_s + v * f_re b_s := by ring
      _ = u * δ_x + v * δ_x := by rw [ha_re, hb_re]
      _ = δ_x := by nlinarith
  have hβ_im : ∀ z ∈ β_s, z.im ∈ Set.Icc (min p_s.im q_s.im) (max p_s.im q_s.im) := by
    rintro z ⟨u, v, hu, hv, huv, rfl⟩
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · calc min p_s.im q_s.im = (u + v) * min p_s.im q_s.im := by rw [huv, one_mul]
        _ = u * min p_s.im q_s.im + v * min p_s.im q_s.im := add_mul _ _ _
        _ ≤ u * p_s.im + v * q_s.im :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)
    · calc u * p_s.im + v * q_s.im
          ≤ u * max p_s.im q_s.im + v * max p_s.im q_s.im :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hv)
        _ = (u + v) * max p_s.im q_s.im := (add_mul _ _ _).symm
        _ = max p_s.im q_s.im := by rw [huv, one_mul]
  have hβ_eq_of_im : ∀ {z : ℂ}, z ∈ β_s → z.im = p_s.im → z = p_s := fun {z} hz him ↦
    Complex.ext (by have := hβ_re z hz; have : sg * p_s.re = δ_x := ha_re
                    rcases hsg with rfl | rfl <;> linarith) him
  have hβ_eq_of_im' : ∀ {z : ℂ}, z ∈ β_s → z.im = q_s.im → z = q_s := fun {z} hz him ↦
    Complex.ext (by have := hβ_re z hz; have : sg * q_s.re = δ_x := hb_re
                    rcases hsg with rfl | rfl <;> linarith) him
  have hβ_inter_c : ∀ t ∈ Set.Icc (t₁ - ε₀) (t₂ + ε₀), cK t ∈ β_s → t = a_s ∨ t = b_s := by
    intro t htI htβ
    have hre_t : f_re t = δ_x := hβ_re (cK t) htβ
    have hmem_mid : t ∈ Set.Icc (t₁ - ε₂) t₁ ∪ Set.Icc t₂ (t₂ + ε₂) := by
      by_cases h1 : t < t₁ - ε₂
      · exfalso; linarith [hM₂_L t ⟨htI.1, h1.le⟩]
      · by_cases h2 : t ≤ t₁
        · exact Or.inl ⟨not_lt.mp h1, h2⟩
        · by_cases h3 : t < t₂
          · exfalso; linarith [hcK_Ioo_sg t ⟨not_le.mp h2, h3⟩]
          · by_cases h4 : t ≤ t₂ + ε₂
            · exact Or.inr ⟨not_lt.mp h3, h4⟩
            · exfalso; linarith [hM₂_R t ⟨(not_le.mp h4).le, htI.2⟩]
    have him_cc := hβ_im (cK t) htβ
    have him_not := hno_seg_hit t hmem_mid hre_t
    have hbdry : (cK t).im = p_s.im ∨ (cK t).im = q_s.im := by
      rcases le_total p_s.im q_s.im with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at him_cc him_not
        by_contra hne; push Not at hne
        exact him_not ⟨lt_of_le_of_ne him_cc.1 (Ne.symm hne.1), lt_of_le_of_ne him_cc.2 hne.2⟩
      · rw [min_eq_right hle, max_eq_left hle] at him_cc him_not
        by_contra hne; push Not at hne
        exact him_not ⟨lt_of_le_of_ne him_cc.1 (Ne.symm hne.2), lt_of_le_of_ne him_cc.2 hne.1⟩
    rcases hbdry with h1 | h2
    · exact Or.inl (hcK_inj (hβ_eq_of_im htβ h1))
    · exact Or.inr (hcK_inj (hβ_eq_of_im' htβ h2))
  have hαβ_inter : α_s ∩ β_s = {p_s, q_s} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, htI, rfl⟩, hzβ⟩
      rcases hβ_inter_c t ⟨by linarith [htI.1, ha_oo.1], by linarith [htI.2, hb_oo.2]⟩ hzβ with
        rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨a_s, ⟨le_rfl, hab_lt.le⟩, rfl⟩, left_mem_segment ℝ p_s q_s⟩
      · exact ⟨⟨b_s, ⟨hab_lt.le, le_rfl⟩, rfl⟩, right_mem_segment ℝ p_s q_s⟩
  have hJs_J : IsJordanCurve (α_s ∪ β_s) := by
    let γ₁ : Path p_s q_s :=
      ⟨⟨fun u ↦ cK (a_s + (u : ℝ) * (b_s - a_s)), cK.continuous.comp (by fun_prop)⟩,
        by simp [p_s], by simp [q_s]⟩
    let γ₂ : Path p_s q_s :=
      ⟨⟨fun u ↦ (1 - (u : ℝ)) • p_s + (u : ℝ) • q_s, by fun_prop⟩, by simp, by simp⟩
    have hγ₁_inj : Function.Injective γ₁ := fun u v heq ↦ Subtype.ext
      (mul_right_cancel₀ (sub_ne_zero.mpr hab_lt.ne') (add_left_cancel (hcK_inj heq)))
    have hγ₂_inj : Function.Injective γ₂ := fun u v heq ↦ Subtype.ext <| by
      have hsub : ((u : ℝ) - (v : ℝ)) • (q_s - p_s) = 0 := by
        have : ((1 - (u : ℝ)) • p_s + (u : ℝ) • q_s) -
            ((1 - (v : ℝ)) • p_s + (v : ℝ) • q_s) = 0 := sub_eq_zero.mpr heq
        convert this using 1; module
      linarith [(smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hpq_ne.symm)]
    have hγ₁_rg : Set.range γ₁ = α_s := by
      ext z; simp only [Set.mem_range, α_s, Set.mem_image, Set.mem_Icc]
      refine ⟨fun ⟨u, hu⟩ ↦ ⟨a_s + (u : ℝ) * (b_s - a_s),
          ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩, hu⟩,
        fun ⟨t, ⟨h1, h2⟩, ht⟩ ↦ ⟨⟨(t - a_s) / (b_s - a_s), div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩⟩
      change cK (a_s + (t - a_s) / (b_s - a_s) * (b_s - a_s)) = z
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab_lt.ne'), add_sub_cancel, ht]
    have hγ₂_rg : Set.range γ₂ = β_s := by
      ext z; simp only [Set.mem_range, β_s, segment_eq_image]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, u.2, hu⟩, fun ⟨u, hu, heq⟩ ↦ ⟨⟨u, hu⟩, heq⟩⟩
    rw [← hγ₁_rg, ← hγ₂_rg]
    exact isJordanCurve_range_union_range_of_inter_eq_pair hγ₁_inj hγ₂_inj
      (by rwa [hγ₁_rg, hγ₂_rg])
  have hJs_th : α_s ∪ β_s ⊆ Metric.thickening ρ (filledHull JK) := by
    rintro z (⟨t, ⟨ht1, ht2⟩, rfl⟩ | hzβ)
    · by_cases h1 : t ≤ t₁
      · exact Metric.mem_thickening_iff.mpr ⟨cK t₁, hct₁_fill,
          (hε₁_L t ⟨by linarith [ha_oo.1], h1⟩).trans (by linarith)⟩
      · by_cases h2 : t ≤ t₂
        · exact Metric.self_subset_thickening hρ _ (harc_fill t ⟨(not_le.mp h1).le, h2⟩)
        · exact Metric.mem_thickening_iff.mpr ⟨cK t₂, hct₂_fill,
            (hε₁_R t ⟨(not_le.mp h2).le, by linarith [hb_oo.2]⟩).trans (by linarith)⟩
    · have hre_z : z.re = sg * δ_x := by
        have h1 := hβ_re z hzβ; rcases hsg with rfl | rfl <;> linarith
      have him_cc := hβ_im z hzβ
      by_cases hmid : z.im ∈ Set.Icc (min y₁ y₂) (max y₁ y₂)
      · let w : ℂ := ((0 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I
        rw [Metric.mem_thickening_iff]
        refine ⟨w, hvert_fill z.im hmid, ?_⟩
        have hdiff : z - w = ((sg * δ_x : ℝ) : ℂ) := by apply Complex.ext <;> simp [w, hre_z]
        rw [dist_eq_norm, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          show |sg| = 1 by rcases hsg with rfl | rfl <;> norm_num, one_mul, abs_of_pos hδx]
        linarith
      · rw [Metric.mem_thickening_iff]
        have him_or : |z.im - y₁| ≤ |p_s.im - y₁| ∨ |z.im - y₂| ≤ |q_s.im - y₂| := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hmid
          rcases hmid with hlt | hgt
          · have h1 : z.im < y₁ := lt_of_lt_of_le hlt (min_le_left _ _)
            have h2 : z.im < y₂ := lt_of_lt_of_le hlt (min_le_right _ _)
            rcases min_le_iff.mp him_cc.1 with hp | hq
            · left; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
            · right; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
          · have h1 : y₁ < z.im := lt_of_le_of_lt (le_max_left _ _) hgt
            have h2 : y₂ < z.im := lt_of_le_of_lt (le_max_right _ _) hgt
            rcases le_max_iff.mp him_cc.2 with hp | hq
            · left; rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
            · right; rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
        have hre_abs : |z.re| = δ_x := by
          rw [hre_z, abs_mul, show |sg| = 1 by rcases hsg with rfl | rfl <;> norm_num,
            one_mul, abs_of_pos hδx]
        rcases him_or with h1 | h2
        · refine ⟨cK t₁, hct₁_fill, ?_⟩
          have hp_dist : |p_s.im - y₁| < ρ / 2 := by
            have hle := Complex.abs_im_le_norm (p_s - cK t₁)
            rw [Complex.sub_im, hcK_t₁_im, ← dist_eq_norm] at hle
            exact hle.trans_lt (hε₁_L a_s ⟨by linarith [ha_oo.1], ha_oo.2.le⟩)
          have htri := Complex.norm_le_abs_re_add_abs_im (z - cK t₁)
          rw [Complex.sub_re, hcK_t₁_re, sub_zero, hre_abs, Complex.sub_im, hcK_t₁_im] at htri
          rw [dist_eq_norm]; linarith
        · refine ⟨cK t₂, hct₂_fill, ?_⟩
          have hq_dist : |q_s.im - y₂| < ρ / 2 := by
            have hle := Complex.abs_im_le_norm (q_s - cK t₂)
            rw [Complex.sub_im, hcK_t₂_im, ← dist_eq_norm] at hle
            exact hle.trans_lt (hε₁_R b_s ⟨hb_oo.1.le, by linarith [hb_oo.2]⟩)
          have htri := Complex.norm_le_abs_re_add_abs_im (z - cK t₂)
          rw [Complex.sub_re, hcK_t₂_re, sub_zero, hre_abs, Complex.sub_im, hcK_t₂_im] at htri
          rw [dist_eq_norm]; linarith
  have hJs_hull_U₀ : filledHull (α_s ∪ β_s) ⊆ U₀ := hρ_hull hJs_J hJs_th
  have hJs_hull_M₁ : ∀ z ∈ filledHull (α_s ∪ β_s), sg * z.re < M₁ :=
    filledHull_subset_halfPlane_of_subset hJs_J hsg (by
      rintro z (⟨t, ⟨ht1, ht2⟩, rfl⟩ | hzβ)
      · by_cases h1 : t ≤ t₁
        · exact hε₂_L t ⟨by linarith [ha_oo.1], h1⟩
        · by_cases h2 : t < t₂
          · linarith [hcK_Ioo_sg t ⟨not_le.mp h1, h2⟩]
          · exact hε₂_R t ⟨not_lt.mp h2, by linarith [hb_oo.2]⟩
      · rw [hβ_re z hzβ]; exact hδx_M₁)
  have hC_sdiff_disj : (C_cl \ α_s) ∩ filledHull (α_s ∪ β_s) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro z ⟨⟨hzC, hznα⟩, hzF⟩
    have hzU₀ : z ∈ U₀ := hJs_hull_U₀ hzF
    have hz_Ioo : z ∈ cK '' Set.Ioo (t₁ - ε₀) (t₂ + ε₀) := by
      by_contra hnot; exact Set.disjoint_left.mp hU₀_no_Cfar hzU₀ ⟨hzC, hnot⟩
    obtain ⟨t, htIoo, rfl⟩ := hz_Ioo
    have ht_not_ab : t ∉ Set.Icc a_s b_s := fun h ↦ hznα ⟨t, h, rfl⟩
    have hta_ne : t ≠ a_s := fun h ↦ by subst h; exact ht_not_ab ⟨le_rfl, hab_lt.le⟩
    rcases lt_or_gt_of_ne hta_ne with hlt | hgt
    · let A₁ : Set ℂ := cK '' Set.Ico (t₁ - ε₀) a_s
      have hA₁_conn : IsConnected A₁ :=
        (isConnected_Ico (by linarith [ha_oo.1])).image _ cK.continuous.continuousOn
      have hA₁_disj : Disjoint A₁ (α_s ∪ β_s) := by
        rw [Set.disjoint_left]; rintro _ ⟨r, hr, rfl⟩ (⟨r', hr', heq⟩ | hβ)
        · linarith [hcK_inj heq, hr.2, hr'.1]
        · rcases hβ_inter_c r ⟨hr.1, by linarith [hr.2, ha_oo.2, ht, hε₀]⟩ hβ with rfl | rfl
          · exact lt_irrefl _ hr.2
          · linarith [hr.2]
      rcases hJs_J.subset_jordanInside_or_jordanOutside hA₁_conn.isPreconnected hA₁_disj with
        hIn | hOut
      · have h1 := hJs_hull_M₁ _ (jordanInside_subset_filledHull _
          (hIn ⟨t₁ - ε₀, ⟨le_rfl, by linarith [ha_oo.1]⟩, rfl⟩))
        linarith [hM₁_L (t₁ - ε₀) ⟨le_rfl, by linarith⟩]
      · exact mem_jordanOutside_iff.mp (hOut ⟨t, ⟨htIoo.1.le, hlt⟩, rfl⟩) hzF
    · have htb : b_s < t := by
        by_contra hle; push Not at hle; exact ht_not_ab ⟨hgt.le, hle⟩
      let A₂ : Set ℂ := cK '' Set.Ioc b_s (t₂ + ε₀)
      have hA₂_conn : IsConnected A₂ :=
        (isConnected_Ioc (by linarith [hb_oo.2])).image _ cK.continuous.continuousOn
      have hA₂_disj : Disjoint A₂ (α_s ∪ β_s) := by
        rw [Set.disjoint_left]; rintro _ ⟨r, hr, rfl⟩ (⟨r', hr', heq⟩ | hβ)
        · linarith [hcK_inj heq, hr.1, hr'.2]
        · rcases hβ_inter_c r ⟨by linarith [hr.1, hb_oo.1, ht, hε₀], hr.2⟩ hβ with rfl | rfl
          · linarith [hr.1]
          · exact lt_irrefl _ hr.1
      rcases hJs_J.subset_jordanInside_or_jordanOutside hA₂_conn.isPreconnected hA₂_disj with
        hIn | hOut
      · have h1 := hJs_hull_M₁ _ (jordanInside_subset_filledHull _
          (hIn ⟨t₂ + ε₀, ⟨by linarith [hb_oo.2], le_rfl⟩, rfl⟩))
        linarith [hM₁_R (t₂ + ε₀) ⟨by linarith, le_rfl⟩]
      · exact mem_jordanOutside_iff.mp (hOut ⟨t, ⟨htb, htIoo.2.le⟩, rfl⟩) hzF
  have hC_cl_sdiff : closure (C_cl \ α_s) ∩ filledHull (α_s ∪ β_s) ⊆ {p_s, q_s} := by
    intro z ⟨hzcl, hzF⟩
    have hzC : z ∈ C_cl := (closure_minimal Set.sdiff_subset hCcl_closed) hzcl
    have hzα : z ∈ α_s := by
      by_contra hnot
      exact (Set.eq_empty_iff_forall_notMem.mp hC_sdiff_disj z) ⟨⟨hzC, hnot⟩, hzF⟩
    obtain ⟨t, htI, rfl⟩ := hzα
    by_contra hne_pq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne_pq
    have ht_oo : t ∈ Set.Ioo a_s b_s :=
      ⟨lt_of_le_of_ne htI.1 fun h ↦ hne_pq.1 (by simp [p_s, h]),
       lt_of_le_of_ne htI.2 fun h ↦ hne_pq.2 (by simp [q_s, h])⟩
    let K_rest : Set ℂ :=
      (C_cl \ cK '' Set.Ioo (t₁ - ε₀) (t₂ + ε₀)) ∪
        cK '' Set.Icc (t₁ - ε₀) a_s ∪ cK '' Set.Icc b_s (t₂ + ε₀)
    have hKrest_cl : IsClosed K_rest :=
      (hCfar_closed.union (isCompact_Icc.image cK.continuous).isClosed).union
        (isCompact_Icc.image cK.continuous).isClosed
    have hsub_rest : C_cl \ α_s ⊆ K_rest := by
      intro w ⟨hwC, hwnα⟩
      by_cases hIoo : w ∈ cK '' Set.Ioo (t₁ - ε₀) (t₂ + ε₀)
      · obtain ⟨r, hr, rfl⟩ := hIoo
        by_cases hr1 : r ≤ a_s
        · exact Or.inl (Or.inr ⟨r, ⟨hr.1.le, hr1⟩, rfl⟩)
        · exact Or.inr ⟨r, ⟨by
            by_contra h2; push Not at h2
            exact hwnα ⟨r, ⟨(not_le.mp hr1).le, h2.le⟩, rfl⟩, hr.2.le⟩, rfl⟩
      · exact Or.inl (Or.inl ⟨hwC, hIoo⟩)
    have hmem_rest : cK t ∈ K_rest := (closure_minimal hsub_rest hKrest_cl) hzcl
    rcases hmem_rest with (hfar | ⟨r, hr, heq⟩) | ⟨r, hr, heq⟩
    · exact hfar.2 ⟨t, ⟨by linarith [ht_oo.1, ha_oo.1], by linarith [ht_oo.2, hb_oo.2]⟩, rfl⟩
    · linarith [hcK_inj heq, hr.2, ht_oo.1]
    · linarith [hcK_inj heq, hr.1, ht_oo.2]
  exact ⟨a_s, b_s, δ_x, ⟨by linarith [ha_oo.1], ha_oo.2⟩, ⟨hb_oo.1, by linarith [hb_oo.2]⟩, hδx,
    hpq_ne, hJs_J, hJs_hull_U₀, hαβ_inter, hβ_re, hC_cl_sdiff⟩

end EnlargedBigon

end TopologicalSpace
