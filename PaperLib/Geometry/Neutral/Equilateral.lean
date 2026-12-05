module

public import PaperLib.Geometry.Neutral.Reflection

/-!
# Synthetic Equilateral Triangles and Median Center Ratios in Neutral Geometry

Synthetic theory of equilateral triangles in `namespace BirkhoffGeometry` on any
`IsNeutralGeometry L d ang`: definition and basic pullback/symmetry API for
`IsEquilateralTriangle`, equiangularity (`π / 3` Euclidean vs. `< π / 3` hyperbolic), unique
concurrency of the three perpendicular bisectors (equivalently medians) at the triangle center,
median center ratios (`1 / 3` in Euclidean neutral geometry vs. `< 1 / 3` in hyperbolic neutral
geometry), and Euclidean plane witnesses.

## Main declarations

- `BirkhoffGeometry.IsEquilateralTriangle`, `BirkhoffGeometry.isEquilateralTriangle_def`,
  `BirkhoffGeometry.isEquilateralTriangle_iff`, `BirkhoffGeometry.isEquilateralTriangle_comap`,
  `BirkhoffGeometry.IsEquilateralTriangle.rot`.
- `BirkhoffGeometry.IsNeutralGeometry.ang_eq_of_isEquilateralTriangle`,
  `BirkhoffGeometry.IsEuclideanNeutralGeometry.ang_eq_pi_div_three_of_isEquilateralTriangle`,
  `BirkhoffGeometry.IsHyperbolicNeutralGeometry.ang_lt_pi_div_three_of_isEquilateralTriangle`.
- `BirkhoffGeometry.IsNeutralGeometry.existsUnique_center_of_isEquilateralTriangle`,
  `BirkhoffGeometry.IsEuclideanNeutralGeometry.center_median_ratio_eq_one_third`,
  `BirkhoffGeometry.IsHyperbolicNeutralGeometry.center_median_ratio_lt_one_third`.
- `BirkhoffGeometry.isEquilateralTriangle_euclideanPlane_witness`,
  `BirkhoffGeometry.not_isEquilateralTriangle_euclideanPlane_witness`,
  `BirkhoffGeometry.center_median_ratio_euclideanPlane_witness`.
-/

@[expose] public section

namespace BirkhoffGeometry

section Helpers
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}

private abbrev mltL (L : Set (Set P)) (a b : P) := mem_lineThrough_left L a b

private abbrev mltR (L : Set (Set P)) (a b : P) := mem_lineThrough_right L a b

private lemma mem_lt_mid (hL : IsIncidenceGeometry L) {a b c : P} (h : MetricBetween L d a b c) :
    b ∈ lineThrough L a c :=
  (areCollinear_iff_mem_lineThrough hL (metricBetween_iff.mp h).2.2.1 b).mp
    (metricBetween_iff.mp h).2.2.2.1.perm₂₃

private lemma lt_sub (hL : IsIncidenceGeometry L) {l : Set P} (hl : l ∈ L) {a b : P}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : lineThrough L a b = l :=
  (eq_lineThrough_of_mem hL hab hl ha hb).symm

private lemma ncol_line (hL : IsIncidenceGeometry L) {l : Set P} (hl : l ∈ L) {a b c : P}
    (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∉ l) : ¬ AreCollinear L a b c :=
  fun h ↦ hc (lt_sub hL hl ha hb hab ▸ (areCollinear_iff_mem_lineThrough hL hab c).mp h)

private lemma perp_ang (hG : IsProtractorGeometry L d ang) {l m : Set P}
    (hp : ArePerpendicular L ang l m) {o x y : P} (ho : o ∈ l ∩ m) (hx : x ∈ l ∧ x ≠ o)
    (hy : y ∈ m ∧ y ≠ o) : ang x o y = Real.pi / 2 :=
  hG.ang_eq_pi_div_two_of_arePerpendicular hp ho hx hy

private lemma ang_add_int (hG : IsProtractorGeometry L d ang) {a b c p : P}
    (hnc : ¬ AreCollinear L a b c) (hp : p ∈ angleInterior L d a b c) :
    ang b a p + ang p a c = ang b a c :=
  (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1 a b c p hnc hp

private lemma ang_supp (hG : IsProtractorGeometry L d ang) {b a c p : P}
    (h : MetricBetween L d b a c) (hp : p ∉ lineThrough L b c) :
    ang b a p + ang p a c = Real.pi :=
  (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).2 a b c p h hp

private lemma ang_btw_l (hG : IsProtractorGeometry L d ang) {a b c p : P}
    (h : MetricBetween L d a b c) (hp : a ≠ p) : ang b a p = ang c a p :=
  (hG.ang_eq_of_mem_metricRay (metricBetween_iff.mp h).2.2.1 hp
    ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inl h))), (metricBetween_iff.mp h).1.symm⟩
    (right_mem_metricRay_sdiff hp)).symm

private lemma ang_btw_r (hG : IsProtractorGeometry L d ang) {a b c p : P}
    (h : MetricBetween L d a b c) (hp : a ≠ p) : ang p a b = ang p a c := by
  rw [hG.ang_comm p a b, ang_btw_l hG h hp, hG.ang_comm]

end Helpers

section EquilateralTriangle
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}

/-- A triple `(a, b, c)` is an *equilateral triangle* if it is non-collinear and has equal side
lengths `d a b = d b c` and `d b c = d c a`. -/
def IsEquilateralTriangle (L : Set (Set P)) (d : P → P → ℝ) (a b c : P) : Prop :=
  ¬ AreCollinear L a b c ∧ d a b = d b c ∧ d b c = d c a

/-- Definitional unfolding of `BirkhoffGeometry.IsEquilateralTriangle`. -/
lemma isEquilateralTriangle_def (L : Set (Set P)) (d : P → P → ℝ) (a b c : P) :
    IsEquilateralTriangle L d a b c = (¬ AreCollinear L a b c ∧ d a b = d b c ∧ d b c = d c a) :=
  rfl

/-- Characterization of `BirkhoffGeometry.IsEquilateralTriangle`. -/
@[simp, grind =] lemma isEquilateralTriangle_iff {a b c : P} :
    IsEquilateralTriangle L d a b c ↔ ¬ AreCollinear L a b c ∧ d a b = d b c ∧ d b c = d c a :=
  Iff.rfl

/-- Pullback of `BirkhoffGeometry.IsEquilateralTriangle` along a bijection. -/
theorem isEquilateralTriangle_comap {P₁ P₂ : Type*} (e : P₁ ≃ P₂) (L₂ : Set (Set P₂))
    (d₂ : P₂ → P₂ → ℝ) (a b c : P₁) :
    IsEquilateralTriangle (comapLines e L₂) (comapDist e d₂) a b c ↔
      IsEquilateralTriangle L₂ d₂ (e a) (e b) (e c) := by
  simp only [isEquilateralTriangle_iff, areCollinear_comapLines, comapDist_apply]

/-- Cyclic permutation preserves `BirkhoffGeometry.IsEquilateralTriangle`. -/
theorem IsEquilateralTriangle.rot {a b c : P} (h : IsEquilateralTriangle L d a b c) :
    IsEquilateralTriangle L d b c a :=
  isEquilateralTriangle_iff.mpr ⟨fun hcol ↦ h.1 hcol.rot.rot, h.2.2, (h.2.1.trans h.2.2).symm⟩

/-- In any neutral geometry, all three interior angles of an equilateral triangle are equal. -/
theorem IsNeutralGeometry.ang_eq_of_isEquilateralTriangle (hN : IsNeutralGeometry L d ang)
    {a b c : P} (hEq : IsEquilateralTriangle L d a b c) :
    ang b a c = ang a b c ∧ ang a b c = ang a c b := by
  have hG := hN.1; have hd := hN.1.1.1.isDistanceFunction
  obtain ⟨hnc, hab_bc, hbc_ca⟩ := isEquilateralTriangle_iff.mp hEq
  have h1 := (hN.dist_eq_iff_ang_eq hnc).mp (hab_bc.trans (hbc_ca.trans (hd.comm c a)))
  have h2 := (hN.dist_eq_iff_ang_eq (fun h ↦ hnc h.perm₁₂)).mp (by rw [hd.comm b a, hab_bc])
  exact ⟨h2.trans ((hG.ang_comm b c a).trans h1.symm), h1⟩

/-- In any Euclidean neutral geometry, every angle of an equilateral triangle equals `π / 3`. -/
theorem IsEuclideanNeutralGeometry.ang_eq_pi_div_three_of_isEquilateralTriangle
    (hE : IsEuclideanNeutralGeometry L d ang) {a b c : P}
    (hEq : IsEquilateralTriangle L d a b c) :
    ang b a c = Real.pi / 3 ∧ ang a b c = Real.pi / 3 ∧ ang a c b = Real.pi / 3 := by
  have hsum := hE.triangleAngleSum_eq_pi hEq.1
  obtain ⟨h1, h2⟩ := hE.isNeutralGeometry.ang_eq_of_isEquilateralTriangle hEq
  simp only [triangleAngleSum_apply] at hsum; exact ⟨by linarith, by linarith, by linarith⟩

/-- In any hyperbolic neutral geometry, every angle of an equilateral triangle is `< π / 3`. -/
theorem IsHyperbolicNeutralGeometry.ang_lt_pi_div_three_of_isEquilateralTriangle
    (hH : IsHyperbolicNeutralGeometry L d ang) {a b c : P}
    (hEq : IsEquilateralTriangle L d a b c) :
    ang b a c < Real.pi / 3 ∧ ang a b c < Real.pi / 3 ∧ ang a c b < Real.pi / 3 := by
  have hsum := hH.triangleAngleSum_lt_pi hEq.1
  obtain ⟨h1, h2⟩ := hH.isNeutralGeometry.ang_eq_of_isEquilateralTriangle hEq
  simp only [triangleAngleSum_apply] at hsum; exact ⟨by linarith, by linarith, by linarith⟩

private lemma eq_median_perpBisector (hN : IsNeutralGeometry L d ang) {a b c : P}
    (hEq : IsEquilateralTriangle L d a b c) :
    let f := hN.1.1.1.midpoint b c
    a ≠ f ∧ lineThrough L a f = perpBisector d b c ∧ ang a f b = Real.pi / 2 ∧
      ang b a f = ang b a c / 2 := by
  have hG := hN.1; have hP := hN.1.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  obtain ⟨hnc, hab_bc, hbc_ca⟩ := isEquilateralTriangle_iff.mp hEq
  have hbc := ne₂₃_of_not_areCollinear hL hnc; set f := hM.midpoint b c
  have hf_btw := hM.metricBetween_midpoint hbc; have hf_bc := mem_lt_mid hL hf_btw
  have ha_not : a ∉ lineThrough L b c :=
    fun h ↦ hnc ((areCollinear_iff_mem_lineThrough hL hbc a).mpr h).rot.rot
  have haf : a ≠ f := fun h ↦ ha_not (h ▸ hf_bc)
  have ha_pb : a ∈ perpBisector d b c :=
    mem_perpBisector_iff.mpr (hab_bc.trans (hbc_ca.trans (hd.comm c a)))
  obtain ⟨_, _, _, _, _, hang_a, _, _⟩ := areCongruentTriangles_iff.mp
    (hN.areCongruentTriangles_of_sss
      (fun h ↦ ncol_line hL (lineThrough_mem hL hbc) (metricBetween_iff.mp hf_btw).1
        (mltL L b c) hf_bc ha_not h.rot)
      (fun h ↦ ncol_line hL (lineThrough_mem hL hbc) (metricBetween_iff.mp hf_btw).2.1.symm
        (mltR L b c) hf_bc ha_not h.rot)
      (hab_bc.trans (hbc_ca.trans (hd.comm c a)))
      (by rw [hM.dist_midpoint_left, hd.comm c f, hM.dist_midpoint_right]) rfl)
  have hadd := ang_add_int hG hnc (hP.mem_angleInterior_of_metricBetween hnc hf_btw)
  rw [hG.ang_comm c a f] at hang_a
  exact ⟨haf, lt_sub hL (hN.perpBisector_mem hbc) ha_pb (hM.midpoint_mem_perpBisector b c) haf,
    perp_ang hG (hN.arePerpendicular_perpBisector hbc) ⟨hM.midpoint_mem_perpBisector b c, hf_bc⟩
      ⟨ha_pb, haf⟩ ⟨mltL L b c, (metricBetween_iff.mp hf_btw).1⟩, by linarith⟩

/-- **Center Concurrency for Equilateral Triangles**: in any neutral geometry, the three
perpendicular bisectors (equivalently medians) of an equilateral triangle `(a, b, c)` concur at a
unique center `D` with `MetricBetween L d a D F`, equidistant from `a, b, c`, and with
`ang b D F = π / 3` and `ang D b F = ang a b c / 2`. -/
theorem IsNeutralGeometry.existsUnique_center_of_isEquilateralTriangle
    (hN : IsNeutralGeometry L d ang) {a b c : P} (hEq : IsEquilateralTriangle L d a b c) :
    let f := hN.1.1.1.midpoint b c
    ∃! D : P, D ∈ perpBisector d b c ∩ perpBisector d c a ∩ perpBisector d a b ∧
      MetricBetween L d a D f ∧ d D a = d D b ∧ d D b = d D c ∧
      ang b D f = Real.pi / 3 ∧ ang D b f = ang a b c / 2 := by
  have hG := hN.1; have hP := hN.1.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  obtain ⟨hnc, hab_bc, hbc_ca⟩ := isEquilateralTriangle_iff.mp hEq
  have hab := ne₁₂_of_not_areCollinear hL hnc; have hbc := ne₂₃_of_not_areCollinear hL hnc
  have hca := (ne₁₃_of_not_areCollinear hL hnc).symm
  set f := hM.midpoint b c; set g := hM.midpoint c a
  obtain ⟨haf, hl_af, _, _⟩ := eq_median_perpBisector hN hEq
  obtain ⟨hbg, hl_bg, _, hang_cbg⟩ := eq_median_perpBisector hN hEq.rot
  have hf_btw := hM.metricBetween_midpoint hbc; have hg_btw := hM.metricBetween_midpoint hca
  have hb_not : b ∉ lineThrough L a f := fun h ↦ by
    have := mem_perpBisector_iff.mp (hl_af ▸ h); rw [hd.self] at this
    exact hbc (hd.eq_zero_iff.mp this.symm)
  have hc_not : c ∉ lineThrough L a f := fun h ↦ by
    have := mem_perpBisector_iff.mp (hl_af ▸ h); rw [hd.self] at this
    exact hbc (hd.eq_zero_iff.mp this).symm
  have hnc_abf : ¬ AreCollinear L a b f := fun h ↦
    hb_not ((areCollinear_iff_mem_lineThrough hL haf b).mp h.perm₂₃)
  obtain ⟨hga, hgc⟩ := mem_angleInterior_iff.mp
    (hP.mem_angleInterior_of_metricBetween (fun h ↦ hnc h.perm₁₂) (hg_btw.symm hd))
  obtain ⟨D, ⟨hD_seg, hD_ray⟩, _⟩ := hP.existsUnique_inter_openMetricSegment_of_mem_angleInterior
    (fun h ↦ hnc_abf h.perm₁₂) (mem_angleInterior_iff.mpr ⟨hP.sameSide_trans
      (lineThrough_mem hL hab.symm) hga ((hP.sameSide_of_metricBetween_mem_line
        (lineThrough_mem hL hab.symm) (mltL L b a)
        (fun h ↦ hnc ((areCollinear_iff_mem_lineThrough hL hab.symm c).mpr h).perm₁₂)
        hf_btw).symm hd), (lineThrough_eq_of_metricBetween hL hf_btw).1.symm ▸ hgc⟩)
  have hD_btw : MetricBetween L d a D f := mem_openMetricSegment_iff.mp hD_seg
  have hD_pb_bc : D ∈ perpBisector d b c := hl_af ▸ mem_lt_mid hL hD_btw
  have hD_pb_ca : D ∈ perpBisector d c a := hl_bg ▸
    metricRay_subset_of_mem hL (lineThrough_mem hL hbg) (mltL L b g) (mltR L b g) hbg hD_ray.1
  have hDb_Dc := mem_perpBisector_iff.mp hD_pb_bc; have hDc_Da := mem_perpBisector_iff.mp hD_pb_ca
  have hDa_Db : d D a = d D b := (hDb_Dc.trans hDc_Da).symm
  have hD_ang_b : ang D b f = ang a b c / 2 := by
    have hbf := (metricBetween_iff.mp hf_btw).1
    rw [← hG.ang_eq_of_mem_metricRay hbg hbf hD_ray (right_mem_metricRay_sdiff hbf),
      ang_btw_r hG hf_btw hbg, hG.ang_comm g b c, hang_cbg, hG.ang_comm c b a]
  have hnc_dbf : ¬ AreCollinear L D b f := fun h ↦ hb_not
    ((lineThrough_eq_of_metricBetween hL hD_btw).2 ▸
      (areCollinear_iff_mem_lineThrough hL (metricBetween_iff.mp hD_btw).2.1 b).mp h.perm₂₃)
  have hnc_dab : ¬ AreCollinear L D a b := fun h ↦ hb_not
    ((lineThrough_eq_of_metricBetween hL hD_btw).1.symm ▸
      (areCollinear_iff_mem_lineThrough hL (metricBetween_iff.mp hD_btw).1 b).mp h.perm₁₂)
  have hnc_dbc : ¬ AreCollinear L D b c := fun h ↦ (metricBetween_iff.mp hD_btw).2.1
    (subsingleton_inter_of_mem_ne hL (hN.perpBisector_mem hbc) (lineThrough_mem hL hbc)
      (hN.arePerpendicular_perpBisector hbc).ne
      ⟨hD_pb_bc, (areCollinear_iff_mem_lineThrough hL hbc D).mp h.rot⟩
      ⟨hM.midpoint_mem_perpBisector b c, mem_lt_mid hL hf_btw⟩)
  have hnc_dca : ¬ AreCollinear L D c a := fun h ↦ by
    have hD_eq_g : D = g := subsingleton_inter_of_mem_ne hL (hN.perpBisector_mem hca)
      (lineThrough_mem hL hca) (hN.arePerpendicular_perpBisector hca).ne
      ⟨hD_pb_ca, (areCollinear_iff_mem_lineThrough hL hca D).mp h.rot⟩
      ⟨hM.midpoint_mem_perpBisector c a, mem_lt_mid hL hg_btw⟩
    have hg_af : g ∈ lineThrough L a f := hD_eq_g ▸ mem_lt_mid hL hD_btw
    exact hc_not ((lt_sub hL (lineThrough_mem hL haf) (mltL L a f) hg_af
      (metricBetween_iff.mp hg_btw).2.1.symm).symm ▸ lineThrough_comm L g a ▸
      (lineThrough_eq_of_metricBetween hL hg_btw).2 ▸ mltL L c a)
  obtain ⟨_, _, _, _, _, h1, _, _⟩ := areCongruentTriangles_iff.mp
    (hN.areCongruentTriangles_of_sss hnc_dab hnc_dbc hDa_Db hab_bc hDb_Dc)
  obtain ⟨_, _, _, _, _, h2, _, _⟩ := areCongruentTriangles_iff.mp
    (hN.areCongruentTriangles_of_sss hnc_dbc hnc_dca hDb_Dc hbc_ca hDc_Da)
  have hD_ang_f : ang b D f = Real.pi / 3 := by
    have hsb := ang_supp hG hD_btw hb_not; have hsc := ang_supp hG hD_btw hc_not
    obtain ⟨_, _, _, _, _, h3, _, _⟩ := areCongruentTriangles_iff.mp
      (hN.areCongruentTriangles_of_sss hnc_dbf (fun h ↦ hc_not
        ((lineThrough_eq_of_metricBetween hL hD_btw).2 ▸
          (areCollinear_iff_mem_lineThrough hL (metricBetween_iff.mp hD_btw).2.1 c).mp h.perm₂₃))
        hDb_Dc (by rw [hM.dist_midpoint_left, hd.comm c f, hM.dist_midpoint_right]) rfl)
    have hadd_D := ang_add_int hG hnc_dbc (hP.mem_angleInterior_of_metricBetween hnc_dbc hf_btw)
    rw [hG.ang_comm f D c] at hadd_D
    rw [hG.ang_comm a D b] at hsb; rw [hG.ang_comm a D c] at hsc
    linarith [hG.ang_comm b D a, hG.ang_comm b D c, hG.ang_comm c D a, hG.ang_comm b D f,
      hG.ang_comm c D f]
  refine ⟨D, ⟨⟨⟨hD_pb_bc, hD_pb_ca⟩, mem_perpBisector_iff.mpr hDa_Db⟩,
    hD_btw, hDa_Db, hDb_Dc, hD_ang_f, hD_ang_b⟩, fun D' ⟨⟨⟨hD'1, hD'2⟩, _⟩, _⟩ ↦
    subsingleton_inter_of_mem_ne hL (hN.perpBisector_mem hbc) (hN.perpBisector_mem hca)
      (fun heq ↦ hb_not (hl_af.symm ▸ heq ▸ hl_bg ▸ mltL L b g)) ⟨hD'1, hD'2⟩ ⟨hD_pb_bc, hD_pb_ca⟩⟩

private lemma eq_center_double (hN : IsNeutralGeometry L d ang) {a b c D : P}
    (hEq : IsEquilateralTriangle L d a b c)
    (hD_pb : D ∈ perpBisector d b c ∩ perpBisector d c a) :
    let f := hN.1.1.1.midpoint b c
    ∃ h : P, ¬ AreCollinear L D b h ∧ d a f = d D b + d D f ∧ d D h = 2 * d D f ∧
      ang b D h = Real.pi / 3 ∧ ang D h b = Real.pi / 3 ∧ ang D b h = ang a b c := by
  have hG := hN.1; have hM := hN.1.1.1; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction; set f := hM.midpoint b c
  obtain ⟨D₀, ⟨⟨⟨h1, h2⟩, _⟩, hbtw, hDa_Db, _, hang_bdf, hang_dbf⟩, _⟩ :=
    hN.existsUnique_center_of_isEquilateralTriangle hEq
  have hbc := ne₂₃_of_not_areCollinear hL hEq.1
  have hca := (ne₁₃_of_not_areCollinear hL hEq.1).symm
  obtain rfl : D = D₀ := subsingleton_inter_of_mem_ne hL (hN.perpBisector_mem hbc)
    (hN.perpBisector_mem hca) (fun heq ↦ by
      have hb_in : b ∈ perpBisector d b c := heq ▸
        (eq_median_perpBisector hN hEq.rot).2.1 ▸ mltL L b (hM.midpoint c a)
      rw [mem_perpBisector_iff, hd.self] at hb_in; exact hbc (hd.eq_zero_iff.mp hb_in.symm))
    hD_pb ⟨h1, h2⟩
  obtain ⟨_, hl_af, hrt_fb, _⟩ := eq_median_perpBisector hN hEq
  have hDf := (metricBetween_iff.mp hbtw).2.1
  obtain ⟨h, hDfh, hfh_dist⟩ := exists_metricBetween_dist_eq hM hDf (hd.pos_of_ne hDf)
  have hb_not_af : b ∉ lineThrough L a f := fun hb ↦ by
    have := mem_perpBisector_iff.mp (hl_af ▸ hb); rw [hd.self] at this
    exact hbc (hd.eq_zero_iff.mp this.symm)
  have hrt_dfb := (ang_btw_l hG (hbtw.symm hd) (fun hm : f = b ↦ hb_not_af (hm ▸ mltR L a f))).trans
    hrt_fb
  have hb_not_Dh : b ∉ lineThrough L D h := fun hb ↦ hb_not_af
    ((lineThrough_eq_of_metricBetween hL hbtw).2 ▸ (lineThrough_eq_of_metricBetween hL hDfh).1 ▸ hb)
  have hrt_hfb : ang h f b = Real.pi / 2 := by
    have := ang_supp hG hDfh hb_not_Dh; rw [hG.ang_comm b f h] at this; linarith
  obtain ⟨_, _, _, _, _, _, hang_D_h, hang_b_eq⟩ := areCongruentTriangles_iff.mp
    (hN.areCongruentTriangles_of_sas
      (fun h ↦ hb_not_Dh ((lineThrough_eq_of_metricBetween hL hDfh).1 ▸ lineThrough_comm L f D ▸
        (areCollinear_iff_mem_lineThrough hL hDf.symm b).mp h))
      (fun h ↦ hb_not_Dh ((lineThrough_eq_of_metricBetween hL hDfh).2 ▸
        (areCollinear_iff_mem_lineThrough hL (metricBetween_iff.mp hDfh).2.1 b).mp h))
      (by rw [hd.comm f D, hfh_dist]) (hrt_dfb.trans hrt_hfb.symm) rfl)
  have hnc_bDh : ¬ AreCollinear L b D h := fun h ↦ hb_not_Dh
    ((areCollinear_iff_mem_lineThrough hL (metricBetween_iff.mp hDfh).2.2.1 b).mp h.rot)
  have hadd_b := ang_add_int hG hnc_bDh (hN.1.1.mem_angleInterior_of_metricBetween hnc_bDh hDfh)
  have hsum2 := (metricBetween_iff.mp hbtw).2.2.2.2; rw [hd.comm a D] at hsum2
  exact ⟨h, fun h ↦ hnc_bDh h.perm₁₂, by linarith,
    by linarith [(metricBetween_iff.mp hDfh).2.2.2.2],
    by rw [← ang_btw_r hG hDfh (ne₁₂_of_not_areCollinear hL (fun h ↦ hnc_bDh h.perm₁₂)), hang_bdf],
    by rw [← ang_btw_l hG (hDfh.symm hd) (fun hm : h = b ↦ hb_not_Dh (hm ▸ mltR L D h)),
      ← hang_D_h, hG.ang_comm f D b, hang_bdf],
    by rw [hG.ang_comm D b f, hG.ang_comm f b h] at *; linarith⟩

/-- **Euclidean Equilateral Triangle Median Ratio**: in a Euclidean neutral geometry, the center
`D` of an equilateral triangle `(a, b, c)` satisfies `d D F = (1 / 3) * d a F`. -/
theorem IsEuclideanNeutralGeometry.center_median_ratio_eq_one_third
    (hE : IsEuclideanNeutralGeometry L d ang) {a b c D : P}
    (hEq : IsEquilateralTriangle L d a b c)
    (hD_pb : D ∈ perpBisector d b c ∩ perpBisector d c a) :
    d D (hE.isNeutralGeometry.1.1.1.midpoint b c) =
      (1 / 3 : ℝ) * d a (hE.isNeutralGeometry.1.1.1.midpoint b c) := by
  have hN := hE.isNeutralGeometry
  obtain ⟨h, hnc_Dbh, hmed, hdbl, _, hDhb, hDbh⟩ := eq_center_double hN hEq hD_pb
  have hiso := (hN.dist_eq_iff_ang_eq hnc_Dbh).mpr
    (by rw [hDbh, (hE.ang_eq_pi_div_three_of_isEquilateralTriangle hEq).2.1, hDhb])
  linarith

/-- **Hyperbolic Equilateral Triangle Median Ratio**: in a hyperbolic neutral geometry, the center
`D` of an equilateral triangle `(a, b, c)` satisfies `d D F < (1 / 3) * d a F`. -/
theorem IsHyperbolicNeutralGeometry.center_median_ratio_lt_one_third
    (hH : IsHyperbolicNeutralGeometry L d ang) {a b c D : P}
    (hEq : IsEquilateralTriangle L d a b c)
    (hD_pb : D ∈ perpBisector d b c ∩ perpBisector d c a) :
    d D (hH.isNeutralGeometry.1.1.1.midpoint b c) <
      (1 / 3 : ℝ) * d a (hH.isNeutralGeometry.1.1.1.midpoint b c) := by
  have hN := hH.isNeutralGeometry
  obtain ⟨h, hnc_Dbh, hmed, hdbl, _, hDhb, hDbh⟩ := eq_center_double hN hEq hD_pb
  have hlt := (hN.dist_lt_dist_iff_ang_lt_ang hnc_Dbh).mpr
    (by rw [hDbh, hDhb]; exact (hH.ang_lt_pi_div_three_of_isEquilateralTriangle hEq).2.1)
  linarith

end EquilateralTriangle

section Witnesses

/-- Positive witness for `BirkhoffGeometry.IsEquilateralTriangle` on `ℝ × ℝ`. -/
theorem isEquilateralTriangle_euclideanPlane_witness :
    IsEquilateralTriangle euclideanPlaneLines euclideanPlaneDist
      (0, 0) (2, 0) (1, Real.sqrt 3) := by
  refine isEquilateralTriangle_iff.mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨l, hl, h0, h1, h2⟩
    obtain ⟨p₀, v, _, rfl⟩ := mem_euclideanPlaneLines_iff.mp hl
    obtain ⟨t₀, ht₀⟩ := h0; obtain ⟨t₁, ht₁⟩ := h1; obtain ⟨t₂, ht₂⟩ := h2
    have h0x : (0 : ℝ) = p₀.1 + t₀ * v.1 := congrArg Prod.fst ht₀
    have h0y : (0 : ℝ) = p₀.2 + t₀ * v.2 := congrArg Prod.snd ht₀
    have h1x : (2 : ℝ) = p₀.1 + t₁ * v.1 := congrArg Prod.fst ht₁
    have h1y : (0 : ℝ) = p₀.2 + t₁ * v.2 := congrArg Prod.snd ht₁
    have h2y : Real.sqrt 3 = p₀.2 + t₂ * v.2 := congrArg Prod.snd ht₂
    have hv2 : v.2 = 0 := (mul_eq_zero.mp (show (t₁ - t₀) * v.2 = 0 by
      linear_combination h0y - h1y)).resolve_left (fun h ↦ by
      have : (2 : ℝ) = (t₁ - t₀) * v.1 := by linear_combination h1x - h0x
      rw [h, zero_mul] at this; norm_num at this)
    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne' (by
      have : Real.sqrt 3 = (t₂ - t₀) * v.2 := by linear_combination h2y - h0y
      rw [hv2, mul_zero] at this; exact this)
  · rw [euclideanPlaneDist_apply, euclideanPlaneDist_apply]
    congr 1; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  · rw [euclideanPlaneDist_apply, euclideanPlaneDist_apply]
    congr 1; rw [show ((2 : ℝ) - 1) ^ 2 + (0 - Real.sqrt 3) ^ 2 =
      (1 - 0) ^ 2 + (Real.sqrt 3 - 0) ^ 2 by ring]

/-- Negative witness for `BirkhoffGeometry.IsEquilateralTriangle` on `ℝ × ℝ`. -/
theorem not_isEquilateralTriangle_euclideanPlane_witness :
    ¬ IsEquilateralTriangle euclideanPlaneLines euclideanPlaneDist (0, 0) (1, 0) (0, 2) := by
  intro h; have h1 := h.2.1; rw [euclideanPlaneDist_apply, euclideanPlaneDist_apply] at h1
  have hsq := congrArg (· ^ 2) h1
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq; norm_num at hsq

/-- Positive witness for Euclidean equilateral median ratio `1 / 3` on `ℝ × ℝ`. -/
theorem center_median_ratio_euclideanPlane_witness :
    ∃ D : ℝ × ℝ,
      D ∈ perpBisector euclideanPlaneDist (2, 0) (1, Real.sqrt 3) ∩
        perpBisector euclideanPlaneDist (1, Real.sqrt 3) (0, 0) ∧
      euclideanPlaneDist D
        (isNeutralGeometry_euclideanPlane.1.1.1.midpoint (2, 0) (1, Real.sqrt 3)) =
        (1 / 3 : ℝ) * euclideanPlaneDist (0, 0)
          (isNeutralGeometry_euclideanPlane.1.1.1.midpoint (2, 0) (1, Real.sqrt 3)) := by
  obtain ⟨D, ⟨⟨hpb, _⟩, _⟩, _⟩ :=
    isNeutralGeometry_euclideanPlane.existsUnique_center_of_isEquilateralTriangle
      isEquilateralTriangle_euclideanPlane_witness
  exact ⟨D, hpb, isEuclideanNeutralGeometry_euclideanPlane.center_median_ratio_eq_one_third
    isEquilateralTriangle_euclideanPlane_witness hpb⟩

end Witnesses

end BirkhoffGeometry
