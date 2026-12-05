module

public import PaperLib.Geometry.Neutral.Reflection

/-!
# Lambert Monotonicity and the Right- and Acute-Angle Hypotheses

Synthetic theory of Lambert's right-angle and acute-angle hypotheses in `namespace BirkhoffGeometry`
on any `IsNeutralGeometry L d ang`: right-angle uniformity, equidistant Saccheri perpendiculars,
tiled-rectangle constant intercept drop and transversal intersection; hyperbolic Lambert side
dominance, dropped perpendicular monotonicity, superlinear equal-step increment growth, unbounded
divergence, and disjoint elevated perpendiculars; and a hyperboloid plane witness.

## Main declarations

- `BirkhoffGeometry.IsNeutralGeometry.isRectangle_of_exists_isRectangle`,
  `BirkhoffGeometry.IsEuclideanNeutralGeometry.isRectangle_of_isLambertQuad`,
  `BirkhoffGeometry.IsEuclideanNeutralGeometry.summit_ang_eq_pi_div_two_of_isSaccheriQuad`,
  `BirkhoffGeometry.IsEuclideanNeutralGeometry.saccheri_dropped_perp_eq`,
  `BirkhoffGeometry.IsEuclideanNeutralGeometry.saccheri_erected_perp_inter_eq`,
  `BirkhoffGeometry.IsEuclideanNeutralGeometry.tiled_rectangle_intercept_lt_iff`,
  `BirkhoffGeometry.IsEuclideanNeutralGeometry.tiled_rectangle_intercept_drop_const`,
  `BirkhoffGeometry.IsEuclideanNeutralGeometry.exists_inter_opposite_side_of_acute_transversal`,
  `BirkhoffGeometry.IsEuclideanNeutralGeometry.exists_inter_opposite_side_of_obtuse_transversal`.
- `BirkhoffGeometry.IsHyperbolicNeutralGeometry.dist_lt_of_isLambertQuad`,
  `BirkhoffGeometry.IsNeutralGeometry.dropped_perp_foot_metricBetween`,
  `BirkhoffGeometry.IsHyperbolicNeutralGeometry.dropped_perp_strictMono`,
  `BirkhoffGeometry.IsHyperbolicNeutralGeometry.dropped_fourth_ang_strictAnti`,
  `BirkhoffGeometry.IsHyperbolicNeutralGeometry.dropped_perp_sub_lt_sub_of_eq_step`,
  `BirkhoffGeometry.IsHyperbolicNeutralGeometry.exists_dropped_perp_gt`,
  `BirkhoffGeometry.IsHyperbolicNeutralGeometry.exists_divergent_common_perp_lines`,
  `BirkhoffGeometry.IsHyperbolicNeutralGeometry.exists_elevated_perp_disjoint`.
- `BirkhoffGeometry.hyperbolic_lambert_hyperboloidPlane_witness`.
-/

@[expose] public section

namespace BirkhoffGeometry

section Helpers
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}

private abbrev mltL (L : Set (Set P)) (a b : P) := mem_lineThrough_left L a b

private abbrev mltR (L : Set (Set P)) (a b : P) := mem_lineThrough_right L a b

private abbrev ltm (hL : IsIncidenceGeometry L) {a b : P} (h : a ≠ b) := lineThrough_mem hL h

private abbrev lteq (hL : IsIncidenceGeometry L) {a b c : P} (h : MetricBetween L d a b c) :=
  lineThrough_eq_of_metricBetween hL h

private abbrev sside (hM : IsMetricGeometry L d) {l₁ l₂ : Set P} (h : AreDisjointParallel L l₁ l₂)
    {x y : P} (hx : x ∈ l₂) (hy : y ∈ l₂) := sameSide_of_areDisjointParallel hM h hx hy

private abbrev mray_sub (hL : IsIncidenceGeometry L) {l : Set P} (hl : l ∈ L) {a b : P}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) := @metricRay_subset_of_mem P L d hL l hl a b ha hb hab

private abbrev col_iff (hL : IsIncidenceGeometry L) {a b : P} (hab : a ≠ b) (c : P) :=
  areCollinear_iff_mem_lineThrough hL hab c

private lemma mem_lt_mid (hL : IsIncidenceGeometry L) {a b c : P} (h : MetricBetween L d a b c) :
    b ∈ lineThrough L a c :=
  (col_iff hL (metricBetween_iff.mp h).2.2.1 b).mp (metricBetween_iff.mp h).2.2.2.1.perm₂₃

private lemma lt_sub (hL : IsIncidenceGeometry L) {l : Set P} (hl : l ∈ L) {a b : P}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : lineThrough L a b = l :=
  (eq_lineThrough_of_mem hL hab hl ha hb).symm

private lemma ncol_notMem (hL : IsIncidenceGeometry L) {a b c : P} (hab : a ≠ b)
    (hc : c ∉ lineThrough L a b) : ¬ AreCollinear L a b c := fun h ↦ hc ((col_iff hL hab c).mp h)

private lemma ncol_line (hL : IsIncidenceGeometry L) {l : Set P} (hl : l ∈ L) {a b c : P}
    (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∉ l) : ¬ AreCollinear L a b c :=
  ncol_notMem hL hab (lt_sub hL hl ha hb hab ▸ hc)

private lemma notMem_par {l₁ l₂ : Set P} (h : AreDisjointParallel L l₁ l₂) {x : P} (hx : x ∈ l₁) :
    x ∉ l₂ := fun h2 ↦ Set.disjoint_left.mp (areDisjointParallel_iff.mp h).2.2.2 hx h2

private lemma perp_ang (hG : IsProtractorGeometry L d ang) {l m : Set P}
    (hp : ArePerpendicular L ang l m) {o x y : P} (ho : o ∈ l ∩ m) (hx : x ∈ l ∧ x ≠ o)
    (hy : y ∈ m ∧ y ≠ o) : ang x o y = Real.pi / 2 :=
  hG.ang_eq_pi_div_two_of_arePerpendicular hp ho hx hy

private lemma perp_of_ang (hL : IsIncidenceGeometry L) {a b c : P} (hab : a ≠ b)
    (hc : c ∉ lineThrough L a b) (hang : ang c a b = Real.pi / 2) :
    ArePerpendicular L ang (lineThrough L c a) (lineThrough L a b) :=
  have hca : c ≠ a := fun h ↦ hc (h ▸ mltL L a b)
  arePerpendicular_iff.mpr ⟨ltm hL hca, ltm hL hab, fun heq ↦ hc (heq ▸ mltL L c a), a,
    ⟨mltR L c a, mltL L a b⟩, c, ⟨mltL L c a, hca⟩, b, ⟨mltR L a b, hab.symm⟩, hang⟩

private lemma perp_of_ang_r (hG : IsProtractorGeometry L d ang) {a b c : P} (hab : a ≠ b)
    (hc : c ∉ lineThrough L a b) (hang : ang a b c = Real.pi / 2) :
    ArePerpendicular L ang (lineThrough L c b) (lineThrough L a b) :=
  lineThrough_comm L b a ▸ perp_of_ang hG.1.1.isIncidenceGeometry hab.symm
    (lineThrough_comm L a b ▸ hc) ((hG.ang_comm c b a).trans hang)

private lemma perp_eq_mem (hG : IsProtractorGeometry L d ang) {l m₁ m₂ : Set P} (hl : l ∈ L)
    {p : P} (hp : p ∈ l) (hp₁ : p ∈ m₁) (hp₂ : p ∈ m₂) (h₁ : ArePerpendicular L ang m₁ l)
    (h₂ : ArePerpendicular L ang m₂ l) : m₁ = m₂ :=
  (hG.existsUnique_arePerpendicular_mem hl hp).unique
    ⟨hp₁, h₁.symm hG.ang_comm⟩ ⟨hp₂, h₂.symm hG.ang_comm⟩

private lemma foot_of_perp (hN : IsNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L) {x f : P}
    (hxf : x ≠ f) (hfl : f ∈ l) (hp : ArePerpendicular L ang (lineThrough L x f) l) :
    hN.perpFoot hl x = f :=
  (hN.perpFoot_unique hl (isPerpFoot_iff.mpr ⟨hl, hfl, Or.inr ⟨hxf, hp⟩⟩)).symm

private lemma ang_add_int (hG : IsProtractorGeometry L d ang) {a b c p : P}
    (hnc : ¬ AreCollinear L a b c) (hp : p ∈ angleInterior L d a b c) :
    ang b a p + ang p a c = ang b a c :=
  (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1 a b c p hnc hp

private lemma ang_supp (hG : IsProtractorGeometry L d ang) {b a c p : P}
    (h : MetricBetween L d b a c) (hp : p ∉ lineThrough L b c) : ang b a p + ang p a c = Real.pi :=
  (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).2 a b c p h hp

private lemma sameSide_of_btw (hP : IsPaschGeometry L d) {l : Set P} (hl : l ∈ L) {p m q : P}
    (hss : SameSide L d l p q) (hbtw : MetricBetween L d p m q) : SameSide L d l p m := by
  have hd := hP.isMetricGeometry.isDistanceFunction
  obtain ⟨h₁, h₂, hh⟩ := hP.satisfiesPlaneSeparation l hl
  have hpq := (metricBetween_iff.mp hbtw).2.2.1; rw [hh.sameSide_iff hd] at hss ⊢
  exact hss.elim (fun ⟨hp₁, hq₁⟩ ↦ Or.inl
    ⟨hp₁, (isHalfPlanePairFor_iff.mp hh).2.2.1 p hp₁ q hq₁ hpq (Or.inr (Or.inr hbtw))⟩)
    (fun ⟨hp₂, hq₂⟩ ↦ Or.inr
      ⟨hp₂, (isHalfPlanePairFor_iff.mp hh).2.2.2.1 p hp₂ q hq₂ hpq (Or.inr (Or.inr hbtw))⟩)

private lemma mem_ray_or_btw (hM : IsMetricGeometry L d) {l : Set P} (hl : l ∈ L) {a b c : P}
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a ≠ b) (hac : a ≠ c) :
    c ∈ metricRay L d a b \ {a} ∨ MetricBetween L d c a b := by
  by_cases hcb : c = b; · exact Or.inl (hcb.symm ▸ right_mem_metricRay_sdiff hab)
  · rcases hM.metricBetween_trichotomy hab (Ne.symm hcb) hac ⟨l, hl, ha, hb, hc⟩ with
        ⟨h1, _, _⟩ | ⟨h2, _, _⟩ | ⟨h3, _, _⟩
    · exact Or.inl ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inr h1))), hac.symm⟩
    · exact Or.inr (h2.symm hM.isDistanceFunction)
    · exact Or.inl ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inl h3))), hac.symm⟩

private lemma btw_of_ray_btw (hM : IsMetricGeometry L d) {w x y z : P}
    (hw : w ∈ metricRay L d y x \ {y}) (hxyz : MetricBetween L d x y z) :
    MetricBetween L d w y z := by
  have hL := hM.isIncidenceGeometry; have hyx := (metricBetween_iff.mp hxyz).1.symm
  have hw_l : w ∈ lineThrough L x z := (lteq hL hxyz).1 ▸ lineThrough_comm L y x ▸
    mray_sub hL (ltm hL hyx) (mltL L y x) (mltR L y x) hyx hw.1
  rcases mem_ray_or_btw hM (ltm hL (metricBetween_iff.mp hxyz).2.2.1) (mem_lt_mid hL hxyz)
      (mltR L x z) hw_l (metricBetween_iff.mp hxyz).2.1 (fun h ↦ hw.2 h.symm) with hray | hbtw
  · exfalso; have hmem : w ∈ metricRay L d y x ∩ metricRay L d y z := ⟨hw.1, hray.1⟩
    rw [hM.metricRay_inter_of_metricBetween hxyz] at hmem; exact hw.2 hmem
  · exact hbtw

private lemma ang_btw_l (hG : IsProtractorGeometry L d ang) {a b c p : P}
    (h : MetricBetween L d a b c) (hp : a ≠ p) : ang b a p = ang c a p :=
  (hG.ang_eq_of_mem_metricRay (metricBetween_iff.mp h).2.2.1 hp
    ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inl h))), (metricBetween_iff.mp h).1.symm⟩
    (right_mem_metricRay_sdiff hp)).symm

private lemma ang_btw_r (hG : IsProtractorGeometry L d ang) {a b c p : P}
    (h : MetricBetween L d a b c) (hp : a ≠ p) : ang p a b = ang p a c := by
  rw [hG.ang_comm p a b, ang_btw_l hG h hp, hG.ang_comm]

private lemma par_perp_l (hN : IsNeutralGeometry L d ang) {l m₁ m₂ : Set P} {a b : P}
    (hp₁ : ArePerpendicular L ang m₁ l) (hp₂ : ArePerpendicular L ang m₂ l)
    (ha₁ : a ∈ m₁) (hal : a ∈ l) (hb₂ : b ∈ m₂) (hbl : b ∈ l) (hab : a ≠ b) :
    AreDisjointParallel L m₁ m₂ :=
  hN.areDisjointParallel_of_arePerpendicular (fun heq ↦ hab (subsingleton_inter_of_mem_ne
    hN.1.1.1.isIncidenceGeometry hp₁.mem_left hp₁.mem_right hp₁.ne ⟨ha₁, hal⟩ ⟨heq ▸ hb₂, hbl⟩))
    hp₁ hp₂

private lemma par_common_perp (hN : IsNeutralGeometry L d ang) {l₁ l₂ m : Set P} {a b : P}
    (hp₁ : ArePerpendicular L ang m l₁) (hp₂ : ArePerpendicular L ang m l₂) (hal₁ : a ∈ l₁)
    (ham : a ∈ m) (hbl₂ : b ∈ l₂) (hbm : b ∈ m) (hab : a ≠ b) : AreDisjointParallel L l₁ l₂ :=
  par_perp_l hN (hp₁.symm hN.1.ang_comm) (hp₂.symm hN.1.ang_comm) hal₁ ham hbl₂ hbm hab

private lemma birectangular_facts (hN : IsNeutralGeometry L d ang) {a b c d_pt : P}
    (hab : a ≠ b) (hss : SameSide L d (lineThrough L a b) d_pt c)
    (ha : ang d_pt a b = Real.pi / 2) (hb : ang a b c = Real.pi / 2) :
    AreDisjointParallel L (lineThrough L a d_pt) (lineThrough L b c) ∧
      SameSide L d (lineThrough L a d_pt) b c ∧ SameSide L d (lineThrough L b c) a d_pt ∧
      SameSide L d (lineThrough L c d_pt) b a ∧ ¬ AreCollinear L b a c ∧
      ¬ AreCollinear L d_pt a c ∧ c ∈ angleInterior L d a b d_pt ∧
      a ∈ angleInterior L d c b d_pt := by
  have hG := hN.1; have hP := hN.1.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  obtain ⟨hd_not, hc_not, _⟩ := sameSide_iff.mp hss
  have had : a ≠ d_pt := fun h ↦ hd_not (h ▸ mltL L a b)
  have hbc : b ≠ c := fun h ↦ hc_not (h ▸ mltR L a b)
  have hpar : AreDisjointParallel L (lineThrough L a d_pt) (lineThrough L b c) := by
    rw [lineThrough_comm L a d_pt, lineThrough_comm L b c]
    exact par_perp_l hN (perp_of_ang hL hab hd_not ha) (perp_of_ang_r hG hab hc_not hb)
      (mltR L d_pt a) (mltL L a b) (mltR L c b) (mltR L a b) hab
  have hss_ad := sside hM hpar (mltL L b c) (mltR L b c)
  have hss_bc := sside hM (areDisjointParallel_symm hpar) (mltL L a d_pt) (mltR L a d_pt)
  have hnc_bac : ¬ AreCollinear L b a c := fun h ↦ hc_not ((col_iff hL hab c).mp h.perm₁₂)
  have hnc_dac : ¬ AreCollinear L d_pt a c := fun h ↦
    notMem_par hpar ((col_iff hL had c).mp h.perm₁₂) (mltR L b c)
  have htwo := hN.ang_add_ang_lt_pi (fun h ↦ hnc_bac h.rot); rw [hG.ang_comm c b a, hb] at htwo
  have hc_int : c ∈ angleInterior L d a b d_pt := (hG.mem_angleInterior_iff_ang_lt
    (ncol_notMem hL hab hd_not) (hss.symm hd) (sameSide_iff.mp hss_ad).2.1).mpr
    (by rw [hG.ang_comm b a d_pt, ha, hG.ang_comm b a c]; linarith)
  have hcd : c ≠ d_pt := fun h ↦ (sameSide_iff.mp hss_ad).2.1 (h ▸ mltR L a d_pt)
  have hss_cd : SameSide L d (lineThrough L c d_pt) b a := by
    refine sameSide_iff_openMetricSegment.mpr
      ⟨fun h ↦ (sameSide_iff.mp hss_bc).2.1 ((col_iff hL hbc d_pt).mp
        ((col_iff hL hcd b).mpr h).rot.rot), fun h ↦ hnc_dac ((col_iff hL hcd a).mpr h).rot,
        Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx_seg, hx_cd⟩ ↦ ?_⟩
    have hx_btw := mem_openMetricSegment_iff.mp hx_seg
    have hx_ab : x ∈ lineThrough L a b := lineThrough_comm L b a ▸ mem_lt_mid hL hx_btw
    rcases hM.metricBetween_trichotomy (fun h : x = c ↦ hc_not (h ▸ hx_ab)) hcd
        (fun h : x = d_pt ↦ hd_not (h ▸ hx_ab))
        ⟨lineThrough L c d_pt, ltm hL hcd, hx_cd, mltL L c d_pt, mltR L c d_pt⟩ with
        ⟨h1, _, _⟩ | ⟨h2, _, _⟩ | ⟨h3, _, _⟩
    · exact Set.eq_empty_iff_forall_notMem.mp (sameSide_iff_openMetricSegment.mp
        (hP.sameSide_trans (ltm hL hbc) (hP.sameSide_of_metricBetween_mem_line
          (ltm hL hbc) (mltL L b c) (sameSide_iff.mp hss_bc).1 hx_btw) hss_bc)).2.2
        c ⟨mem_openMetricSegment_iff.mpr h1, mltR L b c⟩
    · exact Set.eq_empty_iff_forall_notMem.mp (sameSide_iff_openMetricSegment.mp hss).2.2 x
        ⟨mem_openMetricSegment_iff.mpr (h2.symm hd), hx_ab⟩
    · exact Set.eq_empty_iff_forall_notMem.mp (sameSide_iff_openMetricSegment.mp
        (hP.sameSide_trans (ltm hL had) (hP.sameSide_of_metricBetween_mem_line
          (ltm hL had) (mltL L a d_pt) (sameSide_iff.mp hss_ad).1 (hx_btw.symm hd))
          hss_ad)).2.2 d_pt ⟨mem_openMetricSegment_iff.mpr h3, mltR L a d_pt⟩
  exact ⟨hpar, hss_ad, hss_bc, hss_cd, hnc_bac, hnc_dac, hc_int,
    mem_angleInterior_iff.mpr ⟨lineThrough_comm L b c ▸ hss_bc, hss_cd.symm hd⟩⟩

private lemma birectangular_summit_sum (hN : IsNeutralGeometry L d ang) {a b c d_pt : P}
    (hab : a ≠ b) (hss : SameSide L d (lineThrough L a b) d_pt c)
    (ha : ang d_pt a b = Real.pi / 2) (hb : ang a b c = Real.pi / 2) :
    Real.pi + ang a d_pt c + ang b c d_pt =
      triangleAngleSum ang b a c + triangleAngleSum ang d_pt a c := by
  have hG := hN.1; have hL := hN.1.1.1.isIncidenceGeometry
  obtain ⟨_, _, hss_bc, _, _, _, hc_int, ha_int⟩ := birectangular_facts hN hab hss ha hb
  have hadd_a := ang_add_int hG (ncol_notMem hL hab (sameSide_iff.mp hss).1) hc_int
  have hadd_c := ang_add_int hG (fun h ↦ (sameSide_iff.mp hss_bc).2.1 ((col_iff hL
    (fun heq : b = c ↦ (sameSide_iff.mp hss).2.1 (heq ▸ mltR L a b)) d_pt).mp h.perm₁₂)) ha_int
  simp only [triangleAngleSum_apply]; rw [hG.ang_comm b a d_pt, ha] at hadd_a
  rw [hG.ang_comm d_pt a c, hG.ang_comm d_pt c a, hb]; linarith

private lemma saccheri_cut (hN : IsNeutralGeometry L d ang) {x y z w : P} (hxy : x ≠ y)
    (hss : SameSide L d (lineThrough L x y) w z) (hx : ang w x y = Real.pi / 2)
    (hy : ang x y z = Real.pi / 2) (hlt : d y z < d x w) :
    ∃ w', MetricBetween L d x w' w ∧ d x w' = d y z ∧ IsSaccheriQuad L d ang x y z w' := by
  have hG := hN.1; have hP := hN.1.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  obtain ⟨hw_not, hz_not, _⟩ := sameSide_iff.mp hss
  have hxw : x ≠ w := fun h ↦ hw_not (h ▸ mltL L x y)
  obtain ⟨w', ⟨hw'_ray, hxw'⟩, _⟩ := hM.existsUnique_mem_metricRay_dist_eq hxw (hd.nonneg y z)
  have hbtw := hM.metricBetween_of_mem_metricRay_of_dist_lt hxw hw'_ray
    (hxw' ▸ hd.pos_of_ne (fun h ↦ hz_not (h ▸ mltR L x y))) (hxw'.symm ▸ hlt)
  refine ⟨w', hbtw, hxw', isSaccheriQuad_iff.mpr ⟨hxy, hP.sameSide_trans (ltm hL hxy)
    ((hP.sameSide_of_mem_metricRay (ltm hL hxy) (mltL L x y) hw_not
      ⟨hw'_ray, (metricBetween_iff.mp hbtw).1.symm⟩).symm hd) hss,
    (ang_btw_l hG hbtw hxy).trans hx, (hG.ang_comm z y x).trans hy, hxw'⟩⟩

private lemma birectangular_dist_lt_iff (hN : IsNeutralGeometry L d ang) {a b c d_pt : P}
    (hab : a ≠ b) (hss : SameSide L d (lineThrough L a b) d_pt c)
    (ha : ang d_pt a b = Real.pi / 2) (hb : ang a b c = Real.pi / 2) :
    d b c < d a d_pt ↔ ang a d_pt c < ang b c d_pt := by
  have hG := hN.1; have hP := hN.1.1; have hL := hN.1.1.1.isIncidenceGeometry
  have hd := hN.1.1.1.isDistanceFunction
  have himp : ∀ {x y z w : P}, x ≠ y → SameSide L d (lineThrough L x y) w z →
      ang w x y = Real.pi / 2 → ang x y z = Real.pi / 2 → d y z < d x w →
      ang x w z < ang y z w := fun {x y z w} hxy hss' hx hy hlt ↦ by
    obtain ⟨w', hbtw, _, hS⟩ := saccheri_cut hN hxy hss' hx hy hlt
    have hyz : y ≠ z := fun h ↦ (sameSide_iff.mp hss').2.1 (h ▸ mltR L x y)
    obtain ⟨_, hss_xw, hss_yz, hss_zw, _, _, _, _⟩ := birectangular_facts hN hxy hss' hx hy
    have hzw : z ≠ w := fun h ↦ (sameSide_iff.mp hss_xw).2.1 (h ▸ mltR L x w)
    have hnc : ¬ AreCollinear L w' z w := fun h ↦ (sameSide_iff.mp hss_xw).2.1
      ((lteq hL hbtw).2 ▸ (col_iff hL (metricBetween_iff.mp hbtw).2.1 z).mp h.perm₂₃)
    have hext := hN.ang_lt_exterior_right (fun h ↦ hnc h.rot.rot) (hbtw.symm hd)
    have hadd := ang_add_int hG (fun h ↦ (sameSide_iff.mp hss_yz).2.1
      ((col_iff hL hyz w).mp h.perm₁₂)) (mem_angleInterior_iff.mpr ⟨lineThrough_comm L y z ▸
        hP.sameSide_trans (ltm hL hyz) ((sameSide_of_btw hP (ltm hL hyz) hss_yz hbtw).symm hd)
          hss_yz, hP.sameSide_trans (ltm hL hzw) (hP.sameSide_of_metricBetween_mem_line (ltm hL hzw)
            (mltR L z w) (sameSide_iff.mp hss_zw).2.1 (hbtw.symm hd)) (hss_zw.symm hd)⟩)
    rw [← ang_btw_l hG (hbtw.symm hd) hzw.symm, hG.ang_comm z w' x] at *
    linarith [hN.summit_ang_eq_of_isSaccheriQuad hS,
      hG.ang_pos_of_not_areCollinear (fun h ↦ hnc h.perm₁₂),
      hG.ang_comm w' w z, hG.ang_comm y z w', hG.ang_comm w' z w, hG.ang_comm y z w]
  refine ⟨himp hab hss ha hb, fun hang ↦ ?_⟩
  rcases lt_trichotomy (d b c) (d a d_pt) with hlt | heq | hgt; · exact hlt
  · linarith [hN.summit_ang_eq_of_isSaccheriQuad
      (isSaccheriQuad_iff.mpr ⟨hab, hss, ha, (hG.ang_comm c b a).trans hb, heq.symm⟩)]
  · linarith [himp hab.symm (lineThrough_comm L a b ▸ hss.symm hd)
      ((hG.ang_comm c b a).trans hb) ((hG.ang_comm b a d_pt).trans ha) hgt]

private lemma btw_perpFoot_acute (hN : IsNeutralGeometry L d ang) {a b c : P}
    (hnc : ¬ AreCollinear L a b c) (ha : ang c a b < Real.pi / 2) (hb : ang c b a < Real.pi / 2) :
    MetricBetween L d a (hN.perpFoot (ltm hN.1.1.1.isIncidenceGeometry
      (ne₁₂_of_not_areCollinear hN.1.1.1.isIncidenceGeometry hnc)) c) b := by
  have hG := hN.1; have hM := hN.1.1.1; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction; have hab := ne₁₂_of_not_areCollinear hL hnc
  have hl := ltm hL hab
  have hc_not : c ∉ lineThrough L a b := fun h ↦ hnc ((col_iff hL hab c).mpr h)
  set f := hN.perpFoot hl c; have hf_l := hN.perpFoot_mem hl c
  have hcf : c ≠ f := fun h ↦ hc_not (h ▸ hf_l)
  have hperp := hN.arePerpendicular_lineThrough_perpFoot hl hc_not
  have hfa : f ≠ a := fun h ↦ by
    have := perp_ang hG hperp ⟨mltR L c f, hf_l⟩ ⟨mltL L c f, hcf⟩ ⟨mltR L a b, h.symm ▸ hab.symm⟩
    rw [h] at this; linarith
  have hfb : f ≠ b := fun h ↦ by
    have := perp_ang hG hperp ⟨mltR L c f, hf_l⟩ ⟨mltL L c f, hcf⟩ ⟨mltL L a b, h.symm ▸ hab⟩
    rw [h] at this; linarith
  rcases hM.metricBetween_trichotomy hab hfb.symm hfa.symm
      ⟨lineThrough L a b, hl, mltL L a b, mltR L a b, hf_l⟩ with
      ⟨h1, _, _⟩ | ⟨h2, _, _⟩ | ⟨h3, _, _⟩
  · exfalso
    have hr := perp_ang hG hperp ⟨mltR L c f, hf_l⟩ ⟨mltL L c f, hcf⟩ ⟨mltR L a b, hfb.symm⟩
    linarith [hN.ang_lt_exterior_right (fun h ↦ ncol_line hL hl hfb hf_l (mltR L a b) hc_not h.rot)
      (h1.symm hd), hG.ang_comm c f b, hG.ang_comm c b a]
  · exfalso
    have hr := perp_ang hG hperp ⟨mltR L c f, hf_l⟩ ⟨mltL L c f, hcf⟩ ⟨mltL L a b, hfa.symm⟩
    linarith [hN.ang_lt_exterior_right (fun h ↦ ncol_line hL hl hfa hf_l (mltL L a b) hc_not h.rot)
      (h2.symm hd), hG.ang_comm c f a, hG.ang_comm c a b]
  · exact h3

end Helpers

section RightAngleHypothesis
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}

/-- **Particular Implies General for Lambert Quadrilaterals**: existence of one rectangle implies
Playfair's parallel postulate and that every Lambert quadrilateral is a rectangle. -/
theorem IsNeutralGeometry.isRectangle_of_exists_isRectangle (hN : IsNeutralGeometry L d ang)
    (hex : ∃ a₀ b₀ c₀ d₀ : P, IsRectangle L d ang a₀ b₀ c₀ d₀) :
    SatisfiesPlayfair L ∧
      ∀ a b c d_pt : P, IsLambertQuad L d ang a b c d_pt → IsRectangle L d ang a b c d_pt := by
  have hplay := hN.satisfiesPlayfair_iff_exists_isRectangle.mpr hex
  refine ⟨hplay, fun a b c d_pt hLmb ↦ isRectangle_iff.mpr ⟨hLmb, ?_⟩⟩
  have hE : IsEuclideanNeutralGeometry L d ang := isEuclideanNeutralGeometry_iff.mpr ⟨hN, hplay⟩
  obtain ⟨hnc₁, hnc₂⟩ := hN.not_areCollinear_diags_of_isLambertQuad hLmb
  linarith [hN.three_pi_div_two_add_ang_eq_of_isLambertQuad hLmb,
    hE.triangleAngleSum_eq_pi hnc₁, hE.triangleAngleSum_eq_pi hnc₂]

/-- In any Euclidean neutral geometry, every Lambert quadrilateral is a rectangle. -/
theorem IsEuclideanNeutralGeometry.isRectangle_of_isLambertQuad
    (hE : IsEuclideanNeutralGeometry L d ang) {a b c d_pt : P}
    (hLmb : IsLambertQuad L d ang a b c d_pt) : IsRectangle L d ang a b c d_pt :=
  (hE.isNeutralGeometry.isRectangle_of_exists_isRectangle
    (hE.isNeutralGeometry.satisfiesPlayfair_iff_exists_isRectangle.mp hE.satisfiesPlayfair)).2
    a b c d_pt hLmb

/-- In any Euclidean neutral geometry, both summit angles of a Saccheri quadrilateral are right. -/
theorem IsEuclideanNeutralGeometry.summit_ang_eq_pi_div_two_of_isSaccheriQuad
    (hE : IsEuclideanNeutralGeometry L d ang) {a b c d_pt : P}
    (hS : IsSaccheriQuad L d ang a b c d_pt) :
    ang a d_pt c = Real.pi / 2 ∧ ang b c d_pt = Real.pi / 2 := by
  have hN := hE.isNeutralGeometry
  obtain ⟨hnc₁, hnc₂⟩ := hN.not_areCollinear_diags_of_isSaccheriQuad hS
  have h1 : ang a d_pt c = Real.pi / 2 := by
    linarith [hN.two_mul_summit_ang_add_pi_eq_of_isSaccheriQuad hS,
      hE.triangleAngleSum_eq_pi hnc₁, hE.triangleAngleSum_eq_pi hnc₂]
  exact ⟨h1, (hN.summit_ang_eq_of_isSaccheriQuad hS).symm.trans h1⟩

private lemma rect_of_saccheri (hE : IsEuclideanNeutralGeometry L d ang) {a b c d_pt : P}
    (hS : IsSaccheriQuad L d ang a b c d_pt) : IsRectangle L d ang a b c d_pt := by
  have hN := hE.isNeutralGeometry; have hG := hN.1; have hd := hN.1.1.1.isDistanceFunction
  obtain ⟨hab, hss, ha, hb, _⟩ := isSaccheriQuad_iff.mp hS
  have hb' := (hG.ang_comm a b c).trans hb
  have hsum := hE.summit_ang_eq_pi_div_two_of_isSaccheriQuad hS
  exact isRectangle_iff.mpr ⟨isLambertQuad_iff.mpr
    ⟨hab, fun h ↦ (sameSide_iff.mp hss).2.1 (h ▸ mltR L a b), hss,
      (birectangular_facts hN hab hss ha hb').2.2.1.symm hd, ha, hb', hsum.2⟩,
    (hG.ang_comm c d_pt a).trans hsum.1⟩

/-- **Equidistant Dropped Perpendiculars for Saccheri Quadrilaterals**: in a Euclidean neutral
geometry, every perpendicular dropped from the summit line of a Saccheri quadrilateral to the base
line has length equal to the legs `d a d_pt = d b c`. -/
theorem IsEuclideanNeutralGeometry.saccheri_dropped_perp_eq
    (hE : IsEuclideanNeutralGeometry L d ang) {a b c d_pt p : P}
    (hS : IsSaccheriQuad L d ang a b c d_pt) (hp : p ∈ lineThrough L d_pt c) :
    let hl := lineThrough_mem hE.isNeutralGeometry.1.1.1.isIncidenceGeometry
      (isSaccheriQuad_iff.mp hS).1
    d p (hE.isNeutralGeometry.perpFoot hl p) = d a d_pt ∧
      d p (hE.isNeutralGeometry.perpFoot hl p) = d b c := by
  have hN := hE.isNeutralGeometry; have hG := hN.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  obtain ⟨hab, hss, ha, _, hleg⟩ := isSaccheriQuad_iff.mp hS
  have hl := ltm hL hab; have hpar := hN.areDisjointParallel_base_summit_of_isSaccheriQuad hS
  have hp_not := notMem_par (areDisjointParallel_symm hpar) hp
  have hd_not := (sameSide_iff.mp hss).1; have hda : d_pt ≠ a := fun h ↦ hd_not (h ▸ mltL L a b)
  set f := hN.perpFoot hl p with hf_def
  have hf_ab := hN.perpFoot_mem hl p; have hpf : p ≠ f := fun h ↦ hp_not (h ▸ hf_ab)
  have hmain : d p f = d a d_pt := by
    by_cases hpd : p = d_pt
    · subst hpd
      rw [hf_def, foot_of_perp hN hl hda (mltL L a b) (perp_of_ang hL hab hd_not ha), hd.comm]
    · have hcd := hN.summit_ne_of_isSaccheriQuad hS; have hperp_da := perp_of_ang hL hab hd_not ha
      have hperp_pf : ArePerpendicular L ang (lineThrough L p f) (lineThrough L a b) :=
        hf_def ▸ hN.arePerpendicular_lineThrough_perpFoot hl hp_not
      have hperp_dc := perp_of_ang hL hcd.symm (notMem_par hpar (mltL L a b))
        (hE.summit_ang_eq_pi_div_two_of_isSaccheriQuad hS).1
      have hfa : f ≠ a := fun h ↦ hperp_dc.ne (lineThrough_comm L a d_pt ▸
        (lt_sub hL (ltm hL hda) (perp_eq_mem hG hl (mltL L a b) (h ▸ mltR L p f)
          (mltR L d_pt a) hperp_pf hperp_da ▸ mltL L p f) (mltL L d_pt a) hpd).symm.trans
        (lt_sub hL (ltm hL hcd.symm) hp (mltL L d_pt c) hpd))
      have hside := (hN.opposite_sides_eq_of_isRectangle (hE.isRectangle_of_isLambertQuad
        (isLambertQuad_iff.mpr ⟨hda, hfa.symm, sside hM
          (par_perp_l hN hperp_da hperp_pf (mltR L d_pt a) (mltL L a b) (mltR L p f) hf_ab hfa.symm)
          (mltL L p f) (mltR L p f),
          (lt_sub hL hl (mltL L a b) hf_ab hfa.symm).symm ▸ sside hM hpar hp (mltL L d_pt c),
          (hG.ang_comm a d_pt p).symm ▸ perp_ang hG hperp_dc ⟨mltR L a d_pt, mltL L d_pt c⟩
            ⟨mltL L a d_pt, hda.symm⟩ ⟨hp, hpd⟩,
          perp_ang hG hperp_da ⟨mltR L d_pt a, mltL L a b⟩ ⟨mltL L d_pt a, hda⟩ ⟨hf_ab, hfa⟩,
          (hG.ang_comm a f p).trans (perp_ang hG hperp_pf ⟨mltR L p f, hf_ab⟩
            ⟨mltL L p f, hpf⟩ ⟨mltL L a b, hfa.symm⟩)⟩))).1
      rw [hd.comm d_pt a, hd.comm f p] at hside; exact hside.symm
  exact ⟨hmain, hmain.trans hleg⟩

/-- **Equidistant Erected Perpendiculars for Saccheri Quadrilaterals**: in a Euclidean neutral
geometry, a perpendicular erected at any point `q` on the base line of a Saccheri quadrilateral
meets the summit line in a unique point `p` at distance `d q p = d a d_pt = d b c`. -/
theorem IsEuclideanNeutralGeometry.saccheri_erected_perp_inter_eq
    (hE : IsEuclideanNeutralGeometry L d ang) {a b c d_pt q : P} {m : Set P}
    (hS : IsSaccheriQuad L d ang a b c d_pt) (hq : q ∈ lineThrough L a b)
    (hm : ArePerpendicular L ang m (lineThrough L a b)) (hqm : q ∈ m) :
    ∃! p : P, p ∈ m ∩ lineThrough L d_pt c ∧ d q p = d a d_pt ∧ d q p = d b c := by
  have hN := hE.isNeutralGeometry; have hG := hN.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  obtain ⟨hab, _, _, _, hleg⟩ := isSaccheriQuad_iff.mp hS
  have hcd := hN.summit_ne_of_isSaccheriQuad hS; have hl_dc := ltm hL hcd.symm
  have hpar := hN.areDisjointParallel_base_summit_of_isSaccheriQuad hS
  have hq_not := notMem_par hpar hq; set p := hN.perpFoot hl_dc q
  have hp_dc := hN.perpFoot_mem hl_dc q; have hqp : q ≠ p := fun h ↦ hq_not (h ▸ hp_dc)
  have hsum := hE.summit_ang_eq_pi_div_two_of_isSaccheriQuad hS
  have hdist : d q p = d a d_pt := by
    have hS' : IsSaccheriQuad L d ang d_pt c b a := isSaccheriQuad_iff.mpr
      ⟨hcd.symm, sside hM (areDisjointParallel_symm hpar) (mltL L a b) (mltR L a b),
        hsum.1, hsum.2, by rw [hd.comm d_pt a, hd.comm c b, hleg]⟩
    exact (hE.saccheri_dropped_perp_eq hS' hq).1.trans (hd.comm d_pt a)
  have hperp_ab : ArePerpendicular L ang (lineThrough L q p) (lineThrough L a b) := by
    obtain ⟨n, ⟨hqn, hpn⟩, _⟩ := hG.existsUnique_arePerpendicular_mem (ltm hL hqp) (mltL L q p)
    exact ((hE.existsUnique_areDisjointParallel_mem hl_dc hq_not).unique
      ⟨hqn, hN.areDisjointParallel_of_arePerpendicular
        (fun heq : lineThrough L d_pt c = n ↦ hq_not (heq ▸ hqn))
        ((hN.arePerpendicular_lineThrough_perpFoot hl_dc hq_not).symm hG.ang_comm)
        (hpn.symm hG.ang_comm)⟩ ⟨hq, areDisjointParallel_symm hpar⟩) ▸ hpn
  have hm_eq := perp_eq_mem hG (ltm hL hab) hq hqm (mltL L q p) hm hperp_ab
  refine ⟨p, ⟨⟨hm_eq.symm ▸ mltR L q p, hp_dc⟩, hdist, hdist.trans hleg⟩,
    fun p' ⟨⟨hp'm, hp'dc⟩, _⟩ ↦ subsingleton_inter_of_mem_ne hL hm.mem_left hl_dc
      (fun heq ↦ hq_not (heq ▸ hqm)) ⟨hp'm, hp'dc⟩ ⟨hm_eq.symm ▸ mltR L q p, hp_dc⟩⟩

private lemma tiled_setup (hN : IsNeutralGeometry L d ang) {a b c pa pb pc : P}
    (habc : MetricBetween L d a b c) (hss_ab : SameSide L d (lineThrough L a c) pa pb)
    (hss_bc : SameSide L d (lineThrough L a c) pb pc) (ha : ang pa a c = Real.pi / 2)
    (hb : ang pb b c = Real.pi / 2) (hc : ang pc c a = Real.pi / 2) :
    a ≠ pa ∧ b ≠ pb ∧ c ≠ pc ∧ SameSide L d (lineThrough L a b) pa pb ∧
      ang pa a b = Real.pi / 2 ∧ ang a b pb = Real.pi / 2 ∧
      SameSide L d (lineThrough L b c) pb pc ∧ ang b c pc = Real.pi / 2 := by
  have hG := hN.1; have hL := hN.1.1.1.isIncidenceGeometry; have hd := hN.1.1.1.isDistanceFunction
  have hapa : a ≠ pa := fun h ↦ (sameSide_iff.mp hss_ab).1 (h ▸ mltL L a c)
  have hbpb : b ≠ pb := fun h ↦ (sameSide_iff.mp hss_ab).2.1 (h ▸ mem_lt_mid hL habc)
  have hcpc : c ≠ pc := fun h ↦ (sameSide_iff.mp hss_bc).2.1 (h ▸ mltR L a c)
  exact ⟨hapa, hbpb, hcpc, (lteq hL habc).1.symm ▸ hss_ab, (ang_btw_r hG habc hapa).trans ha,
    by linarith [ang_supp hG habc (sameSide_iff.mp hss_ab).2.1], (lteq hL habc).2.symm ▸ hss_bc,
    by rw [hG.ang_comm b c pc, ang_btw_r hG (habc.symm hd) hcpc, hc]⟩

/-- **Tiled-Rectangle Intercept Decrease Equivalence**: for a transversal meeting three same-side
perpendiculars erected at `a * b * c` at points `pa * pb * pc`, `d c pc < d b pb ↔ d b pb < d a pa`.
-/
theorem IsEuclideanNeutralGeometry.tiled_rectangle_intercept_lt_iff
    (hE : IsEuclideanNeutralGeometry L d ang) {a b c pa pb pc : P}
    (habc : MetricBetween L d a b c) (hss_ab : SameSide L d (lineThrough L a c) pa pb)
    (hss_bc : SameSide L d (lineThrough L a c) pb pc) (ha : ang pa a c = Real.pi / 2)
    (hb : ang pb b c = Real.pi / 2) (hc : ang pc c a = Real.pi / 2)
    (hp_btw : MetricBetween L d pa pb pc) : d c pc < d b pb ↔ d b pb < d a pa := by
  have hN := hE.isNeutralGeometry; have hG := hN.1; have hL := hN.1.1.1.isIncidenceGeometry
  obtain ⟨_, hbpb, _, hs_ab, hpa_ab, hab_pb, hs_bc, hbc_pc⟩ :=
    tiled_setup hN habc hss_ab hss_bc ha hb hc
  obtain ⟨hab, hbc, _, _, _⟩ := metricBetween_iff.mp habc
  rw [birectangular_dist_lt_iff hN hbc hs_bc hb hbc_pc,
    birectangular_dist_lt_iff hN hab hs_ab hpa_ab hab_pb]
  obtain ⟨hpar, _, _, _, hnc1, hnc2, _, _⟩ := birectangular_facts hN hab hs_ab hpa_ab hab_pb
  obtain ⟨_, _, _, _, hnc3, hnc4, _, _⟩ := birectangular_facts hN hbc hs_bc hb hbc_pc
  have hs1 := birectangular_summit_sum hN hab hs_ab hpa_ab hab_pb
  have hs2 := birectangular_summit_sum hN hbc hs_bc hb hbc_pc
  rw [hE.triangleAngleSum_eq_pi hnc1, hE.triangleAngleSum_eq_pi hnc2] at hs1
  rw [hE.triangleAngleSum_eq_pi hnc3, hE.triangleAngleSum_eq_pi hnc4] at hs2
  have hsupp := ang_supp hG hp_btw (fun h ↦ notMem_par hpar (mltR L a pa)
    ((lt_sub hL (ltm hL (metricBetween_iff.mp hp_btw).2.2.1) h (mem_lt_mid hL hp_btw) hbpb).symm ▸
      mltL L pa pc))
  rw [hG.ang_comm b pb pa, hG.ang_comm b pb pc] at *; constructor <;> intro h <;> linarith

/-- **Tiled-Rectangle Constant Vertical Intercept Drop**: with equal base steps `d a b = d b c`
along `lineThrough L a c` and a transversal meeting same-side perpendiculars at `pa * pb * pc`, the
vertical drops are equal: `d a pa - d b pb = d b pb - d c pc` and `d pa pb = d pb pc`. -/
theorem IsEuclideanNeutralGeometry.tiled_rectangle_intercept_drop_const
    (hE : IsEuclideanNeutralGeometry L d ang) {a b c pa pb pc : P}
    (habc : MetricBetween L d a b c) (hmid : d a b = d b c)
    (hss_ab : SameSide L d (lineThrough L a c) pa pb)
    (hss_bc : SameSide L d (lineThrough L a c) pb pc) (ha : ang pa a c = Real.pi / 2)
    (hb : ang pb b c = Real.pi / 2) (hc : ang pc c a = Real.pi / 2)
    (hp_btw : MetricBetween L d pa pb pc) :
    d a pa - d b pb = d b pb - d c pc ∧ d pa pb = d pb pc := by
  have hN := hE.isNeutralGeometry; have hG := hN.1; have hP := hN.1.1
  have hL := hN.1.1.1.isIncidenceGeometry; have hd := hN.1.1.1.isDistanceFunction
  have hlt_case : ∀ {x y z px py pz : P}, MetricBetween L d x y z → d x y = d y z →
      SameSide L d (lineThrough L x z) px py → SameSide L d (lineThrough L x z) py pz →
      ang px x z = Real.pi / 2 → ang py y z = Real.pi / 2 → ang pz z x = Real.pi / 2 →
      MetricBetween L d px py pz → d y py < d x px →
      d x px - d y py = d y py - d z pz ∧ d px py = d py pz :=
    fun {x y z px py pz} hxyz hmid' hs1 hs2 hx hy hz hp' hlt1 ↦ by
    have hlt2 := (hE.tiled_rectangle_intercept_lt_iff hxyz hs1 hs2 hx hy hz hp').mpr hlt1
    obtain ⟨hxy, hyz, _, _, _⟩ := metricBetween_iff.mp hxyz
    obtain ⟨hxpx, hypy, _, hs_xy, hpx_xy, hxy_py, hs_yz, hyz_pz⟩ :=
      tiled_setup hN hxyz hs1 hs2 hx hy hz
    obtain ⟨rx, hbtw_x, hxrx, hS1⟩ := saccheri_cut hN hxy hs_xy hpx_xy hxy_py hlt1
    obtain ⟨ry, hbtw_y, hyry, hS2⟩ := saccheri_cut hN hyz hs_yz hy hyz_pz hlt2
    have hsum1 := hE.summit_ang_eq_pi_div_two_of_isSaccheriQuad hS1
    have hsum2 := hE.summit_ang_eq_pi_div_two_of_isSaccheriQuad hS2
    have hrxpy_eq : d rx py = d ry pz := by
      rw [hd.comm rx py, hd.comm ry pz,
        ← (hN.opposite_sides_eq_of_isRectangle (rect_of_saccheri hE hS1)).1,
        ← (hN.opposite_sides_eq_of_isRectangle (rect_of_saccheri hE hS2)).1, hmid']
    obtain ⟨hpar1, _, hss_ypy, _, _, _, _, ha_int1⟩ :=
      birectangular_facts hN hxy hs_xy hpx_xy hxy_py
    have hpy_not := notMem_par (areDisjointParallel_symm hpar1) (mltR L y py)
    have hpz_not := notMem_par
      (areDisjointParallel_symm (birectangular_facts hN hyz hs_yz hy hyz_pz).1) (mltR L z pz)
    have hr1 : ang px rx py = Real.pi / 2 := by
      have := ang_supp hG hbtw_x hpy_not; rw [hG.ang_comm py rx px] at this; linarith [hsum1.1]
    have hr2 : ang py ry pz = Real.pi / 2 := by
      have := ang_supp hG hbtw_y hpz_not; rw [hG.ang_comm pz ry py] at this; linarith [hsum2.1]
    have hnc1 : ¬ AreCollinear L rx px py := fun h ↦ hpy_not ((lteq hL hbtw_x).2 ▸
      (areCollinear_iff_mem_lineThrough hL (metricBetween_iff.mp hbtw_x).2.1 py).mp h)
    have hnc2 : ¬ AreCollinear L ry py pz := fun h ↦ hpz_not ((lteq hL hbtw_y).2 ▸
      (areCollinear_iff_mem_lineThrough hL (metricBetween_iff.mp hbtw_y).2.1 pz).mp h)
    have hnc_py : ¬ AreCollinear L py x px := fun h ↦
      hpy_not ((areCollinear_iff_mem_lineThrough hL hxpx py).mp h.rot)
    have hadd1 := ang_add_int hG hnc_py (hP.mem_angleInterior_of_metricBetween hnc_py hbtw_x)
    have hadd2 := ang_add_int hG (fun h ↦ (sameSide_iff.mp hss_ypy).2.1
      ((areCollinear_iff_mem_lineThrough hL hypy px).mp h.perm₁₂)) ha_int1
    have hbf_s1 := birectangular_facts hN hxy (isSaccheriQuad_iff.mp hS1).2.1
      (isSaccheriQuad_iff.mp hS1).2.2.1 hxy_py
    have hadd3 := ang_add_int hG (fun h ↦ (sameSide_iff.mp hbf_s1.2.2.1).2.1
      ((areCollinear_iff_mem_lineThrough hL hypy rx).mp h.perm₁₂)) hbf_s1.2.2.2.2.2.2.2
    have hsupp_py := ang_supp hG hp' (fun h ↦ notMem_par hpar1 (mltR L x px)
      ((lt_sub hL (ltm hL (metricBetween_iff.mp hp').2.2.1) h (mem_lt_mid hL hp') hypy).symm ▸
        mltL L px pz))
    have hsum_t2 := hE.triangleAngleSum_eq_pi hnc2; simp only [triangleAngleSum_apply] at hsum_t2
    have hang_eq : ang rx py px = ang ry pz py := by
      rw [hG.ang_comm y py px] at hadd2; rw [hG.ang_comm y py rx] at hadd3
      rw [hG.ang_comm px py y, hG.ang_comm y py pz] at hsupp_py
      linarith [hsum1.2, hr2, ang_btw_l hG (hbtw_y.symm hd) (metricBetween_iff.mp hp').2.1,
        hG.ang_comm x py rx, hG.ang_comm rx py px, hG.ang_comm x py px, hG.ang_comm y py x,
        hG.ang_comm y py rx, hG.ang_comm py ry pz, hG.ang_comm ry py pz, hG.ang_comm y py pz,
        hG.ang_comm y py px]
    obtain ⟨_, _, _, hd_py_px, hd_rx_px, _, _, _⟩ := areCongruentTriangles_iff.mp
      (hN.areCongruentTriangles_of_asa (fun h ↦ hnc1 h.perm₂₃) (fun h ↦ hnc2 h.perm₂₃)
        (by rw [hr1, hr2]) hrxpy_eq hang_eq)
    exact ⟨by linarith [(metricBetween_iff.mp hbtw_x).2.2.2.2,
      (metricBetween_iff.mp hbtw_y).2.2.2.2], by rw [hd.comm px py, hd.comm py pz, hd_py_px]⟩
  rcases lt_trichotomy (d b pb) (d a pa) with hlt | heq | hgt
  · exact hlt_case habc hmid hss_ab hss_bc ha hb hc hp_btw hlt
  · obtain ⟨_, hbpb, _, hs_ab, hpa_ab, hab_pb, hs_bc, hbc_pc⟩ :=
      tiled_setup hN habc hss_ab hss_bc ha hb hc
    obtain ⟨hab, hbc, _, _, _⟩ := metricBetween_iff.mp habc
    have hS1 : IsSaccheriQuad L d ang a b pb pa :=
      isSaccheriQuad_iff.mpr ⟨hab, hs_ab, hpa_ab, (hG.ang_comm pb b a).trans hab_pb, heq.symm⟩
    have hsupp := ang_supp hG hp_btw (fun h ↦ notMem_par
      (birectangular_facts hN hab hs_ab hpa_ab hab_pb).1 (mltR L a pa)
      ((lt_sub hL (ltm hL (metricBetween_iff.mp hp_btw).2.2.1) h (mem_lt_mid hL hp_btw) hbpb).symm ▸
        mltL L pa pc))
    obtain ⟨h1, h2⟩ := hN.opposite_sides_eq_of_isRectangle (hE.isRectangle_of_isLambertQuad
      (isLambertQuad_iff.mpr ⟨hbpb.symm, hbc, lineThrough_comm L b pb ▸
          (birectangular_facts hN hbc hs_bc hb hbc_pc).2.1.symm hd,
        hs_bc.symm hd, by rw [hG.ang_comm pa pb b, hG.ang_comm b pb pc] at hsupp
                          linarith [(hE.summit_ang_eq_pi_div_two_of_isSaccheriQuad hS1).2],
        hb, hbc_pc⟩))
    obtain ⟨h3, _⟩ := hN.opposite_sides_eq_of_isRectangle (rect_of_saccheri hE hS1)
    rw [hd.comm pb b] at h1; rw [hd.comm pb pc, hd.comm pa pb] at *
    exact ⟨by linarith, by linarith [hd.comm pb pa]⟩
  · obtain ⟨_, _, _, _, _, hab_pb, _, _⟩ := tiled_setup hN habc hss_ab hss_bc ha hb hc
    have hss_cb : SameSide L d (lineThrough L c a) pc pb := lineThrough_comm L a c ▸ hss_bc.symm hd
    have hss_ba : SameSide L d (lineThrough L c a) pb pa := lineThrough_comm L a c ▸ hss_ab.symm hd
    have hlt2 := (hE.tiled_rectangle_intercept_lt_iff (habc.symm hd) hss_cb hss_ba hc
      ((hG.ang_comm pb b a).trans hab_pb) ha (hp_btw.symm hd)).mp hgt
    obtain ⟨hdrop, hstep⟩ := hlt_case (habc.symm hd)
      (by rw [hd.comm c b, hd.comm b a]; exact hmid.symm)
      hss_cb hss_ba hc ((hG.ang_comm pb b a).trans hab_pb) ha (hp_btw.symm hd) hlt2
    exact ⟨by linarith, by rw [hd.comm pc pb, hd.comm pb pa] at hstep; exact hstep.symm⟩

/-- **Euclidean Acute-Interior Transversal Intersection**: in a Euclidean neutral geometry, a ray
from `d_pt` entering the `a`-side of `lineThrough L d_pt c` of a rectangle `(a, b, c, d_pt)`
intersects the opposite side line `lineThrough L a b`. -/
theorem IsEuclideanNeutralGeometry.exists_inter_opposite_side_of_acute_transversal
    (hE : IsEuclideanNeutralGeometry L d ang) {a b c d_pt q : P}
    (hR : IsRectangle L d ang a b c d_pt) (hss_dc : SameSide L d (lineThrough L d_pt c) a q) :
    ∃ z : P, z ∈ lineThrough L a b ∧ z ∈ metricRay L d d_pt q \ {d_pt} := by
  have hN := hE.isNeutralGeometry; have hP := hN.1.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  obtain ⟨hab, _, hss_ab, hss_bc, _, _, _⟩ := isLambertQuad_iff.mp hR.isLambertQuad
  obtain ⟨_, hpar⟩ := hN.areDisjointParallel_sides_of_isLambertQuad hR.isLambertQuad
  have hl_ab := ltm hL hab; have hd_not := (sameSide_iff.mp hss_ab).1
  have hdc : d_pt ≠ c := fun h ↦ (sameSide_iff.mp hss_bc).1 (h ▸ mltR L b c)
  have hdq : d_pt ≠ q := fun h ↦ (sameSide_iff.mp hss_dc).2.1 (h ▸ mltL L d_pt c)
  obtain ⟨z, hz_ab, hz_dq⟩ := Set.not_disjoint_iff.mp (fun hdisj ↦ (sameSide_iff.mp hss_dc).2.1
    (lineThrough_comm L c d_pt ▸ ((hE.existsUnique_areDisjointParallel_mem hl_ab hd_not).unique
      ⟨mltL L d_pt q, areDisjointParallel_iff.mpr ⟨hl_ab, ltm hL hdq,
        fun heq ↦ hd_not (heq ▸ mltL L d_pt q), hdisj⟩⟩ ⟨mltR L c d_pt, hpar⟩) ▸ mltR L d_pt q))
  have hz_not : z ∉ lineThrough L d_pt c :=
    fun h ↦ notMem_par hpar hz_ab (lineThrough_comm L d_pt c ▸ h)
  rcases mem_ray_or_btw hM (ltm hL hdq) (mltL L d_pt q) (mltR L d_pt q)
      hz_dq hdq (fun h ↦ hd_not (h ▸ hz_ab)) with hray | hbtw
  · exact ⟨z, hz_ab, hray⟩
  · exact False.elim ((hP.oppositeSide_iff_not_sameSide (ltm hL hdc) hz_not
      (sameSide_iff.mp hss_dc).2.1).mp
      (hP.oppositeSide_of_metricBetween (ltm hL hdc) (mltL L d_pt c) hz_not hbtw)
      ((hP.sameSide_trans (ltm hL hdc) (hss_dc.symm hd) (lineThrough_comm L c d_pt ▸
        sside hM (areDisjointParallel_symm hpar) (mltL L a b) hz_ab)).symm hd))

/-- **Euclidean Obtuse-Exterior Transversal Intersection**: in a Euclidean neutral geometry, a ray
from `d_pt` on the `c`-side of `lineThrough L a d_pt` forming an obtuse angle with an exterior
extension `a * d_pt * e` of a rectangle `(a, b, c, d_pt)` intersects `lineThrough L a b`. -/
theorem IsEuclideanNeutralGeometry.exists_inter_opposite_side_of_obtuse_transversal
    (hE : IsEuclideanNeutralGeometry L d ang) {a b c d_pt e q : P}
    (hR : IsRectangle L d ang a b c d_pt) (he : MetricBetween L d a d_pt e)
    (hss_ad : SameSide L d (lineThrough L a d_pt) c q) (hobt : Real.pi / 2 < ang e d_pt q) :
    ∃ z : P, z ∈ lineThrough L a b ∧ z ∈ metricRay L d d_pt q \ {d_pt} := by
  have hN := hE.isNeutralGeometry; have hG := hN.1; have hP := hN.1.1
  have hL := hN.1.1.1.isIncidenceGeometry; have hd := hN.1.1.1.isDistanceFunction
  obtain ⟨hLmb, hd_rt⟩ := isRectangle_iff.mp hR
  obtain ⟨_, _, _, hss_bc, _, _, _⟩ := isLambertQuad_iff.mp hLmb
  have had := (metricBetween_iff.mp he).1; have hq_not := (sameSide_iff.mp hss_ad).2.1
  have hsupp := ang_supp hG he ((lteq hL he).1 ▸ hq_not)
  have hac_a : ang a d_pt q < Real.pi / 2 := by rw [hG.ang_comm q d_pt e] at hsupp; linarith
  have hq_not_dc : q ∉ lineThrough L d_pt c := fun hq_dc ↦ by
    have hdc : d_pt ≠ c := fun h ↦ (sameSide_iff.mp hss_bc).1 (h ▸ mltR L b c)
    rcases mem_ray_or_btw hN.1.1.1 (ltm hL hdc) (mltL L d_pt c) (mltR L d_pt c) hq_dc hdc
        (fun h ↦ hq_not (h ▸ mltR L a d_pt)) with hray | hbtw
    · have := hG.ang_eq_of_mem_metricRay had.symm hdc (right_mem_metricRay_sdiff had.symm) hray
      rw [hG.ang_comm a d_pt c, hd_rt] at this; linarith
    · exact (hP.oppositeSide_iff_not_sameSide (ltm hL had) hq_not (sameSide_iff.mp hss_ad).1).mp
        (hP.oppositeSide_of_metricBetween (ltm hL had) (mltR L a d_pt) hq_not hbtw) (hss_ad.symm hd)
  exact hE.exists_inter_opposite_side_of_acute_transversal hR
    ((mem_angleInterior_iff.mp ((hG.mem_angleInterior_iff_ang_lt
      (hN.not_areCollinear_diags_of_isLambertQuad hLmb).2
      (lineThrough_comm L a d_pt ▸ hss_ad.symm hd) hq_not_dc).mpr
      (by rw [hG.ang_comm a d_pt c, hd_rt]; exact hac_a))).2.symm hd)

end RightAngleHypothesis

section AcuteAngleHypothesis
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}

/-- **Opposite-Side Dominance for Hyperbolic Lambert Quadrilaterals**: in any hyperbolic neutral
geometry, each side adjacent to the acute fourth angle of a Lambert quadrilateral is strictly
longer than its opposite side: `d a b < d c d_pt` and `d b c < d a d_pt`. -/
theorem IsHyperbolicNeutralGeometry.dist_lt_of_isLambertQuad
    (hH : IsHyperbolicNeutralGeometry L d ang) {a b c d_pt : P}
    (hLmb : IsLambertQuad L d ang a b c d_pt) : d a b < d c d_pt ∧ d b c < d a d_pt := by
  have hN := hH.isNeutralGeometry; have hG := hN.1; have hd := hN.1.1.1.isDistanceFunction
  obtain ⟨hab, hbc, hss_ab, hss_bc, ha, hb, hc⟩ := isLambertQuad_iff.mp hLmb
  have hac := hH.ang_lt_pi_div_two_of_isLambertQuad hLmb
  have h2 := (birectangular_dist_lt_iff hN hab hss_ab ha hb).mpr
    (by rw [hG.ang_comm a d_pt c, hc]; exact hac)
  have h1 := (birectangular_dist_lt_iff hN hbc.symm (lineThrough_comm L b c ▸ hss_bc)
    ((hG.ang_comm d_pt c b).trans hc) ((hG.ang_comm c b a).trans hb)).mpr
    (by rw [hG.ang_comm c d_pt a, hG.ang_comm b a d_pt, ha, hG.ang_comm a d_pt c]; exact hac)
  exact ⟨hd.comm b a ▸ h1, h2⟩

/-- **Order Preservation of Perpendicular Feet**: in any neutral geometry, if `(a, b, c₁, d₁)` and
`(a, b, c₂, d₂)` are Lambert quadrilaterals sharing base `a b` with `MetricBetween L d a d₁ d₂`,
then `MetricBetween L d b c₁ c₂`. -/
theorem IsNeutralGeometry.dropped_perp_foot_metricBetween (hN : IsNeutralGeometry L d ang)
    {a b c₁ d₁ c₂ d₂ : P} (hL₁ : IsLambertQuad L d ang a b c₁ d₁)
    (hL₂ : IsLambertQuad L d ang a b c₂ d₂) (hd_btw : MetricBetween L d a d₁ d₂) :
    MetricBetween L d b c₁ c₂ := by
  have hG := hN.1; have hP := hN.1.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  obtain ⟨hab, hbc₁, hss_ab₁, hss_bc₁, ha₁, hb₁, hc₁⟩ := isLambertQuad_iff.mp hL₁
  obtain ⟨_, hbc₂, hss_ab₂, hss_bc₂, _, hb₂, hc₂⟩ := isLambertQuad_iff.mp hL₂
  have hl_ab := ltm hL hab
  have hl_bc_eq : lineThrough L b c₂ = lineThrough L b c₁ := by
    rw [lineThrough_comm L b c₂, lineThrough_comm L b c₁]
    exact perp_eq_mem hG hl_ab (mltR L a b) (mltR L c₂ b) (mltR L c₁ b)
      (perp_of_ang_r hG hab (sameSide_iff.mp hss_ab₂).2.1 hb₂)
      (perp_of_ang_r hG hab (sameSide_iff.mp hss_ab₁).2.1 hb₁)
  have hc₂_ray : c₂ ∈ metricRay L d b c₁ \ {b} := by
    rcases mem_ray_or_btw hM (ltm hL hbc₁) (mltL L b c₁) (mltR L b c₁)
        (hl_bc_eq ▸ mltR L b c₂) hbc₁ hbc₂ with hray | hbtw
    · exact hray
    · exact False.elim ((hP.oppositeSide_iff_not_sameSide hl_ab (sameSide_iff.mp hss_ab₂).2.1
        (sameSide_iff.mp hss_ab₁).2.1).mp
        (hP.oppositeSide_of_metricBetween hl_ab (mltR L a b) (sameSide_iff.mp hss_ab₂).2.1 hbtw)
        ((hP.sameSide_trans hl_ab (hP.sameSide_trans hl_ab (hss_ab₁.symm hd)
          (hP.sameSide_of_mem_metricRay hl_ab (mltL L a b) (sameSide_iff.mp hss_ab₁).1
            ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inr hd_btw))),
              (metricBetween_iff.mp hd_btw).2.2.1.symm⟩)) hss_ab₂).symm hd))
  have hperp_c₁d₁ := perp_of_ang_r hG hbc₁ (sameSide_iff.mp hss_bc₁).1 hc₁
  have hperp_c₂d₂ : ArePerpendicular L ang (lineThrough L d₂ c₂) (lineThrough L b c₁) :=
    hl_bc_eq ▸ perp_of_ang_r hG hbc₂ (sameSide_iff.mp hss_bc₂).1 hc₂
  have hc₁c₂_ne : c₁ ≠ c₂ := fun h ↦ by
    subst h
    have hcd_eq := perp_eq_mem hG (ltm hL hbc₁) (mltR L b c₁) (mltR L d₁ c₁) (mltR L d₂ c₁)
      hperp_c₁d₁ hperp_c₂d₂
    have h1 := lt_sub hL (ltm hL (fun heq : d₁ = c₁ ↦ (sameSide_iff.mp hss_bc₁).1
      (heq ▸ mltR L b c₁))) (mltL L d₁ c₁) (hcd_eq.symm ▸ mltL L d₂ c₁)
      (metricBetween_iff.mp hd_btw).2.1
    exact (sameSide_iff.mp (birectangular_facts hN hab hss_ab₁ ha₁ hb₁).2.1).2.1
      ((((lteq hL hd_btw).1.trans (lteq hL hd_btw).2.symm).trans h1) ▸ mltR L d₁ c₁)
  by_contra hnot
  have hlt : d b c₂ < d b c₁ := by
    rcases lt_trichotomy (d b c₁) (d b c₂) with hlt | heq | hgt
    · exact False.elim (hnot (hM.metricBetween_of_mem_metricRay_of_dist_lt hbc₂
        (hM.metricRay_eq_of_mem hbc₁ hc₂_ray ▸ right_mem_metricRay L d b c₁)
        (hd.pos_of_ne hbc₁) hlt))
    · exact False.elim (hc₁c₂_ne.symm ((hM.existsUnique_mem_metricRay_dist_eq hbc₁
        (hd.nonneg b c₁)).unique ⟨hc₂_ray.1, heq.symm⟩ ⟨right_mem_metricRay L d b c₁, rfl⟩))
    · exact hgt
  have hc_btw := hM.metricBetween_of_mem_metricRay_of_dist_lt hbc₁ hc₂_ray.1 (hd.pos_of_ne hbc₂) hlt
  have hpar_cd := par_perp_l hN hperp_c₁d₁ hperp_c₂d₂ (mltR L d₁ c₁) (mltR L b c₁)
    (mltR L d₂ c₂) (hl_bc_eq ▸ mltR L b c₂) hc₁c₂_ne
  have hl_d₂c₂ := hperp_c₂d₂.mem_left
  have hb_not : b ∉ lineThrough L d₂ c₂ := fun hb_in ↦
    hperp_c₂d₂.ne (eq_lineThrough_of_mem hL hbc₂ hl_d₂c₂ hb_in (mltR L d₂ c₂) ▸ hl_bc_eq)
  have hss_c₁d₁ := sside hM (areDisjointParallel_symm hpar_cd) (mltR L d₁ c₁) (mltL L d₁ c₁)
  have hss_ab_c₂d₂ : SameSide L d (lineThrough L d₂ c₂) a b := lineThrough_comm L c₂ d₂ ▸
    sside hM (areDisjointParallel_symm (hN.areDisjointParallel_sides_of_isLambertQuad hL₂).2)
      (mltL L a b) (mltR L a b)
  exact (hP.oppositeSide_iff_not_sameSide hl_d₂c₂ hb_not (sameSide_iff.mp hss_c₁d₁).1).mp
    (hP.oppositeSide_of_metricBetween hl_d₂c₂ (mltR L d₂ c₂) hb_not hc_btw)
    (hP.sameSide_trans hl_d₂c₂ (hP.sameSide_trans hl_d₂c₂ (hss_ab_c₂d₂.symm hd)
      ((hP.sameSide_of_metricBetween_mem_line hl_d₂c₂ (mltL L d₂ c₂)
        (sameSide_iff.mp hss_ab_c₂d₂).1 (hd_btw.symm hd)).symm hd)) (hss_c₁d₁.symm hd))

private lemma dropped_perp_mono_aux (hH : IsHyperbolicNeutralGeometry L d ang)
    {a b c₁ d₁ c₂ d₂ : P} (hL₁ : IsLambertQuad L d ang a b c₁ d₁)
    (hL₂ : IsLambertQuad L d ang a b c₂ d₂) (hd_btw : MetricBetween L d a d₁ d₂) :
    d c₁ d₁ < d c₂ d₂ ∧ ang c₂ d₂ a < ang c₁ d₁ a := by
  have hN := hH.isNeutralGeometry; have hG := hN.1; have hP := hN.1.1
  have hL := hN.1.1.1.isIncidenceGeometry; have hd := hN.1.1.1.isDistanceFunction
  obtain ⟨_, hbc₁, _, hss_bc₁, _, _, hc₁⟩ := isLambertQuad_iff.mp hL₁
  obtain ⟨_, _, _, hss_bc₂, _, _, hc₂⟩ := isLambertQuad_iff.mp hL₂
  have hc_btw := hN.dropped_perp_foot_metricBetween hL₁ hL₂ hd_btw
  obtain ⟨_, hc₁c₂, _, _, _⟩ := metricBetween_iff.mp hc_btw
  have hl_bc_eq := (lteq hL hc_btw).1.symm
  have hss_c₁c₂ : SameSide L d (lineThrough L c₁ c₂) d₁ d₂ :=
    ((lteq hL hc_btw).2.trans hl_bc_eq).symm ▸
      hP.sameSide_trans (ltm hL hbc₁) hss_bc₁ ((hl_bc_eq ▸ hss_bc₂).symm hd)
  have hr_c₁ : ang d₁ c₁ c₂ = Real.pi / 2 := by
    have := ang_supp hG hc_btw ((lteq hL hc_btw).1 ▸ (sameSide_iff.mp hss_bc₁).1)
    rw [hc₁] at this; linarith
  have hc₂d₂ : c₂ ≠ d₂ := fun h ↦ (sameSide_iff.mp hss_bc₂).1 (h.symm ▸ mltR L b c₂)
  have hr_c₂ := (ang_btw_l hG (hc_btw.symm hd) hc₂d₂).trans hc₂
  have hsupp_d₁ := ang_supp hG hd_btw (fun h ↦ notMem_par
    (hN.areDisjointParallel_sides_of_isLambertQuad hL₁).1 ((lteq hL hd_btw).1 ▸ h) (mltR L b c₁))
  have hd₂_ang := ang_btw_r hG (hd_btw.symm hd) hc₂d₂.symm
  have hac₁ := hH.ang_lt_pi_div_two_of_isLambertQuad hL₁
  have hac₂ := hH.ang_lt_pi_div_two_of_isLambertQuad hL₂
  obtain ⟨_, _, _, _, hnc₁, hnc₂, _, _⟩ := birectangular_facts hN hc₁c₂ hss_c₁c₂ hr_c₁ hr_c₂
  exact ⟨(birectangular_dist_lt_iff hN hc₁c₂.symm (lineThrough_comm L c₁ c₂ ▸ hss_c₁c₂.symm hd)
      ((hG.ang_comm d₂ c₂ c₁).trans hr_c₂) ((hG.ang_comm c₂ c₁ d₁).trans hr_c₁)).mpr (by
      rw [hG.ang_comm c₂ d₂ d₁, hd₂_ang, hG.ang_comm a d₁ c₁, hG.ang_comm c₁ d₁ d₂] at *
      linarith [hG.ang_comm d₁ c₁ c₂, hG.ang_comm c₁ d₁ a]),
    by linarith [birectangular_summit_sum hN hc₁c₂ hss_c₁c₂ hr_c₁ hr_c₂,
      hH.triangleAngleSum_lt_pi hnc₁, hH.triangleAngleSum_lt_pi hnc₂,
      hG.ang_comm c₁ d₁ a, hG.ang_comm c₁ d₁ d₂, hG.ang_comm c₂ d₂ d₁, hG.ang_comm c₂ d₂ a]⟩

/-- **Strict Monotonicity of Dropped Perpendiculars**: in a hyperbolic neutral geometry, moving
outward along `a d₁ d₂` strictly increases the dropped perpendicular length `d c₁ d₁ < d c₂ d₂`. -/
theorem IsHyperbolicNeutralGeometry.dropped_perp_strictMono
    (hH : IsHyperbolicNeutralGeometry L d ang) {a b c₁ d₁ c₂ d₂ : P}
    (hL₁ : IsLambertQuad L d ang a b c₁ d₁) (hL₂ : IsLambertQuad L d ang a b c₂ d₂)
    (hd_btw : MetricBetween L d a d₁ d₂) : d c₁ d₁ < d c₂ d₂ :=
  (dropped_perp_mono_aux hH hL₁ hL₂ hd_btw).1

/-- **Strict Decrease of Acute Fourth Angles**: in a hyperbolic neutral geometry, moving outward
along `a d₁ d₂` strictly decreases the acute fourth angle: `ang c₂ d₂ a < ang c₁ d₁ a`. -/
theorem IsHyperbolicNeutralGeometry.dropped_fourth_ang_strictAnti
    (hH : IsHyperbolicNeutralGeometry L d ang) {a b c₁ d₁ c₂ d₂ : P}
    (hL₁ : IsLambertQuad L d ang a b c₁ d₁) (hL₂ : IsLambertQuad L d ang a b c₂ d₂)
    (hd_btw : MetricBetween L d a d₁ d₂) : ang c₂ d₂ a < ang c₁ d₁ a :=
  (dropped_perp_mono_aux hH hL₁ hL₂ hd_btw).2

private lemma lambert_of_common_perp (hN : IsNeutralGeometry L d ang)
    {l₁ l₂ m : Set P} {a b x : P} (hp₁ : ArePerpendicular L ang m l₁)
    (hp₂ : ArePerpendicular L ang m l₂) (hal₁ : a ∈ l₁) (ham : a ∈ m) (hbl₂ : b ∈ l₂)
    (hbm : b ∈ m) (hab : a ≠ b) (hxl₁ : x ∈ l₁) (hxa : x ≠ a) :
    IsLambertQuad L d ang a b (hN.perpFoot hp₂.mem_right x) x := by
  have hG := hN.1; have hM := hN.1.1.1; have hL := hM.isIncidenceGeometry
  have hpar := par_common_perp hN hp₁ hp₂ hal₁ ham hbl₂ hbm hab; have hx_not := notMem_par hpar hxl₁
  set f := hN.perpFoot hp₂.mem_right x with hf_def
  have hfl₂ := hN.perpFoot_mem hp₂.mem_right x; have hxf : x ≠ f := fun h ↦ hx_not (h ▸ hfl₂)
  have hperp_xf : ArePerpendicular L ang (lineThrough L x f) l₂ :=
    hf_def ▸ hN.arePerpendicular_lineThrough_perpFoot hp₂.mem_right hx_not
  have hbf : b ≠ f := fun h ↦ hp₁.ne ((lt_sub hL hp₁.mem_left
    (perp_eq_mem hG hp₂.mem_right hbl₂ (h ▸ mltR L x f) hbm hperp_xf hp₂ ▸ mltL L x f)
    ham hxa).symm.trans (lt_sub hL hp₁.mem_right hxl₁ hal₁ hxa))
  exact isLambertQuad_iff.mpr ⟨hab, hbf,
    (lt_sub hL hp₁.mem_left ham hbm hab).symm ▸ sside hM
      (par_perp_l hN hp₂ hperp_xf hbm hbl₂ (mltR L x f) hfl₂ hbf) (mltL L x f) (mltR L x f),
    (lt_sub hL hp₂.mem_right hbl₂ hfl₂ hbf).symm ▸
      sside hM (areDisjointParallel_symm hpar) hxl₁ hal₁,
    (hG.ang_comm x a b).trans (perp_ang hG hp₁ ⟨ham, hal₁⟩ ⟨hbm, hab.symm⟩ ⟨hxl₁, hxa⟩),
    perp_ang hG hp₂ ⟨hbm, hbl₂⟩ ⟨ham, hab⟩ ⟨hfl₂, hbf.symm⟩,
    (hG.ang_comm b f x).trans (perp_ang hG hperp_xf ⟨mltR L x f, hfl₂⟩ ⟨mltL L x f, hxf⟩
      ⟨hbl₂, hbf⟩)⟩

/-- **Equal-Step Increment Growth**: in a hyperbolic neutral geometry, for equal steps
`d d₀ d₁ = d d₁ d₂` outward along `l₁` from a common perpendicular `m` with `l₂`, the dropped
perpendicular increments strictly increase. -/
theorem IsHyperbolicNeutralGeometry.dropped_perp_sub_lt_sub_of_eq_step
    (hH : IsHyperbolicNeutralGeometry L d ang) {l₁ l₂ m : Set P} {a b d₀ d₁ d₂ : P}
    (hp₁ : ArePerpendicular L ang m l₁) (hp₂ : ArePerpendicular L ang m l₂)
    (hal₁ : a ∈ l₁) (ham : a ∈ m) (hbl₂ : b ∈ l₂) (hbm : b ∈ m) (hab : a ≠ b)
    (hd₀ : d₀ ∈ l₁) (hd₁ : d₁ ∈ l₁) (hd₂ : d₂ ∈ l₁)
    (hord : d₀ = a ∨ MetricBetween L d a d₀ d₁) (hbtw : MetricBetween L d d₀ d₁ d₂)
    (hstep : d d₀ d₁ = d d₁ d₂) :
    let hl₂ := hp₂.mem_right
    let hN := hH.isNeutralGeometry
    d d₁ (hN.perpFoot hl₂ d₁) - d d₀ (hN.perpFoot hl₂ d₀) <
      d d₂ (hN.perpFoot hl₂ d₂) - d d₁ (hN.perpFoot hl₂ d₁) := by
  have hN := hH.isNeutralGeometry; have hG := hN.1; have hP := hN.1.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  have hl₂ := hp₂.mem_right; have hpar := par_common_perp hN hp₁ hp₂ hal₁ ham hbl₂ hbm hab
  have had₁ : a ≠ d₁ := hord.elim (fun h ↦ h ▸ (metricBetween_iff.mp hbtw).1)
    (fun h ↦ (metricBetween_iff.mp h).2.2.1)
  have had₁₂ : MetricBetween L d a d₁ d₂ := hord.elim (fun h ↦ h ▸ hbtw) (fun h ↦
    btw_of_ray_btw hM ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inr (h.symm hd)))), had₁⟩ hbtw)
  set c₀ := hN.perpFoot hl₂ d₀ with hc₀_def; set c₁ := hN.perpFoot hl₂ d₁ with hc₁_def
  set c₂ := hN.perpFoot hl₂ d₂ with hc₂_def
  have hlam₁ := lambert_of_common_perp hN hp₁ hp₂ hal₁ ham hbl₂ hbm hab hd₁ had₁.symm
  have hlam₂ := lambert_of_common_perp hN hp₁ hp₂ hal₁ ham hbl₂ hbm hab hd₂
    (metricBetween_iff.mp had₁₂).2.2.1.symm
  have hbc₁₂ := hN.dropped_perp_foot_metricBetween hlam₁ hlam₂ had₁₂
  have hc₀₁₂ : MetricBetween L d c₀ c₁ c₂ := by
    rcases hord with rfl | h01
    · have hc₀_eq : c₀ = b :=
        foot_of_perp hN hl₂ hab hbl₂ (lt_sub hL hp₁.mem_left ham hbm hab ▸ hp₂)
      exact hc₀_eq ▸ hbc₁₂
    · have hbc₀₁ := hN.dropped_perp_foot_metricBetween (lambert_of_common_perp hN hp₁ hp₂ hal₁ ham
        hbl₂ hbm hab hd₀ (metricBetween_iff.mp h01).1.symm) hlam₁ h01
      exact btw_of_ray_btw hM ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inl (hbc₀₁.symm hd)))),
        (metricBetween_iff.mp hbc₀₁).2.1⟩ hbc₁₂
  have hd₀_not := notMem_par hpar hd₀; have hd₁_not := notMem_par hpar hd₁
  have hd₂_not := notMem_par hpar hd₂; have hf₀ := hN.perpFoot_mem hl₂ d₀
  have hf₁ := hN.perpFoot_mem hl₂ d₁; have hf₂ := hN.perpFoot_mem hl₂ d₂
  have hc₀d₀ : c₀ ≠ d₀ := fun h ↦ hd₀_not (h ▸ hf₀)
  have hc₁d₁ : c₁ ≠ d₁ := fun h ↦ hd₁_not (h ▸ hf₁)
  have hc₂d₂ : c₂ ≠ d₂ := fun h ↦ hd₂_not (h ▸ hf₂)
  have hp_c₀d₀ : ArePerpendicular L ang (lineThrough L d₀ c₀) l₂ :=
    hc₀_def ▸ hN.arePerpendicular_lineThrough_perpFoot hl₂ hd₀_not
  have hp_c₁d₁ : ArePerpendicular L ang (lineThrough L d₁ c₁) l₂ :=
    hc₁_def ▸ hN.arePerpendicular_lineThrough_perpFoot hl₂ hd₁_not
  have hp_c₂d₂ : ArePerpendicular L ang (lineThrough L d₂ c₂) l₂ :=
    hc₂_def ▸ hN.arePerpendicular_lineThrough_perpFoot hl₂ hd₂_not
  obtain ⟨hc₀c₁, hc₁c₂, _, _, _⟩ := metricBetween_iff.mp hc₀₁₂
  have hpar_cd := par_perp_l hN hp_c₀d₀ hp_c₁d₁ (mltR L d₀ c₀) hf₀ (mltR L d₁ c₁) hf₁ hc₀c₁
  have hd₀_not_c₁d₁ : d₀ ∉ lineThrough L c₁ d₁ :=
    fun h ↦ notMem_par hpar_cd (mltL L d₀ c₀) (lineThrough_comm L c₁ d₁ ▸ h)
  have hrt₀ := perp_ang hG hp_c₀d₀ ⟨mltR L d₀ c₀, hf₀⟩ ⟨mltL L d₀ c₀, hc₀d₀.symm⟩ ⟨hf₁, hc₀c₁.symm⟩
  have hrt₁ := perp_ang hG hp_c₁d₁ ⟨mltR L d₁ c₁, hf₁⟩ ⟨mltL L d₁ c₁, hc₁d₁.symm⟩ ⟨hf₀, hc₀c₁⟩
  have hc₁_ac : ang d₀ c₁ d₁ < Real.pi / 2 := by
    have hss_d : SameSide L d (lineThrough L c₁ c₀) d₁ d₀ :=
      (lt_sub hL hl₂ hf₁ hf₀ hc₀c₁.symm).symm ▸ sside hM (areDisjointParallel_symm hpar) hd₁ hd₀
    have hbf := birectangular_facts hN hc₀c₁.symm hss_d hrt₁ ((hG.ang_comm c₁ c₀ d₀).trans hrt₀)
    have hadd := ang_add_int hG (ncol_line hL hl₂ hc₀c₁.symm hf₁ hf₀ hd₁_not) hbf.2.2.2.2.2.2.1
    rw [hG.ang_comm c₀ c₁ d₁] at hadd
    linarith [hG.ang_pos_of_not_areCollinear (ncol_line hL hl₂ hc₀c₁.symm hf₁ hf₀ hd₀_not)]
  have hd₁_ac : ang d₀ d₁ c₁ < Real.pi / 2 := by
    have hac₁ := hH.ang_lt_pi_div_two_of_isLambertQuad hlam₁
    rcases hord with rfl | h01; · rwa [hG.ang_comm c₁ d₁ d₀] at hac₁
    · rw [ang_btw_l hG (h01.symm hd) hc₁d₁.symm, hG.ang_comm]; exact hac₁
  have hg_btw := btw_perpFoot_acute hN (ncol_notMem hL hc₁d₁ hd₀_not_c₁d₁)
    hc₁_ac (hG.ang_comm d₀ d₁ c₁ ▸ hd₁_ac)
  set g := hN.perpFoot (ltm hL hc₁d₁) d₀ with hg_def
  have hgd₀ : g ≠ d₀ := fun h ↦ hd₀_not_c₁d₁ (h ▸ hN.perpFoot_mem (ltm hL hc₁d₁) d₀)
  have hperp_d₀g : ArePerpendicular L ang (lineThrough L d₀ g) (lineThrough L c₁ d₁) :=
    hg_def ▸ hN.arePerpendicular_lineThrough_perpFoot (ltm hL hc₁d₁) hd₀_not_c₁d₁
  have hcg_lt : d c₁ g < d c₀ d₀ := (hH.dist_lt_of_isLambertQuad (isLambertQuad_iff.mpr
    ⟨hc₀c₁, (metricBetween_iff.mp hg_btw).1, (lt_sub hL hl₂ hf₀ hf₁ hc₀c₁).symm ▸
      hP.sameSide_trans hl₂ (sside hM (areDisjointParallel_symm hpar) hd₀ hd₁)
        ((hP.sameSide_of_metricBetween_mem_line hl₂ hf₁ hd₁_not hg_btw).symm hd),
      (lteq hL hg_btw).1.symm ▸ lineThrough_comm L d₁ c₁ ▸
        sside hM (areDisjointParallel_symm hpar_cd) (mltL L d₀ c₀) (mltR L d₀ c₀),
      hrt₀, (ang_btw_r hG hg_btw hc₀c₁.symm).trans ((hG.ang_comm c₀ c₁ d₁).trans hrt₁),
      (hG.ang_comm c₁ g d₀).trans (perp_ang hG hperp_d₀g
        ⟨mltR L d₀ g, hN.perpFoot_mem (ltm hL hc₁d₁) d₀⟩
        ⟨mltL L d₀ g, hgd₀.symm⟩ ⟨mltL L c₁ d₁, (metricBetween_iff.mp hg_btw).1⟩)⟩)).2
  obtain ⟨g', hgg'_btw, hd₁g'_eq⟩ := exists_metricBetween_dist_eq hM
    (metricBetween_iff.mp hg_btw).2.1 (hd.pos_of_ne (metricBetween_iff.mp hg_btw).2.1)
  have hc₁d₁g' := btw_of_ray_btw hM ⟨mem_metricRay_iff.mpr
    (Or.inr (Or.inr (Or.inr (hg_btw.symm hd)))), (metricBetween_iff.mp hg_btw).2.2.1⟩ hgg'_btw
  have hnc_d₁gd₀ : ¬ AreCollinear L d₁ g d₀ := fun h ↦ hd₀_not_c₁d₁ ((lteq hL hg_btw).2 ▸
    lineThrough_comm L d₁ g ▸
      (areCollinear_iff_mem_lineThrough hL (metricBetween_iff.mp hg_btw).2.1.symm d₀).mp h)
  have hnc_d₁g'd₂ : ¬ AreCollinear L d₁ g' d₂ := fun h ↦ hd₀_not_c₁d₁
    ((lt_sub hL (ltm hL hc₁d₁) (mltR L c₁ d₁)
      (((lteq hL hc₁d₁g').2.trans (lteq hL hc₁d₁g').1.symm) ▸
      (areCollinear_iff_mem_lineThrough hL (metricBetween_iff.mp hgg'_btw).2.1 d₂).mp h)
      (metricBetween_iff.mp hbtw).2.1).symm ▸ (lteq hL hbtw).2 ▸ mltL L d₀ d₂)
  obtain ⟨_, _, _, _, _, _, hang_g', _⟩ := areCongruentTriangles_iff.mp
    (hN.areCongruentTriangles_of_sas hnc_d₁gd₀ hnc_d₁g'd₂ (by rw [hd.comm d₁ g, hd₁g'_eq])
      (hG.ang_eq_of_metricBetween_vertical hnc_d₁gd₀ hgg'_btw hbtw) (by rw [hd.comm d₁ d₀, hstep]))
  have hg'c₁_lt : d g' c₁ < d c₂ d₂ := (hH.dist_lt_of_isLambertQuad (isLambertQuad_iff.mpr
    ⟨(metricBetween_iff.mp hc₁d₁g').2.2.1.symm, hc₁c₂,
      (lineThrough_comm L g' c₁ ▸ (lteq hL hc₁d₁g').1.symm).symm ▸ lineThrough_comm L c₁ d₁ ▸
        sside hM (par_perp_l hN hp_c₁d₁ hp_c₂d₂ (mltR L d₁ c₁) hf₁ (mltR L d₂ c₂) hf₂ hc₁c₂)
          (mltL L d₂ c₂) (mltR L d₂ c₂),
      (lt_sub hL hl₂ hf₁ hf₂ hc₁c₂).symm ▸ hP.sameSide_trans hl₂
        (sside hM (areDisjointParallel_symm hpar) hd₂ hd₁)
        (hP.sameSide_of_mem_metricRay hl₂ hf₁ hd₁_not
          ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inr hc₁d₁g'))),
            (metricBetween_iff.mp hc₁d₁g').2.2.1.symm⟩),
      by rw [hG.ang_comm d₂ g' c₁, ← ang_btw_l hG (hc₁d₁g'.symm hd)
          (ne₂₃_of_not_areCollinear hL hnc_d₁g'd₂)]
         exact hang_g'.symm.trans ((hG.ang_comm d₁ g d₀).trans (perp_ang hG hperp_d₀g
          ⟨mltR L d₀ g, hN.perpFoot_mem (ltm hL hc₁d₁) d₀⟩ ⟨mltL L d₀ g, hgd₀.symm⟩
          ⟨mltR L c₁ d₁, (metricBetween_iff.mp hg_btw).2.1.symm⟩)),
      (ang_btw_l hG hc₁d₁g' hc₁c₂).symm.trans
        (perp_ang hG hp_c₁d₁ ⟨mltR L d₁ c₁, hf₁⟩ ⟨mltL L d₁ c₁, hc₁d₁.symm⟩ ⟨hf₂, hc₁c₂.symm⟩),
      (hG.ang_comm c₁ c₂ d₂).trans
        (perp_ang hG hp_c₂d₂ ⟨mltR L d₂ c₂, hf₂⟩ ⟨mltL L d₂ c₂, hc₂d₂.symm⟩ ⟨hf₁, hc₁c₂⟩)⟩)).1
  dsimp only; rw [← hc₀_def, ← hc₁_def, ← hc₂_def, hd.comm d₀ c₀, hd.comm d₁ c₁, hd.comm d₂ c₂]
  rw [hd.comm g' c₁] at hg'c₁_lt
  linarith [(metricBetween_iff.mp hg_btw).2.2.2.2, (metricBetween_iff.mp hc₁d₁g').2.2.2.2]

/-- **Unbounded Divergence of Dropped Perpendiculars**: in a hyperbolic neutral geometry, along
either open ray of `l₁` from a common perpendicular `m` with `l₂`, dropped perpendicular lengths
exceed every `M : ℝ`. -/
theorem IsHyperbolicNeutralGeometry.exists_dropped_perp_gt
    (hH : IsHyperbolicNeutralGeometry L d ang) {l₁ l₂ m : Set P} {a b p₀ : P}
    (hp₁ : ArePerpendicular L ang m l₁) (hp₂ : ArePerpendicular L ang m l₂)
    (hal₁ : a ∈ l₁) (ham : a ∈ m) (hbl₂ : b ∈ l₂) (hbm : b ∈ m) (hab : a ≠ b)
    (hp₀l₁ : p₀ ∈ l₁) (hp₀a : p₀ ≠ a) (M : ℝ) :
    ∃ p ∈ metricRay L d a p₀ \ {a},
      M < d p (hH.isNeutralGeometry.perpFoot hp₂.mem_right p) := by
  have hN := hH.isNeutralGeometry; have hM := hN.1.1.1; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction; have hl₂ := hp₂.mem_right
  let D : ℕ → P := fun k ↦
    (hM.existsUnique_mem_metricRay_dist_eq hp₀a.symm (Nat.cast_nonneg k)).choose
  have hD : ∀ k : ℕ, D k ∈ metricRay L d a p₀ ∧ d a (D k) = (k : ℝ) := fun k ↦
    (hM.existsUnique_mem_metricRay_dist_eq hp₀a.symm (Nat.cast_nonneg k)).choose_spec.1
  have hD_mem : ∀ k : ℕ, D k ∈ l₁ := fun k ↦
    mray_sub hL hp₁.mem_right hal₁ hp₀l₁ hp₀a.symm (hD k).1
  have hD0 : D 0 = a := (hd.eq_zero_iff.mp (by rw [(hD 0).2, Nat.cast_zero])).symm
  have hD_ne : ∀ {j k : ℕ}, j ≠ k → D j ≠ D k := fun {j k} hjk heq ↦ by
    have := (hD j).2; rw [heq, (hD k).2] at this; exact hjk (Nat.cast_injective this.symm)
  have hD_btw0 : ∀ {j k : ℕ}, 0 < j → j < k → MetricBetween L d a (D j) (D k) :=
    fun {j k} hj hjk ↦ by
    have hk_ne : a ≠ D k := hD0 ▸ hD_ne (by omega)
    exact hM.metricBetween_of_mem_metricRay_of_dist_lt hk_ne
      (hM.metricRay_eq_of_mem hp₀a.symm ⟨(hD k).1, hk_ne.symm⟩ ▸ (hD j).1)
      (by rw [(hD j).2]; exact_mod_cast hj) (by rw [(hD j).2, (hD k).2]; exact_mod_cast hjk)
  have hD_btw : ∀ {i j k : ℕ}, i < j → j < k → MetricBetween L d (D i) (D j) (D k) :=
    fun {i j k} hij hjk ↦ by
    by_cases hi0 : i = 0
    · subst hi0; rw [hD0]; exact hD_btw0 hij hjk
    · have h1 := hD_btw0 (Nat.pos_of_ne_zero hi0) hij
      exact btw_of_ray_btw hM ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inl (h1.symm hd)))),
        (metricBetween_iff.mp h1).2.1⟩ (hD_btw0 (Nat.lt_trans (Nat.pos_of_ne_zero hi0) hij) hjk)
  have hD_step : ∀ n : ℕ, d (D n) (D (n + 1)) = 1 := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; rw [hD0, (hD 1).2, Nat.cast_one]
    · have := (metricBetween_iff.mp (hD_btw0 (Nat.pos_of_ne_zero hn) (Nat.lt_succ_self n))).2.2.2.2
      rw [(hD n).2, (hD (n + 1)).2, Nat.cast_add, Nat.cast_one] at this; linarith
  let f : ℕ → ℝ := fun k ↦ d (D k) (hN.perpFoot hl₂ (D k))
  have hf0 : f 0 = d a b := by
    dsimp only [f]
    rw [hD0, foot_of_perp hN hl₂ hab hbl₂ (lt_sub hL hp₁.mem_left ham hbm hab ▸ hp₂)]
  have hδ_pos : 0 < f 1 - f 0 := by
    have := (hH.dist_lt_of_isLambertQuad (lambert_of_common_perp hN hp₁ hp₂ hal₁ ham
      hbl₂ hbm hab (hD_mem 1) (hD0 ▸ hD_ne (by omega : 1 ≠ 0)))).1
    have hf1 : f 1 = d (D 1) (hN.perpFoot hl₂ (D 1)) := rfl
    rw [hf0, hf1, hd.comm (D 1)]; linarith
  let δ := f 1 - f 0
  have hstep_ge : ∀ k : ℕ, δ ≤ f (k + 1) - f k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ n ih =>
      refine ih.trans (hH.dropped_perp_sub_lt_sub_of_eq_step hp₁ hp₂ hal₁ ham hbl₂ hbm hab
        (hD_mem n) (hD_mem (n + 1)) (hD_mem (n + 2))
        (if hn : n = 0 then Or.inl (hn ▸ hD0)
          else Or.inr (hD_btw0 (Nat.pos_of_ne_zero hn) (Nat.lt_succ_self n)))
        (hD_btw (Nat.lt_succ_self n) (Nat.lt_succ_self (n + 1)))
        ((hD_step n).trans (hD_step (n + 1)).symm)).le
  have hbound : ∀ k : ℕ, f 0 + (k : ℝ) * δ ≤ f k := fun k ↦ by
    induction k with | zero => simp | succ n ih => have := hstep_ge n; push_cast; linarith
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((M - f 0) / δ)
  refine ⟨D (N + 1), ⟨(hD (N + 1)).1, hD0 ▸ hD_ne (by omega)⟩, ?_⟩
  have hmul := (div_lt_iff₀ hδ_pos).mp (show (M - f 0) / δ < ((N + 1 : ℕ) : ℝ) by
    push_cast; linarith)
  linarith [hbound (N + 1)]

/-- **Divergent Common-Perpendicular Lines**: in any hyperbolic neutral geometry, there exist two
disjoint lines sharing a common perpendicular whose distances diverge beyond every `M : ℝ` on both
sides. -/
theorem IsHyperbolicNeutralGeometry.exists_divergent_common_perp_lines
    (hH : IsHyperbolicNeutralGeometry L d ang) :
    ∃ (l₁ l₂ m : Set P) (a b : P) (_ : ArePerpendicular L ang m l₁)
      (hp₂ : ArePerpendicular L ang m l₂),
      AreDisjointParallel L l₁ l₂ ∧ a ∈ l₁ ∧ a ∈ m ∧ b ∈ l₂ ∧ b ∈ m ∧ a ≠ b ∧
      ∀ p₀ ∈ l₁, p₀ ≠ a → ∀ M : ℝ,
        ∃ p ∈ metricRay L d a p₀ \ {a},
          M < d p (hH.isNeutralGeometry.perpFoot hp₂.mem_right p) := by
  have hN := hH.isNeutralGeometry; have hG := hN.1; have hL := hN.1.1.1.isIncidenceGeometry
  obtain ⟨a, b, _, hab, _, _, _⟩ := hL.exists_noncollinear; have hm := ltm hL hab
  obtain ⟨l₁, ⟨hal₁, hp₁⟩, _⟩ := hG.existsUnique_arePerpendicular_mem hm (mltL L a b)
  obtain ⟨l₂, ⟨hbl₂, hp₂⟩, _⟩ := hG.existsUnique_arePerpendicular_mem hm (mltR L a b)
  exact ⟨l₁, l₂, lineThrough L a b, a, b, hp₁, hp₂,
    par_common_perp hN hp₁ hp₂ hal₁ (mltL L a b) hbl₂ (mltR L a b) hab,
    hal₁, mltL L a b, hbl₂, mltR L a b, hab,
    fun p₀ hp₀l₁ hp₀a M ↦
      hH.exists_dropped_perp_gt hp₁ hp₂ hal₁ (mltL L a b) hbl₂ (mltR L a b) hab hp₀l₁ hp₀a M⟩

private lemma inter_mid_perp (hN : IsNeutralGeometry L d ang)
    {l n₁ n₂ : Set P} {a e₁ e₂ q : P} (hl : l ∈ L) (hal : a ∈ l) (he₁l : e₁ ∈ l) (he₂l : e₂ ∈ l)
    (he_btw : MetricBetween L d a e₁ e₂) (hp₁ : ArePerpendicular L ang l n₁) (he₁n₁ : e₁ ∈ n₁)
    (hp₂ : ArePerpendicular L ang l n₂) (he₂n₂ : e₂ ∈ n₂) (hqn₂ : q ∈ n₂) :
    ∃ z ∈ n₁, MetricBetween L d a z q := by
  have hP := hN.1.1; have hM := hN.1.1.1; have hL := hM.isIncidenceGeometry
  have hpar := par_common_perp hN hp₁ hp₂ he₁n₁ he₁l he₂n₂ he₂l (metricBetween_iff.mp he_btw).2.1
  have ha_not : a ∉ n₁ := fun h ↦ hp₁.ne ((lt_sub hL hl hal he₁l
    (metricBetween_iff.mp he_btw).1).symm.trans (lt_sub hL hp₁.mem_right h he₁n₁
    (metricBetween_iff.mp he_btw).1))
  obtain ⟨_, _, z, hz_seg, hzn₁⟩ := oppositeSide_iff.mp
    (hP.oppositeSide_of_oppositeSide_of_sameSide hp₁.mem_right
      (hP.oppositeSide_of_metricBetween hp₁.mem_right he₁n₁ ha_not he_btw)
      (sside hM hpar he₂n₂ hqn₂))
  exact ⟨z, hzn₁, mem_openMetricSegment_iff.mp hz_seg⟩

private lemma notMem_of_ray (hL : IsIncidenceGeometry L) {l : Set P} {a q w : P}
    (hl : l ∈ L) (hal : a ∈ l) (hq_not : q ∉ l) (hw : w ∈ metricRay L d a q \ {a}) : w ∉ l := by
  intro hwl
  have haq : a ≠ q := fun h ↦ hq_not (h ▸ hal); have haw : a ≠ w := fun h ↦ hw.2 h.symm
  exact hq_not ((lt_sub hL hl hal hwl haw) ▸ (lt_sub hL (ltm hL haq) (mltL L a q)
    (mray_sub hL (ltm hL haq) (mltL L a q) (mltR L a q) haq hw.1) haw).symm ▸ mltR L a q)

private lemma defect_two_pow_le (hN : IsNeutralGeometry L d ang)
    {l : Set P} {a p₀ q : P} (hl : l ∈ L) (hal : a ∈ l) (hp₀l : p₀ ∈ l) (hap₀ : a ≠ p₀)
    (hq_not : q ∉ l) (he₀_ray : hN.perpFoot hl q ∈ metricRay L d a p₀ \ {a}) :
    ∀ k : ℕ, ∀ e qk : P, e ∈ metricRay L d a p₀ \ {a} →
      d a e = (2 : ℝ) ^ k * d a (hN.perpFoot hl q) → qk ∈ metricRay L d a q \ {a} →
      ang a e qk = Real.pi / 2 →
      (2 : ℝ) ^ k * angularDefect ang a (hN.perpFoot hl q) q ≤ angularDefect ang a e qk := by
  have hG := hN.1; have hM := hN.1.1.1; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction; set e₀ := hN.perpFoot hl q with he₀_def
  have he₀l := hN.perpFoot_mem hl q; have hae₀ : a ≠ e₀ := fun h ↦ he₀_ray.2 h.symm
  have haq : a ≠ q := fun h ↦ hq_not (h ▸ hal)
  have hperp_qe₀ : ArePerpendicular L ang (lineThrough L q e₀) l :=
    he₀_def ▸ hN.arePerpendicular_lineThrough_perpFoot hl hq_not
  intro k; induction k with
  | zero =>
    intro e qk he_ray hde hqk_ray hre; simp only [pow_zero, one_mul] at hde ⊢
    obtain rfl : e = e₀ := (hM.existsUnique_mem_metricRay_dist_eq hap₀ (hd.nonneg a e₀)).unique
      ⟨he_ray.1, hde⟩ ⟨he₀_ray.1, rfl⟩
    have hline_eq := perp_eq_mem hG hl he₀l (mltR L qk e₀) (mltR L q e₀)
      ((lt_sub hL hl he₀l hal hae₀.symm) ▸ perp_of_ang hL hae₀.symm
        (lt_sub hL hl he₀l hal hae₀.symm ▸ notMem_of_ray hL hl hal hq_not hqk_ray)
        ((hG.ang_comm qk e₀ a).trans hre)) hperp_qe₀
    obtain rfl : qk = q := subsingleton_inter_of_mem_ne hL (ltm hL haq) hperp_qe₀.mem_left
      (fun heq ↦ hae₀ (subsingleton_inter_of_mem_ne hL hl hperp_qe₀.mem_left hperp_qe₀.ne.symm
        ⟨hal, heq ▸ mltL L a q⟩ ⟨he₀l, mltR L q e₀⟩))
      ⟨mray_sub hL (ltm hL haq) (mltL L a q) (mltR L a q) haq hqk_ray.1, hline_eq ▸ mltL L qk e₀⟩
      ⟨mltR L a q, mltL L q e₀⟩
    exact le_rfl
  | succ m ih =>
    intro e qk he_ray hde hqk_ray hre
    have hae : a ≠ e := fun h ↦ he_ray.2 h.symm
    have hel := mray_sub hL hl hal hp₀l hap₀ he_ray.1
    have hqk_not := notMem_of_ray hL hl hal hq_not hqk_ray
    set e₁ := hM.midpoint a e; have he₁_btw := hM.metricBetween_midpoint hae
    have he₁_dist : d a e₁ = d e₁ e := by rw [hM.dist_midpoint_left, hM.dist_midpoint_right]
    have he₁_ray : e₁ ∈ metricRay L d a p₀ \ {a} :=
      ⟨hM.metricRay_eq_of_mem hap₀ he_ray ▸
        mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inl he₁_btw))),
        (metricBetween_iff.mp he₁_btw).1.symm⟩
    have he₁l := mray_sub hL hl hal hp₀l hap₀ he₁_ray.1
    obtain ⟨n₁, ⟨he₁n₁, hp_ln₁⟩, _⟩ := hG.existsUnique_arePerpendicular_mem hl he₁l
    have hp_ln₂ : ArePerpendicular L ang l (lineThrough L e qk) :=
      (lineThrough_comm L e qk ▸ lt_sub hL hl hel hal hae.symm ▸ perp_of_ang hL hae.symm
        (lt_sub hL hl hel hal hae.symm ▸ hqk_not) ((hG.ang_comm qk e a).trans hre)).symm hG.ang_comm
    obtain ⟨q₁, hq₁n₁, hq₁_btw⟩ := inter_mid_perp hN hl hal he₁l hel he₁_btw hp_ln₁ he₁n₁
      hp_ln₂ (mltL L e qk) (mltR L e qk)
    have hq₁_ray : q₁ ∈ metricRay L d a q \ {a} :=
      ⟨hM.metricRay_eq_of_mem haq hqk_ray ▸
        mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inl hq₁_btw))),
        (metricBetween_iff.mp hq₁_btw).1.symm⟩
    have hq₁_not := notMem_of_ray hL hl hal hq_not hq₁_ray
    have he₁q₁ : e₁ ≠ q₁ := fun h ↦ hq₁_not (h ▸ he₁l)
    have hre₁ := perp_ang hG hp_ln₁ ⟨he₁l, he₁n₁⟩ ⟨hal, (metricBetween_iff.mp he₁_btw).1⟩
      ⟨hq₁n₁, he₁q₁.symm⟩
    have hre₁' := perp_ang hG hp_ln₁ ⟨he₁l, he₁n₁⟩ ⟨hel, (metricBetween_iff.mp he₁_btw).2.1.symm⟩
      ⟨hq₁n₁, he₁q₁.symm⟩
    have hih := ih e₁ q₁ he₁_ray (by
      have hp : (2 : ℝ) ^ (m + 1) * d a e₀ = 2 * ((2 : ℝ) ^ m * d a e₀) := by ring
      linarith [(metricBetween_iff.mp he₁_btw).2.2.2.2, he₁_dist, hde, hp]) hq₁_ray hre₁
    have hnc_aeqk : ¬ AreCollinear L e a qk := fun h ↦
      ncol_line hL hl hae hal hel hqk_not h.perm₁₂
    have hsplit1 := hG.angularDefect_split hnc_aeqk hq₁_btw
    have hdef_nn :=
      hN.angularDefect_nonneg (hG.not_areCollinear_of_metricBetween_right hnc_aeqk hq₁_btw)
    have hsplit2 := hG.angularDefect_split (fun h : AreCollinear L q₁ a e ↦
      (hG.not_areCollinear_of_metricBetween_left hnc_aeqk hq₁_btw) h.rot.perm₁₂) he₁_btw
    have hdef_cong := (hN.areCongruentTriangles_of_sas
      (fun h ↦ ncol_line hL hl (metricBetween_iff.mp he₁_btw).1 hal he₁l hq₁_not h.perm₁₂)
      (fun h ↦ ncol_line hL hl (metricBetween_iff.mp he₁_btw).2.1 he₁l hel hq₁_not h)
      (by rw [hd.comm e₁ a, he₁_dist]) (hre₁.trans hre₁'.symm) rfl).angularDefect_eq
    have hp : (2 : ℝ) ^ (m + 1) * angularDefect ang a e₀ q =
        2 * ((2 : ℝ) ^ m * angularDefect ang a e₀ q) := by ring
    linarith [hG.angularDefect_perm₁₂ e a qk, hG.angularDefect_perm₁₂ e a q₁,
      hG.angularDefect_perm₁₂ e₁ a q₁, hG.angularDefect_rot q₁ a e,
      hG.angularDefect_rot q₁ a e₁, hG.angularDefect_rot q₁ e₁ e,
      hG.angularDefect_perm₁₂ a q₁ e, hG.angularDefect_perm₁₂ a q₁ e₁,
      hG.angularDefect_perm₁₂ e₁ q₁ e, hG.angularDefect_perm₂₃ e₁ q₁ e,
      hG.angularDefect_perm₁₂ q₁ a e, hG.angularDefect_perm₂₃ q₁ a e]

private lemma exists_erected_perp_disjoint_ray (hH : IsHyperbolicNeutralGeometry L d ang)
    {l : Set P} {a p₀ q : P} (hl : l ∈ L) (hal : a ∈ l) (hp₀l : p₀ ∈ l) (hap₀ : a ≠ p₀)
    (hq_not : q ∉ l) (hacute : ang p₀ a q < Real.pi / 2) :
    ∃ x₀ > 0, ∀ e ∈ metricRay L d a p₀ \ {a}, x₀ ≤ d a e →
      ∀ n : Set P, ArePerpendicular L ang l n → e ∈ n → Disjoint n (metricRay L d a q \ {a}) := by
  have hN := hH.isNeutralGeometry; have hG := hN.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  set e₀ := hN.perpFoot hl q with he₀_def; have he₀l := hN.perpFoot_mem hl q
  have hperp_qe₀ : ArePerpendicular L ang (lineThrough L q e₀) l :=
    he₀_def ▸ hN.arePerpendicular_lineThrough_perpFoot hl hq_not
  have hqe₀ : q ≠ e₀ := fun h ↦ hq_not (h ▸ he₀l)
  have he₀a : e₀ ≠ a := fun h ↦ by
    have := perp_ang hG hperp_qe₀ ⟨mltR L q e₀, he₀l⟩ ⟨mltL L q e₀, hqe₀⟩
      ⟨hp₀l, h.symm ▸ hap₀.symm⟩
    rw [h, hG.ang_comm] at this; linarith
  have he₀_ray : e₀ ∈ metricRay L d a p₀ \ {a} := by
    rcases mem_ray_or_btw hM hl hal hp₀l he₀l hap₀ he₀a.symm with hray | hbtw
    · exact hray
    · exfalso
      have hsupp := ang_supp hG hbtw
        (lt_sub hL hl he₀l hp₀l (metricBetween_iff.mp hbtw).2.2.1 ▸ hq_not)
      have hlt := hN.ang_add_ang_lt_pi (fun h ↦ ncol_line hL hl he₀a he₀l hal hq_not h.rot)
      have hrt := perp_ang hG hperp_qe₀ ⟨mltR L q e₀, he₀l⟩ ⟨mltL L q e₀, hqe₀⟩ ⟨hal, he₀a.symm⟩
      rw [hG.ang_comm q a p₀, hG.ang_comm e₀ a q] at hsupp; linarith
  have hδ₀_pos := hH.angularDefect_pos (ncol_line hL hl he₀a.symm hal he₀l hq_not)
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.pi / angularDefect ang a e₀ q)
  have hpow_gt : Real.pi < (2 : ℝ) ^ k * angularDefect ang a (hN.perpFoot hl q) q :=
    (div_lt_iff₀ hδ₀_pos).mp (hk.trans (by exact_mod_cast Nat.lt_two_pow_self))
  have hx₀_pos : 0 < (2 : ℝ) ^ k * d a e₀ := mul_pos (by positivity) (hd.pos_of_ne he₀a.symm)
  obtain ⟨em, ⟨hem_ray, hdem⟩, _⟩ := hM.existsUnique_mem_metricRay_dist_eq hap₀ hx₀_pos.le
  have haem : a ≠ em := fun h ↦ by rw [← h, hd.self] at hdem; linarith
  have heml := mray_sub hL hl hal hp₀l hap₀ hem_ray
  obtain ⟨nm, ⟨hemnm, hp_lnm⟩, huniq_nm⟩ := hG.existsUnique_arePerpendicular_mem hl heml
  have hdisj_m : Disjoint nm (metricRay L d a q \ {a}) := by
    rw [Set.disjoint_left]; intro qk hqknm hqk_ray
    have hqk_not := notMem_of_ray hL hl hal hq_not hqk_ray
    have hle := defect_two_pow_le hN hl hal hp₀l hap₀ hq_not he₀_ray k em qk ⟨hem_ray, haem.symm⟩
      hdem hqk_ray (perp_ang hG hp_lnm ⟨heml, hemnm⟩ ⟨hal, haem⟩
        ⟨hqknm, fun h ↦ hqk_not (h ▸ heml)⟩)
    have hnc_k := ncol_line hL hl haem hal heml hqk_not
    have hlt_pi : angularDefect ang a em qk < Real.pi := by
      rw [angularDefect_def, triangleAngleSum_apply]
      linarith [hG.ang_pos_of_not_areCollinear hnc_k,
        hG.ang_pos_of_not_areCollinear (fun h ↦ hnc_k h.perm₁₂),
        hG.ang_pos_of_not_areCollinear (fun h ↦ hnc_k h.rot)]
    linarith
  refine ⟨(2 : ℝ) ^ k * d a e₀, hx₀_pos, fun e he_ray hxe n hp_ln hen ↦ ?_⟩
  have hel := mray_sub hL hl hal hp₀l hap₀ he_ray.1
  rcases hxe.eq_or_lt with heq | hlt
  · obtain rfl : e = em := (hM.existsUnique_mem_metricRay_dist_eq hap₀ hx₀_pos.le).unique
      ⟨he_ray.1, heq.symm⟩ ⟨hem_ray, hdem⟩
    exact (huniq_nm n ⟨hen, hp_ln⟩) ▸ hdisj_m
  · rw [Set.disjoint_left]; intro w hwn hw_ray
    have hae : a ≠ e := fun h ↦ he_ray.2 h.symm; have haq : a ≠ q := fun h ↦ hq_not (h ▸ hal)
    obtain ⟨z, hznm, hz_btw⟩ := inter_mid_perp hN hl hal heml hel
      (hM.metricBetween_of_mem_metricRay_of_dist_lt hae
        (hM.metricRay_eq_of_mem hap₀ he_ray ▸ hem_ray) (hdem ▸ hx₀_pos) (hdem.trans_lt hlt))
      hp_lnm hemnm hp_ln hen hwn
    exact Set.disjoint_left.mp hdisj_m hznm ⟨hM.metricRay_eq_of_mem haq hw_ray ▸
      mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inl hz_btw))), (metricBetween_iff.mp hz_btw).1.symm⟩

private lemma exists_elevated_perp_disjoint_of_ray (hH : IsHyperbolicNeutralGeometry L d ang)
    {l₁ l₂ m : Set P} {a b p₀ : P} (hp₁ : ArePerpendicular L ang m l₁)
    (hp₂ : ArePerpendicular L ang m l₂) (hal₁ : a ∈ l₁) (ham : a ∈ m) (hbl₂ : b ∈ l₂)
    (hbm : b ∈ m) (hab : a ≠ b) (hp₀l₁ : p₀ ∈ l₁) (hap₀ : a ≠ p₀) :
    ∃ x₀ > 0, ∀ e ∈ metricRay L d a p₀ \ {a}, x₀ ≤ d a e →
      ∀ l₃ : Set P, ArePerpendicular L ang l₁ l₃ → e ∈ l₃ → Disjoint l₃ l₂ := by
  have hN := hH.isNeutralGeometry; have hG := hN.1; have hP := hN.1.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  have hl₁ := hp₁.mem_right; have hl₂ := hp₂.mem_right; have hm := hp₁.mem_left
  have hpar := par_common_perp hN hp₁ hp₂ hal₁ ham hbl₂ hbm hab
  have ha_not := notMem_par hpar hal₁
  have hb_not := notMem_par (areDisjointParallel_symm hpar) hbl₂
  have hfoot_ab := foot_of_perp hN hl₂ hab hbl₂ (lt_sub hL hm ham hbm hab ▸ hp₂)
  set α₀ := angleOfParallelism ang l₂ a b
  have hα₀_lt : α₀ < Real.pi / 2 := lt_of_le_of_ne
    (by dsimp only [α₀]; rw [← hfoot_ab]; exact hN.angleOfParallelism_le_pi_div_two hl₂ ha_not)
    (fun h ↦ hH.not_satisfiesPlayfair
      ((hN.angleOfParallelism_eq_pi_div_two_iff hl₂ ha_not).mp (hfoot_ab.symm ▸ h)))
  have hα₀_pos : 0 < α₀ := by
    dsimp only [α₀]; rw [← hfoot_ab]; exact hN.angleOfParallelism_pos hl₂ ha_not
  set θ := (Real.pi / 2 - α₀) / 2
  obtain ⟨h1, h2, hh, hbh⟩ := choose_halfPlane_of_notMem hP hl₁ hb_not
  have hrl := (hasProtractorRayLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.1).2.2.2
  obtain ⟨qr, hqrh, hang_qr⟩ := (hrl a p₀ hap₀ h1 h2 (lt_sub hL hl₁ hal₁ hp₀l₁ hap₀ ▸ hh)).1 θ
    ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith [Real.pi_pos]⟩
  obtain ⟨x₀, hx₀_pos, hdisj_q⟩ := exists_erected_perp_disjoint_ray hH hl₁ hal₁ hp₀l₁ hap₀
    (hh.notMem_line_left hqrh) (hang_qr ▸ by dsimp only [θ]; linarith)
  refine ⟨x₀, hx₀_pos, fun e he_ray hxe l₃ hp_l₁l₃ hel₃ ↦ ?_⟩
  have hae : a ≠ e := fun h ↦ he_ray.2 h.symm; have hel₁ := mray_sub hL hl₁ hal₁ hp₀l₁ hap₀ he_ray.1
  have hdisj_qr := hdisj_q e he_ray hxe l₃ hp_l₁l₃ hel₃
  rw [Set.disjoint_left]; intro h hhl₃ hhl₂
  have heh : e ≠ h := fun heq ↦ notMem_par hpar hel₁ (heq ▸ hhl₂)
  have hhb : h ≠ b := fun heq ↦ by
    subst heq
    exact hae ((foot_of_perp hN hl₁ hab.symm hal₁ (lt_sub hL hm hbm ham hab.symm ▸ hp₁)).symm.trans
      (foot_of_perp hN hl₁ heh.symm hel₁
        (lt_sub hL hp_l₁l₃.mem_right hhl₃ hel₃ heh.symm ▸ hp_l₁l₃.symm hG.ang_comm)))
  have hl_ae := lt_sub hL hl₁ hal₁ hel₁ hae
  have hss_bh : SameSide L d (lineThrough L a e) b h := hl_ae.symm ▸ sside hM hpar hbl₂ hhl₂
  have hrt_a := perp_ang hG hp₁ ⟨ham, hal₁⟩ ⟨hbm, hab.symm⟩ ⟨hel₁, hae.symm⟩
  have hrt_e := perp_ang hG hp_l₁l₃ ⟨hel₁, hel₃⟩ ⟨hal₁, hae⟩ ⟨hhl₃, heh.symm⟩
  have hadd_a := ang_add_int hG (ncol_line hL hl₁ hae hal₁ hel₁ hb_not)
    (birectangular_facts hN hae hss_bh hrt_a hrt_e).2.2.2.2.2.2.1
  have hbah_le : ang h a b ≤ α₀ := by
    dsimp only [α₀]; rw [angleOfParallelism_def]
    exact le_csSup ⟨Real.pi / 2, fun _ ⟨u, hu, hub, hr⟩ ↦ by
      have hrt_u := perp_ang hG hp₂ ⟨hbm, hbl₂⟩ ⟨ham, hab⟩ ⟨hu, hub⟩
      have hsum := hN.ang_add_ang_lt_pi (ncol_line hL hl₂ hub hu hbl₂ ha_not)
      rw [hG.ang_comm a b u] at hrt_u; rw [hr]; linarith⟩ ⟨h, hhl₂, hhb, rfl⟩
  have hss_bqr : SameSide L d l₁ b qr := (hh.sameSide_iff hd).mpr (Or.inl ⟨hbh, hqrh⟩)
  have haqr : a ≠ qr := fun h' ↦ (sameSide_iff.mp hss_bqr).2.1 (h' ▸ hal₁)
  have heaq_eq : ang e a qr = θ := (hG.ang_eq_of_mem_metricRay hap₀ haqr he_ray
    (right_mem_metricRay_sdiff haqr)).symm.trans hang_qr
  have hnc_aeh := ncol_line hL hl₁ hae hal₁ hel₁ (sameSide_iff.mp (hl_ae ▸ hss_bh)).2.1
  have hss_hq : SameSide L d (lineThrough L a e) qr h :=
    hl_ae.symm ▸ hP.sameSide_trans hl₁ (hss_bqr.symm hd) (hl_ae ▸ hss_bh)
  have hlt_qr : ang e a qr < ang e a h := by
    dsimp only [θ] at heaq_eq; rw [hG.ang_comm h a b] at hbah_le
    rw [hG.ang_comm e a b, hrt_a] at hadd_a; linarith [hG.ang_comm b a h, hG.ang_comm h a b]
  have hqr_not : qr ∉ lineThrough L a h := fun hmem ↦ by
    have hah : a ≠ h := fun h' ↦ ha_not (h' ▸ hhl₂)
    rcases mem_ray_or_btw hM (ltm hL hah) (mltL L a h) (mltR L a h) hmem hah haqr with hray | hbtw
    · linarith [hG.ang_eq_of_mem_metricRay hae hah (right_mem_metricRay_sdiff hae) hray]
    · exact (hP.oppositeSide_iff_not_sameSide hl₁ (sameSide_iff.mp hss_bqr).2.1
        (sameSide_iff.mp (hl_ae ▸ hss_bh)).2.1).mp
        (hP.oppositeSide_of_metricBetween hl₁ hal₁ (sameSide_iff.mp hss_bqr).2.1 hbtw)
        (hl_ae ▸ hss_hq)
  obtain ⟨w, ⟨hw_seg, hw_ray⟩, _⟩ := hP.existsUnique_inter_openMetricSegment_of_mem_angleInterior
    hnc_aeh ((hG.mem_angleInterior_iff_ang_lt hnc_aeh hss_hq hqr_not).mpr hlt_qr)
  exact Set.disjoint_left.mp hdisj_qr
    (metricSegment_subset_of_mem hL hp_l₁l₃.mem_right hel₃ hhl₃
      (openMetricSegment_subset_metricSegment e h hw_seg)) hw_ray

/-- **Disjoint Elevated Perpendiculars**: in a hyperbolic neutral geometry, for lines `l₁, l₂`
sharing a common perpendicular `m` at `a, b`, every perpendicular erected to `l₁` sufficiently far
from `a` (on either side) is disjoint from `l₂`. -/
theorem IsHyperbolicNeutralGeometry.exists_elevated_perp_disjoint
    (hH : IsHyperbolicNeutralGeometry L d ang) {l₁ l₂ m : Set P} {a b : P}
    (hp₁ : ArePerpendicular L ang m l₁) (hp₂ : ArePerpendicular L ang m l₂)
    (hal₁ : a ∈ l₁) (ham : a ∈ m) (hbl₂ : b ∈ l₂) (hbm : b ∈ m) (hab : a ≠ b) :
    ∃ x₀ > 0, ∀ e ∈ l₁, x₀ ≤ d a e →
      ∀ l₃ : Set P, ArePerpendicular L ang l₁ l₃ → e ∈ l₃ → Disjoint l₃ l₂ := by
  have hN := hH.isNeutralGeometry; have hP := hN.1.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  have hl₁ := hp₁.mem_right; have hm := hp₁.mem_left
  obtain ⟨p₁, hp₁l₁, hp₁a⟩ := exists_mem_line_sdiff hM hl₁ a
  have hp₁a' : p₁ ≠ a := hp₁a; have hap₁ : a ≠ p₁ := hp₁a'.symm
  obtain ⟨p₂, hp₁ap₂⟩ := hM.exists_metricBetween_ext hp₁a'
  have hap₂ := (metricBetween_iff.mp hp₁ap₂).2.1
  have hp₂l₁ : p₂ ∈ l₁ := lt_sub hL hl₁ hp₁l₁ hal₁ hp₁a' ▸ (lteq hL hp₁ap₂).1 ▸ mltR L p₁ p₂
  obtain ⟨x₁, hx₁, hdisj₁⟩ :=
    exists_elevated_perp_disjoint_of_ray hH hp₁ hp₂ hal₁ ham hbl₂ hbm hab hp₁l₁ hap₁
  obtain ⟨x₂, _, hdisj₂⟩ :=
    exists_elevated_perp_disjoint_of_ray hH hp₁ hp₂ hal₁ ham hbl₂ hbm hab hp₂l₁ hap₂
  refine ⟨max x₁ x₂, lt_max_of_lt_left hx₁, fun e hel₁ hxe l₃ hp_l₁l₃ hel₃ ↦ ?_⟩
  have hae : a ≠ e := fun h ↦ by
    have hmax : 0 < max x₁ x₂ := lt_max_of_lt_left hx₁; rw [← h, hd.self] at hxe; linarith
  rcases mem_ray_or_btw hM hl₁ hal₁ hp₁l₁ hel₁ hap₁ hae with hray₁ | hbtw₁
  · exact hdisj₁ e hray₁ ((le_max_left x₁ x₂).trans hxe) l₃ hp_l₁l₃ hel₃
  · rcases mem_ray_or_btw hM hl₁ hal₁ hp₂l₁ hel₁ hap₂ hae with hray₂ | hbtw₂
    · exact hdisj₂ e hray₂ ((le_max_right x₁ x₂).trans hxe) l₃ hp_l₁l₃ hel₃
    · exfalso
      have hp₁_not : p₁ ∉ m := fun h ↦ hp₁.ne ((lt_sub hL hm ham h hap₁).symm.trans
        (lt_sub hL hl₁ hal₁ hp₁l₁ hap₁))
      have hss_p₂e := hP.sameSide_of_oppositeSide_of_oppositeSide hm
        ((hP.oppositeSide_of_metricBetween hm ham hp₁_not hp₁ap₂).symm hd)
        (hP.oppositeSide_of_metricBetween hm ham hp₁_not (hbtw₁.symm hd))
      exact (hP.oppositeSide_iff_not_sameSide hm (sameSide_iff.mp hss_p₂e).1
        (sameSide_iff.mp hss_p₂e).2.1).mp (hP.oppositeSide_of_metricBetween hm ham
        (sameSide_iff.mp hss_p₂e).1 (hbtw₂.symm hd)) hss_p₂e

end AcuteAngleHypothesis

section Witnesses
open TauCeti TauCeti.Hyperboloid
local notation "H₂" => TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))

/-- Positive witness for hyperbolic divergent common-perpendicular lines and disjoint elevated
perpendiculars on `hyperboloid (EuclideanSpace ℝ (Fin 2))`. -/
theorem hyperbolic_lambert_hyperboloidPlane_witness :
    (∃ (l₁ l₂ m : Set H₂) (a b : H₂)
        (_ : ArePerpendicular hyperboloidPlaneLines hyperboloidPlaneAngle m l₁)
        (_ : ArePerpendicular hyperboloidPlaneLines hyperboloidPlaneAngle m l₂),
        AreDisjointParallel hyperboloidPlaneLines l₁ l₂ ∧ a ∈ l₁ ∧ a ∈ m ∧ b ∈ l₂ ∧ b ∈ m ∧
        a ≠ b ∧ ∃ x₀ > 0, ∀ e ∈ l₁, x₀ ≤ hyperboloidDist a e →
          ∀ l₃ : Set H₂, ArePerpendicular hyperboloidPlaneLines hyperboloidPlaneAngle l₁ l₃ →
            e ∈ l₃ → Disjoint l₃ l₂) := by
  obtain ⟨l₁, l₂, m, a, b, hp₁, hp₂, hpar, hal₁, ham, hbl₂, hbm, hab, _⟩ :=
    isHyperbolicNeutralGeometry_hyperboloidPlane.exists_divergent_common_perp_lines
  exact ⟨l₁, l₂, m, a, b, hp₁, hp₂, hpar, hal₁, ham, hbl₂, hbm, hab,
    isHyperbolicNeutralGeometry_hyperboloidPlane.exists_elevated_perp_disjoint
      hp₁ hp₂ hal₁ ham hbl₂ hbm hab⟩

end Witnesses

end BirkhoffGeometry
