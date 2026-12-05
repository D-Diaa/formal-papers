module

public import PaperLib.Geometry.Neutral.Dichotomy

/-!
# Perpendicular Bisectors, Line Reflections, Lambert Folding, and the Angle of Parallelism

Perpendicular bisectors, synthetic line reflections, Lambert–Saccheri folding/doubling/splitting,
Lambert's birectangular perpendicular-bisector test, and the synthetic angle of parallelism with
its Playfair characterization and hyperbolic Lobachevsky bridge in `namespace BirkhoffGeometry`.

## Main declarations

- `BirkhoffGeometry.perpBisector`, `BirkhoffGeometry.perpBisector_comap`,
  `BirkhoffGeometry.IsMetricGeometry.midpoint_mem_perpBisector`,
  `BirkhoffGeometry.IsNeutralGeometry.perpBisector_mem`,
  `BirkhoffGeometry.IsNeutralGeometry.arePerpendicular_perpBisector`.
- `BirkhoffGeometry.IsNeutralGeometry.reflectLine`,
  `BirkhoffGeometry.IsNeutralGeometry.reflectLine_of_mem`,
  `BirkhoffGeometry.IsNeutralGeometry.reflectLine_involutive`,
  `BirkhoffGeometry.IsNeutralGeometry.reflectLine_oppositeSide`,
  `BirkhoffGeometry.IsNeutralGeometry.dist_reflectLine`,
  `BirkhoffGeometry.IsNeutralGeometry.reflectLine_image_lineThrough`,
  `BirkhoffGeometry.IsNeutralGeometry.reflectLine_image_line`,
  `BirkhoffGeometry.IsNeutralGeometry.sameSide_reflectLine_iff`,
  `BirkhoffGeometry.IsNeutralGeometry.ang_reflectLine`.
- `BirkhoffGeometry.IsNeutralGeometry.lambert_folding_along_base`,
  `BirkhoffGeometry.IsNeutralGeometry.lambert_doubling_along_side`,
  `BirkhoffGeometry.IsNeutralGeometry.saccheri_midline_split`.
- `BirkhoffGeometry.IsNeutralGeometry.existsUnique_birectangular_perpBisector_inter`,
  `BirkhoffGeometry.IsNeutralGeometry.birectangular_perpBisector_lt_iff`,
  `BirkhoffGeometry.IsNeutralGeometry.birectangular_perpBisector_eq_iff`,
  `BirkhoffGeometry.IsNeutralGeometry.birectangular_perpBisector_gt_iff`.
- `BirkhoffGeometry.angleOfParallelism`,
  `BirkhoffGeometry.IsNeutralGeometry.angleOfParallelism_pos`,
  `BirkhoffGeometry.IsNeutralGeometry.angleOfParallelism_le_pi_div_two`,
  `BirkhoffGeometry.IsNeutralGeometry.angleOfParallelism_eq_pi_div_two_iff`,
  `BirkhoffGeometry.angleOfParallelism_hyperboloidPlane_eq_lobachevskyAngle`.
-/

public section

namespace BirkhoffGeometry

section Helpers
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
private abbrev mem_lt_l (L : Set (Set P)) (a b : P) : a ∈ lineThrough L a b :=
  mem_lineThrough_left L a b

private abbrev mem_lt_r (L : Set (Set P)) (a b : P) : b ∈ lineThrough L a b :=
  mem_lineThrough_right L a b

private lemma ne_perpFoot (hN : IsNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L) {x : P}
    (hx : x ∉ l) : x ≠ hN.perpFoot hl x := fun h ↦ hx (h ▸ hN.perpFoot_mem hl x)

private lemma mem_lt_mid (hL : IsIncidenceGeometry L) {a b c : P} (h : MetricBetween L d a b c) :
    b ∈ lineThrough L a c :=
  (areCollinear_iff_mem_lineThrough hL (metricBetween_iff.mp h).2.2.1 b).mp
    (metricBetween_iff.mp h).2.2.2.1.perm₂₃

private lemma ang_supp (hG : IsProtractorGeometry L d ang) {b a c p : P}
    (h : MetricBetween L d b a c) (hp : p ∉ lineThrough L b c) :
    ang b a p + ang p a c = Real.pi :=
  (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).2 a b c p h hp

private lemma perp_of_ang (hL : IsIncidenceGeometry L) {a b c : P} (hab : a ≠ b)
    (hc : c ∉ lineThrough L a b) (hang : ang c a b = Real.pi / 2) :
    ArePerpendicular L ang (lineThrough L c a) (lineThrough L a b) :=
  have hca : c ≠ a := fun h ↦ hc (h ▸ mem_lt_l L a b)
  arePerpendicular_iff.mpr ⟨lineThrough_mem hL hca, lineThrough_mem hL hab,
    fun heq ↦ hc (heq ▸ mem_lt_l L c a), a, ⟨mem_lt_r L c a, mem_lt_l L a b⟩,
    c, ⟨mem_lt_l L c a, hca⟩, b, ⟨mem_lt_r L a b, hab.symm⟩, hang⟩

private lemma perpFoot_of_perp (hN : IsNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L)
    {x f : P} (hxf : x ≠ f) (hfl : f ∈ l) (hperp : ArePerpendicular L ang (lineThrough L x f) l) :
    hN.perpFoot hl x = f :=
  (hN.perpFoot_unique hl (isPerpFoot_iff.mpr ⟨hl, hfl, Or.inr ⟨hxf, hperp⟩⟩)).symm

private lemma perpFoot_of_ang (hN : IsNeutralGeometry L d ang) {a b c : P} (hab : a ≠ b)
    (hc : c ∉ lineThrough L a b) (hang : ang c a b = Real.pi / 2) :
    hN.perpFoot (lineThrough_mem hN.1.1.1.isIncidenceGeometry hab) c = a :=
  perpFoot_of_perp hN _ (fun h ↦ hc (h ▸ mem_lt_l L a b)) (mem_lt_l L a b)
    (perp_of_ang hN.1.1.1.isIncidenceGeometry hab hc hang)

private lemma perpFoot_congr (hN : IsNeutralGeometry L d ang) {l₁ l₂ : Set P}
    (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) (heq : l₁ = l₂) (x : P) :
    hN.perpFoot hl₁ x = hN.perpFoot hl₂ x := by subst heq; rfl

private lemma notMem_of_inter (hL : IsIncidenceGeometry L) {l₁ l₂ : Set P} (hl₁ : l₁ ∈ L)
    (hl₂ : l₂ ∈ L) (hne : l₁ ≠ l₂) {x y : P} (hx : x ∈ l₁ ∩ l₂) (hy₁ : y ∈ l₁) (hxy : x ≠ y) :
    y ∉ l₂ := fun hy₂ ↦ hxy (subsingleton_inter_of_mem_ne hL hl₁ hl₂ hne hx ⟨hy₁, hy₂⟩)

private lemma line_ne_of_inter (hL : IsIncidenceGeometry L) {l₁ l₂ m : Set P} (hl₁ : l₁ ∈ L)
    (hm : m ∈ L) (hne : l₁ ≠ m) {x y : P} (hxy : x ≠ y) (hx : x ∈ l₁ ∩ m) (hy₂ : y ∈ l₂)
    (hym : y ∈ m) : l₁ ≠ l₂ :=
  fun heq ↦ notMem_of_inter hL hl₁ hm hne hx (heq ▸ hy₂) hxy hym

private lemma not_col_of_notMem (hL : IsIncidenceGeometry L) {a b c : P} (hab : a ≠ b)
    (hc : c ∉ lineThrough L a b) : ¬ AreCollinear L a b c :=
  fun hcol ↦ hc ((areCollinear_iff_mem_lineThrough hL hab c).mp hcol)

private lemma perp_eq_of_mem (hG : IsProtractorGeometry L d ang) {l m₁ m₂ : Set P} (hl : l ∈ L)
    {p : P} (hp : p ∈ l) (hp₁ : p ∈ m₁) (hp₂ : p ∈ m₂) (h₁ : ArePerpendicular L ang m₁ l)
    (h₂ : ArePerpendicular L ang m₂ l) : m₁ = m₂ :=
  (hG.existsUnique_arePerpendicular_mem hl hp).unique ⟨hp₁, h₁.symm hG.ang_comm⟩
    ⟨hp₂, h₂.symm hG.ang_comm⟩

private lemma sameSide_of_btw (hP : IsPaschGeometry L d) {l : Set P} (hl : l ∈ L) {p m q : P}
    (hss : SameSide L d l p q) (hbtw : MetricBetween L d p m q) : SameSide L d l p m := by
  have hd := hP.isMetricGeometry.isDistanceFunction
  obtain ⟨h₁, h₂, hh⟩ := hP.satisfiesPlaneSeparation l hl
  have hpq := (metricBetween_iff.mp hbtw).2.2.1; rw [hh.sameSide_iff hd] at hss ⊢
  rcases hss with ⟨hp₁, hq₁⟩ | ⟨hp₂, hq₂⟩
  · exact Or.inl ⟨hp₁, (isHalfPlanePairFor_iff.mp hh).2.2.1 p hp₁ q hq₁ hpq (Or.inr (Or.inr hbtw))⟩
  · exact Or.inr
      ⟨hp₂, (isHalfPlanePairFor_iff.mp hh).2.2.2.1 p hp₂ q hq₂ hpq (Or.inr (Or.inr hbtw))⟩

private lemma ruler_reflect {l : Set P} (hl : l ∈ L) {φ : l → ℝ} (hφ : IsRulerFor d l φ)
    {x f y : P} (hx : x ∈ l) (hf : f ∈ l) (hy : y ∈ l) (hbtw : MetricBetween L d x f y)
    (hdist : d x f = d f y) : φ ⟨y, hy⟩ = 2 * φ ⟨f, hf⟩ - φ ⟨x, hx⟩ := by
  have habs : |φ ⟨x, hx⟩ - φ ⟨f, hf⟩| = |φ ⟨f, hf⟩ - φ ⟨y, hy⟩| := by
    rw [hφ.abs_sub_eq ⟨x, hx⟩ ⟨f, hf⟩, hφ.abs_sub_eq ⟨f, hf⟩ ⟨y, hy⟩]; exact hdist
  rcases (metricBetween_iff_ruler hl hx hf hy hφ).mp hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_neg (sub_neg.mpr h1), abs_of_neg (sub_neg.mpr h2)] at habs; linarith
  · rw [abs_of_pos (sub_pos.mpr h1), abs_of_pos (sub_pos.mpr h2)] at habs; linarith

private lemma mem_ray_of_line (hM : IsMetricGeometry L d) {p q a : P} (hpq : p ≠ q)
    (ha : a ∈ lineThrough L p q)
    (hnot : ∀ q', MetricBetween L d q p q' → a ∉ metricRay L d p q') : a ∈ metricRay L d p q := by
  obtain ⟨q', hq'⟩ := hM.exists_metricBetween_ext hpq.symm
  have hu : a ∈ metricRay L d p q ∪ metricRay L d p q' := by
    rw [hM.metricRay_union_of_metricBetween hq',
      (lineThrough_eq_of_metricBetween_mid hM.isIncidenceGeometry hq').1,
      ← (lineThrough_eq_of_metricBetween_mid hM.isIncidenceGeometry hq').2]
    exact ha
  exact hu.resolve_right (hnot q' hq')
end Helpers

section PerpBisector
variable {P : Type*}
/-- The *perpendicular bisector* of $a, b \in P$: $\{p \in P \mid d(p, a) = d(p, b)\}$. -/
@[expose] def perpBisector (d : P → P → ℝ) (a b : P) : Set P := {p | d p a = d p b}

/-- Definitional unfolding of `BirkhoffGeometry.perpBisector`. -/
lemma perpBisector_def (d : P → P → ℝ) (a b : P) : perpBisector d a b = {p | d p a = d p b} := rfl

@[simp, grind =] lemma mem_perpBisector_iff {d : P → P → ℝ} {a b p : P} :
    p ∈ perpBisector d a b ↔ d p a = d p b := Iff.rfl

/-- Symmetry of `BirkhoffGeometry.perpBisector` in its endpoints. -/
theorem perpBisector_comm (d : P → P → ℝ) (a b : P) :
    perpBisector d a b = perpBisector d b a := Set.ext fun _ ↦ eq_comm

/-- Pullback of `BirkhoffGeometry.perpBisector` along a bijection. -/
theorem perpBisector_comap {P₁ P₂ : Type*} (e : P₁ ≃ P₂) (d₂ : P₂ → P₂ → ℝ) (a b : P₁) :
    perpBisector (comapDist e d₂) a b = e ⁻¹' perpBisector d₂ (e a) (e b) :=
  Set.ext fun _ ↦ by simp only [mem_perpBisector_iff, Set.mem_preimage, comapDist_apply]

/-- The metric midpoint of $[a, b]$ lies on `perpBisector d a b`. -/
theorem IsMetricGeometry.midpoint_mem_perpBisector {L : Set (Set P)} {d : P → P → ℝ}
    (hM : IsMetricGeometry L d) (a b : P) : hM.midpoint a b ∈ perpBisector d a b := by
  rw [mem_perpBisector_iff, hM.isDistanceFunction.comm _ a, hM.dist_midpoint_left,
    hM.dist_midpoint_right]

/-- In any neutral geometry, for $a \neq b$, `perpBisector d a b` equals any line through
`midpoint a b` perpendicular to $\overleftrightarrow{ab}$. -/
theorem IsNeutralGeometry.perpBisector_eq_of_arePerpendicular {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} (hN : IsNeutralGeometry L d ang) {a b : P} (hab : a ≠ b) {l : Set P}
    (hm : hN.1.1.1.midpoint a b ∈ l) (hperp : ArePerpendicular L ang l (lineThrough L a b)) :
    perpBisector d a b = l := by
  have hG := hN.1; have hM := hN.1.1.1; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction; set m := hM.midpoint a b
  have hm_btw := hM.metricBetween_midpoint hab
  obtain ⟨ham, hmb, _, _, _⟩ := metricBetween_iff.mp hm_btw; have hm_ab := mem_lt_mid hL hm_btw
  have hma_mb : d m a = d m b := mem_perpBisector_iff.mp (hM.midpoint_mem_perpBisector a b)
  obtain ⟨hl_am, hl_mb⟩ := lineThrough_eq_of_metricBetween hL hm_btw
  have hnc_of_notMem : ∀ {p : P}, p ∉ lineThrough L a b →
      ¬ AreCollinear L m a p ∧ ¬ AreCollinear L m b p := fun hp_not ↦
    ⟨not_col_of_notMem hL ham.symm (lineThrough_comm L a m ▸ hl_am.symm ▸ hp_not),
     not_col_of_notMem hL hmb (hl_mb.symm ▸ hp_not)⟩
  ext p; refine ⟨fun hp ↦ ?_, fun hpl ↦ ?_⟩
  · have hpa_pb : d p a = d p b := mem_perpBisector_iff.mp hp
    by_cases hp_ab : p ∈ lineThrough L a b
    · have hpa : p ≠ a := fun h ↦ hab (hd.eq_zero_iff.mp ((hd.self a).symm.trans (h ▸ hpa_pb)).symm)
      have hpb : p ≠ b := fun h ↦ hab.symm (hd.eq_zero_iff.mp ((h ▸ hpa_pb).trans (hd.self b)))
      rcases hM.metricBetween_trichotomy hpa hab hpb ⟨lineThrough L a b, lineThrough_mem hL hab,
          hp_ab, mem_lt_l L a b, mem_lt_r L a b⟩ with ⟨hbtw, _, _⟩ | ⟨hbtw, _, _⟩ | ⟨hbtw, _, _⟩
      · linarith [(metricBetween_iff.mp hbtw).2.2.2.2, hd.pos_of_ne hab]
      · exact hM.midpoint_unique
          (isMetricMidpoint_iff.mpr ⟨Or.inr (Or.inr hbtw), by rw [hd.comm a p, hpa_pb]⟩) ▸ hm
      · linarith [(metricBetween_iff.mp hbtw).2.2.2.2, hd.pos_of_ne hab, hd.comm p a, hd.comm b a]
    · obtain ⟨hnc_ma, hnc_mb⟩ := hnc_of_notMem hp_ab
      have hang_eq : ang p m a = ang p m b := (areCongruentTriangles_iff.mp
        (hN.areCongruentTriangles_of_sss (fun h ↦ hnc_ma h.rot) (fun h ↦ hnc_mb h.rot)
          rfl hma_mb hpa_pb)).2.2.2.2.2.2.1
      have hsupp := ang_supp hG hm_btw hp_ab; rw [hG.ang_comm a m p] at hsupp
      have hperp_pm : ArePerpendicular L ang (lineThrough L p m) (lineThrough L a b) :=
        hl_am ▸ lineThrough_comm L m a ▸ perp_of_ang hL ham.symm
          (lineThrough_comm L a m ▸ hl_am.symm ▸ hp_ab) (by linarith)
      exact perp_eq_of_mem hG (lineThrough_mem hL hab) hm_ab (mem_lt_r L p m) hm hperp_pm hperp ▸
        mem_lt_l L p m
  · by_cases hpm : p = m
    · exact hpm ▸ hM.midpoint_mem_perpBisector a b
    · obtain ⟨hnc_ma, hnc_mb⟩ := hnc_of_notMem
        (notMem_of_inter hL hperp.mem_left hperp.mem_right hperp.ne ⟨hm, hm_ab⟩ hpl (Ne.symm hpm))
      have ha_rt := hG.ang_eq_pi_div_two_of_arePerpendicular hperp ⟨hm, hm_ab⟩ ⟨hpl, hpm⟩
        ⟨mem_lt_l L a b, ham⟩
      have hb_rt := hG.ang_eq_pi_div_two_of_arePerpendicular hperp ⟨hm, hm_ab⟩ ⟨hpl, hpm⟩
        ⟨mem_lt_r L a b, hmb.symm⟩
      exact mem_perpBisector_iff.mpr (areCongruentTriangles_iff.mp
        (hN.areCongruentTriangles_of_sas (fun h ↦ hnc_ma h.perm₂₃) (fun h ↦ hnc_mb h.perm₂₃)
          rfl (ha_rt.trans hb_rt.symm) hma_mb)).2.2.2.1

private lemma perpBisector_mem_and_perp {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
    (hN : IsNeutralGeometry L d ang) {a b : P} (hab : a ≠ b) :
    perpBisector d a b ∈ L ∧ ArePerpendicular L ang (perpBisector d a b) (lineThrough L a b) := by
  have hG := hN.1; have hM := hN.1.1.1
  obtain ⟨l, ⟨hm, hperp⟩, _⟩ := hG.existsUnique_arePerpendicular_mem
    (lineThrough_mem hM.isIncidenceGeometry hab)
    (mem_lt_mid hM.isIncidenceGeometry (hM.metricBetween_midpoint hab))
  rw [hN.perpBisector_eq_of_arePerpendicular hab hm (hperp.symm hG.ang_comm)]
  exact ⟨hperp.mem_right, hperp.symm hG.ang_comm⟩

/-- In any neutral geometry, `perpBisector d a b ∈ L` for $a \neq b$. -/
theorem IsNeutralGeometry.perpBisector_mem {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
    (hN : IsNeutralGeometry L d ang) {a b : P} (hab : a ≠ b) : perpBisector d a b ∈ L :=
  (perpBisector_mem_and_perp hN hab).1

/-- In any neutral geometry, `perpBisector d a b` is perpendicular to $\overleftrightarrow{ab}$. -/
theorem IsNeutralGeometry.arePerpendicular_perpBisector {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} (hN : IsNeutralGeometry L d ang) {a b : P} (hab : a ≠ b) :
    ArePerpendicular L ang (perpBisector d a b) (lineThrough L a b) :=
  (perpBisector_mem_and_perp hN hab).2
end PerpBisector

section LineReflection
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
/-- In any metric geometry, for $x \neq f$ there is a unique $x'$ with $x * f * x'$ and
$d(x, f) = d(f, x')$. -/
theorem IsMetricGeometry.existsUnique_reflectPoint (hM : IsMetricGeometry L d) {x f : P}
    (hxf : x ≠ f) : ∃! x' : P, MetricBetween L d x f x' ∧ d x f = d f x' := by
  have hL := hM.isIncidenceGeometry; have hl := lineThrough_mem hL hxf
  have hx := mem_lt_l L x f; have hf := mem_lt_r L x f
  obtain ⟨φ, hφ⟩ := hM.hasRulerPostulate _ hl
  obtain ⟨⟨x', hx'⟩, hφx'⟩ := hφ.surjective (2 * φ ⟨f, hf⟩ - φ ⟨x, hx⟩)
  have hφ_ne : φ ⟨x, hx⟩ ≠ φ ⟨f, hf⟩ := fun h ↦ hxf (congrArg Subtype.val (hφ.injective h))
  have hbtw : MetricBetween L d x f x' := (metricBetween_iff_ruler hl hx hf hx' hφ).mpr <|
    (lt_or_gt_of_ne hφ_ne).imp (fun hlt ↦ ⟨hlt, by linarith⟩) fun hgt ↦ ⟨by linarith, hgt⟩
  have hdist : d x f = d f x' := by
    rw [← hφ.abs_sub_eq ⟨x, hx⟩ ⟨f, hf⟩, ← hφ.abs_sub_eq ⟨f, hf⟩ ⟨x', hx'⟩, hφx']
    exact congrArg abs (by ring)
  exact ⟨x', ⟨hbtw, hdist⟩, fun y ⟨hbtw_y, hdist_y⟩ ↦ congrArg Subtype.val (hφ.injective
    ((ruler_reflect hl hφ hx hf ((areCollinear_iff_mem_lineThrough hL hxf y).mp
      (metricBetween_iff.mp hbtw_y).2.2.2.1) hbtw_y hdist_y).trans hφx'.symm))⟩

private noncomputable def reflectLineFun (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) (x : P) : P := by
  classical
  exact if hx : x ∈ l then x else (hN.1.1.1.existsUnique_reflectPoint (ne_perpFoot hN hl hx)).choose

private lemma reflectLineFun_of_mem (hN : IsNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L)
    {x : P} (hx : x ∈ l) : reflectLineFun hN hl x = x := by
  classical exact dite_eq_left hx

private lemma reflectLineFun_spec (hN : IsNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L)
    {x : P} (hx : x ∉ l) :
    MetricBetween L d x (hN.perpFoot hl x) (reflectLineFun hN hl x) ∧
      d x (hN.perpFoot hl x) = d (hN.perpFoot hl x) (reflectLineFun hN hl x) := by
  classical
  have heq : reflectLineFun hN hl x =
      (hN.1.1.1.existsUnique_reflectPoint (ne_perpFoot hN hl hx)).choose := dite_eq_right hx
  exact heq ▸ (hN.1.1.1.existsUnique_reflectPoint (ne_perpFoot hN hl hx)).choose_spec.1

private lemma reflectLineFun_notMem (hN : IsNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L)
    {x : P} (hx : x ∉ l) : reflectLineFun hN hl x ∉ l := by
  obtain ⟨hxf, hfx', _, hcol, _⟩ := metricBetween_iff.mp (reflectLineFun_spec hN hl hx).1
  have hperp := hN.arePerpendicular_lineThrough_perpFoot hl hx
  exact notMem_of_inter hN.1.1.1.isIncidenceGeometry hperp.mem_left hl hperp.ne
    ⟨mem_lt_r L x _, hN.perpFoot_mem hl x⟩
    ((areCollinear_iff_mem_lineThrough hN.1.1.1.isIncidenceGeometry hxf _).mp hcol) hfx'

private lemma perpFoot_reflectLineFun (hN : IsNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L)
    (x : P) : hN.perpFoot hl (reflectLineFun hN hl x) = hN.perpFoot hl x := by
  by_cases hx : x ∈ l
  · rw [reflectLineFun_of_mem hN hl hx]
  · have hL := hN.1.1.1.isIncidenceGeometry; have hbtw := (reflectLineFun_spec hN hl hx).1
    have hline_eq : lineThrough L (reflectLineFun hN hl x) (hN.perpFoot hl x) =
        lineThrough L x (hN.perpFoot hl x) := by
      rw [lineThrough_comm, (lineThrough_eq_of_metricBetween hL hbtw).2,
        (lineThrough_eq_of_metricBetween hL hbtw).1]
    exact perpFoot_of_perp hN hl (metricBetween_iff.mp hbtw).2.1.symm (hN.perpFoot_mem hl x)
      (hline_eq ▸ hN.arePerpendicular_lineThrough_perpFoot hl hx)

private lemma reflectLineFun_involutive (hN : IsNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L) :
    Function.Involutive (reflectLineFun hN hl) := fun x ↦ by
  by_cases hx : x ∈ l
  · rw [reflectLineFun_of_mem hN hl hx, reflectLineFun_of_mem hN hl hx]
  · have hd := hN.1.1.1.isDistanceFunction
    obtain ⟨hbtw, hdist⟩ := reflectLineFun_spec hN hl hx
    obtain ⟨hbtw2, hdist2⟩ := reflectLineFun_spec hN hl (reflectLineFun_notMem hN hl hx)
    rw [perpFoot_reflectLineFun hN hl x] at hbtw2 hdist2
    exact (hN.1.1.1.existsUnique_reflectPoint (metricBetween_iff.mp hbtw).2.1.symm).unique
      ⟨hbtw2, hdist2⟩ ⟨hbtw.symm hd, by rw [hd.comm, hdist.symm, hd.comm]⟩

/-- The synthetic *line reflection* across $l \in L$ in a neutral geometry $(L, d, \mathrm{ang})$:
it fixes $x \in l$ and reflects $x \notin l$ across its orthogonal foot on $l$. -/
noncomputable def IsNeutralGeometry.reflectLine (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) : P ≃ P where
  toFun := reflectLineFun hN hl
  invFun := reflectLineFun hN hl
  left_inv := reflectLineFun_involutive hN hl
  right_inv := reflectLineFun_involutive hN hl

@[simp] theorem IsNeutralGeometry.reflectLine_symm (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) : (hN.reflectLine hl).symm = hN.reflectLine hl := Equiv.ext fun _ ↦ rfl

/-- Reflection across $l$ is an involution. -/
theorem IsNeutralGeometry.reflectLine_involutive (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) : Function.Involutive (hN.reflectLine hl) := reflectLineFun_involutive hN hl

@[simp] theorem IsNeutralGeometry.reflectLine_apply_apply (hN : IsNeutralGeometry L d ang)
    {l : Set P} (hl : l ∈ L) (x : P) : hN.reflectLine hl (hN.reflectLine hl x) = x :=
  reflectLineFun_involutive hN hl x

@[simp] theorem IsNeutralGeometry.reflectLine_of_mem (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) {x : P} (hx : x ∈ l) : hN.reflectLine hl x = x := reflectLineFun_of_mem hN hl hx

/-- Characteristic betweenness and equidistance of `reflectLine` for $x \notin l$. -/
theorem IsNeutralGeometry.reflectLine_spec (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) {x : P} (hx : x ∉ l) :
    MetricBetween L d x (hN.perpFoot hl x) (hN.reflectLine hl x) ∧
      d x (hN.perpFoot hl x) = d (hN.perpFoot hl x) (hN.reflectLine hl x) :=
  reflectLineFun_spec hN hl hx

/-- Reflection across $l$ maps points outside $l$ outside $l$. -/
theorem IsNeutralGeometry.reflectLine_notMem (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) {x : P} (hx : x ∉ l) : hN.reflectLine hl x ∉ l := reflectLineFun_notMem hN hl hx

@[simp] theorem IsNeutralGeometry.perpFoot_reflectLine (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) (x : P) : hN.perpFoot hl (hN.reflectLine hl x) = hN.perpFoot hl x :=
  perpFoot_reflectLineFun hN hl x

/-- Reflection across $l$ sends every $x \notin l$ to the opposite side of $l$. -/
theorem IsNeutralGeometry.reflectLine_oppositeSide (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) {x : P} (hx : x ∉ l) : OppositeSide L d l x (hN.reflectLine hl x) :=
  oppositeSide_iff.mpr ⟨hx, hN.reflectLine_notMem hl hx,
    ⟨hN.perpFoot hl x, mem_openMetricSegment_iff.mpr (hN.reflectLine_spec hl hx).1,
      hN.perpFoot_mem hl x⟩⟩

/-- Uniqueness characterization of `hN.reflectLine hl x` for $x \notin l$. -/
theorem IsNeutralGeometry.reflectLine_eq_of_metricBetween (hN : IsNeutralGeometry L d ang)
    {l : Set P} (hl : l ∈ L) {x f y : P} (hx : x ∉ l) (hf : f = hN.perpFoot hl x)
    (hbtw : MetricBetween L d x f y) (hdist : d x f = d f y) : hN.reflectLine hl x = y := by
  subst hf; exact (hN.1.1.1.existsUnique_reflectPoint (ne_perpFoot hN hl hx)).unique
    (hN.reflectLine_spec hl hx) ⟨hbtw, hdist⟩

private lemma reflectLine_congr (hN : IsNeutralGeometry L d ang) {l₁ l₂ : Set P}
    (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) (heq : l₁ = l₂) (x : P) :
    hN.reflectLine hl₁ x = hN.reflectLine hl₂ x := by subst heq; rfl

/-- For $x \notin l$, the mirror line $l$ is `perpBisector d x (hN.reflectLine hl x)`. -/
theorem IsNeutralGeometry.perpBisector_self_reflectLine (hN : IsNeutralGeometry L d ang)
    {l : Set P} (hl : l ∈ L) {x : P} (hx : x ∉ l) :
    perpBisector d x (hN.reflectLine hl x) = l := by
  have hM := hN.1.1.1; obtain ⟨hbtw, hdist⟩ := hN.reflectLine_spec hl hx
  have hmid : hM.midpoint x (hN.reflectLine hl x) = hN.perpFoot hl x :=
    (hM.midpoint_unique (isMetricMidpoint_iff.mpr ⟨Or.inr (Or.inr hbtw), hdist⟩)).symm
  exact hN.perpBisector_eq_of_arePerpendicular (metricBetween_iff.mp hbtw).2.2.1
    (hmid ▸ hN.perpFoot_mem hl x) ((lineThrough_eq_of_metricBetween hM.isIncidenceGeometry
      hbtw).1.symm ▸ (hN.arePerpendicular_lineThrough_perpFoot hl hx).symm hN.1.ang_comm)

private lemma dist_reflectLine_mem (hN : IsNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L)
    (x : P) {p : P} (hp : p ∈ l) : d (hN.reflectLine hl x) p = d x p := by
  have hd := hN.1.1.1.isDistanceFunction
  by_cases hx : x ∈ l
  · rw [hN.reflectLine_of_mem hl hx]
  · have hmem : p ∈ perpBisector d x (hN.reflectLine hl x) :=
      (hN.perpBisector_self_reflectLine hl hx).symm ▸ hp
    rw [hd.comm _ p, ← mem_perpBisector_iff.mp hmem, hd.comm]

private lemma ang_perpFoot_eq_of_sameSide (hN : IsNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L)
    {u v : P} (hu : u ∉ l) (hv : v ∉ l) (hfne : hN.perpFoot hl u ≠ hN.perpFoot hl v)
    (hss : SameSide L d l u v) :
    ang u (hN.perpFoot hl v) v = Real.pi / 2 - ang (hN.perpFoot hl u) (hN.perpFoot hl v) u := by
  have hG := hN.1; have hM := hN.1.1.1; have hL := hM.isIncidenceGeometry
  set fu := hN.perpFoot hl u; set fv := hN.perpFoot hl v
  have hfu := hN.perpFoot_mem hl u; have hfv := hN.perpFoot_mem hl v
  have hl_eq : lineThrough L fv fu = l := (eq_lineThrough_of_mem hL hfne.symm hl hfv hfu).symm
  have hpu := hN.arePerpendicular_lineThrough_perpFoot hl hu
  have hpv := hN.arePerpendicular_lineThrough_perpFoot hl hv
  have hne_l := line_ne_of_inter hL hpu.mem_left hl hpu.ne hfne ⟨mem_lt_r L u fu, hfu⟩
    (mem_lt_r L v fv) hfv
  have hss_uf : SameSide L d (lineThrough L fv v) u fu := lineThrough_comm L v fv ▸
    sameSide_of_areDisjointParallel hM
      (areDisjointParallel_symm (hN.areDisjointParallel_of_arePerpendicular hne_l hpu hpv))
      (mem_lt_l L u fu) (mem_lt_r L u fu)
  have hadd := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1 fv fu v u
    (not_col_of_notMem hL hfne.symm (hl_eq.symm ▸ hv))
    (mem_angleInterior_iff.mpr ⟨hl_eq.symm ▸ hss, hss_uf⟩)
  have hrt := (hG.ang_comm fu fv v).trans (hG.ang_eq_pi_div_two_of_arePerpendicular hpv
    ⟨mem_lt_r L v fv, hfv⟩ ⟨mem_lt_l L v fv, ne_perpFoot hN hl hv⟩ ⟨hfu, hfne⟩)
  linarith

/-- **Isometry Property of Line Reflections**: in any neutral geometry, reflection across any line
$l \in L$ preserves all pairwise distances. -/
theorem IsNeutralGeometry.dist_reflectLine (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) (x y : P) : d (hN.reflectLine hl x) (hN.reflectLine hl y) = d x y := by
  have hG := hN.1; have hP := hN.1.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction; set r := hN.reflectLine hl
  by_cases hx : x ∈ l
  · rw [hN.reflectLine_of_mem hl hx, hd.comm x (r y), dist_reflectLine_mem hN hl y hx, hd.comm]
  by_cases hy : y ∈ l
  · rw [hN.reflectLine_of_mem hl hy, dist_reflectLine_mem hN hl x hy]
  set fx := hN.perpFoot hl x; set fy := hN.perpFoot hl y
  have hfx := hN.perpFoot_mem hl x; have hfy := hN.perpFoot_mem hl y
  have hxf := ne_perpFoot hN hl hx; have hyf := ne_perpFoot hN hl hy
  have hpx := hN.arePerpendicular_lineThrough_perpFoot hl hx
  have hpy := hN.arePerpendicular_lineThrough_perpFoot hl hy
  by_cases hfeq : fx = fy
  · set m := lineThrough L x fx; have hm := lineThrough_mem hL hxf
    have hm_eq : lineThrough L y fy = m :=
      perp_eq_of_mem hG hl hfx (hfeq ▸ mem_lt_r L y fy) (mem_lt_r L x fx) hpy hpx
    obtain ⟨φ, hφ⟩ := hM.hasRulerPostulate m hm
    have hx_m := mem_lt_l L x fx; have hfx_m := mem_lt_r L x fx
    have hy_m : y ∈ m := hm_eq ▸ mem_lt_l L y fy
    have hrx_m : r x ∈ m := (areCollinear_iff_mem_lineThrough hL hxf _).mp
      (metricBetween_iff.mp (hN.reflectLine_spec hl hx).1).2.2.2.1
    have hry_m : r y ∈ m := hm_eq ▸ (areCollinear_iff_mem_lineThrough hL hyf _).mp
      (metricBetween_iff.mp (hN.reflectLine_spec hl hy).1).2.2.2.1
    rw [← hφ.abs_sub_eq ⟨r x, hrx_m⟩ ⟨r y, hry_m⟩, ← hφ.abs_sub_eq ⟨x, hx_m⟩ ⟨y, hy_m⟩,
      ruler_reflect hm hφ hx_m hfx_m hrx_m (hN.reflectLine_spec hl hx).1
        (hN.reflectLine_spec hl hx).2,
      ruler_reflect hm hφ hy_m hfx_m hry_m (hfeq ▸ (hN.reflectLine_spec hl hy).1)
        (hfeq ▸ (hN.reflectLine_spec hl hy).2), ← abs_neg]
    exact congrArg abs (by ring)
  · have hrx : r x ∉ l := hN.reflectLine_notMem hl hx
    have hry : r y ∉ l := hN.reflectLine_notMem hl hy
    have hfrx : hN.perpFoot hl (r x) = fx := hN.perpFoot_reflectLine hl x
    have hfry : hN.perpFoot hl (r y) = fy := hN.perpFoot_reflectLine hl y
    have hl_eq : lineThrough L fx fy = l := (eq_lineThrough_of_mem hL hfeq hl hfx hfy).symm
    have hrt_x := hG.ang_eq_pi_div_two_of_arePerpendicular hpx ⟨mem_lt_r L x fx, hfx⟩
      ⟨mem_lt_l L x fx, hxf⟩ ⟨hfy, Ne.symm hfeq⟩
    have hrt_rx : ang (r x) fx fy = Real.pi / 2 := by
      have hprx := hN.arePerpendicular_lineThrough_perpFoot hl hrx; rw [hfrx] at hprx
      exact hG.ang_eq_pi_div_two_of_arePerpendicular hprx ⟨mem_lt_r L (r x) fx, hfx⟩
        ⟨mem_lt_l L (r x) fx, hfrx ▸ ne_perpFoot hN hl hrx⟩ ⟨hfy, Ne.symm hfeq⟩
    have hang_f : ang fx fy x = ang fx fy (r x) := (areCongruentTriangles_iff.mp
      (hN.areCongruentTriangles_of_sas
        (fun h ↦ not_col_of_notMem hL hfeq (hl_eq.symm ▸ hx) h.perm₂₃)
        (fun h ↦ not_col_of_notMem hL hfeq (hl_eq.symm ▸ hrx) h.perm₂₃)
        (by rw [hd.comm fx x, hd.comm fx (r x), (hN.reflectLine_spec hl hx).2, hd.comm])
        (hrt_x.trans hrt_rx.symm) rfl)).2.2.2.2.2.2.2
    have hne_l := line_ne_of_inter hL hpx.mem_left hl hpx.ne hfeq ⟨mem_lt_r L x fx, hfx⟩
      (mem_lt_r L y fy) hfy
    have hdisj := (areDisjointParallel_iff.mp
      (hN.areDisjointParallel_of_arePerpendicular hne_l hpx hpy)).2.2.2
    have hrx_line : r x ∈ lineThrough L x fx := (areCollinear_iff_mem_lineThrough hL hxf _).mp
      (metricBetween_iff.mp (hN.reflectLine_spec hl hx).1).2.2.2.1
    have hby : MetricBetween L d y fy (r y) := (hN.reflectLine_spec hl hy).1
    have hy_ry_line := (lineThrough_eq_of_metricBetween hL hby).1.symm
    have hnc_xy : ¬ AreCollinear L fy x y := fun hcol ↦ Set.disjoint_left.mp hdisj
      (mem_lt_l L x fx) (lineThrough_comm L fy y ▸
        (areCollinear_iff_mem_lineThrough hL hyf.symm x).mp hcol.perm₂₃)
    have hnc_rxy : ¬ AreCollinear L fy (r x) (r y) := fun hcol ↦ Set.disjoint_left.mp hdisj
      hrx_line (((lineThrough_eq_of_metricBetween hL hby).2.trans hy_ry_line) ▸
        (areCollinear_iff_mem_lineThrough hL (hfry ▸ ne_perpFoot hN hl hry).symm (r x)).mp
          hcol.perm₂₃)
    have hang_eq : ang x fy y = ang (r x) fy (r y) := by
      by_cases hss : SameSide L d l x y
      · have hss_r := hP.sameSide_of_oppositeSide_of_oppositeSide hl
          (hP.oppositeSide_of_oppositeSide_of_sameSide hl
            ((hN.reflectLine_oppositeSide hl hx).symm hd) hss) (hN.reflectLine_oppositeSide hl hy)
        have h1 := ang_perpFoot_eq_of_sameSide hN hl hx hy hfeq hss
        have h2 := ang_perpFoot_eq_of_sameSide hN hl hrx hry (hfrx.symm ▸ hfry.symm ▸ hfeq) hss_r
        rw [hfrx, hfry] at h2; linarith
      · have hopp := (hP.oppositeSide_iff_not_sameSide hl hx hy).mpr hss
        have h1 : ang x fy (r y) = Real.pi / 2 - ang fx fy x := by
          have := ang_perpFoot_eq_of_sameSide hN hl hx hry (hfry.symm ▸ hfeq)
            (hP.sameSide_of_oppositeSide_of_oppositeSide hl hopp
              (hN.reflectLine_oppositeSide hl hy))
          rwa [hfry] at this
        have h2 : ang (r x) fy y = Real.pi / 2 - ang fx fy (r x) := by
          have := ang_perpFoot_eq_of_sameSide hN hl hrx hy (hfrx.symm ▸ hfeq)
            (hP.sameSide_of_oppositeSide_of_oppositeSide hl
              ((hN.reflectLine_oppositeSide hl hx).symm hd) hopp)
          rwa [hfrx] at this
        have hsupp1 := ang_supp hG hby fun hx_y ↦
          Set.disjoint_left.mp hdisj (mem_lt_l L x fx) (hy_ry_line ▸ hx_y)
        have hsupp2 := ang_supp hG hby fun hrx_y ↦
          Set.disjoint_left.mp hdisj hrx_line (hy_ry_line ▸ hrx_y)
        rw [hG.ang_comm y fy x] at hsupp1; rw [hG.ang_comm y fy (r x)] at hsupp2; linarith
    exact (areCongruentTriangles_iff.mp (hN.areCongruentTriangles_of_sas hnc_xy hnc_rxy
      (by rw [hd.comm fy x, hd.comm fy (r x), dist_reflectLine_mem hN hl x hfy]) hang_eq
      ((hN.reflectLine_spec hl hy).2.symm ▸ hd.comm fy y))).2.2.2.1.symm

/-- Reflection across $l$ preserves and reflects `BirkhoffGeometry.MetricBetween`. -/
theorem IsNeutralGeometry.metricBetween_reflectLine_iff (hN : IsNeutralGeometry L d ang)
    {l : Set P} (hl : l ∈ L) {a b c : P} :
    MetricBetween L d (hN.reflectLine hl a) (hN.reflectLine hl b) (hN.reflectLine hl c) ↔
      MetricBetween L d a b c := by
  have haux : ∀ {x y z : P}, MetricBetween L d x y z →
      MetricBetween L d (hN.reflectLine hl x) (hN.reflectLine hl y) (hN.reflectLine hl z) :=
    fun {x y z} hxyz ↦ by
      obtain ⟨hxy, hyz, _, _, hsum⟩ := metricBetween_iff.mp hxyz
      have hsum' : d (hN.reflectLine hl x) (hN.reflectLine hl z) =
          d (hN.reflectLine hl x) (hN.reflectLine hl y) +
            d (hN.reflectLine hl y) (hN.reflectLine hl z) := by
        rw [hN.dist_reflectLine hl, hN.dist_reflectLine hl, hN.dist_reflectLine hl, hsum]
      exact (hN.dist_eq_add_iff.mp hsum').resolve_left
        (fun h1 ↦ hxy ((hN.reflectLine hl).injective h1)) |>.resolve_left
        (fun h2 ↦ hyz ((hN.reflectLine hl).injective h2))
  exact ⟨fun h ↦ by simpa only [hN.reflectLine_apply_apply hl] using haux h, haux⟩

/-- Reflection across $l$ preserves and reflects `BirkhoffGeometry.AreCollinear`. -/
theorem IsNeutralGeometry.areCollinear_reflectLine_iff (hN : IsNeutralGeometry L d ang)
    {l : Set P} (hl : l ∈ L) {a b c : P} :
    AreCollinear L (hN.reflectLine hl a) (hN.reflectLine hl b) (hN.reflectLine hl c) ↔
      AreCollinear L a b c := by
  have hM := hN.1.1.1; have hL := hM.isIncidenceGeometry
  have haux : ∀ {x y z : P}, AreCollinear L x y z →
      AreCollinear L (hN.reflectLine hl x) (hN.reflectLine hl y) (hN.reflectLine hl z) :=
    fun {x y z} hcol ↦ by
      obtain rfl | hxy := eq_or_ne x y; · exact hL.areCollinear_left_left _ _
      obtain rfl | hyz := eq_or_ne y z; · exact hL.areCollinear_right_right _ _
      obtain rfl | hxz := eq_or_ne x z; · exact hL.areCollinear_left_right _ _
      rcases hM.metricBetween_trichotomy hxy hyz hxz hcol with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact (metricBetween_iff.mp ((hN.metricBetween_reflectLine_iff hl).mpr h)).2.2.2.1
      · exact (metricBetween_iff.mp ((hN.metricBetween_reflectLine_iff hl).mpr h)).2.2.2.1.perm₁₂
      · exact (metricBetween_iff.mp ((hN.metricBetween_reflectLine_iff hl).mpr h)).2.2.2.1.perm₂₃
  exact ⟨fun h ↦ by simpa only [hN.reflectLine_apply_apply hl] using haux h, haux⟩

/-- Reflection across $l$ commutes with `lineThrough` for distinct points. -/
theorem IsNeutralGeometry.reflectLine_image_lineThrough (hN : IsNeutralGeometry L d ang)
    {l : Set P} (hl : l ∈ L) {x y : P} (hxy : x ≠ y) :
    lineThrough L (hN.reflectLine hl x) (hN.reflectLine hl y) =
      hN.reflectLine hl '' lineThrough L x y := by
  have hL := hN.1.1.1.isIncidenceGeometry; ext p
  rw [← areCollinear_iff_mem_lineThrough hL (fun h ↦ hxy ((hN.reflectLine hl).injective h)) p]
  refine ⟨fun hcol ↦ ⟨hN.reflectLine hl p, (areCollinear_iff_mem_lineThrough hL hxy _).mp
    ((hN.areCollinear_reflectLine_iff hl).mp
      (by simpa only [hN.reflectLine_apply_apply hl] using hcol)),
    hN.reflectLine_apply_apply hl p⟩, ?_⟩
  rintro ⟨q, hq, rfl⟩
  exact (hN.areCollinear_reflectLine_iff hl).mpr
    ((areCollinear_iff_mem_lineThrough hL hxy q).mpr hq)

/-- Reflection across $l$ maps every line $m \in L$ to a line in $L$. -/
theorem IsNeutralGeometry.reflectLine_image_line (hN : IsNeutralGeometry L d ang) {l m : Set P}
    (hl : l ∈ L) (hm : m ∈ L) : hN.reflectLine hl '' m ∈ L := by
  have hM := hN.1.1.1; have hL := hM.isIncidenceGeometry
  obtain ⟨a, ha⟩ := hL.nonempty_of_mem hm; obtain ⟨b, hb, hab⟩ := exists_mem_line_sdiff hM hm a
  have hne : a ≠ b := fun h ↦ hab (Set.mem_singleton_iff.mpr h.symm)
  rw [eq_lineThrough_of_mem hL hne hm ha hb, ← hN.reflectLine_image_lineThrough hl hne]
  exact lineThrough_mem hL (fun h ↦ hne ((hN.reflectLine hl).injective h))

@[simp] theorem IsNeutralGeometry.reflectLine_image_self (hN : IsNeutralGeometry L d ang)
    {l : Set P} (hl : l ∈ L) : hN.reflectLine hl '' l = l :=
  Set.ext fun x ↦ ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ (hN.reflectLine_of_mem hl hy).symm ▸ hy,
    fun hx ↦ ⟨x, hx, hN.reflectLine_of_mem hl hx⟩⟩

@[simp] theorem IsNeutralGeometry.reflectLine_mem_iff (hN : IsNeutralGeometry L d ang)
    {l : Set P} (hl : l ∈ L) {x : P} : hN.reflectLine hl x ∈ l ↔ x ∈ l :=
  ⟨fun h ↦ by_contra fun hx ↦ hN.reflectLine_notMem hl hx h,
    fun hx ↦ (hN.reflectLine_of_mem hl hx).symm ▸ hx⟩

@[simp] theorem IsNeutralGeometry.reflectLine_eq_self_iff (hN : IsNeutralGeometry L d ang)
    {l : Set P} (hl : l ∈ L) {x : P} : hN.reflectLine hl x = x ↔ x ∈ l :=
  ⟨fun h ↦ by_contra fun hx ↦ (metricBetween_iff.mp (hN.reflectLine_spec hl hx).1).2.2.1 h.symm,
    hN.reflectLine_of_mem hl⟩

/-- Reflection across $l$ preserves and reflects `BirkhoffGeometry.SameSide`. -/
theorem IsNeutralGeometry.sameSide_reflectLine_iff (hN : IsNeutralGeometry L d ang) {l m : Set P}
    (hl : l ∈ L) {p q : P} :
    SameSide L d (hN.reflectLine hl '' m) (hN.reflectLine hl p) (hN.reflectLine hl q) ↔
      SameSide L d m p q := by
  rw [sameSide_iff_openMetricSegment, sameSide_iff_openMetricSegment]
  have hmem : ∀ z, hN.reflectLine hl z ∈ hN.reflectLine hl '' m ↔ z ∈ m := fun _ ↦
    (hN.reflectLine hl).injective.mem_set_image
  refine and_congr (not_congr (hmem p)) (and_congr (not_congr (hmem q))
    ⟨fun hdisj ↦ ?_, fun hdisj ↦ ?_⟩)
  · rw [Set.eq_empty_iff_forall_notMem] at hdisj ⊢; rintro x ⟨hx_seg, hx_m⟩
    exact hdisj (hN.reflectLine hl x) ⟨mem_openMetricSegment_iff.mpr
      ((hN.metricBetween_reflectLine_iff hl).mpr (mem_openMetricSegment_iff.mp hx_seg)),
      ⟨x, hx_m, rfl⟩⟩
  · rw [Set.eq_empty_iff_forall_notMem] at hdisj ⊢; rintro _ ⟨hx_seg, ⟨y, hy_m, rfl⟩⟩
    exact hdisj y ⟨mem_openMetricSegment_iff.mpr
      ((hN.metricBetween_reflectLine_iff hl).mp (mem_openMetricSegment_iff.mp hx_seg)), hy_m⟩

/-- Reflection across $l$ preserves all non-collinear angles. -/
theorem IsNeutralGeometry.ang_reflectLine (hN : IsNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L)
    {a b c : P} (hnc : ¬ AreCollinear L a b c) :
    ang (hN.reflectLine hl a) (hN.reflectLine hl b) (hN.reflectLine hl c) = ang a b c :=
  (areCongruentTriangles_iff.mp (hN.areCongruentTriangles_of_sss hnc
    (fun h ↦ hnc ((hN.areCollinear_reflectLine_iff hl).mp h))
    (hN.dist_reflectLine hl a b).symm (hN.dist_reflectLine hl b c).symm
    (hN.dist_reflectLine hl a c).symm)).2.2.2.2.2.2.1.symm

/-- Reflection across $l$ preserves and reflects `BirkhoffGeometry.ArePerpendicular`. -/
theorem IsNeutralGeometry.arePerpendicular_reflectLine_iff (hN : IsNeutralGeometry L d ang)
    {l m₁ m₂ : Set P} (hl : l ∈ L) :
    ArePerpendicular L ang (hN.reflectLine hl '' m₁) (hN.reflectLine hl '' m₂) ↔
      ArePerpendicular L ang m₁ m₂ := by
  have hL := hN.1.1.1.isIncidenceGeometry
  have haux : ∀ {k₁ k₂ : Set P}, ArePerpendicular L ang k₁ k₂ →
      ArePerpendicular L ang (hN.reflectLine hl '' k₁) (hN.reflectLine hl '' k₂) :=
    fun {k₁ k₂} hperp ↦ by
      obtain ⟨hk₁, hk₂, hne, a, ⟨ha₁, ha₂⟩, b, ⟨hb₁, hba⟩, c, ⟨hc₂, hca⟩, hang⟩ :=
        arePerpendicular_iff.mp hperp
      have hnc := not_col_of_notMem hL hba ((eq_lineThrough_of_mem hL hba hk₁ hb₁ ha₁) ▸
        notMem_of_inter hL hk₂ hk₁ hne.symm ⟨ha₂, ha₁⟩ hc₂ (Ne.symm hca))
      exact arePerpendicular_iff.mpr ⟨hN.reflectLine_image_line hl hk₁,
        hN.reflectLine_image_line hl hk₂,
        fun heq ↦ hne ((hN.reflectLine hl).injective.image_injective heq),
        hN.reflectLine hl a, ⟨⟨a, ha₁, rfl⟩, ⟨a, ha₂, rfl⟩⟩,
        hN.reflectLine hl b, ⟨⟨b, hb₁, rfl⟩, fun h ↦ hba ((hN.reflectLine hl).injective h)⟩,
        hN.reflectLine hl c, ⟨⟨c, hc₂, rfl⟩, fun h ↦ hca ((hN.reflectLine hl).injective h)⟩,
        (hN.ang_reflectLine hl hnc).trans hang⟩
  refine ⟨fun h ↦ ?_, haux⟩
  have h' := haux h
  have himg : ∀ s : Set P, hN.reflectLine hl '' (hN.reflectLine hl '' s) = s := fun s ↦ by
    rw [← Set.image_comp, (hN.reflectLine_involutive hl).comp_self, Set.image_id]
  rwa [himg, himg] at h'
end LineReflection

section LambertSaccheri
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
/-- **Lambert Folding along the Base**: reflecting $c$ and $d_{\mathrm{pt}}$ of a Lambert
quadrilateral $(a, b, c, d_{\mathrm{pt}})$ across $\overleftrightarrow{ab}$ produces a Saccheri
quadrilateral $(r(c), c, d_{\mathrm{pt}}, r(d_{\mathrm{pt}}))$ with equal legs and summit angles
equal to $\mathrm{ang}(c, d_{\mathrm{pt}}, a)$. -/
theorem IsNeutralGeometry.lambert_folding_along_base (hN : IsNeutralGeometry L d ang)
    {a b c d_pt : P} (hLmb : IsLambertQuad L d ang a b c d_pt) :
    let hl := lineThrough_mem hN.1.1.1.isIncidenceGeometry (isLambertQuad_iff.mp hLmb).1
    let r := hN.reflectLine hl
    IsSaccheriQuad L d ang (r c) c d_pt (r d_pt) ∧ d (r c) (r d_pt) = d c d_pt ∧
      ang c d_pt (r d_pt) = ang c d_pt a ∧ ang (r c) (r d_pt) d_pt = ang c d_pt a := by
  have hG := hN.1; have hP := hN.1.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  obtain ⟨hab, hbc, hss_ab, hss_bc, ha, hb, hc⟩ := isLambertQuad_iff.mp hLmb
  obtain ⟨hd_not_ab, hc_not_ab, _⟩ := sameSide_iff.mp hss_ab
  obtain ⟨hd_not_bc, _, _⟩ := sameSide_iff.mp hss_bc
  have hl := lineThrough_mem hL hab; set r := hN.reflectLine hl
  have hfoot_c : hN.perpFoot hl c = b :=
    (perpFoot_congr hN hl (lineThrough_mem hL hab.symm) (lineThrough_comm L a b) c).trans
      (perpFoot_of_ang hN hab.symm (lineThrough_comm L a b ▸ hc_not_ab)
        ((hG.ang_comm c b a).trans hb))
  have hbtw_c : MetricBetween L d c b (r c) := hfoot_c ▸ (hN.reflectLine_spec hl hc_not_ab).1
  have hbtw_d : MetricBetween L d d_pt a (r d_pt) :=
    perpFoot_of_ang hN hab hd_not_ab ha ▸ (hN.reflectLine_spec hl hd_not_ab).1
  have hrc_ne_c : r c ≠ c := (metricBetween_iff.mp hbtw_c).2.2.1.symm
  have hl_rc_c : lineThrough L (r c) c = lineThrough L b c := by
    rw [lineThrough_comm L (r c) c, ← (lineThrough_eq_of_metricBetween hL hbtw_c).1,
      lineThrough_comm]
  have himg_bc : r '' lineThrough L b c = lineThrough L b c := by
    rw [← hN.reflectLine_image_lineThrough hl hbc, hN.reflectLine_of_mem hl (mem_lt_r L a b),
      (lineThrough_eq_of_metricBetween hL hbtw_c).2,
      ← (lineThrough_eq_of_metricBetween hL hbtw_c).1, lineThrough_comm]
  have hss_r : SameSide L d (lineThrough L (r c) c) (r d_pt) d_pt := by
    rw [hl_rc_c]; have h1 := (hN.sameSide_reflectLine_iff hl).mpr hss_bc
    rw [himg_bc, hN.reflectLine_of_mem hl (mem_lt_l L a b)] at h1
    exact hP.sameSide_trans (lineThrough_mem hL hbc) h1 (hss_bc.symm hd)
  have hdc : d_pt ≠ c := fun h ↦ hd_not_bc (h ▸ mem_lt_r L b c)
  have hang_c : ang d_pt c (r c) = Real.pi / 2 := by
    rw [← ang_eq_of_metricBetween_mid hG hdc.symm hbtw_c, hG.ang_comm, hc]
  have hang_rc : ang (r d_pt) (r c) c = Real.pi / 2 := by
    have := hN.ang_reflectLine hl fun hcol ↦
      not_col_of_notMem hL hrc_ne_c (hl_rc_c.symm ▸ hd_not_bc) hcol.rot.perm₁₂
    rw [hN.reflectLine_apply_apply hl c] at this; exact this.trans hang_c
  have hang_d := (ang_eq_of_metricBetween_mid hG hdc hbtw_d).symm
  have hS : IsSaccheriQuad L d ang (r c) c d_pt (r d_pt) :=
    isSaccheriQuad_iff.mpr ⟨hrc_ne_c, hss_r, hang_rc, hang_c, hN.dist_reflectLine hl c d_pt⟩
  refine ⟨hS, hN.dist_reflectLine hl c d_pt, hang_d, ?_⟩
  rw [hN.summit_ang_eq_of_isSaccheriQuad hS, hG.ang_comm, hG.ang_comm (r d_pt) d_pt c, hang_d]

/-- **Lambert Doubling along the Side**: reflecting $a$ and $d_{\mathrm{pt}}$ of a Lambert
quadrilateral $(a, b, c, d_{\mathrm{pt}})$ across $\overleftrightarrow{bc}$ produces a Saccheri
quadrilateral $(a, r(a), r(d_{\mathrm{pt}}), d_{\mathrm{pt}})$ with equal legs and summit angles
equal to $\mathrm{ang}(c, d_{\mathrm{pt}}, a)$. -/
theorem IsNeutralGeometry.lambert_doubling_along_side (hN : IsNeutralGeometry L d ang)
    {a b c d_pt : P} (hLmb : IsLambertQuad L d ang a b c d_pt) :
    let hl := lineThrough_mem hN.1.1.1.isIncidenceGeometry (isLambertQuad_iff.mp hLmb).2.1
    let r := hN.reflectLine hl
    IsSaccheriQuad L d ang a (r a) (r d_pt) d_pt ∧ d a d_pt = d (r a) (r d_pt) ∧
      ang a d_pt (r d_pt) = ang c d_pt a ∧ ang (r a) (r d_pt) d_pt = ang c d_pt a := by
  have hG := hN.1; have hd := hN.1.1.1.isDistanceFunction; have hswap := hLmb.swap hG
  obtain ⟨hS, hdist, hang1, hang2⟩ := hN.lambert_folding_along_base hswap
  have hl_bc := lineThrough_mem hN.1.1.1.isIncidenceGeometry (isLambertQuad_iff.mp hLmb).2.1
  have hr_eq : ∀ x, hN.reflectLine (lineThrough_mem hN.1.1.1.isIncidenceGeometry
      (isLambertQuad_iff.mp hswap).1) x = hN.reflectLine hl_bc x :=
    fun x ↦ reflectLine_congr hN _ hl_bc (lineThrough_comm L c b) x
  simp only [hr_eq] at hS hdist hang1 hang2
  exact ⟨hS.swap hd, hdist.symm, hang1.trans (hG.ang_comm a d_pt c),
    hang2.trans (hG.ang_comm a d_pt c)⟩

/-- **Saccheri Midline Splitting**: the midline joining the base and summit midpoints of a Saccheri
quadrilateral $(a, b, c, d_{\mathrm{pt}})$ splits it into two Lambert quadrilaterals interchanged
by reflection across the midline, with fourth angles equal to the Saccheri summit angles. -/
theorem IsNeutralGeometry.saccheri_midline_split (hN : IsNeutralGeometry L d ang)
    {a b c d_pt : P} (hS : IsSaccheriQuad L d ang a b c d_pt) :
    let m_base := hN.1.1.1.midpoint a b
    let m_summit := hN.1.1.1.midpoint d_pt c
    let hl := lineThrough_mem hN.1.1.1.isIncidenceGeometry (hN.midpoints_ne_of_isSaccheriQuad hS)
    let r := hN.reflectLine hl
    IsLambertQuad L d ang a m_base m_summit d_pt ∧ IsLambertQuad L d ang b m_base m_summit c ∧
      r a = b ∧ r d_pt = c ∧ ang m_summit d_pt a = ang a d_pt c ∧
      ang m_summit c b = ang b c d_pt := by
  have hG := hN.1; have hP := hN.1.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  obtain ⟨hab, hss, ha, _, _⟩ := isSaccheriQuad_iff.mp hS
  obtain ⟨hd_not_ab, hc_not_ab, _⟩ := sameSide_iff.mp hss
  set m := hM.midpoint a b; set n := hM.midpoint d_pt c
  have hmn := hN.midpoints_ne_of_isSaccheriQuad hS; have hcd := hN.summit_ne_of_isSaccheriQuad hS
  have hperp_base := hN.midline_arePerpendicular_base_of_isSaccheriQuad hS
  have hperp_sum := hN.midline_arePerpendicular_summit_of_isSaccheriQuad hS
  have hm_btw := hM.metricBetween_midpoint hab; have hn_btw := hM.metricBetween_midpoint hcd.symm
  obtain ⟨ham, _, _, _, _⟩ := metricBetween_iff.mp hm_btw
  obtain ⟨hdn, _, _, _, _⟩ := metricBetween_iff.mp hn_btw
  have hm_ab := mem_lt_mid hL hm_btw; have hn_dc := mem_lt_mid hL hn_btw
  have hl_am_ab := (lineThrough_eq_of_metricBetween hL hm_btw).1
  have hss_dn_ab := sameSide_of_btw hP (lineThrough_mem hL hab) hss hn_btw
  have hda : d_pt ≠ a := fun h ↦ hd_not_ab (h ▸ mem_lt_l L a b)
  have hperp_ad := perp_of_ang hL hab hd_not_ab ha
  have hne_ad_mn := line_ne_of_inter hL hperp_ad.mem_left (lineThrough_mem hL hab) hperp_ad.ne ham
    ⟨mem_lt_r L d_pt a, mem_lt_l L a b⟩ (mem_lt_l L m n) hm_ab
  have hss_da_mn := sameSide_of_areDisjointParallel hM
    (areDisjointParallel_symm (hN.areDisjointParallel_of_arePerpendicular hne_ad_mn hperp_ad
      hperp_base)) (mem_lt_l L d_pt a) (mem_lt_r L d_pt a)
  have hang_a := (ang_eq_of_metricBetween_mid hG hda.symm hm_btw).trans ha
  have hang_m := (hG.ang_comm a m n).trans (hG.ang_eq_pi_div_two_of_arePerpendicular hperp_base
    ⟨mem_lt_l L m n, hm_ab⟩ ⟨mem_lt_r L m n, hmn.symm⟩ ⟨mem_lt_l L a b, ham⟩)
  have hang_n := hG.ang_eq_pi_div_two_of_arePerpendicular hperp_sum ⟨mem_lt_r L m n, hn_dc⟩
    ⟨mem_lt_l L m n, hmn⟩ ⟨mem_lt_l L d_pt c, hdn⟩
  have hLmb_left := isLambertQuad_iff.mpr
    ⟨ham, hmn, hl_am_ab.symm ▸ hss_dn_ab, hss_da_mn, hang_a, hang_m, hang_n⟩
  have hl_mn := lineThrough_mem hL hmn
  have ha_not_mn := (sameSide_iff.mp hss_da_mn).2.1; have hd_not_mn := (sameSide_iff.mp hss_da_mn).1
  have hra := hN.reflectLine_eq_of_metricBetween hl_mn ha_not_mn
    (perpFoot_of_perp hN hl_mn ham (mem_lt_l L m n)
      (hl_am_ab.symm ▸ hperp_base.symm hG.ang_comm)).symm hm_btw
    (by rw [hM.dist_midpoint_left, hM.dist_midpoint_right])
  have hrd := hN.reflectLine_eq_of_metricBetween hl_mn hd_not_mn
    (perpFoot_of_perp hN hl_mn hdn (mem_lt_r L m n)
      ((lineThrough_eq_of_metricBetween hL hn_btw).1.symm ▸ hperp_sum.symm hG.ang_comm)).symm
    hn_btw (by rw [hM.dist_midpoint_left, hM.dist_midpoint_right])
  have hrm := hN.reflectLine_of_mem hl_mn (mem_lt_l L m n)
  have hrn := hN.reflectLine_of_mem hl_mn (mem_lt_r L m n)
  have hLmb_right : IsLambertQuad L d ang b m n c := by
    have hl_bm_img : hN.reflectLine hl_mn '' lineThrough L a m = lineThrough L b m := by
      rw [← hN.reflectLine_image_lineThrough hl_mn ham, hra, hrm]
    have h1 := (hN.sameSide_reflectLine_iff hl_mn).mpr (hl_am_ab.symm ▸ hss_dn_ab)
    rw [hl_bm_img, hrd, hrn] at h1
    have h2 := (hN.sameSide_reflectLine_iff hl_mn).mpr hss_da_mn
    rw [hN.reflectLine_image_self hl_mn, hrd, hra] at h2
    have ha' := (hN.ang_reflectLine hl_mn fun hcol ↦
      not_col_of_notMem hL ham (hl_am_ab.symm ▸ hd_not_ab) hcol.rot).trans hang_a
    have hm' := (hN.ang_reflectLine hl_mn fun hcol ↦
      not_col_of_notMem hL hmn ha_not_mn hcol.rot).trans hang_m
    have hn' := (hN.ang_reflectLine hl_mn (not_col_of_notMem hL hmn hd_not_mn)).trans hang_n
    rw [hrd, hra, hrm] at ha'; rw [hra, hrm, hrn] at hm'; rw [hrm, hrn, hrd] at hn'
    exact isLambertQuad_iff.mpr ⟨(metricBetween_iff.mp hm_btw).2.1.symm, hmn, h1, h2, ha', hm', hn'⟩
  have hcb : c ≠ b := fun h ↦ hc_not_ab (h ▸ mem_lt_r L a b)
  exact ⟨hLmb_left, hLmb_right, hra, hrd,
    (hG.ang_comm n d_pt a).trans (ang_eq_of_metricBetween_mid hG hda hn_btw),
    (hG.ang_comm n c b).trans (ang_eq_of_metricBetween_mid hG hcb (hn_btw.symm hd))⟩
end LambertSaccheri

section BirectangularTest
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
private lemma birectangular_setup (hN : IsNeutralGeometry L d ang) {c b d_pt e : P} (hbd : b ≠ d_pt)
    (hss : SameSide L d (lineThrough L b d_pt) c e) (hb : ang c b d_pt = Real.pi / 2)
    (hd_ang : ang e d_pt b = Real.pi / 2) :
    ArePerpendicular L ang (lineThrough L c b) (lineThrough L b d_pt) ∧
      ArePerpendicular L ang (lineThrough L e d_pt) (lineThrough L b d_pt) ∧
      AreDisjointParallel L (lineThrough L c b) (lineThrough L e d_pt) ∧
      AreDisjointParallel L (lineThrough L c b) (perpBisector d b d_pt) ∧
      AreDisjointParallel L (lineThrough L e d_pt) (perpBisector d b d_pt) := by
  have hM := hN.1.1.1; have hL := hM.isIncidenceGeometry; have hl_bd := lineThrough_mem hL hbd
  obtain ⟨hc_not_bd, he_not_bd, _⟩ := sameSide_iff.mp hss
  have hl_pb := hN.perpBisector_mem hbd; have hperp_pb := hN.arePerpendicular_perpBisector hbd
  have hf_btw := hM.metricBetween_midpoint hbd
  obtain ⟨hbf, hfd, _, _, _⟩ := metricBetween_iff.mp hf_btw
  have hf_bd := mem_lt_mid hL hf_btw; have hf_pb := hM.midpoint_mem_perpBisector b d_pt
  have hperp_cb := perp_of_ang hL hbd hc_not_bd hb
  have hperp_ed : ArePerpendicular L ang (lineThrough L e d_pt) (lineThrough L b d_pt) :=
    lineThrough_comm L d_pt b ▸
      perp_of_ang hL hbd.symm (lineThrough_comm L b d_pt ▸ he_not_bd) hd_ang
  exact ⟨hperp_cb, hperp_ed,
    hN.areDisjointParallel_of_arePerpendicular
      (line_ne_of_inter hL hperp_cb.mem_left hl_bd hperp_cb.ne hbd
        ⟨mem_lt_r L c b, mem_lt_l L b d_pt⟩ (mem_lt_r L e d_pt) (mem_lt_r L b d_pt))
      hperp_cb hperp_ed,
    hN.areDisjointParallel_of_arePerpendicular
      (line_ne_of_inter hL hl_pb hl_bd hperp_pb.ne hbf.symm ⟨hf_pb, hf_bd⟩
        (mem_lt_r L c b) (mem_lt_l L b d_pt)).symm hperp_cb hperp_pb,
    hN.areDisjointParallel_of_arePerpendicular
      (line_ne_of_inter hL hl_pb hl_bd hperp_pb.ne hfd ⟨hf_pb, hf_bd⟩
        (mem_lt_r L e d_pt) (mem_lt_r L b d_pt)).symm hperp_ed hperp_pb⟩

/-- **Birectangular Perpendicular-Bisector Intersection**: given $(c, b, d_{\mathrm{pt}}, e)$ with
$b \neq d_{\mathrm{pt}}$, $c, e$ on the same side of $\overleftrightarrow{bd_{\mathrm{pt}}}$, and
right angles at $b$ and $d_{\mathrm{pt}}$, `perpBisector d b d_pt` meets $\overleftrightarrow{ce}$
in a unique point $g$, and $c * g * e$. -/
theorem IsNeutralGeometry.existsUnique_birectangular_perpBisector_inter
    (hN : IsNeutralGeometry L d ang) {c b d_pt e : P} (hbd : b ≠ d_pt)
    (hss : SameSide L d (lineThrough L b d_pt) c e)
    (hb : ang c b d_pt = Real.pi / 2) (hd_ang : ang e d_pt b = Real.pi / 2) :
    (∃! g : P, g ∈ perpBisector d b d_pt ∩ lineThrough L c e) ∧
      ∀ g : P, g ∈ perpBisector d b d_pt ∩ lineThrough L c e → MetricBetween L d c g e := by
  have hP := hN.1.1; have hM := hN.1.1.1; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  obtain ⟨_, _, _, hpar_cb, hpar_ed⟩ := birectangular_setup hN hbd hss hb hd_ang
  set l_pb := perpBisector d b d_pt; have hl_pb := hN.perpBisector_mem hbd
  have hss_cb := sameSide_of_areDisjointParallel hM (areDisjointParallel_symm hpar_cb)
    (mem_lt_l L c b) (mem_lt_r L c b)
  have hss_ed := sameSide_of_areDisjointParallel hM (areDisjointParallel_symm hpar_ed)
    (mem_lt_l L e d_pt) (mem_lt_r L e d_pt)
  have hopp_bd := oppositeSide_iff.mpr ⟨(sameSide_iff.mp hss_cb).2.1, (sameSide_iff.mp hss_ed).2.1,
    ⟨hM.midpoint b d_pt, mem_openMetricSegment_iff.mpr (hM.metricBetween_midpoint hbd),
      hM.midpoint_mem_perpBisector b d_pt⟩⟩
  obtain ⟨hc_not_pb, _, g, hg_seg, hg_pb⟩ := oppositeSide_iff.mp
    (hP.oppositeSide_of_oppositeSide_of_sameSide hl_pb
      ((hP.oppositeSide_of_oppositeSide_of_sameSide hl_pb (hopp_bd.symm hd)
        (hss_cb.symm hd)).symm hd) (hss_ed.symm hd))
  have hg_btw := mem_openMetricSegment_iff.mp hg_seg; have hg_ce := mem_lt_mid hL hg_btw
  have huniq : ∀ g', g' ∈ l_pb ∩ lineThrough L c e → g' = g := fun g' hg' ↦
    subsingleton_inter_of_mem_ne hL hl_pb (lineThrough_mem hL (metricBetween_iff.mp hg_btw).2.2.1)
      (fun heq ↦ hc_not_pb (heq ▸ mem_lt_l L c e)) hg' ⟨hg_pb, hg_ce⟩
  exact ⟨⟨g, ⟨hg_pb, hg_ce⟩, huniq⟩, fun g' hg' ↦ huniq g' hg' ▸ hg_btw⟩

private lemma birectangular_supp (hN : IsNeutralGeometry L d ang) {c b d_pt e g : P}
    (hbd : b ≠ d_pt) (hss : SameSide L d (lineThrough L b d_pt) c e)
    (hb : ang c b d_pt = Real.pi / 2) (hd_ang : ang e d_pt b = Real.pi / 2)
    (hg : g ∈ perpBisector d b d_pt ∩ lineThrough L c e) :
    ang c g (hN.1.1.1.midpoint b d_pt) + ang (hN.1.1.1.midpoint b d_pt) g e = Real.pi := by
  have hM := hN.1.1.1
  have hg_btw := (hN.existsUnique_birectangular_perpBisector_inter hbd hss hb hd_ang).2 g hg
  exact ang_supp hN.1 hg_btw fun hf_ce ↦
    Set.eq_empty_iff_forall_notMem.mp (sameSide_iff_openMetricSegment.mp hss).2.2 g
      ⟨mem_openMetricSegment_iff.mpr hg_btw,
        ((hN.existsUnique_birectangular_perpBisector_inter hbd hss hb hd_ang).1.unique
          ⟨hM.midpoint_mem_perpBisector b d_pt, hf_ce⟩ hg) ▸
          mem_lt_mid hM.isIncidenceGeometry (hM.metricBetween_midpoint hbd)⟩

private lemma sameSide_base_summit_of_birectangular (hN : IsNeutralGeometry L d ang)
    {c b d_pt e : P} (hss : SameSide L d (lineThrough L b d_pt) c e) (hce : c ≠ e) (hcb : c ≠ b)
    (hed : e ≠ d_pt) (hpar : AreDisjointParallel L (lineThrough L c b) (lineThrough L e d_pt)) :
    SameSide L d (lineThrough L c e) b d_pt := by
  have hP := hN.1.1; have hM := hN.1.1.1; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction; have hdisj := (areDisjointParallel_iff.mp hpar).2.2.2
  obtain ⟨hc_not_bd, he_not_bd, _⟩ := sameSide_iff.mp hss
  have hl_ce := lineThrough_mem hL hce
  have hb_not_ce : b ∉ lineThrough L c e := fun hb_ce ↦ Set.disjoint_left.mp hdisj
    ((eq_lineThrough_of_mem hL hcb hl_ce (mem_lt_l L c e) hb_ce) ▸ mem_lt_r L c e)
    (mem_lt_l L e d_pt)
  have hd_not_ce : d_pt ∉ lineThrough L c e := fun hd_ce ↦ Set.disjoint_left.mp hdisj
    (mem_lt_l L c b) ((eq_lineThrough_of_mem hL hed hl_ce (mem_lt_r L c e) hd_ce) ▸
      mem_lt_l L c e)
  rw [sameSide_iff_openMetricSegment]
  refine ⟨hb_not_ce, hd_not_ce, Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx_seg, hx_ce⟩ ↦ ?_⟩
  have hx_btw := mem_openMetricSegment_iff.mp hx_seg
  have hx_bd : x ∈ lineThrough L b d_pt := mem_lt_mid hL hx_btw
  have hss_xe_cb := hP.sameSide_trans (lineThrough_mem hL hcb)
    (hP.sameSide_of_metricBetween_mem_line (lineThrough_mem hL hcb) (mem_lt_r L c b)
      (fun h ↦ Set.disjoint_left.mp hdisj h (mem_lt_r L e d_pt)) hx_btw)
    ((sameSide_of_areDisjointParallel hM hpar (mem_lt_l L e d_pt) (mem_lt_r L e d_pt)).symm hd)
  have hss_xc_ed := hP.sameSide_trans (lineThrough_mem hL hed)
    (hP.sameSide_of_metricBetween_mem_line (lineThrough_mem hL hed) (mem_lt_r L e d_pt)
      (fun h ↦ Set.disjoint_left.mp hdisj (mem_lt_r L c b) h) (hx_btw.symm hd))
    ((sameSide_of_areDisjointParallel hM (areDisjointParallel_symm hpar)
      (mem_lt_l L c b) (mem_lt_r L c b)).symm hd)
  rcases hM.metricBetween_trichotomy (fun (h : x = c) ↦ hc_not_bd (h ▸ hx_bd)) hce
      (fun (h : x = e) ↦ he_not_bd (h ▸ hx_bd)) ⟨lineThrough L c e, lineThrough_mem hL hce,
        hx_ce, mem_lt_l L c e, mem_lt_r L c e⟩ with ⟨h1, _, _⟩ | ⟨h2, _, _⟩ | ⟨h3, _, _⟩
  · exact Set.eq_empty_iff_forall_notMem.mp (sameSide_iff_openMetricSegment.mp hss_xe_cb).2.2 c
      ⟨mem_openMetricSegment_iff.mpr h1, mem_lt_l L c b⟩
  · exact Set.eq_empty_iff_forall_notMem.mp (sameSide_iff_openMetricSegment.mp hss).2.2 x
      ⟨mem_openMetricSegment_iff.mpr h2, hx_bd⟩
  · exact Set.eq_empty_iff_forall_notMem.mp (sameSide_iff_openMetricSegment.mp hss_xc_ed).2.2 e
      ⟨mem_openMetricSegment_iff.mpr h3, mem_lt_l L e d_pt⟩

private lemma birectangular_perpBisector_lt_imp (hN : IsNeutralGeometry L d ang) {c b d_pt e g : P}
    (hbd : b ≠ d_pt) (hss : SameSide L d (lineThrough L b d_pt) c e)
    (hb : ang c b d_pt = Real.pi / 2) (hd_ang : ang e d_pt b = Real.pi / 2)
    (hg : g ∈ perpBisector d b d_pt ∩ lineThrough L c e) (hlt : d c b < d d_pt e) :
    ang c g (hN.1.1.1.midpoint b d_pt) < Real.pi / 2 := by
  have hG := hN.1; have hP := hN.1.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  obtain ⟨hc_not_bd, he_not_bd, _⟩ := sameSide_iff.mp hss
  have hcb : c ≠ b := fun h ↦ hc_not_bd (h ▸ mem_lt_l L b d_pt)
  have hed : e ≠ d_pt := fun h ↦ he_not_bd (h ▸ mem_lt_r L b d_pt)
  obtain ⟨hperp_cb, hperp_ed, hpar_cb_ed, hpar_cb_pb, hpar_ed_pb⟩ :=
    birectangular_setup hN hbd hss hb hd_ang
  set l_bd := lineThrough L b d_pt; set l_pb := perpBisector d b d_pt; set f := hM.midpoint b d_pt
  have hl_pb := hN.perpBisector_mem hbd; have hperp_pb := hN.arePerpendicular_perpBisector hbd
  have hf_btw := hM.metricBetween_midpoint hbd; have hf_pb := hM.midpoint_mem_perpBisector b d_pt
  have hf_bd := mem_lt_mid hL hf_btw
  have hg_btw := (hN.existsUnique_birectangular_perpBisector_inter hbd hss hb hd_ang).2 g hg
  have hce := (metricBetween_iff.mp hg_btw).2.2.1
  have hss_cg := sameSide_of_btw hP (lineThrough_mem hL hbd) hss hg_btw
  have hgf : g ≠ f := fun h ↦ (sameSide_iff.mp hss_cg).2.1 (h ▸ hf_bd)
  have hl_gf_pb : lineThrough L g f = l_pb := (eq_lineThrough_of_mem hL hgf hl_pb hg.1 hf_pb).symm
  have hb_not_pb := notMem_of_inter hL (lineThrough_mem hL hbd) hl_pb hperp_pb.ne.symm
    ⟨hf_bd, hf_pb⟩ (mem_lt_l L b d_pt) (metricBetween_iff.mp hf_btw).1.symm
  have hrb := hN.reflectLine_eq_of_metricBetween hl_pb hb_not_pb
    (perpFoot_of_perp hN hl_pb (metricBetween_iff.mp hf_btw).1 hf_pb
      ((lineThrough_eq_of_metricBetween hL hf_btw).1.symm ▸ hperp_pb.symm hG.ang_comm)).symm
    hf_btw (by rw [hM.dist_midpoint_left, hM.dist_midpoint_right])
  have hrd_pt : hN.reflectLine hl_pb d_pt = b := by
    have := hN.reflectLine_apply_apply hl_pb b; rwa [hrb] at this
  have hrg := hN.reflectLine_of_mem hl_pb hg.1; have hrf := hN.reflectLine_of_mem hl_pb hf_pb
  have himg_bd : hN.reflectLine hl_pb '' l_bd = l_bd := by
    rw [← hN.reflectLine_image_lineThrough hl_pb hbd, hrb, hrd_pt, lineThrough_comm]
  set c' := hN.reflectLine hl_pb c
  have hperp_c'd : ArePerpendicular L ang (lineThrough L c' d_pt) l_bd := by
    have h1 := (hN.arePerpendicular_reflectLine_iff hl_pb).mpr hperp_cb
    rwa [← hN.reflectLine_image_lineThrough hl_pb hcb, hrb, himg_bd] at h1
  have hc'_ed : c' ∈ lineThrough L e d_pt :=
    perp_eq_of_mem hG (lineThrough_mem hL hbd) (mem_lt_r L b d_pt) (mem_lt_r L c' d_pt)
      (mem_lt_r L e d_pt) hperp_c'd hperp_ed ▸ mem_lt_l L c' d_pt
  have hss_c'g : SameSide L d l_bd c' g := by
    have := (hN.sameSide_reflectLine_iff hl_pb).mpr hss_cg; rwa [himg_bd, hrg] at this
  have hss_c'e := hP.sameSide_trans (lineThrough_mem hL hbd) hss_c'g
    (hP.sameSide_trans (lineThrough_mem hL hbd) (hss_cg.symm hd) hss)
  have hc'_ne_d : c' ≠ d_pt := fun h ↦ (sameSide_iff.mp hss_c'e).1 (h ▸ mem_lt_r L b d_pt)
  have hc'_ray : c' ∈ metricRay L d d_pt e := mem_ray_of_line hM hed.symm
    (lineThrough_comm L e d_pt ▸ hc'_ed) fun e' he' hmem ↦
      not_mem_opp_ray_of_sameSide hP (lineThrough_mem hL hbd) (mem_lt_r L b d_pt) he_not_bd he'
        hss_c'e hc'_ne_d hmem
  have hdc' : d d_pt c' = d c b := by
    rw [← hrb, hd.comm (hN.reflectLine hl_pb b) c', hN.dist_reflectLine hl_pb]
  have hc'_btw := hM.metricBetween_of_mem_metricRay_of_dist_lt hed.symm hc'_ray
    (hd.pos_of_ne hc'_ne_d.symm) (hdc'.symm ▸ hlt)
  have hss_bd_ce := sameSide_base_summit_of_birectangular hN hss hce hcb hed hpar_cb_ed
  have hss_fd_ce := (sameSide_of_btw hP (lineThrough_mem hL hce) (hss_bd_ce.symm hd)
    (hf_btw.symm hd)).symm hd
  have hss_c'f_ge : SameSide L d (lineThrough L g e) c' f :=
    (lineThrough_eq_of_metricBetween hL hg_btw).2.symm ▸ hP.sameSide_trans (lineThrough_mem hL hce)
      (hP.sameSide_of_metricBetween_mem_line (lineThrough_mem hL hce) (mem_lt_r L c e)
        (sameSide_iff.mp hss_bd_ce).2.1 (hc'_btw.symm hd)) (hss_fd_ce.symm hd)
  have hss_c'e_gf : SameSide L d (lineThrough L g f) c' e :=
    hl_gf_pb.symm ▸ sameSide_of_areDisjointParallel hM (areDisjointParallel_symm hpar_ed_pb)
      hc'_ed (mem_lt_l L e d_pt)
  have hlt_ang := (hG.mem_angleInterior_iff_ang_lt
    (not_col_of_notMem hL hgf (sameSide_iff.mp hss_c'e_gf).2.1) hss_c'e_gf
    (sameSide_iff.mp hss_c'f_ge).1).mp (mem_angleInterior_iff.mpr ⟨hss_c'e_gf, hss_c'f_ge⟩)
  have hnc_cgf : ¬ AreCollinear L c g f := fun hcol ↦
    Set.disjoint_left.mp (areDisjointParallel_iff.mp hpar_cb_pb).2.2.2 (mem_lt_l L c b)
      (hl_gf_pb ▸ (areCollinear_iff_mem_lineThrough hL hgf c).mp hcol.rot)
  have hang_c' : ang f g c' = ang c g f := by
    have := hN.ang_reflectLine hl_pb hnc_cgf; rw [hrg, hrf] at this; rw [hG.ang_comm, this]
  linarith [birectangular_supp hN hbd hss hb hd_ang hg]

private lemma birectangular_perpBisector_eq_imp (hN : IsNeutralGeometry L d ang) {c b d_pt e g : P}
    (hbd : b ≠ d_pt) (hss : SameSide L d (lineThrough L b d_pt) c e)
    (hb : ang c b d_pt = Real.pi / 2) (hd_ang : ang e d_pt b = Real.pi / 2)
    (hg : g ∈ perpBisector d b d_pt ∩ lineThrough L c e) (heq : d c b = d d_pt e) :
    ang c g (hN.1.1.1.midpoint b d_pt) = Real.pi / 2 := by
  have hG := hN.1; have hM := hN.1.1.1; have hd := hM.isDistanceFunction
  have hS := isSaccheriQuad_iff.mpr ⟨hbd, hss, hb, hd_ang, by rw [hd.comm b c, heq]⟩
  set f := hM.midpoint b d_pt; set m_sum := hM.midpoint c e
  have hpb_eq := hN.perpBisector_eq_of_arePerpendicular hbd (mem_lt_l L f m_sum)
    (hN.midline_arePerpendicular_base_of_isSaccheriQuad hS)
  have hm_btw := hM.metricBetween_midpoint (hN.summit_ne_of_isSaccheriQuad hS).symm
  have hm_ce := mem_lt_mid hM.isIncidenceGeometry hm_btw
  have hg_eq := (hN.existsUnique_birectangular_perpBisector_inter hbd hss hb hd_ang).1.unique hg
    ⟨hpb_eq.symm ▸ mem_lt_r L f m_sum, hm_ce⟩
  rw [hg_eq, hG.ang_comm]
  exact hG.ang_eq_pi_div_two_of_arePerpendicular
    (hN.midline_arePerpendicular_summit_of_isSaccheriQuad hS) ⟨mem_lt_r L f m_sum, hm_ce⟩
    ⟨mem_lt_l L f m_sum, hN.midpoints_ne_of_isSaccheriQuad hS⟩
    ⟨mem_lt_l L c e, (metricBetween_iff.mp hm_btw).1⟩

private lemma birectangular_perpBisector_gt_imp (hN : IsNeutralGeometry L d ang) {c b d_pt e g : P}
    (hbd : b ≠ d_pt) (hss : SameSide L d (lineThrough L b d_pt) c e)
    (hb : ang c b d_pt = Real.pi / 2) (hd_ang : ang e d_pt b = Real.pi / 2)
    (hg : g ∈ perpBisector d b d_pt ∩ lineThrough L c e) (hgt : d d_pt e < d c b) :
    Real.pi / 2 < ang c g (hN.1.1.1.midpoint b d_pt) := by
  have hM := hN.1.1.1; have hd := hM.isDistanceFunction
  have hlt_e := birectangular_perpBisector_lt_imp hN hbd.symm
    (lineThrough_comm L b d_pt ▸ hss.symm hd) hd_ang hb
    ⟨perpBisector_comm d b d_pt ▸ hg.1, lineThrough_comm L c e ▸ hg.2⟩
    (by rwa [hd.comm e d_pt, hd.comm b c])
  rw [hM.midpoint_comm d_pt b] at hlt_e
  have hsupp := birectangular_supp hN hbd hss hb hd_ang hg
  rw [hN.1.ang_comm (hM.midpoint b d_pt) g e] at hsupp; linarith

/-- **Birectangular Perpendicular-Bisector Test (Strict Inequality)**: $d(c, b) < d(d_{\mathrm{pt}},
e)$ iff $\mathrm{ang}(c, g, f) < \pi / 2$. -/
theorem IsNeutralGeometry.birectangular_perpBisector_lt_iff (hN : IsNeutralGeometry L d ang)
    {c b d_pt e g : P} (hbd : b ≠ d_pt) (hss : SameSide L d (lineThrough L b d_pt) c e)
    (hb : ang c b d_pt = Real.pi / 2) (hd_ang : ang e d_pt b = Real.pi / 2)
    (hg : g ∈ perpBisector d b d_pt ∩ lineThrough L c e) :
    d c b < d d_pt e ↔ ang c g (hN.1.1.1.midpoint b d_pt) < Real.pi / 2 :=
  ⟨birectangular_perpBisector_lt_imp hN hbd hss hb hd_ang hg, fun hang ↦
    (lt_trichotomy (d c b) (d d_pt e)).elim id fun h ↦ h.elim
      (fun heq ↦ by linarith [birectangular_perpBisector_eq_imp hN hbd hss hb hd_ang hg heq])
      (fun hgt ↦ by linarith [birectangular_perpBisector_gt_imp hN hbd hss hb hd_ang hg hgt])⟩

/-- **Birectangular Perpendicular-Bisector Test (Equality)**: $d(c, b) = d(d_{\mathrm{pt}}, e)$
iff $\mathrm{ang}(c, g, f) = \pi / 2$. -/
theorem IsNeutralGeometry.birectangular_perpBisector_eq_iff (hN : IsNeutralGeometry L d ang)
    {c b d_pt e g : P} (hbd : b ≠ d_pt) (hss : SameSide L d (lineThrough L b d_pt) c e)
    (hb : ang c b d_pt = Real.pi / 2) (hd_ang : ang e d_pt b = Real.pi / 2)
    (hg : g ∈ perpBisector d b d_pt ∩ lineThrough L c e) :
    d c b = d d_pt e ↔ ang c g (hN.1.1.1.midpoint b d_pt) = Real.pi / 2 :=
  ⟨birectangular_perpBisector_eq_imp hN hbd hss hb hd_ang hg, fun hang ↦
    (lt_trichotomy (d c b) (d d_pt e)).elim
      (fun hlt ↦ by linarith [birectangular_perpBisector_lt_imp hN hbd hss hb hd_ang hg hlt])
      fun h ↦ h.elim id fun hgt ↦
        by linarith [birectangular_perpBisector_gt_imp hN hbd hss hb hd_ang hg hgt]⟩

/-- **Birectangular Perpendicular-Bisector Test (Reverse Strict Inequality)**:
$d(d_{\mathrm{pt}}, e) < d(c, b)$ iff $\pi / 2 < \mathrm{ang}(c, g, f)$. -/
theorem IsNeutralGeometry.birectangular_perpBisector_gt_iff (hN : IsNeutralGeometry L d ang)
    {c b d_pt e g : P} (hbd : b ≠ d_pt) (hss : SameSide L d (lineThrough L b d_pt) c e)
    (hb : ang c b d_pt = Real.pi / 2) (hd_ang : ang e d_pt b = Real.pi / 2)
    (hg : g ∈ perpBisector d b d_pt ∩ lineThrough L c e) :
    d d_pt e < d c b ↔ Real.pi / 2 < ang c g (hN.1.1.1.midpoint b d_pt) :=
  ⟨birectangular_perpBisector_gt_imp hN hbd hss hb hd_ang hg, fun hang ↦
    (lt_trichotomy (d c b) (d d_pt e)).elim
      (fun hlt ↦ by linarith [birectangular_perpBisector_lt_imp hN hbd hss hb hd_ang hg hlt])
      fun h ↦ h.elim
        (fun heq ↦ by linarith [birectangular_perpBisector_eq_imp hN hbd hss hb hd_ang hg heq]) id⟩
end BirectangularTest

section AngleOfParallelism
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
/-- The synthetic *angle of parallelism* at $p$ relative to $l$ with foot $f$:
$\sup \{\mathrm{ang}(a, p, f) \mid a \in l \setminus \{f\}\}$. -/
@[expose] noncomputable def angleOfParallelism (ang : P → P → P → ℝ) (l : Set P) (p f : P) : ℝ :=
  sSup {θ : ℝ | ∃ a ∈ l, a ≠ f ∧ θ = ang a p f}

/-- Definitional unfolding of `BirkhoffGeometry.angleOfParallelism`. -/
lemma angleOfParallelism_def (ang : P → P → P → ℝ) (l : Set P) (p f : P) :
    angleOfParallelism ang l p f = sSup {θ : ℝ | ∃ a ∈ l, a ≠ f ∧ θ = ang a p f} := rfl

/-- Pullback of `BirkhoffGeometry.angleOfParallelism` along a bijection. -/
theorem angleOfParallelism_comap {P₁ P₂ : Type*} (e : P₁ ≃ P₂) (ang₂ : P₂ → P₂ → P₂ → ℝ)
    (l : Set P₁) (p f : P₁) :
    angleOfParallelism (comapAngle e ang₂) l p f =
      angleOfParallelism ang₂ (e '' l) (e p) (e f) := by
  rw [angleOfParallelism_def, angleOfParallelism_def]; congr 1; ext θ
  simp only [Set.mem_ofPred_eq, comapAngle_apply]
  exact ⟨fun ⟨a, ha, haf, hθ⟩ ↦ ⟨e a, ⟨a, ha, rfl⟩, fun h ↦ haf (e.injective h), hθ⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, haf, hθ⟩ ↦ ⟨a, ha, fun h ↦ haf (congrArg e h), hθ⟩⟩

private lemma ang_lt_pi_div_two_of_mem_line (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) {p a : P} (hp : p ∉ l) (ha : a ∈ l) (haf : a ≠ hN.perpFoot hl p) :
    0 < ang a p (hN.perpFoot hl p) ∧ ang a p (hN.perpFoot hl p) < Real.pi / 2 := by
  have hG := hN.1; have hL := hN.1.1.1.isIncidenceGeometry
  set f := hN.perpFoot hl p; have hf := hN.perpFoot_mem hl p
  have hnc : ¬ AreCollinear L a p f := fun hcol ↦
    not_col_of_notMem hL haf ((eq_lineThrough_of_mem hL haf hl ha hf) ▸ hp) hcol.perm₂₃
  have hrt := hG.ang_eq_pi_div_two_of_arePerpendicular
    (hN.arePerpendicular_lineThrough_perpFoot hl hp) ⟨mem_lt_r L p f, hf⟩
    ⟨mem_lt_l L p f, ne_perpFoot hN hl hp⟩ ⟨ha, haf⟩
  refine ⟨hG.ang_pos_of_not_areCollinear (fun h ↦ hnc h.perm₁₂), ?_⟩
  have hsum := hN.ang_add_ang_lt_pi hnc; rw [hG.ang_comm a f p] at hsum; linarith

/-- In any neutral geometry, for $l \in L$ and $p \notin l$, the synthetic angle of parallelism is
strictly positive. -/
theorem IsNeutralGeometry.angleOfParallelism_pos (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) {p : P} (hp : p ∉ l) :
    0 < angleOfParallelism ang l p (hN.perpFoot hl p) := by
  set f := hN.perpFoot hl p; obtain ⟨a, ha, haf⟩ := exists_mem_line_sdiff hN.1.1.1 hl f
  exact (ang_lt_pi_div_two_of_mem_line hN hl hp ha haf).1.trans_le (le_csSup
    ⟨Real.pi / 2, fun _ ⟨b, hb, hbf, hθ⟩ ↦
      hθ ▸ (ang_lt_pi_div_two_of_mem_line hN hl hp hb hbf).2.le⟩ ⟨a, ha, haf, rfl⟩)

/-- In any neutral geometry, for $l \in L$ and $p \notin l$, the synthetic angle of parallelism is
at most $\pi / 2$. -/
theorem IsNeutralGeometry.angleOfParallelism_le_pi_div_two (hN : IsNeutralGeometry L d ang)
    {l : Set P} (hl : l ∈ L) {p : P} (hp : p ∉ l) :
    angleOfParallelism ang l p (hN.perpFoot hl p) ≤ Real.pi / 2 := by
  set f := hN.perpFoot hl p; obtain ⟨a, ha, haf⟩ := exists_mem_line_sdiff hN.1.1.1 hl f
  exact csSup_le ⟨ang a p f, a, ha, haf, rfl⟩
    fun _ ⟨b, hb, hbf, hθ⟩ ↦ hθ ▸ (ang_lt_pi_div_two_of_mem_line hN hl hp hb hbf).2.le

private lemma angleOfParallelism_lt_pi_div_two_of_not_playfair (hN : IsNeutralGeometry L d ang)
    {l : Set P} (hl : l ∈ L) {p : P} (hp : p ∉ l) (hnot_playfair : ¬ SatisfiesPlayfair L) :
    angleOfParallelism ang l p (hN.perpFoot hl p) < Real.pi / 2 := by
  have hG := hN.1; have hP := hN.1.1; have hM := hN.1.1.1
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  set f := hN.perpFoot hl p; have hf := hN.perpFoot_mem hl p; have hpf := ne_perpFoot hN hl hp
  have hl_pf := lineThrough_mem hL hpf
  have hperp_pf := hN.arePerpendicular_lineThrough_perpFoot hl hp
  obtain ⟨m₀, _, huniq_m₀⟩ := hG.existsUnique_arePerpendicular_mem hl_pf (mem_lt_l L p f)
  obtain ⟨m₁, m₂, hm₁₂, hpm₁, hpm₂, hpar₁, hpar₂⟩ :=
    (isHyperbolicNeutralGeometry_iff.mpr ⟨hN, hnot_playfair⟩).exists_two_areDisjointParallel_mem
      hl hp
  obtain ⟨m, hpm, hpar_m, hm_ne⟩ : ∃ m, p ∈ m ∧ AreDisjointParallel L l m ∧ m ≠ m₀ :=
    if h1 : m₁ = m₀ then ⟨m₂, hpm₂, hpar₂, fun h2 ↦ hm₁₂ (h1.trans h2.symm)⟩
    else ⟨m₁, hpm₁, hpar₁, h1⟩
  have hm_L := (areDisjointParallel_iff.mp hpar_m).2.1
  have hdisj_m := (areDisjointParallel_iff.mp hpar_m).2.2.2
  obtain ⟨q₀, hq₀m, hq₀p⟩ := exists_mem_line_sdiff hM hm_L p
  have hnot_pf : ∀ {u : P}, u ∈ m → u ≠ p → u ∉ lineThrough L p f := fun {u} hum hup hu_pf ↦
    Set.disjoint_left.mp hdisj_m hf ((eq_lineThrough_of_mem hL hup hm_L hum hpm) ▸
      (eq_lineThrough_of_mem hL hup hl_pf hu_pf (mem_lt_l L p f)).symm ▸ mem_lt_r L p f)
  have hq₀_not_pf := hnot_pf hq₀m hq₀p
  have hq₀_ne_rt : ang q₀ p f ≠ Real.pi / 2 := fun hrt ↦ hm_ne <| huniq_m₀ m
    ⟨hpm, (eq_lineThrough_of_mem hL hq₀p hm_L hq₀m hpm).symm ▸
      (perp_of_ang hL hpf hq₀_not_pf hrt).symm hG.ang_comm⟩
  obtain ⟨q, hqm, hqp, hq_not_pf, hq_lt⟩ :
      ∃ q, q ∈ m ∧ q ≠ p ∧ q ∉ lineThrough L p f ∧ ang q p f < Real.pi / 2 := by
    rcases lt_or_gt_of_ne hq₀_ne_rt with hlt | hgt
    · exact ⟨q₀, hq₀m, hq₀p, hq₀_not_pf, hlt⟩
    · obtain ⟨q₁, hq₁_ext⟩ := hM.exists_metricBetween_ext hq₀p
      have hq₁p := (metricBetween_iff.mp hq₁_ext).2.1.symm
      have hq₁m : q₁ ∈ m := (eq_lineThrough_of_mem hL hq₀p hm_L hq₀m hpm).symm ▸
        (areCollinear_iff_mem_lineThrough hL hq₀p q₁).mp (metricBetween_iff.mp hq₁_ext).2.2.2.1
      have hsupp := ang_supp hG hq₁_ext fun hfm ↦ Set.disjoint_left.mp hdisj_m hf
        ((eq_lineThrough_of_mem hL (metricBetween_iff.mp hq₁_ext).2.2.1 hm_L hq₀m hq₁m) ▸ hfm)
      rw [hG.ang_comm f p q₁] at hsupp; exact ⟨q₁, hq₁m, hq₁p, hnot_pf hq₁m hq₁p, by linarith⟩
  have hm_eq := (eq_lineThrough_of_mem hL hqp.symm hm_L hpm hqm).symm
  have hbound_same : ∀ a ∈ l, a ≠ f → SameSide L d (lineThrough L p f) a q →
      ang a p f ≤ ang q p f := fun a ha _ hss_aq ↦ by
    by_contra hgt; push Not at hgt
    have hnc_pfa := not_col_of_notMem hL hpf (sameSide_iff.mp hss_aq).1
    have hpa : p ≠ a := fun h ↦ hp (h ▸ ha)
    have hq_not_pa : q ∉ lineThrough L p a := fun hq_pa ↦ Set.disjoint_left.mp hdisj_m ha
      (hm_eq ▸ (eq_lineThrough_of_mem hL hqp.symm (lineThrough_mem hL hpa) (mem_lt_l L p a) hq_pa) ▸
        mem_lt_r L p a)
    obtain ⟨x, ⟨hx_seg, hx_ray⟩, _⟩ :=
      hP.existsUnique_inter_openMetricSegment_of_mem_angleInterior hnc_pfa
        ((hG.mem_angleInterior_iff_ang_lt hnc_pfa (hss_aq.symm hd) hq_not_pa).mpr
          (by rwa [hG.ang_comm f p q, hG.ang_comm f p a]))
    exact Set.disjoint_left.mp hdisj_m
      (metricSegment_subset_of_mem hL hl hf ha (openMetricSegment_subset_metricSegment f a hx_seg))
      (hm_eq ▸ metricRay_subset_of_mem hL (lineThrough_mem hL hqp.symm) (mem_lt_l L p q)
        (mem_lt_r L p q) hqp.symm hx_ray.1)
  have hbound : ∀ a ∈ l, a ≠ f → ang a p f ≤ ang q p f := fun a ha haf ↦ by
    have ha_not_pf := notMem_of_inter hL hl hl_pf hperp_pf.ne.symm ⟨hf, mem_lt_r L p f⟩ ha haf.symm
    by_cases hss_aq : SameSide L d (lineThrough L p f) a q
    · exact hbound_same a ha haf hss_aq
    · have hss_ra_q := hP.sameSide_of_oppositeSide_of_oppositeSide hl_pf
        ((hN.reflectLine_oppositeSide hl_pf ha_not_pf).symm hd)
        ((hP.oppositeSide_iff_not_sameSide hl_pf ha_not_pf hq_not_pf).mpr hss_aq)
      have hrf := hN.reflectLine_of_mem hl_pf (mem_lt_r L p f)
      have hra_l : hN.reflectLine hl_pf a ∈ l := by
        have hperp_rl := (hN.arePerpendicular_reflectLine_iff hl_pf).mpr hperp_pf
        rw [hN.reflectLine_image_self hl_pf] at hperp_rl
        have hl_eq : hN.reflectLine hl_pf '' l = l :=
          perp_eq_of_mem hG hl_pf (mem_lt_r L p f) ⟨f, hf, hrf⟩ hf
            (hperp_rl.symm hG.ang_comm) (hperp_pf.symm hG.ang_comm)
        have ha_img : hN.reflectLine hl_pf a ∈ hN.reflectLine hl_pf '' l := ⟨a, ha, rfl⟩
        rwa [hl_eq] at ha_img
      have hang_eq : ang (hN.reflectLine hl_pf a) p f = ang a p f := by
        have := hN.ang_reflectLine hl_pf fun hcol ↦ not_col_of_notMem hL hpf ha_not_pf hcol.rot
        rwa [hN.reflectLine_of_mem hl_pf (mem_lt_l L p f), hrf] at this
      exact hang_eq ▸ hbound_same _ hra_l
        (fun h ↦ haf ((hN.reflectLine hl_pf).injective (h.trans hrf.symm))) hss_ra_q
  obtain ⟨a₀, ha₀, ha₀f⟩ := exists_mem_line_sdiff hM hl f
  have hsup_le : angleOfParallelism ang l p f ≤ ang q p f :=
    csSup_le ⟨ang a₀ p f, a₀, ha₀, ha₀f, rfl⟩ fun _ ⟨a, ha, haf, hθ⟩ ↦ hθ ▸ hbound a ha haf
  exact hsup_le.trans_lt hq_lt

/-- **Characterization of Playfair's Postulate via the Angle of Parallelism**: in any neutral
geometry, for $l \in L$ and $p \notin l$, `angleOfParallelism ang l p (hN.perpFoot hl p) = π / 2`
if and only if Playfair's parallel postulate holds. -/
theorem IsNeutralGeometry.angleOfParallelism_eq_pi_div_two_iff (hN : IsNeutralGeometry L d ang)
    {l : Set P} (hl : l ∈ L) {p : P} (hp : p ∉ l) :
    angleOfParallelism ang l p (hN.perpFoot hl p) = Real.pi / 2 ↔ SatisfiesPlayfair L := by
  refine ⟨fun hpi ↦ by_contra fun hnp ↦
    (angleOfParallelism_lt_pi_div_two_of_not_playfair hN hl hp hnp).ne hpi, fun hplay ↦ ?_⟩
  have hG := hN.1; have hP := hN.1.1; have hM := hN.1.1.1; have hL := hM.isIncidenceGeometry
  set f := hN.perpFoot hl p; have hpf := ne_perpFoot hN hl hp; have hl_pf := lineThrough_mem hL hpf
  obtain ⟨m₀, ⟨hpm₀, hperp_m₀⟩, _⟩ := hG.existsUnique_arePerpendicular_mem hl_pf (mem_lt_l L p f)
  have hpar_m₀ := hN.areDisjointParallel_of_arePerpendicular (fun (heq : l = m₀) ↦ hp (heq ▸ hpm₀))
    ((hN.arePerpendicular_lineThrough_perpFoot hl hp).symm hG.ang_comm) (hperp_m₀.symm hG.ang_comm)
  obtain ⟨h₁, h₂, hh⟩ := hP.satisfiesPlaneSeparation (lineThrough L p f) hl_pf
  apply le_antisymm (hN.angleOfParallelism_le_pi_div_two hl hp)
  by_contra hlt; push Not at hlt
  set θ := max (Real.pi / 4) ((angleOfParallelism ang l p f + Real.pi / 2) / 2)
  have hθ_lt : θ < Real.pi / 2 := max_lt (by linarith [Real.pi_pos]) (by linarith)
  have hθ_gt : angleOfParallelism ang l p f < θ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨q, hq₁, hang_q⟩ := ((hasProtractorRayLaws_iff.mp
    (isProtractorGeometry_iff.mp hG).2.1).2.2.2 p f hpf h₁ h₂ hh).1 θ
    ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _), hθ_lt.trans (by linarith [Real.pi_pos])⟩
  have hq_not_pf := hh.notMem_line_left hq₁
  have hpq : p ≠ q := fun h ↦ hq_not_pf (h ▸ mem_lt_l L p f)
  have hnot_disj : ¬ Disjoint l (lineThrough L p q) := fun hdisj ↦ by
    have hm_eq := satisfiesPlayfair_iff.mp hplay l hl p hp (lineThrough L p q) m₀
      (mem_lt_l L p q) hpm₀ (areDisjointParallel_iff.mpr ⟨hl, lineThrough_mem hL hpq,
        fun heq ↦ hp (heq ▸ mem_lt_l L p q), hdisj⟩) hpar_m₀
    have hrt := hG.ang_eq_pi_div_two_of_arePerpendicular (hm_eq ▸ hperp_m₀.symm hG.ang_comm)
      ⟨mem_lt_l L p q, mem_lt_l L p f⟩ ⟨mem_lt_r L p q, hpq.symm⟩ ⟨mem_lt_r L p f, hpf.symm⟩
    rw [hG.ang_comm] at hrt; linarith
  obtain ⟨a, ha_l, ha_pq⟩ := Set.not_disjoint_iff.mp hnot_disj
  have hf_not_pq : f ∉ lineThrough L p q := fun hfpq ↦
    hq_not_pf ((eq_lineThrough_of_mem hL hpf (lineThrough_mem hL hpq) (mem_lt_l L p q) hfpq) ▸
      mem_lt_r L p q)
  have haf : a ≠ f := fun h ↦ hf_not_pq (h ▸ ha_pq)
  have hpa : p ≠ a := fun h ↦ hp (h.symm ▸ ha_l)
  have ha_ray : a ∈ metricRay L d p q \ {p} := ⟨mem_ray_of_line hM hpq ha_pq fun q' hq' ha_q' ↦ by
    have hang_aq' := hG.ang_eq_of_mem_metricRay hpf (metricBetween_iff.mp hq').2.1
      (right_mem_metricRay_sdiff hpf) ⟨ha_q', hpa.symm⟩
    have hsupp := ang_supp hG hq' fun hf_qq' ↦ hf_not_pq
      ((lineThrough_eq_of_metricBetween_mid hL hq').2 ▸
        (lineThrough_eq_of_metricBetween_mid hL hq').1.symm ▸ hf_qq')
    rw [hG.ang_comm q p f, hang_q, hang_aq', hG.ang_comm f p a] at hsupp
    linarith [(ang_lt_pi_div_two_of_mem_line hN hl hp ha_l haf).2], hpa.symm⟩
  have hang_a : ang a p f = θ := by
    rw [hG.ang_comm, ← hG.ang_eq_of_mem_metricRay hpf hpq (right_mem_metricRay_sdiff hpf) ha_ray,
      hang_q]
  have hle_sup : θ ≤ angleOfParallelism ang l p f := le_csSup
    ⟨Real.pi / 2, fun _ ⟨b, hb, hbf, hr⟩ ↦
      hr ▸ (ang_lt_pi_div_two_of_mem_line hN hl hp hb hbf).2.le⟩ ⟨a, ha_l, haf, hang_a.symm⟩
  linarith
end AngleOfParallelism

section HyperboloidBridge
open TauCeti TauCeti.Hyperboloid Filter
open scoped Topology
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "H₂" => TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))
/-- **Hyperbolic Lobachevsky Bridge**: on the Lorentzian hyperboloid plane `H₂`, for every
geodesic `l ∈ hyperboloidPlaneLines` and every `p ∉ l`, the synthetic angle of parallelism at `p`
equals `TauCeti.lobachevskyAngle (hyperboloidDist p f)`. -/
theorem angleOfParallelism_hyperboloidPlane_eq_lobachevskyAngle {l : Set H₂}
    (hl : l ∈ hyperboloidPlaneLines) {p : H₂} (hp : p ∉ l) :
    angleOfParallelism hyperboloidPlaneAngle l p
        (isNeutralGeometry_hyperboloidPlane.perpFoot hl p) =
      TauCeti.lobachevskyAngle
        (hyperboloidDist p (isNeutralGeometry_hyperboloidPlane.perpFoot hl p)) := by
  obtain ⟨n, hn, rfl⟩ := mem_hyperboloidPlaneLines_iff.mp hl
  set hN := isNeutralGeometry_hyperboloidPlane; set f := hN.perpFoot hl p
  have hf_l := hN.perpFoot_mem hl p; have hpf := ne_perpFoot hN hl hp
  obtain ⟨hv_mem, hv_unit⟩ := lorentzCross_mem_tangent_and_unit hn hf_l
  set v : tangent f := ⟨lorentzCross (f : ℝ × E₂) n, hv_mem⟩
  have hv : lorentzForm (v : ℝ × E₂) v = 1 := hv_unit
  have hparam := hyperboloidGeodesic_eq_param_set hn hf_l
  have hmem_perp : ∀ s : ℝ, perpGeodesicPoint f v hv s ∈ hyperboloidGeodesic n := fun s ↦
    hparam ▸ ⟨s, coe_perpGeodesicPoint f v hv s⟩
  have horth : lorentzForm (tangentProjection f p : ℝ × E₂) v = 0 := by
    have ha1_ne := perpGeodesicPoint_ne_self (p := f) hv one_ne_zero
    have hpyth := (hyperboloidAngle_eq_pi_div_two_iff hpf ha1_ne).mp
      (hN.1.ang_eq_pi_div_two_of_arePerpendicular (hN.arePerpendicular_lineThrough_perpFoot hl hp)
        ⟨mem_lt_r _ p f, hf_l⟩ ⟨mem_lt_l _ p f, hpf⟩ ⟨hmem_perp 1, ha1_ne⟩)
    rw [cosh_hyperboloidDist, cosh_hyperboloidDist, hyperboloidDist_perpGeodesicPoint,
      abs_of_pos one_pos, coe_perpGeodesicPoint] at hpyth
    simp only [map_add, map_smul, smul_eq_mul] at hpyth
    rw [lorentzForm_comm (f : ℝ × E₂) p] at hpyth
    rw [lorentzForm_tangentProjection,
      (mul_eq_zero.mp (by linarith : Real.sinh 1 * lorentzForm (p : ℝ × E₂) v = 0)).resolve_left
        (Real.sinh_pos_iff.mpr one_pos).ne']
  set S := {θ : ℝ | ∃ a ∈ hyperboloidGeodesic n, a ≠ f ∧ θ = hyperboloidPlaneAngle a p f}
  have hS_ne : S.Nonempty := ⟨hyperboloidPlaneAngle (perpGeodesicPoint f v hv 1) p f,
    perpGeodesicPoint f v hv 1, hmem_perp 1, perpGeodesicPoint_ne_self hv one_ne_zero, rfl⟩
  have hupper : ∀ θ ∈ S, θ ≤ lobachevskyAngle (hyperboloidDist p f) := by
    rintro _ ⟨a, ha, haf, rfl⟩; rw [hparam] at ha; obtain ⟨s, hs⟩ := ha
    have ha_eq : a = perpGeodesicPoint f v hv s :=
      Subtype.ext (hs.trans (coe_perpGeodesicPoint f v hv s).symm)
    have hs_ne : s ≠ 0 := fun h0 ↦ haf (by rw [ha_eq, h0, perpGeodesicPoint_zero])
    rw [hyperboloidPlaneAngle_apply, hyperboloidAngle_comm, ha_eq, hyperboloidDist_comm p f]
    rcases lt_or_gt_of_ne hs_ne with hneg | hpos
    · have hv_neg : lorentzForm ((-v : tangent f) : ℝ × E₂) (-v : tangent f) = 1 := by
        rw [Submodule.coe_neg, lorentzForm_apply, Prod.fst_neg, Prod.snd_neg, inner_neg_left,
          inner_neg_right, neg_neg, neg_mul_neg, ← lorentzForm_apply]; exact hv
      have horth_neg : lorentzForm (tangentProjection f p : ℝ × E₂) (-v : tangent f) = 0 := by
        simp only [Submodule.coe_neg, map_neg, horth, neg_zero]
      have hpt_eq : perpGeodesicPoint f v hv s = perpGeodesicPoint f (-v) hv_neg (-s) :=
        Subtype.ext (by simp only [coe_perpGeodesicPoint, Real.cosh_neg, Real.sinh_neg,
          Submodule.coe_neg, smul_neg, neg_smul, neg_neg])
      rw [hpt_eq]
      exact (hyperboloidAngle_perpGeodesicPoint_lt_lobachevskyAngle hpf hv_neg horth_neg
        (neg_pos.mpr hneg)).le
    · exact (hyperboloidAngle_perpGeodesicPoint_lt_lobachevskyAngle hpf hv horth hpos).le
  refine le_antisymm (csSup_le hS_ne hupper) ?_
  have htend := tendsto_hyperboloidAngle_perpGeodesicPoint hpf hv horth
  rw [hyperboloidDist_comm f p] at htend; refine le_of_tendsto htend ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact le_csSup ⟨lobachevskyAngle (hyperboloidDist p f), hupper⟩
    ⟨perpGeodesicPoint f v hv t, hmem_perp t, perpGeodesicPoint_ne_self hv ht.ne',
      by rw [hyperboloidPlaneAngle_apply, hyperboloidAngle_comm]⟩
end HyperboloidBridge

section Witnesses
open TauCeti TauCeti.Hyperboloid
local notation "H₂" => TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))
/-- Positive witness for `BirkhoffGeometry.perpBisector` on the Euclidean plane. -/
theorem mem_perpBisector_euclideanPlane_witness :
    ((0 : ℝ), (1 : ℝ)) ∈ perpBisector euclideanPlaneDist (-1, 0) (1, 0) := by
  rw [mem_perpBisector_iff, euclideanPlaneDist_apply, euclideanPlaneDist_apply]; congr 1; norm_num

/-- Negative witness for `BirkhoffGeometry.perpBisector` on the Euclidean plane. -/
theorem notMem_perpBisector_euclideanPlane_witness :
    ((1 : ℝ), (0 : ℝ)) ∉ perpBisector euclideanPlaneDist (-1, 0) (1, 0) := by
  rw [mem_perpBisector_iff, euclideanPlaneDist_apply, euclideanPlaneDist_apply]; norm_num

/-- Concrete evaluation witness for `reflectLine` on the Euclidean plane. -/
theorem reflectLine_euclideanPlane_witness :
    isNeutralGeometry_euclideanPlane.reflectLine xAxis_mem_euclideanPlaneLines (0, 1) = (0, -1) ∧
      isNeutralGeometry_euclideanPlane.reflectLine xAxis_mem_euclideanPlaneLines (1, 0) =
        (1, 0) := by
  refine ⟨?_, isNeutralGeometry_euclideanPlane.reflectLine_of_mem xAxis_mem_euclideanPlaneLines rfl⟩
  have hfoot := (isNeutralGeometry_euclideanPlane.perpFoot_unique xAxis_mem_euclideanPlaneLines
    isPerpFoot_euclideanPlane_witness).symm
  have hbtw : MetricBetween euclideanPlaneLines euclideanPlaneDist (0, 1) (0, 0) (0, -1) :=
    metricBetween_euclideanPlane_iff.mpr
      ⟨by norm_num, (1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩, by ext <;> norm_num⟩
  exact isNeutralGeometry_euclideanPlane.reflectLine_eq_of_metricBetween
    xAxis_mem_euclideanPlaneLines (by norm_num [Set.mem_ofPred_eq]) hfoot.symm hbtw
    (by rw [euclideanPlaneDist_apply, euclideanPlaneDist_apply]; congr 1; norm_num)

/-- Concrete Euclidean witness for `BirkhoffGeometry.angleOfParallelism`. -/
theorem angleOfParallelism_euclideanPlane_witness :
    angleOfParallelism euclideanPlaneAngle {p : ℝ × ℝ | p.2 = 0} (0, 1)
      (isNeutralGeometry_euclideanPlane.perpFoot xAxis_mem_euclideanPlaneLines (0, 1)) =
      Real.pi / 2 :=
  (isNeutralGeometry_euclideanPlane.angleOfParallelism_eq_pi_div_two_iff
    xAxis_mem_euclideanPlaneLines (by norm_num [Set.mem_ofPred_eq])).mpr
    satisfiesPlayfair_euclideanPlane

/-- Concrete hyperbolic witness for `BirkhoffGeometry.angleOfParallelism` on $\mathcal{H}^2$. -/
theorem angleOfParallelism_hyperboloidPlane_witness :
    ∃ (l : Set H₂) (hl : l ∈ hyperboloidPlaneLines) (p : H₂), p ∉ l ∧
      angleOfParallelism hyperboloidPlaneAngle l p
          (isNeutralGeometry_hyperboloidPlane.perpFoot hl p) =
        TauCeti.lobachevskyAngle
          (hyperboloidDist p (isNeutralGeometry_hyperboloidPlane.perpFoot hl p)) ∧
      angleOfParallelism hyperboloidPlaneAngle l p
          (isNeutralGeometry_hyperboloidPlane.perpFoot hl p) < Real.pi / 2 := by
  obtain ⟨l, hl, p, hp, _⟩ := exists_two_disjointParallels_hyperboloidPlane
  have heq := angleOfParallelism_hyperboloidPlane_eq_lobachevskyAngle hl hp
  exact ⟨l, hl, p, hp, heq, heq ▸ TauCeti.lobachevskyAngle_lt_pi_div_two
    (isDistanceFunction_hyperboloidDist.pos_of_ne
      (ne_perpFoot isNeutralGeometry_hyperboloidPlane hl hp))⟩
end Witnesses

end BirkhoffGeometry
