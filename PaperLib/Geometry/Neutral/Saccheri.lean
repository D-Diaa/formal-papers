module

public import PaperLib.Geometry.Neutral.ExteriorAngle

/-!
# Angular Defect, the Saccheri–Legendre Theorem, and Saccheri and Lambert Quadrilaterals

Triangle angle sums, angular defect, Saccheri quadrilaterals, Lambert quadrilaterals, and
rectangles in `namespace BirkhoffGeometry`, with defect additivity, the Saccheri–Legendre theorem,
metric, angular, and midline properties of Saccheri and Lambert quadrilaterals and rectangles,
bijective pullback transfers, and Euclidean plane witnesses.

## Main declarations

- `BirkhoffGeometry.triangleAngleSum`, `BirkhoffGeometry.angularDefect`,
  `BirkhoffGeometry.IsSaccheriQuad`, `BirkhoffGeometry.IsLambertQuad`,
  `BirkhoffGeometry.IsRectangle`: triangle angle sum, angular defect, and classical quadrilaterals.
- `BirkhoffGeometry.IsProtractorGeometry.angularDefect_split`,
  `BirkhoffGeometry.IsNeutralGeometry.triangleAngleSum_le_pi`,
  `BirkhoffGeometry.IsNeutralGeometry.angularDefect_nonneg`: defect additivity and the
  Saccheri–Legendre theorem.
- `BirkhoffGeometry.IsNeutralGeometry.summit_ne_of_isSaccheriQuad`,
  `BirkhoffGeometry.IsNeutralGeometry.diag_dist_eq_of_isSaccheriQuad`,
  `BirkhoffGeometry.IsNeutralGeometry.summit_ang_eq_of_isSaccheriQuad`,
  `BirkhoffGeometry.IsNeutralGeometry.midline_arePerpendicular_base_of_isSaccheriQuad`,
  `BirkhoffGeometry.IsNeutralGeometry.midline_arePerpendicular_summit_of_isSaccheriQuad`,
  `BirkhoffGeometry.IsNeutralGeometry.summit_ang_le_pi_div_two_of_isSaccheriQuad`: properties of
  Saccheri quadrilaterals.
- `BirkhoffGeometry.IsNeutralGeometry.ang_le_pi_div_two_of_isLambertQuad`,
  `BirkhoffGeometry.IsNeutralGeometry.opposite_sides_eq_of_isRectangle`: properties of Lambert
  quadrilaterals and rectangles.
-/

@[expose] public section

namespace BirkhoffGeometry

section Definitions
variable {P : Type*}
/-- The *triangle angle sum* $\sigma(a, b, c) = \mathrm{ang}(b, a, c) + \mathrm{ang}(a, b, c) +
\mathrm{ang}(a, c, b)$ of $(a, b, c)$. -/
def triangleAngleSum (ang : P → P → P → ℝ) (a b c : P) : ℝ := ang b a c + ang a b c + ang a c b

/-- Evaluation of `BirkhoffGeometry.triangleAngleSum` as the sum of the three vertex angles. -/
@[simp, grind =] lemma triangleAngleSum_apply (ang : P → P → P → ℝ) (a b c : P) :
    triangleAngleSum ang a b c = ang b a c + ang a b c + ang a c b := rfl

/-- The *angular defect* $\delta(a, b, c) = \pi - \sigma(a, b, c)$ of $(a, b, c)$. -/
noncomputable def angularDefect (ang : P → P → P → ℝ) (a b c : P) : ℝ :=
  Real.pi - triangleAngleSum ang a b c

/-- Definitional unfolding of `BirkhoffGeometry.angularDefect` via `triangleAngleSum`. -/
lemma angularDefect_def (ang : P → P → P → ℝ) (a b c : P) :
    angularDefect ang a b c = Real.pi - triangleAngleSum ang a b c := rfl

/-- Evaluation of `BirkhoffGeometry.angularDefect` as $\pi$ minus the sum of the three angles. -/
@[simp, grind =] lemma angularDefect_apply (ang : P → P → P → ℝ) (a b c : P) :
    angularDefect ang a b c = Real.pi - (ang b a c + ang a b c + ang a c b) := rfl

/-- The angular defect vanishes if and only if the triangle angle sum equals $\pi$. -/
theorem angularDefect_eq_zero_iff {ang : P → P → P → ℝ} {a b c : P} :
    angularDefect ang a b c = 0 ↔ triangleAngleSum ang a b c = Real.pi := by
  rw [angularDefect_def, sub_eq_zero, eq_comm]

/-- An ordered quadruple $(a, b, c, d_{\mathrm{pt}})$ is a *Saccheri quadrilateral* if $a \neq b$,
$d_{\mathrm{pt}}$ and $c$ lie on the same side of $\overleftrightarrow{ab}$,
$\mathrm{ang}(d_{\mathrm{pt}}, a, b) = \mathrm{ang}(c, b, a) = \pi / 2$, and
$d(a, d_{\mathrm{pt}}) = d(b, c)$. -/
def IsSaccheriQuad (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) (a b c d_pt : P) :
    Prop :=
  a ≠ b ∧ SameSide L d (lineThrough L a b) d_pt c ∧
    ang d_pt a b = Real.pi / 2 ∧ ang c b a = Real.pi / 2 ∧ d a d_pt = d b c

/-- Definitional unfolding of `BirkhoffGeometry.IsSaccheriQuad`. -/
lemma isSaccheriQuad_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ)
    (a b c d_pt : P) : IsSaccheriQuad L d ang a b c d_pt =
      (a ≠ b ∧ SameSide L d (lineThrough L a b) d_pt c ∧
        ang d_pt a b = Real.pi / 2 ∧ ang c b a = Real.pi / 2 ∧ d a d_pt = d b c) := rfl

/-- Characterization of `BirkhoffGeometry.IsSaccheriQuad` by its base, same-side, right-angle, and
equal-leg conditions. -/
@[simp, grind =] lemma isSaccheriQuad_iff {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} {a b c d_pt : P} : IsSaccheriQuad L d ang a b c d_pt ↔
      a ≠ b ∧ SameSide L d (lineThrough L a b) d_pt c ∧
        ang d_pt a b = Real.pi / 2 ∧ ang c b a = Real.pi / 2 ∧ d a d_pt = d b c := Iff.rfl

/-- Swapping $(a, d_{\mathrm{pt}})$ and $(b, c)$ preserves `BirkhoffGeometry.IsSaccheriQuad`
whenever $d$ is a distance function. -/
theorem IsSaccheriQuad.swap {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
    (hd : IsDistanceFunction d) {a b c d_pt : P} (hS : IsSaccheriQuad L d ang a b c d_pt) :
    IsSaccheriQuad L d ang b a d_pt c := by
  obtain ⟨hab, hss, ha, hb, hleg⟩ := isSaccheriQuad_iff.mp hS
  exact isSaccheriQuad_iff.mpr ⟨hab.symm, lineThrough_comm L a b ▸ hss.symm hd, hb, ha, hleg.symm⟩

/-- An ordered quadruple $(a, b, c, d_{\mathrm{pt}})$ is a *Lambert quadrilateral* if $a \neq b$,
$b \neq c$, $d_{\mathrm{pt}}$ and $c$ lie on the same side of $\overleftrightarrow{ab}$,
$d_{\mathrm{pt}}$ and $a$ lie on the same side of $\overleftrightarrow{bc}$, and
$\mathrm{ang}(d_{\mathrm{pt}}, a, b) = \mathrm{ang}(a, b, c) = \mathrm{ang}(b, c, d_{\mathrm{pt}}) =
\pi / 2$. -/
def IsLambertQuad (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) (a b c d_pt : P) :
    Prop :=
  a ≠ b ∧ b ≠ c ∧ SameSide L d (lineThrough L a b) d_pt c ∧
    SameSide L d (lineThrough L b c) d_pt a ∧ ang d_pt a b = Real.pi / 2 ∧
    ang a b c = Real.pi / 2 ∧ ang b c d_pt = Real.pi / 2

/-- Definitional unfolding of `BirkhoffGeometry.IsLambertQuad`. -/
lemma isLambertQuad_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ)
    (a b c d_pt : P) : IsLambertQuad L d ang a b c d_pt =
      (a ≠ b ∧ b ≠ c ∧ SameSide L d (lineThrough L a b) d_pt c ∧
        SameSide L d (lineThrough L b c) d_pt a ∧ ang d_pt a b = Real.pi / 2 ∧
        ang a b c = Real.pi / 2 ∧ ang b c d_pt = Real.pi / 2) := rfl

/-- Characterization of `BirkhoffGeometry.IsLambertQuad` by its same-side and three right-angle
conditions. -/
@[simp, grind =] lemma isLambertQuad_iff {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} {a b c d_pt : P} : IsLambertQuad L d ang a b c d_pt ↔
      a ≠ b ∧ b ≠ c ∧ SameSide L d (lineThrough L a b) d_pt c ∧
        SameSide L d (lineThrough L b c) d_pt a ∧ ang d_pt a b = Real.pi / 2 ∧
        ang a b c = Real.pi / 2 ∧ ang b c d_pt = Real.pi / 2 := Iff.rfl

/-- Exchanging $a$ and $c$ preserves `BirkhoffGeometry.IsLambertQuad` in a protractor geometry. -/
theorem IsLambertQuad.swap {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
    (hG : IsProtractorGeometry L d ang) {a b c d_pt : P}
    (hLmb : IsLambertQuad L d ang a b c d_pt) : IsLambertQuad L d ang c b a d_pt := by
  obtain ⟨hab, hbc, hss_ab, hss_bc, ha, hb, hc⟩ := isLambertQuad_iff.mp hLmb
  exact isLambertQuad_iff.mpr ⟨hbc.symm, hab.symm, lineThrough_comm L b c ▸ hss_bc,
    lineThrough_comm L a b ▸ hss_ab, (hG.ang_comm d_pt c b).trans hc,
    (hG.ang_comm c b a).trans hb, (hG.ang_comm b a d_pt).trans ha⟩

/-- An ordered quadruple $(a, b, c, d_{\mathrm{pt}})$ is a *rectangle* if it is a Lambert
quadrilateral satisfying $\mathrm{ang}(c, d_{\mathrm{pt}}, a) = \pi / 2$. -/
def IsRectangle (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) (a b c d_pt : P) : Prop :=
  IsLambertQuad L d ang a b c d_pt ∧ ang c d_pt a = Real.pi / 2

/-- Definitional unfolding of `BirkhoffGeometry.IsRectangle`. -/
lemma isRectangle_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) (a b c d_pt : P) :
    IsRectangle L d ang a b c d_pt =
      (IsLambertQuad L d ang a b c d_pt ∧ ang c d_pt a = Real.pi / 2) := rfl

/-- Characterization of `BirkhoffGeometry.IsRectangle` as a Lambert quadrilateral with a fourth
right angle. -/
@[simp, grind =] lemma isRectangle_iff {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} {a b c d_pt : P} : IsRectangle L d ang a b c d_pt ↔
      IsLambertQuad L d ang a b c d_pt ∧ ang c d_pt a = Real.pi / 2 := Iff.rfl

/-- Every rectangle is a Lambert quadrilateral. -/
theorem IsRectangle.isLambertQuad {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
    {a b c d_pt : P} (hR : IsRectangle L d ang a b c d_pt) :
    IsLambertQuad L d ang a b c d_pt := (isRectangle_iff.mp hR).1

/-- Exchanging $a$ and $c$ preserves `BirkhoffGeometry.IsRectangle` in a protractor geometry. -/
theorem IsRectangle.swap {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
    (hG : IsProtractorGeometry L d ang) {a b c d_pt : P} (hR : IsRectangle L d ang a b c d_pt) :
    IsRectangle L d ang c b a d_pt := by
  obtain ⟨hLmb, hd_ang⟩ := isRectangle_iff.mp hR
  exact isRectangle_iff.mpr ⟨hLmb.swap hG, (hG.ang_comm a d_pt c).trans hd_ang⟩
end Definitions

section Pullback
variable {P₁ P₂ : Type*} (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ)
  (ang₂ : P₂ → P₂ → P₂ → ℝ)
/-- Pullback of `BirkhoffGeometry.triangleAngleSum` along a bijection. -/
@[simp, grind =] theorem triangleAngleSum_comap (a b c : P₁) :
    triangleAngleSum (comapAngle e ang₂) a b c = triangleAngleSum ang₂ (e a) (e b) (e c) := rfl

/-- Pullback of `BirkhoffGeometry.angularDefect` along a bijection. -/
@[simp, grind =] theorem angularDefect_comap (a b c : P₁) :
    angularDefect (comapAngle e ang₂) a b c = angularDefect ang₂ (e a) (e b) (e c) := rfl

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.IsSaccheriQuad`. -/
theorem isSaccheriQuad_comap (a b c d_pt : P₁) :
    IsSaccheriQuad (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) a b c d_pt ↔
      IsSaccheriQuad L₂ d₂ ang₂ (e a) (e b) (e c) (e d_pt) := by
  have hpre (x y : P₁) : e.symm ⁻¹' lineThrough (comapLines e L₂) x y =
      lineThrough L₂ (e x) (e y) := by rw [lineThrough_comapLines]; ext; simp
  simp only [isSaccheriQuad_iff, ne_eq, e.injective.eq_iff, sameSide_comap, hpre,
    comapAngle_apply, comapDist_apply]

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.IsLambertQuad`. -/
theorem isLambertQuad_comap (a b c d_pt : P₁) :
    IsLambertQuad (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) a b c d_pt ↔
      IsLambertQuad L₂ d₂ ang₂ (e a) (e b) (e c) (e d_pt) := by
  have hpre (x y : P₁) : e.symm ⁻¹' lineThrough (comapLines e L₂) x y =
      lineThrough L₂ (e x) (e y) := by rw [lineThrough_comapLines]; ext; simp
  simp only [isLambertQuad_iff, ne_eq, e.injective.eq_iff, sameSide_comap, hpre, comapAngle_apply]

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.IsRectangle`. -/
theorem isRectangle_comap (a b c d_pt : P₁) :
    IsRectangle (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) a b c d_pt ↔
      IsRectangle L₂ d₂ ang₂ (e a) (e b) (e c) (e d_pt) := by
  simp only [isRectangle_iff, isLambertQuad_comap, comapAngle_apply]
end Pullback

section CoreTheorems
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
/-- Swapping the first two vertices preserves `triangleAngleSum` in a protractor geometry. -/
theorem IsProtractorGeometry.triangleAngleSum_perm₁₂ (hG : IsProtractorGeometry L d ang)
    (a b c : P) : triangleAngleSum ang b a c = triangleAngleSum ang a b c := by
  simp only [triangleAngleSum_apply]; rw [hG.ang_comm b c a]; ring

/-- Swapping the last two vertices preserves `triangleAngleSum` in a protractor geometry. -/
theorem IsProtractorGeometry.triangleAngleSum_perm₂₃ (hG : IsProtractorGeometry L d ang)
    (a b c : P) : triangleAngleSum ang a c b = triangleAngleSum ang a b c := by
  simp only [triangleAngleSum_apply]; rw [hG.ang_comm c a b]; ring

/-- Cyclic rotation of vertices preserves `triangleAngleSum` in a protractor geometry. -/
theorem IsProtractorGeometry.triangleAngleSum_rot (hG : IsProtractorGeometry L d ang) (a b c : P) :
    triangleAngleSum ang b c a = triangleAngleSum ang a b c :=
  (hG.triangleAngleSum_perm₂₃ b a c).trans (hG.triangleAngleSum_perm₁₂ a b c)

/-- Swapping the first and third vertices preserves `triangleAngleSum` in a protractor geometry. -/
theorem IsProtractorGeometry.triangleAngleSum_perm₁₃ (hG : IsProtractorGeometry L d ang)
    (a b c : P) : triangleAngleSum ang c b a = triangleAngleSum ang a b c :=
  (hG.triangleAngleSum_perm₁₂ b c a).trans (hG.triangleAngleSum_rot a b c)

/-- Swapping the first two vertices preserves `angularDefect` in a protractor geometry. -/
theorem IsProtractorGeometry.angularDefect_perm₁₂ (hG : IsProtractorGeometry L d ang) (a b c : P) :
    angularDefect ang b a c = angularDefect ang a b c := by
  rw [angularDefect_def, angularDefect_def, hG.triangleAngleSum_perm₁₂]

/-- Swapping the last two vertices preserves `angularDefect` in a protractor geometry. -/
theorem IsProtractorGeometry.angularDefect_perm₂₃ (hG : IsProtractorGeometry L d ang) (a b c : P) :
    angularDefect ang a c b = angularDefect ang a b c := by
  rw [angularDefect_def, angularDefect_def, hG.triangleAngleSum_perm₂₃]

/-- Cyclic rotation of vertices preserves `angularDefect` in a protractor geometry. -/
theorem IsProtractorGeometry.angularDefect_rot (hG : IsProtractorGeometry L d ang) (a b c : P) :
    angularDefect ang b c a = angularDefect ang a b c := by
  rw [angularDefect_def, angularDefect_def, hG.triangleAngleSum_rot]

/-- Swapping the first and third vertices preserves `angularDefect` in a protractor geometry. -/
theorem IsProtractorGeometry.angularDefect_perm₁₃ (hG : IsProtractorGeometry L d ang) (a b c : P) :
    angularDefect ang c b a = angularDefect ang a b c := by
  rw [angularDefect_def, angularDefect_def, hG.triangleAngleSum_perm₁₃]

/-- Congruent triangles have equal triangle angle sums. -/
theorem AreCongruentTriangles.triangleAngleSum_eq {a b c a' b' c' : P}
    (h : AreCongruentTriangles L d ang a b c a' b' c') :
    triangleAngleSum ang a b c = triangleAngleSum ang a' b' c' := by
  obtain ⟨_, _, _, _, _, g1, g2, g3⟩ := areCongruentTriangles_iff.mp h
  simp only [triangleAngleSum_apply, g1, g2, g3]

/-- Congruent triangles have equal angular defects. -/
theorem AreCongruentTriangles.angularDefect_eq {a b c a' b' c' : P}
    (h : AreCongruentTriangles L d ang a b c a' b' c') :
    angularDefect ang a b c = angularDefect ang a' b' c' := by
  rw [angularDefect_def, angularDefect_def, h.triangleAngleSum_eq]

private lemma arePerpendicular_lineThrough_of_ang_eq (hL : IsIncidenceGeometry L) {a b c : P}
    (hab : a ≠ b) (hc_not_ab : c ∉ lineThrough L a b) (hang : ang c a b = Real.pi / 2) :
    ArePerpendicular L ang (lineThrough L a c) (lineThrough L a b) := by
  have hac : a ≠ c := fun h ↦ hc_not_ab (h ▸ mem_lineThrough_left L a b)
  exact arePerpendicular_iff.mpr ⟨lineThrough_mem hL hac, lineThrough_mem hL hab,
    fun heq ↦ hc_not_ab (heq ▸ mem_lineThrough_right L a c),
    a, ⟨mem_lineThrough_left L a c, mem_lineThrough_left L a b⟩,
    c, ⟨mem_lineThrough_right L a c, hac.symm⟩, b, ⟨mem_lineThrough_right L a b, hab.symm⟩, hang⟩

/-- Symmetry of disjoint parallelism `BirkhoffGeometry.AreDisjointParallel`. -/
lemma areDisjointParallel_symm {l₁ l₂ : Set P} (h : AreDisjointParallel L l₁ l₂) :
    AreDisjointParallel L l₂ l₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := areDisjointParallel_iff.mp h
  exact areDisjointParallel_iff.mpr ⟨h2, h1, h3.symm, h4.symm⟩

/-- Any two points on a line disjointly parallel to $l_1$ lie on the same side of $l_1$. -/
lemma sameSide_of_areDisjointParallel (hM : IsMetricGeometry L d) {l₁ l₂ : Set P}
    (hpar : AreDisjointParallel L l₁ l₂) {x y : P} (hx : x ∈ l₂) (hy : y ∈ l₂) :
    SameSide L d l₁ x y := by
  obtain ⟨_, hl₂, _, hdisj⟩ := areDisjointParallel_iff.mp hpar
  refine sameSide_iff.mpr ⟨fun h ↦ Set.disjoint_left.mp hdisj h hx,
    fun h ↦ Set.disjoint_left.mp hdisj h hy, (eq_or_ne x y).imp id fun _ ↦
      Set.eq_empty_of_forall_notMem fun z ⟨hz_seg, hzl₁⟩ ↦ Set.disjoint_left.mp hdisj hzl₁
        (metricSegment_subset_of_mem hM.isIncidenceGeometry hl₂ hx hy hz_seg)⟩

private lemma sameSide_midpoint_of_sameSide (hP : IsPaschGeometry L d) {l : Set P} (hl : l ∈ L)
    {x y : P} (hxy : x ≠ y) (hss : SameSide L d l x y) :
    SameSide L d l (hP.isMetricGeometry.midpoint x y) x := by
  have hM := hP.isMetricGeometry; have hd := hM.isDistanceFunction
  have hn_btw : MetricBetween L d x (hM.midpoint x y) y := hM.metricBetween_midpoint hxy
  obtain ⟨h₁, h₂, hh⟩ := hP.satisfiesPlaneSeparation l hl
  rw [hh.sameSide_iff hd] at hss ⊢
  rcases hss with ⟨hx₁, hy₁⟩ | ⟨hx₂, hy₂⟩
  · exact Or.inl ⟨(isHalfPlanePairFor_iff.mp hh).2.2.1 x hx₁ y hy₁ hxy (Or.inr (Or.inr hn_btw)),
      hx₁⟩
  · exact Or.inr ⟨(isHalfPlanePairFor_iff.mp hh).2.2.2.1 x hx₂ y hy₂ hxy (Or.inr (Or.inr hn_btw)),
      hx₂⟩

/-- For non-collinear $(a, b, c)$ and $b * p * c$ in a protractor geometry, $(a, b, p)$ is
non-collinear. -/
theorem IsProtractorGeometry.not_areCollinear_of_metricBetween_left
    (hG : IsProtractorGeometry L d ang) {a b c p : P} (hnc : ¬ AreCollinear L a b c)
    (hbpc : MetricBetween L d b p c) : ¬ AreCollinear L a b p :=
  (hG.1.1.1.ne_and_not_areCollinear_of_mem_angleInterior hnc
    (hG.isPaschGeometry.mem_angleInterior_of_metricBetween hnc hbpc)).2.1

/-- For non-collinear $(a, b, c)$ and $b * p * c$ in a protractor geometry, $(a, p, c)$ is
non-collinear. -/
theorem IsProtractorGeometry.not_areCollinear_of_metricBetween_right
    (hG : IsProtractorGeometry L d ang) {a b c p : P} (hnc : ¬ AreCollinear L a b c)
    (hbpc : MetricBetween L d b p c) : ¬ AreCollinear L a p c :=
  (hG.1.1.1.ne_and_not_areCollinear_of_mem_angleInterior hnc
    (hG.isPaschGeometry.mem_angleInterior_of_metricBetween hnc hbpc)).2.2

/-- **Angle-Sum Splitting**: in any protractor geometry, if $(a, b, c)$ is non-collinear and
$b * p * c$, then $\sigma(a, b, p) + \sigma(a, p, c) = \sigma(a, b, c) + \pi$. -/
theorem IsProtractorGeometry.triangleAngleSum_split (hG : IsProtractorGeometry L d ang)
    {a b c p : P} (hnc : ¬ AreCollinear L a b c) (hbpc : MetricBetween L d b p c) :
    triangleAngleSum ang a b p + triangleAngleSum ang a p c =
      triangleAngleSum ang a b c + Real.pi := by
  have hP := hG.isPaschGeometry; have hM := hP.isMetricGeometry
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  have hadd := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1 a b c p
    hnc (hP.mem_angleInterior_of_metricBetween hnc hbpc)
  have hsupp := hG.ang_add_ang_eq_pi_of_metricBetween hbpc
    (fun h ↦ (hG.not_areCollinear_of_metricBetween_left hnc hbpc) h.perm₁₃)
  have h_abp := ang_eq_of_metricBetween_mid hG (ne₁₂_of_not_areCollinear hL hnc).symm hbpc
  have h_acp := ang_eq_of_metricBetween_mid hG (ne₁₃_of_not_areCollinear hL hnc).symm (hbpc.symm hd)
  rw [hG.ang_comm b p a] at hsupp; simp only [triangleAngleSum_apply]; linarith

/-- **Angular Defect Additivity**: in any protractor geometry, if $(a, b, c)$ is non-collinear and
$b * p * c$, then $\delta(a, b, c) = \delta(a, b, p) + \delta(a, p, c)$. -/
theorem IsProtractorGeometry.angularDefect_split (hG : IsProtractorGeometry L d ang)
    {a b c p : P} (hnc : ¬ AreCollinear L a b c) (hbpc : MetricBetween L d b p c) :
    angularDefect ang a b c = angularDefect ang a b p + angularDefect ang a p c := by
  rw [angularDefect_def, angularDefect_def, angularDefect_def]
  linarith [hG.triangleAngleSum_split hnc hbpc]

/-- **Single Angle-Halving Step**: in any neutral geometry, every non-collinear triple $(x, y, z)$
admits a non-collinear triple $(x', y', z')$ with the same triangle angle sum and
$\mathrm{ang}(y', x', z') \le \mathrm{ang}(y, x, z) / 2$. -/
theorem IsNeutralGeometry.exists_triangleAngleSum_eq_and_ang_le_half
    (hN : IsNeutralGeometry L d ang) {x y z : P} (hnc : ¬ AreCollinear L x y z) :
    ∃ x' y' z' : P, ¬ AreCollinear L x' y' z' ∧
      triangleAngleSum ang x' y' z' = triangleAngleSum ang x y z ∧
      ang y' x' z' ≤ ang y x z / 2 := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  have hxy := ne₁₂_of_not_areCollinear hL hnc; have hyz := ne₂₃_of_not_areCollinear hL hnc
  have hxz := ne₁₃_of_not_areCollinear hL hnc
  set m := hM.midpoint y z
  have hymz : MetricBetween L d y m z := hM.metricBetween_midpoint hyz
  obtain ⟨hym, hmz, _, _, _⟩ := metricBetween_iff.mp hymz
  obtain ⟨hl_ym_yz, hl_mz_yz⟩ := lineThrough_eq_of_metricBetween hL hymz
  have hm_yz : m ∈ lineThrough L y z := hl_mz_yz ▸ mem_lineThrough_left L m z
  have hx_not_yz : x ∉ lineThrough L y z := fun hx ↦
    hnc ((areCollinear_iff_mem_lineThrough hL hyz x).mpr hx).rot.rot
  have hxm : x ≠ m := fun h ↦ hx_not_yz (h ▸ hm_yz)
  obtain ⟨e, hxme, hdme⟩ := exists_metricBetween_dist_eq hM hxm (hd.pos_of_ne hxm.symm)
  obtain ⟨_, hme, hxe, _, _⟩ := metricBetween_iff.mp hxme
  obtain ⟨_, hl_me_xe⟩ := lineThrough_eq_of_metricBetween hL hxme
  have hm_xe : m ∈ lineThrough L x e := hl_me_xe ▸ mem_lineThrough_left L m e
  have hnc_mxy : ¬ AreCollinear L m x y := fun hcol ↦ hx_not_yz
    (hl_ym_yz ▸ lineThrough_comm L m y ▸
      (areCollinear_iff_mem_lineThrough hL hym.symm x).mp hcol.perm₂₃)
  have hnc_mez : ¬ AreCollinear L m e z := fun hcol ↦ hx_not_yz
    ((eq_lineThrough_of_mem hL hme (lineThrough_mem hL hyz) hm_yz
      (hl_mz_yz ▸ (areCollinear_iff_mem_lineThrough hL hmz e).mp hcol.perm₂₃)).symm ▸
      hl_me_xe.symm ▸ mem_lineThrough_left L x e)
  have hdmy_eq_dmz : d m y = d m z := by
    rw [hd.comm m y, hM.dist_midpoint_left y z, hM.dist_midpoint_right y z]
  have hcong := hN.areCongruentTriangles_of_sas hnc_mxy hnc_mez hdme.symm
    (hG.ang_eq_of_metricBetween_vertical hnc_mxy hxme hymz) hdmy_eq_dmz
  have hang_yxm_zex : ang y x m = ang z e x := by
    rw [hG.ang_comm y x m, (areCongruentTriangles_iff.mp hcong).2.2.2.2.2.2.1, hG.ang_comm m e z,
      ang_eq_of_metricBetween_mid hG (ne₂₃_of_not_areCollinear hL hnc_mez) (hxme.symm hd)]
  have hang_xyz_yze : ang x y z = ang y z e := by
    rw [← ang_eq_of_metricBetween_mid hG hxy.symm hymz, hG.ang_comm x y m,
      (areCongruentTriangles_iff.mp hcong).2.2.2.2.2.2.2, hG.ang_comm m z e,
      ang_eq_of_metricBetween_mid hG (ne₂₃_of_not_areCollinear hL hnc_mez).symm (hymz.symm hd),
      hG.ang_comm e z y]
  have hadd_x : ang e x z + ang y x m = ang y x z := by
    have h1 := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1 x y z m
      hnc (hP.mem_angleInterior_of_metricBetween hnc hymz)
    have h_mxe := ang_eq_of_metricBetween_mid hG hxz hxme
    rw [hG.ang_comm z x m, hG.ang_comm z x e] at h_mxe; linarith
  have hlxz := lineThrough_mem hL hxz
  have hy_not_xz : y ∉ lineThrough L x z := fun hy ↦
    hnc ((areCollinear_iff_mem_lineThrough hL hxz y).mpr hy).perm₂₃
  have hss_my_xz := hP.sameSide_of_metricBetween_mem_line hlxz (mem_lineThrough_right L x z)
    hy_not_xz (hymz.symm hd)
  have hss_me_xz := hP.sameSide_of_mem_metricRay hlxz (mem_lineThrough_left L x z)
    (sameSide_iff.mp hss_my_xz).1
    ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inr hxme))), fun h ↦ hxe h.symm⟩
  have hss_ye_xz := hP.sameSide_trans hlxz (hss_my_xz.symm hd) hss_me_xz
  have hze : z ≠ e := (ne₂₃_of_not_areCollinear hL hnc_mez).symm
  have hlze := lineThrough_mem hL hze
  have hm_not_ze : m ∉ lineThrough L z e := fun hm ↦
    hnc_mez ((areCollinear_iff_mem_lineThrough hL hze m).mpr hm).rot.rot.perm₂₃
  have hss_my_ze := hP.sameSide_of_mem_metricRay hlze (mem_lineThrough_left L z e) hm_not_ze
    ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inr (hymz.symm hd)))), fun h ↦ hyz h⟩
  have hss_mx_ze := hP.sameSide_of_metricBetween_mem_line hlze (mem_lineThrough_right L z e)
    (fun hx ↦ hm_not_ze ((eq_lineThrough_of_mem hL hxe hlze hx (mem_lineThrough_right L z e)) ▸
      hm_xe)) (hxme.symm hd)
  have hy_int : y ∈ angleInterior L d z x e := mem_angleInterior_iff.mpr
    ⟨lineThrough_comm L x z ▸ hss_ye_xz, hP.sameSide_trans hlze (hss_my_ze.symm hd) hss_mx_ze⟩
  have hnc_zxe : ¬ AreCollinear L z x e := fun hcol ↦ (sameSide_iff.mp hss_ye_xz).2.1
    ((areCollinear_iff_mem_lineThrough hL hxz e).mp hcol.perm₁₂)
  have hnc_xze : ¬ AreCollinear L x z e := fun h ↦ hnc_zxe h.perm₁₂
  have hadd_z := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
    z x e y hnc_zxe hy_int
  have hsum_eq : triangleAngleSum ang x z e = triangleAngleSum ang x y z := by
    simp only [triangleAngleSum_apply]; rw [hG.ang_comm z x e, hG.ang_comm x e z]; linarith
  rcases le_total (ang e x z) (ang z e x) with hle | hle
  · refine ⟨x, z, e, hnc_xze, hsum_eq, ?_⟩; rw [hG.ang_comm z x e]; linarith
  · exact ⟨e, z, x, fun h ↦ hnc_xze h.perm₁₃, (hG.triangleAngleSum_perm₁₃ x z e).trans hsum_eq,
      by linarith⟩

/-- **Iterated Angle-Halving**: for every $k \in \mathbb{N}$ and non-collinear $(a, b, c)$ in a
neutral geometry, some non-collinear $(a_k, b_k, c_k)$ has the same triangle angle sum and
$\mathrm{ang}(b_k, a_k, c_k) \le \mathrm{ang}(b, a, c) / 2 ^ k$. -/
theorem IsNeutralGeometry.exists_triangleAngleSum_eq_and_ang_le_div_two_pow
    (hN : IsNeutralGeometry L d ang) {a b c : P} (hnc : ¬ AreCollinear L a b c) :
    ∀ k : ℕ, ∃ a_k b_k c_k : P, ¬ AreCollinear L a_k b_k c_k ∧
      triangleAngleSum ang a_k b_k c_k = triangleAngleSum ang a b c ∧
      ang b_k a_k c_k ≤ ang b a c / (2 : ℝ) ^ k
  | 0 => ⟨a, b, c, hnc, rfl, by simp⟩
  | k + 1 => by
      obtain ⟨x, y, z, hnc_k, hsum_k, hle_k⟩ :=
        hN.exists_triangleAngleSum_eq_and_ang_le_div_two_pow hnc k
      obtain ⟨x', y', z', hnc', hsum', hle'⟩ := hN.exists_triangleAngleSum_eq_and_ang_le_half hnc_k
      have hdiv : ang y x z / 2 ≤ (ang b a c / (2 : ℝ) ^ k) / 2 := by linarith
      rw [div_div, ← pow_succ] at hdiv
      exact ⟨x', y', z', hnc', hsum'.trans hsum_k, hle'.trans hdiv⟩

/-- **Saccheri–Legendre Theorem (Angle Sum Bound)**: in any neutral geometry, every non-collinear
triple $(a, b, c)$ satisfies $\sigma(a, b, c) \le \pi$. -/
theorem IsNeutralGeometry.triangleAngleSum_le_pi (hN : IsNeutralGeometry L d ang) {a b c : P}
    (hnc : ¬ AreCollinear L a b c) : triangleAngleSum ang a b c ≤ Real.pi := by
  by_contra! hgt
  have hε : 0 < triangleAngleSum ang a b c - Real.pi := sub_pos.mpr hgt
  obtain ⟨k, hk⟩ := exists_lt_nsmul hε (ang b a c)
  have h2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hbound : ang b a c / (2 : ℝ) ^ k ≤ triangleAngleSum ang a b c - Real.pi := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]; rw [nsmul_eq_mul] at hk; nlinarith
  obtain ⟨a_k, b_k, c_k, hnc_k, hsum_k, hle_k⟩ :=
    hN.exists_triangleAngleSum_eq_and_ang_le_div_two_pow hnc k
  have htwo := hN.ang_add_ang_lt_pi hnc_k
  simp only [triangleAngleSum_apply] at hsum_k hbound; linarith

/-- **Saccheri–Legendre Theorem (Nonnegative Angular Defect)**: in any neutral geometry, every
non-collinear triple $(a, b, c)$ satisfies $0 \le \delta(a, b, c)$. -/
theorem IsNeutralGeometry.angularDefect_nonneg (hN : IsNeutralGeometry L d ang) {a b c : P}
    (hnc : ¬ AreCollinear L a b c) : 0 ≤ angularDefect ang a b c := by
  rw [angularDefect_def]; linarith [hN.triangleAngleSum_le_pi hnc]

/-- In any neutral geometry, the leg lines $\overleftrightarrow{ad_{\mathrm{pt}}}$ and
$\overleftrightarrow{bc}$ of a Saccheri quadrilateral $(a, b, c, d_{\mathrm{pt}})$ are disjointly
parallel. -/
theorem IsNeutralGeometry.areDisjointParallel_legs_of_isSaccheriQuad
    (hN : IsNeutralGeometry L d ang) {a b c d_pt : P} (hS : IsSaccheriQuad L d ang a b c d_pt) :
    AreDisjointParallel L (lineThrough L a d_pt) (lineThrough L b c) := by
  have hL := hN.1.1.1.isIncidenceGeometry
  obtain ⟨hab, hss, ha, hb, _⟩ := isSaccheriQuad_iff.mp hS
  obtain ⟨hd_not_ab, hc_not_ab, _⟩ := sameSide_iff.mp hss
  have hperp_ad := arePerpendicular_lineThrough_of_ang_eq hL hab hd_not_ab ha
  have hperp_bc := lineThrough_comm L b a ▸ arePerpendicular_lineThrough_of_ang_eq hL hab.symm
    (lineThrough_comm L a b ▸ hc_not_ab) hb
  exact hN.areDisjointParallel_of_arePerpendicular (fun heq ↦ hperp_ad.ne
    (eq_lineThrough_of_mem hL hab hperp_ad.mem_left (mem_lineThrough_left L a d_pt)
      (heq.symm ▸ mem_lineThrough_left L b c))) hperp_ad hperp_bc

/-- In any neutral geometry, the summit vertices $c$ and $d_{\mathrm{pt}}$ of a Saccheri
quadrilateral $(a, b, c, d_{\mathrm{pt}})$ are distinct ($c \neq d_{\mathrm{pt}}$). -/
theorem IsNeutralGeometry.summit_ne_of_isSaccheriQuad (hN : IsNeutralGeometry L d ang)
    {a b c d_pt : P} (hS : IsSaccheriQuad L d ang a b c d_pt) : c ≠ d_pt := fun heq ↦
  Set.disjoint_left.mp (areDisjointParallel_iff.mp
    (hN.areDisjointParallel_legs_of_isSaccheriQuad hS)).2.2.2
    (heq ▸ mem_lineThrough_right L a d_pt) (mem_lineThrough_right L b c)

/-- In any neutral geometry, the diagonals of a Saccheri quadrilateral $(a, b, c, d_{\mathrm{pt}})$
have equal length: $d(a, c) = d(b, d_{\mathrm{pt}})$. -/
theorem IsNeutralGeometry.diag_dist_eq_of_isSaccheriQuad (hN : IsNeutralGeometry L d ang)
    {a b c d_pt : P} (hS : IsSaccheriQuad L d ang a b c d_pt) : d a c = d b d_pt := by
  have hG : IsProtractorGeometry L d ang := hN.1
  have hL := hN.1.1.1.isIncidenceGeometry; have hd := hN.1.1.1.isDistanceFunction
  obtain ⟨hab, hss, ha, hb, hleg⟩ := isSaccheriQuad_iff.mp hS
  obtain ⟨hd_not_ab, hc_not_ab, _⟩ := sameSide_iff.mp hss
  have hnc_abd : ¬ AreCollinear L a b d_pt := fun hcol ↦
    hd_not_ab ((areCollinear_iff_mem_lineThrough hL hab d_pt).mp hcol)
  have hnc_bac : ¬ AreCollinear L b a c := fun hcol ↦
    hc_not_ab ((areCollinear_iff_mem_lineThrough hL hab c).mp hcol.perm₁₂)
  exact (areCongruentTriangles_iff.mp (hN.areCongruentTriangles_of_sas hnc_abd hnc_bac
    (hd.comm a b) ((hG.ang_comm d_pt a b).symm.trans (ha.trans (hb.symm.trans
      (hG.ang_comm c b a)))) hleg)).2.2.2.1.symm

/-- In any neutral geometry, the two summit angles of a Saccheri quadrilateral
$(a, b, c, d_{\mathrm{pt}})$ are equal: $\mathrm{ang}(a, d_{\mathrm{pt}}, c) =
\mathrm{ang}(b, c, d_{\mathrm{pt}})$. -/
theorem IsNeutralGeometry.summit_ang_eq_of_isSaccheriQuad (hN : IsNeutralGeometry L d ang)
    {a b c d_pt : P} (hS : IsSaccheriQuad L d ang a b c d_pt) :
    ang a d_pt c = ang b c d_pt := by
  have hL := hN.1.1.1.isIncidenceGeometry; have hd := hN.1.1.1.isDistanceFunction
  obtain ⟨_, hss, _, _, hleg⟩ := isSaccheriQuad_iff.mp hS
  obtain ⟨hd_not_ab, hc_not_ab, _⟩ := sameSide_iff.mp hss
  have had : a ≠ d_pt := fun h ↦ hd_not_ab (h ▸ mem_lineThrough_left L a b)
  have hbc : b ≠ c := fun h ↦ hc_not_ab (h ▸ mem_lineThrough_right L a b)
  have hdisj := (areDisjointParallel_iff.mp
    (hN.areDisjointParallel_legs_of_isSaccheriQuad hS)).2.2.2
  have hnc_adc : ¬ AreCollinear L a d_pt c := fun hcol ↦ Set.disjoint_left.mp hdisj
    ((areCollinear_iff_mem_lineThrough hL had c).mp hcol) (mem_lineThrough_right L b c)
  have hnc_bcd : ¬ AreCollinear L b c d_pt := fun hcol ↦ Set.disjoint_left.mp hdisj
    (mem_lineThrough_right L a d_pt) ((areCollinear_iff_mem_lineThrough hL hbc d_pt).mp hcol)
  exact (areCongruentTriangles_iff.mp (hN.areCongruentTriangles_of_sss hnc_adc hnc_bcd hleg
    (hd.comm d_pt c) (hN.diag_dist_eq_of_isSaccheriQuad hS))).2.2.2.2.2.2.1

/-- In any neutral geometry, the metric midpoints of $[a, b]$ and $[d_{\mathrm{pt}}, c]$ of a
Saccheri quadrilateral $(a, b, c, d_{\mathrm{pt}})$ are distinct. -/
theorem IsNeutralGeometry.midpoints_ne_of_isSaccheriQuad (hN : IsNeutralGeometry L d ang)
    {a b c d_pt : P} (hS : IsSaccheriQuad L d ang a b c d_pt) :
    hN.1.1.1.midpoint a b ≠ hN.1.1.1.midpoint d_pt c := by
  have hP : IsPaschGeometry L d := hN.1.1; have hM : IsMetricGeometry L d := hN.1.1.1
  have hL := hM.isIncidenceGeometry
  obtain ⟨hab, hss, _, _, _⟩ := isSaccheriQuad_iff.mp hS
  have hm_ab := (areCollinear_iff_mem_lineThrough hL hab (hM.midpoint a b)).mp
    (metricBetween_iff.mp (hM.metricBetween_midpoint hab)).2.2.2.1.perm₂₃
  have hn_not_ab := (sameSide_iff.mp (sameSide_midpoint_of_sameSide hP (lineThrough_mem hL hab)
    (hN.summit_ne_of_isSaccheriQuad hS).symm hss)).1
  exact fun heq ↦ hn_not_ab (heq ▸ hm_ab)

private lemma midline_helpers_of_isSaccheriQuad (hN : IsNeutralGeometry L d ang)
    {a b c d_pt : P} (hS : IsSaccheriQuad L d ang a b c d_pt) :
    d (hN.1.1.1.midpoint a b) d_pt = d (hN.1.1.1.midpoint a b) c ∧
      ang a (hN.1.1.1.midpoint a b) d_pt = ang b (hN.1.1.1.midpoint a b) c ∧
      hN.1.1.1.midpoint a b ∉ lineThrough L d_pt c ∧
      AreCongruentTriangles L d ang (hN.1.1.1.midpoint a b) (hN.1.1.1.midpoint d_pt c) d_pt
        (hN.1.1.1.midpoint a b) (hN.1.1.1.midpoint d_pt c) c := by
  have hG : IsProtractorGeometry L d ang := hN.1; have hP : IsPaschGeometry L d := hN.1.1
  have hM : IsMetricGeometry L d := hN.1.1.1; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  obtain ⟨hab, hss, ha, hb, hleg⟩ := isSaccheriQuad_iff.mp hS
  obtain ⟨hd_not_ab, hc_not_ab, _⟩ := sameSide_iff.mp hss
  have hcd := hN.summit_ne_of_isSaccheriQuad hS
  set m := hN.1.1.1.midpoint a b; set n := hN.1.1.1.midpoint d_pt c
  have hm_btw : MetricBetween L d a m b := hM.metricBetween_midpoint hab
  obtain ⟨ham, hmb, _, _, _⟩ := metricBetween_iff.mp hm_btw
  obtain ⟨hl_am_ab, hl_mb_ab⟩ := lineThrough_eq_of_metricBetween hL hm_btw
  have hm_ab : m ∈ lineThrough L a b := hl_mb_ab ▸ mem_lineThrough_left L m b
  have hnc_mad : ¬ AreCollinear L m a d_pt := fun hcol ↦
    hd_not_ab (hl_am_ab ▸ lineThrough_comm L m a ▸
      (areCollinear_iff_mem_lineThrough hL ham.symm d_pt).mp hcol)
  have hnc_mbc : ¬ AreCollinear L m b c := fun hcol ↦
    hc_not_ab (hl_mb_ab ▸ (areCollinear_iff_mem_lineThrough hL hmb c).mp hcol)
  have hang_mad : ang m a d_pt = Real.pi / 2 := by
    rw [hG.ang_comm m a d_pt, ang_eq_of_metricBetween_mid hG
      (ne₁₃_of_not_areCollinear hL (fun h ↦ hnc_mad h.perm₁₂)) hm_btw, ha]
  have hang_mbc : ang m b c = Real.pi / 2 := by
    rw [hG.ang_comm m b c, ang_eq_of_metricBetween_mid hG
      (ne₁₃_of_not_areCollinear hL (fun h ↦ hnc_mbc h.perm₁₂)) (hm_btw.symm hd), hb]
  have hdma_mb : d a m = d b m := by
    rw [hM.dist_midpoint_left a b, hd.comm b m, hM.dist_midpoint_right a b]
  have hcong_m := hN.areCongruentTriangles_of_sas (fun h ↦ hnc_mad h.perm₁₂)
    (fun h ↦ hnc_mbc h.perm₁₂) hdma_mb (hang_mad.trans hang_mbc.symm) hleg
  have hd_md_mc : d m d_pt = d m c := (areCongruentTriangles_iff.mp hcong_m).2.2.2.1
  have hm_not_dc : m ∉ lineThrough L d_pt c := fun hm_dc ↦ by
    obtain ⟨h₁, h₂, hh⟩ := hP.satisfiesPlaneSeparation (lineThrough L a b) (lineThrough_mem hL hab)
    have hm_not_seg : m ∉ metricSegment L d d_pt c := fun hm_seg ↦ by
      rcases (hh.sameSide_iff hd).mp hss with ⟨hd₁, hc₁⟩ | ⟨hd₂, hc₂⟩
      · exact hh.notMem_line_left ((isHalfPlanePairFor_iff.mp hh).2.2.1 d_pt hd₁ c hc₁ hcd.symm
          hm_seg) hm_ab
      · exact hh.notMem_line_right ((isHalfPlanePairFor_iff.mp hh).2.2.2.1 d_pt hd₂ c hc₂ hcd.symm
          hm_seg) hm_ab
    have hmd : m ≠ d_pt := fun h ↦ hm_not_seg (h.symm ▸ left_mem_metricSegment d_pt c)
    have hmc : m ≠ c := fun h ↦ hm_not_seg (h.symm ▸ right_mem_metricSegment d_pt c)
    rcases hM.metricBetween_trichotomy hmd hcd.symm hmc ⟨lineThrough L d_pt c,
        lineThrough_mem hL hcd.symm, hm_dc, mem_lineThrough_left L d_pt c,
        mem_lineThrough_right L d_pt c⟩ with ⟨hbtw, _, _⟩ | ⟨hbtw, _, _⟩ | ⟨hbtw, _, _⟩
    · linarith [(metricBetween_iff.mp hbtw).2.2.2.2, hd.pos_of_ne hcd.symm]
    · exact hm_not_seg (Or.inr (Or.inr hbtw))
    · linarith [(metricBetween_iff.mp hbtw).2.2.2.2, hd.pos_of_ne hcd]
  have hn_btw : MetricBetween L d d_pt n c := hM.metricBetween_midpoint hcd.symm
  obtain ⟨hdn, hnc_pt, _, _, _⟩ := metricBetween_iff.mp hn_btw
  obtain ⟨hl_dn_dc, hl_nc_dc⟩ := lineThrough_eq_of_metricBetween hL hn_btw
  have hnc_mnd : ¬ AreCollinear L m n d_pt := fun hcol ↦ hm_not_dc
    (hl_dn_dc ▸ lineThrough_comm L n d_pt ▸ (areCollinear_iff_mem_lineThrough hL hdn.symm m).mp
      hcol.rot)
  have hnc_mnc : ¬ AreCollinear L m n c := fun hcol ↦
    hm_not_dc (hl_nc_dc ▸ (areCollinear_iff_mem_lineThrough hL hnc_pt m).mp hcol.rot)
  have hd_nd_nc : d n d_pt = d n c := by
    rw [hd.comm n d_pt, hM.dist_midpoint_left d_pt c, hM.dist_midpoint_right d_pt c]
  exact ⟨hd_md_mc, (areCongruentTriangles_iff.mp hcong_m).2.2.2.2.2.2.1, hm_not_dc,
    hN.areCongruentTriangles_of_sss hnc_mnd hnc_mnc rfl hd_nd_nc hd_md_mc⟩

/-- In any neutral geometry, the midline joining the metric midpoint of $[a, b]$ to the metric
midpoint of $[d_{\mathrm{pt}}, c]$ is perpendicular to the summit line
$\overleftrightarrow{d_{\mathrm{pt}}c}$. -/
theorem IsNeutralGeometry.midline_arePerpendicular_summit_of_isSaccheriQuad
    (hN : IsNeutralGeometry L d ang) {a b c d_pt : P} (hS : IsSaccheriQuad L d ang a b c d_pt) :
    ArePerpendicular L ang
      (lineThrough L (hN.1.1.1.midpoint a b) (hN.1.1.1.midpoint d_pt c))
      (lineThrough L d_pt c) := by
  have hG : IsProtractorGeometry L d ang := hN.1; have hM : IsMetricGeometry L d := hN.1.1.1
  have hL := hM.isIncidenceGeometry
  set m := hN.1.1.1.midpoint a b; set n := hN.1.1.1.midpoint d_pt c
  have hcd := hN.summit_ne_of_isSaccheriQuad hS; have hmn := hN.midpoints_ne_of_isSaccheriQuad hS
  obtain ⟨_, _, hm_not_dc, hcong_mn⟩ := midline_helpers_of_isSaccheriQuad hN hS
  have hn_btw : MetricBetween L d d_pt n c := hM.metricBetween_midpoint hcd.symm
  obtain ⟨hdn, _, _, hcol_dnc, _⟩ := metricBetween_iff.mp hn_btw
  have hn_dc := (areCollinear_iff_mem_lineThrough hL hcd.symm n).mp hcol_dnc.perm₂₃
  have hsupp := hG.ang_add_ang_eq_pi_of_metricBetween hn_btw
    (fun h ↦ (areCongruentTriangles_iff.mp hcong_mn).1 h.rot.rot)
  rw [hG.ang_comm d_pt n m] at hsupp
  exact arePerpendicular_iff.mpr ⟨lineThrough_mem hL hmn, lineThrough_mem hL hcd.symm,
    fun heq ↦ hm_not_dc (heq ▸ mem_lineThrough_left L m n),
    n, ⟨mem_lineThrough_right L m n, hn_dc⟩, m, ⟨mem_lineThrough_left L m n, hmn⟩,
    d_pt, ⟨mem_lineThrough_left L d_pt c, hdn⟩,
    by linarith [(areCongruentTriangles_iff.mp hcong_mn).2.2.2.2.2.2.1]⟩

/-- In any neutral geometry, the midline joining the metric midpoint of $[a, b]$ to the metric
midpoint of $[d_{\mathrm{pt}}, c]$ is perpendicular to the base line $\overleftrightarrow{ab}$. -/
theorem IsNeutralGeometry.midline_arePerpendicular_base_of_isSaccheriQuad
    (hN : IsNeutralGeometry L d ang) {a b c d_pt : P} (hS : IsSaccheriQuad L d ang a b c d_pt) :
    ArePerpendicular L ang
      (lineThrough L (hN.1.1.1.midpoint a b) (hN.1.1.1.midpoint d_pt c))
      (lineThrough L a b) := by
  have hG : IsProtractorGeometry L d ang := hN.1; have hP : IsPaschGeometry L d := hN.1.1
  have hM : IsMetricGeometry L d := hN.1.1.1; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  obtain ⟨hab, hss, ha, _, _⟩ := isSaccheriQuad_iff.mp hS
  obtain ⟨hd_not_ab, hc_not_ab, _⟩ := sameSide_iff.mp hss
  set m := hN.1.1.1.midpoint a b; set n := hN.1.1.1.midpoint d_pt c
  have hcd := hN.summit_ne_of_isSaccheriQuad hS; have hmn := hN.midpoints_ne_of_isSaccheriQuad hS
  obtain ⟨_, hang_amd_bmc, hm_not_dc, hcong_mn⟩ := midline_helpers_of_isSaccheriQuad hN hS
  have hm_btw : MetricBetween L d a m b := hM.metricBetween_midpoint hab
  obtain ⟨ham, _, _, hcol_amb, _⟩ := metricBetween_iff.mp hm_btw
  have hm_ab := (areCollinear_iff_mem_lineThrough hL hab m).mp hcol_amb.perm₂₃
  have hl_ma_ab : lineThrough L m a = lineThrough L a b :=
    (lineThrough_comm L m a).trans (lineThrough_eq_of_metricBetween hL hm_btw).1
  have hnc_mad : ¬ AreCollinear L m a d_pt := fun hcol ↦
    hd_not_ab (hl_ma_ab ▸ (areCollinear_iff_mem_lineThrough hL ham.symm d_pt).mp hcol)
  have hang_mad : ang m a d_pt = Real.pi / 2 := by
    rw [hG.ang_comm m a d_pt, ang_eq_of_metricBetween_mid hG
      (ne₁₃_of_not_areCollinear hL (fun h ↦ hnc_mad h.perm₁₂)) hm_btw, ha]
  have htwo_mad := hN.ang_add_ang_lt_pi (fun h ↦ hnc_mad h.rot)
  rw [hG.ang_comm d_pt a m, hang_mad, hG.ang_comm d_pt m a] at htwo_mad
  have hnc_mac : ¬ AreCollinear L m a c := fun hcol ↦
    hc_not_ab (hl_ma_ab ▸ (areCollinear_iff_mem_lineThrough hL ham.symm c).mp hcol)
  have hsupp_c := hG.ang_add_ang_eq_pi_of_metricBetween hm_btw hnc_mac
  rw [hG.ang_comm c m b, ← hang_amd_bmc] at hsupp_c
  have hmd := ne₁₃_of_not_areCollinear hL (areCongruentTriangles_iff.mp hcong_mn).1
  have hmc := ne₁₃_of_not_areCollinear hL (areCongruentTriangles_iff.mp hcong_mn).2.1
  have hd_not_mc : d_pt ∉ lineThrough L m c := fun hd_mc ↦
    hm_not_dc ((eq_lineThrough_of_mem hL hcd.symm (lineThrough_mem hL hmc)
      hd_mc (mem_lineThrough_right L m c)).symm ▸ mem_lineThrough_left L m c)
  have hd_int_amc := (hG.mem_angleInterior_iff_ang_lt hnc_mac (hl_ma_ab.symm ▸ hss)
    hd_not_mc).mpr (by linarith)
  have hadd_amc := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
    m a c d_pt hnc_mac hd_int_amc
  have hn_btw : MetricBetween L d d_pt n c := hM.metricBetween_midpoint hcd.symm
  have hnc_mdc : ¬ AreCollinear L m d_pt c := fun hcol ↦
    hm_not_dc ((areCollinear_iff_mem_lineThrough hL hcd.symm m).mp hcol.rot)
  have hadd_mdc := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
    m d_pt c n hnc_mdc (hP.mem_angleInterior_of_metricBetween hnc_mdc hn_btw)
  have hang_dmn_nmc : ang d_pt m n = ang n m c := by
    rw [hG.ang_comm d_pt m n, (areCongruentTriangles_iff.mp hcong_mn).2.2.2.2.2.1]
  have hss_nd_ab := sameSide_midpoint_of_sameSide hP (lineThrough_mem hL hab) hcd.symm hss
  have hn_not_ab := (sameSide_iff.mp hss_nd_ab).1
  have hnc_man : ¬ AreCollinear L m a n := fun hcol ↦
    hn_not_ab (hl_ma_ab ▸ (areCollinear_iff_mem_lineThrough hL ham.symm n).mp hcol)
  have hlmd := lineThrough_mem hL hmd
  have ha_not_md : a ∉ lineThrough L m d_pt := fun ha_md ↦ hd_not_ab (hl_ma_ab ▸
    (eq_lineThrough_of_mem hL ham.symm hlmd (mem_lineThrough_left L m d_pt) ha_md) ▸
      mem_lineThrough_right L m d_pt)
  have hc_not_md : c ∉ lineThrough L m d_pt := fun hc ↦
    hnc_mdc ((areCollinear_iff_mem_lineThrough hL hmd c).mpr hc)
  have hopp_ac_md : OppositeSide L d (lineThrough L m d_pt) a c := by
    by_contra hnot_opp
    have hss_ac := (hP.oppositeSide_iff_not_sameSide hlmd ha_not_md hc_not_md).not.mp hnot_opp
    push Not at hss_ac
    have hadd_bad := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
      m a d_pt c hnc_mad (mem_angleInterior_iff.mpr ⟨hl_ma_ab.symm ▸ hss.symm hd, hss_ac.symm hd⟩)
    rw [hG.ang_comm c m d_pt] at hadd_bad; linarith [hG.ang_pos_of_not_areCollinear hnc_mdc]
  have hss_nc_md := hP.sameSide_of_metricBetween_mem_line hlmd (mem_lineThrough_right L m d_pt)
    hc_not_md hn_btw
  obtain ⟨_, _, x, hx_an, hx_md⟩ := oppositeSide_iff.mp
    (hP.oppositeSide_of_oppositeSide_of_sameSide hlmd hopp_ac_md (hss_nc_md.symm hd))
  have hx_int_man := hP.mem_angleInterior_of_metricBetween hnc_man
    (mem_openMetricSegment_iff.mp hx_an)
  have hss_xd_ma := hP.sameSide_trans (lineThrough_mem hL ham.symm)
    (mem_angleInterior_iff.mp hx_int_man).1 (hl_ma_ab.symm ▸ hss_nd_ab)
  have hmx := (hL.ne_and_not_areCollinear_of_mem_angleInterior hnc_man hx_int_man).1
  obtain ⟨d', hd'_ext⟩ := hM.exists_metricBetween_ext hmd.symm; have hd'md := hd'_ext.symm hd
  have hxu : x ∈ metricRay L d m d' ∪ metricRay L d m d_pt := by
    rw [hM.metricRay_union_of_metricBetween hd'md,
      (lineThrough_eq_of_metricBetween_mid hL hd'md).1]; exact hx_md
  have hx_ray : x ∈ metricRay L d m d_pt \ {m} :=
    ⟨hxu.resolve_left fun hxd' ↦ not_mem_opp_ray_of_sameSide hP (lineThrough_mem hL ham.symm)
      (mem_lineThrough_left L m a) (hl_ma_ab.symm ▸ hd_not_ab) hd'_ext hss_xd_ma hmx.symm hxd',
      hmx.symm⟩
  have hd_int_man := hP.mem_angleInterior_of_mem_metricRay hnc_man hx_int_man
    (hM.metricRay_eq_of_mem hmd hx_ray ▸ right_mem_metricRay_sdiff hmd)
  have hadd_man := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
    m a n d_pt hnc_man hd_int_man
  exact arePerpendicular_iff.mpr ⟨lineThrough_mem hL hmn, lineThrough_mem hL hab,
    fun heq ↦ hn_not_ab (heq ▸ mem_lineThrough_right L m n),
    m, ⟨mem_lineThrough_left L m n, hm_ab⟩, n, ⟨mem_lineThrough_right L m n, hmn.symm⟩,
    a, ⟨mem_lineThrough_left L a b, ham⟩, by rw [hG.ang_comm n m a]; linarith⟩

/-- In any neutral geometry, the base line $\overleftrightarrow{ab}$ and summit line
$\overleftrightarrow{d_{\mathrm{pt}}c}$ of a Saccheri quadrilateral $(a, b, c, d_{\mathrm{pt}})$
are disjointly parallel. -/
theorem IsNeutralGeometry.areDisjointParallel_base_summit_of_isSaccheriQuad
    (hN : IsNeutralGeometry L d ang) {a b c d_pt : P} (hS : IsSaccheriQuad L d ang a b c d_pt) :
    AreDisjointParallel L (lineThrough L a b) (lineThrough L d_pt c) :=
  hN.areDisjointParallel_of_arePerpendicular
    (fun heq ↦ (sameSide_iff.mp (isSaccheriQuad_iff.mp hS).2.1).1
      (heq.symm ▸ mem_lineThrough_left L d_pt c))
    ((hN.midline_arePerpendicular_base_of_isSaccheriQuad hS).symm hN.1.ang_comm)
    ((hN.midline_arePerpendicular_summit_of_isSaccheriQuad hS).symm hN.1.ang_comm)

/-- For any Saccheri quadrilateral $(a, b, c, d_{\mathrm{pt}})$ in a neutral geometry, the two
diagonal triangles $(a, b, d_{\mathrm{pt}})$ and $(c, b, d_{\mathrm{pt}})$ are non-collinear. -/
theorem IsNeutralGeometry.not_areCollinear_diags_of_isSaccheriQuad
    (hN : IsNeutralGeometry L d ang) {a b c d_pt : P} (hS : IsSaccheriQuad L d ang a b c d_pt) :
    ¬ AreCollinear L a b d_pt ∧ ¬ AreCollinear L c b d_pt := by
  have hL := hN.1.1.1.isIncidenceGeometry; obtain ⟨hab, hss, _, _, _⟩ := isSaccheriQuad_iff.mp hS
  have hdisj := (areDisjointParallel_iff.mp
    (hN.areDisjointParallel_base_summit_of_isSaccheriQuad hS)).2.2.2
  exact ⟨fun hcol ↦
      (sameSide_iff.mp hss).1 ((areCollinear_iff_mem_lineThrough hL hab d_pt).mp hcol),
    fun hcol ↦ Set.disjoint_left.mp hdisj (mem_lineThrough_right L a b)
      (lineThrough_comm L c d_pt ▸
        (areCollinear_iff_mem_lineThrough hL (hN.summit_ne_of_isSaccheriQuad hS) b).mp hcol.perm₂₃)⟩

/-- **Summit Angle-Sum Identity for Saccheri Quadrilaterals**: in any neutral geometry, every
Saccheri quadrilateral $(a, b, c, d_{\mathrm{pt}})$ satisfies
$\pi + 2\,\mathrm{ang}(a, d_{\mathrm{pt}}, c) = \sigma(a, b, d_{\mathrm{pt}}) +
\sigma(c, b, d_{\mathrm{pt}})$. -/
theorem IsNeutralGeometry.two_mul_summit_ang_add_pi_eq_of_isSaccheriQuad
    (hN : IsNeutralGeometry L d ang) {a b c d_pt : P} (hS : IsSaccheriQuad L d ang a b c d_pt) :
    Real.pi + 2 * ang a d_pt c =
      triangleAngleSum ang a b d_pt + triangleAngleSum ang c b d_pt := by
  have hG : IsProtractorGeometry L d ang := hN.1; have hM : IsMetricGeometry L d := hN.1.1.1
  have hL := hM.isIncidenceGeometry
  obtain ⟨hab, hss, ha, hb, _⟩ := isSaccheriQuad_iff.mp hS
  obtain ⟨hd_not_ab, hc_not_ab, _⟩ := sameSide_iff.mp hss
  have hpar_legs := hN.areDisjointParallel_legs_of_isSaccheriQuad hS
  have hpar_bs := hN.areDisjointParallel_base_summit_of_isSaccheriQuad hS
  have had : a ≠ d_pt := fun h ↦ hd_not_ab (h ▸ mem_lineThrough_left L a b)
  have hnc_dac : ¬ AreCollinear L d_pt a c := fun hcol ↦
    Set.disjoint_left.mp (areDisjointParallel_iff.mp hpar_legs).2.2.2
      (lineThrough_comm L d_pt a ▸ (areCollinear_iff_mem_lineThrough hL had.symm c).mp hcol)
      (mem_lineThrough_right L b c)
  have hnc_bac : ¬ AreCollinear L b a c := fun hcol ↦
    hc_not_ab (lineThrough_comm L b a ▸ (areCollinear_iff_mem_lineThrough hL hab.symm c).mp hcol)
  have hb_int_dac : b ∈ angleInterior L d d_pt a c := mem_angleInterior_iff.mpr
    ⟨lineThrough_comm L a d_pt ▸ sameSide_of_areDisjointParallel hM hpar_legs
      (mem_lineThrough_left L b c) (mem_lineThrough_right L b c),
     sameSide_of_areDisjointParallel hM (areDisjointParallel_symm hpar_bs)
       (mem_lineThrough_right L a b) (mem_lineThrough_left L a b)⟩
  have hd_int_bac : d_pt ∈ angleInterior L d b a c := mem_angleInterior_iff.mpr
    ⟨lineThrough_comm L a b ▸ hss,
     sameSide_of_areDisjointParallel hM (areDisjointParallel_symm hpar_legs)
       (mem_lineThrough_right L a d_pt) (mem_lineThrough_left L a d_pt)⟩
  have hadd_d := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
    d_pt a c b hnc_dac hb_int_dac
  have hadd_b := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
    b a c d_pt hnc_bac hd_int_bac
  rw [hG.ang_comm a b c, hb] at hadd_b; rw [hG.ang_comm b d_pt c] at hadd_d
  simp only [triangleAngleSum_apply]
  rw [hG.ang_comm b a d_pt, ha, hG.ang_comm c b d_pt]
  linarith [hN.summit_ang_eq_of_isSaccheriQuad hS]

/-- In any neutral geometry, the left summit angle $\mathrm{ang}(a, d_{\mathrm{pt}}, c)$ of a
Saccheri quadrilateral $(a, b, c, d_{\mathrm{pt}})$ satisfies
$\mathrm{ang}(a, d_{\mathrm{pt}}, c) \le \pi / 2$. -/
theorem IsNeutralGeometry.summit_ang_le_pi_div_two_of_isSaccheriQuad
    (hN : IsNeutralGeometry L d ang) {a b c d_pt : P} (hS : IsSaccheriQuad L d ang a b c d_pt) :
    ang a d_pt c ≤ Real.pi / 2 := by
  obtain ⟨hnc_abd, hnc_cbd⟩ := hN.not_areCollinear_diags_of_isSaccheriQuad hS
  linarith [hN.two_mul_summit_ang_add_pi_eq_of_isSaccheriQuad hS,
    hN.triangleAngleSum_le_pi hnc_abd, hN.triangleAngleSum_le_pi hnc_cbd]

/-- In any neutral geometry, the right summit angle $\mathrm{ang}(b, c, d_{\mathrm{pt}})$ of a
Saccheri quadrilateral $(a, b, c, d_{\mathrm{pt}})$ satisfies
$\mathrm{ang}(b, c, d_{\mathrm{pt}}) \le \pi / 2$. -/
theorem IsNeutralGeometry.summit_ang_right_le_pi_div_two_of_isSaccheriQuad
    (hN : IsNeutralGeometry L d ang) {a b c d_pt : P} (hS : IsSaccheriQuad L d ang a b c d_pt) :
    ang b c d_pt ≤ Real.pi / 2 :=
  (hN.summit_ang_eq_of_isSaccheriQuad hS).symm ▸ hN.summit_ang_le_pi_div_two_of_isSaccheriQuad hS

/-- In any neutral geometry, opposite side lines $\overleftrightarrow{ad_{\mathrm{pt}}}$ and
$\overleftrightarrow{bc}$, and $\overleftrightarrow{ab}$ and
$\overleftrightarrow{cd_{\mathrm{pt}}}$, of a Lambert quadrilateral $(a, b, c, d_{\mathrm{pt}})$
are disjointly parallel. -/
theorem IsNeutralGeometry.areDisjointParallel_sides_of_isLambertQuad
    (hN : IsNeutralGeometry L d ang) {a b c d_pt : P} (hLmb : IsLambertQuad L d ang a b c d_pt) :
    AreDisjointParallel L (lineThrough L a d_pt) (lineThrough L b c) ∧
      AreDisjointParallel L (lineThrough L a b) (lineThrough L c d_pt) := by
  have hG : IsProtractorGeometry L d ang := hN.1; have hL := hN.1.1.1.isIncidenceGeometry
  obtain ⟨hab, hbc, hss_ab, hss_bc, ha, hb, hc⟩ := isLambertQuad_iff.mp hLmb
  obtain ⟨hd_not_ab, hc_not_ab, _⟩ := sameSide_iff.mp hss_ab
  obtain ⟨hd_not_bc, ha_not_bc, _⟩ := sameSide_iff.mp hss_bc
  have hperp_ad_ab := arePerpendicular_lineThrough_of_ang_eq hL hab hd_not_ab ha
  have hperp_bc_ab := lineThrough_comm L b a ▸ arePerpendicular_lineThrough_of_ang_eq hL hab.symm
    (lineThrough_comm L a b ▸ hc_not_ab) ((hG.ang_comm c b a).trans hb)
  have hperp_cd_bc := lineThrough_comm L c b ▸ arePerpendicular_lineThrough_of_ang_eq hL hbc.symm
    (lineThrough_comm L b c ▸ hd_not_bc) ((hG.ang_comm d_pt c b).trans hc)
  exact ⟨hN.areDisjointParallel_of_arePerpendicular
      (fun heq ↦ ha_not_bc (heq ▸ mem_lineThrough_left L a d_pt)) hperp_ad_ab hperp_bc_ab,
    hN.areDisjointParallel_of_arePerpendicular
      (fun heq ↦ hd_not_ab (heq.symm ▸ mem_lineThrough_right L c d_pt))
      (hperp_bc_ab.symm hG.ang_comm) hperp_cd_bc⟩

/-- For any Lambert quadrilateral $(a, b, c, d_{\mathrm{pt}})$ in a neutral geometry, the two
diagonal triangles $(b, a, c)$ and $(d_{\mathrm{pt}}, a, c)$ are non-collinear. -/
theorem IsNeutralGeometry.not_areCollinear_diags_of_isLambertQuad
    (hN : IsNeutralGeometry L d ang) {a b c d_pt : P} (hLmb : IsLambertQuad L d ang a b c d_pt) :
    ¬ AreCollinear L b a c ∧ ¬ AreCollinear L d_pt a c := by
  have hL := hN.1.1.1.isIncidenceGeometry
  obtain ⟨hab, _, hss_ab, _, _, _, _⟩ := isLambertQuad_iff.mp hLmb
  obtain ⟨hd_not_ab, hc_not_ab, _⟩ := sameSide_iff.mp hss_ab
  have had : a ≠ d_pt := fun h ↦ hd_not_ab (h ▸ mem_lineThrough_left L a b)
  have hdisj := (areDisjointParallel_iff.mp
    (hN.areDisjointParallel_sides_of_isLambertQuad hLmb).1).2.2.2
  exact ⟨fun hcol ↦ hc_not_ab (lineThrough_comm L b a ▸
      (areCollinear_iff_mem_lineThrough hL hab.symm c).mp hcol),
    fun hcol ↦ Set.disjoint_left.mp hdisj
      (lineThrough_comm L d_pt a ▸ (areCollinear_iff_mem_lineThrough hL had.symm c).mp hcol)
      (mem_lineThrough_right L b c)⟩

/-- **Fourth-Angle Sum Identity for Lambert Quadrilaterals**: in any neutral geometry, every
Lambert quadrilateral $(a, b, c, d_{\mathrm{pt}})$ satisfies $3\pi / 2 +
\mathrm{ang}(c, d_{\mathrm{pt}}, a) = \sigma(b, a, c) + \sigma(d_{\mathrm{pt}}, a, c)$. -/
theorem IsNeutralGeometry.three_pi_div_two_add_ang_eq_of_isLambertQuad
    (hN : IsNeutralGeometry L d ang) {a b c d_pt : P} (hLmb : IsLambertQuad L d ang a b c d_pt) :
    3 * Real.pi / 2 + ang c d_pt a =
      triangleAngleSum ang b a c + triangleAngleSum ang d_pt a c := by
  have hG : IsProtractorGeometry L d ang := hN.1; have hL := hN.1.1.1.isIncidenceGeometry
  have hd := hN.1.1.1.isDistanceFunction
  obtain ⟨hab, hbc, hss_ab, hss_bc, ha, hb, hc⟩ := isLambertQuad_iff.mp hLmb
  obtain ⟨hpar_ad_bc, hpar_ab_cd⟩ := hN.areDisjointParallel_sides_of_isLambertQuad hLmb
  obtain ⟨hnc_bac, _⟩ := hN.not_areCollinear_diags_of_isLambertQuad hLmb
  have hnc_abd : ¬ AreCollinear L a b d_pt := fun hcol ↦
    (sameSide_iff.mp hss_ab).1 ((areCollinear_iff_mem_lineThrough hL hab d_pt).mp hcol)
  have hnc_cbd : ¬ AreCollinear L c b d_pt := fun hcol ↦ (sameSide_iff.mp hss_bc).1
    (lineThrough_comm L c b ▸ (areCollinear_iff_mem_lineThrough hL hbc.symm d_pt).mp hcol)
  have hc_not_ad : c ∉ lineThrough L a d_pt := fun hc_ad ↦
    Set.disjoint_left.mp (areDisjointParallel_iff.mp hpar_ad_bc).2.2.2
      hc_ad (mem_lineThrough_right L b c)
  have ha_not_cd : a ∉ lineThrough L c d_pt := fun ha_cd ↦
    Set.disjoint_left.mp (areDisjointParallel_iff.mp hpar_ab_cd).2.2.2
      (mem_lineThrough_left L a b) ha_cd
  have htwo_cab := hN.ang_add_ang_lt_pi (fun h ↦ hnc_bac h.rot)
  have htwo_acb := hN.ang_add_ang_lt_pi (fun h ↦ hnc_bac h.perm₁₂)
  rw [hG.ang_comm c b a, hb] at htwo_cab; rw [hb] at htwo_acb
  have hc_int_bad := (hG.mem_angleInterior_iff_ang_lt hnc_abd (hss_ab.symm hd) hc_not_ad).mpr
    (by rw [hG.ang_comm b a d_pt, ha, hG.ang_comm b a c]; linarith)
  have ha_int_bcd := (hG.mem_angleInterior_iff_ang_lt hnc_cbd
    (lineThrough_comm L b c ▸ hss_bc.symm hd) ha_not_cd).mpr
    (by rw [hc, hG.ang_comm b c a]; linarith)
  have hadd_a := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
    a b d_pt c hnc_abd hc_int_bad
  have hadd_c := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
    c b d_pt a hnc_cbd ha_int_bcd
  simp only [triangleAngleSum_apply]
  rw [hG.ang_comm b a d_pt, ha] at hadd_a; rw [hc] at hadd_c
  rw [hb, hG.ang_comm a d_pt c, hG.ang_comm d_pt a c, hG.ang_comm d_pt c a]; linarith

/-- In any neutral geometry, the fourth angle $\mathrm{ang}(c, d_{\mathrm{pt}}, a)$ of a Lambert
quadrilateral $(a, b, c, d_{\mathrm{pt}})$ satisfies
$\mathrm{ang}(c, d_{\mathrm{pt}}, a) \le \pi / 2$. -/
theorem IsNeutralGeometry.ang_le_pi_div_two_of_isLambertQuad
    (hN : IsNeutralGeometry L d ang) {a b c d_pt : P} (hLmb : IsLambertQuad L d ang a b c d_pt) :
    ang c d_pt a ≤ Real.pi / 2 := by
  obtain ⟨hnc_bac, hnc_dac⟩ := hN.not_areCollinear_diags_of_isLambertQuad hLmb
  linarith [hN.three_pi_div_two_add_ang_eq_of_isLambertQuad hLmb,
    hN.triangleAngleSum_le_pi hnc_bac, hN.triangleAngleSum_le_pi hnc_dac]

/-- In any neutral geometry, the opposite sides of every rectangle $(a, b, c, d_{\mathrm{pt}})$
have equal length: $d(a, b) = d(c, d_{\mathrm{pt}})$ and $d(a, d_{\mathrm{pt}}) = d(b, c)$. -/
theorem IsNeutralGeometry.opposite_sides_eq_of_isRectangle
    (hN : IsNeutralGeometry L d ang) {a b c d_pt : P} (hR : IsRectangle L d ang a b c d_pt) :
    d a b = d c d_pt ∧ d a d_pt = d b c := by
  have hG : IsProtractorGeometry L d ang := hN.1; have hL := hN.1.1.1.isIncidenceGeometry
  have hd := hN.1.1.1.isDistanceFunction
  obtain ⟨hLmb, hd_ang⟩ := isRectangle_iff.mp hR
  obtain ⟨hab, _, hss_ab, _, ha, hb, _⟩ := isLambertQuad_iff.mp hLmb
  obtain ⟨hpar_ad_bc, _⟩ := hN.areDisjointParallel_sides_of_isLambertQuad hLmb
  obtain ⟨hnc_bac, hnc_dac⟩ := hN.not_areCollinear_diags_of_isLambertQuad hLmb
  have hsum := hN.three_pi_div_two_add_ang_eq_of_isLambertQuad hLmb
  have hσ₁ : triangleAngleSum ang b a c = Real.pi :=
    by linarith [hN.triangleAngleSum_le_pi hnc_bac, hN.triangleAngleSum_le_pi hnc_dac]
  have hσ₂ : triangleAngleSum ang d_pt a c = Real.pi :=
    by linarith [hN.triangleAngleSum_le_pi hnc_bac, hN.triangleAngleSum_le_pi hnc_dac]
  have hc_not_ad : c ∉ lineThrough L a d_pt := fun hc_ad ↦
    Set.disjoint_left.mp (areDisjointParallel_iff.mp hpar_ad_bc).2.2.2
      hc_ad (mem_lineThrough_right L b c)
  have hnc_abd : ¬ AreCollinear L a b d_pt := fun hcol ↦
    (sameSide_iff.mp hss_ab).1 ((areCollinear_iff_mem_lineThrough hL hab d_pt).mp hcol)
  have htwo_cab := hN.ang_add_ang_lt_pi (fun h ↦ hnc_bac h.rot)
  rw [hG.ang_comm c b a, hb, hG.ang_comm c a b] at htwo_cab
  have hc_int_bad := (hG.mem_angleInterior_iff_ang_lt hnc_abd (hss_ab.symm hd) hc_not_ad).mpr
    (by rw [hG.ang_comm b a d_pt, ha]; linarith)
  have hadd_a := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
    a b d_pt c hnc_abd hc_int_bad
  rw [hG.ang_comm b a d_pt, ha] at hadd_a
  simp only [triangleAngleSum_apply] at hσ₁ hσ₂
  rw [hb] at hσ₁; rw [hG.ang_comm a d_pt c, hd_ang, hG.ang_comm d_pt a c] at hσ₂
  have hcong := hN.areCongruentTriangles_of_asa (fun h ↦ hnc_bac h.rot.rot)
    (fun h ↦ hnc_dac h.rot.rot.perm₂₃) (by linarith) (hd.comm a c)
    (by rw [hG.ang_comm a c b]; linarith)
  obtain ⟨_, _, _, hd_cb_ad, hd_ab_cd, _, _, _⟩ := areCongruentTriangles_iff.mp hcong
  exact ⟨hd_ab_cd, hd_cb_ad.symm.trans (hd.comm c b)⟩

/-- Every rectangle in a neutral geometry is a Saccheri quadrilateral. -/
theorem IsNeutralGeometry.isSaccheriQuad_of_isRectangle
    (hN : IsNeutralGeometry L d ang) {a b c d_pt : P} (hR : IsRectangle L d ang a b c d_pt) :
    IsSaccheriQuad L d ang a b c d_pt := by
  obtain ⟨hab, _, hss_ab, _, ha, hb, _⟩ := isLambertQuad_iff.mp hR.isLambertQuad
  exact isSaccheriQuad_iff.mpr ⟨hab, hss_ab, ha, (hN.1.ang_comm c b a).trans hb,
    (hN.opposite_sides_eq_of_isRectangle hR).2⟩

/-- Cyclic vertex rotation $(a, b, c, d_{\mathrm{pt}}) \mapsto (b, c, d_{\mathrm{pt}}, a)$ preserves
`BirkhoffGeometry.IsRectangle` in any neutral geometry. -/
theorem IsNeutralGeometry.isRectangle_rot (hN : IsNeutralGeometry L d ang) {a b c d_pt : P}
    (hR : IsRectangle L d ang a b c d_pt) : IsRectangle L d ang b c d_pt a := by
  have hM : IsMetricGeometry L d := hN.1.1.1
  obtain ⟨hLmb, hd_ang⟩ := isRectangle_iff.mp hR
  obtain ⟨_, hbc, _, hss_bc, ha, hb, hc⟩ := isLambertQuad_iff.mp hLmb
  obtain ⟨_, hpar_ab_cd⟩ := hN.areDisjointParallel_sides_of_isLambertQuad hLmb
  have hcd : c ≠ d_pt := fun h ↦ (sameSide_iff.mp hss_bc).1 (h ▸ mem_lineThrough_right L b c)
  exact isRectangle_iff.mpr ⟨isLambertQuad_iff.mpr ⟨hbc, hcd, hss_bc.symm hM.isDistanceFunction,
    sameSide_of_areDisjointParallel hM (areDisjointParallel_symm hpar_ab_cd)
      (mem_lineThrough_left L a b) (mem_lineThrough_right L a b), hb, hc, hd_ang⟩, ha⟩
end CoreTheorems

section EuclideanWitnesses
/-- Positive witness for `BirkhoffGeometry.IsRectangle` on the Euclidean plane: the unit square
$((0, 0), (1, 0), (1, 1), (0, 1))$. -/
theorem isRectangle_euclideanPlane_witness :
    IsRectangle euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle
      (0, 0) (1, 0) (1, 1) (0, 1) := by
  refine isRectangle_iff.mpr ⟨isLambertQuad_iff.mpr ⟨by norm_num, by norm_num, ?_, ?_,
    euclideanPlaneAngle_eq_pi_div_two_of_inner_zero _ _ _ (by norm_num),
    euclideanPlaneAngle_eq_pi_div_two_of_inner_zero _ _ _ (by norm_num),
    euclideanPlaneAngle_eq_pi_div_two_of_inner_zero _ _ _ (by norm_num)⟩,
    euclideanPlaneAngle_eq_pi_div_two_of_inner_zero _ _ _ (by norm_num)⟩ <;>
    (rw [sameSide_lineThrough_iff_planeCross_mul_pos (by norm_num)]; norm_num [planeCross_apply])

/-- Negative witness for `BirkhoffGeometry.IsRectangle` on the Euclidean plane. -/
theorem not_isRectangle_euclideanPlane_witness :
    ¬ IsRectangle euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle
      (0, 0) (0, 0) (1, 1) (0, 1) :=
  fun h ↦ (isLambertQuad_iff.mp h.isLambertQuad).1 rfl

/-- Positive witness for `BirkhoffGeometry.IsLambertQuad` on the Euclidean plane: the unit square
$((0, 0), (1, 0), (1, 1), (0, 1))$. -/
theorem isLambertQuad_euclideanPlane_witness :
    IsLambertQuad euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle
      (0, 0) (1, 0) (1, 1) (0, 1) :=
  isRectangle_euclideanPlane_witness.isLambertQuad

/-- Negative witness for `BirkhoffGeometry.IsLambertQuad` on the Euclidean plane. -/
theorem not_isLambertQuad_euclideanPlane_witness :
    ¬ IsLambertQuad euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle
      (0, 0) (0, 0) (1, 1) (0, 1) :=
  fun h ↦ (isLambertQuad_iff.mp h).1 rfl

/-- Positive witness for `BirkhoffGeometry.IsSaccheriQuad` on the Euclidean plane: the unit square
$((0, 0), (1, 0), (1, 1), (0, 1))$. -/
theorem isSaccheriQuad_euclideanPlane_witness :
    IsSaccheriQuad euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle
      (0, 0) (1, 0) (1, 1) (0, 1) :=
  isNeutralGeometry_euclideanPlane.isSaccheriQuad_of_isRectangle isRectangle_euclideanPlane_witness

/-- Negative witness for `BirkhoffGeometry.IsSaccheriQuad` on the Euclidean plane. -/
theorem not_isSaccheriQuad_euclideanPlane_witness :
    ¬ IsSaccheriQuad euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle
      (0, 0) (1, 0) (1, 2) (0, 1) := fun h ↦ by
  have heq := (isSaccheriQuad_iff.mp h).2.2.2.2
  rw [euclideanPlaneDist_apply, euclideanPlaneDist_apply,
    show ((0 : ℝ) - 0) ^ 2 + (0 - 1) ^ 2 = 1 ^ 2 by norm_num,
    show ((1 : ℝ) - 1) ^ 2 + (0 - 2) ^ 2 = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)] at heq
  norm_num at heq
end EuclideanWitnesses

end BirkhoffGeometry
