module

public import PaperLib.Geometry.Neutral.HyperbolicPlane
public import PaperLib.Geometry.Neutral.Saccheri

/-!
# Playfair's Parallel Postulate and Its Seven-Way Equivalence in Neutral Geometry

Playfair's parallel postulate, the converse alternate interior angle property, universal zero
angular defect, and Angle-Angle-Angle (AAA) triangle congruence in `namespace BirkhoffGeometry`,
together with bijective pullback transfers, the seven-way `List.TFAE` equivalence of Playfair's
postulate across all neutral geometries, and separating witnesses on the Euclidean and Lorentzian
hyperboloid planes.

## Main declarations

- `BirkhoffGeometry.SatisfiesPlayfair`, `BirkhoffGeometry.SatisfiesConverseAlternateInterior`,
  `BirkhoffGeometry.HasZeroAngularDefect`, `BirkhoffGeometry.SatisfiesAAACongruence`.
- `BirkhoffGeometry.IsNeutralGeometry.parallel_postulate_tfae`,
  `BirkhoffGeometry.IsNeutralGeometry.satisfiesPlayfair_iff_hasZeroAngularDefect`,
  `BirkhoffGeometry.IsNeutralGeometry.satisfiesPlayfair_iff_exists_isRectangle`,
  `BirkhoffGeometry.IsNeutralGeometry.satisfiesPlayfair_iff_satisfiesConverseAlternateInterior`,
  `BirkhoffGeometry.IsNeutralGeometry.satisfiesPlayfair_iff_not_satisfiesAAACongruence`.
- `BirkhoffGeometry.satisfiesPlayfair_euclideanPlane`,
  `BirkhoffGeometry.not_satisfiesPlayfair_hyperboloidPlane`,
  `BirkhoffGeometry.satisfiesAAACongruence_hyperboloidPlane`,
  `BirkhoffGeometry.not_satisfiesAAACongruence_euclideanPlane`.
-/

@[expose] public section

namespace BirkhoffGeometry

section Definitions
variable {P : Type*}
/-- A line family $L$ on $P$ satisfies *Playfair's postulate* if for every $l \in L$ and
$p \notin l$, at most one line in $L$ through $p$ is disjointly parallel to $l$. -/
def SatisfiesPlayfair (L : Set (Set P)) : Prop :=
  ∀ l ∈ L, ∀ p, p ∉ l → ∀ m₁ m₂, p ∈ m₁ → p ∈ m₂ →
    AreDisjointParallel L l m₁ → AreDisjointParallel L l m₂ → m₁ = m₂

/-- Definitional unfolding of `BirkhoffGeometry.SatisfiesPlayfair`. -/
lemma satisfiesPlayfair_def (L : Set (Set P)) :
    SatisfiesPlayfair L = (∀ l ∈ L, ∀ p, p ∉ l → ∀ m₁ m₂, p ∈ m₁ → p ∈ m₂ →
      AreDisjointParallel L l m₁ → AreDisjointParallel L l m₂ → m₁ = m₂) := rfl

/-- Characterization of `BirkhoffGeometry.SatisfiesPlayfair` via uniqueness of disjoint parallels
through an external point. -/
@[simp, grind =] lemma satisfiesPlayfair_iff {L : Set (Set P)} :
    SatisfiesPlayfair L ↔ ∀ l ∈ L, ∀ p, p ∉ l → ∀ m₁ m₂, p ∈ m₁ → p ∈ m₂ →
      AreDisjointParallel L l m₁ → AreDisjointParallel L l m₂ → m₁ = m₂ := Iff.rfl

/-- A structure $(L, d, \mathrm{ang})$ satisfies the *converse alternate interior angle property*
if whenever $l_1, l_2 \in L$ are disjointly parallel, $p \in l_1$, $q \in l_2$, and
$a \in l_1 \setminus \{p\}$, $b \in l_2 \setminus \{q\}$ lie on opposite sides of
$\overleftrightarrow{pq}$, one has $\mathrm{ang}(a, p, q) = \mathrm{ang}(b, q, p)$. -/
def SatisfiesConverseAlternateInterior (L : Set (Set P)) (d : P → P → ℝ)
    (ang : P → P → P → ℝ) : Prop :=
  ∀ l₁ l₂ : Set P, AreDisjointParallel L l₁ l₂ → ∀ p ∈ l₁, ∀ q ∈ l₂,
    ∀ a ∈ l₁ \ {p}, ∀ b ∈ l₂ \ {q}, OppositeSide L d (lineThrough L p q) a b →
      ang a p q = ang b q p

/-- Definitional unfolding of `BirkhoffGeometry.SatisfiesConverseAlternateInterior`. -/
lemma satisfiesConverseAlternateInterior_def (L : Set (Set P)) (d : P → P → ℝ)
    (ang : P → P → P → ℝ) : SatisfiesConverseAlternateInterior L d ang =
      (∀ l₁ l₂ : Set P, AreDisjointParallel L l₁ l₂ → ∀ p ∈ l₁, ∀ q ∈ l₂,
        ∀ a ∈ l₁ \ {p}, ∀ b ∈ l₂ \ {q}, OppositeSide L d (lineThrough L p q) a b →
          ang a p q = ang b q p) := rfl

/-- Characterization of `BirkhoffGeometry.SatisfiesConverseAlternateInterior` via equality of
alternate interior angles along transversals of disjoint parallels. -/
@[simp, grind =] lemma satisfiesConverseAlternateInterior_iff {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} : SatisfiesConverseAlternateInterior L d ang ↔
      ∀ l₁ l₂ : Set P, AreDisjointParallel L l₁ l₂ → ∀ p ∈ l₁, ∀ q ∈ l₂,
        ∀ a ∈ l₁ \ {p}, ∀ b ∈ l₂ \ {q}, OppositeSide L d (lineThrough L p q) a b →
          ang a p q = ang b q p := Iff.rfl

/-- A pair $(L, \mathrm{ang})$ has *universal zero angular defect* if $\delta(a, b, c) = 0$ for
every non-collinear triple $(a, b, c)$ in $P$. -/
def HasZeroAngularDefect (L : Set (Set P)) (ang : P → P → P → ℝ) : Prop :=
  ∀ a b c : P, ¬ AreCollinear L a b c → angularDefect ang a b c = 0

/-- Definitional unfolding of `BirkhoffGeometry.HasZeroAngularDefect`. -/
lemma hasZeroAngularDefect_def (L : Set (Set P)) (ang : P → P → P → ℝ) :
    HasZeroAngularDefect L ang =
      (∀ a b c : P, ¬ AreCollinear L a b c → angularDefect ang a b c = 0) := rfl

/-- Characterization of `BirkhoffGeometry.HasZeroAngularDefect` via vanishing angular defect on
all non-collinear triples. -/
@[simp, grind =] lemma hasZeroAngularDefect_iff {L : Set (Set P)} {ang : P → P → P → ℝ} :
    HasZeroAngularDefect L ang ↔
      ∀ a b c : P, ¬ AreCollinear L a b c → angularDefect ang a b c = 0 := Iff.rfl

/-- `BirkhoffGeometry.HasZeroAngularDefect` holds iff every non-collinear triple has angle sum
$\pi$. -/
theorem hasZeroAngularDefect_iff_triangleAngleSum_eq_pi {L : Set (Set P)} {ang : P → P → P → ℝ} :
    HasZeroAngularDefect L ang ↔
      ∀ a b c : P, ¬ AreCollinear L a b c → triangleAngleSum ang a b c = Real.pi := by
  simp only [hasZeroAngularDefect_iff, angularDefect_eq_zero_iff]

/-- A structure $(L, d, \mathrm{ang})$ satisfies *Angle-Angle-Angle (AAA) triangle congruence* if
non-collinear triples with equal corresponding angles are congruent. -/
def SatisfiesAAACongruence (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) : Prop :=
  ∀ a b c a' b' c' : P, ¬ AreCollinear L a b c → ¬ AreCollinear L a' b' c' →
    ang b a c = ang b' a' c' → ang a b c = ang a' b' c' →
    ang a c b = ang a' c' b' → AreCongruentTriangles L d ang a b c a' b' c'

/-- Definitional unfolding of `BirkhoffGeometry.SatisfiesAAACongruence`. -/
lemma satisfiesAAACongruence_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) :
    SatisfiesAAACongruence L d ang =
      (∀ a b c a' b' c' : P, ¬ AreCollinear L a b c → ¬ AreCollinear L a' b' c' →
        ang b a c = ang b' a' c' → ang a b c = ang a' b' c' →
        ang a c b = ang a' c' b' →
          AreCongruentTriangles L d ang a b c a' b' c') := rfl

/-- Characterization of `BirkhoffGeometry.SatisfiesAAACongruence` via triangle congruence from
equality of all three corresponding angles. -/
@[simp, grind =] lemma satisfiesAAACongruence_iff {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} : SatisfiesAAACongruence L d ang ↔
      ∀ a b c a' b' c' : P, ¬ AreCollinear L a b c → ¬ AreCollinear L a' b' c' →
        ang b a c = ang b' a' c' → ang a b c = ang a' b' c' →
        ang a c b = ang a' c' b' →
          AreCongruentTriangles L d ang a b c a' b' c' := Iff.rfl
end Definitions

section Pullback
variable {P₁ P₂ : Type*} (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ)
  (ang₂ : P₂ → P₂ → P₂ → ℝ)
private lemma areDisjointParallel_comap {l₁ l₂ : Set P₁} :
    AreDisjointParallel (comapLines e L₂) l₁ l₂ ↔
      AreDisjointParallel L₂ (e.symm ⁻¹' l₁) (e.symm ⁻¹' l₂) := by
  have hne : l₁ ≠ l₂ ↔ e.symm ⁻¹' l₁ ≠ e.symm ⁻¹' l₂ :=
    ⟨fun h heq ↦ h (Set.ext fun x ↦ by simpa using congrArg (e x ∈ ·) heq),
      fun h heq ↦ h (heq ▸ rfl)⟩
  have hdisj : Disjoint l₁ l₂ ↔ Disjoint (e.symm ⁻¹' l₁) (e.symm ⁻¹' l₂) := by
    rw [Set.disjoint_left, Set.disjoint_left]
    exact ⟨fun h y hy₁ hy₂ ↦ h hy₁ hy₂,
      fun h x hx₁ hx₂ ↦ @h (e x) (by simpa using hx₁) (by simpa using hx₂)⟩
  simp only [areDisjointParallel_iff, mem_comapLines_iff, hne, hdisj]

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.SatisfiesPlayfair`. -/
theorem satisfiesPlayfair_comap : SatisfiesPlayfair (comapLines e L₂) ↔ SatisfiesPlayfair L₂ := by
  refine ⟨fun h l hl p hp m₁ m₂ hp₁ hp₂ hpar₁ hpar₂ ↦ ?_,
    fun h l hl p hp m₁ m₂ hp₁ hp₂ hpar₁ hpar₂ ↦ ?_⟩
  · have heq := h (e ⁻¹' l) (preimage_mem_comapLines_iff.mpr hl) (e.symm p) (by simpa using hp)
      (e ⁻¹' m₁) (e ⁻¹' m₂) (by simpa using hp₁) (by simpa using hp₂)
      ((areDisjointParallel_comap e L₂).mpr (by convert hpar₁ <;> (ext; simp)))
      ((areDisjointParallel_comap e L₂).mpr (by convert hpar₂ <;> (ext; simp)))
    ext x; simpa using congrArg (e.symm x ∈ ·) heq
  · have heq := h (e.symm ⁻¹' l) (mem_comapLines_iff.mp hl) (e p) (by simpa using hp)
      (e.symm ⁻¹' m₁) (e.symm ⁻¹' m₂) (by simpa using hp₁) (by simpa using hp₂)
      ((areDisjointParallel_comap e L₂).mp hpar₁) ((areDisjointParallel_comap e L₂).mp hpar₂)
    ext x; simpa using congrArg (e x ∈ ·) heq

/-- Pullback along a bijection preserves and reflects
`BirkhoffGeometry.SatisfiesConverseAlternateInterior`. -/
theorem satisfiesConverseAlternateInterior_comap :
    SatisfiesConverseAlternateInterior (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) ↔
      SatisfiesConverseAlternateInterior L₂ d₂ ang₂ := by
  have hpre (x y : P₁) : e.symm ⁻¹' lineThrough (comapLines e L₂) x y =
      lineThrough L₂ (e x) (e y) := by rw [lineThrough_comapLines]; ext; simp
  refine ⟨fun h l₁ l₂ hpar p hp q hq a ha b hb hopp ↦ ?_,
    fun h l₁ l₂ hpar p hp q hq a ha b hb hopp ↦ ?_⟩
  · simpa [comapAngle_apply] using h (e ⁻¹' l₁) (e ⁻¹' l₂)
      ((areDisjointParallel_comap e L₂).mpr (by convert hpar <;> (ext; simp)))
      (e.symm p) (by simpa using hp) (e.symm q) (by simpa using hq)
      (e.symm a) ⟨by simpa using ha.1, fun h1 ↦ ha.2 (e.symm.injective h1)⟩
      (e.symm b) ⟨by simpa using hb.1, fun h1 ↦ hb.2 (e.symm.injective h1)⟩
      ((oppositeSide_comap e L₂ d₂ _ _ _).mpr (by rw [hpre]; simpa using hopp))
  · exact h (e.symm ⁻¹' l₁) (e.symm ⁻¹' l₂) ((areDisjointParallel_comap e L₂).mp hpar)
      (e p) (by simpa using hp) (e q) (by simpa using hq)
      (e a) ⟨by simpa using ha.1, fun h1 ↦ ha.2 (e.injective h1)⟩
      (e b) ⟨by simpa using hb.1, fun h1 ↦ hb.2 (e.injective h1)⟩
      (hpre p q ▸ (oppositeSide_comap e L₂ d₂ _ _ _).mp hopp)

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.HasZeroAngularDefect`. -/
theorem hasZeroAngularDefect_comap :
    HasZeroAngularDefect (comapLines e L₂) (comapAngle e ang₂) ↔ HasZeroAngularDefect L₂ ang₂ := by
  refine ⟨fun h a b c hnc ↦ ?_, fun h a b c hnc ↦ ?_⟩
  · simpa [angularDefect_comap] using h (e.symm a) (e.symm b) (e.symm c)
      (fun hc ↦ hnc (by simpa using areCollinear_comapLines.mp hc))
  · rw [angularDefect_comap]
    exact h (e a) (e b) (e c) (fun hc ↦ hnc (areCollinear_comapLines.mpr hc))

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.SatisfiesAAACongruence`. -/
theorem satisfiesAAACongruence_comap :
    SatisfiesAAACongruence (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) ↔
      SatisfiesAAACongruence L₂ d₂ ang₂ := by
  refine ⟨fun h a b c a' b' c' hnc hnc' g1 g2 g3 ↦ ?_,
    fun h a b c a' b' c' hnc hnc' g1 g2 g3 ↦ ?_⟩
  · simpa using (areCongruentTriangles_comap e L₂ d₂ ang₂ _ _ _ _ _ _).mp <|
      h (e.symm a) (e.symm b) (e.symm c) (e.symm a') (e.symm b') (e.symm c')
        (fun hc ↦ hnc (by simpa using areCollinear_comapLines.mp hc))
        (fun hc ↦ hnc' (by simpa using areCollinear_comapLines.mp hc))
        (by simpa [comapAngle_apply] using g1) (by simpa [comapAngle_apply] using g2)
        (by simpa [comapAngle_apply] using g3)
  · exact (areCongruentTriangles_comap e L₂ d₂ ang₂ _ _ _ _ _ _).mpr <|
      h (e a) (e b) (e c) (e a') (e b') (e c')
        (fun hc ↦ hnc (areCollinear_comapLines.mpr hc))
        (fun hc ↦ hnc' (areCollinear_comapLines.mpr hc)) g1 g2 g3
end Pullback

section CoreTheorems
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
private lemma exists_mem_line_oppositeSide (hP : IsPaschGeometry L d) {m t : Set P}
    (hm : m ∈ L) (ht : t ∈ L) (hne : m ≠ t) {p b : P} (hpm : p ∈ m) (hpt : p ∈ t) (hbt : b ∉ t) :
    ∃ a ∈ m \ {p}, OppositeSide L d t a b := by
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  obtain ⟨x, hx⟩ := exists_mem_line_sdiff hM hm p
  have hpx : p ≠ x := fun h ↦ hx.2 h.symm
  have hxt : x ∉ t := fun hxt ↦
    hx.2 (subsingleton_inter_of_mem_ne hL hm ht hne ⟨hx.1, hxt⟩ ⟨hpm, hpt⟩)
  by_cases hss : SameSide L d t x b
  · obtain ⟨y, hxpy⟩ := hM.exists_metricBetween_ext hpx.symm
    have hpy : p ≠ y := (metricBetween_iff.mp hxpy).2.1
    have hym : y ∈ m := (eq_lineThrough_of_mem hL hpx hm hpm hx.1).symm ▸
      (lineThrough_eq_of_metricBetween_mid hL hxpy).2 ▸ mem_lineThrough_right L p y
    have hopp_xy := hP.oppositeSide_of_metricBetween ht hpt hxt hxpy
    exact ⟨y, ⟨hym, hpy.symm⟩, hP.oppositeSide_of_oppositeSide_of_sameSide ht (hopp_xy.symm hd) hss⟩
  · exact ⟨x, hx, (hP.oppositeSide_iff_not_sameSide ht hxt hbt).mpr hss⟩

private lemma not_areCollinear_of_notMem (hL : IsIncidenceGeometry L) {l : Set P} (hl : l ∈ L)
    {a b p : P} (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) (hp : p ∉ l) : ¬ AreCollinear L a p b :=
  fun hcol ↦ hp ((eq_lineThrough_of_mem hL hab hl ha hb).symm ▸
    (areCollinear_iff_mem_lineThrough hL hab p).mp hcol.perm₂₃)

private lemma exists_unique_parallel_of_playfair (hN : IsNeutralGeometry L d ang)
    (hplay : SatisfiesPlayfair L) :
    ∃ l₀ ∈ L, ∃ p₀, p₀ ∉ l₀ ∧ ∀ m₁ m₂, p₀ ∈ m₁ → p₀ ∈ m₂ →
      AreDisjointParallel L l₀ m₁ → AreDisjointParallel L l₀ m₂ → m₁ = m₂ := by
  have hL := (isNeutralGeometry_iff.mp hN).1.isPaschGeometry.isMetricGeometry.isIncidenceGeometry
  obtain ⟨a, b, c, hab, _, _, hnc⟩ := hL.exists_noncollinear
  have hl₀ := lineThrough_mem hL hab
  have hc : c ∉ lineThrough L a b := fun hc_ab ↦
    hnc ((areCollinear_iff_mem_lineThrough hL hab c).mpr hc_ab)
  exact ⟨lineThrough L a b, hl₀, c, hc, (satisfiesPlayfair_iff.mp hplay) _ hl₀ c hc⟩

private lemma exists_isRectangle_of_exists_unique_parallel (hN : IsNeutralGeometry L d ang)
    (h2 : ∃ l₀ ∈ L, ∃ p₀, p₀ ∉ l₀ ∧ ∀ m₁ m₂, p₀ ∈ m₁ → p₀ ∈ m₂ →
      AreDisjointParallel L l₀ m₁ → AreDisjointParallel L l₀ m₂ → m₁ = m₂) :
    ∃ a b c d_pt : P, IsRectangle L d ang a b c d_pt := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hM := hG.isPaschGeometry.isMetricGeometry
  have hL := hM.isIncidenceGeometry
  obtain ⟨l₀, hl₀, p₀, hp₀, huniq⟩ := h2
  set q := hN.perpFoot hl₀ p₀
  have hql₀ : q ∈ l₀ := hN.perpFoot_mem hl₀ p₀; have hp₀q : p₀ ≠ q := fun h ↦ hp₀ (h ▸ hql₀)
  have hperp_tq := hN.arePerpendicular_lineThrough_perpFoot hl₀ hp₀
  have ht_mem : lineThrough L p₀ q ∈ L := hperp_tq.mem_left
  obtain ⟨m₁, ⟨hp₀_m₁, hperp_tm₁⟩, _⟩ := hG.existsUnique_arePerpendicular_mem ht_mem
    (mem_lineThrough_left L p₀ q)
  have hpar_m₁ : AreDisjointParallel L l₀ m₁ :=
    hN.areDisjointParallel_of_arePerpendicular (fun heq ↦ hp₀ (heq ▸ hp₀_m₁))
      (hperp_tq.symm hG.ang_comm) (hperp_tm₁.symm hG.ang_comm)
  obtain ⟨r, hr_sdiff⟩ := exists_mem_line_sdiff hM hl₀ q
  have hqr : q ≠ r := fun h ↦ hr_sdiff.2 h.symm
  have hl₀_eq : l₀ = lineThrough L q r := eq_lineThrough_of_mem hL hqr hl₀ hql₀ hr_sdiff.1
  obtain ⟨s, ⟨hrs, hperp_l₀s⟩, _⟩ := hG.existsUnique_arePerpendicular_mem hl₀ hr_sdiff.1
  have hs_mem : s ∈ L := hperp_l₀s.mem_right
  have hpar_ts := hN.areDisjointParallel_of_arePerpendicular
    (fun heq ↦ hr_sdiff.2 (subsingleton_inter_of_mem_ne hL ht_mem hl₀ hperp_tq.ne
      ⟨heq ▸ hrs, hr_sdiff.1⟩ ⟨mem_lineThrough_right L p₀ q, hql₀⟩))
    hperp_tq (hperp_l₀s.symm hG.ang_comm)
  have hp₀_not_s : p₀ ∉ s := fun hp₀s ↦ Set.disjoint_left.mp
    (areDisjointParallel_iff.mp hpar_ts).2.2.2 (mem_lineThrough_left L p₀ q) hp₀s
  set w := hN.perpFoot hs_mem p₀
  have hws : w ∈ s := hN.perpFoot_mem hs_mem p₀; have hp₀w : p₀ ≠ w := fun h ↦ hp₀_not_s (h ▸ hws)
  have hperp_m₂s := hN.arePerpendicular_lineThrough_perpFoot hs_mem hp₀_not_s
  have hwr : w ≠ r := fun hwr_eq ↦ hp₀ <|
    ((hG.existsUnique_arePerpendicular_mem hs_mem hrs).unique
      ⟨hwr_eq ▸ mem_lineThrough_right L p₀ w, hperp_m₂s.symm hG.ang_comm⟩
      ⟨hr_sdiff.1, hperp_l₀s.symm hG.ang_comm⟩) ▸ mem_lineThrough_left L p₀ w
  have hs_eq : s = lineThrough L r w := eq_lineThrough_of_mem hL hwr.symm hs_mem hrs hws
  have hpar_m₂ : AreDisjointParallel L l₀ (lineThrough L p₀ w) :=
    hN.areDisjointParallel_of_arePerpendicular
      (fun heq ↦ hp₀ (heq ▸ mem_lineThrough_left L p₀ w)) hperp_l₀s hperp_m₂s
  have hm₂_eq_m₁ :=
    huniq (lineThrough L p₀ w) m₁ (mem_lineThrough_left L p₀ w) hp₀_m₁ hpar_m₂ hpar_m₁
  exact ⟨q, r, w, p₀, isRectangle_iff.mpr ⟨isLambertQuad_iff.mpr
    ⟨hqr, hwr.symm,
      hl₀_eq ▸ sameSide_of_areDisjointParallel hM hpar_m₂
        (mem_lineThrough_left L p₀ w) (mem_lineThrough_right L p₀ w),
      hs_eq ▸ sameSide_of_areDisjointParallel hM (areDisjointParallel_symm hpar_ts)
        (mem_lineThrough_left L p₀ q) (mem_lineThrough_right L p₀ q),
      hG.ang_eq_pi_div_two_of_arePerpendicular hperp_tq ⟨mem_lineThrough_right L p₀ q, hql₀⟩
        ⟨mem_lineThrough_left L p₀ q, hp₀q⟩ hr_sdiff,
      hG.ang_eq_pi_div_two_of_arePerpendicular hperp_l₀s ⟨hr_sdiff.1, hrs⟩
        ⟨hql₀, hqr⟩ ⟨hws, hwr⟩,
      (hG.ang_comm r w p₀).trans <| hG.ang_eq_pi_div_two_of_arePerpendicular hperp_m₂s
        ⟨mem_lineThrough_right L p₀ w, hws⟩ ⟨mem_lineThrough_left L p₀ w, hp₀w⟩ ⟨hrs, hwr.symm⟩⟩,
    (hG.ang_comm w p₀ q).trans <| hG.ang_eq_pi_div_two_of_arePerpendicular hperp_tm₁
      ⟨mem_lineThrough_left L p₀ q, hp₀_m₁⟩ ⟨mem_lineThrough_right L p₀ q, hp₀q.symm⟩
      ⟨hm₂_eq_m₁ ▸ mem_lineThrough_right L p₀ w, hp₀w.symm⟩⟩⟩

private lemma exists_defect_zero_of_exists_isRectangle (hN : IsNeutralGeometry L d ang)
    (hex : ∃ a b c d_pt : P, IsRectangle L d ang a b c d_pt) :
    ∃ a b c : P, ¬ AreCollinear L a b c ∧ angularDefect ang a b c = 0 := by
  obtain ⟨a, b, c, d_pt, hR⟩ := hex; obtain ⟨hLmb, hd_ang⟩ := isRectangle_iff.mp hR
  obtain ⟨hnc_bac, hnc_dac⟩ := hN.not_areCollinear_diags_of_isLambertQuad hLmb
  refine ⟨b, a, c, hnc_bac, angularDefect_eq_zero_iff.mpr ?_⟩
  linarith [hN.three_pi_div_two_add_ang_eq_of_isLambertQuad hLmb,
    hN.triangleAngleSum_le_pi hnc_bac, hN.triangleAngleSum_le_pi hnc_dac]

private lemma right_defect_zero_trim (hN : IsNeutralGeometry L d ang)
    {a q b : P} (hnc : ¬ AreCollinear L a q b) (hq : ang a q b = Real.pi / 2)
    (hdef : angularDefect ang a q b = 0) {w : ℝ} (hw_pos : 0 < w) (hw_lt : w < d q b) :
    ∃ b₀ : P, ¬ AreCollinear L a q b₀ ∧ ang a q b₀ = Real.pi / 2 ∧
      angularDefect ang a q b₀ = 0 ∧ d q b₀ = w := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hM := hG.isPaschGeometry.isMetricGeometry
  have hL := hM.isIncidenceGeometry
  have haq := ne₁₂_of_not_areCollinear hL hnc; have hqb := ne₂₃_of_not_areCollinear hL hnc
  obtain ⟨b₀, ⟨hb₀_ray, hdb₀⟩, _⟩ := hM.existsUnique_mem_metricRay_dist_eq hqb hw_pos.le
  have hqb₀b := hM.metricBetween_of_mem_metricRay_of_dist_lt hqb hb₀_ray
    (hdb₀ ▸ hw_pos) (hdb₀ ▸ hw_lt)
  have hnc₁ := hG.not_areCollinear_of_metricBetween_left hnc hqb₀b
  have hnc₂ := hG.not_areCollinear_of_metricBetween_right hnc hqb₀b
  have hdef₀ : angularDefect ang a q b₀ = 0 := by
    linarith [hG.angularDefect_split hnc hqb₀b, hN.angularDefect_nonneg hnc₁,
      hN.angularDefect_nonneg hnc₂]
  exact ⟨b₀, hnc₁, (hG.ang_eq_of_mem_metricRay haq.symm hqb (right_mem_metricRay_sdiff haq.symm)
    ⟨hb₀_ray, fun h ↦ (metricBetween_iff.mp hqb₀b).1 h.symm⟩).symm.trans hq, hdef₀, hdb₀⟩

private lemma isosceles_right_defect_zero_step (hN : IsNeutralGeometry L d ang)
    {a q b : P} (hnc : ¬ AreCollinear L a q b) (hq : ang a q b = Real.pi / 2)
    (hdef : angularDefect ang a q b = 0) (hiso : d q a = d q b) :
    ∃ a' : P, ¬ AreCollinear L a b a' ∧ ang a b a' = Real.pi / 2 ∧
      angularDefect ang a b a' = 0 ∧ d b a = d b a' ∧ d a a' = 2 * d q a := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  have haq := ne₁₂_of_not_areCollinear hL hnc
  obtain ⟨a', haqa', hda'⟩ := exists_metricBetween_dist_eq hM haq (hd.pos_of_ne haq.symm)
  obtain ⟨_, _, haa', _, hd_add⟩ := metricBetween_iff.mp haqa'
  have hl_eq := (lineThrough_eq_of_metricBetween_mid hL haqa').1
  have hb_not_aa' : b ∉ lineThrough L a a' := fun hb ↦ hnc
    ((areCollinear_iff_mem_lineThrough hL haq b).mpr
      ((eq_lineThrough_of_mem hL haq (lineThrough_mem hL haa')
        (mem_lineThrough_left L a a') (hl_eq.symm ▸ mem_lineThrough_left L q a')).symm ▸ hb))
  have hnc_baa' : ¬ AreCollinear L b a a' := fun hcol ↦
    hb_not_aa' ((areCollinear_iff_mem_lineThrough hL haa' b).mp hcol.rot)
  have hnc_bqa' := hG.not_areCollinear_of_metricBetween_right hnc_baa' haqa'
  have hsupp := hG.ang_add_ang_eq_pi_of_metricBetween haqa' (fun h ↦ hnc h.perm₁₂)
  have hang_bqa' : ang b q a' = Real.pi / 2 := by linarith [hG.ang_comm b q a]
  have hcong := hN.areCongruentTriangles_of_sas (fun h ↦ hnc h.perm₂₃.perm₁₂)
    (fun h ↦ hnc_bqa' h.perm₁₂) rfl ((hG.ang_comm b q a).trans (hq.trans hang_bqa'.symm)) hda'.symm
  have hdef_baa' : angularDefect ang b a a' = 0 := by
    linarith [hG.angularDefect_split hnc_baa' haqa', hcong.angularDefect_eq,
      hG.angularDefect_perm₁₂ b a q, hG.angularDefect_perm₂₃ a b q,
      hG.angularDefect_perm₂₃ q b a, hG.angularDefect_perm₁₂ q a b, hG.angularDefect_perm₁₂ q b a']
  have hsum_aqb := angularDefect_eq_zero_iff.mp hdef
  have hang_eq := (hN.dist_eq_iff_ang_eq (fun h ↦ hnc h.perm₁₂)).mp hiso
  have hadd_b := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
    b a a' q hnc_baa' (hP.mem_angleInterior_of_metricBetween hnc_baa' haqa')
  simp only [triangleAngleSum_apply] at hsum_aqb
  have hang_qba : ang q b a = Real.pi / 4 := by
    linarith [hG.ang_comm a b q, hG.ang_comm q a b, hG.ang_comm a q b]
  have hang_aba' : ang a b a' = Real.pi / 2 := by
    linarith [(areCongruentTriangles_iff.mp hcong).2.2.2.2.2.2.1,
      hG.ang_comm a b q, hG.ang_comm q b a']
  exact ⟨a', fun h ↦ hnc_baa' h.perm₁₂, hang_aba',
    (hG.angularDefect_perm₁₂ b a a').trans hdef_baa',
    (areCongruentTriangles_iff.mp hcong).2.2.2.1, by rw [← hd_add, hd.comm a q, hda']; ring⟩

private lemma isosceles_right_defect_zero_double (hN : IsNeutralGeometry L d ang)
    {a q b : P} (hnc : ¬ AreCollinear L a q b) (hq : ang a q b = Real.pi / 2)
    (hdef : angularDefect ang a q b = 0) (hiso : d q a = d q b) :
    ∃ x y z : P, ¬ AreCollinear L x y z ∧ ang x y z = Real.pi / 2 ∧
      angularDefect ang x y z = 0 ∧ d y x = d y z ∧ d y x = 2 * d q a := by
  have hd := (isNeutralGeometry_iff.mp hN).1.isPaschGeometry.isMetricGeometry.isDistanceFunction
  obtain ⟨a', hnc₁, hb₁, hdef₁, hiso₁, hd₁⟩ :=
    isosceles_right_defect_zero_step hN hnc hq hdef hiso
  obtain ⟨a'', hnc₂, ha'₂, hdef₂, hiso₂, _⟩ :=
    isosceles_right_defect_zero_step hN hnc₁ hb₁ hdef₁ hiso₁
  exact ⟨a, a', a'', hnc₂, ha'₂, hdef₂, hiso₂, (hd.comm a' a).trans hd₁⟩

private lemma drop_acute_altitude (hN : IsNeutralGeometry L d ang)
    {a₀ b₀ c₀ : P} (hnc₀ : ¬ AreCollinear L a₀ b₀ c₀) :
    ∃ a b c q : P, ¬ AreCollinear L a b c ∧
      angularDefect ang a₀ b₀ c₀ = angularDefect ang a b c ∧
      MetricBetween L d b q c ∧ ang a q b = Real.pi / 2 ∧ ang a q c = Real.pi / 2 := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hM := hG.isPaschGeometry.isMetricGeometry
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  have hex_acute : ∃ a b c : P, ¬ AreCollinear L a b c ∧
      angularDefect ang a₀ b₀ c₀ = angularDefect ang a b c ∧
      ang a b c < Real.pi / 2 ∧ ang a c b < Real.pi / 2 := by
    by_cases hb : ang a₀ b₀ c₀ < Real.pi / 2
    · by_cases hc : ang a₀ c₀ b₀ < Real.pi / 2
      · exact ⟨a₀, b₀, c₀, hnc₀, rfl, hb, hc⟩
      · refine ⟨c₀, a₀, b₀, fun h ↦ hnc₀ h.rot,
          ((hG.angularDefect_rot b₀ c₀ a₀).trans (hG.angularDefect_rot a₀ b₀ c₀)).symm, ?_, ?_⟩
        · linarith [hN.ang_add_ang_lt_pi (fun h ↦ hnc₀ h.perm₁₂),
            hG.ang_comm b₀ c₀ a₀, hG.ang_comm c₀ a₀ b₀]
        · rwa [hG.ang_comm c₀ b₀ a₀]
    · refine ⟨b₀, c₀, a₀, fun h ↦ hnc₀ h.rot.rot, (hG.angularDefect_rot a₀ b₀ c₀).symm, ?_, ?_⟩
      · linarith [hN.ang_add_ang_lt_pi hnc₀, hG.ang_comm b₀ c₀ a₀]
      · linarith [hN.ang_add_ang_lt_pi (fun h ↦ hnc₀ h.rot),
          hG.ang_comm c₀ b₀ a₀, hG.ang_comm b₀ a₀ c₀]
  obtain ⟨a, b, c, hnc, hdef_eq, hb_lt, hc_lt⟩ := hex_acute
  have hbc := ne₂₃_of_not_areCollinear hL hnc; have hl_bc := lineThrough_mem hL hbc
  have ha_not_bc : a ∉ lineThrough L b c := fun ha_bc ↦
    hnc ((areCollinear_iff_mem_lineThrough hL hbc a).mpr ha_bc).rot.rot
  set q := hN.perpFoot hl_bc a
  have hq_bc : q ∈ lineThrough L b c := hN.perpFoot_mem hl_bc a
  have haq : a ≠ q := fun h ↦ ha_not_bc (h ▸ hq_bc)
  have hperp_aq_bc : ArePerpendicular L ang (lineThrough L a q) (lineThrough L b c) :=
    hN.arePerpendicular_lineThrough_perpFoot hl_bc ha_not_bc
  have hqb : q ≠ b := fun hqb_eq ↦ by
    linarith [hG.ang_eq_pi_div_two_of_arePerpendicular hperp_aq_bc
      ⟨hqb_eq ▸ mem_lineThrough_right L a q, mem_lineThrough_left L b c⟩
      ⟨mem_lineThrough_left L a q, hqb_eq ▸ haq⟩ ⟨mem_lineThrough_right L b c, hbc.symm⟩]
  have hqc : q ≠ c := fun hqc_eq ↦ by
    linarith [hG.ang_eq_pi_div_two_of_arePerpendicular hperp_aq_bc
      ⟨hqc_eq ▸ mem_lineThrough_right L a q, mem_lineThrough_right L b c⟩
      ⟨mem_lineThrough_left L a q, hqc_eq ▸ haq⟩ ⟨mem_lineThrough_left L b c, hbc⟩]
  have hbqc : MetricBetween L d b q c := by
    rcases hM.metricBetween_trichotomy hbc hqc.symm hqb.symm
        ⟨lineThrough L b c, hl_bc, mem_lineThrough_left L b c, mem_lineThrough_right L b c, hq_bc⟩
      with ⟨hbcq, _, _⟩ | ⟨hcbq, _, _⟩ | ⟨hbqc, _, _⟩
    · exfalso
      have hnc_aqc := (not_areCollinear_of_notMem hL hl_bc hqc hq_bc
        (mem_lineThrough_right L b c) ha_not_bc) ∘ AreCollinear.perm₁₂
      linarith [hN.ang_lt_exterior_right hnc_aqc (hbcq.symm hd),
        hG.ang_eq_pi_div_two_of_arePerpendicular hperp_aq_bc ⟨mem_lineThrough_right L a q, hq_bc⟩
          ⟨mem_lineThrough_left L a q, haq⟩ ⟨mem_lineThrough_right L b c, hqc.symm⟩]
    · exfalso
      have hnc_aqb := (not_areCollinear_of_notMem hL hl_bc hqb hq_bc
        (mem_lineThrough_left L b c) ha_not_bc) ∘ AreCollinear.perm₁₂
      linarith [hN.ang_lt_exterior_right hnc_aqb (hcbq.symm hd),
        hG.ang_eq_pi_div_two_of_arePerpendicular hperp_aq_bc ⟨mem_lineThrough_right L a q, hq_bc⟩
          ⟨mem_lineThrough_left L a q, haq⟩ ⟨mem_lineThrough_left L b c, hqb.symm⟩]
    · exact hbqc
  exact ⟨a, b, c, q, hnc, hdef_eq, hbqc,
    hG.ang_eq_pi_div_two_of_arePerpendicular hperp_aq_bc ⟨mem_lineThrough_right L a q, hq_bc⟩
      ⟨mem_lineThrough_left L a q, haq⟩ ⟨mem_lineThrough_left L b c, hqb.symm⟩,
    hG.ang_eq_pi_div_two_of_arePerpendicular hperp_aq_bc ⟨mem_lineThrough_right L a q, hq_bc⟩
      ⟨mem_lineThrough_left L a q, haq⟩ ⟨mem_lineThrough_right L b c, hqc.symm⟩⟩

private lemma hasZeroAngularDefect_of_exists_defect_zero (hN : IsNeutralGeometry L d ang)
    (hex : ∃ a b c : P, ¬ AreCollinear L a b c ∧ angularDefect ang a b c = 0) :
    HasZeroAngularDefect L ang := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hM := hG.isPaschGeometry.isMetricGeometry
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  obtain ⟨u₀, v₀, w₀, hnc₀, hdef₀⟩ := hex
  obtain ⟨a₀, b₀, c₀, q₀, hnc_alt, hdef_alt, hbqc₀, hq_init, _⟩ := drop_acute_altitude hN hnc₀
  have hnc_init : ¬ AreCollinear L a₀ q₀ b₀ := fun h ↦
    (hG.not_areCollinear_of_metricBetween_left hnc_alt hbqc₀) h.perm₂₃
  have hdef_init : angularDefect ang a₀ q₀ b₀ = 0 := by
    rw [hG.angularDefect_perm₂₃]
    linarith [hdef_alt.symm.trans hdef₀, hG.angularDefect_split hnc_alt hbqc₀,
      hN.angularDefect_nonneg (hG.not_areCollinear_of_metricBetween_left hnc_alt hbqc₀),
      hN.angularDefect_nonneg (hG.not_areCollinear_of_metricBetween_right hnc_alt hbqc₀)]
  have hiso_init : ∃ x₀ y₀ z₀ : P, ¬ AreCollinear L x₀ y₀ z₀ ∧ ang x₀ y₀ z₀ = Real.pi / 2 ∧
      angularDefect ang x₀ y₀ z₀ = 0 ∧ d y₀ x₀ = d y₀ z₀ := by
    rcases lt_trichotomy (d q₀ a₀) (d q₀ b₀) with hlt | heq | hgt
    · obtain ⟨b₁, hnc₁, hq₁, hdef₁, hdb₁⟩ := right_defect_zero_trim hN hnc_init hq_init hdef_init
        (hd.pos_of_ne (ne₁₂_of_not_areCollinear hL hnc_init).symm) hlt
      exact ⟨a₀, q₀, b₁, hnc₁, hq₁, hdef₁, hdb₁.symm⟩
    · exact ⟨a₀, q₀, b₀, hnc_init, hq_init, hdef_init, heq⟩
    · obtain ⟨a₁, hnc₁, hq₁, hdef₁, hda₁⟩ := right_defect_zero_trim hN
        (fun h ↦ hnc_init h.perm₁₃) ((hG.ang_comm b₀ q₀ a₀).trans hq_init)
        ((hG.angularDefect_perm₁₃ a₀ q₀ b₀).trans hdef_init)
        (hd.pos_of_ne (ne₂₃_of_not_areCollinear hL hnc_init)) hgt
      exact ⟨b₀, q₀, a₁, hnc₁, hq₁, hdef₁, hda₁.symm⟩
  obtain ⟨x₀, y₀, z₀, hnc_iso₀, hq_iso₀, hdef_iso₀, hiso₀⟩ := hiso_init
  have hpow : ∀ k : ℕ, ∃ x_k y_k z_k : P, ¬ AreCollinear L x_k y_k z_k ∧
      ang x_k y_k z_k = Real.pi / 2 ∧ angularDefect ang x_k y_k z_k = 0 ∧
      d y_k x_k = d y_k z_k ∧ d y_k x_k = (2 : ℝ) ^ k * d y₀ x₀ := by
    intro k; induction k with
    | zero => exact ⟨x₀, y₀, z₀, hnc_iso₀, hq_iso₀, hdef_iso₀, hiso₀, by simp⟩
    | succ k ih =>
      obtain ⟨x_k, y_k, z_k, hnc_k, hq_k, hdef_k, hiso_k, hd_k⟩ := ih
      obtain ⟨x', y', z', hnc', hq', hdef', hiso', hd'⟩ :=
        isosceles_right_defect_zero_double hN hnc_k hq_k hdef_k hiso_k
      exact ⟨x', y', z', hnc', hq', hdef', hiso', by rw [hd', hd_k, pow_succ]; ring⟩
  have hright_def {x y z : P} (hnc : ¬ AreCollinear L x y z) (hy : ang x y z = Real.pi / 2) :
      angularDefect ang x y z = 0 := by
    have hxy := ne₁₂_of_not_areCollinear hL hnc; have hyz := ne₂₃_of_not_areCollinear hL hnc
    have hpos₀ : 0 < d y₀ x₀ := hd.pos_of_ne (ne₁₂_of_not_areCollinear hL hnc_iso₀).symm
    obtain ⟨n, hn⟩ := exists_lt_nsmul hpos₀ (max (d y x) (d y z))
    have h2n : max (d y x) (d y z) < (2 : ℝ) ^ (n + 1) * d y₀ x₀ := by
      have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
      rw [nsmul_eq_mul] at hn; nlinarith
    obtain ⟨u, v, w, hnc_big, hq_big, hdef_big, hiso_big, hd_big⟩ := hpow (n + 1)
    obtain ⟨w', hnc_t₁, hq_t₁, hdef_t₁, hdw'⟩ := right_defect_zero_trim hN hnc_big hq_big hdef_big
      (hd.pos_of_ne hyz) ((le_max_right _ _).trans_lt (hiso_big ▸ hd_big ▸ h2n))
    obtain ⟨u', hnc_t₂, hq_t₂, hdef_t₂, hdu'⟩ := right_defect_zero_trim hN
      (fun h ↦ hnc_t₁ h.perm₁₃) ((hG.ang_comm w' v u).trans hq_t₁)
      ((hG.angularDefect_perm₁₃ u v w').trans hdef_t₁)
      (hd.pos_of_ne hxy.symm) ((le_max_left _ _).trans_lt (hd_big ▸ h2n))
    have hcong := hN.areCongruentTriangles_of_sas (fun h ↦ hnc h.perm₁₂)
      (fun h ↦ hnc_t₂ h.perm₂₃.perm₁₂) hdu'.symm
      (hy.trans ((hG.ang_comm u' v w').trans hq_t₂).symm) hdw'.symm
    linarith [hG.angularDefect_perm₁₂ x y z, hcong.angularDefect_eq,
      hG.angularDefect_perm₁₂ v u' w', hG.angularDefect_perm₁₃ w' v u']
  rw [hasZeroAngularDefect_iff]; intro p₁ p₂ p₃ hnc_p
  obtain ⟨a, b, c, q, hnc, hdef_eq, hbqc, hr₁, hr₂⟩ := drop_acute_altitude hN hnc_p
  rw [hdef_eq, hG.angularDefect_split hnc hbqc, ← hG.angularDefect_perm₂₃ a b q,
    hright_def (fun h ↦ (hG.not_areCollinear_of_metricBetween_left hnc hbqc) h.perm₂₃) hr₁,
    hright_def (hG.not_areCollinear_of_metricBetween_right hnc hbqc) hr₂, add_zero]

private lemma satisfiesPlayfair_of_cai (hN : IsNeutralGeometry L d ang)
    (hcai : SatisfiesConverseAlternateInterior L d ang) : SatisfiesPlayfair L := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  rw [satisfiesPlayfair_iff]; intro l hl p hp m₁ m₂ hp₁ hp₂ hpar₁ hpar₂
  set q := hN.perpFoot hl p; have hql : q ∈ l := hN.perpFoot_mem hl p
  have hpq : p ≠ q := fun h ↦ hp (h ▸ hql)
  have hperp_tl := hN.arePerpendicular_lineThrough_perpFoot hl hp
  have ht_mem : lineThrough L p q ∈ L := hperp_tl.mem_left
  obtain ⟨b, hb⟩ := exists_mem_line_sdiff hM hl q
  have hbt : b ∉ lineThrough L p q := fun hbt ↦ hb.2
    (subsingleton_inter_of_mem_ne hL hl ht_mem hperp_tl.ne.symm
      ⟨hb.1, hbt⟩ ⟨hql, mem_lineThrough_right L p q⟩)
  have hang_bqp : ang b q p = Real.pi / 2 := (hG.ang_comm b q p).trans <|
    hG.ang_eq_pi_div_two_of_arePerpendicular hperp_tl ⟨mem_lineThrough_right L p q, hql⟩
      ⟨mem_lineThrough_left L p q, hpq⟩ hb
  have hperp_of_par {m : Set P} (hpm : p ∈ m) (hpar : AreDisjointParallel L l m) :
      ArePerpendicular L ang (lineThrough L p q) m := by
    have hm := (areDisjointParallel_iff.mp hpar).2.1
    have hne_mt : m ≠ lineThrough L p q := fun heq ↦ Set.disjoint_left.mp
      (areDisjointParallel_iff.mp hpar).2.2.2 hql (heq.symm ▸ mem_lineThrough_right L p q)
    obtain ⟨a, ha, hopp⟩ := exists_mem_line_oppositeSide hP hm ht_mem hne_mt hpm
      (mem_lineThrough_left L p q) hbt
    have hang_apq := (satisfiesConverseAlternateInterior_iff.mp hcai) m l
      (areDisjointParallel_symm hpar) p hpm q hql a ha b hb hopp
    exact arePerpendicular_iff.mpr ⟨ht_mem, hm, hne_mt.symm,
      p, ⟨mem_lineThrough_left L p q, hpm⟩, q, ⟨mem_lineThrough_right L p q, hpq.symm⟩,
      a, ha, (hG.ang_comm q p a).trans (hang_apq.trans hang_bqp)⟩
  exact (hG.existsUnique_arePerpendicular_mem ht_mem (mem_lineThrough_left L p q)).unique
    ⟨hp₁, hperp_of_par hp₁ hpar₁⟩ ⟨hp₂, hperp_of_par hp₂ hpar₂⟩

private lemma satisfiesPlayfair_of_hasZeroAngularDefect (hN : IsNeutralGeometry L d ang)
    (hzero : HasZeroAngularDefect L ang) : SatisfiesPlayfair L := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  have hsum_pi {a b c : P} (hnc : ¬ AreCollinear L a b c) : triangleAngleSum ang a b c = Real.pi :=
    angularDefect_eq_zero_iff.mp ((hasZeroAngularDefect_iff.mp hzero) a b c hnc)
  have hperp_of_par {l m : Set P} (hl : l ∈ L) {p : P} (hp : p ∉ l) (hpm : p ∈ m)
      (hpar_lm : AreDisjointParallel L l m) :
      ArePerpendicular L ang (lineThrough L p (hN.perpFoot hl p)) m := by
    have hm_mem : m ∈ L := (areDisjointParallel_iff.mp hpar_lm).2.1
    set q := hN.perpFoot hl p; have hql : q ∈ l := hN.perpFoot_mem hl p
    have hpq : p ≠ q := fun h ↦ hp (h ▸ hql)
    have hperp_tl := hN.arePerpendicular_lineThrough_perpFoot hl hp
    have ht_mem : lineThrough L p q ∈ L := hperp_tl.mem_left
    have hm_ne_t : m ≠ lineThrough L p q := fun heq ↦ Set.disjoint_left.mp
      (areDisjointParallel_iff.mp hpar_lm).2.2.2 hql (heq.symm ▸ mem_lineThrough_right L p q)
    obtain ⟨b, hb⟩ := exists_mem_line_sdiff hM hl q
    have hbt : b ∉ lineThrough L p q := fun hbt ↦ hb.2
      (subsingleton_inter_of_mem_ne hL hl ht_mem hperp_tl.ne.symm
        ⟨hb.1, hbt⟩ ⟨hql, mem_lineThrough_right L p q⟩)
    obtain ⟨y, hy_sdiff, hopp_yb⟩ := exists_mem_line_oppositeSide hP hm_mem ht_mem hm_ne_t hpm
      (mem_lineThrough_left L p q) hbt
    by_contra hnot_perp
    have hang_ne : ang q p y ≠ Real.pi / 2 := fun hpi2 ↦ hnot_perp <|
      arePerpendicular_iff.mpr ⟨ht_mem, hm_mem, hm_ne_t.symm,
        p, ⟨mem_lineThrough_left L p q, hpm⟩, q, ⟨mem_lineThrough_right L p q, hpq.symm⟩,
        y, hy_sdiff, hpi2⟩
    have hex_x : ∃ x ∈ m \ {p}, x ∉ lineThrough L p q ∧ ang q p x < Real.pi / 2 := by
      rcases lt_or_gt_of_ne hang_ne with hlt | hgt
      · exact ⟨y, hy_sdiff, (oppositeSide_iff.mp hopp_yb).1, hlt⟩
      · obtain ⟨x, hx_sdiff, hopp_xy⟩ := exists_mem_line_oppositeSide hP hm_mem ht_mem hm_ne_t hpm
          (mem_lineThrough_left L p q) (oppositeSide_iff.mp hopp_yb).1
        obtain ⟨z, hz_seg, hzt⟩ := (oppositeSide_iff.mp hopp_xy).2.2
        have hpx : p ≠ x := fun h ↦ hx_sdiff.2 h.symm
        have hzp : z = p := subsingleton_inter_of_mem_ne hL hm_mem ht_mem hm_ne_t
          ⟨metricSegment_subset_of_mem hL hm_mem hx_sdiff.1 hy_sdiff.1
            (openMetricSegment_subset_metricSegment x y hz_seg), hzt⟩
          ⟨hpm, mem_lineThrough_left L p q⟩
        have hxpy : MetricBetween L d x p y := hzp ▸ mem_openMetricSegment_iff.mp hz_seg
        have hm_eq_xy : m = lineThrough L x y :=
          (eq_lineThrough_of_mem hL hpx hm_mem hpm hx_sdiff.1).trans
            ((lineThrough_eq_of_metricBetween_mid hL hxpy).2.trans
              (lineThrough_eq_of_metricBetween_mid hL hxpy).1.symm)
        have hq_not_xy : q ∉ lineThrough L x y := fun hq_xy ↦ hm_ne_t
          (hm_eq_xy.trans (eq_lineThrough_of_mem hL hpq (hm_eq_xy ▸ hm_mem)
            (hm_eq_xy ▸ hpm) hq_xy))
        have hsupp := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).2
          p x y q hxpy hq_not_xy
        exact ⟨x, hx_sdiff, (oppositeSide_iff.mp hopp_xy).1,
          by linarith [hG.ang_comm x p q, hG.ang_comm y p q]⟩
    obtain ⟨x, hx_sdiff, hx_not_t, hang_x_lt⟩ := hex_x
    have hpx : p ≠ x := fun h ↦ hx_sdiff.2 h.symm
    obtain ⟨r_opp, _, hopp_rx⟩ := exists_mem_line_oppositeSide hP hl ht_mem hperp_tl.ne.symm
      hql (mem_lineThrough_right L p q) hx_not_t
    obtain ⟨r₀, hr₀_sdiff, hopp_r₀⟩ := exists_mem_line_oppositeSide hP hl ht_mem hperp_tl.ne.symm
      hql (mem_lineThrough_right L p q) (oppositeSide_iff.mp hopp_rx).1
    have hss_r₀_x := hP.sameSide_of_oppositeSide_of_oppositeSide ht_mem hopp_r₀ hopp_rx
    have hqr₀ : q ≠ r₀ := fun h ↦ hr₀_sdiff.2 h.symm
    have hind : ∀ k : ℕ, ∃ r_k ∈ metricRay L d q r₀ \ {q},
        ang q p r_k = Real.pi / 2 - Real.pi / (2 : ℝ) ^ (k + 2) := by
      intro k; induction k with
      | zero =>
        obtain ⟨r₁, ⟨hr₁_ray, hqr₁_dist⟩, _⟩ := hM.existsUnique_mem_metricRay_dist_eq hqr₀
          (hd.nonneg p q)
        have hqr₁ : q ≠ r₁ := fun h ↦ ne_of_gt (hd.pos_of_ne hpq) (hqr₁_dist ▸ h ▸ hd.self q)
        have hr₁_l := metricRay_subset_of_mem hL hl hql hr₀_sdiff.1 hqr₀ hr₁_ray
        have hnc_qpr₁ := not_areCollinear_of_notMem hL hl hqr₁ hql hr₁_l hp
        have hiso := (hN.dist_eq_iff_ang_eq hnc_qpr₁).mp (by rw [hd.comm q p, hqr₁_dist])
        have hpi := hsum_pi hnc_qpr₁
        have hang_pqr₁ := hG.ang_eq_pi_div_two_of_arePerpendicular hperp_tl
          ⟨mem_lineThrough_right L p q, hql⟩ ⟨mem_lineThrough_left L p q, hpq⟩ ⟨hr₁_l, hqr₁.symm⟩
        simp only [triangleAngleSum_apply] at hpi
        exact ⟨r₁, ⟨hr₁_ray, hqr₁.symm⟩, by
          norm_num; linarith [hG.ang_comm q p r₁, hG.ang_comm p r₁ q]⟩
      | succ k ih =>
        obtain ⟨r_k, hr_k_sdiff, hang_k⟩ := ih
        have hqr_k : q ≠ r_k := fun h ↦ hr_k_sdiff.2 h.symm
        have hr_k_l := metricRay_subset_of_mem hL hl hql hr₀_sdiff.1 hqr₀ hr_k_sdiff.1
        obtain ⟨r_next, hbtw_k, hdr_next⟩ := exists_metricBetween_dist_eq hM hqr_k
          (hd.pos_of_ne (fun h : p = r_k ↦ hp (h ▸ hr_k_l)))
        have hqr_next := (metricBetween_iff.mp hbtw_k).2.2.1
        have hr_next_ray : r_next ∈ metricRay L d q r₀ := by
          rw [← hM.metricRay_eq_of_mem hqr₀ hr_k_sdiff]
          exact mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inr hbtw_k)))
        have hr_next_l := metricRay_subset_of_mem hL hl hql hr₀_sdiff.1 hqr₀ hr_next_ray
        have hnc_qpr_k := not_areCollinear_of_notMem hL hl hqr_k hql hr_k_l hp
        have hnc_r_k_p_next := not_areCollinear_of_notMem hL hl
          (metricBetween_iff.mp hbtw_k).2.1 hr_k_l hr_next_l hp
        have hiso := (hN.dist_eq_iff_ang_eq hnc_r_k_p_next).mp (by rw [hd.comm r_k p, hdr_next])
        have hpi_k := hsum_pi hnc_qpr_k; have hpi_next := hsum_pi hnc_r_k_p_next
        have hang_pqr_k := hG.ang_eq_pi_div_two_of_arePerpendicular hperp_tl
          ⟨mem_lineThrough_right L p q, hql⟩ ⟨mem_lineThrough_left L p q, hpq⟩ ⟨hr_k_l, hqr_k.symm⟩
        have hsupp_rk := hG.ang_add_ang_eq_pi_of_metricBetween hbtw_k (fun h ↦ hnc_qpr_k h.rot)
        have hnc_pq_next : ¬ AreCollinear L p q r_next :=
          (not_areCollinear_of_notMem hL hl hqr_next hql hr_next_l hp) ∘ AreCollinear.perm₁₂
        have hadd_p := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
          p q r_next r_k hnc_pq_next (hP.mem_angleInterior_of_metricBetween hnc_pq_next hbtw_k)
        simp only [triangleAngleSum_apply] at hpi_k hpi_next
        refine ⟨r_next, ⟨hr_next_ray, hqr_next.symm⟩, ?_⟩
        rw [show Real.pi / (2 : ℝ) ^ (k + 1 + 2) = (Real.pi / (2 : ℝ) ^ (k + 2)) / 2 by
          rw [div_div, ← pow_succ]]
        linarith [hG.ang_comm q r_k p, hG.ang_comm p r_next r_k]
    obtain ⟨k, hk⟩ := exists_lt_nsmul (sub_pos.mpr hang_x_lt) Real.pi
    have hlt_ang : Real.pi / (2 : ℝ) ^ (k + 2) < Real.pi / 2 - ang q p x := by
      have h1 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 2) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_right k 2)
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 2))]
      rw [nsmul_eq_mul] at hk; nlinarith [Real.pi_pos]
    obtain ⟨r_k, hr_k_sdiff, hang_rk⟩ := hind k
    have hqr_k : q ≠ r_k := fun h ↦ hr_k_sdiff.2 h.symm
    have hr_k_l := metricRay_subset_of_mem hL hl hql hr₀_sdiff.1 hqr₀ hr_k_sdiff.1
    have hss_r₀_rk := hP.sameSide_of_mem_metricRay ht_mem (mem_lineThrough_right L p q)
      (sameSide_iff.mp hss_r₀_x).1 hr_k_sdiff
    have hss_x_rk := hP.sameSide_trans ht_mem (hss_r₀_x.symm hd) hss_r₀_rk
    have hnc_pq_rk : ¬ AreCollinear L p q r_k :=
      (not_areCollinear_of_notMem hL hl hqr_k hql hr_k_l hp) ∘ AreCollinear.perm₁₂
    have hpr_k : p ≠ r_k := fun h ↦ hp (h ▸ hr_k_l)
    have hx_not_prk : x ∉ lineThrough L p r_k := fun hx_prk ↦
      Set.disjoint_left.mp (areDisjointParallel_iff.mp hpar_lm).2.2.2 hr_k_l
        (((eq_lineThrough_of_mem hL hpx hm_mem hpm hx_sdiff.1).trans
          (eq_lineThrough_of_mem hL hpx (lineThrough_mem hL hpr_k)
            (mem_lineThrough_left L p r_k) hx_prk).symm) ▸ mem_lineThrough_right L p r_k)
    have hx_int := (hG.mem_angleInterior_iff_ang_lt hnc_pq_rk hss_x_rk hx_not_prk).mpr
      (by rw [hang_rk]; linarith)
    obtain ⟨w, ⟨hw_seg, hw_ray⟩, _⟩ :=
      hP.existsUnique_inter_openMetricSegment_of_mem_angleInterior hnc_pq_rk hx_int
    exact Set.disjoint_left.mp (areDisjointParallel_iff.mp hpar_lm).2.2.2
      (metricSegment_subset_of_mem hL hl hql hr_k_l
        (openMetricSegment_subset_metricSegment q r_k hw_seg))
      (metricRay_subset_of_mem hL hm_mem hpm hx_sdiff.1 hpx hw_ray.1)
  rw [satisfiesPlayfair_iff]; intro l hl p hp m₁ m₂ hp₁ hp₂ hpar₁ hpar₂
  exact (hG.existsUnique_arePerpendicular_mem
    (hN.arePerpendicular_lineThrough_perpFoot hl hp).mem_left
    (mem_lineThrough_left L p (hN.perpFoot hl p))).unique
    ⟨hp₁, hperp_of_par hl hp hp₁ hpar₁⟩ ⟨hp₂, hperp_of_par hl hp hp₂ hpar₂⟩

private lemma satisfiesConverseAlternateInterior_of_playfair (hN : IsNeutralGeometry L d ang)
    (hplay : SatisfiesPlayfair L) : SatisfiesConverseAlternateInterior L d ang := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  rw [satisfiesConverseAlternateInterior_iff]
  intro l₁ l₂ hpar p hp q_pt hq a ha b hb hopp
  obtain ⟨hl₁, hl₂, _, hdisj⟩ := areDisjointParallel_iff.mp hpar
  have hpq : p ≠ q_pt := fun heq ↦ Set.disjoint_left.mp hdisj hp (heq ▸ hq)
  have hpa : p ≠ a := fun h ↦ ha.2 h.symm
  obtain ⟨ha_not_pq, hb_not_pq, _⟩ := oppositeSide_iff.mp hopp
  have ht_mem : lineThrough L p q_pt ∈ L := lineThrough_mem hL hpq
  obtain ⟨H, H', hH, haH⟩ := choose_halfPlane_of_notMem hP ht_mem ha_not_pq
  have hnc_qbp := not_areCollinear_of_notMem hL ht_mem hpq.symm
    (mem_lineThrough_right L p q_pt) (mem_lineThrough_left L p q_pt) hb_not_pq
  obtain ⟨hex, _⟩ := (hasProtractorRayLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.1).2.2.2
    p q_pt hpq H H' hH
  obtain ⟨a', ha'H, hang_a'⟩ := hex (ang b q_pt p)
    ⟨hG.ang_pos_of_not_areCollinear hnc_qbp, hG.ang_lt_pi_of_not_areCollinear hnc_qbp⟩
  have ha'_not_pq : a' ∉ lineThrough L p q_pt := hH.notMem_line_left ha'H
  have hpa' : p ≠ a' := fun h ↦ ha'_not_pq (h ▸ mem_lineThrough_left L p q_pt)
  have hss_aa' : SameSide L d (lineThrough L p q_pt) a a' :=
    (hH.sameSide_iff hd).mpr (Or.inl ⟨haH, ha'H⟩)
  have hopp_a'b :=
    (hP.oppositeSide_of_oppositeSide_of_sameSide ht_mem (hopp.symm hd) hss_aa').symm hd
  have hpar_pa' := hN.areDisjointParallel_of_alternateInterior_eq (lineThrough_mem hL hpa') hl₂
    (mem_lineThrough_left L p a') hq hpq ⟨mem_lineThrough_right L p a', hpa'.symm⟩ hb hopp_a'b
    ((hG.ang_comm a' p q_pt).trans hang_a')
  have hl_pa'_eq_l₁ := (satisfiesPlayfair_iff.mp hplay) l₂ hl₂ p
    (fun hp₂ ↦ Set.disjoint_left.mp hdisj hp hp₂) (lineThrough L p a') l₁
    (mem_lineThrough_left L p a') hp (areDisjointParallel_symm hpar_pa')
    (areDisjointParallel_symm hpar)
  have ha'_l₁ : a' ∈ l₁ \ {p} := ⟨hl_pa'_eq_l₁ ▸ mem_lineThrough_right L p a', hpa'.symm⟩
  obtain ⟨a_opp, ha_opp_btw⟩ := hM.exists_metricBetween_ext hpa.symm
  have hline_l₁ : l₁ = lineThrough L a_opp a := (eq_lineThrough_of_mem hL hpa hl₁ hp ha.1).trans
    (lineThrough_eq_of_metricBetween_mid hL (ha_opp_btw.symm hd)).1.symm
  have ha'_union : a' ∈ metricRay L d p a_opp ∪ metricRay L d p a := by
    rw [hM.metricRay_union_of_metricBetween (ha_opp_btw.symm hd)]; exact hline_l₁ ▸ ha'_l₁.1
  have ha'_ray : a' ∈ metricRay L d p a \ {p} :=
    ⟨ha'_union.resolve_left fun ha'_opp ↦ not_mem_opp_ray_of_sameSide hP ht_mem
      (mem_lineThrough_left L p q_pt) ha_not_pq ha_opp_btw (hss_aa'.symm hd) ha'_l₁.2 ha'_opp,
      ha'_l₁.2⟩
  rw [hG.ang_comm a p q_pt, hG.ang_eq_of_mem_metricRay hpq hpa
    (right_mem_metricRay_sdiff hpq) ha'_ray, hang_a']

private lemma not_satisfiesAAACongruence_of_zero_defect (hN : IsNeutralGeometry L d ang)
    (hzero : HasZeroAngularDefect L ang) : ¬ SatisfiesAAACongruence L d ang := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hM := hG.isPaschGeometry.isMetricGeometry
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  intro haaa; obtain ⟨x, y, _, hxy, _, _, _⟩ := hL.exists_noncollinear
  have hl := lineThrough_mem hL hxy
  obtain ⟨m, ⟨hxm, hperp⟩, _⟩ := hG.existsUnique_arePerpendicular_mem hl
    (mem_lineThrough_left L x y)
  obtain ⟨z, hz_sdiff⟩ := exists_mem_line_sdiff hM hperp.mem_right x
  have hxz : x ≠ z := fun h ↦ hz_sdiff.2 h.symm
  have hleg (r : ℝ) (hr : 0 < r) : ∃ b c : P, d x b = r ∧ d x c = r ∧
      ¬ AreCollinear L x b c ∧ ang b x c = Real.pi / 2 ∧
      ang x b c = Real.pi / 4 ∧ ang x c b = Real.pi / 4 := by
    obtain ⟨b, ⟨hb_ray, hdb⟩, _⟩ := hM.existsUnique_mem_metricRay_dist_eq hxy hr.le
    obtain ⟨c, ⟨hc_ray, hdc⟩, _⟩ := hM.existsUnique_mem_metricRay_dist_eq hxz hr.le
    have hxb : x ≠ b := fun h ↦ by subst h; linarith [hd.self x]
    have hxc : x ≠ c := fun h ↦ by subst h; linarith [hd.self x]
    have hb_l := metricRay_subset_of_mem hL hl
      (mem_lineThrough_left L x y) (mem_lineThrough_right L x y) hxy hb_ray
    have hc_m := metricRay_subset_of_mem hL hperp.mem_right hxm hz_sdiff.1 hxz hc_ray
    have hnc : ¬ AreCollinear L x b c := fun hcol ↦ hxc.symm
      (subsingleton_inter_of_mem_ne hL hl hperp.mem_right hperp.ne
        ⟨(eq_lineThrough_of_mem hL hxb hl (mem_lineThrough_left L x y) hb_l).symm ▸
          (areCollinear_iff_mem_lineThrough hL hxb c).mp hcol, hc_m⟩
        ⟨mem_lineThrough_left L x y, hxm⟩)
    have hang_x := hG.ang_eq_pi_div_two_of_arePerpendicular hperp
      ⟨mem_lineThrough_left L x y, hxm⟩ ⟨hb_l, hxb.symm⟩ ⟨hc_m, hxc.symm⟩
    have hiso := (hN.dist_eq_iff_ang_eq hnc).mp (hdb.trans hdc.symm)
    have hpi := angularDefect_eq_zero_iff.mp ((hasZeroAngularDefect_iff.mp hzero) x b c hnc)
    simp only [triangleAngleSum_apply] at hpi
    exact ⟨b, c, hdb, hdc, hnc, hang_x,
      by linarith [hG.ang_comm x c b], by linarith [hG.ang_comm x c b]⟩
  obtain ⟨b, c, hdb, _, hnc₁, hx₁, hb₁, hc₁⟩ := hleg 1 (by norm_num)
  obtain ⟨b', c', hdb', _, hnc₂, hx₂, hb₂, hc₂⟩ := hleg 2 (by norm_num)
  have hcong := (satisfiesAAACongruence_iff.mp haaa) x b c x b' c' hnc₁ hnc₂
    (hx₁.trans hx₂.symm) (hb₁.trans hb₂.symm) (hc₁.trans hc₂.symm)
  linarith [(areCongruentTriangles_iff.mp hcong).2.2.1, hdb, hdb']

private lemma exists_defect_zero_of_not_aaa (hN : IsNeutralGeometry L d ang)
    (hnaaa : ¬ SatisfiesAAACongruence L d ang) :
    ∃ a b c : P, ¬ AreCollinear L a b c ∧ angularDefect ang a b c = 0 := by
  have hG := (isNeutralGeometry_iff.mp hN).1; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  rw [satisfiesAAACongruence_iff] at hnaaa; push Not at hnaaa
  obtain ⟨a₀, b₀, c₀, a₀', b₀', c₀', hnc₀, hnc₀', hang_a₀, hang_b₀, hang_c₀, hncong₀⟩ := hnaaa
  have hd_ne : d a₀ b₀ ≠ d a₀' b₀' := fun hd_eq ↦ hncong₀
    (hN.areCongruentTriangles_of_asa hnc₀ hnc₀'
      ((hG.ang_comm c₀ a₀ b₀).trans (hang_a₀.trans (hG.ang_comm b₀' a₀' c₀'))) hd_eq hang_b₀)
  have hex_ord : ∃ a b c a' b' c' : P, ¬ AreCollinear L a b c ∧ ¬ AreCollinear L a' b' c' ∧
      ang b a c = ang b' a' c' ∧ ang a b c = ang a' b' c' ∧ ang a c b = ang a' c' b' ∧
      d a' b' < d a b :=
    (lt_or_gt_of_ne hd_ne).elim
      (fun hlt ↦
        ⟨a₀', b₀', c₀', a₀, b₀, c₀, hnc₀', hnc₀, hang_a₀.symm, hang_b₀.symm, hang_c₀.symm, hlt⟩)
      (fun hgt ↦ ⟨a₀, b₀, c₀, a₀', b₀', c₀', hnc₀, hnc₀', hang_a₀, hang_b₀, hang_c₀, hgt⟩)
  obtain ⟨a, b, c, a', b', c', hnc, hnc', hang_a, hang_b, hang_c, hd_lt⟩ := hex_ord
  have hab := ne₁₂_of_not_areCollinear hL hnc; have hac := ne₁₃_of_not_areCollinear hL hnc
  have hbc := ne₂₃_of_not_areCollinear hL hnc
  have hab' := ne₁₂_of_not_areCollinear hL hnc'; have hac' := ne₁₃_of_not_areCollinear hL hnc'
  obtain ⟨b₁, ⟨hb₁_ray, hdb₁⟩, _⟩ := hM.existsUnique_mem_metricRay_dist_eq hab (hd.nonneg a' b')
  have hab₁b := hM.metricBetween_of_mem_metricRay_of_dist_lt hab hb₁_ray
    (hdb₁ ▸ hd.pos_of_ne hab') (hdb₁ ▸ hd_lt)
  obtain ⟨hab₁, hb₁b, _, _, _⟩ := metricBetween_iff.mp hab₁b
  obtain ⟨c₁, ⟨hc₁_ray, hdc₁⟩, _⟩ := hM.existsUnique_mem_metricRay_dist_eq hac (hd.nonneg a' c')
  have hac₁ : a ≠ c₁ := fun h ↦ ne_of_gt (hd.pos_of_ne hac') (hdc₁ ▸ h ▸ hd.self a)
  have hc₁_sdiff : c₁ ∈ metricRay L d a c \ {a} := ⟨hc₁_ray, fun h ↦ hac₁ h.symm⟩
  have hb₁_sdiff : b₁ ∈ metricRay L d a b \ {a} := ⟨hb₁_ray, fun h ↦ hab₁ h.symm⟩
  have hb₁_ab := metricRay_subset_of_mem hL (lineThrough_mem hL hab)
    (mem_lineThrough_left L a b) (mem_lineThrough_right L a b) hab hb₁_ray
  have hc₁_ac := metricRay_subset_of_mem hL (lineThrough_mem hL hac)
    (mem_lineThrough_left L a c) (mem_lineThrough_right L a c) hac hc₁_ray
  have hc_not_ab : c ∉ lineThrough L a b := fun hc_ab ↦
    hnc ((areCollinear_iff_mem_lineThrough hL hab c).mpr hc_ab)
  obtain ⟨hl_ab₁_ab, hl_b₁b_ab⟩ := lineThrough_eq_of_metricBetween hL hab₁b
  have hc₁_not_ab : c₁ ∉ lineThrough L a b := fun hc₁_ab ↦ hc_not_ab
    (((eq_lineThrough_of_mem hL hac₁ (lineThrough_mem hL hac)
      (mem_lineThrough_left L a c) hc₁_ac).trans
      (eq_lineThrough_of_mem hL hac₁ (lineThrough_mem hL hab)
        (mem_lineThrough_left L a b) hc₁_ab).symm) ▸ mem_lineThrough_right L a c)
  have hnc_ab₁c₁ : ¬ AreCollinear L a b₁ c₁ := fun hcol ↦
    hc₁_not_ab (hl_ab₁_ab ▸ (areCollinear_iff_mem_lineThrough hL hab₁ c₁).mp hcol)
  have hcong := hN.areCongruentTriangles_of_sas hnc_ab₁c₁ hnc' hdb₁
    ((hG.ang_eq_of_mem_metricRay hab hac hb₁_sdiff hc₁_sdiff).symm.trans hang_a) hdc₁
  obtain ⟨_, _, _, _, _, _, hang_ab₁c₁, _⟩ := areCongruentTriangles_iff.mp hcong
  have hb₁c₁ := ne₂₃_of_not_areCollinear hL hnc_ab₁c₁
  obtain ⟨e, hc₁b₁e⟩ := hM.exists_metricBetween_ext hb₁c₁.symm
  have hb₁e := (metricBetween_iff.mp hc₁b₁e).2.1
  have hopp_c₁e_ab := hP.oppositeSide_of_metricBetween (lineThrough_mem hL hab)
    hb₁_ab hc₁_not_ab hc₁b₁e
  have hss_cc₁_ab := hP.sameSide_of_mem_metricRay (lineThrough_mem hL hab)
    (mem_lineThrough_left L a b) hc_not_ab hc₁_sdiff
  have hopp_ec_ab : OppositeSide L d (lineThrough L b₁ b) e c :=
    hl_b₁b_ab.symm ▸ hP.oppositeSide_of_oppositeSide_of_sameSide (lineThrough_mem hL hab)
      (hopp_c₁e_ab.symm hd) (hss_cc₁_ab.symm hd)
  have hang_eb₁b : ang e b₁ b = ang c b b₁ := by
    have hvert := hG.ang_eq_of_metricBetween_vertical (fun h ↦ hnc_ab₁c₁ h.perm₁₂) hab₁b hc₁b₁e
    rw [hG.ang_comm e b₁ b, ← hvert, hang_ab₁c₁, ← hang_b,
      ang_eq_of_metricBetween_mid hG hbc (hab₁b.symm hd), hG.ang_comm c b a]
  have he_b₁c₁ : e ∈ lineThrough L b₁ c₁ \ {b₁} :=
    ⟨(lineThrough_eq_of_metricBetween_mid hL hc₁b₁e).2.symm ▸
      mem_lineThrough_right L b₁ e, hb₁e.symm⟩
  have hpar_b₁c₁_bc := hN.areDisjointParallel_of_alternateInterior_eq
    (lineThrough_mem hL hb₁c₁) (lineThrough_mem hL hbc) (mem_lineThrough_left L b₁ c₁)
    (mem_lineThrough_left L b c) hb₁b he_b₁c₁ ⟨mem_lineThrough_right L b c, hbc.symm⟩
    hopp_ec_ab hang_eb₁b
  have hac₁c : MetricBetween L d a c₁ c := by
    rcases mem_metricRay_iff.mp hc₁_ray with rfl | rfl | hac₁c | hacc₁
    · exact False.elim (hac₁ rfl)
    · exact False.elim (Set.disjoint_left.mp (areDisjointParallel_iff.mp hpar_b₁c₁_bc).2.2.2
        (mem_lineThrough_right L b₁ c₁) (mem_lineThrough_right L b c₁))
    · exact hac₁c
    · exfalso
      have ha_not_b₁c₁ : a ∉ lineThrough L b₁ c₁ := fun ha_b₁c₁ ↦
        hnc_ab₁c₁ ((areCollinear_iff_mem_lineThrough hL hb₁c₁ a).mpr ha_b₁c₁).rot.rot
      have hopp_ab := hP.oppositeSide_of_metricBetween (lineThrough_mem hL hb₁c₁)
        (mem_lineThrough_left L b₁ c₁) ha_not_b₁c₁ hab₁b
      have hss_bc := sameSide_of_areDisjointParallel hM hpar_b₁c₁_bc
        (mem_lineThrough_left L b c) (mem_lineThrough_right L b c)
      have hopp_ac := hP.oppositeSide_of_oppositeSide_of_sameSide (lineThrough_mem hL hb₁c₁)
        hopp_ab hss_bc
      have hss_ca := hP.sameSide_of_metricBetween_mem_line (lineThrough_mem hL hb₁c₁)
        (mem_lineThrough_right L b₁ c₁) ha_not_b₁c₁ (hacc₁.symm hd)
      exact (hP.oppositeSide_iff_not_sameSide (lineThrough_mem hL hb₁c₁)
        ha_not_b₁c₁ (oppositeSide_iff.mp hopp_ac).2.1).mp hopp_ac (hss_ca.symm hd)
  have hnc_cab : ¬ AreCollinear L c a b := fun h ↦ hnc h.rot
  have hnc_cb₁b := hG.not_areCollinear_of_metricBetween_right hnc_cab hab₁b
  have hnc_b₁ac : ¬ AreCollinear L b₁ a c := fun h ↦
    (hG.not_areCollinear_of_metricBetween_left hnc_cab hab₁b) h.rot.perm₁₂
  have hnc_b₁c₁c := hG.not_areCollinear_of_metricBetween_right hnc_b₁ac hac₁c
  have hdef_eq₂ : angularDefect ang a' b' c' = angularDefect ang a b c := by
    simp only [angularDefect_apply, hang_a, hang_b, hang_c]
  refine ⟨c, b₁, b, hnc_cb₁b, ?_⟩
  linarith [hG.angularDefect_split hnc_cab hab₁b, hG.angularDefect_split hnc_b₁ac hac₁c,
    hcong.angularDefect_eq, hG.angularDefect_rot c a b, hG.angularDefect_perm₁₃ c a b₁,
    hG.angularDefect_perm₁₂ b₁ a c₁, hN.angularDefect_nonneg hnc_cb₁b,
    hN.angularDefect_nonneg hnc_b₁c₁c]

/-- **Seven-Way Equivalence of the Euclidean Parallel Postulate**: in any neutral geometry
$(L, d, \mathrm{ang})$ on $P$, Playfair's postulate, uniqueness of a disjoint parallel at a
single line-point pair, the converse alternate interior angle property, universal zero angular
defect, existence of a single non-collinear zero-defect triangle, existence of a rectangle, and
failure of AAA triangle congruence are all equivalent. -/
theorem IsNeutralGeometry.parallel_postulate_tfae (hN : IsNeutralGeometry L d ang) :
    [SatisfiesPlayfair L,
      ∃ l₀ ∈ L, ∃ p₀, p₀ ∉ l₀ ∧ ∀ m₁ m₂, p₀ ∈ m₁ → p₀ ∈ m₂ →
        AreDisjointParallel L l₀ m₁ → AreDisjointParallel L l₀ m₂ → m₁ = m₂,
      SatisfiesConverseAlternateInterior L d ang,
      HasZeroAngularDefect L ang,
      ∃ a b c : P, ¬ AreCollinear L a b c ∧ angularDefect ang a b c = 0,
      ∃ a b c d_pt : P, IsRectangle L d ang a b c d_pt,
      ¬ SatisfiesAAACongruence L d ang].TFAE := by
  tfae_have 1 → 2 := exists_unique_parallel_of_playfair hN
  tfae_have 2 → 6 := exists_isRectangle_of_exists_unique_parallel hN
  tfae_have 6 → 5 := exists_defect_zero_of_exists_isRectangle hN
  tfae_have 5 → 4 := hasZeroAngularDefect_of_exists_defect_zero hN
  tfae_have 4 → 1 := satisfiesPlayfair_of_hasZeroAngularDefect hN
  tfae_have 1 → 3 := satisfiesConverseAlternateInterior_of_playfair hN
  tfae_have 3 → 1 := satisfiesPlayfair_of_cai hN
  tfae_have 4 → 7 := not_satisfiesAAACongruence_of_zero_defect hN
  tfae_have 7 → 5 := exists_defect_zero_of_not_aaa hN
  tfae_finish

/-- In any neutral geometry, Playfair's postulate holds iff universal zero angular defect
holds. -/
theorem IsNeutralGeometry.satisfiesPlayfair_iff_hasZeroAngularDefect
    (hN : IsNeutralGeometry L d ang) : SatisfiesPlayfair L ↔ HasZeroAngularDefect L ang :=
  hN.parallel_postulate_tfae.out 1 4

/-- In any neutral geometry, Playfair's postulate holds iff there exists a rectangle. -/
theorem IsNeutralGeometry.satisfiesPlayfair_iff_exists_isRectangle
    (hN : IsNeutralGeometry L d ang) :
    SatisfiesPlayfair L ↔ ∃ a b c d_pt : P, IsRectangle L d ang a b c d_pt :=
  hN.parallel_postulate_tfae.out 1 6

/-- In any neutral geometry, Playfair's postulate holds iff the converse alternate interior
angle property holds. -/
theorem IsNeutralGeometry.satisfiesPlayfair_iff_satisfiesConverseAlternateInterior
    (hN : IsNeutralGeometry L d ang) :
    SatisfiesPlayfair L ↔ SatisfiesConverseAlternateInterior L d ang :=
  hN.parallel_postulate_tfae.out 1 3

/-- In any neutral geometry, Playfair's postulate holds iff AAA triangle congruence fails. -/
theorem IsNeutralGeometry.satisfiesPlayfair_iff_not_satisfiesAAACongruence
    (hN : IsNeutralGeometry L d ang) :
    SatisfiesPlayfair L ↔ ¬ SatisfiesAAACongruence L d ang :=
  hN.parallel_postulate_tfae.out 1 7
end CoreTheorems

section Witnesses
/-- Positive witness: the Euclidean plane `BirkhoffGeometry.euclideanPlaneLines` satisfies
Playfair's postulate. -/
theorem satisfiesPlayfair_euclideanPlane : SatisfiesPlayfair euclideanPlaneLines :=
  isNeutralGeometry_euclideanPlane.satisfiesPlayfair_iff_exists_isRectangle.mpr
    ⟨(0, 0), (1, 0), (1, 1), (0, 1), isRectangle_euclideanPlane_witness⟩

/-- Negative witness: the Lorentzian hyperboloid plane `BirkhoffGeometry.hyperboloidPlaneLines`
fails Playfair's postulate. -/
theorem not_satisfiesPlayfair_hyperboloidPlane : ¬ SatisfiesPlayfair hyperboloidPlaneLines := by
  intro hplay
  obtain ⟨l, hl, p, hp, m₁, m₂, hne, hp₁, hp₂, hpar₁, hpar₂⟩ :=
    exists_two_disjointParallels_hyperboloidPlane
  exact hne ((satisfiesPlayfair_iff.mp hplay) l hl p hp m₁ m₂ hp₁ hp₂ hpar₁ hpar₂)

/-- Positive witness: the Euclidean plane satisfies converse alternate interior angles. -/
theorem satisfiesConverseAlternateInterior_euclideanPlane :
    SatisfiesConverseAlternateInterior euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle :=
  isNeutralGeometry_euclideanPlane.satisfiesPlayfair_iff_satisfiesConverseAlternateInterior.mp
    satisfiesPlayfair_euclideanPlane

/-- Negative witness: the Lorentzian hyperboloid plane fails converse alternate interior angles. -/
theorem not_satisfiesConverseAlternateInterior_hyperboloidPlane :
    ¬ SatisfiesConverseAlternateInterior hyperboloidPlaneLines TauCeti.Hyperboloid.hyperboloidDist
      hyperboloidPlaneAngle :=
  fun hcai ↦ not_satisfiesPlayfair_hyperboloidPlane
    (isNeutralGeometry_hyperboloidPlane.satisfiesPlayfair_iff_satisfiesConverseAlternateInterior.mpr
      hcai)

/-- Positive witness: the Euclidean plane has universal zero angular defect. -/
theorem hasZeroAngularDefect_euclideanPlane :
    HasZeroAngularDefect euclideanPlaneLines euclideanPlaneAngle :=
  isNeutralGeometry_euclideanPlane.satisfiesPlayfair_iff_hasZeroAngularDefect.mp
    satisfiesPlayfair_euclideanPlane

/-- Negative witness: the Lorentzian hyperboloid plane does not have universal zero angular
defect. -/
theorem not_hasZeroAngularDefect_hyperboloidPlane :
    ¬ HasZeroAngularDefect hyperboloidPlaneLines hyperboloidPlaneAngle :=
  fun hz ↦ not_satisfiesPlayfair_hyperboloidPlane
    (isNeutralGeometry_hyperboloidPlane.satisfiesPlayfair_iff_hasZeroAngularDefect.mpr hz)

/-- Positive witness: the Lorentzian hyperboloid plane satisfies AAA triangle congruence. -/
theorem satisfiesAAACongruence_hyperboloidPlane :
    SatisfiesAAACongruence hyperboloidPlaneLines TauCeti.Hyperboloid.hyperboloidDist
      hyperboloidPlaneAngle :=
  not_not.mp fun hnaaa ↦ not_satisfiesPlayfair_hyperboloidPlane
    (isNeutralGeometry_hyperboloidPlane.satisfiesPlayfair_iff_not_satisfiesAAACongruence.mpr hnaaa)

/-- Negative witness: the Euclidean plane fails Angle-Angle-Angle (AAA) triangle congruence. -/
theorem not_satisfiesAAACongruence_euclideanPlane :
    ¬ SatisfiesAAACongruence euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle :=
  isNeutralGeometry_euclideanPlane.satisfiesPlayfair_iff_not_satisfiesAAACongruence.mp
    satisfiesPlayfair_euclideanPlane
end Witnesses

end BirkhoffGeometry
