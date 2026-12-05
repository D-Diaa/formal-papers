module

public import PaperLib.Geometry.Euclidean.BirkhoffPlane.Similarity

import PaperLib.Geometry.Neutral.LambertMonotonicity

/-!
# Orthogonal Coordinate Axes, Parallel Projection, and the Rectangular Distance Formula

First half of Section 2 of Birkhoff plane geometry in `namespace PaperLib.BirkhoffGeometry`:
canonical axial projections, orthogonal coordinate axis systems, rectangular coordinate maps,
perpendicular transfer across disjoint parallels and isometric parallel projection in Euclidean
neutral geometries, existence of orthogonal coordinate frames in any neutral geometry, rectangular
coordinate bijectivity, the synthetic Euclidean-neutral Pythagorean theorem, and exact two-point
Euclidean distance formulas in Birkhoff and Euclidean neutral geometries.

## Main declarations

- `PaperLib.BirkhoffGeometry.IsNeutralGeometry.axialProj`,
  `PaperLib.BirkhoffGeometry.IsOrthogonalAxes`,
  `PaperLib.BirkhoffGeometry.IsNeutralGeometry.rectCoordMap`: canonical axial projections,
  orthogonal coordinate axis systems, and rectangular coordinate maps.
- `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.arePerpendicular_of_areDisjointParallel`,
  `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.dist_perpFoot_eq_of_common_perp`, and
`PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.dist_perpFoot_eq_of_eq_or_areDisjointParallel`
  for perpendicular transfer across disjoint parallels and isometric parallel orthogonal
  projection.
- `PaperLib.BirkhoffGeometry.IsNeutralGeometry.exists_isOrthogonalAxes_of_mem`,
  `PaperLib.BirkhoffGeometry.IsNeutralGeometry.exists_isOrthogonalAxes`,
  `PaperLib.BirkhoffGeometry.IsNeutralGeometry.exists_isOrthogonalAxes_aligned`,
  `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.bijective_rectCoordMap`,
  `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.rectCoordEquiv`,
  `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.rectCoordEquiv`: existence of orthogonal axes and
  rectangular coordinate bijections.
- `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.pythagorean_of_not_areCollinear`,
  `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.pythagorean`,
  `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.pythagorean_isPerpFoot`,
  `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.pythagorean_perpFoot`,
  `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.dist_sq_eq_rectCoordEquiv`,
  `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.dist_sq_eq_rectCoordEquiv`,
  `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.comapDist_rectCoordEquiv`: Euclidean-neutral
  Pythagorean identities and exact rectangular two-point distance formulas.
- `PaperLib.BirkhoffGeometry.isOrthogonalAxes_euclideanPlane_std`,
  `PaperLib.BirkhoffGeometry.not_isOrthogonalAxes_euclideanPlane_shifted`,
  `PaperLib.BirkhoffGeometry.rectCoordEquiv_euclideanPlane_std_apply`: Euclidean plane coordinate
  benchmarks.

## References

- G. D. Birkhoff, *A Set of Postulates for Plane Geometry, Based on Scale and Protractor*, Ann.
  of Math. **33** (1932), 329–345, doi:10.2307/1968336.
- G. E. Martin, *The Foundations of Geometry and the Non-Euclidean Plane*, Undergraduate Texts in
  Mathematics, Springer, 1982, doi:10.1007/978-1-4612-5725-7.
- R. Hartshorne, *Geometry: Euclid and Beyond*, Undergraduate Texts in Mathematics, Springer,
  2000, doi:10.1007/978-0-387-22676-7.
-/

public section

open BirkhoffGeometry

namespace PaperLib.BirkhoffGeometry

section Definitions
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}

/-- Canonical axial projection $\pi_l : P \to l$ mapping $p$ to its orthogonal foot on $l \in L$. -/
@[expose] noncomputable def IsNeutralGeometry.axialProj (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) (p : P) : l := ⟨hN.perpFoot hl p, hN.perpFoot_mem hl p⟩

lemma IsNeutralGeometry.axialProj_def (hN : IsNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L)
    (p : P) :
    IsNeutralGeometry.axialProj hN hl p = ⟨hN.perpFoot hl p, hN.perpFoot_mem hl p⟩ := rfl

@[simp, grind =] lemma IsNeutralGeometry.coe_axialProj (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) (p : P) :
    ((IsNeutralGeometry.axialProj hN hl p : l) : P) = hN.perpFoot hl p := rfl

/-- On points $p \in l$, `axialProj` acts as the identity into $l$. -/
theorem IsNeutralGeometry.axialProj_of_mem (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) {p : P} (hp : p ∈ l) : IsNeutralGeometry.axialProj hN hl p = ⟨p, hp⟩ :=
  Subtype.ext ((hN.perpFoot_eq_self_iff hl).mpr hp)

@[simp, grind =] lemma IsNeutralGeometry.axialProj_coe (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) (x : l) : IsNeutralGeometry.axialProj hN hl x.1 = x :=
  IsNeutralGeometry.axialProj_of_mem hN hl x.2

/-- Characterization of `IsNeutralGeometry.axialProj hN hl p = q` via
`BirkhoffGeometry.IsPerpFoot`. -/
theorem IsNeutralGeometry.axialProj_eq_iff (hN : IsNeutralGeometry L d ang) {l : Set P}
    (hl : l ∈ L) {p : P} {q : l} :
    IsNeutralGeometry.axialProj hN hl p = q ↔ IsPerpFoot L ang p l q.1 :=
  ⟨fun h ↦ h ▸ hN.perpFoot_spec hl p, fun hq ↦ Subtype.ext (hN.perpFoot_unique hl hq).symm⟩

/-- For $p \notin l$, the line joining $p$ to `(IsNeutralGeometry.axialProj hN hl p).1` is
perpendicular to $l$. -/
theorem IsNeutralGeometry.arePerpendicular_lineThrough_axialProj (hN : IsNeutralGeometry L d ang)
    {l : Set P} (hl : l ∈ L) {p : P} (hp : p ∉ l) :
    ArePerpendicular L ang (lineThrough L p (IsNeutralGeometry.axialProj hN hl p).1) l :=
  hN.arePerpendicular_lineThrough_perpFoot hl hp

/-- An *orthogonal coordinate axis system* $(o, l_x, l_y, f_x, f_y)$ consists of perpendicular lines
$l_x \perp l_y$ in $L$ meeting at $o \in l_x \cap l_y$ with coordinate rulers $f_x, f_y$ for $d$
vanishing at $o$. -/
@[expose] def IsOrthogonalAxes (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ)
    (o : P) (lx ly : Set P) (fx : lx → ℝ) (fy : ly → ℝ) : Prop :=
  ArePerpendicular L ang lx ly ∧ ∃ (hox : o ∈ lx) (hoy : o ∈ ly),
    IsRulerFor d lx fx ∧ fx ⟨o, hox⟩ = 0 ∧ IsRulerFor d ly fy ∧ fy ⟨o, hoy⟩ = 0

lemma isOrthogonalAxes_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ)
    (o : P) (lx ly : Set P) (fx : lx → ℝ) (fy : ly → ℝ) : IsOrthogonalAxes L d ang o lx ly fx fy =
      (ArePerpendicular L ang lx ly ∧ ∃ (hox : o ∈ lx) (hoy : o ∈ ly),
        IsRulerFor d lx fx ∧ fx ⟨o, hox⟩ = 0 ∧ IsRulerFor d ly fy ∧ fy ⟨o, hoy⟩ = 0) := rfl

@[grind =] lemma isOrthogonalAxes_iff {o : P} {lx ly : Set P} {fx : lx → ℝ} {fy : ly → ℝ} :
    IsOrthogonalAxes L d ang o lx ly fx fy ↔
      ArePerpendicular L ang lx ly ∧ ∃ (hox : o ∈ lx) (hoy : o ∈ ly),
        IsRulerFor d lx fx ∧ fx ⟨o, hox⟩ = 0 ∧ IsRulerFor d ly fy ∧ fy ⟨o, hoy⟩ = 0 := Iff.rfl

section AxisProjections
variable {o : P} {lx ly : Set P} {fx : lx → ℝ} {fy : ly → ℝ}
/-- The axes of an orthogonal coordinate axis system are perpendicular. -/
theorem IsOrthogonalAxes.arePerpendicular (h : IsOrthogonalAxes L d ang o lx ly fx fy) :
    ArePerpendicular L ang lx ly := h.1

/-- The first coordinate axis $l_x$ belongs to $L$. -/
theorem IsOrthogonalAxes.lineX_mem (h : IsOrthogonalAxes L d ang o lx ly fx fy) : lx ∈ L :=
  h.arePerpendicular.mem_left

/-- The second coordinate axis $l_y$ belongs to $L$. -/
theorem IsOrthogonalAxes.lineY_mem (h : IsOrthogonalAxes L d ang o lx ly fx fy) : ly ∈ L :=
  h.arePerpendicular.mem_right

/-- The origin $o$ belongs to $l_x$. -/
theorem IsOrthogonalAxes.origin_mem_left (h : IsOrthogonalAxes L d ang o lx ly fx fy) : o ∈ lx :=
  h.2.choose

/-- The origin $o$ belongs to $l_y$. -/
theorem IsOrthogonalAxes.origin_mem_right (h : IsOrthogonalAxes L d ang o lx ly fx fy) : o ∈ ly :=
  h.2.choose_spec.choose

/-- The origin $o$ belongs to $l_x \cap l_y$. -/
theorem IsOrthogonalAxes.origin_mem_inter (h : IsOrthogonalAxes L d ang o lx ly fx fy) :
    o ∈ lx ∩ ly := ⟨h.origin_mem_left, h.origin_mem_right⟩

/-- The map $f_x$ is a coordinate ruler for $(l_x, d)$. -/
theorem IsOrthogonalAxes.isRulerFor_left (h : IsOrthogonalAxes L d ang o lx ly fx fy) :
    IsRulerFor d lx fx := h.2.choose_spec.choose_spec.1

/-- The map $f_y$ is a coordinate ruler for $(l_y, d)$. -/
theorem IsOrthogonalAxes.isRulerFor_right (h : IsOrthogonalAxes L d ang o lx ly fx fy) :
    IsRulerFor d ly fy := h.2.choose_spec.choose_spec.2.2.1

/-- The first coordinate ruler $f_x$ vanishes at $o \in l_x$. -/
theorem IsOrthogonalAxes.ruler_origin_left_of_mem (h : IsOrthogonalAxes L d ang o lx ly fx fy)
    (hox : o ∈ lx) : fx ⟨o, hox⟩ = 0 := h.2.choose_spec.choose_spec.2.1

/-- Evaluation `fx ⟨o, h.origin_mem_left⟩ = 0`. -/
theorem IsOrthogonalAxes.ruler_origin_left (h : IsOrthogonalAxes L d ang o lx ly fx fy) :
    fx ⟨o, h.origin_mem_left⟩ = 0 := h.ruler_origin_left_of_mem h.origin_mem_left

/-- The second coordinate ruler $f_y$ vanishes at $o \in l_y$. -/
theorem IsOrthogonalAxes.ruler_origin_right_of_mem (h : IsOrthogonalAxes L d ang o lx ly fx fy)
    (hoy : o ∈ ly) : fy ⟨o, hoy⟩ = 0 := h.2.choose_spec.choose_spec.2.2.2

/-- Evaluation `fy ⟨o, h.origin_mem_right⟩ = 0`. -/
theorem IsOrthogonalAxes.ruler_origin_right (h : IsOrthogonalAxes L d ang o lx ly fx fy) :
    fy ⟨o, h.origin_mem_right⟩ = 0 := h.ruler_origin_right_of_mem h.origin_mem_right

/-- Swapping $(l_x, f_x)$ and $(l_y, f_y)$ preserves `PaperLib.BirkhoffGeometry.IsOrthogonalAxes`.
-/
theorem IsOrthogonalAxes.symm (hsym : ∀ x y z : P, ang x y z = ang z y x)
    (h : IsOrthogonalAxes L d ang o lx ly fx fy) : IsOrthogonalAxes L d ang o ly lx fy fx :=
  ⟨h.arePerpendicular.symm hsym, h.origin_mem_right, h.origin_mem_left,
    h.isRulerFor_right, h.ruler_origin_right, h.isRulerFor_left, h.ruler_origin_left⟩
end AxisProjections

/-- The *rectangular coordinate map* $p \mapsto (f_x(\pi_{l_x}(p)), f_y(\pi_{l_y}(p)))$. -/
@[expose] noncomputable def IsNeutralGeometry.rectCoordMap (hN : IsNeutralGeometry L d ang)
    {lx ly : Set P} (hlx : lx ∈ L) (hly : ly ∈ L) (fx : lx → ℝ) (fy : ly → ℝ) (p : P) : ℝ × ℝ :=
  (fx (IsNeutralGeometry.axialProj hN hlx p), fy (IsNeutralGeometry.axialProj hN hly p))

lemma IsNeutralGeometry.rectCoordMap_def (hN : IsNeutralGeometry L d ang) {lx ly : Set P}
    (hlx : lx ∈ L) (hly : ly ∈ L) (fx : lx → ℝ) (fy : ly → ℝ) :
    IsNeutralGeometry.rectCoordMap hN hlx hly fx fy =
      fun p ↦ (fx (IsNeutralGeometry.axialProj hN hlx p),
        fy (IsNeutralGeometry.axialProj hN hly p)) := rfl

@[simp, grind =] lemma IsNeutralGeometry.rectCoordMap_apply (hN : IsNeutralGeometry L d ang)
    {lx ly : Set P} (hlx : lx ∈ L) (hly : ly ∈ L) (fx : lx → ℝ) (fy : ly → ℝ) (p : P) :
    IsNeutralGeometry.rectCoordMap hN hlx hly fx fy p =
      (fx (IsNeutralGeometry.axialProj hN hlx p),
        fy (IsNeutralGeometry.axialProj hN hly p)) := rfl

end Definitions

section ParallelProjection
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}

private abbrev mltL (L : Set (Set P)) (a b : P) := mem_lineThrough_left L a b

private abbrev mltR (L : Set (Set P)) (a b : P) := mem_lineThrough_right L a b

private lemma exists_mem_sdiff_line (hM : IsMetricGeometry L d) {l : Set P} (hl : l ∈ L) (p : P) :
    ∃ q : P, q ∈ l \ {p} := by
  obtain ⟨f, hf⟩ := (hasRulerPostulate_iff.mp hM.hasRulerPostulate) l hl
  by_cases hp : p ∈ l
  · obtain ⟨q, hq⟩ := hf.surjective (f ⟨p, hp⟩ + 1); exact ⟨q.1, q.2, fun h ↦ by subst h; linarith⟩
  · obtain ⟨q, hq⟩ := hM.isIncidenceGeometry.nonempty_of_mem hl; exact ⟨q, hq, fun h ↦ hp (h ▸ hq)⟩

private lemma exists_oppositeSide_on_line (hP : IsPaschGeometry L d) {m t : Set P}
    (hm : m ∈ L) (ht : t ∈ L) (hne : m ≠ t) {p b : P} (hpm : p ∈ m) (hpt : p ∈ t) (hbt : b ∉ t) :
    ∃ a ∈ m \ {p}, OppositeSide L d t a b := by
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  obtain ⟨x, hx⟩ := exists_mem_sdiff_line hM hm p; have hpx : p ≠ x := fun h ↦ hx.2 h.symm
  have hxt : x ∉ t := fun hxt ↦
    hx.2 (subsingleton_inter_of_mem_ne hL hm ht hne ⟨hx.1, hxt⟩ ⟨hpm, hpt⟩)
  by_cases hss : SameSide L d t x b
  · obtain ⟨y, hxpy⟩ := hM.exists_metricBetween_ext hpx.symm
    have hym : y ∈ m := (eq_lineThrough_of_mem hL hpx hm hpm hx.1).symm ▸
      (lineThrough_eq_of_metricBetween_mid hL hxpy).2 ▸ mltR L p y
    exact ⟨y, ⟨hym, (metricBetween_iff.mp hxpy).2.1.symm⟩,
      hP.oppositeSide_of_oppositeSide_of_sameSide ht
        ((hP.oppositeSide_of_metricBetween ht hpt hxt hxpy).symm hd) hss⟩
  · exact ⟨x, hx, (hP.oppositeSide_iff_not_sameSide ht hxt hbt).mpr hss⟩

/-- **Perpendicular Transfer Across Disjoint Parallels**: in any Euclidean neutral geometry, if
$l_1$ and $l_2$ are disjointly parallel and $t \perp l_1$, then $t \perp l_2$. -/
theorem IsEuclideanNeutralGeometry.arePerpendicular_of_areDisjointParallel
    (hE : IsEuclideanNeutralGeometry L d ang) {l₁ l₂ t : Set P}
    (hpar : AreDisjointParallel L l₁ l₂) (hperp : ArePerpendicular L ang t l₁) :
    ArePerpendicular L ang t l₂ := by
  have hN := hE.isNeutralGeometry; have hG := hN.1; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  obtain ⟨hl₁, hl₂, _, hdisj⟩ := areDisjointParallel_iff.mp hpar; have ht := hperp.mem_left
  obtain ⟨a, ⟨hat, hal₁⟩, _⟩ := hL.existsUnique_mem_inter_of_arePerpendicular hperp
  have ha_not_l₂ : a ∉ l₂ := fun ha₂ ↦ Set.disjoint_left.mp hdisj hal₁ ha₂
  have ht_ne_l₂ : t ≠ l₂ := fun heq ↦ ha_not_l₂ (heq ▸ hat)
  have hnot_disj : ¬ Disjoint t l₂ := fun hdisj_t ↦ hperp.ne <|
    (satisfiesPlayfair_iff.mp hE.satisfiesPlayfair) l₂ hl₂ a ha_not_l₂ t l₁ hat hal₁
      (areDisjointParallel_iff.mpr ⟨hl₂, ht, ht_ne_l₂.symm, hdisj_t.symm⟩)
      (areDisjointParallel_symm hpar)
  obtain ⟨b, hbt, hbl₂⟩ := Set.not_disjoint_iff.mp hnot_disj
  have hab : a ≠ b := fun h ↦ ha_not_l₂ (h ▸ hbl₂)
  have ht_eq : t = lineThrough L a b := eq_lineThrough_of_mem hL hab ht hat hbt
  obtain ⟨x, hx⟩ := exists_mem_sdiff_line hM hl₁ a
  have hxt : x ∉ t := fun hxt ↦
    hx.2 (subsingleton_inter_of_mem_ne hL hl₁ ht hperp.ne.symm ⟨hx.1, hxt⟩ ⟨hal₁, hat⟩)
  obtain ⟨y, hy, hopp_yx⟩ := exists_oppositeSide_on_line hP hl₂ ht ht_ne_l₂.symm hbl₂ hbt hxt
  have hcai := hN.satisfiesPlayfair_iff_satisfiesConverseAlternateInterior.mp hE.satisfiesPlayfair
  have hang_eq := (satisfiesConverseAlternateInterior_iff.mp hcai) l₁ l₂ hpar a hal₁ b hbl₂
    x hx y hy (ht_eq ▸ hopp_yx.symm hM.isDistanceFunction)
  have hang_xab := (hG.ang_comm x a b).trans <|
    hG.ang_eq_pi_div_two_of_arePerpendicular hperp ⟨hat, hal₁⟩ ⟨hbt, hab.symm⟩ hx
  exact arePerpendicular_iff.mpr ⟨ht, hl₂, ht_ne_l₂, b, ⟨hbt, hbl₂⟩, a, ⟨hat, hab⟩, y, hy,
    (hG.ang_comm a b y).trans (hang_eq.symm.trans hang_xab)⟩

/-- Left-hand variant of `arePerpendicular_of_areDisjointParallel`: if $l_1 \parallel l_2$ and
$l_1 \perp t$, then $l_2 \perp t$. -/
theorem IsEuclideanNeutralGeometry.arePerpendicular_left_of_areDisjointParallel
    (hE : IsEuclideanNeutralGeometry L d ang) {l₁ l₂ t : Set P}
    (hpar : AreDisjointParallel L l₁ l₂) (hperp : ArePerpendicular L ang l₁ t) :
    ArePerpendicular L ang l₂ t :=
  (IsEuclideanNeutralGeometry.arePerpendicular_of_areDisjointParallel hE hpar
    (hperp.symm hE.isNeutralGeometry.1.ang_comm)).symm hE.isNeutralGeometry.1.ang_comm

/-- **Isometric Parallel Orthogonal Projection**: in any Euclidean neutral geometry, if $l, m \in L$
are equal or disjointly parallel, then $d(\pi_l(z_1), \pi_l(z_2)) = d(z_1, z_2)$ for all
$z_1, z_2 \in m$. -/
theorem IsEuclideanNeutralGeometry.dist_perpFoot_eq_of_eq_or_areDisjointParallel
    (hE : IsEuclideanNeutralGeometry L d ang) {l m : Set P} (hl : l ∈ L) (hm : m ∈ L)
    (hlm : l = m ∨ AreDisjointParallel L l m) {z₁ z₂ : P} (hz₁ : z₁ ∈ m) (hz₂ : z₂ ∈ m) :
    d (hE.isNeutralGeometry.perpFoot hl z₁) (hE.isNeutralGeometry.perpFoot hl z₂) = d z₁ z₂ := by
  have hN := hE.isNeutralGeometry; have hG := hN.1; have hM := hG.isPaschGeometry.isMetricGeometry
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  rcases hlm with rfl | hpar
  · rw [(hN.perpFoot_eq_self_iff hl).mpr hz₁, (hN.perpFoot_eq_self_iff hl).mpr hz₂]
  obtain rfl | hz₁₂ := eq_or_ne z₁ z₂; · rw [hd.self, hd.self]
  have hdisj := (areDisjointParallel_iff.mp hpar).2.2.2
  have hz₁_nl : z₁ ∉ l := fun h ↦ Set.disjoint_left.mp hdisj h hz₁
  have hz₂_nl : z₂ ∉ l := fun h ↦ Set.disjoint_left.mp hdisj h hz₂
  set w₁ := hN.perpFoot hl z₁; set w₂ := hN.perpFoot hl z₂
  have hw₁ : w₁ ∈ l := hN.perpFoot_mem hl z₁; have hw₂ : w₂ ∈ l := hN.perpFoot_mem hl z₂
  have hz₁w₁ : z₁ ≠ w₁ := fun h ↦ hz₁_nl (h ▸ hw₁); have hz₂w₂ : z₂ ≠ w₂ := fun h ↦ hz₂_nl (h ▸ hw₂)
  have hperp₁_l : ArePerpendicular L ang (lineThrough L z₁ w₁) l :=
    hN.arePerpendicular_lineThrough_perpFoot hl hz₁_nl
  have hperp₂_l : ArePerpendicular L ang (lineThrough L z₂ w₂) l :=
    hN.arePerpendicular_lineThrough_perpFoot hl hz₂_nl
  have hperp₁_m :=
    IsEuclideanNeutralGeometry.arePerpendicular_of_areDisjointParallel hE hpar hperp₁_l
  have hperp₂_m :=
    IsEuclideanNeutralGeometry.arePerpendicular_of_areDisjointParallel hE hpar hperp₂_l
  have hw₁₂ : w₁ ≠ w₂ := fun hw_eq ↦ hz₁₂ <| subsingleton_inter_of_mem_ne hL hperp₁_m.mem_left hm
    hperp₁_m.ne ⟨mltL L z₁ w₁, hz₁⟩ ⟨((hG.existsUnique_arePerpendicular_mem hl hw₁).unique
      ⟨mltR L z₁ w₁, hperp₁_l.symm hG.ang_comm⟩
      ⟨hw_eq ▸ mltR L z₂ w₂, hperp₂_l.symm hG.ang_comm⟩) ▸ mltL L z₂ w₂, hz₂⟩
  have hl_eq : l = lineThrough L w₁ w₂ := eq_lineThrough_of_mem hL hw₁₂ hl hw₁ hw₂
  have ht_ne : lineThrough L z₁ w₁ ≠ lineThrough L z₂ w₂ := fun ht_eq ↦
    hw₁₂ (subsingleton_inter_of_mem_ne hL hperp₁_l.mem_left hl hperp₁_l.ne
      ⟨mltR L z₁ w₁, hw₁⟩ ⟨ht_eq ▸ mltR L z₂ w₂, hw₂⟩)
  have hpar_t := hN.areDisjointParallel_of_arePerpendicular ht_ne.symm hperp₂_l hperp₁_l
  have hLmb : IsLambertQuad L d ang w₁ w₂ z₂ z₁ := isLambertQuad_iff.mpr
    ⟨hw₁₂, hz₂w₂.symm, hl_eq ▸ sameSide_of_areDisjointParallel hM hpar hz₁ hz₂,
      lineThrough_comm L w₂ z₂ ▸ sameSide_of_areDisjointParallel hM hpar_t
        (mltL L z₁ w₁) (mltR L z₁ w₁),
      hG.ang_eq_pi_div_two_of_arePerpendicular hperp₁_l ⟨mltR L z₁ w₁, hw₁⟩
        ⟨mltL L z₁ w₁, hz₁w₁⟩ ⟨hw₂, hw₁₂.symm⟩,
      hG.ang_eq_pi_div_two_of_arePerpendicular (hperp₂_l.symm hG.ang_comm)
        ⟨hw₂, mltR L z₂ w₂⟩ ⟨hw₁, hw₁₂⟩ ⟨mltL L z₂ w₂, hz₂w₂⟩,
      hG.ang_eq_pi_div_two_of_arePerpendicular hperp₂_m ⟨mltL L z₂ w₂, hz₂⟩
        ⟨mltR L z₂ w₂, hz₂w₂.symm⟩ ⟨hz₁, hz₁₂⟩⟩
  exact (hN.opposite_sides_eq_of_isRectangle (hE.isRectangle_of_isLambertQuad hLmb)).1.trans
    (hd.comm z₂ z₁)

/-- Common-perpendicular formulation of `dist_perpFoot_eq_of_eq_or_areDisjointParallel`. -/
theorem IsEuclideanNeutralGeometry.dist_perpFoot_eq_of_common_perp
    (hE : IsEuclideanNeutralGeometry L d ang) {l m : Set P} (hl : l ∈ L) (hm : m ∈ L)
    (hlm : l = m ∨ (AreDisjointParallel L l m ∧
      ∃ n : Set P, ArePerpendicular L ang n l ∧ ArePerpendicular L ang n m))
    {z₁ z₂ : P} (hz₁ : z₁ ∈ m) (hz₂ : z₂ ∈ m) :
    d (hE.isNeutralGeometry.perpFoot hl z₁) (hE.isNeutralGeometry.perpFoot hl z₂) = d z₁ z₂ :=
  IsEuclideanNeutralGeometry.dist_perpFoot_eq_of_eq_or_areDisjointParallel hE hl hm
    (hlm.imp id And.left) hz₁ hz₂

end ParallelProjection

section ExistenceAndBijectivity
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}

private lemma isRulerFor_sub_const {l : Set P} {g : l → ℝ} (hg : IsRulerFor d l g) (c : ℝ) :
    IsRulerFor d l (fun x ↦ g x - c) :=
  isRulerFor_iff.mpr ⟨⟨fun _ _ h ↦ hg.injective (by linarith), fun r ↦ by
    obtain ⟨x, hx⟩ := hg.surjective (r + c); exact ⟨x, by linarith⟩⟩,
    fun x y ↦ by rw [sub_sub_sub_cancel_right]; exact hg.abs_sub_eq x y⟩

private lemma isRulerFor_neg {l : Set P} {g : l → ℝ} (hg : IsRulerFor d l g) :
    IsRulerFor d l (fun x ↦ -g x) :=
  isRulerFor_iff.mpr ⟨⟨fun _ _ h ↦ hg.injective (neg_inj.mp h), fun r ↦ by
    obtain ⟨x, hx⟩ := hg.surjective (-r); exact ⟨x, by linarith⟩⟩,
    fun x y ↦ by rw [show -g x - -g y = -(g x - g y) by ring, abs_neg, hg.abs_sub_eq]⟩

/-- **Existence of Orthogonal Coordinate Axes Along a Prescribed First Axis**. -/
theorem IsNeutralGeometry.exists_isOrthogonalAxes_of_mem (hN : IsNeutralGeometry L d ang)
    {o : P} {lx : Set P} (hlx : lx ∈ L) (hox : o ∈ lx) :
    ∃ (ly : Set P) (fx : lx → ℝ) (fy : ly → ℝ), IsOrthogonalAxes L d ang o lx ly fx fy := by
  have hG := hN.1; have hR := hG.isPaschGeometry.isMetricGeometry.hasRulerPostulate
  obtain ⟨ly, ⟨hoy, hperp⟩, _⟩ := hG.existsUnique_arePerpendicular_mem hlx hox
  obtain ⟨gx, hgx⟩ := (hasRulerPostulate_iff.mp hR) lx hlx
  obtain ⟨gy, hgy⟩ := (hasRulerPostulate_iff.mp hR) ly hperp.mem_right
  exact ⟨ly, fun a ↦ gx a - gx ⟨o, hox⟩, fun b ↦ gy b - gy ⟨o, hoy⟩, hperp, hox, hoy,
    isRulerFor_sub_const hgx _, sub_self _, isRulerFor_sub_const hgy _, sub_self _⟩

/-- **Existence of Orthogonal Coordinate Axes at Any Origin**. -/
theorem IsNeutralGeometry.exists_isOrthogonalAxes (hN : IsNeutralGeometry L d ang) (o : P) :
    ∃ (lx ly : Set P) (fx : lx → ℝ) (fy : ly → ℝ), IsOrthogonalAxes L d ang o lx ly fx fy := by
  have hL := hN.1.isPaschGeometry.isMetricGeometry.isIncidenceGeometry
  have : Nontrivial P := hL.nontrivial; obtain ⟨q, hqo⟩ := exists_ne o
  obtain ⟨ly, fx, fy, hAxes⟩ := IsNeutralGeometry.exists_isOrthogonalAxes_of_mem hN
    (lineThrough_mem hL hqo.symm) (mltL L o q)
  exact ⟨lineThrough L o q, ly, fx, fy, hAxes⟩

/-- **Aligned-Ray Existence of Orthogonal Coordinate Axes**: for $p \neq o$, there exists an
orthogonal axis system at $o$ with $p \in l_x$ and $f_x(p) > 0$. -/
theorem IsNeutralGeometry.exists_isOrthogonalAxes_aligned (hN : IsNeutralGeometry L d ang)
    {o p : P} (hpo : p ≠ o) : ∃ (lx ly : Set P) (fx : lx → ℝ) (fy : ly → ℝ) (hp : p ∈ lx),
      IsOrthogonalAxes L d ang o lx ly fx fy ∧ 0 < fx ⟨p, hp⟩ := by
  have hM := hN.1.isPaschGeometry.isMetricGeometry
  have hlx := lineThrough_mem hM.isIncidenceGeometry hpo.symm
  have hox := mltL L o p; have hp := mltR L o p
  obtain ⟨ly, fx₀, fy, hAxes₀⟩ :=
    IsNeutralGeometry.exists_isOrthogonalAxes_of_mem hN hlx hox
  have hfx_ne : fx₀ ⟨p, hp⟩ ≠ 0 := by
    have habs := hAxes₀.isRulerFor_left.abs_sub_eq ⟨p, hp⟩ ⟨o, hox⟩
    rw [hAxes₀.ruler_origin_left_of_mem hox, sub_zero] at habs
    exact fun h0 ↦ (hM.isDistanceFunction.pos_of_ne hpo).ne' (habs.symm.trans (by simp [h0]))
  rcases lt_or_gt_of_ne hfx_ne with hneg | hpos
  · exact ⟨lineThrough L o p, ly, fun a ↦ -fx₀ a, fy, hp, ⟨hAxes₀.arePerpendicular, hox,
      hAxes₀.origin_mem_right, isRulerFor_neg hAxes₀.isRulerFor_left,
      by simp [hAxes₀.ruler_origin_left_of_mem hox], hAxes₀.isRulerFor_right,
      hAxes₀.ruler_origin_right⟩, by linarith⟩
  · exact ⟨lineThrough L o p, ly, fx₀, fy, hp, hAxes₀, hpos⟩

/-- Specialization of `exists_isOrthogonalAxes_of_mem` to Birkhoff geometries. -/
theorem IsBirkhoffGeometry.exists_isOrthogonalAxes_of_mem (hB : IsBirkhoffGeometry L d ang)
    {o : P} {lx : Set P} (hlx : lx ∈ L) (hox : o ∈ lx) :
    ∃ (ly : Set P) (fx : lx → ℝ) (fy : ly → ℝ), IsOrthogonalAxes L d ang o lx ly fx fy :=
  IsNeutralGeometry.exists_isOrthogonalAxes_of_mem hB.isNeutralGeometry hlx hox

/-- Specialization of `exists_isOrthogonalAxes` to Birkhoff geometries. -/
theorem IsBirkhoffGeometry.exists_isOrthogonalAxes (hB : IsBirkhoffGeometry L d ang) (o : P) :
    ∃ (lx ly : Set P) (fx : lx → ℝ) (fy : ly → ℝ), IsOrthogonalAxes L d ang o lx ly fx fy :=
  IsNeutralGeometry.exists_isOrthogonalAxes hB.isNeutralGeometry o

/-- Specialization of `exists_isOrthogonalAxes_aligned` to Birkhoff geometries. -/
theorem IsBirkhoffGeometry.exists_isOrthogonalAxes_aligned (hB : IsBirkhoffGeometry L d ang)
    {o p : P} (hpo : p ≠ o) : ∃ (lx ly : Set P) (fx : lx → ℝ) (fy : ly → ℝ) (hp : p ∈ lx),
      IsOrthogonalAxes L d ang o lx ly fx fy ∧ 0 < fx ⟨p, hp⟩ :=
  IsNeutralGeometry.exists_isOrthogonalAxes_aligned hB.isNeutralGeometry hpo

/-- Fiber characterization of `perpFoot`: if $m \perp l$ at $a \in l \cap m$, then
$\pi_l(p) = a \iff p \in m$. -/
lemma IsNeutralGeometry.perpFoot_eq_iff_mem_perpLine (hN : IsNeutralGeometry L d ang)
    {l m : Set P} (hl : l ∈ L) {a : P} (hal : a ∈ l) (ham : a ∈ m)
    (hperp : ArePerpendicular L ang m l) {p : P} : hN.perpFoot hl p = a ↔ p ∈ m := by
  have hG := hN.1; have hL := hG.isPaschGeometry.isMetricGeometry.isIncidenceGeometry
  refine ⟨fun hfoot ↦ ?_, fun hpm ↦ ?_⟩
  · by_cases hpl : p ∈ l
    · rw [(hN.perpFoot_eq_self_iff hl).mpr hpl] at hfoot; exact hfoot ▸ ham
    · have hp_perp := hfoot ▸ hN.arePerpendicular_lineThrough_perpFoot hl hpl
      exact ((hG.existsUnique_arePerpendicular_mem hl hal).unique
        ⟨mltR L p a, hp_perp.symm hG.ang_comm⟩ ⟨ham, hperp.symm hG.ang_comm⟩) ▸ mltL L p a
  · obtain rfl | hpa := eq_or_ne p a; · exact (hN.perpFoot_eq_self_iff hl).mpr hal
    have hm_eq := eq_lineThrough_of_mem hL hpa hperp.mem_left hpm ham
    exact (hN.perpFoot_unique hl (isPerpFoot_iff.mpr ⟨hl, hal, Or.inr ⟨hpa, hm_eq ▸ hperp⟩⟩)).symm

section FrameEvaluations
variable {o : P} {lx ly : Set P} {fx : lx → ℝ} {fy : ly → ℝ}

/-- Every point on $l_x$ projects orthogonally to the origin $o$ on $l_y$. -/
theorem IsNeutralGeometry.axialProj_right_of_mem_left (hN : IsNeutralGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) {a : P} (ha : a ∈ lx) :
    IsNeutralGeometry.axialProj hN hAxes.lineY_mem a = ⟨o, hAxes.origin_mem_right⟩ :=
  Subtype.ext ((IsNeutralGeometry.perpFoot_eq_iff_mem_perpLine hN hAxes.lineY_mem
    hAxes.origin_mem_right hAxes.origin_mem_left hAxes.arePerpendicular).mpr ha)

/-- Every point on $l_y$ projects orthogonally to the origin $o$ on $l_x$. -/
theorem IsNeutralGeometry.axialProj_left_of_mem_right (hN : IsNeutralGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) {b : P} (hb : b ∈ ly) :
    IsNeutralGeometry.axialProj hN hAxes.lineX_mem b = ⟨o, hAxes.origin_mem_left⟩ :=
  IsNeutralGeometry.axialProj_right_of_mem_left hN (hAxes.symm hN.1.ang_comm) hb

/-- In any neutral geometry, `rectCoordMap` maps $a \in l_x$ to $(f_x(a), 0)$. -/
theorem IsNeutralGeometry.rectCoordMap_of_mem_left (hN : IsNeutralGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) {a : P} (ha : a ∈ lx) :
    IsNeutralGeometry.rectCoordMap hN hAxes.lineX_mem hAxes.lineY_mem fx fy a =
      (fx ⟨a, ha⟩, 0) := by
  rw [IsNeutralGeometry.rectCoordMap_apply,
    IsNeutralGeometry.axialProj_of_mem hN hAxes.lineX_mem ha,
    IsNeutralGeometry.axialProj_right_of_mem_left hN hAxes ha, hAxes.ruler_origin_right]

/-- In any neutral geometry, `rectCoordMap` maps $b \in l_y$ to $(0, f_y(b))$. -/
theorem IsNeutralGeometry.rectCoordMap_of_mem_right (hN : IsNeutralGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) {b : P} (hb : b ∈ ly) :
    IsNeutralGeometry.rectCoordMap hN hAxes.lineX_mem hAxes.lineY_mem fx fy b =
      (0, fy ⟨b, hb⟩) := by
  rw [IsNeutralGeometry.rectCoordMap_apply,
    IsNeutralGeometry.axialProj_left_of_mem_right hN hAxes hb,
    IsNeutralGeometry.axialProj_of_mem hN hAxes.lineY_mem hb, hAxes.ruler_origin_left]

/-- In any neutral geometry, `rectCoordMap` maps the origin $o$ to $(0, 0)$. -/
theorem IsNeutralGeometry.rectCoordMap_origin (hN : IsNeutralGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) :
    IsNeutralGeometry.rectCoordMap hN hAxes.lineX_mem hAxes.lineY_mem fx fy o = (0, 0) := by
  rw [IsNeutralGeometry.rectCoordMap_of_mem_left hN hAxes hAxes.origin_mem_left,
    hAxes.ruler_origin_left]

private lemma existsUnique_perpFoot_pair (hE : IsEuclideanNeutralGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) (a : lx) (b : ly) :
    ∃! p : P, IsNeutralGeometry.axialProj hE.isNeutralGeometry hAxes.lineX_mem p = a ∧
      IsNeutralGeometry.axialProj hE.isNeutralGeometry hAxes.lineY_mem p = b := by
  have hN := hE.isNeutralGeometry; have hG := hN.1
  have hL := hG.isPaschGeometry.isMetricGeometry.isIncidenceGeometry
  obtain ⟨my, ⟨ha_my, hperp_lx_my⟩, _⟩ := hG.existsUnique_arePerpendicular_mem hAxes.lineX_mem a.2
  obtain ⟨mx, ⟨hb_mx, hperp_ly_mx⟩, _⟩ := hG.existsUnique_arePerpendicular_mem hAxes.lineY_mem b.2
  have hperp_my_lx := hperp_lx_my.symm hG.ang_comm; have hperp_mx_ly := hperp_ly_mx.symm hG.ang_comm
  have hmx_perp_my : ArePerpendicular L ang mx my := by
    by_cases h_eq : ly = my; · exact h_eq ▸ hperp_mx_ly
    exact IsEuclideanNeutralGeometry.arePerpendicular_of_areDisjointParallel hE
      (hN.areDisjointParallel_of_arePerpendicular h_eq (hAxes.arePerpendicular.symm hG.ang_comm)
        hperp_my_lx) hperp_mx_ly
  have hiff (p : P) : (IsNeutralGeometry.axialProj hN hAxes.lineX_mem p = a ∧
      IsNeutralGeometry.axialProj hN hAxes.lineY_mem p = b) ↔ p ∈ mx ∩ my := by
    rw [Subtype.ext_iff, Subtype.ext_iff, IsNeutralGeometry.coe_axialProj,
      IsNeutralGeometry.coe_axialProj,
      IsNeutralGeometry.perpFoot_eq_iff_mem_perpLine hN hAxes.lineX_mem a.2 ha_my hperp_my_lx,
      IsNeutralGeometry.perpFoot_eq_iff_mem_perpLine hN hAxes.lineY_mem b.2 hb_mx hperp_mx_ly,
      Set.mem_inter_iff, and_comm]
  simpa only [hiff] using hL.existsUnique_mem_inter_of_arePerpendicular hmx_perp_my

/-- **Bijectivity of Rectangular Coordinates**: in any Euclidean neutral geometry, `rectCoordMap`
is bijective for any orthogonal coordinate axis system. -/
theorem IsEuclideanNeutralGeometry.bijective_rectCoordMap
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) :
    Function.Bijective
      (IsNeutralGeometry.rectCoordMap hE.isNeutralGeometry hAxes.lineX_mem hAxes.lineY_mem fx fy) :=
  ⟨fun _ _ hpq ↦ (existsUnique_perpFoot_pair hE hAxes _ _).unique ⟨rfl, rfl⟩
    ⟨(hAxes.isRulerFor_left.injective (Prod.mk.inj hpq).1).symm,
     (hAxes.isRulerFor_right.injective (Prod.mk.inj hpq).2).symm⟩,
   fun ⟨x, y⟩ ↦ by
    obtain ⟨a, rfl⟩ := hAxes.isRulerFor_left.surjective x
    obtain ⟨b, rfl⟩ := hAxes.isRulerFor_right.surjective y
    obtain ⟨p, ⟨hpx, hpy⟩, _⟩ := existsUnique_perpFoot_pair hE hAxes a b
    exact ⟨p, by rw [IsNeutralGeometry.rectCoordMap_apply, hpx, hpy]⟩⟩

/-- Bundled rectangular coordinate equivalence $P \simeq \mathbb{R} \times \mathbb{R}$ in a
Euclidean neutral geometry. -/
@[expose] noncomputable def IsEuclideanNeutralGeometry.rectCoordEquiv
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) :
    P ≃ ℝ × ℝ :=
  Equiv.ofBijective
    (IsNeutralGeometry.rectCoordMap hE.isNeutralGeometry hAxes.lineX_mem hAxes.lineY_mem fx fy)
    (IsEuclideanNeutralGeometry.bijective_rectCoordMap hE hAxes)

lemma IsEuclideanNeutralGeometry.rectCoordEquiv_def (hE : IsEuclideanNeutralGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) :
    IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes = Equiv.ofBijective
      (IsNeutralGeometry.rectCoordMap hE.isNeutralGeometry hAxes.lineX_mem hAxes.lineY_mem fx fy)
      (IsEuclideanNeutralGeometry.bijective_rectCoordMap hE hAxes) := rfl

lemma IsEuclideanNeutralGeometry.rectCoordEquiv_apply (hE : IsEuclideanNeutralGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) (p : P) :
    IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes p =
      (fx (IsNeutralGeometry.axialProj hE.isNeutralGeometry hAxes.lineX_mem p),
       fy (IsNeutralGeometry.axialProj hE.isNeutralGeometry hAxes.lineY_mem p)) := rfl

@[simp, grind =] lemma IsEuclideanNeutralGeometry.rectCoordEquiv_fst
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy)
    (p : P) : (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes p).1 =
      fx (IsNeutralGeometry.axialProj hE.isNeutralGeometry hAxes.lineX_mem p) := rfl

@[simp, grind =] lemma IsEuclideanNeutralGeometry.rectCoordEquiv_snd
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy)
    (p : P) : (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes p).2 =
      fy (IsNeutralGeometry.axialProj hE.isNeutralGeometry hAxes.lineY_mem p) := rfl

@[simp, grind =] lemma IsEuclideanNeutralGeometry.rectCoordEquiv_origin
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) :
    IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes o = (0, 0) :=
  IsNeutralGeometry.rectCoordMap_origin hE.isNeutralGeometry hAxes

/-- Evaluation of `rectCoordEquiv` at any point $a \in l_x$. -/
theorem IsEuclideanNeutralGeometry.rectCoordEquiv_of_mem_left
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy)
    {a : P} (ha : a ∈ lx) :
    IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes a = (fx ⟨a, ha⟩, 0) :=
  IsNeutralGeometry.rectCoordMap_of_mem_left hE.isNeutralGeometry hAxes ha

@[simp, grind =] lemma IsEuclideanNeutralGeometry.rectCoordEquiv_coe_left
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy)
    (a : lx) : IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes a.1 = (fx a, 0) :=
  IsEuclideanNeutralGeometry.rectCoordEquiv_of_mem_left hE hAxes a.2

/-- Evaluation of `rectCoordEquiv` at any point $b \in l_y$. -/
theorem IsEuclideanNeutralGeometry.rectCoordEquiv_of_mem_right
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy)
    {b : P} (hb : b ∈ ly) :
    IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes b = (0, fy ⟨b, hb⟩) :=
  IsNeutralGeometry.rectCoordMap_of_mem_right hE.isNeutralGeometry hAxes hb

@[simp, grind =] lemma IsEuclideanNeutralGeometry.rectCoordEquiv_coe_right
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy)
    (b : ly) : IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes b.1 = (0, fy b) :=
  IsEuclideanNeutralGeometry.rectCoordEquiv_of_mem_right hE hAxes b.2

@[simp, grind =] lemma IsEuclideanNeutralGeometry.rectCoordEquiv_symm_zero
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) :
    (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes).symm (0, 0) = o :=
  (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes).symm_apply_eq.mpr
    (IsEuclideanNeutralGeometry.rectCoordEquiv_origin hE hAxes).symm

/-- Specialization of `bijective_rectCoordMap` to Birkhoff geometries. -/
theorem IsBirkhoffGeometry.bijective_rectCoordMap (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) :
    Function.Bijective
      (IsNeutralGeometry.rectCoordMap hB.isNeutralGeometry hAxes.lineX_mem hAxes.lineY_mem fx fy) :=
  IsEuclideanNeutralGeometry.bijective_rectCoordMap hB.isEuclideanNeutralGeometry hAxes

/-- Bundled rectangular coordinate equivalence $P \simeq \mathbb{R} \times \mathbb{R}$ in a Birkhoff
geometry. -/
@[expose] noncomputable def IsBirkhoffGeometry.rectCoordEquiv (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) : P ≃ ℝ × ℝ :=
  IsEuclideanNeutralGeometry.rectCoordEquiv hB.isEuclideanNeutralGeometry hAxes

lemma IsBirkhoffGeometry.rectCoordEquiv_def (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) :
    hB.rectCoordEquiv hAxes =
      IsEuclideanNeutralGeometry.rectCoordEquiv hB.isEuclideanNeutralGeometry hAxes := rfl

lemma IsBirkhoffGeometry.rectCoordEquiv_apply (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) (p : P) : hB.rectCoordEquiv hAxes p =
      (fx (IsNeutralGeometry.axialProj hB.isNeutralGeometry hAxes.lineX_mem p),
       fy (IsNeutralGeometry.axialProj hB.isNeutralGeometry hAxes.lineY_mem p)) := rfl

@[simp, grind =] lemma IsBirkhoffGeometry.rectCoordEquiv_fst (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) (p : P) :
    (hB.rectCoordEquiv hAxes p).1 =
      fx (IsNeutralGeometry.axialProj hB.isNeutralGeometry hAxes.lineX_mem p) := rfl

@[simp, grind =] lemma IsBirkhoffGeometry.rectCoordEquiv_snd (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) (p : P) :
    (hB.rectCoordEquiv hAxes p).2 =
      fy (IsNeutralGeometry.axialProj hB.isNeutralGeometry hAxes.lineY_mem p) := rfl

@[simp, grind =] lemma IsBirkhoffGeometry.rectCoordEquiv_origin (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) : hB.rectCoordEquiv hAxes o = (0, 0) :=
  IsEuclideanNeutralGeometry.rectCoordEquiv_origin hB.isEuclideanNeutralGeometry hAxes

/-- Evaluation of `IsBirkhoffGeometry.rectCoordEquiv` at any point $a \in l_x$. -/
theorem IsBirkhoffGeometry.rectCoordEquiv_of_mem_left (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) {a : P} (ha : a ∈ lx) :
    hB.rectCoordEquiv hAxes a = (fx ⟨a, ha⟩, 0) :=
  IsEuclideanNeutralGeometry.rectCoordEquiv_of_mem_left hB.isEuclideanNeutralGeometry hAxes ha

@[simp, grind =] lemma IsBirkhoffGeometry.rectCoordEquiv_coe_left (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) (a : lx) :
    hB.rectCoordEquiv hAxes a.1 = (fx a, 0) :=
  IsEuclideanNeutralGeometry.rectCoordEquiv_coe_left hB.isEuclideanNeutralGeometry hAxes a

/-- Evaluation of `IsBirkhoffGeometry.rectCoordEquiv` at any point $b \in l_y$. -/
theorem IsBirkhoffGeometry.rectCoordEquiv_of_mem_right (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) {b : P} (hb : b ∈ ly) :
    hB.rectCoordEquiv hAxes b = (0, fy ⟨b, hb⟩) :=
  IsEuclideanNeutralGeometry.rectCoordEquiv_of_mem_right hB.isEuclideanNeutralGeometry hAxes hb

@[simp, grind =] lemma IsBirkhoffGeometry.rectCoordEquiv_coe_right (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) (b : ly) :
    hB.rectCoordEquiv hAxes b.1 = (0, fy b) :=
  IsEuclideanNeutralGeometry.rectCoordEquiv_coe_right hB.isEuclideanNeutralGeometry hAxes b

@[simp, grind =] lemma IsBirkhoffGeometry.rectCoordEquiv_symm_zero (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) : (hB.rectCoordEquiv hAxes).symm (0, 0) = o :=
  IsEuclideanNeutralGeometry.rectCoordEquiv_symm_zero hB.isEuclideanNeutralGeometry hAxes
end FrameEvaluations

end ExistenceAndBijectivity

section EuclideanPythagoreanAndDistance
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}

private lemma exists_dyadic_mem_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ j n : ℕ, 0 < j ∧ a < (j : ℝ) / (2 : ℝ) ^ n ∧ (j : ℝ) / (2 : ℝ) ^ n < b := by
  classical
  have hba : 0 < b - a := sub_pos.mpr hab; obtain ⟨n, hn⟩ := exists_nat_gt (1 / (b - a))
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hgap : 1 < (b - a) * (2 : ℝ) ^ n := ((div_lt_iff₀ hba).mp
    (hn.trans (by exact_mod_cast Nat.lt_two_pow_self))).trans_eq (mul_comm _ _)
  have hex : ∃ m : ℕ, a * (2 : ℝ) ^ n < (m : ℝ) := exists_nat_gt (a * (2 : ℝ) ^ n)
  set j := Nat.find hex; have hj_spec : a * (2 : ℝ) ^ n < (j : ℝ) := Nat.find_spec hex
  have hj_pos : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ by
    have : (j : ℝ) = 0 := by exact_mod_cast h0
    linarith [mul_nonneg ha h2n_pos.le]
  have hj_prev := Nat.find_min hex (Nat.sub_lt hj_pos zero_lt_one)
  have hj_cast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj_pos
  exact ⟨j, n, hj_pos, (lt_div_iff₀ h2n_pos).mpr hj_spec, (div_lt_iff₀ h2n_pos).mpr (by linarith)⟩

private lemma additive_pos_eq_linear {φ : ℝ → ℝ} (hpos : ∀ {t : ℝ}, 0 < t → 0 < φ t)
    (hadd : ∀ {s t : ℝ}, 0 < s → 0 < t → φ (s + t) = φ s + φ t) {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (ht : 0 < t) : φ t = (t / t₀) * φ t₀ := by
  have hmono {x y : ℝ} (hx : 0 < x) (hxy : x < y) : φ x < φ y := by
    have h := hadd hx (sub_pos.mpr hxy)
    rw [add_sub_cancel] at h; linarith [hpos (sub_pos.mpr hxy)]
  have hnat : ∀ (j : ℕ) {x : ℝ}, 0 < j → 0 < x → φ ((j : ℝ) * x) = (j : ℝ) * φ x := by
    intro j; induction j with
    | zero => intro _ h0; exact False.elim (lt_irrefl 0 h0)
    | succ k ih =>
      intro x _ hx
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
      · simp
      · rw [show ((k + 1 : ℕ) : ℝ) * x = (k : ℝ) * x + x by push_cast; ring,
          hadd (mul_pos (Nat.cast_pos.mpr hk) hx) hx, ih hk hx]; push_cast; ring
  have hdyad {j n : ℕ} (hj : 0 < j) :
      φ (((j : ℝ) / (2 : ℝ) ^ n) * t₀) = ((j : ℝ) / (2 : ℝ) ^ n) * φ t₀ := by
    have h2n_nat : 0 < 2 ^ n := Nat.pos_of_ne_zero (by positivity)
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    set u := t₀ / (2 : ℝ) ^ n; have hu : 0 < u := div_pos ht₀ h2n_pos
    have hpow := hnat (2 ^ n) h2n_nat hu
    rw [show ((2 ^ n : ℕ) : ℝ) * u = t₀ by push_cast; exact mul_div_cancel₀ t₀ h2n_pos.ne'] at hpow
    push_cast at hpow
    have hφu : φ u = φ t₀ / (2 : ℝ) ^ n := by rw [eq_div_iff h2n_pos.ne', mul_comm]; exact hpow.symm
    rw [show ((j : ℝ) / (2 : ℝ) ^ n) * t₀ = (j : ℝ) * u by dsimp [u]; ring,
      hnat j hj hu, hφu]; ring
  have hφt₀ := hpos ht₀
  rcases lt_trichotomy (φ t) ((t / t₀) * φ t₀) with hlt | heq | hgt
  · exfalso
    obtain ⟨j, n, hj, h1, h2⟩ := exists_dyadic_mem_Ioo (div_pos (hpos ht) hφt₀).le
      ((div_lt_iff₀ hφt₀).mpr hlt)
    have hmon := hmono (mul_pos (div_pos (Nat.cast_pos.mpr hj) (by positivity)) ht₀)
      ((lt_div_iff₀ ht₀).mp h2)
    rw [hdyad hj] at hmon; linarith [(div_lt_iff₀ hφt₀).mp h1]
  · exact heq
  · exfalso
    obtain ⟨j, n, hj, h1, h2⟩ := exists_dyadic_mem_Ioo (div_pos ht ht₀).le
      ((lt_div_iff₀ hφt₀).mpr hgt)
    have hmon := hmono ht ((div_lt_iff₀ ht₀).mp h1)
    rw [hdyad hj] at hmon; linarith [(lt_div_iff₀ hφt₀).mp h2]

private lemma mem_ray_or_btw_sdiff (hM : IsMetricGeometry L d) {l : Set P} (hl : l ∈ L)
    {a b c : P} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (hc : c ∈ l \ {a}) :
    c ∈ metricRay L d a b \ {a} ∨ MetricBetween L d c a b := by
  by_cases hcb : c = b; · exact Or.inl (hcb.symm ▸ right_mem_metricRay_sdiff hab)
  rcases hM.metricBetween_trichotomy hab (Ne.symm hcb) (fun h ↦ hc.2 h.symm)
      ⟨l, hl, ha, hb, hc.1⟩ with ⟨h1, _, _⟩ | ⟨h2, _, _⟩ | ⟨h3, _, _⟩
  · exact Or.inl ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inr h1))), hc.2⟩
  · exact Or.inr (h2.symm hM.isDistanceFunction)
  · exact Or.inl ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inl h3))), hc.2⟩

private lemma perpFoot_mem_ray_of_acute (hN : IsNeutralGeometry L d ang) {u w v p : P}
    (hnc : ¬ AreCollinear L u w v) (hacute : ang w u v < Real.pi / 2)
    (hp : p ∈ metricRay L d u v \ {u}) :
    let hl_uw := lineThrough_mem hN.1.1.1.isIncidenceGeometry
      (ne₁₂_of_not_areCollinear hN.1.1.1.isIncidenceGeometry hnc)
    let q := hN.perpFoot hl_uw p
    u ≠ q ∧ q ∈ metricRay L d u w \ {u} ∧ ¬ AreCollinear L u q p ∧
      ang u q p = Real.pi / 2 ∧ ang q u p = ang w u v := by
  have hG := hN.1; have hM := hG.isPaschGeometry.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have huw := ne₁₂_of_not_areCollinear hL hnc; have huv := ne₁₃_of_not_areCollinear hL hnc
  have hl_uw := lineThrough_mem hL huw; have hup : u ≠ p := fun h ↦ hp.2 h.symm
  have hv_not_uw : v ∉ lineThrough L u w := fun hv ↦
    hnc ((areCollinear_iff_mem_lineThrough hL huw v).mpr hv)
  have hp_uv := metricRay_subset_of_mem hL (lineThrough_mem hL huv)
    (mltL L u v) (mltR L u v) huv hp.1
  have hp_not_uw : p ∉ lineThrough L u w := fun hp_uw ↦ hv_not_uw <|
    ((eq_lineThrough_of_mem hL hup hl_uw (mltL L u w) hp_uw).trans
      (eq_lineThrough_of_mem hL hup (lineThrough_mem hL huv) (mltL L u v) hp_uv).symm) ▸ mltR L u v
  set q := hN.perpFoot hl_uw p; have hq_uw : q ∈ lineThrough L u w := hN.perpFoot_mem hl_uw p
  have hpq : p ≠ q := fun h ↦ hp_not_uw (h ▸ hq_uw)
  have hperp : ArePerpendicular L ang (lineThrough L p q) (lineThrough L u w) :=
    hN.arePerpendicular_lineThrough_perpFoot hl_uw hp_not_uw
  have hang_wup := (hG.ang_eq_of_mem_metricRay huw huv (right_mem_metricRay_sdiff huw) hp).symm
  have huq : u ≠ q := fun huq_eq ↦ by
    have hr := hG.ang_eq_pi_div_two_of_arePerpendicular hperp
      ⟨huq_eq ▸ mltR L p q, mltL L u w⟩ ⟨mltL L p q, huq_eq ▸ hpq⟩ ⟨mltR L u w, huw.symm⟩
    rw [hG.ang_comm p u w, hang_wup] at hr; linarith
  have hnc_uqp : ¬ AreCollinear L u q p := fun hcol ↦ hp_not_uw
    ((eq_lineThrough_of_mem hL huq hl_uw (mltL L u w) hq_uw).symm ▸
      (areCollinear_iff_mem_lineThrough hL huq p).mp hcol)
  have hang_uqp : ang u q p = Real.pi / 2 := (hG.ang_comm u q p).trans <|
    hG.ang_eq_pi_div_two_of_arePerpendicular hperp ⟨mltR L p q, hq_uw⟩
      ⟨mltL L p q, hpq⟩ ⟨mltL L u w, huq⟩
  have hq_ray : q ∈ metricRay L d u w \ {u} := by
    rcases mem_ray_or_btw_sdiff hM hl_uw (mltL L u w) (mltR L u w) huw ⟨hq_uw, huq.symm⟩ with
        hray | hbtw
    · exact hray
    · exfalso; have hsupp := hG.ang_add_ang_eq_pi_of_metricBetween hbtw hnc_uqp
      rw [hG.ang_comm p u w, hang_wup] at hsupp
      linarith [hN.ang_add_ang_lt_pi (fun h ↦ hnc_uqp h.rot), hG.ang_comm p u q, hG.ang_comm p q u]
  exact ⟨huq, hq_ray, hnc_uqp, hang_uqp, (hG.ang_eq_of_mem_metricRay huw huv hq_ray hp).symm⟩

private lemma perpFoot_ray_additive (hE : IsEuclideanNeutralGeometry L d ang)
    {u w v : P} (hnc : ¬ AreCollinear L u w v) (hacute : ang w u v < Real.pi / 2) :
    let hM := hE.isNeutralGeometry.1.isPaschGeometry.isMetricGeometry
    let hl_uw := lineThrough_mem hM.isIncidenceGeometry
      (ne₁₂_of_not_areCollinear hM.isIncidenceGeometry hnc)
    let huv := ne₁₃_of_not_areCollinear hM.isIncidenceGeometry hnc
    let φ (t : ℝ) : ℝ := if ht : 0 < t then
      d u (hE.isNeutralGeometry.perpFoot hl_uw
        (hM.existsUnique_mem_metricRay_dist_eq huv ht.le).choose) else 0
    ∀ {s t : ℝ}, 0 < s → 0 < t → φ (s + t) = φ s + φ t := by
  have hN := hE.isNeutralGeometry; have hG := hN.1; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  have huw := ne₁₂_of_not_areCollinear hL hnc; have huv := ne₁₃_of_not_areCollinear hL hnc
  have hl_uw := lineThrough_mem hL huw
  let rayPt (t : ℝ) (ht : 0 < t) : P := (hM.existsUnique_mem_metricRay_dist_eq huv ht.le).choose
  have hrayPt_spec {t : ℝ} (ht : 0 < t) :
      u ≠ rayPt t ht ∧ rayPt t ht ∈ metricRay L d u v \ {u} ∧ d u (rayPt t ht) = t := by
    have hmem := (hM.existsUnique_mem_metricRay_dist_eq huv ht.le).choose_spec.1.1
    have hdist : d u (rayPt t ht) = t :=
      (hM.existsUnique_mem_metricRay_dist_eq huv ht.le).choose_spec.1.2
    have hne : u ≠ rayPt t ht := fun h ↦ by rw [← h, hd.self] at hdist; exact ht.ne hdist
    exact ⟨hne, ⟨hmem, hne.symm⟩, hdist⟩
  dsimp only
  intro s t hs ht; have hst := add_pos hs ht; simp only [hs, ht, hst, ↓reduceDIte]
  set p₁ := rayPt s hs; set p₂ := rayPt (s + t) hst; set p₀ := rayPt t ht
  obtain ⟨hup₁, hp₁_ray, hdp₁⟩ := hrayPt_spec hs; obtain ⟨hup₂, hp₂_ray, hdp₂⟩ := hrayPt_spec hst
  obtain ⟨_, hp₀_ray, hdp₀⟩ := hrayPt_spec ht
  set q₁ := hN.perpFoot hl_uw p₁; set q₂ := hN.perpFoot hl_uw p₂; set q₀ := hN.perpFoot hl_uw p₀
  obtain ⟨huq₁, hq₁_ray, _, _, _⟩ := perpFoot_mem_ray_of_acute hN hnc hacute hp₁_ray
  obtain ⟨huq₂, hq₂_ray, hnc_uq₂p₂, hang_uq₂p₂, hang_q₂up₂⟩ :=
    perpFoot_mem_ray_of_acute hN hnc hacute hp₂_ray
  obtain ⟨huq₀, _, hnc_uq₀p₀, hang_uq₀p₀, hang_q₀up₀⟩ :=
    perpFoot_mem_ray_of_acute hN hnc hacute hp₀_ray
  have hp₁_ray₂ : p₁ ∈ metricRay L d u p₂ := (hM.metricRay_eq_of_mem huv hp₂_ray) ▸ hp₁_ray.1
  have hup₁p₂ := hM.metricBetween_of_mem_metricRay_of_dist_lt hup₂ hp₁_ray₂ (hdp₁ ▸ hs)
    (by rw [hdp₁, hdp₂]; linarith)
  have hdp₁p₂ : d p₁ p₂ = t := by linarith [(metricBetween_iff.mp hup₁p₂).2.2.2.2]
  have hp₂_not_uw : p₂ ∉ lineThrough L u w := fun hp₂_uw ↦
    hnc_uq₂p₂ ⟨lineThrough L u w, hl_uw, mltL L u w, hN.perpFoot_mem hl_uw p₂, hp₂_uw⟩
  have hp₁_not_uw : p₁ ∉ lineThrough L u w := fun hp₁_uw ↦ hp₂_not_uw <|
    ((eq_lineThrough_of_mem hL hup₁ hl_uw (mltL L u w) hp₁_uw).trans
      (lineThrough_eq_of_metricBetween hL hup₁p₂).1) ▸ mltR L u p₂
  have hperp₂ : ArePerpendicular L ang (lineThrough L p₂ q₂) (lineThrough L u w) :=
    hN.arePerpendicular_lineThrough_perpFoot hl_uw hp₂_not_uw
  have hm₂ := hperp₂.mem_left
  have hu_not_m₂ : u ∉ lineThrough L p₂ q₂ := fun hu_m₂ ↦ hperp₂.ne
    ((eq_lineThrough_of_mem hL huq₂ hm₂ hu_m₂ (mltR L p₂ q₂)).trans
      (eq_lineThrough_of_mem hL huq₂ hl_uw (mltL L u w) (hN.perpFoot_mem hl_uw p₂)).symm)
  have hp₁_not_m₂ : p₁ ∉ lineThrough L p₂ q₂ := fun hp₁_m₂ ↦ hu_not_m₂ <|
    ((eq_lineThrough_of_mem hL (metricBetween_iff.mp hup₁p₂).2.1 hm₂ hp₁_m₂ (mltL L p₂ q₂)).trans
      (lineThrough_eq_of_metricBetween hL hup₁p₂).2) ▸ mltL L u p₂
  have hang_up₂q₂ : ang u p₂ q₂ = Real.pi / 2 - ang w u v := by
    have hsum := hE.triangleAngleSum_eq_pi hnc_uq₂p₂
    simp only [triangleAngleSum_apply] at hsum; linarith
  have hang_up₀q₀ : ang u p₀ q₀ = Real.pi / 2 - ang w u v := by
    have hsum := hE.triangleAngleSum_eq_pi hnc_uq₀p₀
    simp only [triangleAngleSum_apply] at hsum; linarith
  have hacute_p₂ : ang q₂ p₂ u < Real.pi / 2 := by
    rw [hG.ang_comm q₂ p₂ u, hang_up₂q₂]; linarith [hG.ang_pos_of_not_areCollinear hnc]
  have hp₁_ray_p₂u : p₁ ∈ metricRay L d p₂ u \ {p₂} :=
    ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inl (hup₁p₂.symm hd)))),
      fun h ↦ (metricBetween_iff.mp hup₁p₂).2.1 (Set.mem_singleton_iff.mp h)⟩
  obtain ⟨_, _, hnc_p₂r₁p₁, hang_p₂r₁p₁, hang_r₁p₂p₁⟩ :=
    perpFoot_mem_ray_of_acute hN (fun h ↦ hnc_uq₂p₂ h.perm₁₃) hacute_p₂ hp₁_ray_p₂u
  set r₁ := hN.perpFoot hm₂ p₁
  have hcong := hN.areCongruentTriangles_of_aas (a := p₂) (b := p₁) (c := r₁)
    (a' := p₀) (b' := u) (c' := q₀) (fun h ↦ hnc_p₂r₁p₁ h.perm₂₃) (fun h ↦ hnc_uq₀p₀ h.rot)
    ((hG.ang_comm p₁ p₂ r₁).trans (hang_r₁p₂p₁.trans ((hG.ang_comm q₂ p₂ u).trans
      (hang_up₂q₂.trans hang_up₀q₀.symm))))
    (hang_p₂r₁p₁.trans ((hG.ang_comm p₀ q₀ u).trans hang_uq₀p₀).symm)
    ((hd.comm p₂ p₁).trans (hdp₁p₂.trans (hdp₀.symm.trans (hd.comm u p₀))))
  have hdp₁r₁ : d p₁ r₁ = d u q₀ := (areCongruentTriangles_iff.mp hcong).2.2.2.1
  have hperp_n₁ : ArePerpendicular L ang (lineThrough L p₁ r₁) (lineThrough L p₂ q₂) :=
    hN.arePerpendicular_lineThrough_perpFoot hm₂ hp₁_not_m₂
  have hpar_n₁ := hN.areDisjointParallel_of_arePerpendicular
    (fun heq : lineThrough L u w = lineThrough L p₁ r₁ ↦ hp₁_not_uw (heq.symm ▸ mltL L p₁ r₁))
    (hperp₂.symm hG.ang_comm) hperp_n₁
  have hfoot_r₁ := (IsNeutralGeometry.perpFoot_eq_iff_mem_perpLine hN hl_uw
    (hN.perpFoot_mem hl_uw p₂) (mltR L p₂ q₂) hperp₂).mpr (hN.perpFoot_mem hm₂ p₁)
  have hdq₁q₂ : d q₁ q₂ = d u q₀ := by
    have hiso := IsEuclideanNeutralGeometry.dist_perpFoot_eq_of_eq_or_areDisjointParallel hE hl_uw
      hperp_n₁.mem_left (Or.inr hpar_n₁) (mltL L p₁ r₁) (mltR L p₁ r₁)
    rw [hfoot_r₁, hdp₁r₁] at hiso; exact hiso
  have hq₁_ray₂ : q₁ ∈ metricRay L d u q₂ := (hM.metricRay_eq_of_mem huw hq₂_ray) ▸ hq₁_ray.1
  rcases lt_trichotomy (d u q₁) (d u q₂) with hlt_q | heq_q | hgt_q
  · have hbtw_q := hM.metricBetween_of_mem_metricRay_of_dist_lt huq₂ hq₁_ray₂
      (hd.pos_of_ne huq₁) hlt_q
    linarith [(metricBetween_iff.mp hbtw_q).2.2.2.2, hdq₁q₂]
  · exfalso
    have hq_eq : q₁ = q₂ := (hM.existsUnique_mem_metricRay_dist_eq huw
      (hd.nonneg u q₂)).unique ⟨hq₁_ray.1, heq_q⟩ ⟨hq₂_ray.1, rfl⟩
    rw [hq_eq, hd.self] at hdq₁q₂; linarith [hd.pos_of_ne huq₀]
  · exfalso
    have hbtw_q := hM.metricBetween_of_mem_metricRay_of_dist_gt huq₂ hq₁_ray₂ hgt_q
    have hopp_uq₁ := hP.oppositeSide_of_metricBetween hm₂ (mltR L p₂ q₂) hu_not_m₂ hbtw_q
    have hperp₁ : ArePerpendicular L ang (lineThrough L p₁ q₁) (lineThrough L u w) :=
      hN.arePerpendicular_lineThrough_perpFoot hl_uw hp₁_not_uw
    have hpar_m := hN.areDisjointParallel_of_arePerpendicular
      (fun heq : lineThrough L p₂ q₂ = lineThrough L p₁ q₁ ↦ hp₁_not_m₂ (heq.symm ▸ mltL L p₁ q₁))
      hperp₂ hperp₁
    have hss_q₁p₁ := sameSide_of_areDisjointParallel hM hpar_m (mltR L p₁ q₁) (mltL L p₁ q₁)
    have hopp_up₁ := hP.oppositeSide_of_oppositeSide_of_sameSide hm₂ hopp_uq₁ hss_q₁p₁
    have hss_p₁u := hP.sameSide_of_metricBetween_mem_line hm₂ (mltL L p₂ q₂)
      hu_not_m₂ (hup₁p₂.symm hd)
    exact (hP.oppositeSide_iff_not_sameSide hm₂ hu_not_m₂ hp₁_not_m₂).mp hopp_up₁ (hss_p₁u.symm hd)

private lemma right_triangle_leg_ratio (hE : IsEuclideanNeutralGeometry L d ang)
    {u w v u' w' v' : P} (hnc : ¬ AreCollinear L u w v) (hnc' : ¬ AreCollinear L u' w' v')
    (hw : ang u w v = Real.pi / 2) (hw' : ang u' w' v' = Real.pi / 2)
    (hang_u : ang w u v = ang w' u' v') : d u' w' * d u v = d u w * d u' v' := by
  have hN := hE.isNeutralGeometry; have hG := hN.1; have hM := hG.isPaschGeometry.isMetricGeometry
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  have huw := ne₁₂_of_not_areCollinear hL hnc; have huv := ne₁₃_of_not_areCollinear hL hnc
  have hwv := ne₂₃_of_not_areCollinear hL hnc; have hl_uw := lineThrough_mem hL huw
  have hacute : ang w u v < Real.pi / 2 := by
    have htwo := hN.ang_add_ang_lt_pi (fun h ↦ hnc h.perm₁₃)
    rw [hG.ang_comm v w u, hw, hG.ang_comm v u w] at htwo; linarith
  let rayPt (t : ℝ) (ht : 0 < t) : P := (hM.existsUnique_mem_metricRay_dist_eq huv ht.le).choose
  have hrayPt_spec {t : ℝ} (ht : 0 < t) :
      rayPt t ht ∈ metricRay L d u v \ {u} ∧ d u (rayPt t ht) = t := by
    have hmem := (hM.existsUnique_mem_metricRay_dist_eq huv ht.le).choose_spec.1.1
    have hdist : d u (rayPt t ht) = t :=
      (hM.existsUnique_mem_metricRay_dist_eq huv ht.le).choose_spec.1.2
    exact ⟨⟨hmem, fun h ↦ by rw [h, hd.self] at hdist; exact ht.ne hdist⟩, hdist⟩
  let φ (t : ℝ) : ℝ := if ht : 0 < t then d u (hN.perpFoot hl_uw (rayPt t ht)) else 0
  have hφ_pos {t : ℝ} (ht : 0 < t) : 0 < φ t := by
    simp only [φ, ht, ↓reduceDIte]
    exact hd.pos_of_ne (perpFoot_mem_ray_of_acute hN hnc hacute (hrayPt_spec ht).1).1
  have ht₀ : 0 < d u v := hd.pos_of_ne huv
  have ht' : 0 < d u' v' := hd.pos_of_ne (ne₁₃_of_not_areCollinear hL hnc')
  have hφ_t₀ : φ (d u v) = d u w := by
    simp only [φ, ht₀, ↓reduceDIte]
    have hpv : rayPt (d u v) ht₀ = v := (hM.existsUnique_mem_metricRay_dist_eq huv ht₀.le).unique
      (hM.existsUnique_mem_metricRay_dist_eq huv ht₀.le).choose_spec.1
      ⟨right_mem_metricRay L d u v, rfl⟩
    have hv_not_uw : v ∉ lineThrough L u w := fun hv ↦
      hnc ((areCollinear_iff_mem_lineThrough hL huw v).mpr hv)
    have hperp_vw := arePerpendicular_iff.mpr ⟨lineThrough_mem hL hwv.symm, hl_uw,
      fun heq ↦ hv_not_uw (heq ▸ mltL L v w), w, ⟨mltR L v w, mltR L u w⟩,
      v, ⟨mltL L v w, hwv.symm⟩, u, ⟨mltL L u w, huw⟩, (hG.ang_comm v w u).trans hw⟩
    rw [hpv, (hN.perpFoot_unique hl_uw
      (isPerpFoot_iff.mpr ⟨hl_uw, mltR L u w, Or.inr ⟨hwv.symm, hperp_vw⟩⟩)).symm]
  have hlin := additive_pos_eq_linear hφ_pos (perpFoot_ray_additive hE hnc hacute) ht₀ ht'
  rw [hφ_t₀] at hlin; simp only [φ, ht', ↓reduceDIte] at hlin
  obtain ⟨hp'_ray, hdp'⟩ := hrayPt_spec ht'
  obtain ⟨_, _, hnc_uqp', hang_uqp', hang_qup'⟩ := perpFoot_mem_ray_of_acute hN hnc hacute hp'_ray
  have hcong' := hN.areCongruentTriangles_of_aas (a := u) (b := rayPt (d u' v') ht')
    (c := hN.perpFoot hl_uw (rayPt (d u' v') ht')) (a' := u') (b' := v') (c' := w')
    (fun h ↦ hnc_uqp' h.perm₂₃) (fun h ↦ hnc' h.perm₂₃)
    ((hG.ang_comm _ u _).trans (hang_qup'.trans (hang_u.trans (hG.ang_comm w' u' v'))))
    (hang_uqp'.trans hw'.symm) hdp'
  rw [(areCongruentTriangles_iff.mp hcong').2.2.2.2.1.symm, hlin]; field_simp [ht₀.ne']

/-- **Pythagorean Theorem in Euclidean Neutral Geometry (Non-Collinear Form)**: every non-collinear
right triangle $\triangle acb$ with $\mathrm{ang}(a, c, b) = \pi / 2$ satisfies
$d(a, c)^2 + d(b, c)^2 = d(a, b)^2$. -/
theorem IsEuclideanNeutralGeometry.pythagorean_of_not_areCollinear
    (hE : IsEuclideanNeutralGeometry L d ang) {a c b : P}
    (hnc : ¬ AreCollinear L a c b) (hc : ang a c b = Real.pi / 2) :
    d a c ^ 2 + d b c ^ 2 = d a b ^ 2 := by
  have hN := hE.isNeutralGeometry; have hG := hN.1; have hM := hG.isPaschGeometry.isMetricGeometry
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  have hab := ne₁₃_of_not_areCollinear hL hnc; have hl_ab := lineThrough_mem hL hab
  have hac := ne₁₂_of_not_areCollinear hL hnc; have hcb := ne₂₃_of_not_areCollinear hL hnc
  have hc_not_ab : c ∉ lineThrough L a b := fun hc_ab ↦
    hnc ((areCollinear_iff_mem_lineThrough hL hab c).mpr hc_ab).perm₂₃
  have hacute_a : ang c a b < Real.pi / 2 := by
    have htwo := hN.ang_add_ang_lt_pi (fun h ↦ hnc h.perm₁₃)
    rw [hG.ang_comm b c a, hc, hG.ang_comm b a c] at htwo; linarith
  have hacute_b : ang c b a < Real.pi / 2 := by
    have htwo := hN.ang_add_ang_lt_pi hnc; rw [hc, hG.ang_comm a b c] at htwo; linarith
  obtain ⟨_, ha_ray, hnc_ahc, hang_ahc, hang_hac⟩ :=
    perpFoot_mem_ray_of_acute hN (u := a) (w := b) (v := c) (p := c)
      (fun hcol ↦ hnc hcol.perm₂₃) ((hG.ang_comm b a c).trans_lt hacute_a)
      (right_mem_metricRay_sdiff hac)
  set h := hN.perpFoot hl_ab c
  have hh_ray_ba : h ∈ metricRay L d b a \ {b} := by
    have hba := (perpFoot_mem_ray_of_acute hN (u := b) (w := a) (v := c) (p := c)
      (fun hcol ↦ hnc hcol.perm₁₂.perm₂₃) ((hG.ang_comm a b c).trans_lt hacute_b)
      (right_mem_metricRay_sdiff hcb.symm)).2.1
    have hfoot_eq : hN.perpFoot (lineThrough_mem hL hab.symm) c = h :=
      hN.perpFoot_unique hl_ab
        (lineThrough_comm L b a ▸ hN.perpFoot_spec (lineThrough_mem hL hab.symm) c)
    rwa [hfoot_eq] at hba
  have hahb : MetricBetween L d a h b := by
    rcases mem_metricRay_iff.mp ha_ray.1 with h1 | h2 | hahb | habh
    · exact False.elim (ha_ray.2 h1)
    · exact False.elim (hh_ray_ba.2 h2)
    · exact hahb
    · exfalso; rcases mem_metricRay_iff.mp hh_ray_ba.1 with h1 | h2 | hbha | hbah
      · exact hh_ray_ba.2 h1
      · exact ha_ray.2 h2
      · exact habh.not_right hd (hbha.symm hd)
      · exact habh.not_left hd hbah
  have hnc_bhc : ¬ AreCollinear L b h c := fun hcol ↦ hc_not_ab
    ((lineThrough_eq_of_metricBetween hL hahb).2 ▸
      (areCollinear_iff_mem_lineThrough hL (metricBetween_iff.mp hahb).2.1 c).mp hcol.perm₁₂)
  have hang_bhc : ang b h c = Real.pi / 2 := by
    have hsupp := hG.ang_add_ang_eq_pi_of_metricBetween hahb (fun hcol ↦ hnc_ahc hcol.perm₁₂)
    rw [hang_ahc, hG.ang_comm c h b] at hsupp; linarith
  have hang_hbc := (hG.ang_eq_of_mem_metricRay hab.symm hcb.symm hh_ray_ba
    (right_mem_metricRay_sdiff hcb.symm)).symm.trans (hG.ang_comm a b c)
  have hr₁ := right_triangle_leg_ratio hE hnc hnc_ahc hc hang_ahc
    ((hG.ang_comm c a b).trans hang_hac.symm)
  have hr₂ := right_triangle_leg_ratio hE (fun hcol ↦ hnc hcol.perm₁₃) hnc_bhc
    ((hG.ang_comm b c a).trans hc) hang_bhc hang_hbc.symm
  rw [hd.comm b a] at hr₂
  have hsum_ab := (metricBetween_iff.mp hahb).2.2.2.2; rw [hd.comm h b] at hsum_ab
  linear_combination -hr₁ - hr₂ + d a b * hsum_ab

/-- **Unconditional Pythagorean Theorem for Perpendicular Lines in Euclidean Neutral Geometry**. -/
theorem IsEuclideanNeutralGeometry.pythagorean (hE : IsEuclideanNeutralGeometry L d ang)
    {l₁ l₂ : Set P} (hperp : ArePerpendicular L ang l₁ l₂)
    {a c b : P} (hc : c ∈ l₁ ∩ l₂) (ha : a ∈ l₁) (hb : b ∈ l₂) :
    d a c ^ 2 + d b c ^ 2 = d a b ^ 2 := by
  have hG := hE.isNeutralGeometry.1; have hM := hG.isPaschGeometry.isMetricGeometry
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  obtain rfl | hac := eq_or_ne a c; · rw [hd.self, hd.comm b a]; ring
  obtain rfl | hbc := eq_or_ne b c; · rw [hd.self]; ring
  have hnc : ¬ AreCollinear L a c b := fun hcol ↦
    hbc (subsingleton_inter_of_mem_ne hL hperp.mem_left hperp.mem_right hperp.ne
      ⟨(eq_lineThrough_of_mem hL hac hperp.mem_left ha hc.1) ▸
        (areCollinear_iff_mem_lineThrough hL hac b).mp hcol, hb⟩ hc)
  exact IsEuclideanNeutralGeometry.pythagorean_of_not_areCollinear hE hnc
    (hG.ang_eq_pi_div_two_of_arePerpendicular hperp hc ⟨ha, hac⟩ ⟨hb, hbc⟩)

/-- **Orthogonal-Foot Pythagorean Identity (`IsPerpFoot` Form)** in Euclidean neutral geometry. -/
theorem IsEuclideanNeutralGeometry.pythagorean_isPerpFoot
    (hE : IsEuclideanNeutralGeometry L d ang) {p q x : P} {l : Set P}
    (hq : IsPerpFoot L ang p l q) (hx : x ∈ l) : d p q ^ 2 + d x q ^ 2 = d p x ^ 2 := by
  have hd := hE.isNeutralGeometry.1.isPaschGeometry.isMetricGeometry.isDistanceFunction
  obtain ⟨_, hql, rfl | ⟨_, hperp⟩⟩ := isPerpFoot_iff.mp hq
  · rw [hd.self, hd.comm x p]; ring
  · exact IsEuclideanNeutralGeometry.pythagorean hE hperp ⟨mltR L p q, hql⟩ (mltL L p q) hx

/-- **Orthogonal-Foot Pythagorean Identity (`perpFoot` Form)** in Euclidean neutral geometry. -/
theorem IsEuclideanNeutralGeometry.pythagorean_perpFoot
    (hE : IsEuclideanNeutralGeometry L d ang) {l : Set P} (hl : l ∈ L) (p : P)
    {x : P} (hx : x ∈ l) : d p (hE.isNeutralGeometry.perpFoot hl p) ^ 2 +
      d x (hE.isNeutralGeometry.perpFoot hl p) ^ 2 = d p x ^ 2 :=
  IsEuclideanNeutralGeometry.pythagorean_isPerpFoot hE
    (hE.isNeutralGeometry.perpFoot_spec hl p) hx

section TwoPointDistance
variable {o : P} {lx ly : Set P} {fx : lx → ℝ} {fy : ly → ℝ}

private lemma dist_sq_eq_rectCoordMap_of_pythagorean (hE : IsEuclideanNeutralGeometry L d ang)
    (hPyth : ∀ {l : Set P} (hl : l ∈ L) (p : P) {x : P}, x ∈ l →
      d p (hE.isNeutralGeometry.perpFoot hl p) ^ 2 +
        d x (hE.isNeutralGeometry.perpFoot hl p) ^ 2 = d p x ^ 2)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) (p q : P) :
    d p q ^ 2 = ((IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes p).1 -
        (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes q).1) ^ 2 +
      ((IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes p).2 -
        (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes q).2) ^ 2 := by
  have hN := hE.isNeutralGeometry; have hG := hN.1
  have hlx := hAxes.lineX_mem; have hly := hAxes.lineY_mem
  set px := IsNeutralGeometry.axialProj hN hlx p
  set py := IsNeutralGeometry.axialProj hN hly p
  set qx := IsNeutralGeometry.axialProj hN hlx q
  set qy := IsNeutralGeometry.axialProj hN hly q
  obtain ⟨my, ⟨hqx_my, hperp_lx_my⟩, _⟩ := hG.existsUnique_arePerpendicular_mem hlx qx.2
  obtain ⟨mx, ⟨hpy_mx, hperp_ly_mx⟩, _⟩ := hG.existsUnique_arePerpendicular_mem hly py.2
  have hperp_my_lx := hperp_lx_my.symm hG.ang_comm; have hperp_mx_ly := hperp_ly_mx.symm hG.ang_comm
  have hmy := hperp_my_lx.mem_left; have hmx := hperp_mx_ly.mem_left
  have hq_my :=
    (IsNeutralGeometry.perpFoot_eq_iff_mem_perpLine hN hlx qx.2 hqx_my hperp_my_lx).mp rfl
  have hp_mx :=
    (IsNeutralGeometry.perpFoot_eq_iff_mem_perpLine hN hly py.2 hpy_mx hperp_mx_ly).mp rfl
  have hmx_perp_my : ArePerpendicular L ang mx my := by
    by_cases h_eq : ly = my; · exact h_eq ▸ hperp_mx_ly
    exact IsEuclideanNeutralGeometry.arePerpendicular_of_areDisjointParallel hE
      (hN.areDisjointParallel_of_arePerpendicular h_eq (hAxes.arePerpendicular.symm hG.ang_comm)
        hperp_my_lx) hperp_mx_ly
  set r := hN.perpFoot hmy p; have hr_my := hN.perpFoot_mem hmy p
  have hr_mx : r ∈ mx := by
    by_cases hp_my : p ∈ my
    · rw [show r = p from (hN.perpFoot_eq_self_iff hmy).mpr hp_my]; exact hp_mx
    · exact ((hN.existsUnique_arePerpendicular_notMem hmy hp_my).unique
        ⟨mltL L p r, hN.arePerpendicular_lineThrough_perpFoot hmy hp_my⟩
        ⟨hp_mx, hmx_perp_my⟩) ▸ mltR L p r
  have hr_foot_x :=
    (IsNeutralGeometry.perpFoot_eq_iff_mem_perpLine hN hlx qx.2 hqx_my hperp_my_lx).mpr hr_my
  have hr_foot_y :=
    (IsNeutralGeometry.perpFoot_eq_iff_mem_perpLine hN hly py.2 hpy_mx hperp_mx_ly).mpr hr_mx
  have h_lx_mx := (em (lx = mx)).imp id fun h ↦
    hN.areDisjointParallel_of_arePerpendicular h hAxes.arePerpendicular hperp_mx_ly
  have h_ly_my := (em (ly = my)).imp id fun h ↦ hN.areDisjointParallel_of_arePerpendicular h
    (hAxes.arePerpendicular.symm hG.ang_comm) hperp_my_lx
  have hd_pr : d p r = |fx px - fx qx| := by
    have hiso := IsEuclideanNeutralGeometry.dist_perpFoot_eq_of_eq_or_areDisjointParallel hE
      hlx hmx h_lx_mx hp_mx hr_mx
    rw [hr_foot_x] at hiso; exact hiso.symm.trans (hAxes.isRulerFor_left.abs_sub_eq px qx).symm
  have hd_qr : d q r = |fy py - fy qy| := by
    have hiso := IsEuclideanNeutralGeometry.dist_perpFoot_eq_of_eq_or_areDisjointParallel hE
      hly hmy h_ly_my hq_my hr_my
    rw [hr_foot_y] at hiso
    exact hiso.symm.trans ((hAxes.isRulerFor_right.abs_sub_eq qy py).symm.trans
      (abs_sub_comm (fy qy) (fy py)))
  rw [← hPyth hmy p hq_my, hd_pr, hd_qr, sq_abs, sq_abs]; rfl

/-- **Exact Two-Point Squared Distance Formula in Birkhoff Geometry**:
$d(p, q)^2 = (x_p - x_q)^2 + (y_p - y_q)^2$ directly via `pythagorean_perpFoot`. -/
theorem IsBirkhoffGeometry.dist_sq_eq_rectCoordEquiv (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) (p q : P) :
    d p q ^ 2 = ((hB.rectCoordEquiv hAxes p).1 - (hB.rectCoordEquiv hAxes q).1) ^ 2 +
      ((hB.rectCoordEquiv hAxes p).2 - (hB.rectCoordEquiv hAxes q).2) ^ 2 :=
  dist_sq_eq_rectCoordMap_of_pythagorean hB.isEuclideanNeutralGeometry
    (fun {_} hl p {_} hx ↦ hB.pythagorean_perpFoot hl p hx) hAxes p q

/-- **Exact Two-Point Distance Formula in Birkhoff Geometry**:
$d(p, q) = d_{\mathrm{Euc}}(B(p), B(q))$. -/
theorem IsBirkhoffGeometry.dist_eq_euclideanPlaneDist_rectCoordEquiv
    (hB : IsBirkhoffGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) (p q : P) :
    d p q = euclideanPlaneDist (hB.rectCoordEquiv hAxes p) (hB.rectCoordEquiv hAxes q) := by
  rw [euclideanPlaneDist_apply, ← hB.dist_sq_eq_rectCoordEquiv hAxes p q,
    Real.sqrt_sq (hB.isProtractorGeometry.1.1.isDistanceFunction.nonneg p q)]

/-- Pullback form of the distance formula in Birkhoff geometry: $B^* d_{\mathrm{Euc}} = d$. -/
theorem IsBirkhoffGeometry.comapDist_rectCoordEquiv (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) :
    comapDist (hB.rectCoordEquiv hAxes) euclideanPlaneDist = d := by
  ext p q; exact (hB.dist_eq_euclideanPlaneDist_rectCoordEquiv hAxes p q).symm

/-- **Exact Two-Point Squared Distance Formula in Euclidean Neutral Geometry**:
$d(p, q)^2 = (x_p - x_q)^2 + (y_p - y_q)^2$. -/
theorem IsEuclideanNeutralGeometry.dist_sq_eq_rectCoordEquiv
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy)
    (p q : P) :
    d p q ^ 2 = ((IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes p).1 -
        (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes q).1) ^ 2 +
      ((IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes p).2 -
        (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes q).2) ^ 2 :=
  dist_sq_eq_rectCoordMap_of_pythagorean hE
    (fun {_} hl p {_} hx ↦ IsEuclideanNeutralGeometry.pythagorean_perpFoot hE hl p hx) hAxes p q

/-- **Exact Two-Point Distance Formula in Euclidean Neutral Geometry**:
$d(p, q) = d_{\mathrm{Euc}}(B(p), B(q))$. -/
theorem IsEuclideanNeutralGeometry.dist_eq_euclideanPlaneDist_rectCoordEquiv
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy)
    (p q : P) :
    d p q = euclideanPlaneDist (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes p)
      (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes q) := by
  rw [euclideanPlaneDist_apply,
    ← IsEuclideanNeutralGeometry.dist_sq_eq_rectCoordEquiv hE hAxes p q,
    Real.sqrt_sq (hE.isNeutralGeometry.1.1.1.isDistanceFunction.nonneg p q)]

/-- Pullback form of the distance formula in Euclidean neutral geometry:
$B^* d_{\mathrm{Euc}} = d$. -/
theorem IsEuclideanNeutralGeometry.comapDist_rectCoordEquiv
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) :
    comapDist (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes) euclideanPlaneDist = d := by
  ext p q
  exact (IsEuclideanNeutralGeometry.dist_eq_euclideanPlaneDist_rectCoordEquiv hE hAxes p q).symm
end TwoPointDistance
end EuclideanPythagoreanAndDistance

section EuclideanBenchmarks

private lemma isRulerFor_yAxis :
    IsRulerFor euclideanPlaneDist {p : ℝ × ℝ | p.1 = 0}
      ({p : ℝ × ℝ | p.1 = 0}.domRestrict Prod.snd) :=
  (isAmbientRulerFor_iff.mpr ⟨⟨fun _ _ ↦ trivial,
    fun p hp q hq h ↦ Prod.ext (Set.mem_ofPred_eq.mp hp |>.trans (Set.mem_ofPred_eq.mp hq).symm) h,
    fun r _ ↦ ⟨(0, r), rfl, rfl⟩⟩, fun p hp q hq ↦ by
      rw [euclideanPlaneDist_apply, Set.mem_ofPred_eq.mp hp, Set.mem_ofPred_eq.mp hq]
      simp [Real.sqrt_sq_eq_abs]⟩).isRulerFor_domRestrict

/-- Positive benchmark witness for `PaperLib.BirkhoffGeometry.IsOrthogonalAxes`: the standard
$x$- and $y$-axes through $(0, 0)$ in the Euclidean plane. -/
theorem isOrthogonalAxes_euclideanPlane_std :
    IsOrthogonalAxes euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle (0, 0)
      {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | p.1 = 0}
      ({p : ℝ × ℝ | p.2 = 0}.domRestrict Prod.fst)
      ({p : ℝ × ℝ | p.1 = 0}.domRestrict Prod.snd) :=
  ⟨arePerpendicular_euclideanPlane_witness, rfl, rfl, isRulerFor_xAxis, rfl, isRulerFor_yAxis, rfl⟩

/-- Negative benchmark witness for `PaperLib.BirkhoffGeometry.IsOrthogonalAxes`: shifting the
$x$-axis ruler by $+1$ violates $f_x(o) = 0$. -/
theorem not_isOrthogonalAxes_euclideanPlane_shifted :
    ¬ IsOrthogonalAxes euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle (0, 0)
        {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | p.1 = 0} (fun x ↦ x.1.1 + 1)
        ({p : ℝ × ℝ | p.1 = 0}.domRestrict Prod.snd) := by
  intro hAxes
  have h0 := hAxes.ruler_origin_left_of_mem (rfl : ((0 : ℝ), (0 : ℝ)).2 = 0)
  norm_num at h0

/-- On the Euclidean plane equipped with `isOrthogonalAxes_euclideanPlane_std`, the rectangular
coordinate equivalence acts as the identity map $p \mapsto p$ on $\mathbb{R} \times \mathbb{R}$. -/
@[simp, grind =]
theorem rectCoordEquiv_euclideanPlane_std_apply (p : ℝ × ℝ) :
    IsEuclideanNeutralGeometry.rectCoordEquiv isEuclideanNeutralGeometry_euclideanPlane
      isOrthogonalAxes_euclideanPlane_std p = p := by
  set B := IsEuclideanNeutralGeometry.rectCoordEquiv isEuclideanNeutralGeometry_euclideanPlane
    isOrthogonalAxes_euclideanPlane_std
  have h00 : B (0, 0) = (0, 0) :=
    IsEuclideanNeutralGeometry.rectCoordEquiv_origin isEuclideanNeutralGeometry_euclideanPlane _
  have h10 : B (1, 0) = (1, 0) :=
    IsEuclideanNeutralGeometry.rectCoordEquiv_of_mem_left
      isEuclideanNeutralGeometry_euclideanPlane _ (rfl : ((1 : ℝ), (0 : ℝ)).2 = 0)
  have h01 : B (0, 1) = (0, 1) :=
    IsEuclideanNeutralGeometry.rectCoordEquiv_of_mem_right
      isEuclideanNeutralGeometry_euclideanPlane _ (rfl : ((0 : ℝ), (1 : ℝ)).1 = 0)
  have d0 := IsEuclideanNeutralGeometry.dist_sq_eq_rectCoordEquiv
    isEuclideanNeutralGeometry_euclideanPlane isOrthogonalAxes_euclideanPlane_std p (0, 0)
  have d1 := IsEuclideanNeutralGeometry.dist_sq_eq_rectCoordEquiv
    isEuclideanNeutralGeometry_euclideanPlane isOrthogonalAxes_euclideanPlane_std p (1, 0)
  have d2 := IsEuclideanNeutralGeometry.dist_sq_eq_rectCoordEquiv
    isEuclideanNeutralGeometry_euclideanPlane isOrthogonalAxes_euclideanPlane_std p (0, 1)
  rw [sq_euclideanPlaneDist, h00] at d0; rw [sq_euclideanPlaneDist, h10] at d1
  rw [sq_euclideanPlaneDist, h01] at d2; exact Prod.ext (by linarith) (by linarith)

end EuclideanBenchmarks

end PaperLib.BirkhoffGeometry
