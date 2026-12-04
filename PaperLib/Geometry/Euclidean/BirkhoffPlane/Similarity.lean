module

public import PaperLib.Geometry.Neutral.Dichotomy

/-!
# Birkhoff's Similarity Postulate, the Synthetic Pythagorean Theorem, and Euclidean Structure

This module formalizes Birkhoff's Side-Angle-Side (SAS) similarity postulate and Birkhoff plane
geometries on top of `PaperLib.Geometry.Neutral.Dichotomy` inside
`namespace PaperLib.BirkhoffGeometry`. We establish specialization at unit scale $k = 1$ to SAS
congruence and neutral geometry together with bijective pullback equivalences; prove synthetically
from protractor geometry and SAS similarity (without parallel lines or coordinate charts) that
every non-collinear right triangle has complementary acute angles summing to $\pi / 2$ and satisfies
the Pythagorean identity $d(a, c)^2 + d(b, c)^2 = d(a, b)^2$, along with unconditional extensions
to perpendicular lines and orthogonal feet; deduce failure of AAA congruence, Playfair's parallel
postulate, universal zero angular defect, triangle angle sum $\pi$, and Euclidean neutral structure;
and verify the Euclidean plane model alongside separating counterexamples on the Lorentzian
hyperboloid plane and the anisotropically scaled protractor plane.

## Main declarations

- `PaperLib.BirkhoffGeometry.SatisfiesSASSimilarity`,
  `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry`: Birkhoff's Side-Angle-Side similarity postulate
  for positive scale factors $k > 0$ and Birkhoff plane geometries.
- `PaperLib.BirkhoffGeometry.SatisfiesSASSimilarity.satisfiesSAS`,
  `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.isNeutralGeometry`,
  `PaperLib.BirkhoffGeometry.satisfiesSASSimilarity_comap`,
  `PaperLib.BirkhoffGeometry.isBirkhoffGeometry_comapLines`: specialization at $k = 1$ to SAS
  congruence and neutral geometry, and bijective pullback equivalences.
- `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.ang_add_ang_eq_pi_div_two_of_right_angle`,
  `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.pythagorean_of_not_areCollinear`,
  `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.pythagorean`,
  `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.pythagorean_isPerpFoot`,
  `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.pythagorean_perpFoot`: synthetic complementary-angle
  theorem and Pythagorean identities for right triangles, perpendicular lines, and orthogonal feet.
- `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.not_satisfiesAAACongruence`,
  `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.satisfiesPlayfair`,
  `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.isEuclideanNeutralGeometry`,
  `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.hasZeroAngularDefect`,
  `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.triangleAngleSum_eq_pi`: Euclidean parallel and
  angle-sum consequences of Birkhoff's axioms.
- `PaperLib.BirkhoffGeometry.satisfiesSASSimilarity_euclideanPlane`,
  `PaperLib.BirkhoffGeometry.isBirkhoffGeometry_euclideanPlane`,
  `PaperLib.BirkhoffGeometry.not_satisfiesSASSimilarity_hyperboloidPlane`,
  `PaperLib.BirkhoffGeometry.not_isBirkhoffGeometry_hyperboloidPlane`,
  `PaperLib.BirkhoffGeometry.not_satisfiesSASSimilarity_verticalScaleEuclideanDist`,
  `PaperLib.BirkhoffGeometry.not_isBirkhoffGeometry_verticalScaleEuclideanDist`: Euclidean model
  and separating counterexamples.

## References

- G. D. Birkhoff, *A Set of Postulates for Plane Geometry, Based on Scale and Protractor*,
  Annals of Mathematics **33** (1932), 329–345, doi:10.2307/1968336.
- G. E. Martin, *The Foundations of Geometry and the Non-Euclidean Plane*,
  Undergraduate Texts in Mathematics, Springer (1982), doi:10.1007/978-1-4612-5725-7.
- R. Hartshorne, *Geometry: Euclid and Beyond*, Undergraduate Texts in Mathematics,
  Springer (2000), doi:10.1007/978-0-387-22676-7.
-/

public section

open BirkhoffGeometry

namespace PaperLib.BirkhoffGeometry

section Definitions

variable {P : Type*}

/-- A triple $(L, d, \mathrm{ang})$ on $P$ satisfies Birkhoff's *Side-Angle-Side (SAS) similarity
postulate* if for all non-collinear triples $(a, b, c)$ and $(a', b', c')$ in $P$ and every scale
factor $k > 0$ with $d(a', b') = k \, d(a, b)$, $\mathrm{ang}(b, a, c) = \mathrm{ang}(b', a', c')$,
and $d(a', c') = k \, d(a, c)$, one has $d(b', c') = k \, d(b, c)$,
$\mathrm{ang}(a, b, c) = \mathrm{ang}(a', b', c')$, and
$\mathrm{ang}(a, c, b) = \mathrm{ang}(a', c', b')$. -/
@[expose]
def SatisfiesSASSimilarity (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) : Prop :=
  ∀ a b c a' b' c' : P, ¬ AreCollinear L a b c → ¬ AreCollinear L a' b' c' →
    ∀ k : ℝ, 0 < k → d a' b' = k * d a b → ang b a c = ang b' a' c' → d a' c' = k * d a c →
      d b' c' = k * d b c ∧ ang a b c = ang a' b' c' ∧ ang a c b = ang a' c' b'

/-- Definitional unfolding of `PaperLib.BirkhoffGeometry.SatisfiesSASSimilarity`. -/
lemma satisfiesSASSimilarity_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) :
    SatisfiesSASSimilarity L d ang =
      (∀ a b c a' b' c' : P, ¬ AreCollinear L a b c → ¬ AreCollinear L a' b' c' →
        ∀ k : ℝ, 0 < k → d a' b' = k * d a b → ang b a c = ang b' a' c' → d a' c' = k * d a c →
          d b' c' = k * d b c ∧ ang a b c = ang a' b' c' ∧ ang a c b = ang a' c' b') := rfl

/-- Characterization of `PaperLib.BirkhoffGeometry.SatisfiesSASSimilarity` by proportional adjacent
sides and equal included angle implying proportional opposite side and equal remaining angles. -/
@[grind =] lemma satisfiesSASSimilarity_iff {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} :
    SatisfiesSASSimilarity L d ang ↔
      ∀ a b c a' b' c' : P, ¬ AreCollinear L a b c → ¬ AreCollinear L a' b' c' →
        ∀ k : ℝ, 0 < k → d a' b' = k * d a b → ang b a c = ang b' a' c' → d a' c' = k * d a c →
          d b' c' = k * d b c ∧ ang a b c = ang a' b' c' ∧ ang a c b = ang a' c' b' := Iff.rfl

/-- A triple $(L, d, \mathrm{ang})$ on $P$ is a *Birkhoff plane geometry* if it is a protractor
geometry satisfying Birkhoff's Side-Angle-Side similarity postulate. -/
@[expose]
def IsBirkhoffGeometry (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) : Prop :=
  IsProtractorGeometry L d ang ∧ SatisfiesSASSimilarity L d ang

/-- Definitional unfolding of `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry`. -/
lemma isBirkhoffGeometry_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) :
    IsBirkhoffGeometry L d ang =
      (IsProtractorGeometry L d ang ∧ SatisfiesSASSimilarity L d ang) := rfl

/-- Characterization of `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry` as a protractor geometry
satisfying `PaperLib.BirkhoffGeometry.SatisfiesSASSimilarity`. -/
@[simp, grind =] lemma isBirkhoffGeometry_iff {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} :
    IsBirkhoffGeometry L d ang ↔
      IsProtractorGeometry L d ang ∧ SatisfiesSASSimilarity L d ang := Iff.rfl

/-- Specializing `PaperLib.BirkhoffGeometry.SatisfiesSASSimilarity` to scale factor $k = 1$ yields
the Side-Angle-Side congruence postulate `BirkhoffGeometry.SatisfiesSAS`. -/
theorem SatisfiesSASSimilarity.satisfiesSAS {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} (hS : SatisfiesSASSimilarity L d ang) :
    SatisfiesSAS L d ang := by
  rw [satisfiesSAS_iff]
  intro a b c a' b' c' hnc hnc' hdab hang hdac
  obtain ⟨hdbc, hb, hc⟩ := (satisfiesSASSimilarity_iff.mp hS) a b c a' b' c' hnc hnc' 1 one_pos
    (by linarith) hang (by linarith)
  exact ⟨by linarith, hb, hc⟩

/-- A Birkhoff geometry has an underlying protractor geometry. -/
theorem IsBirkhoffGeometry.isProtractorGeometry {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} (hB : IsBirkhoffGeometry L d ang) :
    IsProtractorGeometry L d ang :=
  (isBirkhoffGeometry_iff.mp hB).1

/-- A Birkhoff geometry satisfies the Side-Angle-Side similarity postulate. -/
theorem IsBirkhoffGeometry.satisfiesSASSimilarity {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} (hB : IsBirkhoffGeometry L d ang) :
    SatisfiesSASSimilarity L d ang :=
  (isBirkhoffGeometry_iff.mp hB).2

/-- Every Birkhoff geometry is a neutral geometry. -/
theorem IsBirkhoffGeometry.isNeutralGeometry {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} (hB : IsBirkhoffGeometry L d ang) :
    IsNeutralGeometry L d ang :=
  isNeutralGeometry_iff.mpr ⟨hB.isProtractorGeometry, hB.satisfiesSASSimilarity.satisfiesSAS⟩

end Definitions

section Pullback

variable {P₁ P₂ : Type*}

/-- Pullback of a triple satisfying Side-Angle-Side similarity along a bijection satisfies SAS
similarity. -/
lemma SatisfiesSASSimilarity.comap (e : P₁ ≃ P₂) {L₂ : Set (Set P₂)} {d₂ : P₂ → P₂ → ℝ}
    {ang₂ : P₂ → P₂ → P₂ → ℝ} (hS : SatisfiesSASSimilarity L₂ d₂ ang₂) :
    SatisfiesSASSimilarity (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) :=
  fun a b c a' b' c' hnc hnc' k hk hdab hang hdac ↦
    hS (e a) (e b) (e c) (e a') (e b') (e c')
      (fun h ↦ hnc (areCollinear_comapLines.mpr h))
      (fun h ↦ hnc' (areCollinear_comapLines.mpr h)) k hk hdab hang hdac

/-- Pullback along a bijection preserves and reflects
`PaperLib.BirkhoffGeometry.SatisfiesSASSimilarity`. -/
theorem satisfiesSASSimilarity_comap (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ)
    (ang₂ : P₂ → P₂ → P₂ → ℝ) :
    SatisfiesSASSimilarity (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) ↔
      SatisfiesSASSimilarity L₂ d₂ ang₂ :=
  ⟨fun h ↦ comapLines_symm e L₂ ▸ comapDist_symm e d₂ ▸ comapAngle_symm e ang₂ ▸ h.comap e.symm,
   fun h ↦ h.comap e⟩

/-- Pullback along a bijection preserves and reflects
`PaperLib.BirkhoffGeometry.IsBirkhoffGeometry`. -/
theorem isBirkhoffGeometry_comapLines (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ)
    (ang₂ : P₂ → P₂ → P₂ → ℝ) :
    IsBirkhoffGeometry (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) ↔
      IsBirkhoffGeometry L₂ d₂ ang₂ := by
  simp only [isBirkhoffGeometry_iff, isProtractorGeometry_comapLines, satisfiesSASSimilarity_comap]

end Pullback

section SyntheticPythagoreanAndEuclidean

variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}

private lemma right_triangle_leg_extension (hB : IsBirkhoffGeometry L d ang) {a c b : P}
    (hnc : ¬ AreCollinear L a c b) (hc : ang a c b = Real.pi / 2) :
    ∃ p₂ : P, MetricBetween L d a c p₂ ∧ ¬ AreCollinear L b a p₂ ∧
      d a p₂ = (d c b ^ 2 + d c a ^ 2) / d c a ∧
      d b p₂ = d c b / d c a * d a b ∧
      ang c b a = ang c p₂ b ∧
      ang a b p₂ = ang c a b + ang c b a := by
  have hG := hB.isProtractorGeometry; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  have hSim := satisfiesSASSimilarity_iff.mp hB.satisfiesSASSimilarity
  have hac := ne₁₂_of_not_areCollinear hL hnc
  have hcb := ne₂₃_of_not_areCollinear hL hnc
  have ha₀_pos := hd.pos_of_ne hcb
  have hb₀_pos := hd.pos_of_ne hac.symm
  obtain ⟨p₂, hacp₂, hdcp₂⟩ :=
    exists_metricBetween_dist_eq hM hac (div_pos (pow_pos ha₀_pos 2) hb₀_pos)
  have hdap₂ : d a p₂ = (d c b ^ 2 + d c a ^ 2) / d c a := by
    have hsum := (metricBetween_iff.mp hacp₂).2.2.2.2
    rw [hd.comm a c, hdcp₂] at hsum
    have hne := hb₀_pos.ne'
    rw [← hsum]; field_simp; ring
  have hnc_cab : ¬ AreCollinear L c a b := fun h ↦ hnc h.perm₁₂
  have hnc_bap₂ : ¬ AreCollinear L b a p₂ := fun hcol ↦ by
    have hl_eq := (lineThrough_eq_of_metricBetween hL hacp₂).1
    have hb_ap₂ := (areCollinear_iff_mem_lineThrough hL (metricBetween_iff.mp hacp₂).2.2.1 b).mp
      hcol.rot
    exact hnc ((areCollinear_iff_mem_lineThrough hL hac b).mpr (hl_eq.symm ▸ hb_ap₂))
  have hnc_cbp₂ : ¬ AreCollinear L c b p₂ := fun h ↦
    hG.not_areCollinear_of_metricBetween_right hnc_bap₂ hacp₂ h.perm₁₂
  have hang_bcp₂ : ang b c p₂ = Real.pi / 2 := by
    have hsupp := hG.ang_add_ang_eq_pi_of_metricBetween hacp₂ hnc_cab
    linarith
  obtain ⟨hdbp₂, hang_cbp₂, hang_cp₂b⟩ := hSim c a b c b p₂ hnc_cab hnc_cbp₂ (d c b / d c a)
    (div_pos ha₀_pos hb₀_pos) (div_mul_cancel₀ _ hb₀_pos.ne').symm (hc.trans hang_bcp₂.symm)
    (by rw [hdcp₂]; ring)
  have hadd_b := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
    b a p₂ c hnc_bap₂ (hP.mem_angleInterior_of_metricBetween hnc_bap₂ hacp₂)
  refine ⟨p₂, hacp₂, hnc_bap₂, hdap₂, hdbp₂, hang_cp₂b, ?_⟩
  linarith [hG.ang_comm a b c, hang_cbp₂]

/-- **Birkhoff's Synthetic Complementary-Angle Theorem**: in any Birkhoff geometry, the two acute
angles of a non-collinear right triangle $\triangle acb$ with $\mathrm{ang}(a, c, b) = \pi / 2$
satisfy $\mathrm{ang}(c, a, b) + \mathrm{ang}(c, b, a) = \pi / 2$. -/
theorem IsBirkhoffGeometry.ang_add_ang_eq_pi_div_two_of_right_angle
    (hB : IsBirkhoffGeometry L d ang) {a c b : P}
    (hnc : ¬ AreCollinear L a c b) (hc : ang a c b = Real.pi / 2) :
    ang c a b + ang c b a = Real.pi / 2 := by
  have hG := hB.isProtractorGeometry; have hP := hG.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  have hSim := satisfiesSASSimilarity_iff.mp hB.satisfiesSASSimilarity
  have hac := ne₁₂_of_not_areCollinear hL hnc
  have hcb := ne₂₃_of_not_areCollinear hL hnc
  have hab := ne₁₃_of_not_areCollinear hL hnc
  have ha₀_pos := hd.pos_of_ne hcb
  have hb₀_pos := hd.pos_of_ne hac.symm
  have hc₀_pos := hd.pos_of_ne hab
  obtain ⟨p₂, hacp₂, hnc_bap₂, hdap₂, hdbp₂, hang_cp₂b, _⟩ :=
    right_triangle_leg_extension hB hnc hc
  set den := d c b ^ 2 + d c a ^ 2
  have hden_pos : 0 < den := by positivity
  set t := d c a ^ 2 / den
  have ht_pos : 0 < t := div_pos (pow_pos hb₀_pos 2) hden_pos
  have ht_lt : t < 1 := (div_lt_one hden_pos).mpr (by dsimp only [den]; nlinarith)
  obtain ⟨m, ⟨hm_ray, hdam⟩, _⟩ :=
    hM.existsUnique_mem_metricRay_dist_eq hab (mul_pos ht_pos hc₀_pos).le
  have hamb := hM.metricBetween_of_mem_metricRay_of_dist_lt hab hm_ray
    (hdam ▸ mul_pos ht_pos hc₀_pos) (hdam ▸ mul_lt_of_lt_one_left hc₀_pos ht_lt)
  have hdbm : d b m = d c b ^ 2 / den * d a b := by
    have hsum := (metricBetween_iff.mp hamb).2.2.2.2
    rw [hd.comm m b, hdam] at hsum
    have h1 : d b m = (1 - t) * d a b := by linarith
    rw [h1]; dsimp only [t, den]; field_simp [hden_pos.ne']; ring
  have hnc_cab : ¬ AreCollinear L c a b := fun h ↦ hnc h.perm₁₂
  have hnc_abp₂ : ¬ AreCollinear L a b p₂ := fun h ↦ hnc_bap₂ h.perm₁₂
  have hnc_amc : ¬ AreCollinear L a m c := fun h ↦
    hG.not_areCollinear_of_metricBetween_left hnc_cab hamb h.rot.rot
  have hnc_bmc : ¬ AreCollinear L b m c := fun h ↦
    hG.not_areCollinear_of_metricBetween_right hnc_cab hamb h.perm₁₃
  have hap₂ := (metricBetween_iff.mp hacp₂).2.2.1
  have ham := (metricBetween_iff.mp hamb).1
  have hp₂b := (ne₁₃_of_not_areCollinear hL hnc_bap₂).symm
  have hang_mac_bap₂ : ang m a c = ang b a p₂ := by
    rw [ang_eq_of_metricBetween_mid hG ham hacp₂, hG.ang_comm m a p₂,
      ang_eq_of_metricBetween_mid hG hap₂ hamb, hG.ang_comm p₂ a b]
  have hdac_t : d a c = t * d a p₂ := by
    rw [hd.comm a c, hdap₂]; dsimp only [t, den]
    field_simp [hden_pos.ne', hb₀_pos.ne']
  obtain ⟨_, _, hang_ap₂b_acm⟩ := hSim a b p₂ a m c hnc_abp₂ hnc_amc t ht_pos hdam
    hang_mac_bap₂.symm hdac_t
  have hang_bp₂a : ang b p₂ a = ang c b a := by
    rw [← ang_eq_of_metricBetween_mid hG hp₂b (hacp₂.symm hd), hG.ang_comm b p₂ c, ← hang_cp₂b]
  have hang_acm : ang a c m = ang c b a := by
    rw [← hang_ap₂b_acm, hG.ang_comm a p₂ b, hang_bp₂a]
  set k' := d c b * d c a / den
  have hk'_pos : 0 < k' := div_pos (mul_pos ha₀_pos hb₀_pos) hden_pos
  have hdbm_k' : d b m = k' * d p₂ b := by
    rw [hdbm, hd.comm p₂ b, hdbp₂]; dsimp only [k']
    field_simp [hden_pos.ne', hb₀_pos.ne']
  have hdbc_k' : d b c = k' * d p₂ a := by
    rw [hd.comm b c, hd.comm p₂ a, hdap₂]; dsimp only [k', den]
    field_simp [hden_pos.ne', hb₀_pos.ne']
  have hang_mbc : ang m b c = ang c b a := by
    rw [hG.ang_comm m b c, ang_eq_of_metricBetween_mid hG hcb.symm (hamb.symm hd)]
  obtain ⟨_, _, hang_p₂ab_bcm⟩ := hSim p₂ b a b m c (fun h ↦ hnc_abp₂ h.perm₁₃) hnc_bmc
    k' hk'_pos hdbm_k' (hang_bp₂a.trans hang_mbc.symm) hdbc_k'
  have hang_mcb : ang m c b = ang c a b := by
    rw [hG.ang_comm m c b, ← hang_p₂ab_bcm, hG.ang_comm p₂ a b,
      ← ang_eq_of_metricBetween_mid hG hab hacp₂, hG.ang_comm b a c]
  have hadd_c := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG).2.2).1
    c a b m hnc_cab (hP.mem_angleInterior_of_metricBetween hnc_cab hamb)
  linarith

/-- **Birkhoff's Synthetic Pythagorean Theorem (Non-Collinear Form)**: in any Birkhoff geometry,
every non-collinear right triangle $\triangle acb$ with $\mathrm{ang}(a, c, b) = \pi / 2$ satisfies
$d(a, c)^2 + d(b, c)^2 = d(a, b)^2$. -/
theorem IsBirkhoffGeometry.pythagorean_of_not_areCollinear
    (hB : IsBirkhoffGeometry L d ang) {a c b : P}
    (hnc : ¬ AreCollinear L a c b) (hc : ang a c b = Real.pi / 2) :
    d a c ^ 2 + d b c ^ 2 = d a b ^ 2 := by
  have hG := hB.isProtractorGeometry; have hM := hG.isPaschGeometry.isMetricGeometry
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  have hSim := satisfiesSASSimilarity_iff.mp hB.satisfiesSASSimilarity
  have hac := ne₁₂_of_not_areCollinear hL hnc
  have hab := ne₁₃_of_not_areCollinear hL hnc
  have hb₀_pos := hd.pos_of_ne hac.symm
  have hc₀_pos := hd.pos_of_ne hab
  obtain ⟨p₂, _, hnc_bap₂, hdap₂, hdbp₂, _, hang_abp₂⟩ :=
    right_triangle_leg_extension hB hnc hc
  have hcomp := hB.ang_add_ang_eq_pi_div_two_of_right_angle hnc hc
  have hang_right_b : ang a b p₂ = Real.pi / 2 := hang_abp₂.trans hcomp
  obtain ⟨hdap₂_sim, _, _⟩ := hSim c a b b a p₂ (fun h ↦ hnc h.perm₁₂) hnc_bap₂
    (d a b / d c a) (div_pos hc₀_pos hb₀_pos)
    (by rw [hd.comm b a, div_mul_cancel₀ _ hb₀_pos.ne'])
    (hc.trans hang_right_b.symm)
    (by rw [hdbp₂]; ring)
  have heq : (d c b ^ 2 + d c a ^ 2) / d c a = d a b / d c a * d a b := hdap₂.symm.trans hdap₂_sim
  have hne := hb₀_pos.ne'
  rw [div_mul_eq_mul_div, div_left_inj₀ hne] at heq
  rw [hd.comm a c, hd.comm b c]; linarith

/-- **Unconditional Pythagorean Theorem for Perpendicular Lines**: in any Birkhoff geometry, if
$l_1, l_2 \in L$ satisfy $l_1 \perp l_2$ with intersection point $c \in l_1 \cap l_2$, then for all
points $a \in l_1$ and $b \in l_2$ (including degenerate cases $a = c$ or $b = c$), one has
$d(a, c)^2 + d(b, c)^2 = d(a, b)^2$. -/
theorem IsBirkhoffGeometry.pythagorean (hB : IsBirkhoffGeometry L d ang)
    {l₁ l₂ : Set P} (hperp : ArePerpendicular L ang l₁ l₂)
    {a c b : P} (hc : c ∈ l₁ ∩ l₂) (ha : a ∈ l₁) (hb : b ∈ l₂) :
    d a c ^ 2 + d b c ^ 2 = d a b ^ 2 := by
  have hG := hB.isProtractorGeometry; have hM := hG.isPaschGeometry.isMetricGeometry
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  obtain rfl | hac := eq_or_ne a c
  · rw [hd.self, hd.comm b a]; ring
  obtain rfl | hbc := eq_or_ne b c
  · rw [hd.self]; ring
  have hnc : ¬ AreCollinear L a c b := fun hcol ↦ by
    have hl₁_eq := eq_lineThrough_of_mem hL hac hperp.mem_left ha hc.1
    have hb_l₁ : b ∈ l₁ := hl₁_eq ▸ (areCollinear_iff_mem_lineThrough hL hac b).mp hcol
    exact hbc (subsingleton_inter_of_mem_ne hL hperp.mem_left hperp.mem_right hperp.ne
      ⟨hb_l₁, hb⟩ hc)
  have hang := hG.ang_eq_pi_div_two_of_arePerpendicular hperp hc ⟨ha, hac⟩ ⟨hb, hbc⟩
  exact hB.pythagorean_of_not_areCollinear hnc hang

/-- **Orthogonal-Foot Pythagorean Identity (`IsPerpFoot` Form)**: in any Birkhoff geometry, if $q$
is an orthogonal foot of $p$ on $l$, then $d(p, q)^2 + d(x, q)^2 = d(p, x)^2$ for every $x \in l$.
-/
theorem IsBirkhoffGeometry.pythagorean_isPerpFoot (hB : IsBirkhoffGeometry L d ang)
    {p q x : P} {l : Set P} (hq : IsPerpFoot L ang p l q) (hx : x ∈ l) :
    d p q ^ 2 + d x q ^ 2 = d p x ^ 2 := by
  have hd := hB.isProtractorGeometry.isPaschGeometry.isMetricGeometry.isDistanceFunction
  obtain ⟨_, hql, rfl | ⟨_, hperp⟩⟩ := isPerpFoot_iff.mp hq
  · rw [hd.self, hd.comm x p]; ring
  · exact hB.pythagorean hperp ⟨mem_lineThrough_right L p q, hql⟩ (mem_lineThrough_left L p q) hx

/-- **Orthogonal-Foot Pythagorean Identity (`perpFoot` Form)**: in any Birkhoff geometry, for every
line $l \in L$, every point $p \in P$, and every point $x \in l$, one has
$d(p, \pi_l(p))^2 + d(x, \pi_l(p))^2 = d(p, x)^2$. -/
theorem IsBirkhoffGeometry.pythagorean_perpFoot (hB : IsBirkhoffGeometry L d ang)
    {l : Set P} (hl : l ∈ L) (p : P) {x : P} (hx : x ∈ l) :
    d p (hB.isNeutralGeometry.perpFoot hl p) ^ 2 +
      d x (hB.isNeutralGeometry.perpFoot hl p) ^ 2 = d p x ^ 2 :=
  hB.pythagorean_isPerpFoot (hB.isNeutralGeometry.perpFoot_spec hl p) hx

/-- Every Birkhoff geometry refutes Angle-Angle-Angle (AAA) triangle congruence via positive
dilation from a vertex. -/
theorem IsBirkhoffGeometry.not_satisfiesAAACongruence (hB : IsBirkhoffGeometry L d ang) :
    ¬ SatisfiesAAACongruence L d ang := by
  have hG := hB.isProtractorGeometry; have hM := hG.isPaschGeometry.isMetricGeometry
  have hL := hM.isIncidenceGeometry; have hd := hM.isDistanceFunction
  have hSim := satisfiesSASSimilarity_iff.mp hB.satisfiesSASSimilarity
  intro haaa
  obtain ⟨a, b, c, hab, _, hac, hnc⟩ := hL.exists_noncollinear
  have hdb_pos := hd.pos_of_ne hab
  have hdc_pos := hd.pos_of_ne hac
  obtain ⟨b', ⟨hb'_ray, hdb'⟩, _⟩ :=
    hM.existsUnique_mem_metricRay_dist_eq hab (by positivity : 0 ≤ 2 * d a b)
  obtain ⟨c', ⟨hc'_ray, hdc'⟩, _⟩ :=
    hM.existsUnique_mem_metricRay_dist_eq hac (by positivity : 0 ≤ 2 * d a c)
  have hab' : a ≠ b' := fun h ↦ by subst h; linarith [hd.self a]
  have hac' : a ≠ c' := fun h ↦ by subst h; linarith [hd.self a]
  have hb'_sdiff : b' ∈ metricRay L d a b \ {a} := ⟨hb'_ray, hab'.symm⟩
  have hc'_sdiff : c' ∈ metricRay L d a c \ {a} := ⟨hc'_ray, hac'.symm⟩
  have hl_ab' : lineThrough L a b' = lineThrough L a b :=
    (eq_lineThrough_of_mem hL hab' (lineThrough_mem hL hab) (mem_lineThrough_left L a b)
      (metricRay_subset_of_mem hL (lineThrough_mem hL hab) (mem_lineThrough_left L a b)
        (mem_lineThrough_right L a b) hab hb'_ray)).symm
  have hc'_ac := metricRay_subset_of_mem hL (lineThrough_mem hL hac)
    (mem_lineThrough_left L a c) (mem_lineThrough_right L a c) hac hc'_ray
  have hnc' : ¬ AreCollinear L a b' c' := fun hcol ↦ by
    have hc'_ab : c' ∈ lineThrough L a b :=
      hl_ab' ▸ (areCollinear_iff_mem_lineThrough hL hab' c').mp hcol
    have hl_ac_ab : lineThrough L a c = lineThrough L a b :=
      (eq_lineThrough_of_mem hL hac' (lineThrough_mem hL hac) (mem_lineThrough_left L a c)
        hc'_ac).trans
        (eq_lineThrough_of_mem hL hac' (lineThrough_mem hL hab) (mem_lineThrough_left L a b)
          hc'_ab).symm
    exact hnc ((areCollinear_iff_mem_lineThrough hL hab c).mpr
      (hl_ac_ab ▸ mem_lineThrough_right L a c))
  have hang_a := hG.ang_eq_of_mem_metricRay hab hac hb'_sdiff hc'_sdiff
  obtain ⟨_, hang_b, hang_c⟩ :=
    hSim a b c a b' c' hnc hnc' 2 zero_lt_two hdb' hang_a hdc'
  have hcong := (satisfiesAAACongruence_iff.mp haaa) a b c a b' c' hnc hnc' hang_a hang_b hang_c
  linarith [(areCongruentTriangles_iff.mp hcong).2.2.1, hdb']

/-- Every Birkhoff geometry satisfies Playfair's parallel postulate. -/
theorem IsBirkhoffGeometry.satisfiesPlayfair (hB : IsBirkhoffGeometry L d ang) :
    SatisfiesPlayfair L :=
  hB.isNeutralGeometry.satisfiesPlayfair_iff_not_satisfiesAAACongruence.mpr
    hB.not_satisfiesAAACongruence

/-- Every Birkhoff geometry is a Euclidean neutral geometry. -/
theorem IsBirkhoffGeometry.isEuclideanNeutralGeometry (hB : IsBirkhoffGeometry L d ang) :
    IsEuclideanNeutralGeometry L d ang :=
  isEuclideanNeutralGeometry_iff.mpr ⟨hB.isNeutralGeometry, hB.satisfiesPlayfair⟩

/-- Every Birkhoff geometry has universal zero angular defect. -/
theorem IsBirkhoffGeometry.hasZeroAngularDefect (hB : IsBirkhoffGeometry L d ang) :
    HasZeroAngularDefect L ang :=
  hB.isNeutralGeometry.satisfiesPlayfair_iff_hasZeroAngularDefect.mp hB.satisfiesPlayfair

/-- In any Birkhoff geometry, every non-collinear triangle has angle sum $\pi$. -/
theorem IsBirkhoffGeometry.triangleAngleSum_eq_pi (hB : IsBirkhoffGeometry L d ang) {a b c : P}
    (hnc : ¬ AreCollinear L a b c) :
    triangleAngleSum ang a b c = Real.pi :=
  hB.isEuclideanNeutralGeometry.triangleAngleSum_eq_pi hnc

end SyntheticPythagoreanAndEuclidean

section ModelsAndCounterexamples

private lemma euclideanPlaneDist_homothety (o p q : ℝ × ℝ) {k : ℝ} (hk : 0 < k) :
    euclideanPlaneDist (o + k • (p - o)) (o + k • (q - o)) = k * euclideanPlaneDist p q := by
  rw [euclideanPlaneDist_apply, euclideanPlaneDist_apply]
  have hrad : ((o + k • (p - o)).1 - (o + k • (q - o)).1) ^ 2 +
      ((o + k • (p - o)).2 - (o + k • (q - o)).2) ^ 2 =
      k ^ 2 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub,
      Prod.snd_add, Prod.smul_snd, Prod.snd_sub]; ring
  rw [hrad, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]

private lemma euclideanPlaneAngle_homothety (o x y z : ℝ × ℝ) {k : ℝ} (hk : 0 < k) :
    euclideanPlaneAngle (o + k • (x - o)) (o + k • (y - o)) (o + k • (z - o)) =
      euclideanPlaneAngle x y z := by
  have hsmul (u v : ℝ × ℝ) :
      WithLp.toLp 2 (o + k • (u - o)) -ᵥ WithLp.toLp 2 (o + k • (v - o)) =
        k • (WithLp.toLp 2 u -ᵥ WithLp.toLp 2 v) := by
    apply WithLp.ofLp_injective 2; ext <;> simp [vsub_eq_sub] <;> ring
  rw [euclideanPlaneAngle_apply, euclideanPlaneAngle_apply,
    EuclideanGeometry.angle, EuclideanGeometry.angle, hsmul x y, hsmul z y,
    InnerProductGeometry.angle_smul_smul hk.ne']

/-- Positive witness for `PaperLib.BirkhoffGeometry.SatisfiesSASSimilarity`: the Euclidean plane
satisfies Side-Angle-Side triangle similarity. -/
theorem satisfiesSASSimilarity_euclideanPlane :
    SatisfiesSASSimilarity euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle := by
  rw [satisfiesSASSimilarity_iff]
  intro a b c a' b' c' hnc hnc' k hk hdab hang hdac
  set b₁ : ℝ × ℝ := a + k • (b - a)
  set c₁ : ℝ × ℝ := a + k • (c - a)
  have ha₁ : a + k • (a - a) = a := by simp
  have hnc₁ : ¬ AreCollinear euclideanPlaneLines a b₁ c₁ := fun hcol ↦ by
    have h0 := planeCross_eq_zero_iff_areCollinear.mpr hcol
    have hscale : (b₁.1 - a.1) * (c₁.2 - a.2) - (b₁.2 - a.2) * (c₁.1 - a.1) =
        k ^ 2 * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) := by
      simp only [b₁, c₁, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub,
        Prod.snd_add, Prod.smul_snd, Prod.snd_sub]; ring
    rw [hscale] at h0
    exact hnc (planeCross_eq_zero_iff_areCollinear.mp
      ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hk.ne')))
  have hdab₁ : euclideanPlaneDist a b₁ = euclideanPlaneDist a' b' := by
    have h := euclideanPlaneDist_homothety a a b hk; rw [ha₁] at h; exact h.trans hdab.symm
  have hdac₁ : euclideanPlaneDist a c₁ = euclideanPlaneDist a' c' := by
    have h := euclideanPlaneDist_homothety a a c hk; rw [ha₁] at h; exact h.trans hdac.symm
  have hang₁ : euclideanPlaneAngle b₁ a c₁ = euclideanPlaneAngle b' a' c' := by
    have h := euclideanPlaneAngle_homothety a b a c hk; rw [ha₁] at h; exact h.trans hang
  obtain ⟨hdbc, hang_b, hang_c⟩ :=
    (satisfiesSAS_iff.mp satisfiesSAS_euclideanPlane) a b₁ c₁ a' b' c' hnc₁ hnc' hdab₁ hang₁ hdac₁
  have hb_ang : euclideanPlaneAngle a b₁ c₁ = euclideanPlaneAngle a b c := by
    simpa only [ha₁] using euclideanPlaneAngle_homothety a a b c hk
  have hc_ang : euclideanPlaneAngle a c₁ b₁ = euclideanPlaneAngle a c b := by
    simpa only [ha₁] using euclideanPlaneAngle_homothety a a c b hk
  exact ⟨hdbc.symm.trans (euclideanPlaneDist_homothety a b c hk),
    hb_ang.symm.trans hang_b, hc_ang.symm.trans hang_c⟩

/-- Positive witness for `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry`: the Euclidean plane
$(\mathbb{R}^2, \mathcal{L}_{\mathrm{Euc}}, d_{\mathrm{Euc}}, \angle_{\mathrm{Euc}})$ is a Birkhoff
geometry. -/
theorem isBirkhoffGeometry_euclideanPlane :
    IsBirkhoffGeometry euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle :=
  isBirkhoffGeometry_iff.mpr
    ⟨isProtractorGeometry_euclideanPlane, satisfiesSASSimilarity_euclideanPlane⟩

/-- Negative witness for `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry`: the Lorentzian
hyperboloid neutral plane is not a Birkhoff geometry. -/
theorem not_isBirkhoffGeometry_hyperboloidPlane :
    ¬ IsBirkhoffGeometry hyperboloidPlaneLines TauCeti.Hyperboloid.hyperboloidDist
        hyperboloidPlaneAngle :=
  fun hB ↦ not_satisfiesPlayfair_hyperboloidPlane hB.satisfiesPlayfair

/-- Negative witness for `PaperLib.BirkhoffGeometry.SatisfiesSASSimilarity`: the Lorentzian
hyperboloid neutral plane fails Side-Angle-Side similarity. -/
theorem not_satisfiesSASSimilarity_hyperboloidPlane :
    ¬ SatisfiesSASSimilarity hyperboloidPlaneLines TauCeti.Hyperboloid.hyperboloidDist
        hyperboloidPlaneAngle :=
  fun hS ↦ not_isBirkhoffGeometry_hyperboloidPlane
    (isBirkhoffGeometry_iff.mpr
      ⟨(isNeutralGeometry_iff.mp isNeutralGeometry_hyperboloidPlane).1, hS⟩)

/-- Negative witness for `PaperLib.BirkhoffGeometry.SatisfiesSASSimilarity`: the vertically scaled
protractor plane $(\mathbb{R}^2, \mathcal{L}_{\mathrm{Euc}}, e^*d_{\mathrm{Euc}},
\angle_{\mathrm{Euc}})$ fails Side-Angle-Side similarity. -/
theorem not_satisfiesSASSimilarity_verticalScaleEuclideanDist :
    ¬ SatisfiesSASSimilarity euclideanPlaneLines
        (comapDist verticalScaleEquiv euclideanPlaneDist) euclideanPlaneAngle :=
  fun hS ↦ not_satisfiesSAS_verticalScaleEuclideanDist hS.satisfiesSAS

/-- Negative witness for `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry`: the vertically scaled
protractor plane is not a Birkhoff geometry, despite satisfying Playfair's parallel postulate. -/
theorem not_isBirkhoffGeometry_verticalScaleEuclideanDist :
    ¬ IsBirkhoffGeometry euclideanPlaneLines
        (comapDist verticalScaleEquiv euclideanPlaneDist) euclideanPlaneAngle :=
  fun hB ↦ not_isNeutralGeometry_verticalScaleEuclideanDist hB.isNeutralGeometry

end ModelsAndCounterexamples

end PaperLib.BirkhoffGeometry
