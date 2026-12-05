module

public import PaperLib.Geometry.Euclidean.BirkhoffPlane.Coordinates

/-!
# Rectangular Coordinate Categoricity, Euclidean Neutral Equivalence, and Frame Transitions

Second half of Section 2 of Birkhoff plane geometry in `namespace PaperLib.BirkhoffGeometry`:
metric characterization of collinearity and line/angle rigidity across neutral geometries sharing
$(L, d)$, Euclidean collinear angle boundary values, full collinear-metric-angular rectangular
coordinate categoricity with respect to
$(\mathbb{R}^2, \mathcal{L}_{\mathrm{Euc}}, d_{\mathrm{Euc}}, \angle_{\mathrm{Euc}})$, the converse
equivalence between Birkhoff plane geometries and Euclidean neutral geometries, and orthogonal
`LinearIsometryEquiv` frame transitions between rectangular coordinate systems sharing an origin.

## Main declarations

- `PaperLib.BirkhoffGeometry.HasEuclideanAngleBoundary`,
  `PaperLib.BirkhoffGeometry.hasEuclideanAngleBoundary_comap`,
  `PaperLib.BirkhoffGeometry.hasEuclideanAngleBoundary_euclideanPlane`: Euclidean collinear angle
  boundary values and their bijective pullback and Euclidean plane model properties.
- `PaperLib.BirkhoffGeometry.IsNeutralGeometry.areCollinear_iff_dist_add`,
  `PaperLib.BirkhoffGeometry.IsNeutralGeometry.lines_eq_of_dist_eq`,
  `PaperLib.BirkhoffGeometry.IsNeutralGeometry.ang_eq_of_not_areCollinear`,
  `PaperLib.BirkhoffGeometry.IsNeutralGeometry.ang_eq_of_hasEuclideanAngleBoundary`: intrinsic
  metric determination of collinearity, line families, and angle measures in neutral geometry.
- `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.comapLines_rectCoordEquiv`,
  `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.comapLines_rectCoordEquiv`,
  `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.comapAngle_rectCoordEquiv_of_not_areCollinear`,
  `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.comapAngle_rectCoordEquiv_eq_iff`,
  `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.comapAngle_rectCoordEquiv_eq`, and
`PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.comapAngle_rectCoordEquiv_of_not_areCollinear`
  for full collinear and angular rectangular coordinate categoricity.
- `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.satisfiesSASSimilarity`,
  `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.isBirkhoffGeometry`,
  `PaperLib.BirkhoffGeometry.isBirkhoffGeometry_iff_isEuclideanNeutralGeometry`: converse SAS
  similarity theorem and equivalence between Birkhoff and Euclidean neutral geometries.
- `PaperLib.BirkhoffGeometry.prodEquivEuclideanSpaceFinTwo`,
  `PaperLib.BirkhoffGeometry.linearIsometryEquivOfOriginIsometry`,
  `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.axisTransitionEquiv`,
  `PaperLib.BirkhoffGeometry.IsEuclideanNeutralGeometry.axisTransitionLinearIsometryEquiv`,
  `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.axisTransitionEquiv`,
  `PaperLib.BirkhoffGeometry.IsBirkhoffGeometry.axisTransitionLinearIsometryEquiv`: isometric
  coordinate frame transitions at a shared origin and their `LinearIsometryEquiv` transport on
  `EuclideanSpace ℝ (Fin 2)`.

## References

- George D. Birkhoff, *A Set of Postulates for Plane Geometry, Based on Scale and Protractor*,
  Annals of Mathematics **33** (1932), 329–345, doi:10.2307/1968336.
- George E. Martin, *The Foundations of Geometry and the Non-Euclidean Plane*, Undergraduate Texts
  in Mathematics, Springer, 1982, doi:10.1007/978-1-4612-5725-7.
- Robin Hartshorne, *Geometry: Euclid and Beyond*, Undergraduate Texts in Mathematics, Springer,
  2000, doi:10.1007/978-0-387-22676-7.
-/

public section

open BirkhoffGeometry

namespace PaperLib.BirkhoffGeometry

section AngleBoundary
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}

/-- Predicate stating that $\mathrm{ang}$ adopts the Euclidean collinear boundary values: $0$ along
open common rays, $\pi$ when $b * a * c$, and $\pi / 2$ when $a = b$ or $a = c$. -/
@[expose] def HasEuclideanAngleBoundary (L : Set (Set P)) (d : P → P → ℝ)
    (ang : P → P → P → ℝ) : Prop :=
  (∀ a b c : P, a ≠ b → c ∈ metricRay L d a b \ {a} → ang b a c = 0) ∧
    (∀ a b c : P, MetricBetween L d b a c → ang b a c = Real.pi) ∧
    (∀ a c : P, ang a a c = Real.pi / 2) ∧ ∀ a b : P, ang b a a = Real.pi / 2

lemma hasEuclideanAngleBoundary_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) :
    HasEuclideanAngleBoundary L d ang =
      ((∀ a b c : P, a ≠ b → c ∈ metricRay L d a b \ {a} → ang b a c = 0) ∧
        (∀ a b c : P, MetricBetween L d b a c → ang b a c = Real.pi) ∧
        (∀ a c : P, ang a a c = Real.pi / 2) ∧ ∀ a b : P, ang b a a = Real.pi / 2) := rfl

@[grind =] lemma hasEuclideanAngleBoundary_iff : HasEuclideanAngleBoundary L d ang ↔
    (∀ a b c : P, a ≠ b → c ∈ metricRay L d a b \ {a} → ang b a c = 0) ∧
      (∀ a b c : P, MetricBetween L d b a c → ang b a c = Real.pi) ∧
      (∀ a c : P, ang a a c = Real.pi / 2) ∧ ∀ a b : P, ang b a a = Real.pi / 2 := Iff.rfl

/-- Pullback along a bijection preserves and reflects
`PaperLib.BirkhoffGeometry.HasEuclideanAngleBoundary`. -/
theorem hasEuclideanAngleBoundary_comap {P₁ P₂ : Type*} (e : P₁ ≃ P₂) (L₂ : Set (Set P₂))
    (d₂ : P₂ → P₂ → ℝ) (ang₂ : P₂ → P₂ → P₂ → ℝ) :
    HasEuclideanAngleBoundary (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) ↔
      HasEuclideanAngleBoundary L₂ d₂ ang₂ := by
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun a b c hab hc ↦ ?_, fun a b c hbtw ↦ ?_,
    fun a c ↦ by simpa [comapAngle_apply] using h3 (e.symm a) (e.symm c),
    fun a b ↦ by simpa [comapAngle_apply] using h4 (e.symm a) (e.symm b)⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun a b c hab hc ↦ ?_,
      fun a b c hbtw ↦ h2 (e a) (e b) (e c) ((metricBetween_comap e L₂ d₂ b a c).mp hbtw),
      fun a c ↦ h3 (e a) (e c), fun a b ↦ h4 (e a) (e b)⟩⟩
  · have hc' : e.symm c ∈
        metricRay (comapLines e L₂) (comapDist e d₂) (e.symm a) (e.symm b) \ {e.symm a} := by
      rw [metricRay_comap]; exact ⟨by simpa using hc.1, fun h ↦ hc.2 (by simpa using congrArg e h)⟩
    simpa [comapAngle_apply] using h1 (e.symm a) (e.symm b) (e.symm c) (e.symm.injective.ne hab) hc'
  · simpa [comapAngle_apply] using h2 (e.symm a) (e.symm b) (e.symm c)
      ((metricBetween_comap e L₂ d₂ _ _ _).mpr (by simpa using hbtw))
  · rw [metricRay_comap] at hc; exact h1 (e a) (e b) (e c) (e.injective.ne hab)
      ⟨hc.1, fun h ↦ hc.2 (e.injective (Set.mem_singleton_iff.mp h))⟩

/-- `BirkhoffGeometry.euclideanPlaneAngle` satisfies
`PaperLib.BirkhoffGeometry.HasEuclideanAngleBoundary`. -/
theorem hasEuclideanAngleBoundary_euclideanPlane :
    HasEuclideanAngleBoundary euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle := by
  refine ⟨fun a b c hab hc ↦ ?_, fun a b c hbtw ↦ ?_,
    fun a c ↦ by rw [euclideanPlaneAngle_apply]; exact EuclideanGeometry.angle_self_left _ _,
    fun a b ↦ by rw [euclideanPlaneAngle_apply]; exact EuclideanGeometry.angle_self_right _ _⟩
  · rw [metricRay_euclideanPlane_eq hab] at hc; rcases hc with ⟨⟨t, ht0, rfl⟩, hc_ne⟩
    have ht : 0 < t := lt_of_le_of_ne ht0 fun h0 ↦ hc_ne (by simp [← h0])
    have hsmul : t • (WithLp.toLp 2 b -ᵥ WithLp.toLp 2 a) =
        WithLp.toLp 2 (a + t • (b - a)) -ᵥ WithLp.toLp 2 a := by
      apply WithLp.ofLp_injective 2; ext <;> simp [vsub_eq_sub]
    rw [euclideanPlaneAngle_apply, EuclideanGeometry.angle_smul_right_of_pos _ ht hsmul,
      EuclideanGeometry.angle_self_of_ne (fun h ↦ hab (congrArg WithLp.ofLp h).symm)]
  · rcases metricBetween_euclideanPlane_iff.mp hbtw with ⟨_, t, ⟨ht0, ht1⟩, ha⟩
    have hsbtw : Sbtw ℝ (WithLp.toLp 2 b) (WithLp.toLp 2 a) (WithLp.toLp 2 c) :=
      ⟨⟨t, ⟨ht0.le, ht1.le⟩, by
          apply WithLp.ofLp_injective 2; ext <;> simp [AffineMap.lineMap_apply, ha, vsub_eq_sub,
            add_comm]⟩,
        fun heq ↦ hbtw.1 (congrArg WithLp.ofLp heq).symm,
        fun heq ↦ hbtw.2.1 (congrArg WithLp.ofLp heq)⟩
    rw [euclideanPlaneAngle_apply]; exact hsbtw.angle₁₂₃_eq_pi

end AngleBoundary

section AbstractRigidity
variable {P : Type*}

private lemma real_abs_add_trichotomy (x y z : ℝ) :
    |x - y| + |y - z| = |x - z| ∨ |y - z| + |z - x| = |y - x| ∨ |z - x| + |x - y| = |z - y| := by
  rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;>
      rcases le_total x z with hxz | hzx
  · left; rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; ring
  · obtain rfl : x = y := by linarith
    obtain rfl : x = z := by linarith
    simp
  · right; left; rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; ring
  · right; right; rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; ring
  · right; right; rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; ring
  · right; left; rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; ring
  · obtain rfl : x = y := by linarith
    obtain rfl : x = z := by linarith
    simp
  · left; rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; ring

/-- **Metric Characterization of Collinearity in Neutral Geometry**: three points $u, v, w \in P$
are collinear if and only if one of the three metric triangle-equality relations holds. -/
theorem IsNeutralGeometry.areCollinear_iff_dist_add {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} (hN : IsNeutralGeometry L d ang) (u v w : P) :
    AreCollinear L u v w ↔
      d u v + d v w = d u w ∨ d v w + d w u = d v u ∨ d w u + d u v = d w v := by
  have hM := hN.1.isPaschGeometry.isMetricGeometry; have hL := hM.isIncidenceGeometry
  refine ⟨fun ⟨l, hl, hu, hv, hw⟩ ↦ ?_, fun hdisj ↦ ?_⟩
  · obtain ⟨f, hf⟩ := (hasRulerPostulate_iff.mp hM.hasRulerPostulate) l hl
    rw [← hf.abs_sub_eq ⟨u, hu⟩ ⟨v, hv⟩, ← hf.abs_sub_eq ⟨v, hv⟩ ⟨w, hw⟩,
      ← hf.abs_sub_eq ⟨u, hu⟩ ⟨w, hw⟩, ← hf.abs_sub_eq ⟨w, hw⟩ ⟨u, hu⟩,
      ← hf.abs_sub_eq ⟨v, hv⟩ ⟨u, hu⟩, ← hf.abs_sub_eq ⟨w, hw⟩ ⟨v, hv⟩]
    exact real_abs_add_trichotomy _ _ _
  · have hstep {x y z : P} (heq : d x y + d y z = d x z) : AreCollinear L x y z := by
      rcases hN.dist_eq_add_iff.mp heq.symm with rfl | rfl | hbtw
      · exact hL.areCollinear_left_left x z
      · exact hL.areCollinear_right_right x y
      · exact (metricBetween_iff.mp hbtw).2.2.2.1
    exact hdisj.elim hstep fun h ↦ h.elim (fun h2 ↦ (hstep h2).rot.rot) fun h3 ↦ (hstep h3).rot

/-- **Line Rigidity from Shared Distance**: any two neutral geometries on $P$ sharing the same
distance function $d$ have identical line families $L_1 = L_2$. -/
theorem IsNeutralGeometry.lines_eq_of_dist_eq {L₁ L₂ : Set (Set P)} {d : P → P → ℝ}
    {ang₁ ang₂ : P → P → P → ℝ} (hN₁ : IsNeutralGeometry L₁ d ang₁)
    (hN₂ : IsNeutralGeometry L₂ d ang₂) : L₁ = L₂ := by
  have hcol (u v w : P) := (IsNeutralGeometry.areCollinear_iff_dist_add hN₁ u v w).trans
    (IsNeutralGeometry.areCollinear_iff_dist_add hN₂ u v w).symm
  have hsub {LA LB : Set (Set P)} {angA angB : P → P → P → ℝ}
      (hNA : IsNeutralGeometry LA d angA) (hNB : IsNeutralGeometry LB d angB)
      (hc : ∀ u v w : P, AreCollinear LA u v w ↔ AreCollinear LB u v w) : LA ⊆ LB := by
    intro l hl
    have hMA := hNA.1.isPaschGeometry.isMetricGeometry; have hLA := hMA.isIncidenceGeometry
    have hLB := hNB.1.isPaschGeometry.isMetricGeometry.isIncidenceGeometry
    obtain ⟨f, hf⟩ := (hasRulerPostulate_iff.mp hMA.hasRulerPostulate) l hl
    obtain ⟨p, hp0⟩ := hf.surjective 0; obtain ⟨q, hq1⟩ := hf.surjective 1
    have hpq : p.1 ≠ q.1 := fun h ↦ by have := congrArg f (Subtype.ext h); linarith
    have hl_eq : l = lineThrough LB p.1 q.1 := by
      ext r; rw [← areCollinear_iff_mem_lineThrough hLB hpq r, ← hc,
        areCollinear_iff_mem_lineThrough hLA hpq r, ← eq_lineThrough_of_mem hLA hpq hl p.2 q.2]
    exact hl_eq ▸ lineThrough_mem hLB hpq
  exact Set.Subset.antisymm (hsub hN₁ hN₂ hcol) (hsub hN₂ hN₁ fun u v w ↦ (hcol u v w).symm)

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

private lemma exists_grid_mem_Ioo {R a b : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ R) : ∃ n k : ℕ, 0 < (k : ℝ) * (R / (2 : ℝ) ^ (n + 1)) ∧
      (k : ℝ) * (R / (2 : ℝ) ^ (n + 1)) < R ∧
      a < (k : ℝ) * (R / (2 : ℝ) ^ (n + 1)) ∧ (k : ℝ) * (R / (2 : ℝ) ^ (n + 1)) < b := by
  obtain ⟨j, n, hj, h1, h2⟩ := exists_dyadic_mem_Ioo (div_nonneg ha hR.le)
    ((div_lt_div_iff_of_pos_right hR).mpr hab)
  refine ⟨n, 2 * j, ?_⟩
  have hs_eq : ((2 * j : ℕ) : ℝ) * (R / (2 : ℝ) ^ (n + 1)) = ((j : ℝ) / (2 : ℝ) ^ n) * R := by
    push_cast; rw [pow_succ]; ring
  have hlt_b : ((j : ℝ) / (2 : ℝ) ^ n) * R < b := (lt_div_iff₀ hR).mp h2
  rw [hs_eq]; exact ⟨mul_pos (div_pos (Nat.cast_pos.mpr hj) (by positivity)) hR,
    hlt_b.trans_le hb, (div_lt_iff₀ hR).mp h1, hlt_b⟩

private lemma midpoint_zero_linear {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hg0 : g 0 = 0)
    (hmono : ∀ {u v : ℝ}, -R < u → u < v → v < R → g u < g v)
    (hmid : ∀ {u v : ℝ}, -R < u → u < R → -R < v → v < R → g ((u + v) / 2) = (g u + g v) / 2) :
    ∃ c > 0, ∀ {t : ℝ}, -R < t → t < R → g t = c * t := by
  have hg_half {u : ℝ} (h1 : -R < u) (h2 : u < R) : g (u / 2) = g u / 2 := by
    have h := hmid (u := u) (v := 0) h1 h2 (by linarith) hR; rwa [add_zero, hg0, add_zero] at h
  have hg_neg {u : ℝ} (h1 : -R < u) (h2 : u < R) : g (-u) = -g u := by
    have h := hmid (u := u) (v := -u) h1 h2 (by linarith) (by linarith)
    rw [add_neg_cancel, zero_div, hg0] at h; linarith
  set c := g (R / 2) / (R / 2)
  have hc_pos : 0 < c := div_pos
    (by rw [← hg0]; exact hmono (by linarith) (by positivity) (by linarith)) (by positivity)
  have hg_pow (n : ℕ) : g (R / (2 : ℝ) ^ (n + 1)) = c * (R / (2 : ℝ) ^ (n + 1)) := by
    induction n with
    | zero => dsimp only [c]; norm_num; field_simp [hR.ne']
    | succ n ih =>
      have hpos : 0 < R / (2 : ℝ) ^ (n + 1) := by positivity
      have hle : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) :=
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos n)
      have hlt : R / (2 : ℝ) ^ (n + 1) < R := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      rw [show R / (2 : ℝ) ^ (n + 1 + 1) = (R / (2 : ℝ) ^ (n + 1)) / 2 by rw [div_div, ← pow_succ],
        hg_half (by linarith) hlt, ih]; ring
  have hg_grid (n k : ℕ) (hk : (k : ℝ) * (R / (2 : ℝ) ^ (n + 1)) < R) :
      g ((k : ℝ) * (R / (2 : ℝ) ^ (n + 1))) = c * ((k : ℝ) * (R / (2 : ℝ) ^ (n + 1))) := by
    set δ := R / (2 : ℝ) ^ (n + 1); have hδ : 0 < δ := by positivity
    have hpair : ∀ m : ℕ, ((m : ℝ) * δ < R → g ((m : ℝ) * δ) = c * ((m : ℝ) * δ)) ∧
        (((m + 1 : ℕ) : ℝ) * δ < R → g (((m + 1 : ℕ) : ℝ) * δ) = c * (((m + 1 : ℕ) : ℝ) * δ)) := by
      intro m; induction m with
      | zero => exact ⟨fun _ ↦ by simp [hg0], fun _ ↦ by push_cast; simp [δ, hg_pow n]⟩
      | succ m ih =>
        refine ⟨ih.2, fun hm2 ↦ ?_⟩
        have hm0 : (m : ℝ) * δ < R := by push_cast at hm2 ⊢; linarith
        have hm1 : ((m + 1 : ℕ) : ℝ) * δ < R := by push_cast at hm2 ⊢; linarith
        have h1 := hmid (u := (m : ℝ) * δ) (v := ((m + 1 + 1 : ℕ) : ℝ) * δ)
          (by linarith [mul_nonneg (Nat.cast_nonneg m) hδ.le]) hm0
          (by linarith [mul_nonneg (Nat.cast_nonneg (m + 1 + 1)) hδ.le]) hm2
        rw [show ((m : ℝ) * δ + ((m + 1 + 1 : ℕ) : ℝ) * δ) / 2 = ((m + 1 : ℕ) : ℝ) * δ by
          push_cast; ring, ih.1 hm0, ih.2 hm1] at h1
        set val := g (((m + 1 + 1 : ℕ) : ℝ) * δ); push_cast at h1 ⊢; linarith
    exact (hpair k).1 hk
  have hg_pos_eq {t : ℝ} (ht0 : 0 < t) (ht : t < R) : g t = c * t := by
    rcases lt_trichotomy (g t) (c * t) with hlt | heq | hgt
    · exfalso
      have hg_pos : 0 < g t := by rw [← hg0]; exact hmono (by linarith) ht0 ht
      obtain ⟨n, k, hs_pos, hs_R, h1, h2⟩ := exists_grid_mem_Ioo hR (div_pos hg_pos hc_pos).le
        ((div_lt_iff₀ hc_pos).mpr (by linarith)) ht.le
      have hmon := hmono (by linarith) h2 ht; rw [hg_grid n k hs_R] at hmon
      nlinarith [(div_lt_iff₀ hc_pos).mp h1]
    · exact heq
    · exfalso
      obtain ⟨n, k, _, hs_R, h1, h2⟩ := exists_grid_mem_Ioo hR ht0.le
        (lt_min ht ((lt_div_iff₀ hc_pos).mpr (by linarith))) (min_le_left R _)
      have hmon := hmono (by linarith) h1 hs_R; rw [hg_grid n k hs_R] at hmon
      nlinarith [(lt_div_iff₀ hc_pos).mp (h2.trans_le (min_le_right _ _))]
  refine ⟨c, hc_pos, fun {t} ht1 ht2 ↦ ?_⟩
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have := hg_neg (u := -t) (by linarith) (by linarith)
    rw [neg_neg, hg_pos_eq (neg_pos.mpr hneg) (by linarith)] at this; linarith
  · simp [hg0]
  · exact hg_pos_eq hpos ht2

private lemma jensen_open_interval_eq_id (f : Set.Ioo (0 : ℝ) Real.pi → Set.Ioo (0 : ℝ) Real.pi)
    (hsurj : Function.Surjective f) (hmono : StrictMono f)
    (hmid : ∀ x y : Set.Ioo (0 : ℝ) Real.pi, x.1 < y.1 →
      (f ⟨(x.1 + y.1) / 2, ⟨by linarith [x.2.1, y.2.1], by linarith [x.2.2, y.2.2]⟩⟩).1 =
        ((f x).1 + (f y).1) / 2)
    (hpi2 : (f ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩).1 = Real.pi / 2) :
    ∀ x : Set.Ioo (0 : ℝ) Real.pi, f x = x := by
  have hmid_all (x y : Set.Ioo (0 : ℝ) Real.pi) :
      (f ⟨(x.1 + y.1) / 2, ⟨by linarith [x.2.1, y.2.1], by linarith [x.2.2, y.2.2]⟩⟩).1 =
        ((f x).1 + (f y).1) / 2 := by
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · exact hmid x y hlt
    · obtain rfl : x = y := Subtype.ext heq
      rw [show (⟨(x.1 + x.1) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩ :
        Set.Ioo (0 : ℝ) Real.pi) = x from Subtype.ext (by ring)]; ring
    · rw [show (⟨(x.1 + y.1) / 2, ⟨by linarith [x.2.1, y.2.1], by linarith [x.2.2, y.2.2]⟩⟩ :
        Set.Ioo (0 : ℝ) Real.pi) =
        ⟨(y.1 + x.1) / 2, ⟨by linarith [x.2.1, y.2.1], by linarith [x.2.2, y.2.2]⟩⟩ from
        Subtype.ext (by ring), hmid y x hgt]; ring
  let g (t : ℝ) : ℝ :=
    if ht : Real.pi / 2 + t ∈ Set.Ioo (0 : ℝ) Real.pi then (f ⟨Real.pi / 2 + t, ht⟩).1 - Real.pi / 2
    else 0
  have hg_eval {t : ℝ} (h1 : -(Real.pi / 2) < t) (h2 : t < Real.pi / 2) :
      g t = (f ⟨Real.pi / 2 + t, ⟨by linarith, by linarith⟩⟩).1 - Real.pi / 2 := by
    have ht : Real.pi / 2 + t ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
    simp only [g, ht, ↓reduceDIte]
  have hpi2_pos : 0 < Real.pi / 2 := by positivity
  have hg0 : g 0 = 0 := by
    rw [hg_eval (by linarith) hpi2_pos, show (⟨Real.pi / 2 + 0, ⟨by linarith, by linarith⟩⟩ :
      Set.Ioo (0 : ℝ) Real.pi) = ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩ from
      Subtype.ext (by ring), hpi2, sub_self]
  obtain ⟨c, hc_pos, hgc⟩ := midpoint_zero_linear hpi2_pos hg0
    (fun {u v} hu huv hv ↦ by
      rw [hg_eval hu (huv.trans hv), hg_eval (hu.trans huv) hv]
      exact sub_lt_sub_right (Subtype.coe_lt_coe.mpr (hmono
        (show Real.pi / 2 + u < Real.pi / 2 + v by linarith))) _)
    (fun {u v} hu1 hu2 hv1 hv2 ↦ by
      rw [hg_eval (by linarith) (by linarith), hg_eval hu1 hu2, hg_eval hv1 hv2,
        show (⟨Real.pi / 2 + (u + v) / 2, ⟨by linarith, by linarith⟩⟩ : Set.Ioo (0 : ℝ) Real.pi) =
          ⟨((Real.pi / 2 + u) + (Real.pi / 2 + v)) / 2, ⟨by linarith, by linarith⟩⟩ from
          Subtype.ext (by ring),
        hmid_all ⟨Real.pi / 2 + u, ⟨by linarith, by linarith⟩⟩
          ⟨Real.pi / 2 + v, ⟨by linarith, by linarith⟩⟩]; ring)
  have heval (x : Set.Ioo (0 : ℝ) Real.pi) : (f x).1 = Real.pi / 2 + c * (x.1 - Real.pi / 2) := by
    have hge := (hg_eval (t := x.1 - Real.pi / 2) (by linarith [x.2.1])
      (by linarith [x.2.2])).symm.trans (hgc (by linarith [x.2.1]) (by linarith [x.2.2]))
    have hx_eq : (⟨Real.pi / 2 + (x.1 - Real.pi / 2), ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩ :
        Set.Ioo (0 : ℝ) Real.pi) = x := Subtype.ext (by ring)
    rw [hx_eq] at hge; linarith
  have hc_eq_one : c = 1 := by
    rcases lt_trichotomy c 1 with hlt | heq | hgt
    · obtain ⟨x, hx⟩ := hsurj ⟨Real.pi / 2 + (c + 1) / 2 * (Real.pi / 2),
        ⟨by nlinarith, by nlinarith⟩⟩
      have h1 := heval x; rw [hx] at h1; nlinarith [x.2.2]
    · exact heq
    · have ht_lt : Real.pi / (2 * c) < Real.pi / 2 :=
        div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)
      let x₀ : Set.Ioo (0 : ℝ) Real.pi := ⟨Real.pi / 2 + Real.pi / (2 * c),
        ⟨by positivity, by linarith⟩⟩
      have h1 := heval x₀; have h2 := (f x₀).2.2
      dsimp only [x₀] at h1; rw [add_sub_cancel_left] at h1
      have hct : c * (Real.pi / (2 * c)) = Real.pi / 2 := by field_simp [hc_pos.ne']
      linarith
  intro x; exact Subtype.ext (by rw [heval x, hc_eq_one]; ring)

private lemma mem_ray_or_btw_sdiff {L : Set (Set P)} {d : P → P → ℝ} (hM : IsMetricGeometry L d)
    {l : Set P} (hl : l ∈ L) {a b c : P} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (hc : c ∈ l \ {a}) : c ∈ metricRay L d a b \ {a} ∨ MetricBetween L d c a b := by
  by_cases hcb : c = b; · exact Or.inl (hcb.symm ▸ right_mem_metricRay_sdiff hab)
  rcases hM.metricBetween_trichotomy hab (Ne.symm hcb) (fun h ↦ hc.2 h.symm)
      ⟨l, hl, ha, hb, hc.1⟩ with ⟨h1, _, _⟩ | ⟨h2, _, _⟩ | ⟨h3, _, _⟩
  · exact Or.inl ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inr h1))), hc.2⟩
  · exact Or.inr (h2.symm hM.isDistanceFunction)
  · exact Or.inl ⟨mem_metricRay_iff.mpr (Or.inr (Or.inr (Or.inl h3))), hc.2⟩

/-- **Angle Rigidity from Shared Lines and Distance**: any two neutral geometries sharing $(L, d)$
assign identical angle measures to every non-collinear triple $(a, b, c)$. -/
theorem IsNeutralGeometry.ang_eq_of_not_areCollinear {L : Set (Set P)} {d : P → P → ℝ}
    {ang₁ ang₂ : P → P → P → ℝ} (hN₁ : IsNeutralGeometry L d ang₁)
    (hN₂ : IsNeutralGeometry L d ang₂) {a b c : P} (hnc : ¬ AreCollinear L a b c) :
    ang₁ b a c = ang₂ b a c := by
  have hG₁ := hN₁.1; have hG₂ := hN₂.1; have hP := hG₁.isPaschGeometry
  have hM := hP.isMetricGeometry; have hL := hM.isIncidenceGeometry
  have hd := hM.isDistanceFunction
  have hab := ne₁₂_of_not_areCollinear hL hnc; have hac := ne₁₃_of_not_areCollinear hL hnc
  have hl_ab := lineThrough_mem hL hab
  have hc_not_ab : c ∉ lineThrough L a b := fun hc_ab ↦
    hnc ((areCollinear_iff_mem_lineThrough hL hab c).mpr hc_ab)
  obtain ⟨H, H', hH, hcH⟩ := choose_halfPlane_of_notMem hP hl_ab hc_not_ab
  let S : Set P := {x : P | x ∈ H ∧ d a x = 1}
  have hnc_of_H {x : P} (hx : x ∈ H) : ¬ AreCollinear L a b x ∧ a ≠ x :=
    ⟨fun hcol ↦ hH.notMem_line_left hx ((areCollinear_iff_mem_lineThrough hL hab x).mp hcol),
      fun h ↦ hH.notMem_line_left hx (h ▸ mem_lineThrough_left L a b)⟩
  let unitPt (x : P) (hx : x ∈ H) : P :=
    (hM.existsUnique_mem_metricRay_dist_eq (hnc_of_H hx).2 zero_le_one).choose
  have hunitPt_spec {x : P} (hx : x ∈ H) :
      unitPt x hx ∈ metricRay L d a x \ {a} ∧ d a (unitPt x hx) = 1 ∧ unitPt x hx ∈ H := by
    have hmem := (hM.existsUnique_mem_metricRay_dist_eq (hnc_of_H hx).2 zero_le_one).choose_spec.1.1
    have hdist : d a (unitPt x hx) = 1 :=
      (hM.existsUnique_mem_metricRay_dist_eq (hnc_of_H hx).2 zero_le_one).choose_spec.1.2
    have hne : unitPt x hx ≠ a := fun h ↦ by rw [h, hd.self] at hdist; norm_num at hdist
    exact ⟨⟨hmem, hne⟩, hdist, mem_halfPlane_of_sameSide hH hd hx
      (hP.sameSide_of_mem_metricRay hl_ab (mem_lineThrough_left L a b)
        (hH.notMem_line_left hx) ⟨hmem, hne⟩)⟩
  let unitRep (x : P) (hx : x ∈ H) : S :=
    ⟨unitPt x hx, (hunitPt_spec hx).2.2, (hunitPt_spec hx).2.1⟩
  have hbij_ang {ang₀ : P → P → P → ℝ} (hG₀ : IsProtractorGeometry L d ang₀) :
      Function.Bijective (fun x : S ↦ (⟨ang₀ b a x.1,
        ⟨hG₀.ang_pos_of_not_areCollinear (hnc_of_H x.2.1).1,
         hG₀.ang_lt_pi_of_not_areCollinear (hnc_of_H x.2.1).1⟩⟩ :
          Set.Ioo (0 : ℝ) Real.pi)) := by
    obtain ⟨hex, huniq_ray⟩ :=
      (hasProtractorRayLaws_iff.mp (isProtractorGeometry_iff.mp hG₀).2.1).2.2.2 a b hab H H' hH
    refine ⟨fun x₁ x₂ heq ↦ Subtype.ext ?_, fun r ↦ ?_⟩
    · have hray_eq := huniq_ray x₁.1 x₁.2.1 x₂.1 x₂.2.1 (congrArg Subtype.val heq)
      exact (hM.existsUnique_mem_metricRay_dist_eq (hnc_of_H x₁.2.1).2 zero_le_one).unique
        ⟨right_mem_metricRay L d a x₁.1, x₁.2.2⟩
        ⟨hray_eq.symm ▸ right_mem_metricRay L d a x₂.1, x₂.2.2⟩
    · obtain ⟨x, hxH, hang_x⟩ := hex r.1 r.2
      exact ⟨unitRep x hxH, Subtype.ext <| (hG₀.ang_eq_of_mem_metricRay hab (hnc_of_H hxH).2
        (right_mem_metricRay_sdiff hab) (hunitPt_spec hxH).1).symm.trans hang_x⟩
  let φ₁ : S ≃ Set.Ioo (0 : ℝ) Real.pi := Equiv.ofBijective _ (hbij_ang hG₁)
  let φ₂ : S ≃ Set.Ioo (0 : ℝ) Real.pi := Equiv.ofBijective _ (hbij_ang hG₂)
  have hφ₁_val (x : S) : (φ₁ x).1 = ang₁ b a x.1 := rfl
  have hφ₂_val (x : S) : (φ₂ x).1 = ang₂ b a x.1 := rfl
  have hnot_mem_lt {x₁ x₂ : S} (hne : x₁ ≠ x₂) : x₁.1 ∉ lineThrough L a x₂.1 := fun hx₁_l ↦ by
    have hax₂ := (hnc_of_H x₂.2.1).2; have hax₁ := (hnc_of_H x₁.2.1).2
    rcases mem_ray_or_btw_sdiff hM (lineThrough_mem hL hax₂) (mem_lineThrough_left L a x₂.1)
        (mem_lineThrough_right L a x₂.1) hax₂ ⟨hx₁_l, hax₁.symm⟩ with hray | hbtw
    · exact hne (Subtype.ext <| (hM.existsUnique_mem_metricRay_dist_eq hax₂ zero_le_one).unique
        ⟨hray.1, x₁.2.2⟩ ⟨right_mem_metricRay L d a x₂.1, x₂.2.2⟩)
    · exact (hP.oppositeSide_iff_not_sameSide hl_ab (hH.notMem_line_left x₁.2.1)
        (hH.notMem_line_left x₂.2.1)).mp
        (hP.oppositeSide_of_metricBetween hl_ab (mem_lineThrough_left L a b)
          (hH.notMem_line_left x₁.2.1) hbtw)
        ((hH.sameSide_iff hd).mpr (Or.inl ⟨x₁.2.1, x₂.2.1⟩))
  have hord_iff (x₁ x₂ : S) : φ₁ x₁ < φ₁ x₂ ↔ φ₂ x₁ < φ₂ x₂ := by
    by_cases hne : x₁ = x₂; · subst hne; simp
    have hss := (hH.sameSide_iff hd).mpr (Or.inl ⟨x₁.2.1, x₂.2.1⟩)
    exact (hG₁.mem_angleInterior_iff_ang_lt (hnc_of_H x₂.2.1).1 hss (hnot_mem_lt hne)).symm.trans
      (hG₂.mem_angleInterior_iff_ang_lt (hnc_of_H x₂.2.1).1 hss (hnot_mem_lt hne))
  let ψ : Set.Ioo (0 : ℝ) Real.pi → Set.Ioo (0 : ℝ) Real.pi := φ₁.symm.trans φ₂
  have hψ_mono : StrictMono ψ := fun u v huv ↦ by
    change φ₂ (φ₁.symm u) < φ₂ (φ₁.symm v)
    rw [← hord_iff, φ₁.apply_symm_apply, φ₁.apply_symm_apply]; exact huv
  have hmid_S {x₁ x₂ : S} (hlt : (φ₁ x₁).1 < (φ₁ x₂).1) :
      ∃ x_m : S, ∀ {ang₀ : P → P → P → ℝ}, IsNeutralGeometry L d ang₀ →
        ang₀ b a x_m.1 = (ang₀ b a x₁.1 + ang₀ b a x₂.1) / 2 := by
    have hne : x₁ ≠ x₂ := fun h ↦ by subst h; exact lt_irrefl _ hlt
    have hx₁₂ : x₁.1 ≠ x₂.1 := fun h ↦ hne (Subtype.ext h)
    have hss := (hH.sameSide_iff hd).mpr (Or.inl ⟨x₁.2.1, x₂.2.1⟩)
    have hx₁_int :=
      (hG₁.mem_angleInterior_iff_ang_lt (hnc_of_H x₂.2.1).1 hss (hnot_mem_lt hne)).mpr hlt
    set m := hM.midpoint x₁.1 x₂.1; have hbtw_m := hM.metricBetween_midpoint hx₁₂
    have hmH := (isHalfPlanePairFor_iff.mp hH).2.2.1 x₁.1 x₁.2.1 x₂.1 x₂.2.1 hx₁₂
      (Or.inr (Or.inr hbtw_m))
    have hnc_ax₁x₂ : ¬ AreCollinear L a x₁.1 x₂.1 := fun hcol ↦
      hnot_mem_lt hne ((areCollinear_iff_mem_lineThrough hL (hnc_of_H x₂.2.1).2 x₁.1).mp
        hcol.perm₂₃)
    have hm_int_x₁x₂ := hP.mem_angleInterior_of_metricBetween hnc_ax₁x₂ hbtw_m
    have hss_mx₁_ax₂ := hP.sameSide_of_metricBetween_mem_line
      (lineThrough_mem hL (hnc_of_H x₂.2.1).2) (mem_lineThrough_right L a x₂.1)
      (hnot_mem_lt hne) (hbtw_m.symm hd)
    have hm_int_bx₂ := mem_angleInterior_iff.mpr ⟨(hH.sameSide_iff hd).mpr (Or.inl ⟨hmH, x₂.2.1⟩),
      hP.sameSide_trans (lineThrough_mem hL (hnc_of_H x₂.2.1).2) hss_mx₁_ax₂
        (mem_angleInterior_iff.mp hx₁_int).2⟩
    refine ⟨unitRep m hmH, fun {ang₀} hN₀ ↦ ?_⟩
    have hG₀ := hN₀.1
    have hadd_opt := (hasProtractorAdditionLaws_iff.mp (isProtractorGeometry_iff.mp hG₀).2.2).1
    have heq1 := hadd_opt a b x₂.1 x₁.1 (hnc_of_H x₂.2.1).1 hx₁_int
    have heq2 := hadd_opt a x₁.1 x₂.1 m hnc_ax₁x₂ hm_int_x₁x₂
    have heq3 := hadd_opt a b x₂.1 m (hnc_of_H x₂.2.1).1 hm_int_bx₂
    have hd_mx₁_mx₂ : d x₁.1 m = d x₂.1 m := by
      rw [hM.dist_midpoint_left x₁.1 x₂.1, hd.comm x₂.1 m, hM.dist_midpoint_right x₁.1 x₂.1]
    have hcong_m := hN₀.areCongruentTriangles_of_sss
      (hG₀.not_areCollinear_of_metricBetween_left hnc_ax₁x₂ hbtw_m)
      (hG₀.not_areCollinear_of_metricBetween_left (fun h ↦ hnc_ax₁x₂ h.perm₂₃) (hbtw_m.symm hd))
      (x₁.2.2.trans x₂.2.2.symm) hd_mx₁_mx₂ rfl
    have hang_half := ((areCongruentTriangles_iff.mp hcong_m).2.2.2.2.2.1).trans
      (hG₀.ang_comm x₂.1 a m)
    have hray_m := hG₀.ang_eq_of_mem_metricRay hab (hnc_of_H hmH).2
      (right_mem_metricRay_sdiff hab) (hunitPt_spec hmH).1
    dsimp only [unitRep]; linarith
  have hψ_mid (u v : Set.Ioo (0 : ℝ) Real.pi) (huv : u.1 < v.1) :
      (ψ ⟨(u.1 + v.1) / 2, ⟨by linarith [u.2.1, v.2.1], by linarith [u.2.2, v.2.2]⟩⟩).1 =
        ((ψ u).1 + (ψ v).1) / 2 := by
    obtain ⟨x_m, hx_m⟩ := hmid_S (x₁ := φ₁.symm u) (x₂ := φ₁.symm v)
      (by rw [φ₁.apply_symm_apply, φ₁.apply_symm_apply]; exact huv)
    have hsymm_xm : φ₁.symm ⟨(u.1 + v.1) / 2,
        ⟨by linarith [u.2.1, v.2.1], by linarith [u.2.2, v.2.2]⟩⟩ = x_m :=
      φ₁.symm_apply_eq.mpr (Subtype.ext <| by
        rw [hφ₁_val, hx_m hN₁, ← hφ₁_val, ← hφ₁_val, φ₁.apply_symm_apply, φ₁.apply_symm_apply]).symm
    change (φ₂ (φ₁.symm ⟨(u.1 + v.1) / 2, _⟩)).1 = ((φ₂ (φ₁.symm u)).1 + (φ₂ (φ₁.symm v)).1) / 2
    rw [hsymm_xm, hφ₂_val, hx_m hN₂, hφ₂_val, hφ₂_val]
  have hψ_pi2 :
      (ψ ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩).1 = Real.pi / 2 := by
    set x₀ := φ₁.symm ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
    have hang₁_x₀ : ang₁ b a x₀.1 = Real.pi / 2 := congrArg Subtype.val
      (φ₁.apply_symm_apply ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩)
    obtain ⟨b', hbab', hdb'⟩ := exists_metricBetween_dist_eq hM hab.symm (hd.pos_of_ne hab)
    have hnc_abx₀ := (hnc_of_H x₀.2.1).1
    have hnc_ab'x₀ : ¬ AreCollinear L a b' x₀.1 := fun hcol ↦
      hH.notMem_line_left x₀.2.1 ((lineThrough_eq_of_metricBetween_mid hL hbab').2 ▸
        (areCollinear_iff_mem_lineThrough hL (metricBetween_iff.mp hbab').2.1 x₀.1).mp hcol)
    have hsupp₁ := hG₁.ang_add_ang_eq_pi_of_metricBetween hbab' hnc_abx₀
    have hang₁_b' : ang₁ b' a x₀.1 = Real.pi / 2 := by rw [hG₁.ang_comm b' a x₀.1]; linarith
    have hcong₁ := hN₁.areCongruentTriangles_of_sas hnc_abx₀ hnc_ab'x₀ hdb'.symm
      (hang₁_x₀.trans hang₁_b'.symm) rfl
    have hcong₂ := hN₂.areCongruentTriangles_of_sss hnc_abx₀ hnc_ab'x₀ hdb'.symm
      (areCongruentTriangles_iff.mp hcong₁).2.2.2.1 rfl
    have hsupp₂ := hG₂.ang_add_ang_eq_pi_of_metricBetween hbab' hnc_abx₀
    rw [hG₂.ang_comm x₀.1 a b'] at hsupp₂; change (φ₂ x₀).1 = Real.pi / 2
    rw [hφ₂_val]; linarith [(areCongruentTriangles_iff.mp hcong₂).2.2.2.2.2.1]
  have h_uc := congrArg Subtype.val
    (jensen_open_interval_eq_id ψ (φ₁.symm.trans φ₂).surjective hψ_mono hψ_mid hψ_pi2
      (φ₁ (unitRep c hcH)))
  change (φ₂ (φ₁.symm (φ₁ (unitRep c hcH)))).1 = (φ₁ (unitRep c hcH)).1 at h_uc
  rw [φ₁.symm_apply_apply, hφ₂_val, hφ₁_val] at h_uc
  rw [hG₁.ang_eq_of_mem_metricRay hab hac (right_mem_metricRay_sdiff hab) (hunitPt_spec hcH).1,
    hG₂.ang_eq_of_mem_metricRay hab hac (right_mem_metricRay_sdiff hab) (hunitPt_spec hcH).1]
  exact h_uc.symm

/-- **Global Angle Rigidity under Euclidean Boundary Values**: any two neutral geometries sharing
$(L, d)$ and both satisfying `HasEuclideanAngleBoundary` have identical angle functions on $P^3$.
-/
theorem IsNeutralGeometry.ang_eq_of_hasEuclideanAngleBoundary {L : Set (Set P)}
    {d : P → P → ℝ} {ang₁ ang₂ : P → P → P → ℝ} (hN₁ : IsNeutralGeometry L d ang₁)
    (hN₂ : IsNeutralGeometry L d ang₂) (hB₁ : HasEuclideanAngleBoundary L d ang₁)
    (hB₂ : HasEuclideanAngleBoundary L d ang₂) : ang₁ = ang₂ := by
  have hM := hN₁.1.isPaschGeometry.isMetricGeometry; ext b a c
  by_cases hnc : ¬ AreCollinear L a b c
  · exact IsNeutralGeometry.ang_eq_of_not_areCollinear hN₁ hN₂ hnc
  push Not at hnc
  obtain rfl | hab := eq_or_ne a b; · exact (hB₁.2.2.1 a c).trans (hB₂.2.2.1 a c).symm
  obtain rfl | hac := eq_or_ne a c; · exact (hB₁.2.2.2 a b).trans (hB₂.2.2.2 a b).symm
  obtain ⟨l, hl, ha, hb, hc⟩ := areCollinear_iff.mp hnc
  rcases mem_ray_or_btw_sdiff hM hl ha hb hab ⟨hc, hac.symm⟩ with hray | hbtw
  · exact (hB₁.1 a b c hab hray).trans (hB₂.1 a b c hab hray).symm
  · exact (hB₁.2.1 a b c (hbtw.symm hM.isDistanceFunction)).trans
      (hB₂.2.1 a b c (hbtw.symm hM.isDistanceFunction)).symm

end AbstractRigidity

section CategoricityAndConverse
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
  {o : P} {lx ly : Set P} {fx : lx → ℝ} {fy : ly → ℝ}

/-- **Collinear Categoricity in Euclidean Neutral Geometry**: $B^* \mathcal{L}_{\mathrm{Euc}} = L$.
-/
theorem IsEuclideanNeutralGeometry.comapLines_rectCoordEquiv
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) :
    comapLines (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes) euclideanPlaneLines = L := by
  have hN_pull : IsNeutralGeometry
      (comapLines (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes) euclideanPlaneLines) d
      (comapAngle (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes) euclideanPlaneAngle) := by
    convert (isNeutralGeometry_comapLines
      (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes) euclideanPlaneLines
      euclideanPlaneDist euclideanPlaneAngle).mpr isNeutralGeometry_euclideanPlane using 1
    exact (IsEuclideanNeutralGeometry.comapDist_rectCoordEquiv hE hAxes).symm
  exact IsNeutralGeometry.lines_eq_of_dist_eq hN_pull hE.isNeutralGeometry

private lemma isNeutralGeometry_comap_rectCoordEquiv (hE : IsEuclideanNeutralGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) :
    IsNeutralGeometry L d
      (comapAngle (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes) euclideanPlaneAngle) := by
  convert (isNeutralGeometry_comapLines
    (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes) euclideanPlaneLines
    euclideanPlaneDist euclideanPlaneAngle).mpr isNeutralGeometry_euclideanPlane using 1
  · exact (IsEuclideanNeutralGeometry.comapLines_rectCoordEquiv hE hAxes).symm
  · exact (IsEuclideanNeutralGeometry.comapDist_rectCoordEquiv hE hAxes).symm

/-- **Angular Categoricity on Non-Collinear Triples in Euclidean Neutral Geometry**. -/
theorem IsEuclideanNeutralGeometry.comapAngle_rectCoordEquiv_of_not_areCollinear
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy)
    {a b c : P} (hnc : ¬ AreCollinear L a b c) :
    comapAngle (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes) euclideanPlaneAngle b a c =
      ang b a c :=
  IsNeutralGeometry.ang_eq_of_not_areCollinear (isNeutralGeometry_comap_rectCoordEquiv hE hAxes)
    hE.isNeutralGeometry hnc

/-- **Global Angular Categoricity Criterion**: $B^* \angle_{\mathrm{Euc}} = \mathrm{ang}$ on $P^3$
if and only if `HasEuclideanAngleBoundary L d ang` holds. -/
theorem IsEuclideanNeutralGeometry.comapAngle_rectCoordEquiv_eq_iff
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) :
    comapAngle (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes) euclideanPlaneAngle = ang ↔
      HasEuclideanAngleBoundary L d ang := by
  have hB_pull : HasEuclideanAngleBoundary L d
      (comapAngle (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes) euclideanPlaneAngle) := by
    convert (hasEuclideanAngleBoundary_comap
      (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes) euclideanPlaneLines
      euclideanPlaneDist euclideanPlaneAngle).mpr
      hasEuclideanAngleBoundary_euclideanPlane using 1
    · exact (IsEuclideanNeutralGeometry.comapLines_rectCoordEquiv hE hAxes).symm
    · exact (IsEuclideanNeutralGeometry.comapDist_rectCoordEquiv hE hAxes).symm
  exact ⟨fun heq ↦ heq ▸ hB_pull, fun hB_ang ↦
    IsNeutralGeometry.ang_eq_of_hasEuclideanAngleBoundary
      (isNeutralGeometry_comap_rectCoordEquiv hE hAxes) hE.isNeutralGeometry hB_pull hB_ang⟩

/-- Under `HasEuclideanAngleBoundary`, $B^* \angle_{\mathrm{Euc}} = \mathrm{ang}$ on all of $P^3$.
-/
theorem IsEuclideanNeutralGeometry.comapAngle_rectCoordEquiv_eq
    (hE : IsEuclideanNeutralGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy)
    (hBdry : HasEuclideanAngleBoundary L d ang) :
    comapAngle (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes) euclideanPlaneAngle = ang :=
  (IsEuclideanNeutralGeometry.comapAngle_rectCoordEquiv_eq_iff hE hAxes).mpr hBdry

/-- **Collinear Categoricity in Birkhoff Geometry**: $B^* \mathcal{L}_{\mathrm{Euc}} = L$. -/
theorem IsBirkhoffGeometry.comapLines_rectCoordEquiv (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) :
    comapLines (IsBirkhoffGeometry.rectCoordEquiv hB hAxes) euclideanPlaneLines = L :=
  IsEuclideanNeutralGeometry.comapLines_rectCoordEquiv hB.isEuclideanNeutralGeometry hAxes

/-- **Angular Categoricity on Non-Collinear Triples in Birkhoff Geometry**. -/
theorem IsBirkhoffGeometry.comapAngle_rectCoordEquiv_of_not_areCollinear
    (hB : IsBirkhoffGeometry L d ang) (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy)
    {a b c : P} (hnc : ¬ AreCollinear L a b c) :
    comapAngle (IsBirkhoffGeometry.rectCoordEquiv hB hAxes) euclideanPlaneAngle b a c = ang b a c :=
  IsEuclideanNeutralGeometry.comapAngle_rectCoordEquiv_of_not_areCollinear
    hB.isEuclideanNeutralGeometry hAxes hnc

/-- Specialization of `comapAngle_rectCoordEquiv_eq_iff` to Birkhoff geometries. -/
theorem IsBirkhoffGeometry.comapAngle_rectCoordEquiv_eq_iff (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy) :
    comapAngle (IsBirkhoffGeometry.rectCoordEquiv hB hAxes) euclideanPlaneAngle = ang ↔
      HasEuclideanAngleBoundary L d ang :=
  IsEuclideanNeutralGeometry.comapAngle_rectCoordEquiv_eq_iff hB.isEuclideanNeutralGeometry hAxes

/-- Specialization of `comapAngle_rectCoordEquiv_eq` to Birkhoff geometries. -/
theorem IsBirkhoffGeometry.comapAngle_rectCoordEquiv_eq (hB : IsBirkhoffGeometry L d ang)
    (hAxes : IsOrthogonalAxes L d ang o lx ly fx fy)
    (hBdry : HasEuclideanAngleBoundary L d ang) :
    comapAngle (IsBirkhoffGeometry.rectCoordEquiv hB hAxes) euclideanPlaneAngle = ang :=
  IsEuclideanNeutralGeometry.comapAngle_rectCoordEquiv_eq hB.isEuclideanNeutralGeometry hAxes hBdry

/-- **Converse Similarity Theorem**: every Euclidean neutral geometry satisfies Birkhoff's
Side-Angle-Side similarity postulate. -/
theorem IsEuclideanNeutralGeometry.satisfiesSASSimilarity
    (hE : IsEuclideanNeutralGeometry L d ang) : SatisfiesSASSimilarity L d ang := by
  have hN := hE.isNeutralGeometry
  obtain ⟨o₀, _, _, _, _, _, _⟩ := hN.1.1.1.isIncidenceGeometry.exists_noncollinear
  obtain ⟨lx₀, ly₀, fx₀, fy₀, hAxes₀⟩ := IsNeutralGeometry.exists_isOrthogonalAxes hN o₀
  have hSim_pull : SatisfiesSASSimilarity L d
      (comapAngle (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes₀) euclideanPlaneAngle) := by
    convert (satisfiesSASSimilarity_comap
      (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes₀) euclideanPlaneLines
      euclideanPlaneDist euclideanPlaneAngle).mpr
      satisfiesSASSimilarity_euclideanPlane using 1
    · exact (IsEuclideanNeutralGeometry.comapLines_rectCoordEquiv hE hAxes₀).symm
    · exact (IsEuclideanNeutralGeometry.comapDist_rectCoordEquiv hE hAxes₀).symm
  rw [satisfiesSASSimilarity_iff] at hSim_pull ⊢
  intro a b c a' b' c' hnc hnc' k hk hdab hang hdac
  have ha := IsEuclideanNeutralGeometry.comapAngle_rectCoordEquiv_of_not_areCollinear
    hE hAxes₀ hnc
  have ha' := IsEuclideanNeutralGeometry.comapAngle_rectCoordEquiv_of_not_areCollinear
    hE hAxes₀ hnc'
  have hb := IsEuclideanNeutralGeometry.comapAngle_rectCoordEquiv_of_not_areCollinear
    hE hAxes₀ (fun h ↦ hnc h.perm₁₂)
  have hb' := IsEuclideanNeutralGeometry.comapAngle_rectCoordEquiv_of_not_areCollinear
    hE hAxes₀ (fun h ↦ hnc' h.perm₁₂)
  have hc := IsEuclideanNeutralGeometry.comapAngle_rectCoordEquiv_of_not_areCollinear
    hE hAxes₀ (fun h ↦ hnc h.rot)
  have hc' := IsEuclideanNeutralGeometry.comapAngle_rectCoordEquiv_of_not_areCollinear
    hE hAxes₀ (fun h ↦ hnc' h.rot)
  obtain ⟨hd_bc, hang_b, hang_c⟩ :=
    hSim_pull a b c a' b' c' hnc hnc' k hk hdab (ha.trans (hang.trans ha'.symm)) hdac
  exact ⟨hd_bc, hb.symm.trans (hang_b.trans hb'), hc.symm.trans (hang_c.trans hc')⟩

/-- **Converse Birkhoff Theorem**: every Euclidean neutral geometry is a Birkhoff plane geometry. -/
theorem IsEuclideanNeutralGeometry.isBirkhoffGeometry (hE : IsEuclideanNeutralGeometry L d ang) :
    IsBirkhoffGeometry L d ang :=
  isBirkhoffGeometry_iff.mpr
    ⟨hE.isNeutralGeometry.1, IsEuclideanNeutralGeometry.satisfiesSASSimilarity hE⟩

/-- **Equivalence of Birkhoff Geometry and Euclidean Neutral Geometry**. -/
theorem isBirkhoffGeometry_iff_isEuclideanNeutralGeometry :
    IsBirkhoffGeometry L d ang ↔ IsEuclideanNeutralGeometry L d ang :=
  ⟨IsBirkhoffGeometry.isEuclideanNeutralGeometry, IsEuclideanNeutralGeometry.isBirkhoffGeometry⟩

end CategoricityAndConverse

section OrthogonalFrameTransition
open scoped InnerProductSpace

/-- Canonical coordinate equivalence between $\mathbb{R} \times \mathbb{R}$ and
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def prodEquivEuclideanSpaceFinTwo : (ℝ × ℝ) ≃ EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p.1, p.2]
  invFun x := (x 0, x 1)
  left_inv p := by ext <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

lemma prodEquivEuclideanSpaceFinTwo_def : prodEquivEuclideanSpaceFinTwo =
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2], invFun := fun x ↦ (x 0, x 1),
      left_inv := prodEquivEuclideanSpaceFinTwo.left_inv,
      right_inv := prodEquivEuclideanSpaceFinTwo.right_inv } := rfl

@[simp, grind =] lemma prodEquivEuclideanSpaceFinTwo_apply (p : ℝ × ℝ) :
    prodEquivEuclideanSpaceFinTwo p = WithLp.toLp 2 ![p.1, p.2] := rfl

@[simp, grind =] lemma prodEquivEuclideanSpaceFinTwo_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    prodEquivEuclideanSpaceFinTwo.symm x = (x 0, x 1) := rfl

/-- Conjugating an origin-fixing `euclideanPlaneDist`-isometry of $\mathbb{R}^2$ by
`prodEquivEuclideanSpaceFinTwo` preserves addition, scalar multiplication, and Euclidean norm. -/
theorem prodEquivEuclideanSpaceFinTwo_conj_isometry {T : (ℝ × ℝ) ≃ (ℝ × ℝ)} (h0 : T (0, 0) = (0, 0))
    (hdist : ∀ u v : ℝ × ℝ, euclideanPlaneDist (T u) (T v) = euclideanPlaneDist u v) :
    let F := prodEquivEuclideanSpaceFinTwo.symm.trans (T.trans prodEquivEuclideanSpaceFinTwo)
    (∀ x y, F (x + y) = F x + F y) ∧ (∀ (c : ℝ) x, F (c • x) = c • F x) ∧ ∀ x, ‖F x‖ = ‖x‖ := by
  intro F
  have hnsq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [pow_two]
  have hF0 : F 0 = 0 := by
    change prodEquivEuclideanSpaceFinTwo (T (0, 0)) = 0; rw [h0]; ext i; fin_cases i <;> simp
  have hF_sub (x y : EuclideanSpace ℝ (Fin 2)) : ‖F x - F y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [hnsq, hnsq]; have hd := congrArg (· ^ 2) (hdist (x 0, x 1) (y 0, y 1))
    dsimp only at hd; rw [sq_euclideanPlaneDist, sq_euclideanPlaneDist] at hd
    change ((T (x 0, x 1)).1 - (T (y 0, y 1)).1) ^ 2 +
      ((T (x 0, x 1)).2 - (T (y 0, y 1)).2) ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2; linarith
  have hF_norm (x : EuclideanSpace ℝ (Fin 2)) : ‖F x‖ = ‖x‖ := by
    have hsq := hF_sub x 0; rw [hF0, sub_zero, sub_zero] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hF_inner (x y : EuclideanSpace ℝ (Fin 2)) : ⟪F x, F y⟫_ℝ = ⟪x, y⟫_ℝ := by
    linarith [norm_sub_sq_real (F x) (F y), norm_sub_sq_real x y, hF_sub x y,
      congrArg (· ^ 2) (hF_norm x), congrArg (· ^ 2) (hF_norm y)]
  refine ⟨fun x y ↦ ?_, fun c x ↦ ?_, hF_norm⟩
  · have hsq : ‖F (x + y) - (F x + F y)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_add_sq_real, hF_norm (x + y), norm_add_sq_real x y, hF_norm x,
        hF_norm y, inner_add_right, hF_inner (x + y) x, hF_inner (x + y) y, inner_add_left,
        inner_add_left, hF_inner x y, real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq y,
        real_inner_comm y x]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · have hsq : ‖F (c • x) - c • F x‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hF_norm (c • x), norm_smul, norm_smul, hF_norm x, Real.norm_eq_abs,
        mul_pow, sq_abs, inner_smul_right, hF_inner (c • x) x, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Any origin-fixing `euclideanPlaneDist`-isometry of $\mathbb{R} \times \mathbb{R}$ transports to
a `LinearIsometryEquiv` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def linearIsometryEquivOfOriginIsometry (T : (ℝ × ℝ) ≃ (ℝ × ℝ))
    (h0 : T (0, 0) = (0, 0))
    (hdist : ∀ u v : ℝ × ℝ, euclideanPlaneDist (T u) (T v) = euclideanPlaneDist u v) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { prodEquivEuclideanSpaceFinTwo.symm.trans (T.trans prodEquivEuclideanSpaceFinTwo) with
    map_add' := (prodEquivEuclideanSpaceFinTwo_conj_isometry h0 hdist).1
    map_smul' := (prodEquivEuclideanSpaceFinTwo_conj_isometry h0 hdist).2.1
    norm_map' := (prodEquivEuclideanSpaceFinTwo_conj_isometry h0 hdist).2.2 }

@[simp, grind =] lemma linearIsometryEquivOfOriginIsometry_apply (T : (ℝ × ℝ) ≃ (ℝ × ℝ))
    (h0 : T (0, 0) = (0, 0))
    (hdist : ∀ u v : ℝ × ℝ, euclideanPlaneDist (T u) (T v) = euclideanPlaneDist u v)
    (v : EuclideanSpace ℝ (Fin 2)) :
    linearIsometryEquivOfOriginIsometry T h0 hdist v =
      prodEquivEuclideanSpaceFinTwo (T (v 0, v 1)) := rfl

section FrameTransitions
variable {P : Type*} {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ}
  {o : P} {lx₁ ly₁ lx₂ ly₂ : Set P} {fx₁ : lx₁ → ℝ} {fy₁ : ly₁ → ℝ}
  {fx₂ : lx₂ → ℝ} {fy₂ : ly₂ → ℝ}

/-- Coordinate transition bijection $B_2 \circ B_1^{-1} : \mathbb{R}^2 \simeq \mathbb{R}^2$ between
two orthogonal coordinate axis systems sharing origin $o$ in a Euclidean neutral geometry. -/
@[expose] noncomputable def IsEuclideanNeutralGeometry.axisTransitionEquiv
    (hE : IsEuclideanNeutralGeometry L d ang)
    (hAxes₁ : IsOrthogonalAxes L d ang o lx₁ ly₁ fx₁ fy₁)
    (hAxes₂ : IsOrthogonalAxes L d ang o lx₂ ly₂ fx₂ fy₂) : (ℝ × ℝ) ≃ (ℝ × ℝ) :=
  (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes₁).symm.trans
    (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes₂)

lemma IsEuclideanNeutralGeometry.axisTransitionEquiv_def (hE : IsEuclideanNeutralGeometry L d ang)
    (hAxes₁ : IsOrthogonalAxes L d ang o lx₁ ly₁ fx₁ fy₁)
    (hAxes₂ : IsOrthogonalAxes L d ang o lx₂ ly₂ fx₂ fy₂) :
    IsEuclideanNeutralGeometry.axisTransitionEquiv hE hAxes₁ hAxes₂ =
      (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes₁).symm.trans
        (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes₂) := rfl

lemma IsEuclideanNeutralGeometry.axisTransitionEquiv_apply (hE : IsEuclideanNeutralGeometry L d ang)
    (hAxes₁ : IsOrthogonalAxes L d ang o lx₁ ly₁ fx₁ fy₁)
    (hAxes₂ : IsOrthogonalAxes L d ang o lx₂ ly₂ fx₂ fy₂) (u : ℝ × ℝ) :
    IsEuclideanNeutralGeometry.axisTransitionEquiv hE hAxes₁ hAxes₂ u =
      IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes₂
        ((IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes₁).symm u) := rfl

@[simp, grind =] lemma IsEuclideanNeutralGeometry.axisTransitionEquiv_symm
    (hE : IsEuclideanNeutralGeometry L d ang)
    (hAxes₁ : IsOrthogonalAxes L d ang o lx₁ ly₁ fx₁ fy₁)
    (hAxes₂ : IsOrthogonalAxes L d ang o lx₂ ly₂ fx₂ fy₂) :
    (IsEuclideanNeutralGeometry.axisTransitionEquiv hE hAxes₁ hAxes₂).symm =
      IsEuclideanNeutralGeometry.axisTransitionEquiv hE hAxes₂ hAxes₁ := rfl

@[simp, grind =] lemma IsEuclideanNeutralGeometry.axisTransitionEquiv_zero
    (hE : IsEuclideanNeutralGeometry L d ang)
    (hAxes₁ : IsOrthogonalAxes L d ang o lx₁ ly₁ fx₁ fy₁)
    (hAxes₂ : IsOrthogonalAxes L d ang o lx₂ ly₂ fx₂ fy₂) :
    IsEuclideanNeutralGeometry.axisTransitionEquiv hE hAxes₁ hAxes₂ (0, 0) = (0, 0) := by
  rw [IsEuclideanNeutralGeometry.axisTransitionEquiv_apply,
    IsEuclideanNeutralGeometry.rectCoordEquiv_symm_zero,
    IsEuclideanNeutralGeometry.rectCoordEquiv_origin]

/-- Any transition map between two orthogonal axis systems sharing origin $o$ preserves
`euclideanPlaneDist`. -/
theorem IsEuclideanNeutralGeometry.euclideanPlaneDist_axisTransitionEquiv
    (hE : IsEuclideanNeutralGeometry L d ang)
    (hAxes₁ : IsOrthogonalAxes L d ang o lx₁ ly₁ fx₁ fy₁)
    (hAxes₂ : IsOrthogonalAxes L d ang o lx₂ ly₂ fx₂ fy₂) (u v : ℝ × ℝ) :
    euclideanPlaneDist (IsEuclideanNeutralGeometry.axisTransitionEquiv hE hAxes₁ hAxes₂ u)
      (IsEuclideanNeutralGeometry.axisTransitionEquiv hE hAxes₁ hAxes₂ v) =
      euclideanPlaneDist u v := by
  rw [IsEuclideanNeutralGeometry.axisTransitionEquiv_apply,
    IsEuclideanNeutralGeometry.axisTransitionEquiv_apply,
    ← IsEuclideanNeutralGeometry.dist_eq_euclideanPlaneDist_rectCoordEquiv hE hAxes₂,
    IsEuclideanNeutralGeometry.dist_eq_euclideanPlaneDist_rectCoordEquiv hE hAxes₁,
    (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes₁).apply_symm_apply,
    (IsEuclideanNeutralGeometry.rectCoordEquiv hE hAxes₁).apply_symm_apply]

/-- **Orthogonal Frame-Change Linear Isometry**: transporting the coordinate transition map between
any two orthogonal coordinate axis systems sharing origin $o$ yields a `LinearIsometryEquiv` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def IsEuclideanNeutralGeometry.axisTransitionLinearIsometryEquiv
    (hE : IsEuclideanNeutralGeometry L d ang)
    (hAxes₁ : IsOrthogonalAxes L d ang o lx₁ ly₁ fx₁ fy₁)
    (hAxes₂ : IsOrthogonalAxes L d ang o lx₂ ly₂ fx₂ fy₂) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  linearIsometryEquivOfOriginIsometry
    (IsEuclideanNeutralGeometry.axisTransitionEquiv hE hAxes₁ hAxes₂)
    (IsEuclideanNeutralGeometry.axisTransitionEquiv_zero hE hAxes₁ hAxes₂)
    (IsEuclideanNeutralGeometry.euclideanPlaneDist_axisTransitionEquiv hE hAxes₁ hAxes₂)

@[simp, grind =] lemma IsEuclideanNeutralGeometry.axisTransitionLinearIsometryEquiv_apply
    (hE : IsEuclideanNeutralGeometry L d ang)
    (hAxes₁ : IsOrthogonalAxes L d ang o lx₁ ly₁ fx₁ fy₁)
    (hAxes₂ : IsOrthogonalAxes L d ang o lx₂ ly₂ fx₂ fy₂) (v : EuclideanSpace ℝ (Fin 2)) :
    IsEuclideanNeutralGeometry.axisTransitionLinearIsometryEquiv hE hAxes₁ hAxes₂ v =
      prodEquivEuclideanSpaceFinTwo
        (IsEuclideanNeutralGeometry.axisTransitionEquiv hE hAxes₁ hAxes₂ (v 0, v 1)) := rfl

/-- Commuting-square identity linking `axisTransitionLinearIsometryEquiv` and
`axisTransitionEquiv`. -/
@[grind =] lemma IsEuclideanNeutralGeometry.symm_axisTransitionLinearIsometryEquiv_prodEquiv
    (hE : IsEuclideanNeutralGeometry L d ang)
    (hAxes₁ : IsOrthogonalAxes L d ang o lx₁ ly₁ fx₁ fy₁)
    (hAxes₂ : IsOrthogonalAxes L d ang o lx₂ ly₂ fx₂ fy₂) (u : ℝ × ℝ) :
    prodEquivEuclideanSpaceFinTwo.symm
      (IsEuclideanNeutralGeometry.axisTransitionLinearIsometryEquiv hE hAxes₁ hAxes₂
        (prodEquivEuclideanSpaceFinTwo u)) =
      IsEuclideanNeutralGeometry.axisTransitionEquiv hE hAxes₁ hAxes₂ u := by simp

/-- Specialization of `axisTransitionEquiv` to Birkhoff geometries. -/
@[expose] noncomputable def IsBirkhoffGeometry.axisTransitionEquiv (hB : IsBirkhoffGeometry L d ang)
    (hAxes₁ : IsOrthogonalAxes L d ang o lx₁ ly₁ fx₁ fy₁)
    (hAxes₂ : IsOrthogonalAxes L d ang o lx₂ ly₂ fx₂ fy₂) : (ℝ × ℝ) ≃ (ℝ × ℝ) :=
  IsEuclideanNeutralGeometry.axisTransitionEquiv hB.isEuclideanNeutralGeometry hAxes₁ hAxes₂

/-- Specialization of `axisTransitionLinearIsometryEquiv` to Birkhoff geometries. -/
@[expose] noncomputable def IsBirkhoffGeometry.axisTransitionLinearIsometryEquiv
    (hB : IsBirkhoffGeometry L d ang)
    (hAxes₁ : IsOrthogonalAxes L d ang o lx₁ ly₁ fx₁ fy₁)
    (hAxes₂ : IsOrthogonalAxes L d ang o lx₂ ly₂ fx₂ fy₂) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  IsEuclideanNeutralGeometry.axisTransitionLinearIsometryEquiv
    hB.isEuclideanNeutralGeometry hAxes₁ hAxes₂
end FrameTransitions

end OrthogonalFrameTransition

end PaperLib.BirkhoffGeometry
