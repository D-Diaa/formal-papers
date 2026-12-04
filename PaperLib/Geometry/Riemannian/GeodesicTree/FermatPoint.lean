module

public import PaperLib.Geometry.Riemannian.GeodesicTree.FermatFirstVariation

/-!
# Global Fermat--Torricelli Optimality, Degree-2 Criterion, and Balanced Hull Membership

Global Fermat--Torricelli optimality and uniqueness for `c ≤ 0` and spherical radius / convex-ball
regimes (`≤ π/(6√c)` and `< π/(4√c)`), the degree-2 obtuse/straight `2 * π / 3` criterion,
degree-3 equiangulation, and geodesic convex hull membership of balanced points in unified
constant-curvature space forms `PaperLib.SpaceForm.Space n c`.

## Main declarations

* `PaperLib.SpaceForm.isFermatPoint_of_isFermatStationary_of_nonpos`,
  `PaperLib.SpaceForm.isFermatPoint_of_isBalancedAt_of_nonpos`,
  `PaperLib.SpaceForm.isFermatPoint_of_isFermatStationary_sphere_pi_div_six`,
  `PaperLib.SpaceForm.isFermatPoint_of_isFermatStationary_sphere_ball`,
  `PaperLib.SpaceForm.isUniqueFermatPoint_of_isFermatStationary_of_nonpos`,
  `PaperLib.SpaceForm.isUniqueFermatPoint_of_isFermatStationary_sphere_pi_div_six`,
  `PaperLib.SpaceForm.isUniqueFermatPoint_of_isFermatStationary_sphere_ball`: global
  Fermat--Torricelli optimality and uniqueness for `c ≤ 0` and spherical radius / convex-ball
  regimes.
* `PaperLib.SpaceForm.norm_add_unit_eq_two_mul_cos_half`,
  `PaperLib.SpaceForm.norm_add_unit_le_one_iff_two_pi_div_three_le_angle`,
  `PaperLib.SpaceForm.angle_eq_two_pi_div_three_of_balanced_three`,
  `PaperLib.SpaceForm.not_isFermatPoint_degreeTwo_of_angle_lt`,
  `PaperLib.SpaceForm.isUniqueFermatPoint_degreeTwo_of_angle_ge`: degree-2 `2 * π / 3` criterion
  and degree-3 equiangulation.
* `PaperLib.SpaceForm.mem_geodesicConvexHull_of_isBalancedAt_of_nonpos`,
  `PaperLib.SpaceForm.mem_geodesicConvexHull_of_isBalancedAt_sphere_hemisphere`,
  `PaperLib.SpaceForm.mem_geodesicConvexHull_of_isBalancedAt`: geodesic convex hull membership of
  balanced points across `c ≤ 0` and open spherical hemispheres.
-/

public section
open PaperLib.Geometry.Hyperbolic
noncomputable section

open Filter Function Metric Set SpaceForm
open scoped RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 1. Global Fermat--Torricelli Optimality and Uniqueness -/

section GlobalOptimality

variable {ι : Type*} [Fintype ι] {n : ℕ} {c : ℝ}

private lemma fermatObj_ge_of_ray_lower {V : ι → Space n c} {o : Space n c}
    (v : Metric.sphere (0 : Space.TangentAt o) 1) {r : ℝ} (hr : 0 < r)
    (hrc : 0 < c → r ≤ Real.pi / Real.sqrt c)
    (hstat : IsFermatStationary V o)
    (hlow : ∀ i, V i ≠ o → dist o (V i) - ⟪Space.unitDir o (V i), v.1⟫ * r ≤
      dist (Space.geodesicRay o v r) (V i)) :
    fermatObj V o ≤ fermatObj V (Space.geodesicRay o v r) := by
  classical
  have hst := (isFermatStationary_iff.mp hstat).2
  set I0 := Finset.univ.filter fun i ↦ V i = o; set Ip := Finset.univ.filter fun i ↦ V i ≠ o
  have hdisj : Disjoint I0 Ip := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : I0 ∪ Ip = Finset.univ := by
    ext i; simp only [I0, Ip, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em (V i = o))
  have ho_eq : fermatObj V o = ∑ i ∈ Ip, dist o (V i) := by
    rw [fermatObj_def, ← hunion, Finset.sum_union hdisj]
    have h0 : ∑ i ∈ I0, dist o (V i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, dist_self]
    linarith
  have hx_eq : fermatObj V (Space.geodesicRay o v r) =
      (I0.card : ℝ) * r + ∑ i ∈ Ip, dist (Space.geodesicRay o v r) (V i) := by
    rw [fermatObj_def, ← hunion, Finset.sum_union hdisj]; congr 1
    have h0 : ∀ i ∈ I0, dist (Space.geodesicRay o v r) (V i) = r := fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2, dist_comm]; exact Space.dist_geodesicRay_self o v hr.le hrc
    rw [Finset.sum_congr rfl h0, Finset.sum_const, nsmul_eq_mul]
  have hsum_low : ∑ i ∈ Ip, (dist o (V i) - ⟪Space.unitDir o (V i), v.1⟫ * r) ≤
      ∑ i ∈ Ip, dist (Space.geodesicRay o v r) (V i) :=
    Finset.sum_le_sum fun i hi ↦ hlow i (Finset.mem_filter.mp hi).2
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← sum_inner] at hsum_low
  have hcs : ⟪∑ i ∈ Ip, Space.unitDir o (V i), v.1⟫ ≤ ‖∑ i ∈ Ip, Space.unitDir o (V i)‖ := by
    simpa [norm_eq_of_mem_sphere v] using real_inner_le_norm (∑ i ∈ Ip, Space.unitDir o (V i)) v.1
  have hmul : ⟪∑ i ∈ Ip, Space.unitDir o (V i), v.1⟫ * r ≤ (I0.card : ℝ) * r :=
    mul_le_mul_of_nonneg_right (hcs.trans hst) hr.le
  linarith

private lemma fermatObj_gt_of_ray_lower {V : ι → Space n c} {o : Space n c}
    (v : Metric.sphere (0 : Space.TangentAt o) 1) {r : ℝ} (hr : 0 < r)
    (hrc : 0 < c → r ≤ Real.pi / Real.sqrt c)
    (hstat : IsFermatStationary V o)
    (hlow : ∀ i, V i ≠ o → dist o (V i) - ⟪Space.unitDir o (V i), v.1⟫ * r ≤
      dist (Space.geodesicRay o v r) (V i))
    (hstrict_each : ∀ i, V i ≠ o → |⟪Space.unitDir o (V i), v.1⟫| < 1 →
      dist o (V i) - ⟪Space.unitDir o (V i), v.1⟫ * r < dist (Space.geodesicRay o v r) (V i))
    (hnondeg : (∃ i j, V i ≠ o ∧ V j ≠ o ∧
        |⟪Space.unitDir o (V i), Space.unitDir o (V j)⟫| < 1) ∨
      (have _ := Classical.decEq (Space n c);
        ‖∑ i with V i ≠ o, Space.unitDir o (V i)‖ <
          (Finset.univ.filter fun i ↦ V i = o).card)) :
    fermatObj V o < fermatObj V (Space.geodesicRay o v r) := by
  classical
  have hst := (isFermatStationary_iff.mp hstat).2
  set I0 := Finset.univ.filter fun i ↦ V i = o; set Ip := Finset.univ.filter fun i ↦ V i ≠ o
  have hdisj : Disjoint I0 Ip := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : I0 ∪ Ip = Finset.univ := by
    ext i; simp only [I0, Ip, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em (V i = o))
  have ho_eq : fermatObj V o = ∑ i ∈ Ip, dist o (V i) := by
    rw [fermatObj_def, ← hunion, Finset.sum_union hdisj]
    have h0 : ∑ i ∈ I0, dist o (V i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, dist_self]
    linarith
  have hx_eq : fermatObj V (Space.geodesicRay o v r) =
      (I0.card : ℝ) * r + ∑ i ∈ Ip, dist (Space.geodesicRay o v r) (V i) := by
    rw [fermatObj_def, ← hunion, Finset.sum_union hdisj]; congr 1
    have h0 : ∀ i ∈ I0, dist (Space.geodesicRay o v r) (V i) = r := fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2, dist_comm]; exact Space.dist_geodesicRay_self o v hr.le hrc
    rw [Finset.sum_congr rfl h0, Finset.sum_const, nsmul_eq_mul]
  have hcs : ⟪∑ i ∈ Ip, Space.unitDir o (V i), v.1⟫ ≤ ‖∑ i ∈ Ip, Space.unitDir o (V i)‖ := by
    simpa [norm_eq_of_mem_sphere v] using real_inner_le_norm (∑ i ∈ Ip, Space.unitDir o (V i)) v.1
  rcases hnondeg with ⟨i, j, hi, hj, hij⟩ | hlt_norm
  · have hex : ∃ k ∈ Ip, |⟪Space.unitDir o (V k), v.1⟫| < 1 := by
      by_contra hall; push Not at hall
      have hcut := (isFermatStationary_iff.mp hstat).1
      have hni : ‖Space.unitDir o (V i)‖ = 1 := Space.norm_unitDir hi (fun hc ↦ hcut hc i)
      have hnj : ‖Space.unitDir o (V j)‖ = 1 := Space.norm_unitDir hj (fun hc ↦ hcut hc j)
      have hnv : ‖v.1‖ = 1 := norm_eq_of_mem_sphere v
      have hai : |⟪Space.unitDir o (V i), v.1⟫| = 1 := le_antisymm
        (by simpa [hni, hnv] using abs_real_inner_le_norm (Space.unitDir o (V i)) v.1)
        (hall i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
      have haj : |⟪Space.unitDir o (V j), v.1⟫| = 1 := le_antisymm
        (by simpa [hnj, hnv] using abs_real_inner_le_norm (Space.unitDir o (V j)) v.1)
        (hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
      have hcol : ∀ {w : Space.TangentAt o}, ‖w‖ = 1 → |⟪w, v.1⟫| = 1 →
          w = v.1 ∨ w = -v.1 := fun {w} hw ha ↦ by
        rcases abs_eq zero_le_one |>.mp ha with h1 | h1
        · exact Or.inl ((inner_eq_one_iff_of_norm_eq_one hw hnv).mp h1)
        · right
          have h1' : ⟪w, -v.1⟫ = 1 := by rw [inner_neg_right, h1, neg_neg]
          exact (inner_eq_one_iff_of_norm_eq_one hw (by rw [norm_neg, hnv])).mp h1'
      rcases hcol hni hai with hi_eq | hi_eq <;> rcases hcol hnj haj with hj_eq | hj_eq <;>
        simp [hi_eq, hj_eq, hnv] at hij
    rcases hex with ⟨k, hkIp, hk_lt⟩
    have hsum_lt : ∑ m ∈ Ip, (dist o (V m) - ⟪Space.unitDir o (V m), v.1⟫ * r) <
        ∑ m ∈ Ip, dist (Space.geodesicRay o v r) (V m) :=
      Finset.sum_lt_sum (fun m hm ↦ hlow m (Finset.mem_filter.mp hm).2)
        ⟨k, hkIp, hstrict_each k (Finset.mem_filter.mp hkIp).2 hk_lt⟩
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← sum_inner] at hsum_lt
    have hmul : ⟪∑ m ∈ Ip, Space.unitDir o (V m), v.1⟫ * r ≤ (I0.card : ℝ) * r :=
      mul_le_mul_of_nonneg_right (hcs.trans hst) hr.le
    linarith
  · have hlt_norm' : ‖∑ i ∈ Ip, Space.unitDir o (V i)‖ < (I0.card : ℝ) := by
      dsimp only [Ip, I0]
      rwa [← Finset.filter_congr_decidable Finset.univ (fun i ↦ V i ≠ o) _,
        ← Finset.filter_congr_decidable Finset.univ (fun i ↦ V i = o) _]
    have hsum_low : ∑ i ∈ Ip, (dist o (V i) - ⟪Space.unitDir o (V i), v.1⟫ * r) ≤
        ∑ i ∈ Ip, dist (Space.geodesicRay o v r) (V i) :=
      Finset.sum_le_sum fun i hi ↦ hlow i (Finset.mem_filter.mp hi).2
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← sum_inner] at hsum_low
    have hmul_lt : ⟪∑ i ∈ Ip, Space.unitDir o (V i), v.1⟫ * r < (I0.card : ℝ) * r :=
      mul_lt_mul_of_pos_right (hcs.trans_lt hlt_norm') hr
    linarith

private lemma fermatObj_le_at_point_via_ray {V : ι → Space n c} {o x : Space n c}
    (hxo : x ≠ o) (hxc : 0 < c → dist o x < Real.pi / Real.sqrt c)
    (hstat : IsFermatStationary V o)
    (hlow : ∀ (v : Metric.sphere (0 : Space.TangentAt o) 1),
      Space.geodesicRay o v (dist o x) = x →
      ∀ i, V i ≠ o → dist o (V i) - ⟪Space.unitDir o (V i), v.1⟫ * dist o x ≤
        dist (Space.geodesicRay o v (dist o x)) (V i)) :
    fermatObj V o ≤ fermatObj V x := by
  have hr : 0 < dist o x := dist_pos.mpr (Ne.symm hxo)
  let v : Metric.sphere (0 : Space.TangentAt o) 1 :=
    ⟨Space.unitDir o x, mem_sphere_zero_iff_norm.mpr (Space.norm_unitDir hxo hxc)⟩
  have hx_ray : Space.geodesicRay o v (dist o x) = x := Space.geodesicRay_unitDir_dist hxo hxc
  rw [← hx_ray]
  exact fermatObj_ge_of_ray_lower v hr (fun h ↦ (hxc h).le) hstat (hlow v hx_ray)

private lemma fermatObj_lt_at_point_via_ray {V : ι → Space n c} {o x : Space n c}
    (hxo : x ≠ o) (hxc : 0 < c → dist o x < Real.pi / Real.sqrt c)
    (hstat : IsFermatStationary V o)
    (hlow : ∀ (v : Metric.sphere (0 : Space.TangentAt o) 1),
      Space.geodesicRay o v (dist o x) = x →
      ∀ i, V i ≠ o → dist o (V i) - ⟪Space.unitDir o (V i), v.1⟫ * dist o x ≤
        dist (Space.geodesicRay o v (dist o x)) (V i))
    (hstrict : ∀ (v : Metric.sphere (0 : Space.TangentAt o) 1),
      Space.geodesicRay o v (dist o x) = x →
      ∀ i, V i ≠ o → |⟪Space.unitDir o (V i), v.1⟫| < 1 →
      dist o (V i) - ⟪Space.unitDir o (V i), v.1⟫ * dist o x <
        dist (Space.geodesicRay o v (dist o x)) (V i))
    (hnondeg : (∃ i j, V i ≠ o ∧ V j ≠ o ∧
        |⟪Space.unitDir o (V i), Space.unitDir o (V j)⟫| < 1) ∨
      (have _ := Classical.decEq (Space n c);
        ‖∑ i with V i ≠ o, Space.unitDir o (V i)‖ <
          (Finset.univ.filter fun i ↦ V i = o).card)) :
    fermatObj V o < fermatObj V x := by
  have hr : 0 < dist o x := dist_pos.mpr (Ne.symm hxo)
  let v : Metric.sphere (0 : Space.TangentAt o) 1 :=
    ⟨Space.unitDir o x, mem_sphere_zero_iff_norm.mpr (Space.norm_unitDir hxo hxc)⟩
  have hx_ray : Space.geodesicRay o v (dist o x) = x := Space.geodesicRay_unitDir_dist hxo hxc
  rw [← hx_ray]
  exact fermatObj_gt_of_ray_lower v hr (fun h ↦ (hxc h).le) hstat
    (hlow v hx_ray) (hstrict v hx_ray) hnondeg

/-- **Global Fermat--Torricelli optimality for `c ≤ 0`**: in Euclidean or hyperbolic space, every
point satisfying `IsFermatStationary V o` is a global Fermat point of `V`. -/
theorem isFermatPoint_of_isFermatStationary_of_nonpos (hc : c ≤ 0) {V : ι → Space n c}
    {o : Space n c} (hstat : IsFermatStationary V o) : IsFermatPoint V o :=
  isFermatPoint_iff.mpr fun x ↦ by
    by_cases hxo : x = o
    · subst hxo; exact le_rfl
    · exact fermatObj_le_at_point_via_ray hxo (fun h ↦ absurd h hc.not_gt) hstat
        fun v _ i hi ↦ dist_geodesicRay_ge_sub_inner v (dist_pos.mpr (Ne.symm hxo)) hi
          (fun h ↦ absurd h hc.not_gt)

/-- For `c ≤ 0`, every balanced point `IsBalancedAt V o` is a global Fermat point of `V`. -/
theorem isFermatPoint_of_isBalancedAt_of_nonpos (hc : c ≤ 0) {V : ι → Space n c} {o : Space n c}
    (hbal : IsBalancedAt V o) : IsFermatPoint V o :=
  isFermatPoint_of_isFermatStationary_of_nonpos hc hbal.isFermatStationary

private lemma fermatObj_gt_of_sphere_far_pi_div_six [Nonempty ι] (hc : 0 < c)
    {V : ι → Space n c} {o x : Space n c}
    (hV : ∀ i, dist o (V i) ≤ Real.pi / (6 * Real.sqrt c))
    (hr : Real.pi / (3 * Real.sqrt c) < dist o x) :
    fermatObj V o < fermatObj V x := by
  have hsc := Real.sqrt_pos.mpr hc
  rw [fermatObj_def, fermatObj_def]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
  have htri2 := dist_triangle o (V i) x
  have hVi := hV i
  have hdiff : Real.pi / (6 * Real.sqrt c) < dist o x - Real.pi / (6 * Real.sqrt c) := by
    have : Real.pi / (3 * Real.sqrt c) = 2 * (Real.pi / (6 * Real.sqrt c)) := by
      field_simp [hsc.ne']; ring
    linarith
  linarith [dist_comm (V i) x]

private lemma sphere_pi_div_six_sum_bound (hc : 0 < c) {o x A : Space n c}
    (hA : dist o A ≤ Real.pi / (6 * Real.sqrt c))
    (hx : dist o x ≤ Real.pi / (3 * Real.sqrt c)) :
    0 < c → Real.sqrt c * (dist o A + dist o x) ≤ Real.pi / 2 := fun _ ↦ by
  have hsc := Real.sqrt_pos.mpr hc
  have h1 : Real.sqrt c * (Real.pi / (6 * Real.sqrt c)) = Real.pi / 6 := by field_simp [hsc.ne']
  have h2 : Real.sqrt c * (Real.pi / (3 * Real.sqrt c)) = Real.pi / 3 := by field_simp [hsc.ne']
  nlinarith

/-- **Spherical global Fermat--Torricelli optimality under the `π / (6 * √c)` radius bound**:
for `0 < c`, if `∀ i, dist o (V i) ≤ π / (6 * √c)` and `IsFermatStationary V o`, then `o` is a
global Fermat point of `V` on all of `Space n c`. -/
theorem isFermatPoint_of_isFermatStationary_sphere_pi_div_six (hc : 0 < c) {V : ι → Space n c}
    {o : Space n c} (hV : ∀ i, dist o (V i) ≤ Real.pi / (6 * Real.sqrt c))
    (hstat : IsFermatStationary V o) : IsFermatPoint V o :=
  isFermatPoint_iff.mpr fun x ↦ by
    rcases isEmpty_or_nonempty ι with hI | hI
    · simp
    · by_cases hxo : x = o
      · subst hxo; exact le_rfl
      · have hsc := Real.sqrt_pos.mpr hc
        rcases lt_or_ge (Real.pi / (3 * Real.sqrt c)) (dist o x) with hfar | hnear
        · exact (fermatObj_gt_of_sphere_far_pi_div_six hc hV hfar).le
        · have hxc : 0 < c → dist o x < Real.pi / Real.sqrt c := fun _ ↦
            hnear.trans_lt (div_lt_div_of_pos_left Real.pi_pos hsc (by linarith))
          exact fermatObj_le_at_point_via_ray hxo hxc hstat fun v _ i hi ↦
            dist_geodesicRay_ge_sub_inner v (dist_pos.mpr (Ne.symm hxo)) hi
              (sphere_pi_div_six_sum_bound hc (hV i) hnear)

private lemma exists_closer_in_sphere_closedBall (hc : 0 < c) {p₀ y : Space n c} {R : ℝ}
    (hR0 : 0 ≤ R) (hR : R < Real.pi / (4 * Real.sqrt c))
    (hy : y ∉ Metric.closedBall p₀ R) :
    ∃ y' ∈ Metric.closedBall p₀ R,
      ∀ A ∈ Metric.closedBall p₀ R, dist y' A < dist y A := by
  have hsc := Real.sqrt_pos.mpr hc
  have hy_gt : R < dist p₀ y := by simpa [mem_closedBall, dist_comm] using hy
  rcases le_or_gt (Real.pi / (2 * Real.sqrt c)) (dist p₀ y) with hfar | hmid
  · refine ⟨p₀, mem_closedBall_self hR0, fun A hA ↦ ?_⟩
    have hA_le : dist p₀ A ≤ R := by simpa [mem_closedBall, dist_comm] using hA
    have htri := dist_triangle p₀ A y
    have hgap : 2 * R < Real.pi / (2 * Real.sqrt c) := by
      have : 2 * (Real.pi / (4 * Real.sqrt c)) = Real.pi / (2 * Real.sqrt c) := by
        field_simp [hsc.ne']; ring
      linarith
    linarith [dist_comm A y]
  · have hy_ne : y ≠ p₀ := fun h ↦ by subst h; simp at hy_gt; linarith
    have hy_lt_pi : dist p₀ y < Real.pi / Real.sqrt c :=
      hmid.trans (div_lt_div_of_pos_left Real.pi_pos hsc (by linarith))
    let w : Metric.sphere (0 : Space.TangentAt p₀) 1 :=
      ⟨Space.unitDir p₀ y, mem_sphere_zero_iff_norm.mpr
        (Space.norm_unitDir hy_ne (fun _ ↦ hy_lt_pi))⟩
    have hy_ray : Space.geodesicRay p₀ w (dist p₀ y) = y :=
      Space.geodesicRay_unitDir_dist hy_ne (fun _ ↦ hy_lt_pi)
    let y' := Space.geodesicRay p₀ w R
    have hR_lt_pi : R < Real.pi / Real.sqrt c := hy_gt.trans hy_lt_pi
    have hy'_mem : y' ∈ Metric.closedBall p₀ R := by
      rw [mem_closedBall, dist_comm,
        Space.dist_geodesicRay_self p₀ w hR0 (fun _ ↦ hR_lt_pi.le)]
    refine ⟨y', hy'_mem, fun A hA ↦ ?_⟩
    have hA_le : dist p₀ A ≤ R := by simpa [mem_closedBall, dist_comm] using hA
    by_cases hAp : A = p₀
    · rw [hAp, ← hy_ray, dist_comm y', dist_comm (Space.geodesicRay p₀ w (dist p₀ y)),
        Space.dist_geodesicRay_self p₀ w hR0 (fun _ ↦ hR_lt_pi.le),
        Space.dist_geodesicRay_self p₀ w (hR0.trans hy_gt.le) (fun _ ↦ hy_lt_pi.le)]
      exact hy_gt
    · set a := dist p₀ A
      have ha0 : 0 < a := dist_pos.mpr (Ne.symm hAp)
      have ha_lt_pi : a < Real.pi / Real.sqrt c := hA_le.trans_lt hR_lt_pi
      let uA : Metric.sphere (0 : Space.TangentAt p₀) 1 :=
        ⟨Space.unitDir p₀ A, mem_sphere_zero_iff_norm.mpr
          (Space.norm_unitDir hAp (fun _ ↦ ha_lt_pi))⟩
      have hA_ray : Space.geodesicRay p₀ uA a = A :=
        Space.geodesicRay_unitDir_dist hAp (fun _ ↦ ha_lt_pi)
      set ca := Real.cos (InnerProductGeometry.angle (w : Space.TangentAt p₀) uA.1)
      set C : ℝ → ℝ := fun τ ↦
        Real.cos (Real.sqrt c * τ) * Real.cos (Real.sqrt c * a) +
          Real.sin (Real.sqrt c * τ) * Real.sin (Real.sqrt c * a) * ca
      have hC_eq : ∀ τ, C τ = Real.cos (Real.sqrt c * dist (Space.geodesicRay p₀ w τ) A) :=
        fun τ ↦ by rw [← hA_ray, Space.cos_sqrt_mul_dist_geodesicRay hc p₀ w uA τ a]
      have hanti : StrictAntiOn C (Icc R (dist p₀ y)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc R (dist p₀ y)) (by fun_prop) fun τ hτ ↦ ?_
        rw [interior_Icc] at hτ
        have hd1 : HasDerivAt (fun x ↦ Real.cos (Real.sqrt c * x))
            (-Real.sin (Real.sqrt c * τ) * Real.sqrt c) τ := by
          simpa [mul_comm] using (((hasDerivAt_id τ).const_mul (Real.sqrt c)).cos)
        have hd2 : HasDerivAt (fun x ↦ Real.sin (Real.sqrt c * x))
            (Real.cos (Real.sqrt c * τ) * Real.sqrt c) τ := by
          simpa [mul_comm] using (((hasDerivAt_id τ).const_mul (Real.sqrt c)).sin)
        have hdC : HasDerivAt C
            (Real.sqrt c * (-Real.sin (Real.sqrt c * τ) * Real.cos (Real.sqrt c * a) +
              Real.cos (Real.sqrt c * τ) * Real.sin (Real.sqrt c * a) * ca)) τ :=
          ((hd1.mul_const (Real.cos (Real.sqrt c * a))).add
            ((hd2.mul_const (Real.sin (Real.sqrt c * a))).mul_const ca)).congr_deriv (by ring)
        rw [hdC.deriv]; refine mul_neg_of_pos_of_neg hsc ?_
        have hτ_lt_half : Real.sqrt c * τ < Real.pi / 2 := by
          have := (lt_div_iff₀ (mul_pos two_pos hsc)).mp (hτ.2.trans hmid); linarith
        have ha_lt_τ : Real.sqrt c * a < Real.sqrt c * τ :=
          mul_lt_mul_of_pos_left (hA_le.trans_lt hτ.1) hsc
        have hcosτ : 0 < Real.cos (Real.sqrt c * τ) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_pos hsc ha0], hτ_lt_half⟩
        have hsina : 0 < Real.sin (Real.sqrt c * a) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos hsc ha0) (by linarith [Real.pi_pos])
        have hle1 : -Real.sin (Real.sqrt c * τ) * Real.cos (Real.sqrt c * a) +
            Real.cos (Real.sqrt c * τ) * Real.sin (Real.sqrt c * a) * ca ≤
            Real.sin (Real.sqrt c * a - Real.sqrt c * τ) := by
          rw [Real.sin_sub]; nlinarith [Real.cos_le_one (InnerProductGeometry.angle
            (w : Space.TangentAt p₀) uA.1), mul_pos hcosτ hsina]
        have hsin_neg : Real.sin (Real.sqrt c * a - Real.sqrt c * τ) < 0 := by
          rw [show Real.sqrt c * a - Real.sqrt c * τ = -(Real.sqrt c * τ - Real.sqrt c * a) by ring,
            Real.sin_neg, neg_lt_zero]
          exact Real.sin_pos_of_pos_of_lt_pi (by linarith)
            (by linarith [Real.pi_pos, mul_pos hsc ha0])
        exact hle1.trans_lt hsin_neg
      have hC_lt : C (dist p₀ y) < C R := hanti ⟨le_rfl, hy_gt.le⟩ ⟨hy_gt.le, le_rfl⟩ hy_gt
      rw [hC_eq, hC_eq, hy_ray] at hC_lt
      have hd1_le : Real.sqrt c * dist y A ≤ Real.pi := by
        rw [← (Space.sphereEquiv hc).dist_eq]
        exact (mul_le_mul_of_nonneg_left (SphereSpace.dist_le_pi_div_sqrt hc _ _) hsc.le).trans_eq
          (mul_div_cancel₀ _ hsc.ne')
      have hd2_le : Real.sqrt c * dist y' A ≤ Real.pi := by
        rw [← (Space.sphereEquiv hc).dist_eq]
        exact (mul_le_mul_of_nonneg_left (SphereSpace.dist_le_pi_div_sqrt hc _ _) hsc.le).trans_eq
          (mul_div_cancel₀ _ hsc.ne')
      have hsc_lt := (Real.strictAntiOn_cos.lt_iff_gt ⟨mul_nonneg hsc.le dist_nonneg, hd1_le⟩
        ⟨mul_nonneg hsc.le dist_nonneg, hd2_le⟩).mp hC_lt
      exact (mul_lt_mul_iff_right₀ hsc).mp hsc_lt

private lemma sphere_ball_dist_lt_pi_div_sqrt (hc : 0 < c) {p₀ o x : Space n c} {r₀ : ℝ}
    (hr₀ : r₀ < Real.pi / (4 * Real.sqrt c)) (ho : o ∈ Metric.closedBall p₀ r₀)
    (hx : x ∈ Metric.closedBall p₀ r₀) : dist o x < Real.pi / Real.sqrt c := by
  have hsc := Real.sqrt_pos.mpr hc
  have htr := dist_triangle o p₀ x
  have hgap : 2 * r₀ < Real.pi / Real.sqrt c := by
    have : 4 * (Real.pi / (4 * Real.sqrt c)) = Real.pi / Real.sqrt c := by field_simp [hsc.ne']
    linarith [div_pos Real.pi_pos hsc]
  linarith [mem_closedBall.mp ho, mem_closedBall.mp hx, dist_comm p₀ x]

private lemma sphere_ball_ray_dist_lt_pi_div_two_sqrt (hc : 0 < c) {p₀ o x A : Space n c}
    {r₀ : ℝ} (hr₀_lt : r₀ < Real.pi / (4 * Real.sqrt c))
    (ho : o ∈ Metric.closedBall p₀ r₀) (hx : x ∈ Metric.closedBall p₀ r₀)
    (hA : A ∈ Metric.closedBall p₀ r₀) (hxo : x ≠ o)
    (v : Metric.sphere (0 : Space.TangentAt o) 1)
    (hv : Space.geodesicRay o v (dist o x) = x) :
    ∀ τ ∈ Icc 0 (dist o x), dist (Space.geodesicRay o v τ) A < Real.pi / (2 * Real.sqrt c) := by
  intro τ hτ
  have hsc := Real.sqrt_pos.mpr hc
  have hr₀_nn : 0 ≤ r₀ := dist_nonneg.trans (mem_closedBall.mp ho)
  have hxc : dist o x < Real.pi / Real.sqrt c := sphere_ball_dist_lt_pi_div_sqrt hc hr₀_lt ho hx
  have hunit : v = ⟨Space.unitDir o x,
      mem_sphere_zero_iff_norm.mpr (Space.norm_unitDir hxo (fun _ ↦ hxc))⟩ := by
    apply Subtype.ext
    have hdir := Space.unitDir_geodesicRay o v (dist_pos.mpr hxo.symm) (fun _ ↦ hxc)
    rw [hv] at hdir; exact hdir.symm
  have hr₀_half : r₀ < Real.pi / (2 * Real.sqrt c) :=
    hr₀_lt.trans (div_lt_div_of_pos_left Real.pi_pos (mul_pos two_pos hsc) (by linarith))
  have hconv := Space.isGeodesicConvex_closedBall p₀ hr₀_nn (fun _ ↦ hr₀_half)
  have hseg : Space.geodesicRay o v τ ∈ Space.geodesicSegment o x := by
    rw [hunit]; exact Space.geodesicRay_unitDir_mem_geodesicSegment hxo (fun _ ↦ hxc) hτ.1 hτ.2
  have hmem : Space.geodesicRay o v τ ∈ Metric.closedBall p₀ r₀ :=
    (Space.isGeodesicConvex_iff.mp hconv) _ ho _ hx hseg
  have htri := dist_triangle (Space.geodesicRay o v τ) p₀ A
  have hgap : 2 * r₀ < Real.pi / (2 * Real.sqrt c) := by
    have : 2 * (Real.pi / (4 * Real.sqrt c)) = Real.pi / (2 * Real.sqrt c) := by
      field_simp [hsc.ne']; ring
    linarith
  linarith [mem_closedBall.mp hmem, mem_closedBall.mp hA, dist_comm p₀ A]

/-- **Spherical global Fermat--Torricelli optimality on convex balls (`r₀ < π / (4 * √c)`)**:
for `0 < c`, if `o` and all `V i` lie in `closedBall p₀ r₀` with `r₀ < π / (4 * √c)` and
`IsFermatStationary V o`, then `o` is a global Fermat point of `V` on all of `Space n c`. -/
theorem isFermatPoint_of_isFermatStationary_sphere_ball (hc : 0 < c) {p₀ o : Space n c}
    {r₀ : ℝ} (hr₀ : r₀ < Real.pi / (4 * Real.sqrt c)) (ho : o ∈ Metric.closedBall p₀ r₀)
    {V : ι → Space n c} (hV : ∀ i, V i ∈ Metric.closedBall p₀ r₀)
    (hstat : IsFermatStationary V o) : IsFermatPoint V o := by
  have hr₀_nn : 0 ≤ r₀ := dist_nonneg.trans (mem_closedBall.mp ho)
  have hin_ball : ∀ x ∈ Metric.closedBall p₀ r₀, fermatObj V o ≤ fermatObj V x := fun x hx ↦ by
    by_cases hxo : x = o
    · subst hxo; exact le_rfl
    · exact fermatObj_le_at_point_via_ray hxo
        (fun _ ↦ sphere_ball_dist_lt_pi_div_sqrt hc hr₀ ho hx) hstat
        fun v hv i hi ↦ dist_geodesicRay_ge_sub_inner_of_sphere_ball hc v
          (dist_pos.mpr (Ne.symm hxo)) hi
          (sphere_ball_ray_dist_lt_pi_div_two_sqrt hc hr₀ ho hx (hV i) hxo v hv)
  refine isFermatPoint_iff.mpr fun y ↦ ?_
  by_cases hy : y ∈ Metric.closedBall p₀ r₀
  · exact hin_ball y hy
  · rcases isEmpty_or_nonempty ι with hI | hI
    · simp
    · obtain ⟨y', hy'B, hy'lt⟩ := exists_closer_in_sphere_closedBall hc hr₀_nn hr₀ hy
      exact (hin_ball y' hy'B).trans
        (by rw [fermatObj_def, fermatObj_def]
            exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
              fun i _ ↦ hy'lt (V i) (hV i)).le)

/-- **Global Fermat uniqueness for `c ≤ 0`**: if `IsFermatStationary V o` and either two active
unit directions are non-collinear or `‖∑_{V i ≠ o} unitDir o (V i)‖ < #{i | V i = o}`, then
`IsUniqueFermatPoint V o`. -/
theorem isUniqueFermatPoint_of_isFermatStationary_of_nonpos (hc : c ≤ 0) {V : ι → Space n c}
    {o : Space n c} (hstat : IsFermatStationary V o)
    (hnondeg : (∃ i j, V i ≠ o ∧ V j ≠ o ∧
        |⟪Space.unitDir o (V i), Space.unitDir o (V j)⟫| < 1) ∨
      (have _ := Classical.decEq (Space n c);
        ‖∑ i with V i ≠ o, Space.unitDir o (V i)‖ <
          (Finset.univ.filter fun i ↦ V i = o).card)) :
    IsUniqueFermatPoint V o :=
  isUniqueFermatPoint_iff.mpr fun _ hxo ↦
    fermatObj_lt_at_point_via_ray hxo (fun h ↦ absurd h hc.not_gt) hstat
      (fun v _ _ hi ↦ dist_geodesicRay_ge_sub_inner v (dist_pos.mpr (Ne.symm hxo)) hi
        (fun h ↦ absurd h hc.not_gt))
      (fun v _ _ hi habs ↦ dist_geodesicRay_gt_sub_inner v (dist_pos.mpr (Ne.symm hxo)) hi
        (fun h ↦ absurd h hc.not_gt) (Or.inl habs))
      hnondeg

/-- **Spherical global Fermat uniqueness under the `π / (6 * √c)` radius bound**: for `0 < c`, if
`∀ i, dist o (V i) ≤ π / (6 * √c)`, `IsFermatStationary V o`, and the non-collinearity / strict
subdifferential condition holds, then `IsUniqueFermatPoint V o`. -/
theorem isUniqueFermatPoint_of_isFermatStationary_sphere_pi_div_six (hc : 0 < c)
    {V : ι → Space n c} {o : Space n c}
    (hV : ∀ i, dist o (V i) ≤ Real.pi / (6 * Real.sqrt c))
    (hstat : IsFermatStationary V o)
    (hnondeg : (∃ i j, V i ≠ o ∧ V j ≠ o ∧
        |⟪Space.unitDir o (V i), Space.unitDir o (V j)⟫| < 1) ∨
      (have _ := Classical.decEq (Space n c);
        ‖∑ i with V i ≠ o, Space.unitDir o (V i)‖ <
          (Finset.univ.filter fun i ↦ V i = o).card)) :
    IsUniqueFermatPoint V o :=
  isUniqueFermatPoint_iff.mpr fun x hxo ↦ by
    have hI : Nonempty ι := by
      rcases hnondeg with ⟨i, _, _, _, _⟩ | hlt
      · exact ⟨i⟩
      · classical
        by_contra hempty; rw [not_nonempty_iff] at hempty; simp at hlt
    have hsc := Real.sqrt_pos.mpr hc
    rcases lt_or_ge (Real.pi / (3 * Real.sqrt c)) (dist o x) with hfar | hnear
    · exact fermatObj_gt_of_sphere_far_pi_div_six hc hV hfar
    · have hxc : 0 < c → dist o x < Real.pi / Real.sqrt c := fun _ ↦
        hnear.trans_lt (div_lt_div_of_pos_left Real.pi_pos hsc (by linarith))
      exact fermatObj_lt_at_point_via_ray hxo hxc hstat
        (fun v _ i hi ↦ dist_geodesicRay_ge_sub_inner v (dist_pos.mpr (Ne.symm hxo)) hi
          (sphere_pi_div_six_sum_bound hc (hV i) hnear))
        (fun v _ i hi habs ↦ dist_geodesicRay_gt_sub_inner v (dist_pos.mpr (Ne.symm hxo)) hi
          (sphere_pi_div_six_sum_bound hc (hV i) hnear) (Or.inl habs))
        hnondeg

/-- **Spherical global Fermat uniqueness on convex balls (`r₀ < π / (4 * √c)`)**: for `0 < c`, if
`o` and all `V i` lie in `closedBall p₀ r₀` (`r₀ < π / (4 * √c)`), `IsFermatStationary V o`, and
the non-collinearity / strict subdifferential condition holds, then `IsUniqueFermatPoint V o`. -/
theorem isUniqueFermatPoint_of_isFermatStationary_sphere_ball (hc : 0 < c) {p₀ o : Space n c}
    {r₀ : ℝ} (hr₀ : r₀ < Real.pi / (4 * Real.sqrt c)) (ho : o ∈ Metric.closedBall p₀ r₀)
    {V : ι → Space n c} (hV : ∀ i, V i ∈ Metric.closedBall p₀ r₀)
    (hstat : IsFermatStationary V o)
    (hnondeg : (∃ i j, V i ≠ o ∧ V j ≠ o ∧
        |⟪Space.unitDir o (V i), Space.unitDir o (V j)⟫| < 1) ∨
      (have _ := Classical.decEq (Space n c);
        ‖∑ i with V i ≠ o, Space.unitDir o (V i)‖ <
          (Finset.univ.filter fun i ↦ V i = o).card)) :
    IsUniqueFermatPoint V o := by
  have hI : Nonempty ι := by
    rcases hnondeg with ⟨i, _, _, _, _⟩ | hlt
    · exact ⟨i⟩
    · classical
      by_contra hempty; rw [not_nonempty_iff] at hempty; simp at hlt
  have hr₀_nn : 0 ≤ r₀ := dist_nonneg.trans (mem_closedBall.mp ho)
  refine isUniqueFermatPoint_iff.mpr fun y hyo ↦ ?_
  by_cases hy : y ∈ Metric.closedBall p₀ r₀
  · exact fermatObj_lt_at_point_via_ray hyo
      (fun _ ↦ sphere_ball_dist_lt_pi_div_sqrt hc hr₀ ho hy) hstat
      (fun v hv i hi ↦ dist_geodesicRay_ge_sub_inner_of_sphere_ball hc v
        (dist_pos.mpr (Ne.symm hyo)) hi
        (sphere_ball_ray_dist_lt_pi_div_two_sqrt hc hr₀ ho hy (hV i) hyo v hv))
      (fun v hv i hi habs ↦ dist_geodesicRay_gt_sub_inner_of_sphere_ball hc v
        (dist_pos.mpr (Ne.symm hyo)) hi
        (sphere_ball_ray_dist_lt_pi_div_two_sqrt hc hr₀ ho hy (hV i) hyo v hv) (Or.inl habs))
      hnondeg
  · obtain ⟨y', hy'B, hy'lt⟩ := exists_closer_in_sphere_closedBall hc hr₀_nn hr₀ hy
    have hle := (isFermatPoint_iff.mp
      (isFermatPoint_of_isFermatStationary_sphere_ball hc hr₀ ho hV hstat)) y'
    exact hle.trans_lt (by
      rw [fermatObj_def, fermatObj_def]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hy'lt (V i) (hV i))

end GlobalOptimality

/-! ### 2. Degree-2 Criterion, Degree-3 Equiangulation, and Geodesic Convex Hull Membership -/

section DegreeAndHull

section NormAndAngles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Two-unit-vector norm formula**: for unit vectors `u₁, u₂` in a real inner product space,
`‖u₁ + u₂‖ = 2 * cos (InnerProductGeometry.angle u₁ u₂ / 2)`. -/
theorem norm_add_unit_eq_two_mul_cos_half {u₁ u₂ : E} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    ‖u₁ + u₂‖ = 2 * Real.cos (InnerProductGeometry.angle u₁ u₂ / 2) := by
  set θ := InnerProductGeometry.angle u₁ u₂
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg u₁ u₂
  have hθpi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi u₁ u₂
  have hcos_nn : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two hcos_nn)).mp ?_
  have hcos_sq : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [norm_add_sq_real, hu₁, hu₂, one_pow,
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu₁ hu₂, mul_pow, hcos_sq]
  ring

/-- **Degree-2 threshold equivalence**: for unit vectors `u₁, u₂` in a real inner product space,
`‖u₁ + u₂‖ ≤ 1 ↔ 2 * π / 3 ≤ InnerProductGeometry.angle u₁ u₂`. -/
theorem norm_add_unit_le_one_iff_two_pi_div_three_le_angle {u₁ u₂ : E} (hu₁ : ‖u₁‖ = 1)
    (hu₂ : ‖u₂‖ = 1) :
    ‖u₁ + u₂‖ ≤ 1 ↔ 2 * Real.pi / 3 ≤ InnerProductGeometry.angle u₁ u₂ := by
  set θ := InnerProductGeometry.angle u₁ u₂
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg u₁ u₂
  have hθpi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi u₁ u₂
  rw [norm_add_unit_eq_two_mul_cos_half hu₁ hu₂]
  have h1 : 2 * Real.cos (θ / 2) ≤ 1 ↔ Real.cos (θ / 2) ≤ Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]; constructor <;> intro <;> linarith
  rw [h1, Real.strictAntiOn_cos.le_iff_ge ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith, by linarith⟩]
  constructor <;> intro <;> linarith

private lemma cos_two_pi_div_three_eq : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private lemma sin_two_pi_div_three_eq : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- **Degree-3 equiangulation**: if three unit vectors satisfy `u₁ + u₂ + u₃ = 0`, then all three
pairwise angles equal `2 * π / 3`. -/
theorem angle_eq_two_pi_div_three_of_balanced_three {u₁ u₂ u₃ : E} (hu₁ : ‖u₁‖ = 1)
    (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1) (hsum : u₁ + u₂ + u₃ = 0) :
    InnerProductGeometry.angle u₁ u₂ = 2 * Real.pi / 3 ∧
      InnerProductGeometry.angle u₂ u₃ = 2 * Real.pi / 3 ∧
      InnerProductGeometry.angle u₃ u₁ = 2 * Real.pi / 3 := by
  have hpair : ∀ {a b c : E}, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → a + b + c = 0 →
      InnerProductGeometry.angle a b = 2 * Real.pi / 3 := fun {a b c} ha hb hc habc ↦ by
    have hneg : a + b = -c := eq_neg_of_add_eq_zero_left habc
    have hsq : ‖a + b‖ ^ 2 = 1 := by rw [hneg, norm_neg, hc, one_pow]
    rw [norm_add_sq_real, ha, hb, one_pow,
      InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one ha hb] at hsq
    have hcos : Real.cos (InnerProductGeometry.angle a b) = Real.cos (2 * Real.pi / 3) := by
      rw [cos_two_pi_div_three_eq]; linarith
    exact Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg a b, InnerProductGeometry.angle_le_pi a b⟩
      ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos
  exact ⟨hpair hu₁ hu₂ hu₃ hsum,
    hpair hu₂ hu₃ hu₁ (by abel_nf at hsum ⊢; exact hsum),
    hpair hu₃ hu₁ hu₂ (by abel_nf at hsum ⊢; exact hsum)⟩

end NormAndAngles

section DegreeTwo

variable {n : ℕ} {c : ℝ}

/-- **Degree-2 acute/obtuse failure**: if `A₁, A₂` are regular relative to `o` with
`Space.angle o A₁ A₂ < 2 * π / 3`, then `o` is NOT a local minimizer (hence not a global Fermat
point) of `![o, A₁, A₂]`. -/
theorem not_isFermatPoint_degreeTwo_of_angle_lt {o A₁ A₂ : Space n c} (h₁ : A₁ ≠ o) (h₂ : A₂ ≠ o)
    (h₁c : 0 < c → dist o A₁ < Real.pi / Real.sqrt c)
    (h₂c : 0 < c → dist o A₂ < Real.pi / Real.sqrt c)
    (hang : Space.angle o A₁ A₂ < 2 * Real.pi / 3) :
    ¬ IsLocalMin (fermatObj ![o, A₁, A₂]) o ∧ ¬ IsFermatPoint ![o, A₁, A₂] o := by
  classical
  have hc : 0 < c → ∀ i : Fin 3, dist o (![o, A₁, A₂] i) < Real.pi / Real.sqrt c := fun h i ↦ by
    fin_cases i
    · simpa using div_pos Real.pi_pos (Real.sqrt_pos.mpr h)
    · exact h₁c h
    · exact h₂c h
  have h1_lt : 1 < ‖Space.unitDir o A₁ + Space.unitDir o A₂‖ := by
    have hn1 := Space.norm_unitDir h₁ h₁c; have hn2 := Space.norm_unitDir h₂ h₂c
    have hcos_eq : Real.cos (Space.angle o A₁ A₂) =
        Real.cos (InnerProductGeometry.angle (Space.unitDir o A₁) (Space.unitDir o A₂)) := by
      rw [Space.cos_angle_eq_inner_unitDir,
        InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hn1 hn2]
    have hang_eq : InnerProductGeometry.angle (Space.unitDir o A₁) (Space.unitDir o A₂) =
        Space.angle o A₁ A₂ :=
      Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
        ⟨Space.angle_nonneg o A₁ A₂, Space.angle_le_pi o A₁ A₂⟩ hcos_eq.symm
    by_contra hle; push Not at hle
    have := (norm_add_unit_le_one_iff_two_pi_div_three_le_angle hn1 hn2).mp hle
    linarith
  have hnot_loc : ¬ IsLocalMin (fermatObj ![o, A₁, A₂]) o := fun hloc ↦ by
    have hstat := (isFermatStationary_iff.mp (isFermatStationary_of_isLocalMin hloc hc)).2
    have hsum_eq : ∑ i : Fin 3 with ![o, A₁, A₂] i ≠ o, Space.unitDir o (![o, A₁, A₂] i) =
        Space.unitDir o A₁ + Space.unitDir o A₂ := by
      rw [Finset.sum_filter, Fin.sum_univ_three]; simp [h₁, h₂, add_comm]
    have hcard_eq : (Finset.univ.filter fun i : Fin 3 ↦ ![o, A₁, A₂] i = o).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]; simp [h₁, h₂]
    rw [hsum_eq, hcard_eq, Nat.cast_one] at hstat; linarith
  exact ⟨hnot_loc, fun hfer ↦ hnot_loc hfer.isLocalMin⟩

private lemma isFermatStationary_degreeTwo_of_angle_ge {o A₁ A₂ : Space n c}
    (h₁ : A₁ ≠ o) (h₂ : A₂ ≠ o)
    (h₁c : 0 < c → dist o A₁ < Real.pi / Real.sqrt c)
    (h₂c : 0 < c → dist o A₂ < Real.pi / Real.sqrt c)
    (hang : 2 * Real.pi / 3 ≤ Space.angle o A₁ A₂) :
    have _ := Classical.decEq (Space n c);
    IsFermatStationary ![o, A₁, A₂] o ∧
      ((∃ i j : Fin 3, ![o, A₁, A₂] i ≠ o ∧ ![o, A₁, A₂] j ≠ o ∧
          |⟪Space.unitDir o (![o, A₁, A₂] i), Space.unitDir o (![o, A₁, A₂] j)⟫| < 1) ∨
        ‖∑ i : Fin 3 with ![o, A₁, A₂] i ≠ o, Space.unitDir o (![o, A₁, A₂] i)‖ <
          (Finset.univ.filter fun i : Fin 3 ↦ ![o, A₁, A₂] i = o).card) := by
  classical
  have hn1 := Space.norm_unitDir h₁ h₁c; have hn2 := Space.norm_unitDir h₂ h₂c
  have hcos_eq : Real.cos (Space.angle o A₁ A₂) =
      Real.cos (InnerProductGeometry.angle (Space.unitDir o A₁) (Space.unitDir o A₂)) := by
    rw [Space.cos_angle_eq_inner_unitDir,
      InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hn1 hn2]
  have hang_eq : InnerProductGeometry.angle (Space.unitDir o A₁) (Space.unitDir o A₂) =
      Space.angle o A₁ A₂ :=
    Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨Space.angle_nonneg o A₁ A₂, Space.angle_le_pi o A₁ A₂⟩ hcos_eq.symm
  have hle1 : ‖Space.unitDir o A₁ + Space.unitDir o A₂‖ ≤ 1 :=
    (norm_add_unit_le_one_iff_two_pi_div_three_le_angle hn1 hn2).mpr (hang_eq ▸ hang)
  have hsum_eq : ∑ i : Fin 3 with ![o, A₁, A₂] i ≠ o, Space.unitDir o (![o, A₁, A₂] i) =
      Space.unitDir o A₁ + Space.unitDir o A₂ := by
    rw [Finset.sum_filter, Fin.sum_univ_three]; simp [h₁, h₂]
  have hcard_eq : (Finset.univ.filter fun i : Fin 3 ↦ ![o, A₁, A₂] i = o).card = 1 := by
    rw [Finset.card_filter, Fin.sum_univ_three]; simp [h₁, h₂]
  have hcut : 0 < c → ∀ i : Fin 3, dist o (![o, A₁, A₂] i) < Real.pi / Real.sqrt c := fun h i ↦ by
    fin_cases i
    · simpa using div_pos Real.pi_pos (Real.sqrt_pos.mpr h)
    · exact h₁c h
    · exact h₂c h
  refine ⟨(isFermatStationary_iff).mpr ⟨hcut, by rw [hsum_eq, hcard_eq, Nat.cast_one]; exact hle1⟩,
    ?_⟩
  rcases eq_or_lt_of_le hang with h_eq | hgt
  · left; refine ⟨1, 2, h₁, h₂, ?_⟩
    rw [show (![o, A₁, A₂] 1) = A₁ from rfl, show (![o, A₁, A₂] 2) = A₂ from rfl,
      ← Space.cos_angle_eq_inner_unitDir, ← h_eq, cos_two_pi_div_three_eq]
    norm_num
  · right; rw [hsum_eq, hcard_eq, Nat.cast_one, norm_add_unit_eq_two_mul_cos_half hn1 hn2, hang_eq]
    have hlt_cos : Real.cos (Space.angle o A₁ A₂ / 2) < Real.cos (Real.pi / 3) :=
      Real.strictAntiOn_cos ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], (div_le_div_of_nonneg_right (Space.angle_le_pi o A₁ A₂)
          zero_le_two).trans (by linarith [Real.pi_pos])⟩ (by linarith)
    rw [Real.cos_pi_div_three] at hlt_cos; linarith

/-- **Degree-2 obtuse/straight global uniqueness**: if `2 * π / 3 ≤ Space.angle o A₁ A₂`, then `o`
is the unique global Fermat point of `![o, A₁, A₂]` whenever `c ≤ 0`, or `0 < c` with
`dist o A₁, dist o A₂ ≤ π / (6 * √c)`, or `0 < c` with `o, A₁, A₂ ∈ closedBall p₀ r₀`
(`r₀ < π / (4 * √c)`). -/
theorem isUniqueFermatPoint_degreeTwo_of_angle_ge {o A₁ A₂ : Space n c} (h₁ : A₁ ≠ o) (h₂ : A₂ ≠ o)
    (h₁c : 0 < c → dist o A₁ < Real.pi / Real.sqrt c)
    (h₂c : 0 < c → dist o A₂ < Real.pi / Real.sqrt c)
    (hang : 2 * Real.pi / 3 ≤ Space.angle o A₁ A₂)
    (hreg : c ≤ 0 ∨
      (0 < c ∧ dist o A₁ ≤ Real.pi / (6 * Real.sqrt c) ∧
        dist o A₂ ≤ Real.pi / (6 * Real.sqrt c)) ∨
      (∃ (p₀ : Space n c) (r₀ : ℝ), 0 < c ∧ r₀ < Real.pi / (4 * Real.sqrt c) ∧
        o ∈ Metric.closedBall p₀ r₀ ∧ A₁ ∈ Metric.closedBall p₀ r₀ ∧
        A₂ ∈ Metric.closedBall p₀ r₀)) :
    IsUniqueFermatPoint ![o, A₁, A₂] o := by
  classical
  obtain ⟨hstat, hnondeg⟩ := isFermatStationary_degreeTwo_of_angle_ge h₁ h₂ h₁c h₂c hang
  rcases hreg with hc | ⟨hc, h1, h2⟩ | ⟨p₀, r₀, hc, hr₀, hoB, h1B, h2B⟩
  · exact isUniqueFermatPoint_of_isFermatStationary_of_nonpos hc hstat hnondeg
  · refine isUniqueFermatPoint_of_isFermatStationary_sphere_pi_div_six hc (fun i ↦ by
      fin_cases i; exacts [by simpa using div_nonneg Real.pi_pos.le (by positivity), h1, h2])
      hstat hnondeg
  · exact isUniqueFermatPoint_of_isFermatStationary_sphere_ball hc hr₀ hoB
      (fun i ↦ by fin_cases i; exacts [hoB, h1B, h2B]) hstat hnondeg

end DegreeTwo

section ConvexHullMembership

variable {ι : Type*} [Fintype ι] {n : ℕ} {c : ℝ}

/-- **Geodesic convex hull membership for `c ≤ 0`**: any balanced point `IsBalancedAt V o` in
Euclidean or hyperbolic space lies in `Space.geodesicConvexHull (Set.range V)`. -/
theorem mem_geodesicConvexHull_of_isBalancedAt_of_nonpos [Nonempty ι] (hc : c ≤ 0)
    {V : ι → Space n c} {o : Space n c} (hbal : IsBalancedAt V o) :
    o ∈ Space.geodesicConvexHull (Set.range V) := by
  classical
  have hbal' := isBalancedAt_iff.mp hbal
  cases o with
  | sphere hp _ => exact absurd hp hc.not_gt
  | euclidean he o' =>
      let q : ι → EuclideanSpace ℝ (Fin n) := fun i ↦ Space.euclideanEquiv he (V i)
      have hV_eq : ∀ i, V i = .euclidean he (q i) := fun i ↦ by
        have h := ((Space.euclideanEquiv he).symm_apply_apply (V i)).symm
        rwa [Space.euclideanEquiv_symm_apply] at h
      have hsum : ∑ i, (dist o' (q i))⁻¹ • (q i - o') = 0 := by
        have heq : ∀ i, Space.unitDir (.euclidean he o') (V i) =
            (dist o' (q i))⁻¹ • (q i - o') := fun i ↦ by
          have hne : V i ≠ .euclidean he o' := hbal'.1 i
          have hd : 0 < dist o' (q i) := dist_pos.mpr fun h ↦ hne (by rw [hV_eq i, h])
          let u : Metric.sphere (0 : Space.TangentAt (.euclidean he o')) 1 :=
            ⟨(dist o' (q i))⁻¹ • (q i - o'), by
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
                ← dist_eq_norm, dist_comm (q i) o', inv_mul_cancel₀ hd.ne']⟩
          have hr : Space.geodesicRay (.euclidean he o') u (dist o' (q i)) = V i := by
            apply (Space.euclideanEquiv he).injective
            rw [Space.euclideanEquiv_geodesicRay]
            change o' + dist o' (q i) • ((dist o' (q i))⁻¹ • (q i - o')) =
              Space.euclideanEquiv he (V i)
            rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul, add_sub_cancel]
          have hdir := Space.unitDir_geodesicRay (.euclidean he o') u hd
            (fun h ↦ absurd h (by linarith))
          rw [hr] at hdir; exact hdir
        have hb := hbal'.2.2; simpa only [heq] using hb
      set w : ι → ℝ := fun i ↦ (dist o' (q i))⁻¹
      have hw_pos : ∀ i, 0 < w i := fun i ↦ inv_pos.mpr (dist_pos.mpr fun h ↦
        hbal'.1 i (by rw [hV_eq i, ← h]))
      have hw_sum : 0 < ∑ i, w i := Finset.sum_pos (fun i _ ↦ hw_pos i) Finset.univ_nonempty
      have hcm : Finset.univ.centerMass w q = o' := by
        have hsub : ∑ i, w i • (q i - o') = 0 := hsum
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at hsub
        rw [Finset.centerMass, sub_eq_zero.mp hsub, smul_smul, inv_mul_cancel₀ hw_sum.ne', one_smul]
      have hp₀_hull : o' ∈ convexHull ℝ (Set.range q) := hcm ▸ Finset.centerMass_mem_convexHull
        Finset.univ (fun i _ ↦ (hw_pos i).le) hw_sum (fun i _ ↦ Set.mem_range_self i)
      have hconv_img : Convex ℝ (Space.euclideanEquiv he ''
          Space.geodesicConvexHull (Set.range V)) :=
        (Space.isGeodesicConvex_iff_convex_euclidean he).mp
          (Space.isGeodesicConvex_geodesicConvexHull (Set.range V))
      have hsub_range : Set.range q ⊆ Space.euclideanEquiv he ''
          Space.geodesicConvexHull (Set.range V) := by
        rintro _ ⟨i, rfl⟩
        exact ⟨V i, Space.subset_geodesicConvexHull (Set.range V) (Set.mem_range_self i), rfl⟩
      rcases convexHull_min hsub_range hconv_img hp₀_hull with ⟨y, hy, hye⟩
      have hye' : Space.euclideanEquiv he y = Space.euclideanEquiv he (.euclidean he o') := by
        rw [Space.euclideanEquiv_apply]; exact hye
      rwa [← (Space.euclideanEquiv he).injective hye']
  | hyperbolic hneg o' =>
      have hsc := Real.sqrt_pos.mpr (neg_pos.mpr hneg)
      set t : ι → ℝ := fun i ↦ dist (.hyperbolic hneg o') (V i)
      have ht_pos : ∀ i, 0 < t i := fun i ↦ dist_pos.mpr (hbal'.1 i).symm
      have hsh_pos : ∀ i, 0 < Real.sinh (Real.sqrt (-c) * t i) := fun i ↦
        Real.sinh_pos_iff.mpr (mul_pos hsc (ht_pos i))
      have hray : ∀ i, ((Space.hyperbolicEquiv hneg (V i)).toHyperboloid :
          ℝ × EuclideanSpace ℝ (Fin n)) =
          Real.cosh (Real.sqrt (-c) * t i) • (o'.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) +
            Real.sinh (Real.sqrt (-c) * t i) •
              ((Space.unitDir (.hyperbolic hneg o') (V i)).val :
                ℝ × EuclideanSpace ℝ (Fin n)) := fun i ↦ by
        let ui : Metric.sphere (0 : Space.TangentAt (.hyperbolic hneg o')) 1 :=
          ⟨Space.unitDir (.hyperbolic hneg o') (V i), mem_sphere_zero_iff_norm.mpr
            (Space.norm_unitDir (hbal'.1 i) (fun h ↦ absurd h hneg.not_gt))⟩
        have hu : Space.geodesicRay (.hyperbolic hneg o') ui (t i) = V i :=
          Space.geodesicRay_unitDir_dist (hbal'.1 i) (fun h ↦ absurd h hneg.not_gt)
        have h1 := Space.coe_toHyperboloid_geodesicRay_hyperbolic hneg o' ui (t i)
        rwa [hu] at h1
      set C : ℝ := ∑ i, Real.cosh (Real.sqrt (-c) * t i) / Real.sinh (Real.sqrt (-c) * t i)
      have hC_pos : 0 < C := Finset.sum_pos
        (fun i _ ↦ div_pos (Real.cosh_pos _) (hsh_pos i)) Finset.univ_nonempty
      have hamb : ∑ i, (Real.sinh (Real.sqrt (-c) * t i))⁻¹ •
          ((Space.hyperbolicEquiv hneg (V i)).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
          C • (o'.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) := by
        have hterm : ∀ i, (Real.sinh (Real.sqrt (-c) * t i))⁻¹ •
            ((Space.hyperbolicEquiv hneg (V i)).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
            (Real.cosh (Real.sqrt (-c) * t i) / Real.sinh (Real.sqrt (-c) * t i)) •
              (o'.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) +
            ((Space.unitDir (.hyperbolic hneg o') (V i)).val :
              ℝ × EuclideanSpace ℝ (Fin n)) := fun i ↦ by
          rw [hray i, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (hsh_pos i).ne', one_smul,
            div_eq_inv_mul]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul]
        have hzero : ∀ s : Finset ι, (∑ i ∈ s,
            ((Space.unitDir (.hyperbolic hneg o') (V i)).val : ℝ × EuclideanSpace ℝ (Fin n))) =
            ((∑ i ∈ s, Space.unitDir (.hyperbolic hneg o') (V i)).val :
              ℝ × EuclideanSpace ℝ (Fin n)) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, ih, Finset.sum_insert ha]; rfl
        rw [hzero Finset.univ, hbal'.2.2]; simp; rfl
      let k : ι → EuclideanSpace ℝ (Fin n) := fun i ↦
        (hyperboloidToKlein (Space.hyperbolicEquiv hneg (V i)).val).toBall.1
      let ko : EuclideanSpace ℝ (Fin n) := (hyperboloidToKlein o'.val).toBall.1
      set w : ι → ℝ := fun i ↦ (Real.sinh (Real.sqrt (-c) * t i))⁻¹ *
        ((Space.hyperbolicEquiv hneg (V i)).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1
      have hw_pos : ∀ i, 0 < w i := fun i ↦ mul_pos (inv_pos.mpr (hsh_pos i)) (by
        rw [HyperbolicSpace.toHyperboloid_def]
        exact (Space.hyperbolicEquiv hneg (V i)).val.time_pos)
      have hsum_w : ∑ i, w i = C * (o'.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 := by
        have hfst := congrArg Prod.fst hamb
        simpa [Prod.fst_sum] using hfst
      have hsum_w_pos : 0 < ∑ i, w i := hsum_w ▸ mul_pos hC_pos (by
        rw [HyperbolicSpace.toHyperboloid_def]; exact o'.val.time_pos)
      have hcm : Finset.univ.centerMass w k = ko := by
        have hsnd := congrArg Prod.snd hamb
        simp only [Prod.snd_sum, Prod.smul_snd] at hsnd
        have hterm_k : ∀ i, w i • k i = (Real.sinh (Real.sqrt (-c) * t i))⁻¹ •
            ((Space.hyperbolicEquiv hneg (V i)).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2 :=
          fun i ↦ by
            dsimp only [w, k]
            rw [val_hyperboloidToKlein, ← HyperbolicSpace.toHyperboloid_def, smul_smul,
              mul_assoc, mul_inv_cancel₀ (by
                rw [HyperbolicSpace.toHyperboloid_def]
                exact (Space.hyperbolicEquiv hneg (V i)).val.time_pos.ne'), mul_one]
        rw [Finset.centerMass]; simp_rw [hterm_k, hsnd, hsum_w]; dsimp only [ko]
        rw [val_hyperboloidToKlein, ← HyperbolicSpace.toHyperboloid_def, smul_smul,
          mul_inv_rev, mul_assoc, inv_mul_cancel₀ hC_pos.ne', mul_one]
      have hko_hull : ko ∈ convexHull ℝ (Set.range k) := hcm ▸ Finset.centerMass_mem_convexHull
        Finset.univ (fun i _ ↦ (hw_pos i).le) hsum_w_pos (fun i _ ↦ Set.mem_range_self i)
      have hconv_klein : Convex ℝ ((fun p : HyperbolicSpace n c ↦
          (hyperboloidToKlein p.val).toBall.1) ''
          (Space.hyperbolicEquiv hneg '' Space.geodesicConvexHull (Set.range V))) :=
        isHyperbolicConvex_iff_convex_klein.mp
          ((Space.isGeodesicConvex_iff_isHyperbolicConvex hneg).mp
            (Space.isGeodesicConvex_geodesicConvexHull (Set.range V)))
      have hsub_klein : Set.range k ⊆ (fun p : HyperbolicSpace n c ↦
          (hyperboloidToKlein p.val).toBall.1) ''
          (Space.hyperbolicEquiv hneg '' Space.geodesicConvexHull (Set.range V)) := by
        rintro _ ⟨i, rfl⟩
        exact ⟨Space.hyperbolicEquiv hneg (V i),
          mem_image_of_mem _ (Space.subset_geodesicConvexHull (Set.range V) (Set.mem_range_self i)),
          rfl⟩
      rcases convexHull_min hsub_klein hconv_klein hko_hull with ⟨q, ⟨y, hy, rfl⟩, hqe⟩
      have hqe' : (hyperboloidToKlein (Space.hyperbolicEquiv hneg y).val).toBall.1 =
          (hyperboloidToKlein
            (Space.hyperbolicEquiv hneg (.hyperbolic hneg o')).val).toBall.1 := by
        rw [Space.hyperbolicEquiv_apply]; exact hqe
      have hyo : Space.hyperbolicEquiv hneg y =
          Space.hyperbolicEquiv hneg (.hyperbolic hneg o') :=
        HyperbolicSpace.ext (hyperboloidToKlein.injective (KleinBall.ext hqe'))
      rwa [← (Space.hyperbolicEquiv hneg).injective hyo]

/-- **Spherical geodesic convex hull membership**: for `0 < c`, if `IsBalancedAt V o`, all `V i`
lie in an open hemisphere `0 < ⟪V i, e⟫`, and either `0 < ⟪o, e⟫` or `∀ i, dist o (V i) < π / (2√c)`
(more generally `0 < ∑ i, Real.cos (√c * dist o (V i)) / Real.sin (√c * dist o (V i))`), then
`o ∈ Space.geodesicConvexHull (Set.range V)`. -/
theorem mem_geodesicConvexHull_of_isBalancedAt_sphere_hemisphere [Nonempty ι] (hc : 0 < c)
    {V : ι → Space n c} {o : Space n c} (hbal : IsBalancedAt V o) (e : SphereSpace n c)
    (hVe : ∀ i, 0 < ⟪((Space.sphereEquiv hc (V i)).val : EuclideanSpace ℝ (Fin (n + 1))),
      (e.val : EuclideanSpace ℝ (Fin (n + 1)))⟫)
    (ho_pos : 0 < ⟪((Space.sphereEquiv hc o).val : EuclideanSpace ℝ (Fin (n + 1))),
        (e.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ ∨
      0 < ∑ i, Real.cos (Real.sqrt c * dist o (V i)) / Real.sin (Real.sqrt c * dist o (V i))) :
    o ∈ Space.geodesicConvexHull (Set.range V) := by
  classical
  have hbal' := isBalancedAt_iff.mp hbal
  cases o with
  | euclidean he _ => exact absurd he hc.ne'
  | hyperbolic hn _ => exact absurd hc (lt_asymm hn)
  | sphere hc' o' =>
      have hsc := Real.sqrt_pos.mpr hc
      set t : ι → ℝ := fun i ↦ dist (.sphere hc' o') (V i)
      have ht_pos : ∀ i, 0 < t i := fun i ↦ dist_pos.mpr (hbal'.1 i).symm
      have hsin_pos : ∀ i, 0 < Real.sin (Real.sqrt c * t i) := fun i ↦
        Real.sin_pos_of_pos_of_lt_pi (mul_pos hsc (ht_pos i))
          ((lt_div_iff₀' hsc).mp (hbal'.2.1 hc i))
      have hray : ∀ i, ((Space.sphereEquiv hc (V i)).val : EuclideanSpace ℝ (Fin (n + 1))) =
          Real.cos (Real.sqrt c * t i) • (o'.val : EuclideanSpace ℝ (Fin (n + 1))) +
            Real.sin (Real.sqrt c * t i) •
              ((Space.unitDir (.sphere hc' o') (V i)).1 :
                EuclideanSpace ℝ (Fin (n + 1))) := fun i ↦ by
        let ui : Metric.sphere (0 : Space.TangentAt (.sphere hc' o')) 1 :=
          ⟨Space.unitDir (.sphere hc' o') (V i), mem_sphere_zero_iff_norm.mpr
            (Space.norm_unitDir (hbal'.1 i) (fun h ↦ hbal'.2.1 h i))⟩
        have hu : Space.geodesicRay (.sphere hc' o') ui (t i) = V i :=
          Space.geodesicRay_unitDir_dist (hbal'.1 i) (fun h ↦ hbal'.2.1 h i)
        have h1 := Space.coe_val_geodesicRay_sphere hc' o' ui (t i)
        rw [hu] at h1
        simpa [Space.sphereEquiv_apply] using h1
      set C : ℝ := ∑ i, Real.cos (Real.sqrt c * t i) / Real.sin (Real.sqrt c * t i)
      have hamb : ∑ i, (Real.sin (Real.sqrt c * t i))⁻¹ •
          ((Space.sphereEquiv hc (V i)).val : EuclideanSpace ℝ (Fin (n + 1))) =
          C • (o'.val : EuclideanSpace ℝ (Fin (n + 1))) := by
        have hterm : ∀ i, (Real.sin (Real.sqrt c * t i))⁻¹ •
            ((Space.sphereEquiv hc (V i)).val : EuclideanSpace ℝ (Fin (n + 1))) =
            (Real.cos (Real.sqrt c * t i) / Real.sin (Real.sqrt c * t i)) •
              (o'.val : EuclideanSpace ℝ (Fin (n + 1))) +
            ((Space.unitDir (.sphere hc' o') (V i)).1 :
              EuclideanSpace ℝ (Fin (n + 1))) := fun i ↦ by
          rw [hray i, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (hsin_pos i).ne', one_smul,
            div_eq_inv_mul]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul]
        have hzero : ∀ s : Finset ι, (∑ i ∈ s, ((Space.unitDir (.sphere hc' o') (V i)).1 :
            EuclideanSpace ℝ (Fin (n + 1)))) =
            ((∑ i ∈ s, Space.unitDir (.sphere hc' o') (V i)).1 :
              EuclideanSpace ℝ (Fin (n + 1))) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, ih, Finset.sum_insert ha]; rfl
        rw [hzero Finset.univ, hbal'.2.2]; simp; rfl
      have hinner_pos : 0 < C * ⟪(o'.val : EuclideanSpace ℝ (Fin (n + 1))),
          (e.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ := by
        have h1 := congrArg (fun v ↦ ⟪v, (e.val : EuclideanSpace ℝ (Fin (n + 1)))⟫) hamb
        simp only [sum_inner, real_inner_smul_left] at h1
        rw [← h1]
        exact Finset.sum_pos (fun i _ ↦ mul_pos (inv_pos.mpr (hsin_pos i)) (hVe i))
          Finset.univ_nonempty
      have hC_pos : 0 < C := ho_pos.elim (fun hoe ↦ pos_of_mul_pos_left hinner_pos
        (by simpa [Space.sphereEquiv_apply] using hoe.le)) id
      have hoe_pos : 0 < ⟪(o'.val : EuclideanSpace ℝ (Fin (n + 1))),
          (e.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ :=
        pos_of_mul_pos_right hinner_pos hC_pos.le
      let K_hemi : Set (Space n c) :=
        {x | 0 < ⟪((Space.sphereEquiv hc x).val : EuclideanSpace ℝ (Fin (n + 1))),
          (e.val : EuclideanSpace ℝ (Fin (n + 1)))⟫}
      have hK_conv_sphere : IsSphereConvex (Space.sphereEquiv hc '' K_hemi) := by
        rw [isSphereConvex_iff]
        intro x hx y hy z hz
        rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
        rcases mem_sphereGeodesicSegment.mp hz with ⟨a, b, ha, hb, hzeq⟩
        refine ⟨(Space.sphereEquiv hc).symm z, ?_, (Space.sphereEquiv hc).apply_symm_apply z⟩
        change 0 < ⟪((Space.sphereEquiv hc ((Space.sphereEquiv hc).symm z)).val :
          EuclideanSpace ℝ (Fin (n + 1))), (e.val : EuclideanSpace ℝ (Fin (n + 1)))⟫
        rw [(Space.sphereEquiv hc).apply_symm_apply z, hzeq, inner_add_left, real_inner_smul_left,
          real_inner_smul_left]
        have hne : a ≠ 0 ∨ b ≠ 0 := by
          by_contra h; push Not at h; exact z.val_ne_zero (by simp [hzeq, h.1, h.2])
        rcases hne with ha0 | hb0
        · linarith [mul_pos (lt_of_le_of_ne ha ha0.symm) hx', mul_nonneg hb hy'.le]
        · linarith [mul_pos (lt_of_le_of_ne hb hb0.symm) hy', mul_nonneg ha hx'.le]
      have hhull_sub : Space.geodesicConvexHull (Set.range V) ⊆ K_hemi :=
        Space.geodesicConvexHull_min (by rintro _ ⟨i, rfl⟩; exact hVe i)
          ((Space.isGeodesicConvex_iff_isSphereConvex hc).mpr hK_conv_sphere)
      have hsub_hemi : ∀ x ∈ Space.sphereEquiv hc '' Space.geodesicConvexHull (Set.range V),
          0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
            (e.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ :=
        by rintro _ ⟨y, hy, rfl⟩; exact hhull_sub hy
      have hconv_gnom : Convex ℝ (sphereGnomonic e ''
          (Space.sphereEquiv hc '' Space.geodesicConvexHull (Set.range V))) :=
        (isSphereConvex_iff_convex_gnomonic hsub_hemi).mp
          ((Space.isGeodesicConvex_iff_isSphereConvex hc).mp
            (Space.isGeodesicConvex_geodesicConvexHull (Set.range V)))
      let g : ι → EuclideanSpace ℝ (Fin (n + 1)) := fun i ↦
        sphereGnomonic e (Space.sphereEquiv hc (V i))
      set w : ι → ℝ := fun i ↦ (Real.sin (Real.sqrt c * t i))⁻¹ *
        ⟪((Space.sphereEquiv hc (V i)).val : EuclideanSpace ℝ (Fin (n + 1))),
          (e.val : EuclideanSpace ℝ (Fin (n + 1)))⟫
      have hw_pos : ∀ i, 0 < w i := fun i ↦ mul_pos (inv_pos.mpr (hsin_pos i)) (hVe i)
      have hsum_w : ∑ i, w i = C * ⟪(o'.val : EuclideanSpace ℝ (Fin (n + 1))),
          (e.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ := by
        have h1 := congrArg (fun v ↦ ⟪v, (e.val : EuclideanSpace ℝ (Fin (n + 1)))⟫) hamb
        simp only [sum_inner, real_inner_smul_left] at h1; exact h1
      have hcm : Finset.univ.centerMass w g = sphereGnomonic e o' := by
        have hterm_g : ∀ i, w i • g i = (Real.sin (Real.sqrt c * t i))⁻¹ •
            ((Space.sphereEquiv hc (V i)).val : EuclideanSpace ℝ (Fin (n + 1))) := fun i ↦ by
          dsimp only [w, g]
          rw [sphereGnomonic_def, smul_smul, mul_assoc, mul_inv_cancel₀ (hVe i).ne', mul_one]
        rw [Finset.centerMass]; simp_rw [hterm_g, hamb, hsum_w]
        rw [sphereGnomonic_def, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hC_pos.ne',
          mul_one]
      have hgo_hull : sphereGnomonic e o' ∈ convexHull ℝ (Set.range g) := hcm ▸
        Finset.centerMass_mem_convexHull Finset.univ (fun i _ ↦ (hw_pos i).le) (hsum_w ▸ hinner_pos)
          (fun i _ ↦ Set.mem_range_self i)
      have hsub_gnom : Set.range g ⊆ sphereGnomonic e ''
          (Space.sphereEquiv hc '' Space.geodesicConvexHull (Set.range V)) := by
        rintro _ ⟨i, rfl⟩
        exact ⟨Space.sphereEquiv hc (V i),
          mem_image_of_mem _ (Space.subset_geodesicConvexHull (Set.range V) (Set.mem_range_self i)),
          rfl⟩
      rcases convexHull_min hsub_gnom hconv_gnom hgo_hull with ⟨q, ⟨y, hy, rfl⟩, hqe⟩
      have hy_pos := hsub_hemi (Space.sphereEquiv hc y) (mem_image_of_mem _ hy)
      set ay := ⟪((Space.sphereEquiv hc y).val : EuclideanSpace ℝ (Fin (n + 1))),
        (e.val : EuclideanSpace ℝ (Fin (n + 1)))⟫
      have hsc_vec : ((Space.sphereEquiv hc y).val : EuclideanSpace ℝ (Fin (n + 1))) =
          (ay / ⟪(o'.val : EuclideanSpace ℝ (Fin (n + 1))),
            (e.val : EuclideanSpace ℝ (Fin (n + 1)))⟫) •
          (o'.val : EuclideanSpace ℝ (Fin (n + 1))) := by
        have h1 := congrArg (ay • ·) hqe
        rw [sphereGnomonic_def, sphereGnomonic_def, smul_smul, smul_smul] at h1
        change (ay * ay⁻¹) • ((Space.sphereEquiv hc y).val : EuclideanSpace ℝ (Fin (n + 1))) =
          _ at h1
        rwa [mul_inv_cancel₀ hy_pos.ne', one_smul, ← div_eq_mul_inv] at h1
      have hnorm_eq := congrArg norm hsc_vec
      rw [(Space.sphereEquiv hc y).norm_val, norm_smul,
        Real.norm_of_nonneg (div_nonneg hy_pos.le hoe_pos.le), o'.norm_val, mul_one] at hnorm_eq
      rw [← hnorm_eq, one_smul] at hsc_vec
      have hsc_vec' : ((Space.sphereEquiv hc y).val : EuclideanSpace ℝ (Fin (n + 1))) =
          ((Space.sphereEquiv hc (.sphere hc' o')).val : EuclideanSpace ℝ (Fin (n + 1))) := by
        rw [Space.sphereEquiv_apply]; exact hsc_vec
      have hye : Space.sphereEquiv hc y = Space.sphereEquiv hc (.sphere hc' o') :=
        SphereSpace.ext (Subtype.ext hsc_vec')
      rwa [← (Space.sphereEquiv hc).injective hye]

/-- **Unified geodesic convex hull membership for balanced points**: if `IsBalancedAt V o` and
either `c ≤ 0` or `0 < c` with all `V i` in an open hemisphere `e` and
`∀ i, dist o (V i) < π / (2 √c)` (or `0 < ⟪o, e⟫`), then
`o ∈ Space.geodesicConvexHull (Set.range V)`. -/
theorem mem_geodesicConvexHull_of_isBalancedAt [Nonempty ι] {V : ι → Space n c} {o : Space n c}
    (hbal : IsBalancedAt V o)
    (hreg : c ≤ 0 ∨ ∃ (hc : 0 < c) (e : SphereSpace n c),
      (∀ i, 0 < ⟪((Space.sphereEquiv hc (V i)).val : EuclideanSpace ℝ (Fin (n + 1))),
        (e.val : EuclideanSpace ℝ (Fin (n + 1)))⟫) ∧
      (0 < ⟪((Space.sphereEquiv hc o).val : EuclideanSpace ℝ (Fin (n + 1))),
          (e.val : EuclideanSpace ℝ (Fin (n + 1)))⟫ ∨
        ∀ i, dist o (V i) < Real.pi / (2 * Real.sqrt c))) :
    o ∈ Space.geodesicConvexHull (Set.range V) := by
  have hbal' := isBalancedAt_iff.mp hbal
  rcases hreg with hc | ⟨hc, e, hVe, hor⟩
  · exact mem_geodesicConvexHull_of_isBalancedAt_of_nonpos hc hbal
  · refine mem_geodesicConvexHull_of_isBalancedAt_sphere_hemisphere hc hbal e hVe ?_
    rcases hor with hoe | hrad
    · exact Or.inl hoe
    · right; have hsc := Real.sqrt_pos.mpr hc
      refine Finset.sum_pos (fun i _ ↦ div_pos ?_ ?_) Finset.univ_nonempty
      · have hlt : Real.sqrt c * dist o (V i) < Real.pi / 2 := by
          have := (lt_div_iff₀ (mul_pos two_pos hsc)).mp (hrad i); linarith
        have hnn := mul_nonneg hsc.le (dist_nonneg : 0 ≤ dist o (V i))
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
      · have ht0 : 0 < dist o (V i) := dist_pos.mpr (hbal'.1 i).symm
        have hlt : Real.sqrt c * dist o (V i) < Real.pi := by
          have := (lt_div_iff₀' hsc).mp (hbal'.2.1 hc i); linarith
        exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hsc ht0) hlt

end ConvexHullMembership

end DegreeAndHull

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def starDirVec (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * k / 3), Real.sin (2 * Real.pi * k / 3)]

private lemma starDirVec_norm (k : Fin 3) : ‖starDirVec k‖ = 1 := by
  rw [starDirVec, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [add_comm, Real.sin_sq_add_cos_sq, Real.sqrt_one]

private lemma starDirVec_sum_zero : (∑ k : Fin 3, starDirVec k) = 0 := by
  ext i; fin_cases i
  · have hsum : (∑ k : Fin 3, starDirVec k) 0 =
        Real.cos 0 + Real.cos (2 * Real.pi / 3) + Real.cos (2 * Real.pi * 2 / 3) := by
      simp [starDirVec, Fin.sum_univ_three]
    have h1 : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
      rw [show 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring, Real.cos_two_pi_sub,
        cos_two_pi_div_three_eq]
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    change (∑ k : Fin 3, starDirVec k) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0
    rw [hsum, h0, Real.cos_zero, cos_two_pi_div_three_eq, h1]; ring
  · have hsum : (∑ k : Fin 3, starDirVec k) 1 =
        Real.sin 0 + Real.sin (2 * Real.pi / 3) + Real.sin (2 * Real.pi * 2 / 3) := by
      simp [starDirVec, Fin.sum_univ_three]
    have h1 : Real.sin (2 * Real.pi * 2 / 3) = -Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring, Real.sin_two_pi_sub,
        sin_two_pi_div_three_eq]; ring
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    change (∑ k : Fin 3, starDirVec k) 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1
    rw [hsum, h0, Real.sin_zero, sin_two_pi_div_three_eq, h1]; ring

private lemma starDirVec_inner_0_1 : ⟪starDirVec 0, starDirVec 1⟫ = -1 / 2 := by
  simp [starDirVec, PiLp.inner_apply, Fin.sum_univ_two, cos_two_pi_div_three_eq]

private lemma starDirVec_inner_0_2 : ⟪starDirVec 0, starDirVec 2⟫ = -1 / 2 := by
  have h1 : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
    rw [show 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring, Real.cos_two_pi_sub,
      cos_two_pi_div_three_eq]
  simp [starDirVec, PiLp.inner_apply, Fin.sum_univ_two, h1]

private def unitOriginTwo (c : ℝ) (k : Fin 3) :
    Metric.sphere (0 : Space.TangentAt (Space.origin 2 c)) 1 :=
  ⟨Space.originTangentEquiv 2 c (starDirVec k), by
    rw [mem_sphere_zero_iff_norm, (Space.originTangentEquiv 2 c).norm_map, starDirVec_norm k]⟩

private lemma star_ray_balanced (c : ℝ) {r : ℝ} (hr : 0 < r)
    (hrc : 0 < c → r < Real.pi / Real.sqrt c) :
    let o := Space.origin 2 c
    let u : Fin 3 → Metric.sphere (0 : Space.TangentAt o) 1 := unitOriginTwo c
    let V : Fin 3 → Space 2 c := fun k ↦ Space.geodesicRay o (u k) r
    (∀ k, dist o (V k) = r) ∧ (∀ k, V k ≠ o) ∧ (∀ k, Space.unitDir o (V k) = (u k).1) ∧
      IsBalancedAt V o := by
  intro o u V
  have hdist : ∀ k, dist o (V k) = r := fun k ↦
    Space.dist_geodesicRay_self o (u k) hr.le fun h ↦ (hrc h).le
  have hne : ∀ k, V k ≠ o := fun k h ↦ by
    have := hdist k; rw [h, dist_self] at this; linarith
  have hdir : ∀ k, Space.unitDir o (V k) = (u k).1 := fun k ↦
    Space.unitDir_geodesicRay o (u k) hr hrc
  have hsum : ∑ k : Fin 3, Space.unitDir o (V k) = 0 := by
    simp_rw [hdir]
    have heq : ∑ k : Fin 3, (u k).1 = Space.originTangentEquiv 2 c (∑ k : Fin 3, starDirVec k) := by
      rw [map_sum]; rfl
    rw [heq, starDirVec_sum_zero, map_zero]
  exact ⟨hdist, hne, hdir, isBalancedAt_iff.mpr ⟨hne, fun h _ ↦ (hdist _).trans_lt (hrc h), hsum⟩⟩

/-- **Positive spherical `π / 6` witness**: in `Space 2 1` (`c = 1`), the equilateral 3-star at
radius `π / 6` around `origin 2 1` is balanced, achieves the unique global Fermat point at
`origin 2 1` with `fermatObj V (origin 2 1) = π / 2`, and `origin 2 1` lies in the geodesic convex
hull of the three vertices. -/
private theorem fermat_sphere_pi_div_six_witness :
    let o := Space.origin 2 1
    let u : Fin 3 → Metric.sphere (0 : Space.TangentAt o) 1 := fun k ↦
      ⟨Space.originTangentEquiv 2 1 (WithLp.toLp 2 ![Real.cos (2 * Real.pi * k / 3),
        Real.sin (2 * Real.pi * k / 3)]), by
        rw [mem_sphere_zero_iff_norm, (Space.originTangentEquiv 2 1).norm_map]
        exact starDirVec_norm k⟩
    let V : Fin 3 → Space 2 1 := fun k ↦ Space.geodesicRay o (u k) (Real.pi / 6)
    IsBalancedAt V o ∧ IsUniqueFermatPoint V o ∧ fermatObj V o = Real.pi / 2 ∧
      o ∈ Space.geodesicConvexHull (Set.range V) := by
  intro o u V
  have hu_eq : u = unitOriginTwo 1 := rfl
  have hV_eq : V = fun k ↦ Space.geodesicRay o (unitOriginTwo 1 k) (Real.pi / 6) := by
    rw [← hu_eq]
  have hpi6_pos : 0 < Real.pi / 6 := by positivity [Real.pi_pos]
  have hpi6_lt : ∀ _ : (0 : ℝ) < 1, Real.pi / 6 < Real.pi / Real.sqrt 1 := fun _ ↦ by
    rw [Real.sqrt_one, div_one]; linarith [Real.pi_pos]
  obtain ⟨hdist, hne, hdir, hbal⟩ := star_ray_balanced 1 hpi6_pos hpi6_lt
  rw [← hV_eq] at hdist hne hdir hbal
  have hV_le : ∀ k, dist o (V k) ≤ Real.pi / (6 * Real.sqrt 1) := fun k ↦ by
    rw [hdist k, Real.sqrt_one, mul_one]
  have hnondeg : (∃ i j : Fin 3, V i ≠ o ∧ V j ≠ o ∧
      |⟪Space.unitDir o (V i), Space.unitDir o (V j)⟫| < 1) ∨
      (have _ := Classical.decEq (Space 2 1);
        ‖∑ i with V i ≠ o, Space.unitDir o (V i)‖ <
          (Finset.univ.filter fun i : Fin 3 ↦ V i = o).card) := by
    left; refine ⟨0, 1, hne 0, hne 1, ?_⟩
    rw [hdir 0, hdir 1]
    change |⟪(unitOriginTwo 1 0).1, (unitOriginTwo 1 1).1⟫| < 1
    change |⟪Space.originTangentEquiv 2 1 (starDirVec 0),
      Space.originTangentEquiv 2 1 (starDirVec 1)⟫| < 1
    rw [(Space.originTangentEquiv 2 1).inner_map_map, starDirVec_inner_0_1]; norm_num
  have huniq := isUniqueFermatPoint_of_isFermatStationary_sphere_pi_div_six zero_lt_one hV_le
    hbal.isFermatStationary hnondeg
  have hobj : fermatObj V o = Real.pi / 2 := by
    rw [fermatObj_def, Fin.sum_univ_three, hdist 0, hdist 1, hdist 2]; ring
  have hhull : o ∈ Space.geodesicConvexHull (Set.range V) := by
    refine mem_geodesicConvexHull_of_isBalancedAt hbal (Or.inr ⟨zero_lt_one,
      SphereSpace.northPole, fun k ↦ ?_, Or.inl ?_⟩)
    · have hcos := SphereSpace.cos_sqrt_mul_dist zero_lt_one
        (Space.sphereEquiv zero_lt_one (V k)) SphereSpace.northPole
      have hdist_eq : dist (Space.sphereEquiv zero_lt_one (V k)) SphereSpace.northPole =
          dist (V k) o := by
        rw [← Space.sphereEquiv_origin zero_lt_one, (Space.sphereEquiv zero_lt_one).dist_eq]
      rw [← hcos, hdist_eq, dist_comm (V k) o, Real.sqrt_one, one_mul, hdist k,
        Real.cos_pi_div_six]
      positivity
    · rw [Space.sphereEquiv_origin zero_lt_one, real_inner_self_eq_norm_sq,
        SphereSpace.norm_val, one_pow]; exact zero_lt_one
  exact ⟨hbal, huniq, hobj, hhull⟩

/-- **Negative sharpness witness (radius `π / 2` on `Space 2 1`)**: for the equilateral equator
triple at distance `π / 2` from `origin 2 1`, `origin 2 1` is balanced (`IsBalancedAt V o`) with
objective `3 * π / 2`, yet `fermatObj V (V 0) = 4 * π / 3 < 3 * π / 2`, so `origin 2 1` is NOT a
global Fermat point! -/
private theorem fermat_sphere_equator_sharpness_witness :
    let o := Space.origin 2 1
    let u : Fin 3 → Metric.sphere (0 : Space.TangentAt o) 1 := fun k ↦
      ⟨Space.originTangentEquiv 2 1 (WithLp.toLp 2 ![Real.cos (2 * Real.pi * k / 3),
        Real.sin (2 * Real.pi * k / 3)]), by
        rw [mem_sphere_zero_iff_norm, (Space.originTangentEquiv 2 1).norm_map]
        exact starDirVec_norm k⟩
    let V : Fin 3 → Space 2 1 := fun k ↦ Space.geodesicRay o (u k) (Real.pi / 2)
    IsBalancedAt V o ∧ fermatObj V o = 3 * Real.pi / 2 ∧
      fermatObj V (V 0) = 4 * Real.pi / 3 ∧ ¬ IsFermatPoint V o := by
  intro o u V
  have hu_eq : u = unitOriginTwo 1 := rfl
  have hV_eq : V = fun k ↦ Space.geodesicRay o (unitOriginTwo 1 k) (Real.pi / 2) := by
    rw [← hu_eq]
  have hpi2_pos : 0 < Real.pi / 2 := by positivity [Real.pi_pos]
  have hpi2_lt : ∀ _ : (0 : ℝ) < 1, Real.pi / 2 < Real.pi / Real.sqrt 1 := fun _ ↦ by
    rw [Real.sqrt_one, div_one]; linarith [Real.pi_pos]
  obtain ⟨hdist, _, _, hbal⟩ := star_ray_balanced 1 hpi2_pos hpi2_lt
  rw [← hV_eq] at hdist hbal
  have hobj_o : fermatObj V o = 3 * Real.pi / 2 := by
    rw [fermatObj_def, Fin.sum_univ_three, hdist 0, hdist 1, hdist 2]; ring
  have hd_pair : ∀ k ∈ ({1, 2} : Finset (Fin 3)), dist (V 0) (V k) = 2 * Real.pi / 3 := by
    intro k hk
    have hcos := Space.cos_sqrt_mul_dist_geodesicRay zero_lt_one o (u 0) (u k)
      (Real.pi / 2) (Real.pi / 2)
    simp only [Real.sqrt_one, one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul,
      zero_add, mul_one] at hcos
    have hin : Real.cos (InnerProductGeometry.angle (u 0 : Space.TangentAt o) (u k)) = -1 / 2 := by
      rw [← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
        (norm_eq_of_mem_sphere (u 0)) (norm_eq_of_mem_sphere (u k)), hu_eq]
      fin_cases hk
      · change ⟪Space.originTangentEquiv 2 1 (starDirVec 0),
          Space.originTangentEquiv 2 1 (starDirVec 1)⟫ = -1 / 2
        rw [(Space.originTangentEquiv 2 1).inner_map_map, starDirVec_inner_0_1]
      · change ⟪Space.originTangentEquiv 2 1 (starDirVec 0),
          Space.originTangentEquiv 2 1 (starDirVec 2)⟫ = -1 / 2
        rw [(Space.originTangentEquiv 2 1).inner_map_map, starDirVec_inner_0_2]
    have hcos_eq : Real.cos (dist (V 0) (V k)) = Real.cos (2 * Real.pi / 3) := by
      change Real.cos (dist (V 0) (V k)) = _ at hcos
      rw [hcos, hin, cos_two_pi_div_three_eq]
    have hle : dist (V 0) (V k) ≤ Real.pi := by
      rw [← (Space.sphereEquiv zero_lt_one).dist_eq]
      simpa [Real.sqrt_one] using SphereSpace.dist_le_pi_div_sqrt zero_lt_one
        (Space.sphereEquiv zero_lt_one (V 0)) (Space.sphereEquiv zero_lt_one (V k))
    exact Real.injOn_cos ⟨dist_nonneg, hle⟩
      ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos_eq
  have hobj_0 : fermatObj V (V 0) = 4 * Real.pi / 3 := by
    rw [fermatObj_def, Fin.sum_univ_three, dist_self, hd_pair 1 (by simp), hd_pair 2 (by simp)]
    ring
  refine ⟨hbal, hobj_o, hobj_0, fun hfer ↦ ?_⟩
  linarith [isFermatPoint_iff.mp hfer (V 0)]

/-- **Hyperbolic unbounded-radius optimality witness**: in `Space 2 (-1)` (`c = -1`), for EVERY
radius `r > 0`, the symmetric equilateral 3-star at radius `r` around `origin 2 (-1)` is balanced
and is the unique global Fermat point with `fermatObj V o = 3 * r`. -/
private theorem fermat_hyperbolic_star_witness {r : ℝ} (hr : 0 < r) :
    let o := Space.origin 2 (-1)
    let u : Fin 3 → Metric.sphere (0 : Space.TangentAt o) 1 := fun k ↦
      ⟨Space.originTangentEquiv 2 (-1) (WithLp.toLp 2 ![Real.cos (2 * Real.pi * k / 3),
        Real.sin (2 * Real.pi * k / 3)]), by
        rw [mem_sphere_zero_iff_norm, (Space.originTangentEquiv 2 (-1)).norm_map]
        exact starDirVec_norm k⟩
    let V : Fin 3 → Space 2 (-1) := fun k ↦ Space.geodesicRay o (u k) r
    IsBalancedAt V o ∧ IsUniqueFermatPoint V o ∧ fermatObj V o = 3 * r := by
  intro o u V
  have hu_eq : u = unitOriginTwo (-1) := rfl
  have hV_eq : V = fun k ↦ Space.geodesicRay o (unitOriginTwo (-1) k) r := by rw [← hu_eq]
  have hneg : (-1 : ℝ) ≤ 0 := by norm_num
  have hc_not : ¬ (0 : ℝ) < (-1 : ℝ) := by norm_num
  obtain ⟨hdist, hne, hdir, hbal⟩ := star_ray_balanced (-1) hr (fun h ↦ absurd h hc_not)
  rw [← hV_eq] at hdist hne hdir hbal
  have hnondeg : (∃ i j : Fin 3, V i ≠ o ∧ V j ≠ o ∧
      |⟪Space.unitDir o (V i), Space.unitDir o (V j)⟫| < 1) ∨
      (have _ := Classical.decEq (Space 2 (-1));
        ‖∑ i with V i ≠ o, Space.unitDir o (V i)‖ <
          (Finset.univ.filter fun i : Fin 3 ↦ V i = o).card) := by
    left; refine ⟨0, 1, hne 0, hne 1, ?_⟩
    rw [hdir 0, hdir 1]
    change |⟪(unitOriginTwo (-1) 0).1, (unitOriginTwo (-1) 1).1⟫| < 1
    change |⟪Space.originTangentEquiv 2 (-1) (starDirVec 0),
      Space.originTangentEquiv 2 (-1) (starDirVec 1)⟫| < 1
    rw [(Space.originTangentEquiv 2 (-1)).inner_map_map, starDirVec_inner_0_1]; norm_num
  have huniq := isUniqueFermatPoint_of_isFermatStationary_of_nonpos hneg
    hbal.isFermatStationary hnondeg
  have hobj : fermatObj V o = 3 * r := by
    rw [fermatObj_def, Fin.sum_univ_three, hdist 0, hdist 1, hdist 2]; ring
  exact ⟨hbal, huniq, hobj⟩

end Witnesses

end PaperLib.SpaceForm

end
