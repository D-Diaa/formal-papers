module

public import PaperLib.Geometry.Euclidean.DelaunayEdges
public import PaperLib.Geometry.Integral.HadwigerEuler

import PaperLib.Geometry.Euclidean.AnnulusTrilateration
import Mathlib.Data.Finset.Sort

/-!
# Kendall's Linear Euler--Poincaré Bound for Hadwiger's Valuation on Disk Unions

Unconditional (under standard Lean axioms) bridge between
`PaperLib.Geometry.Euclidean.DiskUnionEuler`,
`PaperLib.Geometry.Euclidean.DelaunayEdges`, and `PaperLib.Geometry.Integral.HadwigerEuler`,
proving Kendall's linear Euler--Poincaré bound for Hadwiger's additive valuation `hadwigerEuler` on
planar closed-disk unions $L_r(\omega) = \bigcup_{x \in \omega} \overline{B}(x, r) \subset
\mathbb{R}^2$:

1. **Left-merge pinch geometry** (`IsLeftMergePinch`): for `r > 0`, any downward jump of
   `t ↦ sliceEuler (diskUnion r ω) t` generates at least `-leftJump (sliceEuler (diskUnion r ω)) t`
   distinct collapsing-gap pinch points `(t, y₀)`. Each pinch yields a strict empty-circle
   Delaunay edge `s(u, v) ∈ delaunayEdges ω`, and convexity of `closedBall u r ∩ closedBall v r`
   forces injectivity into `delaunayEdges ω`.
2. **Delaunay lower bound** (`neg_card_delaunayEdges_le_hadwigerEuler_diskUnion`):
   `-((delaunayEdges ω).card : ℤ) ≤ hadwigerEuler (diskUnion r ω)` for all `r : ℝ` and finite
   `ω ⊂ ℝ²`.
3. **Kendall's linear Euler--Poincaré bound**: unconditionally for every `r : ℝ` and every finite
   `ω : Finset (EuclideanSpace ℝ (Fin 2))`,
   - `hadwigerEuler_diskUnion_le`: `hadwigerEuler (diskUnion r ω) ≤ (ω.card : ℤ)`
   - `neg_three_mul_le_hadwigerEuler_diskUnion`:
     `-(3 * (ω.card : ℤ)) ≤ hadwigerEuler (diskUnion r ω)`
   - `abs_hadwigerEuler_diskUnion_le_three_mul`:
     `|hadwigerEuler (diskUnion r ω)| ≤ 3 * (ω.card : ℤ)`

## Main declarations

* `hadwigerEuler_diskUnion_empty`, `hadwigerEuler_diskUnion_of_neg`,
  `hadwigerEuler_diskUnion_zero`, `hadwigerEuler_diskUnion_singleton`
* `neg_card_delaunayEdges_le_hadwigerEuler_diskUnion`, `hadwigerEuler_diskUnion_le`,
  `neg_three_mul_le_hadwigerEuler_diskUnion`, `abs_hadwigerEuler_diskUnion_le_three_mul`
* `hadwigerEuler_diskUnion_fourDiskRing`
-/

public section

open Filter Set EuclideanGeometry
open scoped Real InnerProductSpace Topology

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private lemma r2_inner_eq (u v : R2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma r2_norm_sq (u : R2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, r2_inner_eq]; ring

private lemma r2_dist_sq (x y : R2) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, r2_norm_sq]; simp

private lemma r2_ext {x y : R2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

/-! ### Section 1: Left-Merge Pinch Geometry -/

section LeftMergePinch

private lemma dist_shifted_sq_sub (p w : R2) (h lam : ℝ) :
    dist (planarPt (p 0 - h) (p 1 + lam * h)) w ^ 2 - dist p w ^ 2 =
      2 * h * ((w 0 - p 0) - lam * (w 1 - p 1)) + h ^ 2 * (1 + lam ^ 2) := by
  simp only [r2_dist_sq, planarPt_apply_zero, planarPt_apply_one]; ring

private lemma circle_center_mem_slice2D {w : R2} {r s y : ℝ}
    (hy : y ∈ slice2D (Metric.closedBall w r) s) : w 1 ∈ slice2D (Metric.closedBall w r) s := by
  simp only [mem_slice2D, Metric.mem_closedBall] at hy ⊢
  have hsq : dist (planarPt s y) w ^ 2 ≤ r ^ 2 := by
    nlinarith [dist_nonneg (x := planarPt s y) (y := w)]
  rw [r2_dist_sq] at hsq
  have h0 : dist (planarPt s (w 1)) w ^ 2 ≤ r ^ 2 := by
    rw [r2_dist_sq]; simp only [planarPt_apply_zero, planarPt_apply_one, sub_self,
      zero_pow two_ne_zero, add_zero]
    nlinarith [sq_nonneg (y - w 1), show (planarPt s y 0 - w 0) ^ 2 = (s - w 0) ^ 2 from rfl]
  nlinarith [dist_nonneg (x := planarPt s (w 1)) (y := w), le_trans dist_nonneg hy]

private lemma slice2D_closedBall_lt_of_notMem_above {u : R2} {r s y₀ y₁ : ℝ}
    (hy₀ : y₀ ∈ slice2D (Metric.closedBall u r) s)
    (hy₁_not : y₁ ∉ slice2D (Metric.closedBall u r) s) (hgt : u 1 < y₁) : y₀ < y₁ := by
  simp only [mem_slice2D, Metric.mem_closedBall, not_le] at hy₀ hy₁_not
  have hsq : dist (planarPt s y₀) u ^ 2 < dist (planarPt s y₁) u ^ 2 := by
    nlinarith [dist_nonneg (x := planarPt s y₀) (y := u),
      dist_nonneg (x := planarPt s y₁) (y := u)]
  simp only [r2_dist_sq, planarPt_apply_zero, planarPt_apply_one] at hsq; nlinarith

private lemma slice2D_closedBall_gt_of_notMem_below {v : R2} {r s y₀ y₁ : ℝ}
    (hy₀ : y₀ ∈ slice2D (Metric.closedBall v r) s)
    (hy₁_not : y₁ ∉ slice2D (Metric.closedBall v r) s) (hlt : y₁ < v 1) : y₁ < y₀ := by
  simp only [mem_slice2D, Metric.mem_closedBall, not_le] at hy₀ hy₁_not
  have hsq : dist (planarPt s y₀) v ^ 2 < dist (planarPt s y₁) v ^ 2 := by
    nlinarith [dist_nonneg (x := planarPt s y₀) (y := v),
      dist_nonneg (x := planarPt s y₁) (y := v)]
  simp only [r2_dist_sq, planarPt_apply_zero, planarPt_apply_one] at hsq; nlinarith

private lemma circle_chord_cross_neg {p u v w : R2} {r : ℝ} (hr : 0 < r)
    (hu : dist p u = r) (hv : dist p v = r) (hw : dist p w = r)
    (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hα : 0 ≤ planarCross (u - p) (w - p)) (hβ : 0 ≤ planarCross (w - p) (v - p))
    (hγ : 0 ≤ planarCross (u - p) (v - p)) : planarCross (v - u) (w - u) < 0 := by
  set u' := u - p; set v' := v - p; set w' := w - p
  have hnu : ‖u'‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, dist_comm, hu]
  have hnv : ‖v'‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, dist_comm, hv]
  have hnw : ‖w'‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, dist_comm, hw]
  set α := planarCross u' w'; set β := planarCross w' v'; set γ := planarCross u' v'
  have hcross_eq : planarCross (v - u) (w - u) = γ - α - β := by
    simp only [α, β, γ, u', v', w', planarCross_def, PiLp.sub_apply]; ring
  have hcramer : γ • w' = β • u' + α • v' := r2_ext
    (by simp only [α, β, γ, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, planarCross_def]; ring)
    (by simp only [α, β, γ, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, planarCross_def]; ring)
  have hint_lt : inner ℝ u' v' < r ^ 2 := by
    have hpos : 0 < ‖u' - v'‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
      huv (sub_eq_zero.mp (by rw [show u - v = u' - v' by dsimp only [u', v']; abel]; exact h)))
    rw [norm_sub_sq_real, hnu, hnv] at hpos; linarith
  rcases eq_or_lt_of_le hγ with hγ0 | hγpos
  · have hlag := planarCross_sq_add_inner_sq u' v'
    rw [show planarCross u' v' = 0 from hγ0.symm, zero_pow two_ne_zero, zero_add, hnu, hnv] at hlag
    have hint_neg : inner ℝ u' v' = -r ^ 2 := by nlinarith
    have hv_eq : v' = -u' := eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [norm_add_sq_real, hnu, hnv, hint_neg]; ring)))
    have hα_pos : 0 < α := lt_of_le_of_ne hα fun h0 ↦ by
      have hl := planarCross_sq_add_inner_sq u' w'
      rw [show planarCross u' w' = 0 from h0.symm, zero_pow two_ne_zero, zero_add, hnu, hnw] at hl
      have : (inner ℝ u' w' - r ^ 2) * (inner ℝ u' w' + r ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with hp | hm
      · exact hwu (sub_eq_zero.mp (by
          rw [show w - u = w' - u' by dsimp only [w', u']; abel]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
            rw [norm_sub_sq_real, hnw, hnu, real_inner_comm]; linarith))))
      · exact hwv (sub_eq_zero.mp (by
          rw [show w - v = w' - v' by dsimp only [w', v']; abel]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
            rw [hv_eq, sub_neg_eq_add, norm_add_sq_real, hnw, hnu, real_inner_comm]; linarith))))
    have hβ_eq : β = α := by
      dsimp only [α, β]; rw [hv_eq, show planarCross w' (-u') = -planarCross w' u' by
        simp only [planarCross_def, PiLp.neg_apply]; ring, planarCross_antisymm]; ring
    linarith
  · have hα_pos : 0 < α := lt_of_le_of_ne hα fun h0 ↦ by
      have heq : γ • w' = β • u' := by rw [hcramer, show α = 0 from h0.symm, zero_smul, add_zero]
      have hsq := congrArg (fun x : R2 ↦ ‖x‖ ^ 2) heq
      simp only [norm_smul, Real.norm_of_nonneg hγpos.le, Real.norm_of_nonneg hβ,
        mul_pow, hnw, hnu] at hsq
      have hgb : γ = β := by
        have hgb_sq : γ ^ 2 = β ^ 2 := mul_right_cancel₀ (sq_pos_of_pos hr).ne' hsq
        nlinarith
      rw [hgb] at heq
      exact hwu (sub_eq_zero.mp (by
        rw [show w - u = w' - u' by dsimp only [w', u']; abel,
          smul_right_injective R2 (hgb ▸ hγpos.ne') heq, sub_self]))
    have hβ_pos : 0 < β := lt_of_le_of_ne hβ fun h0 ↦ by
      have heq : γ • w' = α • v' := by rw [hcramer, show β = 0 from h0.symm, zero_smul, zero_add]
      have hsq := congrArg (fun x : R2 ↦ ‖x‖ ^ 2) heq
      simp only [norm_smul, Real.norm_of_nonneg hγpos.le, Real.norm_of_nonneg hα,
        mul_pow, hnw, hnv] at hsq
      have hga : γ = α := by
        have hga_sq : γ ^ 2 = α ^ 2 := mul_right_cancel₀ (sq_pos_of_pos hr).ne' hsq
        nlinarith
      rw [hga] at heq
      exact hwv (sub_eq_zero.mp (by
        rw [show w - v = w' - v' by dsimp only [w', v']; abel,
          smul_right_injective R2 (hga ▸ hγpos.ne') heq, sub_self]))
    have hnorm := congrArg (fun x : R2 ↦ ‖x‖ ^ 2) hcramer
    rw [norm_smul, Real.norm_of_nonneg hγpos.le, mul_pow, hnw, norm_add_sq_real, norm_smul,
      norm_smul, Real.norm_of_nonneg hβ, Real.norm_of_nonneg hα, mul_pow, mul_pow, hnu, hnv,
      inner_smul_left, inner_smul_right, conj_trivial] at hnorm
    have hlt_sq : γ ^ 2 * r ^ 2 < (α + β) ^ 2 * r ^ 2 := by
      have : 0 < 2 * α * β * (r ^ 2 - inner ℝ u' v') :=
        mul_pos (by positivity) (sub_pos.mpr hint_lt)
      linarith
    have hlt_sq' : γ ^ 2 < (α + β) ^ 2 := lt_of_mul_lt_mul_right hlt_sq (sq_nonneg r)
    nlinarith

/-- Left-merge pinch predicate: as `s k ↑ p 0`, an open gap `(b k, a k)` of `slice2D (diskUnion r ω)
(s k)` bounded below by `closedBall u r` and above by `closedBall v r` collapses to `p`. -/
private def IsLeftMergePinch (ω : Finset R2) (r : ℝ) (p u v : R2) : Prop :=
  u ∈ ω ∧ v ∈ ω ∧
    ∃ (s b a : ℕ → ℝ),
      (∀ k, s k < p 0) ∧ Tendsto s atTop (nhds (p 0)) ∧
      Tendsto b atTop (nhds (p 1)) ∧ Tendsto a atTop (nhds (p 1)) ∧
      (∀ k, b k < a k) ∧
      (∀ k, b k ∈ slice2D (Metric.closedBall u r) (s k)) ∧
      (∀ k, a k ∈ slice2D (Metric.closedBall v r) (s k)) ∧
      (∀ k, Disjoint (Set.Ioo (b k) (a k)) (slice2D (diskUnion r ω) (s k)))

private lemma isLeftMergePinch_slice_bounds {ω : Finset R2} {r : ℝ} {u v : R2}
    {s b a : ℕ → ℝ} (hu : u ∈ ω) (hv : v ∈ ω) (hba : ∀ k, b k < a k)
    (hbu : ∀ k, b k ∈ slice2D (Metric.closedBall u r) (s k))
    (hav : ∀ k, a k ∈ slice2D (Metric.closedBall v r) (s k))
    (hgap : ∀ k, Disjoint (Set.Ioo (b k) (a k)) (slice2D (diskUnion r ω) (s k))) :
    (∀ k, slice2D (Metric.closedBall u r) (s k) ⊆ Set.Iic (b k)) ∧
      (∀ k, slice2D (Metric.closedBall v r) (s k) ⊆ Set.Ici (a k)) ∧
      (∀ k, Disjoint (slice2D (Metric.closedBall u r) (s k))
        (slice2D (Metric.closedBall v r) (s k))) ∧ u ≠ v := by
  have hsub_u : ∀ k, slice2D (Metric.closedBall u r) (s k) ⊆ Set.Iic (b k) := fun k y hy ↦ by
    change y ≤ b k; by_contra hlt; push Not at hlt
    let z : ℝ := min y ((b k + a k) / 2)
    have hmem : z ∈ slice2D (Metric.closedBall u r) (s k) :=
      (convex_slice2D (convex_closedBall u r) (s k)).ordConnected.out (hbu k) hy
        ⟨le_min (hba k).le (by linarith [hba k]) |>.trans (le_rfl) |> fun _ ↦
          le_min hlt.le (by linarith [hba k]), min_le_left _ _⟩
    exact Set.disjoint_left.mp (hgap k)
      ⟨lt_min hlt (by linarith [hba k]), lt_of_le_of_lt (min_le_right _ _) (by linarith [hba k])⟩
      (mem_diskUnion.mpr ⟨u, hu, hmem⟩)
  have hsub_v : ∀ k, slice2D (Metric.closedBall v r) (s k) ⊆ Set.Ici (a k) := fun k y hy ↦ by
    change a k ≤ y; by_contra hlt; push Not at hlt
    let z : ℝ := max y ((b k + a k) / 2)
    have hmem : z ∈ slice2D (Metric.closedBall v r) (s k) :=
      (convex_slice2D (convex_closedBall v r) (s k)).ordConnected.out hy (hav k)
        ⟨le_max_left _ _, max_le hlt.le (by linarith [hba k])⟩
    exact Set.disjoint_left.mp (hgap k)
      ⟨lt_of_lt_of_le (by linarith [hba k]) (le_max_right _ _), max_lt hlt (by linarith [hba k])⟩
      (mem_diskUnion.mpr ⟨v, hv, hmem⟩)
  have hdisj : ∀ k, Disjoint (slice2D (Metric.closedBall u r) (s k))
      (slice2D (Metric.closedBall v r) (s k)) := fun k ↦ Set.disjoint_left.mpr fun y hyu hyv ↦ by
    have h1 : y ≤ b k := hsub_u k hyu; have h2 : a k ≤ y := hsub_v k hyv; linarith [hba k]
  exact ⟨hsub_u, hsub_v, hdisj, fun h ↦ by
    have : a 0 ≤ b 0 := hsub_u 0 (h ▸ hav 0); linarith [hba 0]⟩

private lemma isLeftMergePinch_not_both_neg {r : ℝ} {p u v : R2} {s : ℕ → ℝ}
    (hdu : dist p u = r) (hdv : dist p v = r)
    (hslt : ∀ k, s k < p 0) (hs : Tendsto s atTop (nhds (p 0)))
    (hdisj : ∀ k, Disjoint (slice2D (Metric.closedBall u r) (s k))
      (slice2D (Metric.closedBall v r) (s k)))
    {lam : ℝ} (hlu : (u 0 - p 0) - lam * (u 1 - p 1) < 0)
    (hlv : (v 0 - p 0) - lam * (v 1 - p 1) < 0) : False := by
  have hzero : Tendsto (fun k ↦ p 0 - s k) atTop (nhds 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := p 0)).sub hs
  have hev : ∀ w : R2, (w 0 - p 0) - lam * (w 1 - p 1) < 0 →
      ∀ᶠ k in atTop, 2 * ((w 0 - p 0) - lam * (w 1 - p 1)) + (p 0 - s k) * (1 + lam ^ 2) < 0 :=
    fun w hw ↦ ((tendsto_const_nhds (x := 2 * ((w 0 - p 0) - lam * (w 1 - p 1)))).add
      (hzero.mul tendsto_const_nhds)).eventually (Iio_mem_nhds (by linarith))
  rcases ((hev u hlu).and (hev v hlv)).exists with ⟨k, hk1, hk2⟩
  set hk := p 0 - s k
  have hmem : ∀ w : R2, dist p w = r →
      2 * ((w 0 - p 0) - lam * (w 1 - p 1)) + hk * (1 + lam ^ 2) < 0 →
      p 1 + lam * hk ∈ slice2D (Metric.closedBall w r) (s k) := fun w hdw hlt ↦ by
    simp only [mem_slice2D, Metric.mem_closedBall]
    have hd := dist_shifted_sq_sub p w hk lam
    rw [show p 0 - hk = s k by ring, hdw] at hd
    have : dist (planarPt (s k) (p 1 + lam * hk)) w ^ 2 ≤ r ^ 2 := by
      have : 0 < hk := sub_pos.mpr (hslt k); nlinarith
    nlinarith [dist_nonneg (x := planarPt (s k) (p 1 + lam * hk)) (y := w),
      show 0 ≤ r from hdw ▸ dist_nonneg]
  exact Set.disjoint_left.mp (hdisj k) (hmem u hdu hk1) (hmem v hdv hk2)

private lemma isLeftMergePinch_basic {ω : Finset R2} {r : ℝ} (hr : 0 < r) {p u v : R2}
    (hp : IsLeftMergePinch ω r p u v) :
    IsEmptyCircle ω p r ∧ dist p u = r ∧ dist p v = r ∧ u ≠ v ∧ u 1 < p 1 ∧ p 1 < v 1 ∧
      (u 0 - p 0) / (u 1 - p 1) ≤ (v 0 - p 0) / (v 1 - p 1) := by
  rcases hp with ⟨hu, hv, s, b, a, hslt, hs, hb, ha, hba, hbu, hav, hgap⟩
  obtain ⟨hsub_u, hsub_v, hdisj, huv⟩ := isLeftMergePinch_slice_bounds hu hv hba hbu hav hgap
  have hmid : Tendsto (fun k ↦ planarPt (s k) ((b k + a k) / 2)) atTop (nhds p) := by
    rw [← planarPt_eta p]
    exact (continuous_planarPt.tendsto (p 0, p 1)).comp
      (hs.prodMk_nhds (by simpa using (hb.add ha).div_const 2))
  have hempty : IsEmptyCircle ω p r := isEmptyCircle_iff.mpr fun w hw ↦ by
    by_contra hlt; push Not at hlt
    rcases (hmid.eventually (Metric.isOpen_ball.mem_nhds hlt)).exists with ⟨k, hk⟩
    exact Set.disjoint_left.mp (hgap k) ⟨by linarith [hba k], by linarith [hba k]⟩
      (mem_diskUnion.mpr ⟨w, hw, hk.le⟩)
  have hdu : dist p u = r := le_antisymm
    (by
      have hpt : Tendsto (fun k ↦ planarPt (s k) (b k)) atTop (nhds p) := by
        rw [← planarPt_eta p]
        exact (continuous_planarPt.tendsto (p 0, p 1)).comp (hs.prodMk_nhds hb)
      exact le_of_tendsto (hpt.dist (tendsto_const_nhds (x := u)))
        (Eventually.of_forall fun k ↦ hbu k))
    (isEmptyCircle_iff.mp hempty u hu)
  have hdv : dist p v = r := le_antisymm
    (by
      have hpt : Tendsto (fun k ↦ planarPt (s k) (a k)) atTop (nhds p) := by
        rw [← planarPt_eta p]
        exact (continuous_planarPt.tendsto (p 0, p 1)).comp (hs.prodMk_nhds ha)
      exact le_of_tendsto (hpt.dist (tendsto_const_nhds (x := v)))
        (Eventually.of_forall fun k ↦ hav k))
    (isEmptyCircle_iff.mp hempty v hv)
  have hu1_le : u 1 ≤ p 1 := ge_of_tendsto hb
    (Eventually.of_forall fun k ↦ hsub_u k (circle_center_mem_slice2D (hbu k)))
  have hv1_ge : p 1 ≤ v 1 := le_of_tendsto ha
    (Eventually.of_forall fun k ↦ hsub_v k (circle_center_mem_slice2D (hav k)))
  have hhoriz : ∀ {w : R2}, dist p w = r →
      (∃ y, y ∈ slice2D (Metric.closedBall w r) (s 0)) → w 1 = p 1 → w 0 = p 0 - r := by
    intro w hdw ⟨y, hy⟩ hw1
    have hsq : (p 0 - w 0) ^ 2 = r ^ 2 := by
      have : dist p w ^ 2 = r ^ 2 := by rw [hdw]
      rw [r2_dist_sq, hw1, sub_self, zero_pow two_ne_zero, add_zero] at this; exact this
    rcases mul_eq_zero.mp (show (w 0 - (p 0 - r)) * (w 0 - (p 0 + r)) = 0 by linarith) with h | h
    · linarith
    · exfalso
      have h0 : dist (planarPt (s 0) y) w ^ 2 ≤ r ^ 2 := by
        nlinarith [show dist (planarPt (s 0) y) w ≤ r from hy,
          dist_nonneg (x := planarPt (s 0) y) (y := w)]
      rw [r2_dist_sq, planarPt_apply_zero] at h0; nlinarith [hslt 0, sq_nonneg (y - w 1)]
  have hu1_lt : u 1 < p 1 := lt_of_le_of_ne hu1_le fun hu1 ↦ by
    have hu0 := hhoriz hdu ⟨b 0, hbu 0⟩ hu1
    have hv1_gt : p 1 < v 1 := lt_of_le_of_ne hv1_ge fun hv1 ↦
      huv (r2_ext (hu0.trans (hhoriz hdv ⟨a 0, hav 0⟩ hv1.symm).symm) (hu1.trans hv1))
    let lam := (v 0 - p 0) / (v 1 - p 1) + 1
    exact isLeftMergePinch_not_both_neg hdu hdv hslt hs hdisj (lam := lam)
      (by rw [hu0, hu1]; linarith)
      (by dsimp only [lam]; field_simp [sub_ne_zero.mpr hv1_gt.ne']; linarith)
  have hv1_gt : p 1 < v 1 := lt_of_le_of_ne hv1_ge fun hv1 ↦ by
    have hv0 := hhoriz hdv ⟨a 0, hav 0⟩ hv1.symm
    let lam := (u 0 - p 0) / (u 1 - p 1) - 1
    exact isLeftMergePinch_not_both_neg hdu hdv hslt hs hdisj (lam := lam)
      (by dsimp only [lam]; field_simp [sub_ne_zero.mpr hu1_lt.ne]; linarith)
      (by rw [hv0, ← hv1]; linarith)
  have hmM : (u 0 - p 0) / (u 1 - p 1) ≤ (v 0 - p 0) / (v 1 - p 1) := by
    by_contra hlt; push Not at hlt
    let m := (u 0 - p 0) / (u 1 - p 1); let M := (v 0 - p 0) / (v 1 - p 1); let lam := (m + M) / 2
    have hm_eq : u 0 - p 0 = m * (u 1 - p 1) := (div_mul_cancel₀ _ (sub_ne_zero.mpr hu1_lt.ne)).symm
    have hM_eq : v 0 - p 0 = M * (v 1 - p 1) :=
      (div_mul_cancel₀ _ (sub_ne_zero.mpr hv1_gt.ne')).symm
    exact isLeftMergePinch_not_both_neg hdu hdv hslt hs hdisj (lam := lam)
      (by rw [hm_eq]; dsimp only [lam]; nlinarith) (by rw [hM_eq]; dsimp only [lam]; nlinarith)
  exact ⟨hempty, hdu, hdv, huv, hu1_lt, hv1_gt, hmM⟩

private lemma isLeftMergePinch_delaunay {ω : Finset R2} {r : ℝ} (hr : 0 < r) {p u v : R2}
    (hp : IsLeftMergePinch ω r p u v) : IsDelaunayEdge ω u v := by
  classical
  obtain ⟨hempty, hdu, hdv, huv, hu1_lt, hv1_gt, hmM⟩ := isLeftMergePinch_basic hr hp
  rcases hp with ⟨hu, hv, s, b, a, hslt, hs, _, _, _, hbu, hav, hgap⟩
  let m : ℝ := (u 0 - p 0) / (u 1 - p 1); let M : ℝ := (v 0 - p 0) / (v 1 - p 1)
  have hm_eq : u 0 - p 0 = m * (u 1 - p 1) := (div_mul_cancel₀ _ (sub_ne_zero.mpr hu1_lt.ne)).symm
  have hM_eq : v 0 - p 0 = M * (v 1 - p 1) := (div_mul_cancel₀ _ (sub_ne_zero.mpr hv1_gt.ne')).symm
  have hray_ge : ∀ lam : ℝ, m ≤ lam → lam ≤ M → ∀ w ∈ contactSites ω p r,
      0 ≤ (w 0 - p 0) - lam * (w 1 - p 1) := fun lam hml hlM w hw ↦ by
    rcases mem_contactSites.mp hw with ⟨hwω, hdw⟩
    have hzero : Tendsto (fun k ↦ p 0 - s k) atTop (nhds 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := p 0)).sub hs
    have hy_t : Tendsto (fun k ↦ p 1 + lam * (p 0 - s k)) atTop (nhds (p 1)) := by
      simpa using (tendsto_const_nhds (x := p 1)).add ((tendsto_const_nhds (x := lam)).mul hzero)
    have hlu : 0 ≤ (u 0 - p 0) - lam * (u 1 - p 1) := by rw [hm_eq]; nlinarith
    have hlv : 0 ≤ (v 0 - p 0) - lam * (v 1 - p 1) := by rw [hM_eq]; nlinarith
    have hev : ∀ᶠ k in atTop,
        0 ≤ 2 * ((w 0 - p 0) - lam * (w 1 - p 1)) + (p 0 - s k) * (1 + lam ^ 2) := by
      filter_upwards [hy_t.eventually (Ioi_mem_nhds hu1_lt),
        hy_t.eventually (Iio_mem_nhds hv1_gt)] with k hlo hhi
      set hk := p 0 - s k; have hk_pos : 0 < hk := sub_pos.mpr (hslt k)
      set yk := p 1 + lam * hk
      have hnot_u : yk ∉ slice2D (Metric.closedBall u r) (s k) := fun hm ↦ by
        have hd := dist_shifted_sq_sub p u hk lam; rw [show p 0 - hk = s k by ring, hdu] at hd
        have : dist (planarPt (s k) yk) u ^ 2 ≤ r ^ 2 := by
          nlinarith [show dist (planarPt (s k) yk) u ≤ r from hm,
            dist_nonneg (x := planarPt (s k) yk) (y := u)]
        nlinarith [sq_pos_of_pos hk_pos, sq_nonneg lam]
      have hnot_v : yk ∉ slice2D (Metric.closedBall v r) (s k) := fun hm ↦ by
        have hd := dist_shifted_sq_sub p v hk lam; rw [show p 0 - hk = s k by ring, hdv] at hd
        have : dist (planarPt (s k) yk) v ^ 2 ≤ r ^ 2 := by
          nlinarith [show dist (planarPt (s k) yk) v ≤ r from hm,
            dist_nonneg (x := planarPt (s k) yk) (y := v)]
        nlinarith [sq_pos_of_pos hk_pos, sq_nonneg lam]
      have hnot_w : yk ∉ slice2D (Metric.closedBall w r) (s k) := fun hm ↦
        Set.disjoint_left.mp (hgap k)
          ⟨slice2D_closedBall_lt_of_notMem_above (hbu k) hnot_u hlo,
           slice2D_closedBall_gt_of_notMem_below (hav k) hnot_v hhi⟩
          (mem_diskUnion.mpr ⟨w, hwω, hm⟩)
      simp only [mem_slice2D, Metric.mem_closedBall, not_le] at hnot_w
      have hd := dist_shifted_sq_sub p w hk lam; rw [show p 0 - hk = s k by ring, hdw] at hd
      have : r ^ 2 < dist (planarPt (s k) yk) w ^ 2 := by
        nlinarith [dist_nonneg (x := planarPt (s k) yk) (y := w)]
      nlinarith
    have hlim := ge_of_tendsto ((tendsto_const_nhds
      (x := 2 * ((w 0 - p 0) - lam * (w 1 - p 1)))).add (hzero.mul tendsto_const_nhds)) hev
    linarith
  have hcross_c : ∀ w ∈ contactSites ω p r, w ≠ u → w ≠ v →
      planarCross (v - u) (w - u) < 0 := fun w hw hwu hwv ↦ by
    have hα_raw := hray_ge m le_rfl hmM w hw; have hβ_raw := hray_ge M hmM le_rfl w hw
    have hα : 0 ≤ planarCross (u - p) (w - p) := by
      rw [planarCross_def]; simp only [PiLp.sub_apply]; rw [hm_eq]
      rw [show m * (u 1 - p 1) * (w 1 - p 1) - (u 1 - p 1) * (w 0 - p 0) =
          (p 1 - u 1) * ((w 0 - p 0) - m * (w 1 - p 1)) by ring]
      exact mul_nonneg (by linarith) hα_raw
    have hβ : 0 ≤ planarCross (w - p) (v - p) := by
      rw [planarCross_def]; simp only [PiLp.sub_apply]; rw [hM_eq]
      rw [show (w 0 - p 0) * (v 1 - p 1) - (w 1 - p 1) * (M * (v 1 - p 1)) =
          (v 1 - p 1) * ((w 0 - p 0) - M * (w 1 - p 1)) by ring]
      exact mul_nonneg (by linarith) hβ_raw
    have hγ : 0 ≤ planarCross (u - p) (v - p) := by
      rw [planarCross_def]; simp only [PiLp.sub_apply]; rw [hm_eq, hM_eq]
      rw [show m * (u 1 - p 1) * (v 1 - p 1) - (u 1 - p 1) * (M * (v 1 - p 1)) =
          (p 1 - u 1) * (v 1 - p 1) * (M - m) by ring]
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    exact circle_chord_cross_neg hr hdu hdv (mem_contactSites.mp hw).2 huv hwu hwv hα hβ hγ
  set rest : Finset R2 := ω \ contactSites ω p r
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ rest,
      2 * ε * planarCross (v - u) (w - u) < dist p w ^ 2 - r ^ 2 := by
    by_cases hne : rest.Nonempty
    · let bd : R2 → ℝ := fun w ↦
        (dist p w ^ 2 - r ^ 2) / (2 * (|planarCross (v - u) (w - u)| + 1))
      have hpos : ∀ w ∈ rest, 0 < bd w := fun w hw ↦ by
        rcases Finset.mem_sdiff.mp hw with ⟨hwω, hwn⟩
        have hgt : r < dist p w := lt_of_le_of_ne (isEmptyCircle_iff.mp hempty w hwω) fun heq ↦
          hwn (mem_contactSites.mpr ⟨hwω, heq.symm⟩)
        exact div_pos (by nlinarith [dist_nonneg (x := p) (y := w)])
          (by linarith [abs_nonneg (planarCross (v - u) (w - u))])
      refine ⟨rest.inf' hne bd / 2, half_pos ((Finset.lt_inf'_iff hne).mpr hpos), fun w hw ↦ ?_⟩
      have hle : rest.inf' hne bd / 2 < bd w :=
        lt_of_lt_of_le (half_lt_self ((Finset.lt_inf'_iff hne).mpr hpos)) (Finset.inf'_le bd hw)
      rw [lt_div_iff₀ (by linarith [abs_nonneg (planarCross (v - u) (w - u))])] at hle
      nlinarith [le_abs_self (planarCross (v - u) (w - u)),
        half_pos ((Finset.lt_inf'_iff hne).mpr hpos)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun w hw ↦ False.elim (Finset.notMem_empty _ (hne ▸ hw))⟩
  rcases hε_ex with ⟨ε, hε, hrest⟩
  let p' : R2 := p + ε • rot90 (v - u)
  have hshift : ∀ w : R2, dist p' w ^ 2 - dist p' u ^ 2 =
      (dist p w ^ 2 - dist p u ^ 2) - 2 * ε * planarCross (v - u) (w - u) := fun w ↦ by
    simp only [p', r2_dist_sq, planarCross_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rot90_apply_zero, rot90_apply_one, PiLp.sub_apply]; ring
  have hR'_eq : dist p' v = dist p' u := by
    have h0 := hshift v; rw [hdu, hdv, planarCross_self] at h0
    have hsq : dist p' v ^ 2 = dist p' u ^ 2 := by linarith
    nlinarith [dist_nonneg (x := p') (y := v), dist_nonneg (x := p') (y := u)]
  have hR'_pos : 0 < dist p' u := by
    by_contra h; push Not at h
    exact huv ((dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm.trans
      (dist_eq_zero.mp (hR'_eq.symm ▸ le_antisymm h dist_nonneg)))
  refine isDelaunayEdge_iff.mpr
    ⟨hu, hv, huv, p', dist p' u, hR'_pos, rfl, hR'_eq, fun w hw hwu hwv ↦ ?_⟩
  have hsq : dist p' u ^ 2 < dist p' w ^ 2 := by
    have hs' := hshift w; rw [hdu] at hs'
    by_cases hwc : w ∈ contactSites ω p r
    · rw [(mem_contactSites.mp hwc).2, sub_self, zero_sub] at hs'
      nlinarith [hcross_c w hwc hwu hwv]
    · linarith [hrest w (Finset.mem_sdiff.mpr ⟨hw, hwc⟩)]
  nlinarith [dist_nonneg (x := p') (y := w), dist_nonneg (x := p') (y := u)]

private lemma eq_of_isLeftMergePinch_sym2_eq {ω : Finset R2} {r : ℝ} (hr : 0 < r)
    {p₁ p₂ u₁ v₁ u₂ v₂ : R2}
    (h₁ : IsLeftMergePinch ω r p₁ u₁ v₁) (h₂ : IsLeftMergePinch ω r p₂ u₂ v₂)
    (heq : s(u₁, v₁) = s(u₂, v₂)) : p₁ = p₂ := by
  have hsym : ∀ {u v p q : R2} {s : ℕ → ℝ},
      dist p u = r → dist p v = r → dist q u = r → dist q v = r → p ≠ q → p 0 ≤ q 0 →
      (∀ k, s k < q 0) → Tendsto s atTop (nhds (q 0)) →
      (∀ k, Disjoint (slice2D (Metric.closedBall u r) (s k))
        (slice2D (Metric.closedBall v r) (s k))) → False := by
    intro u v p q s hpu hpv hqu hqv hne hle hslt hs hdisj
    rcases lt_or_eq_of_le hle with hlt | heq0
    · obtain ⟨k, hk⟩ := (hs.eventually (Ioi_mem_nhds hlt)).exists
      let lam : ℝ := (s k - p 0) / (q 0 - p 0)
      have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hlt.le)
      have hlam1 : lam ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right (hslt k).le _)
      let z : R2 := (1 - lam) • p + lam • q
      have hz0 : z 0 = s k := by
        simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp only [lam]; field_simp [show q 0 - p 0 ≠ 0 by linarith]; ring
      have hpt : planarPt (s k) (z 1) = z := r2_ext hz0.symm rfl
      exact Set.disjoint_left.mp (hdisj k)
        (show planarPt (s k) (z 1) ∈ Metric.closedBall u r by
          rw [hpt]; exact convex_closedBall u r (Metric.mem_closedBall.mpr hpu.le)
            (Metric.mem_closedBall.mpr hqu.le) (sub_nonneg.mpr hlam1) hlam0 (by ring))
        (show planarPt (s k) (z 1) ∈ Metric.closedBall v r by
          rw [hpt]; exact convex_closedBall v r (Metric.mem_closedBall.mpr hpv.le)
            (Metric.mem_closedBall.mpr hqv.le) (sub_nonneg.mpr hlam1) hlam0 (by ring))
    · let m : R2 := (1 / 2 : ℝ) • (p + q)
      have hmid : ∀ w : R2, dist p w = r → dist q w = r → m ∈ Metric.ball w r := fun w hpw hqw ↦ by
        rw [Metric.mem_ball]
        have hpara : dist m w ^ 2 = (dist p w ^ 2 + dist q w ^ 2) / 2 - dist p q ^ 2 / 4 := by
          simp only [m, r2_dist_sq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
        rw [hpw, hqw] at hpara
        nlinarith [sq_pos_of_pos (dist_pos.mpr hne), dist_nonneg (x := m) (y := w)]
      have hmt : Tendsto (fun k ↦ planarPt (s k) (m 1)) atTop (nhds m) := by
        have hm0 : m 0 = q 0 := by
          simp only [m, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, heq0]; ring
        rw [← planarPt_eta m, hm0]
        exact (continuous_planarPt.tendsto (q 0, m 1)).comp
          (hs.prodMk_nhds (tendsto_const_nhds (x := m 1)))
      obtain ⟨k, hku, hkv⟩ := (hmt.eventually
        ((Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds
          ⟨hmid u hpu hqu, hmid v hpv hqv⟩)).exists
      exact Set.disjoint_left.mp (hdisj k) (Metric.ball_subset_closedBall hku)
        (Metric.ball_subset_closedBall hkv)
  have b1 := isLeftMergePinch_basic hr h₁; have b2 := isLeftMergePinch_basic hr h₂
  rcases h₁ with ⟨hu₁, hv₁, s₁, b₁, a₁, hs1lt, hs1, _, _, hba1, hbu1, hav1, hgap1⟩
  rcases h₂ with ⟨hu₂, hv₂, s₂, b₂, a₂, hs2lt, hs2, _, _, hba2, hbu2, hav2, hgap2⟩
  have hdisj1 := (isLeftMergePinch_slice_bounds hu₁ hv₁ hba1 hbu1 hav1 hgap1).2.2.1
  have hdisj2 := (isLeftMergePinch_slice_bounds hu₂ hv₂ hba2 hbu2 hav2 hgap2).2.2.1
  have hdu2 : dist p₂ u₁ = r ∧ dist p₂ v₁ = r ∧
      ∀ k, Disjoint (slice2D (Metric.closedBall u₁ r) (s₂ k))
        (slice2D (Metric.closedBall v₁ r) (s₂ k)) := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨b2.2.1, b2.2.2.1, hdisj2⟩
    · exact ⟨b2.2.2.1, b2.2.1, fun k ↦ (hdisj2 k).symm⟩
  by_contra hne
  rcases le_total (p₁ 0) (p₂ 0) with hle | hle
  · exact hsym b1.2.1 b1.2.2.1 hdu2.1 hdu2.2.1 hne hle hs2lt hs2 hdu2.2.2
  · exact hsym hdu2.1 hdu2.2.1 b1.2.1 b1.2.2.1 (Ne.symm hne) hle hs1lt hs1 hdisj1

end LeftMergePinch

/-! ### Section 2: Vertical-Sweep Downward Jumps and Main Kendall Bounds -/

section HadwigerEulerDiskUnionBound

/-- Empty disk union has `hadwigerEuler = 0`. -/
theorem hadwigerEuler_diskUnion_empty (r : ℝ) :
    hadwigerEuler (diskUnion r (∅ : Finset (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  rw [diskUnion_empty, hadwigerEuler_empty]

/-- For negative radius, `hadwigerEuler (diskUnion r ω) = 0`. -/
theorem hadwigerEuler_diskUnion_of_neg {r : ℝ} (hr : r < 0)
    (ω : Finset (EuclideanSpace ℝ (Fin 2))) : hadwigerEuler (diskUnion r ω) = 0 := by
  rw [diskUnion_of_neg hr, hadwigerEuler_empty]

/-- At radius `0`, `hadwigerEuler (diskUnion 0 ω) = ω.card`. -/
theorem hadwigerEuler_diskUnion_zero (ω : Finset (EuclideanSpace ℝ (Fin 2))) :
    hadwigerEuler (diskUnion 0 ω) = (ω.card : ℤ) := by
  classical
  rw [diskUnion_zero]
  induction ω using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.coe_insert, Set.insert_eq, Finset.card_insert_of_notMem hx]
    have hs_ring : IsConvexRing2D (s : Set R2) := by
      rw [← diskUnion_zero s, diskUnion_def]; exact isConvexRing2D_biUnion_closedBall s 0
    rw [hadwigerEuler_union_of_disjoint (isConvexRing_singleton x) hs_ring
      (Set.disjoint_singleton_left.mpr (by simpa using hx)), hadwigerEuler_singleton, ih]
    push_cast; ring

/-- For `0 ≤ r`, a single closed disk has `hadwigerEuler = 1`. -/
theorem hadwigerEuler_diskUnion_singleton {r : ℝ} (hr : 0 ≤ r) (c : EuclideanSpace ℝ (Fin 2)) :
    hadwigerEuler (diskUnion r ({c} : Finset (EuclideanSpace ℝ (Fin 2)))) = 1 := by
  rw [diskUnion_singleton, hadwigerEuler_closedBall c hr]

/-- Upper bound: `hadwigerEuler (diskUnion r ω) ≤ ω.card` for all `r : ℝ` and finite `ω ⊂ ℝ²`. -/
theorem hadwigerEuler_diskUnion_le (r : ℝ) (ω : Finset (EuclideanSpace ℝ (Fin 2))) :
    hadwigerEuler (diskUnion r ω) ≤ (ω.card : ℤ) := by
  rw [diskUnion_def]; exact hadwigerEuler_biUnion_closedBall_le_card ω r

private lemma mem_jumpSupport_left_endpoint {S : Set ℝ} (hS : IsConvexRing1D S)
    {y : ℝ} (hy : y ∈ S) :
    sInf (connectedComponentIn S y) ∈
      Function.support (leftJump (S.indicator (fun _ ↦ (1 : ℤ)))) ∧
      sInf (connectedComponentIn S y) ∈ connectedComponentIn S y := by
  have hM_cp : IsCompact (connectedComponentIn S y) := hS.isCompact.of_isClosed_subset
    (closure_subset_iff_isClosed.mp <|
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hy))
        (closure_minimal (connectedComponentIn_subset S y) hS.isClosed))
    (connectedComponentIn_subset S y)
  set a := sInf (connectedComponentIn S y)
  have haM : a ∈ connectedComponentIn S y := hM_cp.sInf_mem ⟨y, mem_connectedComponentIn hy⟩
  have haS : a ∈ S := connectedComponentIn_subset S y haM
  obtain ⟨c, δ, hδ, hδf⟩ := (hasFiniteLeftJumps_indicator_of_isConvexRing1D hS).1 a
  have hc0 : c = 0 := by
    by_contra hne0
    have hsub : Set.Ioc (a - δ) a ⊆ S := fun s ⟨h1, h2⟩ ↦ by
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact haS
      · by_contra hsn; have := hδf s ⟨h1, hlt⟩; rw [Set.indicator_of_notMem hsn] at this
        exact hne0 this.symm
    have hmem : a - δ / 2 ∈ connectedComponentIn S y := by
      rw [connectedComponentIn_eq haM]
      exact (isPreconnected_Ioc.subset_connectedComponentIn ⟨by linarith, le_rfl⟩ hsub)
        ⟨by linarith, by linarith⟩
    linarith [csInf_le hM_cp.bddBelow hmem]
  exact ⟨by
    have hll : HasLeftLim (S.indicator (fun _ ↦ (1 : ℤ))) a 0 :=
      ⟨δ, hδ, fun s hs ↦ by rw [hδf s hs, hc0]⟩
    simp [Function.mem_support, leftJump_def, hll.leftLim_eq, haS], haM⟩

private lemma slice_interval_decomposition {S : Set ℝ} (hS : IsConvexRing1D S) {n : ℕ}
    (hn : eulerChar1D S = (n : ℤ)) :
    ∃ (l r : Fin n → ℝ),
      (∀ j, l j ∈ S ∧ r j ∈ S ∧ l j ≤ r j ∧
        connectedComponentIn S (l j) = Set.Icc (l j) (r j)) ∧
      (∀ j : Fin n, ∀ hj : j.1 + 1 < n,
        r j < l ⟨j.1 + 1, hj⟩ ∧ Disjoint (Set.Ioo (r j) (l ⟨j.1 + 1, hj⟩)) S) := by
  classical
  have hfin := (hasFiniteLeftJumps_indicator_of_isConvexRing1D hS).2
  set J : Finset ℝ := hfin.toFinset
  have hJ_card : J.card = n := by
    have h1 := eulerChar1D_eq_ncard_jumpSupport hS
    rw [hn, ← hfin.coe_toFinset, Set.ncard_coe_finset] at h1; exact_mod_cast h1.symm
  let emb : Fin n ↪o ℝ := J.orderEmbOfFin hJ_card
  let l : Fin n → ℝ := fun j ↦ emb j
  let r : Fin n → ℝ := fun j ↦ sSup (connectedComponentIn S (l j))
  have hl_gap : ∀ j, l j ∈ S ∧ ∃ δ > 0, ∀ u ∈ Set.Ioo (l j - δ) (l j), u ∉ S := fun j ↦ by
    have hsup := hfin.mem_toFinset.mp (J.orderEmbOfFin_mem hJ_card j)
    have h1 := (leftJump_indicator_mem_zero_one_of_isClosed hS.isClosed (l j)).resolve_left hsup
    obtain ⟨c, hc⟩ := (hasFiniteLeftJumps_indicator_of_isConvexRing1D hS).1 (l j)
    rw [leftJump_def, hc.leftLim_eq] at h1; rcases hc with ⟨δ, hδ, hδf⟩
    have hlj : l j ∈ S := by
      by_contra hnot; have hcs := hδf (l j - δ / 2) ⟨by linarith, by linarith⟩
      have h0 : S.indicator (fun _ ↦ (1 : ℤ)) (l j) = 0 := Set.indicator_of_notMem hnot _
      by_cases hm : l j - δ / 2 ∈ S <;> simp [hm] at hcs <;> omega
    have hc0 : c = 0 := by rw [Set.indicator_of_mem hlj] at h1; omega
    exact ⟨hlj, δ, hδ, fun u hu hum ↦ by
      have := hδf u hu; rw [Set.indicator_of_mem hum, hc0] at this; norm_num at this⟩
  have hcomp : ∀ j, l j ∈ S ∧ r j ∈ S ∧ l j ≤ r j ∧
      connectedComponentIn S (l j) = Set.Icc (l j) (r j) := fun j ↦ by
    obtain ⟨hlS, δ, hδ, hgap⟩ := hl_gap j
    have hM_cp : IsCompact (connectedComponentIn S (l j)) := hS.isCompact.of_isClosed_subset
      (closure_subset_iff_isClosed.mp <|
        isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
          (subset_closure (mem_connectedComponentIn hlS))
          (closure_minimal (connectedComponentIn_subset S (l j)) hS.isClosed))
      (connectedComponentIn_subset S (l j))
    have hrM : r j ∈ connectedComponentIn S (l j) :=
      hM_cp.sSup_mem ⟨l j, mem_connectedComponentIn hlS⟩
    have hle_x : ∀ x ∈ connectedComponentIn S (l j), l j ≤ x := fun x hx ↦ by
      by_contra hlt; push Not at hlt
      let m := (max x (l j - δ / 2) + l j) / 2
      have hm_lt : max x (l j - δ / 2) < l j := max_lt hlt (by linarith)
      exact hgap m ⟨by dsimp only [m]; linarith [le_max_right x (l j - δ / 2)],
        by dsimp only [m]; linarith⟩ (connectedComponentIn_subset S _ <|
          isPreconnected_connectedComponentIn.ordConnected.out hx (mem_connectedComponentIn hlS)
            ⟨by dsimp only [m]; linarith [le_max_left x (l j - δ / 2)],
             by dsimp only [m]; linarith⟩)
    exact ⟨hlS, connectedComponentIn_subset S _ hrM,
      le_csSup hM_cp.bddAbove (mem_connectedComponentIn hlS),
      Set.Subset.antisymm (fun x hx ↦ ⟨hle_x x hx, le_csSup hM_cp.bddAbove hx⟩)
        (fun x hx ↦ isPreconnected_connectedComponentIn.ordConnected.out
          (mem_connectedComponentIn hlS) hrM hx)⟩
  refine ⟨l, r, hcomp, fun j hj ↦ ?_⟩
  let j' : Fin n := ⟨j.1 + 1, hj⟩
  have hlt_ll : l j < l j' := emb.strictMono (by simp [j', Fin.lt_def])
  have hrl : r j < l j' := by
    by_contra hge; push Not at hge
    obtain ⟨_, δ, hδ, hgap⟩ := hl_gap j'
    let m := (max (l j) (l j' - δ / 2) + l j') / 2
    have hm_lt : max (l j) (l j' - δ / 2) < l j' := max_lt hlt_ll (by linarith)
    have hmem : l j' ∈ connectedComponentIn S (l j) := by
      rw [(hcomp j).2.2.2]; exact ⟨hlt_ll.le, hge⟩
    exact hgap m ⟨by dsimp only [m]; linarith [le_max_right (l j) (l j' - δ / 2)],
      by dsimp only [m]; linarith⟩ (connectedComponentIn_subset S _ <|
        isPreconnected_connectedComponentIn.ordConnected.out
          (mem_connectedComponentIn (hcomp j).1) hmem
          ⟨by dsimp only [m]; linarith [le_max_left (l j) (l j' - δ / 2)],
            by dsimp only [m]; linarith⟩)
  refine ⟨hrl, Set.disjoint_left.mpr fun y ⟨hy1, hy2⟩ hyS ↦ ?_⟩
  obtain ⟨ha_supp, haM⟩ := mem_jumpSupport_left_endpoint hS hyS
  set a := sInf (connectedComponentIn S y)
  obtain ⟨k, hk⟩ : ∃ k : Fin n, emb k = a := by
    rw [show (∃ k, emb k = a) ↔ a ∈ Set.range emb from Iff.rfl, Finset.range_orderEmbOfFin]
    exact hfin.mem_toFinset.mpr ha_supp
  have hM_cp : IsCompact (connectedComponentIn S y) := hS.isCompact.of_isClosed_subset
    (closure_subset_iff_isClosed.mp <|
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hyS))
        (closure_minimal (connectedComponentIn_subset S y) hS.isClosed))
    (connectedComponentIn_subset S y)
  have hay : a ≤ y := csInf_le hM_cp.bddBelow (mem_connectedComponentIn hyS)
  have hk_lt : k < j' := emb.lt_iff_lt.mp (lt_of_le_of_lt (hk.symm ▸ hay) hy2)
  have hk_le : k ≤ j := by simp only [Fin.le_def, Fin.lt_def, j'] at hk_lt ⊢; omega
  have hlj_in : l j ∈ connectedComponentIn S y :=
    isPreconnected_connectedComponentIn.ordConnected.out haM (mem_connectedComponentIn hyS)
      ⟨hk ▸ emb.monotone hk_le, (hcomp j).2.2.1.trans hy1.le⟩
  have hy_in : y ∈ Set.Icc (l j) (r j) := by
    rw [← (hcomp j).2.2.2, (connectedComponentIn_eq hlj_in).symm]
    exact mem_connectedComponentIn hyS
  linarith [hy_in.2]

private lemma exists_const_subseq_of_finset {α : Type*} (s : Finset α) (f : ℕ → α)
    (hf : ∀ k, f k ∈ s) : ∃ a ∈ s, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, f (ψ n) = a := by
  have hinf : ∃ a ∈ s, {k : ℕ | f k = a}.Infinite := by
    by_contra hall; push Not at hall
    exact Set.infinite_univ ((s.finite_toSet.biUnion fun a ha ↦ hall a ha).subset
      fun k _ ↦ Set.mem_iUnion₂.mpr ⟨f k, hf k, rfl⟩)
  rcases hinf with ⟨a, ha, hset⟩
  let hsub : ℕ → ℕ := Nat.rec (sInf {k : ℕ | f k = a}) fun _ prev ↦
    sInf {k : ℕ | f k = a ∧ prev < k}
  have hspec : ∀ n, f (hsub n) = a ∧ ∀ m < n, hsub m < hsub n := by
    intro n
    have hinf_above : ∀ N : ℕ, {k : ℕ | f k = a ∧ N < k}.Nonempty := fun N ↦ by
      rcases (hset.sdiff (Set.finite_le_nat N)).nonempty with ⟨k, hk1, hk2⟩
      exact ⟨k, hk1, Nat.lt_of_not_le hk2⟩
    induction n with
    | zero =>
      have hm : f (sInf {k : ℕ | f k = a}) = a := Nat.sInf_mem hset.nonempty
      exact ⟨hm, fun _ hm0 ↦ False.elim (Nat.not_lt_zero _ hm0)⟩
    | succ n ih =>
      have hm : f (sInf {k : ℕ | f k = a ∧ hsub n < k}) = a ∧
          hsub n < sInf {k : ℕ | f k = a ∧ hsub n < k} :=
        Nat.sInf_mem (hinf_above (hsub n))
      refine ⟨hm.1, fun m hmlt ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmlt with hm_lt | rfl
      · exact (ih.2 m hm_lt).trans hm.2
      · exact hm.2
  exact ⟨a, ha, hsub, strictMono_nat_of_lt_succ fun n ↦ (hspec (n + 1)).2 n (Nat.lt_succ_self n),
    fun n ↦ (hspec n).1⟩

private lemma exists_gap_not_mem_diskUnion_slice {ω : Finset R2} {r t a b : ℝ} (hlt : a < b)
    {s rSeq lSeq : ℕ → ℝ} (hs : Tendsto s atTop (nhds t))
    (hrSeq : Tendsto rSeq atTop (nhds a)) (hlSeq : Tendsto lSeq atTop (nhds b))
    (hgap : ∀ k, Disjoint (Set.Ioo (rSeq k) (lSeq k)) (slice2D (diskUnion r ω) (s k))) :
    ∃ yg ∈ Set.Ioo a b, yg ∉ slice2D (diskUnion r ω) t := by
  have hfin : (Set.Ioo a b ∩ slice2D (diskUnion r ω) t).Finite := by
    have hsub : Set.Ioo a b ∩ slice2D (diskUnion r ω) t ⊆
        ⋃ w ∈ ω, {y : ℝ | dist (planarPt t y) w = r} := fun y ⟨hy_ioo, hy_K⟩ ↦ by
      rcases mem_diskUnion.mp hy_K with ⟨w, hw, hdw⟩
      refine Set.mem_iUnion₂.mpr ⟨w, hw, le_antisymm hdw ?_⟩
      by_contra hlt_d; push Not at hlt_d
      have hpt : Tendsto (fun k ↦ planarPt (s k) y) atTop (nhds (planarPt t y)) :=
        (continuous_planarPt.tendsto (t, y)).comp (hs.prodMk_nhds tendsto_const_nhds)
      rcases ((hpt.eventually (Metric.isOpen_ball.mem_nhds hlt_d)).and
        ((hrSeq.eventually (Iio_mem_nhds hy_ioo.1)).and
          (hlSeq.eventually (Ioi_mem_nhds hy_ioo.2)))).exists with ⟨k, hball, hlo, hhi⟩
      exact Set.disjoint_left.mp (hgap k) ⟨hlo, hhi⟩ (mem_diskUnion.mpr ⟨w, hw, hball.le⟩)
    refine (ω.finite_toSet.biUnion fun w _ ↦ ?_).subset hsub
    refine ((Set.finite_singleton (w 1 + Real.sqrt (r ^ 2 - (t - w 0) ^ 2))).union
      (Set.finite_singleton (w 1 - Real.sqrt (r ^ 2 - (t - w 0) ^ 2)))).subset fun y hy ↦ ?_
    have hsq : (y - w 1) ^ 2 = r ^ 2 - (t - w 0) ^ 2 := by
      have : dist (planarPt t y) w ^ 2 = r ^ 2 := by rw [hy]
      rw [r2_dist_sq] at this; simp only [planarPt_apply_zero, planarPt_apply_one] at this; linarith
    have hrt : Real.sqrt (r ^ 2 - (t - w 0) ^ 2) ^ 2 = (y - w 1) ^ 2 := by
      rw [Real.sq_sqrt (hsq ▸ sq_nonneg (y - w 1)), hsq]
    rcases mul_eq_zero.mp (show (y - (w 1 + Real.sqrt (r ^ 2 - (t - w 0) ^ 2))) *
        (y - (w 1 - Real.sqrt (r ^ 2 - (t - w 0) ^ 2))) = 0 by linarith) with h | h <;>
      simp [sub_eq_zero.mp h]
  obtain ⟨yg, hy_ioo, hy_not⟩ := ((Set.Ioo_infinite hlt).sdiff hfin).nonempty
  exact ⟨yg, hy_ioo, fun hyK ↦ hy_not ⟨hy_ioo, hyK⟩⟩

private lemma exists_pinch_finset_at {ω : Finset R2} {r : ℝ} (hr : 0 < r) (t : ℝ)
    (hneg : leftJump (sliceEuler (diskUnion r ω)) t < 0) :
    ∃ P : Finset (Sym2 R2), P ⊆ delaunayEdges ω ∧
      (∀ e ∈ P, ∃ (y₀ : ℝ) (u v : R2), e = s(u, v) ∧
        IsLeftMergePinch ω r (planarPt t y₀) u v) ∧
      (-leftJump (sliceEuler (diskUnion r ω)) t : ℤ) ≤ (P.card : ℤ) := by
  classical
  set K := diskUnion r ω
  have hK : IsConvexRing2D K := by
    change IsConvexRing2D (diskUnion r ω); rw [diskUnion_def]
    exact isConvexRing2D_biUnion_closedBall ω r
  obtain ⟨c_int, hc⟩ := (hasFiniteLeftJumps_sliceEuler hK).1 t
  have hc_lim : Function.leftLim (sliceEuler K) t = c_int := hc.leftLim_eq
  rw [leftJump_def, hc_lim] at hneg
  rcases hc with ⟨δ, hδ, hδf⟩
  set sSeq : ℕ → ℝ := fun n ↦ t - δ / ((n : ℝ) + 2)
  have hs_mem : ∀ n : ℕ, sSeq n ∈ Set.Ioo (t - δ) t := fun n ↦ by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hdiv : δ / ((n : ℝ) + 2) < δ :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by nlinarith)
    exact ⟨by dsimp only [sSeq]; linarith, by
      dsimp only [sSeq]; linarith [div_pos hδ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩
  have hs_tend : Tendsto sSeq atTop (nhds t) := by
    simpa [sSeq] using (tendsto_const_nhds (x := t)).sub
      ((tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 2))
  have hc_nn : 0 ≤ c_int := by
    rw [← hδf (sSeq 0) (hs_mem 0), sliceEuler_def]
    exact eulerChar1D_nonneg (isConvexRing1D_slice2D hK (sSeq 0))
  set c : ℕ := c_int.toNat
  have hc_eq : (c : ℤ) = c_int := Int.toNat_of_nonneg hc_nn
  have ht_nn : 0 ≤ sliceEuler K t := eulerChar1D_nonneg (isConvexRing1D_slice2D hK t)
  have hc_pos : 1 ≤ c := by omega
  choose lSeq rSeq hl_prop hgap_prop using fun n : ℕ ↦
    slice_interval_decomposition (isConvexRing1D_slice2D hK (sSeq n)) (by
      rw [← sliceEuler_def, hδf (sSeq n) (hs_mem n), hc_eq])
  obtain ⟨M, hM⟩ := (isBounded_diskUnion r ω).subset_closedBall (0 : R2)
  set B : ℝ := max M 1
  have hy_bdd : ∀ (n : ℕ) (y : ℝ), y ∈ slice2D K (sSeq n) → y ∈ Set.Icc (-B) B := fun n y hy ↦ by
    have hd : dist (planarPt (sSeq n) y) 0 ≤ M := Metric.mem_closedBall.mp (hM hy)
    have hsq : y ^ 2 ≤ M ^ 2 := by
      have : dist (planarPt (sSeq n) y) 0 ^ 2 ≤ M ^ 2 := by
        nlinarith [dist_nonneg (x := planarPt (sSeq n) y) (y := (0 : R2))]
      rw [r2_dist_sq] at this; simp only [planarPt_apply_zero, planarPt_apply_one,
        PiLp.zero_apply, sub_zero] at this; nlinarith [sq_nonneg (sSeq n)]
    have habs : |y| ≤ |M| := by rw [← sq_le_sq]; exact hsq
    rw [abs_of_nonneg (le_trans dist_nonneg hd)] at habs
    exact abs_le.mp (habs.trans (le_max_left M 1))
  rcases (isCompact_univ_pi fun _ : Fin c ↦ isCompact_Icc.prod isCompact_Icc).tendsto_subseq
      (x := fun n j ↦ (lSeq n j, rSeq n j)) (fun n j _ ↦
        ⟨hy_bdd n _ (hl_prop n j).1, hy_bdd n _ (hl_prop n j).2.1⟩) with
    ⟨lim, -, φ, hφ_mono, hφ_lim⟩
  let L : Fin c → ℝ := fun j ↦ (lim j).1; let R : Fin c → ℝ := fun j ↦ (lim j).2
  have hL_lim : ∀ j, Tendsto (fun k ↦ lSeq (φ k) j) atTop (nhds (L j)) := fun j ↦
    (continuous_fst.tendsto (lim j)).comp ((tendsto_pi_nhds.mp hφ_lim) j)
  have hR_lim : ∀ j, Tendsto (fun k ↦ rSeq (φ k) j) atTop (nhds (R j)) := fun j ↦
    (continuous_snd.tendsto (lim j)).comp ((tendsto_pi_nhds.mp hφ_lim) j)
  have hs_sub : Tendsto (fun k ↦ sSeq (φ k)) atTop (nhds t) := hs_tend.comp hφ_mono.tendsto_atTop
  have hL_le_R : ∀ j, L j ≤ R j := fun j ↦
    le_of_tendsto_of_tendsto (hL_lim j) (hR_lim j)
      (Eventually.of_forall fun k ↦ (hl_prop (φ k) j).2.2.1)
  have hR_le_L : ∀ (j : Fin c) (hj : j.1 + 1 < c), R j ≤ L ⟨j.1 + 1, hj⟩ := fun j hj ↦
    le_of_tendsto_of_tendsto (hR_lim j) (hL_lim ⟨j.1 + 1, hj⟩)
      (Eventually.of_forall fun k ↦ (hgap_prop (φ k) j hj).1.le)
  have hL_in_St : ∀ j, L j ∈ slice2D K t := fun j ↦
    (isClosed_diskUnion r ω).mem_of_tendsto
      ((continuous_planarPt.tendsto (t, L j)).comp (hs_sub.prodMk_nhds (hL_lim j)))
      (Eventually.of_forall fun k ↦ (hl_prop (φ k) j).1)
  have hmono_LR : ∀ i j : Fin c, i ≤ j → L i ≤ L j ∧ R i ≤ R j := by
    intro i j hij
    induction hdiff : j.1 - i.1 generalizing i j with
    | zero =>
      have : i = j := Fin.ext (by have := Fin.le_def.mp hij; omega)
      subst this; exact ⟨le_rfl, le_rfl⟩
    | succ d ih =>
      have hlt : i.1 < j.1 := by have := Fin.le_def.mp hij; omega
      let i' : Fin c := ⟨i.1 + 1, by omega⟩
      have h2 := ih i' j (by simp only [Fin.le_def, i']; omega) (by dsimp only [i']; omega)
      exact ⟨(hL_le_R i).trans ((hR_le_L i i'.2).trans h2.1),
        (hR_le_L i i'.2).trans ((hL_le_R i').trans h2.2)⟩
  set S_open : Finset (Fin (c - 1)) :=
    Finset.univ.filter fun j ↦ R ⟨j.1, by omega⟩ < L ⟨j.1 + 1, by omega⟩
  set S_pinch : Finset (Fin (c - 1)) :=
    Finset.univ.filter fun j ↦ ¬ (R ⟨j.1, by omega⟩ < L ⟨j.1 + 1, by omega⟩)
  have hsplit : S_open.card + S_pinch.card = c - 1 := by
    simpa [S_open, S_pinch] using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (c - 1)))) fun j ↦ R ⟨j.1, by omega⟩ < L ⟨j.1 + 1, by omega⟩)
  have hcomp_bound : (1 + S_open.card : ℤ) ≤ sliceEuler K t := by
    set St := slice2D K t; have hSt : IsConvexRing1D St := isConvexRing1D_slice2D hK t
    rw [sliceEuler_def, eulerChar1D_eq_ncard_connectedComponents hSt]
    set Comps : Set (Set ℝ) := {M : Set ℝ | ∃ x ∈ St, M = connectedComponentIn St x}
    have hCf : Comps.Finite := ((hasFiniteLeftJumps_indicator_of_isConvexRing1D hSt).2.image
      (fun a ↦ connectedComponentIn St a)).subset fun M ⟨x, hx, hM⟩ ↦
        let ⟨hs, hm⟩ := mem_jumpSupport_left_endpoint hSt hx
        ⟨sInf (connectedComponentIn St x), hs, hM ▸ (connectedComponentIn_eq hm).symm⟩
    set idx : Finset (Fin c) := insert ⟨0, by omega⟩ (S_open.image fun j ↦ ⟨j.1 + 1, by omega⟩)
    have hidx : idx.card = 1 + S_open.card := by
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_image_of_injective _ fun j₁ j₂ h ↦ Fin.ext (by
          have := congrArg Fin.val h; dsimp only at this; omega)]; omega
    have hinj : Set.InjOn (fun j : Fin c ↦ connectedComponentIn St (L j)) (idx : Set (Fin c)) := by
      have habs : ∀ {a b : Fin c}, b ∈ idx → a < b →
          connectedComponentIn St (L a) = connectedComponentIn St (L b) → False := by
        intro a b hb hab heqc
        have hb0 : b ≠ ⟨0, by omega⟩ := fun h ↦ by
          have := Fin.lt_def.mp hab; rw [h] at this; exact Nat.not_lt_zero _ this
        rcases Finset.mem_image.mp ((Finset.mem_insert.mp hb).resolve_left hb0) with ⟨j, hj, hjb⟩
        have hjb_val : b.1 = j.1 + 1 := congrArg Fin.val hjb.symm
        obtain ⟨yg, ⟨hy1, hy2⟩, hynot⟩ := exists_gap_not_mem_diskUnion_slice
          (Finset.mem_filter.mp hj).2 hs_sub (hR_lim ⟨j.1, by omega⟩) (hL_lim ⟨j.1 + 1, by omega⟩)
          (fun k ↦ (hgap_prop (φ k) ⟨j.1, by omega⟩ (by change j.1 + 1 < c; omega)).2)
        have ha_le : a ≤ ⟨j.1, by omega⟩ := by
          have : a.1 < b.1 := Fin.lt_def.mp hab
          simp only [Fin.le_def]; omega
        have hLb_eq : L b = L ⟨j.1 + 1, by omega⟩ := congrArg L hjb.symm
        exact hynot (connectedComponentIn_subset St _ <|
          isPreconnected_connectedComponentIn.ordConnected.out
            (heqc ▸ mem_connectedComponentIn (hL_in_St a)) (mem_connectedComponentIn (hL_in_St b))
            ⟨((hmono_LR a ⟨j.1, by omega⟩ ha_le).1.trans (hL_le_R _)).trans hy1.le,
             hLb_eq ▸ hy2.le⟩)
      intro a _ b hb heqc; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact habs hb hlt heqc
      · exact habs (by assumption) hlt heqc.symm
    have hle : 1 + S_open.card ≤ Comps.ncard := by
      rw [← hidx, ← hCf.coe_toFinset, Set.ncard_coe_finset]
      exact Finset.card_le_card_of_injOn _
        (fun j _ ↦ hCf.mem_toFinset.mpr ⟨L j, hL_in_St j, rfl⟩) hinj
    exact_mod_cast hle
  have hpinch_all : ∀ j : Fin (c - 1), ∃ u v : R2, j ∈ S_pinch →
      IsLeftMergePinch ω r (planarPt t (R ⟨j.1, by omega⟩)) u v ∧
      s(u, v) ∈ delaunayEdges ω ∧ v 1 ≤ R ⟨j.1 + 1, by omega⟩ := fun j ↦ by
    by_cases hj : j ∈ S_pinch
    · have hj1 : j.1 < c := by omega
      have hj2 : j.1 + 1 < c := by omega
      have heq_y : R ⟨j.1, hj1⟩ = L ⟨j.1 + 1, hj2⟩ :=
        le_antisymm (hR_le_L ⟨j.1, hj1⟩ hj2) (not_lt.mp (Finset.mem_filter.mp hj).2)
      have hhit : ∀ k : ℕ, ∃ uv ∈ ω ×ˢ ω,
          rSeq (φ k) ⟨j.1, hj1⟩ ∈ slice2D (Metric.closedBall uv.1 r) (sSeq (φ k)) ∧
          lSeq (φ k) ⟨j.1 + 1, hj2⟩ ∈ slice2D (Metric.closedBall uv.2 r) (sSeq (φ k)) := fun k ↦ by
        rcases mem_diskUnion.mp (hl_prop (φ k) ⟨j.1, hj1⟩).2.1 with ⟨u, hu, hdu⟩
        rcases mem_diskUnion.mp (hl_prop (φ k) ⟨j.1 + 1, hj2⟩).1 with ⟨v, hv, hdv⟩
        exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, hdu, hdv⟩
      choose uv huv_mem huv_r huv_l using hhit
      rcases exists_const_subseq_of_finset (ω ×ˢ ω) uv huv_mem with ⟨⟨u, v⟩, huv_in, ψ, hψm, hψe⟩
      rcases Finset.mem_product.mp huv_in with ⟨huω, hvω⟩
      have hL_ψ : Tendsto (fun n ↦ lSeq (φ (ψ n)) ⟨j.1 + 1, hj2⟩) atTop
          (nhds (R ⟨j.1, hj1⟩)) := by
        rw [heq_y]; exact (hL_lim ⟨j.1 + 1, hj2⟩).comp hψm.tendsto_atTop
      have hp : IsLeftMergePinch ω r (planarPt t (R ⟨j.1, hj1⟩)) u v :=
        ⟨huω, hvω, fun n ↦ sSeq (φ (ψ n)), fun n ↦ rSeq (φ (ψ n)) ⟨j.1, hj1⟩,
         fun n ↦ lSeq (φ (ψ n)) ⟨j.1 + 1, hj2⟩, fun n ↦ (hs_mem (φ (ψ n))).2,
         hs_sub.comp hψm.tendsto_atTop, (hR_lim ⟨j.1, hj1⟩).comp hψm.tendsto_atTop, hL_ψ,
         fun n ↦ (hgap_prop (φ (ψ n)) ⟨j.1, hj1⟩ hj2).1,
         fun n ↦ by simpa [hψe n] using huv_r (ψ n),
         fun n ↦ by simpa [hψe n] using huv_l (ψ n),
         fun n ↦ (hgap_prop (φ (ψ n)) ⟨j.1, hj1⟩ hj2).2⟩
      have hv_le : v 1 ≤ R ⟨j.1 + 1, hj2⟩ := ge_of_tendsto
        ((hR_lim ⟨j.1 + 1, hj2⟩).comp hψm.tendsto_atTop) (Eventually.of_forall fun n ↦ by
          have hln : lSeq (φ (ψ n)) ⟨j.1 + 1, hj2⟩ ∈
              slice2D (Metric.closedBall v r) (sSeq (φ (ψ n))) := by
            simpa [hψe n] using huv_l (ψ n)
          have hsub : slice2D (Metric.closedBall v r) (sSeq (φ (ψ n))) ⊆
              connectedComponentIn (slice2D K (sSeq (φ (ψ n))))
                (lSeq (φ (ψ n)) ⟨j.1 + 1, hj2⟩) :=
            (convex_slice2D (convex_closedBall v r) _).isPreconnected.subset_connectedComponentIn
              hln (fun y hy ↦ mem_diskUnion.mpr ⟨v, hvω, hy⟩)
          rw [(hl_prop (φ (ψ n)) ⟨j.1 + 1, hj2⟩).2.2.2] at hsub
          exact (hsub (circle_center_mem_slice2D hln)).2)
      exact ⟨u, v, fun _ ↦ ⟨hp, mk_mem_delaunayEdges_iff.mpr (isLeftMergePinch_delaunay hr hp),
        hv_le⟩⟩
    · exact ⟨0, 0, fun h ↦ absurd h hj⟩
  choose uFn vFn huv_fn using hpinch_all
  let edgeFn : Fin (c - 1) → Sym2 R2 := fun j ↦ s(uFn j, vFn j)
  have hedge_inj : Set.InjOn edgeFn (S_pinch : Set (Fin (c - 1))) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    have hReq : R ⟨j₁.1, by omega⟩ = R ⟨j₂.1, by omega⟩ := congrArg (fun q : R2 ↦ q 1)
      (eq_of_isLeftMergePinch_sym2_eq hr (huv_fn j₁ hj₁).1 (huv_fn j₂ hj₂).1 heq)
    have habs : ∀ {a b : Fin (c - 1)}, a ∈ S_pinch → a < b →
        R ⟨a.1, by omega⟩ = R ⟨b.1, by omega⟩ → False := fun {a b} ha hlt hRab ↦ by
      have hv_gt : R ⟨a.1, by omega⟩ < (vFn a) 1 :=
        (isLeftMergePinch_basic hr (huv_fn a ha).1).2.2.2.2.2.1
      have hRm := (hmono_LR ⟨a.1 + 1, by omega⟩ ⟨b.1, by omega⟩
        (by simp only [Fin.le_def]; exact Nat.succ_le_of_lt hlt)).2
      linarith [(huv_fn a ha).2.2]
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact habs hj₁ hlt hReq
    · exact habs hj₂ hlt hReq.symm
  refine ⟨S_pinch.image edgeFn, fun e he ↦ ?_, fun e he ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩; exact (huv_fn j hj).2.1
  · rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
    exact ⟨R ⟨j.1, by omega⟩, uFn j, vFn j, rfl, (huv_fn j hj).1⟩
  · rw [Finset.card_image_of_injOn hedge_inj, leftJump_def, hc_lim, ← hc_eq]; omega

/-- **Delaunay lower bound for Hadwiger's Euler characteristic**: for all `r : ℝ` and finite
`ω ⊂ ℝ²`, `-((delaunayEdges ω).card : ℤ) ≤ hadwigerEuler (diskUnion r ω)`. -/
theorem neg_card_delaunayEdges_le_hadwigerEuler_diskUnion (r : ℝ)
    (ω : Finset (EuclideanSpace ℝ (Fin 2))) :
    -((delaunayEdges ω).card : ℤ) ≤ hadwigerEuler (diskUnion r ω) := by
  classical
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [hadwigerEuler_diskUnion_of_neg hr]; linarith [Int.natCast_nonneg (delaunayEdges ω).card]
  · rw [hadwigerEuler_diskUnion_zero]
    linarith [Int.natCast_nonneg ω.card, Int.natCast_nonneg (delaunayEdges ω).card]
  · set K := diskUnion r ω
    have hK : IsConvexRing2D K := by
      change IsConvexRing2D (diskUnion r ω); rw [diskUnion_def]
      exact isConvexRing2D_biUnion_closedBall ω r
    have hfin := (hasFiniteLeftJumps_sliceEuler hK).2
    set T : Finset ℝ := hfin.toFinset
    set Tneg : Finset ℝ := T.filter fun t ↦ leftJump (sliceEuler K) t < 0
    have hsum_ge : ∑ t ∈ Tneg, leftJump (sliceEuler K) t ≤ hadwigerEuler K := by
      rw [hadwigerEuler_def, leftJumpSum_def, finsum_eq_sum _ hfin,
        ← Finset.sum_sdiff (Finset.filter_subset (fun t ↦ leftJump (sliceEuler K) t < 0) T)]
      have hnn : 0 ≤ ∑ t ∈ T \ Tneg, leftJump (sliceEuler K) t :=
        Finset.sum_nonneg fun t ht ↦ by
          rcases Finset.mem_sdiff.mp ht with ⟨htT, htnot⟩
          by_contra hlt; push Not at hlt; exact htnot (Finset.mem_filter.mpr ⟨htT, hlt⟩)
      linarith
    choose P hP using fun t : ℝ ↦ show ∃ P : Finset (Sym2 R2), t ∈ Tneg → P ⊆ delaunayEdges ω ∧
        (∀ e ∈ P, ∃ (y₀ : ℝ) (u v : R2), e = s(u, v) ∧
          IsLeftMergePinch ω r (planarPt t y₀) u v) ∧
        (-leftJump (sliceEuler K) t : ℤ) ≤ (P.card : ℤ) from
      if ht : t ∈ Tneg then let ⟨P, h⟩ := exists_pinch_finset_at hr t (Finset.mem_filter.mp ht).2
        ⟨P, fun _ ↦ h⟩
      else ⟨∅, fun h ↦ absurd h ht⟩
    have hdisj : Set.PairwiseDisjoint (Tneg : Set ℝ) P := fun t₁ ht₁ t₂ ht₂ hne ↦
      Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
        rcases (hP t₁ ht₁).2.1 e he₁ with ⟨y₁, u₁, v₁, rfl, hp₁⟩
        rcases (hP t₂ ht₂).2.1 s(u₁, v₁) he₂ with ⟨y₂, u₂, v₂, hs, hp₂⟩
        exact hne (congrArg (fun q : R2 ↦ q 0) (eq_of_isLeftMergePinch_sym2_eq hr hp₁ hp₂ hs))
    have hcard_sum : ∑ t ∈ Tneg, (P t).card ≤ (delaunayEdges ω).card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun t ht ↦ (hP t ht).1)
    have hneg_le : -(∑ t ∈ Tneg, leftJump (sliceEuler K) t) ≤ ((delaunayEdges ω).card : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ t ∈ Tneg, -leftJump (sliceEuler K) t
          ≤ ∑ t ∈ Tneg, ((P t).card : ℤ) := Finset.sum_le_sum fun t ht ↦ (hP t ht).2.2
        _ = ((∑ t ∈ Tneg, (P t).card : ℕ) : ℤ) := by push_cast; rfl
        _ ≤ ((delaunayEdges ω).card : ℤ) := Int.ofNat_le.mpr hcard_sum
    linarith

/-- **Kendall Lower Bound for `hadwigerEuler`**: unconditionally for all `r : ℝ` and finite
`ω ⊂ ℝ²`, `-(3 * ω.card) ≤ hadwigerEuler (diskUnion r ω)`. -/
theorem neg_three_mul_le_hadwigerEuler_diskUnion (r : ℝ)
    (ω : Finset (EuclideanSpace ℝ (Fin 2))) :
    -(3 * (ω.card : ℤ)) ≤ hadwigerEuler (diskUnion r ω) := by
  have h2 : ((delaunayEdges ω).card : ℤ) ≤ 3 * (ω.card : ℤ) := by
    exact_mod_cast card_delaunayEdges_le_three_mul ω
  linarith [neg_card_delaunayEdges_le_hadwigerEuler_diskUnion r ω]

/-- **Kendall's Linear Euler--Poincaré Bound for Hadwiger's Valuation**: unconditionally for all
`r : ℝ` and every finite `ω ⊂ ℝ²`, `|hadwigerEuler (diskUnion r ω)| ≤ 3 * ω.card`. -/
theorem abs_hadwigerEuler_diskUnion_le_three_mul (r : ℝ)
    (ω : Finset (EuclideanSpace ℝ (Fin 2))) :
    |hadwigerEuler (diskUnion r ω)| ≤ 3 * (ω.card : ℤ) :=
  abs_le.mpr ⟨neg_three_mul_le_hadwigerEuler_diskUnion r ω,
    by linarith [hadwigerEuler_diskUnion_le r ω, Int.natCast_nonneg ω.card]⟩

end HadwigerEulerDiskUnionBound

/-! ### Section 3: Non-Vacuity Witness -/

section Witnesses

/-- Non-trivial Euler witness: `hadwigerEuler (diskUnion 1 fourDiskRing) = 0` (one component and
one hole). -/
theorem hadwigerEuler_diskUnion_fourDiskRing :
    hadwigerEuler (diskUnion 1 fourDiskRing) = 0 := by
  classical
  let c₁ : R2 := WithLp.toLp 2 ![1, 1]; let c₂ : R2 := WithLp.toLp 2 ![-1, 1]
  let c₃ : R2 := WithLp.toLp 2 ![-1, -1]; let c₄ : R2 := WithLp.toLp 2 ![1, -1]
  let A : Set R2 := Metric.closedBall c₁ 1 ∪ Metric.closedBall c₃ 1
  let B : Set R2 := Metric.closedBall c₂ 1 ∪ Metric.closedBall c₄ 1
  have hsq : ∀ {p : R2} {a b : ℝ},
      dist p (WithLp.toLp 2 ![a, b]) ≤ 1 ↔ (p 0 - a) ^ 2 + (p 1 - b) ^ 2 ≤ 1 := fun {p a b} ↦ by
    constructor
    · intro h
      have : dist p (WithLp.toLp 2 ![a, b]) ^ 2 ≤ 1 := by
        nlinarith [dist_nonneg (x := p) (y := WithLp.toLp 2 ![a, b])]
      rwa [r2_dist_sq] at this
    · intro h; have : dist p (WithLp.toLp 2 ![a, b]) ^ 2 ≤ 1 := by rwa [r2_dist_sq]
      nlinarith [dist_nonneg (x := p) (y := WithLp.toLp 2 ![a, b])]
  have hU : diskUnion 1 fourDiskRing = A ∪ B := by
    ext x; simp only [mem_diskUnion, mem_fourDiskRing, A, B, Set.mem_union, Metric.mem_closedBall]
    exact ⟨fun ⟨_, h, hd⟩ ↦ by rcases h with rfl | rfl | rfl | rfl <;> tauto,
      fun h ↦ by rcases h with (hd | hd) | (hd | hd) <;> [exact ⟨c₁, Or.inl rfl, hd⟩;
        exact ⟨c₃, Or.inr (Or.inr (Or.inl rfl)), hd⟩;
        exact ⟨c₂, Or.inr (Or.inl rfl), hd⟩; exact ⟨c₄, Or.inr (Or.inr (Or.inr rfl)), hd⟩]⟩
  have hA_disj : Disjoint (Metric.closedBall c₁ 1) (Metric.closedBall c₃ 1) :=
    Set.disjoint_left.mpr fun p h1 h3 ↦ by have := hsq.mp h1; have := hsq.mp h3; nlinarith
  have hB_disj : Disjoint (Metric.closedBall c₂ 1) (Metric.closedBall c₄ 1) :=
    Set.disjoint_left.mpr fun p h2 h4 ↦ by have := hsq.mp h2; have := hsq.mp h4; nlinarith
  have hA_val : hadwigerEuler A = 2 := by
    rw [hadwigerEuler_union_of_disjoint (isConvexRing_closedBall c₁ 1)
      (isConvexRing_closedBall c₃ 1) hA_disj,
      hadwigerEuler_closedBall c₁ zero_le_one, hadwigerEuler_closedBall c₃ zero_le_one]; norm_num
  have hB_val : hadwigerEuler B = 2 := by
    rw [hadwigerEuler_union_of_disjoint (isConvexRing_closedBall c₂ 1)
      (isConvexRing_closedBall c₄ 1) hB_disj,
      hadwigerEuler_closedBall c₂ zero_le_one, hadwigerEuler_closedBall c₄ zero_le_one]; norm_num
  let pts : Finset R2 := {planarPt 0 1, planarPt (-1) 0, planarPt 0 (-1), planarPt 1 0}
  have hAB : A ∩ B = (pts : Set R2) := by
    ext p; simp only [A, B, pts, Set.mem_inter_iff, Set.mem_union, Metric.mem_closedBall,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1 | h3, h2 | h4⟩
      · left; have := hsq.mp h1; have := hsq.mp h2
        exact r2_ext (by simp; nlinarith) (by simp; nlinarith)
      · right; right; right; have := hsq.mp h1; have := hsq.mp h4
        exact r2_ext (by simp; nlinarith) (by simp; nlinarith)
      · right; left; have := hsq.mp h3; have := hsq.mp h2
        exact r2_ext (by simp; nlinarith) (by simp; nlinarith)
      · right; right; left; have := hsq.mp h3; have := hsq.mp h4
        exact r2_ext (by simp; nlinarith) (by simp; nlinarith)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨Or.inl (hsq.mpr (by norm_num)), Or.inl (hsq.mpr (by norm_num))⟩
      · exact ⟨Or.inr (hsq.mpr (by norm_num)), Or.inl (hsq.mpr (by norm_num))⟩
      · exact ⟨Or.inr (hsq.mpr (by norm_num)), Or.inr (hsq.mpr (by norm_num))⟩
      · exact ⟨Or.inl (hsq.mpr (by norm_num)), Or.inr (hsq.mpr (by norm_num))⟩
  have hpts_card : pts.card = 4 := by
    have ne0 : ∀ a b c d : ℝ, a ≠ c → planarPt a b ≠ planarPt c d :=
      fun _ _ _ _ hac h ↦ hac (congrArg (fun x : R2 ↦ x 0) h)
    have ne1 : ∀ a b c d : ℝ, b ≠ d → planarPt a b ≠ planarPt c d :=
      fun _ _ _ _ hbd h ↦ hbd (congrArg (fun x : R2 ↦ x 1) h)
    simp [pts, Finset.card_insert_of_notMem, ne0 0 1 (-1) 0 (by norm_num),
      ne1 0 1 0 (-1) (by norm_num), ne0 0 1 1 0 (by norm_num),
      ne0 (-1) 0 0 (-1) (by norm_num), ne0 (-1) 0 1 0 (by norm_num),
      ne0 0 (-1) 1 0 (by norm_num)]
  have hAB_val : hadwigerEuler (A ∩ B) = 4 := by
    rw [hAB, ← diskUnion_zero pts, hadwigerEuler_diskUnion_zero, hpts_card]; norm_num
  have hadd := hadwigerEuler_union_add_inter
    ((isConvexRing_closedBall c₁ 1).union (isConvexRing_closedBall c₃ 1))
    ((isConvexRing_closedBall c₂ 1).union (isConvexRing_closedBall c₄ 1))
  rw [hU]; linarith

end Witnesses
