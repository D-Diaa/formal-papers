module

public import PaperLib.Geometry.Hyperbolic.KleinBall

/-!
# Hyperbolic Similarities, Klein Cross-Ratio Distance, and Möbius Commutators

This module establishes three foundational rigidity and metric theorems for hyperbolic space across
the hyperboloid, Beltrami–Klein, upper half-space, and Poincaré ball models (Ratcliffe,
*Foundations of Hyperbolic Manifolds*, §§4.5–4.7, §6.1):

1. **Beltrami–Klein cross-ratio distance**: On `PaperLib.Geometry.Hyperbolic.KleinBall E` over
  any real inner product
   space `E`, the Cayley–Klein hyperbolic distance between distinct points `p, q` equals
   $\frac{1}{2}|\log \beta(p, q, r, s)|$, where $r, s \in \partial B(0, 1)$ are the ideal endpoints
   of the affine line through $p$ and $q$.
2. **Hyperbolic similarities are isometries**: Every metric similarity $f$ with scale factor
   $\lambda > 0$ of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` (whenever `E` admits two
     orthonormal vectors, in
   particular `2 ≤ Module.finrank ℝ E`), and hence of the $n$-dimensional upper half-space model
   $H^n$ for all $n > 1$, must satisfy $\lambda = 1$ and is therefore an isometry. By contrast, for
   $n = 1$ the map $x \mapsto x^2$ is a strict $2$-similarity on $H^1$.
3. **Möbius commutator classification**: If two Möbius transformations $\varphi, \psi$ of the
   closed unit ball $\overline{B}(0, 1) \subset E$ in any real inner product space `E` share a
   common fixed point in $\overline{B}(0, 1)$, then their commutator
   $[\varphi, \psi] = \varphi \psi \varphi^{-1} \psi^{-1}$ is either elliptic (fixes an interior
   point) or parabolic (fixes no interior point and a unique boundary point).

## Main declarations

- `PaperLib.Geometry.Hyperbolic.KleinBall.crossRatio`,
  `PaperLib.Geometry.Hyperbolic.KleinBall.dist_eq_half_abs_log_crossRatio`: Euclidean
  cross-ratio and Cayley–Klein cross-ratio distance identity on
    `PaperLib.Geometry.Hyperbolic.KleinBall E`.
- `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.isometry_of_similarity`: every similarity of
  `HyperboloidSpace E` is
  an isometry whenever `E` contains two orthonormal vectors.
- `TauCeti.upperHalfSpaceDist`, `TauCeti.upperHalfSpaceToHyperboloid`,
  `TauCeti.similarity_of_hyperbolic_space_is_isometry`: explicit isometry between the upper
  half-space model $H^n$ and `HyperboloidSpace (EuclideanSpace ℝ (Fin n))`, and proof that every
  similarity of $H^n$ ($n > 1$) is an isometry.
- `TauCeti.IsBallMoebius`, `TauCeti.IsEllipticBallMoebius`, `TauCeti.IsParabolicBallMoebius`,
  `TauCeti.commutator_moebius_with_common_fixed_point_elliptic_or_parabolic`: ball Möbius
  transformations and elliptic-or-parabolic classification of commutators with a common fixed point.
- `TauCeti.exists_nonisometric_similarity_one_dim`, `TauCeti.isBallMoebius_one`,
  `TauCeti.isEllipticBallMoebius_one`, `TauCeti.exists_hyperbolic_ballMoebius`: sharpness and
  positive/negative witnesses.
-/

public section
open _root_.TauCeti PaperLib.Geometry.Hyperbolic

open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace TauCeti

/-! ### Beltrami–Klein cross-ratio distance formula -/

end TauCeti
namespace PaperLib.Geometry.Hyperbolic.KleinBall
open _root_.TauCeti PaperLib.Geometry.Hyperbolic

/-- The **cross-ratio** $\beta(p, q, r, s) = \frac{d(p, r) d(q, s)}{d(p, s) d(q, r)}$ of four
points in a metric space. -/
@[expose] noncomputable def crossRatio {α : Type*} [PseudoMetricSpace α] (p q r s : α) : ℝ :=
  (dist p r * dist q s) / (dist p s * dist q r)

/-- Definitional unfolding of `PaperLib.Geometry.Hyperbolic.KleinBall.crossRatio`. -/
lemma crossRatio_def {α : Type*} [PseudoMetricSpace α] (p q r s : α) :
    crossRatio p q r s = (dist p r * dist q s) / (dist p s * dist q r) := rfl

private lemma inner_lineMap_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r s : E} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (u v : ℝ) :
    1 - ⟪(AffineMap.lineMap r s) u, (AffineMap.lineMap r s) v⟫ =
      (u * (1 - v) + v * (1 - u)) * (1 - ⟪r, s⟫) := by
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  have hr2 : ⟪r, r⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hr, one_pow]
  have hs2 : ⟪s, s⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hs, one_pow]
  have hsr : ⟪s, r⟫ = ⟪r, s⟫ := real_inner_comm r s
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hr2, hs2, hsr]
  ring

private lemma norm_sub_sq_eq_two_mul_one_sub_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r s : E} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) :
    ‖r - s‖ ^ 2 = 2 * (1 - ⟪r, s⟫) := by
  rw [← real_inner_self_eq_norm_sq]
  have hr2 : ⟪r, r⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hr, one_pow]
  have hs2 : ⟪s, s⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hs, one_pow]
  have hsr : ⟪s, r⟫ = ⟪r, s⟫ := real_inner_comm r s
  simp only [inner_sub_left, inner_sub_right, hr2, hs2, hsr]
  ring

private lemma arcosh_algebra {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    Real.arcosh (((A + B) * C) / (2 * C * Real.sqrt A * Real.sqrt B)) =
      (1 / 2 : ℝ) * |Real.log (A / B)| := by
  set t := Real.sqrt A / Real.sqrt B
  have hsqA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have ht : 0 < t := div_pos hsqA hsqB
  have hAB : A / B = t ^ 2 := by
    dsimp [t]; rw [div_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
  have hlog : (1 / 2 : ℝ) * |Real.log (A / B)| = |Real.log t| := by
    rw [hAB, Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    ring
  have hcosh : ((A + B) * C) / (2 * C * Real.sqrt A * Real.sqrt B) = Real.cosh |Real.log t| := by
    rw [Real.cosh_abs, Real.cosh_eq, Real.exp_log ht, Real.exp_neg, Real.exp_log ht]
    dsimp [t]
    field_simp
    rw [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
  rw [hcosh, hlog, Real.arcosh_cosh (abs_nonneg _)]

/-- **Beltrami–Klein cross-ratio distance formula (Ratcliffe, §6.1).**
For any two points `p, q` of `PaperLib.Geometry.Hyperbolic.KleinBall E` over any real inner
  product space `E`, if
`r, s` are the two distinct boundary points in `frontier (Metric.ball 0 1)` lying on the affine
line through `p` and `q`, then
`dist p q = (1 / 2) * |Real.log (crossRatio p.toBall.1 q.toBall.1 r s)|`. -/
theorem dist_eq_half_abs_log_crossRatio
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : KleinBall E} {r s : E}
    (hr_bd : r ∈ frontier (Metric.ball (0 : E) 1))
    (hr_line : r ∈ affineSpan ℝ ({p.toBall.1, q.toBall.1} : Set E))
    (hs_bd : s ∈ frontier (Metric.ball (0 : E) 1))
    (hs_line : s ∈ affineSpan ℝ ({p.toBall.1, q.toBall.1} : Set E))
    (hrs : r ≠ s) :
    dist p q = (1 / 2 : ℝ) * |Real.log (crossRatio p.toBall.1 q.toBall.1 r s)| := by
  have hr_norm : ‖r‖ = 1 := by simpa using Metric.frontier_ball_subset_sphere hr_bd
  have hs_norm : ‖s‖ = 1 := by simpa using Metric.frontier_ball_subset_sphere hs_bd
  have hp_sq : 0 < 1 - ‖p.toBall.1‖ ^ 2 := p.one_sub_norm_sq_pos
  have hq_sq : 0 < 1 - ‖q.toBall.1‖ ^ 2 := q.one_sub_norm_sq_pos
  have h_span : affineSpan ℝ ({r, s} : Set E) = affineSpan ℝ {p.toBall.1, q.toBall.1} :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hr_line hs_line hrs
  have hp_rs : p.toBall.1 ∈ affineSpan ℝ ({r, s} : Set E) := by
    rw [h_span]; exact left_mem_affineSpan_pair ℝ p.toBall.1 q.toBall.1
  have hq_rs : q.toBall.1 ∈ affineSpan ℝ ({r, s} : Set E) := by
    rw [h_span]; exact right_mem_affineSpan_pair ℝ p.toBall.1 q.toBall.1
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp_rs
  obtain ⟨v, hv⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq_rs
  set C := 1 - ⟪r, s⟫
  have hrs_dist : 0 < dist r s := dist_pos.mpr hrs
  have hrs_norm : 0 < ‖r - s‖ := norm_sub_pos_iff.mpr hrs
  have hC : 0 < C := by
    have h1 : 0 < ‖r - s‖ ^ 2 := sq_pos_of_pos hrs_norm
    have h2 : ‖r - s‖ ^ 2 = 2 * C := norm_sub_sq_eq_two_mul_one_sub_inner hr_norm hs_norm
    linarith
  have hp_eq : 1 - ‖p.toBall.1‖ ^ 2 = 2 * u * (1 - u) * C := by
    calc 1 - ‖p.toBall.1‖ ^ 2 = 1 - ⟪p.toBall.1, p.toBall.1⟫ := by rw [real_inner_self_eq_norm_sq]
      _ = 1 - ⟪(AffineMap.lineMap r s) u, (AffineMap.lineMap r s) u⟫ := by rw [hu]
      _ = (u * (1 - u) + u * (1 - u)) * C := inner_lineMap_eq hr_norm hs_norm u u
      _ = 2 * u * (1 - u) * C := by ring
  have hq_eq : 1 - ‖q.toBall.1‖ ^ 2 = 2 * v * (1 - v) * C := by
    calc 1 - ‖q.toBall.1‖ ^ 2 = 1 - ⟪q.toBall.1, q.toBall.1⟫ := by rw [real_inner_self_eq_norm_sq]
      _ = 1 - ⟪(AffineMap.lineMap r s) v, (AffineMap.lineMap r s) v⟫ := by rw [hv]
      _ = (v * (1 - v) + v * (1 - v)) * C := inner_lineMap_eq hr_norm hs_norm v v
      _ = 2 * v * (1 - v) * C := by ring
  have hu_prod : 0 < u * (1 - u) :=
    pos_of_mul_pos_right (show 0 < (2 * C) * (u * (1 - u)) by linarith [hp_sq, hp_eq])
      (by positivity)
  have hv_prod : 0 < v * (1 - v) :=
    pos_of_mul_pos_right (show 0 < (2 * C) * (v * (1 - v)) by linarith [hq_sq, hq_eq])
      (by positivity)
  have hu_pos : 0 < u := by nlinarith
  have hu1_pos : 0 < 1 - u := by nlinarith
  have hv_pos : 0 < v := by nlinarith
  have hv1_pos : 0 < 1 - v := by nlinarith
  set A := u * (1 - v)
  set B := (1 - u) * v
  have hA : 0 < A := mul_pos hu_pos hv1_pos
  have hB : 0 < B := mul_pos hu1_pos hv_pos
  have h_cr : crossRatio p.toBall.1 q.toBall.1 r s = A / B := by
    dsimp [crossRatio, A, B]
    rw [← hu, ← hv, dist_lineMap_left, dist_lineMap_right, dist_lineMap_left, dist_lineMap_right,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hu_pos, abs_of_pos hu1_pos, abs_of_pos hv_pos, abs_of_pos hv1_pos]
    have hd : dist r s ≠ 0 := hrs_dist.ne'
    field_simp
  have hpq_eq : 1 - ⟪p.toBall.1, q.toBall.1⟫ = (A + B) * C := by
    rw [← hu, ← hv, inner_lineMap_eq hr_norm hs_norm u v]
    dsimp [A, B, C]
    ring
  have h_denom : Real.sqrt ((1 - ‖p.toBall.1‖ ^ 2) * (1 - ‖q.toBall.1‖ ^ 2)) =
      2 * C * Real.sqrt A * Real.sqrt B := by
    have h_prod : (1 - ‖p.toBall.1‖ ^ 2) * (1 - ‖q.toBall.1‖ ^ 2) =
        (2 * C * Real.sqrt A * Real.sqrt B) ^ 2 := by
      calc (1 - ‖p.toBall.1‖ ^ 2) * (1 - ‖q.toBall.1‖ ^ 2)
          = (2 * u * (1 - u) * C) * (2 * v * (1 - v) * C) := by rw [hp_eq, hq_eq]
        _ = 4 * C ^ 2 * A * B := by dsimp [A, B]; ring
        _ = 4 * C ^ 2 * (Real.sqrt A ^ 2) * (Real.sqrt B ^ 2) := by
            rw [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
        _ = (2 * C * Real.sqrt A * Real.sqrt B) ^ 2 := by ring
    rw [h_prod, Real.sqrt_sq (by positivity)]
  rw [KleinBall.dist_eq, hpq_eq, h_denom, h_cr]
  exact arcosh_algebra hA hB hC

end PaperLib.Geometry.Hyperbolic.KleinBall
namespace TauCeti
open PaperLib.Geometry.Hyperbolic

/-! ### Every similarity of hyperbolic space of dimension $> 1$ is an isometry -/

private lemma cosh_le_cancel {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hle : Real.cosh x ≤ Real.cosh y) : x ≤ y := by
  have h := Real.cosh_le_cosh.mp hle
  rwa [abs_of_nonneg hx, abs_of_nonneg hy] at h

private lemma arcosh_cosh_sq_bounds {t a : ℝ} (ht : 1 ≤ t) (ha : 0 ≤ a)
    (hca : Real.cosh a = Real.cosh t ^ 2) :
    2 * t - Real.log 2 ≤ a ∧ a ≤ 2 * t - Real.log 2 + 4 * Real.exp (-2 * t) := by
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.add_one_le_exp 1]
  have hlow_nonneg : 0 ≤ 2 * t - Real.log 2 := by linarith
  have he_ge : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have he_pos : 0 < Real.exp t := Real.exp_pos t
  have he_ne : Real.exp t ≠ 0 := he_pos.ne'
  have hexp_2t : Real.exp (2 * t) = Real.exp t ^ 2 := by
    rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add]; ring
  have hexp_neg2t : Real.exp (-2 * t) = (Real.exp t ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) * t = -(2 * t) by ring, Real.exp_neg, hexp_2t]
  have hcosh_sq : Real.cosh t ^ 2 = Real.exp t ^ 2 / 4 + 1 / 2 + (Real.exp t ^ 2)⁻¹ / 4 := by
    rw [Real.cosh_eq, Real.exp_neg]; field_simp; ring
  have hcosh_low : Real.cosh (2 * t - Real.log 2) =
      Real.exp t ^ 2 / 4 + (Real.exp t ^ 2)⁻¹ := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      hexp_2t]
    field_simp; ring
  have hinv_le : (Real.exp t ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hle1 : 2 * t - Real.log 2 ≤ a := by
    apply cosh_le_cancel hlow_nonneg ha
    rw [hca, hcosh_low, hcosh_sq]; linarith
  let u : ℝ := 2 * t - Real.log 2 + 4 * Real.exp (-2 * t)
  have hu_nonneg : 0 ≤ u := by dsimp [u]; linarith [Real.exp_pos (-2 * t)]
  have hle2 : a ≤ u := by
    apply cosh_le_cancel ha hu_nonneg
    rw [hca, hcosh_sq]
    have hcu : Real.exp u / 2 ≤ Real.cosh u := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
    have hexp_u : Real.exp u / 2 =
        (Real.exp t ^ 2 / 4) * Real.exp (4 * (Real.exp t ^ 2)⁻¹) := by
      dsimp [u]
      rw [Real.exp_add, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        hexp_2t, hexp_neg2t]
      ring
    have hexp_bound : 1 + 4 * (Real.exp t ^ 2)⁻¹ ≤ Real.exp (4 * (Real.exp t ^ 2)⁻¹) := by
      linarith [Real.add_one_le_exp (4 * (Real.exp t ^ 2)⁻¹)]
    have hmul : Real.exp t ^ 2 / 4 + 1 ≤ Real.exp u / 2 := by
      rw [hexp_u]
      have hpos : 0 < Real.exp t ^ 2 / 4 := by positivity
      have h1 : (Real.exp t ^ 2 / 4) * (1 + 4 * (Real.exp t ^ 2)⁻¹) =
          Real.exp t ^ 2 / 4 + 1 := by field_simp
      nlinarith
    linarith
  exact ⟨hle1, hle2⟩

private lemma scale_eq_one_of_cosh_sq_relation {l : ℝ} (hl : 0 < l)
    (hrel : ∀ t : ℝ, 0 < t →
      ∃ a : ℝ, 0 ≤ a ∧ Real.cosh a = Real.cosh t ^ 2 ∧ Real.cosh (l * a) = Real.cosh (l * t) ^ 2) :
    l = 1 := by
  have hexp_bound_mul : ∀ s : ℝ, 0 ≤ s → 4 * Real.exp (-2 * s) * s ≤ 2 := fun s hs ↦ by
    have h1 : 2 * s ≤ Real.exp (2 * s) := by linarith [Real.add_one_le_exp (2 * s)]
    have h2 : Real.exp (-2 * s) * Real.exp (2 * s) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-2 * s)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let c : ℝ := l * (1 - l) * Real.log 2
    have hc : 0 < c := by
      have h1l : 0 < 1 - l := by linarith
      dsimp [c]; positivity
    let t : ℝ := max 1 (max (1 / l) (3 / c))
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht2 : 1 / l ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
    have ht3 : 3 / c ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
    have hlt_ge : 1 ≤ l * t := by
      have h := mul_le_mul_of_nonneg_left ht2 hl.le
      rwa [mul_one_div_cancel hl.ne'] at h
    have hct : 3 ≤ c * t := by
      have h := mul_le_mul_of_nonneg_left ht3 hc.le
      rwa [mul_div_cancel₀ 3 hc.ne'] at h
    obtain ⟨a, ha, hca, hcla⟩ := hrel t (by linarith)
    have hb1 := (arcosh_cosh_sq_bounds ht1 ha hca).1
    have hb2 := (arcosh_cosh_sq_bounds hlt_ge (mul_nonneg hl.le ha) hcla).2
    have he := hexp_bound_mul (l * t) (by positivity)
    have hsub : (1 - l) * Real.log 2 ≤ 4 * Real.exp (-2 * (l * t)) := by nlinarith
    dsimp [c] at hct
    nlinarith
  · let c : ℝ := (l - 1) * Real.log 2
    have hc : 0 < c := by
      have hl1 : 0 < l - 1 := by linarith
      dsimp [c]; positivity
    let t : ℝ := max 1 (max (1 / l) ((2 * l + 1) / c))
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht2 : 1 / l ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
    have ht3 : (2 * l + 1) / c ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
    have hlt_ge : 1 ≤ l * t := by
      have h := mul_le_mul_of_nonneg_left ht2 hl.le
      rwa [mul_one_div_cancel hl.ne'] at h
    have hct : 2 * l + 1 ≤ c * t := by
      have h := mul_le_mul_of_nonneg_left ht3 hc.le
      rwa [mul_div_cancel₀ (2 * l + 1) hc.ne'] at h
    obtain ⟨a, ha, hca, hcla⟩ := hrel t (by linarith)
    have hb1 := (arcosh_cosh_sq_bounds ht1 ha hca).2
    have hb2 := (arcosh_cosh_sq_bounds hlt_ge (mul_nonneg hl.le ha) hcla).1
    have he := hexp_bound_mul t (by linarith)
    have hsub : (l - 1) * Real.log 2 ≤ 4 * l * Real.exp (-2 * t) := by nlinarith
    dsimp [c] at hct
    nlinarith

end TauCeti
namespace PaperLib.Geometry.Hyperbolic.HyperboloidSpace
open _root_.TauCeti PaperLib.Geometry.Hyperbolic

private lemma eq_zero_of_lorentzForm_orth_null
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y : HyperboloidSpace E} {u : ℝ × E}
    (huy : lorentzForm u y.toHyperboloid = 0) (huu : lorentzForm u u = 0) : u = 0 := by
  rw [lorentzForm_apply] at huy huu
  rw [real_inner_self_eq_norm_sq] at huu
  have h1 : u.1 * (y.toHyperboloid : ℝ × E).1 = ⟪u.2, (y.toHyperboloid : ℝ × E).2⟫ := by linarith
  have h2 : u.1 ^ 2 = ‖u.2‖ ^ 2 := by linarith
  have hcs : ⟪u.2, (y.toHyperboloid : ℝ × E).2⟫ ^ 2 ≤
      ‖u.2‖ ^ 2 * ‖(y.toHyperboloid : ℝ × E).2‖ ^ 2 := by
    have h := real_inner_mul_inner_self_le u.2 (y.toHyperboloid : ℝ × E).2
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    linarith
  have hty := y.time_sq
  have hu2_sq : ‖u.2‖ ^ 2 = 0 := by
    have hmul : (u.1 * (y.toHyperboloid : ℝ × E).1) ^ 2 =
        ‖u.2‖ ^ 2 * (1 + ‖(y.toHyperboloid : ℝ × E).2‖ ^ 2) := by
      rw [mul_pow, h2, hty]
    rw [h1] at hmul
    nlinarith [sq_nonneg ‖u.2‖]
  have hu2 : u.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hu2_sq)
  have hu1 : u.1 = 0 := sq_eq_zero_iff.mp (by rw [h2, hu2_sq])
  exact Prod.ext hu1 hu2

/-- **Hyperboloid midpoint cosine identity**: if `y` is the metric midpoint of `x` and `z` with
`cosh (dist x y) = cosh (dist y z) = c` and `cosh (dist x z) = 2 * c ^ 2 - 1`, then in ambient
Minkowski space `x + z = (2 * c) • y`, and consequently
`cosh (dist w x) + cosh (dist w z) = 2 * c * cosh (dist w y)` for every point `w`. -/
theorem cosh_dist_midpoint_law
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z w : HyperboloidSpace E} {c : ℝ}
    (hxy : Real.cosh (dist x y) = c) (hyz : Real.cosh (dist y z) = c)
    (hxz : Real.cosh (dist x z) = 2 * c ^ 2 - 1) :
    Real.cosh (dist w x) + Real.cosh (dist w z) = 2 * c * Real.cosh (dist w y) := by
  rw [cosh_dist] at hxy hyz hxz
  let u : ℝ × E := (x.toHyperboloid : ℝ × E) + (z.toHyperboloid : ℝ × E) -
    (2 * c) • (y.toHyperboloid : ℝ × E)
  have huy : lorentzForm u y.toHyperboloid = 0 := by
    dsimp [u]
    simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
      lorentzForm_self_eq_neg_one]
    have hzy : lorentzForm (z.toHyperboloid : ℝ × E) y.toHyperboloid = -c := by
      rw [lorentzForm_comm]; linarith
    linarith
  have huu : lorentzForm u u = 0 := by
    dsimp [u]
    simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
      lorentzForm_self_eq_neg_one]
    have hxy' : lorentzForm (x.toHyperboloid : ℝ × E) y.toHyperboloid = -c := by linarith
    have hyz' : lorentzForm (y.toHyperboloid : ℝ × E) z.toHyperboloid = -c := by linarith
    have hxz' : lorentzForm (x.toHyperboloid : ℝ × E) z.toHyperboloid = -(2 * c ^ 2 - 1) := by
      linarith
    have hzx : lorentzForm (z.toHyperboloid : ℝ × E) x.toHyperboloid = -(2 * c ^ 2 - 1) := by
      rw [lorentzForm_comm]; linarith
    have hyx : lorentzForm (y.toHyperboloid : ℝ × E) x.toHyperboloid = -c := by
      rw [lorentzForm_comm]; linarith
    have hzy : lorentzForm (z.toHyperboloid : ℝ × E) y.toHyperboloid = -c := by
      rw [lorentzForm_comm]; linarith
    rw [hxy', hyz', hxz', hzx, hyx, hzy]
    ring
  have hu0 : u = 0 := eq_zero_of_lorentzForm_orth_null huy huu
  have hwu := congrArg (lorentzForm (w.toHyperboloid : ℝ × E)) hu0
  dsimp [u] at hwu
  simp only [map_sub, map_add, map_smul, map_zero, smul_eq_mul] at hwu
  rw [cosh_dist, cosh_dist, cosh_dist]
  linarith

/-- **Coordinate-free hyperbolic similarity rigidity**: on
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`, whenever
`E` contains two orthonormal vectors `e₁, e₂`, every metric similarity `f` with scale factor
`l > 0` satisfies `l = 1` and is therefore an isometry. -/
theorem isometry_of_similarity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    {f : HyperboloidSpace E → HyperboloidSpace E} {l : ℝ} (hl : 0 < l)
    (hf : ∀ p q : HyperboloidSpace E, dist (f p) (f q) = l * dist p q) :
    l = 1 ∧ Isometry f := by
  have hrel : ∀ t : ℝ, 0 < t →
      ∃ a : ℝ, 0 ≤ a ∧ Real.cosh a = Real.cosh t ^ 2 ∧
        Real.cosh (l * a) = Real.cosh (l * t) ^ 2 := by
    intro t ht
    have hmem : ∀ (e : E) (s : ℝ), ‖e‖ = 1 → (Real.cosh s, Real.sinh s • e) ∈ hyperboloid E := by
      intro e s he
      rw [mem_hyperboloid, minkowskiNormSq_def, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
      exact ⟨Real.cosh_pos s, Real.cosh_sq_sub_sinh_sq s⟩
    let y : HyperboloidSpace E := origin
    let x : HyperboloidSpace E := ofHyperboloid ⟨(Real.cosh t, (-Real.sinh t) • e₁), by
      have h := hmem e₁ (-t) he₁
      rwa [Real.cosh_neg, Real.sinh_neg] at h⟩
    let z : HyperboloidSpace E := ofHyperboloid ⟨(Real.cosh t, Real.sinh t • e₁), hmem e₁ t he₁⟩
    let w : HyperboloidSpace E := ofHyperboloid ⟨(Real.cosh t, Real.sinh t • e₂), hmem e₂ t he₂⟩
    have hdxy : dist x y = t := by
      apply Real.cosh_injOn dist_nonneg ht.le
      rw [cosh_dist_origin_right]; rfl
    have hdyz : dist y z = t := by
      apply Real.cosh_injOn dist_nonneg ht.le
      rw [cosh_dist_origin_left]; rfl
    have hdwy : dist w y = t := by
      apply Real.cosh_injOn dist_nonneg ht.le
      rw [cosh_dist_origin_right]; rfl
    have hdxz : dist x z = 2 * t := by
      apply Real.cosh_injOn dist_nonneg (Set.mem_Ici.mpr (by linarith))
      rw [cosh_dist, lorentzForm_apply]
      simp only [x, z, toHyperboloid_ofHyperboloid]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁, one_pow,
        mul_one, Real.cosh_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq t]
    let a : ℝ := dist w x
    have hca : Real.cosh a = Real.cosh t ^ 2 := by
      dsimp [a]
      rw [cosh_dist, lorentzForm_apply]
      simp only [w, x, toHyperboloid_ofHyperboloid]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm e₁ e₂, horth]
      ring
    have hdwz : dist w z = a := by
      apply Real.cosh_injOn dist_nonneg dist_nonneg
      rw [hca, cosh_dist, lorentzForm_apply]
      simp only [w, z, toHyperboloid_ofHyperboloid]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm e₁ e₂, horth]
      ring
    have hmid := cosh_dist_midpoint_law (x := f x) (y := f y) (z := f z) (w := f w)
      (c := Real.cosh (l * t))
      (by rw [hf, hdxy]) (by rw [hf, hdyz])
      (by
        rw [hf, hdxz, show l * (2 * t) = 2 * (l * t) by ring, Real.cosh_two_mul]
        linarith [Real.cosh_sq_sub_sinh_sq (l * t)])
    rw [hf w x, hf w z, hdwz, hf w y, hdwy] at hmid
    exact ⟨a, dist_nonneg, hca, by linarith⟩
  have hl1 : l = 1 := scale_eq_one_of_cosh_sq_relation hl hrel
  exact ⟨hl1, Isometry.of_dist_eq fun p q ↦ by rw [hf p q, hl1, one_mul]⟩

end PaperLib.Geometry.Hyperbolic.HyperboloidSpace
namespace TauCeti
open PaperLib.Geometry.Hyperbolic

/-- The hyperbolic distance function on the $n$-dimensional upper half-space
$H^n = \{x \in \mathbb{R}^n : x_0 > 0\}$:
$d(p, q) = \mathrm{arcosh}\!\left(1 + \frac{\sum_i (p_i - q_i)^2}{2 p_0 q_0}\right)$. -/
@[expose] noncomputable def upperHalfSpaceDist {n : ℕ} (hn : 0 < n)
    (p q : {x : Fin n → ℝ // 0 < x ⟨0, hn⟩}) : ℝ :=
  Real.arcosh (1 + (∑ i : Fin n, (p.1 i - q.1 i) ^ 2) / (2 * p.1 ⟨0, hn⟩ * q.1 ⟨0, hn⟩))

/-- Definitional unfolding of `TauCeti.upperHalfSpaceDist`. -/
lemma upperHalfSpaceDist_def {n : ℕ} (hn : 0 < n)
    (p q : {x : Fin n → ℝ // 0 < x ⟨0, hn⟩}) :
    upperHalfSpaceDist hn p q =
      Real.arcosh (1 + (∑ i : Fin n, (p.1 i - q.1 i) ^ 2) / (2 * p.1 ⟨0, hn⟩ * q.1 ⟨0, hn⟩)) :=
  rfl

/-- The upper half-space distance from any point to itself is zero. -/
@[simp] lemma upperHalfSpaceDist_self {n : ℕ} (hn : 0 < n)
    (p : {x : Fin n → ℝ // 0 < x ⟨0, hn⟩}) :
    upperHalfSpaceDist hn p p = 0 := by
  simp [upperHalfSpaceDist_def]

/-- Explicit bijection between the upper half-space model $H^n$ and the hyperboloid model
`PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin n))` preserving hyperbolic
  distances. -/
@[expose] noncomputable def upperHalfSpaceToHyperboloid {n : ℕ} (hn : 0 < n) :
    {x : Fin n → ℝ // 0 < x ⟨0, hn⟩} ≃ HyperboloidSpace (EuclideanSpace ℝ (Fin n)) where
  toFun p :=
    let i0 : Fin n := ⟨0, hn⟩
    let S : ℝ := ∑ i : Fin n, (p.1 i) ^ 2
    let t : ℝ := (1 + S) / (2 * p.1 i0)
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
      if i = i0 then (1 - S) / (2 * p.1 i0) else p.1 i / p.1 i0
    HyperboloidSpace.ofHyperboloid ⟨(t, x), by
      have hp0 : 0 < p.1 i0 := p.2
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      rw [mem_hyperboloid, minkowskiNormSq_def]
      refine ⟨div_pos (by linarith) (by positivity), ?_⟩
      rw [EuclideanSpace.norm_sq_eq]
      have hsum_x : ∑ i : Fin n, ‖x i‖ ^ 2 =
          ((1 - S) / (2 * p.1 i0)) ^ 2 + (S - (p.1 i0) ^ 2) / (p.1 i0) ^ 2 := by
        have hterm : ∀ i : Fin n, ‖x i‖ ^ 2 =
            (p.1 i) ^ 2 / (p.1 i0) ^ 2 +
              if i = i0 then ((1 - S) / (2 * p.1 i0)) ^ 2 - 1 else 0 := by
          intro i
          rw [Real.norm_eq_abs, sq_abs]
          by_cases h0 : i = i0
          · subst h0
            simp only [x, ↓reduceIte]
            field_simp [hp0.ne']; ring
          · simp only [x, h0, ↓reduceIte, add_zero, div_pow]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        change S / (p.1 i0) ^ 2 + (((1 - S) / (2 * p.1 i0)) ^ 2 - 1) = _
        field_simp [hp0.ne']; ring
      change t ^ 2 - ∑ i : Fin n, ‖x i‖ ^ 2 = 1
      rw [hsum_x]
      dsimp [t]
      field_simp [hp0.ne']; ring⟩
  invFun q :=
    let i0 : Fin n := ⟨0, hn⟩
    let t : ℝ := (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1
    let x : EuclideanSpace ℝ (Fin n) := (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2
    have htx_pos : 0 < t + x i0 := by
      have hnorm : |x i0| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x i0
      have hlt : ‖x‖ < t := TauCeti.mem_futureCone.mp q.mem_futureCone
      linarith [neg_abs_le (x i0)]
    ⟨fun i ↦ if i = i0 then (t + x i0)⁻¹ else x i / (t + x i0), by
      simp only [i0, ↓reduceIte, inv_pos]; exact htx_pos⟩
  left_inv p := by
    let i0 : Fin n := ⟨0, hn⟩
    have hp0 : 0 < p.1 i0 := p.2
    ext i
    have hden : (1 + ∑ j : Fin n, p.1 j ^ 2) / (2 * p.1 i0) +
        (1 - ∑ j : Fin n, p.1 j ^ 2) / (2 * p.1 i0) = (p.1 i0)⁻¹ := by
      field_simp [hp0.ne']; ring
    by_cases h0 : i = i0
    · subst h0
      dsimp [i0] at hden ⊢
      simp only [hden, inv_inv]
    · dsimp [i0] at h0 hden hp0 ⊢
      simp only [↓reduceIte, h0, hden, div_inv_eq_mul, div_mul_cancel₀ _ hp0.ne']
  right_inv q := by
    let i0 : Fin n := ⟨0, hn⟩
    let t : ℝ := (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1
    let x : EuclideanSpace ℝ (Fin n) := (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2
    have htx_pos : 0 < t + x i0 := by
      have hnorm : |x i0| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x i0
      have hlt : ‖x‖ < t := TauCeti.mem_futureCone.mp q.mem_futureCone
      linarith [neg_abs_le (x i0)]
    have htx_ne : t + x i0 ≠ 0 := htx_pos.ne'
    have hsum_sq : (∑ i : Fin n, (if i = i0 then (t + x i0)⁻¹ else x i / (t + x i0)) ^ 2) =
        (t - x i0) / (t + x i0) := by
      have hnorm_sq : ∑ i : Fin n, (x i) ^ 2 = t ^ 2 - 1 := by
        have h := q.time_sq
        rw [EuclideanSpace.norm_sq_eq] at h
        have h' : ∑ i : Fin n, ‖x i‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        linarith
      have hterm : ∀ i : Fin n,
          (if i = i0 then (t + x i0)⁻¹ else x i / (t + x i0)) ^ 2 =
            (x i) ^ 2 / (t + x i0) ^ 2 +
              if i = i0 then (1 - (x i0) ^ 2) / (t + x i0) ^ 2 else 0 := by
        intro i
        by_cases h0 : i = i0
        · subst h0; simp only [↓reduceIte]; field_simp [htx_ne]; ring
        · simp only [h0, ↓reduceIte, add_zero, div_pow]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, hnorm_sq, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      field_simp [htx_ne]; ring
    apply HyperboloidSpace.ext
    apply Prod.ext
    · change (1 + ∑ i : Fin n, (if i = i0 then (t + x i0)⁻¹ else x i / (t + x i0)) ^ 2) /
          (2 * (t + x i0)⁻¹) = t
      rw [hsum_sq]; field_simp [htx_ne]; ring
    · ext i
      by_cases h0 : i = i0
      · subst h0
        change (1 - ∑ j : Fin n, (if j = i0 then (t + x i0)⁻¹ else x j / (t + x i0)) ^ 2) /
            (2 * (t + x i0)⁻¹) = x i0
        rw [hsum_sq]; field_simp [htx_ne]; ring
      · change (if i = i0 then (1 - ∑ j : Fin n,
            (if j = i0 then (t + x i0)⁻¹ else x j / (t + x i0)) ^ 2) / (2 * (t + x i0)⁻¹)
          else (if i = i0 then (t + x i0)⁻¹ else x i / (t + x i0)) / (t + x i0)⁻¹) = x i
        simp only [h0, ↓reduceIte, div_inv_eq_mul, div_mul_cancel₀ _ htx_ne]

/-- Time coordinate of the explicit upper-half-space-to-hyperboloid isometry
`upperHalfSpaceToHyperboloid`. -/
@[simp] theorem upperHalfSpaceToHyperboloid_toHyperboloid_fst {n : ℕ} (hn : 0 < n)
    (p : {x : Fin n → ℝ // 0 < x ⟨0, hn⟩}) :
    ((upperHalfSpaceToHyperboloid hn p).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 =
      (1 + ∑ i : Fin n, (p.1 i) ^ 2) / (2 * p.1 ⟨0, hn⟩) := by
  simp [upperHalfSpaceToHyperboloid]

/-- Spatial coordinates of the explicit upper-half-space-to-hyperboloid isometry
`upperHalfSpaceToHyperboloid`. -/
@[simp] theorem upperHalfSpaceToHyperboloid_toHyperboloid_snd {n : ℕ} (hn : 0 < n)
    (p : {x : Fin n → ℝ // 0 < x ⟨0, hn⟩}) (i : Fin n) :
    ((upperHalfSpaceToHyperboloid hn p).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2 i =
      if i = ⟨0, hn⟩ then (1 - ∑ j : Fin n, (p.1 j) ^ 2) / (2 * p.1 ⟨0, hn⟩)
      else p.1 i / p.1 ⟨0, hn⟩ := by
  simp [upperHalfSpaceToHyperboloid]

/-- Coordinate formula for the inverse `(upperHalfSpaceToHyperboloid hn).symm`. -/
@[simp] theorem upperHalfSpaceToHyperboloid_symm_val {n : ℕ} (hn : 0 < n)
    (q : HyperboloidSpace (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    ((upperHalfSpaceToHyperboloid hn).symm q).1 i =
      let t := (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1
      let x := (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2
      if i = ⟨0, hn⟩ then (t + x ⟨0, hn⟩)⁻¹ else x i / (t + x ⟨0, hn⟩) := rfl

/-- The bijection `upperHalfSpaceToHyperboloid` preserves hyperbolic distances. -/
theorem dist_upperHalfSpaceToHyperboloid {n : ℕ} (hn : 0 < n)
    (p q : {x : Fin n → ℝ // 0 < x ⟨0, hn⟩}) :
    dist (upperHalfSpaceToHyperboloid hn p) (upperHalfSpaceToHyperboloid hn q) =
      upperHalfSpaceDist hn p q := by
  let i0 : Fin n := ⟨0, hn⟩
  have hp0 : 0 < p.1 i0 := p.2
  have hq0 : 0 < q.1 i0 := q.2
  have hge : 1 ≤ 1 + (∑ i : Fin n, (p.1 i - q.1 i) ^ 2) / (2 * p.1 i0 * q.1 i0) := by
    have hnum : 0 ≤ ∑ i : Fin n, (p.1 i - q.1 i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hden : 0 < 2 * p.1 i0 * q.1 i0 := by positivity
    linarith [div_nonneg hnum hden.le]
  apply Real.cosh_injOn dist_nonneg (Real.arcosh_nonneg hge)
  rw [HyperboloidSpace.cosh_dist, Real.cosh_arcosh hge, lorentzForm_apply]
  let Sp : ℝ := ∑ i : Fin n, (p.1 i) ^ 2
  let Sq : ℝ := ∑ i : Fin n, (q.1 i) ^ 2
  let Tpq : ℝ := ∑ i : Fin n, p.1 i * q.1 i
  have hsum_sq : ∑ i : Fin n, (p.1 i - q.1 i) ^ 2 = Sp + Sq - 2 * Tpq := by
    have h1 : ∀ i : Fin n, (p.1 i - q.1 i) ^ 2 = p.1 i ^ 2 + q.1 i ^ 2 - 2 * (p.1 i * q.1 i) :=
      fun i ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hinner : ⟪((upperHalfSpaceToHyperboloid hn p).toHyperboloid :
        ℝ × EuclideanSpace ℝ (Fin n)).2,
      ((upperHalfSpaceToHyperboloid hn q).toHyperboloid :
        ℝ × EuclideanSpace ℝ (Fin n)).2⟫ =
      (1 - Sp) / (2 * p.1 i0) * ((1 - Sq) / (2 * q.1 i0)) - 1 + Tpq / (p.1 i0 * q.1 i0) := by
    rw [PiLp.inner_apply]
    have hpt : ∀ i : Fin n,
        inner ℝ
          (if i = i0 then (1 - Sp) / (2 * p.1 i0) else p.1 i / p.1 i0)
          (if i = i0 then (1 - Sq) / (2 * q.1 i0) else q.1 i / q.1 i0) =
        p.1 i * q.1 i / (p.1 i0 * q.1 i0) +
          if i = i0 then (1 - Sp) / (2 * p.1 i0) * ((1 - Sq) / (2 * q.1 i0)) - 1 else 0 := by
      intro i
      simp only [RCLike.inner_apply, conj_trivial]
      by_cases h0 : i = i0
      · subst h0; simp only [↓reduceIte]; field_simp [hp0.ne', hq0.ne']; ring
      · simp only [h0, ↓reduceIte, add_zero]; ring
    change ∑ i : Fin n,
      inner ℝ
        (if i = i0 then (1 - Sp) / (2 * p.1 i0) else p.1 i / p.1 i0)
        (if i = i0 then (1 - Sq) / (2 * q.1 i0) else q.1 i / q.1 i0) = _
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    dsimp [Tpq]; ring
  rw [hinner, hsum_sq]
  change -(((1 - Sp) / (2 * p.1 i0) * ((1 - Sq) / (2 * q.1 i0)) - 1 + Tpq / (p.1 i0 * q.1 i0)) -
      (1 + Sp) / (2 * p.1 i0) * ((1 + Sq) / (2 * q.1 i0))) =
    1 + (Sp + Sq - 2 * Tpq) / (2 * p.1 i0 * q.1 i0)
  field_simp [hp0.ne', hq0.ne']; ring

/-- **Hyperbolic similarity rigidity in the upper half-space model.**
For every dimension $n > 1$, every metric similarity $f : H^n \to H^n$ of $n$-dimensional
hyperbolic space is an isometry. -/
theorem similarity_of_hyperbolic_space_is_isometry (n : ℕ) (hn : 1 < n) :
    let H := {x : Fin n → ℝ // 0 < x ⟨0, by omega⟩}
    let d : H → H → ℝ := fun p q ↦
      Real.arcosh (1 + (∑ i : Fin n, (p.1 i - q.1 i) ^ 2) /
        (2 * p.1 ⟨0, by omega⟩ * q.1 ⟨0, by omega⟩))
    ∀ f : H → H,
      (∃ l : ℝ, 0 < l ∧ ∀ p q : H, d (f p) (f q) = l * d p q) →
      ∀ p q : H, d (f p) (f q) = d p q := by
  intro H d f ⟨l, hl, hf⟩
  have hn0 : 0 < n := by omega
  let e := upperHalfSpaceToHyperboloid hn0
  let F : HyperboloidSpace (EuclideanSpace ℝ (Fin n)) →
      HyperboloidSpace (EuclideanSpace ℝ (Fin n)) := fun x ↦ e (f (e.symm x))
  have hF_sim : ∀ x y, dist (F x) (F y) = l * dist x y := by
    intro x y
    dsimp [F, e]
    rw [dist_upperHalfSpaceToHyperboloid hn0]
    have hx : x = upperHalfSpaceToHyperboloid hn0 ((upperHalfSpaceToHyperboloid hn0).symm x) :=
      ((upperHalfSpaceToHyperboloid hn0).apply_symm_apply x).symm
    have hy : y = upperHalfSpaceToHyperboloid hn0 ((upperHalfSpaceToHyperboloid hn0).symm y) :=
      ((upperHalfSpaceToHyperboloid hn0).apply_symm_apply y).symm
    conv_rhs => rw [hx, hy, dist_upperHalfSpaceToHyperboloid hn0]
    exact hf _ _
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₂ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  have horth : ⟪e₁, e₂⟫ = 0 := by
    simp only [e₁, e₂, EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply,
      conj_trivial, one_mul]
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; norm_num at this
    simp [hne]
  have hF_iso : Isometry F := (HyperboloidSpace.isometry_of_similarity he₁ he₂ horth hl hF_sim).2
  intro p q
  have h1 := hF_iso.dist_eq (e p) (e q)
  dsimp [F, e] at h1
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, dist_upperHalfSpaceToHyperboloid hn0,
    dist_upperHalfSpaceToHyperboloid hn0] at h1
  exact h1

/-- Sharpness witness for `n = 1`: on the one-dimensional upper half-space
`H₁ = {x : Fin 1 → ℝ // 0 < x 0}`, the map `x ↦ x ^ 2` is a bijective strict `2`-similarity that
is not an isometry. -/
theorem exists_nonisometric_similarity_one_dim :
    let H := {x : Fin 1 → ℝ // 0 < x ⟨0, by omega⟩}
    let d : H → H → ℝ := fun p q ↦
      Real.arcosh (1 + (∑ i : Fin 1, (p.1 i - q.1 i) ^ 2) /
        (2 * p.1 ⟨0, by omega⟩ * q.1 ⟨0, by omega⟩))
    ∃ f : H → H, Function.Bijective f ∧
      (∀ p q : H, d (f p) (f q) = 2 * d p q) ∧ ∃ p q : H, d (f p) (f q) ≠ d p q := by
  intro H d
  let f : H → H := fun p ↦ ⟨fun i ↦ (p.1 i) ^ 2, sq_pos_of_pos p.2⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun p q hpq ↦ ?_, fun q ↦ ?_⟩
    · ext i
      have hi : (p.1 i) ^ 2 = (q.1 i) ^ 2 := congr_arg (fun r : H ↦ r.1 i) hpq
      have hpi : 0 < p.1 i := by fin_cases i; exact p.2
      have hqi : 0 < q.1 i := by fin_cases i; exact q.2
      nlinarith
    · refine ⟨⟨fun i ↦ Real.sqrt (q.1 i), Real.sqrt_pos.mpr q.2⟩, ?_⟩
      ext i
      have hqi : 0 ≤ q.1 i := by fin_cases i; exact q.2.le
      exact Real.sq_sqrt hqi
  have hd_eq : ∀ p q : H, d p q = |Real.log (p.1 0 / q.1 0)| := by
    intro p q
    have hp : 0 < p.1 0 := p.2
    have hq : 0 < q.1 0 := q.2
    have harg : 1 + (∑ i : Fin 1, (p.1 i - q.1 i) ^ 2) / (2 * p.1 0 * q.1 0) =
        Real.cosh |Real.log (p.1 0 / q.1 0)| := by
      rw [Fin.sum_univ_one, Real.cosh_abs, Real.cosh_eq, Real.exp_neg,
        Real.exp_log (div_pos hp hq)]
      field_simp [hp.ne', hq.ne']; ring
    dsimp [d]; rw [harg, Real.arcosh_cosh (abs_nonneg _)]
  refine ⟨f, hf_bij, fun p q ↦ ?_, ?_⟩
  · rw [hd_eq, hd_eq]
    have hp : 0 < p.1 0 := p.2
    have hq : 0 < q.1 0 := q.2
    have hrat : (f p).1 0 / (f q).1 0 = (p.1 0 / q.1 0) ^ 2 := by dsimp [f]; rw [div_pow]
    rw [hrat, Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · let p : H := ⟨fun _ ↦ 1, by norm_num⟩
    let q : H := ⟨fun _ ↦ Real.exp 1, Real.exp_pos 1⟩
    refine ⟨p, q, ?_⟩
    rw [hd_eq, hd_eq]
    have h1 : (f p).1 0 / (f q).1 0 = (Real.exp 1)⁻¹ ^ 2 := by
      dsimp [f, p, q]; rw [one_pow, one_div, inv_pow]
    have h2 : p.1 0 / q.1 0 = (Real.exp 1)⁻¹ := by dsimp [p, q]; rw [one_div]
    rw [h1, h2, Real.log_pow, Real.log_inv, Real.log_exp]
    norm_num

/-! ### Commutator classification for Möbius transformations of the unit ball -/

/-- A homeomorphism `f` of the closed unit ball `Metric.closedBall (0 : E) 1` is a **ball Möbius
transformation** if it preserves the open unit ball and leaves invariant the hyperbolic chordal
ratio `‖x - y‖² / ((1 - ‖x‖²)(1 - ‖y‖²))` (equivalently, acts as an isometry of the Poincaré ball
model). -/
@[expose] def IsBallMoebius {E : Type*} [NormedAddCommGroup E]
    (f : Equiv.Perm (Metric.closedBall (0 : E) 1)) : Prop :=
  Continuous f ∧ Continuous f.symm ∧
  (∀ x, ‖x.1‖ < 1 ↔ ‖(f x).1‖ < 1) ∧
  ∀ x y, ‖x.1‖ < 1 → ‖y.1‖ < 1 →
    ‖(f x).1 - (f y).1‖ ^ 2 / ((1 - ‖(f x).1‖ ^ 2) * (1 - ‖(f y).1‖ ^ 2)) =
      ‖x.1 - y.1‖ ^ 2 / ((1 - ‖x.1‖ ^ 2) * (1 - ‖y.1‖ ^ 2))

/-- Definitional unfolding of `TauCeti.IsBallMoebius`. -/
lemma isBallMoebius_def {E : Type*} [NormedAddCommGroup E]
    (f : Equiv.Perm (Metric.closedBall (0 : E) 1)) :
    IsBallMoebius f =
      (Continuous f ∧ Continuous f.symm ∧
        (∀ x, ‖x.1‖ < 1 ↔ ‖(f x).1‖ < 1) ∧
        ∀ x y, ‖x.1‖ < 1 → ‖y.1‖ < 1 →
          ‖(f x).1 - (f y).1‖ ^ 2 / ((1 - ‖(f x).1‖ ^ 2) * (1 - ‖(f y).1‖ ^ 2)) =
            ‖x.1 - y.1‖ ^ 2 / ((1 - ‖x.1‖ ^ 2) * (1 - ‖y.1‖ ^ 2))) := rfl

/-- A ball Möbius transformation is **elliptic** if it fixes a point in the open unit ball. -/
@[expose] def IsEllipticBallMoebius {E : Type*} [NormedAddCommGroup E]
    (f : Equiv.Perm (Metric.closedBall (0 : E) 1)) : Prop :=
  ∃ x, ‖x.1‖ < 1 ∧ f x = x

/-- Definitional unfolding of `TauCeti.IsEllipticBallMoebius`. -/
lemma isEllipticBallMoebius_def {E : Type*} [NormedAddCommGroup E]
    (f : Equiv.Perm (Metric.closedBall (0 : E) 1)) :
    IsEllipticBallMoebius f = (∃ x, ‖x.1‖ < 1 ∧ f x = x) := rfl

/-- A ball Möbius transformation is **parabolic** if it fixes no point in the open unit ball and
fixes a unique point on the boundary sphere `‖x‖ = 1`. -/
@[expose] def IsParabolicBallMoebius {E : Type*} [NormedAddCommGroup E]
    (f : Equiv.Perm (Metric.closedBall (0 : E) 1)) : Prop :=
  (∀ x, ‖x.1‖ < 1 → f x ≠ x) ∧ ∃! x, ‖x.1‖ = 1 ∧ f x = x

/-- Definitional unfolding of `TauCeti.IsParabolicBallMoebius`. -/
lemma isParabolicBallMoebius_def {E : Type*} [NormedAddCommGroup E]
    (f : Equiv.Perm (Metric.closedBall (0 : E) 1)) :
    IsParabolicBallMoebius f =
      ((∀ x, ‖x.1‖ < 1 → f x ≠ x) ∧ ∃! x, ‖x.1‖ = 1 ∧ f x = x) := rfl

/-- The identity permutation of the closed unit ball is a ball Möbius transformation. -/
@[simp] theorem isBallMoebius_one {E : Type*} [NormedAddCommGroup E] :
    IsBallMoebius (1 : Equiv.Perm (Metric.closedBall (0 : E) 1)) :=
  ⟨continuous_id, continuous_id, fun _ ↦ Iff.rfl, fun _ _ _ _ ↦ rfl⟩

/-- The inverse of a ball Möbius transformation is a ball Möbius transformation. -/
theorem IsBallMoebius.inv {E : Type*} [NormedAddCommGroup E]
    {f : Equiv.Perm (Metric.closedBall (0 : E) 1)} (hf : IsBallMoebius f) :
    IsBallMoebius f⁻¹ := by
  rcases hf with ⟨hc1, hc2, hball, hdist⟩
  refine ⟨hc2, hc1, ?_, ?_⟩
  · intro x
    have h := hball (f.symm x)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  · intro x y hx hy
    have hx' : ‖(f.symm x).1‖ < 1 := by
      have h := hball (f.symm x); rw [Equiv.apply_symm_apply] at h; exact h.mpr hx
    have hy' : ‖(f.symm y).1‖ < 1 := by
      have h := hball (f.symm y); rw [Equiv.apply_symm_apply] at h; exact h.mpr hy
    have hd := hdist (f.symm x) (f.symm y) hx' hy'
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hd
    exact hd.symm

/-- The composition of two ball Möbius transformations is a ball Möbius transformation. -/
theorem IsBallMoebius.mul {E : Type*} [NormedAddCommGroup E]
    {f g : Equiv.Perm (Metric.closedBall (0 : E) 1)}
    (hf : IsBallMoebius f) (hg : IsBallMoebius g) :
    IsBallMoebius (f * g) := by
  rcases hf with ⟨hf1, hf2, hfball, hfdist⟩
  rcases hg with ⟨hg1, hg2, hgball, hgdist⟩
  refine ⟨hf1.comp hg1, hg2.comp hf2, fun x ↦ (hgball x).trans (hfball (g x)), ?_⟩
  intro x y hx hy
  exact (hfdist (g x) (g y) ((hgball x).mp hx) ((hgball y).mp hy)).trans (hgdist x y hx hy)

private noncomputable def invPoissonKernel {E : Type*} [NormedAddCommGroup E] (p x : E) : ℝ :=
  ‖x - p‖ ^ 2 / (1 - ‖x‖ ^ 2)

private def ballZero {E : Type*} [NormedAddCommGroup E] : Metric.closedBall (0 : E) 1 :=
  ⟨0, by simp only [Metric.mem_closedBall, dist_self, zero_le_one]⟩

private lemma horosphere_kernel_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Equiv.Perm (Metric.closedBall (0 : E) 1)) (p : Metric.closedBall (0 : E) 1)
    (hf : IsBallMoebius f) (hp_norm : ‖p.1‖ = 1) (hfp : f p = p) :
    0 < invPoissonKernel p.1 (f ballZero).1 ∧
    ∀ x : Metric.closedBall (0 : E) 1,
      ‖x.1‖ < 1 →
        invPoissonKernel p.1 (f x).1 =
          invPoissonKernel p.1 (f ballZero).1 * invPoissonKernel p.1 x.1 := by
  rcases hf with ⟨hf_cont, _, hf_ball, hf_dist⟩
  have hzero_norm : ‖(ballZero (E := E)).1‖ < 1 := by simp [ballZero]
  have hf0_lt : ‖(f ballZero).1‖ < 1 := (hf_ball ballZero).mp hzero_norm
  have hf0_denom_pos : 0 < 1 - ‖(f ballZero).1‖ ^ 2 := by nlinarith [norm_nonneg (f ballZero).1]
  have hf0_num_pos : 0 < ‖(f ballZero).1 - p.1‖ ^ 2 := by
    have hne : (f ballZero).1 - p.1 ≠ 0 := fun h ↦ by
      have heq : (f ballZero).1 = p.1 := sub_eq_zero.mp h
      rw [heq, hp_norm] at hf0_lt
      exact lt_irrefl 1 hf0_lt
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  refine ⟨div_pos hf0_num_pos hf0_denom_pos, fun x hx ↦ ?_⟩
  have hfx_lt : ‖(f x).1‖ < 1 := (hf_ball x).mp hx
  have hx_denom_pos : 0 < 1 - ‖x.1‖ ^ 2 := by nlinarith [norm_nonneg x.1]
  have hfx_denom_pos : 0 < 1 - ‖(f x).1‖ ^ 2 := by nlinarith [norm_nonneg (f x).1]
  let t : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by
    dsimp [t]
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hle : ((k : ℝ) + 2)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    linarith
  have ht_lt : ∀ k, t k < 1 := fun k ↦ by
    have hk : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
    dsimp [t]; linarith
  let y : ℕ → Metric.closedBall (0 : E) 1 := fun k ↦
    ⟨t k • p.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (ht_pos k), hp_norm, mul_one]
      exact (ht_lt k).le⟩
  have hy_lt : ∀ k, ‖(y k).1‖ < 1 := fun k ↦ by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos k), hp_norm, mul_one]
    exact ht_lt k
  have ht_tendsto : Tendsto t atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h0
  have hy_val_tendsto : Tendsto (fun k ↦ (y k).1) atTop (𝓝 p.1) := by
    simpa [y] using ht_tendsto.smul_const p.1
  have hy_tendsto : Tendsto y atTop (𝓝 p) := tendsto_subtype_rng.mpr hy_val_tendsto
  have hfy_tendsto : Tendsto (fun k ↦ f (y k)) atTop (𝓝 p) :=
    hfp ▸ (hf_cont.tendsto p).comp hy_tendsto
  have hfy_val_tendsto : Tendsto (fun k ↦ (f (y k)).1) atTop (𝓝 p.1) :=
    tendsto_subtype_rng.mp hfy_tendsto
  have hstep : ∀ k,
      ‖(f x).1 - (f (y k)).1‖ ^ 2 * (1 - ‖x.1‖ ^ 2) *
        ‖(ballZero (E := E)).1 - (y k).1‖ ^ 2 * (1 - ‖(f ballZero).1‖ ^ 2) =
      ‖x.1 - (y k).1‖ ^ 2 * (1 - ‖(f x).1‖ ^ 2) *
        ‖(f ballZero).1 - (f (y k)).1‖ ^ 2 * (1 - ‖(ballZero (E := E)).1‖ ^ 2) := by
    intro k
    have hyk := hy_lt k
    have hfyk : ‖(f (y k)).1‖ < 1 := (hf_ball (y k)).mp hyk
    have hyk_pos : 0 < 1 - ‖(y k).1‖ ^ 2 := by nlinarith [norm_nonneg (y k).1]
    have hfyk_pos : 0 < 1 - ‖(f (y k)).1‖ ^ 2 := by nlinarith [norm_nonneg (f (y k)).1]
    have h0_pos : 0 < 1 - ‖(ballZero (E := E)).1‖ ^ 2 := by simp [ballZero]
    have eq1 := hf_dist x (y k) hx hyk
    have eq2 := hf_dist ballZero (y k) hzero_norm hyk
    rw [div_eq_div_iff (mul_ne_zero hfx_denom_pos.ne' hfyk_pos.ne')
      (mul_ne_zero hx_denom_pos.ne' hyk_pos.ne')] at eq1
    rw [div_eq_div_iff (mul_ne_zero hf0_denom_pos.ne' hfyk_pos.ne')
      (mul_ne_zero h0_pos.ne' hyk_pos.ne')] at eq2
    have hprod :
        (‖(f x).1 - (f (y k)).1‖ ^ 2 * ((1 - ‖x.1‖ ^ 2) * (1 - ‖(y k).1‖ ^ 2))) *
          (‖(ballZero (E := E)).1 - (y k).1‖ ^ 2 * ((1 - ‖(f ballZero).1‖ ^ 2) *
            (1 - ‖(f (y k)).1‖ ^ 2))) =
        (‖x.1 - (y k).1‖ ^ 2 * ((1 - ‖(f x).1‖ ^ 2) * (1 - ‖(f (y k)).1‖ ^ 2))) *
          (‖(f ballZero).1 - (f (y k)).1‖ ^ 2 * ((1 - ‖(ballZero (E := E)).1‖ ^ 2) *
            (1 - ‖(y k).1‖ ^ 2))) := by
      rw [eq1, eq2]
    have hcancel : 0 < (1 - ‖(y k).1‖ ^ 2) * (1 - ‖(f (y k)).1‖ ^ 2) :=
      mul_pos hyk_pos hfyk_pos
    nlinarith only [hprod, hcancel]
  have hL : Tendsto
      (fun k ↦ ‖(f x).1 - (f (y k)).1‖ ^ 2 * (1 - ‖x.1‖ ^ 2) *
        ‖(ballZero (E := E)).1 - (y k).1‖ ^ 2 * (1 - ‖(f ballZero).1‖ ^ 2))
      atTop
      (𝓝 (‖(f x).1 - p.1‖ ^ 2 * (1 - ‖x.1‖ ^ 2) *
        ‖(ballZero (E := E)).1 - p.1‖ ^ 2 * (1 - ‖(f ballZero).1‖ ^ 2))) :=
    ((((tendsto_const_nhds.sub hfy_val_tendsto).norm.pow 2).mul tendsto_const_nhds).mul
      ((tendsto_const_nhds.sub hy_val_tendsto).norm.pow 2)).mul tendsto_const_nhds
  have hR : Tendsto
      (fun k ↦ ‖x.1 - (y k).1‖ ^ 2 * (1 - ‖(f x).1‖ ^ 2) *
        ‖(f ballZero).1 - (f (y k)).1‖ ^ 2 * (1 - ‖(ballZero (E := E)).1‖ ^ 2))
      atTop
      (𝓝 (‖x.1 - p.1‖ ^ 2 * (1 - ‖(f x).1‖ ^ 2) *
        ‖(f ballZero).1 - p.1‖ ^ 2 * (1 - ‖(ballZero (E := E)).1‖ ^ 2))) :=
    ((((tendsto_const_nhds.sub hy_val_tendsto).norm.pow 2).mul tendsto_const_nhds).mul
      ((tendsto_const_nhds.sub hfy_val_tendsto).norm.pow 2)).mul tendsto_const_nhds
  have hlim := tendsto_nhds_unique hL (by simpa only [hstep] using hR)
  have hp0 : ‖(ballZero (E := E)).1 - p.1‖ ^ 2 = 1 := by simp [ballZero, hp_norm]
  have hz0 : 1 - ‖(ballZero (E := E)).1‖ ^ 2 = 1 := by simp [ballZero]
  rw [hp0, hz0, mul_one, mul_one] at hlim
  dsimp [invPoissonKernel]
  rw [div_mul_div_comm,
    div_eq_div_iff hfx_denom_pos.ne' (mul_ne_zero hf0_denom_pos.ne' hx_denom_pos.ne')]
  linarith

private lemma horosphere_pair_midpoint_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    ∃ (z_pt : Metric.closedBall (0 : E) 1) (r : ℝ),
      0 < r ∧ ‖z_pt.1‖ < 1 ∧
      invPoissonKernel a z_pt.1 = r ∧ invPoissonKernel b z_pt.1 = r ∧
      ∀ y : Metric.closedBall (0 : E) 1, ‖y.1‖ < 1 →
        invPoissonKernel a y.1 + invPoissonKernel b y.1 - 2 * r =
          2 * (1 + r) / (1 - ‖y.1‖ ^ 2) * ‖y.1 - z_pt.1‖ ^ 2 := by
  set m := (2 : ℝ)⁻¹ • (a + b)
  set v := (2 : ℝ)⁻¹ • (a - b)
  set r := ‖v‖
  have hr_pos : 0 < r := by
    dsimp [r, v]
    rw [norm_smul, Real.norm_eq_abs]
    have hsub : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
    positivity
  have hmv_sq : ‖m‖ ^ 2 + r ^ 2 = 1 := by
    dsimp [m, r, v]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, norm_add_sq_real,
      norm_sub_sq_real, ha, hb]
    norm_num; ring
  set z_val := (1 + r)⁻¹ • m
  have hr1_pos : 0 < 1 + r := by linarith
  have hz_norm_sq : ‖z_val‖ ^ 2 = (1 - r) / (1 + r) := by
    dsimp [z_val]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr1_pos), mul_pow]
    have hm_sq : ‖m‖ ^ 2 = 1 - r ^ 2 := by linarith
    rw [hm_sq]
    field_simp [hr1_pos.ne']; ring
  have hz_lt_one : ‖z_val‖ < 1 := by
    have hsq : ‖z_val‖ ^ 2 < 1 := by rw [hz_norm_sq, div_lt_one hr1_pos]; linarith
    nlinarith [norm_nonneg z_val]
  set z_pt : Metric.closedBall (0 : E) 1 :=
    ⟨z_val, by rw [Metric.mem_closedBall, dist_zero_right]; exact hz_lt_one.le⟩
  have hfund_sq : ∀ y : E,
      ‖y - a‖ ^ 2 + ‖y - b‖ ^ 2 - 2 * r * (1 - ‖y‖ ^ 2) = 2 * (1 + r) * ‖y - z_val‖ ^ 2 := by
    intro y
    have hya : ‖y - a‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, a⟫ + 1 := by rw [norm_sub_sq_real, ha, one_pow]
    have hyb : ‖y - b‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, b⟫ + 1 := by rw [norm_sub_sq_real, hb, one_pow]
    have hyz : ‖y - z_val‖ ^ 2 =
        ‖y‖ ^ 2 - (1 + r)⁻¹ * (⟪y, a⟫ + ⟪y, b⟫) + (1 - r) / (1 + r) := by
      rw [norm_sub_sq_real, hz_norm_sq]
      dsimp [z_val, m]
      rw [real_inner_smul_right, real_inner_smul_right, inner_add_right]
      ring
    rw [hya, hyb, hyz]
    field_simp [hr1_pos.ne']; ring
  have hfund : ∀ y : Metric.closedBall (0 : E) 1, ‖y.1‖ < 1 →
      invPoissonKernel a y.1 + invPoissonKernel b y.1 - 2 * r =
        2 * (1 + r) / (1 - ‖y.1‖ ^ 2) * ‖y.1 - z_pt.1‖ ^ 2 := by
    intro y hy
    have hpos : 0 < 1 - ‖y.1‖ ^ 2 := by nlinarith [norm_nonneg y.1]
    dsimp [invPoissonKernel, z_pt]
    have h := hfund_sq y.1
    field_simp [hpos.ne']; linarith
  have hPz_sum : invPoissonKernel a z_pt.1 + invPoissonKernel b z_pt.1 = 2 * r := by
    have h := hfund z_pt hz_lt_one
    rw [sub_self, norm_zero] at h
    linarith
  have hPz_eq : invPoissonKernel a z_pt.1 = invPoissonKernel b z_pt.1 := by
    dsimp [invPoissonKernel, z_pt]
    congr 1
    rw [norm_sub_sq_real, norm_sub_sq_real, ha, hb]
    have hinner : ⟪z_val, a⟫ = ⟪z_val, b⟫ := by
      dsimp [z_val, m]
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, ha, hb, real_inner_comm b a]
      ring
    rw [hinner]
  exact ⟨z_pt, r, hr_pos, hz_lt_one, by linarith, by linarith, hfund⟩

/-- **Commutator classification for Möbius transformations with a common fixed point.**
Let `E` be any real inner product space and let `φ, ψ` be ball Möbius transformations of
`Metric.closedBall (0 : E) 1` sharing a common fixed point in the closed ball. Then their
commutator `γ = φ * ψ * φ⁻¹ * ψ⁻¹` is either elliptic or parabolic. -/
theorem commutator_moebius_with_common_fixed_point_elliptic_or_parabolic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ ψ : Equiv.Perm (Metric.closedBall (0 : E) 1))
    (hφ : IsBallMoebius φ) (hψ : IsBallMoebius ψ)
    (h_fix : ∃ x₀ : Metric.closedBall (0 : E) 1, φ x₀ = x₀ ∧ ψ x₀ = x₀) :
    let γ := φ * ψ * φ⁻¹ * ψ⁻¹
    IsEllipticBallMoebius γ ∨ IsParabolicBallMoebius γ := by
  intro γ
  have hγ_moebius : IsBallMoebius γ := ((hφ.mul hψ).mul hφ.inv).mul hψ.inv
  obtain ⟨x₀, hφ₀, hψ₀⟩ := h_fix
  have hφ₀_inv : φ⁻¹ x₀ = x₀ := by
    change φ.symm x₀ = x₀
    conv_lhs => rw [← hφ₀]
    exact Equiv.symm_apply_apply φ x₀
  have hψ₀_inv : ψ⁻¹ x₀ = x₀ := by
    change ψ.symm x₀ = x₀
    conv_lhs => rw [← hψ₀]
    exact Equiv.symm_apply_apply ψ x₀
  have hγ₀ : γ x₀ = x₀ := by
    change φ (ψ (φ⁻¹ (ψ⁻¹ x₀))) = x₀
    rw [hψ₀_inv, hφ₀_inv, hψ₀, hφ₀]
  by_cases h_ell : IsEllipticBallMoebius γ
  · exact Or.inl h_ell
  · refine Or.inr ⟨fun x hx hγx ↦ h_ell ⟨x, hx, hγx⟩, ?_⟩
    have hx₀_le : ‖x₀.1‖ ≤ 1 := by
      have h := x₀.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
    have hx₀_norm : ‖x₀.1‖ = 1 := by
      by_contra hne
      exact h_ell ⟨x₀, lt_of_le_of_ne hx₀_le hne, hγ₀⟩
    refine ⟨x₀, ⟨hx₀_norm, hγ₀⟩, fun x₁ ⟨hx₁_norm, hγ₁⟩ ↦ ?_⟩
    by_contra hx₁_ne
    have hab_ne : x₀.1 ≠ x₁.1 := fun h ↦ hx₁_ne (Subtype.ext h.symm)
    obtain ⟨hcφ_pos, hφ_scale⟩ := horosphere_kernel_scale φ x₀ hφ hx₀_norm hφ₀
    obtain ⟨hcψ_pos, hψ_scale⟩ := horosphere_kernel_scale ψ x₀ hψ hx₀_norm hψ₀
    have hφ_inv_scale : ∀ x : Metric.closedBall (0 : E) 1,
        ‖x.1‖ < 1 → invPoissonKernel x₀.1 (φ⁻¹ x).1 =
          (invPoissonKernel x₀.1 (φ ballZero).1)⁻¹ * invPoissonKernel x₀.1 x.1 := by
      intro x hx
      have hx' : ‖(φ⁻¹ x).1‖ < 1 := (hφ.inv.2.2.1 x).mp hx
      have h := hφ_scale (φ⁻¹ x) hx'
      have hφx : φ (φ⁻¹ x) = x := Equiv.apply_symm_apply φ x
      rw [hφx] at h
      field_simp [hcφ_pos.ne'] at h ⊢
      linarith
    have hψ_inv_scale : ∀ x : Metric.closedBall (0 : E) 1,
        ‖x.1‖ < 1 → invPoissonKernel x₀.1 (ψ⁻¹ x).1 =
          (invPoissonKernel x₀.1 (ψ ballZero).1)⁻¹ * invPoissonKernel x₀.1 x.1 := by
      intro x hx
      have hx' : ‖(ψ⁻¹ x).1‖ < 1 := (hψ.inv.2.2.1 x).mp hx
      have h := hψ_scale (ψ⁻¹ x) hx'
      have hψx : ψ (ψ⁻¹ x) = x := Equiv.apply_symm_apply ψ x
      rw [hψx] at h
      field_simp [hcψ_pos.ne'] at h ⊢
      linarith
    have hγ_x₀_scale : ∀ x : Metric.closedBall (0 : E) 1,
        ‖x.1‖ < 1 → invPoissonKernel x₀.1 (γ x).1 = invPoissonKernel x₀.1 x.1 := by
      intro x hx
      have h1 : ‖(ψ⁻¹ x).1‖ < 1 := (hψ.inv.2.2.1 x).mp hx
      have h2 : ‖(φ⁻¹ (ψ⁻¹ x)).1‖ < 1 := (hφ.inv.2.2.1 _).mp h1
      have h3 : ‖(ψ (φ⁻¹ (ψ⁻¹ x))).1‖ < 1 := (hψ.2.2.1 _).mp h2
      change invPoissonKernel x₀.1 (φ (ψ (φ⁻¹ (ψ⁻¹ x)))).1 = invPoissonKernel x₀.1 x.1
      rw [hφ_scale _ h3, hψ_scale _ h2, hφ_inv_scale _ h1, hψ_inv_scale _ hx]
      field_simp [hcφ_pos.ne', hcψ_pos.ne']
    obtain ⟨hc₁_pos, hγ_x₁_scale⟩ := horosphere_kernel_scale γ x₁ hγ_moebius hx₁_norm hγ₁
    set c₁ := invPoissonKernel x₁.1 (γ ballZero).1
    obtain ⟨z_pt, r, hr_pos, hz_lt_one, hPa_z, hPb_z, hfund⟩ :=
      horosphere_pair_midpoint_identity hx₀_norm hx₁_norm hab_ne
    have hsum_ge : ∀ y : Metric.closedBall (0 : E) 1, ‖y.1‖ < 1 →
        2 * r ≤ invPoissonKernel x₀.1 y.1 + invPoissonKernel x₁.1 y.1 := by
      intro y hy
      have hpos : 0 < 1 - ‖y.1‖ ^ 2 := by nlinarith [norm_nonneg y.1]
      have h := hfund y hy
      have hnn : 0 ≤ 2 * (1 + r) / (1 - ‖y.1‖ ^ 2) * ‖y.1 - z_pt.1‖ ^ 2 := by positivity
      linarith
    have hγz_lt : ‖(γ z_pt).1‖ < 1 := (hγ_moebius.2.2.1 z_pt).mp hz_lt_one
    have hc₁_ge : 1 ≤ c₁ := by
      have h := hsum_ge (γ z_pt) hγz_lt
      rw [hγ_x₀_scale z_pt hz_lt_one, hγ_x₁_scale z_pt hz_lt_one, hPa_z, hPb_z] at h
      nlinarith
    have hγ_inv_z_lt : ‖(γ⁻¹ z_pt).1‖ < 1 := (hγ_moebius.inv.2.2.1 z_pt).mp hz_lt_one
    have hc₁_le : c₁ ≤ 1 := by
      have h := hsum_ge (γ⁻¹ z_pt) hγ_inv_z_lt
      have happly : γ (γ⁻¹ z_pt) = z_pt := Equiv.apply_symm_apply γ z_pt
      have ha_inv : invPoissonKernel x₀.1 (γ⁻¹ z_pt).1 = r := by
        have h0 := hγ_x₀_scale (γ⁻¹ z_pt) hγ_inv_z_lt
        rw [happly, hPa_z] at h0; exact h0.symm
      have hb_inv : c₁ * invPoissonKernel x₁.1 (γ⁻¹ z_pt).1 = r := by
        have h1 := hγ_x₁_scale (γ⁻¹ z_pt) hγ_inv_z_lt
        rw [happly, hPb_z] at h1; exact h1.symm
      nlinarith
    have hc₁_eq : c₁ = 1 := le_antisymm hc₁_le hc₁_ge
    have hγz_sum : invPoissonKernel x₀.1 (γ z_pt).1 + invPoissonKernel x₁.1 (γ z_pt).1 -
        2 * r = 0 := by
      rw [hγ_x₀_scale z_pt hz_lt_one, hγ_x₁_scale z_pt hz_lt_one, hc₁_eq, one_mul, hPa_z, hPb_z]
      ring
    have hγz_eq_val : (γ z_pt).1 = z_pt.1 := by
      have h := hfund (γ z_pt) hγz_lt
      rw [hγz_sum] at h
      have hpos : 0 < 1 - ‖(γ z_pt).1‖ ^ 2 := by nlinarith [norm_nonneg (γ z_pt).1]
      have hfac : 0 < 2 * (1 + r) / (1 - ‖(γ z_pt).1‖ ^ 2) := div_pos (by linarith) hpos
      have hsq : ‖(γ z_pt).1 - z_pt.1‖ ^ 2 = 0 :=
        (mul_eq_zero.mp h.symm).resolve_left hfac.ne'
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    exact h_ell ⟨z_pt, hz_lt_one, Subtype.ext hγz_eq_val⟩

/-! ### Positive and negative witnesses for ball Möbius classification -/

/-- Positive witness: the identity on the closed unit ball is an elliptic ball Möbius
transformation (fixing `0`). -/
@[simp] theorem isEllipticBallMoebius_one {E : Type*} [NormedAddCommGroup E] :
    IsEllipticBallMoebius (1 : Equiv.Perm (Metric.closedBall (0 : E) 1)) :=
  ⟨⟨0, by simp⟩, by simp, rfl⟩

/-- Negative witness: the one-dimensional hyperbolic translation `x ↦ (2 x + 1) / (x + 2)` on
`[-1, 1] = Metric.closedBall (0 : ℝ) 1` is a ball Möbius transformation that is neither elliptic
nor parabolic (it fixes `1` and `-1` and no interior point). -/
theorem exists_hyperbolic_ballMoebius :
    ∃ f : Equiv.Perm (Metric.closedBall (0 : ℝ) 1),
      IsBallMoebius f ∧ ¬ IsEllipticBallMoebius f ∧ ¬ IsParabolicBallMoebius f := by
  have habs : ∀ x : Metric.closedBall (0 : ℝ) 1, |x.1| ≤ 1 := fun x ↦ by
    have h := x.2
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
    exact h
  have hmem_fwd : ∀ x : Metric.closedBall (0 : ℝ) 1,
      (2 * x.1 + 1) / (x.1 + 2) ∈ Metric.closedBall (0 : ℝ) 1 := by
    intro x
    have hx := habs x
    have hx1 : -1 ≤ x.1 := (abs_le.mp hx).1
    have hx2 : x.1 ≤ 1 := (abs_le.mp hx).2
    have hden : 0 < x.1 + 2 := by linarith
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    constructor <;> [rw [le_div_iff₀ hden]; rw [div_le_iff₀ hden]] <;> linarith
  have hmem_bwd : ∀ x : Metric.closedBall (0 : ℝ) 1,
      (2 * x.1 - 1) / (2 - x.1) ∈ Metric.closedBall (0 : ℝ) 1 := by
    intro x
    have hx := habs x
    have hx1 : -1 ≤ x.1 := (abs_le.mp hx).1
    have hx2 : x.1 ≤ 1 := (abs_le.mp hx).2
    have hden : 0 < 2 - x.1 := by linarith
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    constructor <;> [rw [le_div_iff₀ hden]; rw [div_le_iff₀ hden]] <;> linarith
  let f : Equiv.Perm (Metric.closedBall (0 : ℝ) 1) :=
    { toFun := fun x ↦ ⟨(2 * x.1 + 1) / (x.1 + 2), hmem_fwd x⟩
      invFun := fun x ↦ ⟨(2 * x.1 - 1) / (2 - x.1), hmem_bwd x⟩
      left_inv := fun x ↦ by
        have hx := habs x
        have h1 : x.1 + 2 ≠ 0 := by linarith [(abs_le.mp hx).1]
        have h2 : 2 - (2 * x.1 + 1) / (x.1 + 2) ≠ 0 := by
          have : 2 - (2 * x.1 + 1) / (x.1 + 2) = 3 / (x.1 + 2) := by field_simp [h1]; ring
          rw [this]; exact div_ne_zero (by norm_num) h1
        apply Subtype.ext; dsimp; field_simp [h1, h2]; ring
      right_inv := fun x ↦ by
        have hx := habs x
        have h1 : 2 - x.1 ≠ 0 := by linarith [(abs_le.mp hx).2]
        have h2 : (2 * x.1 - 1) / (2 - x.1) + 2 ≠ 0 := by
          have : (2 * x.1 - 1) / (2 - x.1) + 2 = 3 / (2 - x.1) := by field_simp [h1]; ring
          rw [this]; exact div_ne_zero (by norm_num) h1
        apply Subtype.ext; dsimp; field_simp [h1, h2]; ring }
  have hmoeb : IsBallMoebius f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.mul continuous_subtype_val).add continuous_const).div
        (continuous_subtype_val.add continuous_const) fun x ↦ by
          linarith [(abs_le.mp (habs x)).1]
    · refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.mul continuous_subtype_val).sub continuous_const).div
        (continuous_const.sub continuous_subtype_val) fun x ↦ by
          linarith [(abs_le.mp (habs x)).2]
    · intro x
      have hx := habs x
      have hden : 0 < x.1 + 2 := by linarith [(abs_le.mp hx).1]
      simp only [Real.norm_eq_abs, f, Equiv.coe_fn_mk]
      rw [abs_lt, abs_lt]
      constructor
      · intro ⟨h1, h2⟩
        constructor <;> [rw [lt_div_iff₀ hden]; rw [div_lt_iff₀ hden]] <;> linarith
      · intro ⟨h1, h2⟩
        rw [lt_div_iff₀ hden] at h1
        rw [div_lt_iff₀ hden] at h2
        constructor <;> linarith
    · intro x y hx hy
      have hdx : x.1 + 2 ≠ 0 := by linarith [(abs_le.mp (habs x)).1]
      have hdy : y.1 + 2 ≠ 0 := by linarith [(abs_le.mp (habs y)).1]
      have h1x : 1 - x.1 ^ 2 ≠ 0 := by
        rw [Real.norm_eq_abs] at hx; nlinarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
      have h1y : 1 - y.1 ^ 2 ≠ 0 := by
        rw [Real.norm_eq_abs] at hy; nlinarith [(abs_lt.mp hy).1, (abs_lt.mp hy).2]
      have hfx1 : 1 - ((2 * x.1 + 1) / (x.1 + 2)) ^ 2 = 3 * (1 - x.1 ^ 2) / (x.1 + 2) ^ 2 := by
        field_simp [hdx]; ring
      have hfy1 : 1 - ((2 * y.1 + 1) / (y.1 + 2)) ^ 2 = 3 * (1 - y.1 ^ 2) / (y.1 + 2) ^ 2 := by
        field_simp [hdy]; ring
      simp only [Real.norm_eq_abs, sq_abs, f, Equiv.coe_fn_mk]
      rw [hfx1, hfy1]
      field_simp [hdx, hdy, h1x, h1y]; ring
  refine ⟨f, hmoeb, ?_, ?_⟩
  · rintro ⟨x, hx, hfx⟩
    have hval := congrArg Subtype.val hfx
    dsimp [f] at hval
    rw [Real.norm_eq_abs, abs_lt] at hx
    have hden : x.1 + 2 ≠ 0 := by linarith
    rw [div_eq_iff hden] at hval
    nlinarith
  · rintro ⟨_, p, hp, huniq⟩
    let p₁ : Metric.closedBall (0 : ℝ) 1 := ⟨1, by simp⟩
    let p₂ : Metric.closedBall (0 : ℝ) 1 := ⟨-1, by simp⟩
    have h1 : p₁ = p := huniq p₁ ⟨by simp [p₁], Subtype.ext (by dsimp [f, p₁]; norm_num)⟩
    have h2 : p₂ = p := huniq p₂ ⟨by simp [p₂], Subtype.ext (by dsimp [f, p₂]; norm_num)⟩
    have heq : (1 : ℝ) = -1 := congrArg Subtype.val (h1.trans h2.symm)
    norm_num at heq

end TauCeti
