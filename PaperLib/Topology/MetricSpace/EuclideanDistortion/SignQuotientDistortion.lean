module

public import PaperLib.Topology.MetricSpace.EuclideanDistortion.DiscreteCirclePoincare

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Orthogonal-Splitting Reduction and Sign-Inversion Orbit Distortion

This module provides an orthogonal-complement reduction for isometric linear group actions and
computes sharp Hilbertian bi-Lipschitz distortion bounds for sign-inversion (`|G| ≤ 2`) orbit
quotients under standard Lean axioms:

1. **Orthogonal-splitting reduction**
   (`Metric.hilbertDistortion_orbitRelQuotient_eq_orthogonalComplement`): if an additive isometric
   group action fixes a finite-dimensional subspace $V_+ \le V$ pointwise and stabilizes
   $V_+^\perp$, then $c_2(V / G) = c_2(V_+^\perp / G)$.
2. **Degree-$2$ normalized symmetric-tensor lift** (`Metric.signQuotientLift`,
   `Metric.signQuotientLift_def`, `Metric.signQuotientLift_zero`, `Metric.signQuotientLift_neg`,
   `Metric.signQuotientLift_dist_bounds`): the map $x \mapsto (x \otimes x)/\|x\|$ embeds
   $\mathbb{R}^d / \mathbb{Z}^\times$ with distortion at most $\sqrt{2}$.
3. **Order-$\le 2$ group-action upper bound and exact planar evaluation**
   (`Metric.hilbertDistortion_orbitRelQuotient_units_int_euclidean_le`,
   `Metric.hilbertDistortion_orbitRelQuotient_neg_involution_le`,
   `Metric.hilbertDistortion_orbitRelQuotient_units_int_euclidean_two`):
   every finite-dimensional orthogonal representation of a group of order at most $2$ satisfies
   $c_2(V / G) \le \sqrt{2}$, and $c_2(\mathbb{R}^2 / \mathbb{Z}^\times) = \sqrt{2}$.
-/

public section

open Filter Function Set
open scoped ENNReal InnerProductSpace MulAction NNReal PaperLib.MulAction Topology

namespace Metric

universe u

/-! ### Orthogonal-Splitting Reduction for Isometric Representations -/

section OrthogonalSplit

/-- If an additive isometric action of `G` on a finite-dimensional real inner product space `V`
fixes a subspace `Vp` pointwise and stabilizes `Vpᗮ`, then `c₂(V / G) = c₂(Vpᗮ / G)`. -/
theorem hilbertDistortion_orbitRelQuotient_eq_orthogonalComplement
    {G : Type*} [Group G] {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MulAction G V] [IsIsometricSMul G V]
    (hadd : ∀ (g : G) (u v : V), g • (u + v) = g • u + g • v)
    (Vp : Submodule ℝ V)
    (hVp_fix : ∀ (g : G) (v : V), v ∈ Vp → g • v = v)
    (hVm_inv : ∀ (g : G) (v : V), v ∈ Vpᗮ → g • v ∈ Vpᗮ) :
    let m : MulAction G ↥Vpᗮ :=
      { smul := fun g v ↦ ⟨g • v.1, hVm_inv g v.1 v.2⟩
        one_smul := fun ⟨v, _⟩ ↦ Subtype.ext (one_smul G v)
        mul_smul := fun g₁ g₂ ⟨v, _⟩ ↦ Subtype.ext (mul_smul g₁ g₂ v) }
    let iso : @IsIsometricSMul G ↥Vpᗮ _ m.toSMul :=
      ⟨fun g ↦ Isometry.of_dist_eq fun u v ↦ by
        change dist (g • u.1) (g • v.1) = dist u.1 v.1
        exact dist_smul g u.1 v.1⟩
    hilbertDistortion (MulAction.orbitRel.Quotient G V) =
      @hilbertDistortion (MulAction.orbitRel.Quotient G ↥Vpᗮ)
        (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G ↥Vpᗮ _ _ m iso) := by
  intro m iso
  let e : V ≃ᵢ ProdL2 ↥Vpᗮ ↥Vp :=
    { toEquiv :=
        { toFun := fun v ↦ ⟨Vpᗮ.orthogonalProjectionOnto v, Vp.orthogonalProjectionOnto v⟩
          invFun := fun p ↦ p.fst.1 + p.snd.1
          left_inv := fun v ↦ by
            have hsum := Vp.starProjection_add_starProjection_orthogonal v
            rw [← Vp.coe_orthogonalProjectionOnto_apply, ← Vpᗮ.coe_orthogonalProjectionOnto_apply]
              at hsum
            rw [add_comm] at hsum
            exact hsum
          right_inv := fun ⟨u, w⟩ ↦ by
            have hu : Vp.orthogonalProjectionOnto (u.1 + w.1) = w := by
              rw [map_add, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal u.2,
                zero_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
            have hw : Vpᗮ.orthogonalProjectionOnto (u.1 + w.1) = u := by
              rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
                Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero w.2, add_zero]
            ext <;> [exact congrArg Subtype.val hw; exact congrArg Subtype.val hu] }
      isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
        refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
        rw [ProdL2.dist_sq_eq]
        have heq := (Submodule.orthogonalDecomposition Vp).isometry.dist_eq u v
        have hsq : dist (Vp.orthogonalDecomposition u) (Vp.orthogonalDecomposition v) ^ 2 =
            dist (Vp.orthogonalProjectionOnto u) (Vp.orthogonalProjectionOnto v) ^ 2 +
            dist (Vpᗮ.orthogonalProjectionOnto u) (Vpᗮ.orthogonalProjectionOnto v) ^ 2 := by
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
          simp [Submodule.orthogonalDecomposition_apply]
        rw [← heq, hsq]
        ring }
  have he_eq : ∀ (g : G) (v : V),
      e (g • v) = @HSMul.hSMul G (ProdL2 ↥Vpᗮ ↥Vp) (ProdL2 ↥Vpᗮ ↥Vp)
        (@instHSMul G (ProdL2 ↥Vpᗮ ↥Vp)
          (@MulAction.instSMulProdL2Trivial G ↥Vpᗮ ↥Vp m.toSMul)) g (e v) := by
    intro g v
    have hv_split : v =
        (Vpᗮ.orthogonalProjectionOnto v).1 + (Vp.orthogonalProjectionOnto v).1 := by
      have hsum := Vp.starProjection_add_starProjection_orthogonal v
      rw [← Vp.coe_orthogonalProjectionOnto_apply, ← Vpᗮ.coe_orthogonalProjectionOnto_apply]
        at hsum
      rw [add_comm] at hsum
      exact hsum.symm
    have hgv_split : g • v =
        g • (Vpᗮ.orthogonalProjectionOnto v).1 + (Vp.orthogonalProjectionOnto v).1 := by
      calc g • v
          = g • ((Vpᗮ.orthogonalProjectionOnto v).1 + (Vp.orthogonalProjectionOnto v).1) :=
            congrArg (g • ·) hv_split
        _ = g • (Vpᗮ.orthogonalProjectionOnto v).1 + g • (Vp.orthogonalProjectionOnto v).1 :=
            hadd g _ _
        _ = g • (Vpᗮ.orthogonalProjectionOnto v).1 + (Vp.orthogonalProjectionOnto v).1 := by
            rw [hVp_fix g _ (Vp.orthogonalProjectionOnto v).2]
    have h1 : Vp.orthogonalProjectionOnto (g • v) = Vp.orthogonalProjectionOnto v := by
      rw [hgv_split, map_add,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (hVm_inv g _ (Vpᗮ.orthogonalProjectionOnto v).2),
        zero_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    have h2 : Vpᗮ.orthogonalProjectionOnto (g • v) =
        @HSMul.hSMul G ↥Vpᗮ ↥Vpᗮ (@instHSMul G ↥Vpᗮ m.toSMul) g
          (Vpᗮ.orthogonalProjectionOnto v) := by
      rw [hgv_split, map_add,
        (Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
          (Vp.orthogonalProjectionOnto v).2),
        add_zero]
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        ⟨g • (Vpᗮ.orthogonalProjectionOnto v).1, hVm_inv g _ (Vpᗮ.orthogonalProjectionOnto v).2⟩
    change (⟨Vpᗮ.orthogonalProjectionOnto (g • v), Vp.orthogonalProjectionOnto (g • v)⟩ :
        ProdL2 ↥Vpᗮ ↥Vp) =
      ⟨@HSMul.hSMul G ↥Vpᗮ ↥Vpᗮ (@instHSMul G ↥Vpᗮ m.toSMul) g
          (Vpᗮ.orthogonalProjectionOnto v),
        Vp.orthogonalProjectionOnto v⟩
    rw [h1, h2]
  have heq1 := @hilbertDistortion_orbitRelQuotient_eq_of_equivariant G V G (ProdL2 ↥Vpᗮ ↥Vp)
    _ _ _ _ _ _ (@MulAction.instMulActionProdL2Trivial G ↥Vpᗮ ↥Vp _ m)
    (@MulAction.instIsIsometricSMulProdL2Trivial G ↥Vpᗮ ↥Vp _ _ _ m iso)
    (MulEquiv.refl G) e fun g v ↦ he_eq g v
  have hprod := @hilbertDistortion_orbitRelQuotient_prodL2_trivial G ↥Vpᗮ ↥Vp _ _ _ _ _ m iso
  rw [heq1, hprod, hilbertDistortion_hilbertSpace]
  exact max_eq_left (@one_le_hilbertDistortion _
    (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G ↥Vpᗮ _ _ m iso))

end OrthogonalSplit

/-! ### Sign-Inversion Orbit Quotients (`|G| ≤ 2`) -/

section SignQuotientUpperBound

/-- Degree-$2$ normalized symmetric-tensor lift $x \mapsto (x \otimes x) / \|x\|$ from
`EuclideanSpace ℝ (Fin d)` into `EuclideanSpace ℝ (Fin d × Fin d)`. -/
@[expose]
noncomputable def signQuotientLift {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d × Fin d) :=
  @ite _ (x = 0) (Classical.propDecidable _) 0
    (WithLp.toLp 2 fun p : Fin d × Fin d ↦ (x.ofLp p.1 * x.ofLp p.2) / ‖x‖)

theorem signQuotientLift_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    signQuotientLift x =
      @ite _ (x = 0) (Classical.propDecidable _) 0
        (WithLp.toLp 2 fun p : Fin d × Fin d ↦ (x.ofLp p.1 * x.ofLp p.2) / ‖x‖) := rfl

@[simp]
theorem signQuotientLift_zero {d : ℕ} : signQuotientLift (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  classical
  simp [signQuotientLift_def]

@[simp]
theorem signQuotientLift_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    signQuotientLift (-x) = signQuotientLift x := by
  classical
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [signQuotientLift_def, ite_eq_right hnx, signQuotientLift_def, ite_eq_right hx]
    ext p
    simp [norm_neg]

private lemma norm_sq_signQuotientLift {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖signQuotientLift x‖ ^ 2 = ‖x‖ ^ 2 := by
  classical
  by_cases hx : x = 0
  · subst hx; simp
  · rw [signQuotientLift_def, ite_eq_right hx, EuclideanSpace.real_norm_sq_eq]
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsum : (∑ p : Fin d × Fin d, (x.ofLp p.1 * x.ofLp p.2 / ‖x‖) ^ 2) =
        (∑ i : Fin d, x.ofLp i ^ 2) * (∑ j : Fin d, x.ofLp j ^ 2) / ‖x‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [div_pow, ← Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum, ← EuclideanSpace.real_norm_sq_eq]
    field_simp [hnorm.ne']

private lemma inner_signQuotientLift {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ⟪signQuotientLift x, signQuotientLift y⟫_ℝ = ⟪x, y⟫_ℝ ^ 2 / (‖x‖ * ‖y‖) := by
  classical
  rw [signQuotientLift_def, ite_eq_right hx, signQuotientLift_def, ite_eq_right hy,
    PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
  have hinner : ⟪x, y⟫_ℝ = ∑ i : Fin d, x.ofLp i * y.ofLp i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [hinner]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  calc ∑ i : Fin d, ∑ j : Fin d,
        (y.ofLp i * y.ofLp j / ‖y‖) * (x.ofLp i * x.ofLp j / ‖x‖)
      = (∑ i : Fin d, x.ofLp i * y.ofLp i) * (∑ j : Fin d, x.ofLp j * y.ofLp j) /
          (‖x‖ * ‖y‖) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = (∑ i : Fin d, x.ofLp i * y.ofLp i) ^ 2 / (‖x‖ * ‖y‖) := by ring

/-- Explicit two-sided bi-Lipschitz distortion bounds
$d([x],[y]) \le \|\phi(x)-\phi(y)\| \le \sqrt{2}\,d([x],[y])$ for `Metric.signQuotientLift` on
`EuclideanSpace ℝ (Fin d) / ℤˣ`. -/
theorem signQuotientLift_dist_bounds {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    PaperLib.MulAction.orbitDist ℤˣ (Quotient.mk (MulAction.orbitRel ℤˣ _) x)
        (Quotient.mk (MulAction.orbitRel ℤˣ _) y) ≤
      dist (signQuotientLift x) (signQuotientLift y) ∧
    dist (signQuotientLift x) (signQuotientLift y) ≤
      Real.sqrt 2 * PaperLib.MulAction.orbitDist ℤˣ (Quotient.mk (MulAction.orbitRel ℤˣ _) x)
        (Quotient.mk (MulAction.orbitRel ℤˣ _) y) := by
  have horb : PaperLib.MulAction.orbitDist ℤˣ (Quotient.mk (MulAction.orbitRel ℤˣ _) x)
        (Quotient.mk (MulAction.orbitRel ℤˣ _) y) = min ‖x - y‖ ‖x + y‖ := by
    rw [PaperLib.MulAction.orbitDist_mk]
    have hrange : (Set.range fun u : ℤˣ ↦ dist (u • x) y) = {‖x - y‖, ‖x + y‖} := by
      ext r
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, rfl⟩
        rcases Int.units_eq_one_or u with rfl | rfl
        · left; simp [dist_eq_norm]
        · right
          rw [Units.neg_smul, one_smul, dist_eq_norm, ← norm_neg]
          congr 1
          abel
      · rintro (rfl | rfl)
        · exact ⟨1, by simp [dist_eq_norm]⟩
        · exact ⟨-1, by
            rw [Units.neg_smul, one_smul, dist_eq_norm, ← norm_neg]
            congr 1
            abel⟩
    rw [hrange, csInf_pair]
  rw [horb]
  have hmin_nonneg : 0 ≤ min ‖x - y‖ ‖x + y‖ := le_min (norm_nonneg _) (norm_nonneg _)
  have hmin_sq : (min ‖x - y‖ ‖x + y‖) ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * |⟪x, y⟫_ℝ| := by
    have hm1 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
    have hm2 : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_add_sq_real x y
    rcases le_total 0 ⟪x, y⟫_ℝ with hpos | hneg
    · have hle : ‖x - y‖ ≤ ‖x + y‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
      rw [min_eq_left hle, hm1, abs_of_nonneg hpos]
      ring
    · have hle : ‖x + y‖ ≤ ‖x - y‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
      rw [min_eq_right hle, hm2, abs_of_nonpos hneg]
      ring
  have hdist_sq : dist (signQuotientLift x) (signQuotientLift y) ^ 2 =
      ‖signQuotientLift x‖ ^ 2 - 2 * ⟪signQuotientLift x, signQuotientLift y⟫_ℝ +
        ‖signQuotientLift y‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real]
  by_cases hx : x = 0
  · subst hx
    simp only [zero_sub, zero_add, norm_neg, min_self, signQuotientLift_zero, dist_zero_left]
    have hnorm : ‖signQuotientLift y‖ = ‖y‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_signQuotientLift y)
    rw [hnorm]
    exact ⟨le_rfl, le_mul_of_one_le_left (norm_nonneg _)
      (Real.le_sqrt_of_sq_le (by norm_num))⟩
  · by_cases hy : y = 0
    · subst hy
      simp only [sub_zero, add_zero, min_self, signQuotientLift_zero, dist_zero_right]
      have hnorm : ‖signQuotientLift x‖ = ‖x‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_signQuotientLift x)
      rw [hnorm]
      exact ⟨le_rfl, le_mul_of_one_le_left (norm_nonneg _)
        (Real.le_sqrt_of_sq_le (by norm_num))⟩
    · have hdist_val : dist (signQuotientLift x) (signQuotientLift y) ^ 2 =
          ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (|⟪x, y⟫_ℝ| ^ 2 / (‖x‖ * ‖y‖)) := by
        rw [hdist_sq, norm_sq_signQuotientLift x, norm_sq_signQuotientLift y,
          inner_signQuotientLift hx hy, sq_abs]
        ring
      have ha : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hb : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hc0 : 0 ≤ |⟪x, y⟫_ℝ| := abs_nonneg _
      have hcs : |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
      have hlo_sq : (min ‖x - y‖ ‖x + y‖) ^ 2 ≤
          dist (signQuotientLift x) (signQuotientLift y) ^ 2 := by
        rw [hmin_sq, hdist_val]
        have hdiv : |⟪x, y⟫_ℝ| ^ 2 / (‖x‖ * ‖y‖) ≤ |⟪x, y⟫_ℝ| := by
          rw [div_le_iff₀ (mul_pos ha hb)]
          nlinarith
        linarith
      have hhi_sq : dist (signQuotientLift x) (signQuotientLift y) ^ 2 ≤
          (Real.sqrt 2 * min ‖x - y‖ ‖x + y‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), hmin_sq, hdist_val, sub_le_iff_le_add]
        have hdiff_nonneg : 0 ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖x‖ * ‖y‖) -
            4 * (‖x‖ * ‖y‖) * |⟪x, y⟫_ℝ| + 2 * |⟪x, y⟫_ℝ| ^ 2 := by
          nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ * ‖y‖ - |⟪x, y⟫_ℝ|)]
        have hdiv : 0 ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) - 4 * |⟪x, y⟫_ℝ| +
            2 * (|⟪x, y⟫_ℝ| ^ 2 / (‖x‖ * ‖y‖)) := by
          rw [← mul_le_mul_iff_left₀ (mul_pos ha hb)]
          calc (0 : ℝ) * (‖x‖ * ‖y‖) = 0 := zero_mul _
            _ ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖x‖ * ‖y‖) -
                4 * (‖x‖ * ‖y‖) * |⟪x, y⟫_ℝ| + 2 * |⟪x, y⟫_ℝ| ^ 2 := hdiff_nonneg
            _ = (‖x‖ ^ 2 + ‖y‖ ^ 2 - 4 * |⟪x, y⟫_ℝ| +
                2 * (|⟪x, y⟫_ℝ| ^ 2 / (‖x‖ * ‖y‖))) * (‖x‖ * ‖y‖) := by
              field_simp [(mul_pos ha hb).ne']
        linarith
      exact ⟨(sq_le_sq₀ hmin_nonneg dist_nonneg).mp hlo_sq,
        (sq_le_sq₀ dist_nonneg (by positivity)).mp hhi_sq⟩

/-- Upper bound $c_2(\mathbb{R}^d / \mathbb{Z}^\times) \le \sqrt{2}$ for every dimension `d`. -/
theorem hilbertDistortion_orbitRelQuotient_units_int_euclidean_le (d : ℕ) :
    hilbertDistortion (MulAction.orbitRel.Quotient ℤˣ (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal (Real.sqrt 2) := by
  have hsqrt : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  let f : MulAction.orbitRel.Quotient ℤˣ (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d × Fin d) :=
    orbitDescend (G := ℤˣ) signQuotientLift fun u x ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl
      · simp
      · simp [Units.neg_smul]
  refine hilbertDistortion_le_of_isBiLipschitzDistortion hsqrt (f := f) ?_
  refine IsBiLipschitzDistortion.of_dist_bounds zero_lt_one (by rw [div_one]) fun q₁ q₂ ↦ ?_
  refine Quotient.inductionOn₂ q₁ q₂ fun x y ↦ ?_
  rw [one_mul]
  dsimp only [f]
  rw [orbitDescend_mk, orbitDescend_mk]
  exact signQuotientLift_dist_bounds x y

/-- Any linear isometric action of a group `G` of order at most `2` on a finite-dimensional real
inner product space `V` has quotient distortion at most `ENNReal.ofReal (Real.sqrt 2)`. -/
theorem hilbertDistortion_orbitRelQuotient_neg_involution_le
    {G : Type*} [Group G] {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MulAction G V] [IsIsometricSMul G V]
    (hlin : ∀ g : G, IsLinearMap ℝ fun v : V ↦ g • v)
    (hord : ∃ σ : G, σ * σ = 1 ∧ ∀ g : G, g = 1 ∨ g = σ) :
    hilbertDistortion (MulAction.orbitRel.Quotient G V) ≤ ENNReal.ofReal (Real.sqrt 2) := by
  classical
  obtain ⟨σ, hσ2, hG⟩ := hord
  let T : V →ₗ[ℝ] V := (hlin σ).mk' _
  have hT_apply : ∀ v : V, T v = σ • v := fun _ ↦ rfl
  have hT_sq : ∀ v : V, T (T v) = v := fun v ↦ by
    rw [hT_apply, hT_apply, ← mul_smul, hσ2, one_smul]
  have hT_norm : ∀ v : V, ‖T v‖ = ‖v‖ := fun v ↦ by
    have h := (isometry_smul V σ).dist_eq v 0
    have h0 : σ • (0 : V) = 0 := T.map_zero
    rw [h0, dist_zero_right, dist_zero_right] at h
    rw [hT_apply, h]
  have hT_inner : ∀ u v : V, ⟪T u, T v⟫_ℝ = ⟪u, v⟫_ℝ := fun u v ↦ by
    have h1 := norm_add_sq_real (T u) (T v)
    have h2 := norm_add_sq_real u v
    rw [← map_add T u v, hT_norm, hT_norm, hT_norm] at h1
    linarith
  let Vp : Submodule ℝ V := LinearMap.eqLocus T LinearMap.id
  have hVp_mem : ∀ v : V, v ∈ Vp ↔ T v = v := fun _ ↦ Iff.rfl
  have hVm_mem : ∀ v : V, v ∈ Vpᗮ ↔ T v = -v := fun v ↦ by
    constructor
    · intro hv
      let vplus : V := (1 / 2 : ℝ) • (v + T v)
      have hvplus : vplus ∈ Vp := by
        rw [hVp_mem]
        simp only [vplus, map_smul, map_add, hT_sq]
        rw [add_comm]
      have h0 : ⟪v, vplus⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal Vp v).mp hv vplus hvplus
      have hT0 : ⟪T v, vplus⟫_ℝ = 0 := by
        calc ⟪T v, vplus⟫_ℝ = ⟪T v, T vplus⟫_ℝ := by rw [(hVp_mem vplus).mp hvplus]
          _ = ⟪v, vplus⟫_ℝ := hT_inner v vplus
          _ = 0 := h0
      have hnorm0 : 2 * ‖vplus‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        have hadd : vplus = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • T v := by
          simp only [vplus, smul_add]
        calc 2 * ⟪vplus, vplus⟫_ℝ
            = 2 * ⟪(1 / 2 : ℝ) • v + (1 / 2 : ℝ) • T v, vplus⟫_ℝ := by rw [← hadd]
          _ = 2 * ((1 / 2 : ℝ) * ⟪v, vplus⟫_ℝ + (1 / 2 : ℝ) * ⟪T v, vplus⟫_ℝ) := by
              rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real]
          _ = 0 := by rw [h0, hT0]; ring
      have hvplus0 : vplus = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖vplus‖])
      have hvT0 : v + T v = 0 := by
        have := congrArg ((2 : ℝ) • ·) hvplus0
        simpa [vplus, smul_smul] using this
      exact eq_neg_of_add_eq_zero_right hvT0
    · intro hTv
      rw [Submodule.mem_orthogonal']
      intro w hw
      have hww : T w = w := (hVp_mem w).mp hw
      have hinner : ⟪w, v⟫_ℝ = -⟪w, v⟫_ℝ := by
        calc ⟪w, v⟫_ℝ = ⟪T w, T v⟫_ℝ := (hT_inner w v).symm
          _ = ⟪w, -v⟫_ℝ := by rw [hww, hTv]
          _ = -⟪w, v⟫_ℝ := inner_neg_right w v
      rw [real_inner_comm]
      linarith
  have hadd : ∀ (g : G) (u v : V), g • (u + v) = g • u + g • v := fun g u v ↦
    (hlin g).map_add u v
  have hVp_fix : ∀ (g : G) (v : V), v ∈ Vp → g • v = v := fun g v hv ↦ by
    rcases hG g with rfl | rfl
    · exact one_smul G v
    · rw [← hT_apply, (hVp_mem v).mp hv]
  have hVm_inv : ∀ (g : G) (v : V), v ∈ Vpᗮ → g • v ∈ Vpᗮ := fun g v hv ↦ by
    rcases hG g with rfl | rfl
    · simpa only [one_smul] using hv
    · rw [← hT_apply, (hVm_mem v).mp hv]; exact Vpᗮ.neg_mem hv
  have hsplit := hilbertDistortion_orbitRelQuotient_eq_orthogonalComplement
    hadd Vp hVp_fix hVm_inv
  dsimp only at hsplit
  rw [hsplit]
  let m : MulAction G ↥Vpᗮ :=
    { smul := fun g v ↦ ⟨g • v.1, hVm_inv g v.1 v.2⟩
      one_smul := fun ⟨v, _⟩ ↦ Subtype.ext (one_smul G v)
      mul_smul := fun g₁ g₂ ⟨v, _⟩ ↦ Subtype.ext (mul_smul g₁ g₂ v) }
  let iso : @IsIsometricSMul G ↥Vpᗮ _ m.toSMul :=
    ⟨fun g ↦ Isometry.of_dist_eq fun u v ↦ by
      change dist (g • u.1) (g • v.1) = dist u.1 v.1
      exact dist_smul g u.1 v.1⟩
  let b := stdOrthonormalBasis ℝ ↥Vpᗮ
  let d := Module.finrank ℝ ↥Vpᗮ
  by_cases hσ1 : σ = 1
  · have htriv : ∀ (g : G) (v : ↥Vpᗮ),
        @HSMul.hSMul G ↥Vpᗮ ↥Vpᗮ (@instHSMul G ↥Vpᗮ m.toSMul) g v = v := by
      intro g v
      rcases hG g with rfl | rfl
      · exact Subtype.ext (one_smul G v.1)
      · exact Subtype.ext (by rw [hσ1, one_smul])
    have htriv_eq := @hilbertDistortion_orbitRelQuotient_trivial G ↥Vpᗮ _ _ m iso htriv
    rw [htriv_eq, hilbertDistortion_hilbertSpace, ENNReal.one_le_ofReal]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  · let mE : MulAction G (EuclideanSpace ℝ (Fin d)) :=
      { smul := fun g x ↦ if g = 1 then x else -x
        one_smul := fun x ↦ by
          change (if (1 : G) = 1 then x else -x) = x
          simp
        mul_smul := fun g₁ g₂ x ↦ by
          change (if g₁ * g₂ = 1 then x else -x) =
            if g₁ = 1 then (if g₂ = 1 then x else -x) else -(if g₂ = 1 then x else -x)
          rcases hG g₁ with rfl | h1 <;> rcases hG g₂ with rfl | h2
          · simp
          · simp [h2, hσ1]
          · simp [h1, hσ1]
          · simp [h1, h2, hσ2, hσ1] }
    let isoE : @IsIsometricSMul G (EuclideanSpace ℝ (Fin d)) _ mE.toSMul :=
      ⟨fun g ↦ by
        by_cases hg : g = 1
        · refine Isometry.of_dist_eq fun x y ↦ ?_
          change dist (if g = 1 then x else -x) (if g = 1 then y else -y) = dist x y
          simp [hg]
        · refine Isometry.of_dist_eq fun x y ↦ ?_
          change dist (if g = 1 then x else -x) (if g = 1 then y else -y) = dist x y
          simp [hg]⟩
    have hb_iso := @hilbertDistortion_orbitRelQuotient_eq_of_equivariant G ↥Vpᗮ G
      (EuclideanSpace ℝ (Fin d)) _ _ m iso _ _ mE isoE (MulEquiv.refl G)
      b.repr.toIsometryEquiv fun g v ↦ by
      rcases hG g with rfl | hg
      · change b.repr ⟨(1 : G) • v.1, _⟩ = if (1 : G) = 1 then b.repr v else -b.repr v
        simp [one_smul]
      · change b.repr ⟨g • v.1, _⟩ = if g = 1 then b.repr v else -b.repr v
        rw [hg, ite_eq_right hσ1, ← map_neg]
        congr 1
        exact Subtype.ext ((hVm_mem v.1).mp v.2)
    rw [hb_iso]
    let φ : G →* ℤˣ :=
      { toFun := fun g ↦ if g = 1 then 1 else -1
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by
          rcases hG g₁ with rfl | h1 <;> rcases hG g₂ with rfl | h2
          · simp
          · simp [h2, hσ1]
          · simp [h1, hσ1]
          · simp [h1, h2, hσ2, hσ1] }
    have hsub := @hilbertDistortion_orbitRelQuotient_le_of_submetric G (EuclideanSpace ℝ (Fin d))
      ℤˣ (EuclideanSpace ℝ (Fin d)) _ _ mE isoE _ _ _ _ φ id isometry_id
      (fun g x ↦ by
        rcases hG g with rfl | hg
        · change (if (1 : G) = 1 then x else -x) = φ 1 • x
          simp [φ]
        · change (if g = 1 then x else -x) = φ g • x
          rw [hg]
          simp [φ, hσ1, Units.neg_smul])
      (fun x₁ x₂ u ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, by change dist (if (1 : G) = 1 then x₁ else -x₁) x₂ ≤ _; simp⟩
        · exact ⟨σ, by
            change dist (if σ = 1 then x₁ else -x₁) x₂ ≤ dist ((-1 : ℤˣ) • x₁) x₂
            simp [hσ1, Units.neg_smul]⟩)
    exact hsub.trans (hilbertDistortion_orbitRelQuotient_units_int_euclidean_le d)

/-- Exact evaluation $c_2(\mathbb{R}^2 / \mathbb{Z}^\times) = \sqrt{2}$. -/
theorem hilbertDistortion_orbitRelQuotient_units_int_euclidean_two :
    hilbertDistortion (MulAction.orbitRel.Quotient ℤˣ (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal (Real.sqrt 2) := by
  classical
  refine le_antisymm (hilbertDistortion_orbitRelQuotient_units_int_euclidean_le 2) ?_
  let ω₂ : rootsOfUnity 2 ℂ := ⟨-1, by simp [mem_rootsOfUnity]⟩
  have hω₂_ne : ω₂ ≠ 1 := by
    intro h
    have h1 := congrArg (fun x : rootsOfUnity 2 ℂ ↦ ((x : ℂˣ) : ℂ)) h
    norm_num [ω₂] at h1
  have hω₂_sq : ω₂ * ω₂ = 1 := by
    apply Subtype.ext; apply Units.ext; norm_num [ω₂]
  have hcases : ∀ ζ : rootsOfUnity 2 ℂ, ζ = 1 ∨ ζ = ω₂ := by
    intro ζ
    have hsq : ((ζ : ℂˣ) : ℂ) ^ 2 = 1 := by
      have hmem : (ζ : ℂˣ) ^ 2 = 1 := (mem_rootsOfUnity 2 (ζ : ℂˣ)).mp ζ.2
      simpa using congrArg (fun u : ℂˣ ↦ (u : ℂ)) hmem
    rcases sq_eq_one_iff.mp hsq with h | h
    · left; exact Subtype.ext (Units.ext h)
    · right; exact Subtype.ext (Units.ext h)
  let φ : rootsOfUnity 2 ℂ ≃* ℤˣ :=
    { toFun := fun ζ ↦ if ζ = 1 then 1 else -1
      invFun := fun u ↦ if u = 1 then 1 else ω₂
      left_inv := fun ζ ↦ by
        rcases hcases ζ with rfl | rfl <;> simp [hω₂_ne]
      right_inv := fun u ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp [hω₂_ne]
      map_mul' := fun ζ₁ ζ₂ ↦ by
        rcases hcases ζ₁ with rfl | rfl <;> rcases hcases ζ₂ with rfl | rfl
        · simp
        · simp [hω₂_ne]
        · simp [hω₂_ne]
        · simp [hω₂_sq, hω₂_ne] }
  have heq : hilbertDistortion (MulAction.orbitRel.Quotient (rootsOfUnity 2 ℂ) ℂ) =
      hilbertDistortion (MulAction.orbitRel.Quotient ℤˣ (EuclideanSpace ℝ (Fin 2))) := by
    refine hilbertDistortion_orbitRelQuotient_eq_of_equivariant φ
      Complex.orthonormalBasisOneI.repr.toIsometryEquiv fun ζ z ↦ ?_
    rcases hcases ζ with rfl | rfl
    · simp [φ, one_smul]
    · have hsmul : ω₂ • z = -z := by change ((-1 : ℂ) : ℂ) * z = -z; ring
      change Complex.orthonormalBasisOneI.repr (ω₂ • z) =
        φ ω₂ • Complex.orthonormalBasisOneI.repr z
      rw [hsmul, map_neg]
      simp [φ, hω₂_ne, Units.neg_smul]
  rw [← heq]
  exact sqrt_two_le_hilbertDistortion_orbitRelQuotient_rootsOfUnity_two

end SignQuotientUpperBound

end Metric
