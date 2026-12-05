module

public import PaperLib.Topology.MetricSpace.EuclideanDistortion.SignQuotientDistortion

/-!
# Order-$3$ Cyclic Orbit Space Distortion

This module computes the exact Euclidean distortion of $\mathbb{C} / C_3$ and establishes the
sharp upper bound $c_2(V / G) \le 3/2$ for every finite-dimensional orthogonal representation of an
order-$3$ group under standard Lean axioms:

1. **Weighted tensor invariants** (`Metric.cubicQuotientPhi`, `Metric.cubicQuotientPsi`,
   `Metric.cubicQuotientMap`, `Metric.cubicQuotientMap_def`, `Metric.cubicQuotientMap_zero`,
   `Metric.cubicQuotientMap_smul`, `Metric.cubicQuotientMap_dist_bounds`): the map
   $F([u]) = (\frac{\sqrt{3}}{2}\phi(u), \frac{1}{2}\psi(u))$ with
   $\phi(u) = (u \otimes \overline{u})/\|u\|$ and $\psi(u) = u^{\otimes 3}/\|u\|^2$ embeds
   $\mathbb{C}^m / C_3$ with two-sided bounds
   $d_{C_3}([u],[v]) \le \|F(u)-F(v)\| \le \frac{3}{2} d_{C_3}([u],[v])$.
2. **Order-$3$ orthogonal representation bound and exact planar value**
   (`Metric.hilbertDistortion_orbitRelQuotient_rootsOfUnity_three_euclidean_le`,
   `Metric.hilbertDistortion_orbitRelQuotient_orderThree_le`,
   `Metric.hilbertDistortion_orbitRelQuotient_rootsOfUnity_three_complex`):
   every finite-dimensional orthogonal representation of a cyclic group of order dividing $3$
   satisfies $c_2(V / G) \le 3/2$, and $c_2(\mathbb{C} / C_3) = 3/2$.
-/

public section

open Filter Function Set
open scoped ENNReal InnerProductSpace MulAction NNReal Topology

namespace Metric

universe u

/-! ### Order-3 Cyclic Orbit Quotients (`|G| = 3`) -/

section OrderThreeQuotientUpperBound

/-- Degree-$2$ unitary invariant $\phi(u) = (u \otimes \overline{u}) / \|u\| \in
\mathbb{C}^{m \times m}$ on `EuclideanSpace ℂ (Fin m)`. -/
@[expose]
noncomputable def cubicQuotientPhi {m : ℕ} (u : EuclideanSpace ℂ (Fin m)) :
    EuclideanSpace ℂ (Fin m × Fin m) :=
  @ite _ (u = 0) (Classical.propDecidable _) 0
    (WithLp.toLp 2 fun p : Fin m × Fin m ↦ u.ofLp p.1 * star (u.ofLp p.2) / (‖u‖ : ℂ))

/-- Degree-$3$ $C_3$-invariant
$\psi(u) = u^{\otimes 3} / \|u\|^2 \in \mathbb{C}^{m \times m \times m}$
on `EuclideanSpace ℂ (Fin m)`. -/
@[expose]
noncomputable def cubicQuotientPsi {m : ℕ} (u : EuclideanSpace ℂ (Fin m)) :
    EuclideanSpace ℂ (Fin m × Fin m × Fin m) :=
  @ite _ (u = 0) (Classical.propDecidable _) 0
    (WithLp.toLp 2 fun p : Fin m × Fin m × Fin m ↦
      u.ofLp p.1 * u.ofLp p.2.1 * u.ofLp p.2.2 / ((‖u‖ : ℂ) ^ 2))

/-- Optimal weighted quotient embedding
$F(u) = (\frac{\sqrt{3}}{2}\phi(u), \frac{1}{2}\psi(u))$ for $\mathbb{C}^m / C_3$. -/
@[expose]
noncomputable def cubicQuotientMap {m : ℕ} (u : EuclideanSpace ℂ (Fin m)) :
    WithLp 2 (EuclideanSpace ℂ (Fin m × Fin m) × EuclideanSpace ℂ (Fin m × Fin m × Fin m)) :=
  WithLp.toLp 2 ((Real.sqrt 3 / 2 : ℝ) • cubicQuotientPhi u, (1 / 2 : ℝ) • cubicQuotientPsi u)

theorem cubicQuotientMap_def {m : ℕ} (u : EuclideanSpace ℂ (Fin m)) :
    cubicQuotientMap u =
      WithLp.toLp 2
        ((Real.sqrt 3 / 2 : ℝ) • cubicQuotientPhi u, (1 / 2 : ℝ) • cubicQuotientPsi u) := rfl

@[simp]
theorem cubicQuotientMap_zero {m : ℕ} :
    cubicQuotientMap (0 : EuclideanSpace ℂ (Fin m)) = 0 := by
  classical
  simp [cubicQuotientMap_def, cubicQuotientPhi, cubicQuotientPsi]

theorem cubicQuotientMap_smul {m : ℕ} (ζ : rootsOfUnity 3 ℂ) (u : EuclideanSpace ℂ (Fin m)) :
    cubicQuotientMap (ζ • u) = cubicQuotientMap u := by
  classical
  have hζ_pow : ((ζ : ℂˣ) : ℂ) ^ 3 = 1 := by
    have hmem : (ζ : ℂˣ) ^ 3 = 1 := (mem_rootsOfUnity 3 (ζ : ℂˣ)).mp ζ.2
    simpa using congrArg (fun x : ℂˣ ↦ (x : ℂ)) hmem
  have hζ_norm : ‖((ζ : ℂˣ) : ℂ)‖ = 1 := by
    have h1 : ‖((ζ : ℂˣ) : ℂ)‖ ^ 3 = 1 ^ 3 := by rw [← norm_pow, hζ_pow, norm_one, one_pow]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide)).mp h1
  have hζ_mul_conj : ((ζ : ℂˣ) : ℂ) * star ((ζ : ℂˣ) : ℂ) = 1 := by
    have := Complex.mul_conj ((ζ : ℂˣ) : ℂ)
    rw [Complex.normSq_eq_norm_sq, hζ_norm] at this
    simpa [RCLike.star_def] using this
  have hphi : cubicQuotientPhi (ζ • u) = cubicQuotientPhi u := by
    by_cases hu : u = 0
    · subst hu; simp [cubicQuotientPhi]
    · have hζu : ζ • u ≠ 0 := by
        intro h
        have := congrArg (ζ⁻¹ • ·) h
        simp only [inv_smul_smul, smul_zero] at this
        exact hu this
      simp only [cubicQuotientPhi, ite_eq_right hζu, ite_eq_right hu]
      ext p
      have hnu : ‖ζ • u‖ = ‖u‖ := by
        change ‖((ζ : ℂˣ) : ℂ) • u‖ = ‖u‖
        rw [norm_smul, hζ_norm, one_mul]
      change ((ζ : ℂˣ) : ℂ) * u.ofLp p.1 * star (((ζ : ℂˣ) : ℂ) * u.ofLp p.2) / (‖ζ • u‖ : ℂ) =
        u.ofLp p.1 * star (u.ofLp p.2) / (‖u‖ : ℂ)
      rw [hnu, star_mul']
      calc ((ζ : ℂˣ) : ℂ) * u.ofLp p.1 * (star ((ζ : ℂˣ) : ℂ) * star (u.ofLp p.2)) / (‖u‖ : ℂ)
          = (((ζ : ℂˣ) : ℂ) * star ((ζ : ℂˣ) : ℂ)) * (u.ofLp p.1 * star (u.ofLp p.2)) /
              (‖u‖ : ℂ) := by ring
        _ = u.ofLp p.1 * star (u.ofLp p.2) / (‖u‖ : ℂ) := by rw [hζ_mul_conj, one_mul]
  have hpsi : cubicQuotientPsi (ζ • u) = cubicQuotientPsi u := by
    by_cases hu : u = 0
    · subst hu; simp [cubicQuotientPsi]
    · have hζu : ζ • u ≠ 0 := by
        intro h
        have := congrArg (ζ⁻¹ • ·) h
        simp only [inv_smul_smul, smul_zero] at this
        exact hu this
      simp only [cubicQuotientPsi, ite_eq_right hζu, ite_eq_right hu]
      ext p
      have hnu : ‖ζ • u‖ = ‖u‖ := by
        change ‖((ζ : ℂˣ) : ℂ) • u‖ = ‖u‖
        rw [norm_smul, hζ_norm, one_mul]
      change (((ζ : ℂˣ) : ℂ) * u.ofLp p.1) * (((ζ : ℂˣ) : ℂ) * u.ofLp p.2.1) *
          (((ζ : ℂˣ) : ℂ) * u.ofLp p.2.2) / ((‖ζ • u‖ : ℂ) ^ 2) =
        u.ofLp p.1 * u.ofLp p.2.1 * u.ofLp p.2.2 / ((‖u‖ : ℂ) ^ 2)
      rw [hnu]
      calc (((ζ : ℂˣ) : ℂ) * u.ofLp p.1) * (((ζ : ℂˣ) : ℂ) * u.ofLp p.2.1) *
            (((ζ : ℂˣ) : ℂ) * u.ofLp p.2.2) / ((‖u‖ : ℂ) ^ 2)
          = ((ζ : ℂˣ) : ℂ) ^ 3 * (u.ofLp p.1 * u.ofLp p.2.1 * u.ofLp p.2.2) /
              ((‖u‖ : ℂ) ^ 2) := by ring
        _ = u.ofLp p.1 * u.ofLp p.2.1 * u.ofLp p.2.2 / ((‖u‖ : ℂ) ^ 2) := by
            rw [hζ_pow, one_mul]
  rw [cubicQuotientMap_def, cubicQuotientMap_def, hphi, hpsi]

private lemma norm_sq_cubicQuotientPhi {m : ℕ} (u : EuclideanSpace ℂ (Fin m)) :
    ‖cubicQuotientPhi u‖ ^ 2 = ‖u‖ ^ 2 := by
  classical
  by_cases hu : u = 0
  · subst hu; simp [cubicQuotientPhi]
  · simp only [cubicQuotientPhi, ite_eq_right hu]
    have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hsq : ‖WithLp.toLp 2 (fun p : Fin m × Fin m ↦
          u.ofLp p.1 * star (u.ofLp p.2) / (‖u‖ : ℂ))‖ ^ 2 =
        ∑ p : Fin m × Fin m, ‖u.ofLp p.1 * star (u.ofLp p.2) / (‖u‖ : ℂ)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
    rw [hsq, Fintype.sum_prod_type]
    have hu_sq : ∑ i : Fin m, ‖u.ofLp i‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
    have hsum : (∑ i : Fin m, ∑ j : Fin m, ‖u.ofLp i * star (u.ofLp j) / (‖u‖ : ℂ)‖ ^ 2) =
        (∑ i : Fin m, ‖u.ofLp i‖ ^ 2) * (∑ j : Fin m, ‖u.ofLp j‖ ^ 2) / ‖u‖ ^ 2 := by
      simp_rw [norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hnorm, div_pow, mul_pow, ← Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    rw [hsum, hu_sq]
    field_simp [hnorm.ne']

private lemma norm_sq_cubicQuotientPsi {m : ℕ} (u : EuclideanSpace ℂ (Fin m)) :
    ‖cubicQuotientPsi u‖ ^ 2 = ‖u‖ ^ 2 := by
  classical
  by_cases hu : u = 0
  · subst hu; simp [cubicQuotientPsi]
  · simp only [cubicQuotientPsi, ite_eq_right hu]
    have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hsq : ‖WithLp.toLp 2 (fun p : Fin m × Fin m × Fin m ↦
          u.ofLp p.1 * u.ofLp p.2.1 * u.ofLp p.2.2 / ((‖u‖ : ℂ) ^ 2))‖ ^ 2 =
        ∑ p : Fin m × Fin m × Fin m,
          ‖u.ofLp p.1 * u.ofLp p.2.1 * u.ofLp p.2.2 / ((‖u‖ : ℂ) ^ 2)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
    rw [hsq, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hu_sq : ∑ i : Fin m, ‖u.ofLp i‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
    have hsum : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          ‖u.ofLp i * u.ofLp j * u.ofLp k / ((‖u‖ : ℂ) ^ 2)‖ ^ 2) =
        (∑ i : Fin m, ‖u.ofLp i‖ ^ 2) * (∑ j : Fin m, ‖u.ofLp j‖ ^ 2) *
          (∑ k : Fin m, ‖u.ofLp k‖ ^ 2) / ‖u‖ ^ 4 := by
      simp_rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hnorm, div_pow, mul_pow, ← Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
      rw [show (‖u‖ ^ 2) ^ 2 = ‖u‖ ^ 4 by ring]
      congr 1
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, hu_sq]
    field_simp [hnorm.ne']

private lemma norm_sq_cubicQuotientMap {m : ℕ} (u : EuclideanSpace ℂ (Fin m)) :
    ‖cubicQuotientMap u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [cubicQuotientMap_def, WithLp.prod_norm_sq_eq_of_L2]
  change ‖(Real.sqrt 3 / 2 : ℝ) • cubicQuotientPhi u‖ ^ 2 +
      ‖(1 / 2 : ℝ) • cubicQuotientPsi u‖ ^ 2 = ‖u‖ ^ 2
  simp only [norm_smul, Real.norm_eq_abs]
  rw [mul_pow, mul_pow, sq_abs, sq_abs, norm_sq_cubicQuotientPhi, norm_sq_cubicQuotientPsi]
  have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hsq]
  ring

private lemma inner_real_cubicQuotientMap {m : ℕ} {u v : EuclideanSpace ℂ (Fin m)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (⟪cubicQuotientMap u, cubicQuotientMap v⟫_ℂ).re =
      (3 / 4 : ℝ) * ‖⟪u, v⟫_ℂ‖ ^ 2 / (‖u‖ * ‖v‖) +
      (1 / 4 : ℝ) * (⟪u, v⟫_ℂ ^ 3).re / (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
  classical
  have hinner : ⟪u, v⟫_ℂ = ∑ i : Fin m, v.ofLp i * star (u.ofLp i) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply]
  have hphi_re : (⟪cubicQuotientPhi u, cubicQuotientPhi v⟫_ℂ).re =
      ‖⟪u, v⟫_ℂ‖ ^ 2 / (‖u‖ * ‖v‖) := by
    conv_lhs =>
      simp only [cubicQuotientPhi, ite_eq_right hu, ite_eq_right hv, PiLp.inner_apply,
        RCLike.inner_apply, Fintype.sum_prod_type]
    have hprod : (∑ i : Fin m, ∑ j : Fin m,
          (v.ofLp i * star (v.ofLp j) / (‖v‖ : ℂ)) *
            (starRingEnd ℂ) (u.ofLp i * star (u.ofLp j) / (‖u‖ : ℂ))) =
        (⟪u, v⟫_ℂ * star ⟪u, v⟫_ℂ) / ((‖u‖ : ℂ) * (‖v‖ : ℂ)) := by
      have hconj : star ⟪u, v⟫_ℂ = ∑ j : Fin m, star (v.ofLp j) * u.ofLp j := by
        rw [hinner, star_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [star_mul', star_star]
      rw [hconj, hinner, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_div₀, map_mul, Complex.conj_ofReal, ← RCLike.star_def, star_star]
      ring
    rw [hprod]
    have hmul_conj : ⟪u, v⟫_ℂ * star ⟪u, v⟫_ℂ = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪u, v⟫_ℂ * (starRingEnd ℂ) ⟪u, v⟫_ℂ = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul_conj, show ((‖u‖ : ℂ) * (‖v‖ : ℂ)) = ((‖u‖ * ‖v‖ : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_div, Complex.ofReal_re]
  have hpsi_re : (⟪cubicQuotientPsi u, cubicQuotientPsi v⟫_ℂ).re =
      (⟪u, v⟫_ℂ ^ 3).re / (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
    conv_lhs =>
      simp only [cubicQuotientPsi, ite_eq_right hu, ite_eq_right hv, PiLp.inner_apply,
        RCLike.inner_apply, Fintype.sum_prod_type]
    have hprod : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          (v.ofLp i * v.ofLp j * v.ofLp k / ((‖v‖ : ℂ) ^ 2)) *
            (starRingEnd ℂ) (u.ofLp i * u.ofLp j * u.ofLp k / ((‖u‖ : ℂ) ^ 2))) =
        ⟪u, v⟫_ℂ ^ 3 / ((‖u‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [pow_three, hinner]
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_div₀, map_pow, map_mul, Complex.conj_ofReal, ← RCLike.star_def]
      push_cast
      ring
    rw [hprod, Complex.div_ofReal_re]
  rw [cubicQuotientMap_def, WithLp.prod_inner_apply]
  simp only [Complex.add_re]
  have h1 : (⟪(Real.sqrt 3 / 2 : ℝ) • cubicQuotientPhi u,
      (Real.sqrt 3 / 2 : ℝ) • cubicQuotientPhi v⟫_ℂ).re =
      (3 / 4 : ℝ) * (⟪cubicQuotientPhi u, cubicQuotientPhi v⟫_ℂ).re := by
    rw [show (Real.sqrt 3 / 2 : ℝ) • cubicQuotientPhi u =
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) • cubicQuotientPhi u from rfl,
      show (Real.sqrt 3 / 2 : ℝ) • cubicQuotientPhi v =
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) • cubicQuotientPhi v from rfl,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    have h3 : (Real.sqrt 3 / 2 : ℝ) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← sq, h3]
  have h2 : (⟪(1 / 2 : ℝ) • cubicQuotientPsi u,
      (1 / 2 : ℝ) • cubicQuotientPsi v⟫_ℂ).re =
      (1 / 4 : ℝ) * (⟪cubicQuotientPsi u, cubicQuotientPsi v⟫_ℂ).re := by
    rw [show (1 / 2 : ℝ) • cubicQuotientPsi u = ((1 / 2 : ℝ) : ℂ) • cubicQuotientPsi u from rfl,
      show (1 / 2 : ℝ) • cubicQuotientPsi v = ((1 / 2 : ℝ) : ℂ) • cubicQuotientPsi v from rfl,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    norm_num
  change (⟪(Real.sqrt 3 / 2 : ℝ) • cubicQuotientPhi u,
        (Real.sqrt 3 / 2 : ℝ) • cubicQuotientPhi v⟫_ℂ).re +
      (⟪(1 / 2 : ℝ) • cubicQuotientPsi u, (1 / 2 : ℝ) • cubicQuotientPsi v⟫_ℂ).re = _
  rw [h1, h2, hphi_re, hpsi_re]
  ring

/-- Explicit two-sided bi-Lipschitz bounds
$d_{C_3}([u],[v]) \le \|F(u)-F(v)\| \le \frac{3}{2}\,d_{C_3}([u],[v])$ for
`Metric.cubicQuotientMap`. -/
theorem cubicQuotientMap_dist_bounds {m : ℕ} (u v : EuclideanSpace ℂ (Fin m)) :
    PaperLib.MulAction.orbitDist (rootsOfUnity 3 ℂ)
        (Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 ℂ) _) u)
        (Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 ℂ) _) v) ≤
      dist (cubicQuotientMap u) (cubicQuotientMap v) ∧
    dist (cubicQuotientMap u) (cubicQuotientMap v) ≤
      (3 / 2 : ℝ) * PaperLib.MulAction.orbitDist (rootsOfUnity 3 ℂ)
        (Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 ℂ) _) u)
        (Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 ℂ) _) v) := by
  let ω₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hprim : IsPrimitiveRoot ω₀ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  let ω : rootsOfUnity 3 ℂ := hprim.toRootsOfUnity
  have hω_val : ((ω : ℂˣ) : ℂ) = ω₀ := rfl
  have hω_re_im : ω₀ = Complex.mk (-1 / 2) (Real.sqrt 3 / 2) := by
    change Complex.exp (2 * Real.pi * Complex.I / 3) = _
    rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
      have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    · rw [Complex.exp_ofReal_mul_I_im]
      have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hω_cube : ω₀ ^ 3 = 1 := hprim.pow_eq_one
  have hω_sq_conj : ω₀ ^ 2 = star ω₀ := by
    rw [hω_re_im, Complex.star_def]
    apply Complex.ext
    · simp only [pow_two, Complex.mul_re, Complex.conj_re]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · simp only [pow_two, Complex.mul_im, Complex.conj_im]
      ring
  have hω_conj_sq : star (ω₀ ^ 2) = ω₀ := by
    rw [hω_sq_conj, star_star]
  have hω_cases : ∀ ζ : rootsOfUnity 3 ℂ,
      ((ζ : ℂˣ) : ℂ) = 1 ∨ ((ζ : ℂˣ) : ℂ) = ω₀ ∨ ((ζ : ℂˣ) : ℂ) = ω₀ ^ 2 := by
    intro ζ
    have hζ_pow : ((ζ : ℂˣ) : ℂ) ^ 3 = 1 := by
      have hmem : (ζ : ℂˣ) ^ 3 = 1 := (mem_rootsOfUnity 3 (ζ : ℂˣ)).mp ζ.2
      simpa using congrArg (fun x : ℂˣ ↦ (x : ℂ)) hmem
    obtain ⟨k, hk_lt, hk_eq⟩ := hprim.eq_pow_of_pow_eq_one hζ_pow
    interval_cases k
    · left; simpa using hk_eq.symm
    · right; left; simpa using hk_eq.symm
    · right; right; exact hk_eq.symm
  have hnorm_smul : ∀ (ζ : rootsOfUnity 3 ℂ), ‖ζ • u‖ = ‖u‖ := fun ζ ↦ by
    have hζ_norm : ‖((ζ : ℂˣ) : ℂ)‖ = 1 := by
      rcases hω_cases ζ with h | h | h
      · simp [h]
      · rw [h, hω_re_im, Complex.norm_def, Complex.normSq_apply]
        simp [show (-1 / 2 : ℝ) * (-1 / 2) + (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 1 by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]]
      · rw [h, norm_pow, hω_re_im, Complex.norm_def, Complex.normSq_apply]
        simp [show (-1 / 2 : ℝ) * (-1 / 2) + (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 1 by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]]
    change ‖((ζ : ℂˣ) : ℂ) • u‖ = ‖u‖
    rw [norm_smul, hζ_norm, one_mul]
  let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin m)) := InnerProductSpace.complexToReal
  let _ : InnerProductSpace ℝ (WithLp 2 (EuclideanSpace ℂ (Fin m × Fin m) ×
      EuclideanSpace ℂ (Fin m × Fin m × Fin m))) := InnerProductSpace.complexToReal
  have horb_max : ∃ j : Fin 3,
      PaperLib.MulAction.orbitDist (rootsOfUnity 3 ℂ)
          (Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 ℂ) _) u)
          (Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 ℂ) _) v) ^ 2 =
        ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (ω₀ ^ j.1 * ⟪u, v⟫_ℂ).re ∧
      ∀ k : Fin 3, (ω₀ ^ k.1 * ⟪u, v⟫_ℂ).re ≤ (ω₀ ^ j.1 * ⟪u, v⟫_ℂ).re := by
    obtain ⟨j, -, hj⟩ := (Finset.univ : Finset (Fin 3)).exists_max_image
      (fun k : Fin 3 ↦ (ω₀ ^ k.1 * ⟪u, v⟫_ℂ).re) Finset.univ_nonempty
    refine ⟨j, ?_, fun k ↦ hj k (Finset.mem_univ k)⟩
    have hex_elem : ∃ ζ₀ : rootsOfUnity 3 ℂ,
        star ((ζ₀ : ℂˣ) : ℂ) = ω₀ ^ j.1 := by
      fin_cases j
      · exact ⟨1, by simp⟩
      · exact ⟨ω ^ 2, by
          have : (((ω ^ 2 : rootsOfUnity 3 ℂ) : ℂˣ) : ℂ) = ω₀ ^ 2 := by
            simp [hω_val]
          rw [this, hω_conj_sq, pow_one]⟩
      · exact ⟨ω, by rw [hω_val, hω_sq_conj]⟩
    obtain ⟨ζ₀, hζ₀⟩ := hex_elem
    have hd_le : ∀ ζ : rootsOfUnity 3 ℂ,
        ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (ω₀ ^ j.1 * ⟪u, v⟫_ℂ).re ≤ dist (ζ • u) v ^ 2 := fun ζ ↦ by
      rw [dist_eq_norm, norm_sub_sq_real, hnorm_smul]
      have hre : @inner ℝ (EuclideanSpace ℂ (Fin m)) _ (ζ • u) v =
          (star ((ζ : ℂˣ) : ℂ) * ⟪u, v⟫_ℂ).re := by
        change (⟪((ζ : ℂˣ) : ℂ) • u, v⟫_ℂ).re = _
        rw [inner_smul_left]
        rfl
      rw [hre]
      have hle_re : (star ((ζ : ℂˣ) : ℂ) * ⟪u, v⟫_ℂ).re ≤ (ω₀ ^ j.1 * ⟪u, v⟫_ℂ).re := by
        rcases hω_cases ζ with h | h | h
        · rw [h, star_one]; exact hj 0 (Finset.mem_univ 0)
        · rw [h, ← hω_sq_conj]; exact hj 2 (Finset.mem_univ 2)
        · rw [h, hω_conj_sq]; simpa using hj 1 (Finset.mem_univ 1)
      linarith
    have hd_eq : PaperLib.MulAction.orbitDist (rootsOfUnity 3 ℂ)
        (Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 ℂ) _) u)
        (Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 ℂ) _) v) = dist (ζ₀ • u) v := by
      rw [PaperLib.MulAction.orbitDist_mk]
      refine le_antisymm
        (csInf_le (PaperLib.MulAction.bddBelow_range_dist_smul_left u v) ⟨ζ₀, rfl⟩)
        (le_csInf (Set.range_nonempty _) ?_)
      rintro _ ⟨ζ, rfl⟩
      refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
      have hζ₀_sq : dist (ζ₀ • u) v ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (ω₀ ^ j.1 * ⟪u, v⟫_ℂ).re := by
        rw [dist_eq_norm, norm_sub_sq_real, hnorm_smul]
        have hre : @inner ℝ (EuclideanSpace ℂ (Fin m)) _ (ζ₀ • u) v =
            (ω₀ ^ j.1 * ⟪u, v⟫_ℂ).re := by
          change (⟪((ζ₀ : ℂˣ) : ℂ) • u, v⟫_ℂ).re = _
          rw [inner_smul_left, ← hζ₀]
          rfl
        rw [hre]
        ring
      rw [hζ₀_sq]
      exact hd_le ζ
    rw [hd_eq, dist_eq_norm, norm_sub_sq_real, hnorm_smul]
    have hre : @inner ℝ (EuclideanSpace ℂ (Fin m)) _ (ζ₀ • u) v = (ω₀ ^ j.1 * ⟪u, v⟫_ℂ).re := by
      change (⟪((ζ₀ : ℂˣ) : ℂ) • u, v⟫_ℂ).re = _
      rw [inner_smul_left, ← hζ₀]
      rfl
    rw [hre]
    ring
  by_cases hu : u = 0
  · subst hu
    have horb0 : PaperLib.MulAction.orbitDist (rootsOfUnity 3 ℂ)
        (Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 ℂ) _) (0 : EuclideanSpace ℂ (Fin m)))
        (Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 ℂ) _) v) = ‖v‖ := by
      rw [PaperLib.MulAction.orbitDist_mk]
      have hconst : (Set.range fun ζ : rootsOfUnity 3 ℂ ↦
          dist (ζ • (0 : EuclideanSpace ℂ (Fin m))) v) = {‖v‖} := by
        ext r
        simp [smul_zero, dist_zero_left]
      rw [hconst, csInf_singleton]
    have hnormF : ‖cubicQuotientMap v‖ = ‖v‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_cubicQuotientMap v)
    rw [horb0, cubicQuotientMap_zero, dist_zero_left, hnormF]
    exact ⟨le_rfl, le_mul_of_one_le_left (norm_nonneg _) (by norm_num)⟩
  · by_cases hv : v = 0
    · subst hv
      have horb0 : PaperLib.MulAction.orbitDist (rootsOfUnity 3 ℂ)
          (Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 ℂ) _) u)
          (Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 ℂ) _) (0 : EuclideanSpace ℂ (Fin m))) =
          ‖u‖ := by
        rw [PaperLib.MulAction.orbitDist_mk]
        have hconst : (Set.range fun ζ : rootsOfUnity 3 ℂ ↦
            dist (ζ • u) (0 : EuclideanSpace ℂ (Fin m))) = {‖u‖} := by
          ext r
          simp only [Set.mem_range, dist_zero_right, hnorm_smul, exists_const,
            Set.mem_singleton_iff, eq_comm]
        rw [hconst, csInf_singleton]
      have hnormF : ‖cubicQuotientMap u‖ = ‖u‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_cubicQuotientMap u)
      rw [horb0, cubicQuotientMap_zero, dist_zero_right, hnormF]
      exact ⟨le_rfl, le_mul_of_one_le_left (norm_nonneg _) (by norm_num)⟩
    · obtain ⟨j, hd_sq, hmax⟩ := horb_max
      set a : ℝ := ‖u‖
      set b : ℝ := ‖v‖
      set r : ℝ := a * b
      set w : ℂ := ω₀ ^ j.1 * ⟪u, v⟫_ℂ
      set x : ℝ := w.re
      set y : ℝ := w.im
      have ha : 0 < a := norm_pos_iff.mpr hu
      have hb : 0 < b := norm_pos_iff.mpr hv
      have hr : 0 < r := mul_pos ha hb
      have hw_norm_sq : x ^ 2 + y ^ 2 = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
        have hωj_norm : ‖ω₀ ^ j.1‖ = 1 := by
          rw [norm_pow]
          have h1 : ‖ω₀‖ = 1 := by
            rw [hω_re_im, Complex.norm_def, Complex.normSq_apply]
            simp [show (-1 / 2 : ℝ) * (-1 / 2) + (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 1 by
              nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]]
          rw [h1, one_pow]
        have hnw : ‖w‖ = ‖⟪u, v⟫_ℂ‖ := by
          simp only [w, norm_mul, hωj_norm, one_mul]
        rw [← hnw, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have hcs : x ^ 2 + y ^ 2 ≤ r ^ 2 := by
        rw [hw_norm_sq]
        exact (sq_le_sq₀ (norm_nonneg _) hr.le).mpr (norm_inner_le_norm u v)
      have hw_cube : (⟪u, v⟫_ℂ ^ 3).re = x ^ 3 - 3 * x * y ^ 2 := by
        have hcub : w ^ 3 = ⟪u, v⟫_ℂ ^ 3 := by
          dsimp only [w]
          rw [mul_pow, ← pow_mul, mul_comm j.1 3, pow_mul, hω_cube, one_pow, one_mul]
        rw [← hcub]
        have hre : (w ^ 3).re = w.re ^ 3 - 3 * w.re * w.im ^ 2 := by
          rw [pow_three]
          simp [Complex.mul_re, Complex.mul_im]
          ring
        exact hre
      have hω1_le : -1 / 2 * x - Real.sqrt 3 / 2 * y ≤ x := by
        have hre : (ω₀ * w).re = -1 / 2 * x - Real.sqrt 3 / 2 * y := by
          rw [hω_re_im, Complex.mul_re]
        rw [← hre]
        have hshift : ω₀ * w = ω₀ ^ ((j + 1 : Fin 3).1) * ⟪u, v⟫_ℂ := by
          simp only [w, ← mul_assoc]
          congr 1
          fin_cases j
          · change ω₀ * ω₀ ^ 0 = ω₀ ^ 1; ring
          · change ω₀ * ω₀ ^ 1 = ω₀ ^ 2; ring
          · change ω₀ * ω₀ ^ 2 = ω₀ ^ 0
            calc ω₀ * ω₀ ^ 2 = ω₀ ^ 3 := by ring
              _ = ω₀ ^ 0 := by rw [hω_cube, pow_zero]
        rw [hshift]
        exact hmax (j + 1)
      have hω2_le : -1 / 2 * x + Real.sqrt 3 / 2 * y ≤ x := by
        have hre : (ω₀ ^ 2 * w).re = -1 / 2 * x + Real.sqrt 3 / 2 * y := by
          have hω2 : ω₀ ^ 2 = Complex.mk (-1 / 2) (-(Real.sqrt 3 / 2)) := by
            rw [hω_sq_conj, hω_re_im, Complex.star_def]
            apply Complex.ext <;> simp
          rw [hω2, Complex.mul_re]
          simp [x, y]
        rw [← hre]
        have hshift : ω₀ ^ 2 * w = ω₀ ^ ((j + 2 : Fin 3).1) * ⟪u, v⟫_ℂ := by
          simp only [w, ← mul_assoc]
          congr 1
          fin_cases j
          · change ω₀ ^ 2 * ω₀ ^ 0 = ω₀ ^ 2; ring
          · change ω₀ ^ 2 * ω₀ ^ 1 = ω₀ ^ 0
            calc ω₀ ^ 2 * ω₀ ^ 1 = ω₀ ^ 3 := by ring
              _ = ω₀ ^ 0 := by rw [hω_cube, pow_zero]
          · change ω₀ ^ 2 * ω₀ ^ 2 = ω₀ ^ 1
            calc ω₀ ^ 2 * ω₀ ^ 2 = ω₀ ^ 3 * ω₀ := by ring
              _ = ω₀ ^ 1 := by rw [hω_cube, one_mul, pow_one]
        rw [hshift]
        exact hmax (j + 2)
      have hx_nonneg : 0 ≤ x := by linarith
      have hy_sq_le : y ^ 2 ≤ 3 * x ^ 2 := by
        have h1 : Real.sqrt 3 * (-y) ≤ 3 * x := by linarith
        have h2 : Real.sqrt 3 * y ≤ 3 * x := by linarith
        have h3 : Real.sqrt 3 * |y| ≤ 3 * x := by
          rcases abs_choice y with h | h <;> rw [h] <;> assumption
        have hsq := (sq_le_sq₀ (by positivity) (by linarith)).mpr h3
        rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs] at hsq
        linarith
      have hx_le_r : x ≤ r := by
        have : x ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg y]
        exact (sq_le_sq₀ hx_nonneg hr.le).mp this
      have hF_sq : dist (cubicQuotientMap u) (cubicQuotientMap v) ^ 2 =
          a ^ 2 + b ^ 2 - 2 * ((3 / 4 : ℝ) * (x ^ 2 + y ^ 2) / r +
            (1 / 4 : ℝ) * (x ^ 3 - 3 * x * y ^ 2) / r ^ 2) := by
        rw [dist_eq_norm, norm_sub_sq_real, norm_sq_cubicQuotientMap, norm_sq_cubicQuotientMap]
        have hin : @inner ℝ _ _ (cubicQuotientMap u) (cubicQuotientMap v) =
            (⟪cubicQuotientMap u, cubicQuotientMap v⟫_ℂ).re := rfl
        rw [hin, inner_real_cubicQuotientMap hu hv, hw_norm_sq, hw_cube]
        simp only [a, b, r]
        ring
      have hlo_sq : PaperLib.MulAction.orbitDist (rootsOfUnity 3 ℂ)
            (Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 ℂ) _) u)
            (Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 ℂ) _) v) ^ 2 ≤
          dist (cubicQuotientMap u) (cubicQuotientMap v) ^ 2 := by
        rw [hd_sq, hF_sq]
        rw [sub_le_sub_iff_left]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hr)
        have hpoly : 3 * r * (x ^ 2 + y ^ 2) + (x ^ 3 - 3 * x * y ^ 2) ≤ 4 * r ^ 2 * x := by
          rcases le_or_gt (2 * x) r with hx2 | hx2
          · have hid : 4 * r ^ 2 * x - (3 * r * (x ^ 2 + y ^ 2) + (x ^ 3 - 3 * x * y ^ 2)) =
                4 * x * (r - x) * (r - 2 * x) + 3 * (r - x) * (3 * x ^ 2 - y ^ 2) := by ring
            have h1 : 0 ≤ 4 * x * (r - x) * (r - 2 * x) := by
              have : 0 ≤ r - x := sub_nonneg.mpr hx_le_r
              have : 0 ≤ r - 2 * x := sub_nonneg.mpr hx2
              positivity
            have h2 : 0 ≤ 3 * (r - x) * (3 * x ^ 2 - y ^ 2) := by
              have : 0 ≤ r - x := sub_nonneg.mpr hx_le_r
              have : 0 ≤ 3 * x ^ 2 - y ^ 2 := sub_nonneg.mpr hy_sq_le
              positivity
            linarith
          · have hid : 4 * r ^ 2 * x - (3 * r * (x ^ 2 + y ^ 2) + (x ^ 3 - 3 * x * y ^ 2)) =
                (r - x) * (2 * x - r) * (2 * x + 3 * r) +
                  3 * (r - x) * (r ^ 2 - x ^ 2 - y ^ 2) := by ring
            have h1 : 0 ≤ (r - x) * (2 * x - r) * (2 * x + 3 * r) := by
              have : 0 ≤ r - x := sub_nonneg.mpr hx_le_r
              have : 0 ≤ 2 * x - r := sub_nonneg.mpr hx2.le
              positivity
            have h2 : 0 ≤ 3 * (r - x) * (r ^ 2 - x ^ 2 - y ^ 2) := by
              have : 0 ≤ r - x := sub_nonneg.mpr hx_le_r
              have : 0 ≤ r ^ 2 - x ^ 2 - y ^ 2 := by linarith
              positivity
            linarith
        calc ((3 / 4 : ℝ) * (x ^ 2 + y ^ 2) / r +
              (1 / 4 : ℝ) * (x ^ 3 - 3 * x * y ^ 2) / r ^ 2) * r ^ 2
            = (3 * r * (x ^ 2 + y ^ 2) + (x ^ 3 - 3 * x * y ^ 2)) / 4 := by
              field_simp [hr.ne']
          _ ≤ (4 * r ^ 2 * x) / 4 := div_le_div_of_nonneg_right hpoly (by norm_num)
          _ = x * r ^ 2 := by ring
      have hhi_sq : dist (cubicQuotientMap u) (cubicQuotientMap v) ^ 2 ≤
          ((3 / 2 : ℝ) * PaperLib.MulAction.orbitDist (rootsOfUnity 3 ℂ)
            (Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 ℂ) _) u)
            (Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 ℂ) _) v)) ^ 2 := by
        rw [mul_pow, hd_sq, hF_sq]
        refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hr)
        have hid : ((3 / 2 : ℝ) ^ 2 * (a ^ 2 + b ^ 2 - 2 * x)) * r ^ 2 -
            (a ^ 2 + b ^ 2 - 2 * ((3 / 4 : ℝ) * (x ^ 2 + y ^ 2) / r +
              (1 / 4 : ℝ) * (x ^ 3 - 3 * x * y ^ 2) / r ^ 2)) * r ^ 2 =
            (5 * (a - b) ^ 2 * r ^ 2 + 6 * (r - x) * y ^ 2 +
              2 * (r - x) ^ 2 * (5 * r + x)) / 4 := by
          have hr_eq : a * b = r := rfl
          field_simp [hr.ne']
          nlinarith [hr_eq]
        have hnonneg : 0 ≤ 5 * (a - b) ^ 2 * r ^ 2 + 6 * (r - x) * y ^ 2 +
            2 * (r - x) ^ 2 * (5 * r + x) := by
          have : 0 ≤ r - x := sub_nonneg.mpr hx_le_r
          positivity
        linarith
      exact ⟨(sq_le_sq₀ (PaperLib.MulAction.orbitDist_nonneg _ _) dist_nonneg).mp hlo_sq,
        (sq_le_sq₀ dist_nonneg (mul_nonneg (by norm_num)
          (PaperLib.MulAction.orbitDist_nonneg _ _))).mp hhi_sq⟩

/-- Upper bound $c_2(\mathbb{C}^m / C_3) \le 3/2$ for every dimension `m`. -/
theorem hilbertDistortion_orbitRelQuotient_rootsOfUnity_three_euclidean_le (m : ℕ) :
    hilbertDistortion (MulAction.orbitRel.Quotient (rootsOfUnity 3 ℂ)
        (EuclideanSpace ℂ (Fin m))) ≤ 3 / 2 := by
  let H := WithLp 2 (EuclideanSpace ℂ (Fin m × Fin m) ×
    EuclideanSpace ℂ (Fin m × Fin m × Fin m))
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let f : MulAction.orbitRel.Quotient (rootsOfUnity 3 ℂ) (EuclideanSpace ℂ (Fin m)) → H :=
    orbitDescend (G := rootsOfUnity 3 ℂ) cubicQuotientMap cubicQuotientMap_smul
  have hf : IsBiLipschitzDistortion (3 / 2 : ℝ) f :=
    IsBiLipschitzDistortion.of_dist_bounds zero_lt_one (by rw [div_one]) fun q₁ q₂ ↦ by
      refine Quotient.inductionOn₂ q₁ q₂ fun u v ↦ ?_
      rw [one_mul]
      dsimp only [f]
      rw [orbitDescend_mk, orbitDescend_mk]
      exact cubicQuotientMap_dist_bounds u v
  have hle := hilbertDistortion_le_of_isBiLipschitzDistortion (by norm_num) hf
  simpa [ENNReal.ofReal_div_of_pos] using hle

private structure ComplexWithJ (W : Type*) where
  val : W

private instance instZeroComplexWithJ {W : Type*} [Zero W] : Zero (ComplexWithJ W) := ⟨⟨0⟩⟩

private instance instAddComplexWithJ {W : Type*} [Add W] : Add (ComplexWithJ W) :=
  ⟨fun a b ↦ ⟨a.val + b.val⟩⟩

private instance instNegComplexWithJ {W : Type*} [Neg W] : Neg (ComplexWithJ W) :=
  ⟨fun a ↦ ⟨-a.val⟩⟩

private instance instSubComplexWithJ {W : Type*} [Sub W] : Sub (ComplexWithJ W) :=
  ⟨fun a b ↦ ⟨a.val - b.val⟩⟩

private instance instSMulNatComplexWithJ {W : Type*} [SMul ℕ W] : SMul ℕ (ComplexWithJ W) :=
  ⟨fun n a ↦ ⟨n • a.val⟩⟩

private instance instSMulIntComplexWithJ {W : Type*} [SMul ℤ W] : SMul ℤ (ComplexWithJ W) :=
  ⟨fun n a ↦ ⟨n • a.val⟩⟩

private instance instAddCommGroupComplexWithJ {W : Type*} [AddCommGroup W] :
    AddCommGroup (ComplexWithJ W) :=
  Function.Injective.addCommGroup ComplexWithJ.val (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg ComplexWithJ.mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma complexWithJ_add_val {W : Type*} [AddCommGroup W] (a b : ComplexWithJ W) :
    (a + b).val = a.val + b.val := rfl

private instance instNormedAddCommGroupComplexWithJ {W : Type*} [NormedAddCommGroup W] :
    NormedAddCommGroup (ComplexWithJ W) where
  norm a := ‖a.val‖
  dist a b := dist a.val b.val
  dist_self a := dist_self a.val
  dist_comm a b := dist_comm a.val b.val
  dist_triangle a b c := dist_triangle a.val b.val c.val
  edist_dist a b := edist_dist a.val b.val
  eq_of_dist_eq_zero h := congrArg ComplexWithJ.mk (eq_of_dist_eq_zero h)
  dist_eq a b := by
    change dist a.val b.val = ‖-a.val + b.val‖
    rw [neg_add_eq_sub, dist_comm, dist_eq_norm]

/-- Any linear isometric action of a group `G` of order dividing `3` on a finite-dimensional real
inner product space `V` has quotient distortion at most `3 / 2`. -/
theorem hilbertDistortion_orbitRelQuotient_orderThree_le
    {G : Type*} [Group G] {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MulAction G V] [IsIsometricSMul G V]
    (hlin : ∀ g : G, IsLinearMap ℝ fun v : V ↦ g • v)
    (hord : ∃ σ : G, σ ^ 3 = 1 ∧ ∀ g : G, g = 1 ∨ g = σ ∨ g = σ ^ 2) :
    hilbertDistortion (MulAction.orbitRel.Quotient G V) ≤ 3 / 2 := by
  classical
  obtain ⟨σ, hσ3, hG⟩ := hord
  by_cases hσ1 : σ = 1
  · have htriv : ∀ (g : G) (v : V), g • v = v := fun g v ↦ by
      rcases hG g with rfl | rfl | rfl
      · exact one_smul G v
      · rw [hσ1, one_smul]
      · rw [hσ1, one_pow, one_smul]
    rw [hilbertDistortion_orbitRelQuotient_trivial G V htriv, hilbertDistortion_hilbertSpace,
      ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
    norm_num
  · let T : V →ₗ[ℝ] V := (hlin σ).mk' _
    have hT_apply : ∀ v : V, T v = σ • v := fun _ ↦ rfl
    have hT_cube : ∀ v : V, T (T (T v)) = v := fun v ↦ by
      have h3 : σ * σ * σ = 1 := by
        calc σ * σ * σ = σ ^ 2 * σ := by rw [pow_two]
          _ = σ ^ 3 := (pow_succ σ 2).symm
          _ = 1 := hσ3
      rw [hT_apply, hT_apply, hT_apply, ← mul_smul, ← mul_smul, h3, one_smul]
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
    have hVm_mem : ∀ v : V, v ∈ Vpᗮ ↔ v + T v + T (T v) = 0 := fun v ↦ by
      constructor
      · intro hv
        let pv : V := (1 / 3 : ℝ) • (v + T v + T (T v))
        have hpv : pv ∈ Vp := by
          rw [hVp_mem]
          simp only [pv, map_smul, map_add, hT_cube]
          congr 1
          abel
        have h0 : ⟪v, pv⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal Vp v).mp hv pv hpv
        have hT0 : ⟪T v, pv⟫_ℝ = 0 := by
          calc ⟪T v, pv⟫_ℝ = ⟪T v, T pv⟫_ℝ := by rw [(hVp_mem pv).mp hpv]
            _ = ⟪v, pv⟫_ℝ := hT_inner v pv
            _ = 0 := h0
        have hT20 : ⟪T (T v), pv⟫_ℝ = 0 := by
          calc ⟪T (T v), pv⟫_ℝ = ⟪T (T v), T pv⟫_ℝ := by rw [(hVp_mem pv).mp hpv]
            _ = ⟪T v, pv⟫_ℝ := hT_inner (T v) pv
            _ = 0 := hT0
        have hnorm0 : 3 * ‖pv‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq]
          have hadd : pv = (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • T v + (1 / 3 : ℝ) • T (T v) := by
            simp only [pv, smul_add]
          calc 3 * ⟪pv, pv⟫_ℝ
              = 3 * ⟪(1 / 3 : ℝ) • v + (1 / 3 : ℝ) • T v + (1 / 3 : ℝ) • T (T v), pv⟫_ℝ := by
                  rw [← hadd]
            _ = 3 * ((1 / 3 : ℝ) * ⟪v, pv⟫_ℝ + (1 / 3 : ℝ) * ⟪T v, pv⟫_ℝ +
                  (1 / 3 : ℝ) * ⟪T (T v), pv⟫_ℝ) := by
                  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
            _ = 0 := by rw [h0, hT0, hT20]; ring
        have hpv0 : pv = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖pv‖])
        have := congrArg ((3 : ℝ) • ·) hpv0
        simpa [pv, smul_smul] using this
      · intro hsum
        rw [Submodule.mem_orthogonal']
        intro w hw
        have hww : T w = w := (hVp_mem w).mp hw
        have h1 : ⟪w, T v⟫_ℝ = ⟪w, v⟫_ℝ := by
          calc ⟪w, T v⟫_ℝ = ⟪T w, T v⟫_ℝ := by rw [hww]
            _ = ⟪w, v⟫_ℝ := hT_inner w v
        have h2 : ⟪w, T (T v)⟫_ℝ = ⟪w, v⟫_ℝ := by
          calc ⟪w, T (T v)⟫_ℝ = ⟪T w, T (T v)⟫_ℝ := by rw [hww]
            _ = ⟪w, T v⟫_ℝ := hT_inner w (T v)
            _ = ⟪w, v⟫_ℝ := h1
        have h3 : 3 * ⟪w, v⟫_ℝ = 0 := by
          calc 3 * ⟪w, v⟫_ℝ = ⟪w, v⟫_ℝ + ⟪w, T v⟫_ℝ + ⟪w, T (T v)⟫_ℝ := by linarith [h1, h2]
            _ = ⟪w, v + T v + T (T v)⟫_ℝ := by simp only [inner_add_right]
            _ = ⟪w, 0⟫_ℝ := by rw [hsum]
            _ = 0 := inner_zero_right w
        rw [real_inner_comm]
        linarith
    have hadd : ∀ (g : G) (u v : V), g • (u + v) = g • u + g • v := fun g u v ↦
      (hlin g).map_add u v
    have hVp_fix : ∀ (g : G) (v : V), v ∈ Vp → g • v = v := fun g v hv ↦ by
      rcases hG g with rfl | rfl | rfl
      · exact one_smul G v
      · rw [← hT_apply, (hVp_mem v).mp hv]
      · rw [pow_two, mul_smul, ← hT_apply, ← hT_apply, (hVp_mem v).mp hv, (hVp_mem v).mp hv]
    have hVm_inv : ∀ (g : G) (v : V), v ∈ Vpᗮ → g • v ∈ Vpᗮ := fun g v hv ↦ by
      have hTv : T v ∈ Vpᗮ := by
        rw [hVm_mem]
        have := (hVm_mem v).mp hv
        calc T v + T (T v) + T (T (T v)) = T v + T (T v) + v := by rw [hT_cube]
          _ = v + T v + T (T v) := by abel
          _ = 0 := this
      rcases hG g with rfl | rfl | rfl
      · simpa only [one_smul] using hv
      · exact hTv
      · rw [pow_two, mul_smul, hVm_mem]
        have hT2v : T (T v) ∈ Vpᗮ := by
          rw [hVm_mem]
          have := (hVm_mem (T v)).mp hTv
          calc T (T v) + T (T (T v)) + T (T (T (T v)))
              = T (T v) + v + T v := by rw [hT_cube]
            _ = T v + T (T v) + T (T (T v)) := by rw [hT_cube]; abel
            _ = 0 := this
        exact (hVm_mem (T (T v))).mp hT2v
    have hsplit := hilbertDistortion_orbitRelQuotient_eq_orthogonalComplement
      hadd Vp hVp_fix hVm_inv
    dsimp only at hsplit
    rw [hsplit]
    let mG : MulAction G ↥Vpᗮ :=
      { smul := fun g v ↦ ⟨g • v.1, hVm_inv g v.1 v.2⟩
        one_smul := fun ⟨v, _⟩ ↦ Subtype.ext (one_smul G v)
        mul_smul := fun g₁ g₂ ⟨v, _⟩ ↦ Subtype.ext (mul_smul g₁ g₂ v) }
    let isoG : @IsIsometricSMul G ↥Vpᗮ _ mG.toSMul :=
      ⟨fun g ↦ Isometry.of_dist_eq fun u v ↦ by
        change dist (g • u.1) (g • v.1) = dist u.1 v.1
        exact dist_smul g u.1 v.1⟩
    let S : ↥Vpᗮ →ₗ[ℝ] ↥Vpᗮ :=
      { toFun := fun v ↦ ⟨T v.1, hVm_inv σ v.1 v.2⟩
        map_add' := fun u v ↦ Subtype.ext (map_add T u.1 v.1)
        map_smul' := fun r u ↦ Subtype.ext (map_smul T r u.1) }
    have hS_sum : ∀ v : ↥Vpᗮ, v + S v + S (S v) = 0 := fun v ↦
      Subtype.ext ((hVm_mem v.1).mp v.2)
    have hS_cube : ∀ v : ↥Vpᗮ, S (S (S v)) = v := fun v ↦ Subtype.ext (hT_cube v.1)
    have hS_inner : ∀ u v : ↥Vpᗮ, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ := fun u v ↦ hT_inner u.1 v.1
    have h_inner_S : ∀ v : ↥Vpᗮ, ⟪v, S v⟫_ℝ = -(1 / 2 : ℝ) * ‖v‖ ^ 2 := fun v ↦ by
      have h1 : ⟪v, S v⟫_ℝ = ⟪S v, S (S v)⟫_ℝ := (hS_inner v (S v)).symm
      have h2 : ⟪v, S (S v)⟫_ℝ = ⟪S v, v⟫_ℝ := by
        calc ⟪v, S (S v)⟫_ℝ = ⟪S v, S (S (S v))⟫_ℝ := (hS_inner v (S (S v))).symm
          _ = ⟪S v, v⟫_ℝ := by rw [hS_cube]
      have hsum0 : ⟪v, v + S v + S (S v)⟫_ℝ = 0 := by rw [hS_sum v, inner_zero_right]
      simp only [inner_add_right] at hsum0
      rw [h2, real_inner_comm (S v) v, real_inner_self_eq_norm_sq,
        real_inner_comm v (S v)] at hsum0
      linarith
    have h_inner_S2 : ∀ v : ↥Vpᗮ, ⟪v, S (S v)⟫_ℝ = -(1 / 2 : ℝ) * ‖v‖ ^ 2 := fun v ↦ by
      have h2 : ⟪v, S (S v)⟫_ℝ = ⟪S v, v⟫_ℝ := by
        calc ⟪v, S (S v)⟫_ℝ = ⟪S v, S (S (S v))⟫_ℝ := (hS_inner v (S (S v))).symm
          _ = ⟪S v, v⟫_ℝ := by rw [hS_cube]
      rw [h2, real_inner_comm, h_inner_S]
    let J : ↥Vpᗮ →ₗ[ℝ] ↥Vpᗮ := (1 / Real.sqrt 3 : ℝ) • (S - S.comp S)
    have hJ_apply : ∀ v : ↥Vpᗮ, J v = (1 / Real.sqrt 3 : ℝ) • (S v - S (S v)) := fun _ ↦ rfl
    have hJ_sq : ∀ v : ↥Vpᗮ, J (J v) = -v := fun v ↦ by
      rw [hJ_apply]
      simp_rw [hJ_apply]
      simp only [map_sub, map_smul, ← smul_sub, smul_smul]
      have h3 : (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3) = 1 / 3 := by
        rw [← mul_div_mul_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      rw [h3]
      have hsub : (S (S v) - S (S (S v))) - (S (S (S v)) - S (S (S (S v)))) = (-3 : ℝ) • v := by
        simp only [hS_cube]
        have : S (S v) - v - (v - S v) = S v + S (S v) - 2 • v := by abel
        rw [this]
        have hSS : S v + S (S v) = -v := eq_neg_of_add_eq_zero_right (by
          have := hS_sum v; rwa [add_assoc] at this)
        rw [hSS]
        module
      rw [hsub, smul_smul]
      norm_num
    have hJ_inner_self : ∀ v : ↥Vpᗮ, ⟪v, J v⟫_ℝ = 0 := fun v ↦ by
      rw [hJ_apply, inner_smul_right, inner_sub_right, h_inner_S, h_inner_S2]
      ring
    have hJ_skew : ∀ u v : ↥Vpᗮ, ⟪J u, v⟫_ℝ = -⟪u, J v⟫_ℝ := fun u v ↦ by
      have h0 := hJ_inner_self (u + v)
      rw [map_add, inner_add_left, inner_add_right, inner_add_right,
        hJ_inner_self u, hJ_inner_self v] at h0
      rw [real_inner_comm v (J u)]
      linarith
    have hJ_norm_sq : ∀ v : ↥Vpᗮ, ‖J v‖ ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
      rw [hJ_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real]
      have h3 : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hnS : ‖S v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hS_inner, real_inner_self_eq_norm_sq]
      have hnS2 : ‖S (S v)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hS_inner, hS_inner, real_inner_self_eq_norm_sq]
      have hinS : ⟪S v, S (S v)⟫_ℝ = -(1 / 2 : ℝ) * ‖v‖ ^ 2 := by
        rw [hS_inner, h_inner_S]
      rw [h3, hnS, hnS2, hinS]
      ring
    let _ : SMul ℂ (ComplexWithJ ↥Vpᗮ) :=
      ⟨fun c v ↦ ⟨c.re • v.val + c.im • J v.val⟩⟩
    have hc_smul_def : ∀ (c : ℂ) (v : ComplexWithJ ↥Vpᗮ),
        (c • v).val = c.re • v.val + c.im • J v.val := fun _ _ ↦ rfl
    let _ : Module ℂ (ComplexWithJ ↥Vpᗮ) :=
      { smul := (· • ·)
        one_smul := fun ⟨v⟩ ↦ congrArg ComplexWithJ.mk (by
          change (1 : ℂ).re • v + (1 : ℂ).im • J v = v
          simp)
        mul_smul := fun c₁ c₂ ⟨v⟩ ↦ congrArg ComplexWithJ.mk (by
          change (c₁ * c₂).re • v + (c₁ * c₂).im • J v =
            c₁.re • (c₂.re • v + c₂.im • J v) + c₁.im • J (c₂.re • v + c₂.im • J v)
          simp only [Complex.mul_re, Complex.mul_im, smul_add, map_add, map_smul, smul_smul, hJ_sq]
          module)
        smul_zero := fun c ↦ congrArg ComplexWithJ.mk (by
          change c.re • (0 : ↥Vpᗮ) + c.im • J 0 = 0
          simp)
        smul_add := fun c ⟨u⟩ ⟨v⟩ ↦ congrArg ComplexWithJ.mk (by
          change c.re • (⟨u⟩ + ⟨v⟩ : ComplexWithJ ↥Vpᗮ).val +
              c.im • J (⟨u⟩ + ⟨v⟩ : ComplexWithJ ↥Vpᗮ).val =
            (c.re • u + c.im • J u) + (c.re • v + c.im • J v)
          rw [complexWithJ_add_val]
          simp only [map_add]
          module)
        add_smul := fun c₁ c₂ ⟨v⟩ ↦ congrArg ComplexWithJ.mk (by
          change (c₁ + c₂).re • v + (c₁ + c₂).im • J v =
            (c₁.re • v + c₁.im • J v) + (c₂.re • v + c₂.im • J v)
          simp only [Complex.add_re, Complex.add_im]
          module)
        zero_smul := fun ⟨v⟩ ↦ congrArg ComplexWithJ.mk (by
          change (0 : ℂ).re • v + (0 : ℂ).im • J v = 0
          simp) }
    have hnorm_c : ∀ (c : ℂ) (v : ComplexWithJ ↥Vpᗮ), ‖c • v‖ = ‖c‖ * ‖v‖ := fun c v ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
      change ‖(c • v).val‖ ^ 2 = (‖c‖ * ‖v.val‖) ^ 2
      rw [hc_smul_def, mul_pow, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hJ_norm_sq, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, hJ_inner_self, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      ring
    let _ : NormedSpace ℂ (ComplexWithJ ↥Vpᗮ) := ⟨fun c v ↦ (hnorm_c c v).le⟩
    let _ : Inner ℂ (ComplexWithJ ↥Vpᗮ) :=
      ⟨fun u v ↦ Complex.mk ⟪u.val, v.val⟫_ℝ ⟪J u.val, v.val⟫_ℝ⟩
    let _ : InnerProductSpace ℂ (ComplexWithJ ↥Vpᗮ) :=
      { norm_sq_eq_re_inner := fun u ↦ by
          change ‖u.val‖ ^ 2 = ⟪u.val, u.val⟫_ℝ
          exact (real_inner_self_eq_norm_sq u.val).symm
        conj_inner_symm := fun u v ↦ by
          change starRingEnd ℂ (Complex.mk ⟪v.val, u.val⟫_ℝ ⟪J v.val, u.val⟫_ℝ) =
            Complex.mk ⟪u.val, v.val⟫_ℝ ⟪J u.val, v.val⟫_ℝ
          apply Complex.ext
          · simp [real_inner_comm]
          · simp only [Complex.conj_im]
            rw [hJ_skew, real_inner_comm, hJ_skew]
            ring
        add_left := fun u v w ↦ by
          change Complex.mk ⟪(u + v).val, w.val⟫_ℝ ⟪J (u + v).val, w.val⟫_ℝ =
            Complex.mk ⟪u.val, w.val⟫_ℝ ⟪J u.val, w.val⟫_ℝ +
            Complex.mk ⟪v.val, w.val⟫_ℝ ⟪J v.val, w.val⟫_ℝ
          rw [complexWithJ_add_val]
          apply Complex.ext <;> simp [map_add, inner_add_left]
        smul_left := fun u v c ↦ by
          change Complex.mk ⟪(c • u).val, v.val⟫_ℝ ⟪J (c • u).val, v.val⟫_ℝ =
            starRingEnd ℂ c * Complex.mk ⟪u.val, v.val⟫_ℝ ⟪J u.val, v.val⟫_ℝ
          rw [hc_smul_def]
          apply Complex.ext
          · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
              inner_add_left, inner_smul_left, RCLike.conj_to_real]
            ring
          · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im,
              map_add, map_smul, hJ_sq, inner_add_left, inner_smul_left, RCLike.conj_to_real,
              inner_neg_left]
            ring }
    have hfinC : FiniteDimensional ℂ (ComplexWithJ ↥Vpᗮ) := by
      let bR := stdOrthonormalBasis ℝ ↥Vpᗮ
      let S₀ : Finset (ComplexWithJ ↥Vpᗮ) := Finset.univ.image fun i ↦ ⟨bR i⟩
      have hspan : Submodule.span ℂ (S₀ : Set (ComplexWithJ ↥Vpᗮ)) = ⊤ := by
        rw [eq_top_iff]
        intro ⟨v⟩ _
        have hv_span : v = ∑ i, bR.repr v i • bR i := (bR.sum_repr v).symm
        have hsum_val : ∀ (f : Fin (Module.finrank ℝ ↥Vpᗮ) → ComplexWithJ ↥Vpᗮ),
            (∑ i, f i).val = ∑ i, (f i).val := by
          intro f
          induction (Finset.univ : Finset (Fin (Module.finrank ℝ ↥Vpᗮ)))
            using Finset.induction_on with
          | empty => rfl
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, complexWithJ_add_val, ih]
        have hmk : ∀ a b : ComplexWithJ ↥Vpᗮ, a.val = b.val → a = b := fun ⟨_⟩ ⟨_⟩ h ↦
          congrArg ComplexWithJ.mk h
        have hcv : (⟨v⟩ : ComplexWithJ ↥Vpᗮ) = ∑ i, ((bR.repr v i : ℝ) : ℂ) • ⟨bR i⟩ := by
          apply hmk
          change v = (∑ i, ((bR.repr v i : ℝ) : ℂ) • (⟨bR i⟩ : ComplexWithJ ↥Vpᗮ)).val
          rw [hsum_val]
          convert hv_span using 2 with i
          change ((bR.repr v i : ℝ) : ℂ).re • bR i + ((bR.repr v i : ℝ) : ℂ).im • J (bR i) =
            bR.repr v i • bR i
          simp
        rw [hcv]
        refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      exact Module.finite_def.mpr ⟨S₀, hspan⟩
    let bC := stdOrthonormalBasis ℂ (ComplexWithJ ↥Vpᗮ)
    let k := Module.finrank ℂ (ComplexWithJ ↥Vpᗮ)
    let ω₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    have hprim : IsPrimitiveRoot ω₀ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    let ω : rootsOfUnity 3 ℂ := hprim.toRootsOfUnity
    have hω_re_im : ω₀ = Complex.mk (-1 / 2) (Real.sqrt 3 / 2) := by
      change Complex.exp (2 * Real.pi * Complex.I / 3) = _
      rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re]
        have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
      · rw [Complex.exp_ofReal_mul_I_im]
        have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]
    have hS_omega : ∀ v : ↥Vpᗮ, (⟨S v⟩ : ComplexWithJ ↥Vpᗮ) = ω₀ • ⟨v⟩ := fun v ↦ by
      apply congrArg ComplexWithJ.mk
      change S v = ω₀.re • v + ω₀.im • J v
      rw [hω_re_im, hJ_apply, smul_smul]
      have hsqrt3 : (Real.sqrt 3 / 2) * (1 / Real.sqrt 3) = 1 / 2 := by
        have hs : Real.sqrt 3 ≠ 0 := by positivity
        field_simp [hs]
      rw [hsqrt3]
      have hSS : S (S v) = -v - S v := by
        have := hS_sum v
        rw [add_assoc] at this
        exact eq_sub_of_add_eq' (eq_neg_of_add_eq_zero_right this)
      rw [hSS]
      module
    have hσ2_ne_1 : σ ^ 2 ≠ 1 := by
      intro h2
      have hmul : σ ^ 2 * σ = σ ^ 3 := by group
      rw [h2, one_mul, hσ3] at hmul
      exact hσ1 hmul
    have hσ2_ne_σ : σ ^ 2 ≠ σ := by
      intro h2
      have hmul : σ * σ = σ * 1 := by simpa [pow_two] using h2
      exact hσ1 (mul_left_cancel hmul)
    have hω3 : ω ^ 3 = 1 := by
      apply Subtype.ext; apply Units.ext
      rw [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val]
      exact hprim.pow_eq_one
    have hω4 : ω ^ 2 * ω ^ 2 = ω := by
      calc ω ^ 2 * ω ^ 2 = ω ^ 3 * ω := by group
        _ = ω := by rw [hω3, one_mul]
    have h4 : σ ^ 2 * σ ^ 2 = σ := by
      calc σ ^ 2 * σ ^ 2 = σ ^ 3 * σ := by group
        _ = σ := by rw [hσ3, one_mul]
    have hσ_mul_σ2 : σ * σ ^ 2 = 1 := by
      calc σ * σ ^ 2 = σ ^ 3 := by group
        _ = 1 := hσ3
    have hσ2_mul_σ : σ ^ 2 * σ = 1 := by
      calc σ ^ 2 * σ = σ ^ 3 := by group
        _ = 1 := hσ3
    have hω_mul_ω2 : ω * ω ^ 2 = 1 := by
      calc ω * ω ^ 2 = ω ^ 3 := by group
        _ = 1 := hω3
    have hω2_mul_ω : ω ^ 2 * ω = 1 := by
      calc ω ^ 2 * ω = ω ^ 3 := by group
        _ = 1 := hω3
    let φ : G →* rootsOfUnity 3 ℂ :=
      { toFun := fun g ↦ if g = 1 then 1 else if g = σ then ω else ω ^ 2
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by
          rcases hG g₁ with rfl | rfl | rfl <;> rcases hG g₂ with rfl | rfl | rfl
          · simp
          · simp [hσ1]
          · simp [hσ2_ne_1, hσ2_ne_σ]
          · simp [hσ1]
          · rw [← pow_two, ite_eq_right hσ2_ne_1, ite_eq_right hσ2_ne_σ, ite_eq_right hσ1,
              ite_eq_left rfl, pow_two]
          · rw [hσ_mul_σ2, ite_eq_left rfl, ite_eq_right hσ1, ite_eq_left rfl,
              ite_eq_right hσ2_ne_1, ite_eq_right hσ2_ne_σ, hω_mul_ω2]
          · simp [hσ2_ne_1, hσ2_ne_σ]
          · rw [hσ2_mul_σ, ite_eq_left rfl, ite_eq_right hσ2_ne_1, ite_eq_right hσ2_ne_σ,
              ite_eq_right hσ1, ite_eq_left rfl, hω2_mul_ω]
          · rw [h4, ite_eq_right hσ1, ite_eq_left rfl, ite_eq_right hσ2_ne_1,
              ite_eq_right hσ2_ne_σ, hω4] }
    let ι : ↥Vpᗮ → EuclideanSpace ℂ (Fin k) := fun v ↦ bC.repr ⟨v⟩
    have hι : Isometry ι := Isometry.of_dist_eq fun u v ↦ by
      have heq := bC.repr.isometry.dist_eq ⟨u⟩ ⟨v⟩
      change dist (bC.repr ⟨u⟩) (bC.repr ⟨v⟩) = dist u v
      rw [heq]
      rfl
    have heq : ∀ (g : G) (v : ↥Vpᗮ),
        ι (@HSMul.hSMul G ↥Vpᗮ ↥Vpᗮ (@instHSMul G ↥Vpᗮ mG.toSMul) g v) = φ g • ι v := by
      intro g v
      rcases hG g with rfl | hg | hg
      · simp [φ, ι, one_smul]
      · rw [hg]
        change bC.repr ⟨S v⟩ = (if σ = 1 then 1 else if σ = σ then ω else ω ^ 2) • bC.repr ⟨v⟩
        rw [ite_eq_right hσ1, ite_eq_left rfl, hS_omega v, map_smul]
        rfl
      · rw [hg]
        have hSSv : @HSMul.hSMul G ↥Vpᗮ ↥Vpᗮ (@instHSMul G ↥Vpᗮ mG.toSMul) (σ ^ 2) v = S (S v) := by
          apply Subtype.ext
          change (σ ^ 2) • v.1 = T (T v.1)
          rw [pow_two, mul_smul, ← hT_apply, ← hT_apply]
        rw [hSSv]
        change bC.repr ⟨S (S v)⟩ =
          (if σ ^ 2 = 1 then 1 else if σ ^ 2 = σ then ω else ω ^ 2) • bC.repr ⟨v⟩
        rw [ite_eq_right hσ2_ne_1, ite_eq_right hσ2_ne_σ]
        have hS2_omega : (⟨S (S v)⟩ : ComplexWithJ ↥Vpᗮ) = ω₀ ^ 2 • ⟨v⟩ := by
          rw [hS_omega (S v), hS_omega v, smul_smul, pow_two]
        rw [hS2_omega, map_smul]
        rfl
    have hsub_min : ∀ (v₁ v₂ : ↥Vpᗮ) (ζ : rootsOfUnity 3 ℂ), ∃ g : G,
        @dist ↥Vpᗮ _ (@HSMul.hSMul G ↥Vpᗮ ↥Vpᗮ (@instHSMul G ↥Vpᗮ mG.toSMul) g v₁) v₂ ≤
          dist (ζ • ι v₁) (ι v₂) := by
      intro v₁ v₂ ζ
      have hζ_pow : ((ζ : ℂˣ) : ℂ) ^ 3 = 1 := by
        have hmem : (ζ : ℂˣ) ^ 3 = 1 := (mem_rootsOfUnity 3 (ζ : ℂˣ)).mp ζ.2
        simpa using congrArg (fun x : ℂˣ ↦ (x : ℂ)) hmem
      obtain ⟨j, hj_lt, hj_eq⟩ := hprim.eq_pow_of_pow_eq_one hζ_pow
      have hζ_elem : ∃ g : G, φ g = ζ := by
        interval_cases j
        · exact ⟨1, Subtype.ext (Units.ext (by simp [φ, hj_eq.symm]))⟩
        · refine ⟨σ, Subtype.ext (Units.ext ?_)⟩
          change (((if σ = 1 then 1 else if σ = σ then ω else ω ^ 2 : rootsOfUnity 3 ℂ) :
            ℂˣ) : ℂ) = ((ζ : ℂˣ) : ℂ)
          rw [ite_eq_right hσ1, ite_eq_left rfl]
          change ω₀ = ((ζ : ℂˣ) : ℂ)
          simpa using hj_eq
        · refine ⟨σ ^ 2, Subtype.ext (Units.ext ?_)⟩
          change (((if σ ^ 2 = 1 then 1 else if σ ^ 2 = σ then ω else ω ^ 2 :
            rootsOfUnity 3 ℂ) : ℂˣ) : ℂ) = ((ζ : ℂˣ) : ℂ)
          rw [ite_eq_right hσ2_ne_1, ite_eq_right hσ2_ne_σ, SubgroupClass.coe_pow,
            Units.val_pow_eq_pow_val]
          exact hj_eq
      obtain ⟨g, hg⟩ := hζ_elem
      refine ⟨g, ?_⟩
      rw [← hg, ← heq g v₁, hι.dist_eq]
    have hle_sub := @hilbertDistortion_orbitRelQuotient_le_of_submetric G ↥Vpᗮ
      (rootsOfUnity 3 ℂ) (EuclideanSpace ℂ (Fin k)) _ _ mG isoG _ _ _ _ φ ι hι heq hsub_min
    exact hle_sub.trans (hilbertDistortion_orbitRelQuotient_rootsOfUnity_three_euclidean_le k)

/-- Exact evaluation $c_2(\mathbb{C} / C_3) = 3/2$. -/
theorem hilbertDistortion_orbitRelQuotient_rootsOfUnity_three_complex :
    hilbertDistortion (MulAction.orbitRel.Quotient (rootsOfUnity 3 ℂ) ℂ) = 3 / 2 := by
  refine le_antisymm ?_ three_halves_le_hilbertDistortion_orbitRelQuotient_rootsOfUnity_three
  let ω₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hprim : IsPrimitiveRoot ω₀ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  let ω : rootsOfUnity 3 ℂ := hprim.toRootsOfUnity
  have heq : hilbertDistortion (MulAction.orbitRel.Quotient (rootsOfUnity 3 ℂ) ℂ) =
      hilbertDistortion (MulAction.orbitRel.Quotient (rootsOfUnity 3 ℂ)
        (EuclideanSpace ℂ (Fin 1))) := by
    let e0 : ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 1) :=
      { toFun := fun z ↦ WithLp.toLp 2 (fun _ ↦ z)
        invFun := fun x ↦ x.ofLp 0
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ by
          ext i
          fin_cases i
          rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let e : ℂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1) :=
      { toLinearEquiv := e0
        norm_map' := fun z ↦ by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ z)‖ ^ 2 = ‖z‖ ^ 2
          rw [PiLp.norm_sq_eq_of_L2]
          simp }
    refine hilbertDistortion_orbitRelQuotient_eq_of_equivariant (MulEquiv.refl _) e.toIsometryEquiv
      fun ζ z ↦ ?_
    change e (((ζ : ℂˣ) : ℂ) • z) = ((ζ : ℂˣ) : ℂ) • e z
    exact map_smul e ((ζ : ℂˣ) : ℂ) z
  rw [heq]
  exact hilbertDistortion_orbitRelQuotient_rootsOfUnity_three_euclidean_le 1

end OrderThreeQuotientUpperBound

end Metric
