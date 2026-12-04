/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Topology.MetricSpace.SeparatedSet

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.Topology.MetricSpace.AlmostHomogeneous

/-!
# Euclidean Ball Packing and Covering Bounds

Volumetric lower and upper bounds for separated subsets of closed Euclidean balls in
`EuclideanSpace ℝ (Fin d)` and `EuclideanSpace ℂ (Fin k)`, built on `Metric.IsSeparatedBy`,
`Metric.exists_finset_maximal_isSeparatedBy`, and `Metric.euclidean_packing_bound`:

1. **Closed-ball lower bound via maximal separated sets**: for any `d : ℕ`, `0 < R`, and
   `0 < ρ`, `Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R` contains a finite
   `(2 * ρ)`-separated subset `S` with `(R / (2 * ρ)) ^ d ≤ (S.card : ℝ)`.
2. **Closed-ball upper bound**: every `ρ`-separated subset `S ⊆ Metric.closedBall u R`
   (`0 < R`, `0 < ρ`) is finite and satisfies `(S.ncard : ℝ) ≤ (1 + 2 * R / ρ) ^ d`.
3. **Complex Euclidean identification $\mathbb{C}^k \simeq_{\ell i} \mathbb{R}^{2k}$**:
   canonical real linear isometric equivalence `PaperLib.Metric.euclideanSpaceComplexEquivReal` and
   its closed-ball packing lower and upper bounds in real dimension `2 * k`.

## Main definitions

- `PaperLib.Metric.euclideanSpaceComplexEquivReal`: canonical real linear isometric equivalence
  `EuclideanSpace ℂ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * k))`.

## Main results

- `PaperLib.Metric.exists_finset_closedBall_isSeparatedBy`: existence of a `(2 * ρ)`-separated
  `Finset` in `Metric.closedBall 0 R` of cardinality at least `(R / (2 * ρ)) ^ d`.
- `PaperLib.Metric.closedBall_ncard_le_of_isSeparatedBy`,
  `PaperLib.Metric.finset_card_le_of_closedBall_isSeparatedBy`: finiteness and
  `(1 + 2 * R / ρ) ^ d` upper bound for `ρ`-separated subsets of `Metric.closedBall u R`.
- `PaperLib.Metric.exists_finset_closedBall_complex_isSeparatedBy`,
  `PaperLib.Metric.closedBall_complex_ncard_le_of_isSeparatedBy`: complex closed-ball packing
  lower and upper bounds in real dimension `2 * k`.

## References

- V. D. Milman and G. Schechtman, *Asymptotic Theory of Finite Dimensional Normed Spaces*, Lecture
  Notes in Mathematics **1200**, Springer, Berlin, 1986, `doi:10.1007/bfb0075912`.
- R. Vershynin, *High-Dimensional Probability*, Cambridge Series in Statistical and Probabilistic
  Mathematics **47**, Cambridge University Press, 2018, `doi:10.1017/9781108231596`.

## Tags

Euclidean packing, separated set, covering bound, closed ball, linear isometry
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.Metric

/-! ### 1. Closed-Ball Packing Lower and Upper Bounds in `EuclideanSpace ℝ (Fin d)` -/

section RealEuclideanPacking

/-- **Volumetric lower bound for Euclidean closed-ball packings.** For any `d : ℕ`, `0 < R`, and
`0 < ρ`, there exists a finite `(2 * ρ)`-separated subset `S ⊆ Metric.closedBall 0 R` in
`EuclideanSpace ℝ (Fin d)` with `(R / (2 * ρ)) ^ d ≤ (S.card : ℝ)`. -/
theorem exists_finset_closedBall_isSeparatedBy (d : ℕ) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedBall 0 R ∧
      IsSeparatedBy (2 * ρ) (S : Set (EuclideanSpace ℝ (Fin d))) ∧
      (R / (2 * ρ)) ^ d ≤ (S.card : ℝ) := by
  classical
  cases d with
  | zero =>
    refine ⟨{0}, by simp [hR.le], ?_, by simp⟩
    intro x hx y hy hxy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  | succ m =>
    let d := m + 1
    let B : ℕ := ⌈(1 + 2 * (R + 1) / (2 * ρ)) ^ d⌉₊
    have hbdd : ∀ T : Finset (EuclideanSpace ℝ (Fin d)),
        (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedBall 0 R →
        IsSeparatedBy (2 * ρ) (T : Set (EuclideanSpace ℝ (Fin d))) → T.card ≤ B := by
      intro T hT hsep
      have hsub_open : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball 0 (R + 1) :=
        hT.trans (closedBall_subset_ball (by linarith))
      have hpack := (euclidean_packing_bound (0 : EuclideanSpace ℝ (Fin d))
        (by positivity : 0 < R + 1) (by positivity : 0 < 2 * ρ) hsub_open hsep).2
      rw [Set.ncard_coe_finset] at hpack
      exact Nat.cast_le.mp (hpack.trans (Nat.le_ceil _))
    obtain ⟨S, hS_sub, hS_sep, -, hS_cov⟩ :=
      exists_finset_maximal_isSeparatedBy (by positivity : 0 < 2 * ρ) ⟨B, hbdd⟩
    refine ⟨S, hS_sub, hS_sep, ?_⟩
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    have hvol_le :
        ENNReal.ofReal (R ^ d) * μ (ball 0 1) ≤
          (S.card : ℝ≥0∞) * ENNReal.ofReal ((2 * ρ) ^ d) * μ (ball 0 1) := by
      calc ENNReal.ofReal (R ^ d) * μ (ball 0 1)
        _ = μ (ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
          rw [Measure.addHaar_ball_of_pos μ 0 hR, hfinrank]
        _ = μ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
          (Measure.addHaar_closedBall_eq_addHaar_ball μ 0 R).symm
        _ ≤ μ (⋃ x ∈ S, ball x (2 * ρ)) := measure_mono hS_cov
        _ ≤ ∑ x ∈ S, μ (ball x (2 * ρ)) := measure_biUnion_finset_le S _
        _ = ∑ _x ∈ S, ENNReal.ofReal ((2 * ρ) ^ d) * μ (ball 0 1) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Measure.addHaar_ball_of_pos μ x (by positivity), hfinrank]
        _ = (S.card : ℝ≥0∞) * ENNReal.ofReal ((2 * ρ) ^ d) * μ (ball 0 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hunit_ne_zero : μ (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
      (measure_ball_pos μ 0 zero_lt_one).ne'
    have hunit_ne_top : μ (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have hmul_le : ENNReal.ofReal (R ^ d) ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal ((2 * ρ) ^ d) := by
      have h1 := mul_le_mul_left hvol_le (μ (ball 0 1))⁻¹
      rwa [mul_assoc, ENNReal.mul_inv_cancel hunit_ne_zero hunit_ne_top, mul_one,
        mul_assoc, ENNReal.mul_inv_cancel hunit_ne_zero hunit_ne_top, mul_one] at h1
    have hreal : R ^ d ≤ (S.card : ℝ) * (2 * ρ) ^ d := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg S.card)] at hmul_le
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmul_le
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact hreal

/-- **Closed-ball Euclidean packing upper bound.** Every `ρ`-separated subset
`S ⊆ Metric.closedBall u R` in `EuclideanSpace ℝ (Fin d)` (`0 < R`, `0 < ρ`) is finite and
satisfies `(S.ncard : ℝ) ≤ (1 + 2 * R / ρ) ^ d`. -/
theorem closedBall_ncard_le_of_isSeparatedBy {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ closedBall u R) (hsep : IsSeparatedBy ρ S) :
    S.Finite ∧ (S.ncard : ℝ) ≤ (1 + 2 * R / ρ) ^ d := by
  have h1 := euclidean_packing_bound u (by positivity : 0 < R + 1) hρ
    (hS.trans (closedBall_subset_ball (by linarith))) hsep
  refine ⟨h1.1, ?_⟩
  have hlim : Tendsto (fun ε : ℝ ↦ (1 + 2 * (R + ε) / ρ) ^ d) (𝓝[>] 0)
      (𝓝 ((1 + 2 * (R + 0) / ρ) ^ d)) :=
    ((by fun_prop : Continuous fun ε : ℝ ↦ (1 + 2 * (R + ε) / ρ) ^ d).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, (S.ncard : ℝ) ≤ (1 + 2 * (R + ε) / ρ) ^ d := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (euclidean_packing_bound u (by positivity : 0 < R + ε) hρ
      (hS.trans (closedBall_subset_ball (by linarith))) hsep).2
  simpa using ge_of_tendsto hlim hev

/-- `Finset` specialization of `PaperLib.Metric.closedBall_ncard_le_of_isSeparatedBy`. -/
theorem finset_card_le_of_closedBall_isSeparatedBy {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedBall u R)
    (hsep : IsSeparatedBy ρ (S : Set (EuclideanSpace ℝ (Fin d)))) :
    (S.card : ℝ) ≤ (1 + 2 * R / ρ) ^ d := by
  simpa [Set.ncard_coe_finset] using (closedBall_ncard_le_of_isSeparatedBy u hR hρ hS hsep).2

end RealEuclideanPacking

/-! ### 2. Real Linear Isometric Equivalence $\mathbb{C}^k \simeq_{\ell i} \mathbb{R}^{2k}$ -/

section ComplexEuclideanPacking

/-- Canonical real linear isometric equivalence identifying `EuclideanSpace ℂ (Fin k)` with
`EuclideanSpace ℝ (Fin (2 * k))` by separating real and imaginary coordinates. -/
@[expose]
noncomputable def euclideanSpaceComplexEquivReal (k : ℕ) :
    EuclideanSpace ℂ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * k)) where
  toFun x := WithLp.toLp 2 fun i : Fin (2 * k) ↦
    match ((finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm) i with
    | Sum.inl j => (x.ofLp j).re
    | Sum.inr j => (x.ofLp j).im
  invFun y := WithLp.toLp 2 fun j : Fin k ↦
    ⟨y.ofLp (((finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm).symm (Sum.inl j)),
     y.ofLp (((finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm).symm (Sum.inr j))⟩
  map_add' x₁ x₂ := by
    ext i
    simp only [WithLp.ofLp_add, Pi.add_apply]
    cases ((finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm) i <;> simp
  map_smul' r x := by
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
    cases ((finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm) i <;> simp
  left_inv x := by
    ext j
    let e := (finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm
    change Complex.mk
      (match e (e.symm (Sum.inl j)) with
        | Sum.inl j => (x.ofLp j).re
        | Sum.inr j => (x.ofLp j).im)
      (match e (e.symm (Sum.inr j)) with
        | Sum.inl j => (x.ofLp j).re
        | Sum.inr j => (x.ofLp j).im) = x.ofLp j
    rw [e.apply_symm_apply, e.apply_symm_apply]
  right_inv y := by
    ext i
    let e := (finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm
    change (match e i with
      | Sum.inl j => y.ofLp (e.symm (Sum.inl j))
      | Sum.inr j => y.ofLp (e.symm (Sum.inr j))) = y.ofLp i
    rcases h : e i with j | j
    · have hi : e.symm (Sum.inl j) = i := e.symm_apply_eq.mpr h.symm
      dsimp only
      rw [hi]
    · have hi : e.symm (Sum.inr j) = i := e.symm_apply_eq.mpr h.symm
      dsimp only
      rw [hi]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    let e := (finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm
    change ∑ i : Fin (2 * k),
        (match e i with | Sum.inl j => (x.ofLp j).re | Sum.inr j => (x.ofLp j).im) ^ 2 =
      ∑ j : Fin k, ‖x.ofLp j‖ ^ 2
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- Existence of a `(2 * ρ)`-separated `Finset` in `Metric.closedBall 0 R` of
`EuclideanSpace ℂ (Fin k)` of cardinality at least `(R / (2 * ρ)) ^ (2 * k)`. -/
theorem exists_finset_closedBall_complex_isSeparatedBy (k : ℕ) {R ρ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) :
    ∃ S : Finset (EuclideanSpace ℂ (Fin k)),
      (S : Set (EuclideanSpace ℂ (Fin k))) ⊆ closedBall 0 R ∧
      IsSeparatedBy (2 * ρ) (S : Set (EuclideanSpace ℂ (Fin k))) ∧
      (R / (2 * ρ)) ^ (2 * k) ≤ (S.card : ℝ) := by
  classical
  obtain ⟨S₀, hS₀_sub, hS₀_sep, hS₀_card⟩ :=
    exists_finset_closedBall_isSeparatedBy (2 * k) hR hρ
  let e := euclideanSpaceComplexEquivReal k
  let S : Finset (EuclideanSpace ℂ (Fin k)) := S₀.map e.symm.toEquiv.toEmbedding
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_coe.mp hx |> Finset.mem_map.mp with ⟨y, hy, rfl⟩
    have hy' := hS₀_sub (Finset.mem_coe.mpr hy)
    simpa [mem_closedBall, dist_zero_right, e.symm.norm_map] using hy'
  · intro x hx y hy hxy
    rcases Finset.mem_coe.mp hx |> Finset.mem_map.mp with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_coe.mp hy |> Finset.mem_map.mp with ⟨y₀, hy₀, rfl⟩
    have hne : x₀ ≠ y₀ := fun h ↦ hxy (congrArg e.symm h)
    simpa [e.symm.isometry.dist_eq] using
      hS₀_sep (Finset.mem_coe.mpr hx₀) (Finset.mem_coe.mpr hy₀) hne
  · simpa [S] using hS₀_card

/-- Upper bound `(S.ncard : ℝ) ≤ (1 + 2 * R / ρ) ^ (2 * k)` for every `ρ`-separated subset
`S ⊆ Metric.closedBall u R` in `EuclideanSpace ℂ (Fin k)`. -/
theorem closedBall_complex_ncard_le_of_isSeparatedBy {k : ℕ} (u : EuclideanSpace ℂ (Fin k))
    {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) {S : Set (EuclideanSpace ℂ (Fin k))}
    (hS : S ⊆ closedBall u R) (hsep : IsSeparatedBy ρ S) :
    S.Finite ∧ (S.ncard : ℝ) ≤ (1 + 2 * R / ρ) ^ (2 * k) := by
  let e := euclideanSpaceComplexEquivReal k
  have hsub : e '' S ⊆ closedBall (e u) R := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [mem_closedBall, e.isometry.dist_eq] using hS hx
  have hsep' : IsSeparatedBy ρ (e '' S) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg e h)
    simpa [e.isometry.dist_eq] using hsep hx hy hxy
  obtain ⟨hfin, hcard⟩ := closedBall_ncard_le_of_isSeparatedBy (e u) hR hρ hsub hsep'
  refine ⟨hfin.of_finite_image e.injective.injOn, ?_⟩
  rwa [Set.ncard_image_of_injective S e.injective] at hcard

end ComplexEuclideanPacking

end PaperLib.Metric
