module

public import PaperLib.Analysis.TwoEndsFurstenberg.PlanarSlopeProjection

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discretized Planar Projections and Kaufman Projection Bound

Quantitative single-scale discretized Kaufman projection theorem for Frostman probability
measures in `EuclideanSpace ℝ (Fin 2)` and direction measures on `ℝ`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `PaperLib.MeasureTheory.discretized_kaufman_projection`: for every $R \in \mathbb{R}$,
  $s, \tau > 0$, $C_\mu, C_\nu > 0$, and $0 < u < \min(s, \tau)$, there exists $\delta_0 > 0$
  such that for all $\delta \in (0, \delta_0]$, every $(s, C_\mu, 1)$-Frostman probability measure
  $\mu$ on $\mathbb{R}^2$ supported in $\overline{B}(0, R)$, and every $(\tau, C_\nu, 1)$-Frostman
  probability measure $\nu$ on $\mathbb{R}$ supported in $\overline{B}(0, R)$, some
  $\theta \in \mathrm{supp}(\nu)$ satisfies both external and internal $\delta$-covering bounds
  $\mathcal{N}_\delta(\pi_\theta(\mathrm{supp}(\mu))) \ge
  \mathcal{N}_\delta^{\mathrm{ext}}(\pi_\theta(\mathrm{supp}(\mu))) \ge \delta^{-u}$.
- `PaperLib.MeasureTheory.discretized_kaufman_projection_of_diam_pos`: specialization to
  positive-diameter measures supported in $\overline{B}(0, R)$ satisfying an upper $s$-regular
  ball bound up to $\mathrm{diam}(\mathrm{supp}(\mu))$.

## Main results

- `PaperLib.MeasureTheory.discretized_kaufman_projection`
- `PaperLib.MeasureTheory.discretized_kaufman_projection_of_diam_pos`

## References

- R. Kaufman, *On Hausdorff dimension of projections*, Mathematika **15** (1968), 153–155,
  doi:10.1112/s0025579300002503.
- P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge Studies in Advanced Mathematics
  150, Cambridge University Press, 2015, doi:10.1017/CBO9781316227619.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge University Press, 1995, doi:10.1017/CBO9780511623813.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace PaperLib.MeasureTheory

/-! ### 1. Discretized Cauchy--Schwarz Covering Lower Bound -/

section DiscretizedCauchySchwarz

private lemma inv_externalCoveringNumber_le_prod_strip
    {δ : ℝ≥0}
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (θ : ℝ)
    (htop : Metric.externalCoveringNumber δ (Metric.planarSlopeProj θ '' μ.support) ≠ ⊤) :
    (1 : ℝ≥0∞) ≤
      (Metric.externalCoveringNumber δ (Metric.planarSlopeProj θ '' μ.support) : ℝ≥0∞) *
        (μ.prod μ)
          {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
            dist (Metric.planarSlopeProj θ p.1) (Metric.planarSlopeProj θ p.2) ≤ 2 * (δ : ℝ)} := by
  have h_ex :
      ∃ N : Set ℝ, Metric.IsCover δ (Metric.planarSlopeProj θ '' μ.support) N ∧
        N.encard = Metric.externalCoveringNumber δ (Metric.planarSlopeProj θ '' μ.support) := by
    have : Nonempty {N : Set ℝ // Metric.IsCover δ (Metric.planarSlopeProj θ '' μ.support) N} :=
      ⟨⟨Metric.planarSlopeProj θ '' μ.support,
        Metric.IsCover.refl δ (Metric.planarSlopeProj θ '' μ.support)⟩⟩
    obtain ⟨⟨N, hN⟩, hN_eq⟩ :=
      ENat.exists_eq_iInf
        (fun N : {N : Set ℝ // Metric.IsCover δ (Metric.planarSlopeProj θ '' μ.support) N} ↦
          (N : Set ℝ).encard)
    refine ⟨N, hN, ?_⟩
    rw [hN_eq, Metric.externalCoveringNumber, iInf_subtype]
  obtain ⟨N, hN_cov, hN_card⟩ := h_ex
  have hN_fin : N.Finite := Set.encard_ne_top_iff.mp (hN_card.symm ▸ htop)
  lift N to Finset ℝ using hN_fin
  rw [← hN_card, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  let l : List ℝ := N.toList
  have hl_len : l.length = N.card := Finset.length_toList N
  let B : ℕ → Set ℝ := fun i ↦
    if h : i < l.length then Metric.closedBall (l[i]) (δ : ℝ) else ∅
  let D : ℕ → Set ℝ := disjointed B
  let A : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦
    Metric.planarSlopeProj θ ⁻¹' D i
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ by
    dsimp [B]
    split_ifs
    · exact measurableSet_closedBall
    · exact MeasurableSet.empty
  have hD_meas : ∀ i, MeasurableSet (D i) := MeasurableSet.disjointed hB_meas
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    (hD_meas i).preimage (Metric.measurable_planarSlopeProj θ)
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun i j hij ↦
    (disjoint_disjointed B hij).preimage (Metric.planarSlopeProj θ)
  have hsupp_sub : μ.support ⊆ ⋃ i ∈ Finset.range l.length, A i := by
    intro x hx
    have hcov : Metric.planarSlopeProj θ x ∈ ⋃ y ∈ (N : Set ℝ), Metric.closedEBall y δ :=
      Metric.isCover_iff_subset_iUnion_closedEBall.mp hN_cov ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion, exists_prop] at hcov
    obtain ⟨y, hyN, hy_ball⟩ := hcov
    have hy_l : y ∈ l := Finset.mem_toList.mpr hyN
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy_l
    have hy_B : Metric.planarSlopeProj θ x ∈ B i := by
      dsimp [B]
      simp only [hi, ↓reduceDIte]
      exact Metric.mem_closedBall.mpr
        (by simpa [Metric.mem_closedEBall, edist_dist] using hy_ball)
    have hy_D : Metric.planarSlopeProj θ x ∈ ⋃ j, D j := by
      rw [iUnion_disjointed]
      exact Set.mem_iUnion.mpr ⟨i, hy_B⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy_D
    have hj_lt : j < l.length := by
      by_contra hge
      have hsub : D j ⊆ B j := disjointed_subset B j
      have hB_empty : B j = ∅ := by dsimp [B]; simp only [hge, ↓reduceDIte]
      rw [hB_empty, Set.subset_empty_iff] at hsub
      simp [hsub] at hj
    exact Set.mem_biUnion (Finset.mem_range.mpr hj_lt) hj
  have hsum_ge_one : (1 : ℝ≥0∞) ≤ ∑ i ∈ Finset.range l.length, μ (A i) := by
    have hμ_supp : μ μ.support = 1 := by
      have h := measure_add_measure_compl (μ := μ)
        (Measure.isClosed_support (μ := μ)).measurableSet
      rw [Measure.measure_compl_support, add_zero, measure_univ] at h
      exact h
    calc (1 : ℝ≥0∞) = μ μ.support := hμ_supp.symm
      _ ≤ μ (⋃ i ∈ Finset.range l.length, A i) := measure_mono hsupp_sub
      _ = ∑ i ∈ Finset.range l.length, μ (A i) :=
          measure_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij) (fun i _ ↦ hA_meas i)
  have hsum_real_ge_one : (1 : ℝ) ≤ ∑ i ∈ Finset.range l.length, (μ (A i)).toReal := by
    have hfin : ∀ i ∈ Finset.range l.length, μ (A i) ≠ ⊤ := fun i _ ↦ measure_ne_top μ (A i)
    rw [← ENNReal.toReal_one]
    calc (1 : ℝ≥0∞).toReal
        ≤ (∑ i ∈ Finset.range l.length, μ (A i)).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hsum_ge_one
      _ = ∑ i ∈ Finset.range l.length, (μ (A i)).toReal := ENNReal.toReal_sum hfin
  have hcs :
      (1 : ℝ) ≤ (l.length : ℝ) * ∑ i ∈ Finset.range l.length, ((μ (A i)).toReal) ^ 2 := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range l.length)
      (fun _ ↦ (1 : ℝ)) (fun i ↦ (μ (A i)).toReal)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hsq
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (∑ i ∈ Finset.range l.length, (μ (A i)).toReal) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hsum_real_ge_one 2
      _ ≤ (l.length : ℝ) * ∑ i ∈ Finset.range l.length, ((μ (A i)).toReal) ^ 2 := hsq
  have hcs_enn :
      (1 : ℝ≥0∞) ≤ (N.card : ℝ≥0∞) * ∑ i ∈ Finset.range l.length, μ (A i) * μ (A i) := by
    have hrhs_eq :
        ((l.length : ℝ) * ∑ i ∈ Finset.range l.length, ((μ (A i)).toReal) ^ 2) =
          ((N.card : ℝ≥0∞) * ∑ i ∈ Finset.range l.length, μ (A i) * μ (A i)).toReal := by
      have hfin : ∀ i ∈ Finset.range l.length, μ (A i) * μ (A i) ≠ ⊤ :=
        fun i _ ↦ ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum hfin, hl_len]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ENNReal.toReal_mul, sq]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N.card)
        (ENNReal.sum_ne_top.mpr fun i _ ↦
          ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)))]
    exact ENNReal.ofReal_le_ofReal (hcs.trans_eq hrhs_eq)
  have hprod_sub :
      (⋃ i ∈ Finset.range l.length, A i ×ˢ A i) ⊆
        {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
          dist (Metric.planarSlopeProj θ p.1) (Metric.planarSlopeProj θ p.2) ≤ 2 * (δ : ℝ)} := by
    rintro ⟨x, y⟩ hxy
    simp only [Set.mem_iUnion, Set.mem_prod, exists_prop] at hxy
    obtain ⟨i, hi, hxA, hyA⟩ := hxy
    have hi_len : i < l.length := Finset.mem_range.mp hi
    have hxB : Metric.planarSlopeProj θ x ∈ B i := disjointed_subset B i hxA
    have hyB : Metric.planarSlopeProj θ y ∈ B i := disjointed_subset B i hyA
    dsimp [B] at hxB hyB
    simp only [hi_len, ↓reduceDIte] at hxB hyB
    have h1 := Metric.mem_closedBall.mp hxB
    have h2 := Metric.mem_closedBall.mp hyB
    rw [dist_comm] at h2
    calc dist (Metric.planarSlopeProj θ x) (Metric.planarSlopeProj θ y)
        ≤ dist (Metric.planarSlopeProj θ x) (l[i]) +
            dist (l[i]) (Metric.planarSlopeProj θ y) := dist_triangle _ _ _
      _ ≤ (δ : ℝ) + (δ : ℝ) := add_le_add h1 h2
      _ = 2 * (δ : ℝ) := by ring
  have hprod_disj : Pairwise fun i j ↦ Disjoint (A i ×ˢ A i) (A j ×ˢ A j) :=
    fun i j hij ↦ (hA_disj hij).set_prod_left (A i) (A j)
  have hprod_le :
      ∑ i ∈ Finset.range l.length, μ (A i) * μ (A i) ≤
        (μ.prod μ)
          {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
            dist (Metric.planarSlopeProj θ p.1) (Metric.planarSlopeProj θ p.2) ≤ 2 * (δ : ℝ)} := by
    calc ∑ i ∈ Finset.range l.length, μ (A i) * μ (A i)
        = ∑ i ∈ Finset.range l.length, (μ.prod μ) (A i ×ˢ A i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Measure.prod_prod]
      _ = (μ.prod μ) (⋃ i ∈ Finset.range l.length, A i ×ˢ A i) :=
          (measure_biUnion_finset (fun i _ j _ hij ↦ hprod_disj hij)
            (fun i _ ↦ (hA_meas i).prod (hA_meas i))).symm
      _ ≤ (μ.prod μ)
            {p | dist (Metric.planarSlopeProj θ p.1) (Metric.planarSlopeProj θ p.2) ≤
              2 * (δ : ℝ)} :=
          measure_mono hprod_sub
  exact hcs_enn.trans (mul_le_mul_right hprod_le (N.card : ℝ≥0∞))

end DiscretizedCauchySchwarz

/-! ### 2. Frostman Kernel Bound and Dyadic Energy Estimate -/

section FrostmanKernel

private lemma dist_sq_plane_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma isFrostmanMeasure_closedBall_le_univ
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {s C : ℝ} (hs : 0 ≤ s)
    (hμ : IsFrostmanMeasure μ s (ENNReal.ofReal C) 1) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    μ (Metric.closedBall x r) ≤ ENNReal.ofReal (max C 1) * (ENNReal.ofReal r) ^ s := by
  rcases le_or_gt r 1 with hr1 | hr1
  · have hsub : Metric.closedBall x r ⊆ Metric.closedEBall x (ENNReal.ofReal r) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_edist] at hy
      rw [Metric.mem_closedEBall]
      exact (ENNReal.le_ofReal_iff_toReal_le (edist_ne_top y x) hr).mpr hy
    have hle1 : ENNReal.ofReal r ≤ 1 := ENNReal.ofReal_le_one.mpr hr1
    calc μ (Metric.closedBall x r)
        ≤ μ (Metric.closedEBall x (ENNReal.ofReal r)) := measure_mono hsub
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal r) ^ s := hμ.measure_closedEBall_le x hle1
      _ ≤ ENNReal.ofReal (max C 1) * (ENNReal.ofReal r) ^ s :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left C 1)) _
  · have h1_le_max : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max C 1) :=
      ENNReal.one_le_ofReal.mpr (le_max_right C 1)
    have h1_le_rpow : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal r) ^ s := by
      have h1r : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr1.le
      exact (ENNReal.one_rpow s).symm.trans_le (ENNReal.rpow_le_rpow h1r hs)
    calc μ (Metric.closedBall x r)
        ≤ 1 := prob_le_one
      _ = 1 * 1 := (one_mul 1).symm
      _ ≤ ENNReal.ofReal (max C 1) * (ENNReal.ofReal r) ^ s :=
          mul_le_mul' h1_le_max h1_le_rpow

private lemma strip_measure_le_frostman_kernel
    {S τ C_ν : ℝ} (hS1 : 1 ≤ S) (hτ : 0 ≤ τ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp_ν : ν.support ⊆ Metric.closedBall 0 S)
    (hF_ν : IsFrostmanMeasure ν τ (ENNReal.ofReal C_ν) 1)
    {δ : ℝ≥0} (hδ0 : 0 < δ) {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    ν {θ : ℝ | dist (Metric.planarSlopeProj θ x) (Metric.planarSlopeProj θ y) ≤ 2 * (δ : ℝ)} ≤
      ENNReal.ofReal (max C_ν 1) *
        (ENNReal.ofReal ((4 * (S + 1) * (δ : ℝ)) / dist x y)) ^ τ := by
  have hd_pos : 0 < dist x y := dist_pos.mpr hxy
  have hS0 : 0 < S := zero_lt_one.trans_le hS1
  rcases le_or_gt (dist x y) (8 * (δ : ℝ)) with hd_le | hd_gt
  · have hratio : 1 ≤ (4 * (S + 1) * (δ : ℝ)) / dist x y := by
      rw [one_le_div hd_pos]
      nlinarith [NNReal.coe_pos.mpr hδ0]
    have h1_le_max : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max C_ν 1) :=
      ENNReal.one_le_ofReal.mpr (le_max_right C_ν 1)
    have h1_le_rpow : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal ((4 * (S + 1) * (δ : ℝ)) / dist x y)) ^ τ :=
      (ENNReal.one_rpow τ).symm.trans_le
        (ENNReal.rpow_le_rpow (ENNReal.one_le_ofReal.mpr hratio) hτ)
    calc ν {θ | dist (Metric.planarSlopeProj θ x) (Metric.planarSlopeProj θ y) ≤ 2 * (δ : ℝ)}
        ≤ 1 := prob_le_one
      _ = 1 * 1 := (one_mul 1).symm
      _ ≤ ENNReal.ofReal (max C_ν 1) *
            (ENNReal.ofReal ((4 * (S + 1) * (δ : ℝ)) / dist x y)) ^ τ :=
          mul_le_mul' h1_le_max h1_le_rpow
  · have hν_eq :
        ν {θ | dist (Metric.planarSlopeProj θ x) (Metric.planarSlopeProj θ y) ≤ 2 * (δ : ℝ)} =
          ν ({θ | dist (Metric.planarSlopeProj θ x) (Metric.planarSlopeProj θ y) ≤ 2 * (δ : ℝ)} ∩
            ν.support) := by
      have h := measure_inter_add_sdiff (μ := ν)
        {θ | dist (Metric.planarSlopeProj θ x) (Metric.planarSlopeProj θ y) ≤ 2 * (δ : ℝ)}
        (Measure.isClosed_support (μ := ν)).measurableSet
      have hnull :
          ν ({θ | dist (Metric.planarSlopeProj θ x) (Metric.planarSlopeProj θ y) ≤ 2 * (δ : ℝ)} \
            ν.support) = 0 :=
        measure_mono_null (fun _ hθ ↦ hθ.2) (Measure.measure_compl_support (μ := ν))
      rw [hnull, add_zero] at h
      exact h.symm
    rcases le_or_gt |x 1 - y 1| (dist x y / (2 * (S + 1))) with hx1_le | hx1_gt
    · have hemp :
          ({θ | dist (Metric.planarSlopeProj θ x) (Metric.planarSlopeProj θ y) ≤ 2 * (δ : ℝ)} ∩
            ν.support) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro θ ⟨hθ_dist, hθ_supp⟩
        have hθ_ball : |θ| ≤ S := by
          have := Metric.mem_closedBall.mp (hsupp_ν hθ_supp)
          rwa [Real.dist_eq, sub_zero] at this
        have hsq_x1 : (x 1 - y 1) ^ 2 ≤ (dist x y / 4) ^ 2 := by
          have h4 : dist x y / (2 * (S + 1)) ≤ dist x y / 4 := by
            gcongr; linarith
          have h1 : |x 1 - y 1| ≤ dist x y / 4 := hx1_le.trans h4
          rw [← sq_abs (x 1 - y 1)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hx0_sq : (3 / 4 * dist x y) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
          have hdsq := dist_sq_plane_eq x y
          nlinarith
        have hx0_ge : 3 / 4 * dist x y ≤ |x 0 - y 0| := by
          have := Real.sqrt_le_sqrt hx0_sq
          rw [Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs] at this
          exact this
        have hθx1_le : |θ * (x 1 - y 1)| ≤ dist x y / 2 := by
          rw [abs_mul]
          calc |θ| * |x 1 - y 1|
              ≤ S * (dist x y / (2 * (S + 1))) := mul_le_mul hθ_ball hx1_le (abs_nonneg _) hS0.le
            _ ≤ dist x y / 2 := by
                have hS1_pos : (0 : ℝ) < 2 * (S + 1) := by positivity
                rw [mul_div_assoc', div_le_div_iff₀ hS1_pos two_pos]
                nlinarith [hd_pos]
        have hlower : dist x y / 4 ≤ |(x 0 - y 0) + θ * (x 1 - y 1)| := by
          have htri := abs_sub_abs_le_abs_sub (x 0 - y 0) (-(θ * (x 1 - y 1)))
          simp only [abs_neg, sub_neg_eq_add] at htri
          linarith
        have hproj :
            |(x 0 - y 0) + θ * (x 1 - y 1)| =
              dist (Metric.planarSlopeProj θ x) (Metric.planarSlopeProj θ y) := by
          rw [Real.dist_eq, Metric.planarSlopeProj_apply, Metric.planarSlopeProj_apply]
          congr 1; ring
        rw [hproj] at hlower
        have hθ_dist' :
            dist (Metric.planarSlopeProj θ x) (Metric.planarSlopeProj θ y) ≤ 2 * (δ : ℝ) :=
          hθ_dist
        linarith
      rw [hν_eq, hemp, measure_empty]
      exact bot_le
    · have hx1_ne : x 1 - y 1 ≠ 0 := by
        have hpos : 0 < dist x y / (2 * (S + 1)) := by positivity
        exact abs_pos.mp (hpos.trans hx1_gt)
      let θ₀ : ℝ := -(x 0 - y 0) / (x 1 - y 1)
      let r : ℝ := (2 * (δ : ℝ)) / |x 1 - y 1|
      have hr0 : 0 ≤ r := by positivity
      have hsub_ball :
          {θ : ℝ | dist (Metric.planarSlopeProj θ x) (Metric.planarSlopeProj θ y) ≤ 2 * (δ : ℝ)} ⊆
            Metric.closedBall θ₀ r := by
        intro θ hθ
        rw [Metric.mem_closedBall, Real.dist_eq]
        have hmul : |x 1 - y 1| * |θ - θ₀| =
            dist (Metric.planarSlopeProj θ x) (Metric.planarSlopeProj θ y) := by
          rw [← abs_mul, Real.dist_eq, Metric.planarSlopeProj_apply, Metric.planarSlopeProj_apply]
          congr 1
          dsimp [θ₀]
          field_simp [hx1_ne]
          ring
        rw [le_div_iff₀' (abs_pos.mpr hx1_ne), hmul]
        exact hθ
      have hr_le : r ≤ (4 * (S + 1) * (δ : ℝ)) / dist x y := by
        dsimp [r]
        calc (2 * (δ : ℝ)) / |x 1 - y 1|
            ≤ (2 * (δ : ℝ)) / (dist x y / (2 * (S + 1))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hx1_gt.le
          _ = (4 * (S + 1) * (δ : ℝ)) / dist x y := by field_simp; norm_num
      calc ν {θ | dist (Metric.planarSlopeProj θ x) (Metric.planarSlopeProj θ y) ≤ 2 * (δ : ℝ)}
          ≤ ν (Metric.closedBall θ₀ r) := measure_mono hsub_ball
        _ ≤ ENNReal.ofReal (max C_ν 1) * (ENNReal.ofReal r) ^ τ :=
            isFrostmanMeasure_closedBall_le_univ hτ hF_ν θ₀ hr0
        _ ≤ ENNReal.ofReal (max C_ν 1) *
              (ENNReal.ofReal ((4 * (S + 1) * (δ : ℝ)) / dist x y)) ^ τ := by
            gcongr

private lemma lintegral_frostman_kernel_le
    {s τ v C_μ C_ν M : ℝ} (hs0 : 0 ≤ s) (hv0 : 0 < v) (hvs : v < s) (hvτ : v < τ)
    (hC_μ : 0 < C_μ) (hC_ν : 0 < C_ν) (hM : 0 < M)
    {δ : ℝ≥0} (hδ0 : 0 < δ) (hMδ : M * (δ : ℝ) ≤ 1)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ]
    (hF_μ : IsFrostmanMeasure μ s (ENNReal.ofReal C_μ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∫⁻ y,
        (if dist x y ≤ M * (δ : ℝ) then (1 : ℝ≥0∞)
         else ENNReal.ofReal (max C_ν 1) * (ENNReal.ofReal (M * (δ : ℝ) / dist x y)) ^ τ) ∂μ ≤
      ENNReal.ofReal
          (max C_μ 1 + max C_ν 1 +
            max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v *
              ((4 : ℝ) ^ (s - v) / ((2 : ℝ) ^ (s - v) - 1))) *
        (ENNReal.ofReal (M * (δ : ℝ))) ^ v := by
  have hMδ_pos : 0 < M * (δ : ℝ) := mul_pos hM (NNReal.coe_pos.mpr hδ0)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun y ↦
    if dist x y ≤ M * (δ : ℝ) then 1
    else ENNReal.ofReal (max C_ν 1) * (ENNReal.ofReal (M * (δ : ℝ) / dist x y)) ^ τ
  have hK_ex : ∃ K : ℕ, 1 ≤ (2 : ℝ) ^ K * (M * (δ : ℝ)) := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (1 / (M * (δ : ℝ))) one_lt_two
    refine ⟨K, ?_⟩
    rw [← div_le_iff₀ hMδ_pos]
    exact hK.le
  classical
  let K : ℕ := Nat.find hK_ex
  have hK_spec : 1 ≤ (2 : ℝ) ^ K * (M * (δ : ℝ)) := Nat.find_spec hK_ex
  have hK_min : ∀ j < K, (2 : ℝ) ^ j * (M * (δ : ℝ)) < 1 :=
    fun j hj ↦ not_le.mp (Nat.find_min hK_ex hj)
  let B₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall x (M * (δ : ℝ))
  let T : Set (EuclideanSpace ℝ (Fin 2)) := {y | 1 < dist x y}
  let A : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    {y | (2 : ℝ) ^ (k - 1) * (M * (δ : ℝ)) < dist x y} ∩
      {y | dist x y ≤ (2 : ℝ) ^ k * (M * (δ : ℝ))}
  have huniv :
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        B₀ ∪ T ∪ ⋃ k ∈ Finset.Ico 1 (K + 1), A k := by
    intro y _
    rcases le_or_gt (dist x y) (M * (δ : ℝ)) with hy0 | hy0
    · exact Or.inl (Or.inl (Metric.mem_closedBall.mpr (by rwa [dist_comm])))
    · rcases lt_or_ge 1 (dist x y) with hy1 | hy1
      · exact Or.inl (Or.inr hy1)
      · have hk_ex : ∃ k : ℕ, dist x y ≤ (2 : ℝ) ^ k * (M * (δ : ℝ)) := by
          refine ⟨K, hy1.trans hK_spec⟩
        let k : ℕ := Nat.find hk_ex
        have hk_spec : dist x y ≤ (2 : ℝ) ^ k * (M * (δ : ℝ)) := Nat.find_spec hk_ex
        have hk_pos : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · exfalso
            rw [hk0, pow_zero, one_mul] at hk_spec
            linarith
          · exact hk0
        have hk_le_K : k ≤ K := Nat.find_min' hk_ex (hy1.trans hK_spec)
        have hk_gt : (2 : ℝ) ^ (k - 1) * (M * (δ : ℝ)) < dist x y :=
          not_le.mp (Nat.find_min hk_ex (Nat.sub_lt hk_pos Nat.one_pos))
        refine Or.inr (Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hk_pos, Nat.lt_succ_of_le hk_le_K⟩)
          ⟨hk_gt, hk_spec⟩)
  have hB₀_int :
      ∫⁻ y in B₀, f y ∂μ ≤ ENNReal.ofReal (max C_μ 1) * (ENNReal.ofReal (M * (δ : ℝ))) ^ v := by
    have hle1 : ∀ y ∈ B₀, f y ≤ 1 := fun y hy ↦ by
      have hxy : dist x y ≤ M * (δ : ℝ) := by
        simpa [B₀, Metric.mem_closedBall, dist_comm] using hy
      simp [f, hxy]
    calc ∫⁻ y in B₀, f y ∂μ
        ≤ ∫⁻ _ in B₀, (1 : ℝ≥0∞) ∂μ := setLIntegral_mono' measurableSet_closedBall hle1
      _ = μ B₀ := by simp
      _ ≤ ENNReal.ofReal (max C_μ 1) * (ENNReal.ofReal (M * (δ : ℝ))) ^ s :=
          isFrostmanMeasure_closedBall_le_univ hs0 hF_μ x hMδ_pos.le
      _ ≤ ENNReal.ofReal (max C_μ 1) * (ENNReal.ofReal (M * (δ : ℝ))) ^ v :=
          mul_le_mul_right
            (ENNReal.rpow_le_rpow_of_exponent_ge
              (ENNReal.ofReal_le_one.mpr hMδ) hvs.le) _
  have hT_int :
      ∫⁻ y in T, f y ∂μ ≤ ENNReal.ofReal (max C_ν 1) * (ENNReal.ofReal (M * (δ : ℝ))) ^ v := by
    have hT_meas : MeasurableSet T :=
      (isOpen_lt continuous_const (continuous_const.dist continuous_id)).measurableSet
    have hle : ∀ y ∈ T, f y ≤ ENNReal.ofReal (max C_ν 1) * (ENNReal.ofReal (M * (δ : ℝ))) ^ v := by
      intro y hy
      have hy1 : 1 < dist x y := hy
      have hnot : ¬ dist x y ≤ M * (δ : ℝ) := not_le.mpr (hMδ.trans_lt hy1)
      dsimp [f]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
      have hratio_le : M * (δ : ℝ) / dist x y ≤ M * (δ : ℝ) :=
        div_le_self hMδ_pos.le hy1.le
      have hrpow_le :
          (ENNReal.ofReal (M * (δ : ℝ) / dist x y)) ^ τ ≤ (ENNReal.ofReal (M * (δ : ℝ))) ^ v := by
        calc (ENNReal.ofReal (M * (δ : ℝ) / dist x y)) ^ τ
            ≤ (ENNReal.ofReal (M * (δ : ℝ))) ^ τ :=
              ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hratio_le) (hv0.trans hvτ).le
          _ ≤ (ENNReal.ofReal (M * (δ : ℝ))) ^ v :=
              ENNReal.rpow_le_rpow_of_exponent_ge
                (ENNReal.ofReal_le_one.mpr hMδ) hvτ.le
      exact mul_le_mul_right hrpow_le _
    calc ∫⁻ y in T, f y ∂μ
        ≤ ∫⁻ _ in T, ENNReal.ofReal (max C_ν 1) * (ENNReal.ofReal (M * (δ : ℝ))) ^ v ∂μ :=
          setLIntegral_mono' hT_meas hle
      _ = ENNReal.ofReal (max C_ν 1) * (ENNReal.ofReal (M * (δ : ℝ))) ^ v * μ T := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (max C_ν 1) * (ENNReal.ofReal (M * (δ : ℝ))) ^ v * 1 :=
          mul_le_mul_right prob_le_one _
      _ = ENNReal.ofReal (max C_ν 1) * (ENNReal.ofReal (M * (δ : ℝ))) ^ v := mul_one _
  have hA_int : ∀ k ∈ Finset.Ico 1 (K + 1),
      ∫⁻ y in A k, f y ∂μ ≤
        ENNReal.ofReal (max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v) *
          (ENNReal.ofReal (M * (δ : ℝ))) ^ s * (ENNReal.ofReal ((2 : ℝ) ^ (s - v))) ^ k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hA_meas : MeasurableSet (A k) :=
      (isOpen_lt continuous_const (continuous_const.dist continuous_id)).measurableSet.inter
        (isClosed_le (continuous_const.dist continuous_id) continuous_const).measurableSet
    have hA_sub : A k ⊆ Metric.closedBall x ((2 : ℝ) ^ k * (M * (δ : ℝ))) := fun y hy ↦
      Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hy.2)
    have hle : ∀ y ∈ A k,
        f y ≤ ENNReal.ofReal (max C_ν 1 * (2 : ℝ) ^ v) * (ENNReal.ofReal ((2 : ℝ) ^ (-v))) ^ k := by
      intro y hy
      have hgt : (2 : ℝ) ^ (k - 1) * (M * (δ : ℝ)) < dist x y := hy.1
      have hMδ_lt : M * (δ : ℝ) < dist x y := by
        have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ one_le_two
        nlinarith
      dsimp [f]
      rw [ite_eq_right_iff.mpr (fun h ↦ ((not_le.mpr hMδ_lt) h).elim)]
      have hratio_le : M * (δ : ℝ) / dist x y ≤ ((2 : ℝ) ^ (k - 1))⁻¹ := by
        rw [div_le_iff₀ (hMδ_pos.trans hMδ_lt), inv_mul_eq_div,
          le_div_iff₀' (by positivity)]
        exact hgt.le
      have hpow_le1 : ((2 : ℝ) ^ (k - 1))⁻¹ ≤ (1 : ℝ) :=
        inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      have hrpow :
          (ENNReal.ofReal (M * (δ : ℝ) / dist x y)) ^ τ ≤
            ENNReal.ofReal ((2 : ℝ) ^ v) * (ENNReal.ofReal ((2 : ℝ) ^ (-v))) ^ k := by
        have hbase_le1 : ENNReal.ofReal (((2 : ℝ) ^ (k - 1))⁻¹) ≤ 1 :=
          ENNReal.ofReal_le_one.mpr hpow_le1
        have h1 :
            (ENNReal.ofReal (M * (δ : ℝ) / dist x y)) ^ τ ≤
              (ENNReal.ofReal (((2 : ℝ) ^ (k - 1))⁻¹)) ^ τ :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hratio_le) (hv0.trans hvτ).le
        have h2 :
            (ENNReal.ofReal (((2 : ℝ) ^ (k - 1))⁻¹)) ^ τ ≤
              (ENNReal.ofReal (((2 : ℝ) ^ (k - 1))⁻¹)) ^ v :=
          ENNReal.rpow_le_rpow_of_exponent_ge hbase_le1 hvτ.le
        have h3_real : (((2 : ℝ) ^ (k - 1))⁻¹) ^ v = (2 : ℝ) ^ v * ((2 : ℝ) ^ (-v)) ^ k := by
          have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub hk1, Nat.cast_one]
          rw [← Real.rpow_natCast (2 : ℝ) (k - 1), hk_sub, ← Real.rpow_neg two_pos.le,
            ← Real.rpow_mul two_pos.le, neg_sub, sub_mul, one_mul,
            Real.rpow_sub two_pos, div_eq_mul_inv, mul_comm, ← Real.rpow_neg two_pos.le,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-v)) k, ← Real.rpow_mul two_pos.le, neg_mul,
            mul_comm (k : ℝ) v, mul_comm]
        have h3 :
            (ENNReal.ofReal (((2 : ℝ) ^ (k - 1))⁻¹)) ^ v =
              ENNReal.ofReal ((2 : ℝ) ^ v) * (ENNReal.ofReal ((2 : ℝ) ^ (-v))) ^ k := by
          rw [ENNReal.ofReal_rpow_of_pos (by positivity), h3_real,
            ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
        exact h1.trans (h2.trans_eq h3)
      calc ENNReal.ofReal (max C_ν 1) * (ENNReal.ofReal (M * (δ : ℝ) / dist x y)) ^ τ
          ≤ ENNReal.ofReal (max C_ν 1) *
              (ENNReal.ofReal ((2 : ℝ) ^ v) * (ENNReal.ofReal ((2 : ℝ) ^ (-v))) ^ k) :=
            mul_le_mul_right hrpow _
        _ = ENNReal.ofReal (max C_ν 1 * (2 : ℝ) ^ v) * (ENNReal.ofReal ((2 : ℝ) ^ (-v))) ^ k := by
            rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
    have hμA :
        μ (A k) ≤
          ENNReal.ofReal (max C_μ 1) * (ENNReal.ofReal (M * (δ : ℝ))) ^ s *
            (ENNReal.ofReal ((2 : ℝ) ^ s)) ^ k := by
      have h1 := (measure_mono hA_sub).trans
        (isFrostmanMeasure_closedBall_le_univ hs0 hF_μ x (by positivity))
      have h2_real : ((2 : ℝ) ^ k) ^ s = ((2 : ℝ) ^ s) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_natCast ((2 : ℝ) ^ s) k, ← Real.rpow_mul two_pos.le, mul_comm (k : ℝ) s]
      have h2 :
          (ENNReal.ofReal ((2 : ℝ) ^ k * (M * (δ : ℝ)))) ^ s =
            (ENNReal.ofReal (M * (δ : ℝ))) ^ s * (ENNReal.ofReal ((2 : ℝ) ^ s)) ^ k := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hs0,
          ENNReal.ofReal_rpow_of_pos (pow_pos two_pos k), h2_real,
          ENNReal.ofReal_pow (by positivity), mul_comm]
      rw [h2] at h1
      simpa [mul_assoc] using h1
    have hprod_eq :
        (ENNReal.ofReal (max C_ν 1 * (2 : ℝ) ^ v) * (ENNReal.ofReal ((2 : ℝ) ^ (-v))) ^ k) *
            (ENNReal.ofReal (max C_μ 1) * (ENNReal.ofReal (M * (δ : ℝ))) ^ s *
              (ENNReal.ofReal ((2 : ℝ) ^ s)) ^ k) =
          ENNReal.ofReal (max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v) *
            (ENNReal.ofReal (M * (δ : ℝ))) ^ s * (ENNReal.ofReal ((2 : ℝ) ^ (s - v))) ^ k := by
      have hpows :
          (ENNReal.ofReal ((2 : ℝ) ^ (-v))) ^ k * (ENNReal.ofReal ((2 : ℝ) ^ s)) ^ k =
            (ENNReal.ofReal ((2 : ℝ) ^ (s - v))) ^ k := by
        rw [← mul_pow, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add two_pos, neg_add_eq_sub]
      have hc :
          ENNReal.ofReal (max C_ν 1 * (2 : ℝ) ^ v) * ENNReal.ofReal (max C_μ 1) =
            ENNReal.ofReal (max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      calc (ENNReal.ofReal (max C_ν 1 * (2 : ℝ) ^ v) * (ENNReal.ofReal ((2 : ℝ) ^ (-v))) ^ k) *
              (ENNReal.ofReal (max C_μ 1) * (ENNReal.ofReal (M * (δ : ℝ))) ^ s *
                (ENNReal.ofReal ((2 : ℝ) ^ s)) ^ k)
          = (ENNReal.ofReal (max C_ν 1 * (2 : ℝ) ^ v) * ENNReal.ofReal (max C_μ 1)) *
              (ENNReal.ofReal (M * (δ : ℝ))) ^ s *
              ((ENNReal.ofReal ((2 : ℝ) ^ (-v))) ^ k * (ENNReal.ofReal ((2 : ℝ) ^ s)) ^ k) := by
            ring
        _ = ENNReal.ofReal (max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v) *
              (ENNReal.ofReal (M * (δ : ℝ))) ^ s * (ENNReal.ofReal ((2 : ℝ) ^ (s - v))) ^ k := by
            rw [hc, hpows]
    calc ∫⁻ y in A k, f y ∂μ
        ≤ ∫⁻ _ in A k,
            ENNReal.ofReal (max C_ν 1 * (2 : ℝ) ^ v) * (ENNReal.ofReal ((2 : ℝ) ^ (-v))) ^ k ∂μ :=
          setLIntegral_mono' hA_meas hle
      _ = (ENNReal.ofReal (max C_ν 1 * (2 : ℝ) ^ v) * (ENNReal.ofReal ((2 : ℝ) ^ (-v))) ^ k) *
            μ (A k) := by
          rw [setLIntegral_const]
      _ ≤ (ENNReal.ofReal (max C_ν 1 * (2 : ℝ) ^ v) * (ENNReal.ofReal ((2 : ℝ) ^ (-v))) ^ k) *
            (ENNReal.ofReal (max C_μ 1) * (ENNReal.ofReal (M * (δ : ℝ))) ^ s *
              (ENNReal.ofReal ((2 : ℝ) ^ s)) ^ k) := mul_le_mul_right hμA _
      _ = ENNReal.ofReal (max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v) *
            (ENNReal.ofReal (M * (δ : ℝ))) ^ s * (ENNReal.ofReal ((2 : ℝ) ^ (s - v))) ^ k :=
          hprod_eq
  have hsum_shells :
      (∑ k ∈ Finset.Ico 1 (K + 1),
          ENNReal.ofReal (max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v) *
            (ENNReal.ofReal (M * (δ : ℝ))) ^ s * (ENNReal.ofReal ((2 : ℝ) ^ (s - v))) ^ k) ≤
        ENNReal.ofReal
            (max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v *
              ((4 : ℝ) ^ (s - v) / ((2 : ℝ) ^ (s - v) - 1))) *
          (ENNReal.ofReal (M * (δ : ℝ))) ^ v := by
    rcases Nat.eq_zero_or_pos K with hK0 | hKpos
    · rw [hK0]
      simp
    · have hsv : 0 < s - v := sub_pos.mpr hvs
      let q : ℝ := (2 : ℝ) ^ (s - v)
      have hq1 : 1 < q := Real.one_lt_rpow one_lt_two hsv
      have hq_pos : 0 < q := zero_lt_one.trans hq1
      have hgeom_real :
          (∑ k ∈ Finset.Ico 1 (K + 1), q ^ k) ≤
            (4 : ℝ) ^ (s - v) / (q - 1) * (M * (δ : ℝ)) ^ (-(s - v)) := by
        have hIco_le :
            (∑ k ∈ Finset.Ico 1 (K + 1), q ^ k) ≤ ∑ k ∈ Finset.range (K + 1), q ^ k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
            (fun k _ _ ↦ pow_nonneg hq_pos.le k)
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
        have hgeom : ∑ k ∈ Finset.range (K + 1), q ^ k = (q ^ (K + 1) - 1) / (q - 1) :=
          geom_sum_eq hq1.ne' (K + 1)
        have hK_lt : (2 : ℝ) ^ K < 2 / (M * (δ : ℝ)) := by
          have hprev := hK_min (K - 1) (Nat.sub_lt hKpos Nat.one_pos)
          have hpowK : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hKpos, pow_succ']
          rw [lt_div_iff₀ hMδ_pos, hpowK, mul_assoc]
          exact (mul_lt_mul_of_pos_left hprev two_pos).trans_eq (mul_one 2)
        have hqK_le : q ^ (K + 1) ≤ (4 : ℝ) ^ (s - v) * (M * (δ : ℝ)) ^ (-(s - v)) := by
          have hpow_eq : q ^ (K + 1) = q * ((2 : ℝ) ^ K) ^ (s - v) := by
            dsimp [q]
            rw [pow_succ', ← Real.rpow_natCast ((2 : ℝ) ^ (s - v)) K, ← Real.rpow_mul two_pos.le,
              ← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul two_pos.le, mul_comm (K : ℝ)]
          have hrpow_K : ((2 : ℝ) ^ K) ^ (s - v) ≤ (2 / (M * (δ : ℝ))) ^ (s - v) :=
            Real.rpow_le_rpow (by positivity) hK_lt.le hsv.le
          have hdiv_pow : (2 / (M * (δ : ℝ))) ^ (s - v) =
              (2 : ℝ) ^ (s - v) * (M * (δ : ℝ)) ^ (-(s - v)) := by
            rw [div_eq_mul_inv, Real.mul_rpow two_pos.le (by positivity),
              ← Real.rpow_neg_one, ← Real.rpow_mul hMδ_pos.le, neg_one_mul]
          have h4_eq : q * (2 : ℝ) ^ (s - v) = (4 : ℝ) ^ (s - v) := by
            dsimp [q]
            rw [← Real.mul_rpow two_pos.le two_pos.le]
            norm_num
          calc q ^ (K + 1) = q * ((2 : ℝ) ^ K) ^ (s - v) := hpow_eq
            _ ≤ q * ((2 / (M * (δ : ℝ))) ^ (s - v)) := mul_le_mul_of_nonneg_left hrpow_K hq_pos.le
            _ = (q * (2 : ℝ) ^ (s - v)) * (M * (δ : ℝ)) ^ (-(s - v)) := by
                rw [hdiv_pow]; ring
            _ = (4 : ℝ) ^ (s - v) * (M * (δ : ℝ)) ^ (-(s - v)) := by rw [h4_eq]
        calc (∑ k ∈ Finset.Ico 1 (K + 1), q ^ k)
            ≤ (q ^ (K + 1) - 1) / (q - 1) := hIco_le.trans_eq hgeom
          _ ≤ q ^ (K + 1) / (q - 1) := by gcongr; linarith
          _ ≤ ((4 : ℝ) ^ (s - v) * (M * (δ : ℝ)) ^ (-(s - v))) / (q - 1) :=
              div_le_div_of_nonneg_right hqK_le (sub_pos.mpr hq1).le
          _ = (4 : ℝ) ^ (s - v) / (q - 1) * (M * (δ : ℝ)) ^ (-(s - v)) := by ring
      have hsum_enn :
          (∑ k ∈ Finset.Ico 1 (K + 1), (ENNReal.ofReal q) ^ k) ≤
            ENNReal.ofReal ((4 : ℝ) ^ (s - v) / (q - 1)) *
              ENNReal.ofReal ((M * (δ : ℝ)) ^ (-(s - v))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        have h_eq : ∑ k ∈ Finset.Ico 1 (K + 1), (ENNReal.ofReal q) ^ k =
            ENNReal.ofReal (∑ k ∈ Finset.Ico 1 (K + 1), q ^ k) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ pow_nonneg hq_pos.le k)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [ENNReal.ofReal_pow hq_pos.le]
        rw [h_eq]
        exact ENNReal.ofReal_le_ofReal hgeom_real
      have hfactor :
          (∑ k ∈ Finset.Ico 1 (K + 1),
              ENNReal.ofReal (max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v) *
                (ENNReal.ofReal (M * (δ : ℝ))) ^ s * (ENNReal.ofReal q) ^ k) =
            (ENNReal.ofReal (max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v) *
              (ENNReal.ofReal (M * (δ : ℝ))) ^ s) *
              ∑ k ∈ Finset.Ico 1 (K + 1), (ENNReal.ofReal q) ^ k := by
        rw [Finset.mul_sum]
      rw [hfactor]
      have hrpow_sv :
          (ENNReal.ofReal (M * (δ : ℝ))) ^ s * ENNReal.ofReal ((M * (δ : ℝ)) ^ (-(s - v))) =
            (ENNReal.ofReal (M * (δ : ℝ))) ^ v := by
        rw [ENNReal.ofReal_rpow_of_pos hMδ_pos, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add hMδ_pos, ENNReal.ofReal_rpow_of_pos hMδ_pos]
        congr 2; ring
      calc (ENNReal.ofReal (max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v) *
              (ENNReal.ofReal (M * (δ : ℝ))) ^ s) *
              ∑ k ∈ Finset.Ico 1 (K + 1), (ENNReal.ofReal q) ^ k
          ≤ (ENNReal.ofReal (max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v) *
              (ENNReal.ofReal (M * (δ : ℝ))) ^ s) *
              (ENNReal.ofReal ((4 : ℝ) ^ (s - v) / (q - 1)) *
                ENNReal.ofReal ((M * (δ : ℝ)) ^ (-(s - v)))) :=
            mul_le_mul_right hsum_enn _
        _ = (ENNReal.ofReal (max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v) *
              ENNReal.ofReal ((4 : ℝ) ^ (s - v) / (q - 1))) *
              ((ENNReal.ofReal (M * (δ : ℝ))) ^ s *
                ENNReal.ofReal ((M * (δ : ℝ)) ^ (-(s - v)))) := by ring
        _ = ENNReal.ofReal
              (max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v *
                ((4 : ℝ) ^ (s - v) / (q - 1))) *
              (ENNReal.ofReal (M * (δ : ℝ))) ^ v := by
            rw [← ENNReal.ofReal_mul (by positivity), hrpow_sv]
  have hbiUnion_le :
      ∫⁻ y in ⋃ k ∈ Finset.Ico 1 (K + 1), A k, f y ∂μ ≤
        ∑ k ∈ Finset.Ico 1 (K + 1), ∫⁻ y in A k, f y ∂μ := by
    induction Finset.Ico 1 (K + 1) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)
  have hunion_int :
      ∫⁻ y, f y ∂μ ≤
        ∫⁻ y in B₀, f y ∂μ + ∫⁻ y in T, f y ∂μ +
          ∑ k ∈ Finset.Ico 1 (K + 1), ∫⁻ y in A k, f y ∂μ := by
    calc ∫⁻ y, f y ∂μ
        = ∫⁻ y in Set.univ, f y ∂μ := by simp
      _ ≤ ∫⁻ y in B₀ ∪ T ∪ ⋃ k ∈ Finset.Ico 1 (K + 1), A k, f y ∂μ :=
          lintegral_mono_set huniv
      _ ≤ ∫⁻ y in B₀ ∪ T, f y ∂μ + ∫⁻ y in ⋃ k ∈ Finset.Ico 1 (K + 1), A k, f y ∂μ :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ y in B₀, f y ∂μ + ∫⁻ y in T, f y ∂μ) +
            ∑ k ∈ Finset.Ico 1 (K + 1), ∫⁻ y in A k, f y ∂μ :=
          add_le_add (lintegral_union_le _ _ _) hbiUnion_le
  have hsum_A :
      ∑ k ∈ Finset.Ico 1 (K + 1), ∫⁻ y in A k, f y ∂μ ≤
        ENNReal.ofReal
            (max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v *
              ((4 : ℝ) ^ (s - v) / ((2 : ℝ) ^ (s - v) - 1))) *
          (ENNReal.ofReal (M * (δ : ℝ))) ^ v :=
    (Finset.sum_le_sum hA_int).trans hsum_shells
  have htot :
      ∫⁻ y in B₀, f y ∂μ + ∫⁻ y in T, f y ∂μ +
          ∑ k ∈ Finset.Ico 1 (K + 1), ∫⁻ y in A k, f y ∂μ ≤
        ENNReal.ofReal
            (max C_μ 1 + max C_ν 1 +
              max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v *
                ((4 : ℝ) ^ (s - v) / ((2 : ℝ) ^ (s - v) - 1))) *
          (ENNReal.ofReal (M * (δ : ℝ))) ^ v := by
    have hc1 : 0 ≤ max C_μ 1 := by positivity
    have hc2 : 0 ≤ max C_ν 1 := by positivity
    have hc3 :
        0 ≤ max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v *
          ((4 : ℝ) ^ (s - v) / ((2 : ℝ) ^ (s - v) - 1)) := by
      have hsv : 0 < s - v := sub_pos.mpr hvs
      have hq1 : 1 < (2 : ℝ) ^ (s - v) := Real.one_lt_rpow one_lt_two hsv
      positivity
    calc ∫⁻ y in B₀, f y ∂μ + ∫⁻ y in T, f y ∂μ +
            ∑ k ∈ Finset.Ico 1 (K + 1), ∫⁻ y in A k, f y ∂μ
        ≤ ENNReal.ofReal (max C_μ 1) * (ENNReal.ofReal (M * (δ : ℝ))) ^ v +
            ENNReal.ofReal (max C_ν 1) * (ENNReal.ofReal (M * (δ : ℝ))) ^ v +
            ENNReal.ofReal
              (max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v *
                ((4 : ℝ) ^ (s - v) / ((2 : ℝ) ^ (s - v) - 1))) *
              (ENNReal.ofReal (M * (δ : ℝ))) ^ v := add_le_add (add_le_add hB₀_int hT_int) hsum_A
      _ = ENNReal.ofReal
              (max C_μ 1 + max C_ν 1 +
                max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v *
                  ((4 : ℝ) ^ (s - v) / ((2 : ℝ) ^ (s - v) - 1))) *
            (ENNReal.ofReal (M * (δ : ℝ))) ^ v := by
          rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add hc1 hc2,
            ← ENNReal.ofReal_add (add_nonneg hc1 hc2) hc3]
  exact hunion_int.trans htot

end FrostmanKernel

/-! ### 3. Discretized Kaufman Projection Theorem -/

section DiscretizedKaufman

/-- **Discretized Kaufman Projection Theorem**: for every $R \in \mathbb{R}$, $s, \tau > 0$,
$C_\mu, C_\nu > 0$, and $0 < u < \min(s, \tau)$, there exists $\delta_0 > 0$ such that for all
$\delta \in (0, \delta_0]$, every $(s, C_\mu, 1)$-Frostman probability measure $\mu$ on
`EuclideanSpace ℝ (Fin 2)` supported in $\overline{B}(0, R)$, and every $(\tau, C_\nu, 1)$-Frostman
probability measure $\nu$ on $\mathbb{R}$ supported in $\overline{B}(0, R)$, some
$\theta \in \mathrm{supp}(\nu)$ satisfies both external and internal $\delta$-covering bounds
$\ge \delta^{-u}$. -/
theorem discretized_kaufman_projection
    {R s τ C_μ C_ν u : ℝ} (hs0 : 0 < s) (hτ0 : 0 < τ)
    (hC_μ : 0 < C_μ) (hC_ν : 0 < C_ν) (hu0 : 0 < u) (hu : u < min s τ) :
    ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧
      ∀ ⦃δ : ℝ≥0⦄, 0 < δ → δ ≤ δ₀ →
        ∀ (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
          (ν : Measure ℝ) [IsProbabilityMeasure ν],
          μ.support ⊆ Metric.closedBall 0 R →
          ν.support ⊆ Metric.closedBall 0 R →
          IsFrostmanMeasure μ s (ENNReal.ofReal C_μ) 1 →
          IsFrostmanMeasure ν τ (ENNReal.ofReal C_ν) 1 →
          ∃ θ ∈ ν.support,
            ((δ : ℝ≥0∞) ^ (-u)) ≤
              (Metric.externalCoveringNumber δ
                (Metric.planarSlopeProj θ '' μ.support) : ℝ≥0∞) ∧
            ((δ : ℝ≥0∞) ^ (-u)) ≤
              (Metric.coveringNumber δ
                (Metric.planarSlopeProj θ '' μ.support) : ℝ≥0∞) := by
  let S : ℝ := max 1 R
  have hS1 : 1 ≤ S := le_max_left 1 R
  have hRS : R ≤ S := le_max_right 1 R
  let M : ℝ := 4 * (S + 1)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let v : ℝ := (u + min s τ) / 2
  have huv : u < v := by dsimp [v]; linarith
  have hv0 : 0 < v := hu0.trans huv
  have hvs : v < s := by dsimp [v]; linarith [min_le_left s τ]
  have hvτ : v < τ := by dsimp [v]; linarith [min_le_right s τ]
  let C_tot : ℝ :=
    max C_μ 1 + max C_ν 1 +
      max C_ν 1 * max C_μ 1 * (2 : ℝ) ^ v *
        ((4 : ℝ) ^ (s - v) / ((2 : ℝ) ^ (s - v) - 1))
  have hC_tot_pos : 0 < C_tot := by
    have hsv : 0 < s - v := sub_pos.mpr hvs
    have hq1 : 1 < (2 : ℝ) ^ (s - v) := Real.one_lt_rpow one_lt_two hsv
    dsimp [C_tot]
    positivity
  let A_const : ℝ := C_tot * M ^ v
  have hA_pos : 0 < A_const := mul_pos hC_tot_pos (Real.rpow_pos_of_pos hM_pos v)
  let δ₀_real : ℝ := min (1 / M) ((2 * A_const) ^ (-(1 / (v - u))))
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hδ₀_pos_real : 0 < δ₀_real :=
    lt_min (one_div_pos.mpr hM_pos) (Real.rpow_pos_of_pos (by positivity) _)
  let δ₀ : ℝ≥0 := ⟨δ₀_real, hδ₀_pos_real.le⟩
  have hδ₀ : 0 < δ₀ := by exact_mod_cast hδ₀_pos_real
  refine ⟨δ₀, hδ₀, fun δ hδ0 hδ μ _ ν _ _ hsupp_ν hF_μ hF_ν ↦ ?_⟩
  have hδR : (0 : ℝ) < (δ : ℝ) := hδ0
  have hMδ : M * (δ : ℝ) ≤ 1 := by
    have hle : (δ : ℝ) ≤ 1 / M := (NNReal.coe_le_coe.mpr hδ).trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_left hle hM_pos.le).trans_eq (mul_one_div_cancel hM_pos.ne')
  have hδ_pow_strict : A_const * (δ : ℝ) ^ v < (δ : ℝ) ^ u := by
    have hle : (δ : ℝ) ≤ (2 * A_const) ^ (-(1 / (v - u))) :=
      (NNReal.coe_le_coe.mpr hδ).trans (min_le_right _ _)
    have hpow : (δ : ℝ) ^ (v - u) ≤ (2 * A_const)⁻¹ := by
      calc (δ : ℝ) ^ (v - u)
          ≤ ((2 * A_const) ^ (-(1 / (v - u)))) ^ (v - u) :=
            Real.rpow_le_rpow hδR.le hle hvu.le
        _ = (2 * A_const) ^ (-(1 / (v - u)) * (v - u)) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = (2 * A_const) ^ (-1 : ℝ) := by rw [neg_mul, one_div_mul_cancel hvu.ne']
        _ = (2 * A_const)⁻¹ := Real.rpow_neg_one _
    have hmul : A_const * (δ : ℝ) ^ (v - u) ≤ 1 / 2 := by
      calc A_const * (δ : ℝ) ^ (v - u)
          ≤ A_const * (2 * A_const)⁻¹ := mul_le_mul_of_nonneg_left hpow hA_pos.le
        _ = 1 / 2 := by field_simp
    have hsplit : (δ : ℝ) ^ v = (δ : ℝ) ^ u * (δ : ℝ) ^ (v - u) := by
      rw [← Real.rpow_add hδR]; congr 1; ring
    rw [hsplit]
    calc A_const * ((δ : ℝ) ^ u * (δ : ℝ) ^ (v - u))
        = (A_const * (δ : ℝ) ^ (v - u)) * (δ : ℝ) ^ u := by ring
      _ ≤ (1 / 2) * (δ : ℝ) ^ u :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hδR.le u)
      _ < 1 * (δ : ℝ) ^ u :=
          mul_lt_mul_of_pos_right (by norm_num) (Real.rpow_pos_of_pos hδR u)
      _ = (δ : ℝ) ^ u := one_mul _
  by_contra hnone
  push Not at hnone
  have hcov_lt : ∀ θ ∈ ν.support,
      (Metric.externalCoveringNumber δ (Metric.planarSlopeProj θ '' μ.support) : ℝ≥0∞) <
        ((δ : ℝ≥0∞) ^ (-u)) := by
    intro θ hθ
    rcases lt_or_ge
        (Metric.externalCoveringNumber δ (Metric.planarSlopeProj θ '' μ.support) : ℝ≥0∞)
        ((δ : ℝ≥0∞) ^ (-u)) with hlt | hge
    · exact hlt
    · exfalso
      have hint :
          (Metric.externalCoveringNumber δ (Metric.planarSlopeProj θ '' μ.support) : ℝ≥0∞) ≤
            (Metric.coveringNumber δ (Metric.planarSlopeProj θ '' μ.support) : ℝ≥0∞) := by
        exact_mod_cast
          Metric.externalCoveringNumber_le_coveringNumber δ (Metric.planarSlopeProj θ '' μ.support)
      exact (hnone θ hθ hge).not_ge (hge.trans hint)
  let strip : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ → ℝ≥0∞ :=
    fun p θ ↦
      if dist (Metric.planarSlopeProj θ p.1) (Metric.planarSlopeProj θ p.2) ≤ 2 * (δ : ℝ)
      then 1 else 0
  have hstrip_meas : Measurable (Function.uncurry strip) := by
    let S_set : Set ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × ℝ) :=
      {q | dist (Metric.planarSlopeProj q.2 q.1.1) (Metric.planarSlopeProj q.2 q.1.2) ≤ 2 * (δ : ℝ)}
    have hcont :
        Continuous (fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × ℝ ↦
          dist (Metric.planarSlopeProj q.2 q.1.1) (Metric.planarSlopeProj q.2 q.1.2)) := by
      have h1 : Continuous (fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × ℝ ↦
          Metric.planarSlopeProj q.2 q.1.1) := by
        simp only [Metric.planarSlopeProj_apply]; fun_prop
      have h2 : Continuous (fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × ℝ ↦
          Metric.planarSlopeProj q.2 q.1.2) := by
        simp only [Metric.planarSlopeProj_apply]; fun_prop
      exact h1.dist h2
    have hS_meas : MeasurableSet S_set := (isClosed_le hcont continuous_const).measurableSet
    have h_eq : Function.uncurry strip =
        fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × ℝ ↦
          if q ∈ S_set then (1 : ℝ≥0∞) else 0 := by
      ext ⟨p, θ⟩; rfl
    rw [h_eq]
    exact Measurable.ite hS_meas measurable_const measurable_const
  have hlower_θ : ∀ θ ∈ ν.support,
      ((δ : ℝ≥0∞) ^ u) ≤ ∫⁻ p, strip p θ ∂(μ.prod μ) := by
    intro θ hθ
    have htop : Metric.externalCoveringNumber δ (Metric.planarSlopeProj θ '' μ.support) ≠ ⊤ := by
      intro htop
      have hlt := hcov_lt θ hθ
      rw [htop, ENat.toENNReal_top] at hlt
      exact not_top_lt hlt
    have hinv := inv_externalCoveringNumber_le_prod_strip μ θ htop
    have hN_le :
        (Metric.externalCoveringNumber δ (Metric.planarSlopeProj θ '' μ.support) : ℝ≥0∞) ≤
          ((δ : ℝ≥0∞) ^ (-u)) := (hcov_lt θ hθ).le
    have h_mul :
        (1 : ℝ≥0∞) ≤
          ((δ : ℝ≥0∞) ^ (-u)) *
            (μ.prod μ)
              {p | dist (Metric.planarSlopeProj θ p.1) (Metric.planarSlopeProj θ p.2) ≤
                2 * (δ : ℝ)} :=
      hinv.trans (mul_le_mul_left hN_le _)
    have hδu_le :
        ((δ : ℝ≥0∞) ^ u) ≤
          (μ.prod μ)
            {p | dist (Metric.planarSlopeProj θ p.1) (Metric.planarSlopeProj θ p.2) ≤
              2 * (δ : ℝ)} := by
      have hinv_u : ((δ : ℝ≥0∞) ^ (-u))⁻¹ = (δ : ℝ≥0∞) ^ u := by
        rw [ENNReal.rpow_neg, inv_inv]
      have hne0 : (δ : ℝ≥0∞) ^ (-u) ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.coe_pos.mpr hδ0) ENNReal.coe_ne_top).ne'
      have hne_top : (δ : ℝ≥0∞) ^ (-u) ≠ ⊤ := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hδR]
        exact ENNReal.ofReal_ne_top
      rw [← hinv_u, ENNReal.inv_le_iff_le_mul (fun _ ↦ hne0) (fun h ↦ absurd h hne_top)]
      simpa [mul_comm] using h_mul
    have hint_eq :
        ∫⁻ p, strip p θ ∂(μ.prod μ) =
          (μ.prod μ)
            {p | dist (Metric.planarSlopeProj θ p.1) (Metric.planarSlopeProj θ p.2) ≤
              2 * (δ : ℝ)} := by
      have hmeas_set :
          MeasurableSet
            {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
              dist (Metric.planarSlopeProj θ p.1) (Metric.planarSlopeProj θ p.2) ≤
                2 * (δ : ℝ)} := by
        have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            dist (Metric.planarSlopeProj θ p.1) (Metric.planarSlopeProj θ p.2)) :=
          ((Metric.continuous_planarSlopeProj θ).comp continuous_fst).dist
            ((Metric.continuous_planarSlopeProj θ).comp continuous_snd)
        exact (isClosed_le hcont continuous_const).measurableSet
      have h_ind : (fun p ↦ strip p θ) =
          {p | dist (Metric.planarSlopeProj θ p.1) (Metric.planarSlopeProj θ p.2) ≤
            2 * (δ : ℝ)}.indicator 1 := by
        ext p
        simp [strip, Set.indicator_apply]
        rfl
      rw [h_ind, lintegral_indicator_one hmeas_set]
    exact hδu_le.trans_eq hint_eq.symm
  have hlower_int :
      ((δ : ℝ≥0∞) ^ u) ≤ ∫⁻ θ, ∫⁻ p, strip p θ ∂(μ.prod μ) ∂ν := by
    have hν_supp : ν ν.support = 1 := by
      have h := measure_add_measure_compl (μ := ν)
        (Measure.isClosed_support (μ := ν)).measurableSet
      rw [Measure.measure_compl_support, add_zero, measure_univ] at h
      exact h
    calc ((δ : ℝ≥0∞) ^ u)
        = ∫⁻ _ in ν.support, ((δ : ℝ≥0∞) ^ u) ∂ν := by
          rw [setLIntegral_const, hν_supp, mul_one]
      _ ≤ ∫⁻ θ in ν.support, ∫⁻ p, strip p θ ∂(μ.prod μ) ∂ν :=
          setLIntegral_mono' (Measure.isClosed_support (μ := ν)).measurableSet hlower_θ
      _ ≤ ∫⁻ θ, ∫⁻ p, strip p θ ∂(μ.prod μ) ∂ν := setLIntegral_le_lintegral _ _
  have hswap :
      ∫⁻ θ, ∫⁻ p, strip p θ ∂(μ.prod μ) ∂ν =
        ∫⁻ p, ∫⁻ θ, strip p θ ∂ν ∂(μ.prod μ) :=
    (lintegral_lintegral_swap hstrip_meas.aemeasurable).symm
  have hsupp_νS : ν.support ⊆ Metric.closedBall 0 S :=
    hsupp_ν.trans (Metric.closedBall_subset_closedBall hRS)
  have hupper_p :
      ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ∫⁻ θ, strip p θ ∂ν ≤
          if dist p.1 p.2 ≤ M * (δ : ℝ) then (1 : ℝ≥0∞)
          else ENNReal.ofReal (max C_ν 1) * (ENNReal.ofReal (M * (δ : ℝ) / dist p.1 p.2)) ^ τ := by
    intro p
    have hmeas_θ :
        MeasurableSet
          {θ : ℝ | dist (Metric.planarSlopeProj θ p.1) (Metric.planarSlopeProj θ p.2) ≤
            2 * (δ : ℝ)} := by
      have hcont : Continuous (fun θ : ℝ ↦
          dist (Metric.planarSlopeProj θ p.1) (Metric.planarSlopeProj θ p.2)) := by
        have h1 : Continuous (fun θ : ℝ ↦ Metric.planarSlopeProj θ p.1) := by
          simp only [Metric.planarSlopeProj_apply]; fun_prop
        have h2 : Continuous (fun θ : ℝ ↦ Metric.planarSlopeProj θ p.2) := by
          simp only [Metric.planarSlopeProj_apply]; fun_prop
        exact h1.dist h2
      exact (isClosed_le hcont continuous_const).measurableSet
    have hint_eq :
        ∫⁻ θ, strip p θ ∂ν =
          ν {θ | dist (Metric.planarSlopeProj θ p.1) (Metric.planarSlopeProj θ p.2) ≤
            2 * (δ : ℝ)} := by
      have h_ind : (fun θ ↦ strip p θ) =
          {θ | dist (Metric.planarSlopeProj θ p.1) (Metric.planarSlopeProj θ p.2) ≤
            2 * (δ : ℝ)}.indicator 1 := by
        ext θ
        simp [strip, Set.indicator_apply]
        rfl
      rw [h_ind, lintegral_indicator_one hmeas_θ]
    rw [hint_eq]
    split_ifs with hle
    · exact prob_le_one
    · have hne : p.1 ≠ p.2 := by
        intro heq
        apply hle
        rw [heq, dist_self]
        exact mul_nonneg hM_pos.le (NNReal.coe_nonneg δ)
      exact strip_measure_le_frostman_kernel hS1 hτ0.le hsupp_νS hF_ν hδ0 hne
  have hupper_int :
      ∫⁻ p, ∫⁻ θ, strip p θ ∂ν ∂(μ.prod μ) ≤
        ENNReal.ofReal C_tot * (ENNReal.ofReal (M * (δ : ℝ))) ^ v := by
    calc ∫⁻ p, ∫⁻ θ, strip p θ ∂ν ∂(μ.prod μ)
        ≤ ∫⁻ p,
            (if dist p.1 p.2 ≤ M * (δ : ℝ) then (1 : ℝ≥0∞)
             else ENNReal.ofReal (max C_ν 1) *
               (ENNReal.ofReal (M * (δ : ℝ) / dist p.1 p.2)) ^ τ) ∂(μ.prod μ) :=
          lintegral_mono hupper_p
      _ = ∫⁻ x, ∫⁻ y,
            (if dist x y ≤ M * (δ : ℝ) then (1 : ℝ≥0∞)
             else ENNReal.ofReal (max C_ν 1) *
               (ENNReal.ofReal (M * (δ : ℝ) / dist x y)) ^ τ) ∂μ ∂μ := by
          refine lintegral_prod _ ?_
          have hdist_meas :
              Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                dist p.1 p.2) :=
            continuous_fst.dist continuous_snd |>.measurable
          refine (Measurable.ite (measurableSet_le hdist_meas measurable_const) measurable_const
            ?_).aemeasurable
          exact measurable_const.mul
            ((ENNReal.continuous_ofReal.measurable.comp
              (measurable_const.div hdist_meas)).pow_const τ)
      _ ≤ ∫⁻ _, ENNReal.ofReal C_tot * (ENNReal.ofReal (M * (δ : ℝ))) ^ v ∂μ :=
          lintegral_mono fun x ↦
            lintegral_frostman_kernel_le hs0.le hv0 hvs hvτ hC_μ hC_ν hM_pos hδ0 hMδ hF_μ x
      _ = ENNReal.ofReal C_tot * (ENNReal.ofReal (M * (δ : ℝ))) ^ v := by
          simp [measure_univ]
  have hcontra_enn :
      ((δ : ℝ≥0∞) ^ u) ≤ ENNReal.ofReal C_tot * (ENNReal.ofReal (M * (δ : ℝ))) ^ v :=
    hlower_int.trans (hswap ▸ hupper_int)
  have hcontra_real : A_const * (δ : ℝ) ^ v ≥ (δ : ℝ) ^ u := by
    have hrhs_eq :
        ENNReal.ofReal C_tot * (ENNReal.ofReal (M * (δ : ℝ))) ^ v =
          ENNReal.ofReal (A_const * (δ : ℝ) ^ v) := by
      dsimp [A_const]
      rw [ENNReal.ofReal_rpow_of_pos (mul_pos hM_pos hδR),
        Real.mul_rpow hM_pos.le hδR.le,
        ← ENNReal.ofReal_mul hC_tot_pos.le, mul_assoc]
    have hlhs_eq : (δ : ℝ≥0∞) ^ u = ENNReal.ofReal ((δ : ℝ) ^ u) := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hδR]
    rw [hrhs_eq, hlhs_eq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcontra_enn
    exact hcontra_enn
  linarith

/-- **Positive-diameter discretized Kaufman projection theorem**: for every $R \in \mathbb{R}$,
$s, \tau > 0$, $C_\mu, C_\nu > 0$, and $0 < u < \min(s, \tau)$, there exists $\delta_0 > 0$ such
that for all $\delta \in (0, \delta_0]$, every Borel probability measure $\mu$ on
`EuclideanSpace ℝ (Fin 2)` supported in $\overline{B}(0, R)$ with
$\mathrm{diam}(\mathrm{supp}(\mu)) > 0$ satisfying $\mu(\overline{B}(x, r)) \le C_\mu r^s$ for
all $x \in \mathrm{supp}(\mu)$ and $0 < r \le \mathrm{diam}(\mathrm{supp}(\mu))$, and every
$(\tau, C_\nu, 1)$-Frostman probability measure $\nu$ supported in $\overline{B}(0, R)$, some
$\theta \in \mathrm{supp}(\nu)$ satisfies both external and internal $\delta$-covering bounds
$\ge \delta^{-u}$. -/
theorem discretized_kaufman_projection_of_diam_pos
    {R s τ C_μ C_ν u : ℝ} (hs0 : 0 < s) (hτ0 : 0 < τ)
    (hC_μ : 0 < C_μ) (hC_ν : 0 < C_ν) (hu0 : 0 < u) (hu : u < min s τ) :
    ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧
      ∀ ⦃δ : ℝ≥0⦄, 0 < δ → δ ≤ δ₀ →
        ∀ (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
          (ν : Measure ℝ) [IsProbabilityMeasure ν],
          μ.support ⊆ Metric.closedBall 0 R →
          0 < Metric.diam μ.support →
          (∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → r ≤ Metric.diam μ.support →
            μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C_μ * r ^ s)) →
          ν.support ⊆ Metric.closedBall 0 R →
          IsFrostmanMeasure ν τ (ENNReal.ofReal C_ν) 1 →
          ∃ θ ∈ ν.support,
            ((δ : ℝ≥0∞) ^ (-u)) ≤
              (Metric.externalCoveringNumber δ
                (Metric.planarSlopeProj θ '' μ.support) : ℝ≥0∞) ∧
            ((δ : ℝ≥0∞) ^ (-u)) ≤
              (Metric.coveringNumber δ
                (Metric.planarSlopeProj θ '' μ.support) : ℝ≥0∞) := by
  have hC_μ' : 0 < 2 ^ s * C_μ := mul_pos (Real.rpow_pos_of_pos zero_lt_two s) hC_μ
  obtain ⟨δ₀, hδ₀, hK⟩ := discretized_kaufman_projection (R := R) hs0 hτ0 hC_μ' hC_ν hu0 hu
  refine ⟨δ₀, hδ₀, fun δ hδ0 hδ μ _ ν _ hsupp_μ hdiam hup hsupp_ν hF_ν ↦ ?_⟩
  have hbdd : Bornology.IsBounded μ.support := Metric.isBounded_closedBall.subset hsupp_μ
  have hF_μ : IsFrostmanMeasure μ s (ENNReal.ofReal (2 ^ s * C_μ)) 1 :=
    isFrostmanMeasure_of_diam_support_pos hs0 hC_μ hbdd hdiam hup
  exact hK hδ0 hδ μ ν hsupp_μ hsupp_ν hF_μ hF_ν

-- Intended-domain joint non-vacuity check under standard Lean axioms: `horizSegmentMeasure` and
-- `volume.restrict (Icc 0 1)` jointly satisfy all hypotheses of `discretized_kaufman_projection`.
example :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (ν : Measure ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.support ⊆ Metric.closedBall 0 1 ∧
      ν.support ⊆ Metric.closedBall 0 1 ∧
      IsFrostmanMeasure μ 1 (ENNReal.ofReal 4) 1 ∧
      IsFrostmanMeasure ν 1 (ENNReal.ofReal 2) 1 := by
  obtain ⟨hprob_μ, hprob_ν, hsub_μ, _, _, hsub_ν, hF_μ, _, hF_ν, _⟩ :=
    horizSegment_joint_witness
  exact ⟨horizSegmentMeasure, volume.restrict (Icc 0 1), hprob_μ, hprob_ν,
    hsub_μ.trans Metric.ball_subset_closedBall, hsub_ν, by simpa using hF_μ, by simpa using hF_ν⟩

end DiscretizedKaufman

end PaperLib.MeasureTheory
