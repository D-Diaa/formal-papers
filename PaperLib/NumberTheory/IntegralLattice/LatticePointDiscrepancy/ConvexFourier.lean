module

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs

import PaperLib.NumberTheory.IntegralLattice.LatticePointDiscrepancy.BoundaryGraph
import PaperLib.NumberTheory.IntegralLattice.LatticePointDiscrepancy.ChartFourier
import PaperLib.Analysis.FourierRestriction.SurfaceFourier
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.Decay

/-!
# Hlawka–Herz Fourier Asymptotics for Smooth Strictly Convex Bodies in Dimension Three

For a compact convex body $K \subset \mathbb{R}^3$ whose boundary $\partial K$ is smooth
($C^\infty$) with strictly positive principal curvatures everywhere, this module establishes the
uniform Hlawka–Herz stationary-phase expansion for the Fourier transform of $\mathbf{1}_{\rho K}$
with $O(\|m\|^{-3})$ remainder by summing single-chart boundary-cylinder asymptotics over a smooth
partition of unity.

## Main results

- `PaperLib.LatticePointDiscrepancy.exists_fourier_indicator_convexBody_asymptotic`: uniform
  $O(\|m\|^{-3})$ asymptotic expansion for $\int_{\rho K} e^{-2\pi i \langle x, m \rangle}\,dx$
  across all nonzero lattice vectors $m \in \mathbb{Z}^3 \setminus \{0\}$ and dilations $\rho > 0$
  with $\rho \|m\| \ge 1$.

## References

* E. Hlawka, *Über Integrale auf konvexen Körpern I*, Monatsh. Math. **54** (1950), 1–36.
* C. S. Herz, *Fourier transforms related to convex sets*, Ann. of Math. (2) **75** (1962), 81–92.
* W. G. Nowak, *On the lattice rest of a convex body in $\mathbb{R}^s$*, Arch. Math. (Basel) **45**
  (1985), 284–288; **47** (1986), 232–237.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff FourierTransform Pointwise RealInnerProductSpace Topology

namespace PaperLib.LatticePointDiscrepancy

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma exists_fourier_unit_convexBody_asymptotic
    (K : ConvexBody E3)
    (hsm : SpaceForm.IsSmoothEuclideanDomain (K : Set E3))
    (hpos : ∀ q ∈ frontier (K : Set E3),
      ∀ i : Fin 2, 0 < SpaceForm.euclideanPrincipalCurvatures (K : Set E3) q i)
    {p : E3 → E3} (hp_mem : ∀ u, p u ∈ K) (hp_supp : ∀ u, ⟪p u, u⟫_ℝ = K.innerSupportFun u) :
    ∃ C_FT > 0, ∀ ξ : E3, 1 ≤ ‖ξ‖ →
      let θ_pos : ℝ := 2 / Real.sqrt (∏ i : Fin 2,
        SpaceForm.euclideanPrincipalCurvatures (K : Set E3) (p ξ) i)
      let θ_neg : ℝ := 2 / Real.sqrt (∏ i : Fin 2,
        SpaceForm.euclideanPrincipalCurvatures (K : Set E3) (p (-ξ)) i)
      ‖(∫ y in (K : Set E3), Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) -
        (-(1 / (4 * Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          ((θ_pos : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
              ((K.innerSupportFun ξ : ℝ) : ℂ)) +
           (θ_neg : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
              ((K.innerSupportFun (-ξ) : ℝ) : ℂ)))‖ ≤
        C_FT / ‖ξ‖ ^ 3 := by
  classical
  let hloc := fun q : frontier (K : Set E3) ↦ exists_local_convex_boundary_graph hsm hpos q.2
  let pickQ : frontier (K : Set E3) → (E3 ≃ₗᵢ[ℝ] E3) := fun q ↦ (hloc q).choose
  let pickR : frontier (K : Set E3) → ℝ := fun q ↦ (hloc q).choose_spec.choose
  let pickEta : frontier (K : Set E3) → ℝ := fun q ↦ (hloc q).choose_spec.choose_spec.choose
  let pickDelta : frontier (K : Set E3) → ℝ :=
    fun q ↦ (hloc q).choose_spec.choose_spec.choose_spec.choose
  let pickC0 : frontier (K : Set E3) → ℝ :=
    fun q ↦ (hloc q).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let pickPhi : frontier (K : Set E3) → (E2 → ℝ) :=
    fun q ↦ (hloc q).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec := fun q : frontier (K : Set E3) ↦
    (hloc q).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let U : Option (frontier (K : Set E3)) → Set E3
    | none => interior (K : Set E3)
    | some q => cylOpenSet q.1 (pickQ q) (pickEta q) (pickDelta q)
  have hU_open : ∀ i, IsOpen (U i)
    | none => isOpen_interior
    | some q => isOpen_cylOpenSet q.1 (pickQ q) (pickEta q) (pickDelta q)
  have hcover : (K : Set E3) ⊆ ⋃ i, U i := fun x hx ↦ by
    by_cases hx_int : x ∈ interior (K : Set E3)
    · exact mem_iUnion.mpr ⟨none, hx_int⟩
    · have hx_fr : x ∈ frontier (K : Set E3) := ⟨subset_closure hx, hx_int⟩
      exact mem_iUnion.mpr ⟨some ⟨x, hx_fr⟩, center_mem_cylOpenSet x (pickQ ⟨x, hx_fr⟩)
          (hspec ⟨x, hx_fr⟩).2.1.1 (hspec ⟨x, hx_fr⟩).2.2.1⟩
  obtain ⟨n, idx, ψ, W, _, hKW, hψ_cd, hψ_cpt, hψ_supp, _, _, hψ_sum⟩ :=
    EuclideanSpace.exists_smooth_partition_of_unity_of_isCompact K.isCompact hU_open hcover
  have hpiece : ∀ j : Fin n, ∃ C_j > 0, ∀ ξ : E3, 1 ≤ ‖ξ‖ →
      let θ_pos : ℝ := 2 / Real.sqrt (∏ i : Fin 2,
        SpaceForm.euclideanPrincipalCurvatures (K : Set E3) (p ξ) i)
      let θ_neg : ℝ := 2 / Real.sqrt (∏ i : Fin 2,
        SpaceForm.euclideanPrincipalCurvatures (K : Set E3) (p (-ξ)) i)
      ‖(∫ y in (K : Set E3),
          (ψ j y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) -
        (-(1 / (4 * Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          (((ψ j (p ξ) : ℝ) : ℂ) * (θ_pos : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * ((K.innerSupportFun ξ : ℝ) : ℂ)) +
           ((ψ j (p (-ξ)) : ℝ) : ℂ) * (θ_neg : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((K.innerSupportFun (-ξ) : ℝ) : ℂ)))‖ ≤
        C_j / ‖ξ‖ ^ 3 := by
    intro j
    cases hidx : idx j with
    | none =>
      have hsupp_int : tsupport (ψ j) ⊆ interior (K : Set E3) := by
        simpa [hidx, U] using hψ_supp j
      obtain ⟨C₀, hC₀_pos, hC₀⟩ := TauCeti.exists_norm_pow_mul_norm_fourier_le
        (f := fun y : E3 ↦ (ψ j y : ℂ))
        (Complex.ofRealCLM.contDiff.comp (hψ_cd j))
        ((hψ_cpt j).comp_left Complex.ofReal_zero) 3
      refine ⟨C₀, hC₀_pos, fun ξ hξ1 ↦ ?_⟩
      intro θ_pos θ_neg
      have hξ_pos : 0 < ‖ξ‖ := zero_lt_one.trans_le hξ1
      have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp hξ_pos
      have hp_pos_fr : p ξ ∈ frontier (K : Set E3) :=
        support_point_mem_frontier (hp_mem ξ) (hp_supp ξ) hξ_ne
      have hp_neg_fr : p (-ξ) ∈ frontier (K : Set E3) :=
        support_point_mem_frontier (hp_mem (-ξ)) (hp_supp (-ξ)) (neg_ne_zero.mpr hξ_ne)
      have hψ_p1 : ψ j (p ξ) = 0 :=
        image_eq_zero_of_notMem_tsupport (mt (fun hm ↦ hsupp_int hm) hp_pos_fr.2)
      have hψ_p2 : ψ j (p (-ξ)) = 0 :=
        image_eq_zero_of_notMem_tsupport (mt (fun hm ↦ hsupp_int hm) hp_neg_fr.2)
      rw [hψ_p1, hψ_p2]
      simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_zero, sub_zero]
      have hint_eq : (∫ y in (K : Set E3),
            (ψ j y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) =
          𝓕 (fun y : E3 ↦ (ψ j y : ℂ)) ξ := by
        rw [← integral_indicator K.isCompact.isClosed.measurableSet, Real.fourier_eq']
        congr 1; ext y
        by_cases hy : y ∈ (K : Set E3)
        · rw [Set.indicator_of_mem hy, smul_eq_mul, mul_comm]
          congr 2; push_cast; ring
        · have hnot : y ∉ tsupport (ψ j) := fun hm ↦ hy (interior_subset (hsupp_int hm))
          simp [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hnot]
      rw [hint_eq, le_div_iff₀ (pow_pos hξ_pos 3), mul_comm]
      exact hC₀ ξ
    | some q =>
      have hsupp_cyl : tsupport (ψ j) ⊆
          cylOpenSet q.1 (pickQ q) (pickEta q) (pickDelta q) := by
        simpa [hidx, U] using hψ_supp j
      have hsp := hspec q
      exact exists_chart_piece_fourier_asymptotic hsm hpos hp_mem hp_supp q.1 (pickQ q)
        hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1
        hsp.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2.2.1
        hsp.2.2.2.2.2.2.2.2.2.2.1
        (fun {a} ha hs ↦ hsp.2.2.2.2.2.2.2.2.2.2.2 ha hs)
        (hψ_cd j) (hψ_cpt j) hsupp_cyl
  let C_fn : Fin n → ℝ := fun j ↦ (hpiece j).choose
  have hC_pos : ∀ j, 0 < C_fn j := fun j ↦ (hpiece j).choose_spec.1
  have hC_bd : ∀ j, ∀ ξ : E3, 1 ≤ ‖ξ‖ → _ := fun j ↦ (hpiece j).choose_spec.2
  refine ⟨(∑ j : Fin n, C_fn j) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ (hC_pos j).le) zero_lt_one,
    fun ξ hξ1 ↦ ?_⟩
  intro θ_pos θ_neg
  have hint_sum : (∫ y in (K : Set E3), Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) =
      ∑ j : Fin n, ∫ y in (K : Set E3),
        (ψ j y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) := by
    have hpt : ∀ y ∈ (K : Set E3), Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) =
          ∑ j : Fin n, (ψ j y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) :=
      fun y hy ↦ by
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, hψ_sum y (hKW hy), Complex.ofReal_one, one_mul]
    rw [setIntegral_congr_fun K.isCompact.isClosed.measurableSet hpt,
      integral_finsetSum Finset.univ fun j _ ↦ ?_]
    exact (((Complex.continuous_ofReal.comp (hψ_cd j).continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const))))).continuousOn).integrableOn_compact K.isCompact
  have hlead_sum : (-(1 / (4 * Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        ((θ_pos : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((K.innerSupportFun ξ : ℝ) : ℂ)) +
         (θ_neg : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
            ((K.innerSupportFun (-ξ) : ℝ) : ℂ))) =
      ∑ j : Fin n, (-(1 / (4 * Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        (((ψ j (p ξ) : ℝ) : ℂ) * (θ_pos : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((K.innerSupportFun ξ : ℝ) : ℂ)) +
         ((ψ j (p (-ξ)) : ℝ) : ℂ) * (θ_neg : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((K.innerSupportFun (-ξ) : ℝ) : ℂ))) := by
    have hs1 : (∑ j : Fin n, ((ψ j (p ξ) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hψ_sum (p ξ) (hKW (hp_mem ξ)), Complex.ofReal_one]
    have hs2 : (∑ j : Fin n, ((ψ j (p (-ξ)) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hψ_sum (p (-ξ)) (hKW (hp_mem (-ξ))), Complex.ofReal_one]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp_rw [mul_assoc, ← Finset.sum_mul]
    rw [hs1, hs2, one_mul, one_mul]
  rw [hint_sum, hlead_sum, ← Finset.sum_sub_distrib]
  calc ‖∑ j : Fin n, _‖
      ≤ ∑ j : Fin n, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin n, C_fn j / ‖ξ‖ ^ 3 := Finset.sum_le_sum fun j _ ↦ hC_bd j ξ hξ1
    _ = (∑ j : Fin n, C_fn j) / ‖ξ‖ ^ 3 := (Finset.sum_div _ _ _).symm
    _ ≤ ((∑ j : Fin n, C_fn j) + 1) / ‖ξ‖ ^ 3 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Hlawka–Herz asymptotic for the Fourier transform of a smooth strictly convex body in ℝ³**:
for any convex body `K ⊂ ℝ³` with smooth `C^∞` boundary and strictly positive principal curvatures
everywhere on `frontier K`, and any support-point selector `p : ℝ³ → ℝ³` (`p u ∈ K` and
`⟪p u, u⟫ = K.innerSupportFun u`), there exists `C_FT > 0` such that for all nonzero lattice vectors
`m ∈ ℤ³ \ {0}` and dilations `ρ > 0` with `ρ ‖m‖ ≥ 1`, `∫_{ρ K} e^{-2πi ⟪x, m⟫} dx` agrees with
its stationary-phase sum up to `C_FT / ‖m‖³`. -/
theorem exists_fourier_indicator_convexBody_asymptotic
    (K : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (hsm : SpaceForm.IsSmoothEuclideanDomain (K : Set (EuclideanSpace ℝ (Fin 3))))
    (hpos : ∀ q ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 3))), ∀ i : Fin 2,
        0 < SpaceForm.euclideanPrincipalCurvatures (K : Set (EuclideanSpace ℝ (Fin 3))) q i)
    {p : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hp_mem : ∀ u, p u ∈ K)
    (hp_supp : ∀ u, ⟪p u, u⟫_ℝ = K.innerSupportFun u) :
    ∃ C_FT > 0, ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ ρ : ℝ, 0 < ρ →
      1 ≤ ρ * ‖WithLp.toLp 2 (fun i ↦ (m i : ℝ))‖ →
      let mv : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i ↦ (m i : ℝ))
      let mv_neg : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i ↦ ((-m) i : ℝ))
      let θ_pos : ℝ := 2 / Real.sqrt (∏ i : Fin 2,
        SpaceForm.euclideanPrincipalCurvatures (K : Set (EuclideanSpace ℝ (Fin 3))) (p mv) i)
      let θ_neg : ℝ := 2 / Real.sqrt (∏ i : Fin 2,
        SpaceForm.euclideanPrincipalCurvatures (K : Set (EuclideanSpace ℝ (Fin 3))) (p mv_neg) i)
      ‖(∫ x in ρ • (K : Set (EuclideanSpace ℝ (Fin 3))),
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, mv⟫_ℝ : ℂ))) -
        (-(ρ / (4 * Real.pi * ‖mv‖ ^ 2) : ℝ) : ℂ) *
          ((θ_pos : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
              ((ρ * K.innerSupportFun mv : ℝ) : ℂ)) +
           (θ_neg : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
              ((ρ * K.innerSupportFun mv_neg : ℝ) : ℂ)))‖ ≤
        C_FT / ‖mv‖ ^ 3 := by
  obtain ⟨C_FT, hC_FT_pos, hunit⟩ :=
    exists_fourier_unit_convexBody_asymptotic K hsm hpos hp_mem hp_supp
  refine ⟨C_FT, hC_FT_pos, fun m _ ρ hρ hρm ↦ ?_⟩
  intro mv mv_neg θ_pos θ_neg
  have hmv_neg_eq : mv_neg = -mv := by ext i; simp [mv, mv_neg]
  let ξ : E3 := ρ • mv
  have hξ_norm : ‖ξ‖ = ρ * ‖mv‖ := by rw [norm_smul, Real.norm_of_nonneg hρ.le]
  have hξ1 : 1 ≤ ‖ξ‖ := hξ_norm ▸ hρm
  have hmv_pos : 0 < ‖mv‖ := by
    by_contra hle
    have h0 : ‖mv‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, mul_zero] at hρm; norm_num at hρm
  have hmv_ne : mv ≠ 0 := norm_pos_iff.mp hmv_pos
  have hξ_ne : ξ ≠ 0 := smul_ne_zero hρ.ne' hmv_ne
  have hp_pos_eq : p ξ = p mv := by
    refine unique_support_point_of_strictConvex hsm hpos hξ_ne (hp_mem ξ) (hp_supp ξ)
      (hp_mem mv) ?_
    rw [real_inner_smul_right, hp_supp mv, K.innerSupportFun_smul_of_nonneg mv hρ.le]
  have hp_neg_eq : p (-ξ) = p mv_neg := by
    have hneg_ξ : -ξ = ρ • mv_neg := by rw [hmv_neg_eq, smul_neg]
    rw [hneg_ξ]
    refine unique_support_point_of_strictConvex hsm hpos (hneg_ξ ▸ neg_ne_zero.mpr hξ_ne)
      (hp_mem (ρ • mv_neg)) (hp_supp (ρ • mv_neg)) (hp_mem mv_neg) ?_
    rw [real_inner_smul_right, hp_supp mv_neg, K.innerSupportFun_smul_of_nonneg mv_neg hρ.le]
  have hint_scale : (∫ x in ρ • (K : Set E3),
        Complex.exp (-2 * Real.pi * Complex.I * (⟪x, mv⟫_ℝ : ℂ))) =
      ((ρ ^ 3 : ℝ) : ℂ) * ∫ y in (K : Set E3),
        Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) := by
    let g : E3 → ℂ := (K : Set E3).indicator fun y ↦
      Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ))
    have hcov := MeasureTheory.Measure.integral_comp_inv_smul (μ := (volume : Measure E3)) g ρ
    have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
    rw [hdim, abs_of_pos (pow_pos hρ 3), Complex.real_smul] at hcov
    rw [← integral_indicator (K.isCompact.smul ρ).isClosed.measurableSet,
      ← integral_indicator K.isCompact.isClosed.measurableSet, ← hcov]
    congr 1; ext x
    have hmem_iff : x ∈ ρ • (K : Set E3) ↔ ρ⁻¹ • x ∈ (K : Set E3) :=
      Set.mem_smul_set_iff_inv_smul_mem₀ hρ.ne' _ _
    by_cases hx : ρ⁻¹ • x ∈ (K : Set E3)
    · rw [Set.indicator_of_mem (hmem_iff.mpr hx)]
      dsimp only [g]
      rw [Set.indicator_of_mem hx]
      congr 2
      have hin : ⟪ρ⁻¹ • x, ρ • mv⟫_ℝ = ⟪x, mv⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hρ.ne',
          one_mul]
      dsimp only [ξ]; rw [hin]
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hx)]
      dsimp only [g]
      rw [Set.indicator_of_notMem hx]
  have hu := hunit ξ hξ1
  dsimp only at hu
  have hH_pos : K.innerSupportFun ξ = ρ * K.innerSupportFun mv :=
    K.innerSupportFun_smul_of_nonneg mv hρ.le
  have hH_neg : K.innerSupportFun (-ξ) = ρ * K.innerSupportFun mv_neg := by
    rw [show -ξ = ρ • mv_neg by rw [hmv_neg_eq, smul_neg]]
    exact K.innerSupportFun_smul_of_nonneg mv_neg hρ.le
  rw [hp_pos_eq, hp_neg_eq, hH_pos, hH_neg, hξ_norm] at hu
  have hdiff_scale :
      (∫ x in ρ • (K : Set E3), Complex.exp (-2 * Real.pi * Complex.I * (⟪x, mv⟫_ℝ : ℂ))) -
        (-(ρ / (4 * Real.pi * ‖mv‖ ^ 2) : ℝ) : ℂ) *
          ((θ_pos : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
              ((ρ * K.innerSupportFun mv : ℝ) : ℂ)) +
           (θ_neg : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
              ((ρ * K.innerSupportFun mv_neg : ℝ) : ℂ))) =
      ((ρ ^ 3 : ℝ) : ℂ) *
        ((∫ y in (K : Set E3), Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) -
          (-(1 / (4 * Real.pi * (ρ * ‖mv‖) ^ 2) : ℝ) : ℂ) *
            ((θ_pos : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
                ((ρ * K.innerSupportFun mv : ℝ) : ℂ)) +
             (θ_neg : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
                ((ρ * K.innerSupportFun mv_neg : ℝ) : ℂ)))) := by
    rw [hint_scale, mul_sub]
    congr 1
    have hreal : -(ρ / (4 * Real.pi * ‖mv‖ ^ 2)) =
        ρ ^ 3 * -(1 / (4 * Real.pi * (ρ * ‖mv‖) ^ 2)) := by
      field_simp [hρ.ne', hmv_pos.ne', Real.pi_pos.ne']
    rw [← mul_assoc]
    congr 1
    exact_mod_cast hreal
  rw [hdiff_scale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ρ ^ 3 * _ ≤ ρ ^ 3 * (C_FT / (ρ * ‖mv‖) ^ 3) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
    _ = C_FT / ‖mv‖ ^ 3 := by field_simp [hρ.ne', hmv_pos.ne']

end PaperLib.LatticePointDiscrepancy
