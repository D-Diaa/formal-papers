module

public import PaperLib.NumericalAnalysis.BoundaryElement.AnisotropicSobolev

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Space-Time Boundary Element Polynomial Spaces and Bubble Test Estimates

Analytic infrastructure defining the discontinuous space-time piecewise-polynomial boundary
element space `MemSpaceTimePolySpace` on shape-regular surface triangulations, proving its `L^2`
integrability and tensor-product expansion inclusion, and establishing the cellwise tent-bubble
coercivity and dyadic tail bounds used to prove discrete `L^2`--`H^{-1/2, -1/4}` inverse
inequalities.

## Main declarations

* `BoundaryElement.MemSpaceTimePolySpace`, `BoundaryElement.memSpaceTimePolySpace_def`,
  `BoundaryElement.memSpaceTimePolySpace_iff`: discontinuous space-time boundary element space
  `S_{h_s, h_t}^{p_s, p_t}`.
* `BoundaryElement.memLp_two_of_memSpaceTimePolySpace`: every element of `S_{h_s, h_t}^{p_s, p_t}`
  belongs to `L^2(Γ × I)`.
* `BoundaryElement.memSpaceTimePolySpace_tensorExpansion`: tensor-product spatial pushforward ×
  temporal cellwise polynomial expansions belong to `S_{h_s, h_t}^{p_s, p_t}`.
* `BoundaryElement.lintegral_spaceTime_eq_sum_cells`,
  `BoundaryElement.lintegral_surfaceMeasure_inv_cube_le`,
  `BoundaryElement.lintegral_real_inv_rpow32_le`: space-time cell decomposition and dyadic annulus
  tail bounds.
* `BoundaryElement.cellPoly`, `BoundaryElement.bubbleTestFun`,
  `BoundaryElement.measurable_bubbleTestFun`, `BoundaryElement.bubbleTestFun_chart_apply`,
  `BoundaryElement.eSpaceTimeL2NormSq_bubbleTestFun_le`,
  `BoundaryElement.eSpaceTimeL2NormSq_le_bubbleTestFun_pairing`: tent-bubble test function and
  cellwise `L^2` coercivity estimate.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Polynomial

namespace BoundaryElement

/-! ### 1. Discontinuous Space-Time Piecewise-Polynomial Space -/

section SpaceTimePolySpace

/-- Membership in the discontinuous space-time boundary element space `S_{h_s, h_t}^{p_s, p_t}` on
a surface triangulation `T` and uniform time mesh `[0, N_t * h_t)`: `q` is Borel measurable,
vanishes outside `(⋃ k, T.chart k '' refTriangle) × [0, N_t * h_t)`, and on each cell
`Γ_k × [i * h_t, (i + 1) * h_t)` agrees with a tensor-product polynomial of bidegree `(p_s, p_t)`
for every `ξ ∈ interior refTriangle` and `s ∈ [0, 1)`. -/
def MemSpaceTimePolySpace {N_s : ℕ} (T : SurfaceTriangulation N_s) (N_t : ℕ) (h_t : ℝ)
    (p_s p_t : ℕ) (q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) : Prop :=
  Measurable q ∧
  (∀ x t, (x ∉ ⋃ k : Fin N_s, T.chart k '' refTriangle ∨ t ∉ Ico 0 ((N_t : ℝ) * h_t)) →
    q (x, t) = 0) ∧
  ∀ (k : Fin N_s) (i : Fin N_t),
    ∃ c : Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ d : Fin (p_t + 1), c d ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s) ∧
      ∀ ξ ∈ interior refTriangle, ∀ s ∈ Ico (0 : ℝ) 1,
        q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) =
          ∑ d : Fin (p_t + 1), c d ξ * s ^ (d : ℕ)

theorem memSpaceTimePolySpace_def {N_s : ℕ} (T : SurfaceTriangulation N_s) (N_t : ℕ) (h_t : ℝ)
    (p_s p_t : ℕ) (q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) :
    MemSpaceTimePolySpace T N_t h_t p_s p_t q =
      (Measurable q ∧
        (∀ x t, (x ∉ ⋃ k : Fin N_s, T.chart k '' refTriangle ∨ t ∉ Ico 0 ((N_t : ℝ) * h_t)) →
          q (x, t) = 0) ∧
        ∀ (k : Fin N_s) (i : Fin N_t),
          ∃ c : Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ,
            (∀ d : Fin (p_t + 1), c d ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s) ∧
            ∀ ξ ∈ interior refTriangle, ∀ s ∈ Ico (0 : ℝ) 1,
              q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) =
                ∑ d : Fin (p_t + 1), c d ξ * s ^ (d : ℕ)) := rfl

@[grind =]
theorem memSpaceTimePolySpace_iff {N_s : ℕ} {T : SurfaceTriangulation N_s} {N_t : ℕ} {h_t : ℝ}
    {p_s p_t : ℕ} {q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} :
    MemSpaceTimePolySpace T N_t h_t p_s p_t q ↔
      Measurable q ∧
      (∀ x t, (x ∉ ⋃ k : Fin N_s, T.chart k '' refTriangle ∨ t ∉ Ico 0 ((N_t : ℝ) * h_t)) →
        q (x, t) = 0) ∧
      ∀ (k : Fin N_s) (i : Fin N_t),
        ∃ c : Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ,
          (∀ d : Fin (p_t + 1), c d ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s) ∧
          ∀ ξ ∈ interior refTriangle, ∀ s ∈ Ico (0 : ℝ) 1,
            q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) =
              ∑ d : Fin (p_t + 1), c d ξ * s ^ (d : ℕ) := Iff.rfl

/-- Distinct uniform time cells `[i * h_t, (i + 1) * h_t)` are disjoint for `0 < h_t`. -/
theorem disjoint_Ico_timeCell {h_t : ℝ} (hh_t : 0 < h_t) {i i' : ℕ} (hne : i ≠ i') :
    Disjoint (Ico ((i : ℝ) * h_t) (((i + 1 : ℕ) : ℝ) * h_t))
      (Ico ((i' : ℝ) * h_t) (((i' + 1 : ℕ) : ℝ) * h_t)) := by
  rw [Set.disjoint_left]; intro t ht ht'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := mul_le_mul_of_nonneg_right (by exact_mod_cast hlt : ((i + 1 : ℕ) : ℝ) ≤ i') hh_t.le
    linarith [ht.2, ht'.1]
  · have := mul_le_mul_of_nonneg_right (by exact_mod_cast hgt : ((i' + 1 : ℕ) : ℝ) ≤ i) hh_t.le
    linarith [ht'.2, ht.1]

/-- Union of the first `N_t` uniform time cells `[i * h_t, (i + 1) * h_t)` equals `[0, N_t * h_t)`.
-/
theorem iUnion_Ico_timeCell (N_t : ℕ) {h_t : ℝ} (hh_t : 0 ≤ h_t) :
    (⋃ i : Fin N_t, Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t)) =
      Ico 0 ((N_t : ℝ) * h_t) := by
  induction N_t with
  | zero => simp
  | succ n ih =>
    have hsplit : (⋃ i : Fin (n + 1), Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t)) =
        (⋃ i : Fin n, Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t)) ∪
          Ico ((n : ℝ) * h_t) (((n + 1 : ℕ) : ℝ) * h_t) := by
      ext t; simp only [mem_iUnion, mem_union]
      refine ⟨fun ⟨i, hi⟩ ↦ if h : i.1 < n then Or.inl ⟨⟨i.1, h⟩, hi⟩
        else Or.inr (show i.1 = n by omega ▸ hi), ?_⟩
      rintro (⟨i, hi⟩ | hn)
      · exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hi⟩
      · exact ⟨⟨n, n.lt_succ_self⟩, hn⟩
    rw [hsplit, ih]
    exact Set.Ico_union_Ico_eq_Ico (mul_nonneg (Nat.cast_nonneg n) hh_t)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hh_t)

/-- Decomposition of `volume.restrict [0, N_t * h_t)` into the sum of cell measures. -/
theorem restrict_Ico_eq_sum_timeCell (N_t : ℕ) {h_t : ℝ} (hh_t : 0 < h_t) :
    volume.restrict (Ico 0 ((N_t : ℝ) * h_t)) =
      Measure.sum fun i : Fin N_t ↦
        volume.restrict (Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t)) := by
  rw [← iUnion_Ico_timeCell N_t hh_t.le,
    Measure.restrict_iUnion (fun i j hij ↦ disjoint_Ico_timeCell hh_t (Fin.val_ne_of_ne hij))
      (fun _ ↦ measurableSet_Ico)]

/-- Affine change of variables for `ℝ≥0∞`-valued Lebesgue integration over `[a, a + h_t)`. -/
theorem setLIntegral_Ico_affine {a h_t : ℝ} (hh_t : 0 < h_t) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ t in Ico a (a + h_t), f t = ENNReal.ofReal h_t * ∫⁻ s in Ico (0 : ℝ) 1, f (a + h_t * s) := by
  rw [← lintegral_indicator measurableSet_Ico, ← lintegral_add_right_eq_self _ a]
  conv_lhs => rw [← Real.smul_map_volume_mul_left hh_t.ne']
  rw [lintegral_smul_measure, abs_of_pos hh_t, smul_eq_mul]
  have hm : Measurable fun x : ℝ ↦ (Ico a (a + h_t)).indicator f (x + a) :=
    (hf.indicator measurableSet_Ico).comp (measurable_id.add_const a)
  rw [lintegral_map hm (measurable_const_mul h_t), ← lintegral_indicator measurableSet_Ico]
  congr 1; refine lintegral_congr fun s ↦ ?_
  have hmem : h_t * s + a ∈ Ico a (a + h_t) ↔ s ∈ Ico (0 : ℝ) 1 := by
    simp only [mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  by_cases hs : s ∈ Ico (0 : ℝ) 1
  · rw [indicator_of_mem hs, indicator_of_mem (hmem.mpr hs), add_comm (h_t * s) a]
  · rw [indicator_of_notMem hs, indicator_of_notMem (mt hmem.mp hs)]

/-- Almost every point of `refTriangle` lies in `interior refTriangle`. -/
theorem ae_interior_refTriangle :
    ∀ᵐ ξ ∂(volume.restrict refTriangle), ξ ∈ interior refTriangle := by
  rw [ae_restrict_iff' measurableSet_refTriangle, ae_iff]
  refine measure_mono_null (fun ξ hξ ↦ ?_) volume_refTriangle_diff_interior
  simp only [Set.mem_ofPred_eq, not_imp] at hξ
  exact hξ

/-- The interior collar square `refInnerSquare` lies inside `interior refTriangle`. -/
theorem refInnerSquare_subset_interior_refTriangle :
    refInnerSquare ⊆ interior refTriangle := fun ξ hξ ↦ by
  rw [mem_refInnerSquare_iff] at hξ; rw [interior_refTriangle_eq]
  exact ⟨by linarith [hξ.1.1], by linarith [hξ.2.1], by linarith [hξ.1.2, hξ.2.2]⟩

/-- Cellwise pullback formula for `ℝ≥0∞`-valued Lebesgue integrals over `Γ × [0, N_t * h_t)`. -/
theorem lintegral_spaceTime_eq_sum_cells {N_s N_t : ℕ} (T : SurfaceTriangulation N_s)
    {h_t : ℝ} (hh_t : 0 < h_t) {g : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂(T.surfaceMeasure.prod (volume.restrict (Ico 0 ((N_t : ℝ) * h_t)))) =
      ∑ k : Fin N_s, ∑ i : Fin N_t, ENNReal.ofReal h_t *
        ∫⁻ ξ in refTriangle, ENNReal.ofReal (T.jacobian k ξ) *
          ∫⁻ s in Ico (0 : ℝ) 1, g (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) := by
  rw [lintegral_prod _ hg.aemeasurable, T.surfaceMeasure_def, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [T.lintegral_patchMeasure k hg.lintegral_prod_right']
  have hpt (ξ : EuclideanSpace ℝ (Fin 2)) :
      ENNReal.ofReal (T.jacobian k ξ) * ∫⁻ t in Ico 0 ((N_t : ℝ) * h_t), g (T.chart k ξ, t) =
      ∑ i : Fin N_t, ENNReal.ofReal h_t * (ENNReal.ofReal (T.jacobian k ξ) *
        ∫⁻ s in Ico (0 : ℝ) 1, g (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s)) := by
    rw [restrict_Ico_eq_sum_timeCell N_t hh_t, lintegral_sum_measure, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hstep : (((i.1 + 1 : ℕ) : ℝ) * h_t) = (i.1 : ℝ) * h_t + h_t := by push_cast; ring
    have hmeas_t : Measurable fun t : ℝ ↦ g (T.chart k ξ, t) :=
      hg.comp (measurable_const.prodMk measurable_id)
    rw [hstep, setLIntegral_Ico_affine (a := (i.1 : ℝ) * h_t) hh_t hmeas_t]; ring
  simp_rw [hpt]
  rw [lintegral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · intro i _
    have hinner : Measurable fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ∫⁻ s in Ico (0 : ℝ) 1, g (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) :=
      (hg.comp (((T.continuous_chart k).measurable.comp measurable_fst).prodMk
        (measurable_const.add (measurable_const.mul measurable_snd)))).lintegral_prod_right'
    exact measurable_const.mul
      ((ENNReal.measurable_ofReal.comp (T.measurable_jacobian k)).mul hinner)

/-- Every function in `MemSpaceTimePolySpace T N_t h_t p_s p_t` (`0 < h_t`) belongs to
`L^2(T.surfaceMeasure × volume.restrict [0, N_t * h_t))`. -/
theorem memLp_two_of_memSpaceTimePolySpace {N_s N_t p_s p_t : ℕ} {T : SurfaceTriangulation N_s}
    {h_t : ℝ} (hh_t : 0 < h_t) {q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hq : MemSpaceTimePolySpace T N_t h_t p_s p_t q) :
    MemLp q 2 (T.surfaceMeasure.prod (volume.restrict (Ico 0 ((N_t : ℝ) * h_t)))) := by
  rw [memLp_two_iff_integrable_sq hq.1.aestronglyMeasurable]
  refine ⟨(hq.1.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hconv :
      ∫⁻ z, ‖q z ^ 2‖ₑ ∂(T.surfaceMeasure.prod (volume.restrict (Ico 0 ((N_t : ℝ) * h_t)))) =
      ∫⁻ z, ENNReal.ofReal (q z ^ 2)
        ∂(T.surfaceMeasure.prod (volume.restrict (Ico 0 ((N_t : ℝ) * h_t)))) :=
    lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
  rw [hconv, lintegral_spaceTime_eq_sum_cells T hh_t
    (g := fun z ↦ ENNReal.ofReal (q z ^ 2)) (ENNReal.measurable_ofReal.comp (hq.1.pow_const 2))]
  refine ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.sum_lt_top.mpr fun i _ ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  obtain ⟨c, hc_poly, hq_eq⟩ := hq.2.2 k i
  have hc_cont : ∀ d : Fin (p_t + 1), Continuous (c d) := fun d ↦
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (hc_poly d)).1.continuous
  have hqhat_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (∑ d : Fin (p_t + 1), c d p.1 * p.2 ^ (d : ℕ)) ^ 2) := by
    have hsum : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        ∑ d : Fin (p_t + 1), c d p.1 * p.2 ^ (d : ℕ) := by fun_prop
    exact hsum.pow 2
  obtain ⟨B, hB⟩ := ((isCompact_refTriangle.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image
    hqhat_cont).bddAbove
  have hae_le : (fun ξ ↦ ENNReal.ofReal (T.jacobian k ξ) *
      ∫⁻ s in Ico (0 : ℝ) 1, ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) ^ 2))
      ≤ᵐ[volume.restrict refTriangle]
      fun _ ↦ ENNReal.ofReal (T.jacUpper * T.meshWidth ^ 2 * max B 0) :=
    ae_interior_refTriangle.mono fun ξ hξ ↦ by
      dsimp only
      have hJ := (T.jacobian_bounds k ξ (interior_subset hξ)).2
      have hJu : 0 ≤ T.jacUpper * T.meshWidth ^ 2 :=
        le_trans (mul_nonneg T.jacLower_pos.le (sq_nonneg _))
          ((T.jacobian_bounds k ξ (interior_subset hξ)).1.trans hJ)
      have hinner : ∫⁻ s in Ico (0 : ℝ) 1,
            ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) ^ 2) ≤
          ENNReal.ofReal (max B 0) := by
        calc ∫⁻ s in Ico (0 : ℝ) 1, ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) ^ 2)
            ≤ ∫⁻ _ in Ico (0 : ℝ) 1, ENNReal.ofReal (max B 0) :=
              setLIntegral_mono' measurableSet_Ico fun s hs ↦ by
                rw [hq_eq ξ hξ s hs]
                exact ENNReal.ofReal_le_ofReal
                  ((hB ⟨(ξ, s), ⟨interior_subset hξ, Ico_subset_Icc_self hs⟩, rfl⟩).trans
                    (le_max_left B 0))
          _ = ENNReal.ofReal (max B 0) := by simp
      rw [ENNReal.ofReal_mul hJu]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hJ) hinner
  refine (lintegral_mono_ae hae_le).trans_lt ?_
  rw [setLIntegral_const, volume_refTriangle]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Every finite tensor-product expansion with spatial pushforward polynomials of degree `≤ p_s` and
temporal cellwise polynomials of degree `≤ p_t` belongs to
`MemSpaceTimePolySpace T N_t h_t p_s p_t`. -/
theorem memSpaceTimePolySpace_tensorExpansion {N_s N_t p_s p_t : ℕ} {κ_t κ_s : Type*}
    [Fintype κ_t] [Fintype κ_s] (T : SurfaceTriangulation N_s) {h_t : ℝ} (hh_t : 0 < h_t)
    (ψ_t : κ_t → ℝ[X]) (hψ_t : ∀ j : κ_t, ψ_t j ∈ Polynomial.degreeLE ℝ p_t)
    (ψ_s : κ_s → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hψ_s : ∀ m : κ_s, ψ_s m ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s)
    (q : Fin N_t × κ_t × Fin N_s × κ_s → ℝ) :
    MemSpaceTimePolySpace T N_t h_t p_s p_t (fun z ↦
      ∑ i : Fin N_t, ∑ j : κ_t, ∑ k : Fin N_s, ∑ m : κ_s,
        q (i, j, k, m) *
          ((Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t)).indicator
            (fun t ↦ (ψ_t j).eval ((t - (i.1 : ℝ) * h_t) / h_t)) z.2) *
          T.pushforwardBasis ψ_s k m z.1) := by
  have hψs_cont : ∀ m : κ_s, Continuous (ψ_s m) := fun m ↦
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (hψ_s m)).1.continuous
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun m _ ↦ ?_
    have hpoly_cont : Continuous fun t : ℝ ↦ (ψ_t j).eval ((t - (i.1 : ℝ) * h_t) / h_t) := by
      have hdeg : (ψ_t j).natDegree < p_t + 1 := Nat.lt_succ_of_le
        (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp (hψ_t j)))
      have heq : (fun t : ℝ ↦ (ψ_t j).eval ((t - (i.1 : ℝ) * h_t) / h_t)) =
          fun t ↦ ∑ d : Fin (p_t + 1),
            (ψ_t j).coeff (d : ℕ) * ((t - (i.1 : ℝ) * h_t) / h_t) ^ (d : ℕ) := by
        ext t; rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
      rw [heq]; fun_prop
    have htime : Measurable fun z : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        (Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t)).indicator
          (fun t ↦ (ψ_t j).eval ((t - (i.1 : ℝ) * h_t) / h_t)) z.2 :=
      (hpoly_cont.measurable.indicator measurableSet_Ico).comp measurable_snd
    have hsp : Measurable fun z : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        T.pushforwardBasis ψ_s k m z.1 :=
      (T.measurable_pushforwardBasis k m (hψs_cont m).continuousOn).comp measurable_fst
    exact (measurable_const.mul htime).mul hsp
  · intro x t hxt
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    rcases hxt with hx | ht
    · have hxk : x ∉ T.chart k '' refTriangle := fun h ↦ hx (mem_iUnion.mpr ⟨k, h⟩)
      rw [T.pushforwardBasis_of_notMem ψ_s k m hxk, mul_zero]
    · have hti : t ∉ Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t) := fun h ↦
        ht (iUnion_Ico_timeCell N_t hh_t.le ▸ mem_iUnion.mpr ⟨i, h⟩)
      rw [indicator_of_notMem hti, mul_zero, zero_mul]
  · intro k i
    let c : Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ := fun d ξ ↦
      ∑ j : κ_t, ∑ m : κ_s, (q (i, j, k, m) * (ψ_t j).coeff (d : ℕ)) * ψ_s m ξ
    refine ⟨c, fun d ↦ ?_, fun ξ hξ s hs ↦ ?_⟩
    · have hc_eq : c d = ∑ j : κ_t, ∑ m : κ_s,
          (q (i, j, k, m) * (ψ_t j).coeff (d : ℕ)) • ψ_s m := by
        ext η; simp [c, Finset.sum_apply, smul_eq_mul]
      rw [hc_eq]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun m _ ↦
        Submodule.smul_mem _ _ (hψ_s m)
    · dsimp only
      have ht_mem : (i.1 : ℝ) * h_t + h_t * s ∈
          Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t) := by
        push_cast; exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      rw [Finset.sum_eq_single i]
      · have hinner_k (j : κ_t) :
            (∑ k' : Fin N_s, ∑ m : κ_s,
              q (i, j, k', m) *
                (Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t)).indicator
                  (fun t ↦ (ψ_t j).eval ((t - (i.1 : ℝ) * h_t) / h_t))
                  ((i.1 : ℝ) * h_t + h_t * s) *
                T.pushforwardBasis ψ_s k' m (T.chart k ξ)) =
            ∑ m : κ_s, q (i, j, k, m) * (ψ_t j).eval s * ψ_s m ξ := by
          rw [Finset.sum_eq_single k]
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [indicator_of_mem ht_mem, add_sub_cancel_left, mul_div_cancel_left₀ s hh_t.ne',
              T.pushforwardBasis_chart_apply ψ_s k m (interior_subset hξ)]
          · intro k' _ hk'
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            have hnot : T.chart k ξ ∉ T.chart k' '' refTriangle :=
              Set.disjoint_left.mp (T.patch_interior_disjoint hk'.symm) ⟨ξ, hξ, rfl⟩
            rw [T.pushforwardBasis_of_notMem ψ_s k' m hnot, mul_zero]
          · exact fun h ↦ absurd (Finset.mem_univ k) h
        simp_rw [hinner_k]
        have heval_poly (j : κ_t) :
            (ψ_t j).eval s = ∑ d : Fin (p_t + 1), (ψ_t j).coeff (d : ℕ) * s ^ (d : ℕ) := by
          have hdeg : (ψ_t j).natDegree < p_t + 1 := Nat.lt_succ_of_le
            (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp (hψ_t j)))
          rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
        simp_rw [heval_poly, c, Finset.mul_sum, Finset.sum_mul]
        calc ∑ j : κ_t, ∑ m : κ_s, ∑ d : Fin (p_t + 1),
                q (i, j, k, m) * ((ψ_t j).coeff (d : ℕ) * s ^ (d : ℕ)) * ψ_s m ξ
            = ∑ j : κ_t, ∑ d : Fin (p_t + 1), ∑ m : κ_s,
                q (i, j, k, m) * ((ψ_t j).coeff (d : ℕ) * s ^ (d : ℕ)) * ψ_s m ξ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ d : Fin (p_t + 1), ∑ j : κ_t, ∑ m : κ_s,
                q (i, j, k, m) * ((ψ_t j).coeff (d : ℕ) * s ^ (d : ℕ)) * ψ_s m ξ := Finset.sum_comm
          _ = ∑ d : Fin (p_t + 1), ∑ j : κ_t, ∑ m : κ_s,
                q (i, j, k, m) * (ψ_t j).coeff (d : ℕ) * ψ_s m ξ * s ^ (d : ℕ) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by ring
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k' _ ↦
          Finset.sum_eq_zero fun m _ ↦ ?_
        have hnot : (i.1 : ℝ) * h_t + h_t * s ∉
            Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t) :=
          Set.disjoint_left.mp (disjoint_Ico_timeCell hh_t (Fin.val_ne_of_ne hi'.symm)) ht_mem
        rw [indicator_of_notMem hnot, mul_zero, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ i) h

end SpaceTimePolySpace

/-! ### 2. Dyadic Annulus Tail Bounds -/

section DyadicTails

/-- **Spatial exterior cubic tail bound**: on any upper 2-Ahlfors regular surface triangulation `T`,
`∫⁻ y in {r₀ ≤ ‖x - y‖}, ‖x - y‖⁻³ ∂σ ≤ 8 * T.ahlforsUpper / r₀` for every `r₀ > 0`. -/
theorem lintegral_surfaceMeasure_inv_cube_le {N_s : ℕ} (T : SurfaceTriangulation N_s)
    (x : EuclideanSpace ℝ (Fin 3)) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∫⁻ y in {y | r₀ ≤ ‖x - y‖}, ENNReal.ofReal ((‖x - y‖ ^ 3)⁻¹) ∂T.surfaceMeasure ≤
      ENNReal.ofReal (8 * T.ahlforsUpper / r₀) := by
  classical
  let D : ℕ → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun n ↦ {y | (2 : ℝ) ^ n * r₀ ≤ ‖x - y‖ ∧ ‖x - y‖ < (2 : ℝ) ^ (n + 1) * r₀}
  have hcover : {y : EuclideanSpace ℝ (Fin 3) | r₀ ≤ ‖x - y‖} ⊆ ⋃ n : ℕ, D n := fun y hy ↦ by
    refine mem_iUnion.mpr ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (‖x - y‖ / r₀)
    have hK_pow : (K : ℝ) < (2 : ℝ) ^ (K + 1) := by
      have hnat : K < 2 ^ (K + 1) := (Nat.lt_two_pow_self (n := K)).trans
        (Nat.pow_lt_pow_right (by decide : 1 < 2) K.lt_succ_self)
      exact_mod_cast hnat
    have hex : ∃ n : ℕ, ‖x - y‖ < (2 : ℝ) ^ (n + 1) * r₀ :=
      ⟨K, (div_lt_iff₀ hr₀).mp (hK.trans hK_pow)⟩
    let n := Nat.find hex
    refine ⟨n, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · simpa [hn0] using hy
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hnot : (2 : ℝ) ^ (m + 1) * r₀ ≤ ‖x - y‖ := not_lt.mp (Nat.find_min hex (by omega))
      rwa [hm]
  have hDn_meas (n : ℕ) : MeasurableSet (D n) :=
    (isClosed_le continuous_const (continuous_const.sub continuous_id).norm).measurableSet.inter
      (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const).measurableSet
  have hDn_bound (n : ℕ) :
      ∫⁻ y in D n, ENNReal.ofReal ((‖x - y‖ ^ 3)⁻¹) ∂T.surfaceMeasure ≤
        ENNReal.ofReal (4 * T.ahlforsUpper / r₀ * (1 / 2 : ℝ) ^ n) := by
    have hball_sub : D n ⊆ Metric.ball x ((2 : ℝ) ^ (n + 1) * r₀) := fun y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hy.2
    have hvol : T.surfaceMeasure (D n) ≤
        ENNReal.ofReal (T.ahlforsUpper * ((2 : ℝ) ^ (n + 1) * r₀) ^ 2) :=
      (measure_mono hball_sub).trans (T.surfaceMeasure_ball_le x (by positivity))
    calc ∫⁻ y in D n, ENNReal.ofReal ((‖x - y‖ ^ 3)⁻¹) ∂T.surfaceMeasure
        ≤ ∫⁻ _ in D n, ENNReal.ofReal ((((2 : ℝ) ^ n * r₀) ^ 3)⁻¹) ∂T.surfaceMeasure :=
          setLIntegral_mono' (hDn_meas n) fun y hy ↦ ENNReal.ofReal_le_ofReal
            (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hy.1 3))
      _ = ENNReal.ofReal ((((2 : ℝ) ^ n * r₀) ^ 3)⁻¹) * T.surfaceMeasure (D n) := by simp
      _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ n * r₀) ^ 3)⁻¹) *
            ENNReal.ofReal (T.ahlforsUpper * ((2 : ℝ) ^ (n + 1) * r₀) ^ 2) := by gcongr
      _ = ENNReal.ofReal (4 * T.ahlforsUpper / r₀ * (1 / 2 : ℝ) ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          rw [pow_succ, one_div, inv_pow]; field_simp [hr₀.ne', h2n]; ring
  calc ∫⁻ y in {y | r₀ ≤ ‖x - y‖}, ENNReal.ofReal ((‖x - y‖ ^ 3)⁻¹) ∂T.surfaceMeasure
      ≤ ∫⁻ y in ⋃ n : ℕ, D n, ENNReal.ofReal ((‖x - y‖ ^ 3)⁻¹) ∂T.surfaceMeasure :=
        lintegral_mono_set hcover
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (4 * T.ahlforsUpper / r₀ * (1 / 2 : ℝ) ^ n) :=
        (lintegral_iUnion_le _ _).trans (tsum_le_tsum hDn_bound)
    _ = ENNReal.ofReal (8 * T.ahlforsUpper / r₀) := by
        have hAhl := T.ahlforsUpper_pos
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
        congr 1; ring

/-- **Temporal exterior `3/2`-power tail bound**: for every `t ∈ ℝ` and `δ > 0`,
`∫⁻ τ in {δ ≤ |t - τ|}, |t - τ|^(-3/2) dτ ≤ 8 * δ^(-1/2)`. -/
theorem lintegral_real_inv_rpow32_le (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ τ in {τ : ℝ | δ ≤ |t - τ|}, ENNReal.ofReal ((|t - τ| ^ (3 / 2 : ℝ))⁻¹) ≤
      ENNReal.ofReal (8 * δ ^ (-(1 / 2 : ℝ))) := by
  classical
  let J : ℕ → Set ℝ := fun n ↦ {τ | (2 : ℝ) ^ n * δ ≤ |t - τ| ∧ |t - τ| < (2 : ℝ) ^ (n + 1) * δ}
  have hcover : {τ : ℝ | δ ≤ |t - τ|} ⊆ ⋃ n : ℕ, J n := fun τ hτ ↦ by
    refine mem_iUnion.mpr ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (|t - τ| / δ)
    have hK_pow : (K : ℝ) < (2 : ℝ) ^ (K + 1) := by
      have hnat : K < 2 ^ (K + 1) := (Nat.lt_two_pow_self (n := K)).trans
        (Nat.pow_lt_pow_right (by decide : 1 < 2) K.lt_succ_self)
      exact_mod_cast hnat
    have hex : ∃ n : ℕ, |t - τ| < (2 : ℝ) ^ (n + 1) * δ :=
      ⟨K, (div_lt_iff₀ hδ).mp (hK.trans hK_pow)⟩
    let n := Nat.find hex
    refine ⟨n, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · simpa [hn0] using hτ
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hnot : (2 : ℝ) ^ (m + 1) * δ ≤ |t - τ| := not_lt.mp (Nat.find_min hex (by omega))
      rwa [hm]
  have hJn_meas (n : ℕ) : MeasurableSet (J n) :=
    (isClosed_le continuous_const (continuous_abs.comp
      (continuous_const.sub continuous_id))).measurableSet.inter
      (isOpen_lt (continuous_abs.comp (continuous_const.sub continuous_id))
        continuous_const).measurableSet
  have hJn_vol (n : ℕ) : volume (J n) ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ n * δ) := by
    have hsub : J n ⊆ Icc (t - (2 : ℝ) ^ (n + 1) * δ) (t - (2 : ℝ) ^ n * δ) ∪
        Icc (t + (2 : ℝ) ^ n * δ) (t + (2 : ℝ) ^ (n + 1) * δ) := fun τ ⟨hlo, hhi⟩ ↦ by
      rcases le_or_gt τ t with hle | hgt
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlo hhi
        exact Or.inl ⟨by linarith, by linarith⟩
      · rw [abs_of_neg (sub_neg.mpr hgt), neg_sub] at hlo hhi
        exact Or.inr ⟨by linarith, by linarith⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    have hnn : 0 ≤ (2 : ℝ) ^ n * δ := by positivity
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by rw [pow_succ]; nlinarith)
      (by rw [pow_succ]; nlinarith)]
    exact ENNReal.ofReal_le_ofReal (by rw [pow_succ]; ring_nf; linarith)
  have hJn_bound (n : ℕ) :
      ∫⁻ τ in J n, ENNReal.ofReal ((|t - τ| ^ (3 / 2 : ℝ))⁻¹) ≤
        ENNReal.ofReal (2 * δ ^ (-(1 / 2 : ℝ)) * ((Real.sqrt 2)⁻¹) ^ n) := by
    calc ∫⁻ τ in J n, ENNReal.ofReal ((|t - τ| ^ (3 / 2 : ℝ))⁻¹)
        ≤ ∫⁻ _ in J n, ENNReal.ofReal ((((2 : ℝ) ^ n * δ) ^ (3 / 2 : ℝ))⁻¹) :=
          setLIntegral_mono' (hJn_meas n) fun τ hτ ↦ ENNReal.ofReal_le_ofReal
            (inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hτ.1 (by norm_num)))
      _ = ENNReal.ofReal ((((2 : ℝ) ^ n * δ) ^ (3 / 2 : ℝ))⁻¹) * volume (J n) := by simp
      _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ n * δ) ^ (3 / 2 : ℝ))⁻¹) *
            ENNReal.ofReal (2 * (2 : ℝ) ^ n * δ) := by gcongr; exact hJn_vol n
      _ = ENNReal.ofReal (2 * δ ^ (-(1 / 2 : ℝ)) * ((Real.sqrt 2)⁻¹) ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          rw [Real.mul_rpow (by positivity) hδ.le, mul_inv]
          have hδ_eq : (δ ^ (3 / 2 : ℝ))⁻¹ * δ = δ ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_neg hδ.le]; nth_rw 2 [← Real.rpow_one δ]
            rw [← Real.rpow_add hδ]; norm_num
          have h2n_eq : (((2 : ℝ) ^ n) ^ (3 / 2 : ℝ))⁻¹ * (2 : ℝ) ^ n = ((Real.sqrt 2)⁻¹) ^ n := by
            rw [← Real.rpow_neg (by positivity), ← Real.rpow_natCast (2 : ℝ) n,
              ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two,
              show (n : ℝ) * -(3 / 2 : ℝ) + (n : ℝ) = (-(1 / 2 : ℝ)) * (n : ℝ) by ring,
              Real.rpow_mul zero_le_two, Real.rpow_natCast, Real.rpow_neg zero_le_two,
              ← Real.sqrt_eq_rpow]
          calc (((2 : ℝ) ^ n) ^ (3 / 2 : ℝ))⁻¹ * (δ ^ (3 / 2 : ℝ))⁻¹ * (2 * (2 : ℝ) ^ n * δ)
              = 2 * ((δ ^ (3 / 2 : ℝ))⁻¹ * δ) *
                  ((((2 : ℝ) ^ n) ^ (3 / 2 : ℝ))⁻¹ * (2 : ℝ) ^ n) := by ring
            _ = 2 * δ ^ (-(1 / 2 : ℝ)) * ((Real.sqrt 2)⁻¹) ^ n := by rw [hδ_eq, h2n_eq]
  have hlt1 : (Real.sqrt 2)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; norm_num)
  have hgeom : (1 - (Real.sqrt 2)⁻¹)⁻¹ ≤ 4 := by
    have hsqrt_ge : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hinv_le : (Real.sqrt 2)⁻¹ ≤ 3 / 4 :=
      (inv_anti₀ (by norm_num) hsqrt_ge).trans_eq (by norm_num)
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  calc ∫⁻ τ in {τ : ℝ | δ ≤ |t - τ|}, ENNReal.ofReal ((|t - τ| ^ (3 / 2 : ℝ))⁻¹)
      ≤ ∫⁻ τ in ⋃ n : ℕ, J n, ENNReal.ofReal ((|t - τ| ^ (3 / 2 : ℝ))⁻¹) :=
        lintegral_mono_set hcover
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (2 * δ ^ (-(1 / 2 : ℝ)) * ((Real.sqrt 2)⁻¹) ^ n) :=
        (lintegral_iUnion_le _ _).trans (tsum_le_tsum hJn_bound)
    _ = ENNReal.ofReal (2 * δ ^ (-(1 / 2 : ℝ)) * (1 - (Real.sqrt 2)⁻¹)⁻¹) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          ((summable_geometric_of_lt_one (by positivity) hlt1).mul_left _),
          tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt1]
    _ ≤ ENNReal.ofReal (8 * δ ^ (-(1 / 2 : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 2 * δ ^ (-(1 / 2 : ℝ)))
        linarith

end DyadicTails

/-! ### 3. Tent-Bubble Test Function and Cellwise `L^2` Coercivity -/

section BubbleTest

/-- Reference-cell tensor-product polynomial evaluation `∑ d, c k i d ξ * s ^ d`. -/
def cellPoly {N_s N_t p_t : ℕ}
    (c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : Fin N_s) (i : Fin N_t) (ξ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  ∑ d : Fin (p_t + 1), c k i d ξ * s ^ (d : ℕ)

theorem cellPoly_def {N_s N_t p_t : ℕ}
    (c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : Fin N_s) (i : Fin N_t) (ξ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    cellPoly c k i ξ s = ∑ d : Fin (p_t + 1), c k i d ξ * s ^ (d : ℕ) := rfl

/-- Cellwise tent-bubble test function supported in the interior collar of each space-time cell. -/
noncomputable def bubbleTestFun {N_s N_t p_t : ℕ} (T : SurfaceTriangulation N_s)
    (h_t : ℝ) (c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × ℝ) : ℝ :=
  ∑ k : Fin N_s, ∑ i : Fin N_t,
    (Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t)).indicator
      (fun t ↦ refTent1D ((t - (i.1 : ℝ) * h_t) / h_t) *
        ∑ d : Fin (p_t + 1),
          T.pushforwardBasis (fun d' ξ ↦ refTriangleBubble ξ * c k i d' ξ) k d z.1 *
            ((t - (i.1 : ℝ) * h_t) / h_t) ^ (d : ℕ)) z.2

theorem bubbleTestFun_def {N_s N_t p_t : ℕ} (T : SurfaceTriangulation N_s)
    (h_t : ℝ) (c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × ℝ) :
    bubbleTestFun T h_t c z =
      ∑ k : Fin N_s, ∑ i : Fin N_t,
        (Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t)).indicator
          (fun t ↦ refTent1D ((t - (i.1 : ℝ) * h_t) / h_t) *
            ∑ d : Fin (p_t + 1),
              T.pushforwardBasis (fun d' ξ ↦ refTriangleBubble ξ * c k i d' ξ) k d z.1 *
                ((t - (i.1 : ℝ) * h_t) / h_t) ^ (d : ℕ)) z.2 := rfl

/-- Continuity of `refTent1D`. -/
theorem continuous_refTent1D : Continuous refTent1D :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun s t ↦ by
    rw [Real.dist_eq, NNReal.coe_one, one_mul]; exact abs_refTent1D_sub_le s t).continuous

/-- Joint continuity of `cellPoly c k i` on `ℝ² × ℝ`. -/
theorem cellPoly_continuous {N_s N_t p_s p_t : ℕ}
    {c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc_poly : ∀ k i d, c k i d ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s)
    (k : Fin N_s) (i : Fin N_t) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ cellPoly c k i p.1 p.2) := by
  have hc_cont (d : Fin (p_t + 1)) : Continuous (c k i d) :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (hc_poly k i d)).1.continuous
  unfold cellPoly; fun_prop

/-- Borel measurability of `bubbleTestFun T h_t c`. -/
theorem measurable_bubbleTestFun {N_s N_t p_s p_t : ℕ} (T : SurfaceTriangulation N_s)
    (h_t : ℝ) {c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc_poly : ∀ k i d, c k i d ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s) :
    Measurable (bubbleTestFun T h_t c) := by
  refine Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun i _ ↦ ?_
  have hc_cont (d : Fin (p_t + 1)) : Continuous (c k i d) :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (hc_poly k i d)).1.continuous
  have hsp (d : Fin (p_t + 1)) : Measurable fun z : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      T.pushforwardBasis (fun d' ξ ↦ refTriangleBubble ξ * c k i d' ξ) k d z.1 :=
    (T.measurable_pushforwardBasis k d
      (continuous_refTriangleBubble.mul (hc_cont d)).continuousOn).comp measurable_fst
  have haff : Continuous fun t : ℝ ↦ (t - (i.1 : ℝ) * h_t) / h_t :=
    (continuous_id.sub continuous_const).div_const h_t
  have htime : Measurable fun z : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      refTent1D ((z.2 - (i.1 : ℝ) * h_t) / h_t) :=
    (continuous_refTent1D.comp haff).measurable.comp measurable_snd
  have hsum : Measurable fun z : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      ∑ d : Fin (p_t + 1),
        T.pushforwardBasis (fun d' ξ ↦ refTriangleBubble ξ * c k i d' ξ) k d z.1 *
          ((z.2 - (i.1 : ℝ) * h_t) / h_t) ^ (d : ℕ) :=
    Finset.measurable_sum _ fun d _ ↦ (hsp d).mul
      (((continuous_pow (d : ℕ)).comp haff).measurable.comp measurable_snd)
  have heq : (fun z : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t)).indicator
        (fun t ↦ refTent1D ((t - (i.1 : ℝ) * h_t) / h_t) *
          ∑ d : Fin (p_t + 1),
            T.pushforwardBasis (fun d' ξ ↦ refTriangleBubble ξ * c k i d' ξ) k d z.1 *
              ((t - (i.1 : ℝ) * h_t) / h_t) ^ (d : ℕ)) z.2) =
      (univ ×ˢ Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t)).indicator
        (fun z ↦ refTent1D ((z.2 - (i.1 : ℝ) * h_t) / h_t) *
          ∑ d : Fin (p_t + 1),
            T.pushforwardBasis (fun d' ξ ↦ refTriangleBubble ξ * c k i d' ξ) k d z.1 *
              ((z.2 - (i.1 : ℝ) * h_t) / h_t) ^ (d : ℕ)) := by
    ext ⟨x, t⟩; by_cases ht : t ∈ Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t)
    · rw [indicator_of_mem ht, indicator_of_mem (mk_mem_prod (mem_univ x) ht)]
    · have hnot : (x, t) ∉ univ ×ˢ Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t) := by
        rw [mem_prod]; exact fun h ↦ ht h.2
      rw [indicator_of_notMem ht, indicator_of_notMem hnot]
  rw [heq]; exact (htime.mul hsum).indicator (MeasurableSet.univ.prod measurableSet_Ico)

/-- On patch `k`, the bubble-weighted pushforward basis from any other patch `k' ≠ k` vanishes
everywhere on `T.chart k '' refTriangle`. -/
theorem pushforwardBasis_bubble_other_eq_zero {N_s N_t p_t : ℕ}
    (T : SurfaceTriangulation N_s)
    (c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ)
    {k k' : Fin N_s} (hne : k' ≠ k) (i : Fin N_t) (d : Fin (p_t + 1))
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ refTriangle) :
    T.pushforwardBasis (fun d' η ↦ refTriangleBubble η * c k' i d' η) k' d (T.chart k ξ) = 0 := by
  by_cases hx : T.chart k ξ ∈ T.chart k' '' refTriangle
  · obtain ⟨η, hη, heq⟩ := hx
    rw [← heq, T.pushforwardBasis_chart_apply _ k' d hη]
    have hnot_in : η ∉ refInnerSquare := fun hin ↦
      Set.disjoint_left.mp (T.patch_interior_disjoint hne)
        ⟨η, refInnerSquare_subset_interior_refTriangle hin, rfl⟩
        ⟨ξ, hξ, heq.symm⟩
    rw [refTriangleBubble_eq_zero_of_notMem_refInnerSquare hnot_in, zero_mul]
  · exact T.pushforwardBasis_of_notMem _ k' d hx

/-- Exact evaluation of `bubbleTestFun T h_t c` on each space-time cell. -/
@[simp]
theorem bubbleTestFun_chart_apply {N_s N_t p_t : ℕ} (T : SurfaceTriangulation N_s)
    {h_t : ℝ} (hh_t : 0 < h_t)
    (c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : Fin N_s) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ refTriangle)
    (i : Fin N_t) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    bubbleTestFun T h_t c (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) =
      refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s := by
  have ht_mem : (i.1 : ℝ) * h_t + h_t * s ∈
      Ico ((i.1 : ℝ) * h_t) (((i.1 + 1 : ℕ) : ℝ) * h_t) := by
    push_cast; exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  rw [bubbleTestFun_def, Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single i]
    · rw [indicator_of_mem ht_mem, add_sub_cancel_left, mul_div_cancel_left₀ s hh_t.ne']
      simp_rw [T.pushforwardBasis_chart_apply _ k _ hξ]
      rw [cellPoly_def, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
    · intro i' _ hi'
      have hnot : (i.1 : ℝ) * h_t + h_t * s ∉
          Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t) :=
        Set.disjoint_left.mp (disjoint_Ico_timeCell hh_t (Fin.val_ne_of_ne hi'.symm)) ht_mem
      rw [indicator_of_notMem hnot]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun i' _ ↦ ?_
    by_cases hmem : (i.1 : ℝ) * h_t + h_t * s ∈
        Ico ((i'.1 : ℝ) * h_t) (((i'.1 + 1 : ℕ) : ℝ) * h_t)
    · rw [indicator_of_mem hmem]
      have hsum0 : (∑ d : Fin (p_t + 1),
          T.pushforwardBasis (fun d' η ↦ refTriangleBubble η * c k' i' d' η) k' d (T.chart k ξ) *
            (((i.1 : ℝ) * h_t + h_t * s - (i'.1 : ℝ) * h_t) / h_t) ^ (d : ℕ)) = 0 :=
        Finset.sum_eq_zero fun d _ ↦ by
          rw [pushforwardBasis_bubble_other_eq_zero T c hk' i' d hξ, zero_mul]
      rw [hsum0, mul_zero]
    · rw [indicator_of_notMem hmem]
  · exact fun h ↦ absurd (Finset.mem_univ k) h

/-- `L^2` contraction: `eSpaceTimeL2NormSq ... (bubbleTestFun T h_t c) ≤ eSpaceTimeL2NormSq ... q`.
-/
theorem eSpaceTimeL2NormSq_bubbleTestFun_le {N_s N_t p_s p_t : ℕ}
    (T : SurfaceTriangulation N_s) {h_t : ℝ} (hh_t : 0 < h_t)
    {q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hq_meas : Measurable q)
    {c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc_poly : ∀ k i d, c k i d ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s)
    (hq_eq : ∀ k i, ∀ ξ ∈ interior refTriangle, ∀ s ∈ Ico (0 : ℝ) 1,
      q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) = cellPoly c k i ξ s) :
    eSpaceTimeL2NormSq T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) (bubbleTestFun T h_t c) ≤
      eSpaceTimeL2NormSq T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) q := by
  rw [eSpaceTimeL2NormSq_def, eSpaceTimeL2NormSq_def,
    lintegral_spaceTime_eq_sum_cells T hh_t
      (g := fun z ↦ ENNReal.ofReal (bubbleTestFun T h_t c z ^ 2))
      (ENNReal.measurable_ofReal.comp ((measurable_bubbleTestFun T h_t hc_poly).pow_const 2)),
    lintegral_spaceTime_eq_sum_cells T hh_t
      (g := fun z ↦ ENNReal.ofReal (q z ^ 2))
      (ENNReal.measurable_ofReal.comp (hq_meas.pow_const 2))]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_right ?_ _
  refine lintegral_mono_ae (ae_interior_refTriangle.mono fun ξ hξ ↦ ?_)
  refine mul_le_mul_right ?_ _
  refine setLIntegral_mono' measurableSet_Ico fun s hs ↦ ?_
  rw [bubbleTestFun_chart_apply T hh_t c k (interior_subset hξ) i hs, hq_eq k i ξ hξ s hs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb : (refTriangleBubble ξ * refTent1D s) ^ 2 ≤ 1 := by
    have h1 : refTriangleBubble ξ * refTent1D s ≤ 1 := by
      have ha := refTriangleBubble_le ξ; have hb' := refTent1D_le s
      have ha0 := refTriangleBubble_nonneg ξ; have hb0 := refTent1D_nonneg s
      nlinarith
    have h0 : 0 ≤ refTriangleBubble ξ * refTent1D s :=
      mul_nonneg (refTriangleBubble_nonneg ξ) (refTent1D_nonneg s)
    nlinarith
  rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hb

private lemma lintegral_ofReal_eq_ofReal_integral_of_cont {α : Type*} [TopologicalSpace α]
    [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs_comp : IsCompact s) (hs_meas : MeasurableSet s) [IsFiniteMeasureOnCompacts μ]
    {f : α → ℝ} (hf : Continuous f) (hnn : ∀ x ∈ s, 0 ≤ f x) :
    ∫⁻ x in s, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (∫ x in s, f x ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (hf.continuousOn.integrableOn_compact hs_comp)
    (ae_restrict_of_forall_mem hs_meas hnn)).symm

/-- **Cellwise tent-bubble `L^2` coercivity estimate**: bounds `eSpaceTimeL2NormSq ... q` by
`(T.jacUpper * C_bub_s * C_bub_t / T.jacLower) * ∫⁻ q * bubbleTestFun`. -/
theorem eSpaceTimeL2NormSq_le_bubbleTestFun_pairing {N_s N_t p_s p_t : ℕ}
    (T : SurfaceTriangulation N_s) {h_t C_bub_s C_bub_t : ℝ} (hh_t : 0 < h_t)
    (hCs : 0 < C_bub_s) (hCt : 0 < C_bub_t)
    {q : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hq : MemSpaceTimePolySpace T N_t h_t p_s p_t q)
    {c : Fin N_s → Fin N_t → Fin (p_t + 1) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc_poly : ∀ k i d, c k i d ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s)
    (hq_eq : ∀ k i, ∀ ξ ∈ interior refTriangle, ∀ s ∈ Ico (0 : ℝ) 1,
      q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) = cellPoly c k i ξ s)
    (hbub_s : ∀ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s,
      ∫ ξ in refTriangle, (p ξ) ^ 2 ≤ C_bub_s * ∫ ξ in refTriangle, refTriangleBubble ξ * (p ξ) ^ 2)
    (hbub_t : ∀ P ∈ Polynomial.degreeLE ℝ p_t,
      ∫ u in Icc (0 : ℝ) 1, (P.eval u) ^ 2 ≤
        C_bub_t * ∫ u in Icc (0 : ℝ) 1, refTent1D u * (P.eval u) ^ 2) :
    eSpaceTimeL2NormSq T.surfaceMeasure (Ico 0 ((N_t : ℝ) * h_t)) q ≤
      ENNReal.ofReal (T.jacUpper * C_bub_s * C_bub_t / T.jacLower) *
        ∫⁻ z, ENNReal.ofReal (q z * bubbleTestFun T h_t c z)
          ∂(T.surfaceMeasure.prod (volume.restrict (Ico 0 ((N_t : ℝ) * h_t)))) := by
  have hv_meas := measurable_bubbleTestFun T h_t hc_poly
  rw [eSpaceTimeL2NormSq_def,
    lintegral_spaceTime_eq_sum_cells T hh_t
      (g := fun z ↦ ENNReal.ofReal (q z ^ 2)) (ENNReal.measurable_ofReal.comp (hq.1.pow_const 2)),
    lintegral_spaceTime_eq_sum_cells T hh_t
      (g := fun z ↦ ENNReal.ofReal (q z * bubbleTestFun T h_t c z))
      (ENNReal.measurable_ofReal.comp (hq.1.mul hv_meas)),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcell_cont := cellPoly_continuous hc_poly k i
  have hcell_sq_cont :
      Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ cellPoly c k i p.1 p.2 ^ 2 :=
    hcell_cont.pow 2
  have hcell_bub_cont : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      refTriangleBubble p.1 * refTent1D p.2 * cellPoly c k i p.1 p.2 ^ 2 :=
    ((continuous_refTriangleBubble.comp continuous_fst).mul
      (continuous_refTent1D.comp continuous_snd)).mul hcell_sq_cont
  have hprod_meas : (volume.restrict refTriangle).prod (volume.restrict (Icc (0 : ℝ) 1)) =
      volume.restrict (refTriangle ×ˢ Icc (0 : ℝ) 1) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have hcell_int_sq : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ cellPoly c k i p.1 p.2 ^ 2)
      ((volume.restrict refTriangle).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [hprod_meas]
    exact hcell_sq_cont.continuousOn.integrableOn_compact (isCompact_refTriangle.prod isCompact_Icc)
  have hcell_int_t : Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ refTent1D p.2 * cellPoly c k i p.1 p.2 ^ 2)
      ((volume.restrict refTriangle).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [hprod_meas]
    have hc : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        refTent1D p.2 * cellPoly c k i p.1 p.2 ^ 2 :=
      (continuous_refTent1D.comp continuous_snd).mul hcell_sq_cont
    exact hc.continuousOn.integrableOn_compact (isCompact_refTriangle.prod isCompact_Icc)
  have hcell_int_bub : Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        refTriangleBubble p.1 * refTent1D p.2 * cellPoly c k i p.1 p.2 ^ 2)
      ((volume.restrict refTriangle).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [hprod_meas]
    exact hcell_bub_cont.continuousOn.integrableOn_compact
      (isCompact_refTriangle.prod isCompact_Icc)
  have hcell_ineq :
      ∫ ξ in refTriangle, ∫ s in Icc (0 : ℝ) 1, cellPoly c k i ξ s ^ 2 ≤
        (C_bub_s * C_bub_t) *
          ∫ ξ in refTriangle, ∫ s in Icc (0 : ℝ) 1,
            refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s ^ 2 := by
    have hstep_t (ξ : EuclideanSpace ℝ (Fin 2)) :
        ∫ s in Icc (0 : ℝ) 1, cellPoly c k i ξ s ^ 2 ≤
          C_bub_t * ∫ s in Icc (0 : ℝ) 1, refTent1D s * cellPoly c k i ξ s ^ 2 := by
      let P : ℝ[X] := ∑ d : Fin (p_t + 1), Polynomial.C (c k i d ξ) * Polynomial.X ^ (d : ℕ)
      have hP_deg : P ∈ Polynomial.degreeLE ℝ p_t :=
        Submodule.sum_mem _ fun d _ ↦ Polynomial.mem_degreeLE.mpr <|
          (Polynomial.degree_C_mul_X_pow_le (d : ℕ) (c k i d ξ)).trans
            (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ d.2))
      have hP_eval (s : ℝ) : P.eval s = cellPoly c k i ξ s := by
        simp [P, cellPoly, Polynomial.eval_finsetSum]
      simpa only [hP_eval] using hbub_t P hP_deg
    have h1 : ∫ ξ in refTriangle, ∫ s in Icc (0 : ℝ) 1, cellPoly c k i ξ s ^ 2 ≤
        C_bub_t * ∫ ξ in refTriangle, ∫ s in Icc (0 : ℝ) 1,
          refTent1D s * cellPoly c k i ξ s ^ 2 := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hcell_int_sq.integral_prod_left
        (hcell_int_t.integral_prod_left.const_mul C_bub_t) measurableSet_refTriangle
        fun ξ _ ↦ hstep_t ξ
    have hstep_s (s : ℝ) :
        ∫ ξ in refTriangle, cellPoly c k i ξ s ^ 2 ≤
          C_bub_s * ∫ ξ in refTriangle, refTriangleBubble ξ * cellPoly c k i ξ s ^ 2 := by
      let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ cellPoly c k i ξ s
      have hp_mem : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p_s := by
        have hp_eq : p = ∑ d : Fin (p_t + 1), (s ^ (d : ℕ)) • c k i d := by
          ext ξ; simp [p, cellPoly, Finset.sum_apply, smul_eq_mul, mul_comm]
        rw [hp_eq]
        exact Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (hc_poly k i d)
      exact hbub_s p hp_mem
    have hfub1 : ∫ ξ in refTriangle, ∫ s in Icc (0 : ℝ) 1, refTent1D s * cellPoly c k i ξ s ^ 2 =
        ∫ s in Icc (0 : ℝ) 1, refTent1D s * ∫ ξ in refTriangle, cellPoly c k i ξ s ^ 2 := by
      rw [integral_integral_swap hcell_int_t]
      exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦
        integral_const_mul (refTent1D s) fun ξ ↦ cellPoly c k i ξ s ^ 2
    have hfub2 : ∫ ξ in refTriangle, ∫ s in Icc (0 : ℝ) 1,
          refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s ^ 2 =
        ∫ s in Icc (0 : ℝ) 1, refTent1D s *
          ∫ ξ in refTriangle, refTriangleBubble ξ * cellPoly c k i ξ s ^ 2 := by
      rw [integral_integral_swap hcell_int_bub]
      refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_refTriangle fun ξ _ ↦ by ring
    have h2 : ∫ s in Icc (0 : ℝ) 1, refTent1D s * ∫ ξ in refTriangle, cellPoly c k i ξ s ^ 2 ≤
        C_bub_s * ∫ s in Icc (0 : ℝ) 1, refTent1D s *
          ∫ ξ in refTriangle, refTriangleBubble ξ * cellPoly c k i ξ s ^ 2 := by
      rw [← integral_const_mul]
      have hi_l : IntegrableOn (fun s ↦ refTent1D s * ∫ ξ in refTriangle, cellPoly c k i ξ s ^ 2)
          (Icc 0 1) volume :=
        hcell_int_t.integral_prod_right.congr <| ae_restrict_of_forall_mem measurableSet_Icc
          fun s _ ↦ integral_const_mul (refTent1D s) fun ξ ↦ cellPoly c k i ξ s ^ 2
      have hi_r : IntegrableOn (fun s ↦ refTent1D s *
          ∫ ξ in refTriangle, refTriangleBubble ξ * cellPoly c k i ξ s ^ 2) (Icc 0 1) volume := by
        refine hcell_int_bub.integral_prod_right.congr
          (ae_restrict_of_forall_mem measurableSet_Icc fun s _ ↦ ?_)
        dsimp only
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_refTriangle fun ξ _ ↦ by ring
      refine setIntegral_mono_on hi_l (hi_r.const_mul C_bub_s) measurableSet_Icc fun s _ ↦ ?_
      calc refTent1D s * ∫ ξ in refTriangle, cellPoly c k i ξ s ^ 2
          ≤ refTent1D s *
              (C_bub_s * ∫ ξ in refTriangle, refTriangleBubble ξ * cellPoly c k i ξ s ^ 2) :=
            mul_le_mul_of_nonneg_left (hstep_s s) (refTent1D_nonneg s)
        _ = C_bub_s *
              (refTent1D s * ∫ ξ in refTriangle, refTriangleBubble ξ * cellPoly c k i ξ s ^ 2) := by
            ring
    calc ∫ ξ in refTriangle, ∫ s in Icc (0 : ℝ) 1, cellPoly c k i ξ s ^ 2
        ≤ C_bub_t *
            ∫ s in Icc (0 : ℝ) 1, refTent1D s * ∫ ξ in refTriangle, cellPoly c k i ξ s ^ 2 := by
          rwa [← hfub1]
      _ ≤ C_bub_t * (C_bub_s * ∫ s in Icc (0 : ℝ) 1, refTent1D s *
            ∫ ξ in refTriangle, refTriangleBubble ξ * cellPoly c k i ξ s ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hCt.le
      _ = (C_bub_s * C_bub_t) * ∫ ξ in refTriangle, ∫ s in Icc (0 : ℝ) 1,
            refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s ^ 2 := by rw [← hfub2]; ring
  have hLHS : ∫⁻ ξ in refTriangle, ENNReal.ofReal (T.jacobian k ξ) *
        ∫⁻ s in Ico (0 : ℝ) 1, ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) ^ 2) ≤
      ENNReal.ofReal (T.jacUpper * T.meshWidth ^ 2) *
        ENNReal.ofReal (∫ ξ in refTriangle, ∫ s in Icc (0 : ℝ) 1, cellPoly c k i ξ s ^ 2) := by
    have hstep1 : ∫⁻ ξ in refTriangle, ENNReal.ofReal (T.jacobian k ξ) *
          ∫⁻ s in Ico (0 : ℝ) 1, ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) ^ 2) ≤
        ∫⁻ ξ in refTriangle, ENNReal.ofReal (T.jacUpper * T.meshWidth ^ 2) *
          ENNReal.ofReal (∫ s in Icc (0 : ℝ) 1, cellPoly c k i ξ s ^ 2) :=
      lintegral_mono_ae (ae_interior_refTriangle.mono fun ξ hξ ↦ by
        refine mul_le_mul'
          (ENNReal.ofReal_le_ofReal (T.jacobian_bounds k ξ (interior_subset hξ)).2) ?_
        have hinner : ∫⁻ s in Ico (0 : ℝ) 1,
              ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) ^ 2) =
            ∫⁻ s in Ico (0 : ℝ) 1, ENNReal.ofReal (cellPoly c k i ξ s ^ 2) :=
          setLIntegral_congr_fun measurableSet_Ico fun s hs ↦ by rw [hq_eq k i ξ hξ s hs]
        have heq_Icc := lintegral_ofReal_eq_ofReal_integral_of_cont (μ := volume)
          (s := Icc (0 : ℝ) 1) isCompact_Icc measurableSet_Icc
          (f := fun s ↦ cellPoly c k i ξ s ^ 2)
          (hcell_sq_cont.comp (continuous_const.prodMk continuous_id)) (fun _ _ ↦ sq_nonneg _)
        rw [hinner, Measure.restrict_congr_set Ico_ae_eq_Icc, heq_Icc])
    refine hstep1.trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hcell_int_sq.integral_prod_left
        (ae_restrict_of_forall_mem measurableSet_refTriangle fun _ _ ↦
          integral_nonneg fun _ ↦ sq_nonneg _)]
  have hRHS : ENNReal.ofReal (T.jacLower * T.meshWidth ^ 2) *
        ENNReal.ofReal (∫ ξ in refTriangle, ∫ s in Icc (0 : ℝ) 1,
          refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s ^ 2) ≤
      ∫⁻ ξ in refTriangle, ENNReal.ofReal (T.jacobian k ξ) *
        ∫⁻ s in Ico (0 : ℝ) 1,
          ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) *
            bubbleTestFun T h_t c (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hcell_int_bub.integral_prod_left
        (ae_restrict_of_forall_mem measurableSet_refTriangle fun _ _ ↦
          integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (refTriangleBubble_nonneg _)
            (refTent1D_nonneg _)) (sq_nonneg _)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (ae_interior_refTriangle.mono fun ξ hξ ↦ ?_)
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (T.jacobian_bounds k ξ (interior_subset hξ)).1) ?_
    have heq_Icc := lintegral_ofReal_eq_ofReal_integral_of_cont (μ := volume)
      (s := Icc (0 : ℝ) 1) isCompact_Icc measurableSet_Icc
      (f := fun s ↦ refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s ^ 2)
      (hcell_bub_cont.comp (continuous_const.prodMk continuous_id)) fun _ _ ↦
        mul_nonneg (mul_nonneg (refTriangleBubble_nonneg _) (refTent1D_nonneg _)) (sq_nonneg _)
    rw [← heq_Icc, ← Measure.restrict_congr_set Ico_ae_eq_Icc]
    refine (setLIntegral_congr_fun measurableSet_Ico fun s hs ↦ ?_).le
    rw [hq_eq k i ξ hξ s hs, bubbleTestFun_chart_apply T hh_t c k (interior_subset hξ) i hs]
    congr 1; ring
  have hJu_nn : 0 ≤ T.jacUpper :=
    le_trans T.jacLower_pos.le (by
      have h0 := T.jacobian_bounds k (WithLp.toLp 2 ![0, 0]) (mem_refTriangle_iff.mpr (by simp))
      exact le_of_mul_le_mul_right (h0.1.trans h0.2) (sq_pos_of_pos T.meshWidth_pos))
  have hJl_pos := T.jacLower_pos
  have hfact : ENNReal.ofReal (T.jacUpper * T.meshWidth ^ 2) * ENNReal.ofReal (C_bub_s * C_bub_t) =
      ENNReal.ofReal (T.jacUpper * C_bub_s * C_bub_t / T.jacLower) *
        ENNReal.ofReal (T.jacLower * T.meshWidth ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hJl_pos.ne']
  calc ENNReal.ofReal h_t * ∫⁻ ξ in refTriangle, ENNReal.ofReal (T.jacobian k ξ) *
          ∫⁻ s in Ico (0 : ℝ) 1, ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) ^ 2)
      ≤ ENNReal.ofReal h_t * (ENNReal.ofReal (T.jacUpper * T.meshWidth ^ 2) *
          ENNReal.ofReal (∫ ξ in refTriangle, ∫ s in Icc (0 : ℝ) 1, cellPoly c k i ξ s ^ 2)) := by
        gcongr
    _ ≤ ENNReal.ofReal h_t * (ENNReal.ofReal (T.jacUpper * T.meshWidth ^ 2) *
          (ENNReal.ofReal (C_bub_s * C_bub_t) *
            ENNReal.ofReal (∫ ξ in refTriangle, ∫ s in Icc (0 : ℝ) 1,
              refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s ^ 2))) := by
        gcongr
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hcell_ineq
    _ = ENNReal.ofReal (T.jacUpper * C_bub_s * C_bub_t / T.jacLower) *
          (ENNReal.ofReal h_t * (ENNReal.ofReal (T.jacLower * T.meshWidth ^ 2) *
            ENNReal.ofReal (∫ ξ in refTriangle, ∫ s in Icc (0 : ℝ) 1,
              refTriangleBubble ξ * refTent1D s * cellPoly c k i ξ s ^ 2))) := by
        rw [← mul_assoc (ENNReal.ofReal (T.jacUpper * T.meshWidth ^ 2)), hfact]; ring
    _ ≤ ENNReal.ofReal (T.jacUpper * C_bub_s * C_bub_t / T.jacLower) *
          (ENNReal.ofReal h_t * ∫⁻ ξ in refTriangle, ENNReal.ofReal (T.jacobian k ξ) *
            ∫⁻ s in Ico (0 : ℝ) 1,
              ENNReal.ofReal (q (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s) *
                bubbleTestFun T h_t c (T.chart k ξ, (i.1 : ℝ) * h_t + h_t * s))) := by gcongr

end BubbleTest

end BoundaryElement
end
