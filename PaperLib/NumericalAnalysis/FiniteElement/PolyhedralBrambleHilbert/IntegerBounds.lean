module

public import PaperLib.NumericalAnalysis.PolyhedralFEM.AveragedTaylor

import PaperLib.NumericalAnalysis.PolyhedralFEM.TraceInverse

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply

/-!
# Mesh-Uniform Integer-Order Polyhedral Bramble--Hilbert Bounds

Establishes mesh-uniform integer-order approximation estimates for the ball-averaged Taylor
polynomial `ballAvgTaylorPoly` and the cellwise $L^2(K)$ orthogonal polynomial projection
`PolyhedralMesh.cellL2Proj` on shape-regular conforming polyhedral meshes under standard Lean
axioms. Unlike per-mesh formulations that introduce the polyhedral mesh `M` before the approximation
constant, all constants here depend only on the spatial dimension `d`, shape-regularity parameter
`ρ`, polynomial degree `k` or `m`, and Sobolev order `r`, uniformly over all domains `Ω` and
conforming polyhedral meshes `M : PolyhedralMesh d Ω`.

## Main results

* `PaperLib.NumericalAnalysis.FiniteElement.exists_ballAvgTaylorPoly_l2_bound`: mesh-uniform
  $L^2(K)$ remainder bound for `ballAvgTaylorPoly` at order `k + 1`.
* `PaperLib.NumericalAnalysis.FiniteElement.exists_fderiv_ballAvgTaylorPoly_l2_bound`:
  mesh-uniform $H^1(K)$ seminorm remainder bound for `ballAvgTaylorPoly` at order `k + 1`.
* `PaperLib.NumericalAnalysis.FiniteElement.cellL2Proj_h1_trace_of_poly_bounds`: mesh-uniform
  reduction of the cell $L^2(K)$, $H^1(K)$, and face $L^2(e)$ trace errors of `cellL2Proj` to
  an arbitrary degree-`m` polynomial approximant `P`.
* `PaperLib.NumericalAnalysis.FiniteElement.exists_cellL2Proj_integer_bound`: mesh-uniform
  integer-order polyhedral Bramble--Hilbert $L^2(K)$, $H^1(K)$, and face trace error estimates
  for `1 ≤ r ≤ m + 1`.

## References

* [V. I. Bogachev, *Measure Theory, Vol. I*][bogachev2007] (2007), Springer-Verlag, Berlin,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [L. C. Evans and R. F. Gariepy, *Measure theory and fine properties of
  functions*][lawrenceronald2025] (2025), CRC Press, Boca Raton, FL, doi:10.1201/9781003583004, ISBN
  978-1-032-94644-3, Zbl 1569.28001.

## Tags

finite element, Bramble-Hilbert, averaged Taylor polynomial, polyhedral mesh, trace inequality
-/

public section

noncomputable section

namespace PaperLib.NumericalAnalysis.FiniteElement

open Bornology Filter MeasureTheory Metric Module NumericalAnalysis.PolyhedralFEM Set TauCeti
  TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

private lemma continuous_iteratedFDeriv_apply {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {j : ℕ} (hu : ContDiff ℝ j u) {α : Type*} [TopologicalSpace α]
    {f : α → EuclideanSpace ℝ (Fin d)} (hf : Continuous f)
    {g : α → Fin j → EuclideanSpace ℝ (Fin d)} (hg : Continuous g) :
    Continuous fun a ↦ iteratedFDeriv ℝ j u (f a) (g a) := by
  classical
  have hun : Continuous fun fx :
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin d)) ℝ ×
        (Fin j → EuclideanSpace ℝ (Fin d)) ↦ fx.1 fx.2 :=
    continuous_iff_continuousAt.mpr fun fa ↦
      (ContinuousMultilinearMap.hasStrictFDerivAt_uncurry fa).continuousAt
  exact hun.comp (((hu.continuous_iteratedFDeriv le_rfl).comp hf).prodMk hg)

private def taylorRemKernel {d : ℕ} (k : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y)) (fun _ : Fin (k + 1) ↦ x - y)

private lemma continuous_taylorRemKernel {d : ℕ} (k : ℕ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (k + 1) u) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
      taylorRemKernel k u p.1 p.2.1 p.2.2 :=
  continuous_iteratedFDeriv_apply hu (by fun_prop)
    (continuous_pi fun _ ↦ continuous_fst.sub (continuous_fst.comp continuous_snd))

private lemma integrable_iteratedFDeriv_affine_prod {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω) (K : M.Cell)
    (xK : EuclideanSpace ℝ (Fin d)) (rB : ℝ) (k : ℕ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (k + 1) u) (τ : ℝ) :
    Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ ^ 2)
      ((volume.restrict (M.cell K)).prod (volume.restrict (Metric.ball xK rB))) := by
  have hcont : Continuous fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ ^ 2 :=
    ((hu.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)).norm.pow 2
  rw [Measure.prod_restrict]
  exact (hcont.continuousOn.integrableOn_compact
    ((M.isCompact_closure_cell K).prod (isCompact_closedBall xK rB))).mono_set
    (Set.prod_mono subset_closure ball_subset_closedBall)

private lemma setIntegral_taylorRemKernel_sq_le {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω) (K : M.Cell)
    {xK : EuclideanSpace ℝ (Fin d)} {rB : ℝ}
    (hball : Metric.ball xK rB ⊆ M.cell K) (k : ℕ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (k + 1) u) (τ : ℝ) :
    ∫ x in M.cell K, ∫ y in Metric.ball xK rB, (taylorRemKernel k u x y τ) ^ 2 ≤
      M.cellDiam K ^ (2 * (k + 1)) *
        ∫ x in M.cell K, ∫ y in Metric.ball xK rB,
          ‖iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y))‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let B := Metric.ball xK rB
  let hK := M.cellDiam K
  have hcont_xy : Continuous fun q : E × E ↦ (taylorRemKernel k u q.1 q.2 τ) ^ 2 :=
    ((continuous_taylorRemKernel k hu).comp (continuous_fst.prodMk
      (continuous_snd.prodMk (continuous_const (y := τ))))).pow 2
  have hint1 : Integrable (fun q : E × E ↦ (taylorRemKernel k u q.1 q.2 τ) ^ 2)
      ((volume.restrict (M.cell K)).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact (hcont_xy.continuousOn.integrableOn_compact
      ((M.isCompact_closure_cell K).prod (isCompact_closedBall xK rB))).mono_set
      (Set.prod_mono subset_closure ball_subset_closedBall)
  have hint2 : Integrable
      (fun q : E × E ↦
        hK ^ (2 * (k + 1)) * ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ ^ 2)
      ((volume.restrict (M.cell K)).prod (volume.restrict B)) :=
    (integrable_iteratedFDeriv_affine_prod M K xK rB k hu τ).const_mul _
  rw [← MeasureTheory.integral_prod _ hint1]
  have hmono :
      ∫ q : E × E, (taylorRemKernel k u q.1 q.2 τ) ^ 2
          ∂(volume.restrict (M.cell K)).prod (volume.restrict B) ≤
        ∫ q : E × E,
          hK ^ (2 * (k + 1)) * ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ ^ 2
            ∂(volume.restrict (M.cell K)).prod (volume.restrict B) := by
    refine integral_mono_ae hint1 hint2 ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_mem ((M.measurableSet_cell K).prod measurableSet_ball)).mono fun q hq ↦ ?_
    have hdist : ‖q.1 - q.2‖ ≤ hK := by
      simpa only [dist_eq_norm] using
        M.dist_le_cellDiam_of_mem_closure (subset_closure hq.1) (subset_closure (hball hq.2))
    have hnorm : |taylorRemKernel k u q.1 q.2 τ| ≤
        ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ * hK ^ (k + 1) := by
      calc |taylorRemKernel k u q.1 q.2 τ|
          ≤ ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ *
              ∏ _ : Fin (k + 1), ‖q.1 - q.2‖ := by
            simpa only [taylorRemKernel, Real.norm_eq_abs] using
              ContinuousMultilinearMap.le_opNorm
                (iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2)))
                (fun _ : Fin (k + 1) ↦ q.1 - q.2)
        _ = ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ * ‖q.1 - q.2‖ ^ (k + 1) := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ * hK ^ (k + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist _) (norm_nonneg _)
    calc (taylorRemKernel k u q.1 q.2 τ) ^ 2
        = |taylorRemKernel k u q.1 q.2 τ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ * hK ^ (k + 1)) ^ 2 := by
          gcongr
      _ = hK ^ (2 * (k + 1)) * ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2]; ring
  rw [MeasureTheory.integral_prod _ hint2] at hmono
  calc ∫ q : E × E, (taylorRemKernel k u q.1 q.2 τ) ^ 2
          ∂(volume.restrict (M.cell K)).prod (volume.restrict B)
      ≤ ∫ x in M.cell K, ∫ y in B,
          hK ^ (2 * (k + 1)) * ‖iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y))‖ ^ 2 := hmono
    _ = hK ^ (2 * (k + 1)) *
          ∫ x in M.cell K, ∫ y in B, ‖iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y))‖ ^ 2 := by
        have hinner : ∀ x : E,
            (∫ y in B,
              hK ^ (2 * (k + 1)) * ‖iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y))‖ ^ 2) =
            hK ^ (2 * (k + 1)) *
              ∫ y in B, ‖iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y))‖ ^ 2 := fun _ ↦
          integral_const_mul _ _
        simp_rw [hinner]
        exact integral_const_mul _ _

private lemma setIntegral_Ioo_split_half (g : ℝ → ℝ) (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1)) :
    ∫ τ in Set.Ioo (0 : ℝ) 1, g τ =
      (∫ τ in Set.Ioo (0 : ℝ) (1 / 2), g τ) + (∫ τ in Set.Ioo (1 / 2 : ℝ) 1, g τ) := by
  have hset : Set.Ioo (0 : ℝ) 1 =ᵐ[volume]
      Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton (1 / 2 : ℝ)),
      measure_mono_null (fun x hx ↦ ?_) measure_empty⟩
    · simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union] at hx
      rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
      · exact False.elim (hx.2 (Or.inl ⟨hx.1.1, hlt⟩))
      · rfl
      · exact False.elim (hx.2 (Or.inr ⟨hgt, hx.1.2⟩))
    · simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo] at hx
      rcases hx.1 with h | h
      · exact False.elim (hx.2 ⟨h.1, by linarith [h.2]⟩)
      · exact False.elim (hx.2 ⟨by linarith [h.1], h.2⟩)
  rw [setIntegral_congr_set hset]
  exact setIntegral_union (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1])
    measurableSet_Ioo (hg.mono_set (Set.Ioo_subset_Ioo_right (by norm_num)))
    (hg.mono_set (Set.Ioo_subset_Ioo_left (by norm_num)))

/-- Mesh-uniform $L^2(K)$ approximation error bound for the ball-averaged Taylor polynomial
`ballAvgTaylorPoly` of degree `k` on any cell `K` containing an inscribed Euclidean ball
`Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K` (`ρ > 0`), with constant `C_rem > 0`
independent of `Ω` and `M`. -/
theorem exists_ballAvgTaylorPoly_l2_bound (d : ℕ) [NeZero d] {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    ∃ C_rem > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)
      (K : M.Cell) (xK : EuclideanSpace ℝ (Fin d)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (k + 1) u →
        ∫ x in M.cell K, (u x - ballAvgTaylorPoly k xK (ρ * M.cellDiam K) u x) ^ 2 ≤
          C_rem * M.cellDiam K ^ (2 * (k + 1)) *
            ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2 := by
  refine ⟨((k.factorial : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ d * (ρ⁻¹ ^ d + 1), by positivity,
    fun {Ω} M K xK hball u hu ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let rB := ρ * hK
  have hrB : 0 < rB := mul_pos hρ hhK
  let B := Metric.ball xK rB
  have hB_pos : 0 < volume.real B := by
    rw [Measure.real_def, ENNReal.toReal_pos_iff]
    exact ⟨Metric.measure_ball_pos volume xK hrB, measure_ball_lt_top (x := xK) (r := rB)⟩
  have hK_meas : MeasurableSet (M.cell K) := M.measurableSet_cell K
  let J := ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2
  have hJ_nn : 0 ≤ J := setIntegral_nonneg hK_meas fun _ _ ↦ sq_nonneg _
  have hJ_int : IntegrableOn (fun z : E ↦ ‖iteratedFDeriv ℝ (k + 1) u z‖ ^ 2) (M.cell K) :=
    M.integrableOn_cell_of_continuous K ((hu.continuous_iteratedFDeriv le_rfl).norm.pow 2)
  let I_τ : ℝ → ℝ := fun τ ↦
    ∫ x in M.cell K, ∫ y in B, ‖iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y))‖ ^ 2
  -- Step 1: integrability of `I_τ` on `(0, 1)`.
  have hI_int : IntegrableOn I_τ (Set.Ioo (0 : ℝ) 1) := by
    have hcont_tri : Continuous fun p : ℝ × E × E ↦
        ‖iteratedFDeriv ℝ (k + 1) u (p.2.2 + p.1 • (p.2.1 - p.2.2))‖ ^ 2 :=
      ((hu.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)).norm.pow 2
    have h3 : Integrable
        (fun p : ℝ × E × E ↦ ‖iteratedFDeriv ℝ (k + 1) u (p.2.2 + p.1 • (p.2.1 - p.2.2))‖ ^ 2)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
          ((volume.restrict (M.cell K)).prod (volume.restrict B))) := by
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact (hcont_tri.continuousOn.integrableOn_compact
        (isCompact_Icc.prod
          ((M.isCompact_closure_cell K).prod (isCompact_closedBall xK rB)))).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self
          (Set.prod_mono subset_closure ball_subset_closedBall))
    have hswap_I : I_τ = fun τ : ℝ ↦
        ∫ q : E × E, ‖iteratedFDeriv ℝ (k + 1) u (q.2 + τ • (q.1 - q.2))‖ ^ 2
          ∂(volume.restrict (M.cell K)).prod (volume.restrict B) := by
      ext τ
      exact (MeasureTheory.integral_prod _
        (integrable_iteratedFDeriv_affine_prod M K xK rB k hu τ)).symm
    change Integrable I_τ (volume.restrict (Set.Ioo (0 : ℝ) 1))
    rw [hswap_I]
    exact h3.integral_prod_left
  -- Step 2: affine change-of-variables bounds on `(0, 1 / 2)` and `(1 / 2, 1)`.
  have h_half1 : ∀ τ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      I_τ τ ≤ (2 : ℝ) ^ d * volume.real (M.cell K) * J := by
    intro τ hτ
    have hprod_xy := integrable_iteratedFDeriv_affine_prod M K xK rB k hu τ
    have hK_ne_top : volume (M.cell K) ≠ ⊤ :=
      ((measure_mono subset_closure).trans_lt (M.isCompact_closure_cell K).measure_lt_top).ne
    calc I_τ τ
        ≤ ∫ _x in M.cell K, (2 : ℝ) ^ d * J :=
          setIntegral_mono_on hprod_xy.integral_prod_left (integrableOn_const (hs := hK_ne_top))
            hK_meas fun x hx ↦
              M.setIntegral_ball_comp_affine_le hball hx hτ.1 hτ.2 (fun _ ↦ sq_nonneg _) hJ_int
      _ = (2 : ℝ) ^ d * volume.real (M.cell K) * J := by
          rw [setIntegral_const, smul_eq_mul]; ring
  have h_half2 : ∀ τ ∈ Set.Ioo (1 / 2 : ℝ) 1,
      I_τ τ ≤ (2 : ℝ) ^ d * volume.real B * J := by
    intro τ hτ
    have hint_xy := integrable_iteratedFDeriv_affine_prod M K xK rB k hu τ
    dsimp only [I_τ]
    rw [MeasureTheory.integral_integral_swap
      (f := fun (x y : E) ↦ ‖iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y))‖ ^ 2) hint_xy]
    have hpow_le : τ⁻¹ ^ d ≤ (2 : ℝ) ^ d :=
      pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hτ.1]))
        ((inv_le_comm₀ (by linarith [hτ.1]) zero_lt_two).mpr (by linarith [hτ.1])) d
    calc ∫ y in B, ∫ x in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y))‖ ^ 2
        ≤ ∫ _y in B, (2 : ℝ) ^ d * J :=
          setIntegral_mono_on hint_xy.integral_prod_right
            (integrableOn_const (hs := (measure_ball_lt_top (x := xK) (r := rB)).ne))
            measurableSet_ball fun y hy ↦
              (M.setIntegral_cell_comp_affine_le hball hy (by linarith [hτ.1]) hτ.2
                (fun _ ↦ sq_nonneg _) hJ_int).trans (mul_le_mul_of_nonneg_right hpow_le hJ_nn)
      _ = (2 : ℝ) ^ d * volume.real B * J := by
          rw [setIntegral_const, smul_eq_mul]; ring
  have hint_half1 : ∫ τ in Set.Ioo (0 : ℝ) (1 / 2), I_τ τ ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ d * volume.real (M.cell K) * J) := by
    calc ∫ τ in Set.Ioo (0 : ℝ) (1 / 2), I_τ τ
        ≤ ∫ _τ in Set.Ioo (0 : ℝ) (1 / 2), (2 : ℝ) ^ d * volume.real (M.cell K) * J :=
          setIntegral_mono_on (hI_int.mono_set (Set.Ioo_subset_Ioo_right (by norm_num)))
            (integrableOn_const (hs := by simp)) measurableSet_Ioo h_half1
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ d * volume.real (M.cell K) * J) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo]; norm_num
  have hint_half2 : ∫ τ in Set.Ioo (1 / 2 : ℝ) 1, I_τ τ ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ d * volume.real B * J) := by
    calc ∫ τ in Set.Ioo (1 / 2 : ℝ) 1, I_τ τ
        ≤ ∫ _τ in Set.Ioo (1 / 2 : ℝ) 1, (2 : ℝ) ^ d * volume.real B * J :=
          setIntegral_mono_on (hI_int.mono_set (Set.Ioo_subset_Ioo_left (by norm_num)))
            (integrableOn_const (hs := by simp)) measurableSet_Ioo h_half2
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ d * volume.real B * J) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo]; norm_num
  -- Step 3: combine with the integral remainder kernel bound and ball-volume ratio.
  have hmain := M.ballAvgTaylorPoly_rem_l2_le_of_kernel_bound k k K xK hrB hu
    (taylorRemKernel k u) (continuous_taylorRemKernel k hu)
    (fun x ↦ by
      have h := sub_ballAvgTaylorPoly_eq_integral (xK := xK) hrB hu x
      simpa only [taylorRemKernel] using h)
    (hI_int.const_mul _) fun τ _ ↦ setIntegral_taylorRemKernel_sq_le M K hball k hu τ
  rw [integral_const_mul] at hmain
  have hvol_ratio : (volume.real B)⁻¹ * volume.real (M.cell K) ≤ ρ⁻¹ ^ d := by
    have hK_le := M.cell_volume_real_le hρ hball
    have hB_eq : volume.real B =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * rB ^ d := by
      dsimp only [B]
      rw [Measure.real_def, Measure.addHaar_ball volume xK hrB.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin,
        ← Measure.real_def, mul_comm]
    have hω_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
    calc (volume.real B)⁻¹ * volume.real (M.cell K)
        ≤ (volume.real B)⁻¹ *
            (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * hK ^ d) := by gcongr
      _ = ρ⁻¹ ^ d := by
          rw [hB_eq]; dsimp only [rB]; rw [mul_pow, inv_pow]
          field_simp [hω_pos.ne', hρ.ne', hhK.ne']
  have h1 : ((k.factorial : ℝ)⁻¹) ^ 2 * (volume.real B)⁻¹ *
      (hK ^ (2 * (k + 1)) *
        ((1 / 2 : ℝ) * ((2 : ℝ) ^ d * volume.real (M.cell K) * J) +
          (1 / 2 : ℝ) * ((2 : ℝ) ^ d * volume.real B * J))) =
      ((k.factorial : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ d *
        ((1 / 2 : ℝ) * ((volume.real B)⁻¹ * volume.real (M.cell K)) + (1 / 2 : ℝ)) *
        hK ^ (2 * (k + 1)) * J := by
    field_simp [hB_pos.ne']
  have h2 : (1 / 2 : ℝ) * ((volume.real B)⁻¹ * volume.real (M.cell K)) + (1 / 2 : ℝ) ≤
      ρ⁻¹ ^ d + 1 := by
    nlinarith [hvol_ratio, pow_nonneg (inv_nonneg.mpr hρ.le) d]
  have hI_tot : ∫ τ in Set.Ioo (0 : ℝ) 1, I_τ τ ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ d * volume.real (M.cell K) * J) +
        (1 / 2 : ℝ) * ((2 : ℝ) ^ d * volume.real B * J) := by
    rw [setIntegral_Ioo_split_half I_τ hI_int]
    exact add_le_add hint_half1 hint_half2
  exact hmain.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hI_tot (pow_nonneg hhK.le _)) (by positivity)).trans
    (by rw [h1]; gcongr))

private lemma opNorm_sq_le_sum_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (L : E →L[ℝ] ℝ) :
    ‖L‖ ^ 2 ≤ ∑ i : Fin n, (L (b i)) ^ 2 := by
  have hL_norm : ‖L‖ ≤ Real.sqrt (∑ i : Fin n, (L (b i)) ^ 2) := by
    rw [ContinuousLinearMap.opNorm_le_iff (Real.sqrt_nonneg _)]
    intro v
    have hLv : L v = ∑ i : Fin n, ⟪b i, v⟫ * L (b i) := by
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, b.repr_apply_apply]
    rw [hLv, Real.norm_eq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i ↦ ⟪b i, v⟫) (fun i ↦ L (b i))
    have hv_sq : ∑ i : Fin n, ⟪b i, v⟫ ^ 2 = ‖v‖ ^ 2 := by
      simp_rw [← b.repr_apply_apply]
      have h1 := b.repr.norm_map v
      rw [EuclideanSpace.norm_eq] at h1
      have h2 := congrArg (fun t ↦ t ^ 2) h1
      dsimp only at h2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
      simpa only [Real.norm_eq_abs, sq_abs] using h2
    rw [hv_sq] at hcs
    have habs_sq : |∑ i : Fin n, ⟪b i, v⟫ * L (b i)| ^ 2 ≤
        (Real.sqrt (∑ i : Fin n, (L (b i)) ^ 2) * ‖v‖) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_comm]
      exact hcs
    nlinarith [abs_nonneg (∑ i : Fin n, ⟪b i, v⟫ * L (b i)),
      mul_nonneg (Real.sqrt_nonneg (∑ i : Fin n, (L (b i)) ^ 2)) (norm_nonneg v)]
  calc ‖L‖ ^ 2
      ≤ (Real.sqrt (∑ i : Fin n, (L (b i)) ^ 2)) ^ 2 := by gcongr
    _ = ∑ i : Fin n, (L (b i)) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Mesh-uniform $H^1(K)$ seminorm approximation error bound for the ball-averaged Taylor polynomial
`ballAvgTaylorPoly` of degree `k` on any cell `K` containing an inscribed Euclidean ball
`Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K` (`ρ > 0`), with constant `C_dir > 0`
independent of `Ω` and `M`. -/
theorem exists_fderiv_ballAvgTaylorPoly_l2_bound (d : ℕ) [NeZero d] {ρ : ℝ} (hρ : 0 < ρ)
    (k : ℕ) :
    ∃ C_dir > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)
      (K : M.Cell) (xK : EuclideanSpace ℝ (Fin d)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (k + 1) u →
        M.cellDiam K ^ 2 *
          ∫ x in M.cell K,
            ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly k xK (ρ * M.cellDiam K) u z) x‖ ^ 2 ≤
          C_dir * M.cellDiam K ^ (2 * (k + 1)) *
            ∫ x in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u x‖ ^ 2 := by
  cases k with
  | zero =>
    refine ⟨1, zero_lt_one, fun {Ω} M K xK _ u hu ↦ ?_⟩
    have hfd_eq : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly 0 xK (ρ * M.cellDiam K) u z) x‖ ^ 2 =
          ‖iteratedFDeriv ℝ 1 u x‖ ^ 2 := fun x ↦ by
      have hdiff_p :=
        (_root_.FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (ballAvgTaylorPoly_mem_polyFunSubmodule 0 xK (ρ * M.cellDiam K)
            (hu.of_le (by exact_mod_cast Nat.zero_le 1)))).1 x
      change ‖fderiv ℝ (u - ballAvgTaylorPoly 0 xK (ρ * M.cellDiam K) u) x‖ ^ 2 = _
      rw [fderiv_sub (hu.differentiable one_ne_zero x) hdiff_p, fderiv_ballAvgTaylorPoly_zero,
        sub_zero, norm_iteratedFDeriv_one]
    simp_rw [hfd_eq]
    simp only [Nat.zero_add, mul_one, one_mul, le_refl]
  | succ k' =>
    obtain ⟨C_rem', hC_rem', hrem_bound'⟩ := exists_ballAvgTaylorPoly_l2_bound d hρ k'
    refine ⟨(d : ℝ) * C_rem' + 1, by positivity, fun {Ω} M K xK hball u hu ↦ ?_⟩
    let E := EuclideanSpace ℝ (Fin d)
    let hK := M.cellDiam K
    let b := (stdOrthonormalBasis ℝ E).reindex (finCongr finrank_euclideanSpace_fin)
    have hP_mem : ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u ∈
        Module.polyFunSubmodule E (k' + 1) :=
      ballAvgTaylorPoly_mem_polyFunSubmodule (k' + 1) xK (ρ * hK)
        (hu.of_le (by exact_mod_cast Nat.le_succ (k' + 1)))
    have hP_diff :=
      _root_.FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hP_mem
    have hu_diff : Differentiable ℝ u :=
      hu.differentiable (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    -- Step 1: bound operator norm squared via directional derivatives along `b`.
    have h_op_le : ∀ x : E,
        ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u z) x‖ ^ 2 ≤
          ∑ i : Fin d,
            (fderiv ℝ u x (b i) -
              ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 := by
      intro x
      let L := fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u z) x
      have hL_apply : ∀ i : Fin d,
          L (b i) = fderiv ℝ u x (b i) -
            ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x := by
        intro i
        change fderiv ℝ (u - ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u) x (b i) = _
        rw [fderiv_sub (hu_diff x) (hP_diff.1 x), sub_apply,
          fderiv_ballAvgTaylorPoly_succ k' xK (ρ * hK)
            (hu.of_le (by exact_mod_cast Nat.le_succ (k' + 1))) x (b i)]
      simpa only [hL_apply] using opNorm_sq_le_sum_orthonormalBasis b L
    -- Step 2: integrability and termwise remainder bounds for directional derivatives.
    have hvi_cd : ∀ i : Fin d, ContDiff ℝ (k' + 1) (fun z : E ↦ fderiv ℝ u z (b i)) := fun i ↦
      (hu.fderiv_right le_rfl).clm_apply contDiff_const
    have hsum_int : ∀ i : Fin d,
        IntegrableOn
          (fun x : E ↦
            (fderiv ℝ u x (b i) -
              ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2)
          (M.cell K) := fun i ↦
      M.integrableOn_cell_of_continuous K
        (((hvi_cd i).continuous.sub
          (_root_.FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
            (ballAvgTaylorPoly_mem_polyFunSubmodule k' xK (ρ * hK)
              ((hvi_cd i).of_le (by exact_mod_cast Nat.le_succ k')))).1.continuous).pow 2)
    have hlhs_int : IntegrableOn
        (fun x : E ↦ ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u z) x‖ ^ 2)
        (M.cell K) := by
      have hfd_eq : ∀ x : E,
          fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u z) x =
            fderiv ℝ u x - fderiv ℝ (ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u) x := fun x ↦
        fderiv_sub (hu_diff x) (hP_diff.1 x)
      simp_rw [hfd_eq]
      exact M.integrableOn_cell_of_continuous K
        (((hu.fderiv_right le_rfl).continuous.sub hP_diff.2).norm.pow 2)
    have hmin : minSmoothness ℝ (k' + 1 + 1) ≤ (k' + 1 + 1 : ℕ) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      norm_cast
    have hterm_le : ∀ i : Fin d,
        ∫ x in M.cell K,
          (fderiv ℝ u x (b i) -
            ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 ≤
          C_rem' * hK ^ (2 * (k' + 1)) *
            ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2 := by
      intro i
      have h1 := hrem_bound' M K xK hball (fun z : E ↦ fderiv ℝ u z (b i)) (hvi_cd i)
      have h2 : ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1) (fun w ↦ fderiv ℝ u w (b i)) z‖ ^ 2 ≤
          ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2 := by
        refine setIntegral_mono_on
          (M.integrableOn_cell_of_continuous K
            (((hvi_cd i).continuous_iteratedFDeriv le_rfl).norm.pow 2))
          (M.integrableOn_cell_of_continuous K ((hu.continuous_iteratedFDeriv le_rfl).norm.pow 2))
          (M.measurableSet_cell K) fun z _ ↦ ?_
        have hnorm_le := hu.norm_iteratedFDeriv_fderiv_apply_le hmin (b i) z
        rw [b.orthonormal.1 i, mul_one] at hnorm_le
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      exact h1.trans (mul_le_mul_of_nonneg_left h2
        (mul_nonneg hC_rem'.le (pow_nonneg (M.cellDiam_pos K).le _)))
    have hpow_eq : hK ^ 2 * hK ^ (2 * (k' + 1)) = hK ^ (2 * (k' + 1 + 1)) := by
      rw [← pow_add]; congr 1; omega
    have hsum_all : IntegrableOn
        (fun x : E ↦ ∑ i : Fin d,
          (fderiv ℝ u x (b i) -
            ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2)
        (M.cell K) :=
      MeasureTheory.integrable_finsetSum _ fun i _ ↦ hsum_int i
    -- Step 3: assemble the directional estimates across all `d` basis directions.
    calc hK ^ 2 *
          ∫ x in M.cell K,
            ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u z) x‖ ^ 2
        ≤ hK ^ 2 *
            ∫ x in M.cell K,
              ∑ i : Fin d,
                (fderiv ℝ u x (b i) -
                  ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hlhs_int hsum_all (M.measurableSet_cell K) fun x _ ↦ h_op_le x)
            (sq_nonneg hK)
      _ = hK ^ 2 *
            ∑ i : Fin d,
              ∫ x in M.cell K,
                (fderiv ℝ u x (b i) -
                  ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 := by
          rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hsum_int i]
      _ ≤ hK ^ 2 *
            ∑ _i : Fin d,
              (C_rem' * hK ^ (2 * (k' + 1)) *
                ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2) := by
          gcongr with i _; exact hterm_le i
      _ = ((d : ℝ) * C_rem') * hK ^ (2 * (k' + 1 + 1)) *
            ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          calc hK ^ 2 * ((d : ℝ) * (C_rem' * hK ^ (2 * (k' + 1)) *
                ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2))
              = ((d : ℝ) * C_rem') * (hK ^ 2 * hK ^ (2 * (k' + 1))) *
                  ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2 := by ring
            _ = ((d : ℝ) * C_rem') * hK ^ (2 * (k' + 1 + 1)) *
                  ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2 := by rw [hpow_eq]
      _ ≤ ((d : ℝ) * C_rem' + 1) * hK ^ (2 * (k' + 1 + 1)) *
            ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2 := by
          have hJ_nn : 0 ≤ ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2 :=
            setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ sq_nonneg _
          nlinarith [pow_nonneg (M.cellDiam_pos K).le (2 * (k' + 1 + 1))]

private lemma integrableOn_cell_fderiv_sub_sq {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω) (K : M.Cell)
    {u P : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u)
    (hP_diff : Differentiable ℝ P) (hP_cont : Continuous (fderiv ℝ P)) :
    IntegrableOn (fun x ↦ ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2) (M.cell K) := by
  have hu_diff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hu_fderiv_cont : Continuous (fderiv ℝ u) :=
    (hu.fderiv_right (n := 1) (m := 0) (by simp only [zero_add, le_refl])).continuous
  have hfn : (fun x ↦ ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2) =
      fun x ↦ ‖fderiv ℝ u x - fderiv ℝ P x‖ ^ 2 := by
    ext x
    exact congrArg (‖·‖ ^ 2) (fderiv_sub (hu_diff x) (hP_diff x))
  rw [hfn]
  exact M.integrableOn_cell_of_continuous K ((hu_fderiv_cont.sub hP_cont).norm.pow 2)

/-- Mesh-uniform projection reduction: given any polynomial `P ∈ Module.polyFunSubmodule _ m`
approximating `u ∈ C¹(ℝ^d)` in the scaled `L²(K) + h_K^2 H¹(K)` norm with bound `B_tot ≥ 0`,
the cellwise `L²(K)` orthogonal polynomial projection `M.cellL2Proj m K u` satisfies the same
`L²(K) + h_K^2 H¹(K)` estimate and the face `L²(e)` trace estimate up to a constant `C_proj > 0`
independent of `Ω` and `M`. -/
theorem cellL2Proj_h1_trace_of_poly_bounds (d : ℕ) [NeZero d] {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∃ C_proj > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)
      (K : M.Cell) (xK : EuclideanSpace ℝ (Fin d)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ e ∈ M.cellFaces K,
      ∀ (u P : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 u →
        P ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m →
        ∀ {B_tot : ℝ}, 0 ≤ B_tot →
          (∫ x in M.cell K, (u x - P x) ^ 2) +
            M.cellDiam K ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2 ≤ B_tot →
          ((∫ x in M.cell K, (u x - (M.cellL2Proj m K u).1 x) ^ 2) +
            M.cellDiam K ^ 2 *
              ∫ x in M.cell K,
                ‖fderiv ℝ (fun z ↦ u z - (M.cellL2Proj m K u).1 z) x‖ ^ 2 ≤
            C_proj * B_tot) ∧
          (∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[d - 1] ≤
            C_proj * (M.cellDiam K)⁻¹ * B_tot) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨C_grad, hC_grad, hgrad_bound⟩ :=
    PolyhedralMesh.setIntegral_cell_fderiv_norm_sq_le_of_mem_polyFunSubmodule d hd_pos hρ m
  let C_h1 : ℝ := 3 + 8 * C_grad
  let C_proj : ℝ := max C_h1 ((((d : ℝ) + 1) / ρ + 1 / ρ) * C_h1)
  refine ⟨C_proj, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {Ω} M K xK hball e he u P hu hP_mem {B_tot} hB_nn hB_tot ↦ ?_⟩
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let Q := (M.cellL2Proj m K u).1
  let q := Q - P
  have hq_mem : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m :=
    Submodule.sub_mem _ (M.cellL2Proj m K u).2 hP_mem
  have hmeas_K_lt : volume (M.cell K) < ⊤ :=
    (measure_mono subset_closure).trans_lt (M.isCompact_closure_cell K).measure_lt_top
  have hfin_K : IsFiniteMeasure (volume.restrict (M.cell K)) := ⟨by simpa using hmeas_K_lt⟩
  have hu_memLp : MemLp u 2 (volume.restrict (M.cell K)) := by
    obtain ⟨C, hC⟩ := (M.isCompact_closure_cell K).exists_bound_of_continuousOn
      hu.continuous.continuousOn
    exact MemLp.of_bound (μ := volume.restrict (M.cell K))
      hu.continuous.aestronglyMeasurable (max C 0)
      ((ae_restrict_mem (μ := volume) (M.measurableSet_cell K)).mono fun x hx ↦
        (hC x (subset_closure hx)).trans (le_max_left _ _))
  -- Step 1: `L²(K)` best-approximation and polynomial discrepancy `q = Q - P`.
  have hl2_best : ∫ x in M.cell K, (u x - Q x) ^ 2 ≤ ∫ x in M.cell K, (u x - P x) ^ 2 :=
    M.setIntegral_sub_cellL2Proj_sq_le_of_mem m K hu_memLp hP_mem
  have hP_diff :=
    _root_.FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hP_mem
  have hQ_diff :=
    _root_.FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (M.cellL2Proj m K u).2
  have hq_diff :=
    _root_.FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq_mem
  have hu_diff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hl2_nn : 0 ≤ ∫ x in M.cell K, (u x - P x) ^ 2 :=
    setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ sq_nonneg _
  have hgd_nn : 0 ≤ hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2 :=
    mul_nonneg (sq_nonneg hK) (setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ sq_nonneg _)
  have hP_l2 : ∫ x in M.cell K, (u x - P x) ^ 2 ≤ B_tot := by linarith
  have hP_h1 : hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2 ≤ B_tot := by linarith
  have hq_l2 : ∫ x in M.cell K, (q x) ^ 2 ≤ 4 * ∫ x in M.cell K, (u x - P x) ^ 2 := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        (q x) ^ 2 ≤ 2 * (u x - Q x) ^ 2 + 2 * (u x - P x) ^ 2 := fun x ↦ by
      dsimp only [q]
      rw [Pi.sub_apply]
      nlinarith [sq_nonneg ((u x - Q x) + (u x - P x))]
    have hint_q : IntegrableOn (fun x ↦ (q x) ^ 2) (M.cell K) :=
      M.integrableOn_cell_of_continuous K (hq_diff.1.continuous.pow 2)
    have hint_uQ : IntegrableOn (fun x ↦ (u x - Q x) ^ 2) (M.cell K) :=
      M.integrableOn_cell_of_continuous K ((hu.continuous.sub hQ_diff.1.continuous).pow 2)
    have hint_uP : IntegrableOn (fun x ↦ (u x - P x) ^ 2) (M.cell K) :=
      M.integrableOn_cell_of_continuous K ((hu.continuous.sub hP_diff.1.continuous).pow 2)
    calc ∫ x in M.cell K, (q x) ^ 2
        ≤ ∫ x in M.cell K, (2 * (u x - Q x) ^ 2 + 2 * (u x - P x) ^ 2) :=
          setIntegral_mono_on hint_q
            (((hint_uQ.const_mul 2).add (hint_uP.const_mul 2)).congr
              (Filter.Eventually.of_forall fun _ ↦ rfl))
            (M.measurableSet_cell K) fun x _ ↦ hpt x
      _ = 2 * (∫ x in M.cell K, (u x - Q x) ^ 2) + 2 * ∫ x in M.cell K, (u x - P x) ^ 2 := by
          rw [integral_add (hint_uQ.const_mul 2) (hint_uP.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 4 * ∫ x in M.cell K, (u x - P x) ^ 2 := by linarith
  -- Step 2: `H¹(K)` estimate for `u - Q` via the polynomial gradient inverse inequality on `q`.
  have hQ_grad : hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2 ≤
      (2 + 8 * C_grad) * B_tot := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2 ≤
          2 * ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2 + 2 * ‖fderiv ℝ q x‖ ^ 2 := fun x ↦ by
      have hfd_eq : fderiv ℝ (fun z ↦ u z - Q z) x =
          fderiv ℝ (fun z ↦ u z - P z) x - fderiv ℝ q x := by
        change fderiv ℝ (u - Q) x = fderiv ℝ (u - P) x - fderiv ℝ (Q - P) x
        rw [fderiv_sub (hu_diff x) (hQ_diff.1 x), fderiv_sub (hu_diff x) (hP_diff.1 x),
          fderiv_sub (hQ_diff.1 x) (hP_diff.1 x)]
        abel
      rw [hfd_eq]
      have htri := norm_sub_le (fderiv ℝ (fun z ↦ u z - P z) x) (fderiv ℝ q x)
      nlinarith [sq_nonneg (‖fderiv ℝ (fun z ↦ u z - P z) x‖ - ‖fderiv ℝ q x‖),
        norm_nonneg (fderiv ℝ (fun z ↦ u z - P z) x - fderiv ℝ q x)]
    have hint1 := integrableOn_cell_fderiv_sub_sq M K hu hQ_diff.1 hQ_diff.2
    have hint2 := integrableOn_cell_fderiv_sub_sq M K hu hP_diff.1 hP_diff.2
    have hint3 : IntegrableOn (fun x ↦ ‖fderiv ℝ q x‖ ^ 2) (M.cell K) :=
      M.integrableOn_cell_of_continuous K (hq_diff.2.norm.pow 2)
    have hgrad_q := mul_le_mul_of_nonneg_left (hgrad_bound M K xK hball q hq_mem) (sq_nonneg hK)
    have hgrad_q' : hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ q x‖ ^ 2 ≤
        C_grad * ∫ x in M.cell K, (q x) ^ 2 := by
      have hc : hK ^ 2 * (C_grad * hK⁻¹ ^ 2 * ∫ x in M.cell K, (q x) ^ 2) =
          C_grad * ∫ x in M.cell K, (q x) ^ 2 := by
        field_simp [hhK.ne']
      exact hgrad_q.trans_eq hc
    calc hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2
        ≤ hK ^ 2 * ∫ x in M.cell K,
            (2 * ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2 + 2 * ‖fderiv ℝ q x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint1
              (((hint2.const_mul 2).add (hint3.const_mul 2)).congr
                (Filter.Eventually.of_forall fun _ ↦ rfl))
              (M.measurableSet_cell K) fun x _ ↦ hpt x) (sq_nonneg hK)
      _ = 2 * (hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2) +
            2 * (hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ q x‖ ^ 2) := by
          rw [integral_add (hint2.const_mul 2) (hint3.const_mul 2),
            integral_const_mul, integral_const_mul]; ring
      _ ≤ 2 * B_tot + 2 * (C_grad * (4 * B_tot)) := by
          refine add_le_add (by linarith) (mul_le_mul_of_nonneg_left ?_ zero_le_two)
          exact hgrad_q'.trans (mul_le_mul_of_nonneg_left (by linarith) hC_grad.le)
      _ = (2 + 8 * C_grad) * B_tot := by ring
  -- Step 3: combine with the Rellich--Payne face trace inequality.
  have hh1_bound : (∫ x in M.cell K, (u x - Q x) ^ 2) +
      hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2 ≤ C_h1 * B_tot := by
    dsimp only [C_h1]; linarith [hl2_best.trans hP_l2]
  have hw_c1 : ContDiff ℝ 1 (fun z ↦ u z - Q z) :=
    hu.sub ((_root_.FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule
      (M.cellL2Proj m K u).2).contDiff.of_le le_top)
  have htr := M.setIntegral_face_sq_le_of_contDiff K hρ hball he hw_c1
  have hl2_Q_nn : 0 ≤ ∫ x in M.cell K, (u x - Q x) ^ 2 :=
    setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ sq_nonneg _
  have hgd_Q_nn : 0 ≤ hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2 :=
    mul_nonneg (sq_nonneg hK) (setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ sq_nonneg _)
  have hgd_div : ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2 ≤
      hK⁻¹ ^ 2 * (C_h1 * B_tot) := by
    have hmul := mul_le_mul_of_nonneg_left (show hK ^ 2 *
        ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2 ≤ C_h1 * B_tot by linarith)
      (inv_nonneg.mpr (sq_nonneg hK))
    have hcancel : (hK ^ 2)⁻¹ * (hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2) =
        ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2 := by field_simp [hhK.ne']
    rw [inv_pow]; linarith
  have htr1 : (((d : ℝ) + 1) / ρ) * hK⁻¹ * (∫ x in M.cell K, (u x - Q x) ^ 2) +
      (1 / ρ) * hK * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2 ≤
      C_proj * hK⁻¹ * B_tot := by
    calc (((d : ℝ) + 1) / ρ) * hK⁻¹ * (∫ x in M.cell K, (u x - Q x) ^ 2) +
          (1 / ρ) * hK * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2
        ≤ (((d : ℝ) + 1) / ρ) * hK⁻¹ * (C_h1 * B_tot) +
          (1 / ρ) * hK * (hK⁻¹ ^ 2 * (C_h1 * B_tot)) := by gcongr; linarith
      _ = ((((d : ℝ) + 1) / ρ + 1 / ρ) * C_h1) * hK⁻¹ * B_tot := by
          field_simp [hρ.ne', hhK.ne']
      _ ≤ C_proj * hK⁻¹ * B_tot := by
          have hle_max : (((d : ℝ) + 1) / ρ + 1 / ρ) * C_h1 ≤ C_proj := le_max_right _ _
          gcongr
  exact ⟨hh1_bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB_nn), htr.trans htr1⟩

/-- **Mesh-uniform integer-order polyhedral Bramble--Hilbert error bound** (`1 ≤ r ≤ m + 1`):
for every dimension `d ≥ 1`, shape-regularity parameter `ρ > 0`, polynomial degree `m`, and
Sobolev regularity order `1 ≤ r ≤ m + 1`, there exists a constant `C_int > 0` depending only on
`(d, ρ, m, r)` such that for every conforming polyhedral mesh `M`, cell `K` containing
`Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K`, face `e ∈ M.cellFaces K`, and `u ∈ C^r(ℝ^d)`, the
cellwise `L^2(K)` polynomial projection `M.cellL2Proj m K u` satisfies the `L^2(K)` and `H^1(K)`
seminorm error estimate at rate `h_K^{2r}` and the face `L^2(e)` trace error estimate at rate
`h_K^{2r - 1}`. -/
theorem exists_cellL2Proj_integer_bound (d : ℕ) [NeZero d] {ρ : ℝ} (hρ : 0 < ρ)
    (m r : ℕ) (hr_lo : 1 ≤ r) (hr_hi : r ≤ m + 1) :
    ∃ C_int > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)
      (K : M.Cell) (xK : EuclideanSpace ℝ (Fin d)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ e ∈ M.cellFaces K,
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ r u →
        ((∫ x in M.cell K, (u x - (M.cellL2Proj m K u).1 x) ^ 2) +
          M.cellDiam K ^ 2 *
            ∫ x in M.cell K,
              ‖fderiv ℝ (fun z ↦ u z - (M.cellL2Proj m K u).1 z) x‖ ^ 2 ≤
          C_int * M.cellDiam K ^ (2 * r) * ∫ x in M.cell K, ‖iteratedFDeriv ℝ r u x‖ ^ 2) ∧
        (∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[d - 1] ≤
          C_int * M.cellDiam K ^ (2 * r - 1) * ∫ x in M.cell K, ‖iteratedFDeriv ℝ r u x‖ ^ 2) := by
  obtain ⟨C_proj, hC_proj, hproj⟩ := cellL2Proj_h1_trace_of_poly_bounds d hρ m
  let k := r - 1
  have hk_succ : k + 1 = r := Nat.sub_add_cancel hr_lo
  have hk_le_m : k ≤ m := by omega
  obtain ⟨C_rem, hC_rem, hrem_bound⟩ := exists_ballAvgTaylorPoly_l2_bound d hρ k
  obtain ⟨C_dir, hC_dir, hdir_bound⟩ := exists_fderiv_ballAvgTaylorPoly_l2_bound d hρ k
  refine ⟨C_proj * (C_rem + C_dir), by positivity, fun {Ω} M K xK hball e he u hu ↦ ?_⟩
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let P := ballAvgTaylorPoly k xK (ρ * hK) u
  have hP_mem : P ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m :=
    Module.polyFunSubmodule_mono hk_le_m
      (ballAvgTaylorPoly_mem_polyFunSubmodule k xK (ρ * hK) (hu.of_le (by norm_cast; omega)))
  have hu_k : ContDiff ℝ (k + 1) u := by convert hu using 2; exact_mod_cast hk_succ
  have hP_l2 := hrem_bound M K xK hball u hu_k
  have hP_h1 := hdir_bound M K xK hball u hu_k
  rw [hk_succ] at hP_l2 hP_h1
  have hJ_nn : 0 ≤ ∫ x in M.cell K, ‖iteratedFDeriv ℝ r u x‖ ^ 2 :=
    setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ sq_nonneg _
  have hB_tot : (∫ x in M.cell K, (u x - P x) ^ 2) +
      hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2 ≤
      (C_rem + C_dir) * hK ^ (2 * r) * ∫ x in M.cell K, ‖iteratedFDeriv ℝ r u x‖ ^ 2 := by
    nlinarith [add_le_add hP_l2 hP_h1]
  obtain ⟨hh1, htr⟩ := hproj M K xK hball e he u P (hu.of_le (by exact_mod_cast hr_lo)) hP_mem
    (by positivity) hB_tot
  have hpow_tr : hK⁻¹ * hK ^ (2 * r) = hK ^ (2 * r - 1) := by
    have h2r : 2 * r = (2 * r - 1) + 1 := by omega
    conv_lhs => rw [h2r, pow_succ]
    field_simp [hhK.ne']
  refine ⟨by convert hh1 using 1; ring, htr.trans_eq ?_⟩
  calc C_proj * hK⁻¹ *
        ((C_rem + C_dir) * hK ^ (2 * r) * ∫ x in M.cell K, ‖iteratedFDeriv ℝ r u x‖ ^ 2)
      = C_proj * (C_rem + C_dir) * (hK⁻¹ * hK ^ (2 * r)) *
          ∫ x in M.cell K, ‖iteratedFDeriv ℝ r u x‖ ^ 2 := by ring
    _ = C_proj * (C_rem + C_dir) * hK ^ (2 * r - 1) *
          ∫ x in M.cell K, ‖iteratedFDeriv ℝ r u x‖ ^ 2 := by rw [hpow_tr]

end PaperLib.NumericalAnalysis.FiniteElement

end
