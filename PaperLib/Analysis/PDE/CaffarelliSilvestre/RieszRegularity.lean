module

public import PaperLib.Analysis.PDE.CaffarelliSilvestre.Operator
public import PaperLib.Analysis.PDE.CaffarelliSilvestre.RieszPotential

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Continuity, Distributional Fundamental Solution, and Sharpness of Thin Riesz Potentials

Standard Lean axioms regularity and distributional theory for the Caffarelli–Silvestre thin Riesz
kernel
`K_{N,a}(x, y') = ‖x - (y', 0)‖ ^ (-(N - 1 + a))` and surface Riesz potentials on
`EuclideanSpace ℝ (Fin (N + 1))` (`N ≥ 1`):

1. Global continuity of surface Riesz potentials of bounded measurable densities on bounded
   measurable sets (`a < 1`, `0 ≤ N - 1 + a`).
2. Definition, integrability, and strict positivity of the explicit dimensional flux constant
   `thinRieszFluxConst N a`.
3. Distributional fundamental-solution identity `∫ K_{N,a}(·, y') · L_a φ = -c_{N,a} φ(y', 0)`
   via mollified kernels `H_δ`, change of variables, and a uniform-in-`y'` product majorant.
4. Global Neumann-tested distributional `L_a`-supersolution property for nonnegative densities and
   exact surface-measure equation `L_a v = 2 g H^N ⌞ (thinEmbed '' K)` via Fubini's theorem.
5. Hypothesis-sharpness counterexamples showing blow-up along `(0, t) → 0` and failure of
   continuity on `ball 0 1` when `a ≥ 1`.

## Main definitions

- `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinRieszFluxConst`: explicit positive dimensional
  flux constant `c_{N,a}` for the distributional fundamental-solution identity.

## Main results

- **Continuity**: `PaperLib.Analysis.PDE.CaffarelliSilvestre.continuous_thinRieszPotential`.
- **Fundamental-solution flux constant**:
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinRieszFluxConst_def`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinRieszFluxConst_pos`.
- **Distributional fundamental solution**:
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.integral_thinRieszKernel_mul_caffarelliSilvestreOp`.
- **Supersolutions & surface-measure equations**:
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.isDistributionalLaSupersol_thinRieszPotential`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.satisfiesSurfaceMeasureLa_thinRieszPotential`.
- **Sharpness when `a ≥ 1`**:
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.tendsto_thinRieszPotential_ball_atTop_of_one_le`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.not_continuous_thinRieszPotential_ball_of_one_le`.

## References

- L. Caffarelli and L. Silvestre, *An extension problem related to the fractional Laplacian*,
  Comm. Partial Differential Equations 32 (2007), 1245–1260,
  DOI `10.1080/03605300600987306`.
- L. Silvestre, *Regularity of the obstacle problem for a fractional power of the Laplace
  operator*, Comm. Pure Appl. Math. 60 (2007), 67–112, DOI `10.1002/cpa.20153`.
- A. Petrosyan, H. Shahgholian, and N. Uraltseva, *Regularity of Free Boundaries in
  Obstacle-Type Problems*, Grad. Stud. Math. 136, Amer. Math. Soc., 2012,
  DOI `10.1090/gsm/136`.
- L. Caffarelli and S. Salsa, *A Geometric Approach to Free Boundary Problems*, Grad. Stud. Math.
  68, Amer. Math. Soc., 2005, DOI `10.1090/gsm/068`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open PaperLib.Analysis.PDE (partialDeriv partialDeriv_def partialDeriv_apply partialDeriv_zero
  partialDeriv_congr_nhds laplacian_eq_sum_partialDeriv_of_contDiffAt)
open scoped _root_.ContDiff RealInnerProductSpace Topology

/-! ### Private Geometric, Measure, and Derivative Helpers -/

section PrivateHelpers

private lemma thinRieszKernel_eq (N : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1)))
    (y' : EuclideanSpace ℝ (Fin N)) :
    thinRieszKernel N a x y' = ‖x - thinEmbed y'‖ ^ (-((N : ℝ) - 1 + a)) := by
  rw [thinRieszKernel_def, thinEmbed_def, splitVec_def]

private lemma measurable_thinRieszKernel_right (N : ℕ) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) : Measurable (fun y' ↦ thinRieszKernel N a x y') := by
  have heq : (fun y' ↦ thinRieszKernel N a x y') =
      fun y' ↦ ‖x - thinEmbed y'‖ ^ (-((N : ℝ) - 1 + a)) :=
    funext fun y' ↦ thinRieszKernel_eq N a x y'
  rw [heq]
  exact (continuous_norm.comp (continuous_const.sub continuous_thinEmbed)).measurable.pow_const _

private lemma measurable_thinRieszKernel_left (N : ℕ) (a : ℝ) (y' : EuclideanSpace ℝ (Fin N)) :
    Measurable (fun x ↦ thinRieszKernel N a x y') := by
  have heq : (fun x ↦ thinRieszKernel N a x y') =
      fun x ↦ ‖x - thinEmbed y'‖ ^ (-((N : ℝ) - 1 + a)) :=
    funext fun x ↦ thinRieszKernel_eq N a x y'
  rw [heq]
  exact (continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const _

private lemma norm_sub_thinEmbed_sq {N : ℕ} (x : EuclideanSpace ℝ (Fin (N + 1)))
    (y' : EuclideanSpace ℝ (Fin N)) :
    ‖x - thinEmbed y'‖ ^ 2 = ‖horizontalProj x - y'‖ ^ 2 + (verticalCoord x) ^ 2 := by
  have heq : x - thinEmbed y' = splitVec (horizontalProj x - y') (verticalCoord x) := by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [thinEmbed_def, verticalCoord_def]
  rw [heq, norm_splitVec_sq]

private lemma norm_horizontalProj_sub_le {N : ℕ} (x : EuclideanSpace ℝ (Fin (N + 1)))
    (y' : EuclideanSpace ℝ (Fin N)) : ‖horizontalProj x - y'‖ ≤ ‖x - thinEmbed y'‖ := by
  have hsq := norm_sub_thinEmbed_sq x y'
  nlinarith [norm_nonneg (horizontalProj x - y'), norm_nonneg (x - thinEmbed y'),
    sq_nonneg (verticalCoord x)]

private lemma abs_verticalCoord_le_norm_sub_thinEmbed {N : ℕ}
    (x : EuclideanSpace ℝ (Fin (N + 1))) (y' : EuclideanSpace ℝ (Fin N)) :
    |verticalCoord x| ≤ ‖x - thinEmbed y'‖ := by
  have hsq := norm_sub_thinEmbed_sq x y'
  nlinarith [abs_nonneg (verticalCoord x), sq_abs (verticalCoord x),
    norm_nonneg (x - thinEmbed y'), sq_nonneg ‖horizontalProj x - y'‖]

private lemma nontrivial_euclidean_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hN⟩ 1, 0, fun h ↦ by
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, hN⟩) h; simp at hv⟩⟩

private lemma ae_ne_horizontalProj {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    ∀ᵐ y' : EuclideanSpace ℝ (Fin N), y' ≠ horizontalProj x := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; rw [ae_iff]; simp

private lemma ae_verticalCoord_ne_zero' (N : ℕ) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin (N + 1)), verticalCoord x ≠ 0 := by
  rw [ae_iff, show {x : EuclideanSpace ℝ (Fin (N + 1)) | ¬verticalCoord x ≠ 0} = thinHyperplane N
    by ext x; simp only [mem_ofPred_eq, not_not, mem_thinHyperplane_iff]]
  have hpre : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ splitVec p.1 p.2) ⁻¹' thinHyperplane N =
      Set.univ ×ˢ ({0} : Set ℝ) := by ext ⟨x', t⟩; simp
  rw [← (measurePreserving_splitVec (N := N)).measure_preimage
    isClosed_thinHyperplane.measurableSet.nullMeasurableSet, hpre, Measure.prod_prod]
  simp

private lemma ae_ne_thinEmbed (N : ℕ) (y' : EuclideanSpace ℝ (Fin N)) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin (N + 1)), x ≠ thinEmbed y' := by rw [ae_iff]; simp

private lemma integrable_abs_rpow_Icc {a R : ℝ} (ha : -1 < a) (hR : 0 ≤ R) :
    Integrable ((Icc (-R) R).indicator fun t : ℝ ↦ |t| ^ a) volume := by
  have hpos : ∀ c : ℝ, IntervalIntegrable (fun t : ℝ ↦ |t| ^ a) volume 0 c := fun c ↦ by
    rcases le_total 0 c with hc | hc
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc).mp
        (intervalIntegral.intervalIntegrable_rpow' ha)).congr_fun
        (fun t ht ↦ by rw [abs_of_pos ht.1]) measurableSet_Ioc
    · have h1 : IntervalIntegrable (fun t : ℝ ↦ (-t) ^ a) volume 0 c := by
        simpa using (IntervalIntegrable.iff_comp_neg (a := 0) (b := -c)
          (f := fun t : ℝ ↦ t ^ a) (by simp)).mp (intervalIntegral.intervalIntegrable_rpow' ha)
      refine IntervalIntegrable.symm ?_; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc).mp h1.symm).congr_fun
        (fun t ht ↦ by by_cases ht0 : t = 0; · simp [ht0]
                       · rw [abs_of_neg (lt_of_le_of_ne ht.2 ht0)]) measurableSet_Ioc
  have hIoc : IntegrableOn (fun t : ℝ ↦ |t| ^ a) (Ioc (-R) R) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      ((hpos (-R)).symm.trans (hpos R))
  have hIcc : IntegrableOn (fun t : ℝ ↦ |t| ^ a) (Icc (-R) R) volume := by
    rwa [integrableOn_Icc_iff_integrableOn_Ioc]
  exact hIcc.integrable_indicator measurableSet_Icc

private lemma integrable_norm_sq_add_one_rpow_neg {N : ℕ} {p : ℝ} (hN : 1 ≤ N)
    (hp : (N : ℝ) < 2 * p) :
    Integrable (fun z' : EuclideanSpace ℝ (Fin N) ↦ (‖z'‖ ^ 2 + 1) ^ (-p)) volume := by
  have := nontrivial_euclidean_of_one_le hN
  have hmeas : Measurable (fun z' : EuclideanSpace ℝ (Fin N) ↦ (‖z'‖ ^ 2 + 1) ^ (-p)) :=
    ((continuous_norm.pow 2).add continuous_const).measurable.pow_const (-p)
  have h1 : IntegrableOn (fun z' : EuclideanSpace ℝ (Fin N) ↦ (‖z'‖ ^ 2 + 1) ^ (-p))
      (closedBall 0 1) volume := by
    refine (integrableOn_const (C := (1 : ℝ))
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).measure_lt_top.ne).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun z' ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [sq_nonneg ‖z'‖])
      (by linarith)).trans_eq (Real.one_rpow _)
  have h2 : IntegrableOn (fun z' : EuclideanSpace ℝ (Fin N) ↦ (‖z'‖ ^ 2 + 1) ^ (-p))
      (closedBall 0 1)ᶜ volume := by
    have hcomp : IntegrableOn (fun z' : EuclideanSpace ℝ (Fin N) ↦ ‖z'‖ ^ (-(2 * p)))
        (closedBall 0 1)ᶜ volume := by
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one,
        finrank_euclideanSpace_fin]; linarith
    refine hcomp.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with z' hz'
    have hz1 : 1 < ‖z'‖ := by simpa [mem_closedBall_zero_iff] using hz'
    have hpow : (‖z'‖ ^ 2) ^ (-p) = ‖z'‖ ^ (-(2 * p)) := by
      rw [← Real.rpow_natCast ‖z'‖ 2, ← Real.rpow_mul (norm_nonneg z')]; congr 1; push_cast; ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), ← hpow]
    exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (zero_lt_one.trans hz1))
      (by linarith) (by linarith)
  exact integrableOn_univ.mp ((union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) ▸
    h1.union h2)

end PrivateHelpers

/-! ### Global Continuity of Surface Riesz Potentials (`a < 1`, `0 ≤ N - 1 + a`) -/

section Continuity

private lemma setIntegral_thinRieszKernel_ball_le {N : ℕ} {a M δ : ℝ} (hN : 1 ≤ N) (ha_lt : a < 1)
    (hα : 0 < (N : ℝ) - 1 + a) (hM : 0 ≤ M) (hδ : 0 < δ)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK_meas : MeasurableSet K)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict K))
    (hf_bdd : ∀ y' ∈ K, |f y'| ≤ M) {x x₀ : EuclideanSpace ℝ (Fin (N + 1))}
    (hx : x ∈ ball x₀ δ) :
    |∫ y' in K ∩ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x y'| ≤
      M * ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) / (1 - a)) *
        (2 * δ) ^ (1 - a) := by
  set β := (N : ℝ) - 1 + a; set x' := horizontalProj x; set x₀' := horizontalProj x₀
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) < -β := by
    rw [finrank_euclideanSpace_fin]; dsimp only [β]; linarith
  have hsub : K ∩ ball x₀' δ ⊆ ball x' (2 * δ) := fun y' hy' ↦ by
    have hy'2 : ‖y' - x₀'‖ < δ := by simpa [mem_ball, dist_eq_norm] using hy'.2
    have hproj : ‖x' - x₀'‖ < δ := by
      rw [← horizontalProj_sub]
      exact (norm_horizontalProj_le (x - x₀)).trans_lt (by simpa [mem_ball, dist_eq_norm] using hx)
    rw [mem_ball, dist_eq_norm]
    calc ‖y' - x'‖ = ‖(y' - x₀') - (x' - x₀')‖ := by congr 1; abel
      _ ≤ ‖y' - x₀'‖ + ‖x' - x₀'‖ := norm_sub_le _ _
      _ < δ + δ := add_lt_add hy'2 hproj
      _ = 2 * δ := by ring
  have hint_ker : IntegrableOn (fun y' ↦ thinRieszKernel N a x y') (ball x' (2 * δ)) volume :=
    integrableOn_thinRieszKernel_of_isBounded ha_lt isBounded_ball x
  have hint_sub : IntegrableOn (fun y' ↦ f y' * thinRieszKernel N a x y') (K ∩ ball x₀' δ) volume :=
    ((hint_ker.mono_set hsub).const_mul M).mono'
      ((hf_meas.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).mul
        (measurable_thinRieszKernel_right N a x).aestronglyMeasurable) (by
        filter_upwards [ae_restrict_mem (hK_meas.inter measurableSet_ball)] with y' hy'
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (thinRieszKernel_nonneg N a x y')]
        exact mul_le_mul_of_nonneg_right (hf_bdd y' hy'.1) (thinRieszKernel_nonneg N a x y'))
  have hmono1 : ∫ y' in K ∩ ball x₀' δ, |f y' * thinRieszKernel N a x y'| ≤
      ∫ y' in K ∩ ball x₀' δ, M * thinRieszKernel N a x y' := by
    refine setIntegral_mono_ae_restrict hint_sub.abs ((hint_ker.mono_set hsub).const_mul M) ?_
    filter_upwards [ae_restrict_mem (hK_meas.inter measurableSet_ball)] with y' hy'
    rw [abs_mul, abs_of_nonneg (thinRieszKernel_nonneg N a x y')]
    exact mul_le_mul_of_nonneg_right (hf_bdd y' hy'.1) (thinRieszKernel_nonneg N a x y')
  have hmono2 : ∫ y' in K ∩ ball x₀' δ, M * thinRieszKernel N a x y' ≤
      ∫ y' in ball x' (2 * δ), M * thinRieszKernel N a x y' :=
    setIntegral_mono_set (hint_ker.const_mul M)
      (ae_of_all _ fun y' ↦ mul_nonneg hM (thinRieszKernel_nonneg N a x y')) hsub.eventuallySubset
  have hmono3 : ∫ y' in ball x' (2 * δ), M * thinRieszKernel N a x y' ≤
      ∫ y' in ball x' (2 * δ), M * ‖x' - y'‖ ^ (-β) := by
    refine setIntegral_mono_ae_restrict (hint_ker.const_mul M)
      ((TauCeti.integrableOn_norm_sub_rpow_ball hs x').const_mul M) ?_
    filter_upwards [ae_restrict_of_ae (ae_ne_horizontalProj hN x)] with y' hy'
    refine mul_le_mul_of_nonneg_left ?_ hM
    rw [thinRieszKernel_eq]
    exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (sub_ne_zero.mpr hy'.symm))
      (norm_horizontalProj_sub_le x y') (by linarith)
  have hval : ∫ y' in ball x' (2 * δ), M * ‖x' - y'‖ ^ (-β) =
      M * ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) / (1 - a)) *
        (2 * δ) ^ (1 - a) := by
    rw [integral_const_mul, TauCeti.integral_norm_sub_rpow_ball hs (by positivity) x',
      finrank_euclideanSpace_fin]
    have hexp : (N : ℝ) + -β = 1 - a := by dsimp only [β]; ring
    rw [hexp]; ring
  calc |∫ y' in K ∩ ball x₀' δ, f y' * thinRieszKernel N a x y'|
      ≤ ∫ y' in K ∩ ball x₀' δ, |f y' * thinRieszKernel N a x y'| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (f := fun y' ↦ f y' * thinRieszKernel N a x y')
    _ ≤ ∫ y' in K ∩ ball x₀' δ, M * thinRieszKernel N a x y' := hmono1
    _ ≤ ∫ y' in ball x' (2 * δ), M * thinRieszKernel N a x y' := hmono2
    _ ≤ ∫ y' in ball x' (2 * δ), M * ‖x' - y'‖ ^ (-β) := hmono3
    _ = _ := hval

/-- **Global continuity of surface Riesz potentials** (`a < 1`, `0 ≤ N - 1 + a`): for every bounded
measurable set `K ⊆ ℝ^N` and bounded a.e. strongly measurable density `f` on `K`, the surface
Riesz potential `thinRieszPotential N a K f` is continuous everywhere on `ℝ^{N+1}`. -/
theorem continuous_thinRieszPotential {N : ℕ} {a M : ℝ} (hN : 1 ≤ N) (ha_lt : a < 1)
    (hα : 0 ≤ (N : ℝ) - 1 + a) {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK_meas : MeasurableSet K) (hK_bdd : Bornology.IsBounded K)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict K))
    (hf_bdd : ∀ y' ∈ K, |f y'| ≤ M) :
    Continuous (thinRieszPotential N a K f) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · have hzero : thinRieszPotential N a (∅ : Set (EuclideanSpace ℝ (Fin N))) f = 0 :=
      funext (thinRieszPotential_empty N a f)
    rw [hzero]; exact continuous_const
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf_bdd y₀ hy₀)
  rcases eq_or_lt_of_le hα with hα0 | hα_pos
  · have hconst : thinRieszPotential N a K f = fun _ ↦ ∫ y' in K, f y' := by
      ext x; simp [thinRieszPotential_def, thinRieszKernel_def, ← hα0]
    rw [hconst]; exact continuous_const
  rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff]; intro ε hε
  set β := (N : ℝ) - 1 + a
  set C₀ := M * ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) / (1 - a))
  have hlim : Tendsto (fun δ : ℝ ↦ (C₀ + 1) * (2 * δ) ^ (1 - a)) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun δ : ℝ ↦ (C₀ + 1) * (2 * δ) ^ (1 - a)) :=
      continuous_const.mul ((continuous_const.mul continuous_id).rpow_const
        fun _ ↦ Or.inr (by linarith))
    simpa [ContinuousAt, Real.zero_rpow (by linarith : 1 - a ≠ 0)] using
      hcont.continuousAt (x := (0 : ℝ))
  obtain ⟨d, hd_pos, hd_lt⟩ :=
    Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hlim (ε / 4) (by positivity))
  set δ := d / 2; have hδ : 0 < δ := half_pos hd_pos
  have hδ_lt : (C₀ + 1) * (2 * δ) ^ (1 - a) < ε / 4 := by
    have hmem := hd_lt (show dist δ 0 < d by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; exact half_lt_self hd_pos)
    have hC₀ : 0 ≤ C₀ := mul_nonneg hM (div_nonneg (by positivity) (by linarith))
    have hnn : 0 ≤ (C₀ + 1) * (2 * δ) ^ (1 - a) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hmem
  have h_in_bound : ∀ x ∈ ball x₀ δ,
      |∫ y' in K ∩ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x y'| < ε / 4 :=
    fun x hx ↦ (setIntegral_thinRieszKernel_ball_le hN ha_lt hα_pos hM hδ hK_meas hf_meas
      hf_bdd hx).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg (by positivity) _)) hδ_lt)
  have hK_fin : volume (K \ ball (horizontalProj x₀) δ) < ⊤ :=
    (measure_mono sdiff_subset).trans_lt hK_bdd.measure_lt_top
  have h_out_cont : ContinuousAt
      (fun x ↦ ∫ y' in K \ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x y') x₀ := by
    refine continuousAt_of_dominated (bound := fun _ ↦ M * (δ / 2) ^ (-β)) ?_ ?_
      (integrableOn_const hK_fin.ne) ?_
    · exact Eventually.of_forall fun x ↦
        (hf_meas.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)).mul
          (measurable_thinRieszKernel_right N a x).aestronglyMeasurable
    · filter_upwards [ball_mem_nhds x₀ (half_pos hδ)] with x hx
      filter_upwards [ae_restrict_mem (hK_meas.diff measurableSet_ball)] with y' hy'
      have hge : δ / 2 ≤ ‖x - thinEmbed y'‖ := by
        have h1 : δ ≤ ‖horizontalProj x₀ - y'‖ := by
          have hnot : ¬dist y' (horizontalProj x₀) < δ := hy'.2
          rw [not_lt, dist_comm, dist_eq_norm] at hnot; exact hnot
        have h2 : ‖horizontalProj x - horizontalProj x₀‖ < δ / 2 := by
          rw [← horizontalProj_sub]
          exact (norm_horizontalProj_le (x - x₀)).trans_lt
            (by simpa [mem_ball, dist_eq_norm] using hx)
        have htri := norm_add_le (horizontalProj x₀ - horizontalProj x) (horizontalProj x - y')
        have heq : (horizontalProj x₀ - horizontalProj x) + (horizontalProj x - y') =
            horizontalProj x₀ - y' := by abel
        rw [heq, norm_sub_rev (horizontalProj x₀) (horizontalProj x)] at htri
        exact (by linarith : δ / 2 ≤ ‖horizontalProj x - y'‖).trans
          (norm_horizontalProj_sub_le x y')
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (thinRieszKernel_nonneg N a x y'),
        thinRieszKernel_eq]
      exact mul_le_mul (hf_bdd y' hy'.1)
        (Real.rpow_le_rpow_of_nonpos (half_pos hδ) hge (by linarith))
        (Real.rpow_nonneg (norm_nonneg _) _) hM
    · filter_upwards [ae_restrict_mem (hK_meas.diff measurableSet_ball)] with y' hy'
      have hne : x₀ ≠ thinEmbed y' := fun h ↦ by
        have hnot : ¬dist y' (horizontalProj x₀) < δ := hy'.2
        rw [h, horizontalProj_thinEmbed, dist_self] at hnot; exact hnot hδ
      have hne' : x₀ ≠ (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i) := by
        rwa [← splitVec_def, ← thinEmbed_def]
      exact continuousAt_const.mul (contDiffAt_thinRieszKernel hne').continuousAt
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp h_out_cont (ε / 2) (half_pos hε)
  refine ⟨min δ η₁, lt_min hδ hη₁_pos, fun {x} hx ↦ ?_⟩
  have hsplit : ∀ z, thinRieszPotential N a K f z =
      (∫ y' in K ∩ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a z y') +
      (∫ y' in K \ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a z y') := fun z ↦ by
    have hint_K : IntegrableOn (fun y' ↦ f y' * thinRieszKernel N a z y') K volume :=
      ((integrableOn_thinRieszKernel_of_isBounded ha_lt hK_bdd z).const_mul M).mono'
        (hf_meas.mul (measurable_thinRieszKernel_right N a z).aestronglyMeasurable) (by
          filter_upwards [ae_restrict_mem hK_meas] with y' hy'
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (thinRieszKernel_nonneg N a z y')]
          exact mul_le_mul_of_nonneg_right (hf_bdd y' hy') (thinRieszKernel_nonneg N a z y'))
    rw [thinRieszPotential_def, ← integral_inter_add_sdiff measurableSet_ball hint_K]
  rw [Real.dist_eq, hsplit x, hsplit x₀]
  have h1 := h_in_bound x (lt_of_lt_of_le hx (min_le_left _ _))
  have h2 := h_in_bound x₀ (mem_ball_self hδ)
  have h3 : |(∫ y' in K \ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x y') -
      ∫ y' in K \ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x₀ y'| < ε / 2 := by
    simpa [Real.dist_eq] using hη₁ (lt_of_lt_of_le hx (min_le_right _ _))
  have htri1 := abs_add_le
    ((∫ y' in K ∩ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x y') -
      ∫ y' in K ∩ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x₀ y')
    ((∫ y' in K \ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x y') -
      ∫ y' in K \ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x₀ y')
  have htri2 := abs_sub
    (∫ y' in K ∩ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x y')
    (∫ y' in K ∩ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x₀ y')
  have heq_sum :
      ((∫ y' in K ∩ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x y') +
        ∫ y' in K \ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x y') -
      ((∫ y' in K ∩ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x₀ y') +
        ∫ y' in K \ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x₀ y') =
      ((∫ y' in K ∩ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x y') -
        ∫ y' in K ∩ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x₀ y') +
      ((∫ y' in K \ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x y') -
        ∫ y' in K \ ball (horizontalProj x₀) δ, f y' * thinRieszKernel N a x₀ y') := by ring
  rw [heq_sum]; linarith

end Continuity

/-! ### Explicit Positive Fundamental-Solution Flux Constant `thinRieszFluxConst` -/

section FluxConstant

private def thinRieszFluxIntegrand (N : ℕ) (a : ℝ) (z : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  ((N : ℝ) - 1 + a) * ((N : ℝ) + 1 + a) * |verticalCoord z| ^ a *
    (‖z‖ ^ 2 + 1) ^ (-((N : ℝ) + 3 + a) / 2)

/-- Explicit dimensional flux constant
`c_{N,a} = (N - 1 + a)(N + 1 + a) ∫_{ℝ^{N+1}} |z_{N+1}|^a (‖z‖² + 1)^{-(N + 3 + a)/2} dz`
for the distributional fundamental-solution identity of `thinRieszKernel N a`. -/
@[expose] def thinRieszFluxConst (N : ℕ) (a : ℝ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin (N + 1)),
    ((N : ℝ) - 1 + a) * ((N : ℝ) + 1 + a) * |verticalCoord z| ^ a *
      (‖z‖ ^ 2 + 1) ^ (-((N : ℝ) + 3 + a) / 2)

theorem thinRieszFluxConst_def (N : ℕ) (a : ℝ) :
    thinRieszFluxConst N a =
      ∫ z : EuclideanSpace ℝ (Fin (N + 1)),
        ((N : ℝ) - 1 + a) * ((N : ℝ) + 1 + a) * |verticalCoord z| ^ a *
          (‖z‖ ^ 2 + 1) ^ (-((N : ℝ) + 3 + a) / 2) := rfl

private lemma measurable_thinRieszFluxIntegrand (N : ℕ) (a : ℝ) :
    Measurable (thinRieszFluxIntegrand N a) :=
  ((measurable_const.mul
    ((continuous_abs.comp continuous_verticalCoord).measurable.pow_const a)).mul
      (((continuous_norm.pow 2).add continuous_const).measurable.pow_const _))

private lemma thinRieszFluxIntegrand_nonneg {N : ℕ} {a : ℝ} (hα : 0 < (N : ℝ) - 1 + a)
    (z : EuclideanSpace ℝ (Fin (N + 1))) : 0 ≤ thinRieszFluxIntegrand N a z := by
  dsimp only [thinRieszFluxIntegrand]
  have h1 : 0 ≤ (N : ℝ) + 1 + a := by linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg hα.le h1) (Real.rpow_nonneg (abs_nonneg _) a))
    (Real.rpow_nonneg (by positivity) _)

private lemma integrable_thinRieszFluxIntegrand {N : ℕ} {a : ℝ} (hN : 1 ≤ N) (ha_gt : -1 < a)
    (hα : 0 < (N : ℝ) - 1 + a) :
    Integrable (thinRieszFluxIntegrand N a) volume := by
  set c := ((N : ℝ) - 1 + a) * ((N : ℝ) + 1 + a)
  have hc : 0 ≤ c := mul_nonneg hα.le (by linarith)
  set S : Set (EuclideanSpace ℝ (Fin (N + 1))) := {z | |verticalCoord z| ≤ 1}
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_abs.comp continuous_verticalCoord) continuous_const).measurableSet
  have hmeas : AEStronglyMeasurable (thinRieszFluxIntegrand N a) volume :=
    (measurable_thinRieszFluxIntegrand N a).aestronglyMeasurable
  have hS1 : IntegrableOn (thinRieszFluxIntegrand N a) S volume := by
    have hme := (splitVecCLE (N := N)).toHomeomorph.measurableEmbedding
    have hpre : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ splitVec p.1 p.2) ⁻¹' S =
        Set.univ ×ˢ Icc (-1 : ℝ) 1 := by ext ⟨z', t⟩; simp [S, abs_le]
    rw [← (measurePreserving_splitVec (N := N)).integrableOn_comp_preimage hme, hpre]
    have hx' : Integrable
        (fun z' : EuclideanSpace ℝ (Fin N) ↦ c * (‖z'‖ ^ 2 + 1) ^ (-(((N : ℝ) + 3 + a) / 2)))
        volume :=
      (integrable_norm_sq_add_one_rpow_neg hN (p := ((N : ℝ) + 3 + a) / 2)
        (by linarith)).const_mul c
    have hprod := hx'.mul_prod (integrable_abs_rpow_Icc ha_gt zero_le_one)
    rw [← integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)]
    refine hprod.mono' (((measurable_thinRieszFluxIntegrand N a).comp
        hme.measurable).aestronglyMeasurable.indicator
        (MeasurableSet.univ.prod measurableSet_Icc)) (Eventually.of_forall fun ⟨z', t⟩ ↦ ?_)
    by_cases hmem : (z', t) ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hmem, indicator_of_mem hmem.2, Function.comp_apply, Real.norm_of_nonneg
        (thinRieszFluxIntegrand_nonneg hα _)]
      dsimp only [thinRieszFluxIntegrand]; rw [verticalCoord_splitVec]
      have hpow : (‖splitVec z' t‖ ^ 2 + 1) ^ (-((N : ℝ) + 3 + a) / 2) ≤
          (‖z'‖ ^ 2 + 1) ^ (-(((N : ℝ) + 3 + a) / 2)) := by
        rw [neg_div]
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
        rw [norm_splitVec_sq]; linarith [sq_nonneg t]
      calc c * |t| ^ a * (‖splitVec z' t‖ ^ 2 + 1) ^ (-((N : ℝ) + 3 + a) / 2)
          ≤ c * |t| ^ a * (‖z'‖ ^ 2 + 1) ^ (-(((N : ℝ) + 3 + a) / 2)) :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg hc (Real.rpow_nonneg (abs_nonneg t) a))
        _ = c * (‖z'‖ ^ 2 + 1) ^ (-(((N : ℝ) + 3 + a) / 2)) * |t| ^ a := by ring
    · rw [indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (by positivity) _))
        (by rw [indicator_of_notMem (fun h ↦ hmem ⟨mem_univ _, h⟩)])
  have hS2 : IntegrableOn (thinRieszFluxIntegrand N a) Sᶜ volume := by
    have hsub : Sᶜ ⊆ (closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)ᶜ := fun z hz ↦ by
      have hgt : 1 < |verticalCoord z| := lt_of_not_ge hz
      simpa [mem_closedBall_zero_iff] using hgt.trans_le (abs_verticalCoord_le_norm z)
    have hi0 : IntegrableOn (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦
        ‖z‖ ^ (max a 0 - ((N : ℝ) + 3 + a))) (closedBall 0 1)ᶜ volume := by
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one,
        finrank_euclideanSpace_fin]
      push_cast
      rcases le_total a 0 with ha0 | ha0
      · rw [max_eq_right ha0]; linarith
      · rw [max_eq_left ha0]; linarith
    refine ((hi0.mono_set hsub).const_mul c).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem hS_meas.compl] with z hz
    have hgt : 1 < |verticalCoord z| := lt_of_not_ge hz
    have hz1 : 1 < ‖z‖ := hgt.trans_le (abs_verticalCoord_le_norm z)
    rw [Real.norm_of_nonneg (thinRieszFluxIntegrand_nonneg hα z)]
    dsimp only [thinRieszFluxIntegrand]
    have hva : |verticalCoord z| ^ a ≤ ‖z‖ ^ max a 0 := by
      rcases le_total a 0 with ha0 | ha0
      · rw [max_eq_right ha0, Real.rpow_zero]
        simpa [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hgt.le ha0
      · rw [max_eq_left ha0]
        exact Real.rpow_le_rpow (abs_nonneg _) (abs_verticalCoord_le_norm z) ha0
    have hpow_le : (‖z‖ ^ 2 + 1) ^ (-((N : ℝ) + 3 + a) / 2) ≤ ‖z‖ ^ (-((N : ℝ) + 3 + a)) := by
      have hsq : (‖z‖ ^ 2) ^ (-((N : ℝ) + 3 + a) / 2) = ‖z‖ ^ (-((N : ℝ) + 3 + a)) := by
        rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]; congr 1; push_cast; ring
      rw [← hsq]
      exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (zero_lt_one.trans hz1)) (by linarith)
        (by linarith)
    have hmul : ‖z‖ ^ max a 0 * ‖z‖ ^ (-((N : ℝ) + 3 + a)) =
        ‖z‖ ^ (max a 0 - ((N : ℝ) + 3 + a)) := by
      rw [← Real.rpow_add (zero_lt_one.trans hz1), sub_eq_add_neg]
    calc c * |verticalCoord z| ^ a * (‖z‖ ^ 2 + 1) ^ (-((N : ℝ) + 3 + a) / 2)
        ≤ c * ‖z‖ ^ max a 0 * ‖z‖ ^ (-((N : ℝ) + 3 + a)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hva hc) hpow_le
            (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = c * (‖z‖ ^ max a 0 * ‖z‖ ^ (-((N : ℝ) + 3 + a))) := by ring
      _ = c * ‖z‖ ^ (max a 0 - ((N : ℝ) + 3 + a)) := by rw [hmul]
  exact integrableOn_univ.mp ((union_compl_self S) ▸ hS1.union hS2)

/-- Strict positivity of the explicit dimensional flux constant `thinRieszFluxConst N a` for
`1 ≤ N`, `-1 < a`, and `0 < N - 1 + a`. -/
theorem thinRieszFluxConst_pos {N : ℕ} {a : ℝ} (hN : 1 ≤ N)
    (ha_gt : -1 < a) (hα : 0 < (N : ℝ) - 1 + a) :
    0 < thinRieszFluxConst N a := by
  have hint : Integrable (thinRieszFluxIntegrand N a) volume :=
    integrable_thinRieszFluxIntegrand hN ha_gt hα
  set U : Set (EuclideanSpace ℝ (Fin (N + 1))) := {z | ‖z‖ < 2 ∧ 1 / 2 < verticalCoord z}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const continuous_verticalCoord)
  have hz₀_mem : splitVec (0 : EuclideanSpace ℝ (Fin N)) 1 ∈ U := by
    have hnorm : ‖splitVec (0 : EuclideanSpace ℝ (Fin N)) 1‖ = 1 := by
      have hsq := norm_splitVec_sq (0 : EuclideanSpace ℝ (Fin N)) 1
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow,
        zero_add] at hsq
      nlinarith [norm_nonneg (splitVec (0 : EuclideanSpace ℝ (Fin N)) 1)]
    refine ⟨by rw [hnorm]; norm_num, ?_⟩
    rw [verticalCoord_splitVec]; norm_num
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨_, hz₀_mem⟩
  have hU_sub : U ⊆ ball (0 : EuclideanSpace ℝ (Fin (N + 1))) 2 := fun z hz ↦
    mem_ball_zero_iff.mpr hz.1
  have hU_lt : volume U < ⊤ := (measure_mono hU_sub).trans_lt measure_ball_lt_top
  set c₀ : ℝ := ((N : ℝ) - 1 + a) * ((N : ℝ) + 1 + a) * min ((1 / 2 : ℝ) ^ a) ((2 : ℝ) ^ a) *
    ((2 : ℝ) ^ 2 + 1) ^ (-((N : ℝ) + 3 + a) / 2)
  have hc₀_pos : 0 < c₀ := mul_pos (mul_pos (mul_pos hα (by linarith))
    (lt_min (Real.rpow_pos_of_pos (by norm_num) a) (Real.rpow_pos_of_pos (by norm_num) a)))
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hlow : ∀ z ∈ U, c₀ ≤ thinRieszFluxIntegrand N a z := fun z hz ↦ by
    dsimp only [thinRieszFluxIntegrand, c₀]
    have h12 : 1 / 2 < |verticalCoord z| := hz.2.trans_le (le_abs_self _)
    have h2 : |verticalCoord z| ≤ 2 := (abs_verticalCoord_le_norm z).trans hz.1.le
    have hva : min ((1 / 2 : ℝ) ^ a) ((2 : ℝ) ^ a) ≤ |verticalCoord z| ^ a := by
      rcases le_total a 0 with ha0 | ha0
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith) h2 ha0)
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) h12.le ha0)
    have hnorm : ((2 : ℝ) ^ 2 + 1) ^ (-((N : ℝ) + 3 + a) / 2) ≤
        (‖z‖ ^ 2 + 1) ^ (-((N : ℝ) + 3 + a) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hz.1, norm_nonneg z]) (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hva (mul_nonneg hα.le (by linarith))) hnorm
      (Real.rpow_nonneg (by positivity) _)
      (mul_nonneg (mul_nonneg hα.le (by linarith)) (Real.rpow_nonneg (abs_nonneg _) a))
  have hle1 : c₀ * volume.real U ≤ ∫ z in U, thinRieszFluxIntegrand N a z := by
    have hconst : ∫ _ in U, c₀ = c₀ * volume.real U := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_ae_restrict (integrableOn_const hU_lt.ne) hint.integrableOn ?_
    filter_upwards [ae_restrict_mem hU_open.measurableSet] with z hz; exact hlow z hz
  have hle2 : ∫ z in U, thinRieszFluxIntegrand N a z ≤ ∫ z, thinRieszFluxIntegrand N a z :=
    setIntegral_le_integral hint (ae_of_all _ (thinRieszFluxIntegrand_nonneg hα))
  rw [thinRieszFluxConst_def]
  exact lt_of_lt_of_le (mul_pos hc₀_pos (ENNReal.toReal_pos hU_pos.ne' hU_lt.ne)) (hle1.trans hle2)

end FluxConstant

/-! ### Distributional Fundamental-Solution Pairing of `thinRieszKernel` -/

section FundamentalSolution

private lemma hasFDerivAt_norm_sq_sub_add_sq {N : ℕ} (z₀ : EuclideanSpace ℝ (Fin (N + 1)))
    {δ : ℝ} (hδ : 0 < δ) (p : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (N + 1)) ↦ (‖w - z₀‖ ^ 2 + δ ^ 2) ^ p)
      ((2 * p * (‖x - z₀‖ ^ 2 + δ ^ 2) ^ (p - 1)) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) (x - z₀)) x := by
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (N + 1)) ↦ ‖w - z₀‖ ^ 2 + δ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) (x - z₀)) x := by
    have h1 := (((hasFDerivAt_id x).sub (hasFDerivAt_const z₀ x)).norm_sq).add_const (δ ^ 2)
    refine h1.congr_fderiv ?_
    ext v; simp
  have hpos : 0 < ‖x - z₀‖ ^ 2 + δ ^ 2 := by positivity
  have hcomp := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hpos.ne')).comp_hasFDerivAt x hsq
  refine hcomp.congr_fderiv ?_
  ext v; simp [mul_assoc, mul_left_comm, mul_comm]

private lemma mollifiedKernel_contDiff {N : ℕ} (β δ : ℝ) (hδ : 0 < δ)
    (y' : EuclideanSpace ℝ (Fin N)) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦
      (‖x - thinEmbed y'‖ ^ 2 + δ ^ 2) ^ (-β / 2)) :=
  (((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).rpow_const_of_ne
    fun x ↦ by positivity

private lemma caffarelliSilvestreOp_mollifiedKernel {N : ℕ} {a δ : ℝ} (hδ : 0 < δ)
    (y' : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin (N + 1))}
    (hx : verticalCoord x ≠ 0) :
    let β := (N : ℝ) - 1 + a
    let H : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
      fun w ↦ (‖w - thinEmbed y'‖ ^ 2 + δ ^ 2) ^ (-β / 2)
    caffarelliSilvestreOp a H x =
      -β * ((N : ℝ) + 1 + a) * δ ^ 2 * |verticalCoord x| ^ a *
        (‖x - thinEmbed y'‖ ^ 2 + δ ^ 2) ^ (-((N : ℝ) + 3 + a) / 2) := by
  intro β H
  set z₀ := thinEmbed y'
  set rsq := fun w : EuclideanSpace ℝ (Fin (N + 1)) ↦ ‖w - z₀‖ ^ 2 + δ ^ 2
  have hH_cd : ContDiff ℝ 2 H := (mollifiedKernel_contDiff β δ hδ y').of_le (by simp)
  have hpd1 : ∀ k : Fin (N + 1), partialDeriv k H = fun w ↦
      -β * (w - z₀) k * (rsq w) ^ (-β / 2 - 1) := fun k ↦ funext fun w ↦ by
    rw [partialDeriv_apply, (hasFDerivAt_norm_sq_sub_add_sq z₀ hδ (-β / 2) w).fderiv]
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    dsimp only [rsq]; ring
  have hpd2 : ∀ k : Fin (N + 1), partialDeriv k (partialDeriv k H) x =
      -β * (rsq x) ^ (-β / 2 - 1) +
        β * (β + 2) * ((x - z₀) k) ^ 2 * (rsq x) ^ (-β / 2 - 2) := fun k ↦ by
    have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (N + 1)) ↦ -β * (w - z₀) k)
        ((-β) • EuclideanSpace.proj (𝕜 := ℝ) k) x := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub (hasFDerivAt_const z₀ x))).const_mul (-β)
      refine h1.congr_fderiv ?_
      ext v; simp
    have hmul := hlin.mul (hasFDerivAt_norm_sq_sub_add_sq z₀ hδ (-β / 2 - 1) x)
    have hmul_eq : (fun w ↦ -β * (w - z₀) k * (rsq w) ^ (-β / 2 - 1)) =
        (fun w ↦ -β * (w - z₀) k) * fun w ↦ (rsq w) ^ (-β / 2 - 1) := rfl
    rw [hpd1 k, hmul_eq, partialDeriv_apply, hmul.fderiv]
    have hproj_single : (EuclideanSpace.proj (𝕜 := ℝ) k) (EuclideanSpace.single k 1) = 1 := by simp
    simp only [add_apply, smul_apply, hproj_single,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul]
    dsimp only [rsq]
    have hexp_rw : (-β / 2 - 1 - 1 : ℝ) = -β / 2 - 2 := by ring
    rw [hexp_rw]; ring
  have hΔ : Δ H x = -(↑(N + 1) : ℝ) * β * (rsq x) ^ (-β / 2 - 1) +
      β * (β + 2) * ‖x - z₀‖ ^ 2 * (rsq x) ^ (-β / 2 - 2) := by
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hH_cd.contDiffAt]
    simp_rw [hpd2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hsum_pull : ∑ k : Fin (N + 1), β * (β + 2) * ((x - z₀) k) ^ 2 * (rsq x) ^ (-β / 2 - 2) =
        β * (β + 2) * (∑ k : Fin (N + 1), ((x - z₀) k) ^ 2) * (rsq x) ^ (-β / 2 - 2) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    have hnorm_sq : ∑ k : Fin (N + 1), ((x - z₀) k) ^ 2 = ‖x - z₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hsum_pull, hnorm_sq]; ring
  have hlast : partialDeriv (Fin.last N) H x = -β * verticalCoord x * (rsq x) ^ (-β / 2 - 1) := by
    rw [hpd1]; dsimp only
    rw [show (x - z₀) (Fin.last N) = verticalCoord x by simp [z₀, thinEmbed_def, verticalCoord_def]]
  have hrsq_pos : 0 < rsq x := by dsimp only [rsq]; positivity
  have hsplit_pow : (rsq x) ^ (-β / 2 - 1) = rsq x * (rsq x) ^ (-β / 2 - 2) := by
    rw [show (-β / 2 - 1 : ℝ) = 1 + (-β / 2 - 2) by ring, Real.rpow_add hrsq_pos, Real.rpow_one]
  have hcancel : (a / verticalCoord x) * (-β * verticalCoord x * (rsq x) ^ (-β / 2 - 1)) =
      -a * β * (rsq x) ^ (-β / 2 - 1) := by field_simp [hx]
  have hexp : -β / 2 - 2 = -((N : ℝ) + 3 + a) / 2 := by dsimp only [β]; ring
  have hbeta2 : β + 2 = (N : ℝ) + 1 + a := by dsimp only [β]; ring
  rw [caffarelliSilvestreOp_eq_of_verticalCoord_ne_zero hH_cd.contDiffAt hx, hΔ, hlast, hcancel,
    hsplit_pow, ← hexp, ← hbeta2]
  dsimp only [rsq, β]; push_cast; ring

private lemma caffarelliSilvestreOp_testFun_bound {N : ℕ} (a : ℝ)
    {φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hφ : IsVerticallyNeumannTestFun Set.univ φ) :
    ∃ R Cφ : ℝ, 1 ≤ R ∧ 0 ≤ Cφ ∧ AEStronglyMeasurable (caffarelliSilvestreOp a φ) volume ∧
      (∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) R →
        caffarelliSilvestreOp a φ x = 0) ∧
      (∀ x, verticalCoord x ≠ 0 →
        |caffarelliSilvestreOp a φ x| ≤ Cφ * |verticalCoord x| ^ a) := by
  obtain ⟨R₀, hR₀⟩ := hφ.2.1.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1)))
  set R := max R₀ 1; have hR1 : 1 ≤ R := le_max_right R₀ 1
  have hts : tsupport φ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  have hφ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by simp)
  have hΔ_cont : Continuous (Δ φ) := by
    have heq : Δ φ = fun x ↦ ∑ k : Fin (N + 1), partialDeriv k (partialDeriv k φ) x :=
      funext fun x ↦ laplacian_eq_sum_partialDeriv_of_contDiffAt hφ2.contDiffAt
    rw [heq]
    exact (ContDiff.sum fun k _ ↦
      PaperLib.Analysis.PDE.ContDiff.partialDeriv
        (PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ2 (m := 1) (by norm_num) k)
        (m := 0) (by norm_num) k).continuous
  have hdd_cont : Continuous (partialDeriv (Fin.last N) (partialDeriv (Fin.last N) φ)) :=
    (PaperLib.Analysis.PDE.ContDiff.partialDeriv
      (PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ2 (m := 1) (by norm_num) (Fin.last N))
      (m := 0) (by norm_num) (Fin.last N)).continuous
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn hΔ_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn hdd_cont.continuousOn
  set M₁' := max M₁ 0; set M₂' := max M₂ 0; set Cφ := M₁' + |a| * M₂'
  have hvan : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) R →
      caffarelliSilvestreOp a φ x = 0 := fun x hx ↦ by
    have h0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hts h)
    have hhl : horizontalLaplacian φ x = 0 := by
      rw [horizontalLaplacian_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h1 : partialDeriv i.castSucc φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [h0.eventually_nhds] with y hy
        rw [partialDeriv_congr_nhds i.castSucc hy, partialDeriv_zero]; rfl
      rw [partialDeriv_congr_nhds i.castSucc h1, partialDeriv_zero]
    have hvd : weightedVerticalDiv a φ x = 0 := by
      have hflux : weightedVerticalFlux a φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [h0.eventually_nhds] with y hy
        simp [weightedVerticalFlux_def, partialDeriv_congr_nhds (Fin.last N) hy]
      rw [weightedVerticalDiv_def, partialDeriv_congr_nhds (Fin.last N) hflux, partialDeriv_zero]
    rw [caffarelliSilvestreOp_def, hhl, hvd, mul_zero, add_zero]
  have hmeas : AEStronglyMeasurable (caffarelliSilvestreOp a φ) volume := by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦
        |verticalCoord x| ^ a *
          (Δ φ x + (a / verticalCoord x) * partialDeriv (Fin.last N) φ x)) :=
      ((continuous_abs.comp continuous_verticalCoord).measurable.pow_const a).mul
        (hΔ_cont.measurable.add ((measurable_const.div continuous_verticalCoord.measurable).mul
          (PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ2 (m := 1)
            (by norm_num) (Fin.last N)).continuous.measurable))
    refine hm.aestronglyMeasurable.congr ((ae_verticalCoord_ne_zero' N).mono fun x hx ↦ ?_)
    exact (caffarelliSilvestreOp_eq_of_verticalCoord_ne_zero hφ2.contDiffAt hx).symm
  refine ⟨R, Cφ, hR1, by positivity, hmeas, hvan, fun x hx ↦ ?_⟩
  by_cases hxR : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) R
  · rw [caffarelliSilvestreOp_eq_of_verticalCoord_ne_zero hφ2.contDiffAt hx, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a), mul_comm Cφ]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) a)
    have hmv : |partialDeriv (Fin.last N) φ x| ≤ M₂' * |verticalCoord x| := by
      let g : ℝ → ℝ := fun s ↦ partialDeriv (Fin.last N) φ (splitVec (horizontalProj x) s)
      let g' : ℝ → ℝ := fun s ↦
        partialDeriv (Fin.last N) (partialDeriv (Fin.last N) φ) (splitVec (horizontalProj x) s)
      have hg_deriv : ∀ s, HasDerivAt g (g' s) s := fun s ↦ by
        have hline : HasDerivAt (fun t : ℝ ↦ splitVec (horizontalProj x) t)
            (EuclideanSpace.single (Fin.last N) 1) s := by
          have hfun : (fun t : ℝ ↦ splitVec (horizontalProj x) t) =
              fun t : ℝ ↦ thinEmbed (horizontalProj x) +
                t • EuclideanSpace.single (Fin.last N) 1 := by
            ext t j; exact Fin.lastCases (by simp [thinEmbed_def])
              (fun i ↦ by simp [thinEmbed_def, Fin.castSucc_ne_last]) j
          rw [hfun]; simpa only [one_smul, id_eq] using
            ((hasDerivAt_id s).smul_const (EuclideanSpace.single (Fin.last N) (1 : ℝ))).const_add
              (thinEmbed (horizontalProj x))
        exact ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ2 (m := 1)
          (by norm_num) (Fin.last N)).differentiable
          (by simp) _).hasFDerivAt.comp_hasDerivAt s hline
      have hg0 : g 0 = 0 := by simpa [g, ← thinEmbed_def] using hφ.2.2.2 (horizontalProj x)
      have hbd : ∀ s ∈ Icc (-|verticalCoord x|) |verticalCoord x|, |g' s| ≤ M₂' := fun s hs ↦ by
        have hs_sq : s ^ 2 ≤ (verticalCoord x) ^ 2 := by
          have := abs_le.mpr hs
          nlinarith [sq_abs s, sq_abs (verticalCoord x), abs_nonneg s, abs_nonneg (verticalCoord x)]
        have hmem : splitVec (horizontalProj x) s ∈
            closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) R := by
          rw [mem_closedBall_zero_iff]
          have hnorm_x : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hxR
          have h1 := norm_splitVec_sq (horizontalProj x) s
          have h2 := norm_splitVec_sq (horizontalProj x) (verticalCoord x)
          rw [splitVec_horizontalProj_verticalCoord] at h2
          nlinarith [norm_nonneg (splitVec (horizontalProj x) s), norm_nonneg x]
        exact (hM₂ _ hmem).trans (le_max_left M₂ 0)
      simpa [g, hg0, Real.norm_eq_abs, splitVec_horizontalProj_verticalCoord] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (s := Icc (-|verticalCoord x|) |verticalCoord x|)
          (fun s _ ↦ (hg_deriv s).hasDerivWithinAt) (fun s hs ↦ by simpa using hbd s hs)
          (convex_Icc _ _) ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
          ⟨neg_abs_le _, le_abs_self _⟩
    calc |Δ φ x + (a / verticalCoord x) * partialDeriv (Fin.last N) φ x|
        ≤ |Δ φ x| + |a| / |verticalCoord x| * |partialDeriv (Fin.last N) φ x| := by
          rw [← abs_div, ← abs_mul]; exact abs_add_le _ _
      _ ≤ M₁' + |a| / |verticalCoord x| * (M₂' * |verticalCoord x|) :=
          add_le_add ((hM₁ x hxR).trans (le_max_left M₁ 0))
            (mul_le_mul_of_nonneg_left hmv (by positivity))
      _ = M₁' + |a| * M₂' := by field_simp [abs_ne_zero.mpr hx]
  · rw [hvan x hxR, abs_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) a)

private lemma exists_uniform_thinRieszKernel_mul_bound {N : ℕ} {a : ℝ} (hN : 1 ≤ N)
    (ha_gt : -1 < a) (hα : 0 < (N : ℝ) - 1 + a)
    {φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hφ : IsVerticallyNeumannTestFun Set.univ φ) :
    ∃ (C_unif : ℝ) (B : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (N + 1)) → ℝ),
      0 ≤ C_unif ∧
      (∀ y', Integrable (B y') volume ∧ ∫ x, B y' x ≤ C_unif) ∧
      (∀ y', ∀ᵐ x,
        |thinRieszKernel N a x y' * caffarelliSilvestreOp a φ x| ≤ B y' x) := by
  obtain ⟨R, Cφ, _, hCφ, _, hvan, hbd⟩ := caffarelliSilvestreOp_testFun_bound a hφ
  set β := (N : ℝ) - 1 + a; set θ := (N : ℝ) / ((N : ℝ) + 1 + a)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNa1 : (0 : ℝ) < (N : ℝ) + 1 + a := by linarith
  have hθ_pos : 0 < θ := div_pos hNpos hNa1
  have hθ_lt : θ < 1 := (div_lt_one hNa1).mpr (by linarith)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have hθβ_lt : -(N : ℝ) < -(θ * β) := by
    have hlt : θ * β < (N : ℝ) := by
      rw [show θ * β = (N : ℝ) * (β / ((N : ℝ) + 1 + a)) by dsimp only [θ]; ring]
      exact mul_lt_of_lt_one_right hNpos ((div_lt_one hNa1).mpr (by dsimp only [β]; linarith))
    linarith
  have hvert_gt : -1 < a - (1 - θ) * β := by
    have heq : 1 + (a - (1 - θ) * β) = (1 + a) * (2 / ((N : ℝ) + 1 + a)) := by
      dsimp only [θ, β]; field_simp [hNa1.ne']; ring
    linarith [mul_pos (by linarith : 0 < 1 + a) (div_pos two_pos hNa1)]
  have hs_horiz : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) < -(θ * β) := by
    rw [finrank_euclideanSpace_fin]; exact hθβ_lt
  set C₁ : ℝ := (N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) /
    ((N : ℝ) - θ * β) + volume.real (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
  set B₁ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ := fun y' x' ↦
    (ball y' 1).indicator (fun w' ↦ ‖y' - w'‖ ^ (-(θ * β))) x' +
      (closedBall (0 : EuclideanSpace ℝ (Fin N)) R).indicator (fun _ ↦ 1) x'
  set B₂ : ℝ → ℝ := (Icc (-R) R).indicator fun t ↦ |t| ^ (a - (1 - θ) * β)
  set B : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
    fun y' x ↦ Cφ * B₁ y' (horizontalProj x) * B₂ (verticalCoord x)
  have hB₂_int : Integrable B₂ volume := integrable_abs_rpow_Icc hvert_gt (by positivity)
  have hB₂_nn : ∀ t, 0 ≤ B₂ t := fun t ↦ by
    dsimp only [B₂]; by_cases ht : t ∈ Icc (-R) R
    · rw [indicator_of_mem ht]; exact Real.rpow_nonneg (abs_nonneg t) _
    · rw [indicator_of_notMem ht]
  have hB₁_int : ∀ y', Integrable (B₁ y') volume ∧ ∫ x', B₁ y' x' = C₁ := fun y' ↦ by
    have hi1 : Integrable ((ball y' 1).indicator fun w' ↦ ‖y' - w'‖ ^ (-(θ * β))) volume :=
      (TauCeti.integrableOn_norm_sub_rpow_ball hs_horiz y').integrable_indicator measurableSet_ball
    have hi2 : Integrable
        ((closedBall (0 : EuclideanSpace ℝ (Fin N)) R).indicator fun _ ↦ (1 : ℝ)) volume :=
      (integrableOn_const (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).measure_lt_top.ne
        ).integrable_indicator measurableSet_closedBall
    refine ⟨hi1.add hi2, ?_⟩
    rw [integral_add hi1 hi2, integral_indicator measurableSet_ball,
      integral_indicator measurableSet_closedBall,
      TauCeti.integral_norm_sub_rpow_ball hs_horiz zero_le_one y', finrank_euclideanSpace_fin,
      setIntegral_const, smul_eq_mul, mul_one, Real.one_rpow, one_div]
    dsimp only [C₁]; ring
  have hmp := measurePreserving_splitVec (N := N)
  have hme := (splitVecCLE (N := N)).toHomeomorph.measurableEmbedding
  refine ⟨Cφ * C₁ * ∫ t, B₂ t, B, mul_nonneg (mul_nonneg hCφ (by
    dsimp only [C₁]; exact add_nonneg (div_nonneg (by positivity) (by linarith))
      MeasureTheory.measureReal_nonneg)) (integral_nonneg hB₂_nn), fun y' ↦ ?_, fun y' ↦ ?_⟩
  · have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        (Cφ * B₁ y' p.1) * B₂ p.2) (volume.prod volume) :=
      ((hB₁_int y').1.const_mul Cφ).mul_prod hB₂_int
    have hcomp_eq : (B y' ∘ fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ splitVec p.1 p.2) =
        fun p ↦ (Cφ * B₁ y' p.1) * B₂ p.2 := funext fun ⟨x', t⟩ ↦ by simp [B]
    have hint_B : Integrable (B y') volume := by
      rw [← hmp.integrable_comp_emb hme, hcomp_eq]; exact hprod
    refine ⟨hint_B, ?_⟩
    rw [← hmp.integral_comp hme]
    change ∫ p : EuclideanSpace ℝ (Fin N) × ℝ, B y' (splitVec p.1 p.2) ∂(volume.prod volume) ≤ _
    have hcomp_eq' : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ B y' (splitVec p.1 p.2)) =
        fun p ↦ (Cφ * B₁ y' p.1) * B₂ p.2 := hcomp_eq
    rw [hcomp_eq', integral_prod_mul (f := fun x' ↦ Cφ * B₁ y' x') (g := B₂),
      integral_const_mul, (hB₁_int y').2]
  · have hae_x' : ∀ᵐ x : EuclideanSpace ℝ (Fin (N + 1)), horizontalProj x ≠ y' := by
      have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      have hpre : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ splitVec p.1 p.2) ⁻¹'
          {x | horizontalProj x = y'} = {y'} ×ˢ Set.univ := by ext ⟨x', t⟩; simp
      have hmeas_set :
          MeasurableSet {x : EuclideanSpace ℝ (Fin (N + 1)) | horizontalProj x = y'} :=
        ((isClosed_singleton (x := y')).preimage continuous_horizontalProj).measurableSet
      have hnull := hmp.measure_preimage hmeas_set.nullMeasurableSet
      rw [hpre, Measure.prod_prod] at hnull
      have hnull' : volume {x : EuclideanSpace ℝ (Fin (N + 1)) | horizontalProj x = y'} = 0 := by
        simpa using hnull.symm
      rwa [ae_iff, show {x : EuclideanSpace ℝ (Fin (N + 1)) | ¬horizontalProj x ≠ y'} =
        {x | horizontalProj x = y'} by ext x; simp]
    filter_upwards [ae_verticalCoord_ne_zero' N, hae_x'] with x hx_v hx_h
    by_cases hxR : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) R
    · have hnorm_le : ‖horizontalProj x‖ ≤ R :=
        (norm_horizontalProj_le x).trans (mem_closedBall_zero_iff.mp hxR)
      have hv_le : |verticalCoord x| ≤ R :=
        (abs_verticalCoord_le_norm x).trans (mem_closedBall_zero_iff.mp hxR)
      have hker_bd : thinRieszKernel N a x y' * |verticalCoord x| ^ a ≤
          ‖horizontalProj x - y'‖ ^ (-(θ * β)) * |verticalCoord x| ^ (a - (1 - θ) * β) := by
        have hx'pos : 0 < ‖horizontalProj x - y'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_h)
        have hvtpos : 0 < |verticalCoord x| := abs_pos.mpr hx_v
        have hprod_le : ‖horizontalProj x - y'‖ ^ θ * |verticalCoord x| ^ (1 - θ) ≤
            ‖x - thinEmbed y'‖ := by
          have h1 := Real.rpow_le_rpow hx'pos.le (norm_horizontalProj_sub_le x y') hθ_pos.le
          have h2 := Real.rpow_le_rpow hvtpos.le (abs_verticalCoord_le_norm_sub_thinEmbed x y')
            h1θ_pos.le
          have hpos_x : 0 < ‖x - thinEmbed y'‖ := hx'pos.trans_le (norm_horizontalProj_sub_le x y')
          have hsum : ‖x - thinEmbed y'‖ ^ θ * ‖x - thinEmbed y'‖ ^ (1 - θ) =
              ‖x - thinEmbed y'‖ := by
            rw [← Real.rpow_add hpos_x, add_sub_cancel, Real.rpow_one]
          exact (mul_le_mul h1 h2 (Real.rpow_nonneg hvtpos.le _)
            (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq hsum
        have hneg_pow : thinRieszKernel N a x y' ≤
            (‖horizontalProj x - y'‖ ^ θ * |verticalCoord x| ^ (1 - θ)) ^ (-β) := by
          rw [thinRieszKernel_eq]
          exact Real.rpow_le_rpow_of_nonpos (mul_pos (Real.rpow_pos_of_pos hx'pos _)
            (Real.rpow_pos_of_pos hvtpos _)) hprod_le (by linarith)
        have hsplit_rpow :
            (‖horizontalProj x - y'‖ ^ θ * |verticalCoord x| ^ (1 - θ)) ^ (-β) =
            ‖horizontalProj x - y'‖ ^ (-(θ * β)) * |verticalCoord x| ^ (-((1 - θ) * β)) := by
          rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
              (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
          congr 2 <;> ring
        rw [hsplit_rpow] at hneg_pow
        calc thinRieszKernel N a x y' * |verticalCoord x| ^ a
            ≤ (‖horizontalProj x - y'‖ ^ (-(θ * β)) * |verticalCoord x| ^ (-((1 - θ) * β))) *
                |verticalCoord x| ^ a :=
              mul_le_mul_of_nonneg_right hneg_pow (Real.rpow_nonneg (abs_nonneg _) a)
          _ = ‖horizontalProj x - y'‖ ^ (-(θ * β)) * |verticalCoord x| ^ (a - (1 - θ) * β) := by
              rw [mul_assoc, ← Real.rpow_add hvtpos]; congr 2; ring
      have hB₁_ge : ‖horizontalProj x - y'‖ ^ (-(θ * β)) ≤ B₁ y' (horizontalProj x) := by
        dsimp only [B₁]
        have hxR' : horizontalProj x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R :=
          mem_closedBall_zero_iff.mpr hnorm_le
        by_cases hball : horizontalProj x ∈ ball y' 1
        · rw [indicator_of_mem hball, indicator_of_mem hxR', norm_sub_rev]; linarith
        · rw [indicator_of_notMem hball, indicator_of_mem hxR', zero_add]
          have hge1 : 1 ≤ ‖horizontalProj x - y'‖ := by
            rw [mem_ball, dist_eq_norm, not_lt] at hball; exact hball
          exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hge1
            (by linarith [mul_pos hθ_pos hα])).trans_eq (Real.one_rpow _)
      have hB₂_eq : B₂ (verticalCoord x) = |verticalCoord x| ^ (a - (1 - θ) * β) := by
        dsimp only [B₂]; rw [indicator_of_mem (abs_le.mp hv_le)]
      calc |thinRieszKernel N a x y' * caffarelliSilvestreOp a φ x|
          = thinRieszKernel N a x y' * |caffarelliSilvestreOp a φ x| := by
            rw [abs_mul, abs_of_nonneg (thinRieszKernel_nonneg N a x y')]
        _ ≤ thinRieszKernel N a x y' * (Cφ * |verticalCoord x| ^ a) :=
            mul_le_mul_of_nonneg_left (hbd x hx_v) (thinRieszKernel_nonneg N a x y')
        _ = Cφ * (thinRieszKernel N a x y' * |verticalCoord x| ^ a) := by ring
        _ ≤ Cφ * (‖horizontalProj x - y'‖ ^ (-(θ * β)) * |verticalCoord x| ^ (a - (1 - θ) * β)) :=
            mul_le_mul_of_nonneg_left hker_bd hCφ
        _ ≤ Cφ * (B₁ y' (horizontalProj x) * B₂ (verticalCoord x)) := by
            rw [hB₂_eq]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB₁_ge
              (Real.rpow_nonneg (abs_nonneg _) _)) hCφ
        _ = B y' x := by dsimp only [B]; ring
    · rw [hvan x hxR, mul_zero, abs_zero]
      have hB₁_nn : 0 ≤ B₁ y' (horizontalProj x) := by
        dsimp only [B₁]; refine add_nonneg ?_ ?_
        · by_cases hb : horizontalProj x ∈ ball y' 1
          · rw [indicator_of_mem hb]; exact Real.rpow_nonneg (norm_nonneg _) _
          · rw [indicator_of_notMem hb]
        · by_cases hc : horizontalProj x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R
          · rw [indicator_of_mem hc]; exact zero_le_one
          · rw [indicator_of_notMem hc]
      exact mul_nonneg (mul_nonneg hCφ hB₁_nn) (hB₂_nn (verticalCoord x))

/-- **Distributional fundamental-solution pairing of `thinRieszKernel`**: for `1 ≤ N`,
`-1 < a` with `0 < N - 1 + a`, and any `φ ∈ IsVerticallyNeumannTestFun Set.univ`, the
product `thinRieszKernel N a · y' * caffarelliSilvestreOp a φ` is integrable on `ℝ^{N+1}` and
satisfies
`∫ x, thinRieszKernel N a x y' * caffarelliSilvestreOp a φ x = -thinRieszFluxConst N a * φ (y',0)`.
-/
theorem integral_thinRieszKernel_mul_caffarelliSilvestreOp {N : ℕ} {a : ℝ}
    (hN : 1 ≤ N) (ha_gt : -1 < a) (hα : 0 < (N : ℝ) - 1 + a)
    (y' : EuclideanSpace ℝ (Fin N)) {φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hφ : IsVerticallyNeumannTestFun Set.univ φ) :
    Integrable (fun x ↦ thinRieszKernel N a x y' * caffarelliSilvestreOp a φ x) volume ∧
      ∫ x, thinRieszKernel N a x y' * caffarelliSilvestreOp a φ x =
        -thinRieszFluxConst N a * φ (thinEmbed y') := by
  set β := (N : ℝ) - 1 + a; set z₀ := thinEmbed y'
  obtain ⟨_, _, _, _, hLa_meas, _, _⟩ := caffarelliSilvestreOp_testFun_bound a hφ
  obtain ⟨_, B, _, hB_int, hB_bd⟩ :=
    exists_uniform_thinRieszKernel_mul_bound hN ha_gt hα hφ
  have hint_main : Integrable (fun x ↦ thinRieszKernel N a x y' * caffarelliSilvestreOp a φ x)
      volume :=
    (hB_int y').1.mono' ((measurable_thinRieszKernel_left N a y').aestronglyMeasurable.mul hLa_meas)
      ((hB_bd y').mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx)
  refine ⟨hint_main, ?_⟩
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp only [δ]; positivity
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let H : ℕ → EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
    fun n x ↦ (‖x - z₀‖ ^ 2 + (δ n) ^ 2) ^ (-β / 2)
  have hLHS : Tendsto (fun n ↦ ∫ x, H n x * caffarelliSilvestreOp a φ x) atTop
      (𝓝 (∫ x, thinRieszKernel N a x y' * caffarelliSilvestreOp a φ x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |thinRieszKernel N a x y' * caffarelliSilvestreOp a φ x|)
      (fun n ↦ (mollifiedKernel_contDiff β (δ n) (hδ_pos n) y').continuous.aestronglyMeasurable.mul
        hLa_meas)
      hint_main.norm (fun n ↦ (ae_ne_thinEmbed N y').mono fun x hx ↦ ?_) ?_
    · have hH_nn : 0 ≤ H n x := Real.rpow_nonneg (by positivity) _
      have hH_le : H n x ≤ thinRieszKernel N a x y' := by
        have hpos : 0 < ‖x - z₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
        have hsq : (‖x - z₀‖ ^ 2) ^ (-β / 2) = thinRieszKernel N a x y' := by
          rw [← Real.rpow_natCast ‖x - z₀‖ 2, ← Real.rpow_mul (norm_nonneg _),
            thinRieszKernel_eq]; congr 1; push_cast; ring
        rw [← hsq]
        exact Real.rpow_le_rpow_of_nonpos hpos (by linarith [sq_nonneg (δ n)]) (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hH_nn,
        abs_of_nonneg (thinRieszKernel_nonneg N a x y')]
      exact mul_le_mul_of_nonneg_right hH_le (abs_nonneg _)
    · filter_upwards [ae_ne_thinEmbed N y'] with x hx
      have hpos : 0 < ‖x - z₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
      have hbase : Tendsto (fun n ↦ ‖x - z₀‖ ^ 2 + (δ n) ^ 2) atTop (𝓝 (‖x - z₀‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (hδ_tendsto.pow 2)
      have hlim : Tendsto (fun n ↦ H n x) atTop (𝓝 ((‖x - z₀‖ ^ 2) ^ (-β / 2))) :=
        (Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')).tendsto.comp hbase
      have hsq : (‖x - z₀‖ ^ 2) ^ (-β / 2) = thinRieszKernel N a x y' := by
        rw [← Real.rpow_natCast ‖x - z₀‖ 2, ← Real.rpow_mul (norm_nonneg _),
          thinRieszKernel_eq]; congr 1; push_cast; ring
      rw [hsq] at hlim; exact hlim.mul_const _
  obtain ⟨Rφ, hRφ⟩ := hφ.2.1.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1)))
  obtain ⟨Mφ, hMφ⟩ := (isCompact_closedBall 0 Rφ).exists_bound_of_continuousOn
    hφ.1.continuous.continuousOn
  have hφ_bd : ∀ z, |φ z| ≤ max Mφ 0 := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) Rφ
    · exact (hMφ z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hRφ h), abs_zero]; exact le_max_right _ _
  have hW_int := integrable_thinRieszFluxIntegrand hN ha_gt hα
  have hRHS : Tendsto (fun n ↦ -∫ z, thinRieszFluxIntegrand N a z * φ (z₀ + δ n • z)) atTop
      (𝓝 (-thinRieszFluxConst N a * φ z₀)) := by
    have hlim : Tendsto (fun n ↦ ∫ z, thinRieszFluxIntegrand N a z * φ (z₀ + δ n • z)) atTop
        (𝓝 (∫ z, thinRieszFluxIntegrand N a z * φ z₀)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun z ↦ max Mφ 0 * thinRieszFluxIntegrand N a z)
        (fun n ↦ (measurable_thinRieszFluxIntegrand N a).aestronglyMeasurable.mul
          (hφ.1.continuous.comp (by fun_prop : Continuous (fun z ↦ z₀ + δ n • z))
            ).aestronglyMeasurable)
        (hW_int.const_mul (max Mφ 0)) (fun n ↦ Eventually.of_forall fun z ↦ ?_)
        (Eventually.of_forall fun z ↦ ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (thinRieszFluxIntegrand_nonneg hα z),
          mul_comm (max Mφ 0)]
        exact mul_le_mul_of_nonneg_left (hφ_bd _) (thinRieszFluxIntegrand_nonneg hα z)
      · have harg : Tendsto (fun n ↦ z₀ + δ n • z) atTop (𝓝 z₀) := by
          simpa using tendsto_const_nhds.add (hδ_tendsto.smul_const z)
        exact tendsto_const_nhds.mul ((hφ.1.continuous.tendsto z₀).comp harg)
    have hval : ∫ z, thinRieszFluxIntegrand N a z * φ z₀ = thinRieszFluxConst N a * φ z₀ := by
      rw [integral_mul_const, thinRieszFluxConst_def]; rfl
    simpa [hval, neg_mul] using hlim.neg
  have hEq : ∀ n, ∫ x, H n x * caffarelliSilvestreOp a φ x =
      -∫ z, thinRieszFluxIntegrand N a z * φ (z₀ + δ n • z) := fun n ↦ by
    have hH_cd : ContDiff ℝ 2 (H n) :=
      (mollifiedKernel_contDiff β (δ n) (hδ_pos n) y').of_le (by simp)
    have hH_even : IsVerticallyEven (H n) := fun x ↦ by
      dsimp only [H]
      have hnorm : ‖reflectVertical x - z₀‖ = ‖x - z₀‖ := by
        calc ‖reflectVertical x - z₀‖
            = ‖reflectVertical x - reflectVertical (thinEmbed y')‖ := by
              rw [reflectVertical_thinEmbed]
          _ = ‖reflectVertical (x - thinEmbed y')‖ := by rw [← reflectVertical_sub]
          _ = ‖x - z₀‖ := norm_reflectVertical _
      rw [hnorm]
    obtain ⟨_, _, hibp⟩ := integral_mul_caffarelliSilvestreOp_eq ha_gt hH_cd hH_even hφ
    let F : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun x ↦
      thinRieszFluxIntegrand N a ((δ n)⁻¹ • (x - z₀)) * φ x * (δ n) ^ (-((N : ℝ) + 1))
    have hcongr : (fun x ↦ caffarelliSilvestreOp a (H n) x * φ x) =ᵐ[volume] fun x ↦ -F x := by
      filter_upwards [ae_verticalCoord_ne_zero' N] with x hx
      rw [caffarelliSilvestreOp_mollifiedKernel (hδ_pos n) y' hx]
      have hδn := hδ_pos n
      have hvc : |verticalCoord ((δ n)⁻¹ • (x - z₀))| ^ a =
          (δ n) ^ (-a) * |verticalCoord x| ^ a := by
        rw [verticalCoord_smul, verticalCoord_sub, verticalCoord_thinEmbed, sub_zero, abs_mul,
          abs_of_pos (inv_pos.mpr hδn), Real.mul_rpow (inv_pos.mpr hδn).le (abs_nonneg _),
          Real.inv_rpow hδn.le, Real.rpow_neg hδn.le]
      have hnorm : (‖(δ n)⁻¹ • (x - z₀)‖ ^ 2 + 1) ^ (-((N : ℝ) + 3 + a) / 2) =
          (δ n) ^ ((N : ℝ) + 3 + a) *
            (‖x - z₀‖ ^ 2 + (δ n) ^ 2) ^ (-((N : ℝ) + 3 + a) / 2) := by
        have h1 : ‖(δ n)⁻¹ • (x - z₀)‖ ^ 2 + 1 =
            (δ n) ^ (-2 : ℝ) * (‖x - z₀‖ ^ 2 + (δ n) ^ 2) := by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδn).le, mul_pow, inv_pow,
            show (δ n) ^ (-2 : ℝ) = ((δ n) ^ 2)⁻¹ from by
              rw [Real.rpow_neg hδn.le, Real.rpow_two]]
          field_simp [hδn.ne']
        have h2 : ((δ n) ^ (-2 : ℝ)) ^ (-((N : ℝ) + 3 + a) / 2) = (δ n) ^ ((N : ℝ) + 3 + a) := by
          rw [← Real.rpow_mul hδn.le]; congr 1; ring
        rw [h1, Real.mul_rpow (Real.rpow_nonneg hδn.le _) (by positivity), h2]
      have hpow_comb : (δ n) ^ (-a) * (δ n) ^ ((N : ℝ) + 3 + a) * (δ n) ^ (-((N : ℝ) + 1)) =
          (δ n) ^ 2 := by
        rw [← Real.rpow_add hδn, ← Real.rpow_add hδn, ← Real.rpow_natCast (δ n) 2]
        congr 1; push_cast; ring
      dsimp only [F, thinRieszFluxIntegrand]; rw [hvc, hnorm]
      calc -β * ((N : ℝ) + 1 + a) * (δ n) ^ 2 * |verticalCoord x| ^ a *
            (‖x - z₀‖ ^ 2 + (δ n) ^ 2) ^ (-((N : ℝ) + 3 + a) / 2) * φ x
          = -(((N : ℝ) - 1 + a) * ((N : ℝ) + 1 + a) * |verticalCoord x| ^ a *
              (‖x - z₀‖ ^ 2 + (δ n) ^ 2) ^ (-((N : ℝ) + 3 + a) / 2) * φ x * (δ n) ^ 2) := by
            dsimp only [β]; ring
        _ = -(((N : ℝ) - 1 + a) * ((N : ℝ) + 1 + a) * ((δ n) ^ (-a) * |verticalCoord x| ^ a) *
              ((δ n) ^ ((N : ℝ) + 3 + a) *
                (‖x - z₀‖ ^ 2 + (δ n) ^ 2) ^ (-((N : ℝ) + 3 + a) / 2)) *
              φ x * (δ n) ^ (-((N : ℝ) + 1))) := by
            rw [← hpow_comb]; ring
    have hcov : ∫ x, F x = ∫ z, thinRieszFluxIntegrand N a z * φ (z₀ + δ n • z) := by
      have hleft : ∫ x, F x = ∫ w, F (z₀ + w) := (integral_add_left_eq_self F z₀).symm
      have hsmul : ∫ z, F (z₀ + δ n • z) =
          ((δ n) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))))⁻¹ • ∫ w, F (z₀ + w) :=
        Measure.integral_comp_smul_of_nonneg (μ := volume) (fun w ↦ F (z₀ + w)) (δ n)
          (hR := (hδ_pos n).le)
      rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
      have hpow_nat : (δ n) ^ (N + 1) * (δ n) ^ (-((N : ℝ) + 1)) = 1 := by
        rw [← Real.rpow_natCast (δ n) (N + 1), ← Real.rpow_add (hδ_pos n)]
        push_cast; rw [add_neg_cancel, Real.rpow_zero]
      have hF_eval : ∀ z, (δ n) ^ (N + 1) * F (z₀ + δ n • z) =
          thinRieszFluxIntegrand N a z * φ (z₀ + δ n • z) := fun z ↦ by
        dsimp only [F]; rw [add_sub_cancel_left, inv_smul_smul₀ (hδ_pos n).ne']
        calc (δ n) ^ (N + 1) * (thinRieszFluxIntegrand N a z * φ (z₀ + δ n • z) *
              (δ n) ^ (-((N : ℝ) + 1)))
            = (thinRieszFluxIntegrand N a z * φ (z₀ + δ n • z)) *
                ((δ n) ^ (N + 1) * (δ n) ^ (-((N : ℝ) + 1))) := by ring
          _ = thinRieszFluxIntegrand N a z * φ (z₀ + δ n • z) := by rw [hpow_nat, mul_one]
      have hmul_eq : ∫ w, F (z₀ + w) = (δ n) ^ (N + 1) * ∫ z, F (z₀ + δ n • z) := by
        rw [hsmul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (N + 1) (hδ_pos n).ne'), one_mul]
      rw [hleft, hmul_eq, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall hF_eval)
    rw [hibp, integral_congr_ae hcongr, integral_neg, hcov]
  exact tendsto_nhds_unique hLHS (hRHS.congr fun n ↦ (hEq n).symm)

end FundamentalSolution

/-! ### Global Supersolution and Surface-Measure Equations for `thinRieszPotential` -/

section SurfaceMeasurePDE

private lemma integrable_and_integral_thinRieszPotential_mul_caffarelliSilvestreOp
    {N : ℕ} {a M : ℝ} (hN : 1 ≤ N) (ha_gt : -1 < a)
    (hα : 0 < (N : ℝ) - 1 + a) {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK_meas : MeasurableSet K) (hK_bdd : Bornology.IsBounded K)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict K))
    (hf_bdd : ∀ y' ∈ K, |f y'| ≤ M)
    {φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hφ : IsVerticallyNeumannTestFun Set.univ φ) :
    Integrable (fun x ↦ thinRieszPotential N a K f x * caffarelliSilvestreOp a φ x) volume ∧
      ∫ x, thinRieszPotential N a K f x * caffarelliSilvestreOp a φ x =
        -thinRieszFluxConst N a * ∫ y' in K, f y' * φ (thinEmbed y') := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp [thinRieszPotential_empty]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf_bdd y₀ hy₀)
  obtain ⟨_, _, _, _, hLa_meas, _, _⟩ := caffarelliSilvestreOp_testFun_bound a hφ
  obtain ⟨C_unif, _, _, hB_int, hB_bd⟩ :=
    exists_uniform_thinRieszKernel_mul_bound hN ha_gt hα hφ
  set β := (N : ℝ) - 1 + a
  have hker_joint : Measurable
      (fun p : EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin N) ↦
        thinRieszKernel N a p.1 p.2) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin N) ↦
        thinRieszKernel N a p.1 p.2) =
        fun p ↦ ‖p.1 - thinEmbed p.2‖ ^ (-β) := funext fun ⟨x, y'⟩ ↦ thinRieszKernel_eq N a x y'
    rw [heq]
    exact (continuous_norm.comp
      (continuous_fst.sub (continuous_thinEmbed.comp continuous_snd))).measurable.pow_const (-β)
  let F : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x y' ↦ f y' * (thinRieszKernel N a x y' * caffarelliSilvestreOp a φ x)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod (volume.restrict K)) :=
    hf_meas.comp_snd.mul (hker_joint.aestronglyMeasurable.mul hLa_meas.comp_fst)
  have hF_slice : ∀ y' : EuclideanSpace ℝ (Fin N), Integrable (fun x ↦ F x y') volume := fun y' ↦
    (integral_thinRieszKernel_mul_caffarelliSilvestreOp hN ha_gt hα y' hφ).1.const_mul (f y')
  have hF_norm_int : Integrable (fun y' ↦ ∫ x, ‖F x y'‖ ∂volume) (volume.restrict K) := by
    refine (integrableOn_const (C := M * C_unif) hK_bdd.measure_lt_top.ne).mono'
      hF_meas.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem hK_meas] with y' hy'
    have hnorm_eq : ‖∫ x, ‖F x y'‖ ∂volume‖ = |f y'| *
        ∫ x, |thinRieszKernel N a x y' * caffarelliSilvestreOp a φ x| ∂volume := by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp_rw [F, Real.norm_eq_abs, abs_mul]; exact integral_const_mul |f y'| _
    have hint_k : Integrable (fun x ↦ |thinRieszKernel N a x y' * caffarelliSilvestreOp a φ x|)
        volume :=
      (integral_thinRieszKernel_mul_caffarelliSilvestreOp hN ha_gt hα y' hφ).1.norm
    have hbound_y' :
        ∫ x, |thinRieszKernel N a x y' * caffarelliSilvestreOp a φ x| ∂volume ≤ C_unif :=
      (integral_mono_ae hint_k (hB_int y').1 (hB_bd y')).trans (hB_int y').2
    rw [hnorm_eq]
    exact mul_le_mul (hf_bdd y' hy') hbound_y' (integral_nonneg fun _ ↦ abs_nonneg _) hM
  have hF_prod : Integrable (Function.uncurry F) (volume.prod (volume.restrict K)) :=
    (integrable_prod_iff' hF_meas).mpr ⟨Eventually.of_forall hF_slice, hF_norm_int⟩
  have hint_left : Integrable (fun x ↦ thinRieszPotential N a K f x * caffarelliSilvestreOp a φ x)
      volume := by
    have heq : (fun x ↦ ∫ y' in K, F x y') =
        fun x ↦ thinRieszPotential N a K f x * caffarelliSilvestreOp a φ x := funext fun x ↦ by
      simp_rw [F, ← mul_assoc, integral_mul_const, thinRieszPotential_def]
    rw [← heq]; exact hF_prod.integral_prod_left
  refine ⟨hint_left, ?_⟩
  have hswap := integral_integral_swap hF_prod
  have hL : (∫ x, ∫ y' in K, F x y') =
      ∫ x, thinRieszPotential N a K f x * caffarelliSilvestreOp a φ x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp_rw [F, ← mul_assoc, integral_mul_const, thinRieszPotential_def])
  have hR : (∫ y' in K, ∫ x, F x y') =
      -thinRieszFluxConst N a * ∫ y' in K, f y' * φ (thinEmbed y') := by
    calc ∫ y' in K, ∫ x, F x y'
        = ∫ y' in K, f y' * ∫ x, thinRieszKernel N a x y' * caffarelliSilvestreOp a φ x :=
          setIntegral_congr_fun hK_meas fun y' _ ↦ integral_const_mul (f y') _
      _ = ∫ y' in K, f y' * (-thinRieszFluxConst N a * φ (thinEmbed y')) :=
          setIntegral_congr_fun hK_meas fun y' _ ↦ by
            rw [(integral_thinRieszKernel_mul_caffarelliSilvestreOp hN ha_gt hα y' hφ).2]
      _ = -thinRieszFluxConst N a * ∫ y' in K, f y' * φ (thinEmbed y') := by
          rw [← integral_const_mul]; refine setIntegral_congr_fun hK_meas fun y' _ ↦ by ring
  rw [← hL, ← hR]; exact hswap

/-- **Global Neumann-tested distributional `L_a`-supersolution property of nonnegative surface
Riesz potentials**: for `1 ≤ N`, `-1 < a` with `0 < N - 1 + a`, bounded measurable `K ⊆ ℝ^N`,
and nonnegative bounded a.e. strongly measurable density `f` on `K`, `thinRieszPotential N a K f`
is a global Neumann-tested distributional `L_a`-supersolution on `ℝ^{N+1}`. -/
theorem isDistributionalLaSupersol_thinRieszPotential {N : ℕ} {a M : ℝ}
    (hN : 1 ≤ N) (ha_gt : -1 < a) (hα : 0 < (N : ℝ) - 1 + a)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK_meas : MeasurableSet K)
    (hK_bdd : Bornology.IsBounded K) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict K))
    (hf_nn : ∀ y' ∈ K, 0 ≤ f y') (hf_bdd : ∀ y' ∈ K, |f y'| ≤ M) :
    IsNeumannDistributionalLaSupersol a Set.univ (thinRieszPotential N a K f) := by
  intro φ hφ hφ_nn
  obtain ⟨hint, heq⟩ := integrable_and_integral_thinRieszPotential_mul_caffarelliSilvestreOp
    hN ha_gt hα hK_meas hK_bdd hf_meas hf_bdd hφ
  refine ⟨hint, heq ▸ ?_⟩
  have hflux : 0 < thinRieszFluxConst N a := thinRieszFluxConst_pos hN ha_gt hα
  have hint_pos : 0 ≤ ∫ y' in K, f y' * φ (thinEmbed y') :=
    setIntegral_nonneg hK_meas fun y' hy' ↦ mul_nonneg (hf_nn y' hy') (hφ_nn (thinEmbed y'))
  nlinarith

/-- **Surface-measure equation for normalized surface Riesz potentials**: for `1 ≤ N`,
`-1 < a` with `0 < N - 1 + a`, bounded measurable `K ⊆ ℝ^N`, and bounded a.e. strongly
measurable `g` on `K`, the normalized surface Riesz potential
`thinRieszPotential N a K (fun y' ↦ -2 * (thinRieszFluxConst N a)⁻¹ * g y')` solves
`L_a v = 2 g H^N ⌞ (thinEmbed '' K)` globally in the Neumann-tested distributional sense. -/
theorem satisfiesSurfaceMeasureLa_thinRieszPotential {N : ℕ} {a M : ℝ}
    (hN : 1 ≤ N) (ha_gt : -1 < a) (hα : 0 < (N : ℝ) - 1 + a)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK_meas : MeasurableSet K)
    (hK_bdd : Bornology.IsBounded K) {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict K))
    (hg_bdd : ∀ y' ∈ K, |g y'| ≤ M) :
    SatisfiesNeumannSurfaceMeasureLa a Set.univ
      (thinRieszPotential N a K (fun y' ↦ -2 * (thinRieszFluxConst N a)⁻¹ * g y'))
      K (fun y' ↦ 2 * g y') := by
  intro φ hφ
  set c := -2 * (thinRieszFluxConst N a)⁻¹
  have hc_meas : AEStronglyMeasurable (fun y' ↦ c * g y') (volume.restrict K) :=
    hg_meas.const_mul c
  have hc_bdd : ∀ y' ∈ K, |c * g y'| ≤ |c| * M := fun y' hy' ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg_bdd y' hy') (abs_nonneg c)
  obtain ⟨hint, heq⟩ := integrable_and_integral_thinRieszPotential_mul_caffarelliSilvestreOp
    hN ha_gt hα hK_meas hK_bdd hc_meas hc_bdd hφ
  have hflux_ne : thinRieszFluxConst N a ≠ 0 := (thinRieszFluxConst_pos hN ha_gt hα).ne'
  obtain ⟨Rφ, hRφ⟩ := hφ.2.1.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1)))
  obtain ⟨Mφ, hMφ⟩ := (isCompact_closedBall 0 Rφ).exists_bound_of_continuousOn
    hφ.1.continuous.continuousOn
  have hφ_bd : ∀ y', |φ (thinEmbed y')| ≤ max Mφ 0 := fun y' ↦ by
    by_cases hz : thinEmbed y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) Rφ
    · exact (hMφ _ hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hRφ h), abs_zero]; exact le_max_right _ _
  have hint_surf : IntegrableOn (fun y' ↦ 2 * g y' * φ (thinEmbed y')) K volume := by
    rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · simp
    have hM : 0 ≤ M := (abs_nonneg _).trans (hg_bdd y₀ hy₀)
    refine (integrableOn_const (C := 2 * M * max Mφ 0) hK_bdd.measure_lt_top.ne).mono'
      ((hg_meas.const_mul 2).mul
        (hφ.1.continuous.comp continuous_thinEmbed).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hK_meas] with y' hy'
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hg_bdd y' hy') (by norm_num)) (hφ_bd y')
      (abs_nonneg _) (by positivity)
  refine ⟨hint, hint_surf, ?_⟩
  rw [heq, ← integral_const_mul]
  refine setIntegral_congr_fun hK_meas fun y' _ ↦ ?_
  dsimp only [c]; field_simp [hflux_ne]

end SurfaceMeasurePDE

/-! ### Hypothesis-Sharpness Counterexamples When `a ≥ 1` -/

section SharpnessCounterexamples

/-- **Blow-up of the surface Riesz potential on `ball 0 1` when `a ≥ 1`**: for `1 ≤ N` and
`1 ≤ a`, `thinRieszPotential N a (ball 0 1) (fun _ ↦ 1) (splitVec 0 t) → +∞` as `t → 0⁺`. -/
theorem tendsto_thinRieszPotential_ball_atTop_of_one_le {N : ℕ} {a : ℝ} (hN : 1 ≤ N)
    (ha : 1 ≤ a) :
    Tendsto (fun t : ℝ ↦
        thinRieszPotential N a (ball (0 : EuclideanSpace ℝ (Fin N)) 1) (fun _ ↦ 1) (splitVec 0 t))
      (𝓝[>] 0) atTop := by
  have := nontrivial_euclidean_of_one_le hN
  set B : Set (EuclideanSpace ℝ (Fin N)) := ball 0 1
  set β : ℝ := (N : ℝ) - 1 + a
  set volB : ℝ := volume.real B
  have hvolB_pos : 0 < volB := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne' measure_ball_lt_top.ne
  have hgeo_pos : 0 < 1 - (2 : ℝ)⁻¹ ^ N := by
    have hpow_le : (2 : ℝ)⁻¹ ^ N ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
    linarith [show (2 : ℝ)⁻¹ ^ 1 = 1 / 2 by norm_num]
  set c : ℝ := (2 : ℝ) ^ (-β) * (1 - (2 : ℝ)⁻¹ ^ N) * volB
  have hc_pos : 0 < c := mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hgeo_pos) hvolB_pos
  let A : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun k ↦
    ball 0 ((2 : ℝ) ^ (-(k : ℝ))) \ ball 0 ((2 : ℝ) ^ (-((k : ℝ) + 1)))
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ measurableSet_ball.diff measurableSet_ball
  have hA_sub : ∀ k, A k ⊆ B := fun k y' hy' ↦ ball_subset_ball
    ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -(k : ℝ) ≤ 0)).trans_eq
      (Real.rpow_zero 2)) hy'.1
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij; wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine Set.disjoint_left.mpr fun y' hyi hyj ↦ hyi.2 (ball_subset_ball
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by
        have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith)) hyj.1)
  have hA_vol : ∀ k, volume.real (A k) = (1 - (2 : ℝ)⁻¹ ^ N) * volB * (2 : ℝ) ^ (-(k : ℝ) * N) :=
    fun k ↦ by
    set r₁ : ℝ := (2 : ℝ) ^ (-(k : ℝ)); set r₂ : ℝ := (2 : ℝ) ^ (-((k : ℝ) + 1))
    have hr₁ : 0 < r₁ := Real.rpow_pos_of_pos two_pos _
    have hr₂ : 0 < r₂ := Real.rpow_pos_of_pos two_pos _
    have hr₂_eq : r₂ = r₁ / 2 := by
      dsimp only [r₁, r₂]
      rw [show -((k : ℝ) + 1) = -(k : ℝ) + (-1) by ring, Real.rpow_add two_pos,
        Real.rpow_neg_one, div_eq_mul_inv]
    have hsub_ball : ball (0 : EuclideanSpace ℝ (Fin N)) r₂ ⊆ ball 0 r₁ :=
      ball_subset_ball (by rw [hr₂_eq]; linarith)
    have hdiff : volume.real (A k) =
        volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) r₁) -
          volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) r₂) := by
      dsimp only [A]
      rw [measureReal_def, measure_sdiff hsub_ball measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, ENNReal.toReal_sub_of_le (measure_mono hsub_ball)
        measure_ball_lt_top.ne, measureReal_def, measureReal_def]
    have hb1 : volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) r₁) = r₁ ^ N * volB := by
      rw [measureReal_def, Measure.addHaar_ball_of_pos volume 0 hr₁, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr₁.le N), ← measureReal_def]
    have hb2 : volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) r₂) = r₂ ^ N * volB := by
      rw [measureReal_def, Measure.addHaar_ball_of_pos volume 0 hr₂, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr₂.le N), ← measureReal_def]
    rw [hdiff, hb1, hb2, hr₂_eq, div_pow, show r₁ ^ N / 2 ^ N = r₁ ^ N * (2 : ℝ)⁻¹ ^ N by
      rw [inv_pow, div_eq_mul_inv]]
    have hrpow : r₁ ^ N = (2 : ℝ) ^ (-(k : ℝ) * N) := by
      dsimp only [r₁]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(k : ℝ))) N, ← Real.rpow_mul two_pos.le]
    rw [hrpow]; ring
  rw [Filter.tendsto_atTop]; intro M
  obtain ⟨K, hK⟩ := exists_nat_ge (M / c)
  set δ := (2 : ℝ) ^ (-((K + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos two_pos _
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT hδ_pos) fun t ht ↦ ?_
  have ht_pos : 0 < t := ht.1; have ht_lt : t < δ := ht.2
  have hint_B : IntegrableOn (fun y' ↦ (1 : ℝ) * thinRieszKernel N a (splitVec 0 t) y') B
      volume := by
    refine (integrableOn_const (C := t ^ (-β)) measure_ball_lt_top.ne).mono'
      (measurable_const.mul
        (measurable_thinRieszKernel_right N a (splitVec 0 t))).aestronglyMeasurable
      (Eventually.of_forall fun y' ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (thinRieszKernel_nonneg N a (splitVec 0 t) y'),
      thinRieszKernel_eq]
    have hge : t ≤ ‖splitVec (0 : EuclideanSpace ℝ (Fin N)) t - thinEmbed y'‖ := by
      have h1 := abs_verticalCoord_le_norm_sub_thinEmbed (splitVec 0 t) y'
      rwa [verticalCoord_splitVec, abs_of_pos ht_pos] at h1
    exact Real.rpow_le_rpow_of_nonpos ht_pos hge (by linarith)
  have hshell_le : ∀ k < K, c ≤
      ∫ y' in A k, (1 : ℝ) * thinRieszKernel N a (splitVec 0 t) y' := fun k hk ↦ by
    have ht_le_k : t ≤ (2 : ℝ) ^ (-((k : ℝ) + 1)) := by
      have hle : (k : ℝ) + 1 ≤ ((K + 1 : ℕ) : ℝ) := by
        have : k + 1 ≤ K + 1 := Nat.succ_le_succ hk.le; exact_mod_cast this
      exact ht_lt.le.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
    have hpt : ∀ y' ∈ A k, (2 : ℝ) ^ (-β) * (2 : ℝ) ^ ((k : ℝ) * β) ≤
        (1 : ℝ) * thinRieszKernel N a (splitVec 0 t) y' := fun y' hy' ↦ by
      have hlow : (2 : ℝ) ^ (-((k : ℝ) + 1)) ≤ ‖y'‖ := by
        have h2 := hy'.2; rw [mem_ball, dist_zero_right, not_lt] at h2; exact h2
      have hhigh : ‖y'‖ < (2 : ℝ) ^ (-(k : ℝ)) := by
        have h1 := hy'.1; rwa [mem_ball, dist_zero_right] at h1
      have hnorm_sq : ‖splitVec (0 : EuclideanSpace ℝ (Fin N)) t - thinEmbed y'‖ ^ 2 =
          ‖y'‖ ^ 2 + t ^ 2 := by
        rw [norm_sub_thinEmbed_sq, horizontalProj_splitVec, verticalCoord_splitVec, zero_sub,
          norm_neg]
      have hnorm_le : ‖splitVec (0 : EuclideanSpace ℝ (Fin N)) t - thinEmbed y'‖ ≤
          2 * (2 : ℝ) ^ (-(k : ℝ)) := by
        have ht_le_y : t ≤ ‖y'‖ := ht_le_k.trans hlow
        have hsq_le : ‖splitVec (0 : EuclideanSpace ℝ (Fin N)) t - thinEmbed y'‖ ^ 2 ≤
            (2 * (2 : ℝ) ^ (-(k : ℝ))) ^ 2 := by
          rw [hnorm_sq]; nlinarith [norm_nonneg y', hhigh.le, ht_le_y, ht_pos]
        nlinarith [hsq_le, norm_nonneg (splitVec (0 : EuclideanSpace ℝ (Fin N)) t - thinEmbed y'),
          Real.rpow_nonneg two_pos.le (-(k : ℝ))]
      have hnorm_pos : 0 < ‖splitVec (0 : EuclideanSpace ℝ (Fin N)) t - thinEmbed y'‖ := by
        have h1 := abs_verticalCoord_le_norm_sub_thinEmbed (splitVec 0 t) y'
        rw [verticalCoord_splitVec, abs_of_pos ht_pos] at h1; exact lt_of_lt_of_le ht_pos h1
      rw [one_mul, thinRieszKernel_eq]
      have heq : (2 * (2 : ℝ) ^ (-(k : ℝ))) ^ (-β) = (2 : ℝ) ^ (-β) * (2 : ℝ) ^ ((k : ℝ) * β) := by
        rw [Real.mul_rpow two_pos.le (Real.rpow_nonneg two_pos.le _),
          ← Real.rpow_mul two_pos.le]; congr 2; ring
      exact heq ▸ Real.rpow_le_rpow_of_nonpos hnorm_pos hnorm_le (by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        dsimp only [β]; linarith)
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦
        (2 : ℝ) ^ (-β) * (2 : ℝ) ^ ((k : ℝ) * β)) (A k) volume :=
      integrableOn_const ((measure_mono (hA_sub k)).trans_lt measure_ball_lt_top).ne
    have hmono := setIntegral_mono_ae_restrict hconst_int (hint_B.mono_set (hA_sub k))
      ((ae_restrict_mem (hA_meas k)).mono hpt)
    rw [setIntegral_const, smul_eq_mul, hA_vol k] at hmono
    have hexp_ge : 1 ≤ (2 : ℝ) ^ ((k : ℝ) * (β - N)) := by
      simpa [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_nonneg (Nat.cast_nonneg k) (by dsimp only [β]; linarith))
    have hcalc : (1 - (2 : ℝ)⁻¹ ^ N) * volB * (2 : ℝ) ^ (-(k : ℝ) * N) *
          ((2 : ℝ) ^ (-β) * (2 : ℝ) ^ ((k : ℝ) * β)) =
        c * (2 : ℝ) ^ ((k : ℝ) * (β - N)) := by
      have hadd : (2 : ℝ) ^ (-(k : ℝ) * N) * (2 : ℝ) ^ ((k : ℝ) * β) =
          (2 : ℝ) ^ ((k : ℝ) * (β - N)) := by rw [← Real.rpow_add two_pos]; congr 1; ring
      dsimp only [c]; rw [← hadd]; ring
    rw [hcalc] at hmono
    exact (mul_le_mul_of_nonneg_left hexp_ge hc_pos.le).trans' (by rw [mul_one]) |>.trans hmono
  have hunion_sub : ⋃ k ∈ Finset.range K, A k ⊆ B := iUnion₂_subset fun k _ ↦ hA_sub k
  have hmono_set := setIntegral_mono_set hint_B (ae_of_all _ fun y' ↦
    mul_nonneg zero_le_one (thinRieszKernel_nonneg N a _ y')) hunion_sub.eventuallySubset
  have hbiUnion := integral_biUnion_finset (Finset.range K) (fun k _ ↦ hA_meas k)
    (hA_disj.set_pairwise _) (fun k _ ↦ hint_B.mono_set (hA_sub k))
  have hsum : (K : ℝ) * c ≤
      ∑ k ∈ Finset.range K, ∫ y' in A k, (1 : ℝ) * thinRieszKernel N a (splitVec 0 t) y' := by
    rw [show (K : ℝ) * c = ∑ _ ∈ Finset.range K, c by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    exact Finset.sum_le_sum fun k hk ↦ hshell_le k (Finset.mem_range.mp hk)
  have hM_le : M ≤ (K : ℝ) * c :=
    calc M = (M / c) * c := (div_mul_cancel₀ M hc_pos.ne').symm
      _ ≤ (K : ℝ) * c := mul_le_mul_of_nonneg_right hK hc_pos.le
  change M ≤ thinRieszPotential N a B (fun _ ↦ 1) (splitVec 0 t)
  rw [thinRieszPotential_def]
  exact hM_le.trans (hsum.trans (hbiUnion ▸ hmono_set))

/-- **Failure of continuity of surface Riesz potentials when `a ≥ 1`**: for `1 ≤ N` and `1 ≤ a`,
the surface Riesz potential of the constant unit density on `ball 0 1` is not continuous on
`ℝ^{N+1}`, showing sharpness of `ha_lt : a < 1` in `continuous_thinRieszPotential`. -/
theorem not_continuous_thinRieszPotential_ball_of_one_le {N : ℕ} {a : ℝ} (hN : 1 ≤ N)
    (ha : 1 ≤ a) :
    ¬ Continuous (thinRieszPotential N a (ball (0 : EuclideanSpace ℝ (Fin N)) 1) (fun _ ↦ 1)) := by
  intro hcont
  have htend_atTop := tendsto_thinRieszPotential_ball_atTop_of_one_le hN ha
  have hline : Tendsto (fun t : ℝ ↦ splitVec (0 : EuclideanSpace ℝ (Fin N)) t) (𝓝[>] 0)
      (𝓝 (splitVec (0 : EuclideanSpace ℝ (Fin N)) 0)) :=
    ((continuous_splitVec.comp (continuous_const.prodMk continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  exact not_tendsto_atTop_of_tendsto_nhds ((hcont.tendsto _).comp hline) htend_atTop

end SharpnessCounterexamples

end PaperLib.Analysis.PDE.CaffarelliSilvestre
