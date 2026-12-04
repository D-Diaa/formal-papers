module

public import PaperLib.NumericalAnalysis.FiniteElement.AveragedTaylorPoly
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Convex.Measure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Convex Bramble–Hilbert Approximation in `TauCeti.Wkp`

Establishes the quantitative Dupont–Scott / Bramble–Hilbert polynomial approximation error
estimates in `TauCeti.Wkp` for integers `m ≥ 1` on bounded convex open domains `Ω ⊆ ℝ^n`
containing an open ball `Metric.ball x₀ ρ` (`0 < ρ`) and having diameter `Metric.diam Ω ≤ d`
(`0 < d`), under standard Lean axioms.

* For `1 ≤ p < ∞` and any `u : TauCeti.Wkp volume Ω p m`, a single polynomial
  `P : MvPolynomial (Fin n) ℝ` of total degree at most `m - 1` (and its Sobolev representative `w`)
  approximates `u` simultaneously across all derivative orders `i < m` in the `TauCeti.Wkp`
  seminorm with explicit constant `dupontScottConst n m i (d / ρ) * d ^ (m - i)` times the
  `m`-th order seminorm `TauCeti.Wkp.seminorm m m le_rfl u` (and uniformly in `(n, γ)` whenever
  `d / ρ ≤ γ`).
* For `p = ∞` and any `u : TauCeti.Wkp volume Ω ⊤ m` represented almost everywhere on `Ω` by a
  `ContDiffOn ℝ m f Ω` function `f`, the averaged Taylor polynomial realizes both the sharp
  `W^{i, ∞}(Ω)` seminorm bound and the pointwise `‖iteratedFDeriv ℝ i (f - P) x‖` bound with
  constant `((m - i)! )⁻¹ * d ^ (m - i)` times `TauCeti.Wkp.seminorm m m le_rfl u` for all `i < m`,
  specializing at `i = 0` to the uniform `L^∞(Ω)` estimate.

## Main declarations

* `PaperLib.NumericalAnalysis.FiniteElement.dupontScottConst`,
  `PaperLib.NumericalAnalysis.FiniteElement.dupontScottConst_def`,
  `PaperLib.NumericalAnalysis.FiniteElement.dupontScottConst_pos`,
  `PaperLib.NumericalAnalysis.FiniteElement.dupontScottConst_mono`.
* `PaperLib.NumericalAnalysis.FiniteElement.norm_iteratedFDeriv_sub_averagedTaylorPoly_le`,
  `PaperLib.NumericalAnalysis.FiniteElement.lpNorm_iteratedFDeriv_sub_averagedTaylorPoly_le`.
* `PaperLib.NumericalAnalysis.FiniteElement.exists_poly_sub_wkp_seminorm_le_of_convex`,
  `PaperLib.NumericalAnalysis.FiniteElement.exists_chunkiness_const_poly_sub_wkp_seminorm_le`.
* `PaperLib.NumericalAnalysis.FiniteElement.exists_poly_sub_wkp_top_seminorm_le_of_convex`,
  `PaperLib.NumericalAnalysis.FiniteElement.exists_poly_sub_eLpNorm_top_le_of_convex`.

## References

* T. Dupont and R. Scott, *Polynomial approximation of functions in Sobolev spaces*,
  Math. Comp. 34 (1980), no. 150, 441–463, DOI `10.1090/s0025-5718-1980-0559195-7`.
* J. H. Bramble and S. R. Hilbert, *Estimation of linear functionals on Sobolev spaces with
  application to Fourier transforms and spline interpolation*, SIAM J. Numer. Anal. 7 (1970),
  no. 1, 112–124, DOI `10.1137/0707006`.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, New York, 2008, ISBN `978-0-387-75933-3`, DOI `10.1007/978-0-387-75934-0`.
* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer, Cham,
  2021, ISBN `978-3-030-56340-0`, DOI `10.1007/978-3-030-56341-7`.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Nat

open _root_.FiniteElement (averagedTaylorPoly averagedTaylorPoly_def
  exists_mvPolynomial_averagedTaylorPoly_of_contDiffOn contDiff_averagedTaylorPoly_of_contDiffOn
  iteratedFDeriv_averagedTaylorPoly_eq iteratedFDeriv_averagedTaylorPoly_eq_zero)

namespace PaperLib.NumericalAnalysis.FiniteElement

/-! ### 1. Dimensionless Dupont–Scott Constant and Integral Remainder Bounds -/

section BrambleHilbert

open scoped Topology

section DupontScottConst

/-- Explicit dimensionless Dupont–Scott constant
`((m - i - 1)!)⁻¹ * (2 ^ n * (1 + (2 * γ) ^ n))` depending only on the ambient dimension `n`,
approximation order `m`, derivative order `i`, and chunkiness ratio `γ = d / ρ`. -/
@[expose] def dupontScottConst (n m i : ℕ) (γ : ℝ) : ℝ :=
  ((m - i - 1).factorial : ℝ)⁻¹ * (2 ^ n * (1 + (2 * γ) ^ n))

/-- Definitional expansion of `dupontScottConst`. -/
theorem dupontScottConst_def (n m i : ℕ) (γ : ℝ) :
    dupontScottConst n m i γ = ((m - i - 1).factorial : ℝ)⁻¹ * (2 ^ n * (1 + (2 * γ) ^ n)) :=
  rfl

/-- `dupontScottConst` is strictly positive whenever `0 ≤ γ`. -/
theorem dupontScottConst_pos {n m i : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < dupontScottConst n m i γ := by
  dsimp only [dupontScottConst]; positivity

/-- `dupontScottConst` is monotone nondecreasing in the chunkiness ratio `γ ≥ 0`. -/
theorem dupontScottConst_mono {n m i : ℕ} {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (h : γ₁ ≤ γ₂) :
    dupontScottConst n m i γ₁ ≤ dupontScottConst n m i γ₂ := by
  dsimp only [dupontScottConst]
  gcongr

end DupontScottConst

private lemma contDiffOn_continuousOn_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {m j : ℕ} {f : E → F} (hf : ContDiffOn ℝ (m : WithTop ℕ∞) f U) (hjm : j ≤ m) :
    ContinuousOn (iteratedFDeriv ℝ j f) U :=
  (hf.continuousOn_iteratedFDerivWithin
    (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hjm)) hU.uniqueDiffOn).congr
    fun _ hy ↦ (iteratedFDerivWithin_of_isOpen j hU hy).symm

private lemma iteratedFDeriv_congr_idx {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {y : E} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {u₁ : Fin n₁ → E} {u₂ : Fin n₂ → E} (hu : ∀ k, u₁ k = u₂ (Fin.cast hn k)) :
    iteratedFDeriv ℝ n₁ f y u₁ = iteratedFDeriv ℝ n₂ f y u₂ := by
  subst hn; congr 1; ext k; exact hu k

private lemma iteratedFDeriv_iteratedFDeriv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {y : E} :
    ∀ (r i : ℕ), ContDiffAt ℝ ((r + i : ℕ) : WithTop ℕ∞) f y →
      ∀ (w : Fin r → E) (v : Fin i → E),
        iteratedFDeriv ℝ r (fun z ↦ iteratedFDeriv ℝ i f z v) y w =
          iteratedFDeriv ℝ (r + i) f y (Fin.append w v)
  | 0, i, _, w, v => by
    rw [iteratedFDeriv_zero_apply]
    refine iteratedFDeriv_congr_idx (zero_add i).symm fun k ↦ ?_
    simpa [Fin.append_right] using (Fin.append_right w v k).symm
  | r + 1, i, hf, w, v => by
    let H : E → ℝ := fun z ↦ iteratedFDeriv ℝ i f z v
    have hH_cd : ContDiffAt ℝ ((r + 1 : ℕ) : WithTop ℕ∞) H y :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i ↦ E) ℝ v).contDiff.contDiffAt).comp y
        (hf.iteratedFDeriv_right (m := (r + 1 : ℕ)) (by exact_mod_cast le_rfl))
    have hH_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ r H) y :=
      (hH_cd.iteratedFDeriv_right (m := 1)
        (by exact_mod_cast (by omega : 1 + r ≤ r + 1))).differentiableAt one_ne_zero
    rw [DifferentiableAt.iteratedFDeriv_succ_apply_left' (m := w) hH_diff]
    have hcongr : (fun z ↦ iteratedFDeriv ℝ r H z (Fin.tail w)) =ᶠ[𝓝 y]
        fun z ↦ iteratedFDeriv ℝ (r + i) f z (Fin.append (Fin.tail w) v) := by
      filter_upwards [hf.eventually (WithTop.coe_inj.not.mpr (ENat.natCast_ne_top (r + 1 + i)))]
        with z hz
      exact iteratedFDeriv_iteratedFDeriv_apply r i
        (hz.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (by omega)))) (Fin.tail w) v
    rw [hcongr.fderiv_eq]
    have hf_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ (r + i) f) y :=
      (hf.iteratedFDeriv_right (m := 1)
        (by exact_mod_cast (by omega : 1 + (r + i) ≤ (r + 1) + i))).differentiableAt one_ne_zero
    have hd := DifferentiableAt.iteratedFDeriv_succ_apply_left' (n := r + i)
      (m := Fin.cons (w 0) (Fin.append (Fin.tail w) v)) hf_diff
    simp only [Fin.cons_zero, Fin.tail_cons] at hd
    rw [← hd]
    refine iteratedFDeriv_congr_idx (by omega : (r + i) + 1 = (r + 1) + i) fun k ↦ ?_
    refine Fin.cases ?_ ?_ k
    · simp only [Fin.cons_zero]
      have h0 : Fin.cast (by omega : (r + i) + 1 = (r + 1) + i) (0 : Fin ((r + i) + 1)) =
          Fin.castAdd i (0 : Fin (r + 1)) := by ext; simp
      rw [h0, Fin.append_left]
    · intro j; simp only [Fin.cons_succ]
      refine Fin.addCases ?_ ?_ j
      · intro a
        have ha : Fin.cast (by omega : (r + i) + 1 = (r + 1) + i)
            (Fin.castAdd i a).succ = Fin.castAdd i a.succ := by ext; simp
        rw [Fin.append_left, ha, Fin.append_left]; rfl
      · intro b
        have hb : Fin.cast (by omega : (r + i) + 1 = (r + 1) + i)
            (Fin.natAdd r b).succ = Fin.natAdd (r + 1) b := by ext; simp; omega
        rw [Fin.append_right, hb, Fin.append_right]

private lemma norm_iteratedFDeriv_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {y : E} {r i : ℕ} (hf : ContDiffAt ℝ ((r + i : ℕ) : WithTop ℕ∞) f y)
    {v : Fin i → E} (hv : ∀ a, ‖v a‖ ≤ 1) :
    ‖iteratedFDeriv ℝ r (fun z ↦ iteratedFDeriv ℝ i f z v) y‖ ≤ ‖iteratedFDeriv ℝ (r + i) f y‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun w ↦ ?_
  rw [iteratedFDeriv_iteratedFDeriv_apply r i hf w v]
  have hprod_le : ∏ b : Fin i, ‖v b‖ ≤ 1 := by
    refine Finset.induction_on Finset.univ (by simp) fun a s has ih ↦ ?_
    rw [Finset.prod_insert has]
    calc ‖v a‖ * ∏ b ∈ s, ‖v b‖
        ≤ 1 * 1 := mul_le_mul (hv a) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc ‖iteratedFDeriv ℝ (r + i) f y (Fin.append w v)‖
      ≤ ‖iteratedFDeriv ℝ (r + i) f y‖ * ∏ k : Fin (r + i), ‖Fin.append w v k‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ (r + i) f y‖ * ((∏ a : Fin r, ‖w a‖) * ∏ b : Fin i, ‖v b‖) := by
        rw [Fin.prod_univ_add]; simp [Fin.append_left, Fin.append_right]
    _ ≤ ‖iteratedFDeriv ℝ (r + i) f y‖ * ((∏ a : Fin r, ‖w a‖) * 1) := by gcongr
    _ = ‖iteratedFDeriv ℝ (r + i) f y‖ * ∏ a : Fin r, ‖w a‖ := by ring

private lemma opNorm_le_of_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : ℕ} (L : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hunit : ∀ v : Fin i → E, (∀ a, ‖v a‖ ≤ 1) → ‖L v‖ ≤ M) :
    ‖L‖ ≤ M := by
  refine ContinuousMultilinearMap.opNorm_le_bound hM fun w ↦ ?_
  by_cases hw0 : ∃ a, w a = 0
  · obtain ⟨a, ha⟩ := hw0
    rw [L.map_coord_zero a ha, norm_zero]; positivity
  · push Not at hw0
    let v : Fin i → E := fun a ↦ ‖w a‖⁻¹ • w a
    have hv : ∀ a, ‖v a‖ ≤ 1 := fun a ↦ by
      simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw0 a))]
    have hw_eq : w = fun a ↦ ‖w a‖ • v a := by
      ext a; simp [v, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hw0 a))]
    have hL : L w = (∏ a, ‖w a‖) * L v := by
      conv_lhs => rw [hw_eq]
      rw [L.map_smul_univ (fun a ↦ ‖w a‖) v, smul_eq_mul]
    rw [hL, norm_mul, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hunit v hv) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

private lemma convex_segment_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) {x y : E} (hx : x ∈ S) (hy : y ∈ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    y + t • (x - y) ∈ S := by
  have hseg : y + t • (x - y) = (1 - t) • y + t • x := by rw [sub_smul, one_smul, smul_sub]; abel
  rw [hseg]; exact hS hy hx (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

private lemma integrableOn_taylorRemainder_kernel {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ' : ℝ}
    (hcl' : Metric.closedBall x₀ ρ' ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {m i : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ m f (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) (c : ℝ) :
    IntegrableOn (fun y ↦ c * ∫ t in (0 : ℝ)..1,
      (1 - t) ^ (m - i - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖)
      (Metric.ball x₀ ρ') volume := by
  have hcont_m := contDiffOn_continuousOn_iteratedFDeriv Ω.isOpen hf le_rfl
  have hmap : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1 + p.2 • (x - p.1)) :=
    continuous_fst.add (continuous_snd.smul (continuous_const.sub continuous_fst))
  have hjoint : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (1 - p.2) ^ (m - i - 1) * ‖iteratedFDeriv ℝ m f (p.1 + p.2 • (x - p.1))‖)
      (Metric.closedBall x₀ ρ' ×ˢ Set.Icc (0 : ℝ) 1) :=
    (((continuous_const.sub continuous_snd).pow _).continuousOn).mul
      (hcont_m.norm.comp hmap.continuousOn fun p hp ↦
        convex_segment_mem hΩ_conv hx (hcl' hp.1) hp.2.1 hp.2.2)
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall x₀ ρ').prod isCompact_Icc).exists_bound_of_continuousOn hjoint
  have hm1 : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (1 - p.2) ^ (m - i - 1) * ‖iteratedFDeriv ℝ m f (p.1 + p.2 • (x - p.1))‖)
      (volume.restrict (Metric.closedBall x₀ ρ' ×ˢ Set.Icc (0 : ℝ) 1)) :=
    hjoint.aestronglyMeasurable
      ((isCompact_closedBall x₀ ρ').isClosed.measurableSet.prod measurableSet_Icc)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm1
  have haesm := hm1.mono_measure (Measure.prod_mono
    (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
    (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
  refine (integrableOn_const (hs := measure_ball_lt_top.ne) (C := |c| * |M|)).mono' ?_ ?_
  · simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact haesm.integral_prod_right'.const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1,
        (1 - t) ^ (m - i - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖ :=
      intervalIntegral.integral_nonneg (zero_le_one : (0 : ℝ) ≤ 1) fun t ht ↦
        mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    calc ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - i - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖
        ≤ ∫ _ in (0 : ℝ)..1, |M| := by
          refine intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1) ?_
            intervalIntegrable_const fun t ht ↦
              (Real.le_norm_self _).trans
                ((hM (y, t) ⟨Metric.ball_subset_closedBall hy, ht⟩).trans (le_abs_self _))
          exact (hjoint.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦
            ⟨Metric.ball_subset_closedBall hy,
              Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs⟩).intervalIntegrable
      _ = |M| := by simp

/-- **Pointwise averaged Taylor remainder bound on convex domains**: for `f ∈ C^m(Ω)` and
`i < m`, `‖iteratedFDeriv ℝ i (f - averagedTaylorPoly x₀ (ρ / 2) m f) x‖` is bounded by the
ball-averaged integral of `(1 - t) ^ (m - i - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖`
scaled by `((m - i - 1)!)⁻¹ * d ^ (m - i)`. -/
theorem norm_iteratedFDeriv_sub_averagedTaylorPoly_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ d : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball x₀ ρ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hd : 0 < d) (hdiam : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ≤ d)
    {m i : ℕ} (him : i < m) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ m f (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ‖iteratedFDeriv ℝ i (f - averagedTaylorPoly x₀ (ρ / 2) m f) x‖ ≤
      (volume.real (Metric.ball x₀ (ρ / 2)))⁻¹ *
        ∫ y in Metric.ball x₀ (ρ / 2),
          (((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i) *
            ∫ t in (0 : ℝ)..1,
              (1 - t) ^ (m - i - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖) := by
  let ρ' := ρ / 2
  have hρ' : 0 < ρ' := half_pos hρ
  have hcl' : Metric.closedBall x₀ ρ' ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hball
  have hvol_pos : 0 < volume.real (Metric.ball x₀ ρ') := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hρ'⟩,
      measure_ball_lt_top⟩
  let q := averagedTaylorPoly x₀ ρ' m f
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q :=
    contDiff_averagedTaylorPoly_of_contDiffOn x₀ ρ' m Ω.isOpen hf hcl'
  have hint_pos : 0 ≤ (volume.real (Metric.ball x₀ ρ'))⁻¹ *
      ∫ y in Metric.ball x₀ ρ',
        (((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i) *
          ∫ t in (0 : ℝ)..1,
            (1 - t) ^ (m - i - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖) :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball fun y _ ↦
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
        mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (norm_nonneg _)))
  refine opNorm_le_of_unit _ hint_pos fun v hv ↦ ?_
  have hfx : ContDiffAt ℝ i f x :=
    (hf.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr him.le))).contDiffAt (Ω.isOpen.mem_nhds hx)
  have hqx : ContDiffAt ℝ i q x := (hq_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hsub_at : iteratedFDeriv ℝ i (f - q) x v =
      iteratedFDeriv ℝ i f x v - iteratedFDeriv ℝ i q x v := by
    have hfq : f - q = f + fun z ↦ (-1 : ℝ) • q z := by ext z; simp [sub_eq_add_neg]
    have hq_smul : (fun y ↦ (-1 : ℝ) • q y) = (-1 : ℝ) • q := rfl
    rw [hfq, iteratedFDeriv_add_apply hfx (hqx.const_smul (-1 : ℝ)), add_apply, hq_smul,
      iteratedFDeriv_const_smul_apply hqx, smul_apply, smul_eq_mul]; ring
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ iteratedFDeriv ℝ i f z v
  have hg_cd : ContDiffOn ℝ ((m - i : ℕ) : WithTop ℕ∞) g (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    fun z hz ↦ ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i ↦ EuclideanSpace ℝ (Fin n)) ℝ
      v).contDiff.contDiffAt.comp z
      ((hf.contDiffAt (Ω.isOpen.mem_nhds hz)).iteratedFDeriv_right (m := (m - i : ℕ))
        (by exact_mod_cast (by omega : (m - i) + i ≤ m)))).contDiffWithinAt
  have hg_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ g x) (Metric.ball x₀ ρ') volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hq_int : IntegrableOn (fun y ↦ ∑ j ∈ Finset.range (m - i),
      ((j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j g y (fun _ ↦ x - y)))
      (Metric.ball x₀ ρ') volume := by
    have hcont : ContinuousOn (fun y ↦ ∑ j ∈ Finset.range (m - i),
        ((j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j g y (fun _ ↦ x - y)))
        (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
      suffices hgen : ∀ S : Finset ℕ, (∀ j ∈ S, j ≤ m - i) →
          ContinuousOn (fun y ↦ ∑ j ∈ S,
            ((j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j g y (fun _ ↦ x - y)))
            (Ω : Set (EuclideanSpace ℝ (Fin n))) from
        hgen _ fun j hj ↦ (Finset.mem_range.mp hj).le
      intro S; refine Finset.induction_on S (fun _ ↦ continuousOn_const) fun j s hjs ih hS ↦ ?_
      simp only [Finset.sum_insert hjs]
      refine (continuousOn_const.mul (continuous_eval.comp_continuousOn
        ((contDiffOn_continuousOn_iteratedFDeriv Ω.isOpen hg_cd
          (hS j (Finset.mem_insert_self j s))).prodMk
          (continuousOn_pi.mpr fun _ ↦ (continuous_const.sub continuous_id).continuousOn)))).add
        (ih fun k hk ↦ hS k (Finset.mem_insert_of_mem hk))
    exact ((hcont.mono hcl').integrableOn_compact (isCompact_closedBall x₀ ρ')).mono_set
      Metric.ball_subset_closedBall
  have hdiff_eq : iteratedFDeriv ℝ i (f - q) x v =
      (volume.real (Metric.ball x₀ ρ'))⁻¹ *
        ∫ y in Metric.ball x₀ ρ', (g x - ∑ j ∈ Finset.range (m - i),
          ((j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j g y (fun _ ↦ x - y))) := by
    rw [hsub_at, iteratedFDeriv_averagedTaylorPoly_eq x₀ ρ' m i him.le Ω.isOpen hf hcl' x v,
      averagedTaylorPoly_def]
    change g x - (volume.real (Metric.ball x₀ ρ'))⁻¹ * _ = _
    nth_rw 1 [← inv_mul_cancel_left₀ hvol_pos.ne' (g x),
      ← smul_eq_mul (a := volume.real (Metric.ball x₀ ρ')), ← setIntegral_const]
    rw [← mul_sub, ← integral_sub hg_int hq_int]
  rw [hdiff_eq, norm_mul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hg_int.sub hq_int).norm
      (integrableOn_taylorRemainder_kernel hΩ_conv hcl' hf hx _)
      measurableSet_ball fun y hy ↦ ?_)) (by positivity)
  · let r := m - i - 1
    have hr1 : r + 1 = m - i := by omega
    have hyΩ : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      hcl' (Metric.ball_subset_closedBall hy)
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        y + t • (x - y) ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun t ht ↦
      convex_segment_mem hΩ_conv hx hyΩ ht.1 ht.2
    have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := g) (x := y) (y := x - y) (n := r)
      fun t ht ↦ (hg_cd.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr
        (by omega : r + 1 ≤ m - i)))).contDiffAt (Ω.isOpen.mem_nhds (hseg t ht))
    rw [add_sub_cancel, hr1] at htay
    have hrem : g x - ∑ j ∈ Finset.range (m - i),
        ((j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j g y (fun _ ↦ x - y)) =
        (r.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
          (1 - t) ^ r • iteratedFDeriv ℝ (r + 1) g (y + t • (x - y)) (fun _ ↦ x - y) := by
      rw [htay, ← hr1]; simp only [smul_eq_mul, add_sub_cancel_left]
    rw [hrem, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hxy_le : ‖x - y‖ ≤ d :=
      dist_eq_norm x y ▸ (Metric.dist_le_diam_of_mem hΩ_bdd hx hyΩ).trans hdiam
    have hcont_m := contDiffOn_continuousOn_iteratedFDeriv Ω.isOpen hf le_rfl
    have hcont_g := contDiffOn_continuousOn_iteratedFDeriv Ω.isOpen hg_cd (by omega : r + 1 ≤ m - i)
    have hline_cont : Continuous (fun s : ℝ ↦ y + s • (x - y)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    calc (r.factorial : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1,
            (1 - t) ^ r • iteratedFDeriv ℝ (r + 1) g (y + t • (x - y)) (fun _ ↦ x - y)‖
        ≤ (r.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
            ‖(1 - t) ^ r • iteratedFDeriv ℝ (r + 1) g (y + t • (x - y)) (fun _ ↦ x - y)‖ :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.norm_integral_le_integral_norm zero_le_one) (by positivity)
      _ ≤ (r.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
            (1 - t) ^ r * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖ * d ^ (m - i) := by
          refine mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht ↦ ?_) (by positivity)
          · exact (((continuous_const.sub continuous_id).pow r).continuousOn.smul
              (continuous_eval.comp_continuousOn
                ((hcont_g.comp hline_cont.continuousOn fun s hs ↦
                  hseg s (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs)).prodMk
                  continuousOn_const))).norm.intervalIntegrable
          · exact ((((continuous_const.sub continuous_id).pow r).continuousOn.mul
              (hcont_m.norm.comp hline_cont.continuousOn fun s hs ↦
                hseg s (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs))).mul
              continuousOn_const).intervalIntegrable
          · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) r)]
            have hfz : ContDiffAt ℝ (((r + 1) + i : ℕ) : WithTop ℕ∞) f (y + t • (x - y)) :=
              (hf.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr
                (by omega : (r + 1) + i ≤ m)))).contDiffAt (Ω.isOpen.mem_nhds (hseg t ht))
            have hm_eq : (r + 1) + i = m := by omega
            calc (1 - t) ^ r *
                    ‖iteratedFDeriv ℝ (r + 1) g (y + t • (x - y)) (fun _ ↦ x - y)‖
                ≤ (1 - t) ^ r * (‖iteratedFDeriv ℝ (r + 1) g (y + t • (x - y))‖ *
                    ∏ _ : Fin (r + 1), ‖x - y‖) :=
                  mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _)
                    (pow_nonneg (sub_nonneg.mpr ht.2) r)
              _ ≤ (1 - t) ^ r * (‖iteratedFDeriv ℝ m f (y + t • (x - y))‖ * d ^ (m - i)) := by
                  gcongr
                  · exact pow_nonneg (sub_nonneg.mpr ht.2) r
                  · exact (norm_iteratedFDeriv_apply_le hfz hv).trans_eq (by rw [hm_eq])
                  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hr1]
                    exact pow_le_pow_left₀ (norm_nonneg _) hxy_le (m - i)
              _ = (1 - t) ^ r * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖ * d ^ (m - i) := by ring
      _ = (r.factorial : ℝ)⁻¹ * d ^ (m - i) *
            ∫ t in (0 : ℝ)..1, (1 - t) ^ r * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖ := by
          rw [intervalIntegral.integral_mul_const]; ring

private lemma lintegral_homothety_taylor_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {m i : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ} (hr0 : 0 < r)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs_lo : 1 / 2 ≤ s) (hs_hi : s ≤ 1) :
    ∫⁻ z in S,
        ENNReal.ofReal ((1 - t) ^ (m - i - 1) *
          ‖iteratedFDeriv ℝ m f (AffineMap.homothety a s z)‖) ^ r ≤
      ENNReal.ofReal (2 ^ n) *
        ∫⁻ w in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖iteratedFDeriv ℝ m f w‖ₑ ^ r := by
  have hs0 : s ≠ 0 := by linarith
  have hhom := Measure.lintegral_comp_homothety volume
    (fun z ↦ (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
      (fun w ↦ ‖iteratedFDeriv ℝ m f w‖ₑ ^ r) z) a hs0
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hhom
  calc ∫⁻ z in S,
        ENNReal.ofReal ((1 - t) ^ (m - i - 1) *
          ‖iteratedFDeriv ℝ m f (AffineMap.homothety a s z)‖) ^ r
      ≤ ∫⁻ z, (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (fun w ↦ ‖iteratedFDeriv ℝ m f w‖ₑ ^ r) (AffineMap.homothety a s z) := by
        rw [← lintegral_indicator hS_meas]
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : z ∈ S
        · have hse : AffineMap.homothety a s z = (1 - s) • a + s • z := by
            simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module
          have hza : AffineMap.homothety a s z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
            rw [hse]
            exact hΩ_conv ha (hS_sub hz) (by linarith) (by linarith) (sub_add_cancel 1 s)
          rw [Set.indicator_of_mem hz, Set.indicator_of_mem hza]
          refine ENNReal.rpow_le_rpow ?_ hr0.le
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (by
            simpa using mul_le_mul_of_nonneg_right
              (pow_le_one₀ (sub_nonneg.mpr ht1) (by linarith)) (norm_nonneg _))
        · simp [hz]
    _ = ENNReal.ofReal |(s ^ n)⁻¹| *
          ∫⁻ w in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖iteratedFDeriv ℝ m f w‖ₑ ^ r := by
        rw [hhom, lintegral_indicator Ω.isOpen.measurableSet]
    _ ≤ ENNReal.ofReal (2 ^ n) *
          ∫⁻ w in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖iteratedFDeriv ℝ m f w‖ₑ ^ r := by
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
        rw [abs_of_pos (by positivity)]
        exact inv_le_of_inv_le₀ (by positivity) ((inv_pow (2 : ℝ) n).symm.trans_le
          (pow_le_pow_left₀ (by positivity) (by norm_num; exact hs_lo : (2 : ℝ)⁻¹ ≤ s) n))

/-- **Dupont–Scott `L^p` averaged Taylor remainder estimate (`1 ≤ p ≤ ∞`)**: on a bounded convex
open domain `Ω ⊆ ℝ^n` containing `Metric.ball x₀ ρ` (`0 < ρ`) with `Metric.diam (Ω : Set _) ≤ d`
(`0 < d`), for any `f ∈ C^m(Ω)` with `D^m f ∈ L^p(Ω)` and `i < m`,
`lpNorm (iteratedFDeriv ℝ i (f - averagedTaylorPoly x₀ (ρ / 2) m f)) p (volume.restrict Ω)` is
at most `dupontScottConst n m i (d / ρ) * d ^ (m - i) *
  lpNorm (iteratedFDeriv ℝ m f) p (volume.restrict Ω)`. -/
theorem lpNorm_iteratedFDeriv_sub_averagedTaylorPoly_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ d : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball x₀ ρ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hd : 0 < d) (hdiam : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ≤ d)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {m i : ℕ} (him : i < m) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ m f (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hmem : MemLp (iteratedFDeriv ℝ m f) p (volume.restrict Ω)) :
    lpNorm (iteratedFDeriv ℝ i (f - averagedTaylorPoly x₀ (ρ / 2) m f)) p
        (volume.restrict Ω) ≤
      dupontScottConst n m i (d / ρ) * d ^ (m - i) *
        lpNorm (iteratedFDeriv ℝ m f) p (volume.restrict Ω) := by
  let ρ' := ρ / 2
  have hρ' : 0 < ρ' := half_pos hρ
  have hcl' : Metric.closedBall x₀ ρ' ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hball
  let q := averagedTaylorPoly x₀ ρ' m f
  let C₀ : ℝ := 2 ^ n * (1 + (2 * (d / ρ)) ^ n)
  have hC₀_ge : 1 ≤ C₀ := by
    simpa [C₀] using mul_le_mul (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (le_add_of_nonneg_right (by positivity)) zero_le_one (by positivity)
  have hvol_pos : 0 < volume.real (Metric.ball x₀ ρ') := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hρ'⟩,
      measure_ball_lt_top⟩
  have hcont_m := contDiffOn_continuousOn_iteratedFDeriv Ω.isOpen hf le_rfl
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q :=
    contDiff_averagedTaylorPoly_of_contDiffOn x₀ ρ' m Ω.isOpen hf hcl'
  have hi_aesm : AEStronglyMeasurable (iteratedFDeriv ℝ i (f - q)) (volume.restrict Ω) :=
    (contDiffOn_continuousOn_iteratedFDeriv Ω.isOpen
      ((hf.sub (hq_cd.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))).of_le
        (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr him.le))) le_rfl).aestronglyMeasurable
      Ω.isOpen.measurableSet
  by_cases hp : p = ⊤
  · subst hp
    let M := lpNorm (iteratedFDeriv ℝ m f) ⊤ (volume.restrict Ω)
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hne : eLpNormEssSup (iteratedFDeriv ℝ m f) (volume.restrict Ω) ≠ ⊤ := by
      rw [← eLpNorm_exponent_top hmem.aestronglyMeasurable]
      exact hmem.eLpNorm_ne_top
    have hae_m : ∀ᵐ z ∂volume.restrict Ω, ‖iteratedFDeriv ℝ m f z‖ ≤ M := by
      filter_upwards [ae_le_eLpNormEssSup (f := iteratedFDeriv ℝ m f) (μ := volume.restrict Ω)]
        with z hz
      rw [← ofReal_norm] at hz
      have hle := (ENNReal.ofReal_le_iff_le_toReal hne).mp hz
      simpa only [M, lpNorm, eLpNorm_exponent_top hmem.aestronglyMeasurable] using hle
    have hpt_m : ∀ z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖iteratedFDeriv ℝ m f z‖ ≤ M := by
      intro z hz; by_contra hlt; push Not at hlt
      have hcont_at : ContinuousAt (fun w ↦ ‖iteratedFDeriv ℝ m f w‖) z :=
        ContinuousOn.continuousAt (s := (Ω : Set (EuclideanSpace ℝ (Fin n))))
          hcont_m.norm (Ω.isOpen.mem_nhds hz)
      have hev : ∀ᶠ w in 𝓝 z, w ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
          M < ‖iteratedFDeriv ℝ m f w‖ :=
        Filter.inter_mem (Ω.isOpen.mem_nhds hz) (hcont_at.eventually (lt_mem_nhds hlt))
      obtain ⟨r, hr0, hr_sub⟩ := Metric.nhds_basis_ball.eventually_iff.mp hev
      have hpos : 0 < volume.restrict Ω (Metric.ball z r) := by
        rw [Measure.restrict_apply measurableSet_ball,
          Set.inter_eq_left.mpr fun w hw ↦ (hr_sub hw).1]
        exact Metric.isOpen_ball.measure_pos volume ⟨z, Metric.mem_ball_self hr0⟩
      have hsub_null : Metric.ball z r ⊆ {w | ¬‖iteratedFDeriv ℝ m f w‖ ≤ M} :=
        fun w hw hle ↦ not_lt.mpr hle (hr_sub hw).2
      exact hpos.ne' (measure_mono_null hsub_null hae_m)
    have hae_bound : ∀ᵐ x ∂volume.restrict Ω,
        ‖iteratedFDeriv ℝ i (f - q) x‖ ≤
          ((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i) * C₀ * M := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hb1 := norm_iteratedFDeriv_sub_averagedTaylorPoly_le hΩ_conv hΩ_bdd hρ hball hd hdiam
        him hf hx
      have hb2_in : ∀ y ∈ Metric.ball x₀ ρ',
          ∫ t in (0 : ℝ)..1,
            (1 - t) ^ (m - i - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖ ≤ M := by
        intro y hy
        have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            y + s • (x - y) ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun s hs ↦
          convex_segment_mem hΩ_conv hx (hcl' (Metric.ball_subset_closedBall hy)) hs.1 hs.2
        calc ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - i - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖
            ≤ ∫ _ in (0 : ℝ)..1, M := by
              refine intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
                ((((continuous_const.sub continuous_id).pow _).continuousOn.mul
                  (hcont_m.norm.comp
                    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
                    fun s hs ↦ hseg s (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
                      hs))).intervalIntegrable)
                intervalIntegrable_const fun t ht ↦ ?_
              simpa only [one_mul] using mul_le_mul
                (pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1]))
                (hpt_m _ (hseg t ht)) (norm_nonneg _) zero_le_one
          _ = M := by simp
      have hb2 : (volume.real (Metric.ball x₀ ρ'))⁻¹ *
          ∫ y in Metric.ball x₀ ρ', (((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i) *
            ∫ t in (0 : ℝ)..1,
              (1 - t) ^ (m - i - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖) ≤
          ((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i) * M := by
        calc _ ≤ (volume.real (Metric.ball x₀ ρ'))⁻¹ *
              ∫ _ in Metric.ball x₀ ρ', (((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i) * M) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_on (integrableOn_taylorRemainder_kernel hΩ_conv hcl' hf hx _)
                (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball
                fun y hy ↦ mul_le_mul_of_nonneg_left (hb2_in y hy) (by positivity)) (by positivity)
          _ = ((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i) * M := by
            rw [setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hvol_pos.ne']
      calc ‖iteratedFDeriv ℝ i (f - q) x‖
          ≤ ((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i) * M := hb1.trans hb2
        _ ≤ ((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i) * C₀ * M := by
          have := mul_le_mul_of_nonneg_left hC₀_ge
            (by positivity : 0 ≤ ((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i))
          nlinarith
    dsimp only [q, C₀, ρ', dupontScottConst, M, lpNorm] at hae_bound hi_aesm ⊢
    simp only [eLpNorm_exponent_top hi_aesm,
      eLpNorm_exponent_top hmem.aestronglyMeasurable] at hae_bound ⊢
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound hae_bound)).trans_eq ?_
    rw [ENNReal.toReal_ofReal (by positivity)]; ring
  · have hp0 : p ≠ 0 := ((zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p))).ne'
    let r : ℝ := p.toReal
    have hr1 : 1 ≤ r := by
      simpa [r] using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    let B' := Metric.ball x₀ ρ'
    let μB : Measure (EuclideanSpace ℝ (Fin n)) :=
      (ENNReal.ofReal (volume.real B'))⁻¹ • volume.restrict B'
    have hμB_univ : μB Set.univ = 1 := by
      dsimp only [μB, B']
      simp only [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, Measure.real,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      exact ENNReal.inv_mul_cancel
        (Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hρ'⟩).ne'
        measure_ball_lt_top.ne
    let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x y t ↦
      (1 - t) ^ (m - i - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖
    have hΦ_nn : ∀ x y t, t ≤ 1 → 0 ≤ Φ x y t := fun x y t ht ↦
      mul_nonneg (pow_nonneg (sub_nonneg.mpr ht) _) (norm_nonneg _)
    have hΦ_cont : ContinuousOn (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
        Φ p.1.1 p.1.2 p.2)
        (((Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Metric.closedBall x₀ ρ') ×ˢ
          Set.Icc (0 : ℝ) 1) :=
      (((continuous_const.sub continuous_snd).pow _).continuousOn).mul
        (hcont_m.norm.comp
          (continuous_fst.snd.add (continuous_snd.smul
            (continuous_fst.fst.sub continuous_fst.snd))).continuousOn
          fun p hp ↦ convex_segment_mem hΩ_conv hp.1.1 (hcl' hp.1.2) hp.2.1 hp.2.2)
    have haesm_all : AEMeasurable
        (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
          ENNReal.ofReal (Φ p.1.1 p.1.2 p.2) ^ r)
        (((volume.restrict Ω).prod (volume.restrict B')).prod
          (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      have hm1 : AEMeasurable (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
          Φ p.1.1 p.1.2 p.2)
          (volume.restrict (((Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
            Metric.closedBall x₀ ρ') ×ˢ Set.Icc (0 : ℝ) 1)) :=
        hΦ_cont.aemeasurable ((Ω.isOpen.measurableSet.prod
          (isCompact_closedBall x₀ ρ').isClosed.measurableSet).prod measurableSet_Icc)
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
        ← Measure.prod_restrict] at hm1
      exact ((hm1.mono_measure (Measure.prod_mono (Measure.prod_mono le_rfl
        (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl))
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))).ennreal_ofReal).pow_const r
    have hpt_enorm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖iteratedFDeriv ℝ i (f - q) x‖ₑ ^ r ≤
          ENNReal.ofReal ((((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i)) ^ r *
            (volume.real B')⁻¹) *
            ∫⁻ y in B', ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t) ^ r := by
      intro x hx
      have h1 := norm_iteratedFDeriv_sub_averagedTaylorPoly_le hΩ_conv hΩ_bdd hρ hball hd hdiam
        him hf hx
      have hjoint_x : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Φ x p.1 p.2)
          (Metric.closedBall x₀ ρ' ×ˢ Set.Icc (0 : ℝ) 1) :=
        hΦ_cont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn
          fun p hp ↦ ⟨⟨hx, hp.1⟩, hp.2⟩
      have hinner_le : ∀ y ∈ B', (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t)) ^ r ≤
          ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t) ^ r := fun y hy ↦ by
        have hcy : ContinuousOn (fun t : ℝ ↦ Φ x y t) (Set.Icc 0 1) :=
          hjoint_x.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
            ⟨Metric.ball_subset_closedBall hy, ht⟩
        have haesm_t : AEStronglyMeasurable (fun t : ℝ ↦ Φ x y t)
            (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          (hcy.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
        have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
          (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (f := fun t : ℝ ↦ Φ x y t)
          (Fact.out : (1 : ℝ≥0∞) ≤ p) haesm_t
        rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
          ENNReal.one_rpow, mul_one, eLpNorm_one_eq_lintegral_eNorm haesm_t,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp haesm_t] at hh
        simp only [r] at hh ⊢
        have h_eq : (∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖Φ x y t‖ₑ) =
            ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t) :=
          setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
            rw [← ofReal_norm, Real.norm_of_nonneg (hΦ_nn x y t ht.2)]
        have h_eq_r : (∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖Φ x y t‖ₑ ^ p.toReal) =
            ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t) ^ p.toReal :=
          setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
            rw [← ofReal_norm, Real.norm_of_nonneg (hΦ_nn x y t ht.2)]
        rw [h_eq, h_eq_r, one_div] at hh
        exact (ENNReal.rpow_le_rpow hh ENNReal.toReal_nonneg).trans_eq
          (ENNReal.rpow_inv_rpow hr0.ne' _)
      have houter_le : (∫⁻ y, (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t)) ∂μB) ^ r ≤
          ∫⁻ y, (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t)) ^ r ∂μB := by
        let G : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∫ t in (0 : ℝ)..1, Φ x y t
        have hae_y : AEStronglyMeasurable G μB := by
          have hm1 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Φ x p.1 p.2)
              (volume.restrict (Metric.closedBall x₀ ρ' ×ˢ Set.Icc (0 : ℝ) 1)) :=
            hjoint_x.aestronglyMeasurable
              ((isCompact_closedBall x₀ ρ').isClosed.measurableSet.prod measurableSet_Icc)
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm1
          simp_rw [G, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
          exact ((hm1.mono_measure (Measure.prod_mono
            (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
            (Measure.restrict_mono Set.Ioc_subset_Icc_self
              le_rfl))).integral_prod_right').smul_measure _
        have hG_enorm : ∀ y ∈ B', ‖G y‖ₑ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t) :=
          fun y hy ↦ by
            have hcy : ContinuousOn (fun t : ℝ ↦ Φ x y t) (Set.Icc 0 1) :=
              hjoint_x.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
                ⟨Metric.ball_subset_closedBall hy, ht⟩
            have hG_nn : 0 ≤ G y := intervalIntegral.integral_nonneg
              (zero_le_one : (0 : ℝ) ≤ 1) fun t ht ↦ hΦ_nn x y t ht.2
            rw [← ofReal_norm, Real.norm_of_nonneg hG_nn]
            dsimp only [G]
            rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
              ofReal_integral_eq_lintegral_ofReal
                ((hcy.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
                (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
                    exact hΦ_nn x y t ht.2)]
        have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μB)
          (f := G) (Fact.out : (1 : ℝ≥0∞) ≤ p) hae_y
        rw [hμB_univ, ENNReal.one_rpow, mul_one, eLpNorm_one_eq_lintegral_eNorm hae_y,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hae_y] at hh
        simp only [r, μB, lintegral_smul_measure, smul_eq_mul] at hh ⊢
        have h_c1 : (∫⁻ y in B', ‖G y‖ₑ) =
            ∫⁻ y in B', ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t) :=
          setLIntegral_congr_fun measurableSet_ball hG_enorm
        have h_c2 : (∫⁻ y in B', ‖G y‖ₑ ^ p.toReal) =
            ∫⁻ y in B', (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t)) ^ p.toReal :=
          setLIntegral_congr_fun measurableSet_ball fun y hy ↦ by rw [hG_enorm y hy]
        rw [h_c1, h_c2, one_div] at hh
        exact (ENNReal.rpow_le_rpow hh ENNReal.toReal_nonneg).trans_eq
          (ENNReal.rpow_inv_rpow hr0.ne' _)
      have hlin_x : ∫⁻ y, (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t)) ∂μB =
          ENNReal.ofReal ((volume.real B')⁻¹ * ∫ y in B', ∫ t in (0 : ℝ)..1, Φ x y t) := by
        have houter_int : IntegrableOn (fun y ↦ ∫ t in (0 : ℝ)..1, Φ x y t) B' volume := by
          simpa only [one_mul] using integrableOn_taylorRemainder_kernel hΩ_conv hcl' hf hx (1 : ℝ)
        simp only [μB, lintegral_smul_measure, smul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hvol_pos]
        congr 1
        have hinner_eq : (∫⁻ y in B', ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t)) =
            ∫⁻ y in B', ENNReal.ofReal (∫ t in (0 : ℝ)..1, Φ x y t) :=
          setLIntegral_congr_fun measurableSet_ball fun y hy ↦ by
            have hcy : ContinuousOn (fun t : ℝ ↦ Φ x y t) (Set.Icc 0 1) :=
              hjoint_x.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
                ⟨Metric.ball_subset_closedBall hy, ht⟩
            rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
              ofReal_integral_eq_lintegral_ofReal
                ((hcy.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
                (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
                    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (norm_nonneg _))]
        rw [hinner_eq, ← ofReal_integral_eq_lintegral_ofReal houter_int
          (by filter_upwards [ae_restrict_mem measurableSet_ball] with y _
              exact intervalIntegral.integral_nonneg (zero_le_one : (0 : ℝ) ≤ 1) fun t ht ↦
                mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (norm_nonneg _))]
      calc ‖iteratedFDeriv ℝ i (f - q) x‖ₑ ^ r
          ≤ (ENNReal.ofReal (((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i)) *
              ∫⁻ y, (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t)) ∂μB) ^ r := by
            refine ENNReal.rpow_le_rpow ?_ hr0.le
            rw [← ofReal_norm, hlin_x, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [q, B', ρ'] at h1 ⊢; rw [integral_const_mul] at h1
            convert h1 using 1; ring
        _ ≤ ENNReal.ofReal ((((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i)) ^ r) *
              ∫⁻ y, (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t)) ^ r ∂μB := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le]
            exact mul_le_mul_of_nonneg_left houter_le (by positivity)
        _ ≤ ENNReal.ofReal ((((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i)) ^ r *
              (volume.real B')⁻¹) *
              ∫⁻ y in B', ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t) ^ r := by
            simp only [μB, lintegral_smul_measure, smul_eq_mul]
            rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos hvol_pos,
              ← ENNReal.ofReal_mul (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (setLIntegral_mono' measurableSet_ball hinner_le) (by positivity)
    let I_m := ∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖iteratedFDeriv ℝ m f z‖ₑ ^ r
    have hvolΩ_le : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) *
        (ENNReal.ofReal (volume.real B'))⁻¹ ≤ ENNReal.ofReal ((2 * (d / ρ)) ^ n) := by
      by_cases hn0 : n = 0
      · subst hn0
        have hsub_b : (Ω : Set (EuclideanSpace ℝ (Fin 0))) ⊆ B' := fun x _ ↦ by
          rw [Subsingleton.elim x x₀]; exact Metric.mem_ball_self hρ'
        calc volume (Ω : Set (EuclideanSpace ℝ (Fin 0))) * (ENNReal.ofReal (volume.real B'))⁻¹
            ≤ volume B' * (ENNReal.ofReal (volume.real B'))⁻¹ :=
              mul_le_mul_of_nonneg_right (measure_mono hsub_b) (by positivity)
          _ = 1 := by
              dsimp only [B']
              rw [Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne, ENNReal.mul_inv_cancel
                (Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hρ'⟩).ne'
                measure_ball_lt_top.ne]
          _ ≤ ENNReal.ofReal ((2 * (d / ρ)) ^ 0) := by simp
      · have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
          ⟨⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn0⟩ 1, fun h ↦ by
            simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦
              v ⟨0, Nat.pos_of_ne_zero hn0⟩) h⟩⟩
        have hsub_cb : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall x₀ d := fun x hx ↦
          Metric.mem_closedBall.mpr
            ((Metric.dist_le_diam_of_mem hΩ_bdd hx (hball (Metric.mem_ball_self hρ))).trans hdiam)
        have hcb_eq : volume (Metric.closedBall x₀ d) =
            ENNReal.ofReal ((2 * (d / ρ)) ^ n) * ENNReal.ofReal (volume.real B') := by
          dsimp only [B']
          rw [Measure.real, Measure.addHaar_closedBall volume x₀ hd.le,
            Measure.addHaar_ball volume x₀ hρ'.le,
            ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)]
          simp only [finrank_euclideanSpace, Fintype.card_fin]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [show d ^ n = (2 * (d / ρ)) ^ n * ρ' ^ n by
            rw [← mul_pow]; congr 1; simp only [ρ']; field_simp]
        calc volume (Ω : Set (EuclideanSpace ℝ (Fin n))) * (ENNReal.ofReal (volume.real B'))⁻¹
            ≤ volume (Metric.closedBall x₀ d) * (ENNReal.ofReal (volume.real B'))⁻¹ :=
              mul_le_mul_of_nonneg_right (measure_mono hsub_cb) (by positivity)
          _ = ENNReal.ofReal ((2 * (d / ρ)) ^ n) := by
              rw [hcb_eq, mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hvol_pos).ne'
                ENNReal.ofReal_ne_top, mul_one]
    have hdouble : (ENNReal.ofReal (volume.real B'))⁻¹ *
        ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ∫⁻ y in B', ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t) ^ r ≤
        ENNReal.ofReal C₀ * I_m := by
      have haesm_t : ∀ t ∈ Set.Ioc (0 : ℝ) 1, AEMeasurable
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            ENNReal.ofReal (Φ p.1 p.2 t) ^ r)
          ((volume.restrict Ω).prod (volume.restrict B')) := fun t ht ↦ by
        have hm1 : AEMeasurable
            (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ Φ p.1 p.2 t)
            (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
              Metric.closedBall x₀ ρ')) :=
          (hΦ_cont.comp ((continuous_fst.prodMk continuous_snd).prodMk
              continuous_const).continuousOn
            fun p hp ↦ ⟨hp, ⟨ht.1.le, ht.2⟩⟩).aemeasurable
            (Ω.isOpen.measurableSet.prod (isCompact_closedBall x₀ ρ').isClosed.measurableSet)
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm1
        exact ((hm1.mono_measure (Measure.prod_mono le_rfl
          (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl))).ennreal_ofReal).pow_const r
      have hswap : (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ∫⁻ y in B', ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t) ^ r) =
          ∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ∫⁻ y in B', ENNReal.ofReal (Φ x y t) ^ r := by
        rw [← MeasureTheory.lintegral_prod _ haesm_all.lintegral_prod_right',
          ← MeasureTheory.lintegral_prod _ haesm_all, MeasureTheory.lintegral_prod_symm _ haesm_all]
        exact setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦
          MeasureTheory.lintegral_prod _ (haesm_t t ht)
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioc (1 / 2 : ℝ) 1) :=
        disjoint_iff_inter_eq_empty.mpr (by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false,
            iff_false, not_and]; intro h1 _; linarith)
      rw [hswap, ← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num),
        lintegral_union measurableSet_Ioc hdisj, mul_add]
      have hhalf1 : (ENNReal.ofReal (volume.real B'))⁻¹ *
          ∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2), ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ∫⁻ y in B', ENNReal.ofReal (Φ x y t) ^ r ≤
          ENNReal.ofReal ((2 * (d / ρ)) ^ n * 2 ^ n) * I_m := by
        have hpt1 : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ∫⁻ y in B', ENNReal.ofReal (Φ x y t) ^ r ≤ ENNReal.ofReal (2 ^ n) * I_m := by
          intro t ht x hx
          have h_eq : (∫⁻ y in B', ENNReal.ofReal (Φ x y t) ^ r) =
              ∫⁻ y in B', ENNReal.ofReal ((1 - t) ^ (m - i - 1) *
                ‖iteratedFDeriv ℝ m f (AffineMap.homothety x (1 - t) y)‖) ^ r :=
            setLIntegral_congr_fun measurableSet_ball fun y _ ↦ by
              have harg : AffineMap.homothety x (1 - t) y = y + t • (x - y) := by
                simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module
              simp only [Φ, harg]
          rw [h_eq]
          exact lintegral_homothety_taylor_le hΩ_conv hr0 measurableSet_ball
            (Metric.ball_subset_closedBall.trans hcl') hx ht.1.le (by linarith [ht.2])
            (by linarith [ht.2]) (by linarith [ht.1])
        calc (ENNReal.ofReal (volume.real B'))⁻¹ *
              ∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2), ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
                ∫⁻ y in B', ENNReal.ofReal (Φ x y t) ^ r
            ≤ (ENNReal.ofReal (volume.real B'))⁻¹ *
                (ENNReal.ofReal (2 ^ n) * I_m * volume (Ω : Set (EuclideanSpace ℝ (Fin n))) *
                  ENNReal.ofReal (1 / 2 - 0 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ((setLIntegral_mono' measurableSet_Ioc fun t ht ↦
                setLIntegral_mono' Ω.isOpen.measurableSet (hpt1 t ht)).trans_eq ?_) (by positivity)
              simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
          _ ≤ (volume (Ω : Set (EuclideanSpace ℝ (Fin n))) *
                (ENNReal.ofReal (volume.real B'))⁻¹) * ENNReal.ofReal (2 ^ n) * I_m := by
              have hv1 : ENNReal.ofReal (1 / 2 - 0 : ℝ) ≤ 1 :=
                ENNReal.ofReal_le_one.mpr (by norm_num)
              refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv1 (by positivity))
                (by positivity)).trans_eq (by ring)
          _ ≤ ENNReal.ofReal ((2 * (d / ρ)) ^ n * 2 ^ n) * I_m := by
              rw [ENNReal.ofReal_mul (by positivity)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hvolΩ_le (by positivity)) (by positivity)
      have hhalf2 : (ENNReal.ofReal (volume.real B'))⁻¹ *
          ∫⁻ t in Set.Ioc (1 / 2 : ℝ) 1, ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ∫⁻ y in B', ENNReal.ofReal (Φ x y t) ^ r ≤
          ENNReal.ofReal (2 ^ n) * I_m := by
        have hpt2 : ∀ t ∈ Set.Ioc (1 / 2 : ℝ) 1, ∀ y ∈ B',
            ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ENNReal.ofReal (Φ x y t) ^ r ≤
              ENNReal.ofReal (2 ^ n) * I_m := fun t ht y hy ↦ by
          have h_eq : (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ENNReal.ofReal (Φ x y t) ^ r) =
              ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ENNReal.ofReal ((1 - t) ^ (m - i - 1) *
                ‖iteratedFDeriv ℝ m f (AffineMap.homothety y t x)‖) ^ r :=
            setLIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ by
              have harg : AffineMap.homothety y t x = y + t • (x - y) := by
                simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module
              simp only [Φ, harg]
          rw [h_eq]
          exact lintegral_homothety_taylor_le hΩ_conv hr0 Ω.isOpen.measurableSet le_rfl
            (hcl' (Metric.ball_subset_closedBall hy)) (by linarith [ht.1]) ht.2
            (by linarith [ht.1]) ht.2
        calc (ENNReal.ofReal (volume.real B'))⁻¹ *
              ∫⁻ t in Set.Ioc (1 / 2 : ℝ) 1, ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
                ∫⁻ y in B', ENNReal.ofReal (Φ x y t) ^ r
            = (ENNReal.ofReal (volume.real B'))⁻¹ *
                ∫⁻ t in Set.Ioc (1 / 2 : ℝ) 1, ∫⁻ y in B',
                  ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ENNReal.ofReal (Φ x y t) ^ r := by
              congr 1; refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
              rw [← MeasureTheory.lintegral_prod _ (haesm_t t ⟨by linarith [ht.1], ht.2⟩),
                MeasureTheory.lintegral_prod_symm _ (haesm_t t ⟨by linarith [ht.1], ht.2⟩)]
          _ ≤ (ENNReal.ofReal (volume.real B'))⁻¹ *
                (ENNReal.ofReal (2 ^ n) * I_m * volume B' * ENNReal.ofReal (1 - 1 / 2 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ((setLIntegral_mono' measurableSet_Ioc fun t ht ↦
                setLIntegral_mono' measurableSet_ball (hpt2 t ht)).trans_eq ?_) (by positivity)
              simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, B']
          _ ≤ (volume B' * (ENNReal.ofReal (volume.real B'))⁻¹) *
                (ENNReal.ofReal (2 ^ n) * I_m) := by
              have hv2 : ENNReal.ofReal (1 - 1 / 2 : ℝ) ≤ 1 :=
                ENNReal.ofReal_le_one.mpr (by norm_num)
              refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv2 (by positivity))
                (by positivity)).trans_eq (by ring)
          _ = ENNReal.ofReal (2 ^ n) * I_m := by
              dsimp only [B']
              rw [Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne, ENNReal.mul_inv_cancel
                (Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hρ'⟩).ne'
                measure_ball_lt_top.ne, one_mul]
      calc _ ≤ ENNReal.ofReal ((2 * (d / ρ)) ^ n * 2 ^ n) * I_m + ENNReal.ofReal (2 ^ n) * I_m :=
            add_le_add hhalf1 hhalf2
        _ = ENNReal.ofReal C₀ * I_m := by
            rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2; simp only [C₀]; ring
    have htotal : ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖iteratedFDeriv ℝ i (f - q) x‖ₑ ^ r ≤
        ENNReal.ofReal ((((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i)) ^ r * C₀) * I_m :=
      calc ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖iteratedFDeriv ℝ i (f - q) x‖ₑ ^ r
          ≤ ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              ENNReal.ofReal ((((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i)) ^ r *
                (volume.real B')⁻¹) *
                ∫⁻ y in B', ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t) ^ r :=
            setLIntegral_mono' Ω.isOpen.measurableSet hpt_enorm
        _ = ENNReal.ofReal ((((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i)) ^ r) *
              ((ENNReal.ofReal (volume.real B'))⁻¹ *
                ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
                  ∫⁻ y in B', ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Φ x y t) ^ r) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ENNReal.ofReal_mul (by positivity), mul_assoc, ENNReal.ofReal_inv_of_pos hvol_pos]
        _ ≤ ENNReal.ofReal ((((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i)) ^ r * C₀) * I_m := by
            rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
            exact mul_le_mul_of_nonneg_left hdouble (by positivity)
    have help : eLpNorm (iteratedFDeriv ℝ i (f - q)) p (volume.restrict Ω) ≤
        ENNReal.ofReal (((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i) * C₀) *
          eLpNorm (iteratedFDeriv ℝ m f) p (volume.restrict Ω) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hi_aesm,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmem.aestronglyMeasurable]
      simp only [r, I_m] at htotal ⊢
      calc (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              ‖iteratedFDeriv ℝ i (f - q) x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
          ≤ (ENNReal.ofReal ((((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i)) ^ p.toReal * C₀) *
              ∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))),
                ‖iteratedFDeriv ℝ m f z‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
            ENNReal.rpow_le_rpow htotal (by positivity)
        _ = ENNReal.ofReal ((((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i)) ^ p.toReal * C₀) ^
              (1 / p.toReal) *
              (∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))),
                ‖iteratedFDeriv ℝ m f z‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ ≤ ENNReal.ofReal (((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i) * C₀) *
              (∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))),
                ‖iteratedFDeriv ℝ m f z‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
              mul_one_div_cancel (show p.toReal ≠ 0 from hr0.ne'), Real.rpow_one]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (Real.rpow_le_self_of_one_le hC₀_ge (div_le_self zero_le_one hr1)) (by positivity))
    simp only [lpNorm]
    have hne_m : eLpNorm (iteratedFDeriv ℝ m f) p (volume.restrict Ω) ≠ ⊤ := hmem.eLpNorm_ne_top
    calc (eLpNorm (iteratedFDeriv ℝ i (f - q)) p (volume.restrict Ω)).toReal
        ≤ (ENNReal.ofReal (((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i) * C₀) *
            eLpNorm (iteratedFDeriv ℝ m f) p (volume.restrict Ω)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_m) help
      _ = dupontScottConst n m i (d / ρ) * d ^ (m - i) *
            (eLpNorm (iteratedFDeriv ℝ m f) p (volume.restrict Ω)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
          dsimp only [dupontScottConst, C₀]; ring

private lemma finite_restrictDeg (n d : ℕ) : Finite {s : Fin n →₀ ℕ // s.degree ≤ d} :=
  Finite.of_injective
    (fun (s : {s : Fin n →₀ ℕ // s.degree ≤ d}) (i : Fin n) ↦
      (⟨s.1 i, by
        have hle : s.1 i ≤ s.1.degree := by
          by_cases hi : i ∈ s.1.support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
          · simp [Finsupp.notMem_support_iff.mp hi]
        have hdeg : s.1.degree ≤ d := s.2; omega⟩ : Fin (d + 1)))
    fun s₁ s₂ h ↦ Subtype.ext (Finsupp.ext fun i ↦ congrArg Fin.val (congrFun h i))

private lemma contDiff_mvPolynomial_eval {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) fun z : EuclideanSpace ℝ (Fin n) ↦
      MvPolynomial.eval (WithLp.ofLp z) Q := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (WithLp.ofLp z) Q) =
      fun z ↦ ∑ s ∈ Q.support, Q.coeff s * ∏ k : Fin n, (z.ofLp k) ^ (s k) := by
    ext z; rw [MvPolynomial.eval_eq']
  rw [heq]; refine ContDiff.sum fun s _ ↦ contDiff_const.mul ?_
  have hcoord : ∀ k : Fin n, ContDiff ℝ (⊤ : ℕ∞) fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp k :=
    fun k ↦ ((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).comp
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap).contDiff
  have hprod : ContDiff ℝ (⊤ : ℕ∞)
      (∏ k : Fin n, fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp k ^ s k) :=
    Finset.prod_induction _ (fun g ↦ ContDiff ℝ (⊤ : ℕ∞) g)
      (fun _ _ ha hb ↦ ha.mul hb) contDiff_const fun k _ ↦ (hcoord k).pow (s k)
  have hprod_eq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ∏ k : Fin n, z.ofLp k ^ s k) =
      ∏ k : Fin n, fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp k ^ s k := by
    ext z; simp only [Finset.prod_apply]
  rwa [hprod_eq]

private lemma exists_wkp_of_contDiff {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ u : TauCeti.Wkp volume Ω p k,
      (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] g :=
  TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k isOpen_univ
    (hg.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
    hΩ_bdd.isCompact_closure subset_closure (Set.subset_univ _)

private def polyToWkp {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (d k : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin n) ℝ d →ₗ[ℝ] TauCeti.Wkp volume Ω p k where
  toFun Q := Classical.choose (exists_wkp_of_contDiff hΩ_bdd p k (contDiff_mvPolynomial_eval Q.1))
  map_add' Q₁ Q₂ := by
    apply TauCeti.Wkp.ext k; apply Lp.ext; rw [TauCeti.Wkp.value_add]
    filter_upwards [Classical.choose_spec
        (exists_wkp_of_contDiff hΩ_bdd p k (contDiff_mvPolynomial_eval (Q₁ + Q₂).1)),
      Classical.choose_spec (exists_wkp_of_contDiff hΩ_bdd p k (contDiff_mvPolynomial_eval Q₁.1)),
      Classical.choose_spec (exists_wkp_of_contDiff hΩ_bdd p k (contDiff_mvPolynomial_eval Q₂.1)),
      Lp.coeFn_add (p := p) (TauCeti.Wkp.value k (Classical.choose _))
        (TauCeti.Wkp.value k (Classical.choose _))] with x hx0 hx1 hx2 hadd
    rw [hx0, hadd, Pi.add_apply, hx1, hx2, Submodule.coe_add, map_add]
  map_smul' c Q := by
    apply TauCeti.Wkp.ext k; apply Lp.ext; rw [RingHom.id_apply, TauCeti.Wkp.value_smul]
    filter_upwards [Classical.choose_spec
        (exists_wkp_of_contDiff hΩ_bdd p k (contDiff_mvPolynomial_eval (c • Q).1)),
      Classical.choose_spec (exists_wkp_of_contDiff hΩ_bdd p k (contDiff_mvPolynomial_eval Q.1)),
      Lp.coeFn_smul (p := p) c (TauCeti.Wkp.value k (Classical.choose _))] with x hx0 hx1 hsmul
    rw [hx0, hsmul, Pi.smul_apply, hx1, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul,
      map_mul, MvPolynomial.eval_C, smul_eq_mul]

private lemma value_polyToWkp_ae_eq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (d k : ℕ) (Q : MvPolynomial.restrictTotalDegree (Fin n) ℝ d) :
    (TauCeti.Wkp.value k (polyToWkp hΩ_bdd p d k Q) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict Ω] fun x ↦ MvPolynomial.eval (WithLp.ofLp x) Q.1 :=
  Classical.choose_spec (exists_wkp_of_contDiff hΩ_bdd p k (contDiff_mvPolynomial_eval Q.1))

private lemma value_sub_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {m : ℕ} (u w : TauCeti.Wkp volume Ω p m)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] f)
    (hw : (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] g) :
    (TauCeti.Wkp.value m (u - w) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] f - g := by
  rw [sub_eq_add_neg u, ← neg_one_smul ℝ w, TauCeti.Wkp.value_add, TauCeti.Wkp.value_smul]
  filter_upwards [hu, hw,
    Lp.coeFn_add (TauCeti.Wkp.value m u) ((-1 : ℝ) • TauCeti.Wkp.value m w),
    Lp.coeFn_smul (-1 : ℝ) (TauCeti.Wkp.value m w)] with x hx1 hx2 hadd hsmul
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hx1, hx2, Pi.sub_apply]; ring

/-- **Convex Bramble–Hilbert Seminorm Approximation in `W^{m, p}(Ω)` (`1 ≤ p < ∞`, `m ≥ 1`)**: on a
bounded convex open domain `Ω ⊆ ℝ^n` containing `Metric.ball x₀ ρ` (`0 < ρ`) with
`Metric.diam (Ω : Set _) ≤ d` (`0 < d`), every `u : TauCeti.Wkp volume Ω p m` admits a multivariate
polynomial `P : MvPolynomial (Fin n) ℝ` of total degree at most `m - 1` and a Sobolev
representative `w : TauCeti.Wkp volume Ω p m` of `P` simultaneously satisfying, for all `i < m`,
`TauCeti.Wkp.seminorm m i hi.le (u - w) ≤ dupontScottConst n m i (d / ρ) * d ^ (m - i) *
  TauCeti.Wkp.seminorm m m le_rfl u`. -/
theorem exists_poly_sub_wkp_seminorm_le_of_convex {n m : ℕ} (_hm : 1 ≤ m)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ d : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball x₀ ρ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hd : 0 < d) (hdiam : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ≤ d)
    (u : TauCeti.Wkp volume Ω p m) :
    ∃ (P : MvPolynomial (Fin n) ℝ) (w : TauCeti.Wkp volume Ω p m),
      P.totalDegree ≤ m - 1 ∧
      (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) P) ∧
      ∀ {i : ℕ} (hi : i < m),
        TauCeti.Wkp.seminorm m i hi.le (u - w) ≤
          dupontScottConst n m i (d / ρ) * d ^ (m - i) * TauCeti.Wkp.seminorm m m le_rfl u := by
  let ρ' := ρ / 2
  have hcl' : Metric.closedBall x₀ ρ' ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hball
  obtain ⟨v, f, hf_cd, hv_ae, hv_tendsto⟩ := TauCeti.Wkp.exists_contDiffOn_approximation hp m u
  have := finite_restrictDeg n (m - 1)
  let _ := Fintype.ofFinite {s : Fin n →₀ ℕ // s.degree ≤ m - 1}
  have hV_fd : FiniteDimensional ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ (m - 1)) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) ℝ (m - 1))
  let Φ := polyToWkp hΩ_bdd p (m - 1) m
  let W_poly := LinearMap.range Φ
  have hW_fd : FiniteDimensional ℝ W_poly := Module.Finite.range Φ
  have : ProperSpace W_poly := FiniteDimensional.proper ℝ W_poly
  let C_sum : ℝ := (∑ i ∈ Finset.range m, dupontScottConst n m i (d / ρ) * d ^ (m - i)) + 1
  have happrox : ∀ j : ℕ, ∃ (P_j : MvPolynomial (Fin n) ℝ) (w_j : TauCeti.Wkp volume Ω p m),
      P_j.totalDegree ≤ m - 1 ∧
      (TauCeti.Wkp.value m w_j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) P_j) ∧
      (∀ {i : ℕ} (hi : i < m),
        TauCeti.Wkp.seminorm m i hi.le (v j - w_j) ≤
          dupontScottConst n m i (d / ρ) * d ^ (m - i) *
            TauCeti.Wkp.seminorm m m le_rfl (v j)) ∧
      ‖v j - w_j‖ ≤ C_sum * ‖v j‖ := fun j ↦ by
    have hfj_m : ContDiffOn ℝ m (f j) (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      (hf_cd j).of_le (WithTop.coe_le_coe.mpr le_top)
    obtain ⟨P_j, hP_deg, _, hP_eval⟩ :=
      exists_mvPolynomial_averagedTaylorPoly_of_contDiffOn x₀ ρ' m Ω.isOpen hfj_m hcl'
    let q_j := averagedTaylorPoly x₀ ρ' m (f j)
    have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q_j :=
      contDiff_averagedTaylorPoly_of_contDiffOn x₀ ρ' m Ω.isOpen hfj_m hcl'
    obtain ⟨w_j, hw_ae⟩ := exists_wkp_of_contDiff hΩ_bdd p m hq_cd
    have hw_poly : (TauCeti.Wkp.value m w_j : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict Ω] fun x ↦ MvPolynomial.eval (WithLp.ofLp x) P_j :=
      hw_ae.trans (Filter.EventuallyEq.of_eq (funext fun x ↦ (hP_eval x).symm))
    have hvw_cd : ContDiffOn ℝ m (f j - q_j) (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      hfj_m.sub (hq_cd.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
    have hvw_ae := value_sub_ae (v j) w_j (hv_ae j) hw_ae
    have hsem_est : ∀ {i : ℕ} (hi : i < m),
        TauCeti.Wkp.seminorm m i hi.le (v j - w_j) ≤
          dupontScottConst n m i (d / ρ) * d ^ (m - i) *
            TauCeti.Wkp.seminorm m m le_rfl (v j) := fun {i} hi ↦ by
      rw [TauCeti.Wkp.seminorm_eq_lpNorm_of_contDiffOn hi.le (v j - w_j)
            (hvw_cd.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hi.le))) hvw_ae,
          TauCeti.Wkp.seminorm_eq_lpNorm_of_contDiffOn le_rfl (v j) hfj_m (hv_ae j)]
      exact lpNorm_iteratedFDeriv_sub_averagedTaylorPoly_le hΩ_conv hΩ_bdd hρ hball hd hdiam p hi
        hfj_m (TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m (v j) hfj_m (hv_ae j) m le_rfl)
    have hnorm_est : ‖v j - w_j‖ ≤ C_sum * ‖v j‖ := by
      have hm_ae :
          iteratedFDeriv ℝ m (f j - q_j) =ᵐ[volume.restrict Ω] iteratedFDeriv ℝ m (f j) := by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        ext v
        have hfx : ContDiffAt ℝ m (f j) x := hfj_m.contDiffAt (Ω.isOpen.mem_nhds hx)
        have hqx : ContDiffAt ℝ m q_j x := (hq_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
        have hfq_eq : f j - q_j = f j + fun z ↦ (-1 : ℝ) • q_j z := by
          ext z; simp [sub_eq_add_neg]
        have hq_smul : (fun z ↦ (-1 : ℝ) • q_j z) = (-1 : ℝ) • q_j := rfl
        rw [hfq_eq, iteratedFDeriv_add_apply hfx (hqx.const_smul (-1 : ℝ)), add_apply, hq_smul,
          iteratedFDeriv_const_smul_apply hqx, smul_apply,
          iteratedFDeriv_averagedTaylorPoly_eq_zero x₀ ρ' m Ω.isOpen hfj_m hcl' x,
          zero_apply, smul_zero, add_zero]
      have hlp_m_eq : lpNorm (iteratedFDeriv ℝ m (f j - q_j)) p (volume.restrict Ω) =
          lpNorm (iteratedFDeriv ℝ m (f j)) p (volume.restrict Ω) := by
        simp only [lpNorm]; congr 1; exact eLpNorm_congr_ae hm_ae
      calc ‖v j - w_j‖
          ≤ ∑ i ∈ Finset.range (m + 1),
              lpNorm (iteratedFDeriv ℝ i (f j - q_j)) p (volume.restrict Ω) :=
            TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn m _ hvw_cd hvw_ae
        _ = (∑ i ∈ Finset.range m,
              lpNorm (iteratedFDeriv ℝ i (f j - q_j)) p (volume.restrict Ω)) +
              lpNorm (iteratedFDeriv ℝ m (f j - q_j)) p (volume.restrict Ω) :=
            Finset.sum_range_succ _ m
        _ ≤ (∑ i ∈ Finset.range m,
              dupontScottConst n m i (d / ρ) * d ^ (m - i) *
                TauCeti.Wkp.seminorm m m le_rfl (v j)) +
              lpNorm (iteratedFDeriv ℝ m (f j)) p (volume.restrict Ω) := by
            refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) hlp_m_eq.le
            have hs := hsem_est (Finset.mem_range.mp hi)
            rwa [TauCeti.Wkp.seminorm_eq_lpNorm_of_contDiffOn (Finset.mem_range.mp hi).le
              (v j - w_j) (hvw_cd.of_le (WithTop.coe_le_coe.mpr
                (Nat.cast_le.mpr (Finset.mem_range.mp hi).le))) hvw_ae] at hs
        _ ≤ (∑ i ∈ Finset.range m,
              dupontScottConst n m i (d / ρ) * d ^ (m - i) * ‖v j‖) + 1 * ‖v j‖ := by
            refine add_le_add (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (TauCeti.Wkp.seminorm_le_norm le_rfl (v j))
              (mul_nonneg (dupontScottConst_pos (by positivity)).le (by positivity))) ?_
            rw [one_mul]
            exact TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn m (v j)
              hfj_m (hv_ae j) m le_rfl
        _ = C_sum * ‖v j‖ := by simp only [C_sum, add_mul, one_mul, Finset.sum_mul]
    exact ⟨P_j, w_j, hP_deg, hw_poly, hsem_est, hnorm_est⟩
  choose P_seq w_seq hP_deg hP_ae hP_est hP_norm using happrox
  let y : ℕ → W_poly := fun j ↦
    ⟨Φ ⟨P_seq j, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hP_deg j)⟩,
      ⟨⟨P_seq j, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hP_deg j)⟩, rfl⟩⟩
  have hy_eq : ∀ j, (y j : TauCeti.Wkp volume Ω p m) = w_seq j := fun j ↦ by
    apply TauCeti.Wkp.ext m; apply Lp.ext
    exact (value_polyToWkp_ae_eq hΩ_bdd p (m - 1) m _).trans (hP_ae j).symm
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hv_tendsto).exists_norm_le
  have hy_bdd : Bornology.IsBounded (Set.range y) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨(C_sum + 1) * B, ?_⟩
    rintro _ ⟨j, rfl⟩; change ‖(y j : TauCeti.Wkp volume Ω p m)‖ ≤ _; rw [hy_eq j]
    have hvj : ‖v j‖ ≤ B := hB (v j) ⟨j, rfl⟩
    have h1 : ‖w_seq j‖ ≤ ‖v j - w_seq j‖ + ‖v j‖ := by
      rw [norm_sub_rev]; simpa using norm_add_le (w_seq j - v j) (v j)
    have hC_sum_nn : 0 ≤ C_sum := add_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (dupontScottConst_pos (by positivity)).le (by positivity)) zero_le_one
    calc ‖w_seq j‖ ≤ C_sum * ‖v j‖ + ‖v j‖ := h1.trans (add_le_add (hP_norm j) le_rfl)
      _ = (C_sum + 1) * ‖v j‖ := by ring
      _ ≤ (C_sum + 1) * B := mul_le_mul_of_nonneg_left hvj (by positivity)
  obtain ⟨y₀, -, psi, hpsi_mono, hy_tendsto⟩ :=
    tendsto_subseq_of_bounded hy_bdd fun j ↦ Set.mem_range_self j
  obtain ⟨Q₀, hQ₀⟩ := y₀.2
  let P : MvPolynomial (Fin n) ℝ := Q₀.1
  have hP_deg0 : P.totalDegree ≤ m - 1 := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp Q₀.2
  obtain ⟨w, hw_ae⟩ := exists_wkp_of_contDiff hΩ_bdd p m (contDiff_mvPolynomial_eval P)
  have hw_y₀ : w = (y₀ : TauCeti.Wkp volume Ω p m) := by
    apply TauCeti.Wkp.ext m; apply Lp.ext; rw [← hQ₀]
    exact hw_ae.trans (value_polyToWkp_ae_eq hΩ_bdd p (m - 1) m Q₀).symm
  refine ⟨P, w, hP_deg0, hw_ae, fun {i} hi ↦ ?_⟩
  have hv_sub : Filter.Tendsto (fun j ↦ v (psi j)) Filter.atTop (nhds u) :=
    hv_tendsto.comp hpsi_mono.tendsto_atTop
  have hy_coe : Filter.Tendsto (fun j ↦ (y (psi j) : TauCeti.Wkp volume Ω p m)) Filter.atTop
      (nhds w) := by
    rw [hw_y₀]; exact (continuous_subtype_val.tendsto y₀).comp hy_tendsto
  have h_lhs : Filter.Tendsto
      (fun j ↦ TauCeti.Wkp.seminorm m i hi.le (v (psi j) - w_seq (psi j)))
      Filter.atTop (nhds (TauCeti.Wkp.seminorm m i hi.le (u - w))) := by
    simp_rw [← hy_eq]
    exact (TauCeti.Wkp.continuous_seminorm hi.le).continuousAt.tendsto.comp (hv_sub.sub hy_coe)
  have h_rhs : Filter.Tendsto
      (fun j ↦ dupontScottConst n m i (d / ρ) * d ^ (m - i) *
        TauCeti.Wkp.seminorm m m le_rfl (v (psi j))) Filter.atTop
      (nhds (dupontScottConst n m i (d / ρ) * d ^ (m - i) *
        TauCeti.Wkp.seminorm m m le_rfl u)) :=
    ((TauCeti.Wkp.continuous_seminorm (le_refl m)).continuousAt.tendsto.comp hv_sub).const_mul _
  exact le_of_tendsto_of_tendsto h_lhs h_rhs
    (Filter.Eventually.of_forall fun j ↦ hP_est (psi j) hi)

/-- **Uniform Chunkiness-Constant Convex Bramble–Hilbert Seminorm Approximation (`1 ≤ p < ∞`,
`m ≥ 1`)**: for every ambient dimension `n` and chunkiness bound `γ > 0`, there exists a constant
`C > 0` depending only on `(n, γ)` such that for every `1 ≤ p < ∞`, `m ≥ 1`, bounded convex open
domain `Ω ⊆ ℝ^n` containing `Metric.ball x₀ ρ` (`0 < ρ`) with `Metric.diam (Ω : Set _) ≤ d`
(`0 < d`) and `d / ρ ≤ γ`, and `u : TauCeti.Wkp volume Ω p m`, there exist
`P : MvPolynomial (Fin n) ℝ` of total degree at most `m - 1` and its Sobolev representative
`w : TauCeti.Wkp volume Ω p m` satisfying
`TauCeti.Wkp.seminorm m i hi.le (u - w) ≤ C * d ^ (m - i) * TauCeti.Wkp.seminorm m m le_rfl u`
for all `i < m`. -/
theorem exists_chunkiness_const_poly_sub_wkp_seminorm_le (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin n))},
        Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {ρ d : ℝ},
          0 < ρ → Metric.ball x₀ ρ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
          0 < d → Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ≤ d → d / ρ ≤ γ →
          ∀ u : TauCeti.Wkp volume Ω p m,
            ∃ (P : MvPolynomial (Fin n) ℝ) (w : TauCeti.Wkp volume Ω p m),
              P.totalDegree ≤ m - 1 ∧
              (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
                (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) P) ∧
              ∀ {i : ℕ} (hi : i < m),
                TauCeti.Wkp.seminorm m i hi.le (u - w) ≤
                  C * d ^ (m - i) * TauCeti.Wkp.seminorm m m le_rfl u := by
  let C : ℝ := 2 ^ n * (1 + (2 * γ) ^ n)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {m} hm p _ hp Ω hΩ_conv hΩ_bdd {x₀ ρ d} hρ hball hd hdiam hγ_le u ↦ ?_⟩
  obtain ⟨P, w, hP_deg, hw_ae, h_est⟩ := exists_poly_sub_wkp_seminorm_le_of_convex hm p hp
    hΩ_conv hΩ_bdd hρ hball hd hdiam u
  refine ⟨P, w, hP_deg, hw_ae, fun {i} hi ↦ ?_⟩
  have hconst_le : dupontScottConst n m i (d / ρ) ≤ C := by
    calc dupontScottConst n m i (d / ρ)
        ≤ dupontScottConst n m i γ := dupontScottConst_mono (by positivity) hγ_le
      _ = ((m - i - 1).factorial : ℝ)⁻¹ * C := rfl
      _ ≤ 1 * C := mul_le_mul_of_nonneg_right
          (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)))
          hC_pos.le
      _ = C := one_mul C
  calc TauCeti.Wkp.seminorm m i hi.le (u - w)
      ≤ dupontScottConst n m i (d / ρ) * d ^ (m - i) * TauCeti.Wkp.seminorm m m le_rfl u :=
        h_est hi
    _ ≤ C * d ^ (m - i) * TauCeti.Wkp.seminorm m m le_rfl u := by
        have hsem_nn : 0 ≤ TauCeti.Wkp.seminorm m m le_rfl u := apply_nonneg _ _
        gcongr

/-- **Sharp Convex Bramble–Hilbert `W^{m, ∞}(Ω)` Seminorm Approximation (`p = ∞, m ≥ 1`)**:
on a bounded convex open domain `Ω ⊆ ℝ^n` containing `Metric.ball x₀ ρ` (`0 < ρ`) with
`Metric.diam (Ω : Set _) ≤ d` (`0 < d`), for every `u : TauCeti.Wkp volume Ω ⊤ m` represented
almost everywhere on `Ω` by `f ∈ C^m(Ω)`, there exist a multivariate polynomial
`P : MvPolynomial (Fin n) ℝ` of total degree at most `m - 1` and a Sobolev representative
`w : TauCeti.Wkp volume Ω ⊤ m` of `P` satisfying simultaneously for all `i < m` both
`TauCeti.Wkp.seminorm m i hi.le (u - w) ≤ ((m - i)!)⁻¹ * d ^ (m - i) *`
`TauCeti.Wkp.seminorm m m le_rfl u` and the pointwise derivative bound
`∀ x ∈ Ω, ‖iteratedFDeriv ℝ i (fun z ↦ f z - MvPolynomial.eval (WithLp.ofLp z) P) x‖ ≤
  ((m - i)!)⁻¹ * d ^ (m - i) * TauCeti.Wkp.seminorm m m le_rfl u`. -/
theorem exists_poly_sub_wkp_top_seminorm_le_of_convex {n m : ℕ} (_hm : 1 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ d : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball x₀ ρ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hd : 0 < d) (hdiam : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ≤ d)
    (u : TauCeti.Wkp volume Ω ⊤ m) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ m f (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hu : (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] f) :
    ∃ (P : MvPolynomial (Fin n) ℝ) (w : TauCeti.Wkp volume Ω ⊤ m),
      P.totalDegree ≤ m - 1 ∧
      (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) P) ∧
      ∀ {i : ℕ} (hi : i < m),
        TauCeti.Wkp.seminorm m i hi.le (u - w) ≤
          ((m - i).factorial : ℝ)⁻¹ * d ^ (m - i) * TauCeti.Wkp.seminorm m m le_rfl u ∧
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖iteratedFDeriv ℝ i (fun z ↦ f z - MvPolynomial.eval (WithLp.ofLp z) P) x‖ ≤
            ((m - i).factorial : ℝ)⁻¹ * d ^ (m - i) * TauCeti.Wkp.seminorm m m le_rfl u := by
  let ρ' := ρ / 2
  have hρ' : 0 < ρ' := half_pos hρ
  have hcl' : Metric.closedBall x₀ ρ' ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hball
  have hvol_pos : 0 < volume.real (Metric.ball x₀ ρ') := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hρ'⟩,
      measure_ball_lt_top⟩
  obtain ⟨P, hP_deg, _, hP_eval⟩ :=
    exists_mvPolynomial_averagedTaylorPoly_of_contDiffOn x₀ ρ' m Ω.isOpen hf hcl'
  let q := averagedTaylorPoly x₀ ρ' m f
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q :=
    contDiff_averagedTaylorPoly_of_contDiffOn x₀ ρ' m Ω.isOpen hf hcl'
  obtain ⟨w, hw_ae⟩ := exists_wkp_of_contDiff hΩ_bdd ⊤ m hq_cd
  have hw_poly : (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict Ω] fun x ↦ MvPolynomial.eval (WithLp.ofLp x) P :=
    hw_ae.trans (Filter.EventuallyEq.of_eq (funext fun x ↦ (hP_eval x).symm))
  refine ⟨P, w, hP_deg, hw_poly, fun {i} hi ↦ ?_⟩
  let M : ℝ := TauCeti.Wkp.seminorm m m le_rfl u
  have hM_nn : 0 ≤ M := apply_nonneg _ _
  have hpt_m : ∀ z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖iteratedFDeriv ℝ m f z‖ ≤ M := fun z hz ↦
    TauCeti.Wkp.norm_iteratedFDeriv_le_seminorm_exponent_top_of_contDiffOn le_rfl u hf hu hz
  have hfun_eq : (fun z ↦ f z - MvPolynomial.eval (WithLp.ofLp z) P) = f - q := by
    ext z; simp [q, hP_eval z]
  have hcont_m := contDiffOn_continuousOn_iteratedFDeriv Ω.isOpen hf le_rfl
  have hpt_i : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖iteratedFDeriv ℝ i (fun z ↦ f z - MvPolynomial.eval (WithLp.ofLp z) P) x‖ ≤
        ((m - i).factorial : ℝ)⁻¹ * d ^ (m - i) * M := by
    intro x hx
    rw [hfun_eq]
    have hb1 := norm_iteratedFDeriv_sub_averagedTaylorPoly_le hΩ_conv hΩ_bdd hρ hball hd hdiam
      hi hf hx
    have hbeta : ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - i - 1) = ((m - i : ℕ) : ℝ)⁻¹ := by
      have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ -((1 - s) ^ (m - i) / ((m - i : ℕ) : ℝ)))
            ((1 - t) ^ (m - i - 1)) t := fun t _ ↦ by
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        have hne : ((m - i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m - i ≠ 0)
        exact ((hsub.pow (m - i)).div_const ((m - i : ℕ) : ℝ)).neg.congr_deriv
          (by field_simp [hne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hderiv t (by simpa using ht))
        ((continuous_const.sub continuous_id).pow _).continuousOn.intervalIntegrable]
      simp [zero_pow (by omega : m - i ≠ 0)]
    have hb2_in : ∀ y ∈ Metric.ball x₀ ρ',
        ∫ t in (0 : ℝ)..1,
          (1 - t) ^ (m - i - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖ ≤
          ((m - i : ℕ) : ℝ)⁻¹ * M := fun y hy ↦ by
      have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          y + s • (x - y) ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun s hs ↦
        convex_segment_mem hΩ_conv hx (hcl' (Metric.ball_subset_closedBall hy)) hs.1 hs.2
      calc ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - i - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖
          ≤ ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - i - 1) * M :=
            intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
              ((((continuous_const.sub continuous_id).pow _).continuousOn.mul
                (hcont_m.norm.comp
                  (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
                  fun s hs ↦ hseg s (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
                    hs))).intervalIntegrable)
              (((continuous_const.sub continuous_id).pow _).continuousOn.mul
                continuousOn_const).intervalIntegrable
              fun t ht ↦ mul_le_mul_of_nonneg_left (hpt_m _ (hseg t ht))
                (pow_nonneg (sub_nonneg.mpr ht.2) _)
        _ = (∫ t in (0 : ℝ)..1, (1 - t) ^ (m - i - 1)) * M :=
            intervalIntegral.integral_mul_const _ _
        _ = ((m - i : ℕ) : ℝ)⁻¹ * M := by rw [hbeta]
    have hfac_eq : ((m - i - 1).factorial : ℝ)⁻¹ * ((m - i : ℕ) : ℝ)⁻¹ =
        ((m - i).factorial : ℝ)⁻¹ := by
      have hsplit : m - i = (m - i - 1) + 1 := by omega
      conv_rhs => rw [hsplit, Nat.factorial_succ, Nat.cast_mul, mul_inv]
      rw [← hsplit]; ring
    calc ‖iteratedFDeriv ℝ i (f - q) x‖
        ≤ (volume.real (Metric.ball x₀ ρ'))⁻¹ * ∫ _ in Metric.ball x₀ ρ',
              (((m - i - 1).factorial : ℝ)⁻¹ * d ^ (m - i) * (((m - i : ℕ) : ℝ)⁻¹ * M)) :=
          hb1.trans (mul_le_mul_of_nonneg_left
            (setIntegral_mono_on (integrableOn_taylorRemainder_kernel hΩ_conv hcl' hf hx _)
              (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball
              fun y hy ↦ mul_le_mul_of_nonneg_left (hb2_in y hy) (by positivity)) (by positivity))
      _ = ((m - i).factorial : ℝ)⁻¹ * d ^ (m - i) * M := by
          rw [setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hvol_pos.ne', ← hfac_eq]; ring
  exact ⟨TauCeti.Wkp.seminorm_exponent_top_le_of_contDiffOn hi.le (u - w)
      ((hf.sub (hq_cd.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))).of_le
        (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hi.le)))
      (value_sub_ae u w hu hw_ae) (by positivity) (fun x hx ↦ by
        have hx' := hpt_i x hx; rw [hfun_eq] at hx'; exact hx'), hpt_i⟩

/-- **Sharp Convex Bramble–Hilbert `L^∞(Ω)` Approximation (`p = ∞, m ≥ 1, i = 0`)**:
on a bounded convex open domain `Ω ⊆ ℝ^n` containing `Metric.ball x₀ ρ` (`0 < ρ`) with
`Metric.diam (Ω : Set _) ≤ d` (`0 < d`), for every `u : TauCeti.Wkp volume Ω ⊤ m` represented
almost everywhere on `Ω` by `f ∈ C^m(Ω)`, there exists a multivariate polynomial
`P : MvPolynomial (Fin n) ℝ` of total degree at most `m - 1` satisfying both the `L^∞(Ω)`
seminorm estimate and the pointwise uniform bound
`∀ x ∈ Ω, |f x - MvPolynomial.eval (WithLp.ofLp x) P| ≤
  (m!)⁻¹ * d ^ m * TauCeti.Wkp.seminorm m m le_rfl u`. -/
theorem exists_poly_sub_eLpNorm_top_le_of_convex {n m : ℕ} (hm : 1 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ d : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball x₀ ρ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hd : 0 < d) (hdiam : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ≤ d)
    (u : TauCeti.Wkp volume Ω ⊤ m) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ m f (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hu : (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] f) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      P.totalDegree ≤ m - 1 ∧
      lpNorm (fun x ↦ f x - MvPolynomial.eval (WithLp.ofLp x) P) ⊤ (volume.restrict Ω) ≤
        (m.factorial : ℝ)⁻¹ * d ^ m * TauCeti.Wkp.seminorm m m le_rfl u ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |f x - MvPolynomial.eval (WithLp.ofLp x) P| ≤
          (m.factorial : ℝ)⁻¹ * d ^ m * TauCeti.Wkp.seminorm m m le_rfl u := by
  obtain ⟨P, _, hP_deg, _, h_est⟩ :=
    exists_poly_sub_wkp_top_seminorm_le_of_convex hm hΩ_conv hΩ_bdd hρ hball hd hdiam u hf hu
  have hpt_abs : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |f x - MvPolynomial.eval (WithLp.ofLp x) P| ≤
        (m.factorial : ℝ)⁻¹ * d ^ m * TauCeti.Wkp.seminorm m m le_rfl u := fun x hx ↦ by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.sub_zero] using (h_est hm).2 x hx
  have hsub_cont : ContinuousOn (fun x ↦ f x - MvPolynomial.eval (WithLp.ofLp x) P)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    hf.continuousOn.sub (contDiff_mvPolynomial_eval P).continuous.continuousOn
  have hM_nn : 0 ≤ (m.factorial : ℝ)⁻¹ * d ^ m * TauCeti.Wkp.seminorm m m le_rfl u :=
    mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨P, hP_deg, ?_, hpt_abs⟩
  simp only [lpNorm, eLpNorm_exponent_top (hsub_cont.aestronglyMeasurable Ω.isOpen.measurableSet)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound ?_)).trans_eq
    (ENNReal.toReal_ofReal hM_nn)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simpa [Real.norm_eq_abs] using hpt_abs x hx

/-! ### 2. Non-Vacuity Witness on the Open Unit Interval -/

example (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 1))) (x₀ : EuclideanSpace ℝ (Fin 1)) (ρ d : ℝ)
      (u : TauCeti.Wkp volume Ω p m) (f : EuclideanSpace ℝ (Fin 1) → ℝ),
      Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      0 < ρ ∧ Metric.ball x₀ ρ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      0 < d ∧ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 1))) ≤ d ∧
      ContDiffOn ℝ m f (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict Ω] f ∧
      u ≠ 0 := by
  have hcoord_cd : ContDiff ℝ (⊤ : ℕ∞) fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).comp
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap).contDiff
  let Ω : Opens (EuclideanSpace ℝ (Fin 1)) :=
    ⟨{x | x 0 ∈ Set.Ioo (0 : ℝ) 1}, isOpen_Ioo.preimage hcoord_cd.continuous⟩
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ)
  have hdist_eq : ∀ x y : EuclideanSpace ℝ (Fin 1), dist x y = |x 0 - y 0| := fun x y ↦ by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  have hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 1))) := fun x hx y hy a b ha hb hab ↦
    convex_Ioo 0 1 hx hy ha hb hab
  have hΩ_diam : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 1))) ≤ 1 :=
    Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ by
      have hx' : 0 < x 0 ∧ x 0 < 1 := hx; have hy' : 0 < y 0 ∧ y 0 < 1 := hy
      rw [hdist_eq, abs_le]; exact ⟨by linarith, by linarith⟩
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ by
      have hx' : 0 < x 0 ∧ x 0 < 1 := hx
      rw [EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩⟩
  have hball : Metric.ball x₀ (1 / 2) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 1))) := fun y hy ↦ by
    rw [Metric.mem_ball, hdist_eq, abs_lt] at hy
    change y 0 ∈ Set.Ioo (0 : ℝ) 1; simp only [x₀] at hy; exact ⟨by linarith, by linarith⟩
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ m + 1
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := (hcoord_cd.pow m).add contDiff_const
  obtain ⟨u, hu_ae⟩ := exists_wkp_of_contDiff hΩ_bdd p m hf_cd
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    subst hu0
    have hz : (TauCeti.Wkp.value m (0 : TauCeti.Wkp volume Ω p m) :
        EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict Ω] 0 := by
      rw [show TauCeti.Wkp.value m (0 : TauCeti.Wkp volume Ω p m) = 0 by
        simpa using TauCeti.Wkp.value_smul m (0 : ℝ) (0 : TauCeti.Wkp volume Ω p m)]
      exact Lp.coeFn_zero ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    have hnull : volume (Metric.ball x₀ (1 / 2)) = 0 := by
      rw [← Set.inter_eq_right.mpr hball, Set.inter_comm,
        ← Measure.restrict_apply measurableSet_ball]
      refine measure_mono_null (fun y hy ↦ ?_) (hz.symm.trans hu_ae)
      have hyΩ : 0 < y 0 := (hball hy).1
      exact (by dsimp only [f]; positivity : 0 < f y).ne
    exact (Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self (by norm_num)⟩).ne' hnull
  exact ⟨Ω, x₀, 1 / 2, 1, u, f, hΩ_conv, hΩ_bdd, by norm_num, hball, zero_lt_one, hΩ_diam,
    hf_cd.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top), hu_ae, hu_ne⟩

end BrambleHilbert

end PaperLib.NumericalAnalysis.FiniteElement
