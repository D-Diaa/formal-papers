module

public import PaperLib.NumericalAnalysis.PolyhedralFEM.FractionalSobolev

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Positive-Order Fractional Ball-Averaged Taylor Error Bounds on Polyhedral Cells

Establishes mesh-uniform $L^2(K)$ and $H^1(K)$ positive-order fractional Sobolev error bounds
for the ball-averaged Taylor polynomial `ballAvgTaylorPoly r₀` on inscribed-ball polyhedral cells
in $\mathbb{R}^3$ at fractional orders $r_0 + \sigma$ ($r_0 \ge 1$, $\sigma \in (0, 1)$) under
standard Lean axioms. Both constants $C_{\mathrm{rem}}$ and $C_{\mathrm{dir}}$ depend only on
$(\rho, r_0, \sigma)$ and are quantified uniformly before the polyhedral mesh `M`.

## Main results

* `PaperLib.NumericalAnalysis.FiniteElement.exists_ballAvgTaylorPoly_pos_frac_l2_bound`:
  mesh-uniform $L^2(K)$ fractional Taylor error bound at rate $h_K^{2(r_0 + \sigma)}$ for
  $r_0 \ge 1$ and $\sigma \in (0, 1)$.
* `PaperLib.NumericalAnalysis.FiniteElement.exists_fderiv_ballAvgTaylorPoly_pos_frac_l2_bound`:
  mesh-uniform $H^1(K)$ gradient fractional Taylor error bound at rate $h_K^{2(r_0 + \sigma)}$
  for $r_0 \ge 1$ and $\sigma \in (0, 1)$.

## References

* V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer-Verlag, Berlin, 2007,
  ISBN 978-3-540-34513-8, DOI `10.1007/978-3-540-34514-5`.
* Lawrence Craig Evans and Ronald F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  2nd edition, CRC Press, Boca Raton, FL, 2025, ISBN 978-1-032-94644-3,
  DOI `10.1201/9781003583004`, Zbl 1569.28001.

## Tags

Bramble-Hilbert, averaged Taylor polynomial, fractional Sobolev space, polyhedral mesh
-/

public section

noncomputable section

namespace PaperLib.NumericalAnalysis.FiniteElement

open Bornology Filter MeasureTheory Metric Module NumericalAnalysis.PolyhedralFEM Set TauCeti
  TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

private lemma integrableOn_ball_of_continuous {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IntegrableOn f (Metric.ball x₀ r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
    ball_subset_closedBall

private lemma integrable_prod_restrict_of_compact {α β : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [T2Space α]
    [MeasurableSpace β] [TopologicalSpace β] [T2Space β]
    [OpensMeasurableSpace (α × β)]
    {μ : Measure α} {ν : Measure β} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    [SFinite μ] [SFinite ν]
    {A KA : Set α} {B KB : Set β} (hKA : IsCompact KA) (hKB : IsCompact KB)
    (hA : A ⊆ KA) (hB : B ⊆ KB) {g : α × β → ℝ} (hg : Continuous g) :
    Integrable g ((μ.restrict A).prod (ν.restrict B)) := by
  rw [Measure.prod_restrict]
  exact (hg.continuousOn.integrableOn_compact (hKA.prod hKB)).mono_set (Set.prod_mono hA hB)

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (MeasureTheory.integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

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

private lemma integrableOn_comp_affine {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (M : PolyhedralMesh 3 Ω) {K : M.Cell} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : MeasurableSet S) {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin 3))
    (himg : (fun z ↦ a • z + b) '' S ⊆ M.cell K)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : IntegrableOn g (M.cell K)) :
    IntegrableOn (fun z ↦ g (a • z + b)) S := by
  let E := EuclideanSpace ℝ (Fin 3)
  let φ : E → E := fun z ↦ a • z + b
  have hφ_inj : Set.InjOn φ S := fun z₁ _ z₂ _ h ↦
    smul_right_injective E ha.ne' (add_right_cancel h)
  have hφ_deriv : ∀ z ∈ S,
      HasFDerivWithinAt φ (a • ContinuousLinearMap.id ℝ E) S z := fun z _ ↦
    (((hasFDerivAt_id z).const_smul a).add_const b).hasFDerivWithinAt
  have hdet : |(a • ContinuousLinearMap.id ℝ E).det| = a ^ 3 := by
    change |LinearMap.det ((a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E)| = a ^ 3
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos ha 3)]
  have h1 := ((MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (μ := volume) hS hφ_deriv hφ_inj g).mp (hg.mono_set himg)).const_mul (a⁻¹ ^ 3)
  exact IntegrableOn.congr_fun h1 (fun z _ ↦ by
    dsimp [φ]
    rw [hdet, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 ha.ne'), one_mul]) hS

private lemma mul_pow_le_div_mul {k a r d s c H : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a)
    (hd : 0 < d) (n : ℕ) (hbound : r ^ n * d ^ s ≤ c * H) :
    k * a * r ^ n ≤ (k * c * H) * (a / d ^ s) := by
  have hds : 0 < d ^ s := Real.rpow_pos_of_pos hd s
  calc k * a * r ^ n = (k * (a / d ^ s)) * (r ^ n * d ^ s) := by
        field_simp [hds.ne']
    _ ≤ (k * (a / d ^ s)) * (c * H) := by gcongr
    _ = (k * c * H) * (a / d ^ s) := by ring

@[local irreducible]
private def fracTaylorRemKernel (r₀ : ℕ) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) : ℝ :=
  (iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) - iteratedFDeriv ℝ r₀ u y) (fun _ : Fin r₀ ↦ x - y)

private lemma fracTaylorRemKernel_eq (r₀ : ℕ) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    fracTaylorRemKernel r₀ u x y τ =
      iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) (fun _ : Fin r₀ ↦ x - y) -
        iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y) := by
  simp [fracTaylorRemKernel]

private lemma continuous_fracTaylorRemKernel (r₀ : ℕ) {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ r₀ u) :
    Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
      fracTaylorRemKernel r₀ u p.1 p.2.1 p.2.2 := by
  have h_eq : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
      fracTaylorRemKernel r₀ u p.1 p.2.1 p.2.2) = fun p ↦
        iteratedFDeriv ℝ r₀ u (p.2.1 + p.2.2 • (p.1 - p.2.1)) (fun _ : Fin r₀ ↦ p.1 - p.2.1) -
          iteratedFDeriv ℝ r₀ u p.2.1 (fun _ : Fin r₀ ↦ p.1 - p.2.1) := by
    ext p; exact fracTaylorRemKernel_eq r₀ u p.1 p.2.1 p.2.2
  rw [h_eq]
  have hp1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
      p.2.1 + p.2.2 • (p.1 - p.2.1) :=
    (continuous_fst.comp continuous_snd).add
      ((continuous_snd.comp continuous_snd).smul
        (continuous_fst.sub (continuous_fst.comp continuous_snd)))
  have hv : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (fun _ : Fin r₀ ↦ p.1 - p.2.1) :=
    continuous_pi fun _ ↦ continuous_fst.sub (continuous_fst.comp continuous_snd)
  exact (continuous_iteratedFDeriv_apply hu hp1 hv).sub
    (continuous_iteratedFDeriv_apply hu (continuous_fst.comp continuous_snd) hv)

private lemma fracTaylorRemKernel_sq_le (r₀ : ℕ) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    (fracTaylorRemKernel r₀ u x y τ) ^ 2 ≤
      ‖iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) - iteratedFDeriv ℝ r₀ u y‖ ^ 2 *
        ‖x - y‖ ^ (2 * r₀) := by
  have h1 : |fracTaylorRemKernel r₀ u x y τ| ≤
      ‖iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) - iteratedFDeriv ℝ r₀ u y‖ * ‖x - y‖ ^ r₀ := by
    calc |fracTaylorRemKernel r₀ u x y τ|
        ≤ ‖iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) - iteratedFDeriv ℝ r₀ u y‖ *
            ∏ _ : Fin r₀, ‖x - y‖ := by
          simpa only [fracTaylorRemKernel, Real.norm_eq_abs] using
            ContinuousMultilinearMap.le_opNorm
              (iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) - iteratedFDeriv ℝ r₀ u y)
              (fun _ : Fin r₀ ↦ x - y)
      _ = ‖iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) - iteratedFDeriv ℝ r₀ u y‖ *
            ‖x - y‖ ^ r₀ := by
          simp [Finset.prod_const, Fintype.card_fin]
  calc (fracTaylorRemKernel r₀ u x y τ) ^ 2
      = |fracTaylorRemKernel r₀ u x y τ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) - iteratedFDeriv ℝ r₀ u y‖ *
          ‖x - y‖ ^ r₀) ^ 2 := by gcongr
    _ = ‖iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) - iteratedFDeriv ℝ r₀ u y‖ ^ 2 *
          ‖x - y‖ ^ (2 * r₀) := by
        rw [mul_pow, ← pow_mul, mul_comm r₀ 2]

private lemma integrableOn_ball_taylorTerm {r₀ j : ℕ} (hj : j ≤ r₀)
    (x xK : EuclideanSpace ℝ (Fin 3)) (rB : ℝ)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ r₀ u) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ : Fin j ↦ x - y))
      (Metric.ball xK rB) :=
  integrableOn_ball_of_continuous xK rB
    (continuous_const.mul (continuous_iteratedFDeriv_apply (hu.of_le (by exact_mod_cast hj))
      continuous_id (continuous_pi fun _ ↦ continuous_const.sub continuous_id)))

private lemma sub_ballAvgTaylorPoly_eq_fracKernel_integral
    (r₀ : ℕ) (hr₀ : 1 ≤ r₀) (xK : EuclideanSpace ℝ (Fin 3)) {rB : ℝ} (hrB : 0 < rB)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ r₀ u) (x : EuclideanSpace ℝ (Fin 3)) :
    u x - ballAvgTaylorPoly r₀ xK rB u x =
      ((r₀ - 1).factorial : ℝ)⁻¹ * (volume.real (Metric.ball xK rB))⁻¹ *
        ∫ y in Metric.ball xK rB, ∫ τ in (0 : ℝ)..1,
          (1 - τ) ^ (r₀ - 1) * fracTaylorRemKernel r₀ u x y τ := by
  let E := EuclideanSpace ℝ (Fin 3)
  let B := Metric.ball xK rB
  let k := r₀ - 1
  have hk_succ : k + 1 = r₀ := Nat.sub_add_cancel hr₀
  have hsub_k := sub_ballAvgTaylorPoly_eq_integral (k := k) (xK := xK) hrB
    (by convert hu using 2; exact_mod_cast hk_succ) x
  have hsplit_P : ballAvgTaylorPoly r₀ xK rB u x = ballAvgTaylorPoly k xK rB u x +
      (r₀.factorial : ℝ)⁻¹ * (volume.real B)⁻¹ *
        ∫ y in B, iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y) := by
    have hint_k : IntegrableOn (fun y : E ↦ ∑ j ∈ Finset.range (k + 1),
        (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ : Fin j ↦ x - y))
        (Metric.ball xK rB) :=
      MeasureTheory.integrable_finsetSum _ fun j hj ↦ integrableOn_ball_taylorTerm
        (by have := Finset.mem_range.mp hj; omega) x xK rB hu
    have hint_r₀ : IntegrableOn (fun y : E ↦
        (r₀.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y))
        (Metric.ball xK rB) :=
      integrableOn_ball_taylorTerm le_rfl x xK rB hu
    have hint_k1 : IntegrableOn (fun y : E ↦
        ((k + 1).factorial : ℝ)⁻¹ *
          iteratedFDeriv ℝ (k + 1) u y (fun _ : Fin (k + 1) ↦ x - y))
        (Metric.ball xK rB) := by
      have h_eq : ∀ (m : ℕ) (_ : m = r₀),
          IntegrableOn (fun y : E ↦
            (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m u y (fun _ : Fin m ↦ x - y))
            (Metric.ball xK rB) := by
        rintro m rfl; exact hint_r₀
      exact h_eq (k + 1) hk_succ
    have heq_sum : (fun y : E ↦ ∑ j ∈ Finset.range (k + 1 + 1),
        (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ : Fin j ↦ x - y)) =
        fun y : E ↦ (∑ j ∈ Finset.range (k + 1),
          (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ : Fin j ↦ x - y)) +
          ((k + 1).factorial : ℝ)⁻¹ *
            iteratedFDeriv ℝ (k + 1) u y (fun _ : Fin (k + 1) ↦ x - y) := by
      ext y; exact Finset.sum_range_succ _ (k + 1)
    rw [← hk_succ]
    simp only [ballAvgTaylorPoly_def, B]
    rw [heq_sum, integral_add hint_k hint_k1, integral_const_mul, mul_add]
    ring
  have h_int_tau : ∀ y : E,
      ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k * iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y) =
        (r₀ : ℝ)⁻¹ * iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y) := fun y ↦ by
    rw [intervalIntegral.integral_mul_const]
    have h1 : ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k = ((k + 1 : ℕ) : ℝ)⁻¹ := by
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (k + 1))
            (((k + 1 : ℕ) : ℝ) * (1 - τ) ^ k * (-1)) τ := fun τ _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) τ := by
          have h := (hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)
          rwa [zero_sub] at h
        have hpow := HasDerivAt.fun_pow hlin (k + 1)
        rwa [Nat.add_sub_cancel] at hpow
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable
          (by fun_prop : Continuous fun τ : ℝ ↦ ((k + 1 : ℕ) : ℝ) * (1 - τ) ^ k * (-1)) 0 1)
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at hint
      simp only [sub_self, zero_pow (Nat.succ_ne_zero k), sub_zero, one_pow, zero_sub] at hint
      have hmul : ((k + 1 : ℕ) : ℝ) * ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k = 1 := by linarith
      calc ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k
          = ((k + 1 : ℕ) : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ) * ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k) := by
              rw [← mul_assoc, inv_mul_cancel₀ hk1_ne, one_mul]
        _ = ((k + 1 : ℕ) : ℝ)⁻¹ := by rw [hmul, mul_one]
    rw [h1, hk_succ]
  have h_int_y : ∫ y in B, ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k * fracTaylorRemKernel r₀ u x y τ =
      (∫ y in B, ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k *
        iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y)) (fun _ : Fin (k + 1) ↦ x - y)) -
      (r₀ : ℝ)⁻¹ * ∫ y in B, iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y) := by
    have hpt_y : ∀ y : E,
        ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k * fracTaylorRemKernel r₀ u x y τ =
          (∫ τ in (0 : ℝ)..1, (1 - τ) ^ k *
            iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) (fun _ : Fin r₀ ↦ x - y)) -
          (r₀ : ℝ)⁻¹ * iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y) := fun y ↦ by
      have heq : (fun τ : ℝ ↦ (1 - τ) ^ k * fracTaylorRemKernel r₀ u x y τ) = fun τ ↦
          (1 - τ) ^ k * iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) (fun _ : Fin r₀ ↦ x - y) -
          (1 - τ) ^ k * iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y) := by
        ext τ; rw [fracTaylorRemKernel_eq, mul_sub]
      have hc1 : Continuous fun τ : ℝ ↦ (1 - τ) ^ k *
          iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) (fun _ : Fin r₀ ↦ x - y) :=
        (by fun_prop : Continuous fun τ : ℝ ↦ (1 - τ) ^ k).mul
          (continuous_iteratedFDeriv_apply hu (by fun_prop) continuous_const)
      have hc2 : Continuous fun τ : ℝ ↦ (1 - τ) ^ k *
          iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y) := by fun_prop
      rw [heq, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1)
        (hc2.intervalIntegrable 0 1), h_int_tau]
    simp_rw [hpt_y]
    have hcont_yτ : Continuous fun q : E × ℝ ↦ (1 - q.2) ^ k *
        iteratedFDeriv ℝ r₀ u (q.1 + q.2 • (x - q.1)) (fun _ : Fin r₀ ↦ x - q.1) :=
      (by fun_prop : Continuous fun q : E × ℝ ↦ (1 - q.2) ^ k).mul
        (continuous_iteratedFDeriv_apply hu
          (continuous_fst.add (continuous_snd.smul (continuous_const.sub continuous_fst)))
          (continuous_pi fun _ ↦ continuous_const.sub continuous_fst))
    have hint_y1 : IntegrableOn
        (fun y : E ↦ ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k *
          iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) (fun _ : Fin r₀ ↦ x - y)) B := by
      have h_eq_ioc : (fun y : E ↦ ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k *
          iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) (fun _ : Fin r₀ ↦ x - y)) =
          fun y : E ↦ ∫ τ in Set.Ioc (0 : ℝ) 1, (1 - τ) ^ k *
            iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) (fun _ : Fin r₀ ↦ x - y) :=
        funext fun y ↦ intervalIntegral.integral_of_le zero_le_one
      rw [h_eq_ioc]
      exact (integrable_prod_restrict_of_compact (isCompact_closedBall xK rB) isCompact_Icc
        ball_subset_closedBall Set.Ioc_subset_Icc_self hcont_yτ).integral_prod_left
    have hint_y2 : IntegrableOn
        (fun y : E ↦ (r₀ : ℝ)⁻¹ * iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y)) B :=
      (integrableOn_ball_of_continuous xK rB (continuous_iteratedFDeriv_apply hu
        continuous_id (continuous_pi fun _ ↦ continuous_const.sub continuous_id))).const_mul _
    rw [integral_sub hint_y1 hint_y2, integral_const_mul]
    congr 2; ext y; congr 1; ext τ; congr 1
    have h_id_eq : ∀ (m : ℕ) (_ : m = r₀),
        iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) (fun _ : Fin r₀ ↦ x - y) =
          iteratedFDeriv ℝ m u (y + τ • (x - y)) (fun _ : Fin m ↦ x - y) := by
      rintro m rfl; rfl
    exact h_id_eq (k + 1) hk_succ
  rw [hsplit_P, h_int_y, ← hk_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv]
  calc u x - (ballAvgTaylorPoly k xK rB u x +
        ((k + 1 : ℕ) : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * (volume.real B)⁻¹ *
          ∫ y in B, iteratedFDeriv ℝ (k + 1) u y (fun _ : Fin (k + 1) ↦ x - y))
      = (u x - ballAvgTaylorPoly k xK rB u x) -
          (k.factorial : ℝ)⁻¹ * (volume.real B)⁻¹ *
            (((k + 1 : ℕ) : ℝ)⁻¹ *
              ∫ y in B, iteratedFDeriv ℝ (k + 1) u y (fun _ : Fin (k + 1) ↦ x - y)) := by ring
    _ = (k.factorial : ℝ)⁻¹ * (volume.real B)⁻¹ *
          ((∫ y in B, ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k *
            iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y)) (fun _ : Fin (k + 1) ↦ x - y)) -
            ((k + 1 : ℕ) : ℝ)⁻¹ *
              ∫ y in B, iteratedFDeriv ℝ (k + 1) u y (fun _ : Fin (k + 1) ↦ x - y)) := by
        rw [hsub_k]; ring

private lemma integral_fracDiffQuot_eq_sobolevSeminormSq
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω) (K : M.Cell)
    (r₀ : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ x in M.cell K, ∫ y in M.cell K,
        ‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖ ^ 2 / ‖x - y‖ ^ (3 + 2 * σ) =
      sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
  have hfl_r₀ : Nat.floor ((r₀ : ℝ) + σ) = r₀ :=
    Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith, by linarith⟩
  rw [sobolevSeminormSq_def]
  have hσ_eq : (r₀ : ℝ) + σ - (⌊(r₀ : ℝ) + σ⌋₊ : ℝ) = σ := by rw [hfl_r₀]; ring
  dsimp only
  rw [hσ_eq, ite_eq_right_iff.mpr fun h ↦ False.elim (hσ0.ne' h)]
  have h_f_eq : ∀ (m : ℕ) (_ : m = r₀) (x y : EuclideanSpace ℝ (Fin 3)),
      ‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖ ^ 2 / ‖x - y‖ ^ (3 + 2 * σ) =
        ‖iteratedFDeriv ℝ m u x - iteratedFDeriv ℝ m u y‖ ^ 2 / ‖x - y‖ ^ (3 + 2 * σ) := by
    rintro m rfl _ _; rfl
  congr 1; ext x; congr 1; ext y; exact h_f_eq _ hfl_r₀ x y

private lemma fracTaylorRemKernel_integral_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω) (K : M.Cell)
    {xK : EuclideanSpace ℝ (Fin 3)} {rB : ℝ} (hball : Metric.ball xK rB ⊆ M.cell K)
    (r₀ : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ (r₀ + 1) u)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x in M.cell K, ∫ y in Metric.ball xK rB, (fracTaylorRemKernel r₀ u x y τ) ^ 2 ≤
      max (2 * (2 : ℝ) ^ (3 + 2 * σ) * 8 + 2) 8 *
        M.cellDiam K ^ (2 * (r₀ : ℝ) + 3 + 2 * σ) *
        sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
  let E := EuclideanSpace ℝ (Fin 3)
  let B := Metric.ball xK rB
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let H_pow : ℝ := hK ^ (2 * (r₀ : ℝ) + 3 + 2 * σ)
  have hH_pow_pos : 0 < H_pow := Real.rpow_pos_of_pos hhK _
  let F : E → E → ℝ := fun a b ↦
    ‖iteratedFDeriv ℝ r₀ u a - iteratedFDeriv ℝ r₀ u b‖ ^ 2 / ‖a - b‖ ^ (3 + 2 * σ)
  have hF_nn : ∀ a b, 0 ≤ F a b := fun _ _ ↦
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hint_F := M.integrable_seminorm_prod K r₀ hσ0 hσ1 hu
  have hF_swap_int : Integrable (fun q : E × E ↦ F q.2 q.1)
      ((volume.restrict (M.cell K)).prod (volume.restrict (M.cell K))) := hint_F.swap
  have hsem_eq := integral_fracDiffQuot_eq_sobolevSeminormSq M K r₀ hσ0 hσ1 u
  have hswap_F : ∫ x in M.cell K, ∫ z in M.cell K, F z x =
      sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u :=
    (MeasureTheory.integral_integral_swap (f := fun x z ↦ F z x) hF_swap_int).trans hsem_eq
  have hsem_nn : 0 ≤ sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
    rw [← hswap_F]
    exact setIntegral_nonneg (M.measurableSet_cell K) fun x _ ↦
      setIntegral_nonneg (M.measurableSet_cell K) fun z _ ↦ hF_nn z x
  have hR_cont := continuous_fracTaylorRemKernel r₀ (hu.of_le (by exact_mod_cast Nat.le_succ r₀))
  have hint_R_prod : Integrable (fun q : E × E ↦ (fracTaylorRemKernel r₀ u q.1 q.2 τ) ^ 2)
      ((volume.restrict (M.cell K)).prod (volume.restrict B)) :=
    integrable_prod_restrict_of_compact (M.isCompact_closure_cell K) (isCompact_closedBall xK rB)
      subset_closure ball_subset_closedBall
      ((hR_cont.comp (continuous_fst.prodMk
        (continuous_snd.prodMk (continuous_const (y := τ))))).pow 2)
  by_cases hτ_half : τ < 1 / 2
  · have hpt_xy : ∀ x ∈ M.cell K, ∀ y ∈ B,
        (fracTaylorRemKernel r₀ u x y τ) ^ 2 ≤
          (2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) * F (y + τ • (x - y)) x +
            (2 * H_pow) * F x y := by
      intro x hx y hy
      by_cases hxy : x = y
      · simp [fracTaylorRemKernel, hxy, F]
      · have hpos_xy : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
        have hle_xy : ‖x - y‖ ≤ hK := by
          simpa [dist_eq_norm] using
            M.dist_le_cellDiam_of_mem_closure (subset_closure hx) (subset_closure (hball hy))
        let z := y + τ • (x - y)
        have hxz_eq : x - z = (1 - τ) • (x - y) := by dsimp [z]; module
        have h1τ_pos : 0 < 1 - τ := by linarith [hτ.2]
        have hpos_zx : 0 < ‖z - x‖ := by
          rw [norm_sub_rev, hxz_eq, norm_smul, Real.norm_of_nonneg h1τ_pos.le]
          exact mul_pos h1τ_pos hpos_xy
        have hD_tri : ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ ^ 2 ≤
            2 * ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u x‖ ^ 2 +
              2 * ‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖ ^ 2 := by
          have h1 := norm_sub_le_norm_sub_add_norm_sub (iteratedFDeriv ℝ r₀ u z)
            (iteratedFDeriv ℝ r₀ u x) (iteratedFDeriv ℝ r₀ u y)
          have h1_sq := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u x‖ -
            ‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖)]
        have hrpow1 : ‖x - y‖ ^ (2 * r₀) * ‖z - x‖ ^ (3 + 2 * σ) ≤
            (2 : ℝ) ^ (3 + 2 * σ) * H_pow := by
          calc ‖x - y‖ ^ (2 * r₀) * ‖z - x‖ ^ (3 + 2 * σ)
              ≤ ‖x - y‖ ^ (2 * r₀) * ‖x - y‖ ^ (3 + 2 * σ) := by
                gcongr
                calc ‖z - x‖ ≤ 1 * ‖x - y‖ := by
                      rw [norm_sub_rev, hxz_eq, norm_smul, Real.norm_of_nonneg h1τ_pos.le]
                      nlinarith [hτ.1]
                  _ = ‖x - y‖ := one_mul _
            _ = ‖x - y‖ ^ (2 * (r₀ : ℝ) + 3 + 2 * σ) := by
                rw [← Real.rpow_natCast ‖x - y‖ (2 * r₀), ← Real.rpow_add hpos_xy]
                push_cast; ring_nf
            _ ≤ H_pow := Real.rpow_le_rpow hpos_xy.le hle_xy (by positivity)
            _ ≤ (2 : ℝ) ^ (3 + 2 * σ) * H_pow :=
                le_mul_of_one_le_left hH_pow_pos.le (Real.one_le_rpow (by norm_num) (by linarith))
        have hrpow2 : ‖x - y‖ ^ (2 * r₀) * ‖x - y‖ ^ (3 + 2 * σ) ≤ 1 * H_pow := by
          rw [one_mul, ← Real.rpow_natCast ‖x - y‖ (2 * r₀), ← Real.rpow_add hpos_xy]
          have hexp : ((2 * r₀ : ℕ) : ℝ) + (3 + 2 * σ) = 2 * (r₀ : ℝ) + 3 + 2 * σ := by
            push_cast; ring
          rw [hexp]; exact Real.rpow_le_rpow hpos_xy.le hle_xy (by positivity)
        have ht1 := mul_pow_le_div_mul zero_le_two
          (sq_nonneg ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u x‖)
          hpos_zx (2 * r₀) hrpow1
        have ht2 := mul_pow_le_div_mul zero_le_two
          (sq_nonneg ‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖)
          hpos_xy (2 * r₀) hrpow2
        rw [mul_one] at ht2
        exact (fracTaylorRemKernel_sq_le r₀ u x y τ).trans
          ((mul_le_mul_of_nonneg_right hD_tri (pow_nonneg (norm_nonneg _) _)).trans
            (by rw [add_mul]; exact add_le_add ht1 ht2))
    have hint_x_ae : ∀ᵐ x ∂(volume.restrict (M.cell K)),
        ∫ y in B, (fracTaylorRemKernel r₀ u x y τ) ^ 2 ≤
          (2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) * ((2 : ℝ) ^ 3 * ∫ z in M.cell K, F z x) +
            (2 * H_pow) * ∫ y in M.cell K, F x y := by
      filter_upwards [ae_restrict_mem (M.measurableSet_cell K), hint_F.prod_right_ae,
        hF_swap_int.prod_right_ae] with x hx hint_xy hint_yx
      have h1m_pos : 0 < 1 - τ := by linarith [hτ.2]
      have himg_B : (fun y : E ↦ (1 - τ) • y + τ • x) '' B ⊆ M.cell K := by
        rintro _ ⟨y, hy, rfl⟩
        have hvec : (1 - τ) • y + τ • x = y + τ • (x - y) := by module
        dsimp only; rw [hvec]
        exact (M.convex_cell K).add_smul_sub_mem (hball hy) hx ⟨hτ.1.le, by linarith [hτ.2]⟩
      have hint_shift_y : IntegrableOn (fun y : E ↦ F (y + τ • (x - y)) x) B := by
        have heq : (fun y : E ↦ F (y + τ • (x - y)) x) =
            fun y : E ↦ F ((1 - τ) • y + τ • x) x := by ext y; congr 1; module
        rw [heq]
        exact integrableOn_comp_affine M measurableSet_ball h1m_pos (τ • x) himg_B hint_yx
      have hint_xy_B : IntegrableOn (fun y : E ↦ F x y) B :=
        IntegrableOn.mono_set hint_xy hball
      have hint_y_le : ∫ y in B, (fracTaylorRemKernel r₀ u x y τ) ^ 2 ≤
          ((2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) * ∫ y in B, F (y + τ • (x - y)) x) +
            ((2 * H_pow) * ∫ y in B, F x y) := by
        rw [← integral_const_mul (2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow),
          ← integral_const_mul (2 * H_pow),
          ← integral_add (hint_shift_y.const_mul _) (hint_xy_B.const_mul _)]
        refine setIntegral_mono_on
          (integrableOn_ball_of_continuous xK rB
            ((hR_cont.comp (continuous_const.prodMk
              (continuous_id.prodMk continuous_const))).pow 2))
          ((hint_shift_y.const_mul _).add (hint_xy_B.const_mul _))
          measurableSet_ball (hpt_xy x hx)
      have h1_le := M.setIntegral_ball_comp_affine_le hball hx hτ.1 hτ_half
        (fun z ↦ hF_nn z x) hint_yx
      have h2_le : ∫ y in B, F x y ≤ ∫ y in M.cell K, F x y :=
        setIntegral_mono_set hint_xy (Filter.Eventually.of_forall (hF_nn x))
          hball.eventuallySubset
      calc ∫ y in B, (fracTaylorRemKernel r₀ u x y τ) ^ 2
          ≤ ((2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) * ∫ y in B, F (y + τ • (x - y)) x) +
              ((2 * H_pow) * ∫ y in B, F x y) := hint_y_le
        _ ≤ ((2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) * ((2 : ℝ) ^ 3 * ∫ z in M.cell K, F z x)) +
              ((2 * H_pow) * ∫ y in M.cell K, F x y) :=
            add_le_add (mul_le_mul_of_nonneg_left h1_le (by positivity))
              (mul_le_mul_of_nonneg_left h2_le (by positivity))
    calc ∫ x in M.cell K, ∫ y in B, (fracTaylorRemKernel r₀ u x y τ) ^ 2
        ≤ ∫ x in M.cell K,
            (((2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) * ((2 : ℝ) ^ 3 * ∫ z in M.cell K, F z x)) +
              ((2 * H_pow) * ∫ y in M.cell K, F x y)) :=
          integral_mono_ae hint_R_prod.integral_prod_left
            ((hF_swap_int.integral_prod_left.const_mul _).const_mul _ |>.add
              (hint_F.integral_prod_left.const_mul _)) hint_x_ae
      _ = ((2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) *
              ((2 : ℝ) ^ 3 * ∫ x in M.cell K, ∫ z in M.cell K, F z x)) +
            ((2 * H_pow) * ∫ x in M.cell K, ∫ y in M.cell K, F x y) := by
          rw [integral_add ((hF_swap_int.integral_prod_left.const_mul _).const_mul _)
            (hint_F.integral_prod_left.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul]
      _ = (2 * (2 : ℝ) ^ (3 + 2 * σ) * 8 + 2) * H_pow *
            sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
          rw [hswap_F, hsem_eq]; norm_num; ring
      _ ≤ max (2 * (2 : ℝ) ^ (3 + 2 * σ) * 8 + 2) 8 * H_pow *
            sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hH_pow_pos.le) hsem_nn
  · have hτ_ge : 1 / 2 ≤ τ := not_lt.mp hτ_half
    have hpt_yx : ∀ y ∈ B, ∀ x ∈ M.cell K,
        (fracTaylorRemKernel r₀ u x y τ) ^ 2 ≤
          (τ ^ (3 + 2 * σ) * H_pow) * F (y + τ • (x - y)) y := by
      intro y hy x hx
      by_cases hxy : x = y
      · simp [fracTaylorRemKernel, hxy, F]
      · have hpos_xy : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
        have hle_xy : ‖x - y‖ ≤ hK := by
          simpa [dist_eq_norm] using
            M.dist_le_cellDiam_of_mem_closure (subset_closure hx) (subset_closure (hball hy))
        let z := y + τ • (x - y)
        have hzy_eq : z - y = τ • (x - y) := by dsimp [z]; module
        have hpos_zy : 0 < ‖z - y‖ := by
          rw [hzy_eq, norm_smul, Real.norm_of_nonneg hτ.1.le]; exact mul_pos hτ.1 hpos_xy
        have hrpow_zy : ‖x - y‖ ^ (2 * r₀) * ‖z - y‖ ^ (3 + 2 * σ) ≤
            τ ^ (3 + 2 * σ) * H_pow := by
          have hzy_norm : ‖z - y‖ ^ (3 + 2 * σ) = τ ^ (3 + 2 * σ) * ‖x - y‖ ^ (3 + 2 * σ) := by
            rw [hzy_eq, norm_smul, Real.norm_of_nonneg hτ.1.le, Real.mul_rpow hτ.1.le hpos_xy.le]
          rw [hzy_norm]
          calc ‖x - y‖ ^ (2 * r₀) * (τ ^ (3 + 2 * σ) * ‖x - y‖ ^ (3 + 2 * σ))
              = τ ^ (3 + 2 * σ) * (‖x - y‖ ^ (2 * r₀) * ‖x - y‖ ^ (3 + 2 * σ)) := by ring
            _ = τ ^ (3 + 2 * σ) * ‖x - y‖ ^ (2 * (r₀ : ℝ) + 3 + 2 * σ) := by
                rw [← Real.rpow_natCast ‖x - y‖ (2 * r₀), ← Real.rpow_add hpos_xy]
                congr 2; push_cast; ring
            _ ≤ τ ^ (3 + 2 * σ) * H_pow := by
                gcongr; exact Real.rpow_le_rpow hpos_xy.le hle_xy (by positivity)
        have ht := mul_pow_le_div_mul zero_le_one
          (sq_nonneg ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖)
          hpos_zy (2 * r₀) hrpow_zy
        simp only [one_mul] at ht
        exact (fracTaylorRemKernel_sq_le r₀ u x y τ).trans ht
    have hint_y_ae : ∀ᵐ y ∂(volume.restrict B),
        ∫ x in M.cell K, (fracTaylorRemKernel r₀ u x y τ) ^ 2 ≤
          (τ ^ (3 + 2 * σ) * H_pow) * (τ⁻¹ ^ 3 * ∫ z in M.cell K, F z y) := by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae_restrict_of_subset hball hF_swap_int.prod_right_ae] with y hy hint_zy
      have himg_K : (fun x : E ↦ τ • x + (1 - τ) • y) '' M.cell K ⊆ M.cell K := by
        rintro _ ⟨x, hx, rfl⟩
        have hvec : τ • x + (1 - τ) • y = y + τ • (x - y) := by module
        dsimp only; rw [hvec]
        exact (M.convex_cell K).add_smul_sub_mem (hball hy) hx ⟨hτ.1.le, hτ.2.le⟩
      have hint_shift_x : IntegrableOn (fun x : E ↦ F (y + τ • (x - y)) y) (M.cell K) := by
        have heq : (fun x : E ↦ F (y + τ • (x - y)) y) =
            fun x : E ↦ F (τ • x + (1 - τ) • y) y := by ext x; congr 1; module
        rw [heq]
        exact integrableOn_comp_affine M (M.measurableSet_cell K) hτ.1 ((1 - τ) • y) himg_K hint_zy
      have hint_x_le : ∫ x in M.cell K, (fracTaylorRemKernel r₀ u x y τ) ^ 2 ≤
          (τ ^ (3 + 2 * σ) * H_pow) * ∫ x in M.cell K, F (y + τ • (x - y)) y := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on
          (M.integrableOn_cell_of_continuous K
            ((hR_cont.comp (continuous_id.prodMk
              (continuous_const.prodMk continuous_const))).pow 2))
          (hint_shift_x.const_mul _) (M.measurableSet_cell K) (hpt_yx y hy)
      have hch := M.setIntegral_cell_comp_affine_le hball hy hτ.1 hτ.2 (hF_nn · y) hint_zy
      exact hint_x_le.trans (mul_le_mul_of_nonneg_left hch (by positivity))
    have hτ_coeff : (τ ^ (3 + 2 * σ) * H_pow) * τ⁻¹ ^ 3 ≤ 8 * H_pow := by
      have h1 : τ ^ (3 + 2 * σ) ≤ 1 := Real.rpow_le_one hτ.1.le hτ.2.le (by linarith)
      have h2 : τ⁻¹ ^ 3 ≤ 8 := by
        have hinv : τ⁻¹ ≤ 2 := (inv_le_comm₀ hτ.1 zero_lt_two).mpr (by linarith)
        calc τ⁻¹ ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (inv_nonneg.mpr hτ.1.le) hinv 3
          _ = 8 := by norm_num
      calc (τ ^ (3 + 2 * σ) * H_pow) * τ⁻¹ ^ 3
          = (τ ^ (3 + 2 * σ) * τ⁻¹ ^ 3) * H_pow := by ring
        _ ≤ (1 * 8) * H_pow := by gcongr
        _ = 8 * H_pow := by ring
    rw [MeasureTheory.integral_integral_swap
      (f := fun x y ↦ (fracTaylorRemKernel r₀ u x y τ) ^ 2) hint_R_prod]
    have hF_swap_int_on : IntegrableOn (fun y : E ↦ ∫ z in M.cell K, F z y) (M.cell K) :=
      hF_swap_int.integral_prod_left
    calc ∫ y in B, ∫ x in M.cell K, (fracTaylorRemKernel r₀ u x y τ) ^ 2
        ≤ ∫ y in B, ((τ ^ (3 + 2 * σ) * H_pow) * (τ⁻¹ ^ 3 * ∫ z in M.cell K, F z y)) :=
          integral_mono_ae hint_R_prod.integral_prod_right
            (((hF_swap_int_on.mono_set hball).const_mul _).const_mul _) hint_y_ae
      _ = ((τ ^ (3 + 2 * σ) * H_pow) * τ⁻¹ ^ 3) * ∫ y in B, ∫ z in M.cell K, F z y := by
          simp_rw [← mul_assoc]; exact integral_const_mul _ _
      _ ≤ (8 * H_pow) * ∫ y in M.cell K, ∫ z in M.cell K, F z y := by
          refine mul_le_mul hτ_coeff
            (setIntegral_mono_set hF_swap_int_on
              (Filter.Eventually.of_forall fun y ↦
                setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ hF_nn _ y)
              hball.eventuallySubset)
            (setIntegral_nonneg measurableSet_ball fun _ _ ↦
              setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ hF_nn _ _)
            (by positivity)
      _ = 8 * H_pow * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by rw [hswap_F]
      _ ≤ max (2 * (2 : ℝ) ^ (3 + 2 * σ) * 8 + 2) 8 * H_pow *
            sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hH_pow_pos.le) hsem_nn

private lemma clm_real_opNorm_sq_le_sum_basis
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    ‖L‖ ^ 2 ≤ ∑ i : Fin 3, (L (b i)) ^ 2 := by
  have hL_norm : ‖L‖ ≤ Real.sqrt (∑ i : Fin 3, (L (b i)) ^ 2) := by
    rw [ContinuousLinearMap.opNorm_le_iff (Real.sqrt_nonneg _)]
    intro v
    have hLv : L v = ∑ i : Fin 3, ⟪b i, v⟫ * L (b i) := by
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, b.repr_apply_apply]
    rw [hLv, Real.norm_eq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun i ↦ ⟪b i, v⟫) (fun i ↦ L (b i))
    have hv_sq : ∑ i : Fin 3, ⟪b i, v⟫ ^ 2 = ‖v‖ ^ 2 := by
      simp_rw [← b.repr_apply_apply]
      have h1 := b.repr.norm_map v
      rw [EuclideanSpace.norm_eq] at h1
      have h2 := congrArg (fun t ↦ t ^ 2) h1
      dsimp only at h2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    rw [hv_sq] at hcs
    have habs_sq : |∑ i : Fin 3, ⟪b i, v⟫ * L (b i)| ^ 2 ≤
        (Real.sqrt (∑ i : Fin 3, (L (b i)) ^ 2) * ‖v‖) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_comm]
      exact hcs
    nlinarith [abs_nonneg (∑ i : Fin 3, ⟪b i, v⟫ * L (b i)),
      mul_nonneg (Real.sqrt_nonneg (∑ i : Fin 3, (L (b i)) ^ 2)) (norm_nonneg v)]
  calc ‖L‖ ^ 2 ≤ (Real.sqrt (∑ i : Fin 3, (L (b i)) ^ 2)) ^ 2 := by gcongr
    _ = ∑ i : Fin 3, (L (b i)) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Mesh-uniform $L^2(K)$ positive-order fractional Taylor approximation**: for every
inscribed-ball ratio `ρ > 0`, integer order `r₀ ≥ 1`, and fractional offset `σ ∈ (0, 1)`, there
exists `C_rem > 0` depending only on `(ρ, r₀, σ)` such that for every domain
`Ω ⊆ ℝ^3`, conforming polyhedral mesh `M : PolyhedralMesh 3 Ω`, cell `K : M.Cell` containing
`Metric.ball xK (ρ * M.cellDiam K)`, and function `u ∈ C^{r₀ + 1}(ℝ^3)`,
$$\int_K |u(x) - P_{r_0}(u)(x)|^2\,dx
  \le C_{\mathrm{rem}}\, h_K^{2(r_0 + \sigma)}\, |u|_{H^{r_0 + \sigma}(K)}^2.$$ -/
theorem exists_ballAvgTaylorPoly_pos_frac_l2_bound
    {ρ : ℝ} (hρ : 0 < ρ) (r₀ : ℕ) (hr₀ : 1 ≤ r₀) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ C_rem > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
      (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ (r₀ + 1) u →
        ∫ x in M.cell K, (u x - ballAvgTaylorPoly r₀ xK (ρ * M.cellDiam K) u x) ^ 2 ≤
          C_rem * M.cellDiam K ^ (2 * ((r₀ : ℝ) + σ)) *
            sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
  let E := EuclideanSpace ℝ (Fin 3)
  let ω₃ := volume.real (Metric.ball (0 : E) 1)
  have hω₃_pos : 0 < ω₃ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  let k := r₀ - 1
  let C_unif : ℝ := max (2 * (2 : ℝ) ^ (3 + 2 * σ) * 8 + 2) 8
  let C_rem : ℝ := ((k.factorial : ℝ)⁻¹) ^ 2 * ω₃⁻¹ * ρ⁻¹ ^ 3 * C_unif
  refine ⟨C_rem, by positivity, fun {Ω} M K xK hball u hu ↦ ?_⟩
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let rB := ρ * hK
  have hrB : 0 < rB := mul_pos hρ hhK
  let B := Metric.ball xK rB
  have hu_r₀ : ContDiff ℝ r₀ u := hu.of_le (by exact_mod_cast Nat.le_succ r₀)
  let H_pow : ℝ := hK ^ (2 * (r₀ : ℝ) + 3 + 2 * σ)
  have hmain := M.ballAvgTaylorPoly_rem_l2_le_of_kernel_bound r₀ k K xK hrB hu
    (fracTaylorRemKernel r₀ u) (continuous_fracTaylorRemKernel r₀ hu_r₀)
    (sub_ballAvgTaylorPoly_eq_fracKernel_integral r₀ hr₀ xK hrB hu_r₀)
    (integrableOn_const (hs := by simp))
    (fun _ hτ ↦ fracTaylorRemKernel_integral_le M K hball r₀ hσ0 hσ1 hu hτ)
  rw [setIntegral_const, smul_eq_mul] at hmain
  simp only [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - 0)]
    at hmain
  have hB_eq : volume.real B = ω₃ * ρ ^ 3 * hK ^ 3 := by
    dsimp only [B, ω₃, rB]
    rw [Measure.real, Measure.addHaar_ball volume xK hrB.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hrB.le 3), Measure.real, mul_comm]
    ring
  have hcoeff_fin : ((k.factorial : ℝ)⁻¹) ^ 2 * (volume.real B)⁻¹ *
      ((1 - 0 : ℝ) * (C_unif * H_pow * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u)) =
      C_rem * hK ^ (2 * ((r₀ : ℝ) + σ)) * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
    have hpow_div : hK⁻¹ ^ 3 * H_pow = hK ^ (2 * ((r₀ : ℝ) + σ)) := by
      dsimp [H_pow]
      rw [inv_pow, ← Real.rpow_natCast hK 3, ← div_eq_inv_mul, ← Real.rpow_sub hhK]
      congr 1; ring
    rw [hB_eq]
    calc ((k.factorial : ℝ)⁻¹) ^ 2 * (ω₃ * ρ ^ 3 * hK ^ 3)⁻¹ *
          ((1 - 0 : ℝ) * (C_unif * H_pow * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u))
        = (((k.factorial : ℝ)⁻¹) ^ 2 * ω₃⁻¹ * ρ⁻¹ ^ 3 * C_unif) *
            (hK⁻¹ ^ 3 * H_pow) * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by ring
      _ = C_rem * hK ^ (2 * ((r₀ : ℝ) + σ)) * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
          rw [hpow_div]
  exact hmain.trans_eq hcoeff_fin

section GradientBound

universe u v

private lemma fderiv_ballAvgTaylorPoly_pos_frac_l2_of_pred
    {ρ : ℝ} (r₀ : ℕ) (hr₀ : 1 ≤ r₀) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {C' : ℝ} (hC' : 0 < C')
    (hbound' : ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh.{u, v} 3 Ω)
      (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ w : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ (((r₀ - 1 : ℕ) : WithTop ℕ∞) + 1) w →
        ∫ x in M.cell K, (w x - ballAvgTaylorPoly (r₀ - 1) xK (ρ * M.cellDiam K) w x) ^ 2 ≤
          C' * M.cellDiam K ^ (2 * (((r₀ - 1 : ℕ) : ℝ) + σ)) *
            sobolevSeminormSq (((r₀ - 1 : ℕ) : ℝ) + σ) (M.cell K) w) :
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh.{u, v} 3 Ω)
      (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ (r₀ + 1) u →
        M.cellDiam K ^ 2 *
          ∫ x in M.cell K,
            ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly r₀ xK (ρ * M.cellDiam K) u z) x‖ ^ 2 ≤
          (3 * C') * M.cellDiam K ^ (2 * ((r₀ : ℝ) + σ)) *
            sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
  intro Ω M K xK hball u hu
  let E := EuclideanSpace ℝ (Fin 3)
  let k' := r₀ - 1
  have hk'_succ : k' + 1 = r₀ := Nat.sub_add_cancel hr₀
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let b : OrthonormalBasis (Fin 3) ℝ E := EuclideanSpace.basisFun (Fin 3) ℝ
  have hu_r₀ : ContDiff ℝ r₀ u := hu.of_le (by exact_mod_cast Nat.le_succ r₀)
  have hu_k'1 : ContDiff ℝ (k' + 1) u := by
    have hcast : (k' : WithTop ℕ∞) + 1 = (r₀ : WithTop ℕ∞) := by exact_mod_cast hk'_succ
    rw [hcast]; exact hu_r₀
  have hP_diff := _root_.FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
    (ballAvgTaylorPoly_mem_polyFunSubmodule r₀ xK (ρ * hK) hu_r₀)
  have h_op_le : ∀ x : E,
      ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly r₀ xK (ρ * hK) u z) x‖ ^ 2 ≤
        ∑ i : Fin 3,
          (fderiv ℝ u x (b i) -
            ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 := by
    intro x
    let L := fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly r₀ xK (ρ * hK) u z) x
    have hL_apply : ∀ v : E, L v =
        fderiv ℝ u x v - ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z v) x := by
      intro v
      change fderiv ℝ (u - ballAvgTaylorPoly r₀ xK (ρ * hK) u) x v = _
      rw [fderiv_sub (hu.differentiable (by norm_num) x) (hP_diff.1 x), sub_apply]
      have hball_eq : ballAvgTaylorPoly r₀ xK (ρ * hK) u =
          ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u := by rw [hk'_succ]
      rw [hball_eq, fderiv_ballAvgTaylorPoly_succ k' xK (ρ * hK) hu_k'1 x v]
    calc ‖L‖ ^ 2 ≤ ∑ i : Fin 3, (L (b i)) ^ 2 := clm_real_opNorm_sq_le_sum_basis b L
      _ = ∑ i : Fin 3,
            (fderiv ℝ u x (b i) -
              ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 := by
          simp_rw [hL_apply]
  have hk'_le : (k' : WithTop ℕ∞) + 1 + 1 ≤ (r₀ : WithTop ℕ∞) + 1 := by
    exact_mod_cast show k' + 1 + 1 ≤ r₀ + 1 by omega
  have hvi_cd : ∀ i : Fin 3, ContDiff ℝ (k' + 1) (fun z : E ↦ fderiv ℝ u z (b i)) := fun i ↦
    (hu.fderiv_right hk'_le).clm_apply contDiff_const
  have hsum_int : ∀ i : Fin 3,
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
      (fun x : E ↦ ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly r₀ xK (ρ * hK) u z) x‖ ^ 2)
      (M.cell K) := by
    have hfd_eq : ∀ x : E,
        fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly r₀ xK (ρ * hK) u z) x =
          fderiv ℝ u x - fderiv ℝ (ballAvgTaylorPoly r₀ xK (ρ * hK) u) x := fun x ↦
      fderiv_sub (hu.differentiable (by norm_num) x) (hP_diff.1 x)
    simp_rw [hfd_eq]
    have h1_le : (1 : WithTop ℕ∞) + 1 ≤ (r₀ : WithTop ℕ∞) + 1 := by
      exact_mod_cast show 1 + 1 ≤ r₀ + 1 by omega
    exact M.integrableOn_cell_of_continuous K
      (((hu.fderiv_right h1_le).continuous.sub hP_diff.2).norm.pow 2)
  have hterm_le : ∀ i : Fin 3,
      ∫ x in M.cell K,
        (fderiv ℝ u x (b i) -
          ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 ≤
        C' * hK ^ (2 * ((k' : ℝ) + σ)) * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
    intro i
    have h1 := hbound' M K xK hball (fun z : E ↦ fderiv ℝ u z (b i)) (hvi_cd i)
    have hu_k'2 : ContDiff ℝ (k' + 2) u := by
      have hc : (k' : WithTop ℕ∞) + 2 = (r₀ : WithTop ℕ∞) + 1 := by
        exact_mod_cast show k' + 2 = r₀ + 1 by omega
      rw [hc]; exact hu
    have h2 := M.sobolevSeminormSq_fderiv_apply_le K k' hσ0 hσ1 hu_k'2 (b.orthonormal.1 i)
    have hk'_cast : ((k' + 1 : ℕ) : ℝ) + σ = (r₀ : ℝ) + σ :=
      congrArg (fun n : ℕ ↦ (n : ℝ) + σ) hk'_succ
    rw [hk'_cast] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC'.le (Real.rpow_nonneg hhK.le _)))
  have hpow_eq : hK ^ 2 * hK ^ (2 * ((k' : ℝ) + σ)) = hK ^ (2 * ((r₀ : ℝ) + σ)) := by
    have hk'_r : (k' : ℝ) + 1 = (r₀ : ℝ) := by exact_mod_cast hk'_succ
    rw [← Real.rpow_natCast hK 2, ← Real.rpow_add hhK]
    congr 1; push_cast; linarith
  calc hK ^ 2 *
        ∫ x in M.cell K,
          ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly r₀ xK (ρ * hK) u z) x‖ ^ 2
      ≤ hK ^ 2 *
          ∫ x in M.cell K,
            ∑ i : Fin 3,
              (fderiv ℝ u x (b i) -
                ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hlhs_int
            (MeasureTheory.integrable_finsetSum _ fun i _ ↦ hsum_int i)
            (M.measurableSet_cell K) fun x _ ↦ h_op_le x) (sq_nonneg hK)
    _ = hK ^ 2 *
          ∑ i : Fin 3,
            ∫ x in M.cell K,
              (fderiv ℝ u x (b i) -
                ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 := by
        rw [integral_finset_sum_real _ _ fun i _ ↦ hsum_int i]
    _ ≤ hK ^ 2 *
          ∑ _i : Fin 3,
            (C' * hK ^ (2 * ((k' : ℝ) + σ)) * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u) := by
        gcongr with i _; exact hterm_le i
    _ = (3 * C') * (hK ^ 2 * hK ^ (2 * ((k' : ℝ) + σ))) *
          sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
        simp [Finset.sum_const, Fintype.card_fin]; ring
    _ = (3 * C') * hK ^ (2 * ((r₀ : ℝ) + σ)) *
          sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by rw [hpow_eq]

end GradientBound

/-- **Mesh-uniform $H^1(K)$ positive-order fractional Taylor approximation**: for every
inscribed-ball ratio `ρ > 0`, integer order `r₀ ≥ 1`, and fractional offset `σ ∈ (0, 1)`, there
exists `C_dir > 0` depending only on `(ρ, r₀, σ)` such that for every domain
`Ω ⊆ ℝ^3`, conforming polyhedral mesh `M : PolyhedralMesh 3 Ω`, cell `K : M.Cell` containing
`Metric.ball xK (ρ * M.cellDiam K)`, and function `u ∈ C^{r₀ + 1}(ℝ^3)`,
$$h_K^2 \int_K \|D(u - P_{r_0}(u))(x)\|^2\,dx
  \le C_{\mathrm{dir}}\, h_K^{2(r_0 + \sigma)}\, |u|_{H^{r_0 + \sigma}(K)}^2.$$ -/
theorem exists_fderiv_ballAvgTaylorPoly_pos_frac_l2_bound
    {ρ : ℝ} (hρ : 0 < ρ) (r₀ : ℕ) (hr₀ : 1 ≤ r₀) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ C_dir > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
      (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ (r₀ + 1) u →
        M.cellDiam K ^ 2 *
          ∫ x in M.cell K,
            ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly r₀ xK (ρ * M.cellDiam K) u z) x‖ ^ 2 ≤
          C_dir * M.cellDiam K ^ (2 * ((r₀ : ℝ) + σ)) *
            sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
  rcases Nat.eq_zero_or_pos (r₀ - 1) with hk0 | hk_pos
  · have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ENNReal.toReal_pos
        (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) one_pos).ne'
        measure_ball_lt_top.ne
    let C' := (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ * ρ⁻¹ ^ 3
    have hC' : 0 < C' := by positivity
    refine ⟨3 * C', by positivity,
      fderiv_ballAvgTaylorPoly_pos_frac_l2_of_pred r₀ hr₀ hσ0 hσ1 hC'
        fun {Ω} M K xK hball v hv ↦ ?_⟩
    rw [hk0, Nat.cast_zero, zero_add, sobolevSeminormSq_eq_sobolevSlobodeckijSq_of_lt_one hσ0 hσ1]
    exact M.ballAvgTaylorPoly_zero_l2_le hρ K xK hball hσ0 hσ1 (by rw [hk0] at hv; simpa using hv)
  · obtain ⟨C', hC', hbound'⟩ :=
      exists_ballAvgTaylorPoly_pos_frac_l2_bound hρ (r₀ - 1) hk_pos hσ0 hσ1
    exact ⟨3 * C', by positivity,
      fderiv_ballAvgTaylorPoly_pos_frac_l2_of_pred r₀ hr₀ hσ0 hσ1 hC' hbound'⟩

end PaperLib.NumericalAnalysis.FiniteElement

end
