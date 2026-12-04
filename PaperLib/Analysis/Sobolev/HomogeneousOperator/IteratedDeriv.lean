/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.HomogeneousOperator.Basic
public import TauCeti.Analysis.Fourier.RieszTransform.Basic

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Iterated Coordinate Derivatives, `L²` Energy Identity, and Riesz `Lᵖ` Domination

Defines `iteratedCoordDeriv`, proves the exact `L²` energy identity
`∑_{|α| = k} ‖∂^α u‖_{L²}² = ‖Λ^k u‖_{L²}²`, represents `∂^α u` as an iterated Riesz transform
of `Λ^k u`, and deduces the Mihlin–Hörmander `L^p` domination `‖∂^α u‖_{L^p} ≤ C_p^k ‖Λ^k u‖_{L^p}`
for all `1 < p < ∞`.

## Main declarations

* `MeasureTheory.Lp.iteratedCoordDeriv`: iterated directional derivative along `b : ι → E`.
* `MeasureTheory.Lp.memHomSobolev_of_iteratedCoordDeriv`,
  `MeasureTheory.Lp.sum_norm_iteratedPartial_sq_eq_homDerivOpReal_sq`,
  `MeasureTheory.Lp.norm_iteratedPartial_le_homDerivOp`.
* `MeasureTheory.Lp.rieszIter`, `MeasureTheory.Lp.ofReal_iteratedCoordDeriv_eq_rieszIter`,
  `MeasureTheory.Lp.exists_eLpNorm_iteratedCoordDeriv_le_homDerivOpReal`.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Real RealInnerProductSpace

namespace MeasureTheory.Lp

section IteratedPartial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Iterated directional derivative along a family of directions `b : ι → E` indexed by
`α : Fin k → ι`: `∂_{b (α 0)} ⋯ ∂_{b (α (k-1))} u`. -/
@[expose]
def iteratedCoordDeriv {ι : Type*} (b : ι → E) :
    ∀ k : ℕ, (Fin k → ι) → (E → ℝ) → E → ℝ
  | 0, _, u => u
  | k + 1, α, u => fun x ↦ fderiv ℝ (iteratedCoordDeriv b k (Fin.tail α) u) x (b (α 0))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem iteratedCoordDeriv_zero {ι : Type*} (b : ι → E) (α : Fin 0 → ι) (u : E → ℝ) :
    iteratedCoordDeriv b 0 α u = u := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem iteratedCoordDeriv_succ {ι : Type*} (b : ι → E) (k : ℕ) (α : Fin (k + 1) → ι)
    (u : E → ℝ) (x : E) :
    iteratedCoordDeriv b (k + 1) α u x =
      fderiv ℝ (iteratedCoordDeriv b k (Fin.tail α) u) x (b (α 0)) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Smoothness preservation for `iteratedCoordDeriv`. -/
theorem contDiff_iteratedCoordDeriv {ι : Type*} (b : ι → E) :
    ∀ {k m : ℕ} (α : Fin k → ι) {u : E → ℝ}, ContDiff ℝ (k + m : ℕ) u →
      ContDiff ℝ m (iteratedCoordDeriv b k α u)
  | 0, _, _, _, hu => by simpa using hu
  | k + 1, m, α, u, hu => by
    have hrec : ContDiff ℝ (m + 1 : ℕ) (iteratedCoordDeriv b k (Fin.tail α) u) := by
      refine contDiff_iteratedCoordDeriv b (Fin.tail α) ?_
      simpa only [Nat.cast_add, add_assoc] using hu.of_le (by
        exact_mod_cast (by omega : k + (m + 1) ≤ (k + 1) + m))
    exact (hrec.fderiv_right (m := m) (by norm_num)).clm_apply contDiff_const

private lemma memLp_fderiv_iteratedCoordDeriv_of_memLp_succ {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {k : ℕ} {u : E → ℝ} (hu : ContDiff ℝ (k + 1) u)
    (hdk1 : ∀ β : Fin (k + 1) → ι, MemLp (iteratedCoordDeriv b (k + 1) β u) 2 volume)
    (α : Fin k → ι) :
    MemLp (fderiv ℝ (iteratedCoordDeriv b k α u)) 2 volume := by
  have hcd1 : ContDiff ℝ 1 (iteratedCoordDeriv b k α u) :=
    contDiff_iteratedCoordDeriv b (m := 1) α (by simpa only [Nat.cast_add, Nat.cast_one,
      add_comm] using hu)
  have hbd : ∀ x : E, ‖fderiv ℝ (iteratedCoordDeriv b k α u) x‖ ≤
      ∑ i : ι, ‖iteratedCoordDeriv b (k + 1) (Fin.cons i α) u x‖ := fun x ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv_eq : v = ∑ i : ι, inner ℝ (b i) v • b i := (b.sum_repr' v).symm
    conv_lhs => rw [hv_eq, map_sum]
    calc ‖∑ i : ι, fderiv ℝ (iteratedCoordDeriv b k α u) x (inner ℝ (b i) v • b i)‖
        ≤ ∑ i : ι, ‖fderiv ℝ (iteratedCoordDeriv b k α u) x (inner ℝ (b i) v • b i)‖ :=
          norm_sum_le _ _
      _ = ∑ i : ι, |inner ℝ (b i) v| * ‖iteratedCoordDeriv b (k + 1) (Fin.cons i α) u x‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, norm_smul, Real.norm_eq_abs]; rfl
      _ ≤ ∑ i : ι, ‖v‖ * ‖iteratedCoordDeriv b (k + 1) (Fin.cons i α) u x‖ :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right
              (by simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) v) (norm_nonneg _)
      _ = (∑ i : ι, ‖iteratedCoordDeriv b (k + 1) (Fin.cons i α) u x‖) * ‖v‖ := by
          rw [← Finset.mul_sum, mul_comm]
  have hsum_mem : MemLp (fun x ↦ ∑ i : ι, ‖iteratedCoordDeriv b (k + 1) (Fin.cons i α) u x‖)
      2 volume :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hdk1 (Fin.cons i α)).norm
  exact hsum_mem.of_le_mul (c := 1) ((hcd1.continuous_fderiv one_ne_zero).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]
      exact hbd x)

private lemma ae_eq_fourier_iteratedCoordDeriv {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    ∀ (k : ℕ) (α : Fin k → ι) {u : E → ℝ}, ContDiff ℝ k u →
      ∀ (hdm : ∀ m ≤ k, ∀ β : Fin m → ι, MemLp (iteratedCoordDeriv b m β u) 2 volume),
      (⇑(𝓕 (Complex.ofRealCLM.compLpL 2 (volume : Measure E)
        ((hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u))) : Lp ℂ 2 volume) : E → ℂ) =ᵐ[
          volume]
        fun ξ : E ↦ (∏ r : Fin k, (2 * Real.pi * Complex.I * (inner ℝ ξ (b (α r)) : ℂ))) *
          (𝓕 (Complex.ofRealCLM.compLpL 2 (volume : Measure E)
            ((hdm 0 (Nat.zero_le k) Fin.elim0).toLp u))) ξ
  | 0, α, u, _hu, hdm => by
    have h0 : (hdm 0 le_rfl α).toLp (iteratedCoordDeriv b 0 α u) =
        (hdm 0 (Nat.zero_le 0) Fin.elim0).toLp u := by
      apply Lp.ext
      filter_upwards [(hdm 0 le_rfl α).coeFn_toLp,
        (hdm 0 (Nat.zero_le 0) Fin.elim0).coeFn_toLp] with x hx1 hx2
      exact hx1.trans hx2.symm
    rw [h0]
    filter_upwards with ξ
    rw [Fin.prod_univ_zero, one_mul]
  | k + 1, α, u, hu, hdm => by
    have hk_cd : ContDiff ℝ 1 (iteratedCoordDeriv b k (Fin.tail α) u) :=
      contDiff_iteratedCoordDeriv b (m := 1) (Fin.tail α)
        (by simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hu)
    have hdm' : ∀ m ≤ k, ∀ β : Fin m → ι,
        MemLp (iteratedCoordDeriv b m β u) 2 volume :=
      fun m hm β ↦ hdm m (hm.trans (Nat.le_succ k)) β
    have hfd := memLp_fderiv_iteratedCoordDeriv_of_memLp_succ b hu (fun β ↦ hdm (k + 1) le_rfl β)
      (Fin.tail α)
    have hstep := fourier_ofReal_dirDeriv_contDiff_ae hk_cd (hdm k (Nat.le_succ k) (Fin.tail α)) hfd
      (b (α 0))
    have hih := ae_eq_fourier_iteratedCoordDeriv b k (Fin.tail α) (hu.of_le (by norm_num)) hdm'
    have htoLp_eq : ((ContinuousLinearMap.apply ℝ ℝ (b (α 0))).comp_memLp' hfd).toLp
        (fun x ↦ fderiv ℝ (iteratedCoordDeriv b k (Fin.tail α) u) x (b (α 0))) =
        (hdm (k + 1) le_rfl α).toLp (iteratedCoordDeriv b (k + 1) α u) := by
      apply Lp.ext
      filter_upwards [((ContinuousLinearMap.apply ℝ ℝ (b (α 0))).comp_memLp' hfd).coeFn_toLp,
        (hdm (k + 1) le_rfl α).coeFn_toLp] with x hx1 hx2
      exact hx1.trans hx2.symm
    have h0_eq : (hdm' 0 (Nat.zero_le k) Fin.elim0).toLp u =
        (hdm 0 (Nat.zero_le (k + 1)) Fin.elim0).toLp u := by
      apply Lp.ext
      filter_upwards [(hdm' 0 (Nat.zero_le k) Fin.elim0).coeFn_toLp,
        (hdm 0 (Nat.zero_le (k + 1)) Fin.elim0).coeFn_toLp] with x hx1 hx2
      exact hx1.trans hx2.symm
    rw [htoLp_eq] at hstep
    rw [h0_eq] at hih
    filter_upwards [hstep, hih] with ξ hξ1 hξ2
    rw [hξ1, hξ2, Fin.prod_univ_succ]
    simp only [Fin.tail, Fin.succ]
    ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_prod_fourier_iteratedCoordDeriv_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (k : ℕ) (α : Fin k → ι) (F : E → ℂ) (ξ : E) :
    ‖(∏ r : Fin k, (2 * Real.pi * Complex.I * (inner ℝ ξ (b (α r)) : ℂ))) * F ξ‖ ^ 2 =
      ((2 * Real.pi) ^ (2 * k) * ∏ r : Fin k, ‖inner ℝ ξ (b (α r))‖ ^ 2) * ‖F ξ‖ ^ 2 := by
  rw [norm_mul, norm_prod, mul_pow, ← Finset.prod_pow]
  have hf : ∀ r : Fin k,
      ‖2 * Real.pi * Complex.I * (inner ℝ ξ (b (α r)) : ℂ)‖ ^ 2 =
        (2 * Real.pi) ^ 2 * ‖inner ℝ ξ (b (α r))‖ ^ 2 := fun r ↦ by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_one, mul_pow]
  simp_rw [hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sum_prod_norm_inner_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (k : ℕ) (ξ : E) :
    (∑ α : Fin k → ι, ∏ r : Fin k, ‖inner ℝ ξ (b (α r))‖ ^ 2) = ‖ξ‖ ^ (2 * k) := by
  rw [← Fintype.prod_sum (fun (_ : Fin k) (i : ι) ↦ ‖inner ℝ ξ (b i)‖ ^ 2),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_sq : ∑ i : ι, ‖inner ℝ ξ (b i)‖ ^ 2 = ‖ξ‖ ^ 2 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (b.sum_sq_norm_inner_right ξ)
    rw [real_inner_comm]
  rw [hsum_sq, ← pow_mul, mul_comm]

/-- Homogeneous Sobolev membership of order `k` from `L²` bounds on iterated coordinate partials. -/
theorem memHomSobolev_of_iteratedCoordDeriv {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (k : ℕ) {u : E → ℝ} (hu : ContDiff ℝ k u)
    (hdm : ∀ m ≤ k, ∀ β : Fin m → ι, MemLp (iteratedCoordDeriv b m β u) 2 volume) :
    MemHomSobolev (k : ℝ) (Complex.ofRealCLM.compLpL 2 (volume : Measure E)
      ((hdm 0 (Nat.zero_le k) Fin.elim0).toLp u)) := by
  rw [memHomSobolev_iff]
  have hterm_int : ∀ α : Fin k → ι, Integrable (fun ξ : E ↦
      ((2 * Real.pi) ^ (2 * k) * ∏ r : Fin k, ‖inner ℝ ξ (b (α r))‖ ^ 2) *
        ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume
          ((hdm 0 (Nat.zero_le k) Fin.elim0).toLp u))) ξ‖ ^ 2) volume := fun α ↦ by
    have hmem := (Lp.memLp (𝓕 (Complex.ofRealCLM.compLpL 2 volume
      ((hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u))))).norm.integrable_sq
    refine hmem.congr ((ae_eq_fourier_iteratedCoordDeriv b k α hu hdm).mono fun ξ hξ ↦ ?_)
    dsimp only
    change ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume
      ((hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u))) : Lp ℂ 2 volume) ξ‖ ^ 2 = _
    rw [hξ, norm_prod_fourier_iteratedCoordDeriv_sq]
  refine (integrable_finsetSum Finset.univ fun α _ ↦ hterm_int α).congr (.of_forall fun ξ ↦ ?_)
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_prod_norm_inner_sq]
  rw [show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
    ← mul_pow]

/-- **Exact `L²` energy identity for iterated coordinate partials**: for `u ∈ C^k(E, ℝ)` with
all coordinate derivatives up to order `k` in `L²(E)`,
`∑_{|α| = k} ‖∂^α u‖_{L²}² = ‖Λ^k u‖_{L²}²`. -/
theorem sum_norm_iteratedPartial_sq_eq_homDerivOpReal_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (k : ℕ) {u : E → ℝ} (hu : ContDiff ℝ k u)
    (hdm : ∀ m ≤ k, ∀ β : Fin m → ι, MemLp (iteratedCoordDeriv b m β u) 2 volume) :
    ∑ α : Fin k → ι, ‖(hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u)‖ ^ 2 =
      ‖homDerivOpReal k (memHomSobolev_of_iteratedCoordDeriv b k hu hdm)‖ ^ 2 := by
  rw [norm_homDerivOpReal_eq,
    homSobolevNorm_sq_eq_integral (memHomSobolev_of_iteratedCoordDeriv b k hu hdm)]
  have hterm_norm : ∀ α : Fin k → ι,
      ‖(hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u)‖ ^ 2 =
        ∫ ξ : E, ((2 * Real.pi) ^ (2 * k) * ∏ r : Fin k, ‖inner ℝ ξ (b (α r))‖ ^ 2) *
          ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume
            ((hdm 0 (Nat.zero_le k) Fin.elim0).toLp u))) ξ‖ ^ 2 := fun α ↦ by
    have hof : ‖(hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u)‖ =
        ‖Complex.ofRealCLM.compLpL 2 volume
          ((hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u))‖ := by
      rw [Lp.norm_def, Lp.norm_def]; congr 1
      refine (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
        (Lp.aestronglyMeasurable _) ?_).symm
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL
        ((hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u))] with x hx
      rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
    rw [hof, ← Lp.norm_fourier_eq,
      ← Lp.integral_norm_sq_eq_norm_sq (𝓕 (Complex.ofRealCLM.compLpL 2 volume
        ((hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u))))]
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_fourier_iteratedCoordDeriv b k α hu hdm] with ξ hξ
    change ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume
      ((hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u))) : Lp ℂ 2 volume) ξ‖ ^ 2 = _
    rw [hξ, norm_prod_fourier_iteratedCoordDeriv_sq]
  have hint_term : ∀ α : Fin k → ι, Integrable (fun ξ : E ↦
      ((2 * Real.pi) ^ (2 * k) * ∏ r : Fin k, ‖inner ℝ ξ (b (α r))‖ ^ 2) *
        ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume
          ((hdm 0 (Nat.zero_le k) Fin.elim0).toLp u))) ξ‖ ^ 2) volume := fun α ↦ by
    have hmem := (Lp.memLp (𝓕 (Complex.ofRealCLM.compLpL 2 volume
      ((hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u))))).norm.integrable_sq
    refine hmem.congr ((ae_eq_fourier_iteratedCoordDeriv b k α hu hdm).mono fun ξ hξ ↦ ?_)
    dsimp only
    change ‖(𝓕 (Complex.ofRealCLM.compLpL 2 volume
      ((hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u))) : Lp ℂ 2 volume) ξ‖ ^ 2 = _
    rw [hξ, norm_prod_fourier_iteratedCoordDeriv_sq]
  simp_rw [hterm_norm, ← integral_finsetSum Finset.univ fun α _ ↦ hint_term α]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_prod_norm_inner_sq]
  rw [show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
    ← mul_pow]

/-- `L²` domination of every `k`-th coordinate partial derivative by `Λ^k u`:
`‖∂^α u‖_{L²} ≤ ‖Λ^k u‖_{L²}`. -/
theorem norm_iteratedPartial_le_homDerivOp {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (k : ℕ) (α : Fin k → ι) {u : E → ℝ} (hu : ContDiff ℝ k u)
    (hdm : ∀ m ≤ k, ∀ β : Fin m → ι, MemLp (iteratedCoordDeriv b m β u) 2 volume) :
    ‖(hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u)‖ ≤
      ‖homDerivOpReal k (memHomSobolev_of_iteratedCoordDeriv b k hu hdm)‖ := by
  have hsum := sum_norm_iteratedPartial_sq_eq_homDerivOpReal_sq b k hu hdm
  have hsingle : ‖(hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u)‖ ^ 2 ≤
      ∑ β : Fin k → ι, ‖(hdm k le_rfl β).toLp (iteratedCoordDeriv b k β u)‖ ^ 2 :=
    Finset.single_le_sum (f := fun β : Fin k → ι ↦
      ‖(hdm k le_rfl β).toLp (iteratedCoordDeriv b k β u)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)
  rw [hsum] at hsingle
  exact (abs_le_of_sq_le_sq' hsingle (norm_nonneg _)).2

/-- Iterated Riesz transform `(-R_{b (α 0)}) ∘ ⋯ ∘ (-R_{b (α (k-1))})` on `L²(E, ℂ)`. -/
@[expose]
def rieszIter {ι : Type*} (b : ι → E) :
    ∀ k : ℕ, (Fin k → ι) → Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E)
  | 0, _, f => f
  | k + 1, α, f => -TauCeti.rieszTransform ℂ (b (α 0)) (rieszIter b k (Fin.tail α) f)

@[simp]
theorem rieszIter_zero {ι : Type*} (b : ι → E) (α : Fin 0 → ι)
    (f : Lp ℂ 2 (volume : Measure E)) : rieszIter b 0 α f = f := rfl

@[simp]
theorem rieszIter_succ {ι : Type*} (b : ι → E) (k : ℕ) (α : Fin (k + 1) → ι)
    (f : Lp ℂ 2 (volume : Measure E)) :
    rieszIter b (k + 1) α f =
      -TauCeti.rieszTransform ℂ (b (α 0)) (rieszIter b k (Fin.tail α) f) := rfl

private lemma fourier_rieszIter_ae {ι : Type*} (b : ι → E) :
    ∀ (k : ℕ) (α : Fin k → ι) (f : Lp ℂ 2 (volume : Measure E)),
      (⇑(𝓕 (rieszIter b k α f) : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
        fun ξ : E ↦ (∏ r : Fin k, (-TauCeti.rieszSymbol (b (α r)) ξ)) *
          (𝓕 f : Lp ℂ 2 volume) ξ
  | 0, _, f => by
    filter_upwards with ξ
    rw [rieszIter_zero, Fin.prod_univ_zero, one_mul]
  | k + 1, α, f => by
    have hih := fourier_rieszIter_ae b k (Fin.tail α) f
    have hr := TauCeti.fourier_rieszTransform (F := ℂ) (b (α 0)) (rieszIter b k (Fin.tail α) f)
    have hsm := Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (b (α 0)))
      (𝓕 (rieszIter b k (Fin.tail α) f))
    have hFneg : (𝓕 (-TauCeti.rieszTransform ℂ (b (α 0)) (rieszIter b k (Fin.tail α) f)) :
        Lp ℂ 2 volume) = -𝓕 (TauCeti.rieszTransform ℂ (b (α 0)) (rieszIter b k (Fin.tail α) f)) :=
      map_neg (Lp.fourierTransformₗᵢ E ℂ) _
    filter_upwards [Lp.coeFn_neg (𝓕 (TauCeti.rieszTransform ℂ (b (α 0))
        (rieszIter b k (Fin.tail α) f))), hsm,
      TauCeti.coeFn_rieszSymbolLp (b (α 0)), hih] with ξ hneg hsml hrs hrec
    rw [rieszIter_succ, hFneg, hneg, Pi.neg_apply, hr, hsml, Pi.smul_apply', hrs, smul_eq_mul,
      hrec, Fin.prod_univ_succ]
    simp only [Fin.tail, Fin.succ]
    ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma neg_rieszSymbol_mul_two_pi_norm (v ξ : E) :
    (-TauCeti.rieszSymbol v ξ) * ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ) := by
  rw [TauCeti.rieszSymbol_apply]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hnorm : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.2 hξ)
    push_cast
    field_simp [hnorm]

/-- **Riesz-transform representation of iterated coordinate partials**:
`∂^α u = ∏ r, (-R_{b (α r)}) (Λ^k u)` in `L²(E, ℂ)`. -/
theorem ofReal_iteratedCoordDeriv_eq_rieszIter {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (k : ℕ) (α : Fin k → ι) {u : E → ℝ} (hu : ContDiff ℝ k u)
    (hdm : ∀ m ≤ k, ∀ β : Fin m → ι, MemLp (iteratedCoordDeriv b m β u) 2 volume) :
    Complex.ofRealCLM.compLpL 2 (volume : Measure E)
        ((hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u)) =
      rieszIter (⇑b) k α (Complex.ofRealCLM.compLpL 2 (volume : Measure E)
        (homDerivOpReal k (memHomSobolev_of_iteratedCoordDeriv b k hu hdm))) := by
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  change (𝓕 (Complex.ofRealCLM.compLpL 2 (volume : Measure E)
    ((hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u))) : Lp ℂ 2 volume) =
    𝓕 (rieszIter (⇑b) k α (Complex.ofRealCLM.compLpL 2 (volume : Measure E)
      (homDerivOpReal k (memHomSobolev_of_iteratedCoordDeriv b k hu hdm))))
  apply Lp.ext
  filter_upwards [ae_eq_fourier_iteratedCoordDeriv b k α hu hdm,
    fourier_rieszIter_ae (⇑b) k α (Complex.ofRealCLM.compLpL 2 volume
      (homDerivOpReal k (memHomSobolev_of_iteratedCoordDeriv b k hu hdm))),
    fourier_ofReal_homDerivOpReal_ae k (memHomSobolev_of_iteratedCoordDeriv b k hu hdm)]
    with ξ h1 h2 h3
  rw [h1, h2, h3, smul_eq_mul, ← mul_assoc]
  have hprod : (∏ r : Fin k, (-TauCeti.rieszSymbol (b (α r)) ξ)) *
      (((2 * Real.pi * ‖ξ‖) ^ k : ℝ) : ℂ) =
      ∏ r : Fin k, (2 * Real.pi * Complex.I * (inner ℝ ξ (b (α r)) : ℂ)) := by
    have hpow : (((2 * Real.pi * ‖ξ‖) ^ k : ℝ) : ℂ) =
        ∏ _r : Fin k, ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow]
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ neg_rieszSymbol_mul_two_pi_norm (b (α r)) ξ
  exact (congrArg (· * _) hprod).symm

/-- **Mihlin–Hörmander `L^p` domination of `k`-th partial derivatives by `Λ^k u`**: for every
`1 < p < ∞`, `k : ℕ`, and orthonormal basis `b`, there exists `C : ℝ≥0` such that
`eLpNorm (∂^α u) p ≤ C * eLpNorm (Λ^k u) p` for all `u` and all `α : Fin k → ι`. -/
theorem exists_eLpNorm_iteratedCoordDeriv_le_homDerivOpReal {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (k : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {u : E → ℝ} (hu : ContDiff ℝ k u)
      (hdm : ∀ m ≤ k, ∀ β : Fin m → ι, MemLp (iteratedCoordDeriv b m β u) 2 volume)
      (α : Fin k → ι),
      eLpNorm ((hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u)) p volume ≤
        C * eLpNorm (homDerivOpReal k (memHomSobolev_of_iteratedCoordDeriv b k hu hdm)) p
          volume := by
  by_cases hE : Nontrivial E
  · obtain ⟨C₁, hC₁⟩ := TauCeti.exists_eLpNorm_rieszTransform_le (E := E) (F := ℂ) hp hp_top
    have hiter : ∀ (m : ℕ) (β : Fin m → ι) (g : Lp ℂ 2 (volume : Measure E)),
        eLpNorm (rieszIter (⇑b) m β g) p volume ≤ (C₁ : ℝ≥0∞) ^ m * eLpNorm g p volume := by
      intro m
      induction m with
      | zero =>
        intro β g
        simp [rieszIter_zero]
      | succ m ih =>
        intro β g
        rw [rieszIter_succ, eLpNorm_congr_ae (Lp.coeFn_neg _), eLpNorm_neg]
        have hn : ‖b (β 0)‖₊ = 1 := by
          rw [← NNReal.coe_inj, coe_nnNorm, b.orthonormal.1 (β 0)]; rfl
        calc eLpNorm (TauCeti.rieszTransform ℂ (b (β 0)) (rieszIter (⇑b) m (Fin.tail β) g))
              p volume
            ≤ C₁ * ‖b (β 0)‖₊ * eLpNorm (rieszIter (⇑b) m (Fin.tail β) g) p volume := hC₁ _ _
          _ ≤ C₁ * ((C₁ : ℝ≥0∞) ^ m * eLpNorm g p volume) := by
              rw [hn, ENNReal.coe_one, mul_one]
              exact mul_le_mul_of_nonneg_left (ih (Fin.tail β) g) bot_le
          _ = (C₁ : ℝ≥0∞) ^ (m + 1) * eLpNorm g p volume := by rw [pow_succ']; ring
    refine ⟨C₁ ^ k, fun {u} hu hdm α ↦ ?_⟩
    have hL : eLpNorm ((hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u)) p volume =
        eLpNorm (Complex.ofRealCLM.compLpL 2 volume
          ((hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u))) p volume := by
      refine (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
        (Lp.aestronglyMeasurable _) ?_).symm
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL
        ((hdm k le_rfl α).toLp (iteratedCoordDeriv b k α u))] with x hx
      rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
    have hR : eLpNorm (Complex.ofRealCLM.compLpL 2 volume
        (homDerivOpReal k (memHomSobolev_of_iteratedCoordDeriv b k hu hdm))) p volume =
        eLpNorm (homDerivOpReal k (memHomSobolev_of_iteratedCoordDeriv b k hu hdm)) p volume := by
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL
        (homDerivOpReal k (memHomSobolev_of_iteratedCoordDeriv b k hu hdm))] with x hx
      rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
    rw [hL, ofReal_iteratedCoordDeriv_eq_rieszIter b k α hu hdm]
    simpa only [ENNReal.coe_pow, hR] using hiter k α
      (Complex.ofRealCLM.compLpL 2 volume
        (homDerivOpReal k (memHomSobolev_of_iteratedCoordDeriv b k hu hdm)))
  · rw [not_nontrivial_iff_subsingleton] at hE
    refine ⟨1, fun {u} hu hdm α ↦ ?_⟩
    rcases k with _ | k
    · have h0 : (hdm 0 le_rfl α).toLp (iteratedCoordDeriv b 0 α u) =
          homDerivOpReal 0 (memHomSobolev_of_iteratedCoordDeriv b 0 hu hdm) := by
        rw [homDerivOpReal_zero]
        apply Lp.ext
        filter_upwards [(hdm 0 le_rfl α).coeFn_toLp,
          (hdm 0 (Nat.zero_le 0) Fin.elim0).coeFn_toLp] with x a b
        exact a.trans b.symm
      rw [h0, ENNReal.coe_one, one_mul]
    · have hb0 : b (α 0) = 0 := Subsingleton.elim _ _
      have hz : iteratedCoordDeriv (⇑b) (k + 1) α u = 0 := by
        ext x
        simp [iteratedCoordDeriv_succ, hb0]
      have hLp0 : (hdm (k + 1) le_rfl α).toLp (iteratedCoordDeriv b (k + 1) α u) = 0 := by
        apply Lp.ext
        filter_upwards [(hdm (k + 1) le_rfl α).coeFn_toLp, Lp.coeFn_zero ℝ 2 volume] with x a b
        rw [a, b, hz]
      rw [hLp0, eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 volume), eLpNorm_zero]
      exact bot_le

end IteratedPartial

end MeasureTheory.Lp
