module

public import PaperLib.Analysis.HarmonicAnalysis.CoifmanWeiss.SingularIntegral
public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Circular Metric, Doubling Measure, and Discrete Cauchy Kernel on `ZMod N`

Equips $\mathbb{Z}/N\mathbb{Z}$ (`ZMod N`, `[NeZero N]`) with its canonical discrete topology,
counting measure `Measure.count`, and circular metric `ZMod.circDist`, and develops the uniform
Calderón–Zygmund kernel theory for the single-pole self-adjoint discrete Cauchy kernel
`ZMod.discreteCauchyKernel` together with the exact interval projection identity.

## Main declarations

* `ZMod.circDistNat`, `ZMod.circDist`, `ZMod.isQuasiMetric_circDist`,
  `ZMod.isDoublingQuasiMetricMeasure_circDist`: circular metric and sharp doubling (`K = 1`,
  `C_d = 3`, uniform in `N ≥ 1`), with sharpness on `ZMod 4`.
* `ZMod.norm_one_sub_stdAddChar_eq_two_mul_sin`, `ZMod.norm_one_sub_stdAddChar_le`,
  `ZMod.four_mul_circDist_div_le_norm_one_sub_stdAddChar`, `ZMod.norm_one_sub_stdAddChar_natMul_le`,
  `ZMod.sum_circDist_inv_sq_le`: sharp character modulus bounds and circular tail sums.
* `ZMod.discreteCauchyKernel`, `ZMod.star_discreteCauchyKernel_neg`,
  `ZMod.dft_discreteCauchyKernel`, `ZMod.norm_dft_discreteCauchyKernel_le`: single-pole
  self-adjoint discrete Cauchy kernel, exact DFT `(N - 1 - 2 k) / (2 N)`, and `≤ 1 / 2` bound.
* `ZMod.cyclicConvVec`, `ZMod.dft_cyclicConvVec`, `ZMod.sum_norm_cyclicConvVec_sq_le`,
  `ZMod.cyclicConvCLM`, `ZMod.opNorm_cyclicConvCLM_le`, `ZMod.adjoint_cyclicConvCLM`:
  vector-valued cyclic convolution on `Lp E 2 Measure.count`.
* `ZMod.discreteCauchyCLM`, `ZMod.opNorm_discreteCauchyCLM_le`, `ZMod.adjoint_discreteCauchyCLM`,
  `ZMod.norm_discreteCauchyKernel_sub_le`, `ZMod.sum_norm_discreteCauchyKernel_sub_le`,
  `ZMod.discreteCauchyKernelOp`, `ZMod.hasOffSupportKernel_discreteCauchyCLM`,
  `ZMod.satisfiesQuasiHormander_discreteCauchyCLM`: self-adjoint discrete Cauchy operator with
  uniform Hörmander constant `π / 4`.
* `ZMod.intervalProj`, `ZMod.dft_intervalProj_apply`,
  `ZMod.intervalProj_eq_smul_add_sub_cauchy`: Fourier interval projection and exact representation
  via modulated discrete Cauchy operators.
-/

public section

open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology ZMod
open PaperLib.CoifmanWeiss MeasureTheory

namespace ZMod

/-! ### 1. Circular Distance and Sharp Doubling on `ZMod N` -/

section CircularMetric

/-- Natural-valued circular distance from `0` to `u` in `ZMod N`: `min u.val (N - u.val)`. -/
def circDistNat (N : ℕ) (u : ZMod N) : ℕ := min u.val (N - u.val)

/-- Definitional formula for `ZMod.circDistNat`. -/
theorem circDistNat_def (N : ℕ) (u : ZMod N) :
    circDistNat N u = min u.val (N - u.val) := by rfl

/-- Real-valued circular distance on `ZMod N`: `min (x - y).val (N - (x - y).val)`. -/
def circDist (N : ℕ) (x y : ZMod N) : ℝ :=
  ((min (x - y).val (N - (x - y).val) : ℕ) : ℝ)

/-- Definitional formula for `ZMod.circDist`. -/
theorem circDist_def (N : ℕ) (x y : ZMod N) :
    circDist N x y = ((min (x - y).val (N - (x - y).val) : ℕ) : ℝ) := by rfl

section
variable {N : ℕ}

@[simp, grind =] theorem circDistNat_zero : circDistNat N (0 : ZMod N) = 0 := by simp [circDistNat]

theorem two_mul_circDistNat_le (u : ZMod N) : 2 * circDistNat N u ≤ N := by
  rw [circDistNat_def]; omega

theorem circDistNat_le_half (u : ZMod N) : circDistNat N u ≤ N / 2 := by
  have := two_mul_circDistNat_le u; omega

@[simp, grind =] theorem circDist_eq_natCast (x y : ZMod N) :
    circDist N x y = (circDistNat N (x - y) : ℝ) := by rfl

theorem circDist_sub_zero (u : ZMod N) : circDist N u 0 = (circDistNat N u : ℝ) := by simp

theorem circDist_nonneg (x y : ZMod N) : 0 ≤ circDist N x y := by
  rw [circDist_eq_natCast]; positivity

variable [NeZero N]

theorem circDistNat_eq_zero_iff (u : ZMod N) : circDistNat N u = 0 ↔ u = 0 := by
  have hu : u.val < N := u.val_lt
  refine ⟨fun h ↦ ?_, by rintro rfl; exact circDistNat_zero⟩
  rcases min_eq_iff.mp (circDistNat_def N u ▸ h) with ⟨h0, _⟩ | ⟨h0, _⟩
  · exact (ZMod.val_eq_zero u).mp h0
  · omega

theorem circDistNat_neg (u : ZMod N) : circDistNat N (-u) = circDistNat N u := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hlt : u.val < N := u.val_lt
    have hpos : 0 < u.val := Nat.pos_of_ne_zero fun h ↦ hu ((ZMod.val_eq_zero u).mp h)
    have hneg : (-u).val = N - u.val := by rw [ZMod.neg_val]; simp [hu]
    rw [circDistNat_def, circDistNat_def, hneg]; omega

theorem circDistNat_add_le (u v : ZMod N) :
    circDistNat N (u + v) ≤ circDistNat N u + circDistNat N v := by
  have hu : u.val < N := u.val_lt; have hv : v.val < N := v.val_lt
  rw [circDistNat_def, circDistNat_def, circDistNat_def, ZMod.val_add]
  by_cases h : u.val + v.val < N
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem circDist_eq_zero_iff (x y : ZMod N) : circDist N x y = 0 ↔ x = y := by
  rw [circDist_eq_natCast, Nat.cast_eq_zero, circDistNat_eq_zero_iff, sub_eq_zero]

theorem circDist_symm (x y : ZMod N) : circDist N x y = circDist N y x := by
  rw [circDist_eq_natCast, circDist_eq_natCast, ← neg_sub x y, circDistNat_neg]

theorem circDist_triangle (x y z : ZMod N) :
    circDist N x z ≤ circDist N x y + circDist N y z := by
  simp only [circDist_eq_natCast]; rw [← Nat.cast_add]
  exact_mod_cast (show x - z = (x - y) + (y - z) by ring) ▸ circDistNat_add_le (x - y) (y - z)

/-- For every `k : ℕ`, at most two elements of `ZMod N` have `circDistNat N u = k`. -/
theorem card_circDistNat_eq_le_two (k : ℕ) :
    (Finset.univ.filter fun u : ZMod N ↦ circDistNat N u = k).card ≤ 2 := by
  refine (Finset.card_le_card (t := {(k : ZMod N), -(k : ZMod N)}) fun u hu ↦ ?_).trans
    Finset.card_le_two
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, circDistNat_def] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hlt : u.val < N := u.val_lt
  by_cases hle : u.val ≤ N - u.val
  · left; rw [← (show u.val = k by rwa [min_eq_left hle] at hu), ZMod.natCast_zmod_val]
  · right; have hvk : N - u.val = k := by rwa [min_eq_right (by omega)] at hu
    exact eq_neg_of_add_eq_zero_left <| by
      simpa [ZMod.natCast_zmod_val] using (show (u.val : ZMod N) + (k : ZMod N) = (N : ZMod N) by
        rw [← Nat.cast_add, show u.val + k = N by omega])

/-- For every `k ≥ 1`, at most `2 * k - 1` elements of `ZMod N` satisfy `circDistNat N u < k`. -/
theorem card_circDistNat_lt_le {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.filter fun u : ZMod N ↦ circDistNat N u < k).card ≤ 2 * k - 1 := by
  have hsub : (Finset.univ.filter fun u : ZMod N ↦ circDistNat N u < k) ⊆
      (Finset.univ.filter fun u : ZMod N ↦ u.val < k) ∪
      (Finset.univ.filter fun u : ZMod N ↦ u ≠ 0 ∧ N - u.val < k) := fun u hu ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      circDistNat_def] at hu ⊢
    by_cases h0 : u = 0
    · left; subst h0; rw [ZMod.val_zero]; omega
    · exact (min_lt_iff.mp hu).elim Or.inl fun h2 ↦ Or.inr ⟨h0, h2⟩
  have h1 : (Finset.univ.filter fun u : ZMod N ↦ u.val < k).card ≤ k := by
    rw [← Finset.card_image_of_injOn (f := ZMod.val) (fun _ _ _ _ h ↦ ZMod.val_injective N h)]
    exact (Finset.card_le_card (t := Finset.range k) fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2).trans_eq (Finset.card_range k)
  have h2 : (Finset.univ.filter fun u : ZMod N ↦ u ≠ 0 ∧ N - u.val < k).card ≤ k - 1 := by
    rw [← Finset.card_image_of_injOn (f := fun u : ZMod N ↦ N - u.val) (fun a _ b _ hab ↦ by
        dsimp only at hab
        exact ZMod.val_injective N (by have := a.val_lt; have := b.val_lt; omega)),
      ← Nat.card_Ico 1 k]
    exact Finset.card_le_card fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      have hu' := (Finset.mem_filter.mp hu).2; have := u.val_lt
      exact Finset.mem_Ico.mpr ⟨by omega, hu'.2⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega

private lemma card_circDistNat_lt_ge_of_two_mul_le {m : ℕ} (h2m : 2 * m ≤ N) :
    2 * m - 1 ≤ (Finset.univ.filter fun u : ZMod N ↦ circDistNat N u < m).card := by
  let A : Finset (ZMod N) := (Finset.range m).image fun i : ℕ ↦ (i : ZMod N)
  let B : Finset (ZMod N) := (Finset.Ico 1 m).image fun i : ℕ ↦ -(i : ZMod N)
  have hA : A.card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hv := congrArg ZMod.val hij
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  have hB : B.card = m - 1 := by
    rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Ico] at hi hj
    have hv := congrArg ZMod.val (neg_inj.mp hij)
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun u huA huB ↦ by
    rcases Finset.mem_image.mp huA with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp huB with ⟨j, hj, hij⟩
    rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hj
    have h0 : ((i + j : ℕ) : ZMod N) = 0 := by push_cast; rw [← hij]; ring
    have hv : ((i + j : ℕ) : ZMod N).val = 0 := by rw [h0, ZMod.val_zero]
    rw [ZMod.val_natCast_of_lt (by omega)] at hv; omega
  have hsub : A ∪ B ⊆ Finset.univ.filter fun u : ZMod N ↦ circDistNat N u < m := fun u hu ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
    rcases Finset.mem_union.mp hu with h | h
    · rcases Finset.mem_image.mp h with ⟨i, hi, rfl⟩; rw [Finset.mem_range] at hi
      rw [circDistNat_def, ZMod.val_natCast_of_lt (by omega)]; exact (min_le_left _ _).trans_lt hi
    · rcases Finset.mem_image.mp h with ⟨j, hj, rfl⟩; rw [Finset.mem_Ico] at hj
      rw [circDistNat_neg, circDistNat_def, ZMod.val_natCast_of_lt (by omega)]
      exact (min_le_left _ _).trans_lt hj.2
  have := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hdisj, hA, hB] at this; omega

end

/-- `circDist N` is a metric (quasi-metric with constant `K = 1`) on `ZMod N`. -/
theorem isQuasiMetric_circDist (N : ℕ) [NeZero N] : IsQuasiMetric (circDist N) 1 :=
  ⟨le_rfl, circDist_nonneg, circDist_eq_zero_iff, circDist_symm,
    fun x y z ↦ by simpa only [one_mul] using circDist_triangle x y z⟩

/-- `(ZMod N, circDist N, Measure.count)` is a doubling quasi-metric measure space with
quasitriangle constant `K = 1` and uniform sharp doubling constant `C_d = 3` for every `N ≥ 1`. -/
theorem isDoublingQuasiMetricMeasure_circDist (N : ℕ) [NeZero N] :
    IsDoublingQuasiMetricMeasure (circDist N) 1 (Measure.count : Measure (ZMod N)) 3 := by
  have hqm := isQuasiMetric_circDist N
  refine ⟨hqm, by norm_num, fun _ _ ↦ isOpen_discrete _, ?_, ?_, ?_⟩
  · intro x U hU
    refine ⟨1, one_pos, fun y hy ↦ ?_⟩
    have hy' : circDistNat N (x - y) = 0 := by simpa [mem_qball] using hy
    exact (sub_eq_zero.mp ((circDistNat_eq_zero_iff _).mp hy')) ▸ mem_of_mem_nhds hU
  · intro x r hr
    refine ⟨lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < 1) ?_, ?_⟩
    · rw [← Measure.count_singleton x]
      exact measure_mono (Set.singleton_subset_iff.mpr (mem_qball_self hqm hr))
    · exact (measure_mono (Set.subset_univ _)).trans_lt (by
        rw [← Finset.coe_univ, Measure.count_apply_finset]; exact ENNReal.natCast_lt_top _)
  · intro x r hr
    have hball : ∀ s : ℝ, Measure.count (qball (circDist N) x s) =
        ((Finset.univ.filter fun u : ZMod N ↦ (circDistNat N u : ℝ) < s).card : ℝ≥0∞) := fun s ↦ by
      rw [show qball (circDist N) x s =
          ((Finset.univ.filter fun y : ZMod N ↦ (circDistNat N (x - y) : ℝ) < s) : Set (ZMod N)) by
        ext y; simp [mem_qball, circDist_eq_natCast], Measure.count_apply_finset]
      congr 1
      exact Finset.card_bij (fun y _ ↦ x - y)
        (fun y hy ↦ by simpa using hy) (fun _ _ _ _ h ↦ sub_right_injective h)
        (fun u hu ↦ ⟨x - u, by simpa [sub_sub_cancel] using hu, by ring⟩)
    rw [hball (2 * r), hball r, show ENNReal.ofReal 3 = ((3 : ℕ) : ℝ≥0∞) by norm_num,
      ← Nat.cast_mul]
    refine Nat.cast_le.mpr ?_
    set m : ℕ := ⌈r⌉₊
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
    have hfilt : (Finset.univ.filter fun u : ZMod N ↦ (circDistNat N u : ℝ) < r) =
        Finset.univ.filter fun u : ZMod N ↦ circDistNat N u < m := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ Nat.lt_ceil.mpr h, fun h ↦ by
        by_contra hge; push Not at hge; have : m ≤ circDistNat N u := Nat.ceil_le.mpr hge; omega⟩
    rw [hfilt]
    by_cases hbig : 2 * m ≤ N
    · have hlo := card_circDistNat_lt_ge_of_two_mul_le hbig
      have hsub2 : (Finset.univ.filter fun u : ZMod N ↦ (circDistNat N u : ℝ) < 2 * r) ⊆
          Finset.univ.filter fun u : ZMod N ↦ circDistNat N u < 2 * m := fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have hrm : r ≤ (m : ℝ) := Nat.le_ceil r
        exact Nat.cast_lt.mp (hu.trans_le (by exact_mod_cast (by linarith : 2 * r ≤ 2 * (m : ℝ))))
      have hhi := (Finset.card_le_card hsub2).trans (card_circDistNat_lt_le (N := N) (k := 2 * m)
        (by omega))
      omega
    · have hall : (Finset.univ.filter fun u : ZMod N ↦ circDistNat N u < m) = Finset.univ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := two_mul_circDistNat_le u; omega
      rw [hall, Finset.card_univ, ZMod.card]
      have := (Finset.card_le_univ (Finset.univ.filter fun u : ZMod N ↦
        (circDistNat N u : ℝ) < 2 * r)).trans_eq (ZMod.card N); omega

/-- Specialization of `isDoublingQuasiMetricMeasure_circDist` to `ZMod 4` with `C_d = 3`. -/
theorem isDoublingQuasiMetricMeasure_circDist_four :
    IsDoublingQuasiMetricMeasure (circDist 4) 1 (Measure.count : Measure (ZMod 4)) 3 :=
  isDoublingQuasiMetricMeasure_circDist 4

/-- Sharpness of `C_d = 3`: on `ZMod 4`, the ball `qball (circDist 4) 0 1 = {0}` has measure
`1` while `qball (circDist 4) 0 2 = {0, 1, 3}` has measure `3`, so every doubling constant must
satisfy `3 ≤ C`. -/
theorem not_isDoublingQuasiMetricMeasure_circDist_four_of_lt_three {C : ℝ} (hC : C < 3) :
    ¬ IsDoublingQuasiMetricMeasure (circDist 4) 1 (Measure.count : Measure (ZMod 4)) C := by
  intro h
  have hd := h.measure_qball_two_mul_le (0 : ZMod 4) one_pos
  have hb1 : qball (circDist 4) (0 : ZMod 4) 1 = ({0} : Set (ZMod 4)) := by
    ext y; simp only [mem_qball, circDist_eq_natCast, Set.mem_singleton_iff]
    constructor
    · intro hy
      have hy0 : circDistNat 4 (-y) = 0 := by simpa using hy
      exact neg_eq_zero.mp ((circDistNat_eq_zero_iff _).mp hy0)
    · rintro rfl; simp
  have hb2 : qball (circDist 4) (0 : ZMod 4) (2 * 1) = (({0, 1, 3} : Finset (ZMod 4)) : Set _) := by
    ext y; simp only [mem_qball, circDist_eq_natCast, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    have h2 : (2 * 1 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, Nat.cast_lt, circDistNat_def]
    revert y; decide
  rw [hb1, hb2, Measure.count_singleton, Measure.count_apply_finset, mul_one] at hd
  have hcard : ({0, 1, 3} : Finset (ZMod 4)).card = 3 := by decide
  rw [hcard, show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num] at hd
  linarith [(ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans h.one_le_C)).mp hd]

end CircularMetric

/-! ### 2. Trigonometric Character Bounds and Circular Shell Tail Sums -/

section CharacterBounds

variable {N : ℕ} [NeZero N]

private lemma norm_one_sub_exp_mul_I (θ : ℝ) :
    ‖1 - Complex.exp (θ * Complex.I)‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖1 - Complex.exp (θ * Complex.I)‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero,
      Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, mul_one, zero_add,
      mul_pow, sq_abs]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    nlinarith [Real.sin_sq_add_cos_sq θ, hcos]
  have := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this

/-- Exact modulus `‖1 - stdAddChar u‖ = 2 * sin (π * circDist N u 0 / N)`. -/
theorem norm_one_sub_stdAddChar_eq_two_mul_sin (u : ZMod N) :
    ‖1 - stdAddChar u‖ = 2 * Real.sin (Real.pi * circDist N u 0 / N) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hcast : stdAddChar u =
      Complex.exp ((2 * Real.pi * (u.val : ℝ) / N : ℝ) * Complex.I) := by
    rw [stdAddChar_apply, toCircle_eq_circleExp, Circle.coe_exp]
    congr 1; push_cast; ring
  rw [hcast, norm_one_sub_exp_mul_I,
    show (2 * Real.pi * (u.val : ℝ) / N) / 2 = Real.pi * (u.val : ℝ) / N by ring]
  have hlt : u.val < N := u.val_lt
  by_cases hle : u.val ≤ N - u.val
  · rw [circDist_sub_zero, circDistNat_def, min_eq_left hle, abs_of_nonneg]
    have huN : (u.val : ℝ) ≤ N := by exact_mod_cast hlt.le
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by rw [div_le_iff₀ hN]; nlinarith [Real.pi_pos])
  · rw [circDist_sub_zero, circDistNat_def, min_eq_right (by omega),
      show Real.pi * (u.val : ℝ) / N = Real.pi - Real.pi * ((N - u.val : ℕ) : ℝ) / N by
        rw [Nat.cast_sub hlt.le]; field_simp [hN.ne']; ring,
      Real.sin_pi_sub, abs_of_nonneg]
    have hsubN : ((N - u.val : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N u.val
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by rw [div_le_iff₀ hN]; nlinarith [Real.pi_pos])

/-- Upper bound `‖1 - stdAddChar u‖ ≤ 2 * π * circDist N u 0 / N`. -/
theorem norm_one_sub_stdAddChar_le (u : ZMod N) :
    ‖1 - stdAddChar u‖ ≤ 2 * Real.pi * circDist N u 0 / N := by
  rw [norm_one_sub_stdAddChar_eq_two_mul_sin]
  have hnn : 0 ≤ Real.pi * circDist N u 0 / N := by have := circDist_nonneg u 0; positivity
  linarith [Real.sin_le hnn, show 2 * (Real.pi * circDist N u 0 / N) =
    2 * Real.pi * circDist N u 0 / N by ring]

/-- Lower bound `4 * circDist N u 0 / N ≤ ‖1 - stdAddChar u‖`. -/
theorem four_mul_circDist_div_le_norm_one_sub_stdAddChar (u : ZMod N) :
    4 * circDist N u 0 / N ≤ ‖1 - stdAddChar u‖ := by
  rw [norm_one_sub_stdAddChar_eq_two_mul_sin]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hhalf : 2 * circDist N u 0 ≤ N := by
    rw [circDist_sub_zero]; exact_mod_cast two_mul_circDistNat_le u
  have hnn : 0 ≤ Real.pi * circDist N u 0 / N := by have := circDist_nonneg u 0; positivity
  have hle : Real.pi * circDist N u 0 / N ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hN zero_lt_two]; nlinarith [Real.pi_pos]
  have hsimp : 2 * (2 / Real.pi * (Real.pi * circDist N u 0 / N)) = 4 * circDist N u 0 / N := by
    field_simp [Real.pi_ne_zero, hN.ne']; ring
  linarith [Real.mul_le_sin hnn hle]

/-- Elementary bound `‖1 - stdAddChar (k * u)‖ ≤ k * ‖1 - stdAddChar u‖` for `k : ℕ`. -/
theorem norm_one_sub_stdAddChar_natMul_le (k : ℕ) (u : ZMod N) :
    ‖1 - stdAddChar ((k : ZMod N) * u)‖ ≤ (k : ℝ) * ‖1 - stdAddChar u‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 1 - stdAddChar (((k + 1 : ℕ) : ZMod N) * u) =
        (1 - stdAddChar u) + stdAddChar u * (1 - stdAddChar ((k : ZMod N) * u)) by
      push_cast; rw [add_mul, one_mul, AddChar.map_add_eq_mul]; ring]
    have htri := (norm_add_le (1 - stdAddChar u)
      (stdAddChar u * (1 - stdAddChar ((k : ZMod N) * u)))).trans_eq
      (by rw [norm_mul, (stdAddChar (N := N)).norm_apply u, one_mul])
    push_cast; linarith

/-- Telescoping bound on the sum of `(circDist N u 0)⁻²` over `u` with `M + 1 ≤ circDistNat N u`
(`M ≥ 1`): the sum is at most `2 / M`. -/
theorem sum_circDist_inv_sq_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ M + 1 ≤ circDistNat N u),
      ((circDist N u 0) ^ 2)⁻¹ ≤ 2 / (M : ℝ) := by
  rw [show Finset.univ.filter (fun u : ZMod N ↦ M + 1 ≤ circDistNat N u) =
      (Finset.Icc (M + 1) (N + M)).biUnion (fun k ↦ Finset.univ.filter (circDistNat N · = k)) by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      exact ⟨fun hu ↦ ⟨circDistNat N u, ⟨hu, by have := circDistNat_le_half u; omega⟩, rfl⟩,
        fun ⟨_, ⟨hk1, _⟩, heq⟩ ↦ heq ▸ hk1⟩,
    Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)]
  have hshell : ∀ k ∈ Finset.Icc (M + 1) (N + M),
      ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ circDistNat N u = k),
        ((circDist N u 0) ^ 2)⁻¹ ≤ 2 * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [circDist_sub_zero, (Finset.mem_filter.mp hu).2],
      Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun u : ZMod N ↦ circDistNat N u = k).card : ℝ) ≤ 2 := by
      exact_mod_cast card_circDistNat_eq_le_two (N := N) k
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      linarith
    have hinv : ((k : ℝ) ^ 2)⁻¹ ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      rw [hkm1, show 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) by
        field_simp [hkm1_pos.ne', hk_pos.ne']; ring, one_div]
      exact inv_anti₀ (mul_pos hkm1_pos hk_pos) (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans
      (mul_le_mul_of_nonneg_left hinv (by norm_num))
  calc _ ≤ 2 * ∑ k ∈ Finset.Icc (M + 1) (N + M), (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hshell
    _ = 2 * ∑ j ∈ Finset.range N, (1 / ((M + j : ℕ) : ℝ) - 1 / ((M + j + 1 : ℕ) : ℝ)) := by
        congr 1; refine Finset.sum_nbij (fun k ↦ k - (M + 1)) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          dsimp only at heq; rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; omega
        · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
          exact ⟨M + 1 + j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            by dsimp only; omega⟩
        · intro k hk; rw [Finset.mem_Icc] at hk; congr 2 <;> congr 1 <;> omega
    _ = 2 * (1 / (M : ℝ) - 1 / ((M + N : ℕ) : ℝ)) := by
        congr 1; simpa [Nat.add_assoc] using Finset.sum_range_sub'
          (fun j ↦ (1 : ℝ) / ((M + j : ℕ) : ℝ)) N
    _ ≤ 2 / (M : ℝ) := by
        have : (0 : ℝ) ≤ 1 / ((M + N : ℕ) : ℝ) := by positivity
        linarith [show 2 * (1 / (M : ℝ)) = 2 / (M : ℝ) by ring]

end CharacterBounds

/-! ### 3. The Single-Pole Self-Adjoint Discrete Cauchy Kernel and Exact DFT -/

section DiscreteCauchyKernel

/-- The single-pole self-adjoint discrete Cauchy kernel on `ZMod N`:
`0` at `u = 0` and `(N * (1 - exp (2πi u / N)))⁻¹` for `u ≠ 0`. -/
noncomputable def discreteCauchyKernel (N : ℕ) [NeZero N] (u : ZMod N) : ℂ :=
  if u = 0 then 0 else ((N : ℂ) * (1 - stdAddChar u))⁻¹

/-- Definitional formula for `ZMod.discreteCauchyKernel`. -/
theorem discreteCauchyKernel_def (N : ℕ) [NeZero N] :
    discreteCauchyKernel N =
      fun u : ZMod N ↦ if u = 0 then 0 else ((N : ℂ) * (1 - stdAddChar u))⁻¹ := by rfl

variable {N : ℕ} [NeZero N]

@[simp, grind =] theorem discreteCauchyKernel_apply (u : ZMod N) :
    discreteCauchyKernel N u = if u = 0 then 0 else ((N : ℂ) * (1 - stdAddChar u))⁻¹ := by rfl

theorem discreteCauchyKernel_zero : discreteCauchyKernel N 0 = 0 := by simp

theorem discreteCauchyKernel_of_ne_zero {u : ZMod N} (hu : u ≠ 0) :
    discreteCauchyKernel N u = ((N : ℂ) * (1 - stdAddChar u))⁻¹ := by simp [hu]

/-- Alternative formula using `Complex.exp (2 * π * I * u.val / N)` for `u ≠ 0`. -/
theorem discreteCauchyKernel_eq_exp {u : ZMod N} (hu : u ≠ 0) :
    discreteCauchyKernel N u =
      ((N : ℂ) * (1 - Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) / N)))⁻¹ := by
  rw [discreteCauchyKernel_of_ne_zero hu, stdAddChar_apply, toCircle_eq_circleExp, Circle.coe_exp]
  congr 4; push_cast; ring

/-- Self-adjointness of the discrete Cauchy kernel: `star (K (-u)) = K u`. -/
theorem star_discreteCauchyKernel_neg (u : ZMod N) :
    star (discreteCauchyKernel N (-u)) = discreteCauchyKernel N u := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [discreteCauchyKernel_of_ne_zero (neg_ne_zero.mpr hu), discreteCauchyKernel_of_ne_zero hu]
    have hnorm : ‖stdAddChar u‖ = 1 := (stdAddChar (N := N)).norm_apply u
    have hmul : stdAddChar (-u) * stdAddChar u = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    have hst : star (stdAddChar u) * stdAddChar u = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', hnorm]; norm_num
    have hconj : star (stdAddChar (-u)) = stdAddChar u := by
      rw [mul_right_cancel₀ (fun h0 ↦ by simp [h0] at hnorm) (hmul.trans hst.symm), star_star]
    simp [star_inv₀, star_mul, hconj, mul_comm]

/-- Exact discrete Fourier transform of `discreteCauchyKernel N`:
`𝓕 (discreteCauchyKernel N) k = (N - 1 - 2 * k.val) / (2 * N)`. -/
theorem dft_discreteCauchyKernel (k : ZMod N) :
    𝓕 (discreteCauchyKernel N) k = ((N : ℂ) - 1 - 2 * (k.val : ℂ)) / (2 * (N : ℂ)) := by
  let g : ZMod N → ℂ := fun m ↦ ((N : ℂ) - 1 - 2 * (m.val : ℂ)) / (2 * (N : ℂ))
  suffices hinv : 𝓕⁻ g = discreteCauchyKernel N by rw [← hinv, dft.apply_symm_apply]
  ext u; rw [invDFT_apply, smul_eq_mul]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [show ∑ m : ZMod N, stdAddChar (m * u) • g m = ∑ j ∈ Finset.range N,
      stdAddChar ((j : ZMod N) * u) * (((N : ℂ) - 1 - 2 * (j : ℂ)) / (2 * (N : ℂ))) from
    Finset.sum_nbij ZMod.val (fun m _ ↦ Finset.mem_range.mpr m.val_lt)
      (fun _ _ _ _ h ↦ ZMod.val_injective N h)
      (fun j hj ↦ ⟨(j : ZMod N), Finset.mem_coe.mpr (Finset.mem_univ _),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩) (fun m _ ↦ by simp [g])]
  by_cases hu : u = 0
  · subst hu; rw [discreteCauchyKernel_zero]
    have hsumj : (2 : ℂ) * ∑ j ∈ Finset.range N, (j : ℂ) = (N : ℂ) * ((N : ℂ) - 1) := by
      have hc : (((∑ i ∈ Finset.range N, i) * 2 : ℕ) : ℂ) = ((N * (N - 1) : ℕ) : ℂ) :=
        congrArg Nat.cast (Finset.sum_range_id_mul_two N)
      push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))] at hc
      linear_combination hc
    rw [show ∑ j ∈ Finset.range N, stdAddChar ((j : ZMod N) * 0) *
        (((N : ℂ) - 1 - 2 * (j : ℂ)) / (2 * (N : ℂ))) = 0 by
      simp only [mul_zero, AddChar.map_zero_eq_one, one_mul, ← Finset.sum_div,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      exact div_eq_zero_iff.mpr (Or.inl (by linear_combination -hsumj)), mul_zero]
  · rw [discreteCauchyKernel_of_ne_zero hu]
    set z : ℂ := stdAddChar u
    have hz_pow : ∀ j : ℕ, stdAddChar ((j : ZMod N) * u) = z ^ j := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih => push_cast; rw [add_mul, one_mul, AddChar.map_add_eq_mul, ih, pow_succ]
    have hz_ne : z ≠ 1 := fun h1 ↦ hu <| ZMod.injective_stdAddChar
      (h1.trans (AddChar.map_zero_eq_one (stdAddChar (N := N))).symm)
    have hz_N : z ^ N = 1 := by rw [← hz_pow N]; simp
    have hgeom : ∑ j ∈ Finset.range N, z ^ j = 0 :=
      (mul_eq_zero.mp (by rw [mul_geom_sum z N, hz_N, sub_self])).resolve_left
        (sub_ne_zero.mpr hz_ne)
    have hlin : (1 - z) * ∑ j ∈ Finset.range N, (j : ℂ) * z ^ j = -(N : ℂ) := by
      have htele : ∑ j ∈ Finset.range N,
          (((j + 1 : ℕ) : ℂ) * z ^ (j + 1) - (j : ℂ) * z ^ j) = (N : ℂ) := by
        rw [Finset.sum_range_sub (fun j ↦ (j : ℂ) * z ^ j) N, hz_N]; simp
      have hrew : ∑ j ∈ Finset.range N, (((j + 1 : ℕ) : ℂ) * z ^ (j + 1) - (j : ℂ) * z ^ j) =
          z * (∑ j ∈ Finset.range N, z ^ j) -
            (1 - z) * (∑ j ∈ Finset.range N, (j : ℂ) * z ^ j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by push_cast; rw [pow_succ]; ring
      rw [hrew, hgeom, mul_zero, zero_sub] at htele; exact neg_eq_iff_eq_neg.mp htele
    have hsum_eq : ∑ j ∈ Finset.range N, stdAddChar ((j : ZMod N) * u) *
        (((N : ℂ) - 1 - 2 * (j : ℂ)) / (2 * (N : ℂ))) = (1 - z)⁻¹ := by
      have hdecomp : ∑ j ∈ Finset.range N, stdAddChar ((j : ZMod N) * u) *
          (((N : ℂ) - 1 - 2 * (j : ℂ)) / (2 * (N : ℂ))) =
          ((N : ℂ) - 1) / (2 * (N : ℂ)) * (∑ j ∈ Finset.range N, z ^ j) -
            (1 / (N : ℂ)) * (∑ j ∈ Finset.range N, (j : ℂ) * z ^ j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hz_pow j]; field_simp [hN0]
      rw [hdecomp, hgeom, mul_zero, zero_sub]
      apply eq_inv_of_mul_eq_one_right
      rw [show (1 - z) * (-(1 / (N : ℂ) * ∑ j ∈ Finset.range N, (j : ℂ) * z ^ j)) =
          -(1 / (N : ℂ)) * ((1 - z) * ∑ j ∈ Finset.range N, (j : ℂ) * z ^ j) by ring, hlin]
      field_simp [hN0]
    rw [hsum_eq, mul_inv_rev, mul_comm]

/-- Uniform spectral bound `‖𝓕 (discreteCauchyKernel N) k‖ ≤ 1 / 2` for every `k : ZMod N`. -/
theorem norm_dft_discreteCauchyKernel_le (k : ZMod N) :
    ‖𝓕 (discreteCauchyKernel N) k‖ ≤ 1 / 2 := by
  rw [dft_discreteCauchyKernel,
    show ((N : ℂ) - 1 - 2 * (k.val : ℂ)) / (2 * (N : ℂ)) =
      ((((N : ℝ) - 1 - 2 * (k.val : ℝ)) / (2 * (N : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hk : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.val_lt
  have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ)), div_le_iff₀ (by positivity),
    abs_le]
  constructor <;> linarith

end DiscreteCauchyKernel

/-! ### 4. Vector-Valued Cyclic Convolution and `Lp` Operator API -/

section CyclicConvVec

variable {N : ℕ} [NeZero N]

/-- Cyclic convolution of a scalar kernel `K : ZMod N → ℂ` with a vector-valued function
`f : ZMod N → E`: `(cyclicConvVec K f) x = ∑ y, K (x - y) • f y`. -/
def cyclicConvVec {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (K : ZMod N → ℂ) (f : ZMod N → E) (x : ZMod N) : E :=
  ∑ y : ZMod N, K (x - y) • f y

/-- Definitional formula for `ZMod.cyclicConvVec`. -/
theorem cyclicConvVec_def {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (K : ZMod N → ℂ) (f : ZMod N → E) :
    cyclicConvVec K f = fun x ↦ ∑ y : ZMod N, K (x - y) • f y := by rfl

@[simp, grind =] theorem cyclicConvVec_apply {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (K : ZMod N → ℂ) (f : ZMod N → E) (x : ZMod N) :
    cyclicConvVec K f x = ∑ y : ZMod N, K (x - y) • f y := by rfl

theorem cyclicConvVec_apply_sub {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (K : ZMod N → ℂ) (f : ZMod N → E) (x : ZMod N) :
    cyclicConvVec K f x = ∑ u : ZMod N, K u • f (x - u) :=
  Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ by simp [sub_sub_cancel]

/-- Convolution theorem for `cyclicConvVec`: `𝓕 (cyclicConvVec K f) k = 𝓕 K k • 𝓕 f k`. -/
theorem dft_cyclicConvVec {E : Type*} [AddCommGroup E] [Module ℂ E]
    (K : ZMod N → ℂ) (f : ZMod N → E) (k : ZMod N) :
    𝓕 (cyclicConvVec K f) k = 𝓕 K k • 𝓕 f k := by
  simp only [dft_apply, cyclicConvVec_apply, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_equiv (Equiv.subRight y)
    (fun x ↦ stdAddChar (-(x * k)) • K (x - y) • f y)
    (fun u ↦ stdAddChar (-((u + y) * k)) • K u • f y) fun x ↦ by simp]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [add_mul, neg_add, AddChar.map_add_eq_mul, smul_eq_mul, smul_smul, smul_smul]; congr 1; ring

/-- Plancherel `L²` norm bound for `cyclicConvVec`: if `‖𝓕 K k‖ ≤ C` for all `k` (`0 ≤ C`), then
`∑ x, ‖cyclicConvVec K f x‖ ^ 2 ≤ C ^ 2 * ∑ x, ‖f x‖ ^ 2`. -/
theorem sum_norm_cyclicConvVec_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : ZMod N → ℂ} {C : ℝ} (hC : 0 ≤ C) (hK : ∀ k : ZMod N, ‖𝓕 K k‖ ≤ C) (f : ZMod N → E) :
    ∑ x : ZMod N, ‖cyclicConvVec K f x‖ ^ 2 ≤ C ^ 2 * ∑ x : ZMod N, ‖f x‖ ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hle : ∑ k : ZMod N, ‖𝓕 (cyclicConvVec K f) k‖ ^ 2 ≤ C ^ 2 * ∑ k : ZMod N, ‖𝓕 f k‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [dft_cyclicConvVec, norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (𝓕 K k)]) (hK k))
      (sq_nonneg _)
  rw [sum_norm_dft_sq_eq, sum_norm_dft_sq_eq] at hle; nlinarith

/-- Every function `ZMod N → E` belongs to `MemLp f p Measure.count`. -/
theorem memLp_count {E : Type*} [NormedAddCommGroup E] (f : ZMod N → E) (p : ℝ≥0∞) :
    MemLp f p Measure.count :=
  continuous_of_discreteTopology.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- On `ZMod N` with `Measure.count`, `‖f‖ ^ 2 = ∑ x, ‖f x‖ ^ 2` for `f : Lp E 2 Measure.count`. -/
theorem lpTwo_norm_sq_eq_sum {E : Type*} [NormedAddCommGroup E] (f : Lp E 2 Measure.count) :
    ‖f‖ ^ 2 = ∑ x : ZMod N, ‖f x‖ ^ 2 := by
  have hnn : 0 ≤ ∑ x : ZMod N, ‖f x‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, lintegral_count, tsum_fintype]
  have hfin : ∑ x : ZMod N, ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∑ x : ZMod N, ‖f x‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hfin, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
  norm_num

/-- On `ZMod N` with `Measure.count`, the `L²` inner product is `∑ x, ⟪f x, g x⟫_ℂ`. -/
theorem lpTwo_inner_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f g : Lp E 2 Measure.count) :
    ⟪f, g⟫_ℂ = ∑ x : ZMod N, ⟪f x, g x⟫_ℂ := by
  rw [L2.inner_def, integral_countable (Integrable.of_finite ..)]
  simp [tsum_fintype]

/-- Continuous linear convolution operator `cyclicConvVec K` on `Lp E 2 Measure.count`. -/
noncomputable def cyclicConvCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : ZMod N → ℂ) :
    Lp E 2 (Measure.count : Measure (ZMod N)) →L[ℂ] Lp E 2 (Measure.count : Measure (ZMod N)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_count (cyclicConvVec K f) 2).toLp (cyclicConvVec K f)
      map_add' := fun f g ↦ Lp.ext <| Measure.ae_count_iff.mpr fun x ↦ by
        have hadd := Measure.ae_count_iff.mp (Lp.coeFn_add f g)
        rw [Measure.ae_count_iff.mp (memLp_count (cyclicConvVec K (f + g)) 2).coeFn_toLp x,
          Measure.ae_count_iff.mp (Lp.coeFn_add _ _) x, Pi.add_apply,
          Measure.ae_count_iff.mp (memLp_count (cyclicConvVec K f) 2).coeFn_toLp x,
          Measure.ae_count_iff.mp (memLp_count (cyclicConvVec K g) 2).coeFn_toLp x]
        simp only [cyclicConvVec_apply, hadd, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ Lp.ext <| Measure.ae_count_iff.mpr fun x ↦ by
        have hsm := Measure.ae_count_iff.mp (Lp.coeFn_smul c f)
        rw [RingHom.id_apply,
          Measure.ae_count_iff.mp (memLp_count (cyclicConvVec K (c • f)) 2).coeFn_toLp x,
          Measure.ae_count_iff.mp (Lp.coeFn_smul c _) x, Pi.smul_apply,
          Measure.ae_count_iff.mp (memLp_count (cyclicConvVec K f) 2).coeFn_toLp x]
        simp only [cyclicConvVec_apply, hsm, Pi.smul_apply, smul_comm c, Finset.smul_sum] }
    (∑ u : ZMod N, ‖K u‖)
    (fun f ↦ by
      set C : ℝ := ∑ u : ZMod N, ‖K u‖
      have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hsq : ‖(memLp_count (cyclicConvVec K f) 2).toLp (cyclicConvVec K f)‖ ^ 2 ≤
          (C * ‖f‖) ^ 2 := by
        rw [lpTwo_norm_sq_eq_sum, mul_pow, lpTwo_norm_sq_eq_sum]
        simp only [Measure.ae_count_iff.mp (memLp_count (cyclicConvVec K f) 2).coeFn_toLp]
        exact sum_norm_cyclicConvVec_sq_le hC (norm_dft_le_sum_norm K) f
      exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg f)))

@[simp, grind =] theorem cyclicConvCLM_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (K : ZMod N → ℂ) (f : Lp E 2 Measure.count) (x : ZMod N) :
    (cyclicConvCLM K f) x = cyclicConvVec K f x :=
  Measure.ae_count_iff.mp (memLp_count (cyclicConvVec K f) 2).coeFn_toLp x

/-- Operator norm bound for `cyclicConvCLM K` from the uniform Fourier multiplier bound. -/
theorem opNorm_cyclicConvCLM_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : ZMod N → ℂ} {C : ℝ} (hC : 0 ≤ C) (hK : ∀ k : ZMod N, ‖𝓕 K k‖ ≤ C) :
    ‖cyclicConvCLM (E := E) K‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ le_of_sq_le_sq (by
    rw [lpTwo_norm_sq_eq_sum, mul_pow, lpTwo_norm_sq_eq_sum]
    simp only [cyclicConvCLM_apply]
    exact sum_norm_cyclicConvVec_sq_le hC hK f) (mul_nonneg hC (norm_nonneg f))

/-- Exact Hilbert-space adjoint of `cyclicConvCLM K`: convolution with `u ↦ star (K (-u))`. -/
theorem adjoint_cyclicConvCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (K : ZMod N → ℂ) :
    ContinuousLinearMap.adjoint (cyclicConvCLM (E := E) K) =
      cyclicConvCLM (E := E) (fun u ↦ star (K (-u))) :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun f g ↦ by
    rw [lpTwo_inner_eq_sum, lpTwo_inner_eq_sum]
    simp only [cyclicConvCLM_apply, cyclicConvVec_apply, inner_sum, sum_inner, inner_smul_left,
      inner_smul_right]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
      simp only [neg_sub, Complex.star_def, starRingEnd_self_apply]).symm

end CyclicConvVec

/-! ### 5. The Discrete Cauchy Operator and Uniform Calderón–Zygmund Bounds -/

section DiscreteCauchyOperator

/-- The self-adjoint discrete Cauchy convolution operator on `Lp E 2 Measure.count`. -/
noncomputable def discreteCauchyCLM (N : ℕ) [NeZero N] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Lp E 2 (Measure.count : Measure (ZMod N)) →L[ℂ] Lp E 2 (Measure.count : Measure (ZMod N)) :=
  cyclicConvCLM (discreteCauchyKernel N)

/-- Definitional formula for `ZMod.discreteCauchyCLM`. -/
theorem discreteCauchyCLM_def (N : ℕ) [NeZero N] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    discreteCauchyCLM N E = cyclicConvCLM (discreteCauchyKernel N) := by rfl

/-- Operator-valued Calderón–Zygmund kernel `(x, y) ↦ discreteCauchyKernel N (x - y) • id`. -/
noncomputable def discreteCauchyKernelOp (N : ℕ) [NeZero N] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] (x y : ZMod N) : E →L[ℂ] E :=
  discreteCauchyKernel N (x - y) • ContinuousLinearMap.id ℂ E

/-- Definitional formula for `ZMod.discreteCauchyKernelOp`. -/
theorem discreteCauchyKernelOp_def (N : ℕ) [NeZero N] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] (x y : ZMod N) :
    discreteCauchyKernelOp N E x y =
      discreteCauchyKernel N (x - y) • ContinuousLinearMap.id ℂ E := by rfl

variable {N : ℕ} [NeZero N]

@[simp, grind =]
theorem discreteCauchyCLM_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : Lp E 2 Measure.count) (x : ZMod N) :
    (discreteCauchyCLM N E f) x = cyclicConvVec (discreteCauchyKernel N) f x :=
  cyclicConvCLM_apply (discreteCauchyKernel N) f x

/-- Uniform `L²` operator norm bound `‖discreteCauchyCLM N E‖ ≤ 1 / 2`. -/
theorem opNorm_discreteCauchyCLM_le (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ‖discreteCauchyCLM N E‖ ≤ 1 / 2 :=
  opNorm_cyclicConvCLM_le (by norm_num) (norm_dft_discreteCauchyKernel_le (N := N))

/-- `discreteCauchyCLM N E` is self-adjoint on `Lp E 2 Measure.count`. -/
theorem adjoint_discreteCauchyCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] :
    ContinuousLinearMap.adjoint (discreteCauchyCLM N E) = discreteCauchyCLM N E := by
  rw [discreteCauchyCLM_def, adjoint_cyclicConvCLM]
  congr 1; ext u; exact star_discreteCauchyKernel_neg u

/-- Pointwise gradient/difference bound for `discreteCauchyKernel N`: for `r > 0`,
`circDist N u 0 ≥ 2 * r`, and `circDist N m 0 < r`,
`‖discreteCauchyKernel N (u - m) - discreteCauchyKernel N u‖ ≤ (π / 4) * d(m,0) / d(u,0)^2`. -/
theorem norm_discreteCauchyKernel_sub_le {u m : ZMod N} {r : ℝ} (hr : 0 < r)
    (hu : 2 * r ≤ circDist N u 0) (hm : circDist N m 0 < r) :
    ‖discreteCauchyKernel N (u - m) - discreteCauchyKernel N u‖ ≤
      (Real.pi / 4) * circDist N m 0 / (circDist N u 0) ^ 2 := by
  have hdu_pos : 0 < circDist N u 0 := by linarith
  have hdm_nn : 0 ≤ circDist N m 0 := circDist_nonneg m 0
  have htri : circDist N u 0 ≤ circDist N (u - m) 0 + circDist N m 0 := by
    simpa [circDist_eq_natCast] using circDist_triangle u m 0
  have hdum_ge : circDist N u 0 / 2 ≤ circDist N (u - m) 0 := by linarith
  have hu0 : u ≠ 0 := fun h ↦ by subst h; simp at hdu_pos
  have hum0 : u - m ≠ 0 := fun h ↦ by
    have : 0 < circDist N (u - m) 0 := by linarith
    rw [h, circDist_sub_zero, circDistNat_zero, Nat.cast_zero] at this; exact lt_irrefl _ this
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h1u_lo := four_mul_circDist_div_le_norm_one_sub_stdAddChar u
  have h1um_lo := four_mul_circDist_div_le_norm_one_sub_stdAddChar (u - m)
  have h1u_pos : 0 < ‖1 - stdAddChar u‖ := lt_of_lt_of_le (by positivity) h1u_lo
  have h1um_pos : 0 < ‖1 - stdAddChar (u - m)‖ :=
    lt_of_lt_of_le (div_pos (by linarith) hN) h1um_lo
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [discreteCauchyKernel_of_ne_zero hum0, discreteCauchyKernel_of_ne_zero hu0,
    show ((N : ℂ) * (1 - stdAddChar (u - m)))⁻¹ - ((N : ℂ) * (1 - stdAddChar u))⁻¹ =
      (stdAddChar (u - m) - stdAddChar u) /
        ((N : ℂ) * (1 - stdAddChar (u - m)) * (1 - stdAddChar u)) by
      field_simp [hN_ne, norm_pos_iff.mp h1u_pos, norm_pos_iff.mp h1um_pos]; ring,
    norm_div, norm_mul, norm_mul, Complex.norm_natCast]
  have hnum : ‖stdAddChar (u - m) - stdAddChar u‖ = ‖1 - stdAddChar m‖ := by
    rw [show stdAddChar (u - m) - stdAddChar u = stdAddChar (u - m) * (1 - stdAddChar m) by
      rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul, sub_add_cancel],
      norm_mul, (stdAddChar (N := N)).norm_apply (u - m), one_mul]
  have h1um_half : 2 * circDist N u 0 / N ≤ ‖1 - stdAddChar (u - m)‖ :=
    (div_le_div_of_nonneg_right (by linarith : 2 * circDist N u 0 ≤ 4 * circDist N (u - m) 0)
      hN.le).trans h1um_lo
  have hden_ge : 8 * (circDist N u 0) ^ 2 / N ≤
      (N : ℝ) * ‖1 - stdAddChar (u - m)‖ * ‖1 - stdAddChar u‖ := by
    calc 8 * (circDist N u 0) ^ 2 / N
      _ = (N : ℝ) * ((2 * circDist N u 0 / N) * (4 * circDist N u 0 / N)) := by
          field_simp [hN.ne']; ring
      _ ≤ (N : ℝ) * (‖1 - stdAddChar (u - m)‖ * ‖1 - stdAddChar u‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1um_half h1u_lo (by positivity) h1um_pos.le) hN.le
      _ = (N : ℝ) * ‖1 - stdAddChar (u - m)‖ * ‖1 - stdAddChar u‖ := by ring
  rw [hnum]
  calc ‖1 - stdAddChar m‖ / ((N : ℝ) * ‖1 - stdAddChar (u - m)‖ * ‖1 - stdAddChar u‖)
    _ ≤ (2 * Real.pi * circDist N m 0 / N) / (8 * (circDist N u 0) ^ 2 / N) :=
        div_le_div₀ (by positivity) (norm_one_sub_stdAddChar_le m) (by positivity) hden_ge
    _ = (Real.pi / 4) * circDist N m 0 / (circDist N u 0) ^ 2 := by field_simp [hN.ne']; ring

/-- Uniform discrete Hörmander bound for `discreteCauchyKernel N`: for all `r > 0` and
`circDist N m 0 < r`,
`∑_{2r ≤ circDist N u 0} ‖K (u - m) - K u‖ ≤ π / 4`. -/
theorem sum_norm_discreteCauchyKernel_sub_le {m : ZMod N} {r : ℝ} (hr : 0 < r)
    (hm : circDist N m 0 < r) :
    ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * r ≤ circDist N u 0),
      ‖discreteCauchyKernel N (u - m) - discreteCauchyKernel N u‖ ≤ Real.pi / 4 := by
  by_cases hm0 : m = 0
  · subst hm0; simp only [sub_zero, sub_self, norm_zero, Finset.sum_const_zero]; positivity
  · have hdm_pos : 1 ≤ circDistNat N m :=
      Nat.pos_of_ne_zero fun h ↦ hm0 ((circDistNat_eq_zero_iff m).mp h)
    have hsub : Finset.univ.filter (fun u : ZMod N ↦ 2 * r ≤ circDist N u 0) ⊆
        Finset.univ.filter fun u : ZMod N ↦ 2 * circDistNat N m + 1 ≤ circDistNat N u :=
      fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [circDist_sub_zero] at hu hm
        have : 2 * circDistNat N m < circDistNat N u := by
          exact_mod_cast (by linarith : (2 * circDistNat N m : ℝ) < (circDistNat N u : ℝ))
        omega
    calc ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * r ≤ circDist N u 0),
          ‖discreteCauchyKernel N (u - m) - discreteCauchyKernel N u‖
      _ ≤ ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * r ≤ circDist N u 0),
            (Real.pi / 4) * circDist N m 0 * ((circDist N u 0) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun u hu ↦ by
            simpa [div_eq_mul_inv] using
              norm_discreteCauchyKernel_sub_le hr (Finset.mem_filter.mp hu).2 hm
      _ ≤ ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * circDistNat N m + 1 ≤ circDistNat N u),
            (Real.pi / 4) * circDist N m 0 * ((circDist N u 0) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
            have := circDist_nonneg m 0; positivity
      _ = (Real.pi / 4) * circDist N m 0 *
            ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * circDistNat N m + 1 ≤ circDistNat N u),
              ((circDist N u 0) ^ 2)⁻¹ := (Finset.mul_sum ..).symm
      _ ≤ (Real.pi / 4) * circDist N m 0 * (2 / ((2 * circDistNat N m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_circDist_inv_sq_le (by omega))
            (by have := circDist_nonneg m 0; positivity)
      _ = Real.pi / 4 := by
          rw [circDist_sub_zero]; have hne : (circDistNat N m : ℝ) ≠ 0 := by positivity
          push_cast; field_simp [hne]

@[simp, grind =] theorem discreteCauchyKernelOp_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (x y : ZMod N) (v : E) :
    discreteCauchyKernelOp N E x y v = discreteCauchyKernel N (x - y) • v := by rfl

/-- `discreteCauchyCLM N E` has off-support kernel `discreteCauchyKernelOp N E` at `α = 2`. -/
theorem hasOffSupportKernel_discreteCauchyCLM (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    HasOffSupportKernel (circDist N) Measure.count 2
      (discreteCauchyCLM N E) (discreteCauchyKernelOp N E) := by
  intro f _ hf2 _ _ _ _
  refine Filter.Eventually.of_forall fun x _ ↦ ⟨Integrable.of_finite .., ?_⟩
  rw [discreteCauchyCLM_apply, integral_countable (Integrable.of_finite ..)]
  simp only [count_real_singleton, one_smul, tsum_fintype, cyclicConvVec_apply,
    discreteCauchyKernelOp_apply]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [Measure.ae_count_iff.mp hf2.coeFn_toLp y]

/-- `discreteCauchyKernelOp N E` satisfies the quasi-Hörmander condition with `α = 2` and universal
constant `B = π / 4`, independent of `N` and `E`. -/
theorem satisfiesQuasiHormander_discreteCauchyCLM (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] :
    SatisfiesQuasiHormander (circDist N) Measure.count 2 (Real.pi / 4)
      (discreteCauchyKernelOp N E) := by
  refine ⟨by norm_num, by positivity, fun y₀ ↦
    (Measurable.of_discrete (f := fun p : ZMod N × ZMod N ↦
      ‖discreteCauchyKernelOp N E p.1 p.2 - discreteCauchyKernelOp N E p.1 y₀‖ₑ)).aemeasurable,
    fun y₀ y r hr hy ↦ ?_⟩
  rw [← lintegral_indicator MeasurableSet.of_discrete, lintegral_count, tsum_fintype]
  have hind : ∑ x : ZMod N, ({x : ZMod N | 2 * r ≤ circDist N x y₀}).indicator
      (fun x ↦ ‖discreteCauchyKernelOp N E x y - discreteCauchyKernelOp N E x y₀‖ₑ) x =
      ∑ x ∈ Finset.univ.filter (fun x : ZMod N ↦ 2 * r ≤ circDist N x y₀),
        ‖discreteCauchyKernelOp N E x y - discreteCauchyKernelOp N E x y₀‖ₑ := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ ↦ by rw [Set.indicator_apply]; rfl
  rw [hind]
  calc ∑ x ∈ Finset.univ.filter (fun x : ZMod N ↦ 2 * r ≤ circDist N x y₀),
        ‖discreteCauchyKernelOp N E x y - discreteCauchyKernelOp N E x y₀‖ₑ
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x : ZMod N ↦ 2 * r ≤ circDist N x y₀),
          ENNReal.ofReal ‖discreteCauchyKernel N (x - y) - discreteCauchyKernel N (x - y₀)‖ :=
        Finset.sum_le_sum fun x _ ↦ by
          rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
          rw [show discreteCauchyKernelOp N E x y - discreteCauchyKernelOp N E x y₀ =
              (discreteCauchyKernel N (x - y) - discreteCauchyKernel N (x - y₀)) •
                ContinuousLinearMap.id ℂ E by
              rw [discreteCauchyKernelOp_def, discreteCauchyKernelOp_def, sub_smul], norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
    _ = ENNReal.ofReal
          (∑ x ∈ Finset.univ.filter (fun x : ZMod N ↦ 2 * r ≤ circDist N x y₀),
            ‖discreteCauchyKernel N (x - y) - discreteCauchyKernel N (x - y₀)‖) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _).symm
    _ ≤ ENNReal.ofReal (Real.pi / 4) := ENNReal.ofReal_le_ofReal <| by
        rw [show ∑ x ∈ Finset.univ.filter (fun x : ZMod N ↦ 2 * r ≤ circDist N x y₀),
              ‖discreteCauchyKernel N (x - y) - discreteCauchyKernel N (x - y₀)‖ =
            ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * r ≤ circDist N u 0),
              ‖discreteCauchyKernel N (u - (y - y₀)) - discreteCauchyKernel N u‖ from
          Finset.sum_nbij (fun x ↦ x - y₀)
            (fun x hx ↦ by simpa [circDist_eq_natCast] using hx)
            (fun _ _ _ _ h ↦ sub_left_injective h)
            (fun u hu ↦ ⟨u + y₀, by simpa [circDist_eq_natCast] using hu, by ring⟩)
            (fun x _ ↦ by rw [show x - y₀ - (y - y₀) = x - y by ring])]
        exact sum_norm_discreteCauchyKernel_sub_le hr (by simpa [circDist_eq_natCast] using hy)

end DiscreteCauchyOperator

/-! ### 6. Fourier Interval Projection and Exact Cauchy Identity -/

section IntervalProjection

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Fourier multiplier projection onto frequencies `k : ZMod N` with `a ≤ k.val ≤ b`. -/
noncomputable def intervalProj (N a b : ℕ) [NeZero N] (f : ZMod N → E) : ZMod N → E :=
  𝓕⁻ (fun k : ZMod N ↦ if a ≤ k.val ∧ k.val ≤ b then 𝓕 f k else 0)

/-- Definitional formula for `ZMod.intervalProj`. -/
theorem intervalProj_def (N a b : ℕ) [NeZero N] (f : ZMod N → E) :
    intervalProj N a b f =
      𝓕⁻ (fun k : ZMod N ↦ if a ≤ k.val ∧ k.val ≤ b then 𝓕 f k else 0) := by rfl

variable {N : ℕ} [NeZero N]

@[simp, grind =] theorem dft_intervalProj_apply (a b : ℕ) (f : ZMod N → E) (k : ZMod N) :
    𝓕 (intervalProj N a b f) k = if a ≤ k.val ∧ k.val ≤ b then 𝓕 f k else 0 := by
  rw [intervalProj_def, dft.apply_symm_apply]

private lemma val_sub_natCast_eq_ite {m : ℕ} (hm : m ≤ N) (k : ZMod N) :
    ((k - (m : ZMod N)).val : ℂ) =
      if m ≤ k.val then (k.val : ℂ) - (m : ℂ) else (k.val : ℂ) + (N : ℂ) - (m : ℂ) := by
  have hklt : k.val < N := k.val_lt
  by_cases hN : m = N
  · subst hN; simp only [ZMod.natCast_self, sub_zero, not_le.mpr hklt, ↓reduceIte]; ring
  · have hadd := ZMod.val_add (k - (m : ZMod N)) (m : ZMod N)
    rw [sub_add_cancel, ZMod.val_natCast_of_lt (by omega : m < N)] at hadd
    have hlt := (k - (m : ZMod N)).val_lt
    have hcases : (k - (m : ZMod N)).val + m = k.val ∨ (k - (m : ZMod N)).val + m = k.val + N := by
      by_cases hs : (k - (m : ZMod N)).val + m < N
      · left; rw [Nat.mod_eq_of_lt hs] at hadd; exact hadd.symm
      · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
    split_ifs with h
    · rw [show (k - (m : ZMod N)).val = k.val - m by omega, Nat.cast_sub h]
    · rw [show (k - (m : ZMod N)).val = k.val + N - m by omega, Nat.cast_sub (by omega),
        Nat.cast_add]

/-- Pointwise multiplier identity for modulated discrete Cauchy operators:
for `0 ≤ a ≤ b < N`, `1_{[a, b]}(k) = (b - a + 1)/N + 𝓕(K)(k - a) - 𝓕(K)(k - (b + 1))`. -/
theorem intervalIndicator_eq_cauchy_diff {a b : ℕ} (hab : a ≤ b) (hb : b < N) (k : ZMod N) :
    (if a ≤ k.val ∧ k.val ≤ b then (1 : ℂ) else 0) =
      (((b - a + 1 : ℕ) : ℂ) / (N : ℂ)) +
        (𝓕 (discreteCauchyKernel N) (k - (a : ZMod N)) -
          𝓕 (discreteCauchyKernel N) (k - ((b + 1 : ℕ) : ZMod N))) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hba : ((b - a + 1 : ℕ) : ℂ) = (b : ℂ) - (a : ℂ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hab, Nat.cast_one]
  rw [dft_discreteCauchyKernel, dft_discreteCauchyKernel,
    val_sub_natCast_eq_ite (by omega) k, val_sub_natCast_eq_ite (by omega) k, hba]
  split_ifs with h1 h2 h3 h4 h5 <;> push_cast <;> first | omega | (field_simp [hN0]; ring)

/-- Exact interval projection identity on `ZMod N → E`:
for `0 ≤ a ≤ b < N`,
`intervalProj N a b f = ((b - a + 1) / N) • f + (M_a C_N M_{-a} f - M_{b+1} C_N M_{-(b+1)} f)`. -/
theorem intervalProj_eq_smul_add_sub_cauchy {a b : ℕ} (hab : a ≤ b) (hb : b < N)
    (f : ZMod N → E) :
    intervalProj N a b f =
      (((b - a + 1 : ℕ) : ℂ) / (N : ℂ)) • f +
        (freqModulate (a : ZMod N)
          (cyclicConvVec (discreteCauchyKernel N) (freqModulate (-(a : ZMod N)) f)) -
        freqModulate ((b + 1 : ℕ) : ZMod N)
          (cyclicConvVec (discreteCauchyKernel N) (freqModulate (-((b + 1 : ℕ) : ZMod N)) f))) := by
  apply dft.injective; ext k
  rw [dft_intervalProj_apply, map_add, Pi.add_apply, map_sub, Pi.sub_apply, dft.map_smul,
    Pi.smul_apply]
  have hmod : ∀ (m : ZMod N),
      𝓕 (freqModulate m (cyclicConvVec (discreteCauchyKernel N) (freqModulate (-m) f))) k =
      𝓕 (discreteCauchyKernel N) (k - m) • 𝓕 f k := fun m ↦ by
    rw [dft_freqModulate, cyclicTranslate_apply, dft_cyclicConvVec, dft_freqModulate,
      cyclicTranslate_apply, sub_neg_eq_add, sub_add_cancel]
  rw [hmod (a : ZMod N), hmod ((b + 1 : ℕ) : ZMod N),
    show (if a ≤ k.val ∧ k.val ≤ b then 𝓕 f k else (0 : E)) =
      (if a ≤ k.val ∧ k.val ≤ b then (1 : ℂ) else 0) • 𝓕 f k by split_ifs <;> simp,
    intervalIndicator_eq_cauchy_diff hab hb k, add_smul, sub_smul]

end IntervalProjection

end ZMod
