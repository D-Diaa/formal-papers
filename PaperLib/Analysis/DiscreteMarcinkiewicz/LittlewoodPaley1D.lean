module

public import PaperLib.Analysis.DiscreteMarcinkiewicz.DlvpKernel

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# 1D Smooth Littlewood–Paley Square-Function Inequalities on `ZMod N`

Establishes the uniform Hilbert-space-valued (and scalar) 1D smooth Littlewood–Paley square-function
inequalities on $\mathbb{Z}/N\mathbb{Z}$ (`ZMod N`, `[NeZero N]`) for all $1 < p < \infty$, with
explicit universal constants independent of the modulus $N \ge 1$ and the complex Hilbert space $E$:

* Applying `ZMod.lpSumNorm_le_of_quasiHormander` to the low-block vector operator
  `ZMod.dlvpLowCLM` (`j : Fin J`) via the dyadic Fejér Hörmander bound
  `ZMod.sum_dyadic_fejerKernelReal_sub_le` and Young's inequality to the top block
  `j = Fin.last J` ($\|\psi_J\|_1 \le 4$) yields the upper square-function bound
  `ZMod.littlewoodPaley_upper_bound`.
* Hilbert-space duality via the adjacent reproducing family `ZMod.dlvpReprodKernel` yields the
  reverse inequality `ZMod.littlewoodPaley_lower_bound`.

## Main declarations

* `ZMod.dlvpHormanderConst`, `ZMod.DlvpLowFiber`, `ZMod.dlvpLowApply`, `ZMod.dlvpLowCLM`,
  `ZMod.dlvpLowKernelOp`, `ZMod.dlvpLowAdjKernelOp`, `ZMod.opNorm_dlvpLowCLM_le`,
  `ZMod.hasOffSupportKernel_dlvpLowCLM`, `ZMod.hasOffSupportKernel_adjoint_dlvpLowCLM`,
  `ZMod.satisfiesQuasiHormander_dlvpLowCLM`, `ZMod.satisfiesQuasiHormander_adjoint_dlvpLowCLM`:
  vector-valued low-block operator and Hörmander estimates for both $T$ and $T^*$.
* `ZMod.lpUpperConst`, `ZMod.littlewoodPaley_upper_bound`, `ZMod.littlewoodPaley_lower_bound`:
  uniform two-sided 1D smooth Littlewood–Paley inequalities for all $1 < p < \infty$.
-/

public section

open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace ZMod
open PaperLib.CoifmanWeiss MeasureTheory

namespace ZMod

private lemma cs_sum_mul_le_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
  have ha : 0 ≤ ∑ i ∈ s, (a i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ ∑ i ∈ s, (b i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_mul ha]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s a b)

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) a
  simpa [Finset.sum_const, nsmul_eq_mul] using h


/-! ### 1. Vector-Valued Low-Block Operator and Uniform Hörmander Estimate -/

section DlvpOperator

/-- Universal Hörmander constant for the low de la Vallée Poussin blocks:
`12 * (fejerHormanderLowConst + 5 / 4)`. -/
noncomputable def dlvpHormanderConst : ℝ := 12 * (fejerHormanderLowConst + 5 / 4)

/-- Definitional formula for `ZMod.dlvpHormanderConst`. -/
theorem dlvpHormanderConst_def :
    dlvpHormanderConst = 12 * (fejerHormanderLowConst + 5 / 4) := by rfl

theorem dlvpHormanderConst_nonneg : 0 ≤ dlvpHormanderConst := by
  rw [dlvpHormanderConst_def, fejerHormanderLowConst_def]; positivity

private lemma dlvpLow_hormander_sum {N : ℕ} [NeZero N] {m : ZMod N} {r : ℝ} (hr : 0 < r)
    (hm : circDist N m 0 < r) :
    ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * r ≤ circDist N u 0),
      Real.sqrt (∑ j : Fin (dlvpScaleCount N),
        ‖dlvpKernel N j.castSucc (u - m) - dlvpKernel N j.castSucc u‖ ^ 2) ≤
      dlvpHormanderConst := by
  set J := dlvpScaleCount N
  set S := Finset.univ.filter (fun u : ZMod N ↦ 2 * r ≤ circDist N u 0)
  have hsqrt_le : ∀ u : ZMod N,
      Real.sqrt (∑ j : Fin J,
        ‖dlvpKernel N j.castSucc (u - m) - dlvpKernel N j.castSucc u‖ ^ 2) ≤
      ∑ j : Fin J, ‖dlvpKernel N j.castSucc (u - m) - dlvpKernel N j.castSucc u‖ := fun u ↦ by
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
    have hsq : ∀ (t : Finset (Fin J)) (a : Fin J → ℝ), (∀ i ∈ t, 0 ≤ a i) →
        ∑ i ∈ t, (a i) ^ 2 ≤ (∑ i ∈ t, a i) ^ 2 := fun t a ha ↦ by
      classical
      induction t using Finset.induction with
      | empty => simp
      | insert b s hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb, add_sq]
        have h1 : 0 ≤ a b := ha b (Finset.mem_insert_self _ _)
        have h2 : 0 ≤ ∑ i ∈ s, a i :=
          Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
        have h3 := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
        nlinarith
    exact hsq Finset.univ (fun j : Fin J ↦
      ‖dlvpKernel N j.castSucc (u - m) - dlvpKernel N j.castSucc u‖) fun _ _ ↦ norm_nonneg _
  let hF : ℕ → ZMod N → ℝ := fun k u ↦
    |fejerKernelReal N (2 ^ k) (u - m) - fejerKernelReal N (2 ^ k) u|
  have hdiff_F : ∀ (k : ℕ) (u : ZMod N),
      ‖fejerKernel N (2 ^ k) (u - m) - fejerKernel N (2 ^ k) u‖ = hF k u := fun k u ↦ by
    dsimp [hF]
    rw [fejerKernel_apply, fejerKernel_apply, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have hblock : ∀ (j : Fin J) (u : ZMod N),
      ‖dlvpKernel N j.castSucc (u - m) - dlvpKernel N j.castSucc u‖ ≤
        if j.val = 0 then 2 * hF 1 u + hF 0 u
        else 2 * hF (j.val + 1) u + 3 * hF j.val u + hF (j.val - 1) u := fun j u ↦ by
    have hne : j.val ≠ dlvpScaleCount N := Nat.ne_of_lt j.isLt
    rw [dlvpKernel_def, dlvpKernel_def]
    simp only [Fin.val_castSucc, hne, ↓reduceIte]
    split_ifs with hj0
    · rw [dlvpPartial_def, dlvpPartial_def]
      have hrew : (2 * fejerKernel N (2 ^ 1) (u - m) - fejerKernel N (2 ^ 0) (u - m)) -
          (2 * fejerKernel N (2 ^ 1) u - fejerKernel N (2 ^ 0) u) =
          2 * (fejerKernel N (2 ^ 1) (u - m) - fejerKernel N (2 ^ 1) u) -
            (fejerKernel N (2 ^ 0) (u - m) - fejerKernel N (2 ^ 0) u) := by ring
      rw [hrew]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hdiff_F 1 u, hdiff_F 0 u]
    · rw [dlvpPartial_def, dlvpPartial_def, dlvpPartial_def, dlvpPartial_def]
      have hj1 : j.val - 1 + 1 = j.val := by omega
      have hrew :
          ((2 * fejerKernel N (2 ^ (j.val + 1)) (u - m) - fejerKernel N (2 ^ j.val) (u - m)) -
            (2 * fejerKernel N (2 ^ (j.val - 1 + 1)) (u - m) -
              fejerKernel N (2 ^ (j.val - 1)) (u - m))) -
          ((2 * fejerKernel N (2 ^ (j.val + 1)) u - fejerKernel N (2 ^ j.val) u) -
            (2 * fejerKernel N (2 ^ (j.val - 1 + 1)) u -
              fejerKernel N (2 ^ (j.val - 1)) u)) =
          2 * (fejerKernel N (2 ^ (j.val + 1)) (u - m) - fejerKernel N (2 ^ (j.val + 1)) u) -
          3 * (fejerKernel N (2 ^ j.val) (u - m) - fejerKernel N (2 ^ j.val) u) +
          (fejerKernel N (2 ^ (j.val - 1)) (u - m) - fejerKernel N (2 ^ (j.val - 1)) u) := by
        rw [hj1]; ring
      rw [hrew]
      refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, show ‖(3 : ℂ)‖ = 3 by norm_num,
        hdiff_F (j.val + 1) u, hdiff_F j.val u, hdiff_F (j.val - 1) u]
  have hsum_u : ∀ u : ZMod N,
      ∑ j : Fin J, ‖dlvpKernel N j.castSucc (u - m) - dlvpKernel N j.castSucc u‖ ≤
        6 * ∑ k ∈ Finset.range (J + 1), hF k u := fun u ↦ by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hblock j u
    have hF_nn : ∀ k, 0 ≤ hF k u := fun _ ↦ abs_nonneg _
    have hsplit : ∀ (j : Fin J),
        (if j.val = 0 then 2 * hF 1 u + hF 0 u
          else 2 * hF (j.val + 1) u + 3 * hF j.val u + hF (j.val - 1) u) ≤
        2 * hF (j.val + 1) u + 3 * hF j.val u +
          (if 1 ≤ j.val then hF (j.val - 1) u else 0) := fun j ↦ by
      split_ifs with h0 h1
      · omega
      · rw [h0]; simp only [zero_add]; linarith [hF_nn 0, hF_nn 1]
      · exact le_rfl
      · omega
    have hs1 : ∑ j : Fin J, hF (j.val + 1) u ≤ ∑ k ∈ Finset.range (J + 1), hF k u := by
      have himg : ∑ j : Fin J, hF (j.val + 1) u =
          ∑ k ∈ (Finset.univ : Finset (Fin J)).image (fun j : Fin J ↦ j.val + 1), hF k u :=
        (Finset.sum_image (f := fun k ↦ hF k u) (g := fun j : Fin J ↦ j.val + 1)
          fun a _ b _ h ↦ Fin.ext (by dsimp only at h; omega)).symm
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
        exact Finset.mem_range.mpr (by omega)) (fun _ _ _ ↦ hF_nn _)
    have hs2 : ∑ j : Fin J, hF j.val u ≤ ∑ k ∈ Finset.range (J + 1), hF k u := by
      have himg : ∑ j : Fin J, hF j.val u =
          ∑ k ∈ (Finset.univ : Finset (Fin J)).image Fin.val, hF k u :=
        (Finset.sum_image (f := fun k ↦ hF k u) (g := (Fin.val : Fin J → ℕ))
          fun a _ b _ h ↦ Fin.ext h).symm
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
        exact Finset.mem_range.mpr (by omega)) (fun _ _ _ ↦ hF_nn _)
    have hs3 : ∑ j : Fin J, (if 1 ≤ j.val then hF (j.val - 1) u else 0) ≤
        ∑ k ∈ Finset.range (J + 1), hF k u := by
      rw [← Finset.sum_filter]
      have himg : ∑ j ∈ Finset.univ.filter (fun j : Fin J ↦ 1 ≤ j.val), hF (j.val - 1) u =
          ∑ k ∈ (Finset.univ.filter (fun j : Fin J ↦ 1 ≤ j.val)).image
            (fun j : Fin J ↦ j.val - 1), hF k u :=
        (Finset.sum_image (f := fun k ↦ hF k u) (g := fun j : Fin J ↦ j.val - 1)
          fun a ha b hb h ↦ by
            dsimp only at h
            rw [Finset.mem_coe, Finset.mem_filter] at ha hb
            exact Fin.ext (by omega)).symm
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
        exact Finset.mem_range.mpr (by omega)) (fun _ _ _ ↦ hF_nn _)
    refine h1.trans ((Finset.sum_le_sum fun j _ ↦ hsplit j).trans ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  calc ∑ u ∈ S, Real.sqrt (∑ j : Fin J,
        ‖dlvpKernel N j.castSucc (u - m) - dlvpKernel N j.castSucc u‖ ^ 2)
    _ ≤ ∑ u ∈ S, 6 * ∑ k ∈ Finset.range (J + 1), hF k u :=
        Finset.sum_le_sum fun u _ ↦ (hsqrt_le u).trans (hsum_u u)
    _ = 6 * ∑ k ∈ Finset.range (J + 1), ∑ u ∈ S, hF k u := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 6 * (2 * (fejerHormanderLowConst + 5 / 4)) :=
        mul_le_mul_of_nonneg_left (sum_dyadic_fejerKernelReal_sub_le (J + 1) hr hm) (by norm_num)
    _ = dlvpHormanderConst := by rw [dlvpHormanderConst_def]; ring

/-- Target fiber space `PiLp 2 (fun _ : Fin (dlvpScaleCount N) ↦ E)` for the low blocks. -/
abbrev DlvpLowFiber (N : ℕ) (E : Type*) := PiLp 2 (fun _ : Fin (dlvpScaleCount N) ↦ E)

/-- Pointwise action of the low de la Vallée Poussin blocks on `f : ZMod N → E`. -/
noncomputable def dlvpLowApply (N : ℕ) [NeZero N] {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (f : ZMod N → E) (x : ZMod N) : DlvpLowFiber N E :=
  WithLp.toLp 2 fun j : Fin (dlvpScaleCount N) ↦ cyclicConvVec (dlvpKernel N j.castSucc) f x

/-- Definitional formula for `ZMod.dlvpLowApply`. -/
theorem dlvpLowApply_def (N : ℕ) [NeZero N] {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (f : ZMod N → E) (x : ZMod N) :
    dlvpLowApply N f x =
      WithLp.toLp 2 fun j : Fin (dlvpScaleCount N) ↦
        cyclicConvVec (dlvpKernel N j.castSucc) f x := by rfl

/-- Low-block column operator on
`Lp E 2 Measure.count →L[ℂ] Lp (DlvpLowFiber N E) 2 Measure.count`. -/
noncomputable def dlvpLowCLM (N : ℕ) [NeZero N] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Lp E 2 (Measure.count : Measure (ZMod N)) →L[ℂ]
      Lp (DlvpLowFiber N E) 2 (Measure.count : Measure (ZMod N)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_count (dlvpLowApply N f) 2).toLp (dlvpLowApply N f)
      map_add' := fun f g ↦ Lp.ext <| Measure.ae_count_iff.mpr fun x ↦ by
        have hadd := Measure.ae_count_iff.mp (Lp.coeFn_add f g)
        rw [Measure.ae_count_iff.mp (memLp_count (dlvpLowApply N (f + g)) 2).coeFn_toLp x,
          Measure.ae_count_iff.mp (Lp.coeFn_add _ _) x, Pi.add_apply,
          Measure.ae_count_iff.mp (memLp_count (dlvpLowApply N f) 2).coeFn_toLp x,
          Measure.ae_count_iff.mp (memLp_count (dlvpLowApply N g) 2).coeFn_toLp x]
        ext j
        change cyclicConvVec (dlvpKernel N j.castSucc) (f + g) x =
          cyclicConvVec (dlvpKernel N j.castSucc) f x + cyclicConvVec (dlvpKernel N j.castSucc) g x
        simp only [cyclicConvVec_apply, hadd, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ Lp.ext <| Measure.ae_count_iff.mpr fun x ↦ by
        have hsm := Measure.ae_count_iff.mp (Lp.coeFn_smul c f)
        rw [RingHom.id_apply,
          Measure.ae_count_iff.mp (memLp_count (dlvpLowApply N (c • f)) 2).coeFn_toLp x,
          Measure.ae_count_iff.mp (Lp.coeFn_smul c _) x, Pi.smul_apply,
          Measure.ae_count_iff.mp (memLp_count (dlvpLowApply N f) 2).coeFn_toLp x]
        ext j
        change cyclicConvVec (dlvpKernel N j.castSucc) (c • f) x =
          c • cyclicConvVec (dlvpKernel N j.castSucc) f x
        simp only [cyclicConvVec_apply, hsm, Pi.smul_apply, smul_comm c, Finset.smul_sum] }
    1
    (fun f ↦ by
      rw [one_mul]
      have hsq : ‖(memLp_count (dlvpLowApply N f) 2).toLp (dlvpLowApply N f)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [lpTwo_norm_sq_eq_sum, lpTwo_norm_sq_eq_sum]
        have hcoe := Measure.ae_count_iff.mp (memLp_count (dlvpLowApply N f) 2).coeFn_toLp
        simp only [hcoe, dlvpLowApply_def]
        have hnorm : ∀ x : ZMod N,
            ‖(WithLp.toLp 2 (fun j : Fin (dlvpScaleCount N) ↦
                cyclicConvVec (dlvpKernel N j.castSucc) f x) : DlvpLowFiber N E)‖ ^ 2 =
            ∑ j : Fin (dlvpScaleCount N), ‖cyclicConvVec (dlvpKernel N j.castSucc) f x‖ ^ 2 :=
          fun x ↦ PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin (dlvpScaleCount N) ↦ E) _
        simp_rw [hnorm]
        rw [Finset.sum_comm]
        have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
        have hpl : (N : ℝ) * ∑ j : Fin (dlvpScaleCount N),
            ∑ x : ZMod N, ‖cyclicConvVec (dlvpKernel N j.castSucc) f x‖ ^ 2 ≤
            (N : ℝ) * ∑ x : ZMod N, ‖f x‖ ^ 2 := by
          rw [Finset.mul_sum]
          have h1 : ∀ j : Fin (dlvpScaleCount N),
              (N : ℝ) * ∑ x : ZMod N, ‖cyclicConvVec (dlvpKernel N j.castSucc) f x‖ ^ 2 =
              ∑ k : ZMod N, ‖𝓕 (dlvpKernel N j.castSucc) k‖ ^ 2 * ‖𝓕 f k‖ ^ 2 := fun j ↦ by
            rw [← sum_norm_dft_sq_eq]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [dft_cyclicConvVec, norm_smul, mul_pow]
          simp_rw [h1]
          rw [Finset.sum_comm, ← sum_norm_dft_sq_eq]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← Finset.sum_mul]
          refine mul_le_of_le_one_left (sq_nonneg _) ?_
          have hsub : ∑ j : Fin (dlvpScaleCount N), ‖𝓕 (dlvpKernel N j.castSucc) k‖ ^ 2 ≤
              ∑ j : Fin (dlvpScaleCount N + 1), ‖𝓕 (dlvpKernel N j) k‖ ^ 2 := by
            rw [Fin.sum_univ_castSucc]
            linarith [sq_nonneg ‖𝓕 (dlvpKernel N (Fin.last (dlvpScaleCount N))) k‖]
          exact hsub.trans (sum_norm_dft_dlvpKernel_sq_le_one k)
        nlinarith
      exact le_of_sq_le_sq hsq (norm_nonneg f))

/-- Operator-valued kernel of `dlvpLowCLM N E`. -/
noncomputable def dlvpLowKernelOp (N : ℕ) [NeZero N] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : ZMod N) :
    E →L[ℂ] DlvpLowFiber N E :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun j : Fin (dlvpScaleCount N) ↦
        dlvpKernel N j.castSucc (x - y) • v
      map_add' := fun u v ↦ by
        ext j
        change dlvpKernel N j.castSucc (x - y) • (u + v) =
          dlvpKernel N j.castSucc (x - y) • u + dlvpKernel N j.castSucc (x - y) • v
        exact smul_add ..
      map_smul' := fun c v ↦ by
        ext j
        change dlvpKernel N j.castSucc (x - y) • (c • v) =
          c • (dlvpKernel N j.castSucc (x - y) • v)
        exact smul_comm .. }
    (Real.sqrt (∑ j : Fin (dlvpScaleCount N), ‖dlvpKernel N j.castSucc (x - y)‖ ^ 2))
    (fun v ↦ by
      change ‖(WithLp.toLp 2 fun j : Fin (dlvpScaleCount N) ↦
          dlvpKernel N j.castSucc (x - y) • v : DlvpLowFiber N E)‖ ≤ _
      have hsq : ‖(WithLp.toLp 2 fun j : Fin (dlvpScaleCount N) ↦
          dlvpKernel N j.castSucc (x - y) • v : DlvpLowFiber N E)‖ ^ 2 =
          (∑ j : Fin (dlvpScaleCount N), ‖dlvpKernel N j.castSucc (x - y)‖ ^ 2) * ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin (dlvpScaleCount N) ↦ E), Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [norm_smul, mul_pow]
      have hnn : 0 ≤ ∑ j : Fin (dlvpScaleCount N), ‖dlvpKernel N j.castSucc (x - y)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact le_of_sq_le_sq (by rw [hsq, mul_pow, Real.sq_sqrt hnn]) (by positivity))

/-- Operator-valued kernel of `ContinuousLinearMap.adjoint (dlvpLowCLM N E)`. -/
noncomputable def dlvpLowAdjKernelOp (N : ℕ) [NeZero N] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : ZMod N) :
    DlvpLowFiber N E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ∑ j : Fin (dlvpScaleCount N),
        dlvpKernel N j.castSucc (x - y) • w.ofLp j
      map_add' := fun u v ↦ by simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by simp [smul_comm c, Finset.smul_sum] }
    (Real.sqrt (∑ j : Fin (dlvpScaleCount N), ‖dlvpKernel N j.castSucc (x - y)‖ ^ 2))
    (fun w ↦ by
      have h1 : ‖∑ j : Fin (dlvpScaleCount N), dlvpKernel N j.castSucc (x - y) • w.ofLp j‖ ≤
          ∑ j : Fin (dlvpScaleCount N), ‖dlvpKernel N j.castSucc (x - y)‖ * ‖w.ofLp j‖ :=
        (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_smul])
      have hcs := cs_sum_mul_le_sqrt (Finset.univ : Finset (Fin (dlvpScaleCount N)))
        (fun j ↦ ‖dlvpKernel N j.castSucc (x - y)‖) (fun j ↦ ‖w.ofLp j‖)
      have hw : Real.sqrt (∑ j : Fin (dlvpScaleCount N), ‖w.ofLp j‖ ^ 2) = ‖w‖ :=
        (PiLp.norm_eq_of_L2 w).symm
      exact h1.trans (hcs.trans_eq (by rw [hw])))

section
variable {N : ℕ} [NeZero N]

@[simp, grind =]
theorem dlvpLowCLM_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : Lp E 2 Measure.count) (x : ZMod N) :
    (dlvpLowCLM N E f) x = dlvpLowApply N f x :=
  Measure.ae_count_iff.mp (memLp_count (dlvpLowApply N f) 2).coeFn_toLp x

/-- Uniform $L^2$ operator norm bound `‖dlvpLowCLM N E‖ ≤ 1`. -/
theorem opNorm_dlvpLowCLM_le (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ‖dlvpLowCLM N E‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp, grind =]
theorem dlvpLowKernelOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : ZMod N) (v : E) :
    dlvpLowKernelOp N E x y v =
      WithLp.toLp 2 fun j : Fin (dlvpScaleCount N) ↦ dlvpKernel N j.castSucc (x - y) • v := by rfl

@[simp, grind =]
theorem dlvpLowAdjKernelOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : ZMod N) (w : DlvpLowFiber N E) :
    dlvpLowAdjKernelOp N E x y w =
      ∑ j : Fin (dlvpScaleCount N), dlvpKernel N j.castSucc (x - y) • w.ofLp j := by rfl

private lemma adjoint_dlvpLowCLM_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (g : Lp (DlvpLowFiber N E) 2 Measure.count) (x : ZMod N) :
    (ContinuousLinearMap.adjoint (dlvpLowCLM N E) g) x =
      ∑ y : ZMod N, dlvpLowAdjKernelOp N E x y (g y) := by
  let h : ZMod N → E := fun z ↦ ∑ y : ZMod N, dlvpLowAdjKernelOp N E z y (g y)
  have heq : ContinuousLinearMap.adjoint (dlvpLowCLM N E) g = (memLp_count h 2).toLp h := by
    refine ext_inner_left ℂ fun f ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, lpTwo_inner_eq_sum, lpTwo_inner_eq_sum]
    have hcoe := Measure.ae_count_iff.mp (memLp_count h 2).coeFn_toLp
    simp only [hcoe, dlvpLowCLM_apply, dlvpLowApply_def]
    have hL : ∑ y : ZMod N, ⟪(WithLp.toLp 2 (fun j : Fin (dlvpScaleCount N) ↦
          cyclicConvVec (dlvpKernel N j.castSucc) f y) : DlvpLowFiber N E), g y⟫_ℂ =
        ∑ y : ZMod N, ∑ j : Fin (dlvpScaleCount N), ∑ z : ZMod N,
          star (dlvpKernel N j.castSucc (y - z)) * ⟪f z, (g y).ofLp j⟫_ℂ := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [cyclicConvVec_apply, sum_inner, inner_smul_left, Complex.star_def]
    have hR : ∑ z : ZMod N, ⟪f z, h z⟫_ℂ =
        ∑ z : ZMod N, ∑ y : ZMod N, ∑ j : Fin (dlvpScaleCount N),
          dlvpKernel N j.castSucc (z - y) * ⟪f z, (g y).ofLp j⟫_ℂ := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [h, dlvpLowAdjKernelOp_apply, inner_sum, inner_smul_right]
    rw [hL, hR]
    calc ∑ y : ZMod N, ∑ j : Fin (dlvpScaleCount N), ∑ z : ZMod N,
          star (dlvpKernel N j.castSucc (y - z)) * ⟪f z, (g y).ofLp j⟫_ℂ
      _ = ∑ y : ZMod N, ∑ z : ZMod N, ∑ j : Fin (dlvpScaleCount N),
            star (dlvpKernel N j.castSucc (y - z)) * ⟪f z, (g y).ofLp j⟫_ℂ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ z : ZMod N, ∑ y : ZMod N, ∑ j : Fin (dlvpScaleCount N),
            star (dlvpKernel N j.castSucc (y - z)) * ⟪f z, (g y).ofLp j⟫_ℂ := Finset.sum_comm
      _ = ∑ z : ZMod N, ∑ y : ZMod N, ∑ j : Fin (dlvpScaleCount N),
            dlvpKernel N j.castSucc (z - y) * ⟪f z, (g y).ofLp j⟫_ℂ :=
          Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦
            Finset.sum_congr rfl fun j _ ↦ by rw [← neg_sub z y, dlvpKernel_conj_neg]
  rw [heq, Measure.ae_count_iff.mp (memLp_count h 2).coeFn_toLp x]

/-- `dlvpLowCLM N E` has off-support kernel `dlvpLowKernelOp N E` at `α = 2`. -/
theorem hasOffSupportKernel_dlvpLowCLM (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    HasOffSupportKernel (circDist N) Measure.count 2
      (dlvpLowCLM N E) (dlvpLowKernelOp N E) := by
  intro f _ hf2 _ _ _ _
  refine Filter.Eventually.of_forall fun x _ ↦ ⟨Integrable.of_finite .., ?_⟩
  rw [dlvpLowCLM_apply, dlvpLowApply_def, integral_countable (Integrable.of_finite ..)]
  simp only [count_real_singleton, one_smul, tsum_fintype]
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  change cyclicConvVec (dlvpKernel N j.castSucc) (hf2.toLp f) x =
    ∑ y : ZMod N, (dlvpLowKernelOp N E x y (f y)).ofLp j
  rw [cyclicConvVec_apply]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [Measure.ae_count_iff.mp hf2.coeFn_toLp y]; rfl

/-- `ContinuousLinearMap.adjoint (dlvpLowCLM N E)` has off-support kernel
`dlvpLowAdjKernelOp N E` at `α = 2`. -/
theorem hasOffSupportKernel_adjoint_dlvpLowCLM (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    HasOffSupportKernel (circDist N) Measure.count 2
      (ContinuousLinearMap.adjoint (dlvpLowCLM N E)) (dlvpLowAdjKernelOp N E) := by
  intro g _ hg2 _ _ _ _
  refine Filter.Eventually.of_forall fun x _ ↦ ⟨Integrable.of_finite .., ?_⟩
  rw [adjoint_dlvpLowCLM_apply, integral_countable (Integrable.of_finite ..)]
  simp only [count_real_singleton, one_smul, tsum_fintype]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [Measure.ae_count_iff.mp hg2.coeFn_toLp y]

private lemma opNorm_dlvpLowKernelOp_sub_le (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y y₀ : ZMod N) :
    ‖dlvpLowKernelOp N E x y - dlvpLowKernelOp N E x y₀‖ ≤
      Real.sqrt (∑ j : Fin (dlvpScaleCount N),
        ‖dlvpKernel N j.castSucc (x - y) - dlvpKernel N j.castSucc (x - y₀)‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hsq : ‖(dlvpLowKernelOp N E x y - dlvpLowKernelOp N E x y₀) v‖ ^ 2 =
      (∑ j : Fin (dlvpScaleCount N),
        ‖dlvpKernel N j.castSucc (x - y) - dlvpKernel N j.castSucc (x - y₀)‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [sub_apply, PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin (dlvpScaleCount N) ↦ E), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [PiLp.sub_apply, dlvpLowKernelOp_apply, dlvpLowKernelOp_apply]
      change ‖dlvpKernel N j.castSucc (x - y) • v - dlvpKernel N j.castSucc (x - y₀) • v‖ ^ 2 = _
      rw [← sub_smul, norm_smul, mul_pow]
  have hnn : 0 ≤ ∑ j : Fin (dlvpScaleCount N),
      ‖dlvpKernel N j.castSucc (x - y) - dlvpKernel N j.castSucc (x - y₀)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact le_of_sq_le_sq (by rw [hsq, mul_pow, Real.sq_sqrt hnn]) (by positivity)

private lemma opNorm_dlvpLowAdjKernelOp_sub_le (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y y₀ : ZMod N) :
    ‖dlvpLowAdjKernelOp N E x y - dlvpLowAdjKernelOp N E x y₀‖ ≤
      Real.sqrt (∑ j : Fin (dlvpScaleCount N),
        ‖dlvpKernel N j.castSucc (x - y) - dlvpKernel N j.castSucc (x - y₀)‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
  have hsub : (dlvpLowAdjKernelOp N E x y - dlvpLowAdjKernelOp N E x y₀) w =
      ∑ j : Fin (dlvpScaleCount N),
        (dlvpKernel N j.castSucc (x - y) - dlvpKernel N j.castSucc (x - y₀)) • w.ofLp j := by
    rw [sub_apply, dlvpLowAdjKernelOp_apply, dlvpLowAdjKernelOp_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (sub_smul ..).symm
  rw [hsub]
  have h1 : ‖∑ j : Fin (dlvpScaleCount N),
      (dlvpKernel N j.castSucc (x - y) - dlvpKernel N j.castSucc (x - y₀)) • w.ofLp j‖ ≤
      ∑ j : Fin (dlvpScaleCount N),
        ‖dlvpKernel N j.castSucc (x - y) - dlvpKernel N j.castSucc (x - y₀)‖ * ‖w.ofLp j‖ :=
    (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_smul])
  have hcs := cs_sum_mul_le_sqrt (Finset.univ : Finset (Fin (dlvpScaleCount N)))
    (fun j ↦ ‖dlvpKernel N j.castSucc (x - y) - dlvpKernel N j.castSucc (x - y₀)‖)
    (fun j ↦ ‖w.ofLp j‖)
  exact h1.trans (hcs.trans_eq (by rw [(PiLp.norm_eq_of_L2 w).symm]))

private lemma satisfiesQuasiHormander_of_dlvp_bound {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup F'] [NormedSpace ℂ F']
    (K_op : ZMod N → ZMod N → E' →L[ℂ] F')
    (hb : ∀ x y y₀ : ZMod N, ‖K_op x y - K_op x y₀‖ ≤
      Real.sqrt (∑ j : Fin (dlvpScaleCount N),
        ‖dlvpKernel N j.castSucc (x - y) - dlvpKernel N j.castSucc (x - y₀)‖ ^ 2)) :
    SatisfiesQuasiHormander (circDist N) Measure.count 2 dlvpHormanderConst K_op := by
  refine ⟨by norm_num, dlvpHormanderConst_nonneg, fun y₀ ↦
    (Measurable.of_discrete (f := fun p : ZMod N × ZMod N ↦
      ‖K_op p.1 p.2 - K_op p.1 y₀‖ₑ)).aemeasurable, fun y₀ y r hr hy ↦ ?_⟩
  rw [← lintegral_indicator MeasurableSet.of_discrete, lintegral_count, tsum_fintype]
  have hind : ∑ x : ZMod N, ({x : ZMod N | 2 * r ≤ circDist N x y₀}).indicator
      (fun x ↦ ‖K_op x y - K_op x y₀‖ₑ) x =
      ∑ x ∈ Finset.univ.filter (fun x : ZMod N ↦ 2 * r ≤ circDist N x y₀),
        ‖K_op x y - K_op x y₀‖ₑ := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Set.indicator_apply]; rfl
  rw [hind]
  calc ∑ x ∈ Finset.univ.filter (fun x : ZMod N ↦ 2 * r ≤ circDist N x y₀),
        ‖K_op x y - K_op x y₀‖ₑ
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x : ZMod N ↦ 2 * r ≤ circDist N x y₀),
          ENNReal.ofReal (Real.sqrt (∑ j : Fin (dlvpScaleCount N),
            ‖dlvpKernel N j.castSucc (x - y) - dlvpKernel N j.castSucc (x - y₀)‖ ^ 2)) :=
        Finset.sum_le_sum fun x _ ↦ by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb x y y₀)
    _ = ENNReal.ofReal (∑ x ∈ Finset.univ.filter (fun x : ZMod N ↦ 2 * r ≤ circDist N x y₀),
          Real.sqrt (∑ j : Fin (dlvpScaleCount N),
            ‖dlvpKernel N j.castSucc (x - y) - dlvpKernel N j.castSucc (x - y₀)‖ ^ 2)) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _).symm
    _ ≤ ENNReal.ofReal dlvpHormanderConst := ENNReal.ofReal_le_ofReal <| by
        rw [show ∑ x ∈ Finset.univ.filter (fun x : ZMod N ↦ 2 * r ≤ circDist N x y₀),
              Real.sqrt (∑ j : Fin (dlvpScaleCount N),
                ‖dlvpKernel N j.castSucc (x - y) - dlvpKernel N j.castSucc (x - y₀)‖ ^ 2) =
            ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * r ≤ circDist N u 0),
              Real.sqrt (∑ j : Fin (dlvpScaleCount N),
                ‖dlvpKernel N j.castSucc (u - (y - y₀)) - dlvpKernel N j.castSucc u‖ ^ 2) from
          Finset.sum_nbij (fun x ↦ x - y₀)
            (fun x hx ↦ by simpa [circDist_eq_natCast] using hx)
            (fun _ _ _ _ h ↦ sub_left_injective h)
            (fun u hu ↦ ⟨u + y₀, by simpa [circDist_eq_natCast] using hu, by ring⟩)
            (fun x _ ↦ by
              congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
                rw [show x - y₀ - (y - y₀) = x - y by ring])]
        exact dlvpLow_hormander_sum hr (by simpa [circDist_eq_natCast] using hy)

/-- `dlvpLowKernelOp N E` satisfies `SatisfiesQuasiHormander` at `α = 2` with uniform constant
`dlvpHormanderConst`. -/
theorem satisfiesQuasiHormander_dlvpLowCLM (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    SatisfiesQuasiHormander (circDist N) Measure.count 2 dlvpHormanderConst
      (dlvpLowKernelOp N E) :=
  satisfiesQuasiHormander_of_dlvp_bound (dlvpLowKernelOp N E) (opNorm_dlvpLowKernelOp_sub_le E)

/-- `dlvpLowAdjKernelOp N E` satisfies `SatisfiesQuasiHormander` at `α = 2` with the exact same
uniform constant `dlvpHormanderConst`. -/
theorem satisfiesQuasiHormander_adjoint_dlvpLowCLM (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    SatisfiesQuasiHormander (circDist N) Measure.count 2 dlvpHormanderConst
      (dlvpLowAdjKernelOp N E) :=
  satisfiesQuasiHormander_of_dlvp_bound (dlvpLowAdjKernelOp N E)
    (opNorm_dlvpLowAdjKernelOp_sub_le E)

end
end DlvpOperator

/-! ### 2. Uniform Two-Sided 1D Smooth Littlewood–Paley Inequalities -/

section LittlewoodPaleyMain

/-- Explicit uniform 1D smooth Littlewood–Paley upper-bound constant (`1 < p < ∞`),
independent of `N ≥ 1` and Hilbert space `E`. -/
noncomputable def lpUpperConst (p : ℝ) : ℝ :=
  czZModConst 1 dlvpHormanderConst p + 4

/-- Definitional formula for `ZMod.lpUpperConst`. -/
theorem lpUpperConst_def (p : ℝ) :
    lpUpperConst p = czZModConst 1 dlvpHormanderConst p + 4 := by rfl

@[simp] theorem lpUpperConst_two : lpUpperConst 2 = 5 := by
  rw [lpUpperConst_def, czZModConst_two]; norm_num

theorem lpUpperConst_pos {p : ℝ} (hp : 1 < p) : 0 < lpUpperConst p := by
  rw [lpUpperConst_def]
  linarith [czZModConst_pos zero_lt_one dlvpHormanderConst_nonneg hp]

/-- **1D smooth Littlewood–Paley upper bound on `ZMod N`**: for every `N ≥ 1`, complex Hilbert
space `E`, `1 < p < ∞`, and `f : ZMod N → E`,
`(∑ x, (∑ j, ‖(dlvpKernel N j * f) x‖^2)^(p/2))^(1/p) ≤ lpUpperConst p * (∑ x, ‖f x‖^p)^(1/p)`. -/
theorem littlewoodPaley_upper_bound {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℝ} (hp : 1 < p) (f : ZMod N → E) :
    (∑ x : ZMod N, (∑ j : Fin (dlvpScaleCount N + 1),
        ‖cyclicConvVec (dlvpKernel N j) f x‖ ^ 2) ^ (p / 2)) ^ (1 / p) ≤
      lpUpperConst p * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 1 ≤ p := hp.le
  set J := dlvpScaleCount N
  have hlow := lpSumNorm_le_of_quasiHormander (A := 1) (B := dlvpHormanderConst)
    zero_le_one dlvpHormanderConst_nonneg hp (opNorm_dlvpLowCLM_le (N := N) E)
    (hasOffSupportKernel_dlvpLowCLM (N := N) E)
    (satisfiesQuasiHormander_dlvpLowCLM (N := N) E)
    (hasOffSupportKernel_adjoint_dlvpLowCLM (N := N) E)
    (satisfiesQuasiHormander_adjoint_dlvpLowCLM (N := N) E) f
  have hcoe : ∀ x : ZMod N,
      (dlvpLowCLM N E ((memLp_count f 2).toLp f)) x = dlvpLowApply N f x := fun x ↦ by
    rw [dlvpLowCLM_apply, dlvpLowApply_def, dlvpLowApply_def]
    ext j
    change cyclicConvVec (dlvpKernel N j.castSucc) ((memLp_count f 2).toLp f) x =
      cyclicConvVec (dlvpKernel N j.castSucc) f x
    rw [cyclicConvVec_apply, cyclicConvVec_apply]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [Measure.ae_count_iff.mp (memLp_count f 2).coeFn_toLp y]
  have hlow' : (∑ x : ZMod N, (Real.sqrt (∑ j : Fin J,
      ‖cyclicConvVec (dlvpKernel N j.castSucc) f x‖ ^ 2)) ^ p) ^ (1 / p) ≤
      czZModConst 1 dlvpHormanderConst p * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) := by
    have heq : ∀ x : ZMod N, ‖(dlvpLowCLM N E ((memLp_count f 2).toLp f)) x‖ =
        Real.sqrt (∑ j : Fin J, ‖cyclicConvVec (dlvpKernel N j.castSucc) f x‖ ^ 2) := fun x ↦ by
      rw [hcoe x, dlvpLowApply_def, PiLp.norm_eq_of_L2]
    simpa only [heq] using hlow
  have htop : (∑ x : ZMod N, ‖cyclicConvVec (dlvpKernel N (Fin.last J)) f x‖ ^ p) ^ (1 / p) ≤
      4 * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) :=
    (lpSumNorm_cyclicConvVec_le_mul hp1 (dlvpKernel N (Fin.last J)) f).trans
      (mul_le_mul_of_nonneg_right (sum_norm_dlvpKernel_last_le_four (N := N))
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _))
  set a : ZMod N → ℝ := fun x ↦
    Real.sqrt (∑ j : Fin J, ‖cyclicConvVec (dlvpKernel N j.castSucc) f x‖ ^ 2)
  set b : ZMod N → ℝ := fun x ↦ ‖cyclicConvVec (dlvpKernel N (Fin.last J)) f x‖
  have hpt : ∀ x : ZMod N,
      (∑ j : Fin (J + 1), ‖cyclicConvVec (dlvpKernel N j) f x‖ ^ 2) ^ (p / 2) ≤
      (a x + b x) ^ p := fun x ↦ by
    have hsum : ∑ j : Fin (J + 1), ‖cyclicConvVec (dlvpKernel N j) f x‖ ^ 2 =
        (a x) ^ 2 + (b x) ^ 2 := by
      rw [Fin.sum_univ_castSucc, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsqrt : Real.sqrt ((a x) ^ 2 + (b x) ^ 2) ≤ a x + b x :=
      Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), by
        nlinarith [Real.sqrt_nonneg (∑ j : Fin J,
            ‖cyclicConvVec (dlvpKernel N j.castSucc) f x‖ ^ 2),
          norm_nonneg (cyclicConvVec (dlvpKernel N (Fin.last J)) f x)]⟩
    rw [hsum, show p / 2 = (1 / 2 : ℝ) * p by ring, Real.rpow_mul (by positivity),
      ← Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt hp0.le
  have hmink : (∑ x : ZMod N, (a x + b x) ^ p) ^ (1 / p) ≤
      (∑ x : ZMod N, (a x) ^ p) ^ (1 / p) + (∑ x : ZMod N, (b x) ^ p) ^ (1 / p) := by
    have htri := lpSumNorm_add_le hp1 a b
    have hrew : ∀ (h : ZMod N → ℝ), (∀ x, 0 ≤ h x) →
        (∑ x : ZMod N, ‖h x‖ ^ p) ^ (1 / p) = (∑ x : ZMod N, (h x) ^ p) ^ (1 / p) := fun h hh ↦ by
      congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.norm_of_nonneg (hh x)]
    rwa [hrew (fun x ↦ a x + b x) (fun x ↦ add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      hrew a (fun _ ↦ Real.sqrt_nonneg _), hrew b (fun _ ↦ norm_nonneg _)] at htri
  calc (∑ x : ZMod N, (∑ j : Fin (J + 1),
          ‖cyclicConvVec (dlvpKernel N j) f x‖ ^ 2) ^ (p / 2)) ^ (1 / p)
    _ ≤ (∑ x : ZMod N, (a x + b x) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
          (Finset.sum_le_sum fun x _ ↦ hpt x) (by positivity)
    _ ≤ (∑ x : ZMod N, (a x) ^ p) ^ (1 / p) + (∑ x : ZMod N, (b x) ^ p) ^ (1 / p) := hmink
    _ ≤ czZModConst 1 dlvpHormanderConst p * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) +
          4 * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) := add_le_add hlow' htop
    _ = lpUpperConst p * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) := by rw [lpUpperConst_def]; ring

private lemma inner_sum_dlvp_reprod {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f g : ZMod N → E) :
    ∑ x : ZMod N, ⟪f x, g x⟫_ℂ =
      ∑ x : ZMod N, ∑ j : Fin (dlvpScaleCount N + 1),
        ⟪cyclicConvVec (dlvpKernel N j) f x, cyclicConvVec (dlvpReprodKernel N j) g x⟫_ℂ := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  apply mul_left_cancel₀ hN
  rw [← sum_inner_dft_eq, Finset.sum_comm, Finset.mul_sum]
  have h1 : ∀ j : Fin (dlvpScaleCount N + 1),
      (N : ℂ) * ∑ x : ZMod N,
        ⟪cyclicConvVec (dlvpKernel N j) f x, cyclicConvVec (dlvpReprodKernel N j) g x⟫_ℂ =
      ∑ k : ZMod N, 𝓕 (dlvpKernel N j) k * 𝓕 (dlvpReprodKernel N j) k * ⟪𝓕 f k, 𝓕 g k⟫_ℂ :=
    fun j ↦ by
      rw [← sum_inner_dft_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dft_cyclicConvVec, dft_cyclicConvVec, inner_smul_left, inner_smul_right]
      have hreal : (starRingEnd ℂ) (𝓕 (dlvpKernel N j) k) = 𝓕 (dlvpKernel N j) k := by
        rw [dft_dlvpKernel_eq_ofReal, Complex.conj_ofReal]
      rw [hreal]; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, sum_dft_dlvpKernel_mul_reprod_eq_one, one_mul]

/-- **1D smooth Littlewood–Paley lower bound on `ZMod N`** by Hilbert-space duality via
`ZMod.dlvpReprodKernel`: for every `N ≥ 1`, complex Hilbert space `E`, `1 < p < ∞`, and
`f : ZMod N → E`,
`(∑ x, ‖f x‖ ^ p) ^ (1 / p) ≤`
`3 * lpUpperConst (p / (p - 1)) * (∑ x, (∑ j, ‖(ψ_j * f) x‖^2)^(p/2))^(1/p)`. -/
theorem littlewoodPaley_lower_bound {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℝ} (hp : 1 < p) (f : ZMod N → E) :
    (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) ≤
      (3 * lpUpperConst (p / (p - 1))) *
        (∑ x : ZMod N, (∑ j : Fin (dlvpScaleCount N + 1),
          ‖cyclicConvVec (dlvpKernel N j) f x‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set J := dlvpScaleCount N
  set q : ℝ := p / (p - 1)
  have hq : 1 < q := by rw [one_lt_div (by linarith)]; linarith
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : Real.HolderConjugate p q :=
    Real.holderConjugate_iff.mpr ⟨hp, by dsimp [q]; field_simp [sub_ne_zero.mpr hp.ne']; ring⟩
  by_cases hf0 : ∑ x : ZMod N, ‖f x‖ ^ p = 0
  · rw [hf0, Real.zero_rpow (one_div_ne_zero hp0.ne')]
    exact mul_nonneg (mul_nonneg (by norm_num) (lpUpperConst_pos hq).le)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) _)
  have hf_pos : 0 < ∑ x : ZMod N, ‖f x‖ ^ p :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Ne.symm hf0)
  let g : ZMod N → E := fun x ↦ (‖f x‖ ^ (p - 2) : ℝ) • f x
  have hinner_fg : (∑ x : ZMod N, ⟪f x, g x⟫_ℂ).re = ∑ x : ZMod N, ‖f x‖ ^ p := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hfx : f x = 0
    · simp [g, hfx, Real.zero_rpow hp0.ne']
    · have hnx : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
      have h1 : ⟪f x, g x⟫_ℂ = ((‖f x‖ ^ (p - 2) * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [g]
        rw [inner_smul_right_eq_smul, inner_self_eq_norm_sq_to_K]
        simp [Complex.ofReal_mul]
      rw [h1, Complex.ofReal_re, ← Real.rpow_natCast ‖f x‖ 2, ← Real.rpow_add hnx]
      norm_num
  have hnorm_g : ∑ x : ZMod N, ‖g x‖ ^ q = ∑ x : ZMod N, ‖f x‖ ^ p := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hfx : f x = 0
    · simp [g, hfx, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']
    · have hnx : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
      have hng : ‖g x‖ = ‖f x‖ ^ (p - 1) := by
        dsimp [g]; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _),
          ← Real.rpow_add_one hnx.ne']; congr 1; ring
      rw [hng, ← Real.rpow_mul hnx.le]
      congr 1; dsimp [q]; field_simp [sub_ne_zero.mpr hp.ne']
  set Sf : ZMod N → ℝ := fun x ↦
    Real.sqrt (∑ j : Fin (J + 1), ‖cyclicConvVec (dlvpKernel N j) f x‖ ^ 2)
  set Stg : ZMod N → ℝ := fun x ↦
    Real.sqrt (∑ j : Fin (J + 1), ‖cyclicConvVec (dlvpReprodKernel N j) g x‖ ^ 2)
  set Sg : ZMod N → ℝ := fun x ↦
    Real.sqrt (∑ j : Fin (J + 1), ‖cyclicConvVec (dlvpKernel N j) g x‖ ^ 2)
  have hrep_le : ∀ x : ZMod N, Stg x ≤ 3 * Sg x := fun x ↦ by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    let adj (j : Fin (J + 1)) : Finset (Fin (J + 1)) :=
      Finset.univ.filter fun l : Fin (J + 1) ↦ Int.natAbs ((l.val : ℤ) - (j.val : ℤ)) ≤ 1
    have hadj_card : ∀ j : Fin (J + 1), (adj j).card ≤ 3 := fun j ↦ by
      have hsub : (adj j).image Fin.val ⊆ Finset.Icc (j.val - 1) (j.val + 1) := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨l, hl, rfl⟩
        simp only [adj, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        rw [Finset.mem_Icc]; omega
      rw [← Finset.card_image_of_injOn (f := Fin.val) (fun _ _ _ _ h ↦ Fin.ext h)]
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hterm : ∀ j : Fin (J + 1),
        ‖cyclicConvVec (dlvpReprodKernel N j) g x‖ ^ 2 ≤
          3 * ∑ l ∈ adj j, ‖cyclicConvVec (dlvpKernel N l) g x‖ ^ 2 := fun j ↦ by
      have heq : cyclicConvVec (dlvpReprodKernel N j) g x =
          ∑ l ∈ adj j, cyclicConvVec (dlvpKernel N l) g x := by
        simp only [cyclicConvVec_apply, dlvpReprodKernel_def, Finset.sum_smul]
        exact Finset.sum_comm
      rw [heq]
      have h1 : ‖∑ l ∈ adj j, cyclicConvVec (dlvpKernel N l) g x‖ ^ 2 ≤
          (∑ l ∈ adj j, ‖cyclicConvVec (dlvpKernel N l) g x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2
      have h2 := sq_sum_le_card_mul_sum_sq' (adj j)
        (fun l ↦ ‖cyclicConvVec (dlvpKernel N l) g x‖)
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hadj_card j)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    calc ∑ j : Fin (J + 1), ‖cyclicConvVec (dlvpReprodKernel N j) g x‖ ^ 2
      _ ≤ ∑ j : Fin (J + 1), (3 * ∑ l ∈ adj j, ‖cyclicConvVec (dlvpKernel N l) g x‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = 3 * ∑ j : Fin (J + 1), ∑ l : Fin (J + 1),
            (if Int.natAbs ((l.val : ℤ) - (j.val : ℤ)) ≤ 1 then
              ‖cyclicConvVec (dlvpKernel N l) g x‖ ^ 2 else 0) := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_filter ..
      _ = 3 * ∑ l : Fin (J + 1), ((adj l).card : ℝ) * ‖cyclicConvVec (dlvpKernel N l) g x‖ ^ 2 := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hsym : ∀ j : Fin (J + 1),
              Int.natAbs ((l.val : ℤ) - (j.val : ℤ)) = Int.natAbs ((j.val : ℤ) - (l.val : ℤ)) :=
            fun j ↦ by rw [← Int.natAbs_neg, neg_sub]
          simp only [hsym, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ 3 * ∑ l : Fin (J + 1), 3 * ‖cyclicConvVec (dlvpKernel N l) g x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_right (by exact_mod_cast hadj_card l) (sq_nonneg _)) (by norm_num)
      _ = 3 ^ 2 * ∑ l : Fin (J + 1), ‖cyclicConvVec (dlvpKernel N l) g x‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring
  have hmain : ∑ x : ZMod N, ‖f x‖ ^ p ≤
      (∑ x : ZMod N, (Sf x) ^ p) ^ (1 / p) * (∑ x : ZMod N, (Stg x) ^ q) ^ (1 / q) := by
    rw [← hinner_fg, inner_sum_dlvp_reprod f g, Complex.re_sum]
    have hcs : ∀ x : ZMod N,
        (∑ j : Fin (J + 1), ⟪cyclicConvVec (dlvpKernel N j) f x,
          cyclicConvVec (dlvpReprodKernel N j) g x⟫_ℂ).re ≤ Sf x * Stg x := fun x ↦ by
      rw [Complex.re_sum]
      calc ∑ j : Fin (J + 1), (⟪cyclicConvVec (dlvpKernel N j) f x,
              cyclicConvVec (dlvpReprodKernel N j) g x⟫_ℂ).re
        _ ≤ ∑ j : Fin (J + 1),
              ‖cyclicConvVec (dlvpKernel N j) f x‖ * ‖cyclicConvVec (dlvpReprodKernel N j) g x‖ :=
            Finset.sum_le_sum fun j _ ↦
              (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ Sf x * Stg x := cs_sum_mul_le_sqrt Finset.univ
            (fun j ↦ ‖cyclicConvVec (dlvpKernel N j) f x‖)
            (fun j ↦ ‖cyclicConvVec (dlvpReprodKernel N j) g x‖)
    exact (Finset.sum_le_sum fun x _ ↦ hcs x).trans
      (Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq (fun _ _ ↦ Real.sqrt_nonneg _)
        (fun _ _ ↦ Real.sqrt_nonneg _))
  have hSf_eq : (∑ x : ZMod N, (Sf x) ^ p) ^ (1 / p) =
      (∑ x : ZMod N, (∑ j : Fin (J + 1),
        ‖cyclicConvVec (dlvpKernel N j) f x‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [Sf]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_div_mul_eq_div]
  have hStg_le : (∑ x : ZMod N, (Stg x) ^ q) ^ (1 / q) ≤
      3 * lpUpperConst q * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / q) := by
    have h1 : (∑ x : ZMod N, (Stg x) ^ q) ^ (1 / q) ≤
        3 * (∑ x : ZMod N, (Sg x) ^ q) ^ (1 / q) := by
      calc (∑ x : ZMod N, (Stg x) ^ q) ^ (1 / q)
        _ ≤ (∑ x : ZMod N, (3 * Sg x) ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) q)
              (Finset.sum_le_sum fun x _ ↦
                Real.rpow_le_rpow (Real.sqrt_nonneg _) (hrep_le x) hq0.le)
              (by positivity)
        _ = ((3 : ℝ) ^ q * ∑ x : ZMod N, (Sg x) ^ q) ^ (1 / q) := by
            congr 1; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)
        _ = 3 * (∑ x : ZMod N, (Sg x) ^ q) ^ (1 / q) := by
            rw [Real.mul_rpow (by positivity)
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) q),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_one_div_cancel hq0.ne',
              Real.rpow_one]
    have hSg_eq : (∑ x : ZMod N, (Sg x) ^ q) ^ (1 / q) =
        (∑ x : ZMod N, (∑ j : Fin (J + 1),
          ‖cyclicConvVec (dlvpKernel N j) g x‖ ^ 2) ^ (q / 2)) ^ (1 / q) := by
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp [Sg]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        one_div_mul_eq_div]
    calc (∑ x : ZMod N, (Stg x) ^ q) ^ (1 / q)
      _ ≤ 3 * (∑ x : ZMod N, (Sg x) ^ q) ^ (1 / q) := h1
      _ ≤ 3 * (lpUpperConst q * (∑ x : ZMod N, ‖g x‖ ^ q) ^ (1 / q)) := by
          rw [hSg_eq]
          exact mul_le_mul_of_nonneg_left (littlewoodPaley_upper_bound hq g) (by norm_num)
      _ = 3 * lpUpperConst q * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / q) := by rw [hnorm_g]; ring
  have hcomb : ∑ x : ZMod N, ‖f x‖ ^ p ≤
      (3 * lpUpperConst q * (∑ x : ZMod N, (Sf x) ^ p) ^ (1 / p)) *
        (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / q) := by
    calc ∑ x : ZMod N, ‖f x‖ ^ p
      _ ≤ (∑ x : ZMod N, (Sf x) ^ p) ^ (1 / p) * (∑ x : ZMod N, (Stg x) ^ q) ^ (1 / q) := hmain
      _ ≤ (∑ x : ZMod N, (Sf x) ^ p) ^ (1 / p) *
            (3 * lpUpperConst q * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left hStg_le (Real.rpow_nonneg
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) p) _)
      _ = _ := by ring
  have hfactor : ∑ x : ZMod N, ‖f x‖ ^ p =
      (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / q) := by
    rw [one_div, one_div, ← Real.rpow_add hf_pos, hpq.inv_add_inv_eq_one, Real.rpow_one]
  conv_lhs at hcomb => rw [hfactor]
  have hqpow_pos : 0 < (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / q) := Real.rpow_pos_of_pos hf_pos _
  have := le_of_mul_le_mul_right hcomb hqpow_pos
  rwa [hSf_eq] at this

end LittlewoodPaleyMain

end ZMod
