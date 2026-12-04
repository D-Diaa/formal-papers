module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.AiryContour
public import PaperLib.Probability.RandomMatrixUniversality.BBP.AiryDecay
public import PaperLib.Probability.RandomMatrixUniversality.BBP.AiryHankelSign
public import PaperLib.Probability.RandomMatrixUniversality.BBP.FredholmKernel

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Airy Fredholm Determinants and Ferrari--Spohn Factorization (under standard Lean axioms)

This module re-exports the (under standard Lean axioms) Airy vertical-line contour integrals
(`AiryContour`),
exponential and super-exponential decay bounds (`AiryDecay`), general Fredholm determinant
machinery and continuity of `F₂` and `F₁` (`FredholmKernel`), and nonnegativity of `F₁`
(`AiryHankelSign`), and proves the exact Ferrari--Spohn rank-one Fredholm factorization
`airyGOERankOneDet s = (tracyWidomGOECdf s) ^ 2` for every `s : ℝ`.

## Main declarations

* `ProbabilityTheory.airyGOERankOneKernel`, `ProbabilityTheory.airyGOERankOneDet`: the
  Ferrari--Spohn rank-one perturbed Airy kernel and its Fredholm determinant on `(s, ∞)`.
* `ProbabilityTheory.airyGOERankOneDet_eq_sq`: `airyGOERankOneDet s = (tracyWidomGOECdf s) ^ 2`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Topology

namespace ProbabilityTheory

/-- The Ferrari--Spohn rank-one perturbed Airy kernel
`K_Ai(x, y) + Ai(x) * (1 - ∫_y^∞ Ai(u) du)`. -/
def airyGOERankOneKernel (x y : ℝ) : ℝ :=
  (airyKernel (x : ℂ) (y : ℂ)).re +
    Real.airyAi x * (1 - ∫ u in Set.Ioi y, Real.airyAi u)

/-- Definitional expansion of `ProbabilityTheory.airyGOERankOneKernel`. -/
theorem airyGOERankOneKernel_def (x y : ℝ) :
    airyGOERankOneKernel x y =
      (airyKernel (x : ℂ) (y : ℂ)).re +
        Real.airyAi x * (1 - ∫ u in Set.Ioi y, Real.airyAi u) := (rfl)

/-- The Fredholm determinant `det(I - (K_Ai + |Ai⟩⟨1 - ∫_·^∞ Ai|))_{L²(s, ∞)}`. -/
def airyGOERankOneDet (s : ℝ) : ℝ :=
  bbpFredDet airyGOERankOneKernel s

/-- Definitional expansion of `ProbabilityTheory.airyGOERankOneDet`. -/
theorem airyGOERankOneDet_def (s : ℝ) :
    airyGOERankOneDet s = bbpFredDet airyGOERankOneKernel s := (rfl)

private lemma hankel_ferrari_spohn_matrix_det {N : ℕ} (b : ℕ → ℝ) (hb : ∀ m ≥ N, b m = 0) :
    let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ b (i.val + j.val)
    let Bp : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ b (i.val + j.val + 1)
    let R : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i _ ↦ b i.val
    (1 - (B - Bp + Bp * B + R * (1 - B))).det = (1 - B).det ^ 2 := by
  intro B Bp R
  let J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ if i ≤ j then 1 else 0
  have hJ_tri : J.BlockTriangular id := fun i j hij ↦ by
    simp only [J, Matrix.of_apply]
    exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hij h).elim
  have hJ_det : J.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hJ_tri]
    simp [J]
  have hcomm : J * (R - Bp) = B * J := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.sub_apply, J, B, Bp, R, Matrix.of_apply]
    have hL : ∑ r : Fin N, (if i ≤ r then (1 : ℝ) else 0) * (b r.val - b (r.val + k.val + 1)) =
        (∑ r ∈ Finset.Ico i.val N, b r) - ∑ r ∈ Finset.Ico i.val N, b (r + k.val + 1) := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∑ r : Fin N, (if i ≤ r then (1 : ℝ) else 0) * (b r.val - b (r.val + k.val + 1)) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ i ≤ r), (b r.val - b (r.val + k.val + 1)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
      rw [h1]
      refine Finset.sum_nbij Fin.val (fun r hr ↦ ?_) (fun r₁ _ r₂ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
        (fun _ _ ↦ rfl)
      · rw [Finset.mem_filter] at hr
        exact Finset.mem_Ico.mpr ⟨hr.2, r.isLt⟩
      · simp only [Finset.mem_coe, Finset.mem_Ico] at hm
        exact ⟨⟨m, hm.2⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩), rfl⟩
    have hR : ∑ j : Fin N, b (i.val + j.val) * (if j ≤ k then (1 : ℝ) else 0) =
        ∑ m ∈ Finset.Ico i.val (i.val + k.val + 1), b m := by
      have h1 : ∑ j : Fin N, b (i.val + j.val) * (if j ≤ k then (1 : ℝ) else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ k), b (i.val + j.val) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      rw [h1]
      refine Finset.sum_nbij (fun j : Fin N ↦ i.val + j.val) (fun j hj ↦ ?_)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by dsimp only at h; omega)) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_filter] at hj
        exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by have := hj.2; omega⟩
      · simp only [Finset.mem_coe, Finset.mem_Ico] at hm
        refine ⟨⟨m - i.val, by have := k.isLt; omega⟩, ?_, by dsimp only; omega⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by change m - i.val ≤ k.val; omega⟩
    rw [hL, hR]
    have hshift : ∑ r ∈ Finset.Ico i.val N, b (r + k.val + 1) =
        ∑ m ∈ Finset.Ico (i.val + k.val + 1) (N + k.val + 1), b m := by
      refine Finset.sum_nbij (fun r ↦ r + k.val + 1) (fun r hr ↦ ?_)
        (fun _ _ _ _ h ↦ by dsimp only at h; omega) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Ico] at hr ⊢; omega
      · simp only [Finset.mem_coe, Finset.mem_Ico] at hm
        exact ⟨m - k.val - 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)),
          by dsimp only; omega⟩
    have hpad1 : ∑ m ∈ Finset.Ico i.val N, b m =
        ∑ m ∈ Finset.Ico i.val (N + k.val + 1), b m := by
      refine Finset.sum_subset
        (Finset.Ico_subset_Ico_right (Nat.le_succ_of_le (Nat.le_add_right N k.val)))
        fun m hm hnot ↦ ?_
      rw [Finset.mem_Ico] at hm hnot
      exact hb m (by omega)
    rw [hshift, hpad1]
    have hsplit := Finset.sum_Ico_consecutive b (m := i.val) (n := i.val + k.val + 1)
      (k := N + k.val + 1) (by omega) (by have := i.isLt; omega)
    linarith
  have hsim : J * (1 + Bp - R) = (1 - B) * J := by
    calc J * (1 + Bp - R) = J - J * (R - Bp) := by noncomm_ring
      _ = J - B * J := by rw [hcomm]
      _ = (1 - B) * J := by noncomm_ring
  have hdet_eq : (1 + Bp - R).det = (1 - B).det := by
    have h := congrArg Matrix.det hsim
    rw [Matrix.det_mul, Matrix.det_mul, hJ_det, one_mul, mul_one] at h
    exact h
  have hfac : 1 - (B - Bp + Bp * B + R * (1 - B)) = (1 + Bp - R) * (1 - B) := by
    noncomm_ring
  rw [hfac, Matrix.det_mul, hdet_eq, sq]

private lemma sum_step_eq_integral_Ioc {N : ℕ} {h : ℝ} (hh : 0 < h) (f : ℕ → ℝ) :
    ∑ j : Fin N, h * f j.val =
      ∫ t in Set.Ioc 0 ((N : ℝ) * h), f (cellIdx N h t) := by
  let I (j : Fin N) : Set ℝ := Set.Ioc ((j : ℝ) * h) (((j : ℝ) + 1) * h)
  have hU : Set.Ioc 0 ((N : ℝ) * h) = ⋃ j ∈ (Finset.univ : Finset (Fin N)), I j := by
    ext t
    simp only [Set.mem_Ioc, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, I]
    constructor
    · intro ⟨h1, h2⟩
      obtain ⟨hlt, hm⟩ := mem_Ioc_of_pos_le (N := N) hh h1 h2
      exact ⟨⟨cellIdx N h t, hlt⟩, hm⟩
    · rintro ⟨j, h1, h2⟩
      refine ⟨lt_of_le_of_lt (by positivity) h1, h2.trans ?_⟩
      have : ((j : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast j.isLt
      nlinarith
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    intro j₁ j₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t h1 h2
    exact hne (Fin.ext ((cellIdx_eq_of_mem_Ioc hh j₁ h1).symm.trans
      (cellIdx_eq_of_mem_Ioc hh j₂ h2)))
  have hint (j : Fin N) : IntegrableOn (fun t ↦ f (cellIdx N h t)) (I j) volume := by
    have hvol : volume (I j) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    exact (integrableOn_const (C := f j.val) hvol.ne).congr_fun
      (fun t ht ↦ by rw [cellIdx_eq_of_mem_Ioc hh j ht]) measurableSet_Ioc
  rw [hU, MeasureTheory.integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc)
    (fun j₁ _ j₂ _ hne ↦ hdisj hne) (fun j _ ↦ hint j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [setIntegral_congr_fun measurableSet_Ioc
      (fun t ht ↦ by rw [cellIdx_eq_of_mem_Ioc hh j ht]),
    setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith)]
  ring

/-- **standard Lean axioms Ferrari--Spohn rank-one Fredholm factorization**: for every `s : ℝ`,
`airyGOERankOneDet s = (tracyWidomGOECdf s) ^ 2`. -/
theorem airyGOERankOneDet_eq_sq (s : ℝ) :
    airyGOERankOneDet s = (tracyWidomGOECdf s) ^ 2 := by
  let h : ℕ → ℝ := fun N ↦ (Real.sqrt ((N : ℝ) + 1))⁻¹
  have hh_pos (N : ℕ) : 0 < h N := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hh_le_one (N : ℕ) : h N ≤ 1 := by
    dsimp only [h]
    refine inv_le_one_of_one_le₀ ?_
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hh_lim : Tendsto h atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hNh_top : Tendsto (fun N : ℕ ↦ (N : ℝ) * h N) atTop atTop := by
    have hdom : ∀ᶠ N : ℕ in atTop, Real.sqrt ((N : ℝ) + 1) / 2 ≤ (N : ℝ) * h N := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      dsimp only [h]
      have hsq : Real.sqrt ((N : ℝ) + 1) ≠ 0 := by positivity
      have hle : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      rw [div_le_iff₀ two_pos, ← div_eq_mul_inv, mul_comm _ (2 : ℝ), ← mul_div_assoc,
        le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), Real.mul_self_sqrt (by positivity)]
      linarith
    exact tendsto_atTop_mono' atTop hdom
      ((Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_div_const two_pos)
  let b : ℕ → ℕ → ℝ := fun N m ↦ if m < N then h N * Real.airyAi ((m : ℝ) * h N + s) else 0
  let B : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ := fun N ↦ Matrix.of fun i j ↦ b N (i.val + j.val)
  let Bp : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ := fun N ↦
    Matrix.of fun i j ↦ b N (i.val + j.val + 1)
  let R : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ := fun N ↦ Matrix.of fun i _ ↦ b N i.val
  let M₂ : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ := fun N ↦
    B N - Bp N + Bp N * B N + R N * (1 - B N)
  have hdet_sq (N : ℕ) : (1 - M₂ N).det = (1 - B N).det ^ 2 :=
    hankel_ferrari_spohn_matrix_det (b N) fun m hm ↦ by simp [b, not_lt.mpr hm]
  let C1 : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1))
  have hC1_pos : 0 ≤ C1 := by positivity
  have hAi_bound (u : ℝ) : |Real.airyAi u| ≤ C1 * Real.exp (-u) := by
    simpa [C1] using bbp_abs_Ai_le_exp zero_lt_one u
  have hcell_lim (x : ℝ) (hx : 0 < x) :
      Tendsto (fun N : ℕ ↦ (cellIdx N (h N) x : ℝ) * h N) atTop (nhds x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N ↦ x - h N)
      (h := fun _ ↦ x) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub hh_lim
    · filter_upwards [hNh_top.eventually (eventually_ge_atTop x)] with N hN
      have hm := (mem_Ioc_of_pos_le (N := N) (hh_pos N) hx hN).2
      linarith [hm.2]
    · filter_upwards [hNh_top.eventually (eventually_ge_atTop x)] with N hN
      have hm := (mem_Ioc_of_pos_le (N := N) (hh_pos N) hx hN).2
      linarith [hm.1]
  have hstepB_lim :
      Tendsto (fun N : ℕ ↦ bbpFredDet (stepKernel (B N) (h N)) 0) atTop
        (nhds (tracyWidomGOECdf s)) := by
    rw [tracyWidomGOECdf_eq_fredholmDet]
    let A₁ : ℝ := C1 * Real.exp (2 - s)
    refine tendsto_fredholmDet_of_row_exp_bound (l := atTop) (s := 0) (c := 1) (A := A₁)
      zero_lt_one (by positivity) (fun N ↦ measurable_stepKernel (B N) (hh_pos N)) ?_ ?_
    · refine Eventually.of_forall fun N x hx y hy ↦ ?_
      rw [stepKernel_def]
      split_ifs with hx' hy'
      · simp only [B, Matrix.of_apply, b]
        split_ifs with hlt
        · rw [← mul_assoc, inv_mul_cancel₀ (hh_pos N).ne', one_mul]
          have hmx := (mem_Ioc_of_pos_le (N := N) (hh_pos N) hx'.1 hx'.2.1).2
          have hmy := (mem_Ioc_of_pos_le (N := N) (hh_pos N) hy'.1 hy'.2.1).2
          have hle1 : x - 1 ≤ (cellIdx N (h N) x : ℝ) * h N := by linarith [hmx.2, hh_le_one N]
          have hle2 : 0 ≤ (cellIdx N (h N) y : ℝ) * h N := by positivity
          calc |Real.airyAi (((cellIdx N (h N) x + cellIdx N (h N) y : ℕ) : ℝ) * h N + s)|
              ≤ C1 * Real.exp (-(((cellIdx N (h N) x + cellIdx N (h N) y : ℕ) : ℝ) * h N + s)) :=
                hAi_bound _
            _ ≤ C1 * Real.exp ((2 - s) + (-1 * x)) := by
                gcongr; push_cast; linarith
            _ = A₁ * Real.exp (-1 * x) := by rw [Real.exp_add]; dsimp only [A₁]; ring
        · simp only [mul_zero, abs_zero]; positivity
      · simp only [abs_zero]; positivity
      · simp only [abs_zero]; positivity
    · intro x hx y hy
      have hev : ∀ᶠ N : ℕ in atTop,
          stepKernel (B N) (h N) x y =
            Real.airyAi ((cellIdx N (h N) x : ℝ) * h N + (cellIdx N (h N) y : ℝ) * h N + s) := by
        filter_upwards [hNh_top.eventually (eventually_ge_atTop (x + y + 2))] with N hN
        have hxN : x ≤ (N : ℝ) * h N := by linarith
        have hyN : y ≤ (N : ℝ) * h N := by linarith
        obtain ⟨hix, hmx⟩ := mem_Ioc_of_pos_le (N := N) (hh_pos N) hx hxN
        obtain ⟨hiy, hmy⟩ := mem_Ioc_of_pos_le (N := N) (hh_pos N) hy hyN
        have hsum_lt : cellIdx N (h N) x + cellIdx N (h N) y < N := by
          have h1 : ((cellIdx N (h N) x + cellIdx N (h N) y : ℕ) : ℝ) * h N < (N : ℝ) * h N := by
            push_cast; linarith [hmx.1, hmy.1]
          have h2 : ((cellIdx N (h N) x + cellIdx N (h N) y : ℕ) : ℝ) < (N : ℝ) :=
            lt_of_mul_lt_mul_right h1 (hh_pos N).le
          exact_mod_cast h2
        have hcx : 0 < x ∧ x ≤ (N : ℝ) * h N ∧ cellIdx N (h N) x < N := ⟨hx, hxN, hix⟩
        have hcy : 0 < y ∧ y ≤ (N : ℝ) * h N ∧ cellIdx N (h N) y < N := ⟨hy, hyN, hiy⟩
        simp only [stepKernel_def, dite_eq_left_of_eq_true (eq_true hcx),
          dite_eq_left_of_eq_true (eq_true hcy),
          B, Matrix.of_apply, b, ite_eq_left_iff.mpr fun hc ↦ (hc hsum_lt).elim]
        rw [← mul_assoc, inv_mul_cancel₀ (hh_pos N).ne', one_mul]
        congr 1; push_cast; ring
      refine (Real.continuous_airyAi.continuousAt.tendsto.comp
        (((hcell_lim x hx).add (hcell_lim y hy)).add tendsto_const_nhds)).congr' ?_
      filter_upwards [hev] with N hN; exact hN.symm
  have hstepM2_lim :
      Tendsto (fun N : ℕ ↦ bbpFredDet (stepKernel (M₂ N) (h N)) 0) atTop
        (nhds (airyGOERankOneDet s)) := by
    rw [airyGOERankOneDet_def, fredholmDet_shift]
    let A₂ : ℝ := 2 * C1 * Real.exp (2 - s) + C1 ^ 2 * Real.exp (3 - 2 * s) +
      C1 * Real.exp (1 - s) * (1 + C1 * Real.exp (1 - s))
    refine tendsto_fredholmDet_of_row_exp_bound (l := atTop) (s := 0) (c := 1) (A := A₂)
      zero_lt_one (by positivity) (fun N ↦ measurable_stepKernel (M₂ N) (hh_pos N)) ?_ ?_
    · refine Eventually.of_forall fun N x hx y hy ↦ ?_
      rw [stepKernel_def]
      split_ifs with hx' hy'
      · set ix : ℕ := cellIdx N (h N) x
        set iy : ℕ := cellIdx N (h N) y
        have hmx := (mem_Ioc_of_pos_le (N := N) (hh_pos N) hx'.1 hx'.2.1).2
        have hmy := (mem_Ioc_of_pos_le (N := N) (hh_pos N) hy'.1 hy'.2.1).2
        have hix_lo : x - 1 ≤ (ix : ℝ) * h N := by linarith [hmx.2, hh_le_one N]
        have hiy_lo : 0 ≤ (iy : ℝ) * h N := by positivity
        have hb_le (m : ℕ) : |b N m| ≤ h N * (C1 * Real.exp (-((m : ℝ) * h N + s))) := by
          dsimp only [b]
          split_ifs
          · rw [abs_mul, abs_of_pos (hh_pos N)]
            exact mul_le_mul_of_nonneg_left (hAi_bound _) (hh_pos N).le
          · rw [abs_zero]; positivity
        have h1 : |(h N)⁻¹ * (B N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩)| ≤
            C1 * Real.exp (2 - s) * Real.exp (-1 * x) := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (hh_pos N))]
          calc (h N)⁻¹ * |b N (ix + iy)|
              ≤ (h N)⁻¹ * (h N * (C1 * Real.exp (-(((ix + iy : ℕ) : ℝ) * h N + s)))) :=
                mul_le_mul_of_nonneg_left (hb_le _) (by positivity)
            _ = C1 * Real.exp (-(((ix + iy : ℕ) : ℝ) * h N + s)) := by
                rw [← mul_assoc, inv_mul_cancel₀ (hh_pos N).ne', one_mul]
            _ ≤ C1 * Real.exp ((2 - s) + (-1 * x)) := by gcongr; push_cast; linarith
            _ = C1 * Real.exp (2 - s) * Real.exp (-1 * x) := by rw [Real.exp_add]; ring
        have h2 : |(h N)⁻¹ * (Bp N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩)| ≤
            C1 * Real.exp (2 - s) * Real.exp (-1 * x) := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (hh_pos N))]
          calc (h N)⁻¹ * |b N (ix + iy + 1)|
              ≤ (h N)⁻¹ * (h N * (C1 * Real.exp (-(((ix + iy + 1 : ℕ) : ℝ) * h N + s)))) :=
                mul_le_mul_of_nonneg_left (hb_le _) (by positivity)
            _ = C1 * Real.exp (-(((ix + iy + 1 : ℕ) : ℝ) * h N + s)) := by
                rw [← mul_assoc, inv_mul_cancel₀ (hh_pos N).ne', one_mul]
            _ ≤ C1 * Real.exp ((2 - s) + (-1 * x)) := by
                gcongr; push_cast; linarith [hh_pos N]
            _ = C1 * Real.exp (2 - s) * Real.exp (-1 * x) := by rw [Real.exp_add]; ring
        have hsum_exp : ∑ j : Fin N, h N * Real.exp (-((j.val : ℝ) * h N)) ≤ Real.exp 1 := by
          rw [sum_step_eq_integral_Ioc (hh_pos N) (fun m ↦ Real.exp (-((m : ℝ) * h N)))]
          calc ∫ t in Set.Ioc 0 ((N : ℝ) * h N), Real.exp (-((cellIdx N (h N) t : ℝ) * h N))
              ≤ ∫ t in Set.Ioc 0 ((N : ℝ) * h N), Real.exp 1 * Real.exp (-t) := by
                have hint_lhs : IntegrableOn
                    (fun t ↦ Real.exp (-((cellIdx N (h N) t : ℝ) * h N)))
                    (Set.Ioc 0 ((N : ℝ) * h N)) volume := by
                  have hdom : IntegrableOn (fun t ↦ Real.exp 1 * Real.exp (-t))
                      (Set.Ioc 0 ((N : ℝ) * h N)) volume :=
                    (continuous_const.mul
                      (Real.continuous_exp.comp continuous_neg)).integrableOn_Ioc
                  refine hdom.mono' ?_ ?_
                  · have heq : ∀ t ∈ Set.Ioc 0 ((N : ℝ) * h N),
                        Real.exp (-((cellIdx N (h N) t : ℝ) * h N)) =
                        ∑ j : Fin N, (Set.Ioc ((j : ℝ) * h N) (((j : ℝ) + 1) * h N)).indicator
                          (fun _ ↦ Real.exp (-((j.val : ℝ) * h N))) t := by
                      intro t ht
                      obtain ⟨hlt, hm⟩ := mem_Ioc_of_pos_le (N := N) (hh_pos N) ht.1 ht.2
                      symm
                      rw [Finset.sum_eq_single ⟨cellIdx N (h N) t, hlt⟩]
                      · exact Set.indicator_of_mem hm _
                      · intro j _ hj
                        exact Set.indicator_of_notMem
                          (fun h' ↦ hj (Fin.ext (cellIdx_eq_of_mem_Ioc (hh_pos N) j h').symm)) _
                      · intro h'; exact absurd (Finset.mem_univ _) h'
                    exact (Finset.measurable_sum _ fun j _ ↦
                      measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable.congr
                        ((ae_restrict_iff' measurableSet_Ioc).mpr
                          (.of_forall fun t ht ↦ (heq t ht).symm))
                  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
                    have hmt := (mem_Ioc_of_pos_le (N := N) (hh_pos N) ht.1 ht.2).2
                    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
                    exact Real.exp_le_exp.mpr (by linarith [hmt.2, hh_le_one N])
                refine setIntegral_mono_on hint_lhs
                  (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).integrableOn_Ioc
                  measurableSet_Ioc fun t ht ↦ ?_
                have hmt := (mem_Ioc_of_pos_le (N := N) (hh_pos N) ht.1 ht.2).2
                rw [← Real.exp_add]
                exact Real.exp_le_exp.mpr (by linarith [hmt.2, hh_le_one N])
            _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp 1 * Real.exp (-t) := by
                have hint_ioi : IntegrableOn (fun t : ℝ ↦ Real.exp 1 * Real.exp (-t))
                    (Set.Ioi (0 : ℝ)) volume :=
                  ((integrableOn_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) 0).const_mul
                    (Real.exp 1)).congr (.of_forall fun t ↦ by ring_nf)
                refine setIntegral_mono_set hint_ioi
                  (.of_forall fun _ ↦ by positivity)
                  (Eventually.of_forall fun t ht ↦ ht.1)
            _ = Real.exp 1 := by
                rw [integral_const_mul]
                have heq : (fun t : ℝ ↦ Real.exp (-t)) = fun t ↦ Real.exp ((-1 : ℝ) * t) :=
                  funext fun t ↦ by ring_nf
                rw [heq, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0]
                norm_num
        have h3 : |(h N)⁻¹ * ((Bp N * B N) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩)| ≤
            C1 ^ 2 * Real.exp (3 - 2 * s) * Real.exp (-1 * x) := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (hh_pos N)), Matrix.mul_apply]
          have hsum_le : |∑ j : Fin N, b N (ix + j.val + 1) * b N (j.val + iy)| ≤
              h N * (C1 ^ 2 * Real.exp (2 - 2 * s) * Real.exp (-1 * x)) *
                ∑ j : Fin N, h N * Real.exp (-((j.val : ℝ) * h N)) := by
            rw [Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul]
            have ha := hb_le (ix + j.val + 1)
            have hb' := hb_le (j.val + iy)
            have hexp_le : Real.exp (-(((ix + j.val + 1 : ℕ) : ℝ) * h N + s)) *
                  Real.exp (-(((j.val + iy : ℕ) : ℝ) * h N + s)) ≤
                Real.exp (2 - 2 * s) * Real.exp (-1 * x) * Real.exp (-((j.val : ℝ) * h N)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hj0 : 0 ≤ (j.val : ℝ) * h N := by positivity
              push_cast; linarith [hh_pos N]
            calc |b N (ix + j.val + 1)| * |b N (j.val + iy)|
                ≤ (h N * (C1 * Real.exp (-(((ix + j.val + 1 : ℕ) : ℝ) * h N + s)))) *
                    (h N * (C1 * Real.exp (-(((j.val + iy : ℕ) : ℝ) * h N + s)))) :=
                  mul_le_mul ha hb' (abs_nonneg _) (by positivity)
              _ = h N * (C1 ^ 2 * (Real.exp (-(((ix + j.val + 1 : ℕ) : ℝ) * h N + s)) *
                    Real.exp (-(((j.val + iy : ℕ) : ℝ) * h N + s)))) * h N := by ring
              _ ≤ h N * (C1 ^ 2 * (Real.exp (2 - 2 * s) * Real.exp (-1 * x) *
                    Real.exp (-((j.val : ℝ) * h N)))) * h N := by gcongr
              _ = h N * (C1 ^ 2 * Real.exp (2 - 2 * s) * Real.exp (-1 * x)) *
                    (h N * Real.exp (-((j.val : ℝ) * h N))) := by ring
          calc (h N)⁻¹ * |∑ j : Fin N, b N (ix + j.val + 1) * b N (j.val + iy)|
              ≤ (h N)⁻¹ * (h N * (C1 ^ 2 * Real.exp (2 - 2 * s) * Real.exp (-1 * x)) *
                  ∑ j : Fin N, h N * Real.exp (-((j.val : ℝ) * h N))) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = C1 ^ 2 * Real.exp (2 - 2 * s) * Real.exp (-1 * x) *
                  ∑ j : Fin N, h N * Real.exp (-((j.val : ℝ) * h N)) := by
                rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hh_pos N).ne', one_mul]
            _ ≤ C1 ^ 2 * Real.exp (2 - 2 * s) * Real.exp (-1 * x) * Real.exp 1 := by gcongr
            _ = C1 ^ 2 * Real.exp (3 - 2 * s) * Real.exp (-1 * x) := by
                rw [show C1 ^ 2 * Real.exp (2 - 2 * s) * Real.exp (-1 * x) * Real.exp 1 =
                    C1 ^ 2 * (Real.exp (2 - 2 * s) * Real.exp 1) * Real.exp (-1 * x) by ring,
                  ← Real.exp_add]; congr 3; ring
        have h4 : |(h N)⁻¹ * ((R N * (1 - B N)) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩)| ≤
            C1 * Real.exp (1 - s) * (1 + C1 * Real.exp (1 - s)) * Real.exp (-1 * x) := by
          have hentry : (R N * (1 - B N)) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ =
              b N ix * (1 - ∑ j : Fin N, b N (j.val + iy)) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply]
            simp only [R, B, Matrix.of_apply]
            rw [← Finset.mul_sum]; ring
          rw [hentry, ← mul_assoc, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hh_pos N))]
          have hrx : (h N)⁻¹ * |b N ix| ≤ C1 * Real.exp (1 - s) * Real.exp (-1 * x) := by
            calc (h N)⁻¹ * |b N ix|
                ≤ (h N)⁻¹ * (h N * (C1 * Real.exp (-((ix : ℝ) * h N + s)))) :=
                  mul_le_mul_of_nonneg_left (hb_le ix) (by positivity)
              _ = C1 * Real.exp (-((ix : ℝ) * h N + s)) := by
                  rw [← mul_assoc, inv_mul_cancel₀ (hh_pos N).ne', one_mul]
              _ ≤ C1 * Real.exp ((1 - s) + (-1 * x)) := by gcongr; linarith
              _ = C1 * Real.exp (1 - s) * Real.exp (-1 * x) := by rw [Real.exp_add]; ring
          have hry : |1 - ∑ j : Fin N, b N (j.val + iy)| ≤ 1 + C1 * Real.exp (1 - s) := by
            have hsum_b : |∑ j : Fin N, b N (j.val + iy)| ≤ C1 * Real.exp (1 - s) := by
              calc |∑ j : Fin N, b N (j.val + iy)|
                  ≤ ∑ j : Fin N, |b N (j.val + iy)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ j : Fin N, h N * (C1 * Real.exp (-(((j.val + iy : ℕ) : ℝ) * h N + s))) :=
                    Finset.sum_le_sum fun j _ ↦ hb_le _
                _ ≤ ∑ j : Fin N,
                      (C1 * Real.exp (-s)) * (h N * Real.exp (-((j.val : ℝ) * h N))) := by
                    refine Finset.sum_le_sum fun j _ ↦ ?_
                    have hex : Real.exp (-(((j.val + iy : ℕ) : ℝ) * h N + s)) ≤
                        Real.exp (-s) * Real.exp (-((j.val : ℝ) * h N)) := by
                      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; push_cast; linarith
                    calc h N * (C1 * Real.exp (-(((j.val + iy : ℕ) : ℝ) * h N + s)))
                        ≤ h N * (C1 * (Real.exp (-s) * Real.exp (-((j.val : ℝ) * h N)))) := by
                            gcongr
                      _ = (C1 * Real.exp (-s)) * (h N * Real.exp (-((j.val : ℝ) * h N))) := by ring
                _ = C1 * Real.exp (-s) * ∑ j : Fin N, h N * Real.exp (-((j.val : ℝ) * h N)) := by
                    rw [← Finset.mul_sum]
                _ ≤ C1 * Real.exp (-s) * Real.exp 1 := by gcongr
                _ = C1 * Real.exp (1 - s) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            calc |1 - ∑ j : Fin N, b N (j.val + iy)|
                ≤ |1| + |∑ j : Fin N, b N (j.val + iy)| := abs_sub _ _
              _ ≤ 1 + C1 * Real.exp (1 - s) := by rw [abs_one]; linarith
          calc (h N)⁻¹ * |b N ix| * |1 - ∑ j : Fin N, b N (j.val + iy)|
              ≤ (C1 * Real.exp (1 - s) * Real.exp (-1 * x)) * (1 + C1 * Real.exp (1 - s)) :=
                mul_le_mul hrx hry (abs_nonneg _) (by positivity)
            _ = C1 * Real.exp (1 - s) * (1 + C1 * Real.exp (1 - s)) * Real.exp (-1 * x) := by ring
        have hsplit : (h N)⁻¹ * M₂ N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ =
            (h N)⁻¹ * B N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ -
            (h N)⁻¹ * Bp N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ +
            (h N)⁻¹ * (Bp N * B N) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ +
            (h N)⁻¹ * (R N * (1 - B N)) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ := by
          dsimp only [M₂]; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
        rw [hsplit]
        calc |(h N)⁻¹ * B N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ -
              (h N)⁻¹ * Bp N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ +
              (h N)⁻¹ * (Bp N * B N) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ +
              (h N)⁻¹ * (R N * (1 - B N)) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩|
            ≤ |(h N)⁻¹ * B N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ -
                (h N)⁻¹ * Bp N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ +
                (h N)⁻¹ * (Bp N * B N) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩| +
              |(h N)⁻¹ * (R N * (1 - B N)) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩| := abs_add_le _ _
          _ ≤ (|(h N)⁻¹ * B N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ -
                (h N)⁻¹ * Bp N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩| +
              |(h N)⁻¹ * (Bp N * B N) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩|) +
              |(h N)⁻¹ * (R N * (1 - B N)) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩| := by
                gcongr; exact abs_add_le _ _
          _ ≤ ((|(h N)⁻¹ * B N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩| +
                |(h N)⁻¹ * Bp N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩|) +
              |(h N)⁻¹ * (Bp N * B N) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩|) +
              |(h N)⁻¹ * (R N * (1 - B N)) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩| := by
                gcongr; exact abs_sub _ _
          _ ≤ A₂ * Real.exp (-1 * x) := by dsimp only [A₂]; linarith
      · simp only [abs_zero]; positivity
      · simp only [abs_zero]; positivity
    · intro x hx y hy
      have hterm1 : Tendsto (fun N : ℕ ↦
          stepKernel (B N) (h N) x y - stepKernel (Bp N) (h N) x y) atTop (nhds 0) := by
        have hB : Tendsto (fun N : ℕ ↦ stepKernel (B N) (h N) x y) atTop
            (nhds (Real.airyAi (x + y + s))) := by
          refine (Real.continuous_airyAi.continuousAt.tendsto.comp
            (((hcell_lim x hx).add (hcell_lim y hy)).add tendsto_const_nhds)).congr' ?_
          filter_upwards [hNh_top.eventually (eventually_ge_atTop (x + y + 2))] with N hN
          have hxN : x ≤ (N : ℝ) * h N := by linarith
          have hyN : y ≤ (N : ℝ) * h N := by linarith
          obtain ⟨hix, hmx⟩ := mem_Ioc_of_pos_le (N := N) (hh_pos N) hx hxN
          obtain ⟨hiy, hmy⟩ := mem_Ioc_of_pos_le (N := N) (hh_pos N) hy hyN
          have hsum_lt : cellIdx N (h N) x + cellIdx N (h N) y < N := by
            have h1 : ((cellIdx N (h N) x + cellIdx N (h N) y : ℕ) : ℝ) * h N < (N : ℝ) * h N := by
              push_cast; linarith [hmx.1, hmy.1]
            exact_mod_cast lt_of_mul_lt_mul_right h1 (hh_pos N).le
          have hcx : 0 < x ∧ x ≤ (N : ℝ) * h N ∧ cellIdx N (h N) x < N := ⟨hx, hxN, hix⟩
          have hcy : 0 < y ∧ y ≤ (N : ℝ) * h N ∧ cellIdx N (h N) y < N := ⟨hy, hyN, hiy⟩
          simp only [stepKernel_def, dite_eq_left_of_eq_true (eq_true hcx),
            dite_eq_left_of_eq_true (eq_true hcy),
            B, Matrix.of_apply, b, ite_eq_left_iff.mpr fun hc ↦ (hc hsum_lt).elim]
          rw [← mul_assoc, inv_mul_cancel₀ (hh_pos N).ne', one_mul]
          dsimp only [Function.comp_apply]
          congr 1; push_cast; ring
        have hBp : Tendsto (fun N : ℕ ↦ stepKernel (Bp N) (h N) x y) atTop
            (nhds (Real.airyAi (x + y + s))) := by
          have harg : Tendsto (fun N ↦ (cellIdx N (h N) x : ℝ) * h N +
              (cellIdx N (h N) y : ℝ) * h N + h N + s) atTop (nhds (x + y + s)) := by
            have h0 := (((hcell_lim x hx).add (hcell_lim y hy)).add hh_lim).add
              (tendsto_const_nhds (x := s))
            convert h0 using 1; congr 1; ring
          refine (Real.continuous_airyAi.continuousAt.tendsto.comp harg).congr' ?_
          filter_upwards [hNh_top.eventually (eventually_ge_atTop (x + y + 3))] with N hN
          have hxN : x ≤ (N : ℝ) * h N := by linarith
          have hyN : y ≤ (N : ℝ) * h N := by linarith
          obtain ⟨hix, hmx⟩ := mem_Ioc_of_pos_le (N := N) (hh_pos N) hx hxN
          obtain ⟨hiy, hmy⟩ := mem_Ioc_of_pos_le (N := N) (hh_pos N) hy hyN
          have hsum_lt : cellIdx N (h N) x + cellIdx N (h N) y + 1 < N := by
            have h1 : ((cellIdx N (h N) x + cellIdx N (h N) y + 1 : ℕ) : ℝ) * h N <
                (N : ℝ) * h N := by
              push_cast; linarith [hmx.1, hmy.1, hh_le_one N]
            exact_mod_cast lt_of_mul_lt_mul_right h1 (hh_pos N).le
          have hcx : 0 < x ∧ x ≤ (N : ℝ) * h N ∧ cellIdx N (h N) x < N := ⟨hx, hxN, hix⟩
          have hcy : 0 < y ∧ y ≤ (N : ℝ) * h N ∧ cellIdx N (h N) y < N := ⟨hy, hyN, hiy⟩
          simp only [stepKernel_def, dite_eq_left_of_eq_true (eq_true hcx),
            dite_eq_left_of_eq_true (eq_true hcy),
            Bp, Matrix.of_apply, b, ite_eq_left_iff.mpr fun hc ↦ (hc hsum_lt).elim]
          rw [← mul_assoc, inv_mul_cancel₀ (hh_pos N).ne', one_mul]
          dsimp only [Function.comp_apply]
          congr 1; push_cast; ring
        simpa using hB.sub hBp
      have hterm2 : Tendsto (fun N : ℕ ↦ stepKernel (Bp N * B N) (h N) x y) atTop
          (nhds ((airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ)).re)) := by
        rw [bbp_re_AiK_eq_int_Ioi]
        let F : ℕ → ℝ → ℝ := fun N t ↦
          if ht : 0 < t ∧ t ≤ (N : ℝ) * h N then
            (if cellIdx N (h N) x + cellIdx N (h N) t + 1 < N then
              Real.airyAi (((cellIdx N (h N) x + cellIdx N (h N) t + 1 : ℕ) : ℝ) * h N + s)
            else 0) *
            (if cellIdx N (h N) t + cellIdx N (h N) y < N then
              Real.airyAi (((cellIdx N (h N) t + cellIdx N (h N) y : ℕ) : ℝ) * h N + s) else 0)
          else 0
        have heq_int : ∀ᶠ N : ℕ in atTop,
            stepKernel (Bp N * B N) (h N) x y = ∫ t in Set.Ioi (0 : ℝ), F N t := by
          filter_upwards [hNh_top.eventually (eventually_ge_atTop (max x y + 1))] with N hN
          have hxN : x ≤ (N : ℝ) * h N := by linarith [le_max_left x y]
          have hyN : y ≤ (N : ℝ) * h N := by linarith [le_max_right x y]
          obtain ⟨hix, _⟩ := mem_Ioc_of_pos_le (N := N) (hh_pos N) hx hxN
          obtain ⟨hiy, _⟩ := mem_Ioc_of_pos_le (N := N) (hh_pos N) hy hyN
          have hcx : 0 < x ∧ x ≤ (N : ℝ) * h N ∧ cellIdx N (h N) x < N := ⟨hx, hxN, hix⟩
          have hcy : 0 < y ∧ y ≤ (N : ℝ) * h N ∧ cellIdx N (h N) y < N := ⟨hy, hyN, hiy⟩
          simp only [stepKernel_def, dite_eq_left_of_eq_true (eq_true hcx),
            dite_eq_left_of_eq_true (eq_true hcy), Matrix.mul_apply, Bp, B, Matrix.of_apply]
          let fF : ℕ → ℝ := fun m ↦
            (if cellIdx N (h N) x + m + 1 < N then
              Real.airyAi (((cellIdx N (h N) x + m + 1 : ℕ) : ℝ) * h N + s) else 0) *
            (if m + cellIdx N (h N) y < N then
              Real.airyAi (((m + cellIdx N (h N) y : ℕ) : ℝ) * h N + s) else 0)
          have hsum_eq : (h N)⁻¹ * ∑ j : Fin N,
                b N (cellIdx N (h N) x + j.val + 1) * b N (j.val + cellIdx N (h N) y) =
              ∑ j : Fin N, h N * fF j.val := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [b, fF]
            split_ifs <;> [ (field_simp [(hh_pos N).ne']); simp; simp; simp ]
          rw [hsum_eq, sum_step_eq_integral_Ioc (hh_pos N) fF]
          symm
          have hsub : Set.Ioc 0 ((N : ℝ) * h N) ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ ht.1
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
          congr 1; ext t
          by_cases ht : t ∈ Set.Ioc 0 ((N : ℝ) * h N)
          · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hsub ht)]
            simp [F, fF, ht.1, ht.2]
          · rw [Set.indicator_of_notMem ht]
            by_cases ht0 : 0 < t
            · rw [Set.indicator_of_mem ht0]
              have hnot : ¬ (0 < t ∧ t ≤ (N : ℝ) * h N) := fun h' ↦ ht h'
              simp [F, hnot]
            · rw [Set.indicator_of_notMem ht0]
        have hF_lim : Tendsto (fun N : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), F N t) atTop
            (nhds (∫ t in Set.Ioi (0 : ℝ), Real.airyAi (x + s + t) * Real.airyAi (y + s + t))) := by
          refine tendsto_integral_of_dominated_convergence
            (bound := fun t : ℝ ↦ C1 ^ 2 * Real.exp (2 - 2 * s) * Real.exp (-2 * t)) ?_ ?_ ?_ ?_
          · intro N
            have hpiece : F N = fun t ↦
                ∑ j : Fin N, (Set.Ioc ((j : ℝ) * h N) (((j : ℝ) + 1) * h N)).indicator
                  (fun _ ↦ (if cellIdx N (h N) x + j.val + 1 < N then
                      Real.airyAi (((cellIdx N (h N) x + j.val + 1 : ℕ) : ℝ) * h N + s) else 0) *
                    (if j.val + cellIdx N (h N) y < N then
                      Real.airyAi (((j.val + cellIdx N (h N) y : ℕ) : ℝ) * h N + s) else 0)) t := by
              ext t
              by_cases ht : 0 < t ∧ t ≤ (N : ℝ) * h N
              · obtain ⟨hlt, hm⟩ := mem_Ioc_of_pos_le (N := N) (hh_pos N) ht.1 ht.2
                simp only [F, dite_eq_left_of_eq_true (eq_true ht)]
                symm
                rw [Finset.sum_eq_single ⟨cellIdx N (h N) t, hlt⟩]
                · exact Set.indicator_of_mem hm _
                · intro j _ hj
                  exact Set.indicator_of_notMem
                    (fun h' ↦ hj (Fin.ext (cellIdx_eq_of_mem_Ioc (hh_pos N) j h').symm)) _
                · intro h'; exact absurd (Finset.mem_univ _) h'
              · simp only [F, dite_eq_right_of_eq_false (eq_false ht)]
                symm
                refine Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (fun hm ↦ ht ?_) _
                refine ⟨lt_of_le_of_lt (by positivity) hm.1, hm.2.trans ?_⟩
                have : ((j : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast j.isLt
                nlinarith [hh_pos N]
            rw [hpiece]
            exact (Finset.measurable_sum _ fun j _ ↦
              measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
          · exact (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul _
          · intro N
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            dsimp only [F]
            rw [Real.norm_eq_abs]
            split_ifs with h1 h2 h3
            · have hmt := (mem_Ioc_of_pos_le (N := N) (hh_pos N) h1.1 h1.2).2
              rw [abs_mul]
              have ha := hAi_bound (((cellIdx N (h N) x + cellIdx N (h N) t + 1 : ℕ) : ℝ) * h N + s)
              have hb' := hAi_bound (((cellIdx N (h N) t + cellIdx N (h N) y : ℕ) : ℝ) * h N + s)
              calc |Real.airyAi _| * |Real.airyAi _|
                  ≤ (C1 * Real.exp _) * (C1 * Real.exp _) :=
                    mul_le_mul ha hb' (abs_nonneg _) (by positivity)
                _ = C1 ^ 2 * Real.exp _ := by rw [← mul_assoc, mul_comm _ C1, ← mul_assoc,
                    show C1 * C1 = C1 ^ 2 by ring, mul_assoc, ← Real.exp_add]
                _ ≤ C1 ^ 2 * Real.exp ((2 - 2 * s) + (-2 * t)) := by
                    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
                    push_cast
                    have hix0 : 0 ≤ (cellIdx N (h N) x : ℝ) * h N := by positivity
                    have hiy0 : 0 ≤ (cellIdx N (h N) y : ℝ) * h N := by positivity
                    have hmt' : t ≤ (cellIdx N (h N) t : ℝ) * h N + h N := by linarith [hmt.2]
                    linarith [hh_pos N, hh_le_one N]
                _ = C1 ^ 2 * Real.exp (2 - 2 * s) * Real.exp (-2 * t) := by
                    rw [Real.exp_add]; ring
            · simp only [abs_zero, mul_zero]; positivity
            · simp only [abs_zero, zero_mul]; positivity
            · simp only [abs_zero, mul_zero]; positivity
            · simp only [abs_zero]; positivity
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 < t := ht
            have hev_t : ∀ᶠ N : ℕ in atTop,
                F N t = Real.airyAi ((cellIdx N (h N) x : ℝ) * h N + (cellIdx N (h N) t : ℝ) * h N +
                    h N + s) *
                  Real.airyAi ((cellIdx N (h N) t : ℝ) * h N +
                    (cellIdx N (h N) y : ℝ) * h N + s) := by
              filter_upwards [hNh_top.eventually (eventually_ge_atTop (x + y + t + 3))] with N hN
              have hxN : x ≤ (N : ℝ) * h N := by linarith
              have hyN : y ≤ (N : ℝ) * h N := by linarith
              have htN : t ≤ (N : ℝ) * h N := by linarith
              have hmx := (mem_Ioc_of_pos_le (N := N) (hh_pos N) hx hxN).2
              have hmy := (mem_Ioc_of_pos_le (N := N) (hh_pos N) hy hyN).2
              have hmt := (mem_Ioc_of_pos_le (N := N) (hh_pos N) ht0 htN).2
              have hlt1 : cellIdx N (h N) x + cellIdx N (h N) t + 1 < N := by
                have h1 : ((cellIdx N (h N) x + cellIdx N (h N) t + 1 : ℕ) : ℝ) * h N <
                    (N : ℝ) * h N := by push_cast; linarith [hmx.1, hmt.1, hh_le_one N]
                exact_mod_cast lt_of_mul_lt_mul_right h1 (hh_pos N).le
              have hlt2 : cellIdx N (h N) t + cellIdx N (h N) y < N := by
                have h1 : ((cellIdx N (h N) t + cellIdx N (h N) y : ℕ) : ℝ) * h N <
                    (N : ℝ) * h N := by push_cast; linarith [hmt.1, hmy.1]
                exact_mod_cast lt_of_mul_lt_mul_right h1 (hh_pos N).le
              have hct : 0 < t ∧ t ≤ (N : ℝ) * h N := ⟨ht0, htN⟩
              simp only [F, dite_eq_left_of_eq_true (eq_true hct),
                ite_eq_left_iff.mpr fun hc ↦ (hc hlt1).elim,
                ite_eq_left_iff.mpr fun hc ↦ (hc hlt2).elim]
              congr 2 <;> (push_cast; ring)
            have hlim1 : Tendsto (fun N ↦ Real.airyAi ((cellIdx N (h N) x : ℝ) * h N +
                  (cellIdx N (h N) t : ℝ) * h N + h N + s)) atTop
                (nhds (Real.airyAi (x + s + t))) := by
              have harg : Tendsto (fun N ↦ (cellIdx N (h N) x : ℝ) * h N +
                  (cellIdx N (h N) t : ℝ) * h N + h N + s) atTop (nhds (x + s + t)) := by
                have h0 := (((hcell_lim x hx).add (hcell_lim t ht0)).add hh_lim).add
                  (tendsto_const_nhds (x := s))
                convert h0 using 1; congr 1; ring
              exact Real.continuous_airyAi.continuousAt.tendsto.comp harg
            have hlim2 : Tendsto (fun N ↦ Real.airyAi ((cellIdx N (h N) t : ℝ) * h N +
                  (cellIdx N (h N) y : ℝ) * h N + s)) atTop
                (nhds (Real.airyAi (y + s + t))) := by
              have harg : Tendsto (fun N ↦ (cellIdx N (h N) t : ℝ) * h N +
                  (cellIdx N (h N) y : ℝ) * h N + s) atTop (nhds (y + s + t)) := by
                have h0 := ((hcell_lim t ht0).add (hcell_lim y hy)).add
                  (tendsto_const_nhds (x := s))
                convert h0 using 1; congr 1; ring
              exact Real.continuous_airyAi.continuousAt.tendsto.comp harg
            exact (hlim1.mul hlim2).congr' (hev_t.mono fun _ hN ↦ hN.symm)
        exact hF_lim.congr' (heq_int.mono fun _ hN ↦ hN.symm)
      have hterm3 : Tendsto (fun N : ℕ ↦ stepKernel (R N * (1 - B N)) (h N) x y) atTop
          (nhds (Real.airyAi (x + s) * (1 - ∫ u in Set.Ioi (y + s), Real.airyAi u))) := by
        let G : ℕ → ℝ → ℝ := fun N t ↦
          if ht : 0 < t ∧ t ≤ (N : ℝ) * h N then
            if cellIdx N (h N) t + cellIdx N (h N) y < N then
              Real.airyAi (((cellIdx N (h N) t + cellIdx N (h N) y : ℕ) : ℝ) * h N + s)
            else 0
          else 0
        have heq_prod : ∀ᶠ N : ℕ in atTop,
            stepKernel (R N * (1 - B N)) (h N) x y =
              Real.airyAi ((cellIdx N (h N) x : ℝ) * h N + s) *
                (1 - ∫ t in Set.Ioi (0 : ℝ), G N t) := by
          filter_upwards [hNh_top.eventually (eventually_ge_atTop (max x y + 1))] with N hN
          have hxN : x ≤ (N : ℝ) * h N := by linarith [le_max_left x y]
          have hyN : y ≤ (N : ℝ) * h N := by linarith [le_max_right x y]
          obtain ⟨hix, _⟩ := mem_Ioc_of_pos_le (N := N) (hh_pos N) hx hxN
          obtain ⟨hiy, _⟩ := mem_Ioc_of_pos_le (N := N) (hh_pos N) hy hyN
          have hcx : 0 < x ∧ x ≤ (N : ℝ) * h N ∧ cellIdx N (h N) x < N := ⟨hx, hxN, hix⟩
          have hcy : 0 < y ∧ y ≤ (N : ℝ) * h N ∧ cellIdx N (h N) y < N := ⟨hy, hyN, hiy⟩
          simp only [stepKernel_def, dite_eq_left_of_eq_true (eq_true hcx),
            dite_eq_left_of_eq_true (eq_true hcy)]
          have hentry : (R N * (1 - B N)) ⟨cellIdx N (h N) x, hix⟩ ⟨cellIdx N (h N) y, hiy⟩ =
              b N (cellIdx N (h N) x) * (1 - ∑ j : Fin N, b N (j.val + cellIdx N (h N) y)) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply]
            simp only [R, B, Matrix.of_apply]; rw [← Finset.mul_sum]; ring
          rw [hentry, ← mul_assoc]
          have hb_x : (h N)⁻¹ * b N (cellIdx N (h N) x) =
              Real.airyAi ((cellIdx N (h N) x : ℝ) * h N + s) := by
            simp only [b, ite_eq_left_iff.mpr fun hc ↦ (hc hix).elim]
            rw [← mul_assoc, inv_mul_cancel₀ (hh_pos N).ne', one_mul]
          rw [hb_x]
          congr 2
          let fG : ℕ → ℝ := fun m ↦
            if m + cellIdx N (h N) y < N then
              Real.airyAi (((m + cellIdx N (h N) y : ℕ) : ℝ) * h N + s)
            else 0
          have hsum_eq : ∑ j : Fin N, b N (j.val + cellIdx N (h N) y) =
              ∑ j : Fin N, h N * fG j.val := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [b, fG]; split_ifs <;> simp
          rw [hsum_eq, sum_step_eq_integral_Ioc (hh_pos N) fG]
          symm
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
          congr 1; ext t
          by_cases ht : t ∈ Set.Ioc 0 ((N : ℝ) * h N)
          · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht.1]
            simp [G, fG, ht.1, ht.2]
          · rw [Set.indicator_of_notMem ht]
            by_cases ht0 : 0 < t
            · rw [Set.indicator_of_mem ht0]
              have hnot : ¬ (0 < t ∧ t ≤ (N : ℝ) * h N) := fun h' ↦ ht h'
              simp [G, hnot]
            · rw [Set.indicator_of_notMem ht0]
        have hG_lim : Tendsto (fun N : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), G N t) atTop
            (nhds (∫ u in Set.Ioi (y + s), Real.airyAi u)) := by
          have hshift_int : ∫ u in Set.Ioi (y + s), Real.airyAi u =
              ∫ t in Set.Ioi (0 : ℝ), Real.airyAi (t + (y + s)) := by
            have h := (measurePreserving_add_right volume (y + s)).setIntegral_preimage_emb
              (MeasurableEquiv.addRight (y + s)).measurableEmbedding Real.airyAi (Set.Ioi (y + s))
            have hpre : (fun t : ℝ ↦ t + (y + s)) ⁻¹' Set.Ioi (y + s) = Set.Ioi 0 := by
              ext t; simp
            rw [hpre] at h; exact h.symm
          rw [hshift_int]
          refine tendsto_integral_of_dominated_convergence
            (bound := fun t : ℝ ↦ C1 * Real.exp (1 - s) * Real.exp (-t)) ?_ ?_ ?_ ?_
          · intro N
            have hpiece : G N = fun t ↦
                ∑ j : Fin N, (Set.Ioc ((j : ℝ) * h N) (((j : ℝ) + 1) * h N)).indicator
                  (fun _ ↦ if j.val + cellIdx N (h N) y < N then
                    Real.airyAi (((j.val + cellIdx N (h N) y : ℕ) : ℝ) * h N + s) else 0) t := by
              ext t
              by_cases ht : 0 < t ∧ t ≤ (N : ℝ) * h N
              · obtain ⟨hlt, hm⟩ := mem_Ioc_of_pos_le (N := N) (hh_pos N) ht.1 ht.2
                simp only [G, dite_eq_left_of_eq_true (eq_true ht)]
                symm
                rw [Finset.sum_eq_single ⟨cellIdx N (h N) t, hlt⟩]
                · exact Set.indicator_of_mem hm _
                · intro j _ hj
                  exact Set.indicator_of_notMem
                    (fun h' ↦ hj (Fin.ext (cellIdx_eq_of_mem_Ioc (hh_pos N) j h').symm)) _
                · intro h'; exact absurd (Finset.mem_univ _) h'
              · simp only [G, dite_eq_right_of_eq_false (eq_false ht)]
                symm
                refine Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (fun hm ↦ ht ?_) _
                refine ⟨lt_of_le_of_lt (by positivity) hm.1, hm.2.trans ?_⟩
                have : ((j : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast j.isLt
                nlinarith [hh_pos N]
            rw [hpiece]
            exact (Finset.measurable_sum _ fun j _ ↦
              measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
          · exact ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul
              (C1 * Real.exp (1 - s))).congr (.of_forall fun t ↦ by ring_nf)
          · intro N
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            dsimp only [G]
            rw [Real.norm_eq_abs]
            split_ifs with h1 h2
            · have hmt := (mem_Ioc_of_pos_le (N := N) (hh_pos N) h1.1 h1.2).2
              calc |Real.airyAi _|
                  ≤ C1 * Real.exp
                      (-(((cellIdx N (h N) t + cellIdx N (h N) y : ℕ) : ℝ) * h N + s)) :=
                    hAi_bound _
                _ ≤ C1 * Real.exp ((1 - s) + (-t)) := by
                    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
                    push_cast
                    have hiy0 : 0 ≤ (cellIdx N (h N) y : ℝ) * h N := by positivity
                    have hmt' : t ≤ (cellIdx N (h N) t : ℝ) * h N + h N := by linarith [hmt.2]
                    linarith [hh_le_one N]
                _ = C1 * Real.exp (1 - s) * Real.exp (-t) := by rw [Real.exp_add]; ring
            · simp only [abs_zero]; positivity
            · simp only [abs_zero]; positivity
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 < t := ht
            have hev_t : ∀ᶠ N : ℕ in atTop,
                G N t = Real.airyAi ((cellIdx N (h N) t : ℝ) * h N +
                  (cellIdx N (h N) y : ℝ) * h N + s) := by
              filter_upwards [hNh_top.eventually (eventually_ge_atTop (y + t + 2))] with N hN
              have hyN : y ≤ (N : ℝ) * h N := by linarith
              have htN : t ≤ (N : ℝ) * h N := by linarith
              have hmy := (mem_Ioc_of_pos_le (N := N) (hh_pos N) hy hyN).2
              have hmt := (mem_Ioc_of_pos_le (N := N) (hh_pos N) ht0 htN).2
              have hlt : cellIdx N (h N) t + cellIdx N (h N) y < N := by
                have h1 : ((cellIdx N (h N) t + cellIdx N (h N) y : ℕ) : ℝ) * h N <
                    (N : ℝ) * h N := by push_cast; linarith [hmt.1, hmy.1]
                exact_mod_cast lt_of_mul_lt_mul_right h1 (hh_pos N).le
              have hct : 0 < t ∧ t ≤ (N : ℝ) * h N := ⟨ht0, htN⟩
              simp only [G, dite_eq_left_of_eq_true (eq_true hct),
                ite_eq_left_iff.mpr fun hc ↦ (hc hlt).elim]
              congr 1; push_cast; ring
            have harg : Tendsto (fun N ↦ (cellIdx N (h N) t : ℝ) * h N +
                (cellIdx N (h N) y : ℝ) * h N + s) atTop (nhds (t + (y + s))) := by
              have h0 := ((hcell_lim t ht0).add (hcell_lim y hy)).add (tendsto_const_nhds (x := s))
              convert h0 using 1; congr 1; ring
            have hlim := Real.continuous_airyAi.continuousAt.tendsto.comp harg
            exact hlim.congr' (hev_t.mono fun _ hN ↦ hN.symm)
        have hAi_x := Real.continuous_airyAi.continuousAt.tendsto.comp
          ((hcell_lim x hx).add (tendsto_const_nhds (x := s)))
        exact (hAi_x.mul (tendsto_const_nhds.sub hG_lim)).congr'
          (heq_prod.mono fun _ hN ↦ hN.symm)
      have htot := ((hterm1.add hterm2).add hterm3)
      rw [zero_add] at htot
      refine htot.congr fun N ↦ ?_
      simp only [stepKernel_def, M₂]
      split_ifs with h1 h2
      · simp only [Matrix.add_apply, Matrix.sub_apply]; ring
      · ring
      · ring
  have hsq_lim :
      Tendsto (fun N : ℕ ↦ bbpFredDet (stepKernel (M₂ N) (h N)) 0) atTop
        (nhds ((tracyWidomGOECdf s) ^ 2)) := by
    have hpow := hstepB_lim.pow 2
    refine hpow.congr fun N ↦ ?_
    rw [fredholmDet_stepKernel_eq_det_one_sub (B N) (hh_pos N),
      fredholmDet_stepKernel_eq_det_one_sub (M₂ N) (hh_pos N), hdet_sq N]
  exact tendsto_nhds_unique hstepM2_lim hsq_lim

end ProbabilityTheory
