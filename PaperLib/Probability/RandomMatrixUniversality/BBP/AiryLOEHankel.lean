module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.AiryFredholm
public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreLOEDet

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Discrete Hankel LOE Matrix Identity and Complex Polynomial Fredholm Determinants

Helper infrastructure for `AiryLOEIdentity`:
* `ProbabilityTheory.hankel_loe_matrix_det`: exact discrete Hankel LOE determinant identity.
* `ProbabilityTheory.fredholmDetCPoly`, `ProbabilityTheory.differentiable_fredholmDetCPoly`:
  entire complex Fredholm determinants for polynomial-in-`z` kernels with row-exponential decay.
* `ProbabilityTheory.isUnit_det_one_sub_and_bound`, `ProbabilityTheory.geom_sum_exp_step_le`,
  `ProbabilityTheory.abs_airyAi_sub_le`: matrix invertibility and Airy discretization bounds.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Topology

namespace ProbabilityTheory

/-- Exact discrete Hankel LOE matrix determinant identity. -/
theorem hankel_loe_matrix_det {N : ℕ} (hN : 1 ≤ N) (b : ℕ → ℝ)
    (hb : ∀ m ≥ N - 1, b m = 0)
    (hB_unit : IsUnit (1 - Matrix.of (fun i j : Fin N ↦ b (i.val + j.val))).det)
    (hA_unit : IsUnit
      ((1 : Matrix (Fin N) (Fin N) ℝ) + Matrix.of (fun i j : Fin N ↦ b (i.val + j.val + 1)) -
        (1 / 2 : ℝ) • Matrix.of (fun (i : Fin N) (_ : Fin N) ↦ b i.val)).det) :
    let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ b (i.val + j.val)
    let Bp : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ b (i.val + j.val + 1)
    let R : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i _ ↦ b i.val
    let r : Fin N → ℝ := fun i ↦ b i.val
    let A : Matrix (Fin N) (Fin N) ℝ := 1 + Bp - (1 / 2 : ℝ) • R
    let u : Fin N → ℝ := Bp.mulVec r - ((1 / 2 : ℝ) * ∑ i : Fin N, b i.val) • r
    let v : Fin N → ℝ := B.mulVec (fun _ ↦ 1)
    let f : Fin N → ℝ := (1 - B)⁻¹.mulVec (fun _ ↦ 1)
    (-(1 / 2 : ℝ) * ∑ i : Fin N, b i.val) * (A * (1 - B)).det +
        (A * (1 - B) - (1 / 2 : ℝ) • Matrix.vecMulVec u v).det =
      (1 - B).det ^ 2 *
        (1 + (1 / 4 : ℝ) * ∑ i : Fin (N - 1),
          (f ⟨i.val, by omega⟩ - f ⟨i.val + 1, by omega⟩) ^ 2) := by
  intro B Bp R r A u v f
  let ones : Fin N → ℝ := fun _ ↦ 1
  let J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ if i ≤ j then 1 else 0
  have hJ_tri : J.BlockTriangular id := fun i j hij ↦ by
    simp only [J, Matrix.of_apply]
    exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hij h).elim
  have hJ_det : J.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hJ_tri]; simp [J]
  have hJ_unit : IsUnit J.det := by rw [hJ_det]; exact isUnit_one
  have hcomm : J * (R - Bp) = B * J := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.sub_apply, J, B, Bp, R, Matrix.of_apply]
    have hL : ∑ s : Fin N, (if i ≤ s then (1 : ℝ) else 0) * (b s.val - b (s.val + k.val + 1)) =
        (∑ s ∈ Finset.Ico i.val N, b s) - ∑ s ∈ Finset.Ico i.val N, b (s + k.val + 1) := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∑ s : Fin N, (if i ≤ s then (1 : ℝ) else 0) * (b s.val - b (s.val + k.val + 1)) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ i ≤ s), (b s.val - b (s.val + k.val + 1)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
      rw [h1]
      refine Finset.sum_nbij Fin.val (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
        (fun _ _ ↦ rfl)
      · rw [Finset.mem_filter] at hs; exact Finset.mem_Ico.mpr ⟨hs.2, s.isLt⟩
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
    have hshift : ∑ s ∈ Finset.Ico i.val N, b (s + k.val + 1) =
        ∑ m ∈ Finset.Ico (i.val + k.val + 1) (N + k.val + 1), b m := by
      refine Finset.sum_nbij (fun s ↦ s + k.val + 1) (fun s hs ↦ ?_)
        (fun _ _ _ _ h ↦ by dsimp only at h; omega) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Ico] at hs ⊢; omega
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
  let M : Matrix (Fin N) (Fin N) ℝ := 1 + Bp - R
  have hsim : J * M = (1 - B) * J := by
    calc J * M = J - J * (R - Bp) := by dsimp [M]; noncomm_ring
      _ = J - B * J := by rw [hcomm]
      _ = (1 - B) * J := by noncomm_ring
  have hM_det : M.det = (1 - B).det := by
    have h := congrArg Matrix.det hsim
    rw [Matrix.det_mul, Matrix.det_mul, hJ_det, one_mul, mul_one] at h
    exact h
  have hB_ne : (1 - B).det ≠ 0 := hB_unit.ne_zero
  have hA_ne : A.det ≠ 0 := hA_unit.ne_zero
  have hM_unit : IsUnit M.det := hM_det ▸ hB_unit
  have hB_symm : Bᵀ = B := by ext i j; simp [B, add_comm]
  have h1B_inv_mul : (1 - B) * (1 - B)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hB_unit
  have h1B_mul_inv : (1 - B)⁻¹ * (1 - B) = 1 := Matrix.nonsing_inv_mul _ hB_unit
  have hA_inv_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hA_unit
  have hA_mul_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hA_unit
  have hf_eq : (1 - B).mulVec f = ones := by
    dsimp only [f, ones]
    rw [Matrix.mulVec_mulVec, h1B_inv_mul, Matrix.one_mulVec]
  have hf_rec (i : Fin N) : f i = 1 + (B.mulVec f) i := by
    have h := congr_fun hf_eq i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h
    dsimp only [ones] at h; linarith
  have hf_last : f ⟨N - 1, by omega⟩ = 1 := by
    rw [hf_rec]
    have hzero : (B.mulVec f) ⟨N - 1, by omega⟩ = 0 := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [B, Matrix.of_apply, hb (N - 1 + j.val) (by omega), zero_mul]
    rw [hzero, add_zero]
  have hf_zero : f ⟨0, by omega⟩ - 1 = dotProduct f r := by
    rw [hf_rec ⟨0, by omega⟩]
    simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, zero_add, r]
    have hcomm_sum : ∑ j : Fin N, b j.val * f j = ∑ j : Fin N, f j * b j.val :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith
  have hJr : J.mulVec r = v := by
    ext i
    simp only [J, v, B, r, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one]
    have h1 : ∑ j : Fin N, (if i ≤ j then (1 : ℝ) else 0) * b j.val =
        ∑ m ∈ Finset.Ico i.val N, b m := by
      have hf1 : ∑ j : Fin N, (if i ≤ j then (1 : ℝ) else 0) * b j.val =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i ≤ j), b j.val := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      rw [hf1]
      refine Finset.sum_nbij Fin.val (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
        (fun _ _ ↦ rfl)
      · rw [Finset.mem_filter] at hj; exact Finset.mem_Ico.mpr ⟨hj.2, j.isLt⟩
      · simp only [Finset.mem_coe, Finset.mem_Ico] at hm
        exact ⟨⟨m, hm.2⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩), rfl⟩
    have h2 : ∑ j : Fin N, b (i.val + j.val) = ∑ m ∈ Finset.Ico i.val (i.val + N), b m := by
      refine Finset.sum_nbij (fun j : Fin N ↦ i.val + j.val) (fun j _ ↦ ?_)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by dsimp only at h; omega)) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
      · exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by have := j.isLt; omega⟩
      · simp only [Finset.mem_coe, Finset.mem_Ico] at hm
        exact ⟨⟨m - i.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
    rw [h1, h2]
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right (Nat.le_add_left N i.val))
      fun m hm hnot ↦ ?_
    rw [Finset.mem_Ico] at hm hnot
    exact hb m (by omega)
  let w : Fin N → ℝ := fun i ↦ if h : i.val + 1 < N then f i - f ⟨i.val + 1, h⟩ else 0
  let gF : ℕ → ℝ := fun m ↦ if h : m < N then f ⟨m, h⟩ else 0
  have hJw : J.mulVec w = f - ones := by
    ext i
    simp only [J, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, ones]
    have hfilt : ∑ j : Fin N, (if i ≤ j then (1 : ℝ) else 0) * w j =
        ∑ j ∈ Finset.Ico i.val (N - 1), (gF j - gF (j + 1)) := by
      have hf1 : ∑ j : Fin N, (if i ≤ j then (1 : ℝ) else 0) * w j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i ≤ j ∧ j.val + 1 < N),
            (gF j.val - gF (j.val + 1)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [w, gF]
        by_cases h1 : i ≤ j
        · by_cases h2 : j.val + 1 < N
          · simp [h1, h2, j.isLt]
          · simp [h1, h2]
        · simp [h1]
      rw [hf1]
      refine Finset.sum_nbij Fin.val (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
        (fun _ _ ↦ rfl)
      · rw [Finset.mem_filter] at hj; exact Finset.mem_Ico.mpr ⟨hj.2.1, by omega⟩
      · simp only [Finset.mem_coe, Finset.mem_Ico] at hm
        refine ⟨⟨m, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hm.1, by dsimp; omega⟩), rfl⟩
    rw [hfilt]
    have hle : i.val ≤ N - 1 := by have := i.isLt; omega
    have hshift_tel :
        ∑ j ∈ Finset.Ico i.val (N - 1), (gF j - gF (j + 1)) =
          ∑ k ∈ Finset.range ((N - 1) - i.val), (-gF (i.val + (k + 1)) - -gF (i.val + k)) := by
      refine Finset.sum_nbij (fun j ↦ j - i.val) (fun j hj ↦ ?_)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          dsimp only at h
          simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun k hk ↦ ?_) (fun j hj ↦ ?_)
      · rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · simp only [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨i.val + k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), by dsimp only; omega⟩
      · rw [Finset.mem_Ico] at hj
        rw [show i.val + (j - i.val + 1) = j + 1 by omega, show i.val + (j - i.val) = j by omega]
        ring
    rw [hshift_tel, Finset.sum_range_sub (fun k ↦ -gF (i.val + k))]
    rw [add_zero, show i.val + (N - 1 - i.val) = N - 1 by omega]
    simp only [gF, i.isLt, show N - 1 < N by omega, ↓reduceDIte, hf_last]
    ring
  have hMw : M.mulVec w = r := by
    have h1 : J.mulVec (M.mulVec w) = J.mulVec r := by
      rw [Matrix.mulVec_mulVec, hsim, ← Matrix.mulVec_mulVec, hJw, Matrix.mulVec_sub, hf_eq,
        Matrix.sub_mulVec, Matrix.one_mulVec, hJr]
      ext i; simp [v, ones]
    calc M.mulVec w
        = (J⁻¹ * J).mulVec (M.mulVec w) := by
            rw [Matrix.nonsing_inv_mul _ hJ_unit, Matrix.one_mulVec]
      _ = J⁻¹.mulVec (J.mulVec (M.mulVec w)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = J⁻¹.mulVec (J.mulVec r) := congrArg _ h1
      _ = (J⁻¹ * J).mulVec r := Matrix.mulVec_mulVec _ _ _
      _ = r := by rw [Matrix.nonsing_inv_mul _ hJ_unit, Matrix.one_mulVec]
  have hones_w : dotProduct ones w = f ⟨0, by omega⟩ - 1 := by
    have h0 := congr_fun hJw ⟨0, by omega⟩
    simp only [J, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, ones] at h0 ⊢
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h0
    have hle : (⟨0, by omega⟩ : Fin N) ≤ j := Nat.zero_le j.val
    simp [hle]
  have hAw : A.mulVec w = ((1 + f ⟨0, by omega⟩) / 2) • r := by
    have hA_eq : A = M + (1 / 2 : ℝ) • R := by dsimp [A, M]; ext i j; simp; ring
    have hRw : R.mulVec w = (dotProduct ones w) • r := by
      ext i
      simp only [R, r, ones, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul, one_mul]
      rw [← Finset.mul_sum]; ring
    rw [hA_eq, Matrix.add_mulVec, Matrix.smul_mulVec, hMw, hRw, hones_w]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hA_det : A.det = (1 - B).det * ((1 + f ⟨0, by omega⟩) / 2) := by
    have hA_rk : A = M + Matrix.vecMulVec ((1 / 2 : ℝ) • r) ones := by
      ext i j; simp [A, M, R, r, ones, Matrix.vecMulVec_apply]; ring
    rw [hA_rk, det_add_vecMulVec, hM_det]
    have hadj_r : M.adjugate.mulVec ((1 / 2 : ℝ) • r) = ((1 - B).det / 2) • w := by
      have h1 : M.adjugate.mulVec r = (1 - B).det • w := by
        rw [← hMw, Matrix.mulVec_mulVec, Matrix.adjugate_mul, hM_det, Matrix.smul_mulVec,
          Matrix.one_mulVec]
      rw [Matrix.mulVec_smul, h1, smul_smul]; congr 1; ring
    rw [hadj_r, dotProduct_smul, smul_eq_mul, hones_w]; ring
  have h1f0_ne : 1 + f ⟨0, by omega⟩ ≠ 0 := by
    intro h0
    rw [h0, zero_div, mul_zero] at hA_det
    exact hA_ne hA_det
  have hAinv_r : A⁻¹.mulVec r = (2 / (1 + f ⟨0, by omega⟩)) • w := by
    have h1 := congrArg (A⁻¹.mulVec ·) hAw
    rw [Matrix.mulVec_mulVec, hA_mul_inv, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    ext i
    have hi := congr_fun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp [h1f0_ne] at hi ⊢
    linarith
  have hu_eq : u = (A - 1).mulVec r := by
    ext i
    have hRr : (R.mulVec r) i = b i.val * ∑ j : Fin N, b j.val := by
      simp only [R, r, Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.mul_sum]
    have hA1 : A - 1 = Bp - (1 / 2 : ℝ) • R := by dsimp [A]; abel
    rw [hA1, Matrix.sub_mulVec, Matrix.smul_mulVec]
    simp only [u, r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hRr]
    ring
  have hAinv_u : A⁻¹.mulVec u = r - (2 / (1 + f ⟨0, by omega⟩)) • w := by
    rw [hu_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      hA_mul_inv, Matrix.one_mulVec, hAinv_r]
  have h1B_v : (1 - B)⁻¹.mulVec v = f - ones := by
    have h1 : (1 - B).mulVec (f - ones) = v := by
      rw [Matrix.mulVec_sub, hf_eq, Matrix.sub_mulVec, Matrix.one_mulVec]
      ext i; simp [v, ones]
    rw [← h1, Matrix.mulVec_mulVec, h1B_mul_inv, Matrix.one_mulVec]
  have hdet_P :
      (A * (1 - B) - (1 / 2 : ℝ) • Matrix.vecMulVec u v).det =
        A.det * (1 - B).det *
          (1 - (1 / 2 : ℝ) * dotProduct (f - ones) (r - (2 / (1 + f ⟨0, by omega⟩)) • w)) := by
    have hrew : A * (1 - B) - (1 / 2 : ℝ) • Matrix.vecMulVec u v =
        A * (1 - B) + Matrix.vecMulVec ((-(1 / 2 : ℝ)) • u) v := by
      ext i j; simp [Matrix.vecMulVec_apply]; ring
    rw [hrew, det_add_vecMulVec, Matrix.det_mul]
    have hX_unit : IsUnit (A * (1 - B)).det := by
      rw [Matrix.det_mul]; exact hA_unit.mul hB_unit
    have hadj : (A * (1 - B)).adjugate = (A.det * (1 - B).det) • ((1 - B)⁻¹ * A⁻¹) := by
      have hinv : (A * (1 - B))⁻¹ = (1 - B)⁻¹ * A⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        calc (A * (1 - B)) * ((1 - B)⁻¹ * A⁻¹)
            = A * ((1 - B) * (1 - B)⁻¹) * A⁻¹ := by noncomm_ring
          _ = A * 1 * A⁻¹ := by rw [h1B_inv_mul]
          _ = 1 := by rw [Matrix.mul_one, hA_inv_mul]
      have h2 := Matrix.mul_nonsing_inv (A * (1 - B)) hX_unit
      calc (A * (1 - B)).adjugate
          = (A * (1 - B))⁻¹ * ((A * (1 - B)) * (A * (1 - B)).adjugate) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hX_unit, Matrix.one_mul]
        _ = (A * (1 - B))⁻¹ * ((A * (1 - B)).det • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
              rw [Matrix.mul_adjugate]
        _ = (A.det * (1 - B).det) • ((1 - B)⁻¹ * A⁻¹) := by
              rw [Matrix.mul_smul, Matrix.mul_one, hinv, Matrix.det_mul]
    have hvec : (A * (1 - B)).adjugate.mulVec ((-(1 / 2 : ℝ)) • u) =
        (-(1 / 2 : ℝ) * (A.det * (1 - B).det)) •
          ((1 - B)⁻¹.mulVec (r - (2 / (1 + f ⟨0, by omega⟩)) • w)) := by
      rw [hadj, Matrix.mulVec_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hAinv_u, smul_smul]
    rw [hvec, dotProduct_smul, smul_eq_mul]
    have hdot_symm :
        dotProduct v ((1 - B)⁻¹.mulVec (r - (2 / (1 + f ⟨0, by omega⟩)) • w)) =
          dotProduct (f - ones) (r - (2 / (1 + f ⟨0, by omega⟩)) • w) := by
      have h1B_inv_symm : ((1 - B)⁻¹)ᵀ = (1 - B)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_one, hB_symm]
      calc dotProduct v ((1 - B)⁻¹.mulVec (r - (2 / (1 + f ⟨0, by omega⟩)) • w))
          = dotProduct (((1 - B)⁻¹)ᵀ.mulVec v) (r - (2 / (1 + f ⟨0, by omega⟩)) • w) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct (f - ones) (r - (2 / (1 + f ⟨0, by omega⟩)) • w) := by
            rw [h1B_inv_symm, h1B_v]
    rw [hdot_symm]; ring
  let S : ℝ := ∑ i : Fin (N - 1), (f ⟨i.val, by omega⟩ - f ⟨i.val + 1, by omega⟩) ^ 2
  have hfw : 2 * dotProduct f w = f ⟨0, by omega⟩ ^ 2 - 1 + S := by
    by_cases hN2 : 2 ≤ N
    · have h1 : 2 * dotProduct f w =
          ∑ i : Fin (N - 1),
            ((f ⟨i.val, by omega⟩ ^ 2 - f ⟨i.val + 1, by omega⟩ ^ 2) +
              (f ⟨i.val, by omega⟩ - f ⟨i.val + 1, by omega⟩) ^ 2) := by
        rw [dotProduct, Finset.mul_sum]
        have hfilt :
            ∑ i : Fin N, 2 * (f i * w i) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val + 1 < N),
                2 * (gF i.val * (gF i.val - gF (i.val + 1))) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [w, gF]
          by_cases hlt : i.val + 1 < N
          · simp [hlt, i.isLt]
          · simp [hlt]
        rw [hfilt]
        refine Finset.sum_nbij'
          (fun i : Fin N ↦ ⟨min i.val (N - 2), by omega⟩)
          (fun j : Fin (N - 1) ↦ ⟨j.val, by omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun i hi ↦ by
            rw [Finset.mem_filter] at hi
            exact Fin.ext (Nat.min_eq_left (by omega)))
          (fun j _ ↦ by
            have hj : j.val < N - 1 := j.isLt
            exact Fin.ext (Nat.min_eq_left (show j.val ≤ N - 2 by omega)))
          (fun i hi ↦ ?_)
        rw [Finset.mem_filter] at hi
        have hmin : min i.val (N - 2) = i.val := Nat.min_eq_left (by omega)
        have h1' : i.val < N := i.isLt
        have h2' : i.val + 1 < N := hi.2
        simp only [gF, h1', h2', hmin, ↓reduceDIte]
        ring
      rw [h1, Finset.sum_add_distrib]
      congr 1
      let g : ℕ → ℝ := fun m ↦ if h : m < N then f ⟨m, h⟩ ^ 2 else 0
      have hcongr :
          ∑ i : Fin (N - 1), (f ⟨i.val, by omega⟩ ^ 2 - f ⟨i.val + 1, by omega⟩ ^ 2) =
            ∑ i ∈ Finset.range (N - 1), (g i - g (i + 1)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : i.val < N := by omega
        have h2 : i.val + 1 < N := by omega
        simp [g, h1, h2]
      rw [hcongr]
      have htel := Finset.sum_range_sub (fun m ↦ -g m) (N - 1)
      have hrew : ∑ i ∈ Finset.range (N - 1), (g i - g (i + 1)) =
          ∑ i ∈ Finset.range (N - 1), (-g (i + 1) - -g i) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew, htel]
      simp only [g, show 0 < N by omega, show N - 1 < N by omega, ↓reduceDIte, hf_last, one_pow]
      ring
    · have hN1 : N = 1 := by omega
      have hS0 : S = 0 := Finset.sum_eq_zero fun i _ ↦ by have := i.isLt; omega
      have hw0 : ∀ i : Fin N, w i = 0 := fun i ↦ by
        dsimp only [w]; rw [dite_eq_right_iff.mpr fun h ↦ by omega]
      have hf0 : f ⟨0, by omega⟩ = 1 := by
        have hidx : (⟨0, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by omega)
        rwa [hidx]
      simp [dotProduct, hw0, hf0, hS0]
  have hdot_expand :
      dotProduct (f - ones) (r - (2 / (1 + f ⟨0, by omega⟩)) • w) =
        (f ⟨0, by omega⟩ - 1 - ∑ i : Fin N, b i.val) -
          (1 / (1 + f ⟨0, by omega⟩)) * ((f ⟨0, by omega⟩ - 1) ^ 2 + S) := by
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← hf_zero, hones_w]
    have hones_r : dotProduct ones r = ∑ i : Fin N, b i.val := by
      simp [dotProduct, ones, r]
    rw [hones_r]
    have hfw' : dotProduct f w = (f ⟨0, by omega⟩ ^ 2 - 1 + S) / 2 := by linarith
    rw [hfw']
    field_simp [h1f0_ne]; ring
  rw [hdet_P, Matrix.det_mul, hA_det, hdot_expand]
  field_simp [h1f0_ne]
  ring

/-! ### Complex polynomial-in-`z` Fredholm determinants and analytic continuation -/

private lemma norm_det_le_of_row_bound_complex {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ}
    {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (hM : ∀ i j, ‖M i j‖ ≤ w i) :
    ‖M.det‖ ≤ (k : ℝ) ^ ((k : ℝ) / 2) * ∏ i : Fin k, w i := by
  let b := EuclideanSpace.basisFun (Fin k) ℂ
  let v : Fin k → EuclideanSpace ℂ (Fin k) := fun i ↦ WithLp.toLp 2 (M i)
  have h := OrthonormalBasis.norm_det_le_prod_norm b v
  have hdet : b.toBasis.det v = M.det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose M]
    congr 1
  have hnorm (i : Fin k) : ‖v i‖ = Real.sqrt (∑ j : Fin k, ‖M i j‖ ^ 2) := by
    simp [v, EuclideanSpace.norm_eq]
  rw [hdet] at h
  calc ‖M.det‖
      ≤ ∏ i : Fin k, Real.sqrt (∑ j : Fin k, ‖M i j‖ ^ 2) := by simpa only [hnorm] using h
    _ ≤ ∏ i : Fin k, (Real.sqrt (k : ℝ) * w i) := by
        gcongr with i
        have hsum : ∑ j : Fin k, ‖M i j‖ ^ 2 ≤ (k : ℝ) * w i ^ 2 := by
          calc ∑ j : Fin k, ‖M i j‖ ^ 2
              ≤ ∑ _j : Fin k, w i ^ 2 := Finset.sum_le_sum fun j _ ↦
                pow_le_pow_left₀ (norm_nonneg _) (hM i j) 2
            _ = (k : ℝ) * w i ^ 2 := by simp
        calc Real.sqrt (∑ j : Fin k, ‖M i j‖ ^ 2)
            ≤ Real.sqrt ((k : ℝ) * w i ^ 2) := Real.sqrt_le_sqrt hsum
          _ = Real.sqrt (k : ℝ) * w i := by
              rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq (hw i)]
    _ = (k : ℝ) ^ ((k : ℝ) / 2) * ∏ i : Fin k, w i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
        congr 2; ring

/-- `k`-th term of the complex polynomial-in-`z` Fredholm determinant series. -/
def fredholmTermCPoly (K₁ K₂ K₃ : ℝ → ℝ → ℝ) (s : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
    ∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Ioi s),
      (Matrix.of fun i j : Fin k ↦
        z * (K₁ (x i) (x j) : ℂ) + z ^ 2 * (K₂ (x i) (x j) : ℂ) +
          z ^ 3 * (K₃ (x i) (x j) : ℂ)).det ∂volume

/-- Complex Fredholm determinant of a cubic polynomial-in-`z` kernel `z K₁ + z² K₂ + z³ K₃`. -/
def fredholmDetCPoly (K₁ K₂ K₃ : ℝ → ℝ → ℝ) (s : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, fredholmTermCPoly K₁ K₂ K₃ s k z

/-- On real arguments, `fredholmDetCPoly` agrees with the real `bbpFredDet`. -/
theorem fredholmDetCPoly_ofReal (K₁ K₂ K₃ : ℝ → ℝ → ℝ) (s z : ℝ) :
    fredholmDetCPoly K₁ K₂ K₃ s (z : ℂ) =
      ((bbpFredDet (fun u v ↦ z * K₁ u v + z ^ 2 * K₂ u v + z ^ 3 * K₃ u v) s : ℝ) : ℂ) := by
  rw [fredholmDetCPoly, bbpFredDet_def, Complex.ofReal_tsum]
  congr 1; ext k
  rw [fredholmTermCPoly, bbp_fhTerm_def]
  push_cast
  congr 1
  have hof : ∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Ioi s),
      ((Matrix.of fun i j : Fin k ↦
        z * K₁ (x i) (x j) + z ^ 2 * K₂ (x i) (x j) + z ^ 3 * K₃ (x i) (x j)).det : ℂ) ∂volume =
      ((∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Ioi s),
        (Matrix.of fun i j : Fin k ↦
          z * K₁ (x i) (x j) + z ^ 2 * K₂ (x i) (x j) + z ^ 3 * K₃ (x i) (x j)).det
        ∂volume : ℝ) : ℂ) := integral_ofReal
  rw [← hof]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun x _ ↦ ?_
  have hmap := RingHom.map_det (algebraMap ℝ ℂ)
    (Matrix.of fun i j : Fin k ↦
      z * K₁ (x i) (x j) + z ^ 2 * K₂ (x i) (x j) + z ^ 3 * K₃ (x i) (x j))
  rw [show ((Matrix.of fun i j : Fin k ↦
      z * K₁ (x i) (x j) + z ^ 2 * K₂ (x i) (x j) + z ^ 3 * K₃ (x i) (x j)).det : ℂ) =
      algebraMap ℝ ℂ (Matrix.of fun i j : Fin k ↦
        z * K₁ (x i) (x j) + z ^ 2 * K₂ (x i) (x j) + z ^ 3 * K₃ (x i) (x j)).det from rfl,
    hmap]
  congr 1; ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply]

/-- `fredholmDetCPoly` is an entire function of `z : ℂ` under row-exponential kernel bounds. -/
theorem differentiable_fredholmDetCPoly {K₁ K₂ K₃ : ℝ → ℝ → ℝ} {s c A : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A)
    (hm₁ : Measurable (Function.uncurry K₁)) (hm₂ : Measurable (Function.uncurry K₂))
    (hm₃ : Measurable (Function.uncurry K₃))
    (hb₁ : ∀ u > s, ∀ v > s, |K₁ u v| ≤ A * Real.exp (-c * u))
    (hb₂ : ∀ u > s, ∀ v > s, |K₂ u v| ≤ A * Real.exp (-c * u))
    (hb₃ : ∀ u > s, ∀ v > s, |K₃ u v| ≤ A * Real.exp (-c * u)) :
    Differentiable ℂ (fredholmDetCPoly K₁ K₂ K₃ s) := by
  let Km : Fin 3 → ℝ → ℝ → ℝ := ![K₁, K₂, K₃]
  have hm_all (m : Fin 3) : Measurable (Function.uncurry (Km m)) := by
    fin_cases m <;> assumption
  have hb_all (m : Fin 3) (u : ℝ) (hu : s < u) (v : ℝ) (hv : s < v) :
      |Km m u v| ≤ A * Real.exp (-c * u) := by
    fin_cases m
    · exact hb₁ u hu v hv
    · exact hb₂ u hu v hv
    · exact hb₃ u hu v hv
  have hvol_pi (k : ℕ) :
      (volume : Measure (Fin k → ℝ)).restrict (Set.univ.pi fun _ : Fin k ↦ Set.Ioi s) =
        Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ).restrict (Set.Ioi s) :=
    Measure.restrict_pi_pi (μ := fun _ : Fin k ↦ (volume : Measure ℝ)) (fun _ ↦ Set.Ioi s)
  have hint_exp (k : ℕ) :
      IntegrableOn (fun x : Fin k → ℝ ↦ ∏ i : Fin k, Real.exp (-c * x i))
        (Set.univ.pi fun _ : Fin k ↦ Set.Ioi s) volume := by
    rw [MeasureTheory.IntegrableOn, hvol_pi k]
    exact MeasureTheory.Integrable.fintype_prod fun _ ↦
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) s
  have hval_exp (k : ℕ) :
      ∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Ioi s),
          (∏ i : Fin k, Real.exp (-c * x i)) ∂volume =
        (Real.exp (-c * s) / c) ^ k := by
    rw [hvol_pi k,
      MeasureTheory.integral_fintype_prod_eq_pow (f := fun x : ℝ ↦ Real.exp (-c * x)),
      Fintype.card_fin, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) s]
    congr 1; ring
  have hterm_diff (k : ℕ) : Differentiable ℂ (fredholmTermCPoly K₁ K₂ K₃ s k) := by
    have hexp (z : ℂ) :
        fredholmTermCPoly K₁ K₂ K₃ s k z =
          ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
            ∑ σ : Equiv.Perm (Fin k), ∑ f : Fin k → Fin 3,
              ((Equiv.Perm.sign σ : ℂ) * z ^ (∑ i : Fin k, ((f i).val + 1))) *
                ∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Ioi s),
                  (∏ i : Fin k, (Km (f i) (x i) (x (σ i)) : ℂ)) ∂volume := by
      rw [fredholmTermCPoly]
      congr 1
      let S : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Ioi s
      have hterm_int (σ : Equiv.Perm (Fin k)) (f : Fin k → Fin 3) :
          IntegrableOn (fun x : Fin k → ℝ ↦ ∏ i : Fin k, (Km (f i) (x i) (x (σ i)) : ℂ))
            S volume := by
        refine ((hint_exp k).const_mul (A ^ k)).mono' ?_ ?_
        · refine Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦ ?_
          have hpair : Measurable (fun x : Fin k → ℝ ↦ (x i, x (σ i))) :=
            (measurable_pi_apply i).prodMk (measurable_pi_apply (σ i))
          exact (Complex.continuous_ofReal.measurable.comp
            ((hm_all (f i)).comp hpair)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)]
            with x hx
          rw [norm_prod]
          calc ∏ i : Fin k, ‖(Km (f i) (x i) (x (σ i)) : ℂ)‖
              ≤ ∏ i : Fin k, (A * Real.exp (-c * x i)) := by
                gcongr with i
                rw [Complex.norm_real, Real.norm_eq_abs]
                exact hb_all (f i) (x i) (hx i (Set.mem_univ i))
                  (x (σ i)) (hx (σ i) (Set.mem_univ (σ i)))
            _ = A ^ k * ∏ i : Fin k, Real.exp (-c * x i) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hdet_eq (x : Fin k → ℝ) :
          (Matrix.of fun i j : Fin k ↦
            z * (K₁ (x i) (x j) : ℂ) + z ^ 2 * (K₂ (x i) (x j) : ℂ) +
              z ^ 3 * (K₃ (x i) (x j) : ℂ)).det =
            ∑ σ : Equiv.Perm (Fin k), ∑ f : Fin k → Fin 3,
              ((Equiv.Perm.sign σ : ℂ) * z ^ (∑ i : Fin k, ((f i).val + 1))) *
                ∏ i : Fin k, (Km (f i) (x i) (x (σ i)) : ℂ) := by
        rw [← Matrix.det_transpose, Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.of_apply]
        have hprod :
            ∏ i : Fin k,
                (z * (K₁ (x i) (x (σ i)) : ℂ) + z ^ 2 * (K₂ (x i) (x (σ i)) : ℂ) +
                  z ^ 3 * (K₃ (x i) (x (σ i)) : ℂ)) =
              ∑ f : Fin k → Fin 3,
                z ^ (∑ i : Fin k, ((f i).val + 1)) *
                  ∏ i : Fin k, (Km (f i) (x i) (x (σ i)) : ℂ) := by
          have hsum3 (i : Fin k) :
              z * (K₁ (x i) (x (σ i)) : ℂ) + z ^ 2 * (K₂ (x i) (x (σ i)) : ℂ) +
                  z ^ 3 * (K₃ (x i) (x (σ i)) : ℂ) =
                ∑ m : Fin 3, z ^ (m.val + 1) * (Km m (x i) (x (σ i)) : ℂ) := by
            rw [Fin.sum_univ_three]; simp [Km]
          simp_rw [hsum3, Fintype.prod_sum]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rw [hprod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ by ring
      simp_rw [hdet_eq]
      rw [integral_finsetSum _ fun σ _ ↦
        integrable_finsetSum _ fun f _ ↦ (hterm_int σ f).const_mul _]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [integral_finsetSum _ fun f _ ↦ (hterm_int σ f).const_mul _]
      refine Finset.sum_congr rfl fun f _ ↦ integral_const_mul _ _
    have hfun : fredholmTermCPoly K₁ K₂ K₃ s k =
        fun z : ℂ ↦ ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          ∑ σ : Equiv.Perm (Fin k), ∑ f : Fin k → Fin 3,
            ((Equiv.Perm.sign σ : ℂ) * z ^ (∑ i : Fin k, ((f i).val + 1))) *
              ∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Ioi s),
                (∏ i : Fin k, (Km (f i) (x i) (x (σ i)) : ℂ)) ∂volume := funext hexp
    rw [hfun]
    fun_prop
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hR_pos : 0 < R := by positivity
  let U : Set ℂ := Metric.ball 0 R
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hz₀_mem : z₀ ∈ U := by simp [U, R]
  let B : ℝ := (R + R ^ 2 + R ^ 3) * A * (Real.exp (-c * s) / c)
  have hB_nn : 0 ≤ B := by positivity
  have hdiffOn : DifferentiableOn ℂ (fredholmDetCPoly K₁ K₂ K₃ s) U := by
    refine differentiableOn_tsum_of_summable_norm (summable_hadamard_series hB_nn)
      (fun k ↦ (hterm_diff k).differentiableOn) hU_open fun k z hz ↦ ?_
    have hzR : ‖z‖ ≤ R := by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
    rw [fredholmTermCPoly, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Complex.norm_natCast]
    have hint_le :
        ‖∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Ioi s),
            (Matrix.of fun i j : Fin k ↦
              z * (K₁ (x i) (x j) : ℂ) + z ^ 2 * (K₂ (x i) (x j) : ℂ) +
                z ^ 3 * (K₃ (x i) (x j) : ℂ)).det ∂volume‖ ≤
          (k : ℝ) ^ ((k : ℝ) / 2) * B ^ k := by
      calc ‖∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Ioi s), _ ∂volume‖
          ≤ ∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Ioi s),
              ‖(Matrix.of fun i j : Fin k ↦
                z * (K₁ (x i) (x j) : ℂ) + z ^ 2 * (K₂ (x i) (x j) : ℂ) +
                  z ^ 3 * (K₃ (x i) (x j) : ℂ)).det‖ ∂volume :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Ioi s),
              ((k : ℝ) ^ ((k : ℝ) / 2) * ((R + R ^ 2 + R ^ 3) * A) ^ k *
                ∏ i : Fin k, Real.exp (-c * x i)) ∂volume := by
            refine MeasureTheory.setIntegral_mono_on ?_ ((hint_exp k).const_mul _)
              (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun x hx ↦ ?_
            · refine ((hint_exp k).const_mul
                ((k : ℝ) ^ ((k : ℝ) / 2) * ((R + R ^ 2 + R ^ 3) * A) ^ k)).mono' ?_ ?_
              · have hm_det : Measurable (fun x : Fin k → ℝ ↦
                    (Matrix.of fun i j : Fin k ↦
                      z * (K₁ (x i) (x j) : ℂ) + z ^ 2 * (K₂ (x i) (x j) : ℂ) +
                        z ^ 3 * (K₃ (x i) (x j) : ℂ)).det) := by
                  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
                  refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_mul ?_ _
                  refine Finset.measurable_prod _ fun i _ ↦ ?_
                  have hp : Measurable (fun x : Fin k → ℝ ↦ (x (σ i), x i)) :=
                    (measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i)
                  exact (((Complex.continuous_ofReal.measurable.comp (hm₁.comp hp)).const_mul _).add
                    ((Complex.continuous_ofReal.measurable.comp (hm₂.comp hp)).const_mul _)).add
                    ((Complex.continuous_ofReal.measurable.comp (hm₃.comp hp)).const_mul _)
                exact hm_det.norm.aestronglyMeasurable
              · filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)]
                  with x hx
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
                have hrow (i j : Fin k) :
                    ‖z * (K₁ (x i) (x j) : ℂ) + z ^ 2 * (K₂ (x i) (x j) : ℂ) +
                      z ^ 3 * (K₃ (x i) (x j) : ℂ)‖ ≤
                      (R + R ^ 2 + R ^ 3) * A * Real.exp (-c * x i) := by
                  have h1 := hb₁ (x i) (hx i (Set.mem_univ i)) (x j) (hx j (Set.mem_univ j))
                  have h2 := hb₂ (x i) (hx i (Set.mem_univ i)) (x j) (hx j (Set.mem_univ j))
                  have h3 := hb₃ (x i) (hx i (Set.mem_univ i)) (x j) (hx j (Set.mem_univ j))
                  calc ‖z * (K₁ (x i) (x j) : ℂ) + z ^ 2 * (K₂ (x i) (x j) : ℂ) +
                        z ^ 3 * (K₃ (x i) (x j) : ℂ)‖
                      ≤ ‖z * (K₁ (x i) (x j) : ℂ)‖ + ‖z ^ 2 * (K₂ (x i) (x j) : ℂ)‖ +
                          ‖z ^ 3 * (K₃ (x i) (x j) : ℂ)‖ :=
                        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
                    _ = ‖z‖ * |K₁ (x i) (x j)| + ‖z‖ ^ 2 * |K₂ (x i) (x j)| +
                          ‖z‖ ^ 3 * |K₃ (x i) (x j)| := by
                        simp [Complex.norm_real, Real.norm_eq_abs]
                    _ ≤ R * (A * Real.exp (-c * x i)) + R ^ 2 * (A * Real.exp (-c * x i)) +
                          R ^ 3 * (A * Real.exp (-c * x i)) := by
                        gcongr
                    _ = _ := by ring
                calc ‖(Matrix.of fun i j : Fin k ↦ _).det‖
                    ≤ (k : ℝ) ^ ((k : ℝ) / 2) *
                        ∏ i : Fin k, ((R + R ^ 2 + R ^ 3) * A * Real.exp (-c * x i)) :=
                      norm_det_le_of_row_bound_complex (fun _ ↦ by positivity) hrow
                  _ = _ := by
                      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                        Fintype.card_fin]; ring
            · have hrow (i j : Fin k) :
                  ‖z * (K₁ (x i) (x j) : ℂ) + z ^ 2 * (K₂ (x i) (x j) : ℂ) +
                    z ^ 3 * (K₃ (x i) (x j) : ℂ)‖ ≤
                    (R + R ^ 2 + R ^ 3) * A * Real.exp (-c * x i) := by
                have h1 := hb₁ (x i) (hx i (Set.mem_univ i)) (x j) (hx j (Set.mem_univ j))
                have h2 := hb₂ (x i) (hx i (Set.mem_univ i)) (x j) (hx j (Set.mem_univ j))
                have h3 := hb₃ (x i) (hx i (Set.mem_univ i)) (x j) (hx j (Set.mem_univ j))
                calc ‖z * (K₁ (x i) (x j) : ℂ) + z ^ 2 * (K₂ (x i) (x j) : ℂ) +
                      z ^ 3 * (K₃ (x i) (x j) : ℂ)‖
                    ≤ ‖z * (K₁ (x i) (x j) : ℂ)‖ + ‖z ^ 2 * (K₂ (x i) (x j) : ℂ)‖ +
                        ‖z ^ 3 * (K₃ (x i) (x j) : ℂ)‖ :=
                      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
                  _ = ‖z‖ * |K₁ (x i) (x j)| + ‖z‖ ^ 2 * |K₂ (x i) (x j)| +
                        ‖z‖ ^ 3 * |K₃ (x i) (x j)| := by
                      simp [Complex.norm_real, Real.norm_eq_abs]
                  _ ≤ R * (A * Real.exp (-c * x i)) + R ^ 2 * (A * Real.exp (-c * x i)) +
                        R ^ 3 * (A * Real.exp (-c * x i)) := by gcongr
                  _ = _ := by ring
              calc ‖(Matrix.of fun i j : Fin k ↦ _).det‖
                  ≤ (k : ℝ) ^ ((k : ℝ) / 2) *
                      ∏ i : Fin k, ((R + R ^ 2 + R ^ 3) * A * Real.exp (-c * x i)) :=
                    norm_det_le_of_row_bound_complex (fun _ ↦ by positivity) hrow
                _ = _ := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                      Fintype.card_fin]; ring
        _ = (k : ℝ) ^ ((k : ℝ) / 2) * B ^ k := by
            rw [integral_const_mul, hval_exp, mul_assoc, ← mul_pow]
    calc 1 / (k.factorial : ℝ) * ‖∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Ioi s), _ ∂volume‖
        ≤ 1 / (k.factorial : ℝ) * ((k : ℝ) ^ ((k : ℝ) / 2) * B ^ k) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (k : ℝ) ^ ((k : ℝ) / 2) * B ^ k / (k.factorial : ℝ) := by ring
  exact hdiffOn.differentiableAt (hU_open.mem_nhds hz₀_mem)

/-! ### Small-parameter limit via strictly diagonally dominant Hankel discretization -/

/-- Strict row-sum bound `≤ 1/2` implies `1 - E` is invertible with `‖(1 - E)⁻¹‖_∞ ≤ 2`. -/
theorem isUnit_det_one_sub_and_bound {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ}
    (hE : ∀ i : Fin N, ∑ j : Fin N, |E i j| ≤ 1 / 2) :
    IsUnit (1 - E).det ∧
      ∀ x y : Fin N → ℝ, (1 - E).mulVec x = y →
        ∀ i : Fin N, |x i| ≤ 2 * (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j ↦ |y j|) := by
  have hbound (x y : Fin N → ℝ) (hxy : (1 - E).mulVec x = y) (i₀ : Fin N) :
      |x i₀| ≤ 2 * (Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ fun j ↦ |y j|) := by
    let M : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ fun j ↦ |x j|
    let Y : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ fun j ↦ |y j|
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' (⟨i₀, Finset.mem_univ i₀⟩ :
      (Finset.univ : Finset (Fin N)).Nonempty) (fun j : Fin N ↦ |x j|)
    have hrow := congr_fun hxy i_max
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hrow
    have hEx : |(E.mulVec x) i_max| ≤ (1 / 2 : ℝ) * M := by
      rw [Matrix.mulVec, dotProduct]
      calc |∑ j : Fin N, E i_max j * x j|
          ≤ ∑ j : Fin N, |E i_max j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin N, |E i_max j| * |x j| := by simp_rw [abs_mul]
        _ ≤ ∑ j : Fin N, |E i_max j| * M := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ |x k|) (Finset.mem_univ j))
              (abs_nonneg _)
        _ = (∑ j : Fin N, |E i_max j|) * M := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / 2 : ℝ) * M :=
            mul_le_mul_of_nonneg_right (hE i_max) (le_trans (abs_nonneg _)
              (Finset.le_sup' (fun k ↦ |x k|) (Finset.mem_univ i₀)))
    have hy_le : |y i_max| ≤ Y := Finset.le_sup' (fun k ↦ |y k|) (Finset.mem_univ i_max)
    have hM_le : M ≤ Y + (1 / 2 : ℝ) * M := by
      calc M = |x i_max| := hi_max
        _ = |y i_max + (E.mulVec x) i_max| := by congr 1; linarith
        _ ≤ |y i_max| + |(E.mulVec x) i_max| := abs_add_le _ _
        _ ≤ Y + (1 / 2 : ℝ) * M := add_le_add hy_le hEx
    have hx_le : |x i₀| ≤ M := Finset.le_sup' (fun k ↦ |x k|) (Finset.mem_univ i₀)
    linarith
  refine ⟨?_, hbound⟩
  rw [isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨x, hx_ne, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hx_zero : x = 0 := by
    ext i
    have hbi := hbound x 0 hMx i
    have hsup0 : (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩
        fun j : Fin N ↦ |(0 : Fin N → ℝ) j|) = 0 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp)
        (le_trans (by simp)
          (Finset.le_sup' (fun j : Fin N ↦ |(0 : Fin N → ℝ) j|) (Finset.mem_univ i)))
    rw [hsup0, mul_zero] at hbi
    exact abs_nonpos_iff.mp hbi
  exact hx_ne hx_zero

/-- Geometric-series bound `∑_{j < N} h * exp(-j h) ≤ exp 1` for `0 < h ≤ 1`. -/
theorem geom_sum_exp_step_le {N : ℕ} {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    ∑ j : Fin N, h * Real.exp (-((j.val : ℝ) * h)) ≤ Real.exp 1 := by
  have h1 : 1 - Real.exp (-h) ≥ h * Real.exp (-h) := by
    have he := Real.add_one_le_exp h
    have hmul := mul_le_mul_of_nonneg_right he (Real.exp_pos (-h)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hpos : 0 < 1 - Real.exp (-h) := by linarith [mul_pos hh (Real.exp_pos (-h))]
  have hgeom : ∑ j : Fin N, Real.exp (-((j.val : ℝ) * h)) ≤ (1 - Real.exp (-h))⁻¹ := by
    have hrew : ∑ j : Fin N, Real.exp (-((j.val : ℝ) * h)) =
        ∑ j ∈ Finset.range N, (Real.exp (-h)) ^ j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hrew, geom_sum_eq (ne_of_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)))]
    have hnum : 1 - Real.exp (-h) ^ N ≤ 1 := by linarith [pow_nonneg (Real.exp_pos (-h)).le N]
    calc (Real.exp (-h) ^ N - 1) / (Real.exp (-h) - 1)
        = (1 - Real.exp (-h) ^ N) / (1 - Real.exp (-h)) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
      _ ≤ 1 / (1 - Real.exp (-h)) := div_le_div_of_nonneg_right hnum hpos.le
      _ = (1 - Real.exp (-h))⁻¹ := one_div _
  calc ∑ j : Fin N, h * Real.exp (-((j.val : ℝ) * h))
      = h * ∑ j : Fin N, Real.exp (-((j.val : ℝ) * h)) := (Finset.mul_sum _ _ _).symm
    _ ≤ h * (1 - Real.exp (-h))⁻¹ := mul_le_mul_of_nonneg_left hgeom hh.le
    _ ≤ Real.exp h := by
        rw [← div_eq_mul_inv, div_le_iff₀ hpos]
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos h).le
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
        linarith
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hh1

/-- Exponentially decaying Lipschitz bound for `Real.airyAi` on `[u, u + h]`. -/
theorem abs_airyAi_sub_le {u h : ℝ} (hh : 0 ≤ h) :
    let D1 : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.pi) * (Real.sqrt (Real.pi * 1) + 1⁻¹)
    |Real.airyAi (u + h) - Real.airyAi u| ≤ D1 * h * Real.exp (-u) := by
  intro D1
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · simp
  · have hdiff : Differentiable ℝ Real.airyAi := Real.differentiable_airyAi
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Real.airyAi (by linarith : u < u + h)
      hdiff.continuous.continuousOn hdiff.differentiableOn
    have heq : Real.airyAi (u + h) - Real.airyAi u = deriv Real.airyAi c * h := by
      rw [show u + h - u = h by ring] at hslope
      rw [eq_div_iff hh_pos.ne'] at hslope; exact hslope.symm
    rw [heq, abs_mul, abs_of_pos hh_pos]
    have hbd := bbp_abs_dAi_le_exp zero_lt_one c
    have hexp : Real.exp (-1 * c) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hc.1])
    calc |deriv Real.airyAi c| * h
        ≤ (D1 * Real.exp (-1 * c)) * h := mul_le_mul_of_nonneg_right hbd hh_pos.le
      _ ≤ (D1 * Real.exp (-u)) * h := by gcongr
      _ = D1 * h * Real.exp (-u) := by ring

/-- Uniform step size `h(N) = (N + 1)^{-2/3}` for the discrete Airy Hankel approximation. -/
def meshH (N : ℕ) : ℝ := ((N : ℝ) + 1) ^ (-(2 / 3 : ℝ))

/-- Definitional expansion of `ProbabilityTheory.meshH`. -/
theorem meshH_def (N : ℕ) : meshH N = ((N : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := (rfl)

/-- At `N = 0`, the discretization mesh spacing equals `1`. -/
@[simp]
theorem meshH_zero : meshH 0 = 1 := by
  rw [meshH_def]; norm_num

/-- Positivity of `meshH N`. -/
theorem meshH_pos (N : ℕ) : 0 < meshH N := Real.rpow_pos_of_pos (by positivity) _

/-- `meshH N ≤ 1` for every `N`. -/
theorem meshH_le_one (N : ℕ) : meshH N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)

/-- `meshH N → 0` as `N → ∞`. -/
theorem tendsto_meshH : Tendsto meshH atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

/-- `N * meshH N → ∞` as `N → ∞`. -/
theorem tendsto_nat_mul_meshH : Tendsto (fun N : ℕ ↦ (N : ℝ) * meshH N) atTop atTop := by
  have hdom : ∀ᶠ N : ℕ in atTop, ((N : ℝ) + 1) ^ (1 / 3 : ℝ) / 2 ≤ (N : ℝ) * meshH N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hrp : ((N : ℝ) + 1) ^ (1 / 3 : ℝ) = ((N : ℝ) + 1) * meshH N := by
      calc ((N : ℝ) + 1) ^ (1 / 3 : ℝ)
          = ((N : ℝ) + 1) ^ ((1 : ℝ) + -(2 / 3 : ℝ)) := by congr 1; norm_num
        _ = ((N : ℝ) + 1) ^ (1 : ℝ) * ((N : ℝ) + 1) ^ (-(2 / 3 : ℝ)) :=
            Real.rpow_add hpos 1 (-(2 / 3 : ℝ))
        _ = ((N : ℝ) + 1) * meshH N := by rw [Real.rpow_one, meshH_def]
    rw [hrp, div_le_iff₀ two_pos]
    nlinarith [meshH_pos N]
  exact tendsto_atTop_mono' atTop hdom
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).atTop_div_const
      two_pos)

/-- `N * (meshH N) ^ 2 → 0` as `N → ∞`. -/
theorem tendsto_nat_mul_meshH_sq :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * (meshH N) ^ 2) atTop (nhds 0) := by
  have hhi : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Eventually.of_forall fun N ↦ mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _))
    (Eventually.of_forall fun N ↦ ?_)
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  calc (N : ℝ) * (meshH N) ^ 2
      ≤ ((N : ℝ) + 1) * (meshH N) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = ((N : ℝ) + 1) ^ (1 : ℝ) * (((N : ℝ) + 1) ^ (-(2 / 3 : ℝ)) *
          ((N : ℝ) + 1) ^ (-(2 / 3 : ℝ))) := by rw [Real.rpow_one, sq, meshH_def]
    _ = ((N : ℝ) + 1) ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; congr 1; norm_num

/-- Grid cell coordinate `cellIdx N (meshH N) x * meshH N → x` for `x > 0`. -/
theorem tendsto_cellIdx_meshH (x : ℝ) (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ (cellIdx N (meshH N) x : ℝ) * meshH N) atTop (nhds x) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N ↦ x - meshH N)
    (h := fun _ ↦ x) (by simpa using tendsto_const_nhds.sub tendsto_meshH) tendsto_const_nhds ?_ ?_
  · filter_upwards [tendsto_nat_mul_meshH.eventually (eventually_ge_atTop x)] with N hN
    linarith [(mem_Ioc_of_pos_le (N := N) (meshH_pos N) hx hN).2.2]
  · filter_upwards [tendsto_nat_mul_meshH.eventually (eventually_ge_atTop x)] with N hN
    linarith [(mem_Ioc_of_pos_le (N := N) (meshH_pos N) hx hN).2.1]

/-- Step-function representation of a uniform Riemann sum with mesh `meshH N`. -/
theorem sum_step_Ioc_meshH (N M : ℕ) (g : ℕ → ℝ) :
    ∑ j : Fin M, meshH N * g j.val =
      ∫ t in Set.Ioc 0 ((M : ℝ) * meshH N), g (cellIdx M (meshH N) t) ∂volume := by
  let I (j : Fin M) : Set ℝ := Set.Ioc ((j : ℝ) * meshH N) (((j : ℝ) + 1) * meshH N)
  have hU : Set.Ioc 0 ((M : ℝ) * meshH N) = ⋃ j ∈ (Finset.univ : Finset (Fin M)), I j := by
    ext t
    simp only [Set.mem_Ioc, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, I]
    constructor
    · intro ⟨h1, h2⟩
      obtain ⟨hlt, hm⟩ := mem_Ioc_of_pos_le (N := M) (meshH_pos N) h1 h2
      exact ⟨⟨cellIdx M (meshH N) t, hlt⟩, hm⟩
    · rintro ⟨j, h1, h2⟩
      have h0 : (0 : ℝ) ≤ (j : ℝ) * meshH N := mul_nonneg (Nat.cast_nonneg _) (meshH_pos N).le
      refine ⟨lt_of_le_of_lt h0 h1, h2.trans ?_⟩
      have : ((j : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast j.isLt
      nlinarith [meshH_pos N]
  have hdisj : Pairwise (Function.onFun Disjoint I) := fun j₁ j₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro t h1 h2
    exact hne (Fin.ext ((cellIdx_eq_of_mem_Ioc (meshH_pos N) j₁ h1).symm.trans
      (cellIdx_eq_of_mem_Ioc (meshH_pos N) j₂ h2)))
  have hint (j : Fin M) : IntegrableOn (fun t ↦ g (cellIdx M (meshH N) t)) (I j) volume := by
    have hvol : volume (I j) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    exact (integrableOn_const (C := g j.val) hvol.ne).congr_fun
      (fun t ht ↦ by rw [cellIdx_eq_of_mem_Ioc (meshH_pos N) j ht]) measurableSet_Ioc
  rw [hU, MeasureTheory.integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc)
    (fun j₁ _ j₂ _ hne ↦ hdisj hne) (fun j _ ↦ hint j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [setIntegral_congr_fun measurableSet_Ioc
      (fun t ht ↦ by rw [cellIdx_eq_of_mem_Ioc (meshH_pos N) j ht]),
    setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith [meshH_pos N])]
  ring

private lemma measurable_step_indicator_Ioi (N M : ℕ) (g : ℕ → ℝ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ (Set.Ioc 0 ((M : ℝ) * meshH N)).indicator
        (fun t ↦ g (cellIdx M (meshH N) t)) t)
      (volume.restrict (Set.Ioi 0)) := by
  have heq : Set.EqOn
      (fun t : ℝ ↦ (Set.Ioc 0 ((M : ℝ) * meshH N)).indicator
        (fun t ↦ g (cellIdx M (meshH N) t)) t)
      (fun t ↦ ∑ j : Fin M,
        (Set.Ioc ((j : ℝ) * meshH N) (((j : ℝ) + 1) * meshH N)).indicator
          (fun _ ↦ g j.val) t) (Set.Ioi 0) := by
    intro t ht
    dsimp only
    by_cases hmem : t ∈ Set.Ioc 0 ((M : ℝ) * meshH N)
    · rw [Set.indicator_of_mem hmem]
      obtain ⟨hlt, hm⟩ := mem_Ioc_of_pos_le (N := M) (meshH_pos N) hmem.1 hmem.2
      symm
      rw [Finset.sum_eq_single ⟨cellIdx M (meshH N) t, hlt⟩]
      · exact Set.indicator_of_mem hm _
      · intro j _ hj
        exact Set.indicator_of_notMem
          (fun h' ↦ hj (Fin.ext (cellIdx_eq_of_mem_Ioc (meshH_pos N) j h').symm)) _
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [Set.indicator_of_notMem hmem]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (fun hj ↦ hmem ?_) _
      refine ⟨ht, hj.2.trans ?_⟩
      have : ((j : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast j.isLt
      nlinarith [meshH_pos N]
  exact (Finset.measurable_sum _ fun j _ ↦
    measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable.congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (heq ht).symm)

/-- Riemann-sum convergence for shifted Airy tails along the mesh `meshH N`. -/
theorem tendsto_sum_airyAi_meshH (s : ℝ) (k : ℕ → ℕ) {v : ℝ}
    (hk : Tendsto (fun N ↦ (k N : ℝ) * meshH N) atTop (nhds v)) :
    Tendsto (fun N : ℕ ↦ ∑ j : Fin N,
        if k N + j.val < N - 1 then
          meshH N * Real.airyAi (((k N + j.val : ℕ) : ℝ) * meshH N + s)
        else 0)
      atTop (nhds (∫ w in Set.Ioi (v + s), Real.airyAi w ∂volume)) := by
  let C1 : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1))
  have hC1 : 0 ≤ C1 := by positivity
  have hAi_bound (u : ℝ) : |Real.airyAi u| ≤ C1 * Real.exp (-u) := by
    have h1 := bbp_abs_Ai_le_exp zero_lt_one u
    rw [neg_one_mul] at h1; exact h1
  have hshift : ∫ w in Set.Ioi (v + s), Real.airyAi w ∂volume =
      ∫ t in Set.Ioi (0 : ℝ), Real.airyAi (v + t + s) ∂volume := by
    calc ∫ w in Set.Ioi (v + s), Real.airyAi w ∂volume
        = ∫ w : ℝ, (Set.Ioi (v + s)).indicator Real.airyAi w ∂volume :=
          (MeasureTheory.integral_indicator measurableSet_Ioi).symm
      _ = ∫ t : ℝ, (Set.Ioi (v + s)).indicator Real.airyAi (t + (v + s)) ∂volume :=
          (MeasureTheory.integral_add_right_eq_self
            ((Set.Ioi (v + s)).indicator Real.airyAi) (v + s)).symm
      _ = ∫ t : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun t ↦ Real.airyAi (v + t + s)) t ∂volume := by
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only
          have hmem : t + (v + s) ∈ Set.Ioi (v + s) ↔ t ∈ Set.Ioi (0 : ℝ) := by simp [Set.mem_Ioi]
          by_cases ht : t ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hmem.mpr ht)]; congr 1; ring
          · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hmem.mp ht)]
      _ = ∫ t in Set.Ioi (0 : ℝ), Real.airyAi (v + t + s) ∂volume :=
          MeasureTheory.integral_indicator measurableSet_Ioi
  rw [hshift]
  let M : ℕ → ℕ := fun N ↦ (N - 1) - k N
  have hMh_top : Tendsto (fun N : ℕ ↦ (M N : ℝ) * meshH N) atTop atTop := by
    have hlim_sub : Tendsto (fun N : ℕ ↦
        ((N : ℝ) * meshH N - meshH N) - (k N : ℝ) * meshH N) atTop atTop :=
      (tendsto_nat_mul_meshH.atTop_add tendsto_meshH.neg).atTop_add hk.neg
    refine hlim_sub.congr' ?_
    filter_upwards [eventually_ge_atTop 2,
      tendsto_nat_mul_meshH.eventually (eventually_ge_atTop (v + 3)),
      hk.eventually (eventually_le_nhds (by linarith : v < v + 1))] with N hN hNh hkh
    have hk_le : k N ≤ N - 1 := by
      by_contra hgt; push Not at hgt
      have h1 : ((N - 1 : ℕ) : ℝ) * meshH N ≤ (k N : ℝ) * meshH N :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hgt.le) (meshH_pos N).le
      have h2 : ((N - 1 : ℕ) : ℝ) * meshH N = (N : ℝ) * meshH N - meshH N := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
      linarith [meshH_le_one N]
    dsimp only [M]
    rw [Nat.cast_sub hk_le, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
  let F : ℕ → ℝ → ℝ := fun N t ↦
    (Set.Ioc 0 ((M N : ℝ) * meshH N)).indicator
      (fun t ↦ Real.airyAi ((k N : ℝ) * meshH N + (cellIdx (M N) (meshH N) t : ℝ) * meshH N + s)) t
  have hsum_eq (N : ℕ) :
      (∑ j : Fin N,
          if k N + j.val < N - 1 then
            meshH N * Real.airyAi (((k N + j.val : ℕ) : ℝ) * meshH N + s)
          else 0) =
        ∫ t in Set.Ioi (0 : ℝ), F N t ∂volume := by
    have hfin : (∑ j : Fin N,
          if k N + j.val < N - 1 then
            meshH N * Real.airyAi (((k N + j.val : ℕ) : ℝ) * meshH N + s)
          else 0) =
        ∑ j : Fin (M N),
          meshH N * Real.airyAi ((k N : ℝ) * meshH N + (j.val : ℝ) * meshH N + s) := by
      rw [← Finset.sum_filter]
      by_cases hM0 : M N = 0
      · have hfilt0 : Finset.univ.filter (fun j : Fin N ↦ k N + j.val < N - 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _; dsimp [M] at hM0; omega
        rw [hfilt0, Finset.sum_empty]
        exact (Finset.sum_eq_zero fun j _ ↦ by have := j.isLt; omega).symm
      · have hMpos : 1 ≤ M N := Nat.pos_of_ne_zero hM0
        refine Finset.sum_nbij'
          (fun j : Fin N ↦ ⟨min j.val (M N - 1), by omega⟩)
          (fun j : Fin (M N) ↦ ⟨j.val, by have := j.isLt; dsimp [M] at this; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only; have := j.isLt; dsimp [M] at this; omega⟩)
          (fun j hj ↦ by
            rw [Finset.mem_filter] at hj
            have hMdef : M N = (N - 1) - k N := rfl
            exact Fin.ext (Nat.min_eq_left (show j.val ≤ M N - 1 by omega)))
          (fun j _ ↦ by
            have hj : j.val < M N := j.isLt
            exact Fin.ext (Nat.min_eq_left (show j.val ≤ M N - 1 by omega)))
          (fun j hj ↦ ?_)
        rw [Finset.mem_filter] at hj
        have hMdef : M N = (N - 1) - k N := rfl
        have hmin : min j.val (M N - 1) = j.val :=
          Nat.min_eq_left (show j.val ≤ M N - 1 by omega)
        dsimp only
        rw [hmin]; congr 2; push_cast; ring
    rw [hfin, sum_step_Ioc_meshH N (M N)
      (fun m ↦ Real.airyAi ((k N : ℝ) * meshH N + (m : ℝ) * meshH N + s)),
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
  simp_rw [hsum_eq]
  have hdom_int : Integrable (fun t : ℝ ↦ (C1 * Real.exp (1 - s)) * Real.exp (-t))
      (volume.restrict (Set.Ioi 0)) := by
    have h1 : Integrable (fun t : ℝ ↦ (C1 * Real.exp (1 - s)) * Real.exp (-1 * t))
        (volume.restrict (Set.Ioi 0)) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
    exact h1.congr (.of_forall fun t ↦ by dsimp only; rw [neg_one_mul])
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun t ↦ (C1 * Real.exp (1 - s)) * Real.exp (-t))
    (fun N ↦ measurable_step_indicator_Ioi N (M N)
      (fun m ↦ Real.airyAi ((k N : ℝ) * meshH N + (m : ℝ) * meshH N + s)))
    hdom_int ?_ ?_
  · intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [F]
    by_cases hmem : t ∈ Set.Ioc 0 ((M N : ℝ) * meshH N)
    · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs]
      have hm := (mem_Ioc_of_pos_le (N := M N) (meshH_pos N) hmem.1 hmem.2).2
      have hlo : t - 1 ≤ (cellIdx (M N) (meshH N) t : ℝ) * meshH N := by
        linarith [hm.2, meshH_le_one N]
      have hkn : 0 ≤ (k N : ℝ) * meshH N := mul_nonneg (Nat.cast_nonneg _) (meshH_pos N).le
      calc |Real.airyAi ((k N : ℝ) * meshH N + (cellIdx (M N) (meshH N) t : ℝ) * meshH N + s)|
          ≤ C1 * Real.exp (-((k N : ℝ) * meshH N +
              (cellIdx (M N) (meshH N) t : ℝ) * meshH N + s)) :=
            hAi_bound _
        _ ≤ C1 * Real.exp ((1 - s) + -t) := by gcongr; linarith
        _ = (C1 * Real.exp (1 - s)) * Real.exp (-t) := by rw [Real.exp_add]; ring
    · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hcell_M : Tendsto (fun N ↦ (cellIdx (M N) (meshH N) t : ℝ) * meshH N) atTop (nhds t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N ↦ t - meshH N)
        (h := fun _ ↦ t) (by simpa using tendsto_const_nhds.sub tendsto_meshH)
        tendsto_const_nhds ?_ ?_
      · filter_upwards [hMh_top.eventually (eventually_ge_atTop t)] with N hN
        linarith [(mem_Ioc_of_pos_le (N := M N) (meshH_pos N) ht hN).2.2]
      · filter_upwards [hMh_top.eventually (eventually_ge_atTop t)] with N hN
        linarith [(mem_Ioc_of_pos_le (N := M N) (meshH_pos N) ht hN).2.1]
    have hlim := Real.continuous_airyAi.continuousAt.tendsto.comp
      ((hk.add hcell_M).add (tendsto_const_nhds (x := s)))
    refine hlim.congr' ?_
    filter_upwards [hMh_top.eventually (eventually_ge_atTop t)] with N hN
    dsimp only [F]
    have hmem : t ∈ Set.Ioc 0 ((M N : ℝ) * meshH N) := ⟨ht, hN⟩
    rw [Set.indicator_of_mem hmem]; rfl

/-- Riemann-sum convergence for shifted Airy product integrals to
`(airyKernel (u₁ + s) (u₂ + s)).re`. -/
theorem tendsto_sum_airyAi_prod_meshH (s : ℝ) (k₁ k₂ : ℕ → ℕ) {u₁ u₂ : ℝ}
    (hk₁ : Tendsto (fun N ↦ (k₁ N : ℝ) * meshH N) atTop (nhds u₁))
    (hk₂ : Tendsto (fun N ↦ (k₂ N : ℝ) * meshH N) atTop (nhds u₂)) :
    Tendsto (fun N : ℕ ↦ ∑ j : Fin N,
        (if k₁ N + j.val < N - 1 then
          Real.airyAi (((k₁ N + j.val : ℕ) : ℝ) * meshH N + s) else 0) *
        (if k₂ N + j.val < N - 1 then
          meshH N * Real.airyAi (((k₂ N + j.val : ℕ) : ℝ) * meshH N + s) else 0))
      atTop (nhds ((airyKernel ((u₁ + s : ℝ) : ℂ) ((u₂ + s : ℝ) : ℂ)).re)) := by
  let C1 : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1))
  have hC1 : 0 ≤ C1 := by positivity
  have hAi_bound (u : ℝ) : |Real.airyAi u| ≤ C1 * Real.exp (-u) := by
    have h1 := bbp_abs_Ai_le_exp zero_lt_one u
    rw [neg_one_mul] at h1; exact h1
  rw [bbp_re_AiK_eq_int_Ioi]
  let M : ℕ → ℕ := fun N ↦ (N - 1) - max (k₁ N) (k₂ N)
  have hmax_lim : Tendsto (fun N ↦ ((max (k₁ N) (k₂ N) : ℕ) : ℝ) * meshH N) atTop
      (nhds (max u₁ u₂)) :=
    (hk₁.max hk₂).congr fun N ↦ by rw [Nat.cast_max, max_mul_of_nonneg _ _ (meshH_pos N).le]
  have hMh_top : Tendsto (fun N : ℕ ↦ (M N : ℝ) * meshH N) atTop atTop := by
    have hlim_sub : Tendsto (fun N : ℕ ↦
        ((N : ℝ) * meshH N - meshH N) - ((max (k₁ N) (k₂ N) : ℕ) : ℝ) * meshH N) atTop atTop :=
      (tendsto_nat_mul_meshH.atTop_add tendsto_meshH.neg).atTop_add hmax_lim.neg
    refine hlim_sub.congr' ?_
    filter_upwards [eventually_ge_atTop 2,
      tendsto_nat_mul_meshH.eventually (eventually_ge_atTop (max u₁ u₂ + 3)),
      hmax_lim.eventually (eventually_le_nhds (by linarith : max u₁ u₂ < max u₁ u₂ + 1))]
      with N hN hNh hmh
    have hm_le : max (k₁ N) (k₂ N) ≤ N - 1 := by
      by_contra hgt; push Not at hgt
      have h1 : ((N - 1 : ℕ) : ℝ) * meshH N ≤ ((max (k₁ N) (k₂ N) : ℕ) : ℝ) * meshH N :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hgt.le) (meshH_pos N).le
      have h2 : ((N - 1 : ℕ) : ℝ) * meshH N = (N : ℝ) * meshH N - meshH N := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
      linarith [meshH_le_one N]
    dsimp only [M]
    rw [Nat.cast_sub hm_le, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
  let F : ℕ → ℝ → ℝ := fun N t ↦
    (Set.Ioc 0 ((M N : ℝ) * meshH N)).indicator
      (fun t ↦ Real.airyAi ((k₁ N : ℝ) * meshH N + (cellIdx (M N) (meshH N) t : ℝ) * meshH N + s) *
        Real.airyAi ((k₂ N : ℝ) * meshH N + (cellIdx (M N) (meshH N) t : ℝ) * meshH N + s)) t
  have hsum_eq (N : ℕ) :
      (∑ j : Fin N,
        (if k₁ N + j.val < N - 1 then
          Real.airyAi (((k₁ N + j.val : ℕ) : ℝ) * meshH N + s) else 0) *
        (if k₂ N + j.val < N - 1 then
          meshH N * Real.airyAi (((k₂ N + j.val : ℕ) : ℝ) * meshH N + s) else 0)) =
        ∫ t in Set.Ioi (0 : ℝ), F N t ∂volume := by
    have hflt :
        (∑ j : Fin N,
          (if k₁ N + j.val < N - 1 then
            Real.airyAi (((k₁ N + j.val : ℕ) : ℝ) * meshH N + s) else 0) *
          (if k₂ N + j.val < N - 1 then
            meshH N * Real.airyAi (((k₂ N + j.val : ℕ) : ℝ) * meshH N + s) else 0)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < M N),
          meshH N * (Real.airyAi ((k₁ N : ℝ) * meshH N + (j.val : ℝ) * meshH N + s) *
            Real.airyAi ((k₂ N : ℝ) * meshH N + (j.val : ℝ) * meshH N + s)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiff : k₁ N + j.val < N - 1 ∧ k₂ N + j.val < N - 1 ↔ j.val < M N := by
        dsimp [M]; omega
      by_cases hj : j.val < M N
      · have hboth := hiff.mpr hj
        simp only [hboth.1, hboth.2, hj, ↓reduceIte]
        have h1 : (((k₁ N + j.val : ℕ) : ℝ) * meshH N + s) =
            (k₁ N : ℝ) * meshH N + (j.val : ℝ) * meshH N + s := by push_cast; ring
        have h2 : (((k₂ N + j.val : ℕ) : ℝ) * meshH N + s) =
            (k₂ N : ℝ) * meshH N + (j.val : ℝ) * meshH N + s := by push_cast; ring
        rw [h1, h2]; ring
      · have hnot : ¬ (k₁ N + j.val < N - 1 ∧ k₂ N + j.val < N - 1) := mt hiff.mp hj
        simp only [hj, ↓reduceIte]
        by_cases ha : k₁ N + j.val < N - 1
        · have hb : ¬ (k₂ N + j.val < N - 1) := fun hb ↦ hnot ⟨ha, hb⟩
          simp [ha, hb]
        · simp [ha]
    have hfin :
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < M N),
          meshH N * (Real.airyAi ((k₁ N : ℝ) * meshH N + (j.val : ℝ) * meshH N + s) *
            Real.airyAi ((k₂ N : ℝ) * meshH N + (j.val : ℝ) * meshH N + s)) =
        ∑ j : Fin (M N),
          meshH N * (Real.airyAi ((k₁ N : ℝ) * meshH N + (j.val : ℝ) * meshH N + s) *
            Real.airyAi ((k₂ N : ℝ) * meshH N + (j.val : ℝ) * meshH N + s)) := by
      by_cases hM0 : M N = 0
      · have hfilt0 : Finset.univ.filter (fun j : Fin N ↦ j.val < M N) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro j _; omega
        rw [hfilt0, Finset.sum_empty]
        exact (Finset.sum_eq_zero fun j _ ↦ by have := j.isLt; omega).symm
      · refine Finset.sum_nbij'
          (fun j : Fin N ↦ ⟨min j.val (M N - 1), by omega⟩)
          (fun j : Fin (M N) ↦ ⟨j.val, by have := j.isLt; dsimp [M] at this; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun j hj ↦ by
            rw [Finset.mem_filter] at hj
            exact Fin.ext (Nat.min_eq_left (show j.val ≤ M N - 1 by omega)))
          (fun j _ ↦ by
            have hj : j.val < M N := j.isLt
            exact Fin.ext (Nat.min_eq_left (show j.val ≤ M N - 1 by omega)))
          (fun j hj ↦ by
            rw [Finset.mem_filter] at hj
            dsimp only
            rw [Nat.min_eq_left (show j.val ≤ M N - 1 by omega)])
    rw [hflt, hfin, sum_step_Ioc_meshH N (M N)
      (fun m ↦ Real.airyAi ((k₁ N : ℝ) * meshH N + (m : ℝ) * meshH N + s) *
        Real.airyAi ((k₂ N : ℝ) * meshH N + (m : ℝ) * meshH N + s)),
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
  simp_rw [hsum_eq]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun t ↦ (C1 ^ 2 * Real.exp (2 - 2 * s)) * Real.exp (-2 * t))
    (fun N ↦ measurable_step_indicator_Ioi N (M N)
      (fun m ↦ Real.airyAi ((k₁ N : ℝ) * meshH N + (m : ℝ) * meshH N + s) *
        Real.airyAi ((k₂ N : ℝ) * meshH N + (m : ℝ) * meshH N + s)))
    ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul _) ?_ ?_
  · intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [F]
    by_cases hmem : t ∈ Set.Ioc 0 ((M N : ℝ) * meshH N)
    · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul]
      have hm := (mem_Ioc_of_pos_le (N := M N) (meshH_pos N) hmem.1 hmem.2).2
      have hlo : t - 1 ≤ (cellIdx (M N) (meshH N) t : ℝ) * meshH N := by
        linarith [hm.2, meshH_le_one N]
      have hk1n : 0 ≤ (k₁ N : ℝ) * meshH N := mul_nonneg (Nat.cast_nonneg _) (meshH_pos N).le
      have hk2n : 0 ≤ (k₂ N : ℝ) * meshH N := mul_nonneg (Nat.cast_nonneg _) (meshH_pos N).le
      calc |Real.airyAi ((k₁ N : ℝ) * meshH N + (cellIdx (M N) (meshH N) t : ℝ) * meshH N + s)| *
            |Real.airyAi ((k₂ N : ℝ) * meshH N + (cellIdx (M N) (meshH N) t : ℝ) * meshH N + s)|
          ≤ (C1 * Real.exp (-((k₁ N : ℝ) * meshH N +
                (cellIdx (M N) (meshH N) t : ℝ) * meshH N + s))) *
            (C1 * Real.exp (-((k₂ N : ℝ) * meshH N +
                (cellIdx (M N) (meshH N) t : ℝ) * meshH N + s))) :=
            mul_le_mul (hAi_bound _) (hAi_bound _) (abs_nonneg _) (by positivity)
        _ ≤ (C1 * Real.exp ((1 - s) + -t)) * (C1 * Real.exp ((1 - s) + -t)) := by
            gcongr <;> linarith
        _ = (C1 ^ 2 * Real.exp (2 - 2 * s)) * Real.exp (-2 * t) := by
            rw [Real.exp_add, show Real.exp (2 - 2 * s) = Real.exp (1 - s) * Real.exp (1 - s) by
              rw [← Real.exp_add]; congr 1; ring,
              show Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) by
              rw [← Real.exp_add]; congr 1; ring]; ring
    · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hcell_M : Tendsto (fun N ↦ (cellIdx (M N) (meshH N) t : ℝ) * meshH N) atTop (nhds t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N ↦ t - meshH N)
        (h := fun _ ↦ t) (by simpa using tendsto_const_nhds.sub tendsto_meshH)
        tendsto_const_nhds ?_ ?_
      · filter_upwards [hMh_top.eventually (eventually_ge_atTop t)] with N hN
        linarith [(mem_Ioc_of_pos_le (N := M N) (meshH_pos N) ht hN).2.2]
      · filter_upwards [hMh_top.eventually (eventually_ge_atTop t)] with N hN
        linarith [(mem_Ioc_of_pos_le (N := M N) (meshH_pos N) ht hN).2.1]
    have hlim1 := Real.continuous_airyAi.continuousAt.tendsto.comp
      ((hk₁.add hcell_M).add (tendsto_const_nhds (x := s)))
    have hlim2 := Real.continuous_airyAi.continuousAt.tendsto.comp
      ((hk₂.add hcell_M).add (tendsto_const_nhds (x := s)))
    have hprod := hlim1.mul hlim2
    refine (hprod.congr' ?_).trans (by
      rw [show u₁ + t + s = u₁ + s + t by ring, show u₂ + t + s = u₂ + s + t by ring])
    filter_upwards [hMh_top.eventually (eventually_ge_atTop t)] with N hN
    dsimp only [F]
    have hmem : t ∈ Set.Ioc 0 ((M N : ℝ) * meshH N) := ⟨ht, hN⟩
    rw [Set.indicator_of_mem hmem]; rfl

end ProbabilityTheory
