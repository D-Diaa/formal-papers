/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.ParabolicSPDE.LatticeMartingale
public import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Fourth-Moment Increments and Discrete Uniform Compact Containment

This file proves the two main uniform-in-`n` regularity estimates for the discrete lattice
branching-walk Markov chain `chainState`:

1. **Uniform fourth-moment increment bounds** (`integral_chainMart_sub_four_le`,
   `exists_abs_rwOp_sub_self_le_timeStep`, `exists_uniform_chainPair_sub_four_bound`):
   for every `c : TestFnCode d` and horizon `T`,
   `E[(⟨Y_{k₂}, f⟩ - ⟨Y_{k₁}, f⟩)^4] ≤ K ((k₂ - k₁) δ_n)^2` uniformly in `n`.
2. **Discrete uniform compact containment** (`discrete_uniform_compact_containment`):
   using `TauCeti.sq_partialSups_le_four_mul_sq_sub_sum` and the sqrt-free inequality
   `M * Z ≤ A * Z + M^4 / A^2`,
   `sup_n E[partialSups (chainPair (testFnEval (.cutoff R))) N] → 0` as `R → ∞`.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Uniform Fourth-Moment Increment Bounds -/

section FourthMomentIncrements

private lemma integral_add_pow_four_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsFiniteMeasure P] {S D : α → ℝ} {BS BD : ℝ}
    (hBS : 0 ≤ BS)
    (hS_meas : Measurable S) (hD_meas : Measurable D)
    (hS_bdd : ∀ ω, |S ω| ≤ BS) (hD_bdd : ∀ ω, |D ω| ≤ BD) :
    ∫ ω, (S ω + D ω) ^ 4 ∂P ≤
      (∫ ω, (S ω) ^ 4 ∂P) + 4 * (∫ ω, (S ω) ^ 3 * D ω ∂P) +
      8 * (∫ ω, (S ω) ^ 2 * (D ω) ^ 2 ∂P) + 3 * (∫ ω, (D ω) ^ 4 ∂P) := by
  have hpt : ∀ ω, (S ω + D ω) ^ 4 ≤ (S ω) ^ 4 + 4 * ((S ω) ^ 3 * D ω) +
      8 * ((S ω) ^ 2 * (D ω) ^ 2) + 3 * (D ω) ^ 4 := fun ω ↦ by
    have hsq : 0 ≤ (S ω * D ω - (D ω) ^ 2) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (S ω * D ω + (D ω) ^ 2) ^ 2 := sq_nonneg _
    nlinarith
  have iS4 : Integrable (fun ω ↦ (S ω) ^ 4) P :=
    Integrable.of_bound (hS_meas.pow_const 4).aestronglyMeasurable (BS ^ 4) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS_bdd ω) 4)
  have iS3D : Integrable (fun ω ↦ 4 * ((S ω) ^ 3 * D ω)) P :=
    Integrable.of_bound (((hS_meas.pow_const 3).mul hD_meas).const_mul 4).aestronglyMeasurable
      (4 * BS ^ 3 * BD) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hS_bdd ω) 3) (hD_bdd ω)
          (abs_nonneg _) (by positivity)
        nlinarith)
  have iS2D2 : Integrable (fun ω ↦ 8 * ((S ω) ^ 2 * (D ω) ^ 2)) P :=
    Integrable.of_bound
      (((hS_meas.pow_const 2).mul (hD_meas.pow_const 2)).const_mul 8).aestronglyMeasurable
      (8 * BS ^ 2 * BD ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
          abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        have := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hS_bdd ω) 2)
          (pow_le_pow_left₀ (abs_nonneg _) (hD_bdd ω) 2) (by positivity) (by positivity)
        nlinarith)
  have iD4 : Integrable (fun ω ↦ 3 * (D ω) ^ 4) P :=
    Integrable.of_bound ((hD_meas.pow_const 4).const_mul 3).aestronglyMeasurable
      (3 * BD ^ 4) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hD_bdd ω) 4)
          (by norm_num))
  have i12 : Integrable (fun ω ↦ (S ω) ^ 4 + 4 * ((S ω) ^ 3 * D ω)) P := iS4.add iS3D
  have i123 : Integrable (fun ω ↦ (S ω) ^ 4 + 4 * ((S ω) ^ 3 * D ω) +
      8 * ((S ω) ^ 2 * (D ω) ^ 2)) P := i12.add iS2D2
  have iall : Integrable (fun ω ↦ (S ω) ^ 4 + 4 * ((S ω) ^ 3 * D ω) +
      8 * ((S ω) ^ 2 * (D ω) ^ 2) + 3 * (D ω) ^ 4) P := i123.add iD4
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) iall
    (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_add i123 iD4, integral_add i12 iS2D2, integral_add iS4 iS3D,
    integral_const_mul, integral_const_mul, integral_const_mul]

private lemma sq_mul_qv_young {S Q M δ M_f C_g a : ℝ}
    (hδ : 0 ≤ δ) (hCg : 0 ≤ C_g) (ha : 0 < a)
    (hQ : Q ≤ δ * M_f ^ 2 * (1 + 2 * C_g) * (M + M ^ 2)) :
    let C_Q := 2 * M_f ^ 2 * (1 + 2 * C_g)
    S ^ 2 * Q ≤ (C_Q * δ * a / 2) * S ^ 4 + (C_Q * δ / a) * (1 + M ^ 4) := by
  intro C_Q
  have hCQ : 0 ≤ C_Q := by positivity
  have hM12 : M + M ^ 2 ≤ 2 * (1 + M ^ 2) := by nlinarith [sq_nonneg (M - 1)]
  have hqv2 : Q ≤ C_Q * δ * (1 + M ^ 2) := by
    refine hQ.trans ?_
    have hnn : 0 ≤ δ * M_f ^ 2 * (1 + 2 * C_g) := by positivity
    have hrew : C_Q * δ * (1 + M ^ 2) = δ * M_f ^ 2 * (1 + 2 * C_g) * (2 * (1 + M ^ 2)) := by
      dsimp only [C_Q]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hM12 hnn
  have hamgm : S ^ 2 * (1 + M ^ 2) ≤ (a / 2) * S ^ 4 + (1 / (2 * a)) * (1 + M ^ 2) ^ 2 := by
    have hdiv : 0 ≤ (a * S ^ 2 - (1 + M ^ 2)) ^ 2 / (2 * a) := by positivity
    have hexp : (a * S ^ 2 - (1 + M ^ 2)) ^ 2 / (2 * a) =
        (a / 2) * S ^ 4 + (1 / (2 * a)) * (1 + M ^ 2) ^ 2 - S ^ 2 * (1 + M ^ 2) := by
      field_simp [ha.ne']; ring
    linarith
  have hsqM : (1 + M ^ 2) ^ 2 ≤ 2 * (1 + M ^ 4) := by nlinarith [sq_nonneg (M ^ 2 - 1)]
  have h1 : S ^ 2 * Q ≤ C_Q * δ * (S ^ 2 * (1 + M ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hqv2 (sq_nonneg S)
    linarith
  have h2 : C_Q * δ * (S ^ 2 * (1 + M ^ 2)) ≤
      C_Q * δ * ((a / 2) * S ^ 4 + (1 / (2 * a)) * (2 * (1 + M ^ 4))) := by
    refine mul_le_mul_of_nonneg_left (hamgm.trans ?_) (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqM (by positivity))
  refine h1.trans (h2.trans_eq ?_)
  field_simp [ha.ne']

/-- Uniform fourth-moment increment bound for the discrete martingale `chainMart`:
`E[(M_{k₂}(f) - M_{k₁}(f))^4] ≤ K * ((k₂ - k₁) * δ_n)^2`, proved via sqrt-free induction. -/
theorem integral_chainMart_sub_four_le {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g M_f : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x, |f x| ≤ M_f)
    {T k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂ : (k₂ : ℝ) * timeStep d n C_g ≤ (T : ℝ) + 2) :
    ∫ ω, (chainMart d n μ C_g h f k₂ ω - chainMart d n μ C_g h f k₁ ω) ^ 4 ∂chainP d n ≤
      (4800 * (1 + C_g ^ 2) * M_f ^ 4 + 128 * M_f ^ 4 * (1 + 2 * C_g) ^ 2) *
        massMomentBound μ C_g T * (((k₂ - k₁ : ℕ) : ℝ) * timeStep d n C_g) ^ 2 := by
  have hCg : 0 ≤ C_g := by simpa using hsum 0 0
  have hMf : 0 ≤ M_f := (abs_nonneg _).trans (hf 0)
  set δ := timeStep d n C_g
  set B₄ := massMomentBound μ C_g T
  set C_Q : ℝ := 2 * M_f ^ 2 * (1 + 2 * C_g)
  set A : ℝ := (4800 * (1 + C_g ^ 2) * M_f ^ 4 + 128 * M_f ^ 4 * (1 + 2 * C_g) ^ 2) * B₄
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hB₄ : 0 < B₄ := massMomentBound_pos μ C_g T
  have hA_ge1 : 4800 * (1 + C_g ^ 2) * M_f ^ 4 * B₄ ≤ A := by
    dsimp only [A]; nlinarith [mul_nonneg (sq_nonneg (M_f ^ 2 * (1 + 2 * C_g))) hB₄.le]
  have hA_ge2 : 32 * C_Q ^ 2 * B₄ ≤ A := by
    have hCQ2 : 32 * C_Q ^ 2 = 128 * M_f ^ 4 * (1 + 2 * C_g) ^ 2 := by dsimp only [C_Q]; ring
    dsimp only [A]; rw [hCQ2]
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + C_g ^ 2) (by positivity))
      hB₄.le]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
    have hkm : ((k₁ + m : ℕ) : ℝ) * δ ≤ (T : ℝ) + 2 := by
      refine le_trans ?_ hk₂
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (k₁ + m)) hδ.le
    have ih' := ih (Nat.le_add_right k₁ m) hkm
    set j := k₁ + m
    let S : ChainΩ d n → ℝ := fun ω ↦
      chainMart d n μ C_g h f j ω - chainMart d n μ C_g h f k₁ ω
    let D : ChainΩ d n → ℝ := fun ω ↦ chainMartInc d n μ C_g h f j ω
    have hS_meas : Measurable S :=
      (measurable_chainMart d n μ C_g h f j).sub (measurable_chainMart d n μ C_g h f k₁)
    have hD_meas : Measurable D := measurable_chainMartInc d n μ C_g h f j
    obtain ⟨BS1, hBS1, hms1⟩ := exists_abs_chainMart_le (d := d) (n := n) μ hsum f j
    obtain ⟨BS0, hBS0, hms0⟩ := exists_abs_chainMart_le (d := d) (n := n) μ hsum f k₁
    obtain ⟨BD, _, hmd⟩ := exists_abs_chainMartInc_le (d := d) (n := n) μ hsum f j
    have hS_bdd : ∀ ω, |S ω| ≤ BS1 + BS0 := fun ω ↦
      (abs_sub _ _).trans (add_le_add (hms1 ω) (hms0 ω))
    have hS_past : ∀ ω₁ ω₂ : ChainΩ d n, (∀ i < j, ω₁ i = ω₂ i) → S ω₁ = S ω₂ :=
      fun ω₁ ω₂ heq ↦ by
        dsimp only [S]
        rw [chainMart_depends_on_past d n μ C_g h f j heq,
          chainMart_depends_on_past d n μ C_g h f k₁ (fun i hi ↦ heq i (by omega))]
    have hstep_eq : ∀ ω,
        chainMart d n μ C_g h f (k₁ + (m + 1)) ω - chainMart d n μ C_g h f k₁ ω = S ω + D ω :=
      fun ω ↦ by
        rw [show k₁ + (m + 1) = j + 1 by omega, chainMart_succ]; dsimp only [S, D]; ring
    simp_rw [hstep_eq]
    have iS4 : Integrable (fun ω ↦ (S ω) ^ 4) (chainP d n) :=
      Integrable.of_bound (hS_meas.pow_const 4).aestronglyMeasurable ((BS1 + BS0) ^ 4)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hS_bdd ω) 4)
    have hle_int := integral_add_pow_four_le (chainP d n) (add_nonneg hBS1 hBS0)
      hS_meas hD_meas hS_bdd hmd
    have hterm31 : ∫ ω, (S ω) ^ 3 * D ω ∂chainP d n = 0 :=
      integral_past_mul_chainMartInc μ hsum f j (fun ω ↦ (S ω) ^ 3) (hS_meas.pow_const 3)
        ⟨(BS1 + BS0) ^ 3, fun ω ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS_bdd ω) 3⟩
        (fun ω₁ ω₂ heq ↦ by rw [hS_past ω₁ ω₂ heq])
    have htermD4 : ∫ ω, (D ω) ^ 4 ∂chainP d n ≤
        1600 * δ ^ 2 * M_f ^ 4 * (1 + C_g ^ 2) * B₄ :=
      integral_chainMartInc_pow_four_le μ hsum htrunc hf hkm
    by_cases hm0 : m = 0
    · subst hm0
      have hS0 : ∀ ω, S ω = 0 := fun ω ↦ by simp [S, j]
      simp_rw [hS0] at hle_int ⊢
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        integral_zero, mul_zero, add_zero, zero_add] at hle_int ⊢
      refine hle_int.trans ?_
      have hcast : ((0 + 1 : ℕ) : ℝ) * δ = δ := by simp
      rw [hcast]
      nlinarith [sq_nonneg δ]
    · by_cases hMf0 : M_f = 0
      · have hzero : ∀ ω, chainMart d n μ C_g h f (k₁ + (m + 1)) ω -
            chainMart d n μ C_g h f k₁ ω = 0 := fun ω ↦ by
          have hf0 : ∀ x, f x = 0 := fun x ↦ by
            have := hf x; rw [hMf0] at this; exact abs_nonpos_iff.mp this
          have hci0 : ∀ i, chainMartInc d n μ C_g h f i ω = 0 := fun i ↦ by
            rw [chainMartInc_def]
            have hrw0 : ∀ z, rwOp d n C_g f z = 0 := fun z ↦ by
              have := abs_rwOp_le (d := d) (n := n) (C_g := C_g) hf z
              rw [hMf0] at this; exact abs_nonpos_iff.mp this
            have hp0 : chainPair d n μ C_g h f (i + 1) ω = 0 := by
              have := abs_chainPair_le (μ := μ) hsum hf (i + 1) ω
              rw [hMf0, zero_mul] at this
              exact abs_nonpos_iff.mp this
            simp [hp0, hrw0]
          have hcm0 : ∀ r, chainMart d n μ C_g h f r ω = 0 := fun r ↦ by
            induction r with
            | zero => simp
            | succ r ihr => rw [chainMart_succ, ihr, hci0 r, add_zero]
          rw [hcm0, hcm0, sub_self]
        simp_rw [← hstep_eq, hzero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
        positivity
      · have hMf_pos : 0 < M_f := lt_of_le_of_ne hMf (Ne.symm hMf0)
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have hCQ_pos : 0 < C_Q := by dsimp only [C_Q]; positivity
        have hterm22 : ∫ ω, (S ω) ^ 2 * (D ω) ^ 2 ∂chainP d n =
            ∫ ω, (S ω) ^ 2 * chainQVInc d n μ C_g h f j ω ∂chainP d n :=
          integral_past_mul_chainMartInc_sq μ hsum f j (fun ω ↦ (S ω) ^ 2) (hS_meas.pow_const 2)
            ⟨(BS1 + BS0) ^ 2, fun ω ↦ by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS_bdd ω) 2⟩
            (fun ω₁ ω₂ heq ↦ by rw [hS_past ω₁ ω₂ heq])
        let a : ℝ := 1 / (4 * C_Q * ((m : ℝ) * δ))
        have ha : 0 < a := by positivity
        have hqv_pt : ∀ ω : ChainΩ d n,
            (S ω) ^ 2 * chainQVInc d n μ C_g h f j ω ≤
              (C_Q * δ * a / 2) * (S ω) ^ 4 +
                (C_Q * δ / a) * (1 + (chainMass d n μ C_g h j ω) ^ 4) := fun ω ↦
          sq_mul_qv_young hδ.le hCg ha (chainQVInc_le (μ := μ) hsum htrunc hf j ω)
        obtain ⟨Bmj, hBmj, hmass_j⟩ := exists_sum_chainState_le (d := d) (n := n) μ hsum j
        have iM4 : Integrable (fun ω ↦ (C_Q * δ / a) * (1 + (chainMass d n μ C_g h j ω) ^ 4))
            (chainP d n) :=
          Integrable.of_bound
            ((measurable_const.add ((measurable_chainMass d n μ C_g h j).pow_const 4)).const_mul
              _).aestronglyMeasurable
            ((C_Q * δ / a) * (1 + Bmj ^ 4)) (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left
                (add_le_add le_rfl (pow_le_pow_left₀ (chainMass_nonneg hsum j ω) (hmass_j ω) 4))
                (by positivity))
        have iS4a : Integrable (fun ω ↦ (C_Q * δ * a / 2) * (S ω) ^ 4) (chainP d n) :=
          iS4.const_mul _
        have hterm22_le : ∫ ω, (S ω) ^ 2 * (D ω) ^ 2 ∂chainP d n ≤
            (C_Q * δ * a / 2) * (∫ ω, (S ω) ^ 4 ∂chainP d n) +
              (C_Q * δ / a) * B₄ := by
          rw [hterm22]
          have hnn_qv : ∀ ω, 0 ≤ (S ω) ^ 2 * chainQVInc d n μ C_g h f j ω := fun ω ↦
            mul_nonneg (sq_nonneg _) (chainQVInc_nonneg hsum f j ω)
          refine (integral_mono_of_nonneg (ae_of_all _ hnn_qv) (iS4a.add iM4)
            (ae_of_all _ hqv_pt)).trans ?_
          dsimp only [Pi.add_apply]
          rw [integral_add iS4a iM4, integral_const_mul, integral_const_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (integral_one_add_chainMass_pow_four_le_bound μ hsum htrunc hkm) (by positivity))
        have hcoef1 : 8 * (C_Q * δ * a / 2) * (A * ((m : ℝ) * δ) ^ 2) =
            A * (m : ℝ) * δ ^ 2 := by
          dsimp only [a]
          field_simp [hCQ_pos.ne', hm_pos.ne', hδ.ne']
          ring
        have hcoef2 : 8 * (C_Q * δ / a) * B₄ = 32 * C_Q ^ 2 * B₄ * (m : ℝ) * δ ^ 2 := by
          dsimp only [a]
          field_simp [hCQ_pos.ne', hm_pos.ne', hδ.ne']
          ring
        have h8 : 8 * ∫ ω, (S ω) ^ 2 * (D ω) ^ 2 ∂chainP d n ≤
            A * (m : ℝ) * δ ^ 2 + 32 * C_Q ^ 2 * B₄ * (m : ℝ) * δ ^ 2 := by
          have h8a := mul_le_mul_of_nonneg_left hterm22_le (by norm_num : (0 : ℝ) ≤ 8)
          have h8b : 8 * (C_Q * δ * a / 2) * ∫ ω, (S ω) ^ 4 ∂chainP d n ≤
              8 * (C_Q * δ * a / 2) * (A * ((m : ℝ) * δ) ^ 2) :=
            mul_le_mul_of_nonneg_left ih' (by positivity)
          linarith [hcoef1, hcoef2]
        have h3D : 3 * ∫ ω, (D ω) ^ 4 ∂chainP d n ≤ A * δ ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left htermD4 (by norm_num : (0 : ℝ) ≤ 3)
          have hrew : 3 * (1600 * δ ^ 2 * M_f ^ 4 * (1 + C_g ^ 2) * B₄) =
              (4800 * (1 + C_g ^ 2) * M_f ^ 4 * B₄) * δ ^ 2 := by ring
          rw [hrew] at hmul
          exact hmul.trans (mul_le_mul_of_nonneg_right hA_ge1 (sq_nonneg δ))
        have hmid : 32 * C_Q ^ 2 * B₄ * (m : ℝ) * δ ^ 2 ≤ A * (m : ℝ) * δ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hA_ge2 hm_pos.le) (sq_nonneg δ)
        rw [hterm31, mul_zero, add_zero] at hle_int
        have hgoal : A * (((m + 1 : ℕ) : ℝ) * δ) ^ 2 =
            A * ((m : ℝ) * δ) ^ 2 + 2 * A * (m : ℝ) * δ ^ 2 + A * δ ^ 2 := by
          push_cast; ring
        rw [hgoal]
        linarith

/-- Uniform-in-`n` drift step bound `|rwOp f z - f(x_z)| ≤ C_D * δ_n` for `f = testFnEval c`. -/
theorem exists_abs_rwOp_sub_self_le_timeStep {d : ℕ} (C_g : ℝ) (c : TestFnCode d) :
    ∃ C_D ≥ 0, ∀ (n : ℕ) (z : Lat d n),
      |rwOp d n C_g (testFnEval c) z - testFnEval c (gridPt d n z)| ≤
        C_D * timeStep d n C_g := by
  have hc2 := isBoundedC2_testFnEval c
  obtain ⟨M_f, hMf⟩ := hc2.2.1
  obtain ⟨M_Δ, hMΔ⟩ := hc2.2.2.2
  have hMf0 : 0 ≤ M_f := (abs_nonneg _).trans (hMf 0)
  have hMΔ0 : 0 ≤ M_Δ := (abs_nonneg _).trans (hMΔ 0)
  obtain ⟨N₀, hN₀⟩ := rwOp_sub_laplacian_tendsto_zero C_g c 1 zero_lt_one
  let C_init : ℝ := ∑ m ∈ Finset.range N₀, 2 * M_f * (stepCount d m C_g : ℝ)
  have hC_init : 0 ≤ C_init := Finset.sum_nonneg fun m _ ↦ by positivity
  refine ⟨max (M_Δ + 1) C_init, le_trans (by linarith) (le_max_left _ _), fun n z ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · have hconv := hN₀ n hn z
    have hdiv : |(rwOp d n C_g (testFnEval c) z - testFnEval c (gridPt d n z)) /
        timeStep d n C_g| ≤ M_Δ + 1 := by
      have htri := abs_sub_abs_le_abs_sub
        ((rwOp d n C_g (testFnEval c) z - testFnEval c (gridPt d n z)) / timeStep d n C_g)
        (Laplacian.laplacian (testFnEval c) (gridPt d n z))
      linarith [hMΔ (gridPt d n z)]
    have hδ := timeStep_pos d n C_g
    rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le)
  · have hlt : n < N₀ := Nat.lt_of_not_ge hn
    have h2 : |rwOp d n C_g (testFnEval c) z - testFnEval c (gridPt d n z)| ≤ 2 * M_f := by
      linarith [abs_sub (rwOp d n C_g (testFnEval c) z) (testFnEval c (gridPt d n z)),
        abs_rwOp_le hMf (d := d) (n := n) (C_g := C_g) z, hMf (gridPt d n z)]
    have hsc := stepCount_mul_timeStep d n C_g
    have hle_init : 2 * M_f * (stepCount d n C_g : ℝ) ≤ C_init :=
      Finset.single_le_sum (f := fun m ↦ 2 * M_f * (stepCount d m C_g : ℝ))
        (fun m _ ↦ by positivity) (Finset.mem_range.mpr hlt)
    calc |rwOp d n C_g (testFnEval c) z - testFnEval c (gridPt d n z)|
        ≤ 2 * M_f := h2
      _ = (2 * M_f * (stepCount d n C_g : ℝ)) * timeStep d n C_g := by
          rw [mul_assoc, hsc, mul_one]
      _ ≤ max (M_Δ + 1) C_init * timeStep d n C_g :=
          mul_le_mul_of_nonneg_right (hle_init.trans (le_max_right _ _)) (timeStep_pos d n C_g).le

/-- Uniform fourth-moment increment bound for `chainPair (testFnEval c)`:
`E[(⟨Y_{k₂}, f⟩ - ⟨Y_{k₁}, f⟩)^4] ≤ K * ((k₂ - k₁) * δ_n)^2` for all `k₁ ≤ k₂` in `[0, T + 2]`. -/
theorem exists_uniform_chainPair_sub_four_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (c : TestFnCode d) (T : ℕ) :
    ∃ K ≥ 0, ∀ (n k₁ k₂ : ℕ), k₁ ≤ k₂ →
      (k₂ : ℝ) * timeStep d n C_g ≤ (T : ℝ) + 2 →
      ∫ ω, (chainPair d n μ C_g h (testFnEval c) k₂ ω -
          chainPair d n μ C_g h (testFnEval c) k₁ ω) ^ 4 ∂chainP d n ≤
        K * (((k₂ - k₁ : ℕ) : ℝ) * timeStep d n C_g) ^ 2 := by
  obtain ⟨M_f, hMf⟩ := (isBoundedC2_testFnEval c).2.1
  obtain ⟨C_D, hCD, hdrift⟩ := exists_abs_rwOp_sub_self_le_timeStep C_g c
  set B₄ := massMomentBound μ C_g T
  have hB₄ : 0 < B₄ := massMomentBound_pos μ C_g T
  let K_mart : ℝ :=
    (4800 * (1 + C_g ^ 2) * M_f ^ 4 + 128 * M_f ^ 4 * (1 + 2 * C_g) ^ 2) * B₄
  let K_drift : ℝ := C_D ^ 4 * ((T : ℝ) + 2) ^ 2 * B₄
  refine ⟨8 * K_drift + 8 * K_mart, by positivity,
    fun n k₁ k₂ hk hk₂ ↦ ?_⟩
  set δ := timeStep d n C_g
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hsplit : ∀ ω : ChainΩ d n,
      chainPair d n μ C_g h (testFnEval c) k₂ ω - chainPair d n μ C_g h (testFnEval c) k₁ ω =
        (∑ j ∈ Finset.Ico k₁ k₂, chainDriftInc d n μ C_g h (testFnEval c) j ω) +
          (chainMart d n μ C_g h (testFnEval c) k₂ ω -
            chainMart d n μ C_g h (testFnEval c) k₁ ω) := fun ω ↦ by
    have h1 := chainPair_sub_init_eq d n μ C_g h (testFnEval c) k₁ ω
    have h2 := chainPair_sub_init_eq d n μ C_g h (testFnEval c) k₂ ω
    have hIco : ∑ j ∈ Finset.range k₂, chainDriftInc d n μ C_g h (testFnEval c) j ω =
        (∑ j ∈ Finset.range k₁, chainDriftInc d n μ C_g h (testFnEval c) j ω) +
          ∑ j ∈ Finset.Ico k₁ k₂, chainDriftInc d n μ C_g h (testFnEval c) j ω := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        not_le.mpr (Finset.mem_range.mp hx1) (Finset.mem_Ico.mp hx2).1)]
      simp only [Finset.range_eq_Ico]
      rw [Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hk]
    linarith
  have hpt : ∀ ω : ChainΩ d n,
      (chainPair d n μ C_g h (testFnEval c) k₂ ω -
          chainPair d n μ C_g h (testFnEval c) k₁ ω) ^ 4 ≤
        8 * (∑ j ∈ Finset.Ico k₁ k₂, chainDriftInc d n μ C_g h (testFnEval c) j ω) ^ 4 +
        8 * (chainMart d n μ C_g h (testFnEval c) k₂ ω -
          chainMart d n μ C_g h (testFnEval c) k₁ ω) ^ 4 := fun ω ↦ by
    rw [hsplit ω]
    set a := ∑ j ∈ Finset.Ico k₁ k₂, chainDriftInc d n μ C_g h (testFnEval c) j ω
    set b := chainMart d n μ C_g h (testFnEval c) k₂ ω - chainMart d n μ C_g h (testFnEval c) k₁ ω
    have h1 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have h2 : ((a + b) ^ 2) ^ 2 ≤ (2 * a ^ 2 + 2 * b ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have hdrift_pt : ∀ ω : ChainΩ d n,
      (∑ j ∈ Finset.Ico k₁ k₂, chainDriftInc d n μ C_g h (testFnEval c) j ω) ^ 4 ≤
        C_D ^ 4 * δ ^ 4 * ((k₂ - k₁ : ℕ) : ℝ) ^ 3 *
          ∑ j ∈ Finset.Ico k₁ k₂, (chainMass d n μ C_g h j ω) ^ 4 := fun ω ↦ by
    have habs : |∑ j ∈ Finset.Ico k₁ k₂, chainDriftInc d n μ C_g h (testFnEval c) j ω| ≤
        C_D * δ * ∑ j ∈ Finset.Ico k₁ k₂, chainMass d n μ C_g h j ω := by
      calc |∑ j ∈ Finset.Ico k₁ k₂, _|
          ≤ ∑ j ∈ Finset.Ico k₁ k₂, |chainDriftInc d n μ C_g h (testFnEval c) j ω| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.Ico k₁ k₂, (C_D * δ) * chainMass d n μ C_g h j ω := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [chainDriftInc_def]
            calc |∑ z : Lat d n, chainState d n μ C_g h j ω z *
                    (rwOp d n C_g (testFnEval c) z - testFnEval c (gridPt d n z))|
                ≤ ∑ z : Lat d n, chainState d n μ C_g h j ω z * (C_D * δ) := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
                  rw [abs_mul, abs_of_nonneg (chainState_nonneg hsum j ω z)]
                  exact mul_le_mul_of_nonneg_left (hdrift n z) (chainState_nonneg hsum j ω z)
              _ = (C_D * δ) * chainMass d n μ C_g h j ω := by
                  rw [← Finset.sum_mul, mul_comm]; rfl
        _ = C_D * δ * ∑ j ∈ Finset.Ico k₁ k₂, chainMass d n μ C_g h j ω := by
            rw [← Finset.mul_sum]
    have hpow4 : (∑ j ∈ Finset.Ico k₁ k₂, chainDriftInc d n μ C_g h (testFnEval c) j ω) ^ 4 ≤
        (C_D * δ) ^ 4 * (∑ j ∈ Finset.Ico k₁ k₂, chainMass d n μ C_g h j ω) ^ 4 := by
      have h4eq : ∀ x : ℝ, x ^ 4 = |x| ^ 4 := fun x ↦ by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [h4eq, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 4
    have hjensen : (∑ j ∈ Finset.Ico k₁ k₂, chainMass d n μ C_g h j ω) ^ 4 ≤
        ((k₂ - k₁ : ℕ) : ℝ) ^ 3 * ∑ j ∈ Finset.Ico k₁ k₂, (chainMass d n μ C_g h j ω) ^ 4 := by
      have hsq1 : (∑ j ∈ Finset.Ico k₁ k₂, chainMass d n μ C_g h j ω) ^ 2 ≤
          ((Finset.Ico k₁ k₂).card : ℝ) *
            ∑ j ∈ Finset.Ico k₁ k₂, (chainMass d n μ C_g h j ω) ^ 2 := by
        simpa [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico k₁ k₂) (fun _ ↦ (1 : ℝ))
            (fun j ↦ chainMass d n μ C_g h j ω)
      have hsq2 : (∑ j ∈ Finset.Ico k₁ k₂, (chainMass d n μ C_g h j ω) ^ 2) ^ 2 ≤
          ((Finset.Ico k₁ k₂).card : ℝ) *
            ∑ j ∈ Finset.Ico k₁ k₂, (chainMass d n μ C_g h j ω) ^ 4 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico k₁ k₂) (fun _ ↦ (1 : ℝ))
          (fun j ↦ (chainMass d n μ C_g h j ω) ^ 2)
        simpa [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ← pow_mul] using h
      have h4 : (∑ j ∈ Finset.Ico k₁ k₂, chainMass d n μ C_g h j ω) ^ 4 ≤
          ((Finset.Ico k₁ k₂).card : ℝ) ^ 2 *
            (∑ j ∈ Finset.Ico k₁ k₂, (chainMass d n μ C_g h j ω) ^ 2) ^ 2 := by
        have h := pow_le_pow_left₀ (sq_nonneg _) hsq1 2
        refine h.trans_eq' ?_ |> fun h' ↦ h'.trans_eq ?_
        · ring
        · ring
      have hcard : (Finset.Ico k₁ k₂).card = k₂ - k₁ := Nat.card_Ico k₁ k₂
      rw [hcard] at h4 hsq2
      calc (∑ j ∈ Finset.Ico k₁ k₂, chainMass d n μ C_g h j ω) ^ 4
          ≤ ((k₂ - k₁ : ℕ) : ℝ) ^ 2 *
              (((k₂ - k₁ : ℕ) : ℝ) * ∑ j ∈ Finset.Ico k₁ k₂, (chainMass d n μ C_g h j ω) ^ 4) :=
            h4.trans (mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _))
        _ = ((k₂ - k₁ : ℕ) : ℝ) ^ 3 * ∑ j ∈ Finset.Ico k₁ k₂, (chainMass d n μ C_g h j ω) ^ 4 := by
            ring
    calc (∑ j ∈ Finset.Ico k₁ k₂, chainDriftInc d n μ C_g h (testFnEval c) j ω) ^ 4
        ≤ (C_D * δ) ^ 4 * (((k₂ - k₁ : ℕ) : ℝ) ^ 3 *
            ∑ j ∈ Finset.Ico k₁ k₂, (chainMass d n μ C_g h j ω) ^ 4) :=
          hpow4.trans (mul_le_mul_of_nonneg_left hjensen (by positivity))
      _ = _ := by ring
  have hint_mass : ∀ j ∈ Finset.Ico k₁ k₂,
      Integrable (fun ω ↦ (chainMass d n μ C_g h j ω) ^ 4) (chainP d n) := fun j _ ↦ by
    obtain ⟨Bj, _, hbj⟩ := exists_sum_chainState_le (d := d) (n := n) μ hsum j
    exact Integrable.of_bound
      ((measurable_chainMass d n μ C_g h j).pow_const 4).aestronglyMeasurable
      (Bj ^ 4) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (chainMass_nonneg hsum j ω)]
        exact pow_le_pow_left₀ (chainMass_nonneg hsum j ω) (hbj ω) 4)
  have hint_d : Integrable (fun ω ↦
      8 * (C_D ^ 4 * δ ^ 4 * ((k₂ - k₁ : ℕ) : ℝ) ^ 3 *
        ∑ j ∈ Finset.Ico k₁ k₂, (chainMass d n μ C_g h j ω) ^ 4)) (chainP d n) :=
    ((integrable_finsetSum (Finset.Ico k₁ k₂) hint_mass).const_mul _).const_mul 8
  obtain ⟨Bm2, _, hm2⟩ := exists_abs_chainMart_le (d := d) (n := n) μ hsum (testFnEval c) k₂
  obtain ⟨Bm1, _, hm1⟩ := exists_abs_chainMart_le (d := d) (n := n) μ hsum (testFnEval c) k₁
  have hint_m : Integrable (fun ω ↦
      8 * (chainMart d n μ C_g h (testFnEval c) k₂ ω -
        chainMart d n μ C_g h (testFnEval c) k₁ ω) ^ 4) (chainP d n) :=
    Integrable.of_bound
      ((((measurable_chainMart d n μ C_g h (testFnEval c) k₂).sub
        (measurable_chainMart d n μ C_g h (testFnEval c) k₁)).pow_const 4).const_mul
        8).aestronglyMeasurable
      (8 * (Bm2 + Bm1) ^ 4) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hm2 ω) (hm1 ω))) 4)
          (by norm_num))
  have hmono := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) (hint_d.add hint_m)
    (ae_of_all _ fun ω ↦ (hpt ω).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hdrift_pt ω) (by norm_num)) le_rfl))
  refine hmono.trans ?_
  dsimp only [Pi.add_apply]
  rw [integral_add hint_d hint_m, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum (Finset.Ico k₁ k₂) hint_mass]
  have hsum_m4 : ∑ j ∈ Finset.Ico k₁ k₂, ∫ ω, (chainMass d n μ C_g h j ω) ^ 4 ∂chainP d n ≤
      ((k₂ - k₁ : ℕ) : ℝ) * B₄ := by
    calc ∑ j ∈ Finset.Ico k₁ k₂, ∫ ω, (chainMass d n μ C_g h j ω) ^ 4 ∂chainP d n
        ≤ ∑ _j ∈ Finset.Ico k₁ k₂, B₄ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjk : (j : ℝ) * δ ≤ (T : ℝ) + 2 := by
            refine le_trans ?_ hk₂
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Finset.mem_Ico.mp hj).2.le) hδ.le
          have h1 := integral_one_add_chainMass_pow_four_le_bound μ hsum htrunc hjk
          have hle : ∫ ω, (chainMass d n μ C_g h j ω) ^ 4 ∂chainP d n ≤
              ∫ ω, (1 + (chainMass d n μ C_g h j ω) ^ 4) ∂chainP d n :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
              ((integrable_const 1).add (hint_mass j hj)) (ae_of_all _ fun _ ↦ by linarith)
          exact hle.trans h1
      _ = ((k₂ - k₁ : ℕ) : ℝ) * B₄ := by
          simp [Finset.sum_const, Nat.card_Ico]
  have hdiff_le : (((k₂ - k₁ : ℕ) : ℝ) * δ) ^ 2 ≤ ((T : ℝ) + 2) ^ 2 := by
    have hle : ((k₂ - k₁ : ℕ) : ℝ) * δ ≤ (T : ℝ) + 2 := by
      refine le_trans ?_ hk₂
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k₂ k₁) hδ.le
    exact pow_le_pow_left₀ (by positivity) hle 2
  have hterm_d : 8 * (C_D ^ 4 * δ ^ 4 * ((k₂ - k₁ : ℕ) : ℝ) ^ 3 *
      ∑ j ∈ Finset.Ico k₁ k₂, ∫ ω, (chainMass d n μ C_g h j ω) ^ 4 ∂chainP d n) ≤
      8 * K_drift * (((k₂ - k₁ : ℕ) : ℝ) * δ) ^ 2 := by
    calc 8 * (C_D ^ 4 * δ ^ 4 * ((k₂ - k₁ : ℕ) : ℝ) ^ 3 *
          ∑ j ∈ Finset.Ico k₁ k₂, ∫ ω, (chainMass d n μ C_g h j ω) ^ 4 ∂chainP d n)
        ≤ 8 * (C_D ^ 4 * δ ^ 4 * ((k₂ - k₁ : ℕ) : ℝ) ^ 3 * (((k₂ - k₁ : ℕ) : ℝ) * B₄)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_m4 (by positivity))
            (by norm_num)
      _ = 8 * C_D ^ 4 * B₄ * ((((k₂ - k₁ : ℕ) : ℝ) * δ) ^ 2) *
            ((((k₂ - k₁ : ℕ) : ℝ) * δ) ^ 2) := by ring
      _ ≤ 8 * C_D ^ 4 * B₄ * ((T : ℝ) + 2) ^ 2 * ((((k₂ - k₁ : ℕ) : ℝ) * δ) ^ 2) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiff_le (by positivity))
            (sq_nonneg _)
      _ = 8 * K_drift * (((k₂ - k₁ : ℕ) : ℝ) * δ) ^ 2 := by dsimp only [K_drift]; ring
  have hterm_m := mul_le_mul_of_nonneg_left
    (integral_chainMart_sub_four_le μ hsum htrunc hMf hk hk₂) (by norm_num : (0 : ℝ) ≤ 8)
  linarith

end FourthMomentIncrements

/-! ### 2. Discrete Uniform Compact Containment -/

section CompactContainment

private lemma measurable_partialSups_real {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (N : ℕ) :
    Measurable (fun ω ↦ partialSups (fun k ↦ X k ω) N) := by
  induction N with
  | zero => simpa using hX 0
  | succ N ih =>
    have heq : (fun ω ↦ partialSups (fun k ↦ X k ω) (N + 1)) =
        fun ω ↦ max (partialSups (fun k ↦ X k ω) N) (X (N + 1) ω) := by
      ext ω; exact partialSups_succ (fun k ↦ X k ω) N
    rw [heq]
    exact ih.max (hX (N + 1))

private lemma partialSups_depends_on_past {d n : ℕ}
    {X : ℕ → ChainΩ d n → ℝ} (hX : ∀ k ω₁ ω₂, (∀ i < k, ω₁ i = ω₂ i) → X k ω₁ = X k ω₂)
    (N : ℕ) {ω₁ ω₂ : ChainΩ d n} (heq : ∀ i < N, ω₁ i = ω₂ i) :
    partialSups (fun k ↦ X k ω₁) N = partialSups (fun k ↦ X k ω₂) N := by
  induction N with
  | zero =>
    simp only [partialSups_zero]
    exact hX 0 ω₁ ω₂ (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))
  | succ N ih =>
    rw [show N + 1 = Order.succ N from rfl, partialSups_succ, partialSups_succ]
    change max (partialSups (fun k ↦ X k ω₁) N) (X (N + 1) ω₁) =
      max (partialSups (fun k ↦ X k ω₂) N) (X (N + 1) ω₂)
    rw [ih (fun i hi ↦ heq i (Nat.lt_succ_of_lt hi)), hX (N + 1) ω₁ ω₂ heq]

private lemma exists_abs_partialSups_le {Ω : Type*} {X : ℕ → Ω → ℝ}
    (hX : ∀ k, ∃ B ≥ 0, ∀ ω, |X k ω| ≤ B) (N : ℕ) :
    ∃ B ≥ 0, ∀ ω, |partialSups (fun k ↦ X k ω) N| ≤ B := by
  induction N with
  | zero =>
    obtain ⟨B, hB, hbd⟩ := hX 0
    exact ⟨B, hB, fun ω ↦ by simpa using hbd ω⟩
  | succ N ih =>
    obtain ⟨B₁, hB₁, h1⟩ := ih
    obtain ⟨B₂, hB₂, h2⟩ := hX (N + 1)
    refine ⟨max B₁ B₂, le_trans hB₁ (le_max_left _ _), fun ω ↦ ?_⟩
    rw [show N + 1 = Order.succ N from rfl, partialSups_succ]
    change |max (partialSups (fun k ↦ X k ω) N) (X (N + 1) ω)| ≤ max B₁ B₂
    rcases le_total (partialSups (fun k ↦ X k ω) N) (X (N + 1) ω) with hle | hle
    · rw [max_eq_right hle]; exact (h2 ω).trans (le_max_right _ _)
    · rw [max_eq_left hle]; exact (h1 ω).trans (le_max_left _ _)

private lemma integral_partialSups_chainMart_sq_le {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g M_f : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x, |f x| ≤ M_f) (N : ℕ) :
    ∫ ω, (partialSups (fun k ↦ chainMart d n μ C_g h f k ω) N) ^ 2 ∂chainP d n ≤
      4 * ∑ j ∈ Finset.range N, ∫ ω, chainQVInc d n μ C_g h f j ω ∂chainP d n := by
  have hdoob : ∀ ω : ChainΩ d n,
      (partialSups (fun k ↦ chainMart d n μ C_g h f k ω) N) ^ 2 ≤
        4 * (chainMart d n μ C_g h f N ω) ^ 2 -
          4 * ∑ j ∈ Finset.range N,
            partialSups (fun k ↦ chainMart d n μ C_g h f k ω) j *
              chainMartInc d n μ C_g h f j ω := fun ω ↦ by
    have h1 := TauCeti.sq_partialSups_le_four_mul_sq_sub_sum
      (fun k ↦ chainMart d n μ C_g h f k ω) N
    refine h1.trans_eq ?_
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [chainMart_succ, add_sub_cancel_left]
  obtain ⟨BmN, _, hmN⟩ := exists_abs_chainMart_le (d := d) (n := n) μ hsum f N
  have hint_m2 : Integrable (fun ω ↦ 4 * (chainMart d n μ C_g h f N ω) ^ 2) (chainP d n) :=
    Integrable.of_bound
      (((measurable_chainMart d n μ C_g h f N).pow_const 2).const_mul 4).aestronglyMeasurable
      (4 * BmN ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hmN ω) 2)
          (by norm_num))
  have hint_cross : ∀ j ∈ Finset.range N,
      Integrable (fun ω ↦ partialSups (fun k ↦ chainMart d n μ C_g h f k ω) j *
        chainMartInc d n μ C_g h f j ω) (chainP d n) := fun j _ ↦ by
    obtain ⟨Bp, _, hbp⟩ := exists_abs_partialSups_le
      (fun k ↦ exists_abs_chainMart_le (d := d) (n := n) μ hsum f k) j
    obtain ⟨Bi, _, hbi⟩ := exists_abs_chainMartInc_le (d := d) (n := n) μ hsum f j
    exact Integrable.of_bound
      ((measurable_partialSups_real (fun k ↦ measurable_chainMart d n μ C_g h f k) j).mul
        (measurable_chainMartInc d n μ C_g h f j)).aestronglyMeasurable
      (Bp * Bi) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hbp ω) (hbi ω) (abs_nonneg _) (le_trans (abs_nonneg _) (hbp ω)))
  have hint_sum : Integrable (fun ω ↦ 4 * ∑ j ∈ Finset.range N,
      partialSups (fun k ↦ chainMart d n μ C_g h f k ω) j * chainMartInc d n μ C_g h f j ω)
      (chainP d n) :=
    (integrable_finsetSum (Finset.range N) hint_cross).const_mul 4
  have hmono := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hint_m2.sub hint_sum)
    (ae_of_all _ hdoob)
  refine hmono.trans ?_
  dsimp only [Pi.sub_apply]
  rw [integral_sub hint_m2 hint_sum, integral_const_mul, integral_const_mul,
    integral_finsetSum (Finset.range N) hint_cross]
  have hcross0 : ∑ j ∈ Finset.range N,
      ∫ ω, partialSups (fun k ↦ chainMart d n μ C_g h f k ω) j *
        chainMartInc d n μ C_g h f j ω ∂chainP d n = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      obtain ⟨Bp, _, hbp⟩ := exists_abs_partialSups_le
        (fun k ↦ exists_abs_chainMart_le (d := d) (n := n) μ hsum f k) j
      exact integral_past_mul_chainMartInc (n := n) μ hsum f j
        (fun ω ↦ partialSups (fun k ↦ chainMart d n μ C_g h f k ω) j)
        (measurable_partialSups_real (fun k ↦ measurable_chainMart d n μ C_g h f k) j)
        ⟨Bp, hbp⟩ (fun ω₁ ω₂ heq ↦ partialSups_depends_on_past
          (fun k _ _ heq' ↦ chainMart_depends_on_past d n μ C_g h f k heq') j heq)
  rw [hcross0, mul_zero, sub_zero]
  have hm2_eq : ∫ ω, (chainMart d n μ C_g h f N ω) ^ 2 ∂chainP d n =
      ∫ ω, chainQV d n μ C_g h f N ω ∂chainP d n := by
    have h0 := integral_past_mul_chainMart_sq_sub_chainQV (n := n) μ hsum htrunc hf (Nat.zero_le N)
      (fun _ : ChainΩ d n ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩ (fun _ _ _ ↦ rfl)
    simp only [one_mul, chainMart_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      chainQV_zero, sub_self, sub_zero] at h0
    have hint_sq : Integrable (fun ω ↦ (chainMart d n μ C_g h f N ω) ^ 2) (chainP d n) :=
      Integrable.of_bound
        ((measurable_chainMart d n μ C_g h f N).pow_const 2).aestronglyMeasurable
        (BmN ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hmN ω) 2)
    obtain ⟨BqN, _, hqN⟩ := exists_abs_chainQV_le (d := d) (n := n) μ hsum htrunc hf N
    have hint_qv : Integrable (chainQV d n μ C_g h f N) (chainP d n) :=
      Integrable.of_bound (measurable_chainQV d n μ C_g h f N).aestronglyMeasurable BqN
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hqN ω)
    rw [integral_sub hint_sq hint_qv] at h0
    linarith
  rw [hm2_eq]
  have hqv_int : ∀ j ∈ Finset.range N, Integrable (chainQVInc d n μ C_g h f j) (chainP d n) :=
    fun j _ ↦ by
      obtain ⟨Bqj, _, hqj⟩ := exists_abs_chainQVInc_le (d := d) (n := n) μ hsum htrunc hf j
      exact Integrable.of_bound (measurable_chainQVInc d n μ C_g h f j).aestronglyMeasurable Bqj
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hqj ω)
  have hqv_sum : ∫ ω, chainQV d n μ C_g h f N ω ∂chainP d n =
      ∑ j ∈ Finset.range N, ∫ ω, chainQVInc d n μ C_g h f j ω ∂chainP d n :=
    integral_finsetSum (Finset.range N) hqv_int
  rw [hqv_sum]

/-- Discrete uniform-in-`n` compact containment bound: for every horizon `T` and `ε > 0`, there is
`R₀` such that for all `R ≥ R₀` and all `n`, the expected running maximum of `chainPair` against
`testFnEval (.cutoff R)` over all steps up to `(T + 1) * stepCount d n C_g + 1` is at most `ε`. -/
theorem discrete_uniform_compact_containment {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ n : ℕ,
      let N := (T + 1) * stepCount d n C_g + 1
      ∫ ω, partialSups (fun k ↦ chainPair d n μ C_g h (testFnEval (.cutoff R)) k ω) N
        ∂chainP d n ≤ ε := by
  have hCg : 0 ≤ C_g := by simpa using hsum 0 0
  obtain ⟨C_rad, hCrad, hrad_rw⟩ := rwOp_radialCutoff_sub_le d
  set M₀ : ℝ := (μ Set.univ).toReal
  have hM₀ : 0 ≤ M₀ := ENNReal.toReal_nonneg
  set B₄ : ℝ := massMomentBound μ C_g T
  have hB₄ : 0 < B₄ := massMomentBound_pos μ C_g T
  set c : ℝ := ε / 4
  have hc : 0 < c := by positivity
  obtain ⟨A_nat, hAnat⟩ := exists_nat_gt (1 + 4 * ((T : ℝ) + 2) * C_g * B₄ / (c * ε))
  let A : ℝ := max (A_nat : ℝ) 1
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hA_sq : ((T : ℝ) + 2) * C_g * B₄ / (A ^ 2 * c) ≤ ε / 4 := by
    have hA_ge : 4 * ((T : ℝ) + 2) * C_g * B₄ / (c * ε) ≤ A := by
      have h1 : (A_nat : ℝ) ≤ A := le_max_left _ _
      linarith
    have hA_ge1 : 1 ≤ A := le_max_right _ _
    have hA_le_sq : A ≤ A ^ 2 := by nlinarith
    have hmul : 4 * ((T : ℝ) + 2) * C_g * B₄ ≤ c * ε * A := by
      rw [div_le_iff₀ (by positivity)] at hA_ge; linarith
    have hmul2 : 4 * ((T : ℝ) + 2) * C_g * B₄ ≤ c * ε * A ^ 2 :=
      hmul.trans (mul_le_mul_of_nonneg_left hA_le_sq (by positivity))
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  let L : ℝ := 1 + ((T : ℝ) + 2) * (1 + C_g + C_g * A) / c
  have hL_pos : 0 < L := by positivity
  let η : ℝ := ε / (4 * L)
  have hη : 0 < η := by positivity
  obtain ⟨R₁, _, hinit_dec⟩ := initWeights_radialCutoff_uniform_decay μ (η / 2) (by positivity)
  obtain ⟨R₂, hR₂⟩ := exists_nat_gt (R₁ + 2 * C_rad * ((T : ℝ) + 2) * M₀ / η + 1)
  refine ⟨R₂, fun R hR n ↦ ?_⟩
  set N := (T + 1) * stepCount d n C_g + 1
  set δ := timeStep d n C_g
  set Rf : ℝ := (R : ℝ) + 1
  set ψ : EuclideanSpace ℝ (Fin d) → ℝ := testFnEval (.cutoff R)
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hRf_pos : 0 < Rf := by positivity
  have hRf_ge1 : 1 ≤ Rf := by dsimp only [Rf]; linarith
  have hRf_ge_R₁ : R₁ ≤ Rf := by
    have hR2R : (R₂ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hnn : 0 ≤ 2 * C_rad * ((T : ℝ) + 2) * M₀ / η := by positivity
    dsimp only [Rf]; linarith
  have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun x ↦ covRadialCutoff_nonneg Rf x
  have hψ_le1 : ∀ x, ψ x ≤ 1 := fun x ↦ covRadialCutoff_le_one Rf x
  have hψ_abs : ∀ x, |ψ x| ≤ 1 := fun x ↦ by rw [abs_of_nonneg (hψ_nonneg x)]; exact hψ_le1 x
  have hNδ : (N : ℝ) * δ ≤ (T : ℝ) + 2 := by
    have hsc := stepCount_mul_timeStep d n C_g
    dsimp only [N]
    push_cast
    have h1 : (((T : ℝ) + 1) * (stepCount d n C_g : ℝ) + 1) * δ = (T : ℝ) + 1 + δ := by
      calc (((T : ℝ) + 1) * (stepCount d n C_g : ℝ) + 1) * δ
          = ((T : ℝ) + 1) * ((stepCount d n C_g : ℝ) * δ) + δ := by ring
        _ = (T : ℝ) + 1 + δ := by rw [hsc, mul_one]
    rw [h1]; linarith [timeStep_le_one d n C_g]
  have hinit_le : ∑ z : Lat d n, initWeights d n μ z * ψ (gridPt d n z) ≤ η / 2 :=
    hinit_dec Rf hRf_ge_R₁ n
  have hdrift_tot : (C_rad / Rf ^ 2) * ((T : ℝ) + 2) * M₀ ≤ η / 2 := by
    have hRf_ge : 2 * C_rad * ((T : ℝ) + 2) * M₀ / η ≤ Rf := by
      have hR2R : (R₂ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      dsimp only [Rf]; linarith
    have hRf_sq : Rf ≤ Rf ^ 2 := by nlinarith
    have hmul : 2 * C_rad * ((T : ℝ) + 2) * M₀ ≤ η * Rf := by
      rw [div_le_iff₀ hη] at hRf_ge; linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hRf_pos) two_pos]
    nlinarith [mul_le_mul_of_nonneg_left hRf_sq hη.le]
  have hdrift_inc_le : ∀ (j : ℕ) (ω : ChainΩ d n),
      chainDriftInc d n μ C_g h ψ j ω ≤ (C_rad / Rf ^ 2) * δ * chainMass d n μ C_g h j ω := by
    intro j ω
    rw [chainDriftInc_def]
    calc ∑ z : Lat d n, chainState d n μ C_g h j ω z * (rwOp d n C_g ψ z - ψ (gridPt d n z))
        ≤ ∑ z : Lat d n, chainState d n μ C_g h j ω z * (δ * (C_rad / Rf ^ 2)) :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
            (hrad_rw n C_g hRf_pos z) (chainState_nonneg hsum j ω z)
      _ = (C_rad / Rf ^ 2) * δ * chainMass d n μ C_g h j ω := by
          rw [← Finset.sum_mul]
          change chainMass d n μ C_g h j ω * (δ * (C_rad / Rf ^ 2)) = _
          ring
  have hint_mass_j : ∀ j : ℕ, Integrable (fun ω ↦ chainMass d n μ C_g h j ω) (chainP d n) :=
    fun j ↦ by
      obtain ⟨Bj, _, hbj⟩ := exists_sum_chainState_le (d := d) (n := n) μ hsum j
      exact Integrable.of_bound (measurable_chainMass d n μ C_g h j).aestronglyMeasurable Bj
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (chainMass_nonneg hsum j ω)]; exact hbj ω)
  -- Step 1: Uniform bound `E[Z_j] ≤ η` for all `j < N`.
  let Z : ℕ → ChainΩ d n → ℝ := fun j ω ↦
    ∑ z : Lat d n, chainState d n μ C_g h j ω z * rwOp d n C_g ψ z
  have hZ_nonneg : ∀ j ω, 0 ≤ Z j ω := fun j ω ↦
    Finset.sum_nonneg fun z _ ↦ mul_nonneg (chainState_nonneg hsum j ω z) (rwOp_nonneg hψ_nonneg z)
  have hZ_le_M : ∀ j ω, Z j ω ≤ chainMass d n μ C_g h j ω := fun j ω ↦
    Finset.sum_le_sum fun z _ ↦
      (mul_le_mul_of_nonneg_left (rwOp_le_one hψ_le1 z) (chainState_nonneg hsum j ω z)).trans_eq
        (mul_one _)
  have hEZ : ∀ j < N, ∫ ω, Z j ω ∂chainP d n ≤ η := by
    intro j hj
    have hint_m : Integrable (chainMart d n μ C_g h ψ j) (chainP d n) := by
      obtain ⟨Bm, _, hm⟩ := exists_abs_chainMart_le (d := d) (n := n) μ hsum ψ j
      exact Integrable.of_bound (measurable_chainMart d n μ C_g h ψ j).aestronglyMeasurable Bm
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hm ω)
    have hint_d : Integrable (fun ω ↦
        ∑ i ∈ Finset.range (j + 1), (C_rad / Rf ^ 2) * δ * chainMass d n μ C_g h i ω)
        (chainP d n) :=
      integrable_finsetSum (Finset.range (j + 1)) fun i _ ↦ (hint_mass_j i).const_mul _
    have hint_cd : Integrable (fun ω ↦
        (∑ z : Lat d n, initWeights d n μ z * ψ (gridPt d n z)) +
        (∑ i ∈ Finset.range (j + 1), (C_rad / Rf ^ 2) * δ * chainMass d n μ C_g h i ω))
        (chainP d n) := (integrable_const _).add hint_d
    have hint_rhs : Integrable (fun ω ↦
        (∑ z : Lat d n, initWeights d n μ z * ψ (gridPt d n z)) +
        (∑ i ∈ Finset.range (j + 1), (C_rad / Rf ^ 2) * δ * chainMass d n μ C_g h i ω) +
        chainMart d n μ C_g h ψ j ω) (chainP d n) :=
      hint_cd.add hint_m
    have hpt_Z : ∀ ω : ChainΩ d n,
        Z j ω ≤ (∑ z : Lat d n, initWeights d n μ z * ψ (gridPt d n z)) +
          (∑ i ∈ Finset.range (j + 1), (C_rad / Rf ^ 2) * δ * chainMass d n μ C_g h i ω) +
          chainMart d n μ C_g h ψ j ω := fun ω ↦ by
      have hzd : Z j ω = chainPair d n μ C_g h ψ j ω + chainDriftInc d n μ C_g h ψ j ω :=
        chainPair_add_drift_eq d n μ C_g h ψ j ω
      have hsub := chainPair_sub_init_eq d n μ C_g h ψ j ω
      rw [chainPair_zero] at hsub
      have hsum_le : (∑ i ∈ Finset.range j, chainDriftInc d n μ C_g h ψ i ω) +
          chainDriftInc d n μ C_g h ψ j ω ≤
          ∑ i ∈ Finset.range (j + 1), (C_rad / Rf ^ 2) * δ * chainMass d n μ C_g h i ω := by
        rw [Finset.sum_range_succ]
        exact add_le_add (Finset.sum_le_sum fun i _ ↦ hdrift_inc_le i ω) (hdrift_inc_le j ω)
      linarith
    have hmono := integral_mono_of_nonneg (ae_of_all _ (hZ_nonneg j)) hint_rhs (ae_of_all _ hpt_Z)
    refine hmono.trans ?_
    have hm0 : ∫ ω, chainMart d n μ C_g h ψ j ω ∂chainP d n = 0 := by
      have h := integral_past_mul_chainMart_sub (n := n) μ hsum ψ (Nat.zero_le j)
        (fun _ : ChainΩ d n ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩ (fun _ _ _ ↦ rfl)
      simpa only [one_mul, chainMart_zero, sub_zero] using h
    rw [integral_add hint_cd hint_m, integral_add (integrable_const _) hint_d, hm0, add_zero,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_finsetSum (Finset.range (j + 1)) fun i _ ↦ (hint_mass_j i).const_mul _]
    have hterms : ∀ i ∈ Finset.range (j + 1),
        ∫ ω, (C_rad / Rf ^ 2) * δ * chainMass d n μ C_g h i ω ∂chainP d n =
          (C_rad / Rf ^ 2) * δ * M₀ := fun i _ ↦ by
      rw [integral_const_mul, integral_chainMass μ hsum i]
    rw [Finset.sum_congr rfl hterms, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hj1 : ((j + 1 : ℕ) : ℝ) * δ ≤ (T : ℝ) + 2 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hj) hδ.le) hNδ
    have hdrift_j : ((j + 1 : ℕ) : ℝ) * ((C_rad / Rf ^ 2) * δ * M₀) ≤ η / 2 := by
      have hrew : ((j + 1 : ℕ) : ℝ) * ((C_rad / Rf ^ 2) * δ * M₀) =
          (C_rad / Rf ^ 2) * (((j + 1 : ℕ) : ℝ) * δ) * M₀ := by ring
      rw [hrew]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hj1 (by positivity)) hM₀).trans hdrift_tot
    linarith
  -- Step 2: Uniform bound on `E[chainQVInc ψ j]` for `j < N` via `M * Z ≤ A * Z + M^4 / A^2`.
  have hEQV : ∀ j < N, ∫ ω, chainQVInc d n μ C_g h ψ j ω ∂chainP d n ≤
      δ * (1 + C_g + C_g * A) * η + δ * (C_g / A ^ 2) * B₄ := by
    intro j hj
    have hjT : (j : ℝ) * δ ≤ (T : ℝ) + 2 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hδ.le) hNδ
    have hpt_qv : ∀ ω : ChainΩ d n,
        chainQVInc d n μ C_g h ψ j ω ≤
          δ * (1 + C_g + C_g * A) * Z j ω +
            δ * (C_g / A ^ 2) * (1 + (chainMass d n μ C_g h j ω) ^ 4) := fun ω ↦ by
      have hbase := chainQVInc_le_of_nonneg_le_one (μ := μ) hsum htrunc hψ_nonneg hψ_le1 j ω
      set M := chainMass d n μ C_g h j ω
      change chainQVInc d n μ C_g h ψ j ω ≤
        δ * (1 + C_g) * Z j ω + δ * C_g * M * Z j ω at hbase
      have hM : 0 ≤ M := chainMass_nonneg hsum j ω
      have hMZ : M * Z j ω ≤ A * Z j ω + M ^ 4 / A ^ 2 := by
        by_cases hMA : M ≤ A
        · have h1 := mul_le_mul_of_nonneg_right hMA (hZ_nonneg j ω)
          have h2 : 0 ≤ M ^ 4 / A ^ 2 := by positivity
          linarith
        · push Not at hMA
          have hA2M2 : A ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hA_pos.le hMA.le 2
          have hMZ_le : M * Z j ω ≤ M ^ 4 / A ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hA_pos)]
            have h1 : M * Z j ω * A ^ 2 ≤ M * M * A ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hZ_le_M j ω) hM) (sq_nonneg A)
            have h2 : M * M * A ^ 2 ≤ M * M * M ^ 2 :=
              mul_le_mul_of_nonneg_left hA2M2 (mul_nonneg hM hM)
            nlinarith
          have hnn : 0 ≤ A * Z j ω := mul_nonneg hA_pos.le (hZ_nonneg j ω)
          linarith
      have hM4 : M ^ 4 / A ^ 2 ≤ (1 + M ^ 4) / A ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg A)
      have h1 : δ * C_g * M * Z j ω ≤ δ * C_g * (A * Z j ω + (1 + M ^ 4) / A ^ 2) := by
        rw [mul_assoc (δ * C_g)]
        exact mul_le_mul_of_nonneg_left (hMZ.trans (add_le_add le_rfl hM4)) (by positivity)
      have h2 : δ * (1 + C_g) * Z j ω + δ * C_g * (A * Z j ω + (1 + M ^ 4) / A ^ 2) =
          δ * (1 + C_g + C_g * A) * Z j ω + δ * (C_g / A ^ 2) * (1 + M ^ 4) := by ring
      linarith
    obtain ⟨Bj, _, hbj⟩ := exists_sum_chainState_le (d := d) (n := n) μ hsum j
    have hZ_meas : Measurable (Z j) := Finset.measurable_sum Finset.univ fun z _ ↦
      ((measurable_pi_apply z).comp (measurable_chainState d n μ C_g h j)).mul_const _
    have hint_Z : Integrable (fun ω ↦ δ * (1 + C_g + C_g * A) * Z j ω) (chainP d n) :=
      Integrable.of_bound (hZ_meas.const_mul _).aestronglyMeasurable
        (δ * (1 + C_g + C_g * A) * Bj) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hZ_nonneg j ω))]
          exact mul_le_mul_of_nonneg_left ((hZ_le_M j ω).trans (hbj ω)) (by positivity))
    have hint_M4 : Integrable (fun ω ↦
        δ * (C_g / A ^ 2) * (1 + (chainMass d n μ C_g h j ω) ^ 4)) (chainP d n) :=
      Integrable.of_bound
        ((measurable_const.add ((measurable_chainMass d n μ C_g h j).pow_const 4)).const_mul
          _).aestronglyMeasurable
        (δ * (C_g / A ^ 2) * (1 + Bj ^ 4)) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (pow_le_pow_left₀ (chainMass_nonneg hsum j ω) (hbj ω) 4))
            (by positivity))
    have hmono := integral_mono_of_nonneg (ae_of_all _ (chainQVInc_nonneg hsum ψ j))
      (hint_Z.add hint_M4) (ae_of_all _ hpt_qv)
    refine hmono.trans ?_
    dsimp only [Pi.add_apply]
    rw [integral_add hint_Z hint_M4, integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hEZ j hj) (by positivity))
      (mul_le_mul_of_nonneg_left
        (integral_one_add_chainMass_pow_four_le_bound μ hsum htrunc hjT) (by positivity))
  -- Step 3: `L²` maximal inequality for `U ω := partialSups (chainMart ψ · ω) N`.
  let U : ChainΩ d n → ℝ := fun ω ↦ partialSups (fun k ↦ chainMart d n μ C_g h ψ k ω) N
  have hU_nonneg : ∀ ω, 0 ≤ U ω := fun ω ↦ by
    have h0 := le_partialSups_of_le (fun k ↦ chainMart d n μ C_g h ψ k ω) (Nat.zero_le N)
    simpa only [chainMart_zero] using h0
  have hU_meas : Measurable U :=
    measurable_partialSups_real (fun k ↦ measurable_chainMart d n μ C_g h ψ k) N
  obtain ⟨BU, hBU, hU_bdd⟩ := exists_abs_partialSups_le
    (fun k ↦ exists_abs_chainMart_le (d := d) (n := n) μ hsum ψ k) N
  have hEU2 : ∫ ω, (U ω) ^ 2 ∂chainP d n ≤
      4 * ((T : ℝ) + 2) * (1 + C_g + C_g * A) * η + 4 * ((T : ℝ) + 2) * (C_g / A ^ 2) * B₄ := by
    have hdoob := integral_partialSups_chainMart_sq_le (n := n) μ hsum htrunc hψ_abs N
    have hsum_le : ∑ j ∈ Finset.range N, ∫ ω, chainQVInc d n μ C_g h ψ j ω ∂chainP d n ≤
        (N : ℝ) * (δ * (1 + C_g + C_g * A) * η + δ * (C_g / A ^ 2) * B₄) := by
      calc ∑ j ∈ Finset.range N, ∫ ω, chainQVInc d n μ C_g h ψ j ω ∂chainP d n
          ≤ ∑ _j ∈ Finset.range N, (δ * (1 + C_g + C_g * A) * η + δ * (C_g / A ^ 2) * B₄) :=
            Finset.sum_le_sum fun j hj ↦ hEQV j (Finset.mem_range.mp hj)
        _ = (N : ℝ) * (δ * (1 + C_g + C_g * A) * η + δ * (C_g / A ^ 2) * B₄) := by
            simp [Finset.sum_const]; ring
    refine hdoob.trans ?_
    calc 4 * ∑ j ∈ Finset.range N, ∫ ω, chainQVInc d n μ C_g h ψ j ω ∂chainP d n
        ≤ 4 * ((N : ℝ) * (δ * (1 + C_g + C_g * A) * η + δ * (C_g / A ^ 2) * B₄)) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ = 4 * ((N : ℝ) * δ) * ((1 + C_g + C_g * A) * η + (C_g / A ^ 2) * B₄) := by ring
      _ ≤ 4 * ((T : ℝ) + 2) * ((1 + C_g + C_g * A) * η + (C_g / A ^ 2) * B₄) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNδ (by norm_num)) (by positivity)
      _ = _ := by ring
  -- Step 4: Combine initial tail, drift tail, and `U ≤ c + U^2 / (4 * c)`.
  have hpt_sup : ∀ ω : ChainΩ d n,
      partialSups (fun k ↦ chainPair d n μ C_g h ψ k ω) N ≤
        (∑ z : Lat d n, initWeights d n μ z * ψ (gridPt d n z)) +
        (∑ j ∈ Finset.range N, (C_rad / Rf ^ 2) * δ * chainMass d n μ C_g h j ω) +
        (c + (U ω) ^ 2 / (4 * c)) := fun ω ↦ by
    refine partialSups_le (fun k ↦ chainPair d n μ C_g h ψ k ω) N _ fun k hk ↦ ?_
    have hsub := chainPair_sub_init_eq d n μ C_g h ψ k ω
    rw [chainPair_zero] at hsub
    have hsum_d : ∑ j ∈ Finset.range k, chainDriftInc d n μ C_g h ψ j ω ≤
        ∑ j ∈ Finset.range N, (C_rad / Rf ^ 2) * δ * chainMass d n μ C_g h j ω := by
      calc ∑ j ∈ Finset.range k, chainDriftInc d n μ C_g h ψ j ω
          ≤ ∑ j ∈ Finset.range k, (C_rad / Rf ^ 2) * δ * chainMass d n μ C_g h j ω :=
            Finset.sum_le_sum fun j _ ↦ hdrift_inc_le j ω
        _ ≤ ∑ j ∈ Finset.range N, (C_rad / Rf ^ 2) * δ * chainMass d n μ C_g h j ω :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
              fun j _ _ ↦ mul_nonneg (by positivity) (chainMass_nonneg hsum j ω)
    have hmk : chainMart d n μ C_g h ψ k ω ≤ U ω :=
      le_partialSups_of_le (fun j ↦ chainMart d n μ C_g h ψ j ω) hk
    have hUc : U ω ≤ c + (U ω) ^ 2 / (4 * c) := by
      have hsq : 0 ≤ (U ω - 2 * c) ^ 2 / (4 * c) := by positivity
      have hexp : (U ω - 2 * c) ^ 2 / (4 * c) = c + (U ω) ^ 2 / (4 * c) - U ω := by
        field_simp [hc.ne']; ring
      linarith
    linarith
  have hsup_nn : ∀ ω, 0 ≤ partialSups (fun k ↦ chainPair d n μ C_g h ψ k ω) N := fun ω ↦
    le_trans (chainPair_nonneg hsum hψ_nonneg 0 ω)
      (le_partialSups_of_le (fun k ↦ chainPair d n μ C_g h ψ k ω) (Nat.zero_le N))
  have hint_dN : Integrable (fun ω ↦
      ∑ j ∈ Finset.range N, (C_rad / Rf ^ 2) * δ * chainMass d n μ C_g h j ω) (chainP d n) :=
    integrable_finsetSum (Finset.range N) fun j _ ↦ (hint_mass_j j).const_mul _
  have hint_U2 : Integrable (fun ω ↦ (U ω) ^ 2 / (4 * c)) (chainP d n) :=
    (Integrable.of_bound (hU_meas.pow_const 2).aestronglyMeasurable (BU ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hU_bdd ω) 2)).div_const _
  have hint_cdN : Integrable (fun ω ↦
      (∑ z : Lat d n, initWeights d n μ z * ψ (gridPt d n z)) +
      (∑ j ∈ Finset.range N, (C_rad / Rf ^ 2) * δ * chainMass d n μ C_g h j ω)) (chainP d n) :=
    (integrable_const _).add hint_dN
  have hint_cU : Integrable (fun ω ↦ c + (U ω) ^ 2 / (4 * c)) (chainP d n) :=
    (integrable_const c).add hint_U2
  have hint_rhs : Integrable (fun ω ↦
      (∑ z : Lat d n, initWeights d n μ z * ψ (gridPt d n z)) +
      (∑ j ∈ Finset.range N, (C_rad / Rf ^ 2) * δ * chainMass d n μ C_g h j ω) +
      (c + (U ω) ^ 2 / (4 * c))) (chainP d n) :=
    hint_cdN.add hint_cU
  have hmono := integral_mono_of_nonneg (ae_of_all _ hsup_nn) hint_rhs (ae_of_all _ hpt_sup)
  refine hmono.trans ?_
  rw [integral_add hint_cdN hint_cU, integral_add (integrable_const _) hint_dN,
    integral_add (integrable_const c) hint_U2, integral_const, integral_const, probReal_univ,
    smul_eq_mul, smul_eq_mul, one_mul, one_mul, integral_div,
    integral_finsetSum (Finset.range N) fun j _ ↦ (hint_mass_j j).const_mul _]
  have hterms : ∀ j ∈ Finset.range N,
      ∫ ω, (C_rad / Rf ^ 2) * δ * chainMass d n μ C_g h j ω ∂chainP d n =
        (C_rad / Rf ^ 2) * δ * M₀ := fun j _ ↦ by
    rw [integral_const_mul, integral_chainMass μ hsum j]
  rw [Finset.sum_congr rfl hterms, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hdrift_N : (N : ℝ) * ((C_rad / Rf ^ 2) * δ * M₀) ≤ η / 2 := by
    have hrew : (N : ℝ) * ((C_rad / Rf ^ 2) * δ * M₀) =
        (C_rad / Rf ^ 2) * ((N : ℝ) * δ) * M₀ := by ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNδ (by positivity)) hM₀).trans hdrift_tot
  have hU2_div : (∫ ω, (U ω) ^ 2 ∂chainP d n) / (4 * c) ≤
      ((T : ℝ) + 2) * (1 + C_g + C_g * A) / c * η + ε / 4 := by
    have hdiv := div_le_div_of_nonneg_right hEU2 (by positivity : (0 : ℝ) ≤ 4 * c)
    refine hdiv.trans ?_
    have hrew : (4 * ((T : ℝ) + 2) * (1 + C_g + C_g * A) * η +
        4 * ((T : ℝ) + 2) * (C_g / A ^ 2) * B₄) / (4 * c) =
        ((T : ℝ) + 2) * (1 + C_g + C_g * A) / c * η +
          ((T : ℝ) + 2) * C_g * B₄ / (A ^ 2 * c) := by
      field_simp [hc.ne', hA_pos.ne']
    rw [hrew]
    exact add_le_add le_rfl hA_sq
  have hLη : L * η = ε / 4 := by
    dsimp only [η]
    field_simp [hL_pos.ne']
  have hcomb : η + ((T : ℝ) + 2) * (1 + C_g + C_g * A) / c * η = L * η := by
    dsimp only [L]; ring
  dsimp only [c]
  linarith

end CompactContainment

end ProbabilityTheory
