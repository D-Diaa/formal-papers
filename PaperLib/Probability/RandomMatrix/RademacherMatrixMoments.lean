module

public import PaperLib.Analysis.Matrix.HermitianTracePowers
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Rudelson's Rademacher Matrix Trace Moment Inequality

Proves Rudelson's Rademacher matrix trace recursion for sums of real symmetric matrices
`R(ε) = ∑ i, ε_i B_i`:
`(2⁻¹)^m ∑ ε Tr(R(ε)^{2s}) ≤ rank(∑ B_i²) · (2s - 1)!! · ‖∑ B_i²‖₂^s`,
together with Stirling's upper bound `(2s - 1)!! ≤ √2 · (2s / e)^s` for `s ≥ 1`.

## Main declarations

- `Matrix.rademacherSign`, `Matrix.rademacherSign_true`, `Matrix.rademacherSign_false`: Rademacher
  sign `±1` associated with a Boolean.
- `Matrix.rademacherSum`, `Matrix.rademacherSum_def`: matrix Rademacher series
  `∑ i, rademacherSign (ε i) • B i`.
- `Matrix.rademacher_trace_pow_two_mul_le`: Rudelson's Rademacher trace moment bound for `s ≥ 1`.
- `Matrix.doubleFactorial_odd_le_sqrt_two_mul_pow`: Stirling bound `(2s - 1)!! ≤ √2 · (2s / e)^s`.
- `Matrix.rademacherMatrixMoments_fin_one_witness`: explicit `Fin 1` witness.
-/

public section

open ComplexOrder

namespace Matrix

section RudelsonRademacher

/-- Rademacher sign `±1` associated with a Boolean `b`. -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

@[simp]
theorem rademacherSign_true : rademacherSign true = 1 := by simp [rademacherSign]

@[simp]
theorem rademacherSign_false : rademacherSign false = -1 := by simp [rademacherSign]

private lemma rademacherSign_sq (b : Bool) : rademacherSign b ^ 2 = 1 := by
  cases b <;> norm_num [rademacherSign]

/-- Rademacher matrix series `∑ i, rademacherSign (ε i) • B i`. -/
def rademacherSum {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ε : Fin m → Bool) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin m, rademacherSign (ε i) • B i

theorem rademacherSum_def {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℝ) (ε : Fin m → Bool) :
    rademacherSum B ε = ∑ i : Fin m, rademacherSign (ε i) • B i := by
  rfl

private lemma rademacherSum_isHermitian {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ i, (B i).IsHermitian) (ε : Fin m → Bool) :
    (rademacherSum B ε).IsHermitian := by
  classical
  dsimp [rademacherSum]
  refine Finset.induction_on Finset.univ ?_ ?_
  · simp
  · intro i s _ ih
    rw [Finset.sum_insert ‹i ∉ s›]
    exact ((hB i).smul (star_trivial (rademacherSign (ε i)))).add ih

/-- Single-coordinate Rademacher decomposition `R(ε) = C_i + ε_i B_i`. -/
private lemma rademacherSum_update_true_false {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ε : Fin m → Bool) (i : Fin m) :
    let C := ∑ j ∈ Finset.univ.erase i, rademacherSign (ε j) • B j
    rademacherSum B (Function.update ε i true) = C + B i ∧
    rademacherSum B (Function.update ε i false) = C - B i := by
  intro C
  have hdecomp : ∀ b : Bool, rademacherSum B (Function.update ε i b) =
      C + rademacherSign b • B i := fun b ↦ by
    dsimp [rademacherSum, C]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  exact ⟨by simpa using hdecomp true, by simpa [sub_eq_add_neg] using hdecomp false⟩

/-- Averaging over coordinate `i ∈ Fin m` doubles the sum over `Fin m → Bool`. -/
private lemma two_mul_sum_bool_eq_sum_update {m : ℕ} (f : (Fin m → Bool) → ℝ) (i : Fin m) :
    2 * ∑ ε : Fin m → Bool, f ε =
      ∑ ε : Fin m → Bool, (f (Function.update ε i true) + f (Function.update ε i false)) := by
  have hinv : ∑ ε : Fin m → Bool, f (Function.update ε i (!(ε i))) =
      ∑ ε : Fin m → Bool, f ε :=
    Fintype.sum_bijective (fun ε : Fin m → Bool ↦ Function.update ε i (!(ε i)))
      ⟨fun ε₁ ε₂ h ↦ by
        ext j
        by_cases hji : j = i
        · subst hji
          have := congr_fun h j
          simp only [Function.update_self] at this
          cases h1 : ε₁ j <;> cases h2 : ε₂ j <;> simp_all
        · have := congr_fun h j
          simpa [Function.update_of_ne hji] using this,
       fun ε ↦ ⟨Function.update ε i (!(ε i)), by
         ext j
         by_cases hji : j = i
         · subst hji; simp
         · simp [Function.update_of_ne hji]⟩⟩ _ _ fun _ ↦ rfl
  have hsum_pair : ∑ ε : Fin m → Bool, (f ε + f (Function.update ε i (!(ε i)))) =
      ∑ ε : Fin m → Bool, (f (Function.update ε i true) + f (Function.update ε i false)) := by
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    cases hε : ε i
    · have hu : Function.update ε i false = ε := Function.update_eq_self_iff.mpr hε.symm
      simp [hu, add_comm]
    · have hu : Function.update ε i true = ε := Function.update_eq_self_iff.mpr hε.symm
      simp [hu]
  rw [Finset.sum_add_distrib, hinv, ← two_mul] at hsum_pair
  exact hsum_pair

/-- One-step Rudelson Rademacher trace inequality for `2 ≤ s`:
`𝔼_ε Tr(R(ε)^{2s}) ≤ (2s - 1) ‖∑_i B_i^2‖₂ · 𝔼_ε Tr(R(ε)^{2s-2})`. -/
private lemma rademacher_trace_pow_two_mul_step {d m : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℝ} (hB : ∀ i, (B i).IsHermitian)
    {s : ℕ} (hs : 2 ≤ s) :
    (2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool, ((rademacherSum B ε ^ (2 * s)).trace) ≤
      ((2 * s - 1 : ℝ) * ‖(∑ i : Fin m, B i ^ 2).toEuclideanLin.toContinuousLinearMap‖) *
        ((2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool, ((rademacherSum B ε ^ (2 * (s - 1))).trace)) := by
  have hexpand : ∀ ε : Fin m → Bool,
      ((rademacherSum B ε ^ (2 * s)).trace) =
        ∑ i : Fin m, rademacherSign (ε i) * ((rademacherSum B ε ^ (2 * s - 1) * B i).trace) := by
    intro ε
    have hpow :
        rademacherSum B ε ^ (2 * s) = rademacherSum B ε ^ (2 * s - 1) * rademacherSum B ε := by
      conv_lhs => rw [show 2 * s = (2 * s - 1) + 1 by omega, pow_succ]
    rw [hpow]
    conv_lhs => arg 1; arg 2; rw [rademacherSum]
    rw [Finset.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
  have hcoord : ∀ i : Fin m,
      ∑ ε : Fin m → Bool, rademacherSign (ε i) * ((rademacherSum B ε ^ (2 * s - 1) * B i).trace) ≤
        (2 * s - 1 : ℝ) *
          ∑ ε : Fin m → Bool, ((rademacherSum B ε ^ (2 * (s - 1)) * B i ^ 2).trace) := by
    intro i
    let f_lhs : (Fin m → Bool) → ℝ := fun ε ↦
      rademacherSign (ε i) * ((rademacherSum B ε ^ (2 * s - 1) * B i).trace)
    let f_rhs : (Fin m → Bool) → ℝ := fun ε ↦
      ((rademacherSum B ε ^ (2 * (s - 1)) * B i ^ 2).trace)
    have havg_lhs := two_mul_sum_bool_eq_sum_update f_lhs i
    have havg_rhs := two_mul_sum_bool_eq_sum_update f_rhs i
    suffices hpt : ∀ ε : Fin m → Bool,
        f_lhs (Function.update ε i true) + f_lhs (Function.update ε i false) ≤
          (2 * s - 1 : ℝ) *
            (f_rhs (Function.update ε i true) + f_rhs (Function.update ε i false)) by
      have hsum : 2 * ∑ ε : Fin m → Bool,
          rademacherSign (ε i) * ((rademacherSum B ε ^ (2 * s - 1) * B i).trace) ≤
          (2 * s - 1 : ℝ) * (2 * ∑ ε : Fin m → Bool,
            ((rademacherSum B ε ^ (2 * (s - 1)) * B i ^ 2).trace)) := by
        rw [havg_lhs, havg_rhs, Finset.mul_sum]
        exact Finset.sum_le_sum fun ε (_ : ε ∈ Finset.univ) ↦ hpt ε
      linarith
    intro ε
    obtain ⟨hX_eq, hY_eq⟩ := rademacherSum_update_true_false B ε i
    set X : Matrix (Fin d) (Fin d) ℝ := rademacherSum B (Function.update ε i true)
    set Y : Matrix (Fin d) (Fin d) ℝ := rademacherSum B (Function.update ε i false)
    have hX : X.IsHermitian := rademacherSum_isHermitian hB _
    have hY : Y.IsHermitian := rademacherSum_isHermitian hB _
    have hXY : X - Y = (2 : ℝ) • B i := by
      rw [hX_eq, hY_eq, two_smul]
      abel
    have hpair_eq : f_lhs (Function.update ε i true) + f_lhs (Function.update ε i false) =
        2 * ∑ r ∈ Finset.range (2 * s - 1),
          (X ^ r * B i * Y ^ (2 * s - 2 - r) * B i).trace := by
      dsimp [f_lhs]
      simp only [Function.update_self, rademacherSign_true, rademacherSign_false, one_mul,
        neg_one_mul]
      rw [← sub_eq_add_neg, ← trace_sub, ← sub_mul, pow_sub_pow_eq_sum X Y (2 * s - 1), hXY,
        Finset.sum_mul, trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show 2 * s - 1 - 1 - r = 2 * s - 2 - r by omega, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, trace_smul, smul_eq_mul]
    rw [hpair_eq]
    have hterm_le : ∀ r ∈ Finset.range (2 * s - 1),
        (X ^ r * B i * Y ^ (2 * s - 2 - r) * B i).trace ≤
          ((r : ℝ) / ((2 * s - 2 : ℕ) : ℝ)) * f_rhs (Function.update ε i true) +
          (((2 * s - 2 - r : ℕ) : ℝ) / ((2 * s - 2 : ℕ) : ℝ)) *
            f_rhs (Function.update ε i false) := fun r hr ↦ by
      rw [Finset.mem_range] at hr
      have h := trace_pow_mul_pow_mul_le hX hY (hB i) hs (by omega : r ≤ 2 * s - 2)
      simpa [f_rhs, show 2 * (s - 1) = 2 * s - 2 by omega] using h
    have hsum_le := Finset.sum_le_sum hterm_le
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum_le
    have hsum_r : (∑ r ∈ Finset.range (2 * s - 1), (r : ℝ) / ((2 * s - 2 : ℕ) : ℝ)) =
        (2 * s - 1 : ℝ) / 2 := by
      rw [← Finset.sum_div, ← Nat.cast_sum]
      have htri : (∑ r ∈ Finset.range (2 * s - 1), r) * 2 = (2 * s - 1) * (2 * s - 2) := by
        simpa [show 2 * s - 1 - 1 = 2 * s - 2 by omega] using
          Finset.sum_range_id_mul_two (2 * s - 1)
      have hcast : ((∑ r ∈ Finset.range (2 * s - 1), r : ℕ) : ℝ) * 2 =
          ((2 * s - 1 : ℕ) : ℝ) * ((2 * s - 2 : ℕ) : ℝ) := by exact_mod_cast htri
      have hk_ne : ((2 * s - 2 : ℕ) : ℝ) ≠ 0 := by
        have : 0 < 2 * s - 2 := by omega
        positivity
      rw [div_eq_div_iff hk_ne two_ne_zero]
      have h2s1 : ((2 * s - 1 : ℕ) : ℝ) = (2 * s - 1 : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h2s1] at hcast
      linarith
    have hsum_kr : (∑ r ∈ Finset.range (2 * s - 1),
        ((2 * s - 2 - r : ℕ) : ℝ) / ((2 * s - 2 : ℕ) : ℝ)) = (2 * s - 1 : ℝ) / 2 := by
      have hrev : ∑ r ∈ Finset.range (2 * s - 1),
          ((2 * s - 2 - r : ℕ) : ℝ) / ((2 * s - 2 : ℕ) : ℝ) =
          ∑ r ∈ Finset.range (2 * s - 1), (r : ℝ) / ((2 * s - 2 : ℕ) : ℝ) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        congr 2
        omega
      rw [hrev, hsum_r]
    rw [hsum_r, hsum_kr] at hsum_le
    linarith
  have h2s1_nn : (0 : ℝ) ≤ 2 * (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  calc (2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool, ((rademacherSum B ε ^ (2 * s)).trace)
      = (2⁻¹ : ℝ) ^ m * ∑ i : Fin m, ∑ ε : Fin m → Bool,
          rademacherSign (ε i) * ((rademacherSum B ε ^ (2 * s - 1) * B i).trace) := by
          simp_rw [hexpand]
          rw [Finset.sum_comm]
    _ ≤ (2⁻¹ : ℝ) ^ m * ∑ i : Fin m,
          (2 * s - 1 : ℝ) *
            ∑ ε : Fin m → Bool, ((rademacherSum B ε ^ (2 * (s - 1)) * B i ^ 2).trace) := by
          gcongr with i _
          exact hcoord i
    _ = (2 * s - 1 : ℝ) * ((2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool,
          ((rademacherSum B ε ^ (2 * (s - 1)) * ∑ i : Fin m, B i ^ 2).trace)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.mul_sum, trace_sum]
          refine Finset.sum_congr rfl fun ε _ ↦ ?_
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ (2 * s - 1 : ℝ) * ((2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool,
          ‖(∑ i : Fin m, B i ^ 2).toEuclideanLin.toContinuousLinearMap‖ *
            ((rademacherSum B ε ^ (2 * (s - 1))).trace)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun ε _ ↦ ?_) (by positivity)) h2s1_nn
          have hP_psd : (rademacherSum B ε ^ (2 * (s - 1))).PosSemidef := by
            have hR := rademacherSum_isHermitian hB ε
            have hsq : rademacherSum B ε ^ (2 * (s - 1)) =
                (rademacherSum B ε ^ (s - 1))ᴴ * rademacherSum B ε ^ (s - 1) := by
              rw [conjTranspose_pow, hR.eq, ← pow_add, ← two_mul]
            rw [hsq]
            exact posSemidef_conjTranspose_mul_self _
          exact trace_mul_le_opNorm_mul_trace hP_psd _
    _ = ((2 * s - 1 : ℝ) * ‖(∑ i : Fin m, B i ^ 2).toEuclideanLin.toContinuousLinearMap‖) *
          ((2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool, ((rademacherSum B ε ^ (2 * (s - 1))).trace)) := by
          rw [← Finset.mul_sum]
          ring

/-- Base case `s = 1` of Rudelson's Rademacher trace bound. -/
private lemma rademacher_trace_sq_le {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ i, (B i).IsHermitian) {r : ℕ} (hr : (∑ i : Fin m, B i ^ 2).rank ≤ r) :
    (2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool, ((rademacherSum B ε ^ 2).trace) ≤
      (r : ℝ) * ‖(∑ i : Fin m, B i ^ 2).toEuclideanLin.toContinuousLinearMap‖ := by
  have hQ_psd : (∑ i : Fin m, B i ^ 2).PosSemidef := by
    refine posSemidef_sum Finset.univ fun i _ ↦ ?_
    have hsq : B i ^ 2 = (B i)ᴴ * B i := by rw [sq, (hB i).eq]
    rw [hsq]
    exact posSemidef_conjTranspose_mul_self (B i)
  have hsum_eq : (2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool, ((rademacherSum B ε ^ 2).trace) =
      (∑ i : Fin m, B i ^ 2).trace := by
    have hexp : ∀ ε : Fin m → Bool, ((rademacherSum B ε ^ 2).trace) =
        ∑ i : Fin m, ∑ j : Fin m,
          rademacherSign (ε i) * rademacherSign (ε j) * ((B i * B j).trace) := fun ε ↦ by
      simp only [rademacherSum, sq, Finset.sum_mul, Finset.mul_sum, trace_sum, smul_mul_assoc,
        mul_smul_comm, trace_smul, smul_eq_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.trace_mul_comm, mul_left_comm]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have houter : (∑ i : Fin m, ∑ j : Fin m, ∑ ε : Fin m → Bool,
        rademacherSign (ε i) * rademacherSign (ε j) * ((B i * B j).trace)) =
        (2 : ℝ) ^ m * ∑ i : Fin m, (B i ^ 2).trace := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hoff : ∑ j ∈ Finset.univ.erase i, ∑ ε : Fin m → Bool,
          rademacherSign (ε i) * rademacherSign (ε j) * ((B i * B j).trace) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have hinv : ∑ ε : Fin m → Bool,
            rademacherSign (Function.update ε i (!(ε i)) i) *
              rademacherSign (Function.update ε i (!(ε i)) j) * ((B i * B j).trace) =
            ∑ ε : Fin m → Bool,
              rademacherSign (ε i) * rademacherSign (ε j) * ((B i * B j).trace) :=
          Fintype.sum_bijective (fun ε : Fin m → Bool ↦ Function.update ε i (!(ε i)))
            ⟨fun ε₁ ε₂ h ↦ by
              ext k
              by_cases hki : k = i
              · subst hki; have := congr_fun h k; simp at this
                cases h1 : ε₁ k <;> cases h2 : ε₂ k <;> simp_all
              · have := congr_fun h k; simpa [Function.update_of_ne hki] using this,
             fun ε ↦ ⟨Function.update ε i (!(ε i)), by
               ext k
               by_cases hki : k = i
               · subst hki; simp
               · simp [Function.update_of_ne hki]⟩⟩ _ _ fun _ ↦ rfl
        have hneg : ∀ ε : Fin m → Bool,
            rademacherSign (Function.update ε i (!(ε i)) i) *
              rademacherSign (Function.update ε i (!(ε i)) j) * ((B i * B j).trace) =
            -(rademacherSign (ε i) * rademacherSign (ε j) * ((B i * B j).trace)) := fun ε ↦ by
          simp only [Function.update_self, Function.update_of_ne hji]
          cases hε : ε i <;> cases hεj : ε j <;> simp [rademacherSign]
        simp_rw [hneg, Finset.sum_neg_distrib] at hinv
        linarith
      rw [hoff, add_zero]
      have hsame : ∀ ε : Fin m → Bool,
          rademacherSign (ε i) * rademacherSign (ε i) * ((B i * B i).trace) =
            (B i ^ 2).trace := fun ε ↦ by
        rw [← sq, rademacherSign_sq, one_mul, sq]
      simp [hsame, nsmul_eq_mul]
    conv_lhs =>
      arg 2
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [houter, trace_sum, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
  rw [hsum_eq]
  exact trace_le_rank_mul_opNorm_of_posSemidef hQ_psd hr

/-- Full Rudelson Rademacher trace moment bound with exact `(2s - 1)!!` factor for all `s ≥ 1`. -/
theorem rademacher_trace_pow_two_mul_le {d m : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℝ} (hB : ∀ i, (B i).IsHermitian)
    {r : ℕ} (hr : (∑ i : Fin m, B i ^ 2).rank ≤ r) {s : ℕ} (hs : 1 ≤ s) :
    (2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool, ((rademacherSum B ε ^ (2 * s)).trace) ≤
      (r : ℝ) * ((Nat.doubleFactorial (2 * s - 1) : ℝ) *
        ‖(∑ i : Fin m, B i ^ 2).toEuclideanLin.toContinuousLinearMap‖ ^ s) := by
  induction s, hs using Nat.le_induction with
  | base =>
      have h := rademacher_trace_sq_le hB hr
      simpa using h
  | succ k hk ih =>
      have hstep := rademacher_trace_pow_two_mul_step hB (by omega : 2 ≤ k + 1)
      simp only [Nat.add_sub_cancel] at hstep
      set Qnorm : ℝ := ‖(∑ i : Fin m, B i ^ 2).toEuclideanLin.toContinuousLinearMap‖
      have hQ_nn : 0 ≤ Qnorm := norm_nonneg _
      have hk2_pos : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
      have hdf : Nat.doubleFactorial (2 * (k + 1) - 1) =
          (2 * (k + 1) - 1) * Nat.doubleFactorial (2 * k - 1) := by
        rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, Nat.doubleFactorial_add_two]
      have hdf_real : (Nat.doubleFactorial (2 * (k + 1) - 1) : ℝ) =
          (2 * ((k + 1 : ℕ) : ℝ) - 1) * (Nat.doubleFactorial (2 * k - 1) : ℝ) := by
        rw [hdf, Nat.cast_mul, Nat.cast_sub (by omega)]
        push_cast
        ring
      calc (2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool, ((rademacherSum B ε ^ (2 * (k + 1))).trace)
          ≤ ((2 * ((k + 1 : ℕ) : ℝ) - 1) * Qnorm) *
              ((2⁻¹ : ℝ) ^ m * ∑ ε : Fin m → Bool, ((rademacherSum B ε ^ (2 * k)).trace)) := hstep
        _ ≤ ((2 * ((k + 1 : ℕ) : ℝ) - 1) * Qnorm) *
              ((r : ℝ) * ((Nat.doubleFactorial (2 * k - 1) : ℝ) * Qnorm ^ k)) :=
            mul_le_mul_of_nonneg_left ih (mul_nonneg hk2_pos hQ_nn)
        _ = (r : ℝ) * ((Nat.doubleFactorial (2 * (k + 1) - 1) : ℝ) * Qnorm ^ (k + 1)) := by
            rw [hdf_real, pow_succ]
            ring

/-- Stirling upper bound on odd double factorials: `(2s - 1)!! ≤ √2 * (2s / e)^s` for `s ≥ 1`. -/
theorem doubleFactorial_odd_le_sqrt_two_mul_pow {s : ℕ} (hs : 1 ≤ s) :
    (Nat.doubleFactorial (2 * s - 1) : ℝ) ≤
      Real.sqrt 2 * (2 * (s : ℝ) / Real.exp 1) ^ s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have hfac : Nat.factorial (2 * (k + 1)) =
      Nat.doubleFactorial (2 * (k + 1)) * Nat.doubleFactorial (2 * (k + 1) - 1) := by
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * (k + 1) - 1)
    rwa [show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega] at h
  rw [Nat.doubleFactorial_two_mul] at hfac
  have hcast : ((Nat.factorial (2 * (k + 1)) : ℕ) : ℝ) =
      (2 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) *
        (Nat.doubleFactorial (2 * (k + 1) - 1) : ℝ) := by
    exact_mod_cast hfac
  have hanti : Stirling.stirlingSeq (2 * (k + 1)) ≤ Stirling.stirlingSeq (k + 1) :=
    Stirling.stirlingSeq'_antitone (by omega : k ≤ 2 * k + 1)
  have hden_pos : 0 < Stirling.stirlingSeq (k + 1) := Stirling.stirlingSeq'_pos k
  have hs2 : ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hst_2s : ((Nat.factorial (2 * (k + 1)) : ℕ) : ℝ) =
      Stirling.stirlingSeq (2 * (k + 1)) *
        (Real.sqrt (2 * ((2 * (k + 1) : ℕ) : ℝ)) *
          (((2 * (k + 1) : ℕ) : ℝ) / Real.exp 1) ^ (2 * (k + 1))) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀ _ (by positivity)]
  have hst_s : ((Nat.factorial (k + 1) : ℕ) : ℝ) =
      Stirling.stirlingSeq (k + 1) *
        (Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) *
          (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀ _ (by positivity)]
  have hpow_split : (2 * ((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (2 * (k + 1)) =
      (2 * ((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) *
        (2 * ((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
    rw [← pow_add, ← Nat.two_mul (k + 1)]
  have hpow_den : (2 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) =
      (2 * ((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
    rw [← mul_pow, mul_div_assoc']
  have hsqrt_ratio : Real.sqrt (2 * (2 * ((k + 1 : ℕ) : ℝ))) =
      Real.sqrt 2 * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) := by
    rw [← Real.sqrt_mul zero_le_two]
  have hden0 : (2 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) ≠ 0 := by positivity
  have hdiv : (Nat.doubleFactorial (2 * (k + 1) - 1) : ℝ) =
      ((Nat.factorial (2 * (k + 1)) : ℕ) : ℝ) /
        ((2 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ)) := by
    rw [hcast, mul_div_cancel_left₀ _ hden0]
  have heq : (Nat.doubleFactorial (2 * (k + 1) - 1) : ℝ) =
      (Stirling.stirlingSeq (2 * (k + 1)) / Stirling.stirlingSeq (k + 1)) *
        Real.sqrt 2 * (2 * ((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
    rw [hdiv, hst_2s, hst_s, hs2, hsqrt_ratio, hpow_split]
    have hst_ne : Stirling.stirlingSeq (k + 1) ≠ 0 := hden_pos.ne'
    have hsq_ne : Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hpow_ne : (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) ≠ 0 := by positivity
    rw [div_eq_iff (by positivity)]
    symm
    calc (Stirling.stirlingSeq (2 * (k + 1)) / Stirling.stirlingSeq (k + 1)) * Real.sqrt 2 *
          (2 * ((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) *
          ((2 : ℝ) ^ (k + 1) * (Stirling.stirlingSeq (k + 1) *
            (Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) *
              (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1))))
        = (Stirling.stirlingSeq (2 * (k + 1)) / Stirling.stirlingSeq (k + 1)) *
            Stirling.stirlingSeq (k + 1) *
            (Real.sqrt 2 * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ))) *
            ((2 * ((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) *
              ((2 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1))) := by ring
      _ = Stirling.stirlingSeq (2 * (k + 1)) *
            (Real.sqrt 2 * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) *
              ((2 * ((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) *
                (2 * ((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1))) := by
            rw [div_mul_cancel₀ _ hst_ne, hpow_den]; ring
  rw [heq]
  have hratio_le : Stirling.stirlingSeq (2 * (k + 1)) / Stirling.stirlingSeq (k + 1) ≤ 1 :=
    (div_le_one hden_pos).mpr hanti
  calc (Stirling.stirlingSeq (2 * (k + 1)) / Stirling.stirlingSeq (k + 1)) *
        Real.sqrt 2 * (2 * ((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)
      ≤ 1 * Real.sqrt 2 * (2 * ((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by gcongr
    _ = Real.sqrt 2 * (2 * ((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by rw [one_mul]

/-- Non-vacuity witness for `rademacher_trace_pow_two_mul_le` on `B = ![1] ∈ ℝ^{1 × 1}` with
`r = 1` and `s = 1`. -/
theorem rademacherMatrixMoments_fin_one_witness :
    (2⁻¹ : ℝ) ^ 1 * ∑ ε : Fin 1 → Bool,
        ((rademacherSum (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) ε ^ (2 * 1)).trace) ≤
      (1 : ℝ) * ((Nat.doubleFactorial (2 * 1 - 1) : ℝ) *
        ‖(∑ _ : Fin 1,
          (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2).toEuclideanLin.toContinuousLinearMap‖ ^ 1) := by
  have h := rademacher_trace_pow_two_mul_le (d := 1) (m := 1) (r := 1) (s := 1)
    (fun _ ↦ isHermitian_one)
    (le_of_le_of_eq (Matrix.rank_le_width _) (Fintype.card_fin 1)) le_rfl
  rwa [Nat.cast_one] at h

end RudelsonRademacher

end Matrix
