module

public import PaperLib.NumberTheory.ModularForms.RealAnalyticEisenstein.FunctionalEquation

/-!
# Non-Vacuity and Sharpness Witnesses for Real-Analytic Eisenstein Series

This module collects concrete non-vacuity and sharpness witnesses for the real-analytic
Eisenstein series $E^\sharp(q, s_1, s_2)(g)$ and its analytic continuation
$E^\sharp_{\mathrm{cont}}.f_q(g, s)$: non-vanishing at $(q, g, s) = (4, 1, 3)$ and at the
non-unimodular non-identity witness $(q, g, s) = (2, \mathrm{diag}(2, 1), 2)$ (together with its
non-trivial lattice matrix $u_z \ne I_2$ and $s = 1$ pole residue), boundary divergence at
$(q, g, s) = (0, 1, 1)$, odd-weight vanishing, and special/trivial zero values.

## Main declarations

- `ModularForm.re_sharpRealAnalyticEisensteinOne_four_one_three_ge`: quantitative lower bound
  $\frac{23}{8} \le \mathrm{Re}(E^\sharp.f_4(1, 3))$.
- `ModularForm.diagTwoOneGLPos`, `ModularForm.epsteinLatticeMatrix_diagTwoOneGLPos_ne_one`,
  `ModularForm.sharpRealAnalyticEisensteinCont_zero_diagTwoOneGLPos_residue`,
  `ModularForm.re_sharpRealAnalyticEisensteinOne_two_diagTwoOne_two_ge`: non-unimodular witness
  $\mathrm{diag}(2, 1) \in \mathrm{GL}_2^+(\mathbb{R})$ satisfying
  $3 \le \mathrm{Re}(E^\sharp.f_2(\mathrm{diag}(2, 1), 2))$.
- `ModularForm.not_summable_sharpRealAnalyticEisensteinOne_zero_one`: divergence at $(0, 1, 1)$.
- `ModularForm.sharpRealAnalyticEisensteinCont_one_eq_zero`,
  `ModularForm.sharpRealAnalyticEisensteinCont_zero_one_zero`,
  `ModularForm.sharpRealAnalyticEisensteinCont_two_one_neg_one`: odd-weight vanishing and special
  values of $E^\sharp_{\mathrm{cont}}$.
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix MeasureTheory Set Submodule UpperHalfPlane
open scoped MatrixGroups Real Topology UpperHalfPlane

namespace ModularForm

private lemma hasSum_one_div_add_one_sub_add_two :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) - (1 : ℝ) / ((k : ℝ) + 2)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k : ℝ) + 1) - (1 : ℝ) / ((k : ℝ) + 2)) =
          (1 : ℝ) - (1 : ℝ) / ((N : ℝ) + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    simp_rw [hpart]
    have ht : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub ht
  · intro k
    rw [sub_nonneg, one_div, one_div]
    exact inv_anti₀ (by positivity) (by linarith)

private lemma tsum_nat_add_one_sq_inv_le_two :
    ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have hsum : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have hp := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    rw [← summable_nat_add_iff 1] at hp
    refine hp.congr fun m ↦ ?_
    norm_cast
  have hsplit : ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
      1 + ∑' k : ℕ, (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
    rw [hsum.tsum_eq_zero_add]
    norm_num [Nat.add_assoc]
  have htail : Summable fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
    simpa [Nat.add_assoc] using (summable_nat_add_iff 1).mpr hsum
  have hle : ∑' k : ℕ, (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
      ∑' k : ℕ, ((1 : ℝ) / ((k : ℝ) + 1) - (1 : ℝ) / ((k : ℝ) + 2)) := by
    refine htail.tsum_le_tsum (fun k ↦ ?_) hasSum_one_div_add_one_sub_add_two.summable
    have heq : (1 : ℝ) / ((k : ℝ) + 1) - (1 : ℝ) / ((k : ℝ) + 2) =
        (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ := by
      field_simp
      ring
    rw [heq, inv_le_inv₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  rw [hasSum_one_div_add_one_sub_add_two.tsum_eq] at hle
  linarith

private lemma tsum_nat_add_one_cube_inv_le_three_halves :
    ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤ 3 / 2 := by
  have hsum : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
    have hp := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3)
    rw [← summable_nat_add_iff 1] at hp
    refine hp.congr fun m ↦ ?_
    norm_cast
  have hsplit : ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹ =
      1 + ∑' k : ℕ, (((k + 2 : ℕ) : ℝ) ^ 3)⁻¹ := by
    rw [hsum.tsum_eq_zero_add]
    norm_num [Nat.add_assoc]
  have htail : Summable fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) ^ 3)⁻¹ := by
    simpa [Nat.add_assoc] using (summable_nat_add_iff 1).mpr hsum
  have hle : ∑' k : ℕ, (((k + 2 : ℕ) : ℝ) ^ 3)⁻¹ ≤
      ∑' k : ℕ, (1 / 2 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1) - (1 : ℝ) / ((k : ℝ) + 2)) := by
    refine htail.tsum_le_tsum (fun k ↦ ?_)
      (hasSum_one_div_add_one_sub_add_two.summable.mul_left _)
    have heq : (1 / 2 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1) - (1 : ℝ) / ((k : ℝ) + 2)) =
        (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ := by
      field_simp
      ring
    rw [heq, inv_le_inv₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [sq_nonneg (k : ℝ)]
  rw [tsum_mul_left, hasSum_one_div_add_one_sub_add_two.tsum_eq] at hle
  linarith

private noncomputable def nzQuadrantEquiv :
    ((Bool × Bool) × ℕ × ℕ) ≃ {v : {v : Fin 2 → ℤ // v ≠ 0} // v.1 0 ≠ 0 ∧ v.1 1 ≠ 0} where
  toFun p :=
    ⟨⟨![(if p.1.1 then (1 : ℤ) else -1) * (p.2.1 + 1 : ℤ),
        (if p.1.2 then (1 : ℤ) else -1) * (p.2.2 + 1 : ℤ)], by
      intro h0
      have hz := congrFun h0 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply] at hz
      split_ifs at hz <;> omega⟩,
      by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        constructor <;> split_ifs <;> omega⟩
  invFun v :=
    ((decide (0 < v.1.1 0), decide (0 < v.1.1 1)),
      ((v.1.1 0).natAbs - 1, (v.1.1 1).natAbs - 1))
  left_inv p := by
    rcases p with ⟨⟨s₁, s₂⟩, m, n⟩
    cases s₁ <;> cases s₂ <;> simp <;> omega
  right_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    fin_cases i
    · have h0 := v.2.1
      by_cases hp : 0 < v.1.1 0 <;> simp [hp] <;> omega
    · have h1 := v.2.2
      by_cases hp : 0 < v.1.1 1 <;> simp [hp] <;> omega

private noncomputable def nzAxisZeroEquiv :
    (Bool × ℕ) ≃ {v : {v : Fin 2 → ℤ // v ≠ 0} // v.1 1 = 0} where
  toFun p :=
    ⟨⟨![(if p.1 then (1 : ℤ) else -1) * (p.2 + 1 : ℤ), 0], by
      intro h0
      have hz := congrFun h0 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply] at hz
      split_ifs at hz <;> omega⟩,
      by simp⟩
  invFun v := (decide (0 < v.1.1 0), (v.1.1 0).natAbs - 1)
  left_inv p := by
    rcases p with ⟨s, m⟩
    cases s <;> simp <;> omega
  right_inv v := by
    have h0 : v.1.1 0 ≠ 0 := by
      intro hz0
      apply v.1.2
      ext i
      fin_cases i
      · exact hz0
      · exact v.2
    apply Subtype.ext
    apply Subtype.ext
    ext i
    fin_cases i
    · by_cases hp : 0 < v.1.1 0 <;> simp [hp] <;> omega
    · simp [v.2]

private lemma nzQuadrantEquiv_coord_zero (p : (Bool × Bool) × ℕ × ℕ) :
    ((nzQuadrantEquiv p).1.1 0 : ℝ) ^ 2 = ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 := by
  simp only [nzQuadrantEquiv, Equiv.coe_fn_mk, Matrix.cons_val_zero]
  split_ifs <;> push_cast <;> ring

private lemma nzQuadrantEquiv_coord_one (p : (Bool × Bool) × ℕ × ℕ) :
    ((nzQuadrantEquiv p).1.1 1 : ℝ) ^ 2 = ((p.2.2 + 1 : ℕ) : ℝ) ^ 2 := by
  simp only [nzQuadrantEquiv, Equiv.coe_fn_mk, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  split_ifs <;> push_cast <;> ring

private lemma nzQuadrantEquiv_abs_zero (p : (Bool × Bool) × ℕ × ℕ) :
    |((nzQuadrantEquiv p).1.1 0 : ℝ)| = ((p.2.1 + 1 : ℕ) : ℝ) := by
  simp only [nzQuadrantEquiv, Equiv.coe_fn_mk, Matrix.cons_val_zero, Int.cast_mul, abs_mul]
  have hpos : (0 : ℝ) < (p.2.1 : ℝ) + 1 := by positivity
  split_ifs <;> simp [abs_of_pos hpos]

private lemma nzQuadrantEquiv_abs_one (p : (Bool × Bool) × ℕ × ℕ) :
    |((nzQuadrantEquiv p).1.1 1 : ℝ)| = ((p.2.2 + 1 : ℕ) : ℝ) := by
  simp only [nzQuadrantEquiv, Equiv.coe_fn_mk, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.cast_mul, abs_mul]
  have hpos : (0 : ℝ) < (p.2.2 : ℝ) + 1 := by positivity
  split_ifs <;> simp [abs_of_pos hpos]

private lemma nzAxisZeroEquiv_coord_zero (p : Bool × ℕ) :
    ((nzAxisZeroEquiv p).1.1 0 : ℝ) ^ 2 = ((p.2 + 1 : ℕ) : ℝ) ^ 2 := by
  simp only [nzAxisZeroEquiv, Equiv.coe_fn_mk, Matrix.cons_val_zero]
  split_ifs <;> push_cast <;> ring

private lemma ne_zero_or_ne_zero_of_ne_zero (v : {v : Fin 2 → ℤ // v ≠ 0}) :
    v.1 0 ≠ 0 ∨ v.1 1 ≠ 0 := by
  by_contra h
  simp only [not_or, not_not] at h
  apply v.2
  ext i
  fin_cases i <;> simp [h.1, h.2]

private lemma sq_add_sq_pos_of_ne_zero (v : {v : Fin 2 → ℤ // v ≠ 0}) :
    0 < (v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2 := by
  rcases ne_zero_or_ne_zero_of_ne_zero v with h0 | h1
  · have : 0 < (v.1 0 : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr h0)
    linarith [sq_nonneg (v.1 1 : ℝ)]
  · have : 0 < (v.1 1 : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr h1)
    linarith [sq_nonneg (v.1 0 : ℝ)]

private lemma summable_snd_of_finite {α β : Type*} [Finite α] {g : β → ℝ}
    (hg : Summable g) (hg_nn : ∀ b, 0 ≤ g b) :
    Summable fun p : α × β ↦ g p.2 := by
  cases nonempty_fintype α
  have h1 : Summable fun _ : α ↦ (1 : ℝ) :=
    summable_of_ne_finset_zero (s := Finset.univ) fun a ha ↦ (ha (Finset.mem_univ a)).elim
  exact (h1.mul_of_nonneg hg (fun _ ↦ zero_le_one) hg_nn).congr fun _ ↦ one_mul _

private lemma tsum_snd_of_fintype {α β : Type*} [Fintype α] {g : β → ℝ}
    (hg : Summable g) (hg_nn : ∀ b, 0 ≤ g b) :
    (∑' p : α × β, g p.2) = (Fintype.card α : ℝ) * ∑' b : β, g b := by
  have h1 : Summable fun _ : α ↦ (1 : ℝ) :=
    summable_of_ne_finset_zero (s := Finset.univ) fun a ha ↦ (ha (Finset.mem_univ a)).elim
  have h1_tsum : (∑' _ : α, (1 : ℝ)) = Fintype.card α := by simp [tsum_fintype]
  have hprod : Summable fun p : α × β ↦ (1 : ℝ) * g p.2 :=
    h1.mul_of_nonneg hg (fun _ ↦ zero_le_one) hg_nn
  calc (∑' p : α × β, g p.2)
      = ∑' p : α × β, (1 : ℝ) * g p.2 := tsum_congr fun _ ↦ (one_mul _).symm
    _ = (∑' _ : α, (1 : ℝ)) * ∑' b : β, g b := (h1.tsum_mul_tsum hg hprod).symm
    _ = (Fintype.card α : ℝ) * ∑' b : β, g b := by rw [h1_tsum]

/-- **Non-vacuity witness 1**: at `q = 4`, `s = 3`, `g = 1`,
`23 / 8 ≤ Re(E^♯.f_4(1, 3))` (hence `E^♯.f_4(1, 3) ≠ 0`). -/
theorem re_sharpRealAnalyticEisensteinOne_four_one_three_ge :
    (23 / 8 : ℝ) ≤ (sharpRealAnalyticEisensteinOne 4 1 3).re := by
  have hs : 1 < (((3 : ℂ) - 1 / 2 - (-(3 : ℂ) + 1 / 2) + 1) / 2).re := by norm_num
  rw [sharpRealAnalyticEisensteinOne_def, sharpRealAnalyticEisenstein_eq_tsum 4 hs 1]
  have h1_re : ((3 : ℂ) - 1 / 2 + (-(3 : ℂ) + 1 / 2)) / 2 = 0 := by ring
  have h2_re : -(((3 : ℂ) - 1 / 2) - (-(3 : ℂ) + 1 / 2) + 1) = -(6 : ℂ) := by ring
  have h3_re : ((3 : ℂ) - 1 / 2 - (-(3 : ℂ) + 1 / 2) + 1) / 2 = 3 := by ring
  simp only [OneMemClass.coe_one, map_one, Units.val_one, Complex.ofReal_one, Complex.one_cpow,
    iwasawaY_one, iwasawaRotFactor_one, _root_.one_zpow, mul_one, one_mul, one_smul,
    UpperHalfPlane.coe_I, h1_re, h2_re, h3_re, Complex.cpow_zero]
  let F : {v : Fin 2 → ℤ // v ≠ 0} → ℂ := fun v ↦
    ((-Complex.I * (v.1 0 : ℂ) + (v.1 1 : ℂ)) ^ 4) /
      (((v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2 : ℝ) : ℂ) ^ 5
  have hterm : ∀ v : {v : Fin 2 → ℤ // v ≠ 0},
      ((((v.1 0 : ℂ) * star Complex.I + (v.1 1 : ℂ)) /
          (‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ : ℂ)) ^ (4 : ℤ) *
        (‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ : ℂ) ^ (-(6 : ℂ))) = F v := by
    intro v
    have hv_real : (fun i : Fin 2 ↦ (v.1 i : ℝ)) ≠ 0 := by
      intro h0
      apply v.2
      ext i
      exact Int.cast_eq_zero.mp (congrFun h0 i)
    have hw_ne : (v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ) ≠ 0 := by
      simpa using UpperHalfPlane.linear_ne_zero UpperHalfPlane.I hv_real
    have hnorm_pos : 0 < ‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ := norm_pos_iff.mpr hw_ne
    have hnorm_sq : ‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ ^ 2 =
        (v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [pow_two]
      ring
    have hpow_neg : (‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ : ℂ) ^ (-(6 : ℂ)) =
        ((‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ : ℂ) ^ 6)⁻¹ := by
      rw [Complex.cpow_neg, show (6 : ℂ) = ((6 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, div_pow, hpow_neg]
    have h10 : (‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ : ℂ) ^ 4 *
        (‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ : ℂ) ^ 6 =
        (((v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2 : ℝ) : ℂ) ^ 5 := by
      rw [← pow_add, show (4 + 6 : ℕ) = 2 * 5 by norm_num, pow_mul, ← Complex.ofReal_pow,
        hnorm_sq]
    have hne_c : (‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    dsimp only [F]
    calc ((v.1 0 : ℂ) * star Complex.I + (v.1 1 : ℂ)) ^ 4 /
          (‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ : ℂ) ^ 4 *
          ((‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ : ℂ) ^ 6)⁻¹
        = (-Complex.I * (v.1 0 : ℂ) + (v.1 1 : ℂ)) ^ 4 /
          ((‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ : ℂ) ^ 4 *
            (‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ : ℂ) ^ 6) := by
          rw [Complex.star_def, Complex.conj_I, mul_comm (v.1 0 : ℂ) (-Complex.I)]
          field_simp [hne_c]
      _ = _ := by rw [h10]
  simp_rw [hterm]
  have hnorm_sum : Summable fun v : {v : Fin 2 → ℤ // v ≠ 0} ↦ ‖F v‖ := by
    have hep := (Matrix.summable_norm_epsteinZeta (Matrix.PosDef.one (n := Fin 2)) (s := 3)
      (by norm_num)).subtype (· ≠ 0)
    refine hep.congr fun v ↦ ?_
    have hpos : 0 < (v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2 := sq_add_sq_pos_of_ne_zero v
    have hdot : dotProduct (fun i ↦ (v.1 i : ℝ))
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ fun i ↦ (v.1 i : ℝ)) =
        (v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, pow_two]
    have hnorm_num : ‖(-Complex.I * (v.1 0 : ℂ) + (v.1 1 : ℂ)) ^ 4‖ =
        ((v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2) ^ 2 := by
      rw [norm_pow, Complex.norm_eq_sqrt_sq_add_sq]
      have hre_c : (-Complex.I * (v.1 0 : ℂ) + (v.1 1 : ℂ)).re = (v.1 1 : ℝ) := by simp
      have him_c : (-Complex.I * (v.1 0 : ℂ) + (v.1 1 : ℂ)).im = -(v.1 0 : ℝ) := by simp
      rw [hre_c, him_c, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
      ring
    dsimp only [Function.comp_apply, F]
    rw [ite_eq_right_iff.mpr (fun h ↦ (v.2 h).elim), hdot,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, neg_re,
      show (3 : ℂ).re = (3 : ℝ) by norm_num, norm_div, hnorm_num, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hpos.le,
      ← Real.rpow_natCast ((v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2) 2,
      ← Real.rpow_natCast ((v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2) 5,
      ← Real.rpow_sub hpos]
    norm_num
  have hF_sum : Summable F := hnorm_sum.of_norm
  rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hF_sum]
  let f : {v : Fin 2 → ℤ // v ≠ 0} → ℝ := fun v ↦
    ((v.1 0 : ℝ) ^ 4 - 6 * (v.1 0 : ℝ) ^ 2 * (v.1 1 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 4) /
      ((v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2) ^ 5
  have hre_eq : ∀ v : {v : Fin 2 → ℤ // v ≠ 0}, Complex.reCLM (F v) = f v := by
    intro v
    dsimp only [Complex.reCLM_apply, F, f]
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
    congr 1
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im]
    ring
  simp_rw [hre_eq]
  have hf_sum : Summable f :=
    (hF_sum.map Complex.reCLM Complex.reCLM.continuous).congr fun v ↦ hre_eq v
  let U₄ : Finset {v : Fin 2 → ℤ // v ≠ 0} :=
    {⟨![1, 0], by decide⟩, ⟨![-1, 0], by decide⟩, ⟨![0, 1], by decide⟩, ⟨![0, -1], by decide⟩}
  let g₁ : {v : Fin 2 → ℤ // v ≠ 0} → ℝ := (U₄ : Set _).indicator (fun _ ↦ (1 : ℝ))
  let g₂ : {v : Fin 2 → ℤ // v ≠ 0} → ℝ := fun v ↦
    if v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 then
      -((8 : ℝ) * |(v.1 0 : ℝ)| ^ 3 * |(v.1 1 : ℝ)| ^ 3)⁻¹
    else 0
  have hg₁_sum : Summable g₁ := summable_of_ne_finset_zero (s := U₄) fun v hv ↦ by
    simp [g₁, hv]
  have hg₁_tsum : ∑' v : {v : Fin 2 → ℤ // v ≠ 0}, g₁ v = 4 := by
    rw [tsum_eq_sum (s := U₄) fun v hv ↦ by simp [g₁, hv]]
    have hsum_card : ∑ v ∈ U₄, g₁ v = ∑ _v ∈ U₄, (1 : ℝ) :=
      Finset.sum_congr rfl fun v hv ↦ by simp [g₁, hv]
    rw [hsum_card, Finset.sum_const, show U₄.card = 4 by decide]
    norm_num
  have h3_sum : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
    have hp := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3)
    rw [← summable_nat_add_iff 1] at hp
    exact hp.congr fun m ↦ by norm_cast
  have hprod3 : Summable fun q : ℕ × ℕ ↦
      (((q.1 + 1 : ℕ) : ℝ) ^ 3)⁻¹ * (((q.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ :=
    h3_sum.mul_of_nonneg h3_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hq_sum : Summable fun p : (Bool × Bool) × ℕ × ℕ ↦
      -((8 : ℝ) * ((p.2.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ :=
    ((summable_snd_of_finite (α := Bool × Bool) hprod3
      (fun _ ↦ by positivity)).mul_left (-8⁻¹)).congr fun _ ↦ by ring
  have hg₂_sum : Summable g₂ := by
    have hsub : Summable (g₂ ∘ Subtype.val :
        {v : {v : Fin 2 → ℤ // v ≠ 0} // v.1 0 ≠ 0 ∧ v.1 1 ≠ 0} → ℝ) := by
      rw [← nzQuadrantEquiv.summable_iff]
      refine hq_sum.congr fun p ↦ ?_
      dsimp only [Function.comp_apply, g₂]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (nzQuadrantEquiv p).2).elim),
        nzQuadrantEquiv_abs_zero, nzQuadrantEquiv_abs_one]
    have hind := (summable_subtype_iff_indicator
      (s := {v : {v : Fin 2 → ℤ // v ≠ 0} | v.1 0 ≠ 0 ∧ v.1 1 ≠ 0})).mp hsub
    refine hind.congr fun v ↦ ?_
    by_cases hv : v.1 0 ≠ 0 ∧ v.1 1 ≠ 0
    · simp [g₂, hv]
    · simp [g₂, hv]
  have hg₂_tsum : ∑' v : {v : Fin 2 → ℤ // v ≠ 0}, g₂ v =
      -(1 / 2 : ℝ) * (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹) ^ 2 := by
    have hind : ∑' v : {v : {v : Fin 2 → ℤ // v ≠ 0} // v.1 0 ≠ 0 ∧ v.1 1 ≠ 0}, g₂ v.1 =
        ∑' v : {v : Fin 2 → ℤ // v ≠ 0}, g₂ v :=
      tsum_subtype_eq_of_support_subset (f := g₂)
        (s := {v : {v : Fin 2 → ℤ // v ≠ 0} | v.1 0 ≠ 0 ∧ v.1 1 ≠ 0}) fun v hv ↦ by
        by_contra hnot
        exact hv (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim)
    have hfun : (fun p : (Bool × Bool) × ℕ × ℕ ↦ g₂ (nzQuadrantEquiv p).1) =
        fun p : (Bool × Bool) × ℕ × ℕ ↦
          (-8⁻¹ : ℝ) * ((((p.2.1 + 1 : ℕ) : ℝ) ^ 3)⁻¹ * (((p.2.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by
      ext p
      dsimp only [g₂]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (nzQuadrantEquiv p).2).elim),
        nzQuadrantEquiv_abs_zero, nzQuadrantEquiv_abs_one]
      ring
    rw [← hind, ← nzQuadrantEquiv.tsum_eq, hfun, tsum_mul_left,
      tsum_snd_of_fintype hprod3 (fun _ ↦ by positivity), ← h3_sum.tsum_mul_tsum h3_sum hprod3,
      Fintype.card_prod, Fintype.card_bool]
    norm_num
    ring
  have hle : ∀ v : {v : Fin 2 → ℤ // v ≠ 0}, g₁ v + g₂ v ≤ f v := by
    intro v
    by_cases h0 : v.1 0 = 0
    · have h1 : v.1 1 ≠ 0 := by
        intro hz1
        apply v.2
        ext i
        fin_cases i <;> simp [h0, hz1]
      have hg₂0 : g₂ v = 0 := by simp [g₂, h0]
      have hf_eq : f v = ((v.1 1 : ℝ) ^ 6)⁻¹ := by
        have h1r : (v.1 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1
        dsimp only [f]
        rw [h0]
        field_simp [h1r]
        ring
      rw [hg₂0, add_zero, hf_eq]
      by_cases hvU : v ∈ U₄
      · have hv_one : v.1 1 = 1 ∨ v.1 1 = -1 := by
          simp only [U₄, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hvU
          rcases hvU with h | h | h | h
          · exact False.elim (h1 (congrFun h 1))
          · exact False.elim (h1 (congrFun h 1))
          · left; exact congrFun h 1
          · right; exact congrFun h 1
        have hg₁1 : g₁ v = 1 := by simp [g₁, hvU]
        rw [hg₁1]
        rcases hv_one with h | h <;> norm_num [h]
      · have hg₁0 : g₁ v = 0 := by simp [g₁, hvU]
        rw [hg₁0]
        positivity
    · by_cases h1 : v.1 1 = 0
      · have hg₂0 : g₂ v = 0 := by simp [g₂, h1]
        have hf_eq : f v = ((v.1 0 : ℝ) ^ 6)⁻¹ := by
          have h0r : (v.1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
          dsimp only [f]
          rw [h1]
          field_simp [h0r]
          ring
        rw [hg₂0, add_zero, hf_eq]
        by_cases hvU : v ∈ U₄
        · have hv_one : v.1 0 = 1 ∨ v.1 0 = -1 := by
            simp only [U₄, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hvU
            rcases hvU with h | h | h | h
            · left; exact congrFun h 0
            · right; exact congrFun h 0
            · exact False.elim (h0 (congrFun h 0))
            · exact False.elim (h0 (congrFun h 0))
          have hg₁1 : g₁ v = 1 := by simp [g₁, hvU]
          rw [hg₁1]
          rcases hv_one with h | h <;> norm_num [h]
        · have hg₁0 : g₁ v = 0 := by simp [g₁, hvU]
          rw [hg₁0]
          positivity
      · have hvU : v ∉ U₄ := by
          intro hmem
          simp only [U₄, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
          rcases hmem with h | h | h | h
          · exact h1 (congrFun h 1)
          · exact h1 (congrFun h 1)
          · exact h0 (congrFun h 0)
          · exact h0 (congrFun h 0)
        have hg₁0 : g₁ v = 0 := by simp [g₁, hvU]
        have hg₂_eq : g₂ v = -((8 : ℝ) * |(v.1 0 : ℝ)| ^ 3 * |(v.1 1 : ℝ)| ^ 3)⁻¹ := by
          simp [g₂, h0, h1]
        rw [hg₁0, zero_add, hg₂_eq]
        set a : ℝ := (v.1 0 : ℝ)
        set b : ℝ := (v.1 1 : ℝ)
        have ha_pos : 0 < |a| := abs_pos.mpr (Int.cast_ne_zero.mpr h0)
        have hb_pos : 0 < |b| := abs_pos.mpr (Int.cast_ne_zero.mpr h1)
        have hsum_pos : 0 < a ^ 2 + b ^ 2 := by positivity
        have hnum : -(a ^ 2 + b ^ 2) ^ 2 ≤ a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4 := by
          nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
        have hstep1 : -((a ^ 2 + b ^ 2) ^ 3)⁻¹ ≤ f v := by
          dsimp only [f]
          have heq : -((a ^ 2 + b ^ 2) ^ 3)⁻¹ = -(a ^ 2 + b ^ 2) ^ 2 / (a ^ 2 + b ^ 2) ^ 5 := by
            field_simp [hsum_pos.ne']
          rw [heq]
          exact div_le_div_of_nonneg_right hnum (pow_nonneg hsum_pos.le 5)
        have hgm : 2 * |a| * |b| ≤ a ^ 2 + b ^ 2 := by
          have : a ^ 2 + b ^ 2 = |a| ^ 2 + |b| ^ 2 := by simp [sq_abs]
          nlinarith [sq_nonneg (|a| - |b|)]
        have hcube : 8 * |a| ^ 3 * |b| ^ 3 ≤ (a ^ 2 + b ^ 2) ^ 3 := by
          have hpow := pow_le_pow_left₀ (by positivity) hgm 3
          linarith [show (2 * |a| * |b|) ^ 3 = 8 * |a| ^ 3 * |b| ^ 3 by ring]
        have hstep2 : -((8 : ℝ) * |a| ^ 3 * |b| ^ 3)⁻¹ ≤ -((a ^ 2 + b ^ 2) ^ 3)⁻¹ := by
          rw [neg_le_neg_iff, inv_le_inv₀ (by positivity) (by positivity)]
          exact hcube
        exact hstep2.trans hstep1
  have htsum_le := (hg₁_sum.add hg₂_sum).tsum_le_tsum hle hf_sum
  rw [hg₁_sum.tsum_add hg₂_sum, hg₁_tsum, hg₂_tsum] at htsum_le
  have hzeta3_sq : (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
    have hnn : 0 ≤ ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹ :=
      tsum_nonneg fun _ ↦ by positivity
    exact pow_le_pow_left₀ hnn tsum_nat_add_one_cube_inv_le_three_halves 2
  linarith

/-- Concrete non-unimodular element `diag(2, 1) ∈ GL(2, ℝ)⁺` used as a non-diagonal-identity
benchmark witness. -/
def diagTwoOneGLPos : GL(2, ℝ)⁺ :=
  ⟨⟨Matrix.diagonal ![2, 1], Matrix.diagonal ![1 / 2, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num,
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num⟩,
    by norm_num [Matrix.det_diagonal]⟩

@[simp]
theorem diagTwoOneGLPos_apply (i j : Fin 2) :
    ((diagTwoOneGLPos : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      Matrix.diagonal ![(2 : ℝ), 1] i j :=
  rfl

theorem diagTwoOneGLPos_det : ((diagTwoOneGLPos : GL (Fin 2) ℝ).det : ℝ) = 2 := by
  norm_num [diagTwoOneGLPos, Matrix.det_diagonal]

@[simp]
theorem iwasawaScale_diagTwoOneGLPos : iwasawaScale diagTwoOneGLPos = Real.sqrt 2 := by
  rw [iwasawaScale_def, diagTwoOneGLPos_det]

@[simp]
theorem iwasawaX_diagTwoOneGLPos : iwasawaX diagTwoOneGLPos = 0 := by
  rw [iwasawaX_eq]
  norm_num [diagTwoOneGLPos]

@[simp]
theorem iwasawaY_diagTwoOneGLPos : iwasawaY diagTwoOneGLPos = 2 := by
  rw [iwasawaY_eq_det_div, diagTwoOneGLPos_det]
  norm_num [diagTwoOneGLPos]

@[simp]
theorem iwasawaRotFactor_diagTwoOneGLPos : iwasawaRotFactor diagTwoOneGLPos = 1 := by
  rw [iwasawaRotFactor_def]
  simp [diagTwoOneGLPos]

@[simp]
theorem diagTwoOneGLPos_smul_I :
    ((diagTwoOneGLPos • UpperHalfPlane.I : ℍ) : ℂ) = 2 * Complex.I := by
  apply Complex.ext
  · simp [← iwasawaX_def]
  · simp [← iwasawaY_def]

@[simp]
theorem epsteinLatticeMatrix_diagTwoOneGLPos :
    epsteinLatticeMatrix (diagTwoOneGLPos • UpperHalfPlane.I) =
      Matrix.diagonal ![(2 : ℝ), 1 / 2] := by
  ext i j
  have hre : (diagTwoOneGLPos • UpperHalfPlane.I).re = 0 := by
    rw [← iwasawaX_def, iwasawaX_diagTwoOneGLPos]
  have him : (diagTwoOneGLPos • UpperHalfPlane.I).im = 2 := by
    rw [← iwasawaY_def, iwasawaY_diagTwoOneGLPos]
  fin_cases i <;> fin_cases j <;> simp [hre, him] ; norm_num

/-- `epsteinLatticeMatrix (diagTwoOneGLPos • I)` is non-identity. -/
theorem epsteinLatticeMatrix_diagTwoOneGLPos_ne_one :
    epsteinLatticeMatrix (diagTwoOneGLPos • UpperHalfPlane.I) ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [epsteinLatticeMatrix_diagTwoOneGLPos, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Matrix.one_apply_eq] at h00
  norm_num at h00

/-- Simple pole residue of `E^♯_{cont}.f_0(diag(2, 1), s)` at `s = 1`. -/
theorem sharpRealAnalyticEisensteinCont_zero_diagTwoOneGLPos_residue :
    Tendsto (fun s : ℂ ↦ (s - 1) * sharpRealAnalyticEisensteinCont 0 diagTwoOneGLPos s)
      (𝓝[≠] 1) (𝓝 (Real.pi : ℂ)) :=
  sharpRealAnalyticEisensteinCont_zero_residue diagTwoOneGLPos

/-- **Non-vacuity witness 2**: at `q = 2`, `s = 2`, `g = diag(2, 1)`,
`3 ≤ Re(E^♯.f_2(diag(2, 1), 2))` (hence `E^♯.f_2(diag(2, 1), 2) ≠ 0`). -/
theorem re_sharpRealAnalyticEisensteinOne_two_diagTwoOne_two_ge :
    (3 : ℝ) ≤ (sharpRealAnalyticEisensteinOne 2 diagTwoOneGLPos 2).re := by
  have hs : 1 < (((2 : ℂ) - 1 / 2 - (-(2 : ℂ) + 1 / 2) + 1) / 2).re := by norm_num
  rw [sharpRealAnalyticEisensteinOne_def,
    sharpRealAnalyticEisenstein_eq_tsum 2 hs diagTwoOneGLPos]
  have h1_re : ((2 : ℂ) - 1 / 2 + (-(2 : ℂ) + 1 / 2)) / 2 = 0 := by ring
  have h2_re : -(((2 : ℂ) - 1 / 2) - (-(2 : ℂ) + 1 / 2) + 1) = -(4 : ℂ) := by ring
  have h3_re : ((2 : ℂ) - 1 / 2 - (-(2 : ℂ) + 1 / 2) + 1) / 2 = 2 := by ring
  simp only [diagTwoOneGLPos_det, iwasawaY_diagTwoOneGLPos, iwasawaRotFactor_diagTwoOneGLPos,
    diagTwoOneGLPos_smul_I, Complex.ofReal_ofNat, _root_.one_zpow, mul_one, h1_re, h2_re, h3_re,
    Complex.cpow_zero, one_mul, Complex.cpow_ofNat]
  let F : {v : Fin 2 → ℤ // v ≠ 0} → ℂ := fun v ↦
    ((4 : ℂ) * (-2 * Complex.I * (v.1 0 : ℂ) + (v.1 1 : ℂ)) ^ 2) /
      ((4 * (v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2 : ℝ) : ℂ) ^ 3
  have hterm : ∀ v : {v : Fin 2 → ℤ // v ≠ 0},
      (2 : ℂ) ^ 2 *
        ((((v.1 0 : ℂ) * star (2 * Complex.I) + (v.1 1 : ℂ)) /
            (‖(v.1 0 : ℂ) * (2 * Complex.I) + (v.1 1 : ℂ)‖ : ℂ)) ^ (2 : ℤ) *
          (‖(v.1 0 : ℂ) * (2 * Complex.I) + (v.1 1 : ℂ)‖ : ℂ) ^ (-(4 : ℂ))) = F v := by
    intro v
    have hv_real : (fun i : Fin 2 ↦ (v.1 i : ℝ)) ≠ 0 := by
      intro h0
      apply v.2
      ext i
      exact Int.cast_eq_zero.mp (congrFun h0 i)
    have hw_ne : (v.1 0 : ℂ) * (2 * Complex.I) + (v.1 1 : ℂ) ≠ 0 := by
      simpa [diagTwoOneGLPos_smul_I] using
        UpperHalfPlane.linear_ne_zero (diagTwoOneGLPos • UpperHalfPlane.I) hv_real
    have hnorm_pos : 0 < ‖(v.1 0 : ℂ) * (2 * Complex.I) + (v.1 1 : ℂ)‖ :=
      norm_pos_iff.mpr hw_ne
    have hnorm_sq : ‖(v.1 0 : ℂ) * (2 * Complex.I) + (v.1 1 : ℂ)‖ ^ 2 =
        4 * (v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [pow_two]
      ring
    have hpow_neg : (‖(v.1 0 : ℂ) * (2 * Complex.I) + (v.1 1 : ℂ)‖ : ℂ) ^ (-(4 : ℂ)) =
        ((‖(v.1 0 : ℂ) * (2 * Complex.I) + (v.1 1 : ℂ)‖ : ℂ) ^ 4)⁻¹ := by
      rw [Complex.cpow_neg, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, div_pow, hpow_neg]
    have h6 : (‖(v.1 0 : ℂ) * (2 * Complex.I) + (v.1 1 : ℂ)‖ : ℂ) ^ 2 *
        (‖(v.1 0 : ℂ) * (2 * Complex.I) + (v.1 1 : ℂ)‖ : ℂ) ^ 4 =
        ((4 * (v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2 : ℝ) : ℂ) ^ 3 := by
      rw [← pow_add, show (2 + 4 : ℕ) = 2 * 3 by norm_num, pow_mul, ← Complex.ofReal_pow,
        hnorm_sq]
    have hne_c : (‖(v.1 0 : ℂ) * (2 * Complex.I) + (v.1 1 : ℂ)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    dsimp only [F]
    calc (2 : ℂ) ^ 2 *
          (((v.1 0 : ℂ) * star (2 * Complex.I) + (v.1 1 : ℂ)) ^ 2 /
            (‖(v.1 0 : ℂ) * (2 * Complex.I) + (v.1 1 : ℂ)‖ : ℂ) ^ 2 *
            ((‖(v.1 0 : ℂ) * (2 * Complex.I) + (v.1 1 : ℂ)‖ : ℂ) ^ 4)⁻¹)
        = (4 : ℂ) * (-2 * Complex.I * (v.1 0 : ℂ) + (v.1 1 : ℂ)) ^ 2 /
          ((‖(v.1 0 : ℂ) * (2 * Complex.I) + (v.1 1 : ℂ)‖ : ℂ) ^ 2 *
            (‖(v.1 0 : ℂ) * (2 * Complex.I) + (v.1 1 : ℂ)‖ : ℂ) ^ 4) := by
          rw [Complex.star_def, map_mul, Complex.conj_I, map_ofNat]
          field_simp [hne_c]
          ring
      _ = _ := by rw [h6]
  rw [← tsum_mul_left]
  simp_rw [hterm]
  have hnorm_sum : Summable fun v : {v : Fin 2 → ℤ // v ≠ 0} ↦ ‖F v‖ := by
    have hu := epsteinLatticeMatrix_posDef (diagTwoOneGLPos • UpperHalfPlane.I)
    have hep := (Matrix.summable_norm_epsteinZeta hu (s := 2) (by norm_num)).subtype (· ≠ 0)
    refine hep.congr fun v ↦ ?_
    have hpos : 0 < 4 * (v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2 := by
      rcases ne_zero_or_ne_zero_of_ne_zero v with h0 | h1
      · have : 0 < (v.1 0 : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr h0)
        linarith [sq_nonneg (v.1 1 : ℝ)]
      · have : 0 < (v.1 1 : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr h1)
        linarith [sq_nonneg (v.1 0 : ℝ)]
    have hdot : dotProduct (fun i ↦ (v.1 i : ℝ))
        (epsteinLatticeMatrix (diagTwoOneGLPos • UpperHalfPlane.I) *ᵥ fun i ↦ (v.1 i : ℝ)) =
        (4 * (v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2) / 2 := by
      rw [epsteinLatticeMatrix_diagTwoOneGLPos]
      simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, pow_two]
      ring
    have hq_pos : 0 < (4 * (v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2) / 2 := by positivity
    have hnorm_num : ‖(4 : ℂ) * (-2 * Complex.I * (v.1 0 : ℂ) + (v.1 1 : ℂ)) ^ 2‖ =
        4 * (4 * (v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2) := by
      rw [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_eq_sqrt_sq_add_sq]
      have hre_c : (-2 * Complex.I * (v.1 0 : ℂ) + (v.1 1 : ℂ)).re = (v.1 1 : ℝ) := by simp
      have him_c : (-2 * Complex.I * (v.1 0 : ℂ) + (v.1 1 : ℂ)).im = -2 * (v.1 0 : ℝ) := by simp
      rw [hre_c, him_c, Real.sq_sqrt (by positivity)]
      ring
    dsimp only [Function.comp_apply, F]
    rw [ite_eq_right_iff.mpr (fun h ↦ (v.2 h).elim), hdot,
      Complex.norm_cpow_eq_rpow_re_of_pos hq_pos, neg_re,
      show (2 : ℂ).re = (2 : ℝ) by norm_num, Real.rpow_neg hq_pos.le, Real.rpow_two,
      ← inv_pow, inv_div, div_pow, norm_div, hnorm_num, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
    field_simp [hpos.ne']
    ring
  have hF_sum : Summable F := hnorm_sum.of_norm
  rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hF_sum]
  let f : {v : Fin 2 → ℤ // v ≠ 0} → ℝ := fun v ↦
    4 * ((v.1 1 : ℝ) ^ 2 - 4 * (v.1 0 : ℝ) ^ 2) /
      (4 * (v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2) ^ 3
  have hre_eq : ∀ v : {v : Fin 2 → ℤ // v ≠ 0}, Complex.reCLM (F v) = f v := by
    intro v
    dsimp only [Complex.reCLM_apply, F, f]
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
    congr 1
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im]
    norm_num
    ring
  simp_rw [hre_eq]
  have hf_sum : Summable f :=
    (hF_sum.map Complex.reCLM Complex.reCLM.continuous).congr fun v ↦ hre_eq v
  let U₂ : Finset {v : Fin 2 → ℤ // v ≠ 0} := {⟨![0, 1], by decide⟩, ⟨![0, -1], by decide⟩}
  let g₁ : {v : Fin 2 → ℤ // v ≠ 0} → ℝ := (U₂ : Set _).indicator (fun _ ↦ (4 : ℝ))
  let g₂ : {v : Fin 2 → ℤ // v ≠ 0} → ℝ := fun v ↦
    if v.1 1 = 0 then -(4 * (v.1 0 : ℝ) ^ 2)⁻¹ else 0
  let g₃ : {v : Fin 2 → ℤ // v ≠ 0} → ℝ := fun v ↦
    if v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 then -(4 * (v.1 0 : ℝ) ^ 2 * (v.1 1 : ℝ) ^ 2)⁻¹ else 0
  have hg₁_sum : Summable g₁ := summable_of_ne_finset_zero (s := U₂) fun v hv ↦ by simp [g₁, hv]
  have hg₁_tsum : ∑' v : {v : Fin 2 → ℤ // v ≠ 0}, g₁ v = 8 := by
    rw [tsum_eq_sum (s := U₂) fun v hv ↦ by simp [g₁, hv]]
    have hsum_card : ∑ v ∈ U₂, g₁ v = ∑ _v ∈ U₂, (4 : ℝ) :=
      Finset.sum_congr rfl fun v hv ↦ by simp [g₁, hv]
    rw [hsum_card, Finset.sum_const, show U₂.card = 2 by decide]
    norm_num
  have h2_sum : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have hp := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    rw [← summable_nat_add_iff 1] at hp
    exact hp.congr fun m ↦ by norm_cast
  have hprod2 : Summable fun q : ℕ × ℕ ↦
      (((q.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (((q.2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    h2_sum.mul_of_nonneg h2_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hg₂_sum : Summable g₂ := by
    have hax : Summable fun p : Bool × ℕ ↦ -(4 * ((p.2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      ((summable_snd_of_finite (α := Bool) h2_sum
        (fun _ ↦ by positivity)).mul_left (-4⁻¹)).congr fun _ ↦ by ring
    have hsub : Summable (g₂ ∘ Subtype.val : {v : {v : Fin 2 → ℤ // v ≠ 0} // v.1 1 = 0} → ℝ) := by
      rw [← nzAxisZeroEquiv.summable_iff]
      refine hax.congr fun p ↦ ?_
      dsimp only [Function.comp_apply, g₂]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (nzAxisZeroEquiv p).2).elim), nzAxisZeroEquiv_coord_zero]
    have hind := (summable_subtype_iff_indicator
      (s := {v : {v : Fin 2 → ℤ // v ≠ 0} | v.1 1 = 0})).mp hsub
    refine hind.congr fun v ↦ ?_
    by_cases hv : v.1 1 = 0
    · simp [g₂, hv]
    · simp [g₂, hv]
  have hg₂_tsum : ∑' v : {v : Fin 2 → ℤ // v ≠ 0}, g₂ v =
      -(1 / 2 : ℝ) * ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have hind : ∑' v : {v : {v : Fin 2 → ℤ // v ≠ 0} // v.1 1 = 0}, g₂ v.1 =
        ∑' v : {v : Fin 2 → ℤ // v ≠ 0}, g₂ v :=
      tsum_subtype_eq_of_support_subset (f := g₂)
        (s := {v : {v : Fin 2 → ℤ // v ≠ 0} | v.1 1 = 0}) fun v hv ↦ by
        by_contra hnot
        exact hv (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim)
    have hfun : (fun p : Bool × ℕ ↦ g₂ (nzAxisZeroEquiv p).1) =
        fun p : Bool × ℕ ↦ (-4⁻¹ : ℝ) * (((p.2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      ext p
      dsimp only [g₂]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (nzAxisZeroEquiv p).2).elim), nzAxisZeroEquiv_coord_zero]
      ring
    rw [← hind, ← nzAxisZeroEquiv.tsum_eq, hfun, tsum_mul_left,
      tsum_snd_of_fintype h2_sum (fun _ ↦ by positivity), Fintype.card_bool]
    norm_num
    ring
  have hg₃_sum : Summable g₃ := by
    have hq_sum : Summable fun p : (Bool × Bool) × ℕ × ℕ ↦
        -(4 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      ((summable_snd_of_finite (α := Bool × Bool) hprod2
        (fun _ ↦ by positivity)).mul_left (-4⁻¹)).congr fun _ ↦ by ring
    have hsub : Summable (g₃ ∘ Subtype.val :
        {v : {v : Fin 2 → ℤ // v ≠ 0} // v.1 0 ≠ 0 ∧ v.1 1 ≠ 0} → ℝ) := by
      rw [← nzQuadrantEquiv.summable_iff]
      refine hq_sum.congr fun p ↦ ?_
      dsimp only [Function.comp_apply, g₃]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (nzQuadrantEquiv p).2).elim),
        nzQuadrantEquiv_coord_zero, nzQuadrantEquiv_coord_one]
    have hind := (summable_subtype_iff_indicator
      (s := {v : {v : Fin 2 → ℤ // v ≠ 0} | v.1 0 ≠ 0 ∧ v.1 1 ≠ 0})).mp hsub
    refine hind.congr fun v ↦ ?_
    by_cases hv : v.1 0 ≠ 0 ∧ v.1 1 ≠ 0
    · simp [g₃, hv]
    · simp [g₃, hv]
  have hg₃_tsum : ∑' v : {v : Fin 2 → ℤ // v ≠ 0}, g₃ v =
      -(∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 := by
    have hind : ∑' v : {v : {v : Fin 2 → ℤ // v ≠ 0} // v.1 0 ≠ 0 ∧ v.1 1 ≠ 0}, g₃ v.1 =
        ∑' v : {v : Fin 2 → ℤ // v ≠ 0}, g₃ v :=
      tsum_subtype_eq_of_support_subset (f := g₃)
        (s := {v : {v : Fin 2 → ℤ // v ≠ 0} | v.1 0 ≠ 0 ∧ v.1 1 ≠ 0}) fun v hv ↦ by
        by_contra hnot
        exact hv (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim)
    have hfun : (fun p : (Bool × Bool) × ℕ × ℕ ↦ g₃ (nzQuadrantEquiv p).1) =
        fun p : (Bool × Bool) × ℕ × ℕ ↦
          (-4⁻¹ : ℝ) * ((((p.2.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (((p.2.2 + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      ext p
      dsimp only [g₃]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (nzQuadrantEquiv p).2).elim),
        nzQuadrantEquiv_coord_zero, nzQuadrantEquiv_coord_one]
      ring
    rw [← hind, ← nzQuadrantEquiv.tsum_eq, hfun, tsum_mul_left,
      tsum_snd_of_fintype hprod2 (fun _ ↦ by positivity), ← h2_sum.tsum_mul_tsum h2_sum hprod2,
      Fintype.card_prod, Fintype.card_bool]
    norm_num
    ring
  have hle : ∀ v : {v : Fin 2 → ℤ // v ≠ 0}, g₁ v + g₂ v + g₃ v ≤ f v := by
    intro v
    by_cases h0 : v.1 0 = 0
    · have h1 : v.1 1 ≠ 0 := by
        intro hz1
        apply v.2
        ext i
        fin_cases i <;> simp [h0, hz1]
      have hg₂0 : g₂ v = 0 := by simp [g₂, h1]
      have hg₃0 : g₃ v = 0 := by simp [g₃, h0]
      have hf_eq : f v = 4 / (v.1 1 : ℝ) ^ 4 := by
        have h1r : (v.1 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1
        dsimp only [f]
        rw [h0]
        field_simp [h1r]
        ring
      rw [hg₂0, hg₃0, add_zero, add_zero, hf_eq]
      by_cases hvU : v ∈ U₂
      · have hv_one : v.1 1 = 1 ∨ v.1 1 = -1 := by
          simp only [U₂, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hvU
          rcases hvU with h | h
          · left; exact congrFun h 1
          · right; exact congrFun h 1
        have hg₁4 : g₁ v = 4 := by simp [g₁, hvU]
        rw [hg₁4]
        rcases hv_one with h | h <;> norm_num [h]
      · have hg₁0 : g₁ v = 0 := by simp [g₁, hvU]
        rw [hg₁0]
        positivity
    · have hvU : v ∉ U₂ := by
        intro hmem
        simp only [U₂, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
        rcases hmem with h | h <;> exact h0 (congrFun h 0)
      have hg₁0 : g₁ v = 0 := by simp [g₁, hvU]
      by_cases h1 : v.1 1 = 0
      · have hg₂_eq : g₂ v = -(4 * (v.1 0 : ℝ) ^ 2)⁻¹ := by simp [g₂, h1]
        have hg₃0 : g₃ v = 0 := by simp [g₃, h1]
        have hf_eq : f v = -(4 * (v.1 0 : ℝ) ^ 4)⁻¹ := by
          have h0r : (v.1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
          dsimp only [f]
          rw [h1]
          field_simp [h0r]
          ring
        rw [hg₁0, zero_add, hg₂_eq, hg₃0, add_zero, hf_eq, neg_le_neg_iff]
        have hm1 : (1 : ℝ) ≤ (v.1 0 : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ |(v.1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h0
          nlinarith [sq_abs (v.1 0 : ℝ)]
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (v.1 0 : ℝ)]
      · have hg₂0 : g₂ v = 0 := by simp [g₂, h1]
        have hg₃_eq : g₃ v = -(4 * (v.1 0 : ℝ) ^ 2 * (v.1 1 : ℝ) ^ 2)⁻¹ := by simp [g₃, h0, h1]
        rw [hg₁0, zero_add, hg₂0, zero_add, hg₃_eq]
        set a : ℝ := (v.1 0 : ℝ)
        set b : ℝ := (v.1 1 : ℝ)
        have ha_pos : 0 < a ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr h0)
        have hb_pos : 0 < b ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr h1)
        have hsum_pos : 0 < 4 * a ^ 2 + b ^ 2 := by positivity
        have hnum : -(4 * a ^ 2 + b ^ 2) ≤ b ^ 2 - 4 * a ^ 2 := by linarith
        have hstep1 : -4 / (4 * a ^ 2 + b ^ 2) ^ 2 ≤ f v := by
          dsimp only [f]
          have heq : -4 / (4 * a ^ 2 + b ^ 2) ^ 2 =
              4 * (-(4 * a ^ 2 + b ^ 2)) / (4 * a ^ 2 + b ^ 2) ^ 3 := by
            field_simp [hsum_pos.ne']
          rw [heq]
          exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hsum_pos.le 3)
        have hgm : 4 * |a| * |b| ≤ 4 * a ^ 2 + b ^ 2 := by
          have : 4 * a ^ 2 + b ^ 2 = (2 * |a|) ^ 2 + |b| ^ 2 := by
            rw [mul_pow, sq_abs, sq_abs]
            ring
          nlinarith [sq_nonneg (2 * |a| - |b|)]
        have hsq_le : 16 * a ^ 2 * b ^ 2 ≤ (4 * a ^ 2 + b ^ 2) ^ 2 := by
          have hpow := pow_le_pow_left₀ (by positivity) hgm 2
          have hl : (4 * |a| * |b|) ^ 2 = 16 * a ^ 2 * b ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs, sq_abs]
            ring
          linarith
        have hstep2 : -(4 * a ^ 2 * b ^ 2)⁻¹ ≤ -4 / (4 * a ^ 2 + b ^ 2) ^ 2 := by
          have h4eq : -4 / (4 * a ^ 2 + b ^ 2) ^ 2 = -(((4 * a ^ 2 + b ^ 2) ^ 2 / 4)⁻¹) := by
            field_simp [hsum_pos.ne']
          rw [h4eq, neg_le_neg_iff, inv_le_inv₀ (by positivity) (by positivity)]
          linarith
        exact hstep2.trans hstep1
  have htsum_le := ((hg₁_sum.add hg₂_sum).add hg₃_sum).tsum_le_tsum hle hf_sum
  rw [(hg₁_sum.add hg₂_sum).tsum_add hg₃_sum, hg₁_sum.tsum_add hg₂_sum, hg₁_tsum, hg₂_tsum,
    hg₃_tsum] at htsum_le
  have hzeta2_nn : 0 ≤ ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := tsum_nonneg fun _ ↦ by positivity
  have hzeta2_le := tsum_nat_add_one_sq_inv_le_two
  have hzeta2_sq : (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 ≤ 4 := by
    nlinarith
  linarith

/-- **Sharpness witness 3 (boundary divergence)**: at `q = 0`, `g = 1`, and `s = 1`, the
weight-`0` defining Dirichlet series fails to converge absolutely or conditionally. -/
theorem not_summable_sharpRealAnalyticEisensteinOne_zero_one :
    ¬ Summable fun v : {v : Fin 2 → ℤ // v ≠ 0} ↦
      (‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ : ℂ) ^ (-(2 : ℂ)) := by
  intro hsum
  have hnorm : Summable fun v : {v : Fin 2 → ℤ // v ≠ 0} ↦
      ‖(‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ : ℂ) ^ (-(2 : ℂ))‖ := hsum.norm
  let g : (Fin 2 → ℤ) → ℂ := fun x ↦
    ((dotProduct (fun i ↦ (x i : ℝ))
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) ^ (-(1 : ℂ))
  have hterm : ∀ v : {v : Fin 2 → ℤ // v ≠ 0},
      ‖(‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ : ℂ) ^ (-(2 : ℂ))‖ = ‖g v.1‖ := by
    intro v
    dsimp only [g]
    have hpos := sq_add_sq_pos_of_ne_zero v
    have hdot : dotProduct (fun i ↦ (v.1 i : ℝ))
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ fun i ↦ (v.1 i : ℝ)) =
        (v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, pow_two]
    have hnorm_sq : ‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ ^ 2 =
        (v.1 0 : ℝ) ^ 2 + (v.1 1 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [pow_two]
      ring
    have hnorm_pos : 0 < ‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ := by
      have hsq : 0 < ‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ ^ 2 := by linarith
      have hrt : 0 < Real.sqrt (‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ ^ 2) :=
        Real.sqrt_pos.mpr hsq
      rwa [Real.sqrt_sq (norm_nonneg _)] at hrt
    rw [hdot, Complex.norm_cpow_eq_rpow_re_of_pos hnorm_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, neg_re, neg_re]
    norm_num
    rw [← hnorm_sq, ← Real.rpow_natCast ‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hnorm_ep : Summable fun v : {v : Fin 2 → ℤ // v ≠ 0} ↦ ‖g v.1‖ := hnorm.congr hterm
  have hsub_pos : Summable (g ∘ Subtype.val : {v : Fin 2 → ℤ // v ≠ 0} → ℂ) := hnorm_ep.of_norm
  have hind := (summable_subtype_iff_indicator (f := g) (s := {x : Fin 2 → ℤ | x ≠ 0})).mp hsub_pos
  apply Matrix.not_summable_epsteinZeta_half_dim_fin_two
  refine hind.congr fun x ↦ ?_
  by_cases hx : x = 0 <;> simp [g, hx]

/-- **Sharpness witness 4**: odd-weight vanishing `E^♯_{cont}.f_1(g, s) = 0`. -/
theorem sharpRealAnalyticEisensteinCont_one_eq_zero (g : GL(2, ℝ)⁺) (s : ℂ) :
    sharpRealAnalyticEisensteinCont 1 g s = 0 :=
  sharpRealAnalyticEisensteinCont_of_odd (by decide : Odd (1 : ℤ)) g s

/-- Special value `E^♯_{cont}.f_0(1, 0) = -1` at the identity matrix. -/
theorem sharpRealAnalyticEisensteinCont_zero_one_zero :
    sharpRealAnalyticEisensteinCont 0 1 0 = -1 :=
  sharpRealAnalyticEisensteinCont_zero_at_zero 1

/-- Trivial zero `E^♯_{cont}.f_2(1, -1) = 0` at weight `q = 2` and `s = -1`. -/
theorem sharpRealAnalyticEisensteinCont_two_one_neg_one :
    sharpRealAnalyticEisensteinCont 2 1 (-1) = 0 := by
  simpa using sharpRealAnalyticEisensteinCont_trivial_zero_of_even_ne_zero
    (by decide : Even (2 : ℤ)) (by decide : (2 : ℤ) ≠ 0) 1 0

end ModularForm
