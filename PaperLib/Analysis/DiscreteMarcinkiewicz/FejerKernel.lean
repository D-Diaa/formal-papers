module

public import PaperLib.Analysis.DiscreteMarcinkiewicz.VectorProjection

/-!
# Periodic Fejér Kernel and Dyadic Hörmander Estimates on `ZMod N`

Establishes the periodic Fejér kernel on $\mathbb{Z}/N\mathbb{Z}$ (`ZMod N`, `[NeZero N]`), its
closed-form trigonometric expressions, exact triangular discrete Fourier transform, and purely
algebraic single-scale and dyadic $L^1$ Hörmander bounds with explicit universal constants
independent of the modulus $N \ge 1$.

## Main declarations

* `ZMod.fejerKernelReal`, `ZMod.fejerKernel`: real- and complex-valued periodic Fejér kernels.
* `ZMod.fejerKernelReal_nonneg`, `ZMod.fejerKernelReal_even`, `ZMod.fejerKernel_even`,
  `ZMod.star_fejerKernel`: nonnegativity, evenness, and reality.
* `ZMod.fejerKernelReal_zero`, `ZMod.fejerKernelReal_of_ne_zero`,
  `ZMod.fejerKernelReal_eq_sin_div_sin`: exact closed-form geometric and $\sin^2/\sin^2$ formulas.
* `ZMod.sum_fejerKernelReal_eq_one`, `ZMod.dft_fejerKernel`: $L^1$ normalization and exact
  triangular DFT $\widehat{F_{N,M}}(m) = \max(0, 1 - d(m,0)/M)$ when $2M \le N + 1$.
* `ZMod.fejerFarConst`, `ZMod.fejerHormanderLowConst`: explicit universal Hörmander constants.
* `ZMod.sum_abs_fejerKernelReal_sub_le_low`, `ZMod.sum_abs_fejerKernelReal_sub_le_high`,
  `ZMod.sum_dyadic_fejerKernelReal_sub_le`: uniform single-scale and dyadic $L^1$ Hörmander
  estimates independent of $N$ and the number of dyadic scales.
-/

public section

open scoped BigOperators ComplexConjugate ZMod

namespace ZMod

/-! ### 1. Periodic Fejér Kernel on `ZMod N` and Exact DFT -/

section FejerKernel

/-- Real-valued periodic Fejér kernel on `ZMod N` of order `M`:
`0` if `M = 0`, otherwise `‖∑_{k < M} e^{2πi k u / N}‖² / (N * M)`. -/
noncomputable def fejerKernelReal (N M : ℕ) [NeZero N] (u : ZMod N) : ℝ :=
  if M = 0 then 0 else
    ‖∑ k ∈ Finset.range M, stdAddChar ((k : ZMod N) * u)‖ ^ 2 / ((N : ℝ) * (M : ℝ))

/-- Definitional formula for `ZMod.fejerKernelReal`. -/
theorem fejerKernelReal_def (N M : ℕ) [NeZero N] (u : ZMod N) :
    fejerKernelReal N M u = if M = 0 then 0 else
      ‖∑ k ∈ Finset.range M, stdAddChar ((k : ZMod N) * u)‖ ^ 2 / ((N : ℝ) * (M : ℝ)) := by rfl

/-- Complex-valued periodic Fejér kernel on `ZMod N` of order `M`. -/
noncomputable def fejerKernel (N M : ℕ) [NeZero N] (u : ZMod N) : ℂ :=
  (fejerKernelReal N M u : ℂ)

/-- Definitional formula for `ZMod.fejerKernel`. -/
theorem fejerKernel_def (N M : ℕ) [NeZero N] (u : ZMod N) :
    fejerKernel N M u = (fejerKernelReal N M u : ℂ) := by rfl

section
variable {N : ℕ} [NeZero N]

@[simp, grind =] theorem fejerKernel_apply (M : ℕ) (u : ZMod N) :
    fejerKernel N M u = (fejerKernelReal N M u : ℂ) := by rfl

@[simp] theorem fejerKernelReal_zero_order (u : ZMod N) : fejerKernelReal N 0 u = 0 := by
  simp [fejerKernelReal_def]

theorem fejerKernelReal_nonneg (M : ℕ) (u : ZMod N) : 0 ≤ fejerKernelReal N M u := by
  rw [fejerKernelReal_def]; split_ifs <;> positivity

private lemma star_stdAddChar (v : ZMod N) : star (stdAddChar v) = stdAddChar (-v) := by
  have hnorm : ‖stdAddChar v‖ = 1 := (stdAddChar (N := N)).norm_apply v
  have hne : stdAddChar v ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have h1 : stdAddChar (-v) * stdAddChar v = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have h2 : star (stdAddChar v) * stdAddChar v = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hnorm]; norm_num
  exact mul_right_cancel₀ hne (h2.trans h1.symm)

theorem fejerKernelReal_even (M : ℕ) (u : ZMod N) :
    fejerKernelReal N M (-u) = fejerKernelReal N M u := by
  rw [fejerKernelReal_def, fejerKernelReal_def]
  split_ifs with hM
  · rfl
  · congr 2
    have hsum : ∑ k ∈ Finset.range M, stdAddChar ((k : ZMod N) * (-u)) =
        star (∑ k ∈ Finset.range M, stdAddChar ((k : ZMod N) * u)) := by
      rw [star_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_neg, star_stdAddChar]
    rw [hsum, norm_star]

theorem fejerKernel_even (M : ℕ) (u : ZMod N) :
    fejerKernel N M (-u) = fejerKernel N M u := by
  simp only [fejerKernel_apply, fejerKernelReal_even]

theorem star_fejerKernel (M : ℕ) (u : ZMod N) :
    star (fejerKernel N M u) = fejerKernel N M u := by
  rw [fejerKernel_apply, Complex.star_def, Complex.conj_ofReal]

theorem fejerKernelReal_zero {M : ℕ} (hM : 1 ≤ M) :
    fejerKernelReal N M 0 = (M : ℝ) / (N : ℝ) := by
  have hM0 : M ≠ 0 := by omega
  rw [fejerKernelReal_def]
  simp only [hM0, ↓reduceIte, mul_zero, AddChar.map_zero_eq_one, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
  field_simp [hMr]

private lemma stdAddChar_natMul_eq_pow (u : ZMod N) (k : ℕ) :
    stdAddChar ((k : ZMod N) * u) = (stdAddChar u) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => push_cast; rw [add_mul, one_mul, AddChar.map_add_eq_mul, ih, pow_succ]

/-- Exact closed form of `fejerKernelReal N M u` for `u ≠ 0` and `M ≥ 1`:
`‖1 - stdAddChar (M * u)‖² / (N * M * ‖1 - stdAddChar u‖²)`. -/
theorem fejerKernelReal_of_ne_zero {M : ℕ} (hM : 1 ≤ M) {u : ZMod N} (hu : u ≠ 0) :
    fejerKernelReal N M u =
      ‖1 - stdAddChar ((M : ZMod N) * u)‖ ^ 2 /
        ((N : ℝ) * (M : ℝ) * ‖1 - stdAddChar u‖ ^ 2) := by
  have hM0 : M ≠ 0 := by omega
  rw [fejerKernelReal_def]
  simp only [hM0, ↓reduceIte]
  set z : ℂ := stdAddChar u
  have hz_ne : z ≠ 1 := fun h1 ↦ hu <| ZMod.injective_stdAddChar
    (h1.trans (AddChar.map_zero_eq_one (stdAddChar (N := N))).symm)
  have hgeom : ∑ k ∈ Finset.range M, stdAddChar ((k : ZMod N) * u) =
      (1 - stdAddChar ((M : ZMod N) * u)) / (1 - z) := by
    have h1 : ∑ k ∈ Finset.range M, stdAddChar ((k : ZMod N) * u) = ∑ k ∈ Finset.range M, z ^ k :=
      Finset.sum_congr rfl fun k _ ↦ stdAddChar_natMul_eq_pow u k
    rw [h1, stdAddChar_natMul_eq_pow]
    have hmul : (z - 1) * ∑ k ∈ Finset.range M, z ^ k = z ^ M - 1 := mul_geom_sum z M
    have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
    exact eq_div_of_mul_eq h1z (by linear_combination -hmul)
  rw [hgeom, norm_div, div_pow, div_div, mul_comm (‖1 - z‖ ^ 2)]

/-- Classical sine-ratio formula for `fejerKernelReal N M u` (`u ≠ 0`, `M ≥ 1`). -/
theorem fejerKernelReal_eq_sin_div_sin {M : ℕ} (hM : 1 ≤ M) {u : ZMod N} (hu : u ≠ 0) :
    fejerKernelReal N M u =
      Real.sin (Real.pi * circDist N ((M : ZMod N) * u) 0 / N) ^ 2 /
        ((N : ℝ) * (M : ℝ) * Real.sin (Real.pi * circDist N u 0 / N) ^ 2) := by
  rw [fejerKernelReal_of_ne_zero hM hu, norm_one_sub_stdAddChar_eq_two_mul_sin,
    norm_one_sub_stdAddChar_eq_two_mul_sin]
  ring

private lemma fejerKernel_eq_double_sum {M : ℕ} (hM : 1 ≤ M) (u : ZMod N) :
    fejerKernel N M u = ((N : ℂ) * (M : ℂ))⁻¹ *
      ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
        stdAddChar (((k : ZMod N) - (l : ZMod N)) * u) := by
  have hM0 : M ≠ 0 := by omega
  rw [fejerKernel_apply, fejerKernelReal_def]
  simp only [hM0, ↓reduceIte]
  push_cast
  have hsq : (‖∑ k ∈ Finset.range M, stdAddChar ((k : ZMod N) * u)‖ : ℂ) ^ 2 =
      (∑ k ∈ Finset.range M, stdAddChar ((k : ZMod N) * u)) *
        star (∑ l ∈ Finset.range M, stdAddChar ((l : ZMod N) * u)) := by
    rw [Complex.star_def, Complex.mul_conj']
  rw [hsq, star_sum, Finset.sum_mul, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [star_stdAddChar, ← AddChar.map_add_eq_mul, sub_mul, sub_eq_add_neg]

private lemma sum_stdAddChar_mul (t : ZMod N) :
    ∑ u : ZMod N, stdAddChar (t * u) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with ht
  · subst ht; simp [ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N ht)

private lemma dft_fejerKernel_eq_card {M : ℕ} (hM : 1 ≤ M) (m : ZMod N) :
    𝓕 (fejerKernel N M) m = (M : ℂ)⁻¹ *
      ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
        if (k : ZMod N) - (l : ZMod N) = m then (1 : ℂ) else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [dft_apply]
  have hrew : ∑ u : ZMod N, stdAddChar (-(u * m)) • fejerKernel N M u =
      ((N : ℂ) * (M : ℂ))⁻¹ * ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
        ∑ u : ZMod N, stdAddChar (((k : ZMod N) - (l : ZMod N) - m) * u) := by
    calc ∑ u : ZMod N, stdAddChar (-(u * m)) • fejerKernel N M u
      _ = ∑ u : ZMod N, ((N : ℂ) * (M : ℂ))⁻¹ *
            ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
              stdAddChar (((k : ZMod N) - (l : ZMod N) - m) * u) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [smul_eq_mul, fejerKernel_eq_double_sum hM u, mul_left_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
      _ = ((N : ℂ) * (M : ℂ))⁻¹ * ∑ u : ZMod N, ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
            stdAddChar (((k : ZMod N) - (l : ZMod N) - m) * u) := (Finset.mul_sum ..).symm
      _ = _ := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
  rw [hrew]
  simp only [sum_stdAddChar_mul, sub_eq_zero]
  have hpull : ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
      (if (k : ZMod N) - (l : ZMod N) = m then (N : ℂ) else 0) =
      (N : ℂ) * ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
        if (k : ZMod N) - (l : ZMod N) = m then (1 : ℂ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
  rw [hpull, ← mul_assoc, mul_inv_rev, show (M : ℂ)⁻¹ * (N : ℂ)⁻¹ * (N : ℂ) = (M : ℂ)⁻¹ by
    field_simp [hN0]]

/-- $L^1$ normalization: for `1 ≤ M ≤ N`, `∑ u : ZMod N, fejerKernelReal N M u = 1`. -/
theorem sum_fejerKernelReal_eq_one {M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ u : ZMod N, fejerKernelReal N M u = 1 := by
  have h0 := dft_fejerKernel_eq_card (N := N) hM 0
  rw [dft_apply_zero] at h0
  have hcast : ∑ u : ZMod N, fejerKernel N M u =
      ((∑ u : ZMod N, fejerKernelReal N M u : ℝ) : ℂ) := by
    simp [fejerKernel_apply]
  have hdiag : ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
      (if (k : ZMod N) - (l : ZMod N) = 0 then (1 : ℂ) else 0) = (M : ℂ) := by
    have hin : ∀ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
        (if (k : ZMod N) - (l : ZMod N) = 0 then (1 : ℂ) else 0) = 1 := fun k hk ↦ by
      rw [Finset.sum_eq_single k]
      · simp
      · intro l hl hlk
        have : (k : ZMod N) ≠ (l : ZMod N) := fun heq ↦ hlk <| by
          have hv := congrArg ZMod.val heq
          rw [Finset.mem_range] at hk hl
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
          exact hv.symm
        simp [sub_eq_zero, this]
      · intro hk'; exact absurd hk hk'
    rw [Finset.sum_congr rfl hin]; simp
  rw [hcast, hdiag, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega : M ≠ 0))] at h0
  exact Complex.ofReal_injective (by simpa using h0)

/-- Exact DFT of the periodic Fejér kernel: when `1 ≤ M` and `2 * M ≤ N + 1`,
`𝓕 (fejerKernel N M) m = max 0 (1 - circDist N m 0 / M)`. -/
theorem dft_fejerKernel {M : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ N + 1) (m : ZMod N) :
    𝓕 (fejerKernel N M) m = ((max 0 (1 - circDist N m 0 / (M : ℝ)) : ℝ) : ℂ) := by
  have hcount : ∀ d : ℕ, 2 * d ≤ N →
      ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
        (if (k : ZMod N) - (l : ZMod N) = (d : ZMod N) then (1 : ℂ) else 0) =
        ((M - d : ℕ) : ℂ) := fun d hd ↦ by
    have hiff : ∀ k ∈ Finset.range M, ∀ l ∈ Finset.range M,
        ((k : ZMod N) - (l : ZMod N) = (d : ZMod N)) ↔ k = l + d := fun k hk l hl ↦ by
      rw [Finset.mem_range] at hk hl
      constructor
      · intro heq
        have heq' : (k : ZMod N) = ((l + d : ℕ) : ZMod N) := by
          push_cast; exact eq_add_of_sub_eq' heq
        by_cases hlt : l + d < N
        · have hv := congrArg ZMod.val heq'
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hlt] at hv; exact hv
        · have hsub : l + d - N < N := by omega
          have heq'' : (k : ZMod N) = ((l + d - N : ℕ) : ZMod N) := by
            rw [heq', Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero]
          have hv := congrArg ZMod.val heq''
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hsub] at hv
          omega
      · rintro rfl; push_cast; ring
    have hrew : ∀ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
        (if (k : ZMod N) - (l : ZMod N) = (d : ZMod N) then (1 : ℂ) else 0) =
        if d ≤ k then 1 else 0 := fun k hk ↦ by
      have hk_lt : k < M := Finset.mem_range.mp hk
      have hcongr : ∑ l ∈ Finset.range M,
          (if (k : ZMod N) - (l : ZMod N) = (d : ZMod N) then (1 : ℂ) else 0) =
          ∑ l ∈ Finset.range M, (if k = l + d then (1 : ℂ) else 0) :=
        Finset.sum_congr rfl fun l hl ↦ by simp only [hiff k hk l hl]
      rw [hcongr]
      by_cases hdk : d ≤ k
      · simp only [hdk, ↓reduceIte]
        rw [Finset.sum_eq_single (k - d)]
        · simp [Nat.sub_add_cancel hdk]
        · intro l _ hl; simp [show k ≠ l + d by omega]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp only [hdk, ↓reduceIte]
        exact Finset.sum_eq_zero fun l _ ↦ by simp [show k ≠ l + d by omega]
    rw [Finset.sum_congr rfl hrew, Finset.sum_boole]
    have hcard : (Finset.filter (fun k ↦ d ≤ k) (Finset.range M)).card = M - d := by
      have : Finset.filter (fun k ↦ d ≤ k) (Finset.range M) = Finset.Ico d M := by
        ext k; simp [Finset.mem_Ico]; omega
      rw [this, Nat.card_Ico]
    rw [hcard]
  have heven : 𝓕 (fejerKernel N M) (-m) = 𝓕 (fejerKernel N M) m := by
    rw [dft_apply, dft_apply]
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun u ↦ by
      simp only [Equiv.neg_apply, neg_mul, mul_neg, neg_neg, fejerKernel_even]
  have hcase : ∀ d : ℕ, 2 * d ≤ N →
      𝓕 (fejerKernel N M) (d : ZMod N) = ((max 0 (1 - (d : ℝ) / (M : ℝ)) : ℝ) : ℂ) := fun d hd ↦ by
    rw [dft_fejerKernel_eq_card hM, hcount d hd]
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hdm : d ≤ M
    · have h1 : 0 ≤ 1 - (d : ℝ) / (M : ℝ) := by
        rw [sub_nonneg, div_le_one hMpos]; exact_mod_cast hdm
      rw [max_eq_right h1, Nat.cast_sub hdm]
      push_cast; field_simp [hMc]
    · have h1 : 1 - (d : ℝ) / (M : ℝ) ≤ 0 := by
        rw [sub_nonpos, one_le_div hMpos]; exact_mod_cast (by omega : M ≤ d)
      rw [max_eq_left h1, Nat.sub_eq_zero_of_le (by omega)]
      simp
  have hlt : m.val < N := m.val_lt
  by_cases hle : m.val ≤ N - m.val
  · have hd : circDistNat N m = m.val := by rw [circDistNat_def, min_eq_left hle]
    rw [circDist_sub_zero, hd, ← ZMod.natCast_zmod_val m]
    simpa [ZMod.natCast_zmod_val] using hcase m.val (by omega)
  · have hd : circDistNat N m = N - m.val := by rw [circDistNat_def, min_eq_right (by omega)]
    have hneg : (-m) = ((N - m.val : ℕ) : ZMod N) := by
      have : ((m.val : ZMod N)) + ((N - m.val : ℕ) : ZMod N) = 0 := by
        rw [← Nat.cast_add, show m.val + (N - m.val) = N by omega, ZMod.natCast_self]
      rw [ZMod.natCast_zmod_val] at this
      exact (eq_neg_of_add_eq_zero_right this).symm
    rw [← heven, hneg, circDist_sub_zero, hd]
    exact hcase (N - m.val) (by omega)

end
end FejerKernel

/-! ### 2. Purely Algebraic Single-Scale and Dyadic Fejér Hörmander Bounds -/

section FejerHormander

/-- Pointwise far-field constant `C_B = 2π + 5π²/8` for `fejerKernelReal`. -/
noncomputable def fejerFarConst : ℝ := 2 * Real.pi + 5 * Real.pi ^ 2 / 8

/-- Definitional formula for `ZMod.fejerFarConst`. -/
theorem fejerFarConst_def :
    fejerFarConst = 2 * Real.pi + 5 * Real.pi ^ 2 / 8 := by rfl

/-- Low-scale $L^1$ Hörmander constant `C_low = 6π + 4 * C_B` for `fejerKernelReal`. -/
noncomputable def fejerHormanderLowConst : ℝ := 6 * Real.pi + 4 * fejerFarConst

/-- Definitional formula for `ZMod.fejerHormanderLowConst`. -/
theorem fejerHormanderLowConst_def :
    fejerHormanderLowConst = 6 * Real.pi + 4 * (2 * Real.pi + 5 * Real.pi ^ 2 / 8) := by rfl

section
variable {N : ℕ} [NeZero N]

private lemma abs_fejerKernelReal_sub_le_lip {M : ℕ} (hM : 1 ≤ M) (u m : ZMod N) :
    |fejerKernelReal N M (u - m) - fejerKernelReal N M u| ≤
      2 * Real.pi * (M : ℝ) ^ 2 * circDist N m 0 / (N : ℝ) ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hcast : |fejerKernelReal N M (u - m) - fejerKernelReal N M u| =
      ‖fejerKernel N M (u - m) - fejerKernel N M u‖ := by
    rw [fejerKernel_apply, fejerKernel_apply, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hcast, fejerKernel_eq_double_sum hM (u - m), fejerKernel_eq_double_sum hM u,
    ← mul_sub, norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range M, ∀ l ∈ Finset.range M,
      ‖stdAddChar (((k : ZMod N) - (l : ZMod N)) * (u - m)) -
        stdAddChar (((k : ZMod N) - (l : ZMod N)) * u)‖ ≤
      (M : ℝ) * (2 * Real.pi * circDist N m 0 / N) := fun k hk l hl ↦ by
    rw [Finset.mem_range] at hk hl
    have hfac : stdAddChar (((k : ZMod N) - (l : ZMod N)) * (u - m)) -
        stdAddChar (((k : ZMod N) - (l : ZMod N)) * u) =
        stdAddChar (((k : ZMod N) - (l : ZMod N)) * (u - m)) *
          (1 - stdAddChar (((k : ZMod N) - (l : ZMod N)) * m)) := by
      conv_rhs => rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul]
      congr 2; ring
    rw [hfac, norm_mul, (stdAddChar (N := N)).norm_apply, one_mul]
    have hd : ∀ a b : ℕ, a < M → b < M →
        ‖1 - stdAddChar (((a : ZMod N) - (b : ZMod N)) * m)‖ ≤
          (M : ℝ) * ‖1 - stdAddChar m‖ := fun a b ha hb ↦ by
      by_cases hab : b ≤ a
      · have heq : (a : ZMod N) - (b : ZMod N) = ((a - b : ℕ) : ZMod N) := by
          rw [Nat.cast_sub hab]
        rw [heq]
        exact (norm_one_sub_stdAddChar_natMul_le (a - b) m).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : a - b ≤ M)) (norm_nonneg _))
      · have heq : (a : ZMod N) - (b : ZMod N) = -(((b - a : ℕ) : ZMod N)) := by
          rw [Nat.cast_sub (by omega)]; ring
        rw [heq, neg_mul]
        have hsym : ‖1 - stdAddChar (-(((b - a : ℕ) : ZMod N) * m))‖ =
            ‖1 - stdAddChar (((b - a : ℕ) : ZMod N) * m)‖ := by
          have hst : (1 : ℂ) - stdAddChar (-(((b - a : ℕ) : ZMod N) * m)) =
              star (1 - stdAddChar (((b - a : ℕ) : ZMod N) * m)) := by
            rw [star_sub, star_one, star_stdAddChar]
          rw [hst, norm_star]
        rw [hsym]
        exact (norm_one_sub_stdAddChar_natMul_le (b - a) m).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : b - a ≤ M)) (norm_nonneg _))
    exact (hd k l hk hl).trans (mul_le_mul_of_nonneg_left (norm_one_sub_stdAddChar_le m) hMr.le)
  have hsum_le : ‖∑ k ∈ Finset.range M,
      (∑ l ∈ Finset.range M, stdAddChar (((k : ZMod N) - (l : ZMod N)) * (u - m)) -
        ∑ l ∈ Finset.range M, stdAddChar (((k : ZMod N) - (l : ZMod N)) * u))‖ ≤
      (M : ℝ) ^ 3 * (2 * Real.pi * circDist N m 0 / N) := by
    calc _ ≤ ∑ k ∈ Finset.range M,
          ‖∑ l ∈ Finset.range M,
            (stdAddChar (((k : ZMod N) - (l : ZMod N)) * (u - m)) -
              stdAddChar (((k : ZMod N) - (l : ZMod N)) * u))‖ := by
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
            ‖stdAddChar (((k : ZMod N) - (l : ZMod N)) * (u - m)) -
              stdAddChar (((k : ZMod N) - (l : ZMod N)) * u)‖ :=
          Finset.sum_le_sum fun k _ ↦ norm_sum_le ..
      _ ≤ ∑ _ ∈ Finset.range M, ∑ _ ∈ Finset.range M,
            (M : ℝ) * (2 * Real.pi * circDist N m 0 / N) :=
          Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦ hterm k hk l hl
      _ = (M : ℝ) ^ 3 * (2 * Real.pi * circDist N m 0 / N) := by
          simp [nsmul_eq_mul]; ring
  calc ((N : ℝ) * (M : ℝ))⁻¹ * ‖∑ k ∈ Finset.range M, _‖
    _ ≤ ((N : ℝ) * (M : ℝ))⁻¹ * ((M : ℝ) ^ 3 * (2 * Real.pi * circDist N m 0 / N)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * Real.pi * (M : ℝ) ^ 2 * circDist N m 0 / (N : ℝ) ^ 2 := by
        field_simp [hN.ne', hMr.ne']

private lemma fejerKernelReal_le_decay {M : ℕ} (hM : 1 ≤ M) {u : ZMod N} (hu : u ≠ 0) :
    fejerKernelReal N M u ≤ (N : ℝ) / (4 * (M : ℝ) * (circDist N u 0) ^ 2) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hdu : 0 < circDist N u 0 := by
    rw [circDist_sub_zero]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ hu ((circDistNat_eq_zero_iff u).mp h))
  rw [fejerKernelReal_of_ne_zero hM hu]
  have hnum : ‖1 - stdAddChar ((M : ZMod N) * u)‖ ^ 2 ≤ 4 := by
    have h1 : ‖1 - stdAddChar ((M : ZMod N) * u)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_one, (stdAddChar (N := N)).norm_apply]; norm_num)
    nlinarith [norm_nonneg (1 - stdAddChar ((M : ZMod N) * u))]
  have hden : 16 * (circDist N u 0) ^ 2 / (N : ℝ) ^ 2 ≤ ‖1 - stdAddChar u‖ ^ 2 := by
    have hlo := four_mul_circDist_div_le_norm_one_sub_stdAddChar u
    have hsq : (4 * circDist N u 0 / (N : ℝ)) ^ 2 ≤ ‖1 - stdAddChar u‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlo 2
    nlinarith [show (4 * circDist N u 0 / (N : ℝ)) ^ 2 =
      16 * (circDist N u 0) ^ 2 / (N : ℝ) ^ 2 by ring]
  calc ‖1 - stdAddChar ((M : ZMod N) * u)‖ ^ 2 / ((N : ℝ) * (M : ℝ) * ‖1 - stdAddChar u‖ ^ 2)
    _ ≤ 4 / ((N : ℝ) * (M : ℝ) * (16 * (circDist N u 0) ^ 2 / (N : ℝ) ^ 2)) :=
        div_le_div₀ (by norm_num) hnum (by positivity)
          (mul_le_mul_of_nonneg_left hden (by positivity))
    _ = (N : ℝ) / (4 * (M : ℝ) * (circDist N u 0) ^ 2) := by
        field_simp [hN.ne', hMr.ne', hdu.ne']; ring

private lemma abs_fejerKernelReal_sub_le_far {M : ℕ} (hM : 1 ≤ M) {u m : ZMod N} {r : ℝ}
    (hr : 0 < r) (hu : 2 * r ≤ circDist N u 0) (hm : circDist N m 0 < r)
    (hMu : (N : ℝ) ≤ (M : ℝ) * circDist N u 0) :
    |fejerKernelReal N M (u - m) - fejerKernelReal N M u| ≤
      fejerFarConst * circDist N m 0 / (circDist N u 0) ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hdu_pos : 0 < circDist N u 0 := by linarith
  have hdm_nn : 0 ≤ circDist N m 0 := circDist_nonneg m 0
  have htri1 : circDist N u 0 ≤ circDist N (u - m) 0 + circDist N m 0 := by
    simpa [circDist_eq_natCast] using circDist_triangle u m 0
  have hdum_ge : circDist N u 0 / 2 ≤ circDist N (u - m) 0 := by linarith
  have hdum_le : circDist N (u - m) 0 ≤ 3 / 2 * circDist N u 0 := by
    have htri2 : circDist N (u - m) 0 ≤ circDist N u 0 + circDist N m 0 := by
      simpa [circDist_eq_natCast, circDistNat_neg, add_comm] using circDist_triangle (u - m) u 0
    linarith
  have hu0 : u ≠ 0 := fun h ↦ by subst h; simp at hdu_pos
  have hum0 : u - m ≠ 0 := fun h ↦ by
    have : 0 < circDist N (u - m) 0 := by linarith
    rw [h, circDist_sub_zero, circDistNat_zero, Nat.cast_zero] at this; exact lt_irrefl _ this
  rw [fejerKernelReal_of_ne_zero hM hum0, fejerKernelReal_of_ne_zero hM hu0]
  set a₁ : ℝ := ‖1 - stdAddChar ((M : ZMod N) * (u - m))‖ ^ 2
  set a₂ : ℝ := ‖1 - stdAddChar ((M : ZMod N) * u)‖ ^ 2
  set b₁ : ℝ := ‖1 - stdAddChar (u - m)‖ ^ 2
  set b₂ : ℝ := ‖1 - stdAddChar u‖ ^ 2
  have hb2_ge : 16 * (circDist N u 0) ^ 2 / (N : ℝ) ^ 2 ≤ b₂ := by
    have hsq : (4 * circDist N u 0 / (N : ℝ)) ^ 2 ≤ b₂ :=
      pow_le_pow_left₀ (by positivity) (four_mul_circDist_div_le_norm_one_sub_stdAddChar u) 2
    nlinarith [show (4 * circDist N u 0 / (N : ℝ)) ^ 2 =
      16 * (circDist N u 0) ^ 2 / (N : ℝ) ^ 2 by ring]
  have hb1_ge : 4 * (circDist N u 0) ^ 2 / (N : ℝ) ^ 2 ≤ b₁ := by
    have h1 := four_mul_circDist_div_le_norm_one_sub_stdAddChar (u - m)
    have h2 : 2 * circDist N u 0 / (N : ℝ) ≤ ‖1 - stdAddChar (u - m)‖ :=
      (div_le_div_of_nonneg_right (by linarith) hN.le).trans h1
    have hsq : (2 * circDist N u 0 / (N : ℝ)) ^ 2 ≤ b₁ := pow_le_pow_left₀ (by positivity) h2 2
    nlinarith [show (2 * circDist N u 0 / (N : ℝ)) ^ 2 =
      4 * (circDist N u 0) ^ 2 / (N : ℝ) ^ 2 by ring]
  have hb1_pos : 0 < b₁ := lt_of_lt_of_le (by positivity) hb1_ge
  have hb2_pos : 0 < b₂ := lt_of_lt_of_le (by positivity) hb2_ge
  have hsplit : a₁ / ((N : ℝ) * (M : ℝ) * b₁) - a₂ / ((N : ℝ) * (M : ℝ) * b₂) =
      (a₁ - a₂) / ((N : ℝ) * (M : ℝ) * b₁) +
        a₂ * (b₂ - b₁) / ((N : ℝ) * (M : ℝ) * b₁ * b₂) := by
    field_simp [hN.ne', hMr.ne', hb1_pos.ne', hb2_pos.ne']; ring
  rw [hsplit]
  have ha12 : |a₁ - a₂| ≤ 8 * Real.pi * (M : ℝ) * circDist N m 0 / (N : ℝ) := by
    have hsum4 : ‖1 - stdAddChar ((M : ZMod N) * (u - m))‖ +
        ‖1 - stdAddChar ((M : ZMod N) * u)‖ ≤ 4 := by
      have h1 : ‖1 - stdAddChar ((M : ZMod N) * (u - m))‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_one, (stdAddChar (N := N)).norm_apply]; norm_num)
      have h2 : ‖1 - stdAddChar ((M : ZMod N) * u)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_one, (stdAddChar (N := N)).norm_apply]; norm_num)
      linarith
    have hdiff : |‖1 - stdAddChar ((M : ZMod N) * (u - m))‖ -
        ‖1 - stdAddChar ((M : ZMod N) * u)‖| ≤ (M : ℝ) * (2 * Real.pi * circDist N m 0 / N) := by
      have h1 : |‖1 - stdAddChar ((M : ZMod N) * (u - m))‖ -
          ‖1 - stdAddChar ((M : ZMod N) * u)‖| ≤
          ‖stdAddChar ((M : ZMod N) * (u - m)) - stdAddChar ((M : ZMod N) * u)‖ := by
        simpa [sub_sub_sub_cancel_left, norm_sub_rev] using abs_norm_sub_norm_le
          (1 - stdAddChar ((M : ZMod N) * (u - m))) (1 - stdAddChar ((M : ZMod N) * u))
      have h2 : ‖stdAddChar ((M : ZMod N) * (u - m)) - stdAddChar ((M : ZMod N) * u)‖ =
          ‖1 - stdAddChar ((M : ZMod N) * m)‖ := by
        have hf : stdAddChar ((M : ZMod N) * (u - m)) - stdAddChar ((M : ZMod N) * u) =
            stdAddChar ((M : ZMod N) * (u - m)) * (1 - stdAddChar ((M : ZMod N) * m)) := by
          conv_rhs => rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul]
          congr 2; ring
        rw [hf, norm_mul, (stdAddChar (N := N)).norm_apply, one_mul]
      exact h1.trans (h2 ▸ (norm_one_sub_stdAddChar_natMul_le M m).trans
        (mul_le_mul_of_nonneg_left (norm_one_sub_stdAddChar_le m) hMr.le))
    have hfac : a₁ - a₂ = (‖1 - stdAddChar ((M : ZMod N) * (u - m))‖ -
        ‖1 - stdAddChar ((M : ZMod N) * u)‖) *
        (‖1 - stdAddChar ((M : ZMod N) * (u - m))‖ + ‖1 - stdAddChar ((M : ZMod N) * u)‖) := by
      dsimp [a₁, a₂]; ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc _ ≤ ((M : ℝ) * (2 * Real.pi * circDist N m 0 / N)) * 4 :=
          mul_le_mul hdiff hsum4 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = 8 * Real.pi * (M : ℝ) * circDist N m 0 / (N : ℝ) := by ring
  have hb21 : |b₂ - b₁| ≤ 10 * Real.pi ^ 2 * circDist N u 0 * circDist N m 0 / (N : ℝ) ^ 2 := by
    have hsum5 : ‖1 - stdAddChar u‖ + ‖1 - stdAddChar (u - m)‖ ≤
        5 * Real.pi * circDist N u 0 / (N : ℝ) := by
      have h1 := norm_one_sub_stdAddChar_le u
      have h2 := norm_one_sub_stdAddChar_le (u - m)
      have h3 : 2 * Real.pi * circDist N (u - m) 0 / (N : ℝ) ≤
          3 * Real.pi * circDist N u 0 / (N : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hN.le
      have hsum_eq : 2 * Real.pi * circDist N u 0 / (N : ℝ) +
          3 * Real.pi * circDist N u 0 / (N : ℝ) = 5 * Real.pi * circDist N u 0 / (N : ℝ) := by
        ring
      linarith
    have hdiff : |‖1 - stdAddChar u‖ - ‖1 - stdAddChar (u - m)‖| ≤
        2 * Real.pi * circDist N m 0 / (N : ℝ) := by
      have h1 : |‖1 - stdAddChar u‖ - ‖1 - stdAddChar (u - m)‖| ≤
          ‖stdAddChar (u - m) - stdAddChar u‖ := by
        simpa [sub_sub_sub_cancel_left] using
          abs_norm_sub_norm_le (1 - stdAddChar u) (1 - stdAddChar (u - m))
      have h2 : ‖stdAddChar (u - m) - stdAddChar u‖ = ‖1 - stdAddChar m‖ := by
        have hf : stdAddChar (u - m) - stdAddChar u =
            stdAddChar (u - m) * (1 - stdAddChar m) := by
          conv_rhs => rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul, sub_add_cancel]
        rw [hf, norm_mul, (stdAddChar (N := N)).norm_apply, one_mul]
      exact h1.trans (h2 ▸ norm_one_sub_stdAddChar_le m)
    have hfac : b₂ - b₁ = (‖1 - stdAddChar u‖ - ‖1 - stdAddChar (u - m)‖) *
        (‖1 - stdAddChar u‖ + ‖1 - stdAddChar (u - m)‖) := by dsimp [b₁, b₂]; ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc _ ≤ (2 * Real.pi * circDist N m 0 / (N : ℝ)) * (5 * Real.pi * circDist N u 0 / (N : ℝ)) :=
          mul_le_mul hdiff hsum5 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = 10 * Real.pi ^ 2 * circDist N u 0 * circDist N m 0 / (N : ℝ) ^ 2 := by ring
  have ha2_le : a₂ ≤ 4 := by
    have h : ‖1 - stdAddChar ((M : ZMod N) * u)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_one, (stdAddChar (N := N)).norm_apply]; norm_num)
    dsimp [a₂]; nlinarith [norm_nonneg (1 - stdAddChar ((M : ZMod N) * u))]
  have ht1 : |(a₁ - a₂) / ((N : ℝ) * (M : ℝ) * b₁)| ≤
      2 * Real.pi * circDist N m 0 / (circDist N u 0) ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (N : ℝ) * (M : ℝ) * b₁)]
    calc |a₁ - a₂| / ((N : ℝ) * (M : ℝ) * b₁)
      _ ≤ (8 * Real.pi * (M : ℝ) * circDist N m 0 / (N : ℝ)) /
            ((N : ℝ) * (M : ℝ) * (4 * (circDist N u 0) ^ 2 / (N : ℝ) ^ 2)) :=
          div_le_div₀ (by positivity) ha12 (by positivity)
            (mul_le_mul_of_nonneg_left hb1_ge (by positivity))
      _ = 2 * Real.pi * circDist N m 0 / (circDist N u 0) ^ 2 := by
          field_simp [hN.ne', hMr.ne', hdu_pos.ne']; ring
  have ht2 : |a₂ * (b₂ - b₁) / ((N : ℝ) * (M : ℝ) * b₁ * b₂)| ≤
      (5 * Real.pi ^ 2 / 8) * circDist N m 0 / (circDist N u 0) ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (by positivity : 0 < (N : ℝ) * (M : ℝ) * b₁ * b₂)]
    have hnum_le : a₂ * |b₂ - b₁| ≤
        4 * (10 * Real.pi ^ 2 * circDist N u 0 * circDist N m 0 / (N : ℝ) ^ 2) :=
      mul_le_mul ha2_le hb21 (abs_nonneg _) (by norm_num)
    have hden_ge : (N : ℝ) * (M : ℝ) * (4 * (circDist N u 0) ^ 2 / (N : ℝ) ^ 2) *
        (16 * (circDist N u 0) ^ 2 / (N : ℝ) ^ 2) ≤ (N : ℝ) * (M : ℝ) * b₁ * b₂ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb1_ge (by positivity)) hb2_ge (by positivity)
        (by positivity)
    calc a₂ * |b₂ - b₁| / ((N : ℝ) * (M : ℝ) * b₁ * b₂)
      _ ≤ (4 * (10 * Real.pi ^ 2 * circDist N u 0 * circDist N m 0 / (N : ℝ) ^ 2)) /
            ((N : ℝ) * (M : ℝ) * (4 * (circDist N u 0) ^ 2 / (N : ℝ) ^ 2) *
              (16 * (circDist N u 0) ^ 2 / (N : ℝ) ^ 2)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = (5 * Real.pi ^ 2 / 8) * ((N : ℝ) / ((M : ℝ) * circDist N u 0)) *
            (circDist N m 0 / (circDist N u 0) ^ 2) := by
          field_simp [hN.ne', hMr.ne', hdu_pos.ne']; ring
      _ ≤ (5 * Real.pi ^ 2 / 8) * 1 * (circDist N m 0 / (circDist N u 0) ^ 2) := by
          have hfrac : (N : ℝ) / ((M : ℝ) * circDist N u 0) ≤ 1 :=
            (div_le_one (by positivity)).mpr hMu
          gcongr
      _ = (5 * Real.pi ^ 2 / 8) * circDist N m 0 / (circDist N u 0) ^ 2 := by ring
  exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by rw [fejerFarConst_def]; ring))

/-- Low-scale single-frequency $L^1$ Hörmander bound (`M * circDistNat N m ≤ N`, `M ≥ 1`):
`∑_{2r ≤ d(u,0)} |F_{N,M}(u - m) - F_{N,M}(u)| ≤ fejerHormanderLowConst * (M * d(m,0) / N)`. -/
theorem sum_abs_fejerKernelReal_sub_le_low {M : ℕ} (hM : 1 ≤ M) {m : ZMod N} {r : ℝ} (hr : 0 < r)
    (hm : circDist N m 0 < r) (hlow : M * circDistNat N m ≤ N) :
    ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * r ≤ circDist N u 0),
      |fejerKernelReal N M (u - m) - fejerKernelReal N M u| ≤
      fejerHormanderLowConst * ((M : ℝ) * circDist N m 0 / (N : ℝ)) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [sub_zero, sub_self, abs_zero, Finset.sum_const_zero, circDist_sub_zero,
      circDistNat_zero, Nat.cast_zero, mul_zero, zero_div, le_refl]
  · have hdm1 : 1 ≤ circDistNat N m :=
      Nat.pos_of_ne_zero fun h ↦ hm0 ((circDistNat_eq_zero_iff m).mp h)
    have hMN : M ≤ N := by nlinarith
    set K : ℕ := N / M
    have hK1 : 1 ≤ K := Nat.div_pos hMN (by omega)
    have hKM : K * M ≤ N := Nat.div_mul_le_self N M
    have hN_lt : N < (K + 1) * M := by
      have := Nat.lt_div_mul_add (a := N) (by omega : 0 < M)
      simpa [K, Nat.add_mul] using this
    set S := Finset.univ.filter fun u : ZMod N ↦ 2 * r ≤ circDist N u 0
    have hsplit : ∑ u ∈ S, |fejerKernelReal N M (u - m) - fejerKernelReal N M u| =
        ∑ u ∈ S.filter (fun u ↦ circDistNat N u ≤ K),
          |fejerKernelReal N M (u - m) - fejerKernelReal N M u| +
        ∑ u ∈ S.filter (fun u ↦ ¬ circDistNat N u ≤ K),
          |fejerKernelReal N M (u - m) - fejerKernelReal N M u| :=
      (Finset.sum_filter_add_sum_filter_not S (fun u ↦ circDistNat N u ≤ K) _).symm
    rw [hsplit]
    have hS1 : ∑ u ∈ S.filter (fun u ↦ circDistNat N u ≤ K),
        |fejerKernelReal N M (u - m) - fejerKernelReal N M u| ≤
        6 * Real.pi * ((M : ℝ) * circDist N m 0 / (N : ℝ)) := by
      have hcard : (S.filter (fun u ↦ circDistNat N u ≤ K)).card ≤ 3 * K := by
        have hsub : S.filter (fun u ↦ circDistNat N u ≤ K) ⊆
            Finset.univ.filter (fun u : ZMod N ↦ circDistNat N u < K + 1) := fun u hu ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega
        have := (Finset.card_le_card hsub).trans (card_circDistNat_lt_le (N := N) (k := K + 1)
          (by omega))
        omega
      have hK_le : (K : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < M))]; exact_mod_cast hKM
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      have hdm_nn : 0 ≤ circDist N m 0 := circDist_nonneg m 0
      calc _ ≤ ∑ _ ∈ S.filter (fun u ↦ circDistNat N u ≤ K),
            2 * Real.pi * (M : ℝ) ^ 2 * circDist N m 0 / (N : ℝ) ^ 2 :=
            Finset.sum_le_sum fun u _ ↦ abs_fejerKernelReal_sub_le_lip hM u m
        _ = ((S.filter (fun u ↦ circDistNat N u ≤ K)).card : ℝ) *
              (2 * Real.pi * (M : ℝ) ^ 2 * circDist N m 0 / (N : ℝ) ^ 2) := by
            simp [nsmul_eq_mul]
        _ ≤ (3 * (K : ℝ)) * (2 * Real.pi * (M : ℝ) ^ 2 * circDist N m 0 / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ ≤ (3 * ((N : ℝ) / (M : ℝ))) *
              (2 * Real.pi * (M : ℝ) ^ 2 * circDist N m 0 / (N : ℝ) ^ 2) := by gcongr
        _ = 6 * Real.pi * ((M : ℝ) * circDist N m 0 / (N : ℝ)) := by
            field_simp [hNpos.ne', hMpos.ne']; ring
    have hS2 : ∑ u ∈ S.filter (fun u ↦ ¬ circDistNat N u ≤ K),
        |fejerKernelReal N M (u - m) - fejerKernelReal N M u| ≤
        4 * fejerFarConst * ((M : ℝ) * circDist N m 0 / (N : ℝ)) := by
      have hsub : S.filter (fun u ↦ ¬ circDistNat N u ≤ K) ⊆
          Finset.univ.filter (fun u : ZMod N ↦ K + 1 ≤ circDistNat N u) := fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega
      have hdm_nn : 0 ≤ circDist N m 0 := circDist_nonneg m 0
      have hFC_nn : 0 ≤ fejerFarConst := by rw [fejerFarConst_def]; positivity
      have hK_inv : 2 / (K : ℝ) ≤ 4 * (M : ℝ) / (N : ℝ) := by
        have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
        rw [div_le_div_iff₀ hKpos hNpos]
        have hNle : (N : ℝ) ≤ 2 * (K : ℝ) * (M : ℝ) := by
          have : N ≤ 2 * K * M := by nlinarith
          exact_mod_cast this
        linarith
      calc ∑ u ∈ S.filter (fun u ↦ ¬ circDistNat N u ≤ K),
            |fejerKernelReal N M (u - m) - fejerKernelReal N M u|
        _ ≤ ∑ u ∈ S.filter (fun u ↦ ¬ circDistNat N u ≤ K),
              fejerFarConst * circDist N m 0 * ((circDist N u 0) ^ 2)⁻¹ := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            have hu' := Finset.mem_filter.mp hu
            have huS := (Finset.mem_filter.mp hu'.1).2
            have hMu : (N : ℝ) ≤ (M : ℝ) * circDist N u 0 := by
              rw [circDist_sub_zero]
              have : N ≤ M * circDistNat N u := by
                nlinarith [show K + 1 ≤ circDistNat N u by omega]
              exact_mod_cast this
            simpa [div_eq_mul_inv] using abs_fejerKernelReal_sub_le_far hM hr huS hm hMu
        _ ≤ ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ K + 1 ≤ circDistNat N u),
              fejerFarConst * circDist N m 0 * ((circDist N u 0) ^ 2)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = fejerFarConst * circDist N m 0 *
              ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ K + 1 ≤ circDistNat N u),
                ((circDist N u 0) ^ 2)⁻¹ := (Finset.mul_sum ..).symm
        _ ≤ fejerFarConst * circDist N m 0 * (2 / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_circDist_inv_sq_le hK1) (by positivity)
        _ ≤ fejerFarConst * circDist N m 0 * (4 * (M : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hK_inv (by positivity)
        _ = 4 * fejerFarConst * ((M : ℝ) * circDist N m 0 / (N : ℝ)) := by ring
    exact (add_le_add hS1 hS2).trans_eq (by
      rw [fejerHormanderLowConst_def, fejerFarConst_def]; ring)

/-- High-scale single-frequency $L^1$ Hörmander bound (`M ≥ 1`, `m ≠ 0`):
`∑_{2r ≤ d(u,0)} |F_{N,M}(u - m) - F_{N,M}(u)| ≤ (5 / 4) * (N / (M * d(m,0)))`. -/
theorem sum_abs_fejerKernelReal_sub_le_high {M : ℕ} (hM : 1 ≤ M) {m : ZMod N} (hm0 : m ≠ 0)
    {r : ℝ} (hr : 0 < r) (hm : circDist N m 0 < r) :
    ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * r ≤ circDist N u 0),
      |fejerKernelReal N M (u - m) - fejerKernelReal N M u| ≤
      (5 / 4 : ℝ) * ((N : ℝ) / ((M : ℝ) * circDist N m 0)) := by
  have hdm1 : 1 ≤ circDistNat N m :=
    Nat.pos_of_ne_zero fun h ↦ hm0 ((circDistNat_eq_zero_iff m).mp h)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hsub : Finset.univ.filter (fun u : ZMod N ↦ 2 * r ≤ circDist N u 0) ⊆
      Finset.univ.filter fun u : ZMod N ↦ 2 * circDistNat N m + 1 ≤ circDistNat N u :=
    fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [circDist_sub_zero] at hu hm
      have : 2 * circDistNat N m < circDistNat N u := by
        exact_mod_cast (by linarith : (2 * circDistNat N m : ℝ) < (circDistNat N u : ℝ))
      omega
  calc ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * r ≤ circDist N u 0),
        |fejerKernelReal N M (u - m) - fejerKernelReal N M u|
    _ ≤ ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * r ≤ circDist N u 0),
          (5 / 4 : ℝ) * ((N : ℝ) / (M : ℝ)) * ((circDist N u 0) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have hu' := (Finset.mem_filter.mp hu).2
        have hdu_pos : 0 < circDist N u 0 := by linarith
        have htri : circDist N u 0 ≤ circDist N (u - m) 0 + circDist N m 0 := by
          simpa [circDist_eq_natCast] using circDist_triangle u m 0
        have hdum_ge : circDist N u 0 / 2 ≤ circDist N (u - m) 0 := by linarith
        have hu0 : u ≠ 0 := fun h ↦ by subst h; simp at hdu_pos
        have hum0 : u - m ≠ 0 := fun h ↦ by
          have : 0 < circDist N (u - m) 0 := by linarith
          rw [h, circDist_sub_zero, circDistNat_zero, Nat.cast_zero] at this
          exact lt_irrefl _ this
        have hf1 : fejerKernelReal N M (u - m) ≤ (N : ℝ) / ((M : ℝ) * (circDist N u 0) ^ 2) :=
          (fejerKernelReal_le_decay hM hum0).trans (by
            have hsq : (circDist N u 0) ^ 2 ≤ 4 * (circDist N (u - m) 0) ^ 2 := by nlinarith
            refine div_le_div_of_nonneg_left hN.le (by positivity) ?_; nlinarith)
        have hf2 := fejerKernelReal_le_decay hM hu0
        have hnn1 := fejerKernelReal_nonneg M (u - m)
        have hnn2 := fejerKernelReal_nonneg M u
        have habs : |fejerKernelReal N M (u - m) - fejerKernelReal N M u| ≤
            fejerKernelReal N M (u - m) + fejerKernelReal N M u := by
          rw [abs_le]; constructor <;> linarith
        refine habs.trans ((add_le_add hf1 hf2).trans_eq ?_)
        field_simp [hMr.ne', hdu_pos.ne']; ring
    _ ≤ ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * circDistNat N m + 1 ≤ circDistNat N u),
          (5 / 4 : ℝ) * ((N : ℝ) / (M : ℝ)) * ((circDist N u 0) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (5 / 4 : ℝ) * ((N : ℝ) / (M : ℝ)) *
          ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * circDistNat N m + 1 ≤ circDistNat N u),
            ((circDist N u 0) ^ 2)⁻¹ := (Finset.mul_sum ..).symm
    _ ≤ (5 / 4 : ℝ) * ((N : ℝ) / (M : ℝ)) * (2 / ((2 * circDistNat N m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_circDist_inv_sq_le (by omega)) (by positivity)
    _ = (5 / 4 : ℝ) * ((N : ℝ) / ((M : ℝ) * circDist N m 0)) := by
        rw [circDist_sub_zero]
        have hdm_ne : (circDistNat N m : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hMr.ne', hdm_ne]

private lemma sum_pow_two_min_le (L : ℕ) {s : ℝ} (hs : 0 < s) :
    ∑ k ∈ Finset.range L, (if (2 : ℝ) ^ k * s ≤ 1 then (2 : ℝ) ^ k * s else 0) ≤ 2 := by
  by_cases hne : (Finset.filter (fun k ↦ (2 : ℝ) ^ k * s ≤ 1) (Finset.range L)).Nonempty
  · set A := Finset.filter (fun k ↦ (2 : ℝ) ^ k * s ≤ 1) (Finset.range L)
    set k₀ := A.max' hne
    have hk₀_mem : k₀ ∈ A := Finset.max'_mem A hne
    have hk₀_le : (2 : ℝ) ^ k₀ * s ≤ 1 := (Finset.mem_filter.mp hk₀_mem).2
    have hsub : A ⊆ Finset.range (k₀ + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' A k hk))
    calc ∑ k ∈ Finset.range L, (if (2 : ℝ) ^ k * s ≤ 1 then (2 : ℝ) ^ k * s else 0)
      _ = ∑ k ∈ A, (2 : ℝ) ^ k * s := (Finset.sum_filter ..).symm
      _ ≤ ∑ k ∈ Finset.range (k₀ + 1), (2 : ℝ) ^ k * s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (∑ k ∈ Finset.range (k₀ + 1), (2 : ℝ) ^ k) * s := (Finset.sum_mul ..).symm
      _ = ((2 : ℝ) ^ (k₀ + 1) - 1) * s := by
          have := geom_sum_mul (2 : ℝ) (k₀ + 1)
          have h1 : ∑ k ∈ Finset.range (k₀ + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (k₀ + 1) - 1 := by
            linarith
          rw [h1]
      _ ≤ 2 * ((2 : ℝ) ^ k₀ * s) := by rw [pow_succ]; nlinarith
      _ ≤ 2 := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [← Finset.sum_filter, hne, Finset.sum_empty]; norm_num

private lemma sum_inv_pow_two_gt_le (L : ℕ) {s : ℝ} (hs : 0 < s) :
    ∑ k ∈ Finset.range L, (if ¬ (2 : ℝ) ^ k * s ≤ 1 then ((2 : ℝ) ^ k * s)⁻¹ else 0) ≤ 2 := by
  by_cases hne : (Finset.filter (fun k ↦ ¬ (2 : ℝ) ^ k * s ≤ 1) (Finset.range L)).Nonempty
  · set B := Finset.filter (fun k ↦ ¬ (2 : ℝ) ^ k * s ≤ 1) (Finset.range L)
    set k₁ := B.min' hne
    have hk₁_mem : k₁ ∈ B := Finset.min'_mem B hne
    have hk₁_gt : 1 < (2 : ℝ) ^ k₁ * s := lt_of_not_ge (Finset.mem_filter.mp hk₁_mem).2
    have hsub : B ⊆ Finset.Ico k₁ L := fun k hk ↦
      Finset.mem_Ico.mpr ⟨Finset.min'_le B k hk, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩
    calc ∑ k ∈ Finset.range L, (if ¬ (2 : ℝ) ^ k * s ≤ 1 then ((2 : ℝ) ^ k * s)⁻¹ else 0)
      _ = ∑ k ∈ B, ((2 : ℝ) ^ k * s)⁻¹ := (Finset.sum_filter ..).symm
      _ ≤ ∑ k ∈ Finset.Ico k₁ L, ((2 : ℝ) ^ k * s)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ((2 : ℝ) ^ k₁ * s)⁻¹ * ∑ j ∈ Finset.range (L - k₁), ((1 / 2 : ℝ) ^ j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun k ↦ k - k₁) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
          · intro k₁' h1 k₂' h2 heq
            dsimp only at heq; rw [Finset.mem_coe, Finset.mem_Ico] at h1 h2; omega
          · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
            exact ⟨k₁ + j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
              by dsimp only; omega⟩
          · intro k hk; rw [Finset.mem_Ico] at hk
            have hk_eq : k = k₁ + (k - k₁) := by omega
            conv_lhs => rw [hk_eq, pow_add]
            rw [one_div, inv_pow, mul_inv, mul_inv, mul_inv]; ring
      _ ≤ ((2 : ℝ) ^ k₁ * s)⁻¹ * 2 := by
          have hgeom : ∑ j ∈ Finset.range (L - k₁), ((1 / 2 : ℝ) ^ j) ≤ 2 := by
            have := geom_sum_mul (1 / 2 : ℝ) (L - k₁)
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (L - k₁) := by positivity
            linarith
          exact mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ 1 * 2 := mul_le_mul_of_nonneg_right
          ((inv_le_one₀ (by positivity)).mpr hk₁_gt.le) (by norm_num)
      _ = 2 := one_mul 2
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [← Finset.sum_filter, hne, Finset.sum_empty]; norm_num

/-- Uniform dyadic $L^1$ Hörmander bound for the Fejér kernels `F_{N, 2^k}` (`k < L`), independent
of `N`, `L`, `r > 0`, and `m` with `circDist N m 0 < r`. -/
theorem sum_dyadic_fejerKernelReal_sub_le (L : ℕ) {m : ZMod N} {r : ℝ} (hr : 0 < r)
    (hm : circDist N m 0 < r) :
    ∑ k ∈ Finset.range L,
      ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * r ≤ circDist N u 0),
        |fejerKernelReal N (2 ^ k) (u - m) - fejerKernelReal N (2 ^ k) u| ≤
      2 * (fejerHormanderLowConst + 5 / 4) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [sub_zero, sub_self, abs_zero, Finset.sum_const_zero]
    rw [fejerHormanderLowConst_def]; positivity
  · set s : ℝ := circDist N m 0 / (N : ℝ)
    have hdm_pos : 0 < circDist N m 0 := by
      rw [circDist_sub_zero]
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ hm0 ((circDistNat_eq_zero_iff m).mp h))
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hs : 0 < s := div_pos hdm_pos hN
    have hterm : ∀ k ∈ Finset.range L,
        ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * r ≤ circDist N u 0),
          |fejerKernelReal N (2 ^ k) (u - m) - fejerKernelReal N (2 ^ k) u| ≤
        fejerHormanderLowConst * (if (2 : ℝ) ^ k * s ≤ 1 then (2 : ℝ) ^ k * s else 0) +
          (5 / 4 : ℝ) * (if ¬ (2 : ℝ) ^ k * s ≤ 1 then ((2 : ℝ) ^ k * s)⁻¹ else 0) := fun k _ ↦ by
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      by_cases hle : (2 : ℝ) ^ k * s ≤ 1
      · simp only [hle, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
        have hnat : 2 ^ k * circDistNat N m ≤ N := by
          have h1 : (2 : ℝ) ^ k * circDist N m 0 ≤ (N : ℝ) := by
            have := (mul_div_assoc ((2 : ℝ) ^ k) (circDist N m 0) (N : ℝ)) ▸ hle
            exact (div_le_one hN).mp this
          rw [circDist_sub_zero] at h1
          exact_mod_cast h1
        simpa [s, mul_div_assoc] using sum_abs_fejerKernelReal_sub_le_low hpow hr hm hnat
      · simp only [hle, not_false_eq_true, ↓reduceIte, mul_zero, zero_add]
        have heq : ((2 : ℝ) ^ k * s)⁻¹ = (N : ℝ) / (((2 ^ k : ℕ) : ℝ) * circDist N m 0) := by
          dsimp [s]; push_cast; field_simp [hN.ne', hdm_pos.ne']
        rw [heq]
        exact sum_abs_fejerKernelReal_sub_le_high hpow hm0 hr hm
    calc ∑ k ∈ Finset.range L,
          ∑ u ∈ Finset.univ.filter (fun u : ZMod N ↦ 2 * r ≤ circDist N u 0),
            |fejerKernelReal N (2 ^ k) (u - m) - fejerKernelReal N (2 ^ k) u|
      _ ≤ ∑ k ∈ Finset.range L,
            (fejerHormanderLowConst * (if (2 : ℝ) ^ k * s ≤ 1 then (2 : ℝ) ^ k * s else 0) +
              (5 / 4 : ℝ) * (if ¬ (2 : ℝ) ^ k * s ≤ 1 then ((2 : ℝ) ^ k * s)⁻¹ else 0)) :=
          Finset.sum_le_sum hterm
      _ = fejerHormanderLowConst *
            ∑ k ∈ Finset.range L, (if (2 : ℝ) ^ k * s ≤ 1 then (2 : ℝ) ^ k * s else 0) +
          (5 / 4 : ℝ) *
            ∑ k ∈ Finset.range L,
              (if ¬ (2 : ℝ) ^ k * s ≤ 1 then ((2 : ℝ) ^ k * s)⁻¹ else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ fejerHormanderLowConst * 2 + (5 / 4 : ℝ) * 2 := by
          have hnn : 0 ≤ fejerHormanderLowConst := by rw [fejerHormanderLowConst_def]; positivity
          exact add_le_add (mul_le_mul_of_nonneg_left (sum_pow_two_min_le L hs) hnn)
            (mul_le_mul_of_nonneg_left (sum_inv_pow_two_gt_le L hs) (by norm_num))
      _ = 2 * (fejerHormanderLowConst + 5 / 4) := by ring

end
end FejerHormander

end ZMod
