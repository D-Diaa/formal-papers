module

public import PaperLib.Analysis.DiscreteMarcinkiewicz.Multiplier

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tensor-Power Counterexample to Dimension-Independent Marcinkiewicz Bounds

Proves that no dimension-independent constant $C(p)$ can exist in the discrete Marcinkiewicz
multiplier theorem on $(\mathbb{Z}/(2L)\mathbb{Z})^d$ for any $p \in (1, \infty) \setminus \{2\}$,
contrasting sharply with the exact constant $1$ at $p = 2$
(`ZMod.discrete_marcinkiewicz_multiplier_two`).

On the smallest grid $L = 1$ ($\mathbb{Z}/2\mathbb{Z}$), define the $6$-th root of unity
$\omega_6 = \frac{1}{2} + i\frac{\sqrt{3}}{2} = e^{i\pi/3}$ and the $2$-periodic $1$-dimensional
symbol $a_1(\nu) = 1$ for even $\nu$, $a_1(\nu) = \omega_6$ for odd $\nu$. Its $d$-fold tensor
product $a_d(\nu) = \prod_{i=1}^d a_1(\nu_i)$ satisfies:

1. `ZMod.isPeriodic2L_counterexampleSymbol`: $a_d$ is coordinatewise $2$-periodic.
2. `ZMod.dyadicVar_counterexampleSymbol_eq_one` and
   `ZMod.dyadicLocalVar_counterexampleSymbol_eq_one`: both total and local Marcinkiewicz variation
   of $a_d$ equal $1$ for every $d \in \mathbb{N}$.
3. On $\mathbb{Z}/2\mathbb{Z}$, the $1$-dimensional multiplier acts by cyclic convolution with
   $t_0 = \frac{1 + \omega_6}{2}$ ($\|t_0\| = \frac{\sqrt{3}}{2}$) and
   $t_1 = \frac{1 - \omega_6}{2}$ ($\|t_1\| = \frac{1}{2}$).
   * For $1 < p < 2$, testing on $u_1 = (1, 0)$ gives
     $\|T_1 u_1\|_p / \|u_1\|_p = ((\sqrt{3}/2)^p + (1/2)^p)^{1/p} > 1$.
   * For $2 < p$, letting $q = p/(p-1) \in (1, 2)$ and
     $v_1(j) = \|t_j\|^{q - 2} \overline{t_j}$ gives
     $\|T_1 v_1\|_p / \|v_1\|_p \ge ((\sqrt{3}/2)^q + (1/2)^q)^{1/q} > 1$.
   * Taking $d$-fold tensor powers produces exponential growth $r_p^d \to \infty$, yielding
     `ZMod.not_dimIndependent_marcinkiewicz`.
4. At $p = 2$, $d = 1$, $L = 1$, the concrete witness `ZMod.counterexample_p2_exact` achieves
   exact equality $\|T_1 u_1\|_2 = 1 = \mathrm{var}(a_1) \cdot \|u_1\|_2$.

## Main declarations

* `ZMod.omega6`, `ZMod.omega6_eq_exp`, `ZMod.norm_omega6`, `ZMod.norm_omega6_sub_one`.
* `ZMod.counterexampleSymbol1D`, `ZMod.counterexampleSymbol`,
  `ZMod.isPeriodic2L_counterexampleSymbol`, `ZMod.dyadicVar_counterexampleSymbol_eq_one`,
  `ZMod.dyadicLocalVar_counterexampleSymbol_eq_one`.
* `ZMod.counterexampleOp1D`, `ZMod.piMultiplier_counterexampleSymbol_tensor`.
* `ZMod.counterexample_p2_exact`, `ZMod.not_dimIndependent_marcinkiewicz`.
-/

public section

open scoped BigOperators ComplexConjugate ZMod

namespace ZMod

section Counterexample

/-! ### 1. The Primitive 6th Root of Unity and 1D Symbol on `ZMod (2 * 1)` -/

/-- Primitive $6$-th root of unity $\omega_6 = \frac{1}{2} + i\frac{\sqrt{3}}{2} = e^{i\pi/3}$. -/
noncomputable def omega6 : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

theorem omega6_def : omega6 = ⟨1 / 2, Real.sqrt 3 / 2⟩ := by rfl

theorem omega6_eq_exp : omega6 = Complex.exp (Real.pi * Complex.I / 3) := by
  have h : (Real.pi * Complex.I / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp [omega6_def]

theorem normSq_omega6 : Complex.normSq omega6 = 1 := by
  rw [omega6_def, Complex.normSq_mk]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

@[simp]
theorem norm_omega6 : ‖omega6‖ = 1 := by
  rw [Complex.norm_def, normSq_omega6, Real.sqrt_one]

theorem normSq_omega6_sub_one : Complex.normSq (omega6 - 1) = 1 := by
  have hsub : omega6 - 1 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
    apply Complex.ext
    · simp [omega6_def]; norm_num
    · simp [omega6_def]
  rw [hsub, Complex.normSq_mk]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

@[simp]
theorem norm_omega6_sub_one : ‖omega6 - 1‖ = 1 := by
  rw [Complex.norm_def, normSq_omega6_sub_one, Real.sqrt_one]

@[simp]
theorem norm_one_sub_omega6 : ‖(1 : ℂ) - omega6‖ = 1 := by
  rw [norm_sub_rev, norm_omega6_sub_one]

/-- First convolution kernel entry $t_0 = (1 + \omega_6) / 2$ of the $1$-dimensional multiplier. -/
noncomputable def counterexampleCoeff0 : ℂ := (1 + omega6) / 2

/-- Second convolution kernel entry $t_1 = (1 - \omega_6) / 2$ of the $1$-dimensional multiplier. -/
noncomputable def counterexampleCoeff1 : ℂ := (1 - omega6) / 2

theorem counterexampleCoeff0_def : counterexampleCoeff0 = (1 + omega6) / 2 := by rfl

theorem counterexampleCoeff1_def : counterexampleCoeff1 = (1 - omega6) / 2 := by rfl

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem norm_counterexampleCoeff0 : ‖counterexampleCoeff0‖ = Real.sqrt 3 / 2 := by
  have heq : counterexampleCoeff0 = ⟨3 / 4, Real.sqrt 3 / 4⟩ := by
    apply Complex.ext <;> simp [counterexampleCoeff0_def, omega6_def] <;> ring
  have hns : Complex.normSq counterexampleCoeff0 = 3 / 4 := by
    rw [heq, Complex.normSq_mk]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  rw [Complex.norm_def, hns, Real.sqrt_div (by norm_num), sqrt_four]

theorem norm_counterexampleCoeff1 : ‖counterexampleCoeff1‖ = 1 / 2 := by
  have heq : counterexampleCoeff1 = ⟨1 / 4, -Real.sqrt 3 / 4⟩ := by
    apply Complex.ext <;> simp [counterexampleCoeff1_def, omega6_def] <;> ring
  have hns : Complex.normSq counterexampleCoeff1 = 1 / 4 := by
    rw [heq, Complex.normSq_mk]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  rw [Complex.norm_def, hns, Real.sqrt_div (by norm_num), Real.sqrt_one, sqrt_four]

/-- One-dimensional $2$-periodic counterexample symbol: $a_1(\nu) = 1$ for even $\nu$,
$a_1(\nu) = \omega_6$ for odd $\nu$. -/
noncomputable def counterexampleSymbol1D (ν : ℤ) : ℂ :=
  if ν % 2 = 0 then 1 else omega6

theorem counterexampleSymbol1D_def (ν : ℤ) :
    counterexampleSymbol1D ν = if ν % 2 = 0 then 1 else omega6 := by rfl

@[simp]
theorem counterexampleSymbol1D_zero : counterexampleSymbol1D 0 = 1 := by
  simp [counterexampleSymbol1D_def]

@[simp]
theorem counterexampleSymbol1D_one : counterexampleSymbol1D 1 = omega6 := by
  simp [counterexampleSymbol1D_def]

theorem counterexampleSymbol1D_add_two (ν : ℤ) :
    counterexampleSymbol1D (ν + 2) = counterexampleSymbol1D ν := by
  simp [counterexampleSymbol1D_def]

theorem norm_counterexampleSymbol1D (ν : ℤ) : ‖counterexampleSymbol1D ν‖ = 1 := by
  rw [counterexampleSymbol1D_def]; split_ifs <;> simp

theorem norm_counterexampleSymbol1D_diff (ν : ℤ) :
    ‖counterexampleSymbol1D (ν + 1) - counterexampleSymbol1D ν‖ = 1 := by
  rw [counterexampleSymbol1D_def, counterexampleSymbol1D_def]
  by_cases h : ν % 2 = 0
  · have h1 : (ν + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (ν + 1) % 2 = 0 := by omega
    simp [h, h1]

/-- $d$-dimensional separable counterexample symbol $a_d(\nu) = \prod_{i=1}^d a_1(\nu_i)$. -/
noncomputable def counterexampleSymbol (d : ℕ) (ν : Fin d → ℤ) : ℂ :=
  ∏ i : Fin d, counterexampleSymbol1D (ν i)

theorem counterexampleSymbol_def (d : ℕ) (ν : Fin d → ℤ) :
    counterexampleSymbol d ν = ∏ i : Fin d, counterexampleSymbol1D (ν i) := by rfl

theorem isPeriodic2L_counterexampleSymbol (d : ℕ) :
    IsPeriodic2L 1 (counterexampleSymbol d) := by
  rw [isPeriodic2L_def]
  intro ν i
  rw [counterexampleSymbol_def, counterexampleSymbol_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    have h2 : ((2 * (1 : ℕ) : ℕ) : ℤ) = 2 := by norm_num
    simpa [h2] using counterexampleSymbol1D_add_two (ν j)
  · simp [hj]

/-! ### 2. Exact Variation Identities at `L = 1` -/

private lemma activeDyadicIndices_one : activeDyadicIndices 1 = {0, 1} := by
  ext ℓ
  rw [mem_activeDyadicIndices_iff, dyadicBlock_nonempty_iff (by norm_num : 1 ≤ 1)]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h)
    · left; exact h
    · right
      have h2 : (2 : ℕ) ^ (ℓ.natAbs - 1) ≤ 1 := h.2
      have h3 : ℓ.natAbs - 1 = 0 := by
        by_contra hne
        have : 2 ≤ 2 ^ (ℓ.natAbs - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (ℓ.natAbs - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      omega
    · exfalso
      have h1 : 1 ≤ 2 ^ (ℓ.natAbs - 1) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (ℓ.natAbs - 1) ≤ 1 - 1 := h.2
      omega
  · rintro (rfl | rfl)
    · left; rfl
    · right; left; norm_num

private lemma dyadicBlock_one_eq_singleton {ℓ : ℤ} (hℓ : ℓ ∈ activeDyadicIndices 1) :
    dyadicBlock 1 ℓ = {ℓ} := by
  rw [activeDyadicIndices_one, Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with rfl | rfl
  · exact dyadicBlock_zero_of_pos (by norm_num)
  · rw [dyadicBlock_eq_Icc_of_pos 1 (by norm_num : (0 : ℤ) < 1)]
    ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; norm_num; omega

theorem dyadicVar_counterexampleSymbol_eq_one (d : ℕ) :
    dyadicVar d 1 (counterexampleSymbol d) = 1 := by
  have hne := activeDyadicTuples_nonempty d (by norm_num : 1 ≤ 1)
  rw [dyadicVar_def, dite_eq_left_of_eq_true (eq_true hne)]
  have hblk : ∀ k ∈ activeDyadicTuples d 1,
      dyadicBlockVar d 1 (counterexampleSymbol d) k = 1 := by
    intro k hk
    have hki : ∀ i : Fin d, dyadicBlock 1 (k i) = {k i} := fun i ↦
      dyadicBlock_one_eq_singleton ((mem_activeDyadicTuples_iff d 1 k).mp hk i)
    have hiter : ∀ α : Fin d → Bool,
        iterSumOrSup α (fun i ↦ dyadicBlock 1 (k i))
          (fun ν ↦ ‖mixedFwdDiff α (counterexampleSymbol d) ν‖) = 1 := by
      intro α
      have hsym : counterexampleSymbol d = fun ν ↦ ∏ i : Fin d, counterexampleSymbol1D (ν i) :=
        funext (counterexampleSymbol_def d)
      have hfn : (fun ν ↦ ‖mixedFwdDiff α (counterexampleSymbol d) ν‖) =
          fun ν ↦ ∏ i : Fin d, (fun _ : ℤ ↦ (1 : ℝ)) (ν i) := by
        ext ν
        rw [hsym, mixedFwdDiff_prod α (fun _ ↦ counterexampleSymbol1D) ν, norm_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        cases α i
        · simp [norm_counterexampleSymbol1D]
        · simp [norm_counterexampleSymbol1D_diff]
      rw [hfn, iterSumOrSup_prod α _ (fun _ _ ↦ 1) (fun _ _ _ ↦ zero_le_one)]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [hki i, sumOrSup_def]
      cases α i
      · simp only [Bool.false_eq_true, ↓reduceIte,
          dite_eq_left_of_eq_true (eq_true (Finset.singleton_nonempty (k i))),
          Finset.sup'_singleton]
      · simp
    rw [dyadicBlockVar_def]
    exact le_antisymm (Finset.sup'_le _ _ fun α _ ↦ (hiter α).le)
      ((hiter (fun _ ↦ false)).ge.trans (Finset.le_sup' (f := fun α ↦ iterSumOrSup α
        (fun i ↦ dyadicBlock 1 (k i)) (fun ν ↦ ‖mixedFwdDiff α (counterexampleSymbol d) ν‖))
        (Finset.mem_univ (fun _ ↦ false))))
  refine le_antisymm (Finset.sup'_le hne _ fun k hk ↦ (hblk k hk).le) ?_
  rcases hne with ⟨k₀, hk₀⟩
  exact (hblk k₀ hk₀).ge.trans (Finset.le_sup' (dyadicBlockVar d 1 (counterexampleSymbol d)) hk₀)

theorem dyadicLocalVar_counterexampleSymbol_eq_one (d : ℕ) :
    dyadicLocalVar d 1 (counterexampleSymbol d) = 1 := by
  refine le_antisymm ((dyadicLocalVar_le_dyadicVar d 1 _).trans_eq
    (dyadicVar_counterexampleSymbol_eq_one d)) ?_
  have h1 := norm_le_dyadicLocalVar (L := 1) (counterexampleSymbol d) (ν := (0 : Fin d → ℤ))
    (fun _ ↦ by simp [symmInterval_def])
  have h0 : ‖counterexampleSymbol d 0‖ = 1 := by
    rw [counterexampleSymbol_def, norm_prod]
    exact Finset.prod_eq_one fun _ _ ↦ by simp
  rw [h0] at h1
  exact h1

/-! ### 3. Tensor-Product Action of the Multiplier on `Fin d → ZMod (2 * 1)` -/

/-- Explicit $1$-dimensional convolution operator corresponding to `counterexampleSymbol1D` on
`ZMod (2 * 1)`: $T_1 u(x) = t_0 u(x) + t_1 u(x + 1)$. -/
noncomputable def counterexampleOp1D (u : ZMod (2 * 1) → ℂ) (x : ZMod (2 * 1)) : ℂ :=
  counterexampleCoeff0 * u x + counterexampleCoeff1 * u (x + 1)

theorem counterexampleOp1D_def (u : ZMod (2 * 1) → ℂ) (x : ZMod (2 * 1)) :
    counterexampleOp1D u x = counterexampleCoeff0 * u x + counterexampleCoeff1 * u (x + 1) := by
  rfl

private lemma stdAddChar_two_zero : stdAddChar (N := 2 * 1) 0 = 1 := by
  simp

private lemma stdAddChar_two_one : stdAddChar (N := 2 * 1) 1 = -1 := by
  simpa using stdAddChar_half_period (L := 2 * 1) (h := 1) rfl

private lemma sum_zmod_two (f : ZMod (2 * 1) → ℂ) :
    ∑ x : ZMod (2 * 1), f x = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod (2 * 1))) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide : (0 : ZMod (2 * 1)) ≠ 1)]

private lemma sum_zmod_two_real (f : ZMod (2 * 1) → ℝ) :
    ∑ x : ZMod (2 * 1), f x = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod (2 * 1))) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide : (0 : ZMod (2 * 1)) ≠ 1)]

private lemma dft_counterexampleOp1D (u : ZMod (2 * 1) → ℂ) (m : ZMod (2 * 1)) :
    ∑ s : ZMod (2 * 1), stdAddChar (-(m * s)) * counterexampleOp1D u s =
      counterexampleSymbol1D (symmRep 1 m) *
        ∑ s : ZMod (2 * 1), stdAddChar (-(m * s)) * u s := by
  rw [sum_zmod_two, sum_zmod_two]
  have hcases : ∀ x : ZMod (2 * 1), x = 0 ∨ x = 1 := by decide
  rcases hcases m with rfl | rfl
  · have hrep : symmRep 1 (0 : ZMod (2 * 1)) = 0 := by rw [symmRep_def]; norm_num
    have h11 : (1 : ZMod (2 * 1)) + 1 = 0 := by decide
    rw [hrep, counterexampleSymbol1D_zero, one_mul]
    simp only [zero_mul, neg_zero, stdAddChar_two_zero, one_mul, counterexampleOp1D_def,
      zero_add, h11, counterexampleCoeff0_def, counterexampleCoeff1_def]
    ring
  · have hrep : symmRep 1 (1 : ZMod (2 * 1)) = 1 := by
      rw [symmRep_def]
      have hv : (1 : ZMod (2 * 1)).val = 1 := by decide
      simp [hv]
    have hneg1 : -(1 : ZMod (2 * 1)) = 1 := by decide
    have h11 : (1 : ZMod (2 * 1)) + 1 = 0 := by decide
    rw [hrep, counterexampleSymbol1D_one]
    simp only [mul_zero, neg_zero, mul_one, hneg1, stdAddChar_two_zero, stdAddChar_two_one,
      one_mul, neg_one_mul, counterexampleOp1D_def, zero_add, h11, counterexampleCoeff0_def,
      counterexampleCoeff1_def]
    ring

private lemma stdAddChar_sum {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι) (f : ι → ZMod N) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma piDFT_tensor_prod {N d : ℕ} [NeZero N] (f : Fin d → ZMod N → ℂ)
    (m : Fin d → ZMod N) :
    piDFT (fun x ↦ ∏ i : Fin d, f i (x i)) m =
      ∏ i : Fin d, ∑ s : ZMod N, stdAddChar (-(m i * s)) * f i s := by
  rw [piDFT_apply_stdAddChar]
  have hterm : ∀ x : Fin d → ZMod N,
      stdAddChar (-(m ⬝ᵥ x)) * ∏ i : Fin d, f i (x i) =
        ∏ i : Fin d, (stdAddChar (-(m i * x i)) * f i (x i)) := fun x ↦ by
    rw [dotProduct, ← Finset.sum_neg_distrib, stdAddChar_sum, Finset.prod_mul_distrib]
  simp_rw [hterm]
  exact (Fintype.prod_sum (fun i s ↦ stdAddChar (-(m i * s)) * f i s)).symm

/-- On a separable tensor-product signal $u(x) = \prod_i u_1(x_i)$, the multiplier
`counterexampleSymbol d` factors as $\prod_i (T_1 u_1)(x_i)$. -/
theorem piMultiplier_counterexampleSymbol_tensor (d : ℕ) (u₁ : ZMod (2 * 1) → ℂ) :
    piMultiplier (2 * 1) (aMod 1 (counterexampleSymbol d))
        (fun x : Fin d → ZMod (2 * 1) ↦ ∏ i : Fin d, u₁ (x i)) =
      fun x : Fin d → ZMod (2 * 1) ↦ ∏ i : Fin d, counterexampleOp1D u₁ (x i) := by
  have : NeZero (2 * 1) := ⟨by norm_num⟩
  have hinj : ∀ f g : (Fin d → ZMod (2 * 1)) → ℂ, piDFT f = piDFT g → f = g := fun f g h ↦ by
    have := congrArg piIDFT h; simpa only [piIDFT_piDFT] using this
  apply hinj; ext m
  rw [piDFT_piMultiplier, aMod_apply, counterexampleSymbol_def, piDFT_tensor_prod,
    piDFT_tensor_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (dft_counterexampleOp1D u₁ (m i)).symm

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_norm_tensor_rpow {d : ℕ} {p : ℝ} (v : ZMod (2 * 1) → ℂ) :
    ∑ x : Fin d → ZMod (2 * 1), ‖∏ i : Fin d, v (x i)‖ ^ p =
      (‖v 0‖ ^ p + ‖v 1‖ ^ p) ^ d := by
  have hterm : ∀ x : Fin d → ZMod (2 * 1),
      ‖∏ i : Fin d, v (x i)‖ ^ p = ∏ i : Fin d, ‖v (x i)‖ ^ p := fun x ↦ by
    rw [norm_prod, prod_rpow_nonneg Finset.univ _ p fun i _ ↦ norm_nonneg _]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin d) (s : ZMod (2 * 1)) ↦ ‖v s‖ ^ p)]
  simp only [sum_zmod_two_real, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma lp_norm_tensor {d : ℕ} {p : ℝ} (v : ZMod (2 * 1) → ℂ) :
    (∑ x : Fin d → ZMod (2 * 1), ‖∏ i : Fin d, v (x i)‖ ^ p) ^ (1 / p) =
      ((‖v 0‖ ^ p + ‖v 1‖ ^ p) ^ (1 / p)) ^ d := by
  rw [sum_norm_tensor_rpow]
  have hnn : 0 ≤ ‖v 0‖ ^ p + ‖v 1‖ ^ p :=
    add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, mul_comm (d : ℝ) (1 / p),
    Real.rpow_mul hnn, Real.rpow_natCast]

/-! ### 4. Exact `p = 2` Witness and Refutation for `p ≠ 2` -/

/-- Exact $p = 2$, $d = 1$, $L = 1$ non-vacuity witness achieving equality in
`ZMod.discrete_marcinkiewicz_multiplier_two`. -/
theorem counterexample_p2_exact :
    let u₁ : ZMod (2 * 1) → ℂ := fun x ↦ if x = 0 then 1 else 0
    let u : (Fin 1 → ZMod (2 * 1)) → ℂ := fun x ↦ u₁ (x 0)
    dyadicVar 1 1 (counterexampleSymbol 1) = 1 ∧
      (∑ x : Fin 1 → ZMod (2 * 1),
        ‖piMultiplier (2 * 1) (aMod 1 (counterexampleSymbol 1)) u x‖ ^ 2) ^ (1 / 2 : ℝ) =
      dyadicVar 1 1 (counterexampleSymbol 1) *
        (∑ x : Fin 1 → ZMod (2 * 1), ‖u x‖ ^ 2) ^ (1 / 2 : ℝ) := by
  refine ⟨dyadicVar_counterexampleSymbol_eq_one 1, ?_⟩
  set u₁ : ZMod (2 * 1) → ℂ := fun x ↦ if x = 0 then 1 else 0
  have hu_eq : (fun x : Fin 1 → ZMod (2 * 1) ↦ u₁ (x 0)) =
      fun x : Fin 1 → ZMod (2 * 1) ↦ ∏ i : Fin 1, u₁ (x i) := by ext x; simp
  have hT := piMultiplier_counterexampleSymbol_tensor 1 u₁
  rw [dyadicVar_counterexampleSymbol_eq_one 1, one_mul, hu_eq, hT]
  have hnorm_u : ∑ x : Fin 1 → ZMod (2 * 1), ‖∏ i : Fin 1, u₁ (x i)‖ ^ (2 : ℕ) = 1 := by
    have h := sum_norm_tensor_rpow (d := 1) (p := 2) u₁
    have hnorm0 : ‖u₁ 0‖ = 1 := by simp [u₁]
    have hnorm1 : ‖u₁ 1‖ = 0 := by simp [u₁, show (1 : ZMod (2 * 1)) ≠ 0 by decide]
    rw [hnorm0, hnorm1] at h
    norm_cast at h
    simpa using h
  have hTu0 : counterexampleOp1D u₁ 0 = counterexampleCoeff0 := by
    simp [counterexampleOp1D_def, u₁, show (1 : ZMod (2 * 1)) ≠ 0 by decide]
  have hTu1 : counterexampleOp1D u₁ 1 = counterexampleCoeff1 := by
    have h11 : (1 : ZMod (2 * 1)) + 1 = 0 := by decide
    simp [counterexampleOp1D_def, u₁, h11, show (1 : ZMod (2 * 1)) ≠ 0 by decide]
  have hnorm_Tu : ∑ x : Fin 1 → ZMod (2 * 1),
      ‖∏ i : Fin 1, counterexampleOp1D u₁ (x i)‖ ^ (2 : ℕ) = 1 := by
    have h := sum_norm_tensor_rpow (d := 1) (p := 2) (counterexampleOp1D u₁)
    rw [hTu0, hTu1, norm_counterexampleCoeff0, norm_counterexampleCoeff1] at h
    have hcalc : (Real.sqrt 3 / 2) ^ (2 : ℝ) + (1 / 2 : ℝ) ^ (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
        div_pow, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hcalc, one_pow] at h
    have hcast : ∀ x : Fin 1 → ZMod (2 * 1),
        ‖∏ i : Fin 1, counterexampleOp1D u₁ (x i)‖ ^ (2 : ℕ) =
        ‖∏ i : Fin 1, counterexampleOp1D u₁ (x i)‖ ^ (2 : ℝ) := fun _ ↦ by norm_cast
    simp_rw [hcast]
    exact h
  rw [hnorm_Tu, hnorm_u]

private lemma one_lt_coeff_rpow_sum {s : ℝ} (hs : s < 2) :
    1 < ‖counterexampleCoeff0‖ ^ s + ‖counterexampleCoeff1‖ ^ s := by
  rw [norm_counterexampleCoeff0, norm_counterexampleCoeff1]
  have h0_pos : 0 < Real.sqrt 3 / 2 := by positivity
  have h0_lt : Real.sqrt 3 / 2 < 1 := by
    have hsq : Real.sqrt 3 < 2 := by
      rw [← sqrt_four]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have h1_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have h1_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have ht0 : (Real.sqrt 3 / 2) ^ (2 : ℝ) < (Real.sqrt 3 / 2) ^ s :=
    Real.rpow_lt_rpow_of_exponent_gt h0_pos h0_lt hs
  have ht1 : (1 / 2 : ℝ) ^ (2 : ℝ) < (1 / 2 : ℝ) ^ s :=
    Real.rpow_lt_rpow_of_exponent_gt h1_pos h1_lt hs
  have hsum2 : (Real.sqrt 3 / 2) ^ (2 : ℝ) + (1 / 2 : ℝ) ^ (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
      div_pow, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

private lemma exists_nat_pow_gt {r : ℝ} (hr : 1 < r) (M : ℝ) : ∃ d : ℕ, M < r ^ d := by
  have hε : 0 < r - 1 := sub_pos.mpr hr
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (r - 1) ≤ r ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hnn : 0 ≤ (n : ℝ) * (r - 1) := mul_nonneg (Nat.cast_nonneg n) hε.le
      have hstep : (1 + (n : ℝ) * (r - 1)) * r ≤ r ^ n * r :=
        mul_le_mul_of_nonneg_right ih (zero_le_one.trans hr.le)
      have hlin : 1 + ((n + 1 : ℕ) : ℝ) * (r - 1) ≤ (1 + (n : ℝ) * (r - 1)) * r := by
        push_cast; nlinarith
      exact hlin.trans hstep
  obtain ⟨n, hn⟩ := exists_nat_gt ((max M 0) / (r - 1))
  refine ⟨n, ?_⟩
  have hmul : max M 0 < (n : ℝ) * (r - 1) := (div_lt_iff₀ hε).mp hn
  exact (le_max_left M 0).trans_lt (by linarith [hbern n])

/-- **Refutation of dimension-independent Marcinkiewicz bounds for $p \ne 2$**:
for every $p > 1$ with $p \ne 2$ and every constant $C \in \mathbb{R}$, there exist $d \ge 1$,
a $2$-periodic symbol $a : (\mathrm{Fin}\, d \to \mathbb{Z}) \to \mathbb{C}$ with
$\mathrm{dyadicVar}(d, 1, a) = 1$, and a signal $u : (\mathrm{Fin}\, d \to \mathrm{ZMod}(2)) \to
\mathbb{C}$ such that $\|T_a u\|_{\ell^p} > C \|u\|_{\ell^p}$. -/
theorem not_dimIndependent_marcinkiewicz {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) (C : ℝ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ (a : (Fin d → ℤ) → ℂ) (u : (Fin d → ZMod (2 * 1)) → ℂ),
      IsPeriodic2L 1 a ∧ dyadicVar d 1 a = 1 ∧
      C * (∑ x : Fin d → ZMod (2 * 1), ‖u x‖ ^ p) ^ (1 / p) <
        (∑ x : Fin d → ZMod (2 * 1),
          ‖piMultiplier (2 * 1) (aMod 1 a) u x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hex1D : ∃ (u₁ : ZMod (2 * 1) → ℂ) (r : ℝ),
      1 < r ∧ 0 < (‖u₁ 0‖ ^ p + ‖u₁ 1‖ ^ p) ^ (1 / p) ∧
      r * (‖u₁ 0‖ ^ p + ‖u₁ 1‖ ^ p) ^ (1 / p) ≤
        (‖counterexampleOp1D u₁ 0‖ ^ p + ‖counterexampleOp1D u₁ 1‖ ^ p) ^ (1 / p) := by
    rcases lt_or_gt_of_ne hp2 with hlt | hgt
    · -- Case 1 < p < 2: test on u₁ = (1, 0)
      let u₁ : ZMod (2 * 1) → ℂ := fun x ↦ if x = 0 then 1 else 0
      set S : ℝ := ‖counterexampleCoeff0‖ ^ p + ‖counterexampleCoeff1‖ ^ p
      have hS_gt : 1 < S := one_lt_coeff_rpow_sum hlt
      refine ⟨u₁, S ^ (1 / p), Real.one_lt_rpow hS_gt (one_div_pos.mpr hp0), ?_, ?_⟩
      · have h0 : ‖u₁ 0‖ = 1 := by simp [u₁]
        have h1 : ‖u₁ 1‖ = 0 := by simp [u₁, show (1 : ZMod (2 * 1)) ≠ 0 by decide]
        rw [h0, h1, Real.one_rpow, Real.zero_rpow hp0.ne', add_zero, Real.one_rpow]
        exact zero_lt_one
      · have h0 : ‖u₁ 0‖ = 1 := by simp [u₁]
        have h1 : ‖u₁ 1‖ = 0 := by simp [u₁, show (1 : ZMod (2 * 1)) ≠ 0 by decide]
        have hTu0 : counterexampleOp1D u₁ 0 = counterexampleCoeff0 := by
          simp [counterexampleOp1D_def, u₁, show (1 : ZMod (2 * 1)) ≠ 0 by decide]
        have hTu1 : counterexampleOp1D u₁ 1 = counterexampleCoeff1 := by
          have h11 : (1 : ZMod (2 * 1)) + 1 = 0 := by decide
          simp [counterexampleOp1D_def, u₁, h11, show (1 : ZMod (2 * 1)) ≠ 0 by decide]
        rw [h0, h1, Real.one_rpow, Real.zero_rpow hp0.ne', add_zero, Real.one_rpow, mul_one,
          hTu0, hTu1]
    · -- Case 2 < p: dual-aligned vector v₁(j) = ‖t_j‖^(q - 2) * star t_j with q = p / (p - 1)
      set q : ℝ := p / (p - 1)
      have hp1 : 0 < p - 1 := by linarith
      have hq_pos : 0 < q := div_pos hp0 hp1
      have hq_lt2 : q < 2 := by rw [div_lt_iff₀ hp1]; linarith
      have hpq : p * (q - 1) = q := by
        have hne : p - 1 ≠ 0 := hp1.ne'
        dsimp only [q]; field_simp; ring
      let t₀ : ℂ := counterexampleCoeff0
      let t₁ : ℂ := counterexampleCoeff1
      have ht0_pos : 0 < ‖t₀‖ := by rw [norm_counterexampleCoeff0]; positivity
      have ht1_pos : 0 < ‖t₁‖ := by rw [norm_counterexampleCoeff1]; norm_num
      let v₁ : ZMod (2 * 1) → ℂ := fun x ↦
        if x = 0 then ((‖t₀‖ ^ (q - 2) : ℝ) : ℂ) * star t₀
        else ((‖t₁‖ ^ (q - 2) : ℝ) : ℂ) * star t₁
      set S : ℝ := ‖t₀‖ ^ q + ‖t₁‖ ^ q
      have hS_gt : 1 < S := one_lt_coeff_rpow_sum hq_lt2
      have hS_pos : 0 < S := zero_lt_one.trans hS_gt
      have hv0 : ‖v₁ 0‖ ^ p = ‖t₀‖ ^ q := by
        have hv : v₁ 0 = ((‖t₀‖ ^ (q - 2) : ℝ) : ℂ) * star t₀ := by simp [v₁]
        rw [hv, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg ht0_pos.le _), norm_star]
        have hm : ‖t₀‖ ^ (q - 2) * ‖t₀‖ = ‖t₀‖ ^ (q - 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one ‖t₀‖]
          rw [← Real.rpow_add ht0_pos]; congr 1; ring
        rw [hm, ← Real.rpow_mul ht0_pos.le, mul_comm (q - 1) p, hpq]
      have hv1 : ‖v₁ 1‖ ^ p = ‖t₁‖ ^ q := by
        have hv : v₁ 1 = ((‖t₁‖ ^ (q - 2) : ℝ) : ℂ) * star t₁ := by
          simp [v₁, show (1 : ZMod (2 * 1)) ≠ 0 by decide]
        rw [hv, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg ht1_pos.le _), norm_star]
        have hm : ‖t₁‖ ^ (q - 2) * ‖t₁‖ = ‖t₁‖ ^ (q - 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one ‖t₁‖]
          rw [← Real.rpow_add ht1_pos]; congr 1; ring
        rw [hm, ← Real.rpow_mul ht1_pos.le, mul_comm (q - 1) p, hpq]
      have hTv0 : counterexampleOp1D v₁ 0 = (S : ℂ) := by
        have h1ne0 : (1 : ZMod (2 * 1)) ≠ 0 := by decide
        simp only [counterexampleOp1D_def, zero_add, v₁, ↓reduceIte, h1ne0]
        have hmul_star : ∀ z : ℂ, 0 < ‖z‖ →
            z * (((‖z‖ ^ (q - 2) : ℝ) : ℂ) * star z) = ((‖z‖ ^ q : ℝ) : ℂ) := fun z hz ↦ by
          have hz_sq : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
            change z * (starRingEnd ℂ) z = _
            rw [Complex.mul_conj', Complex.ofReal_pow]
          calc z * (((‖z‖ ^ (q - 2) : ℝ) : ℂ) * star z)
            _ = ((‖z‖ ^ (q - 2) : ℝ) : ℂ) * (z * star z) := by ring
            _ = ((‖z‖ ^ (q - 2) * ‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hz_sq]; push_cast; rfl
            _ = ((‖z‖ ^ q : ℝ) : ℂ) := by
                congr 1
                rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hz]
                congr 1; ring
        rw [hmul_star t₀ ht0_pos, hmul_star t₁ ht1_pos, ← Complex.ofReal_add]
      refine ⟨v₁, S ^ (1 / q), Real.one_lt_rpow hS_gt (one_div_pos.mpr hq_pos), ?_, ?_⟩
      · rw [hv0, hv1]; exact Real.rpow_pos_of_pos hS_pos _
      · rw [hv0, hv1]
        have hprod : S ^ (1 / q) * S ^ (1 / p) = S := by
          rw [← Real.rpow_add hS_pos]
          have hexp : 1 / q + 1 / p = 1 := by
            have hne : p ≠ 0 := hp0.ne'
            have hne1 : p - 1 ≠ 0 := hp1.ne'
            dsimp only [q]; field_simp; ring
          rw [hexp, Real.rpow_one]
        rw [hprod]
        have hnorm0 : ‖counterexampleOp1D v₁ 0‖ = S := by
          rw [hTv0, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
        have hle_sum : S ^ p ≤
            ‖counterexampleOp1D v₁ 0‖ ^ p + ‖counterexampleOp1D v₁ 1‖ ^ p := by
          rw [hnorm0]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
        calc S = (S ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
          _ ≤ (‖counterexampleOp1D v₁ 0‖ ^ p + ‖counterexampleOp1D v₁ 1‖ ^ p) ^ (1 / p) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hS_pos.le _) hle_sum (one_div_nonneg.mpr hp0.le)
  rcases hex1D with ⟨u₁, r, hr, hu_pos, hratio⟩
  obtain ⟨d₀, hd₀⟩ := exists_nat_pow_gt hr (max C 0)
  let d : ℕ := max d₀ 1
  have hd1 : 1 ≤ d := le_max_right d₀ 1
  have hpow_gt : C < r ^ d := by
    have h1 : r ^ d₀ ≤ r ^ d := pow_le_pow_right₀ hr.le (le_max_left d₀ 1)
    exact (le_max_left C 0).trans_lt (hd₀.trans_le h1)
  refine ⟨d, hd1, counterexampleSymbol d,
    fun x : Fin d → ZMod (2 * 1) ↦ ∏ i : Fin d, u₁ (x i),
    isPeriodic2L_counterexampleSymbol d, dyadicVar_counterexampleSymbol_eq_one d, ?_⟩
  rw [piMultiplier_counterexampleSymbol_tensor, lp_norm_tensor, lp_norm_tensor]
  have hpow_pos : 0 < ((‖u₁ 0‖ ^ p + ‖u₁ 1‖ ^ p) ^ (1 / p)) ^ d := pow_pos hu_pos d
  calc C * ((‖u₁ 0‖ ^ p + ‖u₁ 1‖ ^ p) ^ (1 / p)) ^ d
    _ < r ^ d * ((‖u₁ 0‖ ^ p + ‖u₁ 1‖ ^ p) ^ (1 / p)) ^ d :=
        mul_lt_mul_of_pos_right hpow_gt hpow_pos
    _ = (r * (‖u₁ 0‖ ^ p + ‖u₁ 1‖ ^ p) ^ (1 / p)) ^ d := (mul_pow _ _ _).symm
    _ ≤ ((‖counterexampleOp1D u₁ 0‖ ^ p + ‖counterexampleOp1D u₁ 1‖ ^ p) ^ (1 / p)) ^ d :=
        pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hr.le) hu_pos.le) hratio d

end Counterexample

end ZMod
