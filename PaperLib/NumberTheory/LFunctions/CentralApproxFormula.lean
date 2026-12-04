module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization

/-!
# Central-Point Approximate Functional Equation for Primitive Dirichlet $L$-Functions

For any modulus $N \ge 1$ and any nonprincipal primitive Dirichlet character $\chi$ modulo $N$,
this module proves the exact central-point approximate functional equation at $s = 1 / 2$ for both
even and odd parities, together with Gaussian and degree-$10$ polynomial decay for the smooth
incomplete-gamma weight functions and an explicit $O(1 / N)$ truncation bound at $Y \ge N^{3 / 4}$.

The proof proceeds directly from the Mellin-transform representation of `completedLFunction` via
Jacobi theta kernels (`HurwitzZeta.evenKernel`, `HurwitzZeta.oddKernel`), Gauss-sum modularity of
the associated Dirichlet theta series, splitting the Mellin integral at $t = 1$, and termwise
integration over $(1, \infty)$.

## Main declarations

* `DirichletCharacter.centralAFEWeightEven`, `DirichletCharacter.centralAFEWeightOdd`,
  `DirichletCharacter.centralAFEWeight`: smooth incomplete-gamma weights with `_def`, parity,
  zero/negation, nonnegativity, unit upper bound, and decay APIs
  (`centralAFEWeightEven_le_exp_of_one_le`, `centralAFEWeightOdd_le_exp_of_one_le`,
  `exists_centralAFEWeight_le_mul_exp`, `exists_centralAFEWeight_le_mul_rpow_neg_ten`).
* `DirichletCharacter.IsPrimitive.hasSum_LFunction_half`,
  `DirichletCharacter.IsPrimitive.LFunction_half_eq_tsum`,
  `DirichletCharacter.IsPrimitive.LFunction_half_eq_rootNumber_mul_conj`: exact central-point
  approximate functional equation and central conjugate symmetry at $s = 1 / 2$ for every
  nonprincipal primitive Dirichlet character.
* `DirichletCharacter.IsPrimitive.exists_norm_LFunction_half_sub_sum_Icc_le`: uniform $O(1 / N)$
  truncation error for partial sums of length $\lfloor Y \rfloor$ with $Y \ge N^{3 / 4}$.
* `DirichletCharacter.exists_primitive_mod_three_odd_centralAFE`,
  `DirichletCharacter.exists_primitive_mod_five_even_centralAFE`: concrete odd ($N = 3$) and even
  ($N = 5$) primitive character witnesses establishing non-vacuity and weight bounds.
-/

public section

open Complex MeasureTheory Set Real Filter
open scoped BigOperators

namespace DirichletCharacter

/-! ### Smooth incomplete-gamma weights -/

section Weights

private lemma integrableOn_rpow_mul_exp_neg_Ioi {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) (Ioi c) :=
  (by simpa [mul_comm] using Real.GammaIntegral_convergent ha :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) (Ioi 0)).mono_set (Ioi_subset_Ioi hc)

private lemma gammaTail_zero {a : ℝ} (ha : 0 < a) :
    (Real.Gamma a)⁻¹ * ∫ u in Ioi ((0 : ℝ) ^ 2), u ^ (a - 1) * Real.exp (-u) = 1 := by
  have hΓ : Real.Gamma a = ∫ u in Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-u) := by
    rw [Real.Gamma_eq_integral ha]; congr 1 with u; ring
  rw [zero_pow two_ne_zero, ← hΓ, inv_mul_cancel₀ (Real.Gamma_pos_of_pos ha).ne']

private lemma gammaTail_nonneg {a : ℝ} (ha : 0 < a) (y : ℝ) :
    0 ≤ (Real.Gamma a)⁻¹ * ∫ u in Ioi (y ^ 2), u ^ (a - 1) * Real.exp (-u) :=
  mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos ha).le) <|
    setIntegral_nonneg measurableSet_Ioi fun _ hu ↦
      mul_nonneg (rpow_nonneg ((sq_nonneg y).trans hu.le) _) (Real.exp_pos _).le

private lemma gammaTail_le_one {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (Real.Gamma a)⁻¹ * ∫ u in Ioi (y ^ 2), u ^ (a - 1) * Real.exp (-u) ≤ 1 := by
  have hle : ∫ u in Ioi (y ^ 2), u ^ (a - 1) * Real.exp (-u) ≤ Real.Gamma a := by
    rw [Real.Gamma_eq_integral ha, show (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) =
      fun u ↦ Real.exp (-u) * u ^ (a - 1) from funext fun _ ↦ mul_comm _ _]
    exact setIntegral_mono_set (Real.GammaIntegral_convergent ha)
      ((ae_restrict_iff' measurableSet_Ioi).mpr <| Eventually.of_forall fun _ hu ↦
        mul_nonneg (Real.exp_pos _).le (rpow_nonneg hu.le _))
      (Eventually.of_forall (Ioi_subset_Ioi (sq_nonneg y)))
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Real.Gamma_pos_of_pos ha).le)).trans_eq
    (inv_mul_cancel₀ (Real.Gamma_pos_of_pos ha).ne')

private lemma gammaTail_le_exp_of_one_le {a y : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hy : 1 ≤ y) :
    (Real.Gamma a)⁻¹ * ∫ u in Ioi (y ^ 2), u ^ (a - 1) * Real.exp (-u) ≤
      (Real.Gamma a)⁻¹ * Real.exp (-(y ^ 2)) := by
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have hint := setIntegral_mono_on (integrableOn_rpow_mul_exp_neg_Ioi ha (sq_nonneg y))
    (integrableOn_exp_neg_Ioi (y ^ 2)) measurableSet_Ioi fun u hu ↦ by
      nlinarith [rpow_le_one_of_one_le_of_nonpos (hy2.trans hu.le) (by linarith : a - 1 ≤ 0),
        Real.exp_pos (-u)]
  rw [integral_exp_neg_Ioi] at hint
  exact mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (Real.Gamma_pos_of_pos ha).le)

private lemma gammaTail_le_mul_exp {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (y : ℝ) :
    (Real.Gamma a)⁻¹ * ∫ u in Ioi (y ^ 2), u ^ (a - 1) * Real.exp (-u) ≤
      max (Real.exp 1) (Real.Gamma a)⁻¹ * Real.exp (-(y ^ 2)) := by
  by_cases h : 1 ≤ |y|
  · exact (sq_abs y ▸ gammaTail_le_exp_of_one_le ha ha1 h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · have hy2 : y ^ 2 ≤ 1 := by
      simpa [sq_abs] using (show |y| ^ 2 ≤ 1 ^ 2 by nlinarith [abs_nonneg y, not_le.mp h])
    exact (gammaTail_le_one ha y).trans <|
      (show 1 ≤ Real.exp 1 * Real.exp (-(y ^ 2)) by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- Smooth incomplete-gamma weight for even Dirichlet characters in the central-point approximate
functional equation: $\Gamma(1/4)^{-1} \int_{y^2}^{\infty} u^{-3/4} e^{-u}\,du$. -/
noncomputable def centralAFEWeightEven (y : ℝ) : ℝ :=
  (Real.Gamma (1 / 4))⁻¹ * ∫ u in Ioi (y ^ 2), u ^ (-(3 / 4 : ℝ)) * Real.exp (-u)

/-- Definitional unfolding of `centralAFEWeightEven`. -/
theorem centralAFEWeightEven_def (y : ℝ) : centralAFEWeightEven y =
    (Real.Gamma (1 / 4))⁻¹ * ∫ u in Ioi (y ^ 2), u ^ (-(3 / 4 : ℝ)) * Real.exp (-u) := (rfl)

/-- Smooth incomplete-gamma weight for odd Dirichlet characters in the central-point approximate
functional equation: $\Gamma(3/4)^{-1} \int_{y^2}^{\infty} u^{-1/4} e^{-u}\,du$. -/
noncomputable def centralAFEWeightOdd (y : ℝ) : ℝ :=
  (Real.Gamma (3 / 4))⁻¹ * ∫ u in Ioi (y ^ 2), u ^ (-(1 / 4 : ℝ)) * Real.exp (-u)

/-- Definitional unfolding of `centralAFEWeightOdd`. -/
theorem centralAFEWeightOdd_def (y : ℝ) : centralAFEWeightOdd y =
    (Real.Gamma (3 / 4))⁻¹ * ∫ u in Ioi (y ^ 2), u ^ (-(1 / 4 : ℝ)) * Real.exp (-u) := (rfl)

/-- Parity-adapted smooth incomplete-gamma weight for a complex Dirichlet character `χ`:
`centralAFEWeightEven y` when `χ` is even and `centralAFEWeightOdd y` when `χ` is odd. -/
noncomputable def centralAFEWeight {N : ℕ} (χ : DirichletCharacter ℂ N) (y : ℝ) : ℝ := by
  classical exact if χ.Even then centralAFEWeightEven y else centralAFEWeightOdd y

/-- Definitional unfolding of `centralAFEWeight`. -/
theorem centralAFEWeight_def {N : ℕ} (χ : DirichletCharacter ℂ N) (y : ℝ) : centralAFEWeight χ y =
    by classical exact if χ.Even then centralAFEWeightEven y else centralAFEWeightOdd y := (rfl)

private lemma centralAFEWeightEven_eq_tail (y : ℝ) : centralAFEWeightEven y =
    (Real.Gamma (1 / 4))⁻¹ * ∫ u in Ioi (y ^ 2), u ^ ((1 / 4 : ℝ) - 1) * Real.exp (-u) := by
  rw [centralAFEWeightEven_def, show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num]

private lemma centralAFEWeightOdd_eq_tail (y : ℝ) : centralAFEWeightOdd y =
    (Real.Gamma (3 / 4))⁻¹ * ∫ u in Ioi (y ^ 2), u ^ ((3 / 4 : ℝ) - 1) * Real.exp (-u) := by
  rw [centralAFEWeightOdd_def, show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num]

@[simp, grind =] theorem centralAFEWeight_of_even {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hχ : χ.Even) (y : ℝ) : centralAFEWeight χ y = centralAFEWeightEven y := by
  classical simp [centralAFEWeight_def, hχ]

@[simp, grind =] theorem centralAFEWeight_of_odd {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hχ : χ.Odd) (y : ℝ) : centralAFEWeight χ y = centralAFEWeightOdd y := by
  classical simp [centralAFEWeight_def, hχ.not_even]

@[simp, grind =] theorem centralAFEWeight_inv {N : ℕ} (χ : DirichletCharacter ℂ N) (y : ℝ) :
    centralAFEWeight χ⁻¹ y = centralAFEWeight χ y := by
  classical simp [centralAFEWeight_def, even_inv_iff]

/-- `centralAFEWeightEven 0 = 1`. -/
@[simp, grind =] theorem centralAFEWeightEven_zero : centralAFEWeightEven 0 = 1 :=
  centralAFEWeightEven_eq_tail 0 ▸ gammaTail_zero (a := 1 / 4) (by norm_num)

/-- `centralAFEWeightOdd 0 = 1`. -/
@[simp, grind =] theorem centralAFEWeightOdd_zero : centralAFEWeightOdd 0 = 1 :=
  centralAFEWeightOdd_eq_tail 0 ▸ gammaTail_zero (a := 3 / 4) (by norm_num)

/-- `centralAFEWeight χ 0 = 1` for every Dirichlet character `χ`. -/
@[simp, grind =] theorem centralAFEWeight_zero {N : ℕ} (χ : DirichletCharacter ℂ N) :
    centralAFEWeight χ 0 = 1 := by rcases χ.even_or_odd with h | h <;> simp [h]

@[simp] theorem centralAFEWeightEven_neg (y : ℝ) :
    centralAFEWeightEven (-y) = centralAFEWeightEven y := by
  simp only [centralAFEWeightEven_def, neg_sq]

@[simp] theorem centralAFEWeightOdd_neg (y : ℝ) :
    centralAFEWeightOdd (-y) = centralAFEWeightOdd y := by
  simp only [centralAFEWeightOdd_def, neg_sq]

@[simp] theorem centralAFEWeight_neg {N : ℕ} (χ : DirichletCharacter ℂ N) (y : ℝ) :
    centralAFEWeight χ (-y) = centralAFEWeight χ y := by
  rcases χ.even_or_odd with h | h <;> simp [h]

/-- `centralAFEWeightEven y` is nonnegative for every real `y`. -/
theorem centralAFEWeightEven_nonneg (y : ℝ) : 0 ≤ centralAFEWeightEven y :=
  centralAFEWeightEven_eq_tail y ▸ gammaTail_nonneg (a := 1 / 4) (by norm_num) y

/-- `centralAFEWeightOdd y` is nonnegative for every real `y`. -/
theorem centralAFEWeightOdd_nonneg (y : ℝ) : 0 ≤ centralAFEWeightOdd y :=
  centralAFEWeightOdd_eq_tail y ▸ gammaTail_nonneg (a := 3 / 4) (by norm_num) y

/-- `centralAFEWeight χ y` is nonnegative for every Dirichlet character `χ` and real `y`. -/
theorem centralAFEWeight_nonneg {N : ℕ} (χ : DirichletCharacter ℂ N) (y : ℝ) :
    0 ≤ centralAFEWeight χ y :=
  χ.even_or_odd.elim (fun h ↦ (centralAFEWeight_of_even h y).symm ▸ centralAFEWeightEven_nonneg y)
    (fun h ↦ (centralAFEWeight_of_odd h y).symm ▸ centralAFEWeightOdd_nonneg y)

/-- `centralAFEWeightEven y` is at most `1` for every real `y`. -/
theorem centralAFEWeightEven_le_one (y : ℝ) : centralAFEWeightEven y ≤ 1 :=
  centralAFEWeightEven_eq_tail y ▸ gammaTail_le_one (a := 1 / 4) (by norm_num) y

/-- `centralAFEWeightOdd y` is at most `1` for every real `y`. -/
theorem centralAFEWeightOdd_le_one (y : ℝ) : centralAFEWeightOdd y ≤ 1 :=
  centralAFEWeightOdd_eq_tail y ▸ gammaTail_le_one (a := 3 / 4) (by norm_num) y

/-- `centralAFEWeight χ y` is at most `1` for every Dirichlet character `χ` and real `y`. -/
theorem centralAFEWeight_le_one {N : ℕ} (χ : DirichletCharacter ℂ N) (y : ℝ) :
    centralAFEWeight χ y ≤ 1 :=
  χ.even_or_odd.elim (fun h ↦ (centralAFEWeight_of_even h y).symm ▸ centralAFEWeightEven_le_one y)
    (fun h ↦ (centralAFEWeight_of_odd h y).symm ▸ centralAFEWeightOdd_le_one y)

/-- Exponential tail decay of `centralAFEWeightEven` for `1 ≤ y`. -/
theorem centralAFEWeightEven_le_exp_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    centralAFEWeightEven y ≤ (Real.Gamma (1 / 4))⁻¹ * Real.exp (-(y ^ 2)) :=
  centralAFEWeightEven_eq_tail y ▸ gammaTail_le_exp_of_one_le (by norm_num) (by norm_num) hy

/-- Exponential tail decay of `centralAFEWeightOdd` for `1 ≤ y`. -/
theorem centralAFEWeightOdd_le_exp_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    centralAFEWeightOdd y ≤ (Real.Gamma (3 / 4))⁻¹ * Real.exp (-(y ^ 2)) :=
  centralAFEWeightOdd_eq_tail y ▸ gammaTail_le_exp_of_one_le (by norm_num) (by norm_num) hy

/-- Uniform Gaussian decay of `centralAFEWeight χ y` across all moduli, characters, and real
arguments. -/
theorem exists_centralAFEWeight_le_mul_exp :
    ∃ C > 0, ∀ {N : ℕ} (χ : DirichletCharacter ℂ N) (y : ℝ),
      centralAFEWeight χ y ≤ C * Real.exp (-(y ^ 2)) := by
  refine ⟨max (Real.exp 1) (max (Real.Gamma (1 / 4))⁻¹ (Real.Gamma (3 / 4))⁻¹),
    lt_of_lt_of_le (Real.exp_pos 1) (le_max_left _ _), fun {N} χ y ↦ ?_⟩
  rcases χ.even_or_odd with h | h
  · rw [centralAFEWeight_of_even h, centralAFEWeightEven_eq_tail]
    exact (gammaTail_le_mul_exp (a := 1 / 4) (by norm_num) (by norm_num) y).trans <|
      mul_le_mul_of_nonneg_right (max_le (le_max_left _ _)
        ((le_max_left _ _).trans (le_max_right _ _))) (Real.exp_pos _).le
  · rw [centralAFEWeight_of_odd h, centralAFEWeightOdd_eq_tail]
    exact (gammaTail_le_mul_exp (a := 3 / 4) (by norm_num) (by norm_num) y).trans <|
      mul_le_mul_of_nonneg_right (max_le (le_max_left _ _)
        ((le_max_right _ _).trans (le_max_right _ _))) (Real.exp_pos _).le

/-- Uniform degree-10 polynomial decay of `centralAFEWeight χ y` for all `0 < y`. -/
theorem exists_centralAFEWeight_le_mul_rpow_neg_ten :
    ∃ C > 0, ∀ {N : ℕ} (χ : DirichletCharacter ℂ N) (y : ℝ), 0 < y →
      centralAFEWeight χ y ≤ C * y ^ (-(10 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_centralAFEWeight_le_mul_exp
  refine ⟨120 * C₀, by positivity, fun {N} χ y hy ↦ ?_⟩
  have hy10 : y ^ (10 : ℝ) / 120 ≤ Real.exp (y ^ 2) := by
    have hexp := (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (by decide : 5 < 6))).trans (Real.sum_le_exp_of_nonneg (sq_nonneg y) 6)
    rwa [← pow_mul, ← rpow_natCast, show ((2 * 5 : ℕ) : ℝ) = (10 : ℝ) by norm_num,
      show (Nat.factorial 5 : ℝ) = 120 by norm_num [Nat.factorial]] at hexp
  have hexp_neg : Real.exp (-(y ^ 2)) ≤ 120 * y ^ (-(10 : ℝ)) := by
    rw [Real.exp_neg, rpow_neg hy.le]
    have hinv := inv_anti₀ (div_pos (rpow_pos_of_pos hy 10) (by norm_num : (0 : ℝ) < 120)) hy10
    rwa [inv_div, div_eq_mul_inv] at hinv
  exact (hbound χ y).trans <| (mul_le_mul_of_nonneg_left hexp_neg hC₀.le).trans_eq (by ring)

end Weights

/-! ### Mellin, Fourier, and theta-series infrastructure -/

section ThetaAux

private def zmodProdIntEquiv (N : ℕ) [NeZero N] : ZMod N × ℤ ≃ ℤ where
  toFun p := (N : ℤ) * p.2 + (p.1.val : ℤ)
  invFun k := ((k : ZMod N), k / (N : ℤ))
  left_inv := by
    rintro ⟨j, m⟩
    have hN : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (NeZero.pos N)
    dsimp only; ext
    · simp
    · rw [mul_comm (N : ℤ) m, Int.mul_add_ediv_right _ _ hN.ne',
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (ZMod.val_lt j)), add_zero]
  right_inv k := by dsimp only; rw [ZMod.val_intCast, Int.mul_ediv_add_emod]

private lemma hasSum_int_of_zmod {N : ℕ} [NeZero N] {f : ℤ → ℂ} {g : ZMod N → ℂ}
    (h : ∀ j : ZMod N, HasSum (fun m : ℤ ↦ f ((N : ℤ) * m + (j.val : ℤ))) (g j)) :
    HasSum f (∑ j : ZMod N, g j) := by
  classical
  have hsingle (j : ZMod N) :
      HasSum (fun p : ZMod N × ℤ ↦ if p.1 = j then f ((N : ℤ) * p.2 + (p.1.val : ℤ)) else 0)
        (g j) := by
    have hinj : Function.Injective (fun m : ℤ ↦ (j, m)) := fun _ _ hm ↦ (Prod.mk.inj hm).2
    exact (hinj.hasSum_iff (f := fun p : ZMod N × ℤ ↦
      if p.1 = j then f ((N : ℤ) * p.2 + (p.1.val : ℤ)) else 0) fun p hp ↦ by
        simp [show p.1 ≠ j from fun h1 ↦ hp ⟨p.2, Prod.ext h1.symm rfl⟩]).mp
      (by simpa [Function.comp_def] using h j)
  exact (zmodProdIntEquiv N).hasSum_iff.mp <| (hasSum_sum (s := Finset.univ) fun j _ ↦
    hsingle j).congr_fun fun _ ↦ by
      rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]; rfl

private lemma hasMellin_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, MellinConvergent (f i) z) :
    HasMellin (fun x ↦ ∑ i ∈ s, f i x) z (∑ i ∈ s, mellin (f i) z) :=
  ⟨by rw [MellinConvergent, show (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • ∑ i ∈ s, f i t) =
        fun t : ℝ ↦ ∑ i ∈ s, (t : ℂ) ^ (z - 1) • f i t from funext fun _ ↦ by simp [Finset.mul_sum]]
      exact integrable_finsetSum s fun i hi ↦ hf i hi,
    by simp_rw [mellin, smul_eq_mul, Finset.mul_sum]; exact integral_finsetSum s fun i hi ↦ hf i hi⟩

private lemma integral_Ioo_zero_one_eq_Ioi_one (g : ℝ → ℂ) :
    ∫ t in Ioo (0 : ℝ) 1, g t = ∫ v in Ioi (1 : ℝ), ((v ^ 2)⁻¹ : ℝ) • g v⁻¹ := by
  have himg : (fun v : ℝ ↦ v⁻¹) '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext t; simp only [mem_image, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ ⟨inv_pos.mpr (zero_lt_one.trans hv), inv_lt_one_of_one_lt₀ hv⟩,
      fun ⟨h0, h1⟩ ↦ ⟨t⁻¹, (one_lt_inv₀ h0).mpr h1, inv_inv t⟩⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun v hv ↦ (hasDerivAt_inv (zero_lt_one.trans hv).ne').hasDerivWithinAt) inv_injective.injOn g]
  exact setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (zero_lt_one.trans hv)))]

private lemma mellin_eq_integral_Ioi_one_add {θ₁ θ₂ : ℝ → ℂ} {a : ℝ} {ε : ℂ}
    (h1 : MellinConvergent θ₁ (a : ℂ)) (h2 : MellinConvergent θ₂ (a : ℂ))
    (hinv : ∀ t : ℝ, 0 < t → θ₁ t⁻¹ = ε * ((t ^ (2 * a) : ℝ) : ℂ) * θ₂ t) :
    mellin θ₁ (a : ℂ) = ∫ t in Ioi (1 : ℝ), ((t ^ (a - 1) : ℝ) : ℂ) * (θ₁ t + ε * θ₂ t) := by
  have h1_Ioi : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((a : ℂ) - 1) * θ₁ t) (Ioi 1) :=
    h1.mono_set (Ioi_subset_Ioi zero_le_one)
  have h2_Ioi : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((a : ℂ) - 1) * θ₂ t) (Ioi 1) :=
    h2.mono_set (Ioi_subset_Ioi zero_le_one)
  have hcpow (t : ℝ) (ht : 0 < t) : (t : ℂ) ^ ((a : ℂ) - 1) = ((t ^ (a - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.le]
  have h1_Ioc : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((a : ℂ) - 1) * θ₁ t) (Ioc 0 1) :=
    h1.mono_set Ioc_subset_Ioi_self
  have hsplit : mellin θ₁ (a : ℂ) = (∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ ((a : ℂ) - 1) * θ₁ t) +
      ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ ((a : ℂ) - 1) * θ₁ t := by
    rw [mellin, ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    simp_rw [smul_eq_mul]
    rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1_Ioc h1_Ioi,
      integral_Ioc_eq_integral_Ioo]
  have hleft : ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ ((a : ℂ) - 1) * θ₁ t =
      ∫ v in Ioi (1 : ℝ), ((v ^ (a - 1) : ℝ) : ℂ) * (ε * θ₂ v) := by
    rw [integral_Ioo_zero_one_eq_Ioi_one]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := zero_lt_one.trans hv
    have hpow : ((v ^ 2)⁻¹ : ℝ) * (v⁻¹) ^ (a - 1) * v ^ (2 * a) = v ^ (a - 1) := by
      rw [show ((v ^ 2)⁻¹ : ℝ) = v ^ (-2 : ℝ) by
          rw [rpow_neg hv0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast],
        inv_rpow hv0.le, ← rpow_neg hv0.le, ← rpow_add hv0, ← rpow_add hv0]; congr 1; ring
    rw [Complex.real_smul, hinv v hv0, hcpow v⁻¹ (inv_pos.mpr hv0), ← hpow]; push_cast; ring
  have hright : ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ ((a : ℂ) - 1) * θ₁ t =
      ∫ t in Ioi (1 : ℝ), ((t ^ (a - 1) : ℝ) : ℂ) * θ₁ t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hcpow t (zero_lt_one.trans ht)]
  rw [hsplit, hleft, hright, add_comm, ← integral_add
    (IntegrableOn.congr_fun h1_Ioi (fun t ht ↦ by simp [hcpow t (zero_lt_one.trans ht)])
      measurableSet_Ioi)
    (IntegrableOn.congr_fun (h2_Ioi.const_mul ε)
      (fun t ht ↦ by simp only [hcpow t (zero_lt_one.trans ht)]; ring) measurableSet_Ioi)]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

private lemma integral_Ioi_one_rpow_mul_exp {a b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (1 : ℝ), t ^ (a - 1) * Real.exp (-b * t) =
      b ^ (-a) * ∫ u in Ioi b, u ^ (a - 1) * Real.exp (-u) := by
  have hcomp := integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) 1 hb
  rw [mul_one, smul_eq_mul, show ∫ t in Ioi (1 : ℝ), (b * t) ^ (a - 1) * Real.exp (-(b * t)) =
      b ^ (a - 1) * ∫ t in Ioi (1 : ℝ), t ^ (a - 1) * Real.exp (-b * t) by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [mul_rpow hb.le (zero_lt_one.trans ht).le, neg_mul, mul_assoc]] at hcomp
  rw [← inv_mul_cancel_left₀ (rpow_pos_of_pos hb (a - 1)).ne' (∫ t in Ioi (1 : ℝ), _), hcomp,
    ← mul_assoc, show (b ^ (a - 1))⁻¹ * b⁻¹ = b ^ (-a) by
      rw [← rpow_neg hb.le, ← rpow_neg_one, ← rpow_add hb]; congr 1; ring]

private lemma sum_char_mul_cexp_eq {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (k : ℤ) :
    ∑ j : ZMod N, χ j * Complex.exp (2 * Real.pi * I * (((j.val : ℝ) / N : ℝ) : ℂ) * k) =
      χ⁻¹ (k : ZMod N) * gaussSum χ ZMod.stdAddChar := by
  have hterm (j : ZMod N) : Complex.exp (2 * Real.pi * I * (((j.val : ℝ) / N : ℝ) : ℂ) * k) =
      (ZMod.stdAddChar.mulShift (k : ZMod N)) j := by
    rw [AddChar.mulShift_apply, ZMod.stdAddChar_apply]
    have hcirc := ZMod.toCircle_intCast (N := N) (k * (j.val : ℤ))
    rw [show ((k * (j.val : ℤ) : ℤ) : ZMod N) = (k : ZMod N) * j by simp] at hcirc
    rw [hcirc]; congr 1; push_cast; ring
  simp_rw [hterm]; exact gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ (k : ZMod N)

private lemma hasSum_integral_Ioi_one_dirichlet_theta {N : ℕ} [NeZero N] {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) {c : ℕ → ℂ} {F : ℝ → ℂ} (hc0 : c 0 = 0)
    (hcnorm : ∀ n : ℕ, ‖c n‖ ≤ 2 * (n : ℝ))
    (hF : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ ↦ c n * (Real.exp (-Real.pi * (n : ℝ) ^ 2 * t / N) : ℂ)) (F t)) :
    HasSum
      (fun n : ℕ ↦ if n = 0 then 0 else c n * (((Real.pi * (n : ℝ) ^ 2 / N) ^ (-a) *
        ∫ u in Ioi (Real.pi * (n : ℝ) ^ 2 / N), u ^ (a - 1) * Real.exp (-u) : ℝ) : ℂ))
      (∫ t in Ioi (1 : ℝ), ((t ^ (a - 1) : ℝ) : ℂ) * F t) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hterm_eq : ∫ t in Ioi (1 : ℝ), ((t ^ (a - 1) : ℝ) : ℂ) * F t = ∫ t in Ioi (1 : ℝ), ∑' n : ℕ,
      c n * ((t ^ (a - 1) * Real.exp (-(Real.pi * (n : ℝ) ^ 2 / N) * t) : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [← ((hF t (zero_lt_one.trans ht)).mul_left ((t ^ (a - 1) : ℝ) : ℂ)).tsum_eq]
      congr 1 with n
      rw [show -Real.pi * (n : ℝ) ^ 2 * t / N = -(Real.pi * (n : ℝ) ^ 2 / N) * t by ring,
        Complex.ofReal_mul]; ring
  rw [hterm_eq]
  have hreal_int (n : ℕ) (hn : n ≠ 0) : IntegrableOn (fun t : ℝ ↦
      t ^ (a - 1) * Real.exp (-(Real.pi * (n : ℝ) ^ 2 / N) * t)) (Ioi 1) := by
    set b : ℝ := Real.pi * (n : ℝ) ^ 2 / N; have hb : 0 < b := by positivity
    have h2 := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) 1
      hb).mpr <| (mul_one b).symm ▸ integrableOn_rpow_mul_exp_neg_Ioi ha hb.le
    exact IntegrableOn.congr_fun (h2.const_mul (b ^ (a - 1))⁻¹) (fun t ht ↦ by
      rw [mul_rpow hb.le (zero_lt_one.trans ht).le, mul_assoc (b ^ (a - 1)),
        inv_mul_cancel_left₀ (rpow_pos_of_pos hb _).ne', neg_mul]) measurableSet_Ioi
  have hint (n : ℕ) : IntegrableOn (fun t : ℝ ↦
      c n * ((t ^ (a - 1) * Real.exp (-(Real.pi * (n : ℝ) ^ 2 / N) * t) : ℝ) : ℂ)) (Ioi 1) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hc0]
    · exact (hreal_int n hn).ofReal.const_mul (c n)
  have hnorm_sum : Summable fun n : ℕ ↦ ∫ t in Ioi (1 : ℝ),
      ‖c n * ((t ^ (a - 1) * Real.exp (-(Real.pi * (n : ℝ) ^ 2 / N) * t) : ℝ) : ℂ)‖ := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * (N : ℝ) ^ 2 / Real.pi ^ 2))
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hc0]
    · set b : ℝ := Real.pi * (n : ℝ) ^ 2 / N; have hb : 0 < b := by positivity
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hint_le : ∫ t in Ioi (1 : ℝ), t ^ (a - 1) * Real.exp (-b * t) ≤ b⁻¹ * b⁻¹ := by
        have hle1 := setIntegral_mono_on (hreal_int n hn)
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 1) measurableSet_Ioi fun t ht ↦ by
            nlinarith [rpow_le_one_of_one_le_of_nonpos ht.le (by linarith : a - 1 ≤ 0),
              Real.exp_pos (-b * t)]
        have hc := integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u)) 1 hb
        rw [mul_one, smul_eq_mul, integral_exp_neg_Ioi] at hc
        rw [show ∫ t in Ioi (1 : ℝ), Real.exp (-b * t) = b⁻¹ * Real.exp (-b) by
          simpa only [neg_mul] using hc] at hle1
        exact hle1.trans <| mul_le_mul_of_nonneg_left
          (by rw [Real.exp_neg]; exact inv_anti₀ hb (by linarith [Real.add_one_le_exp b]))
          (inv_nonneg.mpr hb.le)
      rw [show ∫ t in Ioi (1 : ℝ), ‖c n * ((t ^ (a - 1) * Real.exp (-b * t) : ℝ) : ℂ)‖ =
          ‖c n‖ * ∫ t in Ioi (1 : ℝ), t ^ (a - 1) * Real.exp (-b * t) by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (rpow_nonneg (zero_lt_one.trans ht).le _) (Real.exp_pos _).le)]]
      have hpos_int : 0 ≤ ∫ t in Ioi (1 : ℝ), t ^ (a - 1) * Real.exp (-b * t) :=
        setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
          mul_nonneg (rpow_nonneg (zero_lt_one.trans ht).le _) (Real.exp_pos _).le
      calc ‖c n‖ * ∫ t in Ioi (1 : ℝ), t ^ (a - 1) * Real.exp (-b * t)
          ≤ (2 * (n : ℝ)) * (b⁻¹ * b⁻¹) := mul_le_mul (hcnorm n) hint_le hpos_int (by positivity)
        _ = (2 * (N : ℝ) ^ 2 / Real.pi ^ 2) * (1 / (n : ℝ) ^ 3) := by
            simp only [b]; field_simp [hNpos.ne', Real.pi_ne_zero, (by positivity : (n : ℝ) ≠ 0)]
        _ ≤ (2 * (N : ℝ) ^ 2 / Real.pi ^ 2) * (1 / (n : ℝ) ^ 2) := by gcongr; nlinarith
  refine (hasSum_integral_of_summable_integral_norm hint hnorm_sum).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hc0]
  · simp only [hn, ↓reduceIte, integral_const_mul, integral_complex_ofReal]
    rw [integral_Ioi_one_rpow_mul_exp (by positivity)]

/-! #### Even Dirichlet theta function -/

private noncomputable def thetaEven {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∑ j : ZMod N, χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ)

private lemma hasSum_int_thetaEven {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {t : ℝ}
    (ht : 0 < t) : HasSum (fun k : ℤ ↦ χ (k : ZMod N) *
      (Real.exp (-Real.pi * (k : ℝ) ^ 2 * t / N) : ℂ)) (2 * thetaEven χ t) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [show 2 * thetaEven χ t = ∑ j : ZMod N,
      χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ) by
    simp only [thetaEven]; ring]
  refine hasSum_int_of_zmod fun j ↦ ?_
  have hk := Complex.hasSum_ofReal.mpr
    (HurwitzZeta.hasSum_int_evenKernel ((j.val : ℝ) / N) (mul_pos hNpos ht))
  rw [← ZMod.toAddCircle_apply] at hk
  refine (hk.mul_left (χ j)).congr_fun fun m ↦ ?_
  rw [show χ (((N : ℤ) * m + (j.val : ℤ) : ℤ) : ZMod N) = χ j by simp]
  congr 2; push_cast; field_simp [hNpos.ne']

private lemma hasSum_nat_thetaEven {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hN : N ≠ 1)
    (he : χ.Even) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ χ n * (Real.exp (-Real.pi * (n : ℝ) ^ 2 * t / N) : ℂ))
      (thetaEven χ t) := by
  have hint := (hasSum_int_thetaEven χ ht).nat_add_neg
  rw [show χ ((0 : ℤ) : ZMod N) = 0 by simpa using χ.map_zero' hN, zero_mul, add_zero] at hint
  have hdiv := hint.mul_left (1 / 2 : ℂ)
  rw [show (1 / 2 : ℂ) * (2 * thetaEven χ t) = thetaEven χ t by ring] at hdiv
  refine hdiv.congr_fun fun n ↦ ?_
  simp only [Int.cast_natCast, Int.cast_neg, neg_sq, he.to_fun (n : ZMod N)]; ring

private lemma thetaEven_inv {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (he : χ.Even) {t : ℝ} (ht : 0 < t) :
    thetaEven χ t⁻¹ = χ.rootNumber * ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * thetaEven χ⁻¹ t := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hterm (j : ZMod N) :
      HasSum (fun k : ℤ ↦ χ j * Complex.exp (2 * Real.pi * I * (((j.val : ℝ) / N : ℝ) : ℂ) * k) *
          (Real.exp (-Real.pi * (k : ℝ) ^ 2 * t / N) : ℂ))
        (χ j * (HurwitzZeta.cosKernel (ZMod.toAddCircle j) (t / N) : ℂ)) := by
    have hk := HurwitzZeta.hasSum_int_cosKernel ((j.val : ℝ) / N) (div_pos ht hNpos)
    rw [← ZMod.toAddCircle_apply] at hk
    refine (hk.mul_left (χ j)).congr_fun fun k ↦ ?_
    rw [show -Real.pi * (k : ℝ) ^ 2 * (t / N) = -Real.pi * (k : ℝ) ^ 2 * t / N by ring]; ring
  have hcos_eq := ((hasSum_sum (s := Finset.univ) fun j _ ↦ hterm j).congr_fun fun k ↦ by
    rw [← Finset.sum_mul, sum_char_mul_cexp_eq hχ k]; ring).unique
      ((hasSum_int_thetaEven χ⁻¹ ht).mul_left (gaussSum χ ZMod.stdAddChar))
  have hfe : ∑ j : ZMod N, χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) ((N : ℝ) * t⁻¹) : ℂ) =
      ((1 / ((N : ℝ) * t⁻¹) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ∑ j : ZMod N, χ j * (HurwitzZeta.cosKernel (ZMod.toAddCircle j) (t / N) : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [HurwitzZeta.evenKernel_functional_equation (ZMod.toAddCircle j) ((N : ℝ) * t⁻¹),
      show 1 / ((N : ℝ) * t⁻¹) = t / N by field_simp [hNpos.ne', ht.ne'], Complex.ofReal_mul]; ring
  have hrpow : ((1 / ((N : ℝ) * t⁻¹) ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
      ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (N : ℂ) ^ (1 / 2 : ℂ) := by
    rw [mul_rpow hNpos.le (inv_nonneg.mpr ht.le), inv_rpow ht.le, one_div, mul_inv, inv_inv,
      mul_comm, ← div_eq_mul_inv, Complex.ofReal_div, Complex.ofReal_cpow hNpos.le]; push_cast; rfl
  have hroot : χ.rootNumber = gaussSum χ ZMod.stdAddChar / (N : ℂ) ^ (1 / 2 : ℂ) := by
    classical simp [DirichletCharacter.rootNumber, he]
  rw [thetaEven, hfe, hcos_eq, hrpow, hroot]; ring

private lemma hasMellin_thetaEven {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hne : χ ≠ 1) (he : χ.Even) (s : ℂ) :
    HasMellin (thetaEven χ) (s / 2) ((N : ℂ) ^ (s / 2) * χ.completedLFunction s) := by
  have hN : N ≠ 1 := fun h ↦ hne (by subst h; exact level_one' χ rfl)
  have hχ0 : χ 0 = 0 := χ.map_zero' hN
  have hχsum : ∑ j : ZMod N, χ j = 0 := χ.sum_eq_zero_of_ne_one hne
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let F : ℝ → ℂ := fun x ↦
    (1 / 2 : ℂ) * ∑ j : ZMod N, χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) x : ℂ)
  let G : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) *
    ∑ j : ZMod N, χ j * (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f_modif x
  have hG : HasMellin G (s / 2) ((1 / 2 : ℂ) *
      ∑ j : ZMod N, χ j * (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).Λ₀ (s / 2)) := by
    have hsum := hasMellin_finset_sum (s := Finset.univ)
      (f := fun j x ↦ χ j * (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f_modif x)
      (z := s / 2) fun j _ ↦ ((HurwitzZeta.hurwitzEvenFEPair
        (ZMod.toAddCircle j)).isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1.const_smul (χ j)
    have hmul := hasMellin_const_smul hsum.1 (1 / 2 : ℂ)
    rw [hsum.2] at hmul
    exact ⟨hmul.1, hmul.2.trans <| congrArg _ <|
      Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← smul_eq_mul, mellin_const_smul]; rfl⟩
  have hFG_ae : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), G x = F x := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [compl_mem_ae_iff.mpr (Subsingleton.measure_zero (s := ({1} : Set ℝ))
      subsingleton_singleton _)] with x hx1 hx0
    simp only [G, F]; congr 1
    rcases lt_or_gt_of_ne hx1 with hxlt | hxgt
    · rw [Finset.sum_congr rfl fun j _ ↦ show
          χ j * (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f_modif x =
            χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) x : ℂ) -
              χ j * ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) by
        simp [WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, mem_Ioo.mpr ⟨hx0, hxlt⟩,
          notMem_Ioi.mpr hxlt.le, mul_sub],
        Finset.sum_sub_distrib, ← Finset.sum_mul, hχsum, zero_mul, sub_zero]
    · rw [Finset.sum_congr rfl fun j _ ↦ show
          χ j * (HurwitzZeta.hurwitzEvenFEPair (ZMod.toAddCircle j)).f_modif x =
            χ j * (HurwitzZeta.evenKernel (ZMod.toAddCircle j) x : ℂ) -
              if j = 0 then χ j else 0 by
        simp only [WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, Pi.add_apply,
          indicator_of_mem (mem_Ioi.mpr hxgt), indicator_of_notMem (notMem_Ioo_of_ge hxgt.le),
          add_zero, Function.comp_apply, ZMod.toAddCircle_eq_zero, mul_sub, mul_ite, mul_one,
          mul_zero]]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hχ0, sub_zero]
  have hF_conv : MellinConvergent F (s / 2) := hG.1.congr (hFG_ae.mono fun _ hx ↦ by simp [hx])
  have hF_mellin : mellin F (s / 2) = (N : ℂ) ^ s * χ.completedLFunction s := by
    have hcomp : χ.completedLFunction s = (N : ℂ) ^ (-s) *
        ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s := by
      rw [DirichletCharacter.completedLFunction, ZMod.completedLFunction_def_even he.to_fun]
      congr 1
      rw [Finset.sum_congr rfl fun j _ ↦ show
          χ j * HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle j) s =
            χ j * HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s -
              (if j = 0 then χ j / s else 0) - χ j * (1 / (1 - s)) by
        simp only [HurwitzZeta.completedHurwitzZetaEven_eq, ZMod.toAddCircle_eq_zero, mul_sub]
        split_ifs <;> ring]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hχ0,
        zero_div, sub_zero, ← Finset.sum_mul, hχsum, zero_mul]
    rw [show mellin F (s / 2) = mellin G (s / 2) from
      integral_congr_ae (hFG_ae.mono fun _ hx ↦ by simp [hx]), hG.2, hcomp, ← mul_assoc,
      ← cpow_add _ _ hNne, add_neg_cancel, cpow_zero, one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [HurwitzZeta.completedHurwitzZetaEven₀]; ring
  refine ⟨(MellinConvergent.comp_mul_left hNpos).mpr hF_conv, ?_⟩
  change mellin (fun t : ℝ ↦ F ((N : ℝ) * t)) (s / 2) = _
  rw [mellin_comp_mul_left F (s / 2) hNpos, smul_eq_mul, hF_mellin, Complex.ofReal_natCast,
    ← mul_assoc, ← cpow_add _ _ hNne]; congr 2; ring

/-! #### Odd Dirichlet theta function -/

private noncomputable def thetaOdd {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) : ℂ :=
  ((N : ℂ) / 2) * ∑ j : ZMod N, χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ)

private lemma hasSum_int_thetaOdd {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {t : ℝ}
    (ht : 0 < t) : HasSum (fun k : ℤ ↦
      (k : ℂ) * χ (k : ZMod N) * (Real.exp (-Real.pi * (k : ℝ) ^ 2 * t / N) : ℂ))
      (2 * thetaOdd χ t) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [show 2 * thetaOdd χ t = ∑ j : ZMod N,
      ((N : ℂ) * χ j) * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * t) : ℂ) by
    simp only [thetaOdd, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine hasSum_int_of_zmod fun j ↦ ?_
  have hk := Complex.hasSum_ofReal.mpr
    (HurwitzZeta.hasSum_int_oddKernel ((j.val : ℝ) / N) (mul_pos hNpos ht))
  rw [← ZMod.toAddCircle_apply] at hk
  refine (hk.mul_left ((N : ℂ) * χ j)).congr_fun fun m ↦ ?_
  rw [show χ (((N : ℤ) * m + (j.val : ℤ) : ℤ) : ZMod N) = χ j by simp, Complex.ofReal_mul,
    ← mul_assoc, show ((N : ℂ) * χ j) * ((((m : ℝ) + (j.val : ℝ) / N : ℝ) : ℂ)) =
      (((N : ℤ) * m + (j.val : ℤ) : ℤ) : ℂ) * χ j by
        push_cast; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)],
    show -Real.pi * ((m : ℝ) + (j.val : ℝ) / N) ^ 2 * ((N : ℝ) * t) =
      -Real.pi * (((N : ℤ) * m + (j.val : ℤ) : ℤ) : ℝ) ^ 2 * t / N by
        push_cast; field_simp [hNpos.ne']]

private lemma hasSum_nat_thetaOdd {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (ho : χ.Odd) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ (n : ℂ) * χ n * (Real.exp (-Real.pi * (n : ℝ) ^ 2 * t / N) : ℂ))
      (thetaOdd χ t) := by
  have hint := (hasSum_int_thetaOdd χ ht).nat_add_neg
  simp only [Int.cast_zero, zero_mul, add_zero] at hint
  have hdiv := hint.mul_left (1 / 2 : ℂ)
  rw [show (1 / 2 : ℂ) * (2 * thetaOdd χ t) = thetaOdd χ t by ring] at hdiv
  refine hdiv.congr_fun fun n ↦ ?_
  simp only [Int.cast_natCast, Int.cast_neg, neg_sq, ho.to_fun (n : ZMod N)]; ring

private lemma thetaOdd_inv {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (ho : χ.Odd) {t : ℝ} (ht : 0 < t) :
    thetaOdd χ t⁻¹ = χ.rootNumber * ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * thetaOdd χ⁻¹ t := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hterm (j : ZMod N) :
      HasSum (fun k : ℤ ↦ (-I * (k : ℂ) * (Real.exp (-Real.pi * (k : ℝ) ^ 2 * t / N) : ℂ)) *
          (χ j * Complex.exp (2 * Real.pi * I * (((j.val : ℝ) / N : ℝ) : ℂ) * k)))
        (χ j * (HurwitzZeta.sinKernel (ZMod.toAddCircle j) (t / N) : ℂ)) := by
    have hk := HurwitzZeta.hasSum_int_sinKernel ((j.val : ℝ) / N) (div_pos ht hNpos)
    rw [← ZMod.toAddCircle_apply] at hk
    refine (hk.mul_left (χ j)).congr_fun fun k ↦ ?_
    rw [show -Real.pi * (k : ℝ) ^ 2 * (t / N) = -Real.pi * (k : ℝ) ^ 2 * t / N by ring]; ring
  have hsin_eq := ((hasSum_sum (s := Finset.univ) fun j _ ↦ hterm j).congr_fun fun k ↦ by
    rw [← Finset.mul_sum, sum_char_mul_cexp_eq hχ k]; ring).unique
      ((hasSum_int_thetaOdd χ⁻¹ ht).mul_left (-I * gaussSum χ ZMod.stdAddChar))
  have hfe : ∑ j : ZMod N, χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) ((N : ℝ) * t⁻¹) : ℂ) =
      ((1 / ((N : ℝ) * t⁻¹) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        ∑ j : ZMod N, χ j * (HurwitzZeta.sinKernel (ZMod.toAddCircle j) (t / N) : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [HurwitzZeta.oddKernel_functional_equation (ZMod.toAddCircle j) ((N : ℝ) * t⁻¹),
      show 1 / ((N : ℝ) * t⁻¹) = t / N by field_simp [hNpos.ne', ht.ne'], Complex.ofReal_mul]; ring
  have hrpow : (N : ℂ) * ((1 / ((N : ℝ) * t⁻¹) ^ (3 / 2 : ℝ) : ℝ) : ℂ) =
      ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) / (N : ℂ) ^ (1 / 2 : ℂ) := by
    have hreal : (N : ℝ) * (1 / ((N : ℝ) * t⁻¹) ^ (3 / 2 : ℝ)) =
        t ^ (3 / 2 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [mul_rpow hNpos.le (inv_nonneg.mpr ht.le), inv_rpow ht.le,
        show (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) by
          rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, rpow_add hNpos, rpow_one]]
      field_simp [hNpos.ne', (rpow_pos_of_pos hNpos _).ne', (rpow_pos_of_pos ht _).ne']
    simpa [Complex.ofReal_cpow hNpos.le] using congrArg ((↑) : ℝ → ℂ) hreal
  have hroot : χ.rootNumber = (-I * gaussSum χ ZMod.stdAddChar) / (N : ℂ) ^ (1 / 2 : ℂ) := by
    classical simp only [DirichletCharacter.rootNumber, ho.not_even, ↓reduceIte, pow_one, div_I]
    ring
  rw [thetaOdd, hfe, hsin_eq, hroot,
    show (N : ℂ) / 2 * (((1 / ((N : ℝ) * t⁻¹) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      ((-I * gaussSum χ ZMod.stdAddChar) * (2 * thetaOdd χ⁻¹ t))) =
      ((N : ℂ) * ((1 / ((N : ℝ) * t⁻¹) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) *
        (-I * gaussSum χ ZMod.stdAddChar) * thetaOdd χ⁻¹ t by ring, hrpow]; ring

private lemma hasMellin_thetaOdd {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (ho : χ.Odd) (s : ℂ) :
    HasMellin (thetaOdd χ) ((s + 1) / 2) ((N : ℂ) ^ ((s + 1) / 2) * χ.completedLFunction s) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let F : ℝ → ℂ := fun x ↦
    ((N : ℂ) / 2) * ∑ j : ZMod N, χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) x : ℂ)
  have hF : HasMellin F ((s + 1) / 2) ((N : ℂ) * ((N : ℂ) ^ s * χ.completedLFunction s)) := by
    have hsum := hasMellin_finset_sum (s := Finset.univ)
      (f := fun j x ↦ χ j * (HurwitzZeta.oddKernel (ZMod.toAddCircle j) x : ℂ)) (z := (s + 1) / 2)
      fun j _ ↦ ((HurwitzZeta.isStrong_hurwitzOddFEPair (ZMod.toAddCircle j)).hasMellin
        ((s + 1) / 2)).1.const_smul (χ j)
    have hmul := hasMellin_const_smul hsum.1 ((N : ℂ) / 2); rw [hsum.2] at hmul
    refine ⟨hmul.1, hmul.2.trans ?_⟩
    rw [DirichletCharacter.completedLFunction, ZMod.completedLFunction_def_odd ho.to_fun,
      ← mul_assoc ((N : ℂ) ^ s), ← cpow_add _ _ hNne, add_neg_cancel, cpow_zero, one_mul,
      smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp_rw [← smul_eq_mul, mellin_const_smul, HurwitzZeta.completedHurwitzZetaOdd,
        (HurwitzZeta.isStrong_hurwitzOddFEPair (ZMod.toAddCircle j)).Λ_eq, smul_eq_mul]
      rw [show (HurwitzZeta.hurwitzOddFEPair (ZMod.toAddCircle j)).f =
        fun t ↦ (HurwitzZeta.oddKernel (ZMod.toAddCircle j) t : ℂ) from rfl]; ring
  refine ⟨(MellinConvergent.comp_mul_left hNpos).mpr hF.1, ?_⟩
  change mellin (fun t : ℝ ↦ F ((N : ℝ) * t)) ((s + 1) / 2) = _
  rw [mellin_comp_mul_left F ((s + 1) / 2) hNpos, smul_eq_mul, hF.2, Complex.ofReal_natCast,
    ← mul_assoc ((N : ℂ)), ← mul_assoc,
    show (N : ℂ) ^ (-((s + 1) / 2)) * ((N : ℂ) * (N : ℂ) ^ s) = (N : ℂ) ^ ((s + 1) / 2) by
      rw [show (N : ℂ) * (N : ℂ) ^ s = (N : ℂ) ^ (1 + s) by rw [cpow_add _ _ hNne, cpow_one],
        ← cpow_add _ _ hNne]; congr 1; ring]

end ThetaAux

/-! ### Exact central-point approximate functional equation -/

section CentralAFE

private lemma norm_char_add_rootNumber_mul_inv_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (n : ℕ) : ‖χ n + χ.rootNumber * χ⁻¹ n‖ ≤ 2 :=
  (norm_add_le _ _).trans <| by
    rw [norm_mul, DirichletCharacter.norm_rootNumber hχ]
    linarith [χ.norm_le_one (n : ZMod N), χ⁻¹.norm_le_one (n : ZMod N)]

private lemma hasSum_LFunction_half_aux {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {p : ℕ}
    (hpa : (p : ℝ) + 1 / 2 = 2 * a) {θ₁ θ₂ : ℝ → ℂ}
    (hM1 : HasMellin θ₁ (a : ℂ) ((N : ℂ) ^ (a : ℂ) * χ.completedLFunction (1 / 2)))
    (hM2 : MellinConvergent θ₂ (a : ℂ))
    (hinv : ∀ t : ℝ, 0 < t → θ₁ t⁻¹ = χ.rootNumber * ((t ^ (2 * a) : ℝ) : ℂ) * θ₂ t)
    (hnat : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ ↦ (n : ℂ) ^ p * (χ n + χ.rootNumber * χ⁻¹ n) *
        (Real.exp (-Real.pi * (n : ℝ) ^ 2 * t / N) : ℂ)) (θ₁ t + χ.rootNumber * θ₂ t))
    (hp01 : p ≤ 1)
    (hL : χ.LFunction (1 / 2) = χ.completedLFunction (1 / 2) / Complex.Gammaℝ (2 * (a : ℂ))) :
    HasSum
      (fun n : ℕ ↦ (χ n + χ.rootNumber * χ⁻¹ n) / ((Real.sqrt n : ℝ) : ℂ) *
        (((Real.Gamma a)⁻¹ * ∫ u in Ioi (((n : ℝ) * Real.sqrt (Real.pi / N)) ^ 2),
            u ^ (a - 1) * Real.exp (-u) : ℝ) : ℂ))
      (χ.LFunction (1 / 2)) := by
  have hN : N ≠ 1 := fun h ↦ hne (by subst h; exact level_one' χ rfl)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsplit := mellin_eq_integral_Ioi_one_add (a := a) (ε := χ.rootNumber) hM1.1 hM2 hinv
  rw [hM1.2] at hsplit
  have hc0 : ((0 : ℕ) : ℂ) ^ p * (χ (0 : ℕ) + χ.rootNumber * χ⁻¹ (0 : ℕ)) = 0 := by
    simp [χ.map_zero' hN, χ⁻¹.map_zero' hN]
  have hcnorm (n : ℕ) : ‖(n : ℂ) ^ p * (χ n + χ.rootNumber * χ⁻¹ n)‖ ≤ 2 * (n : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [hc0, norm_zero]; norm_num
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hnp : (n : ℝ) ^ p ≤ (n : ℝ) := by interval_cases p <;> simp [hn1]
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      exact (mul_le_mul hnp (norm_char_add_rootNumber_mul_inv_le hχ n)
        (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  have hFub := hsplit ▸ hasSum_integral_Ioi_one_dirichlet_theta (N := N) ha ha1 hc0 hcnorm hnat
  have hFub_div := hFub.div_const ((N : ℂ) ^ (a : ℂ) * Complex.Gammaℝ (2 * (a : ℂ)))
  have hpow_ne : (N : ℂ) ^ (a : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; exact fun h ↦ hNne h.1
  rw [show ((N : ℂ) ^ (a : ℂ) * χ.completedLFunction (1 / 2)) /
      ((N : ℂ) ^ (a : ℂ) * Complex.Gammaℝ (2 * (a : ℂ))) = χ.LFunction (1 / 2) by
    rw [hL, mul_div_mul_left _ _ hpow_ne]] at hFub_div
  refine hFub_div.congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hyn : ((n : ℝ) * Real.sqrt (Real.pi / N)) ^ 2 = Real.pi * (n : ℝ) ^ 2 / N := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hγ : Complex.Gammaℝ (2 * (a : ℂ)) = ((Real.pi ^ (-a) * Real.Gamma a : ℝ) : ℂ) := by
      rw [Complex.Gammaℝ_def, show -(2 * (a : ℂ)) / 2 = ((-a : ℝ) : ℂ) by push_cast; ring,
        show 2 * (a : ℂ) / 2 = (a : ℂ) by ring, ← Complex.ofReal_cpow Real.pi_pos.le,
        Complex.Gamma_ofReal, Complex.ofReal_mul]
    have hrpow : (n : ℝ) ^ p * (Real.pi * (n : ℝ) ^ 2 / N) ^ (-a) =
        ((N : ℝ) ^ a * Real.pi ^ (-a)) / Real.sqrt n := by
      have hsq : (n : ℝ) ^ p * ((n : ℝ) ^ 2) ^ (-a) = (Real.sqrt n)⁻¹ := by
        rw [← rpow_natCast (n : ℝ) p, ← rpow_natCast (n : ℝ) 2, ← rpow_mul hn0.le,
          ← rpow_add hn0, Real.sqrt_eq_rpow, ← rpow_neg hn0.le]; congr 1; push_cast; linarith
      rw [div_rpow (by positivity) hNpos.le, mul_rpow Real.pi_pos.le (sq_nonneg _),
        rpow_neg hNpos.le, div_inv_eq_mul, div_eq_mul_inv, ← hsq]; ring
    simp only [hn, ↓reduceIte, hyn, hγ, show (N : ℂ) ^ (a : ℂ) = (((N : ℝ) ^ a : ℝ) : ℂ) by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hNpos.le]]
    set Iu : ℝ := ∫ u in Ioi (Real.pi * (n : ℝ) ^ 2 / N), u ^ (a - 1) * Real.exp (-u)
    rw [show ((n : ℂ) ^ p * (χ n + χ.rootNumber * χ⁻¹ n) *
          (((Real.pi * (n : ℝ) ^ 2 / N) ^ (-a) * Iu : ℝ) : ℂ)) /
        ((((N : ℝ) ^ a : ℝ) : ℂ) * ((Real.pi ^ (-a) * Real.Gamma a : ℝ) : ℂ)) =
        (χ n + χ.rootNumber * χ⁻¹ n) *
          ((((n : ℝ) ^ p * (Real.pi * (n : ℝ) ^ 2 / N) ^ (-a) * Iu) /
            ((N : ℝ) ^ a * (Real.pi ^ (-a) * Real.Gamma a)) : ℝ) : ℂ) by push_cast; ring, hrpow,
      show ((N : ℝ) ^ a * Real.pi ^ (-a) / Real.sqrt n * Iu) /
          ((N : ℝ) ^ a * (Real.pi ^ (-a) * Real.Gamma a)) =
          (Real.sqrt n)⁻¹ * ((Real.Gamma a)⁻¹ * Iu) by
        field_simp [(Real.Gamma_pos_of_pos ha).ne', (rpow_pos_of_pos hNpos a).ne',
          (rpow_pos_of_pos Real.pi_pos (-a)).ne', (Real.sqrt_pos.mpr hn0).ne']]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv]; ring

/-- **Central-point approximate functional equation** (`HasSum` form): for every nonprincipal
primitive Dirichlet character `χ` modulo `N`, the central value `χ.LFunction (1 / 2)` is the sum of
the rapidly converging series weighted by `centralAFEWeight χ (n * √(π / N))`. -/
theorem IsPrimitive.hasSum_LFunction_half {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    HasSum
      (fun n : ℕ ↦ (χ n + χ.rootNumber * χ⁻¹ n) / ((Real.sqrt n : ℝ) : ℂ) *
        ((centralAFEWeight χ (n * Real.sqrt (Real.pi / N)) : ℝ) : ℂ))
      (χ.LFunction (1 / 2)) := by
  have hN : N ≠ 1 := fun h ↦ hne (by subst h; exact level_one' χ rfl)
  rcases χ.even_or_odd with he | ho
  · have hinv : χ⁻¹.Even := (even_inv_iff χ).mpr he
    have hM1 := hasMellin_thetaEven hne he (1 / 2)
    have hM2 := hasMellin_thetaEven (inv_ne_one.mpr hne) hinv (1 / 2)
    rw [show (1 / 2 : ℂ) / 2 = ((1 / 4 : ℝ) : ℂ) by norm_num] at hM1 hM2
    simpa only [centralAFEWeight_of_even he, centralAFEWeightEven_eq_tail] using
      hasSum_LFunction_half_aux hχ hne (a := 1 / 4) (by norm_num) (by norm_num) (p := 0)
        (by norm_num) hM1 hM2.1
        (fun t ht ↦ by rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num]; exact thetaEven_inv hχ he ht)
        (fun t ht ↦ ((hasSum_nat_thetaEven hN he ht).add
          ((hasSum_nat_thetaEven hN hinv ht).mul_left χ.rootNumber)).congr_fun fun _ ↦ by ring)
        (by omega) (by rw [χ.LFunction_eq_completed_div_gammaFactor (1 / 2) (.inl (by norm_num)),
          he.gammaFactor_def]; congr 2; norm_num)
  · have hinv : χ⁻¹.Odd := χ⁻¹.even_or_odd.resolve_left (by simp [even_inv_iff, ho.not_even])
    have hM1 := hasMellin_thetaOdd ho (1 / 2)
    have hM2 := hasMellin_thetaOdd hinv (1 / 2)
    rw [show ((1 / 2 : ℂ) + 1) / 2 = ((3 / 4 : ℝ) : ℂ) by norm_num] at hM1 hM2
    simpa only [centralAFEWeight_of_odd ho, centralAFEWeightOdd_eq_tail] using
      hasSum_LFunction_half_aux hχ hne (a := 3 / 4) (by norm_num) (by norm_num) (p := 1)
        (by norm_num) hM1 hM2.1
        (fun t ht ↦ by rw [show 2 * (3 / 4 : ℝ) = 3 / 2 by norm_num]; exact thetaOdd_inv hχ ho ht)
        (fun t ht ↦ ((hasSum_nat_thetaOdd ho ht).add
          ((hasSum_nat_thetaOdd hinv ht).mul_left χ.rootNumber)).congr_fun fun _ ↦ by ring)
        (by omega) (by rw [χ.LFunction_eq_completed_div_gammaFactor (1 / 2) (.inl (by norm_num)),
          ho.gammaFactor_def]; congr 2; norm_num)

/-- **Central-point approximate functional equation** (`tsum` form): for every nonprincipal
primitive Dirichlet character `χ` modulo `N`, `χ.LFunction (1 / 2)` equals the series weighted by
`centralAFEWeight χ (n * √(π / N))`. -/
theorem IsPrimitive.LFunction_half_eq_tsum {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) : χ.LFunction (1 / 2) =
      ∑' n : ℕ, (χ n + χ.rootNumber * χ⁻¹ n) / ((Real.sqrt n : ℝ) : ℂ) *
        ((centralAFEWeight χ (n * Real.sqrt (Real.pi / N)) : ℝ) : ℂ) :=
  (hχ.hasSum_LFunction_half hne).tsum_eq.symm

/-- **Central conjugate symmetry**: for every nonprincipal primitive Dirichlet character `χ`
modulo `N`, `χ.LFunction (1 / 2) = χ.rootNumber * star (χ.LFunction (1 / 2))`. -/
theorem IsPrimitive.LFunction_half_eq_rootNumber_mul_conj {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    χ.LFunction (1 / 2) = χ.rootNumber * star (χ.LFunction (1 / 2)) := by
  have hsum := hχ.hasSum_LFunction_half hne
  have hε : χ.rootNumber * star χ.rootNumber = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      DirichletCharacter.norm_rootNumber hχ, one_pow, Complex.ofReal_one]
  have hreal (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  refine (hsum.congr_fun fun n ↦ ?_).unique (hsum.star.mul_left χ.rootNumber)
  simp only [star_mul, star_div₀, star_add, MulChar.star_apply', inv_inv, hreal]
  linear_combination (χ n / ((Real.sqrt n : ℝ) : ℂ) *
    ((centralAFEWeight χ (n * Real.sqrt (Real.pi / N)) : ℝ) : ℂ)) * hε

end CentralAFE

/-! ### Truncated tail bound at length $Y \ge N^{3/4}$ -/

section Truncation

/-- **Truncated central-point approximate functional equation**: there is an absolute constant
`C > 0` such that for every nonprincipal primitive Dirichlet character `χ` modulo `N` and every
cutoff `Y ≥ N ^ (3 / 4)`, truncating the central-point approximate functional equation to
`1 ≤ n ≤ ⌊Y⌋₊` incurs error at most `C / N`. -/
theorem IsPrimitive.exists_norm_LFunction_half_sub_sum_Icc_le :
    ∃ C > 0, ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → χ ≠ 1 → ∀ Y : ℝ, (N : ℝ) ^ (3 / 4 : ℝ) ≤ Y →
      ‖χ.LFunction (1 / 2) -
        ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          (χ n + χ.rootNumber * χ⁻¹ n) / ((Real.sqrt n : ℝ) : ℂ) *
            ((centralAFEWeight χ (n * Real.sqrt (Real.pi / N)) : ℝ) : ℂ)‖ ≤ C / (N : ℝ) := by
  obtain ⟨C₁, hC₁, hweight⟩ := exists_centralAFEWeight_le_mul_rpow_neg_ten
  have hs2 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  let S : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2
  have hSpos : 0 < S := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / ((1 : ℕ) : ℝ) ^ 2)
    (hs2.le_tsum 1 fun _ _ ↦ by positivity)
  refine ⟨2 * C₁ * S / Real.pi ^ 5, by positivity, fun {N} _ χ hχ hne Y hY ↦ ?_⟩
  let a : ℕ → ℂ := fun n ↦ (χ n + χ.rootNumber * χ⁻¹ n) / ((Real.sqrt n : ℝ) : ℂ) *
    ((centralAFEWeight χ (n * Real.sqrt (Real.pi / N)) : ℝ) : ℂ)
  have hsum : HasSum a (χ.LFunction (1 / 2)) := hχ.hasSum_LFunction_half hne
  let M : ℕ := ⌊Y⌋₊
  have hdiff : χ.LFunction (1 / 2) - ∑ n ∈ Finset.Icc 1 M, a n = ∑' k : ℕ, a (k + (M + 1)) := by
    have hIcc : ∑ n ∈ Finset.Icc 1 M, a n = ∑ n ∈ Finset.range (M + 1), a n := by
      rw [show Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) by
          ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), show a 0 = 0 by simp [a], zero_add]
    rw [hIcc, ← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add (M + 1)]; ring
  rw [hdiff]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN34_pos : (0 : ℝ) < (N : ℝ) ^ (3 / 4 : ℝ) := rpow_pos_of_pos hNpos _
  have hM_gt : Y < (M + 1 : ℕ) := by simpa [M] using Nat.lt_floor_add_one Y
  have hterm_le (k : ℕ) : ‖a (k + (M + 1))‖ ≤
      (2 * C₁ / (Real.pi ^ 5 * (N : ℝ))) * ((1 : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 2) := by
    set n : ℕ := k + (M + 1)
    have hn_ge : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) :=
      hY.trans (hM_gt.trans_le (by exact_mod_cast Nat.le_add_left (M + 1) k)).le
    have hn_pos : (0 : ℝ) < n := hN34_pos.trans_le hn_ge
    have hsqrt1 : 1 ≤ Real.sqrt n := Real.sqrt_one ▸
      Real.sqrt_le_sqrt ((one_le_rpow hN1 (by norm_num)).trans hn_ge)
    have hypos : 0 < (n : ℝ) * Real.sqrt (Real.pi / N) :=
      mul_pos hn_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos hNpos))
    have hy10 : ((n : ℝ) * Real.sqrt (Real.pi / N)) ^ (-(10 : ℝ)) =
        (N : ℝ) ^ 5 / (Real.pi ^ 5 * (n : ℝ) ^ 10) := by
      rw [rpow_neg hypos.le, show (10 : ℝ) = (10 : ℕ) by norm_num, rpow_natCast, mul_pow,
        show Real.sqrt (Real.pi / N) ^ 10 = (Real.sqrt (Real.pi / N) ^ 2) ^ 5 by ring,
        Real.sq_sqrt (by positivity), div_pow]
      field_simp [hNpos.ne', Real.pi_ne_zero, hn_pos.ne']
    have hN6 : (N : ℝ) ^ 6 ≤ (n : ℝ) ^ 8 := by
      have h8 := pow_le_pow_left₀ hN34_pos.le hn_ge 8
      rwa [← rpow_natCast ((N : ℝ) ^ (3 / 4 : ℝ)) 8, ← rpow_mul hNpos.le,
        show (3 / 4 : ℝ) * (8 : ℕ) = (6 : ℕ) by norm_num, rpow_natCast] at h8
    have hwnonneg := centralAFEWeight_nonneg χ ((n : ℝ) * Real.sqrt (Real.pi / N))
    calc ‖a n‖ = ‖χ n + χ.rootNumber * χ⁻¹ n‖ / Real.sqrt n *
            centralAFEWeight χ ((n : ℝ) * Real.sqrt (Real.pi / N)) := by
          simp only [a, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hwnonneg]
      _ ≤ 2 * (C₁ * ((n : ℝ) * Real.sqrt (Real.pi / N)) ^ (-(10 : ℝ))) :=
          mul_le_mul ((div_le_self (norm_nonneg _) hsqrt1).trans
            (norm_char_add_rootNumber_mul_inv_le hχ n)) (hweight χ _ hypos) hwnonneg (by positivity)
      _ = (2 * C₁ / (Real.pi ^ 5 * (n : ℝ) ^ 2)) * ((N : ℝ) ^ 5 / (n : ℝ) ^ 8) := by rw [hy10]; ring
      _ ≤ (2 * C₁ / (Real.pi ^ 5 * (n : ℝ) ^ 2)) * ((N : ℝ) ^ 5 / (N : ℝ) ^ 6) := by gcongr
      _ = (2 * C₁ / (Real.pi ^ 5 * (N : ℝ))) * ((1 : ℝ) / (n : ℝ) ^ 2) := by
          field_simp [hNpos.ne', Real.pi_ne_zero, hn_pos.ne']
  have hs_shift : Summable fun k : ℕ ↦
      (2 * C₁ / (Real.pi ^ 5 * (N : ℝ))) * ((1 : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff (M + 1)).mpr hs2).mul_left _
  have hnorm_le := (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    hterm_le hs_shift)).trans (Summable.tsum_le_tsum hterm_le
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hs_shift) hs_shift)
  have htail_le : ∑' k : ℕ, (1 : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 2 ≤ S := by
    linarith [hs2.sum_add_tsum_nat_add (M + 1), Finset.sum_nonneg (s := Finset.range (M + 1))
      (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) fun _ _ ↦ by positivity]
  calc ‖∑' k : ℕ, a (k + (M + 1))‖
      ≤ (2 * C₁ / (Real.pi ^ 5 * (N : ℝ))) * ∑' k : ℕ, (1 : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 2 := by
        simpa [tsum_mul_left] using hnorm_le
    _ ≤ (2 * C₁ / (Real.pi ^ 5 * (N : ℝ))) * S := mul_le_mul_of_nonneg_left htail_le (by positivity)
    _ = (2 * C₁ * S / Real.pi ^ 5) / (N : ℝ) := by ring

end Truncation

/-! ### Non-vacuity witnesses on nontrivial moduli -/

section Witnesses

open TauCeti.Multiquadratic

private lemma exists_oddPrime_witness {p : ℕ} (hp : p.Prime) (hodd : _root_.Odd p) {D : ℤ}
    (hDp : oddPrimeDiscriminant p = D) (hD1 : D ≠ 1) (habs : D.natAbs = p) :
    ∃ χ : DirichletCharacter ℂ p, χ.IsPrimitive ∧ χ ≠ 1 ∧ χ (-1) = (D.sign : ℂ) := by
  have hD : Int.IsFundamentalDiscr D :=
    (isPrimeDiscriminant_iff.mpr (Or.inr ⟨p, hp, hodd, hDp.symm⟩)).isFundamentalDiscr
  subst habs; let χ : DirichletCharacter ℂ D.natAbs := fundamentalDiscriminantCharCast ℂ D hD
  refine ⟨χ, isPrimitive_fundamentalDiscriminantCharCast hD,
    fun h1 ↦ hD1 ((fundamentalDiscriminantCharCast_eq_one_iff (R := ℂ) hD).mp h1), ?_⟩
  simp [χ, fundamentalDiscriminantChar_neg_one]

/-- Odd non-vacuity witness: the primitive quadratic character modulo `3` (attached to discriminant
`-3`) is nonprincipal, odd, satisfies the central-point approximate functional equation at `1 / 2`,
and obeys the unit and exponential bounds for `centralAFEWeight`. -/
theorem exists_primitive_mod_three_odd_centralAFE :
    ∃ χ : DirichletCharacter ℂ 3, χ.IsPrimitive ∧ χ ≠ 1 ∧ χ.Odd ∧ centralAFEWeight χ 0 = 1 ∧
      centralAFEWeight χ 1 ≤ (Real.Gamma (3 / 4))⁻¹ * Real.exp (-1) ∧
      HasSum (fun n : ℕ ↦ (χ n + χ.rootNumber * χ⁻¹ n) / ((Real.sqrt n : ℝ) : ℂ) *
        ((centralAFEWeight χ (n * Real.sqrt (Real.pi / 3)) : ℝ) : ℂ)) (χ.LFunction (1 / 2)) := by
  have h3 := oddPrimeDiscriminant_of_mod_four_eq_three (p := 3) (by norm_num)
  obtain ⟨χ, hprim, hne, hneg⟩ := exists_oddPrime_witness (by norm_num) (Nat.odd_iff.mpr rfl) h3
    (by norm_num) rfl
  have hodd : χ.Odd := by rw [DirichletCharacter.Odd, hneg]; norm_num
  refine ⟨χ, hprim, hne, hodd, centralAFEWeight_zero χ, ?_,
    by simpa using hprim.hasSum_LFunction_half hne⟩
  rw [centralAFEWeight_of_odd hodd]
  simpa only [one_pow] using centralAFEWeightOdd_le_exp_of_one_le le_rfl

/-- Even non-vacuity witness: the primitive quadratic character modulo `5` (attached to discriminant
`5`) is nonprincipal, even, satisfies the central-point approximate functional equation at `1 / 2`,
and obeys the unit and exponential bounds for `centralAFEWeight`. -/
theorem exists_primitive_mod_five_even_centralAFE :
    ∃ χ : DirichletCharacter ℂ 5, χ.IsPrimitive ∧ χ ≠ 1 ∧ χ.Even ∧ centralAFEWeight χ 0 = 1 ∧
      centralAFEWeight χ 1 ≤ (Real.Gamma (1 / 4))⁻¹ * Real.exp (-1) ∧
      HasSum (fun n : ℕ ↦ (χ n + χ.rootNumber * χ⁻¹ n) / ((Real.sqrt n : ℝ) : ℂ) *
        ((centralAFEWeight χ (n * Real.sqrt (Real.pi / 5)) : ℝ) : ℂ)) (χ.LFunction (1 / 2)) := by
  have h5 := oddPrimeDiscriminant_of_mod_four_eq_one (p := 5) (by norm_num)
  obtain ⟨χ, hprim, hne, hneg⟩ := exists_oddPrime_witness (by norm_num) (Nat.odd_iff.mpr rfl) h5
    (by norm_num) rfl
  have heven : χ.Even := by rw [DirichletCharacter.Even, hneg]; norm_num
  refine ⟨χ, hprim, hne, heven, centralAFEWeight_zero χ, ?_,
    by simpa using hprim.hasSum_LFunction_half hne⟩
  rw [centralAFEWeight_of_even heven]
  simpa only [one_pow] using centralAFEWeightEven_le_exp_of_one_le le_rfl

end Witnesses

end DirichletCharacter
