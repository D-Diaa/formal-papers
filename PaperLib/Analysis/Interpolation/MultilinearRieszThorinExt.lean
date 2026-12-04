module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Multilinear.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic

/-!
# Multilinear Riesz–Thorin Interpolation on Finite `PiLp` Spaces

This module develops multilinear Riesz–Thorin complex and real interpolation for multilinear forms
on finite-dimensional `L^p` product spaces `PiLp (p j) (fun _ : ι j ↦ 𝕜)` over `𝕜 ∈ {ℝ, ℂ}`
(`RCLike 𝕜`), covering all Banach-range exponents `1 ≤ p j ≤ ∞` (including the endpoint `p j = ⊤`):

1. **Multilinear operator norm (`MultilinearMap.finiteMultilinearNorm`)**: defines the operator
   norm of `T : (∀ j : Fin m, ι j → 𝕜) →ₘₗ[𝕜] 𝕜` with respect to an `m`-tuple of
   exponents `p : Fin m → ℝ≥0∞` as the supremum of `‖T x‖` over the unit ball
   `∀ j, ‖WithLp.toLp (p j) (x j)‖ ≤ 1`, and establishes nonnegativity, supremum characterization,
   and multilinear boundedness
   `‖T x‖ ≤ finiteMultilinearNorm p T * ∏ j, ‖WithLp.toLp (p j) (x j)‖`.
2. **Complex multilinear Riesz–Thorin
   (`MultilinearMap.finiteMultilinearNorm_le_rpow_mul_rpow_complex`)**: proves the sharp
   log-convex bound
   `finiteMultilinearNorm p T ≤ finiteMultilinearNorm p₀ T ^ (1 - θ) *`
   `finiteMultilinearNorm p₁ T ^ θ`
   for `(p j)⁻¹.toReal = (1 - θ) * (p₀ j)⁻¹.toReal + θ * (p₁ j)⁻¹.toReal` (`1 ≤ p₀ j, p₁ j, p j`,
   `θ ∈ Set.Icc 0 1`) via Hadamard's three-lines theorem
   (`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`) applied to an entire
   analytic family built from `powSign`.
3. **Complexification and real multilinear Riesz–Thorin
   (`MultilinearMap.complexifyMultilinear`,
   `MultilinearMap.finiteMultilinearNorm_le_two_pow_mul_rpow_mul_rpow_real`)**: extends any real
   `m`-linear form `T` to a complex `m`-linear form by decomposing each argument into real and
   imaginary parts (`2 ^ m` terms), proves
   `finiteMultilinearNorm p (complexifyMultilinear T) ≤ (2 : ℝ) ^ m * finiteMultilinearNorm p T`,
   and deduces real multilinear Riesz–Thorin with constant `2 ^ m`.
4. **Three-point convex combination interpolation
   (`MultilinearMap.finiteMultilinearNorm_le_two_pow_mul_three_point_real`)**: iterates complex
   interpolation on `complexifyMultilinear T` before passing back to `ℝ` to preserve the sharp
   real-to-complex constant `(2 : ℝ) ^ m` for convex combinations of three exponent tuples.

## Main declarations

- `MultilinearMap.finiteMultilinearNorm`: operator norm of a multilinear form on finite `PiLp`
  spaces, with API `finiteMultilinearNorm_def`, `finiteMultilinearNorm_nonneg`,
  `finiteMultilinearNorm_le_iff`, and `norm_apply_le_finiteMultilinearNorm_mul_prod`.
- `MultilinearMap.finiteMultilinearNorm_le_rpow_mul_rpow_complex`: sharp complex multilinear
  Riesz–Thorin interpolation inequality on finite `PiLp` spaces.
- `MultilinearMap.complexifyMultilinear`, `MultilinearMap.complexifyMultilinear_apply`,
  `MultilinearMap.complexifyMultilinear_ofReal`,
  `MultilinearMap.finiteMultilinearNorm_complexifyMultilinear_le`: complexification of a real
  multilinear form and its `2 ^ m` operator-norm bound.
- `MultilinearMap.finiteMultilinearNorm_le_two_pow_mul_rpow_mul_rpow_real`: real multilinear
  Riesz–Thorin interpolation inequality with constant `2 ^ m`.
- `MultilinearMap.finiteMultilinearNorm_le_two_pow_mul_three_point_real`: three-point convex
  combination real multilinear Riesz–Thorin inequality with constant `2 ^ m`.
-/

@[expose] public section

open Complex Filter Function Set
open scoped ENNReal NNReal Real

namespace MultilinearMap

/-! ### 1. Operator Norm of a Multilinear Form on Finite `PiLp` Spaces -/

section FiniteMultilinearNorm

/-- The operator norm of a multilinear form `T : (∀ j : Fin m, ι j → 𝕜) →ₘₗ[𝕜] 𝕜`
with respect to the `PiLp (p j)` norms on the `m` coordinate spaces. -/
noncomputable def finiteMultilinearNorm {m : ℕ} {ι : Fin m → Type*} [∀ j, Fintype (ι j)]
    {𝕜 : Type*} [RCLike 𝕜] (p : Fin m → ℝ≥0∞)
    (T : MultilinearMap (RingHom.id 𝕜) (fun j : Fin m ↦ (ι j → 𝕜)) 𝕜) : ℝ :=
  sSup {r : ℝ | ∃ x : ∀ j, ι j → 𝕜,
    (∀ j, ‖(WithLp.toLp (p j) (x j) : PiLp (p j) (fun _ : ι j ↦ 𝕜))‖ ≤ 1) ∧ r = ‖T x‖}

theorem finiteMultilinearNorm_def {m : ℕ} {ι : Fin m → Type*} [∀ j, Fintype (ι j)]
    {𝕜 : Type*} [RCLike 𝕜] (p : Fin m → ℝ≥0∞)
    (T : MultilinearMap (RingHom.id 𝕜) (fun j : Fin m ↦ (ι j → 𝕜)) 𝕜) :
    finiteMultilinearNorm p T = sSup {r : ℝ | ∃ x : ∀ j, ι j → 𝕜,
      (∀ j, ‖(WithLp.toLp (p j) (x j) : PiLp (p j) (fun _ : ι j ↦ 𝕜))‖ ≤ 1) ∧ r = ‖T x‖} :=
  rfl

theorem finiteMultilinearNorm_nonneg {m : ℕ} {ι : Fin m → Type*} [∀ j, Fintype (ι j)]
    {𝕜 : Type*} [RCLike 𝕜] (p : Fin m → ℝ≥0∞)
    (T : MultilinearMap (RingHom.id 𝕜) (fun j : Fin m ↦ (ι j → 𝕜)) 𝕜) :
    0 ≤ finiteMultilinearNorm p T := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, _, rfl⟩
  exact norm_nonneg _

private lemma apply_eq_sum_basis {m : ℕ} {ι : Fin m → Type*} [∀ j, Fintype (ι j)]
    [∀ j, DecidableEq (ι j)]
    {𝕜 : Type*} [RCLike 𝕜] (T : MultilinearMap (RingHom.id 𝕜) (fun j : Fin m ↦ (ι j → 𝕜)) 𝕜)
    (x : ∀ j, ι j → 𝕜) :
    T x = ∑ σ : ∀ j, ι j,
      (∏ j, x j (σ j)) * T (fun j i ↦ if i = σ j then (1 : 𝕜) else 0) := by
  have hx : (fun j ↦ x j) =
      fun j ↦ ∑ i : ι j, x j i • fun i' : ι j ↦ if i' = i then (1 : 𝕜) else 0 := by
    ext j i'
    simp
  change T (fun j ↦ x j) = _
  rw [hx, T.map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [T.map_smul_univ (fun j ↦ x j (σ j)) (fun j i ↦ if i = σ j then (1 : 𝕜) else 0)]
  simp only [RingHom.id_apply, smul_eq_mul]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))) hs0 (ha0.trans hag)

private lemma finiteMultilinearNorm_bddAbove {m : ℕ} {ι : Fin m → Type*} [∀ j, Fintype (ι j)]
    {𝕜 : Type*} [RCLike 𝕜] {p : Fin m → ℝ≥0∞} (hp : ∀ j, 1 ≤ p j)
    (T : MultilinearMap (RingHom.id 𝕜) (fun j : Fin m ↦ (ι j → 𝕜)) 𝕜) :
    BddAbove {r : ℝ | ∃ x : ∀ j, ι j → 𝕜,
      (∀ j, ‖(WithLp.toLp (p j) (x j) : PiLp (p j) (fun _ : ι j ↦ 𝕜))‖ ≤ 1) ∧ r = ‖T x‖} := by
  classical
  refine ⟨∑ σ : ∀ j, ι j, ‖T (fun j i ↦ if i = σ j then (1 : 𝕜) else 0)‖, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  rw [apply_eq_sum_basis]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  rw [norm_mul, norm_prod]
  have hprod : ∏ j : Fin m, ‖x j (σ j)‖ ≤ 1 := by
    simpa using prod_le_prod_nonneg Finset.univ (fun j : Fin m ↦ ‖x j (σ j)‖) (fun _ ↦ 1)
      (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
        have : Fact (1 ≤ p j) := ⟨hp j⟩
        exact (PiLp.norm_apply_le
          (WithLp.toLp (p j) (x j) : PiLp (p j) (fun _ : ι j ↦ 𝕜)) (σ j)).trans (hx j)
  exact mul_le_of_le_one_left (norm_nonneg _) hprod

private lemma zero_mem_unitBall {m : ℕ} {ι : Fin m → Type*} [∀ j, Fintype (ι j)]
    {𝕜 : Type*} [RCLike 𝕜] {p : Fin m → ℝ≥0∞} (hp : ∀ j, 1 ≤ p j) (j : Fin m) :
    ‖(WithLp.toLp (p j) (0 : ι j → 𝕜) : PiLp (p j) (fun _ : ι j ↦ 𝕜))‖ ≤ 1 := by
  have : Fact (1 ≤ p j) := ⟨hp j⟩
  rw [WithLp.toLp_zero, norm_zero]
  exact zero_le_one

theorem finiteMultilinearNorm_le_iff {m : ℕ} {ι : Fin m → Type*} [∀ j, Fintype (ι j)]
    {𝕜 : Type*} [RCLike 𝕜] {p : Fin m → ℝ≥0∞} (hp : ∀ j, 1 ≤ p j)
    (T : MultilinearMap (RingHom.id 𝕜) (fun j : Fin m ↦ (ι j → 𝕜)) 𝕜) {C : ℝ} :
    finiteMultilinearNorm p T ≤ C ↔
      ∀ x : ∀ j, ι j → 𝕜,
        (∀ j, ‖(WithLp.toLp (p j) (x j) : PiLp (p j) (fun _ : ι j ↦ 𝕜))‖ ≤ 1) → ‖T x‖ ≤ C := by
  constructor
  · intro hT x hx
    exact (le_csSup (finiteMultilinearNorm_bddAbove hp T) ⟨x, hx, rfl⟩).trans hT
  · intro h
    refine csSup_le ⟨‖T 0‖, 0, zero_mem_unitBall hp, rfl⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    exact h x hx

theorem norm_apply_le_finiteMultilinearNorm_mul_prod {m : ℕ} {ι : Fin m → Type*}
    [∀ j, Fintype (ι j)] {𝕜 : Type*} [RCLike 𝕜] {p : Fin m → ℝ≥0∞} (hp : ∀ j, 1 ≤ p j)
    (T : MultilinearMap (RingHom.id 𝕜) (fun j : Fin m ↦ (ι j → 𝕜)) 𝕜) (x : ∀ j, ι j → 𝕜) :
    ‖T x‖ ≤ finiteMultilinearNorm p T *
      ∏ j, ‖(WithLp.toLp (p j) (x j) : PiLp (p j) (fun _ : ι j ↦ 𝕜))‖ := by
  have hfact : ∀ j, Fact (1 ≤ p j) := fun j ↦ ⟨hp j⟩
  let n : Fin m → ℝ := fun j ↦
    have := hfact j
    ‖(WithLp.toLp (p j) (x j) : PiLp (p j) (fun _ : ι j ↦ 𝕜))‖
  have hn_nonneg : ∀ j, 0 ≤ n j := fun j ↦ by
    dsimp only [n]
    exact norm_nonneg _
  by_cases hzero : ∃ j, n j = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have : Fact (1 ≤ p j₀) := ⟨hp j₀⟩
    have hxj₀ : x j₀ = 0 := by
      ext i
      have hle : ‖x j₀ i‖ ≤ 0 := by
        calc
          ‖x j₀ i‖ ≤ ‖(WithLp.toLp (p j₀) (x j₀) : PiLp (p j₀) (fun _ : ι j₀ ↦ 𝕜))‖ :=
            PiLp.norm_apply_le (WithLp.toLp (p j₀) (x j₀) : PiLp (p j₀) (fun _ : ι j₀ ↦ 𝕜)) i
          _ = 0 := hj₀
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw [T.map_coord_zero j₀ hxj₀, norm_zero]
    exact mul_nonneg (finiteMultilinearNorm_nonneg p T) (Finset.prod_nonneg fun j _ ↦ hn_nonneg j)
  · push Not at hzero
    let y : ∀ j, ι j → 𝕜 := fun j ↦ algebraMap ℝ 𝕜 (n j)⁻¹ • x j
    have hy_norm : ∀ j, ‖(WithLp.toLp (p j) (y j) : PiLp (p j) (fun _ : ι j ↦ 𝕜))‖ ≤ 1 := by
      intro j
      have : Fact (1 ≤ p j) := ⟨hp j⟩
      change ‖algebraMap ℝ 𝕜 (n j)⁻¹ •
        (WithLp.toLp (p j) (x j) : PiLp (p j) (fun _ : ι j ↦ 𝕜))‖ ≤ 1
      rw [norm_smul, norm_algebraMap', Real.norm_of_nonneg (inv_nonneg.mpr (hn_nonneg j)),
        inv_mul_cancel₀ (hzero j)]
    have hTy : ‖T y‖ ≤ finiteMultilinearNorm p T :=
      le_csSup (finiteMultilinearNorm_bddAbove hp T) ⟨y, hy_norm, rfl⟩
    have hx_eq : x = fun j ↦ algebraMap ℝ 𝕜 (n j) • y j := by
      ext j i
      simp only [y, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (hzero j), map_one, one_mul]
    calc
      ‖T x‖ = ‖T (fun j ↦ algebraMap ℝ 𝕜 (n j) • y j)‖ := by rw [← hx_eq]
      _ = ‖(∏ j, algebraMap ℝ 𝕜 (n j)) • T y‖ := by rw [T.map_smul_univ]; rfl
      _ = (∏ j, n j) * ‖T y‖ := by
        rw [norm_smul, norm_prod]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [norm_algebraMap', Real.norm_of_nonneg (hn_nonneg j)]
      _ ≤ (∏ j, n j) * finiteMultilinearNorm p T :=
        mul_le_mul_of_nonneg_left hTy (Finset.prod_nonneg fun j _ ↦ hn_nonneg j)
      _ = finiteMultilinearNorm p T * ∏ j, n j := mul_comm _ _

end FiniteMultilinearNorm

/-! ### 2. Complex Multilinear Riesz–Thorin Interpolation -/

section ComplexRieszThorin

private noncomputable def powSign (w c : ℂ) : ℂ :=
  if c = 0 then 0 else (c / (‖c‖ : ℂ)) * Complex.exp (w * (Real.log ‖c‖ : ℂ))

private lemma differentiable_powSign (c : ℂ) : Differentiable ℂ (fun w ↦ powSign w c) := by
  unfold powSign
  split_ifs with hc
  · exact differentiable_const 0
  · exact ((differentiable_id.mul_const _).cexp).const_mul _

private lemma differentiable_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun z ↦ ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have h1 : Differentiable ℂ (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Differentiable ℂ (fun z ↦ ∏ i ∈ s, f i z) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.mul h2 using 1
    ext z
    exact Finset.prod_insert ha

private lemma powSign_one (c : ℂ) : powSign 1 c = c := by
  unfold powSign
  split_ifs with hc
  · exact hc.symm
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hnorm_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [one_mul, ← Complex.ofReal_exp, Real.exp_log hpos, div_mul_cancel₀ c hnorm_ne]

private lemma norm_powSign_of_ne_zero (w : ℂ) {c : ℂ} (hc : c ≠ 0) :
    ‖powSign w c‖ = ‖c‖ ^ w.re := by
  simp only [powSign, hc, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg c), div_self (norm_ne_zero_iff.mpr hc), one_mul,
    Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hc), mul_comm]

private lemma norm_powSign_of_re_pos {w : ℂ} (hw : 0 < w.re) (c : ℂ) :
    ‖powSign w c‖ = ‖c‖ ^ w.re := by
  by_cases hc : c = 0
  · subst hc
    simp [powSign, Real.zero_rpow hw.ne']
  · exact norm_powSign_of_ne_zero w hc

private lemma norm_powSign_le_max (c : ℂ) {M : ℝ} {w : ℂ}
    (hw0 : 0 ≤ w.re) (hwM : w.re ≤ M) :
    ‖powSign w c‖ ≤ max 1 (‖c‖ ^ M) := by
  by_cases hc : c = 0
  · subst hc
    simp only [powSign, ↓reduceIte, norm_zero, le_max_iff]
    exact Or.inl zero_le_one
  · rw [norm_powSign_of_ne_zero w hc, le_max_iff]
    rcases le_total ‖c‖ 1 with hle | hge
    · exact Or.inl (Real.rpow_le_one (norm_nonneg c) hle hw0)
    · exact Or.inr (Real.rpow_le_rpow_of_exponent_le hge hwM)

private lemma ennreal_eq_of_one_le_of_inv_toReal_eq {q₁ q₂ : ℝ≥0∞}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (h : q₁⁻¹.toReal = q₂⁻¹.toReal) : q₁ = q₂ := by
  have h1 : q₁⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq₁).ne'
  have h2 : q₂⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq₂).ne'
  have hinv : q₁⁻¹ = q₂⁻¹ := (ENNReal.toReal_eq_toReal_iff' h1 h2).mp h
  simpa using congrArg Inv.inv hinv

private lemma piLp_powSign_norm_le_one {α : Type*} [Fintype α]
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {v : α → ℂ} (hv : ‖(WithLp.toLp p v : PiLp p (fun _ : α ↦ ℂ))‖ ≤ 1)
    {w : ℂ} (hw : w.re = if p⁻¹.toReal = 0 then 1 else p.toReal * q⁻¹.toReal)
    (hpq : p⁻¹.toReal = 0 → q = ⊤) :
    ‖(WithLp.toLp q (fun i ↦ powSign w (v i)) : PiLp q (fun _ : α ↦ ℂ))‖ ≤ 1 := by
  by_cases hp0 : p⁻¹.toReal = 0
  · have hqtop : q = ⊤ := hpq hp0
    have hptop : p = ⊤ := by
      have hinv : p⁻¹ = 0 := (ENNReal.toReal_eq_zero_iff _).mp hp0 |>.resolve_right
        (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp).ne')
      simpa using congrArg Inv.inv hinv
    have hw1 : w.re = 1 := by simp [hw, hp0]
    subst hqtop hptop
    rw [PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun i ↦ ?_) zero_le_one
    by_cases hvi : v i = 0
    · simp [powSign, hvi]
    · rw [PiLp.toLp_apply, norm_powSign_of_ne_zero w hvi, hw1, Real.rpow_one]
      exact (PiLp.norm_apply_le (WithLp.toLp ⊤ v : PiLp ⊤ (fun _ : α ↦ ℂ)) i).trans hv
  · have hpt : p ≠ ⊤ := by
      intro htop
      simp [htop] at hp0
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
    by_cases hqtop : q = ⊤
    · subst hqtop
      have hw0 : w.re = 0 := by
        rw [hw, ite_eq_right hp0]
        simp
      rw [PiLp.norm_eq_ciSup]
      refine Real.iSup_le (fun i ↦ ?_) zero_le_one
      by_cases hvi : v i = 0
      · simp [powSign, hvi]
      · rw [PiLp.toLp_apply, norm_powSign_of_ne_zero w hvi, hw0, Real.rpow_zero]
    · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqtop
      have hw_re : w.re = p.toReal * (q.toReal)⁻¹ := by
        rw [hw, ite_eq_right hp0, ENNReal.toReal_inv]
      have hw_pos : 0 < w.re := by
        rw [hw_re]
        exact mul_pos hp_pos (inv_pos.mpr hq_pos)
      rw [PiLp.norm_eq_sum hq_pos]
      have hsum_le : ∑ i : α, ‖v i‖ ^ p.toReal ≤ 1 := by
        rw [PiLp.norm_eq_sum hp_pos] at hv
        have hnonneg : 0 ≤ ∑ i : α, ‖v i‖ ^ p.toReal :=
          Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _
        calc
          ∑ i : α, ‖v i‖ ^ p.toReal
            = ((∑ i : α, ‖v i‖ ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal := by
              rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
          _ ≤ (1 : ℝ) ^ p.toReal := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) hv hp_pos.le
          _ = 1 := Real.one_rpow _
      have hsum_eq :
          ∑ i : α,
            ‖(WithLp.toLp q (fun i ↦ powSign w (v i)) : PiLp q (fun _ : α ↦ ℂ)) i‖ ^ q.toReal =
            ∑ i : α, ‖v i‖ ^ p.toReal := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PiLp.toLp_apply, norm_powSign_of_re_pos hw_pos,
          ← Real.rpow_mul (norm_nonneg _), hw_re, mul_assoc,
          inv_mul_cancel₀ hq_pos.ne', mul_one]
      rw [hsum_eq]
      exact Real.rpow_le_one (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hsum_le (one_div_nonneg.mpr hq_pos.le)

/-- **Complex Multilinear Riesz–Thorin Interpolation** on finite `PiLp` spaces. -/
theorem finiteMultilinearNorm_le_rpow_mul_rpow_complex
    {m : ℕ} {ι : Fin m → Type*} [∀ j, Fintype (ι j)]
    (T : MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ (ι j → ℂ)) ℂ)
    {p₀ p₁ p : Fin m → ℝ≥0∞}
    (hp₀ : ∀ j, 1 ≤ p₀ j) (hp₁ : ∀ j, 1 ≤ p₁ j) (hp : ∀ j, 1 ≤ p j)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp_interp : ∀ j, (p j)⁻¹.toReal = (1 - θ) * (p₀ j)⁻¹.toReal + θ * (p₁ j)⁻¹.toReal) :
    finiteMultilinearNorm p T ≤
      finiteMultilinearNorm p₀ T ^ (1 - θ) * finiteMultilinearNorm p₁ T ^ θ := by
  classical
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · have hp_eq : p = p₀ := funext fun j ↦
      ennreal_eq_of_one_le_of_inv_toReal_eq (hp j) (hp₀ j) (by simpa using hp_interp j)
    subst hp_eq
    simp
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
  · have hp_eq : p = p₁ := funext fun j ↦
      ennreal_eq_of_one_le_of_inv_toReal_eq (hp j) (hp₁ j) (by simpa using hp_interp j)
    subst hp_eq
    simp
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1
  refine (finiteMultilinearNorm_le_iff hp T).mpr fun x hx ↦ ?_
  let expo : Fin m → ℂ → ℂ := fun j z ↦
    if (p j)⁻¹.toReal = 0 then 1
    else ((p j).toReal : ℂ) *
      ((1 - z) * ((p₀ j)⁻¹.toReal : ℂ) + z * ((p₁ j)⁻¹.toReal : ℂ))
  let Φ : ℂ → ℂ := fun z ↦ T (fun j i ↦ powSign (expo j z) (x j i))
  have hexpo_diff : ∀ j, Differentiable ℂ (expo j) := by
    intro j
    dsimp only [expo]
    split_ifs
    · exact differentiable_const 1
    · exact (((differentiable_const 1 |>.sub differentiable_id).mul_const _).add
        (differentiable_id.mul_const _)).const_mul _
  have hΦ_diff : Differentiable ℂ Φ := by
    have hΦ_eq : Φ = fun z ↦ ∑ σ : ∀ j, ι j,
        (∏ j, powSign (expo j z) (x j (σ j))) *
          T (fun j i ↦ if i = σ j then (1 : ℂ) else 0) := by
      ext z
      exact apply_eq_sum_basis T _
    rw [hΦ_eq]
    refine Differentiable.fun_sum fun σ _ ↦ Differentiable.mul_const ?_ _
    refine differentiable_finset_prod Finset.univ _ fun j _ ↦ ?_
    exact (differentiable_powSign (x j (σ j))).comp (hexpo_diff j)
  have hΦ_θ : Φ (θ : ℂ) = T x := by
    dsimp only [Φ]
    congr 1
    ext j i
    have hexpo_θ : expo j (θ : ℂ) = 1 := by
      dsimp only [expo]
      split_ifs with hpj
      · rfl
      · have h_id : (1 - (θ : ℂ)) * ((p₀ j)⁻¹.toReal : ℂ) + (θ : ℂ) * ((p₁ j)⁻¹.toReal : ℂ) =
            ((p j)⁻¹.toReal : ℂ) := by
          exact_mod_cast (hp_interp j).symm
        rw [h_id, ENNReal.toReal_inv, Complex.ofReal_inv, mul_inv_cancel₀]
        have hpt : p j ≠ ⊤ := fun htop ↦ by simp [htop] at hpj
        have hp_pos : 0 < (p j).toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (hp j)).ne' hpt
        exact Complex.ofReal_ne_zero.mpr hp_pos.ne'
    rw [hexpo_θ, powSign_one]
  have hΦ_bdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    let M : Fin m → ℝ := fun j ↦
      max 1 ((p j).toReal * ((p₀ j)⁻¹.toReal + (p₁ j)⁻¹.toReal))
    refine ⟨∑ σ : ∀ j, ι j,
      (∏ j, max 1 (‖x j (σ j)‖ ^ M j)) *
        ‖T (fun j i ↦ if i = σ j then (1 : ℂ) else 0)‖, ?_⟩
    rintro r ⟨z, hz, rfl⟩
    dsimp only [Function.comp_apply, Φ]
    rw [apply_eq_sum_basis T]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_right
      (prod_le_prod_nonneg Finset.univ _ _ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_)
      (norm_nonneg _)
    refine norm_powSign_le_max (x j (σ j)) ?_ ?_
    · dsimp only [expo]
      split_ifs
      · simp
      · simp only [mul_re, ofReal_re, ofReal_im, sub_re, one_re, add_re, mul_zero, zero_mul,
          sub_zero]
        have := hz.1
        have := hz.2
        positivity
    · dsimp only [expo]
      split_ifs
      · simp [M]
      · simp only [mul_re, ofReal_re, ofReal_im, sub_re, one_re, add_re, mul_zero, zero_mul,
          sub_zero]
        refine le_trans ?_ (le_max_right _ _)
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h1 : (1 - z.re) * (p₀ j)⁻¹.toReal ≤ 1 * (p₀ j)⁻¹.toReal :=
          mul_le_mul_of_nonneg_right (sub_le_self 1 hz.1) ENNReal.toReal_nonneg
        have h2 : z.re * (p₁ j)⁻¹.toReal ≤ 1 * (p₁ j)⁻¹.toReal :=
          mul_le_mul_of_nonneg_right hz.2 ENNReal.toReal_nonneg
        linarith
  have hΦ_left : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ finiteMultilinearNorm p₀ T := by
    intro z hz
    have hz0 : z.re = 0 := hz
    refine le_csSup (finiteMultilinearNorm_bddAbove hp₀ T) ⟨_, fun j ↦ ?_, rfl⟩
    refine piLp_powSign_norm_le_one (hp j) (hp₀ j) (hx j) ?_ ?_
    · dsimp only [expo]
      split_ifs
      · simp
      · simp [hz0]
    · intro hpj
      have hsum : (1 - θ) * (p₀ j)⁻¹.toReal + θ * (p₁ j)⁻¹.toReal = 0 := by
        rw [← hp_interp j, hpj]
      have hterm0 : (1 - θ) * (p₀ j)⁻¹.toReal = 0 :=
        le_antisymm (by nlinarith [ENNReal.toReal_nonneg (a := (p₁ j)⁻¹)]) (by positivity)
      have hp0_inv : (p₀ j)⁻¹.toReal = 0 := (mul_eq_zero.mp hterm0).resolve_left h1θ0.ne'
      have hinv : (p₀ j)⁻¹ = 0 := (ENNReal.toReal_eq_zero_iff _).mp hp0_inv |>.resolve_right
        (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le (hp₀ j)).ne')
      simpa using congrArg Inv.inv hinv
  have hΦ_right : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ finiteMultilinearNorm p₁ T := by
    intro z hz
    have hz1 : z.re = 1 := hz
    refine le_csSup (finiteMultilinearNorm_bddAbove hp₁ T) ⟨_, fun j ↦ ?_, rfl⟩
    refine piLp_powSign_norm_le_one (hp j) (hp₁ j) (hx j) ?_ ?_
    · dsimp only [expo]
      split_ifs
      · simp
      · simp [hz1]
    · intro hpj
      have hsum : (1 - θ) * (p₀ j)⁻¹.toReal + θ * (p₁ j)⁻¹.toReal = 0 := by
        rw [← hp_interp j, hpj]
      have hterm1 : θ * (p₁ j)⁻¹.toReal = 0 :=
        le_antisymm (by nlinarith [ENNReal.toReal_nonneg (a := (p₀ j)⁻¹)]) (by positivity)
      have hp1_inv : (p₁ j)⁻¹.toReal = 0 := (mul_eq_zero.mp hterm1).resolve_left hθ0.ne'
      have hinv : (p₁ j)⁻¹ = 0 := (ENNReal.toReal_eq_zero_iff _).mp hp1_inv |>.resolve_right
        (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le (hp₁ j)).ne')
      simpa using congrArg Inv.inv hinv
  have hz_mem : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp [Complex.HadamardThreeLines.verticalClosedStrip, hθ.1, hθ.2]
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (z := (θ : ℂ)) (zero_lt_one : (0 : ℝ) < 1) hz_mem
    hΦ_diff.diffContOnCl hΦ_bdd hΦ_left hΦ_right
  simpa [hΦ_θ] using hhad

end ComplexRieszThorin

/-! ### 3. Complexification and Real Multilinear Riesz–Thorin Interpolation -/

section RealRieszThorin

/-- Complexification of a real multilinear form
`T : MultilinearMap (RingHom.id ℝ) (fun j : Fin m ↦ (ι j → ℝ)) ℝ` obtained by expanding each complex
argument into its real and imaginary parts over all `2 ^ m` sign patterns `Fin m → Bool`. -/
noncomputable def complexifyMultilinear {m : ℕ} {ι : Fin m → Type*}
    (T : MultilinearMap (RingHom.id ℝ) (fun j : Fin m ↦ (ι j → ℝ)) ℝ) :
    MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ (ι j → ℂ)) ℂ where
  toFun x := ∑ ε : Fin m → Bool,
    (∏ j : Fin m, if ε j then Complex.I else 1) *
      (T (fun j i ↦ if ε j then (x j i).im else (x j i).re) : ℂ)
  map_update_add' {hDec} x j₀ u v := by
    have hdec_eq : hDec = instDecidableEqFin m := Subsingleton.elim _ _
    rw [hdec_eq]
    clear hdec_eq hDec
    let realSlice : (∀ j : Fin m, ι j → ℂ) → (Fin m → Bool) → ∀ j : Fin m, ι j → ℝ :=
      fun z ε j i ↦ if ε j then (z j i).im else (z j i).re
    let imagUnitWeight : (Fin m → Bool) → ℂ :=
      fun ε ↦ ∏ j : Fin m, if ε j then Complex.I else 1
    change ∑ ε : Fin m → Bool, imagUnitWeight ε *
        (T (realSlice (Function.update x j₀ (u + v)) ε) : ℂ) =
      (∑ ε : Fin m → Bool, imagUnitWeight ε *
        (T (realSlice (Function.update x j₀ u) ε) : ℂ)) +
      (∑ ε : Fin m → Bool, imagUnitWeight ε *
        (T (realSlice (Function.update x j₀ v) ε) : ℂ))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [← mul_add, ← Complex.ofReal_add]
    congr 2
    have hslice : realSlice (Function.update x j₀ (u + v)) ε =
        Function.update (realSlice x ε) j₀
          (realSlice (Function.update x j₀ u) ε j₀ + realSlice (Function.update x j₀ v) ε j₀) := by
      ext j i
      rcases eq_or_ne j j₀ with rfl | hj
      · simp only [realSlice, Function.update_self, Pi.add_apply]
        split_ifs <;> simp
      · simp [realSlice, hj]
    have hu : realSlice (Function.update x j₀ u) ε =
        Function.update (realSlice x ε) j₀ (realSlice (Function.update x j₀ u) ε j₀) := by
      ext j i
      rcases eq_or_ne j j₀ with rfl | hj
      · simp
      · simp [realSlice, hj]
    have hv : realSlice (Function.update x j₀ v) ε =
        Function.update (realSlice x ε) j₀ (realSlice (Function.update x j₀ v) ε j₀) := by
      ext j i
      rcases eq_or_ne j j₀ with rfl | hj
      · simp
      · simp [realSlice, hj]
    rw [hslice, T.map_update_add, ← hu, ← hv]
  map_update_smul' {hDec} x j₀ c u := by
    have hdec_eq : hDec = instDecidableEqFin m := Subsingleton.elim _ _
    rw [hdec_eq]
    clear hdec_eq hDec
    let realSlice : (∀ j : Fin m, ι j → ℂ) → (Fin m → Bool) → ∀ j : Fin m, ι j → ℝ :=
      fun z ε j i ↦ if ε j then (z j i).im else (z j i).re
    let imagUnitWeight : (Fin m → Bool) → ℂ :=
      fun ε ↦ ∏ j : Fin m, if ε j then Complex.I else 1
    have himag_flip : ∀ ε : Fin m → Bool,
        imagUnitWeight (Function.update ε j₀ (!ε j₀)) =
          (if ε j₀ then -Complex.I else Complex.I) * imagUnitWeight ε := by
      intro ε
      dsimp only [imagUnitWeight]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have herase :
          (∏ j ∈ Finset.univ.erase j₀, if Function.update ε j₀ (!ε j₀) j then Complex.I else 1) =
            ∏ j ∈ Finset.univ.erase j₀, if ε j then Complex.I else 1 := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [herase, Function.update_self, ← mul_assoc]
      congr 1
      cases ε j₀ <;> simp
    change ∑ ε : Fin m → Bool, imagUnitWeight ε *
        (T (realSlice (Function.update x j₀ (c • u)) ε) : ℂ) =
      c * ∑ ε : Fin m → Bool, imagUnitWeight ε *
        (T (realSlice (Function.update x j₀ u) ε) : ℂ)
    let flip : (Fin m → Bool) → (Fin m → Bool) := fun ε ↦ Function.update ε j₀ (!ε j₀)
    have hflip_inv : Function.Involutive flip := by
      intro ε
      ext j
      rcases eq_or_ne j j₀ with rfl | hj
      · simp [flip]
      · simp [flip, hj]
    have hterm : ∀ ε : Fin m → Bool,
        imagUnitWeight ε * (T (realSlice (Function.update x j₀ (c • u)) ε) : ℂ) =
          (c.re : ℂ) * (imagUnitWeight ε * (T (realSlice (Function.update x j₀ u) ε) : ℂ)) +
          ((c.im : ℂ) * Complex.I) * (imagUnitWeight (flip ε) *
            (T (realSlice (Function.update x j₀ u) (flip ε)) : ℂ)) := by
      intro ε
      have hu : realSlice (Function.update x j₀ u) ε =
          Function.update (realSlice x ε) j₀ (realSlice (Function.update x j₀ u) ε j₀) := by
        ext j i
        rcases eq_or_ne j j₀ with rfl | hj
        · simp
        · simp [realSlice, hj]
      have hu' : realSlice (Function.update x j₀ u) (flip ε) =
          Function.update (realSlice x ε) j₀ (realSlice (Function.update x j₀ u) (flip ε) j₀) := by
        ext j i
        rcases eq_or_ne j j₀ with rfl | hj
        · simp
        · simp [realSlice, flip, hj]
      have hslice : realSlice (Function.update x j₀ (c • u)) ε =
          Function.update (realSlice x ε) j₀
            (c.re • realSlice (Function.update x j₀ u) ε j₀ +
              (if ε j₀ then c.im else -c.im) •
                realSlice (Function.update x j₀ u) (flip ε) j₀) := by
        ext j i
        rcases eq_or_ne j j₀ with rfl | hj
        · simp only [realSlice, flip, Function.update_self, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          cases ε j <;> simp
          ring
        · simp [realSlice, hj]
      have hT : T (realSlice (Function.update x j₀ (c • u)) ε) =
          c.re * T (realSlice (Function.update x j₀ u) ε) +
            (if ε j₀ then c.im else -c.im) *
              T (realSlice (Function.update x j₀ u) (flip ε)) := by
        rw [hslice, T.map_update_add, T.map_update_smul, T.map_update_smul, ← hu, ← hu']
        simp [smul_eq_mul]
      rw [hT, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, mul_add,
        apply_ite (fun r : ℝ ↦ (r : ℂ)), Complex.ofReal_neg]
      have hflip_eq : imagUnitWeight (flip ε) = imagUnitWeight (Function.update ε j₀ (!ε j₀)) := rfl
      rw [hflip_eq, himag_flip ε]
      cases ε j₀ <;> simp <;> ring_nf <;> rw [Complex.I_sq] <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hbij : ∑ ε : Fin m → Bool, imagUnitWeight (flip ε) *
        (T (realSlice (Function.update x j₀ u) (flip ε)) : ℂ) =
        ∑ ε : Fin m → Bool, imagUnitWeight ε *
          (T (realSlice (Function.update x j₀ u) ε) : ℂ) :=
      Fintype.sum_bijective flip hflip_inv.bijective _ _ fun _ ↦ rfl
    rw [hbij, ← add_mul, Complex.re_add_im]

@[simp]
theorem complexifyMultilinear_apply {m : ℕ} {ι : Fin m → Type*}
    (T : MultilinearMap (RingHom.id ℝ) (fun j : Fin m ↦ (ι j → ℝ)) ℝ) (x : ∀ j : Fin m, ι j → ℂ) :
    complexifyMultilinear T x =
      ∑ ε : Fin m → Bool,
        (∏ j : Fin m, if ε j then Complex.I else 1) *
          (T (fun j i ↦ if ε j then (x j i).im else (x j i).re) : ℂ) :=
  rfl

theorem complexifyMultilinear_ofReal {m : ℕ} {ι : Fin m → Type*}
    (T : MultilinearMap (RingHom.id ℝ) (fun j : Fin m ↦ (ι j → ℝ)) ℝ) (y : ∀ j : Fin m, ι j → ℝ) :
    complexifyMultilinear T (fun j i ↦ (y j i : ℂ)) = (T y : ℂ) := by
  classical
  rw [complexifyMultilinear_apply, Finset.sum_eq_single (fun _ ↦ false)]
  · simp
  · intro ε _ hε
    have hex : ∃ j, ε j = true := by
      by_contra hall
      push Not at hall
      exact hε (funext fun j ↦ Bool.eq_false_iff.mpr (hall j))
    obtain ⟨j₀, hj₀⟩ := hex
    have hzero : (fun j i ↦ if ε j then ((y j i : ℂ)).im else ((y j i : ℂ)).re) j₀ = 0 := by
      ext i
      simp [hj₀]
    rw [T.map_coord_zero j₀ hzero, Complex.ofReal_zero, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma norm_toLp_realSlice_le {α : Type*} [Fintype α] {q : ℝ≥0∞} (hq : 1 ≤ q)
    (v : α → ℂ) (b : Bool) :
    ‖(WithLp.toLp q (fun i ↦ if b then (v i).im else (v i).re) : PiLp q (fun _ : α ↦ ℝ))‖ ≤
      ‖(WithLp.toLp q v : PiLp q (fun _ : α ↦ ℂ))‖ := by
  have hcoord : ∀ i : α, ‖if b then (v i).im else (v i).re‖ ≤ ‖v i‖ := by
    intro i
    cases b
    · exact Complex.abs_re_le_norm (v i)
    · exact Complex.abs_im_le_norm (v i)
  rcases eq_top_or_lt_top q with rfl | hqtop
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun i ↦ ?_) (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
    have hbnd : BddAbove (Set.range fun k : α ↦ ‖(WithLp.toLp ∞ v : PiLp ∞ (fun _ : α ↦ ℂ)) k‖) :=
      Finite.bddAbove_range _
    exact (hcoord i).trans (le_ciSup hbnd i)
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqtop.ne
    rw [PiLp.norm_eq_sum hq_pos, PiLp.norm_eq_sum hq_pos]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_le_sum fun i _ ↦ ?_) (one_div_nonneg.mpr hq_pos.le)
    exact Real.rpow_le_rpow (norm_nonneg _) (hcoord i) hq_pos.le

theorem finiteMultilinearNorm_complexifyMultilinear_le
    {m : ℕ} {ι : Fin m → Type*} [∀ j, Fintype (ι j)] {p : Fin m → ℝ≥0∞} (hp : ∀ j, 1 ≤ p j)
    (T : MultilinearMap (RingHom.id ℝ) (fun j : Fin m ↦ (ι j → ℝ)) ℝ) :
    finiteMultilinearNorm p (complexifyMultilinear T) ≤
      (2 : ℝ) ^ m * finiteMultilinearNorm p T := by
  refine (finiteMultilinearNorm_le_iff hp (complexifyMultilinear T)).mpr fun x hx ↦ ?_
  rw [complexifyMultilinear_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ ε : Fin m → Bool,
      ‖(∏ j : Fin m, if ε j then Complex.I else 1) *
        (T (fun j i ↦ if ε j then (x j i).im else (x j i).re) : ℂ)‖ ≤
          finiteMultilinearNorm p T := by
    intro ε
    have hweight : ‖∏ j : Fin m, if ε j then Complex.I else 1‖ = 1 := by
      rw [norm_prod]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      split_ifs <;> simp
    rw [norm_mul, hweight, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine le_csSup (finiteMultilinearNorm_bddAbove hp T)
      ⟨fun j i ↦ if ε j then (x j i).im else (x j i).re, fun j ↦ ?_, rfl⟩
    exact (norm_toLp_realSlice_le (hp j) (x j) (ε j)).trans (hx j)
  calc
    ∑ ε : Fin m → Bool,
        ‖(∏ j : Fin m, if ε j then Complex.I else 1) *
          (T (fun j i ↦ if ε j then (x j i).im else (x j i).re) : ℂ)‖
      ≤ ∑ _ε : Fin m → Bool, finiteMultilinearNorm p T := Finset.sum_le_sum fun ε _ ↦ hterm ε
    _ = (2 : ℝ) ^ m * finiteMultilinearNorm p T := by
      simp [Finset.sum_const, Fintype.card_pi]

private lemma finiteMultilinearNorm_le_complexifyMultilinear
    {m : ℕ} {ι : Fin m → Type*} [∀ j, Fintype (ι j)] {p : Fin m → ℝ≥0∞} (hp : ∀ j, 1 ≤ p j)
    (T : MultilinearMap (RingHom.id ℝ) (fun j : Fin m ↦ (ι j → ℝ)) ℝ) :
    finiteMultilinearNorm p T ≤ finiteMultilinearNorm p (complexifyMultilinear T) := by
  refine (finiteMultilinearNorm_le_iff hp T).mpr fun y hy ↦ ?_
  let x : ∀ j, ι j → ℂ := fun j i ↦ (y j i : ℂ)
  have hx : ∀ j, ‖(WithLp.toLp (p j) (x j) : PiLp (p j) (fun _ : ι j ↦ ℂ))‖ ≤ 1 := by
    intro j
    have hnorm_eq : ‖(WithLp.toLp (p j) (x j) : PiLp (p j) (fun _ : ι j ↦ ℂ))‖ =
        ‖(WithLp.toLp (p j) (y j) : PiLp (p j) (fun _ : ι j ↦ ℝ))‖ := by
      generalize hpj_eq : p j = q
      rcases eq_top_or_lt_top q with rfl | hlt
      · simp [PiLp.norm_eq_ciSup, x]
      · have hpj_le : 1 ≤ q := hpj_eq ▸ hp j
        have hp_pos : 0 < q.toReal :=
          ENNReal.toReal_pos (zero_lt_one.trans_le hpj_le).ne' hlt.ne
        simp [PiLp.norm_eq_sum hp_pos, x]
    rw [hnorm_eq]
    exact hy j
  have hTx : ‖T y‖ = ‖complexifyMultilinear T x‖ := by
    rw [complexifyMultilinear_ofReal, Complex.norm_real]
  rw [hTx]
  exact le_csSup (finiteMultilinearNorm_bddAbove hp (complexifyMultilinear T)) ⟨x, hx, rfl⟩

/-- **Real Multilinear Riesz–Thorin Interpolation** on finite `PiLp` spaces
with constant `2 ^ m`. -/
theorem finiteMultilinearNorm_le_two_pow_mul_rpow_mul_rpow_real
    {m : ℕ} {ι : Fin m → Type*} [∀ j, Fintype (ι j)]
    (T : MultilinearMap (RingHom.id ℝ) (fun j : Fin m ↦ (ι j → ℝ)) ℝ)
    {p₀ p₁ p : Fin m → ℝ≥0∞}
    (hp₀ : ∀ j, 1 ≤ p₀ j) (hp₁ : ∀ j, 1 ≤ p₁ j) (hp : ∀ j, 1 ≤ p j)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp_interp : ∀ j, (p j)⁻¹.toReal = (1 - θ) * (p₀ j)⁻¹.toReal + θ * (p₁ j)⁻¹.toReal) :
    finiteMultilinearNorm p T ≤
      (2 : ℝ) ^ m * (finiteMultilinearNorm p₀ T ^ (1 - θ) * finiteMultilinearNorm p₁ T ^ θ) := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  calc
    finiteMultilinearNorm p T
      ≤ finiteMultilinearNorm p (complexifyMultilinear T) :=
        finiteMultilinearNorm_le_complexifyMultilinear hp T
    _ ≤ finiteMultilinearNorm p₀ (complexifyMultilinear T) ^ (1 - θ) *
          finiteMultilinearNorm p₁ (complexifyMultilinear T) ^ θ :=
        finiteMultilinearNorm_le_rpow_mul_rpow_complex (complexifyMultilinear T)
          hp₀ hp₁ hp hθ hp_interp
    _ ≤ ((2 : ℝ) ^ m * finiteMultilinearNorm p₀ T) ^ (1 - θ) *
          ((2 : ℝ) ^ m * finiteMultilinearNorm p₁ T) ^ θ := by
        refine mul_le_mul
          (Real.rpow_le_rpow (finiteMultilinearNorm_nonneg p₀ _)
            (finiteMultilinearNorm_complexifyMultilinear_le hp₀ T) h1θ)
          (Real.rpow_le_rpow (finiteMultilinearNorm_nonneg p₁ _)
            (finiteMultilinearNorm_complexifyMultilinear_le hp₁ T) hθ.1)
          (Real.rpow_nonneg (finiteMultilinearNorm_nonneg p₁ _) _)
          (Real.rpow_nonneg (mul_nonneg h2m_pos.le (finiteMultilinearNorm_nonneg p₀ T)) _)
    _ = ((2 : ℝ) ^ m) ^ (1 - θ) * finiteMultilinearNorm p₀ T ^ (1 - θ) *
          (((2 : ℝ) ^ m) ^ θ * finiteMultilinearNorm p₁ T ^ θ) := by
        rw [Real.mul_rpow h2m_pos.le (finiteMultilinearNorm_nonneg p₀ T),
          Real.mul_rpow h2m_pos.le (finiteMultilinearNorm_nonneg p₁ T)]
    _ = ((2 : ℝ) ^ m) ^ ((1 - θ) + θ) *
          (finiteMultilinearNorm p₀ T ^ (1 - θ) * finiteMultilinearNorm p₁ T ^ θ) := by
        rw [Real.rpow_add h2m_pos]
        ring
    _ = (2 : ℝ) ^ m * (finiteMultilinearNorm p₀ T ^ (1 - θ) * finiteMultilinearNorm p₁ T ^ θ) := by
        simp

end RealRieszThorin

/-! ### 4. Three-Point Convex Combination Real Multilinear Riesz–Thorin -/

section ThreePoint

/-- **Three-Point Convex Combination Real Multilinear Riesz–Thorin Interpolation** on finite
`PiLp` spaces, preserving the sharp real-to-complex constant `(2 : ℝ) ^ m`. -/
theorem finiteMultilinearNorm_le_two_pow_mul_three_point_real
    {m : ℕ} {ι : Fin m → Type*} [∀ j, Fintype (ι j)]
    (T : MultilinearMap (RingHom.id ℝ) (fun j : Fin m ↦ (ι j → ℝ)) ℝ)
    {p₀ p₁ p₂ p : Fin m → ℝ≥0∞}
    (hp₀ : ∀ j, 1 ≤ p₀ j) (hp₁ : ∀ j, 1 ≤ p₁ j) (hp₂ : ∀ j, 1 ≤ p₂ j) (hp : ∀ j, 1 ≤ p j)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1)
    (hp_interp : ∀ j, (p j)⁻¹.toReal =
      a * (p₀ j)⁻¹.toReal + b * (p₁ j)⁻¹.toReal + c * (p₂ j)⁻¹.toReal) :
    finiteMultilinearNorm p T ≤
      (2 : ℝ) ^ m * (finiteMultilinearNorm p₀ T ^ a *
        finiteMultilinearNorm p₁ T ^ b * finiteMultilinearNorm p₂ T ^ c) := by
  have hc1 : c ≤ 1 := by linarith
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  rcases eq_or_lt_of_le hc1 with rfl | hc_lt
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    have hp_eq : p = p₂ := funext fun j ↦
      ennreal_eq_of_one_le_of_inv_toReal_eq (hp j) (hp₂ j) (by simpa using hp_interp j)
    subst hp_eq
    simp only [Real.rpow_zero, Real.rpow_one, one_mul]
    exact le_mul_of_one_le_left (finiteMultilinearNorm_nonneg p T)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  · set s : ℝ := 1 - c
    have hs_pos : 0 < s := sub_pos.mpr hc_lt
    have hs_eq : a + b = s := by linarith
    set t : ℝ := b / s
    have ht0 : 0 ≤ t := div_nonneg hb hs_pos.le
    have ht1 : t ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
    have h1t_eq : 1 - t = a / s := by
      dsimp only [t]
      rw [one_sub_div hs_pos.ne', ← hs_eq, add_sub_cancel_right]
    let q : Fin m → ℝ≥0∞ := fun j ↦
      (ENNReal.ofReal ((1 - t) * (p₀ j)⁻¹.toReal + t * (p₁ j)⁻¹.toReal))⁻¹
    have hq_ge_one : ∀ j, 1 ≤ q j := by
      intro j
      dsimp only [q]
      rw [ENNReal.one_le_inv]
      have h0 : (p₀ j)⁻¹.toReal ≤ 1 := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr (hp₀ j))
      have h1 : (p₁ j)⁻¹.toReal ≤ 1 := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr (hp₁ j))
      have hcomb : (1 - t) * (p₀ j)⁻¹.toReal + t * (p₁ j)⁻¹.toReal ≤ 1 := by nlinarith
      exact (ENNReal.ofReal_le_ofReal hcomb).trans (by simp)
    have hq_inv : ∀ j, (q j)⁻¹.toReal = (1 - t) * (p₀ j)⁻¹.toReal + t * (p₁ j)⁻¹.toReal := by
      intro j
      dsimp only [q]
      rw [inv_inv, ENNReal.toReal_ofReal]
      have : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      positivity
    have hp_interp_q : ∀ j,
        (p j)⁻¹.toReal = (1 - c) * (q j)⁻¹.toReal + c * (p₂ j)⁻¹.toReal := by
      intro j
      rw [hq_inv j, h1t_eq]
      dsimp only [t]
      change (p j)⁻¹.toReal = s * ((a / s) * (p₀ j)⁻¹.toReal + (b / s) * (p₁ j)⁻¹.toReal) +
        c * (p₂ j)⁻¹.toReal
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ a hs_pos.ne',
        ← mul_assoc, mul_div_cancel₀ b hs_pos.ne', hp_interp j]
    let Tc := complexifyMultilinear T
    have hstep1 : finiteMultilinearNorm q Tc ≤
        finiteMultilinearNorm p₀ Tc ^ (1 - t) * finiteMultilinearNorm p₁ Tc ^ t :=
      finiteMultilinearNorm_le_rpow_mul_rpow_complex Tc hp₀ hp₁ hq_ge_one ⟨ht0, ht1⟩ hq_inv
    have hstep2 : finiteMultilinearNorm p Tc ≤
        finiteMultilinearNorm q Tc ^ s * finiteMultilinearNorm p₂ Tc ^ c :=
      finiteMultilinearNorm_le_rpow_mul_rpow_complex Tc hq_ge_one hp₂ hp ⟨hc, hc1⟩ hp_interp_q
    have hcomplex : finiteMultilinearNorm p Tc ≤
        finiteMultilinearNorm p₀ Tc ^ a * finiteMultilinearNorm p₁ Tc ^ b *
          finiteMultilinearNorm p₂ Tc ^ c := by
      calc
        finiteMultilinearNorm p Tc
          ≤ finiteMultilinearNorm q Tc ^ s * finiteMultilinearNorm p₂ Tc ^ c := hstep2
        _ ≤ (finiteMultilinearNorm p₀ Tc ^ (1 - t) * finiteMultilinearNorm p₁ Tc ^ t) ^ s *
              finiteMultilinearNorm p₂ Tc ^ c :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (finiteMultilinearNorm_nonneg q Tc) hstep1 hs_pos.le)
              (Real.rpow_nonneg (finiteMultilinearNorm_nonneg p₂ Tc) c)
        _ = finiteMultilinearNorm p₀ Tc ^ ((1 - t) * s) *
              finiteMultilinearNorm p₁ Tc ^ (t * s) * finiteMultilinearNorm p₂ Tc ^ c := by
            rw [Real.mul_rpow (Real.rpow_nonneg (finiteMultilinearNorm_nonneg p₀ Tc) _)
                (Real.rpow_nonneg (finiteMultilinearNorm_nonneg p₁ Tc) _),
              ← Real.rpow_mul (finiteMultilinearNorm_nonneg p₀ Tc),
              ← Real.rpow_mul (finiteMultilinearNorm_nonneg p₁ Tc)]
        _ = finiteMultilinearNorm p₀ Tc ^ a * finiteMultilinearNorm p₁ Tc ^ b *
              finiteMultilinearNorm p₂ Tc ^ c := by
            rw [h1t_eq, div_mul_cancel₀ a hs_pos.ne']
            dsimp only [t]
            rw [div_mul_cancel₀ b hs_pos.ne']
    calc
      finiteMultilinearNorm p T
        ≤ finiteMultilinearNorm p Tc := finiteMultilinearNorm_le_complexifyMultilinear hp T
      _ ≤ finiteMultilinearNorm p₀ Tc ^ a * finiteMultilinearNorm p₁ Tc ^ b *
            finiteMultilinearNorm p₂ Tc ^ c := hcomplex
      _ ≤ ((2 : ℝ) ^ m * finiteMultilinearNorm p₀ T) ^ a *
            ((2 : ℝ) ^ m * finiteMultilinearNorm p₁ T) ^ b *
            ((2 : ℝ) ^ m * finiteMultilinearNorm p₂ T) ^ c := by
          refine mul_le_mul
            (mul_le_mul
              (Real.rpow_le_rpow (finiteMultilinearNorm_nonneg p₀ Tc)
                (finiteMultilinearNorm_complexifyMultilinear_le hp₀ T) ha)
              (Real.rpow_le_rpow (finiteMultilinearNorm_nonneg p₁ Tc)
                (finiteMultilinearNorm_complexifyMultilinear_le hp₁ T) hb)
              (Real.rpow_nonneg (finiteMultilinearNorm_nonneg p₁ Tc) _)
              (Real.rpow_nonneg (mul_nonneg h2m_pos.le (finiteMultilinearNorm_nonneg p₀ T)) _))
            (Real.rpow_le_rpow (finiteMultilinearNorm_nonneg p₂ Tc)
              (finiteMultilinearNorm_complexifyMultilinear_le hp₂ T) hc)
            (Real.rpow_nonneg (finiteMultilinearNorm_nonneg p₂ Tc) _)
            (mul_nonneg
              (Real.rpow_nonneg (mul_nonneg h2m_pos.le (finiteMultilinearNorm_nonneg p₀ T)) _)
              (Real.rpow_nonneg (mul_nonneg h2m_pos.le (finiteMultilinearNorm_nonneg p₁ T)) _))
      _ = ((2 : ℝ) ^ m) ^ (a + b + c) *
            (finiteMultilinearNorm p₀ T ^ a * finiteMultilinearNorm p₁ T ^ b *
              finiteMultilinearNorm p₂ T ^ c) := by
          rw [Real.mul_rpow h2m_pos.le (finiteMultilinearNorm_nonneg p₀ T),
            Real.mul_rpow h2m_pos.le (finiteMultilinearNorm_nonneg p₁ T),
            Real.mul_rpow h2m_pos.le (finiteMultilinearNorm_nonneg p₂ T),
            Real.rpow_add h2m_pos, Real.rpow_add h2m_pos]
          ring
      _ = (2 : ℝ) ^ m * (finiteMultilinearNorm p₀ T ^ a *
            finiteMultilinearNorm p₁ T ^ b * finiteMultilinearNorm p₂ T ^ c) := by
          rw [habc, Real.rpow_one]

end ThreePoint

end MultilinearMap
