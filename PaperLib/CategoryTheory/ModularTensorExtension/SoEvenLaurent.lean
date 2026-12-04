/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenContinuity
public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenCentral

/-!
# Laurent and Rational Families in $q_\zeta(t)$, Coordinate Derivatives, and Spectral Projectors

Develops Laurent and rational families of complex functions and linear operators in
$q_\zeta(t) = e^{i \pi t / 4}$, proving the identity theorem from any nonempty open interval,
coordinatewise derivatives (`entryDeriv`) with Leibniz rules for composition and Kronecker
products, the Laurent property of all tensor-word quantum group operators, the minuscule central
character operator `centralWordExt`, and the Hermitian spectral interpolation projector
`jointProjList`.
-/

@[expose] public section

open scoped BigOperators TensorProduct Polynomial
open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory

/-! ### Laurent and Rational Functions in `qZeta t` -/

/-- A function `f : ℝ → ℂ` is a Laurent polynomial in `qZeta t = exp (I * π * t / 4)`. -/
def IsLaurentQZeta (f : ℝ → ℂ) : Prop :=
  ∃ (N : ℕ) (P : ℂ[X]), ∀ t : ℝ, f t = qZeta t ^ (-(N : ℤ)) * P.eval (qZeta t)

lemma star_qZeta_eq (t : ℝ) : star (qZeta t) = qZeta t ^ (-1 : ℤ) := by
  have h1 : qZeta t = Complex.exp (((1 : ℤ) : ℂ) * Real.pi * Complex.I * (t : ℂ) / 4) := by
    simpa only [zpow_one] using qZeta_zpow_eq_exp t 1
  rw [Complex.star_def, qZeta_zpow_eq_exp, h1, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, Int.cast_neg,
    Int.cast_one, map_one]
  ring

lemma isLaurentQZeta_const (a : ℂ) : IsLaurentQZeta (fun _ ↦ a) :=
  ⟨0, Polynomial.C a, fun t ↦ by simp⟩

lemma isLaurentQZeta_zero : IsLaurentQZeta (fun _ ↦ (0 : ℂ)) :=
  isLaurentQZeta_const 0

lemma isLaurentQZeta_one : IsLaurentQZeta (fun _ ↦ (1 : ℂ)) :=
  isLaurentQZeta_const 1

lemma isLaurentQZeta_qZeta_zpow (n : ℤ) : IsLaurentQZeta (fun t ↦ qZeta t ^ n) := by
  by_cases hn : 0 ≤ n
  · refine ⟨0, Polynomial.X ^ n.toNat, fun t ↦ ?_⟩
    simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, Polynomial.eval_pow, Polynomial.eval_X,
      ← zpow_natCast, Int.toNat_of_nonneg hn]
  · refine ⟨(-n).toNat, 1, fun t ↦ ?_⟩
    simp only [Polynomial.eval_one, mul_one]
    congr 1
    have hpos : 0 ≤ -n := by omega
    rw [Int.toNat_of_nonneg hpos, neg_neg]

lemma isLaurentQZeta_qParam_zpow (n : ℤ) : IsLaurentQZeta (fun t ↦ qParam t ^ n) := by
  have heq : (fun t ↦ qParam t ^ n) = fun t ↦ qZeta t ^ (4 * n) := by
    funext t; exact (qZeta_zpow_four_mul t n).symm
  rw [heq]
  exact isLaurentQZeta_qZeta_zpow (4 * n)

lemma IsLaurentQZeta.congr {f g : ℝ → ℂ} (hf : IsLaurentQZeta f) (h : ∀ t, f t = g t) :
    IsLaurentQZeta g := by
  have hfg : f = g := funext h
  exact hfg ▸ hf

lemma IsLaurentQZeta.add {f g : ℝ → ℂ} (hf : IsLaurentQZeta f) (hg : IsLaurentQZeta g) :
    IsLaurentQZeta (fun t ↦ f t + g t) := by
  rcases hf with ⟨N₁, P₁, hP₁⟩
  rcases hg with ⟨N₂, P₂, hP₂⟩
  let N := max N₁ N₂
  refine ⟨N, P₁ * Polynomial.X ^ (N - N₁) + P₂ * Polynomial.X ^ (N - N₂), fun t ↦ ?_⟩
  dsimp only
  rw [hP₁ t, hP₂ t, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, mul_add]
  have h1 : qZeta t ^ (-(N : ℤ)) * (P₁.eval (qZeta t) * qZeta t ^ (N - N₁)) =
      qZeta t ^ (-(N₁ : ℤ)) * P₁.eval (qZeta t) := by
    rw [mul_left_comm, ← zpow_natCast (qZeta t) (N - N₁), ← zpow_add₀ (qZeta_ne_zero t)]
    have hexp : -(N : ℤ) + ((N - N₁ : ℕ) : ℤ) = -(N₁ : ℤ) := by
      have : N₁ ≤ N := le_max_left N₁ N₂
      omega
    rw [hexp, mul_comm]
  have h2 : qZeta t ^ (-(N : ℤ)) * (P₂.eval (qZeta t) * qZeta t ^ (N - N₂)) =
      qZeta t ^ (-(N₂ : ℤ)) * P₂.eval (qZeta t) := by
    rw [mul_left_comm, ← zpow_natCast (qZeta t) (N - N₂), ← zpow_add₀ (qZeta_ne_zero t)]
    have hexp : -(N : ℤ) + ((N - N₂ : ℕ) : ℤ) = -(N₂ : ℤ) := by
      have : N₂ ≤ N := le_max_right N₁ N₂
      omega
    rw [hexp, mul_comm]
  rw [h1, h2]

lemma IsLaurentQZeta.neg {f : ℝ → ℂ} (hf : IsLaurentQZeta f) :
    IsLaurentQZeta (fun t ↦ -f t) := by
  rcases hf with ⟨N, P, hP⟩
  exact ⟨N, -P, fun t ↦ by dsimp only; rw [hP t, Polynomial.eval_neg, mul_neg]⟩

lemma IsLaurentQZeta.sub {f g : ℝ → ℂ} (hf : IsLaurentQZeta f) (hg : IsLaurentQZeta g) :
    IsLaurentQZeta (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma IsLaurentQZeta.mul {f g : ℝ → ℂ} (hf : IsLaurentQZeta f) (hg : IsLaurentQZeta g) :
    IsLaurentQZeta (fun t ↦ f t * g t) := by
  rcases hf with ⟨N₁, P₁, hP₁⟩
  rcases hg with ⟨N₂, P₂, hP₂⟩
  refine ⟨N₁ + N₂, P₁ * P₂, fun t ↦ ?_⟩
  dsimp only
  rw [hP₁ t, hP₂ t, Polynomial.eval_mul, Nat.cast_add, neg_add, zpow_add₀ (qZeta_ne_zero t)]
  ring

lemma IsLaurentQZeta.smul (a : ℂ) {f : ℝ → ℂ} (hf : IsLaurentQZeta f) :
    IsLaurentQZeta (fun t ↦ a * f t) :=
  (isLaurentQZeta_const a).mul hf

lemma isLaurentQZeta_sum {α : Type*} (s : Finset α) (f : α → ℝ → ℂ)
    (hf : ∀ a ∈ s, IsLaurentQZeta (f a)) :
    IsLaurentQZeta (fun t ↦ ∑ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isLaurentQZeta_zero
  | insert a s ha ih =>
    have heq : (fun t ↦ ∑ b ∈ insert a s, f b t) = fun t ↦ f a t + ∑ b ∈ s, f b t := by
      funext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

lemma isLaurentQZeta_prod {α : Type*} (s : Finset α) (f : α → ℝ → ℂ)
    (hf : ∀ a ∈ s, IsLaurentQZeta (f a)) :
    IsLaurentQZeta (fun t ↦ ∏ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isLaurentQZeta_one
  | insert a s ha ih =>
    have heq : (fun t ↦ ∏ b ∈ insert a s, f b t) = fun t ↦ f a t * ∏ b ∈ s, f b t := by
      funext t; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

lemma IsLaurentQZeta.star {f : ℝ → ℂ} (hf : IsLaurentQZeta f) :
    IsLaurentQZeta (fun t ↦ Star.star (f t)) := by
  rcases hf with ⟨N, P, hP⟩
  have heq : (fun t ↦ Star.star (f t)) =
      fun t ↦ qZeta t ^ (N : ℤ) *
        ∑ k ∈ Finset.range (P.natDegree + 1), Star.star (P.coeff k) * qZeta t ^ (-(k : ℤ)) := by
    funext t
    rw [hP t, Polynomial.eval_eq_sum_range, star_mul', star_sum]
    have hpow : Star.star (qZeta t ^ (-(N : ℤ))) = qZeta t ^ (N : ℤ) := by
      rw [Complex.star_def, qZeta_zpow_eq_exp, qZeta_zpow_eq_exp, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_neg, map_natCast,
        map_ofNat, Int.cast_neg, Int.cast_natCast]
      ring
    rw [hpow]
    refine congrArg (qZeta t ^ (N : ℤ) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [star_mul', star_pow, star_qZeta_eq, ← zpow_natCast, ← zpow_mul]
    simp
  rw [heq]
  refine (isLaurentQZeta_qZeta_zpow (N : ℤ)).mul ?_
  refine isLaurentQZeta_sum (Finset.range (P.natDegree + 1)) _ fun k _ ↦ ?_
  exact (isLaurentQZeta_qZeta_zpow (-(k : ℤ))).smul _

lemma hasDerivAt_qZeta_zpow (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ qZeta s ^ n)
      (((n : ℂ) * Real.pi * Complex.I / 4) * qZeta t ^ n) t := by
  have heq : (fun s : ℝ ↦ qZeta s ^ n) =
      fun s : ℝ ↦ Complex.exp (((n : ℂ) * Real.pi * Complex.I / 4) * (s : ℂ)) := by
    funext s
    rw [qZeta_zpow_eq_exp]
    congr 1; ring
  rw [heq, qZeta_zpow_eq_exp]
  have hc : HasDerivAt (fun s : ℝ ↦ ((n : ℂ) * Real.pi * Complex.I / 4) * (s : ℂ))
      ((n : ℂ) * Real.pi * Complex.I / 4) t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      Complex.ofRealCLM.hasDerivAt.const_mul ((n : ℂ) * Real.pi * Complex.I / 4)
  have hexp := hc.cexp
  convert hexp using 1
  have harg : (n : ℂ) * Real.pi * Complex.I / 4 * (t : ℂ) =
      (n : ℂ) * Real.pi * Complex.I * (t : ℂ) / 4 := by ring
  rw [harg, mul_comm]

lemma differentiable_qZeta_zpow (n : ℤ) : Differentiable ℝ (fun t : ℝ ↦ qZeta t ^ n) :=
  fun t ↦ (hasDerivAt_qZeta_zpow n t).differentiableAt

lemma IsLaurentQZeta.differentiable {f : ℝ → ℂ} (hf : IsLaurentQZeta f) : Differentiable ℝ f := by
  rcases hf with ⟨N, P, hP⟩
  have heq : f = fun t ↦ qZeta t ^ (-(N : ℤ)) *
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * qZeta t ^ (k : ℤ) := by
    funext t
    rw [hP t, Polynomial.eval_eq_sum_range]
    congr 1
  rw [heq]
  refine (differentiable_qZeta_zpow (-(N : ℤ))).mul ?_
  refine Differentiable.fun_sum fun k _ ↦ ?_
  exact (differentiable_const (P.coeff k)).mul (differentiable_qZeta_zpow (k : ℤ))

lemma IsLaurentQZeta.continuous {f : ℝ → ℂ} (hf : IsLaurentQZeta f) : Continuous f :=
  hf.differentiable.continuous

private lemma qZeta_injOn_Ioo {a c : ℝ} (hca : c ≤ a + 1) :
    Set.InjOn qZeta (Set.Ioo a c) := by
  intro t₁ ht₁ t₂ ht₂ hq
  have h1 : ∀ s : ℝ, qZeta s = Complex.exp (((1 : ℤ) : ℂ) * Real.pi * Complex.I * (s : ℂ) / 4) :=
    fun s ↦ by simpa only [zpow_one] using qZeta_zpow_eq_exp s 1
  rw [h1 t₁, h1 t₂, Complex.exp_eq_exp_iff_exists_int] at hq
  rcases hq with ⟨k, hk⟩
  have hdiff : ((t₁ - t₂ : ℝ) : ℂ) * (Real.pi * Complex.I / 4) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast at hk ⊢
    linear_combination hk
  have hne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hdiv : ((t₁ - t₂ : ℝ) : ℂ) = ((8 * k : ℤ) : ℂ) := by
    apply mul_right_cancel₀ hne
    push_cast at hdiff ⊢
    linear_combination 4 * hdiff
  have hr : t₁ - t₂ = ((8 * k : ℤ) : ℝ) := Complex.ofReal_injective hdiv
  have habs : |t₁ - t₂| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  rw [hr] at habs
  have hk_abs : |(8 * k : ℤ)| < 1 := by exact_mod_cast habs
  rcases abs_lt.mp hk_abs with ⟨hlo, hhi⟩
  have hk0 : k = 0 := by omega
  rw [hk0] at hr
  simp only [mul_zero, Int.cast_zero] at hr
  linarith

/-- **Identity theorem for Laurent polynomials in $q_\zeta(t)$**: if a Laurent polynomial vanishes
on a nonempty open interval $(a, b)$, then it vanishes identically on $\mathbb{R}$. -/
theorem IsLaurentQZeta.eq_zero_of_eq_zero_on_Ioo {f : ℝ → ℂ} (hf : IsLaurentQZeta f)
    {a b : ℝ} (hab : a < b) (h0 : ∀ t ∈ Set.Ioo a b, f t = 0) : ∀ t : ℝ, f t = 0 := by
  rcases hf with ⟨N, P, hP⟩
  let c : ℝ := min b (a + 1)
  have hac : a < c := lt_min hab (by linarith)
  have hcb : c ≤ b := min_le_left b (a + 1)
  have hca : c ≤ a + 1 := min_le_right b (a + 1)
  have hinf_Ioo : (Set.Ioo a c).Infinite := Set.Ioo_infinite hac
  have hinf_img : (qZeta '' Set.Ioo a c).Infinite :=
    hinf_Ioo.image (qZeta_injOn_Ioo hca)
  have hsub : qZeta '' Set.Ioo a c ⊆ {z : ℂ | P.IsRoot z} := by
    rintro z ⟨t, ht, rfl⟩
    have hft : f t = 0 := h0 t ⟨ht.1, lt_of_lt_of_le ht.2 hcb⟩
    rw [hP t] at hft
    exact (mul_eq_zero.mp hft).resolve_left (zpow_ne_zero _ (qZeta_ne_zero t))
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hinf_img.mono hsub)
  intro t
  rw [hP t, hP0, Polynomial.eval_zero, mul_zero]

theorem IsLaurentQZeta.eq_of_eq_on_Ioo {f g : ℝ → ℂ}
    (hf : IsLaurentQZeta f) (hg : IsLaurentQZeta g)
    {a b : ℝ} (hab : a < b) (heq : ∀ t ∈ Set.Ioo a b, f t = g t) : ∀ t : ℝ, f t = g t := by
  have h0 := (hf.sub hg).eq_zero_of_eq_zero_on_Ioo hab fun t ht ↦ sub_eq_zero.mpr (heq t ht)
  exact fun t ↦ sub_eq_zero.mp (h0 t)

/-- A function `f : ℝ → ℂ` is a rational function of `qZeta t` regular on `S : Set ℝ`. -/
def IsRationalQZeta (S : Set ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ num den : ℝ → ℂ, IsLaurentQZeta num ∧ IsLaurentQZeta den ∧
    (∀ t ∈ S, den t ≠ 0) ∧ (∀ t ∈ S, f t = num t / den t)

lemma IsLaurentQZeta.toRational {f : ℝ → ℂ} (hf : IsLaurentQZeta f) (S : Set ℝ) :
    IsRationalQZeta S f :=
  ⟨f, fun _ ↦ 1, hf, isLaurentQZeta_one, fun _ _ ↦ one_ne_zero, fun _ _ ↦ (div_one _).symm⟩

lemma isRationalQZeta_const (S : Set ℝ) (a : ℂ) : IsRationalQZeta S (fun _ ↦ a) :=
  (isLaurentQZeta_const a).toRational S

lemma IsRationalQZeta.mono {S T : Set ℝ} (hTS : T ⊆ S) {f : ℝ → ℂ} (hf : IsRationalQZeta S f) :
    IsRationalQZeta T f := by
  rcases hf with ⟨n, d, hn, hd, hdne, heq⟩
  exact ⟨n, d, hn, hd, fun t ht ↦ hdne t (hTS ht), fun t ht ↦ heq t (hTS ht)⟩

lemma IsRationalQZeta.congr {S : Set ℝ} {f g : ℝ → ℂ} (hf : IsRationalQZeta S f)
    (h : ∀ t ∈ S, f t = g t) : IsRationalQZeta S g := by
  rcases hf with ⟨n, d, hn, hd, hdne, heq⟩
  exact ⟨n, d, hn, hd, hdne, fun t ht ↦ (h t ht).symm.trans (heq t ht)⟩

lemma IsRationalQZeta.add {S : Set ℝ} {f g : ℝ → ℂ}
    (hf : IsRationalQZeta S f) (hg : IsRationalQZeta S g) :
    IsRationalQZeta S (fun t ↦ f t + g t) := by
  rcases hf with ⟨n₁, d₁, hn₁, hd₁, hd₁ne, h₁⟩
  rcases hg with ⟨n₂, d₂, hn₂, hd₂, hd₂ne, h₂⟩
  refine ⟨fun t ↦ n₁ t * d₂ t + n₂ t * d₁ t, fun t ↦ d₁ t * d₂ t,
    (hn₁.mul hd₂).add (hn₂.mul hd₁), hd₁.mul hd₂,
    fun t ht ↦ mul_ne_zero (hd₁ne t ht) (hd₂ne t ht), fun t ht ↦ ?_⟩
  dsimp only
  rw [h₁ t ht, h₂ t ht, div_add_div _ _ (hd₁ne t ht) (hd₂ne t ht)]
  ring

lemma IsRationalQZeta.neg {S : Set ℝ} {f : ℝ → ℂ} (hf : IsRationalQZeta S f) :
    IsRationalQZeta S (fun t ↦ -f t) := by
  rcases hf with ⟨n, d, hn, hd, hdne, heq⟩
  exact ⟨fun t ↦ -n t, d, hn.neg, hd, hdne, fun t ht ↦ by dsimp only; rw [heq t ht, neg_div]⟩

lemma IsRationalQZeta.sub {S : Set ℝ} {f g : ℝ → ℂ}
    (hf : IsRationalQZeta S f) (hg : IsRationalQZeta S g) :
    IsRationalQZeta S (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma IsRationalQZeta.mul {S : Set ℝ} {f g : ℝ → ℂ}
    (hf : IsRationalQZeta S f) (hg : IsRationalQZeta S g) :
    IsRationalQZeta S (fun t ↦ f t * g t) := by
  rcases hf with ⟨n₁, d₁, hn₁, hd₁, hd₁ne, h₁⟩
  rcases hg with ⟨n₂, d₂, hn₂, hd₂, hd₂ne, h₂⟩
  refine ⟨fun t ↦ n₁ t * n₂ t, fun t ↦ d₁ t * d₂ t, hn₁.mul hn₂, hd₁.mul hd₂,
    fun t ht ↦ mul_ne_zero (hd₁ne t ht) (hd₂ne t ht), fun t ht ↦ ?_⟩
  dsimp only
  rw [h₁ t ht, h₂ t ht, div_mul_div_comm]

lemma IsRationalQZeta.inv {S : Set ℝ} {f : ℝ → ℂ} (hf : IsRationalQZeta S f)
    (hfne : ∀ t ∈ S, f t ≠ 0) : IsRationalQZeta S (fun t ↦ (f t)⁻¹) := by
  rcases hf with ⟨n, d, hn, hd, hdne, heq⟩
  refine ⟨d, n, hd, hn, fun t ht hnt ↦ ?_, fun t ht ↦ ?_⟩
  · have := heq t ht; rw [hnt, zero_div] at this; exact hfne t ht this
  · dsimp only; rw [heq t ht, inv_div]

lemma IsRationalQZeta.div {S : Set ℝ} {f g : ℝ → ℂ}
    (hf : IsRationalQZeta S f) (hg : IsRationalQZeta S g) (hgne : ∀ t ∈ S, g t ≠ 0) :
    IsRationalQZeta S (fun t ↦ f t / g t) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hgne)

lemma isRationalQZeta_sum {α : Type*} {S : Set ℝ} (s : Finset α) (f : α → ℝ → ℂ)
    (hf : ∀ a ∈ s, IsRationalQZeta S (f a)) :
    IsRationalQZeta S (fun t ↦ ∑ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isRationalQZeta_const S 0
  | insert a s ha ih =>
    have heq : (fun t ↦ ∑ b ∈ insert a s, f b t) = fun t ↦ f a t + ∑ b ∈ s, f b t := by
      funext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

lemma IsRationalQZeta.continuousOn {S : Set ℝ} {f : ℝ → ℂ} (hf : IsRationalQZeta S f) :
    ContinuousOn f S := by
  rcases hf with ⟨n, d, hn, hd, hdne, heq⟩
  exact (hn.continuous.continuousOn.div hd.continuous.continuousOn hdne).congr heq

theorem IsRationalQZeta.eq_zero_of_eq_zero_on_Ioo {S : Set ℝ} {f : ℝ → ℂ}
    (hf : IsRationalQZeta S f) {a b : ℝ} (hab : a < b) (hsub : Set.Ioo a b ⊆ S)
    (h0 : ∀ t ∈ Set.Ioo a b, f t = 0) : ∀ t ∈ S, f t = 0 := by
  rcases hf with ⟨n, d, hn, _, hdne, heq⟩
  have hn0 : ∀ t : ℝ, n t = 0 := hn.eq_zero_of_eq_zero_on_Ioo hab fun t ht ↦ by
    have hft := heq t (hsub ht)
    rw [h0 t ht] at hft
    exact (div_eq_zero_iff.mp hft.symm).resolve_right (hdne t (hsub ht))
  intro t ht
  rw [heq t ht, hn0 t, zero_div]

theorem IsRationalQZeta.eq_of_eq_on_Ioo {S : Set ℝ} {f g : ℝ → ℂ}
    (hf : IsRationalQZeta S f) (hg : IsRationalQZeta S g)
    {a b : ℝ} (hab : a < b) (hsub : Set.Ioo a b ⊆ S)
    (heq : ∀ t ∈ Set.Ioo a b, f t = g t) : ∀ t ∈ S, f t = g t := by
  have h0 := (hf.sub hg).eq_zero_of_eq_zero_on_Ioo hab hsub fun t ht ↦ sub_eq_zero.mpr (heq t ht)
  exact fun t ht ↦ sub_eq_zero.mp (h0 t ht)

/-! ### Laurent and Rational Linear-Map Families and Coordinatewise Derivatives -/

/-- Entrywise Laurent property in `qZeta t` for a family of linear maps on coordinate spaces. -/
def IsLaurentPiFamily {ι κ : Type} [DecidableEq ι]
    (f : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) : Prop :=
  ∀ (p : κ) (q : ι), IsLaurentQZeta (fun t ↦ f t (Pi.single q 1) p)

/-- Entrywise rational property in `qZeta t` on `S` for a family of linear maps. -/
def IsRationalPiFamily {ι κ : Type} [DecidableEq ι] (S : Set ℝ)
    (f : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) : Prop :=
  ∀ (p : κ) (q : ι), IsRationalQZeta S (fun t ↦ f t (Pi.single q 1) p)

lemma IsLaurentPiFamily.toRational {ι κ : Type} [DecidableEq ι]
    {f : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)} (hf : IsLaurentPiFamily f) (S : Set ℝ) :
    IsRationalPiFamily S f :=
  fun p q ↦ (hf p q).toRational S

lemma IsLaurentPiFamily.continuousPiFamily {ι κ : Type} [DecidableEq ι]
    {f : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)} (hf : IsLaurentPiFamily f) (S : Set ℝ) :
    ContinuousPiFamily S f :=
  fun p q ↦ (hf p q).continuous.continuousOn

lemma IsRationalPiFamily.continuousPiFamily {ι κ : Type} [DecidableEq ι] {S : Set ℝ}
    {f : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)} (hf : IsRationalPiFamily S f) :
    ContinuousPiFamily S f :=
  fun p q ↦ (hf p q).continuousOn

lemma isLaurentPiFamily_const {ι κ : Type} [DecidableEq ι]
    (g : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) : IsLaurentPiFamily (fun _ ↦ g) :=
  fun _ _ ↦ isLaurentQZeta_const _

lemma isLaurentPiFamily_add {ι κ : Type} [DecidableEq ι]
    {f g : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hf : IsLaurentPiFamily f) (hg : IsLaurentPiFamily g) :
    IsLaurentPiFamily (fun t ↦ f t + g t) :=
  fun p q ↦ (hf p q).add (hg p q)

lemma isLaurentPiFamily_sub {ι κ : Type} [DecidableEq ι]
    {f g : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hf : IsLaurentPiFamily f) (hg : IsLaurentPiFamily g) :
    IsLaurentPiFamily (fun t ↦ f t - g t) :=
  fun p q ↦ (hf p q).sub (hg p q)

lemma isLaurentPiFamily_smul {ι κ : Type} [DecidableEq ι]
    {c : ℝ → ℂ} {f : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hc : IsLaurentQZeta c) (hf : IsLaurentPiFamily f) :
    IsLaurentPiFamily (fun t ↦ c t • f t) :=
  fun p q ↦ hc.mul (hf p q)

lemma isLaurentPiFamily_sum {α : Type*} {ι κ : Type} [DecidableEq ι]
    (s : Finset α) (f : α → ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hf : ∀ a ∈ s, IsLaurentPiFamily (f a)) :
    IsLaurentPiFamily (fun t ↦ ∑ a ∈ s, f a t) := fun p q ↦ by
  have heq : (fun t ↦ (∑ a ∈ s, f a t) (Pi.single q 1) p) =
      fun t ↦ ∑ a ∈ s, f a t (Pi.single q 1) p := by
    funext t; simp [Finset.sum_apply]
  rw [heq]
  exact isLaurentQZeta_sum s _ fun a ha ↦ hf a ha p q

lemma isLaurentPiFamily_comp {ι₁ ι₂ ι₃ : Type} [Finite ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    {g : ℝ → (ι₂ → ℂ) →ₗ[ℂ] (ι₃ → ℂ)} {f : ℝ → (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)}
    (hg : IsLaurentPiFamily g) (hf : IsLaurentPiFamily f) :
    IsLaurentPiFamily (fun t ↦ g t ∘ₗ f t) := fun p q ↦ by
  cases nonempty_fintype ι₂
  have heq : (fun t ↦ (g t ∘ₗ f t) (Pi.single q 1) p) =
      fun t ↦ ∑ k : ι₂, f t (Pi.single q 1) k * g t (Pi.single k 1) p := by
    funext t
    have hv : f t (Pi.single q 1) =
        ∑ k : ι₂, f t (Pi.single q 1) k • Pi.single k (1 : ℂ) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [LinearMap.comp_apply, hv, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact isLaurentQZeta_sum Finset.univ _ fun k _ ↦ (hf k q).mul (hg p k)

lemma isLaurentPiFamily_kronecker {ι₁ ι₂ κ₁ κ₂ : Type}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    [DecidableEq ι₁] [DecidableEq κ₁]
    {g : ℝ → (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)} {h : ℝ → (κ₁ → ℂ) →ₗ[ℂ] (κ₂ → ℂ)}
    (hg : IsLaurentPiFamily g) (hh : IsLaurentPiFamily h) :
    IsLaurentPiFamily (fun t ↦ kroneckerMap (g t) (h t)) := fun p q ↦ by
  have heq : (fun t ↦ kroneckerMap (g t) (h t) (Pi.single q 1) p) =
      fun t ↦ g t (Pi.single q.1 1) p.1 * h t (Pi.single q.2 1) p.2 := by
    funext t; exact kroneckerMap_single_apply (g t) (h t) q p
  rw [heq]
  exact (hg p.1 q.1).mul (hh p.2 q.2)

lemma isLaurentPiFamily_eq_of_eq_on_Ioo {ι κ : Type} [Finite ι] [DecidableEq ι]
    {f g : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hf : IsLaurentPiFamily f) (hg : IsLaurentPiFamily g)
    {a b : ℝ} (hab : a < b) (heq : ∀ t ∈ Set.Ioo a b, f t = g t) :
    ∀ t : ℝ, f t = g t := fun t ↦ by
  cases nonempty_fintype ι
  apply (Pi.basisFun ℂ ι).ext; intro q; funext p
  rw [Pi.basisFun_apply]
  exact (hf p q).eq_of_eq_on_Ioo (hg p q) hab (fun s hs ↦ by rw [heq s hs]) t

lemma isRationalPiFamily_const {ι κ : Type} [DecidableEq ι] (S : Set ℝ)
    (g : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) : IsRationalPiFamily S (fun _ ↦ g) :=
  (isLaurentPiFamily_const g).toRational S

lemma isRationalPiFamily_add {ι κ : Type} [DecidableEq ι] {S : Set ℝ}
    {f g : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hf : IsRationalPiFamily S f) (hg : IsRationalPiFamily S g) :
    IsRationalPiFamily S (fun t ↦ f t + g t) :=
  fun p q ↦ (hf p q).add (hg p q)

lemma isRationalPiFamily_sub {ι κ : Type} [DecidableEq ι] {S : Set ℝ}
    {f g : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hf : IsRationalPiFamily S f) (hg : IsRationalPiFamily S g) :
    IsRationalPiFamily S (fun t ↦ f t - g t) :=
  fun p q ↦ (hf p q).sub (hg p q)

lemma isRationalPiFamily_smul {ι κ : Type} [DecidableEq ι] {S : Set ℝ}
    {c : ℝ → ℂ} {f : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hc : IsRationalQZeta S c) (hf : IsRationalPiFamily S f) :
    IsRationalPiFamily S (fun t ↦ c t • f t) :=
  fun p q ↦ hc.mul (hf p q)

lemma isRationalPiFamily_comp {ι₁ ι₂ ι₃ : Type} [Finite ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {S : Set ℝ}
    {g : ℝ → (ι₂ → ℂ) →ₗ[ℂ] (ι₃ → ℂ)} {f : ℝ → (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)}
    (hg : IsRationalPiFamily S g) (hf : IsRationalPiFamily S f) :
    IsRationalPiFamily S (fun t ↦ g t ∘ₗ f t) := fun p q ↦ by
  cases nonempty_fintype ι₂
  have heq : (fun t ↦ (g t ∘ₗ f t) (Pi.single q 1) p) =
      fun t ↦ ∑ k : ι₂, f t (Pi.single q 1) k * g t (Pi.single k 1) p := by
    funext t
    have hv : f t (Pi.single q 1) =
        ∑ k : ι₂, f t (Pi.single q 1) k • Pi.single k (1 : ℂ) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [LinearMap.comp_apply, hv, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact isRationalQZeta_sum Finset.univ _ fun k _ ↦ (hf k q).mul (hg p k)

lemma isRationalPiFamily_kronecker {ι₁ ι₂ κ₁ κ₂ : Type}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    [DecidableEq ι₁] [DecidableEq κ₁] {S : Set ℝ}
    {g : ℝ → (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)} {h : ℝ → (κ₁ → ℂ) →ₗ[ℂ] (κ₂ → ℂ)}
    (hg : IsRationalPiFamily S g) (hh : IsRationalPiFamily S h) :
    IsRationalPiFamily S (fun t ↦ kroneckerMap (g t) (h t)) := fun p q ↦ by
  have heq : (fun t ↦ kroneckerMap (g t) (h t) (Pi.single q 1) p) =
      fun t ↦ g t (Pi.single q.1 1) p.1 * h t (Pi.single q.2 1) p.2 := by
    funext t; exact kroneckerMap_single_apply (g t) (h t) q p
  rw [heq]
  exact (hg p.1 q.1).mul (hh p.2 q.2)

lemma isRationalPiFamily_mono {ι κ : Type} [DecidableEq ι] {S T : Set ℝ} (hTS : T ⊆ S)
    {f : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)} (hf : IsRationalPiFamily S f) :
    IsRationalPiFamily T f := fun p q ↦ (hf p q).mono hTS

lemma isRationalPiFamily_congr {ι κ : Type} [DecidableEq ι] {S : Set ℝ}
    {f g : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hf : IsRationalPiFamily S f) (heq : ∀ t ∈ S, f t = g t) :
    IsRationalPiFamily S g := fun p q ↦
  (hf p q).congr fun t ht ↦ by rw [heq t ht]

lemma isRationalPiFamily_eq_of_eq_on_Ioo {ι κ : Type} [Finite ι] [DecidableEq ι] {S : Set ℝ}
    {f g : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hf : IsRationalPiFamily S f) (hg : IsRationalPiFamily S g)
    {a b : ℝ} (hab : a < b) (hsub : Set.Ioo a b ⊆ S)
    (heq : ∀ t ∈ Set.Ioo a b, f t = g t) :
    ∀ t ∈ S, f t = g t := fun t ht ↦ by
  cases nonempty_fintype ι
  apply (Pi.basisFun ℂ ι).ext; intro q; funext p
  rw [Pi.basisFun_apply]
  exact (hf p q).eq_of_eq_on_Ioo (hg p q) hab hsub (fun s hs ↦ by rw [heq s hs]) t ht

/-- Coordinatewise derivative of a 1-parameter family of linear maps at `t₀ : ℝ`. -/
noncomputable def entryDeriv {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (f : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (t₀ : ℝ) : (ι → ℂ) →ₗ[ℂ] (κ → ℂ) where
  toFun v p := ∑ q : ι, v q * deriv (fun t ↦ f t (Pi.single q 1) p) t₀
  map_add' u v := by
    funext p; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] lemma entryDeriv_single_apply {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (f : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (t₀ : ℝ) (q : ι) (p : κ) :
    entryDeriv f t₀ (Pi.single q 1) p = deriv (fun t ↦ f t (Pi.single q 1) p) t₀ := by
  change ∑ q' : ι, Pi.single (M := fun _ ↦ ℂ) q (1 : ℂ) q' *
    deriv (fun t ↦ f t (Pi.single q' 1) p) t₀ = _
  rw [Finset.sum_eq_single q]
  · simp
  · intro q' _ hq'; simp [Pi.single_eq_of_ne hq']
  · intro h; exact (h (Finset.mem_univ q)).elim

lemma entryDeriv_const {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (A : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (t₀ : ℝ) :
    entryDeriv (fun _ ↦ A) t₀ = 0 := by
  apply (Pi.basisFun ℂ ι).ext; intro q; funext p
  simp [deriv_const]

lemma entryDeriv_add {ι κ : Type} [Fintype ι] [DecidableEq ι]
    {f g : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hf : IsLaurentPiFamily f) (hg : IsLaurentPiFamily g) (t₀ : ℝ) :
    entryDeriv (fun t ↦ f t + g t) t₀ = entryDeriv f t₀ + entryDeriv g t₀ := by
  apply (Pi.basisFun ℂ ι).ext; intro q; funext p
  simp only [Pi.basisFun_apply, LinearMap.add_apply, Pi.add_apply, entryDeriv_single_apply]
  exact deriv_add ((hf p q).differentiable t₀) ((hg p q).differentiable t₀)

lemma entryDeriv_smul {ι κ : Type} [Fintype ι] [DecidableEq ι]
    {c : ℝ → ℂ} {f : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hc : IsLaurentQZeta c) (hf : IsLaurentPiFamily f) (t₀ : ℝ) :
    entryDeriv (fun t ↦ c t • f t) t₀ =
      deriv c t₀ • f t₀ + c t₀ • entryDeriv f t₀ := by
  apply (Pi.basisFun ℂ ι).ext; intro q; funext p
  simp only [Pi.basisFun_apply, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, entryDeriv_single_apply]
  exact deriv_fun_mul (hc.differentiable t₀) ((hf p q).differentiable t₀)

lemma entryDeriv_comp {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    {g : ℝ → (ι₂ → ℂ) →ₗ[ℂ] (ι₃ → ℂ)} {f : ℝ → (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)}
    (hg : IsLaurentPiFamily g) (hf : IsLaurentPiFamily f) (t₀ : ℝ) :
    entryDeriv (fun t ↦ g t ∘ₗ f t) t₀ =
      entryDeriv g t₀ ∘ₗ f t₀ + g t₀ ∘ₗ entryDeriv f t₀ := by
  apply (Pi.basisFun ℂ ι₁).ext; intro q; funext p
  simp only [Pi.basisFun_apply, entryDeriv_single_apply, LinearMap.add_apply, Pi.add_apply]
  have hcomp : ∀ (A : (ι₂ → ℂ) →ₗ[ℂ] (ι₃ → ℂ)) (B : (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)),
      (A ∘ₗ B) (Pi.single q 1) p = ∑ k : ι₂, B (Pi.single q 1) k * A (Pi.single k 1) p := by
    intro A B
    have hv : B (Pi.single q 1) = ∑ k : ι₂, B (Pi.single q 1) k • Pi.single k (1 : ℂ) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [LinearMap.comp_apply, hv, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  have heq : (fun t ↦ (g t ∘ₗ f t) (Pi.single q 1) p) =
      fun t ↦ ∑ k : ι₂, f t (Pi.single q 1) k * g t (Pi.single k 1) p := by
    funext t; exact hcomp (g t) (f t)
  rw [heq, deriv_fun_sum fun k _ ↦
    ((hf k q).differentiable t₀).fun_mul ((hg p k).differentiable t₀)]
  rw [hcomp (entryDeriv g t₀) (f t₀), hcomp (g t₀) (entryDeriv f t₀), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [deriv_fun_mul ((hf k q).differentiable t₀) ((hg p k).differentiable t₀),
    entryDeriv_single_apply, entryDeriv_single_apply]
  ring

lemma entryDeriv_kronecker {ι₁ ι₂ κ₁ κ₂ : Type}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    [DecidableEq ι₁] [DecidableEq κ₁]
    {g : ℝ → (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)} {h : ℝ → (κ₁ → ℂ) →ₗ[ℂ] (κ₂ → ℂ)}
    (hg : IsLaurentPiFamily g) (hh : IsLaurentPiFamily h) (t₀ : ℝ) :
    entryDeriv (fun t ↦ kroneckerMap (g t) (h t)) t₀ =
      kroneckerMap (entryDeriv g t₀) (h t₀) + kroneckerMap (g t₀) (entryDeriv h t₀) := by
  apply (Pi.basisFun ℂ (ι₁ × κ₁)).ext; intro q; funext p
  simp only [Pi.basisFun_apply, entryDeriv_single_apply, LinearMap.add_apply, Pi.add_apply]
  have heq : (fun t ↦ kroneckerMap (g t) (h t) (Pi.single q 1) p) =
      fun t ↦ g t (Pi.single q.1 1) p.1 * h t (Pi.single q.2 1) p.2 := by
    funext t; exact kroneckerMap_single_apply (g t) (h t) q p
  rw [heq, deriv_fun_mul ((hg p.1 q.1).differentiable t₀) ((hh p.2 q.2).differentiable t₀),
    kroneckerMap_single_apply, kroneckerMap_single_apply, entryDeriv_single_apply,
    entryDeriv_single_apply]

lemma entryDeriv_comm_of_id_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    {f g : ℝ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
    (hf : IsLaurentPiFamily f) (hg : IsLaurentPiFamily g)
    (hf0 : f 0 = LinearMap.id) (hcomm : ∀ t : ℝ, g t ∘ₗ f t = f t ∘ₗ g t) :
    g 0 ∘ₗ entryDeriv f 0 = entryDeriv f 0 ∘ₗ g 0 := by
  have hd : entryDeriv (fun t ↦ g t ∘ₗ f t) 0 = entryDeriv (fun t ↦ f t ∘ₗ g t) 0 := by
    congr 1; funext t; exact hcomm t
  rw [entryDeriv_comp hg hf 0, entryDeriv_comp hf hg 0, hf0, LinearMap.comp_id,
    LinearMap.id_comp, add_comm (entryDeriv f 0 ∘ₗ g 0)] at hd
  exact add_left_cancel hd

/-! ### Laurent Property of Tensor-Word Quantum Group Operators -/

lemma isLaurentPiFamily_opKExt {r : ℕ} (M : MinusculeRep r) (i : Fin r) :
    IsLaurentPiFamily (fun t ↦ M.opKExt t i) := by
  refine isLaurentPiFamily_sum M.wtSupp
    (fun w t ↦ qParam t ^ soEvenCartanPair r w i • M.wtProj w) fun w _ ↦ ?_
  exact isLaurentPiFamily_smul (isLaurentQZeta_qParam_zpow _) (isLaurentPiFamily_const _)

lemma isLaurentPiFamily_opKInvExt {r : ℕ} (M : MinusculeRep r) (i : Fin r) :
    IsLaurentPiFamily (fun t ↦ M.opKInvExt t i) := by
  refine isLaurentPiFamily_sum M.wtSupp
    (fun w t ↦ qParam t ^ (-soEvenCartanPair r w i) • M.wtProj w) fun w _ ↦ ?_
  exact isLaurentPiFamily_smul (isLaurentQZeta_qParam_zpow _) (isLaurentPiFamily_const _)

lemma isLaurentPiFamily_thetaMinPiExt {r : ℕ} (A B : MinusculeRep r) :
    IsLaurentPiFamily (fun t ↦ thetaMinPiExt A B t) := by
  have hvec : ∀ (prev : ℝ → ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) →ₗ[ℂ]
        ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ))),
      IsLaurentPiFamily (fun t ↦
        tensorPiEquiv.toLinearMap ∘ₗ prev t ∘ₗ tensorPiEquiv.symm.toLinearMap) →
      ∀ n (a : A.idx) (b : B.idx) (p : A.idx × B.idx),
        IsLaurentQZeta
          (fun t ↦ tensorPiEquiv (MinusculeRep.thetaSliceStep A B (prev t) t n a b) p) := by
    intro prev hprev n
    have happly : ∀ (g : ℝ → (A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)),
        (∀ q, IsLaurentQZeta (fun t ↦ tensorPiEquiv (g t) q)) →
        ∀ (L : ℝ → ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) →ₗ[ℂ]
          ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ))),
        IsLaurentPiFamily (fun t ↦
          tensorPiEquiv.toLinearMap ∘ₗ L t ∘ₗ tensorPiEquiv.symm.toLinearMap) →
        ∀ p, IsLaurentQZeta (fun t ↦ tensorPiEquiv (L t (g t)) p) := by
      intro g hg L hL p
      have heq : (fun t ↦ tensorPiEquiv (L t (g t)) p) =
          fun t ↦ ∑ q : A.idx × B.idx,
            tensorPiEquiv (g t) q *
              (tensorPiEquiv.toLinearMap ∘ₗ L t ∘ₗ tensorPiEquiv.symm.toLinearMap)
                (Pi.single q 1) p := by
        funext t
        have hgt : tensorPiEquiv (g t) =
            ∑ q : A.idx × B.idx, tensorPiEquiv (g t) q • Pi.single q (1 : ℂ) := by
          funext q; simp [Finset.sum_apply, Pi.single_apply]
        have hgt' : g t = tensorPiEquiv.symm (tensorPiEquiv (g t)) :=
          (LinearEquiv.symm_apply_apply _ _).symm
        conv_lhs => rw [hgt', hgt, map_sum, map_sum, map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun q _ ↦ by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap]
      rw [heq]
      exact isLaurentQZeta_sum Finset.univ _ fun q _ ↦ (hg q).mul (hL p q)
    induction n with
    | zero =>
      intro a b p
      have heq : (fun t : ℝ ↦
            tensorPiEquiv (MinusculeRep.thetaSliceStep A B (prev t) t 0 a b) p) =
          fun _ ↦ (0 : ℂ) := by
        funext t
        change tensorPiEquiv (0 : (A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) p = 0
        simp
      rw [heq]; exact isLaurentQZeta_zero
    | succ n ih =>
      intro a b p
      have hsum : (fun t ↦
            tensorPiEquiv (MinusculeRep.thetaSliceStep A B (prev t) t (n + 1) a b) p) =
          fun t ↦ ∑ i : Fin r, tensorPiEquiv
            (TensorProduct.map (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.raiseLeftInv i)
              ((match B.eStep i b with
                | some b' => MinusculeRep.thetaSliceStep A B (prev t) t n a b'
                | none => 0) +
                prev t (A.opE i (Pi.single a 1) ⊗ₜ[ℂ] B.opKExt t i (Pi.single b 1)) -
                TensorProduct.map (A.opE i) (B.opKInvExt t i)
                  (prev t (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1)))) p := by
        funext t
        change tensorPiEquiv (∑ i : Fin r,
          TensorProduct.map (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.raiseLeftInv i)
            ((match B.eStep i b with
              | some b' => MinusculeRep.thetaSliceStep A B (prev t) t n a b'
              | none => 0) +
              prev t (A.opE i (Pi.single a 1) ⊗ₜ[ℂ] B.opKExt t i (Pi.single b 1)) -
              TensorProduct.map (A.opE i) (B.opKInvExt t i)
                (prev t (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1)))) p = _
        rw [map_sum, Finset.sum_apply]
      rw [hsum]
      refine isLaurentQZeta_sum Finset.univ _ fun i _ ↦ ?_
      refine happly _ ?_ (fun _ ↦ TensorProduct.map LinearMap.id (B.raiseLeftInv i))
        (isLaurentPiFamily_const _) p
      intro q
      have hlin : (fun t ↦ tensorPiEquiv
            ((match B.eStep i b with
              | some b' => MinusculeRep.thetaSliceStep A B (prev t) t n a b'
              | none => 0) +
              prev t (A.opE i (Pi.single a 1) ⊗ₜ[ℂ] B.opKExt t i (Pi.single b 1)) -
              TensorProduct.map (A.opE i) (B.opKInvExt t i)
                (prev t (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1))) q) =
          fun t ↦ tensorPiEquiv
            (match B.eStep i b with
              | some b' => MinusculeRep.thetaSliceStep A B (prev t) t n a b'
              | none => 0) q +
            tensorPiEquiv
              (prev t (A.opE i (Pi.single a 1) ⊗ₜ[ℂ] B.opKExt t i (Pi.single b 1))) q -
            tensorPiEquiv (TensorProduct.map (A.opE i) (B.opKInvExt t i)
              (prev t (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1))) q := by
        funext t; simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply]
      rw [hlin]
      have h1 : IsLaurentQZeta (fun t ↦ tensorPiEquiv
          (match B.eStep i b with
            | some b' => MinusculeRep.thetaSliceStep A B (prev t) t n a b'
            | none => 0) q) := by
        cases B.eStep i b with
        | none =>
          have : (fun _ : ℝ ↦ tensorPiEquiv (0 : (A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) q) =
              fun _ ↦ 0 := by funext _; simp
          rw [this]; exact isLaurentQZeta_zero
        | some b' => exact ih a b' q
      have h2 : IsLaurentQZeta (fun t ↦ tensorPiEquiv
          (prev t (A.opE i (Pi.single a 1) ⊗ₜ[ℂ] B.opKExt t i (Pi.single b 1))) q) := by
        refine happly (fun t ↦ A.opE i (Pi.single a 1) ⊗ₜ[ℂ] B.opKExt t i (Pi.single b 1))
          (fun u ↦ ?_) prev hprev q
        have heq : (fun t ↦ tensorPiEquiv (A.opE i (Pi.single a 1) ⊗ₜ[ℂ]
              B.opKExt t i (Pi.single b 1)) u) =
            fun t ↦ A.opE i (Pi.single a 1) u.1 * B.opKExt t i (Pi.single b 1) u.2 := by
          funext t; exact tensorPiEquiv_tmul_apply _ _ u
        rw [heq]
        exact (isLaurentPiFamily_opKExt B i u.2 b).smul _
      have h3 : IsLaurentQZeta (fun t ↦ tensorPiEquiv
          (TensorProduct.map (A.opE i) (B.opKInvExt t i)
            (prev t (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1))) q) := by
        refine happly (fun t ↦ prev t (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1))
          (fun u ↦ ?_) (fun t ↦ TensorProduct.map (A.opE i) (B.opKInvExt t i))
          (isLaurentPiFamily_kronecker (isLaurentPiFamily_const _)
            (isLaurentPiFamily_opKInvExt B i)) q
        have heq : (fun t ↦ tensorPiEquiv (prev t (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1)) u) =
            fun t ↦ (tensorPiEquiv.toLinearMap ∘ₗ prev t ∘ₗ
              tensorPiEquiv.symm.toLinearMap) (Pi.single (a, b) 1) u := by
          funext t; simp
        rw [heq]; exact hprev u (a, b)
      exact (h1.add h2).sub h3
  have hslice : ∀ d : ℕ,
      IsLaurentPiFamily
        (fun t ↦ tensorPiEquiv.toLinearMap ∘ₗ MinusculeRep.thetaSliceExt A B t d ∘ₗ
          tensorPiEquiv.symm.toLinearMap) := by
    intro d; induction d with
    | zero =>
      change IsLaurentPiFamily
        (fun _ ↦ tensorPiEquiv.toLinearMap ∘ₗ LinearMap.id ∘ₗ tensorPiEquiv.symm.toLinearMap)
      exact isLaurentPiFamily_const _
    | succ d ih =>
      intro p q
      rcases q with ⟨a, b⟩
      have heq : (fun t ↦ (tensorPiEquiv.toLinearMap ∘ₗ
            MinusculeRep.thetaSliceExt A B t (d + 1) ∘ₗ tensorPiEquiv.symm.toLinearMap)
              (Pi.single (a, b) 1) p) =
          fun t ↦ tensorPiEquiv
            (MinusculeRep.thetaSliceStep A B (MinusculeRep.thetaSliceExt A B t d) t B.maxDepth a b)
              p := by
        funext t
        change tensorPiEquiv (MinusculeRep.liftTensorBasis A B
          (MinusculeRep.thetaSliceStep A B (MinusculeRep.thetaSliceExt A B t d) t B.maxDepth)
          (tensorPiEquiv.symm (Pi.single (a, b) 1))) p = _
        rw [tensorPiEquiv_symm_single, MinusculeRep.liftTensorBasis_tmul]
      rw [heq]
      exact hvec _ ih B.maxDepth a b p
  have hsum : (fun t ↦ thetaMinPiExt A B t) =
      fun t ↦ ∑ d ∈ Finset.range (B.maxDepth + 1),
        tensorPiEquiv.toLinearMap ∘ₗ MinusculeRep.thetaSliceExt A B t d ∘ₗ
          tensorPiEquiv.symm.toLinearMap := by
    funext t
    apply LinearMap.ext; intro v
    change tensorPiEquiv ((∑ d ∈ Finset.range (B.maxDepth + 1),
      MinusculeRep.thetaSliceExt A B t d) (tensorPiEquiv.symm v)) = _
    simp only [LinearMap.sum_apply, map_sum, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hsum]
  exact isLaurentPiFamily_sum (Finset.range (B.maxDepth + 1)) _ fun d _ ↦ hslice d

lemma isLaurentPiFamily_piMinPiExt {r : ℕ} (A B : MinusculeRep r) :
    IsLaurentPiFamily (fun t ↦ piMinPiExt A B t) := by
  refine isLaurentPiFamily_sum A.wtSupp _ fun w₁ _ ↦
    isLaurentPiFamily_sum B.wtSupp _ fun w₂ _ ↦ ?_
  exact isLaurentPiFamily_smul (isLaurentQZeta_qZeta_zpow _) (isLaurentPiFamily_const _)

lemma isLaurentPiFamily_braidingMinPiExt {r : ℕ} (A B : MinusculeRep r) :
    IsLaurentPiFamily (fun t ↦ braidingMinPiExt A B t) :=
  isLaurentPiFamily_comp (isLaurentPiFamily_const _)
    (isLaurentPiFamily_comp (isLaurentPiFamily_thetaMinPiExt A B)
      (isLaurentPiFamily_piMinPiExt A B))

lemma isLaurentPiFamily_tensorWordOpKExt {r : ℕ} (L : List (MinusculeRep r)) (i : Fin r) :
    IsLaurentPiFamily (fun t ↦ tensorWordOpKExt L t i) := by
  induction L with
  | nil => exact isLaurentPiFamily_const _
  | cons G L ih =>
    exact isLaurentPiFamily_kronecker (isLaurentPiFamily_opKExt G i) ih

lemma isLaurentPiFamily_tensorWordOpKInvExt {r : ℕ} (L : List (MinusculeRep r)) (i : Fin r) :
    IsLaurentPiFamily (fun t ↦ tensorWordOpKInvExt L t i) := by
  induction L with
  | nil => exact isLaurentPiFamily_const _
  | cons G L ih =>
    exact isLaurentPiFamily_kronecker (isLaurentPiFamily_opKInvExt G i) ih

lemma isLaurentPiFamily_tensorWordOpEExt {r : ℕ} (L : List (MinusculeRep r)) (i : Fin r) :
    IsLaurentPiFamily (fun t ↦ tensorWordOpEExt L t i) := by
  induction L with
  | nil => exact isLaurentPiFamily_const _
  | cons G L ih =>
    exact isLaurentPiFamily_add
      (isLaurentPiFamily_kronecker (isLaurentPiFamily_const _) (isLaurentPiFamily_const _))
      (isLaurentPiFamily_kronecker (isLaurentPiFamily_opKInvExt G i) ih)

lemma isLaurentPiFamily_tensorWordOpFExt {r : ℕ} (L : List (MinusculeRep r)) (i : Fin r) :
    IsLaurentPiFamily (fun t ↦ tensorWordOpFExt L t i) := by
  induction L with
  | nil => exact isLaurentPiFamily_const _
  | cons G L ih =>
    exact isLaurentPiFamily_add
      (isLaurentPiFamily_kronecker (isLaurentPiFamily_const _)
        (isLaurentPiFamily_tensorWordOpKExt L i))
      (isLaurentPiFamily_kronecker (isLaurentPiFamily_const _) ih)

lemma isLaurentPiFamily_rightPartialTracePiExt {r : ℕ} (L₁ L₂ : List (MinusculeRep r))
    {F : ℝ → (TensorWordIdx L₁ × TensorWordIdx L₂ → ℂ) →ₗ[ℂ]
      (TensorWordIdx L₁ × TensorWordIdx L₂ → ℂ)}
    (hF : IsLaurentPiFamily F) :
    IsLaurentPiFamily (fun t ↦ rightPartialTracePiExt L₁ L₂ t (F t)) := fun p a ↦ by
  have heq : (fun t ↦ rightPartialTracePiExt L₁ L₂ t (F t) (Pi.single a 1) p) =
      fun t ↦ ∑ q : TensorWordIdx L₂,
        qZeta t ^ soEvenInner4 (tensorWordWt L₂ q).1 (soEvenFourRho r).1 *
          F t (Pi.single (a, q) 1) (p, q) := by
    funext t; exact rightPartialTracePiExt_single_apply L₁ L₂ t (F t) a p
  rw [heq]
  exact isLaurentQZeta_sum Finset.univ _ fun q _ ↦
    (isLaurentQZeta_qZeta_zpow _).mul (hF (p, q) (a, q))

lemma isLaurentQZeta_rightTracePiExt {r : ℕ} (L : List (MinusculeRep r))
    {F : ℝ → (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ)}
    (hF : IsLaurentPiFamily F) :
    IsLaurentQZeta (fun t ↦ rightTracePiExt L t (F t)) :=
  isLaurentQZeta_sum Finset.univ _ fun p _ ↦
    (isLaurentQZeta_qZeta_zpow _).mul (hF p p)

lemma isLaurentPiFamily_braidingLeftWordExt {r : ℕ} (G : MinusculeRep r)
    (L : List (MinusculeRep r)) :
    IsLaurentPiFamily (fun t ↦ braidingLeftWordExt G L t) := by
  induction L with
  | nil => exact isLaurentPiFamily_const _
  | cons H L ih =>
    exact isLaurentPiFamily_comp (isLaurentPiFamily_const _)
      (isLaurentPiFamily_comp
        (isLaurentPiFamily_kronecker (isLaurentPiFamily_const _) ih)
        (isLaurentPiFamily_comp (isLaurentPiFamily_const _)
          (isLaurentPiFamily_comp
            (isLaurentPiFamily_kronecker (isLaurentPiFamily_braidingMinPiExt G H)
              (isLaurentPiFamily_const _))
            (isLaurentPiFamily_const _))))

lemma isLaurentPiFamily_braidingRightWordExt {r : ℕ} (L : List (MinusculeRep r))
    (G : MinusculeRep r) :
    IsLaurentPiFamily (fun t ↦ braidingRightWordExt L G t) := by
  induction L with
  | nil => exact isLaurentPiFamily_const _
  | cons H L ih =>
    exact isLaurentPiFamily_comp (isLaurentPiFamily_const _)
      (isLaurentPiFamily_comp
        (isLaurentPiFamily_kronecker (isLaurentPiFamily_braidingMinPiExt H G)
          (isLaurentPiFamily_const _))
        (isLaurentPiFamily_comp (isLaurentPiFamily_const _)
          (isLaurentPiFamily_comp
            (isLaurentPiFamily_kronecker (isLaurentPiFamily_const _) ih)
            (isLaurentPiFamily_const _))))

lemma isLaurentPiFamily_braidingWordExt {r : ℕ} (L₁ L₂ : List (MinusculeRep r)) :
    IsLaurentPiFamily (fun t ↦ braidingWordExt L₁ L₂ t) := by
  induction L₁ with
  | nil => exact isLaurentPiFamily_const _
  | cons G L₁ ih =>
    exact isLaurentPiFamily_comp (isLaurentPiFamily_const _)
      (isLaurentPiFamily_comp
        (isLaurentPiFamily_kronecker (isLaurentPiFamily_braidingLeftWordExt G L₂)
          (isLaurentPiFamily_const _))
        (isLaurentPiFamily_comp (isLaurentPiFamily_const _)
          (isLaurentPiFamily_comp
            (isLaurentPiFamily_kronecker (isLaurentPiFamily_const _) ih)
            (isLaurentPiFamily_const _))))

lemma isLaurentPiFamily_twistWordExt {r : ℕ} (L : List (MinusculeRep r)) :
    IsLaurentPiFamily (fun t ↦ twistWordExt L t) := by
  induction L with
  | nil => exact isLaurentPiFamily_const _
  | cons G L ih =>
    exact isLaurentPiFamily_comp (isLaurentPiFamily_braidingRightWordExt L G)
      (isLaurentPiFamily_comp (isLaurentPiFamily_braidingLeftWordExt G L)
        (isLaurentPiFamily_kronecker
          (isLaurentPiFamily_smul (isLaurentQZeta_qZeta_zpow _) (isLaurentPiFamily_const _)) ih))

lemma isLaurentQZeta_twistVal (r : ℕ) (w : SoEvenWt r) :
    IsLaurentQZeta (fun t ↦ twistVal r w t) :=
  isLaurentQZeta_qZeta_zpow _

lemma isLaurentQZeta_centralChar (r : ℕ) (G : MinusculeRep r) (w : SoEvenWt r) :
    IsLaurentQZeta (fun t ↦ centralChar r G w t) :=
  isLaurentQZeta_sum Finset.univ _ fun _ _ ↦ isLaurentQZeta_qZeta_zpow _

/-! ### Central-Character Word Operator and Highest-Weight Eigenvalues -/

/-- Globally continuous and Laurent-in-$q_\zeta$ central-character operator on `TensorWordIdx L → ℂ`
obtained by taking the right partial trace of the double braiding with `[G]`. -/
noncomputable def centralWordExt {r : ℕ} (L : List (MinusculeRep r))
    (G : MinusculeRep r) (t : ℝ) :
    (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ) :=
  rightPartialTracePiExt L [G] t (braidingWordExt [G] L t ∘ₗ braidingWordExt L [G] t)

lemma isLaurentPiFamily_centralWordExt {r : ℕ} (L : List (MinusculeRep r))
    (G : MinusculeRep r) :
    IsLaurentPiFamily (fun t ↦ centralWordExt L G t) :=
  isLaurentPiFamily_rightPartialTracePiExt L [G]
    (isLaurentPiFamily_comp (isLaurentPiFamily_braidingWordExt [G] L)
      (isLaurentPiFamily_braidingWordExt L [G]))

lemma centralWordExt_eq {r : ℕ} (L : List (MinusculeRep r)) (G : MinusculeRep r)
    (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    centralWordExt L G t =
      toWordMap (SoEvenMod.rightPartialTrace
        ((β_ (tensorWordMod hr t ht L) (tensorWordMod hr t ht [G])).hom ≫
          (β_ (tensorWordMod hr t ht [G]) (tensorWordMod hr t ht L)).hom)) := by
  rw [centralWordExt, braidingWordExt_eq_braiding [G] L hr t ht,
    braidingWordExt_eq_braiding L [G] hr t ht, ← toWordPairMap_comp,
    rightPartialTracePiExt_eq]

/-- Naturality of `SoEvenMod.rightPartialTrace` for intertwining endomorphisms of `X ⊗ Y`. -/
lemma rightPartialTrace_natural {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X Y Z : SoEvenMod r hr t ht} (f : X ⟶ Z)
    (g₁ : X ⊗ Y ⟶ X ⊗ Y) (g₂ : Z ⊗ Y ⟶ Z ⊗ Y)
    (hcomm : g₁ ≫ (f ▷ Y) = (f ▷ Y) ≫ g₂) :
    SoEvenMod.rightPartialTrace g₁ ≫ f = f ≫ SoEvenMod.rightPartialTrace g₂ := by
  let evY : Y ⊗ Yᘁ ⟶ 𝟙_ (SoEvenMod r hr t ht) :=
    (TauCeti.pivotalIsoApp Y).hom ▷ Yᘁ ≫ ε_ Yᘁ Yᘁᘁ
  change ((ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫ g₁ ▷ Yᘁ ≫ (α_ X Y Yᘁ).hom ≫
      X ◁ evY ≫ (ρ_ X).hom) ≫ f =
    f ≫ ((ρ_ Z).inv ≫ Z ◁ η_ Y Yᘁ ≫ (α_ Z Y Yᘁ).inv ≫ g₂ ▷ Yᘁ ≫ (α_ Z Y Yᘁ).hom ≫
      Z ◁ evY ≫ (ρ_ Z).hom)
  simp only [Category.assoc]
  rw [← rightUnitor_naturality f, whisker_exchange_assoc f evY,
    ← associator_naturality_left_assoc f Y Yᘁ,
    ← comp_whiskerRight_assoc, hcomm, comp_whiskerRight_assoc,
    ← associator_inv_naturality_left_assoc f Y Yᘁ,
    whisker_exchange_assoc f (η_ Y Yᘁ), ← rightUnitor_inv_naturality_assoc f]

/-- Naturality of the right partial trace of the double braiding with any fixed object `Y`. -/
theorem rightPartialTrace_doubleBraiding_natural {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X Y Z : SoEvenMod r hr t ht} (f : X ⟶ Z) :
    SoEvenMod.rightPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ f =
      f ≫ SoEvenMod.rightPartialTrace ((β_ Z Y).hom ≫ (β_ Y Z).hom) := by
  refine rightPartialTrace_natural f _ _ ?_
  rw [Category.assoc, ← braiding_naturality_right, ← braiding_naturality_left_assoc]

/-- On a highest-weight vector `x` of weight `w` in `tensorWordMod hr t ht L`, the operator
`centralWordExt L G t` acts by the minuscule central character `centralChar r G w t`. -/
theorem centralWordExt_hw_eigenvalue {r : ℕ} (L : List (MinusculeRep r)) (G : MinusculeRep r)
    (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) {w : SoEvenWt r}
    {x : (tensorWordMod hr t ht L).carrier}
    (hx : (tensorWordMod hr t ht L).wtProj w x = x)
    (hE : ∀ i : Fin r, (tensorWordMod hr t ht L).opE i x = 0) :
    centralWordExt L G t (tensorWordEquiv hr t ht L x) =
      centralChar r G w t • tensorWordEquiv hr t ht L x := by
  let X := tensorWordMod hr t ht L
  let Y := tensorWordMod hr t ht [G]
  let cOp : X ⟶ X := SoEvenMod.rightPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom)
  rw [centralWordExt_eq L G hr t ht, toWordMap_apply, LinearEquiv.symm_apply_apply]
  have hwt_fix : cOp.toLinearMap x = X.wtProj w (cOp.toLinearMap x) := by
    have hcomm := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x) (cOp.map_wtProj w)
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcomm
    have hx' : X.wtProj w x = x := hx
    rw [hx'] at hcomm
    exact hcomm
  have hhw := SoEvenMod.wtProj_rightPartialTrace_doubleBraiding_hw (Y := Y) hx hE
  have htr : LinearMap.trace ℂ Y.carrier
        (Y.wtDiag (fun u ↦ qZeta t ^ soEvenInner4 u.1 (2 • w + soEvenFourRho r).1)) =
      centralChar r G w t := by
    let eY := tensorWordEquiv hr t ht [G]
    let bY := (Pi.basisFun ℂ (TensorWordIdx [G])).map eY.symm
    rw [LinearMap.trace_eq_matrix_trace ℂ bY]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
    change ∑ p : G.idx × TensorWordIdx ([] : List (MinusculeRep r)), _ =
      ∑ p : G.idx, qZeta t ^ soEvenInner4 (G.wt p).1 (2 • w + soEvenFourRho r).1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_unique]
    have hbwt : Y.wtProj (G.wt a) (bY (a, ())) = bY (a, ()) := by
      have h := tensorWordEquiv_symm_wtProj hr t ht [G] (G.wt a) (a, ())
      have hwt_eq : tensorWordWt [G] (a, ()) = G.wt a := add_zero (G.wt a)
      simpa [bY, eY, Y, hwt_eq] using h
    rw [SoEvenMod.wtDiag_apply_of_wtProj Y _ hbwt, map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rw [hwt_fix, hhw, htr, map_smul]

/-- On a highest-weight vector `x` of weight `w` in `tensorWordMod hr t ht L`, the ribbon twist
operator `twistWordExt L t` acts by `twistVal r w t`. -/
theorem twistWordExt_hw_eigenvalue {r : ℕ} (L : List (MinusculeRep r))
    (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) {w : SoEvenWt r}
    {x : (tensorWordMod hr t ht L).carrier}
    (hx : (tensorWordMod hr t ht L).wtProj w x = x)
    (hE : ∀ i : Fin r, (tensorWordMod hr t ht L).opE i x = 0) :
    twistWordExt L t (tensorWordEquiv hr t ht L x) =
      twistVal r w t • tensorWordEquiv hr t ht L x := by
  rw [twistWordExt_eq_twist L hr t ht, toWordMap_apply, LinearEquiv.symm_apply_apply,
    SoEvenMod.twist_hom_apply_hw hx hE, map_smul]
  rfl

/-! ### Hermitian Joint Spectral Interpolation Projector -/

/-- Hermitian difference operator $\sum_j \overline{e_a(j) - e_b(j)} (T_j - e_b(j)\,\mathrm{id})$
separating joint eigenspace `a` from `b`. -/
noncomputable def jointDiffOp {α ι : Type} {k : ℕ}
    (op : Fin k → ℝ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (ev : α → Fin k → ℝ → ℂ)
    (a b : α) (t : ℝ) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
  ∑ j : Fin k, star (ev a j t - ev b j t) • (op j t - ev b j t • LinearMap.id)

/-- Positive Hermitian denominator $\sum_j |e_a(j) - e_b(j)|^2$ for `jointDiffOp`. -/
noncomputable def jointDiffDen {α : Type} {k : ℕ}
    (ev : α → Fin k → ℝ → ℂ) (a b : α) (t : ℝ) : ℂ :=
  ∑ j : Fin k, star (ev a j t - ev b j t) * (ev a j t - ev b j t)

lemma isLaurentPiFamily_jointDiffOp {α ι : Type} [DecidableEq ι] {k : ℕ}
    {op : Fin k → ℝ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} {ev : α → Fin k → ℝ → ℂ}
    (hop : ∀ j, IsLaurentPiFamily (op j)) (hev : ∀ c j, IsLaurentQZeta (ev c j))
    (a b : α) :
    IsLaurentPiFamily (jointDiffOp op ev a b) := by
  refine isLaurentPiFamily_sum Finset.univ _ fun j _ ↦ ?_
  exact isLaurentPiFamily_smul ((hev a j).sub (hev b j)).star
    (isLaurentPiFamily_sub (hop j)
      (isLaurentPiFamily_smul (hev b j) (isLaurentPiFamily_const LinearMap.id)))

lemma isLaurentQZeta_jointDiffDen {α : Type} {k : ℕ}
    {ev : α → Fin k → ℝ → ℂ} (hev : ∀ c j, IsLaurentQZeta (ev c j)) (a b : α) :
    IsLaurentQZeta (jointDiffDen ev a b) :=
  isLaurentQZeta_sum Finset.univ _ fun j _ ↦
    ((hev a j).sub (hev b j)).star.mul ((hev a j).sub (hev b j))

lemma jointDiffDen_ne_zero_iff {α : Type} {k : ℕ}
    (ev : α → Fin k → ℝ → ℂ) (a b : α) (t : ℝ) :
    jointDiffDen ev a b t ≠ 0 ↔ ∃ j : Fin k, ev a j t ≠ ev b j t := by
  have hreal : jointDiffDen ev a b t =
      ((∑ j : Fin k, ‖ev a j t - ev b j t‖ ^ 2 : ℝ) : ℂ) := by
    rw [jointDiffDen, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  rw [hreal, ne_eq, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)]
  push Not
  constructor
  · rintro ⟨j, _, hj⟩
    refine ⟨j, fun heq ↦ hj ?_⟩
    rw [heq, sub_self, norm_zero, zero_pow (by decide)]
  · rintro ⟨j, hj⟩
    refine ⟨j, Finset.mem_univ j, ?_⟩
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hj))

/-- Joint spectral interpolation projector isolating joint eigenspace `a` from all `b ∈ l` with
`b ≠ a`. -/
noncomputable def jointProjList {α ι : Type} [DecidableEq α] {k : ℕ}
    (op : Fin k → ℝ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (ev : α → Fin k → ℝ → ℂ)
    (a : α) : List α → ℝ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)
  | [], _ => LinearMap.id
  | b :: l, t =>
    if b = a then jointProjList op ev a l t
    else ((jointDiffDen ev a b t)⁻¹ • jointDiffOp op ev a b t) ∘ₗ jointProjList op ev a l t

lemma isRationalPiFamily_jointProjList {α ι : Type} [DecidableEq α] [Finite ι] [DecidableEq ι]
    {k : ℕ} {S : Set ℝ}
    {op : Fin k → ℝ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} {ev : α → Fin k → ℝ → ℂ}
    (hop : ∀ j, IsLaurentPiFamily (op j)) (hev : ∀ c j, IsLaurentQZeta (ev c j))
    (a : α) (l : List α)
    (hsep : ∀ b ∈ l, b ≠ a → ∀ t ∈ S, ∃ j : Fin k, ev a j t ≠ ev b j t) :
    IsRationalPiFamily S (jointProjList op ev a l) := by
  induction l with
  | nil => exact isRationalPiFamily_const S LinearMap.id
  | cons b l ih =>
    have ih' := ih fun c hc hca t ht ↦ hsep c (List.mem_cons_of_mem b hc) hca t ht
    by_cases hba : b = a
    · refine isRationalPiFamily_congr ih' fun t _ ↦ ?_
      simp [jointProjList, hba]
    · have hne : ∀ t ∈ S, jointDiffDen ev a b t ≠ 0 := fun t ht ↦
        (jointDiffDen_ne_zero_iff ev a b t).mpr (hsep b List.mem_cons_self hba t ht)
      have hfac : IsRationalPiFamily S
          (fun t ↦ (jointDiffDen ev a b t)⁻¹ • jointDiffOp op ev a b t) :=
        isRationalPiFamily_smul ((isLaurentQZeta_jointDiffDen hev a b).toRational S |>.inv hne)
          ((isLaurentPiFamily_jointDiffOp hop hev a b).toRational S)
      refine isRationalPiFamily_congr (isRationalPiFamily_comp hfac ih') fun t _ ↦ ?_
      simp [jointProjList, hba]

lemma jointProjList_comm {α ι : Type} [DecidableEq α] {k : ℕ}
    (op : Fin k → ℝ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (ev : α → Fin k → ℝ → ℂ)
    (a : α) (l : List α) (t : ℝ) (T : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hT : ∀ j : Fin k, T ∘ₗ op j t = op j t ∘ₗ T) :
    T ∘ₗ jointProjList op ev a l t = jointProjList op ev a l t ∘ₗ T := by
  have hdiff : ∀ b : α, T ∘ₗ jointDiffOp op ev a b t = jointDiffOp op ev a b t ∘ₗ T := by
    intro b
    apply LinearMap.ext; intro v
    simp only [jointDiffOp, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
      LinearMap.smul_apply, map_smul, LinearMap.sub_apply, map_sub, LinearMap.id_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := congrArg (fun f : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) ↦ f v) (hT j)
    simp only [LinearMap.comp_apply] at hj
    rw [hj]
  induction l with
  | nil => simp [jointProjList]
  | cons b l ih =>
    dsimp only [jointProjList]
    split_ifs with hba
    · exact ih
    · apply LinearMap.ext; intro v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
      have h1 := congrArg (fun f : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) ↦ f (jointProjList op ev a l t v))
        (hdiff b)
      have h2 := congrArg (fun f : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) ↦ f v) ih
      simp only [LinearMap.comp_apply] at h1 h2
      rw [h1, h2]

lemma jointProjList_apply_same {α ι : Type} [DecidableEq α] {k : ℕ}
    (op : Fin k → ℝ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (ev : α → Fin k → ℝ → ℂ)
    (a : α) (l : List α) (t : ℝ) (v : ι → ℂ)
    (hv : ∀ j : Fin k, op j t v = ev a j t • v)
    (hsep : ∀ b ∈ l, b ≠ a → ∃ j : Fin k, ev a j t ≠ ev b j t) :
    jointProjList op ev a l t v = v := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have ih' := ih fun c hc hca ↦ hsep c (List.mem_cons_of_mem b hc) hca
    dsimp only [jointProjList]
    split_ifs with hba
    · exact ih'
    · rw [LinearMap.comp_apply, ih', LinearMap.smul_apply, jointDiffOp, LinearMap.sum_apply]
      have hsum : (∑ j : Fin k,
            ((star (ev a j t - ev b j t) • (op j t - ev b j t • LinearMap.id)) :
              (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) v) =
          jointDiffDen ev a b t • v := by
        rw [jointDiffDen, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [LinearMap.smul_apply, LinearMap.sub_apply, hv j, LinearMap.smul_apply,
          LinearMap.id_apply, ← sub_smul, smul_smul]
      rw [hsum, smul_smul, inv_mul_cancel₀
        ((jointDiffDen_ne_zero_iff ev a b t).mpr (hsep b List.mem_cons_self hba)), one_smul]

lemma jointProjList_apply_other {α ι : Type} [DecidableEq α] {k : ℕ}
    (op : Fin k → ℝ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (ev : α → Fin k → ℝ → ℂ)
    (a : α) (l : List α) (t : ℝ) (b : α) (hb : b ∈ l) (hba : b ≠ a) (v : ι → ℂ)
    (hv : ∀ j : Fin k, op j t v = ev b j t • v) :
    jointProjList op ev a l t v = 0 := by
  have hstep : ∀ c : α, jointDiffOp op ev a c t v =
      (∑ j : Fin k, star (ev a j t - ev c j t) * (ev b j t - ev c j t)) • v := by
    intro c
    rw [jointDiffOp, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.sub_apply, hv j, LinearMap.smul_apply,
      LinearMap.id_apply, ← sub_smul, smul_smul]
  have hrec : ∀ m : List α, ∃ s : ℂ, jointProjList op ev a m t v = s • v := by
    intro m; induction m with
    | nil => exact ⟨1, by simp [jointProjList]⟩
    | cons c m ihm =>
      rcases ihm with ⟨s, hs⟩
      dsimp only [jointProjList]
      split_ifs with hca
      · exact ⟨s, hs⟩
      · refine ⟨(jointDiffDen ev a c t)⁻¹ *
          (∑ j : Fin k, star (ev a j t - ev c j t) * (ev b j t - ev c j t)) * s, ?_⟩
        rw [LinearMap.comp_apply, hs, map_smul, LinearMap.smul_apply, hstep c, smul_smul,
          smul_smul]
        congr 1; ring
  induction l with
  | nil => cases hb
  | cons c l ih =>
    dsimp only [jointProjList]
    rcases List.mem_cons.mp hb with rfl | hbl
    · simp only [hba, ↓reduceIte, LinearMap.comp_apply]
      rcases hrec l with ⟨s, hs⟩
      rw [hs, map_smul, LinearMap.smul_apply, hstep b]
      have h0 : ∑ j : Fin k, star (ev a j t - ev b j t) * (ev b j t - ev b j t) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp
      rw [h0, zero_smul, smul_zero, smul_zero]
    · split_ifs with hca
      · exact ih hbl
      · rw [LinearMap.comp_apply, ih hbl, map_zero]

end CategoryTheory
