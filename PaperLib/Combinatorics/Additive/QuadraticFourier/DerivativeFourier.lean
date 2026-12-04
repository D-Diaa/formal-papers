module

public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import Mathlib.Data.Matrix.Basic

import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Directional-Derivative Walsh–Fourier Calculus on $\mathbb{F}_2^n$

Develops the real Gowers uniformity bridge to `AddCommGroup.gowersNorm` and the fourth- and
sixth-moment Walsh–Fourier calculus for multiplicative directional derivatives on
$\mathbb{F}_2^n$.

## Main definitions

* `PaperLib.QuadraticFourier.realGowersNorm`: the real-valued $d$-th Gowers uniformity functional
  $\|f\|_{U^d(G)}$ on a finite abelian group $G$, wrapping `AddCommGroup.gowersNorm`.
* `PaperLib.QuadraticFourier.f2Sign`, `PaperLib.QuadraticFourier.f2Walsh`: the additive sign
  character $\sigma : \mathrm{ZMod}\,2 \to \mathbb{R}$ and Walsh characters
  $w_\alpha(x) = (-1)^{\langle \alpha, x \rangle}$ on $\mathbb{F}_2^n$.
* `PaperLib.QuadraticFourier.f2Inner`, `PaperLib.QuadraticFourier.f2Fourier`,
  `PaperLib.QuadraticFourier.f2Conv`: the normalized $L^2$ inner product, Walsh–Fourier
  transform, and normalized convolution on $\mathbb{F}_2^n$.
* `PaperLib.QuadraticFourier.f2Deriv`, `PaperLib.QuadraticFourier.IsF2BoolFun`: the
  multiplicative directional derivative $f_y(x) = f(x) f(x + y)$ and Boolean-valuedness
  predicate $f : \mathbb{F}_2^n \to \{-1, 1\}$.

## Main results

* `PaperLib.QuadraticFourier.realGowersNorm_pow_two_pow_finset`,
  `PaperLib.QuadraticFourier.realGowersNorm_succ_pow_eq_expect_deriv`,
  `PaperLib.QuadraticFourier.realGowersNorm_mono`: subset-sum cube expansion, derivative slice
  recurrence, and monotonicity of the real Gowers uniformity norm.
* `PaperLib.QuadraticFourier.f2Fourier_inversion`, `PaperLib.QuadraticFourier.f2Plancherel`,
  `PaperLib.QuadraticFourier.f2Parseval`, `PaperLib.QuadraticFourier.f2Fourier_f2Conv`:
  Walsh–Fourier inversion, Plancherel/Parseval identities, and the convolution theorem.
* `PaperLib.QuadraticFourier.realGowersNorm_two_pow_four_eq_sum_pow_four`,
  `PaperLib.QuadraticFourier.realGowersNorm_three_pow_eight_eq_expect_sum_pow_four`:
  $\|f\|_{U^2}^4 = \sum_\alpha \widehat{f}(\alpha)^4$ and
  $\|f\|_{U^3}^8 = \mathbb{E}_y \sum_\alpha \widehat{f_y}(\alpha)^4$.
* `PaperLib.QuadraticFourier.expect_f2Inner_f2Deriv_sq_eq_sum_pow_four`,
  `PaperLib.QuadraticFourier.f2Conv_f2Deriv_self_comm`,
  `PaperLib.QuadraticFourier.expect_sum_mul_f2Fourier_sq_eq_expect_sum_pow_six`:
  fourth-moment derivative inner-product identity, self-convolution symmetry
  $(f_x \ast f_x)(s) = (f_s \ast f_s)(x)$, and the sixth-moment derivative Fourier identity.
* `PaperLib.QuadraticFourier.f2Fourier_sum_f2Fourier_sq_mulVec_add`,
  `PaperLib.QuadraticFourier.sum_f2Fourier_sq_mulVec_add_le`,
  `PaperLib.QuadraticFourier.f2Fourier_f2Deriv_eq_zero_of_dotProduct_eq_one`:
  positivity of $\widehat{F}(x) = \widehat{f_x}(D^{\mathrm{T}} x)^2$ for
  $F(z) = \sum_y \widehat{f_y}(D y + z)^2$, global maximality at $z = 0$, and orthogonality
  vanishing $\widehat{f_y}(x) = 0$ when $\langle x, y \rangle = 1$.

## References

* W. T. Gowers, *A new proof of Szemerédi's theorem*, Geometric and Functional Analysis
  **11** (2001), 465–588. DOI: 10.1007/s00039-001-0332-9.
* A. Samorodnitsky, *Low-degree tests at large distances*, Proceedings of the 39th Annual ACM
  Symposium on Theory of Computing (STOC 2007), 506–515. DOI: 10.1145/1250790.1250864.
* B. Green and T. Tao, *An inverse theorem for the Gowers $U^3(G)$ norm*, Proceedings of the
  Edinburgh Mathematical Society **51** (2008), 73–153. DOI: 10.1017/s0013091505000325.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014.
  DOI: 10.1017/cbo9781139814782.
-/

public section

open scoped BigOperators

namespace PaperLib.QuadraticFourier

/-! ### 1. Real Gowers Uniformity Functional on Finite Abelian Groups -/

private def boolCubeEquivFinset (d : ℕ) : (Fin d → Bool) ≃ Finset (Fin d) where
  toFun ω := Finset.univ.filter fun i ↦ ω i = true
  invFun S := fun i ↦ decide (i ∈ S)
  left_inv ω := by ext i; simp
  right_inv S := by ext i; simp

private lemma cubeShift_eq_sum_filter {G : Type*} [AddCommMonoid G] {d : ℕ}
    (ω : Fin d → Bool) (h : Fin d → G) :
    AddCommGroup.cubeShift ω h = ∑ i ∈ Finset.univ.filter (fun i ↦ ω i = true), h i := by
  rw [AddCommGroup.cubeShift_def, Finset.sum_filter]

section RealGowers

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The $d$-th Gowers uniformity functional $\|f\|_{U^d(G)}$ of a real-valued function
$f : G \to \mathbb{R}$, defined via `AddCommGroup.gowersNorm` applied to `(f · : ℂ)`. -/
@[expose] noncomputable def realGowersNorm (d : ℕ) (f : G → ℝ) : ℝ :=
  AddCommGroup.gowersNorm d (fun x ↦ (f x : ℂ))

/-- Definitional unfolding of `PaperLib.QuadraticFourier.realGowersNorm`. -/
lemma realGowersNorm_def (d : ℕ) (f : G → ℝ) :
    realGowersNorm d f = AddCommGroup.gowersNorm d (fun x ↦ (f x : ℂ)) := rfl

private lemma parityConj_ofReal (k : ℕ) (r : ℝ) :
    AddCommGroup.parityConj k (r : ℂ) = (r : ℂ) := by
  rw [AddCommGroup.parityConj_def]
  split_ifs
  · rfl
  · exact Complex.conj_ofReal r

/-- Nonnegativity of `realGowersNorm d f` for $d \ge 1$. -/
theorem realGowersNorm_nonneg {d : ℕ} (hd : 1 ≤ d) (f : G → ℝ) : 0 ≤ realGowersNorm d f :=
  AddCommGroup.gowersNorm_nonneg hd _

/-- For $d \ge 1$, the $2^d$-th power of `realGowersNorm d f` equals the uniform hypercube moment
$\mathbb{E}_{x, h} \prod_{\omega \in \{0, 1\}^d} f(x + \omega \cdot h)$. -/
theorem realGowersNorm_pow_two_pow {d : ℕ} (hd : 1 ≤ d) (f : G → ℝ) :
    realGowersNorm d f ^ (2 ^ d) =
      𝔼 x : G, 𝔼 h : Fin d → G, ∏ ω : Fin d → Bool, f (x + AddCommGroup.cubeShift ω h) := by
  rw [realGowersNorm_def, AddCommGroup.gowersNorm_pow_two_pow hd, AddCommGroup.gowersBoxDiag_def,
    AddCommGroup.gowersBoxInner_def]
  have hcast :
      (𝔼 x : G, 𝔼 h : Fin d → G,
        ∏ ω : Fin d → Bool,
          AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
            ((f (x + AddCommGroup.cubeShift ω h) : ℝ) : ℂ)) =
      ((𝔼 x : G, 𝔼 h : Fin d → G,
        ∏ ω : Fin d → Bool, f (x + AddCommGroup.cubeShift ω h) : ℝ) : ℂ) := by
    simp_rw [parityConj_ofReal, Fintype.expect_eq_sum_div_card]
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- Subset-product formula for `realGowersNorm d f ^ (2 ^ d)` ($d \ge 1$):
$\|f\|_{U^d}^{2^d} = \mathbb{E}_{x, h} \prod_{S \subseteq [d]} f(x + \sum_{i \in S} h_i)$. -/
theorem realGowersNorm_pow_two_pow_finset {d : ℕ} (hd : 1 ≤ d) (f : G → ℝ) :
    realGowersNorm d f ^ (2 ^ d) =
      𝔼 x : G, 𝔼 h : Fin d → G, ∏ S : Finset (Fin d), f (x + ∑ i ∈ S, h i) := by
  rw [realGowersNorm_pow_two_pow hd]
  refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun h _ ↦ ?_
  refine Fintype.prod_equiv (boolCubeEquivFinset d) _ _ fun ω ↦ ?_
  dsimp [boolCubeEquivFinset]
  rw [cubeShift_eq_sum_filter]

/-- Derivative slice recurrence: for $d \ge 1$,
$\|f\|_{U^{d+1}}^{2^{d+1}} = \mathbb{E}_{y \in G} \|f_y\|_{U^d}^{2^d}$ where
$f_y(x) = f(x) f(x + y)$. -/
theorem realGowersNorm_succ_pow_eq_expect_deriv {d : ℕ} (hd : 1 ≤ d) (f : G → ℝ) :
    realGowersNorm (d + 1) f ^ (2 ^ (d + 1)) =
      𝔼 y : G, realGowersNorm d (fun x ↦ f x * f (x + y)) ^ (2 ^ d) := by
  have h1 := AddCommGroup.gowersBoxDiag_succ_eq_expect_mulDeriv hd (fun x ↦ (f x : ℂ))
  have hderiv : ∀ y : G, AddCommGroup.mulDeriv y (fun x ↦ (f x : ℂ)) =
      fun x ↦ ((f x * f (x + y) : ℝ) : ℂ) := by
    intro y; ext x
    rw [AddCommGroup.mulDeriv_apply, Complex.conj_ofReal, mul_comm, ← Complex.ofReal_mul]
  rw [realGowersNorm_def, AddCommGroup.gowersNorm_pow_two_pow (by omega : 1 ≤ d + 1)]
  have hre : (AddCommGroup.gowersBoxDiag (d + 1) (fun x ↦ (f x : ℂ))).re =
      𝔼 y : G, (AddCommGroup.gowersBoxDiag d (fun x ↦ ((f x * f (x + y) : ℝ) : ℂ))).re := by
    rw [h1]
    simp_rw [hderiv, Fintype.expect_eq_sum_div_card]
    have hsum : (∑ y : G, AddCommGroup.gowersBoxDiag d (fun x ↦ ((f x * f (x + y) : ℝ) : ℂ))) /
        (Fintype.card G : ℂ) =
        ∑ y : G, AddCommGroup.gowersBoxDiag d (fun x ↦ ((f x * f (x + y) : ℝ) : ℂ)) *
          ((Fintype.card G : ℝ)⁻¹ : ℂ) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      push_cast
      rfl
    have hinv_re : ∀ z : ℂ,
        (z * ((Fintype.card G : ℝ)⁻¹ : ℂ)).re = z.re / Fintype.card G := fun z ↦ by
      rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, div_eq_mul_inv]
    rw [hsum, Complex.re_sum]
    simp_rw [hinv_re]
    rw [← Finset.sum_div]
  rw [hre]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  rw [realGowersNorm_def, AddCommGroup.gowersNorm_pow_two_pow hd]

/-- First Gowers uniformity norm identity: $\|f\|_{U^1} = |\mathbb{E}_{x \in G} f(x)|$. -/
theorem realGowersNorm_one_eq_abs_expect (f : G → ℝ) :
    realGowersNorm 1 f = |𝔼 x : G, f x| := by
  rw [realGowersNorm_def, AddCommGroup.gowersNorm_one_eq_norm_expect]
  have hcast : (𝔼 x : G, (f x : ℂ)) = ((𝔼 x : G, f x : ℝ) : ℂ) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

/-- Translation invariance of `realGowersNorm`. -/
theorem realGowersNorm_translate (d : ℕ) (f : G → ℝ) (a : G) :
    realGowersNorm d (fun x ↦ f (x + a)) = realGowersNorm d f :=
  AddCommGroup.gowersNorm_translate d (fun x ↦ (f x : ℂ)) a

/-- Monotonicity of `realGowersNorm` in $d$: for $1 \le d_1 \le d_2$,
$\|f\|_{U^{d_1}} \le \|f\|_{U^{d_2}}$. -/
theorem realGowersNorm_mono {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) (f : G → ℝ) :
    realGowersNorm d₁ f ≤ realGowersNorm d₂ f :=
  AddCommGroup.gowersNorm_mono hd₁ hle _

/-- Triangle inequality for `realGowersNorm` ($d \ge 1$). -/
theorem realGowersNorm_add_le {d : ℕ} (hd : 1 ≤ d) (f g : G → ℝ) :
    realGowersNorm d (f + g) ≤ realGowersNorm d f + realGowersNorm d g := by
  simpa [realGowersNorm_def, Pi.add_def] using
    AddCommGroup.gowersNorm_add_le hd (fun x ↦ (f x : ℂ)) (fun x ↦ (g x : ℂ))

/-- Pointwise $[-1, 1]$-boundedness implies `realGowersNorm d f ≤ 1` for $d \ge 1$. -/
theorem realGowersNorm_le_one {d : ℕ} (hd : 1 ≤ d) {f : G → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    realGowersNorm d f ≤ 1 := by
  refine AddCommGroup.gowersNorm_le_one_of_norm_le_one hd fun x ↦ ?_
  simpa [Complex.norm_real] using hf x

end RealGowers

/-! ### 2. Hypercube Walsh–Fourier Transform and Directional-Derivative Calculus -/

section HypercubeFourier

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma f2Vec_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i; exact zmod2_add_self (x i)

private lemma expect_swap3 {α : Type*} [Fintype α] (H : α → α → α → ℝ) :
    (𝔼 x : α, 𝔼 y : α, 𝔼 s : α, H x y s) = 𝔼 s : α, 𝔼 x : α, 𝔼 y : α, H x y s := by
  have hsum : (∑ x : α, ∑ y : α, ∑ s : α, H x y s) = ∑ s : α, ∑ x : α, ∑ y : α, H x y s :=
    calc (∑ x : α, ∑ y : α, ∑ s : α, H x y s)
        = ∑ x : α, ∑ s : α, ∑ y : α, H x y s :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ s : α, ∑ x : α, ∑ y : α, H x y s := Finset.sum_comm
  simp_rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  rw [hsum]

/-- Additive-to-multiplicative sign character $\sigma : \mathrm{ZMod}\,2 \to \mathbb{R}$ sending
$0 \mapsto 1$ and $1 \mapsto -1$. -/
@[expose] def f2Sign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

/-- Definitional unfolding of `PaperLib.QuadraticFourier.f2Sign`. -/
lemma f2Sign_def (a : ZMod 2) : f2Sign a = if a = 0 then 1 else -1 := rfl

@[simp] lemma f2Sign_zero : f2Sign 0 = 1 := rfl

@[simp] lemma f2Sign_one : f2Sign 1 = -1 := rfl

/-- `f2Sign a` equals $(-1)^{a.\mathrm{val}}$. -/
theorem f2Sign_eq_neg_one_pow (a : ZMod 2) : f2Sign a = (-1 : ℝ) ^ a.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    norm_num [f2Sign, ZMod.val_zero, ZMod.val_one]

/-- Character homomorphism law: `f2Sign (a + b) = f2Sign a * f2Sign b`. -/
theorem f2Sign_add (a b : ZMod 2) : f2Sign (a + b) = f2Sign a * f2Sign b := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [f2Sign, h11]

@[simp] theorem f2Sign_mul_self (a : ZMod 2) : f2Sign a * f2Sign a = 1 := by
  rw [← f2Sign_add, zmod2_add_self, f2Sign_zero]

@[simp] theorem f2Sign_sq (a : ZMod 2) : f2Sign a ^ 2 = 1 := by
  rw [sq, f2Sign_mul_self]

/-- Every value of `f2Sign` is either `1` or `-1`. -/
theorem f2Sign_eq_one_or_neg_one (a : ZMod 2) : f2Sign a = 1 ∨ f2Sign a = -1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

@[simp] theorem abs_f2Sign (a : ZMod 2) : |f2Sign a| = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

/-- Walsh character $w_\alpha(x) = (-1)^{\langle \alpha, x \rangle}$ on $\mathrm{Fin}\,n \to
\mathrm{ZMod}\,2$. -/
@[expose] def f2Walsh {n : ℕ} (α x : Fin n → ZMod 2) : ℝ := f2Sign (dotProduct α x)

/-- Definitional unfolding of `PaperLib.QuadraticFourier.f2Walsh`. -/
lemma f2Walsh_def {n : ℕ} (α x : Fin n → ZMod 2) :
    f2Walsh α x = f2Sign (dotProduct α x) := rfl

@[simp] lemma f2Walsh_zero_left {n : ℕ} (x : Fin n → ZMod 2) : f2Walsh 0 x = 1 := by
  simp [f2Walsh]

@[simp] lemma f2Walsh_zero_right {n : ℕ} (α : Fin n → ZMod 2) : f2Walsh α 0 = 1 := by
  simp [f2Walsh]

/-- Symmetry of the Walsh character: `f2Walsh α x = f2Walsh x α`. -/
lemma f2Walsh_comm {n : ℕ} (α x : Fin n → ZMod 2) : f2Walsh α x = f2Walsh x α := by
  rw [f2Walsh_def, f2Walsh_def, dotProduct_comm]

/-- Multiplicativity of the Walsh character in the frequency variable. -/
lemma f2Walsh_add_left {n : ℕ} (α β x : Fin n → ZMod 2) :
    f2Walsh (α + β) x = f2Walsh α x * f2Walsh β x := by
  rw [f2Walsh_def, add_dotProduct, f2Sign_add]; rfl

/-- Multiplicativity of the Walsh character in the spatial variable. -/
lemma f2Walsh_add_right {n : ℕ} (α x y : Fin n → ZMod 2) :
    f2Walsh α (x + y) = f2Walsh α x * f2Walsh α y := by
  rw [f2Walsh_def, dotProduct_add, f2Sign_add]; rfl

@[simp] lemma f2Walsh_mul_self {n : ℕ} (α x : Fin n → ZMod 2) :
    f2Walsh α x * f2Walsh α x = 1 :=
  f2Sign_mul_self _

/-- Character orthogonality on $\mathbb{F}_2^n$:
$\mathbb{E}_x w_\alpha(x) = \delta_{\alpha, 0}$. -/
theorem expect_f2Walsh {n : ℕ} (α : Fin n → ZMod 2) :
    (𝔼 x : Fin n → ZMod 2, f2Walsh α x) = if α = 0 then 1 else 0 := by
  split_ifs with hα
  · subst hα; simp
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
    have hi₀_one : α i₀ = 1 := by
      rcases zmod2_eq_zero_or_one (α i₀) with h0 | h1
      · exact absurd h0 hi₀
      · exact h1
    let e : Fin n → ZMod 2 := Pi.single i₀ 1
    have hwe : f2Walsh α e = -1 := by
      simp [f2Walsh, e, hi₀_one]
    have hshift : (𝔼 x : Fin n → ZMod 2, f2Walsh α x) =
        -(𝔼 x : Fin n → ZMod 2, f2Walsh α x) := by
      calc (𝔼 x : Fin n → ZMod 2, f2Walsh α x)
          = 𝔼 x : Fin n → ZMod 2, f2Walsh α (x + e) :=
            (Fintype.expect_equiv (Equiv.addRight e) _ _ fun _ ↦ rfl).symm
        _ = 𝔼 x : Fin n → ZMod 2, -(f2Walsh α x) := by
            refine Finset.expect_congr rfl fun x _ ↦ ?_
            rw [f2Walsh_add_right, hwe, mul_neg_one]
        _ = -(𝔼 x : Fin n → ZMod 2, f2Walsh α x) := by
            simp [Fintype.expect_eq_sum_div_card]
    linarith

/-- Normalized $L^2$ inner product $\langle f, g \rangle = \mathbb{E}_x[f(x) g(x)]$ on
$\mathbb{F}_2^n$. -/
@[expose] noncomputable def f2Inner {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) : ℝ :=
  𝔼 x : Fin n → ZMod 2, f x * g x

/-- Walsh–Fourier coefficient $\widehat{f}(\alpha) = \mathbb{E}_x[f(x) w_\alpha(x)]$. -/
@[expose] noncomputable def f2Fourier {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (α : Fin n → ZMod 2) : ℝ :=
  𝔼 x : Fin n → ZMod 2, f x * f2Walsh α x

/-- Normalized convolution $(f \ast g)(x) = \mathbb{E}_u[f(u) g(u + x)]$ on $\mathbb{F}_2^n$. -/
@[expose] noncomputable def f2Conv {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) (x : Fin n → ZMod 2) : ℝ :=
  𝔼 u : Fin n → ZMod 2, f u * g (u + x)

/-- Multiplicative directional derivative $f_y(x) = f(x) f(x + y)$ on $\mathbb{F}_2^n$. -/
@[expose] def f2Deriv {n : ℕ} (y : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ℝ)
    (x : Fin n → ZMod 2) : ℝ :=
  f x * f (x + y)

/-- Boolean-valuedness predicate $f : \mathbb{F}_2^n \to \{-1, 1\}$. -/
@[expose] def IsF2BoolFun {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

/-- Pointwise self-product of a Boolean function equals $1$. -/
lemma IsF2BoolFun.mul_self {n : ℕ} {f : (Fin n → ZMod 2) → ℝ} (hf : IsF2BoolFun f)
    (x : Fin n → ZMod 2) : f x * f x = 1 := by
  rcases hf x with h | h <;> simp [h]

/-- Pointwise square of a Boolean function equals $1$. -/
lemma IsF2BoolFun.sq_eq_one {n : ℕ} {f : (Fin n → ZMod 2) → ℝ} (hf : IsF2BoolFun f)
    (x : Fin n → ZMod 2) : f x ^ 2 = 1 := by
  rw [sq, hf.mul_self x]

/-- Pointwise absolute value of a Boolean function equals $1$. -/
lemma IsF2BoolFun.abs_eq_one {n : ℕ} {f : (Fin n → ZMod 2) → ℝ} (hf : IsF2BoolFun f)
    (x : Fin n → ZMod 2) : |f x| = 1 := by
  rcases hf x with h | h <;> simp [h]

/-- Pointwise product of two Boolean functions is Boolean. -/
lemma IsF2BoolFun.mul {n : ℕ} {f g : (Fin n → ZMod 2) → ℝ}
    (hf : IsF2BoolFun f) (hg : IsF2BoolFun g) : IsF2BoolFun (f * g) := by
  intro x
  rcases hf x with h1 | h1 <;> rcases hg x with h2 | h2 <;> simp [h1, h2]

/-- Directional derivative of a Boolean function is Boolean. -/
lemma IsF2BoolFun.f2Deriv {n : ℕ} {f : (Fin n → ZMod 2) → ℝ} (hf : IsF2BoolFun f)
    (y : Fin n → ZMod 2) : IsF2BoolFun (PaperLib.QuadraticFourier.f2Deriv y f) := by
  intro x
  rcases hf x with h1 | h1 <;> rcases hf (x + y) with h2 | h2 <;>
    simp [PaperLib.QuadraticFourier.f2Deriv, h1, h2]

/-- Composing `f2Sign` with any `ZMod 2`-valued function yields a Boolean function. -/
lemma isF2BoolFun_f2Sign_comp {n : ℕ} (g : (Fin n → ZMod 2) → ZMod 2) :
    IsF2BoolFun (fun x ↦ f2Sign (g x)) :=
  fun x ↦ f2Sign_eq_one_or_neg_one (g x)

private lemma sum_f2Walsh_eq_card_ite {n : ℕ} (x y : Fin n → ZMod 2) :
    (∑ α : Fin n → ZMod 2, f2Walsh α x * f2Walsh α y) =
      if x = y then (Fintype.card (Fin n → ZMod 2) : ℝ) else 0 := by
  have h1 : ∀ α : Fin n → ZMod 2, f2Walsh α x * f2Walsh α y = f2Walsh (x + y) α := by
    intro α; rw [f2Walsh_comm α x, f2Walsh_comm α y, ← f2Walsh_add_left]
  simp_rw [h1]
  have hexp := expect_f2Walsh (x + y)
  rw [Fintype.expect_eq_sum_div_card] at hexp
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ZMod 2) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ α : Fin n → ZMod 2, f2Walsh (x + y) α) =
      (if x + y = 0 then (1 : ℝ) else 0) * Fintype.card (Fin n → ZMod 2) :=
    (div_eq_iff hcard_pos.ne').mp hexp
  have hxy : (x + y = 0) ↔ (x = y) := by
    constructor
    · intro h
      calc x = x + (y + y) := by rw [f2Vec_add_self, add_zero]
        _ = (x + y) + y := by rw [add_assoc]
        _ = y := by rw [h, zero_add]
    · rintro rfl; exact f2Vec_add_self x
  rw [hsum]
  split_ifs with h0 h1' h2'
  · simp
  · exact absurd (hxy.mp h0) h1'
  · exact absurd (hxy.mpr h2') h0
  · simp

/-- **Walsh–Fourier Inversion** on $\mathbb{F}_2^n$:
$f(x) = \sum_{\alpha \in \mathbb{F}_2^n} \widehat{f}(\alpha) w_\alpha(x)$. -/
theorem f2Fourier_inversion {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (x : Fin n → ZMod 2) :
    (∑ α : Fin n → ZMod 2, f2Fourier f α * f2Walsh α x) = f x := by
  simp_rw [f2Fourier, Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, ← Finset.sum_div,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ u : Fin n → ZMod 2,
      (∑ α : Fin n → ZMod 2, f u * f2Walsh α u * f2Walsh α x) =
        f u * ∑ α : Fin n → ZMod 2, f2Walsh α u * f2Walsh α x := by
    intro u; simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [hinner, sum_f2Walsh_eq_card_ite]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ZMod 2) :=
      Nat.cast_pos.mpr Fintype.card_pos
    exact mul_div_cancel_right₀ (f x) hcard_pos.ne'
  · intro u _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- **Plancherel Identity** on $\mathbb{F}_2^n$: $\langle f, g \rangle =
\sum_{\alpha \in \mathbb{F}_2^n} \widehat{f}(\alpha) \widehat{g}(\alpha)$. -/
theorem f2Plancherel {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) :
    f2Inner f g = ∑ α : Fin n → ZMod 2, f2Fourier f α * f2Fourier g α := by
  dsimp [f2Inner]
  conv_lhs =>
    arg 2; ext x
    rw [← f2Fourier_inversion f x, Finset.sum_mul]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have h1 : (∑ x : Fin n → ZMod 2, f2Fourier f α * f2Walsh α x * g x) =
      f2Fourier f α * ∑ x : Fin n → ZMod 2, g x * f2Walsh α x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h1, mul_div_assoc, ← Fintype.expect_eq_sum_div_card]
  rfl

/-- **Parseval Identity** on $\mathbb{F}_2^n$:
$\mathbb{E}_x f(x)^2 = \sum_\alpha \widehat{f}(\alpha)^2$. -/
theorem f2Parseval {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    (𝔼 x : Fin n → ZMod 2, f x ^ 2) = ∑ α : Fin n → ZMod 2, f2Fourier f α ^ 2 := by
  simpa [f2Inner, sq] using f2Plancherel f f

/-- For any Boolean function $f : \mathbb{F}_2^n \to \{-1, 1\}$,
$\sum_\alpha \widehat{f}(\alpha)^2 = 1$. -/
theorem IsF2BoolFun.sum_f2Fourier_sq {n : ℕ} {f : (Fin n → ZMod 2) → ℝ} (hf : IsF2BoolFun f) :
    (∑ α : Fin n → ZMod 2, f2Fourier f α ^ 2) = 1 := by
  rw [← f2Parseval]
  simp_rw [hf.sq_eq_one]
  simp

/-- Convolution–multiplication theorem: $\widehat{f \ast g}(\alpha) =
\widehat{f}(\alpha) \widehat{g}(\alpha)$. -/
theorem f2Fourier_f2Conv {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) (α : Fin n → ZMod 2) :
    f2Fourier (f2Conv f g) α = f2Fourier f α * f2Fourier g α := by
  dsimp [f2Fourier, f2Conv]
  simp_rw [Fintype.expect_eq_sum_div_card]
  have hswap :
      (∑ x : Fin n → ZMod 2, (∑ u : Fin n → ZMod 2, f u * g (u + x)) /
          (Fintype.card (Fin n → ZMod 2) : ℝ) * f2Walsh α x) =
        (∑ u : Fin n → ZMod 2, f u * f2Walsh α u *
          ∑ x : Fin n → ZMod 2, g (u + x) * f2Walsh α (u + x)) /
            (Fintype.card (Fin n → ZMod 2) : ℝ) := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc f u * g (u + x) * f2Walsh α x
        = f u * (f2Walsh α u * f2Walsh α u) * g (u + x) * f2Walsh α x := by
          rw [f2Walsh_mul_self, mul_one]
      _ = f u * f2Walsh α u * (g (u + x) * (f2Walsh α u * f2Walsh α x)) := by ring
      _ = f u * f2Walsh α u * (g (u + x) * f2Walsh α (u + x)) := by rw [← f2Walsh_add_right]
  rw [hswap]
  have hshift : ∀ u : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, g (u + x) * f2Walsh α (u + x)) =
        ∑ z : Fin n → ZMod 2, g z * f2Walsh α z := fun u ↦
    Fintype.sum_equiv (Equiv.addLeft u) _ _ fun _ ↦ rfl
  simp_rw [hshift, ← Finset.sum_mul]
  ring

/-- Commutativity of convolution on $\mathbb{F}_2^n$. -/
theorem f2Conv_comm {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) (x : Fin n → ZMod 2) :
    f2Conv f g x = f2Conv g f x := by
  dsimp [f2Conv]
  refine Fintype.expect_equiv (Equiv.addRight x) _ _ fun u ↦ ?_
  have hu : (u + x) + x = u := by rw [add_assoc, f2Vec_add_self, add_zero]
  change f u * g (u + x) = g (u + x) * f ((u + x) + x)
  rw [hu, mul_comm]

/-- **$U^2$–$\ell^4$ Identity** on $\mathbb{F}_2^n$:
$\|f\|_{U^2}^4 = \sum_{\alpha \in \mathbb{F}_2^n} \widehat{f}(\alpha)^4$. -/
theorem realGowersNorm_two_pow_four_eq_sum_pow_four {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    realGowersNorm 2 f ^ 4 = ∑ α : Fin n → ZMod 2, f2Fourier f α ^ 4 := by
  have hslice := realGowersNorm_succ_pow_eq_expect_deriv (d := 1) le_rfl f
  have h4 : 2 ^ (1 + 1) = 4 := rfl
  have h2 : 2 ^ 1 = 2 := rfl
  rw [h4, h2] at hslice
  rw [hslice]
  have hterm : ∀ y : Fin n → ZMod 2,
      realGowersNorm 1 (fun x ↦ f x * f (x + y)) ^ 2 = (f2Conv f f y) ^ 2 := by
    intro y
    rw [realGowersNorm_one_eq_abs_expect, sq_abs]
    rfl
  simp_rw [hterm, f2Parseval (f2Conv f f), f2Fourier_f2Conv]
  refine Finset.sum_congr rfl fun α _ ↦ by ring

/-- **$U^3$ Directional-Derivative $\ell^4$ Identity** on $\mathbb{F}_2^n$:
$\|f\|_{U^3}^8 = \mathbb{E}_y \sum_\alpha \widehat{f_y}(\alpha)^4$. -/
theorem realGowersNorm_three_pow_eight_eq_expect_sum_pow_four {n : ℕ}
    (f : (Fin n → ZMod 2) → ℝ) :
    realGowersNorm 3 f ^ 8 =
      𝔼 y : Fin n → ZMod 2, ∑ α : Fin n → ZMod 2, f2Fourier (f2Deriv y f) α ^ 4 := by
  have hslice := realGowersNorm_succ_pow_eq_expect_deriv (d := 2) (by norm_num) f
  have h8 : 2 ^ (2 + 1) = 8 := rfl
  have h4 : 2 ^ 2 = 4 := rfl
  rw [h8, h4] at hslice
  rw [hslice]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  exact realGowersNorm_two_pow_four_eq_sum_pow_four (f2Deriv y f)

/-- **Derivative Inner-Product Fourth-Moment Identity**: for all $f, g : \mathbb{F}_2^n \to
\mathbb{R}$, $\mathbb{E}_x \langle f_x, g_x \rangle^2 = \sum_\alpha \widehat{f g}(\alpha)^4$. -/
theorem expect_f2Inner_f2Deriv_sq_eq_sum_pow_four {n : ℕ}
    (f g : (Fin n → ZMod 2) → ℝ) :
    (𝔼 x : Fin n → ZMod 2, f2Inner (f2Deriv x f) (f2Deriv x g) ^ 2) =
      ∑ α : Fin n → ZMod 2, f2Fourier (f * g) α ^ 4 := by
  have hconv : ∀ x : Fin n → ZMod 2,
      f2Inner (f2Deriv x f) (f2Deriv x g) = f2Conv (f * g) (f * g) x := by
    intro x
    dsimp [f2Inner, f2Deriv, f2Conv]
    refine Finset.expect_congr rfl fun y _ ↦ by ring
  simp_rw [hconv, f2Parseval (f2Conv (f * g) (f * g)), f2Fourier_f2Conv]
  refine Finset.sum_congr rfl fun α _ ↦ by ring

/-- **Self-Convolution Derivative Symmetry**: $(f_x \ast f_x)(s) = (f_s \ast f_s)(x)$ for all
$x, s \in \mathbb{F}_2^n$. -/
theorem f2Conv_f2Deriv_self_comm {n : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    (x s : Fin n → ZMod 2) :
    f2Conv (f2Deriv x f) (f2Deriv x f) s = f2Conv (f2Deriv s f) (f2Deriv s f) x := by
  dsimp [f2Conv, f2Deriv]
  refine Finset.expect_congr rfl fun u _ ↦ ?_
  have huxs : u + s + x = u + x + s := by abel
  rw [huxs]
  ring

/-- **Sixth-Moment Derivative Fourier Identity**:
$\mathbb{E}_{x, y} \sum_{\alpha, \beta} \widehat{f_x}(\alpha)^2 \widehat{f_y}(\beta)^2
\widehat{f_{x+y}}(\alpha + \beta)^2 = \mathbb{E}_y \sum_\alpha \widehat{f_y}(\alpha)^6$. -/
theorem expect_sum_mul_f2Fourier_sq_eq_expect_sum_pow_six {n : ℕ}
    (f : (Fin n → ZMod 2) → ℝ) :
    (𝔼 x : Fin n → ZMod 2, 𝔼 y : Fin n → ZMod 2,
      ∑ α : Fin n → ZMod 2, ∑ β : Fin n → ZMod 2,
        f2Fourier (f2Deriv x f) α ^ 2 * f2Fourier (f2Deriv y f) β ^ 2 *
          f2Fourier (f2Deriv (x + y) f) (α + β) ^ 2) =
      𝔼 y : Fin n → ZMod 2, ∑ α : Fin n → ZMod 2, f2Fourier (f2Deriv y f) α ^ 6 := by
  have hxy : ∀ x y : Fin n → ZMod 2,
      (∑ α : Fin n → ZMod 2, ∑ β : Fin n → ZMod 2,
        f2Fourier (f2Deriv x f) α ^ 2 * f2Fourier (f2Deriv y f) β ^ 2 *
          f2Fourier (f2Deriv (x + y) f) (α + β) ^ 2) =
      𝔼 s : Fin n → ZMod 2,
        f2Conv (f2Deriv s f) (f2Deriv s f) x *
          f2Conv (f2Deriv s f) (f2Deriv s f) y *
          f2Conv (f2Deriv s f) (f2Deriv s f) (x + y) := by
    intro x y
    let C (z : Fin n → ZMod 2) : (Fin n → ZMod 2) → ℝ := f2Conv (f2Deriv z f) (f2Deriv z f)
    have hC_hat : ∀ z α, f2Fourier (C z) α = f2Fourier (f2Deriv z f) α ^ 2 := by
      intro z α; rw [f2Fourier_f2Conv, sq]
    have hprod_hat : ∀ γ : Fin n → ZMod 2,
        f2Fourier (C x * C y) γ =
          ∑ α : Fin n → ZMod 2, f2Fourier (C x) α * f2Fourier (C y) (α + γ) := by
      intro γ
      dsimp [f2Fourier]
      conv_lhs =>
        arg 2; ext s
        rw [← f2Fourier_inversion (C x) s, ← f2Fourier_inversion (C y) s, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul, Fintype.expect_eq_sum_div_card]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_div]
      rw [Finset.sum_eq_single (α + γ)]
      · have hw : ∀ s : Fin n → ZMod 2,
            f2Walsh α s * (f2Fourier (C y) (α + γ) * f2Walsh (α + γ) s) * f2Walsh γ s =
              f2Fourier (C y) (α + γ) := by
          intro s
          calc f2Walsh α s * (f2Fourier (C y) (α + γ) * f2Walsh (α + γ) s) * f2Walsh γ s
              = f2Fourier (C y) (α + γ) *
                  (f2Walsh (α + γ) s * (f2Walsh α s * f2Walsh γ s)) := by ring
            _ = f2Fourier (C y) (α + γ) * (f2Walsh (α + γ) s * f2Walsh (α + γ) s) := by
                  rw [← f2Walsh_add_left]
            _ = f2Fourier (C y) (α + γ) := by rw [f2Walsh_mul_self, mul_one]
        have hsum_s :
            (∑ s : Fin n → ZMod 2,
              f2Fourier (C x) α * f2Walsh α s *
                (f2Fourier (C y) (α + γ) * f2Walsh (α + γ) s) * f2Walsh γ s) =
            (Fintype.card (Fin n → ZMod 2) : ℝ) *
              (f2Fourier (C x) α * f2Fourier (C y) (α + γ)) := by
          have h1 : ∀ s : Fin n → ZMod 2,
              f2Fourier (C x) α * f2Walsh α s *
                  (f2Fourier (C y) (α + γ) * f2Walsh (α + γ) s) * f2Walsh γ s =
                f2Fourier (C x) α *
                  (f2Walsh α s *
                    (f2Fourier (C y) (α + γ) * f2Walsh (α + γ) s) * f2Walsh γ s) :=
            fun _ ↦ by ring
          simp_rw [h1, hw]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hsum_s]
        have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ZMod 2) :=
          Nat.cast_pos.mpr Fintype.card_pos
        rw [mul_div_cancel_left₀ _ hcard_pos.ne']
        dsimp [f2Fourier]
        rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
      · intro β _ hne
        have hne' : α + γ ≠ β := Ne.symm hne
        have h1 : (∑ s : Fin n → ZMod 2,
            f2Fourier (C x) α * f2Walsh α s *
              (f2Fourier (C y) β * f2Walsh β s) * f2Walsh γ s) =
            f2Fourier (C x) α * f2Fourier (C y) β *
              ∑ s : Fin n → ZMod 2, f2Walsh s (α + γ) * f2Walsh s β := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [f2Walsh_comm s (α + γ), f2Walsh_comm s β, f2Walsh_add_left]
          ring
        rw [h1, sum_f2Walsh_eq_card_ite]
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    calc (∑ α : Fin n → ZMod 2, ∑ β : Fin n → ZMod 2,
            f2Fourier (f2Deriv x f) α ^ 2 * f2Fourier (f2Deriv y f) β ^ 2 *
              f2Fourier (f2Deriv (x + y) f) (α + β) ^ 2)
        = ∑ α : Fin n → ZMod 2, ∑ γ : Fin n → ZMod 2,
            f2Fourier (C x) α * f2Fourier (C y) (α + γ) * f2Fourier (C (x + y)) γ := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          refine Fintype.sum_equiv (Equiv.addLeft α) _ _ fun β ↦ ?_
          change f2Fourier (f2Deriv x f) α ^ 2 * f2Fourier (f2Deriv y f) β ^ 2 *
              f2Fourier (f2Deriv (x + y) f) (α + β) ^ 2 =
            f2Fourier (C x) α * f2Fourier (C y) (α + (α + β)) * f2Fourier (C (x + y)) (α + β)
          simp_rw [← hC_hat]
          have hαβ : α + (α + β) = β := by rw [← add_assoc, f2Vec_add_self, zero_add]
          rw [hαβ]
      _ = ∑ γ : Fin n → ZMod 2, f2Fourier (C x * C y) γ * f2Fourier (C (x + y)) γ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [hprod_hat, Finset.sum_mul]
      _ = f2Inner (C x * C y) (C (x + y)) := (f2Plancherel _ _).symm
      _ = 𝔼 s : Fin n → ZMod 2,
            f2Conv (f2Deriv s f) (f2Deriv s f) x *
              f2Conv (f2Deriv s f) (f2Deriv s f) y *
              f2Conv (f2Deriv s f) (f2Deriv s f) (x + y) := by
          dsimp [f2Inner, C]
          refine Finset.expect_congr rfl fun s _ ↦ ?_
          rw [f2Conv_f2Deriv_self_comm f x s, f2Conv_f2Deriv_self_comm f y s,
            f2Conv_f2Deriv_self_comm f (x + y) s]
  simp_rw [hxy]
  rw [expect_swap3 (fun x y s ↦
    f2Conv (f2Deriv s f) (f2Deriv s f) x *
      f2Conv (f2Deriv s f) (f2Deriv s f) y *
      f2Conv (f2Deriv s f) (f2Deriv s f) (x + y))]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  let G : (Fin n → ZMod 2) → ℝ := f2Conv (f2Deriv s f) (f2Deriv s f)
  have hG_conv :
      (𝔼 x : Fin n → ZMod 2, 𝔼 y : Fin n → ZMod 2, G x * G y * G (x + y)) =
        f2Inner G (f2Conv G G) := by
    dsimp [f2Inner, f2Conv]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← mul_div_assoc,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ by rw [add_comm y x]; ring
  rw [hG_conv, f2Plancherel]
  simp_rw [f2Fourier_f2Conv, G, f2Fourier_f2Conv]
  refine Finset.sum_congr rfl fun α _ ↦ by ring

private lemma sum_swap_double {α : Type*} [Fintype α] (H : α → α → α → ℝ) (N : ℝ) :
    (∑ z : α, (∑ y : α, (∑ u : α, H z y u) / N) * 1) / N =
      (∑ y : α, (∑ u : α, ∑ z : α, H z y u) / N) / N := by
  simp_rw [mul_one, ← Finset.sum_div]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm

/-- **Shifted Square-Fourier Positivity Lemma**: for $F(z) = \sum_{y \in \mathbb{F}_2^n}
\widehat{f_y}(D y + z)^2$, one has $\widehat{F}(x) = \widehat{f_x}(D^{\mathrm{T}} x)^2$. -/
theorem f2Fourier_sum_f2Fourier_sq_mulVec_add {n : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    (D : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    f2Fourier (fun z ↦ ∑ y : Fin n → ZMod 2, f2Fourier (f2Deriv y f) (D.mulVec y + z) ^ 2) x =
      f2Fourier (f2Deriv x f) (D.transpose.mulVec x) ^ 2 := by
  have hsq : ∀ y α : Fin n → ZMod 2,
      f2Fourier (f2Deriv y f) α ^ 2 = f2Fourier (f2Conv (f2Deriv y f) (f2Deriv y f)) α := by
    intro y α; rw [f2Fourier_f2Conv, sq]
  simp_rw [hsq]
  dsimp [f2Fourier]
  simp_rw [Fintype.expect_eq_sum_div_card]
  set N : ℝ := (Fintype.card (Fin n → ZMod 2) : ℝ)
  have hcard_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hpull : ∀ z : Fin n → ZMod 2,
      (∑ y : Fin n → ZMod 2,
        (∑ u : Fin n → ZMod 2,
          f2Conv (f2Deriv y f) (f2Deriv y f) u * f2Walsh (D.mulVec y + z) u) /
          N) * f2Walsh x z =
      (∑ y : Fin n → ZMod 2,
        (∑ u : Fin n → ZMod 2,
          f2Conv (f2Deriv y f) (f2Deriv y f) u * f2Walsh (D.mulVec y) u *
            (f2Walsh z u * f2Walsh z x)) / N) * 1 := by
    intro z
    rw [mul_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [f2Walsh_add_left, f2Walsh_comm x z]
    ring
  simp_rw [hpull]
  rw [sum_swap_double (fun z y u ↦
    f2Conv (f2Deriv y f) (f2Deriv y f) u * f2Walsh (D.mulVec y) u *
      (f2Walsh z u * f2Walsh z x)) N]
  have hfactor_z : ∀ y u : Fin n → ZMod 2,
      (∑ z : Fin n → ZMod 2,
        f2Conv (f2Deriv y f) (f2Deriv y f) u * f2Walsh (D.mulVec y) u *
          (f2Walsh z u * f2Walsh z x)) =
      f2Conv (f2Deriv y f) (f2Deriv y f) u * f2Walsh (D.mulVec y) u *
        ∑ z : Fin n → ZMod 2, f2Walsh z u * f2Walsh z x :=
    fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  simp_rw [hfactor_z, sum_f2Walsh_eq_card_ite]
  have hcollapse : ∀ y : Fin n → ZMod 2,
      (∑ u : Fin n → ZMod 2, f2Conv (f2Deriv y f) (f2Deriv y f) u * f2Walsh (D.mulVec y) u *
          (if u = x then (Fintype.card (Fin n → ZMod 2) : ℝ) else 0)) / N =
      f2Conv (f2Deriv x f) (f2Deriv x f) y * f2Walsh (D.transpose.mulVec x) y := by
    intro y
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      change f2Conv (f2Deriv y f) (f2Deriv y f) x * f2Walsh (D.mulVec y) x * N / N = _
      rw [mul_div_cancel_right₀ _ hcard_pos.ne', f2Conv_f2Deriv_self_comm f y x]
      congr 1
      rw [f2Walsh_def, f2Walsh_def, dotProduct_comm (D.mulVec y) x, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    · intro u _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  simp_rw [hcollapse]

/-- Consequence of `f2Fourier_sum_f2Fourier_sq_mulVec_add`: the shifted square-Fourier sum attains
its global maximum at $z = 0$. -/
theorem sum_f2Fourier_sq_mulVec_add_le {n : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    (D : Matrix (Fin n) (Fin n) (ZMod 2)) (z : Fin n → ZMod 2) :
    (∑ y : Fin n → ZMod 2, f2Fourier (f2Deriv y f) (D.mulVec y + z) ^ 2) ≤
      ∑ y : Fin n → ZMod 2, f2Fourier (f2Deriv y f) (D.mulVec y) ^ 2 := by
  let F : (Fin n → ZMod 2) → ℝ :=
    fun w ↦ ∑ y : Fin n → ZMod 2, f2Fourier (f2Deriv y f) (D.mulVec y + w) ^ 2
  have hFz : F z = ∑ x : Fin n → ZMod 2, f2Fourier F x * f2Walsh x z :=
    (f2Fourier_inversion F z).symm
  have hF0 : F 0 = ∑ x : Fin n → ZMod 2, f2Fourier F x := by
    simpa using (f2Fourier_inversion F 0).symm
  have hnonneg : ∀ x : Fin n → ZMod 2, 0 ≤ f2Fourier F x := by
    intro x
    rw [f2Fourier_sum_f2Fourier_sq_mulVec_add]
    exact sq_nonneg _
  have hle : F z ≤ F 0 := by
    rw [hFz, hF0]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hw_le : f2Walsh x z ≤ 1 := by
      rcases f2Sign_eq_one_or_neg_one (dotProduct x z) with h | h
      · rw [f2Walsh_def, h]
      · rw [f2Walsh_def, h]; norm_num
    exact mul_le_of_le_one_right (hnonneg x) hw_le
  simpa [F] using hle

/-- **Orthogonality Vanishing Lemma**: if $\langle x, y \rangle = 1$ in $\mathbb{F}_2$, then
$\widehat{f_y}(x) = 0$. -/
theorem f2Fourier_f2Deriv_eq_zero_of_dotProduct_eq_one {n : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    {x y : Fin n → ZMod 2} (hxy : dotProduct x y = 1) :
    f2Fourier (f2Deriv y f) x = 0 := by
  have hneg : f2Fourier (f2Deriv y f) x = -f2Fourier (f2Deriv y f) x := by
    dsimp [f2Fourier]
    calc (𝔼 z : Fin n → ZMod 2, f2Deriv y f z * f2Walsh x z)
        = 𝔼 z : Fin n → ZMod 2, f2Deriv y f (z + y) * f2Walsh x (z + y) :=
          (Fintype.expect_equiv (Equiv.addRight y) _ _ fun _ ↦ rfl).symm
      _ = 𝔼 z : Fin n → ZMod 2, -(f2Deriv y f z * f2Walsh x z) := by
          refine Finset.expect_congr rfl fun z _ ↦ ?_
          have hzy : z + y + y = z := by rw [add_assoc, f2Vec_add_self, add_zero]
          have hd : f2Deriv y f (z + y) = f2Deriv y f z := by
            dsimp [f2Deriv]; rw [hzy, mul_comm]
          have hw : f2Walsh x (z + y) = -f2Walsh x z := by
            rw [f2Walsh_add_right, f2Walsh_def x y, hxy, f2Sign_one, mul_neg_one]
          rw [hd, hw, mul_neg]
      _ = -(𝔼 z : Fin n → ZMod 2, f2Deriv y f z * f2Walsh x z) := by
          simp [Fintype.expect_eq_sum_div_card]
  linarith

end HypercubeFourier

end PaperLib.QuadraticFourier
