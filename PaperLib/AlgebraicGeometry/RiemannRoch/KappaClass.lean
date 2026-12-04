/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Perm.Basic
public import PaperLib.AlgebraicGeometry.RiemannRoch.ChernCharacter

import Mathlib.Algebra.Algebra.Rat

/-!
# Normalized Chern Characters ($\kappa$-Classes) and Exponentially-Twisted Group Actions

This module defines the algebraic normalized (projective) Chern character
$\kappa(r, c_1, \mathrm{ch}) = \mathrm{ch}_{\le d}(-r^{-1} c_1) \cdot \mathrm{ch}$ and its
graded counterpart on bounded $\mathbb{N}$-graded commutative $\mathbb{Q}$-algebras equipped with
a degree-$0$ augmentation, together with exponentially-twisted group actions
$\rho'_g(x) = \mathrm{ch}_{\le d}(\omega - \rho_g(\omega)) \cdot \rho_g(x)$. All results are
proved under standard Lean axioms.

## Main definitions

* `AlgebraicGeometry.kappaClass`: the unindexed normalized Chern character
  $\kappa_d(r, c_1, \mathrm{ch}) = \mathrm{ch}_{\le d}(-r^{-1} c_1) \cdot \mathrm{ch}$.
* `AlgebraicGeometry.gradedKappaClass`: the graded normalized Chern character on
  $\mathbb{N}$-graded commutative $\mathbb{Q}$-algebras with augmentation `aug`.
* `AlgebraicGeometry.expTwistAction`, `AlgebraicGeometry.expTwistLinearEquiv`: the
  exponentially-twisted group action $\rho'_g(x) = \mathrm{ch}_{\le d}(\omega - \rho_g(\omega))
  \cdot \rho_g(x)$ and its bundled $\mathbb{Q}$-linear automorphism in bounded graded degree.
* `AlgebraicGeometry.twoDimDualCodim`, `AlgebraicGeometry.twoDimDualAug`,
  `AlgebraicGeometry.twoDimDualPermAction`: the two-dimensional square-zero extension model
  $\mathbb{Q} \oplus \mathbb{Q}^2$ with $S_2$-permutation action.

## Main results

* `AlgebraicGeometry.kappaClass_truncChernChar_mul`, `AlgebraicGeometry.kappaClass_smul`:
  twist invariance and nonzero rational scaling homogeneity of `kappaClass`, together with boundary
  and functoriality laws.
* `AlgebraicGeometry.gradedKappaClass_truncChernChar_mul`,
  `AlgebraicGeometry.aug_gradedKappaClass`, `AlgebraicGeometry.decompose_one_gradedKappaClass`,
  `AlgebraicGeometry.gradedKappaClass_idem`, `AlgebraicGeometry.map_gradedKappaClass`:
  augmentation preservation, degree-$1$ vanishing, twist invariance, idempotence, and equivariance
  of `gradedKappaClass`.
* `AlgebraicGeometry.expTwistAction_mul`, `AlgebraicGeometry.expTwistAction_intertwines`,
  `AlgebraicGeometry.gradedKappaClass_expTwistAction`,
  `AlgebraicGeometry.gradedKappaClass_fixed_of_expTwistAction_fixed`: group-action composition,
  intertwining, and fixed-point transfer from $\rho'_g$ to $\rho_g$ via `gradedKappaClass`.
* `AlgebraicGeometry.exists_nonvacuous_expTwistAction_fixed_kappa`: concrete non-vacuity witness
  on `TrivSqZeroExt ℚ (Fin 2 → ℚ)` with $G = S_2$.

## References

* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52, Appendix A,
  Section 4, Springer-Verlag, ISBN 0-387-90244-9, MR463157.
* W. Fulton, *Intersection Theory*, 2nd ed. (1998), Springer-Verlag, Berlin, Chapter 3,
  ISBN 978-3-540-62046-4.

## Tags

Chern character, kappa class, normalized Chern character, graded algebra, exponentially-twisted
group action, Riemann-Roch
-/

public section

namespace AlgebraicGeometry

section UnindexedKappaClass

variable {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

/-- The algebraic normalized Chern character ($\kappa$-class) of truncation degree $d$:
$\kappa_d(r, c_1, \mathrm{ch}) = \mathrm{ch}_{\le d}(-r^{-1} c_1) \cdot \mathrm{ch}$. -/
def kappaClass (d : ℕ) (r : ℚ) (c₁ ch : A) : A :=
  truncChernChar d ((-r⁻¹) • c₁) * ch

/-- Definitional unfolding of `kappaClass`. -/
theorem kappaClass_def (d : ℕ) (r : ℚ) (c₁ ch : A) :
    kappaClass d r c₁ ch = truncChernChar d ((-r⁻¹) • c₁) * ch := by rfl

/-- In truncation degree $0$, `kappaClass 0 r c₁ ch` reduces to `ch`. -/
@[simp, grind =] theorem kappaClass_zero_deg (r : ℚ) (c₁ ch : A) :
    kappaClass 0 r c₁ ch = ch := by
  simp [kappaClass_def]

/-- When $c_1 = 0$, the normalized Chern character reduces to `ch`. -/
@[simp, grind =] theorem kappaClass_zero_c1 (d : ℕ) (r : ℚ) (ch : A) :
    kappaClass d r 0 ch = ch := by
  simp [kappaClass_def]

/-- When $\mathrm{ch} = 0$, the normalized Chern character vanishes. -/
@[simp, grind =] theorem kappaClass_zero_ch (d : ℕ) (r : ℚ) (c₁ : A) :
    kappaClass d r c₁ 0 = 0 := by
  simp [kappaClass_def]

/-- Functoriality of `kappaClass` under $\mathbb{Q}$-algebra homomorphisms. -/
@[simp, grind =] theorem map_kappaClass (φ : A →ₐ[ℚ] B) (d : ℕ) (r : ℚ) (c₁ ch : A) :
    φ (kappaClass d r c₁ ch) = kappaClass d r (φ c₁) (φ ch) := by
  simp [kappaClass_def]

/-- Twist invariance of `kappaClass`: twisting $\mathrm{ch}$ by $\mathrm{ch}_{\le d}(\ell)$ and
shifting $c_1$ by $r \cdot \ell$ leaves $\kappa_d$ unchanged when $r \neq 0$ and mixed monomials
of degree $> d$ in $(c_1, \ell)$ vanish. -/
theorem kappaClass_truncChernChar_mul (d : ℕ) {r : ℚ} (hr : r ≠ 0) {c₁ ℓ ch : A}
    (hℓ : ℓ ^ (d + 1) = 0) (hc₁ : ∀ i j : ℕ, d < i + j → c₁ ^ i * ℓ ^ j = 0) :
    kappaClass d r (c₁ + r • ℓ) (truncChernChar d ℓ * ch) = kappaClass d r c₁ ch := by
  rw [kappaClass_def, kappaClass_def]
  have harg : (-r⁻¹) • (c₁ + r • ℓ) = (-r⁻¹) • c₁ + (-ℓ) := by
    rw [smul_add, smul_smul, neg_mul, inv_mul_cancel₀ hr, neg_one_smul]
  have hmul : ∀ i j : ℕ, d < i + j → ((-r⁻¹) • c₁) ^ i * (-ℓ) ^ j = 0 := by
    intro i j hij
    rw [smul_pow, neg_eq_neg_one_mul ℓ, mul_pow, smul_mul_assoc, mul_left_comm,
      hc₁ i j hij, mul_zero, smul_zero]
  rw [harg, truncChernChar_add_of_mul_pow_eq_zero d hmul, mul_assoc,
    ← mul_assoc _ (truncChernChar d ℓ), truncChernChar_neg_mul_of_pow_eq_zero d hℓ, one_mul]

/-- Homogeneity of `kappaClass` under nonzero rational scaling of $(r, c_1, \mathrm{ch})$. -/
theorem kappaClass_smul (d : ℕ) {q r : ℚ} (hq : q ≠ 0) (c₁ ch : A) :
    kappaClass d (q * r) (q • c₁) (q • ch) = q • kappaClass d r c₁ ch := by
  rw [kappaClass_def, kappaClass_def, smul_smul, mul_smul_comm]
  have hcoeff : -(q * r)⁻¹ * q = -r⁻¹ := by
    rw [mul_inv_rev, neg_mul, mul_assoc, inv_mul_cancel₀ hq, mul_one]
  rw [hcoeff]

end UnindexedKappaClass

section GradedKappaClass

variable {A : Type*} [CommRing A] [Algebra ℚ A]

private lemma pow_mem_of_mem_one_graded {C : ℕ → Submodule ℚ A} [SetLike.GradedMonoid C]
    {x : A} (hx : x ∈ C 1) : ∀ n : ℕ, x ^ n ∈ C n
  | 0 => by simpa using SetLike.GradedOne.one_mem (A := C)
  | n + 1 => by
    rw [pow_succ]
    exact SetLike.GradedMul.mul_mem (pow_mem_of_mem_one_graded hx n) hx

private lemma mul_pow_eq_zero_of_graded_gt_eq_bot {d : ℕ} {C : ℕ → Submodule ℚ A}
    [SetLike.GradedMonoid C] (hbdd : ∀ k > d, C k = ⊥) {x y : A} (hx : x ∈ C 1) (hy : y ∈ C 1)
    {i j : ℕ} (hij : d < i + j) : x ^ i * y ^ j = 0 := by
  have hmem : x ^ i * y ^ j ∈ C (i + j) :=
    SetLike.GradedMul.mul_mem (pow_mem_of_mem_one_graded hx i) (pow_mem_of_mem_one_graded hy j)
  rw [hbdd (i + j) hij, Submodule.mem_bot] at hmem
  exact hmem

private lemma pow_succ_eq_zero_of_graded_gt_eq_bot {d : ℕ} {C : ℕ → Submodule ℚ A}
    [SetLike.GradedMonoid C] (hbdd : ∀ k > d, C k = ⊥) {x : A} (hx : x ∈ C 1) :
    x ^ (d + 1) = 0 := by
  have hmem : x ^ (d + 1) ∈ C (d + 1) := pow_mem_of_mem_one_graded hx (d + 1)
  rw [hbdd (d + 1) (Nat.lt_succ_self d), Submodule.mem_bot] at hmem
  exact hmem

private lemma decompose_coe_sum {ι : Type*} (C : ℕ → Submodule ℚ A) [DirectSum.Decomposition C]
    (s : Finset ι) (f : ι → A) (k : ℕ) :
    (DirectSum.decompose C (∑ i ∈ s, f i) k : A) =
      ∑ i ∈ s, (DirectSum.decompose C (f i) k : A) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, DirectSum.decompose_add, DirectSum.add_apply,
      Submodule.coe_add, ih]

private lemma decompose_coe_of_mem {C : ℕ → Submodule ℚ A} [DirectSum.Decomposition C]
    {i k : ℕ} {x : A} (hx : x ∈ C i) :
    (DirectSum.decompose C x k : A) = if i = k then x else 0 := by
  split_ifs with h
  · subst h
    rw [DirectSum.decompose_of_mem_same C hx]
  · simp [DirectSum.decompose_of_mem_ne C hx h]

private lemma decompose_coe_eq_zero_of_not_mem_support {C : ℕ → Submodule ℚ A}
    [DirectSum.Decomposition C] [∀ i (x : C i), Decidable (x ≠ 0)] {z : A} {k : ℕ}
    (hk : k ∉ (DirectSum.decompose C z).support) :
    (DirectSum.decompose C z k : A) = 0 := by
  have hz : DirectSum.decompose C z k = 0 := by
    simpa [DFinsupp.mem_support_iff] using hk
  rw [hz, Submodule.coe_zero]

private lemma sum_support_ite_eq (C : ℕ → Submodule ℚ A) [DirectSum.Decomposition C]
    [∀ i (x : C i), Decidable (x ≠ 0)] (z : A) (k : ℕ) (f : ℕ → A)
    (hf : (DirectSum.decompose C z k : A) = 0 → f k = 0) :
    ∑ i ∈ (DirectSum.decompose C z).support, (if i = k then f i else 0) = f k := by
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · exact (hf (decompose_coe_eq_zero_of_not_mem_support hk)).symm

private lemma decompose_one_mul_graded {C : ℕ → Submodule ℚ A} [DirectSum.Decomposition C]
    [SetLike.GradedMonoid C] (x y : A) :
    (DirectSum.decompose C (x * y) 1 : A) =
      (DirectSum.decompose C x 0 : A) * (DirectSum.decompose C y 1 : A) +
      (DirectSum.decompose C x 1 : A) * (DirectSum.decompose C y 0 : A) := by
  classical
  have hx : x = ∑ i ∈ (DirectSum.decompose C x).support, (DirectSum.decompose C x i : A) :=
    (DirectSum.sum_support_decompose C x).symm
  have hy : y = ∑ j ∈ (DirectSum.decompose C y).support, (DirectSum.decompose C y j : A) :=
    (DirectSum.sum_support_decompose C y).symm
  conv_lhs => rw [hx, hy, Finset.sum_mul]
  rw [decompose_coe_sum]
  have hinner : ∀ i ∈ (DirectSum.decompose C x).support,
      (DirectSum.decompose C
        ((DirectSum.decompose C x i : A) *
          ∑ j ∈ (DirectSum.decompose C y).support, (DirectSum.decompose C y j : A)) 1 : A) =
      (if i = 0 then (DirectSum.decompose C x 0 : A) * (DirectSum.decompose C y 1 : A) else 0) +
      (if i = 1 then (DirectSum.decompose C x 1 : A) * (DirectSum.decompose C y 0 : A) else 0) := by
    intro i _
    rw [Finset.mul_sum, decompose_coe_sum]
    have hterm : ∀ j ∈ (DirectSum.decompose C y).support,
        (DirectSum.decompose C
          ((DirectSum.decompose C x i : A) * (DirectSum.decompose C y j : A)) 1 : A) =
        if i + j = 1 then (DirectSum.decompose C x i : A) * (DirectSum.decompose C y j : A)
        else 0 := fun j _ ↦ decompose_coe_of_mem
      (SetLike.GradedMul.mul_mem (DirectSum.decompose C x i).2 (DirectSum.decompose C y j).2)
    rw [Finset.sum_congr rfl hterm]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [zero_add, ↓reduceIte, zero_ne_one, add_zero]
      exact sum_support_ite_eq C y 1
        (fun j ↦ (DirectSum.decompose C x 0 : A) * (DirectSum.decompose C y j : A))
        (fun h ↦ by simp [h])
    · by_cases hi1 : i = 1
      · subst hi1
        simp only [hi0, ↓reduceIte, zero_add]
        have hcond : ∀ j : ℕ, (1 + j = 1) ↔ (j = 0) := fun j ↦ by omega
        simp only [hcond]
        exact sum_support_ite_eq C y 0
          (fun j ↦ (DirectSum.decompose C x 1 : A) * (DirectSum.decompose C y j : A))
          (fun h ↦ by simp [h])
      · simp only [hi0, hi1, ↓reduceIte, add_zero]
        exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  have hsum0 := sum_support_ite_eq C x 0
    (fun _ ↦ (DirectSum.decompose C x 0 : A) * (DirectSum.decompose C y 1 : A))
    (fun h ↦ by simp [h])
  have hsum1 := sum_support_ite_eq C x 1
    (fun _ ↦ (DirectSum.decompose C x 1 : A) * (DirectSum.decompose C y 0 : A))
    (fun h ↦ by simp [h])
  rw [hsum0, hsum1]

private lemma decompose_zero_truncChernChar {C : ℕ → Submodule ℚ A} [DirectSum.Decomposition C]
    [SetLike.GradedMonoid C] (d : ℕ) {ℓ : A} (hℓ : ℓ ∈ C 1) :
    (DirectSum.decompose C (truncChernChar d ℓ) 0 : A) = 1 := by
  rw [truncChernChar_def, decompose_coe_sum]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      (DirectSum.decompose C ((1 / (k.factorial : ℚ)) • ℓ ^ k) 0 : A) =
      if k = 0 then (1 / (k.factorial : ℚ)) • ℓ ^ k else 0 := by
    intro k _
    exact decompose_coe_of_mem (Submodule.smul_mem _ _ (pow_mem_of_mem_one_graded hℓ k))
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (Nat.zero_lt_succ d))]
  simp

private lemma decompose_one_truncChernChar_of_one_le {C : ℕ → Submodule ℚ A}
    [DirectSum.Decomposition C] [SetLike.GradedMonoid C] {d : ℕ} (hd : 1 ≤ d) {ℓ : A}
    (hℓ : ℓ ∈ C 1) :
    (DirectSum.decompose C (truncChernChar d ℓ) 1 : A) = ℓ := by
  rw [truncChernChar_def, decompose_coe_sum]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      (DirectSum.decompose C ((1 / (k.factorial : ℚ)) • ℓ ^ k) 1 : A) =
      if k = 1 then (1 / (k.factorial : ℚ)) • ℓ ^ k else 0 := by
    intro k _
    exact decompose_coe_of_mem (Submodule.smul_mem _ _ (pow_mem_of_mem_one_graded hℓ k))
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))]
  simp

private lemma decompose_map_of_mem_graded {C : ℕ → Submodule ℚ A} [DirectSum.Decomposition C]
    (φ : A →ₐ[ℚ] A) (hC : ∀ k x, x ∈ C k → φ x ∈ C k) (x : A) (k : ℕ) :
    (DirectSum.decompose C (φ x) k : A) = φ (DirectSum.decompose C x k : A) := by
  classical
  have hx : x = ∑ i ∈ (DirectSum.decompose C x).support, (DirectSum.decompose C x i : A) :=
    (DirectSum.sum_support_decompose C x).symm
  conv_lhs => rw [hx, map_sum]
  rw [decompose_coe_sum]
  have hterm : ∀ i ∈ (DirectSum.decompose C x).support,
      (DirectSum.decompose C (φ (DirectSum.decompose C x i : A)) k : A) =
      if i = k then φ (DirectSum.decompose C x i : A) else 0 := by
    intro i _
    exact decompose_coe_of_mem (hC i _ (DirectSum.decompose C x i).2)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · have hxk : DirectSum.decompose C x k = 0 := by
      simpa [DFinsupp.mem_support_iff] using hk
    rw [hxk, Submodule.coe_zero, map_zero]

/-- The graded normalized Chern character ($\kappa$-class) in an $\mathbb{N}$-graded commutative
$\mathbb{Q}$-algebra with augmentation `aug`:
$\kappa_d(\mathrm{ch}) = \mathrm{ch}_{\le d}(-\mathrm{aug}(\mathrm{ch})^{-1} \mathrm{ch}_1)
\cdot \mathrm{ch}$. -/
def gradedKappaClass (d : ℕ) (C : ℕ → Submodule ℚ A) [DirectSum.Decomposition C]
    (aug : A →ₐ[ℚ] ℚ) (ch : A) : A :=
  kappaClass d (aug ch) (DirectSum.decompose C ch 1 : A) ch

/-- Definitional unfolding of `gradedKappaClass`. -/
theorem gradedKappaClass_def (d : ℕ) (C : ℕ → Submodule ℚ A) [DirectSum.Decomposition C]
    (aug : A →ₐ[ℚ] ℚ) (ch : A) :
    gradedKappaClass d C aug ch =
      kappaClass d (aug ch) (DirectSum.decompose C ch 1 : A) ch := by rfl

/-- Any homogeneous element of positive degree $k \ge 1$ has vanishing augmentation. -/
theorem aug_eq_zero_of_mem_pos {C : ℕ → Submodule ℚ A} [DirectSum.Decomposition C]
    {aug : A →ₐ[ℚ] ℚ} (h0 : ∀ x, (DirectSum.decompose C x 0 : A) = algebraMap ℚ A (aug x))
    {k : ℕ} (hk : 1 ≤ k) {x : A} (hx : x ∈ C k) :
    aug x = 0 := by
  have hdec : (DirectSum.decompose C x 0 : A) = 0 := by
    rw [DirectSum.decompose_of_mem_ne C hx (by omega)]
  have halg : algebraMap ℚ A (aug x) = 0 := (h0 x).symm.trans hdec
  have := congrArg aug halg
  simpa [AlgHom.commutes] using this

/-- The augmentation of $\mathrm{ch}_{\le d}(\ell)$ for any degree-$1$ element $\ell \in C^1$
equals $1$. -/
theorem aug_truncChernChar_of_mem_one {C : ℕ → Submodule ℚ A} [DirectSum.Decomposition C]
    {aug : A →ₐ[ℚ] ℚ} (h0 : ∀ x, (DirectSum.decompose C x 0 : A) = algebraMap ℚ A (aug x))
    (d : ℕ) {ℓ : A} (hℓ : ℓ ∈ C 1) :
    aug (truncChernChar d ℓ) = 1 := by
  rw [map_truncChernChar, aug_eq_zero_of_mem_pos h0 le_rfl hℓ, truncChernChar_at_zero]

/-- Degree-$1$ component of an exponentially-twisted class $\mathrm{ch}_{\le d}(\ell) \cdot
\mathrm{ch}$ in a bounded $\mathbb{N}$-graded commutative $\mathbb{Q}$-algebra. -/
theorem decompose_one_truncChernChar_mul {d : ℕ} {C : ℕ → Submodule ℚ A}
    [DirectSum.Decomposition C] [SetLike.GradedMonoid C] {aug : A →ₐ[ℚ] ℚ}
    (h0 : ∀ x, (DirectSum.decompose C x 0 : A) = algebraMap ℚ A (aug x))
    (hbdd : ∀ k > d, C k = ⊥) {ℓ : A} (hℓ : ℓ ∈ C 1) (ch : A) :
    (DirectSum.decompose C (truncChernChar d ℓ * ch) 1 : A) =
      (DirectSum.decompose C ch 1 : A) + aug ch • ℓ := by
  rcases d with _ | d
  · have hℓ0 : ℓ = 0 := by
      rw [hbdd 1 Nat.zero_lt_one, Submodule.mem_bot] at hℓ
      exact hℓ
    simp [hℓ0]
  · rw [decompose_one_mul_graded, decompose_zero_truncChernChar (d + 1) hℓ,
      decompose_one_truncChernChar_of_one_le (Nat.succ_le_succ (Nat.zero_le d)) hℓ,
      h0 ch, one_mul, mul_comm ℓ, Algebra.smul_def]

/-- Twist invariance of `gradedKappaClass`: multiplying $\mathrm{ch}$ by
$\mathrm{ch}_{\le d}(\ell)$ for any $\ell \in C^1$ leaves `gradedKappaClass d C aug ch`
unchanged whenever $\mathrm{aug}(\mathrm{ch}) \neq 0$. -/
theorem gradedKappaClass_truncChernChar_mul {d : ℕ} {C : ℕ → Submodule ℚ A}
    [DirectSum.Decomposition C] [SetLike.GradedMonoid C] {aug : A →ₐ[ℚ] ℚ}
    (h0 : ∀ x, (DirectSum.decompose C x 0 : A) = algebraMap ℚ A (aug x))
    (hbdd : ∀ k > d, C k = ⊥) {ℓ ch : A} (hℓ : ℓ ∈ C 1) (hch : aug ch ≠ 0) :
    gradedKappaClass d C aug (truncChernChar d ℓ * ch) = gradedKappaClass d C aug ch := by
  rw [gradedKappaClass_def, gradedKappaClass_def, map_mul,
    aug_truncChernChar_of_mem_one h0 d hℓ, one_mul,
    decompose_one_truncChernChar_mul h0 hbdd hℓ ch]
  exact kappaClass_truncChernChar_mul d hch
    (pow_succ_eq_zero_of_graded_gt_eq_bot hbdd hℓ)
    (fun i j hij ↦ mul_pow_eq_zero_of_graded_gt_eq_bot hbdd
      (DirectSum.decompose C ch 1).2 hℓ hij)

/-- The graded $\kappa$-class preserves the augmentation:
$\mathrm{aug}(\kappa_d(\mathrm{ch})) = \mathrm{aug}(\mathrm{ch})$. -/
theorem aug_gradedKappaClass {d : ℕ} {C : ℕ → Submodule ℚ A} [DirectSum.Decomposition C]
    {aug : A →ₐ[ℚ] ℚ} (h0 : ∀ x, (DirectSum.decompose C x 0 : A) = algebraMap ℚ A (aug x))
    (ch : A) :
    aug (gradedKappaClass d C aug ch) = aug ch := by
  rw [gradedKappaClass_def, kappaClass_def, map_mul,
    aug_truncChernChar_of_mem_one h0 d (Submodule.smul_mem _ _ (DirectSum.decompose C ch 1).2),
    one_mul]

/-- The degree-$1$ component of `gradedKappaClass d C aug ch` vanishes whenever
$\mathrm{aug}(\mathrm{ch}) \neq 0$. -/
theorem decompose_one_gradedKappaClass {d : ℕ} {C : ℕ → Submodule ℚ A}
    [DirectSum.Decomposition C] [SetLike.GradedMonoid C] {aug : A →ₐ[ℚ] ℚ}
    (h0 : ∀ x, (DirectSum.decompose C x 0 : A) = algebraMap ℚ A (aug x))
    (hbdd : ∀ k > d, C k = ⊥) {ch : A} (hch : aug ch ≠ 0) :
    (DirectSum.decompose C (gradedKappaClass d C aug ch) 1 : A) = 0 := by
  rw [gradedKappaClass_def, kappaClass_def,
    decompose_one_truncChernChar_mul h0 hbdd
      (Submodule.smul_mem _ _ (DirectSum.decompose C ch 1).2) ch,
    smul_smul, mul_neg, mul_inv_cancel₀ hch, neg_one_smul, add_neg_cancel]

/-- Idempotence of `gradedKappaClass` on classes with nonzero augmentation. -/
theorem gradedKappaClass_idem {d : ℕ} {C : ℕ → Submodule ℚ A}
    [DirectSum.Decomposition C] [SetLike.GradedMonoid C] {aug : A →ₐ[ℚ] ℚ}
    (h0 : ∀ x, (DirectSum.decompose C x 0 : A) = algebraMap ℚ A (aug x))
    (hbdd : ∀ k > d, C k = ⊥) {ch : A} (hch : aug ch ≠ 0) :
    gradedKappaClass d C aug (gradedKappaClass d C aug ch) = gradedKappaClass d C aug ch := by
  rw [gradedKappaClass_def, decompose_one_gradedKappaClass h0 hbdd hch, kappaClass_zero_c1]

/-- Equivariance of `gradedKappaClass` under grading- and augmentation-preserving
$\mathbb{Q}$-algebra endomorphisms. -/
theorem map_gradedKappaClass {C : ℕ → Submodule ℚ A} [DirectSum.Decomposition C]
    {aug : A →ₐ[ℚ] ℚ} (φ : A →ₐ[ℚ] A) (hC : ∀ k x, x ∈ C k → φ x ∈ C k)
    (haug : ∀ x, aug (φ x) = aug x) (d : ℕ) (ch : A) :
    φ (gradedKappaClass d C aug ch) = gradedKappaClass d C aug (φ ch) := by
  rw [gradedKappaClass_def, gradedKappaClass_def, map_kappaClass, haug ch,
    decompose_map_of_mem_graded φ hC ch 1]

end GradedKappaClass

section ExpTwistAction

variable {G A : Type*} [Group G] [CommRing A] [Algebra ℚ A]

/-- Exponentially-twisted action of a group $G$ on a commutative $\mathbb{Q}$-algebra $A$:
$\rho'_g(x) = \mathrm{ch}_{\le d}(\omega - \rho_g(\omega)) \cdot \rho_g(x)$. -/
def expTwistAction (d : ℕ) (ρ : G →* (A ≃ₐ[ℚ] A)) (ω : A) (g : G) (x : A) : A :=
  truncChernChar d (ω - ρ g ω) * ρ g x

/-- Definitional unfolding of `expTwistAction`. -/
theorem expTwistAction_def (d : ℕ) (ρ : G →* (A ≃ₐ[ℚ] A)) (ω : A) (g : G) (x : A) :
    expTwistAction d ρ ω g x = truncChernChar d (ω - ρ g ω) * ρ g x := by rfl

/-- The identity element acts trivially under `expTwistAction`. -/
@[simp, grind =] theorem expTwistAction_one (d : ℕ) (ρ : G →* (A ≃ₐ[ℚ] A)) (ω x : A) :
    expTwistAction d ρ ω 1 x = x := by
  simp [expTwistAction_def]

/-- `expTwistAction` fixes $0$. -/
@[simp, grind =] theorem expTwistAction_zero (d : ℕ) (ρ : G →* (A ≃ₐ[ℚ] A)) (ω : A) (g : G) :
    expTwistAction d ρ ω g 0 = 0 := by
  simp [expTwistAction_def]

/-- Additivity of `expTwistAction d ρ ω g`. -/
theorem expTwistAction_add (d : ℕ) (ρ : G →* (A ≃ₐ[ℚ] A)) (ω : A) (g : G) (x y : A) :
    expTwistAction d ρ ω g (x + y) =
      expTwistAction d ρ ω g x + expTwistAction d ρ ω g y := by
  simp [expTwistAction_def, mul_add]

/-- $\mathbb{Q}$-linearity (scalar homogeneity) of `expTwistAction d ρ ω g`. -/
theorem expTwistAction_smul (d : ℕ) (ρ : G →* (A ≃ₐ[ℚ] A)) (ω : A) (g : G) (q : ℚ) (x : A) :
    expTwistAction d ρ ω g (q • x) = q • expTwistAction d ρ ω g x := by
  simp [expTwistAction_def]

/-- Group-action composition law for `expTwistAction` in a bounded graded commutative
$\mathbb{Q}$-algebra when $\omega$ and its $G$-orbit lie in $C^1$. -/
theorem expTwistAction_mul {d : ℕ} {C : ℕ → Submodule ℚ A} [SetLike.GradedMonoid C]
    (hbdd : ∀ k > d, C k = ⊥) {ρ : G →* (A ≃ₐ[ℚ] A)} {ω : A} (hω : ω ∈ C 1)
    (hρω : ∀ g : G, ρ g ω ∈ C 1) (g h : G) (x : A) :
    expTwistAction d ρ ω g (expTwistAction d ρ ω h x) =
      expTwistAction d ρ ω (g * h) x := by
  rw [expTwistAction_def, expTwistAction_def, expTwistAction_def, map_mul]
  have hmap : ρ g (truncChernChar d (ω - ρ h ω)) = truncChernChar d (ρ g ω - ρ (g * h) ω) := by
    rw [← AlgEquiv.coe_toAlgHom (ρ g), map_truncChernChar, AlgEquiv.coe_toAlgHom, map_sub]
    simp [map_mul]
  have h1 : ω - ρ g ω ∈ C 1 := sub_mem hω (hρω g)
  have h2 : ρ g ω - ρ (g * h) ω ∈ C 1 := sub_mem (hρω g) (hρω (g * h))
  rw [hmap, ← mul_assoc,
    ← truncChernChar_add_of_mul_pow_eq_zero d
      (fun i j hij ↦ mul_pow_eq_zero_of_graded_gt_eq_bot hbdd h1 h2 hij),
    sub_add_sub_cancel]
  simp [map_mul]

/-- The exponentially-twisted action of $g \in G$ bundled as a $\mathbb{Q}$-linear automorphism
`A ≃ₗ[ℚ] A`. -/
def expTwistLinearEquiv {d : ℕ} {C : ℕ → Submodule ℚ A} [SetLike.GradedMonoid C]
    (hbdd : ∀ k > d, C k = ⊥) (ρ : G →* (A ≃ₐ[ℚ] A)) {ω : A} (hω : ω ∈ C 1)
    (hρω : ∀ k : G, ρ k ω ∈ C 1) (g : G) : A ≃ₗ[ℚ] A where
  toFun := expTwistAction d ρ ω g
  invFun := expTwistAction d ρ ω g⁻¹
  map_add' := expTwistAction_add d ρ ω g
  map_smul' := expTwistAction_smul d ρ ω g
  left_inv x := by rw [expTwistAction_mul hbdd hω hρω g⁻¹ g x, inv_mul_cancel, expTwistAction_one]
  right_inv x := by rw [expTwistAction_mul hbdd hω hρω g g⁻¹ x, mul_inv_cancel, expTwistAction_one]

/-- Definitional unfolding of `expTwistLinearEquiv` as a function. -/
theorem expTwistLinearEquiv_def {d : ℕ} {C : ℕ → Submodule ℚ A} [SetLike.GradedMonoid C]
    (hbdd : ∀ k > d, C k = ⊥) (ρ : G →* (A ≃ₐ[ℚ] A)) {ω : A} (hω : ω ∈ C 1)
    (hρω : ∀ k : G, ρ k ω ∈ C 1) (g : G) :
    (expTwistLinearEquiv hbdd ρ hω hρω g : A → A) = expTwistAction d ρ ω g := by rfl

/-- Evaluation of `expTwistLinearEquiv`. -/
@[simp, grind =] theorem expTwistLinearEquiv_apply {d : ℕ} {C : ℕ → Submodule ℚ A}
    [SetLike.GradedMonoid C] (hbdd : ∀ k > d, C k = ⊥) (ρ : G →* (A ≃ₐ[ℚ] A)) {ω : A}
    (hω : ω ∈ C 1) (hρω : ∀ k : G, ρ k ω ∈ C 1) (g : G) (x : A) :
    expTwistLinearEquiv hbdd ρ hω hρω g x = expTwistAction d ρ ω g x := by rfl

/-- Evaluation of the inverse of `expTwistLinearEquiv`. -/
@[simp, grind =] theorem expTwistLinearEquiv_symm_apply {d : ℕ} {C : ℕ → Submodule ℚ A}
    [SetLike.GradedMonoid C] (hbdd : ∀ k > d, C k = ⊥) (ρ : G →* (A ≃ₐ[ℚ] A)) {ω : A}
    (hω : ω ∈ C 1) (hρω : ∀ k : G, ρ k ω ∈ C 1) (g : G) (x : A) :
    (expTwistLinearEquiv hbdd ρ hω hρω g).symm x = expTwistAction d ρ ω g⁻¹ x := by rfl

/-- Intertwining identity: multiplication by $\mathrm{ch}_{\le d}(-\omega)$ intertwines the
exponentially-twisted action $\rho'_g$ with the untwisted action $\rho_g$. -/
theorem expTwistAction_intertwines {d : ℕ} {C : ℕ → Submodule ℚ A} [SetLike.GradedMonoid C]
    (hbdd : ∀ k > d, C k = ⊥) {ρ : G →* (A ≃ₐ[ℚ] A)} {ω : A} (hω : ω ∈ C 1) {g : G}
    (hρω : ρ g ω ∈ C 1) (x : A) :
    truncChernChar d (-ω) * expTwistAction d ρ ω g x =
      ρ g (truncChernChar d (-ω) * x) := by
  rw [expTwistAction_def, ← mul_assoc]
  have hneg : -ω ∈ C 1 := neg_mem hω
  have hsub : ω - ρ g ω ∈ C 1 := sub_mem hω hρω
  rw [← truncChernChar_add_of_mul_pow_eq_zero d
      (fun i j hij ↦ mul_pow_eq_zero_of_graded_gt_eq_bot hbdd hneg hsub hij),
    sub_eq_add_neg, neg_add_cancel_left, ← AlgEquiv.coe_toAlgHom (ρ g), ← map_neg,
    ← map_truncChernChar, ← map_mul, AlgEquiv.coe_toAlgHom]

/-- The graded $\kappa$-class intertwines the exponentially-twisted action $\rho'_g$ with the
untwisted action $\rho_g$ on classes of nonzero augmentation. -/
theorem gradedKappaClass_expTwistAction {d : ℕ} {C : ℕ → Submodule ℚ A}
    [DirectSum.Decomposition C] [SetLike.GradedMonoid C] {aug : A →ₐ[ℚ] ℚ}
    (h0 : ∀ x, (DirectSum.decompose C x 0 : A) = algebraMap ℚ A (aug x))
    (hbdd : ∀ k > d, C k = ⊥) {ρ : G →* (A ≃ₐ[ℚ] A)} {g : G}
    (hC : ∀ k x, x ∈ C k → ρ g x ∈ C k) (haug : ∀ x, aug (ρ g x) = aug x)
    {ω ch : A} (hω : ω ∈ C 1) (hch : aug ch ≠ 0) :
    gradedKappaClass d C aug (expTwistAction d ρ ω g ch) =
      ρ g (gradedKappaClass d C aug ch) := by
  rw [expTwistAction_def,
    gradedKappaClass_truncChernChar_mul h0 hbdd (sub_mem hω (hC 1 ω hω)) (by rwa [haug ch]),
    ← AlgEquiv.coe_toAlgHom (ρ g), ← map_gradedKappaClass (ρ g : A →ₐ[ℚ] A) hC haug d ch,
    AlgEquiv.coe_toAlgHom]

/-- Fixed-point transfer: if $\mathrm{ch}$ is fixed by the exponentially-twisted action
$\rho'_g$ and has nonzero augmentation, then its graded $\kappa$-class is fixed by the
untwisted action $\rho_g$. -/
theorem gradedKappaClass_fixed_of_expTwistAction_fixed {d : ℕ} {C : ℕ → Submodule ℚ A}
    [DirectSum.Decomposition C] [SetLike.GradedMonoid C] {aug : A →ₐ[ℚ] ℚ}
    (h0 : ∀ x, (DirectSum.decompose C x 0 : A) = algebraMap ℚ A (aug x))
    (hbdd : ∀ k > d, C k = ⊥) {ρ : G →* (A ≃ₐ[ℚ] A)} {g : G}
    (hC : ∀ k x, x ∈ C k → ρ g x ∈ C k) (haug : ∀ x, aug (ρ g x) = aug x)
    {ω ch : A} (hω : ω ∈ C 1) (hfix : expTwistAction d ρ ω g ch = ch) (hch : aug ch ≠ 0) :
    ρ g (gradedKappaClass d C aug ch) = gradedKappaClass d C aug ch := by
  rw [← gradedKappaClass_expTwistAction h0 hbdd hC haug hω hch, hfix]

end ExpTwistAction

section NonVacuityWitness

/-- Codimension submodules on the two-dimensional square-zero extension
$\mathbb{Q} \oplus \mathbb{Q}^2$: $C^0 = \mathrm{inl}(\mathbb{Q})$,
$C^1 = \mathrm{inr}(\mathbb{Q}^2)$, and $C^k = \bot$ for $k \ge 2$. -/
def twoDimDualCodim : ℕ → Submodule ℚ (TrivSqZeroExt ℚ (Fin 2 → ℚ))
  | 0 => LinearMap.range (LinearMap.toSpanSingleton ℚ (TrivSqZeroExt ℚ (Fin 2 → ℚ)) 1)
  | 1 => LinearMap.range (TrivSqZeroExt.inrHom ℚ (Fin 2 → ℚ))
  | _ + 2 => ⊥

/-- Codimension-$0$ submodule of `twoDimDualCodim`. -/
@[simp, grind =] theorem twoDimDualCodim_zero :
    twoDimDualCodim 0 =
      LinearMap.range
        (LinearMap.toSpanSingleton ℚ (TrivSqZeroExt ℚ (Fin 2 → ℚ)) 1) := by rfl

/-- Codimension-$1$ submodule of `twoDimDualCodim`. -/
@[simp, grind =] theorem twoDimDualCodim_one :
    twoDimDualCodim 1 = LinearMap.range (TrivSqZeroExt.inrHom ℚ (Fin 2 → ℚ)) := by rfl

/-- Vanishing of `twoDimDualCodim` in all codimensions $k > 1$. -/
theorem twoDimDualCodim_eq_bot_of_one_lt {k : ℕ} (hk : 1 < k) :
    twoDimDualCodim k = ⊥ := by
  rcases k with _ | _ | m
  · omega
  · omega
  · rfl

/-- Graded monoid structure on `twoDimDualCodim`. -/
instance instGradedMonoidTwoDimDualCodim : SetLike.GradedMonoid twoDimDualCodim where
  one_mem := by
    rw [twoDimDualCodim_zero]
    exact ⟨1, by simp⟩
  mul_mem i j x y hx hy := by
    match i, j with
    | 0, 0 =>
      rw [twoDimDualCodim_zero] at hx hy ⊢
      rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨b, rfl⟩
      exact ⟨a * b, by ext <;> simp [mul_comm]⟩
    | 0, 1 =>
      rw [twoDimDualCodim_zero] at hx
      rw [twoDimDualCodim_one] at hy ⊢
      rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨v, rfl⟩
      refine ⟨a • v, ?_⟩
      ext <;> simp
    | 1, 0 =>
      rw [twoDimDualCodim_one] at hx ⊢
      rw [twoDimDualCodim_zero] at hy
      rcases hx with ⟨v, rfl⟩
      rcases hy with ⟨a, rfl⟩
      refine ⟨a • v, ?_⟩
      ext <;> simp [mul_comm]
    | 1, 1 =>
      rw [twoDimDualCodim_one] at hx hy
      rcases hx with ⟨u, rfl⟩
      rcases hy with ⟨v, rfl⟩
      rw [twoDimDualCodim_eq_bot_of_one_lt (by decide), Submodule.mem_bot]
      exact TrivSqZeroExt.inr_mul_inr ℚ u v
    | i + 2, _ =>
      rw [twoDimDualCodim_eq_bot_of_one_lt (by omega), Submodule.mem_bot] at hx
      rw [hx, zero_mul]
      exact zero_mem _
    | _, j + 2 =>
      rw [twoDimDualCodim_eq_bot_of_one_lt (by omega), Submodule.mem_bot] at hy
      rw [hy, mul_zero]
      exact zero_mem _

private lemma mem_twoDimDualCodim_zero (q : ℚ) :
    q • (1 : TrivSqZeroExt ℚ (Fin 2 → ℚ)) ∈ twoDimDualCodim 0 := by
  rw [twoDimDualCodim_zero]
  exact ⟨q, by simp⟩

private lemma mem_twoDimDualCodim_one (v : Fin 2 → ℚ) :
    (TrivSqZeroExt.inr v : TrivSqZeroExt ℚ (Fin 2 → ℚ)) ∈ twoDimDualCodim 1 := by
  rw [twoDimDualCodim_one]
  exact ⟨v, rfl⟩

private lemma twoDimDual_dec_add (u v : TrivSqZeroExt ℚ (Fin 2 → ℚ)) :
    (DirectSum.of (fun i ↦ twoDimDualCodim i) 0
        ⟨(u + v).fst • 1, mem_twoDimDualCodim_zero (u + v).fst⟩ +
      DirectSum.of (fun i ↦ twoDimDualCodim i) 1
        ⟨TrivSqZeroExt.inr (u + v).snd, mem_twoDimDualCodim_one (u + v).snd⟩) =
    (DirectSum.of (fun i ↦ twoDimDualCodim i) 0
        ⟨u.fst • 1, mem_twoDimDualCodim_zero u.fst⟩ +
      DirectSum.of (fun i ↦ twoDimDualCodim i) 1
        ⟨TrivSqZeroExt.inr u.snd, mem_twoDimDualCodim_one u.snd⟩) +
    (DirectSum.of (fun i ↦ twoDimDualCodim i) 0
        ⟨v.fst • 1, mem_twoDimDualCodim_zero v.fst⟩ +
      DirectSum.of (fun i ↦ twoDimDualCodim i) 1
        ⟨TrivSqZeroExt.inr v.snd, mem_twoDimDualCodim_one v.snd⟩) := by
  have h0 : DirectSum.of (fun i ↦ twoDimDualCodim i) 0
        ⟨(u + v).fst • 1, mem_twoDimDualCodim_zero (u + v).fst⟩ =
      DirectSum.of (fun i ↦ twoDimDualCodim i) 0 ⟨u.fst • 1, mem_twoDimDualCodim_zero u.fst⟩ +
        DirectSum.of (fun i ↦ twoDimDualCodim i) 0
          ⟨v.fst • 1, mem_twoDimDualCodim_zero v.fst⟩ := by
    rw [← map_add (DirectSum.of (fun i ↦ twoDimDualCodim i) 0)]
    congr 1; ext1; simp [add_smul]
  have h1 : DirectSum.of (fun i ↦ twoDimDualCodim i) 1
        ⟨TrivSqZeroExt.inr (u + v).snd, mem_twoDimDualCodim_one (u + v).snd⟩ =
      DirectSum.of (fun i ↦ twoDimDualCodim i) 1
          ⟨TrivSqZeroExt.inr u.snd, mem_twoDimDualCodim_one u.snd⟩ +
        DirectSum.of (fun i ↦ twoDimDualCodim i) 1
          ⟨TrivSqZeroExt.inr v.snd, mem_twoDimDualCodim_one v.snd⟩ := by
    rw [← map_add (DirectSum.of (fun i ↦ twoDimDualCodim i) 1)]
    congr 1; ext1; simp
  rw [h0, h1, add_add_add_comm]

/-- Direct-sum grading decomposition of `TrivSqZeroExt ℚ (Fin 2 → ℚ)` into `twoDimDualCodim`. -/
instance instDecompositionTwoDimDualCodim : DirectSum.Decomposition twoDimDualCodim where
  decompose' x :=
    DirectSum.of (fun i ↦ twoDimDualCodim i) 0
        ⟨x.fst • 1, by rw [twoDimDualCodim_zero]; exact ⟨x.fst, by simp⟩⟩ +
      DirectSum.of (fun i ↦ twoDimDualCodim i) 1
        ⟨TrivSqZeroExt.inr x.snd, by rw [twoDimDualCodim_one]; exact ⟨x.snd, rfl⟩⟩
  left_inv x := by
    simp only [map_add, DirectSum.coeAddMonoidHom_of]
    ext <;> simp
  right_inv d := by
    let dec : TrivSqZeroExt ℚ (Fin 2 → ℚ) → DirectSum ℕ (fun i ↦ twoDimDualCodim i) := fun x ↦
      DirectSum.of (fun i ↦ twoDimDualCodim i) 0 ⟨x.fst • 1, mem_twoDimDualCodim_zero x.fst⟩ +
        DirectSum.of (fun i ↦ twoDimDualCodim i) 1
          ⟨TrivSqZeroExt.inr x.snd, mem_twoDimDualCodim_one x.snd⟩
    change dec ((DirectSum.coeAddMonoidHom twoDimDualCodim) d) = d
    induction d using DirectSum.induction_on with
    | zero =>
      simp only [dec, map_zero, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero,
        zero_smul, TrivSqZeroExt.inr_zero]
      change DirectSum.of (fun i ↦ twoDimDualCodim i) 0 0 +
        DirectSum.of (fun i ↦ twoDimDualCodim i) 1 0 = 0
      simp
    | of i x =>
      simp only [DirectSum.coeAddMonoidHom_of]
      match i with
      | 0 =>
        rcases x with ⟨y, hy⟩
        rw [twoDimDualCodim_zero] at hy
        rcases hy with ⟨q, rfl⟩
        simp only [dec, LinearMap.toSpanSingleton_apply, TrivSqZeroExt.fst_smul,
          TrivSqZeroExt.fst_one, smul_eq_mul, mul_one, TrivSqZeroExt.snd_smul,
          TrivSqZeroExt.snd_one, smul_zero, TrivSqZeroExt.inr_zero]
        change DirectSum.of (fun i ↦ twoDimDualCodim i) 0 ⟨q • 1, mem_twoDimDualCodim_zero q⟩ +
          DirectSum.of (fun i ↦ twoDimDualCodim i) 1 0 = _
        simp
      | 1 =>
        rcases x with ⟨y, hy⟩
        rw [twoDimDualCodim_one] at hy
        rcases hy with ⟨v, rfl⟩
        simp only [dec, TrivSqZeroExt.inrHom_apply, TrivSqZeroExt.fst_inr,
          TrivSqZeroExt.snd_inr, zero_smul]
        change DirectSum.of (fun i ↦ twoDimDualCodim i) 0 0 +
          DirectSum.of (fun i ↦ twoDimDualCodim i) 1
            ⟨TrivSqZeroExt.inr v, mem_twoDimDualCodim_one v⟩ = _
        simp
      | i + 2 =>
        rcases x with ⟨y, hy⟩
        rw [twoDimDualCodim_eq_bot_of_one_lt (by omega), Submodule.mem_bot] at hy
        subst hy
        simp only [dec, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero,
          zero_smul, TrivSqZeroExt.inr_zero]
        change DirectSum.of (fun i ↦ twoDimDualCodim i) 0 0 +
          DirectSum.of (fun i ↦ twoDimDualCodim i) 1 0 =
          DirectSum.of (fun i ↦ twoDimDualCodim i) (i + 2) 0
        simp
    | add a b iha ihb =>
      rw [map_add]
      dsimp only [dec] at iha ihb ⊢
      rw [twoDimDual_dec_add, iha, ihb]

private lemma decompose_twoDimDualCodim_eq (x : TrivSqZeroExt ℚ (Fin 2 → ℚ)) :
    DirectSum.decompose twoDimDualCodim x =
      DirectSum.of (fun i ↦ twoDimDualCodim i) 0 ⟨x.fst • 1, mem_twoDimDualCodim_zero x.fst⟩ +
        DirectSum.of (fun i ↦ twoDimDualCodim i) 1
          ⟨TrivSqZeroExt.inr x.snd, mem_twoDimDualCodim_one x.snd⟩ := rfl

/-- Canonical augmentation `TrivSqZeroExt ℚ (Fin 2 → ℚ) →ₐ[ℚ] ℚ` projecting to degree $0$. -/
def twoDimDualAug : TrivSqZeroExt ℚ (Fin 2 → ℚ) →ₐ[ℚ] ℚ :=
  TrivSqZeroExt.fstHom ℚ ℚ (Fin 2 → ℚ)

/-- Definitional unfolding of `twoDimDualAug`. -/
theorem twoDimDualAug_def :
    twoDimDualAug = TrivSqZeroExt.fstHom ℚ ℚ (Fin 2 → ℚ) := by rfl

/-- Evaluation of `twoDimDualAug` on an element of `TrivSqZeroExt ℚ (Fin 2 → ℚ)`. -/
@[simp, grind =] theorem twoDimDualAug_apply (x : TrivSqZeroExt ℚ (Fin 2 → ℚ)) :
    twoDimDualAug x = x.fst := by rfl

/-- The degree-$0$ component of `twoDimDualCodim` equals the image of `twoDimDualAug`. -/
theorem decompose_zero_twoDimDual (x : TrivSqZeroExt ℚ (Fin 2 → ℚ)) :
    (DirectSum.decompose twoDimDualCodim x 0 : TrivSqZeroExt ℚ (Fin 2 → ℚ)) =
      algebraMap ℚ (TrivSqZeroExt ℚ (Fin 2 → ℚ)) (twoDimDualAug x) := by
  rw [decompose_twoDimDualCodim_eq]
  simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne, Algebra.algebraMap_eq_smul_one]

/-- Coordinate-permutation action of `Equiv.Perm (Fin 2)` on `TrivSqZeroExt ℚ (Fin 2 → ℚ)`. -/
def twoDimDualPermAction :
    Equiv.Perm (Fin 2) →* (TrivSqZeroExt ℚ (Fin 2 → ℚ) ≃ₐ[ℚ] TrivSqZeroExt ℚ (Fin 2 → ℚ)) where
  toFun σ :=
    { toFun := fun x ↦ TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (x.snd ∘ ⇑σ⁻¹)
      invFun := fun x ↦ TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (x.snd ∘ ⇑σ)
      left_inv := fun x ↦ by ext <;> simp
      right_inv := fun x ↦ by ext <;> simp
      map_mul' := fun x y ↦ by ext <;> simp [Function.comp]
      map_add' := fun x y ↦ by ext <;> simp
      commutes' := fun q ↦ by ext <;> simp [Algebra.algebraMap_eq_smul_one] }
  map_one' := by
    ext x <;> simp
  map_mul' σ τ := by
    ext x
    · simp
    · simp [Function.comp, mul_inv_rev]

/-- Definitional unfolding of `twoDimDualPermAction` on a permutation and an element. -/
theorem twoDimDualPermAction_def (σ : Equiv.Perm (Fin 2)) (x : TrivSqZeroExt ℚ (Fin 2 → ℚ)) :
    twoDimDualPermAction σ x =
      TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (x.snd ∘ ⇑σ⁻¹) := by rfl

/-- Coordinate projection of `twoDimDualPermAction`. -/
@[simp, grind =] theorem twoDimDualPermAction_fst (σ : Equiv.Perm (Fin 2))
    (x : TrivSqZeroExt ℚ (Fin 2 → ℚ)) :
    (twoDimDualPermAction σ x).fst = x.fst := by
  simp [twoDimDualPermAction_def]

/-- Degree-$1$ coordinate projection of `twoDimDualPermAction`. -/
@[simp, grind =] theorem twoDimDualPermAction_snd (σ : Equiv.Perm (Fin 2))
    (x : TrivSqZeroExt ℚ (Fin 2 → ℚ)) :
    (twoDimDualPermAction σ x).snd = x.snd ∘ ⇑σ⁻¹ := by
  simp [twoDimDualPermAction_def]

/-- The permutation action `twoDimDualPermAction` preserves every graded piece of
`twoDimDualCodim`. -/
theorem twoDimDualPermAction_mem (σ : Equiv.Perm (Fin 2)) (k : ℕ)
    (x : TrivSqZeroExt ℚ (Fin 2 → ℚ)) (hx : x ∈ twoDimDualCodim k) :
    twoDimDualPermAction σ x ∈ twoDimDualCodim k := by
  match k with
  | 0 =>
    rw [twoDimDualCodim_zero] at hx ⊢
    rcases hx with ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    ext <;> simp
  | 1 =>
    rw [twoDimDualCodim_one] at hx ⊢
    rcases hx with ⟨v, rfl⟩
    refine ⟨v ∘ ⇑σ⁻¹, ?_⟩
    ext <;> simp
  | k + 2 =>
    rw [twoDimDualCodim_eq_bot_of_one_lt (by omega), Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]

/-- The permutation action `twoDimDualPermAction` preserves the augmentation `twoDimDualAug`. -/
theorem twoDimDualAug_permAction (σ : Equiv.Perm (Fin 2))
    (x : TrivSqZeroExt ℚ (Fin 2 → ℚ)) :
    twoDimDualAug (twoDimDualPermAction σ x) = twoDimDualAug x := by
  simp

/-- Concrete non-vacuity witness for `gradedKappaClass_fixed_of_expTwistAction_fixed` on
`TrivSqZeroExt ℚ (Fin 2 → ℚ)` with $G = S_2$: there exist nontrivial $g \in S_2$,
$\omega \in C^1 \setminus \{0\}$ with $\rho_g(\omega) \neq \omega$, and $\mathrm{ch}$ with
$\mathrm{aug}(\mathrm{ch}) \neq 0$, $\mathrm{ch}_1 \neq 0$, and $\rho_g(\mathrm{ch}) \neq
\mathrm{ch}$ such that $\rho'_g(\mathrm{ch}) = \mathrm{ch}$ and hence
$\rho_g(\kappa_1(\mathrm{ch})) = \kappa_1(\mathrm{ch})$. -/
theorem exists_nonvacuous_expTwistAction_fixed_kappa :
    ∃ (g : Equiv.Perm (Fin 2)) (ω ch : TrivSqZeroExt ℚ (Fin 2 → ℚ)),
      g ≠ 1 ∧
      ω ∈ twoDimDualCodim 1 ∧
      ω ≠ 0 ∧
      twoDimDualPermAction g ω ≠ ω ∧
      twoDimDualAug ch ≠ 0 ∧
      (DirectSum.decompose twoDimDualCodim ch 1 : TrivSqZeroExt ℚ (Fin 2 → ℚ)) ≠ 0 ∧
      twoDimDualPermAction g ch ≠ ch ∧
      expTwistAction 1 twoDimDualPermAction ω g ch = ch ∧
      twoDimDualPermAction g (gradedKappaClass 1 twoDimDualCodim twoDimDualAug ch) =
        gradedKappaClass 1 twoDimDualCodim twoDimDualAug ch := by
  let g : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let ω : TrivSqZeroExt ℚ (Fin 2 → ℚ) := TrivSqZeroExt.inr ![1, 0]
  let ch : TrivSqZeroExt ℚ (Fin 2 → ℚ) := TrivSqZeroExt.inl 2 + TrivSqZeroExt.inr ![3, 1]
  have hω : ω ∈ twoDimDualCodim 1 := by
    rw [twoDimDualCodim_one]
    exact ⟨![1, 0], rfl⟩
  have hch_aug : twoDimDualAug ch ≠ 0 := by
    simp [ch]
  have hfix : expTwistAction 1 twoDimDualPermAction ω g ch = ch := by
    rw [expTwistAction_def, truncChernChar_one]
    ext i
    · simp [ch, ω]
    · fin_cases i <;> simp [ch, ω, g] <;> norm_num
  have hkappa :
      twoDimDualPermAction g (gradedKappaClass 1 twoDimDualCodim twoDimDualAug ch) =
        gradedKappaClass 1 twoDimDualCodim twoDimDualAug ch :=
    gradedKappaClass_fixed_of_expTwistAction_fixed decompose_zero_twoDimDual
      (fun _ hk ↦ twoDimDualCodim_eq_bot_of_one_lt hk)
      (twoDimDualPermAction_mem g) (twoDimDualAug_permAction g) hω hfix hch_aug
  refine ⟨g, ω, ch, ?_, hω, ?_, ?_, hch_aug, ?_, ?_, hfix, hkappa⟩
  · intro hg
    have h0 : g 0 = (1 : Equiv.Perm (Fin 2)) 0 := congrArg (fun σ ↦ σ 0) hg
    simp [g] at h0
  · intro hω0
    have h0 : ω.snd 0 = (0 : TrivSqZeroExt ℚ (Fin 2 → ℚ)).snd 0 :=
      congrArg (fun x : TrivSqZeroExt ℚ (Fin 2 → ℚ) ↦ x.snd 0) hω0
    simp [ω] at h0
  · intro hρω
    have h0 : (twoDimDualPermAction g ω).snd 0 = ω.snd 0 :=
      congrArg (fun x : TrivSqZeroExt ℚ (Fin 2 → ℚ) ↦ x.snd 0) hρω
    simp [ω, g] at h0
  · intro hc1
    have hdec : (DirectSum.decompose twoDimDualCodim ch 1 : TrivSqZeroExt ℚ (Fin 2 → ℚ)) =
        TrivSqZeroExt.inr ![3, 1] := by
      rw [decompose_twoDimDualCodim_eq]
      simp [ch, DirectSum.of_eq_same, DirectSum.of_eq_of_ne]
    rw [hdec] at hc1
    have h0 : (TrivSqZeroExt.inr ![3, 1] : TrivSqZeroExt ℚ (Fin 2 → ℚ)).snd 0 =
        (0 : TrivSqZeroExt ℚ (Fin 2 → ℚ)).snd 0 :=
      congrArg (fun x : TrivSqZeroExt ℚ (Fin 2 → ℚ) ↦ x.snd 0) hc1
    simp at h0
  · intro hρch
    have h0 : (twoDimDualPermAction g ch).snd 0 = ch.snd 0 :=
      congrArg (fun x : TrivSqZeroExt ℚ (Fin 2 → ℚ) ↦ x.snd 0) hρch
    simp [ch, g] at h0

end NonVacuityWitness

end AlgebraicGeometry
