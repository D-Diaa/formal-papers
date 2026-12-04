module

public import PaperLib.NumberTheory.Automorphic.AsaiTensorFactorization.SymmetricExteriorSplit

/-!
# Goldberg's Cyclic-Block Parity Criterion and Elliptic Parameter Blocks

Algebraic intertwiner theory of the $+1$-eigenspaces of the Asai twisted-tensor operators
$\mathrm{Asai}^+(g_1, g_2)$ and $\mathrm{Asai}^-(g_1, g_2)$ on $\mathrm{Mat}_{n \times n}(C)$,
their direct-sum splitting of the Rankin–Selberg fixed space
$\ker(1 - (g_1 g_2) \otimes (g_2 g_1))$, and Goldberg's simple-pole parity criterion (Goldberg 1994)
governing the exclusivity of poles of $L(s, \Pi, \mathrm{Asai}^+)$ and $L(s, \Pi, \mathrm{Asai}^-)$
at $s = 0$.

Whenever $2 \in C^\times$, the involutive square relation
$\mathrm{Asai}^+(g_1, g_2)^2 = (g_1 g_2) \otimes (g_2 g_1)$ decomposes the Rankin–Selberg fixed
submodule directly as
$$
  \ker\bigl(1 - (g_1 g_2) \otimes (g_2 g_1)\bigr)
  \simeq_C
  \ker\bigl(1 - \mathrm{Asai}^+(g_1, g_2)\bigr)
  \times
  \ker\bigl(1 - \mathrm{Asai}^-(g_1, g_2)\bigr).
$$
Over any field $K$ of characteristic $\neq 2$, whenever the Rankin–Selberg fixed space has dimension
$1$ (corresponding to a simple pole of the base-change Rankin–Selberg $L$-factor), exactly one of
$\mathrm{Asai}^+$ and $\mathrm{Asai}^-$ carries a one-dimensional fixed space and the other has
trivial fixed space. We instantiate this dichotomy on $(m + 1) \times (m + 1)$ cyclic shift
permutation blocks $P_{m + 1}$, on the planar orthogonal-symplectic block
$J_2 \in \mathrm{SO}_2(C) \cap \mathrm{Sp}_2(C)$, and on arbitrary-rank sign-twisted Steinberg
geometric blocks $(\varepsilon\,\mathrm{diag}(1, q, \dots, q^m), \mathrm{diag}(1, q, \dots, q^m))$.

## Main declarations

- `AsaiTensorFactorization.GoldbergEllipticBlock.mem_ker_one_sub_asaiPlusEnd_iff`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.mem_ker_one_sub_asaiMinusEnd_iff`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.kerTensorPairEquivProd`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.finrank_ker_tensorPairEnd_eq_add`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.goldberg_simple_pole_dichotomy`
- `AsaiTensorFactorization.GoldbergEllipticBlock.cyclicShift`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.onesMat`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.cyclicShift_mul_transpose`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.cyclicShift_pow_succ_self`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.mem_ker_cyclicShift_onesMat_iff`
- `AsaiTensorFactorization.GoldbergEllipticBlock.rotMat2`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.eulerDetPoly_symmSquareEnd_rotMat2`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.eulerDetPoly_extSquareEnd_rotMat2`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.eulerDetPoly_asaiPlus_rotMat2`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.eulerDetPoly_asaiMinus_rotMat2`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.finrank_ker_asaiPlus_rotMat2_rat`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.finrank_ker_asaiMinus_rotMat2_rat`
- `AsaiTensorFactorization.GoldbergEllipticBlock.steinbergDiag`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.ker_asaiPlus_steinbergDiag_pos`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.ker_asaiMinus_steinbergDiag_pos`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.ker_asaiPlus_steinbergDiag_neg`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.ker_asaiMinus_steinbergDiag_neg`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.eval_one_asaiPlus_steinbergDiag_rat`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.eval_one_asaiMinus_steinbergDiag_rat`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.witness_rank_one_epsilon_switch_rat`
- `AsaiTensorFactorization.GoldbergEllipticBlock.symmMatSubmodule_eq_skewMatSubmodule_zmod_two`,
  `AsaiTensorFactorization.GoldbergEllipticBlock.twisted_pair_not_mapsTo_symmMatSubmodule_rat`
-/

@[expose] public section

namespace AsaiTensorFactorization.GoldbergEllipticBlock

open Matrix Polynomial AsaiTensorFactorization.SymmetricExteriorSplit

/-! ### 1. Intertwiner Fixed Spaces and Goldberg's Simple-Pole Parity Criterion -/

section GoldbergDichotomy

variable {n : ℕ} {C : Type*} [CommRing C]

/-- Characterization of $\ker(1 - \mathrm{Asai}^+(g_1, g_2))$ as the twisted-intertwiner space
$\{X \mid g_1 X^\top g_2^\top = X\}$. -/
@[grind =]
theorem mem_ker_one_sub_asaiPlusEnd_iff (g₁ g₂ X : Matrix (Fin n) (Fin n) C) :
    X ∈ LinearMap.ker (1 - asaiPlusEnd g₁ g₂) ↔ g₁ * X.transpose * g₂.transpose = X := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, asaiPlusEnd_apply,
    sub_eq_zero, eq_comm]

/-- Characterization of $\ker(1 - \mathrm{Asai}^-(g_1, g_2))$ as the skew-twisted intertwiner space
$\{X \mid g_1 X^\top g_2^\top = -X\}$. -/
@[grind =]
theorem mem_ker_one_sub_asaiMinusEnd_iff (g₁ g₂ X : Matrix (Fin n) (Fin n) C) :
    X ∈ LinearMap.ker (1 - asaiMinusEnd g₁ g₂) ↔ g₁ * X.transpose * g₂.transpose = -X := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, asaiMinusEnd_apply,
    sub_neg_eq_add, add_comm, add_eq_zero_iff_eq_neg]

/-- Characterization of the Rankin–Selberg fixed space
$\ker(1 - A \otimes B) = \{X \mid A X B^\top = X\}$. -/
@[grind =]
theorem mem_ker_one_sub_tensorPairEnd_iff (A B X : Matrix (Fin n) (Fin n) C) :
    X ∈ LinearMap.ker (1 - tensorPairEnd A B) ↔ A * X * B.transpose = X := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, tensorPairEnd_apply,
    sub_eq_zero, eq_comm]

/-- When $2 \in C^\times$, the $+1$-eigenspaces of `Asai⁺` and `Asai⁻` intersect trivially. -/
theorem disjoint_ker_asaiPlus_ker_asaiMinus [Invertible (2 : C)]
    (g₁ g₂ : Matrix (Fin n) (Fin n) C) :
    Disjoint (LinearMap.ker (1 - asaiPlusEnd g₁ g₂))
      (LinearMap.ker (1 - asaiMinusEnd g₁ g₂)) := by
  rw [Submodule.disjoint_def]
  intro X hplus hminus
  rw [mem_ker_one_sub_asaiPlusEnd_iff] at hplus
  rw [mem_ker_one_sub_asaiMinusEnd_iff, hplus] at hminus
  have h2 : (2 : C) • X = 0 := by
    calc
      (2 : C) • X = X + X := two_smul C X
      _ = X + (-X) := by nth_rw 2 [hminus]
      _ = 0 := add_neg_cancel X
  calc
    X = (⅟(2 : C) * (2 : C)) • X := by rw [invOf_mul_self, one_smul]
    _ = (⅟(2 : C)) • ((2 : C) • X) := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

private lemma asaiPlus_apply_apply_of_mem_ker_tensorPair
    (g₁ g₂ : Matrix (Fin n) (Fin n) C)
    {X : Matrix (Fin n) (Fin n) C}
    (hX : X ∈ LinearMap.ker (1 - tensorPairEnd (g₁ * g₂) (g₂ * g₁))) :
    asaiPlusEnd g₁ g₂ (asaiPlusEnd g₁ g₂ X) = X := by
  have hc := LinearMap.congr_fun (asaiPlusEnd_comp_asaiPlusEnd g₁ g₂ g₁ g₂) X
  rw [LinearMap.comp_apply, tensorPairEnd_apply,
    (mem_ker_one_sub_tensorPairEnd_iff (g₁ * g₂) (g₂ * g₁) X).mp hX] at hc
  exact hc

/-- Explicit $C$-linear direct-sum decomposition of the Rankin–Selberg fixed space:
$\ker(1 - (g_1 g_2) \otimes (g_2 g_1)) \simeq_C
\ker(1 - \mathrm{Asai}^+(g_1, g_2)) \times \ker(1 - \mathrm{Asai}^-(g_1, g_2))$
whenever $2 \in C^\times$. -/
def kerTensorPairEquivProd [Invertible (2 : C)]
    (g₁ g₂ : Matrix (Fin n) (Fin n) C) :
    ↥(LinearMap.ker (1 - tensorPairEnd (g₁ * g₂) (g₂ * g₁))) ≃ₗ[C]
      ↥(LinearMap.ker (1 - asaiPlusEnd g₁ g₂)) ×
        ↥(LinearMap.ker (1 - asaiMinusEnd g₁ g₂)) where
  toFun X :=
    (⟨(⅟(2 : C)) • (X.1 + asaiPlusEnd g₁ g₂ X.1), by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, map_smul, map_add,
          asaiPlus_apply_apply_of_mem_ker_tensorPair g₁ g₂ X.2,
          add_comm (asaiPlusEnd g₁ g₂ X.1) X.1, sub_self]⟩,
     ⟨(⅟(2 : C)) • (X.1 - asaiPlusEnd g₁ g₂ X.1), by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, asaiMinusEnd_eq_neg,
          LinearMap.neg_apply, sub_neg_eq_add, map_smul, map_sub,
          asaiPlus_apply_apply_of_mem_ker_tensorPair g₁ g₂ X.2, ← smul_add]
        have hcancel : X.1 - asaiPlusEnd g₁ g₂ X.1 + (asaiPlusEnd g₁ g₂ X.1 - X.1) = 0 := by abel
        rw [hcancel, smul_zero]⟩)
  map_add' X Y := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (⅟(2 : C)) • (X.1 + Y.1 + asaiPlusEnd g₁ g₂ (X.1 + Y.1)) =
        (⅟(2 : C)) • (X.1 + asaiPlusEnd g₁ g₂ X.1) +
          (⅟(2 : C)) • (Y.1 + asaiPlusEnd g₁ g₂ Y.1)
      rw [map_add, add_add_add_comm, smul_add]
    · change (⅟(2 : C)) • (X.1 + Y.1 - asaiPlusEnd g₁ g₂ (X.1 + Y.1)) =
        (⅟(2 : C)) • (X.1 - asaiPlusEnd g₁ g₂ X.1) +
          (⅟(2 : C)) • (Y.1 - asaiPlusEnd g₁ g₂ Y.1)
      rw [map_add, add_sub_add_comm, smul_add]
  map_smul' c X := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (⅟(2 : C)) • (c • X.1 + asaiPlusEnd g₁ g₂ (c • X.1)) =
        c • ((⅟(2 : C)) • (X.1 + asaiPlusEnd g₁ g₂ X.1))
      rw [map_smul, ← smul_add, smul_comm]
    · change (⅟(2 : C)) • (c • X.1 - asaiPlusEnd g₁ g₂ (c • X.1)) =
        c • ((⅟(2 : C)) • (X.1 - asaiPlusEnd g₁ g₂ X.1))
      rw [map_smul, ← smul_sub, smul_comm]
  invFun p :=
    ⟨p.1.1 + p.2.1, by
      rw [mem_ker_one_sub_tensorPairEnd_iff]
      have hc := LinearMap.congr_fun (asaiPlusEnd_comp_asaiPlusEnd g₁ g₂ g₁ g₂) (p.1.1 + p.2.1)
      rw [LinearMap.comp_apply, map_add] at hc
      have hp1 : asaiPlusEnd g₁ g₂ p.1.1 = p.1.1 :=
        (mem_ker_one_sub_asaiPlusEnd_iff g₁ g₂ p.1.1).mp p.1.2
      have hp2 : asaiPlusEnd g₁ g₂ p.2.1 = -p.2.1 :=
        (mem_ker_one_sub_asaiMinusEnd_iff g₁ g₂ p.2.1).mp p.2.2
      rw [hp1, hp2, map_add, map_neg, hp1, hp2, neg_neg] at hc
      exact hc.symm⟩
  left_inv X := by
    apply Subtype.ext
    change (⅟(2 : C)) • (X.1 + asaiPlusEnd g₁ g₂ X.1) +
      (⅟(2 : C)) • (X.1 - asaiPlusEnd g₁ g₂ X.1) = X.1
    rw [← smul_add]
    have hsum : X.1 + asaiPlusEnd g₁ g₂ X.1 + (X.1 - asaiPlusEnd g₁ g₂ X.1) = (2 : C) • X.1 := by
      rw [two_smul]
      abel
    rw [hsum, smul_smul, invOf_mul_self, one_smul]
  right_inv p := by
    rcases p with ⟨⟨Y, hY⟩, ⟨Z, hZ⟩⟩
    have hp1 : asaiPlusEnd g₁ g₂ Y = Y := (mem_ker_one_sub_asaiPlusEnd_iff g₁ g₂ Y).mp hY
    have hp2 : asaiPlusEnd g₁ g₂ Z = -Z := (mem_ker_one_sub_asaiMinusEnd_iff g₁ g₂ Z).mp hZ
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (⅟(2 : C)) • (Y + Z + asaiPlusEnd g₁ g₂ (Y + Z)) = Y
      have hsum : Y + Z + (Y + -Z) = (2 : C) • Y := by
        rw [two_smul]
        abel
      rw [map_add, hp1, hp2, hsum, smul_smul, invOf_mul_self, one_smul]
    · change (⅟(2 : C)) • (Y + Z - asaiPlusEnd g₁ g₂ (Y + Z)) = Z
      have hdiff : Y + Z - (Y + -Z) = (2 : C) • Z := by
        rw [two_smul]
        abel
      rw [map_add, hp1, hp2, hdiff, smul_smul, invOf_mul_self, one_smul]

/-- Over a field $K$ of characteristic $\neq 2$, the dimension of the Rankin–Selberg fixed space
equals the sum of the dimensions of the `Asai⁺` and `Asai⁻` fixed spaces. -/
theorem finrank_ker_tensorPairEnd_eq_add {K : Type*} [Field K] [Invertible (2 : K)]
    (g₁ g₂ : Matrix (Fin n) (Fin n) K) :
    Module.finrank K ↥(LinearMap.ker (1 - tensorPairEnd (g₁ * g₂) (g₂ * g₁))) =
      Module.finrank K ↥(LinearMap.ker (1 - asaiPlusEnd g₁ g₂)) +
        Module.finrank K ↥(LinearMap.ker (1 - asaiMinusEnd g₁ g₂)) := by
  rw [(kerTensorPairEquivProd g₁ g₂).finrank_eq, Module.finrank_prod]

/-- Goldberg's simple-pole parity dichotomy (Goldberg 1994): over a field $K$ of characteristic
$\neq 2$, whenever the Rankin–Selberg fixed space $\ker(1 - (g_1 g_2) \otimes (g_2 g_1))$ is
one-dimensional, either $\mathrm{Asai}^+$ has a one-dimensional fixed space and $\mathrm{Asai}^-$
has trivial fixed space, or conversely. -/
theorem goldberg_simple_pole_dichotomy {K : Type*} [Field K] [Invertible (2 : K)]
    (g₁ g₂ : Matrix (Fin n) (Fin n) K)
    (hRS : Module.finrank K ↥(LinearMap.ker (1 - tensorPairEnd (g₁ * g₂) (g₂ * g₁))) = 1) :
    (Module.finrank K ↥(LinearMap.ker (1 - asaiPlusEnd g₁ g₂)) = 1 ∧
        LinearMap.ker (1 - asaiMinusEnd g₁ g₂) = ⊥) ∨
      (LinearMap.ker (1 - asaiPlusEnd g₁ g₂) = ⊥ ∧
        Module.finrank K ↥(LinearMap.ker (1 - asaiMinusEnd g₁ g₂)) = 1) := by
  have hsum := finrank_ker_tensorPairEnd_eq_add g₁ g₂
  rw [hRS] at hsum
  set r₁ := Module.finrank K ↥(LinearMap.ker (1 - asaiPlusEnd g₁ g₂))
  set r₂ := Module.finrank K ↥(LinearMap.ker (1 - asaiMinusEnd g₁ g₂))
  have hcases : (r₁ = 1 ∧ r₂ = 0) ∨ (r₁ = 0 ∧ r₂ = 1) := by omega
  rcases hcases with ⟨h1, h0⟩ | ⟨h0, h1⟩
  · exact Or.inl ⟨h1, Submodule.finrank_eq_zero.mp h0⟩
  · exact Or.inr ⟨Submodule.finrank_eq_zero.mp h0, h1⟩

end GoldbergDichotomy

/-! ### 2. Cyclic Permutation Blocks, Orthogonal/Symplectic Blocks, and Sign Switch -/

section BlocksAndSignSwitch

/-- Cyclic shift permutation matrix $P_{m + 1} \in \mathrm{Mat}_{(m+1) \times (m+1)}(C)$ with
entries $(P_{m+1})_{i, j} = \delta_{j, i + 1}$ of exact multiplicative order $m + 1$. -/
def cyclicShift (m : ℕ) (C : Type*) [CommRing C] :
    Matrix (Fin (m + 1)) (Fin (m + 1)) C :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else 0

/-- All-ones matrix $J^{\mathbf{1}}_{m+1} \in \mathrm{Mat}_{(m+1) \times (m+1)}(C)$ generating the
canonical symmetric cyclic-invariant line. -/
def onesMat (m : ℕ) (C : Type*) [CommRing C] :
    Matrix (Fin (m + 1)) (Fin (m + 1)) C :=
  Matrix.of fun _ _ ↦ 1

/-- Standard $2 \times 2$ rotation / symplectic matrix $J_2 = \begin{pmatrix} 0 & -1 \\ 1 & 0
\end{pmatrix} \in \mathrm{SO}_2(C) \cap \mathrm{Sp}_2(C)$. -/
def rotMat2 (C : Type*) [CommRing C] : Matrix (Fin 2) (Fin 2) C :=
  Matrix.of ![![0, -1], ![1, 0]]

/-- Geometric Satake / Steinberg shift tuple $(1, q, q^2, \dots, q^m)$ of length $m + 1$. -/
def steinbergDiag {C : Type*} [Monoid C] (m : ℕ) (q : C) : Fin (m + 1) → C :=
  fun i ↦ q ^ (i : ℕ)

/-- Entrywise evaluation of `cyclicShift`. -/
@[simp, grind =]
theorem cyclicShift_apply (m : ℕ) (C : Type*) [CommRing C] (i j : Fin (m + 1)) :
    cyclicShift m C i j = if j = i + 1 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `onesMat`. -/
@[simp, grind =]
theorem onesMat_apply (m : ℕ) (C : Type*) [CommRing C] (i j : Fin (m + 1)) :
    onesMat m C i j = 1 :=
  rfl

/-- Entrywise evaluation of `steinbergDiag`. -/
@[simp, grind =]
theorem steinbergDiag_apply {C : Type*} [Monoid C] (m : ℕ) (q : C) (i : Fin (m + 1)) :
    steinbergDiag m q i = q ^ (i : ℕ) :=
  rfl

/-- Orthogonality $P_{m+1} P_{m+1}^\top = I_{m+1}$ of the cyclic shift matrix, ensuring that
$(\varepsilon P_{m+1})^{-\top} = \varepsilon P_{m+1}$ when $\varepsilon^2 = 1$. -/
@[simp]
theorem cyclicShift_mul_transpose (m : ℕ) (C : Type*) [CommRing C] :
    cyclicShift m C * (cyclicShift m C).transpose = 1 := by
  rw [← Matrix.ext_iff]
  intro i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [cyclicShift_apply, transpose_apply]
  rw [Finset.sum_eq_single (i + 1)]
  · by_cases hik : i = k
    · subst hik
      simp
    · have hne : ¬(i + 1 = k + 1) := fun h ↦ hik (add_right_cancel h)
      simp [hik, hne]
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ (i + 1)) hi

/-- Left orthogonality $P_{m+1}^\top P_{m+1} = I_{m+1}$ of the cyclic shift matrix. -/
@[simp]
theorem transpose_mul_cyclicShift (m : ℕ) (C : Type*) [CommRing C] :
    (cyclicShift m C).transpose * cyclicShift m C = 1 := by
  rw [← Matrix.ext_iff]
  intro i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [cyclicShift_apply, transpose_apply]
  rw [Finset.sum_eq_single (i - 1)]
  · by_cases hik : i = k
    · subst hik
      simp
    · have hki : ¬(k = i) := Ne.symm hik
      simp [hik, hki]
  · intro j _ hji
    have hne : ¬(i = j + 1) := fun h ↦ hji (eq_sub_iff_add_eq.mpr h.symm)
    simp [hne]
  · intro hi
    exact absurd (Finset.mem_univ (i - 1)) hi

/-- Entrywise formula for powers of `cyclicShift`: $(P_{m+1}^k)_{i, j} = \delta_{j, i + k}$. -/
theorem cyclicShift_pow_apply (m : ℕ) (C : Type*) [CommRing C] (k : ℕ)
    (i j : Fin (m + 1)) :
    (cyclicShift m C ^ k) i j =
      if j = i + ⟨k % (m + 1), Nat.mod_lt k (Nat.succ_pos m)⟩ then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    have h0 : (⟨0 % (m + 1), Nat.mod_lt 0 (Nat.succ_pos m)⟩ : Fin (m + 1)) = 0 :=
      Fin.ext (Nat.zero_mod (m + 1))
    rw [pow_zero, h0, add_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : ¬(j = i) := fun h ↦ hij h.symm
      simp [hij, hji]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, cyclicShift_apply]
    let fk : Fin (m + 1) := ⟨k % (m + 1), Nat.mod_lt k (Nat.succ_pos m)⟩
    have hstep : i + fk + 1 = i + ⟨(k + 1) % (m + 1), Nat.mod_lt (k + 1) (Nat.succ_pos m)⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, fk]
      cases m with
      | zero => simp
      | succ m' =>
        have h1 : (1 : Fin (m' + 2)).val = 1 := rfl
        rw [h1, Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod, Nat.mod_add_mod]
    rw [Finset.sum_eq_single (i + fk)]
    · rw [hstep]
      simp [fk]
    · intro r _ hr
      simp [fk, hr]
    · intro hr
      exact absurd (Finset.mem_univ _) hr

/-- Exact $(m + 1)$-periodicity $P_{m+1}^{m+1} = I_{m+1}$ of the cyclic shift matrix. -/
@[simp]
theorem cyclicShift_pow_succ_self (m : ℕ) (C : Type*) [CommRing C] :
    cyclicShift m C ^ (m + 1) = 1 := by
  rw [← Matrix.ext_iff]
  intro i j
  have hcast : (⟨(m + 1) % (m + 1), Nat.mod_lt (m + 1) (Nat.succ_pos m)⟩ : Fin (m + 1)) = 0 :=
    Fin.ext (Nat.mod_self (m + 1))
  rw [cyclicShift_pow_apply, hcast, add_zero, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : ¬(j = i) := fun h ↦ hij h.symm
    simp [hij, hji]

/-- Entrywise action $\mathrm{Asai}^+(P_{m+1}, \varepsilon I_{m+1})(X)_{i, j} =
\varepsilon X_{j, i + 1}$ of a sign-twisted cyclic parameter block. -/
theorem asaiPlusEnd_cyclicShift_scalar_apply {m : ℕ} {C : Type*} [CommRing C] (ε : C)
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) C) (i j : Fin (m + 1)) :
    asaiPlusEnd (cyclicShift m C) (ε • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) C)) X i j =
      ε * X j (i + 1) := by
  have hmat : asaiPlusEnd (cyclicShift m C)
      (ε • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) C)) X =
      ε • (cyclicShift m C * X.transpose) := by
    rw [asaiPlusEnd_apply, transpose_smul, transpose_one, mul_smul_comm, mul_one]
  rw [hmat, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  congr 1
  rw [Finset.sum_eq_single (i + 1)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hk
    exact absurd (Finset.mem_univ (i + 1)) hk

/-- For $\varepsilon^2 = 1$, the square of $\mathrm{Asai}^+(P_{m+1}, \varepsilon I_{m+1})$ equals
adjoint cyclic conjugation $X \mapsto P_{m+1} X P_{m+1}^\top$. -/
theorem asaiPlusEnd_cyclicShift_scalar_sq {m : ℕ} {C : Type*} [CommRing C] {ε : C}
    (hε : ε ^ 2 = 1) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) C) :
    (asaiPlusEnd (cyclicShift m C) (ε • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) C)) ^ 2) X =
      cyclicShift m C * X * (cyclicShift m C).transpose := by
  rw [asaiPlusEnd_sq, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, tensorPairEnd_apply,
    transpose_smul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, ← sq, hε, one_smul]

/-- The all-ones matrix is an eigenvector of $\mathrm{Asai}^+(P_{m+1}, \varepsilon I_{m+1})$ with
eigenvalue $\varepsilon$. -/
theorem asaiPlusEnd_cyclicShift_onesMat (m : ℕ) {C : Type*} [CommRing C] (ε : C) :
    asaiPlusEnd (cyclicShift m C) (ε • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) C)) (onesMat m C) =
      ε • onesMat m C := by
  rw [← Matrix.ext_iff]
  intro i j
  rw [asaiPlusEnd_cyclicShift_scalar_apply, Matrix.smul_apply, onesMat_apply, onesMat_apply,
    smul_eq_mul]

/-- Sign criterion on the cyclic all-ones line: `onesMat m C` belongs to
$\ker(1 - \mathrm{Asai}^+(P_{m+1}, \varepsilon I_{m+1}))$ iff $\varepsilon = 1$, and to
$\ker(1 - \mathrm{Asai}^-(P_{m+1}, \varepsilon I_{m+1}))$ iff $\varepsilon = -1$. -/
theorem mem_ker_cyclicShift_onesMat_iff (m : ℕ) {C : Type*} [CommRing C]
    (ε : C) :
    (onesMat m C ∈ LinearMap.ker
        (1 - asaiPlusEnd (cyclicShift m C) (ε • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) C))) ↔
      ε = 1) ∧
    (onesMat m C ∈ LinearMap.ker
        (1 - asaiMinusEnd (cyclicShift m C) (ε • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) C))) ↔
      ε = -1) := by
  constructor
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self,
      asaiPlusEnd_cyclicShift_onesMat, sub_eq_zero]
    constructor
    · intro h
      have h00 := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) C ↦ M 0 0) h
      simpa using h00.symm
    · rintro rfl
      simp
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, asaiMinusEnd_eq_neg,
      LinearMap.neg_apply, asaiPlusEnd_cyclicShift_onesMat, sub_neg_eq_add]
    constructor
    · intro h
      have h00 := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) C ↦ M 0 0) h
      simp only [Matrix.add_apply, Matrix.smul_apply, onesMat_apply, smul_eq_mul, mul_one,
        Matrix.zero_apply] at h00
      exact eq_neg_of_add_eq_zero_right h00
    · rintro rfl
      ext i j
      simp

/-- Complex-structure identity $J_2^2 = -I_2$ for `rotMat2`. -/
@[simp]
theorem rotMat2_sq (C : Type*) [CommRing C] : rotMat2 C ^ 2 = -1 := by
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp [Fin.forall_fin_two, sq, rotMat2]

/-- Skew-symmetry $J_2^\top = -J_2$ of `rotMat2`. -/
@[simp]
theorem rotMat2_transpose (C : Type*) [CommRing C] : (rotMat2 C).transpose = -rotMat2 C := by
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp [Fin.forall_fin_two, rotMat2]

/-- `rotMat2 C` belongs to the skew-symmetric submodule `skewMatSubmodule 2 C`. -/
theorem rotMat2_mem_skewMatSubmodule (C : Type*) [CommRing C] :
    rotMat2 C ∈ skewMatSubmodule 2 C := by
  rw [mem_skewMatSubmodule, rotMat2_transpose]

/-- Orthogonality $J_2 J_2^\top = I_2$ of `rotMat2`. -/
theorem rotMat2_mul_transpose (C : Type*) [CommRing C] :
    rotMat2 C * (rotMat2 C).transpose = 1 := by
  rw [rotMat2_transpose, mul_neg, ← sq, rotMat2_sq, neg_neg]

/-- Unit determinant $\det(J_2) = 1$ for `rotMat2`. -/
@[simp]
theorem det_rotMat2 (C : Type*) [CommRing C] : (rotMat2 C).det = 1 := by
  simp [rotMat2, det_fin_two]

/-- On the $1$-dimensional skew-symmetric space $\mathcal{S}^-_2(C)$, $\Lambda^2(J_2)$ acts as the
identity and has reverse characteristic polynomial $1 - X$. -/
theorem eulerDetPoly_extSquareEnd_rotMat2 (C : Type*) [CommRing C] [Invertible (2 : C)] :
    eulerDetPoly (extSquareEnd (rotMat2 C)) = 1 - Polynomial.X := by
  rw [eulerDetPoly_of_eigenbasis (skewBasis 2 C) (extSquareEnd (rotMat2 C)) (fun _ ↦ 1)]
  · rw [Finset.prod_const, Finset.card_univ, card_skewBasis_index]
    simp
  · intro p
    have hp : p.1 = (0, 1) := by
      rcases p with ⟨⟨i, j⟩, hij⟩
      rw [mem_offDiagPairs] at hij
      fin_cases i
      · fin_cases j
        · exact absurd hij (lt_irrefl 0)
        · rfl
      · fin_cases j
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl 1)
    apply Subtype.ext
    rw [extSquareEnd_apply_coe, Submodule.coe_smul, skewBasis_apply, hp, one_smul]
    have hskew : skewOffDiagMat C (0, 1) = -rotMat2 C := by
      rw [← Matrix.ext_iff, Fin.forall_fin_two]
      simp [Fin.forall_fin_two, rotMat2]
    rw [hskew, mul_neg, neg_mul, Matrix.mul_assoc, rotMat2_mul_transpose, mul_one]

private def rotSymmBasisMat (C : Type*) [CommRing C] : Fin 3 → Matrix (Fin 2) (Fin 2) C
  | 0 => 1
  | 1 => Matrix.single 0 0 1 - Matrix.single 1 1 1
  | 2 => Matrix.single 0 1 1 + Matrix.single 1 0 1

private lemma rotSymmBasisMat_mem (C : Type*) [CommRing C] (k : Fin 3) :
    rotSymmBasisMat C k ∈ symmMatSubmodule 2 C := by
  fin_cases k
  · rw [mem_symmMatSubmodule]
    exact transpose_one
  · exact Submodule.sub_mem _ (single_diag_mem_symmMatSubmodule 0)
      (single_diag_mem_symmMatSubmodule 1)
  · rw [mem_symmMatSubmodule]
    dsimp only [rotSymmBasisMat]
    rw [transpose_add, transpose_single, transpose_single, add_comm]

private def rotSymmEigenEquiv (C : Type*) [CommRing C] [Invertible (2 : C)] :
    ↥(symmMatSubmodule 2 C) ≃ₗ[C] (Fin 3 → C) where
  toFun X :=
    ![(⅟(2 : C)) * (X.1 0 0 + X.1 1 1),
      (⅟(2 : C)) * (X.1 0 0 - X.1 1 1),
      X.1 0 1]
  map_add' X Y := by
    funext k
    fin_cases k
    · simp
      ring
    · simp
      ring
    · simp
  map_smul' c X := by
    funext k
    fin_cases k
    · simp
      ring
    · simp
      ring
    · simp
  invFun f :=
    ⟨∑ k : Fin 3, f k • rotSymmBasisMat C k,
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (rotSymmBasisMat_mem C k)⟩
  left_inv X := by
    rcases X with ⟨M, hM⟩
    have hsymm : M 1 0 = M 0 1 := (mem_symmMatSubmodule_iff_apply.mp hM) 0 1
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    dsimp only
    rw [Fin.sum_univ_three]
    fin_cases i
    · fin_cases j
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
          Matrix.smul_apply, rotSymmBasisMat, one_apply_eq, Matrix.sub_apply, Matrix.single_apply,
          smul_eq_mul]
        calc
          (⅟(2 : C) * (M 0 0 + M 1 1)) * 1 + (⅟(2 : C) * (M 0 0 - M 1 1)) * (1 - 0) +
              M 0 1 * (0 + 0)
            = (⅟(2 : C) * (2 : C)) * M 0 0 := by ring
          _ = M 0 0 := by rw [invOf_mul_self, one_mul]
      · simp [rotSymmBasisMat]
    · fin_cases j
      · simp [rotSymmBasisMat, hsymm]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
          Matrix.smul_apply, rotSymmBasisMat, one_apply_eq, Matrix.sub_apply, Matrix.single_apply,
          smul_eq_mul]
        calc
          (⅟(2 : C) * (M 0 0 + M 1 1)) * 1 + (⅟(2 : C) * (M 0 0 - M 1 1)) * (0 - 1) +
              M 0 1 * (0 + 0)
            = (⅟(2 : C) * (2 : C)) * M 1 1 := by ring
          _ = M 1 1 := by rw [invOf_mul_self, one_mul]
  right_inv f := by
    funext k
    change ![(⅟(2 : C)) * ((∑ r : Fin 3, f r • rotSymmBasisMat C r) 0 0 +
          (∑ r : Fin 3, f r • rotSymmBasisMat C r) 1 1),
        (⅟(2 : C)) * ((∑ r : Fin 3, f r • rotSymmBasisMat C r) 0 0 -
          (∑ r : Fin 3, f r • rotSymmBasisMat C r) 1 1),
        (∑ r : Fin 3, f r • rotSymmBasisMat C r) 0 1] k = f k
    rw [Fin.sum_univ_three]
    fin_cases k
    · dsimp only [Matrix.cons_val_zero]
      simp only [Matrix.add_apply, Matrix.smul_apply, rotSymmBasisMat, one_apply_eq,
        Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
      calc
        ⅟(2 : C) * ((f 0 * 1 + f 1 * (1 - 0) + f 2 * (0 + 0)) +
            (f 0 * 1 + f 1 * (0 - 1) + f 2 * (0 + 0)))
          = (⅟(2 : C) * (2 : C)) * f 0 := by ring
        _ = f 0 := by rw [invOf_mul_self, one_mul]
    · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      simp only [Matrix.add_apply, Matrix.smul_apply, rotSymmBasisMat, one_apply_eq,
        Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
      calc
        ⅟(2 : C) * ((f 0 * 1 + f 1 * (1 - 0) + f 2 * (0 + 0)) -
            (f 0 * 1 + f 1 * (0 - 1) + f 2 * (0 + 0)))
          = (⅟(2 : C) * (2 : C)) * f 1 := by ring
        _ = f 1 := by rw [invOf_mul_self, one_mul]
    · simp [rotSymmBasisMat]

/-- On the $3$-dimensional symmetric space $\mathcal{S}^+_2(C)$, $\mathrm{Sym}^2(J_2)$ splits into
eigenvalues $(+1, -1, -1)$ on $\{I_2, E_{00} - E_{11}, E_{01} + E_{10}\}$ and has reverse
characteristic polynomial $(1 - X)(1 + X)^2$. -/
theorem eulerDetPoly_symmSquareEnd_rotMat2 (C : Type*) [CommRing C] [Invertible (2 : C)] :
    eulerDetPoly (symmSquareEnd (rotMat2 C)) = (1 - Polynomial.X) * (1 + Polynomial.X) ^ 2 := by
  let b := Module.Basis.ofEquivFun (rotSymmEigenEquiv C)
  rw [eulerDetPoly_of_eigenbasis b (symmSquareEnd (rotMat2 C)) ![1, -1, -1]]
  · rw [Fin.prod_univ_three]
    simp [sq, sub_neg_eq_add, mul_assoc]
  · intro k
    apply Subtype.ext
    rw [symmSquareEnd_apply_coe, Submodule.coe_smul]
    have hb : (b k).1 = rotSymmBasisMat C k := by
      rw [Module.Basis.coe_ofEquivFun]
      change (∑ r : Fin 3, (Pi.single k (1 : C) : Fin 3 → C) r • rotSymmBasisMat C r) =
        rotSymmBasisMat C k
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk
        simp [Pi.single_eq_of_ne hrk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [hb]
    fin_cases k
    · dsimp only [rotSymmBasisMat]
      rw [mul_one, rotMat2_mul_transpose]
      simp
    · dsimp only [rotSymmBasisMat]
      rw [← Matrix.ext_iff]
      intro i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, Matrix.smul_apply]
      fin_cases i
      · fin_cases j
        · simp [rotMat2]
        · simp [rotMat2]
      · fin_cases j
        · simp [rotMat2]
        · simp [rotMat2]
    · dsimp only [rotSymmBasisMat]
      rw [← Matrix.ext_iff]
      intro i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, Matrix.smul_apply]
      fin_cases i
      · fin_cases j
        · simp [rotMat2]
        · simp [rotMat2]
      · fin_cases j
        · simp [rotMat2]
        · simp [rotMat2]

/-- Full $4$-dimensional reverse characteristic polynomial
$\det(1 - X \cdot \mathrm{Asai}^+(J_2, J_2)) = (1 - X)(1 + X)^3$. -/
theorem eulerDetPoly_asaiPlus_rotMat2 (C : Type*) [CommRing C] [Invertible (2 : C)] :
    eulerDetPoly (asaiPlusEnd (rotMat2 C) (rotMat2 C)) =
      (1 - Polynomial.X) * (1 + Polynomial.X) ^ 3 := by
  rw [eulerDetPoly_asaiPlus_untwisted, eulerDetPoly_symmSquareEnd_rotMat2,
    eulerDetPoly_extSquareEnd_rotMat2]
  have hcomp : (1 - (Polynomial.X : C[X])).comp (-Polynomial.X) = 1 + Polynomial.X := by
    simp [sub_neg_eq_add]
  rw [hcomp]
  ring

/-- Full $4$-dimensional reverse characteristic polynomial
$\det(1 - X \cdot \mathrm{Asai}^-(J_2, J_2)) = (1 - X)^3 (1 + X)$. -/
theorem eulerDetPoly_asaiMinus_rotMat2 (C : Type*) [CommRing C] [Invertible (2 : C)] :
    eulerDetPoly (asaiMinusEnd (rotMat2 C) (rotMat2 C)) =
      (1 - Polynomial.X) ^ 3 * (1 + Polynomial.X) := by
  rw [eulerDetPoly_asaiMinus_untwisted, eulerDetPoly_symmSquareEnd_rotMat2,
    eulerDetPoly_extSquareEnd_rotMat2]
  have hcomp : ((1 - (Polynomial.X : C[X])) * (1 + Polynomial.X) ^ 2).comp (-Polynomial.X) =
      (1 + Polynomial.X) * (1 - Polynomial.X) ^ 2 := by
    simp [sub_eq_add_neg]
  rw [hcomp]
  ring

/-- Over $\mathbb{Q}$, $\ker(1 - \mathrm{Asai}^+(J_2, J_2))$ has dimension $1$
(spanned by $I_2$). -/
theorem finrank_ker_asaiPlus_rotMat2_rat :
    Module.finrank ℚ ↥(LinearMap.ker (1 - asaiPlusEnd (rotMat2 ℚ) (rotMat2 ℚ))) = 1 := by
  let e : ↥(LinearMap.ker (1 - asaiPlusEnd (rotMat2 ℚ) (rotMat2 ℚ))) ≃ₗ[ℚ] (Fin 1 → ℚ) :=
    { toFun := fun X _ ↦ X.1 0 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨f 0 • 1, by
        rw [mem_ker_one_sub_asaiPlusEnd_iff, transpose_smul, transpose_one, mul_smul_comm,
          mul_one, smul_mul_assoc, rotMat2_mul_transpose]⟩
      left_inv := fun ⟨M, hM⟩ ↦ by
        rw [mem_ker_one_sub_asaiPlusEnd_iff, rotMat2_transpose, mul_neg] at hM
        have h00 : (-(rotMat2 ℚ * M.transpose * rotMat2 ℚ)) 0 0 = M 0 0 := by rw [hM]
        have h01 : (-(rotMat2 ℚ * M.transpose * rotMat2 ℚ)) 0 1 = M 0 1 := by rw [hM]
        have h10 : (-(rotMat2 ℚ * M.transpose * rotMat2 ℚ)) 1 0 = M 1 0 := by rw [hM]
        simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply]
          at h00 h01 h10
        simp [rotMat2] at h00 h01 h10
        have hm01 : M 0 1 = 0 := by linarith
        have hm10 : M 1 0 = 0 := by linarith
        have hm11 : M 1 1 = M 0 0 := by linarith
        apply Subtype.ext
        rw [← Matrix.ext_iff, Fin.forall_fin_two]
        simp [Fin.forall_fin_two, Matrix.one_apply, hm01, hm10, hm11]
      right_inv := fun f ↦ by
        funext i
        fin_cases i
        simp }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Over $\mathbb{Q}$, $\ker(1 - \mathrm{Asai}^-(J_2, J_2))$ has dimension $3$ (spanned by $J_2$,
$E_{00} - E_{11}$, and $E_{01} + E_{10}$). -/
theorem finrank_ker_asaiMinus_rotMat2_rat :
    Module.finrank ℚ ↥(LinearMap.ker (1 - asaiMinusEnd (rotMat2 ℚ) (rotMat2 ℚ))) = 3 := by
  have hRS : LinearMap.ker (1 - tensorPairEnd (rotMat2 ℚ * rotMat2 ℚ) (rotMat2 ℚ * rotMat2 ℚ)) =
      ⊤ := by
    ext X
    simp only [Submodule.mem_top, iff_true, mem_ker_one_sub_tensorPairEnd_iff]
    have hsq : rotMat2 ℚ * rotMat2 ℚ = -1 := by
      rw [← sq, rotMat2_sq]
    rw [hsq, transpose_neg, transpose_one, neg_mul, one_mul, mul_neg, mul_one, neg_neg]
  have htot := finrank_ker_tensorPairEnd_eq_add (rotMat2 ℚ) (rotMat2 ℚ)
  rw [hRS, finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
    finrank_ker_asaiPlus_rotMat2_rat] at htot
  omega

/-- Reverse characteristic polynomial of `asaiPlusEnd` on the sign-twisted Steinberg block
$(\varepsilon\,\mathrm{diag}(\delta_m(q)), \mathrm{diag}(\delta_m(q)))$ with
$\varepsilon \in \{1, -1\}$. -/
theorem eulerDetPoly_asaiPlus_steinbergDiag (m : ℕ) {C : Type*} [CommRing C] [Invertible (2 : C)]
    (q : C) {ε : C} (hε : ε = 1 ∨ ε = -1) :
    eulerDetPoly (asaiPlusEnd (ε • Matrix.diagonal (steinbergDiag m q))
        (Matrix.diagonal (steinbergDiag m q))) =
      (symmSqPoly (steinbergDiag m q)).comp (Polynomial.C ε * Polynomial.X) *
        (extSqPoly (steinbergDiag m q)).comp (-Polynomial.C ε * Polynomial.X) := by
  have hsmul : asaiPlusEnd (ε • Matrix.diagonal (steinbergDiag m q))
      (Matrix.diagonal (steinbergDiag m q)) =
      ε • asaiPlusEnd (Matrix.diagonal (steinbergDiag m q))
        (Matrix.diagonal (steinbergDiag m q)) := by
    apply LinearMap.ext
    intro X
    rw [LinearMap.smul_apply, asaiPlusEnd_apply, asaiPlusEnd_apply, smul_mul_assoc,
      smul_mul_assoc]
  rw [hsmul]
  let _ : AddCommGroup (Matrix (Fin (m + 1)) (Fin (m + 1)) C) := inferInstance
  let _ : AddCommGroup (Module.End C (Matrix (Fin (m + 1)) (Fin (m + 1)) C)) := inferInstance
  rcases hε with rfl | rfl
  · simp [eulerDetPoly_asaiPlus_diagonal]
  · rw [neg_one_smul, eulerDetPoly_neg, eulerDetPoly_asaiPlus_diagonal]
    simp [Polynomial.mul_comp, Polynomial.comp_assoc]

/-- Reverse characteristic polynomial of `asaiMinusEnd` on the sign-twisted Steinberg block
$(\varepsilon\,\mathrm{diag}(\delta_m(q)), \mathrm{diag}(\delta_m(q)))$ with
$\varepsilon \in \{1, -1\}$. -/
theorem eulerDetPoly_asaiMinus_steinbergDiag (m : ℕ) {C : Type*} [CommRing C] [Invertible (2 : C)]
    (q : C) {ε : C} (hε : ε = 1 ∨ ε = -1) :
    eulerDetPoly (asaiMinusEnd (ε • Matrix.diagonal (steinbergDiag m q))
        (Matrix.diagonal (steinbergDiag m q))) =
      (symmSqPoly (steinbergDiag m q)).comp (-Polynomial.C ε * Polynomial.X) *
        (extSqPoly (steinbergDiag m q)).comp (Polynomial.C ε * Polynomial.X) := by
  have hsmul : asaiMinusEnd (ε • Matrix.diagonal (steinbergDiag m q))
      (Matrix.diagonal (steinbergDiag m q)) =
      (-ε) • asaiPlusEnd (Matrix.diagonal (steinbergDiag m q))
        (Matrix.diagonal (steinbergDiag m q)) := by
    apply LinearMap.ext
    intro X
    rw [LinearMap.smul_apply, asaiMinusEnd_apply, asaiPlusEnd_apply, neg_smul, smul_mul_assoc,
      smul_mul_assoc]
  rw [hsmul]
  let _ : AddCommGroup (Matrix (Fin (m + 1)) (Fin (m + 1)) C) := inferInstance
  let _ : AddCommGroup (Module.End C (Matrix (Fin (m + 1)) (Fin (m + 1)) C)) := inferInstance
  rcases hε with rfl | rfl
  · rw [neg_one_smul, ← asaiMinusEnd_eq_neg, eulerDetPoly_asaiMinus_diagonal]
    simp
  · rw [neg_neg, one_smul, eulerDetPoly_asaiPlus_diagonal]
    simp

private lemma asaiPlusEnd_neg_one_smul {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix (Fin n) (Fin n) C) :
    asaiPlusEnd ((-1 : C) • g₁) g₂ = asaiMinusEnd g₁ g₂ :=
  LinearMap.ext fun X ↦ by
    rw [asaiPlusEnd_apply, asaiMinusEnd_apply, neg_one_smul, neg_mul, neg_mul]

private lemma asaiMinusEnd_neg_one_smul {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix (Fin n) (Fin n) C) :
    asaiMinusEnd ((-1 : C) • g₁) g₂ = asaiPlusEnd g₁ g₂ :=
  LinearMap.ext fun X ↦ by
    rw [asaiMinusEnd_apply, asaiPlusEnd_apply, neg_one_smul, neg_mul, neg_mul, neg_neg]

private lemma pow_ne_one_of_gt_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q : K} (hq : 1 < q) {k : ℕ} (hk : 0 < k) :
    q ^ k ≠ 1 :=
  ne_of_gt (one_lt_pow₀ hq (Nat.pos_iff_ne_zero.mp hk))

/-- For $q > 1$ in a linearly ordered field $K$ and $\varepsilon = +1$, the Steinberg-shifted block
$(\mathrm{diag}(1, q, \dots, q^m), \mathrm{diag}(1, q, \dots, q^m))$ has one-dimensional `Asai⁺`
fixed space spanned by $E_{0, 0}$. -/
theorem ker_asaiPlus_steinbergDiag_pos (m : ℕ) {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q : K} (hq : 1 < q) :
    LinearMap.ker (1 - asaiPlusEnd (Matrix.diagonal (steinbergDiag m q))
        (Matrix.diagonal (steinbergDiag m q))) =
      Submodule.span K {Matrix.single 0 0 1} ∧
    Module.finrank K ↥(LinearMap.ker (1 - asaiPlusEnd (Matrix.diagonal (steinbergDiag m q))
        (Matrix.diagonal (steinbergDiag m q)))) = 1 := by
  have hker : LinearMap.ker (1 - asaiPlusEnd (Matrix.diagonal (steinbergDiag m q))
      (Matrix.diagonal (steinbergDiag m q))) = Submodule.span K {Matrix.single 0 0 1} := by
    apply le_antisymm
    · intro X hX
      rw [mem_ker_one_sub_asaiPlusEnd_iff] at hX
      have h00 : X = X 0 0 • Matrix.single 0 0 1 := by
        apply Matrix.ext
        intro i j
        have hij : (Matrix.diagonal (steinbergDiag m q) * X.transpose *
            (Matrix.diagonal (steinbergDiag m q)).transpose) i j = X i j := by rw [hX]
        have hji : (Matrix.diagonal (steinbergDiag m q) * X.transpose *
            (Matrix.diagonal (steinbergDiag m q)).transpose) j i = X j i := by rw [hX]
        simp only [diagonal_transpose, mul_diagonal, diagonal_mul, transpose_apply,
          steinbergDiag_apply] at hij hji
        by_cases h0 : (i : ℕ) + (j : ℕ) = 0
        · have hi : i = 0 := Fin.ext (Nat.eq_zero_of_add_eq_zero_right h0)
          have hj : j = 0 := Fin.ext (Nat.eq_zero_of_add_eq_zero_left h0)
          subst hi hj
          simp
        · have hpos : 0 < (i : ℕ) + (j : ℕ) := Nat.pos_of_ne_zero h0
          have hsq : X i j = q ^ (2 * ((i : ℕ) + (j : ℕ))) * X i j := by
            calc
              X i j = q ^ (i : ℕ) * X j i * q ^ (j : ℕ) := hij.symm
              _ = q ^ (i : ℕ) * (q ^ (j : ℕ) * X i j * q ^ (i : ℕ)) * q ^ (j : ℕ) := by
                rw [← hji]
              _ = (q ^ (i : ℕ) * q ^ (j : ℕ) * q ^ (i : ℕ) * q ^ (j : ℕ)) * X i j := by ring
              _ = q ^ (2 * ((i : ℕ) + (j : ℕ))) * X i j := by
                congr 1
                rw [← pow_add, ← pow_add, ← pow_add]
                congr 1
                omega
          have hne1 : q ^ (2 * ((i : ℕ) + (j : ℕ))) ≠ 1 := pow_ne_one_of_gt_one hq (by omega)
          have hzero : (q ^ (2 * ((i : ℕ) + (j : ℕ))) - 1) * X i j = 0 := by linarith
          have hXij : X i j = 0 :=
            (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1)
          have hne00 : ¬(0 = i ∧ 0 = j) := by
            rintro ⟨rfl, rfl⟩
            exact h0 rfl
          simp [hXij, hne00]
      rw [h00]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem, mem_ker_one_sub_asaiPlusEnd_iff, transpose_single,
        diagonal_mul_single_mul_diagonal_transpose]
      simp
  refine ⟨hker, ?_⟩
  rw [hker, finrank_span_singleton]
  intro h0
  have h00 := congr_fun (congr_fun h0 0) 0
  simp at h00

/-- For $q > 1$ in a linearly ordered field $K$ and $\varepsilon = +1$, the Steinberg-shifted block
has trivial `Asai⁻` fixed space (`⊥`). -/
theorem ker_asaiMinus_steinbergDiag_pos (m : ℕ) {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q : K} (hq : 1 < q) :
    LinearMap.ker (1 - asaiMinusEnd (Matrix.diagonal (steinbergDiag m q))
        (Matrix.diagonal (steinbergDiag m q))) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro X hX
  rw [mem_ker_one_sub_asaiMinusEnd_iff] at hX
  apply Matrix.ext
  intro i j
  rw [Matrix.zero_apply]
  have hij : (Matrix.diagonal (steinbergDiag m q) * X.transpose *
      (Matrix.diagonal (steinbergDiag m q)).transpose) i j = (-X) i j := by rw [hX]
  have hji : (Matrix.diagonal (steinbergDiag m q) * X.transpose *
      (Matrix.diagonal (steinbergDiag m q)).transpose) j i = (-X) j i := by rw [hX]
  simp only [diagonal_transpose, mul_diagonal, diagonal_mul, transpose_apply, Matrix.neg_apply,
    steinbergDiag_apply] at hij hji
  by_cases h0 : (i : ℕ) + (j : ℕ) = 0
  · have hi : i = 0 := Fin.ext (Nat.eq_zero_of_add_eq_zero_right h0)
    have hj : j = 0 := Fin.ext (Nat.eq_zero_of_add_eq_zero_left h0)
    subst hi hj
    simp only [Fin.val_zero, pow_zero, one_mul, mul_one] at hij
    linarith
  · have hsq : X i j = q ^ (2 * ((i : ℕ) + (j : ℕ))) * X i j := by
      have hij' : X i j = -(q ^ (i : ℕ) * X j i * q ^ (j : ℕ)) := by linarith
      have hji' : X j i = -(q ^ (j : ℕ) * X i j * q ^ (i : ℕ)) := by linarith
      calc
        X i j = -(q ^ (i : ℕ) * X j i * q ^ (j : ℕ)) := hij'
        _ = -(q ^ (i : ℕ) * (-(q ^ (j : ℕ) * X i j * q ^ (i : ℕ))) * q ^ (j : ℕ)) := by
          rw [hji']
        _ = (q ^ (i : ℕ) * q ^ (j : ℕ) * q ^ (i : ℕ) * q ^ (j : ℕ)) * X i j := by ring
        _ = q ^ (2 * ((i : ℕ) + (j : ℕ))) * X i j := by
          congr 1
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1
          omega
    have hne1 : q ^ (2 * ((i : ℕ) + (j : ℕ))) ≠ 1 := pow_ne_one_of_gt_one hq (by omega)
    have hzero : (q ^ (2 * ((i : ℕ) + (j : ℕ))) - 1) * X i j = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1)

/-- Flipping the sign invariant to $\varepsilon = -1$ annihilates the `Asai⁺` fixed space. -/
theorem ker_asaiPlus_steinbergDiag_neg (m : ℕ) {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q : K} (hq : 1 < q) :
    LinearMap.ker (1 - asaiPlusEnd ((-1 : K) • Matrix.diagonal (steinbergDiag m q))
        (Matrix.diagonal (steinbergDiag m q))) = ⊥ := by
  rw [asaiPlusEnd_neg_one_smul]
  exact ker_asaiMinus_steinbergDiag_pos m hq

/-- Flipping the sign invariant to $\varepsilon = -1$ moves the unique one-dimensional fixed line
$\mathrm{span}\{E_{0, 0}\}$ to `Asai⁻`. -/
theorem ker_asaiMinus_steinbergDiag_neg (m : ℕ) {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q : K} (hq : 1 < q) :
    LinearMap.ker (1 - asaiMinusEnd ((-1 : K) • Matrix.diagonal (steinbergDiag m q))
        (Matrix.diagonal (steinbergDiag m q))) =
      Submodule.span K {Matrix.single 0 0 1} ∧
    Module.finrank K ↥(LinearMap.ker (1 - asaiMinusEnd ((-1 : K) •
        Matrix.diagonal (steinbergDiag m q)) (Matrix.diagonal (steinbergDiag m q)))) = 1 := by
  rw [asaiMinusEnd_neg_one_smul]
  exact ker_asaiPlus_steinbergDiag_pos m hq

private lemma eval_extSqPoly_steinbergDiag_ne_zero (m : ℕ) (s : ℚ) (hs : s = 1 ∨ s = -1) :
    (extSqPoly (steinbergDiag m (2 : ℚ))).eval s ≠ 0 := by
  rw [extSqPoly_eval]
  refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
  have hlt : p.1 < p.2 := mem_offDiagPairs.mp hp
  have hpos : 0 < (p.1 : ℕ) + (p.2 : ℕ) := by omega
  have hgt : (1 : ℚ) < (2 : ℚ) ^ ((p.1 : ℕ) + (p.2 : ℕ)) :=
    one_lt_pow₀ (by norm_num) (Nat.pos_iff_ne_zero.mp hpos)
  rw [steinbergDiag_apply, steinbergDiag_apply, ← pow_add]
  rcases hs with rfl | rfl
  · linarith
  · linarith

/-- Polynomial evaluation witness at $X = 1$ over $\mathbb{Q}$ ($q = 2$) for `Asai⁺`: vanishes for
$\varepsilon = +1$ and is strictly non-zero for $\varepsilon = -1$ in every dimension $m + 1$. -/
theorem eval_one_asaiPlus_steinbergDiag_rat (m : ℕ) :
    (eulerDetPoly (asaiPlusEnd (Matrix.diagonal (steinbergDiag m (2 : ℚ)))
        (Matrix.diagonal (steinbergDiag m (2 : ℚ))))).eval 1 = 0 ∧
    (eulerDetPoly (asaiPlusEnd ((-1 : ℚ) • Matrix.diagonal (steinbergDiag m (2 : ℚ)))
        (Matrix.diagonal (steinbergDiag m (2 : ℚ))))).eval 1 ≠ 0 := by
  constructor
  · rw [eulerDetPoly_asaiPlus_diagonal, Polynomial.eval_mul, symmSqPoly_eval]
    have h0 : (∏ i : Fin (m + 1), (1 - steinbergDiag m (2 : ℚ) i ^ 2 * (1 : ℚ))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) ?_
      simp
    rw [h0, zero_mul, zero_mul]
  · rw [eulerDetPoly_asaiPlus_steinbergDiag m (2 : ℚ) (Or.inr rfl), Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_comp]
    refine mul_ne_zero ?_ ?_
    · have hev1 : (Polynomial.C (-1 : ℚ) * Polynomial.X).eval (1 : ℚ) = -1 := by simp
      rw [hev1, symmSqPoly_eval]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
        (eval_extSqPoly_steinbergDiag_ne_zero m (-1) (Or.inr rfl))
      have hpos : (0 : ℚ) < steinbergDiag m (2 : ℚ) i ^ 2 := by
        rw [steinbergDiag_apply]
        positivity
      linarith
    · have hev2 : (-Polynomial.C (-1 : ℚ) * Polynomial.X).eval (1 : ℚ) = 1 := by simp
      rw [hev2]
      exact eval_extSqPoly_steinbergDiag_ne_zero m 1 (Or.inl rfl)

/-- Polynomial evaluation witness at $X = 1$ over $\mathbb{Q}$ ($q = 2$) for `Asai⁻`: non-zero for
$\varepsilon = +1$ and vanishes for $\varepsilon = -1$ in every dimension $m + 1$. -/
theorem eval_one_asaiMinus_steinbergDiag_rat (m : ℕ) :
    (eulerDetPoly (asaiMinusEnd (Matrix.diagonal (steinbergDiag m (2 : ℚ)))
        (Matrix.diagonal (steinbergDiag m (2 : ℚ))))).eval 1 ≠ 0 ∧
    (eulerDetPoly (asaiMinusEnd ((-1 : ℚ) • Matrix.diagonal (steinbergDiag m (2 : ℚ)))
        (Matrix.diagonal (steinbergDiag m (2 : ℚ))))).eval 1 = 0 := by
  rw [← asaiPlusEnd_neg_one_smul, asaiMinusEnd_neg_one_smul]
  exact ⟨(eval_one_asaiPlus_steinbergDiag_rat m).2, (eval_one_asaiPlus_steinbergDiag_rat m).1⟩

end BlocksAndSignSwitch

/-! ### 3. Concrete Rational and Complex Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete $2 \times 2$ witness over $\mathbb{Q}$ decomposing $\begin{pmatrix} 2 & 5 \\ 1 & 4
\end{pmatrix}$ into its symmetric part $\begin{pmatrix} 2 & 3 \\ 3 & 4 \end{pmatrix}$ and
skew-symmetric part $\begin{pmatrix} 0 & 2 \\ -2 & 0 \end{pmatrix}$. -/
theorem witness_symmSkew_proj_rat_two :
    symmProj 2 ℚ (Matrix.of ![![2, 5], ![1, 4]]) = Matrix.of ![![2, 3], ![3, 4]] ∧
    skewProj 2 ℚ (Matrix.of ![![2, 5], ![1, 4]]) = Matrix.of ![![0, 2], ![-2, 0]] := by
  constructor
  · rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, symmProj_apply]
    norm_num [Function.swap, Matrix.vecHead, Matrix.vecTail]
  · rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, skewProj_apply]
    norm_num [Function.swap, Matrix.vecHead, Matrix.vecTail]

/-- Concrete $n = 2$ polynomial witness over $\mathbb{Q}$ for $d = (2, 3)$:
$P_{\mathrm{Sym}^2} = (1 - 4X)(1 - 9X)(1 - 6X)$ and $P_{\Lambda^2} = 1 - 6X$. -/
theorem witness_symmExt_poly_rat_two :
    extSqPoly (![2, 3] : Fin 2 → ℚ) = 1 - 6 * Polynomial.X ∧
    symmSqPoly (![2, 3] : Fin 2 → ℚ) =
      (1 - 4 * Polynomial.X) * (1 - 9 * Polynomial.X) * (1 - 6 * Polynomial.X) ∧
    eulerDetPoly (asaiPlusEnd (Matrix.diagonal (![2, 3] : Fin 2 → ℚ))
        (Matrix.diagonal (![2, 3] : Fin 2 → ℚ))) =
      (1 - 4 * Polynomial.X) * (1 - 9 * Polynomial.X) * (1 - 36 * Polynomial.X ^ 2) := by
  have huniq : offDiagPairs 2 = {(0, 1)} := by decide
  have hext : extSqPoly (![2, 3] : Fin 2 → ℚ) = 1 - 6 * Polynomial.X := by
    rw [extSqPoly_eq_prod, huniq, Finset.prod_singleton]
    simp [map_ofNat]
    ring
  have hsymm : symmSqPoly (![2, 3] : Fin 2 → ℚ) =
      (1 - 4 * Polynomial.X) * (1 - 9 * Polynomial.X) * (1 - 6 * Polynomial.X) := by
    rw [symmSqPoly_eq_mul_extSqPoly, hext, Fin.prod_univ_two]
    congr 1
  refine ⟨hext, hsymm, ?_⟩
  rw [eulerDetPoly_asaiPlus_diagonal, hsymm, hext]
  have hcomp : (1 - 6 * (Polynomial.X : ℚ[X])).comp (-Polynomial.X) = 1 + 6 * Polynomial.X := by
    simp [sub_eq_add_neg]
  rw [hcomp]
  ring

/-- Concrete $n = 3$ degree and evaluation witness over $\mathbb{Q}$ for $d = (1, 2, 3)$:
`offDiagPairs 3` has cardinality $3$, `symmBasis 3 ℚ` has index cardinality $6$, and
$P_{\Lambda^2}(1, 2, 3)(1) = (1 - 2)(1 - 3)(1 - 6) = -10$. -/
theorem witness_symmExt_poly_rat_three :
    (offDiagPairs 3).card = 3 ∧
    Fintype.card (Fin 3 ⊕ ↥(offDiagPairs 3)) = 6 ∧
    (extSqPoly (![1, 2, 3] : Fin 3 → ℚ)).eval 1 = -10 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [card_symmBasis_index]
  · have h3 : offDiagPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
    rw [extSqPoly_eval, h3]
    norm_num

/-- Concrete $n = 2$ complex Satake witness for $d = (i, -i)$ over $\mathbb{C}$:
$P_{\Lambda^2}(i, -i) = 1 - X$, $P_{\mathrm{Sym}^2}(i, -i) = (1 + X)^2 (1 - X)$, and
$\det(1 - X \cdot \mathrm{Asai}^+(\mathrm{diag}(i, -i), \mathrm{diag}(i, -i))) =
(1 + X)^3 (1 - X)$. -/
theorem witness_symmExt_poly_complex_two :
    extSqPoly (![Complex.I, -Complex.I] : Fin 2 → ℂ) = 1 - Polynomial.X ∧
    symmSqPoly (![Complex.I, -Complex.I] : Fin 2 → ℂ) =
      (1 + Polynomial.X) ^ 2 * (1 - Polynomial.X) ∧
    eulerDetPoly (asaiPlusEnd (Matrix.diagonal (![Complex.I, -Complex.I] : Fin 2 → ℂ))
        (Matrix.diagonal (![Complex.I, -Complex.I] : Fin 2 → ℂ))) =
      (1 + Polynomial.X) ^ 3 * (1 - Polynomial.X) := by
  have huniq : offDiagPairs 2 = {(0, 1)} := by decide
  have hext : extSqPoly (![Complex.I, -Complex.I] : Fin 2 → ℂ) = 1 - Polynomial.X := by
    rw [extSqPoly_eq_prod, huniq, Finset.prod_singleton]
    simp
  have hsymm : symmSqPoly (![Complex.I, -Complex.I] : Fin 2 → ℂ) =
      (1 + Polynomial.X) ^ 2 * (1 - Polynomial.X) := by
    rw [symmSqPoly_eq_mul_extSqPoly, hext, Fin.prod_univ_two]
    simp [sq, sub_neg_eq_add]
  refine ⟨hext, hsymm, ?_⟩
  rw [eulerDetPoly_asaiPlus_diagonal, hsymm, hext]
  have hcomp : (1 - (Polynomial.X : ℂ[X])).comp (-Polynomial.X) = 1 + Polynomial.X := by
    simp [sub_neg_eq_add]
  rw [hcomp]
  ring

/-- Concrete $n = 1$ simple-pole switch over $\mathbb{Q}$: $(g_1, g_2) = (1, 1)$ gives
$\det(1 - X \mathrm{Asai}^+) = 1 - X$ and $\det(1 - X \mathrm{Asai}^-) = 1 + X$, whereas
$(g_1, g_2) = (-1, 1)$ swaps them to $1 + X$ and $1 - X$, both multiplying to $1 - X^2$. -/
theorem witness_rank_one_epsilon_switch_rat :
    eulerDetPoly (asaiPlusEnd (1 : Matrix (Fin 1) (Fin 1) ℚ) 1) = 1 - Polynomial.X ∧
    eulerDetPoly (asaiMinusEnd (1 : Matrix (Fin 1) (Fin 1) ℚ) 1) = 1 + Polynomial.X ∧
    eulerDetPoly (asaiPlusEnd (-1 : Matrix (Fin 1) (Fin 1) ℚ) 1) = 1 + Polynomial.X ∧
    eulerDetPoly (asaiMinusEnd (-1 : Matrix (Fin 1) (Fin 1) ℚ) 1) = 1 - Polynomial.X := by
  have hdiag : (1 : Matrix (Fin 1) (Fin 1) ℚ) = Matrix.diagonal (fun _ ↦ 1) := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  have hp1 : eulerDetPoly (asaiPlusEnd (1 : Matrix (Fin 1) (Fin 1) ℚ) 1) = 1 - Polynomial.X := by
    rw [hdiag, eulerDetPoly_asaiPlus_diagonal, symmSqPoly_eq_mul_extSqPoly]
    have hempty : offDiagPairs 1 = ∅ := by decide
    have hext1 : extSqPoly (fun _ : Fin 1 ↦ (1 : ℚ)) = 1 := by
      rw [extSqPoly_eq_prod, hempty, Finset.prod_empty]
    rw [hext1, mul_one, one_comp, mul_one, Fin.prod_univ_one]
    simp
  have hm1 : eulerDetPoly (asaiMinusEnd (1 : Matrix (Fin 1) (Fin 1) ℚ) 1) = 1 + Polynomial.X := by
    rw [asaiMinusEnd_eq_neg, eulerDetPoly_neg, hp1]
    simp [sub_neg_eq_add]
  have hp_neg : asaiPlusEnd (-1 : Matrix (Fin 1) (Fin 1) ℚ) 1 =
      asaiMinusEnd (1 : Matrix (Fin 1) (Fin 1) ℚ) 1 := by
    apply LinearMap.ext
    intro X
    simp
  have hm_neg : asaiMinusEnd (-1 : Matrix (Fin 1) (Fin 1) ℚ) 1 =
      asaiPlusEnd (1 : Matrix (Fin 1) (Fin 1) ℚ) 1 := by
    apply LinearMap.ext
    intro X
    simp
  exact ⟨hp1, hm1, hp_neg ▸ hm1, hm_neg ▸ hp1⟩

end ConcreteWitnesses

/-! ### 4. Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- Sharpness counterexample 1a (characteristic $2$ collapse): over $\mathrm{ZMod}\, 2$,
`symmMatSubmodule n (ZMod 2)` and `skewMatSubmodule n (ZMod 2)` coincide identically for all $n$. -/
theorem symmMatSubmodule_eq_skewMatSubmodule_zmod_two (n : ℕ) :
    symmMatSubmodule n (ZMod 2) = skewMatSubmodule n (ZMod 2) := by
  ext X
  simp only [mem_symmMatSubmodule, mem_skewMatSubmodule]
  have hneg : -X = X := Matrix.ext fun i j ↦ CharTwo.neg_eq (X i j)
  rw [hneg]

/-- Sharpness counterexample 1b: over $\mathrm{ZMod}\, 2$ for $n = 2$, the intersection
$\mathcal{S}^+_2(\mathbb{F}_2) \cap \mathcal{S}^-_2(\mathbb{F}_2)$ is $3$-dimensional, demonstrating
the necessity of $2 \in C^\times$ (`char C ≠ 2`) for direct-sum complementarity. -/
theorem finrank_inf_symm_skew_zmod_two :
    Module.finrank (ZMod 2) ↥(symmMatSubmodule 2 (ZMod 2) ⊓ skewMatSubmodule 2 (ZMod 2)) = 3 := by
  rw [← symmMatSubmodule_eq_skewMatSubmodule_zmod_two 2, inf_idem, finrank_symmMatSubmodule]

/-- Sharpness counterexample 1c: over $\mathrm{ZMod}\, 2$ for $n = 2$, the intersection of
`symmMatSubmodule` and `skewMatSubmodule` is non-trivial (`≠ ⊥`). -/
theorem inf_symm_skew_zmod_two_ne_bot :
    symmMatSubmodule 2 (ZMod 2) ⊓ skewMatSubmodule 2 (ZMod 2) ≠ ⊥ := by
  intro hbot
  have h := finrank_inf_symm_skew_zmod_two
  rw [hbot, finrank_bot] at h
  omega

/-- Sharpness counterexample 2a (twisted pair $g_1 \neq g_2$): for $g_1 = \mathrm{diag}(2, 1)$ and
$g_2 = I_2$ over $\mathbb{Q}$, the symmetric matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$
maps under `asaiPlusEnd g₁ g₂` to $\begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix} \notin
\mathcal{S}^+_2(\mathbb{Q})$, proving necessity of $g_1 = g_2$ for symmetric invariance. -/
theorem twisted_pair_not_mapsTo_symmMatSubmodule_rat :
    Matrix.of ![![(0 : ℚ), 1], ![1, 0]] ∈ symmMatSubmodule 2 ℚ ∧
    asaiPlusEnd (Matrix.diagonal (![2, 1] : Fin 2 → ℚ)) 1 (Matrix.of ![![(0 : ℚ), 1], ![1, 0]]) =
      Matrix.of ![![0, 2], ![1, 0]] ∧
    asaiPlusEnd (Matrix.diagonal (![2, 1] : Fin 2 → ℚ)) 1 (Matrix.of ![![(0 : ℚ), 1], ![1, 0]]) ∉
      symmMatSubmodule 2 ℚ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_symmMatSubmodule_iff_apply, Fin.forall_fin_two]
    simp [Fin.forall_fin_two]
  · rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp [Fin.forall_fin_two, asaiPlusEnd_apply, diagonal_mul]
  · rw [mem_symmMatSubmodule_iff_apply]
    intro hall
    have h01 := hall 0 1
    simp [asaiPlusEnd_apply, diagonal_mul] at h01

/-- Sharpness counterexample 2b: for the same twisted pair $g_1 = \mathrm{diag}(2, 1) \neq I_2 =
g_2$ over $\mathbb{Q}$, the skew-symmetric matrix `rotMat2 ℚ` maps under `asaiPlusEnd g₁ g₂`
outside `skewMatSubmodule 2 ℚ`, proving necessity of $g_1 = g_2$ for skew-symmetric invariance. -/
theorem twisted_pair_not_mapsTo_skewMatSubmodule_rat :
    rotMat2 ℚ ∈ skewMatSubmodule 2 ℚ ∧
    asaiPlusEnd (Matrix.diagonal (![2, 1] : Fin 2 → ℚ)) 1 (rotMat2 ℚ) ∉ skewMatSubmodule 2 ℚ := by
  refine ⟨rotMat2_mem_skewMatSubmodule ℚ, ?_⟩
  rw [mem_skewMatSubmodule_iff_apply]
  intro hall
  have h01 := hall 0 1
  simp [asaiPlusEnd_apply, rotMat2, diagonal_mul] at h01

end SharpnessCounterexamples

end AsaiTensorFactorization.GoldbergEllipticBlock

end
