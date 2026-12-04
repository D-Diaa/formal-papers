module

public import PaperLib.Combinatorics.Additive.QuadraticFourier.BinaryMatroid
public import PaperLib.Combinatorics.Additive.QuadraticFourier.DerivativeFourier

import Mathlib.Algebra.Order.Chebyshev

/-!
# Cauchy–Schwarz Matrix Doubling and Universal Gowers Uniformity Bounds

Develops the Cauchy–Schwarz minimal-vector matrix doubling inequality and the universal Gowers
uniformity bound $|\mathbb{E}_A(f)| \le \|f\|_{U^k}$ for nonzero binary matrices with pairwise
distinct columns of bounded Hamming weight:

1. **Cauchy–Schwarz matrix doubling**: `PaperLib.QuadraticFourier.doubledMatrix`, proving
   $|\mathbb{E}_A(f)| \le \sqrt{\mathbb{E}_{A'_v}(f)}$ for Boolean $f$.
2. **Gowers cube matrix & universal bound**: `PaperLib.QuadraticFourier.gowersCubeMatrix k`
   satisfying $\mathbb{E}_{A_k}(f) = \|f\|_{U^k}^{2^k}$, and $|\mathbb{E}_A(f)| \le \|f\|_{U^k}$
   for every nonzero binary matrix $A$ with pairwise distinct columns of Hamming weight at most $k$.

## Main definitions

* `PaperLib.QuadraticFourier.doubledMatrix`: doubled $(t + 1) \times 2 |\mathrm{supp}(v)|$
  binary matrix $A'_v$ obtained by repeating columns in $\mathrm{supp}(v)$ and appending bottom
  row $(1, \dots, 1 \mid 0, \dots, 0)$.
* `PaperLib.QuadraticFourier.colWeight`: column Hamming weight of a binary matrix.
* `PaperLib.QuadraticFourier.gowersCubeMatrix`: canonical $(k + 1) \times 2^k$ Gowers cube matrix
  $A_k$.

## Main results

* `PaperLib.QuadraticFourier.abs_f2MatrixAvg_le_sqrt_doubled`,
  `PaperLib.QuadraticFourier.f2MatrixAvg_le_sqrt_doubled`: nonnegativity of
  $\mathbb{E}_{A'_v}(f)$ and the Cauchy–Schwarz matrix doubling inequality.
* `PaperLib.QuadraticFourier.f2MatrixAvg_gowersCubeMatrix`: exact cube identity
  $\mathbb{E}_{A_k}(f) = \|f\|_{U^k}^{2^k}$ for $k \ge 1$.
* `PaperLib.QuadraticFourier.abs_f2MatrixAvg_le_realGowersNorm`: universal binary-matroid
  Gowers-norm inequality $|\mathbb{E}_A(f)| \le \|f\|_{U^k}$.

## References

* A. Samorodnitsky, *Low-degree tests at large distances*, Proceedings of the 39th Annual ACM
  Symposium on Theory of Computing (STOC 2007), 506–515. DOI: 10.1145/1250790.1250864.
* A. Samorodnitsky and L. Trevisan, *Gowers uniformity, influence of variables, and PCPs*,
  ACM Symposium on Theory of Computing (STOC 2006). DOI: 10.1145/1132516.1132519.
* W. T. Gowers, *A new proof of Szemerédi's theorem*, Geometric and Functional Analysis
  **11** (2001), 465–588. DOI: 10.1007/s00039-001-0332-9.
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.QuadraticFourier

section MatrixDoubling

private lemma zmod2_eq_zero_or_one' (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self' (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma mem_vecSupport_iff_eq_one' {m : ℕ} {v : Fin m → ZMod 2} {j : Fin m} :
    j ∈ vecSupport v ↔ v j = 1 := by
  rw [mem_vecSupport_iff]
  rcases zmod2_eq_zero_or_one' (v j) with h | h <;> simp [h]

private lemma expect_triple_rearrange {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (H : α → β → γ → ℝ) :
    (𝔼 p : α × β, 𝔼 w : γ, H p.1 p.2 w) = 𝔼 w : γ, 𝔼 x : α, 𝔼 z : β, H x z w := by
  simp_rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type, ← Finset.sum_div, div_div]
  have hnum :
      (∑ x : α, ∑ z : β, ∑ w : γ, H x z w) =
        ∑ w : γ, ∑ x : α, ∑ z : β, H x z w := by
    calc (∑ x : α, ∑ z : β, ∑ w : γ, H x z w)
        = ∑ x : α, ∑ w : γ, ∑ z : β, H x z w := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ w : γ, ∑ x : α, ∑ z : β, H x z w := Finset.sum_comm
  rw [hnum]
  congr 1
  ring

private lemma f2Deriv_eq_ma {n : ℕ} (y : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ℝ)
    (x : Fin n → ZMod 2) :
    f2Deriv y f x = f x * f (x + y) := rfl


/-- The doubled $(t + 1) \times 2 |\mathrm{supp}(v)|$ binary matrix $A'_v$ obtained by restricting
$A$ to $\mathrm{supp}(v)$ twice and appending bottom row $(1, \dots, 1 \mid 0, \dots, 0)$. -/
@[expose] noncomputable def doubledMatrix {t T : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2))
    (v : Fin T → ZMod 2) :
    Matrix (Fin (t + 1)) (Fin (2 * #(vecSupport v))) (ZMod 2) :=
  let s := #(vecSupport v)
  let eS : Fin s ≃ vecSupport v := (vecSupport v).equivFin.symm
  fun i j ↦
    Fin.lastCases
      (if j.1 < s then 1 else 0)
      (fun i₀ ↦ A i₀ (eS ⟨j.1 % s, Nat.mod_lt j.1 (by have hj := j.2; omega)⟩).1)
      i

/-- The bottom row of `doubledMatrix A v` is `1` on the first copy of $\mathrm{supp}(v)$ and `0`
on the second copy. -/
@[simp] theorem doubledMatrix_last {t T : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2))
    (v : Fin T → ZMod 2) (j : Fin (2 * #(vecSupport v))) :
    doubledMatrix A v (Fin.last t) j = if j.1 < #(vecSupport v) then 1 else 0 := by
  simp [doubledMatrix]

/-- Every non-bottom row of `doubledMatrix 0 v` vanishes identically. -/
@[simp] theorem doubledMatrix_zero_castSucc {t T : ℕ} (v : Fin T → ZMod 2) (i : Fin t)
    (j : Fin (2 * #(vecSupport v))) :
    doubledMatrix (0 : Matrix (Fin t) (Fin T) (ZMod 2)) v (Fin.castSucc i) j = 0 := by
  simp [doubledMatrix]

private lemma f2MatrixAvg_doubledMatrix_eq {t T n : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2))
    (v : Fin T → ZMod 2) (f : (Fin n → ZMod 2) → ℝ) :
    f2MatrixAvg (doubledMatrix A v) f =
      𝔼 y : Fin t → Fin n → ZMod 2, 𝔼 w : Fin n → ZMod 2,
        (∏ j ∈ vecSupport v, f ((∑ i : Fin t, A i j • y i) + w)) *
          (∏ j ∈ vecSupport v, f (∑ i : Fin t, A i j • y i)) := by
  let s := #(vecSupport v)
  let eS : Fin s ≃ vecSupport v := (vecSupport v).equivFin.symm
  let rowEqv : ((Fin t → Fin n → ZMod 2) × (Fin n → ZMod 2)) ≃
      (Fin (t + 1) → Fin n → ZMod 2) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun y' ↦ (Fin.init y', y' (Fin.last t))
      left_inv := fun ⟨y, w⟩ ↦ by ext <;> simp [Fin.init]
      right_inv := Fin.snoc_init_self }
  let colEqv : (Fin s ⊕ Fin s) ≃ Fin (2 * s) :=
    { toFun := Sum.elim
        (fun a ↦ ⟨a.1, by have ha := a.2; omega⟩)
        (fun b ↦ ⟨s + b.1, by have hb := b.2; omega⟩)
      invFun := fun j ↦
        if hj : j.1 < s then Sum.inl ⟨j.1, hj⟩
        else Sum.inr ⟨j.1 - s, by have := j.2; omega⟩
      left_inv := fun x ↦ by
        rcases x with a | b
        · simp [a.2]
        · have hnot : ¬ (s + b.1 < s) := by omega
          simp [hnot]
      right_inv := fun j ↦ by
        by_cases hj : j.1 < s
        · simp [hj]
        · simp only [hj, ↓reduceDIte, Sum.elim_inr]
          ext; dsimp; omega }
  rw [f2MatrixAvg_def]
  rw [← Fintype.expect_equiv rowEqv _ _ (fun _ ↦ rfl)]
  have hexp_split :
      (𝔼 p : (Fin t → Fin n → ZMod 2) × (Fin n → ZMod 2),
        ∏ j : Fin (2 * s), f (∑ i : Fin (t + 1), doubledMatrix A v i j • rowEqv p i)) =
      𝔼 y : Fin t → Fin n → ZMod 2, 𝔼 w : Fin n → ZMod 2,
        ∏ j : Fin (2 * s), f (∑ i : Fin (t + 1), doubledMatrix A v i j • rowEqv (y, w) i) := by
    simp_rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type]
    rw [← Finset.sum_div, div_div, mul_comm (Fintype.card (Fin n → ZMod 2) : ℝ)]
  rw [hexp_split]
  refine Finset.expect_congr rfl fun y _ ↦ Finset.expect_congr rfl fun w _ ↦ ?_
  rw [← Fintype.prod_equiv colEqv _ _ (fun _ ↦ rfl), Fintype.prod_sum_type]
  have hleft :
      (∏ a : Fin s, f (∑ i : Fin (t + 1), doubledMatrix A v i (colEqv (Sum.inl a)) •
          rowEqv (y, w) i)) =
        ∏ j ∈ vecSupport v, f ((∑ i : Fin t, A i j • y i) + w) := by
    have hterm : ∀ a : Fin s,
        (∑ i : Fin (t + 1), doubledMatrix A v i (colEqv (Sum.inl a)) • rowEqv (y, w) i) =
          (∑ i : Fin t, A i (eS a).1 • y i) + w := by
      intro a
      rw [Fin.sum_univ_castSucc]
      have htop : ∀ i : Fin t,
          doubledMatrix A v (Fin.castSucc i) (colEqv (Sum.inl a)) •
              rowEqv (y, w) (Fin.castSucc i) =
            A i (eS a).1 • y i := by
        intro i
        have hmod : a.1 % s = a.1 := Nat.mod_eq_of_lt a.2
        simp [doubledMatrix, colEqv, rowEqv, Fin.snoc_castSucc, hmod, s, eS]
      have hbot : doubledMatrix A v (Fin.last t) (colEqv (Sum.inl a)) •
          rowEqv (y, w) (Fin.last t) = w := by
        simp [doubledMatrix, colEqv, rowEqv, a.2, s]
      simp_rw [htop, hbot]
    simp_rw [hterm]
    rw [← Finset.prod_coe_sort (vecSupport v)]
    exact Fintype.prod_equiv eS _ _ fun _ ↦ rfl
  have hright :
      (∏ b : Fin s, f (∑ i : Fin (t + 1), doubledMatrix A v i (colEqv (Sum.inr b)) •
          rowEqv (y, w) i)) =
        ∏ j ∈ vecSupport v, f (∑ i : Fin t, A i j • y i) := by
    have hterm : ∀ b : Fin s,
        (∑ i : Fin (t + 1), doubledMatrix A v i (colEqv (Sum.inr b)) • rowEqv (y, w) i) =
          ∑ i : Fin t, A i (eS b).1 • y i := by
      intro b
      rw [Fin.sum_univ_castSucc]
      have htop : ∀ i : Fin t,
          doubledMatrix A v (Fin.castSucc i) (colEqv (Sum.inr b)) •
              rowEqv (y, w) (Fin.castSucc i) =
            A i (eS b).1 • y i := by
        intro i
        have hmod : (s + b.1) % s = b.1 := by
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt b.2]
        simp [doubledMatrix, colEqv, rowEqv, Fin.snoc_castSucc, hmod, s, eS]
      have hbot : doubledMatrix A v (Fin.last t) (colEqv (Sum.inr b)) •
          rowEqv (y, w) (Fin.last t) = 0 := by
        have hnot : ¬ (s + b.1 < s) := by omega
        simp [doubledMatrix, colEqv, rowEqv, hnot, s]
      simp_rw [htop, hbot, add_zero]
    simp_rw [hterm]
    rw [← Finset.prod_coe_sort (vecSupport v)]
    exact Fintype.prod_equiv eS _ _ fun _ ↦ rfl
  rw [hleft, hright]

private lemma expect_sq_ge_sq_expect {α : Type*} [Fintype α] [Nonempty α] (Z : α → ℝ) :
    (𝔼 x : α, Z x) ^ 2 ≤ 𝔼 x : α, Z x ^ 2 := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  have hN_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_pow, div_le_div_iff₀ (pow_pos hN_pos 2) hN_pos]
  calc (∑ x : α, Z x) ^ 2 * Fintype.card α
      ≤ ((Fintype.card α : ℝ) * ∑ x : α, Z x ^ 2) * Fintype.card α := by
        gcongr
        simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset α)) (f := Z)
    _ = (∑ x : α, Z x ^ 2) * (Fintype.card α : ℝ) ^ 2 := by ring

private lemma expect_pow_two_pow_ge {α : Type*} [Fintype α] [Nonempty α] {X : α → ℝ}
    (hX : ∀ x, 0 ≤ X x) :
    ∀ m : ℕ, (𝔼 x : α, X x) ^ (2 ^ m) ≤ 𝔼 x : α, X x ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
    have ih := expect_pow_two_pow_ge hX m
    have hnn : 0 ≤ 𝔼 x : α, X x := by
      rw [Fintype.expect_eq_sum_div_card]
      exact div_nonneg (Finset.sum_nonneg fun x _ ↦ hX x) (Nat.cast_nonneg _)
    calc (𝔼 x : α, X x) ^ (2 ^ (m + 1))
        = ((𝔼 x : α, X x) ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (𝔼 x : α, X x ^ (2 ^ m)) ^ 2 := pow_le_pow_left₀ (pow_nonneg hnn _) ih 2
      _ ≤ 𝔼 x : α, (X x ^ (2 ^ m)) ^ 2 := expect_sq_ge_sq_expect _
      _ = 𝔼 x : α, X x ^ (2 ^ (m + 1)) := by
          refine Finset.expect_congr rfl fun x _ ↦ by rw [← pow_mul, ← pow_succ]

private def rowShearEquiv {t n : ℕ} (c₀ : Fin t → ZMod 2) (iStar : Fin t) :
    (({i : Fin t // i ≠ iStar} → Fin n → ZMod 2) × (Fin n → ZMod 2)) ≃
      (Fin t → Fin n → ZMod 2) :=
  { toFun := fun ⟨yR, u⟩ i ↦ if h : i = iStar then u else yR ⟨i, h⟩ + c₀ i • u
    invFun := fun y ↦ (fun r ↦ y r.1 + c₀ r.1 • y iStar, y iStar)
    left_inv := fun ⟨yR, u⟩ ↦ by
      ext r m
      · simp only [r.2, ↓reduceDIte, Pi.add_apply, Pi.smul_apply]
        rw [add_assoc, zmod2_add_self', add_zero]
      · simp
    right_inv := fun y ↦ by
      ext i m
      by_cases h : i = iStar
      · subst h; simp
      · simp only [h, ↓reduceDIte, Pi.add_apply, Pi.smul_apply]
        rw [add_assoc, zmod2_add_self', add_zero] }

private lemma sum_rowShearEquiv_eq {t T n : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2))
    {v : Fin T → ZMod 2} {c₀ : Fin t → ZMod 2} (hc₀ : A.vecMulLinear c₀ = v)
    {iStar : Fin t} (hciStar : c₀ iStar = 1)
    (yR : {i : Fin t // i ≠ iStar} → Fin n → ZMod 2) (u : Fin n → ZMod 2) (j : Fin T) :
    (∑ i : Fin t, A i j • rowShearEquiv c₀ iStar (yR, u) i) =
      (∑ r : {i : Fin t // i ≠ iStar}, A r.1 j • yR r) + v j • u := by
  let Rest := {i : Fin t // i ≠ iStar}
  let shearEquiv := rowShearEquiv (n := n) c₀ iStar
  let L : Fin n → ZMod 2 := ∑ r : Rest, A r.1 j • yR r
  have hsplit : (∑ i : Fin t, A i j • shearEquiv (yR, u) i) =
      A iStar j • shearEquiv (yR, u) iStar +
        ∑ i ∈ Finset.univ.erase iStar, A i j • shearEquiv (yR, u) i :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iStar)).symm
  have herase :
      (∑ i ∈ Finset.univ.erase iStar, A i j • shearEquiv (yR, u) i) =
        ∑ r : Rest, A r.1 j • (yR r + c₀ r.1 • u) := by
    refine Finset.sum_bij (fun i hi ↦ (⟨i, Finset.ne_of_mem_erase hi⟩ : Rest))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ congrArg Subtype.val h)
      (fun r _ ↦ ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
      (fun i hi ↦ ?_)
    have hne : i ≠ iStar := Finset.ne_of_mem_erase hi
    simp [shearEquiv, rowShearEquiv, hne]
  have hvj : v j = c₀ iStar * A iStar j + ∑ r : Rest, c₀ r.1 * A r.1 j := by
    rw [← hc₀]
    change (∑ i : Fin t, c₀ i * A i j) = _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iStar)]
    congr 1
    exact Finset.sum_bij (fun i hi ↦ (⟨i, Finset.ne_of_mem_erase hi⟩ : Rest))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun r _ ↦ ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsplit, herase]
  have hstar : shearEquiv (yR, u) iStar = u := by simp [shearEquiv, rowShearEquiv]
  rw [hstar]
  have hexpand : (∑ r : Rest, A r.1 j • (yR r + c₀ r.1 • u)) =
      L + (∑ r : Rest, c₀ r.1 * A r.1 j) • u := by
    simp_rw [smul_add, smul_smul, mul_comm (A _ j) (c₀ _)]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [hexpand, hvj, hciStar, one_mul, add_smul]
  abel

/-- **Cauchy–Schwarz Matrix Doubling Inequality**: for any nonzero $v \in \mathrm{rowSpace}(A)$
and any Boolean function $f : \mathbb{F}_2^n \to \{-1, 1\}$, $\mathbb{E}_{A'_v}(f) \ge 0$ and
$|\mathbb{E}_A(f)| \le \sqrt{\mathbb{E}_{A'_v}(f)}$. -/
theorem abs_f2MatrixAvg_le_sqrt_doubled {t T n : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2))
    {v : Fin T → ZMod 2} (hv_mem : v ∈ rowSpace A) (hv_ne : v ≠ 0)
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsF2BoolFun f) :
    0 ≤ f2MatrixAvg (doubledMatrix A v) f ∧
      |f2MatrixAvg A f| ≤ Real.sqrt (f2MatrixAvg (doubledMatrix A v) f) := by
  rcases hv_mem with ⟨c₀, hc₀⟩
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hv_ne (by rw [← hc₀, h0]; simp)
  obtain ⟨iStar, hiStar⟩ := Function.ne_iff.mp hc₀_ne
  have hciStar : c₀ iStar = 1 := by
    rcases zmod2_eq_zero_or_one' (c₀ iStar) with h0 | h1
    · exact absurd h0 hiStar
    · exact h1
  let Rest := {i : Fin t // i ≠ iStar}
  let shearEquiv := rowShearEquiv (n := n) c₀ iStar
  let L (j : Fin T) (yR : Rest → Fin n → ZMod 2) : Fin n → ZMod 2 :=
    ∑ r : Rest, A r.1 j • yR r
  have hcol_shear : ∀ (yR : Rest → Fin n → ZMod 2) (u : Fin n → ZMod 2) (j : Fin T),
      (∑ i : Fin t, A i j • shearEquiv (yR, u) i) = L j yR + v j • u :=
    fun yR u j ↦ sum_rowShearEquiv_eq A hc₀ hciStar yR u j
  -- Express `f2MatrixAvg A f = 𝔼 yR, F yR * G yR` where `F yR ^ 2 = 1`:
  let F (yR : Rest → Fin n → ZMod 2) : ℝ :=
    ∏ j ∈ (vecSupport v)ᶜ, f (L j yR)
  let G (yR : Rest → Fin n → ZMod 2) : ℝ :=
    𝔼 u : Fin n → ZMod 2, ∏ j ∈ vecSupport v, f (L j yR + u)
  have hAvg_FG : f2MatrixAvg A f = 𝔼 yR : Rest → Fin n → ZMod 2, F yR * G yR := by
    rw [f2MatrixAvg_def]
    rw [← Fintype.expect_equiv shearEquiv _ _ (fun _ ↦ rfl)]
    have hprod_exp :
        (𝔼 p : (Rest → Fin n → ZMod 2) × (Fin n → ZMod 2),
          ∏ j : Fin T, f (∑ i : Fin t, A i j • shearEquiv p i)) =
        𝔼 yR : Rest → Fin n → ZMod 2, 𝔼 u : Fin n → ZMod 2,
          ∏ j : Fin T, f (L j yR + v j • u) := by
      simp_rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
        Fintype.sum_prod_type, hcol_shear]
      rw [← Finset.sum_div, div_div, mul_comm (Fintype.card (Fin n → ZMod 2) : ℝ)]
    rw [hprod_exp]
    refine Finset.expect_congr rfl fun yR _ ↦ ?_
    have hpart : ∀ u : Fin n → ZMod 2,
        (∏ j : Fin T, f (L j yR + v j • u)) =
          F yR * ∏ j ∈ vecSupport v, f (L j yR + u) := by
      intro u
      rw [← Finset.prod_compl_mul_prod (vecSupport v)]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hvj0 : v j = 0 := by
          rw [Finset.mem_compl, mem_vecSupport_iff, not_not] at hj; exact hj
        rw [hvj0, zero_smul, add_zero]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hvj1 : v j = 1 := mem_vecSupport_iff_eq_one'.mp hj
        rw [hvj1, one_smul]
    simp_rw [hpart]
    dsimp only [G]
    simp_rw [Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, mul_div_assoc]
  -- Also identify `𝔼 yR, G yR ^ 2 = f2MatrixAvg (doubledMatrix A v) f`!
  have hG_sq_eq :
      (𝔼 yR : Rest → Fin n → ZMod 2, G yR ^ 2) = f2MatrixAvg (doubledMatrix A v) f := by
    rw [f2MatrixAvg_doubledMatrix_eq]
    -- Reindex `y : Fin t → _` on RHS along `shearEquiv`!
    rw [← Fintype.expect_equiv shearEquiv
      (fun p ↦ 𝔼 w : Fin n → ZMod 2,
        (∏ j ∈ vecSupport v, f ((∑ i : Fin t, A i j • shearEquiv p i) + w)) *
          (∏ j ∈ vecSupport v, f (∑ i : Fin t, A i j • shearEquiv p i)))
      _ (fun _ ↦ rfl)]
    have hsplit_rhs :
        (𝔼 p : (Rest → Fin n → ZMod 2) × (Fin n → ZMod 2),
          𝔼 w : Fin n → ZMod 2,
            (∏ j ∈ vecSupport v, f ((∑ i : Fin t, A i j • shearEquiv p i) + w)) *
              (∏ j ∈ vecSupport v, f (∑ i : Fin t, A i j • shearEquiv p i))) =
        𝔼 yR : Rest → Fin n → ZMod 2, 𝔼 u₂ : Fin n → ZMod 2, 𝔼 w : Fin n → ZMod 2,
          (∏ j ∈ vecSupport v, f (L j yR + u₂ + w)) *
            (∏ j ∈ vecSupport v, f (L j yR + u₂)) := by
      have hterm : ∀ (yR : Rest → Fin n → ZMod 2) (u₂ w : Fin n → ZMod 2),
          (∏ j ∈ vecSupport v, f ((∑ i : Fin t, A i j • shearEquiv (yR, u₂) i) + w)) *
            (∏ j ∈ vecSupport v, f (∑ i : Fin t, A i j • shearEquiv (yR, u₂) i)) =
          (∏ j ∈ vecSupport v, f (L j yR + u₂ + w)) *
            (∏ j ∈ vecSupport v, f (L j yR + u₂)) := by
        intro yR u₂ w
        congr 1 <;>
          (refine Finset.prod_congr rfl fun j hj ↦ ?_;
           rw [hcol_shear, mem_vecSupport_iff_eq_one'.mp hj, one_smul])
      simp_rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
        Fintype.sum_prod_type]
      rw [← Finset.sum_div, div_div, mul_comm (Fintype.card (Fin n → ZMod 2) : ℝ)]
      congr 1
      refine Finset.sum_congr rfl fun yR _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
      congr 1
      exact Finset.sum_congr rfl fun w _ ↦ hterm yR u₂ w
    rw [hsplit_rhs]
    refine Finset.expect_congr rfl fun yR _ ↦ ?_
    dsimp [G]
    -- Show `(𝔼 u₁, P u₁) ^ 2 = 𝔼 u₂, 𝔼 w, P (u₂ + w) * P u₂`!
    let P (u : Fin n → ZMod 2) : ℝ := ∏ j ∈ vecSupport v, f (L j yR + u)
    have hshift : ∀ u₂ : Fin n → ZMod 2,
        (𝔼 w : Fin n → ZMod 2,
          (∏ j ∈ vecSupport v, f (L j yR + u₂ + w)) * P u₂) =
        (𝔼 u₁ : Fin n → ZMod 2, P u₁) * P u₂ := by
      intro u₂
      have h1 : (𝔼 w : Fin n → ZMod 2,
          (∏ j ∈ vecSupport v, f (L j yR + u₂ + w)) * P u₂) =
          (𝔼 w : Fin n → ZMod 2, P (u₂ + w)) * P u₂ := by
        simp_rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_mul, div_mul_eq_mul_div]
        congr 2
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        dsimp [P]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [add_assoc]
      rw [h1]
      congr 1
      exact Fintype.expect_equiv (Equiv.addLeft u₂) _ _ fun _ ↦ rfl
    change (𝔼 u : Fin n → ZMod 2, P u) ^ 2 =
      𝔼 u₂ : Fin n → ZMod 2, 𝔼 w : Fin n → ZMod 2,
        (∏ j ∈ vecSupport v, f (L j yR + u₂ + w)) * P u₂
    simp_rw [hshift, Fintype.expect_eq_sum_div_card]
    rw [← Finset.mul_sum, sq, mul_div_assoc]
  have hnonneg : 0 ≤ f2MatrixAvg (doubledMatrix A v) f := by
    rw [← hG_sq_eq, Fintype.expect_eq_sum_div_card]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  refine ⟨hnonneg, ?_⟩
  have hF_abs : ∀ yR, |F yR| = 1 := by
    intro yR
    dsimp [F]
    rw [Finset.abs_prod]
    simp_rw [hf.abs_eq_one]
    simp
  have habs_le : |f2MatrixAvg A f| ≤ 𝔼 yR : Rest → Fin n → ZMod 2, |G yR| := by
    rw [hAvg_FG, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
      Nat.abs_cast]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun yR _ ↦ ?_
    rw [abs_mul, hF_abs, one_mul]
  have hsq_le : |f2MatrixAvg A f| ^ 2 ≤ f2MatrixAvg (doubledMatrix A v) f := by
    calc |f2MatrixAvg A f| ^ 2
        ≤ (𝔼 yR : Rest → Fin n → ZMod 2, |G yR|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ ≤ 𝔼 yR : Rest → Fin n → ZMod 2, |G yR| ^ 2 := expect_sq_ge_sq_expect _
      _ = 𝔼 yR : Rest → Fin n → ZMod 2, G yR ^ 2 := by simp_rw [sq_abs]
      _ = f2MatrixAvg (doubledMatrix A v) f := hG_sq_eq
  exact Real.le_sqrt_of_sq_le hsq_le

/-- Signed corollary of `abs_f2MatrixAvg_le_sqrt_doubled` matching
$\mathbb{E}_A(f) \le \sqrt{\mathbb{E}_{A'_v}(f)}$ for minimal nonzero row-space vectors $v$. -/
theorem f2MatrixAvg_le_sqrt_doubled {t T n : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2))
    {v : Fin T → ZMod 2} (hmin : IsMinimalRowVec A v)
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsF2BoolFun f) :
    f2MatrixAvg A f ≤ Real.sqrt (f2MatrixAvg (doubledMatrix A v) f) :=
  (le_abs_self _).trans (abs_f2MatrixAvg_le_sqrt_doubled A hmin.1 hmin.2.1 hf).2

/-- Hamming weight (number of nonzero entries) of column $j$ of $A$. -/
@[expose] def colWeight {t T : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2)) (j : Fin T) : ℕ :=
  #(Finset.univ.filter fun i ↦ A i j ≠ 0)

/-- Every column of the zero matrix has Hamming weight `0`. -/
@[simp] theorem colWeight_zero {t T : ℕ} (j : Fin T) :
    colWeight (0 : Matrix (Fin t) (Fin T) (ZMod 2)) j = 0 := by
  simp [colWeight]

/-- Every column of a $0$-row matrix has Hamming weight `0`. -/
@[simp] theorem colWeight_zero_rows {T : ℕ} (A : Matrix (Fin 0) (Fin T) (ZMod 2)) (j : Fin T) :
    colWeight A j = 0 := by
  simp [colWeight]

/-- Column reindexing commutes with `colWeight`. -/
@[simp] theorem colWeight_submatrix_id {t T T' : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2))
    (σ : Fin T' → Fin T) (j : Fin T') :
    colWeight (A.submatrix id σ) j = colWeight A (σ j) := rfl

/-- The Hamming weight of any column of a $t \times T$ binary matrix is at most $t$. -/
theorem colWeight_le {t T : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2)) (j : Fin T) :
    colWeight A j ≤ t :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin t)

/-- A column has Hamming weight `0` if and only if all its entries vanish. -/
theorem colWeight_eq_zero_iff {t T : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2)) (j : Fin T) :
    colWeight A j = 0 ↔ ∀ i : Fin t, A i j = 0 := by
  simp [colWeight, Finset.filter_eq_empty_iff]

/-- Canonical $(k + 1) \times 2^k$ Gowers cube matrix $A_k$, whose last row is all-$1$ and whose
top $k$ rows enumerate all $2^k$ binary vectors in $\mathbb{F}_2^k$. -/
@[expose] noncomputable def gowersCubeMatrix (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin (2 ^ k)) (ZMod 2) :=
  let e : Fin (2 ^ k) ≃ (Fin k → Bool) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  fun i j ↦
    Fin.lastCases 1 (fun a ↦ if e j a then 1 else 0) i

/-- The bottom row of `gowersCubeMatrix k` is identically `1`. -/
@[simp] theorem gowersCubeMatrix_last (k : ℕ) (j : Fin (2 ^ k)) :
    gowersCubeMatrix k (Fin.last k) j = 1 := by
  simp [gowersCubeMatrix]

/-- Evaluating `f2MatrixAvg` on `gowersCubeMatrix k` ($k \ge 1$) yields $\|f\|_{U^k}^{2^k}$. -/
theorem f2MatrixAvg_gowersCubeMatrix {k n : ℕ} (hk : 1 ≤ k) (f : (Fin n → ZMod 2) → ℝ) :
    f2MatrixAvg (gowersCubeMatrix k) f = realGowersNorm k f ^ (2 ^ k) := by
  rw [realGowersNorm_pow_two_pow hk]
  let eCol : Fin (2 ^ k) ≃ (Fin k → Bool) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let eRow : ((Fin k → Fin n → ZMod 2) × (Fin n → ZMod 2)) ≃
      (Fin (k + 1) → Fin n → ZMod 2) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun y ↦ (Fin.init y, y (Fin.last k))
      left_inv := fun ⟨h, x⟩ ↦ by ext <;> simp [Fin.init]
      right_inv := Fin.snoc_init_self }
  rw [f2MatrixAvg_def]
  rw [← Fintype.expect_equiv eRow _ _ (fun _ ↦ rfl)]
  simp_rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type]
  rw [← Finset.sum_div, div_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  refine Fintype.prod_equiv eCol _ _ fun j ↦ ?_
  congr 1
  rw [Fin.sum_univ_castSucc]
  have hbot : gowersCubeMatrix k (Fin.last k) j • eRow (h, x) (Fin.last k) = x := by
    simp [gowersCubeMatrix, eRow]
  have htop : (∑ a : Fin k, gowersCubeMatrix k (Fin.castSucc a) j •
      eRow (h, x) (Fin.castSucc a)) = AddCommGroup.cubeShift (eCol j) h := by
    rw [AddCommGroup.cubeShift_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have heRow : eRow (h, x) (Fin.castSucc a) = h a := by simp [eRow]
    have hgcm : gowersCubeMatrix k (Fin.castSucc a) j = if eCol j a then 1 else 0 := by
      simp [gowersCubeMatrix, eCol]
    rw [heRow, hgcm]
    cases eCol j a <;> simp
  rw [hbot, htop, add_comm]

private lemma abs_f2MatrixAvg_le_realGowersNorm_one :
    ∀ {t T n : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2)),
      A ≠ 0 →
      Function.Injective (fun j : Fin T ↦ fun i : Fin t ↦ A i j) →
      (∀ j : Fin T, colWeight A j ≤ 1) →
      ∀ {f : (Fin n → ZMod 2) → ℝ}, IsF2BoolFun f →
        |f2MatrixAvg A f| ≤ realGowersNorm 1 f := by
  intro t T n A hA_ne hcol_inj hwt f hf
  obtain ⟨r, ι, hfull, hrow_eq, havg_eq⟩ := exists_submatrix_hasFullRowRank_f2MatrixAvg_eq A
  set A_I := A.submatrix ι id
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr0' : r = 0 := by omega
    subst hr0'
    apply hA_ne
    ext i j
    have hmem : (fun j' ↦ A i j') ∈ rowSpace A :=
      ⟨Pi.single i 1, by ext j'; simp [Matrix.vecMul]⟩
    rw [← hrow_eq] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc0 : c = 0 := Subsingleton.elim _ _
    simpa [hc0] using (congrFun hc j).symm
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  let row₀ : Fin T → ZMod 2 := fun j ↦ A_I 0 j
  have hrow₀_mem : row₀ ∈ rowSpace A_I :=
    ⟨Pi.single 0 1, by ext j; simp [Matrix.vecMul, row₀]⟩
  have hrow₀_ne : row₀ ≠ 0 := by
    intro h0
    have h1 : A_I.vecMulLinear (Pi.single 0 1) = A_I.vecMulLinear 0 := by
      ext j; simpa [Matrix.vecMul, row₀] using congrFun h0 j
    have heq := hfull h1
    exact absurd (congrFun heq 0) (by simp)
  -- Every column `j ∈ vecSupport row₀` has `A (ι 0) j = 1`; since `colWeight A j ≤ 1`,
  -- `A (ι (Fin.succ a)) j = 0` for all `a : Fin m` AND `#(vecSupport row₀) = 1`!
  have hrest_zero : ∀ j ∈ vecSupport row₀, ∀ a : Fin m, A_I (Fin.succ a) j = 0 := by
    intro j hj a
    by_contra hne0
    have h0_in : ι 0 ∈ Finset.univ.filter (fun i ↦ A i j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_vecSupport_iff.mp hj⟩
    have ha_in : ι (Fin.succ a) ∈ Finset.univ.filter (fun i ↦ A i j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩
    have hne_idx : ι 0 ≠ ι (Fin.succ a) := fun h ↦
      Fin.succ_ne_zero a (ι.injective h).symm
    have h2_le : 2 ≤ colWeight A j :=
      Finset.one_lt_card.mpr ⟨ι 0, h0_in, ι (Fin.succ a), ha_in, hne_idx⟩
    have hle1 := hwt j
    omega
  have hsupp_card : #(vecSupport row₀) = 1 := by
    have hpos : 0 < #(vecSupport row₀) :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
        (mt vecSupport_eq_empty_iff.mp hrow₀_ne))
    by_contra hne1
    have hgt1 : 1 < #(vecSupport row₀) := by omega
    rcases Finset.one_lt_card.mp hgt1 with ⟨j₁, hj₁, j₂, hj₂, hj12⟩
    apply hj12
    apply hcol_inj
    -- Two columns of `A_I` agree on row `0` (both `1`) and rows `succ a` (both `0`), hence agree
    -- on `rowSpace A_I = rowSpace A`, hence agree on all rows of `A`!
    have hA_I_eq : ∀ b : Fin (m + 1), A_I b j₁ = A_I b j₂ := by
      intro b
      refine Fin.cases ?_ ?_ b
      · change row₀ j₁ = row₀ j₂
        rw [mem_vecSupport_iff_eq_one'.mp hj₁, mem_vecSupport_iff_eq_one'.mp hj₂]
      · intro a
        rw [hrest_zero j₁ hj₁ a, hrest_zero j₂ hj₂ a]
    ext i
    dsimp only
    have hrow_i : (fun j ↦ A i j) ∈ rowSpace A_I := by
      rw [hrow_eq]; exact ⟨Pi.single i 1, by ext j; simp [Matrix.vecMul]⟩
    rcases hrow_i with ⟨c, hc⟩
    rw [Matrix.vecMulLinear_apply] at hc
    have h1 := congrFun hc j₁
    have h2 := congrFun hc j₂
    dsimp [Matrix.vecMul, dotProduct] at h1 h2
    rw [← h1, ← h2]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hA_I_eq b]
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hsupp_card
  have hj₀_mem : j₀ ∈ vecSupport row₀ := by rw [hj₀_eq]; simp
  have hdoub := (abs_f2MatrixAvg_le_sqrt_doubled A_I hrow₀_mem hrow₀_ne hf).2
  rw [havg_eq] at hdoub
  have hdoub_val : f2MatrixAvg (doubledMatrix A_I row₀) f = realGowersNorm 1 f ^ 2 := by
    rw [f2MatrixAvg_doubledMatrix_eq, hj₀_eq]
    simp only [Finset.prod_singleton]
    have hsum_j₀ : ∀ y : Fin (m + 1) → Fin n → ZMod 2,
        (∑ b : Fin (m + 1), A_I b j₀ • y b) = y 0 := by
      intro y
      rw [Fin.sum_univ_succ]
      have h01 : A_I 0 j₀ = 1 := mem_vecSupport_iff_eq_one'.mp hj₀_mem
      have hrest : (∑ a : Fin m, A_I (Fin.succ a) j₀ • y (Fin.succ a)) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [hrest_zero j₀ hj₀_mem a, zero_smul]
      rw [h01, one_smul, hrest, add_zero]
    simp_rw [hsum_j₀]
    -- Now `𝔼 y : Fin (m + 1) → _, 𝔼 w, f (y 0 + w) * f (y 0) = 𝔼 x, 𝔼 w, f (x + w) * f x`!
    let split0 : ((Fin n → ZMod 2) × (Fin m → Fin n → ZMod 2)) ≃
        (Fin (m + 1) → Fin n → ZMod 2) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun y ↦ (y 0, Fin.tail y)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := Fin.cons_self_tail }
    rw [← Fintype.expect_equiv split0 _ _ (fun _ ↦ rfl)]
    have hexp_drop :
        (𝔼 p : (Fin n → ZMod 2) × (Fin m → Fin n → ZMod 2),
          𝔼 w : Fin n → ZMod 2, f (split0 p 0 + w) * f (split0 p 0)) =
        𝔼 x : Fin n → ZMod 2, 𝔼 w : Fin n → ZMod 2, f (x + w) * f x := by
      have h0 : ∀ p, split0 p 0 = p.1 := fun _ ↦ rfl
      simp_rw [h0, Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
        Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hM_pos : (0 : ℝ) < Fintype.card (Fin m → Fin n → ZMod 2) :=
        Nat.cast_pos.mpr Fintype.card_pos
      rw [← Finset.mul_sum, mul_comm (Fintype.card (Fin n → ZMod 2) : ℝ),
        mul_div_mul_left _ _ hM_pos.ne']
    rw [hexp_drop, realGowersNorm_one_eq_abs_expect, sq_abs]
    simp_rw [Fintype.expect_eq_sum_div_card]
    have hshift_w : ∀ x : Fin n → ZMod 2,
        (∑ w : Fin n → ZMod 2, f (x + w) * f x) =
          (∑ z : Fin n → ZMod 2, f z) * f x := by
      intro x
      rw [← Finset.sum_mul]
      congr 1
      exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
    simp_rw [hshift_w, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  rw [hdoub_val, Real.sqrt_sq (realGowersNorm_nonneg le_rfl f)] at hdoub
  exact hdoub

private lemma abs_f2MatrixAvg_le_realGowersNorm_conclude {k : ℕ} (hk : 1 ≤ k)
    (ih : ∀ {t T n : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2)),
      A ≠ 0 →
      Function.Injective (fun j : Fin T ↦ fun i : Fin t ↦ A i j) →
      (∀ j : Fin T, colWeight A j ≤ k) →
      ∀ {f : (Fin n → ZMod 2) → ℝ}, IsF2BoolFun f →
        |f2MatrixAvg A f| ≤ realGowersNorm k f)
    {t T m s n : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2))
    (A_I : Matrix (Fin (m + 1)) (Fin T) (ZMod 2))
    (row₀ : Fin T → ZMod 2) (hrow₀_mem : row₀ ∈ rowSpace A_I) (hrow₀_ne : row₀ ≠ 0)
    (havg_eq : ∀ {n : ℕ} (f : (Fin n → ZMod 2) → ℝ), f2MatrixAvg A_I f = f2MatrixAvg A f)
    (hs_pos : 0 < s) (B' : Matrix (Fin m) (Fin s) (ZMod 2))
    (hB'_col_inj : Function.Injective (fun q : Fin s ↦ fun a : Fin m ↦ B' a q))
    (hB'_wt : ∀ q : Fin s, colWeight B' q ≤ k)
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsF2BoolFun f)
    (hdoub_B' : f2MatrixAvg (doubledMatrix A_I row₀) f =
      𝔼 w : Fin n → ZMod 2, 𝔼 x : Fin n → ZMod 2,
        f2MatrixAvg B' (fun u ↦ f2Deriv w f (x + u))) :
    |f2MatrixAvg A f| ≤ realGowersNorm (k + 1) f := by
  have hdoub := (abs_f2MatrixAvg_le_sqrt_doubled A_I hrow₀_mem hrow₀_ne hf).2
  rw [havg_eq] at hdoub
  by_cases hB'0 : B' = 0
  · -- When `B' = 0`, distinctness of columns forces `s = 1`, giving `realGowersNorm 1 f ^ 2`!
    have hs1 : s = 1 := by
      by_contra hne1
      have hgt1 : 1 < s := by omega
      let q₀ : Fin s := ⟨0, hs_pos⟩
      let q₁ : Fin s := ⟨1, hgt1⟩
      have h01 : q₀ ≠ q₁ := by intro h; exact absurd (congrArg Fin.val h) (by simp [q₀, q₁])
      apply h01
      apply hB'_col_inj
      ext a; simp [hB'0]
    have hB'_eval : ∀ (w x : Fin n → ZMod 2),
        f2MatrixAvg B' (fun u ↦ f2Deriv w f (x + u)) = f2Deriv w f x := by
      intro w x
      rw [f2MatrixAvg_def]
      have hprod1 : ∀ z : Fin m → Fin n → ZMod 2,
          (∏ q : Fin s, f2Deriv w f (x + ∑ a : Fin m, B' a q • z a)) = f2Deriv w f x := by
        intro z
        have huniq : Unique (Fin s) :=
          { default := ⟨0, hs_pos⟩
            uniq := fun q ↦ by ext; dsimp; have hq := q.2; omega }
        have _ : Unique (Fin s) := huniq
        rw [Fintype.prod_unique]
        simp [hB'0]
      simp_rw [hprod1]
      simp
    have hval1 : f2MatrixAvg (doubledMatrix A_I row₀) f = realGowersNorm 1 f ^ 2 := by
      rw [hdoub_B']
      simp_rw [hB'_eval, f2Deriv_eq_ma, realGowersNorm_one_eq_abs_expect, sq_abs,
        Fintype.expect_eq_sum_div_card]
      rw [← Finset.sum_div, Finset.sum_comm]
      have hshift_w : ∀ x : Fin n → ZMod 2,
          (∑ w : Fin n → ZMod 2, f x * f (x + w)) =
            f x * ∑ z : Fin n → ZMod 2, f z := by
        intro x
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
      simp_rw [hshift_w, ← Finset.sum_mul]
      ring
    have hmono := realGowersNorm_mono (d₁ := 1) (d₂ := k + 1) le_rfl (by omega) f
    rw [hval1, Real.sqrt_sq (realGowersNorm_nonneg le_rfl f)] at hdoub
    exact hdoub.trans hmono
  · -- When `B' ≠ 0`, apply the induction hypothesis at `k` to each `B'` average!
    have hterm_le : ∀ (w x : Fin n → ZMod 2),
        f2MatrixAvg B' (fun u ↦ f2Deriv w f (x + u)) ≤
          realGowersNorm k (f2Deriv w f) := by
      intro w x
      have hf_shift : IsF2BoolFun (fun u ↦ f2Deriv w f (x + u)) :=
        fun u ↦ (hf.f2Deriv w) (x + u)
      have hih := ih B' hB'0 hB'_col_inj hB'_wt hf_shift
      have htr : realGowersNorm k (fun u ↦ f2Deriv w f (x + u)) =
          realGowersNorm k (f2Deriv w f) := by
        have hcomm_fn : (fun u ↦ f2Deriv w f (x + u)) = (fun u ↦ f2Deriv w f (u + x)) := by
          ext u; rw [add_comm]
        rw [hcomm_fn, realGowersNorm_translate]
      exact (le_abs_self _).trans (hih.trans_eq htr)
    have hexp_x_le : ∀ w : Fin n → ZMod 2,
        (𝔼 x : Fin n → ZMod 2, f2MatrixAvg B' (fun u ↦ f2Deriv w f (x + u))) ≤
          realGowersNorm k (f2Deriv w f) := by
      intro w
      rw [Fintype.expect_eq_sum_div_card]
      have hN_pos : (0 : ℝ) < Fintype.card (Fin n → ZMod 2) :=
        Nat.cast_pos.mpr Fintype.card_pos
      rw [div_le_iff₀ hN_pos]
      calc (∑ x : Fin n → ZMod 2, f2MatrixAvg B' (fun u ↦ f2Deriv w f (x + u)))
          ≤ ∑ _x : Fin n → ZMod 2, realGowersNorm k (f2Deriv w f) :=
            Finset.sum_le_sum fun x _ ↦ hterm_le w x
        _ = realGowersNorm k (f2Deriv w f) * Fintype.card (Fin n → ZMod 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have hexp_w_le :
        f2MatrixAvg (doubledMatrix A_I row₀) f ≤
          𝔼 w : Fin n → ZMod 2, realGowersNorm k (f2Deriv w f) := by
      rw [hdoub_B', Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
      gcongr with w _
      exact hexp_x_le w
    -- Now raise `(𝔼 w, realGowersNorm k (f2Deriv w f))` to `2 ^ k` via `expect_pow_two_pow_ge`!
    have hpow_le :
        (𝔼 w : Fin n → ZMod 2, realGowersNorm k (f2Deriv w f)) ^ (2 ^ k) ≤
          (realGowersNorm (k + 1) f ^ 2) ^ (2 ^ k) := by
      have hcs := expect_pow_two_pow_ge (fun w ↦ realGowersNorm_nonneg hk (f2Deriv w f)) k
      have hslice := realGowersNorm_succ_pow_eq_expect_deriv hk f
      have hrhs : (realGowersNorm (k + 1) f ^ 2) ^ (2 ^ k) =
          realGowersNorm (k + 1) f ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, ← pow_succ']
      rw [hrhs, hslice]
      exact hcs
    have : 0 ≤ 𝔼 w : Fin n → ZMod 2, realGowersNorm k (f2Deriv w f) := by
      rw [Fintype.expect_eq_sum_div_card]
      exact div_nonneg (Finset.sum_nonneg fun w _ ↦ realGowersNorm_nonneg hk _)
        (Nat.cast_nonneg _)
    have hsq_u :
        (𝔼 w : Fin n → ZMod 2, realGowersNorm k (f2Deriv w f)) ≤
          realGowersNorm (k + 1) f ^ 2 := by
      by_contra hgt
      have hgt' : realGowersNorm (k + 1) f ^ 2 <
          𝔼 w : Fin n → ZMod 2, realGowersNorm k (f2Deriv w f) := not_le.mp hgt
      have hp_lt : (realGowersNorm (k + 1) f ^ 2) ^ (2 ^ k) <
          (𝔼 w : Fin n → ZMod 2, realGowersNorm k (f2Deriv w f)) ^ (2 ^ k) :=
        pow_lt_pow_left₀ hgt' (sq_nonneg _) (by positivity)
      linarith
    have hdoub_le : f2MatrixAvg (doubledMatrix A_I row₀) f ≤
        realGowersNorm (k + 1) f ^ 2 := hexp_w_le.trans hsq_u
    calc |f2MatrixAvg A f|
        ≤ Real.sqrt (f2MatrixAvg (doubledMatrix A_I row₀) f) := hdoub
      _ ≤ Real.sqrt (realGowersNorm (k + 1) f ^ 2) := Real.sqrt_le_sqrt hdoub_le
      _ = realGowersNorm (k + 1) f :=
          Real.sqrt_sq (realGowersNorm_nonneg (by omega) f)

private lemma f2MatrixAvg_doubledMatrix_row0_eq {m T n : ℕ}
    (A_I : Matrix (Fin (m + 1)) (Fin T) (ZMod 2))
    (eS : Fin #(vecSupport fun j ↦ A_I 0 j) ≃ vecSupport (fun j ↦ A_I 0 j))
    (f : (Fin n → ZMod 2) → ℝ) :
    let row₀ : Fin T → ZMod 2 := fun j ↦ A_I 0 j
    let B' : Matrix (Fin m) (Fin #(vecSupport row₀)) (ZMod 2) :=
      fun a q ↦ A_I (Fin.succ a) (eS q).1
    f2MatrixAvg (doubledMatrix A_I row₀) f =
      𝔼 w : Fin n → ZMod 2, 𝔼 x : Fin n → ZMod 2,
        f2MatrixAvg B' (fun u ↦ f2Deriv w f (x + u)) := by
  intro row₀ B'
  let s := #(vecSupport row₀)
  rw [f2MatrixAvg_doubledMatrix_eq]
  let split0 : ((Fin n → ZMod 2) × (Fin m → Fin n → ZMod 2)) ≃
      (Fin (m + 1) → Fin n → ZMod 2) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun y ↦ (y 0, Fin.tail y)
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
      right_inv := Fin.cons_self_tail }
  rw [← Fintype.expect_equiv split0 _ _ (fun _ ↦ rfl)]
  have hprod_term : ∀ (x : Fin n → ZMod 2) (z : Fin m → Fin n → ZMod 2)
      (w : Fin n → ZMod 2),
      (∏ j ∈ vecSupport row₀, f ((∑ b : Fin (m + 1), A_I b j • split0 (x, z) b) + w)) *
        (∏ j ∈ vecSupport row₀, f (∑ b : Fin (m + 1), A_I b j • split0 (x, z) b)) =
      ∏ q : Fin s, f2Deriv w f (x + ∑ a : Fin m, B' a q • z a) := by
    intro x z w
    rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort (vecSupport row₀)]
    refine (Fintype.prod_equiv eS _ _ fun q ↦ ?_).symm
    have hj1 : A_I 0 (eS q).1 = 1 := mem_vecSupport_iff_eq_one'.mp (eS q).2
    have hsum_b : (∑ b : Fin (m + 1), A_I b (eS q).1 • split0 (x, z) b) =
        x + ∑ a : Fin m, B' a q • z a := by
      rw [Fin.sum_univ_succ]
      have h0 : split0 (x, z) 0 = x := rfl
      have hsucc : ∀ a : Fin m, split0 (x, z) (Fin.succ a) = z a := fun _ ↦ rfl
      simp_rw [h0, hsucc, hj1, one_smul]
      rfl
    rw [hsum_b, f2Deriv_eq_ma, mul_comm]
  rw [expect_triple_rearrange (fun x z w ↦
    (∏ j ∈ vecSupport row₀, f ((∑ b, A_I b j • split0 (x, z) b) + w)) *
      (∏ j ∈ vecSupport row₀, f (∑ b, A_I b j • split0 (x, z) b)))]
  refine Finset.expect_congr rfl fun w _ ↦ Finset.expect_congr rfl fun x _ ↦ ?_
  rw [f2MatrixAvg_def]
  exact Finset.expect_congr rfl fun z _ ↦ hprod_term x z w

private lemma abs_f2MatrixAvg_le_realGowersNorm_step {k : ℕ} (hk : 1 ≤ k)
    (ih : ∀ {t T n : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2)),
      A ≠ 0 →
      Function.Injective (fun j : Fin T ↦ fun i : Fin t ↦ A i j) →
      (∀ j : Fin T, colWeight A j ≤ k) →
      ∀ {f : (Fin n → ZMod 2) → ℝ}, IsF2BoolFun f →
        |f2MatrixAvg A f| ≤ realGowersNorm k f) :
    ∀ {t T n : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2)),
      A ≠ 0 →
      Function.Injective (fun j : Fin T ↦ fun i : Fin t ↦ A i j) →
      (∀ j : Fin T, colWeight A j ≤ k + 1) →
      ∀ {f : (Fin n → ZMod 2) → ℝ}, IsF2BoolFun f →
        |f2MatrixAvg A f| ≤ realGowersNorm (k + 1) f := by
  intro t T n A hA_ne hcol_inj hwt f hf
  obtain ⟨r, ι, hfull, hrow_eq, havg_eq⟩ := exists_submatrix_hasFullRowRank_f2MatrixAvg_eq A
  set A_I := A.submatrix ι id
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr0' : r = 0 := by omega
    subst hr0'
    apply hA_ne
    ext i j
    have hmem : (fun j' ↦ A i j') ∈ rowSpace A :=
      ⟨Pi.single i 1, by ext j'; simp [Matrix.vecMul]⟩
    rw [← hrow_eq] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc0 : c = 0 := Subsingleton.elim _ _
    simpa [hc0] using (congrFun hc j).symm
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  let row₀ : Fin T → ZMod 2 := fun j ↦ A_I 0 j
  have hrow₀_mem : row₀ ∈ rowSpace A_I :=
    ⟨Pi.single 0 1, by ext j; simp [Matrix.vecMul, row₀]⟩
  have hrow₀_ne : row₀ ≠ 0 := by
    intro h0
    have h1 : A_I.vecMulLinear (Pi.single 0 1) = A_I.vecMulLinear 0 := by
      ext j; simpa [Matrix.vecMul, row₀] using congrFun h0 j
    exact absurd (congrFun (hfull h1) 0) (by simp)
  have hA_I_col_inj : Function.Injective (fun j : Fin T ↦ fun b : Fin (m + 1) ↦ A_I b j) := by
    intro j₁ j₂ hj
    apply hcol_inj
    ext i
    dsimp only
    have hrow_i : (fun j ↦ A i j) ∈ rowSpace A_I := by
      rw [hrow_eq]; exact ⟨Pi.single i 1, by ext j; simp [Matrix.vecMul]⟩
    rcases hrow_i with ⟨c, hc⟩
    rw [Matrix.vecMulLinear_apply] at hc
    have h1 := congrFun hc j₁
    have h2 := congrFun hc j₂
    simp only [Matrix.vecMul, dotProduct] at h1 h2
    rw [← h1, ← h2]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb : A_I b j₁ = A_I b j₂ := congrFun hj b
    rw [hb]
  let s := #(vecSupport row₀)
  have hs_pos : 0 < s :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      (mt vecSupport_eq_empty_iff.mp hrow₀_ne))
  let eS : Fin s ≃ vecSupport row₀ := (vecSupport row₀).equivFin.symm
  let B' : Matrix (Fin m) (Fin s) (ZMod 2) :=
    fun a q ↦ A_I (Fin.succ a) (eS q).1
  have hB'_col_inj : Function.Injective (fun q : Fin s ↦ fun a : Fin m ↦ B' a q) := by
    intro q₁ q₂ hq
    apply eS.injective
    apply Subtype.ext
    apply hA_I_col_inj
    ext b
    refine Fin.cases ?_ ?_ b
    · change row₀ (eS q₁).1 = row₀ (eS q₂).1
      rw [mem_vecSupport_iff_eq_one'.mp (eS q₁).2, mem_vecSupport_iff_eq_one'.mp (eS q₂).2]
    · intro a
      exact congrFun hq a
  have hB'_wt : ∀ q : Fin s, colWeight B' q ≤ k := by
    intro q
    let j := (eS q).1
    have hj0 : ι 0 ∈ Finset.univ.filter (fun i ↦ A i j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_vecSupport_iff.mp (eS q).2⟩
    have hmap_sub :
        (Finset.univ.filter (fun a : Fin m ↦ B' a q ≠ 0)).map
          ⟨fun a ↦ ι (Fin.succ a), fun a₁ a₂ h ↦ Fin.succ_inj.mp (ι.injective h)⟩ ⊆
        (Finset.univ.filter (fun i : Fin t ↦ A i j ≠ 0)).erase (ι 0) := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
      have hne0 : A (ι (Fin.succ a)) j ≠ 0 := (Finset.mem_filter.mp ha).2
      have hne_i0 : ι (Fin.succ a) ≠ ι 0 := fun h ↦ Fin.succ_ne_zero a (ι.injective h)
      exact Finset.mem_erase.mpr ⟨hne_i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩⟩
    have hcard_le : colWeight B' q ≤
        #((Finset.univ.filter (fun i : Fin t ↦ A i j ≠ 0)).erase (ι 0)) :=
      (Finset.card_map _).symm.trans_le (Finset.card_le_card hmap_sub)
    have herase : #((Finset.univ.filter (fun i : Fin t ↦ A i j ≠ 0)).erase (ι 0)) =
        colWeight A j - 1 := Finset.card_erase_of_mem hj0
    have hwt_j : colWeight A j ≤ k + 1 := hwt j
    omega
  have hdoub_B' :
      f2MatrixAvg (doubledMatrix A_I row₀) f =
        𝔼 w : Fin n → ZMod 2, 𝔼 x : Fin n → ZMod 2,
          f2MatrixAvg B' (fun u ↦ f2Deriv w f (x + u)) :=
    f2MatrixAvg_doubledMatrix_row0_eq A_I eS f
  exact abs_f2MatrixAvg_le_realGowersNorm_conclude hk ih A A_I row₀ hrow₀_mem hrow₀_ne
    havg_eq hs_pos B' hB'_col_inj hB'_wt hf hdoub_B'


/-- **Universal Binary-Matroid Gowers-Norm Inequality**: for every $k \ge 1$, every nonzero binary
matrix $A \in \mathrm{Mat}_{t \times T}(\mathbb{F}_2)$ whose columns are pairwise distinct and each
have Hamming weight at most $k$, and every Boolean function $f : \mathbb{F}_2^n \to \{-1, 1\}$,
$|\mathbb{E}_A(f)| \le \|f\|_{U^k}$. -/
theorem abs_f2MatrixAvg_le_realGowersNorm {k : ℕ} (hk : 1 ≤ k) :
    ∀ {t T n : ℕ} (A : Matrix (Fin t) (Fin T) (ZMod 2)),
      A ≠ 0 →
      Function.Injective (fun j : Fin T ↦ fun i : Fin t ↦ A i j) →
      (∀ j : Fin T, colWeight A j ≤ k) →
      ∀ {f : (Fin n → ZMod 2) → ℝ}, IsF2BoolFun f →
        |f2MatrixAvg A f| ≤ realGowersNorm k f := by
  induction k, hk using Nat.le_induction with
  | base => exact abs_f2MatrixAvg_le_realGowersNorm_one
  | succ k hk ih => exact abs_f2MatrixAvg_le_realGowersNorm_step hk ih

private theorem matrix_average_witness_blr :
    ∃ (A : Matrix (Fin 2) (Fin 3) (ZMod 2)) (f : (Fin 2 → ZMod 2) → ℝ),
      Nontrivial (Fin 2 → ZMod 2) ∧
      A ≠ 0 ∧
      Function.Injective (fun j : Fin 3 ↦ fun i : Fin 2 ↦ A i j) ∧
      (∀ j : Fin 3, colWeight A j ≤ 2) ∧
      IsF2BoolFun f ∧
      |f2MatrixAvg A f| ≤ realGowersNorm 2 f := by
  let A : Matrix (Fin 2) (Fin 3) (ZMod 2) := ![![1, 0, 1], ![0, 1, 1]]
  let f : (Fin 2 → ZMod 2) → ℝ := fun x ↦ f2Sign (x 0 * x 1)
  have hnt : Nontrivial (Fin 2 → ZMod 2) :=
    ⟨⟨0, fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0⟩⟩
  have hA_ne : A ≠ 0 := by
    intro h0
    have h00 : A 0 0 = 0 := congrFun (congrFun h0 0) 0
    exact absurd h00 (by decide)
  have hinj : Function.Injective (fun j : Fin 3 ↦ fun i : Fin 2 ↦ A i j) := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 1) (by decide)
    · exact absurd (congrFun h 0) (by decide)
    · rfl
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 1) (by decide)
    · exact absurd (congrFun h 0) (by decide)
    · rfl
  have hwt : ∀ j : Fin 3, colWeight A j ≤ 2 := fun j ↦
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
  have hf : IsF2BoolFun f := isF2BoolFun_f2Sign_comp _
  exact ⟨A, f, hnt, hA_ne, hinj, hwt, hf,
    abs_f2MatrixAvg_le_realGowersNorm (by norm_num) A hA_ne hinj hwt hf⟩

end MatrixDoubling

end PaperLib.QuadraticFourier
