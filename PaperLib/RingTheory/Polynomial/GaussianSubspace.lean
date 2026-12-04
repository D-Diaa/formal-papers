module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Subspace Rank-One Theorems for Gaussian Polynomials

This module establishes the field-extension subspace rank-one theorem behind the Loper–Roitman
and Lucas theorems on Gaussian polynomials:

1. **Coefficient span**: defines `Polynomial.coeffSpan` (the $k$-submodule $c_k(P) \subseteq Q$
   spanned by the coefficients of a polynomial $P \in Q[X]$) together with its definitional,
   membership, and containment API (`Polynomial.coeffSpan_def`,
   `Polynomial.coeffSpan_eq_span_range`, `Polynomial.mem_coeffSpan_of_coeff`,
   `Polynomial.coeffSpan_le_iff`).
2. **Loper–Roitman subspace rank-one theorem** (`Polynomial.finrank_le_one_of_coeffSpan_mul`,
   `Polynomial.finrank_eq_one_of_coeffSpan_mul`): if $k \subseteq L$ is a field extension,
   $V \subseteq L$ is a finite-dimensional $k$-subspace with $1 \in V$, and a nonzero polynomial
   $f_0 \in L[X]$ satisfies $c_k(f_0 H) = V \cdot c_k(H)$ whenever $H \in L[X]$ has all
   coefficients in $V^N$, then $\dim_k V = 1$.
3. **Rank-one and rank-two subspace witnesses**: verifies the Gaussian coefficient-span identity
   for the $1$-dimensional subspace $\mathbb{Q} \cdot 1 \subseteq \mathbb{Q}$
   (`Polynomial.coeffSpan_mul_singleton_one_rat`) and refutes it for the $2$-dimensional subspace
   $\mathbb{Q} + \mathbb{Q} X \subseteq \mathrm{Frac}(\mathbb{Q}[X])$ via $1 + X T$ and
   $1 - X T$ (`Polynomial.exists_not_coeffSpan_mul_span_one_X_rat`).

## Main declarations

- `Polynomial.coeffSpan`, `Polynomial.coeffSpan_def`, `Polynomial.coeffSpan_eq_span_range`,
  `Polynomial.mem_coeffSpan_of_coeff`, `Polynomial.coeffSpan_le_iff`.
- `Polynomial.finrank_le_one_of_coeffSpan_mul`, `Polynomial.finrank_eq_one_of_coeffSpan_mul`.
- `Polynomial.coeffSpan_mul_singleton_one_rat`,
  `Polynomial.exists_not_coeffSpan_mul_span_one_X_rat`.
-/

public section

open scoped Polynomial

namespace Polynomial

section CoeffSpan

/-- The `k`-submodule of `Q` spanned by the coefficients of a polynomial `P : Q[X]`. -/
noncomputable def coeffSpan (k : Type*) {Q : Type*} [CommSemiring k] [Semiring Q] [Module k Q]
    (P : Q[X]) : Submodule k Q :=
  Submodule.span k (Set.range P.coeff)

/-- Definitional characterization of `Polynomial.coeffSpan`. -/
theorem coeffSpan_def (k : Type*) {Q : Type*} [CommSemiring k] [Semiring Q] [Module k Q] :
    (coeffSpan k : Q[X] → Submodule k Q) = fun P ↦ Submodule.span k (Set.range P.coeff) := by
  funext P; rfl

/-- The `k`-submodule `coeffSpan k P` equals the `k`-span of the range of `P.coeff`. -/
theorem coeffSpan_eq_span_range (k : Type*) {Q : Type*} [CommSemiring k] [Semiring Q] [Module k Q]
    (P : Q[X]) : coeffSpan k P = Submodule.span k (Set.range P.coeff) :=
  congr_fun (coeffSpan_def k) P

/-- Every coefficient of `P` belongs to `coeffSpan k P`. -/
@[simp]
theorem mem_coeffSpan_of_coeff (k : Type*) {Q : Type*} [CommSemiring k] [Semiring Q] [Module k Q]
    (P : Q[X]) (d : ℕ) : P.coeff d ∈ coeffSpan k P :=
  Submodule.subset_span ⟨d, rfl⟩

/-- `coeffSpan k P ≤ W` if and only if every coefficient of `P` belongs to `W`. -/
theorem coeffSpan_le_iff {k Q : Type*} [CommSemiring k] [Semiring Q] [Module k Q]
    {P : Q[X]} {W : Submodule k Q} :
    coeffSpan k P ≤ W ↔ ∀ d : ℕ, P.coeff d ∈ W := by
  rw [coeffSpan, Submodule.span_le]
  exact ⟨fun h d ↦ h ⟨d, rfl⟩, by rintro h _ ⟨d, rfl⟩; exact h d⟩

end CoeffSpan

section Refutation

private lemma coeff_sum_monomial_fin {m : ℕ} {R : Type*} [Semiring R] (g : Fin m → R) (d : ℕ) :
    (∑ i : Fin m, monomial i.1 (g i)).coeff d = if hd : d < m then g ⟨d, hd⟩ else 0 := by
  simp only [finsetSum_coeff, coeff_monomial]
  split_ifs with hd
  · rw [Finset.sum_eq_single ⟨d, hd⟩]
    · simp
    · intro b _ hb; simp [show b.1 ≠ d from fun h ↦ hb (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun b _ ↦ by simp [show b.1 ≠ d by omega]

private lemma coeff_monomial_mul_ite {R : Type*} [Semiring R] (p : R[X]) (n d : ℕ) (r : R) :
    (monomial n r * p).coeff d = if n ≤ d then r * p.coeff (d - n) else 0 := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private lemma exists_ne_zero_apply_eq_zero {F U W : Type*} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F U] [FiniteDimensional F W]
    (T : U →ₗ[F] W) (h : Module.finrank F W < Module.finrank F U) :
    ∃ u : U, u ≠ 0 ∧ T u = 0 := by
  have hrng := Submodule.finrank_le T.range
  have hsum := LinearMap.finrank_range_add_finrank_ker T
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h0 ↦ by rw [h0, finrank_bot] at hsum; omega : T.ker ≠ ⊥)
  exact ⟨u, hu_ne, hu_ker⟩

private lemma exists_poly_relation_over_field {k E L : Type*} [Field k] [Field E] [Field L]
    [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L] {m : ℕ}
    {V : Submodule k L} [FiniteDimensional k V]
    {f₀ : L[X]} (hf₀_deg : ∀ d : ℕ, m ≤ d → f₀.coeff d = 0)
    (hf₀_pow : ∀ (N d : ℕ), (f₀ ^ N).coeff d ∈ V ^ N)
    (hint : ∀ x ∈ V, IsIntegral E x) :
    ∃ (D A_deg : ℕ) (p : Fin D → Fin A_deg → E), p ≠ 0 ∧
      ∑ j : Fin D, (∑ a : Fin A_deg, monomial a.1 (algebraMap E L (p j a))) * f₀ ^ j.1 = 0 := by
  classical
  have hf₀_pow_deg : ∀ (N d : ℕ), N * m < d → (f₀ ^ N).coeff d = 0 := by
    intro N; induction N with
    | zero => intro d hd; rw [pow_zero, coeff_one]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    | succ N ih =>
      intro d hd; rw [pow_succ', coeff_mul]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      by_cases hu : m ≤ uv.1
      · simp [hf₀_deg uv.1 hu]
      · simp [ih uv.2 (by nlinarith)]
  obtain ⟨s_V, hs_V⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite k V)
  let S : Set L := (s_V : Set L)
  have : Finite S := s_V.finite_toSet
  let K_E : IntermediateField E L := IntermediateField.adjoin E S
  have : FiniteDimensional E K_E := IntermediateField.finiteDimensional_adjoin
    fun x hx ↦ hint x (hs_V ▸ Submodule.subset_span hx)
  have hV_KE : ∀ x ∈ V, x ∈ K_E := fun x hx ↦ by
    have hx_S : x ∈ Submodule.span k S := hs_V.symm ▸ hx
    exact Submodule.span_induction (fun _ hy ↦ IntermediateField.subset_adjoin E S hy)
      K_E.zero_mem (fun _ _ _ _ ↦ K_E.add_mem)
      (fun c a _ ha ↦ by
        rw [← IsScalarTower.algebraMap_smul E c a]
        exact K_E.toSubalgebra.smul_mem ha (algebraMap k E c)) hx_S
  have hVN_KE : ∀ {N : ℕ} {x : L}, x ∈ V ^ N → x ∈ K_E := by
    intro N; induction N with
    | zero =>
      intro x hx; rw [pow_zero, Submodule.one_eq_span] at hx
      exact Submodule.span_induction (fun _ h ↦ h ▸ K_E.one_mem) K_E.zero_mem
        (fun _ _ _ _ ↦ K_E.add_mem) (fun c a _ ha ↦ by
          rw [← IsScalarTower.algebraMap_smul E c a]
          exact K_E.toSubalgebra.smul_mem ha (algebraMap k E c)) hx
    | succ N ih =>
      intro x hx; rw [pow_succ] at hx
      exact Submodule.mul_induction_on hx
        (fun a ha b hb ↦ K_E.mul_mem (ih ha) (hV_KE b hb)) fun _ _ ↦ K_E.add_mem
  let r := Module.finrank E K_E
  have hr_pos : 0 < r := Module.finrank_pos
  let D := r + 1
  let A_deg := r * D * m + 1
  let B_deg := A_deg + D * m
  let Ψ : (Fin D → Fin A_deg → E) → L[X] := fun p ↦
    ∑ j : Fin D, (∑ a : Fin A_deg, monomial a.1 (algebraMap E L (p j a))) * f₀ ^ j.1
  have hΨ_mem : ∀ p (d : Fin B_deg), (Ψ p).coeff d.1 ∈ K_E := fun p d ↦ by
    simp only [Ψ, finsetSum_coeff, coeff_mul, coeff_monomial_apply]
    refine sum_mem fun j _ ↦ sum_mem fun uv _ ↦ ?_
    refine K_E.mul_mem (sum_mem fun a _ ↦ ?_) (hVN_KE (hf₀_pow j.1 uv.2))
    split_ifs <;> [exact K_E.algebraMap_mem _; exact K_E.zero_mem]
  let T : (Fin D → Fin A_deg → E) →ₗ[E] (Fin B_deg → K_E) :=
    { toFun := fun p d ↦ ⟨(Ψ p).coeff d.1, hΨ_mem p d⟩
      map_add' := fun p q ↦ by
        ext d
        have hsum : Ψ (p + q) = Ψ p + Ψ q := by
          simp only [Ψ, Pi.add_apply, map_add, Finset.sum_add_distrib, add_mul]
        simp [hsum]
      map_smul' := fun c p ↦ by
        ext d
        have hsmul : Ψ (c • p) = C (algebraMap E L c) * Ψ p := by
          simp only [Ψ, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, ← mul_assoc,
            Finset.sum_mul, C_mul_monomial]
        simp only [Pi.smul_apply, RingHom.id_apply, SetLike.val_smul]
        rw [hsmul, coeff_C_mul, Algebra.smul_def] }
  have hdim_lt : Module.finrank E (Fin B_deg → K_E) <
      Module.finrank E (Fin D → Fin A_deg → E) := by
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    change B_deg * r < D * A_deg; dsimp only [B_deg, A_deg, D]; nlinarith
  obtain ⟨p, hp_ne, hTp⟩ := exists_ne_zero_apply_eq_zero T hdim_lt
  refine ⟨D, A_deg, p, hp_ne, ?_⟩
  ext d; rw [coeff_zero]
  by_cases hd : d < B_deg
  · exact congr_arg (fun f ↦ (f ⟨d, hd⟩).1) hTp
  · simp only [finsetSum_coeff, coeff_mul, coeff_monomial_apply]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    by_cases hu : uv.1 < A_deg
    · have hj_lt : j.1 < D := j.2
      rw [hf₀_pow_deg j.1 uv.2 (by dsimp only [B_deg] at hd; nlinarith), mul_zero]
    · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun a _ ↦ ?_) _
      exact ite_eq_right_iff.mpr fun ha ↦ absurd (ha ▸ a.2) hu

private lemma factor_lowest_pow {L : Type*} [Field L] {f₀ : L[X]} (hf₀ : f₀ ≠ 0)
    {D : ℕ} (P : Fin D → L[X]) (hP_ne : ∃ j : Fin D, P j ≠ 0)
    (hsum : ∑ j : Fin D, P j * f₀ ^ j.1 = 0) :
    ∃ (j₀ : Fin D) (h₀ : L[X]), P j₀ ≠ 0 ∧
      h₀ = - ∑ j : Fin D, (if j₀ < j then P j * f₀ ^ (j.1 - j₀.1 - 1) else 0) ∧
      f₀ * h₀ = P j₀ := by
  classical
  let S_non := Finset.univ.filter fun j : Fin D ↦ P j ≠ 0
  obtain ⟨j_wit, hj_wit⟩ := hP_ne
  let j₀ := S_non.min' ⟨j_wit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_wit⟩⟩
  have hj₀_ne : P j₀ ≠ 0 := (Finset.mem_filter.mp (S_non.min'_mem _)).2
  have hlt_zero : ∀ j : Fin D, j < j₀ → P j = 0 := fun j hj ↦ by
    by_contra hne
    exact not_le_of_gt hj (S_non.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
  let h₀ : L[X] := - ∑ j : Fin D, if j₀ < j then P j * f₀ ^ (j.1 - j₀.1 - 1) else 0
  have hrew : f₀ ^ j₀.1 * (P j₀ - f₀ * h₀) = ∑ j : Fin D, P j * f₀ ^ j.1 := by
    dsimp only [h₀]
    rw [mul_neg, sub_neg_eq_add, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.add_sum_erase Finset.univ (fun j : Fin D ↦ P j * f₀ ^ j.1) (Finset.mem_univ j₀),
      mul_comm (f₀ ^ j₀.1) (P j₀)]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [lt_irrefl, ↓reduceIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
    · simp [not_lt.mpr hlt.le, hlt_zero j hlt]
    · simp only [hgt, ↓reduceIte]
      have hexp : j₀.1 + (1 + (j.1 - j₀.1 - 1)) = j.1 := by change j₀.1 < j.1 at hgt; omega
      calc
        f₀ ^ j₀.1 * (f₀ * (P j * f₀ ^ (j.1 - j₀.1 - 1)))
          = P j * (f₀ ^ j₀.1 * (f₀ ^ 1 * f₀ ^ (j.1 - j₀.1 - 1))) := by rw [pow_one]; ring
        _ = P j * f₀ ^ j.1 := by rw [← pow_add, ← pow_add, hexp]
  rw [hsum] at hrew
  have hsub0 := (mul_eq_zero.mp hrew).resolve_left (pow_ne_zero j₀.1 hf₀)
  exact ⟨j₀, h₀, hj₀_ne, rfl, (sub_eq_zero.mp hsub0).symm⟩

private lemma pow_mem_pow_of_one_mem {k L : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
    {V : Submodule k L} (h1 : (1 : L) ∈ V) {x : L} (hx : x ∈ V) :
    ∀ {a N : ℕ}, a ≤ N → x ^ a ∈ V ^ N
  | 0, 0, _ => by rw [pow_zero, pow_zero, Submodule.one_eq_span]; exact Submodule.subset_span rfl
  | 0, N + 1, _ => by
    rw [pow_zero, pow_succ]
    simpa using Submodule.mul_mem_mul (pow_mem_pow_of_one_mem h1 h1 (Nat.zero_le N)) h1
  | a + 1, N + 1, hle => by
    rw [pow_succ, pow_succ]
    exact Submodule.mul_mem_mul (pow_mem_pow_of_one_mem h1 hx (Nat.le_of_succ_le_succ hle)) hx

private lemma isIntegral_adjoin_sq_of_not_isAlgebraic {k L : Type*} [Field k] [Field L]
    [Algebra k L] {m : ℕ} {V : Submodule k L} (h1V : (1 : L) ∈ V)
    (hVN_fin : ∀ N : ℕ, FiniteDimensional k ↥(V ^ N : Submodule k L))
    (hVN_dim : ∀ N : ℕ, Module.finrank k ↥(V ^ N : Submodule k L) ≤ N * m + 1)
    {t : L} (htV : t ∈ V) (ht_trans : ¬ IsAlgebraic k t) {y : L} (hyV : y ∈ V) :
    IsIntegral (IntermediateField.adjoin k ({t ^ 2} : Set L)) y := by
  let E₂ := IntermediateField.adjoin k ({t ^ 2} : Set L)
  let E₁ := IntermediateField.adjoin E₂ ({t} : Set L)
  let t2 : E₂ := ⟨t ^ 2, IntermediateField.mem_adjoin_simple_self k (t ^ 2)⟩
  have ht_int : IsIntegral E₂ t :=
    ⟨X ^ 2 - C t2, monic_X_pow_sub_C t2 two_ne_zero, by simp [t2]⟩
  have : FiniteDimensional E₂ E₁ :=
    IntermediateField.finiteDimensional_adjoin (by simp [ht_int])
  have : Algebra.IsIntegral E₂ E₁ := Algebra.IsIntegral.of_finite E₂ E₁
  let B := m + 2; let A := (m + 1) ^ 2 + 2; let N := A + B
  have hVN := hVN_fin N
  have hty_mem : ∀ (b : Fin B) (a : Fin A), t ^ a.1 * y ^ b.1 ∈ (V ^ N : Submodule k L) :=
    fun b a ↦ by
      have ha : t ^ a.1 ∈ (V ^ A : Submodule k L) :=
        pow_mem_pow_of_one_mem h1V htV (Nat.le_of_lt a.2)
      have hb : y ^ b.1 ∈ (V ^ B : Submodule k L) :=
        pow_mem_pow_of_one_mem h1V hyV (Nat.le_of_lt b.2)
      simpa only [N, pow_add] using Submodule.mul_mem_mul ha hb
  let T : (Fin B → Fin A → k) →ₗ[k] ↥(V ^ N : Submodule k L) :=
    { toFun := fun c ↦ ∑ b : Fin B, ∑ a : Fin A, c b a • ⟨t ^ a.1 * y ^ b.1, hty_mem b a⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext <| by
        simp only [Pi.add_apply, Submodule.coe_sum, SetLike.val_smul, add_smul,
          Finset.sum_add_distrib, Submodule.coe_add]
      map_smul' := fun r c ↦ Subtype.ext <| by
        simp only [Pi.smul_apply, smul_eq_mul, Submodule.coe_sum, SetLike.val_smul, mul_smul,
          Finset.smul_sum, RingHom.id_apply] }
  have hdim_lt :
      Module.finrank k ↥(V ^ N : Submodule k L) < Module.finrank k (Fin B → Fin A → k) := by
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    exact lt_of_le_of_lt (hVN_dim N) (by dsimp only [N, A, B]; nlinarith)
  obtain ⟨c, hc_ne, hTc⟩ := exists_ne_zero_apply_eq_zero T hdim_lt
  obtain ⟨b₀, a₀, hca₀⟩ : ∃ (b₀ : Fin B) (a₀ : Fin A), c b₀ a₀ ≠ 0 := by
    by_contra! hall
    exact hc_ne (by ext b a; exact hall b a)
  let q : Fin B → k[X] := fun b ↦ ∑ a : Fin A, monomial a.1 (c b a)
  have hqb₀_ne : q b₀ ≠ 0 := fun h0 ↦ hca₀ <| by
    have h0c := congr_arg (fun p ↦ p.coeff a₀.1) h0
    rw [coeff_zero, coeff_sum_monomial_fin (fun a : Fin A ↦ c b₀ a) a₀.1] at h0c
    simpa [a₀.2] using h0c
  have hqb_mem : ∀ b : Fin B, aeval t (q b) ∈ E₁ := fun b ↦ by
    simp only [q, map_sum, aeval_monomial]
    refine sum_mem fun a _ ↦ E₁.mul_mem ?_
      (pow_mem (IntermediateField.mem_adjoin_simple_self E₂ t) a.1)
    rw [IsScalarTower.algebraMap_apply k E₂ L]; exact E₁.algebraMap_mem _
  let Q_y : E₁[X] := ∑ b : Fin B, monomial b.1 ⟨aeval t (q b), hqb_mem b⟩
  have hQy_ne : Q_y ≠ 0 := fun h0 ↦ by
    have hval0 : aeval t (q b₀) = 0 := by
      have h0c := congr_arg (fun p : E₁[X] ↦ (p.coeff b₀.1 : L)) h0
      rw [coeff_zero, ZeroMemClass.coe_zero,
        coeff_sum_monomial_fin (fun b : Fin B ↦ (⟨aeval t (q b), hqb_mem b⟩ : E₁)) b₀.1] at h0c
      simpa [b₀.2] using h0c
    exact ht_trans ⟨q b₀, hqb₀_ne, hval0⟩
  have hQy_eval : aeval y Q_y = 0 := by
    simp only [Q_y, map_sum, aeval_monomial]
    have hval := congr_arg Subtype.val hTc
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, SetLike.val_smul,
      ZeroMemClass.coe_zero, Algebra.smul_def] at hval
    convert hval using 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [IntermediateField.algebraMap_apply, q, map_sum, aeval_monomial, Finset.sum_mul,
      mul_assoc]
  exact isIntegral_trans y (isAlgebraic_iff_isIntegral.mp ⟨Q_y, hQy_ne, hQy_eval⟩)

private lemma refute_domain_subspace {k L : Type*} [Field k] [Field L] [Algebra k L]
    {m : ℕ} {V : Submodule k L} [FiniteDimensional k V] (h1V : (1 : L) ∈ V)
    (hV_dim : 2 ≤ Module.finrank k V)
    {f₀ : L[X]} (hf₀_ne : f₀ ≠ 0) (hf₀_deg : ∀ d : ℕ, m ≤ d → f₀.coeff d = 0)
    (hgauss_V : ∀ (N : ℕ) (H : L[X]), (∀ j : ℕ, H.coeff j ∈ V ^ N) →
      coeffSpan k (f₀ * H) = V * coeffSpan k H) :
    False := by
  classical
  have hf₀_pow_span : ∀ N : ℕ,
      coeffSpan k (f₀ ^ N) = V ^ N ∧ ∀ d : ℕ, (f₀ ^ N).coeff d ∈ V ^ N := by
    intro N; induction N with
    | zero =>
      rw [pow_zero, pow_zero, Submodule.one_eq_span]
      refine ⟨le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_), fun d ↦ ?_⟩
      · rintro _ ⟨d, rfl⟩; rw [coeff_one]; split_ifs <;> [exact Submodule.subset_span rfl; simp]
      · rintro _ rfl; exact Submodule.subset_span ⟨0, by simp⟩
      · rw [coeff_one]; split_ifs <;> [exact Submodule.subset_span rfl; exact zero_mem _]
    | succ N ih =>
      have hspan : coeffSpan k (f₀ ^ (N + 1)) = V ^ (N + 1) := by
        rw [pow_succ', hgauss_V N (f₀ ^ N) ih.2, ih.1, ← pow_succ']
      exact ⟨hspan, fun d ↦ hspan ▸ Submodule.subset_span ⟨d, rfl⟩⟩
  have hf₀_pow_deg : ∀ (N d : ℕ), N * m < d → (f₀ ^ N).coeff d = 0 := by
    intro N; induction N with
    | zero => intro d hd; rw [pow_zero, coeff_one]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    | succ N ih =>
      intro d hd; rw [pow_succ', coeff_mul]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      by_cases hu : m ≤ uv.1
      · simp [hf₀_deg uv.1 hu]
      · simp [ih uv.2 (by nlinarith)]
  have hVN_le_fin : ∀ N : ℕ, (V ^ N : Submodule k L) ≤
      Submodule.span k (Set.range fun d : Fin (N * m + 1) ↦ (f₀ ^ N).coeff d.1) := fun N ↦ by
    rw [← (hf₀_pow_span N).1, coeffSpan, Submodule.span_le]
    rintro _ ⟨d, rfl⟩
    by_cases hd : d < N * m + 1
    · exact Submodule.subset_span ⟨⟨d, hd⟩, rfl⟩
    · simp [hf₀_pow_deg N d (by omega)]
  have hVN_fin : ∀ N : ℕ, FiniteDimensional k ↥(V ^ N : Submodule k L) := fun N ↦ by
    have : FiniteDimensional k
        ↥(Submodule.span k (Set.range fun d : Fin (N * m + 1) ↦ (f₀ ^ N).coeff d.1)) :=
      FiniteDimensional.span_of_finite k (Set.finite_range _)
    exact FiniteDimensional.of_injective (Submodule.inclusion (hVN_le_fin N))
      (Submodule.inclusion_injective _)
  have hVN_dim : ∀ N : ℕ, Module.finrank k ↥(V ^ N : Submodule k L) ≤ N * m + 1 := fun N ↦ by
    have := hVN_fin N
    have : FiniteDimensional k
        ↥(Submodule.span k (Set.range fun d : Fin (N * m + 1) ↦ (f₀ ^ N).coeff d.1)) :=
      FiniteDimensional.span_of_finite k (Set.finite_range _)
    refine (Submodule.finrank_mono (hVN_le_fin N)).trans ?_
    have hcard := finrank_span_le_card (R := k)
      (Set.range fun d : Fin (N * m + 1) ↦ (f₀ ^ N).coeff d.1)
    exact hcard.trans (by simpa using Finset.card_image_le.trans (by simp))
  have hV_mono : ∀ {a b : ℕ}, a ≤ b → V ^ a ≤ V ^ b := fun {a b} hab x hx ↦ by
    rw [← Nat.add_sub_of_le hab, pow_add]
    simpa using Submodule.mul_mem_mul hx (pow_mem_pow_of_one_mem h1V h1V (Nat.zero_le _))
  by_cases halg : ∀ x ∈ V, IsAlgebraic k x
  · obtain ⟨D, A_deg, p, hp_ne, hp_sum⟩ := exists_poly_relation_over_field (E := k) hf₀_deg
      (fun N d ↦ (hf₀_pow_span N).2 d) (fun x hx ↦ isAlgebraic_iff_isIntegral.mp (halg x hx))
    let P : Fin D → L[X] := fun j ↦ ∑ a : Fin A_deg, monomial a.1 (algebraMap k L (p j a))
    have hP_ne : ∃ j : Fin D, P j ≠ 0 := by
      by_contra! hall; apply hp_ne; funext j a
      have := congr_arg (fun q ↦ q.coeff a.1) (hall j)
      simp only [P, coeff_sum_monomial_fin, a.2, ↓reduceDIte, coeff_zero] at this
      exact (RingHom.injective (algebraMap k L)) (by simpa using this)
    obtain ⟨j₀, h₀, hPj₀_ne, hh₀_def, hf₀_h₀⟩ := factor_lowest_pow hf₀_ne P hP_ne hp_sum
    have hh₀_ne : h₀ ≠ 0 := fun h0 ↦ hPj₀_ne (by simpa [h0] using hf₀_h₀.symm)
    have hh₀_coeff : ∀ d : ℕ, h₀.coeff d ∈ V ^ D := fun d ↦ by
      rw [hh₀_def, coeff_neg, finsetSum_coeff]
      refine neg_mem (sum_mem fun j _ ↦ ?_)
      split_ifs with hj
      · rw [coeff_mul]; refine sum_mem fun uv _ ↦ ?_
        simp only [P, coeff_sum_monomial_fin]
        split_ifs with hu
        · rw [← Algebra.smul_def]
          exact Submodule.smul_mem _ _
            (hV_mono (by omega) ((hf₀_pow_span (j.1 - j₀.1 - 1)).2 uv.2))
        · simp
      · simp
    let w := h₀.leadingCoeff
    have hw_ne : w ≠ 0 := leadingCoeff_ne_zero.mpr hh₀_ne
    have hwV_le : Submodule.map (LinearMap.mulRight k w) V ≤ Submodule.span k {(1 : L)} := by
      have hw_le_prod : Submodule.map (LinearMap.mulRight k w) V ≤ coeffSpan k (f₀ * h₀) := by
        rw [hgauss_V D h₀ hh₀_coeff]
        exact Submodule.map_le_iff_le_comap.mpr fun v hv ↦ Submodule.mul_mem_mul hv
          (Submodule.subset_span ⟨h₀.natDegree, coeff_natDegree⟩)
      refine hw_le_prod.trans ?_
      rw [hf₀_h₀, coeffSpan, Submodule.span_le]
      rintro _ ⟨d, rfl⟩
      simp only [P, SetLike.mem_coe, coeff_sum_monomial_fin]
      split_ifs with hd
      · rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · simp
    let e_w : V ≃ₗ[k] Submodule.map (LinearMap.mulRight k w) V :=
      V.equivMapOfInjective (LinearMap.mulRight k w) (mul_left_injective₀ hw_ne)
    have hfin_eq : Module.finrank k V =
        Module.finrank k (Submodule.map (LinearMap.mulRight k w) V) := e_w.finrank_eq
    have h1_dim : Module.finrank k (Submodule.span k {(1 : L)}) ≤ 1 :=
      (finrank_span_singleton (one_ne_zero : (1 : L) ≠ 0)).le
    have hle := Submodule.finrank_mono hwV_le
    omega
  · push Not at halg
    obtain ⟨t, htV, ht_trans⟩ := halg
    let E₂ := IntermediateField.adjoin k ({t ^ 2} : Set L)
    obtain ⟨D, A_deg, p, hp_ne, hp_sum⟩ := exists_poly_relation_over_field (E := E₂) hf₀_deg
      (fun N d ↦ (hf₀_pow_span N).2 d)
      (fun y hy ↦ isIntegral_adjoin_sq_of_not_isAlgebraic h1V hVN_fin hVN_dim htV ht_trans hy)
    have hex_rs : ∀ x : Fin D × Fin A_deg, ∃ r s : k[X],
        aeval (t ^ 2) s ≠ 0 ∧ (p x.1 x.2 : L) = aeval (t ^ 2) r / aeval (t ^ 2) s := fun x ↦ by
      obtain ⟨r₀, s₀, hrs₀⟩ := (IntermediateField.mem_adjoin_simple_iff k (p x.1 x.2 : L)).mp
        (p x.1 x.2).2
      by_cases hs₀ : aeval (t ^ 2) s₀ = 0
      · exact ⟨0, 1, by simp, by simp [hrs₀, hs₀]⟩
      · exact ⟨r₀, s₀, hs₀, hrs₀⟩
    choose r_p s_p hs_ne hp_div using hex_rs
    let δ : L := ∏ x : Fin D × Fin A_deg, aeval (t ^ 2) (s_p x)
    have hδ_ne : δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ hs_ne x
    let R_p : Fin D × Fin A_deg → k[X] := fun x ↦ r_p x * ∏ y ∈ Finset.univ.erase x, s_p y
    have hR_eval : ∀ x : Fin D × Fin A_deg, aeval (t ^ 2) (R_p x) = δ * (p x.1 x.2 : L) :=
      fun x ↦ by
        have hδ_split : δ = aeval (t ^ 2) (s_p x) *
            ∏ y ∈ Finset.univ.erase x, aeval (t ^ 2) (s_p y) :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)).symm
        rw [hδ_split, hp_div x, map_mul, map_prod, mul_right_comm, mul_div_cancel₀ _ (hs_ne x)]
    let P' : Fin D → L[X] := fun j ↦ ∑ a : Fin A_deg, monomial a.1 (aeval (t ^ 2) (R_p (j, a)))
    have hP'_eq : ∀ j : Fin D,
        P' j = C δ * ∑ a : Fin A_deg, monomial a.1 (algebraMap E₂ L (p j a)) := fun j ↦ by
      ext d; simp only [P', coeff_C_mul, coeff_sum_monomial_fin, IntermediateField.algebraMap_apply]
      split_ifs with hd <;> [exact hR_eval (j, ⟨d, hd⟩); simp]
    have hP'_ne : ∃ j : Fin D, P' j ≠ 0 := by
      by_contra! hall; apply hp_ne; funext j a
      have := congr_arg (fun q ↦ q.coeff a.1) (hall j)
      simp only [P', coeff_sum_monomial_fin, a.2, ↓reduceDIte, hR_eval, coeff_zero] at this
      exact Subtype.ext ((mul_eq_zero.mp this).resolve_left hδ_ne)
    have hP'_sum : ∑ j : Fin D, P' j * f₀ ^ j.1 = 0 := by
      simp only [hP'_eq, mul_assoc, ← Finset.mul_sum, hp_sum, mul_zero]
    obtain ⟨j₀, h₀, hPj₀_ne, hh₀_def, hf₀_h₀⟩ := factor_lowest_pow hf₀_ne P' hP'_ne hP'_sum
    have hh₀_ne : h₀ ≠ 0 := fun h0 ↦ hPj₀_ne (by simpa [h0] using hf₀_h₀.symm)
    let B₀ := Finset.univ.sup fun x : Fin D × Fin A_deg ↦ (R_p x).natDegree
    have hR_span : ∀ x : Fin D × Fin A_deg,
        aeval (t ^ 2) (R_p x) = ∑ c : Fin (B₀ + 1), (R_p x).coeff c.1 • t ^ (2 * c.1) := fun x ↦ by
      have hdeg : (R_p x).natDegree < B₀ + 1 :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun y ↦ (R_p y).natDegree) (Finset.mem_univ x))
      conv_lhs => rw [as_sum_range' (R_p x) (B₀ + 1) hdeg]
      rw [map_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [aeval_monomial, Algebra.smul_def, pow_mul]
    have hh₀_coeff : ∀ d : ℕ, h₀.coeff d ∈ V ^ (2 * B₀ + D) := fun d ↦ by
      rw [hh₀_def, coeff_neg, finsetSum_coeff]
      refine neg_mem (sum_mem fun j _ ↦ ?_)
      split_ifs with hj
      · rw [coeff_mul]; refine sum_mem fun uv _ ↦ ?_
        simp only [P', coeff_sum_monomial_fin]
        split_ifs with hu
        · rw [hR_span, Finset.sum_mul]
          refine sum_mem fun c _ ↦ ?_
          rw [smul_mul_assoc]; refine Submodule.smul_mem _ _ ?_
          rw [pow_add]
          exact Submodule.mul_mem_mul (pow_mem_pow_of_one_mem h1V htV (by omega))
            (hV_mono (by omega) ((hf₀_pow_span (j.1 - j₀.1 - 1)).2 uv.2))
        · simp
      · simp
    let M := B₀ + 1
    let m₀ := h₀.natDegree + 1
    let G_M : L[X] := ∑ c : Fin (M + 1), monomial (c.1 * m₀) (t ^ (2 * c.1))
    let H_M : L[X] := G_M * h₀
    have hHM_coeff : ∀ d : ℕ, H_M.coeff d ∈ V ^ (2 * M + (2 * B₀ + D)) := fun d ↦ by
      dsimp only [H_M, G_M]; rw [Finset.sum_mul, finsetSum_coeff]
      refine sum_mem fun c _ ↦ ?_
      rw [coeff_monomial_mul_ite]
      split_ifs with hc
      · rw [pow_add]
        exact Submodule.mul_mem_mul (pow_mem_pow_of_one_mem h1V htV (by omega)) (hh₀_coeff _)
      · simp
    let S_even : Submodule k L :=
      Submodule.span k (Set.range fun r : Fin (M + B₀ + 1) ↦ t ^ (2 * r.1))
    have hprod_le_even : coeffSpan k (f₀ * H_M) ≤ S_even := by
      have hmul_eq : f₀ * H_M = G_M * P' j₀ := by
        dsimp only [H_M]; rw [mul_left_comm, hf₀_h₀]
      rw [hmul_eq, coeffSpan, Submodule.span_le]; rintro _ ⟨d, rfl⟩
      dsimp only [G_M]; rw [SetLike.mem_coe, Finset.sum_mul, finsetSum_coeff]
      refine sum_mem fun c _ ↦ ?_
      rw [coeff_monomial_mul_ite]
      split_ifs with hc
      · simp only [P', coeff_sum_monomial_fin]
        split_ifs with ha
        · rw [hR_span, Finset.mul_sum]
          refine sum_mem fun r _ ↦ ?_
          rw [mul_smul_comm, ← pow_add, show 2 * c.1 + 2 * r.1 = 2 * (c.1 + r.1) by omega]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨c.1 + r.1, by omega⟩, rfl⟩)
        · simp
      · simp
    let w := h₀.leadingCoeff
    have hw_ne : w ≠ 0 := leadingCoeff_ne_zero.mpr hh₀_ne
    have hHM_at : ∀ c : Fin (M + 1), t ^ (2 * c.1) * w ∈ coeffSpan k H_M := fun c ↦ by
      suffices H_M.coeff (c.1 * m₀ + h₀.natDegree) = t ^ (2 * c.1) * w by
        exact this ▸ Submodule.subset_span ⟨c.1 * m₀ + h₀.natDegree, rfl⟩
      dsimp only [H_M, G_M]; rw [Finset.sum_mul, finsetSum_coeff]
      rw [Finset.sum_eq_single c]
      · rw [coeff_monomial_mul_ite, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_right _ _) h),
          Nat.add_sub_cancel_left, coeff_natDegree]
      · intro c' _ hc'
        rw [coeff_monomial_mul_ite]
        split_ifs with hle
        · have hlt : c'.1 < c.1 := by
            by_contra! hge
            have : c.1 + 1 ≤ c'.1 := lt_of_le_of_ne hge (Fin.val_ne_of_ne hc').symm
            have : (c.1 + 1) * m₀ ≤ c'.1 * m₀ := Nat.mul_le_mul_right m₀ this
            dsimp only [m₀] at this hle; nlinarith
          have hstep : m₀ ≤ (c.1 - c'.1) * m₀ := Nat.le_mul_of_pos_left m₀ (by omega)
          have hdiff : (c.1 - c'.1) * m₀ = c.1 * m₀ - c'.1 * m₀ := Nat.mul_sub_right_distrib _ _ _
          have hle_mul : c'.1 * m₀ ≤ c.1 * m₀ := Nat.mul_le_mul_right m₀ hlt.le
          have hgt_deg : h₀.natDegree < c.1 * m₀ + h₀.natDegree - c'.1 * m₀ := by
            have h1 : m₀ ≤ c.1 * m₀ - c'.1 * m₀ := hdiff ▸ hstep
            have h2 : c.1 * m₀ - c'.1 * m₀ + c'.1 * m₀ = c.1 * m₀ := Nat.sub_add_cancel hle_mul
            have h3 : m₀ = h₀.natDegree + 1 := rfl
            omega
          rw [coeff_eq_zero_of_natDegree_lt hgt_deg, mul_zero]
        · rfl
      · intro h; exact absurd (Finset.mem_univ c) h
    have hall_even : ∀ n : Fin (2 * M + 2), t ^ n.1 * w ∈ S_even := fun n ↦ by
      refine hprod_le_even ?_
      rw [hgauss_V _ H_M hHM_coeff]
      let c : Fin (M + 1) := ⟨n.1 / 2, by omega⟩
      have hdiv : n.1 = 2 * c.1 + n.1 % 2 := (Nat.div_add_mod n.1 2).symm
      rcases Nat.mod_two_eq_zero_or_one n.1 with hmod | hmod
      · rw [hdiv, hmod, add_zero, ← one_mul (t ^ (2 * c.1) * w)]
        exact Submodule.mul_mem_mul h1V (hHM_at c)
      · rw [hdiv, hmod, pow_add, pow_one, mul_comm (t ^ (2 * c.1)) t, mul_assoc]
        exact Submodule.mul_mem_mul htV (hHM_at c)
    let g_even : Fin (2 * M + 2) → S_even := fun n ↦ ⟨t ^ n.1 * w, hall_even n⟩
    have hg_lin : LinearIndependent k g_even := by
      rw [Fintype.linearIndependent_iff]
      intro α hα n₀
      by_contra hα0
      have hval := congr_arg Subtype.val hα
      simp only [g_even, Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] at hval
      have hval' : (∑ i : Fin (2 * M + 2), α i • t ^ i.1) * w = 0 := by
        simpa only [Finset.sum_mul, smul_mul_assoc] using hval
      have hsum0 : ∑ i : Fin (2 * M + 2), α i • t ^ i.1 = 0 :=
        (mul_eq_zero.mp hval').resolve_right hw_ne
      let q_t : k[X] := ∑ i : Fin (2 * M + 2), monomial i.1 (α i)
      have hqt_ne : q_t ≠ 0 := fun h0 ↦ hα0 <| by
        have h0c := congr_arg (fun q ↦ q.coeff n₀.1) h0
        rw [coeff_zero, coeff_sum_monomial_fin (fun i : Fin (2 * M + 2) ↦ α i) n₀.1] at h0c
        simpa [n₀.2] using h0c
      have hqt_eval : aeval t q_t = 0 := by
        simpa [q_t, map_sum, aeval_monomial, Algebra.smul_def] using hsum0
      exact ht_trans ⟨q_t, hqt_ne, hqt_eval⟩
    have : FiniteDimensional k S_even := FiniteDimensional.span_of_finite k (Set.finite_range _)
    have hcard_le := hg_lin.fintype_card_le_finrank
    have hS_le : Module.finrank k S_even ≤ M + B₀ + 1 := by
      have hcard := finrank_span_le_card (R := k)
        (Set.range fun r : Fin (M + B₀ + 1) ↦ t ^ (2 * r.1))
      exact hcard.trans (by simpa using Finset.card_image_le.trans (by simp))
    simp only [Fintype.card_fin] at hcard_le
    dsimp only [M] at hcard_le hS_le; omega

end Refutation

section PublicTheorems

/-- **Loper–Roitman subspace rank-one theorem**: if `k ⊆ L` is a field extension, `V` is a
finite-dimensional `k`-subspace of `L` with `1 ∈ V`, and a nonzero polynomial `f₀ : L[X]`
satisfies `coeffSpan k (f₀ * H) = V * coeffSpan k H` whenever `H : L[X]` has coefficients in
`V ^ N`, then `Module.finrank k V ≤ 1`. -/
theorem finrank_le_one_of_coeffSpan_mul {k L : Type*} [Field k] [Field L] [Algebra k L]
    {V : Submodule k L} [FiniteDimensional k V] (h1V : (1 : L) ∈ V)
    {f₀ : L[X]} (hf₀_ne : f₀ ≠ 0)
    (hgauss : ∀ (N : ℕ) (H : L[X]), (∀ j : ℕ, H.coeff j ∈ V ^ N) →
      coeffSpan k (f₀ * H) = V * coeffSpan k H) :
    Module.finrank k V ≤ 1 := by
  by_contra! hdim
  exact refute_domain_subspace (m := f₀.natDegree + 1) h1V hdim hf₀_ne
    (fun d hd ↦ coeff_eq_zero_of_natDegree_lt (by omega : f₀.natDegree < d)) hgauss

/-- Under the hypotheses of `Polynomial.finrank_le_one_of_coeffSpan_mul`, the `k`-dimension of
`V` equals `1`. -/
theorem finrank_eq_one_of_coeffSpan_mul {k L : Type*} [Field k] [Field L] [Algebra k L]
    {V : Submodule k L} [FiniteDimensional k V] (h1V : (1 : L) ∈ V)
    {f₀ : L[X]} (hf₀_ne : f₀ ≠ 0)
    (hgauss : ∀ (N : ℕ) (H : L[X]), (∀ j : ℕ, H.coeff j ∈ V ^ N) →
      coeffSpan k (f₀ * H) = V * coeffSpan k H) :
    Module.finrank k V = 1 := by
  have hle := finrank_le_one_of_coeffSpan_mul h1V hf₀_ne hgauss
  have hne : V ≠ ⊥ := fun hbot ↦ one_ne_zero (hbot ▸ h1V)
  have hnt : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hpos : 0 < Module.finrank k V := Module.finrank_pos
  omega

end PublicTheorems

section Witnesses

/-- Over `ℚ`, the `1`-dimensional subspace `V = span ℚ {1}` satisfies the Gaussian
coefficient-span identity for `f₀ = 1 + X`, realizing the rank-one case of
`Polynomial.finrank_eq_one_of_coeffSpan_mul`. -/
theorem coeffSpan_mul_singleton_one_rat :
    let V : Submodule ℚ ℚ := Submodule.span ℚ {(1 : ℚ)}
    let f₀ : ℚ[X] := 1 + X
    Module.finrank ℚ V = 1 ∧
      ∀ (N : ℕ) (H : ℚ[X]), (∀ j : ℕ, H.coeff j ∈ V ^ N) →
        coeffSpan ℚ (f₀ * H) = V * coeffSpan ℚ H := by
  intro V f₀
  have hV_top : V = ⊤ := by
    rw [eq_top_iff]; intro x _; exact Submodule.mem_span_singleton.mpr ⟨x, by simp⟩
  have hfin : Module.finrank ℚ V = 1 := by
    rw [hV_top, finrank_top, Module.finrank_self]
  refine ⟨hfin, fun N H _ ↦ ?_⟩
  have htop_mul : ∀ W : Submodule ℚ ℚ, (⊤ : Submodule ℚ ℚ) * W = W := fun W ↦ by
    refine le_antisymm (Submodule.mul_le.mpr fun x _ y hy ↦ ?_)
      (fun y hy ↦ by simpa using Submodule.mul_mem_mul (Submodule.mem_top (x := (1 : ℚ))) hy)
    simpa [smul_eq_mul] using W.smul_mem x hy
  rw [hV_top, htop_mul]
  refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_) ?_
  · rw [coeffSpan]
    by_cases hH0 : H = 0
    · subst hH0; rcases hx with ⟨d, rfl⟩; simp
    · have hH_coeff : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hH0
      have hc' : (x * H.leadingCoeff⁻¹) • H.coeff H.natDegree = x := by
        rw [coeff_natDegree, smul_eq_mul, inv_mul_cancel_right₀ hH_coeff]
      rw [← hc']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨H.natDegree, rfl⟩)
  · by_cases hH0 : H = 0
    · subst hH0; simp [coeffSpan]
    · have hmul_ne : f₀ * H ≠ 0 := by
        refine mul_ne_zero (fun h0 ↦ ?_) hH0
        have := congr_arg (fun p ↦ p.coeff 0) h0
        norm_num [f₀] at this
      have hcoeff_ne : (f₀ * H).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hmul_ne
      intro x _
      rw [coeffSpan]
      have hc' : (x * (f₀ * H).leadingCoeff⁻¹) •
          (f₀ * H).coeff (f₀ * H).natDegree = x := by
        rw [coeff_natDegree, smul_eq_mul, inv_mul_cancel_right₀ hcoeff_ne]
      rw [← hc']
      exact Submodule.smul_mem _ _ (mem_coeffSpan_of_coeff ℚ (f₀ * H) _)

/-- Over `K := FractionRing ℚ[X]`, the `2`-dimensional `ℚ`-subspace `V = span ℚ {1, X}` fails the
Gaussian coefficient-span identity on `f₀ = 1 + X * T` and `H = 1 - X * T`: `X` lies in
`V * coeffSpan ℚ H` but not in `coeffSpan ℚ (f₀ * H)`. -/
theorem exists_not_coeffSpan_mul_span_one_X_rat :
    let xK : FractionRing ℚ[X] := algebraMap ℚ[X] (FractionRing ℚ[X]) X
    let V : Submodule ℚ (FractionRing ℚ[X]) := Submodule.span ℚ {(1 : FractionRing ℚ[X]), xK}
    let f₀ : (FractionRing ℚ[X])[X] := 1 + C xK * X
    let H : (FractionRing ℚ[X])[X] := 1 - C xK * X
    (∀ j : ℕ, H.coeff j ∈ V ^ 1) ∧
      xK ∈ V * coeffSpan ℚ H ∧
      xK ∉ coeffSpan ℚ (f₀ * H) := by
  intro xK V f₀ H
  have h1V : (1 : FractionRing ℚ[X]) ∈ V := Submodule.subset_span (by simp)
  have hxV : xK ∈ V := Submodule.subset_span (by simp)
  have hH_mem : ∀ j : ℕ, H.coeff j ∈ V ^ 1 := fun j ↦ by
    rw [pow_one]
    rcases j with _ | _ | j
    · simpa [H] using h1V
    · simpa [H, coeff_one] using neg_mem hxV
    · simp [H, coeff_one]
  have hx_in_rhs : xK ∈ V * coeffSpan ℚ H := by
    have h0 : H.coeff 0 = 1 := by simp [H]
    rw [← mul_one xK, ← h0]
    exact Submodule.mul_mem_mul hxV (mem_coeffSpan_of_coeff ℚ H 0)
  have hprod : f₀ * H = 1 - C (xK ^ 2) * X ^ 2 := by
    dsimp only [f₀, H]; rw [← sq_sub_sq, one_pow, mul_pow, C_pow]
  have hcoeff_mem : ∀ y ∈ coeffSpan ℚ (f₀ * H),
      ∃ a b : ℚ, y = algebraMap ℚ[X] (FractionRing ℚ[X]) (C a + C b * X ^ 2) := fun y hy ↦ by
    rw [coeffSpan] at hy
    refine Submodule.span_induction (fun _ ⟨d, hd⟩ ↦ ?_) ⟨0, 0, by simp⟩
      (fun u v _ _ ⟨a₁, b₁, ha⟩ ⟨a₂, b₂, hb⟩ ↦ ⟨a₁ + a₂, b₁ + b₂, by
        rw [ha, hb, ← map_add]; congr 1
        simp only [map_add]; ring⟩)
      (fun q u _ ⟨a, b, hu⟩ ↦ ⟨q * a, q * b, by
        rw [hu, Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ ℚ[X] (FractionRing ℚ[X]),
          ← map_mul]
        congr 1; simp [mul_add, mul_assoc]⟩) hy
    subst hd
    rw [hprod, coeff_sub, coeff_one, coeff_C_mul_X_pow]
    rcases d with _ | _ | _ | d
    · exact ⟨1, 0, by simp⟩
    · refine ⟨0, 0, ?_⟩; simp
    · refine ⟨0, -1, ?_⟩; simp [xK]
    · refine ⟨0, 0, ?_⟩; simp
  have hx_notin : xK ∉ coeffSpan ℚ (f₀ * H) := by
    intro hx
    obtain ⟨a, b, hab⟩ := hcoeff_mem xK hx
    have heq := IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]) hab
    have h1 := congr_arg (fun p : ℚ[X] ↦ p.coeff 1) heq
    simp at h1
  exact ⟨hH_mem, hx_in_rhs, hx_notin⟩

end Witnesses

end Polynomial
