/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.Dunkl
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Algebraic Sekiguchi–Dunkl Identity for Symmetric Multivariate Polynomials

This module establishes the exact algebraic Sekiguchi–Dunkl determinant identity on symmetric
multivariate polynomials over any commutative ring $R$ and any parameter $\theta \in R$, together
with symmetry and homogeneity properties of the product of rational Dunkl operators
$\prod_{n=0}^{d-1} \tilde{\xi}_n$.

## Main definitions

- `PaperLib.MvPolynomial.vandermondeDesc`: descending-order Vandermonde polynomial
  $\Delta_d(X) = \prod_{0 \le i < j < d} (X_i - X_j)$.
- `PaperLib.MvPolynomial.sekiguchiPolyRowOp`: polynomial Sekiguchi row differential operator
  $X_n^k \partial_n + k \theta X_n^{k-1}$ (with $k = 0$ given by $\partial_n$).
- `PaperLib.MvPolynomial.sekiguchiPolyDet`: polynomial Sekiguchi determinant operator
  $\sum_{\sigma \in S_d} \mathrm{sgn}(\sigma) \prod_n \mathcal{R}_{n, d - 1 - \sigma(n)}$.
- `PaperLib.MvPolynomial.prodDunklOp`: product of rational Dunkl operators
  $\tilde{\xi}_0 \cdots \tilde{\xi}_{d-1}$.

## Main results

- `PaperLib.MvPolynomial.isSymmetric_prodDunklOp`,
  `PaperLib.MvPolynomial.isHomogeneous_prodDunklOp`,
  `PaperLib.MvPolynomial.prodDunklOp_eq_zero_of_isHomogeneous_lt`: symmetry and degree-lowering
  properties of `prodDunklOp`.
- `PaperLib.MvPolynomial.sekiguchiPolyDet_eq_vandermondeDesc_mul_prodDunklOp`: exact
  Sekiguchi–Dunkl identity $\mathcal{S}_d(\theta) f = \Delta_d(X) \prod_{n=0}^{d-1} \tilde{\xi}_n f$
  for every symmetric polynomial $f$ and every $\theta \in R$, proved by direct algebraic induction
  on the number of variables under standard Lean axioms.

## References

- J. Sekiguchi, *Zonal spherical functions on some symmetric spaces*, Publ. RIMS Kyoto Univ. 12
  (1977), 455–459.
- A. Debiard, *Système différentiel hypergéométrique et parties radiales des opérateurs invariants
  des espaces symétriques de type $BC_p$*, Lecture Notes in Math. 1296 (1988), 42–124 (see also
  C. R. Acad. Sci. Paris 296 (1983), 529–532).
- C. F. Dunkl, *Differential-difference operators associated to reflection groups*, Trans. Amer.
  Math. Soc. 311 (1989), 167–183.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995.
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

open Finset

/-! ### 1. Public Definitions and Properties of `prodDunklOp` -/

section PublicDefs

variable {R : Type*} [CommRing R]

private def foldrLinear {α M : Type*} [AddCommMonoid M] [Module R M]
    (T : α → M →ₗ[R] M) : List α → M →ₗ[R] M
  | [] => LinearMap.id
  | a :: L => T a ∘ₗ foldrLinear T L

private lemma foldrLinear_apply {α M : Type*} [AddCommMonoid M] [Module R M]
    (T : α → M →ₗ[R] M) (L : List α) (x : M) :
    foldrLinear T L x = L.foldr (fun a g ↦ T a g) x := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [foldrLinear, ih]

private lemma foldr_comm_perm {α β : Type*} (F : α → β → β)
    (hcomm : ∀ a b x, F a (F b x) = F b (F a x)) {L₁ L₂ : List α} (hperm : L₁.Perm L₂) (x : β) :
    L₁.foldr F x = L₂.foldr F x := by
  induction hperm generalizing x with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, ih]
  | swap a b l => simp only [List.foldr_cons, hcomm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ x).trans (ih₂ x)

private lemma foldr_comm_perm_of_nodup {α β : Type*} (F : α → β → β)
    (hcomm : ∀ a b, a ≠ b → ∀ x, F a (F b x) = F b (F a x)) {L₁ L₂ : List α}
    (hperm : L₁.Perm L₂) (hL₁ : L₁.Nodup) (x : β) :
    L₁.foldr F x = L₂.foldr F x := by
  induction hperm generalizing x with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.foldr_cons]
    rw [ih (List.nodup_cons.mp hL₁).2]
  | swap a b l =>
    have hnd := List.nodup_cons.mp hL₁
    have hba : b ≠ a := fun h ↦ hnd.1 (h ▸ List.mem_cons_self)
    simp only [List.foldr_cons, hcomm b a hba]
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ hL₁ x).trans (ih₂ (h₁.nodup_iff.mp hL₁) x)

private lemma list_map_finRange_perm {d : ℕ} (e : Equiv.Perm (Fin d)) :
    ((List.finRange d).map e).Perm (List.finRange d) :=
  (List.perm_ext_iff_of_nodup ((List.nodup_finRange d).map e.injective)
    (List.nodup_finRange d)).mpr fun i ↦
    ⟨fun _ ↦ List.mem_finRange i, fun _ ↦ List.mem_map.mpr ⟨e.symm i, List.mem_finRange _, by simp⟩⟩

/-- The descending-order Vandermonde polynomial
$\Delta_d(X) = \prod_{0 \le i < j < d} (X_i - X_j)$ in `MvPolynomial (Fin d) R`. -/
noncomputable def vandermondeDesc (d : ℕ) : MvPolynomial (Fin d) R :=
  ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (X i - X j)

/-- Definitional expansion of `PaperLib.MvPolynomial.vandermondeDesc`. -/
theorem vandermondeDesc_def (d : ℕ) :
    (vandermondeDesc d : MvPolynomial (Fin d) R) =
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (X i - X j) := by
  unfold vandermondeDesc; rfl

/-- Evaluation of `PaperLib.MvPolynomial.vandermondeDesc` at a point `v : Fin d → R`. -/
@[simp]
theorem eval_vandermondeDesc (d : ℕ) (v : Fin d → R) :
    eval v (vandermondeDesc d) = ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (v i - v j) := by
  rw [vandermondeDesc_def, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- The $k$-th polynomial Sekiguchi row operator in variable $n$: $\partial_n$ for $k = 0$ and
$X_n^{k+1} \partial_n + (k+1)\theta X_n^k$ for $k + 1$. -/
noncomputable def sekiguchiPolyRowOp (d : ℕ) (θ : R) (n : Fin d) :
    ℕ → MvPolynomial (Fin d) R →ₗ[R] MvPolynomial (Fin d) R
  | 0 => (pderiv n : Derivation R (MvPolynomial (Fin d) R) (MvPolynomial (Fin d) R)).toLinearMap
  | k + 1 =>
    { toFun := fun g ↦ X n ^ (k + 1) * pderiv n g + C (((k + 1 : ℕ) : R) * θ) * X n ^ k * g
      map_add' := fun _ _ ↦ by simp only [map_add]; ring
      map_smul' := fun _ _ ↦ by simp only [smul_eq_C_mul, pderiv_C_mul, RingHom.id_apply]; ring }

/-- Action of `PaperLib.MvPolynomial.sekiguchiPolyRowOp` at degree $0$. -/
@[simp]
theorem sekiguchiPolyRowOp_zero (d : ℕ) (θ : R) (n : Fin d) (g : MvPolynomial (Fin d) R) :
    sekiguchiPolyRowOp d θ n 0 g = pderiv n g := by unfold sekiguchiPolyRowOp; rfl

/-- Action of `PaperLib.MvPolynomial.sekiguchiPolyRowOp` at degree $k + 1$. -/
@[simp]
theorem sekiguchiPolyRowOp_succ (d : ℕ) (θ : R) (n : Fin d) (k : ℕ) (g : MvPolynomial (Fin d) R) :
    sekiguchiPolyRowOp d θ n (k + 1) g =
      X n ^ (k + 1) * pderiv n g + C (((k + 1 : ℕ) : R) * θ) * X n ^ k * g := by
  unfold sekiguchiPolyRowOp; rfl

/-- The polynomial Sekiguchi determinant operator on `MvPolynomial (Fin d) R`:
$$\sum_{\sigma \in S_d} \mathrm{sgn}(\sigma)
  \prod_{n=0}^{d-1} \mathcal{R}_{n, d - 1 - \sigma(n)}.$$ -/
noncomputable def sekiguchiPolyDet (d : ℕ) (θ : R) :
    MvPolynomial (Fin d) R →ₗ[R] MvPolynomial (Fin d) R :=
  ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : R) •
    foldrLinear (fun n ↦ sekiguchiPolyRowOp d θ n (d - 1 - (σ n).1)) (List.finRange d)

/-- Definitional expansion of `PaperLib.MvPolynomial.sekiguchiPolyDet`. -/
theorem sekiguchiPolyDet_def (d : ℕ) (θ : R) (f : MvPolynomial (Fin d) R) :
    sekiguchiPolyDet d θ f =
      ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : R) •
        ((List.finRange d).foldr
          (fun n g ↦ sekiguchiPolyRowOp d θ n (d - 1 - (σ n).1) g) f) := by
  unfold sekiguchiPolyDet
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, foldrLinear_apply]

/-- The ordered product of all rational Dunkl operators $\tilde{\xi}_0 \cdots \tilde{\xi}_{d-1}$ on
`MvPolynomial (Fin d) R`. -/
noncomputable def prodDunklOp (d : ℕ) (θ : R) :
    MvPolynomial (Fin d) R →ₗ[R] MvPolynomial (Fin d) R :=
  foldrLinear (dunklOp d θ) (List.finRange d)

/-- Definitional expansion of `PaperLib.MvPolynomial.prodDunklOp`. -/
theorem prodDunklOp_def (d : ℕ) (θ : R) (f : MvPolynomial (Fin d) R) :
    prodDunklOp d θ f = (List.finRange d).foldr (fun n g ↦ dunklOp d θ n g) f := by
  unfold prodDunklOp; exact foldrLinear_apply _ _ _

/-- The product of all rational Dunkl operators preserves symmetric polynomials. -/
theorem isSymmetric_prodDunklOp (d : ℕ) (θ : R) {f : MvPolynomial (Fin d) R}
    (hf : f.IsSymmetric) : (prodDunklOp d θ f).IsSymmetric := by
  intro e; rw [prodDunklOp_def]
  have hren : ∀ (L : List (Fin d)) (g : MvPolynomial (Fin d) R),
      rename e (L.foldr (fun n h ↦ dunklOp d θ n h) g) =
        (L.map e).foldr (fun n h ↦ dunklOp d θ n h) (rename e g) := fun L g ↦ by
    induction L with
    | nil => rfl
    | cons n L ih => simp only [List.foldr_cons, List.map_cons, rename_dunklOp, ih]
  rw [hren, hf e]
  exact foldr_comm_perm (fun n g ↦ dunklOp d θ n g) (dunklOp_comm θ) (list_map_finRange_perm e) f

/-- The product of all $d$ rational Dunkl operators lowers homogeneous degree by $d$. -/
theorem isHomogeneous_prodDunklOp (d : ℕ) (θ : R) {m : ℕ} {f : MvPolynomial (Fin d) R}
    (hf : f.IsHomogeneous m) : (prodDunklOp d θ f).IsHomogeneous (m - d) := by
  have hgen : ∀ (L : List (Fin d)),
      (L.foldr (fun n g ↦ dunklOp d θ n g) f).IsHomogeneous (m - L.length) := fun L ↦ by
    induction L with
    | nil => simpa using hf
    | cons n L ih =>
      simp only [List.foldr_cons, List.length_cons, Nat.sub_add_eq]; exact ih.dunklOp_pred
  rw [prodDunklOp_def]; simpa [List.length_finRange] using hgen (List.finRange d)

/-- The product of all $d$ rational Dunkl operators annihilates any homogeneous polynomial of
degree strictly less than $d$. -/
theorem prodDunklOp_eq_zero_of_isHomogeneous_lt (d : ℕ) (θ : R) {m : ℕ} (hm : m < d)
    {f : MvPolynomial (Fin d) R} (hf : f.IsHomogeneous m) : prodDunklOp d θ f = 0 := by
  have hdeg : ∀ (K : List (Fin d)),
      (K.foldr (fun n g ↦ dunklOp d θ n g) f).IsHomogeneous (m - K.length) := fun K ↦ by
    induction K with
    | nil => simpa using hf
    | cons a K ihK =>
      simp only [List.foldr_cons, List.length_cons, Nat.sub_add_eq]; exact ihK.dunklOp_pred
  have hgen : ∀ (L : List (Fin d)), m < L.length → L.foldr (fun n g ↦ dunklOp d θ n g) f = 0 := by
    intro L; induction L with
    | nil => intro h; exact absurd h (Nat.not_lt_zero m)
    | cons n L ih =>
      intro hlt; simp only [List.foldr_cons]
      by_cases hL : m < L.length
      · rw [ih hL, map_zero]
      · have h0 : (L.foldr (fun n g ↦ dunklOp d θ n g) f).IsHomogeneous 0 := by
          have : m = L.length := by simp only [List.length_cons] at hlt; omega
          simpa [this] using hdeg L
        exact h0.dunklOp_zero
  rw [prodDunklOp_def]; exact hgen (List.finRange d) (by simpa [List.length_finRange] using hm)

end PublicDefs

/-! ### 2. Direct Inductive Proof of the Sekiguchi–Dunkl Identity -/

section SekiguchiDunklProof

private lemma pderiv_X_pow_of_ne {R : Type*} [CommRing R] {d : ℕ} {a b : Fin d} (hab : a ≠ b)
    (k : ℕ) : pderiv a ((X b : MvPolynomial (Fin d) R) ^ k) = 0 := by
  rw [(pderiv a).leibniz_pow, pderiv_X_of_ne hab.symm, smul_zero, nsmul_zero]

private lemma sekiguchiPolyRowOp_comm {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    {n₁ n₂ : Fin d} (hne : n₁ ≠ n₂) (k₁ k₂ : ℕ) (g : MvPolynomial (Fin d) R) :
    sekiguchiPolyRowOp d θ n₁ k₁ (sekiguchiPolyRowOp d θ n₂ k₂ g) =
      sekiguchiPolyRowOp d θ n₂ k₂ (sekiguchiPolyRowOp d θ n₁ k₁ g) := by
  cases k₁ <;> cases k₂ <;>
    simp only [sekiguchiPolyRowOp_zero, sekiguchiPolyRowOp_succ, pderiv_mul, map_add, pderiv_C,
      pderiv_X_pow_of_ne hne, pderiv_X_pow_of_ne hne.symm, pderiv_comm n₁ n₂] <;> ring

private lemma rename_sekiguchiPolyRowOp {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    (τ : Equiv.Perm (Fin d)) (n : Fin d) (k : ℕ) (g : MvPolynomial (Fin d) R) :
    rename τ (sekiguchiPolyRowOp d θ n k g) = sekiguchiPolyRowOp d θ (τ n) k (rename τ g) := by
  cases k <;> simp only [sekiguchiPolyRowOp_zero, sekiguchiPolyRowOp_succ, map_add, map_mul,
    map_pow, rename_X, rename_C, pderiv_rename τ.injective]

private lemma sekiguchiPolyRowOp_mul_of_pderiv_zero {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    (n : Fin d) (k : ℕ) {p : MvPolynomial (Fin d) R} (hp : pderiv n p = 0)
    (g : MvPolynomial (Fin d) R) :
    sekiguchiPolyRowOp d θ n k (p * g) = p * sekiguchiPolyRowOp d θ n k g := by
  cases k <;> simp only [sekiguchiPolyRowOp_zero, sekiguchiPolyRowOp_succ, pderiv_mul, hp] <;> ring

private noncomputable def finSuccToPoly {R : Type*} [CommRing R] (d : ℕ) :
    MvPolynomial (Fin (d + 1)) R →ₐ[R] MvPolynomial (Fin d) (Polynomial R) :=
  MvPolynomial.aeval (Fin.cases (C Polynomial.X) (fun j ↦ X j))

private noncomputable def polyToFinSucc {R : Type*} [CommRing R] (d : ℕ) :
    MvPolynomial (Fin d) (Polynomial R) →+* MvPolynomial (Fin (d + 1)) R :=
  MvPolynomial.eval₂Hom (Polynomial.aeval (X (0 : Fin (d + 1)))).toRingHom
    (fun j : Fin d ↦ X j.succ)

private lemma finSuccToPoly_C {R : Type*} [CommRing R] (d : ℕ) (r : R) :
    finSuccToPoly d (C r : MvPolynomial (Fin (d + 1)) R) = C (Polynomial.C r) := by
  simp only [finSuccToPoly, aeval_C]
  exact IsScalarTower.algebraMap_apply R (Polynomial R) (MvPolynomial (Fin d) (Polynomial R)) r

private lemma polyToFinSucc_comp_finSuccToPoly {R : Type*} [CommRing R] (d : ℕ)
    (f : MvPolynomial (Fin (d + 1)) R) : polyToFinSucc d (finSuccToPoly d f) = f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [finSuccToPoly, polyToFinSucc]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    refine Fin.cases ?_ ?_ i
    · simp [finSuccToPoly, polyToFinSucc]
    · intro j; simp [finSuccToPoly, polyToFinSucc]

private lemma finSuccToPoly_injective {R : Type*} [CommRing R] (d : ℕ) :
    Function.Injective (finSuccToPoly (R := R) d) := fun f g hfg ↦ by
  rw [← polyToFinSucc_comp_finSuccToPoly d f, ← polyToFinSucc_comp_finSuccToPoly d g, hfg]

private lemma finSuccToPoly_pderiv {R : Type*} [CommRing R] (d : ℕ) (j : Fin d)
    (f : MvPolynomial (Fin (d + 1)) R) :
    finSuccToPoly d (pderiv j.succ f) = pderiv j (finSuccToPoly d f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [finSuccToPoly]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [pderiv_mul, map_add, map_mul, map_mul, hp, map_mul, pderiv_mul]
    refine Fin.cases ?_ ?_ i
    · simp [finSuccToPoly, pderiv_X_of_ne (Fin.succ_ne_zero j).symm]
    · intro k
      simp only [finSuccToPoly, aeval_X, Fin.cases_succ]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [pderiv_X_of_ne hkj, pderiv_X_of_ne (Fin.succ_injective _ |>.ne hkj)]

private lemma finSuccToPoly_rename_lift {R : Type*} [CommRing R] (d : ℕ) (σ : Equiv.Perm (Fin d))
    (f : MvPolynomial (Fin (d + 1)) R) :
    finSuccToPoly d (rename (Equiv.Perm.decomposeFin.symm (0, σ)) f) =
      rename σ (finSuccToPoly d f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [finSuccToPoly]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    refine Fin.cases ?_ ?_ i
    · simp [finSuccToPoly]
    · intro j; simp [finSuccToPoly]

private lemma finSuccToPoly_swapVar {R : Type*} [CommRing R] (d : ℕ) (i j : Fin d)
    (f : MvPolynomial (Fin (d + 1)) R) :
    finSuccToPoly d (swapVar i.succ j.succ f) = swapVar i j (finSuccToPoly d f) := by
  rw [swapVar_apply, swapVar_apply, ← finSuccToPoly_rename_lift]
  have hsw : Equiv.swap i.succ j.succ = Equiv.Perm.decomposeFin.symm (0, Equiv.swap i j) := by
    ext k
    refine Fin.cases ?_ ?_ k
    · simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
    · intro m
      simp only [Equiv.Perm.decomposeFin_symm_apply_succ]
      by_cases hmi : m = i
      · subst hmi; simp
      · by_cases hmj : m = j
        · subst hmj; simp
        · simp [Equiv.swap_apply_of_ne_of_ne hmi hmj,
            Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hmi)
              ((Fin.succ_injective _).ne hmj)]
  rw [hsw]

private lemma finSuccToPoly_divDiff {R : Type*} [CommRing R] (d : ℕ) (i j : Fin d)
    (f : MvPolynomial (Fin (d + 1)) R) :
    finSuccToPoly d (divDiff i.succ j.succ f) = divDiff i j (finSuccToPoly d f) := by
  by_cases hij : i = j
  · subst hij; simp
  refine eq_divDiff_of_mul_eq hij ?_
  calc (X i - X j : MvPolynomial (Fin d) (Polynomial R)) * finSuccToPoly d (divDiff i.succ j.succ f)
      = finSuccToPoly d ((X i.succ - X j.succ) * divDiff i.succ j.succ f) := by
        simp [finSuccToPoly]
    _ = finSuccToPoly d f - swapVar i j (finSuccToPoly d f) := by
        rw [mul_divDiff, map_sub, finSuccToPoly_swapVar]

private lemma finSuccToPoly_sekiguchiPolyRowOp {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    (j : Fin d) (k : ℕ) (g : MvPolynomial (Fin (d + 1)) R) :
    finSuccToPoly d (sekiguchiPolyRowOp (d + 1) θ j.succ k g) =
      sekiguchiPolyRowOp d (Polynomial.C θ) j k (finSuccToPoly d g) := by
  cases k with
  | zero => simp [finSuccToPoly_pderiv]
  | succ k =>
    simp only [sekiguchiPolyRowOp_succ, map_add, map_mul, map_pow, finSuccToPoly_pderiv,
      finSuccToPoly_C, map_natCast]
    have hX : finSuccToPoly d (X j.succ : MvPolynomial (Fin (d + 1)) R) = X j := by
      simp [finSuccToPoly]
    rw [hX]

private lemma swapVar_foldr_dunklOp_tail {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    (a : Fin d) (L : List (Fin d)) (ha : a ∉ L) (f : MvPolynomial (Fin (d + 1)) R) :
    swapVar 0 a.succ (L.foldr (fun j g ↦ dunklOp (d + 1) θ j.succ g) f) =
      L.foldr (fun j g ↦ dunklOp (d + 1) θ j.succ g) (swapVar 0 a.succ f) := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    simp only [List.mem_cons, not_or] at ha
    simp only [List.foldr_cons, swapVar_comp_dunklOp,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k)
        (Fin.succ_injective _ |>.ne (Ne.symm ha.1)),
      ih ha.2]

private lemma finSuccToPoly_foldr_dunklOp_tail {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    (L : List (Fin d)) (hL : L.Nodup) {f : MvPolynomial (Fin (d + 1)) R} (hf : f.IsSymmetric) :
    finSuccToPoly d (L.foldr (fun j g ↦ dunklOp (d + 1) θ j.succ g) f) =
      L.foldr (fun j g ↦ dunklOp d (Polynomial.C θ) j g) (finSuccToPoly d f) := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.foldr_cons]
    set h := L.foldr (fun j g ↦ dunklOp (d + 1) θ j.succ g) f
    have hfix : swapVar 0 k.succ h = h := by
      rw [swapVar_foldr_dunklOp_tail d θ k L hL.1 f, swapVar_apply, hf _]
    have hdiv0 : divDiff k.succ 0 h = 0 :=
      (eq_divDiff_of_mul_eq (Fin.succ_ne_zero k) (by
        rw [mul_zero, swapVar_comm, hfix, sub_self])).symm
    have herase : Finset.univ.erase k.succ = insert (0 : Fin (d + 1))
        ((Finset.univ.erase k).image Fin.succ) := by
      ext i; refine Fin.cases ?_ ?_ i
      · simp [(Fin.succ_ne_zero k).symm]
      · intro j; simp [Fin.succ_injective _ |>.eq_iff]
    rw [dunklOp_apply, dunklOp_apply, herase, Finset.sum_insert (by simp), hdiv0, zero_add,
      Finset.sum_image (fun _ _ _ _ heq ↦ Fin.succ_injective _ heq), map_add,
      finSuccToPoly_pderiv, ih hL.2, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_sum,
      finSuccToPoly_C]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by rw [finSuccToPoly_divDiff, ih hL.2]

private def liftPerm {d : ℕ} (τ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, τ)

private lemma liftPerm_zero {d : ℕ} (τ : Equiv.Perm (Fin d)) : liftPerm τ 0 = 0 := by
  simp [liftPerm]

private lemma liftPerm_succ {d : ℕ} (τ : Equiv.Perm (Fin d)) (j : Fin d) :
    liftPerm τ j.succ = (τ j).succ := by
  simp [liftPerm]

private lemma sign_liftPerm {d : ℕ} (τ : Equiv.Perm (Fin d)) :
    Equiv.Perm.sign (liftPerm τ) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : liftPerm (1 : Equiv.Perm (Fin d)) = 1 := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [liftPerm]
    rw [h1, map_one, map_one]
  | swap_mul σ a b hab ih =>
    have hmul : liftPerm (Equiv.swap a b * σ) = Equiv.swap a.succ b.succ * liftPerm σ := by
      ext i; refine Fin.cases ?_ ?_ i
      · simp [liftPerm_zero,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
      · intro j
        simp only [liftPerm_succ, Equiv.Perm.mul_apply]
        by_cases h1 : σ j = a
        · rw [h1]; simp
        · by_cases h2 : σ j = b
          · rw [h2]; simp
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h2,
              Equiv.swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne h1)
                (Fin.succ_injective _ |>.ne h2)]
    rw [hmul, map_mul, map_mul, ih, Equiv.Perm.sign_swap hab,
      Equiv.Perm.sign_swap (Fin.succ_injective _ |>.ne hab)]

private lemma sum_sign_smul_eq_zero_of_swap_inv {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {d : ℕ} {r m : Fin d} (hrm : r ≠ m) (T : Equiv.Perm (Fin d) → M)
    (hT : ∀ τ, T (Equiv.swap r m * τ) = T τ) :
    ∑ τ : Equiv.Perm (Fin d), ((Equiv.Perm.sign τ : ℤ) : R) • T τ = 0 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ : Equiv.Perm (Fin d) ↦
    Equiv.Perm.sign τ = 1)]
  have hneg : ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ ¬ Equiv.Perm.sign τ = 1),
      ((Equiv.Perm.sign τ : ℤ) : R) • T τ =
      - ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ Equiv.Perm.sign τ = 1),
        ((Equiv.Perm.sign τ : ℤ) : R) • T τ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun τ _ ↦ Equiv.swap r m * τ) ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | hm1
      · exact absurd h1 hτ
      · rw [map_mul, Equiv.Perm.sign_swap hrm, hm1]; decide
    · intro τ₁ _ τ₂ _ h
      have := congrArg (Equiv.swap r m * ·) h
      simpa [← mul_assoc] using this
    · intro τ hτ
      refine ⟨Equiv.swap r m * τ, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      rw [map_mul, Equiv.Perm.sign_swap hrm, hτ]; decide
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | hm1
      · exact absurd h1 hτ
      · have hpos : Equiv.Perm.sign (Equiv.swap r m * τ) = 1 := by
          rw [map_mul, Equiv.Perm.sign_swap hrm, hm1]; decide
        rw [hm1, hpos, hT τ]; simp
  rw [hneg, add_neg_cancel]

private lemma coeff_prod_X_sub_C_ge {A : Type*} [CommRing A] {ι : Type*}
    (s : Finset ι) (c : ι → A) :
    (∏ m ∈ s, (Polynomial.X - Polynomial.C (c m))).coeff s.card = 1 ∧
      ∀ k, s.card < k → (∏ m ∈ s, (Polynomial.X - Polynomial.C (c m))).coeff k = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun k hk ↦ ?_⟩
    simp only [Finset.card_empty] at hk
    rw [Finset.prod_empty, Polynomial.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hk)]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    set q := ∏ m ∈ s, (Polynomial.X - Polynomial.C (c m))
    have hcoeff : ∀ k, ((Polynomial.X - Polynomial.C (c a)) * q).coeff (k + 1) =
        q.coeff k - c a * q.coeff (k + 1) := fun k ↦ by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [hcoeff, ih.1, ih.2 _ (Nat.lt_succ_self _), mul_zero, sub_zero]
    · cases k with
      | zero => omega
      | succ k => rw [hcoeff, ih.2 k (by omega), ih.2 (k + 1) (by omega), mul_zero, sub_zero]

private lemma derivative_prod_X_sub_C {A : Type*} [CommRing A] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c : ι → A) :
    (∏ m ∈ s, (Polynomial.X - Polynomial.C (c m))).derivative =
      ∑ j ∈ s, ∏ m ∈ s.erase j, (Polynomial.X - Polynomial.C (c m)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih,
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hja : a ≠ j := fun h ↦ ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hja, Finset.prod_insert (by simp [ha])]

private lemma pderiv_zero_coeff_prod_X_sub_C {R : Type*} [CommRing R] (d : ℕ) (s : Finset (Fin d)) :
    ∀ k, pderiv (0 : Fin (d + 1))
      ((∏ m ∈ s, (Polynomial.X - Polynomial.C (X m.succ : MvPolynomial (Fin (d + 1)) R))).coeff k) =
      0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    intro k
    rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, map_sub,
      pderiv_mul, pderiv_X_of_ne (Fin.succ_ne_zero a), ih k, zero_mul, mul_zero, add_zero, sub_zero]
    cases k with
    | zero => simp
    | succ k => rw [Polynomial.coeff_X_mul]; exact ih k

private lemma vandermondeDesc_succ_eq_prod_mul {R : Type*} [CommRing R] (d : ℕ) :
    (vandermondeDesc (d + 1) : MvPolynomial (Fin (d + 1)) R) =
      (∏ j : Fin d, (X 0 - X j.succ)) *
        (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (X i.succ - X j.succ)) := by
  rw [vandermondeDesc_def, Fin.prod_univ_succ]
  congr 1
  · refine Finset.prod_bij (fun j hj ↦ j.pred (Fin.ne_of_gt (mem_Ioi.mp hj)))
      (fun _ _ ↦ mem_univ _)
      (fun a ha b hb hab ↦ by simpa [Fin.succ_pred] using congrArg Fin.succ hab)
      (fun j _ ↦ ⟨j.succ, mem_Ioi.mpr (Fin.succ_pos j), Fin.pred_succ j⟩)
      (fun j hj ↦ by simp [Fin.succ_pred])
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine Finset.prod_bij (fun j hj ↦ j.pred (Fin.ne_of_gt (lt_trans (Fin.succ_pos i)
        (mem_Ioi.mp hj))))
      (fun j hj ↦ mem_Ioi.mpr (by
        have := mem_Ioi.mp hj; rw [Fin.lt_def] at this ⊢; simp at this ⊢; omega))
      (fun a ha b hb hab ↦ by simpa [Fin.succ_pred] using congrArg Fin.succ hab)
      (fun j hj ↦ ⟨j.succ, mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (mem_Ioi.mp hj)),
        Fin.pred_succ j⟩)
      (fun j hj ↦ by simp [Fin.succ_pred])

private lemma prod_sub_mul_vandermondeTail_eq {R : Type*} [CommRing R] (d : ℕ) (j : Fin d) :
    (∏ m ∈ Finset.univ.erase j, (X 0 - X m.succ : MvPolynomial (Fin (d + 1)) R)) *
        (∏ a : Fin d, ∏ b ∈ Finset.Ioi a, (X a.succ - X b.succ)) =
      (∏ m ∈ Finset.univ.erase j, (X j.succ - X m.succ)) *
        swapVar 0 j.succ (∏ a : Fin d, ∏ b ∈ Finset.Ioi a, (X a.succ - X b.succ)) := by
  let Δ : MvPolynomial (Fin (d + 1)) R := ∏ a : Fin d, ∏ b ∈ Finset.Ioi a, (X a.succ - X b.succ)
  have hsplit : Δ = (∏ a ∈ Finset.Iio j, (X a.succ - X j.succ)) *
      (∏ b ∈ Finset.Ioi j, (X j.succ - X b.succ)) *
      (∏ a ∈ Finset.univ.erase j, ∏ b ∈ (Finset.Ioi a).erase j, (X a.succ - X b.succ)) := by
    dsimp only [Δ]
    rw [← Finset.mul_prod_erase _ _ (mem_univ j)]
    have hinner : ∀ a ∈ Finset.univ.erase j,
        (∏ b ∈ Finset.Ioi a, (X a.succ - X b.succ : MvPolynomial (Fin (d + 1)) R)) =
          (if a < j then X a.succ - X j.succ else 1) *
            ∏ b ∈ (Finset.Ioi a).erase j, (X a.succ - X b.succ) := fun a _ ↦ by
      split_ifs with haj
      · rw [← Finset.mul_prod_erase _ _ (mem_Ioi.mpr haj)]
      · rw [one_mul, Finset.erase_eq_of_notMem (by simp [haj])]
    rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib]
    have hIio : (∏ a ∈ Finset.univ.erase j,
        if a < j then (X a.succ - X j.succ : MvPolynomial (Fin (d + 1)) R) else 1) =
        ∏ a ∈ Finset.Iio j, (X a.succ - X j.succ) := by
      rw [← Finset.prod_filter]; congr 1; ext a; simp only [mem_filter, mem_erase, mem_univ,
        and_true, mem_Iio, and_iff_right_iff_imp]; exact fun h ↦ h.ne
    rw [hIio, mul_left_comm, mul_assoc]
  have hfix : swapVar 0 j.succ
      (∏ a ∈ Finset.univ.erase j, ∏ b ∈ (Finset.Ioi a).erase j,
        (X a.succ - X b.succ : MvPolynomial (Fin (d + 1)) R)) =
      ∏ a ∈ Finset.univ.erase j, ∏ b ∈ (Finset.Ioi a).erase j, (X a.succ - X b.succ) := by
    rw [map_prod]; refine Finset.prod_congr rfl fun a ha ↦ ?_
    rw [map_prod]; refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [map_sub, swapVar_X_of_ne (Fin.succ_ne_zero a)
        (Fin.succ_injective _ |>.ne (Finset.ne_of_mem_erase ha)),
      swapVar_X_of_ne (Fin.succ_ne_zero b)
        (Fin.succ_injective _ |>.ne (Finset.ne_of_mem_erase hb))]
  have hsw1 : swapVar 0 j.succ (∏ a ∈ Finset.Iio j,
        (X a.succ - X j.succ : MvPolynomial (Fin (d + 1)) R)) =
      ∏ a ∈ Finset.Iio j, (X a.succ - X 0) := by
    rw [map_prod]; refine Finset.prod_congr rfl fun a ha ↦ ?_
    rw [map_sub, swapVar_X_of_ne (Fin.succ_ne_zero a)
      (Fin.succ_injective _ |>.ne (mem_Iio.mp ha).ne), swapVar_X_right]
  have hsw2 : swapVar 0 j.succ (∏ b ∈ Finset.Ioi j,
        (X j.succ - X b.succ : MvPolynomial (Fin (d + 1)) R)) =
      ∏ b ∈ Finset.Ioi j, (X 0 - X b.succ) := by
    rw [map_prod]; refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [map_sub, swapVar_X_right, swapVar_X_of_ne (Fin.succ_ne_zero b)
      (Fin.succ_injective _ |>.ne (mem_Ioi.mp hb).ne')]
  have hunion : Finset.univ.erase j = Finset.Iio j ∪ Finset.Ioi j := by
    ext m; simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.Iio j) (Finset.Ioi j) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (mem_Iio.mp h1) (mem_Ioi.mp h2)
  change (∏ m ∈ Finset.univ.erase j, (X 0 - X m.succ)) * Δ =
    (∏ m ∈ Finset.univ.erase j, (X j.succ - X m.succ)) * swapVar 0 j.succ Δ
  rw [hsplit, map_mul, map_mul, hsw1, hsw2, hfix]
  set E : MvPolynomial (Fin (d + 1)) R :=
    ∏ a ∈ univ.erase j, ∏ b ∈ (Ioi a).erase j, (X a.succ - X b.succ)
  rw [hunion, Finset.prod_union hdisj, Finset.prod_union hdisj]
  have hpair : (∏ a ∈ Finset.Iio j, (X 0 - X a.succ : MvPolynomial (Fin (d + 1)) R)) *
      (∏ a ∈ Finset.Iio j, (X a.succ - X j.succ)) =
      (∏ a ∈ Finset.Iio j, (X j.succ - X a.succ)) * (∏ a ∈ Finset.Iio j, (X a.succ - X 0)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  set A₁ : MvPolynomial (Fin (d + 1)) R := ∏ x ∈ Iio j, (X 0 - X x.succ)
  set A₂ : MvPolynomial (Fin (d + 1)) R := ∏ x ∈ Ioi j, (X 0 - X x.succ)
  set B₁ : MvPolynomial (Fin (d + 1)) R := ∏ a ∈ Iio j, (X a.succ - X j.succ)
  set B₂ : MvPolynomial (Fin (d + 1)) R := ∏ b ∈ Ioi j, (X j.succ - X b.succ)
  set C₁ : MvPolynomial (Fin (d + 1)) R := ∏ a ∈ Iio j, (X j.succ - X a.succ)
  set C₂ : MvPolynomial (Fin (d + 1)) R := ∏ a ∈ Iio j, (X a.succ - X 0)
  calc A₁ * A₂ * (B₁ * B₂ * E) = (A₁ * B₁) * (A₂ * B₂ * E) := by ring
    _ = (C₁ * C₂) * (A₂ * B₂ * E) := by rw [hpair]
    _ = C₁ * B₂ * (C₂ * A₂ * E) := by ring

private lemma sum_coeff_mul_sekiguchiPolyRowOp {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    (a : Fin d) (g : MvPolynomial (Fin (d + 1)) R) :
    let p : Polynomial (MvPolynomial (Fin (d + 1)) R) :=
      ∏ m : Fin d, (Polynomial.X - Polynomial.C (X m.succ))
    ∑ k ∈ Finset.range (d + 1), p.coeff k * sekiguchiPolyRowOp (d + 1) θ a.succ k g =
      C θ * (∏ m ∈ Finset.univ.erase a, (X a.succ - X m.succ)) * g := by
  intro p
  have hdeg : p.natDegree ≤ d :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (by
      simpa [p] using (coeff_prod_X_sub_C_ge (Finset.univ : Finset (Fin d))
        (fun m : Fin d ↦ (X m.succ : MvPolynomial (Fin (d + 1)) R))).2)
  have hp_eval : ∑ k ∈ Finset.range (d + 1),
      p.coeff k * (X a.succ : MvPolynomial (Fin (d + 1)) R) ^ k = 0 := by
    rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Polynomial.eval_prod]
    exact Finset.prod_eq_zero (mem_univ a) (by simp)
  have hp_deriv : ∑ k ∈ Finset.range d,
      ((k + 1 : ℕ) : MvPolynomial (Fin (d + 1)) R) * p.coeff (k + 1) * X a.succ ^ k =
      ∏ m ∈ Finset.univ.erase a, (X a.succ - X m.succ) := by
    have hder_deg : p.derivative.natDegree ≤ d - 1 := by
      have := Polynomial.natDegree_derivative_le p; omega
    have hsum : p.derivative.eval (X a.succ) =
        ∑ k ∈ Finset.range d, p.derivative.coeff k * X a.succ ^ k := by
      cases d with
      | zero => exact a.elim0
      | succ d' =>
        exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (by simpa using hder_deg)) _
    rw [show (∑ k ∈ Finset.range d,
          ((k + 1 : ℕ) : MvPolynomial (Fin (d + 1)) R) * p.coeff (k + 1) * X a.succ ^ k) =
        p.derivative.eval (X a.succ) by
      rw [hsum]; refine Finset.sum_congr rfl fun k _ ↦ by
        rw [Polynomial.coeff_derivative]; push_cast; ring]
    dsimp only [p]
    rw [derivative_prod_X_sub_C, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    rw [Finset.sum_eq_single a]
    · simp [Polynomial.eval_prod]
    · intro m _ hma
      rw [Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hma.symm, mem_univ a⟩) (by simp)]
    · intro h; exact absurd (mem_univ a) h
  rw [Finset.sum_range_succ', sekiguchiPolyRowOp_zero]
  simp_rw [sekiguchiPolyRowOp_succ, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ k ∈ Finset.range d, p.coeff (k + 1) * (X a.succ ^ (k + 1) * pderiv a.succ g)) +
      p.coeff 0 * pderiv a.succ g =
      (∑ k ∈ Finset.range (d + 1), p.coeff k * X a.succ ^ k) * pderiv a.succ g := by
    rw [Finset.sum_range_succ', add_mul, Finset.sum_mul]; simp only [pow_zero, mul_one, mul_assoc]
  have h2 : (∑ k ∈ Finset.range d,
      p.coeff (k + 1) * (C (((k + 1 : ℕ) : R) * θ) * X a.succ ^ k * g)) =
      C θ * (∑ k ∈ Finset.range d,
        ((k + 1 : ℕ) : MvPolynomial (Fin (d + 1)) R) * p.coeff (k + 1) * X a.succ ^ k) * g := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, map_natCast]; ring
  calc (∑ k ∈ Finset.range d, p.coeff (k + 1) * (X a.succ ^ (k + 1) * pderiv a.succ g)) +
        (∑ k ∈ Finset.range d, p.coeff (k + 1) * (C (((k + 1 : ℕ) : R) * θ) * X a.succ ^ k * g)) +
        p.coeff 0 * pderiv a.succ g
      = ((∑ k ∈ Finset.range d, p.coeff (k + 1) * (X a.succ ^ (k + 1) * pderiv a.succ g)) +
          p.coeff 0 * pderiv a.succ g) +
        (∑ k ∈ Finset.range d, p.coeff (k + 1) * (C (((k +
          1 : ℕ) : R) * θ) * X a.succ ^ k * g)) := by
          abel
    _ = (∑ k ∈ Finset.range (d + 1), p.coeff k * X a.succ ^ k) * pderiv a.succ g +
        C θ * (∑ k ∈ Finset.range d,
          ((k + 1 : ℕ) : MvPolynomial (Fin (d + 1)) R) * p.coeff (k + 1) * X a.succ ^ k) * g := by
          rw [h1, h2]
    _ = C θ * (∏ m ∈ Finset.univ.erase a, (X a.succ - X m.succ)) * g := by
          rw [hp_eval, zero_mul, zero_add, hp_deriv]

private lemma sekiguchiPolyDet_succ_eq_sum_sub {R : Type*} [CommRing R] (d : ℕ) (θ : R)
    {f : MvPolynomial (Fin (d + 1)) R} (hf : f.IsSymmetric) :
    let p : Polynomial (MvPolynomial (Fin (d + 1)) R) :=
      ∏ m : Fin d, (Polynomial.X - Polynomial.C (X m.succ))
    let Q : Fin d → MvPolynomial (Fin (d + 1)) R :=
      fun j ↦ ∏ m ∈ Finset.univ.erase j, (X j.succ - X m.succ)
    let H : MvPolynomial (Fin (d + 1)) R :=
      ∑ τ : Equiv.Perm (Fin d), ((Equiv.Perm.sign τ : ℤ) : R) •
        ((List.finRange d).foldr
          (fun j g ↦ sekiguchiPolyRowOp (d + 1) θ j.succ (d - 1 - (τ j).1) g) f)
    sekiguchiPolyDet (d + 1) θ f =
      (∑ k ∈ Finset.range (d + 1), p.coeff k * sekiguchiPolyRowOp (d + 1) θ 0 k H) -
        C θ * ∑ j : Fin d, Q j * swapVar 0 j.succ H := by
  classical
  intro p Q H
  have hp_d : p.coeff d = 1 := by
    simpa [p] using (coeff_prod_X_sub_C_ge (Finset.univ : Finset (Fin d))
      (fun m : Fin d ↦ (X m.succ : MvPolynomial (Fin (d + 1)) R))).1
  have hp_pderiv : ∀ k, pderiv 0 (p.coeff k) = 0 :=
    pderiv_zero_coeff_prod_X_sub_C d Finset.univ
  have hQ_pderiv : ∀ j : Fin d, pderiv 0 (Q j) = 0 := by
    intro j
    have hprod : ∀ (s : Finset (Fin d)) (F : Fin d → MvPolynomial (Fin (d + 1)) R),
        (∀ a ∈ s, pderiv 0 (F a) = 0) → pderiv 0 (∏ a ∈ s, F a) = 0 := by
      intro s F hF; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, pderiv_mul, hF a (mem_insert_self a s),
          ih (fun b hb ↦ hF b (mem_insert_of_mem hb))]; ring
    refine hprod _ _ fun m _ ↦ by
      rw [map_sub, pderiv_X_of_ne (Fin.succ_ne_zero j), pderiv_X_of_ne (Fin.succ_ne_zero m),
        sub_self]
  -- Helper: tail foldr with arbitrary column function
  let tailOp (c : Fin d → ℕ) (L : List (Fin d)) : MvPolynomial (Fin (d + 1)) R :=
    L.foldr (fun a g ↦ sekiguchiPolyRowOp (d + 1) θ a.succ (c a) g) f
  have htail_perm : ∀ (c : Fin d → ℕ) {L₁ L₂ : List (Fin d)},
      L₁.Perm L₂ → L₁.Nodup → tailOp c L₁ = tailOp c L₂ := fun c {_ _} hperm hnd ↦
    foldr_comm_perm_of_nodup (fun a g ↦ sekiguchiPolyRowOp (d + 1) θ a.succ (c a) g)
      (fun a b hab g ↦ sekiguchiPolyRowOp_comm (d + 1) θ (Fin.succ_injective _ |>.ne hab) _ _ g)
      hperm hnd f
  have htail_congr : ∀ {c₁ c₂ : Fin d → ℕ} (L : List (Fin d)),
      (∀ a ∈ L, c₁ a = c₂ a) → tailOp c₁ L = tailOp c₂ L := fun L h ↦ by
    induction L with
    | nil => rfl
    | cons a L ih =>
      simp only [tailOp, List.foldr_cons]
      rw [h a List.mem_cons_self]
      exact congrArg (sekiguchiPolyRowOp (d + 1) θ a.succ _)
        (ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb)))
  -- Helper: swapVar 0 j.succ H
  have hswapH : ∀ j : Fin d, swapVar 0 j.succ H =
      ∑ τ : Equiv.Perm (Fin d), ((Equiv.Perm.sign τ : ℤ) : R) •
        sekiguchiPolyRowOp (d + 1) θ 0 (d - 1 - (τ j).1)
          (tailOp (fun a ↦ d - 1 - (τ a).1) ((List.finRange d).erase j)) := by
    intro j
    have hperm : (List.finRange d).Perm (j :: (List.finRange d).erase j) :=
      List.perm_cons_erase (List.mem_finRange j)
    have hnd : (j :: (List.finRange d).erase j).Nodup :=
      hperm.nodup_iff.mp (List.nodup_finRange d)
    have hfix_tail : ∀ (τ : Equiv.Perm (Fin d)) (L : List (Fin d)), j ∉ L →
        swapVar 0 j.succ (tailOp (fun a ↦ d - 1 - (τ a).1) L) =
          tailOp (fun a ↦ d - 1 - (τ a).1) L := by
      intro τ L hjL
      induction L with
      | nil => exact hf _
      | cons a L ih =>
        simp only [List.mem_cons, not_or] at hjL
        simp only [tailOp, List.foldr_cons, swapVar_apply, rename_sekiguchiPolyRowOp,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a)
            (Fin.succ_injective _ |>.ne (Ne.symm hjL.1))]
        rw [← swapVar_apply, ih hjL.2]
    dsimp only [H]
    rw [map_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_smul]
    congr 1
    change swapVar 0 j.succ (tailOp (fun a ↦ d - 1 - (τ a).1) (List.finRange d)) = _
    rw [htail_perm _ hperm (List.nodup_finRange d)]
    simp only [tailOp, List.foldr_cons, swapVar_apply, rename_sekiguchiPolyRowOp,
      Equiv.swap_apply_right]
    rw [← swapVar_apply, hfix_tail τ _ (List.nodup_cons.mp hnd).1]
  -- Split sekiguchiPolyDet into σ 0 = 0 and σ 0 ≠ 0
  rw [sekiguchiPolyDet_def]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ 0 = 0)]
  -- Part A: σ 0 = 0
  have hPartA : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ 0 = 0),
      ((Equiv.Perm.sign σ : ℤ) : R) •
        ((List.finRange (d + 1)).foldr
          (fun n g ↦ sekiguchiPolyRowOp (d + 1) θ n (d + 1 - 1 - (σ n).1) g) f) =
      p.coeff d * sekiguchiPolyRowOp (d + 1) θ 0 d H := by
    rw [hp_d, one_mul]
    have hbij : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ 0 = 0),
        ((Equiv.Perm.sign σ : ℤ) : R) •
          ((List.finRange (d + 1)).foldr
            (fun n g ↦ sekiguchiPolyRowOp (d + 1) θ n (d + 1 - 1 - (σ n).1) g) f) =
        ∑ τ : Equiv.Perm (Fin d), ((Equiv.Perm.sign τ : ℤ) : R) •
          sekiguchiPolyRowOp (d + 1) θ 0 d
            ((List.finRange d).foldr
              (fun j g ↦ sekiguchiPolyRowOp (d + 1) θ j.succ (d - 1 - (τ j).1) g) f) := by
      refine (Finset.sum_bij (fun τ _ ↦ liftPerm τ) ?_ ?_ ?_ ?_).symm
      · intro τ _; simp [liftPerm_zero]
      · intro τ₁ _ τ₂ _ h
        exact Equiv.ext fun j ↦
          Fin.succ_injective _ (by simpa [liftPerm_succ] using congrArg (· j.succ) h)
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        refine ⟨(Equiv.Perm.decomposeFin σ).2, Finset.mem_univ _, ?_⟩
        have hfst : (Equiv.Perm.decomposeFin σ).1 = 0 := by simpa [Equiv.Perm.decomposeFin] using hσ
        change Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin σ).2) = σ
        rw [← hfst, Prod.mk.eta, Equiv.Perm.decomposeFin.symm_apply_apply]
      · intro τ _
        rw [sign_liftPerm, List.finRange_succ, List.foldr_cons, List.foldr_map]
        simp only [liftPerm_zero, liftPerm_succ, Fin.val_zero, Fin.val_succ,
          Nat.add_sub_cancel, Nat.sub_zero]
        refine congrArg (((Equiv.Perm.sign τ : ℤ) : R) • ·) ?_
        refine congrArg (sekiguchiPolyRowOp (d + 1) θ 0 d) ?_
        exact htail_congr (List.finRange d) fun j _ ↦ by omega
    rw [hbij, map_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ by rw [map_smul]
  -- Part B: σ 0 ≠ 0
  have hPartB : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (d + 1)) ↦ ¬ σ 0 = 0),
      ((Equiv.Perm.sign σ : ℤ) : R) •
        ((List.finRange (d + 1)).foldr
          (fun n g ↦ sekiguchiPolyRowOp (d + 1) θ n (d + 1 - 1 - (σ n).1) g) f) =
      (∑ k ∈ Finset.range d, p.coeff k * sekiguchiPolyRowOp (d + 1) θ 0 k H) -
        C θ * ∑ j : Fin d, Q j * swapVar 0 j.succ H := by
    have hbij : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (d + 1)) ↦ ¬ σ 0 = 0),
        ((Equiv.Perm.sign σ : ℤ) : R) •
          ((List.finRange (d + 1)).foldr
            (fun n g ↦ sekiguchiPolyRowOp (d + 1) θ n (d + 1 - 1 - (σ n).1) g) f) =
        ∑ r : Fin d, ∑ τ : Equiv.Perm (Fin d),
          - (((Equiv.Perm.sign τ : ℤ) : R) •
            sekiguchiPolyRowOp (d + 1) θ 0 (d - 1 - r.1)
              (sekiguchiPolyRowOp (d + 1) θ (τ⁻¹ r).succ d
                (tailOp (fun a ↦ d - 1 - (τ a).1) ((List.finRange d).erase (τ⁻¹ r))))) := by
      rw [← Fintype.sum_prod_type']
      refine (Finset.sum_bij (fun p : Fin d × Equiv.Perm (Fin d) ↦
          fun _ ↦ Equiv.swap 0 p.1.succ * liftPerm p.2) ?_ ?_ ?_ ?_).symm
      · rintro ⟨r, τ⟩ _
        simp [liftPerm_zero, Fin.succ_ne_zero]
      · rintro ⟨r₁, τ₁⟩ _ ⟨r₂, τ₂⟩ _ h
        have hr : r₁ = r₂ := Fin.succ_injective _ (by
          simpa [liftPerm_zero] using congrArg (· (0 : Fin (d + 1))) h)
        subst hr
        have hτ : liftPerm τ₁ = liftPerm τ₂ := by
          have := congrArg (Equiv.swap (0 : Fin (d + 1)) r₁.succ * ·) h
          simpa [← mul_assoc] using this
        exact Prod.ext rfl (Equiv.ext fun j ↦
          Fin.succ_injective _ (by simpa [liftPerm_succ] using congrArg (· j.succ) hτ))
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        let r : Fin d := (σ 0).pred hσ
        let σ' : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 r.succ * σ
        have hσ'0 : σ' 0 = 0 := by
          simp [σ', r, Fin.succ_pred]
        refine ⟨(r, (Equiv.Perm.decomposeFin σ').2), Finset.mem_univ _, ?_⟩
        have hfst : (Equiv.Perm.decomposeFin σ').1 = 0 := by
          simpa [Equiv.Perm.decomposeFin] using hσ'0
        have hlift : liftPerm (Equiv.Perm.decomposeFin σ').2 = σ' := by
          change Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin σ').2) = σ'
          rw [← hfst, Prod.mk.eta, Equiv.Perm.decomposeFin.symm_apply_apply]
        rw [hlift]
        simp [σ', ← mul_assoc]
      · rintro ⟨r, τ⟩ _
        symm
        let σ := Equiv.swap (0 : Fin (d + 1)) r.succ * liftPerm τ
        change ((Equiv.Perm.sign σ : ℤ) : R) •
            ((List.finRange (d + 1)).foldr
              (fun n g ↦ sekiguchiPolyRowOp (d + 1) θ n (d + 1 - 1 - (σ n).1) g) f) = _
        have hsign : ((Equiv.Perm.sign σ : ℤ) : R) = - ((Equiv.Perm.sign τ : ℤ) : R) := by
          simp [σ, map_mul, Equiv.Perm.sign_swap (Fin.succ_ne_zero r).symm, sign_liftPerm]
        rw [hsign, neg_smul, List.finRange_succ, List.foldr_cons, List.foldr_map]
        congr 2
        have hσ0 : d + 1 - 1 - (σ 0).1 = d - 1 - r.1 := by
          simp [σ, liftPerm_zero]; omega
        rw [hσ0]
        congr 1
        let j := τ⁻¹ r
        have hperm : (List.finRange d).Perm (j :: (List.finRange d).erase j) :=
          List.perm_cons_erase (List.mem_finRange j)
        have hnd : (j :: (List.finRange d).erase j).Nodup :=
          hperm.nodup_iff.mp (List.nodup_finRange d)
        change tailOp (fun a ↦ d + 1 - 1 - (σ a.succ).1) (List.finRange d) = _
        rw [htail_perm _ hperm (List.nodup_finRange d)]
        simp only [tailOp, List.foldr_cons]
        have hσj : d + 1 - 1 - (σ j.succ).1 = d := by
          simp [σ, j, liftPerm_succ]
        rw [hσj]
        congr 1
        refine htail_congr ((List.finRange d).erase j) fun a ha ↦ ?_
        have haj : a ≠ j := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ ha)
        have hτa : τ a ≠ r := fun h ↦ haj (by simp [j, ← h])
        have hσa : σ a.succ = (τ a).succ := by
          simp only [σ, Equiv.Perm.mul_apply, liftPerm_succ]
          exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            (Fin.succ_injective _ |>.ne hτa)
        rw [hσa]; simp; omega
    -- Substitute Cayley-Hamilton relation for row (τ⁻¹ r).succ, degree d
    have hCH : ∀ (r : Fin d) (τ : Equiv.Perm (Fin d)),
        let j := τ⁻¹ r;
        let G := tailOp (fun a ↦ d - 1 - (τ a).1) ((List.finRange d).erase j);
        - (((Equiv.Perm.sign τ : ℤ) : R) •
            sekiguchiPolyRowOp (d + 1) θ 0 (d - 1 - r.1)
              (sekiguchiPolyRowOp (d + 1) θ j.succ d G)) =
          (∑ m : Fin d, p.coeff (d - 1 - m.1) *
            (((Equiv.Perm.sign τ : ℤ) : R) •
              sekiguchiPolyRowOp (d + 1) θ 0 (d - 1 - r.1)
                (sekiguchiPolyRowOp (d + 1) θ j.succ (d - 1 - m.1) G))) -
          C θ * (Q j * (((Equiv.Perm.sign τ : ℤ) : R) •
            sekiguchiPolyRowOp (d + 1) θ 0 (d - 1 - r.1) G)) := by
      intro r τ j G
      have hrel := sum_coeff_mul_sekiguchiPolyRowOp d θ j G
      dsimp only at hrel
      rw [Finset.sum_range_succ, hp_d, one_mul] at hrel
      have hsub : sekiguchiPolyRowOp (d + 1) θ j.succ d G =
          C θ * Q j * G -
            ∑ m : Fin d, p.coeff (d - 1 - m.1) *
              sekiguchiPolyRowOp (d + 1) θ j.succ (d - 1 - m.1) G := by
        have hreindex : ∑ k ∈ Finset.range d, p.coeff k * sekiguchiPolyRowOp (d + 1) θ j.succ k G =
            ∑ m : Fin d, p.coeff (d - 1 - m.1) *
              sekiguchiPolyRowOp (d + 1) θ j.succ (d - 1 - m.1) G := by
          refine (Finset.sum_bij (fun (m : Fin d) _ ↦ d - 1 - m.1) ?_ ?_ ?_ ?_).symm
          · intro m _; exact Finset.mem_range.mpr (by omega)
          · intro m₁ _ m₂ _ h; ext; omega
          · intro k hk
            have hk' := Finset.mem_range.mp hk
            refine ⟨⟨d - 1 - k, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
          · intro m _; rfl
        rw [← hreindex]
        exact eq_sub_of_add_eq' hrel
      rw [hsub, map_sub, map_sum,
        sekiguchiPolyRowOp_mul_of_pderiv_zero (d + 1) θ 0 (d - 1 - r.1)
          (by rw [pderiv_mul, pderiv_C, hQ_pderiv j]; ring) G]
      have hsum_comm : ∑ m : Fin d, sekiguchiPolyRowOp (d + 1) θ 0 (d - 1 - r.1)
            (p.coeff (d - 1 - m.1) * sekiguchiPolyRowOp (d + 1) θ j.succ (d - 1 - m.1) G) =
          ∑ m : Fin d, p.coeff (d - 1 - m.1) * sekiguchiPolyRowOp (d + 1) θ 0 (d - 1 - r.1)
            (sekiguchiPolyRowOp (d + 1) θ j.succ (d - 1 - m.1) G) :=
        Finset.sum_congr rfl fun m _ ↦
          sekiguchiPolyRowOp_mul_of_pderiv_zero (d + 1) θ 0 (d - 1 - r.1) (hp_pderiv _) _
      rw [hsum_comm, smul_sub, Finset.smul_sum, neg_sub]
      congr 1
      · refine Finset.sum_congr rfl fun m _ ↦ by rw [← mul_smul_comm]
      · rw [mul_assoc, ← mul_smul_comm, ← mul_smul_comm]
    rw [hbij]
    simp_rw [hCH, Finset.sum_sub_distrib]
    congr 1
    · -- First term: ∑ r, ∑ τ, ∑ m collapses to m = r (for m ≠ r, cancels via swap r m)
      have hterm1 : (∑ r : Fin d, ∑ τ : Equiv.Perm (Fin d), ∑ m : Fin d,
            p.coeff (d - 1 - m.1) * (((Equiv.Perm.sign τ : ℤ) : R) •
              sekiguchiPolyRowOp (d + 1) θ 0 (d - 1 - r.1)
                (sekiguchiPolyRowOp (d + 1) θ (τ⁻¹ r).succ (d - 1 - m.1)
                  (tailOp (fun a ↦ d - 1 - (τ a).1) ((List.finRange d).erase (τ⁻¹ r)))))) =
          ∑ r : Fin d, p.coeff (d - 1 - r.1) * sekiguchiPolyRowOp (d + 1) θ 0 (d - 1 - r.1) H := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single r]
        · rw [← Finset.mul_sum]
          congr 1
          dsimp only [H]
          rw [map_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [map_smul]
          congr 2
          have hperm : (List.finRange d).Perm ((τ⁻¹ r) :: (List.finRange d).erase (τ⁻¹ r)) :=
            List.perm_cons_erase (List.mem_finRange (τ⁻¹ r))
          change sekiguchiPolyRowOp (d + 1) θ (τ⁻¹ r).succ (d - 1 - r.1)
              (tailOp (fun a ↦ d - 1 - (τ a).1) ((List.finRange d).erase (τ⁻¹ r))) =
            tailOp (fun a ↦ d - 1 - (τ a).1) (List.finRange d)
          rw [htail_perm _ hperm (List.nodup_finRange d)]
          simp [tailOp]
        · intro m _ hmr
          rw [← Finset.mul_sum]
          suffices h0 : ∑ τ : Equiv.Perm (Fin d), ((Equiv.Perm.sign τ : ℤ) : R) •
              sekiguchiPolyRowOp (d + 1) θ 0 (d - 1 - r.1)
                (sekiguchiPolyRowOp (d + 1) θ (τ⁻¹ r).succ (d - 1 - m.1)
                  (tailOp (fun a ↦ d - 1 - (τ a).1) ((List.finRange d).erase (τ⁻¹ r)))) = 0 by
            rw [h0, mul_zero]
          refine sum_sign_smul_eq_zero_of_swap_inv hmr.symm _ fun τ ↦ ?_
          congr 1
          have hrewrite : ∀ σ : Equiv.Perm (Fin d),
              sekiguchiPolyRowOp (d + 1) θ (σ⁻¹ r).succ (d - 1 - m.1)
                (tailOp (fun a ↦ d - 1 - (σ a).1) ((List.finRange d).erase (σ⁻¹ r))) =
              tailOp (fun a ↦ d - 1 - (if σ a = r then m else σ a).1) (List.finRange d) := by
            intro σ
            have hperm : (List.finRange d).Perm ((σ⁻¹ r) :: (List.finRange d).erase (σ⁻¹ r)) :=
              List.perm_cons_erase (List.mem_finRange (σ⁻¹ r))
            have hnd : ((σ⁻¹ r) :: (List.finRange d).erase (σ⁻¹ r)).Nodup :=
              hperm.nodup_iff.mp (List.nodup_finRange d)
            rw [htail_perm _ hperm (List.nodup_finRange d)]
            dsimp only [tailOp]
            rw [List.foldr_cons, show σ (σ⁻¹ r) = r from Equiv.apply_symm_apply σ r,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            congr 1
            refine htail_congr ((List.finRange d).erase (σ⁻¹ r)) fun a ha ↦ ?_
            have hne : σ a ≠ r := fun h ↦
              (List.nodup_cons.mp hnd).1 ((show a = σ⁻¹ r by simp [← h]) ▸ ha)
            simp [hne]
          rw [hrewrite, hrewrite]
          refine htail_congr (List.finRange d) fun a _ ↦ ?_
          congr 2
          change (if Equiv.swap r m (τ a) = r then m else Equiv.swap r m (τ a)) =
            if τ a = r then m else τ a
          by_cases h1 : τ a = r
          · simp [h1, hmr]
          · by_cases h2 : τ a = m
            · simp [h2]
            · simp [h1, Equiv.swap_apply_of_ne_of_ne h1 h2]
        · intro h; exact absurd (mem_univ r) h
      rw [hterm1]
      refine Finset.sum_bij (fun (r : Fin d) _ ↦ d - 1 - r.1) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_range.mpr (by omega)
      · intro r₁ _ r₂ _ h; ext; omega
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        refine ⟨⟨d - 1 - k, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro r _; rfl
    · -- Second term: ∑ r, ∑ τ, C θ * (Q (τ⁻¹ r) * ...) = C θ * ∑ j, Q j * swapVar 0 j.succ H
      rw [Finset.sum_comm]
      have hre : (∑ τ : Equiv.Perm (Fin d), ∑ r : Fin d,
            C θ * (Q (τ⁻¹ r) * (((Equiv.Perm.sign τ : ℤ) : R) •
              sekiguchiPolyRowOp (d + 1) θ 0 (d - 1 - r.1)
                (tailOp (fun a ↦ d - 1 - (τ a).1) ((List.finRange d).erase (τ⁻¹ r)))))) =
          ∑ τ : Equiv.Perm (Fin d), ∑ j : Fin d,
            C θ * (Q j * (((Equiv.Perm.sign τ : ℤ) : R) •
              sekiguchiPolyRowOp (d + 1) θ 0 (d - 1 - (τ j).1)
                (tailOp (fun a ↦ d - 1 - (τ a).1) ((List.finRange d).erase j)))) := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        refine (Finset.sum_bij (fun j _ ↦ τ j) (fun _ _ ↦ mem_univ _)
          (fun _ _ _ _ h ↦ τ.injective h)
          (fun r _ ↦ ⟨τ⁻¹ r, mem_univ _, by simp⟩) (fun j _ ↦ by simp)).symm
      rw [hre, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, hswapH j]
  rw [hPartA, hPartB, Finset.sum_range_succ]
  abel

/-- **Algebraic Sekiguchi–Dunkl Identity**: for any commutative ring $R$, any dimension $d$, any
parameter $\theta \in R$, and any symmetric polynomial $f \in R[X_0, \dots, X_{d-1}]$,
$$\mathcal{S}_d(\theta) f = \Delta_d(X) \prod_{n=0}^{d-1} \tilde{\xi}_n f.$$ -/
theorem sekiguchiPolyDet_eq_vandermondeDesc_mul_prodDunklOp {R : Type*} [CommRing R]
    (d : ℕ) (θ : R) {f : MvPolynomial (Fin d) R} (hf : f.IsSymmetric) :
    sekiguchiPolyDet d θ f = vandermondeDesc d * prodDunklOp d θ f := by
  induction d generalizing R with
  | zero =>
    rw [sekiguchiPolyDet_def, vandermondeDesc_def, prodDunklOp_def]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
      ext σ; simp [Subsingleton.elim σ 1]
    rw [huniv]; simp
  | succ d ih =>
    let Δt : MvPolynomial (Fin (d + 1)) R :=
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (X i.succ - X j.succ)
    let gt : MvPolynomial (Fin (d + 1)) R :=
      (List.finRange d).foldr (fun j g ↦ dunklOp (d + 1) θ j.succ g) f
    let H : MvPolynomial (Fin (d + 1)) R :=
      ∑ τ : Equiv.Perm (Fin d), ((Equiv.Perm.sign τ : ℤ) : R) •
        ((List.finRange d).foldr
          (fun j g ↦ sekiguchiPolyRowOp (d + 1) θ j.succ (d - 1 - (τ j).1) g) f)
    -- Step 1: Induction hypothesis on tail variables via finSuccToPoly
    have hIH : H = Δt * gt := by
      apply finSuccToPoly_injective d
      have hfsym : (finSuccToPoly d f).IsSymmetric := fun σ ↦ by
        rw [← finSuccToPoly_rename_lift, hf _]
      have hH : finSuccToPoly d H = sekiguchiPolyDet d (Polynomial.C θ) (finSuccToPoly d f) := by
        rw [sekiguchiPolyDet_def, map_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, finSuccToPoly_C, map_intCast, map_intCast]
        have hfold : ∀ (L : List (Fin d)) (g : MvPolynomial (Fin (d + 1)) R),
            finSuccToPoly d (L.foldr
              (fun j h ↦ sekiguchiPolyRowOp (d + 1) θ j.succ (d - 1 - (τ j).1) h) g) =
              L.foldr (fun j h ↦ sekiguchiPolyRowOp d (Polynomial.C θ) j (d - 1 - (τ j).1) h)
                (finSuccToPoly d g) := fun L g ↦ by
          induction L with
          | nil => rfl
          | cons j L ihL => simp only [List.foldr_cons, finSuccToPoly_sekiguchiPolyRowOp, ihL]
        rw [hfold]
      have hΔ : finSuccToPoly d Δt = vandermondeDesc d := by
        rw [vandermondeDesc_def, map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_prod]; exact Finset.prod_congr rfl fun j _ ↦ by simp [finSuccToPoly]
      have hgt : finSuccToPoly d gt = prodDunklOp d (Polynomial.C θ) (finSuccToPoly d f) := by
        rw [prodDunklOp_def]
        exact finSuccToPoly_foldr_dunklOp_tail d θ (List.finRange d) (List.nodup_finRange d) hf
      rw [hH, map_mul, hΔ, hgt]
      exact ih (Polynomial.C θ) hfsym
    -- Step 2: Expand RHS = vandermondeDesc (d + 1) * prodDunklOp (d + 1) θ f
    let p : Polynomial (MvPolynomial (Fin (d + 1)) R) :=
      ∏ m : Fin d, (Polynomial.X - Polynomial.C (X m.succ))
    let Q : Fin d → MvPolynomial (Fin (d + 1)) R :=
      fun j ↦ ∏ m ∈ Finset.univ.erase j, (X j.succ - X m.succ)
    have hdeg : p.natDegree ≤ d :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (by
        simpa [p] using (coeff_prod_X_sub_C_ge (Finset.univ : Finset (Fin d))
          (fun m : Fin d ↦ (X m.succ : MvPolynomial (Fin (d + 1)) R))).2)
    have hP0_eq : (∏ j : Fin d, (X 0 - X j.succ : MvPolynomial (Fin (d + 1)) R)) =
        ∑ k ∈ Finset.range (d + 1), p.coeff k * X 0 ^ k := by
      rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by simp
    have hP0_deriv : (∑ j : Fin d, ∏ m ∈ Finset.univ.erase j,
          (X 0 - X m.succ : MvPolynomial (Fin (d + 1)) R)) =
        ∑ k ∈ Finset.range d,
          ((k + 1 : ℕ) : MvPolynomial (Fin (d + 1)) R) * p.coeff (k + 1) * X 0 ^ k := by
      have hder_deg : p.derivative.natDegree ≤ d - 1 := by
        have := Polynomial.natDegree_derivative_le p; omega
      have hev : p.derivative.eval (X 0) =
          ∑ j : Fin d, ∏ m ∈ Finset.univ.erase j, (X 0 - X m.succ) := by
        dsimp only [p]
        rw [derivative_prod_X_sub_C, ← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by
          simp [Polynomial.coe_evalRingHom]
      rw [← hev]
      cases d with
      | zero => simp [p]
      | succ d' =>
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (by simpa using hder_deg))]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.coeff_derivative]; push_cast; ring
    have hRHS : vandermondeDesc (d + 1) * prodDunklOp (d + 1) θ f =
        (∑ k ∈ Finset.range (d + 1), p.coeff k * sekiguchiPolyRowOp (d + 1) θ 0 k H) -
          C θ * ∑ j : Fin d, Q j * swapVar 0 j.succ H := by
      have hprod_eq : prodDunklOp (d + 1) θ f = dunklOp (d + 1) θ 0 gt := by
        rw [prodDunklOp_def, List.finRange_succ]; simp [gt, List.foldr_map]
      have herase0 : Finset.univ.erase (0 : Fin (d + 1)) = Finset.univ.image Fin.succ := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      have hpΔ : pderiv 0 Δt = 0 := by
        have hprod : ∀ (s : Finset (Fin d)) (F : Fin d → MvPolynomial (Fin (d + 1)) R),
            (∀ a ∈ s, pderiv 0 (F a) = 0) → pderiv 0 (∏ a ∈ s, F a) = 0 := by
          intro s F hF; classical induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, pderiv_mul, hF a (mem_insert_self a s),
              ih (fun b hb ↦ hF b (mem_insert_of_mem hb))]; ring
        refine hprod _ _ fun i _ ↦ ?_
        refine hprod _ _ fun j _ ↦ by
          rw [map_sub, pderiv_X_of_ne (Fin.succ_ne_zero i), pderiv_X_of_ne (Fin.succ_ne_zero j),
            sub_self]
      have hdiv_sum : (∏ j : Fin d, (X 0 - X j.succ)) * Δt *
          (∑ j : Fin d, divDiff 0 j.succ gt) =
          (∑ j : Fin d, ∏ m ∈ Finset.univ.erase j, (X 0 - X m.succ)) * H -
            ∑ j : Fin d, Q j * swapVar 0 j.succ H := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_prod_erase _ _ (mem_univ j)]
        calc (X 0 - X j.succ) * (∏ m ∈ Finset.univ.erase j, (X 0 - X m.succ)) * Δt *
              divDiff 0 j.succ gt
            = (∏ m ∈ Finset.univ.erase j, (X 0 - X m.succ)) * Δt *
                ((X 0 - X j.succ) * divDiff 0 j.succ gt) := by ring
          _ = (∏ m ∈ Finset.univ.erase j, (X 0 - X m.succ)) * (Δt * gt) -
                ((∏ m ∈ Finset.univ.erase j, (X 0 - X m.succ)) * Δt) * swapVar 0 j.succ gt := by
              rw [mul_divDiff]; ring
          _ = (∏ m ∈ Finset.univ.erase j, (X 0 - X m.succ)) * H -
                Q j * swapVar 0 j.succ H := by
              rw [prod_sub_mul_vandermondeTail_eq d j, hIH, map_mul]; ring
      have hrow_sum : (∑ k ∈ Finset.range (d + 1), p.coeff k * sekiguchiPolyRowOp (d + 1) θ 0 k H) =
          (∏ j : Fin d, (X 0 - X j.succ)) * pderiv 0 H +
            C θ * ((∑ j : Fin d, ∏ m ∈ Finset.univ.erase j, (X 0 - X m.succ)) * H) := by
        rw [Finset.sum_range_succ', sekiguchiPolyRowOp_zero]
        simp_rw [sekiguchiPolyRowOp_succ, mul_add, Finset.sum_add_distrib]
        have hA : (∑ k ∈ Finset.range d, p.coeff (k + 1) * (X 0 ^ (k + 1) * pderiv 0 H)) +
            p.coeff 0 * pderiv 0 H = (∏ j : Fin d, (X 0 - X j.succ)) * pderiv 0 H := by
          rw [hP0_eq, Finset.sum_range_succ', add_mul, Finset.sum_mul]
          simp only [pow_zero, mul_one, mul_assoc]
        have hB : (∑ k ∈ Finset.range d,
              p.coeff (k + 1) * (C (((k + 1 : ℕ) : R) * θ) * X 0 ^ k * H)) =
            C θ * ((∑ j : Fin d, ∏ m ∈ Finset.univ.erase j, (X 0 - X m.succ)) * H) := by
          rw [hP0_deriv, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_natCast]; ring
        calc (∑ k ∈ Finset.range d, p.coeff (k + 1) * (X 0 ^ (k + 1) * pderiv 0 H)) +
              (∑ k ∈ Finset.range d, p.coeff (k + 1) * (C (((k + 1 : ℕ) : R) * θ) * X 0 ^ k * H)) +
              p.coeff 0 * pderiv 0 H
            = ((∑ k ∈ Finset.range d, p.coeff (k + 1) * (X 0 ^ (k + 1) * pderiv 0 H)) +
                p.coeff 0 * pderiv 0 H) +
              (∑ k ∈ Finset.range d,
                p.coeff (k + 1) * (C (((k + 1 : ℕ) : R) * θ) * X 0 ^ k * H)) := by abel
          _ = _ := by rw [hA, hB]
      rw [hprod_eq, vandermondeDesc_succ_eq_prod_mul, dunklOp_apply, herase0,
        Finset.sum_image (fun _ _ _ _ heq ↦ Fin.succ_injective _ heq), smul_eq_C_mul, hrow_sum,
        hIH, pderiv_mul, hpΔ, zero_mul, zero_add]
      set P0 : MvPolynomial (Fin (d + 1)) R := ∏ j : Fin d, (X 0 - X j.succ)
      set S : MvPolynomial (Fin (d + 1)) R := ∑ j : Fin d, divDiff 0 j.succ gt
      change P0 * Δt * (pderiv 0 gt + C θ * S) = _
      calc P0 * Δt * (pderiv 0 gt + C θ * S)
          = P0 * (Δt * pderiv 0 gt) + C θ * (P0 * Δt * S) := by ring
        _ = P0 * (Δt * pderiv 0 gt) +
            C θ * ((∑ j : Fin d, ∏ m ∈ Finset.univ.erase j, (X 0 - X m.succ)) * (Δt * gt) -
              ∑ j : Fin d, Q j * swapVar 0 j.succ (Δt * gt)) := by
            rw [hdiv_sum, hIH]
        _ = _ := by ring
    -- Step 3: Expand LHS = sekiguchiPolyDet (d + 1) θ f and apply Cayley-Hamilton row relation
    rw [hRHS]
    exact sekiguchiPolyDet_succ_eq_sum_sub d θ hf

end SekiguchiDunklProof

end PaperLib.MvPolynomial
