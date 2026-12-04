/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeOp
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelMaassBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vector-Valued Maass--Shimura Operators, Analytic Slash/Hecke Commutation, and $(2\pi i)^{-r}$

Builds on `SiegelMaassBase` to establish the vector-valued $\mathrm{Sym}^2(\mathbb{C}^2)$
representation theory, analytic symplectic covariance on $\mathbb{H}_2$, slash and double-coset
Hecke commutation, Shimura $(2\pi i)^{-r}$ normalization, concrete ground evaluations, and
singular-weight sharpness counterexamples, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Vector-valued $\mathrm{Sym}^2(\mathbb{C}^2)$ realization and symmetric tensor raising**:
   constructs the $\mathrm{GL}_2(\mathbb{C})$-equivariant isomorphism `maassShimSym2Equiv`
   between `SymPow2 2` and symmetric $2 \times 2$ matrices, the symmetric-tensor raising map
   `maassShimSymTensorRaise` sending $\mathrm{Sym}^j \otimes \mathrm{Sym}^2 \to \mathrm{Sym}^{j+2}$
   (raising regular vector weight $(2m + 2, 3)$ to $(2m + 4, 3)$), and the Lie-algebra differential
   `maassShimSymPowLieDeriv` on `SymPow2 (k₁ - k₂)`.
2. **Analytic symplectic covariance, slash/Hecke commutation, and $(2\pi i)^{-r}$ factor**:
   defines the Shimura algebraicity factor `maassShimAlgFactor r = (2 π i)^{-r}`, the real-analytic
   matrix $U(Z) = (4\pi \mathrm{Im}\, Z)^{-1}$, and Wirtinger holomorphic partial derivatives on
   $\mathbb{H}_2$, proving the fundamental symplectic $Y^{-1}$-transformation identity
   $\mu(g) j(g, Z)^{-1} U(g \cdot Z) (j(g, Z)^{-1})^{\mathsf{T}} = U(Z) +
   (2\pi i)^{-1} j(g, Z)^{-1} C(g)$, exact commutation of the analytic Maass--Shimura operator
   $\mathbf{D}_k^{\mathrm{an}}$ with `siegelSlashScalar` / `siegelSlash (k + 2) k` (with exact
   similitude factor $\mu(g)^{-1}$) and with Andrianov double-coset Hecke operators
   `doubleCosetHecke`.
3. **Ground instances and sharpness counterexamples**: evaluates $\delta_4(q^{I_2})$ and
   Pochhammer factors $\varepsilon_2(4, 1) = 14$, $\varepsilon_2(4, 2) = 315$, and proves sharpness
   for singular weights $k = 0$ and $k = 1/2$, degenerate Klingen boundary modes, and omission of
   the Shimura $(2\pi i)^{-1}$ normalization factor.

## Main definitions

* `maassShimSym2Equiv`, `maassShimSymPowCast`, `maassShimSymTensorRaise`,
  `maassShimSymPowLieDeriv`: $\mathrm{Sym}^2(\mathbb{C}^2)$ equivariance and regular vector weight
  raising.
* `maassShimAlgFactor`, `maassShimInvFourPiIm`, `maassShimScalarExt`, `maassShimWirtinger`,
  `maassShimAnMatDeriv`, `maassShimAnVecOp`, `maassShimAnVecOpSymPow`: Shimura $(2\pi i)^{-r}$
  normalization and analytic Maass--Shimura operator on $\mathbb{H}_2$.
* `maassShimMode`: singleton Fourier mode $q^{T_0} \in R\llbracket \Lambda_2^+ \rrbracket$.

## Main results

* `maassShim_sym2Equiv_symPowMap`, `maassShim_symTensorRaise_symPowMap`,
  `maassShim_symPowLieDeriv_scalar`, `maassShim_regularWeight_symIndex`.
* `maassShim_algFactor_add`, `maassShim_algFactor_even`, `maassShim_invFourPiIm_gspSmul`,
  `maassShim_anVecOp_slash`, `maassShim_anVecOp_modular_of_similitude_one`,
  `maassShim_anVecOp_doubleCosetHecke`.
* `maassShim_ground_diagOne_delta`, `maassShim_sharpness_singular_weight_zero`,
  `maassShim_sharpness_singular_weight_half`, `maassShim_sharpness_boundary_mode_constU_zero`,
  `maassShim_sharpness_algFactor_ne_one`.

## References

* H. Maass, *Siegel's Modular Forms and Dirichlet Series*, Lecture Notes in Mathematics **216**,
  Springer-Verlag, Berlin, 1971, §§16--19.
* G. Shimura, *Arithmetic of differential operators on symmetric domains*, Duke Math. J. **48**
  (1981), 813--843.
* G. Shimura, *On a class of nearly holomorphic automorphic forms*, Ann. of Math. (2) **123**
  (1986), 347--406.
* G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Mathematical Surveys and
  Monographs **82**, American Mathematical Society, Providence, RI, 2000, Chapters III--IV.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften **254**,
  Springer-Verlag, Berlin, 1983.
-/

public section

noncomputable section

open Complex Matrix
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoset
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeOp
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonBase
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Vector-Valued $\mathrm{Sym}^2(\mathbb{C}^2)$ Realization and Symmetric Tensor Raising -/

section VectorValuedSym2

private lemma maassShim_fin2_or (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma maassShim_fin2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  rcases maassShim_fin2_or i with rfl | rfl <;> rcases maassShim_fin2_or j with rfl | rfl <;>
    assumption

private lemma maassShim_symPowMap_apply (j : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (v : SymPow2 j)
    (α : Fin j → Fin 2) :
    (symPowMap j M v).1 α = ∑ β : Fin j → Fin 2, (∏ t : Fin j, M (α t) (β t)) * v.1 β := rfl

private lemma maassShim_gspBlockC_eq (g : GSp4Pos ℝ) :
    gspBlockC g = (g.1.toBlocks₂₁).map Complex.ofReal := rfl

private lemma maassShim_gspBlockD_eq (g : GSp4Pos ℝ) :
    gspBlockD g = (g.1.toBlocks₂₂).map Complex.ofReal := rfl

private lemma maassShim_vecOfSym2_eq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    vecOfSym2 A = ![A 0 0, A 0 1, A 1 1] := rfl

private lemma maassShim_gspSmulFDerivC_apply (g : GSp4Pos ℝ) (Z : SiegelUpperHalf)
    (v : Fin 3 → ℂ) :
    gspSmulFDerivC g Z v =
      Complex.ofReal (gspSimilitude g.1) •
        vecOfSym2 ((petAutoFactor g Z)⁻¹ᵀ * sym2OfVec v * (petAutoFactor g Z)⁻¹) := rfl

private lemma maassShim_siegelSlash_apply (k₁ k₂ : ℕ) (F : SiegelUpperHalf → SymPow2 (k₁ - k₂))
    (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    siegelSlash k₁ k₂ F g Z =
      (((gspSimilitude g.1 : ℝ) ^ ((k₁ : ℤ) + (k₂ : ℤ) - 3) : ℝ) : ℂ) •
        ((petAutoFactor g Z).det⁻¹ ^ k₂ •
          symPowMap (k₁ - k₂) (petAutoFactor g Z)⁻¹ (F (g • Z))) := rfl

private lemma maassShim_siegelSlashScalar_apply (k : ℕ) (f : SiegelUpperHalf → ℂ)
    (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    siegelSlashScalar k f g Z =
      (((gspSimilitude g.1 : ℝ) ^ (2 * (k : ℤ) - 3) : ℝ) : ℂ) *
        (petAutoFactor g Z).det⁻¹ ^ k * f (g • Z) := rfl

private lemma maassShim_sym2OfVec_add (h₁ h₂ : Fin 3 → ℂ) :
    sym2OfVec (h₁ + h₂) = sym2OfVec h₁ + sym2OfVec h₂ :=
  maassShim_fin2_ext
    (by simp [sym2OfVec_zero_zero]) (by simp [sym2OfVec_zero_one])
    (by simp [sym2OfVec_one_zero]) (by simp [sym2OfVec_one_one])

private lemma maassShim_sym2OfVec_smul (c : ℂ) (h : Fin 3 → ℂ) :
    sym2OfVec (c • h) = c • sym2OfVec h :=
  maassShim_fin2_ext
    (by simp [sym2OfVec_zero_zero]) (by simp [sym2OfVec_zero_one])
    (by simp [sym2OfVec_one_zero]) (by simp [sym2OfVec_one_one])

/-- Canonical $\mathrm{GL}_2(\mathbb{C})$-equivariant linear equivalence
$\mathrm{Sym}^2(\mathbb{C}^2) \simeq_{\mathbb{C}} \mathbb{C}^3$ identifying symmetric $2$-tensors
with symmetric $2 \times 2$ matrices. -/
@[expose]
def maassShimSym2Equiv : SymPow2 2 ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v := ![v.1 ![0, 0], v.1 ![0, 1], v.1 ![1, 1]]
  invFun a :=
    ⟨fun α ↦ sym2OfVec a (α 0) (α 1), fun σ α ↦ by
      have hsym : ∀ i j : Fin 2, sym2OfVec a i j = sym2OfVec a j i := by
        intro i j; fin_cases i <;> fin_cases j <;> rfl
      have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      rcases maassShim_fin2_or (σ 0) with h0 | h0 <;>
        rcases maassShim_fin2_or (σ 1) with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · simp only [Function.comp_apply, h0, h1]
      · simp only [Function.comp_apply, h0, h1]; exact hsym (α 1) (α 0)
      · exact absurd (h0.trans h1.symm) hne⟩
  left_inv v := by
    apply Subtype.ext; funext α
    have h10 : v.1 ![1, 0] = v.1 ![0, 1] := by
      have h := v.2 (Equiv.swap (0 : Fin 2) 1) ![0, 1]
      have heq : ((![0, 1] : Fin 2 → Fin 2) ∘ Equiv.swap (0 : Fin 2) 1) = ![1, 0] := by
        funext i; fin_cases i <;> decide
      rwa [heq] at h
    conv_rhs => rw [show α = ![α 0, α 1] from by funext i; fin_cases i <;> rfl]
    rcases maassShim_fin2_or (α 0) with h0 | h0 <;>
      rcases maassShim_fin2_or (α 1) with h1 | h1 <;>
      simp [h0, h1, h10, sym2OfVec_zero_zero, sym2OfVec_zero_one, sym2OfVec_one_zero,
        sym2OfVec_one_one]
  right_inv a := by ext k; fin_cases k <;> rfl
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl

/-- Exact $\mathrm{GL}_2(\mathbb{C})$-equivariance: under `maassShimSym2Equiv`, `symPowMap 2 M`
corresponds to symmetric matrix congruence $A \mapsto M A M^{\mathsf{T}}$. -/
theorem maassShim_sym2Equiv_symPowMap (M : Matrix (Fin 2) (Fin 2) ℂ) (v : SymPow2 2) :
    sym2OfVec (maassShimSym2Equiv (symPowMap 2 M v)) =
      M * sym2OfVec (maassShimSym2Equiv v) * Mᵀ := by
  have hv10 : v.1 ![1, 0] = v.1 ![0, 1] := by
    have h := v.2 (Equiv.swap (0 : Fin 2) 1) ![0, 1]
    have heq : ((![0, 1] : Fin 2 → Fin 2) ∘ Equiv.swap (0 : Fin 2) 1) = ![1, 0] := by
      funext i; fin_cases i <;> decide
    rwa [heq] at h
  have hsum : ∀ f : (Fin 2 → Fin 2) → ℂ,
      ∑ β : Fin 2 → Fin 2, f β = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
    intro f
    let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
      { toFun := fun p ↦ ![p.1, p.2], invFun := fun β ↦ (β 0, β 1),
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun β ↦ by funext t; fin_cases t <;> rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]; simp only [e, Equiv.coe_fn_mk]; ring
  refine maassShim_fin2_ext ?_ ?_ ?_ ?_ <;>
    (simp only [sym2OfVec_zero_zero, sym2OfVec_zero_one, sym2OfVec_one_zero, sym2OfVec_one_one,
      maassShimSym2Equiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      maassShim_symPowMap_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.prod_univ_two, hsum, hv10]; ring)

/-- Canonical cast equivalence `SymPow2 2 ≃ₗ[ℂ] SymPow2 ((k + 2) - k)`. -/
@[expose]
def maassShimSymPowCast (k : ℕ) : SymPow2 2 ≃ₗ[ℂ] SymPow2 ((k + 2) - k) :=
  Eq.rec (motive := fun n _ ↦ SymPow2 2 ≃ₗ[ℂ] SymPow2 n) (LinearEquiv.refl ℂ (SymPow2 2))
    (Nat.add_sub_cancel_left k 2).symm

/-- `maassShimSymPowCast` intertwines `symPowMap 2 M` and `symPowMap ((k + 2) - k) M`. -/
theorem maassShim_symPowCast_symPowMap (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (v : SymPow2 2) :
    maassShimSymPowCast k (symPowMap 2 M v) =
      symPowMap ((k + 2) - k) M (maassShimSymPowCast k v) := by
  suffices ∀ {n : ℕ} (h : 2 = n),
      (Eq.rec (motive := fun m _ ↦ SymPow2 2 ≃ₗ[ℂ] SymPow2 m)
        (LinearEquiv.refl ℂ (SymPow2 2)) h) (symPowMap 2 M v) =
        symPowMap n M ((Eq.rec (motive := fun m _ ↦ SymPow2 2 ≃ₗ[ℂ] SymPow2 m)
          (LinearEquiv.refl ℂ (SymPow2 2)) h) v) from
    this (Nat.add_sub_cancel_left k 2).symm
  intro n h; subst h; rfl

/-- Symmetric-tensor raising map $\mathrm{Sym}^j(\mathbb{C}^2) \times \mathrm{Sym}^2(\mathbb{C}^2)
\to \mathrm{Sym}^{j+2}(\mathbb{C}^2)$, raising regular weight $(2m + 2, 3)$ to $(2m + 4, 3)$. -/
@[expose]
def maassShimSymTensorRaise (j : ℕ) (u : SymPow2 j) (w : SymPow2 2) : SymPow2 (j + 2) :=
  ⟨fun α ↦ ∑ σ : Equiv.Perm (Fin (j + 2)),
      u.1 (fun t : Fin j ↦ α (σ (Fin.castAdd 2 t))) *
        w.1 (fun s : Fin 2 ↦ α (σ (Fin.natAdd j s))),
    fun τ α ↦ by
      dsimp only
      rw [← Equiv.sum_comp (Equiv.mulLeft τ⁻¹)]
      exact Finset.sum_congr rfl fun σ _ ↦ by
        simp [Function.comp_apply, Equiv.Perm.mul_apply]⟩

/-- $\mathrm{GL}_2(\mathbb{C})$-equivariance of `maassShimSymTensorRaise`. -/
theorem maassShim_symTensorRaise_symPowMap (j : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (u : SymPow2 j) (w : SymPow2 2) :
    symPowMap (j + 2) M (maassShimSymTensorRaise j u w) =
      maassShimSymTensorRaise j (symPowMap j M u) (symPowMap 2 M w) := by
  apply Subtype.ext; funext α
  simp only [maassShim_symPowMap_apply, maassShimSymTensorRaise, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let e : ((Fin j → Fin 2) × (Fin 2 → Fin 2)) ≃ (Fin (j + 2) → Fin 2) :=
    { toFun := fun p k ↦ Fin.addCases p.1 p.2 (σ.symm k)
      invFun := fun β ↦ (fun t ↦ β (σ (Fin.castAdd 2 t)), fun s ↦ β (σ (Fin.natAdd j s)))
      left_inv := fun ⟨_, _⟩ ↦ by ext t <;> simp
      right_inv := fun β ↦ by
        funext k; have hk := σ.apply_symm_apply k
        cases h : σ.symm k using Fin.addCases with
        | left t =>
          dsimp only; rw [h, Fin.addCases_left]; congr 1; rw [← h, hk]
        | right s =>
          dsimp only; rw [h, Fin.addCases_right]; congr 1; rw [← h, hk] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β₁ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦ ?_
  have hprod : ∏ t : Fin (j + 2), M (α t) (e (β₁, β₂) t) =
      (∏ t : Fin j, M (α (σ (Fin.castAdd 2 t))) (β₁ t)) *
        (∏ s : Fin 2, M (α (σ (Fin.natAdd j s))) (β₂ s)) := by
    rw [← Equiv.prod_comp σ, Fin.prod_univ_add]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun t _ ↦ by simp [e])
      (Finset.prod_congr rfl fun s _ ↦ by simp [e])
  have hu : (fun t : Fin j ↦ e (β₁, β₂) (σ (Fin.castAdd 2 t))) = β₁ := funext fun t ↦ by simp [e]
  have hw : (fun s : Fin 2 ↦ e (β₁, β₂) (σ (Fin.natAdd j s))) = β₂ := funext fun s ↦ by simp [e]
  rw [hprod, hu, hw]; ring

/-- Lie algebra representation differential $d\rho_{(k_1, k_2)}(X)$ on `SymPow2 (k₁ - k₂)`. -/
@[expose]
def maassShimSymPowLieDeriv (k₁ k₂ : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    SymPow2 (k₁ - k₂) →ₗ[ℂ] SymPow2 (k₁ - k₂) where
  toFun v :=
    ⟨fun α ↦ (k₂ : ℂ) * Matrix.trace X * v.1 α +
        ∑ t : Fin (k₁ - k₂), ∑ b : Fin 2, X (α t) b * v.1 (Function.update α t b),
      fun σ α ↦ by
        dsimp only
        rw [v.2 σ α]; congr 1
        conv_rhs => rw [← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        congr 1
        have hupd : Function.update (α ∘ σ) t b = Function.update α (σ t) b ∘ σ := by
          funext s; by_cases hst : s = t
          · subst hst; simp
          · simp [Function.update, hst, σ.injective.ne hst]
        rw [hupd]; exact v.2 σ (Function.update α (σ t) b)⟩
  map_add' u v := by
    apply Subtype.ext; funext α
    simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c v := by
    apply Subtype.ext; funext α
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show (k₂ : ℂ) * Matrix.trace X * (c * v.1 α) =
      c * ((k₂ : ℂ) * Matrix.trace X * v.1 α) by ring, mul_add]
    congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- At scalar weight $(k, k)$, `maassShimSymPowLieDeriv` reduces to $k \cdot \mathrm{tr}(X)$. -/
theorem maassShim_symPowLieDeriv_scalar (k : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (v : SymPow2 (k - k)) :
    maassShimSymPowLieDeriv k k X v = ((k : ℂ) * Matrix.trace X) • v := by
  apply Subtype.ext; funext α
  have hsum : ∑ t : Fin (k - k), ∑ b : Fin 2, X (α t) b * v.1 (Function.update α t b) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ (Nat.not_lt_zero t.1 (Nat.sub_self k ▸ t.2)).elim
  simp only [maassShimSymPowLieDeriv, LinearMap.coe_mk, AddHom.coe_mk, hsum, add_zero,
    Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]

/-- Regular vector weight $(2m + 2, 3)$ symmetric-power index equals $2m - 1$ for $m \ge 1$. -/
theorem maassShim_regularWeight_symIndex (m : ℕ) (hm : 1 ≤ m) :
    (2 * m + 2) - 3 = 2 * m - 1 := by omega

end VectorValuedSym2

/-! ### 2. Analytic Symplectic Covariance, Slash/Hecke Commutation, and $(2\pi i)^{-r}$ Factor -/

section AnalyticSymplecticCovariance

/-- Explicit Shimura algebraicity normalization factor $(2\pi i)^{-r} \in \mathbb{C}^\times$. -/
@[expose]
def maassShimAlgFactor (r : ℕ) : ℂ :=
  ((2 * (Real.pi : ℂ) * Complex.I) ^ r)⁻¹

/-- `maassShimAlgFactor 0 = 1`. -/
@[simp] theorem maassShim_algFactor_zero : maassShimAlgFactor 0 = 1 := by simp [maassShimAlgFactor]

/-- `maassShimAlgFactor` is always nonzero. -/
theorem maassShim_algFactor_ne_zero (r : ℕ) : maassShimAlgFactor r ≠ 0 :=
  inv_ne_zero (pow_ne_zero r (mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero))

/-- Multiplicativity of the Shimura $(2\pi i)^{-r}$ normalization factor. -/
theorem maassShim_algFactor_add (r s : ℕ) :
    maassShimAlgFactor (r + s) = maassShimAlgFactor r * maassShimAlgFactor s := by
  unfold maassShimAlgFactor; rw [pow_add, mul_inv]

/-- Even-order Shimura factor $(2\pi i)^{-2r} = ((-(4\pi^2))^r)^{-1}$ is real. -/
theorem maassShim_algFactor_even (r : ℕ) :
    maassShimAlgFactor (2 * r) = (((-(4 * Real.pi ^ 2)) ^ r : ℝ) : ℂ)⁻¹ := by
  unfold maassShimAlgFactor; rw [pow_mul]; congr 1
  have hsq : (2 * (Real.pi : ℂ) * Complex.I) ^ 2 = ((-(4 * Real.pi ^ 2) : ℝ) : ℂ) := by
    push_cast; rw [show (2 * (Real.pi : ℂ) * Complex.I) ^ 2 =
      4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 by ring, Complex.I_sq]; ring
  rw [hsq, Complex.ofReal_pow]

/-- Real-analytic symmetric $2 \times 2$ matrix $U(Z) = (4\pi \mathrm{Im}\, Z)^{-1}$ on
$\mathbb{H}_2$. -/
@[expose]
def maassShimInvFourPiIm (Z : SiegelUpperHalf) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((4 * (Real.pi : ℂ))⁻¹) • (Z.imMat.map Complex.ofReal)⁻¹

/-- $U(Z) = (4\pi \mathrm{Im}\, Z)^{-1}$ is symmetric for every $Z \in \mathbb{H}_2$. -/
theorem maassShim_invFourPiIm_isSymm (Z : SiegelUpperHalf) :
    (maassShimInvFourPiIm Z).IsSymm := by
  have hYsym : (Z.imMat.map Complex.ofReal)ᵀ = Z.imMat.map Complex.ofReal := by
    ext i j
    have hH := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) Z.imMat_posDef.isHermitian.eq
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congrArg Complex.ofReal hH
  unfold maassShimInvFourPiIm
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_nonsing_inv, hYsym]

/-- At the base point $i I_2 \in \mathbb{H}_2$, $U(i I_2) = (4\pi)^{-1} I_2$. -/
@[simp]
theorem maassShim_invFourPiIm_basePoint :
    maassShimInvFourPiIm SiegelUpperHalf.basePoint =
      ((4 * (Real.pi : ℂ))⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold maassShimInvFourPiIm
  have h1 : SiegelUpperHalf.basePoint.imMat.map Complex.ofReal = 1 := by
    rw [SiegelUpperHalf.basePoint_imMat]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h1, Matrix.inv_eq_right_inv (Matrix.mul_one (1 : Matrix (Fin 2) (Fin 2) ℂ))]

/-- Symmetry of $j(g, Z)^{-1} C(g)$ for every $g \in \mathrm{GSp}_4^+(\mathbb{R})$ and
$Z \in \mathbb{H}_2$. -/
theorem maassShim_automorphyFactor_inv_mul_blockC_isSymm (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    ((petAutoFactor g Z)⁻¹ * gspBlockC g).IsSymm := by
  have hCD : gspBlockC g * (gspBlockD g)ᵀ = gspBlockD g * (gspBlockC g)ᵀ := by
    have hmul : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
        (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := fun A B ↦ by
      ext i j; simp [Matrix.mul_apply]
    simpa only [maassShim_gspBlockC_eq, maassShim_gspBlockD_eq, ← Matrix.transpose_map, hmul] using
      congrArg (Matrix.map · Complex.ofReal) (gsp4Pos_block_identities g).2.2.1
  set M := petAutoFactor g Z; set C := gspBlockC g
  have hM : IsUnit M := isUnit_automorphyFactor g Z
  have hMt : IsUnit Mᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hM)
  have hMC : M * Cᵀ = C * Mᵀ := by
    change (C * Z.1 + gspBlockD g) * Cᵀ = C * (C * Z.1 + gspBlockD g)ᵀ
    rw [Matrix.transpose_add, Matrix.transpose_mul, Z.isSymm.eq, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc, hCD]
  have hres := congrArg (fun X ↦ M⁻¹ * X * Mᵀ⁻¹) hMC
  simp only [Matrix.mul_assoc] at hres
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hM),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMt), Matrix.mul_one] at hres
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]; exact hres

/-- **Fundamental Symplectic $Y^{-1}$-Transformation Identity**:
$\mu(g) j(g, Z)^{-1} U(g \cdot Z) (j(g, Z)^{-1})^{\mathsf{T}} =
U(Z) + (2\pi i)^{-1} j(g, Z)^{-1} C(g)$. -/
theorem maassShim_invFourPiIm_gspSmul (g : GSp4Pos ℝ) (Z : SiegelUpperHalf) :
    Complex.ofReal (gspSimilitude g.1) •
        ((petAutoFactor g Z)⁻¹ * maassShimInvFourPiIm (g • Z) * (petAutoFactor g Z)⁻¹ᵀ) =
      maassShimInvFourPiIm Z +
        maassShimAlgFactor 1 • ((petAutoFactor g Z)⁻¹ * gspBlockC g) := by
  set M := petAutoFactor g Z; set C := gspBlockC g; set D := gspBlockD g
  set Y := Z.imMat.map Complex.ofReal; set Yg := (g • Z).imMat.map Complex.ofReal
  let μC : ℂ := Complex.ofReal (gspSimilitude g.1)
  have hμ : μC ≠ 0 := Complex.ofReal_ne_zero.mpr g.2.1.ne'
  have hM : IsUnit M := isUnit_automorphyFactor g Z
  have hMt : IsUnit Mᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hM)
  have hMh : IsUnit Mᴴ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_conjTranspose]
        exact ((Matrix.isUnit_iff_isUnit_det _).mp hM).map (starRingEnd ℂ))
  have hY : IsUnit Y := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [show Y.det = (Z.imMat.det : ℂ) from (RingHom.map_det Complex.ofRealHom Z.imMat).symm]
    exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr Z.det_imMat_pos.ne'))
  have hYg_inv : Yg⁻¹ = μC⁻¹ • (M * Y⁻¹ * Mᴴ) := by
    refine Matrix.inv_eq_right_inv ?_
    change (petIm (gspActMat g Z)).map Complex.ofReal * (μC⁻¹ • (M * Y⁻¹ * Mᴴ)) = 1
    rw [imMat_gspActMat_map_ofReal g Z, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hμ, one_smul]
    calc M⁻¹ᴴ * Y * M⁻¹ * (M * Y⁻¹ * Mᴴ) = M⁻¹ᴴ * (Y * ((M⁻¹ * M) * Y⁻¹)) * Mᴴ := by
          simp only [Matrix.mul_assoc]
      _ = M⁻¹ᴴ * (Y * Y⁻¹) * Mᴴ := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.one_mul]
      _ = M⁻¹ᴴ * Mᴴ := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hY), Matrix.mul_one]
      _ = 1 := by
          rw [Matrix.conjTranspose_nonsing_inv,
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMh)]
  have hCH : Cᴴ = Cᵀ := by
    ext i j; simp [C, maassShim_gspBlockC_eq, Matrix.conjTranspose_apply]
  have hDH : Dᴴ = Dᵀ := by
    ext i j; simp [D, maassShim_gspBlockD_eq, Matrix.conjTranspose_apply]
  have hMh_eq : Mᴴ = Mᵀ - (2 * Complex.I) • (Y * Cᵀ) := by
    refine eq_sub_of_add_eq ?_
    have hsub : Mᵀ - Mᴴ = (2 * Complex.I) • (Y * Cᵀ) := by
      have h1 : Mᵀ = Z.1 * Cᵀ + Dᵀ := by
        change (C * Z.1 + D)ᵀ = Z.1 * Cᵀ + Dᵀ
        rw [Matrix.transpose_add, Matrix.transpose_mul, Z.isSymm.eq]
      have h2 : Mᴴ = Z.1ᴴ * Cᵀ + Dᵀ := by
        change (C * Z.1 + D)ᴴ = Z.1ᴴ * Cᵀ + Dᵀ
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hCH, hDH]
      rw [h1, h2, show Z.1 * Cᵀ + Dᵀ - (Z.1ᴴ * Cᵀ + Dᵀ) = (Z.1 - Z.1ᴴ) * Cᵀ by noncomm_ring,
        sub_conjTranspose_eq_two_I_smul_matIm Z.isSymm, Matrix.smul_mul]
      rfl
    rw [← hsub]; abel
  have hcore : μC • (M⁻¹ * Yg⁻¹ * M⁻¹ᵀ) = Y⁻¹ - (2 * Complex.I) • (M⁻¹ * C) := by
    rw [hYg_inv, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hμ, one_smul]
    have h1 : M⁻¹ * (M * Y⁻¹ * Mᴴ) * M⁻¹ᵀ = Y⁻¹ * Mᴴ * Mᵀ⁻¹ := by
      rw [Matrix.transpose_nonsing_inv]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc M⁻¹ M,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.one_mul]
    rw [h1, hMh_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Y⁻¹ Mᵀ,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMt), Matrix.mul_one]
    congr 1; rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
    rw [← Matrix.mul_assoc Y⁻¹ Y,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hY), Matrix.one_mul]
    have hsym := (maassShim_automorphyFactor_inv_mul_blockC_isSymm g Z).eq
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv] at hsym; exact hsym
  have hcoeff : -(((4 * (Real.pi : ℂ))⁻¹) * (2 * Complex.I)) = maassShimAlgFactor 1 := by
    unfold maassShimAlgFactor; rw [pow_one]
    refine eq_inv_of_mul_eq_one_left ?_
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
    calc -((4 * (Real.pi : ℂ))⁻¹ * (2 * Complex.I)) * (2 * (Real.pi : ℂ) * Complex.I)
        = (4 * (Real.pi : ℂ))⁻¹ * (4 * (Real.pi : ℂ)) * -(Complex.I * Complex.I) := by ring
      _ = 1 := by
          rw [inv_mul_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hpi), hI2]; norm_num
  unfold maassShimInvFourPiIm
  calc μC • (M⁻¹ * ((4 * (Real.pi : ℂ))⁻¹ • Yg⁻¹) * M⁻¹ᵀ)
      = (4 * (Real.pi : ℂ))⁻¹ • (μC • (M⁻¹ * Yg⁻¹ * M⁻¹ᵀ)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]
    _ = (4 * (Real.pi : ℂ))⁻¹ • Y⁻¹ +
          (-(((4 * (Real.pi : ℂ))⁻¹) * (2 * Complex.I))) • (M⁻¹ * C) := by
          rw [hcore, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
    _ = (4 * (Real.pi : ℂ))⁻¹ • Y⁻¹ + maassShimAlgFactor 1 • (M⁻¹ * C) := by rw [hcoeff]

/-- Zero extension of a scalar function $f : \mathbb{H}_2 \to \mathbb{C}$ to $\mathbb{C}^3$. -/
@[expose]
def maassShimScalarExt (f : SiegelUpperHalf → ℂ) (z : Fin 3 → ℂ) : ℂ :=
  @dite _ (z ∈ siegelDomain) (Classical.propDecidable _)
    (fun h ↦ f (ofSiegelDomain z h)) (fun _ ↦ 0)

/-- Evaluation of `maassShimScalarExt` inside `siegelDomain`. -/
theorem maassShim_scalarExt_of_mem (f : SiegelUpperHalf → ℂ) {z : Fin 3 → ℂ}
    (hz : z ∈ siegelDomain) : maassShimScalarExt f z = f (ofSiegelDomain z hz) := by
  simp [maassShimScalarExt, hz]

/-- Evaluation of `maassShimScalarExt` outside `siegelDomain`. -/
theorem maassShim_scalarExt_of_not_mem (f : SiegelUpperHalf → ℂ) {z : Fin 3 → ℂ}
    (hz : z ∉ siegelDomain) : maassShimScalarExt f z = 0 := by
  simp [maassShimScalarExt, hz]

/-- Wirtinger holomorphic partial derivative
$\partial_{z_a} F(z) = \tfrac{1}{2}\bigl(D_{\mathbb{R}} F(z)(e_a) - i\, D_{\mathbb{R}} F(z)(i e_a)
\bigr)$ on $\mathbb{C}^3$. -/
@[expose]
def maassShimWirtinger (a : Fin 3) (F : (Fin 3 → ℂ) → ℂ) (z : Fin 3 → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ F z (Pi.single a 1) - Complex.I * fderiv ℝ F z (Pi.single a Complex.I))

private lemma maassShim_wirtinger_lin_aux (L : (Fin 3 → ℂ) →L[ℝ] ℂ) (v : Fin 3 → ℂ) :
    (2 : ℂ)⁻¹ * (L v - Complex.I * L (Complex.I • v)) =
      ∑ b : Fin 3,
        ((2 : ℂ)⁻¹ * (L (Pi.single b 1) - Complex.I * L (Pi.single b Complex.I))) * v b := by
  have hv : v = ∑ b : Fin 3,
      ((v b).re • (Pi.single b (1 : ℂ) : Fin 3 → ℂ) +
        (v b).im • (Pi.single b Complex.I : Fin 3 → ℂ)) := by
    ext j; rw [Fin.sum_univ_three]; fin_cases j <;> simp [Complex.real_smul]
  have hiv : Complex.I • v = ∑ b : Fin 3,
      ((-(v b).im) • (Pi.single b (1 : ℂ) : Fin 3 → ℂ) +
        (v b).re • (Pi.single b Complex.I : Fin 3 → ℂ)) := by
    ext j; rw [Fin.sum_univ_three]; fin_cases j <;>
      simp [Complex.real_smul, Complex.ext_iff]
  have h1 : L v = ∑ b : Fin 3,
      (((v b).re : ℂ) * L (Pi.single b 1) + ((v b).im : ℂ) * L (Pi.single b Complex.I)) := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_add, map_smul, Complex.real_smul]
  have h2 : L (Complex.I • v) = ∑ b : Fin 3,
      (((-(v b).im : ℝ) : ℂ) * L (Pi.single b 1) + ((v b).re : ℂ) * L (Pi.single b Complex.I)) := by
    conv_lhs => rw [hiv]
    simp only [map_sum, map_add, map_smul, Complex.real_smul]
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  conv_rhs => rw [(Complex.re_add_im (v b)).symm]
  push_cast
  linear_combination (2 : ℂ)⁻¹ * ((v b).im : ℂ) * L (Pi.single b Complex.I) * hI2

/-- Wirtinger $\partial_{z_a}$ agrees with the complex Fréchet derivative for holomorphic maps. -/
theorem maassShim_wirtinger_of_differentiableAt_complex {F : (Fin 3 → ℂ) → ℂ} {z : Fin 3 → ℂ}
    (hF : DifferentiableAt ℂ F z) (a : Fin 3) :
    maassShimWirtinger a F z = fderiv ℂ F z (Pi.single a 1) := by
  have hR := hF.hasFDerivAt.restrictScalars ℝ
  unfold maassShimWirtinger; rw [hR.fderiv, ContinuousLinearMap.coe_restrictScalars']
  have hs : Pi.single a Complex.I = Complex.I • Pi.single a (1 : ℂ) := by
    ext j; by_cases h : j = a <;> simp [h]
  simp only [hs, map_smul, smul_eq_mul]
  have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  field_simp [two_ne_zero]; linear_combination -fderiv ℂ F z (Pi.single a 1) * hI2

/-- Wirtinger product rule for real-differentiable functions on $\mathbb{C}^3$. -/
theorem maassShim_wirtinger_mul {F G : (Fin 3 → ℂ) → ℂ} {z : Fin 3 → ℂ}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) (a : Fin 3) :
    maassShimWirtinger a (fun w ↦ F w * G w) z =
      maassShimWirtinger a F z * G z + F z * maassShimWirtinger a G z := by
  change maassShimWirtinger a (F * G) z = _
  unfold maassShimWirtinger; rw [(hF.hasFDerivAt.mul hG.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- Wirtinger linearity for constant scalar multiples. -/
theorem maassShim_wirtinger_const_mul (c : ℂ) {F : (Fin 3 → ℂ) → ℂ} {z : Fin 3 → ℂ}
    (hF : DifferentiableAt ℝ F z) (a : Fin 3) :
    maassShimWirtinger a (fun w ↦ c * F w) z = c * maassShimWirtinger a F z := by
  change maassShimWirtinger a (c • F) z = _
  unfold maassShimWirtinger; rw [(hF.hasFDerivAt.const_smul c).fderiv]
  simp only [smul_apply, smul_eq_mul]; ring

/-- Wirtinger holomorphic chain rule on $\mathbb{C}^3$. -/
theorem maassShim_wirtinger_comp_holomorphic {F : (Fin 3 → ℂ) → ℂ}
    {Φ : (Fin 3 → ℂ) → (Fin 3 → ℂ)} {z : Fin 3 → ℂ}
    (hF : DifferentiableAt ℝ F (Φ z)) (hΦ : DifferentiableAt ℂ Φ z) (a : Fin 3) :
    maassShimWirtinger a (F ∘ Φ) z =
      ∑ b : Fin 3, maassShimWirtinger b F (Φ z) * fderiv ℂ Φ z (Pi.single a 1) b := by
  have hcomp := hF.hasFDerivAt.comp z (hΦ.hasFDerivAt.restrictScalars ℝ)
  have hs : Pi.single a Complex.I = Complex.I • Pi.single a (1 : ℂ) := by
    ext j; by_cases h : j = a <;> simp [h]
  unfold maassShimWirtinger; rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', hs, map_smul]
  exact maassShim_wirtinger_lin_aux (fderiv ℝ F (Φ z)) (fderiv ℂ Φ z (Pi.single a 1))

/-- Analytic symmetric matrix derivative $\tilde{D}_Z f = (2\pi i)^{-1} D_Z f$ on $\mathbb{H}_2$. -/
@[expose]
def maassShimAnMatDeriv (f : SiegelUpperHalf → ℂ) (Z : SiegelUpperHalf) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let z := siegelCoords Z
  maassShimAlgFactor 1 • sym2OfVec ![
    maassShimWirtinger 0 (maassShimScalarExt f) z,
    (2 : ℂ)⁻¹ * maassShimWirtinger 1 (maassShimScalarExt f) z,
    maassShimWirtinger 2 (maassShimScalarExt f) z]

/-- Analytic first-order vector-valued Maass--Shimura operator
$\mathbf{D}_k^{\mathrm{an}}(f)(Z) = \tilde{D}_Z f(Z) - k\, U(Z)\, f(Z)$. -/
@[expose]
def maassShimAnVecOp (k : ℕ) (f : SiegelUpperHalf → ℂ) (Z : SiegelUpperHalf) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  maassShimAnMatDeriv f Z - (k : ℂ) • (f Z • maassShimInvFourPiIm Z)

/-- Symmetry of `maassShimAnVecOp k f Z`. -/
theorem maassShim_anVecOp_isSymm (k : ℕ) (f : SiegelUpperHalf → ℂ) (Z : SiegelUpperHalf) :
    (maassShimAnVecOp k f Z).IsSymm := by
  unfold maassShimAnVecOp maassShimAnMatDeriv
  have h1 : (sym2OfVec ![maassShimWirtinger 0 (maassShimScalarExt f) (siegelCoords Z),
      (2 : ℂ)⁻¹ * maassShimWirtinger 1 (maassShimScalarExt f) (siegelCoords Z),
      maassShimWirtinger 2 (maassShimScalarExt f) (siegelCoords Z)]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_smul, h1.eq, (maassShim_invFourPiIm_isSymm Z).eq]

/-- Analytic first-order Maass--Shimura operator landing in `SymPow2 ((k + 2) - k)`. -/
@[expose]
def maassShimAnVecOpSymPow (k : ℕ) (f : SiegelUpperHalf → ℂ) (Z : SiegelUpperHalf) :
    SymPow2 ((k + 2) - k) :=
  maassShimSymPowCast k (maassShimSym2Equiv.symm (vecOfSym2 (maassShimAnVecOp k f Z)))

private def maassShimEntrySym2CLM (C : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (Fin 3 → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ (C * sym2OfVec h) i j
      map_add' := fun h₁ h₂ ↦ by
        rw [maassShim_sym2OfVec_add, Matrix.mul_add, Matrix.add_apply]
      map_smul' := fun c h ↦ by
        rw [maassShim_sym2OfVec_smul, Matrix.mul_smul, Matrix.smul_apply, RingHom.id_apply] }

private def maassShimTraceSym2CLM (K : Matrix (Fin 2) (Fin 2) ℂ) : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ Matrix.trace (K * sym2OfVec h)
      map_add' := fun h₁ h₂ ↦ by
        rw [maassShim_sym2OfVec_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c h ↦ by
        rw [maassShim_sym2OfVec_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }

private lemma maassShim_hasFDerivAt_det_inv_pow (g : GSp4Pos ℝ) (k : ℕ) (Z : SiegelUpperHalf) :
    HasFDerivAt (fun w : Fin 3 → ℂ ↦ (gspBlockC g * sym2OfVec w + gspBlockD g).det⁻¹ ^ k)
      ((-(k : ℂ) * (petAutoFactor g Z).det⁻¹ ^ k) •
        maassShimTraceSym2CLM ((petAutoFactor g Z)⁻¹ * gspBlockC g)) (siegelCoords Z) := by
  set z := siegelCoords Z; set C := gspBlockC g; set D := gspBlockD g
  let Q : (Fin 3 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ C * sym2OfVec w + D
  have hQz : Q z = petAutoFactor g Z := by simp [Q, z, sym2OfVec_siegelCoords]; rfl
  have hdet0 : (Q z).det ≠ 0 := hQz ▸ det_automorphyFactor_ne_zero g Z
  have hproj : ∀ i j : Fin 2, HasFDerivAt (fun w ↦ Q w i j) (maassShimEntrySym2CLM C i j) z :=
    fun i j ↦ (maassShimEntrySym2CLM C i j).hasFDerivAt.add_const (D i j)
  have hdetF : HasFDerivAt (fun w ↦ (Q w).det)
      ((Q z).det • maassShimTraceSym2CLM ((Q z)⁻¹ * C)) z := by
    rw [show (fun w ↦ (Q w).det) = fun w ↦ Q w 0 0 * Q w 1 1 - Q w 0 1 * Q w 1 0 from
      funext fun w ↦ Matrix.det_fin_two (Q w)]
    convert ((hproj 0 0).mul (hproj 1 1)).sub ((hproj 0 1).mul (hproj 1 0)) using 1
    ext h
    have hinv : (Q z)⁻¹ = (Q z).det⁻¹ • !![Q z 1 1, -Q z 0 1; -Q z 1 0, Q z 0 0] := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    simp only [smul_apply, sub_apply, add_apply,
      maassShimTraceSym2CLM, maassShimEntrySym2CLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Matrix.mul_assoc, hinv, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← mul_assoc, mul_inv_cancel₀ hdet0, one_mul]; ring
  have hinvF : HasFDerivAt (fun w ↦ (Q w).det⁻¹)
      ((-((Q z).det ^ 2)⁻¹) • ((Q z).det • maassShimTraceSym2CLM ((Q z)⁻¹ * C))) z := by
    have hcomp' : HasFDerivAt (fun w ↦ (Q w).det⁻¹)
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-((Q z).det ^ 2)⁻¹)).comp
          ((Q z).det • maassShimTraceSym2CLM ((Q z)⁻¹ * C))) z :=
      (hasDerivAt_inv hdet0).hasFDerivAt.comp z hdetF
    convert hcomp' using 1
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_apply, smul_eq_mul]; ring
  have hpow := hinvF.pow k
  convert hpow using 1; ext h; rw [← hQz]
  simp only [smul_apply, nsmul_eq_mul, smul_eq_mul]
  cases k with
  | zero => simp
  | succ m => simp only [Nat.add_one_sub_one, pow_succ]; field_simp [hdet0]

private lemma maassShim_eventuallyEq_comp_gsp (g : GSp4Pos ℝ) (f : SiegelUpperHalf → ℂ)
    (Z : SiegelUpperHalf) :
    maassShimScalarExt (fun W ↦ f (g • W)) =ᶠ[nhds (siegelCoords Z)]
      (maassShimScalarExt f ∘ gspCoordsAct g) := by
  filter_upwards [isOpen_siegelDomain.mem_nhds (siegelCoords_mem_siegelDomain Z)] with w hw
  have hgw : gspCoordsAct g w = siegelCoords (g • ofSiegelDomain w hw) := by
    conv_lhs => rw [← siegelCoords_ofSiegelDomain w hw]
    exact gspCoordsAct_siegelCoords g (ofSiegelDomain w hw)
  have hgwd : gspCoordsAct g w ∈ siegelDomain :=
    hgw ▸ siegelCoords_mem_siegelDomain (g • ofSiegelDomain w hw)
  simp only [Function.comp_apply, maassShim_scalarExt_of_mem _ hw,
    maassShim_scalarExt_of_mem _ hgwd]
  rw [show ofSiegelDomain (gspCoordsAct g w) hgwd = g • ofSiegelDomain w hw from by
    rw [← ofSiegelDomain_siegelCoords (g • ofSiegelDomain w hw)]; congr 1]

private lemma maassShim_anMatDeriv_comp_gsp (g : GSp4Pos ℝ) (f : SiegelUpperHalf → ℂ)
    (Z : SiegelUpperHalf) (hf : DifferentiableAt ℝ (maassShimScalarExt f) (siegelCoords (g • Z))) :
    maassShimAnMatDeriv (fun W ↦ f (g • W)) Z =
      Complex.ofReal (gspSimilitude g.1) •
        ((petAutoFactor g Z)⁻¹ * maassShimAnMatDeriv f (g • Z) * (petAutoFactor g Z)⁻¹ᵀ) := by
  have hΦ := hasFDerivAt_gspCoordsAct g Z
  have hΦz := gspCoordsAct_siegelCoords g Z
  have hwirt : ∀ a : Fin 3,
      maassShimWirtinger a (maassShimScalarExt (fun W ↦ f (g • W))) (siegelCoords Z) =
        ∑ b : Fin 3, maassShimWirtinger b (maassShimScalarExt f) (siegelCoords (g • Z)) *
          (gspSmulFDerivC g Z (Pi.single a 1)) b := fun a ↦ by
    have h1 : maassShimWirtinger a (maassShimScalarExt (fun W ↦ f (g • W))) (siegelCoords Z) =
        maassShimWirtinger a (maassShimScalarExt f ∘ gspCoordsAct g) (siegelCoords Z) := by
      unfold maassShimWirtinger; rw [(maassShim_eventuallyEq_comp_gsp g f Z).fderiv_eq]
    rw [h1, maassShim_wirtinger_comp_holomorphic (hΦz.symm ▸ hf) hΦ.differentiableAt a,
      hΦ.fderiv, hΦz]
  unfold maassShimAnMatDeriv
  refine maassShim_fin2_ext ?_ ?_ ?_ ?_ <;>
    (simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      sym2OfVec_zero_zero, sym2OfVec_zero_one, sym2OfVec_one_zero, sym2OfVec_one_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.sum_univ_two, hwirt, Fin.sum_univ_three,
      maassShim_gspSmulFDerivC_apply, Pi.smul_apply, maassShim_vecOfSym2_eq, Pi.single_apply,
      Fin.isValue, show (0 : Fin 3) ≠ 1 from by decide, show (0 : Fin 3) ≠ 2 from by decide,
      show (1 : Fin 3) ≠ 0 from by decide, show (1 : Fin 3) ≠ 2 from by decide,
      show (2 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 1 from by decide, ↓reduceIte]; ring)

private lemma maassShim_anMatDeriv_det_pow (g : GSp4Pos ℝ) (k : ℕ) (Z : SiegelUpperHalf) :
    maassShimAnMatDeriv (fun W ↦ (petAutoFactor g W).det⁻¹ ^ k) Z =
      (-(k : ℂ) * (petAutoFactor g Z).det⁻¹ ^ k) •
        (maassShimAlgFactor 1 • ((petAutoFactor g Z)⁻¹ * gspBlockC g)) := by
  have hpow := maassShim_hasFDerivAt_det_inv_pow g k Z
  have hev : maassShimScalarExt (fun W ↦ (petAutoFactor g W).det⁻¹ ^ k) =ᶠ[nhds (siegelCoords Z)]
      fun w ↦ (gspBlockC g * sym2OfVec w + gspBlockD g).det⁻¹ ^ k := by
    filter_upwards [isOpen_siegelDomain.mem_nhds (siegelCoords_mem_siegelDomain Z)] with w hw
    rw [maassShim_scalarExt_of_mem _ hw]; rfl
  have hwirt : ∀ a : Fin 3,
      maassShimWirtinger a (maassShimScalarExt (fun W ↦ (petAutoFactor g W).det⁻¹ ^ k))
          (siegelCoords Z) =
        (-(k : ℂ) * (petAutoFactor g Z).det⁻¹ ^ k) *
          Matrix.trace (((petAutoFactor g Z)⁻¹ * gspBlockC g) * sym2OfVec (Pi.single a 1)) := by
    intro a
    have h1 : maassShimWirtinger a
        (maassShimScalarExt (fun W ↦ (petAutoFactor g W).det⁻¹ ^ k)) (siegelCoords Z) =
        maassShimWirtinger a
          (fun w ↦ (gspBlockC g * sym2OfVec w + gspBlockD g).det⁻¹ ^ k) (siegelCoords Z) := by
      unfold maassShimWirtinger; rw [hev.fderiv_eq]
    rw [h1, maassShim_wirtinger_of_differentiableAt_complex hpow.differentiableAt a, hpow.fderiv]
    simp [maassShimTraceSym2CLM]
  set K := (petAutoFactor g Z)⁻¹ * gspBlockC g
  have hsym : K 1 0 = K 0 1 := by
    simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1)
      (maassShim_automorphyFactor_inv_mul_blockC_isSymm g Z).eq
  unfold maassShimAnMatDeriv
  refine maassShim_fin2_ext ?_ ?_ ?_ ?_ <;>
    (simp only [Matrix.smul_apply, smul_eq_mul, sym2OfVec_zero_zero, sym2OfVec_zero_one,
      sym2OfVec_one_zero, sym2OfVec_one_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hwirt, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Pi.single_apply, Fin.isValue,
      show (0 : Fin 3) ≠ 1 from by decide, show (0 : Fin 3) ≠ 2 from by decide,
      show (1 : Fin 3) ≠ 0 from by decide, show (1 : Fin 3) ≠ 2 from by decide,
      show (2 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 1 from by decide, ↓reduceIte,
      hsym]; ring)

private lemma maassShim_diff_slash (k : ℕ) (f : SiegelUpperHalf → ℂ) (g : GSp4Pos ℝ)
    (Z : SiegelUpperHalf) (hf : DifferentiableAt ℝ (maassShimScalarExt f) (siegelCoords (g • Z))) :
    DifferentiableAt ℝ (maassShimScalarExt (siegelSlashScalar k f g)) (siegelCoords Z) := by
  set z := siegelCoords Z
  have hφ : DifferentiableAt ℝ (fun w ↦
      (((gspSimilitude g.1 : ℝ) ^ (2 * (k : ℤ) - 3) : ℝ) : ℂ) *
        (gspBlockC g * sym2OfVec w + gspBlockD g).det⁻¹ ^ k) z :=
    (((hasFDerivAt_const _ z).mul
      (maassShim_hasFDerivAt_det_inv_pow g k Z)).restrictScalars ℝ).differentiableAt
  have hfcomp : DifferentiableAt ℝ (maassShimScalarExt f ∘ gspCoordsAct g) z :=
    (gspCoordsAct_siegelCoords g Z ▸ hf).comp z
      ((hasFDerivAt_gspCoordsAct g Z).restrictScalars ℝ).differentiableAt
  have hev : maassShimScalarExt (siegelSlashScalar k f g) =ᶠ[nhds z]
      fun w ↦ ((((gspSimilitude g.1 : ℝ) ^ (2 * (k : ℤ) - 3) : ℝ) : ℂ) *
        (gspBlockC g * sym2OfVec w + gspBlockD g).det⁻¹ ^ k) *
        (maassShimScalarExt f ∘ gspCoordsAct g) w := by
    filter_upwards [isOpen_siegelDomain.mem_nhds (siegelCoords_mem_siegelDomain Z),
      maassShim_eventuallyEq_comp_gsp g f Z] with w hw hfw
    rw [maassShim_scalarExt_of_mem _ hw, ← hfw, maassShim_scalarExt_of_mem _ hw]; rfl
  exact (hφ.mul hfcomp).congr_of_eventuallyEq hev

/-- **Analytic Slash-Action Commutation Theorem on $\mathbb{H}_2$**:
$\mathbf{D}_k^{\mathrm{an}}(f \mid_k g)(Z) = \mu(g)^{-1} \cdot
\bigl(\mathbf{D}_k^{\mathrm{an}} f \mid_{(k + 2, k)} g\bigr)(Z)$. -/
theorem maassShim_anVecOp_slash (k : ℕ) (f : SiegelUpperHalf → ℂ) (g : GSp4Pos ℝ)
    (Z : SiegelUpperHalf) (hf : DifferentiableAt ℝ (maassShimScalarExt f) (siegelCoords (g • Z))) :
    maassShimAnVecOpSymPow k (siegelSlashScalar k f g) Z =
      (Complex.ofReal (gspSimilitude g.1))⁻¹ •
        siegelSlash (k + 2) k (maassShimAnVecOpSymPow k f) g Z := by
  set z := siegelCoords Z; set μ : ℝ := gspSimilitude g.1
  set μC : ℂ := Complex.ofReal μ; set j := petAutoFactor g Z
  have hμ0 : μ ≠ 0 := g.2.1.ne'; have hμC0 : μC ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0
  let c : ℂ := ((μ ^ (2 * (k : ℤ) - 3) : ℝ) : ℂ)
  let hdet : SiegelUpperHalf → ℂ := fun W ↦ (petAutoFactor g W).det⁻¹ ^ k
  let fcomp : SiegelUpperHalf → ℂ := fun W ↦ f (g • W)
  have hdet_diff : DifferentiableAt ℝ (maassShimScalarExt hdet) z := by
    have hev : maassShimScalarExt hdet =ᶠ[nhds z]
        fun w ↦ (gspBlockC g * sym2OfVec w + gspBlockD g).det⁻¹ ^ k := by
      filter_upwards [isOpen_siegelDomain.mem_nhds (siegelCoords_mem_siegelDomain Z)] with w hw
      rw [maassShim_scalarExt_of_mem _ hw]; rfl
    have hd := ((maassShim_hasFDerivAt_det_inv_pow g k Z).restrictScalars ℝ).differentiableAt
    exact hd.congr_of_eventuallyEq hev
  have hfcomp_diff : DifferentiableAt ℝ (maassShimScalarExt fcomp) z :=
    ((gspCoordsAct_siegelCoords g Z ▸ hf).comp z
      (((hasFDerivAt_gspCoordsAct g Z).restrictScalars ℝ).differentiableAt)).congr_of_eventuallyEq
      (maassShim_eventuallyEq_comp_gsp g f Z)
  have hsl_ev : maassShimScalarExt (siegelSlashScalar k f g) =ᶠ[nhds z]
      fun w ↦ c * (maassShimScalarExt hdet w * maassShimScalarExt fcomp w) := by
    filter_upwards [isOpen_siegelDomain.mem_nhds (siegelCoords_mem_siegelDomain Z)] with w hw
    simp only [maassShim_scalarExt_of_mem _ hw, maassShim_siegelSlashScalar_apply, c, μ, hdet,
      fcomp, mul_assoc]
  have hmat_deriv : maassShimAnMatDeriv (siegelSlashScalar k f g) Z =
      c • (hdet Z • maassShimAnMatDeriv fcomp Z + fcomp Z • maassShimAnMatDeriv hdet Z) := by
    have hwirt : ∀ a : Fin 3,
        maassShimWirtinger a (maassShimScalarExt (siegelSlashScalar k f g)) (siegelCoords Z) =
          c * (hdet Z * maassShimWirtinger a (maassShimScalarExt fcomp) (siegelCoords Z) +
            fcomp Z * maassShimWirtinger a (maassShimScalarExt hdet) (siegelCoords Z)) := fun a ↦ by
      have h1 : maassShimWirtinger a (maassShimScalarExt (siegelSlashScalar k f g))
            (siegelCoords Z) =
          maassShimWirtinger a
            (fun w ↦ c * (maassShimScalarExt hdet w * maassShimScalarExt fcomp w))
            (siegelCoords Z) := by
        unfold maassShimWirtinger; rw [hsl_ev.fderiv_eq]
      have hprod_diff :
          DifferentiableAt ℝ (fun w ↦ maassShimScalarExt hdet w * maassShimScalarExt fcomp w) z :=
        hdet_diff.mul hfcomp_diff
      rw [h1, maassShim_wirtinger_const_mul c hprod_diff a,
        maassShim_wirtinger_mul hdet_diff hfcomp_diff a,
        maassShim_scalarExt_of_mem hdet (siegelCoords_mem_siegelDomain Z),
        maassShim_scalarExt_of_mem fcomp (siegelCoords_mem_siegelDomain Z),
        ofSiegelDomain_siegelCoords]; ring
    unfold maassShimAnMatDeriv
    refine maassShim_fin2_ext ?_ ?_ ?_ ?_ <;>
      (simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, sym2OfVec_zero_zero,
        sym2OfVec_zero_one, sym2OfVec_one_zero, sym2OfVec_one_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hwirt]; ring)
  have hmat_total : maassShimAnVecOp k (siegelSlashScalar k f g) Z =
      (c * μC * hdet Z) • (j⁻¹ * maassShimAnVecOp k f (g • Z) * j⁻¹ᵀ) := by
    unfold maassShimAnVecOp
    rw [hmat_deriv, maassShim_anMatDeriv_comp_gsp g f Z hf, maassShim_anMatDeriv_det_pow g k Z,
      show siegelSlashScalar k f g Z = c * hdet Z * fcomp Z by
        simp [maassShim_siegelSlashScalar_apply, c, μ, hdet, fcomp, mul_assoc]]
    have hcollect :
        c • (hdet Z • (μC • (j⁻¹ * maassShimAnMatDeriv f (g • Z) * j⁻¹ᵀ)) +
            fcomp Z • ((-(k : ℂ) * hdet Z) • (maassShimAlgFactor 1 • (j⁻¹ * gspBlockC g)))) -
          (k : ℂ) • ((c * hdet Z * fcomp Z) • maassShimInvFourPiIm Z) =
        (c * hdet Z) • (μC • (j⁻¹ * maassShimAnMatDeriv f (g • Z) * j⁻¹ᵀ) -
          ((k : ℂ) * fcomp Z) •
            (maassShimInvFourPiIm Z + maassShimAlgFactor 1 • (j⁻¹ * gspBlockC g))) := by
      ext i j'; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hcollect, ← maassShim_invFourPiIm_gspSmul g Z]
    ext i j'
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, smul_eq_mul, fcomp]; ring
  have hsim_pow : c * μC = μC⁻¹ * ((μ ^ (((k + 2 : ℕ) : ℤ) + (k : ℤ) - 3) : ℝ) : ℂ) := by
    rw [show (((k + 2 : ℕ) : ℤ) + (k : ℤ) - 3) = (2 * (k : ℤ) - 3) + 2 by omega,
      zpow_add₀ hμ0, zpow_two, Complex.ofReal_mul, Complex.ofReal_mul]
    change c * μC = μC⁻¹ * (c * (μC * μC)); field_simp [hμC0]
  unfold maassShimAnVecOpSymPow
  rw [maassShim_siegelSlash_apply, ← maassShim_symPowCast_symPowMap, ← map_smul, ← map_smul,
    ← map_smul]
  congr 1; apply maassShimSym2Equiv.injective
  have hsym_smul : ∀ (a : ℂ) (v : Fin 3 → ℂ), sym2OfVec (a • v) = a • sym2OfVec v :=
    maassShim_sym2OfVec_smul
  have hsym_eq : sym2OfVec (maassShimSym2Equiv (maassShimSym2Equiv.symm
        (vecOfSym2 (maassShimAnVecOp k (siegelSlashScalar k f g) Z)))) =
      sym2OfVec (maassShimSym2Equiv (μC⁻¹ •
        (((μ ^ (((k + 2 : ℕ) : ℤ) + (k : ℤ) - 3) : ℝ) : ℂ) •
          (hdet Z • symPowMap 2 j⁻¹ (maassShimSym2Equiv.symm
            (vecOfSym2 (maassShimAnVecOp k f (g • Z)))))))) := by
    rw [LinearEquiv.apply_symm_apply, sym2OfVec_vecOfSym2 (maassShim_anVecOp_isSymm k _ Z),
      map_smul, map_smul, map_smul, hsym_smul, hsym_smul, hsym_smul,
      maassShim_sym2Equiv_symPowMap, LinearEquiv.apply_symm_apply,
      sym2OfVec_vecOfSym2 (maassShim_anVecOp_isSymm k f (g • Z)),
      smul_smul, smul_smul, ← hsim_pow, hmat_total]
  simpa only [vecOfSym2_sym2OfVec] using congrArg vecOfSym2 hsym_eq

/-- **Modularity Preservation under $\Gamma \le \mathrm{Sp}_4(\mathbb{R})$**: if $f$ has scalar
weight $k$ under $\gamma$ with $\mu(\gamma) = 1$, then $\mathbf{D}_k^{\mathrm{an}}(f)$ has vector
weight $(k + 2, k)$ under $\gamma$. -/
theorem maassShim_anVecOp_modular_of_similitude_one (k : ℕ) (f : SiegelUpperHalf → ℂ)
    (γ : GSp4Pos ℝ) (hsim : gspSimilitude γ.1 = 1) (hmod : siegelSlashScalar k f γ = f)
    (Z : SiegelUpperHalf) (hf : DifferentiableAt ℝ (maassShimScalarExt f) (siegelCoords (γ • Z))) :
    siegelSlash (k + 2) k (maassShimAnVecOpSymPow k f) γ Z = maassShimAnVecOpSymPow k f Z := by
  have h := maassShim_anVecOp_slash k f γ Z hf
  rw [hmod, hsim, Complex.ofReal_one, inv_one, one_smul] at h; exact h.symm

private lemma maassShim_anVecOpSymPow_fintype_sum {ι : Type*} [Fintype ι] (k : ℕ)
    (F : ι → SiegelUpperHalf → ℂ) (Z : SiegelUpperHalf)
    (hF : ∀ i : ι, DifferentiableAt ℝ (maassShimScalarExt (F i)) (siegelCoords Z)) :
    maassShimAnVecOpSymPow k (fun W ↦ ∑ i : ι, F i W) Z =
      ∑ i : ι, maassShimAnVecOpSymPow k (F i) Z := by
  have hwirt_sum : ∀ a : Fin 3,
      maassShimWirtinger a (maassShimScalarExt (fun W ↦ ∑ i : ι, F i W)) (siegelCoords Z) =
        ∑ i : ι, maassShimWirtinger a (maassShimScalarExt (F i)) (siegelCoords Z) := fun a ↦ by
    have hev : maassShimScalarExt (fun W ↦ ∑ i : ι, F i W) =ᶠ[nhds (siegelCoords Z)]
        fun w ↦ ∑ i : ι, maassShimScalarExt (F i) w := by
      filter_upwards [isOpen_siegelDomain.mem_nhds (siegelCoords_mem_siegelDomain Z)] with w hw
      rw [maassShim_scalarExt_of_mem _ hw]
      exact Finset.sum_congr rfl fun i _ ↦ (maassShim_scalarExt_of_mem (F i) hw).symm
    have h1 : maassShimWirtinger a (maassShimScalarExt (fun W ↦ ∑ i : ι, F i W)) (siegelCoords Z) =
        maassShimWirtinger a (fun w ↦ ∑ i : ι, maassShimScalarExt (F i) w) (siegelCoords Z) := by
      unfold maassShimWirtinger; rw [hev.fderiv_eq]
    rw [h1]
    have hfsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hF i).hasFDerivAt
    unfold maassShimWirtinger; rw [hfsum.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsum_mat : maassShimAnVecOp k (fun W ↦ ∑ i : ι, F i W) Z =
      ∑ i : ι, maassShimAnVecOp k (F i) Z := by
    unfold maassShimAnVecOp maassShimAnMatDeriv
    refine maassShim_fin2_ext ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        sym2OfVec_zero_zero, sym2OfVec_zero_one, sym2OfVec_one_zero, sym2OfVec_one_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, hwirt_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  unfold maassShimAnVecOpSymPow; rw [hsum_mat]
  have hvec : vecOfSym2 (∑ i : ι, maassShimAnVecOp k (F i) Z) =
      ∑ i : ι, vecOfSym2 (maassShimAnVecOp k (F i) Z) := by
    ext idx; fin_cases idx <;> simp [maassShim_vecOfSym2_eq]
  rw [hvec, map_sum, map_sum]

/-- **Double-Coset Hecke Commutation Theorem on $\mathbb{H}_2$**:
$\mathbf{D}_k^{\mathrm{an}}\bigl(T_k(g) f\bigr)(Z) = \mu(g)^{-1} \cdot
T_{(k+2, k)}(g)\bigl(\mathbf{D}_k^{\mathrm{an}} f\bigr)(Z)$. -/
theorem maassShim_anVecOp_doubleCosetHecke (Γ : Subgroup (GSp4Pos ℝ))
    (hΓ : ∀ γ ∈ Γ, gspSimilitude γ.1 = 1) (k : ℕ) (g : GSp4Pos ℝ)
    [Fintype (Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ)]
    (f : SiegelUpperHalf → ℂ) (Z : SiegelUpperHalf)
    (hf : ∀ q : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ,
      DifferentiableAt ℝ (maassShimScalarExt f) (siegelCoords ((g * (Quotient.out q).1⁻¹) • Z))) :
    maassShimAnVecOpSymPow k
        (fun W ↦ ∑ q : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ,
          siegelSlashScalar k f (g * (Quotient.out q).1⁻¹) W) Z =
      (Complex.ofReal (gspSimilitude g.1))⁻¹ •
        doubleCosetHecke Γ (k + 2) k g (maassShimAnVecOpSymPow k f) Z := by
  have hsum_op := maassShim_anVecOpSymPow_fintype_sum k
    (fun q : Γ ⧸ (gammaConjInter Γ g).subgroupOf Γ ↦
      siegelSlashScalar k f (g * (Quotient.out q).1⁻¹)) Z
    (fun q ↦ maassShim_diff_slash k f (g * (Quotient.out q).1⁻¹) Z (hf q))
  rw [hsum_op, doubleCosetHecke_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hsim_q : gspSimilitude (g * (Quotient.out q).1⁻¹).1 = gspSimilitude g.1 := by
    rw [gspSimilitude_mul, gspSimilitude_inv, hΓ _ (Quotient.out q).2, inv_one, mul_one]
  rw [maassShim_anVecOp_slash k f (g * (Quotient.out q).1⁻¹) Z (hf q), hsim_q]

end AnalyticSymplecticCovariance

/-! ### 3. Concrete Ground Instances and Singular-Weight Sharpness Counterexamples -/

section GroundAndSharpness

/-- Singleton Fourier mode $q^{T_0} \in R\llbracket \Lambda_2^+ \rrbracket$. -/
@[expose]
def maassShimMode (R : Type*) [CommRing R] (T₀ : HalfIntSym2Pos) : SiegelQExp R :=
  ⟨fun T ↦ if T = T₀ then 1 else 0⟩

/-- Coefficient evaluation for `maassShimMode`. -/
@[simp]
theorem maassShim_coeff_mode {R : Type*} [CommRing R] (T₀ T : HalfIntSym2Pos) :
    (maassShimMode R T₀).coeff T = if T = T₀ then 1 else 0 := rfl

/-- Concrete ground evaluation at $T_0 = I_2$ and weight $k = 4$:
$\delta_4(q^{I_2})$ has holomorphic ($U = 0$) coefficient $1$ at $I_2$, Pochhammer factors
$\varepsilon_2(4, 1) = 14$ and $\varepsilon_2(4, 2) = 315$, and is nonzero. -/
theorem maassShim_ground_diagOne_delta :
    (maassShimConstU ℚ (maassShimDelta ℚ (4 : ℚ)
        (maassShimHolEmbed ℚ (maassShimMode ℚ HalfIntSym2Pos.diagOne)))).coeff
        HalfIntSym2Pos.diagOne = 1 ∧
      maassShimPochhammer ℚ (4 : ℚ) 1 = 14 ∧
      maassShimPochhammer ℚ (4 : ℚ) 2 = 315 ∧
      maassShimDelta ℚ (4 : ℚ)
        (maassShimHolEmbed ℚ (maassShimMode ℚ HalfIntSym2Pos.diagOne)) ≠ 0 := by
  have hc : (maassShimConstU ℚ (maassShimDelta ℚ (4 : ℚ)
      (maassShimHolEmbed ℚ (maassShimMode ℚ HalfIntSym2Pos.diagOne)))).coeff
      HalfIntSym2Pos.diagOne = 1 := by
    rw [maassShim_constU_delta_holEmbed]; norm_num [HalfIntSym2Pos.disc4_diagOne]
  have hp1 : maassShimPochhammer ℚ (4 : ℚ) 1 = 14 := by
    rw [maassShim_pochhammer_succ, maassShim_pochhammer_zero]; norm_num
  have hp2 : maassShimPochhammer ℚ (4 : ℚ) 2 = 315 := by
    rw [maassShim_pochhammer_succ, maassShim_pochhammer_succ, maassShim_pochhammer_zero]; norm_num
  refine ⟨hc, hp1, hp2, fun h0 ↦ ?_⟩
  rw [h0, map_zero, SiegelQExp.coeff_zero] at hc; norm_num at hc

/-- **Sharpness Counterexample 1 (Singular Weight $k = 0$ Annihilation)**:
at weight $k = 0$, $\delta_0(1) = 0$ on the nonzero constant expansion $1$. -/
theorem maassShim_sharpness_singular_weight_zero :
    maassShimDelta ℚ (0 : ℚ) (1 : MaassShimPoly ℚ) = 0 ∧
      maassShimPochhammer ℚ (0 : ℚ) 1 = 0 ∧ (1 : MaassShimPoly ℚ) ≠ 0 := by
  have h1 : maassShimDelta ℚ (0 : ℚ) (1 : MaassShimPoly ℚ) = 0 := by
    simpa only [pow_zero, Nat.cast_zero, sub_zero, zero_mul, zero_smul] using
      maassShim_delta_detU_pow (K := ℚ) (0 : ℚ) 0
  have hp : maassShimPochhammer ℚ (0 : ℚ) 1 = 0 := by
    rw [maassShim_pochhammer_succ, maassShim_pochhammer_zero]; norm_num
  refine ⟨h1, hp, fun h0 ↦ ?_⟩
  have hc := congrArg (fun P ↦ (maassShimConstU ℚ P).coeff 0) h0; simp at hc

/-- **Sharpness Counterexample 2 (Singular Half-Integral Weight $k = 1/2$ Annihilation)**:
at the genus-$2$ singular weight $k = \tfrac{1}{2}$, $\delta_{1/2}(1) = 0$. -/
theorem maassShim_sharpness_singular_weight_half :
    maassShimDelta ℚ ((1 / 2 : ℚ)) (1 : MaassShimPoly ℚ) = 0 ∧
      maassShimPochhammer ℚ ((1 / 2 : ℚ)) 1 = 0 := by
  have h1 : maassShimDelta ℚ ((1 / 2 : ℚ)) (1 : MaassShimPoly ℚ) = 0 := by
    simpa only [pow_zero, Nat.cast_zero, sub_zero, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self, mul_zero, zero_smul] using maassShim_delta_detU_pow (K := ℚ) ((1 / 2 : ℚ)) 0
  exact ⟨h1, by rw [maassShim_pochhammer_succ, maassShim_pochhammer_zero]; norm_num⟩

/-- **Sharpness Counterexample 3 (Boundary Annihilation on Degenerate Modes)**:
for every degenerate Klingen boundary matrix $T = \mathrm{diag}(n, 0) \in \Lambda_2^+$, the
holomorphic ($U = 0$) coefficient of $\delta_k(q^T)$ vanishes identically. -/
theorem maassShim_sharpness_boundary_mode_constU_zero (k : ℚ) (n : ℕ) (T : HalfIntSym2Pos) :
    (maassShimConstU ℚ (maassShimDelta ℚ k
        (maassShimHolEmbed ℚ (maassShimMode ℚ (HalfIntSym2Pos.klingenDiag n))))).coeff T = 0 := by
  rw [maassShim_constU_delta_holEmbed, maassShim_coeff_mode]
  split_ifs with hT
  · subst hT; simp [HalfIntSym2Pos.disc4_klingenDiag]
  · simp

/-- **Sharpness Counterexample 4 (Necessity of Shimura $(2\pi i)^{-1}$ Factor)**:
$(2\pi i)^{-1} \ne 1$ and $(2\pi i)^{-1} \ne 0$, so omitting it breaks symplectic covariance. -/
theorem maassShim_sharpness_algFactor_ne_one :
    maassShimAlgFactor 1 ≠ 1 ∧ maassShimAlgFactor 1 ≠ 0 := by
  refine ⟨fun h ↦ ?_, maassShim_algFactor_ne_zero 1⟩
  unfold maassShimAlgFactor at h; rw [pow_one, inv_eq_one] at h
  have him := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_im, mul_zero, zero_mul, sub_zero,
    mul_one, add_zero] at him
  linarith [Real.pi_pos]

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
