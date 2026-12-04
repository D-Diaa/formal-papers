/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genus-$2$ Andrianov Double Cosets, Involution Closure, Finite Index, and $T(p)$ Cosets

Develops the rational double-coset arithmetic of $\mathrm{GSp}_4^+(\mathbb{Q})$ with respect to
$\Gamma_0^{(2)}(N) \le \mathrm{Sp}_4(\mathbb{Z})$:
* Canonical embedding `gsp4RatToReal : GSp4Pos ℚ →* GSp4Pos ℝ` and explicit block constructors
  for $\Gamma_0^{(2)}(N)$.
* General symplectic-involution closure $D^* \in \Gamma_0^{(2)}(N) D \Gamma_0^{(2)}(N)$ for
  every diagonal generator $D = \mathrm{diag}(d_1, d_2, e_1, e_2)$ with $d_i \mid e_i$ and
  $\gcd(e_1 e_2, N) = 1$, specializing to $T(p)$, $T_1(p^2)$, $H_1(p)$, and $H_2(p)$.
* Finite index of $\Gamma_0^{(2)}(N) \cap g^{-1} \Gamma_0^{(2)}(N) g$ in $\Gamma_0^{(2)}(N)$
  for every $g \in \mathrm{GSp}_4^+(\mathbb{Q})$ and every level $N \ge 1$.
* Explicit complete right-coset decomposition and exact degree $\deg T(p) = 1 + p + p^2 + p^3$
  at every good prime $p \nmid N$.

## References

* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften **286**, Springer-Verlag, Berlin, 1987, Chapters 3--4.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften **254**,
  Springer-Verlag, Berlin, 1983, Chapter IV.
-/

public section

noncomputable section

open Matrix Subgroup
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonBase
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace
open scoped BigOperators MatrixGroups

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoset

/-! ### 1. Rational Symplectic Embedding, Diagonal Generators, Involution Closure & Finite Index -/

section RationalHecke

/-- Canonical group homomorphism $\mathrm{GSp}_4^+(\mathbb{Q}) \hookrightarrow
\mathrm{GSp}_4^+(\mathbb{R})$. -/
@[expose]
def gsp4RatToReal : GSp4Pos ℚ →* GSp4Pos ℝ where
  toFun := mapGSp4Pos (Rat.castHom ℝ) (fun hx ↦ Rat.cast_pos.mpr hx)
  map_one' := by
    apply Subtype.ext; ext i j
    by_cases h : i = j <;> simp [mapGSp4Pos_val, h]
  map_mul' a b := by
    apply Subtype.ext; ext i j
    simp [mapGSp4Pos_val, Matrix.mul_apply]

@[simp] theorem gsp4RatToReal_val (g : GSp4Pos ℚ) :
    (gsp4RatToReal g).1 = g.1.map (Rat.castHom ℝ) := rfl

theorem gsp4RatToReal_similitude (g : GSp4Pos ℚ) :
    gspSimilitude (gsp4RatToReal g).1 = ((gspSimilitude g.1 : ℚ) : ℝ) :=
  gspSimilitude_mapGSp4Pos (Rat.castHom ℝ) (fun hx ↦ Rat.cast_pos.mpr hx) g

theorem gsp4RatToReal_sympInv (g : GSp4Pos ℚ) :
    gsp4RatToReal (sympInv g) = sympInv (gsp4RatToReal g) :=
  Subtype.ext (sympInvMat_map (Rat.castHom ℝ) g.1)

theorem gsp4RatToReal_injective : Function.Injective gsp4RatToReal := by
  intro a b h
  apply Subtype.ext; ext i j
  exact Rat.cast_injective (congrArg (fun M : GSp4Pos ℝ ↦ M.1 i j) h)

theorem gsp4RatToReal_sp4Int (γ : symplecticGroup (Fin 2) ℤ) :
    gsp4RatToReal (sp4IntToGSp4Pos ℚ γ) = sp4IntToGSp4Pos ℝ γ := by
  apply Subtype.ext; ext i j
  simp [gsp4RatToReal_val, sp4IntToGSp4Pos_val]

theorem gamma0SiegelRat_map_eq (N : ℕ) :
    (gamma0SiegelRat N).map gsp4RatToReal = gamma0SiegelSubgroup N := by
  ext g
  constructor
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    exact ⟨γ, hγ, (gsp4RatToReal_sp4Int γ).symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨sp4IntToGSp4Pos ℚ γ, ⟨γ, hγ, rfl⟩, gsp4RatToReal_sp4Int γ⟩

/-- Block criterion for $M^{\mathsf{T}} J M = \mu J$ on $4 \times 4$ matrices over any
commutative ring. -/
theorem symplectic_fromBlocks_iff {R : Type*} [CommRing R]
    (A B C D : Matrix (Fin 2) (Fin 2) R) (μ : R) :
    (Matrix.fromBlocks A B C D)ᵀ * Matrix.J (Fin 2) R * Matrix.fromBlocks A B C D =
        μ • Matrix.J (Fin 2) R ↔
      Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧
        Aᵀ * D - Cᵀ * B = μ • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hL : (Matrix.fromBlocks A B C D)ᵀ * Matrix.J (Fin 2) R * Matrix.fromBlocks A B C D =
      Matrix.fromBlocks (Cᵀ * A - Aᵀ * C) (Cᵀ * B - Aᵀ * D)
        (Dᵀ * A - Bᵀ * C) (Dᵀ * B - Bᵀ * D) := by
    simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
      Matrix.neg_mul, sub_eq_add_neg]
  have hR : μ • Matrix.J (Fin 2) R =
      Matrix.fromBlocks 0 (-(μ • (1 : Matrix (Fin 2) (Fin 2) R))) (μ • 1) 0 := by
    simp [Matrix.J, Matrix.fromBlocks_smul]
  rw [hL, hR, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨h1, h2, _, h4⟩
    refine ⟨(sub_eq_zero.mp h1).symm, (sub_eq_zero.mp h4).symm, ?_⟩
    have h2' := congrArg Neg.neg h2
    simpa [neg_sub] using h2'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨sub_eq_zero.mpr h1.symm, ?_, ?_, sub_eq_zero.mpr h2.symm⟩
    · calc
        Cᵀ * B - Aᵀ * D = -(Aᵀ * D - Cᵀ * B) := by abel
        _ = -(μ • 1) := by rw [h3]
    · have ht := congrArg Matrix.transpose h3
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_smul, Matrix.transpose_one] at ht
      exact ht

/-- Block constructor for elements of $\Gamma_0^{(2)}(N) \le \mathrm{Sp}_4(\mathbb{Z})$. -/
@[expose]
def gamma0FromBlocks (N : ℕ) (A B C D : Matrix (Fin 2) (Fin 2) ℤ)
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (hC : ∀ i j : Fin 2, (N : ℤ) ∣ C i j) : Gamma0Siegel N :=
  ⟨⟨Matrix.fromBlocks A B C D, SymplecticGroup.mem_iff'.mpr (by
    simpa using (symplectic_fromBlocks_iff A B C D 1).mpr ⟨hAC, hBD, by simpa using hAD⟩)⟩,
    fun i j ↦ hC i j⟩

/-- Upper-triangular unipotent element $\begin{pmatrix} I & S \\ 0 & I \end{pmatrix} \in
\Gamma_0^{(2)}(N)$ for symmetric $S \in M_2(\mathbb{Z})$. -/
@[expose]
def gamma0Upper (N : ℕ) (S : Matrix (Fin 2) (Fin 2) ℤ) (hS : Sᵀ = S) : Gamma0Siegel N :=
  gamma0FromBlocks N 1 S 0 1 (by simp) (by simp [hS]) (by simp) (fun _ _ ↦ dvd_zero _)

/-- Lower-triangular unipotent element $\begin{pmatrix} I & 0 \\ N S & I \end{pmatrix} \in
\Gamma_0^{(2)}(N)$ for symmetric $S \in M_2(\mathbb{Z})$. -/
@[expose]
def gamma0Lower (N : ℕ) (S : Matrix (Fin 2) (Fin 2) ℤ) (hS : Sᵀ = S) : Gamma0Siegel N :=
  gamma0FromBlocks N 1 0 ((N : ℤ) • S) 1
    (by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_smul, hS])
    (by simp) (by simp) (fun i j ↦ dvd_mul_right (N : ℤ) (S i j))

/-- Block-diagonal Levi element $\mathrm{diag}(U^{-\mathsf{T}}, U) \in \Gamma_0^{(2)}(N)$ for
$U, V \in M_2(\mathbb{Z})$ satisfying $V^{\mathsf{T}} U = I_2$. -/
@[expose]
def gamma0Levi (N : ℕ) (V U : Matrix (Fin 2) (Fin 2) ℤ) (hVU : Vᵀ * U = 1) : Gamma0Siegel N :=
  gamma0FromBlocks N V 0 0 U (by simp) (by simp) (by simpa using hVU) (fun _ _ ↦ dvd_zero _)

/-- Coordinate-swap matrix $\mathrm{diag}(W', W') \in \Gamma_0^{(2)}(N)$ with
$W' = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$. -/
@[expose]
def gamma0Swap (N : ℕ) : Gamma0Siegel N :=
  gamma0Levi N !![0, -1; 1, 0] !![0, -1; 1, 0] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])

/-- Embedding of $\begin{pmatrix} a & b \\ N c & d \end{pmatrix} \in \Gamma_0(N)$ into the
$(0, 2)$-symplectic factor of $\Gamma_0^{(2)}(N)$. -/
@[expose]
def gamma0Embed0 (N : ℕ) (a b c d : ℤ)
    (hdet : a * d - (N : ℤ) * c * b = 1) : Gamma0Siegel N :=
  gamma0FromBlocks N !![a, 0; 0, 1] !![b, 0; 0, 0] !![(N : ℤ) * c, 0; 0, 0] !![d, 0; 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; linarith)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)

/-- Embedding of $\begin{pmatrix} a & b \\ N c & d \end{pmatrix} \in \Gamma_0(N)$ into the
$(1, 3)$-symplectic factor of $\Gamma_0^{(2)}(N)$. -/
@[expose]
def gamma0Embed1 (N : ℕ) (a b c d : ℤ)
    (hdet : a * d - (N : ℤ) * c * b = 1) : Gamma0Siegel N :=
  gamma0FromBlocks N !![1, 0; 0, a] !![0, 0; 0, b] !![0, 0; 0, (N : ℤ) * c] !![1, 0; 0, d]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; linarith)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)

theorem gamma0FromBlocks_val (N : ℕ) (A B C D : Matrix (Fin 2) (Fin 2) ℤ)
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (hC : ∀ i j : Fin 2, (N : ℤ) ∣ C i j) :
    (gamma0FromBlocks N A B C D hAC hBD hAD hC).1.1 = Matrix.fromBlocks A B C D := rfl

theorem gamma0Upper_val (N : ℕ) (S : Matrix (Fin 2) (Fin 2) ℤ) (hS : Sᵀ = S) :
    (gamma0Upper N S hS).1.1 = Matrix.fromBlocks 1 S 0 1 := rfl

theorem gamma0Lower_val (N : ℕ) (S : Matrix (Fin 2) (Fin 2) ℤ) (hS : Sᵀ = S) :
    (gamma0Lower N S hS).1.1 = Matrix.fromBlocks 1 0 ((N : ℤ) • S) 1 := rfl

theorem gamma0Levi_val (N : ℕ) (V U : Matrix (Fin 2) (Fin 2) ℤ) (hVU : Vᵀ * U = 1) :
    (gamma0Levi N V U hVU).1.1 = Matrix.fromBlocks V 0 0 U := rfl

theorem gamma0Swap_val (N : ℕ) :
    (gamma0Swap N).1.1 = Matrix.fromBlocks !![0, -1; 1, 0] 0 0 !![0, -1; 1, 0] := rfl

theorem gamma0Embed0_val (N : ℕ) (a b c d : ℤ) (hdet : a * d - (N : ℤ) * c * b = 1) :
    (gamma0Embed0 N a b c d hdet).1.1 =
      Matrix.fromBlocks !![a, 0; 0, 1] !![b, 0; 0, 0] !![(N : ℤ) * c, 0; 0, 0] !![d, 0; 0, 1] := rfl

theorem gamma0Embed1_val (N : ℕ) (a b c d : ℤ) (hdet : a * d - (N : ℤ) * c * b = 1) :
    (gamma0Embed1 N a b c d hdet).1.1 =
      Matrix.fromBlocks !![1, 0; 0, a] !![0, 0; 0, b] !![0, 0; 0, (N : ℤ) * c] !![1, 0; 0, d] := rfl

/-- Similitude of any $\mathrm{Sp}_4(\mathbb{Z})$ matrix embedded in $\mathrm{GSp}_4^+(\mathbb{Q})$
equals $1$. -/
theorem gspSimilitude_sp4Int_rat (γ : symplecticGroup (Fin 2) ℤ) :
    gspSimilitude (sp4IntToGSp4Pos ℚ γ).1 = 1 := by
  refine gspSimilitude_eq_of_eq ?_
  rw [one_smul]
  change (γ.1.map (Int.castRingHom ℚ))ᵀ * Matrix.J (Fin 2) ℚ *
    γ.1.map (Int.castRingHom ℚ) = Matrix.J (Fin 2) ℚ
  rw [← Matrix.transpose_map, ← Matrix.map_J (Fin 2) (Int.castRingHom ℚ),
    ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.mp γ.2]

/-- Membership criterion in `gamma0SiegelRat N` from integrality, unit similitude, and lower-left
divisibility by $N$. -/
theorem mem_gamma0SiegelRat_of_intMat {N : ℕ} {g : GSp4Pos ℚ}
    (hsim : gspSimilitude g.1 = 1)
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)
    (hM : g.1 = M.map (Int.castRingHom ℚ))
    (hC : ∀ i j : Fin 2, (N : ℤ) ∣ M.toBlocks₂₁ i j) :
    g ∈ gamma0SiegelRat N := by
  have hsp : Mᵀ * Matrix.J (Fin 2) ℤ * M = Matrix.J (Fin 2) ℤ := by
    have hq : (Mᵀ * Matrix.J (Fin 2) ℤ * M).map (Int.castRingHom ℚ) =
        (Matrix.J (Fin 2) ℤ).map (Int.castRingHom ℚ) := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
        Matrix.map_J (Fin 2) (Int.castRingHom ℚ), ← hM, g.2.2, hsim, one_smul]
    ext i j
    exact Int.cast_injective (congrArg (fun X : Matrix _ _ ℚ ↦ X i j) hq)
  refine ⟨⟨M, SymplecticGroup.mem_iff'.mpr hsp⟩, hC, ?_⟩
  apply Subtype.ext; exact hM.symm

/-- Diagonal positive-similitude symplectic matrix $\mathrm{diag}(d_1, d_2, e_1, e_2) \in
\mathrm{GSp}_4^+(\mathbb{Q})$ with $d_1 e_1 = d_2 e_2$. -/
@[expose]
def heckeDiag (d₁ d₂ e₁ e₂ : ℕ) (hd₁ : 0 < d₁) (_hd₂ : 0 < d₂)
    (he₁ : 0 < e₁) (_he₂ : 0 < e₂) (hsim : d₁ * e₁ = d₂ * e₂) : GSp4Pos ℚ :=
  ⟨Matrix.fromBlocks (Matrix.diagonal ![(d₁ : ℚ), (d₂ : ℚ)]) 0 0
      (Matrix.diagonal ![(e₁ : ℚ), (e₂ : ℚ)]), by
    rw [isGSp4Pos_iff_exists]
    refine ⟨((d₁ * e₁ : ℕ) : ℚ), Nat.cast_pos.mpr (Nat.mul_pos hd₁ he₁), ?_⟩
    rw [symplectic_fromBlocks_iff]
    have hsimQ : (d₁ : ℚ) * (e₁ : ℚ) = (d₂ : ℚ) * (e₂ : ℚ) := by exact_mod_cast hsim
    refine ⟨by simp, by simp, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hsimQ]⟩

theorem heckeDiag_similitude (d₁ d₂ e₁ e₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hsim : d₁ * e₁ = d₂ * e₂) :
    gspSimilitude (heckeDiag d₁ d₂ e₁ e₂ hd₁ hd₂ he₁ he₂ hsim).1 =
      ((d₁ * e₁ : ℕ) : ℚ) := by
  refine gspSimilitude_eq_of_eq ?_
  rw [heckeDiag, symplectic_fromBlocks_iff]
  have hsimQ : (d₁ : ℚ) * (e₁ : ℚ) = (d₂ : ℚ) * (e₂ : ℚ) := by exact_mod_cast hsim
  refine ⟨by simp, by simp, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [hsimQ]

theorem sympInv_heckeDiag (d₁ d₂ e₁ e₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hsim : d₁ * e₁ = d₂ * e₂) :
    sympInv (heckeDiag d₁ d₂ e₁ e₂ hd₁ hd₂ he₁ he₂ hsim) =
      heckeDiag e₁ e₂ d₁ d₂ he₁ he₂ hd₁ hd₂ (by linarith) := by
  apply Subtype.ext
  change sympInvMat (Matrix.fromBlocks _ 0 0 _) = Matrix.fromBlocks _ 0 0 _
  rw [sympInvMat_fromBlocks]
  simp

/-- Standard Hecke generator $T(p) = \mathrm{diag}(1, 1, p, p)$ of similitude $p$. -/
@[expose]
def petDiagT (p : ℕ) (hp : 0 < p) : GSp4Pos ℚ :=
  heckeDiag 1 1 p p one_pos one_pos hp hp rfl

/-- Standard Hecke generator $T_1(p^2) = \mathrm{diag}(1, p, p^2, p)$ of similitude $p^2$. -/
@[expose]
def petDiagT1 (p : ℕ) (hp : 0 < p) : GSp4Pos ℚ :=
  heckeDiag 1 p (p ^ 2) p one_pos hp (pow_pos hp 2) hp (by ring)

/-- Auxiliary similitude-$p^3$ diagonal generator $H_1(p) = \mathrm{diag}(p, p, p^2, p^2)$. -/
@[expose]
def heckeDiagH1 (p : ℕ) (hp : 0 < p) : GSp4Pos ℚ :=
  heckeDiag p p (p ^ 2) (p ^ 2) hp hp (pow_pos hp 2) (pow_pos hp 2) rfl

/-- Auxiliary similitude-$p^3$ diagonal generator $H_2(p) = \mathrm{diag}(1, p, p^3, p^2)$. -/
@[expose]
def heckeDiagH2 (p : ℕ) (hp : 0 < p) : GSp4Pos ℚ :=
  heckeDiag 1 p (p ^ 3) (p ^ 2) one_pos hp (pow_pos hp 3) (pow_pos hp 2) (by ring)

theorem heckeDiag_val (d₁ d₂ e₁ e₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hsim : d₁ * e₁ = d₂ * e₂) :
    (heckeDiag d₁ d₂ e₁ e₂ hd₁ hd₂ he₁ he₂ hsim).1 =
      Matrix.fromBlocks (Matrix.diagonal ![(d₁ : ℚ), (d₂ : ℚ)]) 0 0
        (Matrix.diagonal ![(e₁ : ℚ), (e₂ : ℚ)]) := rfl

theorem heckeDiagT_val (p : ℕ) (hp : 0 < p) :
    (petDiagT p hp).1 =
      Matrix.fromBlocks (Matrix.diagonal ![(1 : ℚ), 1]) 0 0
        (Matrix.diagonal ![(p : ℚ), (p : ℚ)]) := rfl

theorem heckeDiagT1_val (p : ℕ) (hp : 0 < p) :
    (petDiagT1 p hp).1 =
      Matrix.fromBlocks (Matrix.diagonal ![(1 : ℚ), (p : ℚ)]) 0 0
        (Matrix.diagonal ![((p ^ 2 : ℕ) : ℚ), (p : ℚ)]) := rfl

theorem heckeDiagH1_val (p : ℕ) (hp : 0 < p) :
    (heckeDiagH1 p hp).1 =
      Matrix.fromBlocks (Matrix.diagonal ![(p : ℚ), (p : ℚ)]) 0 0
        (Matrix.diagonal ![((p ^ 2 : ℕ) : ℚ), ((p ^ 2 : ℕ) : ℚ)]) := rfl

theorem heckeDiagH2_val (p : ℕ) (hp : 0 < p) :
    (heckeDiagH2 p hp).1 =
      Matrix.fromBlocks (Matrix.diagonal ![(1 : ℚ), (p : ℚ)]) 0 0
        (Matrix.diagonal ![((p ^ 3 : ℕ) : ℚ), ((p ^ 2 : ℕ) : ℚ)]) := rfl

theorem sympInv_heckeDiagT (p : ℕ) (hp : 0 < p) :
    sympInv (petDiagT p hp) = heckeDiag p p 1 1 hp hp one_pos one_pos rfl :=
  sympInv_heckeDiag 1 1 p p one_pos one_pos hp hp rfl

theorem sympInv_heckeDiagT1 (p : ℕ) (hp : 0 < p) :
    sympInv (petDiagT1 p hp) = heckeDiag (p ^ 2) p 1 p (pow_pos hp 2) hp one_pos hp (by ring) :=
  sympInv_heckeDiag 1 p (p ^ 2) p one_pos hp (pow_pos hp 2) hp (by ring)

theorem sympInv_heckeDiagH1 (p : ℕ) (hp : 0 < p) :
    sympInv (heckeDiagH1 p hp) =
      heckeDiag (p ^ 2) (p ^ 2) p p (pow_pos hp 2) (pow_pos hp 2) hp hp rfl :=
  sympInv_heckeDiag p p (p ^ 2) (p ^ 2) hp hp (pow_pos hp 2) (pow_pos hp 2) rfl

theorem sympInv_heckeDiagH2 (p : ℕ) (hp : 0 < p) :
    sympInv (heckeDiagH2 p hp) =
      heckeDiag (p ^ 3) (p ^ 2) 1 p (pow_pos hp 3) (pow_pos hp 2) one_pos hp (by ring) :=
  sympInv_heckeDiag 1 p (p ^ 3) (p ^ 2) one_pos hp (pow_pos hp 3) (pow_pos hp 2) (by ring)

theorem heckeDiagT_similitude (p : ℕ) (hp : 0 < p) :
    gspSimilitude (petDiagT p hp).1 = (p : ℚ) := by
  rw [petDiagT, heckeDiag_similitude]; simp

theorem heckeDiagT1_similitude (p : ℕ) (hp : 0 < p) :
    gspSimilitude (petDiagT1 p hp).1 = (p : ℚ) ^ 2 := by
  rw [petDiagT1, heckeDiag_similitude]; simp [pow_two]

/-- General symplectic-involution closure: for any diagonal $D = \mathrm{diag}(d_1, d_2, e_1, e_2)$
with $d_1 \mid e_1$, $d_2 \mid e_2$, and $\gcd(e_1 e_2, N) = 1$, there exist
$\gamma_1, \gamma_2 \in \Gamma_0^{(2)}(N)$ with $\gamma_1 D \gamma_2 = D^*$. -/
theorem sympInv_mem_doubleCoset_heckeDiag (N d₁ d₂ e₁ e₂ : ℕ) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hsim : d₁ * e₁ = d₂ * e₂)
    (hdvd₁ : d₁ ∣ e₁) (hdvd₂ : d₂ ∣ e₂) (hcop : Nat.Coprime (e₁ * e₂) N) :
    ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiag d₁ d₂ e₁ e₂ hd₁ hd₂ he₁ he₂ hsim *
        sp4IntToGSp4Pos ℚ γ₂.1 =
      sympInv (heckeDiag d₁ d₂ e₁ e₂ hd₁ hd₂ he₁ he₂ hsim) := by
  obtain ⟨q₁, hq₁⟩ := hdvd₁
  obtain ⟨q₂, hq₂⟩ := hdvd₂
  have hcop₁ : Nat.Coprime q₁ N :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_left q₁ d₁)
      (hq₁ ▸ Nat.Coprime.coprime_dvd_left (dvd_mul_right e₁ e₂) hcop)
  have hcop₂ : Nat.Coprime q₂ N :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_left q₂ d₂)
      (hq₂ ▸ Nat.Coprime.coprime_dvd_left (dvd_mul_left e₂ e₁) hcop)
  let x₁ : ℤ := Nat.gcdA q₁ N
  let y₁ : ℤ := -Nat.gcdB q₁ N
  let x₂ : ℤ := Nat.gcdA q₂ N
  let y₂ : ℤ := -Nat.gcdB q₂ N
  have hb₁ : (q₁ : ℤ) * x₁ - (N : ℤ) * y₁ = 1 := by
    have h := Nat.gcd_eq_gcd_ab q₁ N
    rw [hcop₁.gcd_eq_one, Nat.cast_one] at h; dsimp only [x₁, y₁]; linarith
  have hb₂ : (q₂ : ℤ) * x₂ - (N : ℤ) * y₂ = 1 := by
    have h := Nat.gcd_eq_gcd_ab q₂ N
    rw [hcop₂.gcd_eq_one, Nat.cast_one] at h; dsimp only [x₂, y₂]; linarith
  let γ₁ : Gamma0Siegel N := gamma0FromBlocks N
    (Matrix.diagonal ![(q₁ : ℤ), (q₂ : ℤ)]) (Matrix.diagonal ![y₁, y₂])
    (Matrix.diagonal ![(N : ℤ), (N : ℤ)]) (Matrix.diagonal ![x₁, x₂])
    (by simp [Matrix.diagonal_mul_diagonal, mul_comm])
    (by simp [Matrix.diagonal_mul_diagonal, mul_comm])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_mul_diagonal] <;> linarith)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
  let γ₂ : Gamma0Siegel N := gamma0FromBlocks N
    (Matrix.diagonal ![(q₁ : ℤ) * x₁, (q₂ : ℤ) * x₂]) (Matrix.diagonal ![-y₁, -y₂])
    (Matrix.diagonal ![-(N : ℤ), -(N : ℤ)]) (Matrix.diagonal ![1, 1])
    (by simp [Matrix.diagonal_mul_diagonal, mul_comm])
    (by simp [Matrix.diagonal_mul_diagonal, mul_comm])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_mul_diagonal] <;> linarith)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
  refine ⟨γ₁, γ₂, ?_⟩
  rw [sympInv_heckeDiag]
  have hb₁Q : (q₁ : ℚ) * (x₁ : ℚ) - (N : ℚ) * (y₁ : ℚ) = 1 := by
    exact_mod_cast hb₁
  have hb₂Q : (q₂ : ℚ) * (x₂ : ℚ) - (N : ℚ) * (y₂ : ℚ) = 1 := by
    exact_mod_cast hb₂
  have he₁Q : (e₁ : ℚ) = (d₁ : ℚ) * (q₁ : ℚ) := by exact_mod_cast hq₁
  have he₂Q : (e₂ : ℚ) = (d₂ : ℚ) * (q₂ : ℚ) := by exact_mod_cast hq₂
  have hmapD : ∀ f : Fin 2 → ℤ,
      (Matrix.diagonal f).map (Int.castRingHom ℚ) = Matrix.diagonal fun k ↦ (f k : ℚ) := by
    intro f; ext i j; by_cases h : i = j <;> simp [h]
  apply Subtype.ext
  change (Matrix.fromBlocks _ _ _ _).map (Int.castRingHom ℚ) *
      Matrix.fromBlocks _ 0 0 _ *
      (Matrix.fromBlocks _ _ _ _).map (Int.castRingHom ℚ) =
    Matrix.fromBlocks _ 0 0 _
  rw [Matrix.fromBlocks_map, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [hmapD, Matrix.mul_zero, add_zero, zero_add, Matrix.diagonal_mul_diagonal]
  congr 1
  · ext i j; fin_cases i <;> fin_cases j <;> simp [he₁Q, he₂Q]
    · linear_combination (d₁ : ℚ) * (q₁ : ℚ) * hb₁Q
    · linear_combination (d₂ : ℚ) * (q₂ : ℚ) * hb₂Q
  · ext i j; fin_cases i <;> fin_cases j <;> simp [he₁Q, he₂Q] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [he₁Q, he₂Q] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [he₁Q, he₂Q]
    · linear_combination (d₁ : ℚ) * hb₁Q
    · linear_combination (d₂ : ℚ) * hb₂Q

/-- Involution closure for $T(p) = \mathrm{diag}(1, 1, p, p)$ at any prime $p \nmid N$. -/
theorem sympInv_mem_doubleCoset_T (N p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT p hp.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        sympInv (petDiagT p hp.pos) :=
  sympInv_mem_doubleCoset_heckeDiag N 1 1 p p one_pos one_pos hp.pos hp.pos rfl
    (one_dvd p) (one_dvd p) ((hp.coprime_iff_not_dvd.mpr hN).mul_left
      (hp.coprime_iff_not_dvd.mpr hN))

/-- Involution closure for $T_1(p^2) = \mathrm{diag}(1, p, p^2, p)$ at any prime $p \nmid N$. -/
theorem sympInv_mem_doubleCoset_T1 (N p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT1 p hp.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        sympInv (petDiagT1 p hp.pos) :=
  sympInv_mem_doubleCoset_heckeDiag N 1 p (p ^ 2) p one_pos hp.pos (pow_pos hp.pos 2) hp.pos
    (by ring) (one_dvd _) (dvd_refl p)
    (((hp.coprime_iff_not_dvd.mpr hN).pow_left 2).mul_left (hp.coprime_iff_not_dvd.mpr hN))

/-- Involution closure for $H_1(p) = \mathrm{diag}(p, p, p^2, p^2)$ at any prime $p \nmid N$. -/
theorem sympInv_mem_doubleCoset_H1 (N p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH1 p hp.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        sympInv (heckeDiagH1 p hp.pos) :=
  sympInv_mem_doubleCoset_heckeDiag N p p (p ^ 2) (p ^ 2) hp.pos hp.pos
    (pow_pos hp.pos 2) (pow_pos hp.pos 2) rfl ⟨p, by ring⟩ ⟨p, by ring⟩
    (((hp.coprime_iff_not_dvd.mpr hN).pow_left 2).mul_left
      ((hp.coprime_iff_not_dvd.mpr hN).pow_left 2))

/-- Involution closure for $H_2(p) = \mathrm{diag}(1, p, p^3, p^2)$ at any prime $p \nmid N$. -/
theorem sympInv_mem_doubleCoset_H2 (N p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH2 p hp.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        sympInv (heckeDiagH2 p hp.pos) :=
  sympInv_mem_doubleCoset_heckeDiag N 1 p (p ^ 3) (p ^ 2) one_pos hp.pos
    (pow_pos hp.pos 3) (pow_pos hp.pos 2) (by ring) (one_dvd _) ⟨p, by ring⟩
    (((hp.coprime_iff_not_dvd.mpr hN).pow_left 3).mul_left
      ((hp.coprime_iff_not_dvd.mpr hN).pow_left 2))

/-- Stabilizer intersection $\Gamma_g = \Gamma \cap g^{-1} \Gamma g$ in
$\mathrm{GSp}_4^+(\mathbb{R})$. -/
@[expose]
def gammaConjInter (Γ : Subgroup (GSp4Pos ℝ)) (g : GSp4Pos ℝ) : Subgroup (GSp4Pos ℝ) :=
  Γ ⊓ Γ.map (MulAut.conj g⁻¹).toMonoidHom

/-- Rational stabilizer intersection $\Gamma_0^{(2)}(N) \cap g^{-1} \Gamma_0^{(2)}(N) g$ in
$\mathrm{GSp}_4^+(\mathbb{Q})$. -/
@[expose]
def gammaConjInterRat (N : ℕ) (g : GSp4Pos ℚ) : Subgroup (GSp4Pos ℚ) :=
  gamma0SiegelRat N ⊓ (gamma0SiegelRat N).map (MulAut.conj g⁻¹).toMonoidHom

theorem mem_gammaConjInter_iff {Γ : Subgroup (GSp4Pos ℝ)} {g x : GSp4Pos ℝ} :
    x ∈ gammaConjInter Γ g ↔ x ∈ Γ ∧ g * x * g⁻¹ ∈ Γ := by
  have hconj : ∀ y : GSp4Pos ℝ, (MulAut.conj g⁻¹).toMonoidHom y = g⁻¹ * y * g :=
    fun _ ↦ by simp
  simp only [gammaConjInter, Subgroup.mem_inf, Subgroup.mem_map, hconj]
  constructor
  · rintro ⟨hx, y, hy, hyx⟩
    refine ⟨hx, ?_⟩
    have h : g * x * g⁻¹ = y := by rw [← hyx]; group
    rwa [h]
  · rintro ⟨hx, hgx⟩
    exact ⟨hx, g * x * g⁻¹, hgx, by group⟩

theorem mem_gammaConjInterRat_iff {N : ℕ} {g x : GSp4Pos ℚ} :
    x ∈ gammaConjInterRat N g ↔
      x ∈ gamma0SiegelRat N ∧ g * x * g⁻¹ ∈ gamma0SiegelRat N := by
  have hconj : ∀ y : GSp4Pos ℚ, (MulAut.conj g⁻¹).toMonoidHom y = g⁻¹ * y * g :=
    fun _ ↦ by simp
  simp only [gammaConjInterRat, Subgroup.mem_inf, Subgroup.mem_map, hconj]
  constructor
  · rintro ⟨hx, y, hy, hyx⟩
    refine ⟨hx, ?_⟩
    have h : g * x * g⁻¹ = y := by rw [← hyx]; group
    rwa [h]
  · rintro ⟨hx, hgx⟩
    exact ⟨hx, g * x * g⁻¹, hgx, by group⟩

theorem gammaConjInterRat_map_eq (N : ℕ) (g : GSp4Pos ℚ) :
    (gammaConjInterRat N g).map gsp4RatToReal =
      gammaConjInter (gamma0SiegelSubgroup N) (gsp4RatToReal g) := by
  ext x
  rw [Subgroup.mem_map, mem_gammaConjInter_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_gammaConjInterRat_iff] at hy
    refine ⟨gamma0SiegelRat_map_eq N ▸ Subgroup.mem_map_of_mem _ hy.1, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul]
    exact gamma0SiegelRat_map_eq N ▸ Subgroup.mem_map_of_mem _ hy.2
  · rintro ⟨hx, hgx⟩
    rw [← gamma0SiegelRat_map_eq N] at hx hgx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨z, hz, hzeq⟩ := hgx
    refine ⟨y, mem_gammaConjInterRat_iff.mpr ⟨hy, ?_⟩, rfl⟩
    have hgz : g * y * g⁻¹ = z := gsp4RatToReal_injective (by
      simpa [map_mul, map_inv] using hzeq.symm)
    rwa [hgz]

/-- Exact finite index of $\Gamma_0^{(2)}(N) \cap g^{-1} \Gamma_0^{(2)}(N) g$ in
$\Gamma_0^{(2)}(N)$ for every level $N \ge 1$ and every $g \in \mathrm{GSp}_4^+(\mathbb{Q})$. -/
theorem finite_quotient_gammaConjInterRat (N : ℕ) (hN : 0 < N) (g : GSp4Pos ℚ) :
    Finite (gamma0SiegelRat N ⧸
      (gammaConjInterRat N g).subgroupOf (gamma0SiegelRat N)) := by
  let c : ℕ := ∏ i : Fin 2 ⊕ Fin 2, ∏ j : Fin 2 ⊕ Fin 2, (g.1 i j).den
  have hc : 0 < c := Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Rat.den_pos _
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hint : ∀ i j, ∃ z : ℤ, (c : ℚ) * g.1 i j = (z : ℚ) := fun i j ↦ by
    have hdvd : (g.1 i j).den ∣ c :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j' ↦ (g.1 i j').den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun i' ↦ ∏ j', (g.1 i' j').den) (Finset.mem_univ i))
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(g.1 i j).num * (k : ℤ), ?_⟩
    have hrat := Rat.mul_den_eq_num (g.1 i j)
    have hck : (c : ℚ) = ((g.1 i j).den : ℚ) * (k : ℚ) := by exact_mod_cast hk
    rw [hck, mul_assoc, mul_comm (k : ℚ), ← mul_assoc, mul_comm ((g.1 i j).den : ℚ), hrat]
    push_cast; ring
  choose MZ' hMZ using hint
  let MZ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ := Matrix.of MZ'
  have hM : (c : ℚ) • g.1 = MZ.map (Int.castRingHom ℚ) := by
    ext i j; simpa [MZ, Matrix.smul_apply] using hMZ i j
  have hm_int : ∃ m : ℕ, 0 < m ∧ ((c : ℚ) ^ 2 * gspSimilitude g.1) = (m : ℚ) := by
    have hmap : (MZᵀ * Matrix.J (Fin 2) ℤ * MZ).map (Int.castRingHom ℚ) =
        ((c : ℚ) ^ 2 * gspSimilitude g.1) • Matrix.J (Fin 2) ℚ := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
        Matrix.map_J (Fin 2) (Int.castRingHom ℚ), ← hM]
      simp [Matrix.transpose_smul, smul_smul, g.2.2, pow_two, mul_assoc]
    have hval : (((MZᵀ * Matrix.J (Fin 2) ℤ * MZ) (Sum.inr 0) (Sum.inl 0) : ℤ) : ℚ) =
        (c : ℚ) ^ 2 * gspSimilitude g.1 := by
      have h0 := congrArg (fun X : Matrix _ _ ℚ ↦ X (Sum.inr 0) (Sum.inl 0)) hmap
      simpa [Matrix.J] using h0
    have hposQ : (0 : ℚ) < (c : ℚ) ^ 2 * gspSimilitude g.1 :=
      mul_pos (pow_pos (Nat.cast_pos.mpr hc) 2) g.2.1
    have hposZ : (0 : ℤ) < (MZᵀ * Matrix.J (Fin 2) ℤ * MZ) (Sum.inr 0) (Sum.inl 0) := by
      exact_mod_cast hval.symm ▸ hposQ
    let vZ := (MZᵀ * Matrix.J (Fin 2) ℤ * MZ) (Sum.inr 0) (Sum.inl 0)
    have hvZ : (vZ.toNat : ℤ) = vZ := Int.toNat_of_nonneg hposZ.le
    refine ⟨vZ.toNat, by omega, ?_⟩
    rw [← hval]
    exact_mod_cast hvZ.symm
  obtain ⟨m, hm, hmQ⟩ := hm_int
  let K : ℕ := N * m
  have hK : 0 < K := Nat.mul_pos hN hm
  have hZint : ∀ γ : gamma0SiegelRat N, ∃ Z : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ,
      γ.1.1 = Z.map (Int.castRingHom ℚ) := fun γ ↦ by
    obtain ⟨u, _, hu⟩ := γ.2
    exact ⟨u.1, by rw [← hu]; rfl⟩
  choose Zof hZof using hZint
  let red : gamma0SiegelRat N → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod K) :=
    fun γ ↦ (Zof γ).map (Int.castRingHom (ZMod K))
  have hred_eq : ∀ γ₁ γ₂ : gamma0SiegelRat N, red γ₁ = red γ₂ →
      QuotientGroup.mk (s := (gammaConjInterRat N g).subgroupOf (gamma0SiegelRat N)) γ₁ =
        QuotientGroup.mk γ₂ := by
    intro γ₁ γ₂ hred
    rw [QuotientGroup.eq]
    change (γ₁⁻¹ * γ₂).1 ∈ gammaConjInterRat N g
    rw [mem_gammaConjInterRat_iff]
    refine ⟨(γ₁⁻¹ * γ₂).2, ?_⟩
    obtain ⟨u₁, _, heq₁⟩ := γ₁.2
    obtain ⟨u₂, _, heq₂⟩ := γ₂.2
    have hZ₁ : Zof γ₁ = u₁.1 := by
      ext i j; apply Int.cast_injective (α := ℚ)
      have h1 := congrArg (fun X : Matrix _ _ ℚ ↦ X i j) (hZof γ₁)
      have h2 := congrArg (fun X : Matrix _ _ ℚ ↦ X i j) (congrArg Subtype.val heq₁)
      exact h1.symm.trans h2.symm
    have hZ₂ : Zof γ₂ = u₂.1 := by
      ext i j; apply Int.cast_injective (α := ℚ)
      have h1 := congrArg (fun X : Matrix _ _ ℚ ↦ X i j) (hZof γ₂)
      have h2 := congrArg (fun X : Matrix _ _ ℚ ↦ X i j) (congrArg Subtype.val heq₂)
      exact h1.symm.trans h2.symm
    let δZ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
      (u₁⁻¹ * u₂ : symplecticGroup (Fin 2) ℤ).1
    have hδsp : sp4IntToGSp4Pos ℚ (u₁⁻¹ * u₂) = (γ₁⁻¹ * γ₂).1 := by
      rw [map_mul, map_inv, heq₁, heq₂]; rfl
    have hδeq : (γ₁⁻¹ * γ₂).1.1 = δZ.map (Int.castRingHom ℚ) := by
      rw [← hδsp]; rfl
    have hδmod : δZ.map (Int.castRingHom (ZMod K)) = 1 := by
      have h12 : u₁.1.map (Int.castRingHom (ZMod K)) = u₂.1.map (Int.castRingHom (ZMod K)) := by
        simpa [red, hZ₁, hZ₂] using hred
      have hmul :
          ((u₁⁻¹ : symplecticGroup (Fin 2) ℤ).1 * u₁.1).map
            (Int.castRingHom (ZMod K)) = 1 := by
        have hinv : (u₁⁻¹ : symplecticGroup (Fin 2) ℤ).1 * u₁.1 = 1 :=
          congrArg Subtype.val (inv_mul_cancel u₁)
        rw [hinv]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
      change
        ((u₁⁻¹ : symplecticGroup (Fin 2) ℤ).1 * u₂.1).map (Int.castRingHom (ZMod K)) = 1
      rw [Matrix.map_mul, ← h12, ← Matrix.map_mul]
      exact hmul
    have hXex :
        ∀ i j, ∃ x : ℤ, δZ i j - (1 : Matrix _ _ ℤ) i j = (K : ℤ) * x := fun i j ↦ by
      have hij := congrArg (fun X : Matrix _ _ (ZMod K) ↦ X i j) hδmod
      have hsub : ((δZ i j - (1 : Matrix _ _ ℤ) i j : ℤ) : ZMod K) = 0 := by
        rw [Int.cast_sub]
        have h1 : ((δZ i j : ℤ) : ZMod K) = (1 : Matrix _ _ (ZMod K)) i j := hij
        rw [h1]; by_cases h : i = j <;> simp [Matrix.one_apply, h]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).mp hsub
    choose XZ' hXZ using hXex
    let XZ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ := Matrix.of XZ'
    have hδX : δZ = 1 + (K : ℤ) • XZ := by
      ext i j; simp [XZ, sub_eq_iff_eq_add.mp (hXZ i j), add_comm]
    let WZ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
      1 + (N : ℤ) • (MZ * XZ * sympInvMat MZ)
    have hsim1 : gspSimilitude (g * (γ₁⁻¹ * γ₂).1 * g⁻¹).1 = 1 := by
      have hγsim : gspSimilitude (γ₁⁻¹ * γ₂).1.1 = 1 := by
        rw [← hδsp]; exact gspSimilitude_sp4Int_rat (u₁⁻¹ * u₂)
      rw [gspSimilitude_mul, gspSimilitude_mul, hγsim, mul_one]
      have hg1 : gspSimilitude (g * g⁻¹).1 = 1 := by rw [mul_inv_cancel]; exact gspSimilitude_one
      rwa [gspSimilitude_mul] at hg1
    refine mem_gamma0SiegelRat_of_intMat hsim1 WZ ?_ ?_
    · have hg_eq : g.1 = (c : ℚ)⁻¹ • MZ.map (Int.castRingHom ℚ) := by
        rw [← hM, smul_smul, inv_mul_cancel₀ hcQ, one_smul]
      have hgi_eq :
          g⁻¹.1 = ((c : ℚ) * (m : ℚ)⁻¹) • (sympInvMat MZ).map (Int.castRingHom ℚ) :=
        by
        have hsi : (sympInvMat MZ).map (Int.castRingHom ℚ) = (c : ℚ) • sympInvMat g.1 := by
          rw [sympInvMat_map (Int.castRingHom ℚ) MZ, ← hM, sympInvMat_smul]
        rw [gsp4Pos_inv_val, hsi, smul_smul]
        congr 1
        have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        have hμ0 : gspSimilitude g.1 ≠ 0 := g.2.1.ne'
        field_simp [hm0, hμ0]
        linarith [hmQ]
      have hδQ : (γ₁⁻¹ * γ₂).1.1 = 1 + ((K : ℚ) • XZ.map (Int.castRingHom ℚ)) := by
        rw [hδeq, hδX]
        ext i j
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      have hgg : g.1 * g⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
      have hcoeff : (K : ℚ) * ((c : ℚ)⁻¹ * ((c : ℚ) * (m : ℚ)⁻¹)) = (N : ℚ) := by
        have hKQ : (K : ℚ) = (N : ℚ) * (m : ℚ) := by exact_mod_cast rfl
        have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        rw [hKQ]; field_simp [hcQ, hm0]
      calc
        (g * (γ₁⁻¹ * γ₂).1 * g⁻¹).1 = g.1 * (γ₁⁻¹ * γ₂).1.1 * g⁻¹.1 := rfl
        _ = g.1 * (1 + (K : ℚ) • XZ.map (Int.castRingHom ℚ)) * g⁻¹.1 := by rw [hδQ]
        _ = g.1 * g⁻¹.1 + (K : ℚ) • (g.1 * XZ.map (Int.castRingHom ℚ) * g⁻¹.1) := by
              rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
        _ = 1 + ((K : ℚ) * ((c : ℚ)⁻¹ * ((c : ℚ) * (m : ℚ)⁻¹))) •
              (MZ.map (Int.castRingHom ℚ) * XZ.map (Int.castRingHom ℚ) *
                (sympInvMat MZ).map (Int.castRingHom ℚ)) := by
              rw [hgg, hg_eq, hgi_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
                smul_smul, smul_smul]
              congr 2; ring
        _ = WZ.map (Int.castRingHom ℚ) := by
              rw [hcoeff, ← Matrix.map_mul, ← Matrix.map_mul]
              ext i j
              simp only [WZ, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
                Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_natCast]
              by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · intro i j
      change (N : ℤ) ∣ (1 + (N : ℤ) • (MZ * XZ * sympInvMat MZ)) (Sum.inr i) (Sum.inl j)
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        reduceCtorEq, ↓reduceIte, zero_add, dvd_mul_right]
  have _ : NeZero K := ⟨hK.ne'⟩
  let Q := gamma0SiegelRat N ⧸ (gammaConjInterRat N g).subgroupOf (gamma0SiegelRat N)
  have hinj : Function.Injective (fun q : Q ↦ red (Quotient.out q)) := by
    intro q₁ q₂ h
    have hmk := hred_eq (Quotient.out q₁) (Quotient.out q₂) h
    simpa [Quotient.out_eq] using hmk
  exact Finite.of_injective _ hinj

/-- Finite index of `gammaConjInter (gamma0SiegelSubgroup N) (gsp4RatToReal g)` in
`gamma0SiegelSubgroup N` for every level $N \ge 1$ and $g \in \mathrm{GSp}_4^+(\mathbb{Q})$. -/
theorem finite_quotient_gammaConjInter (N : ℕ) (hN : 0 < N) (g : GSp4Pos ℚ) :
    Finite (gamma0SiegelSubgroup N ⧸
      (gammaConjInter (gamma0SiegelSubgroup N) (gsp4RatToReal g)).subgroupOf
        (gamma0SiegelSubgroup N)) := by
  have _ := finite_quotient_gammaConjInterRat N hN g
  let eG : gamma0SiegelRat N ≃* gamma0SiegelSubgroup N :=
    (MulEquiv.ofBijective
      (gsp4RatToReal.subgroupMap (gamma0SiegelRat N))
      ⟨fun a b h ↦ Subtype.ext (gsp4RatToReal_injective (congrArg Subtype.val h)),
        fun y ↦ by
          obtain ⟨x, hx, hxy⟩ := y.2
          exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩).trans
      (MulEquiv.subgroupCongr (gamma0SiegelRat_map_eq N))
  let HR := (gammaConjInterRat N g).subgroupOf (gamma0SiegelRat N)
  let HS := (gammaConjInter (gamma0SiegelSubgroup N) (gsp4RatToReal g)).subgroupOf
    (gamma0SiegelSubgroup N)
  have hmem_iff : ∀ x : gamma0SiegelRat N, x ∈ HR ↔ eG x ∈ HS := fun x ↦ by
    simp only [HR, HS, Subgroup.mem_subgroupOf, mem_gammaConjInterRat_iff, mem_gammaConjInter_iff]
    constructor
    · rintro ⟨_, hgx⟩
      refine ⟨(eG x).2, ?_⟩
      change gsp4RatToReal g * gsp4RatToReal x.1 * (gsp4RatToReal g)⁻¹ ∈ gamma0SiegelSubgroup N
      rw [← map_inv, ← map_mul, ← map_mul]
      exact gamma0SiegelRat_map_eq N ▸ Subgroup.mem_map_of_mem _ hgx
    · rintro ⟨_, hgx⟩
      refine ⟨x.2, ?_⟩
      have h1 : gsp4RatToReal (g * x.1 * g⁻¹) ∈ (gamma0SiegelRat N).map gsp4RatToReal := by
        rw [gamma0SiegelRat_map_eq N, map_mul, map_mul, map_inv]; exact hgx
      obtain ⟨z, hz, hzeq⟩ := h1
      rwa [gsp4RatToReal_injective hzeq.symm]
  let f : (gamma0SiegelRat N ⧸ HR) → (gamma0SiegelSubgroup N ⧸ HS) :=
    Quotient.lift (fun x ↦ QuotientGroup.mk (s := HS) (eG x)) fun a b hab ↦ by
      change (QuotientGroup.leftRel HR) a b at hab
      rw [QuotientGroup.leftRel_apply] at hab
      rw [QuotientGroup.eq, ← map_inv, ← map_mul]
      exact (hmem_iff (a⁻¹ * b)).mp hab
  have hsurj : Function.Surjective f := fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H y => exact ⟨QuotientGroup.mk (eG.symm y), by simp [f]⟩
  exact Finite.of_surjective f hsurj

/-- Degree $\deg T(g) = [\Gamma_0^{(2)}(N) : \Gamma_0^{(2)}(N) \cap g^{-1} \Gamma_0^{(2)}(N) g]$
of a rational double coset. -/
@[expose]
def heckeDegree (N : ℕ) (g : GSp4Pos ℚ) : ℕ :=
  Nat.card (gamma0SiegelRat N ⧸ (gammaConjInterRat N g).subgroupOf (gamma0SiegelRat N))

theorem heckeDegree_eq_natCard (N : ℕ) (g : GSp4Pos ℚ) :
    heckeDegree N g =
      Nat.card (gamma0SiegelRat N ⧸ (gammaConjInterRat N g).subgroupOf (gamma0SiegelRat N)) := rfl

/-- Equivalence between right cosets $\Gamma_g \backslash \Gamma$ (indexed via
$\Gamma \⧸ \Gamma_g$) and explicit right-coset representatives of $\Gamma g \Gamma$. -/
theorem heckeDegree_eq_card_of_reps {N : ℕ} {g : GSp4Pos ℚ} {ι : Type} [Fintype ι]
    (reps : ι → GSp4Pos ℚ)
    (hmem : ∀ i, ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * g * sp4IntToGSp4Pos ℚ γ₂.1 = reps i)
    (hdisj : ∀ i j, reps i * (reps j)⁻¹ ∈ gamma0SiegelRat N → i = j)
    (hexh : ∀ γ ∈ gamma0SiegelRat N, ∃ i, g * γ * (reps i)⁻¹ ∈ gamma0SiegelRat N) :
    heckeDegree N g = Fintype.card ι := by
  let H := (gammaConjInterRat N g).subgroupOf (gamma0SiegelRat N)
  choose γ₁ γ₂ hfac using hmem
  let toQ : ι → (gamma0SiegelRat N ⧸ H) := fun i ↦
    QuotientGroup.mk ⟨(sp4IntToGSp4Pos ℚ (γ₂ i).1)⁻¹,
      (gamma0SiegelRat N).inv_mem ⟨(γ₂ i).1, (γ₂ i).2, rfl⟩⟩
  have hbij : Function.Bijective toQ := by
    constructor
    · intro i j hij
      rw [QuotientGroup.eq] at hij
      have hgi :
          g * (sp4IntToGSp4Pos ℚ (γ₂ i).1 * (sp4IntToGSp4Pos ℚ (γ₂ j).1)⁻¹) *
            g⁻¹ ∈ gamma0SiegelRat N := by
        have h := (mem_gammaConjInterRat_iff.mp hij).2
        simpa [mul_assoc] using h
      refine hdisj i j ?_
      rw [← hfac i, ← hfac j]
      have hrew : sp4IntToGSp4Pos ℚ (γ₁ i).1 * g * sp4IntToGSp4Pos ℚ (γ₂ i).1 *
          (sp4IntToGSp4Pos ℚ (γ₁ j).1 * g * sp4IntToGSp4Pos ℚ (γ₂ j).1)⁻¹ =
          sp4IntToGSp4Pos ℚ (γ₁ i).1 *
            (g * (sp4IntToGSp4Pos ℚ (γ₂ i).1 * (sp4IntToGSp4Pos ℚ (γ₂ j).1)⁻¹) *
              g⁻¹) *
            (sp4IntToGSp4Pos ℚ (γ₁ j).1)⁻¹ := by group
      rw [hrew]
      exact (gamma0SiegelRat N).mul_mem
        ((gamma0SiegelRat N).mul_mem ⟨(γ₁ i).1, (γ₁ i).2, rfl⟩ hgi)
        ((gamma0SiegelRat N).inv_mem ⟨(γ₁ j).1, (γ₁ j).2, rfl⟩)
    · intro q
      induction q using QuotientGroup.induction_on with
      | H a =>
        obtain ⟨i, hi⟩ := hexh a.1⁻¹ ((gamma0SiegelRat N).inv_mem a.2)
        refine ⟨i, ?_⟩
        rw [QuotientGroup.eq]
        simp only [H, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
        rw [mem_gammaConjInterRat_iff]
        refine ⟨(gamma0SiegelRat N).mul_mem ⟨(γ₂ i).1, (γ₂ i).2, rfl⟩ a.2, ?_⟩
        have hrew : g * (sp4IntToGSp4Pos ℚ (γ₂ i).1 * a.1) * g⁻¹ =
            (sp4IntToGSp4Pos ℚ (γ₁ i).1)⁻¹ * (g * a.1⁻¹ * (reps i)⁻¹)⁻¹ := by
          rw [← hfac i]; group
        rw [hrew]
        exact (gamma0SiegelRat N).mul_mem
          ((gamma0SiegelRat N).inv_mem ⟨(γ₁ i).1, (γ₁ i).2, rfl⟩)
          ((gamma0SiegelRat N).inv_mem hi)
  rw [heckeDegree, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.ofBijective toQ hbij)).symm

/-- Helper constructor for upper-triangular elements of $\mathrm{GSp}_4^+(\mathbb{Q})$. -/
@[expose]
def upperTriGSp4 (A B D : Matrix (Fin 2) (Fin 2) ℚ) (μ : ℚ) (hμ : 0 < μ)
    (hAD : Aᵀ * D = μ • 1) (hBD : Bᵀ * D = Dᵀ * B) : GSp4Pos ℚ :=
  ⟨Matrix.fromBlocks A B 0 D, (isGSp4Pos_iff_exists _).mpr
    ⟨μ, hμ, (symplectic_fromBlocks_iff A B 0 D μ).mpr
      ⟨by simp, hBD, by simpa using hAD⟩⟩⟩

theorem upperTriGSp4_val (A B D : Matrix (Fin 2) (Fin 2) ℚ) (μ : ℚ) (hμ : 0 < μ)
    (hAD : Aᵀ * D = μ • 1) (hBD : Bᵀ * D = Dᵀ * B) :
    (upperTriGSp4 A B D μ hμ hAD hBD).1 = Matrix.fromBlocks A B 0 D := rfl

/-- Divisibility criterion for rational quotients `(z : ℚ) / (p : ℚ)` to be integers. -/
theorem rat_div_nat_int_iff {p : ℕ} (hp : 0 < p) (z : ℤ) :
    (∃ k : ℤ, (z : ℚ) / (p : ℚ) = (k : ℚ)) ↔ (p : ℤ) ∣ z := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hq : (z : ℚ) = (p : ℚ) * (k : ℚ) := by rw [← hk]; field_simp [hpQ]
    exact_mod_cast hq
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast; field_simp [hpQ]

/-- Equality of `Fin p` residues whose integer difference is divisible by $p$. -/
theorem fin_eq_of_dvd_sub {p : ℕ} {a b : Fin p} (h : (p : ℤ) ∣ (a.1 : ℤ) - (b.1 : ℤ)) :
    a = b := by
  apply Fin.ext
  have ha : (a.1 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr a.2
  have hb : (b.1 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr b.2
  obtain ⟨k, hk⟩ := h
  have hk0 : k = 0 := by nlinarith
  subst hk0; omega

end RationalHecke

/-! ### 2. Explicit Right-Coset Decomposition of $T(p)$ (Degree $1 + p + p^2 + p^3$) -/

section HeckeTCosets

/-- Index type for the $1 + p + p^2 + p^3$ right cosets of $T(p)$. -/
inductive TpCosetIndex (p : ℕ) : Type
  | m1 : TpCosetIndex p
  | m2 (b : Fin p) : TpCosetIndex p
  | m3 (a b : Fin p) : TpCosetIndex p
  | m4 (b₀ b₁ b₂ : Fin p) : TpCosetIndex p
  deriving DecidableEq

/-- Canonical equivalence of `TpCosetIndex p` with a finite sum of `Fin p` powers. -/
@[expose]
def tpCosetIndexEquiv (p : ℕ) :
    TpCosetIndex p ≃ Unit ⊕ Fin p ⊕ (Fin p × Fin p) ⊕ (Fin p × Fin p × Fin p) where
  toFun
    | .m1 => Sum.inl ()
    | .m2 b => Sum.inr (Sum.inl b)
    | .m3 a b => Sum.inr (Sum.inr (Sum.inl (a, b)))
    | .m4 b₀ b₁ b₂ => Sum.inr (Sum.inr (Sum.inr (b₀, b₁, b₂)))
  invFun
    | Sum.inl () => .m1
    | Sum.inr (Sum.inl b) => .m2 b
    | Sum.inr (Sum.inr (Sum.inl (a, b))) => .m3 a b
    | Sum.inr (Sum.inr (Sum.inr (b₀, b₁, b₂))) => .m4 b₀ b₁ b₂
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | b | ⟨a, b⟩ | ⟨b₀, b₁, b₂⟩ <;> rfl

instance instFintypeTpCosetIndex (p : ℕ) : Fintype (TpCosetIndex p) :=
  Fintype.ofEquiv _ (tpCosetIndexEquiv p).symm

theorem card_tpCosetIndex (p : ℕ) :
    Fintype.card (TpCosetIndex p) = 1 + p + p ^ 2 + p ^ 3 := by
  rw [Fintype.card_congr (tpCosetIndexEquiv p)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Explicit upper-triangular right-coset representatives for $T(p)$ of similitude $p$. -/
@[expose]
def tpCosetRep (p : ℕ) (hp : 0 < p) : TpCosetIndex p → GSp4Pos ℚ
  | .m1 =>
      upperTriGSp4 !![(p : ℚ), 0; 0, (p : ℚ)] 0 !![1, 0; 0, 1] (p : ℚ) (Nat.cast_pos.mpr hp)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]) (by simp)
  | .m2 b =>
      upperTriGSp4 !![1, 0; 0, (p : ℚ)] !![(b.1 : ℚ), 0; 0, 0] !![(p : ℚ), 0; 0, 1] (p : ℚ)
        (Nat.cast_pos.mpr hp)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm])
  | .m3 a b =>
      upperTriGSp4 !![(p : ℚ), 0; -(a.1 : ℚ), 1] !![0, 0; 0, (b.1 : ℚ)]
        !![1, (a.1 : ℚ); 0, (p : ℚ)] (p : ℚ) (Nat.cast_pos.mpr hp)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; ring)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm])
  | .m4 b₀ b₁ b₂ =>
      upperTriGSp4 !![1, 0; 0, 1] !![(b₀.1 : ℚ), (b₁.1 : ℚ); (b₁.1 : ℚ), (b₂.1 : ℚ)]
        !![(p : ℚ), 0; 0, (p : ℚ)] (p : ℚ) (Nat.cast_pos.mpr hp)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm])

theorem tpCosetRep_similitude (p : ℕ) (hp : 0 < p) (i : TpCosetIndex p) :
    gspSimilitude (tpCosetRep p hp i).1 = (p : ℚ) := by
  cases i <;> refine gspSimilitude_eq_of_eq ?_
  · rw [tpCosetRep, upperTriGSp4, symplectic_fromBlocks_iff]
    exact ⟨by simp, by simp,
      by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply]⟩
  · rw [tpCosetRep, upperTriGSp4, symplectic_fromBlocks_iff]
    exact ⟨by simp, by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, mul_comm],
      by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply]⟩
  · rw [tpCosetRep, upperTriGSp4, symplectic_fromBlocks_iff]
    exact ⟨by simp, by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, mul_comm],
      by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply]; ring⟩
  · rw [tpCosetRep, upperTriGSp4, symplectic_fromBlocks_iff]
    exact ⟨by simp, by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, mul_comm],
      by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply]⟩

theorem tpCosetRep_m1_val (p : ℕ) (hp : 0 < p) :
    (tpCosetRep p hp .m1).1 =
      Matrix.fromBlocks !![(p : ℚ), 0; 0, (p : ℚ)] 0 0 !![1, 0; 0, 1] := rfl

theorem tpCosetRep_m2_val (p : ℕ) (hp : 0 < p) (b : Fin p) :
    (tpCosetRep p hp (.m2 b)).1 =
      Matrix.fromBlocks !![1, 0; 0, (p : ℚ)] !![(b.1 : ℚ), 0; 0, 0] 0
        !![(p : ℚ), 0; 0, 1] := rfl

theorem tpCosetRep_m3_val (p : ℕ) (hp : 0 < p) (a b : Fin p) :
    (tpCosetRep p hp (.m3 a b)).1 =
      Matrix.fromBlocks !![(p : ℚ), 0; -(a.1 : ℚ), 1] !![0, 0; 0, (b.1 : ℚ)] 0
        !![1, (a.1 : ℚ); 0, (p : ℚ)] := rfl

theorem tpCosetRep_m4_val (p : ℕ) (hp : 0 < p) (b₀ b₁ b₂ : Fin p) :
    (tpCosetRep p hp (.m4 b₀ b₁ b₂)).1 =
      Matrix.fromBlocks !![1, 0; 0, 1] !![(b₀.1 : ℚ), (b₁.1 : ℚ); (b₁.1 : ℚ), (b₂.1 : ℚ)] 0
        !![(p : ℚ), 0; 0, (p : ℚ)] := rfl

private lemma fromBlocks_triple_diag_eq
    {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℤ}
    {M₁ M₄ R₁ R₄ : Matrix (Fin 2) (Fin 2) ℚ}
    (h11 : A₁.map (Int.castRingHom ℚ) * M₁ * A₂.map (Int.castRingHom ℚ) +
        B₁.map (Int.castRingHom ℚ) * M₄ * C₂.map (Int.castRingHom ℚ) = R₁)
    (h12 : A₁.map (Int.castRingHom ℚ) * M₁ * B₂.map (Int.castRingHom ℚ) +
        B₁.map (Int.castRingHom ℚ) * M₄ * D₂.map (Int.castRingHom ℚ) = 0)
    (h21 : C₁.map (Int.castRingHom ℚ) * M₁ * A₂.map (Int.castRingHom ℚ) +
        D₁.map (Int.castRingHom ℚ) * M₄ * C₂.map (Int.castRingHom ℚ) = 0)
    (h22 : C₁.map (Int.castRingHom ℚ) * M₁ * B₂.map (Int.castRingHom ℚ) +
        D₁.map (Int.castRingHom ℚ) * M₄ * D₂.map (Int.castRingHom ℚ) = R₄) :
    (Matrix.fromBlocks A₁ B₁ C₁ D₁).map (Int.castRingHom ℚ) *
        Matrix.fromBlocks M₁ 0 0 M₄ *
        (Matrix.fromBlocks A₂ B₂ C₂ D₂).map (Int.castRingHom ℚ) =
      Matrix.fromBlocks R₁ 0 0 R₄ := by
  rw [Matrix.fromBlocks_map, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  congr 1

private lemma tpCosetRep_m2_mid (N p : ℕ) (hp : 0 < p) (x y : ℤ)
    (hb : (p : ℤ) * x - (N : ℤ) * y = 1) :
    sp4IntToGSp4Pos ℚ (gamma0Embed1 N (p : ℤ) y 1 x (by linarith)).1 * petDiagT p hp *
      sp4IntToGSp4Pos ℚ (gamma0Embed1 N ((p : ℤ) * x) (-y) (-1) 1 (by linarith)).1 =
      heckeDiag 1 p p 1 one_pos hp hp one_pos (by ring) := by
  have hbQ : (p : ℚ) * (x : ℚ) - (N : ℚ) * (y : ℚ) = 1 := by exact_mod_cast hb
  refine Subtype.ext (fromBlocks_triple_diag_eq ?_ ?_ ?_ ?_)
  · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (p : ℚ) * hbQ
  · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hbQ

private lemma tpCosetRep_m3_mid (N p : ℕ) (hp : 0 < p) (x y : ℤ)
    (hb : (p : ℤ) * x - (N : ℤ) * y = 1) :
    sp4IntToGSp4Pos ℚ (gamma0Embed0 N (p : ℤ) y 1 x (by linarith)).1 * petDiagT p hp *
      sp4IntToGSp4Pos ℚ (gamma0Embed0 N ((p : ℤ) * x) (-y) (-1) 1 (by linarith)).1 =
      heckeDiag p 1 1 p hp one_pos one_pos hp (by ring) := by
  have hbQ : (p : ℚ) * (x : ℚ) - (N : ℚ) * (y : ℚ) = 1 := by exact_mod_cast hb
  refine Subtype.ext (fromBlocks_triple_diag_eq ?_ ?_ ?_ ?_)
  · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (p : ℚ) * hbQ
  · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hbQ

/-- Every `tpCosetRep` lies in $\Gamma_0^{(2)}(N) \cdot \mathrm{diag}(1,1,p,p) \cdot
\Gamma_0^{(2)}(N)$ for every prime $p \nmid N$. -/
theorem tpCosetRep_mem_doubleCoset (N p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N)
    (i : TpCosetIndex p) :
    ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT p hp.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        tpCosetRep p hp.pos i := by
  have hcop : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr hN
  let x : ℤ := Nat.gcdA p N
  let y : ℤ := -Nat.gcdB p N
  have hb : (p : ℤ) * x - (N : ℤ) * y = 1 := by
    have h := Nat.gcd_eq_gcd_ab p N
    rw [hcop.gcd_eq_one, Nat.cast_one] at h; dsimp only [x, y]; linarith
  cases i with
  | m1 =>
    obtain ⟨γ₁, γ₂, h⟩ := sympInv_mem_doubleCoset_T N p hp hN
    refine ⟨γ₁, γ₂, h.trans ?_⟩
    rw [petDiagT, sympInv_heckeDiag]
    apply Subtype.ext
    change Matrix.fromBlocks _ 0 0 _ = Matrix.fromBlocks _ 0 0 _
    congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;> simp)
  | m2 b =>
    let g₁ := gamma0Embed1 N (p : ℤ) y 1 x (by linarith)
    let g₂ := gamma0Embed1 N ((p : ℤ) * x) (-y) (-1) 1 (by linarith)
    let u := gamma0Upper N !![(b.1 : ℤ), 0; 0, 0]
      (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
    refine ⟨g₁, g₂ * u, ?_⟩
    have hmid := tpCosetRep_m2_mid N p hp.pos x y hb
    have hmul :
        sp4IntToGSp4Pos ℚ g₁.1 * petDiagT p hp.pos * sp4IntToGSp4Pos ℚ (g₂ * u).1 =
        heckeDiag 1 p p 1 one_pos hp.pos hp.pos one_pos (by ring) * sp4IntToGSp4Pos ℚ u.1 := by
      simp only [Subgroup.coe_mul, map_mul, ← mul_assoc]
      dsimp only [g₁, g₂]; rw [hmid]
    rw [hmul]
    apply Subtype.ext
    change Matrix.fromBlocks _ 0 0 _ * (Matrix.fromBlocks _ _ _ _).map (Int.castRingHom ℚ) =
      Matrix.fromBlocks _ _ 0 _
    rw [Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  | m3 a b =>
    let g₁ := gamma0Embed0 N (p : ℤ) y 1 x (by linarith)
    let g₂ := gamma0Embed0 N ((p : ℤ) * x) (-y) (-1) 1 (by linarith)
    let u := gamma0Upper N !![0, 0; 0, (b.1 : ℤ)]
      (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
    let l := gamma0Levi N !![1, 0; -(a.1 : ℤ), 1] !![1, (a.1 : ℤ); 0, 1] (by
      ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply])
    refine ⟨g₁, g₂ * u * l, ?_⟩
    have hmid := tpCosetRep_m3_mid N p hp.pos x y hb
    have hmul :
        sp4IntToGSp4Pos ℚ g₁.1 * petDiagT p hp.pos * sp4IntToGSp4Pos ℚ (g₂ * u * l).1 =
        heckeDiag p 1 1 p hp.pos one_pos one_pos hp.pos (by ring) *
          sp4IntToGSp4Pos ℚ u.1 * sp4IntToGSp4Pos ℚ l.1 := by
      simp only [Subgroup.coe_mul, map_mul, ← mul_assoc]
      dsimp only [g₁, g₂]; rw [hmid]
    rw [hmul]
    apply Subtype.ext
    change Matrix.fromBlocks _ 0 0 _ * (Matrix.fromBlocks _ _ _ _).map (Int.castRingHom ℚ) *
        (Matrix.fromBlocks _ _ _ _).map (Int.castRingHom ℚ) =
      Matrix.fromBlocks _ _ 0 _
    rw [Matrix.fromBlocks_map, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  | m4 b₀ b₁ b₂ =>
    let u := gamma0Upper N !![(b₀.1 : ℤ), (b₁.1 : ℤ); (b₁.1 : ℤ), (b₂.1 : ℤ)]
      (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
    refine ⟨1, u, ?_⟩
    rw [Subgroup.coe_one, map_one, one_mul]
    apply Subtype.ext
    change Matrix.fromBlocks _ 0 0 _ * (Matrix.fromBlocks _ _ _ _).map (Int.castRingHom ℚ) =
      Matrix.fromBlocks _ _ 0 _
    rw [Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- Pairwise disjointness of the $1 + p + p^2 + p^3$ right cosets of $T(p)$. -/
theorem tpCosetRep_disjoint (N p : ℕ) (hp : 1 < p) (i j : TpCosetIndex p)
    (h : tpCosetRep p (Nat.zero_lt_of_lt hp) i * (tpCosetRep p (Nat.zero_lt_of_lt hp) j)⁻¹ ∈
      gamma0SiegelRat N) : i = j := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  obtain ⟨γ, _, hγ⟩ := h
  have hent : ∀ r s, ∃ z : ℤ,
      (tpCosetRep p hp0 i * (tpCosetRep p hp0 j)⁻¹).1 r s = (z : ℚ) := fun r s ↦
    ⟨γ.1 r s, by rw [← hγ]; rfl⟩
  have hEntry : ∀ r s,
      (tpCosetRep p hp0 i * (tpCosetRep p hp0 j)⁻¹).1 r s =
        ((tpCosetRep p hp0 i).1 * sympInvMat (tpCosetRep p hp0 j).1) r s / (p : ℚ) :=
    fun r s ↦ by
      rw [gsp4Pos_mul_val, gsp4Pos_inv_val, tpCosetRep_similitude, Matrix.mul_smul,
        Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hndvd : ¬ (p : ℤ) ∣ (1 : ℤ) := fun hd ↦ by
    have := Int.le_of_dvd zero_lt_one hd; omega
  have hfail : ∀ r s,
      (tpCosetRep p hp0 i * (tpCosetRep p hp0 j)⁻¹).1 r s = (1 : ℚ) / (p : ℚ) → False := by
    intro r s heq
    obtain ⟨z, hz⟩ := hent r s
    exact hndvd ((rat_div_nat_int_iff hp0 1).mp ⟨z, by simpa [heq] using hz⟩)
  cases i <;> cases j
  · rfl
  · exfalso; refine hfail (Sum.inr 0) (Sum.inr 0) ?_
    rw [hEntry]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  · exfalso; refine hfail (Sum.inr 1) (Sum.inr 1) ?_
    rw [hEntry]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  · exfalso; refine hfail (Sum.inr 0) (Sum.inr 0) ?_
    rw [hEntry]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  · exfalso; refine hfail (Sum.inl 0) (Sum.inl 0) ?_
    rw [hEntry]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  · rename_i b₁ b₂
    obtain ⟨z, hz⟩ := hent (Sum.inl 0) (Sum.inr 0)
    rw [hEntry] at hz
    have hdiv : (((b₁.1 : ℤ) - (b₂.1 : ℤ) : ℤ) : ℚ) / (p : ℚ) = (z : ℚ) := by
      rw [← hz]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; ring
    rw [fin_eq_of_dvd_sub
      ((rat_div_nat_int_iff hp0 ((b₁.1 : ℤ) - (b₂.1 : ℤ))).mp ⟨z, hdiv⟩)]
  · exfalso; refine hfail (Sum.inl 0) (Sum.inl 0) ?_
    rw [hEntry]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  · exfalso; refine hfail (Sum.inr 1) (Sum.inr 1) ?_
    rw [hEntry]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  · exfalso; refine hfail (Sum.inl 1) (Sum.inl 1) ?_
    rw [hEntry]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  · exfalso; refine hfail (Sum.inr 0) (Sum.inr 0) ?_
    rw [hEntry]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  · rename_i a₁ b₁ a₂ b₂
    obtain ⟨za, hza⟩ := hent (Sum.inr 0) (Sum.inr 1)
    rw [hEntry] at hza
    have hdiva : (((a₁.1 : ℤ) - (a₂.1 : ℤ) : ℤ) : ℚ) / (p : ℚ) = (za : ℚ) := by
      rw [← hza]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; ring
    have ha : a₁ = a₂ :=
      fin_eq_of_dvd_sub
        ((rat_div_nat_int_iff hp0 ((a₁.1 : ℤ) - (a₂.1 : ℤ))).mp ⟨za, hdiva⟩)
    subst ha
    obtain ⟨zb, hzb⟩ := hent (Sum.inl 1) (Sum.inr 1)
    rw [hEntry] at hzb
    have hdivb : (((b₁.1 : ℤ) - (b₂.1 : ℤ) : ℤ) : ℚ) / (p : ℚ) = (zb : ℚ) := by
      rw [← hzb]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; ring
    rw [fin_eq_of_dvd_sub
      ((rat_div_nat_int_iff hp0 ((b₁.1 : ℤ) - (b₂.1 : ℤ))).mp ⟨zb, hdivb⟩)]
  · exfalso; refine hfail (Sum.inr 0) (Sum.inr 0) ?_
    rw [hEntry]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  · exfalso; refine hfail (Sum.inl 0) (Sum.inl 0) ?_
    rw [hEntry]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  · exfalso; refine hfail (Sum.inl 1) (Sum.inl 1) ?_
    rw [hEntry]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  · exfalso; refine hfail (Sum.inl 0) (Sum.inl 0) ?_
    rw [hEntry]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  · rename_i b₀ b₁ b₂ c₀ c₁ c₂
    obtain ⟨z0, hz0⟩ := hent (Sum.inl 0) (Sum.inr 0)
    obtain ⟨z1, hz1⟩ := hent (Sum.inl 0) (Sum.inr 1)
    obtain ⟨z2, hz2⟩ := hent (Sum.inl 1) (Sum.inr 1)
    rw [hEntry] at hz0 hz1 hz2
    have hd0 : (((b₀.1 : ℤ) - (c₀.1 : ℤ) : ℤ) : ℚ) / (p : ℚ) = (z0 : ℚ) := by
      rw [← hz0]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; ring
    have hd1 : (((b₁.1 : ℤ) - (c₁.1 : ℤ) : ℤ) : ℚ) / (p : ℚ) = (z1 : ℚ) := by
      rw [← hz1]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; ring
    have hd2 : (((b₂.1 : ℤ) - (c₂.1 : ℤ) : ℤ) : ℚ) / (p : ℚ) = (z2 : ℚ) := by
      rw [← hz2]; simp [tpCosetRep, upperTriGSp4, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; ring
    rw [fin_eq_of_dvd_sub
        ((rat_div_nat_int_iff hp0 ((b₀.1 : ℤ) - (c₀.1 : ℤ))).mp ⟨z0, hd0⟩),
      fin_eq_of_dvd_sub
        ((rat_div_nat_int_iff hp0 ((b₁.1 : ℤ) - (c₁.1 : ℤ))).mp ⟨z1, hd1⟩),
      fin_eq_of_dvd_sub
        ((rat_div_nat_int_iff hp0 ((b₂.1 : ℤ) - (c₂.1 : ℤ))).mp ⟨z2, hd2⟩)]

private lemma tpCosetRep_exhaustive_aux (N p : ℕ) [hpFact : Fact p.Prime] {γ : GSp4Pos ℚ}
    (hγ : γ ∈ gamma0SiegelRat N) :
    ∃ i : TpCosetIndex p,
      petDiagT p hpFact.out.pos * γ * (tpCosetRep p hpFact.out.pos i)⁻¹ ∈
        gamma0SiegelRat N := by
  have hp : Nat.Prime p := hpFact.out
  obtain ⟨u, huC, rfl⟩ := hγ
  let A : Matrix (Fin 2) (Fin 2) ℤ := u.1.toBlocks₁₁
  let B : Matrix (Fin 2) (Fin 2) ℤ := u.1.toBlocks₁₂
  let C : Matrix (Fin 2) (Fin 2) ℤ := u.1.toBlocks₂₁
  let D : Matrix (Fin 2) (Fin 2) ℤ := u.1.toBlocks₂₂
  have huBlocks : u.1 = Matrix.fromBlocks A B C D := u.1.fromBlocks_toBlocks.symm
  have hAB : A * Bᵀ = B * Aᵀ := by
    have hsp : u.1 * Matrix.J (Fin 2) ℤ * u.1ᵀ = Matrix.J (Fin 2) ℤ :=
      SymplecticGroup.mem_iff.mp u.2
    rw [huBlocks] at hsp
    have h0 := congrArg Matrix.toBlocks₁₁ hsp
    simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.toBlocks_fromBlocks₁₁, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
      zero_add, add_zero, Matrix.neg_mul] at h0
    exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)).symm
  let hcheck : ∀ (i : TpCosetIndex p) (Ai Bi Di : Matrix (Fin 2) (Fin 2) ℤ),
      (tpCosetRep p hp.pos i).1 =
        (Matrix.fromBlocks Ai Bi 0 Di).map (Int.castRingHom ℚ) →
      (∀ r s : Fin 2, (p : ℤ) ∣ (A * Diᵀ) r s) →
      (∀ r s : Fin 2, (p : ℤ) ∣ (B * Aiᵀ - A * Biᵀ) r s) →
      petDiagT p hp.pos * sp4IntToGSp4Pos ℚ u * (tpCosetRep p hp.pos i)⁻¹ ∈
        gamma0SiegelRat N := by
    intro i Ai Bi Di hMi hADp hBAp
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
    choose X hX using hADp
    choose Y hY using hBAp
    let W : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
      Matrix.fromBlocks (Matrix.of X) (Matrix.of Y) (C * Diᵀ) (D * Aiᵀ - C * Biᵀ)
    have hsim1 : gspSimilitude (petDiagT p hp.pos * sp4IntToGSp4Pos ℚ u *
        (tpCosetRep p hp.pos i)⁻¹).1 = 1 := by
      have hu1 : gspSimilitude (sp4IntToGSp4Pos ℚ u).1 = 1 := gspSimilitude_sp4Int_rat u
      have hti : gspSimilitude ((tpCosetRep p hp.pos i)⁻¹).1 = (p : ℚ)⁻¹ := by
        rw [gspSimilitude_inv, tpCosetRep_similitude]
      rw [gspSimilitude_mul, gspSimilitude_mul, hu1, mul_one, hti, petDiagT,
        heckeDiag_similitude]
      simp [hpQ]
    refine mem_gamma0SiegelRat_of_intMat hsim1 W ?_ ?_
    · have hinv :
          ((tpCosetRep p hp.pos i)⁻¹).1 =
            (p : ℚ)⁻¹ •
              (Matrix.fromBlocks Diᵀ (-Biᵀ) 0 Aiᵀ).map (Int.castRingHom ℚ) := by
        rw [gsp4Pos_inv_val, tpCosetRep_similitude, hMi,
          ← sympInvMat_map (Int.castRingHom ℚ), sympInvMat_fromBlocks]
        simp
      have hdiag :
          (petDiagT p hp.pos * sp4IntToGSp4Pos ℚ u).1 =
            (Matrix.fromBlocks A B ((p : ℤ) • C) ((p : ℤ) • D)).map
              (Int.castRingHom ℚ) := by
        change Matrix.fromBlocks (Matrix.diagonal ![(1 : ℚ), (1 : ℚ)]) 0 0
            (Matrix.diagonal ![(p : ℚ), (p : ℚ)]) * u.1.map (Int.castRingHom ℚ) = _
        rw [huBlocks, Matrix.fromBlocks_map, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
        simp only [Matrix.zero_mul, add_zero, zero_add]
        congr 1
        · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.diagonal_mul]
        · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.diagonal_mul]
        · ext r s; rw [Matrix.diagonal_mul]; fin_cases r <;> fin_cases s <;>
            (simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
              Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]; rfl)
        · ext r s; rw [Matrix.diagonal_mul]; fin_cases r <;> fin_cases s <;>
            (simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
              Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]; rfl)
      rw [gsp4Pos_mul_val, hdiag, hinv, Matrix.mul_smul, ← Matrix.map_mul,
        Matrix.fromBlocks_multiply]
      ext r s
      rcases r with r | r <;> rcases s with s | s
      · simp only [W, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.mul_zero, add_zero, Int.coe_castRingHom,
          Matrix.of_apply]
        have hx : ((A * Diᵀ) r s : ℚ) = (p : ℚ) * (X r s : ℚ) := by exact_mod_cast hX r s
        rw [hx, ← mul_assoc, inv_mul_cancel₀ hpQ, one_mul]
      · simp only [W, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.mul_neg, Int.coe_castRingHom, Matrix.of_apply]
        have hy : ((B * Aiᵀ - A * Biᵀ) r s : ℚ) = (p : ℚ) * (Y r s : ℚ) := by
          exact_mod_cast hY r s
        have hsub : (-(A * Biᵀ) + B * Aiᵀ) r s = (B * Aiᵀ - A * Biᵀ) r s := by
          simp [sub_eq_add_neg, add_comm]
        rw [hsub, hy, ← mul_assoc, inv_mul_cancel₀ hpQ, one_mul]
      · simp only [W, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.mul_zero, add_zero, Matrix.smul_mul,
          Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
        rw [← mul_assoc, inv_mul_cancel₀ hpQ, one_mul]
      · simp only [W, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
          Matrix.fromBlocks_apply₂₂, Matrix.mul_neg, Matrix.smul_mul, Int.coe_castRingHom]
        have hsub : (-((p : ℤ) • (C * Biᵀ)) + (p : ℤ) • (D * Aiᵀ)) r s =
            (p : ℤ) * (D * Aiᵀ - C * Biᵀ) r s := by
          simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.sub_apply]; ring
        rw [hsub, Int.cast_mul, Int.cast_natCast, ← mul_assoc, inv_mul_cancel₀ hpQ, one_mul]
    · intro r s
      change (N : ℤ) ∣ (C * Diᵀ) r s
      rw [Matrix.mul_apply]
      exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left (huC r k) _
  let a00 : ZMod p := A 0 0
  let a01 : ZMod p := A 0 1
  let a10 : ZMod p := A 1 0
  let a11 : ZMod p := A 1 1
  let b00 : ZMod p := B 0 0
  let b01 : ZMod p := B 0 1
  let b10 : ZMod p := B 1 0
  let b11 : ZMod p := B 1 1
  have hsym01 : a00 * b10 + a01 * b11 = b00 * a10 + b01 * a11 := by
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ (M 0 1 : ZMod p)) hAB
    simpa [a00, a01, a10, a11, b00, b01, b10, b11, Matrix.mul_apply, Fin.sum_univ_two] using h0
  by_cases hdet : a00 * a11 - a01 * a10 ≠ 0
  · let detA : ZMod p := a00 * a11 - a01 * a10
    let s0 : ZMod p := detA⁻¹ * (a11 * b00 - a01 * b10)
    let s1 : ZMod p := detA⁻¹ * (a11 * b01 - a01 * b11)
    let s2 : ZMod p := detA⁻¹ * (-a10 * b01 + a00 * b11)
    have hs1' : detA⁻¹ * (-a10 * b00 + a00 * b10) = s1 := by
      dsimp only [s1]; congr 1; linear_combination hsym01
    refine ⟨.m4 ⟨s0.val, s0.val_lt⟩ ⟨s1.val, s1.val_lt⟩ ⟨s2.val, s2.val_lt⟩,
      hcheck _ 1 !![(s0.val : ℤ), (s1.val : ℤ); (s1.val : ℤ), (s2.val : ℤ)]
        !![(p : ℤ), 0; 0, (p : ℤ)]
        (by ext r s; rcases r with r | r <;> rcases s with s | s <;>
            fin_cases r <;> fin_cases s <;> simp [tpCosetRep, upperTriGSp4])
        (fun r s ↦ by
          fin_cases r <;> fin_cases s <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, dvd_mul_left])
        (fun r s ↦ by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have hdet' : detA ≠ 0 := hdet
          have h00 : a00 * s0 + a01 * s1 = b00 := by
            rw [← hs1']; dsimp only [s0]; field_simp [hdet']; dsimp only [detA]; ring
          have h01 : a00 * s1 + a01 * s2 = b01 := by
            dsimp only [s1, s2]; field_simp [hdet']; dsimp only [detA]; ring
          have h10 : a10 * s0 + a11 * s1 = b10 := by
            rw [← hs1']; dsimp only [s0]; field_simp [hdet']; dsimp only [detA]; ring
          have h11 : a10 * s1 + a11 * s2 = b11 := by
            dsimp only [s1, s2]; field_simp [hdet']; dsimp only [detA]; ring
          fin_cases r <;> fin_cases s <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, a00, a01, a10, a11, b00, b01, b10, b11,
              h00, h01, h10, h11])⟩
  · push Not at hdet
    by_cases hcol1 : a01 = 0 ∧ a11 = 0
    · obtain ⟨h01z, h11z⟩ := hcol1
      by_cases hcol0 : a00 = 0 ∧ a10 = 0
      · obtain ⟨h00z, h10z⟩ := hcol0
        refine ⟨.m1, hcheck _ !![(p : ℤ), 0; 0, (p : ℤ)] 0 1
          (by ext r s; rcases r with r | r <;> rcases s with s | s <;>
              fin_cases r <;> fin_cases s <;> simp [tpCosetRep, upperTriGSp4])
          (fun r s ↦ by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            fin_cases r <;> fin_cases s <;>
              simpa [Matrix.mul_apply, Fin.sum_univ_two, a00, a01, a10, a11] using
                (by first | exact h00z | exact h01z | exact h10z | exact h11z))
          (fun r s ↦ by
            fin_cases r <;> fin_cases s <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, dvd_mul_left])⟩
      · let bv : ZMod p := if a00 ≠ 0 then b00 * a00⁻¹ else b10 * a10⁻¹
        have hb0 : b00 - a00 * bv = 0 := by
          by_cases h0 : a00 ≠ 0
          · rw [show bv = b00 * a00⁻¹ by simp [bv, h0]]; field_simp [h0]; ring
          · push Not at h0
            have h1 : a10 ≠ 0 := fun h10 ↦ hcol0 ⟨h0, h10⟩
            have hb00 : b00 = 0 := by
              rw [h0, h01z, h11z] at hsym01
              simp only [zero_mul, add_zero, mul_zero] at hsym01
              exact (mul_eq_zero.mp hsym01.symm).resolve_right h1
            simp [h0, hb00]
        have hb1 : b10 - a10 * bv = 0 := by
          by_cases h0 : a00 ≠ 0
          · rw [show bv = b00 * a00⁻¹ by simp [bv, h0]]
            rw [h01z, h11z] at hsym01
            simp only [zero_mul, add_zero, mul_zero] at hsym01
            have : a00 * (b10 - a10 * (b00 * a00⁻¹)) = 0 := by
              calc
                a00 * (b10 - a10 * (b00 * a00⁻¹))
                    = a00 * b10 - b00 * a10 * (a00 * a00⁻¹) := by ring
                _ = a00 * b10 - b00 * a10 := by rw [mul_inv_cancel₀ h0, mul_one]
                _ = 0 := sub_eq_zero.mpr hsym01
            exact (mul_eq_zero.mp this).resolve_left h0
          · push Not at h0
            have h1 : a10 ≠ 0 := fun h10 ↦ hcol0 ⟨h0, h10⟩
            rw [show bv = b10 * a10⁻¹ by simp [bv, h0]]; field_simp [h1]; ring
        refine ⟨.m2 ⟨bv.val, bv.val_lt⟩,
          hcheck _ !![1, 0; 0, (p : ℤ)] !![(bv.val : ℤ), 0; 0, 0] !![(p : ℤ), 0; 0, 1]
            (by ext r s; rcases r with r | r <;> rcases s with s | s <;>
                fin_cases r <;> fin_cases s <;> simp [tpCosetRep, upperTriGSp4])
            (fun r s ↦ by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              fin_cases r <;> fin_cases s <;>
                simp [Matrix.mul_apply, Fin.sum_univ_two, a01, a11, h01z, h11z])
            (fun r s ↦ by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              fin_cases r <;> fin_cases s <;>
                simp [Matrix.mul_apply, Fin.sum_univ_two, a00, a10, b00, b10, hb0, hb1])⟩
    · let av : ZMod p := if a01 ≠ 0 then -a00 * a01⁻¹ else -a10 * a11⁻¹
      have ha0 : a00 + a01 * av = 0 := by
        by_cases h0 : a01 ≠ 0
        · rw [show av = -a00 * a01⁻¹ by simp [av, h0]]; field_simp [h0]; ring
        · push Not at h0
          have h1 : a11 ≠ 0 := fun h11 ↦ hcol1 ⟨h0, h11⟩
          rw [h0, zero_mul, sub_zero] at hdet
          have h00 : a00 = 0 := (mul_eq_zero.mp hdet).resolve_right h1
          simp [h0, h00]
      have ha1 : a10 + a11 * av = 0 := by
        by_cases h0 : a01 ≠ 0
        · rw [show av = -a00 * a01⁻¹ by simp [av, h0]]
          have : a01 * (a10 + a11 * (-a00 * a01⁻¹)) = 0 := by
            calc
              a01 * (a10 + a11 * (-a00 * a01⁻¹))
                  = a01 * a10 - a00 * a11 * (a01 * a01⁻¹) := by ring
              _ = a01 * a10 - a00 * a11 := by rw [mul_inv_cancel₀ h0, mul_one]
              _ = -(a00 * a11 - a01 * a10) := by ring
              _ = 0 := by rw [hdet, neg_zero]
          exact (mul_eq_zero.mp this).resolve_left h0
        · push Not at h0
          have h1 : a11 ≠ 0 := fun h11 ↦ hcol1 ⟨h0, h11⟩
          rw [show av = -a10 * a11⁻¹ by simp [av, h0]]; field_simp [h1]; ring
      let c0 : ZMod p := -av * b00 + b01
      let c1 : ZMod p := -av * b10 + b11
      have hcsym : a01 * c1 = a11 * c0 := by
        have h00 : a00 = -a01 * av := by linear_combination ha0
        have h10 : a10 = -a11 * av := by linear_combination ha1
        rw [h00, h10] at hsym01
        dsimp only [c0, c1]; linear_combination hsym01
      let bv : ZMod p := if a01 ≠ 0 then c0 * a01⁻¹ else c1 * a11⁻¹
      have hbc0 : c0 - a01 * bv = 0 := by
        by_cases h0 : a01 ≠ 0
        · rw [show bv = c0 * a01⁻¹ by simp [bv, h0]]; field_simp [h0]; ring
        · push Not at h0
          have h1 : a11 ≠ 0 := fun h11 ↦ hcol1 ⟨h0, h11⟩
          rw [h0, zero_mul] at hcsym
          have hc0 : c0 = 0 := (mul_eq_zero.mp hcsym.symm).resolve_left h1
          simp [h0, hc0]
      have hbc1 : c1 - a11 * bv = 0 := by
        by_cases h0 : a01 ≠ 0
        · rw [show bv = c0 * a01⁻¹ by simp [bv, h0]]
          have : a01 * (c1 - a11 * (c0 * a01⁻¹)) = 0 := by
            calc
              a01 * (c1 - a11 * (c0 * a01⁻¹))
                  = a01 * c1 - a11 * c0 * (a01 * a01⁻¹) := by ring
              _ = a01 * c1 - a11 * c0 := by rw [mul_inv_cancel₀ h0, mul_one]
              _ = 0 := sub_eq_zero.mpr hcsym
          exact (mul_eq_zero.mp this).resolve_left h0
        · push Not at h0
          have h1 : a11 ≠ 0 := fun h11 ↦ hcol1 ⟨h0, h11⟩
          rw [show bv = c1 * a11⁻¹ by simp [bv, h0]]; field_simp [h1]; ring
      refine ⟨.m3 ⟨av.val, av.val_lt⟩ ⟨bv.val, bv.val_lt⟩,
        hcheck _ !![(p : ℤ), 0; -(av.val : ℤ), 1] !![0, 0; 0, (bv.val : ℤ)]
          !![1, (av.val : ℤ); 0, (p : ℤ)]
          (by ext r s; rcases r with r | r <;> rcases s with s | s <;>
              fin_cases r <;> fin_cases s <;> simp [tpCosetRep, upperTriGSp4])
          (fun r s ↦ by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            fin_cases r <;> fin_cases s <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, a00, a01, a10, a11, ha0, ha1])
          (fun r s ↦ by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            fin_cases r <;> fin_cases s
            · simp [Matrix.mul_apply, Fin.sum_univ_two]
            · simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
                Fin.sum_univ_two, Matrix.of_apply, Int.cast_sub, Int.cast_add, Int.cast_mul]
              have : b00 * -av + b01 - a01 * bv = c0 - a01 * bv := by dsimp only [c0]; ring
              simpa [a01, b00, b01] using this.trans hbc0
            · simp [Matrix.mul_apply, Fin.sum_univ_two]
            · simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
                Fin.sum_univ_two, Matrix.of_apply, Int.cast_sub, Int.cast_add, Int.cast_mul]
              have : b10 * -av + b11 - a11 * bv = c1 - a11 * bv := by dsimp only [c1]; ring
              simpa [a11, b10, b11] using this.trans hbc1)⟩

/-- Exhaustiveness of `tpCosetRep` for every prime $p$: every element $\mathrm{diag}(1,1,p,p)
\gamma$ ($\gamma \in \Gamma_0^{(2)}(N)$) lies in $\Gamma_0^{(2)}(N) \cdot M_i$ for one of the
$1 + p + p^2 + p^3$ representatives $M_i$. -/
theorem tpCosetRep_exhaustive (N p : ℕ) (hp : Nat.Prime p) {γ : GSp4Pos ℚ}
    (hγ : γ ∈ gamma0SiegelRat N) :
    ∃ i : TpCosetIndex p, petDiagT p hp.pos * γ * (tpCosetRep p hp.pos i)⁻¹ ∈
      gamma0SiegelRat N :=
  @tpCosetRep_exhaustive_aux N p ⟨hp⟩ γ hγ

/-- Exact degree of $T(p)$ at any good prime $p \nmid N$: $\deg T(p) = 1 + p + p^2 + p^3$. -/
theorem heckeDegree_T (N p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    heckeDegree N (petDiagT p hp.pos) = 1 + p + p ^ 2 + p ^ 3 := by
  rw [heckeDegree_eq_card_of_reps (tpCosetRep p hp.pos)
    (tpCosetRep_mem_doubleCoset N p hp hN)
    (tpCosetRep_disjoint N p hp.one_lt)
    (fun _ hγ ↦ tpCosetRep_exhaustive N p hp hγ)]
  exact card_tpCosetIndex p

end HeckeTCosets

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoset
