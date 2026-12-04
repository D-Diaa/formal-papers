/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Genus-$2$ Symplectic Hecke Double-Coset Decompositions for $\Gamma_0(L)$

Formalizes the explicit Andrianov double-coset decompositions of the spherical genus-$2$ Hecke
generators $T(q)$, $T_1(q^2)$, and $R(q)$ for the Siegel congruence subgroup
$\Gamma_0(L) \le \mathrm{Sp}_4(\mathbb{Z})$ at primes $q \nmid L$, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Siegel congruence subgroup $\Gamma_0(L)$ and integral similitudes**: `IsSiegelGamma0Matrix`,
   `siegelGamma0`, `IsIntSympSimilitude`, `InGamma0DoubleCoset`, `InGamma0RightCoset`, and
   symplectic block matrix builders.
2. **Complete $1 + q + q^2 + q^3$ right-coset decomposition of $T(q)$**: `SpinorCosetIndex`,
   `card_spinorCosetIndex`, `spinorCosetRep`, `spinorCosetRep_mem_doubleCoset`,
   `spinorCosetRep_rightCoset_disjoint`, `existsUnique_spinorCosetRep_of_mem_doubleCoset` via
   Lagrangian row-space classification over $\mathbb{F}_q$, and sharpness at $q = 1$.
3. **Similitude-$q^2$ double cosets $R(q)$ and $T_1(q^2)$**: exact $1$-coset centrality of
   `heckeDiagR q` and the explicit $q + q^2 + q^3 + q^4 = q(q + 1)(q^2 + 1)$ right-coset family
   `T1CosetIndex` / `t1CosetRep` for `heckeDiagT1 q` with verified double-coset membership and
   pairwise disjointness.

## Main definitions

* `IsSiegelGamma0Matrix`, `siegelGamma0`, `IsIntSympSimilitude`, `heckeDiagT`, `heckeDiagT1`,
  `heckeDiagR`, `InGamma0DoubleCoset`, `InGamma0RightCoset`.
* `SpinorCosetIndex`, `spinorCosetRep`, `T1CosetIndex`, `t1CosetRep`.

## Main results

* `isSiegelGamma0Matrix_mul`, `siegelGamma0_one`, `siegelGamma0_anti`,
  `isIntSympSimilitude_mul`, `isIntSympSimilitude_transpose`.
* `card_spinorCosetIndex`, `spinorCosetRep_similitude`, `spinorCosetRep_mem_doubleCoset`,
  `spinorCosetRep_rightCoset_disjoint`, `spinorCosetRep_disjoint_fails_at_one`,
  `existsUnique_spinorCosetRep_of_mem_doubleCoset`, `inGamma0DoubleCoset_heckeDiagT_iff`.
* `inGamma0DoubleCoset_heckeDiagR_iff`, `card_t1CosetIndex`, `t1CosetRep_similitude`,
  `t1CosetRep_mem_doubleCoset`, `t1CosetRep_rightCoset_disjoint`.

## References

* A. N. Andrianov, *Euler products corresponding to Siegel modular forms of genus $2$*, Russian
  Math. Surveys **29** (1974), no. 3, 45–116, doi:10.1070/RM1974v029n03ABEH001285, MR432552,
  Zbl 0303.10025.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften **286**, Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-642-70341-6,
  ISBN 978-3-642-70341-6, MR884891, Zbl 0613.10023.
* G. Shimura, *On modular correspondences for $\mathrm{Sp}(N, \mathbf{Z})$ and their congruence
  relations*, Proc. Nat. Acad. Sci. U.S.A. **49** (1963), no. 6, 824–828,
  doi:10.1073/pnas.49.6.824, MR156888, Zbl 0117.04403.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften **254**,
  Springer-Verlag, Berlin, 1983, doi:10.1007/978-3-642-68649-8, ISBN 978-3-642-68649-8, MR871067.

## Tags

Siegel modular forms, GSp(4), Sp(4), Hecke operators, double coset decomposition, Andrianov
-/

public section

open Matrix
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.AndrianovHeckeCosets

/-! ### 1. Siegel Congruence Subgroup $\Gamma_0(L)$ and Integral Symplectic Similitudes -/

section CongruenceSubgroup

private lemma JFin_two_entry {R : Type*} [CommRing R] (i j : Fin 4) :
    TauCeti.JFin 2 R i j =
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then -1
      else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1
      else 0 := by
  have hij := congrFun (congrFun (TauCeti.JFin_two_eq (R := R)) i) j
  fin_cases i <;> fin_cases j <;> simpa using hij

private def sympPair {R : Type*} [CommRing R] (u v : Fin 4 → R) : R :=
  -(u 0 * v 2) - u 1 * v 3 + u 2 * v 0 + u 3 * v 1

private lemma sympPair_eq_mul_JFin {R : Type*} [CommRing R] (M N : Matrix (Fin 4) (Fin 4) R)
    (i j : Fin 4) : (M * TauCeti.JFin 2 R * Nᵀ) i j = sympPair (M i) (N j) := by
  simp [sympPair, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, JFin_two_entry]
  ring

private lemma sympPair_lin_comb {R : Type*} [CommRing R] {v₀ v₁ : Fin 4 → R}
    (hiso : sympPair v₀ v₁ = 0) (a₀ a₁ b₀ b₁ : R) :
    sympPair (a₀ • v₀ + a₁ • v₁) (b₀ • v₀ + b₁ • v₁) = 0 := by
  simp only [sympPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hiso ⊢
  linear_combination (a₀ * b₁ - a₁ * b₀) * hiso

private lemma glSymplecticFin_inv_val (g : TauCeti.GLSymplecticFin 2 ℤ) :
    (g⁻¹.1 : Matrix (Fin 4) (Fin 4) ℤ) =
      -(TauCeti.JFin 2 ℤ * (g.1 : Matrix (Fin 4) (Fin 4) ℤ)ᵀ * TauCeti.JFin 2 ℤ) := by
  have hg : (g.1 : Matrix (Fin 4) (Fin 4) ℤ) * TauCeti.JFin 2 ℤ *
      (g.1 : Matrix (Fin 4) (Fin 4) ℤ)ᵀ = TauCeti.JFin 2 ℤ :=
    (TauCeti.GLSymplecticFin.mem_iff (m := 2) (R := ℤ) (M := g.1)).mp g.2
  set X : Matrix (Fin 4) (Fin 4) ℤ :=
    -(TauCeti.JFin 2 ℤ * (g.1 : Matrix (Fin 4) (Fin 4) ℤ)ᵀ * TauCeti.JFin 2 ℤ)
  have hmul : (g.1 : Matrix (Fin 4) (Fin 4) ℤ) * X = 1 := by
    calc (g.1 : Matrix (Fin 4) (Fin 4) ℤ) * X
        = -(((g.1 : Matrix (Fin 4) (Fin 4) ℤ) * TauCeti.JFin 2 ℤ *
            (g.1 : Matrix (Fin 4) (Fin 4) ℤ)ᵀ) * TauCeti.JFin 2 ℤ) := by
            simp only [X, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(TauCeti.JFin 2 ℤ * TauCeti.JFin 2 ℤ) := by rw [hg]
      _ = 1 := by rw [TauCeti.JFin_mul_self, neg_neg]
  have hlg : (g⁻¹.1 : Matrix (Fin 4) (Fin 4) ℤ) * (g.1 : Matrix (Fin 4) (Fin 4) ℤ) = 1 := by
    rw [Subgroup.coe_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc (g⁻¹.1 : Matrix (Fin 4) (Fin 4) ℤ)
      = ((g⁻¹.1 : Matrix (Fin 4) (Fin 4) ℤ) * (g.1 : Matrix (Fin 4) (Fin 4) ℤ)) * X := by
          rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
    _ = X := by rw [hlg, Matrix.one_mul]

/-- Lower-left block divisibility condition $C \equiv 0 \pmod{L}$ defining the Siegel congruence
subgroup $\Gamma_0(L) \le \mathrm{Sp}_4(\mathbb{Z})$. -/
@[expose]
def IsSiegelGamma0Matrix (L : ℕ) (M : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  (L : ℤ) ∣ M 2 0 ∧ (L : ℤ) ∣ M 2 1 ∧ (L : ℤ) ∣ M 3 0 ∧ (L : ℤ) ∣ M 3 1

/-- The lower-left congruence condition `IsSiegelGamma0Matrix L` is closed under matrix
multiplication. -/
theorem isSiegelGamma0Matrix_mul {L : ℕ} {M N : Matrix (Fin 4) (Fin 4) ℤ}
    (hM : IsSiegelGamma0Matrix L M) (hN : IsSiegelGamma0Matrix L N) :
    IsSiegelGamma0Matrix L (M * N) := by
  rcases hM with ⟨hM20, hM21, hM30, hM31⟩
  rcases hN with ⟨hN20, hN21, hN30, hN31⟩
  simp only [IsSiegelGamma0Matrix, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left hM20 _) (dvd_mul_of_dvd_left hM21 _))
      (dvd_mul_of_dvd_right hN20 _)) (dvd_mul_of_dvd_right hN30 _)
  · exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left hM20 _) (dvd_mul_of_dvd_left hM21 _))
      (dvd_mul_of_dvd_right hN21 _)) (dvd_mul_of_dvd_right hN31 _)
  · exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left hM30 _) (dvd_mul_of_dvd_left hM31 _))
      (dvd_mul_of_dvd_right hN20 _)) (dvd_mul_of_dvd_right hN30 _)
  · exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left hM30 _) (dvd_mul_of_dvd_left hM31 _))
      (dvd_mul_of_dvd_right hN21 _)) (dvd_mul_of_dvd_right hN31 _)

/-- The genus-$2$ Siegel congruence subgroup
$\Gamma_0(L) = \{ \bigl(\begin{smallmatrix} A & B \\ C & D \end{smallmatrix}\bigr) \in
\mathrm{Sp}_4(\mathbb{Z}) \mid C \equiv 0 \pmod{L} \}$. -/
@[expose]
def siegelGamma0 (L : ℕ) : Subgroup (TauCeti.GLSymplecticFin 2 ℤ) where
  carrier := {g | IsSiegelGamma0Matrix L (g.1 : Matrix (Fin 4) (Fin 4) ℤ)}
  one_mem' := by simp [IsSiegelGamma0Matrix]
  mul_mem' {a b} ha hb := isSiegelGamma0Matrix_mul ha hb
  inv_mem' {g} hg := by
    change IsSiegelGamma0Matrix L (g⁻¹.1 : Matrix (Fin 4) (Fin 4) ℤ)
    rw [glSymplecticFin_inv_val]
    rcases hg with ⟨h20, h21, h30, h31⟩
    simp only [IsSiegelGamma0Matrix, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
      JFin_two_entry]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h20, h21, h30, h31]

/-- At level $L = 1$, $\Gamma_0(1)$ coincides with all of $\mathrm{Sp}_4(\mathbb{Z})$. -/
theorem siegelGamma0_one : siegelGamma0 1 = ⊤ := by
  ext g; simp [siegelGamma0, IsSiegelGamma0Matrix]

/-- Monotonicity of Siegel congruence subgroups: $L_1 \mid L_2 \implies \Gamma_0(L_2) \le
\Gamma_0(L_1)$. -/
theorem siegelGamma0_anti {L₁ L₂ : ℕ} (h : L₁ ∣ L₂) :
    siegelGamma0 L₂ ≤ siegelGamma0 L₁ := by
  intro g hg
  have hZ : (L₁ : ℤ) ∣ (L₂ : ℤ) := Int.natCast_dvd_natCast.mpr h
  exact ⟨hZ.trans hg.1, hZ.trans hg.2.1, hZ.trans hg.2.2.1, hZ.trans hg.2.2.2⟩

/-- Integral symplectic similitude predicate $M J_4 M^{\mathsf{T}} = \mu J_4$ on $M_4(\mathbb{Z})$.
-/
@[expose]
def IsIntSympSimilitude (μ : ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  M * TauCeti.JFin 2 ℤ * Mᵀ = μ • TauCeti.JFin 2 ℤ

/-- Integral symplectic similitudes compose multiplicatively on the similitude factor. -/
theorem isIntSympSimilitude_mul {μ ν : ℤ} {M N : Matrix (Fin 4) (Fin 4) ℤ}
    (hM : IsIntSympSimilitude μ M) (hN : IsIntSympSimilitude ν N) :
    IsIntSympSimilitude (μ * ν) (M * N) := by
  unfold IsIntSympSimilitude at hM hN ⊢
  calc (M * N) * TauCeti.JFin 2 ℤ * (M * N)ᵀ
      = M * (N * TauCeti.JFin 2 ℤ * Nᵀ) * Mᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ν • (M * TauCeti.JFin 2 ℤ * Mᵀ) := by rw [hN, Matrix.mul_smul, Matrix.smul_mul]
    _ = (μ * ν) • TauCeti.JFin 2 ℤ := by rw [hM, smul_smul, mul_comm]

/-- For nonzero similitude $\mu \ne 0$, $M J_4 M^{\mathsf{T}} = \mu J_4$ over $\mathbb{Z}$ implies
the transposed identity $M^{\mathsf{T}} J_4 M = \mu J_4$. -/
theorem isIntSympSimilitude_transpose {μ : ℤ} (hμ : μ ≠ 0) {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hM : IsIntSympSimilitude μ M) :
    Mᵀ * TauCeti.JFin 2 ℤ * M = μ • TauCeti.JFin 2 ℤ := by
  set MQ : Matrix (Fin 4) (Fin 4) ℚ := M.map (Int.castRingHom ℚ)
  have hQ : MQ * TauCeti.JFin 2 ℚ * MQᵀ = (μ : ℚ) • TauCeti.JFin 2 ℚ := by
    have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℤ ↦ X.map (Int.castRingHom ℚ)) hM
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, TauCeti.JFin_map] at h
    rw [h]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom, Int.cast_mul,
      ← TauCeti.JFin_map 2 (Int.castRingHom ℚ)]
  have hμQ : (μ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hμ
  set NQ : Matrix (Fin 4) (Fin 4) ℚ := -((μ : ℚ)⁻¹ • (TauCeti.JFin 2 ℚ * MQᵀ * TauCeti.JFin 2 ℚ))
  have hMN : MQ * NQ = 1 := by
    calc MQ * NQ
        = -((μ : ℚ)⁻¹ • ((MQ * TauCeti.JFin 2 ℚ * MQᵀ) * TauCeti.JFin 2 ℚ)) := by
            simp only [NQ, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_assoc]
      _ = -(((μ : ℚ)⁻¹ * (μ : ℚ)) • (TauCeti.JFin 2 ℚ * TauCeti.JFin 2 ℚ)) := by
            rw [hQ, Matrix.smul_mul, smul_smul]
      _ = 1 := by rw [inv_mul_cancel₀ hμQ, one_smul, TauCeti.JFin_mul_self, neg_neg]
  have hdet : IsUnit MQ.det :=
    isUnit_iff_exists_inv.mpr ⟨NQ.det, by rw [← Matrix.det_mul, hMN, Matrix.det_one]⟩
  have hNQ : NQ = MQ⁻¹ := by
    calc NQ = 1 * NQ := (Matrix.one_mul _).symm
      _ = (MQ⁻¹ * MQ) * NQ := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = MQ⁻¹ := by rw [Matrix.mul_assoc, hMN, Matrix.mul_one]
  have hNM : NQ * MQ = 1 := by rw [hNQ, Matrix.nonsing_inv_mul _ hdet]
  have hT_Q : MQᵀ * TauCeti.JFin 2 ℚ * MQ = (μ : ℚ) • TauCeti.JFin 2 ℚ := by
    have h1 := congrArg (fun X ↦ (μ : ℚ) • (TauCeti.JFin 2 ℚ * X)) hNM
    have hL : (μ : ℚ) • (TauCeti.JFin 2 ℚ * (NQ * MQ)) = MQᵀ * TauCeti.JFin 2 ℚ * MQ := by
      calc (μ : ℚ) • (TauCeti.JFin 2 ℚ * (NQ * MQ))
          = -(((μ : ℚ) * (μ : ℚ)⁻¹) •
              ((TauCeti.JFin 2 ℚ * TauCeti.JFin 2 ℚ) * MQᵀ * TauCeti.JFin 2 ℚ * MQ)) := by
              simp only [NQ, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
                smul_neg, smul_smul, Matrix.mul_assoc]
        _ = MQᵀ * TauCeti.JFin 2 ℚ * MQ := by
              rw [mul_inv_cancel₀ hμQ, one_smul, TauCeti.JFin_mul_self, Matrix.neg_mul,
                Matrix.neg_mul, Matrix.neg_mul, Matrix.one_mul, neg_neg]
    rw [hL, Matrix.mul_one] at h1
    exact h1
  ext i j
  apply Int.cast_injective (α := ℚ)
  have hij := congrFun (congrFun hT_Q i) j
  simpa [MQ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, JFin_two_entry] using hij

/-- Construct an element of `siegelGamma0 L` from an integral matrix satisfying
$M J_4 M^{\mathsf{T}} = J_4$ and `IsSiegelGamma0Matrix L M`. -/
@[expose]
def mkSiegelGamma0 {L : ℕ} (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hSp : M * TauCeti.JFin 2 ℤ * Mᵀ = TauCeti.JFin 2 ℤ)
    (hL : IsSiegelGamma0Matrix L M) : siegelGamma0 L :=
  let Minv : Matrix (Fin 4) (Fin 4) ℤ := -(TauCeti.JFin 2 ℤ * Mᵀ * TauCeti.JFin 2 ℤ)
  have h1 : M * Minv = 1 := by
    calc M * Minv = -((M * TauCeti.JFin 2 ℤ * Mᵀ) * TauCeti.JFin 2 ℤ) := by
          simp only [Minv, Matrix.mul_neg, Matrix.mul_assoc]
      _ = 1 := by rw [hSp, TauCeti.JFin_mul_self, neg_neg]
  have h2 : Minv * M = 1 := by
    have hSpT : Mᵀ * TauCeti.JFin 2 ℤ * M = TauCeti.JFin 2 ℤ :=
      TauCeti.transpose_mul_JFin_mul_self (m := 2) hSp
    calc Minv * M = -(TauCeti.JFin 2 ℤ * (Mᵀ * TauCeti.JFin 2 ℤ * M)) := by
          simp only [Minv, Matrix.neg_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hSpT, TauCeti.JFin_mul_self, neg_neg]
  ⟨⟨⟨M, Minv, h1, h2⟩,
      (TauCeti.GLSymplecticFin.mem_iff (m := 2) (R := ℤ) (M := ⟨M, Minv, h1, h2⟩)).mpr hSp⟩, hL⟩

@[simp]
theorem coe_mkSiegelGamma0 {L : ℕ} (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hSp : M * TauCeti.JFin 2 ℤ * Mᵀ = TauCeti.JFin 2 ℤ) (hL : IsSiegelGamma0Matrix L M) :
    ((mkSiegelGamma0 M hSp hL).1.1 : Matrix (Fin 4) (Fin 4) ℤ) = M := rfl

/-- Standard diagonal similitude-$q$ generator $\mathrm{diag}(1, 1, q, q)$ of $T(q)$. -/
@[expose]
def heckeDiagT (q : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.diagonal ![1, 1, (q : ℤ), (q : ℤ)]

/-- Standard diagonal similitude-$q^2$ generator $\mathrm{diag}(1, q, q^2, q)$ of $T_1(q^2)$. -/
@[expose]
def heckeDiagT1 (q : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.diagonal ![1, (q : ℤ), (q : ℤ) ^ 2, (q : ℤ)]

/-- Standard central similitude-$q^2$ generator $\mathrm{diag}(q, q, q, q)$ of $R(q)$. -/
@[expose]
def heckeDiagR (q : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.diagonal ![(q : ℤ), (q : ℤ), (q : ℤ), (q : ℤ)]

/-- Double-coset membership $M \in \Gamma_0(L) D \Gamma_0(L)$. -/
@[expose]
def InGamma0DoubleCoset (L : ℕ) (D M : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  ∃ γ₁ γ₂ : siegelGamma0 L,
    (γ₁.1.1 : Matrix (Fin 4) (Fin 4) ℤ) * D * (γ₂.1.1 : Matrix (Fin 4) (Fin 4) ℤ) = M

/-- Right-coset membership $M \in \Gamma_0(L) R$. -/
@[expose]
def InGamma0RightCoset (L : ℕ) (R M : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  ∃ γ : siegelGamma0 L, (γ.1.1 : Matrix (Fin 4) (Fin 4) ℤ) * R = M

private lemma inGamma0RightCoset_symm {L : ℕ} {R₁ R₂ : Matrix (Fin 4) (Fin 4) ℤ}
    (h : InGamma0RightCoset L R₂ R₁) : InGamma0RightCoset L R₁ R₂ := by
  rcases h with ⟨γ, rfl⟩
  refine ⟨γ⁻¹, ?_⟩
  rw [← Matrix.mul_assoc]
  have hinv : (γ⁻¹.1.1 : Matrix (Fin 4) (Fin 4) ℤ) * (γ.1.1 : Matrix (Fin 4) (Fin 4) ℤ) = 1 := by
    change ((γ⁻¹ * γ).1.1 : Matrix (Fin 4) (Fin 4) ℤ) = 1
    rw [inv_mul_cancel]; rfl
  rw [hinv, Matrix.one_mul]

private lemma isIntSympSimilitude_heckeDiagT (q : ℕ) :
    IsIntSympSimilitude (q : ℤ) (heckeDiagT q) := by
  ext i j
  rw [sympPair_eq_mul_JFin]
  fin_cases i <;> fin_cases j <;> simp [sympPair, heckeDiagT, JFin_two_entry]

private def sl2Embed02Mat (a b c d : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![a, 0, b, 0; 0, 1, 0, 0; c, 0, d, 0; 0, 0, 0, 1]

private def sl2Embed13Mat (a b c d : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, a, 0, b; 0, 0, 1, 0; 0, c, 0, d]

private def leviEmbedMat (a b c d : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![a, b, 0, 0; c, d, 0, 0; 0, 0, d, -c; 0, 0, -b, a]

private def unipEmbedMat (b₁ b₂ b₃ : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, b₁, b₂; 0, 1, b₂, b₃; 0, 0, 1, 0; 0, 0, 0, 1]

private lemma sl2Embed02Mat_sp {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    sl2Embed02Mat a b c d * TauCeti.JFin 2 ℤ * (sl2Embed02Mat a b c d)ᵀ = TauCeti.JFin 2 ℤ := by
  ext i j
  rw [sympPair_eq_mul_JFin]
  fin_cases i <;> fin_cases j <;> simp [sympPair, sl2Embed02Mat, JFin_two_entry] <;> linarith

private lemma sl2Embed13Mat_sp {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    sl2Embed13Mat a b c d * TauCeti.JFin 2 ℤ * (sl2Embed13Mat a b c d)ᵀ = TauCeti.JFin 2 ℤ := by
  ext i j
  rw [sympPair_eq_mul_JFin]
  fin_cases i <;> fin_cases j <;> simp [sympPair, sl2Embed13Mat, JFin_two_entry] <;> linarith

private lemma leviEmbedMat_sp {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    leviEmbedMat a b c d * TauCeti.JFin 2 ℤ * (leviEmbedMat a b c d)ᵀ = TauCeti.JFin 2 ℤ := by
  ext i j
  rw [sympPair_eq_mul_JFin]
  fin_cases i <;> fin_cases j <;> simp [sympPair, leviEmbedMat, JFin_two_entry] <;> linarith

private lemma unipEmbedMat_sp (b₁ b₂ b₃ : ℤ) :
    unipEmbedMat b₁ b₂ b₃ * TauCeti.JFin 2 ℤ * (unipEmbedMat b₁ b₂ b₃)ᵀ = TauCeti.JFin 2 ℤ := by
  ext i j
  rw [sympPair_eq_mul_JFin]
  fin_cases i <;> fin_cases j <;> simp [sympPair, unipEmbedMat, JFin_two_entry]

private def sl2Embed02 {L : ℕ} (a b c d : ℤ) (hdet : a * d - b * c = 1) (hc : (L : ℤ) ∣ c) :
    siegelGamma0 L :=
  mkSiegelGamma0 (sl2Embed02Mat a b c d) (sl2Embed02Mat_sp hdet)
    ⟨hc, dvd_zero _, dvd_zero _, dvd_zero _⟩

private def sl2Embed13 {L : ℕ} (a b c d : ℤ) (hdet : a * d - b * c = 1) (hc : (L : ℤ) ∣ c) :
    siegelGamma0 L :=
  mkSiegelGamma0 (sl2Embed13Mat a b c d) (sl2Embed13Mat_sp hdet)
    ⟨dvd_zero _, dvd_zero _, dvd_zero _, hc⟩

private def leviEmbed {L : ℕ} (a b c d : ℤ) (hdet : a * d - b * c = 1) : siegelGamma0 L :=
  mkSiegelGamma0 (leviEmbedMat a b c d) (leviEmbedMat_sp hdet)
    ⟨dvd_zero _, dvd_zero _, dvd_zero _, dvd_zero _⟩

private def unipEmbed {L : ℕ} (b₁ b₂ b₃ : ℤ) : siegelGamma0 L :=
  mkSiegelGamma0 (unipEmbedMat b₁ b₂ b₃) (unipEmbedMat_sp b₁ b₂ b₃)
    ⟨dvd_zero _, dvd_zero _, dvd_zero _, dvd_zero _⟩

end CongruenceSubgroup

/-! ### 2. Explicit $1 + q + q^2 + q^3$ Right-Coset Decomposition of $T(q)$ -/

section SpinorCosetDecomposition

/-- Index type for the $1 + q + q^2 + q^3$ right $\Gamma_0(L)$-cosets in
$\Gamma_0(L) \mathrm{diag}(1, 1, q, q) \Gamma_0(L)$, stratified by the four Siegel–Levi blocks
(`top`: $1$, `midInf`: $q$, `midShear`: $q^2$, `bot`: $q^3$). -/
inductive SpinorCosetIndex (q : ℕ) where
  /-- Upper diagonal stratum ($1$ coset): $\mathrm{diag}(q, q, 1, 1)$. -/
  | top
  /-- First middle stratum ($q$ cosets): $A = \mathrm{diag}(1, q)$, $D = \mathrm{diag}(q, 1)$. -/
  | midInf (b : Fin q)
  /-- Sheared middle stratum ($q^2$ cosets): $D_c = \bigl(\begin{smallmatrix} 1 & c \\ 0 & q
  \end{smallmatrix}\bigr)$, $0 \le c, b < q$. -/
  | midShear (c b : Fin q)
  /-- Lower symmetric unipotent stratum ($q^3$ cosets): $A = I_2$, $D = q I_2$,
  $B = \bigl(\begin{smallmatrix} b_1 & b_2 \\ b_2 & b_3 \end{smallmatrix}\bigr)$. -/
  | bot (b₁ b₂ b₃ : Fin q)
  deriving DecidableEq

/-- Canonical equivalence identifying `SpinorCosetIndex q` with the explicit four-stratum sum
`Unit ⊕ Fin q ⊕ (Fin q × Fin q) ⊕ (Fin q × Fin q × Fin q)`. -/
@[expose]
def spinorCosetIndexEquiv (q : ℕ) :
    SpinorCosetIndex q ≃ Unit ⊕ Fin q ⊕ (Fin q × Fin q) ⊕ (Fin q × Fin q × Fin q) where
  toFun
    | .top => Sum.inl ()
    | .midInf b => Sum.inr (Sum.inl b)
    | .midShear c b => Sum.inr (Sum.inr (Sum.inl (c, b)))
    | .bot b₁ b₂ b₃ => Sum.inr (Sum.inr (Sum.inr (b₁, b₂, b₃)))
  invFun
    | Sum.inl () => .top
    | Sum.inr (Sum.inl b) => .midInf b
    | Sum.inr (Sum.inr (Sum.inl (c, b))) => .midShear c b
    | Sum.inr (Sum.inr (Sum.inr (b₁, b₂, b₃))) => .bot b₁ b₂ b₃
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | b | ⟨c, b⟩ | ⟨b₁, b₂, b₃⟩ <;> rfl

/-- Evaluation of `(spinorCosetIndexEquiv q).symm` on the top stratum. -/
@[simp]
theorem spinorCosetIndexEquiv_symm_top (q : ℕ) :
    (spinorCosetIndexEquiv q).symm (Sum.inl ()) = .top := rfl

/-- Evaluation of `(spinorCosetIndexEquiv q).symm` on the `midInf` stratum. -/
@[simp]
theorem spinorCosetIndexEquiv_symm_midInf (q : ℕ) (b : Fin q) :
    (spinorCosetIndexEquiv q).symm (Sum.inr (Sum.inl b)) = .midInf b := rfl

/-- Evaluation of `(spinorCosetIndexEquiv q).symm` on the `midShear` stratum. -/
@[simp]
theorem spinorCosetIndexEquiv_symm_midShear (q : ℕ) (c b : Fin q) :
    (spinorCosetIndexEquiv q).symm (Sum.inr (Sum.inr (Sum.inl (c, b)))) = .midShear c b := rfl

/-- Evaluation of `(spinorCosetIndexEquiv q).symm` on the bottom stratum. -/
@[simp]
theorem spinorCosetIndexEquiv_symm_bot (q : ℕ) (b₁ b₂ b₃ : Fin q) :
    (spinorCosetIndexEquiv q).symm (Sum.inr (Sum.inr (Sum.inr (b₁, b₂, b₃)))) =
      .bot b₁ b₂ b₃ := rfl

instance instFintypeSpinorCosetIndex (q : ℕ) : Fintype (SpinorCosetIndex q) :=
  Fintype.ofEquiv _ (spinorCosetIndexEquiv q).symm

/-- Exact cardinality $1 + q + q^2 + q^3$ of the genus-$2$ Andrianov right-coset decomposition
for $T(q)$. -/
@[simp]
theorem card_spinorCosetIndex (q : ℕ) :
    Fintype.card (SpinorCosetIndex q) = 1 + q + q ^ 2 + q ^ 3 := by
  rw [Fintype.card_congr (spinorCosetIndexEquiv q)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Explicit upper-triangular integral $4 \times 4$ right-coset representative $R_\alpha$ for each
$\alpha \in \mathrm{SpinorCosetIndex}\;q$. -/
@[expose]
def spinorCosetRep (q : ℕ) : SpinorCosetIndex q → Matrix (Fin 4) (Fin 4) ℤ
  | .top =>
      !![(q : ℤ), 0, 0, 0; 0, (q : ℤ), 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  | .midInf b =>
      !![1, 0, (b.1 : ℤ), 0; 0, (q : ℤ), 0, 0; 0, 0, (q : ℤ), 0; 0, 0, 0, 1]
  | .midShear c b =>
      !![(q : ℤ), 0, 0, 0; -(c.1 : ℤ), 1, 0, (b.1 : ℤ); 0, 0, 1, (c.1 : ℤ); 0, 0, 0, (q : ℤ)]
  | .bot b₁ b₂ b₃ =>
      !![1, 0, (b₁.1 : ℤ), (b₂.1 : ℤ); 0, 1, (b₂.1 : ℤ), (b₃.1 : ℤ);
         0, 0, (q : ℤ), 0; 0, 0, 0, (q : ℤ)]

/-- Every right-coset representative `spinorCosetRep q α` is an integral symplectic similitude of
multiplier $q$ and has vanishing lower-left block (hence satisfies `IsSiegelGamma0Matrix L` for
every level $L$). -/
theorem spinorCosetRep_similitude (q L : ℕ) (α : SpinorCosetIndex q) :
    IsIntSympSimilitude (q : ℤ) (spinorCosetRep q α) ∧
      IsSiegelGamma0Matrix L (spinorCosetRep q α) := by
  cases α with
  | top | midInf _ | midShear _ _ | bot _ _ _ =>
    refine ⟨?_, by simp [IsSiegelGamma0Matrix, spinorCosetRep]⟩
    ext i j
    rw [sympPair_eq_mul_JFin]
    fin_cases i <;> fin_cases j <;> simp [sympPair, spinorCosetRep, JFin_two_entry]

private lemma exists_bezout_coprime {q L : ℕ} (hcop : Nat.Coprime q L) :
    ∃ u v : ℤ, (q : ℤ) * u - (L : ℤ) * v = 1 := by
  have hg : Int.gcd (q : ℤ) (L : ℤ) = 1 := by simpa [Int.gcd_natCast_natCast] using hcop
  refine ⟨Int.gcdA (q : ℤ) (L : ℤ), -Int.gcdB (q : ℤ) (L : ℤ), ?_⟩
  have h := Int.gcd_eq_gcd_ab (q : ℤ) (L : ℤ)
  rw [hg] at h
  push_cast at h
  linarith

private lemma sl2Embed02_diag_swap {d u v L : ℤ} (huv : d * u - L * v = 1) (x y : ℤ) :
    sl2Embed02Mat d v L u * Matrix.diagonal ![1, x, d, y] * sl2Embed02Mat (d * u) (-v) (-L) 1 =
      Matrix.diagonal ![d, x, 1, y] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Embed02Mat, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_four]
  · linear_combination d * huv
  · ring
  · ring
  · linear_combination huv

private lemma sl2Embed13_diag_swap {d u v L : ℤ} (huv : d * u - L * v = 1) (x y : ℤ) :
    sl2Embed13Mat d v L u * Matrix.diagonal ![x, 1, y, d] * sl2Embed13Mat (d * u) (-v) (-L) 1 =
      Matrix.diagonal ![x, d, y, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Embed13Mat, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_four]
  · linear_combination d * huv
  · ring
  · ring
  · linear_combination huv

/-- Every `spinorCosetRep q α` lies in the double coset
$\Gamma_0(L) \mathrm{diag}(1, 1, q, q) \Gamma_0(L)$ whenever $\gcd(q, L) = 1$. -/
theorem spinorCosetRep_mem_doubleCoset {q L : ℕ} (hcop : Nat.Coprime q L)
    (α : SpinorCosetIndex q) :
    InGamma0DoubleCoset L (heckeDiagT q) (spinorCosetRep q α) := by
  obtain ⟨u, v, huv⟩ := exists_bezout_coprime hcop
  have hdet1 : (q : ℤ) * u - v * (L : ℤ) = 1 := by linarith
  have hdet2 : (q : ℤ) * u * 1 - (-v) * (-(L : ℤ)) = 1 := by linarith
  have hL : (L : ℤ) ∣ (L : ℤ) := dvd_refl _
  have hnegL : (L : ℤ) ∣ -(L : ℤ) := dvd_neg.mpr (dvd_refl _)
  have h02 := sl2Embed02_diag_swap huv 1 (q : ℤ)
  have h13 := sl2Embed13_diag_swap huv 1 (q : ℤ)
  have h13' := sl2Embed13_diag_swap huv (q : ℤ) 1
  cases α with
  | top =>
    refine ⟨sl2Embed13 (q : ℤ) v (L : ℤ) u hdet1 hL * sl2Embed02 (q : ℤ) v (L : ℤ) u hdet1 hL,
      sl2Embed02 ((q : ℤ) * u) (-v) (-(L : ℤ)) 1 hdet2 hnegL *
        sl2Embed13 ((q : ℤ) * u) (-v) (-(L : ℤ)) 1 hdet2 hnegL, ?_⟩
    change sl2Embed13Mat (q : ℤ) v (L : ℤ) u * sl2Embed02Mat (q : ℤ) v (L : ℤ) u * heckeDiagT q *
      (sl2Embed02Mat ((q : ℤ) * u) (-v) (-(L : ℤ)) 1 *
        sl2Embed13Mat ((q : ℤ) * u) (-v) (-(L : ℤ)) 1) = spinorCosetRep q .top
    calc sl2Embed13Mat (q : ℤ) v (L : ℤ) u * sl2Embed02Mat (q : ℤ) v (L : ℤ) u * heckeDiagT q *
          (sl2Embed02Mat ((q : ℤ) * u) (-v) (-(L : ℤ)) 1 *
            sl2Embed13Mat ((q : ℤ) * u) (-v) (-(L : ℤ)) 1)
        = sl2Embed13Mat (q : ℤ) v (L : ℤ) u *
            (sl2Embed02Mat (q : ℤ) v (L : ℤ) u * heckeDiagT q *
              sl2Embed02Mat ((q : ℤ) * u) (-v) (-(L : ℤ)) 1) *
            sl2Embed13Mat ((q : ℤ) * u) (-v) (-(L : ℤ)) 1 := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal ![(q : ℤ), (q : ℤ), 1, 1] := by
            rw [show heckeDiagT q = Matrix.diagonal ![1, 1, (q : ℤ), (q : ℤ)] from rfl, h02, h13']
      _ = spinorCosetRep q .top := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [spinorCosetRep]
  | midInf b =>
    refine ⟨sl2Embed13 (q : ℤ) v (L : ℤ) u hdet1 hL,
      sl2Embed13 ((q : ℤ) * u) (-v) (-(L : ℤ)) 1 hdet2 hnegL * unipEmbed (b.1 : ℤ) 0 0, ?_⟩
    change sl2Embed13Mat (q : ℤ) v (L : ℤ) u * heckeDiagT q *
      (sl2Embed13Mat ((q : ℤ) * u) (-v) (-(L : ℤ)) 1 * unipEmbedMat (b.1 : ℤ) 0 0) = _
    rw [← Matrix.mul_assoc,
      show heckeDiagT q = Matrix.diagonal ![1, 1, (q : ℤ), (q : ℤ)] from rfl, h13]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unipEmbedMat, spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four]
  | midShear c b =>
    have hdetL : (1 : ℤ) * 1 - 0 * (-(c.1 : ℤ)) = 1 := by ring
    refine ⟨sl2Embed02 (q : ℤ) v (L : ℤ) u hdet1 hL,
      sl2Embed02 ((q : ℤ) * u) (-v) (-(L : ℤ)) 1 hdet2 hnegL *
        (unipEmbed 0 0 (b.1 : ℤ) * leviEmbed 1 0 (-(c.1 : ℤ)) 1 hdetL), ?_⟩
    change sl2Embed02Mat (q : ℤ) v (L : ℤ) u * heckeDiagT q *
      (sl2Embed02Mat ((q : ℤ) * u) (-v) (-(L : ℤ)) 1 *
        (unipEmbedMat 0 0 (b.1 : ℤ) * leviEmbedMat 1 0 (-(c.1 : ℤ)) 1)) = _
    rw [← Matrix.mul_assoc,
      show heckeDiagT q = Matrix.diagonal ![1, 1, (q : ℤ), (q : ℤ)] from rfl, h02]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unipEmbedMat, leviEmbedMat, spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four]
  | bot b₁ b₂ b₃ =>
    refine ⟨1, unipEmbed (b₁.1 : ℤ) (b₂.1 : ℤ) (b₃.1 : ℤ), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unipEmbed, unipEmbedMat, heckeDiagT, spinorCosetRep, Matrix.mul_apply,
        Fin.sum_univ_four]

private lemma fin_eq_of_dvd_sub {q : ℕ} {a b : Fin q} (h : (q : ℤ) ∣ (a.1 : ℤ) - (b.1 : ℤ)) :
    a = b := by
  apply Fin.ext
  obtain ⟨k, hk⟩ := h
  have ha : (a.1 : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr a.2
  have hb : (b.1 : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr b.2
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

private lemma dvd_sympPair_of_rightCoset {q L : ℕ} {α β : SpinorCosetIndex q}
    (h : InGamma0RightCoset L (spinorCosetRep q β) (spinorCosetRep q α)) (i j : Fin 4) :
    (q : ℤ) ∣ sympPair (spinorCosetRep q α i) (spinorCosetRep q β j) := by
  rw [← sympPair_eq_mul_JFin]
  rcases h with ⟨γ, hγ⟩
  have hβ := (spinorCosetRep_similitude q L β).1
  have heq : spinorCosetRep q α * TauCeti.JFin 2 ℤ * (spinorCosetRep q β)ᵀ =
      (q : ℤ) • ((γ.1.1 : Matrix (Fin 4) (Fin 4) ℤ) * TauCeti.JFin 2 ℤ) := by
    calc spinorCosetRep q α * TauCeti.JFin 2 ℤ * (spinorCosetRep q β)ᵀ
        = (γ.1.1 : Matrix (Fin 4) (Fin 4) ℤ) *
            (spinorCosetRep q β * TauCeti.JFin 2 ℤ * (spinorCosetRep q β)ᵀ) := by
            simp only [← hγ, Matrix.mul_assoc]
      _ = (q : ℤ) • ((γ.1.1 : Matrix (Fin 4) (Fin 4) ℤ) * TauCeti.JFin 2 ℤ) := by
            rw [hβ, Matrix.mul_smul]
  rw [heq, Matrix.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

private lemma spinor_no_rc {q L : ℕ} (hq : 2 ≤ q) {α β : SpinorCosetIndex q}
    (h : InGamma0RightCoset L (spinorCosetRep q β) (spinorCosetRep q α)) (i j : Fin 4)
    (heq : sympPair (spinorCosetRep q α i) (spinorCosetRep q β j) = 1) : False := by
  have hd := dvd_sympPair_of_rightCoset h i j
  rw [heq] at hd
  have := Int.le_of_dvd zero_lt_one hd
  omega

/-- **Pairwise Disjointness of the $1 + q + q^2 + q^3$ Right $\Gamma_0(L)$-Cosets**: distinct
indices in `SpinorCosetIndex q` define disjoint right $\Gamma_0(L)$-cosets for every $q \ge 2$. -/
theorem spinorCosetRep_rightCoset_disjoint {q L : ℕ} (hq : 2 ≤ q)
    {α β : SpinorCosetIndex q}
    (h : InGamma0RightCoset L (spinorCosetRep q β) (spinorCosetRep q α)) :
    α = β := by
  have hsym := inGamma0RightCoset_symm h
  cases α with
  | top =>
    cases β with
    | top => rfl
    | midInf _ | bot _ _ _ =>
      exact (spinor_no_rc hq h 2 0 (by simp [sympPair, spinorCosetRep])).elim
    | midShear _ _ => exact (spinor_no_rc hq h 3 1 (by simp [sympPair, spinorCosetRep])).elim
  | midInf b₁ =>
    cases β with
    | top => exact (spinor_no_rc hq hsym 2 0 (by simp [sympPair, spinorCosetRep])).elim
    | midInf b₂ =>
      have hb : b₁ = b₂ := fin_eq_of_dvd_sub (by
        simpa [sympPair, spinorCosetRep, sub_eq_add_neg, add_comm] using
          dvd_sympPair_of_rightCoset h 0 0)
      subst hb; rfl
    | midShear _ _ | bot _ _ _ =>
      exact (spinor_no_rc hq h 3 1 (by simp [sympPair, spinorCosetRep])).elim
  | midShear c₁ b₁ =>
    cases β with
    | top | midInf _ => exact (spinor_no_rc hq hsym 3 1 (by simp [sympPair, spinorCosetRep])).elim
    | midShear c₂ b₂ =>
      have hc_eq : c₁ = c₂ := fin_eq_of_dvd_sub (by
        simpa [sympPair, spinorCosetRep, sub_eq_add_neg] using
          dvd_sympPair_of_rightCoset h 1 2)
      subst hc_eq
      have hb : b₁ = b₂ := fin_eq_of_dvd_sub (by
        simpa [sympPair, spinorCosetRep, sub_eq_add_neg, add_comm] using
          dvd_sympPair_of_rightCoset h 1 1)
      subst hb; rfl
    | bot _ _ _ => exact (spinor_no_rc hq h 2 0 (by simp [sympPair, spinorCosetRep])).elim
  | bot a₁ a₂ a₃ =>
    cases β with
    | top | midShear _ _ =>
      exact (spinor_no_rc hq hsym 2 0 (by simp [sympPair, spinorCosetRep])).elim
    | midInf _ => exact (spinor_no_rc hq hsym 3 1 (by simp [sympPair, spinorCosetRep])).elim
    | bot b₁ b₂ b₃ =>
      have h1 : a₁ = b₁ := fin_eq_of_dvd_sub (by
        simpa [sympPair, spinorCosetRep, sub_eq_add_neg, add_comm] using
          dvd_sympPair_of_rightCoset h 0 0)
      have h2 : a₂ = b₂ := fin_eq_of_dvd_sub (by
        simpa [sympPair, spinorCosetRep, sub_eq_add_neg, add_comm] using
          dvd_sympPair_of_rightCoset h 0 1)
      have h3 : a₃ = b₃ := fin_eq_of_dvd_sub (by
        simpa [sympPair, spinorCosetRep, sub_eq_add_neg, add_comm] using
          dvd_sympPair_of_rightCoset h 1 1)
      subst h1; subst h2; subst h3; rfl

/-- **Sharpness at $q = 1$**: the hypothesis $2 \le q$ in `spinorCosetRep_rightCoset_disjoint` is
sharp, since `.top ≠ .bot 0 0 0` at $q = 1$ yet both yield the identity matrix $I_4$. -/
theorem spinorCosetRep_disjoint_fails_at_one :
    (SpinorCosetIndex.top : SpinorCosetIndex 1) ≠ SpinorCosetIndex.bot 0 0 0 ∧
      spinorCosetRep 1 .top = spinorCosetRep 1 (.bot 0 0 0) := by
  refine ⟨by decide, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma exists_pivot_pair {K : Type*} [Field K] {v₀ v₁ : Fin 4 → K}
    (hind : ∀ s₀ s₁ : K, s₀ • v₀ + s₁ • v₁ = 0 → s₀ = 0 ∧ s₁ = 0)
    (k : Fin 4) (hk : v₀ k ≠ 0 ∨ v₁ k ≠ 0) :
    ∃ (p₀ p₁ q₀ q₁ : K),
      (p₀ • v₀ + p₁ • v₁) k = 1 ∧ (q₀ • v₀ + q₁ • v₁) k = 0 ∧ q₀ • v₀ + q₁ • v₁ ≠ 0 ∧
      ∀ j : Fin 4, v₀ j * v₁ k - v₀ k * v₁ j = 0 → (q₀ • v₀ + q₁ • v₁) j = 0 := by
  rcases hk with h0k | h1k
  · refine ⟨(v₀ k)⁻¹, 0, -(v₁ k * (v₀ k)⁻¹), 1, ?_, ?_, ?_, fun j hj ↦ ?_⟩
    · simp [inv_mul_cancel₀ h0k]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      rw [neg_mul, mul_assoc, inv_mul_cancel₀ h0k, mul_one, neg_add_cancel]
    · intro hw; exact one_ne_zero (hind _ _ hw).2
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      have hmul : (-(v₁ k * (v₀ k)⁻¹) * v₀ j + v₁ j) * v₀ k = 0 := by
        have : (-(v₁ k * (v₀ k)⁻¹) * v₀ j + v₁ j) * v₀ k =
            -(v₁ k * v₀ j * ((v₀ k)⁻¹ * v₀ k)) + v₁ j * v₀ k := by ring
        rw [this, inv_mul_cancel₀ h0k]; linear_combination -hj
      exact (mul_eq_zero.mp hmul).resolve_right h0k
  · refine ⟨0, (v₁ k)⁻¹, 1, -(v₀ k * (v₁ k)⁻¹), ?_, ?_, ?_, fun j hj ↦ ?_⟩
    · simp [inv_mul_cancel₀ h1k]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      rw [neg_mul, mul_assoc, inv_mul_cancel₀ h1k, mul_one, add_neg_cancel]
    · intro hw; exact one_ne_zero (hind _ _ hw).1
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      have hmul : (v₀ j + -(v₀ k * (v₁ k)⁻¹) * v₁ j) * v₁ k = 0 := by
        have : (v₀ j + -(v₀ k * (v₁ k)⁻¹) * v₁ j) * v₁ k =
            v₀ j * v₁ k - v₀ k * v₁ j * ((v₁ k)⁻¹ * v₁ k) := by ring
        rw [this, inv_mul_cancel₀ h1k]; linear_combination hj
      exact (mul_eq_zero.mp hmul).resolve_right h1k

private lemma exists_cosetRep_orth_mod_prime {q : ℕ} [Fact q.Prime]
    (v₀ v₁ : Fin 4 → ZMod q) (hiso : sympPair v₀ v₁ = 0)
    (hind : ∀ s₀ s₁ : ZMod q, s₀ • v₀ + s₁ • v₁ = 0 → s₀ = 0 ∧ s₁ = 0) :
    ∃ α : SpinorCosetIndex q,
      ∀ j : Fin 4,
        sympPair v₀ (((spinorCosetRep q α).map (Int.castRingHom (ZMod q))) j) = 0 ∧
        sympPair v₁ (((spinorCosetRep q α).map (Int.castRingHom (ZMod q))) j) = 0 := by
  have horth_lin : ∀ (s₀ s₁ : ZMod q),
      sympPair v₀ (s₀ • v₀ + s₁ • v₁) = 0 ∧ sympPair v₁ (s₀ • v₀ + s₁ • v₁) = 0 := fun s₀ s₁ ↦
    ⟨by simpa using sympPair_lin_comb hiso 1 0 s₀ s₁,
      by simpa using sympPair_lin_comb hiso 0 1 s₀ s₁⟩
  have hzero_vec : ∀ u : Fin 4 → ZMod q, sympPair u (0 : Fin 4 → ZMod q) = 0 := fun u ↦ by
    unfold sympPair; simp
  set d : ZMod q := v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0
  by_cases hd : d ≠ 0
  · set w₀ : Fin 4 → ZMod q := (d⁻¹ * v₁ 1) • v₀ + (-(d⁻¹ * v₀ 1)) • v₁
    set w₁ : Fin 4 → ZMod q := (-(d⁻¹ * v₁ 0)) • v₀ + (d⁻¹ * v₀ 0) • v₁
    have hw₀0 : w₀ 0 = 1 := by
      simp only [w₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : d⁻¹ * v₁ 1 * v₀ 0 + -(d⁻¹ * v₀ 1) * v₁ 0 = d⁻¹ * d := by dsimp only [d]; ring
      rw [this, inv_mul_cancel₀ hd]
    have hw₀1 : w₀ 1 = 0 := by simp only [w₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hw₁0 : w₁ 0 = 0 := by simp only [w₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hw₁1 : w₁ 1 = 1 := by
      simp only [w₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : -(d⁻¹ * v₁ 0) * v₀ 1 + d⁻¹ * v₀ 0 * v₁ 1 = d⁻¹ * d := by dsimp only [d]; ring
      rw [this, inv_mul_cancel₀ hd]
    have hw_sym : w₁ 2 = w₀ 3 := by
      have hw_iso : sympPair w₀ w₁ = 0 := sympPair_lin_comb hiso _ _ _ _
      unfold sympPair at hw_iso; rw [hw₀0, hw₀1, hw₁0, hw₁1] at hw_iso; linear_combination -hw_iso
    let b₁ : Fin q := ⟨(w₀ 2).val, ZMod.val_lt _⟩
    let b₂ : Fin q := ⟨(w₀ 3).val, ZMod.val_lt _⟩
    let b₃ : Fin q := ⟨(w₁ 3).val, ZMod.val_lt _⟩
    refine ⟨.bot b₁ b₂ b₃, fun j ↦ ?_⟩
    have hr0 : ((spinorCosetRep q (.bot b₁ b₂ b₃)).map (Int.castRingHom (ZMod q))) 0 = w₀ := by
      ext k; fin_cases k <;> simp [spinorCosetRep, b₁, b₂, hw₀0, hw₀1]
    have hr1 : ((spinorCosetRep q (.bot b₁ b₂ b₃)).map (Int.castRingHom (ZMod q))) 1 = w₁ := by
      ext k; fin_cases k <;> simp [spinorCosetRep, b₂, b₃, hw₁0, hw₁1, hw_sym]
    have hr2 : ((spinorCosetRep q (.bot b₁ b₂ b₃)).map (Int.castRingHom (ZMod q))) 2 = 0 := by
      ext k; fin_cases k <;> simp [spinorCosetRep]
    have hr3 : ((spinorCosetRep q (.bot b₁ b₂ b₃)).map (Int.castRingHom (ZMod q))) 3 = 0 := by
      ext k; fin_cases k <;> simp [spinorCosetRep]
    match j with
    | 0 => rw [hr0]; exact horth_lin _ _
    | 1 => rw [hr1]; exact horth_lin _ _
    | 2 => rw [hr2]; exact ⟨hzero_vec v₀, hzero_vec v₁⟩
    | 3 => rw [hr3]; exact ⟨hzero_vec v₀, hzero_vec v₁⟩
  · push Not at hd
    by_cases h1 : v₀ 1 ≠ 0 ∨ v₁ 1 ≠ 0
    · obtain ⟨p₀, p₁, q₀, q₁, hu1, hw1, hwne, hdet0⟩ := exists_pivot_pair hind 1 h1
      have hw0 : (q₀ • v₀ + q₁ • v₁) 0 = 0 := hdet0 0 hd
      set u : Fin 4 → ZMod q := p₀ • v₀ + p₁ • v₁
      set w : Fin 4 → ZMod q := q₀ • v₀ + q₁ • v₁
      set cZ : ZMod q := -(u 0)
      have hw3 : w 3 = cZ * w 2 := by
        have huw : sympPair u w = 0 := sympPair_lin_comb hiso _ _ _ _
        unfold sympPair at huw; rw [hw0, hw1, hu1] at huw; dsimp only [cZ]; linear_combination -huw
      have hw2_ne : w 2 ≠ 0 := fun hw20 ↦ hwne (by
        ext k; fin_cases k <;> simp [hw0, hw1, hw20, hw3])
      set w' : Fin 4 → ZMod q := ((w 2)⁻¹ * q₀) • v₀ + ((w 2)⁻¹ * q₁) • v₁
      set u' : Fin 4 → ZMod q :=
        (p₀ - u 2 * ((w 2)⁻¹ * q₀)) • v₀ + (p₁ - u 2 * ((w 2)⁻¹ * q₁)) • v₁
      have hw'_eq : w' = (w 2)⁻¹ • w := by ext k; simp [w', w, mul_add, mul_assoc]
      have hu'_eq : u' = u + (-(u 2)) • w' := by
        ext k; simp only [u', w', u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      let cF : Fin q := ⟨cZ.val, ZMod.val_lt _⟩
      let bF : Fin q := ⟨(u' 3).val, ZMod.val_lt _⟩
      refine ⟨.midShear cF bF, fun j ↦ ?_⟩
      have hr0 : ((spinorCosetRep q (.midShear cF bF)).map (Int.castRingHom (ZMod q))) 0 = 0 := by
        ext k; fin_cases k <;> simp [spinorCosetRep]
      have hr1 : ((spinorCosetRep q (.midShear cF bF)).map (Int.castRingHom (ZMod q))) 1 = u' := by
        ext k; fin_cases k
        · simp [spinorCosetRep, cF, hu'_eq, hw'_eq, hw0, cZ]
        · simp [spinorCosetRep, hu'_eq, hw'_eq, hw1, hu1]
        · simp [spinorCosetRep, hu'_eq, hw'_eq, inv_mul_cancel₀ hw2_ne]
        · simp [spinorCosetRep, bF]
      have hr2 : ((spinorCosetRep q (.midShear cF bF)).map (Int.castRingHom (ZMod q))) 2 = w' := by
        ext k; fin_cases k
        · simp [spinorCosetRep, hw'_eq, hw0]
        · simp [spinorCosetRep, hw'_eq, hw1]
        · simp [spinorCosetRep, hw'_eq, inv_mul_cancel₀ hw2_ne]
        · have hcw : (w 2)⁻¹ * (cZ * w 2) = cZ := by
            rw [mul_left_comm, inv_mul_cancel₀ hw2_ne, mul_one]
          simp [spinorCosetRep, cF, hw'_eq, hw3, hcw]
      have hr3 : ((spinorCosetRep q (.midShear cF bF)).map (Int.castRingHom (ZMod q))) 3 = 0 := by
        ext k; fin_cases k <;> simp [spinorCosetRep]
      match j with
      | 0 => rw [hr0]; exact ⟨hzero_vec v₀, hzero_vec v₁⟩
      | 1 => rw [hr1]; exact horth_lin _ _
      | 2 => rw [hr2]; exact horth_lin _ _
      | 3 => rw [hr3]; exact ⟨hzero_vec v₀, hzero_vec v₁⟩
    · push Not at h1; rcases h1 with ⟨hv01, hv11⟩
      by_cases h0 : v₀ 0 ≠ 0 ∨ v₁ 0 ≠ 0
      · obtain ⟨p₀, p₁, q₀, q₁, hu0, hw0, hwne, _⟩ := exists_pivot_pair hind 0 h0
        set u : Fin 4 → ZMod q := p₀ • v₀ + p₁ • v₁
        set w : Fin 4 → ZMod q := q₀ • v₀ + q₁ • v₁
        have hu1 : u 1 = 0 := by simp [u, hv01, hv11]
        have hw1 : w 1 = 0 := by simp [w, hv01, hv11]
        have hw2 : w 2 = 0 := by
          have huw : sympPair u w = 0 := sympPair_lin_comb hiso _ _ _ _
          unfold sympPair at huw; rw [hu0, hu1, hw0, hw1] at huw; linear_combination -huw
        have hw3_ne : w 3 ≠ 0 := fun hw30 ↦ hwne (by
          ext k; fin_cases k <;> simp [hw0, hw1, hw2, hw30])
        set w' : Fin 4 → ZMod q := ((w 3)⁻¹ * q₀) • v₀ + ((w 3)⁻¹ * q₁) • v₁
        set u' : Fin 4 → ZMod q :=
          (p₀ - u 3 * ((w 3)⁻¹ * q₀)) • v₀ + (p₁ - u 3 * ((w 3)⁻¹ * q₁)) • v₁
        have hw'_eq : w' = (w 3)⁻¹ • w := by ext k; simp [w', w, mul_add, mul_assoc]
        have hu'_eq : u' = u + (-(u 3)) • w' := by
          ext k; simp only [u', w', u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        let bF : Fin q := ⟨(u' 2).val, ZMod.val_lt _⟩
        refine ⟨.midInf bF, fun j ↦ ?_⟩
        have hr0 : ((spinorCosetRep q (.midInf bF)).map (Int.castRingHom (ZMod q))) 0 = u' := by
          ext k; fin_cases k
          · simp [spinorCosetRep, hu'_eq, hw'_eq, hw0, hu0]
          · simp [spinorCosetRep, hu'_eq, hw'_eq, hw1, hu1]
          · simp [spinorCosetRep, bF]
          · simp [spinorCosetRep, hu'_eq, hw'_eq, inv_mul_cancel₀ hw3_ne]
        have hr1 : ((spinorCosetRep q (.midInf bF)).map (Int.castRingHom (ZMod q))) 1 = 0 := by
          ext k; fin_cases k <;> simp [spinorCosetRep]
        have hr2 : ((spinorCosetRep q (.midInf bF)).map (Int.castRingHom (ZMod q))) 2 = 0 := by
          ext k; fin_cases k <;> simp [spinorCosetRep]
        have hr3 : ((spinorCosetRep q (.midInf bF)).map (Int.castRingHom (ZMod q))) 3 = w' := by
          ext k; fin_cases k
          · simp [spinorCosetRep, hw'_eq, hw0]
          · simp [spinorCosetRep, hw'_eq, hw1]
          · simp [spinorCosetRep, hw'_eq, hw2]
          · simp [spinorCosetRep, hw'_eq, inv_mul_cancel₀ hw3_ne]
        match j with
        | 0 => rw [hr0]; exact horth_lin _ _
        | 1 => rw [hr1]; exact ⟨hzero_vec v₀, hzero_vec v₁⟩
        | 2 => rw [hr2]; exact ⟨hzero_vec v₀, hzero_vec v₁⟩
        | 3 => rw [hr3]; exact horth_lin _ _
      · push Not at h0; rcases h0 with ⟨hv00, hv10⟩
        refine ⟨.top, fun j ↦ ?_⟩
        fin_cases j <;> simp [sympPair, spinorCosetRep, hv00, hv01, hv10, hv11]

private lemma spinorCosetRep_topLeft_cancel_mod {q L : ℕ} (hcop : Nat.Coprime q L)
    (α : SpinorCosetIndex q) (X : Matrix (Fin 4) (Fin 4) ℤ)
    (hXM : IsSiegelGamma0Matrix L (X * spinorCosetRep q α)) :
    IsSiegelGamma0Matrix L X := by
  obtain ⟨u, v, huv⟩ := exists_bezout_coprime hcop
  have hcopZ : IsCoprime (q : ℤ) (L : ℤ) := ⟨u, -v, by linear_combination huv⟩
  rcases hXM with ⟨h20, h21, h30, h31⟩
  cases α with
  | top =>
    have h20' : (L : ℤ) ∣ X 2 0 * (q : ℤ) := by
      simpa [spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four] using h20
    have h21' : (L : ℤ) ∣ X 2 1 * (q : ℤ) := by
      simpa [spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four] using h21
    have h30' : (L : ℤ) ∣ X 3 0 * (q : ℤ) := by
      simpa [spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four] using h30
    have h31' : (L : ℤ) ∣ X 3 1 * (q : ℤ) := by
      simpa [spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four] using h31
    exact ⟨hcopZ.symm.dvd_of_dvd_mul_right h20', hcopZ.symm.dvd_of_dvd_mul_right h21',
      hcopZ.symm.dvd_of_dvd_mul_right h30', hcopZ.symm.dvd_of_dvd_mul_right h31'⟩
  | midInf b =>
    have h20' : (L : ℤ) ∣ X 2 0 := by
      simpa [spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four] using h20
    have h21' : (L : ℤ) ∣ X 2 1 * (q : ℤ) := by
      simpa [spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four] using h21
    have h30' : (L : ℤ) ∣ X 3 0 := by
      simpa [spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four] using h30
    have h31' : (L : ℤ) ∣ X 3 1 * (q : ℤ) := by
      simpa [spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four] using h31
    exact ⟨h20', hcopZ.symm.dvd_of_dvd_mul_right h21', h30', hcopZ.symm.dvd_of_dvd_mul_right h31'⟩
  | midShear c b =>
    have h21' : (L : ℤ) ∣ X 2 1 := by
      simpa [spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four] using h21
    have h31' : (L : ℤ) ∣ X 3 1 := by
      simpa [spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four] using h31
    have h20a : (L : ℤ) ∣ X 2 0 * (q : ℤ) + -(X 2 1 * (c.1 : ℤ)) := by
      simpa [spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four] using h20
    have h30a : (L : ℤ) ∣ X 3 0 * (q : ℤ) + -(X 3 1 * (c.1 : ℤ)) := by
      simpa [spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four] using h30
    have h20' : (L : ℤ) ∣ X 2 0 * (q : ℤ) := by
      simpa [sub_eq_add_neg, add_assoc] using dvd_add h20a (dvd_mul_of_dvd_left h21' (c.1 : ℤ))
    have h30' : (L : ℤ) ∣ X 3 0 * (q : ℤ) := by
      simpa [sub_eq_add_neg, add_assoc] using dvd_add h30a (dvd_mul_of_dvd_left h31' (c.1 : ℤ))
    exact ⟨hcopZ.symm.dvd_of_dvd_mul_right h20', h21', hcopZ.symm.dvd_of_dvd_mul_right h30', h31'⟩
  | bot b₁ b₂ b₃ =>
    exact ⟨by simpa [spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four] using h20,
      by simpa [spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four] using h21,
      by simpa [spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four] using h30,
      by simpa [spinorCosetRep, Matrix.mul_apply, Fin.sum_univ_four] using h31⟩

/-- **Complete Genus-$2$ Andrianov Double-Coset Decomposition Theorem** (Andrianov 1974,
Lemma 1.3.1; 1987, Lemma 3.3.2 & Prop. 3.3.34): for every prime $q$ and level $L$ with
$\gcd(q, L) = 1$, every matrix $M \in \Gamma_0(L) \mathrm{diag}(1, 1, q, q) \Gamma_0(L)$ belongs to
a **unique** right $\Gamma_0(L)$-coset among the $1 + q + q^2 + q^3$ representatives
`spinorCosetRep q α`. -/
theorem existsUnique_spinorCosetRep_of_mem_doubleCoset {q L : ℕ} (hq : q.Prime)
    (hcop : Nat.Coprime q L) {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hM : InGamma0DoubleCoset L (heckeDiagT q) M) :
    ∃! α : SpinorCosetIndex q, InGamma0RightCoset L (spinorCosetRep q α) M := by
  have _ : Fact q.Prime := ⟨hq⟩
  rcases hM with ⟨γ₁, γ₂, rfl⟩
  set G₁ : Matrix (Fin 4) (Fin 4) ℤ := γ₁.1.1.val
  set G₂ : Matrix (Fin 4) (Fin 4) ℤ := γ₂.1.1.val
  set M : Matrix (Fin 4) (Fin 4) ℤ := G₁ * heckeDiagT q * G₂
  set G₂q : Matrix (Fin 4) (Fin 4) (ZMod q) := G₂.map (Int.castRingHom (ZMod q))
  have hG₂_sp : G₂ * TauCeti.JFin 2 ℤ * G₂ᵀ = TauCeti.JFin 2 ℤ :=
    (TauCeti.GLSymplecticFin.mem_iff (m := 2) (R := ℤ) (M := γ₂.1.1)).mp γ₂.1.2
  have hG₂q_sp : G₂q * TauCeti.JFin 2 (ZMod q) * G₂qᵀ = TauCeti.JFin 2 (ZMod q) := by
    have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℤ ↦ X.map (Int.castRingHom (ZMod q))) hG₂_sp
    rwa [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, TauCeti.JFin_map] at h
  have hiso : sympPair (G₂q 0) (G₂q 1) = 0 := by
    rw [← sympPair_eq_mul_JFin, hG₂q_sp, JFin_two_entry]; simp
  have hind : ∀ s₀ s₁ : ZMod q, s₀ • (G₂q 0) + s₁ • (G₂q 1) = 0 → s₀ = 0 ∧ s₁ = 0 := by
    intro s₀ s₁ hlin
    set r : Fin 4 → ZMod q := ![s₀, s₁, 0, 0]
    have hrG : r ᵥ* G₂q = 0 := by
      ext k
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, r, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, Pi.zero_apply]
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hlin k
    have hG₂inv : G₂q * (-(TauCeti.JFin 2 (ZMod q) * G₂qᵀ * TauCeti.JFin 2 (ZMod q))) = 1 := by
      calc G₂q * (-(TauCeti.JFin 2 (ZMod q) * G₂qᵀ * TauCeti.JFin 2 (ZMod q)))
          = -((G₂q * TauCeti.JFin 2 (ZMod q) * G₂qᵀ) * TauCeti.JFin 2 (ZMod q)) := by
              simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = 1 := by rw [hG₂q_sp, TauCeti.JFin_mul_self, neg_neg]
    have hr0 : r = 0 := by
      calc r = r ᵥ* (1 : Matrix (Fin 4) (Fin 4) (ZMod q)) := (Matrix.vecMul_one r).symm
        _ = (r ᵥ* G₂q) ᵥ* (-(TauCeti.JFin 2 (ZMod q) * G₂qᵀ * TauCeti.JFin 2 (ZMod q))) := by
              rw [← hG₂inv, Matrix.vecMul_vecMul]
        _ = 0 := by rw [hrG, Matrix.zero_vecMul]
    exact ⟨by simpa [r] using congrFun hr0 0, by simpa [r] using congrFun hr0 1⟩
  obtain ⟨α, hα⟩ := exists_cosetRep_orth_mod_prime (G₂q 0) (G₂q 1) hiso hind
  have hexist : InGamma0RightCoset L (spinorCosetRep q α) M := by
    set R : Matrix (Fin 4) (Fin 4) ℤ := spinorCosetRep q α
    set Rq : Matrix (Fin 4) (Fin 4) (ZMod q) := R.map (Int.castRingHom (ZMod q))
    set Mq : Matrix (Fin 4) (Fin 4) (ZMod q) := M.map (Int.castRingHom (ZMod q))
    have hMR_zero : Mq * TauCeti.JFin 2 (ZMod q) * Rqᵀ = 0 := by
      have hDq : (heckeDiagT q).map (Int.castRingHom (ZMod q)) =
          Matrix.diagonal ![(1 : ZMod q), 1, 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [heckeDiagT]
      have hDG : (heckeDiagT q).map (Int.castRingHom (ZMod q)) * G₂q *
          TauCeti.JFin 2 (ZMod q) * Rqᵀ = 0 := by
        ext i j
        rw [Matrix.mul_assoc ((heckeDiagT q).map _), Matrix.mul_assoc ((heckeDiagT q).map _),
          hDq, Matrix.diagonal_mul]
        match i with
        | 0 =>
          simp only [Matrix.cons_val_zero, one_mul, Matrix.zero_apply]
          rw [sympPair_eq_mul_JFin]; exact (hα j).1
        | 1 =>
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, Matrix.zero_apply]
          rw [sympPair_eq_mul_JFin]; exact (hα j).2
        | 2 => simp
        | 3 => simp
      have hMq_eq : Mq = G₁.map (Int.castRingHom (ZMod q)) *
          ((heckeDiagT q).map (Int.castRingHom (ZMod q)) * G₂q) := by
        simp only [Mq, M, G₂q, Matrix.map_mul, Matrix.mul_assoc]
      rw [hMq_eq, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc ((heckeDiagT q).map _ * G₂q), hDG, Matrix.mul_zero]
    set Y : Matrix (Fin 4) (Fin 4) ℤ := -(M * TauCeti.JFin 2 ℤ * Rᵀ * TauCeti.JFin 2 ℤ)
    have hY_dvd : ∀ i j : Fin 4, (q : ℤ) ∣ Y i j := fun i j ↦ by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hmap_neg : ∀ A : Matrix (Fin 4) (Fin 4) ℤ,
          (-A).map (Int.castRingHom (ZMod q)) = -(A.map (Int.castRingHom (ZMod q))) := fun A ↦ by
        ext r s; simp
      have hYq : Y.map (Int.castRingHom (ZMod q)) = 0 := by
        dsimp only [Y]
        rw [hmap_neg, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
          TauCeti.JFin_map]
        change -(Mq * TauCeti.JFin 2 (ZMod q) * Rqᵀ * TauCeti.JFin 2 (ZMod q)) = 0
        rw [hMR_zero, Matrix.zero_mul, neg_zero]
      exact congrFun (congrFun hYq i) j
    set X : Matrix (Fin 4) (Fin 4) ℤ := Y.map fun z ↦ z / (q : ℤ)
    have hqX : (q : ℤ) • X = Y := by
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, X, Matrix.map_apply]
      exact Int.mul_ediv_cancel' (hY_dvd i j)
    have hq_ne : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne_zero
    have hRT_sim : Rᵀ * TauCeti.JFin 2 ℤ * R = (q : ℤ) • TauCeti.JFin 2 ℤ :=
      isIntSympSimilitude_transpose hq_ne (spinorCosetRep_similitude q L α).1
    have hXR : X * R = M := by
      have hmul : (q : ℤ) • (X * R) = (q : ℤ) • M := by
        rw [← Matrix.smul_mul, hqX]
        calc Y * R
            = -(M * TauCeti.JFin 2 ℤ * (Rᵀ * TauCeti.JFin 2 ℤ * R)) := by
                simp only [Y, Matrix.neg_mul, Matrix.mul_assoc]
          _ = -((q : ℤ) • (M * (TauCeti.JFin 2 ℤ * TauCeti.JFin 2 ℤ))) := by
                rw [hRT_sim, Matrix.mul_smul, Matrix.mul_assoc]
          _ = (q : ℤ) • M := by rw [TauCeti.JFin_mul_self, Matrix.mul_neg, Matrix.mul_one,
                smul_neg, neg_neg]
      ext i j; exact mul_left_cancel₀ hq_ne (congrFun (congrFun hmul i) j)
    have hM_sim : IsIntSympSimilitude (q : ℤ) M := by
      have hG₁_sp : IsIntSympSimilitude 1 G₁ := by
        rw [IsIntSympSimilitude, one_smul]
        exact (TauCeti.GLSymplecticFin.mem_iff (m := 2) (R := ℤ) (M := γ₁.1.1)).mp γ₁.1.2
      have hG₂_sp' : IsIntSympSimilitude 1 G₂ := by
        rw [IsIntSympSimilitude, one_smul]; exact hG₂_sp
      simpa only [one_mul, mul_one] using isIntSympSimilitude_mul
        (isIntSympSimilitude_mul hG₁_sp (isIntSympSimilitude_heckeDiagT q)) hG₂_sp'
    have hX_sp : X * TauCeti.JFin 2 ℤ * Xᵀ = TauCeti.JFin 2 ℤ := by
      have hmul : ((q : ℤ) ^ 2) • (X * TauCeti.JFin 2 ℤ * Xᵀ) =
          ((q : ℤ) ^ 2) • TauCeti.JFin 2 ℤ := by
        have hL : ((q : ℤ) ^ 2) • (X * TauCeti.JFin 2 ℤ * Xᵀ) =
            Y * TauCeti.JFin 2 ℤ * Yᵀ := by
          rw [sq, ← smul_smul, ← Matrix.mul_smul, ← Matrix.transpose_smul, hqX,
            ← Matrix.smul_mul, ← Matrix.smul_mul, hqX]
        rw [hL]
        have hJT : (TauCeti.JFin 2 ℤ)ᵀ = -TauCeti.JFin 2 ℤ := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [JFin_two_entry]
        have hYT : Yᵀ = -(TauCeti.JFin 2 ℤ * R * TauCeti.JFin 2 ℤ * Mᵀ) := by
          simp only [Y, Matrix.transpose_neg, Matrix.transpose_mul, hJT,
            Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        rw [hYT]
        calc Y * TauCeti.JFin 2 ℤ * -(TauCeti.JFin 2 ℤ * R * TauCeti.JFin 2 ℤ * Mᵀ)
            = M * TauCeti.JFin 2 ℤ * (Rᵀ * (TauCeti.JFin 2 ℤ * TauCeti.JFin 2 ℤ) *
                TauCeti.JFin 2 ℤ * R) * TauCeti.JFin 2 ℤ * Mᵀ := by
                simp only [Y, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
          _ = M * TauCeti.JFin 2 ℤ * -(Rᵀ * TauCeti.JFin 2 ℤ * R) *
                TauCeti.JFin 2 ℤ * Mᵀ := by
                rw [TauCeti.JFin_mul_self, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
                  Matrix.neg_mul]
          _ = -((q : ℤ) • (M * (TauCeti.JFin 2 ℤ * TauCeti.JFin 2 ℤ) *
                TauCeti.JFin 2 ℤ * Mᵀ)) := by
                rw [hRT_sim]
                simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_assoc]
          _ = (q : ℤ) • (M * TauCeti.JFin 2 ℤ * Mᵀ) := by
                rw [TauCeti.JFin_mul_self, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
                  Matrix.neg_mul, smul_neg, neg_neg]
          _ = ((q : ℤ) ^ 2) • TauCeti.JFin 2 ℤ := by rw [hM_sim, smul_smul, sq]
      ext i j; exact mul_left_cancel₀ (pow_ne_zero 2 hq_ne) (congrFun (congrFun hmul i) j)
    have hM_L : IsSiegelGamma0Matrix L M :=
      isSiegelGamma0Matrix_mul (isSiegelGamma0Matrix_mul γ₁.2
        (by simp [IsSiegelGamma0Matrix, heckeDiagT])) γ₂.2
    exact ⟨mkSiegelGamma0 X hX_sp
      (spinorCosetRep_topLeft_cancel_mod hcop α X (hXR.symm ▸ hM_L)), hXR⟩
  refine ⟨α, hexist, fun β hβ ↦ ?_⟩
  rcases hβ with ⟨γβ, hγβ⟩
  rcases hexist with ⟨γα, hγα⟩
  refine spinorCosetRep_rightCoset_disjoint hq.two_le ⟨γβ⁻¹ * γα, ?_⟩
  calc ((γβ⁻¹ * γα).1.1 : Matrix (Fin 4) (Fin 4) ℤ) * spinorCosetRep q α
      = (γβ⁻¹.1.1 : Matrix (Fin 4) (Fin 4) ℤ) *
          ((γα.1.1 : Matrix (Fin 4) (Fin 4) ℤ) * spinorCosetRep q α) := by simp [Matrix.mul_assoc]
    _ = (γβ⁻¹.1.1 : Matrix (Fin 4) (Fin 4) ℤ) *
          ((γβ.1.1 : Matrix (Fin 4) (Fin 4) ℤ) * spinorCosetRep q β) := by rw [hγα, hγβ]
    _ = ((γβ⁻¹ * γβ).1.1 : Matrix (Fin 4) (Fin 4) ℤ) * spinorCosetRep q β := by simp
    _ = spinorCosetRep q β := by rw [inv_mul_cancel]; simp

/-- Characterization of the $T(q)$ double coset $\Gamma_0(L) \mathrm{diag}(1, 1, q, q) \Gamma_0(L)$
as the disjoint union of the $1 + q + q^2 + q^3$ right $\Gamma_0(L)$-cosets
$\Gamma_0(L) R_\alpha$. -/
theorem inGamma0DoubleCoset_heckeDiagT_iff {q L : ℕ} (hq : q.Prime) (hcop : Nat.Coprime q L)
    (M : Matrix (Fin 4) (Fin 4) ℤ) :
    InGamma0DoubleCoset L (heckeDiagT q) M ↔
      ∃ α : SpinorCosetIndex q, InGamma0RightCoset L (spinorCosetRep q α) M := by
  constructor
  · intro hM
    obtain ⟨α, hα, _⟩ := existsUnique_spinorCosetRep_of_mem_doubleCoset hq hcop hM
    exact ⟨α, hα⟩
  · rintro ⟨α, γ, rfl⟩
    obtain ⟨γ₁, γ₂, hα⟩ := spinorCosetRep_mem_doubleCoset hcop α
    exact ⟨γ * γ₁, γ₂, by rw [← hα]; simp [Matrix.mul_assoc]⟩

end SpinorCosetDecomposition

/-! ### 3. Similitude-$q^2$ Double Cosets $R(q)$ and $T_1(q^2)$ -/

section SimilitudeQ2Cosets

/-- Centrality of the scalar similitude-$q^2$ generator $R(q) = \mathrm{diag}(q, q, q, q)$: the
double coset $\Gamma_0(L) (q I_4) \Gamma_0(L)$ consists of a single right coset
$\Gamma_0(L) (q I_4)$. -/
theorem inGamma0DoubleCoset_heckeDiagR_iff (L q : ℕ) (M : Matrix (Fin 4) (Fin 4) ℤ) :
    InGamma0DoubleCoset L (heckeDiagR q) M ↔ InGamma0RightCoset L (heckeDiagR q) M := by
  have hcomm : ∀ A : Matrix (Fin 4) (Fin 4) ℤ, heckeDiagR q * A = A * heckeDiagR q := fun A ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [heckeDiagR, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  constructor
  · rintro ⟨γ₁, γ₂, rfl⟩
    refine ⟨γ₁ * γ₂, ?_⟩
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]; rw [hcomm]
  · rintro ⟨γ, rfl⟩; exact ⟨γ, 1, by simp⟩

/-- Index type for the $q + q^2 + q^3 + q^4 = q(q + 1)(q^2 + 1)$ right $\Gamma_0(L)$-cosets of
$T_1(q^2) = \Gamma_0(L) \mathrm{diag}(1, q, q^2, q) \Gamma_0(L)$, organized into the three
determinant strata $\det D = q$ ($1 + q$), $\det D = q^2$ ($(q - 1) + q(q - 1) = q^2 - 1$ rank-$1$
symmetric matrices), and $\det D = q^3$ ($q^3 + q^4$). -/
inductive T1CosetIndex (q : ℕ) where
  /-- Stratum $\det D = q$, $D = \mathrm{diag}(q, 1)$, $B = 0$ ($1$ coset). -/
  | detQInf
  /-- Stratum $\det D = q$, $D = \bigl(\begin{smallmatrix} 1 & c \\ 0 & q \end{smallmatrix}\bigr)$,
  $B = 0$ ($q$ cosets). -/
  | detQShear (c : Fin q)
  /-- Stratum $\det D = q^2$, $A = D = q I_2$, rank-$1$ matrix $B = u e_2 e_2^{\mathsf{T}}$ with
  $1 \le u < q$ ($q - 1$ cosets). -/
  | detQ2Inf (u : Fin (q - 1))
  /-- Stratum $\det D = q^2$, $A = D = q I_2$, rank-$1$ matrix
  $B = u \bigl(\begin{smallmatrix} 1 \\ c \end{smallmatrix}\bigr)(1 \; c)$ ($q(q - 1)$ cosets). -/
  | detQ2Shear (c : Fin q) (u : Fin (q - 1))
  /-- Stratum $\det D = q^3$, $D = \mathrm{diag}(q^2, q)$, $b_1 \bmod q^2, b_2 \bmod q$
  ($q^3$ cosets). -/
  | detQ3Inf (b₁ : Fin (q * q)) (b₂ : Fin q)
  /-- Stratum $\det D = q^3$, $D = q D_c$, $b_1 \bmod q^2, b_2 \bmod q$ ($q^4$ cosets). -/
  | detQ3Shear (c : Fin q) (b₁ : Fin (q * q)) (b₂ : Fin q)
  deriving DecidableEq

/-- Canonical equivalence decomposing `T1CosetIndex q` into its six explicit finite strata. -/
@[expose]
def t1CosetIndexEquiv (q : ℕ) :
    T1CosetIndex q ≃
      Unit ⊕ Fin q ⊕ Fin (q - 1) ⊕ (Fin q × Fin (q - 1)) ⊕
        (Fin (q * q) × Fin q) ⊕ (Fin q × Fin (q * q) × Fin q) where
  toFun
    | .detQInf => Sum.inl ()
    | .detQShear c => Sum.inr (Sum.inl c)
    | .detQ2Inf u => Sum.inr (Sum.inr (Sum.inl u))
    | .detQ2Shear c u => Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, u))))
    | .detQ3Inf b₁ b₂ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b₁, b₂)))))
    | .detQ3Shear c b₁ b₂ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, b₁, b₂)))))
  invFun
    | Sum.inl () => .detQInf
    | Sum.inr (Sum.inl c) => .detQShear c
    | Sum.inr (Sum.inr (Sum.inl u)) => .detQ2Inf u
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, u)))) => .detQ2Shear c u
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b₁, b₂))))) => .detQ3Inf b₁ b₂
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, b₁, b₂))))) => .detQ3Shear c b₁ b₂
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | c | u | ⟨c, u⟩ | ⟨b₁, b₂⟩ | ⟨c, b₁, b₂⟩ <;> rfl

instance instFintypeT1CosetIndex (q : ℕ) : Fintype (T1CosetIndex q) :=
  Fintype.ofEquiv _ (t1CosetIndexEquiv q).symm

/-- Exact cardinality $q + q^2 + q^3 + q^4 = q(q + 1)(q^2 + 1)$ of `T1CosetIndex q` for $q \ge 1$.
-/
theorem card_t1CosetIndex {q : ℕ} (hq : 1 ≤ q) :
    Fintype.card (T1CosetIndex q) = q + q ^ 2 + q ^ 3 + q ^ 4 := by
  rw [Fintype.card_congr (t1CosetIndexEquiv q)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  have hsub : q - 1 + 1 = q := Nat.sub_add_cancel hq
  nlinarith

/-- Explicit upper-triangular integral $4 \times 4$ right-coset representatives for
$T_1(q^2) = \Gamma_0(L) \mathrm{diag}(1, q, q^2, q) \Gamma_0(L)$. -/
@[expose]
def t1CosetRep (q : ℕ) : T1CosetIndex q → Matrix (Fin 4) (Fin 4) ℤ
  | .detQInf =>
      !![(q : ℤ), 0, 0, 0; 0, (q : ℤ) ^ 2, 0, 0; 0, 0, (q : ℤ), 0; 0, 0, 0, 1]
  | .detQShear c =>
      !![(q : ℤ) ^ 2, 0, 0, 0; -(c.1 : ℤ) * (q : ℤ), (q : ℤ), 0, 0;
         0, 0, 1, (c.1 : ℤ); 0, 0, 0, (q : ℤ)]
  | .detQ2Inf u =>
      !![(q : ℤ), 0, 0, 0; 0, (q : ℤ), 0, ((u.1 + 1 : ℕ) : ℤ);
         0, 0, (q : ℤ), 0; 0, 0, 0, (q : ℤ)]
  | .detQ2Shear c u =>
      let uz : ℤ := (u.1 + 1 : ℕ)
      let cz : ℤ := c.1
      !![(q : ℤ), 0, uz, uz * cz; 0, (q : ℤ), uz * cz, uz * cz ^ 2;
         0, 0, (q : ℤ), 0; 0, 0, 0, (q : ℤ)]
  | .detQ3Inf b₁ b₂ =>
      !![1, 0, (b₁.1 : ℤ), (b₂.1 : ℤ); 0, (q : ℤ), (q : ℤ) * (b₂.1 : ℤ), 0;
         0, 0, (q : ℤ) ^ 2, 0; 0, 0, 0, (q : ℤ)]
  | .detQ3Shear c b₁ b₂ =>
      let cz : ℤ := c.1
      let b1z : ℤ := b₁.1
      let b2z : ℤ := b₂.1
      !![(q : ℤ), 0, 0, (q : ℤ) * b2z; -cz, 1, b2z, b1z + cz * b2z;
         0, 0, (q : ℤ), (q : ℤ) * cz; 0, 0, 0, (q : ℤ) ^ 2]

/-- Every `t1CosetRep q α` is an integral symplectic similitude of multiplier $q^2$ with vanishing
lower-left block. -/
theorem t1CosetRep_similitude (q L : ℕ) (α : T1CosetIndex q) :
    IsIntSympSimilitude ((q : ℤ) ^ 2) (t1CosetRep q α) ∧
      IsSiegelGamma0Matrix L (t1CosetRep q α) := by
  cases α with
  | detQInf | detQShear _ | detQ2Inf _ | detQ2Shear _ _ | detQ3Inf _ _ | detQ3Shear _ _ _ =>
    refine ⟨?_, by simp [IsSiegelGamma0Matrix, t1CosetRep]⟩
    ext i j
    rw [sympPair_eq_mul_JFin]
    fin_cases i <;> fin_cases j <;> simp [sympPair, t1CosetRep, JFin_two_entry] <;> ring

private lemma t1_rankOne_base {q L : ℕ} (hq : q.Prime) (hcop : Nat.Coprime q L)
    (u : Fin (q - 1)) :
    InGamma0DoubleCoset L (heckeDiagT1 q)
      !![(q : ℤ), 0, ((u.1 + 1 : ℕ) : ℤ), 0; 0, (q : ℤ), 0, 0;
         0, 0, (q : ℤ), 0; 0, 0, 0, (q : ℤ)] := by
  have hcop_u : Nat.Coprime q (u.1 + 1) :=
    hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega))
  obtain ⟨a, b, hab⟩ := exists_bezout_coprime (hcop_u.mul_right hcop)
  set uz : ℤ := ((u.1 + 1 : ℕ) : ℤ)
  have hab' : (q : ℤ) * a - uz * (L : ℤ) * b = 1 := by
    dsimp only [uz]; push_cast at hab ⊢; linear_combination hab
  have hdet1 : (1 : ℤ) * 1 - 0 * ((q : ℤ) * (-b) * (L : ℤ)) = 1 := by ring
  have hdet2 : (q : ℤ) * a - uz * (-((-b) * (L : ℤ))) = 1 := by linear_combination hab'
  have hd2 : (L : ℤ) ∣ -((-b) * (L : ℤ)) := by
    rw [show -((-b) * (L : ℤ)) = b * (L : ℤ) by ring]; exact dvd_mul_left _ _
  refine ⟨sl2Embed02 1 0 ((q : ℤ) * (-b) * (L : ℤ)) 1 hdet1 (dvd_mul_left _ _),
    sl2Embed02 (q : ℤ) uz (-((-b) * (L : ℤ))) a hdet2 hd2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Embed02, sl2Embed02Mat, heckeDiagT1, Matrix.mul_apply, Matrix.vecMul_diagonal,
      Fin.sum_univ_four]
  · ring
  · linear_combination (q : ℤ) * hab'

private lemma inGamma0DoubleCoset_mul_left_right {L : ℕ} {D M : Matrix (Fin 4) (Fin 4) ℤ}
    (γL γR : siegelGamma0 L) (hM : InGamma0DoubleCoset L D M) :
    InGamma0DoubleCoset L D
      ((γL.1.1 : Matrix (Fin 4) (Fin 4) ℤ) * M * (γR.1.1 : Matrix (Fin 4) (Fin 4) ℤ)) := by
  rcases hM with ⟨γ₁, γ₂, rfl⟩
  exact ⟨γL * γ₁, γ₂ * γR, by simp [Matrix.mul_assoc]⟩

/-- Every `t1CosetRep q α` lies in $\Gamma_0(L) \mathrm{diag}(1, q, q^2, q) \Gamma_0(L)$ whenever
$q$ is prime and $\gcd(q, L) = 1$. -/
theorem t1CosetRep_mem_doubleCoset {q L : ℕ} (hq : q.Prime) (hcop : Nat.Coprime q L)
    (α : T1CosetIndex q) :
    InGamma0DoubleCoset L (heckeDiagT1 q) (t1CosetRep q α) := by
  obtain ⟨u₂, v₂, huv₂⟩ := exists_bezout_coprime (hcop.mul_left hcop)
  have huv₂' : (q : ℤ) ^ 2 * u₂ - (L : ℤ) * v₂ = 1 := by push_cast at huv₂; linear_combination huv₂
  have hdetA : (q : ℤ) ^ 2 * u₂ - v₂ * (L : ℤ) = 1 := by linarith
  have hdetB : (q : ℤ) ^ 2 * u₂ * 1 - (-v₂) * (-(L : ℤ)) = 1 := by linarith
  have hdetS : (0 : ℤ) * 0 - (-1 : ℤ) * 1 = 1 := by norm_num
  have hdetSinv : (0 : ℤ) * 0 - (1 : ℤ) * (-1 : ℤ) = 1 := by norm_num
  have h02 := sl2Embed02_diag_swap huv₂' (q : ℤ) (q : ℤ)
  have hbaseQ : InGamma0DoubleCoset L (heckeDiagT1 q)
      (Matrix.diagonal ![(q : ℤ) ^ 2, (q : ℤ), 1, (q : ℤ)]) :=
    ⟨sl2Embed02 ((q : ℤ) ^ 2) v₂ (L : ℤ) u₂ hdetA (dvd_refl _),
      sl2Embed02 ((q : ℤ) ^ 2 * u₂) (-v₂) (-(L : ℤ)) 1 hdetB (dvd_neg.mpr (dvd_refl _)), h02⟩
  cases α with
  | detQInf =>
    convert inGamma0DoubleCoset_mul_left_right (leviEmbed 0 (-1) 1 0 hdetS)
      (leviEmbed 0 1 (-1) 0 hdetSinv) hbaseQ using 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [leviEmbed, leviEmbedMat, t1CosetRep, Matrix.mul_apply, Matrix.vecMul_diagonal,
        Fin.sum_univ_four]
  | detQShear c =>
    have hdetV : (1 : ℤ) * 1 - 0 * (-(c.1 : ℤ)) = 1 := by ring
    convert inGamma0DoubleCoset_mul_left_right 1
      (leviEmbed 1 0 (-(c.1 : ℤ)) 1 hdetV) hbaseQ using 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [leviEmbed, leviEmbedMat, t1CosetRep, Matrix.mul_apply, Fin.sum_univ_four]
    ring
  | detQ2Inf u =>
    convert inGamma0DoubleCoset_mul_left_right (leviEmbed 0 (-1) 1 0 hdetS)
      (leviEmbed 0 1 (-1) 0 hdetSinv) (t1_rankOne_base hq hcop u) using 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [leviEmbed, leviEmbedMat, t1CosetRep, Matrix.mul_apply, Fin.sum_univ_four]
  | detQ2Shear c u =>
    have hdetU : (1 : ℤ) * 1 - 0 * (c.1 : ℤ) = 1 := by ring
    have hdetUinv : (1 : ℤ) * 1 - 0 * (-(c.1 : ℤ)) = 1 := by ring
    convert inGamma0DoubleCoset_mul_left_right (leviEmbed 1 0 (c.1 : ℤ) 1 hdetU)
      (leviEmbed 1 0 (-(c.1 : ℤ)) 1 hdetUinv) (t1_rankOne_base hq hcop u) using 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [leviEmbed, leviEmbedMat, t1CosetRep, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  | detQ3Inf b₁ b₂ =>
    refine ⟨1, unipEmbed (b₁.1 : ℤ) (b₂.1 : ℤ) 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [unipEmbed, unipEmbedMat, heckeDiagT1, t1CosetRep, Matrix.mul_apply,
        Fin.sum_univ_four]
  | detQ3Shear c b₁ b₂ =>
    have hdetV : (1 : ℤ) * 1 - 0 * (-(c.1 : ℤ)) = 1 := by ring
    refine ⟨leviEmbed 0 (-1) 1 0 hdetS,
      unipEmbed (b₁.1 : ℤ) (-(b₂.1 : ℤ)) 0 *
        (leviEmbed 0 1 (-1) 0 hdetSinv * leviEmbed 1 0 (-(c.1 : ℤ)) 1 hdetV), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [leviEmbed, leviEmbedMat, unipEmbed, unipEmbedMat, heckeDiagT1, t1CosetRep,
        Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_four]; ring

private lemma dvd_sq_sympPair_of_t1RC {q L : ℕ} {α β : T1CosetIndex q}
    (h : InGamma0RightCoset L (t1CosetRep q β) (t1CosetRep q α)) (i j : Fin 4) :
    (q : ℤ) ^ 2 ∣ sympPair (t1CosetRep q α i) (t1CosetRep q β j) := by
  rw [← sympPair_eq_mul_JFin]
  rcases h with ⟨γ, hγ⟩
  have hβ := (t1CosetRep_similitude q L β).1
  have heq : t1CosetRep q α * TauCeti.JFin 2 ℤ * (t1CosetRep q β)ᵀ =
      ((q : ℤ) ^ 2) • ((γ.1.1 : Matrix (Fin 4) (Fin 4) ℤ) * TauCeti.JFin 2 ℤ) := by
    calc t1CosetRep q α * TauCeti.JFin 2 ℤ * (t1CosetRep q β)ᵀ
        = (γ.1.1 : Matrix (Fin 4) (Fin 4) ℤ) *
            (t1CosetRep q β * TauCeti.JFin 2 ℤ * (t1CosetRep q β)ᵀ) := by
            simp only [← hγ, Matrix.mul_assoc]
      _ = ((q : ℤ) ^ 2) • ((γ.1.1 : Matrix (Fin 4) (Fin 4) ℤ) * TauCeti.JFin 2 ℤ) := by
            rw [hβ, Matrix.mul_smul]
  rw [heq, Matrix.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

private lemma fin_sub1_eq_of_dvd_sub {q : ℕ} {a b : Fin (q - 1)}
    (h : (q : ℤ) ∣ ((a.1 + 1 : ℕ) : ℤ) - ((b.1 + 1 : ℕ) : ℤ)) : a = b := by
  apply Fin.ext
  obtain ⟨k, hk⟩ := h
  push_cast at hk
  have ha : (a.1 : ℤ) + 1 < (q : ℤ) := by omega
  have hb : (b.1 : ℤ) + 1 < (q : ℤ) := by omega
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

private lemma not_dvd_succ_fin_sub1 {q : ℕ} (u : Fin (q - 1)) :
    ¬ ((q : ℤ) ∣ ((u.1 + 1 : ℕ) : ℤ)) := by
  intro h
  have hle := Int.le_of_dvd (by positivity : (0 : ℤ) < ((u.1 + 1 : ℕ) : ℤ)) h
  omega

private lemma t1_no_rc {q L : ℕ} (hq : q.Prime) {α β : T1CosetIndex q}
    (h : InGamma0RightCoset L (t1CosetRep q β) (t1CosetRep q α)) (i j : Fin 4) {v : ℤ}
    (hv : v = 1 ∨ v = (q : ℤ))
    (heq : sympPair (t1CosetRep q α i) (t1CosetRep q β j) = v) : False := by
  have hd := dvd_sq_sympPair_of_t1RC h i j
  rw [heq] at hd
  have hq2 : 2 ≤ q := hq.two_le
  rcases hv with rfl | rfl
  · have := Int.le_of_dvd zero_lt_one hd; nlinarith
  · have := Int.le_of_dvd (Int.natCast_pos.mpr hq.pos) hd; nlinarith

/-- **Pairwise Disjointness of all $q + q^2 + q^3 + q^4$ Right $\Gamma_0(L)$-Cosets of
$T_1(q^2)$**: for every prime $q$ and every level $L$, distinct indices in `T1CosetIndex q` define
disjoint right $\Gamma_0(L)$-cosets. -/
theorem t1CosetRep_rightCoset_disjoint {q L : ℕ} (hq : q.Prime)
    {α β : T1CosetIndex q}
    (h : InGamma0RightCoset L (t1CosetRep q β) (t1CosetRep q α)) :
    α = β := by
  have hsym := inGamma0RightCoset_symm h
  have hcancel_q : ∀ z : ℤ, (q : ℤ) ^ 2 ∣ (q : ℤ) * z → (q : ℤ) ∣ z := fun z hz ↦ by
    rcases hz with ⟨k, hk⟩
    exact ⟨k, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hq.ne_zero) (by linear_combination hk)⟩
  cases α with
  | detQInf =>
    cases β with
    | detQInf => rfl
    | detQShear _ | detQ2Inf _ | detQ2Shear _ _ =>
      exact (t1_no_rc hq h 3 1 (Or.inr rfl) (by simp [sympPair, t1CosetRep])).elim
    | detQ3Inf _ _ => exact (t1_no_rc hq h 2 0 (Or.inr rfl) (by simp [sympPair, t1CosetRep])).elim
    | detQ3Shear _ _ _ =>
      exact (t1_no_rc hq h 3 1 (Or.inl rfl) (by simp [sympPair, t1CosetRep])).elim
  | detQShear c₁ =>
    cases β with
    | detQInf => exact (t1_no_rc hq hsym 3 1 (Or.inr rfl) (by simp [sympPair, t1CosetRep])).elim
    | detQShear c₂ =>
      have hc : c₁ = c₂ := fin_eq_of_dvd_sub (hcancel_q _ (by
        have h21 : (q : ℤ) ^ 2 ∣ (q : ℤ) * ((c₁.1 : ℤ) - (c₂.1 : ℤ)) := by
          convert dvd_sq_sympPair_of_t1RC h 2 1 using 1; simp [sympPair, t1CosetRep]; ring
        exact h21))
      subst hc; rfl
    | detQ2Inf _ | detQ2Shear _ _ | detQ3Shear _ _ _ =>
      exact (t1_no_rc hq h 2 0 (Or.inr rfl) (by simp [sympPair, t1CosetRep])).elim
    | detQ3Inf _ _ => exact (t1_no_rc hq h 2 0 (Or.inl rfl) (by simp [sympPair, t1CosetRep])).elim
  | detQ2Inf u₁ =>
    cases β with
    | detQInf => exact (t1_no_rc hq hsym 3 1 (Or.inr rfl) (by simp [sympPair, t1CosetRep])).elim
    | detQShear _ => exact (t1_no_rc hq hsym 2 0 (Or.inr rfl) (by simp [sympPair, t1CosetRep])).elim
    | detQ2Inf u₂ =>
      have hu : u₁ = u₂ := fin_sub1_eq_of_dvd_sub (hcancel_q _ (by
        convert dvd_sq_sympPair_of_t1RC h 1 1 using 1
        simp [sympPair, t1CosetRep]; ring))
      subst hu; rfl
    | detQ2Shear _ u₂ =>
      exact absurd (hcancel_q _ (dvd_neg.mp (by
        convert dvd_sq_sympPair_of_t1RC h 0 0 using 1
        simp [sympPair, t1CosetRep]))) (not_dvd_succ_fin_sub1 u₂)
    | detQ3Inf _ _ => exact (t1_no_rc hq h 2 0 (Or.inr rfl) (by simp [sympPair, t1CosetRep])).elim
    | detQ3Shear _ _ _ =>
      exact (t1_no_rc hq h 3 1 (Or.inr rfl) (by simp [sympPair, t1CosetRep])).elim
  | detQ2Shear c₁ u₁ =>
    cases β with
    | detQInf => exact (t1_no_rc hq hsym 3 1 (Or.inr rfl) (by simp [sympPair, t1CosetRep])).elim
    | detQShear _ => exact (t1_no_rc hq hsym 2 0 (Or.inr rfl) (by simp [sympPair, t1CosetRep])).elim
    | detQ2Inf _ =>
      exact absurd (hcancel_q _ (by
        convert dvd_sq_sympPair_of_t1RC h 0 0 using 1
        simp [sympPair, t1CosetRep]; ring)) (not_dvd_succ_fin_sub1 u₁)
    | detQ2Shear c₂ u₂ =>
      have hu_eq : u₁ = u₂ := fin_sub1_eq_of_dvd_sub (hcancel_q _ (by
        convert dvd_sq_sympPair_of_t1RC h 0 0 using 1
        simp [sympPair, t1CosetRep]; ring))
      subst hu_eq
      have huc : (q : ℤ) ∣ ((u₁.1 + 1 : ℕ) : ℤ) * ((c₁.1 : ℤ) - (c₂.1 : ℤ)) :=
        hcancel_q _ (by
          convert dvd_sq_sympPair_of_t1RC h 0 1 using 1
          simp [sympPair, t1CosetRep]; ring)
      have hc_sub := ((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd huc).resolve_left
        (not_dvd_succ_fin_sub1 u₁)
      have hc : c₁ = c₂ := fin_eq_of_dvd_sub hc_sub
      subst hc; rfl
    | detQ3Inf _ _ => exact (t1_no_rc hq h 2 0 (Or.inr rfl) (by simp [sympPair, t1CosetRep])).elim
    | detQ3Shear _ _ _ =>
      exact (t1_no_rc hq h 3 1 (Or.inr rfl) (by simp [sympPair, t1CosetRep])).elim
  | detQ3Inf a₁ a₂ =>
    cases β with
    | detQInf | detQ2Inf _ | detQ2Shear _ _ | detQ3Shear _ _ _ =>
      exact (t1_no_rc hq hsym 2 0 (Or.inr rfl) (by simp [sympPair, t1CosetRep])).elim
    | detQShear _ => exact (t1_no_rc hq hsym 2 0 (Or.inl rfl) (by simp [sympPair, t1CosetRep])).elim
    | detQ3Inf b₁ b₂ =>
      have h1 : a₁ = b₁ := fin_eq_of_dvd_sub (by
        have h' : ((q * q : ℕ) : ℤ) ∣ (a₁.1 : ℤ) - (b₁.1 : ℤ) := by
          push_cast; rw [← sq]
          convert dvd_sq_sympPair_of_t1RC h 0 0 using 1
          simp [sympPair, t1CosetRep]; ring
        exact h')
      have h2 : a₂ = b₂ := fin_eq_of_dvd_sub (hcancel_q _ (by
        convert dvd_sq_sympPair_of_t1RC h 0 1 using 1
        simp [sympPair, t1CosetRep]; ring))
      subst h1; subst h2; rfl
  | detQ3Shear c₁ a₁ a₂ =>
    cases β with
    | detQInf => exact (t1_no_rc hq hsym 3 1 (Or.inl rfl) (by simp [sympPair, t1CosetRep])).elim
    | detQShear _ => exact (t1_no_rc hq hsym 2 0 (Or.inr rfl) (by simp [sympPair, t1CosetRep])).elim
    | detQ2Inf _ | detQ2Shear _ _ =>
      exact (t1_no_rc hq hsym 3 1 (Or.inr rfl) (by simp [sympPair, t1CosetRep])).elim
    | detQ3Inf _ _ => exact (t1_no_rc hq h 2 0 (Or.inr rfl) (by simp [sympPair, t1CosetRep])).elim
    | detQ3Shear c₂ b₁ b₂ =>
      have hc_eq : c₁ = c₂ := fin_eq_of_dvd_sub (hcancel_q _ (by
        convert dvd_sq_sympPair_of_t1RC h 1 2 using 1
        simp [sympPair, t1CosetRep]; ring))
      subst hc_eq
      have h2 : a₂ = b₂ := fin_eq_of_dvd_sub (hcancel_q _ (by
        convert dvd_sq_sympPair_of_t1RC h 0 1 using 1
        simp [sympPair, t1CosetRep]; ring))
      subst h2
      have h1 : a₁ = b₁ := fin_eq_of_dvd_sub (by
        have h' : ((q * q : ℕ) : ℤ) ∣ (a₁.1 : ℤ) - (b₁.1 : ℤ) := by
          push_cast; rw [← sq]
          convert dvd_sq_sympPair_of_t1RC h 1 1 using 1
          simp [sympPair, t1CosetRep]; ring
        exact h')
      subst h1; rfl

end SimilitudeQ2Cosets

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.AndrianovHeckeCosets
