module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import PaperLib.LinearAlgebra.Matrix.GeneralSymplectic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Separable Jordan–Chevalley Decomposition and Symplectic Adjoint Splitting

This module develops the general algebraic infrastructure for characteristic-polynomial fiber
counting in general symplectic similitude groups $\mathrm{GSp}(2r, F)^\gamma$:

1. **Free-orbit double-counting**: exact cardinality identity
   $\#X \cdot \#H = \#G \cdot \#Y$ for a surjective map $\psi : G \times Y \to X$ whose fibers are
   free orbits of a subgroup $H \le G$.
2. **Hensel–Newton Jordan–Chevalley decomposition**: for any separable polynomial
   $r \in F[X]$ and $A$ with $r(A)^e = 0$, constructs a polynomial $Q \in F[X]$ such that
   $S = Q(A)$ satisfies $r(S) = 0$ and $A - S$ is nilpotent, together with uniqueness of the
   semisimple part among commuting elements.
3. **Symplectic adjoint and $\gamma$-dual polynomials**: the involution
   $A^* = -J A^{\mathsf{T}} J$ on $M_{2r}(F)$ and the raw/monic $\gamma$-dual polynomial
   $\tilde{p}(X) = p(0)^{-1} X^{\deg p} p(\gamma / X)$, showing that
   $S \in \mathrm{GSp}(2r, F)^\gamma$ and $U = S^{-1} A \in \mathrm{Sp}(2r, F)$ is unipotent.

## Main definitions

* `PaperLib.Matrix.IsGSpMatrix`: matrix-level predicate $A^{\mathsf{T}} J A = \gamma J$ valid for
  all $r \in \mathbb{N}$ (including $r = 0$).
* `PaperLib.Matrix.sympAdjoint`: the symplectic adjoint anti-involution
  $A^* = -J A^{\mathsf{T}} J$.
* `PaperLib.Matrix.gammaDualRaw`, `PaperLib.Matrix.gammaDual`: the raw and monic $\gamma$-dual
  polynomial $\tilde{p}(X) = p(0)^{-1} X^{\deg p} p(\gamma / X)$.

## Main results

* `PaperLib.Matrix.natCard_mul_eq_of_free_orbit_fibers`: free-orbit fiber double-counting.
* `PaperLib.Matrix.exists_semisimple_nilpotent_decomp`,
  `PaperLib.Matrix.eq_of_aeval_eq_zero_of_commute_of_isNilpotent_sub`:
  polynomial Hensel–Newton Jordan–Chevalley decomposition and uniqueness.
* `PaperLib.Matrix.gammaDual_charpoly_of_isGSpMatrix`,
  `PaperLib.Matrix.charpoly_eq_of_revCharpoly_eq`: $\gamma$-self-duality of characteristic
  polynomials and uniqueness from `revCharpoly`.
* `PaperLib.Matrix.semisimple_part_isGSpMatrix_and_unipotent`: the semisimple part of a
  $\mathrm{GSp}(2r, F)^\gamma$-matrix lies in $\mathrm{GSp}(2r, F)^\gamma$ and the quotient is a
  symplectic unipotent matrix.

## References

* N. Chavdarov, *The generic irreducibility of the numerator of the zeta function in a family of
  curves with large monodromy*, Duke Math. J. 87 (1997), no. 1, 151–180, §3.
* D. E. Taylor, *The Geometry of the Classical Groups*, Heldermann Verlag, 1992, Chapter 8.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix Polynomial

/-! ### 1. Free-Orbit Double-Counting -/

section FreeOrbitCounting

/-- If `ψ : G × Y → X` is surjective and its fibers are precisely the free orbits of a subgroup
`H ≤ G` acting by `(g, y) ↦ (g * h, act h⁻¹ y)`, then
`Nat.card X * Nat.card H = Nat.card G * Nat.card Y`. -/
theorem natCard_mul_eq_of_free_orbit_fibers {G Y X : Type*} [Group G] [Finite G] [Finite Y]
    [Finite X] (H : Subgroup G) (act : H → Y → Y)
    (ψ : G × Y → X) (hsurj : Function.Surjective ψ)
    (hinv : ∀ (g : G) (y : Y) (h : H), ψ (g * h.1, act h⁻¹ y) = ψ (g, y))
    (huniq : ∀ {g₁ g₂ : G} {y₁ y₂ : Y}, ψ (g₁, y₁) = ψ (g₂, y₂) →
      ∃ h : H, g₂ = g₁ * h.1 ∧ y₂ = act h⁻¹ y₁) :
    Nat.card X * Nat.card H = Nat.card G * Nat.card Y := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype Y := Fintype.ofFinite Y
  have : Fintype X := Fintype.ofFinite X
  have : Fintype H := Fintype.ofFinite H
  have hfib : ∀ x : X, Nat.card {p : G × Y // ψ p = x} = Nat.card H := by
    intro x
    obtain ⟨⟨g₀, y₀⟩, hxy₀⟩ := hsurj x
    refine (Nat.card_congr
      { toFun := fun h : H ↦ ⟨(g₀ * h.1, act h⁻¹ y₀), by rw [hinv, hxy₀]⟩
        invFun := fun ⟨⟨g, y⟩, hxy⟩ ↦
          have hmem : g₀⁻¹ * g ∈ H := by
            obtain ⟨h, hg, _⟩ := huniq (hxy₀.trans hxy.symm)
            rw [hg, inv_mul_cancel_left]
            exact h.2
          ⟨g₀⁻¹ * g, hmem⟩
        left_inv := fun h ↦ Subtype.ext (inv_mul_cancel_left g₀ h.1)
        right_inv := fun ⟨⟨g, y⟩, hxy⟩ ↦ by
          apply Subtype.ext
          obtain ⟨h, hg, hy⟩ := huniq (hxy₀.trans hxy.symm)
          have hEq : (⟨g₀⁻¹ * g, by rw [hg, inv_mul_cancel_left]; exact h.2⟩ : H) = h :=
            Subtype.ext (by change g₀⁻¹ * g = h.1; rw [hg, inv_mul_cancel_left])
          refine Prod.ext ?_ ?_
          · dsimp only; rw [mul_inv_cancel_left]
          · dsimp only; rw [hEq, ← hy] }).symm
  have hpart := Nat.card_congr (Equiv.sigmaFiberEquiv ψ)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_prod] at hpart
  have hsum : ∑ x : X, Fintype.card {p : G × Y // ψ p = x} = Nat.card X * Nat.card H := by
    simp_rw [← Nat.card_eq_fintype_card, hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.card_eq_fintype_card]
  exact hsum.symm.trans hpart

end FreeOrbitCounting

/-! ### 2. Polynomial Taylor Expansion, Hensel–Newton Lifting, and Jordan–Chevalley -/

section HenselJordanChevalley

/-- Formal polynomial Taylor expansion to first order: for any commutative ring $R$ and
$p, a, h \in R[X]$, $h^2 \mid p(a + h) - p(a) - p'(a) h$. -/
theorem poly_comp_add_sub_sub_mul_dvd {R : Type*} [CommRing R] (p a h : R[X]) :
    h ^ 2 ∣ p.comp (a + h) - p.comp a - (Polynomial.derivative p).comp a * h := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨cp, hcp⟩ := ihp
    obtain ⟨cq, hcq⟩ := ihq
    refine ⟨cp + cq, ?_⟩
    simp only [Polynomial.add_comp, map_add, add_mul]
    linear_combination hcp + hcq
  | monomial n c =>
    induction n with
    | zero =>
      simp only [Polynomial.monomial_zero_left, Polynomial.C_comp, Polynomial.derivative_C,
        Polynomial.zero_comp, zero_mul, sub_self, dvd_zero]
    | succ n ihn =>
      obtain ⟨q, hq⟩ := ihn
      have hm : Polynomial.monomial (n + 1) c = Polynomial.monomial n c * X := by
        rw [Polynomial.monomial_mul_X]
      rw [hm, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.X_comp,
        Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, Polynomial.add_comp,
        Polynomial.mul_comp, Polynomial.X_comp]
      have hdiff :
          (Polynomial.monomial n c).comp (a + h) * (a + h) -
            (Polynomial.monomial n c).comp a * a -
            ((Polynomial.derivative (Polynomial.monomial n c)).comp a * a +
              (Polynomial.monomial n c).comp a) * h =
          ((Polynomial.monomial n c).comp (a + h) - (Polynomial.monomial n c).comp a -
              (Polynomial.derivative (Polynomial.monomial n c)).comp a * h) * a +
            ((Polynomial.monomial n c).comp (a + h) - (Polynomial.monomial n c).comp a) * h := by
        ring
      have hlin :
          h ∣ (Polynomial.monomial n c).comp (a + h) - (Polynomial.monomial n c).comp a := by
        refine ⟨(Polynomial.derivative (Polynomial.monomial n c)).comp a + h * q, ?_⟩
        linear_combination hq
      obtain ⟨r, hr⟩ := hlin
      refine ⟨q * a + r, ?_⟩
      rw [hdiff, hq, hr]
      ring

/-- Hensel–Newton polynomial lift: if `IsCoprime p (Polynomial.derivative p)` in `F[X]`, then for
every `k : ℕ` there exists `Q : F[X]` with `p ∣ Q - X` and `p ^ (2 ^ k) ∣ p.comp Q`. -/
theorem exists_newton_lift_poly {F : Type*} [CommRing F] {p : F[X]}
    (hsep : IsCoprime p (Polynomial.derivative p)) (k : ℕ) :
    ∃ Q : F[X], p ∣ Q - X ∧ p ^ (2 ^ k) ∣ p.comp Q := by
  obtain ⟨u, v, huv⟩ := hsep
  induction k with
  | zero =>
    exact ⟨X, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨Q, hQX, hQpow⟩ := ih
    let m := 2 ^ k
    have hm_pos : 1 ≤ m := Nat.one_le_two_pow
    let H : F[X] := -(v.comp Q) * p.comp Q
    let Q' : F[X] := Q + H
    have hpH : p ^ m ∣ H := dvd_mul_of_dvd_right hQpow _
    have hp1H : p ∣ H := (dvd_pow_self p (by omega : m ≠ 0)).trans hpH
    have hQ'X : p ∣ Q' - X := by
      have : Q' - X = (Q - X) + H := by dsimp only [Q']; ring
      rw [this]
      exact dvd_add hQX hp1H
    obtain ⟨t, ht⟩ := poly_comp_add_sub_sub_mul_dvd p Q H
    have hH2 : p ^ (2 ^ (k + 1)) ∣ H ^ 2 := by
      have hexp : 2 ^ (k + 1) = m * 2 := by dsimp only [m]; rw [pow_succ]
      rw [hexp, pow_mul]
      exact pow_dvd_pow_of_dvd hpH 2
    have hlin : p.comp Q + (Polynomial.derivative p).comp Q * H =
        (u.comp Q) * (p.comp Q) ^ 2 := by
      have hbez : (u * p + v * Polynomial.derivative p).comp Q = 1 := by
        rw [huv, Polynomial.one_comp]
      rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp] at hbez
      dsimp only [H]
      linear_combination -(p.comp Q) * hbez
    have hlin_dvd : p ^ (2 ^ (k + 1)) ∣ p.comp Q + (Polynomial.derivative p).comp Q * H := by
      rw [hlin]
      have hexp : 2 ^ (k + 1) = m * 2 := by dsimp only [m]; rw [pow_succ]
      rw [hexp, pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hQpow 2) _
    have hQ'pow : p ^ (2 ^ (k + 1)) ∣ p.comp Q' := by
      have heq : p.comp Q' =
          (p.comp Q + (Polynomial.derivative p).comp Q * H) + H ^ 2 * t := by
        dsimp only [Q']
        linear_combination ht
      rw [heq]
      exact dvd_add hlin_dvd (dvd_mul_of_dvd_left hH2 t)
    exact ⟨Q', hQ'X, hQ'pow⟩

/-- Polynomial Hensel–Newton Jordan–Chevalley decomposition: if `r` is separable and
`aeval A (r ^ e) = 0`, then there exists `Q : F[X]` such that `S = aeval A Q` satisfies
`aeval S r = 0`, `A - S` is nilpotent, and `r ∣ Q - X`. -/
theorem exists_semisimple_nilpotent_decomp {F R : Type*} [CommRing F] [Ring R] [Algebra F R]
    {r : F[X]} (hsep : IsCoprime r (Polynomial.derivative r)) {A : R} {e : ℕ}
    (hAe : Polynomial.aeval A (r ^ e) = 0) :
    ∃ Q : F[X],
      Polynomial.aeval (Polynomial.aeval A Q) r = 0 ∧
      IsNilpotent (A - Polynomial.aeval A Q) ∧
      r ∣ Q - X := by
  obtain ⟨Q, hQX, hQpow⟩ := exists_newton_lift_poly hsep e
  refine ⟨Q, ?_, ?_, hQX⟩
  · have hdiv : r ^ e ∣ r.comp Q :=
      (pow_dvd_pow r (Nat.lt_two_pow_self (n := e)).le).trans hQpow
    obtain ⟨t, ht⟩ := hdiv
    rw [← Polynomial.aeval_comp, ht, map_mul, hAe, zero_mul]
  · refine ⟨e, ?_⟩
    obtain ⟨t, ht⟩ := hQX
    have hsub : X - Q = r * (-t) := by linear_combination -ht
    have hpow : (A - Polynomial.aeval A Q) ^ e = Polynomial.aeval A ((X - Q) ^ e) := by
      simp [map_pow, map_sub, Polynomial.aeval_X]
    rw [hpow, hsub, mul_pow, map_mul, hAe, zero_mul]

/-- Uniqueness of the semisimple part for a separable annihilating polynomial: if `r` is separable,
`S₁` and `S₂` commute, `aeval S₁ r = 0`, `aeval S₂ r = 0`, and `S₁ - S₂` is nilpotent, then
`S₁ = S₂`. -/
theorem eq_of_aeval_eq_zero_of_commute_of_isNilpotent_sub {F R : Type*} [CommRing F] [Ring R]
    [Algebra F R] {r : F[X]} (hsep : IsCoprime r (Polynomial.derivative r))
    {S₁ S₂ : R} (hcomm : Commute S₁ S₂)
    (h1 : Polynomial.aeval S₁ r = 0) (h2 : Polynomial.aeval S₂ r = 0)
    (hnil : IsNilpotent (S₁ - S₂)) : S₁ = S₂ := by
  by_contra hne
  set D : R := S₁ - S₂
  have hDne : D ≠ 0 := sub_ne_zero.mpr hne
  have hcomm_SD : Commute S₂ D := by
    dsimp only [D]; exact hcomm.symm.sub_right (Commute.refl S₂)
  obtain ⟨k, hk⟩ := hnil
  have hk_ex : ∃ m : ℕ, D ^ (m + 1) = 0 := by
    cases k with
    | zero =>
      exfalso
      have h01 : (1 : R) = 0 := by simpa using hk
      exact hDne (by rw [← mul_one D, h01, mul_zero])
    | succ m => exact ⟨m, hk⟩
  classical
  set m := Nat.find hk_ex with hm_def
  have hm_zero : D ^ (m + 1) = 0 := Nat.find_spec hk_ex
  have hm_pos : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    rw [hm0, zero_add, pow_one] at hm_zero
    exact hDne hm_zero
  have hm_ne : D ^ m ≠ 0 := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hlt : m' < Nat.find hk_ex := by rw [← hm_def, hm']; exact Nat.lt_succ_self m'
    rw [hm']
    exact Nat.find_min hk_ex hlt
  have hcomm_pD : ∀ q : F[X], Commute (Polynomial.aeval S₂ q) D := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => rw [map_add]; exact ih₁.add_left ih₂
    | monomial j a =>
      rw [Polynomial.aeval_monomial]
      exact (Algebra.commute_algebraMap_left a D).mul_left (hcomm_SD.pow_left j)
  have hTaylor : ∀ p : F[X],
      ∃ C : R, Commute C D ∧
        Polynomial.aeval (S₂ + D) p - Polynomial.aeval S₂ p -
          Polynomial.aeval S₂ (Polynomial.derivative p) * D = D ^ 2 * C := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨C₁, hCD₁, hC₁⟩ := ih₁
      obtain ⟨C₂, hCD₂, hC₂⟩ := ih₂
      refine ⟨C₁ + C₂, hCD₁.add_left hCD₂, ?_⟩
      simp only [map_add, add_mul, mul_add]
      rw [← hC₁, ← hC₂]
      abel
    | monomial n c =>
      induction n with
      | zero =>
        refine ⟨0, Commute.zero_left D, ?_⟩
        simp [Polynomial.monomial_zero_left]
      | succ n ihn =>
        obtain ⟨C, hCD, hC⟩ := ihn
        set A1 := Polynomial.aeval (S₂ + D) (Polynomial.monomial n c)
        set A0 := Polynomial.aeval S₂ (Polynomial.monomial n c)
        set A0' := Polynomial.aeval S₂ (Polynomial.derivative (Polynomial.monomial n c))
        have hA0'D : Commute A0' D := hcomm_pD _
        have hlin : A1 - A0 = D * (A0' + D * C) := by
          rw [mul_add, hA0'D.eq.symm, ← mul_assoc, ← sq, ← hC]
          abel
        have hcomm_new : Commute (C * S₂ + (A0' + D * C)) D :=
          (hCD.mul_left hcomm_SD).add_left (hA0'D.add_left ((Commute.refl D).mul_left hCD))
        refine ⟨C * S₂ + (A0' + D * C), hcomm_new, ?_⟩
        have hm : Polynomial.monomial (n + 1) c = Polynomial.monomial n c * X := by
          rw [Polynomial.monomial_mul_X]
        rw [hm, map_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_X,
          Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, map_add, map_mul,
          Polynomial.aeval_X]
        change A1 * (S₂ + D) - A0 * S₂ - (A0' * S₂ + A0) * D =
          D ^ 2 * (C * S₂ + (A0' + D * C))
        have hstep : A1 * (S₂ + D) - A0 * S₂ - (A0' * S₂ + A0) * D =
            (A1 - A0 - A0' * D) * S₂ + (A1 - A0) * D := by
          have hDS : D * S₂ = S₂ * D := hcomm_SD.eq.symm
          calc A1 * (S₂ + D) - A0 * S₂ - (A0' * S₂ + A0) * D
              = A1 * S₂ + A1 * D - A0 * S₂ - A0' * (S₂ * D) - A0 * D := by
                simp only [mul_add, add_mul, mul_assoc]; abel
            _ = A1 * S₂ + A1 * D - A0 * S₂ - A0' * (D * S₂) - A0 * D := by rw [hDS]
            _ = (A1 - A0 - A0' * D) * S₂ + (A1 - A0) * D := by
                simp only [sub_mul, mul_assoc]; abel
        have hcomm_mid : (A0' + D * C) * D = D * (A0' + D * C) :=
          (hA0'D.add_left ((Commute.refl D).mul_left hCD)).eq
        rw [hstep, hC, hlin, mul_assoc D (A0' + D * C) D, hcomm_mid, ← mul_assoc D D, ← sq,
          mul_assoc (D ^ 2) C S₂, ← mul_add]
  obtain ⟨C, hCD, hC⟩ := hTaylor r
  have hS1 : S₁ = S₂ + D := by dsimp only [D]; abel
  rw [← hS1, h1, h2, sub_self, zero_sub] at hC
  have hderivD : Polynomial.aeval S₂ (Polynomial.derivative r) * D = -(D ^ 2 * C) := by
    have := congrArg Neg.neg hC
    simpa using this
  obtain ⟨u, v, huv⟩ := hsep
  have hv_eq : Polynomial.aeval S₂ v * Polynomial.aeval S₂ (Polynomial.derivative r) = 1 := by
    have := congrArg (Polynomial.aeval S₂) huv
    simpa [map_add, map_mul, h2] using this
  have hm_eq : D ^ m = D * D ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hm_pow : D ^ 2 * D ^ (m - 1) = 0 := by
    rw [← pow_add, show 2 + (m - 1) = m + 1 by omega, hm_zero]
  have hCD2 : D ^ 2 * C = C * D ^ 2 := (hCD.pow_right 2).eq.symm
  have hzero : D ^ m = 0 :=
    calc D ^ m
        = 1 * D * D ^ (m - 1) := by rw [one_mul, hm_eq]
      _ = (Polynomial.aeval S₂ v * Polynomial.aeval S₂ (Polynomial.derivative r)) *
            D * D ^ (m - 1) := by rw [hv_eq]
      _ = Polynomial.aeval S₂ v * (Polynomial.aeval S₂ (Polynomial.derivative r) * D) *
            D ^ (m - 1) := by simp only [mul_assoc]
      _ = Polynomial.aeval S₂ v * (-(D ^ 2 * C)) * D ^ (m - 1) := by rw [hderivD]
      _ = -(Polynomial.aeval S₂ v * C * (D ^ 2 * D ^ (m - 1))) := by
            rw [hCD2]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = 0 := by rw [hm_pow, mul_zero, neg_zero]
  exact hm_ne hzero

end HenselJordanChevalley

/-! ### 3. Symplectic Adjoint, $\gamma$-Dual Polynomials, and Semisimple–Unipotent Splitting -/

section SymplecticAdjoint

/-- Matrix-level symplectic similitude predicate $A^{\mathsf{T}} J A = \gamma J$, defined for all
$r \in \mathbb{N}$ (including $r = 0$). -/
@[expose] def IsGSpMatrix {F : Type*} [CommRing F] (r : ℕ) (γ : F)
    (A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) : Prop :=
  Aᵀ * _root_.Matrix.J (Fin r) F * A = γ • _root_.Matrix.J (Fin r) F

theorem isGSpMatrix_iff {F : Type*} [CommRing F] {r : ℕ} {γ : F}
    {A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F} :
    IsGSpMatrix r γ A ↔
      Aᵀ * _root_.Matrix.J (Fin r) F * A = γ • _root_.Matrix.J (Fin r) F :=
  Iff.rfl

theorem isGSpMatrix_one_iff_mem_symplecticGroup {F : Type*} [CommRing F] {r : ℕ}
    {A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F} :
    IsGSpMatrix r 1 A ↔ A ∈ _root_.Matrix.symplecticGroup (Fin r) F := by
  rw [isGSpMatrix_iff, one_smul, SymplecticGroup.mem_iff']

/-- The symplectic adjoint anti-involution $A^* = -J A^{\mathsf{T}} J$ on $M_{2r}(F)$. -/
@[expose] def sympAdjoint {F : Type*} [CommRing F] {r : ℕ}
    (A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) :
    _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F :=
  (-_root_.Matrix.J (Fin r) F) * Aᵀ * _root_.Matrix.J (Fin r) F

@[simp]
theorem sympAdjoint_one {F : Type*} [CommRing F] {r : ℕ} :
    sympAdjoint (1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) = 1 := by
  dsimp only [sympAdjoint]
  rw [Matrix.transpose_one, Matrix.mul_one, Matrix.neg_J_mul_J]

@[simp]
theorem sympAdjoint_zero {F : Type*} [CommRing F] {r : ℕ} :
    sympAdjoint (0 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) = 0 := by
  simp [sympAdjoint]

theorem transpose_mul_J_eq_J_mul_sympAdjoint {F : Type*} [CommRing F] {r : ℕ}
    (A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) :
    Aᵀ * _root_.Matrix.J (Fin r) F = _root_.Matrix.J (Fin r) F * sympAdjoint A := by
  rw [sympAdjoint]
  calc Aᵀ * _root_.Matrix.J (Fin r) F
      = (_root_.Matrix.J (Fin r) F * (-_root_.Matrix.J (Fin r) F)) *
          Aᵀ * _root_.Matrix.J (Fin r) F := by
        rw [Matrix.J_mul_neg_J, Matrix.one_mul]
    _ = _root_.Matrix.J (Fin r) F * ((-_root_.Matrix.J (Fin r) F) *
          Aᵀ * _root_.Matrix.J (Fin r) F) := by simp only [Matrix.mul_assoc]

theorem sympAdjoint_add {F : Type*} [CommRing F] {r : ℕ}
    (A B : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) :
    sympAdjoint (A + B) = sympAdjoint A + sympAdjoint B := by
  dsimp only [sympAdjoint]
  rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

theorem sympAdjoint_sub {F : Type*} [CommRing F] {r : ℕ}
    (A B : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) :
    sympAdjoint (A - B) = sympAdjoint A - sympAdjoint B := by
  dsimp only [sympAdjoint]
  rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]

theorem sympAdjoint_smul {F : Type*} [CommRing F] {r : ℕ} (c : F)
    (A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) :
    sympAdjoint (c • A) = c • sympAdjoint A := by
  simp [sympAdjoint]

theorem sympAdjoint_mul {F : Type*} [CommRing F] {r : ℕ}
    (A B : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) :
    sympAdjoint (A * B) = sympAdjoint B * sympAdjoint A := by
  dsimp only [sympAdjoint]
  rw [Matrix.transpose_mul]
  calc (-_root_.Matrix.J (Fin r) F) * (Bᵀ * Aᵀ) * _root_.Matrix.J (Fin r) F
      = (-_root_.Matrix.J (Fin r) F) * Bᵀ * (_root_.Matrix.J (Fin r) F *
          (-_root_.Matrix.J (Fin r) F)) * Aᵀ * _root_.Matrix.J (Fin r) F := by
        rw [Matrix.J_mul_neg_J, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = ((-_root_.Matrix.J (Fin r) F) * Bᵀ * _root_.Matrix.J (Fin r) F) *
          ((-_root_.Matrix.J (Fin r) F) * Aᵀ * _root_.Matrix.J (Fin r) F) := by
        simp only [Matrix.mul_assoc]

theorem sympAdjoint_pow {F : Type*} [CommRing F] {r : ℕ}
    (A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) (n : ℕ) :
    sympAdjoint (A ^ n) = sympAdjoint A ^ n := by
  induction n with
  | zero => simp [sympAdjoint_one]
  | succ n ih => rw [pow_succ, pow_succ', sympAdjoint_mul, ih]

@[simp]
theorem sympAdjoint_sympAdjoint {F : Type*} [CommRing F] {r : ℕ}
    (A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) :
    sympAdjoint (sympAdjoint A) = A := by
  dsimp only [sympAdjoint]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg,
    Matrix.transpose_transpose, Matrix.J_transpose, neg_neg]
  have hJsq : _root_.Matrix.J (Fin r) F * _root_.Matrix.J (Fin r) F = -1 := by
    rw [← neg_eq_iff_eq_neg, ← Matrix.neg_mul, Matrix.neg_J_mul_J]
  calc (-_root_.Matrix.J (Fin r) F) *
        ((-_root_.Matrix.J (Fin r) F) * (A * _root_.Matrix.J (Fin r) F)) *
        _root_.Matrix.J (Fin r) F
      = ((-_root_.Matrix.J (Fin r) F) * (-_root_.Matrix.J (Fin r) F)) * A *
          (_root_.Matrix.J (Fin r) F * _root_.Matrix.J (Fin r) F) := by
        simp only [Matrix.mul_assoc]
    _ = (-1) * A * (-1) := by
        rw [neg_mul_neg, hJsq]
    _ = A := by simp

theorem sympAdjoint_aeval {F : Type*} [CommRing F] {r : ℕ}
    (A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) (p : F[X]) :
    sympAdjoint (Polynomial.aeval A p) = Polynomial.aeval (sympAdjoint A) p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, sympAdjoint_add, ihp, ihq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
      sympAdjoint_smul, sympAdjoint_pow]

theorem sympAdjoint_charpoly {F : Type*} [CommRing F] {r : ℕ}
    (A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) :
    (sympAdjoint A).charpoly = A.charpoly := by
  dsimp only [sympAdjoint]
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.J_mul_neg_J, Matrix.one_mul,
    Matrix.charpoly_transpose]

theorem isGSpMatrix_iff_sympAdjoint_mul {F : Type*} [CommRing F] {r : ℕ} {γ : F}
    {A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F} :
    IsGSpMatrix r γ A ↔ sympAdjoint A * A = γ • 1 := by
  constructor
  · intro hA
    calc sympAdjoint A * A
        = (-_root_.Matrix.J (Fin r) F) * (Aᵀ * _root_.Matrix.J (Fin r) F * A) := by
          dsimp only [sympAdjoint]; simp only [Matrix.mul_assoc]
      _ = (-_root_.Matrix.J (Fin r) F) * (γ • _root_.Matrix.J (Fin r) F) := by rw [hA]
      _ = γ • 1 := by rw [Matrix.mul_smul, Matrix.neg_J_mul_J]
  · intro hA
    calc Aᵀ * _root_.Matrix.J (Fin r) F * A
        = (_root_.Matrix.J (Fin r) F * (-_root_.Matrix.J (Fin r) F)) *
            Aᵀ * _root_.Matrix.J (Fin r) F * A := by
          rw [Matrix.J_mul_neg_J, Matrix.one_mul]
      _ = _root_.Matrix.J (Fin r) F * (sympAdjoint A * A) := by
          dsimp only [sympAdjoint]; simp only [Matrix.mul_assoc]
      _ = _root_.Matrix.J (Fin r) F * (γ • 1) := by rw [hA]
      _ = γ • _root_.Matrix.J (Fin r) F := by rw [Matrix.mul_smul, Matrix.mul_one]

theorem IsGSpMatrix.isUnit {F : Type*} [Field F] {r : ℕ} {γ : F} (hγ : γ ≠ 0)
    {A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F} (hA : IsGSpMatrix r γ A) :
    IsUnit A := by
  have hmul : (γ⁻¹ • sympAdjoint A) * A = 1 := by
    rw [Matrix.smul_mul, isGSpMatrix_iff_sympAdjoint_mul.mp hA, smul_smul, inv_mul_cancel₀ hγ,
      one_smul]
  have hdet : (γ⁻¹ • sympAdjoint A).det * A.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact hdet⟩)

theorem IsGSpMatrix.mul_sympAdjoint {F : Type*} [Field F] {r : ℕ} {γ : F} (hγ : γ ≠ 0)
    {A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F} (hA : IsGSpMatrix r γ A) :
    A * sympAdjoint A = γ • 1 := by
  obtain ⟨u, hu⟩ := hA.isUnit hγ
  have hleft : (γ⁻¹ • sympAdjoint A) * (u : _root_.Matrix _ _ F) = 1 := by
    rw [hu, Matrix.smul_mul, isGSpMatrix_iff_sympAdjoint_mul.mp hA, smul_smul,
      inv_mul_cancel₀ hγ, one_smul]
  have hinv : γ⁻¹ • sympAdjoint A = ((u⁻¹ : _) : _root_.Matrix _ _ F) := by
    calc γ⁻¹ • sympAdjoint A
        = (γ⁻¹ • sympAdjoint A) *
            ((u : _root_.Matrix _ _ F) * ((u⁻¹ : _) : _root_.Matrix _ _ F)) := by simp
      _ = ((γ⁻¹ • sympAdjoint A) * (u : _root_.Matrix _ _ F)) *
            ((u⁻¹ : _) : _root_.Matrix _ _ F) := by rw [Matrix.mul_assoc]
      _ = ((u⁻¹ : _) : _root_.Matrix _ _ F) := by rw [hleft, Matrix.one_mul]
  have hright : A * (γ⁻¹ • sympAdjoint A) = 1 := by rw [hinv, ← hu]; simp
  calc A * sympAdjoint A
      = γ • (A * (γ⁻¹ • sympAdjoint A)) := by
        rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hγ, one_smul]
    _ = γ • 1 := by rw [hright]

theorem IsGSpMatrix.mul {F : Type*} [CommRing F] {r : ℕ} {γ₁ γ₂ : F}
    {A B : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F}
    (hA : IsGSpMatrix r γ₁ A) (hB : IsGSpMatrix r γ₂ B) :
    IsGSpMatrix r (γ₁ * γ₂) (A * B) := by
  rw [isGSpMatrix_iff_sympAdjoint_mul] at hA hB ⊢
  rw [sympAdjoint_mul]
  calc sympAdjoint B * sympAdjoint A * (A * B)
      = sympAdjoint B * (sympAdjoint A * A) * B := by simp only [Matrix.mul_assoc]
    _ = sympAdjoint B * (γ₁ • 1) * B := by rw [hA]
    _ = γ₁ • (sympAdjoint B * B) := by simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    _ = γ₁ • (γ₂ • 1) := by rw [hB]
    _ = (γ₁ * γ₂) • 1 := by rw [smul_smul]

@[simp]
theorem IsGSpMatrix.one {F : Type*} [CommRing F] {r : ℕ} :
    IsGSpMatrix r (1 : F) (1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) := by
  simp [IsGSpMatrix]

theorem sympAdjoint_mem_symplecticGroup {F : Type*} [CommRing F] {r : ℕ}
    (g : symplecticGroup (Fin r) F) :
    sympAdjoint (g.1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) =
      ((g⁻¹ : symplecticGroup (Fin r) F).1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) := by
  have hgT : (g.1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F)ᵀ *
      _root_.Matrix.J (Fin r) F * (g.1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) =
      _root_.Matrix.J (Fin r) F := SymplecticGroup.mem_iff'.mp g.2
  have h1 : sympAdjoint (g.1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) * g.1 = 1 := by
    have := isGSpMatrix_iff_sympAdjoint_mul.mp
      (show IsGSpMatrix r 1 g.1 by simpa [IsGSpMatrix] using hgT)
    simpa using this
  have h2 : (g.1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) *
      ((g⁻¹ : symplecticGroup (Fin r) F).1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) =
      1 :=
    congrArg (fun x : symplecticGroup (Fin r) F ↦ x.1) (mul_inv_cancel g)
  calc sympAdjoint (g.1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F)
      = sympAdjoint (g.1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) * (g.1 * (g⁻¹).1) := by
        rw [h2, Matrix.mul_one]
    _ = (sympAdjoint (g.1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) * g.1) * (g⁻¹).1 := by
        rw [Matrix.mul_assoc]
    _ = (g⁻¹).1 := by rw [h1, Matrix.one_mul]

/-- The raw $\gamma$-dual polynomial $X^{\deg p} p(\gamma / X) =
\sum_{j=0}^{\deg p} a_j \gamma^j X^{\deg p - j}$. -/
@[expose] noncomputable def gammaDualRaw {F : Type*} [CommRing F] (γ : F) (p : F[X]) : F[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff j * γ ^ j) * X ^ (p.natDegree - j)

/-- The monic $\gamma$-dual polynomial $\tilde{p}(X) = p(0)^{-1} X^{\deg p} p(\gamma / X)$. -/
@[expose] noncomputable def gammaDual {F : Type*} [Field F] (γ : F) (p : F[X]) : F[X] :=
  Polynomial.C (p.coeff 0)⁻¹ * gammaDualRaw γ p

theorem aeval_smul_inv_gammaDualRaw {F R : Type*} [CommRing F] [Ring R] [Algebra F R]
    (γ : F) (p : F[X]) (u : Rˣ) :
    Polynomial.aeval (γ • ((u⁻¹ : Rˣ) : R)) (gammaDualRaw γ p) =
      γ ^ p.natDegree • (((u⁻¹ : Rˣ) : R) ^ p.natDegree * Polynomial.aeval (u : R) p) := by
  classical
  have hterm : ∀ j ∈ Finset.range (p.natDegree + 1),
      Polynomial.aeval (γ • ((u⁻¹ : Rˣ) : R))
        (Polynomial.C (p.coeff j * γ ^ j) * X ^ (p.natDegree - j)) =
      γ ^ p.natDegree • (((u⁻¹ : Rˣ) : R) ^ p.natDegree * (p.coeff j • (u : R) ^ j)) := by
    intro j hj
    have hjle : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, smul_pow,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul,
      smul_smul, mul_assoc, ← pow_add, show j + (p.natDegree - j) = p.natDegree by omega]
    have hpow : ((u⁻¹ : Rˣ) : R) ^ p.natDegree * (u : R) ^ j =
        ((u⁻¹ : Rˣ) : R) ^ (p.natDegree - j) := by
      have h1 : ((u⁻¹ : Rˣ) : R) ^ p.natDegree =
          ((u⁻¹ : Rˣ) : R) ^ (p.natDegree - j) * ((u⁻¹ : Rˣ) : R) ^ j := by
        rw [← pow_add, show p.natDegree - j + j = p.natDegree by omega]
      have h2 : ((u⁻¹ : Rˣ) : R) ^ j * (u : R) ^ j = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          inv_pow, inv_mul_cancel, Units.val_one]
      rw [h1, mul_assoc, h2, mul_one]
    rw [hpow, mul_comm (γ ^ p.natDegree)]
  rw [gammaDualRaw, map_sum, Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← Finset.mul_sum]
  congr 2
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem coeff_gammaDualRaw {F : Type*} [CommRing F] (γ : F) (p : F[X]) (k : ℕ) :
    (gammaDualRaw γ p).coeff k =
      if k ≤ p.natDegree then p.coeff (p.natDegree - k) * γ ^ (p.natDegree - k) else 0 := by
  change Polynomial.lcoeff F k (gammaDualRaw γ p) = _
  rw [gammaDualRaw, map_sum]
  change ∑ j ∈ Finset.range (p.natDegree + 1),
      (Polynomial.C (p.coeff j * γ ^ j) * X ^ (p.natDegree - j)).coeff k = _
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ p.natDegree
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single (p.natDegree - k)]
    · rw [ite_eq_left_iff]; intro h; exact absurd (by omega) h
    · intro j hj hne
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ite_eq_right_iff]; intro h; omega
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [ite_eq_right_iff]; intro h; omega

theorem coeff_gammaDual {F : Type*} [Field F] (γ : F) (p : F[X]) (k : ℕ) :
    (gammaDual γ p).coeff k =
      if k ≤ p.natDegree then
        (p.coeff 0)⁻¹ * (p.coeff (p.natDegree - k) * γ ^ (p.natDegree - k))
      else 0 := by
  rw [gammaDual, Polynomial.coeff_C_mul, coeff_gammaDualRaw]
  split_ifs <;> simp

theorem C_coeff_zero_mul_gammaDual {F : Type*} [Field F] (γ : F) {p : F[X]} (hp0 : p.coeff 0 ≠ 0) :
    Polynomial.C (p.coeff 0) * gammaDual γ p = gammaDualRaw γ p := by
  rw [gammaDual, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hp0, map_one, one_mul]

theorem aeval_smul_inv_gammaDual {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (γ : F) (p : F[X]) (u : Rˣ) :
    Polynomial.aeval (γ • ((u⁻¹ : Rˣ) : R)) (gammaDual γ p) =
      (p.coeff 0)⁻¹ • (γ ^ p.natDegree •
        (((u⁻¹ : Rˣ) : R) ^ p.natDegree * Polynomial.aeval (u : R) p)) := by
  rw [gammaDual, map_mul, Polynomial.aeval_C, aeval_smul_inv_gammaDualRaw,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem gammaDualRaw_mul {F : Type*} [Field F] (γ : F) {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    gammaDualRaw γ (p * q) = gammaDualRaw γ p * gammaDualRaw γ q := by
  have hd : (p * q).natDegree = p.natDegree + q.natDegree := Polynomial.natDegree_mul hp hq
  ext k
  rw [coeff_gammaDualRaw, hd]
  conv_rhs => rw [Polynomial.coeff_mul]
  have hrhs : ∑ x ∈ Finset.antidiagonal k,
      (gammaDualRaw γ p).coeff x.1 * (gammaDualRaw γ q).coeff x.2 =
      ∑ x ∈ Finset.antidiagonal k,
        (if x.1 ≤ p.natDegree ∧ x.2 ≤ q.natDegree then
          p.coeff (p.natDegree - x.1) * q.coeff (q.natDegree - x.2) *
            γ ^ (p.natDegree - x.1 + (q.natDegree - x.2)) else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [coeff_gammaDualRaw, coeff_gammaDualRaw]
    by_cases h1 : x.1 ≤ p.natDegree <;> by_cases h2 : x.2 ≤ q.natDegree <;>
      simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul]
    rw [pow_add]; ring
  rw [hrhs]
  by_cases hk : k ≤ p.natDegree + q.natDegree
  · simp only [hk, ↓reduceIte]
    rw [Polynomial.coeff_mul, Finset.sum_mul]
    have hl : ∑ x ∈ Finset.antidiagonal (p.natDegree + q.natDegree - k),
        p.coeff x.1 * q.coeff x.2 * γ ^ (p.natDegree + q.natDegree - k) =
        ∑ x ∈ (Finset.antidiagonal (p.natDegree + q.natDegree - k)).filter
          (fun x ↦ x.1 ≤ p.natDegree ∧ x.2 ≤ q.natDegree),
          p.coeff x.1 * q.coeff x.2 * γ ^ (p.natDegree + q.natDegree - k) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      by_cases hx1 : x.1 ≤ p.natDegree
      · have hx2 : q.natDegree < x.2 := hnot hx hx1
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx2, mul_zero, zero_mul]
      · have hx1' : p.natDegree < x.1 := Nat.lt_of_not_ge hx1
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx1', zero_mul, zero_mul]
    have hr : ∑ y ∈ Finset.antidiagonal k,
        (if y.1 ≤ p.natDegree ∧ y.2 ≤ q.natDegree then
          p.coeff (p.natDegree - y.1) * q.coeff (q.natDegree - y.2) *
            γ ^ (p.natDegree - y.1 + (q.natDegree - y.2)) else 0) =
        ∑ y ∈ (Finset.antidiagonal k).filter (fun y ↦ y.1 ≤ p.natDegree ∧ y.2 ≤ q.natDegree),
          p.coeff (p.natDegree - y.1) * q.coeff (q.natDegree - y.2) *
            γ ^ (p.natDegree - y.1 + (q.natDegree - y.2)) := by
      rw [← Finset.sum_filter]
    rw [hl, hr]
    refine Finset.sum_bij (fun x _ ↦ (p.natDegree - x.1, q.natDegree - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, Nat.sub_le _ _, Nat.sub_le _ _⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_filter] at hx₁ hx₂
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      exact Prod.ext (by omega) (by omega)
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hy
      refine ⟨(p.natDegree - y.1, q.natDegree - y.2), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_antidiagonal]
        exact ⟨by omega, Nat.sub_le _ _, Nat.sub_le _ _⟩
      · exact Prod.ext (by omega) (by omega)
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
      have h1 : p.natDegree - (p.natDegree - x.1) = x.1 := by omega
      have h2 : q.natDegree - (q.natDegree - x.2) = x.2 := by omega
      rw [h1, h2, hx.1]
  · simp only [hk, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    rw [Finset.mem_antidiagonal] at hy
    simp only [show ¬(y.1 ≤ p.natDegree ∧ y.2 ≤ q.natDegree) by omega, ↓reduceIte]

theorem gammaDualRaw_coeff_zero {F : Type*} [CommRing F] (γ : F) (p : F[X]) :
    (gammaDualRaw γ p).coeff 0 = p.leadingCoeff * γ ^ p.natDegree := by
  rw [coeff_gammaDualRaw]
  simp only [Nat.zero_le, Nat.sub_zero, ↓reduceIte, Polynomial.coeff_natDegree]

theorem gammaDualRaw_coeff_natDegree {F : Type*} [CommRing F] (γ : F) (p : F[X]) :
    (gammaDualRaw γ p).coeff p.natDegree = p.coeff 0 := by
  rw [coeff_gammaDualRaw]
  simp

theorem gammaDualRaw_natDegree_le {F : Type*} [CommRing F] (γ : F) (p : F[X]) :
    (gammaDualRaw γ p).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.sub_le _ _)

theorem gammaDual_natDegree {F : Type*} [Field F] (γ : F) {p : F[X]} (hp0 : p.coeff 0 ≠ 0) :
    (gammaDual γ p).natDegree = p.natDegree := by
  apply le_antisymm
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (gammaDualRaw_natDegree_le γ p)
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [gammaDual, Polynomial.coeff_C_mul, gammaDualRaw_coeff_natDegree, inv_mul_cancel₀ hp0]
    exact one_ne_zero

theorem gammaDual_monic {F : Type*} [Field F] (γ : F) {p : F[X]} (hp0 : p.coeff 0 ≠ 0) :
    (gammaDual γ p).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, gammaDual_natDegree γ hp0, gammaDual,
    Polynomial.coeff_C_mul, gammaDualRaw_coeff_natDegree, inv_mul_cancel₀ hp0]

theorem gammaDual_coeff_zero {F : Type*} [Field F] (γ : F) (p : F[X]) :
    (gammaDual γ p).coeff 0 = (p.coeff 0)⁻¹ * (p.leadingCoeff * γ ^ p.natDegree) := by
  rw [gammaDual, Polynomial.coeff_C_mul, gammaDualRaw_coeff_zero]

theorem gammaDual_mul {F : Type*} [Field F] (γ : F) {p q : F[X]}
    (hp0 : p.coeff 0 ≠ 0) (hq0 : q.coeff 0 ≠ 0) :
    gammaDual γ (p * q) = gammaDual γ p * gammaDual γ q := by
  have hp : p ≠ 0 := fun h ↦ hp0 (by simp [h])
  have hq : q ≠ 0 := fun h ↦ hq0 (by simp [h])
  simp only [gammaDual, gammaDualRaw_mul γ hp hq, Polynomial.mul_coeff_zero, mul_inv, map_mul]
  ring

theorem gammaDual_involutive {F : Type*} [Field F] {γ : F} (hγ : γ ≠ 0) {p : F[X]}
    (hmon : p.Monic) (hp0 : p.coeff 0 ≠ 0) :
    gammaDual γ (gammaDual γ p) = p := by
  have hq0 : (gammaDual γ p).coeff 0 ≠ 0 := by
    rw [gammaDual_coeff_zero, hmon.leadingCoeff, one_mul]
    exact mul_ne_zero (inv_ne_zero hp0) (pow_ne_zero _ hγ)
  have hdeg : (gammaDual γ p).natDegree = p.natDegree := gammaDual_natDegree γ hp0
  ext k
  by_cases hk : k ≤ p.natDegree
  · rw [gammaDual, Polynomial.coeff_C_mul, coeff_gammaDualRaw, hdeg]
    simp only [hk, ↓reduceIte]
    rw [gammaDual_coeff_zero, hmon.leadingCoeff, one_mul]
    rw [gammaDual, Polynomial.coeff_C_mul, coeff_gammaDualRaw]
    have hsub_le : p.natDegree - k ≤ p.natDegree := Nat.sub_le _ _
    have hsub_eq : p.natDegree - (p.natDegree - k) = k := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsub_le h), hsub_eq]
    have hpow : γ ^ k * γ ^ (p.natDegree - k) = γ ^ p.natDegree := by
      rw [← pow_add, show k + (p.natDegree - k) = p.natDegree by omega]
    field_simp [hp0, pow_ne_zero _ hγ]
    calc p.coeff k * γ ^ k * γ ^ (p.natDegree - k)
        = p.coeff k * (γ ^ k * γ ^ (p.natDegree - k)) := mul_assoc _ _ _
      _ = p.coeff k * γ ^ p.natDegree := by rw [hpow]
      _ = γ ^ p.natDegree * p.coeff k := mul_comm _ _
  · have hk1 : p.natDegree < k := Nat.lt_of_not_ge hk
    have hk2 : (gammaDual γ (gammaDual γ p)).natDegree < k := by
      rw [gammaDual_natDegree γ hq0, hdeg]; exact hk1
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk2, Polynomial.coeff_eq_zero_of_natDegree_lt hk1]

theorem gammaDual_irreducible {F : Type*} [Field F] {γ : F} (hγ : γ ≠ 0) {p : F[X]}
    (hmon : p.Monic) (hp0 : p.coeff 0 ≠ 0) (hirr : Irreducible p) :
    Irreducible (gammaDual γ p) := by
  have hq0 : (gammaDual γ p).coeff 0 ≠ 0 := by
    rw [gammaDual_coeff_zero, hmon.leadingCoeff, one_mul]
    exact mul_ne_zero (inv_ne_zero hp0) (pow_ne_zero _ hγ)
  have hqdeg : (gammaDual γ p).natDegree = p.natDegree := gammaDual_natDegree γ hp0
  have hp_pos : 0 < p.natDegree := hirr.natDegree_pos
  refine ⟨?_, ?_⟩
  · intro hunit
    have := Polynomial.natDegree_eq_zero_of_isUnit hunit
    omega
  · intro a b hab
    have ha0 : a.coeff 0 ≠ 0 := fun h ↦ hq0 (by rw [hab, Polynomial.mul_coeff_zero, h, zero_mul])
    have hb0 : b.coeff 0 ≠ 0 := fun h ↦ hq0 (by rw [hab, Polynomial.mul_coeff_zero, h, mul_zero])
    have hprod : p = gammaDual γ a * gammaDual γ b := by
      rw [← gammaDual_mul γ ha0 hb0, ← hab, gammaDual_involutive hγ hmon hp0]
    rcases hirr.isUnit_or_isUnit hprod with hua | hub
    · left
      have hda : a.natDegree = 0 := by
        have := Polynomial.natDegree_eq_zero_of_isUnit hua
        rwa [gammaDual_natDegree γ ha0] at this
      rw [Polynomial.eq_C_of_natDegree_eq_zero hda]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha0)
    · right
      have hdb : b.natDegree = 0 := by
        have := Polynomial.natDegree_eq_zero_of_isUnit hub
        rwa [gammaDual_natDegree γ hb0] at this
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdb]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb0)

private theorem charpoly_coeff_zero_eq {F : Type*} [CommRing F] {n : Type*} [Fintype n]
    [DecidableEq n] (A : _root_.Matrix n n F) :
    A.charpoly.coeff 0 = (-1 : F) ^ Fintype.card n * A.det := by
  have h0 : A.charpoly.coeff 0 = A.charpoly.eval 0 := Polynomial.coeff_zero_eq_eval_zero _
  rw [h0, Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have hmat : (Polynomial.evalRingHom (0 : F)).mapMatrix A.charmatrix = -A := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.charmatrix, h]
  rw [hmat, Matrix.det_neg]

/-- The characteristic polynomial of any `A ∈ GSp(2r, F)^γ` (with `γ ≠ 0`) is $\gamma$-self-dual
and has nonzero constant term. -/
theorem gammaDual_charpoly_of_isGSpMatrix {F : Type*} [Field F] {r : ℕ} {γ : F} (hγ : γ ≠ 0)
    {A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F} (hA : IsGSpMatrix r γ A) :
    A.charpoly.coeff 0 ≠ 0 ∧ gammaDual γ A.charpoly = A.charpoly := by
  have hdet_ne : A.det ≠ 0 := by
    have hu := hA.isUnit hγ
    exact ((Matrix.isUnit_iff_isUnit_det A).mp hu).ne_zero
  have hc0 : A.charpoly.coeff 0 ≠ 0 := by
    rw [charpoly_coeff_zero_eq]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hdet_ne
  refine ⟨hc0, ?_⟩
  have hdeg : A.charpoly.natDegree = 2 * r := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨u, hu⟩ := hA.isUnit hγ
  set uinv : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F :=
    ((u⁻¹ : (_root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F)ˣ) :
      _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F)
  have huinv_u : uinv * u.1 = 1 := by dsimp only [uinv]; exact Units.inv_mul u
  have hsymp : sympAdjoint A = γ • uinv := by
    have h1 := hA.mul_sympAdjoint hγ
    calc sympAdjoint A
        = (uinv * u.1) * sympAdjoint A := by rw [huinv_u, Matrix.one_mul]
      _ = uinv * (A * sympAdjoint A) := by rw [hu, Matrix.mul_assoc]
      _ = uinv * (γ • 1) := by rw [h1]
      _ = γ • uinv := by rw [Matrix.mul_smul, Matrix.mul_one]
  let K := FractionRing F[X]
  let ι : F[X] →+* K := algebraMap F[X] K
  have hι_inj : Function.Injective ι := IsFractionRing.injective F[X] K
  apply hι_inj
  have hX_ne : ι X ≠ 0 := by
    intro h; exact Polynomial.X_ne_zero (hι_inj (h.trans (map_zero ι).symm))
  have h1 : ι A.charpoly = ι ((γ • uinv).charpoly) := by
    rw [← hsymp, sympAdjoint_charpoly]
  rw [h1]
  have hchar_map : ∀ M : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F,
      ι M.charpoly = (Matrix.scalar (Fin r ⊕ Fin r) (ι X) -
        M.map (ι.comp Polynomial.C)).det := by
    intro M
    rw [Matrix.charpoly, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal, h]
  have hdet_u : (u.1.map (ι.comp Polynomial.C)).det = ι (Polynomial.C u.1.det) := by
    change ((ι.comp Polynomial.C).mapMatrix u.1).det = _
    rw [← RingHom.map_det]; rfl
  have hdet_u_ne : (u.1.map (ι.comp Polynomial.C)).det ≠ 0 := by
    rw [hdet_u]
    intro h
    have : Polynomial.C u.1.det = 0 := hι_inj (h.trans (map_zero ι).symm)
    have : u.1.det = 0 := Polynomial.C_eq_zero.mp this
    rw [hu] at this
    exact hdet_ne this
  have hmat :
      (Matrix.scalar (Fin r ⊕ Fin r) (ι X) - ((γ • uinv).map (ι.comp Polynomial.C))) *
      (u.1.map (ι.comp Polynomial.C)) =
      (-(ι X)) • (Matrix.scalar (Fin r ⊕ Fin r) (ι (Polynomial.C γ) * (ι X)⁻¹) -
        u.1.map (ι.comp Polynomial.C)) := by
    have hmul1 : (uinv.map (ι.comp Polynomial.C)) * (u.1.map (ι.comp Polynomial.C)) = 1 := by
      rw [← Matrix.map_mul, huinv_u, Matrix.map_one _ (map_zero _) (map_one _)]
    have hsmul_map : (γ • uinv).map (ι.comp Polynomial.C) =
        ι (Polynomial.C γ) • uinv.map (ι.comp Polynomial.C) := by
      ext i j; simp
    rw [hsmul_map, Matrix.sub_mul, Matrix.smul_mul, hmul1]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul, neg_mul]
      field_simp [hX_ne]
      ring
    · simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.smul_apply,
        Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul, mul_zero, sub_zero,
        zero_sub, neg_mul]
      ring
  have hdet_eq :
      ι ((γ • uinv).charpoly) * (u.1.map (ι.comp Polynomial.C)).det =
      (ι X) ^ (2 * r) *
        (Matrix.scalar (Fin r ⊕ Fin r) (ι (Polynomial.C γ) * (ι X)⁻¹) -
          u.1.map (ι.comp Polynomial.C)).det := by
    rw [hchar_map, ← Matrix.det_mul, hmat, Matrix.det_smul, Fintype.card_sum, Fintype.card_fin,
      show r + r = 2 * r by omega, neg_pow, Even.neg_one_pow (even_two_mul r), one_mul]
  have heval :
      (Matrix.scalar (Fin r ⊕ Fin r) (ι (Polynomial.C γ) * (ι X)⁻¹) -
        u.1.map (ι.comp Polynomial.C)).det =
      Polynomial.eval₂ (ι.comp Polynomial.C) (ι (Polynomial.C γ) * (ι X)⁻¹) A.charpoly := by
    rw [← hu, Matrix.charpoly, ← Polynomial.coe_eval₂RingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal, h]
  have hraw :
      (ι X) ^ (2 * r) *
        Polynomial.eval₂ (ι.comp Polynomial.C) (ι (Polynomial.C γ) * (ι X)⁻¹) A.charpoly =
      ι (gammaDualRaw γ A.charpoly) := by
    rw [Polynomial.eval₂_eq_sum_range, hdeg, Finset.mul_sum, gammaDualRaw, hdeg, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [RingHom.comp_apply, map_mul, map_pow, mul_pow]
    have hXpow : (ι X) ^ (2 * r) * ((ι X)⁻¹) ^ j = (ι X) ^ (2 * r - j) := by
      rw [inv_pow]
      have : (ι X) ^ (2 * r) = (ι X) ^ (2 * r - j) * (ι X) ^ j := by
        rw [← pow_add, show 2 * r - j + j = 2 * r by omega]
      rw [this, mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hX_ne), mul_one]
    calc (ι X) ^ (2 * r) * (ι (Polynomial.C (A.charpoly.coeff j)) *
            (ι (Polynomial.C γ) ^ j * (ι X)⁻¹ ^ j))
        = ι (Polynomial.C (A.charpoly.coeff j)) * ι (Polynomial.C γ) ^ j *
            ((ι X) ^ (2 * r) * (ι X)⁻¹ ^ j) := by ring
      _ = ι (Polynomial.C (A.charpoly.coeff j)) * ι (Polynomial.C γ) ^ j *
            (ι X) ^ (2 * r - j) := by rw [hXpow]
  have hc0_eq : A.charpoly.coeff 0 = u.1.det := by
    rw [charpoly_coeff_zero_eq, Fintype.card_sum, Fintype.card_fin,
      show r + r = 2 * r by omega, Even.neg_one_pow (even_two_mul r), one_mul, hu]
  rw [heval, hraw] at hdet_eq
  rw [gammaDual, map_mul, hc0_eq]
  apply mul_right_cancel₀ hdet_u_ne
  rw [hdet_eq, hdet_u, mul_assoc, mul_comm (ι (gammaDualRaw γ A.charpoly)), ← mul_assoc,
    ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel₀ (by rwa [← hc0_eq]), map_one, one_mul]

/-- The reversed characteristic polynomial $\det(I - T A)$ uniquely determines `A.charpoly`. -/
theorem charpoly_eq_of_revCharpoly_eq {F : Type*} [CommRing F] {n : Type*} [Fintype n]
    [DecidableEq n] {A B : _root_.Matrix n n F} (hrev : revCharpoly A = revCharpoly B) :
    A.charpoly = B.charpoly := by
  rcases subsingleton_or_nontrivial F with _ | _
  · exact Subsingleton.elim _ _
  ext k
  by_cases hk : k ≤ Fintype.card n
  · have h1 := coeff_charpoly_sub_eq_coeff_revCharpoly A
      (i := Fintype.card n - k) (Nat.sub_le _ _)
    have h2 := coeff_charpoly_sub_eq_coeff_revCharpoly B
      (i := Fintype.card n - k) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hk] at h1 h2
    rw [h1, h2, hrev]
  · have hgt : Fintype.card n < k := Nat.lt_of_not_ge hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [Matrix.charpoly_natDegree_eq_dim]; exact hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [Matrix.charpoly_natDegree_eq_dim]; exact hgt)]

/-- **Symplectic Jordan–Chevalley splitting**: if $A \in \mathrm{GSp}(2r, F)^\gamma$
($\gamma \ne 0$) is annihilated by $p^e$ for a separable, $\gamma$-self-dual polynomial $p$ with
$p(0) \ne 0$, then the Hensel–Newton semisimple part $S = Q(A)$ satisfies
$S \in \mathrm{GSp}(2r, F)^\gamma$, $p(S) = 0$, $S$ commutes with $A$, and
$U = S^{-1} A \in \mathrm{Sp}(2r, F)$ is unipotent. -/
theorem semisimple_part_isGSpMatrix_and_unipotent {F : Type*} [Field F] {r : ℕ} {γ : F}
    (hγ : γ ≠ 0) {p : F[X]} (hp0 : p.coeff 0 ≠ 0)
    (hself : gammaDual γ p = p) (hsep : IsCoprime p (Polynomial.derivative p))
    {A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F} (hA : IsGSpMatrix r γ A)
    {e : ℕ} (hAe : Polynomial.aeval A (p ^ e) = 0) :
    ∃ (S : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F)
      (U : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F),
      IsGSpMatrix r γ S ∧ Polynomial.aeval S p = 0 ∧
      IsGSpMatrix r 1 U ∧ IsNilpotent (U - 1) ∧
      Commute S U ∧ A = S * U ∧
      (∀ B, Commute A B → Commute S B) := by
  have hcomm_poly : ∀ (q : F[X])
      (X Y : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F),
      Commute X Y → Commute (Polynomial.aeval X q) Y := by
    intro q X Y hXY
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => rw [map_add]; exact ih₁.add_left ih₂
    | monomial k c =>
      rw [Polynomial.aeval_monomial]
      exact (Algebra.commute_algebraMap_left c Y).mul_left (hXY.pow_left k)
  obtain ⟨Q, hSp, hAS_nil, _⟩ := exists_semisimple_nilpotent_decomp hsep hAe
  set S : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F := Polynomial.aeval A Q
  have hcomm_A : ∀ B, Commute A B → Commute S B := fun B hAB ↦ hcomm_poly Q A B hAB
  have hS_unit : IsUnit S := by
    have hsplit : p = Polynomial.C (p.coeff 0) + X * p.divX := by
      rw [add_comm, Polynomial.X_mul_divX_add]
    have h0 := hSp
    rw [hsplit, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one] at h0
    have hinv_eq : S * (-(p.coeff 0)⁻¹ • Polynomial.aeval S p.divX) = 1 := by
      have h1 : S * Polynomial.aeval S p.divX = -(p.coeff 0 • (1 : _root_.Matrix _ _ F)) :=
        eq_neg_of_add_eq_zero_right h0
      rw [Matrix.mul_smul, h1, neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hp0,
        one_smul]
    have hdet : S.det * (-(p.coeff 0)⁻¹ • Polynomial.aeval S p.divX).det = 1 := by
      rw [← Matrix.det_mul, hinv_eq, Matrix.det_one]
    exact (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_exists_inv.mpr ⟨_, hdet⟩)
  obtain ⟨uS, huS⟩ := hS_unit
  obtain ⟨uA, huA⟩ := hA.isUnit hγ
  set Sinv : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F :=
    ((uS⁻¹ : (_root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F)ˣ) :
      _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F)
  set Ainv : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F :=
    ((uA⁻¹ : (_root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F)ˣ) :
      _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F)
  have hSSinv : S * Sinv = 1 := by dsimp only [Sinv]; rw [← huS]; exact Units.mul_inv uS
  have hSinvS : Sinv * S = 1 := by dsimp only [Sinv]; rw [← huS]; exact Units.inv_mul uS
  have hAAinv : A * Ainv = 1 := by dsimp only [Ainv]; rw [← huA]; exact Units.mul_inv uA
  have hAinvA : Ainv * A = 1 := by dsimp only [Ainv]; rw [← huA]; exact Units.inv_mul uA
  have hA_symp : sympAdjoint A = γ • Ainv := by
    have h1 := hA.mul_sympAdjoint hγ
    calc sympAdjoint A
        = (Ainv * A) * sympAdjoint A := by rw [hAinvA, Matrix.one_mul]
      _ = Ainv * (A * sympAdjoint A) := Matrix.mul_assoc _ _ _
      _ = Ainv * (γ • 1) := by rw [h1]
      _ = γ • Ainv := by rw [Matrix.mul_smul, Matrix.mul_one]
  have huS_symp_mul : sympAdjoint S * sympAdjoint Sinv = 1 := by
    rw [← sympAdjoint_mul, hSinvS, sympAdjoint_one]
  have huS_symp_mul' : sympAdjoint Sinv * sympAdjoint S = 1 := by
    rw [← sympAdjoint_mul, hSSinv, sympAdjoint_one]
  let uSstar : (_root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F)ˣ :=
    ⟨sympAdjoint S, sympAdjoint Sinv, huS_symp_mul, huS_symp_mul'⟩
  set S' : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F := γ • sympAdjoint Sinv
  have hcomm_A_Ainv : Commute A Ainv := by change A * Ainv = Ainv * A; rw [hAAinv, hAinvA]
  have hcomm_A_Asymp : Commute A (sympAdjoint A) := by
    rw [hA_symp]; exact hcomm_A_Ainv.smul_right γ
  have hcomm_A_Sstar : Commute A (sympAdjoint S) := by
    have : sympAdjoint S = Polynomial.aeval (sympAdjoint A) Q := sympAdjoint_aeval A Q
    rw [this]; exact (hcomm_poly Q (sympAdjoint A) A hcomm_A_Asymp.symm).symm
  have hcomm_A_S' : Commute A S' := by
    have hinv_comm : Commute A (sympAdjoint Sinv) := by
      change A * sympAdjoint Sinv = sympAdjoint Sinv * A
      calc A * sympAdjoint Sinv
          = (sympAdjoint Sinv * sympAdjoint S) * A * sympAdjoint Sinv := by
            rw [huS_symp_mul', Matrix.one_mul]
        _ = sympAdjoint Sinv * (sympAdjoint S * A) * sympAdjoint Sinv := by
            simp only [Matrix.mul_assoc]
        _ = sympAdjoint Sinv * (A * sympAdjoint S) * sympAdjoint Sinv := by
            rw [← hcomm_A_Sstar.eq]
        _ = sympAdjoint Sinv * A := by
            simp only [Matrix.mul_assoc, huS_symp_mul, Matrix.mul_one]
    exact hinv_comm.smul_right γ
  have hcomm_S_S' : Commute S S' := hcomm_A S' hcomm_A_S'
  have hS'_p : Polynomial.aeval S' p = 0 := by
    have hraw : Polynomial.aeval S' (gammaDualRaw γ p) = 0 := by
      have hS'_eq : S' = γ • ((uSstar⁻¹ : (_root_.Matrix (Fin r ⊕ Fin r)
          (Fin r ⊕ Fin r) F)ˣ) : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) := rfl
      rw [hS'_eq, aeval_smul_inv_gammaDualRaw]
      have hstar_p : Polynomial.aeval uSstar.1 p = 0 := by
        change Polynomial.aeval (sympAdjoint S) p = 0
        rw [← sympAdjoint_aeval, hSp, sympAdjoint_zero]
      rw [hstar_p, mul_zero, smul_zero]
    have hgd := congrArg (Polynomial.aeval S') hself
    rw [gammaDual, map_mul, Polynomial.aeval_C, hraw, mul_zero] at hgd
    exact hgd.symm
  have hcomm_S_A : Commute S A := hcomm_A A (Commute.refl A)
  have hcomm_S_Sinv : Commute S Sinv := by change S * Sinv = Sinv * S; rw [hSSinv, hSinvS]
  have hcomm_A_Sinv : Commute A Sinv := by
    change A * Sinv = Sinv * A
    calc A * Sinv
        = (Sinv * S) * A * Sinv := by rw [hSinvS, Matrix.one_mul]
      _ = Sinv * (S * A) * Sinv := by simp only [Matrix.mul_assoc]
      _ = Sinv * (A * S) * Sinv := by rw [hcomm_S_A.eq]
      _ = Sinv * A := by simp only [Matrix.mul_assoc, hSSinv, Matrix.mul_one]
  have hAS'_nil : IsNilpotent (A - S') := by
    have hA_eq : A = γ • sympAdjoint Ainv := by
      have := congrArg sympAdjoint hA_symp
      rw [sympAdjoint_sympAdjoint, sympAdjoint_smul] at this
      exact this
    have hdiff : A - S' = γ • sympAdjoint (Ainv * (S - A) * Sinv) := by
      have hmid : Ainv - Sinv = Ainv * (S - A) * Sinv := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
        calc Ainv - Sinv
            = Ainv * (S * Sinv) - (Ainv * A) * Sinv := by
              rw [hSSinv, hAinvA, Matrix.mul_one, Matrix.one_mul]
          _ = Ainv * S * Sinv - Ainv * A * Sinv := by simp only [Matrix.mul_assoc]
      dsimp only [S']
      rw [← hmid, sympAdjoint_sub, smul_sub, ← hA_eq]
    rw [hdiff]
    have hcomm_SA_Ainv : Commute (S - A) Ainv :=
      (hcomm_A Ainv hcomm_A_Ainv).sub_left hcomm_A_Ainv
    have hAinv_Sinv : Commute Ainv Sinv := by
      change Ainv * Sinv = Sinv * Ainv
      calc Ainv * Sinv
          = Ainv * Sinv * (A * Ainv) := by rw [hAAinv, Matrix.mul_one]
        _ = Ainv * (Sinv * A) * Ainv := by simp only [Matrix.mul_assoc]
        _ = Ainv * (A * Sinv) * Ainv := by rw [← hcomm_A_Sinv.eq]
        _ = (Ainv * A) * Sinv * Ainv := by simp only [Matrix.mul_assoc]
        _ = Sinv * Ainv := by rw [hAinvA, Matrix.one_mul]
    have hnil1 : IsNilpotent (Ainv * (S - A) * Sinv) := by
      have hneg : IsNilpotent (S - A) := by
        have : S - A = -(A - S) := by abel
        rw [this]; exact hAS_nil.neg
      have h1 : IsNilpotent (Ainv * (S - A)) := hcomm_SA_Ainv.symm.isNilpotent_mul_left hneg
      have hcomm2 : Commute (Ainv * (S - A)) Sinv :=
        hAinv_Sinv.mul_left (hcomm_S_Sinv.sub_left hcomm_A_Sinv)
      exact hcomm2.isNilpotent_mul_right h1
    obtain ⟨k, hk⟩ := hnil1
    refine ⟨k, ?_⟩
    rw [smul_pow, ← sympAdjoint_pow, hk, sympAdjoint_zero, smul_zero]
  have hSS'_nil : IsNilpotent (S - S') := by
    have hEq : S - S' = (A - S') - (A - S) := by abel
    rw [hEq]
    have hcomm_diff : Commute (A - S') (A - S) :=
      (Commute.refl A |>.sub_right hcomm_S_A.symm).sub_left
        (hcomm_A_S'.symm.sub_right hcomm_S_S'.symm)
    exact hcomm_diff.isNilpotent_sub hAS'_nil hAS_nil
  have hSS' : S = S' :=
    eq_of_aeval_eq_zero_of_commute_of_isNilpotent_sub hsep hcomm_S_S' hSp hS'_p hSS'_nil
  have hS_gsp : IsGSpMatrix r γ S := by
    rw [isGSpMatrix_iff_sympAdjoint_mul]
    calc sympAdjoint S * S
        = sympAdjoint S * S' := by rw [← hSS']
      _ = γ • (sympAdjoint S * sympAdjoint Sinv) := by dsimp only [S']; rw [Matrix.mul_smul]
      _ = γ • 1 := by rw [huS_symp_mul]
  let U : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F := Sinv * A
  have hAU : A = S * U := by
    dsimp only [U]
    rw [← Matrix.mul_assoc, hSSinv, Matrix.one_mul]
  have hU_gsp : IsGSpMatrix r 1 U := by
    rw [isGSpMatrix_iff_sympAdjoint_mul]
    have hSinv_symp : sympAdjoint Sinv = γ⁻¹ • S := by
      have h1 : γ • sympAdjoint Sinv = S := hSS'.symm
      rw [← h1, smul_smul, inv_mul_cancel₀ hγ, one_smul]
    calc sympAdjoint U * U
        = sympAdjoint A * sympAdjoint Sinv * (Sinv * A) := by dsimp only [U]; rw [sympAdjoint_mul]
      _ = sympAdjoint A * (γ⁻¹ • S) * (Sinv * A) := by rw [hSinv_symp]
      _ = γ⁻¹ • (sympAdjoint A * ((S * Sinv) * A)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = γ⁻¹ • (sympAdjoint A * A) := by rw [hSSinv, Matrix.one_mul]
      _ = (1 : F) • (1 : _root_.Matrix _ _ F) := by
          rw [isGSpMatrix_iff_sympAdjoint_mul.mp hA, smul_smul, inv_mul_cancel₀ hγ]
  have hcomm_S_U : Commute S U := hcomm_S_Sinv.mul_right hcomm_S_A
  have hU_nil : IsNilpotent (U - 1) := by
    have hUsub : U - 1 = Sinv * (A - S) := by
      dsimp only [U]
      rw [Matrix.mul_sub, hSinvS]
    rw [hUsub]
    exact (hcomm_A_Sinv.symm.sub_right hcomm_S_Sinv.symm).isNilpotent_mul_left hAS_nil
  exact ⟨S, U, hS_gsp, hSp, hU_gsp, hU_nil, hcomm_S_U, hAU, hcomm_A⟩

end SymplecticAdjoint

end PaperLib.Matrix
