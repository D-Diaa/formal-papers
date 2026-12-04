/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveVelu
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.OrdinaryTorsionReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TateNormalForm

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Verschiebung.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Exhaustive

/-!
# Ordinary Elliptic Curve Non-Canonical `ℓ`-Isogeny Reduction

This module proves integrality, exact reduction of Vélu quotients, and Tate normal form reduction
for the `ℓ` non-canonical order-`ℓ` subgroups of an ordinary elliptic curve over an algebraically
closed valued field `K` (`CharZero K`) with algebraically closed residue field `k` (`CharP k ℓ`):

1. **Five-point nonsingular linear system (`exists_five_points_weierstrass_det_ne_zero`)**: on any
   elliptic curve over an algebraically closed field `k`, outside any finite set `S` there exist
   five affine points whose `5 × 5` evaluation matrix for `(1, x, y, x², x y)` has nonzero
   determinant.
2. **Non-canonical Vélu coordinate and curve reduction (`veluImage_noncanonical_reduction`,
   `veluCurve_noncanonical_reduction`)**: when a finite subgroup `C ≤ W(K)` maps bijectively under
   reduction onto `C_k ≤ W_k(k)`, the Vélu coordinates `(veluImageX, veluImageY)` are integral at
   every point whose reduction avoids `C_k` and reduce to `(veluImageX, veluImageY)` over `k`.
   Solving the resulting `5 × 5` linear system over `v.valuationSubring` shows that `veluCurve W C`
   has integral coefficients, good reduction, and exact reduction `veluCurve W_k C_k`.
3. **Tate normal form reduction (`noncanonical_velu_tateNormalForm_reduction`,
   `noncanonical_velu_tateNormalForm_reduction_twisted`)**: identifying the separable quotient
   `W_k → veluCurve W_k W_k[ℓ]` with the Verschiebung `V : W_k → W_k^{(1/ℓ)}` yields integral Tate
   normal form coordinates `(a_C, b_C)` whose reductions satisfy
   `(ā_C ^ ℓ, b̄_C ^ ℓ) = (W_k, ℓ • P_k).tateNormalFormCoeffs`, and for the `ℓ⁻¹`-twisted marked
   point `m • P̃` (`m * ℓ ≡ 1 [MOD L]`), `(ā_C' ^ ℓ, b̄_C' ^ ℓ) = (W_k, P_k).tateNormalFormCoeffs`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  **106**, Springer (2009), Chapters III and VII.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton University Press (1985), Chapters 2 and 12.
-/

public section

namespace PaperLib.GaloisRepresentation.ModularNewform.OrdinaryIsogenyReduction

open Polynomial IsLocalRing TauCeti WeierstrassCurve
open scoped Matrix
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveVelu
open PaperLib.GaloisRepresentation.ModularNewform.OrdinaryTorsionReduction

private lemma cast_point_nsmul {F : Type*} [Field F] [DecidableEq F] {E₁ E₂ : WeierstrassCurve F}
    (h : E₁ = E₂) (n : ℕ) (P : E₁.toAffine.Point) :
    Equiv.cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) h) (n • P) =
      n • Equiv.cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) h) P := by
  subst h; rfl

private lemma velu_eq_of_ker_eq {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
    {Φ₁ Φ₂ : AddSubgroup (W₁⁄F).toAffine.Point} [Finite Φ₁] [Finite Φ₂] (hΦ : Φ₁ = Φ₂)
    {C : WeierstrassCurve.VariableChange F} {hC : C • (W₁.veluCurve Φ₁).toAffine = W₂}
    {V : TauCeti.Isogeny W₁ W₂}
    (hcomp : (TauCeti.Isogeny.variableChangeIsogeny C hC).comp (W₁.veluIsogeny Φ₁) = V) :
    ∃ hC' : C • (W₁.veluCurve Φ₂).toAffine = W₂,
      (TauCeti.Isogeny.variableChangeIsogeny C hC').comp (W₁.veluIsogeny Φ₂) = V := by
  subst hΦ
  exact ⟨hC, hcomp⟩

private lemma pointMap_relativeFrobeniusIsogeny_eq {k : Type*} [Field k] [DecidableEq k]
    (ℓ : ℕ) [ExpChar k ℓ] (W : WeierstrassCurve.Affine k) [W.IsElliptic] (P : W.Point) :
    (TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.relativeFrobeniusIsogeny ℓ W)).pointMap P =
      WeierstrassCurve.Affine.Point.mapAlong (frobenius k ℓ) (frobenius k ℓ).injective P := by
  have h1 := TauCeti.Isogeny.pointMap_iterateRelativeFrobeniusIsogeny ℓ W 1 P
  rw [TauCeti.Isogeny.iterateRelativeFrobeniusIsogeny_one] at h1
  revert h1
  generalize iterateFrobenius_one k ℓ = hf
  generalize iterateFrobenius k ℓ 1 = f at hf
  subst hf
  exact id

private lemma cast_point_zero {F : Type*} [Field F] {E₁ E₂ : WeierstrassCurve F}
    (h : E₁ = E₂) :
    Equiv.cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) h)
      (0 : E₁.toAffine.Point) = 0 := by
  subst h; rfl

private lemma cast_point_symm_apply {F : Type*} [Field F] {E₁ E₂ : WeierstrassCurve F}
    (h : E₁ = E₂) (P : E₂.toAffine.Point) :
    Equiv.cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) h)
      (Equiv.cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) h.symm) P) = P := by
  subst h; rfl

private lemma monic_and_deg_quadratic {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C c).Monic ∧
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C c).degree = 2 := by
  have hdegX2 : (Polynomial.X ^ 2 : R[X]).degree = 2 := Polynomial.degree_X_pow 2
  have hdeg1 : (Polynomial.C b * Polynomial.X : R[X]).degree < (Polynomial.X ^ 2 : R[X]).degree :=
    lt_of_le_of_lt
      ((Polynomial.degree_mul_le _ _).trans
        (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le))
      (by rw [hdegX2]; norm_num)
  have hdeg12 : (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X : R[X]).degree = 2 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg1, hdegX2]
  have hdeg2 : (Polynomial.C c : R[X]).degree <
      (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X : R[X]).degree :=
    lt_of_le_of_lt Polynomial.degree_C_le (by rw [hdeg12]; norm_num)
  have hdeg : (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C c : R[X]).degree =
      2 := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg2, hdeg12]
  have hmon1 : (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X : R[X]).Monic :=
    (Polynomial.monic_X_pow 2).add_of_left hdeg1
  exact ⟨hmon1.sub_of_left hdeg2, hdeg⟩

private lemma eq_of_le_of_natCard_eq {G : Type*} [AddCommGroup G]
    {H₁ H₂ : AddSubgroup G} [Finite H₂] (hle : H₁ ≤ H₂) (hcard : Nat.card H₁ = Nat.card H₂) :
    H₁ = H₂ := by
  let _ := Fintype.ofFinite H₂
  let inc : H₁ → H₂ := fun x ↦ ⟨x.1, hle x.2⟩
  have hinc_inj : Function.Injective inc := fun _ _ h ↦
    Subtype.ext (congrArg (fun a : H₂ ↦ (a : G)) h)
  have _ : Finite H₁ := Finite.of_injective inc hinc_inj
  let _ := Fintype.ofFinite H₁
  have hbij : Function.Bijective inc :=
    (Fintype.bijective_iff_injective_and_card inc).mpr
      ⟨hinc_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]⟩
  ext y
  exact ⟨fun hy ↦ hle hy, fun hy ↦ by
    obtain ⟨z, hz⟩ := hbij.2 ⟨y, hy⟩
    have hzy : (z : G) = y := congrArg (fun a : H₂ ↦ (a : G)) hz
    exact hzy ▸ z.2⟩

private theorem exists_fin_det_ne_zero_of_linearIndependent {k α : Type*} [Field k] :
    ∀ {n : ℕ} {f : Fin n → α → k},
      LinearIndependent k f →
      ∃ x : Fin n → α, (Matrix.of fun i j ↦ f j (x i)).det ≠ 0
  | 0, _, _ => ⟨Fin.elim0, by simp⟩
  | n + 1, f, hli => by
    have hne : ∃ a : α, f 0 a ≠ 0 := by
      by_contra h
      push Not at h
      exact hli.ne_zero 0 (funext h)
    obtain ⟨a₀, -⟩ := hne
    have hli' : LinearIndependent k (f ∘ Fin.castSucc) :=
      hli.comp Fin.castSucc (Fin.castSucc_injective n)
    obtain ⟨x₀, hx₀⟩ := exists_fin_det_ne_zero_of_linearIndependent hli'
    by_contra hall
    push Not at hall
    let M : α → Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
      fun a ↦ Matrix.of fun i j ↦ f j (Fin.snoc (α := fun _ ↦ α) x₀ a i)
    let c : Fin (n + 1) → k := fun j ↦
      (-1 : k) ^ ((Fin.last n : ℕ) + (j : ℕ)) *
        ((M a₀).submatrix Fin.castSucc j.succAbove).det
    have hM_sub (a b : α) (j : Fin (n + 1)) :
        (M a).submatrix Fin.castSucc j.succAbove = (M b).submatrix Fin.castSucc j.succAbove := by
      ext i l
      simp [M, Fin.snoc_castSucc]
    have hsum : ∑ j : Fin (n + 1), c j • f j = 0 := by
      ext a
      rw [Finset.sum_apply, Pi.zero_apply]
      have hdet0 : (M a).det = 0 := hall (Fin.snoc (α := fun _ ↦ α) x₀ a)
      rw [Matrix.det_succ_row (M a) (Fin.last n)] at hdet0
      rw [← hdet0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, c, M, Matrix.of_apply, Fin.snoc_last,
        Fin.succAbove_last]
      rw [show (Matrix.of fun i j' ↦
              f j' (Fin.snoc (α := fun _ ↦ α) x₀ a₀ i)).submatrix
            Fin.castSucc j.succAbove =
          (Matrix.of fun i j' ↦ f j' (Fin.snoc (α := fun _ ↦ α) x₀ a i)).submatrix
            Fin.castSucc j.succAbove from
        hM_sub a₀ a j]
      ring
    have hc_last : c (Fin.last n) ≠ 0 := by
      simp only [c, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      have hsub_eq : (M a₀).submatrix Fin.castSucc (Fin.last n).succAbove =
          Matrix.of fun i j ↦ f (Fin.castSucc j) (x₀ i) := by
        ext i j
        simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
      rw [hsub_eq]
      exact hx₀
    exact hc_last (Fintype.linearIndependent_iff.mp hli c hsum (Fin.last n))

/-- On any elliptic curve `E` over an algebraically closed field `k`, outside any finite set `S`
there exist five affine points whose `5 × 5` evaluation matrix for `(1, x, y, x², x y)` has
nonzero determinant. -/
theorem exists_five_points_weierstrass_det_ne_zero {k : Type*} [Field k] [IsAlgClosed k]
    (E : WeierstrassCurve k) [E.IsElliptic] (S : Finset E.toAffine.Point) :
    ∃ Q : Fin 5 → E.toAffine.Point,
      (∀ i, Q i ≠ 0 ∧ Q i ∉ S) ∧
      (Matrix.of fun i : Fin 5 ↦
        ![(1 : k), (Q i).xCoord, (Q i).yCoord, (Q i).xCoord ^ 2,
          (Q i).xCoord * (Q i).yCoord]).det ≠ 0 := by
  classical
  let α := {P : E.toAffine.Point // P ≠ 0 ∧ P ∉ S}
  let f : Fin 5 → α → k := fun j p ↦
    ![(1 : k), p.1.xCoord, p.1.yCoord, p.1.xCoord ^ 2, p.1.xCoord * p.1.yCoord] j
  have hli : LinearIndependent k f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let badX : Finset k := S.image WeierstrassCurve.Affine.Point.xCoord
    let G : k[X] :=
      (Polynomial.C (c 2) + Polynomial.C (c 4) * Polynomial.X) ^ 2 *
        (Polynomial.X ^ 3 + Polynomial.C E.a₂ * Polynomial.X ^ 2 +
          Polynomial.C E.a₄ * Polynomial.X + Polynomial.C E.a₆) -
      (Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
        Polynomial.C (c 3) * Polynomial.X ^ 2) ^ 2 +
      (Polynomial.C E.a₁ * Polynomial.X + Polynomial.C E.a₃) *
        (Polynomial.C (c 2) + Polynomial.C (c 4) * Polynomial.X) *
        (Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
          Polynomial.C (c 3) * Polynomial.X ^ 2)
    have hG_eval : ∀ x : k, x ∉ badX → G.eval x = 0 := fun x hx ↦ by
      let q : k[X] := Polynomial.X ^ 2 + Polynomial.C (E.a₁ * x + E.a₃) * Polynomial.X -
        Polynomial.C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)
      have hq_deg : q.degree ≠ 0 := by
        rw [(monic_and_deg_quadratic _ _).2]
        norm_num
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hq_deg
      rw [Polynomial.IsRoot.def] at hy
      have heq : E.toAffine.Equation x y := by
        rw [WeierstrassCurve.Affine.equation_iff]
        simp only [q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hy
        linear_combination hy
      have hns : E.toAffine.Nonsingular x y :=
        (E.toAffine.equation_iff_nonsingular_of_Δ_ne_zero E.isUnit_Δ.ne_zero).mp heq
      let P : E.toAffine.Point := .some x y hns
      have hP_ne : P ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hns
      have hPS : P ∉ S := fun hmem ↦ hx (Finset.mem_image.mpr ⟨P, hmem, by simp [P]⟩)
      have hlin := congrFun hc ⟨P, hP_ne, hPS⟩
      rw [Finset.sum_apply, Pi.zero_apply, Fin.sum_univ_five] at hlin
      simp only [Pi.smul_apply, smul_eq_mul, f, P, WeierstrassCurve.Affine.Point.xCoord_some,
        WeierstrassCurve.Affine.Point.yCoord_some, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hlin
      rw [WeierstrassCurve.Affine.equation_iff] at heq
      simp only [G, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination -(c 2 + c 4 * x) ^ 2 * heq -
        (c 0 + c 1 * x - c 2 * y + c 3 * x ^ 2 - c 4 * x * y -
          (E.a₁ * x + E.a₃) * (c 2 + c 4 * x)) * hlin
    have hG0 : G = 0 := by
      by_contra hne
      have hsub : (Set.univ \ (badX : Set k)) ⊆ (G.roots.toFinset : Set k) := fun x hx ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        exact hG_eval x (by simpa using hx)
      have hinf : (Set.univ \ (badX : Set k)).Infinite := Set.infinite_univ.sdiff badX.finite_toSet
      exact hinf (G.roots.toFinset.finite_toSet.subset hsub)
    have hc4 : c 4 = 0 := by
      have h5 := congrArg (fun p : k[X] ↦ p.coeff 5) hG0
      have hcoeff : G.coeff 5 = c 4 ^ 2 := by
        dsimp only [G]
        have hstep : ((Polynomial.C (c 2) + Polynomial.C (c 4) * Polynomial.X) ^ 2 *
              (Polynomial.X ^ 3 + Polynomial.C E.a₂ * Polynomial.X ^ 2 +
                Polynomial.C E.a₄ * Polynomial.X + Polynomial.C E.a₆) -
            (Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
              Polynomial.C (c 3) * Polynomial.X ^ 2) ^ 2 +
            (Polynomial.C E.a₁ * Polynomial.X + Polynomial.C E.a₃) *
              (Polynomial.C (c 2) + Polynomial.C (c 4) * Polynomial.X) *
              (Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
                Polynomial.C (c 3) * Polynomial.X ^ 2)) =
          Polynomial.C (c 4 ^ 2) * Polynomial.X ^ 5 +
          Polynomial.C (2 * c 2 * c 4 + c 4 ^ 2 * E.a₂ - c 3 ^ 2 + E.a₁ * c 4 * c 3) *
            Polynomial.X ^ 4 +
          Polynomial.C (c 2 ^ 2 + 2 * c 2 * c 4 * E.a₂ + c 4 ^ 2 * E.a₄ - 2 * c 1 * c 3 +
            E.a₁ * c 4 * c 1 + (E.a₁ * c 2 + E.a₃ * c 4) * c 3) * Polynomial.X ^ 3 +
          Polynomial.C (c 2 ^ 2 * E.a₂ + 2 * c 2 * c 4 * E.a₄ + c 4 ^ 2 * E.a₆ -
            (2 * c 0 * c 3 + c 1 ^ 2) + E.a₁ * c 4 * c 0 + (E.a₁ * c 2 + E.a₃ * c 4) * c 1 +
            E.a₃ * c 2 * c 3) * Polynomial.X ^ 2 +
          Polynomial.C (c 2 ^ 2 * E.a₄ + 2 * c 2 * c 4 * E.a₆ - 2 * c 0 * c 1 +
            (E.a₁ * c 2 + E.a₃ * c 4) * c 0 + E.a₃ * c 2 * c 1) * Polynomial.X +
          Polynomial.C (c 2 ^ 2 * E.a₆ - c 0 ^ 2 + E.a₃ * c 2 * c 0) := by
          simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
          ring
        rw [hstep]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C]
        norm_num
      rw [hcoeff, Polynomial.coeff_zero] at h5
      exact eq_zero_of_pow_eq_zero h5
    have hc3 : c 3 = 0 := by
      have h4 := congrArg (fun p : k[X] ↦ p.coeff 4) hG0
      have hcoeff : G.coeff 4 = -c 3 ^ 2 := by
        dsimp only [G]; rw [hc4, map_zero, zero_mul, add_zero]
        have hstep : Polynomial.C (c 2) ^ 2 *
              (Polynomial.X ^ 3 + Polynomial.C E.a₂ * Polynomial.X ^ 2 +
                Polynomial.C E.a₄ * Polynomial.X + Polynomial.C E.a₆) -
            (Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
              Polynomial.C (c 3) * Polynomial.X ^ 2) ^ 2 +
            (Polynomial.C E.a₁ * Polynomial.X + Polynomial.C E.a₃) * Polynomial.C (c 2) *
              (Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
                Polynomial.C (c 3) * Polynomial.X ^ 2) =
          Polynomial.C (-c 3 ^ 2) * Polynomial.X ^ 4 +
          Polynomial.C (c 2 ^ 2 - 2 * c 1 * c 3 + E.a₁ * c 2 * c 3) * Polynomial.X ^ 3 +
          Polynomial.C (c 2 ^ 2 * E.a₂ - 2 * c 0 * c 3 - c 1 ^ 2 + E.a₁ * c 2 * c 1 +
            E.a₃ * c 2 * c 3) * Polynomial.X ^ 2 +
          Polynomial.C (c 2 ^ 2 * E.a₄ - 2 * c 0 * c 1 + E.a₁ * c 2 * c 0 +
            E.a₃ * c 2 * c 1) * Polynomial.X +
          Polynomial.C (c 2 ^ 2 * E.a₆ - c 0 ^ 2 + E.a₃ * c 2 * c 0) := by
          simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
          ring
        rw [hstep]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C]
        norm_num
      rw [hcoeff, Polynomial.coeff_zero, neg_eq_zero] at h4
      exact eq_zero_of_pow_eq_zero h4
    have hc2 : c 2 = 0 := by
      have h3 := congrArg (fun p : k[X] ↦ p.coeff 3) hG0
      have hcoeff : G.coeff 3 = c 2 ^ 2 := by
        dsimp only [G]; rw [hc4, hc3, map_zero, zero_mul, zero_mul, add_zero, add_zero]
        have hstep : Polynomial.C (c 2) ^ 2 *
              (Polynomial.X ^ 3 + Polynomial.C E.a₂ * Polynomial.X ^ 2 +
                Polynomial.C E.a₄ * Polynomial.X + Polynomial.C E.a₆) -
            (Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X) ^ 2 +
            (Polynomial.C E.a₁ * Polynomial.X + Polynomial.C E.a₃) * Polynomial.C (c 2) *
              (Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X) =
          Polynomial.C (c 2 ^ 2) * Polynomial.X ^ 3 +
          Polynomial.C (c 2 ^ 2 * E.a₂ - c 1 ^ 2 + E.a₁ * c 2 * c 1) * Polynomial.X ^ 2 +
          Polynomial.C (c 2 ^ 2 * E.a₄ - 2 * c 0 * c 1 + E.a₁ * c 2 * c 0 +
            E.a₃ * c 2 * c 1) * Polynomial.X +
          Polynomial.C (c 2 ^ 2 * E.a₆ - c 0 ^ 2 + E.a₃ * c 2 * c 0) := by
          simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
          ring
        rw [hstep]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C]
        norm_num
      rw [hcoeff, Polynomial.coeff_zero] at h3
      exact eq_zero_of_pow_eq_zero h3
    have hc1 : c 1 = 0 := by
      have h2 := congrArg (fun p : k[X] ↦ p.coeff 2) hG0
      have hcoeff : G.coeff 2 = -c 1 ^ 2 := by
        dsimp only [G]
        rw [hc4, hc3, hc2]
        simp only [map_zero, zero_mul, add_zero, zero_pow two_ne_zero,
          mul_zero, zero_sub]
        have hstep : -((Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X) ^ 2) =
            Polynomial.C (-c 1 ^ 2) * Polynomial.X ^ 2 +
            Polynomial.C (-2 * c 0 * c 1) * Polynomial.X + Polynomial.C (-c 0 ^ 2) := by
          simp only [map_mul, map_pow, map_neg, map_ofNat]
          ring
        rw [hstep]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C]
        norm_num
      rw [hcoeff, Polynomial.coeff_zero, neg_eq_zero] at h2
      exact eq_zero_of_pow_eq_zero h2
    have hc0 : c 0 = 0 := by
      have h0 := congrArg (fun p : k[X] ↦ p.coeff 0) hG0
      have hcoeff : G.coeff 0 = -c 0 ^ 2 := by
        dsimp only [G]
        rw [hc4, hc3, hc2, hc1]
        simp only [map_zero, zero_mul, add_zero, zero_pow two_ne_zero,
          mul_zero, zero_sub, ← map_pow, ← map_neg, Polynomial.coeff_C_zero]
      rw [hcoeff, Polynomial.coeff_zero, neg_eq_zero] at h0
      exact eq_zero_of_pow_eq_zero h0
    intro j; fin_cases j <;> assumption
  obtain ⟨x, hx⟩ := exists_fin_det_ne_zero_of_linearIndependent hli
  exact ⟨fun i ↦ (x i).1, fun i ↦ (x i).2, hx⟩

private lemma xCoord_and_yCoord_reduction {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] [DecidableEq K]
    (v : Valuation K Γ₀) [DecidableEq (ResidueField v.valuationSubring)]
    {W : WeierstrassCurve.Affine K} [WeierstrassCurve.IsIntegral v.valuationSubring W]
    [(integralModel v.valuationSubring W).IsElliptic]
    {P : W.Point} (hP : WeierstrassCurve.Affine.Point.reductionHom v P ≠ 0) :
    v P.xCoord ≤ 1 ∧ v P.yCoord ≤ 1 ∧
      residue v.valuationSubring ⟨P.xCoord, (v.mem_valuationSubring_iff _).mpr
        (le_of_not_gt fun hgt ↦ hP ((WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff v P).mpr
          (.inr hgt)))⟩ = (WeierstrassCurve.Affine.Point.reductionHom v P).xCoord ∧
      residue v.valuationSubring ⟨P.yCoord, (v.mem_valuationSubring_iff _).mpr <| by
        cases P with
        | zero => exfalso; exact hP (map_zero _)
        | some x y h =>
          have hx : v x ≤ 1 := le_of_not_gt fun hgt ↦
            hP ((WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff v _).mpr (.inr (by simpa)))
          simpa using WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one v h.1 hx⟩ =
        (WeierstrassCurve.Affine.Point.reductionHom v P).yCoord := by
  cases P with
  | zero => exfalso; exact hP (map_zero _)
  | some x y h =>
    have hx : v x ≤ 1 := le_of_not_gt fun hgt ↦
      hP ((WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff v _).mpr (.inr (by simpa)))
    have hy : v y ≤ 1 := WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one v h.1 hx
    have hns := WeierstrassCurve.Affine.Point.nonsingularLift_reduction v (.some x y h)
    rw [WeierstrassCurve.Affine.Point.reduction_some_of_valuation_le_one v h hx,
      WeierstrassCurve.Projective.nonsingularLift_some] at hns
    have hred := WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v h hx hns
    refine ⟨by simpa, by simpa, ?_, ?_⟩
    · have hxred := congrArg WeierstrassCurve.Affine.Point.xCoord hred
      simpa only [WeierstrassCurve.Affine.Point.xCoord_some] using hxred.symm
    · have hyred := congrArg WeierstrassCurve.Affine.Point.yCoord hred
      simpa only [WeierstrassCurve.Affine.Point.yCoord_some] using hyred.symm

private lemma isElliptic_integralModel_baseChange {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (W_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic] :
    have _ : WeierstrassCurve.IsIntegral v.valuationSubring (W_O.baseChange K).toAffine :=
      ⟨W_O, rfl⟩
    (integralModel v.valuationSubring (W_O.baseChange K).toAffine).IsElliptic := by
  intro _
  have hmod : integralModel v.valuationSubring (W_O.baseChange K).toAffine = W_O :=
    integralModel_baseChange_self (R := v.valuationSubring) (K := K) W_O
  exact hmod.symm ▸ ‹W_O.IsElliptic›

/-- Point reduction homomorphism `W(K) →+ W_k(k)` for an elliptic curve `W_O` over
`v.valuationSubring`. -/
noncomputable abbrev integralReductionHom {K Γ₀ : Type*} [Field K] [DecidableEq K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    [DecidableEq (ResidueField v.valuationSubring)]
    (W_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic] :
    (W_O.baseChange K).toAffine.Point →+
      ((integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
        (residue v.valuationSubring)).toAffine.Point :=
  have _ : WeierstrassCurve.IsIntegral v.valuationSubring (W_O.baseChange K).toAffine := ⟨W_O, rfl⟩
  have _ : (integralModel v.valuationSubring (W_O.baseChange K).toAffine).IsElliptic :=
    (integralModel_baseChange_self (R := v.valuationSubring) (K := K) W_O).symm ▸ ‹W_O.IsElliptic›
  WeierstrassCurve.Affine.Point.reductionHom v (W := (W_O.baseChange K).toAffine)

/-- Reduction of the Vélu coordinate sums `(veluImageX, veluImageY)` for a non-canonical
order-`ℓ` subgroup `C` at any point `R` whose reduction avoids `C_k`. -/
theorem veluImage_noncanonical_reduction {K Γ₀ : Type*} [Field K] [DecidableEq K]
    [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) [DecidableEq (ResidueField v.valuationSubring)]
    (W_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic]
    (C : AddSubgroup (((W_O.baseChange K).toAffine)⁄K).toAffine.Point) [Fintype C]
    (C_k : AddSubgroup
      ((((integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
        (residue v.valuationSubring)).toAffine)⁄(ResidueField v.valuationSubring)).toAffine.Point)
    [Fintype C_k]
    (hC_bij :
      let W := (W_O.baseChange K).toAffine
      let W_k := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
      Set.BijOn (integralReductionHom v W_O)
        ((C.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).toAddMonoidHom :
          AddSubgroup W.Point) : Set W.Point)
        ((C_k.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_k).toAddMonoidHom :
          AddSubgroup W_k.Point) : Set W_k.Point))
    (R : (W_O.baseChange K).toAffine.Point)
    (hR :
      let W := (W_O.baseChange K).toAffine
      let W_k := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
      WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_k (integralReductionHom v W_O R) ∉ C_k) :
    let W := (W_O.baseChange K).toAffine
    let W_k := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
    ∃ (xO yO : v.valuationSubring),
      (xO : K) = veluImageX W C R ∧
      (yO : K) = veluImageY W C R ∧
      residue v.valuationSubring xO = veluImageX W_k C_k (integralReductionHom v W_O R) ∧
      residue v.valuationSubring yO = veluImageY W_k C_k (integralReductionHom v W_O R) := by
  classical
  intro W W_k
  have _ : WeierstrassCurve.IsIntegral v.valuationSubring W := ⟨W_O, rfl⟩
  have _ : (integralModel v.valuationSubring W).IsElliptic :=
    isElliptic_integralModel_baseChange v W_O
  let O := v.valuationSubring
  let π := residue O
  let red := WeierstrassCurve.Affine.Point.reductionHom v (W := W)
  let eW := WeierstrassCurve.Affine.Point.equivBaseChangeSelf W
  let eWk := WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_k
  have hmemW : ∀ Q : C, eW.symm Q.1 ∈
      ((C.comap eW.toAddMonoidHom : AddSubgroup W.Point) : Set W.Point) := fun Q ↦ by
    change eW (eW.symm Q.1) ∈ C
    rw [AddEquiv.apply_symm_apply]
    exact Q.2
  have hmemWk : ∀ Qk : C_k, eWk.symm Qk.1 ∈
      ((C_k.comap eWk.toAddMonoidHom : AddSubgroup W_k.Point) : Set W_k.Point) := fun Qk ↦ by
    change eWk (eWk.symm Qk.1) ∈ C_k
    rw [AddEquiv.apply_symm_apply]
    exact Qk.2
  let eC : C ≃ C_k := Equiv.ofBijective
    (fun Q ↦ ⟨eWk (red (eW.symm Q.1)), hC_bij.mapsTo (hmemW Q)⟩)
    ⟨fun Q₁ Q₂ hQ ↦ Subtype.ext <| eW.symm.injective <|
        hC_bij.injOn (hmemW Q₁) (hmemW Q₂) (eWk.injective (congrArg (fun a : C_k ↦ a.1) hQ)),
      fun Qk ↦ by
        obtain ⟨P, hP, hPred⟩ := hC_bij.surjOn (hmemWk Qk)
        refine ⟨⟨eW P, hP⟩, Subtype.ext ?_⟩
        change eWk (red (eW.symm (eW P))) = Qk.1
        rw [AddEquiv.symm_apply_apply, hPred, AddEquiv.apply_symm_apply]⟩
  have hterm : ∀ Q : C, ∃ (dx dy : O),
      (dx : K) = (R + eW.symm Q.1).xCoord - Q.1.xCoord ∧
      (dy : K) = (R + eW.symm Q.1).yCoord - Q.1.yCoord ∧
      π dx = (red R + eWk.symm (eC Q).1).xCoord - (eC Q).1.xCoord ∧
      π dy = (red R + eWk.symm (eC Q).1).yCoord - (eC Q).1.yCoord := fun Q ↦ by
    have hRQ_ne : red (R + eW.symm Q.1) ≠ 0 := by
      intro h0
      rw [map_add] at h0
      have hneg : red R = -red (eW.symm Q.1) := eq_neg_of_add_eq_zero_left h0
      apply hR
      rw [hneg, map_neg]
      exact C_k.neg_mem (eC Q).2
    have hRQ := xCoord_and_yCoord_reduction v hRQ_ne
    have hred_add : red (R + eW.symm Q.1) = red R + eWk.symm (eC Q).1 := by
      rw [map_add]
      congr 1
      change red (eW.symm Q.1) = eWk.symm (eWk (red (eW.symm Q.1)))
      exact (AddEquiv.symm_apply_apply eWk _).symm
    by_cases hQ0 : Q.1 = 0
    · have heQ0 : (eC Q).1 = 0 := by
        change eWk (red (eW.symm Q.1)) = 0
        rw [hQ0, map_zero, map_zero, map_zero]
      refine ⟨⟨(R + eW.symm Q.1).xCoord, (v.mem_valuationSubring_iff _).mpr hRQ.1⟩,
        ⟨(R + eW.symm Q.1).yCoord, (v.mem_valuationSubring_iff _).mpr hRQ.2.1⟩, ?_, ?_, ?_, ?_⟩
      · simp [hQ0]
      · simp [hQ0]
      · rw [show (eC Q).1.xCoord = 0 by rw [heQ0, WeierstrassCurve.Affine.Point.xCoord_zero],
          sub_zero, ← hred_add]
        exact hRQ.2.2.1
      · rw [show (eC Q).1.yCoord = 0 by rw [heQ0, WeierstrassCurve.Affine.Point.yCoord_zero],
          sub_zero, ← hred_add]
        exact hRQ.2.2.2
    · have hQred_ne : red (eW.symm Q.1) ≠ 0 := fun h0 ↦ hQ0 <| by
        have h0mem : (0 : W.Point) ∈
            ((C.comap eW.toAddMonoidHom : AddSubgroup W.Point) : Set W.Point) := by
          change eW 0 ∈ C; rw [map_zero]; exact C.zero_mem
        have h1 := hC_bij.injOn (hmemW Q) h0mem (h0.trans (map_zero red).symm)
        have h2 := congrArg eW h1
        rw [AddEquiv.apply_symm_apply, map_zero] at h2
        exact h2
      have hQred := xCoord_and_yCoord_reduction v hQred_ne
      have hQx_eq : (eW.symm Q.1).xCoord = Q.1.xCoord := by
        obtain ⟨P, hP⟩ := eW.surjective Q.1
        rw [← hP, AddEquiv.symm_apply_apply]
        cases P <;> simp [eW]
      have hQy_eq : (eW.symm Q.1).yCoord = Q.1.yCoord := by
        obtain ⟨P, hP⟩ := eW.surjective Q.1
        rw [← hP, AddEquiv.symm_apply_apply]
        cases P <;> simp [eW]
      have hQk_x : (red (eW.symm Q.1)).xCoord = (eC Q).1.xCoord := by
        change (red (eW.symm Q.1)).xCoord = (eWk (red (eW.symm Q.1))).xCoord
        cases red (eW.symm Q.1) <;> simp [eWk]
      have hQk_y : (red (eW.symm Q.1)).yCoord = (eC Q).1.yCoord := by
        change (red (eW.symm Q.1)).yCoord = (eWk (red (eW.symm Q.1))).yCoord
        cases red (eW.symm Q.1) <;> simp [eWk]
      refine ⟨⟨(R + eW.symm Q.1).xCoord, (v.mem_valuationSubring_iff _).mpr hRQ.1⟩ -
          ⟨(eW.symm Q.1).xCoord, (v.mem_valuationSubring_iff _).mpr hQred.1⟩,
        ⟨(R + eW.symm Q.1).yCoord, (v.mem_valuationSubring_iff _).mpr hRQ.2.1⟩ -
          ⟨(eW.symm Q.1).yCoord, (v.mem_valuationSubring_iff _).mpr hQred.2.1⟩,
        ?_, ?_, ?_, ?_⟩
      · simp [hQx_eq]
      · simp [hQy_eq]
      · rw [map_sub, hRQ.2.2.1, hQred.2.2.1, hred_add, hQk_x]
      · rw [map_sub, hRQ.2.2.2, hQred.2.2.2, hred_add, hQk_y]
  choose dx dy hdxK hdyK hdxπ hdyπ using hterm
  refine ⟨∑ Q : C, dx Q, ∑ Q : C, dy Q, ?_, ?_, ?_, ?_⟩
  · change algebraMap O K (∑ Q : C, dx Q) = _
    rw [map_sum, veluImageX_eq_sum]
    exact Finset.sum_congr rfl fun Q _ ↦ hdxK Q
  · change algebraMap O K (∑ Q : C, dy Q) = _
    rw [map_sum, veluImageY_eq_sum]
    exact Finset.sum_congr rfl fun Q _ ↦ hdyK Q
  · rw [map_sum, veluImageX_eq_sum]
    refine (Finset.sum_congr rfl fun Q _ ↦ hdxπ Q).trans ?_
    exact Fintype.sum_equiv eC _ _ fun Q ↦ rfl
  · rw [map_sum, veluImageY_eq_sum]
    refine (Finset.sum_congr rfl fun Q _ ↦ hdyπ Q).trans ?_
    exact Fintype.sum_equiv eC _ _ fun Q ↦ rfl

/-- **Integrality and exact reduction of `veluCurve` for non-canonical subgroups**: if `C` is a
finite subgroup of `W(K)` mapping bijectively under reduction onto `C_k ≤ W_k(k)`, then
`veluCurve W C` has all five Weierstrass coefficients in `v.valuationSubring`, has good reduction,
and reduces modulo `𝔪_O` to `veluCurve W_k C_k`. -/
theorem veluCurve_noncanonical_reduction {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) [DecidableEq (ResidueField v.valuationSubring)]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    (W_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic]
    (C : AddSubgroup (((W_O.baseChange K).toAffine)⁄K).toAffine.Point) [Finite C]
    (C_k : AddSubgroup
      ((((integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
        (residue v.valuationSubring)).toAffine)⁄(ResidueField v.valuationSubring)).toAffine.Point)
    [Finite C_k]
    (hC_bij :
      let W := (W_O.baseChange K).toAffine
      let W_k := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
      Set.BijOn (integralReductionHom v W_O)
        ((C.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).toAddMonoidHom :
          AddSubgroup W.Point) : Set W.Point)
        ((C_k.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_k).toAddMonoidHom :
          AddSubgroup W_k.Point) : Set W_k.Point)) :
    let W := (W_O.baseChange K).toAffine
    have _ : WeierstrassCurve.IsIntegral v.valuationSubring W := ⟨W_O, rfl⟩
    have _ : (integralModel v.valuationSubring W).IsElliptic :=
      (integralModel_baseChange_self (R := v.valuationSubring) (K := K) W_O).symm ▸ ‹W_O.IsElliptic›
    let W_k := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
    ∃ (W'_O : WeierstrassCurve v.valuationSubring),
      W'_O.IsElliptic ∧
      W'_O.baseChange K = WeierstrassCurve.Affine.veluCurve W C ∧
      W'_O.map (residue v.valuationSubring) = WeierstrassCurve.Affine.veluCurve W_k C_k := by
  classical
  let _ := Fintype.ofFinite C
  let _ := Fintype.ofFinite C_k
  intro W _ _ W_k
  have hmod : integralModel v.valuationSubring W = W_O :=
    integralModel_baseChange_self (R := v.valuationSubring) W_O
  let O := v.valuationSubring
  let π := residue O
  let ι := algebraMap O K
  let W' := WeierstrassCurve.Affine.veluCurve W C
  let W'_k := WeierstrassCurve.Affine.veluCurve W_k C_k
  obtain ⟨Q, hQ, hdet_k⟩ := exists_five_points_weierstrass_det_ne_zero W'_k ∅
  have hsurj := (WeierstrassCurve.Affine.veluIsogeny W_k C_k).toPointHom_surjective
  have hexR : ∀ i : Fin 5, ∃ R : W_k.Point,
      (WeierstrassCurve.Affine.veluIsogeny W_k C_k).toPointHom R = Q i := fun i ↦ hsurj (Q i)
  choose R_k hRk using hexR
  have hRk_not : ∀ i : Fin 5,
      WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_k (R_k i) ∉ C_k := fun i hmem ↦ by
    have h0 : (WeierstrassCurve.Affine.veluIsogeny W_k C_k).toPointHom (R_k i) = 0 :=
      (TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero _ _).mp
        (by rw [WeierstrassCurve.Affine.ker_veluIsogeny]; exact hmem)
    exact (hQ i).1 ((hRk i).symm.trans h0)
  have hRk_lift : ∀ i : Fin 5, ∃ R : W.Point,
      WeierstrassCurve.Affine.Point.reductionHom v (W := W) R = R_k i := fun i ↦ by
    cases hRi : R_k i with
    | zero =>
      exfalso
      apply hRk_not i
      rw [hRi, ← WeierstrassCurve.Affine.Point.zero_def, map_zero]
      exact C_k.zero_mem
    | some xbar ybar hns =>
      have heq_O : (W_O.map π).toAffine.Equation xbar ybar := by
        simpa [W_k, hmod] using hns.1
      obtain ⟨x, y, hxy, hxπ, hyπ⟩ := exists_point_lift_of_valuationSubring v W_O heq_O
      have hxyK : W.Equation (x : K) (y : K) := by
        simpa [W, WeierstrassCurve.baseChange] using hxy.map (algebraMap O K)
      have hnsK : W.Nonsingular (x : K) (y : K) :=
        (W.equation_iff_nonsingular_of_Δ_ne_zero (W_O.baseChange K).isUnit_Δ.ne_zero).mp hxyK
      have hvx : v (x : K) ≤ 1 := (v.mem_valuationSubring_iff _).mp x.2
      have hvy : v (y : K) ≤ 1 :=
        WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one v hnsK.1 hvx
      have hvx_eq : (⟨(x : K), (v.mem_valuationSubring_iff _).mpr hvx⟩ : O) = x := Subtype.ext rfl
      have hvy_eq : (⟨(y : K), (v.mem_valuationSubring_iff _).mpr hvy⟩ : O) = y := Subtype.ext rfl
      have h1 : π ⟨(x : K), (v.mem_valuationSubring_iff _).mpr hvx⟩ = xbar := by
        rw [hvx_eq]; exact hxπ
      have h2 : π ⟨(y : K), (v.mem_valuationSubring_iff _).mpr hvy⟩ = ybar := by
        rw [hvy_eq]; exact hyπ
      have hns' : W_k.Nonsingular (π ⟨(x : K), (v.mem_valuationSubring_iff _).mpr hvx⟩)
          (π ⟨(y : K), (v.mem_valuationSubring_iff _).mpr hvy⟩) := by
        rw [h1, h2]; exact hns
      refine ⟨.some (x : K) (y : K) hnsK, ?_⟩
      rw [WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v hnsK hvx hns']
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨h1, h2⟩
  choose R hR using hRk_lift
  have hvelu_img : ∀ i : Fin 5, ∃ (xO yO : O),
      (xO : K) = veluImageX W C (R i) ∧
      (yO : K) = veluImageY W C (R i) ∧
      π xO = (Q i).xCoord ∧
      π yO = (Q i).yCoord := fun i ↦ by
    obtain ⟨xO, yO, hxK, hyK, hxπ, hyπ⟩ :=
      veluImage_noncanonical_reduction v W_O C C_k hC_bij (R i) (by
        dsimp only; rw [hR i]; exact hRk_not i)
    refine ⟨xO, yO, hxK, hyK, ?_, ?_⟩
    · rw [hxπ, hR i]
      cases hRi : R_k i with
      | zero =>
        exfalso; apply hRk_not i
        rw [hRi, ← WeierstrassCurve.Affine.Point.zero_def, map_zero]
        exact C_k.zero_mem
      | some xbar ybar hns =>
        have hQi := hRk i
        rw [hRi, veluIsogeny_toPointHom_some W_k C_k hns (hRi ▸ hRk_not i)] at hQi
        rw [← hQi, WeierstrassCurve.Affine.Point.xCoord_some]
    · rw [hyπ, hR i]
      cases hRi : R_k i with
      | zero =>
        exfalso; apply hRk_not i
        rw [hRi, ← WeierstrassCurve.Affine.Point.zero_def, map_zero]
        exact C_k.zero_mem
      | some xbar ybar hns =>
        have hQi := hRk i
        rw [hRi, veluIsogeny_toPointHom_some W_k C_k hns (hRi ▸ hRk_not i)] at hQi
        rw [← hQi, WeierstrassCurve.Affine.Point.yCoord_some]
  choose xO yO hxK hyK hxπ hyπ using hvelu_img
  let M_O : Matrix (Fin 5) (Fin 5) O :=
    Matrix.of fun i ↦ ![1, xO i, yO i, xO i ^ 2, xO i * yO i]
  let rhs_O : Fin 5 → O := fun i ↦ xO i ^ 3 - yO i ^ 2
  have hM_map_π : M_O.map π = Matrix.of fun i : Fin 5 ↦
      ![(1 : ResidueField O), (Q i).xCoord, (Q i).yCoord,
        (Q i).xCoord ^ 2, (Q i).xCoord * (Q i).yCoord] := by
    ext i j; fin_cases j <;> simp [M_O, hxπ, hyπ]
  have hdet_unit : IsUnit M_O.det := by
    rw [← notMem_maximalIdeal]
    intro hmem
    have h0 : π M_O.det = 0 := (residue_eq_zero_iff _).mpr hmem
    rw [RingHom.map_det π M_O] at h0
    change (M_O.map π).det = 0 at h0
    rw [hM_map_π] at h0
    exact hdet_k h0
  let v_O : Fin 5 → O := M_O⁻¹ *ᵥ rhs_O
  have hM_v_O : M_O *ᵥ v_O = rhs_O := by
    dsimp only [v_O]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M_O hdet_unit, Matrix.one_mulVec]
  let W'_O : WeierstrassCurve O := ⟨v_O 4, -v_O 3, v_O 2, -v_O 1, -v_O 0⟩
  have hW'_K_eq : W'_O.baseChange K = W' := by
    let v_K : Fin 5 → K := ![-W'.a₆, -W'.a₄, W'.a₃, -W'.a₂, W'.a₁]
    have hM_K_v : (M_O.map ι) *ᵥ v_K = ι ∘ rhs_O := by
      ext i
      have hRi_ne : R i ≠ 0 := fun h0 ↦ by
        apply hRk_not i; rw [← hR i, h0, map_zero, map_zero]; exact C_k.zero_mem
      obtain ⟨xR, yR, hnsR, hReq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hRi_ne
      have hnotC : WeierstrassCurve.Affine.Point.equivBaseChangeSelf W (R i) ∉ C := fun hmem ↦ by
        apply hRk_not i
        rw [← hR i]
        exact hC_bij.mapsTo hmem
      have hns := nonsingular_veluImage W C hnsR (hReq ▸ hnotC)
      have heq := hns.1
      rw [WeierstrassCurve.Affine.equation_iff, ← hReq, ← hxK i, ← hyK i] at heq
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.map_apply, M_O,
        Matrix.of_apply, v_K, Function.comp_apply, rhs_O, map_sub, map_pow, map_mul, map_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [show ∀ a : O, ι a = (a : K) from fun _ ↦ rfl]
      linear_combination heq
    have hM_K_vO : (M_O.map ι) *ᵥ (ι ∘ v_O) = ι ∘ rhs_O := by
      ext i
      have hi := congrArg ι (congrFun hM_v_O i)
      simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using hi
    have hdet_K : IsUnit (M_O.map ι).det := by
      have hu := hdet_unit.map ι
      rwa [RingHom.map_det ι M_O] at hu
    have hv_eq : ι ∘ v_O = v_K := by
      have h1 := congrArg (fun w ↦ (M_O.map ι)⁻¹ *ᵥ w) (hM_K_vO.trans hM_K_v.symm)
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_K] using h1
    have hcoord (j : Fin 5) : ι (v_O j) = v_K j := congrFun hv_eq j
    ext
    · exact hcoord 4
    · simpa [W'_O, v_K, ι, WeierstrassCurve.baseChange] using congrArg Neg.neg (hcoord 3)
    · exact hcoord 2
    · simpa [W'_O, v_K, ι, WeierstrassCurve.baseChange] using congrArg Neg.neg (hcoord 1)
    · simpa [W'_O, v_K, ι, WeierstrassCurve.baseChange] using congrArg Neg.neg (hcoord 0)
  have hW'_k_eq : W'_O.map π = W'_k := by
    let v_k : Fin 5 → ResidueField O := ![-W'_k.a₆, -W'_k.a₄, W'_k.a₃, -W'_k.a₂, W'_k.a₁]
    have hM_k_v : (M_O.map π) *ᵥ v_k = π ∘ rhs_O := by
      ext i
      cases hQi : Q i with
      | zero => exact ((hQ i).1 hQi).elim
      | some xq yq hnsq =>
        have heq := hnsq.1
        rw [WeierstrassCurve.Affine.equation_iff] at heq
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.map_apply, M_O,
          Matrix.of_apply, v_k, Function.comp_apply, rhs_O, map_sub, map_pow, map_mul, map_one,
          hxπ i, hyπ i, hQi, WeierstrassCurve.Affine.Point.xCoord_some,
          WeierstrassCurve.Affine.Point.yCoord_some, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linear_combination heq
    have hM_k_vO : (M_O.map π) *ᵥ (π ∘ v_O) = π ∘ rhs_O := by
      ext i
      have hi := congrArg π (congrFun hM_v_O i)
      simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using hi
    have hdet_ku : IsUnit (M_O.map π).det := by
      have hu := hdet_unit.map π
      rwa [RingHom.map_det π M_O] at hu
    have hv_eq : π ∘ v_O = v_k := by
      have h1 := congrArg (fun w ↦ (M_O.map π)⁻¹ *ᵥ w) (hM_k_vO.trans hM_k_v.symm)
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_ku] using h1
    have hcoord (j : Fin 5) : π (v_O j) = v_k j := congrFun hv_eq j
    ext
    · exact hcoord 4
    · simpa [W'_O, v_k] using congrArg Neg.neg (hcoord 3)
    · exact hcoord 2
    · simpa [W'_O, v_k] using congrArg Neg.neg (hcoord 1)
    · simpa [W'_O, v_k] using congrArg Neg.neg (hcoord 0)
  have hW'_O_ell : W'_O.IsElliptic := by
    refine ⟨(notMem_maximalIdeal.mp fun hmem ↦ ?_)⟩
    have h0 : π W'_O.Δ = 0 := (residue_eq_zero_iff _).mpr hmem
    rw [← WeierstrassCurve.map_Δ, hW'_k_eq] at h0
    exact W'_k.isUnit_Δ.ne_zero h0
  exact ⟨W'_O, hW'_O_ell, hW'_K_eq, hW'_k_eq⟩

/-- **Tate normal form reduction of non-canonical `ℓ`-isogeny quotients**: for an ordinary
elliptic curve `W_k` over `k = ResidueField O` (`CharP k ℓ`, `IsAlgClosed k`) lifted to `W_O`
over `O = v.valuationSubring` (`CharZero K`, `IsAlgClosed K`), a point `P ∈ W(K)` whose reduction
`P_k ∈ W_k(k)` satisfies `2 • (ℓ • P_k) ≠ 0` and `3 • (ℓ • P_k) ≠ 0`, and ANY non-canonical
order-`ℓ` subgroup `C ≤ W[ℓ]` (mapping bijectively onto `W_k[ℓ]`), the Vélu quotient
`(veluCurve W C, (veluIsogeny W C).toPointHom P)` has integral Tate normal form `(aO, bO) ∈ O²`
reducing to `(ā, b̄)` with `(ā ^ ℓ, b̄ ^ ℓ) = (W_k, ℓ • P_k).tateNormalFormCoeffs`. -/
theorem noncanonical_velu_tateNormalForm_reduction {K Γ₀ : Type*} [Field K]
    [IsAlgClosed K] [DecidableEq K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) [DecidableEq (ResidueField v.valuationSubring)]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [CharP (ResidueField v.valuationSubring) ℓ]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    (W_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic]
    (hord : (W_O.map (residue v.valuationSubring)).IsOrdinary ℓ)
    (C : AddSubgroup (((W_O.baseChange K).toAffine)⁄K).toAffine.Point) [Finite C]
    (hC_bij :
      let W := (W_O.baseChange K).toAffine
      let W_k := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
      Set.BijOn (integralReductionHom v W_O)
        ((C.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).toAddMonoidHom :
          AddSubgroup W.Point) : Set W.Point)
        (AddSubgroup.torsionBy W_k.Point (ℓ : ℤ) : Set W_k.Point))
    (P : (W_O.baseChange K).toAffine.Point)
    (h2P : 2 • (ℓ • integralReductionHom v W_O P) ≠ 0)
    (h3P : 3 • (ℓ • integralReductionHom v W_O P) ≠ 0) :
    let W := (W_O.baseChange K).toAffine
    let W_k := (integralModel v.valuationSubring W).map (residue v.valuationSubring)
    let P_k := integralReductionHom v W_O P
    ∃ (aO bO : v.valuationSubring),
      ((aO : K), (bO : K)) =
        (⟨WeierstrassCurve.Affine.veluCurve W C,
          (WeierstrassCurve.Affine.veluIsogeny W C).toPointHom P⟩ :
            PointedWeierstrassCurve K).tateNormalFormCoeffs ∧
      (residue v.valuationSubring aO ^ ℓ, residue v.valuationSubring bO ^ ℓ) =
        (⟨W_k, ℓ • P_k⟩ :
          PointedWeierstrassCurve (ResidueField v.valuationSubring)).tateNormalFormCoeffs := by
  classical
  let _ := Fintype.ofFinite C
  intro W W_k P_k
  have _ : WeierstrassCurve.IsIntegral v.valuationSubring W := ⟨W_O, rfl⟩
  have hmod : integralModel v.valuationSubring W = W_O :=
    integralModel_baseChange_self (R := v.valuationSubring) W_O
  have _ : (integralModel v.valuationSubring W).IsElliptic :=
    isElliptic_integralModel_baseChange v W_O
  let O := v.valuationSubring
  let k := ResidueField O
  let π := residue O
  let ι := algebraMap O K
  have _ : ExpChar k ℓ := .prime hℓ.out
  have hWk_ord : W_k.IsOrdinary ℓ := by rwa [show W_k = W_O.map π from congrArg (·.map π) hmod]
  let eWk := WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_k.toAffine
  let C_k : AddSubgroup (W_k.toAffine⁄k).toAffine.Point :=
    (AddSubgroup.torsionBy W_k.toAffine.Point (ℓ : ℤ)).map eWk.toAddMonoidHom
  have hCk_comap :
      C_k.comap eWk.toAddMonoidHom = AddSubgroup.torsionBy W_k.toAffine.Point (ℓ : ℤ) := by
    ext x; simp [C_k]
  have hcardCk : Nat.card C_k = ℓ := by
    have h1 := natCard_torsionBy_pow_of_isOrdinary W_k hWk_ord (r := 1) one_ne_zero
    rw [pow_one] at h1
    let e : AddSubgroup.torsionBy W_k.toAffine.Point (ℓ : ℤ) ≃ C_k :=
      { toFun := fun x ↦ ⟨eWk x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨eWk.symm y.1, by
          rcases y.2 with ⟨x, hx, hxy⟩; simpa [← hxy] using hx⟩
        left_inv := fun x ↦ Subtype.ext (eWk.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eWk.apply_symm_apply y.1) }
    rw [← Nat.card_congr e, h1]
  have _ : Finite C_k := Nat.finite_of_card_ne_zero (by rw [hcardCk]; exact hℓ.out.ne_zero)
  let _ : Fintype C_k := Fintype.ofFinite C_k
  have hC_bij' : Set.BijOn (WeierstrassCurve.Affine.Point.reductionHom v (W := W))
      ((C.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).toAddMonoidHom :
        AddSubgroup W.Point) : Set W.Point)
      ((C_k.comap eWk.toAddMonoidHom : AddSubgroup W_k.toAffine.Point) : Set W_k.toAffine.Point) :=
    by simpa only [hCk_comap] using hC_bij
  obtain ⟨W'_O, hW'_O_ell, hW'_K, hW'_k⟩ := veluCurve_noncanonical_reduction v W_O C C_k hC_bij'
  have hPk_not : eWk P_k ∉ C_k := fun hmem ↦ by
    have hℓPk : ℓ • P_k = 0 := AddSubgroup.torsionBy.nsmul_iff.mp (hCk_comap ▸ hmem)
    exact h2P (by change 2 • (ℓ • P_k) = 0; rw [hℓPk, nsmul_zero])
  obtain ⟨xO, yO, hxK, hyK, hxπ, hyπ⟩ :=
    veluImage_noncanonical_reduction v W_O C C_k hC_bij' P hPk_not
  have hPk_ne : P_k ≠ 0 := fun h0 ↦ hPk_not (by rw [h0, map_zero]; exact C_k.zero_mem)
  have hP_ne : P ≠ 0 := fun h0 ↦ hPk_ne (by
    change WeierstrassCurve.Affine.Point.reductionHom v P = 0; rw [h0, map_zero])
  obtain ⟨xP, yP, hnsP, hPeq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hP_ne
  obtain ⟨xPk, yPk, hnsPk, hPkeq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hPk_ne
  have hP_notC : WeierstrassCurve.Affine.Point.equivBaseChangeSelf W P ∉ C := fun hmem ↦
    hPk_not (hC_bij'.mapsTo hmem)
  have hφP : (WeierstrassCurve.Affine.veluIsogeny W C).toPointHom P =
      .some (xO : K) (yO : K) (by
        rw [hxK, hyK, hPeq]; exact nonsingular_veluImage W C hnsP (hPeq ▸ hP_notC)) := by
    conv_lhs => rw [hPeq]
    rw [veluIsogeny_toPointHom_some W C hnsP (hPeq ▸ hP_notC)]
    simp only [WeierstrassCurve.Affine.Point.some.injEq, ← hPeq]
    exact ⟨hxK.symm, hyK.symm⟩
  have hxπ' : π xO = veluImageX W_k.toAffine C_k P_k := hxπ
  have hyπ' : π yO = veluImageY W_k.toAffine C_k P_k := hyπ
  have hφPk : (WeierstrassCurve.Affine.veluIsogeny W_k.toAffine C_k).toPointHom P_k =
      .some (π xO) (π yO) (by
        rw [hxπ', hyπ', hPkeq]
        exact nonsingular_veluImage W_k.toAffine C_k hnsPk (hPkeq ▸ hPk_not)) := by
    conv_lhs => rw [hPkeq]
    rw [veluIsogeny_toPointHom_some W_k.toAffine C_k hnsPk (hPkeq ▸ hPk_not)]
    simp only [WeierstrassCurve.Affine.Point.some.injEq, ← hPkeq]
    exact ⟨hxπ'.symm, hyπ'.symm⟩
  -- Identify `(veluCurve W_k C_k, veluIsogeny P_k)` with `(W_k^{(1/ℓ)}, V(P_k))` via Verschiebung.
  let σinv : k ≃+* k := (frobeniusEquiv k ℓ).symm
  let W_inv : WeierstrassCurve k := W_k.map (σinv : k →+* k)
  have hWinv_frob : W_inv.map (frobenius k ℓ) = W_k := by
    rw [WeierstrassCurve.map_map]
    have hcomp : (frobenius k ℓ).comp (σinv : k →+* k) = RingHom.id k := by
      ext x
      change (frobeniusEquiv k ℓ) ((frobeniusEquiv k ℓ).symm x) = x
      exact (frobeniusEquiv k ℓ).apply_symm_apply x
    rw [hcomp, WeierstrassCurve.map_id]
  have hWinv_ell : W_inv.IsElliptic := inferInstance
  have hWinv_ord : W_inv.IsOrdinary ℓ := by
    rw [WeierstrassCurve.isOrdinary_iff_height_formalGroup_eq_one] at hWk_ord ⊢
    rw [← hWinv_frob, WeierstrassCurve.map_formalGroup, FormalGroup.height_map] at hWk_ord
    exact hWk_ord
  let V : TauCeti.Isogeny (W_inv.map (frobenius k ℓ)).toAffine W_inv.toAffine :=
    TauCeti.Isogeny.verschiebungIsogeny ℓ W_inv.toAffine
  have hV_sep : Algebra.IsSeparable V.fieldPullback.fieldRange
      (W_inv.map (frobenius k ℓ)).toAffine.FunctionField :=
    (W_inv.isOrdinary_iff_isSeparable_verschiebungIsogeny ℓ hℓ.out).mp hWinv_ord
  have h1_eq : (1 : WeierstrassCurve.VariableChange k) • W_k.toAffine =
      (W_inv.map (frobenius k ℓ)).toAffine := by
    rw [one_smul]; exact congrArg WeierstrassCurve.toAffine hWinv_frob.symm
  let vc1 : TauCeti.Isogeny W_k.toAffine (W_inv.map (frobenius k ℓ)).toAffine :=
    TauCeti.Isogeny.variableChangeIsogeny 1 h1_eq
  let V_k : TauCeti.Isogeny W_k.toAffine W_inv.toAffine := V.comp vc1
  have hvc1_ins : vc1.inseparableDegree = 1 := by
    have hmul := vc1.separableDegree_mul_inseparableDegree
    rw [TauCeti.Isogeny.degree_variableChangeIsogeny] at hmul
    exact Nat.eq_one_of_mul_eq_one_left hmul
  have _ : Algebra.IsSeparable vc1.fieldPullback.fieldRange W_k.toAffine.FunctionField :=
    (TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable vc1).mp hvc1_ins
  have hVk_sep : Algebra.IsSeparable V_k.fieldPullback.fieldRange W_k.toAffine.FunctionField := by
    rw [← TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable,
      TauCeti.Isogeny.inseparableDegree_comp]
    have hV_ins : V.inseparableDegree = 1 :=
      (TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable V).mpr hV_sep
    rw [hV_ins, hvc1_ins, one_mul]
  have hvc1_pt : ∀ Q : W_k.toAffine.Point,
      (TauCeti.Isogeny.Hom.ofIsogeny vc1).pointMap Q =
        Equiv.cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point) hWinv_frob.symm) Q :=
    fun Q ↦ by
      rw [TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
        variableChangeIsogeny_toPointHom (1 : WeierstrassCurve.VariableChange k)
          (by rw [one_smul]; exact hWinv_frob.symm)]
      have h1 : (WeierstrassCurve.Affine.Point.equivVariableChange W_k.toAffine 1).symm Q =
          cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point)
            (one_smul _ W_k).symm) Q := by
        apply (WeierstrassCurve.Affine.Point.equivVariableChange W_k.toAffine 1).injective
        rw [Equiv.apply_symm_apply, WeierstrassCurve.Affine.Point.equivVariableChange_one,
          cast_cast]
        rfl
      rw [h1]
      exact cast_cast _ _ Q
  have hVk_ker : V_k.ker = C_k := by
    have hcardVk : Nat.card V_k.ker = ℓ := by
      rw [V_k.card_ker_eq_degree, TauCeti.Isogeny.degree_comp,
        TauCeti.Isogeny.degree_verschiebungIsogeny,
        TauCeti.Isogeny.degree_variableChangeIsogeny, mul_one]
    have hVk_le : V_k.ker ≤ C_k := fun Q hQ ↦ by
      have hQ0 : (TauCeti.Isogeny.Hom.ofIsogeny V_k).pointMap (eWk.symm Q) = 0 := by
        rw [TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom]
        exact (TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero V_k _).mp
          (by change eWk (eWk.symm Q) ∈ V_k.ker; rw [AddEquiv.apply_symm_apply]; exact hQ)
      have hFV_pt : (TauCeti.Isogeny.Hom.ofIsogeny
          (TauCeti.Isogeny.relativeFrobeniusIsogeny ℓ W_inv.toAffine)).pointMap
          ((TauCeti.Isogeny.Hom.ofIsogeny V_k).pointMap (eWk.symm Q)) =
          ℓ • (TauCeti.Isogeny.Hom.ofIsogeny vc1).pointMap (eWk.symm Q) := by
        dsimp only [V_k]
        rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_pointMap]
        exact TauCeti.Isogeny.pointMap_relativeFrobeniusIsogeny_pointMap_verschiebungIsogeny
          ℓ W_inv.toAffine _
      rw [hQ0, TauCeti.Isogeny.Hom.pointMap_zero, hvc1_pt] at hFV_pt
      have hℓ0 : ℓ • eWk.symm Q = 0 := by
        have hcast_eq :
            Equiv.cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point) hWinv_frob.symm)
              (ℓ • eWk.symm Q) =
            Equiv.cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point) hWinv_frob.symm)
              (0 : W_k.toAffine.Point) := by
          rw [cast_point_nsmul hWinv_frob.symm, cast_point_zero hWinv_frob.symm, ← hFV_pt]
        exact (Equiv.cast _).injective hcast_eq
      rw [← AddEquiv.apply_symm_apply eWk Q]
      exact ⟨eWk.symm Q, AddSubgroup.torsionBy.nsmul_iff.mpr hℓ0, rfl⟩
    exact eq_of_le_of_natCard_eq hVk_le (hcardVk.trans hcardCk.symm)
  obtain ⟨C_vc, ⟨hC_vc₀, hC_vc_comp₀⟩, -⟩ :=
    WeierstrassCurve.Affine.existsUnique_variableChangeIsogeny_comp_veluIsogeny_eq_of_isSeparable
      V_k
  obtain ⟨hC_vc, hC_vc_comp⟩ := velu_eq_of_ker_eq hVk_ker hC_vc_comp₀
  have hQ_eq_Vk : (WeierstrassCurve.Affine.Point.equivVariableChange
      (WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k) C_vc).symm
      ((WeierstrassCurve.Affine.veluIsogeny W_k.toAffine C_k).toPointHom P_k) =
      Equiv.cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point) hC_vc.symm)
        (V_k.toPointHom P_k) := by
    have h1 := congrArg
      (fun f : TauCeti.Isogeny W_k.toAffine W_inv.toAffine ↦
        (TauCeti.Isogeny.Hom.ofIsogeny f).pointMap P_k)
      hC_vc_comp
    have hvc_ins : (TauCeti.Isogeny.variableChangeIsogeny C_vc hC_vc).inseparableDegree = 1 := by
      have hmul :=
        (TauCeti.Isogeny.variableChangeIsogeny C_vc hC_vc).separableDegree_mul_inseparableDegree
      rw [TauCeti.Isogeny.degree_variableChangeIsogeny] at hmul
      exact Nat.eq_one_of_mul_eq_one_left hmul
    have _ : Algebra.IsSeparable
        (TauCeti.Isogeny.variableChangeIsogeny C_vc hC_vc).fieldPullback.fieldRange
        (WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k).toAffine.FunctionField :=
      (TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable _).mp hvc_ins
    rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
      TauCeti.Isogeny.Hom.comp_pointMap,
      TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
      TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
      TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
      variableChangeIsogeny_toPointHom C_vc hC_vc] at h1
    simpa [cast_point_symm_apply] using (congrArg (Equiv.cast
      (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point) hC_vc.symm)) h1)
  have hF_Vk : WeierstrassCurve.Affine.Point.mapAlong (frobenius k ℓ) (frobenius k ℓ).injective
      (V_k.toPointHom P_k) =
      Equiv.cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point) hWinv_frob.symm)
        (ℓ • P_k) := by
    have h1 := TauCeti.Isogeny.pointMap_relativeFrobeniusIsogeny_pointMap_verschiebungIsogeny
      ℓ W_inv.toAffine ((TauCeti.Isogeny.Hom.ofIsogeny vc1).pointMap P_k)
    have hF1 := pointMap_relativeFrobeniusIsogeny_eq ℓ W_inv.toAffine (V_k.toPointHom P_k)
    have hcomp : (TauCeti.Isogeny.Hom.ofIsogeny V_k).pointMap P_k =
        (TauCeti.Isogeny.Hom.ofIsogeny V).pointMap
          ((TauCeti.Isogeny.Hom.ofIsogeny vc1).pointMap P_k) := by
      dsimp only [V_k]
      rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_pointMap]
    rw [← hF1, ← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom, hcomp, h1, hvc1_pt,
      ← cast_point_nsmul hWinv_frob.symm]
  have h2Vk : 2 • V_k.toPointHom P_k ≠ 0 := fun h0 ↦ h2P <| by
    have h1 := congrArg (WeierstrassCurve.Affine.Point.mapAlong (frobenius k ℓ)
      (frobenius k ℓ).injective) h0
    rw [← natCast_zsmul, WeierstrassCurve.Affine.Point.mapAlong_zsmul, natCast_zsmul,
      WeierstrassCurve.Affine.Point.mapAlong_zero, hF_Vk, ← cast_point_nsmul hWinv_frob.symm,
      ← cast_point_zero hWinv_frob.symm] at h1
    exact (Equiv.cast _).injective h1
  have h3Vk : 3 • V_k.toPointHom P_k ≠ 0 := fun h0 ↦ h3P <| by
    have h1 := congrArg (WeierstrassCurve.Affine.Point.mapAlong (frobenius k ℓ)
      (frobenius k ℓ).injective) h0
    rw [← natCast_zsmul, WeierstrassCurve.Affine.Point.mapAlong_zsmul, natCast_zsmul,
      WeierstrassCurve.Affine.Point.mapAlong_zero, hF_Vk, ← cast_point_nsmul hWinv_frob.symm,
      ← cast_point_zero hWinv_frob.symm] at h1
    exact (Equiv.cast _).injective h1
  have hX_smul : C_vc • (⟨WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k,
        (WeierstrassCurve.Affine.veluIsogeny W_k.toAffine C_k).toPointHom P_k⟩ :
          PointedWeierstrassCurve k) = ⟨W_inv, V_k.toPointHom P_k⟩ := by
    refine PointedWeierstrassCurve.ext_cast hC_vc ?_
    rw [PointedWeierstrassCurve.smul_point, hQ_eq_Vk]
    exact cast_point_symm_apply hC_vc (V_k.toPointHom P_k)
  have h2velu : 2 • (WeierstrassCurve.Affine.veluIsogeny W_k.toAffine C_k).toPointHom P_k ≠ 0 := by
    intro h0
    have hsm := (PointedWeierstrassCurve.nsmul_smul_point_eq_zero_iff C_vc
      ⟨WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k,
        (WeierstrassCurve.Affine.veluIsogeny W_k.toAffine C_k).toPointHom P_k⟩ 2).mpr h0
    rw [hX_smul] at hsm
    exact h2Vk hsm
  have _h3velu : 3 • (WeierstrassCurve.Affine.veluIsogeny W_k.toAffine C_k).toPointHom P_k ≠ 0 := by
    intro h0
    have hsm := (PointedWeierstrassCurve.nsmul_smul_point_eq_zero_iff C_vc
      ⟨WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k,
        (WeierstrassCurve.Affine.veluIsogeny W_k.toAffine C_k).toPointHom P_k⟩ 3).mpr h0
    rw [hX_smul] at hsm
    exact h3Vk hsm
  -- Since `2 • P_velu_k ≠ 0` and `3 • P_velu_k ≠ 0`, `ψ₂` is a unit in `O`.
  have hns_velu_k : (WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k).toAffine.Nonsingular
      (π xO) (π yO) := by
    rw [hxπ', hyπ', hPkeq]
    exact nonsingular_veluImage W_k.toAffine C_k hnsPk (hPkeq ▸ hPk_not)
  have hψ₂_k :
      (WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k).ψ₂.evalEval (π xO) (π yO) ≠ 0 :=
    (WeierstrassCurve.evalEval_ψ₂_eq_zero_iff_nsmul_eq_zero _ hns_velu_k).not.mpr
      (hφPk ▸ h2velu)
  let ψ₂O : O := W'_O.ψ₂.evalEval xO yO
  let Ψ₃O : O := W'_O.Ψ₃.eval xO
  have hW'_k' : W'_O.map π = WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k := hW'_k
  have hψ₂O_π : π ψ₂O =
      (WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k).ψ₂.evalEval (π xO) (π yO) := by
    rw [← hW'_k', WeierstrassCurve.map_ψ₂, Polynomial.map_mapRingHom_evalEval]
  have hΨ₃O_π : π Ψ₃O =
      (WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k).Ψ₃.eval (π xO) := by
    rw [← hW'_k', WeierstrassCurve.map_Ψ₃, Polynomial.eval_map_apply]
  have hψ₂O_unit : IsUnit ψ₂O := notMem_maximalIdeal.mp fun hm ↦
    hψ₂_k (hψ₂O_π.symm.trans ((residue_eq_zero_iff _).mpr hm))
  have hψ₂O_inv_π : π ((hψ₂O_unit.unit⁻¹ : Oˣ) : O) = (π ψ₂O)⁻¹ := by
    apply mul_left_cancel₀ (hψ₂O_π.symm ▸ hψ₂_k)
    rw [← map_mul, hψ₂O_unit.mul_val_inv, map_one, mul_inv_cancel₀ (hψ₂O_π.symm ▸ hψ₂_k)]
  have hψ₂O_inv_K : ι ((hψ₂O_unit.unit⁻¹ : Oˣ) : O) = (ι ψ₂O)⁻¹ := by
    have h0 : ι ψ₂O ≠ 0 := (hψ₂O_unit.map ι).ne_zero
    apply mul_left_cancel₀ h0
    rw [← map_mul, hψ₂O_unit.mul_val_inv, map_one, mul_inv_cancel₀ h0]
  let invψ₂ : O := (hψ₂O_unit.unit⁻¹ : Oˣ)
  let aO : O := Ψ₃O * invψ₂ ^ 3 *
    (W'_O.a₁ + 2 * ((W'_O.a₄ + 2 * xO * W'_O.a₂ - yO * W'_O.a₁ + 3 * xO ^ 2) * invψ₂))
  let bO : O := Ψ₃O ^ 3 * invψ₂ ^ 8
  have hW'_K' : W'_O.map ι = WeierstrassCurve.Affine.veluCurve W C := hW'_K
  have hψ₂O_K :
      ι ψ₂O = (WeierstrassCurve.Affine.veluCurve W C).ψ₂.evalEval (xO : K) (yO : K) := by
    rw [← hW'_K', WeierstrassCurve.map_ψ₂]
    change ι (W'_O.ψ₂.evalEval xO yO) =
      (W'_O.ψ₂.map (Polynomial.mapRingHom ι)).evalEval (ι xO) (ι yO)
    rw [Polynomial.map_mapRingHom_evalEval]
  have hΨ₃O_K : ι Ψ₃O = (WeierstrassCurve.Affine.veluCurve W C).Ψ₃.eval (xO : K) := by
    rw [← hW'_K', WeierstrassCurve.map_Ψ₃]
    exact (Polynomial.eval_map_apply ι xO).symm
  have hAB_K : ((aO : K), (bO : K)) =
      (⟨WeierstrassCurve.Affine.veluCurve W C,
        (WeierstrassCurve.Affine.veluIsogeny W C).toPointHom P⟩ :
          PointedWeierstrassCurve K).tateNormalFormCoeffs := by
    rw [hφP, PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    have ha1 : ι W'_O.a₁ = (WeierstrassCurve.Affine.veluCurve W C).a₁ := by
      rw [← hW'_K', WeierstrassCurve.map_a₁]
    have ha2 : ι W'_O.a₂ = (WeierstrassCurve.Affine.veluCurve W C).a₂ := by
      rw [← hW'_K', WeierstrassCurve.map_a₂]
    have ha4 : ι W'_O.a₄ = (WeierstrassCurve.Affine.veluCurve W C).a₄ := by
      rw [← hW'_K', WeierstrassCurve.map_a₄]
    ext
    · change ι aO = _
      simp only [aO, invψ₂, map_mul, map_add, map_sub, map_pow, map_ofNat,
        hψ₂O_inv_K, hψ₂O_K, hΨ₃O_K, ha1, ha2, ha4]
      rfl
    · change ι bO = _
      simp only [bO, invψ₂, map_mul, map_pow, hψ₂O_inv_K, hψ₂O_K, hΨ₃O_K]
  have hAB_π : (π aO, π bO) =
      (⟨WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k,
        (WeierstrassCurve.Affine.veluIsogeny W_k.toAffine C_k).toPointHom P_k⟩ :
          PointedWeierstrassCurve k).tateNormalFormCoeffs := by
    rw [hφPk, PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    have ha1 : π W'_O.a₁ = (WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k).a₁ := by
      rw [← hW'_k', WeierstrassCurve.map_a₁]
    have ha2 : π W'_O.a₂ = (WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k).a₂ := by
      rw [← hW'_k', WeierstrassCurve.map_a₂]
    have ha4 : π W'_O.a₄ = (WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k).a₄ := by
      rw [← hW'_k', WeierstrassCurve.map_a₄]
    ext
    · simp only [aO, invψ₂, map_mul, map_add, map_sub, map_pow, map_ofNat,
        hψ₂O_inv_π, hψ₂O_π, hΨ₃O_π, ha1, ha2, ha4]
    · simp only [bO, invψ₂, map_mul, map_pow, hψ₂O_inv_π, hψ₂O_π, hΨ₃O_π]
  have hAB_V : (π aO, π bO) =
      (⟨W_inv, V_k.toPointHom P_k⟩ : PointedWeierstrassCurve k).tateNormalFormCoeffs := by
    rw [hAB_π, ← PointedWeierstrassCurve.tateNormalFormCoeffs_smul C_vc, hX_smul]
  refine ⟨aO, bO, hAB_K, ?_⟩
  have hVk_ne : V_k.toPointHom P_k ≠ 0 := fun h0 ↦ h2Vk (by rw [h0, smul_zero])
  obtain ⟨xv, yv, hnsv, hv_eq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hVk_ne
  have hAB_frob : (frobenius k ℓ (π aO), frobenius k ℓ (π bO)) =
      (⟨W_inv.map (frobenius k ℓ),
        WeierstrassCurve.Affine.Point.mapAlong (frobenius k ℓ) (frobenius k ℓ).injective
          (V_k.toPointHom P_k)⟩ : PointedWeierstrassCurve k).tateNormalFormCoeffs := by
    have hAB_V1 : π aO = (⟨W_inv, V_k.toPointHom P_k⟩ :
        PointedWeierstrassCurve k).tateNormalFormCoeffs.1 := congrArg Prod.fst hAB_V
    have hAB_V2 : π bO = (⟨W_inv, V_k.toPointHom P_k⟩ :
        PointedWeierstrassCurve k).tateNormalFormCoeffs.2 := congrArg Prod.snd hAB_V
    rw [hAB_V1, hAB_V2]
    conv_rhs => rw [hv_eq, WeierstrassCurve.Affine.Point.mapAlong_some]
    rw [hv_eq, PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some,
      PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    simp only [map_mul, map_add, map_sub, map_pow, map_inv₀, map_ofNat,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_Ψ₃, WeierstrassCurve.map_ψ₂,
      Polynomial.eval_map_apply, Polynomial.map_mapRingHom_evalEval]
  simp only [frobenius_def] at hAB_frob
  rw [hAB_frob, hF_Vk]
  congr 1
  refine PointedWeierstrassCurve.ext_cast hWinv_frob ?_
  exact cast_point_symm_apply hWinv_frob (ℓ • P_k)

/-- **`ℓ⁻¹`-twisted corollary for level-`L` modular points (`¬ ℓ ∣ L`)**: when `P_k` is an
`L`-torsion point with `2 • P_k ≠ 0`, `3 • P_k ≠ 0`, and `m * ℓ ≡ 1 [MOD L]`, the non-canonical
Vélu quotient of `(W, m • P)` has integral Tate normal form `(aO, bO)` reducing to `(ā, b̄)` with
`(ā ^ ℓ, b̄ ^ ℓ) = (W_k, P_k).tateNormalFormCoeffs` — i.e. the unique inverse-Frobenius point
`F⁻¹(W_k, P_k)`. -/
theorem noncanonical_velu_tateNormalForm_reduction_twisted {K Γ₀ : Type*} [Field K]
    [IsAlgClosed K] [DecidableEq K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) [DecidableEq (ResidueField v.valuationSubring)]
    {ℓ L m : ℕ} [hℓ : Fact ℓ.Prime] [CharP (ResidueField v.valuationSubring) ℓ]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    (hm : m * ℓ ≡ 1 [MOD L])
    (W_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic]
    (hord : (W_O.map (residue v.valuationSubring)).IsOrdinary ℓ)
    (C : AddSubgroup (((W_O.baseChange K).toAffine)⁄K).toAffine.Point) [Finite C]
    (hC_bij :
      let W := (W_O.baseChange K).toAffine
      let W_k := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
      Set.BijOn (integralReductionHom v W_O)
        ((C.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).toAddMonoidHom :
          AddSubgroup W.Point) : Set W.Point)
        (AddSubgroup.torsionBy W_k.Point (ℓ : ℤ) : Set W_k.Point))
    (P : (W_O.baseChange K).toAffine.Point)
    (hLP : L • integralReductionHom v W_O P = 0)
    (h2P : 2 • integralReductionHom v W_O P ≠ 0)
    (h3P : 3 • integralReductionHom v W_O P ≠ 0) :
    let W := (W_O.baseChange K).toAffine
    let W_k := (integralModel v.valuationSubring W).map (residue v.valuationSubring)
    let P_k := integralReductionHom v W_O P
    ∃ (aO bO : v.valuationSubring),
      ((aO : K), (bO : K)) =
        (⟨WeierstrassCurve.Affine.veluCurve W C,
          (WeierstrassCurve.Affine.veluIsogeny W C).toPointHom (m • P)⟩ :
            PointedWeierstrassCurve K).tateNormalFormCoeffs ∧
      (residue v.valuationSubring aO ^ ℓ, residue v.valuationSubring bO ^ ℓ) =
        (⟨W_k, P_k⟩ :
          PointedWeierstrassCurve (ResidueField v.valuationSubring)).tateNormalFormCoeffs := by
  intro W _W_k P_k
  have hℓm : ℓ • integralReductionHom v W_O (m • P) = P_k := by
    rw [map_nsmul, smul_smul, mul_comm ℓ m]
    have hdvd : (L : ℤ) ∣ ((m * ℓ : ℕ) : ℤ) - 1 := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hm.symm)
    rcases hdvd with ⟨q, hq⟩
    have heq : ((m * ℓ : ℕ) : ℤ) = 1 + (L : ℤ) * q := by linarith
    rw [← natCast_zsmul, heq, add_zsmul, one_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hLP,
      zsmul_zero, add_zero]
  have hres := noncanonical_velu_tateNormalForm_reduction v W_O hord C hC_bij (m • P)
    (by rw [hℓm]; exact h2P) (by rw [hℓm]; exact h3P)
  simpa only [hℓm] using hres

end PaperLib.GaloisRepresentation.ModularNewform.OrdinaryIsogenyReduction
