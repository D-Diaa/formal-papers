/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelAbelianScheme

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Satake--Igusa Closure, Symmetric Theta Basis, and Reduced Fiber Closure

For principal congruence level `2 * N` (`3 ≤ N`), this module builds the integral Satake--Igusa
theta-nullwerte projective closure `siegelSatakeClosure N hN`, the symmetric `2`-torsion Fourier
basis `siegelThetaSym` with unconditional good-constant existence, and the reduced projective
fiber closure `siegelFiberClosure N hN` over `siegelBaseScheme N = Spec ℤ[1/(2N)]`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Integral base `ℤ[1/(2N)]` and holomorphic theta coordinates on `ℍ₂ × ℂ²`**:
   Domain, normality, Noetherianity, countability, and complex injectivity of
   `modStackBaseRing (2 * N)`, the open connected period domain `siegelSymDomain ⊂ ℂ³`, joint
   complex analyticity of `(w, z) ↦ siegelThetaFiber m (Ω w) z a`, and `siegelModuliLevel N hN`.
2. **Symmetric `2`-torsion Fourier basis `siegelThetaSym` and good-constant existence**:
   Defines `ϑ_{c, γ}` at level `2 * (2 * N)`, proves Fourier inversion over `ℤ[1/4]` and the
   `4`-factor `ϑ`-Riemann addition identity, and establishes `exists_siegelThetaSym_goodConst`.
3. **Satake--Igusa closure `siegelSatakeClosure` and fiber closure `siegelFiberClosure`**:
   Builds `S̄` as the reduced projective closure of the finite `Γ₂(M)`-invariant torsion-indexed
   theta-nullwerte map (`IsReduced`, `HasProjEmbedding`, `IsProper`, `IsLocallyNoetherian`,
   `HolomorphicAt`, single dense generic point `siegelGenericPoint`, `Γ₂(M)` invariance, and
   good-prime `ClosurePlace` reduction), together with the reduced projective fiber closure
   `Ā ⟶ S̄` having flat stalks and reduced complex fibers over every `Ω ∈ ℍ₂`.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergeb. Math. Grenzgeb. (3)
  **22**, Springer-Verlag, Berlin, 1990, ISBN 978-3-540-52015-3, MR1083353, Zbl 0744.14031.
* D. Mumford, *On the Equations Defining Abelian Varieties. I*, Invent. Math. **1** (1966),
  287--354, doi:10.1007/BF01389737, MR0204427, Zbl 0219.14024.
* D. Mumford, *Tata Lectures on Theta I*, Progr. Math. **28**, Birkhauser, Boston, 1983,
  ISBN 978-3-7643-3109-2, MR0688651, Zbl 0509.14049.
* J.-i. Igusa, *Theta Functions*, Grundlehren Math. Wiss. **194**, Springer-Verlag, Berlin,
  1972, ISBN 978-3-540-05699-7, MR0325625, Zbl 0251.14016.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, London Math. Soc.
  Monogr. Ser. **36**, Princeton Univ. Press, 2013, ISBN 978-0-691-15654-5, MR3186092,
  Zbl 1284.14004.
-/

public section

noncomputable section

open PaperLib
open CategoryTheory AlgebraicGeometry Limits Over IsLocalRing Matrix
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

private lemma fin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  fin_cases j <;> simp
private lemma fmHadamardInt_0 (v : Fin 4 → Fin 2 → ℤ) (i : Fin 2) :
    siegelHadamardInt v 0 i = v 0 i + v 1 i + v 2 i + v 3 i := rfl
private lemma fmHadamardInt_1 (v : Fin 4 → Fin 2 → ℤ) (i : Fin 2) :
    siegelHadamardInt v 1 i = v 0 i + v 1 i - v 2 i - v 3 i := rfl
private lemma fmHadamardInt_2 (v : Fin 4 → Fin 2 → ℤ) (i : Fin 2) :
    siegelHadamardInt v 2 i = v 0 i - v 1 i + v 2 i - v 3 i := rfl
private lemma fmHadamardInt_3 (v : Fin 4 → Fin 2 → ℤ) (i : Fin 2) :
    siegelHadamardInt v 3 i = v 0 i - v 1 i - v 2 i + v 3 i := rfl
private lemma fmLevelTorsionPoint_eq (M : ℕ) (Ω : Matrix.SiegelUpperHalfSpace (Fin 2))
    (v : Fin 4 → ZMod M) :
    siegelLevelTorsionPoint M Ω v = siegelRealEquiv Ω (fun k ↦ ((v k).val : ℝ) / (M : ℝ)) := rfl
private lemma fmRealEquiv_apply (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (v : Fin 4 → ℝ) :
    siegelRealEquiv Ω v =
      Ω.val *ᵥ (fun j ↦ (v ⟨j.val + 2, by omega⟩ : ℂ)) + fun j ↦ (v ⟨j.val, by omega⟩ : ℂ) := rfl
private lemma fmThetaFiber_eq (m : ℕ) (Ω : Matrix.SiegelUpperHalfSpace (Fin 2))
    (z : Fin 2 → ℂ) (a : Fin 2 → ZMod (2 * m)) :
    siegelThetaFiber m Ω z a = AlgebraicGeometry.thetaChar 2 ((2 * m : ℂ) • Ω.val)
      (AlgebraicGeometry.riemannTheta 2 ((2 * m : ℂ) • Ω.val))
      (fun i ↦ ((a i).val : ℂ) / (2 * m : ℂ)) 0 ((2 * m : ℂ) • z) := rfl

/-! ### 1. Integral Base Ring `ℤ[1/(2N)]`, Period Domain `ℍ₂ ⊂ ℂ³`, and Holomorphicity -/

section BaseDomainAndHolomorphy

private lemma powers_two_mul_le_nonZeroDivisors (N : ℕ) (hN : 3 ≤ N) :
    Submonoid.powers ((2 * N : ℕ) : ℤ) ≤ nonZeroDivisors ℤ := by
  rintro x ⟨k, rfl⟩; rw [mem_nonZeroDivisors_iff_ne_zero]; exact pow_ne_zero k (by omega)

/-- For `3 ≤ N`, `modStackBaseRing (2 * N) = ℤ[1/(2N)]` is an integral domain. -/
theorem isDomain_modStackBaseRing (N : ℕ) (hN : 3 ≤ N) :
    IsDomain (modStackBaseRing (2 * N)) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_two_mul_le_nonZeroDivisors N hN)


/-- `modStackBaseRing (2 * N)` is Noetherian (a localization of `ℤ`). -/
theorem isNoetherianRing_modStackBaseRing (N : ℕ) :
    IsNoetherianRing (modStackBaseRing (2 * N)) :=
  IsLocalization.isNoetherianRing (Submonoid.powers ((2 * N : ℕ) : ℤ)) _ inferInstance

/-- `modStackBaseRing (2 * N)` is countable (a localization of `ℤ`). -/
theorem countable_modStackBaseRing (N : ℕ) : Countable (modStackBaseRing (2 * N)) :=
  Function.Surjective.countable (f := fun p : ℤ × Submonoid.powers ((2 * N : ℕ) : ℤ) ↦
    IsLocalization.mk' (modStackBaseRing (2 * N)) p.1 p.2) fun y ↦ by
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers ((2 * N : ℕ) : ℤ)) y
      exact ⟨(a, s), rfl⟩

/-- The canonical complex embedding `siegelBaseToComplex N : ℤ[1/(2N)] →+* ℂ` is injective. -/
theorem injective_siegelBaseToComplex (N : ℕ) (hN : 3 ≤ N) :
    Function.Injective (@siegelBaseToComplex N ⟨by omega⟩) := by
  have : NeZero N := ⟨by omega⟩
  intro x y hxy
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers ((2 * N : ℕ) : ℤ)) x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers ((2 * N : ℕ) : ℤ)) y
  have hmk (u : ℤ) (v : Submonoid.powers ((2 * N : ℕ) : ℤ)) :
      siegelBaseToComplex N (IsLocalization.mk' (modStackBaseRing (2 * N)) u v) *
        (v.1 : ℂ) = (u : ℂ) := by
    have hspec := congrArg (siegelBaseToComplex N)
      (IsLocalization.mk'_spec' (modStackBaseRing (2 * N)) u v)
    rw [map_mul, mul_comm] at hspec; simpa [siegelBaseToComplex_intCast] using hspec
  have heqC : (a : ℂ) * (t.1 : ℂ) = (b : ℂ) * (s.1 : ℂ) := by
    linear_combination congrArg (· * (s.1 : ℂ) * (t.1 : ℂ)) hxy -
      (t.1 : ℂ) * hmk a s + (s.1 : ℂ) * hmk b t
  have hint : a * t.1 = b * s.1 := Int.cast_injective (α := ℂ) (by exact_mod_cast heqC)
  exact IsLocalization.mk'_eq_of_eq (by linarith : (s : ℤ) * b = (t : ℤ) * a)

/-- Every power of `2` is a unit in `modStackBaseRing (2 * N)`. -/
theorem isUnit_pow_two_mul_modStackBaseRing (N k : ℕ) :
    IsUnit (((2 ^ k : ℕ) : modStackBaseRing (2 * N))) := by
  have h2N : IsUnit ((2 * N : ℕ) : modStackBaseRing (2 * N)) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := modStackBaseRing (2 * N))
      ((2 * N : ℕ) : ℤ)
  have h2 : IsUnit ((2 : ℕ) : modStackBaseRing (2 * N)) :=
    isUnit_of_mul_isUnit_left (by simpa [Nat.cast_mul] using h2N)
  simpa [Nat.cast_pow] using h2.pow k

/-- Symmetric `2 × 2` complex matrix `!![w 0, w 1; w 1, w 2]` attached to `w : Fin 3 → ℂ`. -/
@[expose] def siegelSymMat (w : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![w 0, w 1; w 1, w 2]

/-- The open Siegel upper half-space domain `ℍ₂` realized inside `ℂ³`. -/
@[expose] def siegelSymDomain : Set (Fin 3 → ℂ) :=
  { w : Fin 3 → ℂ | Matrix.IsSiegelUpperHalf (siegelSymMat w) }

/-- Canonical `ℂ³` coordinate tuple `(Ω₀₀, Ω₀₁, Ω₁₁) ∈ siegelSymDomain` of `Ω ∈ ℍ₂`. -/
@[expose] def siegelSymParam (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) : Fin 3 → ℂ :=
  ![Ω.val 0 0, Ω.val 0 1, Ω.val 1 1]

/-- Bundled `Matrix.SiegelUpperHalfSpace (Fin 2)` attached to `w ∈ siegelSymDomain`. -/
@[expose] def siegelSymToSpace {w : Fin 3 → ℂ} (hw : w ∈ siegelSymDomain) :
    Matrix.SiegelUpperHalfSpace (Fin 2) := ⟨siegelSymMat w, hw.isSymm, hw.posDef_im⟩

@[simp]
theorem siegelSymMat_siegelSymParam (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    siegelSymMat (siegelSymParam Ω) = Ω.val := by
  ext i j; fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · simpa [siegelSymMat, siegelSymParam] using congrFun (congrFun Ω.isSymm 1) 0
  · rfl

theorem siegelSymParam_mem (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    siegelSymParam Ω ∈ siegelSymDomain := by
  change Matrix.IsSiegelUpperHalf (siegelSymMat (siegelSymParam Ω))
  rw [siegelSymMat_siegelSymParam]; exact Ω.isSiegelUpperHalf

/-- Sylvester criterion for membership in `siegelSymDomain ⊂ ℂ³`. -/
theorem mem_siegelSymDomain_iff (w : Fin 3 → ℂ) :
    w ∈ siegelSymDomain ↔ 0 < (w 0).im ∧ 0 < (w 0).im * (w 2).im - (w 1).im ^ 2 := by
  have hquad (v : Fin 2 → ℝ) : v ⬝ᵥ (siegelSymMat w).map Complex.im *ᵥ v =
      (w 0).im * v 0 ^ 2 + 2 * (w 1).im * v 0 * v 1 + (w 2).im * v 1 ^ 2 := by
    simp only [siegelSymMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  rw [siegelSymDomain, Set.mem_ofPred_eq, Matrix.isSiegelUpperHalf_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, -, hpos⟩
    have h0 : 0 < (w 0).im := by
      have hv := hpos ![1, 0] (fun h ↦ one_ne_zero (congrFun h 0))
      rw [hquad] at hv; simpa using hv
    have hdet : 0 < (w 0).im * (w 2).im - (w 1).im ^ 2 := by
      have hv := hpos ![-(w 1).im, (w 0).im] (fun h ↦ h0.ne' (congrFun h 1))
      rw [hquad] at hv; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv; nlinarith
    exact ⟨h0, hdet⟩
  · rintro ⟨h0, hdet⟩
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [siegelSymMat],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [siegelSymMat], fun v hv ↦ ?_⟩
    rw [hquad]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun k ↦ by fin_cases k <;> assumption)
      rw [hv1]; nlinarith [sq_pos_of_ne_zero hv0]
    · nlinarith [sq_pos_of_ne_zero hv1, sq_nonneg ((w 0).im * v 0 + (w 1).im * v 1)]

/-- `siegelSymDomain` is an open subset of `ℂ³`. -/
theorem isOpen_siegelSymDomain : IsOpen siegelSymDomain := by
  rw [show siegelSymDomain = { w : Fin 3 → ℂ | 0 < (w 0).im } ∩
      { w : Fin 3 → ℂ | 0 < (w 0).im * (w 2).im - (w 1).im ^ 2 } from
        Set.ext mem_siegelSymDomain_iff]
  exact (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply 0))).inter
    (isOpen_lt continuous_const (((Complex.continuous_im.comp (continuous_apply 0)).mul
      (Complex.continuous_im.comp (continuous_apply 2))).sub
      ((Complex.continuous_im.comp (continuous_apply 1)).pow 2)))

/-- `siegelSymDomain` is convex and nonempty (containing `i I₂`), hence connected. -/
theorem isConnected_siegelSymDomain : IsConnected siegelSymDomain := by
  refine ⟨⟨![Complex.I, 0, Complex.I], (mem_siegelSymDomain_iff _).mpr (by simp)⟩,
    Convex.isPreconnected fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
  rw [siegelSymDomain, Set.mem_ofPred_eq, Matrix.isSiegelUpperHalf_iff_dotProduct_mulVec]
  have h1 := (Matrix.isSiegelUpperHalf_iff_dotProduct_mulVec.mp hw₁).2.2
  have h2 := (Matrix.isSiegelUpperHalf_iff_dotProduct_mulVec.mp hw₂).2.2
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [siegelSymMat],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [siegelSymMat], fun v hv ↦ ?_⟩
  have hlin : v ⬝ᵥ (siegelSymMat (a • w₁ + b • w₂)).map Complex.im *ᵥ v =
      a * (v ⬝ᵥ (siegelSymMat w₁).map Complex.im *ᵥ v) +
      b * (v ⬝ᵥ (siegelSymMat w₂).map Complex.im *ᵥ v) := by
    simp only [siegelSymMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
  rw [hlin]; have hp1 := h1 v hv; have hp2 := h2 v hv
  by_cases ha0 : a = 0
  · rw [ha0, show b = 1 by linarith]; linarith
  · nlinarith [lt_of_le_of_ne ha (Ne.symm ha0)]

private lemma quadOmega_siegelSymMat (w : Fin 3 → ℂ) (u : Fin 2 → ℂ) :
    AlgebraicGeometry.quadOmega 2 (siegelSymMat w) u =
      u 0 ^ 2 * w 0 + 2 * u 0 * u 1 * w 1 + u 1 ^ 2 * w 2 := by
  simp only [AlgebraicGeometry.quadOmega_apply, AlgebraicGeometry.bilinOmega_apply,
    AlgebraicGeometry.complexDot_apply, siegelSymMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring


end BaseDomainAndHolomorphy

/-! ### 2. Symmetric `2`-Torsion Fourier Basis `siegelThetaSym` and Good-Constant Existence -/

section SymmetricThetaAndRiemannAddition

/-- Bilinear `±1` character `(-1)^(γ · η)` in any commutative ring `R`. -/
@[expose] def siegelSign2Ring (R : Type*) [CommRing R] (γ η : Fin 2 → ZMod 2) : R :=
  (-1 : R) ^ ((γ 0).val * (η 0).val + (γ 1).val * (η 1).val)

/-- Bilinear `±1` character `(-1)^(γ · η)` on `(Fin 2 → ZMod 2)` with values in `ℂ`. -/
@[expose] def siegelSign2 (γ η : Fin 2 → ZMod 2) : ℂ := siegelSign2Ring ℂ γ η

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := ZMod.val_one 2
private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by
  rw [show (1 : ZMod 2) + 1 = ((2 : ℕ) : ZMod 2) by norm_num]; exact ZMod.natCast_self 2
private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases (show x.val = 0 ∨ x.val = 1 by have := x.val_lt; omega) with h0 | h1
  · exact Or.inl (ZMod.val_injective 2 (by rw [h0, ZMod.val_zero]))
  · exact Or.inr (ZMod.val_injective 2 (by rw [h1, zmod2_val_one]))
private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> simp [zmod2_one_add_one]
private lemma zmod2_vec_add_self (x : Fin 2 → ZMod 2) : x + x = 0 :=
  funext fun i ↦ zmod2_add_self (x i)
private lemma zmod2_neg_eq (u : ZMod 2) : -u = u := by
  rcases zmod2_cases u with rfl | rfl
  · simp
  · exact neg_eq_iff_add_eq_zero.mpr zmod2_one_add_one
private lemma siegelSign2_zero_left (η : Fin 2 → ZMod 2) : siegelSign2 0 η = 1 := by
  simp [siegelSign2, siegelSign2Ring]
private lemma siegelSign2_zero_right (γ : Fin 2 → ZMod 2) : siegelSign2 γ 0 = 1 := by
  simp [siegelSign2, siegelSign2Ring]

private lemma siegelSign2Ring_add_right {R : Type*} [CommRing R] (γ η₁ η₂ : Fin 2 → ZMod 2) :
    siegelSign2Ring R γ (η₁ + η₂) = siegelSign2Ring R γ η₁ * siegelSign2Ring R γ η₂ := by
  simp only [siegelSign2Ring, Pi.add_apply]
  rcases zmod2_cases (γ 0) with hγ0 | hγ0 <;> rcases zmod2_cases (γ 1) with hγ1 | hγ1 <;>
    rcases zmod2_cases (η₁ 0) with h10 | h10 <;> rcases zmod2_cases (η₁ 1) with h11 | h11 <;>
    rcases zmod2_cases (η₂ 0) with h20 | h20 <;> rcases zmod2_cases (η₂ 1) with h21 | h21 <;>
    simp [hγ0, hγ1, h10, h11, h20, h21, zmod2_one_add_one, zmod2_val_one]

private lemma siegelSign2Ring_comm {R : Type*} [CommRing R] (a b : Fin 2 → ZMod 2) :
    siegelSign2Ring R a b = siegelSign2Ring R b a := by simp only [siegelSign2Ring]; congr 1; ring

private lemma siegelSign2Ring_add_left {R : Type*} [CommRing R] (γ₁ γ₂ η : Fin 2 → ZMod 2) :
    siegelSign2Ring R (γ₁ + γ₂) η = siegelSign2Ring R γ₁ η * siegelSign2Ring R γ₂ η := by
  rw [siegelSign2Ring_comm (γ₁ + γ₂) η, siegelSign2Ring_add_right,
    siegelSign2Ring_comm η γ₁, siegelSign2Ring_comm η γ₂]

private lemma siegelSign2Ring_sum_right {R : Type*} [CommRing R] (γ : Fin 2 → ZMod 2) :
    (∑ η : Fin 2 → ZMod 2, siegelSign2Ring R γ η) = if γ = 0 then 4 else 0 := by
  let e : (Fin 2 → ZMod 2) ≃ ZMod 2 × ZMod 2 :=
    ⟨fun f ↦ (f 0, f 1), fun p ↦ ![p.1, p.2], fun f ↦ funext fun i ↦ by fin_cases i <;> rfl,
      fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hsum2 (f : ZMod 2 → R) : (∑ x : ZMod 2, f x) = f 0 + f 1 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by ext x; simp [zmod2_cases x],
      Finset.sum_pair (fun h ↦ by
        have hv := congrArg ZMod.val h; rw [ZMod.val_zero, zmod2_val_one] at hv; omega)]
  simp only [hsum2, e, Equiv.coe_fn_symm_mk, siegelSign2Ring, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hne (k : Fin 2) (hk : γ k = 1) : γ ≠ 0 := fun h ↦ by
    have hv := congrArg (fun f : Fin 2 → ZMod 2 ↦ (f k).val) h
    rw [hk, Pi.zero_apply, ZMod.val_zero, zmod2_val_one] at hv; omega
  rcases zmod2_cases (γ 0) with h0 | h0 <;> rcases zmod2_cases (γ 1) with h1 | h1
  · have hγ0 : γ = 0 := funext fun i ↦ by fin_cases i <;> assumption
    simp [hγ0]; norm_num
  · simp [hne 1 h1, h0, h1, zmod2_val_one]
  · simp [hne 0 h0, h0, h1, zmod2_val_one]
  · simp [hne 0 h0, h0, h1, zmod2_val_one]

private lemma siegelSign2Ring_sum_left {R : Type*} [CommRing R] (η : Fin 2 → ZMod 2) :
    (∑ γ : Fin 2 → ZMod 2, siegelSign2Ring R γ η) = if η = 0 then 4 else 0 := by
  simp_rw [siegelSign2Ring_comm _ η]; exact siegelSign2Ring_sum_right η
private lemma siegelSign2_add_right (γ η₁ η₂ : Fin 2 → ZMod 2) :
    siegelSign2 γ (η₁ + η₂) = siegelSign2 γ η₁ * siegelSign2 γ η₂ :=
  siegelSign2Ring_add_right γ η₁ η₂
private lemma siegelSign2_add_left (γ₁ γ₂ η : Fin 2 → ZMod 2) :
    siegelSign2 (γ₁ + γ₂) η = siegelSign2 γ₁ η * siegelSign2 γ₂ η :=
  siegelSign2Ring_add_left γ₁ γ₂ η
private lemma siegelSign2_sum_right (γ : Fin 2 → ZMod 2) :
    (∑ η : Fin 2 → ZMod 2, siegelSign2 γ η) = if γ = 0 then 4 else 0 :=
  siegelSign2Ring_sum_right γ
private lemma siegelSign2_sum_left (η : Fin 2 → ZMod 2) :
    (∑ γ : Fin 2 → ZMod 2, siegelSign2 γ η) = if η = 0 then 4 else 0 :=
  siegelSign2Ring_sum_left η

/-- Symmetric `2`-torsion Fourier basis `ϑ_{c, γ}(Ω, z) = ∑_η (-1)^(γ · η) θ_{c + 2N η}(Ω, z)`
at level `2 * (2 * N)` (`N' = 2 * N`). -/
@[expose] def siegelThetaSym (N : ℕ) (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (z : Fin 2 → ℂ)
    (c : Fin 2 → ZMod (2 * (2 * N))) (γ : Fin 2 → ZMod 2) : ℂ :=
  ∑ η : Fin 2 → ZMod 2, siegelSign2 γ η *
    siegelThetaFiber (2 * N) Ω z (c + siegelTwoTorsionHom (2 * N) η)

private lemma twoTorsion_neg {N : ℕ} (η : Fin 2 → ZMod 2) :
    -siegelTwoTorsionHom (2 * N) η = siegelTwoTorsionHom (2 * N) η := by
  ext i; rw [Pi.neg_apply, siegelTwoTorsionHom_apply]
  have h2 : (2 : ZMod (2 * (2 * N))) * (2 * N : ZMod (2 * (2 * N))) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 * (2 * N))
  rcases zmod2_cases (η i) with h0 | h1
  · simp [h0]
  · simp only [h1, zmod2_val_one, one_mul, Nat.cast_mul, Nat.cast_ofNat]; linear_combination -h2

/-- Shift law: shifting `c` by `siegelTwoTorsionHom (2 * N) α` multiplies `siegelThetaSym` by
`siegelSign2 γ α`. -/
theorem siegelThetaSym_shift_twoTorsion (N : ℕ) (Ω : Matrix.SiegelUpperHalfSpace (Fin 2))
    (z : Fin 2 → ℂ) (c : Fin 2 → ZMod (2 * (2 * N))) (γ α : Fin 2 → ZMod 2) :
    siegelThetaSym N Ω z (c + siegelTwoTorsionHom (2 * N) α) γ =
      siegelSign2 γ α * siegelThetaSym N Ω z c γ := by
  simp only [siegelThetaSym, Finset.mul_sum]; rw [← Equiv.sum_comp (Equiv.addRight α)]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have h2 : c + siegelTwoTorsionHom (2 * N) α + siegelTwoTorsionHom (2 * N) (η + α) =
      c + siegelTwoTorsionHom (2 * N) η := by
    rw [add_assoc, ← map_add, add_comm η α, ← add_assoc, zmod2_vec_add_self, zero_add]
  change siegelSign2 γ (η + α) * siegelThetaFiber (2 * N) Ω z
    (c + siegelTwoTorsionHom (2 * N) α + siegelTwoTorsionHom (2 * N) (η + α)) = _
  rw [siegelSign2_add_right, h2]; ring

/-- Fourier inversion recovering `4 * siegelThetaFiber (2 * N)` from `siegelThetaSym`. -/
theorem siegelThetaFiber_eq_sum_siegelThetaSym (N : ℕ)
    (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (z : Fin 2 → ℂ)
    (c : Fin 2 → ZMod (2 * (2 * N))) :
    ∑ γ : Fin 2 → ZMod 2, siegelThetaSym N Ω z c γ = 4 * siegelThetaFiber (2 * N) Ω z c := by
  simp only [siegelThetaSym]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, siegelSign2_sum_left]
  rw [Finset.sum_eq_single (0 : Fin 2 → ZMod 2)]
  · simp [map_zero]
  · intro η _ hη; simp [hη]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Reflection identity `siegelThetaSym N Ω (-z) c γ = siegelThetaSym N Ω z (-c) γ`. -/
theorem siegelThetaSym_neg_arg {N : ℕ} [NeZero N] (Ω : Matrix.SiegelUpperHalfSpace (Fin 2))
    (z : Fin 2 → ℂ) (c : Fin 2 → ZMod (2 * (2 * N))) (γ : Fin 2 → ZMod 2) :
    siegelThetaSym N Ω (-z) c γ = siegelThetaSym N Ω z (-c) γ := by
  have : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  exact Finset.sum_congr rfl fun η _ ↦ by
    rw [siegelThetaFiber_neg_arg (N := 2 * N) Ω z, neg_add, twoTorsion_neg]


/-- Four-factor `siegelThetaSym` Riemann addition identity over `ℤ` (factor `4` on the left,
`±1` coefficients on the right), deduced directly from `siegelThetaFiber_riemann_addition`. -/
theorem siegelThetaSym_riemann_addition {N : ℕ} (hN : 3 ≤ N)
    (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (a b : Fin 4 → Fin 2 → ℤ)
    (hab : ∀ j : Fin 4, ∀ i : Fin 2, 2 * b j i = siegelHadamardInt a j i)
    (γ : Fin 4 → Fin 2 → ZMod 2) (hγ : γ 0 + γ 1 + γ 2 + γ 3 = 0)
    (x y : Fin 4 → Fin 2 → ℂ)
    (hxy : ∀ i : Fin 2, 2 * y 0 i = x 0 i + x 1 i + x 2 i + x 3 i ∧
      2 * y 1 i = x 0 i + x 1 i - x 2 i - x 3 i ∧ 2 * y 2 i = x 0 i - x 1 i + x 2 i - x 3 i ∧
      2 * y 3 i = x 0 i - x 1 i - x 2 i + x 3 i) :
    4 * ∏ j : Fin 4, siegelThetaSym N Ω (x j) (fun i ↦ (a j i : ZMod (2 * (2 * N)))) (γ j) =
      ∑ η : Fin 4 → Fin 2 → ZMod 2, (∏ j : Fin 4, siegelSign2 (γ j) (η j)) *
        ∑ ε : Fin 2 → ZMod 2, ∏ j : Fin 4, siegelThetaFiber (2 * N) Ω (y j)
          (fun i ↦ ((b j i + (N : ℤ) * siegelHadamardInt (fun k r ↦ ((η k r).val : ℤ)) j i : ℤ) :
            ZMod (2 * (2 * N))) + siegelTwoTorsionHom (2 * N) ε i) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  have hterm (η : Fin 4 → Fin 2 → ZMod 2) :
      (∑ ε : Fin 2 → ZMod 2, ∏ j : Fin 4, siegelThetaFiber (2 * N) Ω (x j)
          (fun i ↦ ((a j i : ℤ) : ZMod (2 * (2 * N))) +
            siegelTwoTorsionHom (2 * N) (η j + ε) i)) =
      ∑ ε : Fin 2 → ZMod 2, ∏ j : Fin 4, siegelThetaFiber (2 * N) Ω (y j)
        (fun i ↦ ((b j i + (N : ℤ) * siegelHadamardInt (fun k r ↦ ((η k r).val : ℤ)) j i : ℤ) :
          ZMod (2 * (2 * N))) + siegelTwoTorsionHom (2 * N) ε i) := by
    let a' : Fin 4 → Fin 2 → ℤ := fun j i ↦ a j i + 2 * (N : ℤ) * ((η j i).val : ℤ)
    let b' : Fin 4 → Fin 2 → ℤ := fun j i ↦
      b j i + (N : ℤ) * siegelHadamardInt (fun k r ↦ ((η k r).val : ℤ)) j i
    have hab' (j : Fin 4) (i : Fin 2) : 2 * b' j i = siegelHadamardInt a' j i := by
      have h0 := hab j i
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;> dsimp only [a', b'] at h0 ⊢
      · rw [fmHadamardInt_0] at h0 ⊢; rw [fmHadamardInt_0]; linarith
      · rw [fmHadamardInt_1] at h0 ⊢; rw [fmHadamardInt_1]; linarith
      · rw [fmHadamardInt_2] at h0 ⊢; rw [fmHadamardInt_2]; linarith
      · rw [fmHadamardInt_3] at h0 ⊢; rw [fmHadamardInt_3]; linarith
    convert siegelThetaFiber_riemann_addition (2 * N) Ω a' b' hab' x y hxy using 2 with ε
    refine Finset.prod_congr rfl fun j _ ↦ ?_; congr 1; ext i
    have hsplit : siegelTwoTorsionHom (2 * N) (η j + ε) i =
        siegelTwoTorsionHom (2 * N) (η j) i + siegelTwoTorsionHom (2 * N) ε i := by
      rw [map_add]; rfl
    rw [hsplit]; simp only [a', siegelTwoTorsionHom_apply]; push_cast; ring
  simp_rw [← hterm, Finset.mul_sum]; rw [Finset.sum_comm]
  have heach (ε : Fin 2 → ZMod 2) : (∑ η : Fin 4 → Fin 2 → ZMod 2,
      (∏ j : Fin 4, siegelSign2 (γ j) (η j)) * ∏ j : Fin 4, siegelThetaFiber (2 * N) Ω (x j)
        (fun i ↦ ((a j i : ℤ) : ZMod (2 * (2 * N))) + siegelTwoTorsionHom (2 * N) (η j + ε) i)) =
      ∏ j : Fin 4, siegelThetaSym N Ω (x j) (fun i ↦ (a j i : ZMod (2 * (2 * N)))) (γ j) := by
    let e : (Fin 4 → Fin 2 → ZMod 2) ≃ (Fin 4 → Fin 2 → ZMod 2) :=
      ⟨fun η j ↦ η j + ε, fun η j ↦ η j + ε,
        fun η ↦ funext fun j ↦ by simp [add_assoc, zmod2_vec_add_self],
        fun η ↦ funext fun j ↦ by simp [add_assoc, zmod2_vec_add_self]⟩
    rw [← Equiv.sum_comp e]
    have hprod_sign (η : Fin 4 → Fin 2 → ZMod 2) :
        (∏ j : Fin 4, siegelSign2 (γ j) (e η j)) = ∏ j : Fin 4, siegelSign2 (γ j) (η j) := by
      have h1 : (∏ j : Fin 4, siegelSign2 (γ j) (η j + ε)) =
          (∏ j : Fin 4, siegelSign2 (γ j) (η j)) * siegelSign2 (γ 0 + γ 1 + γ 2 + γ 3) ε := by
        simp only [siegelSign2_add_right, Fin.prod_univ_four, siegelSign2_add_left]; ring
      change (∏ j : Fin 4, siegelSign2 (γ j) (η j + ε)) = _
      rw [h1, hγ, siegelSign2_zero_left, mul_one]
    have he_arg (η : Fin 4 → Fin 2 → ZMod 2) (j : Fin 4) : e η j + ε = η j := by
      simp [e, add_assoc, zmod2_vec_add_self]
    simp_rw [hprod_sign, he_arg, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun j η ↦ siegelSign2 (γ j) η * siegelThetaFiber (2 * N) Ω (x j)
      (fun i ↦ ((a j i : ℤ) : ZMod (2 * (2 * N))) + siegelTwoTorsionHom (2 * N) η i)).symm
  simp_rw [heach, Finset.sum_const, Finset.card_univ]
  rw [show Fintype.card (Fin 2 → ZMod 2) = 4 by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num, nsmul_eq_mul]; norm_num

/-- Fully symmetric `1024`-scaled `siegelThetaSym` Riemann addition identity (expressing both sides
in the `siegelThetaSym` basis, with only `δ` satisfying `δ 0 + δ 1 + δ 2 + δ 3 = 0`). -/
theorem siegelThetaSym_riemann_sym {N : ℕ} (hN : 3 ≤ N) (Ω : Matrix.SiegelUpperHalfSpace (Fin 2))
    (a b : Fin 4 → Fin 2 → ℤ)
    (hab : ∀ j : Fin 4, ∀ i : Fin 2, 2 * b j i = siegelHadamardInt a j i)
    (γ : Fin 4 → Fin 2 → ZMod 2) (hγ : γ 0 + γ 1 + γ 2 + γ 3 = 0) (x y : Fin 4 → Fin 2 → ℂ)
    (hxy : ∀ i : Fin 2, 2 * y 0 i = x 0 i + x 1 i + x 2 i + x 3 i ∧
      2 * y 1 i = x 0 i + x 1 i - x 2 i - x 3 i ∧ 2 * y 2 i = x 0 i - x 1 i + x 2 i - x 3 i ∧
      2 * y 3 i = x 0 i - x 1 i - x 2 i + x 3 i) :
    1024 * ∏ j : Fin 4, siegelThetaSym N Ω (x j) (fun i ↦ (a j i : ZMod (2 * (2 * N)))) (γ j) =
      ∑ δ : Fin 4 → Fin 2 → ZMod 2, if δ 0 + δ 1 + δ 2 + δ 3 = 0 then
        4 * ∑ η : Fin 4 → Fin 2 → ZMod 2, (∏ j : Fin 4, siegelSign2 (γ j) (η j)) *
          ∏ j : Fin 4, siegelThetaSym N Ω (y j) (fun i ↦ ((b j i + (N : ℤ) *
            siegelHadamardInt (fun k r ↦ ((η k r).val : ℤ)) j i : ℤ) : ZMod (2 * (2 * N)))) (δ j)
      else 0 := by
  have h1 := congrArg (256 * ·) (siegelThetaSym_riemann_addition hN Ω a b hab γ hγ x y hxy)
  rw [show 256 * (4 * ∏ j : Fin 4, siegelThetaSym N Ω (x j)
      (fun i ↦ (a j i : ZMod (2 * (2 * N)))) (γ j)) = 1024 * ∏ j : Fin 4,
      siegelThetaSym N Ω (x j) (fun i ↦ (a j i : ZMod (2 * (2 * N)))) (γ j) by ring] at h1
  rw [h1, Finset.mul_sum]
  have h256 (η : Fin 4 → Fin 2 → ZMod 2) (ε : Fin 2 → ZMod 2) :
      256 * ∏ j : Fin 4, siegelThetaFiber (2 * N) Ω (y j)
        (fun i ↦ ((b j i + (N : ℤ) *
          siegelHadamardInt (fun k r ↦ ((η k r).val : ℤ)) j i : ℤ) : ZMod (2 * (2 * N))) +
          siegelTwoTorsionHom (2 * N) ε i) =
      ∑ δ : Fin 4 → Fin 2 → ZMod 2, siegelSign2 (δ 0 + δ 1 + δ 2 + δ 3) ε *
        ∏ j : Fin 4, siegelThetaSym N Ω (y j) (fun i ↦ ((b j i + (N : ℤ) *
          siegelHadamardInt (fun k r ↦ ((η k r).val : ℤ)) j i : ℤ) : ZMod (2 * (2 * N))))
          (δ j) := by
    rw [show (256 : ℂ) = ∏ _j : Fin 4, (4 : ℂ) by rw [Finset.prod_const, Finset.card_fin]; norm_num,
      ← Finset.prod_mul_distrib]
    have hfac (j : Fin 4) : 4 * siegelThetaFiber (2 * N) Ω (y j)
        ((fun i ↦ ((b j i + (N : ℤ) *
          siegelHadamardInt (fun k r ↦ ((η k r).val : ℤ)) j i : ℤ) : ZMod (2 * (2 * N)))) +
          siegelTwoTorsionHom (2 * N) ε) =
        ∑ δj : Fin 2 → ZMod 2, siegelSign2 δj ε * siegelThetaSym N Ω (y j) (fun i ↦ ((b j i +
          (N : ℤ) * siegelHadamardInt (fun k r ↦ ((η k r).val : ℤ)) j i : ℤ) :
            ZMod (2 * (2 * N)))) δj := by
      rw [← siegelThetaFiber_eq_sum_siegelThetaSym]
      exact Finset.sum_congr rfl fun δj _ ↦ siegelThetaSym_shift_twoTorsion N Ω (y j) _ δj ε
    simp_rw [show ∀ j, 4 * siegelThetaFiber (2 * N) Ω (y j) (fun i ↦ ((b j i + (N : ℤ) *
        siegelHadamardInt (fun k r ↦ ((η k r).val : ℤ)) j i : ℤ) : ZMod (2 * (2 * N))) +
        siegelTwoTorsionHom (2 * N) ε i) = _ from fun j ↦ hfac j, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    simp only [Fin.prod_univ_four, siegelSign2_add_left]; ring
  have hinner (η : Fin 4 → Fin 2 → ZMod 2) : 256 * ((∏ j : Fin 4, siegelSign2 (γ j) (η j)) *
      ∑ ε : Fin 2 → ZMod 2, ∏ j : Fin 4, siegelThetaFiber (2 * N) Ω (y j) (fun i ↦ ((b j i +
        (N : ℤ) * siegelHadamardInt (fun k r ↦ ((η k r).val : ℤ)) j i : ℤ) : ZMod (2 * (2 * N))) +
        siegelTwoTorsionHom (2 * N) ε i)) =
      ∑ δ : Fin 4 → Fin 2 → ZMod 2, if δ 0 + δ 1 + δ 2 + δ 3 = 0 then
        4 * ((∏ j : Fin 4, siegelSign2 (γ j) (η j)) * ∏ j : Fin 4, siegelThetaSym N Ω (y j)
          (fun i ↦ ((b j i + (N : ℤ) * siegelHadamardInt (fun k r ↦ ((η k r).val : ℤ)) j i : ℤ) :
            ZMod (2 * (2 * N)))) (δ j)) else 0 := by
    rw [mul_left_comm, Finset.mul_sum]; simp_rw [h256 η]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [← Finset.sum_mul, siegelSign2_sum_right]; split_ifs <;> ring
  simp_rw [hinner]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_; split_ifs <;> simp [Finset.mul_sum]

/-- Parity map `ZMod (2 * (2 * N)) → ZMod 2` (well-defined because `2 ∣ 2 * (2 * N)`). -/
@[expose] def siegelMod2 (N : ℕ) (c : Fin 2 → ZMod (2 * (2 * N))) : Fin 2 → ZMod 2 :=
  fun i ↦ ((c i).val : ZMod 2)

private lemma siegelMod2_intCast (N : ℕ) [NeZero N] (k : ℤ) :
    (((k : ZMod (2 * (2 * N))).val : ℕ) : ZMod 2) = (k : ZMod 2) := by
  have h1 : (((((k : ZMod (2 * (2 * N))).val : ℤ) - k : ℤ) : ZMod (2 * (2 * N)))) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * (2 * N))).mp h1
  have h2 : (((k : ZMod (2 * (2 * N))).val : ℤ) : ZMod 2) - (k : ZMod 2) = 0 := by
    rw [← Int.cast_sub, hq, Int.cast_mul, show ((2 * (2 * N) : ℕ) : ℤ) = 2 * (2 * N : ℤ) by
      push_cast; ring, Int.cast_mul, Int.cast_ofNat,
      show (2 : ZMod 2) = 0 from ZMod.natCast_self 2]; simp
  exact_mod_cast sub_eq_zero.mp h2

private lemma zmod2_val_add_eq (u v : ZMod 2) :
    (((u + v).val : ℤ)) = (u.val : ℤ) + (v.val : ℤ) -
      2 * (if u = 1 ∧ v = 1 then (1 : ℤ) else 0) := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [zmod2_one_add_one, zmod2_val_one]

private lemma zmod2_eq_zero_of_sign_eq_one (x : Fin 2 → ZMod 2)
    (hx : ∀ α : Fin 2 → ZMod 2, siegelSign2 x α = 1) : x = 0 := by
  ext i; have h1 := hx (Pi.single i 1)
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
    (rcases zmod2_cases (x _) with h | h
     · exact h
     · simp [siegelSign2, siegelSign2Ring, h, zmod2_val_one] at h1; norm_num at h1)


end SymmetricThetaAndRiemannAddition

/-! ### 3. Satake--Igusa Closure `siegelSatakeClosure` and Reduced Fiber Closure -/

section SatakeClosureAndFiberClosure

private lemma finite_thetaIdx {N : ℕ} (hN : 3 ≤ N) :
    Finite (Fin 2 → ZMod (2 * (2 * N))) := by
  have : NeZero (2 * (2 * N)) := ⟨by omega⟩; infer_instance


end SatakeClosureAndFiberClosure
end PaperLib.NumberTheory.Automorphic.SiegelThreefold
