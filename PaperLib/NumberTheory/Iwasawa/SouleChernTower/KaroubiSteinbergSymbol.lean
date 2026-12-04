/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChern.GaloisDeltaDescent

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Karoubi–Villamayor Polynomial Whitehead Paths and Simplicial Steinberg Symbols

Following M. Karoubi and O. Villamayor (*Math. Z.* **121** (1971), 248–258, §5), J. Milnor
(*Introduction to Algebraic K-Theory*, Annals of Mathematics Studies **72**, Princeton Univ. Press,
1971, §§8–9), and C. Soulé (*Invent. Math.* **55** (1979), 251–295, §2.2), this module constructs
under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems) explicit
polynomial Whitehead coroot paths in `GL (Fin 3) (MvPolynomial (Fin 1) R)` and their commutator
Moore-loop Steinberg symbol classes in `AlgebraicK R 2`:

## Main definitions

- `elemUnit3`: elementary transvection `1 + Matrix.single i j a` in `GL (Fin 3) A` for `i ≠ j`.
- `corootDiag01`, `corootDiag02`: diagonal coroot matrices `diag(u, u⁻¹, 1)` and `diag(v, 1, v⁻¹)`
  in `GL (Fin 3) A`.
- `whiteheadMonomial01`, `whiteheadMonomial02`, `whiteheadCoroot01`, `whiteheadCoroot02`:
  one-parameter Whitehead monomial and normalized coroot paths connecting `1` at `t = 0` to
  `corootDiag01 A u` and `corootDiag02 A v` at `t = 1`.
- `steinbergLoopGL`, `steinbergMooreCycle`, `kvSteinbergSymbol`, `kvSteinbergSymbolSwap`:
  Karoubi–Villamayor Steinberg symbol `{u, v} ∈ AlgebraicK R 2` attached to any pair of units
  `u, v : Rˣ`, together with its transposed-coroot partner.
- `awayPrimeUnit`, `awayPrimeSteinbergSymbol`: canonical `r`-unit and `r`-uniformizer Steinberg
  symbol in `AlgebraicK (AwayPrimeInt F₀ r) 2`.

## Main results

- `whiteheadCoroot01_eval_one`, `whiteheadCoroot02_eval_one`, `commute_corootDiag01_corootDiag02`:
  endpoint evaluation of the Whitehead coroot paths at `t = 1` and commutativity of the resulting
  diagonal coroots.
- `steinbergCycleElem_mem_mooreCycles`, `det_steinbergLoopGL`: vanishing of both simplicial faces
  `d_0` and `d_1` on the polynomial commutator loop in `(deltaGroup R).obj 1` and determinant-one
  factorization in `GL (Fin 3) (MvPolynomial (Fin 1) R)`.
- `kvSteinbergSymbol_one_left`, `kvSteinbergSymbol_one_right`, `kvSteinbergSymbolSwap_eq_neg`:
  left and right identity vanishing and commutator-inversion negation of `kvSteinbergSymbol`.
- `algebraicKMap_kvSteinbergSymbol`, `algebraicKEquiv_kvSteinbergSymbol`: covariant functoriality
  of `kvSteinbergSymbol` along arbitrary ring homomorphisms and equivalences.
- `awayPrimeSteinbergSymbol_mem_galoisKFixed`, `ground_karoubi_steinberg_symbol`:
  `G_{F_0, S_r}`-invariance of `S_r`-integer Steinberg symbols over `AwayPrimeInt F₀ r` and
  concrete arithmetic verification over `ℚ` at `r = 5`.

## References

- M. Karoubi and O. Villamayor, *K-théorie algébrique et K-théorie topologique. I*, Math. Z.
  **121** (1971), 248–258.
- J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies **72**, Princeton
  University Press, 1971.
- C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent.
  Math. **55** (1979), 251–295.
-/

public noncomputable section

open PaperLib.NumberTheory.Iwasawa Matrix NumberField
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open PaperLib.NumberTheory.Iwasawa.SouleChern.KaroubiMooreChern
open PaperLib.NumberTheory.Iwasawa.SouleChern.GaloisDeltaDescent
open scoped BigOperators NumberField

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.KaroubiSteinbergSymbol

universe u

/-! ### 1. Elementary `3 × 3` Transvections and Commuting Diagonal Coroots -/

/-- Elementary `3 × 3` transvection `1 + Matrix.single i j a` in `GL (Fin 3) A` for distinct
indices `i ≠ j` (`\label{def:sct-kss-carriers}`). -/
@[expose] def elemUnit3 (A : Type u) [CommRing A] (i j : Fin 3) (hij : i ≠ j) (a : A) :
    GL (Fin 3) A where
  val := 1 + Matrix.single i j a
  inv := 1 + Matrix.single i j (-a)
  val_inv := by
    simp [add_mul, mul_add, hij.symm, add_assoc, ← Matrix.single_add]
  inv_val := by
    simp [add_mul, mul_add, hij.symm, add_assoc, ← Matrix.single_add]

/-- At parameter `0`, `elemUnit3 A i j hij 0 = 1` (`\label{thm:sct-kss-results}`). -/
@[simp]
theorem elemUnit3_zero (A : Type u) [CommRing A] (i j : Fin 3) (hij : i ≠ j) :
    elemUnit3 A i j hij 0 = 1 := by
  apply Units.ext
  change (1 : Matrix (Fin 3) (Fin 3) A) + Matrix.single i j 0 = 1
  rw [Matrix.single_zero, add_zero]

/-- Entrywise functoriality of `elemUnit3` along a ring homomorphism `φ : A →+* B`
(`\label{thm:sct-kss-results}`). -/
theorem map_elemUnit3 {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (i j : Fin 3) (hij : i ≠ j) (a : A) :
    Units.map (φ.mapMatrix (m := Fin 3)).toMonoidHom (elemUnit3 A i j hij a) =
      elemUnit3 B i j hij (φ a) := by
  apply Units.ext
  ext p q
  change φ ((1 : Matrix (Fin 3) (Fin 3) A) p q + Matrix.single i j a p q) =
    (1 : Matrix (Fin 3) (Fin 3) B) p q + Matrix.single i j (φ a) p q
  rw [map_add]
  congr 1
  · by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.one_apply_eq, map_one]
    · simp only [Matrix.one_apply_ne hpq, map_zero]
  · by_cases hp : p = i ∧ q = j
    · rcases hp with ⟨rfl, rfl⟩
      simp only [Matrix.single_apply_same]
    · have hne : ¬ (i = p ∧ j = q) := fun h ↦ hp ⟨h.1.symm, h.2.symm⟩
      simp only [Matrix.single_apply, hne, ite_false, map_zero]

/-- First simple-coroot diagonal matrix `diag(u, u⁻¹, 1)` in `GL (Fin 3) A`
(`\label{def:sct-kss-carriers}`). -/
@[expose] def corootDiag01 (A : Type u) [CommRing A] (u : Aˣ) : GL (Fin 3) A where
  val := Matrix.diagonal ![(u : A), (↑u⁻¹ : A), 1]
  inv := Matrix.diagonal ![(↑u⁻¹ : A), (u : A), 1]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    refine Matrix.diagonal_eq_one.mpr (funext fun k ↦ ?_)
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · exact u.mul_inv
    · exact u.inv_mul
    · exact mul_one 1
    · omega
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    refine Matrix.diagonal_eq_one.mpr (funext fun k ↦ ?_)
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · exact u.inv_mul
    · exact u.mul_inv
    · exact mul_one 1
    · omega

/-- Second coroot diagonal matrix `diag(v, 1, v⁻¹)` in `GL (Fin 3) A`
(`\label{def:sct-kss-carriers}`). -/
@[expose] def corootDiag02 (A : Type u) [CommRing A] (v : Aˣ) : GL (Fin 3) A where
  val := Matrix.diagonal ![(v : A), 1, (↑v⁻¹ : A)]
  inv := Matrix.diagonal ![(↑v⁻¹ : A), 1, (v : A)]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    refine Matrix.diagonal_eq_one.mpr (funext fun k ↦ ?_)
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · exact v.mul_inv
    · exact mul_one 1
    · exact v.inv_mul
    · omega
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    refine Matrix.diagonal_eq_one.mpr (funext fun k ↦ ?_)
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · exact v.inv_mul
    · exact mul_one 1
    · exact v.mul_inv
    · omega

/-- Commutativity of `corootDiag01 A u` and `corootDiag02 A v` over any commutative ring `A`
(`\label{thm:sct-kss-results}`). -/
theorem commute_corootDiag01_corootDiag02 (A : Type u) [CommRing A] (u v : Aˣ) :
    Commute (corootDiag01 A u) (corootDiag02 A v) := by
  change corootDiag01 A u * corootDiag02 A v = corootDiag02 A v * corootDiag01 A u
  apply Units.ext
  change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext k
  exact mul_comm _ _

/-! ### 2. Whitehead Polynomial Monomial and Coroot Paths -/

/-- Whitehead monomial path `e_{01}(u t) e_{10}(-u⁻¹ t) e_{01}(u t)` in `GL (Fin 3) A`
(`\label{def:sct-kss-carriers}`). -/
@[expose] def whiteheadMonomial01 (A : Type u) [CommRing A] (u : Aˣ) (t : A) : GL (Fin 3) A :=
  let h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by omega)
  elemUnit3 A 0 1 h01 ((u : A) * t) *
    elemUnit3 A 1 0 h01.symm (-(↑u⁻¹ : A) * t) *
    elemUnit3 A 0 1 h01 ((u : A) * t)

/-- Whitehead monomial path `e_{02}(v t) e_{20}(-v⁻¹ t) e_{02}(v t)` in `GL (Fin 3) A`
(`\label{def:sct-kss-carriers}`). -/
@[expose] def whiteheadMonomial02 (A : Type u) [CommRing A] (v : Aˣ) (t : A) : GL (Fin 3) A :=
  let h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by omega)
  elemUnit3 A 0 2 h02 ((v : A) * t) *
    elemUnit3 A 2 0 h02.symm (-(↑v⁻¹ : A) * t) *
    elemUnit3 A 0 2 h02 ((v : A) * t)

/-- Normalized Whitehead coroot path `W_{01}(u, t) W_{01}(1, t)⁻¹` in `GL (Fin 3) A`
(`\label{def:sct-kss-carriers}`). -/
@[expose] def whiteheadCoroot01 (A : Type u) [CommRing A] (u : Aˣ) (t : A) : GL (Fin 3) A :=
  whiteheadMonomial01 A u t * (whiteheadMonomial01 A 1 t)⁻¹

/-- Normalized Whitehead coroot path `W_{02}(v, t) W_{02}(1, t)⁻¹` in `GL (Fin 3) A`
(`\label{def:sct-kss-carriers}`). -/
@[expose] def whiteheadCoroot02 (A : Type u) [CommRing A] (v : Aˣ) (t : A) : GL (Fin 3) A :=
  whiteheadMonomial02 A v t * (whiteheadMonomial02 A 1 t)⁻¹

/-- Vanishing `whiteheadCoroot01 A 1 t = 1` at the trivial unit
(`\label{thm:sct-kss-results}`). -/
@[simp]
theorem whiteheadCoroot01_one_unit (A : Type u) [CommRing A] (t : A) :
    whiteheadCoroot01 A 1 t = 1 :=
  mul_inv_cancel (whiteheadMonomial01 A 1 t)

/-- Vanishing `whiteheadCoroot02 A 1 t = 1` at the trivial unit
(`\label{thm:sct-kss-results}`). -/
@[simp]
theorem whiteheadCoroot02_one_unit (A : Type u) [CommRing A] (t : A) :
    whiteheadCoroot02 A 1 t = 1 :=
  mul_inv_cancel (whiteheadMonomial02 A 1 t)

/-- Basepoint evaluation `whiteheadCoroot01 A u 0 = 1` at `t = 0`
(`\label{thm:sct-kss-results}`). -/
@[simp]
theorem whiteheadCoroot01_eval_zero (A : Type u) [CommRing A] (u : Aˣ) :
    whiteheadCoroot01 A u 0 = 1 := by
  unfold whiteheadCoroot01 whiteheadMonomial01
  simp only [mul_zero, elemUnit3_zero, mul_one, inv_one]

/-- Basepoint evaluation `whiteheadCoroot02 A v 0 = 1` at `t = 0`
(`\label{thm:sct-kss-results}`). -/
@[simp]
theorem whiteheadCoroot02_eval_zero (A : Type u) [CommRing A] (v : Aˣ) :
    whiteheadCoroot02 A v 0 = 1 := by
  unfold whiteheadCoroot02 whiteheadMonomial02
  simp only [mul_zero, elemUnit3_zero, mul_one, inv_one]

/-- Functoriality of `whiteheadCoroot01` under a ring homomorphism `φ : A →+* B`
(`\label{thm:sct-kss-results}`). -/
theorem map_whiteheadCoroot01 {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (u : Aˣ) (t : A) :
    Units.map (φ.mapMatrix (m := Fin 3)).toMonoidHom (whiteheadCoroot01 A u t) =
      whiteheadCoroot01 B (Units.map φ.toMonoidHom u) (φ t) := by
  unfold whiteheadCoroot01 whiteheadMonomial01
  simp only [map_mul, map_inv, map_elemUnit3, map_neg]
  simp

/-- Functoriality of `whiteheadCoroot02` under a ring homomorphism `φ : A →+* B`
(`\label{thm:sct-kss-results}`). -/
theorem map_whiteheadCoroot02 {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (v : Aˣ) (t : A) :
    Units.map (φ.mapMatrix (m := Fin 3)).toMonoidHom (whiteheadCoroot02 A v t) =
      whiteheadCoroot02 B (Units.map φ.toMonoidHom v) (φ t) := by
  unfold whiteheadCoroot02 whiteheadMonomial02
  simp only [map_mul, map_inv, map_elemUnit3, map_neg]
  simp

/-- Endpoint Whitehead identity `whiteheadCoroot01 A u 1 = corootDiag01 A u` at `t = 1`
(`\label{thm:sct-kss-results}`). -/
theorem whiteheadCoroot01_eval_one (A : Type u) [CommRing A] (u : Aˣ) :
    whiteheadCoroot01 A u 1 = corootDiag01 A u := by
  unfold whiteheadCoroot01
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  have hmul : (u : A) * (↑u⁻¹ : A) = 1 := u.mul_inv
  have hinv : (↑u⁻¹ : A) * (u : A) = 1 := u.inv_mul
  ext i j
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · rcases j with ⟨_ | _ | _ | j, hj⟩
    · simp [whiteheadMonomial01, corootDiag01, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply, hmul]
    · simp [whiteheadMonomial01, corootDiag01, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply, hmul]
    · simp [whiteheadMonomial01, corootDiag01, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply]
    · omega
  · rcases j with ⟨_ | _ | _ | j, hj⟩
    · simp [whiteheadMonomial01, corootDiag01, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply]
    · simp [whiteheadMonomial01, corootDiag01, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply, hinv]
    · simp [whiteheadMonomial01, corootDiag01, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply]
    · omega
  · rcases j with ⟨_ | _ | _ | j, hj⟩
    · simp [whiteheadMonomial01, corootDiag01, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply]
    · simp [whiteheadMonomial01, corootDiag01, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply]
    · simp [whiteheadMonomial01, corootDiag01, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply]
    · omega
  · omega

/-- Endpoint Whitehead identity `whiteheadCoroot02 A v 1 = corootDiag02 A v` at `t = 1`
(`\label{thm:sct-kss-results}`). -/
theorem whiteheadCoroot02_eval_one (A : Type u) [CommRing A] (v : Aˣ) :
    whiteheadCoroot02 A v 1 = corootDiag02 A v := by
  unfold whiteheadCoroot02
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  have hmul : (v : A) * (↑v⁻¹ : A) = 1 := v.mul_inv
  have hinv : (↑v⁻¹ : A) * (v : A) = 1 := v.inv_mul
  ext i j
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · rcases j with ⟨_ | _ | _ | j, hj⟩
    · simp [whiteheadMonomial02, corootDiag02, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply, hmul]
    · simp [whiteheadMonomial02, corootDiag02, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply]
    · simp [whiteheadMonomial02, corootDiag02, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply, hmul]
    · omega
  · rcases j with ⟨_ | _ | _ | j, hj⟩
    · simp [whiteheadMonomial02, corootDiag02, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply]
    · simp [whiteheadMonomial02, corootDiag02, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply]
    · simp [whiteheadMonomial02, corootDiag02, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply]
    · omega
  · rcases j with ⟨_ | _ | _ | j, hj⟩
    · simp [whiteheadMonomial02, corootDiag02, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply]
    · simp [whiteheadMonomial02, corootDiag02, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply]
    · simp [whiteheadMonomial02, corootDiag02, elemUnit3, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.diagonal_apply, hinv]
    · omega
  · omega

/-! ### 3. Polynomial Commutator Loops and Karoubi–Villamayor Steinberg Symbols -/

private theorem baryHom_coface_zero_X (R : Type u) [CommRing R] :
    baryHom R (cofaceOrder 0 0) (MvPolynomial.X 0) = 1 := by
  rw [baryHom_gen]
  have hval : ((cofaceOrder 0 0) 0).val = 1 := by
    change ((0 : Fin 2).succAbove 0).val = 1
    rw [succAbove_val]
    simp
  simp [hval]

private theorem baryHom_coface_one_X (R : Type u) [CommRing R] :
    baryHom R (cofaceOrder 0 1) (MvPolynomial.X 0) = 0 := by
  rw [baryHom_gen]
  have hval : ((cofaceOrder 0 1) 0).val = 0 := by
    change ((1 : Fin 2).succAbove 0).val = 0
    rw [succAbove_val]
    simp
  simp [hval]

/-- Polynomial `GL_3(R[X_0])` commutator `[H_{01}(u, X_0), H_{02}(v, X_0)]` representing the
Karoubi–Villamayor Steinberg symbol `{u, v}` (`\label{def:sct-kss-carriers}`). -/
@[expose] def steinbergLoopGL (R : Type u) [CommRing R] (u v : Rˣ) :
    GL (Fin 3) (MvPolynomial (Fin 1) R) :=
  let uP : (MvPolynomial (Fin 1) R)ˣ := Units.map MvPolynomial.C.toMonoidHom u
  let vP : (MvPolynomial (Fin 1) R)ˣ := Units.map MvPolynomial.C.toMonoidHom v
  let h1 := whiteheadCoroot01 (MvPolynomial (Fin 1) R) uP (MvPolynomial.X 0)
  let h2 := whiteheadCoroot02 (MvPolynomial (Fin 1) R) vP (MvPolynomial.X 0)
  h1 * h2 * h1⁻¹ * h2⁻¹

/-- Transposed-coroot polynomial commutator `[H_{02}(u, X_0), H_{01}(v, X_0)]` in `GL_3(R[X_0])`
(`\label{def:sct-kss-carriers}`). -/
@[expose] def steinbergLoopGLSwap (R : Type u) [CommRing R] (u v : Rˣ) :
    GL (Fin 3) (MvPolynomial (Fin 1) R) :=
  let uP : (MvPolynomial (Fin 1) R)ˣ := Units.map MvPolynomial.C.toMonoidHom u
  let vP : (MvPolynomial (Fin 1) R)ˣ := Units.map MvPolynomial.C.toMonoidHom v
  let h2 := whiteheadCoroot02 (MvPolynomial (Fin 1) R) uP (MvPolynomial.X 0)
  let h1 := whiteheadCoroot01 (MvPolynomial (Fin 1) R) vP (MvPolynomial.X 0)
  h2 * h1 * h2⁻¹ * h1⁻¹

/-- Determinant-one factorization `det (steinbergLoopGL R u v) = 1`
(`\label{thm:sct-kss-results}`). -/
@[simp]
theorem det_steinbergLoopGL (R : Type u) [CommRing R] (u v : Rˣ) :
    Matrix.GeneralLinearGroup.det (steinbergLoopGL R u v) = 1 := by
  unfold steinbergLoopGL
  simp only [map_mul, map_inv]
  rw [mul_comm (Matrix.GeneralLinearGroup.det _) (Matrix.GeneralLinearGroup.det _)]
  group

/-- Exact group-inverse relation `steinbergLoopGLSwap R v u = (steinbergLoopGL R u v)⁻¹`
(`\label{thm:sct-kss-results}`). -/
theorem steinbergLoopGLSwap_eq_inv (R : Type u) [CommRing R] (u v : Rˣ) :
    steinbergLoopGLSwap R v u = (steinbergLoopGL R u v)⁻¹ := by
  unfold steinbergLoopGLSwap steinbergLoopGL
  group

/-- Stabilized `1`-simplex in `(deltaGroup R).obj 1` attached to `steinbergLoopGL R u v`
(`\label{def:sct-kss-carriers}`). -/
@[expose] def steinbergCycleElem (R : Type u) [CommRing R] (u v : Rˣ) : (deltaGroup R).obj 1 :=
  TauCeti.StableGeneralLinearGroup.of (MvPolynomial (Fin 1) R) 3 (steinbergLoopGL R u v)

/-- Both simplicial faces `d_0` (`X_0 = 1`) and `d_1` (`X_0 = 0`) vanish on
`steinbergCycleElem R u v`, placing it in `mooreCycles (deltaGroup R) 0`
(`\label{thm:sct-kss-results}`). -/
theorem steinbergCycleElem_mem_mooreCycles (R : Type u) [CommRing R] (u v : Rˣ) :
    steinbergCycleElem R u v ∈ mooreCycles (deltaGroup R) 0 := by
  rw [mem_mooreCycles]
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · change stableMap (baryHom R (cofaceOrder 0 0))
        (TauCeti.StableGeneralLinearGroup.of (MvPolynomial (Fin 1) R) 3
          (steinbergLoopGL R u v)) = 1
    rw [stableMap_of]
    have huC : Units.map (baryHom R (cofaceOrder 0 0)).toMonoidHom
        (Units.map MvPolynomial.C.toMonoidHom u) =
        Units.map MvPolynomial.C.toMonoidHom u :=
      Units.ext (baryHom_C R (cofaceOrder 0 0) u)
    have hvC : Units.map (baryHom R (cofaceOrder 0 0)).toMonoidHom
        (Units.map MvPolynomial.C.toMonoidHom v) =
        Units.map MvPolynomial.C.toMonoidHom v :=
      Units.ext (baryHom_C R (cofaceOrder 0 0) v)
    have hloop : Units.map ((baryHom R (cofaceOrder 0 0)).mapMatrix (m := Fin 3)).toMonoidHom
        (steinbergLoopGL R u v) = 1 := by
      unfold steinbergLoopGL
      simp only [map_mul, map_inv, map_whiteheadCoroot01, map_whiteheadCoroot02,
        huC, hvC, baryHom_coface_zero_X, whiteheadCoroot01_eval_one, whiteheadCoroot02_eval_one]
      rw [(commute_corootDiag01_corootDiag02 (MvPolynomial (Fin 0) R) _ _).eq]
      group
    rw [hloop, map_one]
  · change stableMap (baryHom R (cofaceOrder 0 1))
        (TauCeti.StableGeneralLinearGroup.of (MvPolynomial (Fin 1) R) 3
          (steinbergLoopGL R u v)) = 1
    rw [stableMap_of]
    have hloop : Units.map ((baryHom R (cofaceOrder 0 1)).mapMatrix (m := Fin 3)).toMonoidHom
        (steinbergLoopGL R u v) = 1 := by
      unfold steinbergLoopGL
      simp only [map_mul, map_inv, map_whiteheadCoroot01, map_whiteheadCoroot02,
        baryHom_coface_one_X, whiteheadCoroot01_eval_zero, whiteheadCoroot02_eval_zero,
        mul_one, inv_one]
    rw [hloop, map_one]

/-- Degree-`1` Moore cycle `⟨steinbergCycleElem R u v, _⟩` in `mooreCycles (deltaGroup R) 0`
(`\label{def:sct-kss-carriers}`). -/
@[expose] def steinbergMooreCycle (R : Type u) [CommRing R] (u v : Rˣ) :
    mooreCycles (deltaGroup R) 0 :=
  ⟨steinbergCycleElem R u v, steinbergCycleElem_mem_mooreCycles R u v⟩

/-- Transposed-coroot Moore cycle in `mooreCycles (deltaGroup R) 0`
(`\label{def:sct-kss-carriers}`). -/
@[expose] def steinbergMooreCycleSwap (R : Type u) [CommRing R] (u v : Rˣ) :
    mooreCycles (deltaGroup R) 0 :=
  ⟨TauCeti.StableGeneralLinearGroup.of (MvPolynomial (Fin 1) R) 3 (steinbergLoopGLSwap R u v), by
    rw [steinbergLoopGLSwap_eq_inv R v u, map_inv]
    exact (mooreCycles (deltaGroup R) 0).inv_mem (steinbergCycleElem_mem_mooreCycles R v u)⟩

/-- **Karoubi–Villamayor Simplicial Steinberg Symbol (`{u, v} ∈ AlgebraicK R 2`)**:
class in `AlgebraicK R 2 = mooreHomotopy (deltaGroup R) 0` represented by the polynomial Whitehead
coroot commutator loop `steinbergMooreCycle R u v` (`\label{def:sct-kss-carriers}`). -/
@[expose] def kvSteinbergSymbol (R : Type u) [CommRing R] (u v : Rˣ) : AlgebraicK R 2 :=
  Additive.ofMul (QuotientGroup.mk (steinbergMooreCycle R u v))

/-- Transposed-coroot Steinberg symbol in `AlgebraicK R 2` (`\label{def:sct-kss-carriers}`). -/
@[expose] def kvSteinbergSymbolSwap (R : Type u) [CommRing R] (u v : Rˣ) : AlgebraicK R 2 :=
  Additive.ofMul (QuotientGroup.mk (steinbergMooreCycleSwap R u v))

/-- Left unit vanishing `kvSteinbergSymbol R 1 v = 0` (`\label{thm:sct-kss-results}`). -/
@[simp]
theorem kvSteinbergSymbol_one_left (R : Type u) [CommRing R] (v : Rˣ) :
    kvSteinbergSymbol R 1 v = 0 := by
  have hcyc : steinbergMooreCycle R 1 v = 1 := by
    apply Subtype.ext
    change TauCeti.StableGeneralLinearGroup.of (MvPolynomial (Fin 1) R) 3
        (steinbergLoopGL R 1 v) = 1
    have hloop : steinbergLoopGL R 1 v = 1 := by
      unfold steinbergLoopGL
      simp only [map_one, whiteheadCoroot01_one_unit, one_mul, inv_one, mul_one, mul_inv_cancel]
    rw [hloop, map_one]
  unfold kvSteinbergSymbol
  rw [hcyc, QuotientGroup.mk_one]
  rfl

/-- Right unit vanishing `kvSteinbergSymbol R u 1 = 0` (`\label{thm:sct-kss-results}`). -/
@[simp]
theorem kvSteinbergSymbol_one_right (R : Type u) [CommRing R] (u : Rˣ) :
    kvSteinbergSymbol R u 1 = 0 := by
  have hcyc : steinbergMooreCycle R u 1 = 1 := by
    apply Subtype.ext
    change TauCeti.StableGeneralLinearGroup.of (MvPolynomial (Fin 1) R) 3
        (steinbergLoopGL R u 1) = 1
    have hloop : steinbergLoopGL R u 1 = 1 := by
      unfold steinbergLoopGL
      simp only [map_one, whiteheadCoroot02_one_unit, mul_one, inv_one, mul_inv_cancel]
    rw [hloop, map_one]
  unfold kvSteinbergSymbol
  rw [hcyc, QuotientGroup.mk_one]
  rfl

/-- Commutator-inversion negation `kvSteinbergSymbolSwap R v u = - kvSteinbergSymbol R u v` in
`AlgebraicK R 2` (`\label{thm:sct-kss-results}`). -/
theorem kvSteinbergSymbolSwap_eq_neg (R : Type u) [CommRing R] (u v : Rˣ) :
    kvSteinbergSymbolSwap R v u = -kvSteinbergSymbol R u v := by
  have hcyc : steinbergMooreCycleSwap R v u = (steinbergMooreCycle R u v)⁻¹ := by
    apply Subtype.ext
    change TauCeti.StableGeneralLinearGroup.of (MvPolynomial (Fin 1) R) 3
        (steinbergLoopGLSwap R v u) =
      (TauCeti.StableGeneralLinearGroup.of (MvPolynomial (Fin 1) R) 3 (steinbergLoopGL R u v))⁻¹
    rw [steinbergLoopGLSwap_eq_inv, map_inv]
  unfold kvSteinbergSymbolSwap kvSteinbergSymbol
  rw [hcyc, QuotientGroup.mk_inv]
  exact @ofMul_inv (mooreCycles (deltaGroup R) 0 ⧸ mooreRels (deltaGroup R) 0) _
    (QuotientGroup.mk (steinbergMooreCycle R u v))

/-- **Covariant Ring Functoriality of `kvSteinbergSymbol`**:
every ring homomorphism `φ : A →+* B` maps `kvSteinbergSymbol A u v` via `algebraicKMap φ 2` to
`kvSteinbergSymbol B (Units.map φ.toMonoidHom u) (Units.map φ.toMonoidHom v)`
(`\label{thm:sct-kss-results}`). -/
theorem algebraicKMap_kvSteinbergSymbol {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (u v : Aˣ) :
    algebraicKMap φ 2 (kvSteinbergSymbol A u v) =
      kvSteinbergSymbol B (Units.map φ.toMonoidHom u) (Units.map φ.toMonoidHom v) := by
  change mooreHomotopyMap (deltaGroupMap φ) 0
      (Additive.ofMul (QuotientGroup.mk (steinbergMooreCycle A u v))) =
    Additive.ofMul (QuotientGroup.mk
      (steinbergMooreCycle B (Units.map φ.toMonoidHom u) (Units.map φ.toMonoidHom v)))
  rw [mooreHomotopyMap_mk]
  congr 2
  apply Subtype.ext
  change stableMap (MvPolynomial.map φ)
      (TauCeti.StableGeneralLinearGroup.of (MvPolynomial (Fin 1) A) 3 (steinbergLoopGL A u v)) =
    TauCeti.StableGeneralLinearGroup.of (MvPolynomial (Fin 1) B) 3
      (steinbergLoopGL B (Units.map φ.toMonoidHom u) (Units.map φ.toMonoidHom v))
  rw [stableMap_of]
  congr 1
  have huC : Units.map (MvPolynomial.map (σ := Fin 1) φ).toMonoidHom
      (Units.map MvPolynomial.C.toMonoidHom u) =
      Units.map MvPolynomial.C.toMonoidHom (Units.map φ.toMonoidHom u) :=
    Units.ext (MvPolynomial.map_C φ u)
  have hvC : Units.map (MvPolynomial.map (σ := Fin 1) φ).toMonoidHom
      (Units.map MvPolynomial.C.toMonoidHom v) =
      Units.map MvPolynomial.C.toMonoidHom (Units.map φ.toMonoidHom v) :=
    Units.ext (MvPolynomial.map_C φ v)
  unfold steinbergLoopGL
  simp only [map_mul, map_inv, map_whiteheadCoroot01, map_whiteheadCoroot02,
    huC, hvC, MvPolynomial.map_X]

/-- Ring-equivalence transport of `kvSteinbergSymbol` along `e : A ≃+* B`
(`\label{thm:sct-kss-results}`). -/
theorem algebraicKEquiv_kvSteinbergSymbol {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (u v : Aˣ) :
    algebraicKEquiv e 2 (kvSteinbergSymbol A u v) =
      kvSteinbergSymbol B
        (Units.map e.toRingHom.toMonoidHom u)
        (Units.map e.toRingHom.toMonoidHom v) :=
  algebraicKMap_kvSteinbergSymbol e.toRingHom u v

/-! ### 4. `S_r`-Integer Steinberg Symbols and `G_{F_0, S_r}` Galois Invariance -/

/-- Canonical `r`-unit `(r : AwayPrimeInt F₀ r)ˣ` inside the `S_r`-integer ring
`AwayPrimeInt F₀ r = Localization.Away (r : 𝓞 F₀)` (`\label{def:sct-kss-carriers}`). -/
@[expose] def awayPrimeUnit (F₀ : Type u) [Field F₀] (r : ℕ) : (AwayPrimeInt F₀ r)ˣ :=
  (isUnit_awayPrime F₀ r).unit

/-- Soulé's `r`-uniformizer Steinberg symbol `{u, r} ∈ AlgebraicK (AwayPrimeInt F₀ r) 2` attached
to any `S_r`-unit `u : (AwayPrimeInt F₀ r)ˣ` (`\label{def:sct-kss-carriers}`). -/
@[expose] def awayPrimeSteinbergSymbol (F₀ : Type u) [Field F₀] (r : ℕ)
    (u : (AwayPrimeInt F₀ r)ˣ) : AlgebraicK (AwayPrimeInt F₀ r) 2 :=
  kvSteinbergSymbol (AwayPrimeInt F₀ r) u (awayPrimeUnit F₀ r)

/-- Vanishing `awayPrimeSteinbergSymbol F₀ r 1 = 0` (`\label{thm:sct-kss-results}`). -/
@[simp]
theorem awayPrimeSteinbergSymbol_one (F₀ : Type u) [Field F₀] (r : ℕ) :
    awayPrimeSteinbergSymbol F₀ r 1 = 0 :=
  kvSteinbergSymbol_one_left (AwayPrimeInt F₀ r) (awayPrimeUnit F₀ r)

/-- Every `S_r`-integer Steinberg symbol `{u, v} ∈ AlgebraicK (AwayPrimeInt F₀ r) 2` maps into the
`G_{F_0, S_r}`-fixed subgroup `galoisKFixed F₀ r 2` (`\label{thm:sct-kss-results}`). -/
theorem awayPrimeSteinbergSymbol_mem_galoisKFixed
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime]
    (u v : (AwayPrimeInt F₀ r)ˣ) :
    algebraicKMap
      ((algebraMap F₀ ↥(unramifiedOutsideMaximalField F₀ (primesAboveSet F₀ r))).comp
        (awayPrimeToField F₀ r))
      2 (kvSteinbergSymbol (AwayPrimeInt F₀ r) u v) ∈ galoisKFixed F₀ r 2 :=
  away_mem_galoisFix F₀ r 2 (kvSteinbergSymbol (AwayPrimeInt F₀ r) u v)

/-- Concrete ground verification over `ℚ` at `r = 5` exercising `kvSteinbergSymbol`,
`awayPrimeUnit`, `awayPrimeSteinbergSymbol`, and `algebraicKMap_kvSteinbergSymbol`
(`\label{thm:sct-kss-results}`). -/
theorem ground_karoubi_steinberg_symbol :
    kvSteinbergSymbol ℤ (-1 : ℤˣ) 1 = 0 ∧
      ((awayPrimeUnit ℚ 5 : AwayPrimeInt ℚ 5) = (5 : AwayPrimeInt ℚ 5)) ∧
      awayPrimeSteinbergSymbol ℚ 5 1 = 0 ∧
      algebraicKMap (RingHom.id ℤ) 2 (kvSteinbergSymbol ℤ (-1 : ℤˣ) (-1 : ℤˣ)) =
        kvSteinbergSymbol ℤ (-1 : ℤˣ) (-1 : ℤˣ) := by
  refine ⟨kvSteinbergSymbol_one_right ℤ (-1 : ℤˣ), IsUnit.unit_spec _,
    awayPrimeSteinbergSymbol_one ℚ 5, ?_⟩
  rw [algebraicKMap_id, AddMonoidHom.id_apply]

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.KaroubiSteinbergSymbol
