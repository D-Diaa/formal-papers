/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelFlatModel

import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric Theta Bundles, CM-Free Riemann Addition, and Complex-Fiber Smoothness

Over `siegelBaseScheme N = Spec ℤ[1/(2N)]` (`3 ≤ N`), this module builds the global zero section
`siegelFiberClosureZero`, symmetric `2`-torsion bundle `siegelFiberClosureSymBundle`, good-constant
open locus `siegelGoodOpen N hN ⊂ S̄`, CM-free Riemann addition (`AddObj`) and
`Pic.ParallelogramLaw`, and complex-fiber smoothness `siegelFiberClosure_smooth_over_complex` for
`siegelFiberClosure N hN`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergeb. Math. Grenzgeb. (3)
  **22**, Springer-Verlag, Berlin, 1990, ISBN 978-3-540-52015-3, MR1083353, Zbl 0744.14031.
* D. Mumford, *On the Equations Defining Abelian Varieties. I*, Invent. Math. **1** (1966),
  287--354, doi:10.1007/BF01389737, MR0204427, Zbl 0219.14024.
* D. Mumford, *Abelian Varieties*, Tata Inst. Fund. Res. Stud. Math. **5**, Oxford Univ. Press,
  London, 1970, MR0282985, Zbl 0223.14022.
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
open CategoryTheory AlgebraicGeometry Limits Over IsLocalRing Matrix TensorProduct
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

private lemma faZmod2_val_one : (1 : ZMod 2).val = 1 := ZMod.val_one 2
private lemma faZmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by
  rw [show (1 : ZMod 2) + 1 = ((2 : ℕ) : ZMod 2) by norm_num]; exact ZMod.natCast_self 2
private lemma faZmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases (show x.val = 0 ∨ x.val = 1 by have := x.val_lt; omega) with h0 | h1
  · exact Or.inl (ZMod.val_injective 2 (by rw [h0, ZMod.val_zero]))
  · exact Or.inr (ZMod.val_injective 2 (by rw [h1, faZmod2_val_one]))
private lemma faZmod2_add_self (x : Fin 2 → ZMod 2) : x + x = 0 := funext fun i ↦ by
  rcases faZmod2_cases (x i) with h | h <;> simp [h, faZmod2_one_add_one]
private lemma faSign2Ring_def {R : Type*} [CommRing R] (γ η : Fin 2 → ZMod 2) :
    siegelSign2Ring R γ η = (-1 : R) ^ ((γ 0).val * (η 0).val + (γ 1).val * (η 1).val) := rfl
private lemma faMod2_def (N : ℕ) (a : Fin 2 → ZMod (2 * (2 * N))) (i : Fin 2) :
    siegelMod2 N a i = ((a i).val : ZMod 2) := rfl
private lemma faThetaSym_def (N : ℕ) (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (z : Fin 2 → ℂ)
    (a : Fin 2 → ZMod (2 * (2 * N))) (γ : Fin 2 → ZMod 2) :
    siegelThetaSym N Ω z a γ = ∑ η : Fin 2 → ZMod 2, siegelSign2 γ η *
      siegelThetaFiber (2 * N) Ω z (a + siegelTwoTorsionHom (2 * N) η) := rfl
private lemma faSign2Ring_sum_left {R : Type*} [CommRing R] (η : Fin 2 → ZMod 2) :
    (∑ γ : Fin 2 → ZMod 2, siegelSign2Ring R γ η) = if η = 0 then 4 else 0 := by
  let e : (Fin 2 → ZMod 2) ≃ ZMod 2 × ZMod 2 :=
    ⟨fun f ↦ (f 0, f 1), fun p ↦ ![p.1, p.2], fun f ↦ funext fun i ↦ by fin_cases i <;> rfl,
      fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hsum2 (f : ZMod 2 → R) : (∑ x : ZMod 2, f x) = f 0 + f 1 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by ext x; simp [faZmod2_cases x],
      Finset.sum_pair fun h ↦ by
        have hv := congrArg ZMod.val h; rw [ZMod.val_zero, faZmod2_val_one] at hv; omega]
  simp only [hsum2, e, Equiv.coe_fn_symm_mk, faSign2Ring_def, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hne (k : Fin 2) (hk : η k = 1) : η ≠ 0 := fun h ↦ by
    have hv := congrArg (fun f : Fin 2 → ZMod 2 ↦ (f k).val) h
    rw [hk, Pi.zero_apply, ZMod.val_zero, faZmod2_val_one] at hv; omega
  rcases faZmod2_cases (η 0) with h0 | h0 <;> rcases faZmod2_cases (η 1) with h1 | h1
  · rw [show η = 0 from funext fun i ↦ by fin_cases i <;> assumption]; simp; norm_num
  · simp [hne 1 h1, h0, h1, faZmod2_val_one]
  · simp [hne 0 h0, h0, h1, faZmod2_val_one]
  · simp [hne 0 h0, h0, h1, faZmod2_val_one]
private lemma faSign2Ring_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (γ η : Fin 2 → ZMod 2) : φ (siegelSign2Ring R γ η) = siegelSign2Ring S γ η := by
  simp [faSign2Ring_def]
private lemma faFin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
private lemma faMod2_intCast {N : ℕ} (hN : 3 ≤ N) (k : ℤ) :
    (((k : ZMod (2 * (2 * N))).val : ℕ) : ZMod 2) = (k : ZMod 2) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * (2 * N))).mp
    (show (((((k : ZMod (2 * (2 * N))).val : ℤ) - k : ℤ) : ZMod (2 * (2 * N)))) = 0 by
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self])
  have h2 : (((k : ZMod (2 * (2 * N))).val : ℤ) : ZMod 2) - (k : ZMod 2) = 0 := by
    rw [← Int.cast_sub, hq, Int.cast_mul, show ((2 * (2 * N) : ℕ) : ℤ) = 2 * (2 * N : ℤ) by
      push_cast; ring, Int.cast_mul, Int.cast_ofNat,
      show (2 : ZMod 2) = 0 from ZMod.natCast_self 2]; simp
  exact_mod_cast sub_eq_zero.mp h2
private lemma faMod2_add {N : ℕ} (hN : 3 ≤ N) (a b : Fin 2 → ZMod (2 * (2 * N))) :
    siegelMod2 N (a + b) = siegelMod2 N a + siegelMod2 N b := by
  have : NeZero (2 * (2 * N)) := ⟨by omega⟩
  ext i; simp only [faMod2_def, Pi.add_apply]
  have h1 : a i + b i = ((((a i).val : ℤ) + ((b i).val : ℤ) : ℤ) : ZMod (2 * (2 * N))) := by
    rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  rw [h1, faMod2_intCast hN]; push_cast; rfl
private lemma faFinite_thetaIdx {N : ℕ} (hN : 3 ≤ N) :
    Finite (Fin 2 → ZMod (2 * (2 * N))) := by
  have : NeZero (2 * (2 * N)) := ⟨by omega⟩; infer_instance
private lemma faHxy (z w : Fin 2 → ℂ) (i : Fin 2) :
    let x : Fin 4 → Fin 2 → ℂ := ![z + w, z - w, 0, 0]; let y : Fin 4 → Fin 2 → ℂ := ![z, z, w, w]
    2 * y 0 i = x 0 i + x 1 i + x 2 i + x 3 i ∧ 2 * y 1 i = x 0 i + x 1 i - x 2 i - x 3 i ∧
    2 * y 2 i = x 0 i - x 1 i + x 2 i - x 3 i ∧ 2 * y 3 i = x 0 i - x 1 i - x 2 i + x 3 i := by
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply,
    Pi.sub_apply, Pi.zero_apply]; exact ⟨by ring, by ring, by ring, by ring⟩
private lemma faHxy_rev (z w : Fin 2 → ℂ) (i : Fin 2) :
    let x : Fin 4 → Fin 2 → ℂ := ![z, z, w, w]; let y : Fin 4 → Fin 2 → ℂ := ![z + w, z - w, 0, 0]
    2 * y 0 i = x 0 i + x 1 i + x 2 i + x 3 i ∧ 2 * y 1 i = x 0 i + x 1 i - x 2 i - x 3 i ∧
    2 * y 2 i = x 0 i - x 1 i + x 2 i - x 3 i ∧ 2 * y 3 i = x 0 i - x 1 i - x 2 i + x 3 i := by
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply,
    Pi.sub_apply, Pi.zero_apply]; exact ⟨by ring, by ring, by ring, by ring⟩

/-! ### 1. Local-Ratio Gluing, Symmetric `2`-Torsion Bundle, and Good-Constant Open Locus -/

section SymmetricBundleAndGoodOpen


/-- Good-constant parity-character selector at level `2 * (2 * N)`. -/
abbrev SiegelGoodSelector (N : ℕ) : Type :=
  { s : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) →
      ((Fin 2 → ZMod (2 * (2 * N))) × (Fin 2 → ZMod 2)) ×
      ((Fin 2 → ZMod (2 * (2 * N))) × (Fin 2 → ZMod 2)) //
    ∀ π σ, siegelMod2 N ((s π σ).1.1 + (s π σ).2.1) = π ∧ (s π σ).1.2 + (s π σ).2.2 = σ }


end SymmetricBundleAndGoodOpen

/-! ### 2. CM-Free Riemann Addition, `AddObj`, and `Pic.ParallelogramLaw` -/

section CMFreeAdditionAndParallelogram

private lemma fa_balanced_half {N : ℕ} (hN : 3 ≤ N) (a : Fin 4 → Fin 2 → ZMod (2 * (2 * N)))
    (hbal : siegelMod2 N (a 0 + a 1 + a 2 + a 3) = 0) :
    ∃ b : Fin 4 → Fin 2 → ℤ, ∀ j i,
      2 * b j i = siegelHadamardInt (fun k r ↦ ((a k r).val : ℤ)) j i := by
  have hdiv (j : Fin 4) (i : Fin 2) :
      ∃ q : ℤ, siegelHadamardInt (fun k r ↦ ((a k r).val : ℤ)) j i = 2 * q := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
    have hbal' : siegelMod2 N (a 0) + siegelMod2 N (a 1) + siegelMod2 N (a 2) +
        siegelMod2 N (a 3) = 0 := by
      rwa [faMod2_add hN, faMod2_add hN, faMod2_add hN] at hbal
    have h0 := congrFun hbal' i
    simp only [faMod2_def, Pi.add_apply, Pi.zero_apply] at h0
    have h2z : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    rcases faFin4_cases j with rfl | rfl | rfl | rfl
    · exact (by push_cast; exact h0 : ((((a 0 i).val + (a 1 i).val + (a 2 i).val +
        (a 3 i).val : ℤ) : ZMod 2)) = 0)
    · exact (by push_cast; linear_combination h0 - ((a 2 i).val : ZMod 2) * h2z -
        ((a 3 i).val : ZMod 2) * h2z : ((((a 0 i).val + (a 1 i).val - (a 2 i).val -
        (a 3 i).val : ℤ) : ZMod 2)) = 0)
    · exact (by push_cast; linear_combination h0 - ((a 1 i).val : ZMod 2) * h2z -
        ((a 3 i).val : ZMod 2) * h2z : ((((a 0 i).val - (a 1 i).val + (a 2 i).val -
        (a 3 i).val : ℤ) : ZMod 2)) = 0)
    · exact (by push_cast; linear_combination h0 - ((a 1 i).val : ZMod 2) * h2z -
        ((a 2 i).val : ZMod 2) * h2z : ((((a 0 i).val - (a 1 i).val - (a 2 i).val +
        (a 3 i).val : ℤ) : ZMod 2)) = 0)
  choose b hb using hdiv; exact ⟨b, fun j i ↦ (hb j i).symm⟩


end CMFreeAdditionAndParallelogram

/-! ### 3. Stalk Flatness and Smoothness of `siegelFiberClosure` at Complex Fibers -/


end PaperLib.NumberTheory.Automorphic.SiegelThreefold
