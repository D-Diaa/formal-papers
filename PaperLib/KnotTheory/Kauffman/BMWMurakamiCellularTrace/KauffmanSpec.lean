/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Kauffman.BMWMurakamiCellularTrace.KauffmanTrace

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import PaperLib.Algebra.Algebra.BrauerAlgebra.Basic
import TauCeti.KnotTheory.Markov.Skein

/-!
# Specializations of BMW Markov Traces: SO(4), Classical Brauer, Two-Strand, and Brandt Q

Develops specializations of Birman–Murakami–Wenzl (BMW) Markov traces over arbitrary commutative
rings unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.Kauffman.toSO4Algebra`: tensor-square `SO(4)` algebra homomorphism from
  `BMWAlgebra R (A ^ 6) (A ^ 2 - A⁻²) ((A ^ 2 + A⁻²) ^ 2) n` into
  `TemperleyLieb R (-(A ^ 2 + A⁻²)) n ⊗[R] TemperleyLieb R (-(A ^ 2 + A⁻²)) n`.
* `PaperLib.KnotTheory.Kauffman.so4BMWTrace`: `SO(4)` tensor-square BMW Markov trace.
* `PaperLib.KnotTheory.Kauffman.brauerTwoBMWTrace`: truncated two-strand classical Brauer BMW
  Markov trace at `r = 1, z = 0`.
* `PaperLib.KnotTheory.Kauffman.twoStrandCoeff`: closed-form `(1, g₀, e₀)` coefficients of
  `(gUnit 0) ^ m` in `BMWAlgebra R r z δ 2`.
* `PaperLib.KnotTheory.Kauffman.kauffmanTwoStrand`: universal two-variable Kauffman Laurent
  polynomial of two-strand torus links `T(2, m)` in `LaurentPolynomial (ℤ[T;T⁻¹])`.

## Main results

* `PaperLib.KnotTheory.Kauffman.dubrovnikTraceInv_so4BMWTrace`,
  `PaperLib.KnotTheory.Kauffman.dubrovnikTraceInv_so4BMWTrace_eq_jonesTrace_sq`: the `SO(4)` trace
  invariant equals the square of the Temperley–Lieb / Jones trace invariant.
* `PaperLib.KnotTheory.Kauffman.eq_brauerTwoBMWTrace_of_le_two`,
  `PaperLib.KnotTheory.Kauffman.dubrovnikTraceInvUpTo_brauerTwoBMWTrace_sigma_zpow`: scalar
  uniqueness and two-strand evaluation of the classical Brauer trace.
* `PaperLib.KnotTheory.Kauffman.kauffmanOfTrace_twoStrand`: closed-form identification of
  `kauffmanOfTrace` with `kauffmanTwoStrand` on all two-strand torus links `T(2, m)`.
* `PaperLib.KnotTheory.Kauffman.brandtQSpecialization`: Brandt–Lickorish–Millett–Ho `Q`-polynomial
  axioms at `a = 1` and the primitive sixth-root Jones identity.
* `PaperLib.KnotTheory.Kauffman.kauffmanTwoVar_specializesTo_jonesBrandtQPoly`: unified
  specialization theorem assembling the Jones, `SO(4)`, two-strand Brauer, Brandt `Q`, and
  two-strand torus link evaluations.

## References

* J. S. Birman and H. Wenzl, *Braids, link polynomials and a new algebra*, Trans. Amer. Math. Soc.
  **313** (1989), no. 1, 249–273. doi:10.1090/s0002-9947-1989-0992598-x
* J. Murakami, *The Kauffman polynomial of links and representation theory*, Osaka J. Math. **24**
  (1987), no. 4, 745–758. doi:10.18910/4549
* L. H. Kauffman, *An invariant of regular isotopy*, Trans. Amer. Math. Soc. **318** (1990), no. 2,
  417–471. doi:10.1090/s0002-9947-1990-0958895-7
* R. D. Brandt, W. B. R. Lickorish, and K. C. Millett, *A polynomial invariant for unoriented knots
  and links*, Invent. Math. **84** (1986), no. 3, 563–573. doi:10.1007/bf01388747
* R. Brauer, *On algebras which are connected with the semisimple continuous groups*, Ann. of Math.
  (2) **38** (1937), no. 4, 857–872. doi:10.2307/1968843
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer-Verlag, New York, 1997. ISBN 0-387-98254-X. doi:10.1007/978-1-4612-0691-0
-/

public section

namespace PaperLib.KnotTheory.Kauffman

open TauCeti PaperLib.KnotTheory.BMWTangleJonesRoots
open scoped TensorProduct

section SO4Trace

open BMWAlgebra

variable {R : Type*} [CommRing R]

private theorem tl_crossing_tmul_sub (A : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    TemperleyLieb.crossing (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) (A : R) ((A⁻¹ : Rˣ) : R) i
        ⊗ₜ[R] TemperleyLieb.crossing (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) (A : R)
          ((A⁻¹ : Rˣ) : R) i -
      ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • ((1 : _ ⊗[R] _) -
        TemperleyLieb.e (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) i ⊗ₜ[R]
          TemperleyLieb.e (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) i) =
      TemperleyLieb.crossing (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) ((A⁻¹ : Rˣ) : R) (A : R) i
        ⊗ₜ[R] TemperleyLieb.crossing (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2))
          ((A⁻¹ : Rˣ) : R) (A : R) i := by
  rw [TemperleyLieb.crossing_def, TemperleyLieb.crossing_def, Algebra.TensorProduct.one_def]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul, smul_add, smul_sub, smul_smul, A.mul_inv, A.inv_mul, one_smul, ← sq]
  module

private theorem so4_smul_tmul_sq {M : Type*} [AddCommMonoid M] [Module R M]
    {a b : R} (x : M) (hc : a * a = b) : (a • x) ⊗ₜ[R] (a • x) = b • (x ⊗ₜ[R] x) := by
  rw [TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul, hc]

/-- Tensor-square `SO(4)` representation `BMW_n(A^6, A^2 - A⁻², (A^2 + A⁻²)²) →ₐ[R] TL ⊗[R] TL`. -/
def toSO4Algebra (A : Rˣ) (n : ℕ) :
    BMWAlgebra R (A ^ 6) ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)
      (((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2) n →ₐ[R]
      TemperleyLieb R (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) n ⊗[R]
        TemperleyLieb R (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) n :=
  lift (fun i ↦ TemperleyLieb.crossing (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2))
        (A : R) ((A⁻¹ : Rˣ) : R) i ⊗ₜ[R]
      TemperleyLieb.crossing (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) (A : R) ((A⁻¹ : Rˣ) : R) i)
    (fun i ↦ TemperleyLieb.e (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) i ⊗ₜ[R]
      TemperleyLieb.e (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) i)
    (fun i ↦ by rw [tl_crossing_tmul_sub A n i, Algebra.TensorProduct.tmul_mul_tmul,
      TemperleyLieb.crossing_mul_crossing_swap_eq_one A.mul_inv rfl i,
      Algebra.TensorProduct.one_def])
    (fun i ↦ by rw [tl_crossing_tmul_sub A n i, Algebra.TensorProduct.tmul_mul_tmul,
      TemperleyLieb.crossing_mul_crossing_swap_eq_one A.inv_mul (by ring) i,
      Algebra.TensorProduct.one_def])
    (fun {i j} h ↦ by
      have hb := congrArg (toTemperleyLieb A n) (g_braid h)
      simp only [map_mul, toTemperleyLieb_g] at hb
      simp only [Algebra.TensorProduct.tmul_mul_tmul]; rw [hb])
    (fun {i j} h ↦ by
      simp only [Algebra.TensorProduct.tmul_mul_tmul]
      rw [TemperleyLieb.crossing_mul_crossing_comm _ _ _ _ h])
    (fun i ↦ by rw [Algebra.TensorProduct.tmul_mul_tmul, TemperleyLieb.e_mul_self]
                exact so4_smul_tmul_sq _ (by ring))
    (fun i ↦ by
      have he := congrArg (toTemperleyLieb A n) (e_mul_g i)
      simp only [map_mul, map_smul, toTemperleyLieb_e, toTemperleyLieb_g] at he
      rw [Algebra.TensorProduct.tmul_mul_tmul, he]
      exact so4_smul_tmul_sq _ (by simp [inv_neg, ← inv_pow]; ring))
    (fun i ↦ by
      have he := congrArg (toTemperleyLieb A n) (g_mul_e i)
      simp only [map_mul, map_smul, toTemperleyLieb_e, toTemperleyLieb_g] at he
      rw [Algebra.TensorProduct.tmul_mul_tmul, he]
      exact so4_smul_tmul_sq _ (by simp [inv_neg, ← inv_pow]; ring))
    (fun {i j} h ↦ by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TemperleyLieb.e_mul_e_mul_e h])
    (fun {i j} h ↦ by
      simp only [Algebra.TensorProduct.tmul_mul_tmul]; rw [(TemperleyLieb.commute_e h).eq])
    (fun {i j} h ↦ by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TemperleyLieb.crossing_def, add_mul,
        mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, (TemperleyLieb.commute_e h).eq])
    (fun {i j} h ↦ by
      have hr := congrArg (toTemperleyLieb A n) (g_mul_g_mul_e h)
      simp only [map_mul, toTemperleyLieb_g, toTemperleyLieb_e] at hr
      simp only [Algebra.TensorProduct.tmul_mul_tmul]; rw [hr])
    (fun {i j} h ↦ by
      have hr := congrArg (toTemperleyLieb A n) (e_mul_g_mul_g h)
      simp only [map_mul, toTemperleyLieb_g, toTemperleyLieb_e] at hr
      simp only [Algebra.TensorProduct.tmul_mul_tmul]; rw [hr])

/-- Image of the braid generator `g i` under `toSO4Algebra`. -/
@[simp] theorem toSO4Algebra_g (A : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    toSO4Algebra A n (g i) =
      TemperleyLieb.crossing (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) (A : R) ((A⁻¹ : Rˣ) : R) i
        ⊗ₜ[R] TemperleyLieb.crossing (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) (A : R)
          ((A⁻¹ : Rˣ) : R) i := by rw [toSO4Algebra, lift_g]

/-- Image of the Temperley–Lieb generator `e i` under `toSO4Algebra`. -/
@[simp] theorem toSO4Algebra_e (A : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    toSO4Algebra A n (e i) =
      TemperleyLieb.e (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) i ⊗ₜ[R]
        TemperleyLieb.e (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) i := by rw [toSO4Algebra, lift_e]

/-- Naturality of `toSO4Algebra` with respect to strand inclusion. -/
@[simp] theorem toSO4Algebra_strandIncl (A : Rˣ) (m : ℕ)
    (x : BMWAlgebra R (A ^ 6) ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)
      (((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2) (m + 1)) :
    toSO4Algebra A (m + 2) (strandIncl x) = Algebra.TensorProduct.map
      TemperleyLieb.strandIncl TemperleyLieb.strandIncl (toSO4Algebra A (m + 1) x) := by
  change ((toSO4Algebra A (m + 2)).comp strandIncl) x = ((Algebra.TensorProduct.map
    TemperleyLieb.strandIncl TemperleyLieb.strandIncl).comp (toSO4Algebra A (m + 1))) x
  refine DFunLike.congr_fun (BMWAlgebra.hom_ext
    (fun i ↦ by
      simp only [AlgHom.comp_apply, strandIncl_g_castSucc, toSO4Algebra_g,
        Algebra.TensorProduct.map_tmul, TemperleyLieb.crossing_def, map_add, map_smul, map_one,
        TemperleyLieb.strandIncl_e])
    (fun i ↦ by
      simp only [AlgHom.comp_apply, strandIncl_e_castSucc, toSO4Algebra_e,
        Algebra.TensorProduct.map_tmul, TemperleyLieb.strandIncl_e])) x

/-- On the braid group, `toSO4Algebra` equals the tensor square of `toTemperleyLieb`. -/
theorem toSO4Algebra_braidHom (A : Rˣ) (n : ℕ) (b : BraidGroup n) :
    (toSO4Algebra A n (braidHom (R := R) (r := A ^ 6) (z := (A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)
        (δ := ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2) n b : BMWAlgebra R _ _ _ n)) =
      (toTemperleyLieb A n (braidHom (R := R) (r := -A ^ 3) (z := (A : R) - ((A⁻¹ : Rˣ) : R))
          (δ := -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) n b : BMWAlgebra R _ _ _ n)) ⊗ₜ[R]
        (toTemperleyLieb A n (braidHom (R := R) (r := -A ^ 3) (z := (A : R) - ((A⁻¹ : Rˣ) : R))
          (δ := -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) n b : BMWAlgebra R _ _ _ n)) := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i => simp only [braidHom_sigma, gUnit_val, toSO4Algebra_g, toTemperleyLieb_g]
  | one => simp only [map_one, Units.val_one, Algebra.TensorProduct.one_def]
  | mul b₁ b₂ hb₁ hb₂ =>
    simp only [map_mul, Units.val_mul, hb₁, hb₂, Algebra.TensorProduct.tmul_mul_tmul]
  | inv b hb =>
    let X := toTemperleyLieb A n ↑(braidHom (R := R) (r := -A ^ 3)
      (z := (A : R) - ((A⁻¹ : Rˣ) : R)) (δ := -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) n b)
    let Xi := toTemperleyLieb A n ↑(braidHom (R := R) (r := -A ^ 3)
      (z := (A : R) - ((A⁻¹ : Rˣ) : R)) (δ := -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) n b⁻¹)
    have hleft : toSO4Algebra A n ↑(braidHom (R := R) (r := A ^ 6)
        (z := (A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)
        (δ := ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2) n b⁻¹) * (X ⊗ₜ[R] X) = 1 := by
      rw [← hb, ← map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
        Units.val_one, map_one]
    have hinv_r : (X ⊗ₜ[R] X) * (Xi ⊗ₜ[R] Xi) = 1 := by
      have hu : X * Xi = 1 := by
        rw [← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]
      rw [Algebra.TensorProduct.tmul_mul_tmul, hu, Algebra.TensorProduct.one_def]
    calc toSO4Algebra A n ↑(braidHom (R := R) (r := A ^ 6)
          (z := (A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)
          (δ := ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2) n b⁻¹)
        = _ * ((X ⊗ₜ[R] X) * (Xi ⊗ₜ[R] Xi)) := by rw [hinv_r, mul_one]
      _ = Xi ⊗ₜ[R] Xi := by rw [← mul_assoc, hleft, one_mul]

private noncomputable def so4TensorTrace (A : Rˣ) (n : ℕ) :
    TemperleyLieb R (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) n ⊗[R]
        TemperleyLieb R (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) n →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map (TemperleyLieb.markovTrace (A ^ 2) (by simp))
    (TemperleyLieb.markovTrace (A ^ 2) (by simp))

private theorem so4TensorTrace_tmul (A : Rˣ) (n : ℕ)
    (a b : TemperleyLieb R (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) n) :
    so4TensorTrace A n (a ⊗ₜ[R] b) = TemperleyLieb.markovTrace (A ^ 2) (by simp) a *
      TemperleyLieb.markovTrace (A ^ 2) (by simp) b := rfl

/-- `SO(4)` tensor-square BMW Markov trace at `r = A ^ 6`, `z = A ^ 2 - A⁻²`,
`δ = (A ^ 2 + A⁻²) ^ 2`. -/
noncomputable def so4BMWTrace (A : Rˣ) :
    BMWMarkovTrace R (A ^ 6) ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)
      (((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2) where
  tr n := (so4TensorTrace A n).comp (toSO4Algebra A n).toLinearMap
  unknotVal := ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2
  tr_one x := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    conv_lhs => rw [eq_algebraMap_algEquivOfLeOne le_rfl x]
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul,
      Algebra.TensorProduct.one_def, so4TensorTrace_tmul, TemperleyLieb.markovTrace_one, pow_one]
    ring
  tr_mul_comm n x y := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    induction toSO4Algebra A n x using TensorProduct.inductionOn with
    | tmul a₁ b₁ => induction toSO4Algebra A n y using TensorProduct.inductionOn with
      | tmul a₂ b₂ => simp only [Algebra.TensorProduct.tmul_mul_tmul, so4TensorTrace_tmul,
          TemperleyLieb.markovTrace_mul_comm _ _ a₁ a₂,
          TemperleyLieb.markovTrace_mul_comm _ _ b₁ b₂]
      | add _ _ h₁ h₂ => simp only [mul_add, add_mul, map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp only [add_mul, mul_add, map_add, h₁, h₂]
  tr_strandIncl m x := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, toSO4Algebra_strandIncl]
    induction toSO4Algebra A (m + 1) x using TensorProduct.inductionOn with
    | tmul a b => simp only [Algebra.TensorProduct.map_tmul, so4TensorTrace_tmul,
        TemperleyLieb.markovTrace_strandIncl]; ring
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add]
  tr_strandIncl_mul_g m x := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      toSO4Algebra_strandIncl, toSO4Algebra_g]
    induction toSO4Algebra A (m + 1) x using TensorProduct.inductionOn with
    | tmul a b => simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        so4TensorTrace_tmul, tl_markov_strandIncl_crossing, Units.val_pow_eq_pow_val]; ring
    | add _ _ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂, mul_add]
  tr_strandIncl_mul_e m x := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      toSO4Algebra_strandIncl, toSO4Algebra_e]
    induction toSO4Algebra A (m + 1) x using TensorProduct.inductionOn with
    | tmul a b => simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        so4TensorTrace_tmul, TemperleyLieb.markovTrace_strandIncl_mul_e_last]
    | add _ _ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]

/-- Unknot value of `so4BMWTrace A`. -/
@[simp] theorem so4BMWTrace_unknotVal (A : Rˣ) :
    (so4BMWTrace A).unknotVal = ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 := by rw [so4BMWTrace]

/-- **The `SO(4)` trace invariant equals the square of the Temperley–Lieb trace invariant.** -/
theorem dubrovnikTraceInv_so4BMWTrace (A : Rˣ) (β : MarkovBraid) :
    dubrovnikTraceInv (so4BMWTrace A) β = (dubrovnikTraceInv (tlBMWTrace A) β) ^ 2 := by
  rw [dubrovnikTraceInv_def, dubrovnikTraceInv_def]
  simp only [so4BMWTrace, tlBMWTrace_tr, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    toSO4Algebra_braidHom, so4TensorTrace_tmul, Units.smul_def, smul_eq_mul]
  set w : ℤ := Multiplicative.toAdd (ArtinGroup.exponentSum _ β.braid)
  have hu : ((-A ^ 3 : Rˣ)⁻¹) ^ 2 = (A ^ 6 : Rˣ)⁻¹ := by
    rw [inv_pow]; congr 1; exact Units.ext (by simp [Units.val_pow_eq_pow_val]; ring)
  rw [show (((A ^ 6 : Rˣ)⁻¹ ^ w : Rˣ) : R) = (((-A ^ 3 : Rˣ)⁻¹ ^ w : Rˣ) : R) ^ 2 by
    rw [← Units.val_pow_eq_pow_val, sq, ← mul_zpow, ← sq, hu]]; ring

/-- The `SO(4)` Dubrovnik trace invariant equals `(β.jonesTrace A) ^ 2`. -/
theorem dubrovnikTraceInv_so4BMWTrace_eq_jonesTrace_sq (A : Rˣ) (β : MarkovBraid) :
    dubrovnikTraceInv (so4BMWTrace A) β = (β.jonesTrace A) ^ 2 := by
  rw [dubrovnikTraceInv_so4BMWTrace, dubrovnikTraceInv_tlBMWTrace]

/-- Kauffman `F`-polynomial of `so4BMWTrace A` expressed via the squared Temperley–Lieb
invariant. -/
theorem kauffmanOfTrace_so4BMWTrace (A : Rˣ) (β : MarkovBraid) : kauffmanOfTrace (so4BMWTrace A) β =
    (-1 : R) ^ (Nat.card β.Components - 1) * (dubrovnikTraceInv (tlBMWTrace A) β) ^ 2 := by
  rw [kauffmanOfTrace_def, dubrovnikOfTrace_def, dubrovnikTraceInv_so4BMWTrace]

end SO4Trace

section BrauerTwoAndTwoStrand

open BMWAlgebra

variable {R : Type*} [CommRing R]

private noncomputable def brauerTraceAux (δ : R) :
    ∀ m : ℕ, TauCeti.BrauerAlgebra R δ m →ₗ[R] R
  | 2 =>
    { toFun := fun x ↦ δ * x.coeff (permToBrauer 1) +
        x.coeff (permToBrauer (Equiv.swap (0 : Fin 2) 1)) + x.coeff (capCup (0 : Fin 2) 1)
      map_add' := fun _ _ ↦ by
        simp only [TauCeti.BrauerAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        simp only [TauCeti.BrauerAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]; ring }
  | m =>
    { toFun := fun x ↦ x.coeff (permToBrauer (1 : Equiv.Perm (Fin m)))
      map_add' := fun _ _ ↦ by simp only [TauCeti.BrauerAlgebra.coeff_add, Finsupp.coe_add,
        Pi.add_apply]
      map_smul' := fun _ _ ↦ by
        simp only [TauCeti.BrauerAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply] }

private theorem brauerTraceAux_two_apply (δ : R) (x : TauCeti.BrauerAlgebra R δ 2) :
    brauerTraceAux δ 2 x = δ * x.coeff (permToBrauer 1) +
      x.coeff (permToBrauer (Equiv.swap (0 : Fin 2) 1)) + x.coeff (capCup (0 : Fin 2) 1) := rfl

private theorem brauerTraceAux_one_apply (δ : R) (x : TauCeti.BrauerAlgebra R δ 1) :
    brauerTraceAux δ 1 x = x.coeff (permToBrauer (1 : Equiv.Perm (Fin 1))) := rfl

private theorem brauerTwo_swap_ne_one :
    permToBrauer (Equiv.swap (0 : Fin 2) 1) ≠ permToBrauer (1 : Equiv.Perm (Fin 2)) :=
  fun h ↦ absurd (DFunLike.congr_fun (permToBrauer_injective 2 h) 0) (by simp)

private theorem brauerTwo_capCup_ne_one :
    capCup (0 : Fin 2) 1 ≠ permToBrauer (1 : Equiv.Perm (Fin 2)) :=
  capCup_ne_permToBrauer (by decide) _

private theorem brauerTwo_capCup_ne_swap :
    capCup (0 : Fin 2) 1 ≠ permToBrauer (Equiv.swap (0 : Fin 2) 1) :=
  capCup_ne_permToBrauer (by decide) _

/-- Truncated BMW Markov trace on the classical Brauer algebra up to `2` strands (`r = 1, z = 0`),
constructed via `bmwToBrauerAlgEquivOfLeTwo`. -/
noncomputable def brauerTwoBMWTrace (δ : R) : BMWMarkovTraceUpTo R 1 0 δ 2 where
  tr m hm := (brauerTraceAux δ m).comp (bmwToBrauerAlgEquivOfLeTwo R δ hm).toLinearMap
  unknotVal := 1
  tr_one _ x := by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, bmwToBrauerAlgEquivOfLeTwo_apply]
    conv_lhs => rw [eq_algebraMap_algEquivOfLeOne le_rfl x]
    rw [AlgHom.commutes, brauerTraceAux_one_apply, PaperLib.BrauerAlgebra.coeff_algebraMap,
      Finsupp.single_eq_same, one_mul]
  tr_mul_comm m hm x y := by simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul,
    PaperLib.BrauerAlgebra.mul_comm_of_le_two hm]
  tr_strandIncl m hm x := by
    rcases m with _ | m; swap; · omega
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, bmwToBrauerAlgEquivOfLeTwo_apply]
    conv_lhs => rw [eq_algebraMap_algEquivOfLeOne (le_refl 1) x]
    conv_rhs => rw [eq_algebraMap_algEquivOfLeOne (le_refl 1) x]
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, brauerTraceAux_two_apply,
      brauerTraceAux_one_apply]
    simp only [PaperLib.BrauerAlgebra.coeff_algebraMap, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne brauerTwo_swap_ne_one,
      Finsupp.single_eq_of_ne brauerTwo_capCup_ne_one, add_zero]
  tr_strandIncl_mul_g m hm x := by
    rcases m with _ | m; swap; · omega
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, bmwToBrauerAlgEquivOfLeTwo_apply,
      map_mul, toBrauerAlgebra_g]
    conv_lhs => rw [eq_algebraMap_algEquivOfLeOne (le_refl 1) x]
    conv_rhs => rw [eq_algebraMap_algEquivOfLeOne (le_refl 1) x]
    have htr : BraidGroup.transposition (n := 2) (Fin.last 0) = Equiv.swap 0 1 := by
      rw [BraidGroup.transposition_eq_swap]; congr 1 <;> exact Fin.ext (by simp)
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, brauerTraceAux_two_apply,
      brauerTraceAux_one_apply, htr]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      TauCeti.BrauerAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      TauCeti.BrauerAlgebra.coeff_of, TauCeti.BrauerAlgebra.coeff_one, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne brauerTwo_swap_ne_one.symm,
      Finsupp.single_eq_of_ne brauerTwo_capCup_ne_swap, Units.val_one, one_mul, mul_zero,
      add_zero, zero_add]
  tr_strandIncl_mul_e m hm x := by
    rcases m with _ | m; swap; · omega
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, bmwToBrauerAlgEquivOfLeTwo_apply,
      map_mul, toBrauerAlgebra_e]
    conv_lhs => rw [eq_algebraMap_algEquivOfLeOne (le_refl 1) x]
    conv_rhs => rw [eq_algebraMap_algEquivOfLeOne (le_refl 1) x]
    have hcc : capCup (BraidGroup.strand (n := 2) (Fin.last 0))
        (BraidGroup.strandSucc (n := 2) (Fin.last 0)) = capCup 0 1 := by
      congr 1 <;> exact Fin.ext (by simp)
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, brauerTraceAux_two_apply,
      brauerTraceAux_one_apply, hcc]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      TauCeti.BrauerAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      TauCeti.BrauerAlgebra.coeff_of, TauCeti.BrauerAlgebra.coeff_one, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne brauerTwo_capCup_ne_one.symm,
      Finsupp.single_eq_of_ne brauerTwo_capCup_ne_swap.symm, mul_zero, add_zero, zero_add, mul_one]

/-- Unknot value of `brauerTwoBMWTrace δ`. -/
@[simp] theorem brauerTwoBMWTrace_unknotVal (δ : R) :
    (brauerTwoBMWTrace δ).unknotVal = 1 := by rw [brauerTwoBMWTrace]

/-- Explicit Brauer-basis formula for `brauerTwoBMWTrace δ` on two strands. -/
theorem brauerTwoBMWTrace_two_apply (δ : R) (x : BMWAlgebra R 1 0 δ 2) :
    (brauerTwoBMWTrace δ).tr 2 le_rfl x =
      δ * (bmwToBrauerAlgEquivOfLeTwo R δ le_rfl x).coeff (permToBrauer 1) +
        (bmwToBrauerAlgEquivOfLeTwo R δ le_rfl x).coeff (permToBrauer (Equiv.swap 0 1)) +
        (bmwToBrauerAlgEquivOfLeTwo R δ le_rfl x).coeff (capCup 0 1) := by
  rw [brauerTwoBMWTrace]; rfl

/-- Every two-strand BMW Markov trace at the classical limit `r = 1, z = 0` is a scalar multiple
of `brauerTwoBMWTrace δ`, proved via `eq_smul_one_add_smul_swap_add_smul_capCup`. -/
theorem eq_brauerTwoBMWTrace_of_le_two (δ : R) (T : BMWMarkovTraceUpTo R 1 0 δ 2)
    (x : BMWAlgebra R 1 0 δ 2) :
    T.tr 2 le_rfl x = T.unknotVal * (brauerTwoBMWTrace δ).tr 2 le_rfl x := by
  set E := bmwToBrauerAlgEquivOfLeTwo R δ (le_refl 2); set y := E x
  have hxy : E.symm y = x := E.symm_apply_apply x
  have hx : x = y.coeff (permToBrauer 1) • (1 : BMWAlgebra R 1 0 δ 2) +
      y.coeff (permToBrauer (Equiv.swap 0 1)) • g (0 : Fin (2 - 1)) +
      y.coeff (capCup 0 1) • e (0 : Fin (2 - 1)) := by
    have hs := congrArg E.symm
      (PaperLib.BrauerAlgebra.eq_smul_one_add_smul_swap_add_smul_capCup y)
    simp only [hxy, map_add, map_smul, map_one, E,
      bmwToBrauerAlgEquivOfLeTwo_symm_of_permToBrauer_swap,
      bmwToBrauerAlgEquivOfLeTwo_symm_of_capCup] at hs; exact hs
  have h1 : (1 : BMWAlgebra R 1 0 δ 2) = strandIncl (1 : BMWAlgebra R 1 0 δ 1) :=
    (map_one strandIncl).symm
  have hg0 : (g (0 : Fin (2 - 1)) : BMWAlgebra R 1 0 δ 2) =
      strandIncl (1 : BMWAlgebra R 1 0 δ 1) * g (Fin.last 0) := by rw [map_one, one_mul]; rfl
  have he0 : (e (0 : Fin (2 - 1)) : BMWAlgebra R 1 0 δ 2) =
      strandIncl (1 : BMWAlgebra R 1 0 δ 1) * e (Fin.last 0) := by rw [map_one, one_mul]; rfl
  have hT1 : T.tr 1 (by omega) (1 : BMWAlgebra R 1 0 δ 1) = T.unknotVal := by
    rw [T.tr_one (by omega), map_one, mul_one]
  conv_lhs => rw [hx]
  rw [map_add, map_add, map_smul, map_smul, map_smul, h1, T.tr_strandIncl, hg0,
    T.tr_strandIncl_mul_g, he0, T.tr_strandIncl_mul_e, hT1, brauerTwoBMWTrace_two_apply]
  simp only [Units.val_one, one_mul, smul_eq_mul, y, E]; ring

private theorem dubrovnikUpTo_two_zpow (δ : R) (m : ℤ) :
    dubrovnikTraceInvUpTo (brauerTwoBMWTrace δ) ⟨1, BraidGroup.sigma 0 ^ m⟩ le_rfl =
      (brauerTwoBMWTrace δ).tr 2 le_rfl
        ((gUnit (0 : Fin (2 - 1)) ^ m : (BMWAlgebra R 1 0 δ 2)ˣ) : BMWAlgebra R 1 0 δ 2) := by
  rw [dubrovnikTraceInvUpTo_def]; simp only [map_zpow, braidHom_sigma, inv_one, one_zpow, one_smul]

/-- On the classical two-strand Brauer trace, the `m`-th power of `σ₀` evaluates to `δ` for
even `m` and `1` for odd `m`. -/
theorem dubrovnikTraceInvUpTo_brauerTwoBMWTrace_sigma_zpow (δ : R) (m : ℤ) :
    dubrovnikTraceInvUpTo (brauerTwoBMWTrace δ) ⟨1, BraidGroup.sigma 0 ^ m⟩ le_rfl =
      if Even m then δ else 1 := by
  have hgu2z : (gUnit (0 : Fin (2 - 1)) : (BMWAlgebra R 1 0 δ 2)ˣ) ^ (2 : ℤ) = 1 := by
    exact_mod_cast (Units.ext <| by simp [sq, g_mul_self] :
      (gUnit (0 : Fin (2 - 1)) : (BMWAlgebra R 1 0 δ 2)ˣ) ^ 2 = 1)
  rw [dubrovnikUpTo_two_zpow]
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
  · simp only [show (gUnit (0 : Fin (2 - 1)) : (BMWAlgebra R 1 0 δ 2)ˣ) ^ (2 * k) = 1 by
        rw [zpow_mul, hgu2z, one_zpow], Units.val_one, show Even (2 * k) from ⟨k, by ring⟩,
      ↓reduceIte, brauerTwoBMWTrace_two_apply, map_one, TauCeti.BrauerAlgebra.coeff_one,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne brauerTwo_swap_ne_one,
      Finsupp.single_eq_of_ne brauerTwo_capCup_ne_one, mul_one, add_zero]
  · have htr : BraidGroup.transposition (n := 2) (0 : Fin (2 - 1)) = Equiv.swap 0 1 := by
      rw [BraidGroup.transposition_eq_swap]; congr 1 <;> exact Fin.ext (by simp)
    simp only [show (gUnit (0 : Fin (2 - 1)) : (BMWAlgebra R 1 0 δ 2)ˣ) ^ (2 * k + 1) =
        gUnit 0 by rw [zpow_add, zpow_mul, hgu2z, one_zpow, one_mul, zpow_one],
      gUnit_val, Int.not_even_iff_odd.mpr ⟨k, rfl⟩, ↓reduceIte, brauerTwoBMWTrace_two_apply,
      bmwToBrauerAlgEquivOfLeTwo_apply, toBrauerAlgebra_g, htr, TauCeti.BrauerAlgebra.coeff_of,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne brauerTwo_swap_ne_one.symm,
      Finsupp.single_eq_of_ne brauerTwo_capCup_ne_swap, mul_zero, zero_add, add_zero]

/-- Recursive `(1, g₀, e₀)` coefficients of `g₀ ^ n` for `n : ℕ` in `BMWAlgebra R r z δ 2`. -/
def twoStrandCoeffNat (r : Rˣ) (z : R) : ℕ → R × R × R
  | 0 => (1, 0, 0)
  | n + 1 => let (α, β, γ) := twoStrandCoeffNat r z n
             (β, α + z * β, ((r⁻¹ : Rˣ) : R) * (γ - z * β))

/-- Base value of `twoStrandCoeffNat` at `0`. -/
@[simp] theorem twoStrandCoeffNat_zero (r : Rˣ) (z : R) :
    twoStrandCoeffNat r z 0 = (1, 0, 0) := by rw [twoStrandCoeffNat]

/-- Recursive `(1, g₀, e₀)` coefficients of `g₀⁻¹ ^ n` for `n : ℕ` in `BMWAlgebra R r z δ 2`. -/
def twoStrandCoeffNegNat (r : Rˣ) (z : R) : ℕ → R × R × R
  | 0 => (1, 0, 0)
  | n + 1 => let (α, β, γ) := twoStrandCoeffNegNat r z n
             (β - z * α, α, z * α + (r : R) * γ)

/-- Base value of `twoStrandCoeffNegNat` at `0`. -/
@[simp] theorem twoStrandCoeffNegNat_zero (r : Rˣ) (z : R) :
    twoStrandCoeffNegNat r z 0 = (1, 0, 0) := by rw [twoStrandCoeffNegNat]

/-- Closed-form `(1, g₀, e₀)` coefficients of `(gUnit 0) ^ m` for `m : ℤ`
in `BMWAlgebra R r z δ 2`. -/
def twoStrandCoeff (r : Rˣ) (z : R) : ℤ → R × R × R
  | Int.ofNat n => twoStrandCoeffNat r z n
  | Int.negSucc n => twoStrandCoeffNegNat r z (n + 1)

/-- Nonnegative-integer evaluation of `twoStrandCoeff`. -/
@[simp] theorem twoStrandCoeff_ofNat (r : Rˣ) (z : R) (n : ℕ) :
    twoStrandCoeff r z (n : ℤ) = twoStrandCoeffNat r z n := by
  rw [← Int.ofNat_eq_natCast, twoStrandCoeff]

/-- Negative-integer evaluation of `twoStrandCoeff`. -/
@[simp] theorem twoStrandCoeff_negSucc (r : Rˣ) (z : R) (n : ℕ) :
    twoStrandCoeff r z (Int.negSucc n) = twoStrandCoeffNegNat r z (n + 1) := by rw [twoStrandCoeff]

/-- Expansion of `(gUnit 0) ^ n` in `{1, g₀, e₀}` of `BMWAlgebra R r z δ 2` for `n : ℕ`. -/
theorem gUnit_pow_two (r : Rˣ) (z δ : R) (n : ℕ) :
    ((gUnit (0 : Fin (2 - 1)) ^ n : (BMWAlgebra R r z δ 2)ˣ) : BMWAlgebra R r z δ 2) =
      (twoStrandCoeffNat r z n).1 • 1 + (twoStrandCoeffNat r z n).2.1 • g 0 +
        (twoStrandCoeffNat r z n).2.2 • e 0 := by
  induction n with
  | zero => simp [twoStrandCoeffNat]
  | succ n ih => rw [pow_succ, Units.val_mul, gUnit_val, ih, twoStrandCoeffNat]
                 rcases twoStrandCoeffNat r z n with ⟨α, β, γ⟩
                 simp only [add_mul, smul_mul_assoc, one_mul, g_mul_self, e_mul_g, smul_add,
                   smul_sub, smul_smul]; module

/-- Expansion of `(gUnit 0)⁻¹ ^ n` in `{1, g₀, e₀}` of `BMWAlgebra R r z δ 2` for `n : ℕ`. -/
theorem gUnit_inv_pow_two {r : Rˣ} {z δ : R}
    (hδ : z * (δ - 1) = (r : R) - ((r⁻¹ : Rˣ) : R)) (n : ℕ) :
    (((gUnit (0 : Fin (2 - 1)))⁻¹ ^ n : (BMWAlgebra R r z δ 2)ˣ) : BMWAlgebra R r z δ 2) =
      (twoStrandCoeffNegNat r z n).1 • 1 + (twoStrandCoeffNegNat r z n).2.1 • g 0 +
        (twoStrandCoeffNegNat r z n).2.2 • e 0 := by
  induction n with
  | zero => simp [twoStrandCoeffNegNat]
  | succ n ih => rw [pow_succ, Units.val_mul, gUnit_inv_val, ih, twoStrandCoeffNegNat]
                 rcases twoStrandCoeffNegNat r z n with ⟨α, β, γ⟩
                 rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul,
                   g_mul_gInv, e_mul_gInv hδ, gInv_def]; simp only [smul_sub, smul_smul]; module

/-- Closed-form decomposition of `(gUnit 0) ^ m` in `{1, g₀, e₀}` of `BMWAlgebra R r z δ 2`. -/
theorem gUnit_zpow_two {r : Rˣ} {z δ : R}
    (hδ : z * (δ - 1) = (r : R) - ((r⁻¹ : Rˣ) : R)) (m : ℤ) :
    ((gUnit (0 : Fin (2 - 1)) ^ m : (BMWAlgebra R r z δ 2)ˣ) : BMWAlgebra R r z δ 2) =
      (twoStrandCoeff r z m).1 • 1 + (twoStrandCoeff r z m).2.1 • g 0 +
        (twoStrandCoeff r z m).2.2 • e 0 := by
  cases m with
  | ofNat n => simpa [twoStrandCoeff] using gUnit_pow_two r z δ n
  | negSucc n => simpa [twoStrandCoeff, zpow_negSucc, inv_pow] using gUnit_inv_pow_two hδ (n + 1)

/-- Closed-form evaluation of any `BMWMarkovTraceUpTo` of depth `≥ 2` on `T(2, m)`. -/
theorem dubrovnikTraceInvUpTo_twoStrand {r : Rˣ} {z δ : R} {N : ℕ} (hN : 2 ≤ N)
    (T : BMWMarkovTraceUpTo R r z δ N) (hδ : z * (δ - 1) = (r : R) - ((r⁻¹ : Rˣ) : R)) (m : ℤ) :
    dubrovnikTraceInvUpTo T ⟨1, BraidGroup.sigma 0 ^ m⟩ hN = ((r⁻¹ : Rˣ) ^ m : Rˣ) •
      (((twoStrandCoeff r z m).1 * δ + (twoStrandCoeff r z m).2.1 * (r : R) +
        (twoStrandCoeff r z m).2.2) * T.unknotVal) := by
  have h1 : (1 : BMWAlgebra R r z δ 2) = strandIncl (1 : BMWAlgebra R r z δ 1) :=
    (map_one strandIncl).symm
  have hg0 : (g (0 : Fin (2 - 1)) : BMWAlgebra R r z δ 2) =
      strandIncl (1 : BMWAlgebra R r z δ 1) * g (Fin.last 0) := by rw [map_one, one_mul]; rfl
  have he0 : (e (0 : Fin (2 - 1)) : BMWAlgebra R r z δ 2) =
      strandIncl (1 : BMWAlgebra R r z δ 1) * e (Fin.last 0) := by rw [map_one, one_mul]; rfl
  have hT1 : T.tr 1 (by omega) (1 : BMWAlgebra R r z δ 1) = T.unknotVal := by
    rw [T.tr_one (by omega), map_one, mul_one]
  rw [dubrovnikTraceInvUpTo_def]
  simp only [map_zpow, BraidGroup.exponentSum_sigma, toAdd_zpow, toAdd_ofAdd, smul_eq_mul,
    mul_one, braidHom_sigma, gUnit_zpow_two hδ m, map_add, map_smul, h1,
    T.tr_strandIncl (m := 0) hN, hg0, T.tr_strandIncl_mul_g (m := 0) hN, he0,
    T.tr_strandIncl_mul_e (m := 0) hN, hT1, Units.smul_def]
  ring

open LaurentPolynomial

private noncomputable def kauffmanTwoStrandNat : ℕ → LaurentPolynomial (ℤ[T;T⁻¹])
  | 0 => (T 1 + T (-1)) * C (T (-1)) - 1
  | 1 => 1
  | n + 2 => -(T (-2)) * kauffmanTwoStrandNat n + C (T 1) * T (-1) * kauffmanTwoStrandNat (n + 1) +
      C (T 1) * T (-(2 * (n : ℤ) + 3))

/-- Universal two-variable Kauffman Laurent polynomial of two-strand torus links `T(2, m)` in
`LaurentPolynomial (ℤ[T;T⁻¹])` (outer `T` is `a`, inner `T` is `z`). -/
noncomputable def kauffmanTwoStrand (m : ℤ) : LaurentPolynomial (ℤ[T;T⁻¹]) :=
  if 0 ≤ m then kauffmanTwoStrandNat m.toNat else invert (kauffmanTwoStrandNat (-m).toNat)

/-- Evaluation of `kauffmanTwoStrand` on the two-component unlink `T(2, 0)`. -/
theorem kauffmanTwoStrand_zero :
    kauffmanTwoStrand 0 = (T 1 + T (-1)) * C (T (-1)) - 1 := by
  rw [kauffmanTwoStrand]; simp [kauffmanTwoStrandNat]

/-- Evaluation of `kauffmanTwoStrand` on the unknot `T(2, 1)`. -/
theorem kauffmanTwoStrand_one : kauffmanTwoStrand 1 = 1 := by
  rw [kauffmanTwoStrand]; simp [kauffmanTwoStrandNat]

private theorem laurent_T_mul {S : Type*} [CommRing S] (a b : ℤ) :
    (T a : LaurentPolynomial S) * T b = T (a + b) := (T_add a b).symm

/-- Evaluation of `kauffmanTwoStrand` on the Hopf link `T(2, 2)`. -/
theorem kauffmanTwoStrand_two : kauffmanTwoStrand 2 =
    T (-2) - (T (-1) + T (-3)) * C (T (-1)) + (T (-1) + T (-3)) * C (T 1) := by
  simp only [kauffmanTwoStrand, show (0 : ℤ) ≤ 2 by omega, ↓reduceIte,
    show (2 : ℤ).toNat = 2 by rfl, kauffmanTwoStrandNat,
    show (-(2 * ((0 : ℕ) : ℤ) + 3) : ℤ) = -3 by norm_num]
  rw [show -(T (-2) : LaurentPolynomial (ℤ[T;T⁻¹])) * ((T 1 + T (-1)) * C (T (-1)) - 1) +
      C (T 1) * T (-1) * 1 + C (T 1) * T (-3) = T (-2) - (T (-2) * T 1 + T (-2) * T (-1)) *
      C (T (-1)) + (T (-1) + T (-3)) * C (T 1) by ring]
  simp only [laurent_T_mul]; norm_num

/-- Evaluation of `kauffmanTwoStrand` on the trefoil knot `T(2, 3)`. -/
theorem kauffmanTwoStrand_three : kauffmanTwoStrand 3 =
    C (-2) * T (-2) - T (-4) + (T (-3) + T (-5)) * C (T 1) + (T (-2) + T (-4)) * C (T 2) := by
  have h2 : kauffmanTwoStrandNat 2 = T (-2) - (T (-1) + T (-3)) * C (T (-1)) +
      (T (-1) + T (-3)) * C (T 1) := by simpa [kauffmanTwoStrand] using kauffmanTwoStrand_two
  rw [kauffmanTwoStrand, ite_eq_left_iff.mpr (fun _ ↦ by omega),
    show (3 : ℤ).toNat = 3 from rfl, kauffmanTwoStrandNat, h2,
    show (-(2 * ((1 : ℕ) : ℤ) + 3) : ℤ) = -5 by norm_num]
  rw [show -(T (-2) : LaurentPolynomial (ℤ[T;T⁻¹])) * kauffmanTwoStrandNat 1 +
      C (T 1) * T (-1) * (T (-2) - (T (-1) + T (-3)) * C (T (-1)) + (T (-1) + T (-3)) * C (T 1)) +
      C (T 1) * T (-5) = -T (-2) - (T (-1) * T (-1) + T (-1) * T (-3)) * (C (T 1) * C (T (-1))) +
      (T (-1) * T (-2) + T (-5)) * C (T 1) + (T (-1) * T (-1) + T (-1) * T (-3)) *
      (C (T 1) * C (T 1)) by rw [kauffmanTwoStrandNat]; ring]
  simp only [← map_mul, laurent_T_mul]; norm_num; simp only [map_ofNat]; ring

private theorem pow_g_mul_e_two {r : Rˣ} {z δ : R} (n : ℕ) :
    (g (0 : Fin (2 - 1)) : BMWAlgebra R r z δ 2) ^ n * e 0 = ((r⁻¹ : Rˣ) : R) ^ n • e 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, g_mul_e, smul_smul, ← pow_succ]

private theorem pow_gInv_mul_e_two {r : Rˣ} {z δ : R}
    (hδ : z * (δ - 1) = (r : R) - ((r⁻¹ : Rˣ) : R)) (n : ℕ) :
    (gInv (0 : Fin (2 - 1)) : BMWAlgebra R r z δ 2) ^ n * e 0 = (r : R) ^ n • e 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, gInv_mul_e hδ, smul_smul, ← pow_succ]

private theorem kauffmanTwoStrand_of_dubrovnik_rec {J u zK : Rˣ} (hJ : (J : R) ^ 2 = -1)
    (D F : ℕ → R) (hDF : ∀ m : ℕ, F m = (if Even (m : ℤ) then -1 else 1) * D m)
    (h0 : F 0 = ((u : R) + ((u⁻¹ : Rˣ) : R)) * ((zK⁻¹ : Rˣ) : R) - 1) (h1 : F 1 = 1)
    (hDrec : ∀ k : ℕ, D (k + 2) = ((J : R) * (u : R)) ^ 2 * D k +
      ((J : R) * (zK : R)) * ((J : R) * (u : R)) * D (k + 1) -
        ((J : R) * (zK : R)) * ((J : R) * (u : R)) ^ (2 * k + 3)) (n : ℕ) :
    F n = eval₂ (eval₂ (Int.castRingHom R) zK) u⁻¹ (kauffmanTwoStrandNat n) := by
  have hrec : ∀ k : ℕ, F (k + 2) = -((u : R) ^ 2) * F k +
      (zK : R) * (u : R) * F (k + 1) + (zK : R) * (u : R) ^ (2 * k + 3) := fun k ↦ by
    have hpow : (J : R) ^ (2 * k + 3) = (if Even (k : ℤ) then -1 else 1) * (J : R) := by
      rw [show (J : R) ^ (2 * k + 3) = ((J : R) ^ 2) ^ k * (J : R) ^ 2 * (J : R) by ring, hJ]
      rcases Nat.even_or_odd k with hk | hk
      · have hev : Even (k : ℤ) := by obtain ⟨j, rfl⟩ := hk; exact ⟨j, by omega⟩
        simp only [hev, ↓reduceIte, Even.neg_one_pow hk]; ring
      · have hnod : ¬ Even (k : ℤ) :=
          Int.not_even_iff_odd.mpr (by obtain ⟨j, rfl⟩ := hk; exact ⟨j, by omega⟩)
        simp only [hnod, ↓reduceIte, Odd.neg_one_pow hk]; ring
    have h2k3 : ((J : R) * (zK : R)) * ((J : R) * (u : R)) ^ (2 * k + 3) =
        ((if Even (k : ℤ) then 1 else -1) : R) * (zK : R) * (u : R) ^ (2 * k + 3) := by
      rw [mul_pow, hpow]; by_cases hk : Even (k : ℤ) <;> simp only [hk, ↓reduceIte]
      · linear_combination -(zK : R) * (u : R) ^ (2 * k + 3) * hJ
      · linear_combination (zK : R) * (u : R) ^ (2 * k + 3) * hJ
    have he2 : ∀ x : ℤ, Even (x + 2) ↔ Even x :=
      fun x ↦ ⟨fun ⟨j, hj⟩ ↦ ⟨j - 1, by omega⟩, fun ⟨j, hj⟩ ↦ ⟨j + 1, by omega⟩⟩
    have he1 : ∀ x : ℤ, Even (x + 1) ↔ ¬ Even x := fun x ↦ ⟨fun ⟨j, hj⟩ ⟨m, hm⟩ ↦ by omega,
      fun hnot ↦ let ⟨m, hm⟩ := Int.not_even_iff_odd.mp hnot; ⟨m + 1, by omega⟩⟩
    rw [hDF k, hDF (k + 1), hDF (k + 2), hDrec k, show ((J : R) * (u : R)) ^ 2 = -(u : R) ^ 2 by
      linear_combination (u : R) ^ 2 * hJ, show ((J : R) * (zK : R)) * ((J : R) * (u : R)) =
      -(zK : R) * (u : R) by linear_combination (zK : R) * (u : R) * hJ, h2k3]
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, he2, he1]
    by_cases hk : Even (k : ℤ) <;>
      simp only [hk, ↓reduceIte, not_true_eq_false, not_false_eq_true] <;> ring
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp only [h0, kauffmanTwoStrandNat, map_sub, map_mul, map_add, map_one, eval₂_T, eval₂_C,
        zpow_one, zpow_neg_one, inv_inv]; ring
    · simp only [h1, kauffmanTwoStrandNat, map_one]
    · have hu2 : (((u⁻¹ : Rˣ) ^ (-2 : ℤ) : Rˣ) : R) = (u : R) ^ 2 := by
        rw [zpow_neg, inv_zpow, inv_inv, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast,
          Units.val_pow_eq_pow_val]
      have hu_pow : (((u⁻¹ : Rˣ) ^ (-(2 * (k : ℤ) + 3)) : Rˣ) : R) = (u : R) ^ (2 * k + 3) := by
        rw [zpow_neg, inv_zpow, inv_inv, show (2 * (k : ℤ) + 3) = ((2 * k + 3 : ℕ) : ℤ) by omega,
          zpow_natCast, Units.val_pow_eq_pow_val]
      rw [hrec k, ih k (by omega), ih (k + 1) (by omega), show k + 1 + 1 = k + 2 from rfl]
      simp only [kauffmanTwoStrandNat, map_add, map_neg, map_mul, eval₂_T, eval₂_C,
        zpow_one, zpow_neg_one, inv_inv, hu2, hu_pow]

private theorem dubrovnik_two_zpow {r' : Rˣ} {z' δ' : R} (T : BMWMarkovTrace R r' z' δ')
    (m : ℤ) : dubrovnikTraceInv T ⟨1, BraidGroup.sigma 0 ^ m⟩ = ((r'⁻¹ : Rˣ) ^ m : Rˣ) •
      T.tr 2 ((gUnit (0 : Fin (2 - 1)) ^ m : (BMWAlgebra R r' z' δ' 2)ˣ) :
        BMWAlgebra R r' z' δ' 2) := by
  rw [dubrovnikTraceInv_def]; simp only [map_zpow, BraidGroup.exponentSum_sigma, toAdd_zpow,
    toAdd_ofAdd, zsmul_eq_mul, mul_one, braidHom_sigma]; rfl

private theorem tr_two_e_eq_one {r' : Rˣ} {z' δ' : R} (T : BMWMarkovTrace R r' z' δ')
    (h1 : T.unknotVal = 1) : T.tr 2 (e (0 : Fin (2 - 1))) = 1 := by
  have h0 : (e (0 : Fin (2 - 1)) : BMWAlgebra R r' z' δ' 2) =
      strandIncl (1 : BMWAlgebra R r' z' δ' 1) * e (Fin.last 0) := by rw [map_one, one_mul]; rfl
  rw [h0, T.tr_strandIncl_mul_e, T.tr_one_one, h1]

private theorem kauffmanOfTrace_twoStrand_nat {I : Rˣ} (hI : (I : R) ^ 2 = -1) (a zK : Rˣ)
    (T : BMWMarkovTrace R (I * a) (-(I : R) * (zK : R))
      (1 - ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((zK⁻¹ : Rˣ) : R)))
    (h1 : T.unknotVal = 1) (n : ℕ) :
    kauffmanOfTrace T ⟨1, BraidGroup.sigma 0 ^ (n : ℤ)⟩ =
      eval₂ (eval₂ (Int.castRingHom R) zK) a (kauffmanTwoStrandNat n) := by
  have hIinv : ((I⁻¹ : Rˣ) : R) = -(I : R) := by
    linear_combination ((I⁻¹ : Rˣ) : R) * hI - (I : R) * I.mul_inv
  have he := tr_two_e_eq_one T h1
  have hJsq : ((-I : Rˣ) : R) ^ 2 = -1 := by simp only [Units.val_neg]; linear_combination hI
  let δD : R := 1 - ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((zK⁻¹ : Rˣ) : R)
  let U : R := (((I * a : Rˣ)⁻¹ : Rˣ) : R)
  have hJu : ((-I : Rˣ) : R) * ((a⁻¹ : Rˣ) : R) = U := by
    simp only [U, Units.val_neg, mul_inv_rev, Units.val_mul, hIinv]; ring
  have hf := kauffmanTwoStrand_of_dubrovnik_rec (J := -I) (u := a⁻¹) (zK := zK) hJsq
    (fun m ↦ dubrovnikTraceInv T ⟨1, BraidGroup.sigma 0 ^ (m : ℤ)⟩)
    (fun m ↦ kauffmanOfTrace T ⟨1, BraidGroup.sigma 0 ^ (m : ℤ)⟩)
    (fun m ↦ by rw [kauffmanOfTrace_def, dubrovnikOfTrace_def, card_components_twoStrand_parity])
    (by simp only [Nat.cast_zero, zpow_zero, kauffmanOfTrace_one T h1 1, inv_inv]; ring)
    (by rw [kauffmanOfTrace_def, dubrovnikOfTrace_def, card_components_twoStrand_parity,
          Nat.cast_one, dubrovnik_two_zpow T 1]
        have hg0 : (g (0 : Fin (2 - 1)) : BMWAlgebra R (I * a) (-(I : R) * (zK : R)) δD 2) =
            strandIncl (1 : BMWAlgebra R _ _ _ 1) * g (Fin.last 0) := by rw [map_one, one_mul]; rfl
        simp only [show ¬ Even (1 : ℤ) by decide, ↓reduceIte, zpow_one, gUnit_val,
          Units.smul_def, smul_eq_mul, hg0, T.tr_strandIncl_mul_g, T.tr_one_one, h1, mul_one,
          Units.inv_mul])
    (fun k ↦ by
      rw [hJu, Units.val_neg, dubrovnik_two_zpow T (k + 2 : ℕ), dubrovnik_two_zpow T (k : ℕ),
        dubrovnik_two_zpow T (k + 1 : ℕ)]
      have hg : (g (0 : Fin (2 - 1)) : BMWAlgebra R (I * a) (-(I : R) * (zK : R)) δD 2) ^
            (k + 2) = g 0 ^ k + (-(I : R) * (zK : R)) • g 0 ^ (k + 1) -
            ((-(I : R) * (zK : R)) * U) • (g 0 ^ k * e 0) := by
        rw [pow_add, sq, g_mul_self, mul_sub, mul_add, mul_smul_comm, mul_smul_comm, mul_one,
          ← pow_succ, mul_assoc]
      simp only [zpow_natCast, Units.smul_def, smul_eq_mul, Units.val_pow_eq_pow_val, gUnit_val,
        hg, map_sub, map_add, map_smul, pow_g_mul_e_two]
      rw [he]; ring) n
  simpa only [inv_inv] using hf

private theorem kauffmanOfTrace_twoStrand_neg_nat {I : Rˣ} (hI : (I : R) ^ 2 = -1) (a zK : Rˣ)
    (T : BMWMarkovTrace R (I * a) (-(I : R) * (zK : R))
      (1 - ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((zK⁻¹ : Rˣ) : R)))
    (h1 : T.unknotVal = 1) (n : ℕ) :
    kauffmanOfTrace T ⟨1, BraidGroup.sigma 0 ^ (-(n : ℤ))⟩ =
      eval₂ (eval₂ (Int.castRingHom R) zK) a (invert (kauffmanTwoStrandNat n)) := by
  have hδ : (-(I : R) * (zK : R)) * ((1 - ((a : R) + ((a⁻¹ : Rˣ) : R)) *
      ((zK⁻¹ : Rˣ) : R)) - 1) = ((I * a : Rˣ) : R) - (((I * a : Rˣ)⁻¹ : Rˣ) : R) :=
    kauffmanParam_rel hI a zK
  have he := tr_two_e_eq_one T h1
  let δD : R := 1 - ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((zK⁻¹ : Rˣ) : R)
  let V : R := ((I * a : Rˣ) : R)
  have hinv_eval : ∀ P : LaurentPolynomial (ℤ[T;T⁻¹]), eval₂ (eval₂ (Int.castRingHom R) zK) a
      (invert P) = eval₂ (eval₂ (Int.castRingHom R) zK) a⁻¹ P := fun P ↦ by
    induction P using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T m c => simp only [map_mul, invert_C, invert_T, eval₂_C, eval₂_T, zpow_neg, inv_zpow]
  rw [hinv_eval]
  have hf := kauffmanTwoStrand_of_dubrovnik_rec (J := I) (u := a) (zK := zK) hI
    (fun m ↦ dubrovnikTraceInv T ⟨1, BraidGroup.sigma 0 ^ (-(m : ℤ))⟩)
    (fun m ↦ kauffmanOfTrace T ⟨1, BraidGroup.sigma 0 ^ (-(m : ℤ))⟩)
    (fun m ↦ by
      rw [kauffmanOfTrace_def, dubrovnikOfTrace_def, card_components_twoStrand_parity]
      simp only [even_neg])
    (by simp only [Nat.cast_zero, neg_zero, zpow_zero, kauffmanOfTrace_one T h1 1]; ring)
    (by rw [kauffmanOfTrace_def, dubrovnikOfTrace_def, card_components_twoStrand_parity,
          Nat.cast_one, dubrovnik_two_zpow T (-1)]
        have he0 : (gInv (0 : Fin (2 - 1)) : BMWAlgebra R (I * a) (-(I : R) * (zK : R)) δD 2) =
            strandIncl (1 : BMWAlgebra R _ _ _ 1) * gInv (Fin.last 0) := by
          rw [map_one, one_mul]; rfl
        simp only [show ¬ Even (-1 : ℤ) by decide, ↓reduceIte, zpow_neg_one, inv_inv,
          gUnit_inv_val, Units.smul_def, smul_eq_mul, he0, T.tr_strandIncl_mul_gInv, T.tr_one_one,
          h1, mul_one, Units.mul_inv])
    (fun k ↦ by
      rw [show (I : R) * (a : R) = V from rfl, dubrovnik_two_zpow T (-(k + 2 : ℕ)),
        dubrovnik_two_zpow T (-(k : ℕ)), dubrovnik_two_zpow T (-(k + 1 : ℕ))]
      have hg : (gInv (0 : Fin (2 - 1)) : BMWAlgebra R (I * a) (-(I : R) * (zK : R)) δD 2) ^
            (k + 2) = gInv 0 ^ k - (-(I : R) * (zK : R)) • gInv 0 ^ (k + 1) +
            ((-(I : R) * (zK : R)) * V) • (gInv 0 ^ k * e 0) := by
        rw [pow_add, sq, gInv_mul_self hδ, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_one,
          ← pow_succ, mul_assoc]
      simp only [zpow_neg, zpow_natCast, inv_inv, ← inv_pow, Units.smul_def, smul_eq_mul,
        Units.val_pow_eq_pow_val, gUnit_inv_val, hg, map_add, map_sub, map_smul,
        pow_gInv_mul_e_two hδ]
      rw [he]; ring) n
  exact hf

/-- Closed-form identification of `kauffmanOfTrace` with `kauffmanTwoStrand` on all two-strand
torus links `T(2, m)` for `m : ℤ`. -/
theorem kauffmanOfTrace_twoStrand {I : Rˣ} (hI : (I : R) ^ 2 = -1) (a zK : Rˣ)
    (T : BMWMarkovTrace R (I * a) (-(I : R) * (zK : R))
      (1 - ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((zK⁻¹ : Rˣ) : R)))
    (h1 : T.unknotVal = 1) (m : ℤ) : kauffmanOfTrace T ⟨1, BraidGroup.sigma 0 ^ m⟩ =
      eval₂ (eval₂ (Int.castRingHom R) zK) a (kauffmanTwoStrand m) := by
  rw [kauffmanTwoStrand]; split_ifs with hm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    simpa only [Int.toNat_natCast] using kauffmanOfTrace_twoStrand_nat hI a zK T h1 n
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    rw [show m = -(n : ℤ) by omega, neg_neg, Int.toNat_natCast]
    exact kauffmanOfTrace_twoStrand_neg_nat hI a zK T h1 n

end BrauerTwoAndTwoStrand

section BrandtQAndMainTheorem

open BMWAlgebra LaurentPolynomial

variable {R : Type*} [CommRing R]

private theorem kauffmanOfTrace_twoStrand_of_eq {I : Rˣ} (hI : (I : R) ^ 2 = -1) (a zK : Rˣ)
    {r' : Rˣ} {z' δ' : R} (hr : r' = I * a) (hz : z' = -(I : R) * (zK : R))
    (hδ : δ' = 1 - ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((zK⁻¹ : Rˣ) : R))
    (T : BMWMarkovTrace R r' z' δ') (h1 : T.unknotVal = 1) (m : ℤ) :
    kauffmanOfTrace T ⟨1, BraidGroup.sigma 0 ^ m⟩ =
      eval₂ (eval₂ (Int.castRingHom R) zK) a (kauffmanTwoStrand m) := by
  subst hr; subst hz; subst hδ; exact kauffmanOfTrace_twoStrand hI a zK T h1 m

private theorem jonesTrace_of_sq_add_inv_sq_eq_one {A : Rˣ}
    (hA : (A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2 = 1) (β : MarkovBraid) :
    β.jonesTrace A = -((-1 : R) ^ (Nat.card β.Components - 1)) := by
  refine congrFun (MarkovBraid.eq_of_skein (R := R) (M := R) (A ^ 4)
    (((A⁻¹ : Rˣ) : R) ^ 2 - (A : R) ^ 2) (-1) (F := fun γ ↦ γ.jonesTrace A)
    (G := fun γ ↦ -((-1 : R) ^ (Nat.card γ.Components - 1))) (fun _ _ h ↦ h.jonesTrace_eq A)
    (fun _ _ h ↦ by rw [card_components_eq_of_markovEquiv h])
    (fun n c i ↦ by simpa using MarkovBraid.jonesTrace_skein A 1 c i) (fun n c i ↦ ?_)
    (fun n b ↦ by
      rw [MarkovBraid.jonesTrace_strandIncl, TemperleyLieb.jonesDelta_def, hA, smul_eq_mul])
    (fun n b ↦ by rw [neg_one_pow_card_components_strandIncl_sub_one, smul_eq_mul]; ring)
    (by rw [MarkovBraid.jonesTrace_one_strand, TemperleyLieb.jonesDelta_def, hA,
      card_components_one, Nat.sub_self, pow_zero])) β
  have h4 : (A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4 = (A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    calc (A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4
        = ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) := by ring
      _ = (A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by rw [hA, mul_one]
  have hA4inv : (((A ^ 4 : Rˣ)⁻¹ : Rˣ) : R) = ((A⁻¹ : Rˣ) : R) ^ 4 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  have hc_inv : Nat.card (⟨n, (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ : MarkovBraid).Components =
      Nat.card (⟨n, BraidGroup.sigma (n := n + 1) i * c⟩ : MarkovBraid).Components := by
    simpa only [one_mul] using (card_components_mul_sigma_mul_eq_mul_sigma_inv_mul 1 c i).symm
  have hp := neg_one_pow_card_components_sigma_mul_sub_one (R := R) 1 c i
  simp only [one_mul] at hp; simp only [smul_eq_mul, Units.val_pow_eq_pow_val, hA4inv, hc_inv, hp]
  linear_combination ((-1 : R) ^ (Nat.card (⟨n, c⟩ : MarkovBraid).Components - 1)) * h4

/-- **Brandt–Lickorish–Millett–Ho `Q`-polynomial specialization** at `a = 1`:
1. Given `I, z : Rˣ` with `I ^ 2 = -1` and a normalized `BMWMarkovTrace` at `r = I`, `z_D = -I * z`,
   `δ_D = 1 - 2 * z⁻¹`, `kauffmanOfTrace T` satisfies the `Q`-polynomial axioms (unknot `= 1`,
   unlink scaling `2 * z⁻¹ - 1`, Hopf link `2 * z + 1 - 2 * z⁻¹`, and
   trefoil `2 * z ^ 2 + 2 * z - 3`).
2. At a primitive sixth root (`A = -I * B` with `B ^ 2 - B + 1 = 0`), `tlBMWTrace A` has
   parameters `r = I`, `z_D = -I`, `δ_D = -1 = 1 - 2 * 1⁻¹`, satisfies
   `kauffmanOfTrace (tlBMWTrace A) β = -1`, and evaluates
   `(-1) ^ (c - 1) * V_w(A⁻²) = 1` for every braid word `w`. -/
theorem brandtQSpecialization :
    (∀ (I z : Rˣ) (_ : (I : R) ^ 2 = -1)
        (T : BMWMarkovTrace R I (-(I : R) * (z : R)) (1 - 2 * ((z⁻¹ : Rˣ) : R))),
        T.unknotVal = 1 →
        kauffmanOfTrace T ⟨0, 1⟩ = 1 ∧
        (∀ (n : ℕ) (b : BraidGroup (n + 1)),
          kauffmanOfTrace T ⟨n + 1, BraidGroup.strandIncl b⟩ =
            (2 * ((z⁻¹ : Rˣ) : R) - 1) * kauffmanOfTrace T ⟨n, b⟩) ∧
        kauffmanOfTrace T ⟨1, BraidGroup.sigma 0 ^ 2⟩ = 2 * (z : R) + 1 - 2 * ((z⁻¹ : Rˣ) : R) ∧
        kauffmanOfTrace T ⟨1, BraidGroup.sigma 0 ^ 3⟩ = 2 * (z : R) ^ 2 + 2 * (z : R) - 3) ∧
      (∀ (I B : Rˣ) (_ : (I : R) ^ 2 = -1) (_ : (B : R) ^ 2 - B + 1 = 0),
        let A : Rˣ := -I * B
        (-A ^ 3 : Rˣ) = I ∧ ((A : R) - ((A⁻¹ : Rˣ) : R)) = -(I : R) ∧
        -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) = -1 ∧
        (∀ β : MarkovBraid,
          (-1 : R) ^ (Nat.card β.Components - 1) * β.jonesTrace A = -1 ∧
          kauffmanOfTrace (tlBMWTrace A) β = -1) ∧
        (∀ (n : ℕ) (w : BraidWord (n + 1)),
          (-1 : R) ^ (Nat.card (⟨n, w.toBraid⟩ : MarkovBraid).Components - 1) *
            eval₂ (Int.castRingHom R) (A⁻¹ ^ 2) w.closure.jonesPolynomial = 1)) := by
  constructor
  · intro I z hI T h1
    have hr : I = I * 1 := (mul_one I).symm
    have hδ : (1 - 2 * ((z⁻¹ : Rˣ) : R)) =
        1 - ((1 : R) + (((1 : Rˣ)⁻¹ : Rˣ) : R)) * ((z⁻¹ : Rˣ) : R) := by
      simp only [inv_one, Units.val_one]; ring
    refine ⟨kauffmanOfTrace_one_strand T h1 1, fun n b ↦ ?_, ?_, ?_⟩
    · rw [kauffmanOfTrace_strandIncl]; ring
    · have h2 := kauffmanOfTrace_twoStrand_of_eq hI 1 z hr rfl hδ T h1 2
      conv_lhs at h2 => rw [← show ((2 : ℕ) : ℤ) = 2 from rfl, zpow_natCast]
      rw [h2, kauffmanTwoStrand_two]
      simp only [map_add, map_sub, map_mul, eval₂_T, eval₂_C, one_zpow, Units.val_one, zpow_one,
        zpow_neg_one, inv_one]; ring
    · have h3 := kauffmanOfTrace_twoStrand_of_eq hI 1 z hr rfl hδ T h1 3
      conv_lhs at h3 => rw [← show ((3 : ℕ) : ℤ) = 3 from rfl, zpow_natCast]
      rw [h3, kauffmanTwoStrand_three]
      simp only [map_add, map_sub, map_mul, eval₂_T, eval₂_C, one_zpow, Units.val_one, zpow_one,
        zpow_two, Units.val_mul, map_neg, map_ofNat]; ring
  · intro I B hI hB A
    have hBinv : ((B⁻¹ : Rˣ) : R) = 1 - (B : R) := by
      linear_combination ((B⁻¹ : Rˣ) : R) * hB + (1 - (B : R)) * B.mul_inv
    have hIinv : ((I⁻¹ : Rˣ) : R) = -(I : R) := by
      linear_combination ((I⁻¹ : Rˣ) : R) * hI - (I : R) * I.mul_inv
    have hA : (A : R) = -(I : R) * (B : R) := by simp [A]
    have hAinv : ((A⁻¹ : Rˣ) : R) = (I : R) * ((B⁻¹ : Rˣ) : R) := by simp [A, hIinv]; ring
    have hr : (-A ^ 3 : Rˣ) = I := by
      apply Units.ext; simp only [Units.val_neg, Units.val_pow_eq_pow_val, hA]
      linear_combination (B : R) ^ 3 * (I : R) * hI - ((B : R) + 1) * (I : R) * hB
    have hz : (A : R) - ((A⁻¹ : Rˣ) : R) = -(I : R) := by rw [hA, hAinv, hBinv]; ring
    have hAsq : (A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2 = 1 := by
      rw [hA, hAinv, hBinv]; linear_combination (2 * (B : R) ^ 2 - 2 * (B : R) + 1) * hI - 2 * hB
    have hδ : -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) = -1 := by rw [hAsq]
    have hj : ∀ β : MarkovBraid, (-1 : R) ^ (Nat.card β.Components - 1) * β.jonesTrace A = -1 ∧
        kauffmanOfTrace (tlBMWTrace A) β = -1 := fun β ↦ by
      have hjt := jonesTrace_of_sq_add_inv_sq_eq_one hAsq β
      have hneg1 : (-1 : R) ^ (Nat.card β.Components - 1) *
          (-1 : R) ^ (Nat.card β.Components - 1) = 1 := by
        rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
      exact ⟨by rw [hjt]; linear_combination -hneg1,
        by rw [kauffmanOfTrace_tlBMWTrace, hjt]; linear_combination -hneg1⟩
    refine ⟨hr, hz, hδ, hj, fun n w ↦ ?_⟩
    have h1 := (hj ⟨n, w.toBraid⟩).1
    rw [BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial, TemperleyLieb.jonesDelta_def,
      hδ] at h1
    linear_combination -h1

/-- **Unified specialization theorem**: the two-variable BMW Kauffman invariant recovers
1. `MarkovBraid.jonesTrace` and `w.closure.jonesPolynomial` via `tlBMWTrace`;
2. its square via `so4BMWTrace`;
3. the classical two-strand Brauer trace limit (`brauerTwoBMWTrace`);
4. the Brandt–Lickorish–Millett–Ho `Q`-polynomial (`a = 1`) and primitive sixth-root identity;
5. the closed-form two-strand torus link polynomials `kauffmanTwoStrand`. -/
theorem kauffmanTwoVar_specializesTo_jonesBrandtQPoly :
    (∀ (A : Rˣ) (β : MarkovBraid),
        dubrovnikTraceInv (tlBMWTrace A) β = β.jonesTrace A ∧
        kauffmanOfTrace (tlBMWTrace A) β =
          (-1 : R) ^ (Nat.card β.Components - 1) * β.jonesTrace A) ∧
      (∀ (A : Rˣ) {n : ℕ} (w : BraidWord (n + 1)),
        dubrovnikTraceInv (tlBMWTrace A) ⟨n, w.toBraid⟩ =
          TemperleyLieb.jonesDelta A *
            eval₂ (Int.castRingHom R) (A⁻¹ ^ 2) w.closure.jonesPolynomial ∧
        kauffmanOfTrace (tlBMWTrace A) ⟨n, w.toBraid⟩ =
          TemperleyLieb.jonesDelta A *
            eval₂ (Int.castRingHom R) (-A⁻¹ ^ 2) w.closure.jonesPolynomial) ∧
      (∀ (A : Rˣ) (β : MarkovBraid),
        dubrovnikTraceInv (so4BMWTrace A) β = (dubrovnikTraceInv (tlBMWTrace A) β) ^ 2) ∧
      (∀ (δ : R) (m : ℤ),
        dubrovnikTraceInvUpTo (brauerTwoBMWTrace δ) ⟨1, BraidGroup.sigma 0 ^ m⟩ le_rfl =
          if Even m then δ else 1) ∧
      (∀ (δ : R) (T : BMWMarkovTraceUpTo R 1 0 δ 2) (x : BMWAlgebra R 1 0 δ 2),
        T.tr 2 le_rfl x = T.unknotVal * (brauerTwoBMWTrace δ).tr 2 le_rfl x) ∧
      (((∀ (I z : Rˣ) (_ : (I : R) ^ 2 = -1)
            (T : BMWMarkovTrace R I (-(I : R) * (z : R)) (1 - 2 * ((z⁻¹ : Rˣ) : R))),
            T.unknotVal = 1 →
            kauffmanOfTrace T ⟨0, 1⟩ = 1 ∧
            (∀ (n : ℕ) (b : BraidGroup (n + 1)),
              kauffmanOfTrace T ⟨n + 1, BraidGroup.strandIncl b⟩ =
                (2 * ((z⁻¹ : Rˣ) : R) - 1) * kauffmanOfTrace T ⟨n, b⟩) ∧
            kauffmanOfTrace T ⟨1, BraidGroup.sigma 0 ^ 2⟩ =
              2 * (z : R) + 1 - 2 * ((z⁻¹ : Rˣ) : R) ∧
            kauffmanOfTrace T ⟨1, BraidGroup.sigma 0 ^ 3⟩ =
              2 * (z : R) ^ 2 + 2 * (z : R) - 3) ∧
          (∀ (I B : Rˣ) (_ : (I : R) ^ 2 = -1) (_ : (B : R) ^ 2 - B + 1 = 0),
            ∀ (n : ℕ) (w : BraidWord (n + 1)),
              (-1 : R) ^ (Nat.card (⟨n, w.toBraid⟩ : MarkovBraid).Components - 1) *
                eval₂ (Int.castRingHom R) ((-I * B)⁻¹ ^ 2) w.closure.jonesPolynomial = 1)) ∧
        (∀ (I a zK : Rˣ) (_ : (I : R) ^ 2 = -1)
            (T : BMWMarkovTrace R (I * a) (-(I : R) * (zK : R))
              (1 - ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((zK⁻¹ : Rˣ) : R))),
            T.unknotVal = 1 → ∀ m : ℤ,
              kauffmanOfTrace T ⟨1, BraidGroup.sigma 0 ^ m⟩ =
                eval₂ (eval₂ (Int.castRingHom R) zK) a (kauffmanTwoStrand m))) :=
  ⟨fun A β ↦ ⟨dubrovnikTraceInv_tlBMWTrace A β, kauffmanOfTrace_tlBMWTrace A β⟩,
    fun A _ w ↦ ⟨dubrovnikTraceInv_tlBMWTrace_braidWord A w,
      kauffmanOfTrace_tlBMWTrace_braidWord A w⟩,
    dubrovnikTraceInv_so4BMWTrace, dubrovnikTraceInvUpTo_brauerTwoBMWTrace_sigma_zpow,
    eq_brauerTwoBMWTrace_of_le_two,
    ⟨⟨brandtQSpecialization.1,
        fun _I B hI hB n w ↦ (brandtQSpecialization.2 _I B hI hB).2.2.2.2 n w⟩,
      fun _I a zK hI T h1 m ↦ kauffmanOfTrace_twoStrand hI a zK T h1 m⟩⟩

/-- Concrete non-degenerate rational witnesses of `tlBMWTrace`, `so4BMWTrace`, and
`brauerTwoBMWTrace` on the trefoil `⟨1, σ₀ ^ 3⟩`, Hopf link `⟨1, σ₀ ^ 2⟩`, and two-unlink
`⟨1, 1⟩`. -/
private theorem trefoil_hopf_twoUnlink_rat_witness :
    let A : ℚˣ := Units.mk0 2 (by norm_num)
    let trefoil : MarkovBraid := ⟨1, BraidGroup.sigma 0 ^ 3⟩
    let hopf : MarkovBraid := ⟨1, BraidGroup.sigma 0 ^ 2⟩
    let twoUnlink : MarkovBraid := ⟨1, 1⟩
    dubrovnikTraceInv (tlBMWTrace A) trefoil = (-17 / 4 : ℚ) * (1 / 16 + 1 / 4096 - 1 / 65536) ∧
      dubrovnikTraceInv (tlBMWTrace A) hopf = (-17 / 4 : ℚ) * (-1 / 4 - 1 / 1024) ∧
      dubrovnikTraceInv (tlBMWTrace A) twoUnlink = (-17 / 4 : ℚ) ^ 2 ∧
      dubrovnikTraceInv (so4BMWTrace A) trefoil = (dubrovnikTraceInv (tlBMWTrace A) trefoil) ^ 2 ∧
      dubrovnikTraceInvUpTo (brauerTwoBMWTrace (5 : ℚ)) trefoil le_rfl = 1 ∧
      dubrovnikTraceInvUpTo (brauerTwoBMWTrace (5 : ℚ)) hopf le_rfl = 5 ∧
      dubrovnikTraceInvUpTo (brauerTwoBMWTrace (5 : ℚ)) twoUnlink le_rfl = 5 ∧
      dubrovnikTraceInv (tlBMWTrace A) trefoil ≠ dubrovnikTraceInv (tlBMWTrace A) hopf ∧
      dubrovnikTraceInv (tlBMWTrace A) hopf ≠ dubrovnikTraceInv (tlBMWTrace A) twoUnlink := by
  let A : ℚˣ := Units.mk0 2 (by norm_num)
  let trefoil : MarkovBraid := ⟨1, BraidGroup.sigma 0 ^ 3⟩
  let hopf : MarkovBraid := ⟨1, BraidGroup.sigma 0 ^ 2⟩
  let twoUnlink : MarkovBraid := ⟨1, 1⟩
  have htre : dubrovnikTraceInv (tlBMWTrace A) trefoil =
      (-17 / 4 : ℚ) * (1 / 16 + 1 / 4096 - 1 / 65536) := by
    rw [dubrovnikTraceInv_tlBMWTrace, MarkovBraid.jonesTrace_sigma_pow_three,
      TemperleyLieb.jonesDelta_def]; norm_num [A]
  have hhopf : dubrovnikTraceInv (tlBMWTrace A) hopf = (-17 / 4 : ℚ) * (-1 / 4 - 1 / 1024) := by
    have hδ_tl : ((A : ℚ) - ((A⁻¹ : ℚˣ) : ℚ)) * (-((A : ℚ) ^ 2 + ((A⁻¹ : ℚˣ) : ℚ) ^ 2) - 1) =
        ((-A ^ 3 : ℚˣ) : ℚ) - (((-A ^ 3 : ℚˣ)⁻¹ : ℚˣ) : ℚ) := by
      simp only [Units.val_neg, Units.val_pow_eq_pow_val, inv_neg, ← inv_pow]; norm_num [A]
    have h2 := dubrovnikTraceInvUpTo_twoStrand le_rfl ((tlBMWTrace A).toUpTo 2) hδ_tl 2
    conv_lhs at h2 => rw [← show ((2 : ℕ) : ℤ) = 2 from rfl, zpow_natCast]
    rw [← dubrovnikTraceInv_toUpTo (tlBMWTrace A) 2 hopf le_rfl]
    change dubrovnikTraceInvUpTo ((tlBMWTrace A).toUpTo 2) ⟨1, BraidGroup.sigma 0 ^ 2⟩ le_rfl = _
    rw [h2]; simp only [BMWMarkovTrace.toUpTo_unknotVal, tlBMWTrace_unknotVal,
      TemperleyLieb.jonesDelta_def, twoStrandCoeff, twoStrandCoeffNat, Units.smul_def, smul_eq_mul]
    norm_num [A]
  have hun : dubrovnikTraceInv (tlBMWTrace A) twoUnlink = (-17 / 4 : ℚ) ^ 2 := by
    rw [dubrovnikTraceInv_one, tlBMWTrace_unknotVal, TemperleyLieb.jonesDelta_def]; norm_num [A]
  refine ⟨htre, hhopf, hun, dubrovnikTraceInv_so4BMWTrace A trefoil,
    by simpa [trefoil, show ¬ Even (3 : ℤ) by decide] using
      dubrovnikTraceInvUpTo_brauerTwoBMWTrace_sigma_zpow (5 : ℚ) 3,
    by simpa [hopf, show Even (2 : ℤ) by decide] using
      dubrovnikTraceInvUpTo_brauerTwoBMWTrace_sigma_zpow (5 : ℚ) 2,
    by simpa [twoUnlink, show Even (0 : ℤ) by decide] using
      dubrovnikTraceInvUpTo_brauerTwoBMWTrace_sigma_zpow (5 : ℚ) 0,
    by rw [htre, hhopf]; norm_num, by rw [hhopf, hun]; norm_num⟩

/-- Concrete normalized (`T.unknotVal = 1`) rational witnesses via `(tlBMWTrace A).normalize` and
`(so4BMWTrace A).normalize` at `A = 2`, establishing unknot normalization `1` and non-trivial
trefoil and Hopf link values. -/
private theorem normalized_tl_so4_rat_witness :
    let A : ℚˣ := Units.mk0 2 (by norm_num)
    let u : ℚˣ := Units.mk0 (-17 / 4) (by norm_num)
    let huTL : (u : ℚ) = (tlBMWTrace A).unknotVal := by
      rw [tlBMWTrace_unknotVal, TemperleyLieb.jonesDelta_def]; norm_num [A, u]
    let huSO4 : ((u ^ 2 : ℚˣ) : ℚ) = (so4BMWTrace A).unknotVal := by
      rw [so4BMWTrace_unknotVal]; norm_num [A, u]
    let T_TL := (tlBMWTrace A).normalize u huTL
    let T_SO4 := (so4BMWTrace A).normalize (u ^ 2) huSO4
    let trefoil : MarkovBraid := ⟨1, BraidGroup.sigma 0 ^ 3⟩
    let hopf : MarkovBraid := ⟨1, BraidGroup.sigma 0 ^ 2⟩
    T_TL.unknotVal = 1 ∧
      T_SO4.unknotVal = 1 ∧
      kauffmanOfTrace T_TL ⟨0, 1⟩ = 1 ∧
      kauffmanOfTrace T_SO4 ⟨0, 1⟩ = 1 ∧
      dubrovnikTraceInv T_TL trefoil = 4111 / 65536 ∧
      kauffmanOfTrace T_TL trefoil = 4111 / 65536 ∧
      dubrovnikTraceInv T_TL hopf = -257 / 1024 ∧
      kauffmanOfTrace T_TL hopf = 257 / 1024 ∧
      dubrovnikTraceInv T_SO4 trefoil = (4111 / 65536) ^ 2 ∧
      kauffmanOfTrace T_TL trefoil ≠ kauffmanOfTrace T_TL hopf ∧
      kauffmanOfTrace T_TL hopf ≠ 1 := by
  let A : ℚˣ := Units.mk0 2 (by norm_num)
  let u : ℚˣ := Units.mk0 (-17 / 4) (by norm_num)
  let huTL : (u : ℚ) = (tlBMWTrace A).unknotVal := by
    rw [tlBMWTrace_unknotVal, TemperleyLieb.jonesDelta_def]; norm_num [A, u]
  let huSO4 : ((u ^ 2 : ℚˣ) : ℚ) = (so4BMWTrace A).unknotVal := by
    rw [so4BMWTrace_unknotVal]; norm_num [A, u]
  let T_TL := (tlBMWTrace A).normalize u huTL
  let T_SO4 := (so4BMWTrace A).normalize (u ^ 2) huSO4
  let trefoil : MarkovBraid := ⟨1, BraidGroup.sigma 0 ^ 3⟩
  let hopf : MarkovBraid := ⟨1, BraidGroup.sigma 0 ^ 2⟩
  obtain ⟨htre, hhopf, _, hso4tre, _⟩ := trefoil_hopf_twoUnlink_rat_witness
  have h1TL : T_TL.unknotVal = 1 := BMWMarkovTrace.normalize_unknotVal _ _ _
  have h1SO4 : T_SO4.unknotVal = 1 := BMWMarkovTrace.normalize_unknotVal _ _ _
  have hdTLtre : dubrovnikTraceInv T_TL trefoil = 4111 / 65536 := by
    rw [dubrovnikTraceInv_normalize, htre]; norm_num [u]
  have hdTLhopf : dubrovnikTraceInv T_TL hopf = -257 / 1024 := by
    rw [dubrovnikTraceInv_normalize, hhopf]; norm_num [u]
  have hkTLtre : kauffmanOfTrace T_TL trefoil = 4111 / 65536 := by
    rw [kauffmanOfTrace_def, dubrovnikOfTrace_def, hdTLtre,
      show trefoil = ⟨1, BraidGroup.sigma 0 ^ (3 : ℤ)⟩ from rfl,
      card_components_twoStrand_parity (R := ℚ) 3]
    norm_num [show ¬ Even (3 : ℤ) by decide]
  have hkTLhopf : kauffmanOfTrace T_TL hopf = 257 / 1024 := by
    rw [kauffmanOfTrace_def, dubrovnikOfTrace_def, hdTLhopf,
      show hopf = ⟨1, BraidGroup.sigma 0 ^ (2 : ℤ)⟩ from rfl,
      card_components_twoStrand_parity (R := ℚ) 2]
    norm_num [show Even (2 : ℤ) by decide]
  have hdSO4tre : dubrovnikTraceInv T_SO4 trefoil = (4111 / 65536) ^ 2 := by
    rw [dubrovnikTraceInv_normalize, hso4tre, htre]; norm_num [u]
  refine ⟨h1TL, h1SO4, kauffmanOfTrace_one_strand T_TL h1TL 1,
    kauffmanOfTrace_one_strand T_SO4 h1SO4 1, hdTLtre, hkTLtre, hdTLhopf, hkTLhopf, hdSO4tre,
    by rw [hkTLtre, hkTLhopf]; norm_num, by rw [hkTLhopf]; norm_num⟩

/-- Concrete complex sixth-root Brandt `Q` witness (`A = -I * B` with `B = (1 + I √3) / 2`),
recovering `(-1) ^ (c - 1) * V_w(A⁻²) = 1` on the trefoil word and `kauffmanOfTrace = -1` on
trefoil, Hopf link, and two-unlink. -/
private theorem brandtQ_complex_sixthRoot_witness :
    ∃ (I B : ℂˣ), (I : ℂ) ^ 2 = -1 ∧ (B : ℂ) ^ 2 - B + 1 = 0 ∧
      let A : ℂˣ := -I * B
      let wTrefoil : BraidWord 2 := [(0, 1), (0, 1), (0, 1)]
      wTrefoil.toBraid = BraidGroup.sigma 0 ^ 3 ∧
      (-A ^ 3 : ℂˣ) = I ∧
      kauffmanOfTrace (tlBMWTrace A) ⟨1, BraidGroup.sigma 0 ^ 3⟩ = -1 ∧
      kauffmanOfTrace (tlBMWTrace A) ⟨1, BraidGroup.sigma 0 ^ 2⟩ = -1 ∧
      kauffmanOfTrace (tlBMWTrace A) ⟨1, 1⟩ = -1 ∧
      (-1 : ℂ) ^ (Nat.card (⟨1, wTrefoil.toBraid⟩ : MarkovBraid).Components - 1) *
        eval₂ (Int.castRingHom ℂ) (A⁻¹ ^ 2) wTrefoil.closure.jonesPolynomial = 1 := by
  let I : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hBne : (1 + Complex.I * Real.sqrt 3) / 2 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
      sub_self, add_zero, Complex.zero_re] at hre
    norm_num at hre
  let B : ℂˣ := Units.mk0 ((1 + Complex.I * Real.sqrt 3) / 2) hBne
  have hI : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hB : (B : ℂ) ^ 2 - B + 1 = 0 := by
    simp only [B, Units.val_mk0]
    have hsq : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h0 : (1 + Complex.I * Real.sqrt 3) ^ 2 - 2 * (1 + Complex.I * Real.sqrt 3) + 4 = 0 := by
      linear_combination (Real.sqrt 3 : ℂ) ^ 2 * Complex.I_sq - hsq
    field_simp; linear_combination h0
  let wTrefoil : BraidWord 2 := [(0, 1), (0, 1), (0, 1)]
  have hw : wTrefoil.toBraid = BraidGroup.sigma 0 ^ 3 := by
    simp only [wTrefoil, BraidWord.toBraid_cons, BraidWord.toBraid_nil, Units.val_one, zpow_one,
      mul_one, pow_three]
  obtain ⟨hr, _, _, hβ, hwval⟩ := brandtQSpecialization.2 I B hI hB
  dsimp only; refine ⟨I, B, hI, hB, hw, hr, (hβ ⟨1, BraidGroup.sigma 0 ^ 3⟩).2,
    (hβ ⟨1, BraidGroup.sigma 0 ^ 2⟩).2, (hβ ⟨1, 1⟩).2, hwval 1 wTrefoil⟩

end BrandtQAndMainTheorem

end PaperLib.KnotTheory.Kauffman
