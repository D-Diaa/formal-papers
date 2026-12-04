/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.DeRhamComplex
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Smooth.Flat

/-!
# Length-Two Witt-Like Base Rings and Affine Deligne–Illusie Lifting Maps

This module builds:
1. The length-two lifting ring `W2Ring p Q2 = ULift (AdjoinRoot Q2)` over `ZMod (p ^ 2)` reducing
   to the finite perfect residue field `ResField p Q2 = ULift (AdjoinRoot Q)`, together with its
   1-step Newton Frobenius automorphism `w2Frob : W2Ring p Q2 ≃+* W2Ring p Q2`.
2. Abstract division-by-`p` (`divP`) for any flat `A2`-module `M2` with base change
   `k ⊗[A2] M2 ≃ₗ[k] M`, yielding `ker π = p • M2` and `ann_p M2 = ker π`.
3. Deligne–Illusie's affine splitting `frobLiftPhi (F2) : Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]`
   (satisfying `d ∘ φ = 0` and `φ(dt') = t^{p-1} dt + du`) and comparison homotopy
   `frobLiftH (F1, F2) : Ω[B'⁄k] →ₗ[B'] B` (satisfying `d ∘ h = φ(F2) - φ(F1)`, cocycle
   additivity, and naturality along `A2`-algebra morphisms).
-/

@[expose] public section

open scoped BigOperators TensorProduct Polynomial

namespace AlgebraicGeometry.NoriConnectivityLefschetz

universe u

/-! ### 1. Length-Two Ring `W2Ring` and Residue Field `ResField` -/

section W2RingSection

/-- Reduction modulo `p` from `ZMod (p ^ 2)` to `ZMod p`. -/
def w2ReduceZMod (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)

/-- Coefficientwise reduction modulo `p` on polynomials `(ZMod (p ^ 2))[X] →+* (ZMod p)[X]`. -/
noncomputable def w2ReducePoly (p : ℕ) : (ZMod (p ^ 2))[X] →+* (ZMod p)[X] :=
  Polynomial.mapRingHom (w2ReduceZMod p)

lemma w2ReduceZMod_natCast (p n : ℕ) : w2ReduceZMod p (n : ZMod (p ^ 2)) = (n : ZMod p) :=
  map_natCast (w2ReduceZMod p) n

lemma w2ReduceZMod_surjective (p : ℕ) [NeZero p] : Function.Surjective (w2ReduceZMod p) := by
  intro x
  refine ⟨(x.val : ZMod (p ^ 2)), ?_⟩
  rw [w2ReduceZMod_natCast]
  exact ZMod.natCast_zmod_val x

lemma w2ReduceZMod_eq_zero_iff (p : ℕ) [hp : Fact p.Prime] (c : ZMod (p ^ 2)) :
    w2ReduceZMod p c = 0 ↔ ∃ d : ZMod (p ^ 2), c = (p : ZMod (p ^ 2)) * d := by
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  constructor
  · intro hc
    have hval : ((c.val : ℕ) : ZMod p) = 0 := by
      rw [← w2ReduceZMod_natCast, ZMod.natCast_zmod_val, hc]
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff c.val p).mp hval
    refine ⟨(m : ZMod (p ^ 2)), ?_⟩
    rw [← ZMod.natCast_zmod_val c, hm, Nat.cast_mul]
  · rintro ⟨d, rfl⟩
    rw [map_mul, w2ReduceZMod_natCast, ZMod.natCast_self, zero_mul]

lemma zmod_sq_p_mul_eq_zero_iff (p : ℕ) [hp : Fact p.Prime] (c : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * c = 0 ↔ w2ReduceZMod p c = 0 := by
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  have h0 : (p : ZMod (p ^ 2)) * c = ((p * c.val : ℕ) : ZMod (p ^ 2)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  have hdvd : p ^ 2 ∣ p * c.val ↔ p ∣ c.val := by
    generalize c.val = m
    rw [sq, mul_dvd_mul_iff_left hp.out.ne_zero]
  rw [h0, ZMod.natCast_eq_zero_iff, hdvd, ← ZMod.natCast_eq_zero_iff,
    ← w2ReduceZMod_natCast, ZMod.natCast_zmod_val]

/-- The `ULift.{u}` length-two ring `W_2(k) = (ZMod (p^2))[X] / (Q2)`. -/
abbrev W2Ring (p : ℕ) (Q2 : (ZMod (p ^ 2))[X]) : Type u :=
  ULift.{u} (AdjoinRoot Q2)

/-- The `ULift.{u}` finite residue field `k = (ZMod p)[X] / (Q)`. -/
abbrev ResField (p : ℕ) (Q2 : (ZMod (p ^ 2))[X]) : Type u :=
  ULift.{u} (AdjoinRoot (w2ReducePoly p Q2))

/-- Reduction hom `AdjoinRoot Q2 →+* AdjoinRoot (w2ReducePoly p Q2)`. -/
noncomputable def w2ReduceRaw (p : ℕ) (Q2 : (ZMod (p ^ 2))[X]) :
    AdjoinRoot Q2 →+* AdjoinRoot (w2ReducePoly p Q2) :=
  AdjoinRoot.lift ((AdjoinRoot.of (w2ReducePoly p Q2)).comp (w2ReduceZMod p))
    (AdjoinRoot.root (w2ReducePoly p Q2)) (by
      rw [← Polynomial.eval₂_map]
      exact AdjoinRoot.eval₂_root (w2ReducePoly p Q2))

/-- Reduction hom `W2Ring p Q2 →+* ResField p Q2`. -/
noncomputable def w2Reduce (p : ℕ) (Q2 : (ZMod (p ^ 2))[X]) :
    W2Ring.{u} p Q2 →+* ResField.{u} p Q2 where
  toFun x := ULift.up (w2ReduceRaw p Q2 x.down)
  map_one' := by ext; exact map_one (w2ReduceRaw p Q2)
  map_mul' x y := by ext; exact map_mul (w2ReduceRaw p Q2) x.down y.down
  map_zero' := by ext; exact map_zero (w2ReduceRaw p Q2)
  map_add' x y := by ext; exact map_add (w2ReduceRaw p Q2) x.down y.down

lemma w2_p_mul_p_raw (p : ℕ) (Q2 : (ZMod (p ^ 2))[X]) :
    (p : AdjoinRoot Q2) * (p : AdjoinRoot Q2) = 0 := by
  rw [← map_natCast (AdjoinRoot.of Q2), ← map_mul, ← Nat.cast_mul, ← sq, ZMod.natCast_self,
    map_zero]

lemma w2_p_mul_p (p : ℕ) (Q2 : (ZMod (p ^ 2))[X]) :
    (p : W2Ring.{u} p Q2) * (p : W2Ring.{u} p Q2) = 0 :=
  ULift.ext (w2_p_mul_p_raw p Q2)

lemma w2ReduceRaw_of (p : ℕ) (Q2 : (ZMod (p ^ 2))[X]) (c : ZMod (p ^ 2)) :
    w2ReduceRaw p Q2 (AdjoinRoot.of Q2 c) =
      AdjoinRoot.of (w2ReducePoly p Q2) (w2ReduceZMod p c) := by
  simp [w2ReduceRaw]

lemma w2ReduceRaw_root (p : ℕ) (Q2 : (ZMod (p ^ 2))[X]) :
    w2ReduceRaw p Q2 (AdjoinRoot.root Q2) = AdjoinRoot.root (w2ReducePoly p Q2) := by
  simp [w2ReduceRaw]

lemma w2ReduceRaw_surjective (p : ℕ) [NeZero p] (Q2 : (ZMod (p ^ 2))[X]) :
    Function.Surjective (w2ReduceRaw p Q2) := by
  intro y
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  have hpoly : Function.Surjective (w2ReducePoly p) :=
    Polynomial.map_surjective (w2ReduceZMod p) (w2ReduceZMod_surjective p)
  obtain ⟨g2, rfl⟩ := hpoly g
  refine ⟨AdjoinRoot.mk Q2 g2, ?_⟩
  induction g2 using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | monomial n c =>
    have hC : w2ReducePoly p (Polynomial.C c) = Polynomial.C (w2ReduceZMod p c) :=
      Polynomial.map_C _
    have hX : w2ReducePoly p Polynomial.X = Polynomial.X := Polynomial.map_X _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      map_mul, map_pow, w2ReduceRaw_of, w2ReduceRaw_root, map_mul, map_pow, hC, hX,
      map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

lemma w2Reduce_surjective (p : ℕ) [NeZero p] (Q2 : (ZMod (p ^ 2))[X]) :
    Function.Surjective (w2Reduce.{u} p Q2) := by
  intro ⟨y⟩
  obtain ⟨x, rfl⟩ := w2ReduceRaw_surjective p Q2 y
  exact ⟨ULift.up x, rfl⟩

lemma w2ReducePoly_monic (p : ℕ) {Q2 : (ZMod (p ^ 2))[X]} (hQ2 : Q2.Monic) :
    (w2ReducePoly p Q2).Monic :=
  hQ2.map (w2ReduceZMod p)

lemma w2ReducePoly_natDegree (p : ℕ) [hp : Fact p.Prime] {Q2 : (ZMod (p ^ 2))[X]}
    (hQ2 : Q2.Monic) :
    (w2ReducePoly p Q2).natDegree = Q2.natDegree := by
  have _ : Nontrivial (ZMod p) := ZMod.nontrivial p
  exact hQ2.natDegree_map (w2ReduceZMod p)

lemma w2ReduceRaw_eq_zero_iff (p : ℕ) [hp : Fact p.Prime] {Q2 : (ZMod (p ^ 2))[X]}
    (hQ2 : Q2.Monic) (x : AdjoinRoot Q2) :
    w2ReduceRaw p Q2 x = 0 ↔ ∃ y : AdjoinRoot Q2, x = (p : AdjoinRoot Q2) * y := by
  have _ : Nontrivial (ZMod p) := ZMod.nontrivial p
  let pb1 := AdjoinRoot.powerBasis' hQ2
  let pb2 := AdjoinRoot.powerBasis' (w2ReducePoly_monic p hQ2)
  have hdim : pb2.dim = pb1.dim := by
    change (w2ReducePoly p Q2).natDegree = Q2.natDegree
    exact w2ReducePoly_natDegree p hQ2
  have hx := pb1.basis.sum_repr x
  constructor
  · intro hred
    have hsum : ∑ i : Fin pb1.dim,
        (w2ReduceZMod p (pb1.basis.repr x i)) • pb2.basis (Fin.cast hdim.symm i) = 0 := by
      have h1 : w2ReduceRaw p Q2 x = ∑ i : Fin pb1.dim,
          (w2ReduceZMod p (pb1.basis.repr x i)) • pb2.basis (Fin.cast hdim.symm i) := by
        conv_lhs => rw [← hx]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        change w2ReduceRaw p Q2 (AdjoinRoot.of Q2 (pb1.basis.repr x i)) *
            w2ReduceRaw p Q2 (pb1.basis i) =
          AdjoinRoot.of (w2ReducePoly p Q2) (w2ReduceZMod p (pb1.basis.repr x i)) *
            pb2.basis (Fin.cast hdim.symm i)
        rw [w2ReduceRaw_of]
        congr 1
        simp only [pb1, pb2, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, map_pow,
          w2ReduceRaw_root, Fin.val_cast]
      rw [← h1, hred]
    have hcoeff : ∀ i : Fin pb1.dim, w2ReduceZMod p (pb1.basis.repr x i) = 0 := by
      intro i
      have hsum' : ∑ j : Fin pb2.dim,
          (w2ReduceZMod p (pb1.basis.repr x (Fin.cast hdim j))) • pb2.basis j = 0 := by
        rw [← hsum]
        refine Fintype.sum_equiv (finCongr hdim) _ _ fun j ↦ ?_
        simp
      have hj := Fintype.linearIndependent_iff.mp pb2.basis.linearIndependent _ hsum'
        (Fin.cast hdim.symm i)
      simpa using hj
    have hd : ∀ i : Fin pb1.dim, ∃ d : ZMod (p ^ 2),
        pb1.basis.repr x i = (p : ZMod (p ^ 2)) * d :=
      fun i ↦ (w2ReduceZMod_eq_zero_iff p (pb1.basis.repr x i)).mp (hcoeff i)
    choose d hd using hd
    refine ⟨∑ i : Fin pb1.dim, d i • pb1.basis i, ?_⟩
    rw [← hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, hd i, map_mul, map_natCast, mul_assoc]
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast]
    have hp0 : (p : AdjoinRoot (w2ReducePoly p Q2)) = 0 := by
      rw [← map_natCast (AdjoinRoot.of (w2ReducePoly p Q2)), ZMod.natCast_self, map_zero]
    rw [hp0, zero_mul]

lemma w2Reduce_eq_zero_iff (p : ℕ) [hp : Fact p.Prime] {Q2 : (ZMod (p ^ 2))[X]}
    (hQ2 : Q2.Monic) (x : W2Ring.{u} p Q2) :
    w2Reduce.{u} p Q2 x = 0 ↔ ∃ y : W2Ring.{u} p Q2, x = (p : W2Ring.{u} p Q2) * y := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (w2ReduceRaw_eq_zero_iff p hQ2 x.down).mp (congrArg ULift.down hx)
    exact ⟨ULift.up y, ULift.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact ULift.ext ((w2ReduceRaw_eq_zero_iff p hQ2 _).mpr ⟨y.down, rfl⟩)

lemma w2_ann_p_raw (p : ℕ) [hp : Fact p.Prime] {Q2 : (ZMod (p ^ 2))[X]}
    (hQ2 : Q2.Monic) (x : AdjoinRoot Q2) :
    (p : AdjoinRoot Q2) * x = 0 ↔ w2ReduceRaw p Q2 x = 0 := by
  let pb1 := AdjoinRoot.powerBasis' hQ2
  have hx := pb1.basis.sum_repr x
  constructor
  · intro hpx
    have hsum : ∑ i : Fin pb1.dim,
        ((p : ZMod (p ^ 2)) * pb1.basis.repr x i) • pb1.basis i = 0 := by
      rw [← hpx]
      conv_rhs => rw [← hx]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, mul_assoc]
    have hzero := Fintype.linearIndependent_iff.mp pb1.basis.linearIndependent _ hsum
    have hd : ∀ i : Fin pb1.dim, ∃ d : ZMod (p ^ 2),
        pb1.basis.repr x i = (p : ZMod (p ^ 2)) * d := fun i ↦
      (w2ReduceZMod_eq_zero_iff p _).mp ((zmod_sq_p_mul_eq_zero_iff p _).mp (hzero i))
    choose d hd using hd
    apply (w2ReduceRaw_eq_zero_iff p hQ2 x).mpr
    refine ⟨∑ i : Fin pb1.dim, d i • pb1.basis i, ?_⟩
    rw [← hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, hd i, map_mul, map_natCast, mul_assoc]
  · intro hred
    obtain ⟨y, rfl⟩ := (w2ReduceRaw_eq_zero_iff p hQ2 x).mp hred
    rw [← mul_assoc, w2_p_mul_p_raw, zero_mul]

lemma w2_ann_p (p : ℕ) [hp : Fact p.Prime] {Q2 : (ZMod (p ^ 2))[X]}
    (hQ2 : Q2.Monic) (x : W2Ring.{u} p Q2) :
    (p : W2Ring.{u} p Q2) * x = 0 ↔ w2Reduce.{u} p Q2 x = 0 := by
  constructor
  · intro h; exact ULift.ext ((w2_ann_p_raw p hQ2 x.down).mp (congrArg ULift.down h))
  · intro h; exact ULift.ext ((w2_ann_p_raw p hQ2 x.down).mpr (congrArg ULift.down h))

lemma charP_adjoinRoot_resField (p : ℕ) [hp : Fact p.Prime] (Q2 : (ZMod (p ^ 2))[X])
    [Fact (Irreducible (w2ReducePoly p Q2))] :
    CharP (AdjoinRoot (w2ReducePoly p Q2)) p :=
  (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (AdjoinRoot.of (w2ReducePoly p Q2)), ZMod.natCast_self, map_zero])

lemma charP_resField (p : ℕ) [hp : Fact p.Prime] (Q2 : (ZMod (p ^ 2))[X])
    [Fact (Irreducible (w2ReducePoly p Q2))] :
    CharP (ResField.{u} p Q2) p := by
  have _ : CharP (AdjoinRoot (w2ReducePoly p Q2)) p := charP_adjoinRoot_resField p Q2
  exact (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    apply ULift.ext
    simp)

lemma finite_adjoinRoot_resField (p : ℕ) [hp : Fact p.Prime] {Q2 : (ZMod (p ^ 2))[X]}
    (hQ2 : Q2.Monic) :
    Finite (AdjoinRoot (w2ReducePoly p Q2)) := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  let pb := AdjoinRoot.powerBasis' (w2ReducePoly_monic p hQ2)
  exact Finite.of_equiv (Fin pb.dim → ZMod p) pb.basis.equivFun.toEquiv.symm

lemma finite_resField (p : ℕ) [hp : Fact p.Prime] {Q2 : (ZMod (p ^ 2))[X]}
    (hQ2 : Q2.Monic) :
    Finite (ResField.{u} p Q2) := by
  have _ : Finite (AdjoinRoot (w2ReducePoly p Q2)) := finite_adjoinRoot_resField p hQ2
  exact Equiv.ulift.finite_iff.mpr ‹_›

lemma pow_add_of_sq_eq_zero {R : Type*} [CommRing R] {x δ : R} (hδ : δ * δ = 0) :
    ∀ n : ℕ, (x + δ) ^ n = x ^ n + (n : R) * x ^ (n - 1) * δ
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [pow_succ, pow_add_of_sq_eq_zero hδ (n + 1)]
    simp only [Nat.add_sub_cancel]
    have h1 : (x ^ (n + 1) + ((n + 1 : ℕ) : R) * x ^ n * δ) * (x + δ) =
        x ^ (n + 1) * x + (x ^ (n + 1) + ((n + 1 : ℕ) : R) * (x ^ n * x)) * δ +
          ((n + 1 : ℕ) : R) * x ^ n * (δ * δ) := by ring
    rw [h1, hδ, mul_zero, add_zero, ← pow_succ, ← pow_succ]
    push_cast
    ring

lemma eval₂_add_of_sq_eq_zero {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : R[X]) {x δ : S} (hδ : δ * δ = 0) :
    P.eval₂ f (x + δ) = P.eval₂ f x + P.derivative.eval₂ f x * δ := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    simp only [Polynomial.eval₂_add, Polynomial.derivative_add, h₁, h₂, add_mul]
    ring
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, Polynomial.derivative_monomial,
      pow_add_of_sq_eq_zero hδ n, map_mul, map_natCast]
    ring

lemma w2_isUnit_of_reduce_ne_zero (p : ℕ) [hp : Fact p.Prime] {Q2 : (ZMod (p ^ 2))[X]}
    (hQ2 : Q2.Monic) [Fact (Irreducible (w2ReducePoly p Q2))]
    {u : AdjoinRoot Q2} (hu : w2ReduceRaw p Q2 u ≠ 0) :
    IsUnit u := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨v, hv⟩ := w2ReduceRaw_surjective p Q2 (w2ReduceRaw p Q2 u)⁻¹
  have h1 : w2ReduceRaw p Q2 (1 - u * v) = 0 := by
    rw [map_sub, map_one, map_mul, hv, mul_inv_cancel₀ hu, sub_self]
  obtain ⟨w, hw⟩ := (w2ReduceRaw_eq_zero_iff p hQ2 _).mp h1
  have hsq : (1 - u * v) * (1 - u * v) = 0 := by
    rw [hw]
    calc (p : AdjoinRoot Q2) * w * ((p : AdjoinRoot Q2) * w)
        = (p : AdjoinRoot Q2) * (p : AdjoinRoot Q2) * (w * w) := by ring
      _ = 0 := by rw [w2_p_mul_p_raw, zero_mul]
  refine isUnit_iff_exists_inv.mpr ⟨v * (2 - u * v), ?_⟩
  have hid : u * (v * (2 - u * v)) = 1 - (1 - u * v) * (1 - u * v) := by ring
  rw [hid, hsq, sub_zero]

lemma eval₂_pow_char_adjoinRoot (p : ℕ) [hp : Fact p.Prime] (Q2 : (ZMod (p ^ 2))[X])
    [Fact (Irreducible (w2ReducePoly p Q2))] (P : (ZMod p)[X]) :
    P.eval₂ (AdjoinRoot.of (w2ReducePoly p Q2)) ((AdjoinRoot.root (w2ReducePoly p Q2)) ^ p) =
      (P.eval₂ (AdjoinRoot.of (w2ReducePoly p Q2))
        (AdjoinRoot.root (w2ReducePoly p Q2))) ^ p := by
  have _ : CharP (AdjoinRoot (w2ReducePoly p Q2)) p := charP_adjoinRoot_resField p Q2
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ => simp only [Polynomial.eval₂_add, h₁, h₂, add_pow_char]
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial, mul_pow, ← map_pow, ZMod.pow_card]
    rw [← pow_mul, mul_comm p n, pow_mul]

/-- 1-step Newton Frobenius lift `AdjoinRoot Q2 →+* AdjoinRoot Q2` lifting `x ↦ x ^ p`. -/
noncomputable def w2FrobRawHom (p : ℕ) [hp : Fact p.Prime] {Q2 : (ZMod (p ^ 2))[X]}
    (hQ2 : Q2.Monic) [hQ : Fact (Irreducible (w2ReducePoly p Q2))] :
    AdjoinRoot Q2 →+* AdjoinRoot Q2 := by
  let Q := w2ReducePoly p Q2
  let x₀ : AdjoinRoot Q2 := (AdjoinRoot.root Q2) ^ p
  have hQ_sep : Q.Separable := PerfectField.separable_of_irreducible hQ.out
  have hroot : Q.eval₂ (AdjoinRoot.of Q) (AdjoinRoot.root Q) = 0 := AdjoinRoot.eval₂_root Q
  have hderiv_ne : Q.derivative.eval₂ (AdjoinRoot.of Q) (AdjoinRoot.root Q) ≠ 0 :=
    hQ_sep.eval₂_derivative_ne_zero (AdjoinRoot.of Q) hroot
  have hcomp : (w2ReduceRaw p Q2).comp (AdjoinRoot.of Q2) =
      (AdjoinRoot.of Q).comp (w2ReduceZMod p) := by
    ext c; exact w2ReduceRaw_of p Q2 c
  have hred_eval : w2ReduceRaw p Q2 (Q2.eval₂ (AdjoinRoot.of Q2) x₀) = 0 := by
    rw [Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map,
      show Q2.map (w2ReduceZMod p) = Q from rfl, map_pow, w2ReduceRaw_root,
      eval₂_pow_char_adjoinRoot, hroot, zero_pow hp.out.ne_zero]
  have hred_deriv : w2ReduceRaw p Q2 (Q2.derivative.eval₂ (AdjoinRoot.of Q2) x₀) ≠ 0 := by
    rw [Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, ← Polynomial.derivative_map,
      show Q2.map (w2ReduceZMod p) = Q from rfl, map_pow, w2ReduceRaw_root,
      eval₂_pow_char_adjoinRoot]
    exact pow_ne_zero p hderiv_ne
  have hu : IsUnit (Q2.derivative.eval₂ (AdjoinRoot.of Q2) x₀) :=
    w2_isUnit_of_reduce_ne_zero p hQ2 hred_deriv
  let uinv : AdjoinRoot Q2 := ↑(hu.unit⁻¹)
  let δ : AdjoinRoot Q2 := -(uinv * Q2.eval₂ (AdjoinRoot.of Q2) x₀)
  have hδ_red : w2ReduceRaw p Q2 δ = 0 := by simp [δ, hred_eval]
  have hδ_sq : δ * δ = 0 := by
    obtain ⟨w, hw⟩ := (w2ReduceRaw_eq_zero_iff p hQ2 δ).mp hδ_red
    rw [hw]
    calc (p : AdjoinRoot Q2) * w * ((p : AdjoinRoot Q2) * w)
        = (p : AdjoinRoot Q2) * (p : AdjoinRoot Q2) * (w * w) := by ring
      _ = 0 := by rw [w2_p_mul_p_raw, zero_mul]
  refine AdjoinRoot.lift (AdjoinRoot.of Q2) (x₀ + δ) ?_
  rw [eval₂_add_of_sq_eq_zero (AdjoinRoot.of Q2) Q2 hδ_sq]
  have hmul : Q2.derivative.eval₂ (AdjoinRoot.of Q2) x₀ * δ =
      -(Q2.eval₂ (AdjoinRoot.of Q2) x₀) := by
    simp only [δ, mul_neg, ← mul_assoc]
    have h1 : Q2.derivative.eval₂ (AdjoinRoot.of Q2) x₀ * uinv = 1 := hu.mul_val_inv
    rw [h1, one_mul]
  rw [hmul, add_neg_cancel]

lemma w2ReduceRaw_w2FrobRawHom (p : ℕ) [hp : Fact p.Prime] {Q2 : (ZMod (p ^ 2))[X]}
    (hQ2 : Q2.Monic) [hQ : Fact (Irreducible (w2ReducePoly p Q2))] (x : AdjoinRoot Q2) :
    w2ReduceRaw p Q2 (w2FrobRawHom p hQ2 x) = (w2ReduceRaw p Q2 x) ^ p := by
  have _ : CharP (AdjoinRoot (w2ReducePoly p Q2)) p := charP_adjoinRoot_resField p Q2
  have h1 : (w2ReduceRaw p Q2).comp (w2FrobRawHom p hQ2) =
      (frobenius (AdjoinRoot (w2ReducePoly p Q2)) p).comp (w2ReduceRaw p Q2) := by
    apply AdjoinRoot.ringHom_ext
    · ext c
      simp only [RingHom.comp_apply]
      rw [w2FrobRawHom, AdjoinRoot.lift_of, w2ReduceRaw_of, frobenius_def, ← map_pow,
        ZMod.pow_card]
    · simp only [RingHom.comp_apply, w2FrobRawHom, AdjoinRoot.lift_root, frobenius_def,
        w2ReduceRaw_root, map_add, map_neg, map_mul, map_pow]
      have hcomp : (w2ReduceRaw p Q2).comp (AdjoinRoot.of Q2) =
          (AdjoinRoot.of (w2ReducePoly p Q2)).comp (w2ReduceZMod p) := by
        ext c; exact w2ReduceRaw_of p Q2 c
      have heval_zero : w2ReduceRaw p Q2
          (Q2.eval₂ (AdjoinRoot.of Q2) ((AdjoinRoot.root Q2) ^ p)) = 0 := by
        rw [Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, map_pow, w2ReduceRaw_root,
          show Q2.map (w2ReduceZMod p) = w2ReducePoly p Q2 from rfl, eval₂_pow_char_adjoinRoot,
          AdjoinRoot.eval₂_root, zero_pow hp.out.ne_zero]
      rw [heval_zero, mul_zero, neg_zero, add_zero]
  exact RingHom.congr_fun h1 x

/-- The 1-step Newton Frobenius automorphism `w2Frob : W2Ring p Q2 ≃+* W2Ring p Q2` lifting
`x ↦ x ^ p` on `ResField p Q2`. -/
noncomputable def w2Frob (p : ℕ) [hp : Fact p.Prime] {Q2 : (ZMod (p ^ 2))[X]}
    (hQ2 : Q2.Monic) [hQ : Fact (Irreducible (w2ReducePoly p Q2))] :
    W2Ring.{u} p Q2 ≃+* W2Ring.{u} p Q2 := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have _ : CharP (ResField.{u} p Q2) p := charP_resField p Q2
  have _ : Finite (ResField.{u} p Q2) := finite_resField p hQ2
  have _ : PerfectRing (ResField.{u} p Q2) p :=
    PerfectRing.ofFiniteOfIsReduced (p := p) (ResField.{u} p Q2)
  let σ : W2Ring.{u} p Q2 →+* W2Ring.{u} p Q2 :=
    { toFun := fun x ↦ ULift.up (w2FrobRawHom p hQ2 x.down)
      map_one' := by ext; exact map_one (w2FrobRawHom p hQ2)
      map_mul' := fun x y ↦ by ext; exact map_mul (w2FrobRawHom p hQ2) x.down y.down
      map_zero' := by ext; exact map_zero (w2FrobRawHom p hQ2)
      map_add' := fun x y ↦ by ext; exact map_add (w2FrobRawHom p hQ2) x.down y.down }
  have hσ_red : ∀ x : W2Ring.{u} p Q2, w2Reduce.{u} p Q2 (σ x) = (w2Reduce.{u} p Q2 x) ^ p :=
    fun x ↦ ULift.ext (w2ReduceRaw_w2FrobRawHom p hQ2 x.down)
  have hbij : Function.Bijective σ := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have h1 : (w2Reduce.{u} p Q2 x) ^ p = 0 := by rw [← hσ_red, hx, map_zero]
      obtain ⟨y, rfl⟩ := (w2Reduce_eq_zero_iff p hQ2 x).mp (eq_zero_of_pow_eq_zero h1)
      have h2 : (p : W2Ring.{u} p Q2) * σ y = 0 := by simpa [map_mul, map_natCast] using hx
      have h3 : (w2Reduce.{u} p Q2 y) ^ p = 0 := by
        rw [← hσ_red]; exact (w2_ann_p p hQ2 (σ y)).mp h2
      obtain ⟨z, rfl⟩ := (w2Reduce_eq_zero_iff p hQ2 y).mp (eq_zero_of_pow_eq_zero h3)
      rw [← mul_assoc, w2_p_mul_p, zero_mul]
    · intro z
      let fr := frobeniusEquiv (ResField.{u} p Q2) p
      obtain ⟨c₁, hc₁⟩ := fr.surjective (w2Reduce.{u} p Q2 z)
      obtain ⟨a, ha⟩ := w2Reduce_surjective.{u} p Q2 c₁
      have hdiff1 : w2Reduce.{u} p Q2 (z - σ a) = 0 := by
        rw [map_sub, hσ_red, ha, show c₁ ^ p = fr c₁ from rfl, hc₁, sub_self]
      obtain ⟨b, hb⟩ := (w2Reduce_eq_zero_iff p hQ2 _).mp hdiff1
      obtain ⟨c₂, hc₂⟩ := fr.surjective (w2Reduce.{u} p Q2 b)
      obtain ⟨c, hc⟩ := w2Reduce_surjective.{u} p Q2 c₂
      have hdiff2 : w2Reduce.{u} p Q2 (b - σ c) = 0 := by
        rw [map_sub, hσ_red, hc, show c₂ ^ p = fr c₂ from rfl, hc₂, sub_self]
      obtain ⟨d, hd⟩ := (w2Reduce_eq_zero_iff p hQ2 _).mp hdiff2
      refine ⟨a + (p : W2Ring.{u} p Q2) * c, ?_⟩
      have hb_eq : (p : W2Ring.{u} p Q2) * b = (p : W2Ring.{u} p Q2) * σ c := by
        have : b = σ c + (p : W2Ring.{u} p Q2) * d := eq_add_of_sub_eq' hd
        rw [this, mul_add, ← mul_assoc, w2_p_mul_p, zero_mul, add_zero]
      rw [map_add, map_mul, map_natCast, ← hb_eq, ← hb, add_sub_cancel]
  exact RingEquiv.ofBijective σ hbij

lemma w2Reduce_w2Frob (p : ℕ) [hp : Fact p.Prime] {Q2 : (ZMod (p ^ 2))[X]}
    (hQ2 : Q2.Monic) [hQ : Fact (Irreducible (w2ReducePoly p Q2))] (x : W2Ring.{u} p Q2) :
    w2Reduce.{u} p Q2 (w2Frob.{u} p hQ2 x) = (w2Reduce.{u} p Q2 x) ^ p :=
  ULift.ext (w2ReduceRaw_w2FrobRawHom p hQ2 x.down)

end W2RingSection

/-! ### 2. Abstract `W2Base` and Division by `p` on Flat Modules -/

section DivPSection

/-- Axiomatization of a length-two lifting ring `A2 → k` with `p^2 = 0`, exact sequence
`0 → p A2 → A2 → k → 0`, `ann_p A2 = p A2`, and a Frobenius lift `σ : A2 ≃+* A2`. -/
structure W2Base (p : ℕ) (A2 k : Type u) [CommRing A2] [CommRing k] [Algebra A2 k] where
  p_mul_p : (p : A2) * (p : A2) = 0
  red_surj : Function.Surjective (algebraMap A2 k)
  red_ker : ∀ a : A2, algebraMap A2 k a = 0 ↔ ∃ b : A2, a = (p : A2) * b
  ann_p : ∀ a : A2, (p : A2) * a = 0 ↔ algebraMap A2 k a = 0
  /-- Frobenius lift automorphism on `A2`. -/
  frob : A2 ≃+* A2
  red_frob : ∀ a : A2, algebraMap A2 k (frob a) = (algebraMap A2 k a) ^ p

lemma W2Base.char_zero_k {p : ℕ} {A2 k : Type u} [CommRing A2] [CommRing k] [Algebra A2 k]
    (hW : W2Base p A2 k) : (p : k) = 0 := by
  rw [← map_natCast (algebraMap A2 k)]
  exact (hW.red_ker (p : A2)).mpr ⟨1, (mul_one _).symm⟩

/-- The canonical `W2Base` structure on `W2Ring.{u} p Q2 → ResField.{u} p Q2`. -/
noncomputable def w2RingBase (p : ℕ) [hp : Fact p.Prime] {Q2 : (ZMod (p ^ 2))[X]}
    (hQ2 : Q2.Monic) [hQ : Fact (Irreducible (w2ReducePoly p Q2))] :
    let _ : Algebra (W2Ring.{u} p Q2) (ResField.{u} p Q2) := (w2Reduce.{u} p Q2).toAlgebra
    W2Base p (W2Ring.{u} p Q2) (ResField.{u} p Q2) :=
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Algebra (W2Ring.{u} p Q2) (ResField.{u} p Q2) := (w2Reduce.{u} p Q2).toAlgebra
  { p_mul_p := w2_p_mul_p p Q2
    red_surj := w2Reduce_surjective p Q2
    red_ker := w2Reduce_eq_zero_iff p hQ2
    ann_p := w2_ann_p p hQ2
    frob := w2Frob p hQ2
    red_frob := w2Reduce_w2Frob p hQ2 }

variable {p : ℕ} {A2 k : Type u} [CommRing A2] [CommRing k] [Algebra A2 k]

/-- For `M2` with base change `k ⊗[A2] M2 ≃ₗ[k] M`, the reduction map `π : M2 → M` is
surjective. -/
lemma surj_of_tensorEquiv (hW : W2Base p A2 k) {M2 M : Type u}
    [AddCommGroup M2] [Module A2 M2] [AddCommGroup M] [Module A2 M] [Module k M]
    [IsScalarTower A2 k M]
    (π : M2 →ₗ[A2] M) (e : (k ⊗[A2] M2) ≃ₗ[k] M)
    (he : ∀ c x, e (c ⊗ₜ[A2] x) = c • π x) :
    Function.Surjective π := by
  intro m
  obtain ⟨z, rfl⟩ := e.surjective m
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    obtain ⟨a, rfl⟩ := hW.red_surj c
    refine ⟨a • x, ?_⟩
    rw [map_smul, he, algebraMap_smul]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨x₁, hx₁⟩ := h₁
    obtain ⟨x₂, hx₂⟩ := h₂
    exact ⟨x₁ + x₂, by rw [map_add, map_add, hx₁, hx₂]⟩

/-- For any `A2`-module `M2` with base change `k ⊗[A2] M2 ≃ₗ[k] M`, `ker π = p • M2`. -/
lemma exact_p_of_tensorEquiv (hW : W2Base p A2 k) {M2 M : Type u}
    [AddCommGroup M2] [Module A2 M2] [AddCommGroup M] [Module A2 M] [Module k M]
    [IsScalarTower A2 k M]
    (π : M2 →ₗ[A2] M) (e : (k ⊗[A2] M2) ≃ₗ[k] M)
    (he : ∀ c x, e (c ⊗ₜ[A2] x) = c • π x) (y : M2) :
    π y = 0 ↔ ∃ x : M2, (p : A2) • x = y := by
  let mulP : A2 →ₗ[A2] A2 := LinearMap.lsmul A2 A2 (p : A2)
  let redL : A2 →ₗ[A2] k := (Algebra.ofId A2 k).toLinearMap
  have hex : Function.Exact mulP redL := by
    intro a
    change algebraMap A2 k a = 0 ↔ ∃ b : A2, (p : A2) * b = a
    rw [hW.red_ker]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩, fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩⟩
  have htex : Function.Exact (mulP.rTensor M2) (redL.rTensor M2) :=
    _root_.rTensor_exact M2 hex hW.red_surj
  have h1 : (redL.rTensor M2) (1 ⊗ₜ[A2] y) = e.symm (π y) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    simp only [LinearMap.rTensor_tmul, redL, AlgHom.toLinearMap_apply, map_one, he, one_smul]
  have hmul : ∀ z : A2 ⊗[A2] M2, TensorProduct.lid A2 M2 ((mulP.rTensor M2) z) =
      (p : A2) • TensorProduct.lid A2 M2 z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      simp only [LinearMap.rTensor_tmul, mulP, LinearMap.lsmul_apply, smul_eq_mul,
        TensorProduct.lid_tmul, mul_smul]
    | add z₁ z₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
  constructor
  · intro hy
    have hker : (redL.rTensor M2) (1 ⊗ₜ[A2] y) = 0 := by rw [h1, hy, map_zero]
    obtain ⟨z, hz⟩ := (htex (1 ⊗ₜ[A2] y)).mp hker
    refine ⟨TensorProduct.lid A2 M2 z, ?_⟩
    rw [← hmul z, hz, TensorProduct.lid_tmul, one_smul]
  · rintro ⟨x, rfl⟩
    rw [map_smul, ← algebraMap_smul k (p : A2), map_natCast, hW.char_zero_k, zero_smul]

/-- For flat `M2` with base change `k ⊗[A2] M2 ≃ₗ[k] M`, `p • x = 0 ↔ π x = 0`. -/
lemma flat_ann_p (hW : W2Base p A2 k) {M2 M : Type u}
    [AddCommGroup M2] [Module A2 M2] [Module.Flat A2 M2]
    [AddCommGroup M] [Module A2 M] [Module k M] [IsScalarTower A2 k M]
    (π : M2 →ₗ[A2] M) (e : (k ⊗[A2] M2) ≃ₗ[k] M)
    (he : ∀ c x, e (c ⊗ₜ[A2] x) = c • π x) (x : M2) :
    (p : A2) • x = 0 ↔ π x = 0 := by
  let mulP : A2 →ₗ[A2] A2 := LinearMap.lsmul A2 A2 (p : A2)
  have hex : Function.Exact mulP mulP := by
    intro a
    change (p : A2) * a = 0 ↔ ∃ b : A2, (p : A2) * b = a
    rw [hW.ann_p, hW.red_ker]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩, fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩⟩
  have htex : Function.Exact (mulP.rTensor M2) (mulP.rTensor M2) :=
    Module.Flat.rTensor_exact M2 hex
  have hmul : ∀ z : A2 ⊗[A2] M2, TensorProduct.lid A2 M2 ((mulP.rTensor M2) z) =
      (p : A2) • TensorProduct.lid A2 M2 z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a m =>
      simp only [LinearMap.rTensor_tmul, mulP, LinearMap.lsmul_apply, smul_eq_mul,
        TensorProduct.lid_tmul, mul_smul]
    | add z₁ z₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
  rw [exact_p_of_tensorEquiv hW π e he]
  constructor
  · intro hpx
    have hker : (mulP.rTensor M2) (1 ⊗ₜ[A2] x) = 0 := by
      simp only [LinearMap.rTensor_tmul, mulP, LinearMap.lsmul_apply, smul_eq_mul, mul_one]
      rw [show (p : A2) = (p : A2) • (1 : A2) from by simp, TensorProduct.smul_tmul, hpx,
        TensorProduct.tmul_zero]
    obtain ⟨z, hz⟩ := (htex (1 ⊗ₜ[A2] x)).mp hker
    refine ⟨TensorProduct.lid A2 M2 z, ?_⟩
    rw [← hmul z, hz, TensorProduct.lid_tmul, one_smul]
  · rintro ⟨y, rfl⟩
    rw [smul_smul, hW.p_mul_p, zero_smul]

/-- Canonical division-by-`p` map `y ↦ (y / p) mod p` on `ker π` for flat `M2` with base change
`k ⊗[A2] M2 ≃ₗ[k] M`. -/
noncomputable def divP (hW : W2Base p A2 k) {M2 M : Type u}
    [AddCommGroup M2] [Module A2 M2]
    [AddCommGroup M] [Module A2 M] [Module k M] [IsScalarTower A2 k M]
    (π : M2 →ₗ[A2] M) (e : (k ⊗[A2] M2) ≃ₗ[k] M)
    (he : ∀ c x, e (c ⊗ₜ[A2] x) = c • π x) (y : M2) (hy : π y = 0) : M :=
  π (Classical.choose ((exact_p_of_tensorEquiv hW π e he y).mp hy))

lemma divP_spec (hW : W2Base p A2 k) {M2 M : Type u}
    [AddCommGroup M2] [Module A2 M2] [Module.Flat A2 M2]
    [AddCommGroup M] [Module A2 M] [Module k M] [IsScalarTower A2 k M]
    (π : M2 →ₗ[A2] M) (e : (k ⊗[A2] M2) ≃ₗ[k] M)
    (he : ∀ c x, e (c ⊗ₜ[A2] x) = c • π x) {x y : M2} (hy : π y = 0)
    (hxy : (p : A2) • x = y) :
    divP hW π e he y hy = π x := by
  unfold divP
  set x' := Classical.choose ((exact_p_of_tensorEquiv hW π e he y).mp hy)
  have hx' : (p : A2) • x' = y :=
    Classical.choose_spec ((exact_p_of_tensorEquiv hW π e he y).mp hy)
  have hdiff : (p : A2) • (x' - x) = 0 := by rw [smul_sub, hx', hxy, sub_self]
  have hzero : π (x' - x) = 0 := (flat_ann_p hW π e he _).mp hdiff
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

lemma divP_add (hW : W2Base p A2 k) {M2 M : Type u}
    [AddCommGroup M2] [Module A2 M2] [Module.Flat A2 M2]
    [AddCommGroup M] [Module A2 M] [Module k M] [IsScalarTower A2 k M]
    (π : M2 →ₗ[A2] M) (e : (k ⊗[A2] M2) ≃ₗ[k] M)
    (he : ∀ c x, e (c ⊗ₜ[A2] x) = c • π x) {y₁ y₂ : M2}
    (h₁ : π y₁ = 0) (h₂ : π y₂ = 0) (h12 : π (y₁ + y₂) = 0) :
    divP hW π e he (y₁ + y₂) h12 = divP hW π e he y₁ h₁ + divP hW π e he y₂ h₂ := by
  obtain ⟨x₁, hx₁⟩ := (exact_p_of_tensorEquiv hW π e he y₁).mp h₁
  obtain ⟨x₂, hx₂⟩ := (exact_p_of_tensorEquiv hW π e he y₂).mp h₂
  rw [divP_spec hW π e he h₁ hx₁, divP_spec hW π e he h₂ hx₂,
    divP_spec hW π e he (x := x₁ + x₂) h12 (by rw [smul_add, hx₁, hx₂]), map_add]

end DivPSection

/-! ### 3. Affine Deligne–Illusie Lifting Maps `φ(F2)` and `h(F1, F2)` -/

section KaehlerHelpers

/-- Diamond-free Kähler map `Ω[R⁄A] →ₗ[A] Ω[S⁄A]` induced by an explicit `A`-algebra hom
`f : R →ₐ[A] S`. -/
noncomputable def kaehlerMapAlgHom {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] (f : R →ₐ[A] S) : Ω[R⁄A] →ₗ[A] Ω[S⁄A] :=
  let _ : Algebra R S := f.toRingHom.toAlgebra
  have _ : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun a ↦ (f.commutes a).symm
  (KaehlerDifferential.map A A R S).restrictScalars A

@[simp]
lemma kaehlerMapAlgHom_D {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] (f : R →ₐ[A] S) (x : R) :
    kaehlerMapAlgHom f (KaehlerDifferential.D A R x) = KaehlerDifferential.D A S (f x) := by
  let _ : Algebra R S := f.toRingHom.toAlgebra
  have _ : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun a ↦ (f.commutes a).symm
  exact KaehlerDifferential.map_D A A R S x

lemma kaehlerMapAlgHom_smul {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] (f : R →ₐ[A] S) (r : R) (ω : Ω[R⁄A]) :
    kaehlerMapAlgHom f (r • ω) = f r • kaehlerMapAlgHom f ω := by
  let _ : Algebra R S := f.toRingHom.toAlgebra
  have _ : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun a ↦ (f.commutes a).symm
  exact (KaehlerDifferential.map A A R S).map_smul r ω

lemma kaehlerMapAlgHom_comp {A R S T : Type*} [CommRing A] [CommRing R] [CommRing S]
    [CommRing T] [Algebra A R] [Algebra A S] [Algebra A T]
    (g : S →ₐ[A] T) (f : R →ₐ[A] S) (ω : Ω[R⁄A]) :
    kaehlerMapAlgHom (g.comp f) ω = kaehlerMapAlgHom g (kaehlerMapAlgHom f ω) := by
  have hω : ω ∈ Submodule.span R (Set.range (KaehlerDifferential.D A R)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem y hy => obtain ⟨x, rfl⟩ := hy; simp [kaehlerMapAlgHom_D]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul r y _ hy => simp [kaehlerMapAlgHom_smul, hy]

lemma pushout_equiv_tmul {A2 k B2 B : Type u} [CommRing A2] [CommRing k] [Algebra A2 k]
    [CommRing B2] [CommRing B] [Algebra A2 B2] [Algebra A2 B] [Algebra k B] [Algebra B2 B]
    [IsScalarTower A2 k B] [IsScalarTower A2 B2 B] [Algebra.IsPushout A2 k B2 B]
    (c : k) (x : B2) :
    (Algebra.IsPushout.equiv A2 k B2 B).toLinearEquiv (c ⊗ₜ[A2] x) =
      c • (IsScalarTower.toAlgHom A2 B2 B).toLinearMap x := by
  rw [AlgEquiv.coe_toLinearEquiv, Algebra.IsPushout.equiv_tmul, Algebra.smul_def]
  rfl

lemma pushout_surj {p : ℕ} {A2 k : Type u} (B2 : Type u) {B : Type u}
    [CommRing A2] [CommRing k] [Algebra A2 k]
    [CommRing B2] [CommRing B] [Algebra A2 B2] [Algebra A2 B] [Algebra k B] [Algebra B2 B]
    [IsScalarTower A2 k B] [IsScalarTower A2 B2 B] [Algebra.IsPushout A2 k B2 B]
    (hW : W2Base p A2 k) :
    Function.Surjective (algebraMap B2 B) :=
  surj_of_tensorEquiv hW (IsScalarTower.toAlgHom A2 B2 B).toLinearMap
    (Algebra.IsPushout.equiv A2 k B2 B).toLinearEquiv pushout_equiv_tmul

lemma pushout_exact_p {p : ℕ} {A2 k B2 B : Type u} [CommRing A2] [CommRing k] [Algebra A2 k]
    [CommRing B2] [CommRing B] [Algebra A2 B2] [Algebra A2 B] [Algebra k B] [Algebra B2 B]
    [IsScalarTower A2 k B] [IsScalarTower A2 B2 B] [Algebra.IsPushout A2 k B2 B]
    (hW : W2Base p A2 k) (y : B2) :
    algebraMap B2 B y = 0 ↔ ∃ x : B2, (p : A2) • x = y :=
  exact_p_of_tensorEquiv hW (IsScalarTower.toAlgHom A2 B2 B).toLinearMap
    (Algebra.IsPushout.equiv A2 k B2 B).toLinearEquiv pushout_equiv_tmul y

lemma kaehler_surj {p : ℕ} {A2 k : Type u} (B2 : Type u) {B : Type u}
    [CommRing A2] [CommRing k] [Algebra A2 k]
    [CommRing B2] [CommRing B] [Algebra A2 B2] [Algebra A2 B] [Algebra k B] [Algebra B2 B]
    [IsScalarTower A2 k B] [IsScalarTower A2 B2 B] [Algebra.IsPushout A2 k B2 B]
    (hW : W2Base p A2 k) :
    Function.Surjective (KaehlerDifferential.map A2 k B2 B) :=
  surj_of_tensorEquiv hW ((KaehlerDifferential.map A2 k B2 B).restrictScalars A2)
    (KaehlerDifferential.tensorKaehlerEquivBase A2 k B2 B)
    (KaehlerDifferential.tensorKaehlerEquivBase_tmul A2 k B2 B)

lemma kaehler_exact_p {p : ℕ} {A2 k B2 B : Type u} [CommRing A2] [CommRing k] [Algebra A2 k]
    [CommRing B2] [CommRing B] [Algebra A2 B2] [Algebra A2 B] [Algebra k B] [Algebra B2 B]
    [IsScalarTower A2 k B] [IsScalarTower A2 B2 B] [Algebra.IsPushout A2 k B2 B]
    (hW : W2Base p A2 k) (y : Ω[B2⁄A2]) :
    KaehlerDifferential.map A2 k B2 B y = 0 ↔ ∃ x : Ω[B2⁄A2], (p : A2) • x = y :=
  exact_p_of_tensorEquiv hW ((KaehlerDifferential.map A2 k B2 B).restrictScalars A2)
    (KaehlerDifferential.tensorKaehlerEquivBase A2 k B2 B)
    (KaehlerDifferential.tensorKaehlerEquivBase_tmul A2 k B2 B) y

lemma kaehler_map_comm_algHom {A2 k R2 R S2 S : Type u}
    [CommRing A2] [CommRing k] [Algebra A2 k]
    [CommRing R2] [CommRing R] [CommRing S2] [CommRing S]
    [Algebra A2 R2] [Algebra A2 R] [Algebra k R] [Algebra R2 R]
    [IsScalarTower A2 k R] [IsScalarTower A2 R2 R]
    [Algebra A2 S2] [Algebra A2 S] [Algebra k S] [Algebra S2 S]
    [IsScalarTower A2 k S] [IsScalarTower A2 S2 S]
    (f2 : R2 →ₐ[A2] S2) (f : R →ₐ[k] S)
    (hf : ∀ x : R2, algebraMap S2 S (f2 x) = f (algebraMap R2 R x))
    (z : Ω[R2⁄A2]) :
    KaehlerDifferential.map A2 k S2 S (kaehlerMapAlgHom f2 z) =
      kaehlerMapAlgHom f (KaehlerDifferential.map A2 k R2 R z) := by
  have hmem : z ∈ Submodule.span R2 (Set.range (KaehlerDifferential.D A2 R2)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    rw [kaehlerMapAlgHom_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D,
      kaehlerMapAlgHom_D, hf x]
  | zero => simp
  | add y w _ _ hy hw => simp [hy, hw]
  | smul r y _ hy =>
    rw [kaehlerMapAlgHom_smul, map_smul, map_smul, hy,
      ← algebraMap_smul S (f2 r), ← algebraMap_smul R r, kaehlerMapAlgHom_smul, hf r]

/-- Existence of a local Frobenius lift `F2 : B2' →ₐ[A2] B2` lifting any `k`-algebra hom
`Frel : B' →ₐ[k] B` when `B2'` is smooth over `A2`. -/
theorem exists_frobLift {p : ℕ} {A2 k B2' B' B2 B : Type u}
    [CommRing A2] [CommRing k] [Algebra A2 k] (hW : W2Base p A2 k)
    [CommRing B2'] [CommRing B'] [CommRing B2] [CommRing B]
    [Algebra A2 B2'] [Algebra A2 B'] [Algebra k B'] [Algebra B2' B']
    [IsScalarTower A2 k B'] [IsScalarTower A2 B2' B']
    [Algebra A2 B2] [Algebra A2 B] [Algebra k B] [Algebra B2 B]
    [IsScalarTower A2 k B] [IsScalarTower A2 B2 B]
    [Algebra.Smooth A2 B2'] [Algebra.IsPushout A2 k B2 B]
    (Frel : B' →ₐ[k] B) :
    ∃ F2 : B2' →ₐ[A2] B2,
      ∀ x : B2', algebraMap B2 B (F2 x) = Frel (algebraMap B2' B' x) := by
  let πB : B2 →ₐ[A2] B := IsScalarTower.toAlgHom A2 B2 B
  have hsurj : Function.Surjective πB := pushout_surj B2 hW
  have hnilp : IsNilpotent (RingHom.ker (πB : B2 →+* B)) := by
    refine ⟨2, ?_⟩
    rw [Ideal.zero_eq_bot, eq_bot_iff]
    intro z hz
    rw [sq] at hz
    refine Submodule.mul_induction_on hz (fun x hx y hy ↦ ?_) (fun a b ha hb ↦ ?_)
    · obtain ⟨x', hx'⟩ := (pushout_exact_p hW x).mp hx
      obtain ⟨y', hy'⟩ := (pushout_exact_p hW y).mp hy
      rw [Ideal.mem_bot, ← hx', ← hy', Algebra.smul_def, Algebra.smul_def]
      calc algebraMap A2 B2 (p : A2) * x' * (algebraMap A2 B2 (p : A2) * y')
          = algebraMap A2 B2 ((p : A2) * (p : A2)) * (x' * y') := by rw [map_mul]; ring
        _ = 0 := by rw [hW.p_mul_p, map_zero, zero_mul]
    · rw [Ideal.mem_bot] at ha hb ⊢
      rw [ha, hb, add_zero]
  let f : B2' →ₐ[A2] B := (Frel.restrictScalars A2).comp (IsScalarTower.toAlgHom A2 B2' B')
  refine ⟨Algebra.FormallySmooth.liftOfSurjective f πB hsurj hnilp, fun x ↦ ?_⟩
  exact Algebra.FormallySmooth.liftOfSurjective_apply f πB hsurj hnilp x

lemma kaehler_frobLift_red_zero {A2 k B2' B' B2 B : Type u}
    [CommRing A2] [CommRing k] [Algebra A2 k]
    [CommRing B2'] [CommRing B'] [CommRing B2] [CommRing B]
    [Algebra A2 B2'] [Algebra B2' B'] [Algebra A2 B2] [Algebra A2 B] [Algebra k B]
    [Algebra B2 B] [IsScalarTower A2 k B] [IsScalarTower A2 B2 B] [Algebra B' B]
    (hD_Frel : ∀ b' : B', KaehlerDifferential.D k B (algebraMap B' B b') = 0)
    (F2 : B2' →ₐ[A2] B2)
    (hF2 : ∀ x : B2', algebraMap B2 B (F2 x) = algebraMap B' B (algebraMap B2' B' x))
    (ω2 : Ω[B2'⁄A2]) :
    KaehlerDifferential.map A2 k B2 B (kaehlerMapAlgHom F2 ω2) = 0 := by
  have hmem : ω2 ∈ Submodule.span B2' (Set.range (KaehlerDifferential.D A2 B2')) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hmem using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, rfl⟩ := hz
    rw [kaehlerMapAlgHom_D, KaehlerDifferential.map_D, hF2 x, hD_Frel]
  | zero => simp
  | add z w _ _ hz hw => rw [map_add, map_add, hz, hw, add_zero]
  | smul r z _ hz =>
    rw [kaehlerMapAlgHom_smul, map_smul, hz, smul_zero]

private lemma kaehler_span_induction {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {P : Ω[R⁄k] → Prop} (hD : ∀ x : R, P (KaehlerDifferential.D k R x))
    (h0 : P 0) (hadd : ∀ z w, P z → P w → P (z + w))
    (hsmul : ∀ (r : R) (z : Ω[R⁄k]), P z → P (r • z)) (ω : Ω[R⁄k]) : P ω := by
  have hmem : ω ∈ Submodule.span R (Set.range (KaehlerDifferential.D k R)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hmem using Submodule.span_induction with
  | mem _ hz => obtain ⟨x, rfl⟩ := hz; exact hD x
  | zero => exact h0
  | add _ _ _ _ hz hw => exact hadd _ _ hz hw
  | smul r _ _ hz => exact hsmul r _ hz

end KaehlerHelpers

section AffineDeligneIllusie

variable {p : ℕ} {A2 k : Type u} [CommRing A2] [CommRing k] [Algebra A2 k]
variable {B2' B' B2 B : Type u}
  [CommRing B2'] [CommRing B'] [CommRing B2] [CommRing B]
  [Algebra A2 B2'] [Algebra A2 B'] [Algebra k B'] [Algebra B2' B']
  [IsScalarTower A2 k B'] [IsScalarTower A2 B2' B']
  [Algebra A2 B2] [Algebra A2 B] [Algebra k B] [Algebra B2 B]
  [IsScalarTower A2 k B] [IsScalarTower A2 B2 B]
  [Algebra B' B] [IsScalarTower k B' B]

/-- Deligne–Illusie's affine splitting `φ(F2) : Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]` for a lift
`F2 : B2' →ₐ[A2] B2` of the relative Frobenius `algebraMap B' B : B' →ₐ[k] B`. -/
noncomputable def frobLiftPhi (hW : W2Base p A2 k) [Algebra.Smooth A2 B2]
    [Algebra.IsPushout A2 k B2' B'] [Algebra.IsPushout A2 k B2 B]
    (hD_Frel : ∀ b' : B', KaehlerDifferential.D k B (algebraMap B' B b') = 0)
    (F2 : B2' →ₐ[A2] B2)
    (hF2 : ∀ x : B2', algebraMap B2 B (F2 x) = algebraMap B' B (algebraMap B2' B' x)) :
    Ω[B'⁄k] →ₗ[B'] Ω[B⁄k] := by
  have _ : Module.Flat A2 Ω[B2⁄A2] := Module.Flat.trans A2 B2 Ω[B2⁄A2]
  let πΩ : Ω[B2⁄A2] →ₗ[A2] Ω[B⁄k] :=
    (KaehlerDifferential.map A2 k B2 B).restrictScalars A2
  let eΩ := KaehlerDifferential.tensorKaehlerEquivBase A2 k B2 B
  have heΩ := KaehlerDifferential.tensorKaehlerEquivBase_tmul A2 k B2 B
  have hπΩ'_surj : Function.Surjective (KaehlerDifferential.map A2 k B2' B') :=
    kaehler_surj B2' hW
  have hπB'_surj : Function.Surjective (algebraMap B2' B') := pushout_surj B2' hW
  let φRaw : Ω[B2'⁄A2] → Ω[B⁄k] := fun ω2 ↦
    divP hW πΩ eΩ heΩ (kaehlerMapAlgHom F2 ω2)
      (kaehler_frobLift_red_zero hD_Frel F2 hF2 ω2)
  have hφRaw_add : ∀ ω1 ω2, φRaw (ω1 + ω2) = φRaw ω1 + φRaw ω2 := fun ω1 ω2 ↦ by
    simp only [φRaw, map_add]
    exact divP_add hW πΩ eΩ heΩ _ _ _
  have hφRaw_smul : ∀ (r2 : B2') (ω2 : Ω[B2'⁄A2]),
      φRaw (r2 • ω2) = algebraMap B2' B' r2 • φRaw ω2 := fun r2 ω2 ↦ by
    obtain ⟨η, hη⟩ := (kaehler_exact_p hW _).mp (kaehler_frobLift_red_zero hD_Frel F2 hF2 ω2)
    have h1 : (p : A2) • (F2 r2 • η) = kaehlerMapAlgHom F2 (r2 • ω2) := by
      rw [kaehlerMapAlgHom_smul, ← hη, smul_comm]
    rw [show φRaw (r2 • ω2) = πΩ (F2 r2 • η) from divP_spec hW πΩ eΩ heΩ _ h1,
      show φRaw ω2 = πΩ η from divP_spec hW πΩ eΩ heΩ _ hη]
    simp only [πΩ, LinearMap.coe_restrictScalars, map_smul, ← algebraMap_smul B (F2 r2), hF2 r2,
      algebraMap_smul]
  have hφRaw_ker : ∀ ω2, KaehlerDifferential.map A2 k B2' B' ω2 = 0 → φRaw ω2 = 0 :=
    fun ω2 hω2 ↦ by
      obtain ⟨η2, rfl⟩ := (kaehler_exact_p hW ω2).mp hω2
      have h1 : (p : A2) • kaehlerMapAlgHom F2 η2 = kaehlerMapAlgHom F2 ((p : A2) • η2) :=
        (map_smul _ (p : A2) η2).symm
      rw [show φRaw ((p : A2) • η2) = πΩ (kaehlerMapAlgHom F2 η2) from
        divP_spec hW πΩ eΩ heΩ _ h1]
      exact kaehler_frobLift_red_zero hD_Frel F2 hF2 η2
  have hφRaw_eq : ∀ ω1 ω2, KaehlerDifferential.map A2 k B2' B' ω1 =
      KaehlerDifferential.map A2 k B2' B' ω2 → φRaw ω1 = φRaw ω2 := fun ω1 ω2 h ↦ by
    have h0 := hφRaw_ker (ω1 - ω2) (by rw [map_sub, h, sub_self])
    have hadd : φRaw (ω1 - ω2) + φRaw ω2 = φRaw ω1 := by rw [← hφRaw_add, sub_add_cancel]
    rw [h0, zero_add] at hadd
    exact hadd.symm
  refine
    { toFun := fun ω ↦ φRaw (Classical.choose (hπΩ'_surj ω))
      map_add' := fun ω1 ω2 ↦ ?_
      map_smul' := fun b' ω ↦ ?_ }
  · rw [← hφRaw_add]
    exact hφRaw_eq _ _ (by
      rw [map_add, Classical.choose_spec (hπΩ'_surj ω1), Classical.choose_spec (hπΩ'_surj ω2),
        Classical.choose_spec (hπΩ'_surj (ω1 + ω2))])
  · simp only [RingHom.id_apply]
    obtain ⟨r2, rfl⟩ := hπB'_surj b'
    rw [← hφRaw_smul]
    exact hφRaw_eq _ _ (by
      rw [Classical.choose_spec (hπΩ'_surj (algebraMap B2' B' r2 • ω)), map_smul,
        ← algebraMap_smul B' r2]
      exact congrArg (algebraMap B2' B' r2 • ·) (Classical.choose_spec (hπΩ'_surj ω)).symm)

lemma frobLiftPhi_spec (hW : W2Base p A2 k) [Algebra.Smooth A2 B2]
    [Algebra.IsPushout A2 k B2' B'] [Algebra.IsPushout A2 k B2 B]
    (hD_Frel : ∀ b' : B', KaehlerDifferential.D k B (algebraMap B' B b') = 0)
    (F2 : B2' →ₐ[A2] B2)
    (hF2 : ∀ x : B2', algebraMap B2 B (F2 x) = algebraMap B' B (algebraMap B2' B' x))
    (ω2 : Ω[B2'⁄A2]) (η : Ω[B2⁄A2])
    (hη : (p : A2) • η = kaehlerMapAlgHom F2 ω2) :
    frobLiftPhi hW hD_Frel F2 hF2 (KaehlerDifferential.map A2 k B2' B' ω2) =
      KaehlerDifferential.map A2 k B2 B η := by
  have _ : Module.Flat A2 Ω[B2⁄A2] := Module.Flat.trans A2 B2 Ω[B2⁄A2]
  let πΩ : Ω[B2⁄A2] →ₗ[A2] Ω[B⁄k] :=
    (KaehlerDifferential.map A2 k B2 B).restrictScalars A2
  let eΩ := KaehlerDifferential.tensorKaehlerEquivBase A2 k B2 B
  have heΩ := KaehlerDifferential.tensorKaehlerEquivBase_tmul A2 k B2 B
  unfold frobLiftPhi
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  set ω0 := Classical.choose (kaehler_surj B2' hW (KaehlerDifferential.map A2 k B2' B' ω2))
  have hω0 : KaehlerDifferential.map A2 k B2' B' ω0 = KaehlerDifferential.map A2 k B2' B' ω2 :=
    Classical.choose_spec (kaehler_surj B2' hW (KaehlerDifferential.map A2 k B2' B' ω2))
  obtain ⟨ξ2, hξ2⟩ := (kaehler_exact_p hW (ω0 - ω2)).mp (by rw [map_sub, hω0, sub_self])
  have hmul : (p : A2) • (η + kaehlerMapAlgHom F2 ξ2) = kaehlerMapAlgHom F2 ω0 := by
    rw [smul_add, hη, ← map_smul, hξ2, map_sub, add_sub_cancel]
  have hzero : πΩ (kaehlerMapAlgHom F2 ω0) = 0 := kaehler_frobLift_red_zero hD_Frel F2 hF2 ω0
  change divP hW πΩ eΩ heΩ (kaehlerMapAlgHom F2 ω0) hzero = _
  rw [divP_spec hW πΩ eΩ heΩ hzero hmul, map_add]
  change KaehlerDifferential.map A2 k B2 B η +
      KaehlerDifferential.map A2 k B2 B (kaehlerMapAlgHom F2 ξ2) = _
  rw [kaehler_frobLift_red_zero hD_Frel F2 hF2 ξ2, add_zero]

/-- Coordinate formula: if `F2 x2` lifts `b ^ p`, then
`φ(F2)(D (π_{B'} x2)) = b^{p-1} • D b + D u` for some `u : B`. -/
lemma frobLiftPhi_D_lift (hW : W2Base p A2 k) [Algebra.Smooth A2 B2]
    [Algebra.IsPushout A2 k B2' B'] [Algebra.IsPushout A2 k B2 B]
    (hD_Frel : ∀ b' : B', KaehlerDifferential.D k B (algebraMap B' B b') = 0)
    (F2 : B2' →ₐ[A2] B2)
    (hF2 : ∀ x : B2', algebraMap B2 B (F2 x) = algebraMap B' B (algebraMap B2' B' x))
    (x2 : B2') (b2 : B2)
    (hb : algebraMap B' B (algebraMap B2' B' x2) = (algebraMap B2 B b2) ^ p) :
    ∃ u : B,
      frobLiftPhi hW hD_Frel F2 hF2 (KaehlerDifferential.D k B' (algebraMap B2' B' x2)) =
        (algebraMap B2 B b2) ^ (p - 1) • KaehlerDifferential.D k B (algebraMap B2 B b2) +
          KaehlerDifferential.D k B u := by
  have hdiff : algebraMap B2 B (F2 x2 - b2 ^ p) = 0 := by
    rw [map_sub, map_pow, hF2 x2, hb, sub_self]
  obtain ⟨δ, hδ⟩ := (pushout_exact_p hW _).mp hdiff
  have hF_eq : F2 x2 = b2 ^ p + (p : A2) • δ := eq_add_of_sub_eq' hδ.symm
  refine ⟨algebraMap B2 B δ, ?_⟩
  rw [← KaehlerDifferential.map_D A2 k B2' B' x2]
  have hsmul : KaehlerDifferential.D A2 B2 ((p : A2) • δ) =
      (p : A2) • KaehlerDifferential.D A2 B2 δ :=
    (KaehlerDifferential.D A2 B2).toLinearMap.map_smul (p : A2) δ
  have hη : (p : A2) • (b2 ^ (p - 1) • KaehlerDifferential.D A2 B2 b2 +
      KaehlerDifferential.D A2 B2 δ) = kaehlerMapAlgHom F2 (KaehlerDifferential.D A2 B2' x2) := by
    rw [kaehlerMapAlgHom_D, hF_eq, map_add, hsmul, Derivation.leibniz_pow,
      ← Nat.cast_smul_eq_nsmul A2, smul_add]
  rw [frobLiftPhi_spec hW hD_Frel F2 hF2 _ _ hη, map_add, map_smul, KaehlerDifferential.map_D,
    KaehlerDifferential.map_D, ← algebraMap_smul B (b2 ^ (p - 1)), map_pow]

/-- Every `φ(F2) ω` is closed under the de Rham differential: `d (φ(F2) ω) = 0`. -/
lemma deRhamAlgDiff_frobLiftPhi (hW : W2Base p A2 k) [Algebra.Smooth A2 B2]
    [Algebra.IsPushout A2 k B2' B'] [Algebra.IsPushout A2 k B2 B]
    (hFrel_pow : ∀ b' : B', ∃ b : B, algebraMap B' B b' = b ^ p)
    (F2 : B2' →ₐ[A2] B2)
    (hF2 : ∀ x : B2', algebraMap B2 B (F2 x) = algebraMap B' B (algebraMap B2' B' x))
    (ω : Ω[B'⁄k]) :
    have hD_Frel : ∀ b' : B', KaehlerDifferential.D k B (algebraMap B' B b') = 0 := by
      intro b'
      obtain ⟨b, hb⟩ := hFrel_pow b'
      rw [hb, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul k, hW.char_zero_k, zero_smul]
    deRhamAlgDiff k B (ExteriorAlgebra.ι B (frobLiftPhi hW hD_Frel F2 hF2 ω)) = 0 := by
  intro hD_Frel
  apply kaehler_span_induction (ω := ω)
  · intro x'
    obtain ⟨x2, rfl⟩ := pushout_surj B2' hW x'
    obtain ⟨b, hb⟩ := hFrel_pow (algebraMap B2' B' x2)
    obtain ⟨b2, rfl⟩ := pushout_surj B2 hW b
    obtain ⟨u, hu⟩ := frobLiftPhi_D_lift hW hD_Frel F2 hF2 x2 b2 hb
    rw [hu, map_add, map_add, deRhamAlgDiff_ι_D, add_zero, map_smul, deRhamAlgDiff_smul,
      deRhamAlgDiff_ι_D, smul_zero, add_zero, Derivation.leibniz_pow, map_nsmul, map_smul,
      smul_mul_assoc, smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero, nsmul_zero]
  · simp
  · intro _ _ hz hw; simp only [map_add, hz, hw, add_zero]
  · intro b' _ hz
    rw [map_smul, ← algebraMap_smul B b', map_smul, deRhamAlgDiff_smul, hD_Frel b',
      map_zero, zero_mul, zero_add, hz, smul_zero]

/-- Deligne–Illusie's comparison homotopy `h(F1, F2) : Ω[B'⁄k] →ₗ[B'] B` between Frobenius
lifts `F1, F2 : B2' →ₐ[A2] B2`, induced by `x' ↦ (F2 x2 - F1 x2) / p mod p`. -/
noncomputable def frobLiftH (hW : W2Base p A2 k) [Algebra.Smooth A2 B2]
    [Algebra.IsPushout A2 k B2' B'] [Algebra.IsPushout A2 k B2 B]
    (F1 F2 : B2' →ₐ[A2] B2)
    (hF1 : ∀ x : B2', algebraMap B2 B (F1 x) = algebraMap B' B (algebraMap B2' B' x))
    (hF2 : ∀ x : B2', algebraMap B2 B (F2 x) = algebraMap B' B (algebraMap B2' B' x)) :
    Ω[B'⁄k] →ₗ[B'] B := by
  let πB : B2 →ₗ[A2] B := (IsScalarTower.toAlgHom A2 B2 B).toLinearMap
  let eB : (k ⊗[A2] B2) ≃ₗ[k] B := (Algebra.IsPushout.equiv A2 k B2 B).toLinearEquiv
  have hπB'_surj : Function.Surjective (algebraMap B2' B') := pushout_surj B2' hW
  have hzero : ∀ x2 : B2', πB (F2 x2 - F1 x2) = 0 := fun x2 ↦ by
    change algebraMap B2 B (F2 x2 - F1 x2) = 0
    rw [map_sub, hF1 x2, hF2 x2, sub_self]
  let δRaw : B2' → B := fun x2 ↦ divP hW πB eB pushout_equiv_tmul (F2 x2 - F1 x2) (hzero x2)
  have hδRaw_add : ∀ x2 y2, δRaw (x2 + y2) = δRaw x2 + δRaw y2 := fun x2 y2 ↦ by
    have hrew : F2 (x2 + y2) - F1 (x2 + y2) = (F2 x2 - F1 x2) + (F2 y2 - F1 y2) := by
      rw [map_add, map_add]; ring
    simp only [δRaw]
    have h12 : πB ((F2 x2 - F1 x2) + (F2 y2 - F1 y2)) = 0 := by rw [← hrew]; exact hzero _
    have h1 : divP hW πB eB pushout_equiv_tmul (F2 (x2 + y2) - F1 (x2 + y2)) (hzero (x2 + y2)) =
        divP hW πB eB pushout_equiv_tmul ((F2 x2 - F1 x2) + (F2 y2 - F1 y2)) h12 := by congr 1
    rw [h1, divP_add hW πB eB pushout_equiv_tmul (hzero x2) (hzero y2) h12]
  have hδRaw_ker : ∀ x2, algebraMap B2' B' x2 = 0 → δRaw x2 = 0 := fun x2 hx2 ↦ by
    obtain ⟨y2, rfl⟩ := (pushout_exact_p hW x2).mp hx2
    have h1 : (p : A2) • (F2 y2 - F1 y2) = F2 ((p : A2) • y2) - F1 ((p : A2) • y2) := by
      rw [map_smul, map_smul, smul_sub]
    rw [show δRaw ((p : A2) • y2) = πB (F2 y2 - F1 y2) from
      divP_spec hW πB eB pushout_equiv_tmul _ h1, hzero y2]
  have hδRaw_eq : ∀ x1 x2, algebraMap B2' B' x1 = algebraMap B2' B' x2 →
      δRaw x1 = δRaw x2 := fun x1 x2 h ↦ by
    have h0 := hδRaw_ker (x1 - x2) (by rw [map_sub, h, sub_self])
    have hadd : δRaw (x1 - x2) + δRaw x2 = δRaw x1 := by rw [← hδRaw_add, sub_add_cancel]
    rw [h0, zero_add] at hadd
    exact hadd.symm
  have hδRaw_leib : ∀ x2 y2 : B2',
      δRaw (x2 * y2) = algebraMap B2' B' x2 • δRaw y2 + algebraMap B2' B' y2 • δRaw x2 := by
    intro x2 y2
    obtain ⟨u, hu⟩ := (pushout_exact_p hW _).mp (hzero x2)
    obtain ⟨v, hv⟩ := (pushout_exact_p hW _).mp (hzero y2)
    have hFx : F2 x2 = F1 x2 + (p : A2) • u := eq_add_of_sub_eq' hu.symm
    have hFy : F2 y2 = F1 y2 + (p : A2) • v := eq_add_of_sub_eq' hv.symm
    have hmul : (p : A2) • (F1 x2 * v + F1 y2 * u) = F2 (x2 * y2) - F1 (x2 * y2) := by
      rw [map_mul, map_mul, hFx, hFy]
      simp only [Algebra.smul_def]
      have hp2 : algebraMap A2 B2 (p : A2) * algebraMap A2 B2 (p : A2) = 0 := by
        rw [← map_mul, hW.p_mul_p, map_zero]
      calc algebraMap A2 B2 (p : A2) * (F1 x2 * v + F1 y2 * u)
          = algebraMap A2 B2 (p : A2) * (F1 x2 * v + F1 y2 * u) +
              (algebraMap A2 B2 (p : A2) * algebraMap A2 B2 (p : A2)) * (u * v) := by
            rw [hp2, zero_mul, add_zero]
        _ = (F1 x2 + algebraMap A2 B2 (p : A2) * u) *
              (F1 y2 + algebraMap A2 B2 (p : A2) * v) - F1 x2 * F1 y2 := by ring
    rw [show δRaw (x2 * y2) = πB (F1 x2 * v + F1 y2 * u) from
        divP_spec hW πB eB pushout_equiv_tmul _ hmul,
      show δRaw x2 = πB u from divP_spec hW πB eB pushout_equiv_tmul _ hu,
      show δRaw y2 = πB v from divP_spec hW πB eB pushout_equiv_tmul _ hv]
    simp only [πB, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom', map_add, map_mul, hF1,
      Algebra.smul_def]
  have hδRaw_alg : ∀ a : A2, δRaw (algebraMap A2 B2' a) = 0 := fun a ↦ by
    have h0 : F2 (algebraMap A2 B2' a) - F1 (algebraMap A2 B2' a) = 0 := by
      rw [F2.commutes, F1.commutes, sub_self]
    exact (divP_spec hW πB eB pushout_equiv_tmul _ (by rw [smul_zero, h0])).trans (map_zero πB)
  let δLin : B' →ₗ[k] B :=
    { toFun := fun x' ↦ δRaw (Classical.choose (hπB'_surj x'))
      map_add' := fun x' y' ↦ by
        rw [← hδRaw_add]
        exact hδRaw_eq _ _ (by
          rw [map_add, Classical.choose_spec (hπB'_surj x'), Classical.choose_spec (hπB'_surj y'),
            Classical.choose_spec (hπB'_surj (x' + y'))])
      map_smul' := fun c x' ↦ by
        simp only [RingHom.id_apply]
        obtain ⟨a, rfl⟩ := hW.red_surj c
        have hz : algebraMap B2' B' (Classical.choose (hπB'_surj (algebraMap A2 k a • x'))) =
            algebraMap B2' B' (algebraMap A2 B2' a * Classical.choose (hπB'_surj x')) := by
          rw [Classical.choose_spec (hπB'_surj _), map_mul,
            ← IsScalarTower.algebraMap_apply A2 B2' B', IsScalarTower.algebraMap_apply A2 k B',
            Algebra.smul_def]
          exact congrArg (algebraMap k B' (algebraMap A2 k a) * ·)
            (Classical.choose_spec (hπB'_surj x')).symm
        rw [hδRaw_eq _ _ hz, hδRaw_leib, hδRaw_alg, smul_zero, add_zero,
          ← IsScalarTower.algebraMap_apply A2 B2' B', IsScalarTower.algebraMap_apply A2 k B',
          algebraMap_smul] }
  let δ : Derivation k B' B :=
    { toLinearMap := δLin
      map_one_eq_zero' := by
        dsimp only [δLin, LinearMap.coe_mk, AddHom.coe_mk]
        have hz : algebraMap B2' B' (Classical.choose (hπB'_surj 1)) =
            algebraMap B2' B' (algebraMap A2 B2' 1) := by
          rw [Classical.choose_spec (hπB'_surj 1), map_one, map_one]
        rw [hδRaw_eq _ _ hz, hδRaw_alg]
      leibniz' := fun x' y' ↦ by
        dsimp only [δLin, LinearMap.coe_mk, AddHom.coe_mk]
        have hz : algebraMap B2' B' (Classical.choose (hπB'_surj (x' * y'))) =
            algebraMap B2' B' (Classical.choose (hπB'_surj x') *
              Classical.choose (hπB'_surj y')) := by
          rw [Classical.choose_spec (hπB'_surj (x' * y')), map_mul,
            Classical.choose_spec (hπB'_surj x'), Classical.choose_spec (hπB'_surj y')]
        rw [hδRaw_eq _ _ hz, hδRaw_leib, Classical.choose_spec (hπB'_surj x'),
          Classical.choose_spec (hπB'_surj y')] }
  exact δ.liftKaehlerDifferential

lemma frobLiftH_spec (hW : W2Base p A2 k) [Algebra.Smooth A2 B2]
    [Algebra.IsPushout A2 k B2' B'] [Algebra.IsPushout A2 k B2 B]
    (F1 F2 : B2' →ₐ[A2] B2)
    (hF1 : ∀ x : B2', algebraMap B2 B (F1 x) = algebraMap B' B (algebraMap B2' B' x))
    (hF2 : ∀ x : B2', algebraMap B2 B (F2 x) = algebraMap B' B (algebraMap B2' B' x))
    (x2 : B2') (u : B2) (hu : (p : A2) • u = F2 x2 - F1 x2) :
    frobLiftH hW F1 F2 hF1 hF2 (KaehlerDifferential.D k B' (algebraMap B2' B' x2)) =
      algebraMap B2 B u := by
  let πB : B2 →ₗ[A2] B := (IsScalarTower.toAlgHom A2 B2 B).toLinearMap
  let eB : (k ⊗[A2] B2) ≃ₗ[k] B := (Algebra.IsPushout.equiv A2 k B2 B).toLinearEquiv
  unfold frobLiftH
  dsimp only
  rw [Derivation.liftKaehlerDifferential_comp_D]
  set x0 := Classical.choose (pushout_surj B2' hW (algebraMap B2' B' x2))
  have hx0 : algebraMap B2' B' x0 = algebraMap B2' B' x2 :=
    Classical.choose_spec (pushout_surj B2' hW (algebraMap B2' B' x2))
  have hx0_zero : πB (F2 x0 - F1 x0) = 0 := by
    change algebraMap B2 B (F2 x0 - F1 x0) = 0
    rw [map_sub, hF1 x0, hF2 x0, sub_self]
  change divP hW πB eB pushout_equiv_tmul (F2 x0 - F1 x0) hx0_zero = algebraMap B2 B u
  obtain ⟨y2, hy2⟩ := (pushout_exact_p (B := B') hW (x0 - x2)).mp
    (by rw [map_sub, hx0, sub_self])
  have hmul : (p : A2) • (u + (F2 y2 - F1 y2)) = F2 x0 - F1 x0 := by
    rw [smul_add, hu, smul_sub, ← map_smul, ← map_smul, hy2, map_sub, map_sub]
    ring
  rw [divP_spec hW πB eB pushout_equiv_tmul hx0_zero hmul, map_add]
  change algebraMap B2 B u + algebraMap B2 B (F2 y2 - F1 y2) = algebraMap B2 B u
  rw [map_sub, hF1 y2, hF2 y2, sub_self, add_zero]

/-- Homotopy relation: `D (h(F1, F2) ω) = φ(F2) ω - φ(F1) ω`. -/
lemma D_frobLiftH (hW : W2Base p A2 k) [Algebra.Smooth A2 B2]
    [Algebra.IsPushout A2 k B2' B'] [Algebra.IsPushout A2 k B2 B]
    (hD_Frel : ∀ b' : B', KaehlerDifferential.D k B (algebraMap B' B b') = 0)
    (F1 F2 : B2' →ₐ[A2] B2)
    (hF1 : ∀ x : B2', algebraMap B2 B (F1 x) = algebraMap B' B (algebraMap B2' B' x))
    (hF2 : ∀ x : B2', algebraMap B2 B (F2 x) = algebraMap B' B (algebraMap B2' B' x))
    (ω : Ω[B'⁄k]) :
    KaehlerDifferential.D k B (frobLiftH hW F1 F2 hF1 hF2 ω) =
      frobLiftPhi hW hD_Frel F2 hF2 ω - frobLiftPhi hW hD_Frel F1 hF1 ω := by
  apply kaehler_span_induction (ω := ω)
  · intro x'
    obtain ⟨x2, rfl⟩ := pushout_surj B2' hW x'
    obtain ⟨u, hu⟩ := (pushout_exact_p (B := B) hW (F2 x2 - F1 x2)).mp
      (by rw [map_sub, hF1 x2, hF2 x2, sub_self])
    obtain ⟨η1, hη1⟩ := (kaehler_exact_p hW _).mp
      (kaehler_frobLift_red_zero hD_Frel F1 hF1 (KaehlerDifferential.D A2 B2' x2))
    have hsmul : (p : A2) • KaehlerDifferential.D A2 B2 u =
        KaehlerDifferential.D A2 B2 ((p : A2) • u) :=
      ((KaehlerDifferential.D A2 B2).toLinearMap.map_smul (p : A2) u).symm
    have hη2 : (p : A2) • (η1 + KaehlerDifferential.D A2 B2 u) =
        kaehlerMapAlgHom F2 (KaehlerDifferential.D A2 B2' x2) := by
      rw [smul_add, hη1, kaehlerMapAlgHom_D, kaehlerMapAlgHom_D, hsmul, hu, map_sub,
        add_sub_cancel]
    rw [frobLiftH_spec hW F1 F2 hF1 hF2 x2 u hu, ← KaehlerDifferential.map_D A2 k B2' B' x2,
      frobLiftPhi_spec hW hD_Frel F1 hF1 _ η1 hη1,
      frobLiftPhi_spec hW hD_Frel F2 hF2 _ (η1 + KaehlerDifferential.D A2 B2 u) hη2,
      map_add, KaehlerDifferential.map_D, add_sub_cancel_left]
  · simp
  · intro _ _ hz hw; simp only [map_add, hz, hw]; abel
  · intro b' _ hz
    rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      ← algebraMap_smul B b', smul_eq_mul, Derivation.leibniz,
      hD_Frel b', smul_zero, add_zero, hz, smul_sub, algebraMap_smul, algebraMap_smul]

/-- Cocycle additivity: `h(F1, F2) + h(F2, F3) = h(F1, F3)`. -/
lemma frobLiftH_cocycle (hW : W2Base p A2 k) [Algebra.Smooth A2 B2]
    [Algebra.IsPushout A2 k B2' B'] [Algebra.IsPushout A2 k B2 B]
    (F1 F2 F3 : B2' →ₐ[A2] B2)
    (hF1 : ∀ x : B2', algebraMap B2 B (F1 x) = algebraMap B' B (algebraMap B2' B' x))
    (hF2 : ∀ x : B2', algebraMap B2 B (F2 x) = algebraMap B' B (algebraMap B2' B' x))
    (hF3 : ∀ x : B2', algebraMap B2 B (F3 x) = algebraMap B' B (algebraMap B2' B' x))
    (ω : Ω[B'⁄k]) :
    frobLiftH hW F1 F2 hF1 hF2 ω + frobLiftH hW F2 F3 hF2 hF3 ω =
      frobLiftH hW F1 F3 hF1 hF3 ω := by
  apply kaehler_span_induction (ω := ω)
  · intro x'
    obtain ⟨x2, rfl⟩ := pushout_surj B2' hW x'
    obtain ⟨u12, h12⟩ := (pushout_exact_p (B := B) hW (F2 x2 - F1 x2)).mp
      (by rw [map_sub, hF1, hF2, sub_self])
    obtain ⟨u23, h23⟩ := (pushout_exact_p (B := B) hW (F3 x2 - F2 x2)).mp
      (by rw [map_sub, hF2, hF3, sub_self])
    have h13 : (p : A2) • (u12 + u23) = F3 x2 - F1 x2 := by rw [smul_add, h12, h23]; ring
    rw [frobLiftH_spec hW F1 F2 hF1 hF2 x2 u12 h12,
      frobLiftH_spec hW F2 F3 hF2 hF3 x2 u23 h23,
      frobLiftH_spec hW F1 F3 hF1 hF3 x2 (u12 + u23) h13, map_add]
  · simp
  · intro _ _ hz hw; simp only [map_add]; rw [← hz, ← hw]; abel
  · intro _ _ hz; simp only [map_smul, ← smul_add, hz]

/-- Degeneracy: `h(F, F) = 0`. -/
lemma frobLiftH_self (hW : W2Base p A2 k) [Algebra.Smooth A2 B2]
    [Algebra.IsPushout A2 k B2' B'] [Algebra.IsPushout A2 k B2 B]
    (F2 : B2' →ₐ[A2] B2)
    (hF2 : ∀ x : B2', algebraMap B2 B (F2 x) = algebraMap B' B (algebraMap B2' B' x))
    (ω : Ω[B'⁄k]) :
    frobLiftH hW F2 F2 hF2 hF2 ω = 0 := by
  simpa using frobLiftH_cocycle hW F2 F2 F2 hF2 hF2 hF2 ω

end AffineDeligneIllusie

section Naturality

variable {p : ℕ} {A2 k : Type u} [CommRing A2] [CommRing k] [Algebra A2 k]
variable {B21' B1' B21 B1 B22' B2' B22 B2 : Type u}
  [CommRing B21'] [CommRing B1'] [CommRing B21] [CommRing B1]
  [CommRing B22'] [CommRing B2'] [CommRing B22] [CommRing B2]
  [Algebra A2 B21'] [Algebra A2 B1'] [Algebra k B1'] [Algebra B21' B1']
  [IsScalarTower A2 k B1'] [IsScalarTower A2 B21' B1']
  [Algebra A2 B21] [Algebra A2 B1] [Algebra k B1] [Algebra B21 B1]
  [IsScalarTower A2 k B1] [IsScalarTower A2 B21 B1]
  [Algebra B1' B1] [IsScalarTower k B1' B1]
  [Algebra A2 B22'] [Algebra A2 B2'] [Algebra k B2'] [Algebra B22' B2']
  [IsScalarTower A2 k B2'] [IsScalarTower A2 B22' B2']
  [Algebra A2 B22] [Algebra A2 B2] [Algebra k B2] [Algebra B22 B2]
  [IsScalarTower A2 k B2] [IsScalarTower A2 B22 B2]
  [Algebra B2' B2] [IsScalarTower k B2' B2]
  [Algebra.Smooth A2 B21] [Algebra.Smooth A2 B22]
  [Algebra.IsPushout A2 k B21' B1'] [Algebra.IsPushout A2 k B21 B1]
  [Algebra.IsPushout A2 k B22' B2'] [Algebra.IsPushout A2 k B22 B2]

/-- Naturality of `frobLiftPhi` along a commutative square of smooth `A2`-algebras. -/
lemma frobLiftPhi_natural (hW : W2Base p A2 k)
    (hD1 : ∀ b' : B1', KaehlerDifferential.D k B1 (algebraMap B1' B1 b') = 0)
    (hD2 : ∀ b' : B2', KaehlerDifferential.D k B2 (algebraMap B2' B2 b') = 0)
    (F1 : B21' →ₐ[A2] B21)
    (hF1 : ∀ x : B21', algebraMap B21 B1 (F1 x) = algebraMap B1' B1 (algebraMap B21' B1' x))
    (F2 : B22' →ₐ[A2] B22)
    (hF2 : ∀ x : B22', algebraMap B22 B2 (F2 x) = algebraMap B2' B2 (algebraMap B22' B2' x))
    (g2' : B21' →ₐ[A2] B22') (g' : B1' →ₐ[k] B2')
    (hg' : ∀ x : B21', algebraMap B22' B2' (g2' x) = g' (algebraMap B21' B1' x))
    (g2 : B21 →ₐ[A2] B22) (g : B1 →ₐ[k] B2)
    (hg : ∀ x : B21, algebraMap B22 B2 (g2 x) = g (algebraMap B21 B1 x))
    (hcomm : ∀ x : B21', g2 (F1 x) = F2 (g2' x))
    (ω : Ω[B1'⁄k]) :
    kaehlerMapAlgHom g (frobLiftPhi hW hD1 F1 hF1 ω) =
      frobLiftPhi hW hD2 F2 hF2 (kaehlerMapAlgHom g' ω) := by
  obtain ⟨ω2, rfl⟩ := kaehler_surj B21' hW ω
  obtain ⟨η, hη⟩ := (kaehler_exact_p hW _).mp (kaehler_frobLift_red_zero hD1 F1 hF1 ω2)
  have hη2 : (p : A2) • kaehlerMapAlgHom g2 η =
      kaehlerMapAlgHom F2 (kaehlerMapAlgHom g2' ω2) := by
    rw [← map_smul, hη, ← kaehlerMapAlgHom_comp, ← kaehlerMapAlgHom_comp,
      show g2.comp F1 = F2.comp g2' from AlgHom.ext hcomm]
  rw [frobLiftPhi_spec hW hD1 F1 hF1 ω2 η hη, ← kaehler_map_comm_algHom g2' g' hg' ω2,
    frobLiftPhi_spec hW hD2 F2 hF2 (kaehlerMapAlgHom g2' ω2) (kaehlerMapAlgHom g2 η) hη2,
    kaehler_map_comm_algHom g2 g hg η]

/-- Naturality of `frobLiftH` along a commutative diagram of smooth `A2`-algebras. -/
lemma frobLiftH_natural (hW : W2Base p A2 k)
    (F1 G1 : B21' →ₐ[A2] B21)
    (hF1 : ∀ x : B21', algebraMap B21 B1 (F1 x) = algebraMap B1' B1 (algebraMap B21' B1' x))
    (hG1 : ∀ x : B21', algebraMap B21 B1 (G1 x) = algebraMap B1' B1 (algebraMap B21' B1' x))
    (F2 G2 : B22' →ₐ[A2] B22)
    (hF2 : ∀ x : B22', algebraMap B22 B2 (F2 x) = algebraMap B2' B2 (algebraMap B22' B2' x))
    (hG2 : ∀ x : B22', algebraMap B22 B2 (G2 x) = algebraMap B2' B2 (algebraMap B22' B2' x))
    (g2' : B21' →ₐ[A2] B22') (g' : B1' →ₐ[k] B2')
    (hg' : ∀ x : B21', algebraMap B22' B2' (g2' x) = g' (algebraMap B21' B1' x))
    (g2 : B21 →ₐ[A2] B22) (g : B1 →ₐ[k] B2)
    (hg : ∀ x : B21, algebraMap B22 B2 (g2 x) = g (algebraMap B21 B1 x))
    (hcommF : ∀ x : B21', g2 (F1 x) = F2 (g2' x))
    (hcommG : ∀ x : B21', g2 (G1 x) = G2 (g2' x))
    (hsq : ∀ b' : B1', g (algebraMap B1' B1 b') = algebraMap B2' B2 (g' b'))
    (ω : Ω[B1'⁄k]) :
    g (frobLiftH hW F1 G1 hF1 hG1 ω) =
      frobLiftH hW F2 G2 hF2 hG2 (kaehlerMapAlgHom g' ω) := by
  have hmem : ω ∈ Submodule.span B1' (Set.range (KaehlerDifferential.D k B1')) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hmem using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x', rfl⟩ := hz
    obtain ⟨x2, rfl⟩ := pushout_surj B21' hW x'
    obtain ⟨u, hu⟩ := (pushout_exact_p (B := B1) hW (G1 x2 - F1 x2)).mp
      (by rw [map_sub, hF1, hG1, sub_self])
    have hu2 : (p : A2) • g2 u = G2 (g2' x2) - F2 (g2' x2) := by
      rw [← map_smul, hu, map_sub, hcommG, hcommF]
    rw [frobLiftH_spec hW F1 G1 hF1 hG1 x2 u hu, kaehlerMapAlgHom_D, ← hg' x2,
      frobLiftH_spec hW F2 G2 hF2 hG2 (g2' x2) (g2 u) hu2, hg u]
  | zero => simp
  | add z w _ _ hz hw => simp [hz, hw]
  | smul b' z _ hz =>
    rw [LinearMap.map_smul, ← algebraMap_smul B1 b', smul_eq_mul, map_mul, hsq b', hz,
      kaehlerMapAlgHom_smul, LinearMap.map_smul, ← algebraMap_smul B2 (g' b'), smul_eq_mul]

end Naturality

end AlgebraicGeometry.NoriConnectivityLefschetz
