module

public import PaperLib.Algebra.NonAssociative.Structurable.SmirnovOctonion
public import PaperLib.Algebra.NonAssociative.Structurable.SmirnovOrbit
public import Mathlib.Algebra.CharP.Invertible

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Structurability of Smirnov's $35$-Dimensional Octonion Algebra

Proof (under standard Lean axioms) that Smirnov's $35$-dimensional algebra
`StructurableAlgebra.SmirnovAlgebra R`
satisfies Allison's structurable identity (`StructurableAlgebra.IsStructurable R
(SmirnovAlgebra R)`) over an arbitrary commutative ring `R` with `[Invertible (2 : R)]`.

## Main declarations

- `StructurableAlgebra.SmirnovAlgebra.basisElem`,
  `StructurableAlgebra.SmirnovAlgebra.coordLinear`,
  `StructurableAlgebra.SmirnovAlgebra.sum_coordLinear_smul_basisElem`: the $35$-element integral
  basis of `SmirnovAlgebra R` and its coordinate linear forms.
- `StructurableAlgebra.SmirnovAlgebra.two_smul_basisElem_mul`,
  `StructurableAlgebra.SmirnovAlgebra.two_smul_leftOp_basisElem`: exact bridge between the
  combinatorial `Comb` tables `mul2`, `leftOp2` and the algebra operations on `SmirnovAlgebra R`.
- `StructurableAlgebra.SmirnovAlgebra.fanoEquiv`,
  `StructurableAlgebra.SmirnovAlgebra.fanoEquiv_one`,
  `StructurableAlgebra.SmirnovAlgebra.fanoEquiv_star`,
  `StructurableAlgebra.SmirnovAlgebra.fanoEquiv_mul`: lifting of the two signed $\mathrm{PSL}_2(7)$
  Fano generators to unital `star`-algebra automorphisms of `SmirnovAlgebra R`.
- `StructurableAlgebra.SmirnovAlgebra.instIsStructurable`,
  `StructurableAlgebra.SmirnovAlgebra.isStructurable_smirnovAlgebra_rat`: structurability instance
  over any commutative ring with `2` invertible, and concrete witness over `ℚ`.
-/

@[expose] public section

namespace StructurableAlgebra

open PaperLib.StructurableAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SmirnovAlgebra

open SmirnovBasis

private lemma toFin_eq_iff (a b : B7) : a.toFin = b.toFin ↔ a = b :=
  ⟨fun h ↦ by rw [← B7.ofFin_toFin a, h, B7.ofFin_toFin], congrArg B7.toFin⟩

/-- Scalar sign `±1` in `R` attached to a boolean (`true ↦ 1`, `false ↦ -1`). -/
def signVal (R : Type*) [Ring R] (sgn : Bool) : R := if sgn then 1 else -1

/-- Positive boolean sign `signVal R true = 1`. -/
@[simp] theorem signVal_true (R : Type*) [Ring R] : signVal R true = 1 := rfl

/-- Negative boolean sign `signVal R false = -1`. -/
@[simp] theorem signVal_false (R : Type*) [Ring R] : signVal R false = -1 := rfl

/-- Signed integer scalar `±m` in `R` attached to `(sgn, m)`. -/
def scaleVal (R : Type*) [Ring R] (sgn : Bool) (m : Nat) : R :=
  if sgn then (m : R) else -(m : R)

/-- Positive signed integer scalar `scaleVal R true m = m`. -/
@[simp] theorem scaleVal_true (R : Type*) [Ring R] (m : Nat) : scaleVal R true m = (m : R) := rfl

/-- Negative signed integer scalar `scaleVal R false m = -m`. -/
@[simp] theorem scaleVal_false (R : Type*) [Ring R] (m : Nat) : scaleVal R false m = -(m : R) := rfl

section SignScale

variable {R : Type*} [Ring R]

private lemma signVal_bxnor (a b : Bool) :
    signVal R (bxnor a b) = signVal R a * signVal R b := by
  cases a <;> cases b <;> simp [signVal]

private lemma signVal_bnot2 (a : Bool) : signVal R (bnot2 a) = -signVal R a := by
  cases a <;> simp [signVal]

private lemma signVal_mul_self (a : Bool) : signVal R a * signVal R a = 1 := by
  cases a <;> simp [signVal]

@[simp] theorem scaleVal_one (sgn : Bool) : scaleVal R sgn 1 = signVal R sgn := by
  cases sgn <;> simp [scaleVal, signVal]

private lemma scaleVal_bxnor_mul (p s : Bool) (mp ms : Nat) :
    scaleVal R (bxnor p s) (mp * ms) = scaleVal R p mp * scaleVal R s ms := by
  cases p <;> cases s <;> simp [scaleVal, Nat.cast_mul]

private lemma scaleVal_bnot2 (s : Bool) (m : Nat) :
    scaleVal R (bnot2 s) m = -scaleVal R s m := by
  cases s <;> simp [scaleVal]

end SignScale

/-- The $35$-element integral basis of `SmirnovAlgebra R` indexed by `B35`. -/
def basisElem (R : Type*) [CommRing R] [Invertible (2 : R)] : B35 → SmirnovAlgebra R
  | .s a => ofS (ImagOct.basisVec a.toFin)
  | .d a => ofH (symTensor (ImagOct.basisVec a.toFin) (ImagOct.basisVec a.toFin))
  | .o u =>
      ofH ((2 : R) • symTensor (ImagOct.basisVec u.fst.toFin) (ImagOct.basisVec u.snd.toFin))

/-- Evaluation of a single signed basis term `(sgn, m, b)` in `SmirnovAlgebra R`. -/
def evalTerm (R : Type*) [CommRing R] [Invertible (2 : R)] (sgn : Bool) (m : Nat) (b : B35) :
    SmirnovAlgebra R :=
  scaleVal R sgn m • basisElem R b

/-- Evaluation of an unboxed sparse combination `Comb` in `SmirnovAlgebra R`. -/
def evalComb (R : Type*) [CommRing R] [Invertible (2 : R)] : Comb → SmirnovAlgebra R
  | .c0 => 0
  | .c1 s1 m1 b1 => evalTerm R s1 m1 b1
  | .c2 s1 m1 b1 s2 m2 b2 => evalTerm R s1 m1 b1 + evalTerm R s2 m2 b2
  | .c3 s1 m1 b1 s2 m2 b2 s3 m3 b3 =>
      evalTerm R s1 m1 b1 + evalTerm R s2 m2 b2 + evalTerm R s3 m3 b3

/-- Coordinate `R`-linear form on `SmirnovAlgebra R` dual to `basisElem R b`. -/
def coordLinear (R : Type*) [Semiring R] : B35 → (SmirnovAlgebra R →ₗ[R] R)
  | .s a =>
      { toFun := fun x ↦ x.s.toFun a.toFin
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | .d a =>
      { toFun := fun x ↦ x.h.val a.toFin a.toFin
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | .o u =>
      { toFun := fun x ↦ x.h.val u.fst.toFin u.snd.toFin
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }

section CoordLinearSimp

variable {R : Type*} [Semiring R]

@[simp] theorem coordLinear_s_apply (a : B7) (x : SmirnovAlgebra R) :
    coordLinear R (.s a) x = x.s.toFun a.toFin := rfl

@[simp] theorem coordLinear_d_apply (a : B7) (x : SmirnovAlgebra R) :
    coordLinear R (.d a) x = x.h.val a.toFin a.toFin := rfl

@[simp] theorem coordLinear_o_apply (u : P21) (x : SmirnovAlgebra R) :
    coordLinear R (.o u) x = x.h.val u.fst.toFin u.snd.toFin := rfl

end CoordLinearSimp

@[ext]
private structure ModelR (R : Type*) where
  h : B7 → B7 → R
  s : B7 → R

private def castModelZ (R : Type*) [AddGroupWithOne R] (m : ModelZ) : ModelR R where
  h p q := (m.h p q : R)
  s r := (m.s r : R)

private def toModelR {R : Type*} (x : SmirnovAlgebra R) : ModelR R where
  h p q := x.h.val p.toFin q.toFin
  s r := x.s.toFun r.toFin

@[simp] private lemma toModelR_h {R : Type*} (x : SmirnovAlgebra R) (p q : B7) :
    (toModelR x).h p q = x.h.val p.toFin q.toFin := rfl

@[simp] private lemma toModelR_s {R : Type*} (x : SmirnovAlgebra R) (r : B7) :
    (toModelR x).s r = x.s.toFun r.toFin := rfl

@[simp] private lemma castModelZ_h (R : Type*) [AddGroupWithOne R] (m : ModelZ) (p q : B7) :
    (castModelZ R m).h p q = (m.h p q : R) := rfl

@[simp] private lemma castModelZ_s (R : Type*) [AddGroupWithOne R] (m : ModelZ) (r : B7) :
    (castModelZ R m).s r = (m.s r : R) := rfl

private lemma toModelR_injective {R : Type*} : Function.Injective (toModelR (R := R)) := by
  intro x y hxy
  ext i j
  · simpa [toModelR, B7.toFin_ofFin] using
      congrFun (congrFun (congrArg ModelR.h hxy) (B7.ofFin i)) (B7.ofFin j)
  · simpa [toModelR, B7.toFin_ofFin] using
      congrFun (congrArg ModelR.s hxy) (B7.ofFin i)

section RingBridge

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

@[simp] theorem basisElem_s (a : B7) : basisElem R (.s a) = ofS (ImagOct.basisVec a.toFin) := rfl

@[simp] theorem basisElem_d (a : B7) :
    basisElem R (.d a) = ofH (symTensor (ImagOct.basisVec a.toFin) (ImagOct.basisVec a.toFin)) :=
  rfl

@[simp] theorem basisElem_o (u : P21) :
    basisElem R (.o u) =
      ofH ((2 : R) • symTensor (ImagOct.basisVec u.fst.toFin) (ImagOct.basisVec u.snd.toFin)) :=
  rfl

/-- Involution action on `basisElem R b`: `star (basisElem R b) = signVal R (starSign b) • _`. -/
theorem star_basisElem (b : B35) :
    star (basisElem R b) = signVal R (starSign b) • basisElem R b := by
  cases b <;> ext <;> simp

/-- Definitional unfolding of `evalTerm`. -/
@[simp] theorem evalTerm_eq (sgn : Bool) (m : Nat) (b : B35) :
    evalTerm R sgn m b = scaleVal R sgn m • basisElem R b := rfl

@[simp] theorem evalComb_c0 : evalComb R .c0 = 0 := rfl

@[simp] theorem evalComb_c1 (s1 : Bool) (m1 : Nat) (b1 : B35) :
    evalComb R (.c1 s1 m1 b1) = evalTerm R s1 m1 b1 := rfl

@[simp] theorem evalComb_c2 (s1 : Bool) (m1 : Nat) (b1 : B35) (s2 : Bool) (m2 : Nat) (b2 : B35) :
    evalComb R (.c2 s1 m1 b1 s2 m2 b2) = evalTerm R s1 m1 b1 + evalTerm R s2 m2 b2 := rfl

@[simp] theorem evalComb_c3 (s1 : Bool) (m1 : Nat) (b1 : B35) (s2 : Bool) (m2 : Nat) (b2 : B35)
    (s3 : Bool) (m3 : Nat) (b3 : B35) :
    evalComb R (.c3 s1 m1 b1 s2 m2 b2 s3 m3 b3) =
      evalTerm R s1 m1 b1 + evalTerm R s2 m2 b2 + evalTerm R s3 m3 b3 := rfl

private def cellFn (a b : B7) (i j : Fin 7) : R :=
  if i = a.toFin ∧ j = b.toFin then 1 else 0

omit [Invertible (2 : R)] in
private lemma cellFn_eq_mul (a b : B7) (i j : Fin 7) :
    cellFn (R := R) a b i j =
      (ImagOct.basisVec (R := R) a.toFin).toFun i *
        (ImagOct.basisVec (R := R) b.toFin).toFun j := by
  by_cases hi : i = a.toFin <;> by_cases hj : j = b.toFin <;>
    simp [cellFn, ImagOct.basisVec_toFun, hi, hj]

private lemma basisElem_d_val (a : B7) (i j : Fin 7) :
    (basisElem R (.d a)).h.val i j = cellFn a a i j := by
  simp only [basisElem_d, ofH_h, symTensor_apply, ← cellFn_eq_mul, ← two_mul, ← mul_assoc,
    invOf_mul_self, one_mul]

private lemma basisElem_o_val (u : P21) (i j : Fin 7) :
    (basisElem R (.o u)).h.val i j = cellFn u.fst u.snd i j + cellFn u.snd u.fst i j := by
  simp only [basisElem_o, ofH_h, SmirnovSym.smul_val, smul_eq_mul, symTensor_apply,
    ← cellFn_eq_mul, ← mul_assoc, mul_invOf_self, one_mul]

private lemma toModelR_basisElem (b : B35) :
    toModelR (basisElem R b) = castModelZ R (basisModelZ b) := by
  cases b with
  | s a =>
    ext p q
    · simp
    · simp [toFin_eq_iff, eq_comm]
  | d a =>
    ext p q
    · rw [toModelR_h, basisElem_d_val, castModelZ_h]; simp [cellFn, toFin_eq_iff]
    · simp
  | o u =>
    ext p q
    · rw [toModelR_h, basisElem_o_val, castModelZ_h]; simp [cellFn, toFin_eq_iff]
    · simp

private lemma toModelR_evalTerm (sgn : Bool) (m : Nat) (b : B35) :
    toModelR (evalTerm R sgn m b) = castModelZ R (evalTermZ sgn m b) := by
  have hb := toModelR_basisElem (R := R) b
  ext p q
  · have h := congrFun (congrFun (congrArg ModelR.h hb) p) q
    simp only [toModelR_h, castModelZ_h] at h
    cases sgn <;> simp [evalTerm, scaleVal, h]
  · have h := congrFun (congrArg ModelR.s hb) p
    simp only [toModelR_s, castModelZ_s] at h
    cases sgn <;> simp [evalTerm, scaleVal, h]

private lemma toModelR_evalComb (c : Comb) :
    toModelR (evalComb R c) = castModelZ R (evalCombZ c) := by
  cases c with
  | c0 => ext <;> simp
  | c1 s1 m1 b1 => exact toModelR_evalTerm s1 m1 b1
  | c2 s1 m1 b1 s2 m2 b2 =>
    have h1 := toModelR_evalTerm (R := R) s1 m1 b1
    have h2 := toModelR_evalTerm (R := R) s2 m2 b2
    ext p q
    · have hh1 := congrFun (congrFun (congrArg ModelR.h h1) p) q
      have hh2 := congrFun (congrFun (congrArg ModelR.h h2) p) q
      simp only [toModelR_h, castModelZ_h] at hh1 hh2
      rw [toModelR_h, evalComb_c2, add_h, SmirnovSym.add_val, castModelZ_h, evalCombZ_c2,
        ModelZ.add_h, Int.cast_add, hh1, hh2]
    · have hs1 := congrFun (congrArg ModelR.s h1) p
      have hs2 := congrFun (congrArg ModelR.s h2) p
      simp only [toModelR_s, castModelZ_s] at hs1 hs2
      rw [toModelR_s, evalComb_c2, add_s, ImagOct.add_toFun, castModelZ_s, evalCombZ_c2,
        ModelZ.add_s, Int.cast_add, hs1, hs2]
  | c3 s1 m1 b1 s2 m2 b2 s3 m3 b3 =>
    have h1 := toModelR_evalTerm (R := R) s1 m1 b1
    have h2 := toModelR_evalTerm (R := R) s2 m2 b2
    have h3 := toModelR_evalTerm (R := R) s3 m3 b3
    ext p q
    · have hh1 := congrFun (congrFun (congrArg ModelR.h h1) p) q
      have hh2 := congrFun (congrFun (congrArg ModelR.h h2) p) q
      have hh3 := congrFun (congrFun (congrArg ModelR.h h3) p) q
      simp only [toModelR_h, castModelZ_h] at hh1 hh2 hh3
      rw [toModelR_h, evalComb_c3, add_h, SmirnovSym.add_val, add_h, SmirnovSym.add_val,
        castModelZ_h, evalCombZ_c3, ModelZ.add_h, ModelZ.add_h, Int.cast_add, Int.cast_add,
        hh1, hh2, hh3]
    · have hs1 := congrFun (congrArg ModelR.s h1) p
      have hs2 := congrFun (congrArg ModelR.s h2) p
      have hs3 := congrFun (congrArg ModelR.s h3) p
      simp only [toModelR_s, castModelZ_s] at hs1 hs2 hs3
      rw [toModelR_s, evalComb_c3, add_s, ImagOct.add_toFun, add_s, ImagOct.add_toFun,
        castModelZ_s, evalCombZ_c3, ModelZ.add_s, ModelZ.add_s, Int.cast_add, Int.cast_add,
        hs1, hs2, hs3]

/-! ### 2. Exact bridge from `mul2` and `leftOp2` to `SmirnovAlgebra R` -/

omit [Invertible (2 : R)] in
private lemma sum_diag_cellFn (a b : B7) :
    (∑ i : Fin 7, cellFn (R := R) a b i i) = if a = b then 1 else 0 := by
  rw [Finset.sum_eq_single a.toFin (fun i _ hi ↦ by simp [cellFn, hi])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [cellFn, toFin_eq_iff]

omit [Invertible (2 : R)] in
private lemma sum2_cellFn (a b : B7) (F : Fin 7 → Fin 7 → R) :
    (∑ i : Fin 7, ∑ j : Fin 7, cellFn (R := R) a b i j * F i j) = F a.toFin b.toFin := by
  rw [Finset.sum_eq_single a.toFin
    (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [cellFn, hi])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single b.toFin (fun j _ hj ↦ by simp [cellFn, hj])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [cellFn]

private lemma sumHCell_cast (x : B35) (L : (Fin 7 → Fin 7 → R) → R) (f : B7 → B7 → ℤ)
    (h0 : L 0 = 0)
    (hadd : ∀ M₁ M₂, L (fun i j ↦ M₁ i j + M₂ i j) = L M₁ + L M₂)
    (hcell : ∀ a b, L (cellFn a b) = (f a b : R)) :
    L (basisElem R x).h.val = (sumHCell x f : R) := by
  cases x with
  | s a =>
    change L 0 = (0 : ℤ)
    simpa using h0
  | d a =>
    have hval : (basisElem R (.d a)).h.val = cellFn a a :=
      funext fun i ↦ funext (basisElem_d_val a i)
    rw [hval, hcell, sumHCell_d]
  | o u =>
    have hval : (basisElem R (.o u)).h.val =
        fun i j ↦ cellFn u.fst u.snd i j + cellFn u.snd u.fst i j :=
      funext fun i ↦ funext (basisElem_o_val u i)
    rw [hval, hadd, hcell, hcell, sumHCell_o, Int.cast_add]

private def odotHHFn (M N : Fin 7 → Fin 7 → R) (p q : Fin 7) : R :=
  (2 : R) * ((2 : R) * (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
      M i j * N k l * (octStruct i k p : R) * (octStruct j l q : R)) -
    (2 : R) * (∑ i : Fin 7, M i i) * N p q -
    (2 : R) * (∑ i : Fin 7, N i i) * M p q)

omit [Invertible (2 : R)] in
private lemma odotHHFn_cell (a b c d p q : B7) :
    odotHHFn (cellFn (R := R) a b) (cellFn c d) p.toFin q.toFin = (odotCell2Z a b c d p q : R) := by
  dsimp only [odotHHFn]
  have h4 : (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
      cellFn (R := R) a b i j * cellFn c d k l *
        (octStruct i k p.toFin : R) * (octStruct j l q.toFin : R)) =
      (octStruct a.toFin c.toFin p.toFin : R) * (octStruct b.toFin d.toFin q.toFin : R) := by
    have hrew : ∀ i j : Fin 7, (∑ k : Fin 7, ∑ l : Fin 7,
        cellFn (R := R) a b i j * cellFn c d k l *
          (octStruct i k p.toFin : R) * (octStruct j l q.toFin : R)) =
        cellFn a b i j * ∑ k : Fin 7, ∑ l : Fin 7, cellFn c d k l *
          ((octStruct i k p.toFin : R) * (octStruct j l q.toFin : R)) := fun i j ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hrew, sum2_cellFn c d]
    exact sum2_cellFn a b _
  rw [h4, sum_diag_cellFn, sum_diag_cellFn, odotCell2Z_eq]
  simp only [cellFn, toFin_eq_iff, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  push_cast
  have hm1 : (2 : R) * (if a = b then 1 else 0) * (if p = c ∧ q = d then 1 else 0) =
      if a = b ∧ p = c ∧ q = d then 2 else 0 := by
    by_cases h1 : a = b <;> by_cases h2 : p = c ∧ q = d <;> simp [h1, h2]
  have hm2 : (2 : R) * (if c = d then 1 else 0) * (if p = a ∧ q = b then 1 else 0) =
      if c = d ∧ p = a ∧ q = b then 2 else 0 := by
    by_cases h1 : c = d <;> by_cases h2 : p = a ∧ q = b <;> simp [h1, h2]
  have hc1 : (2 : R) * (if a = b ∧ p = c ∧ q = d then 2 else 0) =
      if a = b ∧ p = c ∧ q = d then 4 else 0 := by split_ifs <;> norm_num
  have hc2 : (2 : R) * (if c = d ∧ p = a ∧ q = b then 2 else 0) =
      if c = d ∧ p = a ∧ q = b then 4 else 0 := by split_ifs <;> norm_num
  rw [hm1, hm2, mul_sub, mul_sub, hc1, hc2]; ring

private lemma two_mul_odotHH_basisElem (x y : B35) (p q : B7) :
    (2 : R) * (odotHH (basisElem R x).h (basisElem R y).h).val p.toFin q.toFin =
      ((sumHCell x fun a b ↦ sumHCell y fun c d ↦ odotCell2Z a b c d p q) : R) := by
  change odotHHFn (basisElem R x).h.val (basisElem R y).h.val p.toFin q.toFin = _
  refine sumHCell_cast x (fun M ↦ odotHHFn M (basisElem R y).h.val p.toFin q.toFin) _
    (by simp [odotHHFn]) (fun M₁ M₂ ↦ ?_) (fun a b ↦ ?_)
  · dsimp only [odotHHFn]
    have hs : (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
        (M₁ i j + M₂ i j) * (basisElem R y).h.val k l *
          (octStruct i k p.toFin : R) * (octStruct j l q.toFin : R)) =
        (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
          M₁ i j * (basisElem R y).h.val k l *
            (octStruct i k p.toFin : R) * (octStruct j l q.toFin : R)) +
        (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
          M₂ i j * (basisElem R y).h.val k l *
            (octStruct i k p.toFin : R) * (octStruct j l q.toFin : R)) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hs, Finset.sum_add_distrib]; ring
  · refine sumHCell_cast y (fun N ↦ odotHHFn (cellFn a b) N p.toFin q.toFin) _
      (by simp [odotHHFn]) (fun N₁ N₂ ↦ ?_) (fun c d ↦ odotHHFn_cell a b c d p q)
    dsimp only [odotHHFn]
    have hs : (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
        cellFn (R := R) a b i j * (N₁ k l + N₂ k l) *
          (octStruct i k p.toFin : R) * (octStruct j l q.toFin : R)) =
        (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
          cellFn a b i j * N₁ k l * (octStruct i k p.toFin : R) * (octStruct j l q.toFin : R)) +
        (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7,
          cellFn a b i j * N₂ k l * (octStruct i k p.toFin : R) * (octStruct j l q.toFin : R)) := by
      simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    rw [hs, Finset.sum_add_distrib]; ring

private def brHHFn (M N : Fin 7 → Fin 7 → R) (r : Fin 7) : R :=
  ∑ j : Fin 7, ∑ i : Fin 7, ∑ l : Fin 7, -(8 : R) * M j i * N i l * (octStruct j l r : R)

omit [Invertible (2 : R)] in
private lemma brHHFn_cell (a b c d r : B7) :
    brHHFn (cellFn (R := R) a b) (cellFn c d) r.toFin = (brHHCellZ a b c d r : R) := by
  dsimp only [brHHFn]
  have hrew : ∀ j i : Fin 7, (∑ l : Fin 7,
      -(8 : R) * cellFn (R := R) a b j i * cellFn c d i l * (octStruct j l r.toFin : R)) =
      cellFn a b j i * ∑ l : Fin 7, cellFn c d i l * (-(8 : R) * (octStruct j l r.toFin : R)) :=
    fun j i ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hrew]
  rw [sum2_cellFn a b, Finset.sum_eq_single d.toFin
    (fun l _ hl ↦ by simp [cellFn, hl]) (fun h ↦ (h (Finset.mem_univ _)).elim), brHHCellZ_eq]
  simp only [cellFn, toFin_eq_iff, and_true]
  by_cases hbc : b = c <;> simp [hbc]

private lemma bracketHH_basisElem (x y : B35) (r : B7) :
    (bracketHH (basisElem R x).h (basisElem R y).h).toFun r.toFin =
      ((sumHCell x fun a b ↦ sumHCell y fun c d ↦ brHHCellZ a b c d r) : R) := by
  change brHHFn (basisElem R x).h.val (basisElem R y).h.val r.toFin = _
  refine sumHCell_cast x (fun M ↦ brHHFn M (basisElem R y).h.val r.toFin) _
    (by simp [brHHFn]) (fun M₁ M₂ ↦ ?_) (fun a b ↦ ?_)
  · dsimp only [brHHFn]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  · refine sumHCell_cast y (fun N ↦ brHHFn (cellFn a b) N r.toFin) _
      (by simp [brHHFn]) (fun N₁ N₂ ↦ ?_) (fun c d ↦ brHHFn_cell a b c d r)
    dsimp only [brHHFn]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bracketSH_basisElem (k : B7) (y : B35) (p q : B7) :
    (bracketSH (ImagOct.basisVec k.toFin) (basisElem R y).h).val p.toFin q.toFin =
      ((sumHCell y fun c d ↦ brSHCellZ k c d p q) : R) := by
  rw [bracketSH_malcevBasis_apply]
  refine sumHCell_cast y
    (fun N : Fin 7 → Fin 7 → R ↦
      ∑ i : Fin 7, ((2 : R) * (octStruct k.toFin i p.toFin : R) * N i q.toFin +
        (2 : R) * (octStruct k.toFin i q.toFin : R) * N i p.toFin))
    (fun c d ↦ brSHCellZ k c d p q)
    (by simp)
    (fun N₁ N₂ ↦ by
      dsimp only
      trans (∑ i : Fin 7, (((2 : R) * (octStruct k.toFin i p.toFin : R) * N₁ i q.toFin +
          (2 : R) * (octStruct k.toFin i q.toFin : R) * N₁ i p.toFin) +
        ((2 : R) * (octStruct k.toFin i p.toFin : R) * N₂ i q.toFin +
          (2 : R) * (octStruct k.toFin i q.toFin : R) * N₂ i p.toFin)))
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_add_distrib)
    (fun c d ↦ ?_)
  rw [Finset.sum_add_distrib,
    Finset.sum_eq_single c.toFin (fun i _ hi ↦ by simp [cellFn, hi])
      (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single c.toFin (fun i _ hi ↦ by simp [cellFn, hi])
      (fun h ↦ (h (Finset.mem_univ _)).elim), brSHCellZ_eq]
  simp only [cellFn, true_and, toFin_eq_iff, eq_comm (a := d)]
  by_cases h1 : q = d <;> by_cases h2 : p = d <;> simp [h1, h2]

private lemma two_mul_odotSH_basisElem (k : B7) (y : B35) (r : B7) :
    (2 : R) * (odotSH (ImagOct.basisVec k.toFin) (basisElem R y).h).toFun r.toFin =
      ((sumHCell y fun c d ↦ odotSHCell2Z k c d r) : R) := by
  rw [odotSH_apply]
  have hsum2 : (∑ i : Fin 7, (basisElem R y).h.val r.toFin i *
      (ImagOct.basisVec k.toFin).toFun i) = (basisElem R y).h.val r.toFin k.toFin := by
    rw [Finset.sum_eq_single k.toFin
      (fun i _ hi ↦ by simp [ImagOct.basisVec_toFun, hi])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [ImagOct.basisVec_toFun]
  rw [hsum2, ImagOct.basisVec_toFun]
  refine sumHCell_cast y
    (fun N : Fin 7 → Fin 7 → R ↦ (2 : R) * (-(2 : R) * (∑ i : Fin 7, N i i) *
      (if r.toFin = k.toFin then 1 else 0) - (2 : R) * N r.toFin k.toFin))
    (fun c d ↦ odotSHCell2Z k c d r)
    (by simp) (fun N₁ N₂ ↦ by rw [Finset.sum_add_distrib]; ring) (fun c d ↦ ?_)
  rw [sum_diag_cellFn, odotSHCell2Z_eq]
  simp only [cellFn, toFin_eq_iff, Int.cast_add]
  push_cast
  have hm : -(2 : R) * (if c = d then 1 else 0) * (if r = k then 1 else 0) =
      if c = d ∧ r = k then -2 else 0 := by
    by_cases h1 : c = d <;> by_cases h2 : r = k <;> simp [h1, h2]
  have hc1 : (2 : R) * (if c = d ∧ r = k then -2 else 0) =
      if c = d ∧ r = k then -4 else 0 := by split_ifs <;> norm_num
  have hc2 : (2 : R) * ((2 : R) * if r = c ∧ k = d then 1 else 0) =
      -(if r = c ∧ k = d then (-4 : R) else 0) := by split_ifs <;> norm_num
  rw [hm, mul_sub, hc1, hc2]; ring

private lemma two_smul_mul_eq (u v : SmirnovAlgebra R) :
    (2 : R) • (u * v) = (2 : R) • odot u v + bracket u v := by
  rw [mul_def, smul_add, smul_smul, mul_invOf_self, one_smul]

private lemma toModelR_two_smul_basisElem_mul (x y : B35) :
    toModelR ((2 : R) • (basisElem R x * basisElem R y)) = castModelZ R (mul2ModelZ x y) := by
  rw [two_smul_mul_eq]
  let zHss : B7 → B7 → ℤ := fun p q ↦ match x, y with
    | .s a, .s b => Int.add (cond (band2 (b7Beq p a) (b7Beq q b)) 1 0)
        (cond (band2 (b7Beq q a) (b7Beq p b)) 1 0)
    | _, _ => 0
  let zHsh1 : B7 → B7 → ℤ := fun p q ↦ match x with
    | .s a => sumHCell y fun c d ↦ brSHCellZ a c d p q | _ => 0
  let zHsh2 : B7 → B7 → ℤ := fun p q ↦ match y with
    | .s b => sumHCell x fun a b0 ↦ brSHCellZ b a b0 p q | _ => 0
  let zSsh1 : B7 → ℤ := fun p ↦ match x with
    | .s a => sumHCell y fun c d ↦ odotSHCell2Z a c d p | _ => 0
  let zSsh2 : B7 → ℤ := fun p ↦ match y with
    | .s b => sumHCell x fun a b0 ↦ odotSHCell2Z b a b0 p | _ => 0
  let zSss : B7 → ℤ := fun p ↦ match x, y with
    | .s a, .s b => Int.mul 2 (octB7 a b p) | _, _ => 0
  ext p q
  · simp only [toModelR_h, add_h, smul_h, odot_h, bracket_h, SmirnovSym.add_val, SmirnovSym.sub_val,
      SmirnovSym.smul_val, smul_eq_mul, mul_add, two_mul_odotHH_basisElem, castModelZ_h, mul2ModelZ]
    have hss : (2 : R) * (symTensor (basisElem R x).s (basisElem R y).s).val p.toFin q.toFin =
        (zHss p q : R) := by
      dsimp only [zHss]
      rcases x with a | a | u <;> rcases y with b | b | v <;>
        simp only [basisElem_s, basisElem_d, basisElem_o, ofS_s, ofH_s, symTensor_zero_left,
          symTensor_zero_right, SmirnovSym.zero_val, mul_zero, Int.cast_zero, symTensor_apply,
          ← mul_assoc, mul_invOf_self, one_mul, ImagOct.basisVec_toFun, toFin_eq_iff,
          Int.add_def, Int.cast_add, band2_eq, b7Beq_eq_decide]
      split_ifs <;> simp_all
    have hsh1 : (bracketSH (basisElem R x).s (basisElem R y).h).val p.toFin q.toFin =
        (zHsh1 p q : R) := by
      dsimp only [zHsh1]
      cases x with
      | s a => rw [basisElem_s, ofS_s, bracketSH_basisElem]
      | d a => simp [bracketSH_apply]
      | o u => simp [bracketSH_apply]
    have hsh2 : (bracketSH (basisElem R y).s (basisElem R x).h).val p.toFin q.toFin =
        (zHsh2 p q : R) := by
      dsimp only [zHsh2]
      cases y with
      | s b => rw [basisElem_s, ofS_s, bracketSH_basisElem]
      | d b => simp [bracketSH_apply]
      | o v => simp [bracketSH_apply]
    rw [hss, hsh1, hsh2]
    change _ = ((((sumHCell x fun a b ↦ sumHCell y fun c d ↦ odotCell2Z a b c d p q) +
      zHss p q + zHsh1 p q - zHsh2 p q) : ℤ) : R)
    push_cast; ring
  · simp only [toModelR_s, add_s, smul_s, odot_s, bracket_s, ImagOct.add_toFun, ImagOct.smul_toFun,
      smul_eq_mul, mul_add, bracketHH_basisElem, castModelZ_s, mul2ModelZ]
    have ssh1 : (2 : R) * (odotSH (basisElem R x).s (basisElem R y).h).toFun p.toFin =
        (zSsh1 p : R) := by
      dsimp only [zSsh1]
      cases x with
      | s a => rw [basisElem_s, ofS_s, two_mul_odotSH_basisElem]
      | d a => simp [odotSH_apply]
      | o u => simp [odotSH_apply]
    have ssh2 : (2 : R) * (odotSH (basisElem R y).s (basisElem R x).h).toFun p.toFin =
        (zSsh2 p : R) := by
      dsimp only [zSsh2]
      cases y with
      | s b => rw [basisElem_s, ofS_s, two_mul_odotSH_basisElem]
      | d b => simp [odotSH_apply]
      | o v => simp [odotSH_apply]
    have sss : (malcevBracket (basisElem R x).s (basisElem R y).s).toFun p.toFin =
        (zSss p : R) := by
      rcases x with a | a | u <;> rcases y with b | b | v <;> dsimp only [zSss]
      · rw [basisElem_s, basisElem_s, ofS_s, ofS_s, malcevBracket_basis_basis,
          octB7_eq_octStruct, Int.mul_def, Int.cast_mul, Int.cast_ofNat]
      all_goals simp
    rw [ssh1, ssh2, sss]
    change _ = ((((sumHCell x fun a b ↦ sumHCell y fun c d ↦ brHHCellZ a b c d p) +
      zSsh1 p + zSsh2 p + zSss p) : ℤ) : R)
    push_cast; ring

/-- Exact formula `(2 : R) • (basisElem R x * basisElem R y) = evalComb R (mul2 x y)`. -/
theorem two_smul_basisElem_mul (x y : B35) :
    (2 : R) • (basisElem R x * basisElem R y) = evalComb R (mul2 x y) := by
  apply toModelR_injective
  rw [toModelR_two_smul_basisElem_mul, ← evalCombZ_mul2, toModelR_evalComb]

/-- Exact formula
`(2 : R) • leftOp R (basisElem R z) (basisElem R w) = evalComb R (leftOp2 z w)`. -/
theorem two_smul_leftOp_basisElem (z w : B35) :
    (2 : R) • leftOp R (basisElem R z) (basisElem R w) = evalComb R (leftOp2 z w) := by
  apply toModelR_injective
  rw [toModelR_evalComb, evalCombZ_leftOp2]
  cases z with
  | s a =>
    have hskew : star (basisElem R (.s a)) = -basisElem R (.s a) := by
      rw [star_basisElem]; simp
    rw [leftOp_apply_of_skew R hskew, smul_add, two_smul_basisElem_mul,
      smul_comm (2 : R) (2 : R), two_smul_basisElem_mul]
    have hzw := toModelR_evalComb (R := R) (mul2 (.s a) w)
    have hwz := toModelR_evalComb (R := R) (mul2 w (.s a))
    rw [evalCombZ_mul2] at hzw hwz
    ext p q
    · have hh1 := congrFun (congrFun (congrArg ModelR.h hzw) p) q
      have hh2 := congrFun (congrFun (congrArg ModelR.h hwz) p) q
      simp only [toModelR_h, castModelZ_h] at hh1 hh2
      simp [leftOp2ModelZ, hh1, hh2]
    · have hs1 := congrFun (congrArg ModelR.s hzw) p
      have hs2 := congrFun (congrArg ModelR.s hwz) p
      simp only [toModelR_s, castModelZ_s] at hs1 hs2
      simp [leftOp2ModelZ, hs1, hs2]
  | d a =>
    have hsym : star (basisElem R (.d a)) = basisElem R (.d a) := by rw [star_basisElem]; simp
    rw [leftOp_apply, hsym, sub_self, mul_zero, add_zero, toModelR_two_smul_basisElem_mul,
      leftOp2ModelZ]
  | o u =>
    have hsym : star (basisElem R (.o u)) = basisElem R (.o u) := by rw [star_basisElem]; simp
    rw [leftOp_apply, hsym, sub_self, mul_zero, add_zero, toModelR_two_smul_basisElem_mul,
      leftOp2ModelZ]

/-! ### 3. Soundness of the CPS reducer `checkQuad` -/

private def slotElem (g : G8) (p n : Nat) (s : B7) : SmirnovAlgebra R :=
  ((p : R) - (n : R)) • basisElem R (unslot g s)

private def evalSlots (g : G8) (p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 : Nat) :
    SmirnovAlgebra R :=
  slotElem g p0 n0 .e0 + slotElem g p1 n1 .e1 + slotElem g p2 n2 .e2 + slotElem g p3 n3 .e3 +
    slotElem g p4 n4 .e4 + slotElem g p5 n5 .e5 + slotElem g p6 n6 .e6

private def KontSpec (g : G8) (X : SmirnovAlgebra R) (k : Kont) : Prop :=
  ∀ p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 : Nat,
    k p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 = true →
      evalSlots (R := R) g p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 + X = 0

private lemma spec_congr {g : G8} {X Y : SmirnovAlgebra R} {k : Kont} (hXY : X = Y)
    (hk : KontSpec g Y k) : KontSpec g X k := hXY ▸ hk

private lemma spec_finishK (g : G8) : KontSpec (R := R) g 0 finishK := by
  intro p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 h
  rw [finishK_apply] at h
  simp only [band2_eq, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := h
  subst e0 e1 e2 e3 e4 e5 e6
  simp [evalSlots, slotElem]

private lemma slotElem_add_pos {s : B7} (g : G8) (p n m : Nat) (b : B35) (hb : grade b = g)
    (hs : bSlot b = s) :
    slotElem (R := R) g (p + m) n s = slotElem g p n s + evalTerm R true m b := by
  have hun : unslot g s = b := by rw [← hs, ← hb, unslot_grade_bSlot]
  simp only [slotElem, evalTerm, scaleVal, ↓reduceIte, hun, Nat.cast_add]
  rw [show (p : R) + (m : R) - (n : R) = ((p : R) - (n : R)) + (m : R) by ring, add_smul]

private lemma slotElem_add_neg {s : B7} (g : G8) (p n m : Nat) (b : B35) (hb : grade b = g)
    (hs : bSlot b = s) :
    slotElem (R := R) g p (n + m) s = slotElem g p n s + evalTerm R false m b := by
  have hun : unslot g s = b := by rw [← hs, ← hb, unslot_grade_bSlot]
  simp only [slotElem, evalTerm, scaleVal, Bool.false_eq_true, ↓reduceIte, hun, Nat.cast_add]
  rw [show (p : R) - ((n : R) + (m : R)) = ((p : R) - (n : R)) + -(m : R) by ring, add_smul]

private lemma spec_addOneK {g : G8} {X : SmirnovAlgebra R} {k : Kont}
    (sgn : Bool) (m : Nat) (b : B35) (hb : grade b = g) (hk : KontSpec g X k) :
    KontSpec g (evalTerm R sgn m b + X) (addOneK sgn m b k) := by
  intro p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 h
  rw [addOneK_apply] at h
  cases hs : bSlot b <;> cases sgn
  · have h0 := hk p0 (n0 + m) p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 (by simpa [hs] using h)
    dsimp only [evalSlots] at h0 ⊢; rw [slotElem_add_neg (R := R) g p0 n0 m b hb hs] at h0
    rw [← h0]; abel
  · have h0 := hk (p0 + m) n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 (by simpa [hs] using h)
    dsimp only [evalSlots] at h0 ⊢; rw [slotElem_add_pos (R := R) g p0 n0 m b hb hs] at h0
    rw [← h0]; abel
  · have h0 := hk p0 n0 p1 (n1 + m) p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 (by simpa [hs] using h)
    dsimp only [evalSlots] at h0 ⊢; rw [slotElem_add_neg (R := R) g p1 n1 m b hb hs] at h0
    rw [← h0]; abel
  · have h0 := hk p0 n0 (p1 + m) n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 (by simpa [hs] using h)
    dsimp only [evalSlots] at h0 ⊢; rw [slotElem_add_pos (R := R) g p1 n1 m b hb hs] at h0
    rw [← h0]; abel
  · have h0 := hk p0 n0 p1 n1 p2 (n2 + m) p3 n3 p4 n4 p5 n5 p6 n6 (by simpa [hs] using h)
    dsimp only [evalSlots] at h0 ⊢; rw [slotElem_add_neg (R := R) g p2 n2 m b hb hs] at h0
    rw [← h0]; abel
  · have h0 := hk p0 n0 p1 n1 (p2 + m) n2 p3 n3 p4 n4 p5 n5 p6 n6 (by simpa [hs] using h)
    dsimp only [evalSlots] at h0 ⊢; rw [slotElem_add_pos (R := R) g p2 n2 m b hb hs] at h0
    rw [← h0]; abel
  · have h0 := hk p0 n0 p1 n1 p2 n2 p3 (n3 + m) p4 n4 p5 n5 p6 n6 (by simpa [hs] using h)
    dsimp only [evalSlots] at h0 ⊢; rw [slotElem_add_neg (R := R) g p3 n3 m b hb hs] at h0
    rw [← h0]; abel
  · have h0 := hk p0 n0 p1 n1 p2 n2 (p3 + m) n3 p4 n4 p5 n5 p6 n6 (by simpa [hs] using h)
    dsimp only [evalSlots] at h0 ⊢; rw [slotElem_add_pos (R := R) g p3 n3 m b hb hs] at h0
    rw [← h0]; abel
  · have h0 := hk p0 n0 p1 n1 p2 n2 p3 n3 p4 (n4 + m) p5 n5 p6 n6 (by simpa [hs] using h)
    dsimp only [evalSlots] at h0 ⊢; rw [slotElem_add_neg (R := R) g p4 n4 m b hb hs] at h0
    rw [← h0]; abel
  · have h0 := hk p0 n0 p1 n1 p2 n2 p3 n3 (p4 + m) n4 p5 n5 p6 n6 (by simpa [hs] using h)
    dsimp only [evalSlots] at h0 ⊢; rw [slotElem_add_pos (R := R) g p4 n4 m b hb hs] at h0
    rw [← h0]; abel
  · have h0 := hk p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 (n5 + m) p6 n6 (by simpa [hs] using h)
    dsimp only [evalSlots] at h0 ⊢; rw [slotElem_add_neg (R := R) g p5 n5 m b hb hs] at h0
    rw [← h0]; abel
  · have h0 := hk p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 (p5 + m) n5 p6 n6 (by simpa [hs] using h)
    dsimp only [evalSlots] at h0 ⊢; rw [slotElem_add_pos (R := R) g p5 n5 m b hb hs] at h0
    rw [← h0]; abel
  · have h0 := hk p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 (n6 + m) (by simpa [hs] using h)
    dsimp only [evalSlots] at h0 ⊢; rw [slotElem_add_neg (R := R) g p6 n6 m b hb hs] at h0
    rw [← h0]; abel
  · have h0 := hk p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 (p6 + m) n6 (by simpa [hs] using h)
    dsimp only [evalSlots] at h0 ⊢; rw [slotElem_add_pos (R := R) g p6 n6 m b hb hs] at h0
    rw [← h0]; abel

private lemma evalTerm_bxnor (ps s1 : Bool) (ms m1 : Nat) (b1 : B35) :
    evalTerm R (bxnor ps s1) (ms * m1) b1 = scaleVal R ps ms • evalTerm R s1 m1 b1 := by
  rw [evalTerm, evalTerm, scaleVal_bxnor_mul, smul_smul]

private lemma spec_addCombK {g : G8} {X : SmirnovAlgebra R} {k : Kont}
    (ps : Bool) (ms : Nat) (c : Comb) (hc : combGradeOk g c = true) (hk : KontSpec g X k) :
    KontSpec g (scaleVal R ps ms • evalComb R c + X) (addCombK ps ms c k) := by
  cases c with
  | c0 => simpa using hk
  | c1 s1 m1 b1 =>
    rw [addCombK_c1]
    have hb1 : grade b1 = g := of_decide_eq_true hc
    exact spec_congr (by rw [evalComb_c1, ← evalTerm_bxnor])
      (spec_addOneK _ _ b1 hb1 hk)
  | c2 s1 m1 b1 s2 m2 b2 =>
    rw [addCombK_c2]
    rw [combGradeOk_c2, Bool.and_eq_true] at hc
    exact spec_congr (by rw [evalComb_c2, smul_add, add_assoc, ← evalTerm_bxnor, ← evalTerm_bxnor])
      (spec_addOneK _ _ b1 (of_decide_eq_true hc.1)
        (spec_addOneK _ _ b2 (of_decide_eq_true hc.2) hk))
  | c3 s1 m1 b1 s2 m2 b2 s3 m3 b3 =>
    rw [addCombK_c3]
    rw [combGradeOk_c3, Bool.and_eq_true, Bool.and_eq_true] at hc
    exact spec_congr (by
        rw [evalComb_c3, smul_add, smul_add, add_assoc, add_assoc,
          ← evalTerm_bxnor, ← evalTerm_bxnor, ← evalTerm_bxnor])
      (spec_addOneK _ _ b1 (of_decide_eq_true hc.1.1)
        (spec_addOneK _ _ b2 (of_decide_eq_true hc.1.2)
          (spec_addOneK _ _ b3 (of_decide_eq_true hc.2) hk)))

private lemma spec_addMulLeftK {g ga : G8} {X : SmirnovAlgebra R} {k : Kont}
    (ps : Bool) (ms : Nat) (c : Comb) (b : B35)
    (hc : combGradeOk ga c = true) (hg : gxor ga (grade b) = g) (hk : KontSpec g X k) :
    KontSpec g (scaleVal R ps ms • ((2 : R) • (evalComb R c * basisElem R b)) + X)
      (addMulLeftK ps ms c b k) := by
  have h1 (s : Bool) (m : Nat) (a : B35) (ha : grade a = ga) {Y : SmirnovAlgebra R} {k' : Kont}
      (hk' : KontSpec g Y k') :
      KontSpec g (scaleVal R ps ms • ((2 : R) • (evalTerm R s m a * basisElem R b)) + Y)
        (addCombK (bxnor ps s) (ms * m) (mul2 a b) k') := by
    have hgr : combGradeOk g (mul2 a b) = true := by rw [← hg, ← ha]; exact combGradeOk_mul2 a b
    refine spec_congr ?_ (spec_addCombK (bxnor ps s) (ms * m) (mul2 a b) hgr hk')
    rw [evalTerm, smul_mul_assoc, smul_comm (2 : R), two_smul_basisElem_mul,
      smul_smul, ← scaleVal_bxnor_mul]
  cases c with
  | c0 => simpa using hk
  | c1 s1 m1 a1 => rw [addMulLeftK_c1]; exact h1 s1 m1 a1 (of_decide_eq_true hc) hk
  | c2 s1 m1 a1 s2 m2 a2 =>
    rw [addMulLeftK_c2]
    rw [combGradeOk_c2, Bool.and_eq_true] at hc
    refine spec_congr (by rw [evalComb_c2, add_mul, smul_add, smul_add, add_assoc])
      (h1 s1 m1 a1 (of_decide_eq_true hc.1) (h1 s2 m2 a2 (of_decide_eq_true hc.2) hk))
  | c3 s1 m1 a1 s2 m2 a2 s3 m3 a3 =>
    rw [addMulLeftK_c3]
    rw [combGradeOk_c3, Bool.and_eq_true, Bool.and_eq_true] at hc
    refine spec_congr
      (by rw [evalComb_c3, add_mul, add_mul, smul_add, smul_add, smul_add, smul_add,
        add_assoc, add_assoc])
      (h1 s1 m1 a1 (of_decide_eq_true hc.1.1)
        (h1 s2 m2 a2 (of_decide_eq_true hc.1.2) (h1 s3 m3 a3 (of_decide_eq_true hc.2) hk)))

private lemma spec_addLeftOfOneMulK {g : G8} {X : SmirnovAlgebra R} {k : Kont}
    (z : B35) (p0 : Bool) (m0 : Nat) (a b : B35)
    (hg : gxor (grade z) (gxor (grade a) (grade b)) = g) (hk : KontSpec g X k) :
    KontSpec g
      (scaleVal R p0 m0 • ((4 : R) • leftOp R (basisElem R z) (basisElem R a * basisElem R b)) + X)
      (addLeftOfOneMulK z p0 m0 a b k) := by
  rw [addLeftOfOneMulK_def]
  have hab_gr := combGradeOk_mul2 a b
  have hab_val := two_smul_basisElem_mul (R := R) a b
  have h4 : (4 : R) • leftOp R (basisElem R z) (basisElem R a * basisElem R b) =
      (2 : R) • leftOp R (basisElem R z) (evalComb R (mul2 a b)) := by
    rw [← hab_val, map_smul, smul_smul]; norm_num
  rw [h4]
  have hterm (u : Bool) (n : Nat) (d : B35) (hd : grade d = gxor (grade a) (grade b))
      {Y : SmirnovAlgebra R} {k' : Kont} (hk' : KontSpec g Y k') :
      KontSpec g
        (scaleVal R p0 m0 • ((2 : R) • leftOp R (basisElem R z) (evalTerm R u n d)) + Y)
        (addCombK (bxnor p0 u) (m0 * n) (leftOp2 z d) k') := by
    have hgr : combGradeOk g (leftOp2 z d) = true := by
      rw [← hg, ← hd]; exact combGradeOk_leftOp2 z d
    refine spec_congr ?_ (spec_addCombK (bxnor p0 u) (m0 * n) (leftOp2 z d) hgr hk')
    rw [evalTerm, map_smul, smul_comm (2 : R), two_smul_leftOp_basisElem, smul_smul,
      ← scaleVal_bxnor_mul]
  generalize mul2 a b = d at hab_gr ⊢
  cases d with
  | c0 => simpa using hk
  | c1 u1 n1 d1 => exact hterm u1 n1 d1 (of_decide_eq_true hab_gr) hk
  | c2 u1 n1 d1 u2 n2 d2 =>
    rw [combGradeOk_c2, Bool.and_eq_true] at hab_gr
    refine spec_congr (by rw [evalComb_c2, map_add, smul_add, smul_add, add_assoc])
      (hterm u1 n1 d1 (of_decide_eq_true hab_gr.1)
        (hterm u2 n2 d2 (of_decide_eq_true hab_gr.2) hk))
  | c3 u1 n1 d1 u2 n2 d2 u3 n3 d3 =>
    rw [combGradeOk_c3, Bool.and_eq_true, Bool.and_eq_true] at hab_gr
    refine spec_congr
      (by rw [evalComb_c3, map_add, map_add, smul_add, smul_add, smul_add, smul_add,
        add_assoc, add_assoc])
      (hterm u1 n1 d1 (of_decide_eq_true hab_gr.1.1)
        (hterm u2 n2 d2 (of_decide_eq_true hab_gr.1.2)
          (hterm u3 n3 d3 (of_decide_eq_true hab_gr.2) hk)))

private lemma spec_addLeftOfMulLeftK {g ga : G8} {X : SmirnovAlgebra R} {k : Kont}
    (z : B35) (ps : Bool) (ms : Nat) (c : Comb) (b : B35)
    (hc : combGradeOk ga c = true) (hg : gxor (grade z) (gxor ga (grade b)) = g)
    (hk : KontSpec g X k) :
    KontSpec g
      (scaleVal R ps ms • ((4 : R) • leftOp R (basisElem R z) (evalComb R c * basisElem R b)) + X)
      (addLeftOfMulLeftK z ps ms c b k) := by
  have h1 (s : Bool) (m : Nat) (a : B35) (ha : grade a = ga) {Y : SmirnovAlgebra R} {k' : Kont}
      (hk' : KontSpec g Y k') :
      KontSpec g
        (scaleVal R ps ms • ((4 : R) • leftOp R (basisElem R z) (evalTerm R s m a * basisElem R b))
          + Y)
        (addLeftOfOneMulK z (bxnor ps s) (ms * m) a b k') := by
    have hg' : gxor (grade z) (gxor (grade a) (grade b)) = g := by rwa [ha]
    refine spec_congr ?_ (spec_addLeftOfOneMulK z (bxnor ps s) (ms * m) a b hg' hk')
    rw [evalTerm, smul_mul_assoc, map_smul, smul_comm (4 : R), smul_smul, ← scaleVal_bxnor_mul]
  cases c with
  | c0 => simpa using hk
  | c1 s1 m1 a1 => rw [addLeftOfMulLeftK_c1]; exact h1 s1 m1 a1 (of_decide_eq_true hc) hk
  | c2 s1 m1 a1 s2 m2 a2 =>
    rw [addLeftOfMulLeftK_c2]
    rw [combGradeOk_c2, Bool.and_eq_true] at hc
    refine spec_congr (by rw [evalComb_c2, add_mul, map_add, smul_add, smul_add, add_assoc])
      (h1 s1 m1 a1 (of_decide_eq_true hc.1) (h1 s2 m2 a2 (of_decide_eq_true hc.2) hk))
  | c3 s1 m1 a1 s2 m2 a2 s3 m3 a3 =>
    rw [addLeftOfMulLeftK_c3]
    rw [combGradeOk_c3, Bool.and_eq_true, Bool.and_eq_true] at hc
    refine spec_congr
      (by rw [evalComb_c3, add_mul, add_mul, map_add, map_add, smul_add, smul_add, smul_add,
        smul_add, add_assoc, add_assoc])
      (h1 s1 m1 a1 (of_decide_eq_true hc.1.1)
        (h1 s2 m2 a2 (of_decide_eq_true hc.1.2) (h1 s3 m3 a3 (of_decide_eq_true hc.2) hk)))

private lemma tripleOp_four_smul_eq (x y w : B35) :
    (4 : R) • tripleOp R (basisElem R x) (basisElem R y) (basisElem R w) =
      signVal R (starSign y) • ((2 : R) • (evalComb R (mul2 x y) * basisElem R w)) +
      signVal R (starSign y) • ((2 : R) • (evalComb R (mul2 w y) * basisElem R x)) +
      signVal R (bnot2 (starSign x)) • ((2 : R) • (evalComb R (mul2 w x) * basisElem R y)) := by
  have h4 (s : Bool) (u : SmirnovAlgebra R) :
      (4 : R) • (signVal R s • u) = signVal R s • ((2 : R) • ((2 : R) • u)) := by
    rw [smul_smul, smul_smul, smul_smul, show (4 : R) * signVal R s = signVal R s * 2 * 2 by ring]
  rw [tripleOp_apply, star_basisElem, star_basisElem, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, h4, h4, h4,
    ← smul_mul_assoc (2 : R) (basisElem R x * basisElem R y) (basisElem R w),
    ← smul_mul_assoc (2 : R) (basisElem R w * basisElem R y) (basisElem R x),
    ← smul_mul_assoc (2 : R) (basisElem R w * basisElem R x) (basisElem R y),
    two_smul_basisElem_mul, two_smul_basisElem_mul, two_smul_basisElem_mul,
    signVal_bnot2, neg_smul, sub_eq_add_neg]

private lemma gxor_perm_wyx (gx gy gw : G8) :
    gxor (gxor gw gy) gx = gxor (gxor gx gy) gw := by
  cases gx <;> cases gy <;> cases gw <;> rfl

private lemma gxor_perm_wxy (gx gy gw : G8) :
    gxor (gxor gw gx) gy = gxor (gxor gx gy) gw := by
  cases gx <;> cases gy <;> cases gw <;> rfl

private lemma spec_addTripleWK {g : G8} {X : SmirnovAlgebra R} {k : Kont}
    (x y : B35) (ps : Bool) (ms : Nat) (w : B35)
    (hg : gxor (gxor (grade x) (grade y)) (grade w) = g) (hk : KontSpec g X k) :
    KontSpec g
      (scaleVal R ps ms • ((4 : R) • tripleOp R (basisElem R x) (basisElem R y) (basisElem R w))
        + X)
      (addTripleWK (mul2 x y) x y (bnot2 (starSign x)) (starSign y) ps ms w k) := by
  rw [addTripleWK_def]
  have hk3 := spec_addMulLeftK (bxnor ps (bnot2 (starSign x))) ms (mul2 w x) y
    (combGradeOk_mul2 w x) (by rw [gxor_perm_wxy, hg]) hk
  have hk2 := spec_addMulLeftK (bxnor ps (starSign y)) ms (mul2 w y) x
    (combGradeOk_mul2 w y) (by rw [gxor_perm_wyx, hg]) hk3
  have hk1 := spec_addMulLeftK (bxnor ps (starSign y)) ms (mul2 x y) w
    (combGradeOk_mul2 x y) hg hk2
  refine spec_congr ?_ hk1
  rw [tripleOp_four_smul_eq, smul_add, smul_add, add_assoc, add_assoc]
  simp only [← scaleVal_one (R := R), smul_smul, ← mul_assoc, ← scaleVal_bxnor_mul, mul_one]

private lemma spec_addTripleWCombK {g gw : G8} {X : SmirnovAlgebra R} {k : Kont}
    (x y : B35) (c : Comb) (hc : combGradeOk gw c = true)
    (hg : gxor (gxor (grade x) (grade y)) gw = g) (hk : KontSpec g X k) :
    KontSpec g (-(4 : R) • tripleOp R (basisElem R x) (basisElem R y) (evalComb R c) + X)
      (addTripleWCombK (mul2 x y) x y (bnot2 (starSign x)) (starSign y) c k) := by
  have h1 (s : Bool) (m : Nat) (w : B35) (hw : grade w = gw) {Y : SmirnovAlgebra R} {k' : Kont}
      (hk' : KontSpec g Y k') :
      KontSpec g (-(4 : R) • tripleOp R (basisElem R x) (basisElem R y) (evalTerm R s m w) + Y)
        (addTripleWK (mul2 x y) x y (bnot2 (starSign x)) (starSign y) (bnot2 s) m w k') := by
    refine spec_congr ?_ (spec_addTripleWK x y (bnot2 s) m w (hw ▸ hg) hk')
    rw [evalTerm, map_smul, scaleVal_bnot2, neg_smul, smul_comm (4 : R), neg_smul]
  cases c with
  | c0 => simpa using hk
  | c1 s1 m1 w1 => exact h1 s1 m1 w1 (of_decide_eq_true hc) hk
  | c2 s1 m1 w1 s2 m2 w2 =>
    rw [combGradeOk_c2, Bool.and_eq_true] at hc
    refine spec_congr (by rw [evalComb_c2, map_add, smul_add, add_assoc])
      (h1 s1 m1 w1 (of_decide_eq_true hc.1) (h1 s2 m2 w2 (of_decide_eq_true hc.2) hk))
  | c3 s1 m1 w1 s2 m2 w2 s3 m3 w3 =>
    rw [combGradeOk_c3, Bool.and_eq_true, Bool.and_eq_true] at hc
    refine spec_congr (by rw [evalComb_c3, map_add, map_add, smul_add, smul_add, add_assoc,
        add_assoc])
      (h1 s1 m1 w1 (of_decide_eq_true hc.1.1)
        (h1 s2 m2 w2 (of_decide_eq_true hc.1.2) (h1 s3 m3 w3 (of_decide_eq_true hc.2) hk)))

private lemma spec_addTripleX1K {g : G8} {X : SmirnovAlgebra R} {k : Kont}
    (y w : B35) (px : Bool) (mx : Nat) (x : B35)
    (hg : gxor (gxor (grade x) (grade y)) (grade w) = g) (hk : KontSpec g X k) :
    KontSpec g
      (scaleVal R (bnot2 px) mx •
        ((4 : R) • tripleOp R (basisElem R x) (basisElem R y) (basisElem R w)) + X)
      (addTripleX1K y w (starSign y) (mul2 w y) px mx x k) := by
  rw [addTripleX1K_def]
  have hk3 := spec_addMulLeftK (bxnor (bnot2 px) (bnot2 (starSign x))) mx (mul2 w x) y
    (combGradeOk_mul2 w x) (by rw [gxor_perm_wxy, hg]) hk
  have hk2 := spec_addMulLeftK (bxnor (bnot2 px) (starSign y)) mx (mul2 w y) x
    (combGradeOk_mul2 w y) (by rw [gxor_perm_wyx, hg]) hk3
  have hk1 := spec_addMulLeftK (bxnor (bnot2 px) (starSign y)) mx (mul2 x y) w
    (combGradeOk_mul2 x y) hg hk2
  refine spec_congr ?_ hk1
  rw [tripleOp_four_smul_eq, smul_add, smul_add, add_assoc, add_assoc]
  simp only [← scaleVal_one (R := R), smul_smul, ← mul_assoc, ← scaleVal_bxnor_mul, mul_one]

private lemma spec_addTripleXCombK {g gx : G8} {X : SmirnovAlgebra R} {k : Kont}
    (y w : B35) (c : Comb) (hc : combGradeOk gx c = true)
    (hg : gxor (gxor gx (grade y)) (grade w) = g) (hk : KontSpec g X k) :
    KontSpec g (-(4 : R) • tripleOp R (evalComb R c) (basisElem R y) (basisElem R w) + X)
      (addTripleXCombK y w (starSign y) (mul2 w y) c k) := by
  have h1 (s : Bool) (m : Nat) (x : B35) (hx : grade x = gx) {Y : SmirnovAlgebra R} {k' : Kont}
      (hk' : KontSpec g Y k') :
      KontSpec g (-(4 : R) • tripleOp R (evalTerm R s m x) (basisElem R y) (basisElem R w) + Y)
        (addTripleX1K y w (starSign y) (mul2 w y) s m x k') := by
    refine spec_congr ?_ (spec_addTripleX1K y w s m x (hx ▸ hg) hk')
    rw [evalTerm, tripleOp_smul_left, LinearMap.smul_apply, scaleVal_bnot2, neg_smul,
      smul_comm (4 : R), neg_smul]
  cases c with
  | c0 => simpa using hk
  | c1 s1 m1 x1 => exact h1 s1 m1 x1 (of_decide_eq_true hc) hk
  | c2 s1 m1 x1 s2 m2 x2 =>
    rw [combGradeOk_c2, Bool.and_eq_true] at hc
    refine spec_congr
      (by rw [evalComb_c2, tripleOp_add_left, LinearMap.add_apply, smul_add, add_assoc])
      (h1 s1 m1 x1 (of_decide_eq_true hc.1) (h1 s2 m2 x2 (of_decide_eq_true hc.2) hk))
  | c3 s1 m1 x1 s2 m2 x2 s3 m3 x3 =>
    rw [combGradeOk_c3, Bool.and_eq_true, Bool.and_eq_true] at hc
    refine spec_congr
      (by rw [evalComb_c3, tripleOp_add_left, tripleOp_add_left, LinearMap.add_apply,
        LinearMap.add_apply, smul_add, smul_add, add_assoc, add_assoc])
      (h1 s1 m1 x1 (of_decide_eq_true hc.1.1)
        (h1 s2 m2 x2 (of_decide_eq_true hc.1.2) (h1 s3 m3 x3 (of_decide_eq_true hc.2) hk)))

private lemma spec_addTripleY1K {g : G8} {X : SmirnovAlgebra R} {k : Kont}
    (sz : Bool) (x w : B35) (py : Bool) (my : Nat) (y : B35)
    (hg : gxor (gxor (grade x) (grade y)) (grade w) = g) (hk : KontSpec g X k) :
    KontSpec g
      (scaleVal R (bxnor sz py) my •
        ((4 : R) • tripleOp R (basisElem R x) (basisElem R y) (basisElem R w)) + X)
      (addTripleY1K sz x w (bnot2 (starSign x)) (mul2 w x) py my y k) := by
  rw [addTripleY1K_def]
  have hk3 := spec_addMulLeftK (bxnor (bxnor sz py) (bnot2 (starSign x))) my (mul2 w x) y
    (combGradeOk_mul2 w x) (by rw [gxor_perm_wxy, hg]) hk
  have hk2 := spec_addMulLeftK (bxnor (bxnor sz py) (starSign y)) my (mul2 w y) x
    (combGradeOk_mul2 w y) (by rw [gxor_perm_wyx, hg]) hk3
  have hk1 := spec_addMulLeftK (bxnor (bxnor sz py) (starSign y)) my (mul2 x y) w
    (combGradeOk_mul2 x y) hg hk2
  refine spec_congr ?_ hk1
  rw [tripleOp_four_smul_eq, smul_add, smul_add, add_assoc, add_assoc]
  simp only [← scaleVal_one (R := R), smul_smul, ← mul_assoc, ← scaleVal_bxnor_mul, mul_one]

private lemma spec_addTripleYCombK {g gy : G8} {X : SmirnovAlgebra R} {k : Kont}
    (sz : Bool) (x w : B35) (c : Comb) (hc : combGradeOk gy c = true)
    (hg : gxor (gxor (grade x) gy) (grade w) = g) (hk : KontSpec g X k) :
    KontSpec g
      (signVal R sz • ((4 : R) • tripleOp R (basisElem R x) (evalComb R c) (basisElem R w)) + X)
      (addTripleYCombK sz x w (bnot2 (starSign x)) (mul2 w x) c k) := by
  have h1 (s : Bool) (m : Nat) (y : B35) (hy : grade y = gy) {Y : SmirnovAlgebra R} {k' : Kont}
      (hk' : KontSpec g Y k') :
      KontSpec g
        (signVal R sz • ((4 : R) • tripleOp R (basisElem R x) (evalTerm R s m y) (basisElem R w))
          + Y)
        (addTripleY1K sz x w (bnot2 (starSign x)) (mul2 w x) s m y k') := by
    refine spec_congr ?_ (spec_addTripleY1K sz x w s m y (hy ▸ hg) hk')
    rw [evalTerm, tripleOp_smul_right, LinearMap.smul_apply, smul_comm (4 : R),
      ← scaleVal_one (R := R), smul_smul, ← scaleVal_bxnor_mul, one_mul]
  cases c with
  | c0 => simpa using hk
  | c1 s1 m1 y1 => exact h1 s1 m1 y1 (of_decide_eq_true hc) hk
  | c2 s1 m1 y1 s2 m2 y2 =>
    rw [combGradeOk_c2, Bool.and_eq_true] at hc
    refine spec_congr
      (by rw [evalComb_c2, tripleOp_add_right, LinearMap.add_apply, smul_add, smul_add, add_assoc])
      (h1 s1 m1 y1 (of_decide_eq_true hc.1) (h1 s2 m2 y2 (of_decide_eq_true hc.2) hk))
  | c3 s1 m1 y1 s2 m2 y2 s3 m3 y3 =>
    rw [combGradeOk_c3, Bool.and_eq_true, Bool.and_eq_true] at hc
    refine spec_congr
      (by rw [evalComb_c3, tripleOp_add_right, tripleOp_add_right, LinearMap.add_apply,
        LinearMap.add_apply, smul_add, smul_add, smul_add, smul_add, add_assoc, add_assoc])
      (h1 s1 m1 y1 (of_decide_eq_true hc.1.1)
        (h1 s2 m2 y2 (of_decide_eq_true hc.1.2) (h1 s3 m3 y3 (of_decide_eq_true hc.2) hk)))

end RingBridge

private def structurableDiff (R : Type*) [CommRing R] [Invertible (2 : R)]
    (z x y w : SmirnovAlgebra R) : SmirnovAlgebra R :=
  (⁅leftOp R z, tripleOp R x y⁆ -
    (tripleOp R (leftOp R z x) y - tripleOp R x (leftOp R (star z) y))) w

section RingBridge2

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

private lemma structurableDiff_apply (z x y w : SmirnovAlgebra R) :
    structurableDiff R z x y w =
      leftOp R z (tripleOp R x y w) - tripleOp R x y (leftOp R z w) -
        tripleOp R (leftOp R z x) y w + tripleOp R x (leftOp R (star z) y) w := by
  simp only [structurableDiff, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_eq_comp,
    LinearMap.comp_apply]
  abel

private lemma structurableDiff_basisElem_of_checkQuad {z x y w : B35}
    (hq : checkQuad z x y (starSign z) (bnot2 (starSign x)) (starSign y)
      (mul2 x y) (leftOp2 z x) (leftOp2 z y) w = true) :
    structurableDiff R (basisElem R z) (basisElem R x) (basisElem R y) (basisElem R w) = 0 := by
  let g := gxor (grade z) (gxor (gxor (grade x) (grade y)) (grade w))
  have hg4 : gxor (gxor (grade x) (grade y)) (gxor (grade z) (grade w)) = g := by
    dsimp [g]; rw [← gxor_assoc, gxor_comm (gxor (grade x) (grade y)) (grade z), gxor_assoc]
  have hg5 : gxor (gxor (gxor (grade z) (grade x)) (grade y)) (grade w) = g := by
    dsimp [g]; rw [gxor_assoc (grade z), gxor_assoc (grade z)]
  have hg6 : gxor (gxor (grade x) (gxor (grade z) (grade y))) (grade w) = g := by
    dsimp [g]; rw [← gxor_assoc (grade x) (grade z), gxor_comm (grade x) (grade z),
      gxor_assoc (grade z), gxor_assoc (grade z)]
  have hk6 := spec_addTripleYCombK (starSign z) x w (leftOp2 z y) (combGradeOk_leftOp2 z y) hg6
    (spec_finishK (R := R) g)
  have hk5 := spec_addTripleXCombK y w (leftOp2 z x) (combGradeOk_leftOp2 z x) hg5 hk6
  have hk4 := spec_addTripleWCombK x y (leftOp2 z w) (combGradeOk_leftOp2 z w) hg4 hk5
  have hk3 := spec_addLeftOfMulLeftK z (bnot2 (starSign x)) 1 (mul2 w x) y
    (combGradeOk_mul2 w x) (by dsimp [g]; rw [gxor_perm_wxy]) hk4
  have hk2 := spec_addLeftOfMulLeftK z (starSign y) 1 (mul2 w y) x
    (combGradeOk_mul2 w y) (by dsimp [g]; rw [gxor_perm_wyx]) hk3
  have hk1 := spec_addLeftOfMulLeftK z (starSign y) 1 (mul2 x y) w
    (combGradeOk_mul2 x y) rfl hk2
  rw [checkQuad_def] at hq
  have hzero := hk1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 hq
  have heval0 : evalSlots (R := R) g 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = 0 := by
    simp [evalSlots, slotElem]
  rw [heval0, zero_add] at hzero
  have h8 : (8 : R) • structurableDiff R
      (basisElem R z) (basisElem R x) (basisElem R y) (basisElem R w) = 0 := by
    have h84 : (8 : R) = (4 : R) * (2 : R) := by ring
    have h82 : (8 : R) = (2 : R) * (4 : R) := by ring
    have h22 : (2 : R) * (2 : R) = (4 : R) := by ring
    have ht1 : (8 : R) • leftOp R (basisElem R z)
        (tripleOp R (basisElem R x) (basisElem R y) (basisElem R w)) =
      scaleVal R (starSign y) 1 •
        ((4 : R) • leftOp R (basisElem R z) (evalComb R (mul2 x y) * basisElem R w)) +
      scaleVal R (starSign y) 1 •
        ((4 : R) • leftOp R (basisElem R z) (evalComb R (mul2 w y) * basisElem R x)) +
      scaleVal R (bnot2 (starSign x)) 1 •
        ((4 : R) • leftOp R (basisElem R z) (evalComb R (mul2 w x) * basisElem R y)) := by
      rw [h82, ← smul_smul, ← map_smul, tripleOp_four_smul_eq, map_add, map_add,
        smul_add, smul_add]
      simp only [map_smul, scaleVal_one]
      rw [smul_comm (2 : R) (signVal R (starSign y)), smul_comm (2 : R) (signVal R (starSign y)),
        smul_comm (2 : R) (signVal R (bnot2 (starSign x))), smul_smul (2 : R) (2 : R),
        smul_smul (2 : R) (2 : R), smul_smul (2 : R) (2 : R), h22]
    have ht2 : (8 : R) • tripleOp R (basisElem R x) (basisElem R y)
        (leftOp R (basisElem R z) (basisElem R w)) =
      (4 : R) • tripleOp R (basisElem R x) (basisElem R y) (evalComb R (leftOp2 z w)) := by
      rw [h84, ← smul_smul, ← map_smul, two_smul_leftOp_basisElem]
    have ht3 : (8 : R) • tripleOp R (leftOp R (basisElem R z) (basisElem R x))
        (basisElem R y) (basisElem R w) =
      (4 : R) • tripleOp R (evalComb R (leftOp2 z x)) (basisElem R y) (basisElem R w) := by
      rw [h84, ← smul_smul, ← LinearMap.smul_apply, ← tripleOp_smul_left,
        two_smul_leftOp_basisElem]
    have ht4 : (8 : R) • tripleOp R (basisElem R x)
        (leftOp R (star (basisElem R z)) (basisElem R y)) (basisElem R w) =
      signVal R (starSign z) •
        ((4 : R) • tripleOp R (basisElem R x) (evalComb R (leftOp2 z y)) (basisElem R w)) := by
      rw [star_basisElem, leftOp_smul, LinearMap.smul_apply, tripleOp_smul_right,
        LinearMap.smul_apply, smul_comm (8 : R), h84, ← smul_smul (4 : R) (2 : R),
        ← LinearMap.smul_apply, ← tripleOp_smul_right, two_smul_leftOp_basisElem]
    rw [structurableDiff_apply, smul_add, smul_sub, smul_sub, ht1, ht2, ht3, ht4, ← hzero]
    simp only [neg_smul, add_zero, sub_eq_add_neg]
    abel
  have hinv8 : (⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R)) * (8 : R) = 1 := by
    have h2 : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self 2
    calc _ = (⅟(2 : R) * (2 : R)) ^ 3 := by ring
      _ = 1 := by rw [h2]; ring
  simpa [smul_smul, hinv8] using congrArg ((⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R)) • ·) h8

/-! ### 4. Coordinate expansion, Fano automorphisms, and `IsStructurable` -/

private lemma mkP21_comm (a b : B7) : mkP21 a b = mkP21 b a := by
  cases a <;> cases b <;> rfl

private lemma mkP21_spec {p q : B7} (hpq : p ≠ q) :
    ((mkP21 p q).fst = p ∧ (mkP21 p q).snd = q) ∨
      ((mkP21 p q).fst = q ∧ (mkP21 p q).snd = p) := by
  revert p q hpq; decide

/-- Expansion `∑ b : B35, coordLinear R b x • basisElem R b = x` on `SmirnovAlgebra R`. -/
theorem sum_coordLinear_smul_basisElem (x : SmirnovAlgebra R) :
    ∑ b : B35, coordLinear R b x • basisElem R b = x := by
  apply toModelR_injective
  ext p q
  · simp only [toModelR_h]
    have hsum : (∑ b : B35, coordLinear R b x • basisElem R b).h.val p.toFin q.toFin =
        ∑ b : B35, coordLinear R b x * (basisModelZ b).h p q := by
      have h1 : ∀ b : B35, (coordLinear R b x • basisElem R b).h.val p.toFin q.toFin =
          coordLinear R b x * (basisModelZ b).h p q := fun b ↦ by
        have hb := congrFun (congrFun (congrArg ModelR.h (toModelR_basisElem (R := R) b)) p) q
        simp only [toModelR_h, castModelZ_h] at hb
        simp only [smul_h, SmirnovSym.smul_val, smul_eq_mul, hb]
      trans (∑ b : B35, (coordLinear R b x • basisElem R b).h.val p.toFin q.toFin)
      · generalize (Finset.univ : Finset B35) = S
        induction S using Finset.cons_induction with
        | empty => rfl
        | cons b S hb ih => rw [Finset.sum_cons, Finset.sum_cons, add_h, SmirnovSym.add_val, ih]
      · exact Finset.sum_congr rfl fun b _ ↦ h1 b
    rw [hsum]
    by_cases hpq : p = q
    · subst hpq
      rw [Finset.sum_eq_single (.d p)]
      · simp
      · intro b _ hb
        cases b with
        | s a => simp
        | d a => have hpa : p ≠ a := fun h ↦ hb (h ▸ rfl); simp [hpa]
        | o u =>
          have h1 : ¬(p = u.fst ∧ p = u.snd) := fun ⟨h1, h2⟩ ↦ u.fst_ne_snd_b7 (h1.symm.trans h2)
          have h2 : ¬(p = u.snd ∧ p = u.fst) := fun ⟨h1, h2⟩ ↦ u.fst_ne_snd_b7 (h2.symm.trans h1)
          simp [basisModelZ_o_h, h1, h2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single (.o (mkP21 p q))]
      · rcases mkP21_spec hpq with ⟨hf, hs⟩ | ⟨hf, hs⟩
        · rw [coordLinear_o_apply, basisModelZ_o_h, hf, hs]; simp [hpq]
        · rw [coordLinear_o_apply, basisModelZ_o_h, hf, hs, x.h.symm q.toFin p.toFin]; simp [hpq]
      · intro b _ hb
        cases b with
        | s a => simp
        | d a =>
          have hne : ¬(p = a ∧ q = a) := fun ⟨h1, h2⟩ ↦ hpq (h1.trans h2.symm)
          simp [hne]
        | o v =>
          have h1 : ¬(p = v.fst ∧ q = v.snd) := fun ⟨hp1, hq1⟩ ↦
            hb (by rw [hp1, hq1, mkP21_fst_snd])
          have h2 : ¬(p = v.snd ∧ q = v.fst) := fun ⟨hp1, hq1⟩ ↦
            hb (by rw [hp1, hq1, mkP21_comm, mkP21_fst_snd])
          simp [basisModelZ_o_h, h1, h2]
      · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [toModelR_s]
    have hsum : (∑ b : B35, coordLinear R b x • basisElem R b).s.toFun p.toFin =
        ∑ b : B35, coordLinear R b x * (basisModelZ b).s p := by
      have h1 : ∀ b : B35, (coordLinear R b x • basisElem R b).s.toFun p.toFin =
          coordLinear R b x * (basisModelZ b).s p := fun b ↦ by
        have hb := congrFun (congrArg ModelR.s (toModelR_basisElem (R := R) b)) p
        simp only [toModelR_s, castModelZ_s] at hb
        simp only [smul_s, ImagOct.smul_toFun, smul_eq_mul, hb]
      trans (∑ b : B35, (coordLinear R b x • basisElem R b).s.toFun p.toFin)
      · generalize (Finset.univ : Finset B35) = S
        induction S using Finset.cons_induction with
        | empty => rfl
        | cons b S hb ih => rw [Finset.sum_cons, Finset.sum_cons, add_s, ImagOct.add_toFun, ih]
      · exact Finset.sum_congr rfl fun b _ ↦ h1 b
    rw [hsum, Finset.sum_eq_single (.s p)]
    · simp
    · intro b _ hb
      cases b with
      | s a => have hpa : p ≠ a := fun h ↦ hb (h ▸ rfl); simp [hpa]
      | d a => simp
      | o u => simp
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma coordLinear_basisElem (b c : B35) :
    coordLinear R b (basisElem R c) = if b = c then 1 else 0 := by
  have hc := toModelR_basisElem (R := R) c
  cases b with
  | s a =>
    have hs := congrFun (congrArg ModelR.s hc) a
    change (toModelR (basisElem R c)).s a = _; rw [hs]
    cases c <;> simp [castModelZ, eq_comm]
  | d a =>
    have hh := congrFun (congrFun (congrArg ModelR.h hc) a) a
    change (toModelR (basisElem R c)).h a a = _; rw [hh]
    cases c with
    | s k => simp [castModelZ]
    | d k => simp [castModelZ, eq_comm]
    | o u =>
      have h1 : ¬(a = u.fst ∧ a = u.snd) := fun ⟨e1, e2⟩ ↦ u.fst_ne_snd_b7 (e1.symm.trans e2)
      have h2 : ¬(a = u.snd ∧ a = u.fst) := fun ⟨e1, e2⟩ ↦ u.fst_ne_snd_b7 (e2.symm.trans e1)
      simp [castModelZ, basisModelZ_o_h, h1, h2]
  | o u =>
    have hh := congrFun (congrFun (congrArg ModelR.h hc) u.fst) u.snd
    change (toModelR (basisElem R c)).h u.fst u.snd = _; rw [hh]
    cases c with
    | s k => simp [castModelZ]
    | d k =>
      have hne : ¬(u.fst = k ∧ u.snd = k) := fun ⟨e1, e2⟩ ↦ u.fst_ne_snd_b7 (e1.trans e2.symm)
      simp [castModelZ, hne]
    | o v =>
      have hswap : ¬(u.fst = v.snd ∧ u.snd = v.fst) := fun ⟨e1, e2⟩ ↦ by
        have hlt1 := u.fst_lt_snd
        have hlt2 := v.fst_lt_snd
        rw [e1, e2] at hlt1
        exact lt_asymm hlt1 hlt2
      simp [castModelZ, basisModelZ_o_h, hswap, P21.fst_snd_inj]

end RingBridge2

/-- `R`-linear endomorphism of `SmirnovAlgebra R` induced by a signed basis map `f`. -/
def liftSigned (R : Type*) [CommRing R] [Invertible (2 : R)] (f : B35 → Bool × B35) :
    SmirnovAlgebra R →ₗ[R] SmirnovAlgebra R :=
  ∑ b : B35, (coordLinear R b).smulRight (signVal R (f b).1 • basisElem R (f b).2)

section LiftSignedLemmas

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

private lemma liftSigned_basisElem (f : B35 → Bool × B35) (c : B35) :
    liftSigned R f (basisElem R c) = signVal R (f c).1 • basisElem R (f c).2 := by
  simp only [liftSigned, LinearMap.sum_apply, LinearMap.smulRight_apply, coordLinear_basisElem]
  rw [Finset.sum_eq_single c (fun b _ hb ↦ by simp [hb]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

private lemma liftSigned_evalComb (f : B35 → Bool × B35) (c : Comb) :
    liftSigned R f (evalComb R c) = evalComb R (mapComb f c) := by
  have hterm (s : Bool) (m : Nat) (b : B35) :
      liftSigned R f (evalTerm R s m b) = evalTerm R (bxnor s (f b).1) m (f b).2 := by
    rw [evalTerm, map_smul, liftSigned_basisElem, evalTerm, smul_smul,
      ← scaleVal_one (R := R) (f b).1, ← scaleVal_bxnor_mul, mul_one]
  cases c with
  | c0 => rw [mapComb_c0, evalComb_c0, map_zero]
  | c1 s1 m1 b1 => rw [mapComb_c1, evalComb_c1, evalComb_c1, hterm]
  | c2 s1 m1 b1 s2 m2 b2 => rw [mapComb_c2, evalComb_c2, evalComb_c2, map_add, hterm, hterm]
  | c3 s1 m1 b1 s2 m2 b2 s3 m3 b3 =>
    rw [mapComb_c3, evalComb_c3, evalComb_c3, map_add, map_add, hterm, hterm, hterm]

end LiftSignedLemmas

/-- Linear automorphism of `SmirnovAlgebra R` induced by signed Fano generator `g : Bool`. -/
def fanoEquiv (R : Type*) [CommRing R] [Invertible (2 : R)] (g : Bool) :
    SmirnovAlgebra R ≃ₗ[R] SmirnovAlgebra R where
  __ := liftSigned R (actSigned g)
  invFun := liftSigned R (actSignedInv g)
  left_inv x := by
    change liftSigned R (actSignedInv g) (liftSigned R (actSigned g) x) = x
    rw [← sum_coordLinear_smul_basisElem x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, map_smul, liftSigned_basisElem, map_smul, liftSigned_basisElem,
      smul_smul (signVal R _) (signVal R _), ← signVal_bxnor]
    have h := actSignedInv_actSigned g b
    dsimp only at h; rw [Prod.mk.injEq] at h
    rw [h.1, h.2, signVal_true, one_smul]
  right_inv x := by
    change liftSigned R (actSigned g) (liftSigned R (actSignedInv g) x) = x
    rw [← sum_coordLinear_smul_basisElem x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, map_smul, liftSigned_basisElem, map_smul, liftSigned_basisElem,
      smul_smul (signVal R _) (signVal R _), ← signVal_bxnor]
    have h := actSigned_actSignedInv g b
    dsimp only at h; rw [Prod.mk.injEq] at h
    rw [h.1, h.2, signVal_true, one_smul]

section RingBridge3

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Action of `fanoEquiv` on a basis element `basisElem R b`. -/
@[simp] theorem fanoEquiv_basisElem (g : Bool) (b : B35) :
    fanoEquiv R g (basisElem R b) =
      signVal R (actSigned g b).1 • basisElem R (actSigned g b).2 := by
  change liftSigned R (actSigned g) (basisElem R b) = _
  exact liftSigned_basisElem (actSigned g) b

private lemma one_eq_sum_basisElem_d :
    (1 : SmirnovAlgebra R) =
      -(⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R)) • ∑ a : B7, basisElem R (.d a) := by
  apply toModelR_injective
  ext p q
  · simp only [toModelR_h, one_h, oneMatrix_apply, toFin_eq_iff, smul_h, SmirnovSym.smul_val,
      smul_eq_mul]
    have hsum : (∑ a : B7, basisElem R (.d a)).h.val p.toFin q.toFin =
        if p = q then 1 else 0 := by
      trans (∑ a : B7, (basisElem R (.d a)).h.val p.toFin q.toFin)
      · generalize (Finset.univ : Finset B7) = S
        induction S using Finset.cons_induction with
        | empty => rfl
        | cons a S ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_h, SmirnovSym.add_val, ih]
      · simp_rw [basisElem_d_val, cellFn, toFin_eq_iff]
        rw [Finset.sum_eq_single p (fun a _ ha ↦ by simp [Ne.symm ha])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        by_cases hpq : p = q
        · subst hpq; simp
        · simp [hpq, Ne.symm hpq]
    rw [hsum]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]
  · have hsum : (∑ a : B7, basisElem R (.d a)).s = 0 := by
      generalize (Finset.univ : Finset B7) = S
      induction S using Finset.cons_induction with
      | empty => rfl
      | cons a S ha ih => rw [Finset.sum_cons, add_s, ih]; simp
    rw [toModelR_s, toModelR_s, one_s, smul_s, hsum]; simp

/-- Both Fano automorphisms preserve the multiplicative identity `1`. -/
theorem fanoEquiv_one (g : Bool) : fanoEquiv R g 1 = 1 := by
  rw [one_eq_sum_basisElem_d, map_smul, map_sum]
  simp only [fanoEquiv_basisElem, actSigned_d, signVal_true, one_smul]
  let perm : Equiv.Perm B7 :=
    { toFun := genPerm g
      invFun := genPermInv g
      left_inv := genPermInv_genPerm g
      right_inv := genPerm_genPermInv g }
  have hsum : (∑ a : B7, basisElem R (.d (genPerm g a))) = ∑ a : B7, basisElem R (.d a) :=
    Equiv.sum_comp perm fun a ↦ basisElem R (.d a)
  rw [hsum]

/-- Both Fano automorphisms commute with the involution `star`. -/
theorem fanoEquiv_star (g : Bool) (x : SmirnovAlgebra R) :
    fanoEquiv R g (star x) = star (fanoEquiv R g x) := by
  conv_lhs => rw [← sum_coordLinear_smul_basisElem x]
  conv_rhs => rw [← sum_coordLinear_smul_basisElem x]
  have hstar_sum (f : B35 → SmirnovAlgebra R) :
      star (∑ b : B35, f b) = ∑ b : B35, star (f b) := map_sum (starAddEquiv) f Finset.univ
  rw [hstar_sum, map_sum, map_sum, hstar_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [IsLinearStar.star_smul, map_smul, map_smul, IsLinearStar.star_smul, star_basisElem, map_smul,
    fanoEquiv_basisElem, IsLinearStar.star_smul, star_basisElem,
    show (actSigned g b).2 = actUnsigned g b from rfl,
    starSign_actUnsigned, smul_comm (signVal R (starSign b))]

/-- Both Fano automorphisms preserve algebra multiplication. -/
theorem fanoEquiv_mul (g : Bool) (x y : SmirnovAlgebra R) :
    fanoEquiv R g (x * y) = fanoEquiv R g x * fanoEquiv R g y := by
  suffices hbasis : ∀ a b : B35,
      fanoEquiv R g (basisElem R a * basisElem R b) =
        fanoEquiv R g (basisElem R a) * fanoEquiv R g (basisElem R b) by
    conv_lhs => rw [← sum_coordLinear_smul_basisElem x, ← sum_coordLinear_smul_basisElem y]
    conv_rhs => rw [← sum_coordLinear_smul_basisElem x, ← sum_coordLinear_smul_basisElem y]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul,
      hbasis]
  intro a b
  have h2 : (2 : R) • fanoEquiv R g (basisElem R a * basisElem R b) =
      (2 : R) • (fanoEquiv R g (basisElem R a) * fanoEquiv R g (basisElem R b)) := by
    rw [← map_smul, two_smul_basisElem_mul]
    change liftSigned R (actSigned g) (evalComb R (mul2 a b)) = _
    rw [liftSigned_evalComb, fanoEquiv_basisElem, fanoEquiv_basisElem,
      smul_mul_assoc, mul_smul_comm, smul_comm (2 : R), smul_comm (2 : R),
      two_smul_basisElem_mul, smul_smul, ← signVal_bxnor]
    apply toModelR_injective
    rw [toModelR_evalComb, evalCombZ_mapComb_mul2]
    have hc := toModelR_evalComb (R := R) (mul2 (actUnsigned g a) (actUnsigned g b))
    change _ = toModelR (signVal R (bxnor (actSigned g a).1 (actSigned g b).1) •
      evalComb R (mul2 (actUnsigned g a) (actUnsigned g b)))
    ext p q
    · have hpq := congrFun (congrFun (congrArg ModelR.h hc) p) q
      simp only [toModelR_h, castModelZ_h] at hpq
      cases bxnor (actSigned g a).1 (actSigned g b).1 <;> simp [signVal, hpq]
    · have hp := congrFun (congrArg ModelR.s hc) p
      simp only [toModelR_s, castModelZ_s] at hp
      cases bxnor (actSigned g a).1 (actSigned g b).1 <;> simp [signVal, hp]
  simpa [smul_smul, invOf_mul_self] using congrArg (⅟(2 : R) • ·) h2

private lemma fanoEquiv_tripleOp (g : Bool) (x y w : SmirnovAlgebra R) :
    fanoEquiv R g (tripleOp R x y w) =
      tripleOp R (fanoEquiv R g x) (fanoEquiv R g y) (fanoEquiv R g w) := by
  simp [tripleOp_apply, fanoEquiv_mul, fanoEquiv_star]

private lemma fanoEquiv_leftOp (g : Bool) (z w : SmirnovAlgebra R) :
    fanoEquiv R g (leftOp R z w) = leftOp R (fanoEquiv R g z) (fanoEquiv R g w) := by
  rw [leftOp_def, leftOp_def, fanoEquiv_tripleOp, fanoEquiv_one]

private lemma fanoEquiv_structurableDiff (g : Bool) (z x y w : SmirnovAlgebra R) :
    fanoEquiv R g (structurableDiff R z x y w) =
      structurableDiff R
        (fanoEquiv R g z) (fanoEquiv R g x) (fanoEquiv R g y) (fanoEquiv R g w) := by
  simp only [structurableDiff_apply, map_sub, map_add, fanoEquiv_leftOp, fanoEquiv_tripleOp,
    fanoEquiv_star]

private lemma structurableDiff_smul_z (c : R) (z x y w : SmirnovAlgebra R) :
    structurableDiff R (c • z) x y w = c • structurableDiff R z x y w := by
  simp only [structurableDiff_apply, leftOp_smul, IsLinearStar.star_smul, LinearMap.smul_apply,
    map_smul, tripleOp_smul_left, tripleOp_smul_right, smul_sub, smul_add]

private lemma structurableDiff_smul_x (c : R) (z x y w : SmirnovAlgebra R) :
    structurableDiff R z (c • x) y w = c • structurableDiff R z x y w := by
  simp only [structurableDiff_apply, map_smul, tripleOp_smul_left, LinearMap.smul_apply,
    smul_sub, smul_add]

private lemma structurableDiff_smul_y (c : R) (z x y w : SmirnovAlgebra R) :
    structurableDiff R z x (c • y) w = c • structurableDiff R z x y w := by
  simp only [structurableDiff_apply, map_smul, tripleOp_smul_right, LinearMap.smul_apply,
    smul_sub, smul_add]

private lemma structurableDiff_smul_w (c : R) (z x y w : SmirnovAlgebra R) :
    structurableDiff R z x y (c • w) = c • structurableDiff R z x y w := by
  simp only [structurableDiff_apply, map_smul, smul_sub, smul_add]

private lemma structurableDiff_add_z (z₁ z₂ x y w : SmirnovAlgebra R) :
    structurableDiff R (z₁ + z₂) x y w =
      structurableDiff R z₁ x y w + structurableDiff R z₂ x y w := by
  simp only [structurableDiff_apply, leftOp_add, star_add, LinearMap.add_apply, map_add,
    tripleOp_add_left, tripleOp_add_right]
  abel

private lemma structurableDiff_add_x (z x₁ x₂ y w : SmirnovAlgebra R) :
    structurableDiff R z (x₁ + x₂) y w =
      structurableDiff R z x₁ y w + structurableDiff R z x₂ y w := by
  simp only [structurableDiff_apply, tripleOp_add_left, LinearMap.add_apply, map_add]
  abel

private lemma structurableDiff_add_y (z x y₁ y₂ w : SmirnovAlgebra R) :
    structurableDiff R z x (y₁ + y₂) w =
      structurableDiff R z x y₁ w + structurableDiff R z x y₂ w := by
  simp only [structurableDiff_apply, tripleOp_add_right, LinearMap.add_apply, map_add]
  abel

private lemma structurableDiff_basisElem_of_actWord (wd : List Bool) {z x y : B35}
    (hcan : ∀ w : B35, structurableDiff R
      (basisElem R (actWord wd z)) (basisElem R (actWord wd x))
      (basisElem R (actWord wd y)) (basisElem R w) = 0) :
    ∀ w : B35, structurableDiff R
      (basisElem R z) (basisElem R x) (basisElem R y) (basisElem R w) = 0 := by
  induction wd generalizing z x y with
  | nil => exact hcan
  | cons g wd ih =>
    apply ih
    intro w
    set z' := actWord wd z
    set x' := actWord wd x
    set y' := actWord wd y
    apply (fanoEquiv R g).injective
    rw [map_zero, fanoEquiv_structurableDiff, fanoEquiv_basisElem, fanoEquiv_basisElem,
      fanoEquiv_basisElem, fanoEquiv_basisElem, structurableDiff_smul_z, structurableDiff_smul_x,
      structurableDiff_smul_y, structurableDiff_smul_w]
    change signVal R _ • signVal R _ • signVal R _ • signVal R _ •
      structurableDiff R (basisElem R (actWord (g :: wd) z)) (basisElem R (actWord (g :: wd) x))
        (basisElem R (actWord (g :: wd) y)) (basisElem R (actUnsigned g w)) = 0
    rw [hcan (actUnsigned g w), smul_zero, smul_zero, smul_zero, smul_zero]

private lemma structurableDiff_basisElem (z x y w : B35) :
    structurableDiff R (basisElem R z) (basisElem R x) (basisElem R y) (basisElem R w) = 0 := by
  obtain ⟨wd, hwd⟩ := exists_word_canonTriple z x y
  exact structurableDiff_basisElem_of_actWord wd
    (fun w' ↦ structurableDiff_basisElem_of_checkQuad (checkQuad_of_isCanonTriple hwd w')) w

private lemma lift_linear_zero (L : SmirnovAlgebra R → SmirnovAlgebra R)
    (Lz : L 0 = 0) (Ladd : ∀ a b, L (a + b) = L a + L b)
    (Lsmul : ∀ (c : R) (a : SmirnovAlgebra R), L (c • a) = c • L a)
    (hb : ∀ b : B35, L (basisElem R b) = 0) (u : SmirnovAlgebra R) :
    L u = 0 := by
  rw [← sum_coordLinear_smul_basisElem u]
  generalize (Finset.univ : Finset B35) = S
  induction S using Finset.cons_induction with
  | empty => exact Lz
  | cons b S _ ih => rw [Finset.sum_cons, Ladd, Lsmul, hb, smul_zero, zero_add, ih]

/-- Smirnov's $35$-dimensional algebra `SmirnovAlgebra R` is a structurable `R`-algebra over any
commutative ring `R` in which `2` is invertible. -/
instance instIsStructurable : IsStructurable R (SmirnovAlgebra R) where
  lie_leftOp_tripleOp x y z := by
    ext w : 1
    rw [← sub_eq_zero]
    change structurableDiff R z x y w = 0
    refine lift_linear_zero (fun z0 ↦ structurableDiff R z0 x y w)
      (by simp [structurableDiff_apply])
      (fun a b ↦ structurableDiff_add_z a b x y w)
      (fun c a ↦ structurableDiff_smul_z c a x y w) (fun bz ↦ ?_) z
    refine lift_linear_zero (fun x0 ↦ structurableDiff R (basisElem R bz) x0 y w)
      (by simp [structurableDiff_apply])
      (fun a b ↦ structurableDiff_add_x (basisElem R bz) a b y w)
      (fun c a ↦ structurableDiff_smul_x c (basisElem R bz) a y w) (fun bx ↦ ?_) x
    refine lift_linear_zero (fun y0 ↦ structurableDiff R (basisElem R bz) (basisElem R bx) y0 w)
      (by simp [structurableDiff_apply])
      (fun a b ↦ structurableDiff_add_y (basisElem R bz) (basisElem R bx) a b w)
      (fun c a ↦ structurableDiff_smul_y c (basisElem R bz) (basisElem R bx) a w) (fun by0 ↦ ?_) y
    exact lift_linear_zero
      (fun w0 ↦ structurableDiff R (basisElem R bz) (basisElem R bx) (basisElem R by0) w0)
      (by simp [structurableDiff_apply])
      (fun a b ↦ by simp only [structurableDiff_apply, map_add]; abel)
      (fun c a ↦ structurableDiff_smul_w c (basisElem R bz) (basisElem R bx) (basisElem R by0) a)
      (fun bw ↦ structurableDiff_basisElem bz bx by0 bw) w

end RingBridge3

/-- Concrete structurability witness for `SmirnovAlgebra ℚ`. -/
theorem isStructurable_smirnovAlgebra_rat : IsStructurable ℚ (SmirnovAlgebra ℚ) :=
  inferInstance

end SmirnovAlgebra

end StructurableAlgebra
