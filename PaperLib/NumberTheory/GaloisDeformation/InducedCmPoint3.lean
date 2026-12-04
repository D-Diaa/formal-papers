module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Tactic.Ring

/-!
# Global Induced CM Seed Points Matching Diagonalizable Local Components for U(3)

Algebraic core of Barnet-Lamb, Gee, Geraghty, and Taylor (*Potential automorphy and change
of weight*, Publ. Math. Inst. Hautes Etudes Sci. 119 (2014), 1-169, Sec. 1.4, Prop. 2.1.2,
Thm. 4.2.1) and Geraghty (*Modularity lifting theorems for ordinary Galois representations*,
Math. Ann. 373 (2019), 1341-1427, Sec. 3-4) for polarized `GL_3` CM seed lifts.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.InducedCmPoint3

open Matrix

/-! ### 1. Clozel-Harris-Taylor Polarized Group and Archimedean Skew-Symmetric Invariants -/

/-- Prime `5` fact instance enabling field arithmetic on `ZMod 5`. -/
scoped instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Prime `7` fact instance enabling field arithmetic on `ZMod 7`. -/
scoped instance instPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Prime `3` fact instance enabling field arithmetic on `ZMod 3`. -/
scoped instance instPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private theorem vec3_ext {α : Type*} {u v : Fin 3 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v :=
  funext fun i => (fin3_cases i).elim (fun h => h ▸ h0) fun h =>
    h.elim (fun h => h ▸ h1) fun h => h ▸ h2

private theorem perm3_ext {σ τ : Equiv.Perm (Fin 3)}
    (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) (h2 : σ 2 = τ 2) : σ = τ :=
  Equiv.ext (congrFun (vec3_ext h0 h1 h2))

private theorem mat3_ext {R : Type*} {A B : Matrix (Fin 3) (Fin 3) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B :=
  vec3_ext (vec3_ext h00 h01 h02) (vec3_ext h10 h11 h12) (vec3_ext h20 h21 h22)

private theorem fin3_inj_of_ne {α : Type*} {f : Fin 3 → α}
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) : Function.Injective f :=
  fun i j hij => (fin3_cases i).elim
    (fun hi => (fin3_cases j).elim (fun hj => hi.trans hj.symm) fun h => h.elim
      (fun hj => False.elim (h01 (hi ▸ hj ▸ hij))) fun hj => False.elim (h02 (hi ▸ hj ▸ hij)))
    fun h => h.elim
      (fun hi => (fin3_cases j).elim (fun hj => False.elim (h01 (hj ▸ hi ▸ hij.symm))) fun h =>
        h.elim (fun hj => hi.trans hj.symm) fun hj => False.elim (h12 (hi ▸ hj ▸ hij)))
      fun hi => (fin3_cases j).elim (fun hj => False.elim (h02 (hj ▸ hi ▸ hij.symm))) fun h =>
        h.elim (fun hj => False.elim (h12 (hj ▸ hi ▸ hij.symm))) fun hj => hi.trans hj.symm

private theorem diag_const_mul {R : Type*} [CommRing R] (a b : R) :
    Matrix.diagonal (fun _ : Fin 3 => a) * Matrix.diagonal (fun _ : Fin 3 => b) =
      Matrix.diagonal (fun _ : Fin 3 => a * b) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Computable scalar matrix embedding `μ ↦ μ · I_3` from `Rˣ` into `GL_3(R)`. -/
def scalarGl3 {R : Type*} [CommRing R] (μ : Rˣ) : Matrix.GeneralLinearGroup (Fin 3) R :=
  ⟨Matrix.diagonal (fun _ => μ.val), Matrix.diagonal (fun _ => μ.inv),
   by rw [diag_const_mul, μ.val_inv, Matrix.diagonal_one],
   by rw [diag_const_mul, μ.inv_val, Matrix.diagonal_one]⟩

/-- Contragredient automorphism `g ↦ (g⁻¹)ᵀ` on `GL_3(R)` built directly from `g.inv`. -/
def dualGl3 {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix.GeneralLinearGroup (Fin 3) R :=
  ⟨g.inv.transpose, g.val.transpose,
    by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]⟩

/-- Clozel-Harris-Taylor outer similitude twist `θ(g, μ) = μ · (g⁻¹)ᵀ` on `GL_3(R)`. -/
def chtTheta {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ) : Matrix.GeneralLinearGroup (Fin 3) R :=
  scalarGl3 μ * dualGl3 g

/-- Clozel-Harris-Taylor polarized group `𝒢_3(R) = (GL_3(R) × Rˣ) ⋊ (Z/2Z)`. -/
@[ext]
structure ChtGroup3 (R : Type*) [CommRing R] where
  /-- Matrix component in `GL_3(R)` on the even subgroup `𝒢_3^0(R)`. -/
  mat : Matrix.GeneralLinearGroup (Fin 3) R
  /-- Similitude factor in `Rˣ` before parity sign. -/
  mult : Rˣ
  /-- Parity component in `ZMod 2` (`0` on `𝒢_3^0(R)`, `1` on the odd coset). -/
  parity : ZMod 2

/-- Multiplicativity and centrality of `scalarGl3` inside `GL_3(R)`. -/
theorem scalarGl3_mul_and_comm {R : Type*} [CommRing R] (μ₁ μ₂ : Rˣ)
    (g : Matrix.GeneralLinearGroup (Fin 3) R) :
    scalarGl3 (μ₁ * μ₂) = scalarGl3 μ₁ * scalarGl3 μ₂ ∧
      scalarGl3 μ₁ * g = g * scalarGl3 μ₁ := by
  refine ⟨Units.ext (diag_const_mul μ₁.val μ₂.val).symm, Units.ext (Matrix.ext fun i j => ?_)⟩
  change (Matrix.diagonal (fun _ : Fin 3 => μ₁.val) * g.val) i j =
    (g.val * Matrix.diagonal (fun _ : Fin 3 => μ₁.val)) i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

/-- Multiplicativity of the contragredient map `dualGl3` on `GL_3(R)`. -/
theorem dualGl3_mul {R : Type*} [CommRing R] (g₁ g₂ : Matrix.GeneralLinearGroup (Fin 3) R) :
    dualGl3 (g₁ * g₂) = dualGl3 g₁ * dualGl3 g₂ :=
  Units.ext (Matrix.transpose_mul g₂.inv g₁.inv)

/-- Applying `dualGl3` twice recovers the original element of `GL_3(R)`. -/
@[scoped simp]
theorem dualGl3_dualGl3 {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 3) R) :
    dualGl3 (dualGl3 g) = g :=
  Units.ext (Matrix.transpose_transpose g.val)

private theorem scalarGl3_one {R : Type*} [CommRing R] : scalarGl3 (1 : Rˣ) = 1 :=
  Units.ext Matrix.diagonal_one

private theorem dualGl3_one {R : Type*} [CommRing R] :
    dualGl3 (1 : Matrix.GeneralLinearGroup (Fin 3) R) = 1 :=
  Units.ext Matrix.transpose_one

private theorem dualGl3_scalarGl3 {R : Type*} [CommRing R] (μ : Rˣ) :
    dualGl3 (scalarGl3 μ) = scalarGl3 ⟨μ.inv, μ.val, μ.inv_val, μ.val_inv⟩ :=
  Units.ext (Matrix.diagonal_transpose (fun _ : Fin 3 => μ.inv))

/-- Multiplicativity of the Clozel-Harris-Taylor outer twist `chtTheta`. -/
theorem chtTheta_mul {R : Type*} [CommRing R]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin 3) R) (μ₁ μ₂ : Rˣ) :
    chtTheta (g₁ * g₂) (μ₁ * μ₂) = chtTheta g₁ μ₁ * chtTheta g₂ μ₂ := by
  unfold chtTheta
  rw [(scalarGl3_mul_and_comm μ₁ μ₂ 1).1, dualGl3_mul, mul_assoc, mul_assoc]
  exact congrArg (scalarGl3 μ₁ * ·) (by
    rw [← mul_assoc (scalarGl3 μ₂), (scalarGl3_mul_and_comm μ₂ 1 (dualGl3 g₁)).2, mul_assoc])

/-- Involutivity `θ(θ(g, μ), μ) = g` of the Clozel-Harris-Taylor outer twist. -/
@[scoped simp]
theorem chtTheta_involutive {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ) : chtTheta (chtTheta g μ) μ = g := by
  unfold chtTheta
  rw [dualGl3_mul, dualGl3_dualGl3, dualGl3_scalarGl3, ← mul_assoc,
    ← (scalarGl3_mul_and_comm μ ⟨μ.inv, μ.val, μ.inv_val, μ.val_inv⟩ 1).1,
    show (μ * ⟨μ.inv, μ.val, μ.inv_val, μ.val_inv⟩ : Rˣ) = 1 from Units.ext μ.val_inv,
    scalarGl3_one, one_mul]

private theorem chtTheta_one {R : Type*} [CommRing R] :
    chtTheta (1 : Matrix.GeneralLinearGroup (Fin 3) R) 1 = 1 := by
  rw [chtTheta, scalarGl3_one, dualGl3_one, one_mul]

private theorem zmod2_cases : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide

/-- Semidirect product group structure on `ChtGroup3 R` twisted by `chtTheta` on parity `1`. -/
scoped instance instChtGroup3 {R : Type*} [CommRing R] : Group (ChtGroup3 R) where
  one := ⟨1, 1, 0⟩
  mul x y := ⟨if x.parity = 0 then x.mat * y.mat else x.mat * chtTheta y.mat y.mult,
    x.mult * y.mult, x.parity + y.parity⟩
  inv x :=
    let gInv : Matrix.GeneralLinearGroup (Fin 3) R :=
      ⟨x.mat.inv, x.mat.val, x.mat.inv_val, x.mat.val_inv⟩
    let μInv : Rˣ := ⟨x.mult.inv, x.mult.val, x.mult.inv_val, x.mult.val_inv⟩
    ⟨if x.parity = 0 then gInv else chtTheta gInv μInv, μInv, -x.parity⟩
  mul_assoc a b c := ChtGroup3.ext (by
    let ab := if a.parity = 0 then a.mat * b.mat else a.mat * chtTheta b.mat b.mult
    let bc := if b.parity = 0 then b.mat * c.mat else b.mat * chtTheta c.mat c.mult
    change (if a.parity + b.parity = 0 then ab * c.mat else ab * chtTheta c.mat c.mult) =
      if a.parity = 0 then a.mat * bc else a.mat * chtTheta bc (b.mult * c.mult)
    dsimp only [ab, bc]
    rcases zmod2_cases a.parity with ha | ha
    · rcases zmod2_cases b.parity with hb | hb
      · simp [ha, hb, mul_assoc]
      · simp [ha, hb, mul_assoc]
    · rcases zmod2_cases b.parity with hb | hb
      · simp [ha, hb, chtTheta_mul, mul_assoc]
      · simp [ha, hb, show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide,
          chtTheta_mul, chtTheta_involutive, mul_assoc])
    (mul_assoc a.mult b.mult c.mult) (add_assoc a.parity b.parity c.parity)
  one_mul a := ChtGroup3.ext (by
    change (if (0 : ZMod 2) = 0 then 1 * a.mat else 1 * chtTheta a.mat a.mult) = a.mat
    simp) (one_mul a.mult) (zero_add a.parity)
  mul_one a := ChtGroup3.ext (by
    change (if a.parity = 0 then a.mat * 1 else a.mat * chtTheta 1 1) = a.mat
    rcases zmod2_cases a.parity with ha | ha
    · simp [ha]
    · simp [ha, chtTheta_one]) (mul_one a.mult) (add_zero a.parity)
  inv_mul_cancel a := by
    let gInv : Matrix.GeneralLinearGroup (Fin 3) R :=
      ⟨a.mat.inv, a.mat.val, a.mat.inv_val, a.mat.val_inv⟩
    let μInv : Rˣ := ⟨a.mult.inv, a.mult.val, a.mult.inv_val, a.mult.val_inv⟩
    have hg : gInv * a.mat = 1 := Units.ext a.mat.inv_val
    have hμ : μInv * a.mult = 1 := Units.ext a.mult.inv_val
    refine ChtGroup3.ext ?_ hμ (neg_add_cancel a.parity)
    change (if -a.parity = 0 then (if a.parity = 0 then gInv else chtTheta gInv μInv) * a.mat
      else (if a.parity = 0 then gInv else chtTheta gInv μInv) * chtTheta a.mat a.mult) = 1
    rcases zmod2_cases a.parity with ha | ha
    · simp only [ha, show -(0 : ZMod 2) = 0 by decide, ↓reduceIte, hg]
    · simp only [ha, show -(1 : ZMod 2) = 1 by decide, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
      rw [← chtTheta_mul, hg, hμ, chtTheta_one]

/-- Default inhabited element of `ChtGroup3 R` given by the group identity `1`. -/
scoped instance instInhabitedCht3 {R : Type*} [CommRing R] : Inhabited (ChtGroup3 R) := ⟨1⟩

/-- Action of `Multiplicative (ZMod 2)` on `GL_3(R) × Rˣ` via `chtTheta`. -/
def chtAut (R : Type*) [CommRing R] :
    Multiplicative (ZMod 2) →* MulAut (Matrix.GeneralLinearGroup (Fin 3) R × Rˣ) where
  toFun ε := if Multiplicative.toAdd ε = 0 then 1 else
    ⟨⟨fun p => (chtTheta p.1 p.2, p.2), fun p => (chtTheta p.1 p.2, p.2),
      fun p => Prod.ext (chtTheta_involutive p.1 p.2) rfl,
      fun p => Prod.ext (chtTheta_involutive p.1 p.2) rfl⟩,
     fun p q => Prod.ext (chtTheta_mul p.1 q.1 p.2 q.2) rfl⟩
  map_one' := rfl
  map_mul' x y := MulEquiv.ext fun p => by
    rcases zmod2_cases (Multiplicative.toAdd x) with hx0 | hx1
    · rcases zmod2_cases (Multiplicative.toAdd y) with hy0 | hy1
      · simp [toAdd_mul, hx0, hy0]
      · simp [toAdd_mul, hx0, hy1]
    · rcases zmod2_cases (Multiplicative.toAdd y) with hy0 | hy1
      · simp [toAdd_mul, hx1, hy0]
      · simp only [toAdd_mul, hx1, hy1, show (1 : ZMod 2) + 1 = 0 by decide,
          show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, MulAut.one_apply,
          MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk]
        exact Prod.ext (chtTheta_involutive p.1 p.2).symm rfl

/-- Group isomorphism `ChtGroup3 R ≃* (GL_3(R) × Rˣ) ⋊[chtAut R] Multiplicative (ZMod 2)`. -/
def chtSemidirect (R : Type*) [CommRing R] :
    ChtGroup3 R ≃*
      ((Matrix.GeneralLinearGroup (Fin 3) R × Rˣ) ⋊[chtAut R] Multiplicative (ZMod 2)) where
  toFun x := ⟨(x.mat, x.mult), Multiplicative.ofAdd x.parity⟩
  invFun y := ⟨y.left.1, y.left.2, Multiplicative.toAdd y.right⟩
  left_inv x := ChtGroup3.ext rfl rfl rfl
  right_inv y := SemidirectProduct.ext (Prod.ext rfl rfl) rfl
  map_mul' x y := SemidirectProduct.ext (by
    change (if x.parity = 0 then x.mat * y.mat else x.mat * chtTheta y.mat y.mult,
      x.mult * y.mult) = (x.mat, x.mult) * chtAut R (Multiplicative.ofAdd x.parity) (y.mat, y.mult)
    rcases zmod2_cases x.parity with hx0 | hx1
    · simp [chtAut, hx0]
    · simp [chtAut, hx1, show (1 : ZMod 2) ≠ 0 by decide]) (ofAdd_add x.parity y.parity)

/-- Canonical odd complex conjugation element `j = (I_3, 1, 1)` inside `ChtGroup3 R`. -/
def chtConj {R : Type*} [CommRing R] : ChtGroup3 R := ⟨1, 1, 1⟩

/-- Odd Clozel-Harris-Taylor multiplier character `ν : ChtGroup3 R →* Rˣ` (`ν(j) = -1`). -/
def chtMult {R : Type*} [CommRing R] : ChtGroup3 R →* Rˣ where
  toFun x := if x.parity = 0 then x.mult else -x.mult
  map_one' := show (if (0 : ZMod 2) = 0 then (1 : Rˣ) else -1) = 1 by simp
  map_mul' x y := by
    change (if x.parity + y.parity = 0 then x.mult * y.mult else -(x.mult * y.mult)) =
      (if x.parity = 0 then x.mult else -x.mult) * (if y.parity = 0 then y.mult else -y.mult)
    rcases zmod2_cases x.parity with hx0 | hx1
    · rcases zmod2_cases y.parity with hy0 | hy1
      · simp [hx0, hy0]
      · simp [hx0, hy1]
    · rcases zmod2_cases y.parity with hy0 | hy1
      · simp [hx1, hy0]
      · simp [hx1, hy1, show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide]

/-- Functorial pushforward `ChtGroup3 A →* ChtGroup3 B` along a ring homomorphism `π`. -/
def chtMap {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B) :
    ChtGroup3 A →* ChtGroup3 B where
  toFun x := ⟨Matrix.GeneralLinearGroup.map π x.mat, Units.map π.toMonoidHom x.mult, x.parity⟩
  map_one' := ChtGroup3.ext (map_one _) (map_one _) rfl
  map_mul' x y := by
    let m : Matrix.GeneralLinearGroup (Fin 3) A →* Matrix.GeneralLinearGroup (Fin 3) B :=
      Matrix.GeneralLinearGroup.map π
    have hθ : m (chtTheta y.mat y.mult) = chtTheta (m y.mat) (Units.map π.toMonoidHom y.mult) := by
      unfold chtTheta
      rw [map_mul]
      refine congrArg₂ (· * ·) (Units.ext (Matrix.ext fun i j => ?_))
        (Units.ext (Matrix.ext fun _ _ => rfl))
      by_cases hij : i = j
      · subst hij
        simp [m, scalarGl3]
      · simp [m, scalarGl3, hij]
    refine ChtGroup3.ext ?_ (map_mul _ x.mult y.mult) rfl
    change m (if x.parity = 0 then x.mat * y.mat else x.mat * chtTheta y.mat y.mult) =
      if x.parity = 0 then m x.mat * m y.mat
      else m x.mat * chtTheta (m y.mat) (Units.map π.toMonoidHom y.mult)
    rcases zmod2_cases x.parity with hx0 | hx1
    · simp [hx0, map_mul]
    · simp [hx1, show (1 : ZMod 2) ≠ 0 by decide, map_mul, hθ]

/-- Canonical odd conjugation `chtConj` has order dividing `2` in `ChtGroup3 R`. -/
@[scoped simp]
theorem chtConj_mul_self {R : Type*} [CommRing R] : (chtConj : ChtGroup3 R) * chtConj = 1 := by
  refine ChtGroup3.ext ?_ (mul_one 1) (show (1 : ZMod 2) + 1 = 0 by decide)
  change (if (1 : ZMod 2) = 0 then (1 : Matrix.GeneralLinearGroup (Fin 3) R) * 1
    else 1 * chtTheta 1 1) = 1
  simp [show (1 : ZMod 2) ≠ 0 by decide, chtTheta_one]

/-- The Clozel-Harris-Taylor multiplier of `chtConj` equals `-1`. -/
@[scoped simp]
theorem chtMult_chtConj {R : Type*} [CommRing R] : chtMult (chtConj : ChtGroup3 R) = -1 :=
  show (if (1 : ZMod 2) = 0 then (1 : Rˣ) else -1) = -1 by simp [show (1 : ZMod 2) ≠ 0 by decide]

/-- Ring change `chtMap π` preserves `chtConj`. -/
@[scoped simp]
theorem chtMap_chtConj {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B) :
    chtMap π chtConj = chtConj :=
  ChtGroup3.ext (map_one _) (map_one _) rfl

/-- Conjugation by `chtConj` on `𝒢_3^0(R)` implements `chtTheta` and matches `chtAut`. -/
theorem chtConj_intertwines_even {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ) :
    (chtConj : ChtGroup3 R) * ⟨g, μ, 0⟩ * chtConj = ⟨chtTheta g μ, μ, 0⟩ ∧
      chtAut R (Multiplicative.ofAdd 1) (g, μ) = (chtTheta g μ, μ) ∧
      (chtSemidirect R ⟨g, μ, 0⟩).left = (g, μ) := by
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  refine ⟨ChtGroup3.ext ?_ (show (1 : Rˣ) * μ * 1 = μ by simp)
    (show (1 : ZMod 2) + 0 + 1 = 0 by decide), ?_, rfl⟩
  · change (if (1 : ZMod 2) + 0 = 0 then
        (if (1 : ZMod 2) = 0 then 1 * g else 1 * chtTheta g μ) * 1
      else (if (1 : ZMod 2) = 0 then 1 * g else 1 * chtTheta g μ) * chtTheta 1 1) = chtTheta g μ
    simp [hne, chtTheta_one]
  · unfold chtAut
    simp [hne]

/-- Explicit `R`-linear parameterization `R³ →ₗ[R] M_3(R)` of `3 × 3` skew-symmetric matrices. -/
def skewEmbed (R : Type*) [CommRing R] : (Fin 3 → R) →ₗ[R] Matrix (Fin 3) (Fin 3) R where
  toFun u := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => u 0 | 0, 2 => u 1 | 1, 2 => u 2
    | 1, 0 => -u 0 | 2, 0 => -u 1 | 2, 1 => -u 2 | _, _ => 0
  map_add' u v := by
    exact mat3_ext (add_zero 0).symm rfl rfl (neg_add (u 0) (v 0)) (add_zero 0).symm rfl
      (neg_add (u 1) (v 1)) (neg_add (u 2) (v 2)) (add_zero 0).symm
  map_smul' c u := by
    exact mat3_ext (mul_zero c).symm rfl rfl (mul_neg c (u 0)).symm (mul_zero c).symm rfl
      (mul_neg c (u 1)).symm (mul_neg c (u 2)).symm (mul_zero c).symm

/-- Archimedean Lie invariant submodule `{X ∈ M_3(R) | -Xᵀ = X}` fixed by `Ad(chtConj)`. -/
def archLieSub (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {X : Matrix (Fin 3) (Fin 3) R | -X.transpose = X}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change -(X + Y).transpose = X + Y
    rw [Matrix.transpose_add, neg_add, hX, hY]
  smul_mem' c {X} hX := by
    change -(c • X).transpose = c • X
    rw [Matrix.transpose_smul, ← smul_neg, hX]

/-- Every image `skewEmbed R u` lies in the archimedean Lie submodule `archLieSub R`. -/
theorem skewEmbed_mem_archLieSub {R : Type*} [CommRing R] (u : Fin 3 → R) :
    skewEmbed R u ∈ archLieSub R :=
  mat3_ext neg_zero (neg_neg (u 0)) (neg_neg (u 1))
    rfl neg_zero (neg_neg (u 2)) rfl rfl neg_zero

/-- When `2` is a unit in `R`, `archLieSub R` is `R`-linearly isomorphic via `skewEmbed R`
to `Fin (Nat.choose 3 2) → R` of rank `Nat.choose 3 2 = 3`. -/
theorem archLieSub_equiv_choose {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) :
    Nat.choose 3 2 = 3 ∧ ∃ e : (Fin (Nat.choose 3 2) → R) ≃ₗ[R] archLieSub R,
      ∀ u : Fin 3 → R, (e u).val = skewEmbed R u := by
  have h2zero : ∀ x : R, x + x = 0 → x = 0 := fun x hx => by
    rcases h2 with ⟨u₂, hu₂⟩
    have hmul : u₂.val * x = 0 := by
      rw [hu₂, two_mul]
      exact hx
    rw [← one_mul x, ← u₂.inv_val, mul_assoc, hmul, mul_zero]
  refine ⟨by decide, LinearEquiv.ofBijective
    ((skewEmbed R).codRestrict (archLieSub R) skewEmbed_mem_archLieSub) ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro u v huv
    have hmat : skewEmbed R u = skewEmbed R v := congrArg Subtype.val huv
    exact vec3_ext (congrArg (fun M => M 0 1) hmat)
      (congrArg (fun M => M 0 2) hmat) (congrArg (fun M => M 1 2) hmat)
  · rintro ⟨X, hX⟩
    have hskew : -X.transpose = X := hX
    have hdiag : ∀ i : Fin 3, X i i = 0 := fun i => h2zero (X i i) (by
      have hi : -X i i = X i i := congrArg (fun M => M i i) hskew
      calc X i i + X i i = -X i i + X i i := by rw [hi]
        _ = 0 := neg_add_cancel (X i i))
    have hoff : ∀ i j : Fin 3, X j i = -X i j := fun i j => (congrArg (fun M => M j i) hskew).symm
    refine ⟨fun k => if k = 0 then X 0 1 else if k = 1 then X 0 2 else X 1 2, Subtype.ext ?_⟩
    exact mat3_ext (hdiag 0).symm rfl rfl (hoff 0 1).symm (hdiag 1).symm rfl
      (hoff 0 2).symm (hoff 1 2).symm (hdiag 2).symm

/-! ### 2. Explicit 3x3 Monomial Matrices in GL_3(R) and Determinant Sign Twist -/

/-- Permutation sign unit `(-1)^{sgn(σ)} ∈ Rˣ` pushed along `Int.castRingHom R`. -/
def permSign {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 3)) : Rˣ :=
  Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign σ)

/-- Canonical 3-cycle `(0 1 2) = (0 2)(0 1)` in `Equiv.Perm (Fin 3)` (`0 ↦ 1 ↦ 2 ↦ 0`). -/
def cycPerm3 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1

private theorem monomial_mat_mul {R : Type*} [CommRing R]
    (σ τ : Equiv.Perm (Fin 3)) (d₁ d₂ : Fin 3 → R) :
    Matrix.of (fun i j => if i = σ j then d₁ j else 0) *
        Matrix.of (fun i j => if i = τ j then d₂ j else 0) =
      Matrix.of (fun i k => if i = (σ * τ) k then d₁ (τ k) * d₂ k else 0) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (τ k)]
  · by_cases hik : i = σ (τ k)
    · simp [hik]
    · simp [hik]
  · intro j _ hjk
    simp [hjk]
  · exact fun hmem => False.elim (hmem (Finset.mem_univ (τ k)))

/-- Explicit `3 × 3` monomial matrix in `GL_3(R)` placing `(d j : R)` at `(σ j, j)`. -/
def monomialGl3 {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin 3)) (d : Fin 3 → Rˣ) : Matrix.GeneralLinearGroup (Fin 3) R :=
  ⟨Matrix.of (fun i j => if i = σ j then (d j).val else 0),
   Matrix.of (fun i j => if i = σ.symm j then (d (σ.symm j)).inv else 0),
   by
     rw [monomial_mat_mul, show σ * σ.symm = 1 from Equiv.ext σ.apply_symm_apply]
     ext i k
     by_cases hik : i = k
     · subst hik
       simp
     · simp [hik],
   by
     rw [monomial_mat_mul, show σ.symm * σ = 1 from Equiv.ext σ.symm_apply_apply]
     ext i k
     by_cases hik : i = k
     · subst hik
       simp [σ.symm_apply_apply]
     · simp [hik]⟩

/-- Wreath-product multiplication law for `monomialGl3` in `GL_3(R)`. -/
theorem monomialGl3_mul {R : Type*} [CommRing R]
    (σ τ : Equiv.Perm (Fin 3)) (d₁ d₂ : Fin 3 → Rˣ) :
    monomialGl3 σ d₁ * monomialGl3 τ d₂ = monomialGl3 (σ * τ) (fun k => d₁ (τ k) * d₂ k) :=
  Units.ext (monomial_mat_mul σ τ (fun j => (d₁ j).val) (fun j => (d₂ j).val))

/-- Parity signs of the even 3-cycle `cycPerm3` (`+1`) and odd transposition `swap 1 2` (`-1`). -/
theorem permSign_cycPerm3_and_swap {R : Type*} [CommRing R] :
    permSign (R := R) cycPerm3 = 1 ∧ permSign (R := R) (Equiv.swap 1 2) = -1 := by
  have hcyc : Equiv.Perm.sign cycPerm3 = 1 := by
    unfold cycPerm3
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    decide
  refine ⟨by rw [permSign, hcyc, map_one], ?_⟩
  rw [permSign, Equiv.Perm.sign_swap (by decide)]
  exact Units.ext (by simp)

/-- Determinant twist formula `det(monomialGl3 σ d) = (-1)^{sgn(σ)} d_0 d_1 d_2` in `Rˣ`. -/
theorem det_monomialGl3 {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 3)) (d : Fin 3 → Rˣ) :
    Matrix.GeneralLinearGroup.det (monomialGl3 σ d) = permSign σ * (d 0 * d 1 * d 2) := by
  apply Units.ext
  change (Matrix.of (fun i j : Fin 3 => if i = σ j then (d j).val else 0)).det =
    (permSign σ).val * ((d 0).val * (d 1).val * (d 2).val)
  rw [Matrix.det_apply, Finset.sum_eq_single σ]
  · simp only [Matrix.of_apply, ↓reduceIte, Fin.prod_univ_three]
    have hsign : ∀ s : ℤˣ, ∀ x : R, s • x =
        (Units.map (Int.castRingHom R).toMonoidHom s).val * x := fun s x => by
      rcases Int.units_eq_one_or s with rfl | rfl
      · simp
      · simp
    rw [hsign (Equiv.Perm.sign σ)]
    unfold permSign
    ring
  · intro τ _ hτσ
    have hne : ∃ j : Fin 3, τ j ≠ σ j := by
      by_contra hall
      exact hτσ (Equiv.ext fun j => Decidable.byContradiction fun hne => hall ⟨j, hne⟩)
    rcases hne with ⟨j₀, hj₀⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), smul_zero]
  · exact fun hmem => False.elim (hmem (Finset.mem_univ σ))

/-- Pure permutation matrices `monomialGl3 σ 1` are orthogonal and fixed by `dualGl3`. -/
theorem dualGl3_monomialGl3_one {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 3)) :
    dualGl3 (monomialGl3 σ (fun _ => (1 : Rˣ))) = monomialGl3 σ (fun _ => (1 : Rˣ)) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change (if j = σ.symm i then (1 : R) else 0) = if i = σ j then (1 : R) else 0
  have heq : (j = σ.symm i) ↔ (i = σ j) :=
    ⟨fun h => by rw [h, σ.apply_symm_apply], fun h => by rw [h, σ.symm_apply_apply]⟩
  simp only [heq]

/-- Diagonal representation `χ_0 ⊕ χ_1 ⊕ χ_2 : D →* GL_3(R)` built from three characters. -/
def diagGl3 {D R : Type*} [Group D] [CommRing R]
    (χ : Fin 3 → D →* Rˣ) : D →* Matrix.GeneralLinearGroup (Fin 3) R where
  toFun x := monomialGl3 1 (fun j => χ j x)
  map_one' := Units.ext (Matrix.ext fun i j => by
    by_cases hij : i = j
    · subst hij
      simp [monomialGl3]
    · simp [monomialGl3, hij])
  map_mul' x y := by
    rw [monomialGl3_mul, one_mul]
    exact congrArg (monomialGl3 1) (funext fun j => (χ j).map_mul x y)

private theorem diagGl3_val {D R : Type*} [Group D] [CommRing R]
    (χ : Fin 3 → D →* Rˣ) (x : D) :
    (diagGl3 χ x).val = Matrix.diagonal (fun m => (χ m x).val) := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [diagGl3, monomialGl3]
  · simp [diagGl3, monomialGl3, hab]

/-! ### 3. Algebraic CM Infinity-Type Weights and Regular Sorted Hodge-Tate Triples -/

/-- Fixed-point-free complex conjugation `(i, ε) ↦ (i, ε + 1)` on `Fin 3 × ZMod 2`. -/
def cmConj (p : Fin 3 × ZMod 2) : Fin 3 × ZMod 2 := (p.1, p.2 + 1)

/-- Algebraic Hecke character infinity-type weight record over `Fin 3 × ZMod 2`. -/
@[ext]
structure CmWeight3 where
  /-- Global integer purity weight `w ∈ ℤ` in `a_τ + a_{τ ∘ c} = -w`. -/
  purity : ℤ
  /-- Infinity-type integer exponent `a_τ ∈ ℤ` at each CM embedding `τ ∈ Fin 3 × ZMod 2`. -/
  embedWt : Fin 3 × ZMod 2 → ℤ

/-- Default inhabited `CmWeight3` record. -/
scoped instance instInhabitedWeight3 : Inhabited CmWeight3 := ⟨⟨0, fun _ => 0⟩⟩

/-- Complex conjugation `cmConj` on `Fin 3 × ZMod 2` is an involution. -/
@[scoped simp]
theorem cmConj_cmConj (p : Fin 3 × ZMod 2) : cmConj (cmConj p) = p :=
  Prod.ext rfl ((by decide : ∀ z : ZMod 2, z + 1 + 1 = z) p.2)

/-- Conjugate-self-dual Hecke character infinity-type purity law `a_τ + a_{τ ∘ c} = -w`. -/
def IsPurityBalanced (W : CmWeight3) : Prop :=
  ∀ p : Fin 3 × ZMod 2, W.embedWt p + W.embedWt (cmConj p) = -W.purity

/-- Explicit descending sorter mapping `(v 0, v 1, v 2)` to `λ_0 ≥ λ_1 ≥ λ_2`. -/
def sortTriple (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  let hi := max (v 0) (max (v 1) (v 2))
  let lo := min (v 0) (min (v 1) (v 2))
  fun k => if k = 0 then hi else if k = 1 then v 0 + v 1 + v 2 - hi - lo else lo

/-- Sorted Hodge-Tate weight triple `(λ_0, λ_1, λ_2)` attached to `ε = 0` of `W`. -/
def hodgeTriple (W : CmWeight3) : Fin 3 → ℤ := sortTriple (fun i => W.embedWt (i, 0))

/-- Strictly decreasing regularity `λ_0 > λ_1 > λ_2` (`v 2 < v 1 ∧ v 1 < v 0`). -/
def IsRegularTriple (v : Fin 3 → ℤ) : Prop := v 2 < v 1 ∧ v 1 < v 0

private theorem forall_fin3_iff {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => (fin3_cases i).elim (fun h => h ▸ h0)
    fun h => h.elim (fun h => h ▸ h1) fun h => h ▸ h2⟩

/-- `sortTriple v` is weakly decreasing and realized by a permutation in `Equiv.Perm (Fin 3)`. -/
theorem sortTriple_ordered_and_perm (v : Fin 3 → ℤ) :
    sortTriple v 2 ≤ sortTriple v 1 ∧ sortTriple v 1 ≤ sortTriple v 0 ∧
      ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3, sortTriple v i = v (σ i) := by
  have ho : sortTriple v 2 ≤ sortTriple v 1 ∧ sortTriple v 1 ≤ sortTriple v 0 ∧
      ((sortTriple v 0 = v 0 ∧ sortTriple v 1 = v 1 ∧ sortTriple v 2 = v 2) ∨
       (sortTriple v 0 = v 0 ∧ sortTriple v 1 = v 2 ∧ sortTriple v 2 = v 1) ∨
       (sortTriple v 0 = v 2 ∧ sortTriple v 1 = v 0 ∧ sortTriple v 2 = v 1) ∨
       (sortTriple v 0 = v 1 ∧ sortTriple v 1 = v 0 ∧ sortTriple v 2 = v 2) ∨
       (sortTriple v 0 = v 1 ∧ sortTriple v 1 = v 2 ∧ sortTriple v 2 = v 0) ∨
       (sortTriple v 0 = v 2 ∧ sortTriple v 1 = v 1 ∧ sortTriple v 2 = v 0)) := by
    dsimp [sortTriple]
    omega
  refine ⟨ho.1, ho.2.1, ?_⟩
  rcases ho.2.2 with h | h | h | h | h | h
  · exact ⟨1, forall_fin3_iff.mpr h⟩
  · exact ⟨Equiv.swap 1 2, forall_fin3_iff.mpr h⟩
  · exact ⟨cycPerm3 * cycPerm3, forall_fin3_iff.mpr h⟩
  · exact ⟨Equiv.swap 0 1, forall_fin3_iff.mpr h⟩
  · exact ⟨cycPerm3, forall_fin3_iff.mpr h⟩
  · exact ⟨Equiv.swap 0 2, forall_fin3_iff.mpr h⟩

/-- `hodgeTriple W` is regular iff `i ↦ W.embedWt (i, 0)` is injective, and purity balance
determines the sorted negative-CM triple `(-w - λ_2, -w - λ_1, -w - λ_0)`. -/
theorem regular_hodgeTriple_iff_injective (W : CmWeight3) :
    (IsRegularTriple (hodgeTriple W) ↔
        Function.Injective (fun i : Fin 3 => W.embedWt (i, 0))) ∧
      (IsPurityBalanced W → sortTriple (fun i => W.embedWt (i, 1)) = fun k =>
        if k = 0 then -W.purity - hodgeTriple W 2
        else if k = 1 then -W.purity - hodgeTriple W 1 else -W.purity - hodgeTriple W 0) := by
  refine ⟨⟨fun hreg => ?_, fun hinj => ?_⟩, fun hbal => ?_⟩
  · have hne : W.embedWt (0, 0) ≠ W.embedWt (1, 0) ∧
        W.embedWt (0, 0) ≠ W.embedWt (2, 0) ∧ W.embedWt (1, 0) ≠ W.embedWt (2, 0) := by
      dsimp [IsRegularTriple, hodgeTriple, sortTriple] at hreg
      omega
    exact fin3_inj_of_ne hne.1 hne.2.1 hne.2.2
  · have h01 : W.embedWt (0, 0) ≠ W.embedWt (1, 0) := fun h => absurd (hinj h) (by decide)
    have h02 : W.embedWt (0, 0) ≠ W.embedWt (2, 0) := fun h => absurd (hinj h) (by decide)
    have h12 : W.embedWt (1, 0) ≠ W.embedWt (2, 0) := fun h => absurd (hinj h) (by decide)
    dsimp [IsRegularTriple, hodgeTriple, sortTriple]
    omega
  · have hb0 : W.embedWt (0, 0) + W.embedWt (0, 1) = -W.purity := hbal (0, 0)
    have hb1 : W.embedWt (1, 0) + W.embedWt (1, 1) = -W.purity := hbal (1, 0)
    have hb2 : W.embedWt (2, 0) + W.embedWt (2, 1) = -W.purity := hbal (2, 0)
    have hneg : sortTriple (fun i => W.embedWt (i, 1)) 0 = -W.purity - hodgeTriple W 2 ∧
        sortTriple (fun i => W.embedWt (i, 1)) 1 = -W.purity - hodgeTriple W 1 ∧
        sortTriple (fun i => W.embedWt (i, 1)) 2 = -W.purity - hodgeTriple W 0 := by
      dsimp [hodgeTriple, sortTriple]
      omega
    exact vec3_ext hneg.1 hneg.2.1 hneg.2.2

/-! ### 4. Global Induced CM Seed Structure, Local Splitting, and Polarized Lifts -/

/-- Global CM automorphic seed configuration for `𝒢_3(R)` over a cyclic cubic CM extension. -/
structure CmSeed3 (H D R : Type*) [Group H] [Group D] [CommRing R] where
  /-- Cyclic degree-3 Galois action of `Multiplicative (ZMod 3)` on `H`. -/
  cubicAct : Multiplicative (ZMod 3) →* MulAut H
  /-- Complex conjugation automorphism on `H`. -/
  conjAut : MulAut H
  /-- Global algebraic Hecke character `ψ : H →* Rˣ`. -/
  seedChar : H →* Rˣ
  /-- Local decomposition group embedding `ι_w : D →* H` at a split place `w ∣ ℓ`. -/
  localSplit : D →* H
  /-- Target local diagonal crystalline character triple `(χ_0, χ_1, χ_2)` on `D`. -/
  localDiag : Fin 3 → D →* Rˣ
  /-- Algebraic infinity-type weight record of the seed character. -/
  weight : CmWeight3

/-- Default trivial `CmSeed3` instance for `Inhabited`. -/
scoped instance instInhabitedSeed3 {H D R : Type*} [Group H] [Group D] [CommRing R] :
    Inhabited (CmSeed3 H D R) := ⟨⟨1, 1, 1, 1, fun _ => 1, default⟩⟩

/-- Three `ZMod 3`-conjugate characters `(ψ, ψ^{σ²}, ψ^σ)` on `H` attached to `S`. -/
def charOrbit {H D R : Type*} [Group H] [Group D] [CommRing R]
    (S : CmSeed3 H D R) : Fin 3 → H →* Rˣ
  | 0 => S.seedChar
  | 1 => S.seedChar.comp (S.cubicAct (Multiplicative.ofAdd (2 : ZMod 3))).toMonoidHom
  | 2 => S.seedChar.comp (S.cubicAct (Multiplicative.ofAdd (1 : ZMod 3))).toMonoidHom

/-- Conjugate-norm character `h ↦ ψ(c(h)) · ψ(h)` on `H` attached to `S`. -/
def normMult {H D R : Type*} [Group H] [Group D] [CommRing R] (S : CmSeed3 H D R) : H →* Rˣ :=
  ⟨⟨fun h => S.seedChar (S.conjAut h) * S.seedChar h, by simp⟩, fun _ _ => by
    simp only [map_mul]
    exact mul_mul_mul_comm _ _ _ _⟩

private theorem zmod3_cases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide

private theorem cycPerm3_pow_three : cycPerm3 ^ 3 = 1 :=
  perm3_ext (by decide) (by decide) (by decide)

/-- Homomorphism `Multiplicative (ZMod 3) →* Equiv.Perm (Fin 3)` sending `ofAdd 1` to `cycPerm3`. -/
def cycPermHom : Multiplicative (ZMod 3) →* Equiv.Perm (Fin 3) where
  toFun k := cycPerm3 ^ (Multiplicative.toAdd k).val
  map_one' := rfl
  map_mul' x y := by
    change cycPerm3 ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
      cycPerm3 ^ (Multiplicative.toAdd x).val * cycPerm3 ^ (Multiplicative.toAdd y).val
    rw [ZMod.val_add, ← pow_add]
    have hdiv := Nat.mod_add_div ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 3
    conv_rhs => rw [← hdiv, pow_add, pow_mul, cycPerm3_pow_three, one_pow, mul_one]

/-- Permutation matrix embedding `Equiv.Perm (Fin 3) →* GL_3(R)` via `monomialGl3 σ 1`. -/
def permMonomial (R : Type*) [CommRing R] :
    Equiv.Perm (Fin 3) →* Matrix.GeneralLinearGroup (Fin 3) R where
  toFun σ := monomialGl3 σ (fun _ => 1)
  map_one' := Units.ext (Matrix.ext fun i j => by
    by_cases hij : i = j
    · subst hij
      simp [monomialGl3]
    · simp [monomialGl3, hij])
  map_mul' σ τ := by
    rw [monomialGl3_mul]
    exact congrArg (monomialGl3 (σ * τ)) (funext fun _ => (mul_one (1 : Rˣ)).symm)

/-- Order-3 ground verification of `cycPermHom`, `cycPerm3`, and `permMonomial`. -/
theorem cycPermHom_ground_order :
    cycPermHom (Multiplicative.ofAdd (1 : ZMod 3)) = cycPerm3 ∧
      cycPerm3 ^ 3 = 1 ∧ (permMonomial (ZMod 5) cycPerm3) ^ 3 = 1 := by
  refine ⟨pow_one cycPerm3, cycPerm3_pow_three, ?_⟩
  rw [← map_pow, cycPerm3_pow_three, map_one]

private theorem charOrbit_shift {H D R : Type*} [Group H] [Group D] [CommRing R]
    (S : CmSeed3 H D R) (k : Multiplicative (ZMod 3)) (h : H) (j : Fin 3) :
    charOrbit S (cycPermHom k j) (S.cubicAct k h) = charOrbit S j h := by
  rcases zmod3_cases (Multiplicative.toAdd k) with hk0 | hk1 | hk2
  · rw [show k = 1 from Multiplicative.toAdd.injective hk0, map_one, map_one]
    rfl
  · rw [show k = Multiplicative.ofAdd (1 : ZMod 3) from Multiplicative.toAdd.injective hk1]
    rcases fin3_cases j with rfl | rfl | rfl
    · change S.seedChar ((S.cubicAct (Multiplicative.ofAdd 2) *
        S.cubicAct (Multiplicative.ofAdd 1)) h) = S.seedChar h
      rw [← map_mul, ← ofAdd_add, show (2 : ZMod 3) + 1 = 0 by decide, ofAdd_zero, map_one]
      rfl
    · change S.seedChar ((S.cubicAct (Multiplicative.ofAdd 1) *
        S.cubicAct (Multiplicative.ofAdd 1)) h) = S.seedChar (S.cubicAct (Multiplicative.ofAdd 2) h)
      rw [← map_mul, ← ofAdd_add, show (1 : ZMod 3) + 1 = 2 by decide]
    · rfl
  · rw [show k = Multiplicative.ofAdd (2 : ZMod 3) from Multiplicative.toAdd.injective hk2]
    rcases fin3_cases j with rfl | rfl | rfl
    · change S.seedChar ((S.cubicAct (Multiplicative.ofAdd 1) *
        S.cubicAct (Multiplicative.ofAdd 2)) h) = S.seedChar h
      rw [← map_mul, ← ofAdd_add, show (1 : ZMod 3) + 2 = 0 by decide, ofAdd_zero, map_one]
      rfl
    · rfl
    · change S.seedChar ((S.cubicAct (Multiplicative.ofAdd 2) *
        S.cubicAct (Multiplicative.ofAdd 2)) h) = S.seedChar (S.cubicAct (Multiplicative.ofAdd 1) h)
      rw [← map_mul, ← ofAdd_add, show (2 : ZMod 3) + 2 = 1 by decide]

/-- Monomial subgroup induction `Ind_H^G(ψ) : (H ⋊ ZMod 3) →* GL_3(R)`. -/
def inducedGl3 {H D R : Type*} [Group H] [Group D] [CommRing R] (S : CmSeed3 H D R) :
    (H ⋊[S.cubicAct] Multiplicative (ZMod 3)) →* Matrix.GeneralLinearGroup (Fin 3) R :=
  SemidirectProduct.lift (diagGl3 (charOrbit S)) ((permMonomial R).comp cycPermHom) fun k =>
    MonoidHom.ext fun h => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [eq_mul_inv_iff_mul_eq]
      change monomialGl3 1 (fun j => charOrbit S j (S.cubicAct k h)) *
          monomialGl3 (cycPermHom k) (fun _ => 1) =
        monomialGl3 (cycPermHom k) (fun _ => 1) * monomialGl3 1 (fun j => charOrbit S j h)
      rw [monomialGl3_mul, monomialGl3_mul, one_mul, mul_one]
      exact congrArg (monomialGl3 (cycPermHom k)) (funext fun j => by
        simp only [mul_one, one_mul]
        exact charOrbit_shift S k h j)

private theorem inducedGl3_inl_eq {H D R : Type*} [Group H] [Group D] [CommRing R]
    (S : CmSeed3 H D R) (h : H) :
    inducedGl3 S (SemidirectProduct.inl h) = diagGl3 (charOrbit S) h :=
  SemidirectProduct.lift_inl _ _ _ h

private theorem inducedGl3_inr_eq {H D R : Type*} [Group H] [Group D] [CommRing R]
    (S : CmSeed3 H D R) (k : Multiplicative (ZMod 3)) :
    inducedGl3 S (SemidirectProduct.inr k) = permMonomial R (cycPermHom k) :=
  SemidirectProduct.lift_inr _ _ _ k

/-- Restriction of `inducedGl3 S` to the split local decomposition group `D`. -/
def seedLocalGl3 {H D R : Type*} [Group H] [Group D] [CommRing R]
    (S : CmSeed3 H D R) : D →* Matrix.GeneralLinearGroup (Fin 3) R :=
  (inducedGl3 S).comp (SemidirectProduct.inl.comp S.localSplit)

/-- Functorial pushforward of `CmSeed3 H D A` along a ring homomorphism `π : A →+* B`. -/
def mapSeed3 {H D A B : Type*} [Group H] [Group D] [CommRing A] [CommRing B]
    (π : A →+* B) (S : CmSeed3 H D A) : CmSeed3 H D B :=
  ⟨S.cubicAct, S.conjAut, (Units.map π.toMonoidHom).comp S.seedChar, S.localSplit,
   fun j => (Units.map π.toMonoidHom).comp (S.localDiag j), S.weight⟩

/-- Even `ChtGroup3 R` lift `x ↦ (inducedGl3 S x, normMult S x.left, 0)` on `H ⋊ ZMod 3`. -/
def evenChtLift {H D R : Type*} [Group H] [Group D] [CommRing R]
    (S : CmSeed3 H D R) (x : H ⋊[S.cubicAct] Multiplicative (ZMod 3)) : ChtGroup3 R :=
  ⟨inducedGl3 S x, normMult S x.left, 0⟩

/-- Local diagonal matching `(charOrbit S j) ∘ localSplit = localDiag j` for all `j : Fin 3`. -/
def IsLocalMatch {H D R : Type*} [Group H] [Group D] [CommRing R] (S : CmSeed3 H D R) : Prop :=
  ∀ j : Fin 3, (charOrbit S j).comp S.localSplit = S.localDiag j

/-- CHT polarization compatibility on `CmSeed3`: involutive commuting `conjAut` and
`ZMod 3`-invariant `normMult`. -/
def IsPolarizedSeed {H D R : Type*} [Group H] [Group D] [CommRing R] (S : CmSeed3 H D R) : Prop :=
  S.conjAut * S.conjAut = 1 ∧
    (∀ k : Multiplicative (ZMod 3), S.conjAut * S.cubicAct k = S.cubicAct k * S.conjAut) ∧
    (∀ k : Multiplicative (ZMod 3), ∀ h : H, normMult S (S.cubicAct k h) = normMult S h)

/-- Full global CM seed compliance: polarization, local match, purity balance, and regularity. -/
def IsSeedCompliant {H D R : Type*} [Group H] [Group D] [CommRing R] (S : CmSeed3 H D R) : Prop :=
  IsPolarizedSeed S ∧ IsLocalMatch S ∧
    IsPurityBalanced S.weight ∧ IsRegularTriple (hodgeTriple S.weight)

/-- Restriction of `inducedGl3 S` to `H` and evaluation on the cyclic coset generator `(1, 1)`. -/
theorem inducedGl3_inl_and_inr {H D R : Type*} [Group H] [Group D] [CommRing R]
    (S : CmSeed3 H D R) :
    (inducedGl3 S).comp SemidirectProduct.inl = diagGl3 (charOrbit S) ∧
      inducedGl3 S (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 3))) =
        permMonomial R cycPerm3 :=
  ⟨SemidirectProduct.lift_comp_inl _ _ _,
   (inducedGl3_inr_eq S _).trans (congrArg (permMonomial R) (pow_one cycPerm3))⟩

/-- Under `IsLocalMatch S`, `seedLocalGl3 S` equals `diagGl3 S.localDiag`. -/
theorem seedLocalGl3_eq_diagGl3 {H D R : Type*} [Group H] [Group D] [CommRing R]
    (S : CmSeed3 H D R) (hMatch : IsLocalMatch S) :
    seedLocalGl3 S = diagGl3 S.localDiag := by
  unfold seedLocalGl3
  rw [← MonoidHom.comp_assoc, (inducedGl3_inl_and_inr S).1]
  exact MonoidHom.ext fun d => congrArg (monomialGl3 1)
    (funext fun j => DFunLike.congr_fun (hMatch j) d)

/-- Scalar change `mapSeed3 π` commutes with `inducedGl3` and preserves `IsSeedCompliant`. -/
theorem inducedGl3_mapSeed3_and_compliant {H D A B : Type*} [Group H] [Group D]
    [CommRing A] [CommRing B] (π : A →+* B) (S : CmSeed3 H D A) :
    (Matrix.GeneralLinearGroup.map π).comp (inducedGl3 S) = inducedGl3 (mapSeed3 π S) ∧
      (IsSeedCompliant S → IsSeedCompliant (mapSeed3 π S)) := by
  have horb : ∀ j : Fin 3, ∀ h : H,
      Units.map π.toMonoidHom (charOrbit S j h) = charOrbit (mapSeed3 π S) j h := fun j _ => by
    rcases fin3_cases j with rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
  refine ⟨SemidirectProduct.hom_ext (MonoidHom.ext fun h => ?_) (MonoidHom.ext fun k => ?_), ?_⟩
  · change Matrix.GeneralLinearGroup.map π (inducedGl3 S (SemidirectProduct.inl h)) =
      inducedGl3 (mapSeed3 π S) (SemidirectProduct.inl h)
    rw [inducedGl3_inl_eq, inducedGl3_inl_eq]
    refine Units.ext (Matrix.ext fun i j => ?_)
    by_cases hij : i = j
    · subst hij
      simp [diagGl3, monomialGl3, ← horb i h]
    · simp [diagGl3, monomialGl3, hij]
  · change Matrix.GeneralLinearGroup.map π (inducedGl3 S (SemidirectProduct.inr k)) =
      inducedGl3 (mapSeed3 π S) (SemidirectProduct.inr k)
    rw [inducedGl3_inr_eq, inducedGl3_inr_eq]
    refine Units.ext (Matrix.ext fun i j => ?_)
    by_cases hij : i = cycPermHom k j
    · simp [permMonomial, monomialGl3, hij]
    · simp [permMonomial, monomialGl3, hij]
  · rintro ⟨⟨hc2, hcomm, hnorm⟩, hdiag, hpur, hreg⟩
    refine ⟨⟨hc2, hcomm, fun k h => ?_⟩, fun j => MonoidHom.ext fun d => ?_, hpur, hreg⟩
    · have hn : ∀ x : H, normMult (mapSeed3 π S) x = Units.map π.toMonoidHom (normMult S x) :=
        fun _ => Units.ext (by simp [normMult, mapSeed3])
      rw [hn, hn]
      exact congrArg (Units.map π.toMonoidHom) (hnorm k h)
    · exact (horb j (S.localSplit d)).symm.trans
        (congrArg (Units.map π.toMonoidHom) (DFunLike.congr_fun (hdiag j) d))

/-- Under `IsPolarizedSeed S`, `evenChtLift S` is multiplicative with multiplier `normMult`
and `chtConj` intertwines `(h, k)` with `(conjAut h, k)` with odd multiplier `-1`. -/
theorem evenChtLift_mul_and_conj {H D R : Type*} [Group H] [Group D] [CommRing R]
    (S : CmSeed3 H D R) (hPol : IsPolarizedSeed S)
    (x y : H ⋊[S.cubicAct] Multiplicative (ZMod 3)) :
    evenChtLift S (x * y) = evenChtLift S x * evenChtLift S y ∧
      chtConj * evenChtLift S x * chtConj = evenChtLift S ⟨S.conjAut x.left, x.right⟩ ∧
      chtMult (evenChtLift S x) = normMult S x.left ∧
      chtMult (chtConj : ChtGroup3 R) = -1 := by
  rcases hPol with ⟨hc2, hcomm, hnorm⟩
  refine ⟨ChtGroup3.ext ?_ ?_ (zero_add (0 : ZMod 2)).symm, ?_, ?_, chtMult_chtConj⟩
  · change inducedGl3 S (x * y) = if (0 : ZMod 2) = 0 then inducedGl3 S x * inducedGl3 S y
      else inducedGl3 S x * chtTheta (inducedGl3 S y) (normMult S y.left)
    simp [map_mul]
  · change normMult S (x * y).left = normMult S x.left * normMult S y.left
    rw [SemidirectProduct.mul_left, map_mul, hnorm x.right y.left]
  · unfold evenChtLift
    rw [(chtConj_intertwines_even (inducedGl3 S x) (normMult S x.left)).1]
    have hnorm_c : normMult S (S.conjAut x.left) = normMult S x.left := by
      have hcc : S.conjAut (S.conjAut x.left) = x.left := by
        change (S.conjAut * S.conjAut) x.left = x.left
        rw [hc2, MulAut.one_apply]
      simp [normMult, hcc, mul_comm]
    refine ChtGroup3.ext ?_ hnorm_c.symm rfl
    dsimp only
    let xc : H ⋊[S.cubicAct] Multiplicative (ZMod 3) := ⟨S.conjAut x.left, x.right⟩
    have hmx : inducedGl3 S x = inducedGl3 S (SemidirectProduct.inl x.left) *
        inducedGl3 S (SemidirectProduct.inr x.right) := by
      rw [← map_mul, SemidirectProduct.inl_left_mul_inr_right x]
    have hmc : inducedGl3 S xc = inducedGl3 S (SemidirectProduct.inl xc.left) *
        inducedGl3 S (SemidirectProduct.inr xc.right) := by
      rw [← map_mul, SemidirectProduct.inl_left_mul_inr_right xc]
    have hr : chtTheta (inducedGl3 S (SemidirectProduct.inr x.right)) 1 =
        inducedGl3 S (SemidirectProduct.inr x.right) := by
      rw [inducedGl3_inr_eq]
      unfold chtTheta permMonomial
      rw [scalarGl3_one, one_mul, MonoidHom.coe_mk, OneHom.coe_mk, dualGl3_monomialGl3_one]
    have hl : chtTheta (inducedGl3 S (SemidirectProduct.inl x.left)) (normMult S x.left) =
        inducedGl3 S (SemidirectProduct.inl (S.conjAut x.left)) := by
      rw [inducedGl3_inl_eq, inducedGl3_inl_eq]
      have horb_dual : ∀ j : Fin 3, (normMult S x.left).val * (charOrbit S j x.left).inv =
          (charOrbit S j (S.conjAut x.left)).val := fun j => by
        have hsub : ∀ k : Multiplicative (ZMod 3),
            (normMult S x.left).val * (S.seedChar (S.cubicAct k x.left)).inv =
              (S.seedChar (S.cubicAct k (S.conjAut x.left))).val := fun k => by
          have hck : S.cubicAct k (S.conjAut x.left) = S.conjAut (S.cubicAct k x.left) := by
            change (S.cubicAct k * S.conjAut) x.left = (S.conjAut * S.cubicAct k) x.left
            rw [hcomm k]
          rw [hck, ← hnorm k x.left]
          change (S.seedChar (S.conjAut (S.cubicAct k x.left))).val *
              (S.seedChar (S.cubicAct k x.left)).val * (S.seedChar (S.cubicAct k x.left)).inv = _
          rw [mul_assoc, (S.seedChar (S.cubicAct k x.left)).val_inv, mul_one]
        rcases fin3_cases j with rfl | rfl | rfl
        · simpa [charOrbit] using hsub 1
        · exact hsub (Multiplicative.ofAdd (2 : ZMod 3))
        · exact hsub (Multiplicative.ofAdd (1 : ZMod 3))
      apply Units.ext
      change Matrix.diagonal (fun _ : Fin 3 => (normMult S x.left).val) *
          (Matrix.of (fun a b : Fin 3 =>
            if a = b then (charOrbit S b x.left).inv else 0)).transpose =
        Matrix.of (fun i j : Fin 3 => if i = j then (charOrbit S j (S.conjAut x.left)).val else 0)
      ext i j
      rw [Matrix.diagonal_mul]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte, horb_dual i]
      · simp [Matrix.transpose_apply, hij, Ne.symm hij]
    have hmulθ := chtTheta_mul (inducedGl3 S (SemidirectProduct.inl x.left))
      (inducedGl3 S (SemidirectProduct.inr x.right)) (normMult S x.left) 1
    rw [mul_one] at hmulθ
    exact (congrArg (fun m => chtTheta m (normMult S x.left)) hmx).trans
      ((hmulθ.trans (congrArg₂ (· * ·) hl hr)).trans hmc.symm)
  · change (if (0 : ZMod 2) = 0 then normMult S x.left else -normMult S x.left) = normMult S x.left
    simp

/-! ### 5. Schur Irreducibility, Thorne Adequacy, and Component-Connectivity Transfer -/

/-- Pairwise distinctness of the three conjugate characters `(ψ, ψ^{σ²}, ψ^σ)` on `H`. -/
def IsOrbitDistinct {H D R : Type*} [Group H] [Group D] [CommRing R] (S : CmSeed3 H D R) : Prop :=
  charOrbit S 0 ≠ charOrbit S 1 ∧ charOrbit S 0 ≠ charOrbit S 2 ∧ charOrbit S 1 ≠ charOrbit S 2

/-- Subspace irreducibility of `ρ : G →* GL_3(k)` over `Fin 3 → k`. -/
def IsSubspaceIrred {G k : Type*} [Group G] [Field k]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 3) k) : Prop :=
  ∀ W : Submodule k (Fin 3 → k),
    (∀ g : G, ∀ v ∈ W, (ρ g).val.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Thorne adequacy on a residual CM seed over `k`: `IsOrbitDistinct` and `3 ≠ 0`, `2 ≠ 0`. -/
def IsThorneAdequate {H D k : Type*} [Group H] [Group D] [Field k] (S : CmSeed3 H D k) : Prop :=
  IsOrbitDistinct S ∧ (3 : k) ≠ 0 ∧ (2 : k) ≠ 0

private theorem exists_char_diff {H k : Type*} [Group H] [Field k]
    {χ₁ χ₂ : H →* kˣ} (hne : χ₁ ≠ χ₂) : ∃ h : H, (χ₁ h).val ≠ (χ₂ h).val := by
  by_contra hall
  exact hne (MonoidHom.ext fun h =>
    Units.ext (Classical.byContradiction fun hval => hall ⟨h, hval⟩))

/-- Over any field `k`, `IsOrbitDistinct S` forces scalar centralizer and `IsSubspaceIrred`
for `inducedGl3 S`. -/
theorem schur_irred_of_orbitDistinct {H D k : Type*} [Group H] [Group D] [Field k]
    (S : CmSeed3 H D k) (hOrb : IsOrbitDistinct S) :
    (∀ X : Matrix (Fin 3) (Fin 3) k,
        (∀ g, X * (inducedGl3 S g).val = (inducedGl3 S g).val * X) →
          ∃ c : k, X = Matrix.scalar (Fin 3) c) ∧
      IsSubspaceIrred (inducedGl3 S) := by
  rcases hOrb with ⟨h01, h02, h12⟩
  have hinl_diag : ∀ h : H, (inducedGl3 S (SemidirectProduct.inl h)).val =
      Matrix.diagonal (fun m => (charOrbit S m h).val) := fun h => by
    rw [inducedGl3_inl_eq, diagGl3_val]
  let s := SemidirectProduct.inr (N := H) (φ := S.cubicAct) (Multiplicative.ofAdd (1 : ZMod 3))
  have hs : (inducedGl3 S s).val = (permMonomial k cycPerm3).val :=
    congrArg Units.val (inducedGl3_inl_and_inr S).2
  have hc0 : cycPerm3 0 = 1 := by decide
  have hc1 : cycPerm3 1 = 2 := by decide
  have hc2 : cycPerm3 2 = 0 := by decide
  refine ⟨fun X hcomm => ?_, fun W hinv => ?_⟩
  · have hoff : ∀ i j : Fin 3, i ≠ j → X i j = 0 := fun i j hij => by
      rcases exists_char_diff ((fin3_inj_of_ne h01 h02 h12).ne hij) with ⟨h, hh⟩
      have hmat := congrArg (fun M => M i j) (hcomm (SemidirectProduct.inl h))
      rw [hinl_diag, Matrix.mul_diagonal, Matrix.diagonal_mul] at hmat
      have hsub : ((charOrbit S j h).val - (charOrbit S i h).val) * X i j = 0 := by
        rw [sub_mul, mul_comm _ (X i j), hmat, sub_self]
      exact (mul_eq_zero.mp hsub).resolve_left fun hdiff => hh (sub_eq_zero.mp hdiff).symm
    have hc10 := congrArg (fun M => M 1 0) (hcomm s)
    have hc21 := congrArg (fun M => M 2 1) (hcomm s)
    rw [hs] at hc10 hc21
    have hX10 : X 1 1 = X 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, permMonomial, monomialGl3, hc0, hc1, hc2]
        using hc10
    have hX21 : X 2 2 = X 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, permMonomial, monomialGl3, hc0, hc1, hc2]
        using hc21
    exact ⟨X 0 0, mat3_ext (by simp) (hoff 0 1 (by decide)) (hoff 0 2 (by decide))
      (hoff 1 0 (by decide)) (by simpa using hX10) (hoff 1 2 (by decide))
      (hoff 2 0 (by decide)) (hoff 2 1 (by decide)) (by simpa using hX21.trans hX10)⟩
  · rw [or_iff_not_imp_left]
    intro hWne
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hWne with ⟨v, hvW, hv0⟩
    have hs_mul : ∀ w : Fin 3 → k, (inducedGl3 S s).val.mulVec w =
        fun i => if i = 0 then w 2 else if i = 1 then w 0 else w 1 := fun w => by
      rw [hs]
      exact vec3_ext
        (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, permMonomial, monomialGl3,
          hc0, hc1, hc2])
        (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, permMonomial, monomialGl3,
          hc0, hc1, hc2])
        (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, permMonomial, monomialGl3,
          hc0, hc1, hc2])
    have hproj : ∀ (h : H) (j : Fin 3) (y : Fin 3 → k),
        (inducedGl3 S (SemidirectProduct.inl h)).val.mulVec y - (charOrbit S j h).val • y =
          fun m => ((charOrbit S m h).val - (charOrbit S j h).val) * y m := fun h j y =>
      funext fun m => by simp [hinl_diag, Matrix.mulVec_diagonal, sub_mul]
    have hex_u : ∃ u ∈ W, u 0 ≠ 0 := by
      by_cases hv_0 : v 0 = 0
      · by_cases hv_2 : v 2 = 0
        · have hv_1 : v 1 ≠ 0 := fun hv_1 => hv0 (vec3_ext hv_0 hv_1 hv_2)
          let v' := (inducedGl3 S s).val.mulVec v
          refine ⟨(inducedGl3 S s).val.mulVec v', hinv s v' (hinv s v hvW), ?_⟩
          dsimp [v']
          rw [hs_mul, hs_mul]
          simpa using hv_1
        · refine ⟨(inducedGl3 S s).val.mulVec v, hinv s v hvW, ?_⟩
          rw [hs_mul]
          simpa using hv_2
      · exact ⟨v, hvW, hv_0⟩
    rcases hex_u with ⟨u, huW, hu0⟩
    rcases exists_char_diff h01 with ⟨h₁, hh₁⟩
    rcases exists_char_diff h02 with ⟨h₂, hh₂⟩
    let w₁ := (inducedGl3 S (SemidirectProduct.inl h₁)).val.mulVec u - (charOrbit S 1 h₁).val • u
    have hw₁W : w₁ ∈ W := W.sub_mem (hinv (SemidirectProduct.inl h₁) u huW) (W.smul_mem _ huW)
    let w₂ := (inducedGl3 S (SemidirectProduct.inl h₂)).val.mulVec w₁ - (charOrbit S 2 h₂).val • w₁
    have hw₂W : w₂ ∈ W := W.sub_mem (hinv (SemidirectProduct.inl h₂) w₁ hw₁W) (W.smul_mem _ hw₁W)
    have hw₂_eq : w₂ = fun m => ((charOrbit S m h₂).val - (charOrbit S 2 h₂).val) *
        (((charOrbit S m h₁).val - (charOrbit S 1 h₁).val) * u m) := by
      dsimp [w₂, w₁]
      rw [hproj, hproj]
    have hw₂_0 : w₂ 0 ≠ 0 := by
      rw [hw₂_eq]
      exact mul_ne_zero (sub_ne_zero.mpr hh₂) (mul_ne_zero (sub_ne_zero.mpr hh₁) hu0)
    let b0 : Fin 3 → k := fun i => if i = 0 then 1 else 0
    let b1 : Fin 3 → k := fun i => if i = 1 then 1 else 0
    let b2 : Fin 3 → k := fun i => if i = 2 then 1 else 0
    have hb0W : b0 ∈ W := by
      have heq : (w₂ 0)⁻¹ • w₂ = b0 := vec3_ext (inv_mul_cancel₀ hw₂_0)
        (by simp [b0, hw₂_eq]) (by simp [b0, hw₂_eq])
      exact heq ▸ W.smul_mem _ hw₂W
    have hb1W : b1 ∈ W := by
      have hmem := hinv s b0 hb0W
      rw [hs_mul, show (fun i : Fin 3 => if i = 0 then b0 2 else if i = 1 then b0 0 else b0 1) = b1
        from vec3_ext (by simp [b0, b1]) (by simp [b0, b1]) (by simp [b0, b1])] at hmem
      exact hmem
    have hb2W : b2 ∈ W := by
      have hmem := hinv s b1 hb1W
      rw [hs_mul, show (fun i : Fin 3 => if i = 0 then b1 2 else if i = 1 then b1 0 else b1 1) = b2
        from vec3_ext (by simp [b1, b2]) (by simp [b1, b2]) (by simp [b1, b2])] at hmem
      exact hmem
    apply top_unique
    intro x _
    rw [show x = x 0 • b0 + x 1 • b1 + x 2 • b2 from
      vec3_ext (by simp [b0, b1, b2]) (by simp [b0, b1, b2]) (by simp [b0, b1, b2])]
    exact W.add_mem (W.add_mem (W.smul_mem _ hb0W) (W.smul_mem _ hb1W)) (W.smul_mem _ hb2W)

/-- Thorne adequacy adjoint vanishing: under `IsThorneAdequate S`, every traceless commuting
matrix vanishes (`H^0(G, ad^0) = 0`), `inducedGl3 S` is irreducible, and `IsUnit (2 : k)`. -/
theorem thorne_adZero_vanishing {H D k : Type*} [Group H] [Group D] [Field k]
    (S : CmSeed3 H D k) (hAdeq : IsThorneAdequate S) :
    (∀ X : Matrix (Fin 3) (Fin 3) k, X.trace = 0 →
        (∀ g, X * (inducedGl3 S g).val = (inducedGl3 S g).val * X) → X = 0) ∧
      IsSubspaceIrred (inducedGl3 S) ∧ IsUnit (2 : k) := by
  rcases hAdeq with ⟨hOrb, h3, h2⟩
  have hschur := schur_irred_of_orbitDistinct S hOrb
  refine ⟨fun X htr hcomm => ?_, hschur.2, h2.isUnit⟩
  rcases hschur.1 X hcomm with ⟨c, rfl⟩
  have htr_sc : (Matrix.scalar (Fin 3) c).trace = (3 : k) * c := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, Fin.sum_univ_three]
    ring
  rw [htr_sc] at htr
  rcases mul_eq_zero.mp htr with h3z | rfl
  · exact False.elim (h3 h3z)
  · simp

/-- Local-global component-connectivity transfer from the induced CM seed (BLGGT Prop. 2.1.2
and Thm. 4.2.1, Geraghty Sec. 3-4). -/
theorem component_transfer_from_cm_seed {H D A k γ β : Type*}
    [Group H] [Group D] [CommRing A] [Field k] (π : A →+* k) (S : CmSeed3 H D A)
    (ρ : (H ⋊[S.cubicAct] Multiplicative (ZMod 3)) →* Matrix.GeneralLinearGroup (Fin 3) A)
    (comp : (D →* Matrix.GeneralLinearGroup (Fin 3) A) → γ)
    (patchInv : ((H ⋊[S.cubicAct] Multiplicative (ZMod 3)) →* Matrix.GeneralLinearGroup (Fin 3) k) →
      γ → β)
    (hSeed : IsSeedCompliant S) (hAdeq : IsThorneAdequate (mapSeed3 π S))
    (hRes : (Matrix.GeneralLinearGroup.map π).comp ρ =
      (Matrix.GeneralLinearGroup.map π).comp (inducedGl3 S))
    (hComp : comp (ρ.comp (SemidirectProduct.inl.comp S.localSplit)) =
      comp (diagGl3 S.localDiag)) :
    comp (ρ.comp (SemidirectProduct.inl.comp S.localSplit)) = comp (seedLocalGl3 S) ∧
      IsSubspaceIrred ((Matrix.GeneralLinearGroup.map π).comp ρ) ∧
      patchInv ((Matrix.GeneralLinearGroup.map π).comp ρ)
        (comp (ρ.comp (SemidirectProduct.inl.comp S.localSplit))) =
        patchInv ((Matrix.GeneralLinearGroup.map π).comp (inducedGl3 S))
          (comp (seedLocalGl3 S)) := by
  have hce : comp (ρ.comp (SemidirectProduct.inl.comp S.localSplit)) = comp (seedLocalGl3 S) := by
    rw [seedLocalGl3_eq_diagGl3 S hSeed.2.1, hComp]
  refine ⟨hce, ?_, by rw [hRes, hce]⟩
  rw [hRes, (inducedGl3_mapSeed3_and_compliant π S).1]
  exact (thorne_adZero_vanishing (mapSeed3 π S) hAdeq).2.1

/-! ### 6. Closed Ground Realizations Over ZMod 5 and ZMod 7 -/

/-- Closed ground `ChtGroup3 (ZMod 5)` realization in the odd coset. -/
def chtPointFive : ChtGroup3 (ZMod 5) :=
  ⟨monomialGl3 cycPerm3 (fun i => if i = 0 then Units.mk0 2 (by decide)
      else if i = 1 then Units.mk0 3 (by decide) else Units.mk0 4 (by decide)),
   Units.mk0 2 (by decide), 1⟩

/-- Closed ground `ChtGroup3 (ZMod 7)` realization in the odd coset. -/
def chtPointSeven : ChtGroup3 (ZMod 7) :=
  ⟨monomialGl3 (Equiv.swap 0 2) (fun i => if i = 0 then Units.mk0 3 (by decide)
      else if i = 1 then Units.mk0 5 (by decide) else Units.mk0 6 (by decide)),
   Units.mk0 3 (by decide), 1⟩

/-- Ground verification of `chtPointFive` and `chtPointSeven`. -/
theorem chtPoints_five_and_seven_props :
    (chtMult chtPointFive).val = 3 ∧ (Matrix.GeneralLinearGroup.det chtPointFive.mat).val = 4 ∧
      chtPointSeven.mult.val + (chtMult chtPointSeven).val = 0 ∧
      chtPointFive.parity + chtPointSeven.parity = 0 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  unfold chtPointFive
  dsimp only
  rw [det_monomialGl3, (permSign_cycPerm3_and_swap (R := ZMod 5)).1]
  decide

/-- Closed ground CM weight (`purity = 2`, positive `(4, 1, -2)`, conjugate `(-6, -3, 0)`). -/
def cmWeightFive : CmWeight3 :=
  ⟨2, fun p => if p.2 = 0 then (if p.1 = 0 then 4 else if p.1 = 1 then 1 else -2)
    else (if p.1 = 0 then -6 else if p.1 = 1 then -3 else 0)⟩

/-- Closed ground CM weight (`purity = 1`, positive `(5, 2, -3)`, conjugate `(-6, -3, 2)`). -/
def cmWeightSeven : CmWeight3 :=
  ⟨1, fun p => if p.2 = 0 then (if p.1 = 0 then 5 else if p.1 = 1 then 2 else -3)
    else (if p.1 = 0 then -6 else if p.1 = 1 then -3 else 2)⟩

/-- Both `cmWeightFive` and `cmWeightSeven` satisfy `IsPurityBalanced` and `IsRegularTriple`. -/
theorem cmWeights_five_and_seven_regular :
    IsPurityBalanced cmWeightFive ∧ IsRegularTriple (hodgeTriple cmWeightFive) ∧
      IsPurityBalanced cmWeightSeven ∧ IsRegularTriple (hodgeTriple cmWeightSeven) := by
  unfold IsPurityBalanced IsRegularTriple
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Cyclic `ZMod 3` permutation action on `(Fin 3 → Rˣ) × Rˣ`. -/
def torusCubic (R : Type*) [CommRing R] :
    Multiplicative (ZMod 3) →* MulAut ((Fin 3 → Rˣ) × Rˣ) where
  toFun k := ⟨⟨fun p => (fun i => p.1 (cycPermHom k i), p.2),
    fun p => (fun i => p.1 ((cycPermHom k).symm i), p.2),
    fun p => Prod.ext (funext fun i => by simp) rfl,
    fun p => Prod.ext (funext fun i => by simp) rfl⟩, fun _ _ => rfl⟩
  map_one' := MulEquiv.ext fun _ => Prod.ext (funext fun _ => rfl) rfl
  map_mul' x y := MulEquiv.ext fun p => Prod.ext (funext fun i => by
    simp only [MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [mul_comm x y, map_mul, Equiv.Perm.mul_apply]) rfl

/-- Polarized complex conjugation involution `(u, t) ↦ (t · u⁻¹, t)` on `(Fin 3 → Rˣ) × Rˣ`. -/
def torusConj (R : Type*) [CommRing R] : MulAut ((Fin 3 → Rˣ) × Rˣ) :=
  let f : (Fin 3 → Rˣ) × Rˣ → (Fin 3 → Rˣ) × Rˣ := fun p =>
    (fun i => p.2 * ⟨(p.1 i).inv, (p.1 i).val, (p.1 i).inv_val, (p.1 i).val_inv⟩, p.2)
  have hf : Function.LeftInverse f f := fun p => Prod.ext (funext fun i => Units.ext (by
    change p.2.val * ((p.1 i).val * p.2.inv) = (p.1 i).val
    rw [mul_comm (p.1 i).val p.2.inv, ← mul_assoc, p.2.val_inv, one_mul])) rfl
  ⟨⟨f, f, hf, hf⟩, fun p q => Prod.ext (funext fun i => Units.ext (by
    change (p.2.val * q.2.val) * ((q.1 i).inv * (p.1 i).inv) =
      (p.2.val * (p.1 i).inv) * (q.2.val * (q.1 i).inv)
    ring)) rfl⟩

/-- Evaluation character `(u, t) ↦ u_0` on `(Fin 3 → Rˣ) × Rˣ`. -/
def torusChar (R : Type*) [CommRing R] : ((Fin 3 → Rˣ) × Rˣ) →* Rˣ :=
  ⟨⟨fun p => p.1 0, rfl⟩, fun _ _ => rfl⟩

/-- Target local diagonal character triple `(d_0, d_1 d_2, d_2)` on `Fin 3 → Rˣ`. -/
def torusDiag (R : Type*) [CommRing R] : Fin 3 → (Fin 3 → Rˣ) →* Rˣ
  | 0 => ⟨⟨fun d => d 0, rfl⟩, fun _ _ => rfl⟩
  | 1 => ⟨⟨fun d => d 1 * d 2, by simp⟩, fun _ _ => mul_mul_mul_comm _ _ _ _⟩
  | 2 => ⟨⟨fun d => d 2, rfl⟩, fun _ _ => rfl⟩

/-- Split local decomposition map `d ↦ ((d_0, d_2, d_1 d_2), 1)` on `Fin 3 → Rˣ`. -/
def torusSplit (R : Type*) [CommRing R] : (Fin 3 → Rˣ) →* ((Fin 3 → Rˣ) × Rˣ) where
  toFun d := (fun i => if i = 0 then d 0 else if i = 1 then d 2 else d 1 * d 2, 1)
  map_one' := by exact Prod.ext (vec3_ext rfl rfl (mul_one 1)) rfl
  map_mul' x y := by
    exact Prod.ext (vec3_ext rfl rfl (mul_mul_mul_comm (x 1) (y 1) (x 2) (y 2))) (mul_one 1).symm

/-- Compatibility of `torusChar`, `torusSplit`, `torusDiag`, `torusConj`, and `torusCubic`. -/
theorem torus_seed_components {R : Type*} [CommRing R]
    (d : Fin 3 → Rˣ) (p : (Fin 3 → Rˣ) × Rˣ) :
    torusChar R (torusSplit R d) = torusDiag R 0 d ∧
      (torusConj R * torusConj R) p = p ∧ torusCubic R 1 p = p :=
  ⟨rfl, (torusConj R).left_inv p, by rw [map_one, MulAut.one_apply]⟩

/-- Closed global CM automorphic seed `cmSeedFive` over `ZMod 5`. -/
def cmSeedFive : CmSeed3 ((Fin 3 → (ZMod 5)ˣ) × (ZMod 5)ˣ) (Fin 3 → (ZMod 5)ˣ) (ZMod 5) :=
  ⟨torusCubic (ZMod 5), torusConj (ZMod 5), torusChar (ZMod 5),
   torusSplit (ZMod 5), torusDiag (ZMod 5), cmWeightFive⟩

/-- Closed global CM automorphic seed `cmSeedSeven` over `ZMod 7`. -/
def cmSeedSeven : CmSeed3 ((Fin 3 → (ZMod 7)ˣ) × (ZMod 7)ˣ) (Fin 3 → (ZMod 7)ˣ) (ZMod 7) :=
  ⟨torusCubic (ZMod 7), torusConj (ZMod 7), torusChar (ZMod 7),
   torusSplit (ZMod 7), torusDiag (ZMod 7), cmWeightSeven⟩

private theorem torusSeed_polarized_and_diag {R : Type*} [CommRing R] (W : CmWeight3)
    (hpur : IsPurityBalanced W) (hreg : IsRegularTriple (hodgeTriple W)) :
    IsPolarizedSeed ⟨torusCubic R, torusConj R, torusChar R, torusSplit R, torusDiag R, W⟩ ∧
      IsLocalMatch ⟨torusCubic R, torusConj R, torusChar R, torusSplit R, torusDiag R, W⟩ ∧
      IsSeedCompliant ⟨torusCubic R, torusConj R, torusChar R, torusSplit R, torusDiag R, W⟩ := by
  let S : CmSeed3 ((Fin 3 → Rˣ) × Rˣ) (Fin 3 → Rˣ) R :=
    ⟨torusCubic R, torusConj R, torusChar R, torusSplit R, torusDiag R, W⟩
  have hpol : IsPolarizedSeed S := ⟨MulEquiv.ext (torusConj R).left_inv,
    fun _ => MulEquiv.ext fun _ => rfl, fun _ _ => by
      have hn : ∀ q : (Fin 3 → Rˣ) × Rˣ, normMult S q = q.2 := fun q => Units.ext (by
        change (q.2.val * (q.1 0).inv) * (q.1 0).val = q.2.val
        rw [mul_assoc, (q.1 0).inv_val, mul_one])
      rw [hn, hn]
      rfl⟩
  have hdiag : IsLocalMatch S := fun j => MonoidHom.ext fun d => by
    rcases fin3_cases j with rfl | rfl | rfl
    · rfl
    · change (torusSplit R d).1 (cycPermHom (Multiplicative.ofAdd 2) 0) = d 1 * d 2
      rw [show cycPermHom (Multiplicative.ofAdd (2 : ZMod 3)) 0 = 2 by decide]
      rfl
    · change (torusSplit R d).1 (cycPermHom (Multiplicative.ofAdd 1) 0) = d 2
      rw [show cycPermHom (Multiplicative.ofAdd (1 : ZMod 3)) 0 = 1 by decide]
      rfl
  exact ⟨hpol, hdiag, hpol, hdiag, hpur, hreg⟩

private theorem torusSeed_orbitDistinct {k : Type*} [Field k]
    {S : CmSeed3 ((Fin 3 → kˣ) × kˣ) (Fin 3 → kˣ) k} (u : kˣ) (hu : u ≠ 1)
    (hc : S.cubicAct = torusCubic k) (hs : S.seedChar = torusChar k) :
    IsOrbitDistinct S := by
  have horb0 : ∀ p, charOrbit S 0 p = p.1 0 := fun p => by simp [charOrbit, hs, torusChar]
  have horb1 : ∀ p, charOrbit S 1 p = p.1 2 := fun p => by
    simp [charOrbit, hs, hc, torusChar, torusCubic,
      show cycPermHom (Multiplicative.ofAdd (2 : ZMod 3)) 0 = 2 by decide]
  have horb2 : ∀ p, charOrbit S 2 p = p.1 1 := fun p => by
    simp [charOrbit, hs, hc, torusChar, torusCubic,
      show cycPermHom (Multiplicative.ofAdd (1 : ZMod 3)) 0 = 1 by decide]
  let p0 : (Fin 3 → kˣ) × kˣ := (fun i => if i = 0 then u else 1, 1)
  let p1 : (Fin 3 → kˣ) × kˣ := (fun i => if i = 1 then u else 1, 1)
  refine ⟨fun heq => hu ?_, fun heq => hu ?_, fun heq => hu ?_⟩
  · simpa [p0, horb0, horb1] using DFunLike.congr_fun heq p0
  · simpa [p0, horb0, horb2] using DFunLike.congr_fun heq p0
  · simpa [p1, horb1, horb2] using (DFunLike.congr_fun heq p1).symm

/-- Closed ground verification of `cmSeedFive` over `ZMod 5`. -/
theorem cmSeedFive_complete :
    IsPolarizedSeed cmSeedFive ∧ IsLocalMatch cmSeedFive ∧
      IsSeedCompliant cmSeedFive ∧ IsOrbitDistinct cmSeedFive := by
  have hw := cmWeights_five_and_seven_regular
  have hpd := torusSeed_polarized_and_diag (R := ZMod 5) cmWeightFive hw.1 hw.2.1
  exact ⟨hpd.1, hpd.2.1, hpd.2.2,
    torusSeed_orbitDistinct (Units.mk0 (2 : ZMod 5) (by decide)) (by decide) rfl rfl⟩

/-- Closed ground verification of `cmSeedSeven` over `ZMod 7`. -/
theorem cmSeedSeven_complete :
    IsSeedCompliant cmSeedSeven ∧ IsThorneAdequate cmSeedSeven ∧
      IsSubspaceIrred (inducedGl3 cmSeedSeven) ∧
      seedLocalGl3 cmSeedSeven = diagGl3 cmSeedSeven.localDiag := by
  have hw := cmWeights_five_and_seven_regular
  have hpd := torusSeed_polarized_and_diag (R := ZMod 7) cmWeightSeven hw.2.2.1 hw.2.2.2
  have hadeq : IsThorneAdequate cmSeedSeven :=
    ⟨torusSeed_orbitDistinct (Units.mk0 (3 : ZMod 7) (by decide)) (by decide) rfl rfl,
     by decide, by decide⟩
  exact ⟨hpd.2.2, hadeq, (thorne_adZero_vanishing cmSeedSeven hadeq).2.1,
    seedLocalGl3_eq_diagGl3 cmSeedSeven hpd.2.1⟩

/-! ### 7. Five Sharpness and Obstruction Counterexamples -/

/-- Closed non-trivial `ZMod 3`-invariant norm seed `(u, t) ↦ u_0 u_1 u_2` over `ZMod 5`. -/
def invSeedFive : CmSeed3 ((Fin 3 → (ZMod 5)ˣ) × (ZMod 5)ˣ) (Fin 3 → (ZMod 5)ˣ) (ZMod 5) :=
  ⟨torusCubic (ZMod 5), torusConj (ZMod 5),
   ⟨⟨fun p => p.1 0 * p.1 1 * p.1 2, by simp⟩, fun x y => by
     change (x.1 0 * y.1 0) * (x.1 1 * y.1 1) * (x.1 2 * y.1 2) =
       (x.1 0 * x.1 1 * x.1 2) * (y.1 0 * y.1 1 * y.1 2)
     ac_rfl⟩,
   torusSplit (ZMod 5), torusDiag (ZMod 5), cmWeightFive⟩

/-- `invSeedFive` is non-trivial (`ψ(2, 1, 1) = 2`) and strictly `ZMod 3`-invariant. -/
theorem invSeedFive_nontrivial_and_invariant :
    (invSeedFive.seedChar (fun i => if i = 0 then Units.mk0 2 (by decide) else 1, 1)).val = 2 ∧
      charOrbit invSeedFive 1 = charOrbit invSeedFive 0 ∧
      charOrbit invSeedFive 2 = charOrbit invSeedFive 0 := by
  refine ⟨by decide, MonoidHom.ext fun p => Units.ext ?_, MonoidHom.ext fun p => Units.ext ?_⟩
  · let σ := cycPermHom (Multiplicative.ofAdd (2 : ZMod 3))
    change (p.1 (σ 0)).val * (p.1 (σ 1)).val * (p.1 (σ 2)).val =
      (p.1 0).val * (p.1 1).val * (p.1 2).val
    rw [show σ 0 = 2 by decide, show σ 1 = 0 by decide, show σ 2 = 1 by decide]
    ring
  · let σ := cycPermHom (Multiplicative.ofAdd (1 : ZMod 3))
    change (p.1 (σ 0)).val * (p.1 (σ 1)).val * (p.1 (σ 2)).val =
      (p.1 0).val * (p.1 1).val * (p.1 2).val
    rw [show σ 0 = 1 by decide, show σ 1 = 2 by decide, show σ 2 = 0 by decide]
    ring

/-- **Obstruction 1 (Conjugate-invariant character reducibility)**: `permMonomial` of
`cycPerm3` is a non-scalar centralizer element of `inducedGl3 invSeedFive`, and
`inducedGl3 invSeedFive` fails `IsSubspaceIrred`. -/
theorem conj_invariant_reducible_obstruction :
    (∀ g, (permMonomial (ZMod 5) cycPerm3).val * (inducedGl3 invSeedFive g).val =
        (inducedGl3 invSeedFive g).val * (permMonomial (ZMod 5) cycPerm3).val) ∧
      (∀ c : ZMod 5, (permMonomial (ZMod 5) cycPerm3).val ≠ Matrix.scalar (Fin 3) c) ∧
      ¬ IsSubspaceIrred (inducedGl3 invSeedFive) := by
  have hinv := invSeedFive_nontrivial_and_invariant
  have hinl_sc : ∀ h, (inducedGl3 invSeedFive (SemidirectProduct.inl h)).val =
      Matrix.scalar (Fin 3) (invSeedFive.seedChar h).val := fun h => by
    rw [inducedGl3_inl_eq, diagGl3_val]
    exact congrArg Matrix.diagonal (vec3_ext rfl
      (congrArg Units.val (DFunLike.congr_fun hinv.2.1 h))
      (congrArg Units.val (DFunLike.congr_fun hinv.2.2 h)))
  refine ⟨fun g => ?_, fun c hc => ?_, fun hirr => ?_⟩
  · let P := (permMonomial (ZMod 5) cycPerm3).val
    rw [← SemidirectProduct.inl_left_mul_inr_right g, map_mul, Units.val_mul]
    have hcomm_l : P * (inducedGl3 invSeedFive (SemidirectProduct.inl g.left)).val =
        (inducedGl3 invSeedFive (SemidirectProduct.inl g.left)).val * P := by
      rw [hinl_sc]
      ext i j
      change (P * Matrix.diagonal (fun _ : Fin 3 => (invSeedFive.seedChar g.left).val)) i j =
        (Matrix.diagonal (fun _ : Fin 3 => (invSeedFive.seedChar g.left).val) * P) i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    have hcomm_r : P * (inducedGl3 invSeedFive (SemidirectProduct.inr g.right)).val =
        (inducedGl3 invSeedFive (SemidirectProduct.inr g.right)).val * P := by
      dsimp only [P]
      rw [inducedGl3_inr_eq, ← Units.val_mul, ← Units.val_mul,
        cycPermHom_ground_order.1.symm, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm]
    rw [← mul_assoc, hcomm_l, mul_assoc, hcomm_r, ← mul_assoc]
  · have h10 := congrArg (fun M => M 1 0) hc
    rw [show (permMonomial (ZMod 5) cycPerm3).val 1 0 = 1 by decide,
      show (Matrix.scalar (Fin 3) c) 1 0 = 0 by simp] at h10
    exact one_ne_zero h10
  · let ones : Fin 3 → ZMod 5 := fun _ => 1
    let W : Submodule (ZMod 5) (Fin 3 → ZMod 5) := Submodule.span (ZMod 5) {ones}
    have hW_inv : ∀ g, ∀ v ∈ W, (inducedGl3 invSeedFive g).val.mulVec v ∈ W := by
      intro g v hv
      rw [Submodule.mem_span_singleton] at hv ⊢
      rcases hv with ⟨a, rfl⟩
      rw [Matrix.mulVec_smul]
      have hr_ones :
          (inducedGl3 invSeedFive (SemidirectProduct.inr g.right)).val.mulVec ones = ones := by
        rw [inducedGl3_inr_eq]
        funext i
        simp only [Matrix.mulVec, dotProduct, permMonomial, MonoidHom.coe_mk, OneHom.coe_mk,
          monomialGl3, Matrix.of_apply, ones, mul_one]
        rw [Finset.sum_eq_single ((cycPermHom g.right).symm i)]
        · simp
        · intro j _ hj
          have hne : i ≠ cycPermHom g.right j := fun heq =>
            hj (by rw [heq, Equiv.symm_apply_apply])
          simp [hne]
        · exact fun hmem => False.elim (hmem (Finset.mem_univ _))
      have h_ones : (inducedGl3 invSeedFive g).val.mulVec ones =
          (invSeedFive.seedChar g.left).val • ones := by
        rw [← SemidirectProduct.inl_left_mul_inr_right g, map_mul, Units.val_mul,
          ← Matrix.mulVec_mulVec, hr_ones, hinl_sc]
        exact funext fun _ => by simp [Matrix.mulVec_diagonal, ones]
      rw [h_ones, smul_smul]
      exact ⟨a * (invSeedFive.seedChar g.left).val, rfl⟩
    rcases hirr W hW_inv with hbot | htop
    · have hmem : ones ∈ W := Submodule.subset_span (Set.mem_singleton ones)
      rw [hbot, Submodule.mem_bot] at hmem
      exact absurd (congrFun hmem 0) (by decide)
    · have hmem : (fun i : Fin 3 => if i = 0 then (1 : ZMod 5) else 0) ∈ W := by
        rw [htop]
        exact Submodule.mem_top
      rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
      exact one_ne_zero ((by simpa [ones] using congrFun ha 0 : a = 1).symm.trans
        (by simpa [ones] using congrFun ha 1))

/-- Closed regular CM weight `unbalancedWeight` violating `a_τ + a_{τ ∘ c} = -w` at `i = 0`. -/
def unbalancedWeight : CmWeight3 :=
  ⟨2, fun p => if p.2 = 0 then (if p.1 = 0 then 4 else if p.1 = 1 then 1 else -2)
    else (if p.1 = 0 then -5 else if p.1 = 1 then -3 else 0)⟩

/-- `unbalancedWeight` is Hodge-Tate regular and exercises `purity` and `embedWt`. -/
theorem isRegularTriple_unbalancedWeight :
    IsRegularTriple (hodgeTriple unbalancedWeight) ∧
      unbalancedWeight.purity = 2 ∧ cmWeightFive.embedWt (0, 0) + cmWeightSeven.purity = 5 := by
  unfold IsRegularTriple
  exact ⟨by decide, rfl, by decide⟩

/-- **Obstruction 2 (Purity-sum violation breaking conjugate self-duality)**:
`unbalancedWeight` fails `IsPurityBalanced`, and trivializing `conjAut` breaks `chtConj`
intertwining on `evenChtLift` over `ZMod 5`. -/
theorem purity_violation_breaks_conjugate_dual :
    ¬ IsPurityBalanced unbalancedWeight ∧
      ∃ x : ((Fin 3 → (ZMod 5)ˣ) × (ZMod 5)ˣ) ⋊[torusCubic (ZMod 5)] Multiplicative (ZMod 3),
        chtConj * evenChtLift { cmSeedFive with conjAut := 1 } x * chtConj ≠
          evenChtLift { cmSeedFive with conjAut := 1 } x := by
  refine ⟨fun hbal => ?_, ?_⟩
  · have h0 := hbal (0, 0)
    dsimp [unbalancedWeight, cmConj] at h0
    omega
  · let SBad : CmSeed3 ((Fin 3 → (ZMod 5)ˣ) × (ZMod 5)ˣ) (Fin 3 → (ZMod 5)ˣ) (ZMod 5) :=
      ⟨torusCubic (ZMod 5), 1, torusChar (ZMod 5), torusSplit (ZMod 5),
       torusDiag (ZMod 5), cmWeightFive⟩
    let x₀ : (Fin 3 → (ZMod 5)ˣ) × (ZMod 5)ˣ :=
      (fun i => if i = 1 then ⟨2, 3, by decide, by decide⟩ else 1, 1)
    refine ⟨SemidirectProduct.inl x₀, fun heq => ?_⟩
    change chtConj * evenChtLift SBad (SemidirectProduct.inl x₀) * chtConj =
      evenChtLift SBad (SemidirectProduct.inl x₀) at heq
    have hmat := congrArg (fun z => z.mat.val 2 2) heq
    unfold evenChtLift at hmat
    rw [(chtConj_intertwines_even _ _).1, inducedGl3_inl_eq] at hmat
    exact absurd hmat (by decide)

/-- Closed purity-balanced CM weight `collidingWeight` (`(3, 3, -1)` and `(-5, -5, -1)`). -/
def collidingWeight : CmWeight3 :=
  ⟨2, fun p => if p.2 = 0 then (if p.1 = 0 then 3 else if p.1 = 1 then 3 else -1)
    else (if p.1 = 0 then -5 else if p.1 = 1 then -5 else -1)⟩

/-- `collidingWeight` satisfies `IsPurityBalanced` with sorted triple `(3, 3, -1)`. -/
theorem isPurityBalanced_collidingWeight :
    IsPurityBalanced collidingWeight ∧
      hodgeTriple collidingWeight = fun k => if k = 0 then 3 else if k = 1 then 3 else -1 := by
  unfold IsPurityBalanced
  exact ⟨by decide, vec3_ext (by decide) (by decide) (by decide)⟩

/-- **Obstruction 3 (Hodge-Tate weight collision failing strict regularity)**:
Equal positive CM weights at `i ≠ j` prevent `IsRegularTriple`, realized by `collidingWeight`. -/
theorem weight_collision_not_regularTriple :
    (∀ W : CmWeight3, ∀ i j : Fin 3, i ≠ j →
        W.embedWt (i, 0) = W.embedWt (j, 0) → ¬ IsRegularTriple (hodgeTriple W)) ∧
      ¬ IsRegularTriple (hodgeTriple collidingWeight) := by
  have hgen : ∀ W : CmWeight3, ∀ i j : Fin 3, i ≠ j →
      W.embedWt (i, 0) = W.embedWt (j, 0) → ¬ IsRegularTriple (hodgeTriple W) :=
    fun W _ _ hij heq hreg => hij ((regular_hodgeTriple_iff_injective W).1.mp hreg heq)
  exact ⟨hgen, hgen collidingWeight 0 1 (by decide) rfl⟩

/-- **Obstruction 4 (Characteristic-3 adequacy, trace, and unipotence failure)**: Over
`ZMod 3`, `IsThorneAdequate` is impossible, `I_3` is traceless, and `P = permMonomial cycPerm3`
is non-trivial yet unipotent (`(P - I_3)^3 = 0`). -/
theorem char_three_adequacy_trace_failure :
    (∀ (H D : Type) [Group H] [Group D] (S : CmSeed3 H D (ZMod 3)), ¬ IsThorneAdequate S) ∧
      (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)).trace = 0 ∧
      (permMonomial (ZMod 3) cycPerm3).val ≠ 1 ∧
      ((permMonomial (ZMod 3) cycPerm3).val - 1) ^ 3 = 0 := by
  refine ⟨fun _ _ _ _ _ hadeq => hadeq.2.1 (by decide), by decide,
    fun h => absurd (congrArg (fun M => M 1 0) h) (by decide), ?_⟩
  rw [pow_three]
  exact mat3_ext (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Obstruction 5 (Even transpose involution breaks `choose 3 2 = 3` Lie balance)**:
Over `ZMod 5`, `I_3ᵀ = I_3` yet `I_3 ∉ archLieSub (ZMod 5)`. -/
theorem even_transpose_not_in_archLieSub :
    (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)).transpose = 1 ∧
      (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) ∉ archLieSub (ZMod 5) :=
  ⟨Matrix.transpose_one, fun hmem => absurd (congrArg (fun M => M 0 0) hmem) (by decide)⟩

end NumberTheory.GaloisDeformation.InducedCmPoint3

end
