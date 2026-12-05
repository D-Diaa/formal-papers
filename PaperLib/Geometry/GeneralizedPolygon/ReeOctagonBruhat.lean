module

public import PaperLib.Geometry.GeneralizedPolygon.ReeOctagonWeyl

import TauCeti.Algebra.Lie.F4.ShortRoot.Basic
import TauCeti.Algebra.Lie.F4.ShortRoot.Carrier
import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.Weyl.Square
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Torus.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.ShortRootWeight.Basic

/-!
# Rank-One Bruhat Decompositions for the Ree–Tits `²F₄` Octagon

Proves non-vanishing of the Suzuki norm `a ^ 2 * θ a + a * b + θ b` for `θ (θ z) = z ^ 2` in
characteristic `2`, together with the rank-one Bruhat decompositions of `reeRootZero` and
`reeRootSeven` under `reeWeylOne` and `reeWeylTwo` over any field `K` of characteristic `2`.

## Main declarations

- `Configuration.reeSuzukiNorm_ne_zero`: non-vanishing of `a ^ 2 * θ a + a * b + θ b`.
- `Configuration.reeWeylOne_bruhat`: rank-one Bruhat decomposition of `reeRootZero` under
  `reeWeylOne`.
- `Configuration.reeWeylTwo_bruhat`: rank-one Bruhat decomposition of `reeRootSeven` under
  `reeWeylTwo`.
-/

public section

namespace Configuration

open TauCeti TauCeti.F4ShortRoot.PrimeField
open Matrix Matrix.GeneralLinearGroup

section CharTwoAndSuzukiNorm

private lemma charTwo_two_eq_zero (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    (2 : A) = 0 := by
  calc (2 : A) = algebraMap (ZMod 2) A (2 : ℕ) := (map_natCast (algebraMap (ZMod 2) A) 2).symm
    _ = 0 := by rw [show ((2 : ℕ) : ZMod 2) = 0 by decide, map_zero]

private lemma charTwo_add_self {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (x : A) :
    x + x = 0 := by rw [← two_mul, charTwo_two_eq_zero A, zero_mul]

private lemma charTwo_neg_one (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    (-1 : A) = 1 := by rw [← add_zero (-1 : A), ← charTwo_add_self (1 : A)]; ring

private lemma intCast_eq_mod_two {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (z : ℤ) :
    (z : A) = if z % 2 = 0 then 0 else 1 := by
  have hdiv : (z : A) = (2 : A) * ((z / 2 : ℤ) : A) + ((z % 2 : ℤ) : A) := by
    conv_lhs => rw [show z = 2 * (z / 2) + z % 2 by omega]
    push_cast; ring
  rw [hdiv, charTwo_two_eq_zero A, zero_mul, zero_add]
  rcases Int.emod_two_eq_zero_or_one z with h | h <;> simp [h]

private lemma eq_zero_of_sq_mul_theta_eq_zero {K : Type*} [Field K]
    (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) {a : K} (ha : a ^ 2 * θ a = 0) : a = 0 := by
  rcases mul_eq_zero.mp ha with ha2 | hta
  · rwa [sq, mul_self_eq_zero] at ha2
  · have ha2 : a ^ 2 = 0 := by rw [← hθ a, hta, map_zero]
    rwa [sq, mul_self_eq_zero] at ha2

/-- Non-vanishing of the Suzuki norm `a ^ 2 * θ a + a * b + θ b` over a field of
characteristic `2` whenever `a ≠ 0` or `b ≠ 0`, for any endomorphism `θ` satisfying
`θ (θ z) = z ^ 2`. -/
theorem reeSuzukiNorm_ne_zero {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 * θ a + a * b + θ b ≠ 0 := by
  intro hf
  have hθf : θ a ^ 2 * a ^ 2 + θ a * θ b + b ^ 2 = 0 := by
    simpa only [map_add, map_mul, map_pow, hθ, map_zero] using congrArg θ hf
  have hprod : b * (b + a * θ a) = 0 := by
    calc b * (b + a * θ a)
        = (a ^ 2 * θ a ^ 2 + a ^ 2 * θ a ^ 2) + (θ a * θ b + θ a * θ b) +
            (b ^ 2 + a * b * θ a) := by
          rw [charTwo_add_self, charTwo_add_self, zero_add, zero_add]; ring
      _ = (θ a ^ 2 * a ^ 2 + θ a * θ b + b ^ 2) + θ a * (a ^ 2 * θ a + a * b + θ b) := by ring
      _ = 0 := by rw [hθf, hf, mul_zero, add_zero]
  rcases mul_eq_zero.mp hprod with rfl | hba
  · rw [mul_zero, add_zero, map_zero, add_zero] at hf
    exact hab.elim (· (eq_zero_of_sq_mul_theta_eq_zero θ hθ hf)) (· rfl)
  · have hb : b = a * θ a := by
      rw [← zero_add (a * θ a), ← charTwo_add_self b, add_assoc, hba, add_zero]
    have ha3 : a ^ 2 * θ a = 0 := by
      have hθb : θ b = a ^ 2 * θ a := by rw [hb, map_mul, hθ]; ring
      calc a ^ 2 * θ a = a ^ 2 * θ a + (a ^ 2 * θ a + a ^ 2 * θ a) := by
            rw [charTwo_add_self, add_zero]
        _ = a ^ 2 * θ a + a * b + θ b := by rw [hθb, hb]; ring
        _ = 0 := hf
    have ha0 := eq_zero_of_sq_mul_theta_eq_zero θ hθ ha3
    exact hab.elim (· ha0) (· (by rw [hb, ha0, zero_mul]))

end CharTwoAndSuzukiNorm

section SparseCharTwoMatrices

private abbrev Mon4 := ℕ × ℕ × ℕ × ℕ

private abbrev Poly4 := List Mon4

private abbrev SRow := List (Fin 26 × Poly4)

private abbrev SMat := List SRow

private def monLt (m₁ m₂ : Mon4) : Bool :=
  if m₁.1 != m₂.1 then m₁.1 < m₂.1
  else if m₁.2.1 != m₂.2.1 then m₁.2.1 < m₂.2.1
  else if m₁.2.2.1 != m₂.2.2.1 then m₁.2.2.1 < m₂.2.2.1
  else m₁.2.2.2 < m₂.2.2.2

private def monMul (m₁ m₂ : Mon4) : Mon4 :=
  (m₁.1 + m₂.1, m₁.2.1 + m₂.2.1, m₁.2.2.1 + m₂.2.2.1, m₁.2.2.2 + m₂.2.2.2)

private def addPoly4 : Poly4 → Poly4 → Poly4
  | [], q => q
  | p, [] => p
  | m₁ :: t₁, m₂ :: t₂ =>
    if m₁ == m₂ then addPoly4 t₁ t₂
    else if monLt m₁ m₂ then m₁ :: addPoly4 t₁ (m₂ :: t₂)
    else m₂ :: addPoly4 (m₁ :: t₁) t₂
termination_by p q => p.length + q.length

private def mulMonPoly4 (m : Mon4) (p : Poly4) : Poly4 := p.map (monMul m)

private def mulPoly4Aux : Poly4 → Poly4 → Poly4
  | [], _ => []
  | m :: t, q => addPoly4 (mulMonPoly4 m q) (mulPoly4Aux t q)

private def mulPoly4 (p q : Poly4) : Poly4 :=
  if p.length ≤ q.length then mulPoly4Aux p q else mulPoly4Aux q p

private def pOne : Poly4 := [(0, 0, 0, 0)]

private def pV0 : Poly4 := [(1, 0, 0, 0)]

private def pV1 : Poly4 := [(0, 1, 0, 0)]

private def pV2 : Poly4 := [(0, 0, 1, 0)]

private def pV3 : Poly4 := [(0, 0, 0, 1)]

private def powPoly4 (p : Poly4) : ℕ → Poly4
  | 0 => pOne
  | n + 1 => mulPoly4 (powPoly4 p n) p

private def rowAdd : SRow → SRow → SRow
  | [], r₂ => r₂
  | r₁, [] => r₁
  | (j₁, p₁) :: t₁, (j₂, p₂) :: t₂ =>
    if j₁ == j₂ then
      let s := addPoly4 p₁ p₂
      if s.isEmpty then rowAdd t₁ t₂ else (j₁, s) :: rowAdd t₁ t₂
    else if j₁.val < j₂.val then (j₁, p₁) :: rowAdd t₁ ((j₂, p₂) :: t₂)
    else (j₂, p₂) :: rowAdd ((j₁, p₁) :: t₁) t₂
termination_by r₁ r₂ => r₁.length + r₂.length

private def rowScale (p : Poly4) (r : SRow) : SRow :=
  if p.isEmpty then []
  else r.filterMap fun (j, q) ↦ let pq := mulPoly4 p q; if pq.isEmpty then none else some (j, pq)

private def matRow (M : SMat) (i : Fin 26) : SRow := M.getD i.val []

private def matMul (M N : SMat) : SMat :=
  (List.finRange 26).map fun i ↦
    (matRow M i).foldl (fun acc (k, p) ↦ rowAdd acc (rowScale p (matRow N k))) []

private def smatScale (p : Poly4) (M : SMat) : SMat :=
  (List.finRange 26).map fun i ↦ rowScale p (matRow M i)

private def smatDiag (entry : Fin 26 → Poly4) : SMat :=
  (List.finRange 26).map fun i ↦ let p := entry i; if p.isEmpty then [] else [(i, p)]

private def matEq (M N : SMat) : Bool := (List.finRange 26).all fun i ↦ matRow M i == matRow N i

private lemma matRow_map_finRange (f : Fin 26 → SRow) (i : Fin 26) :
    matRow ((List.finRange 26).map f) i = f i := by simp [matRow, List.getD_eq_getElem?_getD]

private def evalMon4 {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) (m : Mon4) : A :=
  v₀ ^ m.1 * v₁ ^ m.2.1 * v₂ ^ m.2.2.1 * v₃ ^ m.2.2.2

private def evalPoly4 {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) (p : Poly4) : A :=
  (p.map (evalMon4 v₀ v₁ v₂ v₃)).sum

private lemma evalMon4_mul {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) (m₁ m₂ : Mon4) :
    evalMon4 v₀ v₁ v₂ v₃ (monMul m₁ m₂) =
      evalMon4 v₀ v₁ v₂ v₃ m₁ * evalMon4 v₀ v₁ v₂ v₃ m₂ := by
  simp only [evalMon4, monMul, pow_add]; ring

private lemma evalPoly4_add {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (p q : Poly4) :
    evalPoly4 v₀ v₁ v₂ v₃ (addPoly4 p q) =
      evalPoly4 v₀ v₁ v₂ v₃ p + evalPoly4 v₀ v₁ v₂ v₃ q := by
  fun_induction addPoly4 p q with
  | case1 _ | case2 _ => simp [evalPoly4]
  | case3 m₁ t₁ m₂ t₂ heq ih =>
    obtain rfl : m₁ = m₂ := beq_iff_eq.mp heq
    simp only [evalPoly4, List.map_cons, List.sum_cons] at ih ⊢
    have hc := charTwo_add_self (evalMon4 v₀ v₁ v₂ v₃ m₁)
    calc (addPoly4 t₁ t₂ |>.map (evalMon4 v₀ v₁ v₂ v₃)).sum
        = (t₁.map (evalMon4 v₀ v₁ v₂ v₃)).sum + (t₂.map (evalMon4 v₀ v₁ v₂ v₃)).sum := ih
      _ = _ := by rw [← zero_add ((t₁.map _).sum + _), ← hc]; ring
  | case4 _ _ _ _ _ _ ih | case5 _ _ _ _ _ _ ih =>
    simp only [evalPoly4, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

private lemma evalPoly4_mulMon {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) (m : Mon4) (p : Poly4) :
    evalPoly4 v₀ v₁ v₂ v₃ (mulMonPoly4 m p) =
      evalMon4 v₀ v₁ v₂ v₃ m * evalPoly4 v₀ v₁ v₂ v₃ p := by
  induction p with
  | nil => simp [mulMonPoly4, evalPoly4]
  | cons x xs ih =>
    simp only [mulMonPoly4, List.map_cons, evalPoly4, List.sum_cons] at ih ⊢
    rw [evalMon4_mul, ih, mul_add]

private lemma evalPoly4_mulAux {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (p q : Poly4) :
    evalPoly4 v₀ v₁ v₂ v₃ (mulPoly4Aux p q) =
      evalPoly4 v₀ v₁ v₂ v₃ p * evalPoly4 v₀ v₁ v₂ v₃ q := by
  induction p with
  | nil => simp [mulPoly4Aux, evalPoly4]
  | cons m t ih =>
    change evalPoly4 v₀ v₁ v₂ v₃ (addPoly4 (mulMonPoly4 m q) (mulPoly4Aux t q)) =
      (evalMon4 v₀ v₁ v₂ v₃ m + evalPoly4 v₀ v₁ v₂ v₃ t) * evalPoly4 v₀ v₁ v₂ v₃ q
    rw [evalPoly4_add, evalPoly4_mulMon, ih, add_mul]

private lemma evalPoly4_mul {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (p q : Poly4) :
    evalPoly4 v₀ v₁ v₂ v₃ (mulPoly4 p q) =
      evalPoly4 v₀ v₁ v₂ v₃ p * evalPoly4 v₀ v₁ v₂ v₃ q := by
  dsimp only [mulPoly4]; split_ifs
  · exact evalPoly4_mulAux v₀ v₁ v₂ v₃ p q
  · rw [evalPoly4_mulAux, mul_comm]

private lemma evalPoly4_pow {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (p : Poly4) (n : ℕ) :
    evalPoly4 v₀ v₁ v₂ v₃ (powPoly4 p n) = evalPoly4 v₀ v₁ v₂ v₃ p ^ n := by
  induction n with
  | zero => simp [powPoly4, pOne, evalPoly4, evalMon4]
  | succ k ih => rw [powPoly4, evalPoly4_mul, ih, pow_succ]

private lemma evalPoly4_pV {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) :
    evalPoly4 v₀ v₁ v₂ v₃ [] = 0 ∧ evalPoly4 v₀ v₁ v₂ v₃ pOne = 1 ∧
    evalPoly4 v₀ v₁ v₂ v₃ pV0 = v₀ ∧ evalPoly4 v₀ v₁ v₂ v₃ pV1 = v₁ ∧
    evalPoly4 v₀ v₁ v₂ v₃ pV2 = v₂ ∧ evalPoly4 v₀ v₁ v₂ v₃ pV3 = v₃ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [evalPoly4, evalMon4, pOne, pV0, pV1, pV2, pV3]

private def evalRow {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) (r : SRow) (j : Fin 26) : A :=
  (r.map fun x ↦ if x.1 = j then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum

private def evalSMat {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) (M : SMat) :
    Matrix (Fin 26) (Fin 26) A := Matrix.of fun i j ↦ evalRow v₀ v₁ v₂ v₃ (matRow M i) j

private lemma evalRow_add {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (r₁ r₂ : SRow) (j : Fin 26) :
    evalRow v₀ v₁ v₂ v₃ (rowAdd r₁ r₂) j =
      evalRow v₀ v₁ v₂ v₃ r₁ j + evalRow v₀ v₁ v₂ v₃ r₂ j := by
  fun_induction rowAdd r₁ r₂ with
  | case1 _ | case2 _ => simp [evalRow]
  | case3 j₁ p₁ t₁ j₂ p₂ t₂ heq s hs ih =>
    obtain rfl : j₁ = j₂ := beq_iff_eq.mp heq
    have hsum : evalPoly4 v₀ v₁ v₂ v₃ p₁ + evalPoly4 v₀ v₁ v₂ v₃ p₂ = 0 := by
      rw [← evalPoly4_add, show addPoly4 p₁ p₂ = [] from List.isEmpty_iff.mp hs]; rfl
    simp only [evalRow, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; split_ifs
    · calc (t₁.map fun x ↦ if x.1 = j then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum +
            (t₂.map fun x ↦ if x.1 = j then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum
          = (evalPoly4 v₀ v₁ v₂ v₃ p₁ + evalPoly4 v₀ v₁ v₂ v₃ p₂) +
              ((t₁.map _).sum + (t₂.map _).sum) := by rw [hsum, zero_add]
        _ = _ := by ring
    · ring
  | case4 j₁ p₁ t₁ j₂ p₂ t₂ heq s _ ih =>
    obtain rfl : j₁ = j₂ := beq_iff_eq.mp heq
    simp only [evalRow, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, evalPoly4_add]; split_ifs <;> ring
  | case5 _ _ _ _ _ _ _ _ ih | case6 _ _ _ _ _ _ _ _ ih =>
    simp only [evalRow, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

private lemma evalRow_scale {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (p : Poly4) (r : SRow) (j : Fin 26) :
    evalRow v₀ v₁ v₂ v₃ (rowScale p r) j =
      evalPoly4 v₀ v₁ v₂ v₃ p * evalRow v₀ v₁ v₂ v₃ r j := by
  simp only [rowScale]
  by_cases hp : p.isEmpty = true
  · simp [List.isEmpty_iff.mp hp, evalRow, evalPoly4]
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    induction r with
    | nil => simp [evalRow]
    | cons x xs ih =>
      rcases x with ⟨k, q⟩; simp only [List.filterMap_cons]
      by_cases hq : (mulPoly4 p q).isEmpty = true
      · rw [hq]; simp only [↓reduceIte]; rw [ih]
        have hmul : evalPoly4 v₀ v₁ v₂ v₃ p * evalPoly4 v₀ v₁ v₂ v₃ q = 0 := by
          rw [← evalPoly4_mul, List.isEmpty_iff.mp hq]; rfl
        change evalPoly4 v₀ v₁ v₂ v₃ p * evalRow v₀ v₁ v₂ v₃ xs j = evalPoly4 v₀ v₁ v₂ v₃ p *
          ((if k = j then evalPoly4 v₀ v₁ v₂ v₃ q else 0) + evalRow v₀ v₁ v₂ v₃ xs j)
        split_ifs <;> simp [mul_add, hmul]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        change (if k = j then evalPoly4 v₀ v₁ v₂ v₃ (mulPoly4 p q) else 0) +
            evalRow v₀ v₁ v₂ v₃ (xs.filterMap _) j = evalPoly4 v₀ v₁ v₂ v₃ p *
          ((if k = j then evalPoly4 v₀ v₁ v₂ v₃ q else 0) + evalRow v₀ v₁ v₂ v₃ xs j)
        rw [ih, evalPoly4_mul]; split_ifs <;> ring

private lemma evalRow_foldl_mul {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (N : SMat) (r acc : SRow) (j : Fin 26) :
    evalRow v₀ v₁ v₂ v₃
        (r.foldl (fun a (k, p) ↦ rowAdd a (rowScale p (matRow N k))) acc) j =
      evalRow v₀ v₁ v₂ v₃ acc j +
        (r.map fun x ↦ evalPoly4 v₀ v₁ v₂ v₃ x.2 * evalRow v₀ v₁ v₂ v₃ (matRow N x.1) j).sum := by
  induction r generalizing acc with
  | nil => simp
  | cons x _ ih =>
    rcases x with ⟨k, p⟩; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, evalRow_add, evalRow_scale]; ring

private lemma evalSMat_mul {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (M N : SMat) :
    evalSMat v₀ v₁ v₂ v₃ (matMul M N) = evalSMat v₀ v₁ v₂ v₃ M * evalSMat v₀ v₁ v₂ v₃ N := by
  ext i j; simp only [evalSMat, matMul, matRow_map_finRange, Matrix.of_apply, Matrix.mul_apply]
  rw [evalRow_foldl_mul]; simp only [evalRow, List.map_nil, List.sum_nil, zero_add]
  have hrow : ∀ r : SRow,
      ∑ k : Fin 26, ((r.map fun x ↦ if x.1 = k then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum *
          evalRow v₀ v₁ v₂ v₃ (matRow N k) j) =
        (r.map fun x ↦ evalPoly4 v₀ v₁ v₂ v₃ x.2 * evalRow v₀ v₁ v₂ v₃ (matRow N x.1) j).sum := by
    intro r; induction r with
    | nil => simp
    | cons x _ ih =>
      rcases x with ⟨k₀, p₀⟩
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
      congr 1; rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hk.symm])
        (fun hk ↦ absurd (Finset.mem_univ k₀) hk)]; simp
  exact (hrow (matRow M i)).symm

private lemma evalSMat_smatScale {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (p : Poly4) (M : SMat) :
    evalSMat v₀ v₁ v₂ v₃ (smatScale p M) = evalPoly4 v₀ v₁ v₂ v₃ p • evalSMat v₀ v₁ v₂ v₃ M := by
  ext i j; simp [evalSMat, smatScale, matRow_map_finRange, evalRow_scale]

private lemma evalSMat_smatDiag {A : Type*} [CommRing A]
    (v₀ v₁ v₂ v₃ : A) (entry : Fin 26 → Poly4) (a b : Fin 26) :
    evalSMat v₀ v₁ v₂ v₃ (smatDiag entry) a b =
      if a = b then evalPoly4 v₀ v₁ v₂ v₃ (entry a) else 0 := by
  simp only [evalSMat, smatDiag, matRow_map_finRange, Matrix.of_apply]
  by_cases hp : (entry a).isEmpty = true
  · simp [List.isEmpty_iff.mp hp, evalRow, evalPoly4]
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, evalRow, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]

private lemma evalSMat_eq_of_matEq {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A)
    {M N : SMat} (h : matEq M N = true) : evalSMat v₀ v₁ v₂ v₃ M = evalSMat v₀ v₁ v₂ v₃ N := by
  ext i j; simp [evalSMat, beq_iff_eq.mp ((List.all_eq_true.mp h) i (List.mem_finRange i))]

private def smatFromCols (entries : Fin 26 → List (Fin 26 × Poly4)) : SMat :=
  (List.finRange 26).map fun i ↦
    (List.finRange 26).foldl (fun acc j ↦ (entries j).foldl
      (fun acc' (r, p) ↦ if r == i then rowAdd acc' [(j, p)] else acc') acc) []

private def smatRaise (i : Fin 4) (p : Poly4) : SMat :=
  smatFromCols fun b ↦ let p2 := mulPoly4 p p
    [(b, pOne)] ++ (if TauCeti.F4ShortRoot.raisingCoeff i b % 2 = 0 || p.isEmpty then []
      else [(TauCeti.F4ShortRoot.raisingTarget i b, p)]) ++
      (if TauCeti.F4ShortRoot.raisingDividedSquareCoeff i b % 2 = 0 || p2.isEmpty then []
       else [(TauCeti.F4ShortRoot.raisingDividedSquareTarget i b, p2)])

private def smatLower (i : Fin 4) (p : Poly4) : SMat :=
  smatFromCols fun b ↦ let p2 := mulPoly4 p p
    [(b, pOne)] ++ (if TauCeti.F4ShortRoot.loweringCoeff i b % 2 = 0 || p.isEmpty then []
      else [(TauCeti.F4ShortRoot.loweringTarget i b, p)]) ++
      (if TauCeti.F4ShortRoot.loweringDividedSquareCoeff i b % 2 = 0 || p2.isEmpty then []
       else [(TauCeti.F4ShortRoot.loweringDividedSquareTarget i b, p2)])

private lemma list_finRange_sum_ite {A : Type*} [AddCommMonoid A] (b : Fin 26) (c : A) :
    ((List.finRange 26).map fun j : Fin 26 ↦ if j = b then c else 0).sum = c := by
  change (∑ j : Fin 26, if j = b then c else 0) = c; rw [Finset.sum_ite_eq']; simp

private lemma evalRow_smatFromCols {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (entries : Fin 26 → List (Fin 26 × Poly4)) (a b : Fin 26) :
    evalSMat v₀ v₁ v₂ v₃ (smatFromCols entries) a b =
      ((entries b).map fun x ↦ if x.1 = a then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum := by
  have hinner : ∀ (l : List (Fin 26 × Poly4)) (j : Fin 26) (acc : SRow),
      evalRow v₀ v₁ v₂ v₃
          (l.foldl (fun acc' (r, p) ↦ if r == a then rowAdd acc' [(j, p)] else acc') acc) b =
        evalRow v₀ v₁ v₂ v₃ acc b + if j = b then
          (l.map fun x ↦ if x.1 = a then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum else 0 := by
    intro l j; induction l with
    | nil => intro acc; simp
    | cons x _ ih =>
      rcases x with ⟨r, p⟩; intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases hra : r = a
      · subst hra; simp only [beq_self_eq_true, ↓reduceIte]; rw [ih, evalRow_add]
        simp only [evalRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        (by_cases hjb : j = b <;> simp [hjb]); ring
      · rw [beq_false_of_ne hra]; simp only [Bool.false_eq_true, ↓reduceIte, hra, zero_add, ih]
  have houter : ∀ (js : List (Fin 26)) (acc : SRow),
      evalRow v₀ v₁ v₂ v₃ (js.foldl (fun acc j ↦ (entries j).foldl
        (fun acc' (r, p) ↦ if r == a then rowAdd acc' [(j, p)] else acc') acc) acc) b =
        evalRow v₀ v₁ v₂ v₃ acc b + (js.map fun j ↦ if j = b then
          ((entries j).map fun x ↦ if x.1 = a then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum
          else 0).sum := by
    intro js; induction js with
    | nil => intro acc; simp
    | cons j _ ih =>
      intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih, hinner]; ring
  simp only [evalSMat, Matrix.of_apply, smatFromCols, matRow_map_finRange]
  rw [houter]; simp only [evalRow, List.map_nil, List.sum_nil, zero_add]
  have hfin : (List.finRange 26).map (fun j : Fin 26 ↦ if j = b then
        ((entries j).map fun x ↦ if x.1 = a then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum else 0) =
      (List.finRange 26).map (fun j : Fin 26 ↦ if j = b then
        ((entries b).map fun x ↦ if x.1 = a then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum else 0) :=
    List.map_congr_left fun j _ ↦ by by_cases hjb : j = b <;> simp [hjb]
  rw [hfin, list_finRange_sum_ite]

private lemma evalColTerm {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (a : Fin 26) (c : ℤ) (t : Fin 26) (q : Poly4) :
    ((if c % 2 = 0 || q.isEmpty then [] else [(t, q)]).map
        fun x ↦ if x.1 = a then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum =
      evalPoly4 v₀ v₁ v₂ v₃ q * ((if a = t then c else 0 : ℤ) : A) := by
  by_cases hc : c % 2 = 0
  · simp only [hc, decide_true, Bool.true_or, ↓reduceIte, List.map_nil, List.sum_nil]
    split_ifs <;> simp [intCast_eq_mod_two, hc]
  · by_cases hq : q.isEmpty = true
    · simp [hc, List.isEmpty_iff.mp hq, evalPoly4]
    · simp only [hc, decide_false, hq, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      by_cases hat : a = t
      · subst hat; simp [intCast_eq_mod_two, hc]
      · simp [hat, Ne.symm hat]

private lemma evalColOne {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) (a b : Fin 26) :
    ([(b, pOne)].map fun x ↦ if x.1 = a then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum =
      if a = b then 1 else 0 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pOne,
    evalPoly4, evalMon4, pow_zero, mul_one]
  by_cases hab : a = b <;> simp [hab, eq_comm]

private lemma evalSMat_smatRaise {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (i : Fin 4) (p : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatRaise i p) =
      ((rootSubgroupPoints (.inl i) A (Multiplicative.ofAdd (evalPoly4 v₀ v₁ v₂ v₃ p)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  ext a b; dsimp only [smatRaise]
  rw [evalRow_smatFromCols, coe_rootSubgroupPoints, TauCeti.F4ShortRoot.coe_rootSubgroupPoints_inl]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, toAdd_ofAdd, List.map_append, List.sum_append,
    TauCeti.F4ShortRoot.raisingMatrix_apply, TauCeti.F4ShortRoot.raisingDividedSquareMatrix_apply]
  rw [evalColOne, evalColTerm, evalColTerm, evalPoly4_mul, ← sq]

private lemma evalSMat_smatLower {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (i : Fin 4) (p : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatLower i p) =
      ((rootSubgroupPoints (.inr i) A (Multiplicative.ofAdd (evalPoly4 v₀ v₁ v₂ v₃ p)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  ext a b; dsimp only [smatLower]
  rw [evalRow_smatFromCols, coe_rootSubgroupPoints, TauCeti.F4ShortRoot.coe_rootSubgroupPoints_inr]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, toAdd_ofAdd, List.map_append, List.sum_append,
    TauCeti.F4ShortRoot.loweringMatrix_apply, TauCeti.F4ShortRoot.loweringDividedSquareMatrix_apply]
  rw [evalColOne, evalColTerm, evalColTerm, evalPoly4_mul, ← sq]

private def smatSimpleWeyl (i : Fin 4) : SMat :=
  matMul (matMul (smatRaise i pOne) (smatLower i pOne)) (smatRaise i pOne)

private lemma evalSMat_smatSimpleWeyl {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (i : Fin 4) :
    evalSMat v₀ v₁ v₂ v₃ (smatSimpleWeyl i) =
      ((simpleWeylPoint i A : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  have hone : evalPoly4 v₀ v₁ v₂ v₃ pOne = 1 := by simp [pOne, evalPoly4, evalMon4]
  rw [coe_simpleWeylPoint, TauCeti.F4ShortRoot.simpleWeylPoint_def, charTwo_neg_one A]
  simp only [Subgroup.coe_mul, Units.val_mul, ← hone, smatSimpleWeyl, evalSMat_mul,
    evalSMat_smatRaise, evalSMat_smatLower, coe_rootSubgroupPoints]

private def smatWeylOne : SMat :=
  matMul (matMul (smatSimpleWeyl 1) (smatSimpleWeyl 2))
    (matMul (smatSimpleWeyl 1) (smatSimpleWeyl 2))

private def smatWeylTwo : SMat := matMul (smatSimpleWeyl 0) (smatSimpleWeyl 3)

private def smatConst (rows : List (List (Fin 26))) : SMat :=
  rows.map fun r ↦ r.map fun j ↦ (j, pOne)

private def smatSW1 : SMat := smatConst
  [[0], [1], [3], [2], [4], [5], [8], [7], [6], [11], [10], [9], [12],
   [13], [16], [15], [14], [19], [18], [17], [20], [21], [23], [22], [24], [25]]

private def smatSW2 : SMat := smatConst
  [[0], [2], [1], [5], [6], [3], [4], [7], [10], [9], [8], [14], [12, 13],
   [13], [11], [17], [16], [15], [18], [21], [22], [19], [20], [24], [23], [25]]

private def smatW1 : SMat := smatConst
  [[0], [5], [3], [2], [10], [1], [8], [7], [6], [16], [4], [14], [12],
   [13], [11], [21], [9], [19], [18], [17], [24], [15], [23], [22], [20], [25]]

private def smatW2 : SMat := smatConst
  [[1], [0], [2], [4], [3], [9], [7], [6], [11], [5], [15], [8], [12],
   [12, 13], [17], [10], [20], [14], [19], [18], [16], [22], [21], [23], [25], [24]]

private lemma smatSW1_eq : matEq (smatSimpleWeyl 1) smatSW1 = true := by decide +kernel

private lemma smatSW2_eq : matEq (smatSimpleWeyl 2) smatSW2 = true := by decide +kernel

private lemma smatW1_eq : matEq smatWeylOne smatW1 = true := by decide +kernel

private lemma smatW2_eq : matEq smatWeylTwo smatW2 = true := by decide +kernel

private lemma evalSMat_smatSW1 {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (v₀ v₁ v₂ v₃ : A) :
    evalSMat v₀ v₁ v₂ v₃ smatSW1 =
      ((simpleWeylPoint 1 A : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  rw [← evalSMat_eq_of_matEq v₀ v₁ v₂ v₃ smatSW1_eq, evalSMat_smatSimpleWeyl]

private lemma evalSMat_smatSW2 {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (v₀ v₁ v₂ v₃ : A) :
    evalSMat v₀ v₁ v₂ v₃ smatSW2 =
      ((simpleWeylPoint 2 A : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  rw [← evalSMat_eq_of_matEq v₀ v₁ v₂ v₃ smatSW2_eq, evalSMat_smatSimpleWeyl]

private lemma evalSMat_smatW1 {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (v₀ v₁ v₂ v₃ : A) :
    evalSMat v₀ v₁ v₂ v₃ smatW1 =
      ((reeWeylOne A : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  rw [← evalSMat_eq_of_matEq v₀ v₁ v₂ v₃ smatW1_eq]
  simp only [smatWeylOne, evalSMat_mul, evalSMat_smatSimpleWeyl, reeWeylOne_def,
    weylWordPoint_cons, weylWordPoint_nil, mul_one, Subgroup.coe_mul, Units.val_mul, mul_assoc]

private lemma evalSMat_smatW2 {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (v₀ v₁ v₂ v₃ : A) :
    evalSMat v₀ v₁ v₂ v₃ smatW2 =
      ((reeWeylTwo A : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  rw [← evalSMat_eq_of_matEq v₀ v₁ v₂ v₃ smatW2_eq]
  simp only [smatWeylTwo, evalSMat_mul, evalSMat_smatSimpleWeyl, reeWeylTwo_def,
    weylWordPoint_cons, weylWordPoint_nil, mul_one, Subgroup.coe_mul, Units.val_mul]

private def smatStep (pD : Poly4) (e1 : List (Fin 26 × Fin 26)) (p1 : Poly4)
    (e2 : List (Fin 26 × Fin 26)) (p2 : Poly4) : SMat :=
  (List.finRange 26).map fun a ↦
    let r0 : SRow := if pD.isEmpty then [] else [(a, pD)]
    let r1 := if p1.isEmpty then r0 else
      e1.foldl (fun acc (x, y) ↦ if x == a then rowAdd acc [(y, p1)] else acc) r0
    if p2.isEmpty then r1 else
      e2.foldl (fun acc (x, y) ↦ if x == a then rowAdd acc [(y, p2)] else acc) r1

private lemma evalRow_edgeFold {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (e : List (Fin 26 × Fin 26)) (p : Poly4) (a b : Fin 26) (acc : SRow) :
    evalRow v₀ v₁ v₂ v₃
        (if p.isEmpty then acc else
          e.foldl (fun acc' (x, y) ↦ if x == a then rowAdd acc' [(y, p)] else acc') acc) b =
      evalRow v₀ v₁ v₂ v₃ acc b + (e.count (a, b) : A) * evalPoly4 v₀ v₁ v₂ v₃ p := by
  by_cases hp : p.isEmpty = true
  · have hp0 : evalPoly4 v₀ v₁ v₂ v₃ p = 0 := by rw [List.isEmpty_iff.mp hp]; rfl
    simp [hp, hp0]
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    induction e generalizing acc with
    | nil => simp
    | cons xy _ ih =>
      rcases xy with ⟨x, y⟩; simp only [List.foldl_cons, List.count_cons]
      by_cases hx : x = a
      · subst hx; simp only [beq_self_eq_true, ↓reduceIte]; rw [ih, evalRow_add]
        simp only [evalRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        by_cases hy : y = b
        · subst hy; simp [eq_comm]; ring
        · simp [Prod.mk.injEq, beq_iff_eq, hy]
      · simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte]
        rw [ih]; simp [Prod.mk.injEq, beq_iff_eq, hx]

private lemma evalSMat_smatStep {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (pD : Poly4) (e1 : List (Fin 26 × Fin 26)) (p1 : Poly4)
    (e2 : List (Fin 26 × Fin 26)) (p2 : Poly4) (a b : Fin 26) :
    evalSMat v₀ v₁ v₂ v₃ (smatStep pD e1 p1 e2 p2) a b =
      (if a = b then evalPoly4 v₀ v₁ v₂ v₃ pD else 0) +
        (e1.count (a, b) : A) * evalPoly4 v₀ v₁ v₂ v₃ p1 +
        (e2.count (a, b) : A) * evalPoly4 v₀ v₁ v₂ v₃ p2 := by
  simp only [evalSMat, smatStep, matRow_map_finRange, Matrix.of_apply]
  rw [evalRow_edgeFold, evalRow_edgeFold]
  have hdiag : evalRow v₀ v₁ v₂ v₃ (if pD.isEmpty then [] else [(a, pD)]) b =
      if a = b then evalPoly4 v₀ v₁ v₂ v₃ pD else 0 := by
    by_cases hp : pD.isEmpty = true
    · simp [List.isEmpty_iff.mp hp, evalRow, evalPoly4]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, evalRow, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
  rw [hdiag, add_assoc]

private def edgesR0 : List (Fin 26 × Fin 26) :=
  [(3, 4), (5, 6), (7, 9), (16, 18), (19, 20), (21, 22)]

private def edgesR1 : List (Fin 26 × Fin 26) :=
  [(2, 3), (6, 8), (9, 11), (14, 16), (17, 19), (22, 23)]

private def edgesR2 : List (Fin 26 × Fin 26) :=
  [(1, 2), (3, 5), (4, 6), (8, 10), (11, 13), (12, 14), (15, 17), (19, 21), (20, 22), (23, 24)]

private def edgesR3 : List (Fin 26 × Fin 26) :=
  [(0, 1), (5, 7), (6, 9), (8, 11), (10, 12), (13, 15), (14, 17), (16, 19), (18, 20), (24, 25)]

private def edgesR2Sq : List (Fin 26 × Fin 26) := [(11, 14)]

private def edgesR3Sq : List (Fin 26 × Fin 26) := [(10, 15)]

private lemma edges_raise_spec :
    ((List.finRange 26).all fun a ↦ (List.finRange 26).all fun b ↦
      decide (edgesR0.count (a, b) = if a = TauCeti.F4ShortRoot.raisingTarget 0 b ∧
        TauCeti.F4ShortRoot.raisingCoeff 0 b % 2 ≠ 0 then 1 else 0) &&
      decide (edgesR1.count (a, b) = if a = TauCeti.F4ShortRoot.raisingTarget 1 b ∧
        TauCeti.F4ShortRoot.raisingCoeff 1 b % 2 ≠ 0 then 1 else 0) &&
      decide (edgesR2.count (a, b) = if a = TauCeti.F4ShortRoot.raisingTarget 2 b ∧
        TauCeti.F4ShortRoot.raisingCoeff 2 b % 2 ≠ 0 then 1 else 0) &&
      decide (edgesR3.count (a, b) = if a = TauCeti.F4ShortRoot.raisingTarget 3 b ∧
        TauCeti.F4ShortRoot.raisingCoeff 3 b % 2 ≠ 0 then 1 else 0) &&
      decide (edgesR2Sq.count (a, b) = if a = TauCeti.F4ShortRoot.raisingDividedSquareTarget 2 b ∧
        TauCeti.F4ShortRoot.raisingDividedSquareCoeff 2 b % 2 ≠ 0 then 1 else 0) &&
      decide (edgesR3Sq.count (a, b) = if a = TauCeti.F4ShortRoot.raisingDividedSquareTarget 3 b ∧
        TauCeti.F4ShortRoot.raisingDividedSquareCoeff 3 b % 2 ≠ 0 then 1 else 0)) = true := by
  decide +kernel

private lemma count_eq_cast_mul {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (n : ℕ) (c : ℤ) (a tgt : Fin 26) (h : n = if a = tgt ∧ c % 2 ≠ 0 then 1 else 0) :
    (n : A) = ((if a = tgt then c else 0 : ℤ) : A) := by
  by_cases ha : a = tgt <;> by_cases hc : c % 2 = 0 <;> simp [h, ha, hc, intCast_eq_mod_two]

private lemma evalSMat_smatStep_long {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (v₀ v₁ v₂ v₃ : K) (i : Fin 4) (hi : (i : ℕ) < 2) (e : List (Fin 26 × Fin 26))
    (he : ∀ a b : Fin 26, e.count (a, b) = if a = TauCeti.F4ShortRoot.raisingTarget i b ∧
        TauCeti.F4ShortRoot.raisingCoeff i b % 2 ≠ 0 then 1 else 0)
    (pNum pDenom : Poly4) (hden : evalPoly4 v₀ v₁ v₂ v₃ pDenom ≠ 0) :
    evalSMat v₀ v₁ v₂ v₃ (smatStep pDenom e pNum [] []) = evalPoly4 v₀ v₁ v₂ v₃ pDenom •
        ((rootSubgroupPoints (.inl i) K
          (Multiplicative.ofAdd (evalPoly4 v₀ v₁ v₂ v₃ pNum / evalPoly4 v₀ v₁ v₂ v₃ pDenom)) :
            GL (Fin 26) K) : Matrix (Fin 26) (Fin 26) K) := by
  ext a b
  rw [evalSMat_smatStep, coe_rootSubgroupPoints,
    TauCeti.F4ShortRoot.coe_rootSubgroupPoints_inl_of_lt_two i hi]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.map_apply,
    smul_eq_mul, toAdd_ofAdd, TauCeti.F4ShortRoot.raisingMatrix_apply, List.count_nil,
    Nat.cast_zero, zero_mul, add_zero, count_eq_cast_mul _ _ a _ (he a b)]
  have h1 : evalPoly4 v₀ v₁ v₂ v₃ pDenom * (if a = b then (1 : K) else 0) =
      if a = b then evalPoly4 v₀ v₁ v₂ v₃ pDenom else 0 := by split_ifs <;> simp
  have h2 : evalPoly4 v₀ v₁ v₂ v₃ pDenom *
      (evalPoly4 v₀ v₁ v₂ v₃ pNum / evalPoly4 v₀ v₁ v₂ v₃ pDenom *
        ((if a = TauCeti.F4ShortRoot.raisingTarget i b then
          TauCeti.F4ShortRoot.raisingCoeff i b else 0 : ℤ) : K)) =
      ((if a = TauCeti.F4ShortRoot.raisingTarget i b then
        TauCeti.F4ShortRoot.raisingCoeff i b else 0 : ℤ) : K) * evalPoly4 v₀ v₁ v₂ v₃ pNum := by
    rw [← mul_assoc, mul_div_cancel₀ _ hden, mul_comm]
  rw [mul_add, h1, h2]

private lemma evalSMat_smatStep_short {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (v₀ v₁ v₂ v₃ : K) (i : Fin 4) (e1 e2 : List (Fin 26 × Fin 26))
    (he1 : ∀ a b : Fin 26, e1.count (a, b) = if a = TauCeti.F4ShortRoot.raisingTarget i b ∧
        TauCeti.F4ShortRoot.raisingCoeff i b % 2 ≠ 0 then 1 else 0)
    (he2 : ∀ a b : Fin 26, e2.count (a, b) =
      if a = TauCeti.F4ShortRoot.raisingDividedSquareTarget i b ∧
        TauCeti.F4ShortRoot.raisingDividedSquareCoeff i b % 2 ≠ 0 then 1 else 0)
    (pNum pDenom : Poly4) (hden : evalPoly4 v₀ v₁ v₂ v₃ pDenom ≠ 0) :
    evalSMat v₀ v₁ v₂ v₃
        (smatStep (mulPoly4 pDenom pDenom) e1 (mulPoly4 pNum pDenom) e2 (mulPoly4 pNum pNum)) =
      evalPoly4 v₀ v₁ v₂ v₃ pDenom ^ 2 • ((rootSubgroupPoints (.inl i) K
          (Multiplicative.ofAdd (evalPoly4 v₀ v₁ v₂ v₃ pNum / evalPoly4 v₀ v₁ v₂ v₃ pDenom)) :
            GL (Fin 26) K) : Matrix (Fin 26) (Fin 26) K) := by
  ext a b
  rw [evalSMat_smatStep, coe_rootSubgroupPoints, TauCeti.F4ShortRoot.coe_rootSubgroupPoints_inl]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.map_apply,
    smul_eq_mul, toAdd_ofAdd, TauCeti.F4ShortRoot.raisingMatrix_apply,
    TauCeti.F4ShortRoot.raisingDividedSquareMatrix_apply]
  rw [evalPoly4_mul, evalPoly4_mul, evalPoly4_mul, ← sq, ← sq,
    count_eq_cast_mul _ _ a _ (he1 a b), count_eq_cast_mul _ _ a _ (he2 a b)]
  have h1 : evalPoly4 v₀ v₁ v₂ v₃ pDenom ^ 2 * (if a = b then (1 : K) else 0) =
      if a = b then evalPoly4 v₀ v₁ v₂ v₃ pDenom ^ 2 else 0 := by split_ifs <;> simp
  have h2 : evalPoly4 v₀ v₁ v₂ v₃ pDenom ^ 2 *
      (evalPoly4 v₀ v₁ v₂ v₃ pNum / evalPoly4 v₀ v₁ v₂ v₃ pDenom) =
      evalPoly4 v₀ v₁ v₂ v₃ pNum * evalPoly4 v₀ v₁ v₂ v₃ pDenom := by
    rw [sq, mul_assoc, mul_div_cancel₀ _ hden, mul_comm]
  have h3 : evalPoly4 v₀ v₁ v₂ v₃ pDenom ^ 2 *
      (evalPoly4 v₀ v₁ v₂ v₃ pNum / evalPoly4 v₀ v₁ v₂ v₃ pDenom) ^ 2 =
      evalPoly4 v₀ v₁ v₂ v₃ pNum ^ 2 := by rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hden)]
  rw [mul_add, mul_add, h1, ← mul_assoc _ (_ / _), h2, ← mul_assoc _ ((_ / _) ^ 2), h3]; ring

private lemma points_ext_mat {A : Type*} [CommRing A] [Algebra (ZMod 2) A] {g₁ g₂ : points A}
    (h : ((g₁ : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) =
      ((g₂ : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A)) : g₁ = g₂ := Subtype.ext (Units.ext h)

private lemma smul_matrix_cancel {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    {M N : Matrix (Fin 26) (Fin 26) K} (h : c • M = c • N) : M = N := by
  rw [← inv_smul_smul₀ hc M, h, inv_smul_smul₀ hc N]

end SparseCharTwoMatrices

section TorusAndScaledRootHelpers

private lemma f4ShortRootWeight_bounds :
    (∀ a : Fin 26, 0 ≤ 2 - TauCeti.DynkinType.f4ShortRootWeight a 2) ∧
    (∀ a : Fin 26, 0 ≤ 1 - TauCeti.DynkinType.f4ShortRootWeight a 1) ∧
    (∀ a : Fin 26, 0 ≤ 2 - TauCeti.DynkinType.f4ShortRootWeight a 3) ∧
    (∀ a : Fin 26, 0 ≤ 1 - TauCeti.DynkinType.f4ShortRootWeight a 0) := by
  decide +kernel

private lemma reeTorus_entry {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (u v tu tv : Kˣ) (a b : Fin 26) :
    ((reeTorus K u v tu tv : GL (Fin 26) K) : Matrix (Fin 26) (Fin 26) K) a b =
      if a = b then (tu : K) ^ TauCeti.DynkinType.f4ShortRootWeight a 0 *
        (tv : K) ^ TauCeti.DynkinType.f4ShortRootWeight a 1 *
        (v : K) ^ TauCeti.DynkinType.f4ShortRootWeight a 2 *
        (u : K) ^ TauCeti.DynkinType.f4ShortRootWeight a 3 else 0 := by
  rw [reeTorus_def, coe_weightTorusPoints, TauCeti.F4ShortRoot.coe_weightTorusPoints,
    TauCeti.UniversalEnvelopingAlgebra.kostantTorusMatrix_apply, TauCeti.diagGL_apply]
  split_ifs with hab
  · subst hab; simp only [TauCeti.torusCharacter_def, Fin.prod_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Units.val_mul, Units.val_zpow_eq_zpow_val]
  · rfl

private lemma unit_inv_zpow_coe {K : Type*} [Field K] {x : K} (hx : x ≠ 0) (z : ℤ) :
    (((Units.mk0 x hx)⁻¹ : Kˣ) : K) ^ z = x ^ (-z) := by
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, _root_.inv_zpow']

private lemma zpow_sub_toNat {K : Type*} [Field K] {x : K} (hx : x ≠ 0) (k : ℕ) (kz w : ℤ)
    (hk : (k : ℤ) = kz) (hw : 0 ≤ kz - w) : x ^ k * x ^ (-w) = x ^ (kz - w).toNat := by
  subst hk; rw [← zpow_natCast x k, ← zpow_add₀ hx, ← zpow_natCast x ((k : ℤ) - w).toNat,
    Int.toNat_of_nonneg hw, sub_eq_add_neg]

private lemma edges_raise_all (a b : Fin 26) :
    (edgesR0.count (a, b) = if a = TauCeti.F4ShortRoot.raisingTarget 0 b ∧
        TauCeti.F4ShortRoot.raisingCoeff 0 b % 2 ≠ 0 then 1 else 0) ∧
    (edgesR1.count (a, b) = if a = TauCeti.F4ShortRoot.raisingTarget 1 b ∧
        TauCeti.F4ShortRoot.raisingCoeff 1 b % 2 ≠ 0 then 1 else 0) ∧
    (edgesR2.count (a, b) = if a = TauCeti.F4ShortRoot.raisingTarget 2 b ∧
        TauCeti.F4ShortRoot.raisingCoeff 2 b % 2 ≠ 0 then 1 else 0) ∧
    (edgesR3.count (a, b) = if a = TauCeti.F4ShortRoot.raisingTarget 3 b ∧
        TauCeti.F4ShortRoot.raisingCoeff 3 b % 2 ≠ 0 then 1 else 0) ∧
    (edgesR2Sq.count (a, b) = if a = TauCeti.F4ShortRoot.raisingDividedSquareTarget 2 b ∧
        TauCeti.F4ShortRoot.raisingDividedSquareCoeff 2 b % 2 ≠ 0 then 1 else 0) ∧
    (edgesR3Sq.count (a, b) = if a = TauCeti.F4ShortRoot.raisingDividedSquareTarget 3 b ∧
        TauCeti.F4ShortRoot.raisingDividedSquareCoeff 3 b % 2 ≠ 0 then 1 else 0) := by
  have h := (List.all_eq_true.mp ((List.all_eq_true.mp edges_raise_spec) a
    (List.mem_finRange a))) b (List.mem_finRange b)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private def smatRaise2 (pNum pDenom : Poly4) : SMat :=
  smatStep (mulPoly4 pDenom pDenom) edgesR2 (mulPoly4 pNum pDenom) edgesR2Sq (mulPoly4 pNum pNum)

private def smatRaise3 (pNum pDenom : Poly4) : SMat :=
  smatStep (mulPoly4 pDenom pDenom) edgesR3 (mulPoly4 pNum pDenom) edgesR3Sq (mulPoly4 pNum pNum)

private def smatRootZeroScaled (pa da pta dta pab dab ptb dtb : Poly4) : SMat :=
  matMul (matMul (matMul (smatRaise2 pa da) (smatStep dta edgesR1 pta [] []))
    (matMul (matMul smatSW1 (smatRaise2 pab dab)) smatSW1))
    (matMul (matMul smatSW2 (smatStep dtb edgesR1 ptb [] [])) smatSW2)

private lemma evalSMat_smatRootZeroScaled {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (v₀ v₁ v₂ v₃ : K) (pa da pta dta pab dab ptb dtb : Poly4)
    (hda : evalPoly4 v₀ v₁ v₂ v₃ da ≠ 0) (hdta : evalPoly4 v₀ v₁ v₂ v₃ dta ≠ 0)
    (hdab : evalPoly4 v₀ v₁ v₂ v₃ dab ≠ 0) (hdtb : evalPoly4 v₀ v₁ v₂ v₃ dtb ≠ 0) {y : K}
    (hab : evalPoly4 v₀ v₁ v₂ v₃ pa / evalPoly4 v₀ v₁ v₂ v₃ da *
      (evalPoly4 v₀ v₁ v₂ v₃ pta / evalPoly4 v₀ v₁ v₂ v₃ dta) + y =
      evalPoly4 v₀ v₁ v₂ v₃ pab / evalPoly4 v₀ v₁ v₂ v₃ dab) :
    evalSMat v₀ v₁ v₂ v₃ (smatRootZeroScaled pa da pta dta pab dab ptb dtb) =
      (evalPoly4 v₀ v₁ v₂ v₃ da ^ 2 * evalPoly4 v₀ v₁ v₂ v₃ dta *
          evalPoly4 v₀ v₁ v₂ v₃ dab ^ 2 * evalPoly4 v₀ v₁ v₂ v₃ dtb) •
        ((reeRootZero K (evalPoly4 v₀ v₁ v₂ v₃ pa / evalPoly4 v₀ v₁ v₂ v₃ da) y
            (evalPoly4 v₀ v₁ v₂ v₃ pta / evalPoly4 v₀ v₁ v₂ v₃ dta)
            (evalPoly4 v₀ v₁ v₂ v₃ ptb / evalPoly4 v₀ v₁ v₂ v₃ dtb) : GL (Fin 26) K) :
          Matrix (Fin 26) (Fin 26) K) := by
  dsimp only [smatRootZeroScaled, smatRaise2]
  rw [evalSMat_mul, evalSMat_mul, evalSMat_mul, evalSMat_mul, evalSMat_mul, evalSMat_mul,
    evalSMat_mul, evalSMat_smatStep_short v₀ v₁ v₂ v₃ 2 edgesR2 edgesR2Sq
      (fun a b ↦ (edges_raise_all a b).2.2.1) (fun a b ↦ (edges_raise_all a b).2.2.2.2.1) pa da
      hda,
    evalSMat_smatStep_long v₀ v₁ v₂ v₃ 1 (by decide) edgesR1
      (fun a b ↦ (edges_raise_all a b).2.1) pta dta hdta,
    evalSMat_smatStep_short v₀ v₁ v₂ v₃ 2 edgesR2 edgesR2Sq
      (fun a b ↦ (edges_raise_all a b).2.2.1) (fun a b ↦ (edges_raise_all a b).2.2.2.2.1) pab
      dab hdab,
    evalSMat_smatStep_long v₀ v₁ v₂ v₃ 1 (by decide) edgesR1
      (fun a b ↦ (edges_raise_all a b).2.1) ptb dtb hdtb,
    evalSMat_smatSW1, evalSMat_smatSW2, reeRootZero_def]
  simp only [Subgroup.coe_mul, Units.val_mul, weylRootSubgroupPoints_cons,
    weylRootSubgroupPoints_nil, simpleWeylPoint_inv, hab, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]; congr 1; ring

private def smatR7Scaled (pNumT pDenT pNumTt pDenTt : Poly4) : SMat :=
  matMul (smatStep pDenTt edgesR0 pNumTt [] []) (smatRaise3 pNumT pDenT)

private lemma evalSMat_smatR7Scaled {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (v₀ v₁ v₂ v₃ : K) (pNumT pDenT pNumTt pDenTt : Poly4)
    (hdT : evalPoly4 v₀ v₁ v₂ v₃ pDenT ≠ 0) (hdTt : evalPoly4 v₀ v₁ v₂ v₃ pDenTt ≠ 0) :
    evalSMat v₀ v₁ v₂ v₃ (smatR7Scaled pNumT pDenT pNumTt pDenTt) =
      (evalPoly4 v₀ v₁ v₂ v₃ pDenT ^ 2 * evalPoly4 v₀ v₁ v₂ v₃ pDenTt) •
        ((reeRootSeven K (evalPoly4 v₀ v₁ v₂ v₃ pNumT / evalPoly4 v₀ v₁ v₂ v₃ pDenT)
            (evalPoly4 v₀ v₁ v₂ v₃ pNumTt / evalPoly4 v₀ v₁ v₂ v₃ pDenTt) : GL (Fin 26) K) :
          Matrix (Fin 26) (Fin 26) K) := by
  rw [smatR7Scaled, smatRaise3, evalSMat_mul,
    evalSMat_smatStep_long v₀ v₁ v₂ v₃ 0 (by decide) edgesR0 (fun a b ↦ (edges_raise_all a b).1)
      pNumTt pDenTt hdTt,
    evalSMat_smatStep_short v₀ v₁ v₂ v₃ 3 edgesR3 edgesR3Sq
      (fun a b ↦ (edges_raise_all a b).2.2.2.1) (fun a b ↦ (edges_raise_all a b).2.2.2.2.2)
      pNumT pDenT hdT,
    reeRootSeven_def, Subgroup.coe_mul, Units.val_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

end TorusAndScaledRootHelpers

section BruhatDecompositions

private def pF : Poly4 :=
  addPoly4 (addPoly4 (mulPoly4 (mulPoly4 pV0 pV0) pV2) (mulPoly4 pV0 pV1)) pV3

private def pTf : Poly4 :=
  addPoly4 (addPoly4 (mulPoly4 (mulPoly4 pV0 pV0) (mulPoly4 pV2 pV2)) (mulPoly4 pV2 pV3))
    (mulPoly4 pV1 pV1)

private def pF2 : Poly4 := mulPoly4 pF pF

private def pNum1 : Poly4 := addPoly4 (mulPoly4 pV0 pV2) pV1

private def pNum2 : Poly4 := addPoly4 (mulPoly4 (mulPoly4 pV0 pV0) pV2) pV3

private def smatTorusOne : SMat :=
  smatDiag fun a ↦ mulPoly4 (powPoly4 pF (2 - TauCeti.DynkinType.f4ShortRootWeight a 2).toNat)
    (powPoly4 pTf (1 - TauCeti.DynkinType.f4ShortRootWeight a 1).toNat)

private def smatR0 : SMat :=
  smatRootZeroScaled pV0 pOne pV2 pOne (addPoly4 (mulPoly4 pV0 pV2) pV1) pOne pV3 pOne

private def smatR02Inv : SMat := smatRootZeroScaled pV1 pF pV3 pTf pV0 pF pNum2 pF2

private def smatR01 : SMat := smatRootZeroScaled pNum1 pF pNum2 pTf pV0 pF pV3 pF2

private def smatBruhatOneLHS : SMat :=
  matMul (smatScale (mulPoly4 pF2 pTf) (matMul (matMul smatW1 smatR0) smatW1)) smatR02Inv

private def smatBruhatOneRHS : SMat := matMul (matMul smatR01 smatTorusOne) smatW1

private lemma smatBruhatOne_check : matEq smatBruhatOneLHS smatBruhatOneRHS = true := by
  decide +kernel

/-- Rank-one Bruhat decomposition for `reeRootZero` under `reeWeylOne` over any field of
characteristic `2`. -/
theorem reeWeylOne_bruhat {K : Type*} [Field K] [Algebra (ZMod 2) K] {a b ta tb : K}
    (hf : a ^ 2 * ta + a * b + tb ≠ 0) (htf : a ^ 2 * ta ^ 2 + ta * tb + b ^ 2 ≠ 0) :
    let f := a ^ 2 * ta + a * b + tb
    let tf := a ^ 2 * ta ^ 2 + ta * tb + b ^ 2
    reeWeylOne K * reeRootZero K a b ta tb * reeWeylOne K =
      reeRootZero K ((a * ta + b) / f) (b / tf) ((a ^ 2 * ta + tb) / tf) (tb / f ^ 2) *
        reeTorus K 1 (Units.mk0 f hf)⁻¹ 1 (Units.mk0 tf htf)⁻¹ *
        reeWeylOne K * reeRootZero K (b / f) (a / f) (tb / tf) (ta / tf) := by
  intro f tf; rw [← mul_inv_eq_iff_eq_mul, reeRootZero_inv]; apply points_ext_mat
  have hf0 : f ≠ 0 := hf
  have htf0 : tf ≠ 0 := htf
  have hf2 : f ^ 2 ≠ 0 := pow_ne_zero 2 hf0
  apply smul_matrix_cancel (mul_ne_zero (pow_ne_zero 8 hf0) (pow_ne_zero 2 htf0))
  have htwo : (2 : K) = 0 := charTwo_two_eq_zero K
  have harg1 : ((a * ta + b) / f) * ((a ^ 2 * ta + tb) / tf) + b / tf = a / f := by
    have hnum : (a * ta + b) * (a ^ 2 * ta + tb) + b * f = a * tf := by
      have hs : (a * ta + b) * (a ^ 2 * ta + tb) + b * f - a * tf =
          (2 : K) * (a ^ 2 * ta * b + b * tb) := by dsimp [f, tf]; ring
      rwa [htwo, zero_mul, sub_eq_zero] at hs
    apply mul_right_cancel₀ (mul_ne_zero hf0 htf0)
    calc (((a * ta + b) / f) * ((a ^ 2 * ta + tb) / tf) + b / tf) * (f * tf)
        = ((a * ta + b) / f * f) * ((a ^ 2 * ta + tb) / tf * tf) + (b / tf * tf) * f := by ring
      _ = a * tf := by simp only [div_mul_cancel₀ _ hf0, div_mul_cancel₀ _ htf0]; rw [hnum]
      _ = (a / f) * (f * tf) := by rw [← mul_assoc, div_mul_cancel₀ _ hf0]
  have harg2 : (b / f) * (tb / tf) + (a / f + (b / f) * (tb / tf)) = a / f := by
    have hs : (b / f) * (tb / tf) + (a / f + (b / f) * (tb / tf)) - a / f =
        (2 : K) * (b / f * (tb / tf)) := by ring
    rwa [htwo, zero_mul, sub_eq_zero] at hs
  have harg3 : ta / tf + (tb / tf) * (b / f) ^ 2 = (a ^ 2 * ta + tb) / f ^ 2 := by
    have hnum : ta * f ^ 2 + tb * b ^ 2 = (a ^ 2 * ta + tb) * tf := by
      have hs : ta * f ^ 2 + tb * b ^ 2 - (a ^ 2 * ta + tb) * tf =
          (2 : K) * (a ^ 3 * ta ^ 2 * b + a * ta * b * tb) := by dsimp [f, tf]; ring
      rwa [htwo, zero_mul, sub_eq_zero] at hs
    apply mul_right_cancel₀ (mul_ne_zero hf2 htf0)
    calc (ta / tf + (tb / tf) * (b / f) ^ 2) * (f ^ 2 * tf)
        = (ta / tf * tf) * f ^ 2 + (tb / tf * tf) * ((b / f) ^ 2 * f ^ 2) := by ring
      _ = (a ^ 2 * ta + tb) * tf := by
          simp only [div_mul_cancel₀ _ htf0, ← mul_pow, div_mul_cancel₀ _ hf0]; rw [hnum]
      _ = ((a ^ 2 * ta + tb) / f ^ 2) * (f ^ 2 * tf) := by rw [← mul_assoc, div_mul_cancel₀ _ hf2]
  have ⟨_, hone, hv0, hv1, hv2, hv3⟩ := evalPoly4_pV a b ta tb
  have hpF : evalPoly4 a b ta tb pF = f := by
    simp [pF, evalPoly4_add, evalPoly4_mul, hv0, hv1, hv2, hv3, f, sq]
  have hpTf : evalPoly4 a b ta tb pTf = tf := by
    simp [pTf, evalPoly4_add, evalPoly4_mul, hv0, hv1, hv2, hv3, tf, sq]
  have hpF2 : evalPoly4 a b ta tb pF2 = f ^ 2 := by simp [pF2, evalPoly4_mul, hpF, sq]
  have hpNum1 : evalPoly4 a b ta tb pNum1 = a * ta + b := by
    simp [pNum1, evalPoly4_add, evalPoly4_mul, hv0, hv1, hv2]
  have hpNum2 : evalPoly4 a b ta tb pNum2 = a ^ 2 * ta + tb := by
    simp [pNum2, evalPoly4_add, evalPoly4_mul, hv0, hv2, hv3, sq]
  have hr0 : evalSMat a b ta tb smatR0 =
      ((reeRootZero K a b ta tb : GL (Fin 26) K) : Matrix (Fin 26) (Fin 26) K) := by
    simpa [smatR0, hone, hv0, hv2, hv3] using evalSMat_smatRootZeroScaled a b ta tb pV0 pOne pV2
      pOne (addPoly4 (mulPoly4 pV0 pV2) pV1) pOne pV3 pOne (hone ▸ one_ne_zero)
      (hone ▸ one_ne_zero) (hone ▸ one_ne_zero) (hone ▸ one_ne_zero) (y := b)
      (by simp [evalPoly4_add, evalPoly4_mul, hv0, hv1, hv2, hone])
  have hr02 : evalSMat a b ta tb smatR02Inv =
      (f ^ 6 * tf) • ((reeRootZero K (b / f) (a / f + b / f * (tb / tf)) (tb / tf)
        (ta / tf + tb / tf * (b / f) ^ 2) : GL (Fin 26) K) : Matrix (Fin 26) (Fin 26) K) := by
    have hs := evalSMat_smatRootZeroScaled a b ta tb pV1 pF pV3 pTf pV0 pF pNum2 pF2
      (hpF ▸ hf0) (hpTf ▸ htf0) (hpF ▸ hf0) (hpF2 ▸ hf2) (y := a / f + b / f * (tb / tf))
      (by rw [hv1, hpF, hv3, hpTf, hv0]; exact harg2)
    rw [hv1, hpF, hv3, hpTf, hpNum2, hpF2, ← harg3] at hs
    rw [smatR02Inv, show f ^ 6 * tf = f ^ 2 * tf * f ^ 2 * f ^ 2 by ring]; exact hs
  have hr01 : evalSMat a b ta tb smatR01 =
      (f ^ 6 * tf) • ((reeRootZero K ((a * ta + b) / f) (b / tf) ((a ^ 2 * ta + tb) / tf)
        (tb / f ^ 2) : GL (Fin 26) K) : Matrix (Fin 26) (Fin 26) K) := by
    have hs := evalSMat_smatRootZeroScaled a b ta tb pNum1 pF pNum2 pTf pV0 pF pV3 pF2
      (hpF ▸ hf0) (hpTf ▸ htf0) (hpF ▸ hf0) (hpF2 ▸ hf2) (y := b / tf)
      (by rw [hpNum1, hpF, hpNum2, hpTf, hv0]; exact harg1)
    rw [hpNum1, hpF, hpNum2, hpTf, hv3, hpF2] at hs
    rw [smatR01, show f ^ 6 * tf = f ^ 2 * tf * f ^ 2 * f ^ 2 by ring]; exact hs
  have hevTorus : evalSMat a b ta tb smatTorusOne = (f ^ 2 * tf) •
      ((reeTorus K 1 (Units.mk0 f hf)⁻¹ 1 (Units.mk0 tf htf)⁻¹ : GL (Fin 26) K) :
        Matrix (Fin 26) (Fin 26) K) := by
    ext i j; rw [smatTorusOne, evalSMat_smatDiag, Matrix.smul_apply, reeTorus_entry, smul_eq_mul]
    split_ifs with hij
    · subst hij; rw [evalPoly4_mul, evalPoly4_pow, evalPoly4_pow, hpF, hpTf]
      simp only [Units.val_one, _root_.one_zpow, one_mul, mul_one,
        unit_inv_zpow_coe hf0, unit_inv_zpow_coe htf0]
      rw [← zpow_sub_toNat hf0 2 2 _ rfl (f4ShortRootWeight_bounds.1 i),
        ← zpow_sub_toNat htf0 1 1 _ rfl (f4ShortRootWeight_bounds.2.1 i), pow_one]; ring
    · simp
  have hevLHS : evalSMat a b ta tb smatBruhatOneLHS = (f ^ 8 * tf ^ 2) •
      ((((reeWeylOne K * reeRootZero K a b ta tb * reeWeylOne K *
          reeRootZero K (b / f) (a / f + b / f * (tb / tf)) (tb / tf)
            (ta / tf + tb / tf * (b / f) ^ 2) : points K) : GL (Fin 26) K) :
        Matrix (Fin 26) (Fin 26) K)) := by
    rw [smatBruhatOneLHS, evalSMat_mul, evalSMat_smatScale, evalSMat_mul, evalSMat_mul,
      evalSMat_smatW1, hr0, evalPoly4_mul, hpF2, hpTf, hr02]
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  have hevRHS : evalSMat a b ta tb smatBruhatOneRHS = (f ^ 8 * tf ^ 2) •
      ((((reeRootZero K ((a * ta + b) / f) (b / tf) ((a ^ 2 * ta + tb) / tf) (tb / f ^ 2) *
          reeTorus K 1 (Units.mk0 f hf)⁻¹ 1 (Units.mk0 tf htf)⁻¹ *
          reeWeylOne K : points K) : GL (Fin 26) K) : Matrix (Fin 26) (Fin 26) K)) := by
    rw [smatBruhatOneRHS, evalSMat_mul, evalSMat_mul, evalSMat_smatW1, hr01, hevTorus]
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  have hmat := evalSMat_eq_of_matEq a b ta tb smatBruhatOne_check
  rwa [hevLHS, hevRHS] at hmat

private def smatTorusTwo : SMat :=
  smatDiag fun a ↦ mulPoly4 (powPoly4 pV0 (2 - TauCeti.DynkinType.f4ShortRootWeight a 3).toNat)
    (powPoly4 pV1 (1 - TauCeti.DynkinType.f4ShortRootWeight a 0).toNat)

private def smatBruhatTwoLHS : SMat :=
  matMul (smatScale (mulPoly4 (mulPoly4 pV0 pV0) pV1)
    (matMul (matMul smatW2 (smatR7Scaled pV0 pOne pV1 pOne)) smatW2))
    (smatR7Scaled pOne pV0 pOne pV1)

private def smatBruhatTwoRHS : SMat :=
  matMul (matMul (smatR7Scaled pOne pV0 pOne pV1) smatTorusTwo) smatW2

private lemma smatBruhatTwo_check : matEq smatBruhatTwoLHS smatBruhatTwoRHS = true := by
  decide +kernel

/-- Rank-one Bruhat decomposition for `reeRootSeven` under `reeWeylTwo` over any field of
characteristic `2`. -/
theorem reeWeylTwo_bruhat {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {t tt : K} (ht : t ≠ 0) (htt : tt ≠ 0) :
    reeWeylTwo K * reeRootSeven K t tt * reeWeylTwo K =
      reeRootSeven K t⁻¹ tt⁻¹ * reeTorus K (Units.mk0 t ht)⁻¹ 1 (Units.mk0 tt htt)⁻¹ 1 *
        reeWeylTwo K * reeRootSeven K t⁻¹ tt⁻¹ := by
  rw [← mul_inv_eq_iff_eq_mul, reeRootSeven_inv]; apply points_ext_mat
  apply smul_matrix_cancel (mul_ne_zero (pow_ne_zero 4 ht) (pow_ne_zero 2 htt))
  have ⟨_, hone, hv0, hv1, _, _⟩ := evalPoly4_pV t tt (0 : K) 0
  have hevR7Pos : evalSMat t tt 0 0 (smatR7Scaled pV0 pOne pV1 pOne) =
      ((reeRootSeven K t tt : GL (Fin 26) K) : Matrix (Fin 26) (Fin 26) K) := by
    simpa [hone, hv0, hv1] using evalSMat_smatR7Scaled t tt 0 0 pV0 pOne pV1 pOne
      (hone ▸ one_ne_zero) (hone ▸ one_ne_zero)
  have hevR7Inv : evalSMat t tt 0 0 (smatR7Scaled pOne pV0 pOne pV1) =
      (t ^ 2 * tt) • ((reeRootSeven K t⁻¹ tt⁻¹ : GL (Fin 26) K) : Matrix (Fin 26) (Fin 26) K) := by
    simpa [hone, hv0, hv1, one_div] using evalSMat_smatR7Scaled t tt 0 0 pOne pV0 pOne pV1
      (by rw [hv0]; exact ht) (by rw [hv1]; exact htt)
  have hevTorus : evalSMat t tt 0 0 smatTorusTwo = (t ^ 2 * tt) •
      ((reeTorus K (Units.mk0 t ht)⁻¹ 1 (Units.mk0 tt htt)⁻¹ 1 : GL (Fin 26) K) :
        Matrix (Fin 26) (Fin 26) K) := by
    ext i j; rw [smatTorusTwo, evalSMat_smatDiag, Matrix.smul_apply, reeTorus_entry, smul_eq_mul]
    split_ifs with hij
    · subst hij; rw [evalPoly4_mul, evalPoly4_pow, evalPoly4_pow, hv0, hv1]
      simp only [Units.val_one, _root_.one_zpow, mul_one,
        unit_inv_zpow_coe ht, unit_inv_zpow_coe htt]
      rw [← zpow_sub_toNat ht 2 2 _ rfl (f4ShortRootWeight_bounds.2.2.1 i),
        ← zpow_sub_toNat htt 1 1 _ rfl (f4ShortRootWeight_bounds.2.2.2 i), pow_one]; ring
    · simp
  have hevLHS : evalSMat t tt 0 0 smatBruhatTwoLHS = (t ^ 4 * tt ^ 2) •
      ((((reeWeylTwo K * reeRootSeven K t tt * reeWeylTwo K * reeRootSeven K t⁻¹ tt⁻¹ :
          points K) : GL (Fin 26) K) : Matrix (Fin 26) (Fin 26) K)) := by
    rw [smatBruhatTwoLHS, evalSMat_mul, evalSMat_smatScale, evalSMat_mul, evalSMat_mul,
      evalSMat_smatW2, hevR7Pos, evalPoly4_mul, evalPoly4_mul, hv0, hv1, hevR7Inv]
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  have hevRHS : evalSMat t tt 0 0 smatBruhatTwoRHS = (t ^ 4 * tt ^ 2) •
      ((((reeRootSeven K t⁻¹ tt⁻¹ *
          reeTorus K (Units.mk0 t ht)⁻¹ 1 (Units.mk0 tt htt)⁻¹ 1 * reeWeylTwo K :
          points K) : GL (Fin 26) K) : Matrix (Fin 26) (Fin 26) K)) := by
    rw [smatBruhatTwoRHS, evalSMat_mul, evalSMat_mul, evalSMat_smatW2, hevR7Inv, hevTorus]
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  have hmat := evalSMat_eq_of_matEq t tt 0 0 smatBruhatTwo_check
  rwa [hevLHS, hevRHS] at hmat

end BruhatDecompositions

end Configuration
end
