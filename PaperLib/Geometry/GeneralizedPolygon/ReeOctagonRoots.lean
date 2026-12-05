module

public import PaperLib.Geometry.GeneralizedPolygon.ReeOctagonWeyl

import TauCeti.Algebra.Lie.F4.ShortRoot.Basic
import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.Weyl.Square

/-!
# Ree–Tits `²F₄` Root Upper-Triangularity, Self-Conjugation, and Chevalley Commutators

Establishes upper-triangularity for the six intermediate positive Ree root maps `reeRootOne`
through `reeRootSix`, the two middle-root self-conjugation identities `n₁ R₄ n₁ = R₄` and
`n₂ R₃ n₂ = R₃`, and all 29 Chevalley commutator relations (15 trivial commutations and 14
nontrivial commutator formulas) between `R₀` and `R₁..R₇` and between `R₁..R₆` and `R₇`, over any
commutative `ZMod 2`-algebra `A` with Frobenius square-root endomorphism `θ : A →+* A` satisfying
`∀ z, θ (θ z) = z ^ 2`.

All matrix identities are proved under standard Lean axioms by exact `26 × 26` sparse polynomial
matrix multiplication over `𝔽₂` evaluated on the `F₄` short-root Chevalley generators.

## Main declarations

- `Configuration.isUpperTriangular_reeRootOne`, `Configuration.isUpperTriangular_reeRootTwo`,
  `Configuration.isUpperTriangular_reeRootThree`, `Configuration.isUpperTriangular_reeRootFour`,
  `Configuration.isUpperTriangular_reeRootFive`, `Configuration.isUpperTriangular_reeRootSix`:
  upper-triangularity of all six intermediate positive Ree root maps.
- `Configuration.reeWeylOne_conj_reeRootFour`, `Configuration.reeWeylTwo_conj_reeRootThree`:
  middle-root self-conjugation identities `n₁ R₄ n₁ = R₄` and `n₂ R₃ n₂ = R₃`.
- `Configuration.reeRootZero_a_comm_reeRootOne`, `Configuration.reeRootZero_b_comm_reeRootOne`,
  `Configuration.reeRootZero_a_comm_reeRootTwo_b`, `Configuration.reeRootZero_b_comm_reeRootTwo_a`,
  `Configuration.reeRootZero_b_comm_reeRootTwo_b`, `Configuration.reeRootZero_b_comm_reeRootThree`,
  `Configuration.reeRootZero_a_comm_reeRootFour_a`,
  `Configuration.reeRootZero_a_comm_reeRootFour_b`,
  `Configuration.reeRootZero_b_comm_reeRootFour_a`,
  `Configuration.reeRootZero_b_comm_reeRootFour_b`,
  `Configuration.reeRootThree_comm_reeRootSeven`, `Configuration.reeRootFour_b_comm_reeRootSeven`,
  `Configuration.reeRootFive_comm_reeRootSeven`, `Configuration.reeRootSix_a_comm_reeRootSeven`,
  `Configuration.reeRootSix_b_comm_reeRootSeven`: the 15 trivial Chevalley commutations.
- `Configuration.reeRootZero_a_mul_reeRootTwo_a`, `Configuration.reeRootZero_a_mul_reeRootThree`,
  `Configuration.reeRootZero_b_mul_reeRootFive`, `Configuration.reeRootZero_a_mul_reeRootFive`,
  `Configuration.reeRootZero_b_mul_reeRootSix_b`, `Configuration.reeRootZero_b_mul_reeRootSix_a`,
  `Configuration.reeRootZero_a_mul_reeRootSix_b`, `Configuration.reeRootZero_a_mul_reeRootSix_a`,
  `Configuration.reeRootZero_b_mul_reeRootSeven`, `Configuration.reeRootZero_a_mul_reeRootSeven`,
  `Configuration.reeRootOne_mul_reeRootSeven`, `Configuration.reeRootTwo_b_mul_reeRootSeven`,
  `Configuration.reeRootTwo_a_mul_reeRootSeven`, `Configuration.reeRootFour_a_mul_reeRootSeven`:
  the 14 nontrivial Chevalley commutator relations.
-/

public section

namespace Configuration

open TauCeti TauCeti.F4ShortRoot.PrimeField
open Matrix Matrix.GeneralLinearGroup

section SparseCharTwoMatrices

private abbrev Mon4 := ℕ × ℕ × ℕ × ℕ

private abbrev Poly4 := List Mon4

private abbrev SRow := List (Fin 26 × Poly4)

private abbrev SMat := List SRow

private def listGetD : List SRow → ℕ → SRow
  | [], _ => []
  | r :: _, 0 => r
  | _ :: t, n + 1 => listGetD t n

private def rowAt (M : SMat) (i : Fin 26) : SRow :=
  listGetD M i.val

private lemma listGetD_map_aux {α : Type*} (f : α → SRow) :
    ∀ (l : List α) (n : ℕ) (hn : n < l.length), listGetD (l.map f) n = f l[n]
  | [], _, hn => absurd hn (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: t, n + 1, hn => listGetD_map_aux f t n (Nat.lt_of_succ_lt_succ hn)

private lemma rowAt_map_finRange (f : Fin 26 → SRow) (i : Fin 26) :
    rowAt ((List.finRange 26).map f) i = f i := by
  have hi : i.val < (List.finRange 26).length := by simp
  simpa [rowAt, List.getElem_finRange] using listGetD_map_aux f (List.finRange 26) i.val hi

private def monLt (m₁ m₂ : Mon4) : Bool :=
  if m₁.1 != m₂.1 then m₁.1 < m₂.1
  else if m₁.2.1 != m₂.2.1 then m₁.2.1 < m₂.2.1
  else if m₁.2.2.1 != m₂.2.2.1 then m₁.2.2.1 < m₂.2.2.1
  else m₁.2.2.2 < m₂.2.2.2

private def monMul (m₁ m₂ : Mon4) : Mon4 :=
  (m₁.1 + m₂.1, m₁.2.1 + m₂.2.1, m₁.2.2.1 + m₂.2.2.1, m₁.2.2.2 + m₂.2.2.2)

private def monTheta (m : Mon4) : Mon4 :=
  (2 * m.2.1, m.1, 2 * m.2.2.2, m.2.2.1)

private def insertMon (m : Mon4) : Poly4 → Poly4
  | [] => [m]
  | m' :: t =>
    if m == m' then t
    else if monLt m m' then m :: m' :: t
    else m' :: insertMon m t

private def addPoly4 (p q : Poly4) : Poly4 :=
  p.foldl (fun acc m ↦ insertMon m acc) q

private def mulMonPoly4 (m : Mon4) (p : Poly4) : Poly4 :=
  p.map (monMul m)

private def mulPoly4 : Poly4 → Poly4 → Poly4
  | [], _ => []
  | m :: t, q => addPoly4 (mulMonPoly4 m q) (mulPoly4 t q)

private def polyTheta (p : Poly4) : Poly4 :=
  p.foldl (fun acc m ↦ insertMon (monTheta m) acc) []

private def insertRow (j : Fin 26) (p : Poly4) : SRow → SRow
  | [] => if p.isEmpty then [] else [(j, p)]
  | (j', p') :: t =>
    if j == j' then
      let s := addPoly4 p p'
      if s.isEmpty then t else (j, s) :: t
    else if j.val < j'.val then
      if p.isEmpty then (j', p') :: t else (j, p) :: (j', p') :: t
    else (j', p') :: insertRow j p t

private def rowAdd (r₁ r₂ : SRow) : SRow :=
  r₁.foldl (fun acc (j, p) ↦ insertRow j p acc) r₂

private def rowScale (p : Poly4) (r : SRow) : SRow :=
  if p.isEmpty then []
  else r.filterMap fun (j, q) ↦
    let pq := mulPoly4 p q
    if pq.isEmpty then none else some (j, pq)

private def matMul (M N : SMat) : SMat :=
  (List.finRange 26).map fun i ↦
    (rowAt M i).foldl (fun acc (k, p) ↦ rowAdd acc (rowScale p (rowAt N k))) []

private def pOne : Poly4 := [(0, 0, 0, 0)]

private def pV0 : Poly4 := [(1, 0, 0, 0)]

private def pV1 : Poly4 := [(0, 1, 0, 0)]

private def pV2 : Poly4 := [(0, 0, 1, 0)]

private def pV3 : Poly4 := [(0, 0, 0, 1)]

private def pMon (e₀ e₁ e₂ e₃ : ℕ) : Poly4 := [(e₀, e₁, e₂, e₃)]

private def matEq (M N : SMat) : Bool :=
  (List.finRange 26).all fun i ↦ rowAt M i == rowAt N i

private def matIsUpper (M : SMat) : Bool :=
  (List.finRange 26).all fun i ↦ (rowAt M i).all fun (j, _) ↦ i.val ≤ j.val

private lemma charTwo_two_eq_zero (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    (2 : A) = 0 := by
  calc (2 : A) = algebraMap (ZMod 2) A (2 : ℕ) := (map_natCast (algebraMap (ZMod 2) A) 2).symm
    _ = algebraMap (ZMod 2) A 0 := by rw [show ((2 : ℕ) : ZMod 2) = 0 by decide]
    _ = 0 := map_zero _

private lemma charTwo_add_self {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (x : A) :
    x + x = 0 := by
  calc x + x = (2 : A) * x := by ring
    _ = 0 := by rw [charTwo_two_eq_zero A, zero_mul]

private lemma charTwo_neg_one (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    (-1 : A) = 1 := by
  have h := charTwo_add_self (1 : A)
  calc (-1 : A) = -1 + (1 + 1) := by rw [h, add_zero]
    _ = 1 := by ring

private lemma intCast_eq_mod_two {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (z : ℤ) :
    (z : A) = if z % 2 = 0 then 0 else 1 := by
  have hz : z = 2 * (z / 2) + z % 2 := by omega
  have hdiv : (z : A) = (2 : A) * ((z / 2 : ℤ) : A) + ((z % 2 : ℤ) : A) := by
    conv_lhs => rw [hz]
    push_cast
    ring
  rw [hdiv, charTwo_two_eq_zero A, zero_mul, zero_add]
  rcases Int.emod_two_eq_zero_or_one z with h | h <;> simp [h]

private def evalMon4 {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) (m : Mon4) : A :=
  v₀ ^ m.1 * v₁ ^ m.2.1 * v₂ ^ m.2.2.1 * v₃ ^ m.2.2.2

private def evalPoly4 {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) (p : Poly4) : A :=
  (p.map (evalMon4 v₀ v₁ v₂ v₃)).sum

private lemma evalMon4_mul {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) (m₁ m₂ : Mon4) :
    evalMon4 v₀ v₁ v₂ v₃ (monMul m₁ m₂) =
      evalMon4 v₀ v₁ v₂ v₃ m₁ * evalMon4 v₀ v₁ v₂ v₃ m₂ := by
  simp only [evalMon4, monMul, pow_add]; ring

private lemma evalMon4_monTheta {A : Type*} [CommRing A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) (m : Mon4) :
    evalMon4 x (θ x) y (θ y) (monTheta m) = θ (evalMon4 x (θ x) y (θ y) m) := by
  simp only [evalMon4, monTheta, map_mul, map_pow, hθ, ← pow_mul]; ring

private lemma evalPoly4_insertMon {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (m : Mon4) (q : Poly4) :
    evalPoly4 v₀ v₁ v₂ v₃ (insertMon m q) =
      evalMon4 v₀ v₁ v₂ v₃ m + evalPoly4 v₀ v₁ v₂ v₃ q := by
  induction q with
  | nil => simp [insertMon, evalPoly4]
  | cons m' t ih =>
    simp only [insertMon]
    by_cases heq : m = m'
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, evalPoly4, List.map_cons, List.sum_cons]
      have hcancel := charTwo_add_self (evalMon4 v₀ v₁ v₂ v₃ m)
      calc (t.map (evalMon4 v₀ v₁ v₂ v₃)).sum
          = (evalMon4 v₀ v₁ v₂ v₃ m + evalMon4 v₀ v₁ v₂ v₃ m) +
              (t.map (evalMon4 v₀ v₁ v₂ v₃)).sum := by rw [hcancel, zero_add]
        _ = _ := by ring
    · have hbeq : (m == m') = false := beq_false_of_ne heq
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : monLt m m' = true
      · simp [hlt, evalPoly4]
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
        change evalMon4 v₀ v₁ v₂ v₃ m' + evalPoly4 v₀ v₁ v₂ v₃ (insertMon m t) =
          evalMon4 v₀ v₁ v₂ v₃ m + (evalMon4 v₀ v₁ v₂ v₃ m' + evalPoly4 v₀ v₁ v₂ v₃ t)
        rw [ih]; ring

private lemma evalPoly4_add {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (p q : Poly4) :
    evalPoly4 v₀ v₁ v₂ v₃ (addPoly4 p q) =
      evalPoly4 v₀ v₁ v₂ v₃ p + evalPoly4 v₀ v₁ v₂ v₃ q := by
  unfold addPoly4
  induction p generalizing q with
  | nil => simp [evalPoly4]
  | cons m t ih =>
    simp only [List.foldl_cons]
    rw [ih, evalPoly4_insertMon]
    simp only [evalPoly4, List.map_cons, List.sum_cons]; ring

private lemma evalPoly4_mulMon {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) (m : Mon4) (p : Poly4) :
    evalPoly4 v₀ v₁ v₂ v₃ (mulMonPoly4 m p) =
      evalMon4 v₀ v₁ v₂ v₃ m * evalPoly4 v₀ v₁ v₂ v₃ p := by
  induction p with
  | nil => simp [mulMonPoly4, evalPoly4]
  | cons x xs ih =>
    simp only [mulMonPoly4, List.map_cons, evalPoly4, List.sum_cons] at ih ⊢
    rw [evalMon4_mul, ih, mul_add]

private lemma evalPoly4_mul {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (p q : Poly4) :
    evalPoly4 v₀ v₁ v₂ v₃ (mulPoly4 p q) =
      evalPoly4 v₀ v₁ v₂ v₃ p * evalPoly4 v₀ v₁ v₂ v₃ q := by
  induction p with
  | nil => simp [mulPoly4, evalPoly4]
  | cons m t ih =>
    change evalPoly4 v₀ v₁ v₂ v₃ (addPoly4 (mulMonPoly4 m q) (mulPoly4 t q)) =
      (evalMon4 v₀ v₁ v₂ v₃ m + evalPoly4 v₀ v₁ v₂ v₃ t) * evalPoly4 v₀ v₁ v₂ v₃ q
    rw [evalPoly4_add, evalPoly4_mulMon, ih, add_mul]

private lemma evalPoly4_polyTheta {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) (p : Poly4) :
    evalPoly4 x (θ x) y (θ y) (polyTheta p) = θ (evalPoly4 x (θ x) y (θ y) p) := by
  have hfold : ∀ (l acc : Poly4),
      evalPoly4 x (θ x) y (θ y) (l.foldl (fun a m ↦ insertMon (monTheta m) a) acc) =
        evalPoly4 x (θ x) y (θ y) acc + θ (evalPoly4 x (θ x) y (θ y) l) := by
    intro l
    induction l with
    | nil => intro acc; simp [evalPoly4]
    | cons m t ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih, evalPoly4_insertMon, evalMon4_monTheta θ hθ]
      simp only [evalPoly4, List.map_cons, List.sum_cons, map_add]; ring
  simpa [polyTheta, evalPoly4] using hfold p []

private lemma evalPoly4_pV {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) :
    evalPoly4 v₀ v₁ v₂ v₃ [] = 0 ∧
    evalPoly4 v₀ v₁ v₂ v₃ pOne = 1 ∧
    evalPoly4 v₀ v₁ v₂ v₃ pV0 = v₀ ∧
    evalPoly4 v₀ v₁ v₂ v₃ pV1 = v₁ ∧
    evalPoly4 v₀ v₁ v₂ v₃ pV2 = v₂ ∧
    evalPoly4 v₀ v₁ v₂ v₃ pV3 = v₃ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [evalPoly4, evalMon4, pOne, pV0, pV1, pV2, pV3]

private lemma evalPoly4_pMon {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) (e₀ e₁ e₂ e₃ : ℕ) :
    evalPoly4 v₀ v₁ v₂ v₃ (pMon e₀ e₁ e₂ e₃) = v₀ ^ e₀ * v₁ ^ e₁ * v₂ ^ e₂ * v₃ ^ e₃ := by
  simp [pMon, evalPoly4, evalMon4]

private def evalRow {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) (r : SRow) (j : Fin 26) : A :=
  (r.map fun x ↦ if x.1 = j then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum

private def evalSMat {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) (M : SMat) :
    Matrix (Fin 26) (Fin 26) A :=
  Matrix.of fun i j ↦ evalRow v₀ v₁ v₂ v₃ (rowAt M i) j

private lemma evalRow_append {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A)
    (r₁ r₂ : SRow) (j : Fin 26) :
    evalRow v₀ v₁ v₂ v₃ (r₁ ++ r₂) j =
      evalRow v₀ v₁ v₂ v₃ r₁ j + evalRow v₀ v₁ v₂ v₃ r₂ j := by
  simp [evalRow, List.map_append, List.sum_append]

private lemma evalRow_insertRow {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (k : Fin 26) (p : Poly4) (r : SRow) (j : Fin 26) :
    evalRow v₀ v₁ v₂ v₃ (insertRow k p r) j =
      (if k = j then evalPoly4 v₀ v₁ v₂ v₃ p else 0) + evalRow v₀ v₁ v₂ v₃ r j := by
  induction r with
  | nil =>
    simp only [insertRow]
    by_cases hp : p.isEmpty = true
    · have hp' : p = [] := List.isEmpty_iff.mp hp
      simp [hp', evalRow, evalPoly4]
    · simp [hp, evalRow]
  | cons x t ih =>
    rcases x with ⟨k', p'⟩
    simp only [insertRow]
    by_cases heq : k = k'
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hs : (addPoly4 p p').isEmpty = true
      · rw [hs]
        simp only [↓reduceIte]
        have hsum : evalPoly4 v₀ v₁ v₂ v₃ p + evalPoly4 v₀ v₁ v₂ v₃ p' = 0 := by
          rw [← evalPoly4_add, List.isEmpty_iff.mp hs]; rfl
        change evalRow v₀ v₁ v₂ v₃ t j =
          (if k = j then evalPoly4 v₀ v₁ v₂ v₃ p else 0) +
            ((if k = j then evalPoly4 v₀ v₁ v₂ v₃ p' else 0) + evalRow v₀ v₁ v₂ v₃ t j)
        split_ifs
        · calc evalRow v₀ v₁ v₂ v₃ t j
              = (evalPoly4 v₀ v₁ v₂ v₃ p + evalPoly4 v₀ v₁ v₂ v₃ p') +
                  evalRow v₀ v₁ v₂ v₃ t j := by rw [hsum, zero_add]
            _ = _ := by ring
        · ring
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        change (if k = j then evalPoly4 v₀ v₁ v₂ v₃ (addPoly4 p p') else 0) +
            evalRow v₀ v₁ v₂ v₃ t j =
          (if k = j then evalPoly4 v₀ v₁ v₂ v₃ p else 0) +
            ((if k = j then evalPoly4 v₀ v₁ v₂ v₃ p' else 0) + evalRow v₀ v₁ v₂ v₃ t j)
        rw [evalPoly4_add]; split_ifs <;> ring
    · have hbeq : (k == k') = false := beq_false_of_ne heq
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : k.val < k'.val
      · simp only [hlt, ↓reduceIte]
        by_cases hp : p.isEmpty = true
        · have hp' : p = [] := List.isEmpty_iff.mp hp
          simp [hp', evalPoly4]
        · simp [hp, evalRow]
      · simp only [hlt, ↓reduceIte]
        change (if k' = j then evalPoly4 v₀ v₁ v₂ v₃ p' else 0) +
            evalRow v₀ v₁ v₂ v₃ (insertRow k p t) j =
          (if k = j then evalPoly4 v₀ v₁ v₂ v₃ p else 0) +
            ((if k' = j then evalPoly4 v₀ v₁ v₂ v₃ p' else 0) + evalRow v₀ v₁ v₂ v₃ t j)
        rw [ih]; ring

private lemma evalRow_add {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (r₁ r₂ : SRow) (j : Fin 26) :
    evalRow v₀ v₁ v₂ v₃ (rowAdd r₁ r₂) j =
      evalRow v₀ v₁ v₂ v₃ r₁ j + evalRow v₀ v₁ v₂ v₃ r₂ j := by
  unfold rowAdd
  induction r₁ generalizing r₂ with
  | nil => simp [evalRow]
  | cons x t ih =>
    rcases x with ⟨k, p⟩
    simp only [List.foldl_cons]
    rw [ih, evalRow_insertRow]
    simp only [evalRow, List.map_cons, List.sum_cons]; ring

private lemma evalRow_scale {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (p : Poly4) (r : SRow) (j : Fin 26) :
    evalRow v₀ v₁ v₂ v₃ (rowScale p r) j =
      evalPoly4 v₀ v₁ v₂ v₃ p * evalRow v₀ v₁ v₂ v₃ r j := by
  simp only [rowScale]
  by_cases hp : p.isEmpty = true
  · rw [hp]
    have hp' : p = [] := List.isEmpty_iff.mp hp
    simp [hp', evalRow, evalPoly4]
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    induction r with
    | nil => simp [evalRow]
    | cons x xs ih =>
      rcases x with ⟨k, q⟩
      simp only [List.filterMap_cons]
      by_cases hq : (mulPoly4 p q).isEmpty = true
      · rw [hq]
        simp only [↓reduceIte]
        rw [ih]
        have hmul : evalPoly4 v₀ v₁ v₂ v₃ p * evalPoly4 v₀ v₁ v₂ v₃ q = 0 := by
          rw [← evalPoly4_mul, List.isEmpty_iff.mp hq]; rfl
        change evalPoly4 v₀ v₁ v₂ v₃ p * evalRow v₀ v₁ v₂ v₃ xs j =
          evalPoly4 v₀ v₁ v₂ v₃ p *
            ((if k = j then evalPoly4 v₀ v₁ v₂ v₃ q else 0) + evalRow v₀ v₁ v₂ v₃ xs j)
        split_ifs
        · rw [mul_add, hmul, zero_add]
        · simp
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        change (if k = j then evalPoly4 v₀ v₁ v₂ v₃ (mulPoly4 p q) else 0) +
            evalRow v₀ v₁ v₂ v₃ (xs.filterMap _) j =
          evalPoly4 v₀ v₁ v₂ v₃ p *
            ((if k = j then evalPoly4 v₀ v₁ v₂ v₃ q else 0) + evalRow v₀ v₁ v₂ v₃ xs j)
        rw [ih, evalPoly4_mul]; split_ifs <;> ring

private lemma evalRow_foldl_mul {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (N : SMat) (r acc : SRow) (j : Fin 26) :
    evalRow v₀ v₁ v₂ v₃
        (r.foldl (fun a (k, p) ↦ rowAdd a (rowScale p (rowAt N k))) acc) j =
      evalRow v₀ v₁ v₂ v₃ acc j +
        (r.map fun x ↦ evalPoly4 v₀ v₁ v₂ v₃ x.2 * evalRow v₀ v₁ v₂ v₃ (rowAt N x.1) j).sum := by
  induction r generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨k, p⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, evalRow_add, evalRow_scale]; ring

private lemma evalSMat_mul {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (M N : SMat) :
    evalSMat v₀ v₁ v₂ v₃ (matMul M N) =
      evalSMat v₀ v₁ v₂ v₃ M * evalSMat v₀ v₁ v₂ v₃ N := by
  ext i j
  simp only [evalSMat, matMul, Matrix.of_apply, Matrix.mul_apply, rowAt_map_finRange]
  rw [evalRow_foldl_mul]
  simp only [evalRow, List.map_nil, List.sum_nil, zero_add]
  have hrow : ∀ r : SRow,
      ∑ k : Fin 26,
          ((r.map fun x ↦ if x.1 = k then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum *
            evalRow v₀ v₁ v₂ v₃ (rowAt N k) j) =
        (r.map fun x ↦ evalPoly4 v₀ v₁ v₂ v₃ x.2 * evalRow v₀ v₁ v₂ v₃ (rowAt N x.1) j).sum := by
    intro r
    induction r with
    | nil => simp
    | cons x xs ih =>
      rcases x with ⟨k₀, p₀⟩
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
      congr 1
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
  exact (hrow (rowAt M i)).symm

private lemma evalSMat_eq_of_matEq {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) {M N : SMat}
    (h : matEq M N = true) :
    evalSMat v₀ v₁ v₂ v₃ M = evalSMat v₀ v₁ v₂ v₃ N := by
  ext i j
  have hi : rowAt M i = rowAt N i :=
    beq_iff_eq.mp ((List.all_eq_true.mp h) i (List.mem_finRange i))
  simp [evalSMat, hi]

private lemma isUpperTriangular_evalSMat {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) {M : SMat}
    (h : matIsUpper M = true) : (evalSMat v₀ v₁ v₂ v₃ M).IsUpperTriangular := by
  intro i j hij
  simp only [evalSMat, Matrix.of_apply, evalRow]
  have hi := (List.all_eq_true.mp h) i (List.mem_finRange i)
  have hzero : ∀ x ∈ rowAt M i, (if x.1 = j then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0) = 0 := by
    intro x hx
    have hle : i.val ≤ x.1.val := by simpa using (List.all_eq_true.mp hi) x hx
    have hne : x.1 ≠ j := by intro heq; subst heq; exact absurd hij (not_lt.mpr hle)
    simp [hne]
  exact List.sum_eq_zero fun a ha ↦ by
    rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
    exact hzero x hx

private def linRaiseCol (i : Fin 4) (a : Fin 26) : Option (Fin 26) :=
  match i.val, a.val with
  | 0, 3 => some 4 | 0, 5 => some 6 | 0, 7 => some 9 | 0, 16 => some 18
  | 0, 19 => some 20 | 0, 21 => some 22
  | 1, 2 => some 3 | 1, 6 => some 8 | 1, 9 => some 11 | 1, 14 => some 16
  | 1, 17 => some 19 | 1, 22 => some 23
  | 2, 1 => some 2 | 2, 3 => some 5 | 2, 4 => some 6 | 2, 8 => some 10
  | 2, 11 => some 13 | 2, 12 => some 14 | 2, 15 => some 17 | 2, 19 => some 21
  | 2, 20 => some 22 | 2, 23 => some 24
  | 3, 0 => some 1 | 3, 5 => some 7 | 3, 6 => some 9 | 3, 8 => some 11
  | 3, 10 => some 12 | 3, 13 => some 15 | 3, 14 => some 17 | 3, 16 => some 19
  | 3, 18 => some 20 | 3, 24 => some 25
  | _, _ => none

private def sqRaiseCol (i : Fin 4) (a : Fin 26) : Option (Fin 26) :=
  match i.val, a.val with
  | 2, 11 => some 14 | 3, 10 => some 15 | _, _ => none

private def linLowerCol (i : Fin 4) (a : Fin 26) : Option (Fin 26) :=
  match i.val, a.val with
  | 0, 4 => some 3 | 0, 6 => some 5 | 0, 9 => some 7 | 0, 18 => some 16
  | 0, 20 => some 19 | 0, 22 => some 21
  | 1, 3 => some 2 | 1, 8 => some 6 | 1, 11 => some 9 | 1, 16 => some 14
  | 1, 19 => some 17 | 1, 23 => some 22
  | 2, 2 => some 1 | 2, 5 => some 3 | 2, 6 => some 4 | 2, 10 => some 8
  | 2, 12 => some 11 | 2, 14 => some 13 | 2, 17 => some 15 | 2, 21 => some 19
  | 2, 22 => some 20 | 2, 24 => some 23
  | 3, 1 => some 0 | 3, 7 => some 5 | 3, 9 => some 6 | 3, 11 => some 8
  | 3, 13 => some 10 | 3, 15 => some 12 | 3, 17 => some 14 | 3, 19 => some 16
  | 3, 20 => some 18 | 3, 25 => some 24
  | _, _ => none

private def sqLowerCol (i : Fin 4) (a : Fin 26) : Option (Fin 26) :=
  match i.val, a.val with
  | 2, 14 => some 11 | 3, 15 => some 10 | _, _ => none

private def optEntry (o : Option (Fin 26)) (p : Poly4) : SRow :=
  match o with
  | none => []
  | some b => if p.isEmpty then [] else [(b, p)]

private def smatRaise (i : Fin 4) (p : Poly4) : SMat :=
  let p2 := mulPoly4 p p
  (List.finRange 26).map fun a ↦
    [(a, pOne)] ++ optEntry (linRaiseCol i a) p ++ optEntry (sqRaiseCol i a) p2

private def smatLower (i : Fin 4) (p : Poly4) : SMat :=
  let p2 := mulPoly4 p p
  (List.finRange 26).map fun a ↦
    [(a, pOne)] ++ optEntry (linLowerCol i a) p ++ optEntry (sqLowerCol i a) p2

private def checkColTable (tab : Fin 4 → Fin 26 → Option (Fin 26))
    (tgt : Fin 4 → Fin 26 → Fin 26) (coeff : Fin 4 → Fin 26 → ℤ) : Bool :=
  (List.finRange 4).all fun i ↦ (List.finRange 26).all fun a ↦ (List.finRange 26).all fun b ↦
    (tab i a == some b) == (a == tgt i b && coeff i b % 2 != 0)

private lemma linRaiseCol_check :
    checkColTable linRaiseCol TauCeti.F4ShortRoot.raisingTarget
      TauCeti.F4ShortRoot.raisingCoeff = true := by decide +kernel

private lemma sqRaiseCol_check :
    checkColTable sqRaiseCol TauCeti.F4ShortRoot.raisingDividedSquareTarget
      TauCeti.F4ShortRoot.raisingDividedSquareCoeff = true := by decide +kernel

private lemma linLowerCol_check :
    checkColTable linLowerCol TauCeti.F4ShortRoot.loweringTarget
      TauCeti.F4ShortRoot.loweringCoeff = true := by decide +kernel

private lemma sqLowerCol_check :
    checkColTable sqLowerCol TauCeti.F4ShortRoot.loweringDividedSquareTarget
      TauCeti.F4ShortRoot.loweringDividedSquareCoeff = true := by decide +kernel

private lemma evalRow_optEntry {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) {tab : Fin 4 → Fin 26 → Option (Fin 26)}
    {tgt : Fin 4 → Fin 26 → Fin 26} {coeff : Fin 4 → Fin 26 → ℤ}
    (hchk : checkColTable tab tgt coeff = true) (i : Fin 4) (a b : Fin 26) (p : Poly4) :
    evalRow v₀ v₁ v₂ v₃ (optEntry (tab i a) p) b =
      evalPoly4 v₀ v₁ v₂ v₃ p * ((if a = tgt i b then coeff i b else 0 : ℤ) : A) := by
  have hmatch : (tab i a == some b) = (a == tgt i b && coeff i b % 2 != 0) :=
    beq_iff_eq.mp ((((List.all_eq_true.mp hchk) i (List.mem_finRange i) |>
      List.all_eq_true.mp) a (List.mem_finRange a) |>
      List.all_eq_true.mp) b (List.mem_finRange b))
  have h1 : evalRow v₀ v₁ v₂ v₃ (optEntry (tab i a) p) b =
      if tab i a = some b then evalPoly4 v₀ v₁ v₂ v₃ p else 0 := by
    cases h : tab i a with
    | none => simp [optEntry, evalRow]
    | some k =>
      simp only [optEntry]
      by_cases hp : p.isEmpty = true
      · have hp' : p = [] := List.isEmpty_iff.mp hp
        simp [hp', evalRow, evalPoly4]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, evalRow, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, Option.some.injEq]
  rw [h1]
  have hiff : (tab i a = some b) ↔ (a = tgt i b ∧ coeff i b % 2 ≠ 0) := by
    simpa [Bool.and_eq_true, bne_iff_ne] using congrArg (· = true) hmatch
  by_cases ho : tab i a = some b
  · rcases hiff.mp ho with ⟨hat, hc⟩
    simp only [ho, ↓reduceIte]
    simp only [hat, ↓reduceIte, intCast_eq_mod_two, hc, mul_one]
  · simp only [ho, ↓reduceIte]
    by_cases hat : a = tgt i b
    · have hc : coeff i b % 2 = 0 := by
        by_contra hne; exact ho (hiff.mpr ⟨hat, hne⟩)
      simp [hat, intCast_eq_mod_two, hc]
    · simp [hat]

private lemma evalSMat_smatRaise {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (i : Fin 4) (p : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatRaise i p) =
      ((rootSubgroupPoints (.inl i) A (Multiplicative.ofAdd (evalPoly4 v₀ v₁ v₂ v₃ p)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  ext a b
  simp only [evalSMat, smatRaise, Matrix.of_apply, rowAt_map_finRange, evalRow_append,
    coe_rootSubgroupPoints, TauCeti.F4ShortRoot.coe_rootSubgroupPoints_inl,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, toAdd_ofAdd, TauCeti.F4ShortRoot.raisingMatrix_apply,
    TauCeti.F4ShortRoot.raisingDividedSquareMatrix_apply]
  rw [evalRow_optEntry v₀ v₁ v₂ v₃ linRaiseCol_check,
    evalRow_optEntry v₀ v₁ v₂ v₃ sqRaiseCol_check, evalPoly4_mul, ← sq]
  simp [evalRow, pOne, evalPoly4, evalMon4]

private lemma evalSMat_smatLower {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (i : Fin 4) (p : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatLower i p) =
      ((rootSubgroupPoints (.inr i) A (Multiplicative.ofAdd (evalPoly4 v₀ v₁ v₂ v₃ p)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  ext a b
  simp only [evalSMat, smatLower, Matrix.of_apply, rowAt_map_finRange, evalRow_append,
    coe_rootSubgroupPoints, TauCeti.F4ShortRoot.coe_rootSubgroupPoints_inr,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, toAdd_ofAdd, TauCeti.F4ShortRoot.loweringMatrix_apply,
    TauCeti.F4ShortRoot.loweringDividedSquareMatrix_apply]
  rw [evalRow_optEntry v₀ v₁ v₂ v₃ linLowerCol_check,
    evalRow_optEntry v₀ v₁ v₂ v₃ sqLowerCol_check, evalPoly4_mul, ← sq]
  simp [evalRow, pOne, evalPoly4, evalMon4]

private def smatSimpleWeyl (i : Fin 4) : SMat :=
  matMul (matMul (smatRaise i pOne) (smatLower i pOne)) (smatRaise i pOne)

private lemma evalSMat_smatSimpleWeyl {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (i : Fin 4) :
    evalSMat v₀ v₁ v₂ v₃ (smatSimpleWeyl i) =
      ((simpleWeylPoint i A : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  have hdef : ((simpleWeylPoint i A : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) =
      ((rootSubgroupPoints (.inl i) A (Multiplicative.ofAdd 1) : GL (Fin 26) A) :
          Matrix (Fin 26) (Fin 26) A) *
        ((rootSubgroupPoints (.inr i) A (Multiplicative.ofAdd (-1)) : GL (Fin 26) A) :
          Matrix (Fin 26) (Fin 26) A) *
        ((rootSubgroupPoints (.inl i) A (Multiplicative.ofAdd 1) : GL (Fin 26) A) :
          Matrix (Fin 26) (Fin 26) A) := by
    rw [coe_simpleWeylPoint, TauCeti.F4ShortRoot.simpleWeylPoint_def]
    simp [coe_rootSubgroupPoints]
  have hone : evalPoly4 v₀ v₁ v₂ v₃ pOne = 1 := by simp [pOne, evalPoly4, evalMon4]
  rw [hdef, charTwo_neg_one A, ← hone]
  simp only [smatSimpleWeyl, evalSMat_mul, evalSMat_smatRaise, evalSMat_smatLower]

private def smatFromRows (rows : List (List (Fin 26))) : SMat :=
  rows.map fun r ↦ r.map fun j ↦ (j, pOne)

private def smatSW1 : SMat := smatFromRows
  [[0], [1], [3], [2], [4], [5], [8], [7], [6], [11], [10], [9], [12], [13],
   [16], [15], [14], [19], [18], [17], [20], [21], [23], [22], [24], [25]]

private def smatSW2 : SMat := smatFromRows
  [[0], [2], [1], [5], [6], [3], [4], [7], [10], [9], [8], [14], [12, 13], [13],
   [11], [17], [16], [15], [18], [21], [22], [19], [20], [24], [23], [25]]

private def smatW1 : SMat := smatFromRows
  [[0], [5], [3], [2], [10], [1], [8], [7], [6], [16], [4], [14], [12], [13],
   [11], [21], [9], [19], [18], [17], [24], [15], [23], [22], [20], [25]]

private def smatW2 : SMat := smatFromRows
  [[1], [0], [2], [4], [3], [9], [7], [6], [11], [5], [15], [8], [12], [12, 13],
   [17], [10], [20], [14], [19], [18], [16], [22], [21], [23], [25], [24]]

private lemma evalSMat_smatSW1 {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) :
    evalSMat v₀ v₁ v₂ v₃ smatSW1 =
      ((simpleWeylPoint 1 A : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  have h : matEq (smatSimpleWeyl 1) smatSW1 = true := by decide +kernel
  rw [← evalSMat_eq_of_matEq v₀ v₁ v₂ v₃ h, evalSMat_smatSimpleWeyl]

private lemma evalSMat_smatSW2 {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) :
    evalSMat v₀ v₁ v₂ v₃ smatSW2 =
      ((simpleWeylPoint 2 A : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  have h : matEq (smatSimpleWeyl 2) smatSW2 = true := by decide +kernel
  rw [← evalSMat_eq_of_matEq v₀ v₁ v₂ v₃ h, evalSMat_smatSimpleWeyl]

private lemma evalSMat_smatW1 {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) :
    evalSMat v₀ v₁ v₂ v₃ smatW1 =
      ((reeWeylOne A : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  have h : matEq (matMul (matMul smatSW1 smatSW2) (matMul smatSW1 smatSW2)) smatW1 = true := by
    decide +kernel
  rw [← evalSMat_eq_of_matEq v₀ v₁ v₂ v₃ h, reeWeylOne_def]
  simp only [evalSMat_mul, evalSMat_smatSW1, evalSMat_smatSW2,
    weylWordPoint_cons, weylWordPoint_nil, mul_one, Subgroup.coe_mul, Units.val_mul, mul_assoc]

private lemma evalSMat_smatW2 {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) :
    evalSMat v₀ v₁ v₂ v₃ smatW2 =
      ((reeWeylTwo A : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  have h : matEq (matMul (smatSimpleWeyl 0) (smatSimpleWeyl 3)) smatW2 = true := by decide +kernel
  rw [← evalSMat_eq_of_matEq v₀ v₁ v₂ v₃ h, reeWeylTwo_def]
  simp only [evalSMat_mul, evalSMat_smatSimpleWeyl,
    weylWordPoint_cons, weylWordPoint_nil, mul_one, Subgroup.coe_mul, Units.val_mul]

private def smatConj (W M : SMat) : SMat := matMul (matMul W M) W

private def smatWeylRoot12 (p : Poly4) : SMat := smatConj smatSW1 (smatRaise 2 p)

private def smatWeylRoot21 (p : Poly4) : SMat := smatConj smatSW2 (smatRaise 1 p)

private lemma evalSMat_smatWeylRoot12 {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (p : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatWeylRoot12 p) =
      ((weylRootSubgroupPoints [1] 2 A (Multiplicative.ofAdd (evalPoly4 v₀ v₁ v₂ v₃ p)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  simp only [smatWeylRoot12, smatConj, evalSMat_mul, evalSMat_smatSW1, evalSMat_smatRaise,
    weylRootSubgroupPoints_cons, weylRootSubgroupPoints_nil, simpleWeylPoint_inv,
    Subgroup.coe_mul, Units.val_mul]

private lemma evalSMat_smatWeylRoot21 {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (p : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatWeylRoot21 p) =
      ((weylRootSubgroupPoints [2] 1 A (Multiplicative.ofAdd (evalPoly4 v₀ v₁ v₂ v₃ p)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  simp only [smatWeylRoot21, smatConj, evalSMat_mul, evalSMat_smatSW2, evalSMat_smatRaise,
    weylRootSubgroupPoints_cons, weylRootSubgroupPoints_nil, simpleWeylPoint_inv,
    Subgroup.coe_mul, Units.val_mul]

private def smatRootZero (pa pb pta ptb : Poly4) : SMat :=
  matMul (matMul (matMul (smatRaise 2 pa) (smatRaise 1 pta))
    (smatWeylRoot12 (addPoly4 (mulPoly4 pa pta) pb)))
    (smatWeylRoot21 ptb)

private def smatRootSeven (pt ptt : Poly4) : SMat := matMul (smatRaise 0 ptt) (smatRaise 3 pt)

private def smatRootOne (pt ptt : Poly4) : SMat := smatConj smatW1 (smatRootSeven pt ptt)

private def smatRootSix (pa pb pta ptb : Poly4) : SMat :=
  smatConj smatW2 (smatRootZero pa pb pta ptb)

private def smatRootFive (pt ptt : Poly4) : SMat := smatConj smatW2 (smatRootOne pt ptt)

private def smatRootTwo (pa pb pta ptb : Poly4) : SMat :=
  smatConj smatW1 (smatRootSix pa pb pta ptb)

private def smatRootThree (pt ptt : Poly4) : SMat := smatConj smatW1 (smatRootFive pt ptt)

private def smatRootFour (pa pb pta ptb : Poly4) : SMat :=
  smatConj smatW2 (smatRootTwo pa pb pta ptb)

private lemma evalSMat_smatRootZero {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (pa pb pta ptb : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatRootZero pa pb pta ptb) =
      ((reeRootZero A (evalPoly4 v₀ v₁ v₂ v₃ pa) (evalPoly4 v₀ v₁ v₂ v₃ pb)
          (evalPoly4 v₀ v₁ v₂ v₃ pta) (evalPoly4 v₀ v₁ v₂ v₃ ptb) : GL (Fin 26) A) :
        Matrix (Fin 26) (Fin 26) A) := by
  rw [reeRootZero_def]
  simp only [smatRootZero, evalSMat_mul, evalSMat_smatRaise, evalSMat_smatWeylRoot12,
    evalSMat_smatWeylRoot21, evalPoly4_add, evalPoly4_mul, Subgroup.coe_mul, Units.val_mul]

private lemma evalSMat_smatRootSeven {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (pt ptt : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatRootSeven pt ptt) =
      ((reeRootSeven A (evalPoly4 v₀ v₁ v₂ v₃ pt) (evalPoly4 v₀ v₁ v₂ v₃ ptt) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  rw [reeRootSeven_def]
  simp only [smatRootSeven, evalSMat_mul, evalSMat_smatRaise, Subgroup.coe_mul, Units.val_mul]

private lemma evalSMat_smatRootOne {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (pt ptt : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatRootOne pt ptt) =
      ((reeRootOne A (evalPoly4 v₀ v₁ v₂ v₃ pt) (evalPoly4 v₀ v₁ v₂ v₃ ptt) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  rw [reeRootOne_def]
  simp only [smatRootOne, smatConj, evalSMat_mul, evalSMat_smatW1, evalSMat_smatRootSeven,
    Subgroup.coe_mul, Units.val_mul]

private lemma evalSMat_smatRootSix {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (pa pb pta ptb : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatRootSix pa pb pta ptb) =
      ((reeRootSix A (evalPoly4 v₀ v₁ v₂ v₃ pa) (evalPoly4 v₀ v₁ v₂ v₃ pb)
          (evalPoly4 v₀ v₁ v₂ v₃ pta) (evalPoly4 v₀ v₁ v₂ v₃ ptb) : GL (Fin 26) A) :
        Matrix (Fin 26) (Fin 26) A) := by
  rw [reeRootSix_def]
  simp only [smatRootSix, smatConj, evalSMat_mul, evalSMat_smatW2, evalSMat_smatRootZero,
    Subgroup.coe_mul, Units.val_mul]

private lemma evalSMat_smatRootFive {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (pt ptt : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatRootFive pt ptt) =
      ((reeRootFive A (evalPoly4 v₀ v₁ v₂ v₃ pt) (evalPoly4 v₀ v₁ v₂ v₃ ptt) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  rw [reeRootFive_def]
  simp only [smatRootFive, smatConj, evalSMat_mul, evalSMat_smatW2, evalSMat_smatRootOne,
    Subgroup.coe_mul, Units.val_mul]

private lemma evalSMat_smatRootTwo {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (pa pb pta ptb : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatRootTwo pa pb pta ptb) =
      ((reeRootTwo A (evalPoly4 v₀ v₁ v₂ v₃ pa) (evalPoly4 v₀ v₁ v₂ v₃ pb)
          (evalPoly4 v₀ v₁ v₂ v₃ pta) (evalPoly4 v₀ v₁ v₂ v₃ ptb) : GL (Fin 26) A) :
        Matrix (Fin 26) (Fin 26) A) := by
  rw [reeRootTwo_def]
  simp only [smatRootTwo, smatConj, evalSMat_mul, evalSMat_smatW1, evalSMat_smatRootSix,
    Subgroup.coe_mul, Units.val_mul]

private lemma evalSMat_smatRootThree {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (pt ptt : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatRootThree pt ptt) =
      ((reeRootThree A (evalPoly4 v₀ v₁ v₂ v₃ pt) (evalPoly4 v₀ v₁ v₂ v₃ ptt) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  rw [reeRootThree_def]
  simp only [smatRootThree, smatConj, evalSMat_mul, evalSMat_smatW1, evalSMat_smatRootFive,
    Subgroup.coe_mul, Units.val_mul]

private lemma evalSMat_smatRootFour {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (pa pb pta ptb : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatRootFour pa pb pta ptb) =
      ((reeRootFour A (evalPoly4 v₀ v₁ v₂ v₃ pa) (evalPoly4 v₀ v₁ v₂ v₃ pb)
          (evalPoly4 v₀ v₁ v₂ v₃ pta) (evalPoly4 v₀ v₁ v₂ v₃ ptb) : GL (Fin 26) A) :
        Matrix (Fin 26) (Fin 26) A) := by
  rw [reeRootFour_def]
  simp only [smatRootFour, smatConj, evalSMat_mul, evalSMat_smatW2, evalSMat_smatRootTwo,
    Subgroup.coe_mul, Units.val_mul]

private def smatR0 (a b : Poly4) : SMat := smatRootZero a b (polyTheta a) (polyTheta b)

private def smatR1 (t : Poly4) : SMat := smatRootOne t (polyTheta t)

private def smatR2 (a b : Poly4) : SMat := smatRootTwo a b (polyTheta a) (polyTheta b)

private def smatR3 (t : Poly4) : SMat := smatRootThree t (polyTheta t)

private def smatR4 (a b : Poly4) : SMat := smatRootFour a b (polyTheta a) (polyTheta b)

private def smatR5 (t : Poly4) : SMat := smatRootFive t (polyTheta t)

private def smatR6 (a b : Poly4) : SMat := smatRootSix a b (polyTheta a) (polyTheta b)

private def smatR7 (t : Poly4) : SMat := smatRootSeven t (polyTheta t)

private lemma evalSMat_smatR0 {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) (a b : Poly4) :
    evalSMat x (θ x) y (θ y) (smatR0 a b) =
      ((reeRootZero A (evalPoly4 x (θ x) y (θ y) a) (evalPoly4 x (θ x) y (θ y) b)
          (θ (evalPoly4 x (θ x) y (θ y) a)) (θ (evalPoly4 x (θ x) y (θ y) b)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  simp only [smatR0, evalSMat_smatRootZero, evalPoly4_polyTheta θ hθ]

private lemma evalSMat_smatR1 {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) (t : Poly4) :
    evalSMat x (θ x) y (θ y) (smatR1 t) =
      ((reeRootOne A (evalPoly4 x (θ x) y (θ y) t) (θ (evalPoly4 x (θ x) y (θ y) t)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  simp only [smatR1, evalSMat_smatRootOne, evalPoly4_polyTheta θ hθ]

private lemma evalSMat_smatR2 {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) (a b : Poly4) :
    evalSMat x (θ x) y (θ y) (smatR2 a b) =
      ((reeRootTwo A (evalPoly4 x (θ x) y (θ y) a) (evalPoly4 x (θ x) y (θ y) b)
          (θ (evalPoly4 x (θ x) y (θ y) a)) (θ (evalPoly4 x (θ x) y (θ y) b)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  simp only [smatR2, evalSMat_smatRootTwo, evalPoly4_polyTheta θ hθ]

private lemma evalSMat_smatR3 {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) (t : Poly4) :
    evalSMat x (θ x) y (θ y) (smatR3 t) =
      ((reeRootThree A (evalPoly4 x (θ x) y (θ y) t) (θ (evalPoly4 x (θ x) y (θ y) t)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  simp only [smatR3, evalSMat_smatRootThree, evalPoly4_polyTheta θ hθ]

private lemma evalSMat_smatR4 {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) (a b : Poly4) :
    evalSMat x (θ x) y (θ y) (smatR4 a b) =
      ((reeRootFour A (evalPoly4 x (θ x) y (θ y) a) (evalPoly4 x (θ x) y (θ y) b)
          (θ (evalPoly4 x (θ x) y (θ y) a)) (θ (evalPoly4 x (θ x) y (θ y) b)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  simp only [smatR4, evalSMat_smatRootFour, evalPoly4_polyTheta θ hθ]

private lemma evalSMat_smatR5 {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) (t : Poly4) :
    evalSMat x (θ x) y (θ y) (smatR5 t) =
      ((reeRootFive A (evalPoly4 x (θ x) y (θ y) t) (θ (evalPoly4 x (θ x) y (θ y) t)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  simp only [smatR5, evalSMat_smatRootFive, evalPoly4_polyTheta θ hθ]

private lemma evalSMat_smatR6 {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) (a b : Poly4) :
    evalSMat x (θ x) y (θ y) (smatR6 a b) =
      ((reeRootSix A (evalPoly4 x (θ x) y (θ y) a) (evalPoly4 x (θ x) y (θ y) b)
          (θ (evalPoly4 x (θ x) y (θ y) a)) (θ (evalPoly4 x (θ x) y (θ y) b)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  simp only [smatR6, evalSMat_smatRootSix, evalPoly4_polyTheta θ hθ]

private lemma evalSMat_smatR7 {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) (t : Poly4) :
    evalSMat x (θ x) y (θ y) (smatR7 t) =
      ((reeRootSeven A (evalPoly4 x (θ x) y (θ y) t) (θ (evalPoly4 x (θ x) y (θ y) t)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  simp only [smatR7, evalSMat_smatRootSeven, evalPoly4_polyTheta θ hθ]

private lemma points_ext_mat {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    {g₁ g₂ : points A}
    (h : ((g₁ : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) =
      ((g₂ : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A)) :
    g₁ = g₂ :=
  Subtype.ext (Units.ext h)

private lemma points_comm_of_matEq {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    {v₀ v₁ v₂ v₃ : A} {g₁ g₂ : points A} {M N : SMat}
    (h₁ : evalSMat v₀ v₁ v₂ v₃ M = ((g₁ : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A))
    (h₂ : evalSMat v₀ v₁ v₂ v₃ N = ((g₂ : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A))
    (h : matEq (matMul M N) (matMul N M) = true) : g₁ * g₂ = g₂ * g₁ := by
  apply points_ext_mat
  have heq := evalSMat_eq_of_matEq v₀ v₁ v₂ v₃ h
  simpa only [evalSMat_mul, h₁, h₂, Subgroup.coe_mul, Units.val_mul] using heq

end SparseCharTwoMatrices

section UpperTriangularAndSelfConjugation

/-- Every `reeRootOne` matrix is upper triangular. -/
theorem isUpperTriangular_reeRootOne (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (t tt : A) :
    ((reeRootOne A t tt : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A).IsUpperTriangular := by
  have hchk : matIsUpper (smatRootOne pV0 pV1) = true := by decide +kernel
  have ⟨_, _, hv0, hv1, _, _⟩ := evalPoly4_pV t tt 0 0
  have h := isUpperTriangular_evalSMat t tt 0 0 hchk
  rwa [evalSMat_smatRootOne, hv0, hv1] at h

/-- Every `reeRootTwo` matrix is upper triangular. -/
theorem isUpperTriangular_reeRootTwo (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (a b ta tb : A) :
    ((reeRootTwo A a b ta tb : GL (Fin 26) A) :
      Matrix (Fin 26) (Fin 26) A).IsUpperTriangular := by
  have hchk : matIsUpper (smatRootTwo pV0 pV1 pV2 pV3) = true := by decide +kernel
  have ⟨_, _, hv0, hv1, hv2, hv3⟩ := evalPoly4_pV a b ta tb
  have h := isUpperTriangular_evalSMat a b ta tb hchk
  rwa [evalSMat_smatRootTwo, hv0, hv1, hv2, hv3] at h

/-- Every `reeRootThree` matrix is upper triangular. -/
theorem isUpperTriangular_reeRootThree (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (t tt : A) :
    ((reeRootThree A t tt : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A).IsUpperTriangular := by
  have hchk : matIsUpper (smatRootThree pV0 pV1) = true := by decide +kernel
  have ⟨_, _, hv0, hv1, _, _⟩ := evalPoly4_pV t tt 0 0
  have h := isUpperTriangular_evalSMat t tt 0 0 hchk
  rwa [evalSMat_smatRootThree, hv0, hv1] at h

/-- Every `reeRootFour` matrix is upper triangular. -/
theorem isUpperTriangular_reeRootFour (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (a b ta tb : A) :
    ((reeRootFour A a b ta tb : GL (Fin 26) A) :
      Matrix (Fin 26) (Fin 26) A).IsUpperTriangular := by
  have hchk : matIsUpper (smatRootFour pV0 pV1 pV2 pV3) = true := by decide +kernel
  have ⟨_, _, hv0, hv1, hv2, hv3⟩ := evalPoly4_pV a b ta tb
  have h := isUpperTriangular_evalSMat a b ta tb hchk
  rwa [evalSMat_smatRootFour, hv0, hv1, hv2, hv3] at h

/-- Every `reeRootFive` matrix is upper triangular. -/
theorem isUpperTriangular_reeRootFive (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (t tt : A) :
    ((reeRootFive A t tt : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A).IsUpperTriangular := by
  have hchk : matIsUpper (smatRootFive pV0 pV1) = true := by decide +kernel
  have ⟨_, _, hv0, hv1, _, _⟩ := evalPoly4_pV t tt 0 0
  have h := isUpperTriangular_evalSMat t tt 0 0 hchk
  rwa [evalSMat_smatRootFive, hv0, hv1] at h

/-- Every `reeRootSix` matrix is upper triangular. -/
theorem isUpperTriangular_reeRootSix (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (a b ta tb : A) :
    ((reeRootSix A a b ta tb : GL (Fin 26) A) :
      Matrix (Fin 26) (Fin 26) A).IsUpperTriangular := by
  have hchk : matIsUpper (smatRootSix pV0 pV1 pV2 pV3) = true := by decide +kernel
  have ⟨_, _, hv0, hv1, hv2, hv3⟩ := evalPoly4_pV a b ta tb
  have h := isUpperTriangular_evalSMat a b ta tb hchk
  rwa [evalSMat_smatRootSix, hv0, hv1, hv2, hv3] at h

/-- Conjugation by `reeWeylOne` fixes `reeRootFour` identically. -/
theorem reeWeylOne_conj_reeRootFour (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (a b ta tb : A) :
    reeWeylOne A * reeRootFour A a b ta tb * reeWeylOne A = reeRootFour A a b ta tb := by
  apply points_ext_mat
  have hchk : matEq (smatConj smatW1 (smatRootFour pV0 pV1 pV2 pV3))
      (smatRootFour pV0 pV1 pV2 pV3) = true := by decide +kernel
  have ⟨_, _, hv0, hv1, hv2, hv3⟩ := evalPoly4_pV a b ta tb
  have h := evalSMat_eq_of_matEq a b ta tb hchk
  simp only [smatConj, evalSMat_mul, evalSMat_smatW1, evalSMat_smatRootFour,
    hv0, hv1, hv2, hv3] at h
  simpa [Subgroup.coe_mul, Units.val_mul] using h

/-- Conjugation by `reeWeylTwo` fixes `reeRootThree` identically. -/
theorem reeWeylTwo_conj_reeRootThree (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (t tt : A) :
    reeWeylTwo A * reeRootThree A t tt * reeWeylTwo A = reeRootThree A t tt := by
  apply points_ext_mat
  have hchk : matEq (smatConj smatW2 (smatRootThree pV0 pV1))
      (smatRootThree pV0 pV1) = true := by decide +kernel
  have ⟨_, _, hv0, hv1, _, _⟩ := evalPoly4_pV t tt 0 0
  have h := evalSMat_eq_of_matEq t tt 0 0 hchk
  simp only [smatConj, evalSMat_mul, evalSMat_smatW2, evalSMat_smatRootThree, hv0, hv1] at h
  simpa [Subgroup.coe_mul, Units.val_mul] using h

end UpperTriangularAndSelfConjugation

section TrivialCommutators

/-- Trivial commutation between the `a`-component of `R₀` and `R₁`. -/
theorem reeRootZero_a_comm_reeRootOne {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A x 0 (θ x) 0 * reeRootOne A y (θ y) =
      reeRootOne A y (θ y) * reeRootZero A x 0 (θ x) 0 :=
  points_comm_of_matEq
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR0 θ hθ x y pV0 [])
    (by simpa [evalPoly4_pV] using evalSMat_smatR1 θ hθ x y pV2)
    (by decide +kernel)

/-- Trivial commutation between the `b`-component of `R₀` and `R₁`. -/
theorem reeRootZero_b_comm_reeRootOne {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A 0 x 0 (θ x) * reeRootOne A y (θ y) =
      reeRootOne A y (θ y) * reeRootZero A 0 x 0 (θ x) :=
  points_comm_of_matEq
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR0 θ hθ x y [] pV0)
    (by simpa [evalPoly4_pV] using evalSMat_smatR1 θ hθ x y pV2)
    (by decide +kernel)

/-- Trivial commutation between the `a`-component of `R₀` and the `b`-component of `R₂`. -/
theorem reeRootZero_a_comm_reeRootTwo_b {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A x 0 (θ x) 0 * reeRootTwo A 0 y 0 (θ y) =
      reeRootTwo A 0 y 0 (θ y) * reeRootZero A x 0 (θ x) 0 :=
  points_comm_of_matEq
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR0 θ hθ x y pV0 [])
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR2 θ hθ x y [] pV2)
    (by decide +kernel)

/-- Trivial commutation between the `b`-component of `R₀` and the `a`-component of `R₂`. -/
theorem reeRootZero_b_comm_reeRootTwo_a {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A 0 x 0 (θ x) * reeRootTwo A y 0 (θ y) 0 =
      reeRootTwo A y 0 (θ y) 0 * reeRootZero A 0 x 0 (θ x) :=
  points_comm_of_matEq
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR0 θ hθ x y [] pV0)
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR2 θ hθ x y pV2 [])
    (by decide +kernel)

/-- Trivial commutation between the `b`-component of `R₀` and the `b`-component of `R₂`. -/
theorem reeRootZero_b_comm_reeRootTwo_b {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A 0 x 0 (θ x) * reeRootTwo A 0 y 0 (θ y) =
      reeRootTwo A 0 y 0 (θ y) * reeRootZero A 0 x 0 (θ x) :=
  points_comm_of_matEq
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR0 θ hθ x y [] pV0)
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR2 θ hθ x y [] pV2)
    (by decide +kernel)

/-- Trivial commutation between the `b`-component of `R₀` and `R₃`. -/
theorem reeRootZero_b_comm_reeRootThree {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A 0 x 0 (θ x) * reeRootThree A y (θ y) =
      reeRootThree A y (θ y) * reeRootZero A 0 x 0 (θ x) :=
  points_comm_of_matEq
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR0 θ hθ x y [] pV0)
    (by simpa [evalPoly4_pV] using evalSMat_smatR3 θ hθ x y pV2)
    (by decide +kernel)

/-- Trivial commutation between the `a`-component of `R₀` and the `a`-component of `R₄`. -/
theorem reeRootZero_a_comm_reeRootFour_a {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A x 0 (θ x) 0 * reeRootFour A y 0 (θ y) 0 =
      reeRootFour A y 0 (θ y) 0 * reeRootZero A x 0 (θ x) 0 :=
  points_comm_of_matEq
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR0 θ hθ x y pV0 [])
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR4 θ hθ x y pV2 [])
    (by decide +kernel)

/-- Trivial commutation between the `a`-component of `R₀` and the `b`-component of `R₄`. -/
theorem reeRootZero_a_comm_reeRootFour_b {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A x 0 (θ x) 0 * reeRootFour A 0 y 0 (θ y) =
      reeRootFour A 0 y 0 (θ y) * reeRootZero A x 0 (θ x) 0 :=
  points_comm_of_matEq
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR0 θ hθ x y pV0 [])
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR4 θ hθ x y [] pV2)
    (by decide +kernel)

/-- Trivial commutation between the `b`-component of `R₀` and the `a`-component of `R₄`. -/
theorem reeRootZero_b_comm_reeRootFour_a {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A 0 x 0 (θ x) * reeRootFour A y 0 (θ y) 0 =
      reeRootFour A y 0 (θ y) 0 * reeRootZero A 0 x 0 (θ x) :=
  points_comm_of_matEq
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR0 θ hθ x y [] pV0)
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR4 θ hθ x y pV2 [])
    (by decide +kernel)

/-- Trivial commutation between the `b`-component of `R₀` and the `b`-component of `R₄`. -/
theorem reeRootZero_b_comm_reeRootFour_b {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A 0 x 0 (θ x) * reeRootFour A 0 y 0 (θ y) =
      reeRootFour A 0 y 0 (θ y) * reeRootZero A 0 x 0 (θ x) :=
  points_comm_of_matEq
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR0 θ hθ x y [] pV0)
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR4 θ hθ x y [] pV2)
    (by decide +kernel)

/-- Trivial commutation between `R₃` and `R₇`. -/
theorem reeRootThree_comm_reeRootSeven {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootThree A x (θ x) * reeRootSeven A y (θ y) =
      reeRootSeven A y (θ y) * reeRootThree A x (θ x) :=
  points_comm_of_matEq
    (by simpa [evalPoly4_pV] using evalSMat_smatR3 θ hθ x y pV0)
    (by simpa [evalPoly4_pV] using evalSMat_smatR7 θ hθ x y pV2)
    (by decide +kernel)

/-- Trivial commutation between the `b`-component of `R₄` and `R₇`. -/
theorem reeRootFour_b_comm_reeRootSeven {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootFour A 0 x 0 (θ x) * reeRootSeven A y (θ y) =
      reeRootSeven A y (θ y) * reeRootFour A 0 x 0 (θ x) :=
  points_comm_of_matEq
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR4 θ hθ x y [] pV0)
    (by simpa [evalPoly4_pV] using evalSMat_smatR7 θ hθ x y pV2)
    (by decide +kernel)

/-- Trivial commutation between `R₅` and `R₇`. -/
theorem reeRootFive_comm_reeRootSeven {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootFive A x (θ x) * reeRootSeven A y (θ y) =
      reeRootSeven A y (θ y) * reeRootFive A x (θ x) :=
  points_comm_of_matEq
    (by simpa [evalPoly4_pV] using evalSMat_smatR5 θ hθ x y pV0)
    (by simpa [evalPoly4_pV] using evalSMat_smatR7 θ hθ x y pV2)
    (by decide +kernel)

/-- Trivial commutation between the `a`-component of `R₆` and `R₇`. -/
theorem reeRootSix_a_comm_reeRootSeven {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootSix A x 0 (θ x) 0 * reeRootSeven A y (θ y) =
      reeRootSeven A y (θ y) * reeRootSix A x 0 (θ x) 0 :=
  points_comm_of_matEq
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR6 θ hθ x y pV0 [])
    (by simpa [evalPoly4_pV] using evalSMat_smatR7 θ hθ x y pV2)
    (by decide +kernel)

/-- Trivial commutation between the `b`-component of `R₆` and `R₇`. -/
theorem reeRootSix_b_comm_reeRootSeven {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootSix A 0 x 0 (θ x) * reeRootSeven A y (θ y) =
      reeRootSeven A y (θ y) * reeRootSix A 0 x 0 (θ x) :=
  points_comm_of_matEq
    (by simpa [evalPoly4_pV, map_zero] using evalSMat_smatR6 θ hθ x y [] pV0)
    (by simpa [evalPoly4_pV] using evalSMat_smatR7 θ hθ x y pV2)
    (by decide +kernel)

end TrivialCommutators

section NontrivialCommutators

/-- Chevalley commutator between the `a`-component of `R₀` and the `a`-component of `R₂`. -/
theorem reeRootZero_a_mul_reeRootTwo_a {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A x 0 (θ x) 0 * reeRootTwo A y 0 (θ y) 0 =
      reeRootOne A (x * y) (θ (x * y)) *
        reeRootTwo A y 0 (θ y) 0 * reeRootZero A x 0 (θ x) 0 := by
  apply points_ext_mat
  have h := evalSMat_eq_of_matEq x (θ x) y (θ y)
    (M := matMul (smatR0 pV0 []) (smatR2 pV2 []))
    (N := matMul (matMul (smatR1 (pMon 1 0 1 0)) (smatR2 pV2 [])) (smatR0 pV0 []))
    (by decide +kernel)
  simp only [evalSMat_mul, evalSMat_smatR0 θ hθ, evalSMat_smatR1 θ hθ, evalSMat_smatR2 θ hθ,
    evalPoly4_pV, evalPoly4_pMon, pow_zero, pow_one, mul_one, map_zero] at h
  simpa [Subgroup.coe_mul, Units.val_mul] using h

/-- Chevalley commutator between the `a`-component of `R₀` and `R₃`. -/
theorem reeRootZero_a_mul_reeRootThree {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A x 0 (θ x) 0 * reeRootThree A y (θ y) =
      reeRootTwo A 0 (x * y) 0 (θ (x * y)) *
        reeRootThree A y (θ y) * reeRootZero A x 0 (θ x) 0 := by
  apply points_ext_mat
  have h := evalSMat_eq_of_matEq x (θ x) y (θ y)
    (M := matMul (smatR0 pV0 []) (smatR3 pV2))
    (N := matMul (matMul (smatR2 [] (pMon 1 0 1 0)) (smatR3 pV2)) (smatR0 pV0 []))
    (by decide +kernel)
  simp only [evalSMat_mul, evalSMat_smatR0 θ hθ, evalSMat_smatR2 θ hθ, evalSMat_smatR3 θ hθ,
    evalPoly4_pV, evalPoly4_pMon, pow_zero, pow_one, mul_one, map_zero] at h
  simpa [Subgroup.coe_mul, Units.val_mul] using h

/-- Chevalley commutator between the `b`-component of `R₀` and `R₅`. -/
theorem reeRootZero_b_mul_reeRootFive {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A 0 x 0 (θ x) * reeRootFive A y (θ y) =
      reeRootTwo A 0 (x * y) 0 (θ (x * y)) *
        reeRootFive A y (θ y) * reeRootZero A 0 x 0 (θ x) := by
  apply points_ext_mat
  have h := evalSMat_eq_of_matEq x (θ x) y (θ y)
    (M := matMul (smatR0 [] pV0) (smatR5 pV2))
    (N := matMul (matMul (smatR2 [] (pMon 1 0 1 0)) (smatR5 pV2)) (smatR0 [] pV0))
    (by decide +kernel)
  simp only [evalSMat_mul, evalSMat_smatR0 θ hθ, evalSMat_smatR2 θ hθ, evalSMat_smatR5 θ hθ,
    evalPoly4_pV, evalPoly4_pMon, pow_zero, pow_one, mul_one, map_zero] at h
  simpa [Subgroup.coe_mul, Units.val_mul] using h

/-- Chevalley commutator between the `a`-component of `R₀` and `R₅`. -/
theorem reeRootZero_a_mul_reeRootFive {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A x 0 (θ x) 0 * reeRootFive A y (θ y) =
      (reeRootThree A (θ x * y) (θ (θ x * y)) *
        reeRootFour A 0 (x * θ y) 0 (θ (x * θ y))) *
        reeRootFive A y (θ y) * reeRootZero A x 0 (θ x) 0 := by
  apply points_ext_mat
  have h := evalSMat_eq_of_matEq x (θ x) y (θ y)
    (M := matMul (smatR0 pV0 []) (smatR5 pV2))
    (N := matMul (matMul (matMul (smatR3 (pMon 0 1 1 0)) (smatR4 [] (pMon 1 0 0 1)))
      (smatR5 pV2)) (smatR0 pV0 [])) (by decide +kernel)
  simp only [evalSMat_mul, evalSMat_smatR0 θ hθ, evalSMat_smatR3 θ hθ, evalSMat_smatR4 θ hθ,
    evalSMat_smatR5 θ hθ, evalPoly4_pV, evalPoly4_pMon, pow_zero, pow_one, one_mul, mul_one,
    map_zero] at h
  simpa [Subgroup.coe_mul, Units.val_mul] using h

/-- Chevalley commutator between the `b`-component of `R₀` and the `b`-component of `R₆`. -/
theorem reeRootZero_b_mul_reeRootSix_b {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A 0 x 0 (θ x) * reeRootSix A 0 y 0 (θ y) =
      (reeRootTwo A 0 (θ x * y) 0 (θ (θ x * y)) *
        reeRootThree A (x * y) (θ (x * y)) *
        reeRootFour A 0 (x * θ y) 0 (θ (x * θ y))) *
        reeRootSix A 0 y 0 (θ y) * reeRootZero A 0 x 0 (θ x) := by
  apply points_ext_mat
  have h := evalSMat_eq_of_matEq x (θ x) y (θ y)
    (M := matMul (smatR0 [] pV0) (smatR6 [] pV2))
    (N := matMul (matMul (matMul (matMul (smatR2 [] (pMon 0 1 1 0)) (smatR3 (pMon 1 0 1 0)))
      (smatR4 [] (pMon 1 0 0 1))) (smatR6 [] pV2)) (smatR0 [] pV0)) (by decide +kernel)
  simp only [evalSMat_mul, evalSMat_smatR0 θ hθ, evalSMat_smatR2 θ hθ, evalSMat_smatR3 θ hθ,
    evalSMat_smatR4 θ hθ, evalSMat_smatR6 θ hθ, evalPoly4_pV, evalPoly4_pMon, pow_zero, pow_one,
    one_mul, mul_one, map_zero] at h
  simpa [Subgroup.coe_mul, Units.val_mul] using h

/-- Chevalley commutator between the `b`-component of `R₀` and the `a`-component of `R₆`. -/
theorem reeRootZero_b_mul_reeRootSix_a {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A 0 x 0 (θ x) * reeRootSix A y 0 (θ y) 0 =
      (reeRootOne A (x * y) (θ (x * y)) *
        reeRootThree A (x * y * θ y) (θ (x * y * θ y)) *
        reeRootFour A 0 (x * y ^ 2 * θ y) 0 (θ (x * y ^ 2 * θ y))) *
        reeRootSix A y 0 (θ y) 0 * reeRootZero A 0 x 0 (θ x) := by
  apply points_ext_mat
  have h := evalSMat_eq_of_matEq x (θ x) y (θ y)
    (M := matMul (smatR0 [] pV0) (smatR6 pV2 []))
    (N := matMul (matMul (matMul (matMul (smatR1 (pMon 1 0 1 0)) (smatR3 (pMon 1 0 1 1)))
      (smatR4 [] (pMon 1 0 2 1))) (smatR6 pV2 [])) (smatR0 [] pV0)) (by decide +kernel)
  simp only [evalSMat_mul, evalSMat_smatR0 θ hθ, evalSMat_smatR1 θ hθ, evalSMat_smatR3 θ hθ,
    evalSMat_smatR4 θ hθ, evalSMat_smatR6 θ hθ, evalPoly4_pV, evalPoly4_pMon, pow_zero, pow_one,
    mul_one, map_zero] at h
  simpa [Subgroup.coe_mul, Units.val_mul] using h

/-- Chevalley commutator between the `a`-component of `R₀` and the `b`-component of `R₆`. -/
theorem reeRootZero_a_mul_reeRootSix_b {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A x 0 (θ x) 0 * reeRootSix A 0 y 0 (θ y) =
      (reeRootTwo A 0 (x ^ 2 * θ x * y) 0 (θ (x ^ 2 * θ x * y)) *
        reeRootThree A (x * θ x * y) (θ (x * θ x * y)) *
        reeRootFive A (x * y) (θ (x * y))) *
        reeRootSix A 0 y 0 (θ y) * reeRootZero A x 0 (θ x) 0 := by
  apply points_ext_mat
  have h := evalSMat_eq_of_matEq x (θ x) y (θ y)
    (M := matMul (smatR0 pV0 []) (smatR6 [] pV2))
    (N := matMul (matMul (matMul (matMul (smatR2 [] (pMon 2 1 1 0)) (smatR3 (pMon 1 1 1 0)))
      (smatR5 (pMon 1 0 1 0))) (smatR6 [] pV2)) (smatR0 pV0 [])) (by decide +kernel)
  simp only [evalSMat_mul, evalSMat_smatR0 θ hθ, evalSMat_smatR2 θ hθ, evalSMat_smatR3 θ hθ,
    evalSMat_smatR5 θ hθ, evalSMat_smatR6 θ hθ, evalPoly4_pV, evalPoly4_pMon, pow_zero, pow_one,
    mul_one, map_zero] at h
  simpa [Subgroup.coe_mul, Units.val_mul] using h

/-- Chevalley commutator between the `a`-component of `R₀` and the `a`-component of `R₆`. -/
theorem reeRootZero_a_mul_reeRootSix_a {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A x 0 (θ x) 0 * reeRootSix A y 0 (θ y) 0 =
      (reeRootTwo A (θ x * y) 0 (θ (θ x * y)) 0 *
        reeRootThree A (x * θ x * y * θ y) (θ (x * θ x * y * θ y)) *
        reeRootFour A (x * θ y) (x * θ x * y ^ 2 * θ y)
          (θ (x * θ y)) (θ (x * θ x * y ^ 2 * θ y))) *
        reeRootSix A y 0 (θ y) 0 * reeRootZero A x 0 (θ x) 0 := by
  apply points_ext_mat
  have h := evalSMat_eq_of_matEq x (θ x) y (θ y)
    (M := matMul (smatR0 pV0 []) (smatR6 pV2 []))
    (N := matMul (matMul (matMul (matMul (smatR2 (pMon 0 1 1 0) []) (smatR3 (pMon 1 1 1 1)))
      (smatR4 (pMon 1 0 0 1) (pMon 1 1 2 1))) (smatR6 pV2 [])) (smatR0 pV0 [])) (by decide +kernel)
  simp only [evalSMat_mul, evalSMat_smatR0 θ hθ, evalSMat_smatR2 θ hθ, evalSMat_smatR3 θ hθ,
    evalSMat_smatR4 θ hθ, evalSMat_smatR6 θ hθ, evalPoly4_pV, evalPoly4_pMon, pow_zero, pow_one,
    one_mul, mul_one, map_zero] at h
  simpa [Subgroup.coe_mul, Units.val_mul] using h

/-- Chevalley commutator between the `b`-component of `R₀` and `R₇`. -/
theorem reeRootZero_b_mul_reeRootSeven {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A 0 x 0 (θ x) * reeRootSeven A y (θ y) =
      (reeRootOne A (θ x * y) (θ (θ x * y)) *
        reeRootTwo A (x * y) (x * θ x * y * θ y)
          (θ (x * y)) (θ (x * θ x * y * θ y)) *
        reeRootThree A (x ^ 2 * y * θ y) (θ (x ^ 2 * y * θ y)) *
        reeRootFour A (x * θ y) 0 (θ (x * θ y)) 0 *
        reeRootFive A (θ x * y * θ y) (θ (θ x * y * θ y)) *
        reeRootSix A 0 (x * y * θ y) 0 (θ (x * y * θ y))) *
        reeRootSeven A y (θ y) * reeRootZero A 0 x 0 (θ x) := by
  apply points_ext_mat
  have h := evalSMat_eq_of_matEq x (θ x) y (θ y)
    (M := matMul (smatR0 [] pV0) (smatR7 pV2))
    (N := matMul (matMul (matMul (matMul (matMul (matMul (matMul
      (smatR1 (pMon 0 1 1 0)) (smatR2 (pMon 1 0 1 0) (pMon 1 1 1 1)))
      (smatR3 (pMon 2 0 1 1))) (smatR4 (pMon 1 0 0 1) []))
      (smatR5 (pMon 0 1 1 1))) (smatR6 [] (pMon 1 0 1 1)))
      (smatR7 pV2)) (smatR0 [] pV0)) (by decide +kernel)
  simp only [evalSMat_mul, evalSMat_smatR0 θ hθ, evalSMat_smatR1 θ hθ, evalSMat_smatR2 θ hθ,
    evalSMat_smatR3 θ hθ, evalSMat_smatR4 θ hθ, evalSMat_smatR5 θ hθ, evalSMat_smatR6 θ hθ,
    evalSMat_smatR7 θ hθ, evalPoly4_pV, evalPoly4_pMon, pow_zero, pow_one, one_mul, mul_one,
    map_zero] at h
  simpa [Subgroup.coe_mul, Units.val_mul] using h

/-- Chevalley commutator between the `a`-component of `R₀` and `R₇`. -/
theorem reeRootZero_a_mul_reeRootSeven {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootZero A x 0 (θ x) 0 * reeRootSeven A y (θ y) =
      (reeRootOne A (x ^ 2 * θ x * y) (θ (x ^ 2 * θ x * y)) *
        reeRootTwo A (x * θ x * y) 0 (θ (x * θ x * y)) 0 *
        reeRootThree A (x ^ 2 * θ x ^ 2 * y * θ y) (θ (x ^ 2 * θ x ^ 2 * y * θ y)) *
        reeRootFour A 0 (x ^ 3 * θ x ^ 2 * y ^ 2 * θ y) 0
          (θ (x ^ 3 * θ x ^ 2 * y ^ 2 * θ y)) *
        reeRootFive A (x ^ 2 * θ x * y * θ y) (θ (x ^ 2 * θ x * y * θ y)) *
        reeRootSix A (x * y) (x * θ x * y * θ y)
          (θ (x * y)) (θ (x * θ x * y * θ y))) *
        reeRootSeven A y (θ y) * reeRootZero A x 0 (θ x) 0 := by
  apply points_ext_mat
  have h := evalSMat_eq_of_matEq x (θ x) y (θ y)
    (M := matMul (smatR0 pV0 []) (smatR7 pV2))
    (N := matMul (matMul (matMul (matMul (matMul (matMul (matMul
      (smatR1 (pMon 2 1 1 0)) (smatR2 (pMon 1 1 1 0) []))
      (smatR3 (pMon 2 2 1 1))) (smatR4 [] (pMon 3 2 2 1)))
      (smatR5 (pMon 2 1 1 1))) (smatR6 (pMon 1 0 1 0) (pMon 1 1 1 1)))
      (smatR7 pV2)) (smatR0 pV0 [])) (by decide +kernel)
  simp only [evalSMat_mul, evalSMat_smatR0 θ hθ, evalSMat_smatR1 θ hθ, evalSMat_smatR2 θ hθ,
    evalSMat_smatR3 θ hθ, evalSMat_smatR4 θ hθ, evalSMat_smatR5 θ hθ, evalSMat_smatR6 θ hθ,
    evalSMat_smatR7 θ hθ, evalPoly4_pV, evalPoly4_pMon, pow_zero, pow_one, mul_one, map_zero] at h
  simpa [Subgroup.coe_mul, Units.val_mul] using h

/-- Chevalley commutator between `R₁` and `R₇`. -/
theorem reeRootOne_mul_reeRootSeven {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootOne A x (θ x) * reeRootSeven A y (θ y) =
      (reeRootThree A (θ x * y) (θ (θ x * y)) *
        reeRootFive A (x * θ y) (θ (x * θ y))) *
        reeRootSeven A y (θ y) * reeRootOne A x (θ x) := by
  apply points_ext_mat
  have h := evalSMat_eq_of_matEq x (θ x) y (θ y)
    (M := matMul (smatR1 pV0) (smatR7 pV2))
    (N := matMul (matMul (matMul (smatR3 (pMon 0 1 1 0)) (smatR5 (pMon 1 0 0 1)))
      (smatR7 pV2)) (smatR1 pV0)) (by decide +kernel)
  simp only [evalSMat_mul, evalSMat_smatR1 θ hθ, evalSMat_smatR3 θ hθ, evalSMat_smatR5 θ hθ,
    evalSMat_smatR7 θ hθ, evalPoly4_pV, evalPoly4_pMon, pow_zero, pow_one, one_mul, mul_one] at h
  simpa [Subgroup.coe_mul, Units.val_mul] using h

/-- Chevalley commutator between the `b`-component of `R₂` and `R₇`. -/
theorem reeRootTwo_b_mul_reeRootSeven {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootTwo A 0 x 0 (θ x) * reeRootSeven A y (θ y) =
      reeRootFour A 0 (x * y) 0 (θ (x * y)) *
        reeRootSeven A y (θ y) * reeRootTwo A 0 x 0 (θ x) := by
  apply points_ext_mat
  have h := evalSMat_eq_of_matEq x (θ x) y (θ y)
    (M := matMul (smatR2 [] pV0) (smatR7 pV2))
    (N := matMul (matMul (smatR4 [] (pMon 1 0 1 0)) (smatR7 pV2)) (smatR2 [] pV0))
    (by decide +kernel)
  simp only [evalSMat_mul, evalSMat_smatR2 θ hθ, evalSMat_smatR4 θ hθ, evalSMat_smatR7 θ hθ,
    evalPoly4_pV, evalPoly4_pMon, pow_zero, pow_one, mul_one, map_zero] at h
  simpa [Subgroup.coe_mul, Units.val_mul] using h

/-- Chevalley commutator between the `a`-component of `R₂` and `R₇`. -/
theorem reeRootTwo_a_mul_reeRootSeven {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootTwo A x 0 (θ x) 0 * reeRootSeven A y (θ y) =
      (reeRootFive A (θ x * y) (θ (θ x * y)) *
        reeRootSix A 0 (x * θ y) 0 (θ (x * θ y))) *
        reeRootSeven A y (θ y) * reeRootTwo A x 0 (θ x) 0 := by
  apply points_ext_mat
  have h := evalSMat_eq_of_matEq x (θ x) y (θ y)
    (M := matMul (smatR2 pV0 []) (smatR7 pV2))
    (N := matMul (matMul (matMul (smatR5 (pMon 0 1 1 0)) (smatR6 [] (pMon 1 0 0 1)))
      (smatR7 pV2)) (smatR2 pV0 [])) (by decide +kernel)
  simp only [evalSMat_mul, evalSMat_smatR2 θ hθ, evalSMat_smatR5 θ hθ, evalSMat_smatR6 θ hθ,
    evalSMat_smatR7 θ hθ, evalPoly4_pV, evalPoly4_pMon, pow_zero, pow_one, one_mul, mul_one,
    map_zero] at h
  simpa [Subgroup.coe_mul, Units.val_mul] using h

/-- Chevalley commutator between the `a`-component of `R₄` and `R₇`. -/
theorem reeRootFour_a_mul_reeRootSeven {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (θ : A →+* A) (hθ : ∀ z : A, θ (θ z) = z ^ 2) (x y : A) :
    reeRootFour A x 0 (θ x) 0 * reeRootSeven A y (θ y) =
      reeRootSix A 0 (x * y) 0 (θ (x * y)) *
        reeRootSeven A y (θ y) * reeRootFour A x 0 (θ x) 0 := by
  apply points_ext_mat
  have h := evalSMat_eq_of_matEq x (θ x) y (θ y)
    (M := matMul (smatR4 pV0 []) (smatR7 pV2))
    (N := matMul (matMul (smatR6 [] (pMon 1 0 1 0)) (smatR7 pV2)) (smatR4 pV0 []))
    (by decide +kernel)
  simp only [evalSMat_mul, evalSMat_smatR4 θ hθ, evalSMat_smatR6 θ hθ, evalSMat_smatR7 θ hθ,
    evalPoly4_pV, evalPoly4_pMon, pow_zero, pow_one, mul_one, map_zero] at h
  simpa [Subgroup.coe_mul, Units.val_mul] using h

end NontrivialCommutators

end Configuration
end
