module

public import PaperLib.Geometry.GeneralizedPolygon.RankTwoSplit
public import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.Weyl.Basic
public import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.Root.Subgroup

import TauCeti.Algebra.Lie.F4.ShortRoot.Basic
import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.Weyl.Square
import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.Positive.BorelCandidate
import TauCeti.LinearAlgebra.RootSystem.DynkinType
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.KostantForm

/-!
# Ree–Tits `²F₄` Weyl Generators, Torus, and Positive Root Maps

Constructs the folded Weyl generators `reeWeylOne` (`w₁ w₂ w₁ w₂`), `reeWeylTwo` (`w₀ w₃`), the
diagonal torus `reeTorus`, and the eight positive Ree root maps `reeRootZero` through
`reeRootSeven` inside `TauCeti.F4ShortRoot.PrimeField.points A` over any commutative
`ZMod 2`-algebra `A`, together with the dihedral `D₁₆` relations, lower-triangular non-Borel
witnesses, torus normalizations, fundamental root group laws, and torus conjugations.

## Main declarations

- `Configuration.reeWeylOne`, `Configuration.reeWeylOne_def`, `Configuration.reeWeylTwo`,
  `Configuration.reeWeylTwo_def`, `Configuration.reeTorus`, `Configuration.reeTorus_def`:
  folded Weyl generators and diagonal torus in `TauCeti.F4ShortRoot.PrimeField.points A`.
- `Configuration.reeWeylOne_mul_self`, `Configuration.reeWeylOne_inv`,
  `Configuration.reeWeylTwo_mul_self`, `Configuration.reeWeylTwo_inv`,
  `Configuration.reeWeylOne_mul_two_pow_eight`,
  `Configuration.not_isUpperTriangular_reeWeyl_pow`,
  `Configuration.not_isUpperTriangular_reeWeyl_pow_mul_one`,
  `Configuration.isUpperTriangular_reeTorus`, `Configuration.reeWeylOne_conj_reeTorus`,
  `Configuration.reeWeylTwo_conj_reeTorus`: dihedral `D₁₆` relations, lower-triangular
  witnesses for all 15 non-identity Weyl elements, and torus normalizations.
- `Configuration.reeRootZero`, `Configuration.reeRootZero_def`,
  `Configuration.reeRootSeven`, `Configuration.reeRootSeven_def`,
  `Configuration.reeRootOne` through `Configuration.reeRootSix` (with `_def` lemmas),
  `Configuration.reeRootZero_zero`, `Configuration.reeRootZero_eq_mul_zero`,
  `Configuration.reeRootZero_mul`, `Configuration.reeRootZero_inv`,
  `Configuration.reeRootZero_entry_one_two`, `Configuration.reeRootZero_entry_one_three`,
  `Configuration.isUpperTriangular_reeRootZero`, `Configuration.reeTorus_conj_reeRootZero`,
  `Configuration.reeRootSeven_zero`, `Configuration.reeRootSeven_mul`,
  `Configuration.reeRootSeven_inv`, `Configuration.reeRootSeven_entry_zero_one`,
  `Configuration.isUpperTriangular_reeRootSeven`, `Configuration.reeTorus_conj_reeRootSeven`:
  the eight positive Ree root maps, fundamental group laws, entry projections, and torus actions.
-/

public section

namespace Configuration

open TauCeti TauCeti.F4ShortRoot.PrimeField
open Matrix Matrix.GeneralLinearGroup

section SparseCharTwoMatrices

private abbrev Mon4 := ℕ × ℕ × ℕ × ℕ

private abbrev Poly4 := List Mon4

private abbrev SRow := List (Fin 26 × Poly4)

private abbrev SMat := Fin 26 → SRow

private def monLt (m₁ m₂ : Mon4) : Bool :=
  if m₁.1 != m₂.1 then m₁.1 < m₂.1
  else if m₁.2.1 != m₂.2.1 then m₁.2.1 < m₂.2.1
  else if m₁.2.2.1 != m₂.2.2.1 then m₁.2.2.1 < m₂.2.2.1
  else m₁.2.2.2 < m₂.2.2.2

private def monMul (m₁ m₂ : Mon4) : Mon4 :=
  (m₁.1 + m₂.1, m₁.2.1 + m₂.2.1, m₁.2.2.1 + m₂.2.2.1, m₁.2.2.2 + m₂.2.2.2)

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

private def matMul (M N : SMat) : SMat := fun i ↦
  (M i).foldl (fun acc (k, p) ↦ rowAdd acc (rowScale p (N k))) []

private def pOne : Poly4 := [(0, 0, 0, 0)]

private def pV0 : Poly4 := [(1, 0, 0, 0)]

private def pV1 : Poly4 := [(0, 1, 0, 0)]

private def pV2 : Poly4 := [(0, 0, 1, 0)]

private def pV3 : Poly4 := [(0, 0, 0, 1)]

private def matId : SMat := fun i ↦ [(i, pOne)]

private def matEq (M N : SMat) : Bool :=
  (List.finRange 26).all fun i ↦ M i == N i

private def matIsUpper (M : SMat) : Bool :=
  (List.finRange 26).all fun i ↦ (M i).all fun (j, _) ↦ i.val ≤ j.val

private def rowGet (r : SRow) (j : Fin 26) : Poly4 :=
  r.foldl (fun acc (k, p) ↦ if k == j then addPoly4 acc p else acc) []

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
  simp only [evalMon4, monMul, pow_add]
  ring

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
    simp only [evalPoly4, List.map_cons, List.sum_cons]
    ring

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

private def evalRow {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) (r : SRow) (j : Fin 26) : A :=
  (r.map fun x ↦ if x.1 = j then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum

private def evalSMat {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) (M : SMat) :
    Matrix (Fin 26) (Fin 26) A :=
  Matrix.of fun i j ↦ evalRow v₀ v₁ v₂ v₃ (M i) j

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
        rw [evalPoly4_add]
        split_ifs <;> ring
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
    simp only [evalRow, List.map_cons, List.sum_cons]
    ring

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
        rw [ih, evalPoly4_mul]
        split_ifs <;> ring

private lemma evalRow_foldl_mul {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (N : SMat) (r acc : SRow) (j : Fin 26) :
    evalRow v₀ v₁ v₂ v₃
        (r.foldl (fun a (k, p) ↦ rowAdd a (rowScale p (N k))) acc) j =
      evalRow v₀ v₁ v₂ v₃ acc j +
        (r.map fun x ↦ evalPoly4 v₀ v₁ v₂ v₃ x.2 * evalRow v₀ v₁ v₂ v₃ (N x.1) j).sum := by
  induction r generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨k, p⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, evalRow_add, evalRow_scale]
    ring

private lemma evalSMat_mul {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (M N : SMat) :
    evalSMat v₀ v₁ v₂ v₃ (matMul M N) =
      evalSMat v₀ v₁ v₂ v₃ M * evalSMat v₀ v₁ v₂ v₃ N := by
  ext i j
  simp only [evalSMat, matMul, Matrix.of_apply, Matrix.mul_apply]
  rw [evalRow_foldl_mul]
  simp only [evalRow, List.map_nil, List.sum_nil, zero_add]
  have hrow : ∀ r : SRow,
      ∑ k : Fin 26,
          ((r.map fun x ↦ if x.1 = k then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum *
            evalRow v₀ v₁ v₂ v₃ (N k) j) =
        (r.map fun x ↦ evalPoly4 v₀ v₁ v₂ v₃ x.2 * evalRow v₀ v₁ v₂ v₃ (N x.1) j).sum := by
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
  exact (hrow (M i)).symm

private lemma evalSMat_id {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) :
    evalSMat v₀ v₁ v₂ v₃ matId = 1 := by
  ext i j
  simp [evalSMat, matId, evalRow, pOne, evalPoly4, evalMon4, Matrix.one_apply]

private lemma matEq_true {M N : SMat} (h : matEq M N = true) : M = N := by
  funext i
  exact beq_iff_eq.mp ((List.all_eq_true.mp h) i (List.mem_finRange i))

private lemma isUpperTriangular_evalSMat {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) {M : SMat}
    (h : matIsUpper M = true) : (evalSMat v₀ v₁ v₂ v₃ M).IsUpperTriangular := by
  intro i j hij
  simp only [evalSMat, Matrix.of_apply, evalRow]
  have hi := (List.all_eq_true.mp h) i (List.mem_finRange i)
  have hzero : ∀ x ∈ M i, (if x.1 = j then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0) = 0 := by
    intro x hx
    have hle : i.val ≤ x.1.val := by simpa using (List.all_eq_true.mp hi) x hx
    have hne : x.1 ≠ j := by intro heq; subst heq; exact absurd hij (not_lt.mpr hle)
    simp [hne]
  exact List.sum_eq_zero fun a ha ↦ by
    rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
    exact hzero x hx

private lemma evalRow_rowGet {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (r : SRow) (j : Fin 26) :
    evalPoly4 v₀ v₁ v₂ v₃ (rowGet r j) = evalRow v₀ v₁ v₂ v₃ r j := by
  have hfold : ∀ (l : SRow) (acc : Poly4),
      evalPoly4 v₀ v₁ v₂ v₃
          (l.foldl (fun a (k, p) ↦ if k == j then addPoly4 a p else a) acc) =
        evalPoly4 v₀ v₁ v₂ v₃ acc + evalRow v₀ v₁ v₂ v₃ l j := by
    intro l
    induction l with
    | nil => intro acc; simp [evalRow]
    | cons x xs ih =>
      rcases x with ⟨k, p⟩
      intro acc
      simp only [List.foldl_cons]
      change evalPoly4 v₀ v₁ v₂ v₃ _ =
        evalPoly4 v₀ v₁ v₂ v₃ acc +
          ((if k = j then evalPoly4 v₀ v₁ v₂ v₃ p else 0) + evalRow v₀ v₁ v₂ v₃ xs j)
      by_cases hk : k = j
      · subst hk
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [ih, evalPoly4_add]
        ring
      · have hbeq : (k == j) = false := beq_false_of_ne hk
        rw [hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte, hk, zero_add]
        rw [ih]
  simpa [rowGet, evalPoly4] using hfold r []

private def smatFromCols (entries : Fin 26 → List (Fin 26 × Poly4)) : SMat := fun i ↦
  (List.finRange 26).foldl (fun acc j ↦
    (entries j).foldl (fun acc' (r, p) ↦
      if r == i then rowAdd acc' [(j, p)] else acc') acc) []

private def smatRaise (i : Fin 4) (p : Poly4) : SMat :=
  smatFromCols fun b ↦
    let p2 := mulPoly4 p p
    [(b, pOne)] ++
      (if TauCeti.F4ShortRoot.raisingCoeff i b % 2 = 0 || p.isEmpty then []
       else [(TauCeti.F4ShortRoot.raisingTarget i b, p)]) ++
      (if TauCeti.F4ShortRoot.raisingDividedSquareCoeff i b % 2 = 0 || p2.isEmpty then []
       else [(TauCeti.F4ShortRoot.raisingDividedSquareTarget i b, p2)])

private def smatLower (i : Fin 4) (p : Poly4) : SMat :=
  smatFromCols fun b ↦
    let p2 := mulPoly4 p p
    [(b, pOne)] ++
      (if TauCeti.F4ShortRoot.loweringCoeff i b % 2 = 0 || p.isEmpty then []
       else [(TauCeti.F4ShortRoot.loweringTarget i b, p)]) ++
      (if TauCeti.F4ShortRoot.loweringDividedSquareCoeff i b % 2 = 0 || p2.isEmpty then []
       else [(TauCeti.F4ShortRoot.loweringDividedSquareTarget i b, p2)])

private lemma list_finRange_sum_ite {A : Type*} [AddCommMonoid A] (b : Fin 26) (c : A) :
    ((List.finRange 26).map fun j : Fin 26 ↦ if j = b then c else 0).sum = c := by
  have h : ((List.finRange 26).map fun j : Fin 26 ↦ if j = b then c else 0).sum =
      ∑ j : Fin 26, if j = b then c else 0 := rfl
  rw [h, Finset.sum_ite_eq']
  simp

private lemma evalRow_smatFromCols {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (entries : Fin 26 → List (Fin 26 × Poly4)) (a b : Fin 26) :
    evalSMat v₀ v₁ v₂ v₃ (smatFromCols entries) a b =
      ((entries b).map fun x ↦ if x.1 = a then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum := by
  have hinner : ∀ (l : List (Fin 26 × Poly4)) (j : Fin 26) (acc : SRow),
      evalRow v₀ v₁ v₂ v₃
          (l.foldl (fun acc' (r, p) ↦ if r == a then rowAdd acc' [(j, p)] else acc') acc) b =
        evalRow v₀ v₁ v₂ v₃ acc b +
          if j = b then (l.map fun x ↦ if x.1 = a then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum
          else 0 := by
    intro l j
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      rcases x with ⟨r, p⟩
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases hra : r = a
      · subst hra
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [ih, evalRow_add]
        simp only [evalRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        by_cases hjb : j = b
        · simp [hjb]; ring
        · simp [hjb]
      · have hbeq : (r == a) = false := beq_false_of_ne hra
        rw [hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte, hra, zero_add]
        rw [ih]
  have houter : ∀ (js : List (Fin 26)) (acc : SRow),
      evalRow v₀ v₁ v₂ v₃
          (js.foldl (fun acc j ↦
            (entries j).foldl (fun acc' (r, p) ↦
              if r == a then rowAdd acc' [(j, p)] else acc') acc) acc) b =
        evalRow v₀ v₁ v₂ v₃ acc b +
          (js.map fun j ↦
            if j = b then
              ((entries j).map fun x ↦ if x.1 = a then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum
            else 0).sum := by
    intro js
    induction js with
    | nil => intro acc; simp
    | cons j rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, hinner]
      ring
  simp only [evalSMat, Matrix.of_apply, smatFromCols]
  rw [houter]
  simp only [evalRow, List.map_nil, List.sum_nil, zero_add]
  have hfin : (List.finRange 26).map (fun j : Fin 26 ↦
      if j = b then
        ((entries j).map fun x ↦ if x.1 = a then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum
      else 0) =
      (List.finRange 26).map (fun j : Fin 26 ↦
        if j = b then
          ((entries b).map fun x ↦ if x.1 = a then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum
        else 0) := by
    refine List.map_congr_left fun j _ ↦ ?_
    split_ifs with hjb
    · subst hjb; rfl
    · rfl
  rw [hfin, list_finRange_sum_ite]

private lemma evalColTerm {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (a : Fin 26) (c : ℤ) (t : Fin 26) (q : Poly4) :
    ((if c % 2 = 0 || q.isEmpty then [] else [(t, q)]).map
        fun x ↦ if x.1 = a then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0).sum =
      evalPoly4 v₀ v₁ v₂ v₃ q * ((if a = t then c else 0 : ℤ) : A) := by
  by_cases hc : c % 2 = 0
  · simp only [hc, decide_true, Bool.true_or, ↓reduceIte, List.map_nil, List.sum_nil]
    split_ifs
    · rw [intCast_eq_mod_two]; simp [hc]
    · simp
  · by_cases hq : q.isEmpty = true
    · have hq' : q = [] := List.isEmpty_iff.mp hq
      simp [hc, hq', evalPoly4]
    · simp only [hc, decide_false, hq, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      by_cases hat : a = t
      · subst hat
        simp only [↓reduceIte, intCast_eq_mod_two, hc, mul_one]
      · simp [hat, Ne.symm hat]

private lemma evalColDiag {A : Type*} [CommRing A]
    (v₀ v₁ v₂ v₃ : A) (a b : Fin 26) :
    (([(b, pOne)].map fun x ↦ if x.1 = a then evalPoly4 v₀ v₁ v₂ v₃ x.2 else 0)).sum =
      if a = b then 1 else 0 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pOne, evalPoly4,
    evalMon4, pow_zero, mul_one]
  by_cases hab : a = b <;> simp [hab, eq_comm]

private lemma evalSMat_smatRaise {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (i : Fin 4) (p : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatRaise i p) =
      ((rootSubgroupPoints (.inl i) A (Multiplicative.ofAdd (evalPoly4 v₀ v₁ v₂ v₃ p)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  ext a b
  dsimp only [smatRaise]
  rw [evalRow_smatFromCols, coe_rootSubgroupPoints, TauCeti.F4ShortRoot.coe_rootSubgroupPoints_inl]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, toAdd_ofAdd, List.map_append, List.sum_append,
    TauCeti.F4ShortRoot.raisingMatrix_apply, TauCeti.F4ShortRoot.raisingDividedSquareMatrix_apply]
  rw [evalColDiag, evalColTerm, evalColTerm, evalPoly4_mul, ← sq]

private lemma evalSMat_smatLower {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (i : Fin 4) (p : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatLower i p) =
      ((rootSubgroupPoints (.inr i) A (Multiplicative.ofAdd (evalPoly4 v₀ v₁ v₂ v₃ p)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  ext a b
  dsimp only [smatLower]
  rw [evalRow_smatFromCols, coe_rootSubgroupPoints, TauCeti.F4ShortRoot.coe_rootSubgroupPoints_inr]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, toAdd_ofAdd, List.map_append, List.sum_append,
    TauCeti.F4ShortRoot.loweringMatrix_apply, TauCeti.F4ShortRoot.loweringDividedSquareMatrix_apply]
  rw [evalColDiag, evalColTerm, evalColTerm, evalPoly4_mul, ← sq]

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

private lemma points_ext_mat {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    {g₁ g₂ : points A}
    (h : ((g₁ : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) =
      ((g₂ : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A)) :
    g₁ = g₂ :=
  Subtype.ext (Units.ext h)

end SparseCharTwoMatrices

section WeylGeneratorsAndTorus

/-- First folded `²F₄` Weyl generator `w₁ w₂ w₁ w₂` inside
`TauCeti.F4ShortRoot.PrimeField.points A`. -/
noncomputable def reeWeylOne (A : Type*) [CommRing A] [Algebra (ZMod 2) A] : points A :=
  weylWordPoint [1, 2, 1, 2] A

/-- Definitional unfolding of `Configuration.reeWeylOne`. -/
lemma reeWeylOne_def (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    reeWeylOne A = weylWordPoint [1, 2, 1, 2] A := by rfl

/-- Second folded `²F₄` Weyl generator `w₀ w₃` inside
`TauCeti.F4ShortRoot.PrimeField.points A`. -/
noncomputable def reeWeylTwo (A : Type*) [CommRing A] [Algebra (ZMod 2) A] : points A :=
  weylWordPoint [0, 3] A

/-- Definitional unfolding of `Configuration.reeWeylTwo`. -/
lemma reeWeylTwo_def (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    reeWeylTwo A = weylWordPoint [0, 3] A := by rfl

/-- Diagonal torus element `weightTorusPoints A ![tu, tv, v, u]` inside
`TauCeti.F4ShortRoot.PrimeField.points A`. -/
noncomputable def reeTorus (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (u v tu tv : Aˣ) : points A :=
  weightTorusPoints A ![tu, tv, v, u]

/-- Definitional unfolding of `Configuration.reeTorus`. -/
lemma reeTorus_def (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (u v tu tv : Aˣ) :
    reeTorus A u v tu tv = weightTorusPoints A ![tu, tv, v, u] := by rfl

private def smatWeylOne : SMat :=
  matMul (matMul (smatSimpleWeyl 1) (smatSimpleWeyl 2))
    (matMul (smatSimpleWeyl 1) (smatSimpleWeyl 2))

private def smatWeylTwo : SMat :=
  matMul (smatSimpleWeyl 0) (smatSimpleWeyl 3)

private lemma evalSMat_smatWeylOne {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) :
    evalSMat v₀ v₁ v₂ v₃ smatWeylOne =
      ((reeWeylOne A : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  simp only [smatWeylOne, evalSMat_mul, evalSMat_smatSimpleWeyl, reeWeylOne,
    weylWordPoint_cons, weylWordPoint_nil, mul_one, Subgroup.coe_mul, Units.val_mul, mul_assoc]

private lemma evalSMat_smatWeylTwo {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) :
    evalSMat v₀ v₁ v₂ v₃ smatWeylTwo =
      ((reeWeylTwo A : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  simp only [smatWeylTwo, evalSMat_mul, evalSMat_smatSimpleWeyl, reeWeylTwo,
    weylWordPoint_cons, weylWordPoint_nil, mul_one, Subgroup.coe_mul, Units.val_mul]

private def smatWeylProd : SMat := matMul smatWeylOne smatWeylTwo

private def smatPow (M : SMat) : ℕ → SMat
  | 0 => matId
  | n + 1 => matMul (smatPow M n) M

private lemma evalSMat_smatPow {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (M : SMat) (n : ℕ) :
    evalSMat v₀ v₁ v₂ v₃ (smatPow M n) = (evalSMat v₀ v₁ v₂ v₃ M) ^ n := by
  induction n with
  | zero => simp [smatPow, evalSMat_id]
  | succ k ih => rw [smatPow, evalSMat_mul, ih, pow_succ]

private lemma smatWeylOne_sq_check : matEq (matMul smatWeylOne smatWeylOne) matId = true := by
  decide +kernel

private lemma smatWeylTwo_sq_check : matEq (matMul smatWeylTwo smatWeylTwo) matId = true := by
  decide +kernel

private lemma smatWeylProd_pow8_check : matEq (smatPow smatWeylProd 8) matId = true := by
  decide +kernel

/-- The first folded Weyl generator `reeWeylOne` is an involution. -/
@[simp] theorem reeWeylOne_mul_self (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    reeWeylOne A * reeWeylOne A = 1 := by
  apply points_ext_mat
  have h := congrArg (evalSMat (0 : A) 0 0 0) (matEq_true smatWeylOne_sq_check)
  simpa [evalSMat_mul, evalSMat_smatWeylOne, evalSMat_id] using h

/-- Inverse of `reeWeylOne`. -/
@[simp] theorem reeWeylOne_inv (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    (reeWeylOne A)⁻¹ = reeWeylOne A :=
  inv_eq_of_mul_eq_one_right (reeWeylOne_mul_self A)

/-- The second folded Weyl generator `reeWeylTwo` is an involution. -/
@[simp] theorem reeWeylTwo_mul_self (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    reeWeylTwo A * reeWeylTwo A = 1 := by
  apply points_ext_mat
  have h := congrArg (evalSMat (0 : A) 0 0 0) (matEq_true smatWeylTwo_sq_check)
  simpa [evalSMat_mul, evalSMat_smatWeylTwo, evalSMat_id] using h

/-- Inverse of `reeWeylTwo`. -/
@[simp] theorem reeWeylTwo_inv (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    (reeWeylTwo A)⁻¹ = reeWeylTwo A :=
  inv_eq_of_mul_eq_one_right (reeWeylTwo_mul_self A)

/-- The product `reeWeylOne * reeWeylTwo` has eighth power `1`. -/
theorem reeWeylOne_mul_two_pow_eight (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    (reeWeylOne A * reeWeylTwo A) ^ 8 = 1 := by
  apply points_ext_mat
  have h := congrArg (evalSMat (0 : A) 0 0 0) (matEq_true smatWeylProd_pow8_check)
  simpa [evalSMat_smatPow, smatWeylProd, evalSMat_mul, evalSMat_smatWeylOne,
    evalSMat_smatWeylTwo, evalSMat_id] using h

private def lowerWitnessPow (k : ℕ) : Fin 26 × Fin 26 :=
  match k with
  | 1 => (3, 2)
  | 2 => (5, 1)
  | 3 => (10, 4)
  | 4 => (14, 11)
  | 5 => (9, 5)
  | 6 => (4, 3)
  | _ => (1, 0)

private def lowerWitnessPowMulOne (k : ℕ) : Fin 26 × Fin 26 :=
  match k with
  | 0 => (3, 2)
  | 1 => (5, 0)
  | 2 => (10, 3)
  | 3 => (13, 12)
  | 4 => (15, 4)
  | 5 => (9, 1)
  | 6 => (4, 2)
  | _ => (1, 0)

private lemma lowerWitnessPow_check :
    ([1, 2, 3, 4, 5, 6, 7] : List ℕ).all (fun k ↦
      let p := lowerWitnessPow k
      (p.2.val < p.1.val) && (rowGet (smatPow smatWeylProd k p.1) p.2 == pOne)) = true := by
  decide +kernel

private lemma lowerWitnessPowMulOne_check :
    ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ).all (fun k ↦
      let p := lowerWitnessPowMulOne k
      (p.2.val < p.1.val) &&
        (rowGet (matMul (smatPow smatWeylProd k) smatWeylOne p.1) p.2 == pOne)) = true := by
  decide +kernel

/-- Every proper positive power `(reeWeylOne * reeWeylTwo)^k` (`1 ≤ k ≤ 7`) is not upper
triangular over any nontrivial `ZMod 2`-algebra. -/
theorem not_isUpperTriangular_reeWeyl_pow {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [Nontrivial A] {k : ℕ} (hk0 : 0 < k) (hk8 : k < 8) :
    ¬(((reeWeylOne A * reeWeylTwo A) ^ k : GL (Fin 26) A) :
        Matrix (Fin 26) (Fin 26) A).IsUpperTriangular := by
  intro hup
  have hmem : k ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ) := by
    interval_cases k <;> simp
  have hchk := (List.all_eq_true.mp lowerWitnessPow_check) k hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨hlt, hentry⟩
  have hzero : (((reeWeylOne A * reeWeylTwo A) ^ k : GL (Fin 26) A) :
      Matrix (Fin 26) (Fin 26) A) (lowerWitnessPow k).1 (lowerWitnessPow k).2 = 0 :=
    hup hlt
  have hone : (((reeWeylOne A * reeWeylTwo A) ^ k : GL (Fin 26) A) :
      Matrix (Fin 26) (Fin 26) A) (lowerWitnessPow k).1 (lowerWitnessPow k).2 = 1 := by
    have hev : evalSMat (0 : A) 0 0 0 (smatPow smatWeylProd k) =
        (((reeWeylOne A * reeWeylTwo A) ^ k : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
      simp [evalSMat_smatPow, smatWeylProd, evalSMat_mul, evalSMat_smatWeylOne,
        evalSMat_smatWeylTwo]
    rw [← hev, evalSMat, Matrix.of_apply, ← evalRow_rowGet, hentry]
    simp [pOne, evalPoly4, evalMon4]
  exact one_ne_zero (hone.symm.trans hzero)

/-- Every reflection `(reeWeylOne * reeWeylTwo)^k * reeWeylOne` (`0 ≤ k ≤ 7`) is not upper
triangular over any nontrivial `ZMod 2`-algebra. -/
theorem not_isUpperTriangular_reeWeyl_pow_mul_one {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [Nontrivial A] {k : ℕ} (hk8 : k < 8) :
    ¬((((reeWeylOne A * reeWeylTwo A) ^ k * reeWeylOne A : GL (Fin 26) A) :
        Matrix (Fin 26) (Fin 26) A)).IsUpperTriangular := by
  intro hup
  have hmem : k ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ) := by
    interval_cases k <;> simp
  have hchk := (List.all_eq_true.mp lowerWitnessPowMulOne_check) k hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨hlt, hentry⟩
  have hzero : ((((reeWeylOne A * reeWeylTwo A) ^ k * reeWeylOne A : GL (Fin 26) A) :
      Matrix (Fin 26) (Fin 26) A)) (lowerWitnessPowMulOne k).1 (lowerWitnessPowMulOne k).2 = 0 :=
    hup hlt
  have hone : ((((reeWeylOne A * reeWeylTwo A) ^ k * reeWeylOne A : GL (Fin 26) A) :
      Matrix (Fin 26) (Fin 26) A)) (lowerWitnessPowMulOne k).1 (lowerWitnessPowMulOne k).2 = 1 := by
    have hev : evalSMat (0 : A) 0 0 0 (matMul (smatPow smatWeylProd k) smatWeylOne) =
        (((reeWeylOne A * reeWeylTwo A) ^ k * reeWeylOne A : GL (Fin 26) A) :
          Matrix (Fin 26) (Fin 26) A) := by
      simp [evalSMat_mul, evalSMat_smatPow, smatWeylProd, evalSMat_smatWeylOne,
        evalSMat_smatWeylTwo]
    rw [← hev, evalSMat, Matrix.of_apply, ← evalRow_rowGet, hentry]
    simp [pOne, evalPoly4, evalMon4]
  exact one_ne_zero (hone.symm.trans hzero)

/-- Every `reeTorus` matrix is upper triangular (in fact diagonal). -/
theorem isUpperTriangular_reeTorus (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (u v tu tv : Aˣ) :
    ((reeTorus A u v tu tv : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A).IsUpperTriangular :=
  isUpperTriangular_weightTorusPoints A ![tu, tv, v, u]

private lemma geckReflect_cartan {A : Type*} [CommRing A] (i j : Fin 4) (s : Fin 4 → Aˣ) :
    TauCeti.DynkinType.F4.geckSimpleReflectionTorusPoint TauCeti.DynkinType.valid_F4 i A s j =
      if j = i then s j * (TauCeti.torusCharacter s (CartanMatrix.F₄ i))⁻¹ else s j := by
  let i' : Fin TauCeti.DynkinType.F4.rank := i
  let j' : Fin TauCeti.DynkinType.F4.rank := j
  let s' : Fin TauCeti.DynkinType.F4.rank → Aˣ := s
  let row : Fin TauCeti.DynkinType.F4.rank → ℤ := CartanMatrix.F₄ i'
  have hfun : TauCeti.DynkinType.F4.geckSimpleReflectionTorusPoint
      TauCeti.DynkinType.valid_F4 i' A s' =
      s' * Pi.mulSingle i' (TauCeti.torusCharacter s' row)⁻¹ := by
    rw [TauCeti.DynkinType.geckSimpleReflectionTorusPoint_def,
      ← TauCeti.DynkinType.rootGeneratorWeight_inl_eq_root_simpleIndex]
    have hwt : TauCeti.DynkinType.F4.rootGeneratorWeight TauCeti.DynkinType.valid_F4 (.inl i') =
        row := by
      ext k
      rw [TauCeti.DynkinType.rootGeneratorWeight_inl, TauCeti.DynkinType.cartanMatrix_F4]
    rw [hwt]
    exact TauCeti.weylReflectTorusPoint_apply row i' s'
  have hpt : (TauCeti.DynkinType.F4.geckSimpleReflectionTorusPoint
      TauCeti.DynkinType.valid_F4 i A) s j =
      s j * Pi.mulSingle (M := fun _ : Fin 4 ↦ Aˣ) i
        (TauCeti.torusCharacter s (CartanMatrix.F₄ i))⁻¹ j :=
    congrFun hfun j'
  rw [hpt]
  by_cases hji : j = i
  · subst hji; simp [Pi.mulSingle_eq_same]
  · simp [hji]

private lemma commGroup_eq_of_additive {G : Type*} {a b : G}
    (h : Additive.ofMul a = Additive.ofMul b) : a = b :=
  Additive.ofMul.injective h

private lemma fin4_ext {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  funext j; fin_cases j <;> assumption

private lemma geckReflect_step0 {A : Type*} [CommRing A] (s : Fin 4 → Aˣ) :
    TauCeti.DynkinType.F4.geckSimpleReflectionTorusPoint
        TauCeti.DynkinType.valid_F4 (0 : Fin 4) A s =
      ![(s 0)⁻¹ * s 1, s 1, s 2, s 3] := by
  have hrow : CartanMatrix.F₄ 0 = ![2, -1, 0, 0] := by decide
  refine fin4_ext ?_ (by rw [geckReflect_cartan]; simp) (by rw [geckReflect_cartan]; simp)
    (by rw [geckReflect_cartan]; simp)
  rw [geckReflect_cartan, hrow]
  apply commGroup_eq_of_additive
  simp only [↓reduceIte, TauCeti.torusCharacter_def, Fin.prod_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ofMul_mul, ofMul_inv, ofMul_zpow,
    zero_zsmul]
  abel

private lemma geckReflect_step1 {A : Type*} [CommRing A] (s : Fin 4 → Aˣ) :
    TauCeti.DynkinType.F4.geckSimpleReflectionTorusPoint
        TauCeti.DynkinType.valid_F4 (1 : Fin 4) A s =
      ![s 0, (s 1)⁻¹ * s 0 * s 2 ^ 2, s 2, s 3] := by
  have hrow : CartanMatrix.F₄ 1 = ![-1, 2, -2, 0] := by decide
  refine fin4_ext (by rw [geckReflect_cartan]; simp) ?_ (by rw [geckReflect_cartan]; simp)
    (by rw [geckReflect_cartan]; simp)
  rw [geckReflect_cartan, hrow]
  apply commGroup_eq_of_additive
  simp only [↓reduceIte, TauCeti.torusCharacter_def, Fin.prod_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ofMul_mul, ofMul_inv, ofMul_pow,
    ofMul_zpow, zero_zsmul]
  abel

private lemma geckReflect_step2 {A : Type*} [CommRing A] (s : Fin 4 → Aˣ) :
    TauCeti.DynkinType.F4.geckSimpleReflectionTorusPoint
        TauCeti.DynkinType.valid_F4 (2 : Fin 4) A s =
      ![s 0, s 1, (s 2)⁻¹ * s 1 * s 3, s 3] := by
  have hrow : CartanMatrix.F₄ 2 = ![0, -1, 2, -1] := by decide
  refine fin4_ext (by rw [geckReflect_cartan]; simp) (by rw [geckReflect_cartan]; simp) ?_
    (by rw [geckReflect_cartan]; simp)
  rw [geckReflect_cartan, hrow]
  apply commGroup_eq_of_additive
  simp only [↓reduceIte, TauCeti.torusCharacter_def, Fin.prod_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ofMul_mul, ofMul_inv, ofMul_zpow,
    zero_zsmul]
  abel

private lemma geckReflect_step3 {A : Type*} [CommRing A] (s : Fin 4 → Aˣ) :
    TauCeti.DynkinType.F4.geckSimpleReflectionTorusPoint
        TauCeti.DynkinType.valid_F4 (3 : Fin 4) A s =
      ![s 0, s 1, s 2, (s 3)⁻¹ * s 2] := by
  have hrow : CartanMatrix.F₄ 3 = ![0, 0, -1, 2] := by decide
  refine fin4_ext (by rw [geckReflect_cartan]; simp) (by rw [geckReflect_cartan]; simp)
    (by rw [geckReflect_cartan]; simp) ?_
  rw [geckReflect_cartan, hrow]
  apply commGroup_eq_of_additive
  simp only [↓reduceIte, TauCeti.torusCharacter_def, Fin.prod_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ofMul_mul, ofMul_inv, ofMul_zpow,
    zero_zsmul]
  abel

private lemma geckWeylWord_reeOne {A : Type*} [CommRing A] (s : Fin 4 → Aˣ) :
    (TauCeti.DynkinType.F4.geckWeylWordTorusAction
        TauCeti.DynkinType.valid_F4 ([1, 2, 1, 2] : List (Fin 4)) A) s =
      TauCeti.DynkinType.F4.geckSimpleReflectionTorusPoint TauCeti.DynkinType.valid_F4 (1 : Fin 4) A
        (TauCeti.DynkinType.F4.geckSimpleReflectionTorusPoint
          TauCeti.DynkinType.valid_F4 (2 : Fin 4) A
          (TauCeti.DynkinType.F4.geckSimpleReflectionTorusPoint
            TauCeti.DynkinType.valid_F4 (1 : Fin 4) A
            (TauCeti.DynkinType.F4.geckSimpleReflectionTorusPoint
              TauCeti.DynkinType.valid_F4 (2 : Fin 4) A s))) := by
  let r1 : Fin TauCeti.DynkinType.F4.rank := (1 : Fin 4)
  let r2 : Fin TauCeti.DynkinType.F4.rank := (2 : Fin 4)
  let s' : Fin TauCeti.DynkinType.F4.rank → Aˣ := s
  change (TauCeti.DynkinType.F4.geckWeylWordTorusAction
    TauCeti.DynkinType.valid_F4 [r1, r2, r1, r2] A) s' = _
  simp only [TauCeti.DynkinType.F4.geckWeylWordTorusAction_cons,
    TauCeti.DynkinType.F4.geckWeylWordTorusAction_nil, MonoidHom.comp_apply, MonoidHom.id_apply]
  rfl

private lemma geckWeylWord_reeTwo {A : Type*} [CommRing A] (s : Fin 4 → Aˣ) :
    (TauCeti.DynkinType.F4.geckWeylWordTorusAction
        TauCeti.DynkinType.valid_F4 ([0, 3] : List (Fin 4)) A) s =
      TauCeti.DynkinType.F4.geckSimpleReflectionTorusPoint TauCeti.DynkinType.valid_F4 (0 : Fin 4) A
        (TauCeti.DynkinType.F4.geckSimpleReflectionTorusPoint
          TauCeti.DynkinType.valid_F4 (3 : Fin 4) A s) := by
  let r0 : Fin TauCeti.DynkinType.F4.rank := (0 : Fin 4)
  let r3 : Fin TauCeti.DynkinType.F4.rank := (3 : Fin 4)
  let s' : Fin TauCeti.DynkinType.F4.rank → Aˣ := s
  change (TauCeti.DynkinType.F4.geckWeylWordTorusAction
    TauCeti.DynkinType.valid_F4 [r0, r3] A) s' = _
  simp only [TauCeti.DynkinType.F4.geckWeylWordTorusAction_cons,
    TauCeti.DynkinType.F4.geckWeylWordTorusAction_nil, MonoidHom.comp_apply, MonoidHom.id_apply]
  rfl

/-- Conjugation action of `reeWeylOne` on `reeTorus`. -/
theorem reeWeylOne_conj_reeTorus (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (u v tu tv : Aˣ) :
    reeWeylOne A * reeTorus A u v tu tv * reeWeylOne A =
      reeTorus A u (tu * u ^ 2 * v⁻¹) tu (tu ^ 2 * u ^ 2 * tv⁻¹) := by
  conv_lhs => arg 2; rw [← reeWeylOne_inv A]
  rw [reeWeylOne, reeTorus, reeTorus, weylWordPoint_conj_weightTorusPoints]
  congr 1
  refine (geckWeylWord_reeOne ![tu, tv, v, u]).trans ?_
  rw [geckReflect_step2, geckReflect_step1, geckReflect_step2, geckReflect_step1]
  refine fin4_ext rfl ?_ ?_ rfl <;>
    (apply commGroup_eq_of_additive;
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ofMul_mul, ofMul_inv,
        ofMul_pow];
      abel)

/-- Conjugation action of `reeWeylTwo` on `reeTorus`. -/
theorem reeWeylTwo_conj_reeTorus (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (u v tu tv : Aˣ) :
    reeWeylTwo A * reeTorus A u v tu tv * reeWeylTwo A =
      reeTorus A (v * u⁻¹) v (tv * tu⁻¹) tv := by
  conv_lhs => arg 2; rw [← reeWeylTwo_inv A]
  rw [reeWeylTwo, reeTorus, reeTorus, weylWordPoint_conj_weightTorusPoints]
  congr 1
  refine (geckWeylWord_reeTwo ![tu, tv, v, u]).trans ?_
  rw [geckReflect_step3, geckReflect_step0]
  refine fin4_ext ?_ rfl rfl ?_ <;>
    (apply commGroup_eq_of_additive;
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ofMul_mul, ofMul_inv];
      abel)

end WeylGeneratorsAndTorus

section RootMaps

/-- Fundamental Suzuki-type positive root map `R₀(a, b, ta, tb)` inside
`TauCeti.F4ShortRoot.PrimeField.points A`. -/
noncomputable def reeRootZero (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (a b ta tb : A) : points A :=
  rootSubgroupPoints (.inl 2) A (Multiplicative.ofAdd a) *
    rootSubgroupPoints (.inl 1) A (Multiplicative.ofAdd ta) *
    weylRootSubgroupPoints [1] 2 A (Multiplicative.ofAdd (a * ta + b)) *
    weylRootSubgroupPoints [2] 1 A (Multiplicative.ofAdd tb)

/-- Definitional unfolding of `Configuration.reeRootZero`. -/
lemma reeRootZero_def (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (a b ta tb : A) :
    reeRootZero A a b ta tb =
      rootSubgroupPoints (.inl 2) A (Multiplicative.ofAdd a) *
        rootSubgroupPoints (.inl 1) A (Multiplicative.ofAdd ta) *
        weylRootSubgroupPoints [1] 2 A (Multiplicative.ofAdd (a * ta + b)) *
        weylRootSubgroupPoints [2] 1 A (Multiplicative.ofAdd tb) := by rfl

/-- Fundamental additive positive root map `R₇(t, tt) = x₀(tt) * x₃(t)` inside
`TauCeti.F4ShortRoot.PrimeField.points A`. -/
noncomputable def reeRootSeven (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (t tt : A) : points A :=
  rootSubgroupPoints (.inl 0) A (Multiplicative.ofAdd tt) *
    rootSubgroupPoints (.inl 3) A (Multiplicative.ofAdd t)

/-- Definitional unfolding of `Configuration.reeRootSeven`. -/
lemma reeRootSeven_def (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (t tt : A) :
    reeRootSeven A t tt =
      rootSubgroupPoints (.inl 0) A (Multiplicative.ofAdd tt) *
        rootSubgroupPoints (.inl 3) A (Multiplicative.ofAdd t) := by rfl

/-- Positive Ree root map `R₁ = n₁ R₇ n₁`. -/
noncomputable def reeRootOne (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (t tt : A) : points A :=
  reeWeylOne A * reeRootSeven A t tt * reeWeylOne A

/-- Definitional unfolding of `Configuration.reeRootOne`. -/
lemma reeRootOne_def (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (t tt : A) :
    reeRootOne A t tt = reeWeylOne A * reeRootSeven A t tt * reeWeylOne A := by rfl

/-- Positive Ree root map `R₆ = n₂ R₀ n₂`. -/
noncomputable def reeRootSix (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (a b ta tb : A) : points A :=
  reeWeylTwo A * reeRootZero A a b ta tb * reeWeylTwo A

/-- Definitional unfolding of `Configuration.reeRootSix`. -/
lemma reeRootSix_def (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (a b ta tb : A) :
    reeRootSix A a b ta tb = reeWeylTwo A * reeRootZero A a b ta tb * reeWeylTwo A := by rfl

/-- Positive Ree root map `R₅ = n₂ R₁ n₂`. -/
noncomputable def reeRootFive (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (t tt : A) : points A :=
  reeWeylTwo A * reeRootOne A t tt * reeWeylTwo A

/-- Definitional unfolding of `Configuration.reeRootFive`. -/
lemma reeRootFive_def (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (t tt : A) :
    reeRootFive A t tt = reeWeylTwo A * reeRootOne A t tt * reeWeylTwo A := by rfl

/-- Positive Ree root map `R₂ = n₁ R₆ n₁`. -/
noncomputable def reeRootTwo (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (a b ta tb : A) : points A :=
  reeWeylOne A * reeRootSix A a b ta tb * reeWeylOne A

/-- Definitional unfolding of `Configuration.reeRootTwo`. -/
lemma reeRootTwo_def (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (a b ta tb : A) :
    reeRootTwo A a b ta tb = reeWeylOne A * reeRootSix A a b ta tb * reeWeylOne A := by rfl

/-- Positive Ree root map `R₃ = n₁ R₅ n₁`. -/
noncomputable def reeRootThree (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (t tt : A) : points A :=
  reeWeylOne A * reeRootFive A t tt * reeWeylOne A

/-- Definitional unfolding of `Configuration.reeRootThree`. -/
lemma reeRootThree_def (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (t tt : A) :
    reeRootThree A t tt = reeWeylOne A * reeRootFive A t tt * reeWeylOne A := by rfl

/-- Positive Ree root map `R₄ = n₂ R₂ n₂`. -/
noncomputable def reeRootFour (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (a b ta tb : A) : points A :=
  reeWeylTwo A * reeRootTwo A a b ta tb * reeWeylTwo A

/-- Definitional unfolding of `Configuration.reeRootFour`. -/
lemma reeRootFour_def (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (a b ta tb : A) :
    reeRootFour A a b ta tb = reeWeylTwo A * reeRootTwo A a b ta tb * reeWeylTwo A := by rfl

private def smatWeylRoot12 (p : Poly4) : SMat :=
  matMul (matMul (smatSimpleWeyl 1) (smatRaise 2 p)) (smatSimpleWeyl 1)

private def smatWeylRoot21 (p : Poly4) : SMat :=
  matMul (matMul (smatSimpleWeyl 2) (smatRaise 1 p)) (smatSimpleWeyl 2)

private lemma evalSMat_smatWeylRoot12 {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (p : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatWeylRoot12 p) =
      ((weylRootSubgroupPoints [1] 2 A (Multiplicative.ofAdd (evalPoly4 v₀ v₁ v₂ v₃ p)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  simp only [smatWeylRoot12, evalSMat_mul, evalSMat_smatSimpleWeyl, evalSMat_smatRaise,
    weylRootSubgroupPoints_cons, weylRootSubgroupPoints_nil, simpleWeylPoint_inv,
    Subgroup.coe_mul, Units.val_mul]

private lemma evalSMat_smatWeylRoot21 {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (p : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatWeylRoot21 p) =
      ((weylRootSubgroupPoints [2] 1 A (Multiplicative.ofAdd (evalPoly4 v₀ v₁ v₂ v₃ p)) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  simp only [smatWeylRoot21, evalSMat_mul, evalSMat_smatSimpleWeyl, evalSMat_smatRaise,
    weylRootSubgroupPoints_cons, weylRootSubgroupPoints_nil, simpleWeylPoint_inv,
    Subgroup.coe_mul, Units.val_mul]

private def smatRootZero (pa pb pta ptb : Poly4) : SMat :=
  matMul (matMul (matMul (smatRaise 2 pa) (smatRaise 1 pta))
    (smatWeylRoot12 (addPoly4 (mulPoly4 pa pta) pb)))
    (smatWeylRoot21 ptb)

private def smatRootSeven (pt ptt : Poly4) : SMat :=
  matMul (smatRaise 0 ptt) (smatRaise 3 pt)

private lemma evalSMat_smatRootZero {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (pa pb pta ptb : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatRootZero pa pb pta ptb) =
      ((reeRootZero A (evalPoly4 v₀ v₁ v₂ v₃ pa) (evalPoly4 v₀ v₁ v₂ v₃ pb)
          (evalPoly4 v₀ v₁ v₂ v₃ pta) (evalPoly4 v₀ v₁ v₂ v₃ ptb) : GL (Fin 26) A) :
        Matrix (Fin 26) (Fin 26) A) := by
  simp only [smatRootZero, evalSMat_mul, evalSMat_smatRaise, evalSMat_smatWeylRoot12,
    evalSMat_smatWeylRoot21, evalPoly4_add, evalPoly4_mul, reeRootZero,
    Subgroup.coe_mul, Units.val_mul]

private lemma evalSMat_smatRootSeven {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (v₀ v₁ v₂ v₃ : A) (pt ptt : Poly4) :
    evalSMat v₀ v₁ v₂ v₃ (smatRootSeven pt ptt) =
      ((reeRootSeven A (evalPoly4 v₀ v₁ v₂ v₃ pt) (evalPoly4 v₀ v₁ v₂ v₃ ptt) :
        GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) := by
  simp only [smatRootSeven, evalSMat_mul, evalSMat_smatRaise, reeRootSeven,
    Subgroup.coe_mul, Units.val_mul]

/-- `reeRootZero` at zero parameters is the identity. -/
@[simp] theorem reeRootZero_zero (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    reeRootZero A 0 0 0 0 = 1 := by
  simp [reeRootZero]

private lemma smatRootZero_isUpper_check :
    matIsUpper (smatRootZero pV0 pV1 pV2 pV3) = true := by decide +kernel

private lemma smatRootZero_entry12_check :
    rowGet (smatRootZero pV0 pV1 pV2 pV3 1) 2 == pV0 := by decide +kernel

private lemma smatRootZero_entry13_check :
    rowGet (smatRootZero pV0 pV1 pV2 pV3 1) 3 == pV1 := by decide +kernel

private lemma smatRootZero_mul_left_check :
    matEq (matMul (smatRootZero pV0 [] pV2 []) (smatRootZero [] pV1 [] pV3))
      (smatRootZero pV0 pV1 pV2 pV3) = true := by decide +kernel

private lemma smatRootZero_comm_0b_check :
    matEq (matMul (smatRootZero [] pV0 [] pV1) (smatRootZero pV2 [] pV3 []))
      (matMul (smatRootZero pV2 [] pV3 []) (smatRootZero [] pV0 [] pV1)) = true := by
  decide +kernel

private lemma smatRootZero_mul_0b_check :
    matEq (matMul (smatRootZero [] pV0 [] pV1) (smatRootZero [] pV2 [] pV3))
      (smatRootZero [] (addPoly4 pV0 pV2) [] (addPoly4 pV1 pV3)) = true := by
  decide +kernel

private lemma smatRootZero_mul_a0_check :
    matEq (matMul (smatRootZero pV0 [] pV1 []) (smatRootZero pV2 [] pV3 []))
      (smatRootZero (addPoly4 pV0 pV2) (mulPoly4 pV0 pV3)
        (addPoly4 pV1 pV3) (mulPoly4 pV1 (mulPoly4 pV2 pV2))) = true := by
  decide +kernel

private lemma evalPoly4_pV {A : Type*} [CommRing A] (v₀ v₁ v₂ v₃ : A) :
    evalPoly4 v₀ v₁ v₂ v₃ [] = 0 ∧
    evalPoly4 v₀ v₁ v₂ v₃ pOne = 1 ∧
    evalPoly4 v₀ v₁ v₂ v₃ pV0 = v₀ ∧
    evalPoly4 v₀ v₁ v₂ v₃ pV1 = v₁ ∧
    evalPoly4 v₀ v₁ v₂ v₃ pV2 = v₂ ∧
    evalPoly4 v₀ v₁ v₂ v₃ pV3 = v₃ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [evalPoly4, evalMon4, pOne, pV0, pV1, pV2, pV3]

/-- Factorization `R₀(a, b, ta, tb) = R₀(a, 0, ta, 0) * R₀(0, b, 0, tb)`. -/
theorem reeRootZero_eq_mul_zero (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (a b ta tb : A) :
    reeRootZero A a b ta tb = reeRootZero A a 0 ta 0 * reeRootZero A 0 b 0 tb := by
  apply points_ext_mat
  have h := congrArg (evalSMat a b ta tb) (matEq_true smatRootZero_mul_left_check)
  have ⟨hnil, _, hv0, hv1, hv2, hv3⟩ := evalPoly4_pV a b ta tb
  rw [evalSMat_mul, evalSMat_smatRootZero, evalSMat_smatRootZero, evalSMat_smatRootZero,
    hnil, hv0, hv1, hv2, hv3] at h
  exact h.symm

/-- Group multiplication law for the Suzuki-type root map `reeRootZero`. -/
theorem reeRootZero_mul (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (a₁ b₁ ta₁ tb₁ a₂ b₂ ta₂ tb₂ : A) :
    reeRootZero A a₁ b₁ ta₁ tb₁ * reeRootZero A a₂ b₂ ta₂ tb₂ =
      reeRootZero A (a₁ + a₂) (b₁ + b₂ + a₁ * ta₂) (ta₁ + ta₂)
        (tb₁ + tb₂ + ta₁ * a₂ ^ 2) := by
  have hcomm : ∀ x y z w : A,
      reeRootZero A 0 x 0 y * reeRootZero A z 0 w 0 =
        reeRootZero A z 0 w 0 * reeRootZero A 0 x 0 y := by
    intro x y z w
    apply points_ext_mat
    have h := congrArg (evalSMat x y z w) (matEq_true smatRootZero_comm_0b_check)
    have ⟨hnil, _, hv0, hv1, hv2, hv3⟩ := evalPoly4_pV x y z w
    simp only [evalSMat_mul, evalSMat_smatRootZero, hnil, hv0, hv1, hv2, hv3] at h
    exact h
  have h0b : ∀ x y z w : A,
      reeRootZero A 0 x 0 y * reeRootZero A 0 z 0 w =
        reeRootZero A 0 (x + z) 0 (y + w) := by
    intro x y z w
    apply points_ext_mat
    have h := congrArg (evalSMat x y z w) (matEq_true smatRootZero_mul_0b_check)
    have ⟨hnil, _, hv0, hv1, hv2, hv3⟩ := evalPoly4_pV x y z w
    simp only [evalSMat_mul, evalSMat_smatRootZero, evalPoly4_add, hnil, hv0, hv1, hv2, hv3] at h
    exact h
  have ha0 : ∀ x y z w : A,
      reeRootZero A x 0 y 0 * reeRootZero A z 0 w 0 =
        reeRootZero A (x + z) (x * w) (y + w) (y * z ^ 2) := by
    intro x y z w
    apply points_ext_mat
    have h := congrArg (evalSMat x y z w) (matEq_true smatRootZero_mul_a0_check)
    have ⟨hnil, _, hv0, hv1, hv2, hv3⟩ := evalPoly4_pV x y z w
    simp only [evalSMat_mul, evalSMat_smatRootZero, evalPoly4_add, evalPoly4_mul,
      hnil, hv0, hv1, hv2, hv3, ← sq] at h
    exact h
  calc reeRootZero A a₁ b₁ ta₁ tb₁ * reeRootZero A a₂ b₂ ta₂ tb₂
      = reeRootZero A a₁ 0 ta₁ 0 * (reeRootZero A 0 b₁ 0 tb₁ * reeRootZero A a₂ 0 ta₂ 0) *
          reeRootZero A 0 b₂ 0 tb₂ := by
        rw [reeRootZero_eq_mul_zero A a₁ b₁ ta₁ tb₁, reeRootZero_eq_mul_zero A a₂ b₂ ta₂ tb₂]
        group
    _ = (reeRootZero A a₁ 0 ta₁ 0 * reeRootZero A a₂ 0 ta₂ 0) *
          (reeRootZero A 0 b₁ 0 tb₁ * reeRootZero A 0 b₂ 0 tb₂) := by
        rw [hcomm b₁ tb₁ a₂ ta₂]; group
    _ = reeRootZero A (a₁ + a₂) (a₁ * ta₂) (ta₁ + ta₂) (ta₁ * a₂ ^ 2) *
          reeRootZero A 0 (b₁ + b₂) 0 (tb₁ + tb₂) := by
        rw [ha0, h0b]
    _ = reeRootZero A (a₁ + a₂) 0 (ta₁ + ta₂) 0 *
          (reeRootZero A 0 (a₁ * ta₂) 0 (ta₁ * a₂ ^ 2) *
            reeRootZero A 0 (b₁ + b₂) 0 (tb₁ + tb₂)) := by
        rw [reeRootZero_eq_mul_zero A (a₁ + a₂) (a₁ * ta₂) (ta₁ + ta₂) (ta₁ * a₂ ^ 2), mul_assoc]
    _ = reeRootZero A (a₁ + a₂) (b₁ + b₂ + a₁ * ta₂) (ta₁ + ta₂)
          (tb₁ + tb₂ + ta₁ * a₂ ^ 2) := by
        rw [h0b, ← reeRootZero_eq_mul_zero]
        congr 1 <;> ring

/-- Inverse formula for `reeRootZero`. -/
theorem reeRootZero_inv (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (a b ta tb : A) :
    (reeRootZero A a b ta tb)⁻¹ = reeRootZero A a (b + a * ta) ta (tb + ta * a ^ 2) := by
  apply inv_eq_of_mul_eq_one_right
  rw [reeRootZero_mul]
  have h1 : a + a = 0 := charTwo_add_self a
  have h2 : ta + ta = 0 := charTwo_add_self ta
  have h3 : b + (b + a * ta) + a * ta = 0 := by
    calc b + (b + a * ta) + a * ta = (b + b) + (a * ta + a * ta) := by ring
      _ = 0 := by rw [charTwo_add_self, charTwo_add_self, add_zero]
  have h4 : tb + (tb + ta * a ^ 2) + ta * a ^ 2 = 0 := by
    calc tb + (tb + ta * a ^ 2) + ta * a ^ 2 =
          (tb + tb) + (ta * a ^ 2 + ta * a ^ 2) := by ring
      _ = 0 := by rw [charTwo_add_self, charTwo_add_self, add_zero]
  rw [h1, h2, h3, h4, reeRootZero_zero]

/-- Matrix entry `(1, 2)` of `reeRootZero A a b ta tb` equals `a`. -/
theorem reeRootZero_entry_one_two (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (a b ta tb : A) :
    ((reeRootZero A a b ta tb : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) 1 2 = a := by
  have ⟨_, _, hv0, hv1, hv2, hv3⟩ := evalPoly4_pV a b ta tb
  have hev := evalSMat_smatRootZero a b ta tb pV0 pV1 pV2 pV3
  rw [hv0, hv1, hv2, hv3] at hev
  have hget : rowGet (smatRootZero pV0 pV1 pV2 pV3 1) 2 = pV0 :=
    beq_iff_eq.mp smatRootZero_entry12_check
  rw [← hev, evalSMat, Matrix.of_apply, ← evalRow_rowGet, hget, hv0]

/-- Matrix entry `(1, 3)` of `reeRootZero A a b ta tb` equals `b`. -/
theorem reeRootZero_entry_one_three (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (a b ta tb : A) :
    ((reeRootZero A a b ta tb : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) 1 3 = b := by
  have ⟨_, _, hv0, hv1, hv2, hv3⟩ := evalPoly4_pV a b ta tb
  have hev := evalSMat_smatRootZero a b ta tb pV0 pV1 pV2 pV3
  rw [hv0, hv1, hv2, hv3] at hev
  have hget : rowGet (smatRootZero pV0 pV1 pV2 pV3 1) 3 = pV1 :=
    beq_iff_eq.mp smatRootZero_entry13_check
  rw [← hev, evalSMat, Matrix.of_apply, ← evalRow_rowGet, hget, hv1]

/-- Every `reeRootZero` matrix is upper triangular. -/
theorem isUpperTriangular_reeRootZero (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (a b ta tb : A) :
    ((reeRootZero A a b ta tb : GL (Fin 26) A) :
      Matrix (Fin 26) (Fin 26) A).IsUpperTriangular := by
  have ⟨_, _, hv0, hv1, hv2, hv3⟩ := evalPoly4_pV a b ta tb
  have h := isUpperTriangular_evalSMat a b ta tb smatRootZero_isUpper_check
  rwa [evalSMat_smatRootZero, hv0, hv1, hv2, hv3] at h

/-- `reeRootSeven` at zero parameters is the identity. -/
@[simp] theorem reeRootSeven_zero (A : Type*) [CommRing A] [Algebra (ZMod 2) A] :
    reeRootSeven A 0 0 = 1 := by
  simp [reeRootSeven]

private lemma smatRootSeven_isUpper_check :
    matIsUpper (smatRootSeven pV0 pV1) = true := by decide +kernel

private lemma smatRootSeven_entry01_check :
    rowGet (smatRootSeven pV0 pV1 0) 1 == pV0 := by decide +kernel

private lemma smatRootSeven_mul_check :
    matEq (matMul (smatRootSeven pV0 pV1) (smatRootSeven pV2 pV3))
      (smatRootSeven (addPoly4 pV0 pV2) (addPoly4 pV1 pV3)) = true := by decide +kernel

/-- Additive group law for `reeRootSeven`. -/
theorem reeRootSeven_mul (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (t₁ tt₁ t₂ tt₂ : A) :
    reeRootSeven A t₁ tt₁ * reeRootSeven A t₂ tt₂ =
      reeRootSeven A (t₁ + t₂) (tt₁ + tt₂) := by
  apply points_ext_mat
  have ⟨_, _, hv0, hv1, hv2, hv3⟩ := evalPoly4_pV t₁ tt₁ t₂ tt₂
  have h := congrArg (evalSMat t₁ tt₁ t₂ tt₂) (matEq_true smatRootSeven_mul_check)
  simp only [evalSMat_mul, evalSMat_smatRootSeven, evalPoly4_add, hv0, hv1, hv2, hv3] at h
  exact h

/-- Every `reeRootSeven` element is an involution. -/
@[simp] theorem reeRootSeven_inv (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (t tt : A) :
    (reeRootSeven A t tt)⁻¹ = reeRootSeven A t tt := by
  apply inv_eq_of_mul_eq_one_right
  rw [reeRootSeven_mul, charTwo_add_self, charTwo_add_self, reeRootSeven_zero]

/-- Matrix entry `(0, 1)` of `reeRootSeven A t tt` equals `t`. -/
theorem reeRootSeven_entry_zero_one (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (t tt : A) :
    ((reeRootSeven A t tt : GL (Fin 26) A) : Matrix (Fin 26) (Fin 26) A) 0 1 = t := by
  have ⟨_, _, hv0, hv1, _, _⟩ := evalPoly4_pV t tt 0 0
  have hev := evalSMat_smatRootSeven t tt 0 0 pV0 pV1
  rw [hv0, hv1] at hev
  have hget : rowGet (smatRootSeven pV0 pV1 0) 1 = pV0 :=
    beq_iff_eq.mp smatRootSeven_entry01_check
  rw [← hev, evalSMat, Matrix.of_apply, ← evalRow_rowGet, hget, hv0]

/-- Every `reeRootSeven` matrix is upper triangular. -/
theorem isUpperTriangular_reeRootSeven (A : Type*) [CommRing A] [Algebra (ZMod 2) A] (t tt : A) :
    ((reeRootSeven A t tt : GL (Fin 26) A) :
      Matrix (Fin 26) (Fin 26) A).IsUpperTriangular := by
  have ⟨_, _, hv0, hv1, _, _⟩ := evalPoly4_pV t tt 0 0
  have h := isUpperTriangular_evalSMat t tt 0 0 smatRootSeven_isUpper_check
  rwa [evalSMat_smatRootSeven, hv0, hv1] at h

private lemma torus_conj_simple {A : Type*} [CommRing A] [Algebra (ZMod 2) A]
    (s : Fin 4 → Aˣ) (i : Fin 4) (u : A) :
    weightTorusPoints A s * rootSubgroupPoints (.inl i) A (Multiplicative.ofAdd u) *
        (weightTorusPoints A s)⁻¹ =
      rootSubgroupPoints (.inl i) A
        (Multiplicative.ofAdd (↑(TauCeti.torusCharacter s (CartanMatrix.F₄ i)) * u)) := by
  rw [weightTorusPoints_conj_rootSubgroupPoints]
  let i' : Fin TauCeti.DynkinType.F4.rank := i
  have hwt : TauCeti.DynkinType.F4.rootGeneratorWeight TauCeti.DynkinType.valid_F4 (.inl i') =
      CartanMatrix.F₄ i' := by
    ext j
    rw [TauCeti.DynkinType.rootGeneratorWeight_inl, TauCeti.DynkinType.cartanMatrix_F4]
  change rootSubgroupPoints (.inl i') A
      (Multiplicative.ofAdd
        (↑(TauCeti.torusCharacter s
            (TauCeti.DynkinType.F4.rootGeneratorWeight TauCeti.DynkinType.valid_F4 (.inl i'))) *
          Multiplicative.toAdd (Multiplicative.ofAdd u))) =
    rootSubgroupPoints (.inl i') A
      (Multiplicative.ofAdd (↑(TauCeti.torusCharacter s (CartanMatrix.F₄ i')) * u))
  rw [hwt, toAdd_ofAdd]

/-- Conjugation action of `reeTorus` on `reeRootZero`. -/
theorem reeTorus_conj_reeRootZero (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (u v tu tv : Aˣ) (a b ta tb : A) :
    reeTorus A u v tu tv * reeRootZero A a b ta tb * (reeTorus A u v tu tv)⁻¹ =
      let c₂ : A := ↑(v ^ 2 * tv⁻¹ * u⁻¹)
      let c₁ : A := ↑(tv ^ 2 * v⁻¹ ^ 2 * tu⁻¹)
      reeRootZero A (c₂ * a) (c₂ * c₁ * b) (c₁ * ta) (c₂ ^ 2 * c₁ * tb) := by
  dsimp only
  have hconj4 : ∀ g₁ g₂ g₃ g₄ h : points A,
      h * (g₁ * g₂ * g₃ * g₄) * h⁻¹ =
        (h * g₁ * h⁻¹) * (h * g₂ * h⁻¹) * (h * g₃ * h⁻¹) * (h * g₄ * h⁻¹) := by
    intro g₁ g₂ g₃ g₄ h; group
  have hrow1 : CartanMatrix.F₄ 1 = ![-1, 2, -2, 0] := by decide
  have hrow2 : CartanMatrix.F₄ 2 = ![0, -1, 2, -1] := by decide
  have hconj_w12 : ∀ x : A,
      weightTorusPoints A ![tu, tv, v, u] *
          weylRootSubgroupPoints [1] 2 A (Multiplicative.ofAdd x) *
          (weightTorusPoints A ![tu, tv, v, u])⁻¹ =
        weylRootSubgroupPoints [1] 2 A
          (Multiplicative.ofAdd
            (↑(v ^ 2 * tv⁻¹ * u⁻¹) * ↑(tv ^ 2 * v⁻¹ ^ 2 * tu⁻¹) * x)) := by
    intro x
    simp only [weylRootSubgroupPoints_cons, weylRootSubgroupPoints_nil, simpleWeylPoint_inv]
    have hstep : weightTorusPoints A ![tu, tv, v, u] *
        (simpleWeylPoint 1 A * rootSubgroupPoints (.inl 2) A (Multiplicative.ofAdd x) *
          simpleWeylPoint 1 A) * (weightTorusPoints A ![tu, tv, v, u])⁻¹ =
        simpleWeylPoint 1 A *
          ((simpleWeylPoint 1 A * weightTorusPoints A ![tu, tv, v, u] * simpleWeylPoint 1 A) *
            rootSubgroupPoints (.inl 2) A (Multiplicative.ofAdd x) *
            (simpleWeylPoint 1 A * weightTorusPoints A ![tu, tv, v, u] *
              simpleWeylPoint 1 A)⁻¹) *
          simpleWeylPoint 1 A := by
      have hw : simpleWeylPoint 1 A * simpleWeylPoint 1 A = 1 := simpleWeylPoint_mul_self 1 A
      have hwi : (simpleWeylPoint 1 A)⁻¹ = simpleWeylPoint 1 A := simpleWeylPoint_inv 1 A
      simp only [_root_.mul_inv_rev, hwi]
      calc _ = 1 * weightTorusPoints A ![tu, tv, v, u] *
            (simpleWeylPoint 1 A * rootSubgroupPoints (.inl 2) A (Multiplicative.ofAdd x) *
              simpleWeylPoint 1 A) * (weightTorusPoints A ![tu, tv, v, u])⁻¹ * 1 := by group
        _ = (simpleWeylPoint 1 A * simpleWeylPoint 1 A) * weightTorusPoints A ![tu, tv, v, u] *
            (simpleWeylPoint 1 A * rootSubgroupPoints (.inl 2) A (Multiplicative.ofAdd x) *
              simpleWeylPoint 1 A) * (weightTorusPoints A ![tu, tv, v, u])⁻¹ *
            (simpleWeylPoint 1 A * simpleWeylPoint 1 A) := by rw [hw]
        _ = _ := by group
    rw [hstep, simpleWeylPoint_mul_weightTorusPoints_mul_self, geckReflect_step1,
      torus_conj_simple, hrow2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hcoeff : TauCeti.torusCharacter
        ![tu, tv⁻¹ * tu * v ^ 2, v, u] ![0, -1, 2, -1] =
        (v ^ 2 * tv⁻¹ * u⁻¹) * (tv ^ 2 * v⁻¹ ^ 2 * tu⁻¹) := by
      simp only [TauCeti.torusCharacter_def, Fin.prod_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      apply commGroup_eq_of_additive
      simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow]
      abel
    rw [hcoeff, Units.val_mul]
  have hconj_w21 : ∀ x : A,
      weightTorusPoints A ![tu, tv, v, u] *
          weylRootSubgroupPoints [2] 1 A (Multiplicative.ofAdd x) *
          (weightTorusPoints A ![tu, tv, v, u])⁻¹ =
        weylRootSubgroupPoints [2] 1 A
          (Multiplicative.ofAdd
            (↑(v ^ 2 * tv⁻¹ * u⁻¹) ^ 2 * ↑(tv ^ 2 * v⁻¹ ^ 2 * tu⁻¹) * x)) := by
    intro x
    simp only [weylRootSubgroupPoints_cons, weylRootSubgroupPoints_nil, simpleWeylPoint_inv]
    have hstep : weightTorusPoints A ![tu, tv, v, u] *
        (simpleWeylPoint 2 A * rootSubgroupPoints (.inl 1) A (Multiplicative.ofAdd x) *
          simpleWeylPoint 2 A) * (weightTorusPoints A ![tu, tv, v, u])⁻¹ =
        simpleWeylPoint 2 A *
          ((simpleWeylPoint 2 A * weightTorusPoints A ![tu, tv, v, u] * simpleWeylPoint 2 A) *
            rootSubgroupPoints (.inl 1) A (Multiplicative.ofAdd x) *
            (simpleWeylPoint 2 A * weightTorusPoints A ![tu, tv, v, u] *
              simpleWeylPoint 2 A)⁻¹) *
          simpleWeylPoint 2 A := by
      have hw : simpleWeylPoint 2 A * simpleWeylPoint 2 A = 1 := simpleWeylPoint_mul_self 2 A
      have hwi : (simpleWeylPoint 2 A)⁻¹ = simpleWeylPoint 2 A := simpleWeylPoint_inv 2 A
      simp only [_root_.mul_inv_rev, hwi]
      calc _ = 1 * weightTorusPoints A ![tu, tv, v, u] *
            (simpleWeylPoint 2 A * rootSubgroupPoints (.inl 1) A (Multiplicative.ofAdd x) *
              simpleWeylPoint 2 A) * (weightTorusPoints A ![tu, tv, v, u])⁻¹ * 1 := by group
        _ = (simpleWeylPoint 2 A * simpleWeylPoint 2 A) * weightTorusPoints A ![tu, tv, v, u] *
            (simpleWeylPoint 2 A * rootSubgroupPoints (.inl 1) A (Multiplicative.ofAdd x) *
              simpleWeylPoint 2 A) * (weightTorusPoints A ![tu, tv, v, u])⁻¹ *
            (simpleWeylPoint 2 A * simpleWeylPoint 2 A) := by rw [hw]
        _ = _ := by group
    rw [hstep, simpleWeylPoint_mul_weightTorusPoints_mul_self, geckReflect_step2,
      torus_conj_simple, hrow1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hcoeff : TauCeti.torusCharacter
        ![tu, tv, v⁻¹ * tv * u, u] ![-1, 2, -2, 0] =
        (v ^ 2 * tv⁻¹ * u⁻¹) ^ 2 * (tv ^ 2 * v⁻¹ ^ 2 * tu⁻¹) := by
      simp only [TauCeti.torusCharacter_def, Fin.prod_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      apply commGroup_eq_of_additive
      simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow]
      abel
    rw [hcoeff, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [reeRootZero, reeRootZero, reeTorus, hconj4, torus_conj_simple, torus_conj_simple,
    hconj_w12, hconj_w21, hrow1, hrow2]
  congr 1
  congr 1
  · congr 1
    · congr 2
      congr 1
      simp [TauCeti.torusCharacter_def, Fin.prod_univ_four, pow_two]
      group
    · congr 2
      congr 1
      simp [TauCeti.torusCharacter_def, Fin.prod_univ_four, _root_.zpow_neg, pow_two]
      group
  · congr 2
    ring

/-- Conjugation action of `reeTorus` on `reeRootSeven`. -/
theorem reeTorus_conj_reeRootSeven (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (u v tu tv : Aˣ) (t tt : A) :
    reeTorus A u v tu tv * reeRootSeven A t tt * (reeTorus A u v tu tv)⁻¹ =
      reeRootSeven A (↑(u ^ 2 * v⁻¹) * t) (↑(tu ^ 2 * tv⁻¹) * tt) := by
  have hconj2 : ∀ g₁ g₂ h : points A,
      h * (g₁ * g₂) * h⁻¹ = (h * g₁ * h⁻¹) * (h * g₂ * h⁻¹) := by
    intro g₁ g₂ h; group
  have hrow0 : CartanMatrix.F₄ 0 = ![2, -1, 0, 0] := by decide
  have hrow3 : CartanMatrix.F₄ 3 = ![0, 0, -1, 2] := by decide
  rw [reeRootSeven, reeRootSeven, reeTorus, hconj2, torus_conj_simple, torus_conj_simple,
    hrow0, hrow3]
  congr 1
  · congr 2
    congr 1
    simp [TauCeti.torusCharacter_def, Fin.prod_univ_four, pow_two]
  · congr 2
    congr 1
    simp [TauCeti.torusCharacter_def, Fin.prod_univ_four, pow_two]
    group

end RootMaps

end Configuration
end
