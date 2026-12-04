module

public import PaperLib.RingTheory.Noncommutative.DifferentialCalculus

/-!
# Twisted Exterior Differential Algebra

Following Brzeziński, El Kaoutit, and Lomp (2010), this module constructs the `m`-generator
twisted exterior differential graded algebra `Ω_*(A)` from pairwise commuting `k`-algebra
automorphisms `ν_i`, `ν_i`-twisted right derivations `∂_i`, and invertible form-commutation
parameters `lam_{i,j} ∈ kˣ` on `Finset (Fin m) → A`. We establish the `ℤ`-graded ring and
`k`-algebra structures, basis form identities, and `TauCeti.IsDGAlgebra` (`d² = 0` and the
graded Leibniz rule).

## Main declarations

- `DifferentialCalculus.skewQ`, `DifferentialCalculus.TwistedMultiDerivation`,
  `DifferentialCalculus.TwistedExteriorForm`, `DifferentialCalculus.TwistedExteriorForm.twistAut`,
  `DifferentialCalculus.TwistedExteriorForm.wedgeCoeffUnit`,
  `DifferentialCalculus.TwistedExteriorForm.wedgeCoeff`,
  `DifferentialCalculus.TwistedExteriorForm.iota`, `DifferentialCalculus.TwistedExteriorForm.dx`,
  `DifferentialCalculus.TwistedExteriorForm.grade`,
  `DifferentialCalculus.TwistedExteriorForm.dLinearMap`.
- `DifferentialCalculus.TwistedExteriorForm.dLinearMap_sq`,
  `DifferentialCalculus.TwistedExteriorForm.dLinearMap_leibniz`,
  `DifferentialCalculus.TwistedExteriorForm.isDGAlgebra`.
-/

public section

namespace DifferentialCalculus

open scoped DirectSum

universe u v

section SkewQ

/-- Antisymmetric-inverse parameter matrix `q_{i,j}` built from upper-triangular values
`lam i j ∈ kˣ` (`i < j`): `lam i j` for `i < j`, `(lam j i)⁻¹` for `j < i`, and `1` on the
diagonal. -/
def skewQ {k : Type u} [CommRing k] {m : ℕ} (lam : Fin m → Fin m → kˣ) (i j : Fin m) : kˣ :=
  if i < j then lam i j else if j < i then (lam j i)⁻¹ else 1

@[simp]
theorem skewQ_self {k : Type u} [CommRing k] {m : ℕ} (lam : Fin m → Fin m → kˣ) (i : Fin m) :
    skewQ lam i i = 1 := by
  simp [skewQ]

/-- Strict upper-triangular evaluation `skewQ lam i j = lam i j` for `i < j`. -/
theorem skewQ_lt {k : Type u} [CommRing k] {m : ℕ} (lam : Fin m → Fin m → kˣ)
    {i j : Fin m} (hij : i < j) : skewQ lam i j = lam i j := by
  simp [skewQ, hij]

/-- Strict lower-triangular evaluation `skewQ lam i j = (lam j i)⁻¹` for `j < i`. -/
theorem skewQ_gt {k : Type u} [CommRing k] {m : ℕ} (lam : Fin m → Fin m → kˣ)
    {i j : Fin m} (hji : j < i) : skewQ lam i j = (lam j i)⁻¹ := by
  have hij : ¬ i < j := not_lt.mpr hji.le
  simp [skewQ, hij, hji]

/-- Symmetry identity `skewQ lam i j * skewQ lam j i = 1`. -/
theorem skewQ_mul_symm {k : Type u} [CommRing k] {m : ℕ} (lam : Fin m → Fin m → kˣ)
    (i j : Fin m) : skewQ lam i j * skewQ lam j i = 1 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [skewQ_lt lam hij, skewQ_gt lam hij, mul_inv_cancel]
  · simp
  · rw [skewQ_gt lam hji, skewQ_lt lam hji, inv_mul_cancel]

end SkewQ

/-- Algebraic data for a Brzeziński–El Kaoutit–Lomp `m`-generator twisted multi-derivation
over a `k`-algebra `A`: pairwise commuting automorphisms `ν_i`, `ν_i`-twisted right
derivations `∂_i`, and invertible form-commutation parameters `lam_{i,j} ∈ kˣ`. -/
structure TwistedMultiDerivation (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
    (m : ℕ) where
  /-- Twisting `k`-algebra automorphisms `ν_i` satisfying `a dx_i = dx_i ν_i(a)`. -/
  ν : Fin m → (A ≃ₐ[k] A)
  /-- Twisted right derivations `∂_i : A →ₗ[k] A` entering `d(a) = ∑_i dx_i ∂_i(a)`. -/
  partialDeriv : Fin m → (A →ₗ[k] A)
  /-- Invertible parameters `λ_{i,j}` for `dx_j ∧ dx_i = -λ_{i,j} dx_i ∧ dx_j` (`i < j`). -/
  lam : Fin m → Fin m → kˣ
  /-- Pairwise commutativity `ν_i ∘ ν_j = ν_j ∘ ν_i`. -/
  ν_comm : ∀ i j a, ν i (ν j a) = ν j (ν i a)
  /-- Twisted Leibniz rule `∂_i(ab) = ∂_i(a) b + ν_i(a) ∂_i(b)`. -/
  partialDeriv_leibniz : ∀ i a b,
    partialDeriv i (a * b) = partialDeriv i a * b + ν i a * partialDeriv i b
  /-- Intertwining `∂_j(ν_i(a)) = q_{i,j} ν_i(∂_j(a))` for `i ≠ j`. -/
  partialDeriv_ν : ∀ {i j : Fin m}, i ≠ j → ∀ a,
    partialDeriv j (ν i a) = (skewQ lam i j : k) • ν i (partialDeriv j a)
  /-- Skew-commutativity `∂_j(∂_i(a)) = λ_{i,j} ∂_i(∂_j(a))` for `i < j`. -/
  partialDeriv_comm : ∀ {i j : Fin m}, i < j → ∀ a,
    partialDeriv j (partialDeriv i a) = (lam i j : k) • partialDeriv i (partialDeriv j a)

/-- Underlying carrier `∑_{I ⊆ Fin m} dx_I · a_I` of the twisted exterior algebra `Ω_*(A)`
defined by `data : TwistedMultiDerivation k A m`. -/
@[ext]
structure TwistedExteriorForm {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
    {m : ℕ} (_data : TwistedMultiDerivation k A m) where
  /-- Right `A`-coefficient of the ordered basis monomial `dx_I`. -/
  coeff : Finset (Fin m) → A

namespace TwistedExteriorForm

section AlgebraStructure

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A] {m : ℕ}
  {data : TwistedMultiDerivation k A m}

private def listTwist (data : TwistedMultiDerivation k A m) :
    List (Fin m) → Finset (Fin m) → (A ≃ₐ[k] A)
  | [], _ => AlgEquiv.refl
  | i :: l, I => if i ∈ I then (listTwist data l I).trans (data.ν i) else listTwist data l I

private lemma listTwist_ν_comm (data : TwistedMultiDerivation k A m) (l : List (Fin m))
    (I : Finset (Fin m)) (j : Fin m) (a : A) :
    listTwist data l I (data.ν j a) = data.ν j (listTwist data l I a) := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    dsimp [listTwist]
    split_ifs
    · simp only [AlgEquiv.trans_apply, ih, data.ν_comm i j]
    · exact ih a

private lemma listTwist_insert_notMem (data : TwistedMultiDerivation k A m) (l : List (Fin m))
    (I : Finset (Fin m)) {j : Fin m} (hj : j ∉ l) (a : A) :
    listTwist data l (insert j I) a = listTwist data l I a := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    have hij : i ≠ j := fun h ↦ hj (h ▸ List.mem_cons_self)
    have hjl : j ∉ l := fun h ↦ hj (List.mem_cons_of_mem i h)
    dsimp [listTwist]
    have hiff : (i ∈ insert j I) ↔ (i ∈ I) := by simp [hij]
    simp only [hiff]
    split_ifs
    · simp only [AlgEquiv.trans_apply, ih hjl]
    · exact ih hjl a

private lemma listTwist_insert_mem (data : TwistedMultiDerivation k A m) (l : List (Fin m))
    (hl : l.Nodup) (I : Finset (Fin m)) {j : Fin m} (hj : j ∈ l) (hjI : j ∉ I) (a : A) :
    listTwist data l (insert j I) a = data.ν j (listTwist data l I a) := by
  induction l generalizing a with
  | nil => cases hj
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hj with rfl | hjl
    · dsimp [listTwist]
      simp only [Finset.mem_insert_self, hjI, ↓reduceIte, AlgEquiv.trans_apply,
        listTwist_insert_notMem data l I hl.1 a]
    · have hij : i ≠ j := fun h ↦ hl.1 (h ▸ hjl)
      have hiff : (i ∈ insert j I) ↔ (i ∈ I) := by simp [hij]
      dsimp [listTwist]
      simp only [hiff]
      split_ifs
      · simp only [AlgEquiv.trans_apply, ih hl.2 hjl, data.ν_comm i j]
      · exact ih hl.2 hjl a

/-- Composite automorphism `∏_{i ∈ I} ν_i` along a subset `I : Finset (Fin m)`. -/
def twistAut (data : TwistedMultiDerivation k A m) (I : Finset (Fin m)) : A ≃ₐ[k] A :=
  listTwist data (List.finRange m) I

@[simp]
theorem twistAut_empty (data : TwistedMultiDerivation k A m) :
    twistAut data ∅ = AlgEquiv.refl := by
  ext a
  have h : ∀ l : List (Fin m), listTwist data l ∅ a = a := fun l ↦ by
    induction l generalizing a with
    | nil => rfl
    | cons i l ih => simp [listTwist, ih]
  exact h (List.finRange m)

@[simp]
theorem twistAut_insert (data : TwistedMultiDerivation k A m) {j : Fin m} {I : Finset (Fin m)}
    (hj : j ∉ I) (a : A) :
    twistAut data (insert j I) a = data.ν j (twistAut data I a) :=
  listTwist_insert_mem data (List.finRange m) (List.nodup_finRange m) I
    (List.mem_finRange j) hj a

@[simp]
theorem twistAut_singleton (data : TwistedMultiDerivation k A m) (j : Fin m) (a : A) :
    twistAut data {j} a = data.ν j a := by
  rw [show ({j} : Finset (Fin m)) = insert j ∅ from rfl,
    twistAut_insert data (Finset.notMem_empty j), twistAut_empty, AlgEquiv.coe_refl, id_eq]

/-- Multiplicativity of `twistAut` on disjoint subsets `I` and `J`. -/
theorem twistAut_union (data : TwistedMultiDerivation k A m) {I J : Finset (Fin m)}
    (hd : Disjoint I J) (a : A) :
    twistAut data (I ∪ J) a = twistAut data J (twistAut data I a) := by
  induction J using Finset.induction_on generalizing I with
  | empty => simp
  | insert j J hj ih =>
    have hjI : j ∉ I := Finset.disjoint_right.mp hd (Finset.mem_insert_self j J)
    have hjIJ : j ∉ I ∪ J := fun h ↦ (Finset.mem_union.mp h).elim hjI hj
    have hd' : Disjoint I J :=
      Finset.disjoint_of_subset_right (Finset.subset_insert j J) hd
    rw [Finset.union_insert, twistAut_insert data hjIJ, ih hd', twistAut_insert data hj]

private lemma partialDeriv_twistAut (data : TwistedMultiDerivation k A m) {r : Fin m}
    {I : Finset (Fin m)} (hr : r ∉ I) (a : A) :
    data.partialDeriv r (twistAut data I a) =
      (∏ i ∈ I, (skewQ data.lam i r : k)) • twistAut data I (data.partialDeriv r a) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    have hir : i ≠ r := fun h ↦ hr (h ▸ Finset.mem_insert_self i I)
    have hrI : r ∉ I := fun h ↦ hr (Finset.mem_insert_of_mem h)
    rw [twistAut_insert data hi, twistAut_insert data hi, data.partialDeriv_ν hir, ih hrI,
      map_smul, smul_smul, Finset.prod_insert hi]

/-- Invertible scalar factor entering `dx_I ∧ dx_J` when `I` and `J` are disjoint. -/
def wedgeCoeffUnit (data : TwistedMultiDerivation k A m) (I J : Finset (Fin m)) : kˣ :=
  ∏ i ∈ I, ∏ j ∈ J, (if j < i then -(data.lam j i) else 1)

/-- Scalar coefficient of `dx_{I ∪ J}` in `dx_I ∧ dx_J` (`0` when `I` and `J` overlap). -/
def wedgeCoeff (data : TwistedMultiDerivation k A m) (I J : Finset (Fin m)) : k :=
  if Disjoint I J then (wedgeCoeffUnit data I J : k) else 0

/-- Expansion of `wedgeCoeff` on disjoint subsets. -/
theorem wedgeCoeff_of_disjoint (data : TwistedMultiDerivation k A m) {I J : Finset (Fin m)}
    (hd : Disjoint I J) :
    wedgeCoeff data I J = (wedgeCoeffUnit data I J : k) := by
  simp [wedgeCoeff, hd]

/-- Vanishing of `wedgeCoeff` on overlapping subsets. -/
theorem wedgeCoeff_of_not_disjoint (data : TwistedMultiDerivation k A m) {I J : Finset (Fin m)}
    (hd : ¬ Disjoint I J) :
    wedgeCoeff data I J = 0 := by
  simp [wedgeCoeff, hd]

@[simp]
theorem wedgeCoeffUnit_empty_left (data : TwistedMultiDerivation k A m) (J : Finset (Fin m)) :
    wedgeCoeffUnit data ∅ J = 1 := by
  simp [wedgeCoeffUnit]

@[simp]
theorem wedgeCoeffUnit_empty_right (data : TwistedMultiDerivation k A m) (I : Finset (Fin m)) :
    wedgeCoeffUnit data I ∅ = 1 := by
  simp [wedgeCoeffUnit]

@[simp]
theorem wedgeCoeff_empty_left (data : TwistedMultiDerivation k A m) (J : Finset (Fin m)) :
    wedgeCoeff data ∅ J = 1 := by
  simp [wedgeCoeff]

@[simp]
theorem wedgeCoeff_empty_right (data : TwistedMultiDerivation k A m) (I : Finset (Fin m)) :
    wedgeCoeff data I ∅ = 1 := by
  simp [wedgeCoeff]

/-- Singleton wedge coefficient `wedgeCoeff data {i} {j} = 1` when `i < j`. -/
theorem wedgeCoeff_singleton_lt (data : TwistedMultiDerivation k A m) {i j : Fin m}
    (hij : i < j) : wedgeCoeff data {i} {j} = 1 := by
  have hd : Disjoint ({i} : Finset (Fin m)) {j} := Finset.disjoint_singleton.mpr hij.ne
  have hnot : ¬ j < i := not_lt.mpr hij.le
  rw [wedgeCoeff_of_disjoint data hd]
  simp [wedgeCoeffUnit, hnot]

/-- Singleton wedge coefficient `wedgeCoeff data {i} {j} = -lam j i` when `j < i`. -/
theorem wedgeCoeff_singleton_gt (data : TwistedMultiDerivation k A m) {i j : Fin m}
    (hji : j < i) : wedgeCoeff data {i} {j} = -(data.lam j i : k) := by
  have hd : Disjoint ({i} : Finset (Fin m)) {j} := Finset.disjoint_singleton.mpr hji.ne'
  rw [wedgeCoeff_of_disjoint data hd]
  simp [wedgeCoeffUnit, hji]

/-- Wedge coefficient `wedgeCoeff data I J = 1` whenever every element of `I` precedes every
element of `J`. -/
theorem wedgeCoeff_eq_one_of_lt (data : TwistedMultiDerivation k A m) {I J : Finset (Fin m)}
    (hlt : ∀ i ∈ I, ∀ j ∈ J, i < j) : wedgeCoeff data I J = 1 := by
  have hd : Disjoint I J := Finset.disjoint_left.mpr fun i hi hj ↦ lt_irrefl i (hlt i hi i hj)
  rw [wedgeCoeff_of_disjoint data hd]
  have hunit : wedgeCoeffUnit data I J = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ Finset.prod_eq_one fun j hj ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd (hlt i hi j hj) (not_lt.mpr h.le)
  rw [hunit, Units.val_one]

private lemma units_val_finset_prod {κ : Type*} (s : Finset κ) (f : κ → kˣ) :
    ((∏ i ∈ s, f i : kˣ) : k) = ∏ i ∈ s, (f i : k) :=
  map_prod (Units.coeHom k) f s

/-- Associativity cocycle identity for `wedgeCoeff`. -/
theorem wedgeCoeff_assoc (data : TwistedMultiDerivation k A m) (I J K : Finset (Fin m)) :
    wedgeCoeff data I J * wedgeCoeff data (I ∪ J) K =
      wedgeCoeff data J K * wedgeCoeff data I (J ∪ K) := by
  by_cases h1 : Disjoint I J ∧ Disjoint (I ∪ J) K
  · have hIJ : Disjoint I J := h1.1
    have hIK : Disjoint I K := (Finset.disjoint_union_left.mp h1.2).1
    have hJK : Disjoint J K := (Finset.disjoint_union_left.mp h1.2).2
    have hIJK : Disjoint I (J ∪ K) := Finset.disjoint_union_right.mpr ⟨hIJ, hIK⟩
    rw [wedgeCoeff_of_disjoint data hIJ, wedgeCoeff_of_disjoint data h1.2,
      wedgeCoeff_of_disjoint data hJK, wedgeCoeff_of_disjoint data hIJK]
    simp only [wedgeCoeffUnit, units_val_finset_prod]
    rw [Finset.prod_union hIJ]
    have hprod2 : ∀ i ∈ I,
        (∏ j ∈ J ∪ K, ((if j < i then -(data.lam j i) else 1 : kˣ) : k)) =
          (∏ j ∈ J, ((if j < i then -(data.lam j i) else 1 : kˣ) : k)) *
            (∏ x ∈ K, ((if x < i then -(data.lam x i) else 1 : kˣ) : k)) := fun i _ ↦
      Finset.prod_union hJK
    simp_rw [Finset.prod_congr rfl hprod2, Finset.prod_mul_distrib]
    ring
  · have h2 : ¬ (Disjoint J K ∧ Disjoint I (J ∪ K)) := fun h ↦
      h1 ⟨(Finset.disjoint_union_right.mp h.2).1,
        Finset.disjoint_union_left.mpr ⟨(Finset.disjoint_union_right.mp h.2).2, h.1⟩⟩
    by_cases hIJ : Disjoint I J <;> by_cases hJK : Disjoint J K
    · have hIJK : ¬ Disjoint (I ∪ J) K := fun h ↦ h1 ⟨hIJ, h⟩
      have hIJK' : ¬ Disjoint I (J ∪ K) := fun h ↦ h2 ⟨hJK, h⟩
      simp [wedgeCoeff_of_not_disjoint data hIJK, wedgeCoeff_of_not_disjoint data hIJK']
    · have hIJK : ¬ Disjoint (I ∪ J) K := fun h ↦ hJK (Finset.disjoint_union_left.mp h).2
      simp [wedgeCoeff_of_not_disjoint data hIJK, wedgeCoeff_of_not_disjoint data hJK]
    · have hIJK' : ¬ Disjoint I (J ∪ K) := fun h ↦ hIJ (Finset.disjoint_union_right.mp h).1
      simp [wedgeCoeff_of_not_disjoint data hIJ, wedgeCoeff_of_not_disjoint data hIJK']
    · simp [wedgeCoeff_of_not_disjoint data hIJ, wedgeCoeff_of_not_disjoint data hJK]

/-- Graded swap identity relating `wedgeCoeff {r} I` and `wedgeCoeff I {r}` when `r ∉ I`. -/
theorem wedgeCoeff_singleton_swap (data : TwistedMultiDerivation k A m) {r : Fin m}
    {I : Finset (Fin m)} (hr : r ∉ I) :
    wedgeCoeff data {r} I =
      ((I.card : ℤ).negOnePow : ℤ) •
        ((∏ i ∈ I, (skewQ data.lam i r : k)) * wedgeCoeff data I {r}) := by
  have hd1 : Disjoint ({r} : Finset (Fin m)) I := Finset.disjoint_singleton_left.mpr hr
  have hd2 : Disjoint I ({r} : Finset (Fin m)) := Finset.disjoint_singleton_right.mpr hr
  rw [wedgeCoeff_of_disjoint data hd1, wedgeCoeff_of_disjoint data hd2]
  simp only [wedgeCoeffUnit, Finset.prod_singleton, units_val_finset_prod, zsmul_eq_mul]
  have hcard_aux : ∀ S : Finset (Fin m),
      ((((S.card : ℕ) : ℤ).negOnePow : ℤ) : k) = ∏ _i ∈ S, (-1 : k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, Int.negOnePow_add,
        Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul,
        Int.cast_neg, Int.cast_one, mul_comm, ih, Finset.prod_insert ha]
  rw [hcard_aux I, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hir : i ≠ r := fun h ↦ hr (h ▸ hi)
  rcases lt_or_gt_of_ne hir with hlt | hgt
  · have hn : ¬ r < i := not_lt.mpr hlt.le
    simp [hlt, hn, skewQ_lt data.lam hlt]
  · have hn : ¬ i < r := not_lt.mpr hgt.le
    simp [hgt, hn, skewQ_gt data.lam hgt]

/-- Elementary form `dx_I · a` supported on `I : Finset (Fin m)` with coefficient `a : A`. -/
def basisForm (data : TwistedMultiDerivation k A m) (I : Finset (Fin m)) (a : A) :
    TwistedExteriorForm data where
  coeff J := if J = I then a else 0

@[simp]
theorem basisForm_coeff (data : TwistedMultiDerivation k A m) (I J : Finset (Fin m)) (a : A) :
    (basisForm data I a).coeff J = if J = I then a else 0 := by
  rfl

private def addForm (x y : TwistedExteriorForm data) : TwistedExteriorForm data where
  coeff I := x.coeff I + y.coeff I

private def zeroForm (data : TwistedMultiDerivation k A m) : TwistedExteriorForm data where
  coeff _ := 0

private def mulForm (x y : TwistedExteriorForm data) : TwistedExteriorForm data where
  coeff K := ∑ I ∈ K.powerset,
    (wedgeCoeff data I (K \ I)) • (twistAut data (K \ I) (x.coeff I) * y.coeff (K \ I))

private def oneForm (data : TwistedMultiDerivation k A m) : TwistedExteriorForm data where
  coeff I := if I = ∅ then 1 else 0

private lemma addForm_coeff (x y : TwistedExteriorForm data) (I : Finset (Fin m)) :
    (addForm x y).coeff I = x.coeff I + y.coeff I :=
  rfl

private lemma zeroForm_coeff (data : TwistedMultiDerivation k A m) (I : Finset (Fin m)) :
    (zeroForm data).coeff I = 0 :=
  rfl

private lemma mulForm_coeff (x y : TwistedExteriorForm data) (K : Finset (Fin m)) :
    (mulForm x y).coeff K = ∑ I ∈ K.powerset,
      (wedgeCoeff data I (K \ I)) • (twistAut data (K \ I) (x.coeff I) * y.coeff (K \ I)) :=
  rfl

private lemma mulForm_add_left (x y z : TwistedExteriorForm data) :
    mulForm (addForm x y) z = addForm (mulForm x z) (mulForm y z) := by
  ext K
  simp only [mulForm_coeff, addForm_coeff, map_add, add_mul, smul_add, Finset.sum_add_distrib]

private lemma mulForm_add_right (x y z : TwistedExteriorForm data) :
    mulForm x (addForm y z) = addForm (mulForm x y) (mulForm x z) := by
  ext K
  simp only [mulForm_coeff, addForm_coeff, mul_add, smul_add, Finset.sum_add_distrib]

private lemma mulForm_zero_left (x : TwistedExteriorForm data) :
    mulForm (zeroForm data) x = zeroForm data := by
  ext K; simp [mulForm_coeff, zeroForm_coeff]

private lemma mulForm_zero_right (x : TwistedExteriorForm data) :
    mulForm x (zeroForm data) = zeroForm data := by
  ext K; simp [mulForm_coeff, zeroForm_coeff]

private lemma mulForm_one_left (x : TwistedExteriorForm data) :
    mulForm (oneForm data) x = x := by
  ext K
  rw [mulForm_coeff]
  have hsingle : ∀ I ∈ K.powerset, I ≠ ∅ →
      (wedgeCoeff data I (K \ I)) •
        (twistAut data (K \ I) ((oneForm data).coeff I) * x.coeff (K \ I)) = 0 := by
    intro I _ hI
    simp [oneForm, hI]
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset K) hsingle]
  simp [oneForm]

private lemma mulForm_one_right (x : TwistedExteriorForm data) :
    mulForm x (oneForm data) = x := by
  ext K
  rw [mulForm_coeff]
  have hsingle : ∀ I ∈ K.powerset, I ≠ K →
      (wedgeCoeff data I (K \ I)) •
        (twistAut data (K \ I) (x.coeff I) * (oneForm data).coeff (K \ I)) = 0 := by
    intro I hIK hne
    have hne_sdiff : K \ I ≠ ∅ := fun h ↦
      hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hIK)
        (Finset.sdiff_eq_empty_iff_subset.mp h))
    simp [oneForm, hne_sdiff]
  rw [Finset.sum_eq_single_of_mem K (Finset.mem_powerset.mpr Finset.Subset.rfl) hsingle]
  simp [oneForm]

private lemma mulForm_basisForm (I J : Finset (Fin m)) (a b : A) :
    mulForm (basisForm data I a) (basisForm data J b) =
      if Disjoint I J then
        ⟨fun K ↦ (wedgeCoeff data I J) • (basisForm data (I ∪ J) (twistAut data J a * b)).coeff K⟩
      else zeroForm data := by
  ext K
  rw [mulForm_coeff]
  split_ifs with hIJ
  · dsimp only
    rw [basisForm_coeff]
    by_cases hK : I ∪ J = K
    · subst hK
      have hsingle : ∀ I' ∈ (I ∪ J).powerset, I' ≠ I →
          (wedgeCoeff data I' ((I ∪ J) \ I')) •
            (twistAut data ((I ∪ J) \ I') ((basisForm data I a).coeff I') *
              (basisForm data J b).coeff ((I ∪ J) \ I')) = 0 := by
        intro I' _ hne
        simp [hne]
      rw [Finset.sum_eq_single_of_mem I (Finset.mem_powerset.mpr Finset.subset_union_left)
        hsingle]
      have hdiff : (I ∪ J) \ I = J := Finset.union_sdiff_cancel_left hIJ
      simp [hdiff]
    · have h0 : ∀ I' ∈ K.powerset,
          (wedgeCoeff data I' (K \ I')) •
            (twistAut data (K \ I') ((basisForm data I a).coeff I') *
              (basisForm data J b).coeff (K \ I')) = 0 := by
        intro I' hI'K
        by_cases hI' : I' = I
        · rcases hI' with rfl
          have hne : K \ I' ≠ J := fun h ↦ hK (by
            rw [← h, Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hI'K)])
          simp [hne]
        · simp [hI']
      rw [Finset.sum_eq_zero (fun I' hI' ↦ h0 I' hI')]
      simp [Ne.symm hK]
  · rw [zeroForm_coeff]
    refine Finset.sum_eq_zero fun I' _ ↦ ?_
    by_cases hI'I : I' = I
    · rcases hI'I with rfl
      have hne : K \ I' ≠ J := fun h ↦ hIJ (h ▸ disjoint_sdiff_self_right)
      simp [hne]
    · simp [hI'I]

private lemma mulForm_assoc_basisForm (I J K : Finset (Fin m)) (a b c : A) :
    mulForm (mulForm (basisForm data I a) (basisForm data J b)) (basisForm data K c) =
      mulForm (basisForm data I a) (mulForm (basisForm data J b) (basisForm data K c)) := by
  have hsmul_mul : ∀ (r : k) (u v : TwistedExteriorForm data),
      mulForm ⟨fun L ↦ r • u.coeff L⟩ v = ⟨fun L ↦ r • (mulForm u v).coeff L⟩ := by
    intro r u v
    ext L
    simp only [mulForm_coeff, map_smul, smul_mul_assoc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I' _ ↦ ?_
    rw [smul_comm]
  have hmul_smul : ∀ (r : k) (u v : TwistedExteriorForm data),
      mulForm u ⟨fun L ↦ r • v.coeff L⟩ = ⟨fun L ↦ r • (mulForm u v).coeff L⟩ := by
    intro r u v
    ext L
    simp only [mulForm_coeff, mul_smul_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I' _ ↦ ?_
    rw [smul_comm]
  rw [mulForm_basisForm, mulForm_basisForm]
  by_cases hIJ : Disjoint I J <;> by_cases hJK : Disjoint J K <;> by_cases hIK : Disjoint I K
  · have hIJK : Disjoint (I ∪ J) K := Finset.disjoint_union_left.mpr ⟨hIK, hJK⟩
    have hIJK' : Disjoint I (J ∪ K) := Finset.disjoint_union_right.mpr ⟨hIJ, hIK⟩
    simp only [hIJ, hJK, ↓reduceIte, hsmul_mul, hmul_smul, mulForm_basisForm, hIJK, hIJK']
    ext L
    dsimp only
    rw [smul_smul, smul_smul, wedgeCoeff_assoc, Finset.union_assoc, twistAut_union data hJK,
      map_mul, mul_assoc]
  · have hIJK : ¬ Disjoint (I ∪ J) K := fun h ↦ hIK (Finset.disjoint_union_left.mp h).1
    have hIJK' : ¬ Disjoint I (J ∪ K) := fun h ↦ hIK (Finset.disjoint_union_right.mp h).2
    simp only [hIJ, hJK, ↓reduceIte, hsmul_mul, hmul_smul, mulForm_basisForm, hIJK, hIJK']
    ext L; simp [zeroForm_coeff]
  · have hIJK : ¬ Disjoint (I ∪ J) K := fun h ↦ hJK (Finset.disjoint_union_left.mp h).2
    simp only [hIJ, hJK, ↓reduceIte, hsmul_mul, mulForm_basisForm, hIJK, mulForm_zero_right]
    ext L; simp [zeroForm_coeff]
  · have hIJK : ¬ Disjoint (I ∪ J) K := fun h ↦ hJK (Finset.disjoint_union_left.mp h).2
    simp only [hIJ, hJK, ↓reduceIte, hsmul_mul, mulForm_basisForm, hIJK, mulForm_zero_right]
    ext L; simp [zeroForm_coeff]
  · have hIJK' : ¬ Disjoint I (J ∪ K) := fun h ↦ hIJ (Finset.disjoint_union_right.mp h).1
    simp only [hIJ, hJK, ↓reduceIte, hmul_smul, mulForm_basisForm, hIJK', mulForm_zero_left]
    ext L; simp [zeroForm_coeff]
  · have hIJK' : ¬ Disjoint I (J ∪ K) := fun h ↦ hIJ (Finset.disjoint_union_right.mp h).1
    simp only [hIJ, hJK, ↓reduceIte, hmul_smul, mulForm_basisForm, hIJK', mulForm_zero_left]
    ext L; simp [zeroForm_coeff]
  · simp only [hIJ, hJK, ↓reduceIte, mulForm_zero_left, mulForm_zero_right]
  · simp only [hIJ, hJK, ↓reduceIte, mulForm_zero_left, mulForm_zero_right]

private lemma mulForm_assoc (x y z : TwistedExteriorForm data) :
    mulForm (mulForm x y) z = mulForm x (mulForm y z) := by
  let _instAdd : AddCommGroup (TwistedExteriorForm data) :=
    { add := addForm
      add_assoc := fun _ _ _ ↦ TwistedExteriorForm.ext (funext fun _ ↦ add_assoc _ _ _)
      zero := zeroForm data
      zero_add := fun _ ↦ TwistedExteriorForm.ext (funext fun _ ↦ zero_add _)
      add_zero := fun _ ↦ TwistedExteriorForm.ext (funext fun _ ↦ add_zero _)
      nsmul := fun n u ↦ ⟨fun I ↦ n • u.coeff I⟩
      nsmul_zero := fun _ ↦ TwistedExteriorForm.ext (funext fun _ ↦ zero_nsmul _)
      nsmul_succ := fun _ _ ↦ TwistedExteriorForm.ext (funext fun _ ↦ succ_nsmul _ _)
      neg := fun u ↦ ⟨fun I ↦ -u.coeff I⟩
      sub := fun u v ↦ ⟨fun I ↦ u.coeff I - v.coeff I⟩
      zsmul := fun n u ↦ ⟨fun I ↦ n • u.coeff I⟩
      zsmul_zero' := fun _ ↦ TwistedExteriorForm.ext (funext fun _ ↦ zero_zsmul _)
      zsmul_succ' := fun n u ↦ TwistedExteriorForm.ext (funext fun I ↦ by
        change ((n.succ : ℕ) : ℤ) • u.coeff I = (n : ℤ) • u.coeff I + u.coeff I
        rw [Nat.cast_succ, add_zsmul, one_zsmul])
      zsmul_neg' := fun n u ↦ TwistedExteriorForm.ext (funext fun I ↦ by
        change (Int.negSucc n) • u.coeff I = -(((n + 1 : ℕ) : ℤ) • u.coeff I)
        rw [negSucc_zsmul, natCast_zsmul])
      neg_add_cancel := fun _ ↦ TwistedExteriorForm.ext (funext fun _ ↦ neg_add_cancel _)
      add_comm := fun _ _ ↦ TwistedExteriorForm.ext (funext fun _ ↦ add_comm _ _)
      sub_eq_add_neg := fun _ _ ↦ TwistedExteriorForm.ext (funext fun _ ↦ sub_eq_add_neg _ _) }
  have hsum_left : ∀ (s : Finset (Finset (Fin m))) (f : Finset (Fin m) → TwistedExteriorForm data)
      (w : TwistedExteriorForm data),
      mulForm (∑ i ∈ s, f i) w = ∑ i ∈ s, mulForm (f i) w := by
    intro s f w
    classical
    induction s using Finset.induction_on with
    | empty => exact mulForm_zero_left w
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (mulForm_add_left (f i) (∑ j ∈ s, f j) w).trans
        (congrArg (addForm (mulForm (f i) w)) ih)
  have hsum_right : ∀ (u : TwistedExteriorForm data) (s : Finset (Finset (Fin m)))
      (f : Finset (Fin m) → TwistedExteriorForm data),
      mulForm u (∑ i ∈ s, f i) = ∑ i ∈ s, mulForm u (f i) := by
    intro u s f
    classical
    induction s using Finset.induction_on with
    | empty => exact mulForm_zero_right u
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (mulForm_add_right u (f i) (∑ j ∈ s, f j)).trans
        (congrArg (addForm (mulForm u (f i))) ih)
  have heq : ∀ w : TwistedExteriorForm data,
      w = ∑ I : Finset (Fin m), basisForm data I (w.coeff I) := by
    intro w
    have hfc : ∀ (s : Finset (Finset (Fin m))) (f : Finset (Fin m) → TwistedExteriorForm data)
        (K : Finset (Fin m)), (∑ i ∈ s, f i).coeff K = ∑ i ∈ s, (f i).coeff K := by
      intro s f K
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact congrArg (fun t ↦ (f i).coeff K + t) ih
    ext J
    rw [hfc]
    simp
  conv_lhs => rw [heq x, hsum_left, hsum_left]
  conv_rhs => rw [heq x, hsum_left]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  conv_lhs => rw [heq y, hsum_right, hsum_left]
  conv_rhs => rw [heq y, hsum_left, hsum_right]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  conv_lhs => rw [heq z, hsum_right]
  conv_rhs => rw [heq z, hsum_right, hsum_right]
  refine Finset.sum_congr rfl fun K _ ↦
    mulForm_assoc_basisForm I J K (x.coeff I) (y.coeff J) (z.coeff K)

/-- Associative ring instance on `TwistedExteriorForm data`. -/
instance instRing : Ring (TwistedExteriorForm data) where
  add x y := ⟨fun I ↦ x.coeff I + y.coeff I⟩
  add_assoc _ _ _ := TwistedExteriorForm.ext (funext fun _ ↦ add_assoc _ _ _)
  zero := ⟨fun _ ↦ 0⟩
  zero_add _ := TwistedExteriorForm.ext (funext fun _ ↦ zero_add _)
  add_zero _ := TwistedExteriorForm.ext (funext fun _ ↦ add_zero _)
  nsmul n x := ⟨fun I ↦ n • x.coeff I⟩
  nsmul_zero _ := TwistedExteriorForm.ext (funext fun _ ↦ zero_nsmul _)
  nsmul_succ _ _ := TwistedExteriorForm.ext (funext fun _ ↦ succ_nsmul _ _)
  neg x := ⟨fun I ↦ -x.coeff I⟩
  sub x y := ⟨fun I ↦ x.coeff I - y.coeff I⟩
  zsmul z x := ⟨fun I ↦ z • x.coeff I⟩
  zsmul_zero' _ := TwistedExteriorForm.ext (funext fun _ ↦ zero_zsmul _)
  zsmul_succ' n x := TwistedExteriorForm.ext (funext fun I ↦ by
    change ((n.succ : ℕ) : ℤ) • x.coeff I = (n : ℤ) • x.coeff I + x.coeff I
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := TwistedExteriorForm.ext (funext fun I ↦ by
    change (Int.negSucc n) • x.coeff I = -(((n + 1 : ℕ) : ℤ) • x.coeff I)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ := TwistedExteriorForm.ext (funext fun _ ↦ neg_add_cancel _)
  add_comm _ _ := TwistedExteriorForm.ext (funext fun _ ↦ add_comm _ _)
  sub_eq_add_neg _ _ := TwistedExteriorForm.ext (funext fun _ ↦ sub_eq_add_neg _ _)
  mul x y := ⟨fun K ↦ ∑ I ∈ K.powerset,
    (wedgeCoeff data I (K \ I)) • (twistAut data (K \ I) (x.coeff I) * y.coeff (K \ I))⟩
  one := ⟨fun I ↦ if I = ∅ then 1 else 0⟩
  left_distrib := by exact mulForm_add_right
  right_distrib := by exact mulForm_add_left
  zero_mul := by exact mulForm_zero_left
  mul_zero := by exact mulForm_zero_right
  one_mul := by exact mulForm_one_left
  mul_one := by exact mulForm_one_right
  mul_assoc := by exact mulForm_assoc
  natCast n := ⟨fun I ↦ if I = ∅ then (n : A) else 0⟩
  natCast_zero := by ext I; change (if I = ∅ then ((0 : ℕ) : A) else 0) = 0; simp
  natCast_succ n := by
    ext I
    change (if I = ∅ then ((n + 1 : ℕ) : A) else 0) =
      (if I = ∅ then (n : A) else 0) + (if I = ∅ then (1 : A) else 0)
    split_ifs <;> simp
  intCast z := ⟨fun I ↦ if I = ∅ then (z : A) else 0⟩
  intCast_ofNat n := by
    ext I
    change (if I = ∅ then ((n : ℤ) : A) else 0) = (if I = ∅ then (n : A) else 0)
    split_ifs <;> simp
  intCast_negSucc n := by
    ext I
    change (if I = ∅ then (Int.negSucc n : A) else 0) = -(if I = ∅ then ((n + 1 : ℕ) : A) else 0)
    split_ifs <;> simp [Int.cast_negSucc]

@[simp]
theorem zero_coeff (I : Finset (Fin m)) : (0 : TwistedExteriorForm data).coeff I = 0 := by rfl

@[simp]
theorem add_coeff (x y : TwistedExteriorForm data) (I : Finset (Fin m)) :
    (x + y).coeff I = x.coeff I + y.coeff I := by rfl

@[simp]
theorem neg_coeff (x : TwistedExteriorForm data) (I : Finset (Fin m)) :
    (-x).coeff I = -x.coeff I := by rfl

@[simp]
theorem sub_coeff (x y : TwistedExteriorForm data) (I : Finset (Fin m)) :
    (x - y).coeff I = x.coeff I - y.coeff I := by rfl

/-- Coefficient formula for natural-number scalar multiplication on `TwistedExteriorForm data`. -/
theorem nsmul_coeff (n : ℕ) (x : TwistedExteriorForm data) (I : Finset (Fin m)) :
    (n • x).coeff I = n • x.coeff I := by rfl

/-- Coefficient formula for integer scalar multiplication on `TwistedExteriorForm data`. -/
theorem zsmul_coeff (z : ℤ) (x : TwistedExteriorForm data) (I : Finset (Fin m)) :
    (z • x).coeff I = z • x.coeff I := by rfl

@[simp]
theorem one_coeff (I : Finset (Fin m)) :
    (1 : TwistedExteriorForm data).coeff I = if I = ∅ then 1 else 0 := by
  rfl

/-- Coefficient formula for the product of two twisted exterior forms. -/
theorem mul_coeff (x y : TwistedExteriorForm data) (K : Finset (Fin m)) :
    (x * y).coeff K = ∑ I ∈ K.powerset,
      (wedgeCoeff data I (K \ I)) • (twistAut data (K \ I) (x.coeff I) * y.coeff (K \ I)) := by
  rfl

@[simp]
theorem basisForm_zero (data : TwistedMultiDerivation k A m) (I : Finset (Fin m)) :
    basisForm data I 0 = 0 := by
  ext J; simp

/-- Additivity of `basisForm` in its `A`-coefficient. -/
theorem basisForm_add (data : TwistedMultiDerivation k A m) (I : Finset (Fin m)) (a b : A) :
    basisForm data I (a + b) = basisForm data I a + basisForm data I b := by
  ext J; rw [add_coeff, basisForm_coeff, basisForm_coeff, basisForm_coeff]
  split_ifs <;> simp

/-- Coefficient extraction for a finite sum of twisted exterior forms. -/
theorem finset_sum_coeff {κ : Type*} (s : Finset κ) (f : κ → TwistedExteriorForm data)
    (K : Finset (Fin m)) : (∑ i ∈ s, f i).coeff K = ∑ i ∈ s, (f i).coeff K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_coeff, ih]

/-- Basis-monomial decomposition of an arbitrary twisted exterior form. -/
theorem eq_sum_basisForm (x : TwistedExteriorForm data) :
    x = ∑ I : Finset (Fin m), basisForm data I (x.coeff I) := by
  ext J
  rw [finset_sum_coeff]
  simp

private lemma algebraMap_commutes (c : k) (x : TwistedExteriorForm data) :
    mulForm (basisForm data ∅ (algebraMap k A c)) x =
      mulForm x (basisForm data ∅ (algebraMap k A c)) := by
  ext K
  rw [mulForm_coeff, mulForm_coeff]
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset K)
    (fun I _ hI ↦ by simp [hI])]
  rw [Finset.sum_eq_single_of_mem K (Finset.mem_powerset.mpr Finset.Subset.rfl)
    (fun I hIK hne ↦ by
      have hne' : K \ I ≠ ∅ := fun h ↦
        hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hIK)
          (Finset.sdiff_eq_empty_iff_subset.mp h))
      simp [hne'])]
  simp [Algebra.commutes]

private lemma algebraMap_smul_def (c : k) (x : TwistedExteriorForm data) :
    (⟨fun I ↦ c • x.coeff I⟩ : TwistedExteriorForm data) =
      mulForm (basisForm data ∅ (algebraMap k A c)) x := by
  ext K
  rw [mulForm_coeff]
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset K)
    (fun I _ hI ↦ by simp [hI])]
  simp [Algebra.smul_def]

/-- Associative `k`-algebra instance on `TwistedExteriorForm data`. -/
instance instAlgebraK : Algebra k (TwistedExteriorForm data) where
  smul c x := ⟨fun I ↦ c • x.coeff I⟩
  algebraMap :=
    { toFun := fun c ↦ basisForm data ∅ (algebraMap k A c)
      map_one' := by ext I; simp [one_coeff, basisForm_coeff]
      map_mul' := fun a b ↦ by
        ext I
        change (basisForm data ∅ (algebraMap k A (a * b))).coeff I =
          (mulForm (basisForm data ∅ (algebraMap k A a))
            (basisForm data ∅ (algebraMap k A b))).coeff I
        rw [mulForm_basisForm]
        simp [map_mul]
      map_zero' := by ext I; simp
      map_add' := fun a b ↦ by rw [map_add, basisForm_add] }
  commutes' := by exact algebraMap_commutes
  smul_def' := by exact algebraMap_smul_def

@[simp]
theorem smul_coeff (c : k) (x : TwistedExteriorForm data) (I : Finset (Fin m)) :
    (c • x).coeff I = c • x.coeff I := by
  rfl

/-- `k`-linearity of `basisForm` in its `A`-coefficient. -/
theorem basisForm_smul (data : TwistedMultiDerivation k A m) (I : Finset (Fin m)) (c : k)
    (a : A) : basisForm data I (c • a) = c • basisForm data I a := by
  ext J; rw [smul_coeff, basisForm_coeff, basisForm_coeff]; split_ifs <;> simp

/-- Multiplication law for elementary basis forms `dx_I · a` and `dx_J · b`. -/
theorem basisForm_mul_basisForm (I J : Finset (Fin m)) (a b : A) :
    basisForm data I a * basisForm data J b =
      if Disjoint I J then
        wedgeCoeff data I J • basisForm data (I ∪ J) (twistAut data J a * b)
      else 0 := by
  change mulForm (basisForm data I a) (basisForm data J b) = _
  rw [mulForm_basisForm]
  split_ifs with h
  · ext K
    rw [smul_coeff]
  · rfl

/-- Embedding `ι : A →ₐ[k] TwistedExteriorForm data` placing `A` in degree `0`. -/
def iota (data : TwistedMultiDerivation k A m) : A →ₐ[k] TwistedExteriorForm data where
  toFun a := basisForm data ∅ a
  map_one' := by ext I; simp [one_coeff]
  map_mul' a b := by
    rw [basisForm_mul_basisForm]
    simp
  map_zero' := by ext I; simp
  map_add' a b := basisForm_add data ∅ a b
  commutes' c := by rfl

@[simp]
theorem iota_apply (data : TwistedMultiDerivation k A m) (a : A) :
    iota data a = basisForm data ∅ a := by
  rfl

/-- Injectivity of the degree-zero inclusion `iota data`. -/
theorem iota_injective (data : TwistedMultiDerivation k A m) : Function.Injective (iota data) := by
  intro a b h
  have := congrArg (fun x : TwistedExteriorForm data ↦ x.coeff ∅) h
  simpa using this

/-- Degree-1 coordinate generator `dx_i` (`0 ≤ i < m`). -/
def dx (data : TwistedMultiDerivation k A m) (i : Fin m) : TwistedExteriorForm data :=
  basisForm data {i} 1

@[simp]
theorem dx_apply (data : TwistedMultiDerivation k A m) (i : Fin m) :
    dx data i = basisForm data {i} 1 := by
  rfl

/-- Left multiplication of an elementary basis form by a zero-form `iota data a`. -/
theorem iota_mul_basisForm (I : Finset (Fin m)) (a b : A) :
    iota data a * basisForm data I b = basisForm data I (twistAut data I a * b) := by
  rw [iota_apply, basisForm_mul_basisForm]
  simp

/-- Right multiplication of an elementary basis form by a zero-form `iota data b`. -/
theorem basisForm_mul_iota (I : Finset (Fin m)) (a b : A) :
    basisForm data I a * iota data b = basisForm data I (a * b) := by
  rw [iota_apply, basisForm_mul_basisForm]
  simp

/-- Factorization of `basisForm data I a` into `basisForm data I 1 * iota data a`. -/
theorem basisForm_eq_basisForm_one_mul_iota (I : Finset (Fin m)) (a : A) :
    basisForm data I a = basisForm data I 1 * iota data a := by
  rw [basisForm_mul_iota, one_mul]

/-- Square vanishing `dx_i ∧ dx_i = 0`. -/
theorem dx_mul_dx_self (data : TwistedMultiDerivation k A m) (i : Fin m) :
    dx data i * dx data i = 0 := by
  rw [dx_apply, basisForm_mul_basisForm]
  simp

/-- Ordered product `dx_i ∧ dx_j = dx_{i,j}` for `i < j`. -/
theorem dx_mul_dx_of_lt (data : TwistedMultiDerivation k A m) {i j : Fin m} (hij : i < j) :
    dx data i * dx data j = basisForm data {i, j} 1 := by
  rw [dx_apply, dx_apply, basisForm_mul_basisForm]
  have hd : Disjoint ({i} : Finset (Fin m)) {j} := Finset.disjoint_singleton.mpr hij.ne
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h), wedgeCoeff_singleton_lt data hij, one_smul,
    Finset.singleton_union, map_one, one_mul]

/-- Reversed product `dx_j ∧ dx_i = -(lam i j) • (dx_i ∧ dx_j)` for `i < j`. -/
theorem dx_mul_dx_of_gt (data : TwistedMultiDerivation k A m) {i j : Fin m} (hij : i < j) :
    dx data j * dx data i = -((data.lam i j : k) • (dx data i * dx data j)) := by
  rw [dx_mul_dx_of_lt data hij, dx_apply, dx_apply, basisForm_mul_basisForm]
  have hd : Disjoint ({j} : Finset (Fin m)) {i} := Finset.disjoint_singleton.mpr hij.ne'
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h), wedgeCoeff_singleton_gt data hij, neg_smul,
    Finset.singleton_union, Finset.pair_comm, map_one, one_mul]

end AlgebraStructure

section GradingAndDifferential

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A] {m : ℕ}
  {data : TwistedMultiDerivation k A m}

/-- Degree-`p` homogeneous piece `Ω^p(A)` consisting of forms supported on subsets of size `p`. -/
def grade (data : TwistedMultiDerivation k A m) (p : ℤ) :
    Submodule k (TwistedExteriorForm data) where
  carrier := { x | ∀ I : Finset (Fin m), (I.card : ℤ) ≠ p → x.coeff I = 0 }
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy I hI := by simp [hx I hI, hy I hI]
  smul_mem' c {x} hx I hI := by simp [hx I hI]

@[simp]
theorem mem_grade_iff (p : ℤ) (x : TwistedExteriorForm data) :
    x ∈ grade data p ↔ ∀ I : Finset (Fin m), (I.card : ℤ) ≠ p → x.coeff I = 0 := by
  rfl

/-- Homogeneous degree of `basisForm data I a`. -/
theorem basisForm_mem_grade (I : Finset (Fin m)) (a : A) :
    basisForm data I a ∈ grade data (I.card : ℤ) := by
  rw [mem_grade_iff]
  intro J hJ
  have hne : J ≠ I := fun h ↦ hJ (congrArg (fun S : Finset (Fin m) ↦ (S.card : ℤ)) h)
  simp [hne]

private def gradePiece (data : TwistedMultiDerivation k A m) (p : ℤ)
    (x : TwistedExteriorForm data) : grade data p :=
  ⟨⟨fun I ↦ if (I.card : ℤ) = p then x.coeff I else 0⟩,
    (mem_grade_iff p _).mpr fun I hI ↦ by simp [hI]⟩

private lemma gradePiece_coeff (p : ℤ) (x : TwistedExteriorForm data) (I : Finset (Fin m)) :
    (gradePiece data p x).1.coeff I = if (I.card : ℤ) = p then x.coeff I else 0 :=
  rfl

private def decomposeForm (data : TwistedMultiDerivation k A m)
    (x : TwistedExteriorForm data) : ⨁ p : ℤ, grade data p :=
  ∑ p : Fin (m + 1), DirectSum.of (fun i : ℤ ↦ grade data i) (p : ℤ) (gradePiece data p x)

/-- Graded `k`-algebra instance `GradedAlgebra (grade data)` on `TwistedExteriorForm data`. -/
instance instGradedAlgebra : GradedAlgebra (grade data) where
  one_mem := by
    rw [mem_grade_iff]
    intro I hI
    have hne : I ≠ ∅ := fun h ↦ hI (by subst h; simp)
    simp [hne]
  mul_mem {p q} x y hx hy := by
    rw [mem_grade_iff]
    intro K hK
    rw [mul_coeff]
    refine Finset.sum_eq_zero fun I hIK ↦ ?_
    have hcard : (I.card : ℤ) + ((K \ I).card : ℤ) = (K.card : ℤ) := by
      have hc := Finset.card_sdiff_add_card_inter K I
      rw [Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hIK), add_comm] at hc
      exact_mod_cast hc
    by_cases hI : (I.card : ℤ) = p
    · have hKI : ((K \ I).card : ℤ) ≠ q := fun h ↦ hK (by omega)
      simp [(mem_grade_iff q y).mp hy (K \ I) hKI]
    · simp [(mem_grade_iff p x).mp hx I hI]
  decompose' x := ∑ p : Fin (m + 1),
    DirectSum.of (fun i : ℤ ↦ grade data i) (p : ℤ)
      ⟨⟨fun I ↦ if (I.card : ℤ) = p then x.coeff I else 0⟩,
        by rw [mem_grade_iff]; intro I hI; simp [hI]⟩
  left_inv x := by
    have hsum : ∀ (S : Finset (Fin (m + 1))),
        (DirectSum.coeAddMonoidHom (grade data)) (∑ p ∈ S,
            DirectSum.of (fun i : ℤ ↦ grade data i) (p : ℤ) (gradePiece data p x)) =
          ⟨fun I ↦ if I.card ∈ Finset.image Fin.val S then x.coeff I else 0⟩ := by
      intro S
      induction S using Finset.induction_on with
      | empty => ext I; simp
      | insert p s hp ih =>
        rw [Finset.sum_insert hp, map_add, DirectSum.coeAddMonoidHom_of, ih]
        ext I
        rw [add_coeff]
        change (gradePiece data (p : ℤ) x).1.coeff I +
            (if I.card ∈ Finset.image Fin.val s then x.coeff I else 0) =
          if I.card ∈ Finset.image Fin.val (insert p s) then x.coeff I else 0
        rw [gradePiece_coeff]
        by_cases hIp : I.card = p.1
        · have hnot : I.card ∉ Finset.image Fin.val s := by
            rw [Finset.mem_image]
            rintro ⟨q, hqs, hqp⟩
            exact hp (Fin.ext (hqp.trans hIp) ▸ hqs)
          have hIpe : (I.card : ℤ) = (p : ℤ) := by exact_mod_cast hIp
          have hin : I.card ∈ Finset.image Fin.val (insert p s) :=
            Finset.mem_image.mpr ⟨p, Finset.mem_insert_self p s, hIp.symm⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_left_iff.mpr fun h ↦ absurd hIpe h,
            ite_eq_left_iff.mpr fun h ↦ absurd hin h, add_zero]
        · have hIpz : (I.card : ℤ) ≠ (p : ℤ) := by exact_mod_cast hIp
          have hiff : (I.card ∈ Finset.image Fin.val (insert p s)) ↔
              (I.card ∈ Finset.image Fin.val s) := by
            simp only [Finset.mem_image, Finset.mem_insert]
            refine ⟨fun ⟨q, hq, hqe⟩ ↦ hq.elim (fun h ↦ absurd (hqe ▸ congrArg Fin.val h) hIp)
              fun h ↦ ⟨q, h, hqe⟩, fun ⟨q, hq, hqe⟩ ↦ ⟨q, Or.inr hq, hqe⟩⟩
          simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hIpz, zero_add, hiff]
    change (DirectSum.coeAddMonoidHom (grade data)) (decomposeForm data x) = x
    rw [decomposeForm, hsum]
    ext I
    have hlt : I.card < m + 1 := Nat.lt_succ_of_le (by simpa using Finset.card_le_univ I)
    have hmem : I.card ∈ Finset.image Fin.val (Finset.univ : Finset (Fin (m + 1))) :=
      Finset.mem_image.mpr ⟨⟨I.card, hlt⟩, Finset.mem_univ _, rfl⟩
    simp [hmem]
  right_inv y := by
    change decomposeForm data ((DirectSum.coeAddMonoidHom (grade data)) y) = y
    have hgp0 : ∀ p : ℤ, gradePiece data p 0 = 0 := fun p ↦ Subtype.ext (by
      ext I; simp [gradePiece_coeff])
    have hdecomp0 : decomposeForm data 0 = 0 := by
      simp [decomposeForm, hgp0]
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero, hdecomp0]
    | of p z =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hp : 0 ≤ p ∧ p ≤ m
      · have hplt : p.toNat < m + 1 := by omega
        let pFin : Fin (m + 1) := ⟨p.toNat, hplt⟩
        have hp_coe : (pFin : ℤ) = p := by dsimp [pFin]; omega
        rw [decomposeForm]
        have hzero : ∀ q ∈ (Finset.univ : Finset (Fin (m + 1))), q ≠ pFin →
            DirectSum.of (fun i : ℤ ↦ grade data i) (q : ℤ) (gradePiece data q z.1) = 0 := by
          intro q _ hqp
          have hne : (q : ℤ) ≠ p := fun h ↦ hqp (Fin.ext (by omega))
          have hgp : gradePiece data (q : ℤ) z.1 = 0 := by
            ext I; rw [gradePiece_coeff]; split_ifs with hI
            · exact (mem_grade_iff p z.1).mp z.2 I (hI ▸ hne)
            · rfl
          rw [hgp, map_zero]
        rw [Finset.sum_eq_single_of_mem pFin (Finset.mem_univ _) hzero]
        have hz_coe : ∀ (q : ℤ), q = p →
            DirectSum.of (fun i : ℤ ↦ grade data i) q (gradePiece data q z.1) =
              DirectSum.of (fun i : ℤ ↦ grade data i) p z := by
          rintro q rfl
          congr 1
          ext I
          rw [gradePiece_coeff]
          split_ifs with hI
          · rfl
          · exact ((mem_grade_iff q z.1).mp z.2 I hI).symm
        exact hz_coe (pFin : ℤ) hp_coe
      · have hz0 : z = 0 := by
          ext I
          refine (mem_grade_iff p z.1).mp z.2 I fun hI ↦ hp ⟨by omega, ?_⟩
          have hc : I.card ≤ m := by simpa using Finset.card_le_univ I
          omega
        subst hz0
        rw [ZeroMemClass.coe_zero, hdecomp0, map_zero]
    | add a b iha ihb =>
      have hdecomp_add : ∀ u v : TwistedExteriorForm data,
          decomposeForm data (u + v) = decomposeForm data u + decomposeForm data v := by
        intro u v
        simp only [decomposeForm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hgp : gradePiece data (p : ℤ) (u + v) =
            gradePiece data (p : ℤ) u + gradePiece data (p : ℤ) v := by
          ext I; simp only [gradePiece_coeff, add_coeff, Submodule.coe_add]; split_ifs <;> simp
        rw [hgp, map_add]
      rw [map_add, hdecomp_add, iha, ihb]

private def dFun (data : TwistedMultiDerivation k A m) (x : TwistedExteriorForm data) :
    TwistedExteriorForm data where
  coeff K := ∑ r ∈ K,
    (((K.erase r).card : ℤ).negOnePow : ℤ) •
      (wedgeCoeff data (K.erase r) {r} • data.partialDeriv r (x.coeff (K.erase r)))

private lemma dFun_add (data : TwistedMultiDerivation k A m) (x y : TwistedExteriorForm data) :
    dFun data (x + y) = dFun data x + dFun data y := by
  ext K
  simp only [dFun, add_coeff, map_add, smul_add, Finset.sum_add_distrib]

private lemma dFun_smul (data : TwistedMultiDerivation k A m) (c : k)
    (x : TwistedExteriorForm data) : dFun data (c • x) = c • dFun data x := by
  ext K
  simp only [dFun, smul_coeff, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_comm (wedgeCoeff data (K.erase r) {r}) c,
    smul_comm (((K.erase r).card : ℤ).negOnePow : ℤ) c]

/-- Exterior derivative `d : Ω_*(A) →ₗ[k] Ω_{*+1}(A)` defined by
`d(dx_I · a) = (-1)^{|I|} ∑_{r ∉ I} (dx_I ∧ dx_r) · ∂_r(a)`. -/
def dLinearMap (data : TwistedMultiDerivation k A m) :
    TwistedExteriorForm data →ₗ[k] TwistedExteriorForm data where
  toFun x := ⟨fun K ↦ ∑ r ∈ K,
    (((K.erase r).card : ℤ).negOnePow : ℤ) •
      (wedgeCoeff data (K.erase r) {r} • data.partialDeriv r (x.coeff (K.erase r)))⟩
  map_add' := by exact dFun_add data
  map_smul' := by exact dFun_smul data

@[simp]
theorem dLinearMap_coeff (data : TwistedMultiDerivation k A m) (x : TwistedExteriorForm data)
    (K : Finset (Fin m)) :
    (dLinearMap data x).coeff K = ∑ r ∈ K,
      (((K.erase r).card : ℤ).negOnePow : ℤ) •
        (wedgeCoeff data (K.erase r) {r} • data.partialDeriv r (x.coeff (K.erase r))) := by
  rfl

/-- Evaluation of `dLinearMap` on an elementary basis form `dx_I · a`. -/
theorem dLinearMap_basisForm (I : Finset (Fin m)) (a : A) :
    dLinearMap data (basisForm data I a) =
      ((I.card : ℤ).negOnePow : ℤ) •
        ∑ r ∈ Finset.univ \ I,
          wedgeCoeff data I {r} • basisForm data (insert r I) (data.partialDeriv r a) := by
  ext K
  rw [dLinearMap_coeff, zsmul_coeff, finset_sum_coeff, Finset.smul_sum]
  by_cases h : ∃ r : Fin m, r ∉ I ∧ K = insert r I
  · obtain ⟨r, hrI, rfl⟩ := h
    have hrK : r ∈ insert r I := Finset.mem_insert_self r I
    have hKer : (insert r I).erase r = I := Finset.erase_insert hrI
    rw [Finset.sum_eq_single_of_mem r hrK (fun s hsK hsr ↦ by
      have hne : (insert r I).erase s ≠ I := fun heq ↦ hsr <| by
        have hns : s ∉ (insert r I).erase s := Finset.notMem_erase s _
        rw [heq] at hns
        rcases Finset.mem_insert.mp hsK with rfl | hsI
        · exact absurd rfl hsr
        · exact absurd hsI hns
      simp [hne])]
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrI⟩)
      (fun s hs hsr ↦ by
        have hsI : s ∉ I := (Finset.mem_sdiff.mp hs).2
        have hne : insert r I ≠ insert s I := fun heq ↦ hsr <| by
          have hs_mem : s ∈ insert r I := heq ▸ Finset.mem_insert_self s I
          rcases Finset.mem_insert.mp hs_mem with rfl | hmem
          · rfl
          · exact absurd hmem hsI
        simp [hne])]
    simp only [hKer, basisForm_coeff, ↓reduceIte, smul_coeff]
  · push Not at h
    have hL : ∑ r ∈ K, (((K.erase r).card : ℤ).negOnePow : ℤ) •
        (wedgeCoeff data (K.erase r) {r} •
          data.partialDeriv r ((basisForm data I a).coeff (K.erase r))) = 0 :=
      Finset.sum_eq_zero fun r hrK ↦ by
        have hne : K.erase r ≠ I := fun heq ↦ h r (heq ▸ Finset.notMem_erase r K)
          ((Finset.insert_erase hrK).symm.trans (congrArg (insert r) heq))
        simp [hne]
    have hR : ∑ r ∈ Finset.univ \ I, ((I.card : ℤ).negOnePow : ℤ) •
        (wedgeCoeff data I {r} •
          basisForm data (insert r I) (data.partialDeriv r a)).coeff K = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hne : K ≠ insert r I := h r (Finset.mem_sdiff.mp hr).2
        simp [hne]
    rw [hL, hR]

/-- Evaluation of `dLinearMap` on a degree-zero form `iota data a`. -/
theorem dLinearMap_iota (data : TwistedMultiDerivation k A m) (a : A) :
    dLinearMap data (iota data a) = ∑ r : Fin m, dx data r * iota data (data.partialDeriv r a) := by
  rw [iota_apply, dLinearMap_basisForm]
  have hins : ∀ r : Fin m, insert r (∅ : Finset (Fin m)) = {r} := fun _ ↦ rfl
  simp only [Finset.card_empty, Nat.cast_zero, Int.negOnePow_zero, Units.val_one,
    Finset.sdiff_empty, wedgeCoeff_empty_left, one_smul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hins r, dx_apply, basisForm_mul_iota, one_mul]

/-- The exterior derivative `dLinearMap data` increases form degree by `1`. -/
theorem dLinearMap_mem_grade {p : ℤ} {x : TwistedExteriorForm data} (hx : x ∈ grade data p) :
    dLinearMap data x ∈ grade data (p + 1) := by
  rw [mem_grade_iff]
  intro K hK
  rw [dLinearMap_coeff]
  refine Finset.sum_eq_zero fun r hrK ↦ ?_
  have hcard : (K.erase r).card + 1 = K.card := Finset.card_erase_add_one hrK
  have hne : ((K.erase r).card : ℤ) ≠ p := fun h ↦ hK (by omega)
  simp [(mem_grade_iff p x).mp hx (K.erase r) hne]

private lemma antisymm_double_sum_eq_zero {M : Type*} [AddCommGroup M] (S : Finset (Fin m))
    (T : Fin m → Fin m → M) (hT : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → T r s + T s r = 0) :
    (∑ r ∈ S, ∑ s ∈ S.erase r, T r s) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hsplit : ∀ r ∈ S, (insert a S).erase r = insert a (S.erase r) := fun r hr ↦ by
      have har : a ≠ r := fun h ↦ ha (h ▸ hr)
      ext u
      simp only [Finset.mem_erase, Finset.mem_insert]
      by_cases hua : u = a
      · simp [hua, har]
      · simp [hua]
    have ha_erase : (insert a S).erase a = S := Finset.erase_insert ha
    rw [Finset.sum_insert ha, ha_erase]
    have hinner : ∑ r ∈ S, ∑ s ∈ (insert a S).erase r, T r s =
        ∑ r ∈ S, (T r a + ∑ s ∈ S.erase r, T r s) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [hsplit r hr, Finset.sum_insert (fun hm ↦ ha (Finset.mem_of_mem_erase hm))]
    rw [hinner, Finset.sum_add_distrib, ← add_assoc, ← Finset.sum_add_distrib]
    have hzero1 : ∑ r ∈ S, (T a r + T r a) = 0 :=
      Finset.sum_eq_zero fun r hr ↦
        hT a (Finset.mem_insert_self a S) r (Finset.mem_insert_of_mem hr) (fun h ↦ ha (h ▸ hr))
    have hzero2 : ∑ r ∈ S, ∑ s ∈ S.erase r, T r s = 0 :=
      ih fun r hr s hs hrs ↦
        hT r (Finset.mem_insert_of_mem hr) s (Finset.mem_insert_of_mem hs) hrs
    rw [hzero1, hzero2, zero_add]

private lemma dLinearMap_sq_basisForm (I : Finset (Fin m)) (a : A) :
    dLinearMap data (dLinearMap data (basisForm data I a)) = 0 := by
  classical
  rw [dLinearMap_basisForm, map_zsmul, map_sum]
  let S := Finset.univ \ I
  let T : Fin m → Fin m → TwistedExteriorForm data := fun r s ↦
    (wedgeCoeff data I {r} * wedgeCoeff data (insert r I) {s}) •
      basisForm data (insert s (insert r I)) (data.partialDeriv s (data.partialDeriv r a))
  have hterm : ∀ r ∈ S,
      dLinearMap data (wedgeCoeff data I {r} •
          basisForm data (insert r I) (data.partialDeriv r a)) =
        -(((I.card : ℤ).negOnePow : ℤ) • ∑ s ∈ S.erase r, T r s) := by
    intro r hr
    have hrI : r ∉ I := (Finset.mem_sdiff.mp hr).2
    rw [map_smul, dLinearMap_basisForm, Finset.card_insert_of_notMem hrI, Nat.cast_add,
      Nat.cast_one, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg,
      Units.val_one, mul_neg_one, neg_zsmul, smul_neg]
    congr 1
    have hsdiff : Finset.univ \ insert r I = S.erase r := by
      ext s; simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, Finset.mem_insert,
        true_and, not_or]
    rw [hsdiff, smul_comm (wedgeCoeff data I {r})]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact smul_smul _ _ _
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, smul_neg, ← Finset.smul_sum]
  have hT : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → T r s + T s r = 0 := by
    intro r hr s hs hrs
    have hlt_symm : ∀ {u v : Fin m}, u < v → u ∈ S → v ∈ S → T u v + T v u = 0 := by
      intro u v huv _ _
      have hcomm : insert v (insert u I) = insert u (insert v I) := Finset.insert_comm v u I
      have hc1 : wedgeCoeff data I {u} * wedgeCoeff data (insert u I) {v} =
          wedgeCoeff data I ({u, v} : Finset (Fin m)) := by
        rw [← Finset.union_singleton (s := I) u, wedgeCoeff_assoc,
          wedgeCoeff_singleton_lt data huv, one_mul, Finset.singleton_union]
      have hc2 : wedgeCoeff data I {v} * wedgeCoeff data (insert v I) {u} =
          -((data.lam u v : k) * wedgeCoeff data I ({u, v} : Finset (Fin m))) := by
        rw [← Finset.union_singleton (s := I) v, wedgeCoeff_assoc,
          wedgeCoeff_singleton_gt data huv, Finset.singleton_union, Finset.pair_comm]
        ring
      dsimp only [T]
      rw [hcomm, hc1, hc2, data.partialDeriv_comm huv a, basisForm_smul, smul_comm, ← mul_smul,
        neg_smul, add_neg_cancel]
    rcases lt_or_gt_of_ne hrs with huv | huv
    · exact hlt_symm huv hr hs
    · rw [add_comm]
      exact hlt_symm huv hs hr
  rw [antisymm_double_sum_eq_zero S T hT]
  simp

/-- Nilpotency identity `dLinearMap data (dLinearMap data x) = 0`. -/
theorem dLinearMap_sq (data : TwistedMultiDerivation k A m) (x : TwistedExteriorForm data) :
    dLinearMap data (dLinearMap data x) = 0 := by
  rw [eq_sum_basisForm x, map_sum, map_sum]
  exact Finset.sum_eq_zero fun I _ ↦ dLinearMap_sq_basisForm I (x.coeff I)

private lemma wedgeCoeff_insert_mul_eq {data : TwistedMultiDerivation k A m}
    (I J : Finset (Fin m)) {r : Fin m} (hrJ : r ∉ J) :
    wedgeCoeff data I {r} * wedgeCoeff data (insert r I) J =
      ((J.card : ℤ).negOnePow : ℤ) •
        (wedgeCoeff data I J * wedgeCoeff data (I ∪ J) {r} *
          ∏ j ∈ J, (skewQ data.lam j r : k)) := by
  have h1 : wedgeCoeff data I {r} * wedgeCoeff data (insert r I) J =
      wedgeCoeff data {r} J * wedgeCoeff data I ({r} ∪ J) := by
    rw [← Finset.union_singleton (s := I) r, wedgeCoeff_assoc]
  have h2 : wedgeCoeff data I ({r} ∪ J) = wedgeCoeff data I (J ∪ {r}) := by
    rw [Finset.union_comm {r} J]
  have h3 : wedgeCoeff data J {r} * wedgeCoeff data I (J ∪ {r}) =
      wedgeCoeff data I J * wedgeCoeff data (I ∪ J) {r} :=
    (wedgeCoeff_assoc data I J {r}).symm
  rw [h1, h2, wedgeCoeff_singleton_swap data hrJ]
  simp only [zsmul_eq_mul]
  calc (((J.card : ℤ).negOnePow : ℤ) : k) *
        ((∏ i ∈ J, (skewQ data.lam i r : k)) * wedgeCoeff data J {r}) *
        wedgeCoeff data I (J ∪ {r})
      = (((J.card : ℤ).negOnePow : ℤ) : k) *
          ((wedgeCoeff data J {r} * wedgeCoeff data I (J ∪ {r})) *
            ∏ i ∈ J, (skewQ data.lam i r : k)) := by ring
    _ = (((J.card : ℤ).negOnePow : ℤ) : k) *
          (wedgeCoeff data I J * wedgeCoeff data (I ∪ J) {r} *
            ∏ i ∈ J, (skewQ data.lam i r : k)) := by rw [h3]

private lemma dLinearMap_leibniz_basisForm (I J : Finset (Fin m)) (a b : A) :
    dLinearMap data (basisForm data I a * basisForm data J b) =
      dLinearMap data (basisForm data I a) * basisForm data J b +
        ((I.card : ℤ).negOnePow : ℤ) •
          (basisForm data I a * dLinearMap data (basisForm data J b)) := by
  classical
  by_cases hIJ : Disjoint I J
  · have hlhs : dLinearMap data (basisForm data I a * basisForm data J b) =
        (((I.card + J.card : ℕ) : ℤ).negOnePow : ℤ) •
          ∑ r ∈ Finset.univ \ (I ∪ J),
            (wedgeCoeff data I J * wedgeCoeff data (I ∪ J) {r}) •
              basisForm data (insert r (I ∪ J)) (data.partialDeriv r (twistAut data J a * b)) := by
      rw [basisForm_mul_basisForm, ite_eq_left_iff.mpr (fun h ↦ absurd hIJ h), map_smul,
        dLinearMap_basisForm, Finset.card_union_of_disjoint hIJ,
        smul_comm (wedgeCoeff data I J)]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ smul_smul _ _ _
    have hlhs_split : dLinearMap data (basisForm data I a * basisForm data J b) =
        ((((I.card : ℤ) + J.card).negOnePow : ℤ) •
          ∑ r ∈ Finset.univ \ (I ∪ J),
            (wedgeCoeff data I J * wedgeCoeff data (I ∪ J) {r} *
              ∏ j ∈ J, (skewQ data.lam j r : k)) •
              basisForm data (insert r (I ∪ J)) (twistAut data J (data.partialDeriv r a) * b)) +
        ((((I.card : ℤ) + J.card).negOnePow : ℤ) •
          ∑ r ∈ Finset.univ \ (I ∪ J),
            (wedgeCoeff data I J * wedgeCoeff data (I ∪ J) {r}) •
              basisForm data (insert r (I ∪ J))
                (twistAut data (insert r J) a * data.partialDeriv r b)) := by
      rw [hlhs, Nat.cast_add, ← smul_add]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrJ : r ∉ J := fun h ↦ (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right I h)
      rw [data.partialDeriv_leibniz, partialDeriv_twistAut data hrJ, smul_mul_assoc,
        ← twistAut_insert data hrJ, basisForm_add, basisForm_smul, smul_add, smul_smul]
    have hrhs1 : dLinearMap data (basisForm data I a) * basisForm data J b =
        (((I.card : ℤ) + J.card).negOnePow : ℤ) •
          ∑ r ∈ Finset.univ \ (I ∪ J),
            (wedgeCoeff data I J * wedgeCoeff data (I ∪ J) {r} *
              ∏ j ∈ J, (skewQ data.lam j r : k)) •
              basisForm data (insert r (I ∪ J)) (twistAut data J (data.partialDeriv r a) * b) := by
      rw [dLinearMap_basisForm, smul_mul_assoc, Finset.sum_mul]
      have hterm1 : ∑ r ∈ Finset.univ \ I,
          (wedgeCoeff data I {r} • basisForm data (insert r I) (data.partialDeriv r a)) *
            basisForm data J b =
          ∑ r ∈ Finset.univ \ (I ∪ J),
            ((J.card : ℤ).negOnePow : ℤ) •
              ((wedgeCoeff data I J * wedgeCoeff data (I ∪ J) {r} *
                ∏ j ∈ J, (skewQ data.lam j r : k)) •
                basisForm data (insert r (I ∪ J))
                  (twistAut data J (data.partialDeriv r a) * b)) := by
        have hsub : Finset.univ \ (I ∪ J) ⊆ Finset.univ \ I := by
          intro r hr
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hr ⊢
          exact hr.1
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrJ : r ∉ J := fun h ↦ (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right I h)
          have hdisj : Disjoint (insert r I) J := Finset.disjoint_insert_left.mpr ⟨hrJ, hIJ⟩
          rw [smul_mul_assoc, basisForm_mul_basisForm, ite_eq_left_iff.mpr (fun h ↦ absurd hdisj h),
            smul_smul, wedgeCoeff_insert_mul_eq I J hrJ, Finset.insert_union, smul_assoc]
        · intro r hrI hrIJ
          have hrJ : r ∈ J := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
              at hrI hrIJ
            exact Classical.byContradiction fun h ↦ hrIJ ⟨hrI, h⟩
          have hndisj : ¬ Disjoint (insert r I) J :=
            fun h ↦ Finset.disjoint_left.mp h (Finset.mem_insert_self r I) hrJ
          rw [smul_mul_assoc, basisForm_mul_basisForm,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hndisj), smul_zero]
      rw [hterm1, Finset.smul_sum]
      simp only [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have hrhs2 : ((I.card : ℤ).negOnePow : ℤ) •
          (basisForm data I a * dLinearMap data (basisForm data J b)) =
        (((I.card : ℤ) + J.card).negOnePow : ℤ) •
          ∑ r ∈ Finset.univ \ (I ∪ J),
            (wedgeCoeff data I J * wedgeCoeff data (I ∪ J) {r}) •
              basisForm data (insert r (I ∪ J))
                (twistAut data (insert r J) a * data.partialDeriv r b) := by
      rw [dLinearMap_basisForm, mul_smul_comm, Finset.mul_sum]
      have hterm2 : ∑ r ∈ Finset.univ \ J,
          basisForm data I a *
            (wedgeCoeff data J {r} • basisForm data (insert r J) (data.partialDeriv r b)) =
          ∑ r ∈ Finset.univ \ (I ∪ J),
            (wedgeCoeff data I J * wedgeCoeff data (I ∪ J) {r}) •
              basisForm data (insert r (I ∪ J))
                (twistAut data (insert r J) a * data.partialDeriv r b) := by
        have hsub : Finset.univ \ (I ∪ J) ⊆ Finset.univ \ J := by
          intro r hr
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hr ⊢
          exact hr.2
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrI : r ∉ I := fun h ↦ (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left J h)
          have hdisj : Disjoint I (insert r J) := Finset.disjoint_insert_right.mpr ⟨hrI, hIJ⟩
          have hset : I ∪ (J ∪ {r}) = insert r (I ∪ J) := by
            ext u; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto
          have hJ : J ∪ {r} = insert r J := by
            ext u; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto
          rw [mul_smul_comm, basisForm_mul_basisForm, ite_eq_left_iff.mpr (fun h ↦ absurd hdisj h),
            smul_smul, ← Finset.union_singleton (s := J) r,
            ← wedgeCoeff_assoc data I J {r}, hset, hJ]
        · intro r hrJ hrIJ
          have hrI : r ∈ I := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
              at hrJ hrIJ
            exact Classical.byContradiction fun h ↦ hrIJ ⟨h, hrJ⟩
          have hndisj : ¬ Disjoint I (insert r J) :=
            fun h ↦ Finset.disjoint_right.mp h (Finset.mem_insert_self r J) hrI
          rw [mul_smul_comm, basisForm_mul_basisForm,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hndisj), smul_zero]
      rw [hterm2, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    rw [hlhs_split, hrhs1, hrhs2]
  · have h1 : basisForm data I a * basisForm data J b = 0 := by
      rw [basisForm_mul_basisForm, ite_eq_right_iff.mpr (fun h ↦ absurd h hIJ)]
    have h2 : dLinearMap data (basisForm data I a) * basisForm data J b = 0 := by
      rw [dLinearMap_basisForm, smul_mul_assoc, Finset.sum_mul]
      rw [Finset.sum_eq_zero fun r _ ↦ ?_, smul_zero]
      have hndisj : ¬ Disjoint (insert r I) J := fun h ↦
        hIJ (Finset.disjoint_of_subset_left (Finset.subset_insert r I) h)
      rw [smul_mul_assoc, basisForm_mul_basisForm,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hndisj), smul_zero]
    have h3 : basisForm data I a * dLinearMap data (basisForm data J b) = 0 := by
      rw [dLinearMap_basisForm, mul_smul_comm, Finset.mul_sum]
      rw [Finset.sum_eq_zero fun r _ ↦ ?_, smul_zero]
      have hndisj : ¬ Disjoint I (insert r J) := fun h ↦
        hIJ (Finset.disjoint_of_subset_right (Finset.subset_insert r J) h)
      rw [mul_smul_comm, basisForm_mul_basisForm,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hndisj), smul_zero]
    rw [h1, map_zero, h2, h3, smul_zero, add_zero]

/-- Graded Leibniz rule `d(x * y) = d(x) * y + (-1)^p • (x * d(y))` for `x ∈ grade data p`. -/
theorem dLinearMap_leibniz {p : ℤ} {x : TwistedExteriorForm data} (hx : x ∈ grade data p)
    (y : TwistedExteriorForm data) :
    dLinearMap data (x * y) =
      dLinearMap data x * y + (p.negOnePow : ℤ) • (x * dLinearMap data y) := by
  have hx_eq : x = ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) ↦ (I.card : ℤ) = p),
      basisForm data I (x.coeff I) := by
    conv_lhs => rw [eq_sum_basisForm x]
    exact (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun I _ hI ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rw [(mem_grade_iff p x).mp hx I hI, basisForm_zero]).symm
  have hy_eq : y = ∑ J : Finset (Fin m), basisForm data J (y.coeff J) := eq_sum_basisForm y
  conv_lhs => rw [hx_eq, hy_eq]
  conv_rhs => rw [hx_eq, hy_eq]
  simp only [Finset.sum_mul, map_sum]
  simp only [Finset.mul_sum, map_sum, Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hpI : (I.card : ℤ) = p := (Finset.mem_filter.mp hI).2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [← hpI]
  exact dLinearMap_leibniz_basisForm I J (x.coeff I) (y.coeff J)

/-- `TauCeti.IsDGAlgebra` instance on `TwistedExteriorForm data`. -/
theorem isDGAlgebra (data : TwistedMultiDerivation k A m) :
    TauCeti.IsDGAlgebra (grade data) (dLinearMap data) where
  map_mem hx := dLinearMap_mem_grade hx
  sq_zero := dLinearMap_sq data
  leibniz hx y := dLinearMap_leibniz hx y

end GradingAndDifferential

end TwistedExteriorForm

end DifferentialCalculus
