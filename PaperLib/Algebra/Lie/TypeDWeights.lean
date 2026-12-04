module

public import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Type-$D_n$ Roots, Fundamental Weights, and the Weyl Vector

Universe-polymorphic type-$D_n$ root and weight combinatorics over arbitrary rings and fields on
top of `TauCeti.DynkinType.TypeDRoot`, `TauCeti.DynkinType.typeDSimpleRoot`, and
`CartanMatrix.D`.

## Main declarations

* `RootSystem.TypeD.signedPairRoot`, `RootSystem.TypeD.signedPairRoot_dotProduct_self`,
  `RootSystem.TypeD.typeDRoot_dotProduct_self`,
  `RootSystem.TypeD.exists_signedPairRoot_of_typeDRoot`,
  `RootSystem.TypeD.typeDRootOfSignedPair`: signed pairs `ε e_j + η e_k` and bridge to
  `TauCeti.DynkinType.TypeDRoot n`.
* `RootSystem.TypeD.simpleRootCast`, `RootSystem.TypeD.simpleRootCast_dotProduct_simpleRootCast`,
  `RootSystem.TypeD.linearIndependent_simpleRootCast`,
  `RootSystem.TypeD.sum_smul_simpleRootCast_apply`: cast Bourbaki simple roots, Cartan Gram
  identity, linear independence, and coordinate formula.
* `RootSystem.TypeD.single_sub_single_eq_sum_simpleRootCast`,
  `RootSystem.TypeD.single_add_last_eq_sum_simpleRootCast`,
  `RootSystem.TypeD.single_add_single_eq_sum_simpleRootCast_of_add_one_lt`,
  `RootSystem.TypeD.single_add_single_eq_sum_simpleRootCast`: integer expansions of positive
  type-$D_n$ roots in the simple-root basis.
* `RootSystem.TypeD.highestRoot`, `RootSystem.TypeD.highestRoot_eq_sum_simpleRoots`,
  `RootSystem.TypeD.coxeterNumber`, `RootSystem.TypeD.coxeterNumber_four`,
  `RootSystem.TypeD.one_add_sum_highestRoot_coeff_eq_coxeterNumber`: highest root `e_0 + e_1`
  and Coxeter number `2 * n - 2`.
* `RootSystem.TypeD.fundamentalWeight`,
  `RootSystem.TypeD.simpleRootCast_dotProduct_fundamentalWeight`,
  `RootSystem.TypeD.fundamentalWeight_lt_eq_sum_simpleRoots`,
  `RootSystem.TypeD.fundamentalWeight_sub_two_eq_sum_simpleRoots`,
  `RootSystem.TypeD.fundamentalWeight_sub_one_eq_sum_simpleRoots`: fundamental weights `Λ_j`,
  duality with simple roots, and simple-root expansions.
* `RootSystem.TypeD.weylVector`, `RootSystem.TypeD.weylVector_apply`,
  `RootSystem.TypeD.weylVector_four_eq`, `RootSystem.TypeD.simpleRootCast_dotProduct_weylVector`,
  `RootSystem.TypeD.typeDRoot_dotProduct_weylVector_ne_zero`,
  `RootSystem.TypeD.weylVector_dotProduct_highestRoot`,
  `RootSystem.TypeD.weylVector_dotProduct_highestRoot_four`: Weyl vector `ρ = ∑ j, Λ_j`,
  coordinates `n - 1 - i`, root regularity, and pairing with the highest root.
-/

@[expose] public section

namespace RootSystem.TypeD

/-! ### Signed-pair roots and bridge to `TauCeti.DynkinType.TypeDRoot` -/

section SignedPair

/-- Signed-pair vector `ε e_j + η e_k` in `Fin n → R`. -/
def signedPairRoot (R : Type*) [Ring R] (n : ℕ) (ε η : ℤ) (j k : Fin n) : Fin n → R :=
  (ε : R) • Pi.single j 1 + (η : R) • Pi.single k 1

/-- Definitional formula for `signedPairRoot`. -/
theorem signedPairRoot_def (R : Type*) [Ring R] (n : ℕ) (ε η : ℤ) (j k : Fin n) :
    signedPairRoot R n ε η j k = (ε : R) • Pi.single j 1 + (η : R) • Pi.single k 1 :=
  rfl

/-- Coordinate evaluation of `signedPairRoot`. -/
@[simp]
theorem signedPairRoot_apply (R : Type*) [Ring R] (n : ℕ) (ε η : ℤ) (j k i : Fin n) :
    signedPairRoot R n ε η j k i =
      (if i = j then (ε : R) else 0) + (if i = k then (η : R) else 0) := by
  simp [signedPairRoot, Pi.single_apply]

/-- Swapping the two coordinates and signs leaves `signedPairRoot` unchanged. -/
theorem signedPairRoot_swap (R : Type*) [Ring R] (n : ℕ) (ε η : ℤ) (j k : Fin n) :
    signedPairRoot R n η ε k j = signedPairRoot R n ε η j k := by
  rw [signedPairRoot_def, signedPairRoot_def, add_comm]

/-- Negating a `signedPairRoot` negates both integer coefficients. -/
theorem signedPairRoot_neg (R : Type*) [Ring R] (n : ℕ) (ε η : ℤ) (j k : Fin n) :
    -signedPairRoot R n ε η j k = signedPairRoot R n (-ε) (-η) j k := by
  ext m; simp only [Pi.neg_apply, signedPairRoot_apply, Int.cast_neg]; split_ifs <;> abel

/-- Ring-cast compatibility of `signedPairRoot` from `ℤ` to `R`. -/
theorem signedPairRoot_cast (R : Type*) [Ring R] (n : ℕ) (ε η : ℤ) (j k m : Fin n) :
    (signedPairRoot ℤ n ε η j k m : R) = signedPairRoot R n ε η j k m := by
  simp only [signedPairRoot_apply, Int.cast_add]; split_ifs <;> simp

/-- Left dot product with `signedPairRoot`. -/
theorem signedPairRoot_dotProduct_left (R : Type*) [Ring R] (n : ℕ) (ε η : ℤ)
    (j k : Fin n) (v : Fin n → R) :
    signedPairRoot R n ε η j k ⬝ᵥ v = (ε : R) * v j + (η : R) * v k := by
  simp only [dotProduct, signedPairRoot_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Right dot product with `signedPairRoot`. -/
theorem dotProduct_signedPairRoot_right (R : Type*) [Ring R] (n : ℕ) (ε η : ℤ)
    (j k : Fin n) (u : Fin n → R) :
    u ⬝ᵥ signedPairRoot R n ε η j k = (ε : R) * u j + (η : R) * u k := by
  simp only [dotProduct, signedPairRoot_apply, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Int.cast_comm]

/-- Every `signedPairRoot R n ε η j k` with `j ≠ k` and `ε ^ 2 = 1`, `η ^ 2 = 1` has
dot-product squared norm `2`. -/
theorem signedPairRoot_dotProduct_self (R : Type*) [Ring R] (n : ℕ) {j k : Fin n}
    (hjk : j ≠ k) {ε η : ℤ} (hε : ε ^ 2 = 1) (hη : η ^ 2 = 1) :
    signedPairRoot R n ε η j k ⬝ᵥ signedPairRoot R n ε η j k = 2 := by
  rw [signedPairRoot_dotProduct_left]
  simp only [signedPairRoot_apply, ↓reduceIte, hjk, hjk.symm, add_zero, zero_add]
  have hεR : (ε : R) * (ε : R) = 1 := by
    rw [← Int.cast_mul, show ε * ε = 1 by simpa [sq] using hε, Int.cast_one]
  have hηR : (η : R) * (η : R) = 1 := by
    rw [← Int.cast_mul, show η * η = 1 by simpa [sq] using hη, Int.cast_one]
  rw [hεR, hηR, one_add_one_eq_two]

/-- Every element of `TauCeti.DynkinType.TypeDRoot n` has integral squared norm `2`. -/
theorem typeDRoot_dotProduct_self {n : ℕ} (x : TauCeti.DynkinType.TypeDRoot n) :
    x.1 ⬝ᵥ x.1 = 2 :=
  x.2

/-- Casting a `TauCeti.DynkinType.TypeDRoot n` into `Fin n → R` preserves squared norm `2`. -/
theorem typeDRoot_cast_dotProduct_self (R : Type*) [Ring R] {n : ℕ}
    (x : TauCeti.DynkinType.TypeDRoot n) :
    (fun m ↦ (x.1 m : R)) ⬝ᵥ (fun m ↦ (x.1 m : R)) = 2 := by
  calc
    (fun m ↦ (x.1 m : R)) ⬝ᵥ (fun m ↦ (x.1 m : R))
      = ((x.1 ⬝ᵥ x.1 : ℤ) : R) := ((Int.castRingHom R).map_dotProduct _ _).symm
    _ = 2 := by rw [x.2]; norm_num

/-- Every `x : TauCeti.DynkinType.TypeDRoot n` arises as `signedPairRoot ℤ n ε η j k` with
`j < k` and `ε, η ∈ {1, -1}`. -/
theorem exists_signedPairRoot_of_typeDRoot {n : ℕ} (x : TauCeti.DynkinType.TypeDRoot n) :
    ∃ (j k : Fin n) (ε η : ℤ),
      j < k ∧ (ε = 1 ∨ ε = -1) ∧ (η = 1 ∨ η = -1) ∧
        x.1 = signedPairRoot ℤ n ε η j k := by
  obtain ⟨i, j, hij, h⟩ := x.exists_eq_single_sub_or_add_or_neg_add
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rcases h with hsub | hadd | hneg
    · exact ⟨i, j, 1, -1, hlt, Or.inl rfl, Or.inr rfl, by
        rw [hsub]; ext m; simp [signedPairRoot, Pi.single_apply, sub_eq_add_neg]⟩
    · exact ⟨i, j, 1, 1, hlt, Or.inl rfl, Or.inl rfl, by
        rw [hadd]; ext m; simp [signedPairRoot, Pi.single_apply]⟩
    · exact ⟨i, j, -1, -1, hlt, Or.inr rfl, Or.inr rfl, by
        rw [hneg]; ext m; simp [signedPairRoot, Pi.single_apply, add_comm]⟩
  · rcases h with hsub | hadd | hneg
    · exact ⟨j, i, -1, 1, hgt, Or.inr rfl, Or.inl rfl, by
        rw [hsub]; ext m; simp [signedPairRoot, Pi.single_apply, sub_eq_add_neg, add_comm]⟩
    · exact ⟨j, i, 1, 1, hgt, Or.inl rfl, Or.inl rfl, by
        rw [hadd]; ext m; simp [signedPairRoot, Pi.single_apply, add_comm]⟩
    · exact ⟨j, i, -1, -1, hgt, Or.inr rfl, Or.inr rfl, by
        rw [hneg]; ext m; simp [signedPairRoot, Pi.single_apply, add_comm]⟩

/-- Construct a `TauCeti.DynkinType.TypeDRoot n` from a signed pair `(ε, η, j, k)` with `j ≠ k`
and `ε ^ 2 = 1`, `η ^ 2 = 1`. -/
def typeDRootOfSignedPair {n : ℕ} {j k : Fin n} (hjk : j ≠ k) {ε η : ℤ}
    (hε : ε ^ 2 = 1) (hη : η ^ 2 = 1) : TauCeti.DynkinType.TypeDRoot n :=
  ⟨signedPairRoot ℤ n ε η j k, signedPairRoot_dotProduct_self ℤ n hjk hε hη⟩

/-- Underlying coordinate vector of `typeDRootOfSignedPair`. -/
@[simp]
theorem typeDRootOfSignedPair_val {n : ℕ} {j k : Fin n} (hjk : j ≠ k) {ε η : ℤ}
    (hε : ε ^ 2 = 1) (hη : η ^ 2 = 1) :
    (typeDRootOfSignedPair hjk hε hη).1 = signedPairRoot ℤ n ε η j k :=
  rfl

end SignedPair

/-! ### Simple roots in `Fin n → R`, Cartan Gram identity, and positive-root expansions -/

section SimpleRoots

/-- Cast of the `i`-th Bourbaki type-$D_n$ simple root `TauCeti.DynkinType.typeDSimpleRoot` to
`Fin n → R`. -/
def simpleRootCast (R : Type*) [Ring R] (n : ℕ) (hn : 4 ≤ n) (i : Fin n) : Fin n → R :=
  fun m ↦ (TauCeti.DynkinType.typeDSimpleRoot n hn i m : R)

/-- Definitional formula for `simpleRootCast`. -/
theorem simpleRootCast_def (R : Type*) [Ring R] (n : ℕ) (hn : 4 ≤ n) (i : Fin n) :
    simpleRootCast R n hn i = fun m ↦ (TauCeti.DynkinType.typeDSimpleRoot n hn i m : R) :=
  rfl

/-- Coordinate evaluation of `simpleRootCast`. -/
@[simp]
theorem simpleRootCast_apply (R : Type*) [Ring R] (n : ℕ) (hn : 4 ≤ n) (i m : Fin n) :
    simpleRootCast R n hn i m = (TauCeti.DynkinType.typeDSimpleRoot n hn i m : R) :=
  rfl

/-- Chain simple root formula `simpleRootCast R n hn i = e_i - e_{i+1}` for `i + 1 < n`. -/
theorem simpleRootCast_of_add_one_lt (R : Type*) [Ring R] {n : ℕ} (hn : 4 ≤ n) {i : Fin n}
    (hi : (i : ℕ) + 1 < n) :
    simpleRootCast R n hn i = Pi.single i 1 - Pi.single ⟨(i : ℕ) + 1, hi⟩ 1 := by
  ext m
  rw [simpleRootCast_apply, TauCeti.DynkinType.typeDSimpleRoot_of_add_one_lt hn hi]
  simp [Pi.single_apply]

/-- Fork simple root formula `simpleRootCast R n hn i = e_{n-2} + e_{n-1}` for `i = n - 1`. -/
theorem simpleRootCast_of_not_add_one_lt (R : Type*) [Ring R] {n : ℕ} (hn : 4 ≤ n) {i : Fin n}
    (hi : ¬(i : ℕ) + 1 < n) :
    simpleRootCast R n hn i =
      Pi.single ⟨n - 2, by omega⟩ 1 + Pi.single ⟨n - 1, by omega⟩ 1 := by
  ext m
  rw [simpleRootCast_apply, TauCeti.DynkinType.typeDSimpleRoot_of_not_add_one_lt hn hi]
  simp [Pi.single_apply]

/-- Gram matrix of `simpleRootCast R n hn` equals the cast type-$D_n$ Cartan matrix. -/
theorem simpleRootCast_dotProduct_simpleRootCast (R : Type*) [Ring R] {n : ℕ}
    (hn : 4 ≤ n) (i j : Fin n) :
    simpleRootCast R n hn i ⬝ᵥ simpleRootCast R n hn j = (CartanMatrix.D n i j : R) := by
  calc
    simpleRootCast R n hn i ⬝ᵥ simpleRootCast R n hn j
      = ((TauCeti.DynkinType.typeDSimpleRoot n hn i ⬝ᵥ
          TauCeti.DynkinType.typeDSimpleRoot n hn j : ℤ) : R) :=
        ((Int.castRingHom R).map_dotProduct _ _).symm
    _ = (CartanMatrix.D n i j : R) := by
        rw [TauCeti.DynkinType.typeDSimpleRoot_dotProduct_typeDSimpleRoot]

/-- Linear independence of `simpleRootCast R n hn` over any ring where `2` is right-regular. -/
theorem linearIndependent_simpleRootCast (R : Type*) [Ring R]
    (h2 : IsRightRegular (2 : R)) {n : ℕ} (hn : 4 ≤ n) :
    LinearIndependent R (simpleRootCast R n hn) :=
  TauCeti.DynkinType.linearIndependent_typeDSimpleRoot_cast h2 hn

/-- Coordinate evaluation of an `R`-linear combination of `simpleRootCast R n hn`. -/
theorem sum_smul_simpleRootCast_apply (R : Type*) [Ring R] {n : ℕ} (hn : 4 ≤ n)
    (c : Fin n → R) (m : Fin n) :
    (∑ i : Fin n, c i • simpleRootCast R n hn i) m =
      c m - (if hm : 0 < m.val then c ⟨m.val - 1, by omega⟩ else 0) +
        (if m.val + 2 = n then c ⟨n - 1, by omega⟩ else 0) := by
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hterm : ∀ i : Fin n, c i * simpleRootCast R n hn i m =
      (if i = m then c m else 0) - (if i.val + 1 = m.val then c i else 0) +
        (if i = iLast then (if m.val + 2 = n then c iLast else 0) else 0) := by
    intro i
    by_cases hi : i.val + 1 < n
    · have hne : i ≠ iLast := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only [iLast] at hv; omega
      rw [simpleRootCast_of_add_one_lt R hn hi, Pi.sub_apply, Pi.single_apply, Pi.single_apply,
        mul_sub, mul_ite, mul_ite, mul_one, mul_zero, ite_eq_right hne, add_zero]
      by_cases him : i = m
      · subst him
        have h1 : ¬(i.val + 1 = i.val) := by omega
        have h2 : i ≠ ⟨i.val + 1, hi⟩ := fun h ↦ h1 (congrArg Fin.val h).symm
        simp [h2]
      · rw [ite_eq_right him, ite_eq_right (Ne.symm him)]
        by_cases hsucc : i.val + 1 = m.val
        · rw [ite_eq_left (Fin.ext hsucc.symm), ite_eq_left hsucc]
        · rw [ite_eq_right (fun h ↦ hsucc (congrArg Fin.val h).symm), ite_eq_right hsucc]
    · have heq : i = iLast := Fin.ext (by dsimp only [iLast]; omega)
      subst heq
      rw [simpleRootCast_of_not_add_one_lt R hn hi, Pi.add_apply, Pi.single_apply,
        Pi.single_apply, mul_add, mul_ite, mul_ite, mul_one, mul_zero, ite_eq_left rfl,
        ite_eq_right (by dsimp only [iLast]; omega : ¬(iLast.val + 1 = m.val)), sub_zero]
      have hm2 : (m = ⟨n - 2, by omega⟩) ↔ (m.val + 2 = n) := by simp [Fin.ext_iff]; omega
      have hm1 : (m = ⟨n - 1, by omega⟩) ↔ (iLast = m) := by simp [Fin.ext_iff, iLast]; omega
      simp_rw [hm2, hm1]
      by_cases h2n : m.val + 2 = n <;> by_cases him : iLast = m
      · exfalso; rw [← him] at h2n; dsimp only [iLast] at h2n; omega
      · simp [h2n, him]
      · simp [h2n, him]
      · simp [h2n, him]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hm : 0 < m.val
  · rw [dite_eq_left hm]
    have hpred : ∀ i : Fin n, (i.val + 1 = m.val) ↔ (i = ⟨m.val - 1, by omega⟩) :=
      fun i ↦ ⟨fun h ↦ Fin.ext (by dsimp only; omega), fun h ↦ by subst h; dsimp only; omega⟩
    simp [hpred, iLast]
  · rw [dite_eq_right hm]
    simp [iLast, show ∀ i : Fin n, ¬(i.val + 1 = m.val) from fun i ↦ by omega]

/-- Coordinate evaluation of a `ℤ`-linear combination of `simpleRootCast R n hn`. -/
theorem sum_zsmul_simpleRootCast_apply (R : Type*) [Ring R] {n : ℕ} (hn : 4 ≤ n)
    (c : Fin n → ℤ) (m : Fin n) :
    (∑ i : Fin n, c i • simpleRootCast R n hn i) m =
      (c m : R) - (if hm : 0 < m.val then (c ⟨m.val - 1, by omega⟩ : R) else 0) +
        (if m.val + 2 = n then (c ⟨n - 1, by omega⟩ : R) else 0) := by
  have hcast : (∑ i : Fin n, c i • simpleRootCast R n hn i) =
      ∑ i : Fin n, (c i : R) • simpleRootCast R n hn i :=
    Finset.sum_congr rfl fun i _ ↦ (Int.cast_smul_eq_zsmul R (c i) _).symm
  rw [hcast, sum_smul_simpleRootCast_apply R hn]

/-- Positive difference root `e_j - e_k` (`j < k`) expanded in `simpleRootCast R n hn`. -/
theorem single_sub_single_eq_sum_simpleRootCast (R : Type*) [Ring R] {n : ℕ} (hn : 4 ≤ n)
    {j k : Fin n} (hjk : j < k) :
    Pi.single j (1 : R) - Pi.single k 1 =
      ∑ r : Fin n, (if j.val ≤ r.val ∧ r.val < k.val then (1 : ℤ) else 0) •
        simpleRootCast R n hn r := by
  ext m; rw [sum_zsmul_simpleRootCast_apply R hn]
  simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
  rw [ite_eq_right (by have := k.isLt; omega : ¬(j.val ≤ n - 1 ∧ n - 1 < k.val))]
  simp only [ite_self, Int.cast_zero, add_zero]
  by_cases hm : 0 < m.val
  · rw [dite_eq_left hm]; split_ifs <;> simp_all <;> omega
  · rw [dite_eq_right hm]; split_ifs <;> simp_all; omega

/-- Positive sum root `e_j + e_{n-1}` (`j < n - 1`) expanded in `simpleRootCast R n hn`. -/
theorem single_add_last_eq_sum_simpleRootCast (R : Type*) [Ring R] {n : ℕ} (hn : 4 ≤ n)
    {j : Fin n} (hj : j.val + 1 < n) :
    Pi.single j (1 : R) + Pi.single ⟨n - 1, by omega⟩ 1 =
      ∑ r : Fin n, (if j.val ≤ r.val ∧ r.val + 2 < n ∨ r.val + 1 = n then (1 : ℤ) else 0) •
        simpleRootCast R n hn r := by
  ext m; rw [sum_zsmul_simpleRootCast_apply R hn]
  simp only [Pi.add_apply, Pi.single_apply, Fin.ext_iff]
  have hm_lt : m.val < n := m.isLt
  by_cases hm : 0 < m.val
  · rw [dite_eq_left hm]; split_ifs <;> simp_all <;> omega
  · rw [dite_eq_right hm]; split_ifs <;> simp_all <;> omega

private def addRootCoeff (n j k m : ℕ) : ℤ :=
  if j ≤ m ∧ m < k then 1 else if k ≤ m ∧ m + 2 < n then 2
  else if m + 2 = n ∨ m + 1 = n then 1 else 0

private lemma addRootCoeff_step (n j k m : ℕ) (hjk : j < k) (hk : k + 1 < n)
    (hm : 0 < m) (hmn : m < n) :
    addRootCoeff n j k m - addRootCoeff n j k (m - 1) +
        (if m + 2 = n then (1 : ℤ) else 0) =
      (if m = j then 1 else 0) + (if m = k then 1 else 0) := by
  unfold addRootCoeff; split_ifs <;> omega

/-- Positive sum root `e_j + e_k` (`j < k < n - 1`) expanded in `simpleRootCast R n hn`. -/
theorem single_add_single_eq_sum_simpleRootCast_of_add_one_lt (R : Type*) [Ring R] {n : ℕ}
    (hn : 4 ≤ n) {j k : Fin n} (hjk : j < k) (hk : k.val + 1 < n) :
    Pi.single j (1 : R) + Pi.single k 1 =
      ∑ r : Fin n,
        (if j.val ≤ r.val ∧ r.val < k.val then (1 : ℤ)
         else if k.val ≤ r.val ∧ r.val + 2 < n then 2
         else if r.val + 2 = n ∨ r.val + 1 = n then 1
         else 0) • simpleRootCast R n hn r := by
  change Pi.single j (1 : R) + Pi.single k 1 =
    ∑ r : Fin n, addRootCoeff n j.val k.val r.val • simpleRootCast R n hn r
  ext m; rw [sum_zsmul_simpleRootCast_apply R hn]
  simp only [Pi.add_apply, Pi.single_apply, Fin.ext_iff]
  have hm_lt : m.val < n := m.isLt
  have hlast : addRootCoeff n j.val k.val (⟨n - 1, by omega⟩ : Fin n).val = 1 := by
    simp [addRootCoeff]; split_ifs <;> omega
  rw [hlast]
  by_cases hm : 0 < m.val
  · rw [dite_eq_left hm]
    have hstep := congrArg (Int.cast : ℤ → R)
      (addRootCoeff_step n j.val k.val m.val hjk hk hm hm_lt)
    simp only [Int.cast_add, Int.cast_sub, apply_ite (Int.cast : ℤ → R),
      Int.cast_one, Int.cast_zero] at hstep
    simpa [eq_comm] using hstep.symm
  · rw [dite_eq_right hm]
    have hm0 : m.val = 0 := by omega
    rw [ite_eq_right (by omega : ¬(m.val + 2 = n)), sub_zero, add_zero,
      ite_eq_right (by omega : m.val ≠ k.val), add_zero]
    by_cases hmj : m.val = j.val
    · rw [ite_eq_left hmj, show addRootCoeff n j.val k.val m.val = 1 by
        simp [addRootCoeff, hmj, show j.val < k.val from hjk], Int.cast_one]
    · rw [ite_eq_right hmj, show addRootCoeff n j.val k.val m.val = 0 by
        simp [addRootCoeff, hm0, show ¬(j.val ≤ 0) by omega, show ¬(k.val ≤ 0) by omega,
          show ¬(2 = n) by omega, show ¬(1 = n) by omega], Int.cast_zero]

/-- Unified simple-root expansion of `e_j + e_k` for all `j < k`. -/
theorem single_add_single_eq_sum_simpleRootCast (R : Type*) [Ring R] {n : ℕ} (hn : 4 ≤ n)
    {j k : Fin n} (hjk : j < k) :
    Pi.single j (1 : R) + Pi.single k 1 =
      ∑ r : Fin n,
        (if j.val ≤ r.val ∧ r.val < k.val ∧ r.val + 2 < n then (1 : ℤ)
         else if k.val ≤ r.val ∧ r.val + 2 < n then 2
         else if (k.val + 1 < n ∧ r.val + 2 = n) ∨ r.val + 1 = n then 1
         else 0) • simpleRootCast R n hn r := by
  by_cases hk : k.val + 1 < n
  · rw [single_add_single_eq_sum_simpleRootCast_of_add_one_lt R hn hjk hk]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1; split_ifs <;> omega
  · have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hkeq, single_add_last_eq_sum_simpleRootCast R hn (by have := k.isLt; omega)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1; have hkv : k.val = n - 1 := by omega
    split_ifs <;> omega

end SimpleRoots

/-! ### Highest root and Coxeter number -/

section HighestRoot

/-- Highest root `ψ = e_0 + e_1` of type $D_n$ in `Fin n → R` (defined as `0` for `n < 2`). -/
def highestRoot (R : Type*) [Ring R] (n : ℕ) : Fin n → R :=
  if hn : 2 ≤ n then Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1 else 0

/-- Definitional formula for `highestRoot`. -/
theorem highestRoot_def (R : Type*) [Ring R] (n : ℕ) :
    highestRoot R n =
      if hn : 2 ≤ n then Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1 else 0 :=
  rfl

/-- For `2 ≤ n`, `highestRoot R n` equals `Pi.single 0 1 + Pi.single 1 1`. -/
theorem highestRoot_eq_single_add_single (R : Type*) [Ring R] {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) :
    highestRoot R n = Pi.single 0 1 + Pi.single 1 1 := by
  rw [highestRoot, dite_eq_left hn]
  rw [show (⟨0, by omega⟩ : Fin n) = 0 from Fin.ext rfl,
    show (⟨1, by omega⟩ : Fin n) = 1 from Fin.ext (by simp [Nat.mod_eq_of_lt hn])]

/-- Coordinate evaluation of `highestRoot R n` when `2 ≤ n`. -/
@[simp]
theorem highestRoot_apply (R : Type*) [Ring R] {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    highestRoot R n i = if i.val = 0 ∨ i.val = 1 then 1 else 0 := by
  rw [highestRoot, dite_eq_left hn]
  simp only [Pi.add_apply, Pi.single_apply, Fin.ext_iff]; split_ifs <;> simp_all

/-- Expression of `highestRoot R n` as `signedPairRoot R n 1 1 ⟨0, _⟩ ⟨1, _⟩`. -/
theorem highestRoot_eq_signedPairRoot (R : Type*) [Ring R] {n : ℕ} (hn : 2 ≤ n) :
    highestRoot R n = signedPairRoot R n 1 1 ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  ext i; rw [highestRoot_apply R hn i, signedPairRoot_apply]
  simp only [Fin.ext_iff, Int.cast_one]; split_ifs <;> simp_all

/-- The highest root has dot-product squared norm `2` when `2 ≤ n`. -/
theorem highestRoot_dotProduct_self (R : Type*) [Ring R] {n : ℕ} (hn : 2 ≤ n) :
    highestRoot R n ⬝ᵥ highestRoot R n = 2 := by
  rw [highestRoot_eq_signedPairRoot R hn]
  exact signedPairRoot_dotProduct_self R n (by simp [Fin.ext_iff]) rfl rfl

/-- For `4 ≤ n`, the highest root expands in simple roots as
`α_0 + 2 ∑_{1 ≤ i ≤ n-3} α_i + α_{n-2} + α_{n-1}`. -/
theorem highestRoot_eq_sum_simpleRoots (R : Type*) [Ring R] {n : ℕ} (hn : 4 ≤ n) :
    highestRoot R n =
      ∑ i : Fin n,
        (if i.val = 0 ∨ i.val + 2 ≥ n then (1 : ℤ) else 2) • simpleRootCast R n hn i := by
  rw [highestRoot, dite_eq_left (by omega : 2 ≤ n),
    single_add_single_eq_sum_simpleRootCast_of_add_one_lt R hn
      (Fin.lt_def.mpr (by decide : 0 < 1)) (by dsimp only; omega)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; dsimp only; split_ifs <;> omega

/-- Coxeter number `2 * n - 2` of type $D_n$. -/
def coxeterNumber (n : ℕ) : ℕ :=
  2 * n - 2

/-- For `n = 4`, the type-$D_4$ Coxeter number is `6`. -/
theorem coxeterNumber_four : coxeterNumber 4 = 6 :=
  rfl

/-- For `4 ≤ n`, adding `1` (the affine label) to the sum of the highest-root simple-root
coefficients yields `coxeterNumber n`. -/
theorem one_add_sum_highestRoot_coeff_eq_coxeterNumber {n : ℕ} (hn : 4 ≤ n) :
    1 + ∑ i : Fin n, (if i.val = 0 ∨ i.val + 2 ≥ n then 1 else 2) = coxeterNumber n := by
  have hsplit : (∑ i : Fin n, (if i.val = 0 ∨ i.val + 2 ≥ n then 1 else 2)) =
      (∑ _i : Fin n, 2) - ∑ i : Fin n, (if i.val = 0 ∨ i.val + 2 ≥ n then 1 else 0) :=
    Nat.eq_sub_of_add_eq (by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> omega)
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.val = 0 ∨ i.val + 2 ≥ n) =
      {⟨0, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
    ext i; simp [Fin.ext_iff]; omega
  have hcount : ∑ i : Fin n, (if i.val = 0 ∨ i.val + 2 ≥ n then 1 else 0) = 3 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hfilt,
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_pair (by simp [Fin.ext_iff]; omega)]
  rw [hsplit, hcount, Finset.sum_const, Finset.card_fin, smul_eq_mul, coxeterNumber]
  omega

end HighestRoot

/-! ### Fundamental weights and their simple-root expansions -/

section FundamentalWeights

/-- Fundamental weight `Λ_j` of type $D_n$ in `Fin n → K`. -/
def fundamentalWeight (K : Type*) [Field K] (n : ℕ) (j : Fin n) : Fin n → K :=
  if j.val + 2 < n then fun i ↦ if i.val ≤ j.val then 1 else 0
  else if j.val + 2 = n then fun i ↦ if i.val + 1 < n then 1 / 2 else -(1 / 2)
  else fun _ ↦ 1 / 2

/-- Definitional formula for `fundamentalWeight`. -/
theorem fundamentalWeight_def (K : Type*) [Field K] (n : ℕ) (j : Fin n) :
    fundamentalWeight K n j =
      if j.val + 2 < n then fun i ↦ if i.val ≤ j.val then 1 else 0
      else if j.val + 2 = n then fun i ↦ if i.val + 1 < n then 1 / 2 else -(1 / 2)
      else fun _ ↦ 1 / 2 :=
  rfl

/-- Coordinate formula for `fundamentalWeight`. -/
theorem fundamentalWeight_apply (K : Type*) [Field K] (n : ℕ) (j i : Fin n) :
    fundamentalWeight K n j i =
      if j.val + 2 < n then (if i.val ≤ j.val then 1 else 0)
      else if j.val + 2 = n then (if i.val + 1 < n then 1 / 2 else -(1 / 2))
      else 1 / 2 := by
  by_cases h1 : j.val + 2 < n
  · simp [fundamentalWeight, h1]
  · by_cases h2 : j.val + 2 = n
    · simp [fundamentalWeight, h2]
    · simp [fundamentalWeight, h1, h2]

section CharZeroField

variable (K : Type*) [Field K] [CharZero K]

/-- For `4 ≤ n`, the simple roots `simpleRootCast K n hn` and fundamental weights
`fundamentalWeight K n` are dual under `dotProduct`. -/
theorem simpleRootCast_dotProduct_fundamentalWeight {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) :
    simpleRootCast K n hn i ⬝ᵥ fundamentalWeight K n j = if i = j then 1 else 0 := by
  have hj_lt : j.val < n := j.isLt
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  by_cases hi : (i : ℕ) + 1 < n
  · rw [simpleRootCast_of_add_one_lt K hn hi, sub_dotProduct]
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [fundamentalWeight_apply, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | (field_simp; ring)
  · rw [simpleRootCast_of_not_add_one_lt K hn hi, add_dotProduct]
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [fundamentalWeight_apply, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | (field_simp; ring)

private def fundLtCoeff (n j m : ℕ) : K :=
  if m < j then (m + 1 : K) else if m + 2 < n then (j + 1 : K) else (j + 1 : K) / 2

private lemma fundLtCoeff_step {n j m : ℕ} (hj : j + 2 < n) (hm : 0 < m) (hmn : m < n) :
    fundLtCoeff K n j m - fundLtCoeff K n j (m - 1) +
        (if m + 2 = n then (j + 1 : K) / 2 else 0) =
      if m ≤ j then 1 else 0 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hcast : ((m - 1 : ℕ) : K) = (m : K) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  unfold fundLtCoeff
  by_cases h1 : m < j
  · simp [h1, show m - 1 < j by omega, show ¬(m + 2 = n) by omega, show m ≤ j by omega, hcast]
  · by_cases h2m : m = j
    · subst h2m; simp [hj, show m - 1 < m by omega, show ¬(m + 2 = n) by omega, hcast]
    · simp only [h1, show ¬(m - 1 < j) by omega, show ¬(m ≤ j) by omega, ↓reduceIte]
      by_cases h3 : m + 2 < n
      · simp [h3, show m - 1 + 2 < n by omega, show ¬(m + 2 = n) by omega]
      · by_cases h4 : m + 2 = n
        · simp [h4, show m - 1 + 2 < n by omega]; field_simp; ring
        · simp [h3, h4, show ¬(m - 1 + 2 < n) by omega]

/-- For `4 ≤ n` and `j + 2 < n`, simple-root expansion of `fundamentalWeight K n j`:
`Λ_j = ∑_{r=0}^{j-1} (r+1) α_r + (j+1) ∑_{r=j}^{n-3} α_r + ((j+1)/2)(α_{n-2} + α_{n-1})`. -/
theorem fundamentalWeight_lt_eq_sum_simpleRoots {n : ℕ} (hn : 4 ≤ n) {j : Fin n}
    (hj : j.val + 2 < n) :
    fundamentalWeight K n j =
      ∑ r : Fin n,
        (if r.val < j.val then (r.val + 1 : K)
         else if r.val + 2 < n then (j.val + 1 : K)
         else (j.val + 1 : K) / 2) • simpleRootCast K n hn r := by
  change fundamentalWeight K n j =
    ∑ r : Fin n, fundLtCoeff K n j.val r.val • simpleRootCast K n hn r
  ext m
  rw [sum_smul_simpleRootCast_apply K hn, fundamentalWeight_apply, ite_eq_left hj,
    show fundLtCoeff K n j.val (⟨n - 1, by omega⟩ : Fin n).val = (j.val + 1 : K) / 2 by
      simp [fundLtCoeff, show ¬(n - 1 < j.val) by omega, show ¬(n - 1 + 2 < n) by omega]]
  by_cases hm : 0 < m.val
  · rw [dite_eq_left hm]; exact (fundLtCoeff_step K hj hm m.isLt).symm
  · rw [dite_eq_right hm]
    have hm0 : m.val = 0 := by omega
    rw [ite_eq_left (by omega : m.val ≤ j.val), ite_eq_right (by omega : ¬(m.val + 2 = n)),
      sub_zero, add_zero]
    simp only [fundLtCoeff, hm0]
    by_cases hj0 : j.val = 0
    · simp [hj0, show 2 < n by omega]
    · simp [show 0 < j.val by omega]

private def spinWeightCoeff (n : ℕ) (a b : K) (k : Fin n) : K :=
  if k.val + 2 < n then (k.val + 1 : K) / 2 else if k.val + 2 = n then a else b

private lemma sum_spinWeightCoeff_smul_simpleRoot {n : ℕ} (hn : 4 ≤ n) (a b : K) (m : Fin n) :
    (∑ k : Fin n, spinWeightCoeff K n a b k • simpleRootCast K n hn k) m =
      if m.val + 2 < n then 1 / 2
      else if m.val + 2 = n then a - ((n : K) - 2) / 2 + b
      else b - a := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [sum_smul_simpleRootCast_apply K hn,
    show spinWeightCoeff K n a b ⟨n - 1, by omega⟩ = b by
      simp [spinWeightCoeff, show ¬(n - 1 + 2 < n) by omega, show ¬(n - 1 + 2 = n) by omega]]
  by_cases hm : 0 < m.val
  · rw [dite_eq_left hm]
    have hcast : ((m.val - 1 : ℕ) : K) = (m.val : K) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    have hm_lt : m.val < n := m.isLt
    unfold spinWeightCoeff; dsimp only
    split_ifs <;> first | (exfalso; omega) | (try simp only [hcast])
    · field_simp; ring
    · have hmn : (m.val : K) = (n : K) - 2 := eq_sub_of_add_eq (by exact_mod_cast ‹m.val + 2 = n›)
      rw [hmn]; field_simp; ring
    · ring
  · rw [dite_eq_right hm]
    have hm0 : m.val = 0 := by omega
    simp [spinWeightCoeff, hm0, show 2 < n by omega, show 2 ≠ n by omega]

private lemma fundamentalWeight_spin_eq {n : ℕ} (hn : 4 ≤ n) (j : Fin n) (a b : K)
    (hj : ¬j.val + 2 < n) (ha : a - ((n : K) - 2) / 2 + b = if j.val + 2 = n then 1 / 2 else 1 / 2)
    (hb : b - a = if j.val + 2 = n then -(1 / 2) else 1 / 2) :
    fundamentalWeight K n j =
      ∑ k : Fin n, spinWeightCoeff K n a b k • simpleRootCast K n hn k := by
  ext m
  rw [sum_spinWeightCoeff_smul_simpleRoot K hn, fundamentalWeight_apply, ite_eq_right hj]
  by_cases hm2 : m.val + 2 < n
  · rw [ite_eq_left hm2]; split_ifs <;> simp_all [show m.val + 1 < n by omega]
  · by_cases hmeq : m.val + 2 = n
    · rw [ite_eq_right hm2, ite_eq_left hmeq, ha]
      split_ifs <;> simp_all [show m.val + 1 < n by omega]
    · rw [ite_eq_right hm2, ite_eq_right hmeq, hb]
      split_ifs <;> simp_all [show ¬(m.val + 1 < n) by omega]

/-- For `4 ≤ n`, simple-root expansion of `Λ_{n-2}`:
`Λ_{n-2} = ∑_{k=0}^{n-3} ((k+1)/2) α_k + (n/4) α_{n-2} + ((n-2)/4) α_{n-1}`. -/
theorem fundamentalWeight_sub_two_eq_sum_simpleRoots {n : ℕ} (hn : 4 ≤ n) :
    fundamentalWeight K n ⟨n - 2, by omega⟩ =
      ∑ k : Fin n,
        (if k.val + 2 < n then (k.val + 1 : K) / 2
         else if k.val + 2 = n then (n : K) / 4
         else ((n : K) - 2) / 4) • simpleRootCast K n hn k := by
  have h4 : (4 : K) ≠ 0 := by norm_num
  exact fundamentalWeight_spin_eq K hn ⟨n - 2, by omega⟩ ((n : K) / 4) (((n : K) - 2) / 4)
    (by dsimp only; omega) (by rw [ite_eq_left (by dsimp only; omega)]; field_simp; ring)
    (by rw [ite_eq_left (by dsimp only; omega)]; field_simp; ring)

/-- For `4 ≤ n`, simple-root expansion of `Λ_{n-1}`:
`Λ_{n-1} = ∑_{k=0}^{n-3} ((k+1)/2) α_k + ((n-2)/4) α_{n-2} + (n/4) α_{n-1}`. -/
theorem fundamentalWeight_sub_one_eq_sum_simpleRoots {n : ℕ} (hn : 4 ≤ n) :
    fundamentalWeight K n ⟨n - 1, by omega⟩ =
      ∑ k : Fin n,
        (if k.val + 2 < n then (k.val + 1 : K) / 2
         else if k.val + 2 = n then ((n : K) - 2) / 4
         else (n : K) / 4) • simpleRootCast K n hn k := by
  have h4 : (4 : K) ≠ 0 := by norm_num
  exact fundamentalWeight_spin_eq K hn ⟨n - 1, by omega⟩ (((n : K) - 2) / 4) ((n : K) / 4)
    (by dsimp only; omega) (by rw [ite_eq_right (by dsimp only; omega)]; field_simp; ring)
    (by rw [ite_eq_right (by dsimp only; omega)]; field_simp; ring)

end CharZeroField

end FundamentalWeights

/-! ### The Weyl vector `ρ = ∑ j, Λ_j` -/

section WeylVector

/-- Weyl vector `ρ = ∑ j, Λ_j` of type $D_n$ in `Fin n → K`. -/
def weylVector (K : Type*) [Field K] (n : ℕ) : Fin n → K :=
  ∑ j : Fin n, fundamentalWeight K n j

/-- Definitional formula for `weylVector`. -/
theorem weylVector_def (K : Type*) [Field K] (n : ℕ) :
    weylVector K n = ∑ j : Fin n, fundamentalWeight K n j :=
  rfl

section CharZeroWeyl

variable (K : Type*) [Field K] [CharZero K]

/-- For `2 ≤ n`, the `i`-th coordinate of `weylVector K n` is `(n - 1 - i.val : K)`. -/
theorem weylVector_apply {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    weylVector K n i = (n - 1 - i.val : K) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let j₂ : Fin n := ⟨n - 2, by omega⟩
  let j₁ : Fin n := ⟨n - 1, by omega⟩
  have hterm : ∀ j : Fin n, fundamentalWeight K n j i =
      (if j.val + 2 < n ∧ i.val ≤ j.val then (1 : K) else 0) +
        (if j = j₂ then (if i.val + 1 < n then (1 / 2 : K) else -(1 / 2)) else 0) +
        (if j = j₁ then (1 / 2 : K) else 0) := by
    intro j
    by_cases hj : j.val + 2 < n
    · have hne2 : j ≠ j₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [j₂] at hv; omega
      have hne1 : j ≠ j₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [j₁] at hv; omega
      simp [fundamentalWeight_apply, hj, hne2, hne1]
    · by_cases hj2 : j.val + 2 = n
      · rw [fundamentalWeight_apply, ite_eq_right hj, ite_eq_left hj2,
          ite_eq_right (show ¬(j.val + 2 < n ∧ i.val ≤ j.val) by omega),
          ite_eq_left (Fin.ext (by change j.val = n - 2; omega) : j = j₂),
          ite_eq_right (fun h ↦ by have hv := congrArg Fin.val h; dsimp only [j₁] at hv; omega :
            j ≠ j₁), zero_add, add_zero]
      · rw [fundamentalWeight_apply, ite_eq_right hj, ite_eq_right hj2,
          ite_eq_right (show ¬(j.val + 2 < n ∧ i.val ≤ j.val) by omega),
          ite_eq_right (fun h ↦ by have hv := congrArg Fin.val h; dsimp only [j₂] at hv; omega :
            j ≠ j₂),
          ite_eq_left (Fin.ext (by change j.val = n - 1; omega) : j = j₁), zero_add, zero_add]
  simp only [weylVector, Finset.sum_apply, hterm, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcount :
      (∑ j : Fin n, if j.val + 2 < n ∧ i.val ≤ j.val then (1 : K) else 0) =
        ((n - 2 - i.val : ℕ) : K) := by
    rw [Finset.sum_boole, ← Nat.card_Ico i.val (n - 2)]
    congr 1
    refine Finset.card_bij (fun (j : Fin n) _ ↦ j.val)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hj ⊢; omega)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by rw [Finset.mem_Ico] at hm; omega⟩, by
        simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        omega, rfl⟩)
  rw [hcount]
  by_cases hi2 : i.val + 2 < n
  · rw [ite_eq_left (by omega : i.val + 1 < n), Nat.cast_sub (by omega : i.val ≤ n - 2),
      Nat.cast_sub hn, Nat.cast_ofNat]
    field_simp; ring
  · rw [show n - 2 - i.val = 0 by omega, Nat.cast_zero]
    by_cases hi1 : i.val + 1 < n
    · have hieq : (i.val : K) = (n : K) - 2 :=
        eq_sub_of_add_eq (by exact_mod_cast (by omega : i.val + 2 = n))
      rw [ite_eq_left hi1, hieq]; field_simp; ring
    · have hieq : (i.val : K) = (n : K) - 1 :=
        eq_sub_of_add_eq (by exact_mod_cast (by omega : i.val + 1 = n))
      rw [ite_eq_right hi1, hieq]; ring

/-- Explicit Weyl vector at `n = 4`: `3 e_0 + 2 e_1 + e_2`. -/
theorem weylVector_four_eq :
    weylVector K 4 = 3 • Pi.single 0 1 + 2 • Pi.single 1 1 + Pi.single 2 1 := by
  ext i; rw [weylVector_apply K (by omega : 2 ≤ 4) i]; fin_cases i <;> simp <;> norm_num

/-- Every simple root pairs with `weylVector K n` to `1` for `4 ≤ n`. -/
theorem simpleRootCast_dotProduct_weylVector {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    simpleRootCast K n hn i ⬝ᵥ weylVector K n = 1 := by
  rw [weylVector, dotProduct_sum]
  simp_rw [simpleRootCast_dotProduct_fundamentalWeight K hn i]
  simp

/-- Regularity of `weylVector K n` on every signed-pair root `ε e_j + η e_k` (`2 ≤ n`,
`j ≠ k`, `ε ^ 2 = η ^ 2 = 1`). -/
theorem signedPairRoot_dotProduct_weylVector_ne_zero {n : ℕ} (hn : 2 ≤ n) {j k : Fin n}
    (hjk : j ≠ k) {ε η : ℤ} (hε : ε = 1 ∨ ε = -1) (hη : η = 1 ∨ η = -1) :
    signedPairRoot K n ε η j k ⬝ᵥ weylVector K n ≠ 0 := by
  rw [signedPairRoot_dotProduct_left, weylVector_apply K hn j, weylVector_apply K hn k]
  set a : ℕ := n - 1 - j.val
  set b : ℕ := n - 1 - k.val
  have ha : (a : K) = (n : K) - 1 - (j.val : K) := by
    change ((n - 1 - j.val : ℕ) : K) = (n : K) - 1 - (j.val : K)
    rw [Nat.cast_sub (by have := j.isLt; omega : j.val ≤ n - 1),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hb : (b : K) = (n : K) - 1 - (k.val : K) := by
    change ((n - 1 - k.val : ℕ) : K) = (n : K) - 1 - (k.val : K)
    rw [Nat.cast_sub (by have := k.isLt; omega : k.val ≤ n - 1),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hab : a ≠ b := fun h ↦ hjk (Fin.ext (by have := j.isLt; have := k.isLt; omega))
  rw [← ha, ← hb]
  rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;>
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul]
  · rw [← Nat.cast_add, Nat.cast_ne_zero]; omega
  · rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr (Nat.cast_injective.ne hab)
  · rw [add_comm, ← sub_eq_add_neg]; exact sub_ne_zero.mpr (Nat.cast_injective.ne hab.symm)
  · rw [← neg_add, neg_ne_zero, ← Nat.cast_add, Nat.cast_ne_zero]; omega

/-- Regularity of `weylVector K n`: for `4 ≤ n`, every `x : TauCeti.DynkinType.TypeDRoot n`
has nonzero pairing with `weylVector K n`. -/
theorem typeDRoot_dotProduct_weylVector_ne_zero {n : ℕ} (hn : 4 ≤ n)
    (x : TauCeti.DynkinType.TypeDRoot n) :
    (fun m ↦ (x.1 m : K)) ⬝ᵥ weylVector K n ≠ 0 := by
  obtain ⟨j, k, ε, η, hjk, hε, hη, hx⟩ := exists_signedPairRoot_of_typeDRoot x
  have hcast : (fun m ↦ (x.1 m : K)) = signedPairRoot K n ε η j k := by
    ext m; rw [hx, signedPairRoot_cast]
  rw [hcast]
  exact signedPairRoot_dotProduct_weylVector_ne_zero K (by omega) hjk.ne hε hη

/-- For `2 ≤ n`, the Weyl vector pairs with the highest root to `(2 * n - 3 : K)`. -/
theorem weylVector_dotProduct_highestRoot {n : ℕ} (hn : 2 ≤ n) :
    weylVector K n ⬝ᵥ highestRoot K n = (2 * n - 3 : K) := by
  rw [highestRoot_eq_signedPairRoot K hn, dotProduct_signedPairRoot_right,
    weylVector_apply K hn ⟨0, by omega⟩, weylVector_apply K hn ⟨1, by omega⟩]
  simp only [Int.cast_one, one_mul, Nat.cast_zero, Nat.cast_one]; ring

/-- At `n = 4`, the Weyl vector pairs with the highest root to `5`. -/
theorem weylVector_dotProduct_highestRoot_four :
    weylVector K 4 ⬝ᵥ highestRoot K 4 = 5 := by
  rw [weylVector_dotProduct_highestRoot K (by omega : 2 ≤ 4)]; norm_num

end CharZeroWeyl

end WeylVector

end RootSystem.TypeD
