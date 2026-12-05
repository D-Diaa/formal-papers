/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Polynomial.FoxMilnor
public import PaperLib.AlgebraicGeometry.ProjectiveBundle.RuledLattice
public import PaperLib.LowDimTopology.FourManifold.FourManifoldClassification
public import TauCeti.KnotTheory.Alexander
public import TauCeti.LinearAlgebra.BilinearForm.Characteristic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Rational and Ruled Surface Intersection Lattices, Cremona Reduction, and Twist-Knot Surgery

Reusable four-dimensional intersection-lattice and knot-surgery algebra on Mathlib, Tau Ceti, and
PaperLib carriers: integral characteristic vectors (`LinearMap.BilinForm.IsCharacteristic`), the
rational surface lattice `⟨+1⟩ ⊕ k⟨-1⟩` (`PaperLib.LowDimTopology.Cork.cp2BlowupForm`),
unconditional adjunction uniqueness of `±K_k` and blow-up minimality for `k ≤ 9`, Wall--Cremona
isotropic reduction for `3 ≤ k ≤ 8` (plus `k = 0, 1, 2`, `S² × S²`, and `k = 9` sharpness),
blown-up ruled surface lattices (`PaperLib.LowDimTopology.Cork.ruledBlowupForm`) with
canonical-preserving parity isometries, and twist-knot Seifert matrices, Alexander polynomials,
and elliptic knot-surgery Laurent unit-inequivalence.

## Main declarations

* `PaperLib.LinearMap.BilinForm`: `isCharacteristic_int_iff_even`, `IsCharacteristic.neg`,
  `IsCharacteristic.map_isometryEquiv`, `isCharacteristic_zero_iff_isEvenInt`, witnesses on `ℤ`.
* `PaperLib.LowDimTopology.Cork`: `cp2BlowupForm`, `cp2HyperplaneClass`, `cp2ExcClass`,
  `cp2CanonicalClass`, `det_toMatrix_cp2BlowupForm`, `isCharacteristic_cp2BlowupForm_iff`,
  `eq_or_eq_neg_cp2CanonicalClass_of_adjunction`,
  `not_exists_blowup_pair_of_subset_pm_cp2CanonicalClass`, `cp2SignFlip`, `cp2Perm`,
  `cremonaReflection`, `InCremonaOrbitOfFiber`, `inCremonaOrbitOfFiber_of_isotropic_of_le_eight`,
  `ruledBlowupForm`, `ruledBlowupCanonical`, `ruledBlowupAdjDeg`, `ruledBlowupEvenEquiv`,
  `ruledBlowupOddEquiv`, `twistKnotSeifertMatrix`, `alexander_twistKnotSeifertMatrix`,
  `twistKnot_knotSurgery_div_eq`, `laurentUnitEquiv_twistKnotDiff_iff`.
-/

public section

/-! ### Integral Characteristic Vectors -/
namespace PaperLib.LinearMap.BilinForm
section CharacteristicInt
variable {A A' : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup A'] [Module ℤ A']

/-- Over `ℤ`, `c` is characteristic for `B` iff `B x x - B c x` is even for every `x`. -/
theorem isCharacteristic_int_iff_even (B : _root_.LinearMap.BilinForm ℤ A) (c : A) :
    B.IsCharacteristic c ↔ ∀ x : A, Even (B x x - B c x) := by
  rw [_root_.LinearMap.BilinForm.isCharacteristic_iff]
  exact forall_congr' fun _ ↦ by rw [even_iff_two_dvd, dvd_sub_comm]

/-- Negating a characteristic vector yields a characteristic vector. -/
theorem IsCharacteristic.neg {B : _root_.LinearMap.BilinForm ℤ A} {c : A}
    (hc : B.IsCharacteristic c) : B.IsCharacteristic (-c) :=
  _root_.LinearMap.BilinForm.isCharacteristic_neg_iff.mpr hc

/-- Bilinear-form isometries transport characteristic vectors forward. -/
theorem IsCharacteristic.map_isometryEquiv {B : _root_.LinearMap.BilinForm ℤ A}
    {C : _root_.LinearMap.BilinForm ℤ A'} {c : A} (hc : B.IsCharacteristic c)
    (e : B.IsometryEquiv C) : C.IsCharacteristic (e c) := e.isCharacteristic_apply_iff.mpr hc

/-- Zero is characteristic for an integral bilinear form iff the form is even. -/
theorem isCharacteristic_zero_iff_isEvenInt (B : _root_.LinearMap.BilinForm ℤ A) :
    B.IsCharacteristic 0 ↔ PaperLib.LinearMap.BilinForm.IsEvenInt B := by
  rw [_root_.LinearMap.BilinForm.isCharacteristic_zero_iff,
    PaperLib.LinearMap.BilinForm.isEvenInt_iff]
  exact forall_congr' fun _ ↦ even_iff_two_dvd.symm

/-- Positive witness: `1 : ℤ` is characteristic for `LinearMap.mul ℤ ℤ`. -/
theorem isCharacteristic_mul_int_one :
    _root_.LinearMap.BilinForm.IsCharacteristic (_root_.LinearMap.mul ℤ ℤ) (1 : ℤ) := by
  rw [isCharacteristic_int_iff_even]; intro x
  rcases Int.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨2 * m ^ 2 - m, by simp only [_root_.LinearMap.mul_apply', one_mul]; ring⟩
  · exact ⟨2 * m ^ 2 + m, by simp only [_root_.LinearMap.mul_apply', one_mul]; ring⟩

/-- Negative witness: `0 : ℤ` is not characteristic for `LinearMap.mul ℤ ℤ`. -/
theorem not_isCharacteristic_mul_int_zero :
    ¬ _root_.LinearMap.BilinForm.IsCharacteristic (_root_.LinearMap.mul ℤ ℤ) (0 : ℤ) := by
  rw [isCharacteristic_int_iff_even]; intro h
  have h1 := h 1; simp only [_root_.LinearMap.mul_apply', mul_one, sub_zero] at h1
  exact (Int.not_even_iff_odd.mpr odd_one) h1
end CharacteristicInt
end PaperLib.LinearMap.BilinForm

/-! ### Standard Rational Surface Intersection Lattice `⟨+1⟩ ⊕ k⟨-1⟩` -/
namespace PaperLib.LowDimTopology.Cork
section CP2BlowupLattice

private lemma sum_mul_smul_right {k : ℕ} (r : ℤ) (x y : Fin k → ℤ) :
    ∑ i : Fin k, x i * (r * y i) = r * ∑ i : Fin k, x i * y i := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Standard intersection bilinear form `⟨+1⟩ ⊕ k⟨-1⟩` on `Fin (k + 1) → ℤ`, modeling
`H²(ℂℙ² # k \overline{ℂℙ²}; ℤ)`. -/
def cp2BlowupForm (k : ℕ) : _root_.LinearMap.BilinForm ℤ (Fin (k + 1) → ℤ) :=
  _root_.LinearMap.mk₂ ℤ (fun x y ↦ x 0 * y 0 - ∑ i : Fin k, x i.succ * y i.succ)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (fun r x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, sum_mul_smul_right r (fun i ↦ x i.succ)]; ring)

@[simp, grind =] theorem cp2BlowupForm_apply (k : ℕ) (x y : Fin (k + 1) → ℤ) :
    cp2BlowupForm k x y = x 0 * y 0 - ∑ i : Fin k, x i.succ * y i.succ := (rfl)

theorem isSymm_cp2BlowupForm (k : ℕ) : (cp2BlowupForm k).IsSymm :=
  ⟨fun x y ↦ by simp only [cp2BlowupForm_apply, mul_comm (y 0) (x 0)]
                congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _⟩

/-- The hyperplane class `h = (1, 0, ..., 0)` in `Fin (k + 1) → ℤ`. -/
def cp2HyperplaneClass (k : ℕ) : Fin (k + 1) → ℤ := Pi.single 0 1

theorem cp2HyperplaneClass_def (k : ℕ) : cp2HyperplaneClass k = Pi.single 0 1 := (rfl)

@[simp, grind =] theorem cp2HyperplaneClass_apply_zero (k : ℕ) :
    cp2HyperplaneClass k 0 = 1 := by simp [cp2HyperplaneClass_def]

@[simp, grind =] theorem cp2HyperplaneClass_apply_succ (k : ℕ) (i : Fin k) :
    cp2HyperplaneClass k i.succ = 0 := by simp [cp2HyperplaneClass_def, Fin.succ_ne_zero]

/-- The `i`-th exceptional class `e_i` in `Fin (k + 1) → ℤ`. -/
def cp2ExcClass (k : ℕ) (i : Fin k) : Fin (k + 1) → ℤ := Pi.single i.succ 1

theorem cp2ExcClass_def (k : ℕ) (i : Fin k) : cp2ExcClass k i = Pi.single i.succ 1 := (rfl)

@[simp, grind =] theorem cp2ExcClass_apply_zero (k : ℕ) (i : Fin k) :
    cp2ExcClass k i 0 = 0 := by simp [cp2ExcClass_def, (Fin.succ_ne_zero i).symm]

@[simp, grind =] theorem cp2ExcClass_apply_succ (k : ℕ) (i j : Fin k) :
    cp2ExcClass k i j.succ = if j = i then 1 else 0 := by
  simp [cp2ExcClass_def, Pi.single_apply, Fin.succ_inj]

/-- The canonical class `K_k = -3h + ∑ e_i` in `Fin (k + 1) → ℤ`. -/
def cp2CanonicalClass (k : ℕ) : Fin (k + 1) → ℤ := Fin.cons (-3) (fun _ ↦ 1)

theorem cp2CanonicalClass_def (k : ℕ) : cp2CanonicalClass k = Fin.cons (-3) (fun _ ↦ 1) := (rfl)

@[simp, grind =] theorem cp2CanonicalClass_apply_zero (k : ℕ) : cp2CanonicalClass k 0 = -3 := (rfl)

@[simp, grind =] theorem cp2CanonicalClass_apply_succ (k : ℕ) (i : Fin k) :
    cp2CanonicalClass k i.succ = 1 := (rfl)

theorem cp2BlowupForm_hyperplane_right (k : ℕ) (x : Fin (k + 1) → ℤ) :
    cp2BlowupForm k x (cp2HyperplaneClass k) = x 0 := by simp

theorem cp2BlowupForm_hyperplane_left (k : ℕ) (x : Fin (k + 1) → ℤ) :
    cp2BlowupForm k (cp2HyperplaneClass k) x = x 0 := by simp

theorem cp2BlowupForm_exc_right (k : ℕ) (x : Fin (k + 1) → ℤ) (i : Fin k) :
    cp2BlowupForm k x (cp2ExcClass k i) = -x i.succ := by simp

theorem cp2BlowupForm_exc_left (k : ℕ) (i : Fin k) (x : Fin (k + 1) → ℤ) :
    cp2BlowupForm k (cp2ExcClass k i) x = -x i.succ := by simp

theorem cp2BlowupForm_hyperplane_self (k : ℕ) :
    cp2BlowupForm k (cp2HyperplaneClass k) (cp2HyperplaneClass k) = 1 := by simp

theorem cp2BlowupForm_exc_self (k : ℕ) (i : Fin k) :
    cp2BlowupForm k (cp2ExcClass k i) (cp2ExcClass k i) = -1 := by simp

theorem cp2BlowupForm_hyperplane_exc (k : ℕ) (i : Fin k) :
    cp2BlowupForm k (cp2HyperplaneClass k) (cp2ExcClass k i) = 0 := by simp

theorem cp2BlowupForm_exc_exc_of_ne (k : ℕ) {i j : Fin k} (hij : i ≠ j) :
    cp2BlowupForm k (cp2ExcClass k i) (cp2ExcClass k j) = 0 := by simp [hij.symm]

/-- Self-intersection of the canonical class: `K_k² = 9 - k`. -/
theorem cp2BlowupForm_canonical_self (k : ℕ) :
    cp2BlowupForm k (cp2CanonicalClass k) (cp2CanonicalClass k) = 9 - (k : ℤ) := by simp

/-- In the standard basis, `cp2BlowupForm k` has diagonal Gram matrix `diag(1, -1, ..., -1)`. -/
theorem toMatrix_cp2BlowupForm (k : ℕ) :
    _root_.LinearMap.BilinForm.toMatrix (Pi.basisFun ℤ (Fin (k + 1))) (cp2BlowupForm k) =
      Matrix.diagonal (Fin.cons (1 : ℤ) (fun _ : Fin k ↦ -1)) := by
  ext a b; rw [_root_.LinearMap.BilinForm.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_apply,
    Matrix.diagonal_apply]
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
  · simp [cp2BlowupForm_apply]
  · simp [cp2BlowupForm_apply, Pi.single_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]
  · simp [cp2BlowupForm_apply, Pi.single_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero i).symm]
  · simp only [cp2BlowupForm_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm,
      Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, mul_zero, zero_sub, Pi.single_apply,
      Fin.succ_inj, Fin.cons_succ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j <;> [subst hij; skip] <;> simp [*, Ne.symm]

/-- The Gram matrix determinant of `cp2BlowupForm k` in the standard basis equals `(-1)^k`. -/
theorem det_toMatrix_cp2BlowupForm (k : ℕ) :
    (_root_.LinearMap.BilinForm.toMatrix (Pi.basisFun ℤ (Fin (k + 1))) (cp2BlowupForm k)).det =
      (-1 : ℤ) ^ k := by
  rw [toMatrix_cp2BlowupForm, Matrix.det_diagonal, Fin.prod_univ_succ]; simp

/-- Unimodularity of `cp2BlowupForm k`: its standard-basis Gram determinant is a unit in `ℤ`. -/
theorem isUnit_det_toMatrix_cp2BlowupForm (k : ℕ) :
    IsUnit (_root_.LinearMap.BilinForm.toMatrix (Pi.basisFun ℤ (Fin (k + 1)))
      (cp2BlowupForm k)).det := by
  rw [det_toMatrix_cp2BlowupForm]; exact isUnit_one.neg.pow k

private lemma even_mul_self_sub_mul_of_odd {a b : ℤ} (hb : Odd b) : Even (a * a - b * a) := by
  obtain ⟨k, rfl⟩ := hb
  rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨2 * m ^ 2 - (2 * k + 1) * m, by ring⟩
  · exact ⟨2 * m ^ 2 + m - (2 * k * m + k), by ring⟩

/-- A vector `c : Fin (k + 1) → ℤ` is characteristic for `cp2BlowupForm k` iff every coordinate
`c 0` and `c i.succ` is odd. -/
theorem isCharacteristic_cp2BlowupForm_iff (k : ℕ) (c : Fin (k + 1) → ℤ) :
    (cp2BlowupForm k).IsCharacteristic c ↔ Odd (c 0) ∧ ∀ i : Fin k, Odd (c i.succ) := by
  rw [PaperLib.LinearMap.BilinForm.isCharacteristic_int_iff_even]
  refine ⟨fun h ↦ ⟨?_, fun i ↦ ?_⟩, fun ⟨h0, hi⟩ x ↦ ?_⟩
  · obtain ⟨m, hm⟩ := (by simpa using h (cp2HyperplaneClass k) : Even (1 - c 0))
    exact ⟨-m, by omega⟩
  · obtain ⟨m, hm⟩ := (by simpa using h (cp2ExcClass k i) : Even (-1 + c i.succ))
    exact ⟨m, by omega⟩
  · rw [show cp2BlowupForm k x x - cp2BlowupForm k c x = (x 0 * x 0 - c 0 * x 0) -
      ∑ i : Fin k, (x i.succ * x i.succ - c i.succ * x i.succ) by
        simp only [cp2BlowupForm_apply, Finset.sum_sub_distrib]; ring]
    exact (even_mul_self_sub_mul_of_odd h0).sub
      (Finset.even_sum _ fun i _ ↦ even_mul_self_sub_mul_of_odd (hi i))

/-- The canonical class `cp2CanonicalClass k` is characteristic for `cp2BlowupForm k`. -/
theorem isCharacteristic_cp2CanonicalClass (k : ℕ) :
    (cp2BlowupForm k).IsCharacteristic (cp2CanonicalClass k) := by
  rw [isCharacteristic_cp2BlowupForm_iff]; exact ⟨⟨-2, by simp⟩, fun _ ↦ by simp [odd_one]⟩

end CP2BlowupLattice

/-! ### Unconditional Adjunction Basic-Class Uniqueness and Minimality -/
section AdjunctionMinimality

private lemma sq_ge_one_of_odd {a : ℤ} (ha : Odd a) : 1 ≤ a * a := by
  obtain ⟨m, rfl⟩ := ha
  have hm : 0 ≤ m * (m + 1) := by rcases le_or_gt 0 m with h | h <;> nlinarith
  nlinarith

/-- **Unconditional adjunction basic-class uniqueness**: on `⟨+1⟩ ⊕ k⟨-1⟩`, any characteristic
vector `c` with `c² = 9 - k` satisfying `|c · h| + 1 ≤ 4` and `|c · (h - e_i)| ≤ 2` for all
`i : Fin k` equals `±K_k`. -/
theorem eq_or_eq_neg_cp2CanonicalClass_of_adjunction {k : ℕ} {c : Fin (k + 1) → ℤ}
    (hc : (cp2BlowupForm k).IsCharacteristic c) (hsq : cp2BlowupForm k c c = 9 - (k : ℤ))
    (hH : |cp2BlowupForm k c (cp2HyperplaneClass k)| + 1 ≤ 4)
    (hF : ∀ i : Fin k, |cp2BlowupForm k c (cp2HyperplaneClass k - cp2ExcClass k i)| ≤ 2) :
    c = -cp2CanonicalClass k ∨ c = cp2CanonicalClass k := by
  obtain ⟨_, hiodd⟩ := (isCharacteristic_cp2BlowupForm_iff k c).mp hc
  rw [cp2BlowupForm_hyperplane_right] at hH; rw [cp2BlowupForm_apply] at hsq
  have hsum_ge : (k : ℤ) ≤ ∑ i : Fin k, c i.succ * c i.succ := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun (i : Fin k) _ ↦ sq_ge_one_of_odd (hiodd i)
  have hc0_le : -3 ≤ c 0 ∧ c 0 ≤ 3 := abs_le.mp (by omega)
  have hc0_cases : c 0 = 3 ∨ c 0 = -3 := by
    rcases le_or_gt 0 (c 0) with _ | _ <;> [left; right] <;> nlinarith
  have hsum_eq : ∑ i : Fin k, c i.succ * c i.succ = (k : ℤ) := by
    rcases hc0_cases with _h3 | _h3 <;> nlinarith
  have hci_sq : ∀ i : Fin k, c i.succ * c i.succ = 1 := fun i ↦ by
    have hdiff : ∑ j : Fin k, (c j.succ * c j.succ - 1) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq]; simp
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
      linarith [sq_ge_one_of_odd (hiodd j)]).mp hdiff i (Finset.mem_univ i)]
  have hF' : ∀ i : Fin k, -2 ≤ c 0 + c i.succ ∧ c 0 + c i.succ ≤ 2 := fun i ↦ abs_le.mp <| by
    simpa [map_sub, cp2BlowupForm_hyperplane_right, cp2BlowupForm_exc_right, sub_neg_eq_add] using
      hF i
  rcases hc0_cases with h3 | h3
  · left; ext j; refine Fin.cases (by simp [h3]) (fun i ↦ ?_) j
    have := hci_sq i; have := hF' i
    simp only [Pi.neg_apply, cp2CanonicalClass_apply_succ]; nlinarith
  · right; ext j; refine Fin.cases (by simp [h3]) (fun i ↦ ?_) j
    have := hci_sq i; have := hF' i; simp only [cp2CanonicalClass_apply_succ]; nlinarith

/-- **Adjunction minimality (`k ≤ 9`)**: for `k ≤ 9`, any subset `S ⊆ {K_k, -K_k}` admits no
blow-up basic-class pair `c₁, c₂ ∈ S` differing by `2 • e` for a `(-1)`-class `e`. -/
theorem not_exists_blowup_pair_of_subset_pm_cp2CanonicalClass {k : ℕ} (hk : k ≤ 9)
    {S : Set (Fin (k + 1) → ℤ)} (hS : S ⊆ {cp2CanonicalClass k, -cp2CanonicalClass k}) :
    ¬ ∃ c₁ ∈ S, ∃ c₂ ∈ S, ∃ e : Fin (k + 1) → ℤ,
      cp2BlowupForm k e e = -1 ∧ c₁ - c₂ = 2 • e := by
  rintro ⟨c₁, hc₁, c₂, hc₂, e, he, hdiff⟩
  have hlhs : cp2BlowupForm k (c₁ - c₂) (c₁ - c₂) = -4 := by
    rw [hdiff, two_nsmul]; simp only [map_add, LinearMap.add_apply, he]; ring
  have hK := cp2BlowupForm_canonical_self k
  rcases (by simpa using hS hc₁ : c₁ = cp2CanonicalClass k ∨ c₁ = -cp2CanonicalClass k) with
    rfl | rfl <;>
  rcases (by simpa using hS hc₂ : c₂ = cp2CanonicalClass k ∨ c₂ = -cp2CanonicalClass k) with
    rfl | rfl
  · simp at hlhs
  · rw [sub_neg_eq_add] at hlhs; simp only [map_add, LinearMap.add_apply, hK] at hlhs; omega
  · rw [show -cp2CanonicalClass k - cp2CanonicalClass k =
        -(cp2CanonicalClass k + cp2CanonicalClass k) by abel] at hlhs
    simp only [map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply, hK] at hlhs; omega
  · simp at hlhs

/-- Sharpness witness at `k = 10`: since `K₁₀² = -1`, `(K₁₀, -K₁₀)` with `e = K₁₀` satisfies
`e² = -1` and `K₁₀ - (-K₁₀) = 2 • e`. -/
theorem exists_blowup_pair_cp2CanonicalClass_ten :
    ∃ c₁ ∈ ({cp2CanonicalClass 10, -cp2CanonicalClass 10} : Set (Fin 11 → ℤ)),
      ∃ c₂ ∈ ({cp2CanonicalClass 10, -cp2CanonicalClass 10} : Set (Fin 11 → ℤ)),
        ∃ e : Fin 11 → ℤ, cp2BlowupForm 10 e e = -1 ∧ c₁ - c₂ = 2 • e :=
  ⟨cp2CanonicalClass 10, by simp, -cp2CanonicalClass 10, by simp, cp2CanonicalClass 10,
    by rw [cp2BlowupForm_canonical_self]; norm_num, by rw [sub_neg_eq_add, two_nsmul]⟩

end AdjunctionMinimality

/-! ### Wall--Cremona Isotropic Reduction (`k ≤ 8`) and Hyperbolic Isotropics -/
section WallCremona

private lemma update_neg_inv {k : ℕ} (i : Fin k) (v : Fin (k + 1) → ℤ) :
    Function.update (Function.update v i.succ (-v i.succ)) i.succ
      (-(Function.update v i.succ (-v i.succ) i.succ)) = v := by
  ext j; by_cases hj : j = i.succ <;> simp [hj]

/-- Sign-flip isometry negating the `i`-th exceptional coordinate `e_i` on `Fin (k + 1) → ℤ`. -/
def cp2SignFlip {k : ℕ} (i : Fin k) :
    (cp2BlowupForm k).IsometryEquiv (cp2BlowupForm k) where
  toFun v := Function.update v i.succ (-v i.succ)
  invFun v := Function.update v i.succ (-v i.succ)
  left_inv := update_neg_inv i
  right_inv := update_neg_inv i
  map_add' _ _ := by
    ext j; by_cases hj : j = i.succ <;> [subst hj; skip] <;> simp [*]; ring
  map_smul' _ _ := by
    ext j; by_cases hj : j = i.succ <;> [subst hj; skip] <;> simp [*]
  map_app' _ _ := by
    simp only [cp2BlowupForm_apply, Function.update_of_ne (Fin.succ_ne_zero i).symm]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne (fun h ↦ hj (Fin.succ_inj.mp h))]

theorem cp2SignFlip_def {k : ℕ} (i : Fin k) (v : Fin (k + 1) → ℤ) :
    cp2SignFlip i v = Function.update v i.succ (-v i.succ) := (rfl)

@[simp, grind =] theorem cp2SignFlip_apply_zero {k : ℕ} (i : Fin k) (v : Fin (k + 1) → ℤ) :
    cp2SignFlip i v 0 = v 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm (-v i.succ) v

@[simp, grind =] theorem cp2SignFlip_apply_succ_self {k : ℕ} (i : Fin k) (v : Fin (k + 1) → ℤ) :
    cp2SignFlip i v i.succ = -v i.succ := by
  rw [cp2SignFlip_def]; exact Function.update_self i.succ (-v i.succ) v

@[simp, grind =] theorem cp2SignFlip_apply_succ_of_ne {k : ℕ} {i j : Fin k} (hji : j ≠ i)
    (v : Fin (k + 1) → ℤ) : cp2SignFlip i v j.succ = v j.succ := by
  rw [cp2SignFlip_def]; exact Function.update_of_ne (fun h ↦ hji (Fin.succ_inj.mp h)) _ v

@[simp, grind =] theorem cp2SignFlip_symm_apply {k : ℕ} (i : Fin k) (v : Fin (k + 1) → ℤ) :
    (cp2SignFlip i).symm v = cp2SignFlip i v := (rfl)

@[simp] theorem cp2SignFlip_involutive {k : ℕ} (i : Fin k) (v : Fin (k + 1) → ℤ) :
    cp2SignFlip i (cp2SignFlip i v) = v := (cp2SignFlip i).left_inv v

/-- Exceptional-coordinate permutation isometry induced by `σ : Equiv.Perm (Fin k)`. -/
def cp2Perm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (cp2BlowupForm k).IsometryEquiv (cp2BlowupForm k) where
  toFun v := Fin.cons (v 0) (fun i ↦ v (σ i).succ)
  invFun v := Fin.cons (v 0) (fun i ↦ v (σ⁻¹ i).succ)
  left_inv _ := by ext j; exact Fin.cases rfl (fun _ ↦ by simp) j
  right_inv _ := by ext j; exact Fin.cases rfl (fun _ ↦ by simp) j
  map_add' _ _ := by ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
  map_smul' _ _ := by ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
  map_app' u v := by
    simp only [cp2BlowupForm_apply, Fin.cons_zero, Fin.cons_succ]
    congr 1; exact Equiv.sum_comp σ (fun i ↦ u i.succ * v i.succ)

@[simp, grind =] theorem cp2Perm_apply_zero {k : ℕ} (σ : Equiv.Perm (Fin k))
    (v : Fin (k + 1) → ℤ) : cp2Perm σ v 0 = v 0 := (rfl)

@[simp, grind =] theorem cp2Perm_apply_succ {k : ℕ} (σ : Equiv.Perm (Fin k))
    (v : Fin (k + 1) → ℤ) (i : Fin k) : cp2Perm σ v i.succ = v (σ i).succ := (rfl)

@[simp, grind =] theorem cp2Perm_symm_apply {k : ℕ} (σ : Equiv.Perm (Fin k))
    (v : Fin (k + 1) → ℤ) : (cp2Perm σ).symm v = cp2Perm σ⁻¹ v := (rfl)

/-- The Cremona root `α_{i, j, l} = h - e_i - e_j - e_l` in `Fin (k + 1) → ℤ`. -/
def cremonaRoot {k : ℕ} (i j l : Fin k) : Fin (k + 1) → ℤ :=
  cp2HyperplaneClass k - cp2ExcClass k i - cp2ExcClass k j - cp2ExcClass k l

theorem cremonaRoot_def {k : ℕ} (i j l : Fin k) :
    cremonaRoot i j l =
      cp2HyperplaneClass k - cp2ExcClass k i - cp2ExcClass k j - cp2ExcClass k l := (rfl)

@[simp, grind =] theorem cremonaRoot_apply_zero {k : ℕ} (i j l : Fin k) :
    cremonaRoot i j l 0 = 1 := by simp [cremonaRoot_def]

@[simp, grind =] theorem cremonaRoot_apply_succ {k : ℕ} (i j l m : Fin k) :
    cremonaRoot i j l m.succ =
      -(if m = i then 1 else 0) - (if m = j then 1 else 0) - (if m = l then 1 else 0) := by
  simp [cremonaRoot_def]

/-- Pairing any vector with `α_{i, j, l}` equals `v 0 + v i.succ + v j.succ + v l.succ`. -/
theorem cp2BlowupForm_cremonaRoot_right {k : ℕ} (i j l : Fin k) (v : Fin (k + 1) → ℤ) :
    cp2BlowupForm k v (cremonaRoot i j l) = v 0 + v i.succ + v j.succ + v l.succ := by
  rw [cremonaRoot_def, map_sub, map_sub, map_sub, cp2BlowupForm_hyperplane_right,
    cp2BlowupForm_exc_right, cp2BlowupForm_exc_right, cp2BlowupForm_exc_right]; ring

/-- For pairwise distinct indices `i, j, l`, the Cremona root has self-intersection `-2`. -/
theorem cp2BlowupForm_cremonaRoot_self {k : ℕ} {i j l : Fin k}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    cp2BlowupForm k (cremonaRoot i j l) (cremonaRoot i j l) = -2 := by
  rw [cp2BlowupForm_cremonaRoot_right]; simp [hij, hil, hjl, hij.symm, hil.symm, hjl.symm]

/-- Every Cremona root is orthogonal to the canonical class `K_k`. -/
theorem cp2BlowupForm_canonical_cremonaRoot {k : ℕ} (i j l : Fin k) :
    cp2BlowupForm k (cp2CanonicalClass k) (cremonaRoot i j l) = 0 := by
  rw [cp2BlowupForm_cremonaRoot_right]; simp

private lemma cremona_inv_aux {k : ℕ} {i j l : Fin k}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (v : Fin (k + 1) → ℤ) :
    let w := v + (cp2BlowupForm k v (cremonaRoot i j l)) • cremonaRoot i j l
    w + (cp2BlowupForm k w (cremonaRoot i j l)) • cremonaRoot i j l = v := by
  intro w; have hα := cp2BlowupForm_cremonaRoot_self hij hil hjl
  rw [show cp2BlowupForm k w (cremonaRoot i j l) = -(cp2BlowupForm k v (cremonaRoot i j l)) by
    simp only [w, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hα]
    ring, neg_smul, add_neg_cancel_right]

/-- The Cremona reflection `R(v) = v + (v · α) • α` across `α = h - e_i - e_j - e_l` for pairwise
distinct `i, j, l : Fin k`, an involutive isometry of `cp2BlowupForm k` fixing `K_k`. -/
def cremonaReflection {k : ℕ} (i j l : Fin k) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (cp2BlowupForm k).IsometryEquiv (cp2BlowupForm k) where
  toFun v := v + (cp2BlowupForm k v (cremonaRoot i j l)) • cremonaRoot i j l
  invFun v := v + (cp2BlowupForm k v (cremonaRoot i j l)) • cremonaRoot i j l
  left_inv := cremona_inv_aux hij hil hjl
  right_inv := cremona_inv_aux hij hil hjl
  map_add' _ _ := by rw [map_add, LinearMap.add_apply, add_smul]; abel
  map_smul' _ _ := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]
  map_app' _ v := by
    have hα := cp2BlowupForm_cremonaRoot_self hij hil hjl
    have hsym := (isSymm_cp2BlowupForm k).eq (cremonaRoot i j l) v
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hα, hsym]
    ring

@[simp, grind =] theorem cremonaReflection_apply {k : ℕ} (i j l : Fin k) (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (v : Fin (k + 1) → ℤ) :
    cremonaReflection i j l hij hil hjl v =
      v + (cp2BlowupForm k v (cremonaRoot i j l)) • cremonaRoot i j l := (rfl)

@[simp, grind =] theorem cremonaReflection_symm_apply {k : ℕ} (i j l : Fin k) (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (v : Fin (k + 1) → ℤ) :
    (cremonaReflection i j l hij hil hjl).symm v = cremonaReflection i j l hij hil hjl v := (rfl)

theorem cremonaReflection_involutive {k : ℕ} (i j l : Fin k) (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (v : Fin (k + 1) → ℤ) :
    cremonaReflection i j l hij hil hjl (cremonaReflection i j l hij hil hjl v) = v :=
  (cremonaReflection i j l hij hil hjl).left_inv v

theorem cremonaReflection_cp2CanonicalClass {k : ℕ} (i j l : Fin k) (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) :
    cremonaReflection i j l hij hil hjl (cp2CanonicalClass k) = cp2CanonicalClass k := by
  rw [cremonaReflection_apply, cp2BlowupForm_canonical_cremonaRoot, zero_smul, add_zero]

/-- The Cremona--Wall orbit of multiples `d • (h - e_i)` of a ruling fiber class under negation,
exceptional sign flips, coordinate permutations, and Cremona reflections. -/
inductive InCremonaOrbitOfFiber (k : ℕ) : (Fin (k + 1) → ℤ) → Prop where
  | fiber (d : ℤ) (i : Fin k) :
      InCremonaOrbitOfFiber k (d • (cp2HyperplaneClass k - cp2ExcClass k i))
  | neg {v : Fin (k + 1) → ℤ} (hv : InCremonaOrbitOfFiber k v) : InCremonaOrbitOfFiber k (-v)
  | signFlip (i : Fin k) {v : Fin (k + 1) → ℤ} (hv : InCremonaOrbitOfFiber k v) :
      InCremonaOrbitOfFiber k (cp2SignFlip i v)
  | perm (σ : Equiv.Perm (Fin k)) {v : Fin (k + 1) → ℤ} (hv : InCremonaOrbitOfFiber k v) :
      InCremonaOrbitOfFiber k (cp2Perm σ v)
  | cremona (i j l : Fin k) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
      {v : Fin (k + 1) → ℤ} (hv : InCremonaOrbitOfFiber k v) :
      InCremonaOrbitOfFiber k (cremonaReflection i j l hij hil hjl v)

/-- Every vector in the Cremona orbit of a ruling fiber is isotropic. -/
theorem InCremonaOrbitOfFiber.self_eq_zero {k : ℕ} {v : Fin (k + 1) → ℤ}
    (hv : InCremonaOrbitOfFiber k v) : cp2BlowupForm k v v = 0 := by
  induction hv with
  | fiber _ _ => simp [cp2BlowupForm_apply]
  | neg _ ih => simp only [map_neg, LinearMap.neg_apply, neg_neg, ih]
  | signFlip i _ ih => rw [(cp2SignFlip i).map_app, ih]
  | perm σ _ ih => rw [(cp2Perm σ).map_app, ih]
  | cremona i j l hij hil hjl _ ih => rw [(cremonaReflection i j l hij hil hjl).map_app, ih]

/-- Negative witness: `h` (square `1`) never lies in `InCremonaOrbitOfFiber k`. -/
theorem not_inCremonaOrbitOfFiber_cp2HyperplaneClass (k : ℕ) :
    ¬ InCremonaOrbitOfFiber k (cp2HyperplaneClass k) := fun h ↦ by
  have h0 := h.self_eq_zero; rw [cp2BlowupForm_hyperplane_self] at h0; exact one_ne_zero h0

private theorem exists_signFlip_nonpos {k : ℕ} (s : Finset (Fin k)) (v : Fin (k + 1) → ℤ) :
    ∃ w : Fin (k + 1) → ℤ, w 0 = v 0 ∧ cp2BlowupForm k w w = cp2BlowupForm k v v ∧
      (∀ i ∈ s, w i.succ ≤ 0) ∧ (∀ i ∉ s, w i.succ = v i.succ) ∧
      (InCremonaOrbitOfFiber k w → InCremonaOrbitOfFiber k v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨v, rfl, rfl, fun _ hi ↦ (Finset.notMem_empty _ hi).elim, fun _ _ ↦ rfl, id⟩
  | @insert a s ha ih =>
    obtain ⟨w, hw0, hwsq, hws, hwnot, hworbit⟩ := ih
    by_cases hwa : w a.succ ≤ 0
    · exact ⟨w, hw0, hwsq, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hwa) (hws i),
        fun i hi ↦ hwnot i (fun his ↦ hi (Finset.mem_insert_of_mem his)), hworbit⟩
    · refine ⟨cp2SignFlip a w, by rw [cp2SignFlip_apply_zero, hw0],
        by rw [(cp2SignFlip a).map_app, hwsq], fun i hi ↦ ?_, fun i hi ↦ ?_, fun h ↦
        hworbit (by simpa [cp2SignFlip_involutive] using InCremonaOrbitOfFiber.signFlip a h)⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · rw [cp2SignFlip_apply_succ_self]; omega
        · rw [cp2SignFlip_apply_succ_of_ne (fun h : i = a ↦ ha (h ▸ his))]; exact hws i his
      · rw [cp2SignFlip_apply_succ_of_ne (fun h : i = a ↦ hi (h ▸ Finset.mem_insert_self a s))]
        exact hwnot i (fun his ↦ hi (Finset.mem_insert_of_mem his))

private theorem wall_cremona_step {k : ℕ} (hk3 : 3 ≤ k) (hk8 : k ≤ 8)
    {w : Fin (k + 1) → ℤ} (hw0 : 0 ≤ w 0) (hwneg : ∀ i : Fin k, w i.succ ≤ 0)
    (hmono : Monotone fun i : Fin k ↦ w i.succ) (hiso : cp2BlowupForm k w w = 0) :
    (∃ i : Fin k, w = (w 0) • (cp2HyperplaneClass k - cp2ExcClass k i)) ∨
    ∃ (i j l : Fin k) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l),
      0 < cremonaReflection i j l hij hil hjl w 0 ∧
      cremonaReflection i j l hij hil hjl w 0 < w 0 := by
  let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩; let i₂ : Fin k := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  set a : ℤ := -w i₀.succ; set b : ℤ := -w i₁.succ; set c : ℤ := -w i₂.succ
  have ha0 : 0 ≤ a := by linarith [hwneg i₀]
  have hc0 : 0 ≤ c := by linarith [hwneg i₂]
  have hab : b ≤ a := by linarith [hmono (show i₀ ≤ i₁ by simp [i₀, i₁, Fin.le_def])]
  have hbc : c ≤ b := by linarith [hmono (show i₁ ≤ i₂ by simp [i₁, i₂, Fin.le_def])]
  have hsq : w 0 * w 0 = ∑ i : Fin k, (-w i.succ) * (-w i.succ) := by
    rw [cp2BlowupForm_apply] at hiso
    linarith [Finset.sum_congr (s₁ := Finset.univ) rfl fun (i : Fin k) _ ↦
      show (-w i.succ) * (-w i.succ) = w i.succ * w i.succ by ring]
  have hm₁ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
  have hm₂ : i₂ ∈ (Finset.univ.erase i₀).erase i₁ :=
    Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ _⟩⟩
  let tail := ((Finset.univ.erase i₀).erase i₁).erase i₂
  have hsum_split : ∑ i : Fin k, (-w i.succ) * (-w i.succ) =
      a * a + b * b + c * c + ∑ i ∈ tail, (-w i.succ) * (-w i.succ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ hm₁, ← Finset.add_sum_erase _ _ hm₂]; ring
  have htail_le : ∑ i ∈ tail, (-w i.succ) * (-w i.succ) ≤ 5 * (c * c) := by
    have hcard : (tail.card : ℤ) ≤ 5 := by
      simp only [tail, Finset.card_erase_of_mem hm₂, Finset.card_erase_of_mem hm₁,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]; omega
    have hle : ∑ i ∈ tail, (-w i.succ) * (-w i.succ) ≤ ∑ _i ∈ tail, (c * c) :=
      Finset.sum_le_sum fun i hi ↦ by
        simp only [tail, Finset.mem_erase, Finset.mem_univ, and_true] at hi
        have h0 : i.val ≠ 0 := fun h ↦ hi.2.2 (Fin.ext h)
        have h1 : i.val ≠ 1 := fun h ↦ hi.2.1 (Fin.ext h)
        have h2 : i.val ≠ 2 := fun h ↦ hi.1 (Fin.ext h)
        have : -w i.succ ≤ c := by linarith [hmono (show i₂ ≤ i by change 2 ≤ i.val; omega)]
        have : 0 ≤ -w i.succ := by linarith [hwneg i]
        nlinarith
    simp only [Finset.sum_const, nsmul_eq_mul] at hle; nlinarith
  have ha_le : a ≤ w 0 := by
    have : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, (-w i.succ) * (-w i.succ) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsq; nlinarith
  by_cases haw : a = w 0
  · left; refine ⟨i₀, ?_⟩
    have hrest0 : ∑ i ∈ Finset.univ.erase i₀, (-w i.succ) * (-w i.succ) = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsq; nlinarith
    ext j; refine Fin.cases (by simp) (fun i ↦ ?_) j
    by_cases hi : i = i₀
    · subst hi; simp; linarith
    · have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp hrest0 i
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      simp [hi]; nlinarith
  · right
    have haw_lt : a < w 0 := lt_of_le_of_ne ha_le haw
    have hb_pos : 0 < b := by
      by_contra hle
      have hrest0 : ∑ i ∈ Finset.univ.erase i₀, (-w i.succ) * (-w i.succ) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have h0 : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp [show w i.succ = 0 by
            linarith [hmono (show i₁ ≤ i by change 1 ≤ i.val; omega), hwneg i]]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsq; nlinarith
    have hsum_gt : w 0 < a + b + c := by
      have : (a + b + c) * (a + b + c) - (a * a + b * b + 6 * (c * c)) =
          c * c + 4 * c * (a - c) + 4 * c * (b - c) + 2 * (a - c) * (b - c) := by ring
      have : w 0 * w 0 < (a + b + c) * (a + b + c) := by
        rcases eq_or_lt_of_le hc0 with _ | _ <;> nlinarith
      nlinarith
    have hsum_lt : a + b + c < 2 * w 0 := by
      have : 0 ≤ ∑ i ∈ tail, (-w i.succ) * (-w i.succ) :=
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      nlinarith
    refine ⟨i₀, i₁, i₂, h01, h02, h12, ?_, ?_⟩ <;>
      (simp only [cremonaReflection_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        cremonaRoot_apply_zero, mul_one, cp2BlowupForm_cremonaRoot_right]; linarith)

/-- **Wall's Cremona Reduction Theorem (`3 ≤ k ≤ 8`)**: every isotropic vector `v` of
`cp2BlowupForm k` (`3 ≤ k ≤ 8`) lies in the Cremona--Wall orbit of a multiple of a ruling fiber
`h - e_i`. -/
theorem inCremonaOrbitOfFiber_of_isotropic_of_le_eight {k : ℕ} (hk3 : 3 ≤ k) (hk8 : k ≤ 8)
    {v : Fin (k + 1) → ℤ} (hv : cp2BlowupForm k v v = 0) : InCremonaOrbitOfFiber k v := by
  suffices hmain : ∀ n : ℕ, ∀ u : Fin (k + 1) → ℤ,
      (u 0).natAbs = n → cp2BlowupForm k u u = 0 → InCremonaOrbitOfFiber k u from
    hmain (v 0).natAbs v rfl hv
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hun hiso
    have hnn : ∀ u' : Fin (k + 1) → ℤ, 0 ≤ u' 0 → (u' 0).natAbs = n →
        cp2BlowupForm k u' u' = 0 → InCremonaOrbitOfFiber k u' := fun u' hu'0 hu'n hu'iso ↦ by
      obtain ⟨w₀, hw₀0, hw₀sq, hw₀neg, _, hw₀orb⟩ :=
        exists_signFlip_nonpos (Finset.univ : Finset (Fin k)) u'
      apply hw₀orb
      let σ : Equiv.Perm (Fin k) := Tuple.sort fun i : Fin k ↦ w₀ i.succ
      let w : Fin (k + 1) → ℤ := cp2Perm σ w₀
      rw [show w₀ = cp2Perm σ⁻¹ w by ext j; exact Fin.cases rfl (fun _ ↦ by simp [w]) j]
      apply InCremonaOrbitOfFiber.perm σ⁻¹
      have hw_0eq : w 0 = u' 0 := by rw [show w 0 = w₀ 0 from cp2Perm_apply_zero σ w₀, hw₀0]
      have hw_iso : cp2BlowupForm k w w = 0 := by rw [(cp2Perm σ).map_app, hw₀sq, hu'iso]
      have hw_mono : Monotone fun i : Fin k ↦ w i.succ := by
        simpa [w, Function.comp_def] using Tuple.monotone_sort fun i : Fin k ↦ w₀ i.succ
      rcases wall_cremona_step hk3 hk8 (hw_0eq ▸ hu'0) (fun i ↦ hw₀neg (σ i) (Finset.mem_univ _))
          hw_mono hw_iso with ⟨i, hfiber⟩ | ⟨i, j, l, hij, hil, hjl, hpos, hlt⟩
      · rw [hfiber]; exact InCremonaOrbitOfFiber.fiber (w 0) i
      · set w' := cremonaReflection i j l hij hil hjl w
        rw [← cremonaReflection_involutive i j l hij hil hjl w]
        exact InCremonaOrbitOfFiber.cremona i j l hij hil hjl
          (ih (w' 0).natAbs (by omega) w' rfl
            (by rw [(cremonaReflection i j l hij hil hjl).map_app, hw_iso]))
    rcases le_or_gt 0 (u 0) with hu0 | hu0
    · exact hnn u hu0 hun hiso
    · simpa using InCremonaOrbitOfFiber.neg (hnn (-u) (by simp; omega) (by simpa using hun)
        (by simp only [map_neg, LinearMap.neg_apply, neg_neg, hiso]))

/-- For `k = 0` (`ℂℙ²`), the only isotropic vector of `cp2BlowupForm 0` is `0`. -/
theorem eq_zero_of_cp2BlowupForm_zero_self {v : Fin 1 → ℤ} (hv : cp2BlowupForm 0 v v = 0) :
    v = 0 := by
  simp only [cp2BlowupForm_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
    mul_self_eq_zero] at hv; ext i; fin_cases i; exact hv

/-- For `k = 1` (`ℂℙ² # \overline{ℂℙ²}`), every isotropic vector is a multiple of `h - e_0` or
`h + e_0`. -/
theorem cp2BlowupForm_one_self_eq_zero_iff (v : Fin 2 → ℤ) :
    cp2BlowupForm 1 v v = 0 ↔
      v = v 0 • (cp2HyperplaneClass 1 - cp2ExcClass 1 0) ∨
      v = v 0 • (cp2HyperplaneClass 1 + cp2ExcClass 1 0) := by
  refine ⟨fun hv ↦ ?_, by rintro (h | h) <;> rw [h] <;> simp [cp2BlowupForm_apply]⟩
  simp only [cp2BlowupForm_apply, Fin.sum_univ_one] at hv
  rcases mul_eq_zero.mp (show (v (Fin.succ 0) + v 0) * (v (Fin.succ 0) - v 0) = 0 by linarith) with
    h | h
  · left; ext i; refine Fin.cases (by simp) (fun j ↦ ?_) i; rw [Subsingleton.elim j 0]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cp2HyperplaneClass_apply_succ,
      cp2ExcClass_apply_succ, ↓reduceIte]; linarith
  · right; ext i; refine Fin.cases (by simp) (fun j ↦ ?_) i; rw [Subsingleton.elim j 0]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, cp2HyperplaneClass_apply_succ,
      cp2ExcClass_apply_succ, ↓reduceIte]; linarith

/-- For `k = 2`, padding an isotropic vector `v : Fin 3 → ℤ` by `0` into `Fin 4 → ℤ` lands in
`InCremonaOrbitOfFiber 3`. -/
theorem inCremonaOrbitOfFiber_snoc_zero_of_cp2BlowupForm_two_self {v : Fin 3 → ℤ}
    (hv : cp2BlowupForm 2 v v = 0) : InCremonaOrbitOfFiber 3 (Fin.snoc v 0) := by
  refine inCremonaOrbitOfFiber_of_isotropic_of_le_eight (by omega) (by omega) ?_
  rw [cp2BlowupForm_apply, Fin.sum_univ_castSucc]
  simp only [show Fin.snoc (α := fun _ ↦ ℤ) v (0 : ℤ) 0 = v 0 by simp,
    show Fin.snoc (α := fun _ ↦ ℤ) v (0 : ℤ) (Fin.last 2).succ = 0 by
      rw [Fin.succ_last, Fin.snoc_last],
    show ∀ i : Fin 2, Fin.snoc (α := fun _ ↦ ℤ) v (0 : ℤ) i.castSucc.succ = v i.succ from
      fun _ ↦ by rw [← Fin.castSucc_succ, Fin.snoc_castSucc], mul_zero, add_zero]
  exact hv

/-- On `S² × S²` (`ruledIntersectBilinForm 0`), a class `p : ℤ × ℤ` is isotropic iff one of its
coordinates vanishes. -/
theorem ruledIntersectBilinForm_zero_self_eq_zero_iff (p : ℤ × ℤ) :
    AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm (0 : ℤ) p p = 0 ↔
      p.1 = 0 ∨ p.2 = 0 := by
  rw [AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm_apply,
    show -(0 : ℤ) * p.1 * p.1 + p.1 * p.2 + p.2 * p.1 = 2 * (p.1 * p.2) by ring,
    mul_eq_zero, mul_eq_zero]; simp

/-- Sharpness at `k = 9`: `K_9 ≠ 0`, `K_9² = 0`, and every Cremona reflection fixes `K_9`. -/
theorem cp2CanonicalClass_nine_ne_zero : cp2CanonicalClass 9 ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0; simp at h0

theorem cp2BlowupForm_nine_canonical_self :
    cp2BlowupForm 9 (cp2CanonicalClass 9) (cp2CanonicalClass 9) = 0 := by
  rw [cp2BlowupForm_canonical_self]; norm_num

theorem cremonaReflection_cp2CanonicalClass_nine (i j l : Fin 9)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    cremonaReflection i j l hij hil hjl (cp2CanonicalClass 9) = cp2CanonicalClass 9 :=
  cremonaReflection_cp2CanonicalClass i j l hij hil hjl

end WallCremona

/-! ### Blown-Up Ruled Surface Intersection Lattices -/
section RuledBlowupLattice
open AlgebraicGeometry.ProjectiveBundle

/-- Intersection bilinear form of the `m`-fold blow-up of a ruled surface with minimal section
self-intersection `-n`, built directly on `ruledIntersectBilinForm n`. -/
def ruledBlowupForm (n : ℤ) (m : ℕ) :
    _root_.LinearMap.BilinForm ℤ ((ℤ × ℤ) × (Fin m → ℤ)) :=
  _root_.LinearMap.mk₂ ℤ
    (fun x y ↦ ruledIntersectBilinForm n x.1 y.1 - ∑ i : Fin m, x.2 i * y.2 i)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply,
      Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]; ring)
    (fun r x y ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
      sum_mul_smul_right r x.2 y.2]; ring)

@[simp, grind =] theorem ruledBlowupForm_apply (n : ℤ) (m : ℕ) (x y : (ℤ × ℤ) × (Fin m → ℤ)) :
    ruledBlowupForm n m x y = ruledIntersectBilinForm n x.1 y.1 - ∑ i : Fin m, x.2 i * y.2 i :=
  (rfl)

theorem isSymm_ruledBlowupForm (n : ℤ) (m : ℕ) : (ruledBlowupForm n m).IsSymm :=
  ⟨fun x y ↦ by simp only [ruledBlowupForm_apply, (isSymm_ruledIntersectBilinForm n).eq x.1 y.1]
                congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _⟩

/-- Minimal section class `C₀ = ((1, 0), 0)` of self-intersection `-n`. -/
def ruledBlowupNegSec (m : ℕ) : (ℤ × ℤ) × (Fin m → ℤ) := (ruledSectionClass, 0)

theorem ruledBlowupNegSec_def (m : ℕ) : ruledBlowupNegSec m = (ruledSectionClass, 0) := (rfl)

@[simp, grind =] theorem ruledBlowupNegSec_fst (m : ℕ) :
    (ruledBlowupNegSec m).1 = ruledSectionClass := (rfl)

@[simp, grind =] theorem ruledBlowupNegSec_snd (m : ℕ) : (ruledBlowupNegSec m).2 = 0 := (rfl)

/-- Ruling fiber class `F = ((0, 1), 0)` of self-intersection `0`. -/
def ruledBlowupFiber (m : ℕ) : (ℤ × ℤ) × (Fin m → ℤ) := (ruledFibreClass, 0)

theorem ruledBlowupFiber_def (m : ℕ) : ruledBlowupFiber m = (ruledFibreClass, 0) := (rfl)

@[simp, grind =] theorem ruledBlowupFiber_fst (m : ℕ) :
    (ruledBlowupFiber m).1 = ruledFibreClass := (rfl)

@[simp, grind =] theorem ruledBlowupFiber_snd (m : ℕ) : (ruledBlowupFiber m).2 = 0 := (rfl)

/-- Positive section class `C_+ = C₀ + n F = ((1, n), 0)` of self-intersection `n`. -/
def ruledBlowupPosSec (n : ℤ) (m : ℕ) : (ℤ × ℤ) × (Fin m → ℤ) := (ruledPosSectionClass n, 0)

theorem ruledBlowupPosSec_def (n : ℤ) (m : ℕ) :
    ruledBlowupPosSec n m = (ruledPosSectionClass n, 0) := (rfl)

@[simp, grind =] theorem ruledBlowupPosSec_fst (n : ℤ) (m : ℕ) :
    (ruledBlowupPosSec n m).1 = ruledPosSectionClass n := (rfl)

@[simp, grind =] theorem ruledBlowupPosSec_snd (n : ℤ) (m : ℕ) :
    (ruledBlowupPosSec n m).2 = 0 := (rfl)

/-- The class `C_+ + F = ((1, n + 1), 0)` of self-intersection `n + 2`. -/
def ruledBlowupPosSecPlusFiber (n : ℤ) (m : ℕ) : (ℤ × ℤ) × (Fin m → ℤ) :=
  ruledBlowupPosSec n m + ruledBlowupFiber m

theorem ruledBlowupPosSecPlusFiber_def (n : ℤ) (m : ℕ) :
    ruledBlowupPosSecPlusFiber n m = ruledBlowupPosSec n m + ruledBlowupFiber m := (rfl)

@[simp, grind =] theorem ruledBlowupPosSecPlusFiber_fst (n : ℤ) (m : ℕ) :
    (ruledBlowupPosSecPlusFiber n m).1 = (1, n + 1) := by
  ext <;> simp [ruledBlowupPosSecPlusFiber_def]

@[simp, grind =] theorem ruledBlowupPosSecPlusFiber_snd (n : ℤ) (m : ℕ) :
    (ruledBlowupPosSecPlusFiber n m).2 = 0 := by simp [ruledBlowupPosSecPlusFiber_def]

/-- The `i`-th exceptional class `E_i = (0, Pi.single i 1)` of self-intersection `-1`. -/
def ruledBlowupExc (m : ℕ) (i : Fin m) : (ℤ × ℤ) × (Fin m → ℤ) := (0, Pi.single i 1)

theorem ruledBlowupExc_def (m : ℕ) (i : Fin m) : ruledBlowupExc m i = (0, Pi.single i 1) := (rfl)

@[simp, grind =] theorem ruledBlowupExc_fst (m : ℕ) (i : Fin m) :
    (ruledBlowupExc m i).1 = 0 := (rfl)

@[simp, grind =] theorem ruledBlowupExc_snd (m : ℕ) (i : Fin m) :
    (ruledBlowupExc m i).2 = Pi.single i 1 := (rfl)

/-- Canonical class `K_{n, g, m} = -2 C₀ + (2g - 2 - n) F + ∑ E_i`. -/
def ruledBlowupCanonical (n : ℤ) (g m : ℕ) : (ℤ × ℤ) × (Fin m → ℤ) :=
  ((-2, 2 * (g : ℤ) - 2 - n), fun _ ↦ 1)

theorem ruledBlowupCanonical_def (n : ℤ) (g m : ℕ) :
    ruledBlowupCanonical n g m = ((-2, 2 * (g : ℤ) - 2 - n), fun _ ↦ 1) := (rfl)

@[simp, grind =] theorem ruledBlowupCanonical_fst (n : ℤ) (g m : ℕ) :
    (ruledBlowupCanonical n g m).1 = (-2, 2 * (g : ℤ) - 2 - n) := (rfl)

@[simp, grind =] theorem ruledBlowupCanonical_snd (n : ℤ) (g m : ℕ) :
    (ruledBlowupCanonical n g m).2 = fun _ ↦ 1 := (rfl)

theorem ruledBlowupForm_negSec_self (n : ℤ) (m : ℕ) :
    ruledBlowupForm n m (ruledBlowupNegSec m) (ruledBlowupNegSec m) = -n := by simp

theorem ruledBlowupForm_fiber_self (n : ℤ) (m : ℕ) :
    ruledBlowupForm n m (ruledBlowupFiber m) (ruledBlowupFiber m) = 0 := by simp

theorem ruledBlowupForm_negSec_fiber (n : ℤ) (m : ℕ) :
    ruledBlowupForm n m (ruledBlowupNegSec m) (ruledBlowupFiber m) = 1 := by simp

theorem ruledBlowupForm_posSec_self (n : ℤ) (m : ℕ) :
    ruledBlowupForm n m (ruledBlowupPosSec n m) (ruledBlowupPosSec n m) = n := by simp

theorem ruledBlowupForm_posSec_fiber (n : ℤ) (m : ℕ) :
    ruledBlowupForm n m (ruledBlowupPosSec n m) (ruledBlowupFiber m) = 1 := by simp

theorem ruledBlowupForm_posSecPlusFiber_self (n : ℤ) (m : ℕ) :
    ruledBlowupForm n m (ruledBlowupPosSecPlusFiber n m) (ruledBlowupPosSecPlusFiber n m) =
      n + 2 := by simp; ring

theorem ruledBlowupForm_exc_self (n : ℤ) (m : ℕ) (i : Fin m) :
    ruledBlowupForm n m (ruledBlowupExc m i) (ruledBlowupExc m i) = -1 := by simp [Pi.single_apply]

/-- Self-intersection of the canonical class: `K_{n, g, m}² = 8(1 - g) - m`. -/
theorem ruledBlowupForm_canonical_self (n : ℤ) (g m : ℕ) :
    ruledBlowupForm n m (ruledBlowupCanonical n g m) (ruledBlowupCanonical n g m) =
      8 * (1 - (g : ℤ)) - (m : ℤ) := by simp; ring

/-- The canonical class `ruledBlowupCanonical n g m` is characteristic for
`ruledBlowupForm n m`. -/
theorem isCharacteristic_ruledBlowupCanonical (n : ℤ) (g m : ℕ) :
    (ruledBlowupForm n m).IsCharacteristic (ruledBlowupCanonical n g m) := by
  rw [LinearMap.BilinForm.isCharacteristic_int_iff_even]; rintro ⟨⟨a, b⟩, e⟩
  simp only [ruledBlowupForm_apply, ruledIntersectBilinForm_apply,
    ruledBlowupCanonical_fst, ruledBlowupCanonical_snd]
  have ⟨t, ht⟩ : Even (a ^ 2 + a) := by
    rcases Int.even_or_odd a with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨2 * q ^ 2 + q, by ring⟩
    · exact ⟨2 * q ^ 2 + 3 * q + 1, by ring⟩
  have ⟨s, hs⟩ : Even (∑ i : Fin m, (e i * e i - 1 * e i)) :=
    Finset.even_sum _ fun _ _ ↦ even_mul_self_sub_mul_of_odd odd_one
  refine ⟨-n * t + a * b + b - ((g : ℤ) - 1) * a - s, ?_⟩
  rw [Finset.sum_sub_distrib] at hs; linear_combination -n * ht - hs

/-- Adjunction degree `A² + K_{n, g, m} · A` on the blown-up ruled surface lattice. -/
def ruledBlowupAdjDeg (n : ℤ) (g : ℕ) {m : ℕ} (A : (ℤ × ℤ) × (Fin m → ℤ)) : ℤ :=
  ruledBlowupForm n m A A + ruledBlowupForm n m (ruledBlowupCanonical n g m) A

theorem ruledBlowupAdjDeg_def (n : ℤ) (g : ℕ) {m : ℕ} (A : (ℤ × ℤ) × (Fin m → ℤ)) :
    ruledBlowupAdjDeg n g A =
      ruledBlowupForm n m A A + ruledBlowupForm n m (ruledBlowupCanonical n g m) A := (rfl)

/-- The adjunction degree `A² + K · A` is always even. -/
theorem even_ruledBlowupAdjDeg (n : ℤ) (g : ℕ) {m : ℕ} (A : (ℤ × ℤ) × (Fin m → ℤ)) :
    Even (ruledBlowupAdjDeg n g A) := by
  obtain ⟨t, ht⟩ := (LinearMap.BilinForm.isCharacteristic_int_iff_even _ _).mp
    (isCharacteristic_ruledBlowupCanonical n g m) A
  exact ⟨t + ruledBlowupForm n m (ruledBlowupCanonical n g m) A, by
    rw [ruledBlowupAdjDeg_def]; linarith⟩

theorem ruledBlowupAdjDeg_fiber (n : ℤ) (g m : ℕ) :
    ruledBlowupAdjDeg n g (ruledBlowupFiber m) = -2 := by simp [ruledBlowupAdjDeg_def]

theorem ruledBlowupAdjDeg_negSec (n : ℤ) (g m : ℕ) :
    ruledBlowupAdjDeg n g (ruledBlowupNegSec m) = 2 * (g : ℤ) - 2 := by
  simp [ruledBlowupAdjDeg_def]; ring

theorem ruledBlowupAdjDeg_posSec (n : ℤ) (g m : ℕ) :
    ruledBlowupAdjDeg n g (ruledBlowupPosSec n m) = 2 * (g : ℤ) - 2 := by
  simp [ruledBlowupAdjDeg_def]; ring

theorem ruledBlowupAdjDeg_exc (n : ℤ) (g m : ℕ) (i : Fin m) :
    ruledBlowupAdjDeg n g (ruledBlowupExc m i) = -2 := by
  simp [ruledBlowupAdjDeg_def, Pi.single_apply]

/-- Explicit canonical-preserving `ℤ`-linear isometry
`ruledBlowupForm (2 * r) m ≃ ruledBlowupForm 0 m` shifting the fiber coordinate by `-r`. -/
def ruledBlowupEvenEquiv (r : ℤ) (m : ℕ) :
    (ruledBlowupForm (2 * r) m).IsometryEquiv (ruledBlowupForm 0 m) where
  toFun x := ((x.1.1, x.1.2 - r * x.1.1), x.2)
  invFun x := ((x.1.1, x.1.2 + r * x.1.1), x.2)
  left_inv _ := Prod.ext (Prod.ext rfl (by ring)) rfl
  right_inv _ := Prod.ext (Prod.ext rfl (by ring)) rfl
  map_add' _ _ := Prod.ext (Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add]; ring)) rfl
  map_smul' _ _ := Prod.ext (Prod.ext rfl (by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)) rfl
  map_app' _ _ := by simp only [ruledBlowupForm_apply, ruledIntersectBilinForm_apply]; ring

@[simp, grind =] theorem ruledBlowupEvenEquiv_apply (r : ℤ) (m : ℕ) (x : (ℤ × ℤ) × (Fin m → ℤ)) :
    ruledBlowupEvenEquiv r m x = ((x.1.1, x.1.2 - r * x.1.1), x.2) := (rfl)

@[simp, grind =] theorem ruledBlowupEvenEquiv_symm_apply (r : ℤ) (m : ℕ)
    (x : (ℤ × ℤ) × (Fin m → ℤ)) :
    (ruledBlowupEvenEquiv r m).symm x = ((x.1.1, x.1.2 + r * x.1.1), x.2) := (rfl)

theorem ruledBlowupEvenEquiv_canonical (r : ℤ) (g m : ℕ) :
    ruledBlowupEvenEquiv r m (ruledBlowupCanonical (2 * r) g m) = ruledBlowupCanonical 0 g m := by
  refine Prod.ext (Prod.ext rfl ?_) rfl; simp; ring

/-- Explicit canonical-preserving elementary-transformation isometry
`ruledBlowupForm (2 * r + 1) (m + 1) ≃ ruledBlowupForm 0 (m + 1)`. -/
def ruledBlowupOddEquiv (r : ℤ) (m : ℕ) :
    (ruledBlowupForm (2 * r + 1) (m + 1)).IsometryEquiv (ruledBlowupForm 0 (m + 1)) where
  toFun x := ((x.1.1, x.1.2 - r * x.1.1 + x.2 0), Fin.cons (-x.1.1 - x.2 0) (fun i ↦ x.2 i.succ))
  invFun x :=
    ((x.1.1, x.1.2 + (r + 1) * x.1.1 + x.2 0), Fin.cons (-x.1.1 - x.2 0) (fun i ↦ x.2 i.succ))
  left_inv _ := Prod.ext (Prod.ext rfl (by simp only [Fin.cons_zero]; ring))
    (funext fun j ↦ Fin.cases (by simp only [Fin.cons_zero]; ring) (fun _ ↦ rfl) j)
  right_inv _ := Prod.ext (Prod.ext rfl (by simp only [Fin.cons_zero]; ring))
    (funext fun j ↦ Fin.cases (by simp only [Fin.cons_zero]; ring) (fun _ ↦ rfl) j)
  map_add' _ _ := Prod.ext
    (Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring))
    (funext fun j ↦ Fin.cases (by change -(_ + _) - (_ + _) = (-_ - _) + (-_ - _); ring)
      (fun _ ↦ rfl) j)
  map_smul' _ _ := Prod.ext
    (Prod.ext rfl (by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]; ring))
    (funext fun j ↦ Fin.cases (by simp only [Fin.cons_zero, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) (fun _ ↦ rfl) j)
  map_app' _ _ := by simp only [ruledBlowupForm_apply, ruledIntersectBilinForm_apply,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring

@[simp, grind =] theorem ruledBlowupOddEquiv_apply (r : ℤ) (m : ℕ)
    (x : (ℤ × ℤ) × (Fin (m + 1) → ℤ)) :
    ruledBlowupOddEquiv r m x =
      ((x.1.1, x.1.2 - r * x.1.1 + x.2 0), Fin.cons (-x.1.1 - x.2 0) (fun i ↦ x.2 i.succ)) := (rfl)

@[simp, grind =] theorem ruledBlowupOddEquiv_symm_apply (r : ℤ) (m : ℕ)
    (x : (ℤ × ℤ) × (Fin (m + 1) → ℤ)) :
    (ruledBlowupOddEquiv r m).symm x =
      ((x.1.1, x.1.2 + (r + 1) * x.1.1 + x.2 0),
        Fin.cons (-x.1.1 - x.2 0) (fun i ↦ x.2 i.succ)) := (rfl)

theorem ruledBlowupOddEquiv_canonical (r : ℤ) (g m : ℕ) :
    ruledBlowupOddEquiv r m (ruledBlowupCanonical (2 * r + 1) g (m + 1)) =
      ruledBlowupCanonical 0 g (m + 1) :=
  Prod.ext (Prod.ext rfl (by simp; ring)) (funext fun j ↦ Fin.cases (by simp) (fun _ ↦ rfl) j)

end RuledBlowupLattice

/-! ### Twist-Knot Seifert Matrices and Alexander Polynomials -/
section TwistKnotAlexander
open LaurentPolynomial

/-- Standard genus-one Seifert matrix `((-1, 1), (0, n))` of the `n`-twist knot `K_n`. -/
def twistKnotSeifertMatrix (n : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => n

theorem twistKnotSeifertMatrix_def (n : ℤ) :
    twistKnotSeifertMatrix n =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => n := (rfl)

@[simp, grind =] theorem twistKnotSeifertMatrix_apply_zero_zero (n : ℤ) :
    twistKnotSeifertMatrix n 0 0 = -1 := (rfl)

@[simp, grind =] theorem twistKnotSeifertMatrix_apply_zero_one (n : ℤ) :
    twistKnotSeifertMatrix n 0 1 = 1 := (rfl)

@[simp, grind =] theorem twistKnotSeifertMatrix_apply_one_zero (n : ℤ) :
    twistKnotSeifertMatrix n 1 0 = 0 := (rfl)

@[simp, grind =] theorem twistKnotSeifertMatrix_apply_one_one (n : ℤ) :
    twistKnotSeifertMatrix n 1 1 = n := (rfl)

/-- Alexander polynomial of `twistKnotSeifertMatrix n`: `-n T + (2n + 1) - n T⁻¹`. -/
theorem alexander_twistKnotSeifertMatrix (n : ℤ) :
    TauCeti.KnotTheory.alexander (twistKnotSeifertMatrix n) =
      -C n * T 1 + C (2 * n + 1) - C n * T (-1) := by
  rw [TauCeti.KnotTheory.alexander_fin_two]
  simp only [twistKnotSeifertMatrix_apply_zero_zero, twistKnotSeifertMatrix_apply_zero_one,
    twistKnotSeifertMatrix_apply_one_zero, twistKnotSeifertMatrix_apply_one_one,
    map_neg, map_one, map_zero, map_add, map_mul, map_ofNat]; ring

/-- Elliptic knot-surgery division identity: `(T - T⁻¹)(n (T⁻¹ - T)) = -n T² + 2n - n T⁻²`. -/
theorem twistKnot_knotSurgery_div_eq (n : ℤ) :
    (T 1 - T (-1) : ℤ[T;T⁻¹]) * (C n * (T (-1) - T 1)) =
      C (-n) * T 2 + C (2 * n) - C n * T (-2) := by
  have h1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; norm_num
  have h2 : (T 1 : ℤ[T;T⁻¹]) * T 1 = T 2 := by rw [← T_add]; norm_num
  have h3 : (T (-1) : ℤ[T;T⁻¹]) * T (-1) = T (-2) := by rw [← T_add]; norm_num
  simp only [map_neg, map_mul, map_ofNat]
  linear_combination 2 * C n * h1 - C n * h2 - C n * h3

/-- Twist-knot surgery factors `m (T⁻¹ - T)` and `n (T⁻¹ - T)` are unit-equivalent iff `m = n`. -/
theorem laurentUnitEquiv_twistKnotDiff_iff (m n : ℕ) :
    LaurentUnitEquiv (C (m : ℤ) * (T (-1) - T 1)) (C (n : ℤ) * (T (-1) - T 1)) ↔ m = n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ LaurentUnitEquiv.refl _⟩
  obtain ⟨ε, k, hε, heq⟩ := laurentUnitEquiv_iff.mp h
  have hTne : (T (-1) - T 1 : ℤ[T;T⁻¹]) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 1) h0; simp at hc
  have hC : C (m : ℤ) = T k * C (ε * (n : ℤ)) :=
    mul_right_cancel₀ hTne (by rw [heq, map_mul]; ring)
  have hck := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff k) hC
  simp only [C_apply, coeff_T_mul, sub_self, ↓reduceIte] at hck
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte] at hck; rcases hε with rfl | rfl <;> omega
  · simp only [hk, ↓reduceIte] at hck
    have hc0 := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 0) hC
    simp only [C_apply, coeff_T_mul, zero_sub, neg_eq_zero, hk, ↓reduceIte] at hc0
    rcases hε with rfl | rfl <;> omega

/-- Distinct `m ≠ n : ℕ` give Laurent unit-inequivalent surgery factors `m (T⁻¹ - T)`. -/
theorem not_laurentUnitEquiv_twistKnotDiff_of_ne {m n : ℕ} (hmn : m ≠ n) :
    ¬ LaurentUnitEquiv (C (m : ℤ) * (T (-1) - T 1)) (C (n : ℤ) * (T (-1) - T 1)) :=
  fun h ↦ hmn ((laurentUnitEquiv_twistKnotDiff_iff m n).mp h)
end TwistKnotAlexander
end PaperLib.LowDimTopology.Cork
