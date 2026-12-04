module

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import PaperLib.RingTheory.Idempotents.Reflexive
public import PaperLib.RingTheory.Nilpotent.ReducedHierarchy
public import PaperLib.RingTheory.NonUnitalSubring.LocalUnits
public import PaperLib.Topology.Separation.PSpace
public import Mathlib.Algebra.Quaternion

import PaperLib.RingTheory.Derivation.RingDerivation.Posner
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Reflexive Rings, Matrix Invariance, Upper-Triangular Subrings, and Hierarchy Separations

We develop subset and permanence criteria for Mason–Kwak–Lee reflexive rings (`Ring.IsReflexive`
from `PaperLib.RingTheory.Idempotents.Reflexive`), Kwak–Lee's Morita invariance theorem for full
matrix rings, shift criteria for `Matrix.upperToeplitzSubring` (`V_n(R)`) and non-reflexivity of
`U_2(ℤ)` (using the canonical subrings from `PaperLib.LinearAlgebra.Matrix.TriangularSubring`),
Kim–Lee's reversibility theorem for `V_n(R)` and `D_2(R)` over reduced rings, and strict separation
witnesses separating semicommutative rings from reversible rings (`D_3(ℤ)`) and reversible rings
from symmetric rings (`QuaternionAlgebra (ZMod 4) (-1) 0 (-1)`).

## Main results

* `PaperLib.Ring.isReflexive_iff_subset`,
  `PaperLib.Ring.IsReflexive.forall_mul_mul_eq_zero_of_subset`,
  `PaperLib.Ring.instIsReflexiveOfCommSemigroup`, `PaperLib.MulEquiv.isReflexive_iff`: subset and
  semigroup/equivalence criteria for reflexive rings.
* `PaperLib.IsSemiprimeRing.toIsReflexive`, `PaperLib.Ring.IsVonNeumannRegular.isSemiprimeRing`,
  `PaperLib.Ring.IsVonNeumannRegular.isReflexive`, `PaperLib.Ring.IsReversible.isReflexive`:
  implications from semiprime, von Neumann regular, and reversible rings to reflexive rings.
* `PaperLib.Ring.instIsReflexiveMatrix`, `PaperLib.Matrix.isReflexive_iff`: Kwak–Lee matrix
  invariance theorem.
* `PaperLib.Matrix.mem_upperToeplitzSubring_iff_shift_add_two_lt`,
  `PaperLib.Matrix.mem_upperToeplitzSubring_iff_shift`,
  `PaperLib.Matrix.upperToeplitzSubring_two_eq`,
  `PaperLib.Matrix.not_isReflexive_upperTriangularSubring_two_int`: shift criterion and `n = 2`
  collapse for `V_n(R)` and non-reflexivity of `U_2(ℤ)`.
* `PaperLib.Matrix.instIsReversibleUpperToeplitzSubring`,
  `PaperLib.Matrix.instIsReversibleConstDiagUpperTriangularSubringTwo`: Kim–Lee reversibility of
  `V_n(R)` and `D_2(R)` over reduced rings.
* `PaperLib.Matrix.isSemicommutative_constDiagUpperTriangularSubring_three_of_isDomain`,
  `PaperLib.Matrix.not_isReversible_constDiagUpperTriangularSubring_three`,
  `PaperLib.Matrix.isSemicommutative_and_not_isReversible_constDiag_three_int`,
  `PaperLib.QuaternionAlgebra.isReversible_zmod_four`,
  `PaperLib.QuaternionAlgebra.not_isSymmetric_zmod_four`,
  `PaperLib.QuaternionAlgebra.isReversible_and_not_isSymmetric_zmod_four`: strict hierarchy
  separation witnesses on `D_3(R)`, `D_3(ℤ)`, and `QuaternionAlgebra (ZMod 4) (-1) 0 (-1)`.

## References

* G. Mason, *Reflexive ideals*, Comm. Algebra 9 (1981), 1709–1724.
  DOI: `10.1080/00927878108822678`.
* N. K. Kim and Y. Lee, *Extensions of reversible rings*, J. Pure Appl. Algebra 185 (2003),
  207–223. DOI: `10.1016/s0022-4049(03)00109-9`.
* T. K. Kwak and Y. Lee, *Reflexive property of rings*, Comm. Algebra 40 (2012), 1576–1594.
  DOI: `10.1080/00927872.2011.554474`.
* T. Y. Lam, *Lectures on Modules and Rings*, Springer (1999). DOI: `10.1007/978-1-4612-0525-8`.
* T. Y. Lam, *A First Course in Noncommutative Rings*, Springer (2001).
  DOI: `10.1007/978-1-4419-8616-0`.
-/

public section

namespace PaperLib

/-! ### Reflexive Rings and Permanence Properties -/

section SemiringAPI
variable {R : Type*} [Semiring R]

/-- Subset characterization of reflexive semirings: `R` is reflexive iff for all subsets
`A, B : Set R`, `a * r * b = 0` on `A × R × B` implies `b * r * a = 0` on `B × R × A`. -/
theorem Ring.isReflexive_iff_subset :
    _root_.Ring.IsReflexive R ↔
      ∀ A B : Set R,
        (∀ a ∈ A, ∀ r : R, ∀ b ∈ B, a * r * b = 0) →
          ∀ b ∈ B, ∀ r : R, ∀ a ∈ A, b * r * a = 0 := by
  refine ⟨fun h A B hAB b hb r a ha ↦ ?_, fun h ↦ ⟨fun {a b} hab r ↦ ?_⟩⟩
  · exact _root_.Ring.IsReflexive.mul_eq_zero_of_forall_mul_eq_zero
      (a := a) (b := b) (fun s ↦ hAB a ha s b hb) r
  · exact h {a} {b} (fun a' ha' s b' hb' ↦ by
      rw [Set.mem_singleton_iff.mp ha', Set.mem_singleton_iff.mp hb']; exact hab s)
      b (Set.mem_singleton b) r a (Set.mem_singleton a)

/-- In a reflexive semiring `R`, if `(e * R) * A = 0` for `e : R` and `A : Set R`, then
`A * (R * e) = 0`. -/
theorem Ring.IsReflexive.forall_mul_mul_eq_zero_of_subset [_root_.Ring.IsReflexive R]
    (e : R) (A : Set R) (h : ∀ r : R, ∀ a ∈ A, e * r * a = 0) :
    ∀ a ∈ A, ∀ r : R, a * r * e = 0 :=
  fun a ha ↦ _root_.Ring.IsReflexive.mul_eq_zero_of_forall_mul_eq_zero
    (a := e) (b := a) (fun r ↦ h r a ha)

end SemiringAPI

/-- Every commutative semiring is reflexive. -/
instance Ring.instIsReflexiveOfCommSemigroup {R : Type*} [CommSemiring R] :
    _root_.Ring.IsReflexive R :=
  ⟨fun {a b} h r ↦ by
    have hcomm : b * r * a = a * r * b := by
      rw [mul_comm (b * r) a, mul_comm b r, mul_assoc]
    exact hcomm.trans (h r)⟩

section EquivTransfer

section GenericEquiv
variable {R S F : Type*} [Semiring R] [Semiring S]
  [EquivLike F R S] [MulEquivClass F R S] [ZeroHomClass F R S]

private theorem isReflexive_of_equiv (e : F) (hS : _root_.Ring.IsReflexive S) :
    _root_.Ring.IsReflexive R :=
  ⟨fun {a b} hab r ↦ (map_eq_zero_iff e (EquivLike.injective e)).mp <| by
    simpa only [map_mul] using
      hS.mul_eq_zero_of_forall_mul_eq_zero (a := e a) (b := e b) (fun s ↦ by
        obtain ⟨r₀, rfl⟩ := EquivLike.surjective e s
        rw [← map_mul, ← map_mul, hab r₀, map_zero]) (e r)⟩

end GenericEquiv

/-- Multiplicative equivalences between semirings preserve and reflect reflexivity. -/
theorem MulEquiv.isReflexive_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃* S) :
    _root_.Ring.IsReflexive R ↔ _root_.Ring.IsReflexive S :=
  ⟨isReflexive_of_equiv e.symm, isReflexive_of_equiv e⟩

end EquivTransfer

/-! ### Hierarchy Implications and Kwak–Lee Matrix Theorem -/

section HierarchyImplications

/-- Every semiprime associative ring is reflexive. -/
theorem IsSemiprimeRing.toIsReflexive {R : Type*} [Ring R] [IsSemiprimeRing R] :
    _root_.Ring.IsReflexive R :=
  ⟨fun {a b} hab r ↦ IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero fun s ↦ by
    calc (b * r * a) * s * (b * r * a)
        = (b * r) * ((a * s * b) * (r * a)) := by simp only [mul_assoc]
      _ = 0 := by rw [hab s, zero_mul, mul_zero]⟩

/-- Every von Neumann regular associative ring is semiprime. -/
theorem Ring.IsVonNeumannRegular.isSemiprimeRing {R : Type*} [Ring R]
    (h : _root_.Ring.IsVonNeumannRegular R) : IsSemiprimeRing R := by
  rw [isSemiprimeRing_iff_isSemiprime_bot, TwoSidedIdeal.isSemiprime_iff]
  intro J hJJ x hx
  obtain ⟨y, hxy⟩ := (_root_.Ring.isVonNeumannRegular_iff.mp h) x
  rw [← hxy]
  exact hJJ (TwoSidedIdeal.mul_mem_mul (J.mul_mem_right x y hx) hx)

/-- Every von Neumann regular associative ring is reflexive. -/
theorem Ring.IsVonNeumannRegular.isReflexive {R : Type*} [Ring R]
    (h : _root_.Ring.IsVonNeumannRegular R) : _root_.Ring.IsReflexive R :=
  have : IsSemiprimeRing R := PaperLib.Ring.IsVonNeumannRegular.isSemiprimeRing h
  inferInstance

/-- Every reversible semiring is reflexive. -/
theorem Ring.IsReversible.isReflexive {R : Type*} [Semiring R] [_root_.Ring.IsReversible R] :
    _root_.Ring.IsReflexive R :=
  ⟨fun {a b} hab r ↦ by
    have h0 : a * b = 0 := by simpa only [mul_one] using hab 1
    have hba : b * a = 0 := _root_.Ring.IsReversible.mul_zero_comm h0
    exact _root_.Ring.IsSemicommutative.mul_zero_insert hba r⟩

end HierarchyImplications

section MatrixReflexive

/-- **Kwak–Lee Matrix Theorem (forward direction)**: if `R` is reflexive, then every finite square
matrix ring `Matrix n n R` is reflexive. -/
instance Ring.instIsReflexiveMatrix {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    [_root_.Ring.IsReflexive R] : _root_.Ring.IsReflexive (Matrix n n R) :=
  ⟨fun {A B} hAB C ↦ by
    ext i j
    rw [Matrix.zero_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    refine _root_.Ring.IsReflexive.mul_eq_zero_of_forall_mul_eq_zero
      (a := A p j) (b := B i q) (fun r ↦ ?_) (C q p)
    have hsingle := congrFun (congrFun (hAB (Matrix.single j i r)) p) q
    rw [Matrix.zero_apply, Matrix.mul_apply, Finset.sum_eq_single i] at hsingle
    · simpa [Matrix.mul_single_apply_same] using hsingle
    · intro k _ hk
      rw [Matrix.mul_single_apply_of_ne (c := r) j i p k hk, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi⟩

/-- **Kwak–Lee Matrix Theorem**: for a nonempty finite index type `n`, `Matrix n n R` is reflexive
if and only if `R` is reflexive. -/
theorem Matrix.isReflexive_iff {n R : Type*} [Nonempty n] [Fintype n] [DecidableEq n] [Semiring R] :
    _root_.Ring.IsReflexive (Matrix n n R) ↔ _root_.Ring.IsReflexive R := by
  refine ⟨fun h ↦ ⟨fun {a b} hab r ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hmat : ∀ C : Matrix n n R,
      Matrix.single i₀ i₀ a * C * Matrix.single i₀ i₀ b = 0 := fun C ↦ by
    rw [Matrix.single_mul_mul_single, hab (C i₀ i₀), Matrix.single_zero]
  have hres := congrFun (congrFun
    (h.mul_eq_zero_of_forall_mul_eq_zero hmat (Matrix.single i₀ i₀ r)) i₀) i₀
  simpa only [Matrix.single_mul_mul_single, Matrix.single_apply_same, Matrix.zero_apply] using hres

end MatrixReflexive

/-! ### Triangular Subring Characterizations and Non-Reflexivity of `U_2(ℤ)` -/

section SubringDefs

open _root_.Matrix

variable {n : ℕ} {R : Type*} [Ring R]

private theorem mul_apply_eq_sum_fin_of_isUpperTriangular {m : ℕ} {S : Type*}
    [NonUnitalNonAssocSemiring S] {A B : Matrix (Fin m) (Fin m) S}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular)
    {i j : Fin m} (hij : (i : ℕ) ≤ (j : ℕ)) :
    (A * B) i j =
      ∑ s : Fin ((j : ℕ) - (i : ℕ) + 1),
        A i ⟨(i : ℕ) + s.1, by omega⟩ * B ⟨(i : ℕ) + s.1, by omega⟩ j := by
  rw [Matrix.mul_apply]
  let f : Fin ((j : ℕ) - (i : ℕ) + 1) → Fin m := fun s ↦ ⟨(i : ℕ) + s.1, by omega⟩
  have hf : Function.Injective f := fun s₁ s₂ hs ↦ by
    ext
    have hval := congrArg Fin.val hs
    dsimp [f] at hval
    omega
  symm
  refine Fintype.sum_of_injective f hf _ _ ?_ (fun _ ↦ rfl)
  intro k hk
  by_cases hki : (k : ℕ) < (i : ℕ)
  · rw [hA (Fin.lt_def.mpr hki), zero_mul]
  · by_cases hjk : (j : ℕ) < (k : ℕ)
    · rw [hB (Fin.lt_def.mpr hjk), mul_zero]
    · exact absurd ⟨⟨(k : ℕ) - (i : ℕ), by omega⟩, Fin.ext (by dsimp [f]; omega)⟩ hk

private theorem toeplitz_mul_apply_eq_sum_fin {m : ℕ} {S : Type*} [NonUnitalNonAssocSemiring S]
    {A B : Matrix (Fin m) (Fin m) S}
    (hA : A.IsUpperTriangular ∧ ∀ (i j i' j' : Fin m),
      i ≤ j → i' ≤ j' → j.1 - i.1 = j'.1 - i'.1 → A i j = A i' j')
    (hB : B.IsUpperTriangular ∧ ∀ (i j i' j' : Fin m),
      i ≤ j → i' ≤ j' → j.1 - i.1 = j'.1 - i'.1 → B i j = B i' j')
    {i j : Fin m} (hij : (i : ℕ) ≤ (j : ℕ)) :
    (A * B) i j =
      ∑ s : Fin ((j : ℕ) - (i : ℕ) + 1),
        A ⟨0, by omega⟩ ⟨s.1, by omega⟩ * B ⟨0, by omega⟩ ⟨(j : ℕ) - (i : ℕ) - s.1, by omega⟩ := by
  rw [mul_apply_eq_sum_fin_of_isUpperTriangular hA.1 hB.1 hij]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h1 : A i ⟨(i : ℕ) + s.1, by omega⟩ = A ⟨0, by omega⟩ ⟨s.1, by omega⟩ :=
    hA.2 i ⟨(i : ℕ) + s.1, by omega⟩ ⟨0, by omega⟩ ⟨s.1, by omega⟩
      (Fin.le_iff_val_le_val.mpr (Nat.le_add_right _ _))
      (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) (by simp)
  have h2 : B ⟨(i : ℕ) + s.1, by omega⟩ j =
      B ⟨0, by omega⟩ ⟨(j : ℕ) - (i : ℕ) - s.1, by omega⟩ :=
    hB.2 ⟨(i : ℕ) + s.1, by omega⟩ j ⟨0, by omega⟩ ⟨(j : ℕ) - (i : ℕ) - s.1, by omega⟩
      (Fin.le_iff_val_le_val.mpr (by simp; omega))
      (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) (by simp; omega)
  rw [h1, h2]

/-- Adjacent-shift characterization of `Matrix.upperToeplitzSubring` (`V_n(R)`) inside
`Matrix.constDiagUpperTriangularSubring` (`D_n(R)`) with `i + 2 < n` and `1 ≤ j`,
`j + 1 < n`. -/
theorem Matrix.mem_upperToeplitzSubring_iff_shift_add_two_lt {A : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ constDiagUpperTriangularSubring n R) :
    A ∈ upperToeplitzSubring n R ↔
      ∀ (i j : Fin n) (hi : (i : ℕ) + 2 < n), 1 ≤ (j : ℕ) → ∀ (hj2 : (j : ℕ) + 1 < n),
        A i j = A ⟨(i : ℕ) + 1, by omega⟩ ⟨(j : ℕ) + 1, hj2⟩ := by
  rw [mem_upperToeplitzSubring]
  rw [mem_constDiagUpperTriangularSubring] at hA
  refine ⟨fun h i j hi _ hj2 ↦ ?_, fun h ↦ ⟨hA.1, fun i j k l hij hkl hdiff ↦ ?_⟩⟩
  · by_cases hij : (i : ℕ) ≤ (j : ℕ)
    · exact h.2 i j ⟨(i : ℕ) + 1, by omega⟩ ⟨(j : ℕ) + 1, hj2⟩
        (Fin.le_iff_val_le_val.mpr hij) (Fin.le_iff_val_le_val.mpr (by simp; omega)) (by simp)
    · have h1 : A i j = 0 := hA.1 (Fin.lt_def.mpr (by omega) : j < i)
      have h2 : A ⟨(i : ℕ) + 1, by omega⟩ ⟨(j : ℕ) + 1, hj2⟩ = 0 :=
        hA.1 (Fin.lt_def.mpr (by simp; omega) :
          (⟨(j : ℕ) + 1, hj2⟩ : Fin n) < ⟨(i : ℕ) + 1, by omega⟩)
      rw [h1, h2]
  · have _ : (i : ℕ) ≤ (j : ℕ) := hij
    have _ : (k : ℕ) ≤ (l : ℕ) := hkl
    have hzero : ∀ (d p : ℕ) (hp : p + d < n),
        A ⟨p, by omega⟩ ⟨p + d, hp⟩ = A ⟨0, by omega⟩ ⟨d, by omega⟩ := by
      intro d p
      induction p with
      | zero => intro hp; congr 1; ext; simp
      | succ p ih =>
        intro hp
        by_cases hd : d = 0
        · subst hd
          exact hA.2 ⟨p + 1, hp⟩ ⟨0, by omega⟩
        · have hp_lt : p < n := by omega
          have hpd_lt : p + d < n := by omega
          let i₀ : Fin n := ⟨p, hp_lt⟩
          let j₀ : Fin n := ⟨p + d, hpd_lt⟩
          have hadj := h i₀ j₀ (by dsimp only [i₀]; omega) (by dsimp only [j₀]; omega)
            (by dsimp only [j₀]; omega)
          have heq1 : (⟨p + 1, by omega⟩ : Fin n) = ⟨i₀.1 + 1, by dsimp only [i₀]; omega⟩ :=
            Fin.ext rfl
          have heq2 : (⟨p + 1 + d, hp⟩ : Fin n) = ⟨j₀.1 + 1, by dsimp only [j₀]; omega⟩ :=
            Fin.ext (by dsimp only [j₀]; omega)
          rw [heq1, heq2, ← hadj]
          exact ih hpd_lt
    have hp1 : A i j = A ⟨0, by omega⟩ ⟨(j : ℕ) - (i : ℕ), by omega⟩ := by
      convert hzero ((j : ℕ) - (i : ℕ)) (i : ℕ) (by omega) using 2
      ext; simp; omega
    have hp2 : A k l = A ⟨0, by omega⟩ ⟨(l : ℕ) - (k : ℕ), by omega⟩ := by
      convert hzero ((l : ℕ) - (k : ℕ)) (k : ℕ) (by omega) using 2
      ext; simp; omega
    rw [hp1, hp2]
    congr 1
    ext
    exact hdiff

/-- Adjacent-shift characterization of `Matrix.upperToeplitzSubring` (`V_n(R)`) inside
`Matrix.constDiagUpperTriangularSubring` (`D_n(R)`) with `i + 1 < n` and `1 ≤ j`,
`j + 1 < n`. -/
theorem Matrix.mem_upperToeplitzSubring_iff_shift {A : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ constDiagUpperTriangularSubring n R) :
    A ∈ upperToeplitzSubring n R ↔
      ∀ (i j : Fin n) (hi : (i : ℕ) + 1 < n), 1 ≤ (j : ℕ) → ∀ (hj2 : (j : ℕ) + 1 < n),
        A i j = A ⟨(i : ℕ) + 1, hi⟩ ⟨(j : ℕ) + 1, hj2⟩ := by
  refine ⟨fun h i j hi _ hj2 ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_upperToeplitzSubring] at h
    by_cases hij : (i : ℕ) ≤ (j : ℕ)
    · exact h.2 i j ⟨(i : ℕ) + 1, hi⟩ ⟨(j : ℕ) + 1, hj2⟩
        (Fin.le_iff_val_le_val.mpr hij) (Fin.le_iff_val_le_val.mpr (by simp; omega)) (by simp)
    · rw [mem_constDiagUpperTriangularSubring] at hA
      have h1 : A i j = 0 := hA.1 (Fin.lt_def.mpr (by omega) : j < i)
      have h2 : A ⟨(i : ℕ) + 1, hi⟩ ⟨(j : ℕ) + 1, hj2⟩ = 0 :=
        hA.1 (Fin.lt_def.mpr (by simp; omega) :
          (⟨(j : ℕ) + 1, hj2⟩ : Fin n) < ⟨(i : ℕ) + 1, hi⟩)
      rw [h1, h2]
  · rw [PaperLib.Matrix.mem_upperToeplitzSubring_iff_shift_add_two_lt hA]
    intro i j hi hj1 hj2
    exact h i j (by omega) hj1 hj2

variable (R) in
/-- For `n = 2`, the upper-Toeplitz subring `V_2(R)` equals `D_2(R)`. -/
@[simp] theorem Matrix.upperToeplitzSubring_two_eq :
    upperToeplitzSubring 2 R = constDiagUpperTriangularSubring 2 R := by
  refine le_antisymm upperToeplitzSubring_le_constDiagUpperTriangularSubring ?_
  intro A hA
  rw [PaperLib.Matrix.mem_upperToeplitzSubring_iff_shift_add_two_lt hA]
  intro i j hi
  omega

/-- The `2 × 2` upper-triangular integer matrix ring `U_2(ℤ)` is not reflexive. -/
theorem Matrix.not_isReflexive_upperTriangularSubring_two_int :
    ¬ _root_.Ring.IsReflexive (upperTriangularSubring (Fin 2) ℤ) := by
  intro hrefl
  let e11 : upperTriangularSubring (Fin 2) ℤ :=
    ⟨Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ),
      single_mem_upperTriangularSubring (le_rfl : (0 : Fin 2) ≤ 0) 1⟩
  let e22 : upperTriangularSubring (Fin 2) ℤ :=
    ⟨Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℤ),
      single_mem_upperTriangularSubring (le_rfl : (1 : Fin 2) ≤ 1) 1⟩
  let e12 : upperTriangularSubring (Fin 2) ℤ :=
    ⟨Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ),
      single_mem_upperTriangularSubring (by decide : (0 : Fin 2) ≤ 1) 1⟩
  have hzero : ∀ R : upperTriangularSubring (Fin 2) ℤ, e22 * R * e11 = 0 := fun R ↦ by
    apply Subtype.ext
    change Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℤ) * R.1 *
      Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) = 0
    rw [Matrix.single_mul_mul_single]
    have hR10 : R.1 1 0 = 0 := (mem_upperTriangularSubring.mp R.2) (by decide : (0 : Fin 2) < 1)
    simp [hR10]
  have hres := congrFun (congrFun (congrArg Subtype.val
    (hrefl.mul_eq_zero_of_forall_mul_eq_zero hzero e12)) 0) 1
  have hval : (e11 * e12 * e22).1 0 1 = 1 := by
    change (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) *
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) *
      Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℤ)) 0 1 = 1
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same]
    simp
  rw [hval] at hres
  exact one_ne_zero hres

end SubringDefs

/-! ### Kim–Lee Reversibility of `V_n(R)` and `D_2(R)` and Hierarchy Separations -/

section KimLeeReversible

open _root_.Matrix

private def toeplitzEntry {n : ℕ} {R : Type*} [Ring R]
    (A : upperToeplitzSubring n R) (k : ℕ) : R :=
  if hk : k < n then A.1 ⟨0, by omega⟩ ⟨k, hk⟩ else 0

private theorem eq_zero_of_forall_toeplitzEntry_eq_zero {n : ℕ} {R : Type*} [Ring R]
    {A : upperToeplitzSubring n R}
    (h : ∀ k < n, toeplitzEntry A k = 0) : A = 0 := by
  apply Subtype.ext
  ext i j
  rw [ZeroMemClass.coe_zero, Matrix.zero_apply]
  have hA := mem_upperToeplitzSubring.mp A.2
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · have hdiff : (j : ℕ) - (i : ℕ) < n := by omega
    have hent := h ((j : ℕ) - (i : ℕ)) hdiff
    simp only [toeplitzEntry, hdiff, ↓reduceDIte] at hent
    have heq := hA.2 i j ⟨0, by omega⟩ ⟨(j : ℕ) - (i : ℕ), hdiff⟩
      (Fin.le_iff_val_le_val.mpr hij) (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) (by simp)
    exact heq.trans hent
  · exact hA.1 (Fin.lt_def.mpr (by omega) : j < i)

private theorem toeplitzEntry_mul_eq {n : ℕ} {R : Type*} [Ring R]
    (A B : upperToeplitzSubring n R) {k : ℕ} (hk : k < n) :
    toeplitzEntry (A * B) k =
      ∑ s ∈ Finset.range (k + 1), toeplitzEntry A s * toeplitzEntry B (k - s) := by
  simp only [toeplitzEntry, hk, ↓reduceDIte]
  change (A.1 * B.1) ⟨0, by omega⟩ ⟨k, hk⟩ = _
  rw [toeplitz_mul_apply_eq_sum_fin (mem_upperToeplitzSubring.mp A.2)
    (mem_upperToeplitzSubring.mp B.2) (Nat.zero_le k)]
  simp only [Nat.sub_zero]
  rw [Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsk : s < k + 1 := Finset.mem_range.mp hs
  have hsn : s < n := by omega
  have hksn : k - s < n := by omega
  simp [hsk, hsn, hksn]

/-- **Kim–Lee Theorem**: over any reduced ring `R`, the upper-triangular Toeplitz matrix subring
`Matrix.upperToeplitzSubring n R` (`V_n(R)`) is reversible for every `n : ℕ`. -/
instance Matrix.instIsReversibleUpperToeplitzSubring {n : ℕ} {R : Type*} [Ring R]
    [IsReduced R] : _root_.Ring.IsReversible (upperToeplitzSubring n R) :=
  ⟨fun {A B} hAB ↦ by
    let a := toeplitzEntry A
    let b := toeplitzEntry B
    have hsum : ∀ k < n, ∑ s ∈ Finset.range (k + 1), a s * b (k - s) = 0 := fun k hk ↦ by
      rw [← toeplitzEntry_mul_eq A B hk, hAB]
      simp [toeplitzEntry]
    have hprod_zero : ∀ k < n, ∀ i ≤ k, a i * b (k - i) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih_k =>
        intro hk i
        induction i using Nat.strong_induction_on with
        | _ i ih_i =>
          intro hik
          have hmul : (∑ s ∈ Finset.range (k + 1), a s * b (k - s)) * a i = 0 := by
            rw [hsum k hk, zero_mul]
          rw [Finset.sum_mul] at hmul
          have hsingle : ∑ s ∈ Finset.range (k + 1), (a s * b (k - s)) * a i =
              (a i * b (k - i)) * a i := by
            refine Finset.sum_eq_single i (fun s hs hsi ↦ ?_) (fun hni ↦ ?_)
            · have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
              rcases lt_or_gt_of_ne hsi with hlt | hgt
              · rw [ih_i s hlt (by omega), zero_mul]
              · have hdeg : i + (k - s) < k := by omega
                have hdegn : i + (k - s) < n := by omega
                have hab0 : a i * b (k - s) = 0 := by
                  simpa only [Nat.add_sub_cancel_left] using
                    ih_k (i + (k - s)) hdeg hdegn i (Nat.le_add_right i (k - s))
                have hba0 : b (k - s) * a i = 0 := _root_.Ring.IsReversible.mul_zero_comm hab0
                rw [mul_assoc, hba0, mul_zero]
            · exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hik)) hni
          rw [hsingle] at hmul
          have hsq : (b (k - i) * a i) ^ 2 = 0 := by
            rw [sq, mul_assoc (b (k - i)) (a i) (b (k - i) * a i),
              ← mul_assoc (a i) (b (k - i)) (a i), hmul, mul_zero]
          exact _root_.Ring.IsReversible.mul_zero_comm (IsReduced.eq_zero _ ⟨2, hsq⟩)
    refine eq_zero_of_forall_toeplitzEntry_eq_zero fun k hk ↦ ?_
    rw [toeplitzEntry_mul_eq B A hk]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hab0 : a (k - s) * b s = 0 := by
      have := hprod_zero k hk (k - s) (Nat.sub_le k s)
      rwa [Nat.sub_sub_self hsk] at this
    exact _root_.Ring.IsReversible.mul_zero_comm hab0⟩

/-- Over any reduced ring `R`, `Matrix.constDiagUpperTriangularSubring 2 R` (`D_2(R)`) is
reversible. -/
instance Matrix.instIsReversibleConstDiagUpperTriangularSubringTwo {R : Type*} [Ring R]
    [IsReduced R] : _root_.Ring.IsReversible (constDiagUpperTriangularSubring 2 R) := by
  let e : upperToeplitzSubring 2 R ≃+* constDiagUpperTriangularSubring 2 R :=
    RingEquiv.subringCongr (PaperLib.Matrix.upperToeplitzSubring_two_eq R)
  exact (e.isReversible_iff).mp inferInstance

end KimLeeReversible

section SeparationConstDiagThree

open _root_.Matrix

private theorem constDiag_three_mul_apply_00 {R : Type*} [Ring R]
    (A B : constDiagUpperTriangularSubring 3 R) :
    (A.1 * B.1) 0 0 = A.1 0 0 * B.1 0 0 :=
  mul_apply_diag_of_isUpperTriangular (mem_constDiagUpperTriangularSubring.mp A.2).1
    (mem_constDiagUpperTriangularSubring.mp B.2).1 0

private theorem constDiag_three_semicomm_diag_zero {R : Type*} [Ring R] [IsDomain R]
    {A B : constDiagUpperTriangularSubring 3 R} (C : constDiagUpperTriangularSubring 3 R)
    (hA0 : A.1 0 0 = 0) (hB0 : B.1 0 0 = 0) (hAB : A * B = 0) :
    A * C * B = 0 := by
  have hval : A.1 * B.1 = 0 := congrArg Subtype.val hAB
  have hA := mem_constDiagUpperTriangularSubring.mp A.2
  have hB := mem_constDiagUpperTriangularSubring.mp B.2
  have hC := mem_constDiagUpperTriangularSubring.mp C.2
  have hA11 : A.1 1 1 = 0 := (hA.2 1 0).trans hA0
  have hA22 : A.1 2 2 = 0 := (hA.2 2 0).trans hA0
  have hB11 : B.1 1 1 = 0 := (hB.2 1 0).trans hB0
  have hB22 : B.1 2 2 = 0 := (hB.2 2 0).trans hB0
  have hA10 : A.1 1 0 = 0 := hA.1 (by decide : (0 : Fin 3) < 1)
  have hA20 : A.1 2 0 = 0 := hA.1 (by decide : (0 : Fin 3) < 2)
  have hA21 : A.1 2 1 = 0 := hA.1 (by decide : (1 : Fin 3) < 2)
  have hB10 : B.1 1 0 = 0 := hB.1 (by decide : (0 : Fin 3) < 1)
  have hB20 : B.1 2 0 = 0 := hB.1 (by decide : (0 : Fin 3) < 2)
  have hB21 : B.1 2 1 = 0 := hB.1 (by decide : (1 : Fin 3) < 2)
  have hC10 : C.1 1 0 = 0 := hC.1 (by decide : (0 : Fin 3) < 1)
  have hC20 : C.1 2 0 = 0 := hC.1 (by decide : (0 : Fin 3) < 2)
  have hC21 : C.1 2 1 = 0 := hC.1 (by decide : (1 : Fin 3) < 2)
  have h02 : (A.1 * B.1) 0 2 = 0 := by rw [hval, Matrix.zero_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, hA0, hB22,
    zero_mul, mul_zero, zero_add, add_zero] at h02
  rcases mul_eq_zero.mp h02 with hb0 | hw0
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA0, hB0, hb0, hA11, hA22, hB11, hB22,
        hA10, hA20, hA21, hB10, hB20, hB21, hC20, hC21]
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA0, hB0, hw0, hA11, hA22, hB11, hB22,
        hA10, hA20, hA21, hB10, hB20, hB21, hC10, hC20, hC21]

/-- Over any domain `R`, the subring `D_3(R)` (`Matrix.constDiagUpperTriangularSubring 3 R`) is
semicommutative. -/
theorem Matrix.isSemicommutative_constDiagUpperTriangularSubring_three_of_isDomain
    {R : Type*} [Ring R] [IsDomain R] :
    _root_.Ring.IsSemicommutative (constDiagUpperTriangularSubring 3 R) := by
  refine ⟨fun {A B} hAB C ↦ ?_⟩
  have hval : A.1 * B.1 = 0 := congrArg Subtype.val hAB
  have hA := mem_constDiagUpperTriangularSubring.mp A.2
  have hB := mem_constDiagUpperTriangularSubring.mp B.2
  have h00 : A.1 0 0 * B.1 0 0 = 0 := by
    rw [← constDiag_three_mul_apply_00 A B, hval, Matrix.zero_apply]
  have hA11 : A.1 1 1 = A.1 0 0 := hA.2 1 0
  have hA22 : A.1 2 2 = A.1 0 0 := hA.2 2 0
  have hB11 : B.1 1 1 = B.1 0 0 := hB.2 1 0
  have hB22 : B.1 2 2 = B.1 0 0 := hB.2 2 0
  have hA10 : A.1 1 0 = 0 := hA.1 (by decide : (0 : Fin 3) < 1)
  have hA20 : A.1 2 0 = 0 := hA.1 (by decide : (0 : Fin 3) < 2)
  have hA21 : A.1 2 1 = 0 := hA.1 (by decide : (1 : Fin 3) < 2)
  have hB10 : B.1 1 0 = 0 := hB.1 (by decide : (0 : Fin 3) < 1)
  have hB20 : B.1 2 0 = 0 := hB.1 (by decide : (0 : Fin 3) < 2)
  have hB21 : B.1 2 1 = 0 := hB.1 (by decide : (1 : Fin 3) < 2)
  have h01 : (A.1 * B.1) 0 1 = 0 := by rw [hval, Matrix.zero_apply]
  have h12 : (A.1 * B.1) 1 2 = 0 := by rw [hval, Matrix.zero_apply]
  have h02 : (A.1 * B.1) 0 2 = 0 := by rw [hval, Matrix.zero_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, hA11, hB11, hB22,
    hA10, hB21, zero_mul, mul_zero, add_zero, zero_add] at h01 h12 h02
  rcases mul_eq_zero.mp h00 with hA0 | hB0
  · by_cases hBx : B.1 0 0 = 0
    · exact constDiag_three_semicomm_diag_zero C hA0 hBx hAB
    · have hb0 : A.1 0 1 = 0 := by
        rw [hA0, zero_mul, zero_add] at h01
        exact (mul_eq_zero.mp h01).resolve_right hBx
      have hd0 : A.1 1 2 = 0 := by
        rw [hA0, zero_mul, zero_add] at h12
        exact (mul_eq_zero.mp h12).resolve_right hBx
      have hc0 : A.1 0 2 = 0 := by
        rw [hA0, zero_mul, zero_add, hb0, zero_mul, zero_add] at h02
        exact (mul_eq_zero.mp h02).resolve_right hBx
      have hA_zero : A.1 = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hA0, hb0, hc0, hd0, hA11, hA22, hA10, hA20, hA21]
      apply Subtype.ext
      simp [hA_zero]
  · by_cases hAx : A.1 0 0 = 0
    · exact constDiag_three_semicomm_diag_zero C hAx hB0 hAB
    · have hy0 : B.1 0 1 = 0 := by
        rw [hB0, mul_zero, add_zero] at h01
        exact (mul_eq_zero.mp h01).resolve_left hAx
      have hw0 : B.1 1 2 = 0 := by
        rw [hB0, mul_zero, add_zero] at h12
        exact (mul_eq_zero.mp h12).resolve_left hAx
      have hz0 : B.1 0 2 = 0 := by
        rw [hB0, mul_zero, add_zero, hw0, mul_zero, add_zero] at h02
        exact (mul_eq_zero.mp h02).resolve_left hAx
      have hB_zero : B.1 = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hB0, hy0, hz0, hw0, hB11, hB22, hB10, hB20, hB21]
      apply Subtype.ext
      simp [hB_zero]

/-- Over any domain `R`, the subring `D_3(R)` (`Matrix.constDiagUpperTriangularSubring 3 R`) is
not reversible. -/
theorem Matrix.not_isReversible_constDiagUpperTriangularSubring_three
    {R : Type*} [Ring R] [IsDomain R] :
    ¬ _root_.Ring.IsReversible (constDiagUpperTriangularSubring 3 R) := by
  intro hrev
  let A : constDiagUpperTriangularSubring 3 R :=
    ⟨Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : R),
      single_mem_constDiagUpperTriangularSubring (by decide : (1 : Fin 3) < 2) 1⟩
  let B : constDiagUpperTriangularSubring 3 R :=
    ⟨Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : R),
      single_mem_constDiagUpperTriangularSubring (by decide : (0 : Fin 3) < 1) 1⟩
  have hAB : A * B = 0 := Subtype.ext <| by
    change Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : R) *
      Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : R) = 0
    rw [Matrix.single_mul_single_of_ne (h := by decide)]
  have hBA := congrFun (congrFun (congrArg Subtype.val (hrev.mul_zero_comm hAB)) 0) 2
  have hval : (B * A).1 0 2 = 1 := by
    change (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : R) *
      Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : R)) 0 2 = 1
    rw [Matrix.single_mul_single_same]
    simp
  rw [hval] at hBA
  exact one_ne_zero hBA

/-- Strict separation between semicommutative and reversible rings on `D_3(ℤ)`. -/
theorem Matrix.isSemicommutative_and_not_isReversible_constDiag_three_int :
    _root_.Ring.IsSemicommutative (constDiagUpperTriangularSubring 3 ℤ) ∧
      ¬ _root_.Ring.IsReversible (constDiagUpperTriangularSubring 3 ℤ) :=
  ⟨PaperLib.Matrix.isSemicommutative_constDiagUpperTriangularSubring_three_of_isDomain,
    PaperLib.Matrix.not_isReversible_constDiagUpperTriangularSubring_three⟩

end SeparationConstDiagThree

/-! ### Reversible Non-Symmetric Quaternions over `ZMod 4` -/

section ZModFour

private def intQuatProj : Quaternion ℤ →+* QuaternionAlgebra (ZMod 4) (-1) 0 (-1) where
  toFun X := ⟨(X.re : ZMod 4), (X.imI : ZMod 4), (X.imJ : ZMod 4), (X.imK : ZMod 4)⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' X Y := by ext <;> simp
  map_mul' X Y := by
    ext <;> simp <;> ring

private theorem intQuatProj_coe (z : ℤ) :
    intQuatProj (Quaternion.coe z) =
      ((z : ZMod 4) : QuaternionAlgebra (ZMod 4) (-1) 0 (-1)) := by
  ext <;> simp [intQuatProj, Quaternion.coe, QuaternionAlgebra.coe]

private theorem intQuatProj_surjective :
    Function.Surjective intQuatProj := fun q ↦
  ⟨⟨(q.re.val : ℤ), (q.imI.val : ℤ), (q.imJ.val : ℤ), (q.imK.val : ℤ)⟩, by
    ext <;> simp [intQuatProj]⟩

private theorem intQuatProj_eq_zero_iff {X : Quaternion ℤ} :
    intQuatProj X = 0 ↔ 4 ∣ X.re ∧ 4 ∣ X.imI ∧ 4 ∣ X.imJ ∧ 4 ∣ X.imK := by
  rw [QuaternionAlgebra.ext_iff]
  change (X.re : ZMod 4) = 0 ∧ (X.imI : ZMod 4) = 0 ∧
      (X.imJ : ZMod 4) = 0 ∧ (X.imK : ZMod 4) = 0 ↔ _
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]

private theorem intQuat_commutator_even (U V : Quaternion ℤ) :
    2 ∣ (U * V - V * U).re ∧ 2 ∣ (U * V - V * U).imI ∧
      2 ∣ (U * V - V * U).imJ ∧ 2 ∣ (U * V - V * U).imK := by
  refine ⟨⟨0, ?_⟩, ⟨U.imJ * V.imK - U.imK * V.imJ, ?_⟩,
    ⟨U.imK * V.imI - U.imI * V.imK, ?_⟩, ⟨U.imI * V.imJ - U.imJ * V.imI, ?_⟩⟩
  all_goals simp; ring

private theorem intQuat_commutator_dvd_four_of_all_odd {U V : Quaternion ℤ}
    (hU : U.re % 2 = 1 ∧ U.imI % 2 = 1 ∧ U.imJ % 2 = 1 ∧ U.imK % 2 = 1)
    (hV : V.re % 2 = 1 ∧ V.imI % 2 = 1 ∧ V.imJ % 2 = 1 ∧ V.imK % 2 = 1) :
    4 ∣ (U * V - V * U).re ∧ 4 ∣ (U * V - V * U).imI ∧
      4 ∣ (U * V - V * U).imJ ∧ 4 ∣ (U * V - V * U).imK := by
  have h1 : (U * V - V * U).re = 0 := by simp; ring
  have h2 : (U * V - V * U).imI = 2 * (U.imJ * V.imK - U.imK * V.imJ) := by simp; ring
  have h3 : (U * V - V * U).imJ = 2 * (U.imK * V.imI - U.imI * V.imK) := by simp; ring
  have h4 : (U * V - V * U).imK = 2 * (U.imI * V.imJ - U.imJ * V.imI) := by simp; ring
  have hpar : ∀ a b c d : ℤ, a % 2 = 1 → b % 2 = 1 → c % 2 = 1 → d % 2 = 1 →
      2 ∣ (a * b - c * d) := fun a b c d ha hb hc hd ↦ by
    obtain ⟨p, rfl⟩ : ∃ p : ℤ, a = 2 * p + 1 := ⟨a / 2, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℤ, b = 2 * q + 1 := ⟨b / 2, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r : ℤ, c = 2 * r + 1 := ⟨c / 2, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s : ℤ, d = 2 * s + 1 := ⟨d / 2, by omega⟩
    exact ⟨2 * p * q + p + q - 2 * r * s - r - s, by ring⟩
  refine ⟨by rw [h1]; exact dvd_zero 4, ?_, ?_, ?_⟩
  · rw [h2]; exact mul_dvd_mul_left 2 (hpar _ _ _ _ hU.2.2.1 hV.2.2.2 hU.2.2.2 hV.2.2.1)
  · rw [h3]; exact mul_dvd_mul_left 2 (hpar _ _ _ _ hU.2.2.2 hV.2.1 hU.2.1 hV.2.2.2)
  · rw [h4]; exact mul_dvd_mul_left 2 (hpar _ _ _ _ hU.2.1 hV.2.2.1 hU.2.2.1 hV.2.1)

private theorem int_sq_emod_four (t : ℤ) : t ^ 2 % 4 = t % 2 := by
  have h : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases h with h0 | h1
  · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h0
    have hsq : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · have hsq : t ^ 2 = 4 * ((t / 2) ^ 2 + t / 2) + 1 := by
      have ht : t = 2 * (t / 2) + 1 := by omega
      nlinarith
    omega

private theorem int_sq_emod_eight_of_odd {t : ℤ} (ht : t % 2 = 1) : t ^ 2 % 8 = 1 := by
  have h : t % 4 = 1 ∨ t % 4 = 3 := by omega
  rcases h with h1 | h3
  · have hsq : t ^ 2 = 8 * (2 * (t / 4) ^ 2 + t / 4) + 1 := by
      have ht1 : t = 4 * (t / 4) + 1 := by omega
      nlinarith
    omega
  · have hsq : t ^ 2 = 8 * (2 * (t / 4) ^ 2 + 3 * (t / 4) + 1) + 1 := by
      have ht3 : t = 4 * (t / 4) + 3 := by omega
      nlinarith
    omega

private theorem intQuat_norm_mod_cases (U : Quaternion ℤ) (heven : U.normSq % 2 = 0)
    (hne : ¬ (2 ∣ U.re ∧ 2 ∣ U.imI ∧ 2 ∣ U.imJ ∧ 2 ∣ U.imK)) :
    U.normSq % 4 = 2 ∨
      (U.normSq % 8 = 4 ∧ U.re % 2 = 1 ∧ U.imI % 2 = 1 ∧ U.imJ % 2 = 1 ∧ U.imK % 2 = 1) := by
  have hnorm : U.normSq = U.re ^ 2 + U.imI ^ 2 + U.imJ ^ 2 + U.imK ^ 2 :=
    Quaternion.normSq_def' U
  have h1 := int_sq_emod_four U.re
  have h2 := int_sq_emod_four U.imI
  have h3 := int_sq_emod_four U.imJ
  have h4 := int_sq_emod_four U.imK
  have hmod4 : U.normSq % 4 = (U.re % 2 + U.imI % 2 + U.imJ % 2 + U.imK % 2) % 4 := by
    omega
  have hr : U.re % 2 = 0 ∨ U.re % 2 = 1 := by omega
  have hi : U.imI % 2 = 0 ∨ U.imI % 2 = 1 := by omega
  have hj : U.imJ % 2 = 0 ∨ U.imJ % 2 = 1 := by omega
  have hk : U.imK % 2 = 0 ∨ U.imK % 2 = 1 := by omega
  rcases hr with hr | hr <;> rcases hi with hi | hi <;> rcases hj with hj | hj <;>
      rcases hk with hk | hk
  · exfalso; apply hne; refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Int.dvd_of_emod_eq_zero ‹_›
  all_goals
    try exact absurd (by omega : U.normSq % 2 = 1) (by omega)
    try (left; omega)
  right
  have h8r := int_sq_emod_eight_of_odd hr
  have h8i := int_sq_emod_eight_of_odd hi
  have h8j := int_sq_emod_eight_of_odd hj
  have h8k := int_sq_emod_eight_of_odd hk
  exact ⟨by omega, hr, hi, hj, hk⟩

private theorem zmod_four_dvd_of_dvd_two_mul {U V : Quaternion ℤ} (hUV : intQuatProj (U * V) = 0)
    (hdiv : 2 ∣ U.re ∧ 2 ∣ U.imI ∧ 2 ∣ U.imJ ∧ 2 ∣ U.imK) : intQuatProj (V * U) = 0 := by
  rcases hdiv with ⟨⟨u0, hu0⟩, ⟨u1, hu1⟩, ⟨u2, hu2⟩, ⟨u3, hu3⟩⟩
  let U' : Quaternion ℤ := ⟨u0, u1, u2, u3⟩
  have hU : U = (2 : ℤ) • U' := by
    apply Quaternion.ext <;> simp [U', hu0, hu1, hu2, hu3]
  have h4 := (intQuatProj_eq_zero_iff).mp hUV
  rw [hU, smul_mul_assoc] at h4
  have h2 : 2 ∣ (U' * V).re ∧ 2 ∣ (U' * V).imI ∧ 2 ∣ (U' * V).imJ ∧ 2 ∣ (U' * V).imK := by
    simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul, smul_eq_mul] at h4
    omega
  have hcomm := intQuat_commutator_even U' V
  have h2VU : 2 ∣ (V * U').re ∧ 2 ∣ (V * U').imI ∧ 2 ∣ (V * U').imJ ∧ 2 ∣ (V * U').imK := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hcomm.1; simp only [Quaternion.re_sub] at this; omega
    · have := hcomm.2.1; simp only [Quaternion.imI_sub] at this; omega
    · have := hcomm.2.2.1; simp only [Quaternion.imJ_sub] at this; omega
    · have := hcomm.2.2.2; simp only [Quaternion.imK_sub] at this; omega
  rw [intQuatProj_eq_zero_iff, hU, mul_smul_comm]
  simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul, smul_eq_mul]
  exact ⟨mul_dvd_mul_left 2 h2VU.1, mul_dvd_mul_left 2 h2VU.2.1,
    mul_dvd_mul_left 2 h2VU.2.2.1, mul_dvd_mul_left 2 h2VU.2.2.2⟩

private theorem zmod_four_dvd_of_dvd_two_mul_right {U V : Quaternion ℤ}
    (hUV : intQuatProj (U * V) = 0)
    (hdiv : 2 ∣ V.re ∧ 2 ∣ V.imI ∧ 2 ∣ V.imJ ∧ 2 ∣ V.imK) : intQuatProj (V * U) = 0 := by
  rcases hdiv with ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩⟩
  let V' : Quaternion ℤ := ⟨v0, v1, v2, v3⟩
  have hV : V = (2 : ℤ) • V' := by
    apply Quaternion.ext <;> simp [V', hv0, hv1, hv2, hv3]
  have h4 := (intQuatProj_eq_zero_iff).mp hUV
  rw [hV, mul_smul_comm] at h4
  have h2 : 2 ∣ (U * V').re ∧ 2 ∣ (U * V').imI ∧ 2 ∣ (U * V').imJ ∧ 2 ∣ (U * V').imK := by
    simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul, smul_eq_mul] at h4
    omega
  have hcomm := intQuat_commutator_even U V'
  have h2VU : 2 ∣ (V' * U).re ∧ 2 ∣ (V' * U).imI ∧ 2 ∣ (V' * U).imJ ∧ 2 ∣ (V' * U).imK := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hcomm.1; simp only [Quaternion.re_sub] at this; omega
    · have := hcomm.2.1; simp only [Quaternion.imI_sub] at this; omega
    · have := hcomm.2.2.1; simp only [Quaternion.imJ_sub] at this; omega
    · have := hcomm.2.2.2; simp only [Quaternion.imK_sub] at this; omega
  rw [intQuatProj_eq_zero_iff, hV, smul_mul_assoc]
  simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul, smul_eq_mul]
  exact ⟨mul_dvd_mul_left 2 h2VU.1, mul_dvd_mul_left 2 h2VU.2.1,
    mul_dvd_mul_left 2 h2VU.2.2.1, mul_dvd_mul_left 2 h2VU.2.2.2⟩

private theorem intQuatProj_isUnit_of_normSq_odd {U : Quaternion ℤ} (hodd : U.normSq % 2 = 1) :
    IsUnit (intQuatProj U) := by
  have hsq : (U.normSq : ZMod 4) ^ 2 = 1 := by
    have hmod : U.normSq ^ 2 % 4 = 1 := by
      have := int_sq_emod_eight_of_odd hodd
      omega
    rw [← Int.cast_pow, ← Int.cast_one (R := ZMod 4), ZMod.intCast_eq_intCast_iff, Int.ModEq]
    simpa using hmod
  refine ⟨⟨intQuatProj U,
    QuaternionAlgebra.coe (U.normSq : ZMod 4) * intQuatProj (star U), ?_, ?_⟩, rfl⟩
  · rw [QuaternionAlgebra.coe_commutes, ← mul_assoc, ← map_mul, Quaternion.self_mul_star,
      intQuatProj_coe]
    change (U.normSq : QuaternionAlgebra (ZMod 4) (-1) 0 (-1)) *
        (U.normSq : QuaternionAlgebra (ZMod 4) (-1) 0 (-1)) = 1
    rw [← sq, ← QuaternionAlgebra.coe_intCast, ← QuaternionAlgebra.coe_pow,
      ← Int.cast_pow, show ((U.normSq ^ 2 : ℤ) : ZMod 4) = 1 from by exact_mod_cast hsq,
      QuaternionAlgebra.coe_one]
  · rw [mul_assoc, ← map_mul, Quaternion.star_mul_self, intQuatProj_coe]
    change (U.normSq : QuaternionAlgebra (ZMod 4) (-1) 0 (-1)) *
        (U.normSq : QuaternionAlgebra (ZMod 4) (-1) 0 (-1)) = 1
    rw [← sq, ← QuaternionAlgebra.coe_intCast, ← QuaternionAlgebra.coe_pow,
      ← Int.cast_pow, show ((U.normSq ^ 2 : ℤ) : ZMod 4) = 1 from by exact_mod_cast hsq,
      QuaternionAlgebra.coe_one]

/-- `QuaternionAlgebra (ZMod 4) (-1) 0 (-1)` is reversible. -/
theorem QuaternionAlgebra.isReversible_zmod_four :
    _root_.Ring.IsReversible (QuaternionAlgebra (ZMod 4) (-1) 0 (-1)) :=
  ⟨fun {u v} huv ↦ by
    obtain ⟨U, rfl⟩ := intQuatProj_surjective u
    obtain ⟨V, rfl⟩ := intQuatProj_surjective v
    rw [← map_mul] at huv ⊢
    by_cases hUodd : U.normSq % 2 = 1
    · have hv0 : intQuatProj V = 0 :=
        (intQuatProj_isUnit_of_normSq_odd hUodd).mul_right_eq_zero.mp (by rw [← map_mul, huv])
      rw [map_mul, hv0, zero_mul]
    · by_cases hVodd : V.normSq % 2 = 1
      · have hu0 : intQuatProj U = 0 :=
          (intQuatProj_isUnit_of_normSq_odd hVodd).mul_left_eq_zero.mp (by rw [← map_mul, huv])
        rw [map_mul, hu0, mul_zero]
      · by_cases hU2 : 2 ∣ U.re ∧ 2 ∣ U.imI ∧ 2 ∣ U.imJ ∧ 2 ∣ U.imK
        · exact zmod_four_dvd_of_dvd_two_mul huv hU2
        · by_cases hV2 : 2 ∣ V.re ∧ 2 ∣ V.imI ∧ 2 ∣ V.imJ ∧ 2 ∣ V.imK
          · exact zmod_four_dvd_of_dvd_two_mul_right huv hV2
          · have hUev : U.normSq % 2 = 0 := by omega
            have hVev : V.normSq % 2 = 0 := by omega
            have h4 := (intQuatProj_eq_zero_iff).mp huv
            obtain ⟨z0, hz0⟩ := h4.1
            obtain ⟨z1, hz1⟩ := h4.2.1
            obtain ⟨z2, hz2⟩ := h4.2.2.1
            obtain ⟨z3, hz3⟩ := h4.2.2.2
            let Z : Quaternion ℤ := ⟨z0, z1, z2, z3⟩
            have hUV4 : U * V = (4 : ℤ) • Z := by
              apply Quaternion.ext
              · exact hz0
              · exact hz1
              · exact hz2
              · exact hz3
            have h16 : 16 ∣ U.normSq * V.normSq := by
              rw [← Quaternion.normSq.map_mul, hUV4, Quaternion.normSq_smul]
              exact ⟨Z.normSq, by ring⟩
            rcases h16 with ⟨q, hq⟩
            rcases intQuat_norm_mod_cases U hUev hU2 with hU4 | hU8 <;>
              rcases intQuat_norm_mod_cases V hVev hV2 with hV4 | hV8
            · exfalso
              obtain ⟨a, ha⟩ : ∃ a : ℤ, U.normSq = 4 * a + 2 := ⟨U.normSq / 4, by omega⟩
              obtain ⟨b, hb⟩ : ∃ b : ℤ, V.normSq = 4 * b + 2 := ⟨V.normSq / 4, by omega⟩
              rw [ha, hb] at hq
              have hlin : 16 * (a * b) + 8 * a + 8 * b + 4 = 16 * q := by linarith
              omega
            · exfalso
              obtain ⟨a, ha⟩ : ∃ a : ℤ, U.normSq = 4 * a + 2 := ⟨U.normSq / 4, by omega⟩
              obtain ⟨b, hb⟩ : ∃ b : ℤ, V.normSq = 8 * b + 4 := ⟨V.normSq / 8, by omega⟩
              rw [ha, hb] at hq
              have hlin : 32 * (a * b) + 16 * a + 16 * b + 8 = 16 * q := by linarith
              omega
            · exfalso
              obtain ⟨a, ha⟩ : ∃ a : ℤ, U.normSq = 8 * a + 4 := ⟨U.normSq / 8, by omega⟩
              obtain ⟨b, hb⟩ : ∃ b : ℤ, V.normSq = 4 * b + 2 := ⟨V.normSq / 4, by omega⟩
              rw [ha, hb] at hq
              have hlin : 32 * (a * b) + 16 * a + 16 * b + 8 = 16 * q := by linarith
              omega
            · have hcomm := intQuat_commutator_dvd_four_of_all_odd hU8.2 hV8.2
              rw [intQuatProj_eq_zero_iff]
              refine ⟨?_, ?_, ?_, ?_⟩
              · have := hcomm.1; simp only [Quaternion.re_sub] at this; omega
              · have := hcomm.2.1; simp only [Quaternion.imI_sub] at this; omega
              · have := hcomm.2.2.1; simp only [Quaternion.imJ_sub] at this; omega
              · have := hcomm.2.2.2; simp only [Quaternion.imK_sub] at this; omega⟩

/-- `QuaternionAlgebra (ZMod 4) (-1) 0 (-1)` is not symmetric, witnessed by
`a = ⟨1, 1, 0, 0⟩`, `b = ⟨1, 0, 1, 0⟩`, and `c = ⟨1, -1, -1, -1⟩`. -/
theorem QuaternionAlgebra.not_isSymmetric_zmod_four :
    ¬ _root_.Ring.IsSymmetric (QuaternionAlgebra (ZMod 4) (-1) 0 (-1)) := by
  intro hsymm
  let a : QuaternionAlgebra (ZMod 4) (-1) 0 (-1) := ⟨1, 1, 0, 0⟩
  let b : QuaternionAlgebra (ZMod 4) (-1) 0 (-1) := ⟨1, 0, 1, 0⟩
  let c : QuaternionAlgebra (ZMod 4) (-1) 0 (-1) := ⟨1, -1, -1, -1⟩
  have habc : a * b * c = 0 := by
    ext <;> decide
  have hacb := congrArg QuaternionAlgebra.re (hsymm.mul_zero_symm habc)
  have hre : (a * c * b).re = 2 := by decide
  rw [hre] at hacb
  exact (by decide : (2 : ZMod 4) ≠ (0 : QuaternionAlgebra (ZMod 4) (-1) 0 (-1)).re) hacb

/-- Strict separation between reversible and symmetric rings on
`QuaternionAlgebra (ZMod 4) (-1) 0 (-1)`. -/
theorem QuaternionAlgebra.isReversible_and_not_isSymmetric_zmod_four :
    _root_.Ring.IsReversible (QuaternionAlgebra (ZMod 4) (-1) 0 (-1)) ∧
      ¬ _root_.Ring.IsSymmetric (QuaternionAlgebra (ZMod 4) (-1) 0 (-1)) :=
  ⟨PaperLib.QuaternionAlgebra.isReversible_zmod_four,
    PaperLib.QuaternionAlgebra.not_isSymmetric_zmod_four⟩

end ZModFour

end PaperLib

end
