module

public import PaperLib.Algebra.Quandle.QuandleRing.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace

/-!
# Peirce Spectrum and Trace of Right Multiplication on Quandle Rings

This module develops the right Peirce spectrum `PaperLib.NonAssocAlg.peirceSpectrum` and algebra
Peirce spectrum `PaperLib.NonAssocAlg.algPeirceSpectrum` for arbitrary non-unital non-associative
rings over a commutative ring, establishes the associative `{0, 1}` bound and isomorphism invariance
under `NonUnitalAlgEquiv`, and computes the trace of right multiplication endomorphisms and the
Peirce spectrum for trivial and Latin quandle rings.

## Main definitions

- `PaperLib.NonAssocAlg.peirceSpectrum`, `PaperLib.NonAssocAlg.algPeirceSpectrum`: right Peirce
  spectrum and algebra Peirce spectrum for non-unital non-associative algebras.
- `PaperLib.QuandleRing.rightMulEnd`: right multiplication endomorphism `v ↦ v * u` on
  `PaperLib.QuandleRing k X`.

## Main results

- `PaperLib.NonAssocAlg.mem_peirceSpectrum_iff`,
  `PaperLib.NonAssocAlg.mem_peirceSpectrum_iff_exists`,
  `PaperLib.NonAssocAlg.mem_algPeirceSpectrum_iff`,
  `PaperLib.NonAssocAlg.one_mem_peirceSpectrum_of_isIdempotentElem`,
  `PaperLib.NonAssocAlg.peirceSpectrum_subset_zero_one_of_assoc`,
  `PaperLib.NonAssocAlg.algPeirceSpectrum_subset_zero_one_of_assoc`,
  `PaperLib.NonAssocAlg.peirceSpectrum_map`, `PaperLib.NonAssocAlg.algPeirceSpectrum_congr`:
  general Peirce spectrum API, associative `{0, 1}` bound, and invariance under non-unital algebra
  equivalences.
- `PaperLib.QuandleRing.rightMulEnd_eq_sum`,
  `PaperLib.QuandleRing.trace_rightMulEnd_of_eq_card_filter`,
  `PaperLib.QuandleRing.trace_rightMulEnd_of`, `PaperLib.QuandleRing.trace_rightMulEnd`,
  `PaperLib.QuandleRing.trace_rightMulEnd_eq_sum_card_filter`: fixed-point trace formulas over
  finite shelves.
- `PaperLib.QuandleRing.fixSet_eq_singleton_of_isLatin`,
  `PaperLib.QuandleRing.ncard_fixSet_eq_one_of_isLatin`,
  `PaperLib.QuandleRing.trace_rightMulEnd_of_isLatin`,
  `PaperLib.QuandleRing.trace_rightMulEnd_eq_zero_or_one_of_isLatin_of_isIdempotentElem`: trace
  equals augmentation for finite Latin quandles, yielding the `{0, 1}` trace dichotomy for
  idempotents over integral domains.
- `PaperLib.QuandleRing.augmentation_eq_one_of_isTrivial_of_isIdempotentElem`,
  `PaperLib.QuandleRing.rightMulEnd_eq_one_of_isTrivial_of_isIdempotentElem`,
  `PaperLib.QuandleRing.peirceSpectrum_eq_singleton_one_of_isTrivial`,
  `PaperLib.QuandleRing.algPeirceSpectrum_eq_singleton_one_of_isTrivial`: Peirce spectrum `{1}` for
  quandle rings of nonempty trivial shelves over integral domains.

## References

- M. Elhamdadi and S. Nelson, *Quandles*, American Mathematical Society, Providence, RI, 2015,
  DOI `10.1090/stml/074`.
- N. Jacobson, *Structure of Rings*, American Mathematical Society, Providence, RI, 1956,
  DOI `10.1090/coll/037`.
- T. Y. Lam, *Lectures on Modules and Rings*, Springer, New York, 1999,
  DOI `10.1007/978-1-4612-0525-8`.
- I. B. S. Passi, *Group Rings and Their Augmentation Ideals*, Springer-Verlag, Berlin, 1979,
  DOI `10.1007/bfb0067186`.
-/

public section

open scoped Quandles NonUnitalAlgEquiv

/-! ### General Peirce Spectrum for Non-Associative Algebras -/

namespace PaperLib.NonAssocAlg

section General
variable (k : Type*) {A : Type*} [CommRing k] [NonUnitalNonAssocRing A] [Module k A]
  [IsScalarTower k A A]

/-- The right Peirce spectrum of an element `u` in a non-associative `k`-algebra `A`: the set of
eigenvalues of the right multiplication endomorphism `LinearMap.mulRight k u`. -/
def peirceSpectrum (u : A) : Set k :=
  {μ : k | Module.End.HasEigenvalue (LinearMap.mulRight k u) μ}

/-- Definitional unfolding of `PaperLib.NonAssocAlg.peirceSpectrum`. -/
theorem peirceSpectrum_def (u : A) :
    peirceSpectrum k u = {μ : k | Module.End.HasEigenvalue (LinearMap.mulRight k u) μ} := by rfl

/-- Membership in `PaperLib.NonAssocAlg.peirceSpectrum k u` is equivalent to `HasEigenvalue`. -/
@[simp, grind =] theorem mem_peirceSpectrum_iff {u : A} {μ : k} :
    μ ∈ peirceSpectrum k u ↔ Module.End.HasEigenvalue (LinearMap.mulRight k u) μ := by rfl

/-- Characterization of `μ ∈ PaperLib.NonAssocAlg.peirceSpectrum k u` via a nonzero right
eigenvector `v * u = μ • v`. -/
theorem mem_peirceSpectrum_iff_exists {u : A} {μ : k} :
    μ ∈ peirceSpectrum k u ↔ ∃ v : A, v ≠ 0 ∧ v * u = μ • v := by
  rw [mem_peirceSpectrum_iff]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa only [LinearMap.mulRight_apply] using hv.apply_eq_smul⟩
  · rintro ⟨v, hv0, hvu⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa only [LinearMap.mulRight_apply] using hvu), hv0⟩

variable (A) in
/-- The Peirce spectrum of a non-associative `k`-algebra `A`: the union of the right Peirce spectra
of all nonzero idempotents of `A`. -/
def algPeirceSpectrum : Set k :=
  ⋃ (u : A) (_ : u ≠ 0 ∧ IsIdempotentElem u), peirceSpectrum k u

variable (A) in
/-- Definitional unfolding of `PaperLib.NonAssocAlg.algPeirceSpectrum`. -/
theorem algPeirceSpectrum_def :
    algPeirceSpectrum k A = ⋃ (u : A) (_ : u ≠ 0 ∧ IsIdempotentElem u), peirceSpectrum k u := by
  rfl

/-- Membership in `PaperLib.NonAssocAlg.algPeirceSpectrum k A` means belonging to the right Peirce
spectrum of some nonzero idempotent of `A`. -/
@[grind =] theorem mem_algPeirceSpectrum_iff {μ : k} :
    μ ∈ algPeirceSpectrum k A ↔ ∃ u : A, u ≠ 0 ∧ IsIdempotentElem u ∧ μ ∈ peirceSpectrum k u := by
  simp only [algPeirceSpectrum_def, Set.mem_iUnion, exists_prop, and_assoc]

/-- The right Peirce spectrum of any nonzero idempotent is contained in `algPeirceSpectrum k A`. -/
theorem peirceSpectrum_subset_algPeirceSpectrum {u : A} (hu0 : u ≠ 0) (hu : IsIdempotentElem u) :
    peirceSpectrum k u ⊆ algPeirceSpectrum k A :=
  fun _ hμ ↦ (mem_algPeirceSpectrum_iff k).mpr ⟨u, hu0, hu, hμ⟩

/-- `1` belongs to the right Peirce spectrum of every nonzero idempotent `u`. -/
theorem one_mem_peirceSpectrum_of_isIdempotentElem {u : A} (hu0 : u ≠ 0)
    (hu : IsIdempotentElem u) : (1 : k) ∈ peirceSpectrum k u :=
  (mem_peirceSpectrum_iff_exists k).mpr ⟨u, hu0, by rw [hu.eq, one_smul]⟩

/-- If `A` contains a nonzero idempotent, then `1 ∈ algPeirceSpectrum k A`. -/
theorem one_mem_algPeirceSpectrum_of_exists_idempotent
    (h : ∃ u : A, u ≠ 0 ∧ IsIdempotentElem u) :
    (1 : k) ∈ algPeirceSpectrum k A := by
  obtain ⟨u, hu0, hu⟩ := h
  exact peirceSpectrum_subset_algPeirceSpectrum k hu0 hu
    (one_mem_peirceSpectrum_of_isIdempotentElem k hu0 hu)

end General

section Associative
variable {k A : Type*} [CommRing k] [IsDomain k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [Module.IsTorsionFree k A]

/-- In an associative torsion-free algebra over an integral domain `k`, the right Peirce spectrum
of any idempotent is contained in `{0, 1}`. -/
theorem peirceSpectrum_subset_zero_one_of_assoc {u : A} (hu : IsIdempotentElem u) :
    peirceSpectrum k u ⊆ ({0, 1} : Set k) := by
  intro μ hμ
  obtain ⟨v, hv0, hvu⟩ := (mem_peirceSpectrum_iff_exists k).mp hμ
  have hsq : (μ * μ) • v = μ • v := by
    calc
      (μ * μ) • v = μ • (μ • v) := mul_smul μ μ v
      _ = μ • (v * u) := by rw [hvu]
      _ = (μ • v) * u := (smul_mul_assoc μ v u).symm
      _ = (v * u) * u := by rw [hvu]
      _ = v * (u * u) := mul_assoc v u u
      _ = v * u := by rw [hu.eq]
      _ = μ • v := hvu
  have hzero : (μ * μ - μ) • v = 0 := by
    rw [sub_smul, hsq, sub_self]
  have hpoly : μ * μ - μ = 0 := (smul_eq_zero.mp hzero).resolve_right hv0
  have hfac : μ * (μ - 1) = 0 := by
    rw [mul_sub, mul_one, hpoly]
  rcases mul_eq_zero.mp hfac with rfl | h1
  · exact Set.mem_insert 0 {1}
  · exact Set.mem_insert_of_mem 0 (Set.mem_singleton_iff.mpr (sub_eq_zero.mp h1))

/-- In an associative torsion-free algebra over an integral domain `k`, the algebra Peirce spectrum
is contained in `{0, 1}`. -/
theorem algPeirceSpectrum_subset_zero_one_of_assoc :
    algPeirceSpectrum k A ⊆ ({0, 1} : Set k) := by
  intro μ hμ
  obtain ⟨_, _, hu, hμu⟩ := (mem_algPeirceSpectrum_iff k).mp hμ
  exact peirceSpectrum_subset_zero_one_of_assoc hu hμu

end Associative

section Invariance
variable {k A B : Type*} [CommRing k] [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
  [Module k A] [Module k B] [IsScalarTower k A A] [IsScalarTower k B B]

/-- Right Peirce spectra are invariant under non-unital algebra equivalences. -/
theorem peirceSpectrum_map (e : A ≃ₙₐ[k] B) (u : A) :
    peirceSpectrum k (e u) = peirceSpectrum k u := by
  ext μ
  rw [mem_peirceSpectrum_iff_exists, mem_peirceSpectrum_iff_exists]
  constructor
  · rintro ⟨w, hw0, hwu⟩
    refine ⟨e.symm w, fun h ↦ hw0 ?_, ?_⟩
    · have := congrArg e h
      rwa [NonUnitalAlgEquiv.apply_symm_apply, map_zero] at this
    · apply EquivLike.injective e
      rw [map_mul, map_smul, NonUnitalAlgEquiv.apply_symm_apply, hwu]
  · rintro ⟨v, hv0, hvu⟩
    refine ⟨e v, fun h ↦ hv0 (EquivLike.injective e (h.trans (map_zero e).symm)), ?_⟩
    rw [← map_mul, hvu, map_smul]

/-- The algebra Peirce spectrum is an isomorphism invariant of non-associative `k`-algebras. -/
theorem algPeirceSpectrum_congr (e : A ≃ₙₐ[k] B) :
    algPeirceSpectrum k A = algPeirceSpectrum k B := by
  ext μ
  rw [mem_algPeirceSpectrum_iff, mem_algPeirceSpectrum_iff]
  constructor
  · rintro ⟨u, hu0, hu, hμ⟩
    refine ⟨e u, fun h ↦ hu0 (EquivLike.injective e (h.trans (map_zero e).symm)), ?_, ?_⟩
    · exact (map_mul e u u).symm.trans (congrArg e hu.eq)
    · rwa [peirceSpectrum_map]
  · rintro ⟨w, hw0, hw, hμ⟩
    refine ⟨e.symm w, fun h ↦ hw0 ?_, ?_, ?_⟩
    · have := congrArg e h
      rwa [NonUnitalAlgEquiv.apply_symm_apply, map_zero] at this
    · exact (map_mul e.symm w w).symm.trans (congrArg e.symm hw.eq)
    · rw [← peirceSpectrum_map e, NonUnitalAlgEquiv.apply_symm_apply]
      exact hμ

end Invariance

end PaperLib.NonAssocAlg

/-! ### Trace of Right Multiplication and Peirce Spectrum on Quandle Rings -/

namespace PaperLib.QuandleRing

section RightMulEnd
variable (k : Type*) {X : Type*} [CommRing k] [Shelf X]

/-- Right multiplication endomorphism `v ↦ v * u` on `PaperLib.QuandleRing k X`. -/
noncomputable def rightMulEnd (u : QuandleRing k X) : Module.End k (QuandleRing k X) :=
  LinearMap.mulRight k u

/-- Definitional unfolding of `PaperLib.QuandleRing.rightMulEnd`. -/
theorem rightMulEnd_def (u : QuandleRing k X) :
    rightMulEnd k u = LinearMap.mulRight k u := by rfl

/-- Evaluation of `PaperLib.QuandleRing.rightMulEnd k u` on `v`. -/
@[simp, grind =] theorem rightMulEnd_apply (u v : QuandleRing k X) :
    rightMulEnd k u v = v * u := by rfl

/-- `PaperLib.QuandleRing.rightMulEnd k 0 = 0`. -/
@[simp] theorem rightMulEnd_zero : rightMulEnd k (0 : QuandleRing k X) = 0 := by
  ext v x; simp

/-- Additivity of `PaperLib.QuandleRing.rightMulEnd k` in the multiplying element. -/
@[simp] theorem rightMulEnd_add (u v : QuandleRing k X) :
    rightMulEnd k (u + v) = rightMulEnd k u + rightMulEnd k v := by
  ext w; simp [mul_add]

/-- Homogeneity of `PaperLib.QuandleRing.rightMulEnd k` in the multiplying element. -/
@[simp] theorem rightMulEnd_smul (r : k) (u : QuandleRing k X) :
    rightMulEnd k (r • u) = r • rightMulEnd k u := by
  ext w; simp [mul_smul_comm]

/-- `PaperLib.QuandleRing.rightMulEnd k` distributes over finite sums. -/
theorem rightMulEnd_sum {ι : Type*} (s : Finset ι) (f : ι → QuandleRing k X) :
    rightMulEnd k (∑ i ∈ s, f i) = ∑ i ∈ s, rightMulEnd k (f i) := by
  apply LinearMap.ext
  intro w
  simp only [rightMulEnd_apply, Finset.mul_sum, LinearMap.coe_sum, Finset.sum_apply]

/-- Over a finite shelf, `rightMulEnd k u` decomposes as a linear combination of the basis right
multiplications `rightMulEnd k (of k x)`. -/
theorem rightMulEnd_eq_sum [Fintype X] (u : QuandleRing k X) :
    rightMulEnd k u = ∑ x : X, coeff u x • rightMulEnd k (of k x) := by
  conv_lhs => rw [← sum_univ_smul_of u]
  rw [rightMulEnd_sum]
  exact Finset.sum_congr rfl fun x _ ↦ rightMulEnd_smul k (coeff u x) (of k x)

/-- Trace of `rightMulEnd k (of k x)` on a finite shelf equals the number of fixed points
`y : X` satisfying `x ◃ y = y`, cast into `k`. -/
theorem trace_rightMulEnd_of_eq_card_filter [Fintype X] [DecidableEq X] (x : X) :
    LinearMap.trace k (QuandleRing k X) (rightMulEnd k (of k x)) =
      ((Finset.univ.filter fun y : X ↦ x ◃ y = y).card : k) := by
  rw [LinearMap.trace_eq_matrix_trace k (basis k X), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, basis_apply, rightMulEnd_apply,
    of_mul_of, basis_repr_apply]
  simp only [of_def, coeff_single_apply, Finset.sum_boole]

/-- Trace of `rightMulEnd k (of k x)` on a finite shelf equals the cardinality `Set.ncard` of the
fixed-point set `{y : X | x ◃ y = y}`, cast into `k`. -/
theorem trace_rightMulEnd_of [Finite X] (x : X) :
    LinearMap.trace k (QuandleRing k X) (rightMulEnd k (of k x)) =
      (({y : X | x ◃ y = y} : Set X).ncard : k) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  rw [trace_rightMulEnd_of_eq_card_filter, Set.ncard_eq_toFinset_card']
  congr 2
  ext y
  simp

/-- Trace of `rightMulEnd k u` on a finite shelf ring `PaperLib.QuandleRing k X`:
`trace (rightMulEnd k u) = ∑ x : X, coeff u x * ({y : X | x ◃ y = y}.ncard : k)`. -/
theorem trace_rightMulEnd [Fintype X] (u : QuandleRing k X) :
    LinearMap.trace k (QuandleRing k X) (rightMulEnd k u) =
      ∑ x : X, coeff u x * (({y : X | x ◃ y = y} : Set X).ncard : k) := by
  rw [rightMulEnd_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, smul_eq_mul, trace_rightMulEnd_of]

/-- Decidable `Finset.filter` form of `PaperLib.QuandleRing.trace_rightMulEnd`. -/
theorem trace_rightMulEnd_eq_sum_card_filter [Fintype X] [DecidableEq X] (u : QuandleRing k X) :
    LinearMap.trace k (QuandleRing k X) (rightMulEnd k u) =
      ∑ x : X, coeff u x * ((Finset.univ.filter fun y : X ↦ x ◃ y = y).card : k) := by
  rw [rightMulEnd_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, smul_eq_mul, trace_rightMulEnd_of_eq_card_filter]

end RightMulEnd

section LatinTrace

/-- In a Latin quandle, the fixed-point set `{y : X | x ◃ y = y}` of every element `x` is the
singleton `{x}`. -/
theorem fixSet_eq_singleton_of_isLatin {X : Type*} [Quandle X] (hLat : Shelf.IsLatin X) (x : X) :
    {y : X | x ◃ y = y} = {x} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hxy
    have hyy : y ◃ y = y := Quandle.fix
    exact ((hLat y).injective (hxy.trans hyy.symm)).symm
  · rintro rfl
    exact Quandle.fix

/-- In a Latin quandle, every element `x` has exactly one fixed point under `x ◃ ·`. -/
theorem ncard_fixSet_eq_one_of_isLatin {X : Type*} [Quandle X] (hLat : Shelf.IsLatin X) (x : X) :
    ({y : X | x ◃ y = y} : Set X).ncard = 1 := by
  rw [fixSet_eq_singleton_of_isLatin hLat x, Set.ncard_singleton]

/-- On the quandle ring of a finite Latin quandle, the trace of `rightMulEnd k u` equals the
augmentation `augmentation k X u`. -/
theorem trace_rightMulEnd_of_isLatin (k : Type*) [CommRing k] {X : Type*} [Quandle X] [Finite X]
    (hLat : Shelf.IsLatin X) (u : QuandleRing k X) :
    LinearMap.trace k (QuandleRing k X) (rightMulEnd k u) = augmentation k X u := by
  have : Fintype X := Fintype.ofFinite X
  rw [trace_rightMulEnd, augmentation_eq_sum_univ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ncard_fixSet_eq_one_of_isLatin hLat x, Nat.cast_one, mul_one]

/-- Over an integral domain `k`, the trace of right multiplication by any idempotent in a finite
Latin quandle ring is `0` or `1`. -/
theorem trace_rightMulEnd_eq_zero_or_one_of_isLatin_of_isIdempotentElem
    {k X : Type*} [CommRing k] [IsDomain k] [Quandle X] [Finite X] (hLat : Shelf.IsLatin X)
    {u : QuandleRing k X} (hu : IsIdempotentElem u) :
    LinearMap.trace k (QuandleRing k X) (rightMulEnd k u) = 0 ∨
      LinearMap.trace k (QuandleRing k X) (rightMulEnd k u) = 1 := by
  rw [trace_rightMulEnd_of_isLatin k hLat u]
  exact augmentation_eq_zero_or_one_of_isIdempotentElem hu

end LatinTrace

section TrivialPeirce
variable {k X : Type*} [CommRing k] [IsDomain k] [Shelf X]

/-- Over an integral domain `k`, every nonzero idempotent in the shelf ring of a trivial shelf has
augmentation `1`. -/
theorem augmentation_eq_one_of_isTrivial_of_isIdempotentElem
    (hTriv : Shelf.IsTrivial X) {u : QuandleRing k X} (hu0 : u ≠ 0) (hu : IsIdempotentElem u) :
    augmentation k X u = 1 := by
  rcases augmentation_eq_zero_or_one_of_isIdempotentElem hu with h0 | h1
  · exfalso
    have huu : u = u * u := hu.eq.symm
    rw [mul_eq_augmentation_smul hTriv, h0, zero_smul] at huu
    exact hu0 huu
  · exact h1

/-- Over an integral domain `k`, right multiplication by any nonzero idempotent in the shelf ring
of a trivial shelf is the identity endomorphism. -/
theorem rightMulEnd_eq_one_of_isTrivial_of_isIdempotentElem
    (hTriv : Shelf.IsTrivial X) {u : QuandleRing k X} (hu0 : u ≠ 0) (hu : IsIdempotentElem u) :
    rightMulEnd k u = 1 := by
  apply LinearMap.ext
  intro v
  simp only [rightMulEnd_apply, mul_eq_augmentation_smul hTriv,
    augmentation_eq_one_of_isTrivial_of_isIdempotentElem hTriv hu0 hu, one_smul,
    one_apply_eq_self]

/-- Over an integral domain `k`, the right Peirce spectrum of every nonzero idempotent in the shelf
ring of a trivial shelf is `{1}`. -/
theorem peirceSpectrum_eq_singleton_one_of_isTrivial
    (hTriv : Shelf.IsTrivial X) {u : QuandleRing k X} (hu0 : u ≠ 0) (hu : IsIdempotentElem u) :
    NonAssocAlg.peirceSpectrum k u = {1} := by
  ext μ
  rw [NonAssocAlg.mem_peirceSpectrum_iff_exists, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, hv0, hvu⟩
    rw [mul_eq_augmentation_smul hTriv,
      augmentation_eq_one_of_isTrivial_of_isIdempotentElem hTriv hu0 hu, one_smul] at hvu
    have hzero : (μ - 1) • v = 0 := by
      rw [sub_smul, one_smul, ← hvu, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hv0)
  · rintro rfl
    exact ⟨u, hu0, by rw [hu.eq, one_smul]⟩

/-- Over an integral domain `k`, the algebra Peirce spectrum of the shelf ring of any nonempty
trivial shelf is `{1}`. -/
theorem algPeirceSpectrum_eq_singleton_one_of_isTrivial [Nonempty X]
    (hTriv : Shelf.IsTrivial X) :
    NonAssocAlg.algPeirceSpectrum k (QuandleRing k X) = {1} := by
  ext μ
  rw [NonAssocAlg.mem_algPeirceSpectrum_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu0, hu, hμ⟩
    rwa [peirceSpectrum_eq_singleton_one_of_isTrivial hTriv hu0 hu, Set.mem_singleton_iff] at hμ
  · rintro rfl
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hid : IsIdempotentElem (of k x₀) := by
      change of k x₀ * of k x₀ = of k x₀
      rw [of_mul_of, hTriv x₀ x₀]
    exact ⟨of k x₀, of_ne_zero x₀, hid,
      NonAssocAlg.one_mem_peirceSpectrum_of_isIdempotentElem k (of_ne_zero x₀) hid⟩

end TrivialPeirce

/-! ### Nontrivial Witnesses -/

section Witnesses

/-- On the nontrivial trivial-quandle ring `PaperLib.QuandleRing ℚ (Shelf.Trivial Bool)`, the
algebra Peirce spectrum is `{1}` (and does not contain `0`). -/
private theorem witness_algPeirceSpectrum_trivial_bool :
    NonAssocAlg.algPeirceSpectrum ℚ (QuandleRing ℚ (Shelf.Trivial Bool)) = {1} ∧
    (0 : ℚ) ∉ NonAssocAlg.algPeirceSpectrum ℚ (QuandleRing ℚ (Shelf.Trivial Bool)) := by
  have hspec := algPeirceSpectrum_eq_singleton_one_of_isTrivial (k := ℚ)
    (Shelf.Trivial.isTrivial Bool)
  exact ⟨hspec, by rw [hspec, Set.mem_singleton_iff]; norm_num⟩

/-- On the non-associative dihedral quandle ring `PaperLib.QuandleRing ℚ (Quandle.Dihedral 3)`,
`-1` is a Peirce eigenvalue of the idempotent `of ℚ (ofZMod 0)`, witnessing that non-associative
Peirce spectra need not lie inside `{0, 1}`. -/
private theorem witness_neg_one_mem_peirceSpectrum_dihedral_three :
    (-1 : ℚ) ∈ NonAssocAlg.peirceSpectrum ℚ
      (of ℚ (Quandle.Dihedral.ofZMod 0 : Quandle.Dihedral 3)) ∧
    ¬ NonAssocAlg.algPeirceSpectrum ℚ (QuandleRing ℚ (Quandle.Dihedral 3)) ⊆ ({0, 1} : Set ℚ) := by
  let e0 : Quandle.Dihedral 3 := Quandle.Dihedral.ofZMod 0
  let e1 : Quandle.Dihedral 3 := Quandle.Dihedral.ofZMod 1
  let e2 : Quandle.Dihedral 3 := Quandle.Dihedral.ofZMod 2
  have h12 : e1 ≠ e2 := fun h ↦ absurd (congrArg Quandle.Dihedral.toZMod h) (by decide)
  have hv0 : of ℚ e1 - of ℚ e2 ≠ 0 := by
    intro h
    have hc := congrArg (fun u ↦ coeff u e1) h
    simp only [coeff_sub, coeff_of_self, coeff_of_of_ne h12.symm, coeff_zero, sub_zero] at hc
    exact one_ne_zero hc
  have hact1 : e0 ◃ e1 = e2 := by
    apply Quandle.Dihedral.ext
    change (2 : ZMod 3) * 0 - 1 = 2
    decide
  have hact2 : e0 ◃ e2 = e1 := by
    apply Quandle.Dihedral.ext
    change (2 : ZMod 3) * 0 - 2 = 1
    decide
  have hmul : (of ℚ e1 - of ℚ e2) * of ℚ e0 = (-1 : ℚ) • (of ℚ e1 - of ℚ e2) := by
    rw [sub_mul, of_mul_of, of_mul_of, hact1, hact2, neg_one_smul, neg_sub]
  have hmem : (-1 : ℚ) ∈ NonAssocAlg.peirceSpectrum ℚ (of ℚ e0) :=
    (NonAssocAlg.mem_peirceSpectrum_iff_exists ℚ).mpr ⟨of ℚ e1 - of ℚ e2, hv0, hmul⟩
  refine ⟨hmem, fun hsub ↦ ?_⟩
  have hmemAlg : (-1 : ℚ) ∈ NonAssocAlg.algPeirceSpectrum ℚ (QuandleRing ℚ (Quandle.Dihedral 3)) :=
    NonAssocAlg.peirceSpectrum_subset_algPeirceSpectrum ℚ (of_ne_zero e0) (isIdempotentElem_of e0)
      hmem
  have h01 := hsub hmemAlg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h01
  norm_num at h01

/-- Contrast between Latin and non-Latin finite quandles: on the Latin quandle `Quandle.Dihedral 3`,
the trace of `rightMulEnd ℚ (of ℚ x)` equals the augmentation `1`, whereas on the non-Latin
quandle `Shelf.Trivial Bool`, the trace is `2 ≠ 1`. -/
private theorem witness_trace_latin_vs_nonLatin :
    LinearMap.trace ℚ (QuandleRing ℚ (Quandle.Dihedral 3))
      (rightMulEnd ℚ (of ℚ (Quandle.Dihedral.ofZMod 0 : Quandle.Dihedral 3))) = 1 ∧
    LinearMap.trace ℚ (QuandleRing ℚ (Shelf.Trivial Bool))
      (rightMulEnd ℚ (of ℚ (Shelf.Trivial.ofVal true))) = 2 := by
  constructor
  · rw [trace_rightMulEnd_of_isLatin ℚ Quandle.isLatin_dihedral_three, augmentation_of]
  · rw [trace_rightMulEnd_of]
    have hset : ({y : Shelf.Trivial Bool | Shelf.Trivial.ofVal true ◃ y = y} :
        Set (Shelf.Trivial Bool)) = Set.univ := by
      ext y; simp
    rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_congr (Shelf.Trivial.equiv Bool), Fintype.card_bool, Nat.cast_two]

end Witnesses

end PaperLib.QuandleRing
