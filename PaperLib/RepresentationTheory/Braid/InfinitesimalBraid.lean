module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Kohno--Drinfeld Infinitesimal Braid Relations and Irregular KZ Flat Connections

Algebraic and analytic theory of the Kohno--Drinfeld infinitesimal braid relations and irregular
Knizhnik--Zamolodchikov (KZ) flat connections over arbitrary rings, fields, and normed algebras,
together with the canonical rank-one Coulomb-gas / Gaudin matrix family and sharpness witnesses on
`Matrix (Fin 3) (Fin 3) ℚ`.

## Main declarations

* `InfinitesimalBraid.IsInfinitesimalBraid`, `InfinitesimalBraid.isInfinitesimalBraid_iff`:
  Kohno--Drinfeld infinitesimal braid relations, symmetric three-term variants, and closure rules.
* `InfinitesimalBraid.IsIrregularKZ`, `InfinitesimalBraid.isIrregularKZ_iff`,
  `InfinitesimalBraid.IsIrregularKZ.of_zero_irregular`: irregular KZ compatibility relations.
* `InfinitesimalBraid.arnold_identity`: Arnold's three-term partial-fraction identity over a field.
* `InfinitesimalBraid.irregularKZConnection`, `InfinitesimalBraid.commute_irregularKZConnection`:
  the irregular KZ connection `M_i(z) = A₀ i + ∑_{j ≠ i} (z i - z j)⁻¹ • Ω i j` and algebraic
  flatness `[M_i(z), M_j(z)] = 0` on injective tuples.
* `InfinitesimalBraid.hasDerivAt_irregularKZConnection_update`,
  `InfinitesimalBraid.deriv_irregularKZConnection_update_symm`,
  `InfinitesimalBraid.zeroCurvature_irregularKZConnection`: coordinate derivatives, cross-derivative
  symmetry, and full analytic zero curvature `∂_{z_j} M_i - ∂_{z_i} M_j + [M_i, M_j] = 0`.
* `InfinitesimalBraid.coulombGasDiag`, `InfinitesimalBraid.coulombGasOmega`,
  `InfinitesimalBraid.isIrregularKZ_coulombGas`,
  `InfinitesimalBraid.commute_irregularKZConnection_coulombGas`,
  `InfinitesimalBraid.zeroCurvature_irregularKZConnection_coulombGas`: canonical rank-one
  Coulomb-gas / Gaudin realization and its flatness.
* `InfinitesimalBraid.exists_isIrregularKZ_nontrivial`,
  `InfinitesimalBraid.exists_not_isInfinitesimalBraid`,
  `InfinitesimalBraid.exists_not_isIrregularKZ_of_isInfinitesimalBraid`: nontriviality and sharpness
  witnesses on `Matrix (Fin 3) (Fin 3) ℚ`.
-/

public section

open Matrix

namespace InfinitesimalBraid

/-! ### Kohno--Drinfeld infinitesimal braid relations -/

section InfinitesimalBraid

variable {ι A : Type*} [Ring A]

/-- The **Kohno--Drinfeld infinitesimal braid relations** for `Ω : ι → ι → A` in a ring `A`:
symmetry `Ω i j = Ω j i` for `i ≠ j`, disjoint commutation `[Ω i j, Ω k l] = 0`, and the
three-term relation `[Ω i j + Ω j k, Ω i k] = 0` for pairwise distinct `i, j, k`. -/
structure IsInfinitesimalBraid (Ω : ι → ι → A) : Prop where
  /-- Off-diagonal symmetry `Ω i j = Ω j i` for `i ≠ j`. -/
  symm {i j : ι} : i ≠ j → Ω i j = Ω j i
  /-- Disjoint commutation `[Ω i j, Ω k l] = 0` for pairwise distinct `i, j, k, l`. -/
  commute_disjoint {i j k l : ι} :
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → Commute (Ω i j) (Ω k l)
  /-- Three-term Kohno--Drinfeld relation `[Ω i j + Ω j k, Ω i k] = 0` for distinct `i, j, k`. -/
  commute_add {i j k : ι} : i ≠ j → i ≠ k → j ≠ k → Commute (Ω i j + Ω j k) (Ω i k)

/-- Fieldwise characterization of `IsInfinitesimalBraid`. -/
theorem isInfinitesimalBraid_iff (Ω : ι → ι → A) :
    IsInfinitesimalBraid Ω ↔
      (∀ {i j : ι}, i ≠ j → Ω i j = Ω j i) ∧
      (∀ {i j k l : ι},
        i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → Commute (Ω i j) (Ω k l)) ∧
      (∀ {i j k : ι}, i ≠ j → i ≠ k → j ≠ k → Commute (Ω i j + Ω j k) (Ω i k)) :=
  ⟨fun h ↦ ⟨h.symm, h.commute_disjoint, h.commute_add⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

@[simp] theorem isInfinitesimalBraid_zero : IsInfinitesimalBraid (0 : ι → ι → A) where
  symm _ := rfl
  commute_disjoint _ _ _ _ _ _ := Commute.zero_left 0
  commute_add _ _ _ := by simp

variable {Ω : ι → ι → A}

/-- Right-symmetric three-term Kohno--Drinfeld relation `[Ω i j + Ω i k, Ω j k] = 0`. -/
theorem IsInfinitesimalBraid.commute_add_right (h : IsInfinitesimalBraid Ω) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Commute (Ω i j + Ω i k) (Ω j k) := by
  simpa [h.symm hij.symm] using h.commute_add hij.symm hjk hik

/-- Left-symmetric three-term Kohno--Drinfeld relation `[Ω i k + Ω j k, Ω i j] = 0`. -/
theorem IsInfinitesimalBraid.commute_add_left (h : IsInfinitesimalBraid Ω) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Commute (Ω i k + Ω j k) (Ω i j) := by
  simpa [h.symm hjk.symm] using h.commute_add hik hij hjk.symm

/-- Pushforward of `IsInfinitesimalBraid` along a ring homomorphism. -/
theorem IsInfinitesimalBraid.map {B : Type*} [Ring B] (h : IsInfinitesimalBraid Ω) (f : A →+* B) :
    IsInfinitesimalBraid (fun i j ↦ f (Ω i j)) where
  symm hij := congrArg f (h.symm hij)
  commute_disjoint hij hik hil hjk hjl hkl := (h.commute_disjoint hij hik hil hjk hjl hkl).map f
  commute_add hij hik hjk := by simpa [map_add] using (h.commute_add hij hik hjk).map f

/-- Pushforward of `IsInfinitesimalBraid` along an `R`-algebra homomorphism. -/
theorem IsInfinitesimalBraid.map_algHom {R B : Type*} [CommRing R] [Ring B]
    [Algebra R A] [Algebra R B] (h : IsInfinitesimalBraid Ω) (f : A →ₐ[R] B) :
    IsInfinitesimalBraid (fun i j ↦ f (Ω i j)) := h.map f.toRingHom

/-- Scalar multiplication preserves `IsInfinitesimalBraid` in any `R`-algebra. -/
theorem IsInfinitesimalBraid.smul {R : Type*} [CommRing R] [Algebra R A]
    (h : IsInfinitesimalBraid Ω) (r : R) : IsInfinitesimalBraid (fun i j ↦ r • Ω i j) where
  symm hij := congrArg (r • ·) (h.symm hij)
  commute_disjoint hij hik hil hjk hjl hkl :=
    ((h.commute_disjoint hij hik hil hjk hjl hkl).smul_left r).smul_right r
  commute_add hij hik hjk := by
    rw [← smul_add]; exact ((h.commute_add hij hik hjk).smul_left r).smul_right r

/-- Pulling back `IsInfinitesimalBraid` along an injective reindexing of strands. -/
theorem IsInfinitesimalBraid.comp_injective {ι' : Type*} (h : IsInfinitesimalBraid Ω)
    {f : ι' → ι} (hf : Function.Injective f) : IsInfinitesimalBraid (fun i j ↦ Ω (f i) (f j)) where
  symm hij := h.symm (hf.ne hij)
  commute_disjoint hij hik hil hjk hjl hkl :=
    h.commute_disjoint (hf.ne hij) (hf.ne hik) (hf.ne hil) (hf.ne hjk) (hf.ne hjl) (hf.ne hkl)
  commute_add hij hik hjk := h.commute_add (hf.ne hij) (hf.ne hik) (hf.ne hjk)

end InfinitesimalBraid

/-! ### Irregular KZ compatibility relations -/

section IrregularKZ

variable {ι A : Type*} [Ring A]

/-- The **irregular Knizhnik--Zamolodchikov flatness relations** for `A₀ : ι → A` and
`Ω : ι → ι → A` in a ring `A`: `Ω` satisfies `IsInfinitesimalBraid`, the irregular operators
`A₀ i` pairwise commute, `[A₀ i, Ω j k] = 0` for pairwise distinct `i, j, k`, and
`[A₀ i + A₀ j, Ω i j] = 0` for `i ≠ j`. -/
structure IsIrregularKZ (A₀ : ι → A) (Ω : ι → ι → A) : Prop extends IsInfinitesimalBraid Ω where
  /-- Pairwise commutation `[A₀ i, A₀ j] = 0` of irregular terms. -/
  commute_irregular (i j : ι) : Commute (A₀ i) (A₀ j)
  /-- Disjoint compatibility `[A₀ i, Ω j k] = 0` for pairwise distinct `i, j, k`. -/
  commute_irregular_disjoint {i j k : ι} : i ≠ j → i ≠ k → j ≠ k → Commute (A₀ i) (Ω j k)
  /-- Pairwise compatibility `[A₀ i + A₀ j, Ω i j] = 0` for `i ≠ j`. -/
  commute_irregular_add {i j : ι} : i ≠ j → Commute (A₀ i + A₀ j) (Ω i j)

/-- Fieldwise characterization of `IsIrregularKZ`. -/
theorem isIrregularKZ_iff (A₀ : ι → A) (Ω : ι → ι → A) :
    IsIrregularKZ A₀ Ω ↔
      IsInfinitesimalBraid Ω ∧ (∀ i j : ι, Commute (A₀ i) (A₀ j)) ∧
      (∀ {i j k : ι}, i ≠ j → i ≠ k → j ≠ k → Commute (A₀ i) (Ω j k)) ∧
      (∀ {i j : ι}, i ≠ j → Commute (A₀ i + A₀ j) (Ω i j)) :=
  ⟨fun h ↦ ⟨h.toIsInfinitesimalBraid, h.commute_irregular, h.commute_irregular_disjoint,
     h.commute_irregular_add⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Ordinary KZ data (`A₀ = 0`) associated to any infinitesimal braid family `Ω`. -/
theorem IsIrregularKZ.of_zero_irregular {Ω : ι → ι → A} (h : IsInfinitesimalBraid Ω) :
    IsIrregularKZ (0 : ι → A) Ω where
  toIsInfinitesimalBraid := h
  commute_irregular _ _ := Commute.zero_left 0
  commute_irregular_disjoint _ _ _ := Commute.zero_left _
  commute_irregular_add _ := by simp

@[simp] theorem isIrregularKZ_zero_irregular_iff (Ω : ι → ι → A) :
    IsIrregularKZ (0 : ι → A) Ω ↔ IsInfinitesimalBraid Ω :=
  ⟨fun h ↦ h.toIsInfinitesimalBraid, IsIrregularKZ.of_zero_irregular⟩

/-- The zero irregular KZ pair `(0, 0)` satisfies `IsIrregularKZ`. -/
theorem isIrregularKZ_zero : IsIrregularKZ (0 : ι → A) (0 : ι → ι → A) :=
  IsIrregularKZ.of_zero_irregular isInfinitesimalBraid_zero

variable {A₀ : ι → A} {Ω : ι → ι → A}

/-- Pushforward of `IsIrregularKZ` along a ring homomorphism. -/
theorem IsIrregularKZ.map {B : Type*} [Ring B] (h : IsIrregularKZ A₀ Ω) (f : A →+* B) :
    IsIrregularKZ (fun i ↦ f (A₀ i)) (fun i j ↦ f (Ω i j)) where
  toIsInfinitesimalBraid := h.toIsInfinitesimalBraid.map f
  commute_irregular i j := (h.commute_irregular i j).map f
  commute_irregular_disjoint hij hik hjk := (h.commute_irregular_disjoint hij hik hjk).map f
  commute_irregular_add hij := by simpa [map_add] using (h.commute_irregular_add hij).map f

/-- Pushforward of `IsIrregularKZ` along an `R`-algebra homomorphism. -/
theorem IsIrregularKZ.map_algHom {R B : Type*} [CommRing R] [Ring B]
    [Algebra R A] [Algebra R B] (h : IsIrregularKZ A₀ Ω) (f : A →ₐ[R] B) :
    IsIrregularKZ (fun i ↦ f (A₀ i)) (fun i j ↦ f (Ω i j)) := h.map f.toRingHom

/-- Independent scalar multiplication of `A₀` and `Ω` preserves `IsIrregularKZ` in an
`R`-algebra. -/
theorem IsIrregularKZ.smul {R : Type*} [CommRing R] [Algebra R A] (h : IsIrregularKZ A₀ Ω)
    (r s : R) : IsIrregularKZ (fun i ↦ r • A₀ i) (fun i j ↦ s • Ω i j) where
  toIsInfinitesimalBraid := h.toIsInfinitesimalBraid.smul s
  commute_irregular i j := ((h.commute_irregular i j).smul_left r).smul_right r
  commute_irregular_disjoint hij hik hjk :=
    ((h.commute_irregular_disjoint hij hik hjk).smul_left r).smul_right s
  commute_irregular_add hij := by
    rw [← smul_add]; exact ((h.commute_irregular_add hij).smul_left r).smul_right s

/-- Pulling back `IsIrregularKZ` along an injective reindexing of strands. -/
theorem IsIrregularKZ.comp_injective {ι' : Type*} (h : IsIrregularKZ A₀ Ω)
    {f : ι' → ι} (hf : Function.Injective f) :
    IsIrregularKZ (fun i ↦ A₀ (f i)) (fun i j ↦ Ω (f i) (f j)) where
  toIsInfinitesimalBraid := h.toIsInfinitesimalBraid.comp_injective hf
  commute_irregular i j := h.commute_irregular (f i) (f j)
  commute_irregular_disjoint hij hik hjk :=
    h.commute_irregular_disjoint (hf.ne hij) (hf.ne hik) (hf.ne hjk)
  commute_irregular_add hij := h.commute_irregular_add (hf.ne hij)

end IrregularKZ

/-! ### Arnold partial-fraction identity and algebraic flatness -/

section AlgebraicFlatness

/-- **Arnold's partial-fraction identity** over any field `K`: for pairwise distinct `a, b, c : K`,
`((a - b) * (b - c))⁻¹ + ((b - c) * (c - a))⁻¹ + ((c - a) * (a - b))⁻¹ = 0`. -/
theorem arnold_identity {K : Type*} [Field K] {a b c : K}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ((a - b) * (b - c))⁻¹ + ((b - c) * (c - a))⁻¹ + ((c - a) * (a - b))⁻¹ = 0 := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h3 : c - a ≠ 0 := sub_ne_zero.mpr hca
  field_simp; ring

variable {ι K M : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Ring M] [Algebra K M]

/-- The **irregular Knizhnik--Zamolodchikov connection** component along coordinate `i`:
`M_i(z) = A₀ i + ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ • Ω i j`. -/
def irregularKZConnection (A₀ : ι → M) (Ω : ι → ι → M) (z : ι → K) (i : ι) : M :=
  A₀ i + ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ • Ω i j

/-- Definitional unfolding of `irregularKZConnection`. -/
theorem irregularKZConnection_def (A₀ : ι → M) (Ω : ι → ι → M) (z : ι → K) (i : ι) :
    irregularKZConnection A₀ Ω z i =
      A₀ i + ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ • Ω i j := by rfl

@[simp, grind =] theorem irregularKZConnection_zero_irregular (Ω : ι → ι → M) (z : ι → K) (i : ι) :
    irregularKZConnection (0 : ι → M) Ω z i =
      ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ • Ω i j := by simp [irregularKZConnection_def]

@[simp, grind =] theorem irregularKZConnection_zero_omega (A₀ : ι → M) (z : ι → K) (i : ι) :
    irregularKZConnection A₀ (0 : ι → ι → M) z i = A₀ i := by simp [irregularKZConnection_def]

/-- Algebra homomorphisms commute with forming `irregularKZConnection`. -/
theorem irregularKZConnection_map_algHom {N : Type*} [Ring N] [Algebra K N]
    (f : M →ₐ[K] N) (A₀ : ι → M) (Ω : ι → ι → M) (z : ι → K) (i : ι) :
    f (irregularKZConnection A₀ Ω z i) =
      irregularKZConnection (fun k ↦ f (A₀ k)) (fun k l ↦ f (Ω k l)) z i := by
  simp [irregularKZConnection_def, map_add, map_sum, map_smul]

private def br {R : Type*} [Ring R] (x y : R) : R := x * y - y * x

private theorem br_zero_iff {R : Type*} [Ring R] {x y : R} : br x y = 0 ↔ Commute x y := by
  simp [br, sub_eq_zero, Commute, SemiconjBy]

private theorem br_add_left {R : Type*} [Ring R] (x y z : R) : br (x + y) z = br x z + br y z := by
  simp only [br, add_mul, mul_add]; abel

private theorem br_add_right {R : Type*} [Ring R] (x y z : R) : br x (y + z) = br x y + br x z := by
  simp only [br, add_mul, mul_add]; abel

private theorem br_smul_left {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (r : R) (x y : A) :
    br (r • x) y = r • br x y := by simp [br, smul_sub]

private theorem br_smul_right {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (r : R) (x y : A) :
    br x (r • y) = r • br x y := by simp [br, smul_sub]

private theorem br_sum_left {α R : Type*} [Ring R] (s : Finset α) (f : α → R) (y : R) :
    br (∑ a ∈ s, f a) y = ∑ a ∈ s, br (f a) y := by
  simp [br, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private theorem br_sum_right {α R : Type*} [Ring R] (x : R) (s : Finset α) (f : α → R) :
    br x (∑ a ∈ s, f a) = ∑ a ∈ s, br x (f a) := by
  simp [br, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

/-- **Algebraic flatness of the irregular KZ connection**: whenever `(A₀, Ω)` satisfies
`IsIrregularKZ` and `z : ι → K` is injective, `[M_i(z), M_j(z)] = 0` for all `i, j : ι`. -/
theorem commute_irregularKZConnection {A₀ : ι → M} {Ω : ι → ι → M} {z : ι → K}
    (h : IsIrregularKZ A₀ Ω) (hz : Function.Injective z) (i j : ι) :
    Commute (irregularKZConnection A₀ Ω z i) (irregularKZConnection A₀ Ω z j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  rw [← br_zero_iff]
  set S : Finset ι := (Finset.univ.erase i).erase j
  have hmem : ∀ {x}, x ∈ S → x ≠ j ∧ x ≠ i := fun hx ↦
    ⟨(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1⟩
  have hMi : irregularKZConnection A₀ Ω z i =
      A₀ i + (z i - z j)⁻¹ • Ω i j + ∑ k ∈ S, (z i - z k)⁻¹ • Ω i k := by
    rw [irregularKZConnection_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩), add_assoc]
  have hMj : irregularKZConnection A₀ Ω z j =
      A₀ j + (-(z i - z j)⁻¹) • Ω i j + ∑ l ∈ S, (z j - z l)⁻¹ • Ω j l := by
    rw [irregularKZConnection_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
      Finset.erase_right_comm, h.symm (Ne.symm hij), show z j - z i = -(z i - z j) by ring,
      inv_neg, add_assoc]
  rw [hMi, hMj]
  have hAΩ : br (A₀ i) ((-(z i - z j)⁻¹) • Ω i j) + br ((z i - z j)⁻¹ • Ω i j) (A₀ j) = 0 := by
    rw [br_smul_right, br_smul_left, show br (Ω i j) (A₀ j) = -br (A₀ j) (Ω i j) by simp [br],
      neg_smul, smul_neg, ← neg_add, ← smul_add, ← br_add_left,
      br_zero_iff.mpr (h.commute_irregular_add hij), smul_zero, neg_zero]
  have hAj : br (A₀ i) (∑ l ∈ S, (z j - z l)⁻¹ • Ω j l) = 0 := by
    rw [br_sum_right]; refine Finset.sum_eq_zero fun l hl ↦ ?_
    obtain ⟨hlj, hli⟩ := hmem hl
    rw [br_smul_right, br_zero_iff.mpr (h.commute_irregular_disjoint hij hli.symm hlj.symm),
      smul_zero]
  have hiA : br (∑ k ∈ S, (z i - z k)⁻¹ • Ω i k) (A₀ j) = 0 := by
    rw [br_sum_left]; refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨hkj, hki⟩ := hmem hk
    have hc := (h.commute_irregular_disjoint (Ne.symm hij) hkj.symm hki.symm).symm
    rw [br_smul_left, br_zero_iff.mpr hc, smul_zero]
  have hdouble :
      br (∑ k ∈ S, (z i - z k)⁻¹ • Ω i k) (∑ l ∈ S, (z j - z l)⁻¹ • Ω j l) =
        ∑ k ∈ S, ((z i - z k)⁻¹ * (z j - z k)⁻¹) • br (Ω i k) (Ω j k) := by
    rw [br_sum_left]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hkj, hki⟩ := hmem hk
    rw [br_sum_right, Finset.sum_eq_single k]
    · rw [br_smul_left, br_smul_right, smul_smul]
    · intro l hl hlk; obtain ⟨hlj, hli⟩ := hmem hl
      have hc := h.commute_disjoint hki.symm hij hli.symm hkj hlk.symm hlj.symm
      rw [br_smul_left, br_smul_right, br_zero_iff.mpr hc, smul_zero, smul_zero]
    · exact fun hnot ↦ False.elim (hnot hk)
  have htriple :
      br ((z i - z j)⁻¹ • Ω i j) (∑ k ∈ S, (z j - z k)⁻¹ • Ω j k) +
      br (∑ k ∈ S, (z i - z k)⁻¹ • Ω i k) ((-(z i - z j)⁻¹) • Ω i j) +
      ∑ k ∈ S, ((z i - z k)⁻¹ * (z j - z k)⁻¹) • br (Ω i k) (Ω j k) = 0 := by
    rw [br_sum_right, br_sum_left, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨hkj, hki⟩ := hmem hk
    have h1 : br (Ω i j) (Ω j k) = -br (Ω i k) (Ω j k) := by
      have hc := br_zero_iff.mpr (h.commute_add_right hij hki.symm hkj.symm)
      rw [br_add_left] at hc; exact eq_neg_of_add_eq_zero_left hc
    have h2 : br (Ω i k) (Ω i j) = -br (Ω i k) (Ω j k) := by
      have hc := br_zero_iff.mpr (h.commute_add hij hki.symm hkj.symm)
      rw [br_add_left, show br (Ω i j) (Ω i k) = -br (Ω i k) (Ω i j) by simp [br],
        show br (Ω j k) (Ω i k) = -br (Ω i k) (Ω j k) by simp [br]] at hc
      exact eq_neg_of_add_eq_zero_left
        (neg_eq_zero.mp (by rw [neg_add_rev]; simpa [add_comm] using hc))
    rw [br_smul_left, br_smul_right, smul_smul, h1, br_smul_left, br_smul_right, smul_smul, h2,
      smul_neg, smul_neg, ← neg_smul, ← neg_smul, ← add_smul, ← add_smul]
    have hEq : -((z i - z j)⁻¹ * (z j - z k)⁻¹) + -((z i - z k)⁻¹ * -(z i - z j)⁻¹) +
        (z i - z k)⁻¹ * (z j - z k)⁻¹ = -(((z i - z j) * (z j - z k))⁻¹ +
        ((z j - z k) * (z k - z i))⁻¹ + ((z k - z i) * (z i - z j))⁻¹) := by
      rw [show z i - z k = -(z k - z i) by ring, inv_neg]; simp only [_root_.mul_inv_rev]; ring
    rw [hEq, arnold_identity (hz.ne hij) (hz.ne hkj.symm) (hz.ne hki), neg_zero, zero_smul]
  simp only [br_add_left, br_add_right]
  rw [br_zero_iff.mpr (h.commute_irregular i j), hAj, hiA,
    show br ((z i - z j)⁻¹ • Ω i j) ((-(z i - z j)⁻¹) • Ω i j) = 0 by
      rw [br_smul_left, br_smul_right, br_zero_iff.mpr (Commute.refl _), smul_zero, smul_zero],
    hdouble]
  calc
    _ = (br (A₀ i) (-(z i - z j)⁻¹ • Ω i j) + br ((z i - z j)⁻¹ • Ω i j) (A₀ j)) +
        (br ((z i - z j)⁻¹ • Ω i j) (∑ k ∈ S, (z j - z k)⁻¹ • Ω j k) +
          br (∑ k ∈ S, (z i - z k)⁻¹ • Ω i k) (-(z i - z j)⁻¹ • Ω i j) +
          ∑ k ∈ S, ((z i - z k)⁻¹ * (z j - z k)⁻¹) • br (Ω i k) (Ω j k)) := by abel
    _ = 0 := by rw [hAΩ, htriple, add_zero]

end AlgebraicFlatness

/-! ### Analytic coordinate derivatives and zero curvature -/

section AnalyticZeroCurvature

variable {ι 𝕜 M : Type*} [Fintype ι] [DecidableEq ι]
  [NontriviallyNormedField 𝕜] [NormedRing M] [NormedAlgebra 𝕜 M]

/-- Coordinate partial derivative of `M_i(z)` with respect to `z_j` (`i ≠ j`) on the
configuration space of injective tuples. -/
theorem hasDerivAt_irregularKZConnection_update (A₀ : ι → M) (Ω : ι → ι → M)
    {z : ι → 𝕜} (hz : Function.Injective z) {i j : ι} (hij : i ≠ j) :
    HasDerivAt (fun w ↦ irregularKZConnection A₀ Ω (Function.update z j w) i)
      (((z i - z j) ^ 2)⁻¹ • Ω i j) (z j) := by
  have hjS : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have hfun : (fun w ↦ irregularKZConnection A₀ Ω (Function.update z j w) i) =
      fun w ↦ A₀ i + ((z i - w)⁻¹ • Ω i j +
        ∑ k ∈ (Finset.univ.erase i).erase j, (z i - z k)⁻¹ • Ω i k) := by
    funext w
    rw [irregularKZConnection_def, ← Finset.add_sum_erase _ _ hjS,
      Function.update_of_ne hij, Function.update_self]
    congr 2
    exact Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hfun]
  have hinv : HasDerivAt (fun w : 𝕜 ↦ (z i - w)⁻¹) (((z i - z j) ^ 2)⁻¹) (z j) := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_id (z j)).const_sub (z i)).fun_inv (sub_ne_zero.mpr (hz.ne hij))
  exact ((hinv.smul_const (Ω i j)).add_const _).const_add (A₀ i)

/-- Explicit `deriv` formula for `M_i(z)` with respect to `z_j` (`i ≠ j`). -/
theorem deriv_irregularKZConnection_update (A₀ : ι → M) (Ω : ι → ι → M)
    {z : ι → 𝕜} (hz : Function.Injective z) {i j : ι} (hij : i ≠ j) :
    deriv (fun w ↦ irregularKZConnection A₀ Ω (Function.update z j w) i) (z j) =
      ((z i - z j) ^ 2)⁻¹ • Ω i j :=
  (hasDerivAt_irregularKZConnection_update A₀ Ω hz hij).deriv

/-- Symmetry of partial derivatives `∂_{z_j} M_i = ∂_{z_i} M_j` for any infinitesimal braid
family `Ω` on the configuration space of injective tuples. -/
theorem deriv_irregularKZConnection_update_symm (A₀ : ι → M) {Ω : ι → ι → M}
    (h : IsInfinitesimalBraid Ω) {z : ι → 𝕜} (hz : Function.Injective z) (i j : ι) :
    deriv (fun w ↦ irregularKZConnection A₀ Ω (Function.update z j w) i) (z j) =
      deriv (fun w ↦ irregularKZConnection A₀ Ω (Function.update z i w) j) (z i) := by
  by_cases hij : i = j
  · subst hij; rfl
  rw [deriv_irregularKZConnection_update A₀ Ω hz hij,
    deriv_irregularKZConnection_update A₀ Ω hz (Ne.symm hij),
    h.symm hij, show (z j - z i) ^ 2 = (z i - z j) ^ 2 by ring]

/-- Analytic zero-curvature identity for the irregular KZ connection: for any `(A₀, Ω)`
satisfying `IsIrregularKZ` and any injective `z : ι → 𝕜`,
`∂_{z_j} M_i - ∂_{z_i} M_j + (M_i * M_j - M_j * M_i) = 0` for all `i, j : ι`. -/
theorem zeroCurvature_irregularKZConnection {A₀ : ι → M} {Ω : ι → ι → M}
    (h : IsIrregularKZ A₀ Ω) {z : ι → 𝕜} (hz : Function.Injective z) (i j : ι) :
    deriv (fun w ↦ irregularKZConnection A₀ Ω (Function.update z j w) i) (z j) -
      deriv (fun w ↦ irregularKZConnection A₀ Ω (Function.update z i w) j) (z i) +
      (irregularKZConnection A₀ Ω z i * irregularKZConnection A₀ Ω z j -
        irregularKZConnection A₀ Ω z j * irregularKZConnection A₀ Ω z i) = 0 := by
  rw [deriv_irregularKZConnection_update_symm A₀ h.toIsInfinitesimalBraid hz i j, sub_self,
    zero_add, (commute_irregularKZConnection h hz i j).eq, sub_self]

end AnalyticZeroCurvature

/-! ### Canonical rank-one Coulomb-gas / Gaudin matrix family -/

section CoulombGas

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- Rank-one diagonal irregular operator `μ E_{i,i}` in the Coulomb-gas / Gaudin family. -/
def coulombGasDiag (μ : R) (i : ι) : Matrix ι ι R :=
  Matrix.of fun a b ↦ if a = i ∧ b = i then μ else 0

/-- Definitional unfolding of `coulombGasDiag`. -/
theorem coulombGasDiag_def (μ : R) (i : ι) :
    coulombGasDiag μ i = Matrix.of fun a b ↦ if a = i ∧ b = i then μ else 0 := by rfl

@[simp, grind =]
theorem coulombGasDiag_apply (μ : R) (i a b : ι) :
    coulombGasDiag μ i a b = if a = i ∧ b = i then μ else 0 := by rfl

@[simp] theorem coulombGasDiag_zero (i : ι) : coulombGasDiag (0 : R) i = 0 := by ext a b; simp

@[simp, grind =]
theorem coulombGasDiag_mulVec [Fintype ι] (μ : R) (i : ι) (v : ι → R) (a : ι) :
    (coulombGasDiag μ i *ᵥ v) a = if a = i then μ * v i else 0 := by
  simp only [Matrix.mulVec, dotProduct, coulombGasDiag_apply]
  by_cases ha : a = i
  · subst ha; simp [Finset.sum_ite_eq']
  · simp [ha]

/-- Rank-one Coulomb-gas / Gaudin infinitesimal braid operator `(e_i - e_j)(c_j e_iᵀ - c_i e_jᵀ)`
for `i ≠ j` (and `0` when `i = j`). -/
def coulombGasOmega (c : ι → R) (i j : ι) : Matrix ι ι R :=
  Matrix.of fun a b ↦
    if i = j then 0
    else if a = i ∧ b = i then c j else if a = i ∧ b = j then -c i
    else if a = j ∧ b = i then -c j else if a = j ∧ b = j then c i else 0

/-- Definitional unfolding of `coulombGasOmega`. -/
theorem coulombGasOmega_def (c : ι → R) (i j : ι) :
    coulombGasOmega c i j = Matrix.of fun a b ↦
      if i = j then 0
      else if a = i ∧ b = i then c j else if a = i ∧ b = j then -c i
      else if a = j ∧ b = i then -c j else if a = j ∧ b = j then c i else 0 := by rfl

@[simp, grind =]
theorem coulombGasOmega_apply (c : ι → R) (i j a b : ι) :
    coulombGasOmega c i j a b =
      if i = j then 0
      else if a = i ∧ b = i then c j else if a = i ∧ b = j then -c i
      else if a = j ∧ b = i then -c j else if a = j ∧ b = j then c i else 0 := by rfl

@[simp, grind =]
theorem coulombGasOmega_self (c : ι → R) (i : ι) : coulombGasOmega c i i = 0 := by ext a b; simp

/-- Symmetry of the Coulomb-gas residue matrices: `coulombGasOmega c i j = coulombGasOmega c j i`.
-/
theorem coulombGasOmega_symm (c : ι → R) (i j : ι) :
    coulombGasOmega c i j = coulombGasOmega c j i := by
  ext a b
  by_cases hij : i = j
  · subst hij; rfl
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;> by_cases hbj : b = j
  all_goals simp [hij, Ne.symm hij, hai, haj, hbi, hbj]

private theorem coulombGasOmega_apply_rankOne (c : ι → R) {i j : ι} (hij : i ≠ j) (a b : ι) :
    coulombGasOmega c i j a b =
      ((if a = i then (1 : R) else 0) - (if a = j then (1 : R) else 0)) *
      (c j * (if b = i then (1 : R) else 0) - c i * (if b = j then (1 : R) else 0)) := by
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;> by_cases hbj : b = j
  all_goals simp [hij, Ne.symm hij, hai, haj, hbi, hbj]

@[simp, grind =]
theorem coulombGasOmega_mulVec [Fintype ι] (c : ι → R) (i j : ι) (v : ι → R) (a : ι) :
    (coulombGasOmega c i j *ᵥ v) a =
      if i = j then 0
      else if a = i then c j * v i - c i * v j
      else if a = j then c i * v j - c j * v i else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  simp only [hij, ↓reduceIte, Matrix.mulVec, dotProduct]
  have hterm : ∀ b : ι, coulombGasOmega c i j a b * v b =
      ((if a = i then (1 : R) else 0) - (if a = j then (1 : R) else 0)) *
        ((if b = i then c j * v b else 0) - (if b = j then c i * v b else 0)) := fun b ↦ by
    rw [coulombGasOmega_apply_rankOne c hij]
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      simp [hij, Ne.symm hij, hbi, hbj] <;> ring
  have hsum : ∑ b : ι, coulombGasOmega c i j a b * v b =
      ((if a = i then (1 : R) else 0) - (if a = j then (1 : R) else 0)) *
        (c j * v i - c i * v j) := by
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
  rw [hsum]
  by_cases hai : a = i <;> by_cases haj : a = j <;> simp [hij, Ne.symm hij, hai, haj]

theorem coulombGasOmega_mulVec_left [Fintype ι] (c : ι → R) {i j : ι} (hij : i ≠ j) (v : ι → R) :
    (coulombGasOmega c i j *ᵥ v) i = c j * v i - c i * v j := by simp [hij]

theorem coulombGasOmega_mulVec_right [Fintype ι] (c : ι → R) {i j : ι} (hij : i ≠ j) (v : ι → R) :
    (coulombGasOmega c i j *ᵥ v) j = c i * v j - c j * v i := by simp [hij, Ne.symm hij]

theorem coulombGasOmega_mulVec_of_ne [Fintype ι] (c : ι → R) (i j : ι) (v : ι → R)
    {a : ι} (hai : a ≠ i) (haj : a ≠ j) : (coulombGasOmega c i j *ᵥ v) a = 0 := by simp [hai, haj]

private theorem coulombGasOmega_mul_apply [Fintype ι] (c : ι → R)
    {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) (a b : ι) :
    (coulombGasOmega c i j * coulombGasOmega c k l) a b =
      ((c j * (if k = i then (1 : R) else 0) - c i * (if k = j then (1 : R) else 0)) -
        (c j * (if l = i then (1 : R) else 0) - c i * (if l = j then (1 : R) else 0))) *
      (((if a = i then (1 : R) else 0) - (if a = j then (1 : R) else 0)) *
        (c l * (if b = k then (1 : R) else 0) - c k * (if b = l then (1 : R) else 0))) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ m : ι, coulombGasOmega c i j a m * coulombGasOmega c k l m b =
      (((if a = i then (1 : R) else 0) - (if a = j then (1 : R) else 0)) *
        (c l * (if b = k then (1 : R) else 0) - c k * (if b = l then (1 : R) else 0))) *
      ((c j * (if m = i then (1 : R) else 0) - c i * (if m = j then (1 : R) else 0)) *
        ((if m = k then (1 : R) else 0) - (if m = l then (1 : R) else 0))) := fun m ↦ by
    rw [coulombGasOmega_apply_rankOne c hij, coulombGasOmega_apply_rankOne c hkl]; ring
  simp_rw [hterm, ← Finset.mul_sum]; rw [mul_comm]; congr 1
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']; simp

/-- Canonical Coulomb-gas / Gaudin irregular KZ flatness: over any commutative ring `R` and
finite index type `ι`, `coulombGasDiag μ` and `coulombGasOmega c` satisfy `IsIrregularKZ`. -/
theorem isIrregularKZ_coulombGas [Fintype ι] (μ : R) (c : ι → R) :
    IsIrregularKZ (coulombGasDiag μ) (coulombGasOmega c) where
  symm _ := coulombGasOmega_symm c _ _
  commute_disjoint {i j k l} hij hik hil hjk hjl hkl := by
    rw [Commute, SemiconjBy]; ext a b
    rw [coulombGasOmega_mul_apply c hij hkl, coulombGasOmega_mul_apply c hkl hij]
    simp [hik, hil, hjk, hjl, Ne.symm hik, Ne.symm hil, Ne.symm hjk, Ne.symm hjl]
  commute_add {i j k} hij hik hjk := by
    rw [Commute, SemiconjBy, add_mul, mul_add]; ext a b
    simp only [Matrix.add_apply]
    rw [coulombGasOmega_mul_apply c hij hik, coulombGasOmega_mul_apply c hjk hik,
      coulombGasOmega_mul_apply c hik hij, coulombGasOmega_mul_apply c hik hjk]
    simp only [hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk, ↓reduceIte]; ring
  commute_irregular i j := by
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    rw [Commute, SemiconjBy]; ext a b; simp only [Matrix.mul_apply, coulombGasDiag_apply]
    have hz : ∀ x : ι, (if a = i ∧ x = i then μ else 0) * (if x = j ∧ b = j then μ else 0) = 0 ∧
        (if a = j ∧ x = j then μ else 0) * (if x = i ∧ b = i then μ else 0) = 0 := fun x ↦ by
      rcases eq_or_ne x i with rfl | h <;> simp [*]
    rw [Finset.sum_eq_zero fun x _ ↦ (hz x).1, Finset.sum_eq_zero fun x _ ↦ (hz x).2]
  commute_irregular_disjoint {i j k} hij hik hjk := by
    rw [Commute, SemiconjBy]; ext a b; simp only [Matrix.mul_apply, coulombGasDiag_apply]
    have hz : ∀ x : ι, (if a = i ∧ x = i then μ else 0) * coulombGasOmega c j k x b = 0 ∧
        coulombGasOmega c j k a x * (if x = i ∧ b = i then μ else 0) = 0 := fun x ↦ by
      rcases eq_or_ne x i with rfl | h <;> simp [*]
    rw [Finset.sum_eq_zero fun x _ ↦ (hz x).1, Finset.sum_eq_zero fun x _ ↦ (hz x).2]
  commute_irregular_add {i j} hij := by
    rw [Commute, SemiconjBy]; ext a b
    simp only [Matrix.mul_apply, Matrix.add_apply, coulombGasDiag_apply]
    have hL : ∑ x : ι, ((if a = i ∧ x = i then μ else 0) + (if a = j ∧ x = j then μ else 0)) *
        coulombGasOmega c i j x b = μ * coulombGasOmega c i j a b := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rcases eq_or_ne a i with rfl | hai
      · simp only [true_and, hij, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero,
          ite_mul, Finset.sum_ite_eq', Finset.mem_univ]
      · rcases eq_or_ne a j with rfl | haj
        · simp only [hai, false_and, true_and, ↓reduceIte, zero_mul, Finset.sum_const_zero,
            zero_add, ite_mul, Finset.sum_ite_eq', Finset.mem_univ]
        · simp [hai, haj]
    have hR : ∑ x : ι, coulombGasOmega c i j a x *
        ((if x = i ∧ b = i then μ else 0) + (if x = j ∧ b = j then μ else 0)) =
        μ * coulombGasOmega c i j a b := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rcases eq_or_ne b i with rfl | hbi
      · simp only [and_true, hij, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero,
          mul_ite, Finset.sum_ite_eq', Finset.mem_univ, mul_comm]
      · rcases eq_or_ne b j with rfl | hbj
        · simp only [hbi, and_false, and_true, ↓reduceIte, mul_zero, Finset.sum_const_zero,
            zero_add, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, mul_comm]
        · simp [hbi, hbj]
    rw [hL, hR]

/-- Algebraic flatness of the Coulomb-gas irregular KZ connection over any field `K`. -/
theorem commute_irregularKZConnection_coulombGas {K : Type*} [Fintype ι] [Field K]
    (μ : K) (c : ι → K) {z : ι → K} (hz : Function.Injective z) (i j : ι) :
    Commute (irregularKZConnection (coulombGasDiag μ) (coulombGasOmega c) z i)
      (irregularKZConnection (coulombGasDiag μ) (coulombGasOmega c) z j) :=
  commute_irregularKZConnection (isIrregularKZ_coulombGas μ c) hz i j

open scoped Matrix.Norms.Operator in
/-- Analytic zero-curvature identity for the Coulomb-gas irregular KZ connection over any
nontrivially normed field `𝕜` (with the `L∞` operator norm on `Matrix ι ι 𝕜`). -/
theorem zeroCurvature_irregularKZConnection_coulombGas {𝕜 : Type*} [Fintype ι]
    [NontriviallyNormedField 𝕜] (μ : 𝕜) (c : ι → 𝕜) {z : ι → 𝕜} (hz : Function.Injective z)
    (i j : ι) :
    deriv (fun w ↦ irregularKZConnection (coulombGasDiag μ) (coulombGasOmega c)
        (Function.update z j w) i) (z j) -
      deriv (fun w ↦ irregularKZConnection (coulombGasDiag μ) (coulombGasOmega c)
        (Function.update z i w) j) (z i) +
      (irregularKZConnection (coulombGasDiag μ) (coulombGasOmega c) z i *
          irregularKZConnection (coulombGasDiag μ) (coulombGasOmega c) z j -
        irregularKZConnection (coulombGasDiag μ) (coulombGasOmega c) z j *
          irregularKZConnection (coulombGasDiag μ) (coulombGasOmega c) z i) = 0 :=
  zeroCurvature_irregularKZConnection (isIrregularKZ_coulombGas μ c) hz i j

end CoulombGas

/-! ### Non-vacuity and sharpness witnesses on `Matrix (Fin 3) (Fin 3) ℚ` -/

section Witnesses

/-- Nontriviality witness: the Coulomb-gas family on `Matrix (Fin 3) (Fin 3) ℚ` with `μ = 1` and
`c = ![1, 2, 3]` satisfies `IsIrregularKZ` with nonzero irregular and residue operators. -/
theorem exists_isIrregularKZ_nontrivial :
    ∃ (A₀ : Fin 3 → Matrix (Fin 3) (Fin 3) ℚ) (Ω : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℚ),
      IsIrregularKZ A₀ Ω ∧ A₀ 0 ≠ 0 ∧ Ω 0 1 ≠ 0 := by
  refine ⟨coulombGasDiag (1 : ℚ), coulombGasOmega ![(1 : ℚ), 2, 3],
    isIrregularKZ_coulombGas 1 ![1, 2, 3], ?_, ?_⟩
  · intro h; have h00 := congrFun (congrFun h 0) 0; simp at h00
  · intro h; have h00 := congrFun (congrFun h 0) 0; simp at h00

/-- Sharpness witness for the three-term Kohno--Drinfeld relation: an explicit symmetric `Ω` on
`Matrix (Fin 3) (Fin 3) ℚ` and injective `z : Fin 3 → ℚ` fail `IsInfinitesimalBraid Ω` and fail
`[M_0(z), M_1(z)] = 0`. -/
theorem exists_not_isInfinitesimalBraid :
    ∃ (Ω : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℚ) (z : Fin 3 → ℚ),
      (∀ i j, Ω i j = Ω j i) ∧ Function.Injective z ∧ ¬ IsInfinitesimalBraid Ω ∧
      ¬ Commute (irregularKZConnection 0 Ω z 0) (irregularKZConnection 0 Ω z 1) := by
  let E01 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then 1 else 0
  let E12 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun a b ↦ if a = 1 ∧ b = 2 then 1 else 0
  let Ω : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℚ := fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then E01
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then E12 else 0
  let z : Fin 3 → ℚ := ![(0 : ℚ), 1, 2]
  refine ⟨Ω, z, fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢, ?_, ?_⟩
  · intro h
    have h02 := congrFun (congrFun (h.commute_add (show (0 : Fin 3) ≠ 1 by decide)
      (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide)).eq 0) 2
    simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_three, Ω, E01, E12] at h02
    norm_num at h02
  · intro hc
    have h02 := congrFun (congrFun hc.eq 0) 2
    simp only [irregularKZConnection_zero_irregular, Matrix.mul_apply, Fin.sum_univ_three,
      Finset.sum_erase_eq_sub, Finset.mem_univ, Ω, E01, E12, z] at h02
    norm_num at h02

/-- Sharpness witness for the irregular compatibility condition `[A₀ i + A₀ j, Ω i j] = 0`:
explicit `(A₀, Ω)` on `Matrix (Fin 3) (Fin 3) ℚ` and injective `z : Fin 3 → ℚ` satisfy
`IsInfinitesimalBraid Ω`, `[A₀ i, A₀ j] = 0`, and disjoint `[A₀ i, Ω j k] = 0`, yet fail
`[A₀ 0 + A₀ 1, Ω 0 1] = 0`, `IsIrregularKZ A₀ Ω`, and `[M_0(z), M_1(z)] = 0`. -/
theorem exists_not_isIrregularKZ_of_isInfinitesimalBraid :
    ∃ (A₀ : Fin 3 → Matrix (Fin 3) (Fin 3) ℚ)
      (Ω : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℚ) (z : Fin 3 → ℚ),
      IsInfinitesimalBraid Ω ∧ (∀ i j, Commute (A₀ i) (A₀ j)) ∧
      (∀ {i j k}, i ≠ j → i ≠ k → j ≠ k → Commute (A₀ i) (Ω j k)) ∧
      Function.Injective z ∧ ¬ Commute (A₀ 0 + A₀ 1) (Ω 0 1) ∧ ¬ IsIrregularKZ A₀ Ω ∧
      ¬ Commute (irregularKZConnection A₀ Ω z 0) (irregularKZConnection A₀ Ω z 1) := by
  let c : Fin 3 → ℚ := ![(1 : ℚ), 2, 3]
  let A₀ : Fin 3 → Matrix (Fin 3) (Fin 3) ℚ := fun i ↦ if i = 0 then coulombGasDiag (1 : ℚ) 0 else 0
  let Ω : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℚ := coulombGasOmega c
  let z : Fin 3 → ℚ := ![(0 : ℚ), 1, 2]
  have hCG : IsIrregularKZ (coulombGasDiag (1 : ℚ)) Ω := isIrregularKZ_coulombGas 1 c
  have hnotAdd : ¬ Commute (A₀ 0 + A₀ 1) (Ω 0 1) := fun hc ↦ by
    have h01 := congrFun (congrFun hc.eq 0) 1
    simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_three, A₀, Ω, c,
      coulombGasOmega_apply] at h01
    norm_num at h01
  refine ⟨A₀, Ω, z, hCG.toIsInfinitesimalBraid,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A₀], ?_,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢, hnotAdd,
    fun h ↦ hnotAdd (h.commute_irregular_add (show (0 : Fin 3) ≠ 1 by decide)), ?_⟩
  · intro i j k hij hik hjk
    rcases eq_or_ne i 0 with rfl | hi
    · simpa [A₀] using hCG.commute_irregular_disjoint hij hik hjk
    · simp [A₀, hi]
  · intro hc
    have h01 := congrFun (congrFun hc.eq 0) 1
    simp only [irregularKZConnection_def, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_three,
      Finset.sum_erase_eq_sub, Finset.mem_univ, A₀, Ω, c, z] at h01
    norm_num at h01

end Witnesses

end InfinitesimalBraid
