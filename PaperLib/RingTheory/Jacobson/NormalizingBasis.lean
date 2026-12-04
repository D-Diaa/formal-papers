/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Jacobson.Radical
public import TauCeti.Algebra.OreExtension.Basic

import Mathlib.RingTheory.Length
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Normalizing Bases and the Jacobson Radical (Passman's Theorems 16.3 and 16.5)

This module develops finite normalizing bases and left-linear retractions for arbitrary (not
necessarily commutative) associative unital rings and proves D. S. Passman's comparison theorems for
the Jacobson radical of a ring extension $R \subseteq S$, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Left retractions and Passman's Theorem 16.5**: `Subring.HasLeftRetraction` is equivalent to
   $R$ being a left $R$-module direct summand of $S$
   (`Subring.hasLeftRetraction_iff_exists_isCompl`,
   `Subring.hasLeftRetraction_iff_exists_addSubgroup`), and implies $J(S) \cap R \subseteq J(R)$
   (`Subring.jacobson_comap_le_of_hasLeftRetraction`).
2. **Normalizing bases**: `Subring.NormalizingBasis R n` packages a left $R$-basis $y_1, \dots,
   y_n \in S$ containing $1$ with automorphisms $\varphi_i \in \mathrm{Aut}(R)$ such that
   $y_i r = \varphi_i(r) y_i$, yielding coordinates `coord`, equivalence `coordLinearEquiv`, and
   retraction `retract`, whence $J(S) \cap R \subseteq J(R)$ (`jacobson_comap_le`).
3. **Passman's Theorem 16.3**: $J(R) S$ is two-sided (`isTwoSided_map_jacobson`), satisfies
   $J(R) S \subseteq J(S)$ (`map_jacobson_le`) and $J(S) \cap R = J(R)$ (`jacobson_comap_eq`), and
   obeys $J(S)^n \subseteq J(R) S$ (`jacobson_pow_le_map_jacobson`, `jacobson_pow_eq_bot`).
4. **Ore extension base change**: `Subring.oreCoeffSubring`,
   `Subring.NormalizingBasis.oreExtension`, and `Subalgebra.oreExtensionEquiv` lift a normalizing
   basis fixed by $(\sigma, \delta)$ to `TauCeti.OreExtension σ δ`.
5. **Concrete witnesses and sharpness**: `GaussianInt.intNormalizingBasis` for $\mathbb{Z} \subset
   \mathbb{Z}[i]$ and `TrivSqZeroExt.dualNormalizingBasis` for $\mathbb{Z} \subset
   \mathbb{Z}[\varepsilon]/(\varepsilon^2)$ (sharpness at $n = 2$).

## Main definitions

* `Subring.HasLeftRetraction`: existence of an additive homomorphism $\pi : S \to R$ with
  $\pi(1) = 1$ and $\pi(r s) = r \pi(s)$.
* `Subring.NormalizingBasis`: finite left $R$-basis of size $n$ containing $1$ whose elements
  normalize $R$ via ring automorphisms $\varphi_i : R \simeq+* R$.
* `Subring.NormalizingBasis.coord`, `Subring.NormalizingBasis.oneIndex`,
  `Subring.NormalizingBasis.retract`, `Subring.NormalizingBasis.coordLinearEquiv`: coordinate map,
  identity basis index, canonical left retraction, and $R$-linear equivalence $S \simeq_R R^n$.
* `Subring.oreCoeffSubring`, `Subring.NormalizingBasis.oreExtension`,
  `Subalgebra.oreExtensionEquiv`: coefficient subring in an Ore extension, base change of a
  normalizing basis fixed by $(\sigma, \delta)$, and identification with the restricted Ore
  extension.
* `GaussianInt.intNormalizingBasis`, `TrivSqZeroExt.dualNormalizingBasis`: normalizing bases of
  size $2$ for $\mathbb{Z} \subset \mathbb{Z}[i]$ and $A \subset A[\varepsilon]/(\varepsilon^2)$.

## Main results

* `Subring.hasLeftRetraction_iff_exists_isCompl`,
  `Subring.hasLeftRetraction_iff_exists_addSubgroup`: equivalence of left $R$-linear retractions
  with direct-sum complements $S = R \oplus U$.
* `Subring.jacobson_comap_le_of_hasLeftRetraction`, `Subring.NormalizingBasis.jacobson_comap_le`:
  Passman's Theorem 16.5 ($J(S) \cap R \subseteq J(R)$).
* `Subring.NormalizingBasis.mem_ideal_map_iff`, `Subring.NormalizingBasis.mem_map_jacobson_iff`,
  `Subring.NormalizingBasis.isTwoSided_map_jacobson`: coordinate descriptions of extended ideals
  $S K$ and two-sidedness of $J(R) S$.
* `Subring.NormalizingBasis.map_jacobson_le`, `Subring.NormalizingBasis.jacobson_comap_eq`,
  `Subring.NormalizingBasis.jacobson_pow_le_map_jacobson`,
  `Subring.NormalizingBasis.jacobson_pow_eq_bot`: Passman's Theorem 16.3 ($J(R) S \subseteq J(S)$,
  $J(S) \cap R = J(R)$, and $J(S)^n \subseteq J(R) S$).
* `GaussianInt.jacobson_comap_int_eq`, `GaussianInt.jacobson_pow_two_le_map_int`,
  `TrivSqZeroExt.jacobson_pow_two_le_map_inl`,
  `TrivSqZeroExt.inr_one_mem_jacobson_not_mem_map_int`: concrete radical equalities and sharpness
  witness at $n = 2$.

## References

* D. S. Passman, *Infinite Group Rings*, Pure and Applied Mathematics **6**, Marcel Dekker,
  New York, 1971, §16, Theorems 16.3 and 16.5.
* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics **30**, American Mathematical Society, Providence, RI, 2001,
  `doi:10.1090/gsm/030`.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics
  **131**, Springer, New York, 2001, `doi:10.1007/978-1-4419-8616-0`.

## Tags

normalizing basis, Jacobson radical, Ore extension, Passman theorem, left retraction
-/

public section

open scoped BigOperators

/-! ### 1. Left Retractions and Passman's Theorem 16.5 -/

namespace Subring

/-- A subring `R` of a ring `S` has a left `R`-linear retraction if there exists `π : S →+ R`
with `π 1 = 1` and `π ((r : S) * s) = r * π s` for all `r : R` and `s : S`. -/
@[expose] def HasLeftRetraction {S : Type*} [Ring S] (R : Subring S) : Prop :=
  ∃ π : S →+ R, π 1 = 1 ∧ ∀ (r : R) (s : S), π ((r : S) * s) = r * π s

/-- Definitional unfolding of `Subring.HasLeftRetraction`. -/
theorem hasLeftRetraction_def {S : Type*} [Ring S] (R : Subring S) :
    R.HasLeftRetraction ↔
      ∃ π : S →+ R, π 1 = 1 ∧ ∀ (r : R) (s : S), π ((r : S) * s) = r * π s :=
  Iff.rfl

private theorem mem_span_one_iff {S : Type*} [Ring S] {R : Subring S} {x : S} :
    x ∈ Submodule.span R {(1 : S)} ↔ ∃ r : R, (r : S) = x := by
  simp [Submodule.mem_span_singleton, Subring.smul_def]

/-- `R.HasLeftRetraction` holds iff `Submodule.span R {(1 : S)}` has a left `R`-submodule
complement in `S`. -/
theorem hasLeftRetraction_iff_exists_isCompl {S : Type*} [Ring S] (R : Subring S) :
    R.HasLeftRetraction ↔ ∃ U : Submodule R S, IsCompl (Submodule.span R {(1 : S)}) U := by
  constructor
  · -- Step 1: Forward direction via `LinearMap.ker` of the `R`-linear retraction map.
    rintro ⟨π, h1, hmul⟩
    let φ : S →ₗ[R] R := { toAddHom := π.toAddHom, map_smul' := hmul }
    have hπ_coe : ∀ r : R, π (r : S) = r := fun r ↦ by simpa [h1] using hmul r 1
    refine ⟨LinearMap.ker φ, ?_, ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      rintro x ⟨hx1, hx2⟩
      obtain ⟨r, rfl⟩ := mem_span_one_iff.mp (SetLike.mem_coe.mp hx1)
      have hr : r = 0 := by simpa [φ, hπ_coe] using hx2
      simp [hr]
    · rw [codisjoint_iff, eq_top_iff]
      intro s _
      refine Submodule.mem_sup.mpr
        ⟨(π s : S), mem_span_one_iff.mpr ⟨π s, rfl⟩, s - (π s : S), ?_, by abel⟩
      change π (s - (π s : S)) = 0
      rw [map_sub, hπ_coe, sub_self]
  · -- Step 2: Converse via unique decomposition modulo the complement `U`.
    rintro ⟨U, hU⟩
    have hmem : ∀ s : S, ∃! r : R, s - (r : S) ∈ U := fun s ↦ by
      have hs : s ∈ Submodule.span R {(1 : S)} ⊔ U := hU.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨x, hx, u, hu, rfl⟩ := Submodule.mem_sup.mp hs
      obtain ⟨r, rfl⟩ := mem_span_one_iff.mp hx
      refine ⟨r, by simpa using hu, fun r' hr' ↦ ?_⟩
      have hdiff_eq : (r : S) + u - (r' : S) - u = ((r - r' : R) : S) := by push_cast; abel
      have hdiff : ((r - r' : R) : S) ∈ U := hdiff_eq ▸ U.sub_mem hr' hu
      have hdisj := hU.disjoint.le_bot ⟨mem_span_one_iff.mpr ⟨r - r', rfl⟩, hdiff⟩
      exact (sub_eq_zero.mp (Subtype.ext (by simpa using hdisj))).symm
    choose π hπ_mem hπ_uniq using hmem
    refine ⟨{ toFun := π
              map_zero' := (hπ_uniq 0 0 (by simp)).symm
              map_add' := fun s t ↦ (hπ_uniq (s + t) (π s + π t) <| by
                dsimp only
                exact (by push_cast; abel : s + t - ((π s + π t : R) : S) =
                  (s - (π s : S)) + (t - (π t : S))) ▸ U.add_mem (hπ_mem s) (hπ_mem t)).symm },
      (hπ_uniq 1 1 (by simp)).symm, fun r s ↦ (hπ_uniq ((r : S) * s) (r * π s) <| by
        dsimp only
        exact (by simp [Subring.smul_def, mul_sub] :
          (r : S) * s - ((r * π s : R) : S) = r • (s - (π s : S))) ▸
          U.smul_mem r (hπ_mem s)).symm⟩

/-- Elementary `AddSubgroup` formulation of `Subring.HasLeftRetraction`: `R` has a left `R`-linear
retraction iff `S = R ⊕ U` for an additive subgroup `U ≤ S` stable under left multiplication by
`R`. -/
theorem hasLeftRetraction_iff_exists_addSubgroup {S : Type*} [Ring S] (R : Subring S) :
    R.HasLeftRetraction ↔
      ∃ U : AddSubgroup S,
        (∀ (r : R) {u : S}, u ∈ U → (r : S) * u ∈ U) ∧
        (∀ s : S, ∃ r : R, ∃ u ∈ U, s = (r : S) + u) ∧
        (∀ r : R, (r : S) ∈ U → r = 0) := by
  rw [hasLeftRetraction_iff_exists_isCompl]
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨U.toAddSubgroup, fun r _ hu ↦ U.smul_mem r hu, fun s ↦ ?_, fun r hr ↦ ?_⟩
    · have hs : s ∈ Submodule.span R {(1 : S)} ⊔ U := hU.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨x, hx, u, hu, rfl⟩ := Submodule.mem_sup.mp hs
      obtain ⟨r, rfl⟩ := mem_span_one_iff.mp hx
      exact ⟨r, u, hu, rfl⟩
    · exact Subtype.ext (by simpa using hU.disjoint.le_bot ⟨mem_span_one_iff.mpr ⟨r, rfl⟩, hr⟩)
  · rintro ⟨U, hmul, hsum, hdisj⟩
    let U' : Submodule R S :=
      { toAddSubmonoid := U.toAddSubmonoid, smul_mem' := fun r _ hu ↦ hmul r hu }
    refine ⟨U', ?_, ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      rintro x ⟨hx1, hx2⟩
      obtain ⟨r, rfl⟩ := mem_span_one_iff.mp (SetLike.mem_coe.mp hx1)
      simp [hdisj r hx2]
    · rw [codisjoint_iff, eq_top_iff]
      intro s _
      obtain ⟨r, u, hu, rfl⟩ := hsum s
      exact Submodule.mem_sup.mpr ⟨(r : S), mem_span_one_iff.mpr ⟨r, rfl⟩, u, hu, rfl⟩

/-- Right-inverse criterion for the Jacobson radical: if `1 + a * r` has a right inverse for every
`r : R`, then `a ∈ Ring.jacobson R`. -/
private theorem mem_jacobson_of_forall_exists_mul_eq_one {R : Type*} [Ring R] {a : R}
    (h : ∀ r : R, ∃ u : R, (1 + a * r) * u = 1) : a ∈ Ring.jacobson R := by
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mpr fun r ↦ ?_
  obtain ⟨u, hu⟩ := h r
  have hu_eq : 1 + a * (-(r * u)) = u := by
    have h1 : u + a * (r * u) = 1 := by
      rwa [add_mul, one_mul, mul_assoc] at hu
    rw [← h1, mul_neg, add_neg_cancel_right]
  obtain ⟨v, hv⟩ := h (-(r * u))
  rw [hu_eq] at hv
  have hv_eq : 1 + a * r = v := by
    calc 1 + a * r = (1 + a * r) * (u * v) := by rw [hv, mul_one]
      _ = ((1 + a * r) * u) * v := by rw [mul_assoc]
      _ = v := by rw [hu, one_mul]
  exact ⟨⟨1 + a * r, u, hu, hv_eq ▸ hv⟩, rfl⟩

/-- **Passman's Theorem 16.5**: if a subring `R` of a ring `S` admits a left `R`-linear retraction
(equivalently, `R` is a left `R`-module direct summand of `S`), then `J(S) ∩ R ⊆ J(R)`. -/
theorem jacobson_comap_le_of_hasLeftRetraction {S : Type*} [Ring S] {R : Subring S}
    (hR : R.HasLeftRetraction) :
    (Ring.jacobson S).comap R.subtype ≤ Ring.jacobson R := by
  obtain ⟨π, h1, hmul⟩ := hR
  intro a ha
  refine mem_jacobson_of_forall_exists_mul_eq_one fun r ↦ ?_
  obtain ⟨u, hu⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp ha (r : S)
  refine ⟨π (u⁻¹ : Sˣ), ?_⟩
  have hmul_eq : (((1 + a * r : R) : S)) * (u⁻¹ : Sˣ) = 1 := by
    rw [Subring.coe_add, OneMemClass.coe_one, Subring.coe_mul, ← Subring.subtype_apply, ← hu,
      Units.mul_inv]
  calc (1 + a * r) * π (u⁻¹ : Sˣ) = π ((((1 + a * r : R) : S)) * (u⁻¹ : Sˣ)) := (hmul _ _).symm
    _ = π 1 := by rw [hmul_eq]
    _ = 1 := h1

/-! ### 2. Normalizing Bases and Basic API -/

/-- A finite normalizing basis of size `n` for a ring `S` over a subring `R`: a free left
`R`-module basis `basis : Fin n → S` containing `1` such that each basis element normalizes `R`
via a ring automorphism `aut i : R ≃+* R`, i.e., `basis i * r = aut i r * basis i`. -/
structure NormalizingBasis {S : Type*} [Ring S] (R : Subring S) (n : ℕ) where
  /-- The basis elements in `S`. -/
  basis : Fin n → S
  /-- The normalizing ring automorphisms of `R`. -/
  aut : Fin n → (R ≃+* R)
  /-- The basis contains `1`. -/
  has_one : ∃ i₀ : Fin n, basis i₀ = 1
  /-- Each basis element normalizes `R` via its associated automorphism. -/
  norm_mul : ∀ (i : Fin n) (r : R), basis i * (r : S) = (aut i r : S) * basis i
  /-- Every element of `S` has a unique left `R`-linear representation in `basis`. -/
  existsUnique_repr : ∀ s : S, ∃! c : Fin n → R, s = ∑ i : Fin n, (c i : S) * basis i

namespace NormalizingBasis

variable {S : Type*} [Ring S] {R : Subring S} {n : ℕ}

/-- The unique left `R`-coordinate vector of `s : S` with respect to `B`. -/
noncomputable def coord (B : R.NormalizingBasis n) (s : S) : Fin n → R :=
  Classical.choose (B.existsUnique_repr s)

/-- Basis expansion formula recovering `s : S` from its coordinates `B.coord s`. -/
theorem sum_coord_mul (B : R.NormalizingBasis n) (s : S) :
    ∑ i : Fin n, (B.coord s i : S) * B.basis i = s :=
  (Classical.choose_spec (B.existsUnique_repr s)).1.symm

/-- Uniqueness of coordinates in a normalizing basis. -/
theorem coord_unique (B : R.NormalizingBasis n) {s : S} {c : Fin n → R}
    (hc : s = ∑ i : Fin n, (c i : S) * B.basis i) : B.coord s = c :=
  ((Classical.choose_spec (B.existsUnique_repr s)).2 c hc).symm

@[simp] theorem coord_sum_mul (B : R.NormalizingBasis n) (c : Fin n → R) (i : Fin n) :
    B.coord (∑ j : Fin n, (c j : S) * B.basis j) i = c i := congrFun (B.coord_unique rfl) i

@[simp] theorem coord_zero (B : R.NormalizingBasis n) (i : Fin n) : B.coord 0 i = 0 :=
  congrFun (B.coord_unique (by simp : (0 : S) = ∑ j : Fin n, ((0 : R) : S) * B.basis j)) i

@[simp] theorem coord_add (B : R.NormalizingBasis n) (s t : S) (i : Fin n) :
    B.coord (s + t) i = B.coord s i + B.coord t i := by
  have h : s + t = ∑ j : Fin n, ((B.coord s j + B.coord t j : R) : S) * B.basis j := by
    conv_lhs => rw [← B.sum_coord_mul s, ← B.sum_coord_mul t]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; rw [add_mul]
  exact congrFun (B.coord_unique h) i

@[simp] theorem coord_neg (B : R.NormalizingBasis n) (s : S) (i : Fin n) :
    B.coord (-s) i = -B.coord s i :=
  eq_neg_of_add_eq_zero_left <| by rw [← B.coord_add, neg_add_cancel, B.coord_zero]

@[simp] theorem coord_sub (B : R.NormalizingBasis n) (s t : S) (i : Fin n) :
    B.coord (s - t) i = B.coord s i - B.coord t i := by
  rw [sub_eq_add_neg, B.coord_add, B.coord_neg, sub_eq_add_neg]

@[simp] theorem coord_mul_left (B : R.NormalizingBasis n) (r : R) (s : S) (i : Fin n) :
    B.coord ((r : S) * s) i = r * B.coord s i := by
  have h : (r : S) * s = ∑ j : Fin n, ((r * B.coord s j : R) : S) * B.basis j := by
    conv_lhs => rw [← B.sum_coord_mul s]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; rw [mul_assoc]
  exact congrFun (B.coord_unique h) i

@[simp] theorem coord_smul (B : R.NormalizingBasis n) (r : R) (s : S) (i : Fin n) :
    B.coord (r • s) i = r * B.coord s i := B.coord_mul_left r s i

/-- Coordinate extraction on a single term `(r : S) * B.basis i`. -/
theorem coord_coe_mul_basis (B : R.NormalizingBasis n) (r : R) (i j : Fin n) :
    B.coord ((r : S) * B.basis i) j = if j = i then r else 0 := by
  have h : (r : S) * B.basis i =
      ∑ k : Fin n, ((if k = i then r else 0 : R) : S) * B.basis k := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  exact congrFun (B.coord_unique h) j

@[simp] theorem coord_basis (B : R.NormalizingBasis n) (i j : Fin n) :
    B.coord (B.basis i) j = if j = i then 1 else 0 := by
  simpa using B.coord_coe_mul_basis (1 : R) i j

/-- Rewriting a left multiple `(r : S) * B.basis i` as a right multiple via `(B.aut i).symm`. -/
theorem coe_mul_basis_eq (B : R.NormalizingBasis n) (i : Fin n) (r : R) :
    (r : S) * B.basis i = B.basis i * ((B.aut i).symm r : S) := by
  rw [B.norm_mul, RingEquiv.apply_symm_apply]

/-- An index `i₀ : Fin n` with `B.basis i₀ = 1`. -/
noncomputable def oneIndex (B : R.NormalizingBasis n) : Fin n := Classical.choose B.has_one

@[simp] theorem basis_oneIndex (B : R.NormalizingBasis n) : B.basis B.oneIndex = 1 :=
  Classical.choose_spec B.has_one

/-- The automorphism associated with the basis element `1` is the identity on `R`. -/
@[simp] theorem aut_oneIndex (B : R.NormalizingBasis n) : B.aut B.oneIndex = RingEquiv.refl R := by
  ext r
  have h := B.norm_mul B.oneIndex r
  rw [B.basis_oneIndex, one_mul, mul_one] at h
  exact h.symm

@[simp] theorem coord_coe (B : R.NormalizingBasis n) (r : R) (i : Fin n) :
    B.coord (r : S) i = if i = B.oneIndex then r else 0 := by
  simpa [B.basis_oneIndex] using B.coord_coe_mul_basis r B.oneIndex i

@[simp] theorem coord_one (B : R.NormalizingBasis n) (i : Fin n) :
    B.coord 1 i = if i = B.oneIndex then 1 else 0 := B.coord_coe 1 i

/-- The left `R`-linear retraction `S →+ R` obtained by projecting onto the coordinate of `1`. -/
noncomputable def retract (B : R.NormalizingBasis n) : S →+ R where
  toFun s := B.coord s B.oneIndex
  map_zero' := B.coord_zero B.oneIndex
  map_add' s t := B.coord_add s t B.oneIndex

@[simp] theorem retract_apply (B : R.NormalizingBasis n) (s : S) :
    B.retract s = B.coord s B.oneIndex := (rfl)

/-- The canonical retraction `B.retract` sends `1` to `1`. -/
theorem retract_one (B : R.NormalizingBasis n) : B.retract 1 = 1 := by simp

/-- The canonical retraction `B.retract` is left `R`-linear. -/
theorem retract_mul_left (B : R.NormalizingBasis n) (r : R) (s : S) :
    B.retract ((r : S) * s) = r * B.retract s := by simp

/-- Every ring extension with a normalizing basis admits a left `R`-linear retraction. -/
theorem hasLeftRetraction (B : R.NormalizingBasis n) : R.HasLeftRetraction :=
  ⟨B.retract, B.retract_one, B.retract_mul_left⟩

/-- Passman's Theorem 16.5 specialized to a normalizing basis: `J(S) ∩ R ⊆ J(R)`. -/
theorem jacobson_comap_le (B : R.NormalizingBasis n) :
    (Ring.jacobson S).comap R.subtype ≤ Ring.jacobson R :=
  Subring.jacobson_comap_le_of_hasLeftRetraction B.hasLeftRetraction

/-- The left `R`-linear equivalence `S ≃ₗ[R] (Fin n → R)` given by coordinates in `B`. -/
noncomputable def coordLinearEquiv (B : R.NormalizingBasis n) : S ≃ₗ[R] (Fin n → R) where
  toFun := B.coord
  invFun c := ∑ i : Fin n, (c i : S) * B.basis i
  left_inv := B.sum_coord_mul
  right_inv c := funext (B.coord_sum_mul c)
  map_add' s t := funext (B.coord_add s t)
  map_smul' r s := funext (B.coord_smul r s)

@[simp] theorem coordLinearEquiv_apply (B : R.NormalizingBasis n) (s : S) :
    B.coordLinearEquiv s = B.coord s := (rfl)

@[simp] theorem coordLinearEquiv_symm_apply (B : R.NormalizingBasis n) (c : Fin n → R) :
    B.coordLinearEquiv.symm c = ∑ i : Fin n, (c i : S) * B.basis i := (rfl)

/-! ### 3. Ideal Extensions and Passman's Theorem 16.3 -/

/-- Coordinates distribute over finite sums. -/
private theorem coord_sum {ι : Type*} (B : R.NormalizingBasis n) (s : Finset ι) (f : ι → S)
    (j : Fin n) : B.coord (∑ i ∈ s, f i) j = ∑ i ∈ s, B.coord (f i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, B.coord_add, ih]

/-- A ring automorphism preserves membership in the Jacobson radical. -/
private theorem ringEquiv_mem_jacobson_iff {A : Type*} [Ring A] (e : A ≃+* A) (a : A) :
    e a ∈ Ring.jacobson A ↔ a ∈ Ring.jacobson A := by
  simp only [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · simpa [RingEquiv.symm_apply_apply] using (h (e y)).map e.symm.toRingHom
  · simpa [RingEquiv.apply_symm_apply] using (h (e.symm y)).map e.toRingHom

/-- Coordinate formula for `t * (r : S)`. -/
private theorem coord_mul_coe (B : R.NormalizingBasis n) (t : S) (r : R) (j : Fin n) :
    B.coord (t * (r : S)) j = B.coord t j * B.aut j r := by
  have h : t * (r : S) = ∑ k : Fin n, ((B.coord t k * B.aut k r : R) : S) * B.basis k := by
    conv_lhs => rw [← B.sum_coord_mul t]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, B.norm_mul, ← mul_assoc]
    push_cast
    rfl
  exact congrFun (B.coord_unique h) j

/-- Coordinate characterization of `Ideal.map R.subtype K` for any left ideal `K` of `R`:
`s ∈ S · K` iff `(B.aut i).symm (B.coord s i) ∈ K` for every `i`. -/
theorem mem_ideal_map_iff (B : R.NormalizingBasis n) (K : Ideal R) (s : S) :
    s ∈ Ideal.map R.subtype K ↔ ∀ i : Fin n, (B.aut i).symm (B.coord s i) ∈ K := by
  constructor
  · -- Step 1: Package the coordinate condition as a left ideal `L ≤ S` containing `K`.
    intro hs
    let L : Ideal S :=
      { carrier := { x : S | ∀ i : Fin n, (B.aut i).symm (B.coord x i) ∈ K }
        zero_mem' := fun i ↦ by simp
        add_mem' := fun hx hy i ↦ by rw [B.coord_add, map_add]; exact K.add_mem (hx i) (hy i)
        smul_mem' := fun t x hx j ↦ by
          have htx : t * x =
              ∑ i : Fin n, (t * B.basis i) * ((B.aut i).symm (B.coord x i) : S) := by
            conv_lhs => rw [← B.sum_coord_mul x]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [B.coe_mul_basis_eq, ← mul_assoc]
          change (B.aut j).symm (B.coord (t * x) j) ∈ K
          rw [htx, B.coord_sum, map_sum]
          refine K.sum_mem fun i _ ↦ ?_
          rw [B.coord_mul_coe, map_mul, RingEquiv.symm_apply_apply]
          exact K.mul_mem_left _ (hx i) }
    have hle : Ideal.map R.subtype K ≤ L := by
      rw [Ideal.map_le_iff_le_comap]
      intro k hk i
      change (B.aut i).symm (B.coord (k : S) i) ∈ K
      rw [B.coord_coe]
      split_ifs with hi
      · subst hi; simp [B.aut_oneIndex, hk]
      · simp
    exact hle hs
  · -- Step 2: Reconstruct `s ∈ S · K` by normalizing each basis summand to the right.
    intro hs
    rw [← B.sum_coord_mul s]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [B.coe_mul_basis_eq]
    exact Ideal.mul_mem_left _ (B.basis i) (Ideal.mem_map_of_mem R.subtype (hs i))

/-- Coordinate characterization of `J(R) S = Ideal.map R.subtype (Ring.jacobson R)`:
an element `s : S` lies in `J(R) S` iff all of its coordinates lie in `J(R)`. -/
theorem mem_map_jacobson_iff (B : R.NormalizingBasis n) (s : S) :
    s ∈ Ideal.map R.subtype (Ring.jacobson R) ↔ ∀ i : Fin n, B.coord s i ∈ Ring.jacobson R := by
  rw [B.mem_ideal_map_iff]
  exact forall_congr' fun i ↦ ringEquiv_mem_jacobson_iff (B.aut i).symm (B.coord s i)

/-- The extended radical ideal `Ideal.map R.subtype (Ring.jacobson R)` is a two-sided ideal
of `S`. -/
theorem isTwoSided_map_jacobson (B : R.NormalizingBasis n) :
    (Ideal.map R.subtype (Ring.jacobson R)).IsTwoSided := by
  constructor
  intro s t hs
  rw [B.mem_map_jacobson_iff] at hs ⊢
  intro j
  have hst : s * t = ∑ i : Fin n, (B.coord s i : S) * (B.basis i * t) := by
    conv_lhs => rw [← B.sum_coord_mul s]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  rw [hst, B.coord_sum]
  refine (Ring.jacobson R).sum_mem fun i _ ↦ ?_
  rw [B.coord_mul_left]
  exact Ideal.mul_mem_right _ _ (hs i)

/-- **Passman's Theorem 16.3 (lower bound)**: if `S` has a normalizing basis over `R`, then
`J(R) S ≤ J(S)`. -/
theorem map_jacobson_le (B : R.NormalizingBasis n) :
    Ideal.map R.subtype (Ring.jacobson R) ≤ Ring.jacobson S := by
  conv_rhs => rw [Ring.jacobson_eq_sInf_isMaximal]
  refine le_sInf ?_
  rintro (M : Ideal S) (hM : M.IsMaximal)
  by_contra hnotle
  -- Step 1: If `J(R) S ≰ M`, maximality yields `j + m = 1`, forcing `S / M = J(R) · (S / M)`.
  have hsup : Ideal.map R.subtype (Ring.jacobson R) ⊔ M = ⊤ :=
    (Ideal.isMaximal_def.mp hM).2 _
      (lt_of_le_of_ne le_sup_right fun heq ↦ hnotle (heq ▸ le_sup_left))
  obtain ⟨j, hj, m, hm, hjm⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : (1 : S) ∈ _)
  have htop_le :
      (⊤ : Submodule R (S ⧸ M)) ≤ Ring.jacobson R • (⊤ : Submodule R (S ⧸ M)) := by
    intro v _
    obtain ⟨s, rfl⟩ := M.mkQ_surjective v
    have hsj : s * j ∈ Ideal.map R.subtype (Ring.jacobson R) := Ideal.mul_mem_left _ s hj
    have hv_eq : M.mkQ s = M.mkQ (s * j) := by
      have hs : s = s * j + s * m := by rw [← mul_add, hjm, mul_one]
      conv_lhs => rw [hs]
      rw [map_add]
      simp only [Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero M).mpr (Ideal.mul_mem_left _ s hm), add_zero]
    rw [hv_eq, ← B.sum_coord_mul (s * j), map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hsmul : M.mkQ ((B.coord (s * j) i : S) * B.basis i) =
        B.coord (s * j) i • M.mkQ (B.basis i) :=
      (M.mkQ.restrictScalars R).map_smul (B.coord (s * j) i) (B.basis i)
    rw [hsmul]
    exact Submodule.smul_mem_smul ((B.mem_map_jacobson_iff (s * j)).mp hsj i) Submodule.mem_top
  -- Step 2: `S / M` is finitely generated over `R`, so Nakayama yields `S / M = ⊥`, contradiction.
  have : Module.Finite R S := Module.Finite.equiv B.coordLinearEquiv.symm
  have : Module.Finite R (S ⧸ M) :=
    Module.Finite.of_surjective (M.mkQ.restrictScalars R) M.mkQ_surjective
  have hbot : (⊤ : Submodule R (S ⧸ M)) = ⊥ :=
    Submodule.FG.eq_bot_of_le_jacobson_smul Module.Finite.fg_top htop_le
  have h1M : (1 : S) ∈ M := by
    rw [← Submodule.Quotient.mk_eq_zero M]
    simpa using (hbot ▸ Submodule.mem_top : M.mkQ (1 : S) ∈ (⊥ : Submodule R (S ⧸ M)))
  exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)

/-- Combining Passman's Theorems 16.3 and 16.5: for any normalizing basis of `S` over `R`,
`J(S) ∩ R = J(R)`. -/
theorem jacobson_comap_eq (B : R.NormalizingBasis n) :
    (Ring.jacobson S).comap R.subtype = Ring.jacobson R :=
  le_antisymm B.jacobson_comap_le (Ideal.map_le_iff_le_comap.mp B.map_jacobson_le)

/-- Image of a maximal left ideal under a ring automorphism is maximal. -/
private theorem isMaximal_map_ringEquiv {A : Type*} [Ring A] (e : A ≃+* A) (K : Ideal A)
    [K.IsMaximal] : (K.map e).IsMaximal :=
  (Ideal.map_comap_of_equiv e).symm ▸ Ideal.comap_isMaximal_of_surjective _ e.symm.surjective

/-- For any left ideal `K` of `R`, `S ⧸ Ideal.map R.subtype K ≃ₗ[R] ∀ i, R ⧸ K.map (B.aut i)`. -/
private noncomputable def quotientMapEquiv (B : R.NormalizingBasis n) (K : Ideal R) :
    (S ⧸ Ideal.map R.subtype K) ≃ₗ[R] (∀ i : Fin n, R ⧸ K.map (B.aut i)) := by
  let L : Ideal S := Ideal.map R.subtype K
  let φ : S →ₗ[R] (∀ i : Fin n, R ⧸ K.map (B.aut i)) :=
    { toFun := fun s i ↦ Submodule.Quotient.mk (B.coord s i)
      map_add' := fun s t ↦ funext fun i ↦ by rw [B.coord_add]; rfl
      map_smul' := fun r s ↦ funext fun i ↦ by rw [B.coord_smul]; rfl }
  have hsurj : Function.Surjective φ := fun g ↦ by
    choose r hr using fun i ↦ Submodule.Quotient.mk_surjective _ (g i)
    refine ⟨∑ i, (r i : S) * B.basis i, funext fun i ↦ ?_⟩
    change Submodule.Quotient.mk (B.coord (∑ j, (r j : S) * B.basis j) i) = g i
    rw [B.coord_sum_mul, hr i]
  have hker : LinearMap.ker (L.mkQ.restrictScalars R) = LinearMap.ker φ := by
    ext s
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change L.mkQ s = 0 ↔ φ s = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, B.mem_ideal_map_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    change (B.aut i).symm (B.coord s i) ∈ K ↔
      (Submodule.Quotient.mk (B.coord s i) : R ⧸ K.map (B.aut i)) = 0
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_map_of_equiv (B.aut i)]
    exact ⟨fun h ↦ ⟨_, h, (B.aut i).apply_symm_apply _⟩,
      fun ⟨x, hx, h⟩ ↦ by rw [← h, RingEquiv.symm_apply_apply]; exact hx⟩
  exact (LinearMap.quotKerEquivOfSurjective (L.mkQ.restrictScalars R) L.mkQ_surjective).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective φ hsurj))

/-- For every maximal left ideal `K` of `R`, `(Ring.jacobson S) ^ n ≤ Ideal.map R.subtype K`. -/
private theorem jacobson_pow_le_ideal_map (B : R.NormalizingBasis n) (K : Ideal R)
    [K.IsMaximal] : (Ring.jacobson S) ^ n ≤ Ideal.map R.subtype K := by
  let L : Ideal S := Ideal.map R.subtype K
  let V := S ⧸ L
  -- Step 1: Bound the `S`-module length of `V = S ⧸ S K` by `length_R V = n`.
  have hlenR : Module.length R V = n := by
    rw [(B.quotientMapEquiv K).length_eq, Module.length_pi_of_fintype]
    have h1 : ∀ i : Fin n, Module.length R (R ⧸ K.map (B.aut i)) = 1 := fun i ↦ by
      have : IsSimpleModule R (R ⧸ K.map (B.aut i)) := isSimpleModule_iff_isCoatom.mpr
        (Ideal.isMaximal_def.mp (isMaximal_map_ringEquiv (B.aut i) K))
      exact Module.length_eq_one R _
    simp_rw [h1]
    simp
  have hlenS : Module.length S V ≤ n := by
    have hle := Submodule.length_le_length_restrictScalars R (⊤ : Submodule S V)
    rw [Module.length_top] at hle
    refine hle.trans_eq ?_
    change Module.length R (⊤ : Submodule R V) = n
    rw [Module.length_top, hlenR]
  -- Step 2: Apply finite-length Nakayama along `W k = J(S)^k • V` to show `W n = ⊥`.
  have hfinS : IsFiniteLength S V :=
    Module.length_ne_top_iff.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hlenS)
  have : IsNoetherian S V := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinS).1
  have : IsArtinian S V := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinS).2
  let W : ℕ → Submodule S V := fun k ↦ (Ring.jacobson S) ^ k • (⊤ : Submodule S V)
  have hW_succ : ∀ k : ℕ, W (k + 1) = Ring.jacobson S • W k := fun k ↦ by
    simp only [W, Ideal.IsTwoSided.pow_succ, Submodule.mul_smul]
  have hW_bound : ∀ k : ℕ, W k ≠ ⊥ → (k : ℕ∞) + Module.length S (W k) ≤ Module.length S V := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : W 0 = ⊤ := by
        dsimp [W]
        rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      rw [Nat.cast_zero, zero_add, h0, Module.length_top]
    | succ k ih =>
      intro hne
      have hne_prev : W k ≠ ⊥ := fun hbot ↦ hne (by rw [hW_succ, hbot, Submodule.smul_bot])
      have hlt : W (k + 1) < W k :=
        hW_succ k ▸ Submodule.FG.jacobson_smul_lt hne_prev (IsNoetherian.noetherian (W k))
      have hlen_le : Module.length S (W (k + 1)) + 1 ≤ Module.length S (W k) :=
        Order.add_one_le_of_lt (by
          rw [Module.length_submodule, Module.length_submodule]
          exact Submodule.height_strictMono hlt)
      calc ((k + 1 : ℕ) : ℕ∞) + Module.length S (W (k + 1))
          = (k : ℕ∞) + (Module.length S (W (k + 1)) + 1) := by push_cast; ac_rfl
        _ ≤ (k : ℕ∞) + Module.length S (W k) := by gcongr
        _ ≤ Module.length S V := ih hne_prev
  have hWn : W n = ⊥ := by
    by_contra hne
    have hpos : (1 : ℕ∞) ≤ Module.length S (W n) := by
      have : Nontrivial (W n) := Submodule.nontrivial_iff_ne_bot.mpr hne
      exact Order.one_le_iff_pos.mpr Module.length_pos
    have hcontra : (n : ℕ∞) + 1 ≤ (n : ℕ∞) :=
      calc (n : ℕ∞) + 1 ≤ (n : ℕ∞) + Module.length S (W n) := by gcongr
        _ ≤ Module.length S V := hW_bound n hne
        _ ≤ n := hlenS
    have hlt : (n : ℕ∞) < (n : ℕ∞) + 1 := by
      simpa using ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)
    exact (not_le_of_gt hlt) hcontra
  -- Step 3: Evaluate `J(S)^n` on `1 + L ∈ V` to obtain `J(S)^n ≤ L`.
  intro x hx
  have hx0 : x • L.mkQ (1 : S) = 0 := by
    have hmem : x • L.mkQ (1 : S) ∈ W n := Submodule.smul_mem_smul hx Submodule.mem_top
    rwa [hWn, Submodule.mem_bot] at hmem
  have hmk : L.mkQ x = 0 := by
    rwa [← L.mkQ.map_smul, smul_eq_mul, mul_one] at hx0
  exact (Submodule.Quotient.mk_eq_zero L).mp hmk

/-- **Passman's Theorem 16.3 (upper bound)**: if `S` has a normalizing basis of size `n` over `R`,
then `J(S)^n ≤ J(R) S`. -/
theorem jacobson_pow_le_map_jacobson (B : R.NormalizingBasis n) :
    (Ring.jacobson S) ^ n ≤ Ideal.map R.subtype (Ring.jacobson R) := by
  intro x hx
  rw [B.mem_ideal_map_iff]
  intro i
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  rintro (K : Ideal R) (hK : K.IsMaximal)
  exact (B.mem_ideal_map_iff K x).mp (B.jacobson_pow_le_ideal_map K hx) i

/-- If `S` has a normalizing basis of size `n` over a semiprimitive subring `R` (`J(R) = ⊥`),
then `J(S)^n = ⊥`. -/
theorem jacobson_pow_eq_bot (B : R.NormalizingBasis n) (hR : Ring.jacobson R = ⊥) :
    (Ring.jacobson S) ^ n = ⊥ := by
  rw [← le_bot_iff]
  simpa [hR] using B.jacobson_pow_le_map_jacobson

end NormalizingBasis

/-! ### 4. Ore Extension Base Change for Normalizing Bases -/

section OreExtension

variable {k S : Type*} [CommSemiring k] [Ring S] [Algebra k S]
variable (R : Subring S) (σ : S →ₐ[k] S) (δ : TauCeti.SigmaDerivation σ)

/-- Coefficients of a finite sum of Ore polynomials add coefficientwise. -/
private theorem coeff_finset_sum {ι : Type*} {σ : S →ₐ[k] S} {δ : TauCeti.SigmaDerivation σ}
    (s : Finset ι) (f : ι → TauCeti.OreExtension σ δ) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, TauCeti.OreExtension.coeff_add, ih]

/-- Coefficient formula for `TauCeti.OreExtension.ofFinsupp` of a `Finsupp.mapRange`. -/
private theorem coeff_ofFinsupp_mapRange {A B : Type*} [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] {σA : A →ₐ[k] A} {δA : TauCeti.SigmaDerivation σA}
    {σB : B →ₐ[k] B} {δB : TauCeti.SigmaDerivation σB}
    (p : TauCeti.OreExtension σA δA) (f : A → B) (hf0 : f 0 = 0) (m : ℕ) :
    (TauCeti.OreExtension.ofFinsupp (σ := σB) (δ := δB)
      (p.toFinsupp.mapRange f hf0)).coeff m = f (p.coeff m) := by
  rw [TauCeti.OreExtension.coeff_def, TauCeti.OreExtension.coeff_def]
  simp

private theorem oreCoeffSubring_mul_mem {R : Subring S} {σ : S →ₐ[k] S}
    {δ : TauCeti.SigmaDerivation σ} (hσ : ∀ r : R, σ r ∈ R) (hδ : ∀ r : R, δ r ∈ R)
    {p q : TauCeti.OreExtension σ δ} (hp : ∀ m : ℕ, p.coeff m ∈ R)
    (hq : ∀ m : ℕ, q.coeff m ∈ R) :
    ∀ m : ℕ, (p * q).coeff m ∈ R := by
  -- Step 1: Left multiplication by `X` and `X ^ d` preserves `R`-coefficients.
  have hX_mul : ∀ f : TauCeti.OreExtension σ δ, (∀ m, f.coeff m ∈ R) →
      ∀ m, (TauCeti.OreExtension.X * f).coeff m ∈ R := fun f hf m ↦ by
    cases m with
    | zero => rw [TauCeti.OreExtension.coeff_X_mul_zero]; exact hδ ⟨f.coeff 0, hf 0⟩
    | succ m =>
        rw [TauCeti.OreExtension.coeff_X_mul_succ]
        exact R.add_mem (hσ ⟨f.coeff m, hf m⟩) (hδ ⟨f.coeff (m + 1), hf (m + 1)⟩)
  have hX_pow : ∀ (d : ℕ) (f : TauCeti.OreExtension σ δ), (∀ m, f.coeff m ∈ R) →
      ∀ m, ((TauCeti.OreExtension.X : TauCeti.OreExtension σ δ) ^ d * f).coeff m ∈ R := by
    intro d
    induction d with
    | zero => intro f hf m; simpa using hf m
    | succ d ih => intro f hf m; rw [pow_succ', mul_assoc]; exact hX_mul _ (ih f hf) m
  -- Step 2: Induct on `p` by Ore monomials `a * X ^ d`.
  induction p using TauCeti.OreExtension.induction_on with
  | zero => intro m; simp
  | add d a p hd _ ih =>
    have hp0 : p.coeff d = 0 := by
      simpa [TauCeti.OreExtension.coeff_def] using Finsupp.notMem_support_iff.mp hd
    have hp_mem : ∀ m, p.coeff m ∈ R := fun m ↦ by
      by_cases hmd : m = d
      · subst hmd; rw [hp0]; exact R.zero_mem
      · have h := hp m
        rw [TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.coeff_monomial] at h
        simp only [Ne.symm hmd, ite_false, zero_add] at h
        exact h
    have ha_mem : a ∈ R := by
      have h := hp d
      rw [TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.coeff_monomial] at h
      simpa [hp0] using h
    intro m
    rw [add_mul, TauCeti.OreExtension.coeff_add, ← TauCeti.OreExtension.C_mul_X_pow_eq_monomial,
      mul_assoc, TauCeti.OreExtension.coeff_C_mul]
    exact R.add_mem (R.mul_mem ha_mem (hX_pow d q hq m)) (ih hp_mem m)

/-- The subring of `TauCeti.OreExtension σ δ` consisting of Ore polynomials whose coefficients all
lie in a `(σ, δ)`-invariant subring `R ≤ S`. -/
def oreCoeffSubring (hσ : ∀ r : R, σ r ∈ R) (hδ : ∀ r : R, δ r ∈ R) :
    Subring (TauCeti.OreExtension σ δ) where
  carrier := { p | ∀ m : ℕ, p.coeff m ∈ R }
  zero_mem' m := by simp
  one_mem' m := by
    rw [← TauCeti.OreExtension.C_one, TauCeti.OreExtension.coeff_C]
    split_ifs <;> [exact R.one_mem; exact R.zero_mem]
  add_mem' hp hq m := by rw [TauCeti.OreExtension.coeff_add]; exact R.add_mem (hp m) (hq m)
  neg_mem' hp m := by rw [TauCeti.OreExtension.coeff_neg]; exact R.neg_mem (hp m)
  mul_mem' := oreCoeffSubring_mul_mem hσ hδ

@[simp]
theorem mem_oreCoeffSubring {hσ : ∀ r : R, σ r ∈ R} {hδ : ∀ r : R, δ r ∈ R}
    {p : TauCeti.OreExtension σ δ} :
    p ∈ R.oreCoeffSubring σ δ hσ hδ ↔ ∀ m : ℕ, p.coeff m ∈ R :=
  Iff.rfl

/-- Right multiplication by `C b` commutes with `X` and acts coefficientwise when `σ b = b` and
`δ b = 0`. -/
private theorem coeff_mul_C_of_fixed {b : S} (hσb : σ b = b) (hδb : δ b = 0)
    (p : TauCeti.OreExtension σ δ) (m : ℕ) :
    (p * TauCeti.OreExtension.C b).coeff m = p.coeff m * b := by
  have hXb : (TauCeti.OreExtension.X : TauCeti.OreExtension σ δ) * TauCeti.OreExtension.C b =
      TauCeti.OreExtension.C b * TauCeti.OreExtension.X := by
    rw [TauCeti.OreExtension.X_mul_C, hσb, hδb, map_zero, add_zero]
  have hXpow : ∀ d : ℕ,
      (TauCeti.OreExtension.X : TauCeti.OreExtension σ δ) ^ d * TauCeti.OreExtension.C b =
      TauCeti.OreExtension.C b * (TauCeti.OreExtension.X : TauCeti.OreExtension σ δ) ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ, mul_assoc, hXb, ← mul_assoc, ih, mul_assoc]
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add d a p _ _ ih =>
    have hmon : TauCeti.OreExtension.monomial (σ := σ) (δ := δ) d a *
        TauCeti.OreExtension.C b = TauCeti.OreExtension.monomial d (a * b) := by
      rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, hXpow d, ← mul_assoc,
        ← TauCeti.OreExtension.C_mul, TauCeti.OreExtension.C_mul_X_pow_eq_monomial]
    rw [add_mul, TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.coeff_add, ih, hmon,
      TauCeti.OreExtension.coeff_monomial, TauCeti.OreExtension.coeff_monomial]
    split_ifs <;> simp [add_mul]

/-- Apply a ring automorphism `e : R ≃+* R` coefficientwise to elements of
`R.oreCoeffSubring σ δ hσ hδ`. -/
private noncomputable def oreMapCoeff {R : Subring S} {σ : S →ₐ[k] S}
    {δ : TauCeti.SigmaDerivation σ} {hσ : ∀ r : R, σ r ∈ R} {hδ : ∀ r : R, δ r ∈ R}
    (e : R ≃+* R) (p : R.oreCoeffSubring σ δ hσ hδ) : R.oreCoeffSubring σ δ hσ hδ := by
  classical
  refine ⟨TauCeti.OreExtension.ofFinsupp (p.1.toFinsupp.mapRange
      (fun s ↦ if h : s ∈ R then (e ⟨s, h⟩ : S) else 0) (by simp [R.zero_mem])), fun m ↦ ?_⟩
  rw [coeff_ofFinsupp_mapRange]
  simp only [p.2 m, ↓reduceDIte]
  exact (e ⟨p.1.coeff m, p.2 m⟩).2

private theorem oreMapCoeff_coeff {R : Subring S} {σ : S →ₐ[k] S}
    {δ : TauCeti.SigmaDerivation σ} {hσ : ∀ r : R, σ r ∈ R} {hδ : ∀ r : R, δ r ∈ R}
    (e : R ≃+* R) (p : R.oreCoeffSubring σ δ hσ hδ) (m : ℕ) :
    (oreMapCoeff e p : TauCeti.OreExtension σ δ).coeff m = (e ⟨p.1.coeff m, p.2 m⟩ : S) := by
  classical
  dsimp only [oreMapCoeff]
  rw [coeff_ofFinsupp_mapRange]
  simp only [p.2 m, ↓reduceDIte]

/-- Lift a basis automorphism `B.aut i : R ≃+* R` to an automorphism of
`R.oreCoeffSubring σ δ hσ hδ` intertwining left multiplication by `C (B.basis i)`. -/
private noncomputable def oreExtensionAut {R : Subring S} {n : ℕ}
    (B : R.NormalizingBasis n) {σ : S →ₐ[k] S} {δ : TauCeti.SigmaDerivation σ}
    {hσ : ∀ r : R, σ r ∈ R} {hδ : ∀ r : R, δ r ∈ R}
    (hσB : ∀ i : Fin n, σ (B.basis i) = B.basis i)
    (hδB : ∀ i : Fin n, δ (B.basis i) = 0) (i : Fin n) :
    R.oreCoeffSubring σ δ hσ hδ ≃+* R.oreCoeffSubring σ δ hσ hδ :=
  let O := R.oreCoeffSubring σ δ hσ hδ
  let hC_mul_map : ∀ p : O,
      TauCeti.OreExtension.C (B.basis i) * (p : TauCeti.OreExtension σ δ) =
      (oreMapCoeff (B.aut i) p : TauCeti.OreExtension σ δ) *
        TauCeti.OreExtension.C (B.basis i) := fun p ↦ by
    ext m
    rw [TauCeti.OreExtension.coeff_C_mul, coeff_mul_C_of_fixed σ δ (hσB i) (hδB i),
      oreMapCoeff_coeff]
    exact B.norm_mul i ⟨p.1.coeff m, p.2 m⟩
  let hmul_C_inj : ∀ p q : O,
      (p : TauCeti.OreExtension σ δ) * TauCeti.OreExtension.C (B.basis i) =
      (q : TauCeti.OreExtension σ δ) * TauCeti.OreExtension.C (B.basis i) → p = q :=
    fun p q h ↦ by
      apply Subtype.ext
      ext m
      have hm := congrArg (fun f ↦ f.coeff m) h
      rw [coeff_mul_C_of_fixed σ δ (hσB i) (hδB i),
        coeff_mul_C_of_fixed σ δ (hσB i) (hδB i)] at hm
      let a : R := ⟨p.1.coeff m, p.2 m⟩
      let b : R := ⟨q.1.coeff m, q.2 m⟩
      have hm' : (a : S) * B.basis i = (b : S) * B.basis i := hm
      have hc := congrArg (fun x ↦ B.coord x i) hm'
      simp only [B.coord_coe_mul_basis, ↓reduceIte] at hc
      exact congrArg Subtype.val hc
  { toFun := oreMapCoeff (B.aut i)
    invFun := oreMapCoeff (B.aut i).symm
    left_inv := fun p ↦ by
      apply Subtype.ext; ext m; rw [oreMapCoeff_coeff]
      have hsub : (⟨(oreMapCoeff (B.aut i) p).1.coeff m, (oreMapCoeff (B.aut i) p).2 m⟩ : R) =
          B.aut i ⟨p.1.coeff m, p.2 m⟩ := Subtype.ext (oreMapCoeff_coeff (B.aut i) p m)
      rw [hsub, RingEquiv.symm_apply_apply]
    right_inv := fun p ↦ by
      apply Subtype.ext; ext m; rw [oreMapCoeff_coeff]
      have hsub :
          (⟨(oreMapCoeff (B.aut i).symm p).1.coeff m,
            (oreMapCoeff (B.aut i).symm p).2 m⟩ : R) =
          (B.aut i).symm ⟨p.1.coeff m, p.2 m⟩ :=
        Subtype.ext (oreMapCoeff_coeff (B.aut i).symm p m)
      rw [hsub, RingEquiv.apply_symm_apply]
    map_add' := fun p q ↦ by
      apply Subtype.ext; ext m; rw [oreMapCoeff_coeff]
      have hrhs : (oreMapCoeff (B.aut i) p + oreMapCoeff (B.aut i) q : O).1.coeff m =
          (oreMapCoeff (B.aut i) p).1.coeff m + (oreMapCoeff (B.aut i) q).1.coeff m :=
        TauCeti.OreExtension.coeff_add _ _ m
      rw [hrhs, oreMapCoeff_coeff, oreMapCoeff_coeff]
      have hsub : (⟨(p + q : O).1.coeff m, (p + q : O).2 m⟩ : R) =
          ⟨p.1.coeff m, p.2 m⟩ + ⟨q.1.coeff m, q.2 m⟩ :=
        Subtype.ext (TauCeti.OreExtension.coeff_add p.1 q.1 m)
      rw [hsub, map_add]
      rfl
    map_mul' := fun p q ↦ hmul_C_inj _ _ <| by
      calc (oreMapCoeff (B.aut i) (p * q) : TauCeti.OreExtension σ δ) *
            TauCeti.OreExtension.C (B.basis i)
          = TauCeti.OreExtension.C (B.basis i) * (p.1 * q.1) := (hC_mul_map (p * q)).symm
        _ = ((oreMapCoeff (B.aut i) p).1 * TauCeti.OreExtension.C (B.basis i)) * q.1 := by
              rw [← mul_assoc, hC_mul_map p]
        _ = ((oreMapCoeff (B.aut i) p * oreMapCoeff (B.aut i) q : O) :
              TauCeti.OreExtension σ δ) * TauCeti.OreExtension.C (B.basis i) := by
              rw [mul_assoc, hC_mul_map q, ← mul_assoc]; rfl }

/-- Base change of a normalizing basis to an Ore extension: if `B` is a normalizing basis of `S`
over `R` whose basis elements are fixed by `σ` and annihilated by `δ`, then `{C (B.basis i)}` is
a normalizing basis of `TauCeti.OreExtension σ δ` over `R.oreCoeffSubring σ δ hσ hδ` of size
`n`. -/
noncomputable def NormalizingBasis.oreExtension {R : Subring S} {n : ℕ}
    (B : R.NormalizingBasis n) (σ : S →ₐ[k] S) (δ : TauCeti.SigmaDerivation σ)
    (hσ : ∀ r : R, σ r ∈ R) (hδ : ∀ r : R, δ r ∈ R)
    (hσB : ∀ i : Fin n, σ (B.basis i) = B.basis i)
    (hδB : ∀ i : Fin n, δ (B.basis i) = 0) :
    (R.oreCoeffSubring σ δ hσ hδ).NormalizingBasis n where
  basis := fun i ↦ TauCeti.OreExtension.C (B.basis i)
  aut := oreExtensionAut B hσB hδB
  has_one := ⟨B.oneIndex, by rw [B.basis_oneIndex, TauCeti.OreExtension.C_one]⟩
  norm_mul := fun i p ↦ by
    ext m
    rw [TauCeti.OreExtension.coeff_C_mul, coeff_mul_C_of_fixed σ δ (hσB i) (hδB i)]
    exact (B.norm_mul i ⟨p.1.coeff m, p.2 m⟩).trans
      (congrArg (· * B.basis i) (oreMapCoeff_coeff (B.aut i) p m).symm)
  existsUnique_repr := fun p ↦ by
    let O := R.oreCoeffSubring σ δ hσ hδ
    let c : Fin n → O := fun i ↦
      ⟨TauCeti.OreExtension.ofFinsupp
          (p.toFinsupp.mapRange (fun s ↦ (B.coord s i : S)) (by simp)),
        fun m ↦ by rw [coeff_ofFinsupp_mapRange]; exact (B.coord (p.coeff m) i).2⟩
    refine ⟨c, ?_, ?_⟩
    · -- Step 1: Verify `∑ i, c i * C (B.basis i) = p` coefficientwise.
      ext m
      rw [coeff_finset_sum]
      have hterm : ∀ i : Fin n,
          ((c i : TauCeti.OreExtension σ δ) * TauCeti.OreExtension.C (B.basis i)).coeff m =
            (B.coord (p.coeff m) i : S) * B.basis i := fun i ↦ by
        rw [coeff_mul_C_of_fixed σ δ (hσB i) (hδB i)]
        exact congrArg (· * B.basis i) (coeff_ofFinsupp_mapRange p _ (by simp) m)
      simp_rw [hterm]
      exact (B.sum_coord_mul (p.coeff m)).symm
    · -- Step 2: Deduce uniqueness coefficientwise from uniqueness in `B`.
      intro c' hc'
      funext i
      apply Subtype.ext
      ext m
      have hm := congrArg (fun f ↦ f.coeff m) hc'
      rw [coeff_finset_sum] at hm
      let d : Fin n → R := fun j ↦ ⟨(c' j).1.coeff m, (c' j).2 m⟩
      have hm' : p.coeff m = ∑ j : Fin n, (d j : S) * B.basis j := by
        rw [hm]
        exact Finset.sum_congr rfl fun j _ ↦ coeff_mul_C_of_fixed σ δ (hσB j) (hδB j) (c' j).1 m
      rw [show (c i).1.coeff m = (B.coord (p.coeff m) i : S) from
        coeff_ofFinsupp_mapRange p _ (by simp) m]
      exact (congrArg Subtype.val (congrFun (B.coord_unique hm') i)).symm

/-- The `i`-th basis element of `B.oreExtension` is `TauCeti.OreExtension.C (B.basis i)`. -/
@[simp]
theorem NormalizingBasis.oreExtension_basis {R : Subring S} {n : ℕ}
    (B : R.NormalizingBasis n) (σ : S →ₐ[k] S) (δ : TauCeti.SigmaDerivation σ)
    (hσ : ∀ r : R, σ r ∈ R) (hδ : ∀ r : R, δ r ∈ R)
    (hσB : ∀ i : Fin n, σ (B.basis i) = B.basis i)
    (hδB : ∀ i : Fin n, δ (B.basis i) = 0) (i : Fin n) :
    (B.oreExtension σ δ hσ hδ hσB hδB).basis i = TauCeti.OreExtension.C (B.basis i) :=
  (rfl)

end OreExtension

end Subring

namespace Subalgebra

private theorem coeff_mapAlgHom_subalgebra {k S : Type*} [CommRing k] [Ring S] [Algebra k S]
    (R : Subalgebra k S) {σ : S →ₐ[k] S} {δ : TauCeti.SigmaDerivation σ}
    {σR : R →ₐ[k] R} {δR : TauCeti.SigmaDerivation σR}
    (hσ : ∀ r : R, R.val (σR r) = σ (R.val r)) (hδ : ∀ r : R, R.val (δR r) = δ (R.val r))
    (p : TauCeti.OreExtension σR δR) (m : ℕ) :
    (TauCeti.OreExtension.mapAlgHom R.val hσ hδ p).coeff m = (p.coeff m : S) := by
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add d a p _ _ ih =>
    rw [map_add, TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.coeff_add, ih,
      TauCeti.OreExtension.mapAlgHom_monomial, TauCeti.OreExtension.coeff_monomial,
      TauCeti.OreExtension.coeff_monomial]
    split_ifs <;> simp

/-- For a `k`-subalgebra `R` of `S` equipped with an intertwining skew derivation `(σR, δR)`
restricting `(σ, δ)`, `TauCeti.OreExtension σR δR` is canonically ring-isomorphic to
`R.toSubring.oreCoeffSubring σ δ _ _`. -/
noncomputable def oreExtensionEquiv {k S : Type*} [CommRing k] [Ring S] [Algebra k S]
    (R : Subalgebra k S) {σ : S →ₐ[k] S} {δ : TauCeti.SigmaDerivation σ}
    {σR : R →ₐ[k] R} {δR : TauCeti.SigmaDerivation σR}
    (hσ : ∀ r : R, (σR r : S) = σ r) (hδ : ∀ r : R, (δR r : S) = δ r) :
    TauCeti.OreExtension σR δR ≃+*
      R.toSubring.oreCoeffSubring σ δ
        (fun r ↦ hσ ⟨r.1, r.2⟩ ▸ (σR ⟨r.1, r.2⟩).2)
        (fun r ↦ hδ ⟨r.1, r.2⟩ ▸ (δR ⟨r.1, r.2⟩).2) := by
  classical
  have hσ' : ∀ r : R, R.val (σR r) = σ (R.val r) := hσ
  have hδ' : ∀ r : R, R.val (δR r) = δ (R.val r) := hδ
  let f : TauCeti.OreExtension σR δR →ₐ[k] TauCeti.OreExtension σ δ :=
    TauCeti.OreExtension.mapAlgHom R.val hσ' hδ'
  let O := R.toSubring.oreCoeffSubring σ δ
    (fun r ↦ hσ ⟨r.1, r.2⟩ ▸ (σR ⟨r.1, r.2⟩).2)
    (fun r ↦ hδ ⟨r.1, r.2⟩ ▸ (δR ⟨r.1, r.2⟩).2)
  let toO : TauCeti.OreExtension σR δR →+* O :=
    f.toRingHom.codRestrict O fun p m ↦ by
      change (f p).coeff m ∈ R
      rw [coeff_mapAlgHom_subalgebra]
      exact (p.coeff m).2
  let invO : O → TauCeti.OreExtension σR δR := fun p ↦
    TauCeti.OreExtension.ofFinsupp
      (p.1.toFinsupp.mapRange (fun s ↦ if h : s ∈ R then ⟨s, h⟩ else 0)
        (by simp [R.zero_mem]; rfl))
  refine RingEquiv.ofBijective toO ⟨fun p q h ↦ ?_, fun p ↦ ⟨invO p, ?_⟩⟩
  · ext m
    have hm := congrArg (fun x : O ↦ x.1.coeff m) h
    change (f p).coeff m = (f q).coeff m at hm
    rwa [coeff_mapAlgHom_subalgebra, coeff_mapAlgHom_subalgebra] at hm
  · apply Subtype.ext; ext m
    change (f (invO p)).coeff m = p.1.coeff m
    rw [coeff_mapAlgHom_subalgebra, TauCeti.OreExtension.coeff_def]
    simp only [invO, Finsupp.mapRange_apply, ← TauCeti.OreExtension.coeff_def,
      show p.1.coeff m ∈ R from p.2 m, ↓reduceDIte]

/-- Coefficient evaluation of `Subalgebra.oreExtensionEquiv`. -/
@[simp]
theorem oreExtensionEquiv_apply_coeff {k S : Type*} [CommRing k] [Ring S] [Algebra k S]
    (R : Subalgebra k S) {σ : S →ₐ[k] S} {δ : TauCeti.SigmaDerivation σ}
    {σR : R →ₐ[k] R} {δR : TauCeti.SigmaDerivation σR}
    (hσ : ∀ r : R, (σR r : S) = σ r) (hδ : ∀ r : R, (δR r : S) = δ r)
    (p : TauCeti.OreExtension σR δR) (m : ℕ) :
    ((R.oreExtensionEquiv hσ hδ p : TauCeti.OreExtension σ δ)).coeff m = (p.coeff m : S) := by
  have hσ' : ∀ r : R, R.val (σR r) = σ (R.val r) := hσ
  have hδ' : ∀ r : R, R.val (δR r) = δ (R.val r) := hδ
  have h : (R.oreExtensionEquiv hσ hδ p : TauCeti.OreExtension σ δ) =
      TauCeti.OreExtension.mapAlgHom R.val hσ' hδ' p := by
    simp only [oreExtensionEquiv, RingEquiv.ofBijective_apply, RingHom.codRestrict_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [h, coeff_mapAlgHom_subalgebra]

end Subalgebra

/-! ### 5. Concrete Witnesses and Sharpness -/

namespace GaussianInt

/-- The Gaussian integers `ℤ[i]` admit a normalizing basis `{1, i}` of size `2` over `ℤ = ⊥`. -/
def intNormalizingBasis : (⊥ : Subring GaussianInt).NormalizingBasis 2 where
  basis := ![1, Zsqrtd.sqrtd]
  aut := fun _ ↦ RingEquiv.refl _
  has_one := ⟨0, rfl⟩
  norm_mul := fun _ _ ↦ mul_comm _ _
  existsUnique_repr := fun z ↦ by
    refine ⟨![⟨(z.re : GaussianInt), intCast_mem _ _⟩,
      ⟨(z.im : GaussianInt), intCast_mem _ _⟩], ?_, ?_⟩
    · dsimp only; rw [Fin.sum_univ_two]; ext <;> simp
    · intro c hc
      rw [Fin.sum_univ_two] at hc
      have him_bot : ∀ r : (⊥ : Subring GaussianInt), (r : GaussianInt).im = 0 := fun r ↦ by
        obtain ⟨k, hk⟩ := (Subring.mem_bot (R := GaussianInt)).mp r.2
        rw [← hk]
        simp
      have hre : z.re = (c 0 : GaussianInt).re := by
        simpa [him_bot (c 0), him_bot (c 1)] using congrArg Zsqrtd.re hc
      have him : z.im = (c 1 : GaussianInt).re := by
        simpa [him_bot (c 0), him_bot (c 1)] using congrArg Zsqrtd.im hc
      funext i
      fin_cases i
      · apply Subtype.ext; ext <;> simp [hre, him_bot (c 0)]
      · apply Subtype.ext; ext <;> simp [him, him_bot (c 1)]

/-- Concrete witness for Passman's Theorems 16.3 and 16.5 on `ℤ ⊂ ℤ[i]`: `J(ℤ[i]) ∩ ℤ = J(ℤ)`. -/
theorem jacobson_comap_int_eq :
    (Ring.jacobson GaussianInt).comap (⊥ : Subring GaussianInt).subtype =
      Ring.jacobson (⊥ : Subring GaussianInt) := intNormalizingBasis.jacobson_comap_eq

/-- Concrete witness for Passman's Theorem 16.3 on `ℤ ⊂ ℤ[i]`: `J(ℤ[i])^2 ≤ J(ℤ) · ℤ[i]`. -/
theorem jacobson_pow_two_le_map_int :
    (Ring.jacobson GaussianInt) ^ 2 ≤
      Ideal.map (⊥ : Subring GaussianInt).subtype (Ring.jacobson (⊥ : Subring GaussianInt)) :=
  intNormalizingBasis.jacobson_pow_le_map_jacobson

end GaussianInt

namespace TrivSqZeroExt

/-- Over any commutative ring `A`, `TrivSqZeroExt A A` admits a normalizing basis `{1, inr 1}` of
size `2` over `(TrivSqZeroExt.inlHom A A).range`. -/
def dualNormalizingBasis (A : Type*) [CommRing A] :
    (TrivSqZeroExt.inlHom A A).range.NormalizingBasis 2 where
  basis := ![1, TrivSqZeroExt.inr 1]
  aut := fun _ ↦ RingEquiv.refl _
  has_one := ⟨0, rfl⟩
  norm_mul := fun _ _ ↦ mul_comm _ _
  existsUnique_repr := fun x ↦ by
    refine ⟨![⟨TrivSqZeroExt.inlHom A A x.fst, ⟨x.fst, rfl⟩⟩,
      ⟨TrivSqZeroExt.inlHom A A x.snd, ⟨x.snd, rfl⟩⟩], ?_, ?_⟩
    · dsimp only; rw [Fin.sum_univ_two]; ext <;> simp
    · intro c hc
      rw [Fin.sum_univ_two] at hc
      obtain ⟨a0, ha0⟩ := (c 0).2
      obtain ⟨a1, ha1⟩ := (c 1).2
      have hfst : x.fst = a0 := by simpa [← ha0, ← ha1] using congrArg TrivSqZeroExt.fst hc
      have hsnd : x.snd = a1 := by simpa [← ha0, ← ha1] using congrArg TrivSqZeroExt.snd hc
      funext i
      fin_cases i
      · exact Subtype.ext (by simp [← ha0, hfst])
      · exact Subtype.ext (by simp [← ha1, hsnd])

/-- Passman's Theorem 16.3 on `TrivSqZeroExt A A`: `J(A[ε]/(ε²))^2 ≤ J(A) · A[ε]/(ε²)`. -/
theorem jacobson_pow_two_le_map_inl (A : Type*) [CommRing A] :
    (Ring.jacobson (TrivSqZeroExt A A)) ^ 2 ≤
      Ideal.map (TrivSqZeroExt.inlHom A A).range.subtype
        (Ring.jacobson (TrivSqZeroExt.inlHom A A).range) :=
  (dualNormalizingBasis A).jacobson_pow_le_map_jacobson

/-- Sharpness witness for Passman's Theorem 16.3 at `n = 2`: in `ℤ[ε]/(ε²)`, `ε` lies in
`J(ℤ[ε]/(ε²))` but not in `J(ℤ) · ℤ[ε]/(ε²) = 0`, while `J(ℤ[ε]/(ε²))^2 = 0`. -/
theorem inr_one_mem_jacobson_not_mem_map_int :
    TrivSqZeroExt.inr (1 : ℤ) ∈ Ring.jacobson (TrivSqZeroExt ℤ ℤ) ∧
      TrivSqZeroExt.inr (1 : ℤ) ∉
        Ideal.map (TrivSqZeroExt.inlHom ℤ ℤ).range.subtype
          (Ring.jacobson (TrivSqZeroExt.inlHom ℤ ℤ).range) ∧
      (Ring.jacobson (TrivSqZeroExt ℤ ℤ)) ^ 2 = ⊥ := by
  have hJ_int : Ring.jacobson (TrivSqZeroExt.inlHom ℤ ℤ).range = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro r hr
    obtain ⟨k, hk⟩ := r.2
    have h1 := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hr 1
    have h2 := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hr (-1)
    have hk1 : IsUnit (1 + k) := by
      have : IsUnit (TrivSqZeroExt.fst (1 + 1 * r : TrivSqZeroExt ℤ ℤ)) :=
        (h1.map (TrivSqZeroExt.inlHom ℤ ℤ).range.subtype).map (TrivSqZeroExt.fstHom ℤ ℤ ℤ)
      simpa [← hk] using this
    have hk2 : IsUnit (1 - k) := by
      have : IsUnit (TrivSqZeroExt.fst (1 + (-1) * r : TrivSqZeroExt ℤ ℤ)) :=
        (h2.map (TrivSqZeroExt.inlHom ℤ ℤ).range.subtype).map (TrivSqZeroExt.fstHom ℤ ℤ ℤ)
      simpa [← hk, sub_eq_add_neg] using this
    have hk0 : k = 0 := by
      rcases Int.isUnit_iff.mp hk1 with h | h <;>
        rcases Int.isUnit_iff.mp hk2 with h' | h' <;> omega
    exact Subtype.ext (by simp [← hk, hk0])
  refine ⟨?_, ?_, (dualNormalizingBasis ℤ).jacobson_pow_eq_bot hJ_int⟩
  · refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ⟨2, ?_⟩
    ext <;> simp [pow_two]
  · rw [hJ_int, Ideal.map_bot, Submodule.mem_bot]
    exact fun h ↦ one_ne_zero (by simpa using congrArg TrivSqZeroExt.snd h : (1 : ℤ) = 0)

end TrivSqZeroExt
