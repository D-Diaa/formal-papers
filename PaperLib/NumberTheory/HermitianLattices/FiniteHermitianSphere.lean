module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Quadratic Frobenius Involutions, Norm Fibers, and Finite Hermitian Spheres

This module develops the finite-field algebra of quadratic Frobenius involutions `σ : E ≃+* E`
(`σ x = x ^ q` on a finite field `E` of cardinality `q ^ 2`, `2 ≤ q`), explicit `0`-axiom witness
fields in characteristic `2`, characteristic `3`, and general prime-power order, and the exact
point counts of finite Hermitian level sets, isotropic cones, and unit Hermitian spheres.

Following R. Steinberg, *Endomorphisms of Linear Algebraic Groups* (1968), B. H. Gross,
*On the motive of a reductive group*, Invent. Math. **130** (1997), 287--313, Section 2, and
L. C. Grove, *Classical Groups and Geometric Algebra*, Amer. Math. Soc. (2002), Chapters 10--11:

* **Quadratic Frobenius involutions (`IsFrobeniusInvolution`)**: from `σ x = x ^ q` and
  `Nat.card E = q ^ 2` alone, we deduce `σ (σ x) = x`, prove via polynomial root bounds and the
  cyclic unit group `Eˣ` of order `(q - 1) * (q + 1)` that `fixedSet σ` has exact cardinality `q`,
  prove surjectivity of `hermTrace σ x = x + σ x` onto `fixedSet σ` in all characteristics
  (including characteristic `2`), and prove surjectivity of `hermNorm σ x = x * σ x` onto
  `fixedSet σ` with fiber cardinality `q + 1` on `fixedSet σ \ {0}` and `1` at `0`.
* **Concrete `0`-axiom Frobenius witnesses**: `QuadFieldF4` (`q = 2`, characteristic `2`),
  `QuadFieldF9` (`q = 3`, characteristic `3`), and `galoisFrobeniusEquiv p k` on
  `GaloisField p (2 * k)` (`q = p ^ k` for `k ≠ 0`).
* **Standard Hermitian form, conjugate transpose, and sphere/cone counts**: exact recursive and
  closed-form cardinalities for `hermitianLevelSet σ n c`, `isotropicCone σ n`, and
  `unitHermitianSphere σ n` (`q ^ (n - 1) * (q ^ n - (-1) ^ n)` for `1 ≤ n`), together with concrete
  low-dimensional sphere and cone evaluations over `QuadFieldF4` and `QuadFieldF9`.

## Main declarations

* Frobenius involutions, fixed subfields, trace & norm fibers:
  `NumberTheory.HermitianLattices.IsFrobeniusInvolution`,
  `NumberTheory.HermitianLattices.fixedSet`,
  `NumberTheory.HermitianLattices.fixedSubfield`,
  `NumberTheory.HermitianLattices.hermNorm`,
  `NumberTheory.HermitianLattices.hermNormUnits`,
  `NumberTheory.HermitianLattices.hermTrace`,
  `NumberTheory.HermitianLattices.card_fixedSet`,
  `NumberTheory.HermitianLattices.hermTrace_surjective_fixedSet`,
  `NumberTheory.HermitianLattices.exists_hermNorm_eq_of_mem_fixedSet`,
  `NumberTheory.HermitianLattices.card_hermNorm_fiber_ne_zero`,
  `NumberTheory.HermitianLattices.card_hermNorm_fiber_zero`.
* Concrete quadratic Frobenius witnesses:
  `NumberTheory.HermitianLattices.QuadFieldF4`,
  `NumberTheory.HermitianLattices.sigmaF4`,
  `NumberTheory.HermitianLattices.QuadFieldF9`,
  `NumberTheory.HermitianLattices.sigmaF9`,
  `NumberTheory.HermitianLattices.galoisFrobeniusEquiv`.
* Standard Hermitian form & sphere/cone counts:
  `NumberTheory.HermitianLattices.stdHermitianForm`,
  `NumberTheory.HermitianLattices.conjTransposeMat`,
  `NumberTheory.HermitianLattices.hermitianLevelSet`,
  `NumberTheory.HermitianLattices.unitHermitianSphere`,
  `NumberTheory.HermitianLattices.isotropicCone`,
  `NumberTheory.HermitianLattices.card_hermitianLevelSet_succ`,
  `NumberTheory.HermitianLattices.card_isotropicCone`,
  `NumberTheory.HermitianLattices.card_unitHermitianSphere`,
  `NumberTheory.HermitianLattices.card_isotropicCone_add_mul_card_unitHermitianSphere`.
-/

@[expose] public section

namespace NumberTheory.HermitianLattices

/-! ### Part 1: Quadratic Frobenius involutions, fixed subfields, trace, and norm fibers -/

/-- Typeclass asserting that `σ : E ≃+* E` is the `q`-power quadratic Frobenius automorphism on a
finite field `E` of cardinality `q ^ 2` with `2 ≤ q` (`\label{def:hl-frobenius-involution}`). -/
class IsFrobeniusInvolution {E : Type*} [Field E] [Finite E]
    (σ : E ≃+* E) (q : outParam ℕ) : Prop where
  two_le : 2 ≤ q
  natCard_eq : Nat.card E = q ^ 2
  apply_eq : ∀ x : E, σ x = x ^ q

section FrobeniusBasics

variable {E : Type*} [Field E]

/-- Fixed subset `{x : E | σ x = x}` of `σ : E ≃+* E` (`\label{def:hl-frobenius-involution}`). -/
def fixedSet (σ : E ≃+* E) : Set E :=
  {x : E | σ x = x}

@[scoped simp]
theorem mem_fixedSet_iff (σ : E ≃+* E) {x : E} : x ∈ fixedSet σ ↔ σ x = x :=
  Iff.rfl

theorem zero_mem_fixedSet (σ : E ≃+* E) : (0 : E) ∈ fixedSet σ :=
  map_zero σ

theorem one_mem_fixedSet (σ : E ≃+* E) : (1 : E) ∈ fixedSet σ :=
  map_one σ

theorem add_mem_fixedSet (σ : E ≃+* E) {x y : E} (hx : x ∈ fixedSet σ) (hy : y ∈ fixedSet σ) :
    x + y ∈ fixedSet σ := by
  change σ (x + y) = x + y
  rw [map_add, hx, hy]

theorem neg_mem_fixedSet (σ : E ≃+* E) {x : E} (hx : x ∈ fixedSet σ) : -x ∈ fixedSet σ := by
  change σ (-x) = -x
  rw [map_neg, hx]

theorem sub_mem_fixedSet (σ : E ≃+* E) {x y : E} (hx : x ∈ fixedSet σ) (hy : y ∈ fixedSet σ) :
    x - y ∈ fixedSet σ := by
  change σ (x - y) = x - y
  rw [map_sub, hx, hy]

theorem mul_mem_fixedSet (σ : E ≃+* E) {x y : E} (hx : x ∈ fixedSet σ) (hy : y ∈ fixedSet σ) :
    x * y ∈ fixedSet σ := by
  change σ (x * y) = x * y
  rw [map_mul, hx, hy]

theorem inv_mem_fixedSet (σ : E ≃+* E) {x : E} (hx : x ∈ fixedSet σ) : x⁻¹ ∈ fixedSet σ := by
  change σ x⁻¹ = x⁻¹
  rw [map_inv₀, hx]

/-- Fixed subfield of `E` under `σ : E ≃+* E` (`\label{def:hl-frobenius-involution}`). -/
def fixedSubfield (σ : E ≃+* E) : Subfield E where
  carrier := fixedSet σ
  mul_mem' hx hy := mul_mem_fixedSet σ hx hy
  one_mem' := one_mem_fixedSet σ
  add_mem' hx hy := add_mem_fixedSet σ hx hy
  zero_mem' := zero_mem_fixedSet σ
  neg_mem' hx := neg_mem_fixedSet σ hx
  inv_mem' _ hx := inv_mem_fixedSet σ hx

@[scoped simp]
theorem mem_fixedSubfield_iff (σ : E ≃+* E) {x : E} : x ∈ fixedSubfield σ ↔ σ x = x :=
  Iff.rfl

/-- Hermitian norm map `N_σ(x) = x * σ x` (`\label{def:hl-frobenius-involution}`). -/
def hermNorm (σ : E ≃+* E) (x : E) : E :=
  x * σ x

@[simp]
theorem hermNorm_apply (σ : E ≃+* E) (x : E) : hermNorm σ x = x * σ x :=
  rfl

theorem hermNorm_zero (σ : E ≃+* E) : hermNorm σ 0 = 0 := by
  simp [hermNorm]

theorem hermNorm_one (σ : E ≃+* E) : hermNorm σ 1 = 1 := by
  simp [hermNorm]

theorem hermNorm_mul (σ : E ≃+* E) (x y : E) :
    hermNorm σ (x * y) = hermNorm σ x * hermNorm σ y := by
  simp only [hermNorm, map_mul]
  ring

theorem hermNorm_inv (σ : E ≃+* E) (x : E) : hermNorm σ x⁻¹ = (hermNorm σ x)⁻¹ := by
  simp only [hermNorm, map_inv₀, mul_inv_rev, mul_comm]

theorem hermNorm_eq_zero_iff (σ : E ≃+* E) (x : E) : hermNorm σ x = 0 ↔ x = 0 := by
  simp only [hermNorm, mul_eq_zero]
  constructor
  · rintro (rfl | hσ)
    · rfl
    · exact (map_eq_zero_iff σ σ.injective).mp hσ
  · rintro rfl
    exact Or.inl rfl

/-- Exact fiber size `1` of `hermNorm σ` over `0` (`\label{prop:hl-norm-trace-fibers}`). -/
theorem card_hermNorm_fiber_zero (σ : E ≃+* E) :
    Nat.card {x : E | hermNorm σ x = 0} = 1 := by
  let e : {x : E | hermNorm σ x = 0} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0, hermNorm_zero σ⟩
      left_inv := fun x => Subtype.ext ((hermNorm_eq_zero_iff σ x.1).mp x.2).symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_unique]

/-- Multiplicative unit-group norm homomorphism `Eˣ →* Eˣ` induced by `hermNorm σ`
(`\label{def:hl-frobenius-involution}`). -/
def hermNormUnits (σ : E ≃+* E) : Eˣ →* Eˣ where
  toFun u := u * Units.map σ.toMonoidHom u
  map_one' := by simp
  map_mul' u v := by
    ext
    push_cast
    exact hermNorm_mul σ u v

@[scoped simp]
theorem coe_hermNormUnits (σ : E ≃+* E) (u : Eˣ) :
    ((hermNormUnits σ u : Eˣ) : E) = hermNorm σ (u : E) :=
  rfl

/-- Hermitian trace map `Tr_σ(x) = x + σ x` (`\label{def:hl-frobenius-involution}`). -/
def hermTrace (σ : E ≃+* E) (x : E) : E :=
  x + σ x

@[simp]
theorem hermTrace_apply (σ : E ≃+* E) (x : E) : hermTrace σ x = x + σ x :=
  rfl

theorem hermTrace_zero (σ : E ≃+* E) : hermTrace σ 0 = 0 := by
  simp [hermTrace]

theorem hermTrace_add (σ : E ≃+* E) (x y : E) :
    hermTrace σ (x + y) = hermTrace σ x + hermTrace σ y := by
  simp only [hermTrace, map_add]
  ring

theorem hermTrace_mul_of_mem_fixedSet (σ : E ≃+* E) {c : E} (hc : c ∈ fixedSet σ) (x : E) :
    hermTrace σ (c * x) = c * hermTrace σ x := by
  have hc' : σ c = c := hc
  simp only [hermTrace, map_mul, hc']
  ring

/-- Constructor building `IsFrobeniusInvolution σ q` from `Fintype.card E = q ^ 2`
(`\label{def:hl-frobenius-involution}`). -/
theorem IsFrobeniusInvolution.of_fintype_card [Fintype E]
    (σ : E ≃+* E) {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card E = q ^ 2)
    (happly : ∀ x : E, σ x = x ^ q) :
    IsFrobeniusInvolution σ q where
  two_le := hq
  natCard_eq := Nat.card_eq_fintype_card.trans hcard
  apply_eq := happly

/-- `Fintype.card E = q ^ 2` form of `IsFrobeniusInvolution.natCard_eq`
(`\label{def:hl-frobenius-involution}`). -/
theorem IsFrobeniusInvolution.card_eq [Fintype E]
    (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] :
    Fintype.card E = q ^ 2 :=
  Nat.card_eq_fintype_card.symm.trans (IsFrobeniusInvolution.natCard_eq (σ := σ))

private lemma card_filter_le_of_poly_roots (P : Polynomial E) (hP : P ≠ 0) (S : Finset E)
    (hS : ∀ x ∈ S, Polynomial.eval x P = 0) :
    S.card ≤ P.natDegree := by
  classical
  have hsub : S ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact hS x hx
  calc
    S.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P

private lemma poly_X_pow_sub_X_ne_zero {m : ℕ} (hm : 2 ≤ m) :
    (Polynomial.X ^ m - Polynomial.X : Polynomial E) ≠ 0 := by
  intro hzero
  have hlt : (Polynomial.X : Polynomial E).natDegree <
      (Polynomial.X ^ m : Polynomial E).natDegree := by
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    omega
  have hd : (Polynomial.X ^ m - Polynomial.X : Polynomial E).natDegree = m := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  rw [hzero, Polynomial.natDegree_zero] at hd
  omega

private lemma poly_X_pow_add_X_ne_zero {m : ℕ} (hm : 2 ≤ m) :
    (Polynomial.X ^ m + Polynomial.X : Polynomial E) ≠ 0 := by
  intro hzero
  have hlt : (Polynomial.X : Polynomial E).natDegree <
      (Polynomial.X ^ m : Polynomial E).natDegree := by
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    omega
  have hd : (Polynomial.X ^ m + Polynomial.X : Polynomial E).natDegree = m := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  rw [hzero, Polynomial.natDegree_zero] at hd
  omega

private lemma poly_X_pow_sub_one_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.X ^ m - 1 : Polynomial E) ≠ 0 := by
  intro hzero
  have hlt : (1 : Polynomial E).natDegree < (Polynomial.X ^ m : Polynomial E).natDegree := by
    rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
    omega
  have hd : (Polynomial.X ^ m - 1 : Polynomial E).natDegree = m := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  rw [hzero, Polynomial.natDegree_zero] at hd
  omega

end FrobeniusBasics

section FrobeniusProperties

variable {E : Type*} [Field E] [Finite E]

theorem IsFrobeniusInvolution.q_pos (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] :
    0 < q := by
  have h2 : 2 ≤ q := IsFrobeniusInvolution.two_le (σ := σ)
  omega

theorem IsFrobeniusInvolution.one_lt_q (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] :
    1 < q := by
  have h2 : 2 ≤ q := IsFrobeniusInvolution.two_le (σ := σ)
  omega

theorem IsFrobeniusInvolution.q_ne_zero (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] :
    q ≠ 0 :=
  (IsFrobeniusInvolution.q_pos σ).ne'

/-- Involutivity `σ (σ x) = x` deduced directly from `σ x = x ^ q` and `Nat.card E = q ^ 2`
(`\label{def:hl-frobenius-involution}`). -/
@[scoped simp]
theorem sigma_apply_apply (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (x : E) :
    σ (σ x) = x := by
  have : Fintype E := Fintype.ofFinite E
  rw [IsFrobeniusInvolution.apply_eq (σ := σ), IsFrobeniusInvolution.apply_eq (σ := σ),
    ← pow_mul, ← sq, ← IsFrobeniusInvolution.card_eq (σ := σ)]
  exact FiniteField.pow_card x

theorem sigma_involutive (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] :
    Function.Involutive σ :=
  sigma_apply_apply σ

theorem hermNorm_sigma (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (x : E) :
    hermNorm σ (σ x) = hermNorm σ x := by
  simp only [hermNorm, sigma_apply_apply, mul_comm]

theorem hermNorm_mem_fixedSet (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (x : E) :
    hermNorm σ x ∈ fixedSet σ := by
  change σ (x * σ x) = x * σ x
  rw [map_mul, sigma_apply_apply, mul_comm]

theorem hermNorm_eq_pow (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (x : E) :
    hermNorm σ x = x ^ (q + 1) := by
  rw [hermNorm_apply, IsFrobeniusInvolution.apply_eq (σ := σ), pow_succ']

theorem hermNormUnits_eq_pow (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (u : Eˣ) :
    hermNormUnits σ u = u ^ (q + 1) := by
  ext
  rw [coe_hermNormUnits, Units.val_pow_eq_pow_val, hermNorm_eq_pow]

theorem hermTrace_sigma (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (x : E) :
    hermTrace σ (σ x) = hermTrace σ x := by
  simp only [hermTrace, sigma_apply_apply, add_comm]

theorem hermTrace_mem_fixedSet (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (x : E) :
    hermTrace σ x ∈ fixedSet σ := by
  change σ (x + σ x) = x + σ x
  rw [map_add, sigma_apply_apply, add_comm]

private lemma card_units_eq_mul (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] :
    Nat.card Eˣ = (q - 1) * (q + 1) := by
  classical
  have : Fintype E := Fintype.ofFinite E
  have h1 : 1 ≤ q := by
    have h2 : 2 ≤ q := IsFrobeniusInvolution.two_le (σ := σ)
    omega
  have hsq : 1 ≤ q ^ 2 := by nlinarith
  rw [Nat.card_eq_fintype_card, Fintype.card_units, IsFrobeniusInvolution.card_eq (σ := σ)]
  zify [h1, hsq]
  ring

private lemma exists_cyclic_generator_units (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] :
    ∃ g : Eˣ, orderOf g = (q - 1) * (q + 1) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  refine ⟨g, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg]
  exact card_units_eq_mul σ

/-- Exact cardinality `Nat.card (fixedSet σ) = q` of the fixed subfield, proved purely
algebraically from `σ x = x ^ q` and `Nat.card E = q ^ 2` via `Polynomial.card_roots'` and the
`(q - 1)`-torsion of the cyclic group `Eˣ` (`\label{prop:hl-norm-trace-fibers}`). -/
theorem card_fixedSet (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] :
    Nat.card (fixedSet σ) = q := by
  classical
  have : Fintype E := Fintype.ofFinite E
  have h2 : 2 ≤ q := IsFrobeniusInvolution.two_le (σ := σ)
  let S : Finset E := Finset.univ.filter fun x : E => σ x = x
  have hcard_eq : Nat.card (fixedSet σ) = S.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ofFinset S (fun x => Finset.mem_filter.trans (and_iff_right
      (Finset.mem_univ x)))
  rw [hcard_eq]
  apply le_antisymm
  · let P : Polynomial E := Polynomial.X ^ q - Polynomial.X
    have hP : P ≠ 0 := poly_X_pow_sub_X_ne_zero h2
    have hdegP : P.natDegree = q := by
      have hlt : (Polynomial.X : Polynomial E).natDegree <
          (Polynomial.X ^ q : Polynomial E).natDegree := by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
        omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    rw [← hdegP]
    refine card_filter_le_of_poly_roots P hP S ?_
    intro x hx
    have hx' : σ x = x := (Finset.mem_filter.mp hx).2
    rw [IsFrobeniusInvolution.apply_eq (σ := σ)] at hx'
    simp [P, hx']
  · obtain ⟨g, hg⟩ := exists_cyclic_generator_units σ
    let h : Eˣ := g ^ (q + 1)
    have hord_h : orderOf h = q - 1 := by
      rw [orderOf_pow' g (by omega), hg, Nat.gcd_eq_right (dvd_mul_left (q + 1) (q - 1))]
      exact Nat.mul_div_cancel (q - 1) (by omega)
    have hpow_h : h ^ (q - 1) = 1 := hord_h ▸ pow_orderOf_eq_one h
    let emb : Option (Fin (q - 1)) → E := fun o =>
      match o with
      | none => 0
      | some k => ((h ^ (k : ℕ) : Eˣ) : E)
    have hemb_mem : ∀ o, emb o ∈ S := by
      intro o
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      cases o with
      | none => exact map_zero σ
      | some k =>
        rw [IsFrobeniusInvolution.apply_eq (σ := σ)]
        let m : ℕ := (k : ℕ)
        have hq_split : q = (q - 1) + 1 := by omega
        have hk_pow : (h ^ m) ^ q = h ^ m := by
          calc
            (h ^ m) ^ q = (h ^ m) ^ ((q - 1) + 1) := congrArg (fun t => (h ^ m) ^ t) hq_split
            _ = (h ^ m) ^ (q - 1) * h ^ m := by rw [pow_add, pow_one]
            _ = (h ^ (q - 1)) ^ m * h ^ m := by rw [← pow_mul, mul_comm m (q - 1), pow_mul]
            _ = h ^ m := by rw [hpow_h, one_pow, one_mul]
        exact congrArg Units.val hk_pow
    have hemb_inj : Function.Injective emb := by
      intro o₁ o₂ ho
      cases o₁ with
      | none =>
        cases o₂ with
        | none => rfl
        | some k₂ => exact False.elim ((Units.ne_zero (h ^ (k₂ : ℕ))) ho.symm)
      | some k₁ =>
        cases o₂ with
        | none => exact False.elim ((Units.ne_zero (h ^ (k₁ : ℕ))) ho)
        | some k₂ =>
          have hk1 : (k₁ : ℕ) ∈ Set.Iio (orderOf h) := hord_h.symm ▸ k₁.isLt
          have hk2 : (k₂ : ℕ) ∈ Set.Iio (orderOf h) := hord_h.symm ▸ k₂.isLt
          exact congrArg some (Fin.ext (pow_injOn_Iio_orderOf hk1 hk2 (Units.ext ho)))
    have hcard_opt : (Finset.univ.image emb).card = q := by
      rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_option,
        Fintype.card_fin]
      omega
    rw [← hcard_opt]
    refine Finset.card_le_card ?_
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨o, _, rfl⟩
    exact hemb_mem o

/-- Exact cardinality `q - 1` of nonzero fixed elements `{x : E | x ∈ fixedSet σ ∧ x ≠ 0}`
(`\label{prop:hl-norm-trace-fibers}`). -/
theorem card_fixedSet_diff_zero (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] :
    Nat.card {x : E | x ∈ fixedSet σ ∧ x ≠ 0} = q - 1 := by
  classical
  have : Fintype E := Fintype.ofFinite E
  let e : Option {x : E | x ∈ fixedSet σ ∧ x ≠ 0} ≃ fixedSet σ :=
    { toFun := fun o =>
        match o with
        | none => ⟨0, zero_mem_fixedSet σ⟩
        | some y => ⟨y.1, y.2.1⟩
      invFun := fun x =>
        if hx : x.1 = 0 then none else some ⟨x.1, ⟨x.2, hx⟩⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some y => simp [y.2.2]
      right_inv := fun x => by
        by_cases hx : x.1 = 0
        · dsimp only
          simp only [hx, ↓reduceDIte]
          exact Subtype.ext hx.symm
        · simp [hx] }
  have hcard : Nat.card {x : E | x ∈ fixedSet σ ∧ x ≠ 0} + 1 = q := by
    calc
      Nat.card {x : E | x ∈ fixedSet σ ∧ x ≠ 0} + 1 =
          Nat.card (Option {x : E | x ∈ fixedSet σ ∧ x ≠ 0}) := by
        simp only [Nat.card_eq_fintype_card, Fintype.card_option]
      _ = Nat.card (fixedSet σ) := Nat.card_congr e
      _ = q := card_fixedSet σ
  omega

/-- Non-identically-zero property of `hermTrace σ` across all characteristics (including
characteristic `2`), proved from `deg(X ^ q + X) = q < q ^ 2`
(`\label{prop:hl-norm-trace-fibers}`). -/
theorem exists_hermTrace_ne_zero (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] :
    ∃ z : E, hermTrace σ z ≠ 0 := by
  classical
  have : Fintype E := Fintype.ofFinite E
  have h2 : 2 ≤ q := IsFrobeniusInvolution.two_le (σ := σ)
  by_contra hno
  let P : Polynomial E := Polynomial.X ^ q + Polynomial.X
  have hP : P ≠ 0 := poly_X_pow_add_X_ne_zero h2
  have hdegP : P.natDegree = q := by
    have hlt : (Polynomial.X : Polynomial E).natDegree <
        (Polynomial.X ^ q : Polynomial E).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hle : (Finset.univ : Finset E).card ≤ P.natDegree := by
    refine card_filter_le_of_poly_roots P hP Finset.univ ?_
    intro x _
    have hx : hermTrace σ x = 0 := by
      by_contra hne
      exact hno ⟨x, hne⟩
    rw [hermTrace_apply, IsFrobeniusInvolution.apply_eq (σ := σ), add_comm] at hx
    simpa [P] using hx
  rw [Finset.card_univ, IsFrobeniusInvolution.card_eq (σ := σ), hdegP] at hle
  nlinarith

/-- Surjectivity of `hermTrace σ` onto `fixedSet σ` in every characteristic
(`\label{prop:hl-norm-trace-fibers}`). -/
theorem hermTrace_surjective_fixedSet (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q]
    {a : E} (ha : a ∈ fixedSet σ) :
    ∃ x : E, hermTrace σ x = a := by
  obtain ⟨z, hz⟩ := exists_hermTrace_ne_zero σ
  have hcoef_fix : a * (hermTrace σ z)⁻¹ ∈ fixedSet σ :=
    mul_mem_fixedSet σ ha (inv_mem_fixedSet σ (hermTrace_mem_fixedSet σ z))
  refine ⟨(a * (hermTrace σ z)⁻¹) * z, ?_⟩
  rw [hermTrace_mul_of_mem_fixedSet σ hcoef_fix z, mul_assoc, inv_mul_cancel₀ hz, mul_one]

/-- Exact cardinality `q + 1` of the unit norm circle `{x : E | hermNorm σ x = 1}`
(`\label{prop:hl-norm-trace-fibers}`). -/
theorem card_hermNorm_eq_one (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] :
    Nat.card {x : E | hermNorm σ x = 1} = q + 1 := by
  classical
  have : Fintype E := Fintype.ofFinite E
  let U : Finset E := Finset.univ.filter fun x : E => hermNorm σ x = 1
  have hU_card : Nat.card {x : E | hermNorm σ x = 1} = U.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ofFinset U (fun x => Finset.mem_filter.trans (and_iff_right
      (Finset.mem_univ x)))
  rw [hU_card]
  apply le_antisymm
  · have h2 : 2 ≤ q := IsFrobeniusInvolution.two_le (σ := σ)
    let P : Polynomial E := Polynomial.X ^ (q + 1) - 1
    have hP : P ≠ 0 := poly_X_pow_sub_one_ne_zero (by omega)
    have hdegP : P.natDegree = q + 1 := by
      have hlt : (1 : Polynomial E).natDegree <
          (Polynomial.X ^ (q + 1) : Polynomial E).natDegree := by
        rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
        omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    rw [← hdegP]
    refine card_filter_le_of_poly_roots P hP U ?_
    intro x hx
    have hx' : hermNorm σ x = 1 := (Finset.mem_filter.mp hx).2
    rw [hermNorm_eq_pow σ] at hx'
    simp [P, hx']
  · have h2 : 2 ≤ q := IsFrobeniusInvolution.two_le (σ := σ)
    obtain ⟨g, hg⟩ := exists_cyclic_generator_units σ
    let ζ : Eˣ := g ^ (q - 1)
    have hord_ζ : orderOf ζ = q + 1 := by
      rw [orderOf_pow' g (by omega), hg, Nat.gcd_eq_right (dvd_mul_right (q - 1) (q + 1))]
      exact Nat.mul_div_cancel_left (q + 1) (by omega)
    have hpow_ζ : ζ ^ (q + 1) = 1 := hord_ζ ▸ pow_orderOf_eq_one ζ
    let emb : Fin (q + 1) → E := fun k => ((ζ ^ (k : ℕ) : Eˣ) : E)
    have hemb_mem : ∀ k, emb k ∈ U := by
      intro k
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hermNorm_eq_pow σ]
      have hk : ((ζ ^ (k : ℕ)) ^ (q + 1) : Eˣ) = 1 := by
        rw [← pow_mul, mul_comm (k : ℕ) (q + 1), pow_mul, hpow_ζ, one_pow]
      exact congrArg Units.val hk
    have hemb_inj : Function.Injective emb := by
      intro k₁ k₂ hk
      have hk1 : (k₁ : ℕ) ∈ Set.Iio (orderOf ζ) := hord_ζ.symm ▸ k₁.isLt
      have hk2 : (k₂ : ℕ) ∈ Set.Iio (orderOf ζ) := hord_ζ.symm ▸ k₂.isLt
      exact Fin.ext (pow_injOn_Iio_orderOf hk1 hk2 (Units.ext hk))
    have hcard_fin : (Finset.univ.image emb).card = q + 1 := by
      rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
    rw [← hcard_fin]
    refine Finset.card_le_card ?_
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact hemb_mem k

private lemma card_ker_hermNormUnits (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] :
    Nat.card (hermNormUnits σ).ker = q + 1 := by
  let e : (hermNormUnits σ).ker ≃ {x : E | hermNorm σ x = 1} :=
    { toFun := fun u => ⟨(u.1 : E), congrArg Units.val u.2⟩
      invFun := fun x =>
        ⟨Units.mk0 x.1 (fun hx0 => zero_ne_one (by
          have h1 : hermNorm σ x.1 = 1 := x.2
          rwa [hx0, hermNorm_zero] at h1)),
          Units.ext x.2⟩
      left_inv := fun _ => by
        ext
        rfl
      right_inv := fun _ => by
        ext
        rfl }
  rw [Nat.card_congr e]
  exact card_hermNorm_eq_one σ

private lemma card_range_hermNormUnits (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] :
    Nat.card (hermNormUnits σ).range = q - 1 := by
  have hindex := Subgroup.card_eq_card_quotient_mul_card_subgroup (hermNormUnits σ).ker
  have hquot : Nat.card (Eˣ ⧸ (hermNormUnits σ).ker) = Nat.card (hermNormUnits σ).range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (hermNormUnits σ)).toEquiv
  rw [card_units_eq_mul σ, hquot, card_ker_hermNormUnits σ] at hindex
  exact Nat.eq_of_mul_eq_mul_right (by omega) hindex.symm

/-- Surjectivity of `hermNorm σ` onto `fixedSet σ`: every `a ∈ fixedSet σ` is `hermNorm σ x` for
some `x : E` (`\label{prop:hl-norm-trace-fibers}`). -/
theorem exists_hermNorm_eq_of_mem_fixedSet (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q]
    {a : E} (ha : a ∈ fixedSet σ) :
    ∃ x : E, hermNorm σ x = a := by
  classical
  have : Fintype E := Fintype.ofFinite E
  by_cases ha0 : a = 0
  · exact ⟨0, ha0 ▸ hermNorm_zero σ⟩
  · let toFixedUnit : (hermNormUnits σ).range → {x : E | x ∈ fixedSet σ ∧ x ≠ 0} := fun v =>
      ⟨(v.1 : E), by
        rcases v.2 with ⟨u, hu⟩
        refine ⟨?_, Units.ne_zero v.1⟩
        rw [← hu, coe_hermNormUnits]
        exact hermNorm_mem_fixedSet σ (u : E)⟩
    have hinj : Function.Injective toFixedUnit := fun _ _ hv =>
      Subtype.ext (Units.ext (congrArg Subtype.val hv))
    have hcards : Fintype.card (hermNormUnits σ).range =
        Fintype.card {x : E | x ∈ fixedSet σ ∧ x ≠ 0} := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        card_range_hermNormUnits σ, card_fixedSet_diff_zero σ]
    have hbij : Function.Bijective toFixedUnit :=
      (Fintype.bijective_iff_injective_and_card toFixedUnit).mpr ⟨hinj, hcards⟩
    obtain ⟨v, hv⟩ := hbij.2 ⟨a, ⟨ha, ha0⟩⟩
    rcases v.2 with ⟨u, hu⟩
    refine ⟨(u : E), ?_⟩
    have hval : (v.1 : E) = a := congrArg Subtype.val hv
    rw [← hval, ← hu, coe_hermNormUnits]

/-- Exact fiber size `q + 1` of `hermNorm σ` over every nonzero fixed element `a ∈ fixedSet σ`
(`\label{prop:hl-norm-trace-fibers}`). -/
theorem card_hermNorm_fiber_ne_zero (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q]
    {a : E} (ha : a ∈ fixedSet σ) (ha0 : a ≠ 0) :
    Nat.card {x : E | hermNorm σ x = a} = q + 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_hermNorm_eq_of_mem_fixedSet σ ha
  have hx₀_ne : x₀ ≠ 0 := fun h0 => ha0 (by rwa [h0, hermNorm_zero, eq_comm] at hx₀)
  let e : {u : E | hermNorm σ u = 1} ≃ {x : E | hermNorm σ x = a} :=
    { toFun := fun u =>
        ⟨x₀ * u.1, by
          change hermNorm σ (x₀ * u.1) = a
          rw [hermNorm_mul, hx₀, u.2, mul_one]⟩
      invFun := fun x =>
        ⟨x₀⁻¹ * x.1, by
          change hermNorm σ (x₀⁻¹ * x.1) = 1
          rw [hermNorm_mul, hermNorm_inv, hx₀, x.2, inv_mul_cancel₀ ha0]⟩
      left_inv := fun u => Subtype.ext (inv_mul_cancel_left₀ hx₀_ne u.1)
      right_inv := fun x => Subtype.ext (mul_inv_cancel_left₀ hx₀_ne x.1) }
  rw [← Nat.card_congr e]
  exact card_hermNorm_eq_one σ

end FrobeniusProperties

/-! ### Part 2: Concrete `0`-axiom Frobenius involution witnesses (`F4`, `F9`, `GaloisField`) -/

/-- Explicit characteristic-`2` quadratic field `𝔽₄ = 𝔽₂(ω)` (`ω² = ω + 1`) on `ZMod 2 × ZMod 2`
(`\label{prop:hl-concrete-frobenius-fields}`). -/
@[ext]
structure QuadFieldF4 where
  /-- First (`ZMod 2`) coordinate in the `(1, ω)` basis of `QuadFieldF4`. -/
  re : ZMod 2
  /-- Second (`ZMod 2`) coordinate (`ω`-coefficient) of `QuadFieldF4`. -/
  im : ZMod 2
  deriving DecidableEq

namespace QuadFieldF4

/-- Bijection between `QuadFieldF4` and `ZMod 2 × ZMod 2`. -/
def equivProd : QuadFieldF4 ≃ ZMod 2 × ZMod 2 where
  toFun x := (x.re, x.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype : Fintype QuadFieldF4 := Fintype.ofEquiv (ZMod 2 × ZMod 2) equivProd.symm

@[scoped simp]
theorem card_eq : Fintype.card QuadFieldF4 = 4 := by
  rw [Fintype.card_congr equivProd]
  decide

instance instZero : Zero QuadFieldF4 := ⟨⟨0, 0⟩⟩

instance instOne : One QuadFieldF4 := ⟨⟨1, 0⟩⟩

instance instAdd : Add QuadFieldF4 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩

instance instNeg : Neg QuadFieldF4 := ⟨fun x => ⟨-x.re, -x.im⟩⟩

instance instSub : Sub QuadFieldF4 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩

instance instMul : Mul QuadFieldF4 :=
  ⟨fun x y => ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩

instance instInv : Inv QuadFieldF4 := ⟨fun x => ⟨x.re + x.im, x.im⟩⟩

instance instCommRing : CommRing QuadFieldF4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  nsmul := nsmulRec
  add_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  zsmul := zsmulRec
  neg_add_cancel := by decide
  sub_eq_add_neg := by decide
  mul_comm := by decide

instance instField : Field QuadFieldF4 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := by decide
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

end QuadFieldF4

open scoped QuadFieldF4

/-- Quadratic Frobenius involution `sigmaF4(a, b) = (a + b, b) = x ^ 2` on `QuadFieldF4`
(`\label{prop:hl-concrete-frobenius-fields}`). -/
def sigmaF4 : QuadFieldF4 ≃+* QuadFieldF4 where
  toFun x := ⟨x.re + x.im, x.im⟩
  invFun x := ⟨x.re + x.im, x.im⟩
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide
  map_add' := by decide

/-- `0`-axiom characteristic-`2` instance `IsFrobeniusInvolution sigmaF4 2`
(`\label{prop:hl-concrete-frobenius-fields}`). -/
instance instIsFrobeniusInvolutionF4 : IsFrobeniusInvolution sigmaF4 2 :=
  IsFrobeniusInvolution.of_fintype_card sigmaF4 (by norm_num) QuadFieldF4.card_eq (by decide)

/-- Explicit characteristic-`3` quadratic field `𝔽₉ = 𝔽₃(i)` (`i² = -1`) on `ZMod 3 × ZMod 3`
(`\label{prop:hl-concrete-frobenius-fields}`). -/
@[ext]
structure QuadFieldF9 where
  /-- Real (`ZMod 3`) coordinate in the `(1, i)` basis of `QuadFieldF9`. -/
  re : ZMod 3
  /-- Imaginary (`ZMod 3`) coordinate (`i`-coefficient) of `QuadFieldF9`. -/
  im : ZMod 3
  deriving DecidableEq

namespace QuadFieldF9

/-- Bijection between `QuadFieldF9` and `ZMod 3 × ZMod 3`. -/
def equivProd : QuadFieldF9 ≃ ZMod 3 × ZMod 3 where
  toFun x := (x.re, x.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype : Fintype QuadFieldF9 := Fintype.ofEquiv (ZMod 3 × ZMod 3) equivProd.symm

@[scoped simp]
theorem card_eq : Fintype.card QuadFieldF9 = 9 := by
  rw [Fintype.card_congr equivProd]
  decide

instance instZero : Zero QuadFieldF9 := ⟨⟨0, 0⟩⟩

instance instOne : One QuadFieldF9 := ⟨⟨1, 0⟩⟩

instance instAdd : Add QuadFieldF9 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩

instance instNeg : Neg QuadFieldF9 := ⟨fun x => ⟨-x.re, -x.im⟩⟩

instance instSub : Sub QuadFieldF9 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩

instance instMul : Mul QuadFieldF9 :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

instance instInv : Inv QuadFieldF9 :=
  ⟨fun x => ⟨(x.re ^ 2 + x.im ^ 2) * x.re, -(x.re ^ 2 + x.im ^ 2) * x.im⟩⟩

instance instCommRing : CommRing QuadFieldF9 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  nsmul := nsmulRec
  add_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  zsmul := zsmulRec
  neg_add_cancel := by decide
  sub_eq_add_neg := by decide
  mul_comm := by decide

instance instField : Field QuadFieldF9 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := by decide
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

end QuadFieldF9

open scoped QuadFieldF9

/-- Quadratic Frobenius conjugation `sigmaF9(a, b) = (a, -b) = x ^ 3` on `QuadFieldF9`
(`\label{prop:hl-concrete-frobenius-fields}`). -/
def sigmaF9 : QuadFieldF9 ≃+* QuadFieldF9 where
  toFun x := ⟨x.re, -x.im⟩
  invFun x := ⟨x.re, -x.im⟩
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide
  map_add' := by decide

/-- `0`-axiom characteristic-`3` instance `IsFrobeniusInvolution sigmaF9 3`
(`\label{prop:hl-concrete-frobenius-fields}`). -/
instance instIsFrobeniusInvolutionF9 : IsFrobeniusInvolution sigmaF9 3 :=
  IsFrobeniusInvolution.of_fintype_card sigmaF9 (by norm_num) QuadFieldF9.card_eq (by decide)

/-- General prime-power quadratic Frobenius automorphism `x ↦ x ^ (p ^ k)` on
`GaloisField p (2 * k)` (`\label{prop:hl-concrete-frobenius-fields}`). -/
noncomputable def galoisFrobeniusEquiv (p k : ℕ) [Fact p.Prime] :
    GaloisField p (2 * k) ≃+* GaloisField p (2 * k) :=
  RingEquiv.ofBijective
    (iterateFrobenius (GaloisField p (2 * k)) p k)
    ⟨(iterateFrobenius (GaloisField p (2 * k)) p k).injective,
      Finite.surjective_of_injective
        (iterateFrobenius (GaloisField p (2 * k)) p k).injective⟩

@[scoped simp]
theorem galoisFrobeniusEquiv_apply (p k : ℕ) [Fact p.Prime] (x : GaloisField p (2 * k)) :
    galoisFrobeniusEquiv p k x = x ^ (p ^ k) :=
  iterateFrobenius_def p k x

/-- `0`-axiom prime-power instance `IsFrobeniusInvolution (galoisFrobeniusEquiv p k) (p ^ k)` on
`GaloisField p (2 * k)` for every prime `p` and nonzero `k : ℕ`
(`\label{prop:hl-concrete-frobenius-fields}`). -/
instance instIsFrobeniusInvolutionGaloisField (p k : ℕ) [Fact p.Prime] [NeZero k] :
    IsFrobeniusInvolution (galoisFrobeniusEquiv p k) (p ^ k) where
  two_le := by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
    exact le_trans (Nat.pow_le_pow_right two_pos hk) (Nat.pow_le_pow_left hp k)
  natCard_eq := by
    have h2k : 2 * k ≠ 0 := mul_ne_zero two_ne_zero (NeZero.ne k)
    rw [GaloisField.card p (2 * k) h2k, mul_comm 2 k, pow_mul]
  apply_eq := galoisFrobeniusEquiv_apply p k

/-! ### Part 3: Standard Hermitian form, conjugate transpose, sphere, and isotropic cone -/

section StandardHermitian

variable {E : Type*} [Field E]

/-- Standard Hermitian form `⟨u, v⟩ = ∑ i, σ (u i) * v i` on `Fin n → E`
(`\label{def:hl-hermitian-sphere-cone}`). -/
def stdHermitianForm (σ : E ≃+* E) {n : ℕ} (u v : Fin n → E) : E :=
  ∑ i : Fin n, σ (u i) * v i

@[simp]
theorem stdHermitianForm_apply (σ : E ≃+* E) {n : ℕ} (u v : Fin n → E) :
    stdHermitianForm σ u v = ∑ i : Fin n, σ (u i) * v i :=
  rfl

theorem stdHermitianForm_zero_left (σ : E ≃+* E) {n : ℕ} (v : Fin n → E) :
    stdHermitianForm σ 0 v = 0 := by
  simp [stdHermitianForm]

theorem stdHermitianForm_zero_right (σ : E ≃+* E) {n : ℕ} (u : Fin n → E) :
    stdHermitianForm σ u 0 = 0 := by
  simp [stdHermitianForm]

theorem stdHermitianForm_add_left (σ : E ≃+* E) {n : ℕ} (u₁ u₂ v : Fin n → E) :
    stdHermitianForm σ (u₁ + u₂) v = stdHermitianForm σ u₁ v + stdHermitianForm σ u₂ v := by
  simp only [stdHermitianForm, Pi.add_apply, map_add, right_distrib, Finset.sum_add_distrib]

theorem stdHermitianForm_add_right (σ : E ≃+* E) {n : ℕ} (u v₁ v₂ : Fin n → E) :
    stdHermitianForm σ u (v₁ + v₂) = stdHermitianForm σ u v₁ + stdHermitianForm σ u v₂ := by
  simp only [stdHermitianForm, Pi.add_apply, left_distrib, Finset.sum_add_distrib]

theorem stdHermitianForm_smul_left (σ : E ≃+* E) {n : ℕ} (c : E) (u v : Fin n → E) :
    stdHermitianForm σ (c • u) v = σ c * stdHermitianForm σ u v := by
  simp only [stdHermitianForm, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

theorem stdHermitianForm_smul_right (σ : E ≃+* E) {n : ℕ} (c : E) (u v : Fin n → E) :
    stdHermitianForm σ u (c • v) = c * stdHermitianForm σ u v := by
  rw [stdHermitianForm_apply, stdHermitianForm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem stdHermitianForm_self_eq_sum_hermNorm (σ : E ≃+* E) {n : ℕ} (v : Fin n → E) :
    stdHermitianForm σ v v = ∑ i : Fin n, hermNorm σ (v i) := by
  rw [stdHermitianForm_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem stdHermitianForm_cons (σ : E ≃+* E) {n : ℕ} (x y : E) (u v : Fin n → E) :
    stdHermitianForm σ (Fin.cons x u) (Fin.cons y v) = σ x * y + stdHermitianForm σ u v := by
  rw [stdHermitianForm_apply, Fin.sum_univ_succ]
  simp [stdHermitianForm]

/-- Conjugate-transpose matrix `(conjTransposeMat σ A) i j = σ (A j i)`
(`\label{def:hl-hermitian-sphere-cone}`). -/
def conjTransposeMat (σ : E ≃+* E) {m n : Type*} (A : Matrix m n E) : Matrix n m E :=
  Matrix.of fun i j => σ (A j i)

@[simp]
theorem conjTransposeMat_apply (σ : E ≃+* E) {m n : Type*} (A : Matrix m n E) (i : n) (j : m) :
    conjTransposeMat σ A i j = σ (A j i) :=
  rfl

@[simp]
theorem conjTransposeMat_one (σ : E ≃+* E) {n : Type*} [DecidableEq n] :
    conjTransposeMat σ (1 : Matrix n n E) = 1 := by
  ext i j
  by_cases h : j = i
  · subst h
    simp [conjTransposeMat]
  · simp [conjTransposeMat, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]

theorem conjTransposeMat_mul (σ : E ≃+* E) {l m n : Type*} [Fintype m]
    (A : Matrix l m E) (B : Matrix m n E) :
    conjTransposeMat σ (A * B) = conjTransposeMat σ B * conjTransposeMat σ A := by
  ext i k
  simp only [conjTransposeMat_apply, Matrix.mul_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem stdHermitianForm_mulVec_left (σ : E ≃+* E) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) E) (u v : Fin n → E) :
    stdHermitianForm σ (A.mulVec u) v = stdHermitianForm σ u ((conjTransposeMat σ A).mulVec v) := by
  simp only [stdHermitianForm_apply, Matrix.mulVec, dotProduct, conjTransposeMat_apply,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  ring

/-- Hermitian level set `{v : Fin n → E | stdHermitianForm σ v v = c}`
(`\label{def:hl-hermitian-sphere-cone}`). -/
def hermitianLevelSet (σ : E ≃+* E) (n : ℕ) (c : E) : Set (Fin n → E) :=
  {v : Fin n → E | stdHermitianForm σ v v = c}

/-- Unit Hermitian sphere `{v : Fin n → E | stdHermitianForm σ v v = 1}`
(`\label{def:hl-hermitian-sphere-cone}`). -/
def unitHermitianSphere (σ : E ≃+* E) (n : ℕ) : Set (Fin n → E) :=
  {v : Fin n → E | stdHermitianForm σ v v = 1}

/-- Isotropic cone `{v : Fin n → E | stdHermitianForm σ v v = 0}`
(`\label{def:hl-hermitian-sphere-cone}`). -/
def isotropicCone (σ : E ≃+* E) (n : ℕ) : Set (Fin n → E) :=
  {v : Fin n → E | stdHermitianForm σ v v = 0}

@[scoped simp]
theorem mem_unitHermitianSphere_iff (σ : E ≃+* E) {n : ℕ} {v : Fin n → E} :
    v ∈ unitHermitianSphere σ n ↔ stdHermitianForm σ v v = 1 :=
  Iff.rfl

@[scoped simp]
theorem mem_isotropicCone_iff (σ : E ≃+* E) {n : ℕ} {v : Fin n → E} :
    v ∈ isotropicCone σ n ↔ stdHermitianForm σ v v = 0 :=
  Iff.rfl

theorem unitHermitianSphere_eq_levelSet (σ : E ≃+* E) (n : ℕ) :
    unitHermitianSphere σ n = hermitianLevelSet σ n 1 :=
  rfl

theorem isotropicCone_eq_levelSet (σ : E ≃+* E) (n : ℕ) :
    isotropicCone σ n = hermitianLevelSet σ n 0 :=
  rfl

/-- At dimension `0`, `isotropicCone σ 0` has cardinality `1`
(`\label{thm:hl-hermitian-sphere-cone-count}`). -/
theorem card_isotropicCone_zero (σ : E ≃+* E) : Nat.card (isotropicCone σ 0) = 1 := by
  let e : isotropicCone σ 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0, stdHermitianForm_zero_left σ 0⟩
      left_inv := fun _ => Subtype.ext (funext fun i => Fin.elim0 i)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_unique]

/-- At dimension `0`, `unitHermitianSphere σ 0` is empty (`0 ≠ 1`)
(`\label{thm:hl-hermitian-sphere-cone-count}`). -/
theorem card_unitHermitianSphere_zero (σ : E ≃+* E) : Nat.card (unitHermitianSphere σ 0) = 0 := by
  have hempty : IsEmpty (unitHermitianSphere σ 0) :=
    ⟨fun v => by
      have hv0 : v.1 = 0 := funext fun i => Fin.elim0 i
      have hv1 : stdHermitianForm σ v.1 v.1 = 1 := v.2
      rw [hv0, stdHermitianForm_zero_left] at hv1
      exact zero_ne_one hv1⟩
  exact @Nat.card_of_isEmpty _ hempty

end StandardHermitian

/-! ### Part 4: Exact point counts of the isotropic cone and unit Hermitian sphere -/

section SphereConeCounts

variable {E : Type*} [Field E] [Finite E]

theorem stdHermitianForm_symm (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q]
    {n : ℕ} (u v : Fin n → E) :
    σ (stdHermitianForm σ u v) = stdHermitianForm σ v u := by
  simp only [stdHermitianForm_apply, map_sum, map_mul, sigma_apply_apply, mul_comm]

theorem stdHermitianForm_self_mem_fixedSet (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q]
    {n : ℕ} (v : Fin n → E) :
    stdHermitianForm σ v v ∈ fixedSet σ :=
  stdHermitianForm_symm σ v v

private lemma card_vec_eq_pow (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (n : ℕ) :
    Nat.card (Fin n → E) = q ^ (2 * n) := by
  have : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    IsFrobeniusInvolution.card_eq (σ := σ), ← pow_mul]

/-- Inductive fiber identity for `hermitianLevelSet σ (n + 1) c` over any `c ∈ fixedSet σ`
(`\label{thm:hl-hermitian-sphere-cone-count}`). -/
theorem card_hermitianLevelSet_succ (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q]
    (n : ℕ) {c : E} (hc : c ∈ fixedSet σ) :
    (Nat.card (hermitianLevelSet σ (n + 1) c) : ℤ) =
      (q + 1 : ℤ) * (q : ℤ) ^ (2 * n) - (q : ℤ) * (Nat.card (hermitianLevelSet σ n c) : ℤ) := by
  classical
  have : Fintype E := Fintype.ofFinite E
  let fib : (Fin n → E) → Type _ := fun w =>
    {x : E // hermNorm σ x = c - stdHermitianForm σ w w}
  let e : hermitianLevelSet σ (n + 1) c ≃ Sigma fib :=
    { toFun := fun v =>
        ⟨Fin.tail v.1, ⟨v.1 0, by
          have hv : stdHermitianForm σ v.1 v.1 = c := v.2
          have hcons : Fin.cons (v.1 0) (Fin.tail v.1) = v.1 := Fin.cons_self_tail v.1
          rw [← hcons, stdHermitianForm_cons, mul_comm, ← hermNorm_apply] at hv
          exact eq_sub_of_add_eq hv⟩⟩
      invFun := fun s =>
        ⟨Fin.cons s.2.1 s.1, by
          change stdHermitianForm σ (Fin.cons s.2.1 s.1) (Fin.cons s.2.1 s.1) = c
          rw [stdHermitianForm_cons, mul_comm, ← hermNorm_apply, s.2.2, sub_add_cancel]⟩
      left_inv := fun v => Subtype.ext (Fin.cons_self_tail v.1)
      right_inv := fun ⟨w, ⟨x, _⟩⟩ => by
        ext i
        · exact congrFun (@Fin.tail_cons n (fun _ => E) x w) i
        · rfl }
  have hsum : Nat.card (hermitianLevelSet σ (n + 1) c) = ∑ w : Fin n → E, Nat.card (fib w) := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl (fun _ _ => Nat.card_eq_fintype_card.symm)
  let A : Finset (Fin n → E) := Finset.univ.filter fun w => stdHermitianForm σ w w = c
  let B : Finset (Fin n → E) := Finset.univ.filter fun w => stdHermitianForm σ w w ≠ c
  have hA_card : A.card = Nat.card (hermitianLevelSet σ n c) := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_ofFinset A (fun w => Finset.mem_filter.trans (and_iff_right
      (Finset.mem_univ w)))).symm
  have hunion : A ∪ B = Finset.univ := by
    ext w
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hAB_card : A.card + B.card = q ^ (2 * n) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      ← Nat.card_eq_fintype_card, card_vec_eq_pow σ n]
  have hsumA : (∑ w ∈ A, Nat.card (fib w)) = A.card := by
    trans (∑ _w ∈ A, 1)
    · refine Finset.sum_congr rfl (fun w hw => ?_)
      have hwc : stdHermitianForm σ w w = c := (Finset.mem_filter.mp hw).2
      change Nat.card {x : E | hermNorm σ x = c - stdHermitianForm σ w w} = 1
      rw [hwc, sub_self]
      exact card_hermNorm_fiber_zero σ
    · simp
  have hsumB : (∑ w ∈ B, Nat.card (fib w)) = B.card * (q + 1) := by
    trans (∑ _w ∈ B, (q + 1))
    · refine Finset.sum_congr rfl (fun w hw => ?_)
      have hwc : stdHermitianForm σ w w ≠ c := (Finset.mem_filter.mp hw).2
      exact card_hermNorm_fiber_ne_zero σ
        (sub_mem_fixedSet σ hc (stdHermitianForm_self_mem_fixedSet σ w))
        (sub_ne_zero.mpr hwc.symm)
    · simp
  have hsplit : (∑ w : Fin n → E, Nat.card (fib w)) =
      (∑ w ∈ A, Nat.card (fib w)) + (∑ w ∈ B, Nat.card (fib w)) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hnat : Nat.card (hermitianLevelSet σ (n + 1) c) = A.card + B.card * (q + 1) := by
    rw [hsum, hsplit, hsumA, hsumB]
  have hAB_int : (A.card : ℤ) + (B.card : ℤ) = (q : ℤ) ^ (2 * n) := by exact_mod_cast hAB_card
  have hB_int : (B.card : ℤ) = (q : ℤ) ^ (2 * n) - (A.card : ℤ) := by linarith
  have hnat_int :
      (Nat.card (hermitianLevelSet σ (n + 1) c) : ℤ) =
        (A.card : ℤ) + (B.card : ℤ) * (q + 1 : ℤ) := by exact_mod_cast hnat
  rw [hnat_int, hB_int, hA_card]
  ring

/-- Exact cardinality of `isotropicCone σ n` for `1 ≤ n`
(`\label{thm:hl-hermitian-sphere-cone-count}`). -/
theorem card_isotropicCone (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q]
    {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card (isotropicCone σ n) : ℤ) =
      (q : ℤ) ^ (2 * n - 1) + (-1 : ℤ) ^ n * ((q : ℤ) ^ n - (q : ℤ) ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    rw [isotropicCone_eq_levelSet, card_hermitianLevelSet_succ σ 0 (zero_mem_fixedSet σ),
      ← isotropicCone_eq_levelSet, card_isotropicCone_zero]
    simp only [Nat.mul_zero, pow_zero, Nat.cast_one]
    ring
  | succ k ih =>
    rw [isotropicCone_eq_levelSet, card_hermitianLevelSet_succ σ (k + 1) (zero_mem_fixedSet σ),
      ← isotropicCone_eq_levelSet, ih (Nat.le_add_left 1 k)]
    have he1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have he2 : 2 * (k + 1 + 1) - 1 = 2 * k + 3 := by omega
    have he3 : k + 1 - 1 = k := by omega
    have he4 : k + 1 + 1 - 1 = k + 1 := by omega
    rw [he1, he2, he3, he4]
    simp only [pow_add, pow_one, mul_add]
    ring

/-- Exact cardinality of `unitHermitianSphere σ n` for `1 ≤ n`:
`#S(E^n) = q ^ (n - 1) * (q ^ n - (-1) ^ n)` (`\label{thm:hl-hermitian-sphere-cone-count}`). -/
theorem card_unitHermitianSphere (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q]
    {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card (unitHermitianSphere σ n) : ℤ) =
      (q : ℤ) ^ (n - 1) * ((q : ℤ) ^ n - (-1 : ℤ) ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    rw [unitHermitianSphere_eq_levelSet, card_hermitianLevelSet_succ σ 0 (one_mem_fixedSet σ),
      ← unitHermitianSphere_eq_levelSet, card_unitHermitianSphere_zero]
    simp only [Nat.mul_zero, pow_zero, Nat.cast_zero]
    ring
  | succ k ih =>
    rw [unitHermitianSphere_eq_levelSet,
      card_hermitianLevelSet_succ σ (k + 1) (one_mem_fixedSet σ),
      ← unitHermitianSphere_eq_levelSet, ih (Nat.le_add_left 1 k)]
    have he1 : k + 1 - 1 = k := by omega
    have he2 : k + 1 + 1 - 1 = k + 1 := by omega
    have he3 : 2 * (k + 1) = k + (k + 2) := by omega
    rw [he1, he2, he3]
    simp only [pow_add, pow_one]
    ring

/-- Level-set partition identity across `E ^ n`: the isotropic cone and the `q - 1` nonzero
fixed-field norm spheres sum to `q ^ (2 * n)` (`\label{thm:hl-hermitian-sphere-cone-count}`). -/
theorem card_isotropicCone_add_mul_card_unitHermitianSphere
    (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q] (n : ℕ) :
    Nat.card (isotropicCone σ n) + (q - 1) * Nat.card (unitHermitianSphere σ n) = q ^ (2 * n) := by
  cases n with
  | zero =>
    rw [card_isotropicCone_zero, card_unitHermitianSphere_zero]
    simp
  | succ m =>
    have h1 : 1 ≤ q := by
      have h2 : 2 ≤ q := IsFrobeniusInvolution.two_le (σ := σ)
      omega
    zify [h1]
    rw [card_isotropicCone σ (Nat.le_add_left 1 m),
      card_unitHermitianSphere σ (Nat.le_add_left 1 m)]
    have he1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have he2 : m + 1 - 1 = m := by omega
    have he3 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [he1, he2, he3]
    simp only [pow_add, pow_one]
    ring

end SphereConeCounts

end NumberTheory.HermitianLattices
