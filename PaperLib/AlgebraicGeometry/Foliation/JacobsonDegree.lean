module

public import PaperLib.Algebra.CharP.Derivation
public import PaperLib.AlgebraicGeometry.Foliation.BottConnection
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Wilson
import TauCeti.RingTheory.Derivation.Wronskian.Basic

/-!
# Characteristic-`p` Iterated Derivations, `p`-Closed Foliations, and Jacobson's Degree Theorem

In prime characteristic `p > 0`, Lie involutivity `⁅F, F⁆ ⊆ F` alone does not suffice to construct
quotients by algebraic foliations; the missing obstruction is closure under the Frobenius `p`-power
operation `v ↦ v^{[p]}` on derivations (`Derivation.powExpChar` from
`PaperLib.Algebra.CharP.Derivation`), discovered by Jacobson and developed geometrically by
Ekedahl, Miyaoka, and Shepherd-Barron.

This module formalizes Subsection 3 (`sec:fol-p-closed-jacobson`) of the algebraic foliation
chapter in `namespace Derivation`, building directly on `Derivation.powExpChar` and
`Derivation.ad_powExpChar` (`PaperLib.Algebra.CharP.Derivation`) and `Derivation.IsInvolutive`
(`PaperLib.AlgebraicGeometry.Foliation.BottConnection`):

1. **Invariant rings, invariant subfields, and `p`-closedness** (`def:fol-p-closed`):
   - `Derivation.invariantSubalgebra S` (`A^S = {a ∈ A | ∀ v ∈ S, v a = 0}`) for any subset
     `S ⊆ Derivation k A A` over a commutative `k`-algebra `A`, and `Derivation.invariantSubfield`
     (`K^S = {x ∈ K | ∀ v ∈ S, v x = 0}`) when `K` is a field over `k`.
   - `Derivation.IsPClosed p F` (`∀ v ∈ F, v.powExpChar p ∈ F`) for `A`-submodules
     `F ≤ Derivation k A A` in exponential characteristic `p` (`[ExpChar A p]`, specializing
     automatically to prime characteristic `p` via `ExpChar.prime` while holding unconditionally at
     `p = 1` in characteristic zero via `Derivation.isPClosed_one`).
2. **Restricted Lie scalar/adjoint identities and `p`-power invariants** (`lem:fol-restricted-lie`):
   - `Derivation.powExpChar_smul_of_apply_eq_zero`: `(c • v).powExpChar p = c ^ p • v.powExpChar p`
     when `v c = 0`.
   - `Derivation.lie_powExpChar` and `Derivation.lie_powExpChar_eq_iterate`: the restricted Lie
     adjoint identity `⁅v.powExpChar p, w⁆ = (LieAlgebra.ad k (Derivation k A A) v)^[p] w`, deduced
     from `Derivation.ad_powExpChar`.
   - Closure of `Derivation.IsPClosed p` under `⊥`, `⊤`, `⊓`, `sInf`, and `iInf`, together with
     `p`-th power invariance `a ^ p ∈ invariantSubalgebra S` and `x ^ p ∈ invariantSubfield k S`.
3. **Jacobson's degree and derivation-recovery theorem** (`thm:fol-jacobson-degree`):
   - For a `p`-closed `K`-subspace `F ≤ Derivation k K K` of `K`-dimension `Module.finrank K F = 1`
     over a field `K` of prime characteristic `p` with invariant subfield `L = K^F`:
     `FiniteDimensional L K` (`Derivation.jacobson_finiteDimensional`), exact degree
     `Module.finrank L K = p` (`Derivation.jacobson_finrank_eq`) proved via Wronskian determinants
     (`Derivation.wronskian_ne_zero_of_linearIndependent` from
     `TauCeti.RingTheory.Derivation.Wronskian.Basic`), irreducibility of `X ^ p - C (x ^ p)` over
     `L` (`Derivation.jacobson_irreducible_X_pow_sub_C`), primitive generation `L⟮x⟯ = ⊤`
     (`Derivation.jacobson_adjoin_singleton_eq_top`) for `x ∉ L`, and full annihilator recovery
     `F = {w | ∀ y ∈ L, w y = 0}` (`Derivation.jacobson_eq_annihilator` and
     `Derivation.jacobson_annihilatorSubmodule_eq`).
   - Characterization `Derivation.isPClosed_span_singleton_iff` (`IsPClosed p (K ∙ v) ↔ ∃ c,
     v.powExpChar p = c • v`), positive `[Nontrivial]` witness
     `Derivation.isPClosed_span_pderiv_zero`
     on `MvPolynomial (Fin 2) (ZMod p)`, and negative witness `Derivation.nonPClosedDerivation p =
     ∂_{X_0} + X_0^{p - 1} ∂_{X_1}` whose `A`-span is Lie-involutive
     (`Derivation.isInvolutive_span_nonPClosedDerivation`) yet not `p`-closed via Wilson's theorem
     (`ZMod.wilsons_lemma`).

## Main declarations

* `Derivation.invariantSubalgebra`, `Derivation.invariantSubfield`: invariant `k`-subalgebra `A^S`
  and invariant subfield `K^S` of a set of derivations `S`.
* `Derivation.IsPClosed`: `p`-closedness of `A`-submodules of `Derivation k A A` under
  `Derivation.powExpChar p`.
* `Derivation.powExpChar_smul_of_apply_eq_zero`, `Derivation.lie_powExpChar`,
  `Derivation.lie_powExpChar_eq_iterate`: restricted Lie scalar and adjoint identities.
* `Derivation.isPClosed_one`, `Derivation.isPClosed_bot`, `Derivation.isPClosed_top`,
  `Derivation.IsPClosed.inf`, `Derivation.isPClosed_sInf`, `Derivation.isPClosed_iInf`:
  characteristic-zero automatic closure and lattice closure of `IsPClosed`.
* `Derivation.pow_char_mem_invariantSubalgebra`, `Derivation.pow_char_mem_invariantSubfield`:
  `p`-th powers lie in the invariant subalgebra and invariant subfield.
* `Derivation.annihilatorSubmodule`: the `K`-submodule `{w : Derivation k K K | ∀ y ∈ S, w y = 0}`
  of derivations annihilating a subset `S ⊆ K`.
* `Derivation.jacobson_moduleFinite_subspace`, `Derivation.jacobson_finiteDimensional`,
  `Derivation.jacobson_finrank_eq`, `Derivation.jacobson_irreducible_X_pow_sub_C`,
  `Derivation.jacobson_adjoin_singleton_eq_top`, `Derivation.jacobson_eq_annihilator`,
  `Derivation.jacobson_annihilatorSubmodule_eq`: Jacobson's degree-`p` and derivation-recovery
  theorem for rank-one `p`-closed foliations.
* `Derivation.isPClosed_span_singleton_iff`: rank-one `p`-closedness criterion over a field.
* `Derivation.isPClosed_span_pderiv_zero`, `Derivation.nonPClosedDerivation`,
  `Derivation.powExpChar_nonPClosedDerivation_X_zero`,
  `Derivation.powExpChar_nonPClosedDerivation_X_one`,
  `Derivation.powExpChar_nonPClosedDerivation_X_one_ne_zero`,
  `Derivation.not_isPClosed_span_nonPClosedDerivation`,
  `Derivation.isInvolutive_span_nonPClosedDerivation`: positive and negative `[Nontrivial]`
  polynomial witnesses on `MvPolynomial (Fin 2) (ZMod p)`.
-/

public section

namespace Derivation

/-! ### 1. Invariant subalgebras, invariant subfields, and `p`-closedness -/

section InvariantSubalgebra

variable {k A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]

/-- The **invariant `k`-subalgebra** `A^S = {a ∈ A | ∀ v ∈ S, v a = 0}` of a subset
`S ⊆ Derivation k A A` of `k`-derivations of a commutative `k`-algebra `A`. -/
def invariantSubalgebra (S : Set (Derivation k A A)) : Subalgebra k A where
  carrier := {a : A | ∀ v ∈ S, v a = 0}
  mul_mem' {a b} ha hb v hv := by simp [v.leibniz, ha v hv, hb v hv]
  one_mem' v _ := v.map_one_eq_zero
  add_mem' {a b} ha hb v hv := by simp [ha v hv, hb v hv]
  zero_mem' v _ := v.map_zero
  algebraMap_mem' r v _ := v.map_algebraMap r

/-- Underlying carrier of `Derivation.invariantSubalgebra`. -/
theorem invariantSubalgebra_def (S : Set (Derivation k A A)) :
    (invariantSubalgebra S : Set A) = {a : A | ∀ v ∈ S, v a = 0} := by
  rfl

/-- Membership characterization for `Derivation.invariantSubalgebra`. -/
@[grind =]
theorem mem_invariantSubalgebra_iff {S : Set (Derivation k A A)} {a : A} :
    a ∈ invariantSubalgebra S ↔ ∀ v ∈ S, v a = 0 := by
  rfl

/-- In characteristic `p`, every `p`-th power `a ^ p` in `A` belongs to the invariant subalgebra
`invariantSubalgebra S` of any subset `S ⊆ Derivation k A A`. -/
theorem pow_char_mem_invariantSubalgebra (S : Set (Derivation k A A)) (p : ℕ) [CharP A p]
    (a : A) :
    a ^ p ∈ invariantSubalgebra S := by
  rw [mem_invariantSubalgebra_iff]
  intro v _
  rw [v.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero, zero_smul]

end InvariantSubalgebra

section InvariantSubfield

/-- The **invariant subfield** `K^S = {x ∈ K | ∀ v ∈ S, v x = 0}` of a subset
`S ⊆ Derivation k K K` of `k`-derivations of a field `K` over a commutative semiring `k`. -/
def invariantSubfield (k : Type*) {K : Type*} [CommSemiring k] [Field K] [Algebra k K]
    (S : Set (Derivation k K K)) : Subfield K where
  carrier := {x : K | ∀ v ∈ S, v x = 0}
  mul_mem' {a b} ha hb v hv := by simp [v.leibniz, ha v hv, hb v hv]
  one_mem' v _ := v.map_one_eq_zero
  add_mem' {a b} ha hb v hv := by simp [ha v hv, hb v hv]
  zero_mem' v _ := v.map_zero
  neg_mem' {a} ha v hv := by simp [ha v hv]
  inv_mem' {a} ha v hv := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · have h1 : v (a * a⁻¹) = 0 := by rw [mul_inv_cancel₀ ha0, v.map_one_eq_zero]
      rw [v.leibniz, ha v hv, smul_zero, add_zero, smul_eq_mul, mul_eq_zero] at h1
      exact h1.resolve_left ha0

/-- Underlying carrier of `Derivation.invariantSubfield`. -/
theorem invariantSubfield_def (k : Type*) {K : Type*} [CommSemiring k] [Field K] [Algebra k K]
    (S : Set (Derivation k K K)) :
    (invariantSubfield k S : Set K) = {x : K | ∀ v ∈ S, v x = 0} := by
  rfl

/-- Membership characterization for `Derivation.invariantSubfield`. -/
@[grind =]
theorem mem_invariantSubfield_iff {k K : Type*} [CommSemiring k] [Field K] [Algebra k K]
    {S : Set (Derivation k K K)} {x : K} :
    x ∈ invariantSubfield k S ↔ ∀ v ∈ S, v x = 0 := by
  rfl

/-- Over a field `K` of characteristic `p` over `k`, every `p`-th power `x ^ p` belongs to the
invariant subfield `invariantSubfield k S` of any subset `S ⊆ Derivation k K K`. -/
theorem pow_char_mem_invariantSubfield (k : Type*) {K : Type*} [CommSemiring k] [Field K]
    [Algebra k K] (S : Set (Derivation k K K)) (p : ℕ) [CharP K p] (x : K) :
    x ^ p ∈ invariantSubfield k S := by
  rw [mem_invariantSubfield_iff]
  intro v _
  rw [v.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]

end InvariantSubfield

section IsPClosedSemiring

variable {k A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]

/-- An `A`-submodule `F` of `Derivation k A A` in exponential characteristic `p` is **`p`-closed**
if `v.powExpChar p ∈ F` for every `v ∈ F`. -/
def IsPClosed (p : ℕ) [ExpChar A p] (F : Submodule A (Derivation k A A)) : Prop :=
  ∀ ⦃v : Derivation k A A⦄, v ∈ F → v.powExpChar p ∈ F

/-- Explicit definition of `Derivation.IsPClosed`. -/
theorem isPClosed_def (p : ℕ) [ExpChar A p] (F : Submodule A (Derivation k A A)) :
    IsPClosed p F = ∀ ⦃v : Derivation k A A⦄, v ∈ F → v.powExpChar p ∈ F := by
  rfl

/-- Characterization of `Derivation.IsPClosed p F` by closure under `Derivation.powExpChar p`. -/
@[grind =]
theorem isPClosed_iff (p : ℕ) [ExpChar A p] {F : Submodule A (Derivation k A A)} :
    IsPClosed p F ↔ ∀ ⦃v : Derivation k A A⦄, v ∈ F → v.powExpChar p ∈ F := by
  rfl

/-- In exponential characteristic `1` (characteristic zero), every `A`-submodule of
`Derivation k A A` is automatically `1`-closed because `v.powExpChar 1 = v`. -/
theorem isPClosed_one [ExpChar A 1] (F : Submodule A (Derivation k A A)) :
    IsPClosed 1 F := by
  intro v hv
  have hv1 : v.powExpChar 1 = v := by ext a; simp
  rwa [hv1]

/-- The zero `A`-submodule `⊥ ≤ Derivation k A A` is `p`-closed. -/
theorem isPClosed_bot (p : ℕ) [ExpChar A p] :
    IsPClosed p (⊥ : Submodule A (Derivation k A A)) := by
  intro v hv
  rw [Submodule.mem_bot] at hv ⊢
  rw [hv, zero_powExpChar]

/-- The full `A`-module `⊤ : Submodule A (Derivation k A A)` is `p`-closed. -/
theorem isPClosed_top (p : ℕ) [ExpChar A p] :
    IsPClosed p (⊤ : Submodule A (Derivation k A A)) :=
  fun _ _ ↦ Submodule.mem_top

/-- The intersection of two `p`-closed `A`-submodules of `Derivation k A A` is `p`-closed. -/
theorem IsPClosed.inf {p : ℕ} [ExpChar A p]
    {F₁ F₂ : Submodule A (Derivation k A A)} (h₁ : IsPClosed p F₁) (h₂ : IsPClosed p F₂) :
    IsPClosed p (F₁ ⊓ F₂) :=
  fun _ hv ↦ ⟨h₁ hv.1, h₂ hv.2⟩

/-- Arbitrary intersections `sInf ℱ` of `p`-closed `A`-submodules of `Derivation k A A` are
`p`-closed. -/
theorem isPClosed_sInf {p : ℕ} [ExpChar A p]
    {ℱ : Set (Submodule A (Derivation k A A))} (hℱ : ∀ F ∈ ℱ, IsPClosed p F) :
    IsPClosed p (sInf ℱ) := by
  intro v hv
  rw [Submodule.mem_sInf] at hv ⊢
  exact fun F hF ↦ hℱ F hF (hv F hF)

/-- Indexed intersections `⨅ i, F i` of `p`-closed `A`-submodules of `Derivation k A A` are
`p`-closed. -/
theorem isPClosed_iInf {ι : Sort*} {p : ℕ} [ExpChar A p]
    {F : ι → Submodule A (Derivation k A A)} (hF : ∀ i, IsPClosed p (F i)) :
    IsPClosed p (⨅ i, F i) := by
  intro v hv
  rw [Submodule.mem_iInf] at hv ⊢
  exact fun i ↦ hF i (hv i)

/-! ### 2. Restricted Lie identities in exponential characteristic `p` -/

private theorem iterate_smul_of_apply_eq_zero (v : Derivation k A A) {c : A} (hc : v c = 0)
    (m : ℕ) (a : A) :
    ((c • v : Derivation k A A) : A → A)^[m] a = c ^ m * (v : A → A)^[m] a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, _root_.smul_apply, smul_eq_mul, v.leibniz,
      v.leibniz_pow, hc, smul_zero, smul_zero, smul_zero, add_zero, smul_eq_mul, ← mul_assoc,
      pow_succ', mul_comm c (c ^ m), Function.iterate_succ_apply']

/-- If `c ∈ A` is a constant of `v : Derivation k A A` (`v c = 0`), then
`(c • v).powExpChar p = c ^ p • v.powExpChar p`. -/
theorem powExpChar_smul_of_apply_eq_zero (p : ℕ) [ExpChar A p]
    (v : Derivation k A A) {c : A} (hc : v c = 0) :
    (c • v).powExpChar p = c ^ p • v.powExpChar p := by
  ext a
  rw [powExpChar_apply, _root_.smul_apply, smul_eq_mul, powExpChar_apply,
    iterate_smul_of_apply_eq_zero v hc p a]

end IsPClosedSemiring

section RestrictedLieRing

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- **Restricted Lie adjoint formula**: in exponential characteristic `p`, the commutator with
`v.powExpChar p` equals the `p`-fold iterate of `LieAlgebra.ad k (Derivation k A A) v`. -/
theorem lie_powExpChar (p : ℕ) [ExpChar A p] (v w : Derivation k A A) :
    ⁅v.powExpChar p, w⁆ =
      ((LieAlgebra.ad k (Derivation k A A) v : Derivation k A A → Derivation k A A)^[p]) w := by
  rw [← LieAlgebra.ad_apply (R := k), v.ad_powExpChar p, _root_.pow_apply_eq_iterate]

/-- Unbundled function-iterate form of `Derivation.lie_powExpChar`:
`⁅v.powExpChar p, w⁆ = (fun u ↦ ⁅v, u⁆)^[p] w`. -/
theorem lie_powExpChar_eq_iterate (p : ℕ) [ExpChar A p] (v w : Derivation k A A) :
    ⁅v.powExpChar p, w⁆ = (fun u : Derivation k A A ↦ ⁅v, u⁆)^[p] w :=
  lie_powExpChar p v w

end RestrictedLieRing

/-! ### 3. Jacobson's degree and derivation-recovery theorem -/

section Jacobson

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]

variable (k) in
/-- The `K`-submodule `{w : Derivation k K K | ∀ y ∈ S, w y = 0}` of `k`-derivations of `K`
annihilating a subset `S ⊆ K`. -/
def annihilatorSubmodule (S : Set K) : Submodule K (Derivation k K K) where
  carrier := {w : Derivation k K K | ∀ y ∈ S, w y = 0}
  add_mem' {u v} hu hv y hy := by simp [hu y hy, hv y hy]
  zero_mem' _ _ := rfl
  smul_mem' c {u} hu y hy := by simp [_root_.smul_apply, hu y hy]

variable (k) in
/-- Underlying carrier of `Derivation.annihilatorSubmodule`. -/
theorem annihilatorSubmodule_def (S : Set K) :
    (annihilatorSubmodule k S : Set (Derivation k K K)) =
      {w : Derivation k K K | ∀ y ∈ S, w y = 0} := by
  rfl

/-- Membership characterization for `Derivation.annihilatorSubmodule`. -/
@[grind =]
theorem mem_annihilatorSubmodule_iff {S : Set K} {w : Derivation k K K} :
    w ∈ annihilatorSubmodule k S ↔ ∀ y ∈ S, w y = 0 := by
  rfl

private def toConstantDerivation (v : Derivation k K K) :
    Derivation (invariantSubfield k ({v} : Set (Derivation k K K))) K K where
  toFun := v
  map_add' := v.map_add
  map_smul' c x := by
    change v (c.val * x) = c.val * v x
    have hc : v c.val = 0 := (mem_invariantSubfield_iff.mp c.prop) v rfl
    rw [v.leibniz, hc, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := v.map_one_eq_zero
  leibniz' := v.leibniz

private theorem invariantSubfield_span_singleton (v : Derivation k K K) :
    invariantSubfield k (Submodule.span K ({v} : Set (Derivation k K K)) :
      Set (Derivation k K K)) = invariantSubfield k ({v} : Set (Derivation k K K)) := by
  ext x
  simp only [mem_invariantSubfield_iff, SetLike.mem_coe, Submodule.mem_span_singleton,
    Set.mem_singleton_iff]
  constructor
  · intro h w hw
    subst hw
    exact h w ⟨1, one_smul K w⟩
  · rintro h _ ⟨c, rfl⟩
    simp [_root_.smul_apply, h v rfl]

private theorem exists_span_singleton_of_finrank_eq_one
    {F : Submodule K (Derivation k K K)} (hrank : Module.finrank K F = 1) :
    ∃ v : Derivation k K K, v ≠ 0 ∧ F = Submodule.span K {v} := by
  obtain ⟨u, hu0, huspan⟩ := (finrank_eq_one_iff' (K := K) (V := F)).mp hrank
  refine ⟨u.val, fun h ↦ hu0 (Subtype.ext h), ?_⟩
  ext w
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hw
    obtain ⟨c, hc⟩ := huspan ⟨w, hw⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  · rintro ⟨c, rfl⟩
    exact F.smul_mem c u.prop

private theorem irreducible_X_pow_sub_C_of_not_mem (p : ℕ) [Fact p.Prime] [CharP K p]
    (S : Set (Derivation k K K)) {x : K} (hx : x ∉ invariantSubfield k S) :
    Irreducible (Polynomial.X ^ p -
      Polynomial.C (⟨x ^ p, pow_char_mem_invariantSubfield k S p x⟩ : invariantSubfield k S)) := by
  have hp : p.Prime := Fact.out
  refine irreducible_X_pow_sub_C_of_prime hp fun b hb ↦ hx ?_
  have hbK : (b : K) ^ p = x ^ p := by
    simpa only [SubmonoidClass.coe_pow] using congrArg Subtype.val hb
  have hsub : (b : K) - x = 0 := by
    have hpow : ((b : K) - x) ^ p = 0 := by
      rw [sub_pow_char, hbK, sub_self]
    exact eq_zero_of_pow_eq_zero hpow
  rw [sub_eq_zero] at hsub
  exact hsub ▸ b.prop

private theorem finrank_adjoin_eq_prime_of_not_mem (p : ℕ) [Fact p.Prime] [CharP K p]
    (S : Set (Derivation k K K)) {x : K} (hx : x ∉ invariantSubfield k S) :
    Module.finrank (invariantSubfield k S)
      (IntermediateField.adjoin (invariantSubfield k S) ({x} : Set K)) = p := by
  set L := invariantSubfield k S
  set a : L := ⟨x ^ p, pow_char_mem_invariantSubfield k S p x⟩
  set P : Polynomial L := Polynomial.X ^ p - Polynomial.C a
  have hp : p.Prime := Fact.out
  have hmonic : P.Monic := Polynomial.monic_X_pow_sub_C a hp.ne_zero
  have hirr : Irreducible P := irreducible_X_pow_sub_C_of_not_mem p S hx
  have haeval : Polynomial.aeval x P = 0 := by
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_self (x ^ p)
  have hmin : minpoly L x = P := (minpoly.eq_of_irreducible_of_monic hirr haeval hmonic).symm
  have hint : IsIntegral L x := ⟨P, hmonic, haeval⟩
  rw [IntermediateField.adjoin.finrank hint, hmin, Polynomial.natDegree_X_pow_sub_C]

private theorem rank_le_prime_of_iterate_eq_smul (p : ℕ) [Fact p.Prime]
    (v : Derivation k K K) {c : K} (hv : ∀ a : K, (v : K → K)^[p] a = c * v a) :
    Module.rank (invariantSubfield k ({v} : Set (Derivation k K K))) K ≤ p := by
  let L := invariantSubfield k ({v} : Set (Derivation k K K))
  let D : Derivation L K K := toConstantDerivation v
  have hconst : ∀ y : K, D y = 0 → ∃ a : L, algebraMap L K a = y := fun y hy ↦
    ⟨⟨y, mem_invariantSubfield_iff.mpr fun w hw ↦ by
      rcases Set.mem_singleton_iff.mp hw with rfl; exact hy⟩, rfl⟩
  classical
  refine rank_le fun s hs ↦ ?_
  by_contra! hcard
  have hle : p + 1 ≤ s.card := hcard
  let emb : Fin (p + 1) ↪ s :=
    (Fin.castLEEmb hle).trans (s.equivFin.symm.toEmbedding)
  let f : Fin (p + 1) → K := fun j ↦ (emb j : K)
  have hf : LinearIndependent L f := hs.comp emb emb.injective
  have hwron : D.wronskian f ≠ 0 := D.wronskian_ne_zero_of_linearIndependent hconst hf
  apply hwron
  rw [Derivation.wronskian_def]
  have hp : p.Prime := Fact.out
  have hp1 : 1 < p := hp.one_lt
  let i1 : Fin (p + 1) := ⟨1, by omega⟩
  let ip : Fin (p + 1) := ⟨p, by omega⟩
  let M : Matrix (Fin (p + 1)) (Fin (p + 1)) K :=
    Matrix.of fun i j : Fin (p + 1) ↦ (D : K → K)^[i.val] (f j)
  change M.det = 0
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  intro hlin
  have hne : ip ≠ i1 := fun h ↦ hp1.ne' (Fin.ext_iff.mp h)
  have hrel := Fintype.linearIndependent_iff.mp hlin
    (fun i ↦ if i = ip then (1 : K) else if i = i1 then -c else 0)
    (by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_eq_add ip i1 hne]
      · have h_i1_ne_ip : ¬(i1 = ip) := hne.symm
        simp only [ite_true, h_i1_ne_ip, ite_false, one_mul, neg_mul, M]
        change (v : K → K)^[p] (f j) + -(c * v (f j)) = 0
        rw [hv (f j), add_neg_cancel]
      · rintro i _ ⟨hip, hi1⟩
        simp [hip, hi1]
      · intro h; exact absurd (Finset.mem_univ ip) h
      · intro h; exact absurd (Finset.mem_univ i1) h)
  have hip := hrel ip
  simp at hip

private theorem finiteDimensional_of_iterate_eq_smul (p : ℕ) [Fact p.Prime]
    (v : Derivation k K K) {c : K} (hv : ∀ a : K, (v : K → K)^[p] a = c * v a) :
    FiniteDimensional (invariantSubfield k ({v} : Set (Derivation k K K))) K := by
  rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
  exact (rank_le_prime_of_iterate_eq_smul p v hv).trans_lt Cardinal.natCast_lt_aleph0

private theorem finrank_eq_prime_of_ne_zero_of_iterate_eq_smul (p : ℕ) [Fact p.Prime] [CharP K p]
    {v : Derivation k K K} (hv0 : v ≠ 0) {c : K} (hv : ∀ a : K, (v : K → K)^[p] a = c * v a) :
    Module.finrank (invariantSubfield k ({v} : Set (Derivation k K K))) K = p := by
  let L := invariantSubfield k ({v} : Set (Derivation k K K))
  have : FiniteDimensional L K := finiteDimensional_of_iterate_eq_smul p v hv
  have hle : Module.finrank L K ≤ p :=
    Module.finrank_le_of_rank_le (rank_le_prime_of_iterate_eq_smul p v hv)
  have hex : ∃ x : K, v x ≠ 0 := by
    by_contra! hall
    exact hv0 (Derivation.ext hall)
  obtain ⟨x, hx0⟩ := hex
  have hxL : x ∉ L := fun hx ↦ hx0 ((mem_invariantSubfield_iff.mp hx) v rfl)
  set E := IntermediateField.adjoin L ({x} : Set K)
  have hE : Module.finrank L E = p :=
    finrank_adjoin_eq_prime_of_not_mem p ({v} : Set (Derivation k K K)) hxL
  have hmul := Module.finrank_mul_finrank L E K
  have hpos : 0 < Module.finrank E K := Module.finrank_pos
  nlinarith

private theorem adjoin_singleton_eq_top_of_iterate_eq_smul (p : ℕ) [Fact p.Prime] [CharP K p]
    {v : Derivation k K K} {c : K} (hv : ∀ a : K, (v : K → K)^[p] a = c * v a)
    {x : K} (hx : x ∉ invariantSubfield k ({v} : Set (Derivation k K K))) :
    IntermediateField.adjoin (invariantSubfield k ({v} : Set (Derivation k K K)))
      ({x} : Set K) = ⊤ := by
  let L := invariantSubfield k ({v} : Set (Derivation k K K))
  have hv0 : v ≠ 0 := fun h ↦ hx (by simp [mem_invariantSubfield_iff, h])
  have : FiniteDimensional L K := finiteDimensional_of_iterate_eq_smul p v hv
  set E := IntermediateField.adjoin L ({x} : Set K)
  have hE : Module.finrank L E = p :=
    finrank_adjoin_eq_prime_of_not_mem p ({v} : Set (Derivation k K K)) hx
  have hK : Module.finrank L K = p := finrank_eq_prime_of_ne_zero_of_iterate_eq_smul p hv0 hv
  have hsub : E.toSubmodule = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa using hE.trans hK.symm
  ext y
  simpa using (Submodule.eq_top_iff'.mp hsub y)

private theorem mem_span_singleton_of_forall_mem_invariantSubfield_eq_zero
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {v : Derivation k K K} (hv0 : v ≠ 0) {c : K} (hv : ∀ a : K, (v : K → K)^[p] a = c * v a)
    {w : Derivation k K K}
    (hw : ∀ y ∈ invariantSubfield k ({v} : Set (Derivation k K K)), w y = 0) :
    w ∈ Submodule.span K ({v} : Set (Derivation k K K)) := by
  let L := invariantSubfield k ({v} : Set (Derivation k K K))
  have hex : ∃ x : K, v x ≠ 0 := by
    by_contra! hall
    exact hv0 (Derivation.ext hall)
  obtain ⟨x, hx0⟩ := hex
  have hxL : x ∉ L := fun hx ↦ hx0 ((mem_invariantSubfield_iff.mp hx) v rfl)
  have hadj_if : IntermediateField.adjoin L ({x} : Set K) = ⊤ :=
    adjoin_singleton_eq_top_of_iterate_eq_smul p hv hxL
  have hmonic : (Polynomial.X ^ p -
      Polynomial.C (⟨x ^ p, pow_char_mem_invariantSubfield k ({v}) p x⟩ : L)).Monic :=
    Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero
  have haeval : Polynomial.aeval x (Polynomial.X ^ p -
      Polynomial.C (⟨x ^ p, pow_char_mem_invariantSubfield k ({v}) p x⟩ : L)) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_self (x ^ p)
  have halg : IsAlgebraic L x := ⟨_, hmonic.ne_zero, haeval⟩
  have hadj_alg : Algebra.adjoin L ({x} : Set K) = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun y hy ↦ by rcases Set.mem_singleton_iff.mp hy with rfl; exact halg)).mp hadj_if
  set μ : K := w x / v x
  let wL : Derivation L K K :=
    { toFun := w
      map_add' := w.map_add
      map_smul' a y := by
        change w (a.val * y) = a.val * w y
        rw [w.leibniz, hw a.val a.prop, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := w.map_one_eq_zero
      leibniz' := w.leibniz }
  let vL : Derivation L K K := toConstantDerivation v
  have heq : wL = μ • vL := by
    apply Derivation.ext_of_adjoin_eq_top ({x} : Set K) hadj_alg
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    change w x = μ * v x
    exact (div_mul_cancel₀ (w x) hx0).symm
  rw [Submodule.mem_span_singleton]
  refine ⟨μ, ?_⟩
  ext y
  exact (Derivation.congr_fun heq y).symm

/-- A `K`-subspace `F ≤ Derivation k K K` satisfying `Module.finrank K F = 1` is finitely
generated (`Module.Finite K F`), guarding `Module.finrank` against its infinite-dimensional zero
default. -/
theorem jacobson_moduleFinite_subspace {F : Submodule K (Derivation k K K)}
    (hrank : Module.finrank K F = 1) :
    Module.Finite K F :=
  Module.finite_of_finrank_eq_succ hrank

private theorem exists_generator_of_isPClosed_of_finrank_eq_one (p : ℕ) [Fact p.Prime] [CharP K p]
    {F : Submodule K (Derivation k K K)} (hF : IsPClosed p F) (hrank : Module.finrank K F = 1) :
    ∃ (v : Derivation k K K) (c : K),
      v ≠ 0 ∧ F = Submodule.span K {v} ∧ ∀ a : K, (v : K → K)^[p] a = c * v a := by
  obtain ⟨v, hv0, rfl⟩ := exists_span_singleton_of_finrank_eq_one hrank
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hF (Submodule.mem_span_singleton_self v))
  refine ⟨v, c, hv0, rfl, fun a ↦ ?_⟩
  simpa only [powExpChar_apply, _root_.smul_apply, smul_eq_mul] using
    (Derivation.congr_fun hc a).symm

/-- **Jacobson's degree theorem (finiteness)**: if `F ≤ Derivation k K K` is a `p`-closed
`K`-subspace of dimension `Module.finrank K F = 1` over a field `K` of prime characteristic `p`,
then `K` is finite-dimensional over its invariant subfield `L = K^F`. -/
theorem jacobson_finiteDimensional (p : ℕ) [Fact p.Prime] [CharP K p]
    {F : Submodule K (Derivation k K K)} (hF : IsPClosed p F) (hrank : Module.finrank K F = 1) :
    FiniteDimensional (invariantSubfield k (F : Set (Derivation k K K))) K := by
  obtain ⟨v, c, _, rfl, hv⟩ := exists_generator_of_isPClosed_of_finrank_eq_one p hF hrank
  rw [invariantSubfield_span_singleton]
  exact finiteDimensional_of_iterate_eq_smul p v hv

/-- **Jacobson's degree theorem (exact degree `p`)**: if `F ≤ Derivation k K K` is a `p`-closed
`K`-subspace of dimension `Module.finrank K F = 1` over a field `K` of prime characteristic `p`,
then the extension `K / K^F` has exact degree `Module.finrank (invariantSubfield k F) K = p`. -/
theorem jacobson_finrank_eq (p : ℕ) [Fact p.Prime] [CharP K p]
    {F : Submodule K (Derivation k K K)} (hF : IsPClosed p F) (hrank : Module.finrank K F = 1) :
    Module.finrank (invariantSubfield k (F : Set (Derivation k K K))) K = p := by
  obtain ⟨v, c, hv0, rfl, hv⟩ := exists_generator_of_isPClosed_of_finrank_eq_one p hF hrank
  rw [invariantSubfield_span_singleton]
  exact finrank_eq_prime_of_ne_zero_of_iterate_eq_smul p hv0 hv

/-- **Jacobson's irreducibility theorem**: for any subset `S ⊆ Derivation k K K` over a field `K`
of prime characteristic `p` and any `x ∉ invariantSubfield k S`, the purely inseparable polynomial
`X ^ p - C (x ^ p)` is irreducible over `L = invariantSubfield k S`. In particular, this holds for
any rank-one `p`-closed foliation `F ≤ Derivation k K K`. -/
theorem jacobson_irreducible_X_pow_sub_C (p : ℕ) [Fact p.Prime] [CharP K p]
    (F : Submodule K (Derivation k K K)) {x : K}
    (hx : x ∉ invariantSubfield k (F : Set (Derivation k K K))) :
    Irreducible (Polynomial.X ^ p -
      Polynomial.C (⟨x ^ p, pow_char_mem_invariantSubfield k (F : Set (Derivation k K K)) p x⟩ :
        invariantSubfield k (F : Set (Derivation k K K)))) :=
  irreducible_X_pow_sub_C_of_not_mem p (F : Set (Derivation k K K)) hx

/-- **Jacobson's primitive generation theorem**: if `F ≤ Derivation k K K` is a `p`-closed
`K`-subspace of dimension `Module.finrank K F = 1` over a field `K` of prime characteristic `p`,
then every `x ∉ K^F` generates `K` over `L = K^F` (`IntermediateField.adjoin L {x} = ⊤`). -/
theorem jacobson_adjoin_singleton_eq_top (p : ℕ) [Fact p.Prime] [CharP K p]
    {F : Submodule K (Derivation k K K)} (hF : IsPClosed p F) (hrank : Module.finrank K F = 1)
    {x : K} (hx : x ∉ invariantSubfield k (F : Set (Derivation k K K))) :
    IntermediateField.adjoin (invariantSubfield k (F : Set (Derivation k K K))) ({x} : Set K) =
      ⊤ := by
  obtain ⟨v, c, _, rfl, hv⟩ := exists_generator_of_isPClosed_of_finrank_eq_one p hF hrank
  rw [invariantSubfield_span_singleton] at hx ⊢
  exact adjoin_singleton_eq_top_of_iterate_eq_smul p hv hx

/-- **Jacobson's derivation-recovery theorem (set form)**: a rank-one `p`-closed `K`-subspace
`F ≤ Derivation k K K` in prime characteristic `p` is uniquely recovered from its invariant
subfield `L = K^F` as the full annihilator `{w : Derivation k K K | ∀ y ∈ L, w y = 0}`. -/
theorem jacobson_eq_annihilator (p : ℕ) [Fact p.Prime] [CharP K p]
    {F : Submodule K (Derivation k K K)} (hF : IsPClosed p F) (hrank : Module.finrank K F = 1) :
    (F : Set (Derivation k K K)) =
      {w : Derivation k K K |
        ∀ y ∈ invariantSubfield k (F : Set (Derivation k K K)), w y = 0} := by
  obtain ⟨v, c, hv0, rfl, hv⟩ := exists_generator_of_isPClosed_of_finrank_eq_one p hF hrank
  ext w
  rw [invariantSubfield_span_singleton]
  simp only [SetLike.mem_coe]
  change w ∈ Submodule.span K {v} ↔ ∀ y ∈ invariantSubfield k {v}, w y = 0
  constructor
  · intro hw y hy
    obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [_root_.smul_apply, (mem_invariantSubfield_iff.mp hy) v rfl]
  · intro hw
    exact mem_span_singleton_of_forall_mem_invariantSubfield_eq_zero p hv0 hv hw

/-- **Jacobson's derivation-recovery theorem (submodule form)**: a rank-one `p`-closed
`K`-subspace `F ≤ Derivation k K K` equals `annihilatorSubmodule k (invariantSubfield k F)`. -/
theorem jacobson_annihilatorSubmodule_eq (p : ℕ) [Fact p.Prime] [CharP K p]
    {F : Submodule K (Derivation k K K)} (hF : IsPClosed p F) (hrank : Module.finrank K F = 1) :
    F = annihilatorSubmodule k (invariantSubfield k (F : Set (Derivation k K K)) : Set K) :=
  SetLike.coe_injective (jacobson_eq_annihilator p hF hrank)

/-- For any single derivation `v : Derivation k K K` over a field `K` of prime characteristic `p`,
the `K`-subspace `Submodule.span K {v}` is `p`-closed if and only if `v.powExpChar p = c • v` for
some `c : K`. -/
theorem isPClosed_span_singleton_iff (p : ℕ) [Fact p.Prime] [CharP K p]
    (v : Derivation k K K) :
    IsPClosed p (Submodule.span K ({v} : Set (Derivation k K K))) ↔
      ∃ c : K, v.powExpChar p = c • v := by
  constructor
  · intro hclosed
    obtain ⟨c, hc⟩ :=
      Submodule.mem_span_singleton.mp (hclosed (Submodule.mem_span_singleton_self v))
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩
    rcases eq_or_ne v 0 with rfl | hv0
    · rw [Submodule.span_singleton_eq_bot.mpr rfl]
      exact isPClosed_bot p
    · have hv : ∀ a : K, (v : K → K)^[p] a = c * v a := fun a ↦ by
        simpa only [powExpChar_apply, _root_.smul_apply, smul_eq_mul] using
          Derivation.congr_fun hc a
      rw [isPClosed_iff]
      intro u hu
      obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.mp hu
      apply mem_span_singleton_of_forall_mem_invariantSubfield_eq_zero p hv0 hv
      intro y hy
      have hy0 : (f • v) y = 0 := by
        simp [_root_.smul_apply, (mem_invariantSubfield_iff.mp hy) v rfl]
      rw [powExpChar_apply]
      have hiter : ∀ m : ℕ, 1 ≤ m → ((f • v : Derivation k K K) : K → K)^[m] y = 0 := by
        intro m hm
        rw [← Nat.sub_add_cancel hm, Function.iterate_succ_apply, hy0]
        exact Function.iterate_fixed (f • v).map_zero (m - 1)
      exact hiter p (Fact.out : p.Prime).pos

end Jacobson

/-! ### 4. Positive and negative `[Nontrivial]` polynomial witnesses -/

section PolynomialWitnesses

private theorem iterate_apply_eq_zero_of_eq_zero {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] {v : Derivation k A A} {a : A} (ha : v a = 0) (m : ℕ) (hm : 1 ≤ m) :
    (v : A → A)^[m] a = 0 := by
  rw [← Nat.sub_add_cancel hm, Function.iterate_succ_apply, ha]
  exact Function.iterate_fixed v.map_zero (m - 1)

/-- Positive `[Nontrivial]` witness for `Derivation.IsPClosed`: on the bivariate polynomial algebra
`MvPolynomial (Fin 2) (ZMod p)` (`p` prime), the rank-one free submodule generated by
`MvPolynomial.pderiv 0` is `p`-closed. -/
theorem isPClosed_span_pderiv_zero (p : ℕ) [Fact p.Prime] :
    IsPClosed p (Submodule.span (MvPolynomial (Fin 2) (ZMod p))
      ({(MvPolynomial.pderiv 0 :
        Derivation (ZMod p) (MvPolynomial (Fin 2) (ZMod p))
          (MvPolynomial (Fin 2) (ZMod p)))} :
        Set (Derivation (ZMod p) (MvPolynomial (Fin 2) (ZMod p))
          (MvPolynomial (Fin 2) (ZMod p))))) := by
  set A := MvPolynomial (Fin 2) (ZMod p)
  set d0 : Derivation (ZMod p) A A := MvPolynomial.pderiv 0
  rw [isPClosed_iff]
  intro u hu
  rw [Submodule.mem_span_singleton] at hu ⊢
  obtain ⟨f, rfl⟩ := hu
  refine ⟨(f • d0).powExpChar p (MvPolynomial.X 0), ?_⟩
  apply MvPolynomial.derivation_ext
  intro j
  rcases eq_or_ne j 0 with rfl | hne
  · simp [_root_.smul_apply, d0]
  · rw [_root_.smul_apply, MvPolynomial.pderiv_X_of_ne hne, smul_zero, powExpChar_apply]
    symm
    exact iterate_apply_eq_zero_of_eq_zero
      (by rw [_root_.smul_apply, MvPolynomial.pderiv_X_of_ne hne, smul_zero])
      p (Fact.out : p.Prime).pos

/-- The derivation `∂_{X_0} + X_0^{p - 1} ∂_{X_1}` on `MvPolynomial (Fin 2) (ZMod p)` (`p` prime),
whose cyclic `A`-submodule is Lie-involutive yet not `p`-closed. -/
noncomputable def nonPClosedDerivation (p : ℕ) [Fact p.Prime] :
    Derivation (ZMod p) (MvPolynomial (Fin 2) (ZMod p)) (MvPolynomial (Fin 2) (ZMod p)) :=
  MvPolynomial.pderiv 0 +
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ (p - 1) • MvPolynomial.pderiv 1

/-- Explicit definition of `Derivation.nonPClosedDerivation`. -/
theorem nonPClosedDerivation_def (p : ℕ) [Fact p.Prime] :
    nonPClosedDerivation p =
      MvPolynomial.pderiv 0 +
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ (p - 1) • MvPolynomial.pderiv 1 := by
  rfl

/-- Pointwise evaluation formula for `Derivation.nonPClosedDerivation`. -/
@[simp, grind =]
theorem nonPClosedDerivation_apply (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial (Fin 2) (ZMod p)) :
    nonPClosedDerivation p f =
      MvPolynomial.pderiv 0 f + MvPolynomial.X 0 ^ (p - 1) * MvPolynomial.pderiv 1 f := by
  rfl

/-- Evaluating `(nonPClosedDerivation p).powExpChar p` at `X 0` gives `0`. -/
theorem powExpChar_nonPClosedDerivation_X_zero (p : ℕ) [Fact p.Prime] :
    (nonPClosedDerivation p).powExpChar p (MvPolynomial.X 0) = 0 := by
  set v := nonPClosedDerivation p
  have hiter :
      ∀ m : ℕ, 2 ≤ m →
        (v : MvPolynomial (Fin 2) (ZMod p) → _)^[m] (MvPolynomial.X 0) = 0 := by
    intro m hm
    rw [← Nat.sub_add_cancel hm, Function.iterate_add_apply, Function.iterate_succ_apply,
      show v (MvPolynomial.X 0) = 1 by simp [v], Function.iterate_succ_apply, v.map_one_eq_zero]
    exact Function.iterate_fixed v.map_zero (m - 2)
  rw [powExpChar_apply]
  exact hiter p (Fact.out : p.Prime).two_le

private theorem nonPClosedDerivation_X0_pow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    nonPClosedDerivation p (MvPolynomial.X 0 ^ k) =
      (k : MvPolynomial (Fin 2) (ZMod p)) * MvPolynomial.X 0 ^ (k - 1) := by
  rw [(nonPClosedDerivation p).leibniz_pow,
    show nonPClosedDerivation p (MvPolynomial.X 0) = 1 by simp,
    smul_eq_mul, mul_one, nsmul_eq_mul]

private theorem iterate_nonPClosedDerivation_X1 (p : ℕ) [Fact p.Prime] :
    ∀ m : ℕ, 1 ≤ m → m ≤ p →
      (nonPClosedDerivation p : MvPolynomial (Fin 2) (ZMod p) → _)^[m] (MvPolynomial.X 1) =
        ((Nat.descFactorial (p - 1) (m - 1) : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
          MvPolynomial.X 0 ^ (p - m)
  | 0, hm, _ => by omega
  | 1, _, _ => by simp
  | m + 2, _, hmp => by
    rw [Function.iterate_succ_apply',
      iterate_nonPClosedDerivation_X1 p (m + 1) (by omega) (by omega),
      ← nsmul_eq_mul, map_nsmul, nonPClosedDerivation_X0_pow, nsmul_eq_mul, ← mul_assoc,
      ← Nat.cast_mul]
    have hdesc : (p - 1).descFactorial (m + 1 - 1) * (p - (m + 1)) =
        (p - 1).descFactorial (m + 2 - 1) := by
      change (p - 1).descFactorial m * (p - (m + 1)) = (p - 1).descFactorial (m + 1)
      have hsub : p - (m + 1) = p - 1 - m := by omega
      rw [Nat.descFactorial_succ, hsub, mul_comm]
    have hexp : p - (m + 1) - 1 = p - (m + 2) := by omega
    rw [hdesc, hexp]

/-- By Wilson's theorem (`ZMod.wilsons_lemma`), evaluating `(nonPClosedDerivation p).powExpChar p`
at `X 1` gives `(p - 1)! = -1` in `MvPolynomial (Fin 2) (ZMod p)`. -/
theorem powExpChar_nonPClosedDerivation_X_one (p : ℕ) [Fact p.Prime] :
    (nonPClosedDerivation p).powExpChar p (MvPolynomial.X 1) = -1 := by
  have hp : p.Prime := Fact.out
  rw [powExpChar_apply, iterate_nonPClosedDerivation_X1 p p hp.pos le_rfl, Nat.sub_self, pow_zero,
    mul_one, Nat.descFactorial_self]
  have hw := congrArg (MvPolynomial.C (σ := Fin 2)) (ZMod.wilsons_lemma p)
  rwa [MvPolynomial.C_eq_natCast, map_neg, map_one] at hw

/-- Evaluating `(nonPClosedDerivation p).powExpChar p` at `X 1` is nonzero in
`MvPolynomial (Fin 2) (ZMod p)`. -/
theorem powExpChar_nonPClosedDerivation_X_one_ne_zero (p : ℕ) [Fact p.Prime] :
    (nonPClosedDerivation p).powExpChar p (MvPolynomial.X 1) ≠ 0 := by
  rw [powExpChar_nonPClosedDerivation_X_one]
  exact neg_ne_zero.mpr one_ne_zero

/-- Negative `[Nontrivial]` witness for `Derivation.IsPClosed`: on `MvPolynomial (Fin 2) (ZMod p)`
(`p` prime), the cyclic submodule generated by `nonPClosedDerivation p` is not `p`-closed. -/
theorem not_isPClosed_span_nonPClosedDerivation (p : ℕ) [Fact p.Prime] :
    ¬ IsPClosed p (Submodule.span (MvPolynomial (Fin 2) (ZMod p)) {nonPClosedDerivation p}) := by
  intro hclosed
  have hmem : (nonPClosedDerivation p).powExpChar p ∈
      Submodule.span (MvPolynomial (Fin 2) (ZMod p)) {nonPClosedDerivation p} :=
    hclosed (Submodule.mem_span_singleton_self (nonPClosedDerivation p))
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨f, hf⟩ := hmem
  have hX0 := Derivation.congr_fun hf (MvPolynomial.X 0)
  have hvX0 : nonPClosedDerivation p (MvPolynomial.X 0) = 1 := by simp
  rw [_root_.smul_apply, smul_eq_mul, hvX0, mul_one,
    powExpChar_nonPClosedDerivation_X_zero] at hX0
  subst hX0
  rw [zero_smul] at hf
  exact powExpChar_nonPClosedDerivation_X_one_ne_zero p
    (Derivation.congr_fun hf.symm (MvPolynomial.X 1))

/-- Although `Submodule.span (MvPolynomial (Fin 2) (ZMod p)) {nonPClosedDerivation p}` is not
`p`-closed, it is Lie-involutive (`Derivation.IsInvolutive`). -/
theorem isInvolutive_span_nonPClosedDerivation (p : ℕ) [Fact p.Prime] :
    IsInvolutive (Submodule.span (MvPolynomial (Fin 2) (ZMod p)) {nonPClosedDerivation p}) :=
  isInvolutive_span_singleton (nonPClosedDerivation p)

end PolynomialWitnesses

end Derivation
