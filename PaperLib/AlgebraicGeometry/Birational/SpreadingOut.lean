module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.RatFunc.IntermediateField
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# Field Endomorphism Degree Tower Law and Generic-Stalk Spreading Out

This module develops the multiplicative degree tower law for ring homomorphisms between fields,
finiteness and positivity of the extension degree of algebra endomorphisms on field extensions
essentially of finite type, separating degree witnesses on univariate rational function fields,
spreading out of generic-stalk isomorphisms along dominant morphisms of integral schemes to
dense-open and birational over-isomorphisms, and a pentagon-relation criterion forcing a dominant
endomorphism to induce a generic-stalk isomorphism.

## Main definitions

- `PaperLib.RingHom.fieldFinrank`: the vector-space extension degree `[K₂ : φ(K₁)]` of a ring
  homomorphism `φ : K₁ →+* K₂` between fields (totalized to `0` when infinite-dimensional).
- `PaperLib.RatFunc.sqEndo`: the ring endomorphism `X ↦ X ^ 2` of `RatFunc K`.
- `PaperLib.RatFunc.sqEndoAlgHom`: the `K`-algebra endomorphism `X ↦ X ^ 2` of `RatFunc K`.

## Main results

- `PaperLib.RingHom.fieldFinrank_id`, `PaperLib.RingHom.fieldFinrank_comp`,
  `PaperLib.RingHom.fieldFinrank_eq_one_iff`,
  `PaperLib.RingHom.fieldFinrank_eq_finrank_fieldRange`,
  `PaperLib.RingHom.fieldFinrank_pos_of_finiteDimensional`,
  `PaperLib.RingHom.finiteDimensional_comp_of_finiteDimensional`
- `PaperLib.AlgHom.finiteDimensional_fieldRange_of_essFiniteType`,
  `PaperLib.AlgHom.fieldFinrank_pos_of_essFiniteType`
- `PaperLib.RatFunc.fieldFinrank_sqEndo`, `PaperLib.RatFunc.one_lt_fieldFinrank_sqEndo`,
  `PaperLib.RatFunc.one_lt_fieldFinrank_sqEndo_rat`, `PaperLib.RatFunc.not_surjective_sqEndo`,
  `PaperLib.RatFunc.fieldFinrank_pos_sqEndoAlgHom`,
  `PaperLib.RatFunc.fieldFinrank_pos_sqEndoAlgHom_rat`
- `PaperLib.AlgebraicGeometry.exists_opens_iso_of_isIso_stalkMap_genericPoint`,
  `PaperLib.AlgebraicGeometry.partialIso_toRationalMap_and_isOver`,
  `PaperLib.AlgebraicGeometry.birationalOver_of_isIso_stalkMap_genericPoint`,
  `PaperLib.AlgebraicGeometry.schemeBirationalOver_of_isIso_stalkMap_genericPoint`,
  `PaperLib.AlgebraicGeometry.isIso_stalkMap_genericPoint_of_pentagon`

## References

- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Springer, 1995
  (DOI: `10.1007/978-1-4612-5350-1`).
- U. Görtz and T. Wedhorn, *Algebraic Geometry I: Schemes*, Springer, 2020
  (DOI: `10.1007/978-3-658-30733-2`).
- A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique. I: Le langage des schémas*,
  Springer, 1971 (ISBN: `978-3-540-05113-8`).
- A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique. IV: Étude locale des
  schémas et des morphismes de schémas (Troisième partie)*, Publ. Math. IHÉS 28 (1966), 5–255
  (DOI: `10.1007/bf02684343`).
- R. Hartshorne, *Algebraic Geometry*, Springer, 1977 (DOI: `10.1007/978-1-4757-3849-0`).
- H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987
  (DOI: `10.1017/cbo9781139171762`).
-/

public section

namespace PaperLib

section FieldHomFinrank

namespace RingHom

/-- For a ring homomorphism `φ : K₁ →+* K₂` between fields, `fieldFinrank φ` is the vector-space
dimension `Module.finrank K₁ K₂` of `K₂` over `K₁` via `φ.toAlgebra` (equal to the extension degree
`[K₂ : φ(K₁)]` when finite-dimensional, and `0` when infinite-dimensional). -/
noncomputable def fieldFinrank {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (φ : K₁ →+* K₂) : ℕ :=
  @Module.finrank K₁ K₂ _ _ φ.toAlgebra.toModule

/-- Unfolding equation for `PaperLib.RingHom.fieldFinrank`. -/
lemma fieldFinrank_def {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ →+* K₂) :
    fieldFinrank φ = @Module.finrank K₁ K₂ _ _ φ.toAlgebra.toModule := by
  rw [fieldFinrank]

/-- The identity ring homomorphism on a field `K` has `PaperLib.RingHom.fieldFinrank` equal to
`1`. -/
@[simp, grind =] lemma fieldFinrank_id (K : Type*) [Field K] :
    fieldFinrank (_root_.RingHom.id K) = 1 :=
  Module.finrank_self K

/-- Multiplicative tower law for `PaperLib.RingHom.fieldFinrank`: for composable ring homomorphisms
`φ : K₁ →+* K₂` and `ψ : K₂ →+* K₃` between fields,
`fieldFinrank (ψ.comp φ) = fieldFinrank φ * fieldFinrank ψ`. -/
@[simp, grind =] theorem fieldFinrank_comp {K₁ K₂ K₃ : Type*} [Field K₁] [Field K₂]
    [Field K₃] (φ : K₁ →+* K₂) (ψ : K₂ →+* K₃) :
    fieldFinrank (ψ.comp φ) = fieldFinrank φ * fieldFinrank ψ := by
  let _ : Algebra K₁ K₂ := φ.toAlgebra
  let _ : Algebra K₂ K₃ := ψ.toAlgebra
  let _ : Algebra K₁ K₃ := (ψ.comp φ).toAlgebra
  have : IsScalarTower K₁ K₂ K₃ := IsScalarTower.of_algebraMap_eq' rfl
  exact (Module.finrank_mul_finrank K₁ K₂ K₃).symm

/-- For any ring homomorphism `φ : K₁ →+* K₂` between fields, `fieldFinrank φ = 1` holds if and
only if `φ` is surjective. -/
@[simp, grind =] theorem fieldFinrank_eq_one_iff {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (φ : K₁ →+* K₂) : fieldFinrank φ = 1 ↔ Function.Surjective φ := by
  let _ : Algebra K₁ K₂ := φ.toAlgebra
  refine ⟨fun h ↦ (Module.Free.bijective_algebraMap_of_finrank_eq_one h).2, fun hf ↦ ?_⟩
  let e : K₁ ≃ₐ[K₁] K₂ := AlgEquiv.ofBijective (Algebra.ofId K₁ K₂) ⟨φ.injective, hf⟩
  exact e.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self K₁)

/-- For any ring homomorphism `φ : K₁ →+* K₂` between fields, `fieldFinrank φ` agrees with the
field extension degree `Module.finrank φ.fieldRange K₂` of `K₂` over the image subfield
`φ.fieldRange`. -/
theorem fieldFinrank_eq_finrank_fieldRange {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (φ : K₁ →+* K₂) : fieldFinrank φ = Module.finrank φ.fieldRange K₂ := by
  have h : φ = φ.fieldRange.subtype.comp φ.rangeRestrictFieldEquiv.toRingHom := rfl
  conv_lhs => rw [h]
  rw [fieldFinrank_comp,
    (fieldFinrank_eq_one_iff φ.rangeRestrictFieldEquiv.toRingHom).mpr
      φ.rangeRestrictFieldEquiv.surjective, one_mul]
  rfl

/-- Totalized-value guard for `PaperLib.RingHom.fieldFinrank`: if `K₂` is finite-dimensional over
the image subfield `φ.fieldRange`, then `fieldFinrank φ` is strictly positive
(`0 < fieldFinrank φ`). -/
theorem fieldFinrank_pos_of_finiteDimensional {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (φ : K₁ →+* K₂) [FiniteDimensional φ.fieldRange K₂] :
    0 < fieldFinrank φ := by
  rw [fieldFinrank_eq_finrank_fieldRange φ]
  exact Module.finrank_pos

/-- Finite-dimensionality guard under composition: if `φ : K₁ →+* K₂` and `ψ : K₂ →+* K₃` are ring
homomorphisms between fields with `K₂` finite-dimensional over `φ.fieldRange` and `K₃`
finite-dimensional over `ψ.fieldRange`, then `K₃` is finite-dimensional over
`(ψ.comp φ).fieldRange`. -/
theorem finiteDimensional_comp_of_finiteDimensional {K₁ K₂ K₃ : Type*} [Field K₁]
    [Field K₂] [Field K₃] (φ : K₁ →+* K₂) (ψ : K₂ →+* K₃)
    [FiniteDimensional φ.fieldRange K₂] [FiniteDimensional ψ.fieldRange K₃] :
    FiniteDimensional (ψ.comp φ).fieldRange K₃ := by
  let _ : Algebra K₁ K₂ := φ.toAlgebra
  let _ : Algebra K₂ K₃ := ψ.toAlgebra
  let _ : Algebra K₁ K₃ := (ψ.comp φ).toAlgebra
  have : IsScalarTower K₁ K₂ K₃ := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra K₁ φ.fieldRange := φ.rangeRestrictFieldEquiv.toRingHom.toAlgebra
  have : IsScalarTower K₁ φ.fieldRange K₂ := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra K₂ ψ.fieldRange := ψ.rangeRestrictFieldEquiv.toRingHom.toAlgebra
  have : IsScalarTower K₂ ψ.fieldRange K₃ := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite K₁ φ.fieldRange :=
    Module.Finite.of_surjective
      (AlgEquiv.ofRingEquiv (f := φ.rangeRestrictFieldEquiv) (fun _ ↦ rfl)).toLinearMap
      φ.rangeRestrictFieldEquiv.surjective
  have : Module.Finite K₂ ψ.fieldRange :=
    Module.Finite.of_surjective
      (AlgEquiv.ofRingEquiv (f := ψ.rangeRestrictFieldEquiv) (fun _ ↦ rfl)).toLinearMap
      ψ.rangeRestrictFieldEquiv.surjective
  have : FiniteDimensional K₁ K₂ := Module.Finite.trans φ.fieldRange K₂
  have : FiniteDimensional K₂ K₃ := Module.Finite.trans ψ.fieldRange K₃
  have : FiniteDimensional K₁ K₃ := Module.Finite.trans K₂ K₃
  let _ : Algebra K₁ (ψ.comp φ).fieldRange :=
    (ψ.comp φ).rangeRestrictFieldEquiv.toRingHom.toAlgebra
  have : IsScalarTower K₁ (ψ.comp φ).fieldRange K₃ := IsScalarTower.of_algebraMap_eq' rfl
  exact Module.Finite.right K₁ (ψ.comp φ).fieldRange K₃

end RingHom

namespace AlgHom

/-- For any `k`-algebra endomorphism `σ : L →ₐ[k] L` of a field extension `L / k` that is
essentially of finite type (`Algebra.EssFiniteType k L`), `L` is finite-dimensional over
`σ.fieldRange`. -/
theorem finiteDimensional_fieldRange_of_essFiniteType {k L : Type*} [Field k] [Field L]
    [Algebra k L] [Algebra.EssFiniteType k L] (σ : L →ₐ[k] L) :
    FiniteDimensional σ.fieldRange L := by
  have hadd : Algebra.trdeg k L + Algebra.trdeg σ.fieldRange L = Algebra.trdeg k L := by
    rw [← σ.equivFieldRange.symm.trdeg_eq, trdeg_add_eq k σ.fieldRange (A := L),
      σ.equivFieldRange.symm.trdeg_eq]
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k L)
  have hzero : Algebra.trdeg σ.fieldRange L = 0 := by
    rcases lt_or_ge (Algebra.trdeg σ.fieldRange L) Cardinal.aleph0 with hlt | hge
    · obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
      rw [hn, hm, ← Nat.cast_add, Nat.cast_inj] at hadd
      rw [hm]; exact Nat.cast_eq_zero.mpr (by omega)
    · exact (not_lt_of_ge (hge.trans (le_add_self.trans_eq hadd)) (trdeg_lt_aleph0 k L)).elim
  have : Algebra.IsAlgebraic σ.fieldRange L := trdeg_eq_zero_iff.mp hzero
  have : Algebra.EssFiniteType σ.fieldRange L := Algebra.EssFiniteType.of_comp k σ.fieldRange L
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

/-- For any `k`-algebra endomorphism `σ : L →ₐ[k] L` of a field extension `L / k` that is
essentially of finite type (`Algebra.EssFiniteType k L`), the degree
`PaperLib.RingHom.fieldFinrank σ.toRingHom` is strictly positive
(`0 < PaperLib.RingHom.fieldFinrank σ.toRingHom`). -/
theorem fieldFinrank_pos_of_essFiniteType {k L : Type*} [Field k] [Field L]
    [Algebra k L] [Algebra.EssFiniteType k L] (σ : L →ₐ[k] L) :
    0 < RingHom.fieldFinrank σ.toRingHom := by
  have : FiniteDimensional σ.fieldRange L := finiteDimensional_fieldRange_of_essFiniteType σ
  have hdecomp : σ.toRingHom =
      (algebraMap σ.fieldRange L).comp σ.equivFieldRange.toRingHom := rfl
  rw [hdecomp, RingHom.fieldFinrank_comp,
    (RingHom.fieldFinrank_eq_one_iff σ.equivFieldRange.toRingEquiv.toRingHom).mpr
      σ.equivFieldRange.surjective, one_mul]
  exact Module.finrank_pos (R := σ.fieldRange) (M := L)

end AlgHom

end FieldHomFinrank

section RatFuncSqEndo

namespace RatFunc

open _root_.RatFunc
open scoped Polynomial nonZeroDivisors

private lemma aeval_X_sq_mem_nonZeroDivisors {K : Type*} [Field K] :
    K[X]⁰ ≤ K[X]⁰.comap (Polynomial.aeval (Polynomial.X ^ 2 : K[X]) : K[X] →ₐ[K] K[X]) := by
  intro p hp
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  rw [mem_nonZeroDivisors_iff_ne_zero] at hp
  have hcomp : Polynomial.aeval (Polynomial.X ^ 2 : K[X]) p = p.comp (Polynomial.X ^ 2) := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.comp, Polynomial.eval₂_eq_sum_range]
    simp [Algebra.smul_def]
  rw [hcomp]
  intro h0
  rcases eq_or_ne p.natDegree 0 with hd | hd
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd
    rw [Polynomial.C_comp] at h0
    exact hp h0
  · have hdeg := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
    omega

private lemma X_sq_ne_C {K : Type*} [Field K] :
    ¬∃ c : K, (_root_.RatFunc.X : _root_.RatFunc K) ^ 2 = _root_.RatFunc.C c := by
  rintro ⟨c, hc⟩
  have h1 : ((_root_.RatFunc.X : _root_.RatFunc K) ^ 2).num = Polynomial.X ^ 2 := by
    rw [← _root_.RatFunc.algebraMap_X, ← map_pow, _root_.RatFunc.num_algebraMap]
  have h2 : ((_root_.RatFunc.X : _root_.RatFunc K) ^ 2).num = Polynomial.C c := by
    rw [hc, _root_.RatFunc.num_C]
  have hdeg := congrArg Polynomial.natDegree (h1.symm.trans h2)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at hdeg
  omega

/-- The field endomorphism of the univariate rational function field `RatFunc K` over `K` sending
the indeterminate `RatFunc.X` to `RatFunc.X ^ 2` and fixing every constant `RatFunc.C c`. -/
noncomputable def sqEndo (K : Type*) [Field K] : _root_.RatFunc K →+* _root_.RatFunc K :=
  _root_.RatFunc.mapRingHom (Polynomial.aeval (Polynomial.X ^ 2 : K[X]) : K[X] →ₐ[K] K[X])
    aeval_X_sq_mem_nonZeroDivisors

/-- Unfolding equation for `PaperLib.RatFunc.sqEndo` in terms of `RatFunc.mapRingHom` and
`Polynomial.aeval (Polynomial.X ^ 2)`. -/
lemma sqEndo_def (K : Type*) [Field K] :
    ∃ hφ, sqEndo K =
      _root_.RatFunc.mapRingHom (Polynomial.aeval (Polynomial.X ^ 2 : K[X]) : K[X] →ₐ[K] K[X]) hφ :=
  ⟨aeval_X_sq_mem_nonZeroDivisors, rfl⟩

/-- Evaluation of `PaperLib.RatFunc.sqEndo` on polynomial elements
`algebraMap K[X] (RatFunc K) p`. -/
@[simp, grind =] lemma sqEndo_algebraMap {K : Type*} [Field K] (p : K[X]) :
    sqEndo K (algebraMap K[X] (_root_.RatFunc K) p) =
      algebraMap K[X] (_root_.RatFunc K) (Polynomial.aeval (Polynomial.X ^ 2 : K[X]) p) := by
  have hdiv : algebraMap K[X] (_root_.RatFunc K) p =
      algebraMap K[X] (_root_.RatFunc K) p / algebraMap K[X] (_root_.RatFunc K) 1 := by simp
  nth_rw 1 [hdiv]
  rw [sqEndo, _root_.RatFunc.coe_mapRingHom_eq_coe_map, _root_.RatFunc.map_apply_div]
  simp

/-- Evaluation of `PaperLib.RatFunc.sqEndo K` on the indeterminate `RatFunc.X`, yielding
`RatFunc.X ^ 2`. -/
@[simp, grind =] lemma sqEndo_X (K : Type*) [Field K] :
    sqEndo K _root_.RatFunc.X = (_root_.RatFunc.X : _root_.RatFunc K) ^ 2 := by
  rw [← _root_.RatFunc.algebraMap_X, sqEndo_algebraMap]
  simp [_root_.RatFunc.algebraMap_X]

/-- Evaluation of `PaperLib.RatFunc.sqEndo K` on a constant `RatFunc.C c`, fixing
`RatFunc.C c`. -/
@[simp, grind =] lemma sqEndo_C {K : Type*} [Field K] (c : K) :
    sqEndo K (_root_.RatFunc.C c) = _root_.RatFunc.C c := by
  rw [← _root_.RatFunc.algebraMap_C, sqEndo_algebraMap]
  simp

/-- The `K`-algebra endomorphism of `RatFunc K` sending `RatFunc.X` to `RatFunc.X ^ 2`, bundling
`PaperLib.RatFunc.sqEndo K` as an `AlgHom`. -/
noncomputable def sqEndoAlgHom (K : Type*) [Field K] : _root_.RatFunc K →ₐ[K] _root_.RatFunc K :=
  { toRingHom := sqEndo K
    commutes' := fun c ↦ by
      rw [_root_.RatFunc.algebraMap_eq_C]
      exact sqEndo_C c }

/-- The underlying ring homomorphism of `PaperLib.RatFunc.sqEndoAlgHom K` is
`PaperLib.RatFunc.sqEndo K`. -/
@[simp, grind =] lemma coe_sqEndoAlgHom (K : Type*) [Field K] :
    (sqEndoAlgHom K : _root_.RatFunc K →+* _root_.RatFunc K) = sqEndo K := by
  rw [sqEndoAlgHom]; rfl

/-- Unfolding of `(PaperLib.RatFunc.sqEndoAlgHom K).toRingHom` as `PaperLib.RatFunc.sqEndo K`. -/
@[grind =] lemma toRingHom_sqEndoAlgHom (K : Type*) [Field K] :
    (sqEndoAlgHom K).toRingHom = sqEndo K := by
  rw [sqEndoAlgHom]

/-- Evaluation of `PaperLib.RatFunc.sqEndoAlgHom K` agrees with `PaperLib.RatFunc.sqEndo K`. -/
@[simp, grind =] lemma sqEndoAlgHom_apply (K : Type*) [Field K] (x : _root_.RatFunc K) :
    sqEndoAlgHom K x = sqEndo K x := by
  change (sqEndoAlgHom K).toRingHom x = sqEndo K x
  rw [toRingHom_sqEndoAlgHom]

/-- The squaring endomorphism `PaperLib.RatFunc.sqEndo K` (`X ↦ X ^ 2`) on `RatFunc K` has
extension degree `PaperLib.RingHom.fieldFinrank (PaperLib.RatFunc.sqEndo K) = 2`. -/
@[simp, grind =] theorem fieldFinrank_sqEndo (K : Type*) [Field K] :
    RingHom.fieldFinrank (sqEndo K) = 2 := by
  let E : IntermediateField K (_root_.RatFunc K) :=
    IntermediateField.adjoin K {(_root_.RatFunc.X : _root_.RatFunc K) ^ 2}
  let e : _root_.RatFunc K ≃ₐ[K] E :=
    _root_.RatFunc.algEquivOfTranscendental ((_root_.RatFunc.X : _root_.RatFunc K) ^ 2)
      (_root_.RatFunc.transcendental_of_ne_C _ X_sq_ne_C)
  have heq : sqEndo K = E.val.toRingHom.comp e.toRingHom := by
    refine IsFractionRing.ringHom_ext (A := K[X]) fun p ↦ ?_
    have hcomm : (sqEndo K).comp (algebraMap K[X] (_root_.RatFunc K)) =
        (E.val.toRingHom.comp e.toRingHom).comp (algebraMap K[X] (_root_.RatFunc K)) := by
      refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
      · simp only [_root_.RingHom.comp_apply, _root_.RatFunc.algebraMap_C, sqEndo_C]
        change _root_.RatFunc.C c = E.val (e (algebraMap K (_root_.RatFunc K) c))
        rw [e.commutes]
        rfl
      · simp [_root_.RingHom.comp_apply, e, E, _root_.RatFunc.algEquivOfTranscendental_X]
    exact DFunLike.congr_fun hcomm p
  rw [heq, RingHom.fieldFinrank_comp,
    (RingHom.fieldFinrank_eq_one_iff e.toRingHom).mpr e.surjective, one_mul]
  change Module.finrank E (_root_.RatFunc K) = 2
  rw [_root_.RatFunc.finrank_eq_max_natDegree]
  have hnum : ((_root_.RatFunc.X : _root_.RatFunc K) ^ 2).num = Polynomial.X ^ 2 := by
    rw [← _root_.RatFunc.algebraMap_X, ← map_pow, _root_.RatFunc.num_algebraMap]
  have hdenom : ((_root_.RatFunc.X : _root_.RatFunc K) ^ 2).denom = 1 := by
    rw [← _root_.RatFunc.algebraMap_X, ← map_pow, _root_.RatFunc.denom_algebraMap]
  rw [hnum, hdenom, Polynomial.natDegree_X_pow, Polynomial.natDegree_one]
  rfl

/-- Separating witness on `RatFunc K`: the squaring endomorphism `PaperLib.RatFunc.sqEndo K`
(`X ↦ X ^ 2`) on `RatFunc K` is a non-surjective endomorphism of an essentially finite-type field
extension over `K` satisfying `1 < PaperLib.RingHom.fieldFinrank (PaperLib.RatFunc.sqEndo K)`. -/
theorem one_lt_fieldFinrank_sqEndo (K : Type*) [Field K] :
    1 < RingHom.fieldFinrank (sqEndo K) := by
  rw [fieldFinrank_sqEndo]
  exact Nat.one_lt_two

/-- Concrete separating witness on `RatFunc ℚ`:
`1 < PaperLib.RingHom.fieldFinrank (PaperLib.RatFunc.sqEndo ℚ)`. -/
theorem one_lt_fieldFinrank_sqEndo_rat :
    1 < RingHom.fieldFinrank (sqEndo ℚ) :=
  one_lt_fieldFinrank_sqEndo ℚ

/-- The squaring endomorphism `PaperLib.RatFunc.sqEndo K` (`X ↦ X ^ 2`) on `RatFunc K` is not
surjective. -/
theorem not_surjective_sqEndo (K : Type*) [Field K] :
    ¬ Function.Surjective (sqEndo K) := by
  rw [← RingHom.fieldFinrank_eq_one_iff, fieldFinrank_sqEndo]
  decide

/-- Concrete `[Nontrivial]` witness exercising
`PaperLib.AlgHom.fieldFinrank_pos_of_essFiniteType`: `RatFunc K` is essentially of finite type
over `K`, so `(PaperLib.RatFunc.sqEndoAlgHom K).toRingHom` has strictly positive
`fieldFinrank`. -/
theorem fieldFinrank_pos_sqEndoAlgHom (K : Type*) [Field K] :
    0 < RingHom.fieldFinrank (sqEndoAlgHom K).toRingHom := by
  have : Algebra.EssFiniteType K[X] (_root_.RatFunc K) :=
    Algebra.EssFiniteType.of_isLocalization (_root_.RatFunc K) K[X]⁰
  have : Algebra.EssFiniteType K (_root_.RatFunc K) :=
    Algebra.EssFiniteType.comp K K[X] (_root_.RatFunc K)
  exact AlgHom.fieldFinrank_pos_of_essFiniteType (sqEndoAlgHom K)

/-- Concrete witness over `ℚ` exercising `PaperLib.AlgHom.fieldFinrank_pos_of_essFiniteType` on
`PaperLib.RatFunc.sqEndoAlgHom ℚ`. -/
theorem fieldFinrank_pos_sqEndoAlgHom_rat :
    0 < RingHom.fieldFinrank (sqEndo ℚ) :=
  fieldFinrank_pos_sqEndoAlgHom ℚ

end RatFunc

end RatFuncSqEndo

section GenericStalkSpreadingOut

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

/- Scheme morphisms and stalks in Mathlib are indexed by a single universe level `u`. -/
universe u

private lemma exists_opens_le_comp_eq_ι {Z : Scheme.{u}} {O : Z.Opens} {η : Z} (hη : η ∈ O)
    [Z.IsGermInjectiveAt η] (m : O.toScheme ⟶ Z)
    (hm : O.fromSpecStalkOfMem η hη ≫ m = Z.fromSpecStalk η) :
    ∃ (O' : Z.Opens), η ∈ O' ∧ ∃ (hle : O' ≤ O), Z.homOfLE hle ≫ m = O'.ι := by
  have : IsIso (O.ι.stalkMap ⟨η, hη⟩) := O.stalkIso_inv ⟨η, hη⟩ ▸ (O.stalkIso ⟨η, hη⟩).isIso_inv
  have hZ_inj : Z.IsGermInjectiveAt (O.ι ⟨η, hη⟩) := ‹_›
  have : O.toScheme.IsGermInjectiveAt ⟨η, hη⟩ :=
    (isGermInjectiveAt_iff_of_isOpenImmersion (f := O.ι)).mp hZ_inj
  have hst : O.toScheme.fromSpecStalk ⟨η, hη⟩ ≫ m = O.toScheme.fromSpecStalk ⟨η, hη⟩ ≫ O.ι := by
    rw [← cancel_epi (Spec.map (inv (O.ι.stalkMap ⟨η, hη⟩)))]
    exact hm.trans (Scheme.Opens.fromSpecStalkOfMem_ι O η hη).symm
  obtain ⟨W, hηW, hW_eq⟩ := spread_out_unique_of_isGermInjective' m O.ι hst
  have hle : O.ι ''ᵁ W ≤ O := by rintro _ ⟨z, _, rfl⟩; exact z.2
  refine ⟨O.ι ''ᵁ W, ⟨⟨η, hη⟩, hηW, rfl⟩, hle, ?_⟩
  have heq : Z.homOfLE hle = (O.ι.isoImage W).inv ≫ W.ι := by
    rw [← cancel_mono O.ι, Scheme.homOfLE_ι, Category.assoc, Iso.eq_inv_comp]
    exact O.ι.isoImage_hom_ι W
  rw [heq, Category.assoc, hW_eq, Iso.inv_comp_eq]
  exact (O.ι.isoImage_hom_ι W).symm

/-- Let `sX : X ⟶ B` and `sY : Y ⟶ B` be morphisms of schemes with `X` and `Y` integral and
`sX` locally of finite type. Any dominant `B`-morphism `ψ : X ⟶ Y` (`ψ ≫ sY = sX`) whose
generic-stalk homomorphism `ψ.stalkMap (genericPoint X)` is an isomorphism restricts to an
isomorphism `e : U.toScheme ≅ V.toScheme` of dense open subschemes satisfying
`e.hom ≫ V.ι = U.ι ≫ ψ`. -/
theorem exists_opens_iso_of_isIso_stalkMap_genericPoint {B X Y : Scheme.{u}}
    (sX : X ⟶ B) (sY : Y ⟶ B) [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType sX]
    (ψ : X ⟶ Y) [IsDominant ψ] (hψ : ψ ≫ sY = sX) [IsIso (ψ.stalkMap (genericPoint X))] :
    ∃ (U : X.Opens) (V : Y.Opens), Dense (U : Set X) ∧ Dense (V : Set Y) ∧
      ∃ e : U.toScheme ≅ V.toScheme, e.hom ≫ V.ι = U.ι ≫ ψ := by
  let ηX := genericPoint X
  let ηY := genericPoint Y
  have he : ψ ηX = ηY := ψ.genericPoint_eq_of_isDominant
  let sp := Y.presheaf.stalkSpecializes (Inseparable.of_eq he.symm).specializes
  let φ_spec : Spec (Y.presheaf.stalk ηY) ⟶ X :=
    Spec.map (inv (ψ.stalkMap ηX) ≫ sp) ≫ X.fromSpecStalk ηX
  have hφ_ψ : φ_spec ≫ ψ = Y.fromSpecStalk ηY := by
    dsimp only [φ_spec]
    rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.map_comp_assoc,
      ← Spec.map_comp_assoc (ψ.stalkMap ηX), IsIso.hom_inv_id, Spec.map_id, Category.id_comp,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  obtain ⟨V₀, hη₀, g₀, hg₀_φ, _⟩ :=
    spread_out_of_isGermInjective' sY sX φ_spec (by rw [← hψ, ← Category.assoc, hφ_ψ])
  obtain ⟨V₁, hηV₁, hV₁_le, hg₁_ψ⟩ := exists_opens_le_comp_eq_ι hη₀ (g₀ ≫ ψ)
    (by rw [← Category.assoc, ← hg₀_φ, hφ_ψ])
  let g₁ : V₁.toScheme ⟶ X := Y.homOfLE hV₁_le ≫ g₀
  have hg₁_ψ' : g₁ ≫ ψ = V₁.ι := (Category.assoc _ _ _).trans hg₁_ψ
  have hg₁_φ : φ_spec = V₁.fromSpecStalkOfMem ηY hηV₁ ≫ g₁ := by
    rw [hg₀_φ]; dsimp only [g₁]; rw [← Category.assoc]; congr 1
    rw [← cancel_mono V₀.ι, Category.assoc, Scheme.homOfLE_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.Opens.fromSpecStalkOfMem_ι]
  have hηU₀ : ηX ∈ ψ ⁻¹ᵁ V₁ := ψ.mem_preimage.mpr (he.symm ▸ hηV₁)
  have hU₀_stalk : (ψ ⁻¹ᵁ V₁).fromSpecStalkOfMem ηX hηU₀ ≫ ((ψ ∣_ V₁) ≫ g₁) =
      X.fromSpecStalk ηX := by
    have hcomm : (ψ ⁻¹ᵁ V₁).fromSpecStalkOfMem ηX hηU₀ ≫ (ψ ∣_ V₁) =
        Spec.map (Y.presheaf.stalkSpecializes (Inseparable.of_eq he).specializes ≫
          ψ.stalkMap ηX) ≫ V₁.fromSpecStalkOfMem ηY hηV₁ := by
      rw [← cancel_mono V₁.ι, Category.assoc, morphismRestrict_ι,
        Scheme.Opens.fromSpecStalkOfMem_ι_assoc, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
        Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
        Scheme.SpecMap_stalkMap_fromSpecStalk]
    rw [← Category.assoc, hcomm, Category.assoc, ← hg₁_φ, ← Spec.map_comp_assoc]
    have hid_stalk : (inv (ψ.stalkMap ηX) ≫
        Y.presheaf.stalkSpecializes (Inseparable.of_eq he.symm).specializes) ≫
        Y.presheaf.stalkSpecializes (Inseparable.of_eq he).specializes ≫ ψ.stalkMap ηX =
        𝟙 (X.presheaf.stalk ηX) := by
      rw [Category.assoc, ← Category.assoc (Y.presheaf.stalkSpecializes _),
        TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl,
        Category.id_comp, IsIso.inv_hom_id]
    rw [hid_stalk, Spec.map_id, Category.id_comp]
  obtain ⟨U₂, hηU₂, hU₂_le, hU₂_inv'⟩ := exists_opens_le_comp_eq_ι hηU₀ ((ψ ∣_ V₁) ≫ g₁) hU₀_stalk
  have hU₂_inv : ψ.resLE V₁ U₂ hU₂_le ≫ g₁ = U₂.ι := by
    have hres : ψ.resLE V₁ U₂ hU₂_le = X.homOfLE hU₂_le ≫ (ψ ∣_ V₁) := by
      rw [← cancel_mono V₁.ι, Scheme.Hom.resLE_comp_ι, Category.assoc, morphismRestrict_ι,
        Scheme.homOfLE_ι_assoc]
    rwa [hres, Category.assoc]
  have hg₁_η : g₁ ⟨ηY, hηV₁⟩ = ηX := by
    let cY : Spec (Y.presheaf.stalk ηY) := IsLocalRing.closedPoint (Y.presheaf.stalk ηY)
    have hc := congr($hg₁_φ cY)
    rw [Scheme.Hom.comp_apply, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint,
      Scheme.Hom.comp_apply] at hc
    have hpt : V₁.fromSpecStalkOfMem ηY hηV₁ cY = ⟨ηY, hηV₁⟩ := Subtype.ext <|
      (Scheme.Hom.comp_apply _ V₁.ι cY).symm.trans <| by
        rw [Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.fromSpecStalk_closedPoint]
    rwa [hpt, eq_comm] at hc
  let V : Y.Opens := V₁.ι ''ᵁ (g₁ ⁻¹ᵁ U₂)
  have hηV : ηY ∈ V :=
    ⟨(⟨ηY, hηV₁⟩ : V₁.toScheme), SetLike.mem_coe.mpr (g₁.mem_preimage.mpr (hg₁_η.symm ▸ hηU₂)), rfl⟩
  let U : X.Opens := U₂ ⊓ ψ ⁻¹ᵁ V
  have hηU : ηX ∈ U := ⟨hηU₂, SetLike.mem_coe.mpr (ψ.mem_preimage.mpr (he.symm ▸ hηV))⟩
  let fUV : U.toScheme ⟶ V.toScheme := ψ.resLE V U inf_le_right
  have hfUV_ι : fUV ≫ V.ι = U.ι ≫ ψ := Scheme.Hom.resLE_comp_ι ψ inf_le_right
  have hV_le_V₁ : V ≤ V₁ := by rintro _ ⟨z, _, rfl⟩; exact z.2
  let gV : V.toScheme ⟶ X := Y.homOfLE hV_le_V₁ ≫ g₁
  have hgV_ψ : gV ≫ ψ = V.ι := by dsimp only [gV]; rw [Category.assoc, hg₁_ψ', Scheme.homOfLE_ι]
  have hgV_range : Set.range gV ⊆ (U : Set X) := by
    rintro _ ⟨v, rfl⟩
    have hv_mem : ψ (gV v) ∈ V := by rw [← Scheme.Hom.comp_apply, hgV_ψ]; exact v.2
    refine ⟨?_, hv_mem⟩
    obtain ⟨w, hwU₂, hw_eq⟩ := v.2
    have hvw : Y.homOfLE hV_le_V₁ v = w := V₁.ι.isOpenEmbedding.injective
      (by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact hw_eq.symm)
    dsimp only [gV]; rw [Scheme.Hom.comp_apply, hvw]; exact hwU₂
  let gVU : V.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι gV (by rwa [Scheme.Opens.range_ι])
  have hgVU_ι : gVU ≫ U.ι = gV := IsOpenImmersion.lift_fac U.ι gV _
  have hfg : fUV ≫ gVU = 𝟙 U.toScheme := by
    rw [← cancel_mono U.ι, Category.assoc, hgVU_ι, Category.id_comp]; dsimp only [gV]
    have hf_le : fUV ≫ Y.homOfLE hV_le_V₁ = X.homOfLE (inf_le_left : U ≤ U₂) ≫
        ψ.resLE V₁ U₂ hU₂_le := by
      rw [← cancel_mono V₁.ι, Category.assoc, Scheme.homOfLE_ι, hfUV_ι, Category.assoc,
        Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι_assoc]
    rw [← Category.assoc, hf_le, Category.assoc, hU₂_inv, Scheme.homOfLE_ι]
  have hgf : gVU ≫ fUV = 𝟙 V.toScheme := by
    rw [← cancel_mono V.ι, Category.assoc, hfUV_ι, ← Category.assoc, hgVU_ι, hgV_ψ,
      Category.id_comp]
  exact ⟨U, V, U.2.dense ⟨ηX, hηU⟩, V.2.dense ⟨ηY, hηV⟩, ⟨fUV, gVU, hfg, hgf⟩, hfUV_ι⟩

/-- Given a `B`-morphism `ψ : X ⟶ Y` (`ψ ≫ sY = sX`) restricting along dense opens `U : X.Opens`
and `V : Y.Opens` to an isomorphism `e : U.toScheme ≅ V.toScheme` with `e.hom ≫ V.ι = U.ι ≫ ψ`,
the bundled `Scheme.PartialIso` `⟨U, hUd, V, hVd, e⟩` induces the same `Scheme.RationalMap` as `ψ`
and lies over `B` (`Scheme.PartialIso.IsOver sX sY`). -/
theorem partialIso_toRationalMap_and_isOver {B X Y : Scheme.{u}}
    {sX : X ⟶ B} {sY : Y ⟶ B} {ψ : X ⟶ Y} (hψ : ψ ≫ sY = sX)
    {U : X.Opens} {V : Y.Opens} (hUd : Dense (U : Set X)) (hVd : Dense (V : Set Y))
    (e : U.toScheme ≅ V.toScheme) (he : e.hom ≫ V.ι = U.ι ≫ ψ) :
    (⟨U, hUd, V, hVd, e⟩ : X.PartialIso Y).toRationalMap = ψ.toRationalMap ∧
      (⟨U, hUd, V, hVd, e⟩ : X.PartialIso Y).IsOver sX sY := by
  have hp₁ : (⟨U, hUd, V, hVd, e⟩ : X.PartialIso Y).toPartialMap = ⟨U, hUd, U.ι ≫ ψ⟩ :=
    congrArg (Scheme.PartialMap.mk U hUd) he
  have hp_top : ψ.toPartialMap = ⟨⊤, dense_univ, X.topIso.hom ≫ ψ⟩ := rfl
  have hp₂ : (⟨⊤, dense_univ, X.topIso.hom ≫ ψ⟩ : X.PartialMap Y).restrict U hUd le_top =
      ⟨U, hUd, U.ι ≫ ψ⟩ :=
    congrArg (Scheme.PartialMap.mk U hUd) (by rw [Scheme.topIso_hom, Scheme.homOfLE_ι_assoc])
  refine ⟨?_, by rw [Scheme.PartialIso.IsOver, ← Category.assoc, he, Category.assoc, hψ]⟩
  exact (congrArg Scheme.PartialMap.toRationalMap hp₁).trans <|
    (congrArg Scheme.PartialMap.toRationalMap hp₂).symm.trans <|
      (Scheme.PartialMap.restrict_toRationalMap _ U hUd le_top).trans
        (congrArg Scheme.PartialMap.toRationalMap hp_top.symm)

/-- Let `sX : X ⟶ B` and `sY : Y ⟶ B` be morphisms of schemes with `X` and `Y` integral and
`sX` locally of finite type. Any dominant `B`-morphism `ψ : X ⟶ Y` (`ψ ≫ sY = sX`) whose
generic-stalk homomorphism `ψ.stalkMap (genericPoint X)` is an isomorphism induces a partial
isomorphism `f : X.PartialIso Y` over `B` (`f.IsOver sX sY`) with
`f.toRationalMap = ψ.toRationalMap`. -/
theorem birationalOver_of_isIso_stalkMap_genericPoint {B X Y : Scheme.{u}}
    (sX : X ⟶ B) (sY : Y ⟶ B) [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType sX]
    (ψ : X ⟶ Y) [IsDominant ψ] (hψ : ψ ≫ sY = sX) [IsIso (ψ.stalkMap (genericPoint X))] :
    ∃ f : X.PartialIso Y, f.toRationalMap = ψ.toRationalMap ∧ f.IsOver sX sY := by
  obtain ⟨U, V, hUd, hVd, e, he⟩ := exists_opens_iso_of_isIso_stalkMap_genericPoint sX sY ψ hψ
  exact ⟨⟨U, hUd, V, hVd, e⟩, partialIso_toRationalMap_and_isOver hψ hUd hVd e he⟩

/-- Let `sX : X ⟶ B` and `sY : Y ⟶ B` be morphisms of schemes with `X` and `Y` integral and
`sX` locally of finite type. If `ψ : X ⟶ Y` is a dominant `B`-morphism (`ψ ≫ sY = sX`) whose
generic-stalk homomorphism `ψ.stalkMap (genericPoint X)` is an isomorphism, then `X` and `Y` are
birational over `B` (`Scheme.BirationalOver sX sY`). -/
theorem schemeBirationalOver_of_isIso_stalkMap_genericPoint {B X Y : Scheme.{u}}
    (sX : X ⟶ B) (sY : Y ⟶ B) [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType sX]
    (ψ : X ⟶ Y) [IsDominant ψ] (hψ : ψ ≫ sY = sX) [IsIso (ψ.stalkMap (genericPoint X))] :
    Scheme.BirationalOver sX sY := by
  obtain ⟨f, _, hf⟩ := birationalOver_of_isIso_stalkMap_genericPoint sX sY ψ hψ
  exact ⟨f, hf⟩

end AlgebraicGeometry

end GenericStalkSpreadingOut

section PentagonGenericStalkIso

open CategoryTheory

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

/- Scheme morphisms and function fields in Mathlib are indexed by a single universe level `u`. -/
universe u

/-- Let `sX : X ⟶ Spec (.of k)` be an integral scheme locally of finite type over a field `k`, let
`φ₁₂ : X ⟶ X` be a dominant `k`-endomorphism (`φ₁₂ ≫ sX = sX`), and let `τ, ρ : X ≅ X` be scheme
automorphisms satisfying the pentagon relation
`φ₁₂ ≫ (ρ.hom ≫ φ₁₂ ≫ ρ.inv) = (ρ.hom ≫ φ₁₂ ≫ ρ.inv) ≫ (τ.hom ≫ φ₁₂ ≫ τ.inv) ≫ φ₁₂`.
Then the generic-stalk homomorphism `φ₁₂.stalkMap (genericPoint X)` is an isomorphism (via the
function-field degree identity `D ^ 2 = D ^ 3` with `0 < D`, forcing `D = 1`). -/
theorem isIso_stalkMap_genericPoint_of_pentagon {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX]
    (φ₁₂ : X ⟶ X) [IsDominant φ₁₂] (hφ₁₂ : φ₁₂ ≫ sX = sX) (τ ρ : X ≅ X)
    (h_pent : φ₁₂ ≫ (ρ.hom ≫ φ₁₂ ≫ ρ.inv) =
      (ρ.hom ≫ φ₁₂ ≫ ρ.inv) ≫ (τ.hom ≫ φ₁₂ ≫ τ.inv) ≫ φ₁₂) :
    IsIso (φ₁₂.stalkMap (genericPoint X)) := by
  let η := genericPoint X
  let K := X.functionField
  let baseHom : CommRingCat.of k ⟶ K := Spec.preimage (X.fromSpecStalk η ≫ sX)
  have hSpec_base : Spec.map baseHom = X.fromSpecStalk η ≫ sX := Spec.map_preimage _
  let _ : Algebra k K := baseHom.hom.toAlgebra
  have : Algebra.EssFiniteType k K := by
    let U : X.Opens := (X.affineCover.f (X.affineCover.idx η)).opensRange
    have hU : IsAffineOpen U := isAffineOpen_opensRange _
    have : Nonempty U := ⟨⟨η, X.affineCover.covers η⟩⟩
    let uHom : CommRingCat.of k ⟶ Γ(X, U) := Spec.preimage (hU.fromSpec ≫ sX)
    have hSpec_u : Spec.map uHom = hU.fromSpec ≫ sX := Spec.map_preimage _
    let _ : Algebra k Γ(X, U) := uHom.hom.toAlgebra
    have hft : _root_.RingHom.FiniteType uHom.hom := (HasRingHomProperty.Spec_iff
      (P := @LocallyOfFiniteType) (φ := uHom)).mp (by rw [hSpec_u]; infer_instance)
    have : Algebra.FiniteType k Γ(X, U) := hft
    have : IsFractionRing Γ(X, U) K := functionField_isFractionRing_of_isAffineOpen X U hU
    have : Algebra.EssFiniteType Γ(X, U) K :=
      Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors Γ(X, U))
    have htower_hom : baseHom = uHom ≫ X.germToFunctionField U := Spec.map_injective <| by
      rw [hSpec_base, Spec.map_comp, hSpec_u, ← Category.assoc]
      exact congrArg (· ≫ sX) (hU.fromSpecStalk_eq_fromSpecStalk (x := η) _).symm
    have : IsScalarTower k Γ(X, U) K :=
      IsScalarTower.of_algebraMap_eq' (congrArg (·.hom) htower_hom)
    exact Algebra.EssFiniteType.comp k Γ(X, U) K
  let cHom : ∀ (f : X ⟶ X), IsDominant f → (K ⟶ K) := fun f hf ↦
    @Scheme.Hom.functionFieldMap X X _ _ f hf
  have dom_comp : ∀ {f g : X ⟶ X}, IsDominant f → IsDominant g → IsDominant (f ≫ g) :=
    fun {f g} hf hg ↦ ⟨hg.denseRange.comp hf.denseRange g.continuous⟩
  have dom_id : IsDominant (𝟙 X) := ⟨denseRange_id⟩
  have cHom_eq : ∀ (f₁ f₂ : X ⟶ X) (hf₁ : IsDominant f₁) (hf₂ : IsDominant f₂),
      f₁ = f₂ → (cHom f₁ hf₁).hom = (cHom f₂ hf₂).hom := by rintro _ _ _ _ rfl; rfl
  have cHom_comp : ∀ (f g : X ⟶ X) (hf : IsDominant f) (hg : IsDominant g),
      (cHom (f ≫ g) (dom_comp hf hg)).hom = (cHom f hf).hom.comp (cHom g hg).hom :=
    fun f g hf hg ↦
      congrArg CommRingCat.Hom.hom (@Scheme.Hom.functionFieldMap_comp X X X _ _ _ f g hf hg)
  have cHom_id : (cHom (𝟙 X) dom_id).hom = _root_.RingHom.id K :=
    congrArg CommRingCat.Hom.hom (Scheme.Hom.functionFieldMap_id (X := X))
  have cHom_surj : ∀ α : X ≅ X, Function.Surjective (cHom α.hom inferInstance).hom := fun α ↦ by
    have hid := (cHom_comp α.hom α.inv inferInstance inferInstance).symm.trans
      ((cHom_eq _ _ (dom_comp inferInstance inferInstance) dom_id α.hom_inv_id).trans cHom_id)
    exact fun y ↦ ⟨(cHom α.inv inferInstance).hom y, DFunLike.congr_fun hid y⟩
  let σ : K →ₐ[k] K :=
    { toRingHom := φ₁₂.functionFieldMap.hom
      commutes' := fun a ↦ by
        have h_eq : baseHom ≫ φ₁₂.functionFieldMap = baseHom := Spec.map_injective <| by
          rw [Spec.map_comp, hSpec_base, ← Category.assoc,
            Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk, Category.assoc, hφ₁₂]
        exact congr($(congrArg CommRingCat.Hom.hom h_eq) a) }
  let D := RingHom.fieldFinrank σ.toRingHom
  have hD_pos : 0 < D := AlgHom.fieldFinrank_pos_of_essFiniteType σ
  have hD_conj : ∀ (α : X ≅ X) (hd : IsDominant (α.hom ≫ φ₁₂ ≫ α.inv)),
      RingHom.fieldFinrank (cHom (α.hom ≫ φ₁₂ ≫ α.inv) hd).hom = D := fun α hd ↦ by
    have hs_inv : Function.Surjective (cHom α.inv inferInstance).hom := cHom_surj α.symm
    rw [cHom_eq _ (α.hom ≫ (φ₁₂ ≫ α.inv)) hd
        (dom_comp inferInstance (dom_comp inferInstance inferInstance)) rfl,
      cHom_comp α.hom (φ₁₂ ≫ α.inv) inferInstance (dom_comp inferInstance inferInstance),
      cHom_comp φ₁₂ α.inv inferInstance inferInstance, RingHom.fieldFinrank_comp,
      RingHom.fieldFinrank_comp, (RingHom.fieldFinrank_eq_one_iff _).mpr hs_inv,
      (RingHom.fieldFinrank_eq_one_iff _).mpr (cHom_surj α), one_mul, mul_one]
  let φ₁₃ := τ.hom ≫ φ₁₂ ≫ τ.inv
  let φ₂₃ := ρ.hom ≫ φ₁₂ ≫ ρ.inv
  have h_eq : D * D = D * D * D := by
    have hL : RingHom.fieldFinrank
        (cHom (φ₁₂ ≫ φ₂₃) (dom_comp inferInstance inferInstance)).hom = D * D := by
      rw [cHom_comp φ₁₂ φ₂₃ inferInstance inferInstance, RingHom.fieldFinrank_comp,
        hD_conj ρ inferInstance]
    have hR : RingHom.fieldFinrank (cHom (φ₂₃ ≫ φ₁₃ ≫ φ₁₂)
        (dom_comp inferInstance (dom_comp inferInstance inferInstance))).hom = D * D * D := by
      rw [cHom_comp φ₂₃ (φ₁₃ ≫ φ₁₂) inferInstance (dom_comp inferInstance inferInstance),
        cHom_comp φ₁₃ φ₁₂ inferInstance inferInstance, RingHom.fieldFinrank_comp,
        RingHom.fieldFinrank_comp, hD_conj τ inferInstance, hD_conj ρ inferInstance, mul_assoc]
    have hc_eq := cHom_eq _ _ (dom_comp inferInstance inferInstance)
      (dom_comp inferInstance (dom_comp inferInstance inferInstance)) h_pent
    exact hL.symm.trans ((congrArg RingHom.fieldFinrank hc_eq).trans hR)
  have hD_one : D = 1 := Nat.mul_left_cancel (Nat.mul_pos hD_pos hD_pos)
    (by rw [mul_one]; exact h_eq.symm)
  have hsurj : Function.Surjective σ.toRingHom :=
    (RingHom.fieldFinrank_eq_one_iff σ.toRingHom).mp hD_one
  have hc_iso : IsIso (X.presheaf.stalkSpecializes
      (specializes_of_eq φ₁₂.genericPoint_eq_of_isDominant) ≫ φ₁₂.stalkMap η) := by
    have hff : X.presheaf.stalkSpecializes
        (specializes_of_eq φ₁₂.genericPoint_eq_of_isDominant) ≫ φ₁₂.stalkMap η =
        φ₁₂.functionFieldMap :=
      (φ₁₂.eq_functionFieldMap_iff _).mpr <| by
        rw [Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
          Scheme.SpecMap_stalkMap_fromSpecStalk]
    rw [hff]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨σ.toRingHom.injective, hsurj⟩
  have hsp_iso : IsIso (X.presheaf.stalkSpecializes
      (specializes_of_eq φ₁₂.genericPoint_eq_of_isDominant)) :=
    (X.presheaf.stalkCongr
      (Inseparable.of_eq φ₁₂.genericPoint_eq_of_isDominant.symm)).isIso_hom
  exact IsIso.of_isIso_comp_left
    (X.presheaf.stalkSpecializes (specializes_of_eq φ₁₂.genericPoint_eq_of_isDominant))
    (φ₁₂.stalkMap η)

end AlgebraicGeometry

end PentagonGenericStalkIso

end PaperLib
