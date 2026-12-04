module

public import PaperLib.Algebra.CentralSimple.ReducedTrace
public import PaperLib.Algebra.Algebra.ZeroProductDetermined.Derivations
public import PaperLib.RingTheory.Semisimple.Separable
public import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

import PaperLib.Algebra.Algebra.ZeroProductDetermined.Matrix
import PaperLib.RingTheory.Semisimple.CentralIdempotent
import PaperLib.RingTheory.Semisimple.Homological
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Etale.Field

/-!
# Zero Product Properties of Finite-Dimensional Simple and Semisimple Algebras

This module characterizes two-sided zero product determination (2-zpd) for finite-dimensional
simple and semisimple associative unital algebras over a field `F`:

1. **Centers, associative separability of CSAs, and square-zero span bounds**:
   for any simple `F`-algebra `A`, `Subalgebra.center F A` is a field
   (`PaperLib.IsSimpleRing.isField_centerSubalgebra`); every finite-dimensional central simple
   `K`-algebra is associative separable over `K`
   (`PaperLib.IsSimpleRing.isAssociativeSeparable_of_isCentral`); every square-zero element has
   reduced trace zero (`PaperLib.Algebra.reducedTrace_eq_zero_of_pow_two_eq_zero`), so
   `PaperLib.Algebra.squareZeroSpan K A` is contained in `TauCeti.commutatorSubmodule K A` and is
   proper (`PaperLib.Algebra.squareZeroSpan K A ≠ ⊤`), extending to all finite-dimensional simple
   `F`-algebras (`PaperLib.Algebra.squareZeroSpan_ne_top_of_isSimpleRing`).
2. **Derivation lifting and Hochschild's derivation extension theorem**:
   derivations extend across separable field extensions
   (`PaperLib.Derivation.exists_extend_of_isSeparable`) and hence from the base field `K` of a
   finite-dimensional central simple `K`-algebra `A` to `TauCeti.derivationLieAlgebra F A`
   (`PaperLib.IsSimpleRing.exists_derivationLieAlgebra_extend_of_isCentral`).
   Consequently, if a finite-dimensional simple `F`-algebra `A` is not associative separable over
   `F`, its center `Z / F` is inseparable, admits an `F`-derivation taking the value `1`
   (`PaperLib.IsSimpleRing.exists_derivation_eq_one_of_not_isSeparable`), and lifts to an
   `F`-derivation of `A` whose image escapes `PaperLib.Algebra.squareZeroSpan F A`
   (`PaperLib.IsSimpleRing.`
   `exists_derivationLieAlgebra_notMem_squareZeroSpan_of_not_isAssociativeSeparable`).
3. **Classification of 2-zpd simple/semisimple algebras and concrete witnesses**:
   a finite-dimensional simple `F`-algebra `A` that is not a division algebra is zpd
   (`PaperLib.IsSimpleRing.isZeroProductDetermined_of_not_forall_isUnit`), has
   `PaperLib.Algebra.squareZeroSpan F A = TauCeti.commutatorSubmodule F A`
   (`PaperLib.IsSimpleRing.squareZeroSpan_eq_commutatorSubmodule_of_not_forall_isUnit`), and is
   2-zpd if and only if it is associative separable over `F`
   (`PaperLib.IsSimpleRing.isTwoSidedZeroProductDetermined_iff_isAssociativeSeparable`),
   equivalently if and only if every `F`-derivation maps into `[A, A]_F`
   (`PaperLib.IsSimpleRing.`
   `isTwoSidedZeroProductDetermined_iff_forall_derivation_mem_commutatorSubmodule`).
   This extends to finite-dimensional semisimple algebras with no division-algebra factors, both
   in Wedderburn presentation form and intrinsically via maximal two-sided ideals
   (`PaperLib.IsSemisimpleRing.isTwoSidedZeroProductDetermined_iff_isAssociativeSeparable`).
   Concrete witnesses illustrate every case: `M₂(ℚ)` and `M₂(𝔽₂(T))` (2-zpd),
   `M₂(InseparableQuadraticField)` over `𝔽₂(T)` (simple, non-division, non-separable, not 2-zpd),
   and `ℂ` and `ℍ[ℝ]` over `ℝ` (simple, associative separable, division algebras, not zpd or
   2-zpd).

## Main results

* `PaperLib.IsSimpleRing.isField_centerSubalgebra`,
  `PaperLib.IsSimpleRing.isAssociativeSeparable_of_isCentral`: field structure on
  `Subalgebra.center F A` and associative separability of finite-dimensional central simple
  algebras.
* `PaperLib.Algebra.reducedTrace_eq_zero_of_pow_two_eq_zero`,
  `PaperLib.Algebra.squareZeroSpan_le_commutatorSubmodule_of_isCentral`,
  `PaperLib.Algebra.squareZeroSpan_ne_top_of_isCentral`,
  `PaperLib.Algebra.squareZeroSpan_ne_top_of_isSimpleRing`: reduced-trace bound and properness of
  `PaperLib.Algebra.squareZeroSpan` for simple algebras.
* `PaperLib.Derivation.exists_extend_of_isSeparable`,
  `PaperLib.IsSimpleRing.exists_derivationLieAlgebra_extend_of_isCentral`,
  `PaperLib.IsSimpleRing.exists_derivation_eq_one_of_not_isSeparable`,
  `PaperLib.IsSimpleRing.`
  `exists_derivationLieAlgebra_notMem_squareZeroSpan_of_not_isAssociativeSeparable`: separable
  field derivation lifting, Hochschild's derivation extension theorem, and the inseparable
  derivation obstruction.
* `PaperLib.IsSimpleRing.isZeroProductDetermined_of_not_forall_isUnit`,
  `PaperLib.IsSimpleRing.isTwoSidedZeroProductDetermined_iff_isAssociativeSeparable`,
  `PaperLib.IsSimpleRing.squareZeroSpan_eq_commutatorSubmodule_of_not_forall_isUnit`,
  `PaperLib.IsSimpleRing.`
  `isTwoSidedZeroProductDetermined_iff_forall_derivation_mem_commutatorSubmodule`: 2-zpd
  classification for finite-dimensional non-division simple algebras.
* `PaperLib.Algebra.isAssociativeSeparable_pi_iff`,
  `PaperLib.FiniteWedderburnAlgebraPresentation.`
  `isTwoSidedZeroProductDetermined_iff_isAssociativeSeparable`,
  `PaperLib.IsSemisimpleRing.isTwoSidedZeroProductDetermined_iff_isAssociativeSeparable_of_pi`,
  `PaperLib.IsSemisimpleRing.isTwoSidedZeroProductDetermined_iff_isAssociativeSeparable`: 2-zpd
  classification for finite-dimensional semisimple algebras without division-algebra factors.
* `PaperLib.Algebra.not_isZeroProductDetermined_of_noZeroDivisors`,
  `PaperLib.Algebra.not_isTwoSidedZeroProductDetermined_of_noZeroDivisors`,
  `PaperLib.Algebra.isTwoSidedZeroProductDetermined_matrix_fin_two_rat`,
  `PaperLib.Algebra.isTwoSidedZeroProductDetermined_matrix_fin_two_ratFunc_zmod_two`,
  `PaperLib.Algebra.not_forall_isUnit_matrix_fin_two_inseparableQuadraticField`,
  `PaperLib.Algebra.not_isAssociativeSeparable_matrix_fin_two_inseparableQuadraticField`,
  `PaperLib.Algebra.not_isTwoSidedZeroProductDetermined_matrix_fin_two_inseparableQuadraticField`,
  `PaperLib.Algebra.isSimpleRing_not_isAssociativeSeparable_matrix_fin_two_inseparable`,
  `PaperLib.Algebra.isAssociativeSeparable_real_complex`,
  `PaperLib.Algebra.not_isTwoSidedZeroProductDetermined_real_complex`,
  `PaperLib.Algebra.`
  `isSimpleRing_finiteDimensional_not_isTwoSidedZeroProductDetermined_real_complex`,
  `PaperLib.Algebra.isAssociativeSeparable_real_quaternion`,
  `PaperLib.Algebra.not_isTwoSidedZeroProductDetermined_real_quaternion`,
  `PaperLib.Algebra.`
  `isSimpleRing_finiteDimensional_not_isTwoSidedZeroProductDetermined_real_quaternion`:
  non-division/division sharpness and concrete positive/negative witnesses.

## References

* Matej Brešar, *Zero Product Determined Algebras*, Frontiers in Mathematics, Springer, 2021,
  DOI: 10.1007/978-3-030-80242-4.
* Richard S. Pierce, *Associative Algebras*, Graduate Texts in Mathematics 88, Springer, 1982,
  DOI: 10.1007/978-1-4757-0163-0.
* Frank DeMeyer and Edward Ingraham, *Separable Algebras over Commutative Rings*, Lecture Notes
  in Mathematics 181, Springer, 1971, DOI: 10.1007/bfb0061226.
* Gerhard Hochschild, *Simple algebras with purely inseparable splitting fields of exponent 1*,
  Trans. Amer. Math. Soc. 79 (1955), 477–489.
* Maja Bajuk and Matej Brešar, *Two-sided zero product determined algebras*.
-/

public section

open scoped TensorProduct _root_.Quaternion

namespace PaperLib

/-! ### 1. Center fields, separability of CSAs, and square-zero span bounds -/

namespace IsSimpleRing

private def subalgebraCenterEquivSubringCenter (R A : Type*) [CommSemiring R] [Ring A]
    [Algebra R A] : Subalgebra.center R A ≃+* Subring.center A where
  toFun x := ⟨x.1, Subring.mem_center_iff.mpr fun a ↦ Subalgebra.mem_center_iff.mp x.2 a⟩
  invFun x := ⟨x.1, Subalgebra.mem_center_iff.mpr fun a ↦ Subring.mem_center_iff.mp x.2 a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- For any simple `R`-algebra `A`, the central subalgebra `Subalgebra.center R A` is a field. -/
theorem isField_centerSubalgebra {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    [IsSimpleRing A] : IsField (Subalgebra.center R A) :=
  (subalgebraCenterEquivSubringCenter R A).toMulEquiv.isField (_root_.IsSimpleRing.isField_center A)

/-- Every finite-dimensional central simple algebra `A` over a field `K` is associative separable
over `K`. -/
theorem isAssociativeSeparable_of_isCentral {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [_root_.Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    _root_.Algebra.IsAssociativeSeparable K A := by
  have : IsAzumaya K A := _root_.IsSimpleRing.isAzumaya K A
  have : IsSemisimpleRing (A ⊗[K] Aᵐᵒᵖ) :=
    (TauCeti.Algebra.tensorOpAlgEquivMatrix K A rfl).symm.toRingEquiv.isSemisimpleRing
  exact (_root_.Algebra.isAssociativeSeparable_iff_isSemisimpleRing_enveloping K A).mpr
    inferInstance

end IsSimpleRing

namespace Algebra

/-- Every square-zero element in a finite-dimensional central simple `K`-algebra `A` has reduced
trace zero. -/
theorem reducedTrace_eq_zero_of_pow_two_eq_zero {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [_root_.Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] {a : A}
    (ha : a ^ 2 = 0) :
    TauCeti.Algebra.reducedTrace K A a = 0 := by
  let E := SeparableClosure K
  obtain ⟨Φ⟩ := _root_.IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed K E A
  apply RingHom.injective (algebraMap K E)
  rw [map_zero, TauCeti.Algebra.algebraMap_reducedTrace_eq_trace K Φ a]
  have hsq : (Φ ((1 : E) ⊗ₜ[K] a)) ^ 2 = 0 := by
    rw [← map_pow]
    have htmul : ((1 : E) ⊗ₜ[K] a) ^ 2 = (1 : E) ⊗ₜ[K] (a ^ 2) := by
      simp only [sq, _root_.Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [htmul, ha, TensorProduct.tmul_zero, map_zero]
  exact (_root_.Matrix.isNilpotent_trace_of_isNilpotent ⟨2, hsq⟩).eq_zero

/-- In a finite-dimensional central simple `K`-algebra `A`, the square-zero span
`PaperLib.Algebra.squareZeroSpan K A` is contained in `TauCeti.commutatorSubmodule K A`. -/
theorem squareZeroSpan_le_commutatorSubmodule_of_isCentral {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [_root_.Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    squareZeroSpan K A ≤ TauCeti.commutatorSubmodule K A := by
  rw [squareZeroSpan_def, Submodule.span_le]
  intro a ha
  rw [SetLike.mem_coe, PaperLib.Algebra.mem_commutatorSubmodule_iff_reducedTrace_eq_zero]
  exact reducedTrace_eq_zero_of_pow_two_eq_zero ha

/-- In a finite-dimensional central simple `K`-algebra `A`, `PaperLib.Algebra.squareZeroSpan K A`
is a proper `K`-subspace (`PaperLib.Algebra.squareZeroSpan K A ≠ ⊤`). -/
theorem squareZeroSpan_ne_top_of_isCentral {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [_root_.Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    squareZeroSpan K A ≠ ⊤ := by
  intro htop
  obtain ⟨a, ha⟩ := PaperLib.Algebra.reducedTrace_surjective K A 1
  have ha_mem : a ∈ squareZeroSpan K A := htop ▸ Submodule.mem_top
  have hzero : TauCeti.Algebra.reducedTrace K A a = 0 :=
    PaperLib.Algebra.mem_commutatorSubmodule_iff_reducedTrace_eq_zero.mp
      (squareZeroSpan_le_commutatorSubmodule_of_isCentral ha_mem)
  exact one_ne_zero (ha.symm.trans hzero)

/-- In any finite-dimensional simple `F`-algebra `A`, `PaperLib.Algebra.squareZeroSpan F A` is a
proper `F`-subspace (`PaperLib.Algebra.squareZeroSpan F A ≠ ⊤`). -/
theorem squareZeroSpan_ne_top_of_isSimpleRing {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [IsSimpleRing A] [FiniteDimensional F A] :
    squareZeroSpan F A ≠ ⊤ := by
  let Z := Subalgebra.center F A
  let _ : Field Z := (IsSimpleRing.isField_centerSubalgebra (R := F) (A := A)).toField
  have : _root_.Algebra.IsCentral Z A := Subalgebra.centerAlgebraIsCentral
  have : FiniteDimensional Z A := Subalgebra.finite_centerAlgebra_of_finite
  have hle : squareZeroSpan F A ≤ (squareZeroSpan Z A).restrictScalars F := by
    rw [squareZeroSpan_def, Submodule.span_le]
    intro a ha
    exact pow_two_eq_zero_mem_squareZeroSpan ha
  intro htop
  apply squareZeroSpan_ne_top_of_isCentral (K := Z) (A := A)
  exact Submodule.eq_top_iff'.mpr fun a ↦ hle (htop ▸ Submodule.mem_top)

end Algebra

/-! ### 2. Derivation lifting and Hochschild's derivation extension theorem -/

namespace Derivation

private structure DerivTsze (E : Type*) where
  val : TrivSqZeroExt E E

private def equivTrivSqZeroExt (E : Type*) : DerivTsze E ≃ TrivSqZeroExt E E where
  toFun := DerivTsze.val
  invFun := DerivTsze.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Derivation lifting across separable field extensions**: if `F → K → E` is a tower of fields
with `E / K` separable, every `F`-derivation `d : Derivation F K K` extends to an `F`-derivation
`dE : Derivation F E E` satisfying `dE (algebraMap K E k) = algebraMap K E (d k)`. -/
theorem exists_extend_of_isSeparable {F K E : Type*} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E] [_root_.Algebra.IsSeparable K E]
    (d : _root_.Derivation F K K) :
    ∃ dE : _root_.Derivation F E E, ∀ k : K, dE (algebraMap K E k) = algebraMap K E (d k) := by
  let e := equivTrivSqZeroExt E
  let _ : CommRing (DerivTsze E) := e.commRing
  let r : DerivTsze E ≃+* TrivSqZeroExt E E := e.ringEquiv
  let φ : K →+* DerivTsze E :=
    { toFun := fun k ↦
        r.symm (TrivSqZeroExt.inl (algebraMap K E k) + TrivSqZeroExt.inr (algebraMap K E (d k)))
      map_one' := by
        rw [d.map_one_eq_zero, map_zero, map_one, TrivSqZeroExt.inr_zero, add_zero,
          TrivSqZeroExt.inl_one, map_one]
      map_mul' := fun k₁ k₂ ↦ r.injective <| by
        rw [r.map_mul, r.apply_symm_apply, r.apply_symm_apply, r.apply_symm_apply]
        ext
        · simp [map_mul]
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, zero_add, op_smul_eq_smul, smul_eq_mul, d.leibniz, map_add,
            map_mul]
      map_zero' := by
        rw [map_zero, map_zero, map_zero, TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero,
          add_zero, map_zero]
      map_add' := fun k₁ k₂ ↦ r.injective <| by
        rw [r.map_add, r.apply_symm_apply, r.apply_symm_apply, r.apply_symm_apply,
          d.map_add, map_add, map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
        abel }
  let _ : Algebra K (DerivTsze E) := RingHom.toAlgebra φ
  let I : Ideal (DerivTsze E) := (TrivSqZeroExt.kerIdeal E E).comap r.toRingHom
  have hI : I ^ 2 = ⊥ := by
    rw [pow_two, ← le_bot_iff, Ideal.mul_le]
    intro x hx y hy
    have hrx : r x = TrivSqZeroExt.inr (r x).snd :=
      (TrivSqZeroExt.mem_kerIdeal_iff_inr E E (r x)).mp hx
    have hry : r y = TrivSqZeroExt.inr (r y).snd :=
      (TrivSqZeroExt.mem_kerIdeal_iff_inr E E (r y)).mp hy
    rw [Ideal.mem_bot]
    apply r.injective
    rw [map_mul, hrx, hry, TrivSqZeroExt.inr_mul_inr, map_zero]
  have hrφ : ∀ k : K, r (φ k) =
      TrivSqZeroExt.inl (algebraMap K E k) + TrivSqZeroExt.inr (algebraMap K E (d k)) :=
    fun k ↦ r.apply_symm_apply _
  let π : DerivTsze E →ₐ[K] E :=
    { toRingHom := (TrivSqZeroExt.fstHom E E E).toRingHom.comp r.toRingHom
      commutes' := fun k ↦ by
        change (r (φ k)).fst = algebraMap K E k
        rw [hrφ]
        simp }
  let πq : DerivTsze E ⧸ I →ₐ[K] E :=
    Ideal.Quotient.liftₐ I π fun x hx ↦ by
      have hrx : r x = TrivSqZeroExt.inr (r x).snd :=
        (TrivSqZeroExt.mem_kerIdeal_iff_inr E E (r x)).mp hx
      change (r x).fst = 0
      rw [hrx, TrivSqZeroExt.fst_inr]
  have hbij : Function.Bijective πq := by
    refine ⟨fun a b hab ↦ ?_, fun x ↦ ⟨Ideal.Quotient.mk I (r.symm (TrivSqZeroExt.inl x)), ?_⟩⟩
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [Ideal.Quotient.eq]
      change r (a - b) ∈ TrivSqZeroExt.kerIdeal E E
      rw [TrivSqZeroExt.kerIdeal, RingHom.mem_ker, TrivSqZeroExt.fstHom_apply, map_sub,
        TrivSqZeroExt.fst_sub, sub_eq_zero]
      exact hab
    · change (r (r.symm (TrivSqZeroExt.inl x))).fst = x
      rw [r.apply_symm_apply, TrivSqZeroExt.fst_inl]
  let q : (DerivTsze E ⧸ I) ≃ₐ[K] E := _root_.AlgEquiv.ofBijective πq hbij
  have hq_mk : ∀ b : DerivTsze E, q (Ideal.Quotient.mk I b) = (r b).fst := fun _ ↦ rfl
  have : _root_.Algebra.FormallyEtale K E := _root_.Algebra.FormallyEtale.of_isSeparable K E
  obtain ⟨g, hg⟩ :=
    (_root_.Algebra.FormallyEtale.comp_bijective K E I hI).2 q.symm.toAlgHom
  have hgfst : ∀ x : E, (r (g x)).fst = x := fun x ↦ by
    have h1 := congrArg q (AlgHom.congr_fun hg x)
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, _root_.AlgEquiv.coe_toAlgHom,
      _root_.AlgEquiv.apply_symm_apply] at h1
    rw [hq_mk] at h1
    exact h1
  have hg_alg : ∀ k : K, g (algebraMap K E k) = φ k := fun k ↦ g.commutes k
  have hg_base : ∀ c : F, (r (g (algebraMap F E c))).snd = 0 := fun c ↦ by
    have heq : algebraMap F E c = algebraMap K E (algebraMap F K c) :=
      IsScalarTower.algebraMap_apply F K E c
    rw [heq, hg_alg, hrφ]
    simp
  let dE : _root_.Derivation F E E :=
    { toFun := fun x ↦ (r (g x)).snd
      map_add' := fun x y ↦ by rw [map_add g, map_add r, TrivSqZeroExt.snd_add]
      map_smul' := fun c x ↦ by
        change (r (g (c • x))).snd = c • (r (g x)).snd
        rw [_root_.Algebra.smul_def c x, map_mul g, map_mul r, TrivSqZeroExt.snd_mul, hg_base c,
          hgfst (algebraMap F E c), smul_zero, add_zero, smul_eq_mul, ← _root_.Algebra.smul_def]
      map_one_eq_zero' := by
        change (r (g 1)).snd = 0
        rw [map_one g, map_one r, TrivSqZeroExt.snd_one]
      leibniz' := fun x y ↦ by
        change (r (g (x * y))).snd = x • (r (g y)).snd + y • (r (g x)).snd
        rw [map_mul g, map_mul r, TrivSqZeroExt.snd_mul, hgfst x, hgfst y, op_smul_eq_smul,
          add_comm] }
  refine ⟨dE, fun k ↦ ?_⟩
  change (r (g (algebraMap K E k))).snd = algebraMap K E (d k)
  rw [hg_alg k, hrφ]
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

end Derivation

namespace IsSimpleRing

/-- **Hochschild's derivation extension theorem**: if `A` is a finite-dimensional central simple
algebra over a field `K` extending a field `F`, every `F`-derivation `d : Derivation F K K`
extends to an `F`-derivation `D : TauCeti.derivationLieAlgebra F A` satisfying
`D (algebraMap K A k) = algebraMap K A (d k)` for all `k : K`. -/
theorem exists_derivationLieAlgebra_extend_of_isCentral {F K A : Type*} [Field F] [Field K]
    [Algebra F K] [Ring A] [Algebra F A] [Algebra K A] [IsScalarTower F K A]
    [_root_.Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (d : _root_.Derivation F K K) :
    ∃ D : TauCeti.derivationLieAlgebra F A,
      ∀ k : K, (D : Module.End F A) (algebraMap K A k) = algebraMap K A (d k) := by
  let E := SeparableClosure K
  obtain ⟨dE, hdE⟩ := Derivation.exists_extend_of_isSeparable (E := E) d
  obtain ⟨Φ⟩ := _root_.IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed K E A
  let dMat : Matrix (Fin (TauCeti.Algebra.deg K A)) (Fin (TauCeti.Algebra.deg K A)) E →
      Matrix (Fin (TauCeti.Algebra.deg K A)) (Fin (TauCeti.Algebra.deg K A)) E :=
    fun M ↦ M.map dE
  have hdMat_add : ∀ M N, dMat (M + N) = dMat M + dMat N := fun M N ↦ by
    ext i j
    simp [dMat]
  have hdMat_smul : ∀ (c : F) M, dMat (algebraMap F E c • M) = algebraMap F E c • dMat M :=
    fun c M ↦ by
      ext i j
      simp only [dMat, _root_.Matrix.map_apply, _root_.Matrix.smul_apply, smul_eq_mul]
      rw [dE.leibniz, _root_.Derivation.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero,
        add_zero]
  have hdMat_mul : ∀ M N, dMat (M * N) = dMat M * N + M * dMat N := fun M N ↦ by
    ext i j
    simp only [dMat, _root_.Matrix.map_apply, _root_.Matrix.mul_apply, map_sum,
      _root_.Matrix.add_apply]
    simp_rw [dE.leibniz, smul_eq_mul, mul_comm (N _ j)]
    rw [Finset.sum_add_distrib, add_comm]
  let D_EA : E ⊗[K] A → E ⊗[K] A := fun z ↦ Φ.symm (dMat (Φ z))
  have hD_EA_add : ∀ z₁ z₂, D_EA (z₁ + z₂) = D_EA z₁ + D_EA z₂ := fun z₁ z₂ ↦ by
    simp only [D_EA, map_add, hdMat_add]
  have hD_EA_smulF : ∀ (c : F) z, D_EA (algebraMap F E c • z) = algebraMap F E c • D_EA z :=
    fun c z ↦ by
      simp only [D_EA, map_smul, hdMat_smul]
  have hD_EA_mul : ∀ z₁ z₂, D_EA (z₁ * z₂) = D_EA z₁ * z₂ + z₁ * D_EA z₂ := fun z₁ z₂ ↦ by
    simp only [D_EA, map_mul, hdMat_mul, map_add, Φ.symm_apply_apply]
  have hinj : LinearMap.ker (_root_.Algebra.linearMap K E) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap K E))
  obtain ⟨π, hπ⟩ := (_root_.Algebra.linearMap K E).exists_leftInverse_of_injective hinj
  have hπ1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  let P : E ⊗[K] A →ₗ[K] A := (_root_.TensorProduct.lid K A).toLinearMap ∘ₗ π.rTensor A
  have hP_tmul : ∀ (e : E) (a : A), P (e ⊗ₜ[K] a) = π e • a := fun e a ↦ rfl
  have hP_one : ∀ a : A, P ((1 : E) ⊗ₜ[K] a) = a := fun a ↦ by
    rw [hP_tmul, hπ1, one_smul]
  have hP_left : ∀ (a : A) (z : E ⊗[K] A), P (((1 : E) ⊗ₜ[K] a) * z) = a * P z := fun a z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul e b =>
      rw [_root_.Algebra.TensorProduct.tmul_mul_tmul, one_mul, hP_tmul, hP_tmul, mul_smul_comm]
    | add z₁ z₂ hz₁ hz₂ => rw [mul_add, map_add, map_add, mul_add, hz₁, hz₂]
  have hP_right : ∀ (z : E ⊗[K] A) (a : A), P (z * ((1 : E) ⊗ₜ[K] a)) = P z * a := fun z a ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul e b =>
      rw [_root_.Algebra.TensorProduct.tmul_mul_tmul, mul_one, hP_tmul, hP_tmul, smul_mul_assoc]
    | add z₁ z₂ hz₁ hz₂ => rw [add_mul, map_add, map_add, add_mul, hz₁, hz₂]
  have hsmul_KE : ∀ (r : K) (z : E ⊗[K] A), algebraMap K E r • z = r • z := fun r z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul e a =>
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
        ← _root_.Algebra.smul_def]
    | add z₁ z₂ hz₁ hz₂ => rw [smul_add, smul_add, hz₁, hz₂]
  have htmul_smulF : ∀ (c : F) (a : A),
      (1 : E) ⊗ₜ[K] (c • a) = algebraMap F E c • ((1 : E) ⊗ₜ[K] a) := fun c a ↦ by
    rw [← algebraMap_smul K c a, ← TensorProduct.smul_tmul, _root_.Algebra.smul_def, mul_one,
      ← IsScalarTower.algebraMap_apply F K E c, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  let D : TauCeti.derivationLieAlgebra F A :=
    ⟨{ toFun := fun a ↦ P (D_EA ((1 : E) ⊗ₜ[K] a))
       map_add' := fun a₁ a₂ ↦ by rw [TensorProduct.tmul_add, hD_EA_add, map_add]
       map_smul' := fun c a ↦ by
         rw [htmul_smulF, hD_EA_smulF, IsScalarTower.algebraMap_apply F K E c, hsmul_KE,
           P.map_smul, algebraMap_smul, RingHom.id_apply] },
     TauCeti.mem_derivationLieAlgebra.mpr fun a b ↦ by
       change P (D_EA ((1 : E) ⊗ₜ[K] (a * b))) =
         P (D_EA ((1 : E) ⊗ₜ[K] a)) * b + a * P (D_EA ((1 : E) ⊗ₜ[K] b))
       have htmul : (1 : E) ⊗ₜ[K] (a * b) = ((1 : E) ⊗ₜ[K] a) * ((1 : E) ⊗ₜ[K] b) := by
         rw [_root_.Algebra.TensorProduct.tmul_mul_tmul, one_mul]
       rw [htmul, hD_EA_mul, map_add, hP_right, hP_left]⟩
  refine ⟨D, fun k ↦ ?_⟩
  change P (D_EA ((1 : E) ⊗ₜ[K] algebraMap K A k)) = algebraMap K A (d k)
  have harg : (1 : E) ⊗ₜ[K] algebraMap K A k =
      algebraMap E (E ⊗[K] A) (algebraMap K E k) := by
    rw [_root_.Algebra.algebraMap_eq_smul_one (A := A), ← TensorProduct.smul_tmul,
      ← _root_.Algebra.algebraMap_eq_smul_one (A := E)]
    rfl
  have hres : algebraMap E (E ⊗[K] A) (algebraMap K E (d k)) =
      (1 : E) ⊗ₜ[K] algebraMap K A (d k) := by
    rw [_root_.Algebra.algebraMap_eq_smul_one (A := A), ← TensorProduct.smul_tmul,
      ← _root_.Algebra.algebraMap_eq_smul_one (A := E)]
    rfl
  have hmat : dMat (Φ (algebraMap E (E ⊗[K] A) (algebraMap K E k))) =
      Φ (algebraMap E (E ⊗[K] A) (algebraMap K E (d k))) := by
    rw [Φ.commutes, Φ.commutes, _root_.Matrix.algebraMap_eq_diagonal,
      _root_.Matrix.algebraMap_eq_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [dMat, hdE k]
    · simp [dMat, hij]
  have hD_val : D_EA ((1 : E) ⊗ₜ[K] algebraMap K A k) = (1 : E) ⊗ₜ[K] algebraMap K A (d k) := by
    dsimp only [D_EA]
    rw [harg, hmat, Φ.symm_apply_apply, hres]
  rw [hD_val, hP_one]

/-- If `K / F` is a finite inseparable field extension, then there exist an `F`-derivation
`d : Derivation F K K` and `z : K` with `d z = 1`. -/
theorem exists_derivation_eq_one_of_not_isSeparable {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (hnot : ¬ _root_.Algebra.IsSeparable F K) :
    ∃ (d : _root_.Derivation F K K) (z : K), d z = 1 := by
  have hunram : ¬ _root_.Algebra.FormallyUnramified F K := by
    rwa [_root_.Algebra.FormallyUnramified.iff_isSeparable]
  have hnontriv : Nontrivial (KaehlerDifferential F K) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    exact hunram ⟨hsub⟩
  have hz_ex : ∃ z : K, KaehlerDifferential.D F K z ≠ 0 := by
    by_contra! hzero
    have hbot : (⊤ : Submodule K (KaehlerDifferential F K)) = ⊥ := by
      rw [← KaehlerDifferential.span_range_derivation F K, Submodule.span_eq_bot]
      rintro _ ⟨z, rfl⟩
      exact hzero z
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (KaehlerDifferential F K)
    have hx : x = 0 := (Submodule.mem_bot K).mp (hbot ▸ Submodule.mem_top)
    have hy : y = 0 := (Submodule.mem_bot K).mp (hbot ▸ Submodule.mem_top)
    exact hxy (hx.trans hy.symm)
  obtain ⟨z, hz⟩ := hz_ex
  have hnot_bot : KaehlerDifferential.D F K z ∉ (⊥ : Submodule K (KaehlerDifferential F K)) := by
    simpa only [Submodule.mem_bot] using hz
  obtain ⟨ω, hωz, _⟩ := Submodule.exists_le_ker_of_notMem hnot_bot
  let d₀ : _root_.Derivation F K K := KaehlerDifferential.linearMapEquivDerivation F K ω
  have hd₀z : d₀ z ≠ 0 := by
    simpa [d₀] using hωz
  refine ⟨(d₀ z)⁻¹ • d₀, z, ?_⟩
  rw [smul_apply, smul_eq_mul, inv_mul_cancel₀ hd₀z]

/-- If a finite-dimensional simple `F`-algebra `A` is not associative separable over `F`, then
there exists an `F`-derivation `D : TauCeti.derivationLieAlgebra F A` whose image is not contained
in `PaperLib.Algebra.squareZeroSpan F A`. -/
theorem exists_derivationLieAlgebra_notMem_squareZeroSpan_of_not_isAssociativeSeparable
    {F A : Type*} [Field F] [Ring A] [Algebra F A] [IsSimpleRing A] [FiniteDimensional F A]
    (hnot : ¬ _root_.Algebra.IsAssociativeSeparable F A) :
    ∃ (D : TauCeti.derivationLieAlgebra F A) (a : A),
      (D : Module.End F A) a ∉ Algebra.squareZeroSpan F A := by
  let Z := Subalgebra.center F A
  let _ : Field Z := (IsSimpleRing.isField_centerSubalgebra (R := F) (A := A)).toField
  have : _root_.Algebra.IsCentral Z A := Subalgebra.centerAlgebraIsCentral
  have : FiniteDimensional Z A := Subalgebra.finite_centerAlgebra_of_finite
  have hAZ : _root_.Algebra.IsAssociativeSeparable Z A :=
    IsSimpleRing.isAssociativeSeparable_of_isCentral
  have hFZ_not : ¬ _root_.Algebra.IsSeparable F Z := by
    intro hsep
    have : _root_.Algebra.FormallyUnramified F Z :=
      _root_.Algebra.FormallyUnramified.of_isSeparable F Z
    have : Module.FinitePresentation F Z := Module.finitePresentation_of_projective F Z
    have : _root_.Algebra.IsAssociativeSeparable F Z :=
      (_root_.Algebra.isAssociativeSeparable_iff_isSeparableAlgebra F Z).mpr
        ((_root_.Algebra.isSeparableAlgebra_iff_formallyUnramified F Z).mpr inferInstance)
    exact hnot (_root_.Algebra.IsAssociativeSeparable.trans F Z A)
  obtain ⟨d, z₀, hz₀⟩ := exists_derivation_eq_one_of_not_isSeparable hFZ_not
  obtain ⟨D, hD⟩ := exists_derivationLieAlgebra_extend_of_isCentral (A := A) d
  have hDz₀ : (D : Module.End F A) (z₀ : A) = 1 := by
    have h1 := hD z₀
    rw [Subalgebra.centerAlgebra_algebraMap_apply, hz₀] at h1
    exact h1
  have hb_ex : ∃ b : A, b ∉ Algebra.squareZeroSpan F A := by
    by_contra! hall
    exact Algebra.squareZeroSpan_ne_top_of_isSimpleRing (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨b, hb⟩ := hb_ex
  by_cases hDb : (D : Module.End F A) b ∈ Algebra.squareZeroSpan F A
  · refine ⟨D, (z₀ : A) * b, fun hDzb ↦ hb ?_⟩
    have hleib : (D : Module.End F A) ((z₀ : A) * b) =
        b + (z₀ : A) * (D : Module.End F A) b := by
      rw [TauCeti.derivationLieAlgebra.leibniz, hDz₀, one_mul]
    have hsub : b = (D : Module.End F A) ((z₀ : A) * b) - (z₀ : A) * (D : Module.End F A) b := by
      rw [hleib, add_sub_cancel_right]
    rw [hsub]
    exact Submodule.sub_mem _ hDzb (Algebra.center_mul_mem_squareZeroSpan z₀.2 hDb)
  · exact ⟨D, b, hDb⟩

end IsSimpleRing

/-! ### 3. Classification for simple and semisimple algebras and concrete witnesses -/

namespace IsSimpleRing

/-- Every finite-dimensional simple `F`-algebra `A` that is not a division algebra is zero
product determined over `F`. -/
theorem isZeroProductDetermined_of_not_forall_isUnit {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [IsSimpleRing A] [FiniteDimensional F A] (hnot : ¬ ∀ x : A, x ≠ 0 → IsUnit x) :
    Algebra.IsZeroProductDetermined F A := by
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  obtain ⟨n, hn, D, hD, hDalg, _, ⟨e⟩⟩ :=
    _root_.IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F A
  let _ : DivisionRing D := hD
  let _ : Algebra F D := hDalg
  have hn1 : n ≠ 1 := by
    rintro rfl
    apply hnot
    intro x hx
    let eD : Matrix (Fin 1) (Fin 1) D ≃ₐ[F] D :=
      { toFun := fun M ↦ M 0 0
        invFun := fun d _ _ ↦ d
        left_inv := fun M ↦ by ext i j; fin_cases i; fin_cases j; rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun M N ↦ by simp [_root_.Matrix.mul_apply]
        map_add' := fun _ _ ↦ rfl
        commutes' := fun r ↦ by simp [_root_.Matrix.algebraMap_matrix_apply] }
    let f := e.trans eD
    have hfx : f x ≠ 0 := fun h ↦ hx (f.injective (by simpa using h))
    have huf : IsUnit (f x) := isUnit_iff_ne_zero.mpr hfx
    simpa [f.symm_apply_apply] using huf.map f.symm.toRingHom
  have hn2 : 2 ≤ n := by
    have hn0 : n ≠ 0 := hn.out
    omega
  have : Algebra.IsZeroProductDetermined F (Matrix (Fin n) (Fin n) D) :=
    Matrix.isZeroProductDetermined (by simpa only [Fintype.card_fin] using hn2)
  exact (AlgEquiv.isZeroProductDetermined_iff e.symm).mp inferInstance

/-- **Classification for simple non-division algebras**: a finite-dimensional simple `F`-algebra
`A` that is not a division algebra is two-sided zero product determined over `F` if and only if
`A` is associative separable over `F`. -/
theorem isTwoSidedZeroProductDetermined_iff_isAssociativeSeparable {F A : Type*} [Field F]
    [Ring A] [Algebra F A] [IsSimpleRing A] [FiniteDimensional F A]
    (hnot : ¬ ∀ x : A, x ≠ 0 → IsUnit x) :
    Algebra.IsTwoSidedZeroProductDetermined F A ↔ _root_.Algebra.IsAssociativeSeparable F A := by
  constructor
  · intro _
    by_contra hnot_sep
    obtain ⟨D, a, ha⟩ :=
      exists_derivationLieAlgebra_notMem_squareZeroSpan_of_not_isAssociativeSeparable hnot_sep
    exact ha (Algebra.IsTwoSidedZeroProductDetermined.derivationLieAlgebra_apply_mem_squareZeroSpan
      D a)
  · intro _
    have : Algebra.IsZeroProductDetermined F A :=
      isZeroProductDetermined_of_not_forall_isUnit hnot
    exact Algebra.IsAssociativeSeparable.isTwoSidedZeroProductDetermined

/-- For a finite-dimensional simple `F`-algebra `A` that is not a division algebra, the
square-zero span coincides with the commutator submodule:
`PaperLib.Algebra.squareZeroSpan F A = TauCeti.commutatorSubmodule F A`. -/
theorem squareZeroSpan_eq_commutatorSubmodule_of_not_forall_isUnit {F A : Type*} [Field F] [Ring A]
    [Algebra F A] [IsSimpleRing A] [FiniteDimensional F A]
    (hnot : ¬ ∀ x : A, x ≠ 0 → IsUnit x) :
    Algebra.squareZeroSpan F A = TauCeti.commutatorSubmodule F A := by
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  have : IsSemisimpleRing A := inferInstance
  have : Algebra.IsZeroProductDetermined F A :=
    isZeroProductDetermined_of_not_forall_isUnit hnot
  exact le_antisymm
    (Algebra.squareZeroSpan_le_commutatorSubmodule_of_forall_mul_self
      Ring.IsVonNeumannRegular.exists_mul_self)
    Algebra.IsZeroProductDetermined.commutatorSubmodule_le_squareZeroSpan

/-- A finite-dimensional simple `F`-algebra `A` that is not a division algebra is 2-zpd over `F` if
and only if every `F`-derivation `D : TauCeti.derivationLieAlgebra F A` takes values in
`TauCeti.commutatorSubmodule F A`. -/
theorem isTwoSidedZeroProductDetermined_iff_forall_derivation_mem_commutatorSubmodule
    {F A : Type*} [Field F] [Ring A] [Algebra F A] [IsSimpleRing A] [FiniteDimensional F A]
    (hnot : ¬ ∀ x : A, x ≠ 0 → IsUnit x) :
    Algebra.IsTwoSidedZeroProductDetermined F A ↔
      ∀ (D : TauCeti.derivationLieAlgebra F A) (a : A),
        (D : Module.End F A) a ∈ TauCeti.commutatorSubmodule F A := by
  have heq := squareZeroSpan_eq_commutatorSubmodule_of_not_forall_isUnit (F := F) hnot
  constructor
  · intro _ D a
    rw [← heq]
    exact Algebra.IsTwoSidedZeroProductDetermined.derivationLieAlgebra_apply_mem_squareZeroSpan D a
  · intro hD
    rw [isTwoSidedZeroProductDetermined_iff_isAssociativeSeparable hnot]
    by_contra hnot_sep
    obtain ⟨D, a, ha⟩ :=
      exists_derivationLieAlgebra_notMem_squareZeroSpan_of_not_isAssociativeSeparable hnot_sep
    exact ha (heq ▸ hD D a)

end IsSimpleRing

namespace Algebra

/-- Finite direct product permanence of associative separability: for a finite index type `ι`,
`∀ i, B i` is associative separable over `R` if and only if each factor `B i` is associative
separable over `R`. -/
theorem isAssociativeSeparable_pi_iff {R : Type*} [CommSemiring R] {ι : Type*} [Finite ι]
    (B : ι → Type*) [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)] :
    _root_.Algebra.IsAssociativeSeparable R (∀ i, B i) ↔
      ∀ i, _root_.Algebra.IsAssociativeSeparable R (B i) :=
  ⟨fun _ i ↦
      _root_.Algebra.IsAssociativeSeparable.of_surjective
        (Pi.evalAlgHom R B i) (Function.surjective_eval i),
    fun _ ↦ inferInstance⟩

end Algebra

namespace IsSemisimpleRing

/-- **Semisimple product classification**: if `A` is `F`-isomorphic to a finite product
`∀ i : ι, B i` of finite-dimensional simple `F`-algebras none of which is a division algebra, then
`A` is 2-zpd over `F` if and only if `A` is associative separable over `F`. -/
theorem isTwoSidedZeroProductDetermined_iff_isAssociativeSeparable_of_pi {F A : Type*} [Field F]
    [Ring A] [Algebra F A] {ι : Type*} [Finite ι] {B : ι → Type*} [∀ i, Ring (B i)]
    [∀ i, Algebra F (B i)] [∀ i, IsSimpleRing (B i)] [∀ i, FiniteDimensional F (B i)]
    (e : A ≃ₐ[F] ∀ i, B i) (hnot : ∀ i, ¬ ∀ x : B i, x ≠ 0 → IsUnit x) :
    Algebra.IsTwoSidedZeroProductDetermined F A ↔ _root_.Algebra.IsAssociativeSeparable F A := by
  rw [AlgEquiv.isTwoSidedZeroProductDetermined_iff e, e.isAssociativeSeparable_iff,
    Algebra.isTwoSidedZeroProductDetermined_pi_iff, Algebra.isAssociativeSeparable_pi_iff]
  exact forall_congr' fun i ↦
    IsSimpleRing.isTwoSidedZeroProductDetermined_iff_isAssociativeSeparable (hnot i)

end IsSemisimpleRing

namespace FiniteWedderburnAlgebraPresentation

private lemma not_forall_isUnit_matrix {D : Type*} [Ring D] [Nontrivial D] {n : ℕ}
    (hn : 2 ≤ n) : ¬ ∀ x : Matrix (Fin n) (Fin n) D, x ≠ 0 → IsUnit x := by
  intro hall
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have hval := congrArg Fin.val h
    change 0 = 1 at hval
    omega
  let x : Matrix (Fin n) (Fin n) D := _root_.Matrix.single i₀ i₁ (1 : D)
  have hx0 : x ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h i₀) i₁
    simp [x] at h0
  have hxsq : x * x = 0 := _root_.Matrix.single_mul_single_of_ne 1 i₀ i₁ i₀ hne.symm 1
  obtain ⟨u, hu⟩ := hall x hx0
  have hx_zero : x = 0 := by
    calc
      x = (1 : Matrix (Fin n) (Fin n) D) * x := (one_mul x).symm
      _ = ((u⁻¹ : _) : Matrix (Fin n) (Fin n) D) * u.val * x := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = ((u⁻¹ : _) : Matrix (Fin n) (Fin n) D) * (x * x) := by rw [hu, mul_assoc]
      _ = 0 := by rw [hxsq, mul_zero]
  exact hx0 hx_zero

/-- **Wedderburn-presentation classification**: if `A` admits a finite Wedderburn algebra
presentation `P` over a field `F` in which every matrix block has degree at least `2`, then `A` is
2-zpd over `F` if and only if `A` is associative separable over `F`. -/
theorem isTwoSidedZeroProductDetermined_iff_isAssociativeSeparable {F A : Type*} [Field F]
    [Ring A] [Algebra F A] (P : TauCeti.FiniteWedderburnAlgebraPresentation F A)
    (hdeg : ∀ i, 2 ≤ P.degree i) :
    Algebra.IsTwoSidedZeroProductDetermined F A ↔ _root_.Algebra.IsAssociativeSeparable F A := by
  let B : Fin P.blockCount → Type _ :=
    fun i ↦ Matrix (Fin (P.degree i)) (Fin (P.degree i)) (P.divisionRing i)
  have hsimple : ∀ i, IsSimpleRing (B i) := fun i ↦ by
    have : Nonempty (Fin (P.degree i)) := ⟨⟨0, by have := hdeg i; omega⟩⟩
    exact _root_.IsSimpleRing.matrix (Fin (P.degree i)) (P.divisionRing i)
  have hfin : ∀ i, FiniteDimensional F (B i) := fun i ↦ inferInstance
  exact IsSemisimpleRing.isTwoSidedZeroProductDetermined_iff_isAssociativeSeparable_of_pi
    P.equiv fun i ↦ not_forall_isUnit_matrix (hdeg i)

end FiniteWedderburnAlgebraPresentation

namespace IsSemisimpleRing

/-- **Intrinsic classification for finite-dimensional semisimple algebras**: if `A` is a
finite-dimensional semisimple `F`-algebra over a field `F` such that no simple quotient `A ⧸ M`
by a maximal two-sided ideal is a division algebra, then `A` is 2-zpd over `F` if and only if `A`
is associative separable over `F`. -/
theorem isTwoSidedZeroProductDetermined_iff_isAssociativeSeparable {F A : Type*} [Field F]
    [Ring A] [Algebra F A] [IsSemisimpleRing A] [FiniteDimensional F A]
    (hnot : ∀ M : TwoSidedIdeal A, M.IsMaximal → ¬ ∀ x : A ⧸ M, x ≠ 0 → IsUnit x) :
    Algebra.IsTwoSidedZeroProductDetermined F A ↔ _root_.Algebra.IsAssociativeSeparable F A := by
  let ι := {M : TwoSidedIdeal A // M.IsMaximal}
  let I : ι → TwoSidedIdeal A := fun M ↦ M.1
  have hI_coprime : Pairwise fun M₁ M₂ : ι ↦ I M₁ ⊔ I M₂ = ⊤ := fun M₁ M₂ hne ↦
    M₁.2.coprime_of_ne M₂.2 (fun h ↦ hne (Subtype.ext h))
  have hI_iInf : (⨅ M : ι, I M) = ⊥ := by
    rw [eq_bot_iff]
    let J : TwoSidedIdeal A := ⨅ M : ι, I M
    by_contra hbot
    have hcomp_ne : J.complOfIsSemisimple ≠ ⊤ := by
      intro htop
      have hJ : J = ⊥ := by
        calc
          J = J ⊓ ⊤ := (inf_top_eq J).symm
          _ = J ⊓ J.complOfIsSemisimple := by rw [htop]
          _ = ⊥ := J.inf_complOfIsSemisimple
      exact hbot (le_of_eq hJ)
    obtain ⟨M, hMmax, hJM⟩ := TwoSidedIdeal.exists_le_isMaximal hcomp_ne
    have hle : J ≤ M := iInf_le I ⟨M, hMmax⟩
    have htop : ⊤ ≤ M := by
      rw [← J.sup_complOfIsSemisimple]
      exact sup_le hle hJM
    exact hMmax.ne_top (top_le_iff.mp htop)
  let eBot : A ≃+* A ⧸ (⊥ : TwoSidedIdeal A) :=
    RingEquiv.ofBijective (TwoSidedIdeal.Quotient.mkRingHom (⊥ : TwoSidedIdeal A))
      ⟨fun x y hxy ↦ by
        rw [TwoSidedIdeal.Quotient.coe_mkRingHom] at hxy
        have hsub : TwoSidedIdeal.Quotient.mk (⊥ : TwoSidedIdeal A) (x - y) = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr hxy
        exact sub_eq_zero.mp (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp hsub),
       fun q ↦ by
        obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (⊥ : TwoSidedIdeal A) q
        exact ⟨a, congrFun (TwoSidedIdeal.Quotient.coe_mkRingHom (⊥ : TwoSidedIdeal A)) a⟩⟩
  let eRing : A ≃+* ∀ M : ι, A ⧸ I M :=
    eBot.trans ((TwoSidedIdeal.quotEquivOfEq hI_iInf.symm).trans
      (TwoSidedIdeal.quotientInfRingEquivPi I hI_coprime))
  let eAlg : A ≃ₐ[F] ∀ M : ι, A ⧸ I M :=
    _root_.AlgEquiv.ofRingEquiv (f := eRing) fun c ↦ by
      ext M
      have hmk : eBot (algebraMap F A c) =
          TwoSidedIdeal.Quotient.mk (⊥ : TwoSidedIdeal A) (algebraMap F A c) :=
        congrFun (TwoSidedIdeal.Quotient.coe_mkRingHom (⊥ : TwoSidedIdeal A)) (algebraMap F A c)
      simp only [eRing, RingEquiv.trans_apply, hmk, TwoSidedIdeal.quotEquivOfEq_mk,
        TwoSidedIdeal.quotientInfRingEquivPi_mk_apply, Pi.algebraMap_apply]
      exact (TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk (I M) _).symm
  have hsimple : ∀ M : ι, IsSimpleRing (A ⧸ I M) := fun M ↦
    let _ : M.1.IsMaximal := M.2
    inferInstance
  have hfin : ∀ M : ι, FiniteDimensional F (A ⧸ I M) := fun M ↦ by
    let q : A →ₗ[F] A ⧸ I M :=
      { toFun := TwoSidedIdeal.Quotient.mk (I M)
        map_add' := map_add _
        map_smul' := fun c a ↦ by
          change TwoSidedIdeal.Quotient.mk (I M) (c • a) =
            c • TwoSidedIdeal.Quotient.mk (I M) a
          rw [_root_.Algebra.smul_def, _root_.Algebra.smul_def, map_mul,
            ← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk (I M)]
          rfl }
    exact Module.Finite.of_surjective q (TwoSidedIdeal.Quotient.mk_surjective (I M))
  exact isTwoSidedZeroProductDetermined_iff_isAssociativeSeparable_of_pi eAlg
    fun M ↦ hnot M.1 M.2

end IsSemisimpleRing

namespace Algebra

/-! ### 4. Division-algebra obstruction and concrete witnesses -/

/-- No `F`-algebra `D` without zero divisors and properly containing `⊥ : Subalgebra F D` is zero
product determined over `F`. -/
theorem not_isZeroProductDetermined_of_noZeroDivisors {F D : Type*} [Field F] [Ring D]
    [Algebra F D] [NoZeroDivisors D] [Nontrivial D] (hnot : ∃ x : D, x ∉ (⊥ : Subalgebra F D)) :
    ¬ IsZeroProductDetermined F D := by
  intro hzpd
  obtain ⟨x, hx⟩ := hnot
  have hx_span : x ∉ Submodule.span F {(1 : D)} := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    apply hx
    rw [_root_.Algebra.mem_bot]
    exact ⟨c, by simpa [_root_.Algebra.smul_def, mul_one] using hc⟩
  obtain ⟨ω₂, hω₂x, hω₂ker⟩ := Submodule.exists_le_ker_of_notMem hx_span
  have hω₂_one : ω₂ 1 = 0 :=
    LinearMap.mem_ker.mp (hω₂ker (Submodule.subset_span (Set.mem_singleton (1 : D))))
  have h1_not_bot : (1 : D) ∉ (⊥ : Submodule F D) := by
    simpa only [Submodule.mem_bot] using (one_ne_zero : (1 : D) ≠ 0)
  obtain ⟨ω₁, hω₁_one, _⟩ := Submodule.exists_le_ker_of_notMem h1_not_bot
  let φ : LinearMap.BilinForm F D := (LinearMap.mul F F).compl₁₂ ω₁ ω₂
  have hφ : ∀ u v : D, u * v = 0 → φ u v = 0 := by
    intro u v huv
    simp only [φ, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    rcases mul_eq_zero.mp huv with rfl | rfl
    · rw [map_zero, zero_mul]
    · rw [map_zero, mul_zero]
  have hsym := (isZeroProductDetermined_iff_apply_one_eq_one_apply.mp hzpd) φ hφ x
  simp only [φ, LinearMap.compl₁₂_apply, LinearMap.mul_apply', hω₂_one, mul_zero] at hsym
  exact mul_ne_zero hω₁_one hω₂x hsym.symm

/-- No `F`-algebra `D` without zero divisors and properly containing `⊥ : Subalgebra F D` is
two-sided zero product determined over `F`. -/
theorem not_isTwoSidedZeroProductDetermined_of_noZeroDivisors {F D : Type*} [Field F] [Ring D]
    [Algebra F D] [NoZeroDivisors D] [Nontrivial D] (hnot : ∃ x : D, x ∉ (⊥ : Subalgebra F D)) :
    ¬ IsTwoSidedZeroProductDetermined F D := fun _ ↦
  not_isZeroProductDetermined_of_noZeroDivisors hnot
    IsTwoSidedZeroProductDetermined.isZeroProductDetermined

/-- Positive witness: `Matrix (Fin 2) (Fin 2) ℚ` is two-sided zero product determined over `ℚ`. -/
theorem isTwoSidedZeroProductDetermined_matrix_fin_two_rat :
    IsTwoSidedZeroProductDetermined ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  have : IsZeroProductDetermined ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    Matrix.isZeroProductDetermined (by simp)
  exact IsAssociativeSeparable.isTwoSidedZeroProductDetermined

/-- Positive witness in characteristic `2`: `Matrix (Fin 2) (Fin 2) (RatFunc (ZMod 2))` is
two-sided zero product determined over `RatFunc (ZMod 2)`. -/
theorem isTwoSidedZeroProductDetermined_matrix_fin_two_ratFunc_zmod_two :
    IsTwoSidedZeroProductDetermined (RatFunc (ZMod 2))
      (Matrix (Fin 2) (Fin 2) (RatFunc (ZMod 2))) := by
  have : IsZeroProductDetermined (RatFunc (ZMod 2))
      (Matrix (Fin 2) (Fin 2) (RatFunc (ZMod 2))) :=
    Matrix.isZeroProductDetermined (by simp)
  exact IsAssociativeSeparable.isTwoSidedZeroProductDetermined

/-- Negative witness (non-division simple algebra):
`Matrix (Fin 2) (Fin 2) InseparableQuadraticField` is not a division algebra. -/
theorem not_forall_isUnit_matrix_fin_two_inseparableQuadraticField :
    ¬ ∀ x : Matrix (Fin 2) (Fin 2) _root_.Algebra.InseparableQuadraticField,
      x ≠ 0 → IsUnit x :=
  FiniteWedderburnAlgebraPresentation.not_forall_isUnit_matrix (by decide)

/-- Negative witness (non-separable non-division simple algebra):
`Matrix (Fin 2) (Fin 2) InseparableQuadraticField` is not associative separable over
`RatFunc (ZMod 2)`. -/
theorem not_isAssociativeSeparable_matrix_fin_two_inseparableQuadraticField :
    ¬ _root_.Algebra.IsAssociativeSeparable (RatFunc (ZMod 2))
        (Matrix (Fin 2) (Fin 2) _root_.Algebra.InseparableQuadraticField) := by
  intro hsep
  let K := RatFunc (ZMod 2)
  let L := _root_.Algebra.InseparableQuadraticField
  have hss : IsSemisimpleRing (L ⊗[K] Matrix (Fin 2) (Fin 2) L) :=
    _root_.Algebra.IsAssociativeSeparable.isSemisimpleRing_fieldBaseChange
      K L (Matrix (Fin 2) (Fin 2) L)
  let e₁ : L ⊗[K] Matrix (Fin 2) (Fin 2) L ≃ₐ[K] L ⊗[K] (L ⊗[K] Matrix (Fin 2) (Fin 2) K) :=
    _root_.Algebra.TensorProduct.congr _root_.AlgEquiv.refl (matrixEquivTensor (Fin 2) K L)
  let e₂ : L ⊗[K] (L ⊗[K] Matrix (Fin 2) (Fin 2) K) ≃ₐ[K]
      (L ⊗[K] L) ⊗[K] Matrix (Fin 2) (Fin 2) K :=
    (_root_.Algebra.TensorProduct.assoc K K K L L (Matrix (Fin 2) (Fin 2) K)).symm.restrictScalars K
  let e₃ : (L ⊗[K] L) ⊗[K] Matrix (Fin 2) (Fin 2) K ≃ₐ[K] Matrix (Fin 2) (Fin 2) (L ⊗[K] L) :=
    (matrixEquivTensor (Fin 2) K (L ⊗[K] L)).symm
  have hss_mat : IsSemisimpleRing (Matrix (Fin 2) (Fin 2) (L ⊗[K] L)) :=
    (e₁.trans (e₂.trans e₃)).toRingEquiv.isSemisimpleRing
  exact _root_.Algebra.not_isSemisimpleRing_tensor_inseparableQuadraticField
    (_root_.Matrix.isSemisimpleRing_iff.mp hss_mat)

/-- Negative witness (non-division simple algebra failing 2-zpd):
`Matrix (Fin 2) (Fin 2) InseparableQuadraticField` is finite-dimensional and simple over
`RatFunc (ZMod 2)`, yet is not two-sided zero product determined over `RatFunc (ZMod 2)`. -/
theorem not_isTwoSidedZeroProductDetermined_matrix_fin_two_inseparableQuadraticField :
    ¬ IsTwoSidedZeroProductDetermined (RatFunc (ZMod 2))
        (Matrix (Fin 2) (Fin 2) _root_.Algebra.InseparableQuadraticField) := by
  rw [IsSimpleRing.isTwoSidedZeroProductDetermined_iff_isAssociativeSeparable
    not_forall_isUnit_matrix_fin_two_inseparableQuadraticField]
  exact not_isAssociativeSeparable_matrix_fin_two_inseparableQuadraticField

/-- Combined witness on `Matrix (Fin 2) (Fin 2) InseparableQuadraticField` over
`RatFunc (ZMod 2)`: it is finite-dimensional, simple, not a division algebra, not associative
separable, and not two-sided zero product determined. -/
theorem isSimpleRing_not_isAssociativeSeparable_matrix_fin_two_inseparable :
    IsSimpleRing (Matrix (Fin 2) (Fin 2) _root_.Algebra.InseparableQuadraticField) ∧
      FiniteDimensional (RatFunc (ZMod 2))
        (Matrix (Fin 2) (Fin 2) _root_.Algebra.InseparableQuadraticField) ∧
      (¬ ∀ x : Matrix (Fin 2) (Fin 2) _root_.Algebra.InseparableQuadraticField,
        x ≠ 0 → IsUnit x) ∧
      ¬ _root_.Algebra.IsAssociativeSeparable (RatFunc (ZMod 2))
          (Matrix (Fin 2) (Fin 2) _root_.Algebra.InseparableQuadraticField) ∧
      ¬ IsTwoSidedZeroProductDetermined (RatFunc (ZMod 2))
          (Matrix (Fin 2) (Fin 2) _root_.Algebra.InseparableQuadraticField) :=
  ⟨inferInstance, inferInstance,
    not_forall_isUnit_matrix_fin_two_inseparableQuadraticField,
    not_isAssociativeSeparable_matrix_fin_two_inseparableQuadraticField,
    not_isTwoSidedZeroProductDetermined_matrix_fin_two_inseparableQuadraticField⟩

/-- Positive separability witness on a division algebra: `ℂ` is associative separable over `ℝ`. -/
theorem isAssociativeSeparable_real_complex : _root_.Algebra.IsAssociativeSeparable ℝ ℂ :=
  (_root_.Algebra.isAssociativeSeparable_iff_isSemisimpleRing_of_charZero ℝ ℂ).mpr inferInstance

/-- Negative 2-zpd witness on a separable division algebra: `ℂ` is finite-dimensional, simple,
associative separable, and a division algebra over `ℝ`, yet is not two-sided zero product
determined over `ℝ`. -/
theorem not_isTwoSidedZeroProductDetermined_real_complex :
    ¬ IsTwoSidedZeroProductDetermined ℝ ℂ := by
  apply not_isTwoSidedZeroProductDetermined_of_noZeroDivisors
  refine ⟨Complex.I, fun hmem ↦ ?_⟩
  obtain ⟨r, hr⟩ := _root_.Algebra.mem_bot.mp hmem
  have him := congrArg Complex.im hr
  simp at him

/-- Combined witness on `ℂ` over `ℝ`: `ℂ` is finite-dimensional, simple, a division algebra, and
associative separable over `ℝ`, yet is not two-sided zero product determined over `ℝ`. -/
theorem isSimpleRing_finiteDimensional_not_isTwoSidedZeroProductDetermined_real_complex :
    IsSimpleRing ℂ ∧ FiniteDimensional ℝ ℂ ∧ (∀ x : ℂ, x ≠ 0 → IsUnit x) ∧
      _root_.Algebra.IsAssociativeSeparable ℝ ℂ ∧ ¬ IsTwoSidedZeroProductDetermined ℝ ℂ :=
  ⟨inferInstance, inferInstance, fun _ hx ↦ isUnit_iff_ne_zero.mpr hx,
    isAssociativeSeparable_real_complex, not_isTwoSidedZeroProductDetermined_real_complex⟩

/-- Positive separability witness on a central division algebra: `ℍ[ℝ]` is associative separable
over `ℝ`. -/
theorem isAssociativeSeparable_real_quaternion : _root_.Algebra.IsAssociativeSeparable ℝ ℍ[ℝ] :=
  (_root_.Algebra.isAssociativeSeparable_iff_isSemisimpleRing_of_charZero ℝ ℍ[ℝ]).mpr inferInstance

/-- Negative 2-zpd witness on a central division algebra: `ℍ[ℝ]` is finite-dimensional, central
simple, associative separable, and a division algebra over `ℝ`, yet is not two-sided zero product
determined over `ℝ`. -/
theorem not_isTwoSidedZeroProductDetermined_real_quaternion :
    ¬ IsTwoSidedZeroProductDetermined ℝ ℍ[ℝ] := by
  apply not_isTwoSidedZeroProductDetermined_of_noZeroDivisors
  refine ⟨⟨0, 1, 0, 0⟩, fun hmem ↦ ?_⟩
  obtain ⟨r, hr⟩ := _root_.Algebra.mem_bot.mp hmem
  have him := congrArg QuaternionAlgebra.imI hr
  simp at him

/-- Combined witness on `ℍ[ℝ]` over `ℝ`: `ℍ[ℝ]` is finite-dimensional, central simple, a division
algebra, and associative separable over `ℝ`, yet is not two-sided zero product determined over
`ℝ`. -/
theorem isSimpleRing_finiteDimensional_not_isTwoSidedZeroProductDetermined_real_quaternion :
    IsSimpleRing ℍ[ℝ] ∧ FiniteDimensional ℝ ℍ[ℝ] ∧ (∀ x : ℍ[ℝ], x ≠ 0 → IsUnit x) ∧
      _root_.Algebra.IsAssociativeSeparable ℝ ℍ[ℝ] ∧ ¬ IsTwoSidedZeroProductDetermined ℝ ℍ[ℝ] :=
  ⟨inferInstance, inferInstance, fun _ hx ↦ isUnit_iff_ne_zero.mpr hx,
    isAssociativeSeparable_real_quaternion, not_isTwoSidedZeroProductDetermined_real_quaternion⟩

end Algebra

end PaperLib
