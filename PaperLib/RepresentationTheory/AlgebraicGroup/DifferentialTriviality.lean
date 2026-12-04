module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Semisimple.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Differential triviality criterion for representations in characteristic zero

Over a field `k` of characteristic zero, a finite-dimensional representation (right comodule `V`)
of a geometrically connected finite-type affine algebraic group `H : FiniteTypeCommHopfAlgCat k`
is trivial (`‹Comodule k H V› = Comodule.trivial`) if and only if its differentiated Lie algebra
representation `TauCeti.Comodule.differential` vanishes.

The algebraically closed case uses the coordinate morphism `coordinateBialgHom : O(GL_n) → H`
attached to a finite basis of `V`. Vanishing of `differential` forces the Lie subalgebra of its
scheme-theoretic kernel `kernelHopfIdeal` to be `⊤`. By Cartier's theorem in characteristic zero,
the kernel subgroup is smooth, so connectedness of `Spec H` forces `kernelHopfIdeal = ⊥` via
`HopfIdeal.eq_bot_of_lieSubalgebra_eq_top`. Every shifted matrix generator `Xᵢⱼ - δᵢⱼ` lies in
the augmentation ideal of `O(GL_n)` and therefore maps to zero in `H`, forcing the coefficient
matrix to be the identity matrix and hence the coaction to be trivial.

Over an arbitrary field `k` of characteristic zero, base-change compatibility of `differential`
transports vanishing to `AlgebraicClosure k ⊗[k] V` over `AlgebraicClosure k ⊗[k] H`, where
geometric connectedness supplies connectedness of the prime spectrum; triviality then descends
back along `k → AlgebraicClosure k`.

## Main results

* `PaperLib.Comodule.differential_eq_zero_of_eq_trivial`: a trivial comodule has zero differential.
* `PaperLib.Comodule.isTrivial_lieModule_iff_differential_eq_zero`: triviality of the induced
  `LieModule` structure via `LieRingModule.compLieHom` is equivalent to `differential = 0`.
* `PaperLib.Comodule.baseChange_trivial`,
  `PaperLib.Comodule.eq_trivial_of_baseChange_eq_trivial`,
  `PaperLib.Comodule.baseChange_eq_trivial_iff`: base change preserves and reflects triviality of
  comodules over a field.
* `PaperLib.Comodule.differential_baseChange_mapValue`,
  `PaperLib.Comodule.differential_baseChange_eq_zero_iff`: compatibility of `differential` with
  base change of scalars.
* `PaperLib.Comodule.eq_trivial_of_differential_eq_zero_of_isAlgClosed`,
  `PaperLib.Comodule.differential_eq_zero_iff_eq_trivial_of_isAlgClosed`: algebraically closed
  characteristic-zero differential triviality criterion.
* `PaperLib.Comodule.differential_eq_zero_iff_eq_trivial`,
  `PaperLib.Comodule.isTrivial_lieModule_iff_eq_trivial`,
  `PaperLib.Comodule.not_isTrivial_lieModule_of_ne_trivial`: general characteristic-zero criterion
  for geometrically connected finite-type affine algebraic groups.
* `PaperLib.Comodule.differential_eq_zero_iff_eq_trivial_of_semisimple`,
  `PaperLib.Comodule.not_isTrivial_lieModule_of_ne_trivial_of_semisimple`: specialization to
  semisimple groups.
* `PaperLib.Comodule.standardComodule_sl2_rat_ne_trivial`,
  `PaperLib.Comodule.differential_standardComodule_sl2_rat_ne_zero`,
  `PaperLib.Comodule.not_isTrivial_lieModule_standardComodule_sl2_rat`: concrete nontrivial witness
  on the standard representation of `SL₂` over `ℚ`.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), Chapter 10.
* J. E. Humphreys, *Linear Algebraic Groups*, Springer-Verlag (1975), §13.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Springer-Verlag (1979).
* J. C. Jantzen, *Representations of Algebraic Groups*, AMS (2007).
-/

public section

open scoped TensorProduct

namespace PaperLib.Comodule

open TauCeti
open TauCeti.Comodule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

section Basic

variable {R : Type u} {H : Type v} {M : Type w}
variable [CommRing R] [CommRing H] [Bialgebra R H]
variable [AddCommGroup M] [Module R M] [Comodule R H M]

/-- If a right comodule over a commutative bialgebra is trivial, then its differentiated Lie
algebra representation vanishes. -/
theorem differential_eq_zero_of_eq_trivial
    (h : ‹Comodule R H M› = Comodule.trivial (R := R) (C := H) (M := M)) :
    differential (R := R) (H := H) (M := M) = 0 := by
  ext d m
  have hm : coact (R := R) (C := H) (M := M) m = m ⊗ₜ[R] (1 : H) := by
    rw [h]
    rfl
  exact differential_eq_zero_of_coact_eq_tmul_one hm d

/-- Equipping a comodule with the `LieRingModule` structure pulled back along `differential`,
triviality as a Lie module is equivalent to vanishing of `differential`. -/
theorem isTrivial_lieModule_iff_differential_eq_zero :
    let _ : LieRingModule (Derivation R H (Bialgebra.CounitAlgebra R H R)) M :=
      LieRingModule.compLieHom M (differential (R := R) (H := H) (M := M))
    LieModule.IsTrivial (Derivation R H (Bialgebra.CounitAlgebra R H R)) M ↔
      differential (R := R) (H := H) (M := M) = 0 := by
  let _ : LieRingModule (Derivation R H (Bialgebra.CounitAlgebra R H R)) M :=
    LieRingModule.compLieHom M (differential (R := R) (H := H) (M := M))
  constructor
  · intro h
    ext d m
    have htriv := h.trivial d m
    rw [LieRingModule.compLieHom_apply, Module.End.lie_apply] at htriv
    exact htriv
  · intro hd
    refine ⟨fun d m ↦ ?_⟩
    rw [LieRingModule.compLieHom_apply, Module.End.lie_apply, hd]
    rfl

end Basic

section TrivialBaseChange

section Forward

attribute [local instance] Comodule.trivial

/-- Base change of the trivial right comodule is the trivial right comodule over the
base-changed bialgebra. -/
theorem baseChange_trivial {R A H M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Semiring H] [Bialgebra R H] [AddCommMonoid M] [Module R M] :
    Comodule.baseChange (R := R) (H := H) (M := M) A =
      Comodule.trivial (R := A) (C := A ⊗[R] H) (M := A ⊗[R] M) := by
  apply Comodule.ext
  rw [baseChange_coact]
  apply TensorProduct.AlgebraTensorModule.ext
  intro a m
  rw [baseChangeCoact_tmul, trivial_coact_apply,
    TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
    ← Algebra.TensorProduct.one_def]
  rfl

end Forward

/-- Descent of comodule triviality along a nontrivial commutative algebra over a field: if
`K ⊗[k] M` is trivial as a `K ⊗[k] H`-comodule, then `M` is trivial as an `H`-comodule. -/
theorem eq_trivial_of_baseChange_eq_trivial {k K H M : Type*} [Field k] [CommRing K] [Nontrivial K]
    [Algebra k K] [Semiring H] [Bialgebra k H] [AddCommMonoid M] [Module k M] [Comodule k H M]
    (h : Comodule.baseChange (R := k) (H := H) (M := M) K =
      Comodule.trivial (R := K) (C := K ⊗[k] H) (M := K ⊗[k] M)) :
    ‹Comodule k H M› = Comodule.trivial (R := k) (C := H) (M := M) := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k (one_ne_zero : (1 : K) ≠ 0)
  let ψ : Module.Dual k K := (φ 1)⁻¹ • φ
  have hψ : ψ 1 = 1 := by simp [ψ, inv_mul_cancel₀ hφ]
  apply Comodule.ext
  apply LinearMap.ext
  intro m
  have hcoact :
      baseChangeCoact (R := k) (H := H) (M := M) K (1 ⊗ₜ[k] m) =
        (1 ⊗ₜ[k] m) ⊗ₜ[K] (1 : K ⊗[k] H) := by
    have h1 := congrArg (fun c : Comodule K (K ⊗[k] H) (K ⊗[k] M) ↦ c.coact (1 ⊗ₜ[k] m)) h
    rw [baseChange_coact] at h1
    exact h1
  rw [baseChangeCoact_tmul, Algebra.TensorProduct.one_def,
    ← TensorProduct.AlgebraTensorModule.distribBaseChange_tmul] at hcoact
  have htmul : (1 : K) ⊗ₜ[k] coact (R := k) (C := H) (M := M) m =
      (1 : K) ⊗ₜ[k] (m ⊗ₜ[k] (1 : H)) :=
    (TensorProduct.AlgebraTensorModule.distribBaseChange k K M H).injective hcoact
  have hres := congrArg (fun t ↦ TensorProduct.lid k (M ⊗[k] H) (ψ.rTensor (M ⊗[k] H) t)) htmul
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hψ, one_smul] at hres
  exact hres

/-- Over a field, a comodule is trivial if and only if its base change along a nontrivial
commutative algebra is trivial. -/
theorem baseChange_eq_trivial_iff {k K H M : Type*} [Field k] [CommRing K] [Nontrivial K]
    [Algebra k K] [Semiring H] [Bialgebra k H] [AddCommMonoid M] [Module k M] [Comodule k H M] :
    Comodule.baseChange (R := k) (H := H) (M := M) K =
        Comodule.trivial (R := K) (C := K ⊗[k] H) (M := K ⊗[k] M) ↔
      ‹Comodule k H M› = Comodule.trivial (R := k) (C := H) (M := M) :=
  ⟨eq_trivial_of_baseChange_eq_trivial, fun h ↦ h ▸ baseChange_trivial⟩

end TrivialBaseChange

section DifferentialBaseChange

attribute [local instance] Comodule.baseChange

/-- Differentiating the base-changed comodule at a scalar-extended tangent vector agrees with the
scalar extension of the original differentiated endomorphism. -/
theorem differential_baseChange_mapValue {R A H M : Type*}
    [CommRing R] [CommRing A] [Algebra R A] [CommRing H] [Bialgebra R H]
    [AddCommGroup M] [Module R M] [Comodule R H M]
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    differential (R := A) (H := A ⊗[R] H) (M := A ⊗[R] M)
        (tangentBaseChangeLieEquiv (R := R) (K := A) (H := H)
          (Derivation.mapValue (Algebra.ofId R A) d)) =
      (differential (R := R) (H := H) (M := M) d).baseChange A := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a m
  rw [differential_apply, baseChange_coact, baseChangeCoact_tmul, LinearMap.baseChange_tmul,
    differential_apply]
  induction coact (R := R) (C := H) (M := M) m using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul n h =>
    have hval : Bialgebra.CounitAlgebra.algEquivSelf R H A
        (Derivation.mapValue (Algebra.ofId R A) d h) =
        algebraMap R A (Bialgebra.CounitAlgebra.algEquivSelf R H R (d h)) := by
      rw [Derivation.mapValue_apply]
      rw [Bialgebra.CounitAlgebra.algEquivSelf_apply (R := R) (A := H) (B := A)
        ((Algebra.ofId R A) (d h) : Bialgebra.CounitAlgebra R H A)]
      rw [Bialgebra.CounitAlgebra.algEquivSelf_apply (R := R) (A := H) (B := R) (d h)]
      rfl
    simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
      LinearMap.tensorComponent_tmul, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      Derivation.coeFn_coe, tangentBaseChangeLieEquiv_tmul, AlgEquiv.apply_symm_apply, one_mul,
      hval]
    rw [TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def, TensorProduct.smul_tmul]

/-- Contracting the base-changed differential against a functional on the base extension recovers
the original differential at the induced `k`-valued derivation. -/
private theorem lid_rTensor_differential_baseChange_tmul {k K H M : Type*}
    [Field k] [CommRing K] [Algebra k K] [CommRing H] [Bialgebra k H]
    [AddCommGroup M] [Module k M] [Comodule k H M]
    (d : Derivation K (K ⊗[k] H) (Bialgebra.CounitAlgebra K (K ⊗[k] H) K))
    (φ : Module.Dual k K) (a : K) (m : M) :
    TensorProduct.lid k M
        (φ.rTensor M
          (differential (R := K) (H := K ⊗[k] H) (M := K ⊗[k] M) d (a ⊗ₜ[k] m))) =
      differential (R := k) (H := H) (M := M)
        (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)
          ((φ ∘ₗ LinearMap.mulLeft k a) ∘ₗ
            (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := K)).symm
              ((tangentBaseChangeLieEquiv (R := k) (K := K) (H := H)).symm d)))
        m := by
  let d' := (tangentBaseChangeLieEquiv (R := k) (K := K) (H := H)).symm d
  let f := (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := K)).symm d'
  let dφ := Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)
    ((φ ∘ₗ LinearMap.mulLeft k a) ∘ₗ f)
  have hdφ (h : H) : Bialgebra.CounitAlgebra.algEquivSelf k H k (dφ h) =
      φ (a * Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[k] H) K (d (1 ⊗ₜ[k] h))) := by
    rw [Derivation.algEquivSelf_cotangentLinearEquiv_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply]
    have hf : f (Bialgebra.cotangentMap k H h) =
        Bialgebra.CounitAlgebra.algEquivSelf k H K (d' h) := by
      have := Derivation.algEquivSelf_cotangentLinearEquiv_apply (R := k) (A := H) (B := K) f h
      simpa only [f, LinearEquiv.apply_symm_apply] using this.symm
    rw [hf, tangentBaseChangeLieEquiv_symm_apply, AlgEquiv.apply_symm_apply]
  rw [differential_apply, baseChange_coact, baseChangeCoact_tmul, differential_apply]
  induction coact (R := k) (C := H) (M := M) m using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul n h =>
    simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
      LinearMap.tensorComponent_tmul, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      Derivation.coeFn_coe, TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, mul_comm _ a]
    rw [← hdφ h]

/-- Over a field, the differentiated representation vanishes after base change along any nontrivial
commutative algebra if and only if it vanishes over the base field. -/
theorem differential_baseChange_eq_zero_iff {k K H M : Type*}
    [Field k] [CommRing K] [Nontrivial K] [Algebra k K] [CommRing H] [Bialgebra k H]
    [AddCommGroup M] [Module k M] [Comodule k H M] :
    differential (R := K) (H := K ⊗[k] H) (M := K ⊗[k] M) = 0 ↔
      differential (R := k) (H := H) (M := M) = 0 := by
  constructor
  · intro hK
    ext d m
    have htmul : (1 : K) ⊗ₜ[k] differential (R := k) (H := H) (M := M) d m = 0 := by
      have hbc := LinearMap.congr_fun
        (differential_baseChange_mapValue (R := k) (A := K) (H := H) (M := M) d) (1 ⊗ₜ[k] m)
      rw [LinearMap.baseChange_tmul, hK] at hbc
      exact hbc.symm
    by_contra hne
    exact TauCeti.tmul_ne_zero (R := k) (one_ne_zero : (1 : K) ≠ 0) hne htmul
  · intro hk
    apply LieHom.ext
    intro d
    apply TensorProduct.AlgebraTensorModule.ext
    intro a m
    apply TauCeti.tensor_eq_zero_of_forall_rTensor_eq_zero
      (fun φ : Module.Dual k K ↦ φ)
      (fun x hx ↦ (Module.forall_dual_apply_eq_zero_iff k x).mp hx)
    intro φ
    apply (TensorProduct.lid k M).injective
    rw [map_zero, lid_rTensor_differential_baseChange_tmul, hk]
    rfl

end DifferentialBaseChange

section IsAlgClosed

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k} [ConnectedSpace (PrimeSpectrum H)]
variable {V : Type w} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Comodule k H V]

/-- Over an algebraically closed field of characteristic zero, a finite-dimensional representation
of a connected finite-type affine algebraic group with zero differentiated action is trivial. -/
theorem eq_trivial_of_differential_eq_zero_of_isAlgClosed
    (hd : differential (R := k) (H := H) (M := V) = 0) :
    ‹Comodule k H V› = Comodule.trivial (R := k) (C := H) (M := V) := by
  let n := Module.finrank k V
  let b : Module.Basis (Fin n) k V := Module.finBasis k V
  let f : GeneralLinear.coordinateHopfAlgebra k n ⟶ H.obj :=
    _root_.CommHopfAlgCat.ofHom (coordinateBialgHom (R := k) (H := H) (M := V) b)
  let I : HopfIdeal k H := CommHopfAlgCat.kernelHopfIdeal f
  let _ : Algebra.Smooth k (H ⧸ I.toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_of_charZero k (_root_.CommHopfAlgCat.of k (H ⧸ I.toIdeal)))
  have hlie : I.lieSubalgebra (B := k) = ⊤ :=
    eq_top_iff.mpr fun d _ ↦
      (Derivation.mem_lieSubalgebra_kernel_coordinateBialgHom_iff d b).mpr (by rw [hd]; rfl)
  have hI : I = ⊥ := HopfIdeal.eq_bot_of_lieSubalgebra_eq_top I hlie
  have hcoeff (i j : Fin n) :
      coefficientMatrix (C := H) b i j = if i = j then 1 else 0 := by
    let x : GeneralLinear.coordinateHopfAlgebra k n :=
      GeneralLinear.coordinateHopfAlgebraAlgEquiv k n
        (GeneralLinear.coordinateRingMap k n (MvPolynomial.X (i, j))) -
        algebraMap k (GeneralLinear.coordinateHopfAlgebra k n) (if i = j then 1 else 0)
    have hx : Coalgebra.counit (R := k) x = 0 := by
      simp only [x, map_sub, GeneralLinear.coordinateHopfAlgebra_counit_X]
      split_ifs <;> simp
    have hmem : f.hom x ∈ I := CommHopfAlgCat.mem_kernelHopfIdeal_of_mem_augmentation f hx
    rw [hI, HopfIdeal.mem_bot] at hmem
    have hval : f.hom x =
        coefficientMatrix (C := H) b i j - (if i = j then 1 else 0) := by
      simp only [f, x, _root_.CommHopfAlgCat.hom_ofHom, map_sub, AlgHomClass.commutes,
        coordinateBialgHom_X]
      split_ifs <;> simp
    exact sub_eq_zero.mp (hval ▸ hmem)
  apply Comodule.ext
  apply b.ext
  intro j
  rw [coact_basis_eq_sum_coefficientMatrix (C := H) b j]
  have hsum : (∑ i : Fin n, b i ⊗ₜ[k] coefficientMatrix (C := H) b i j) =
      b j ⊗ₜ[k] (1 : H) := by
    rw [Finset.sum_eq_single j]
    · simp [hcoeff]
    · intro i _ hij
      simp [hcoeff, hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  exact hsum

/-- Over an algebraically closed field of characteristic zero, a finite-dimensional representation
of a connected finite-type affine algebraic group has zero differentiated action if and only if
the representation is trivial. -/
theorem differential_eq_zero_iff_eq_trivial_of_isAlgClosed :
    differential (R := k) (H := H) (M := V) = 0 ↔
      ‹Comodule k H V› = Comodule.trivial (R := k) (C := H) (M := V) :=
  ⟨eq_trivial_of_differential_eq_zero_of_isAlgClosed, differential_eq_zero_of_eq_trivial⟩

end IsAlgClosed

section CharZero

variable {k : Type u} [Field k] [CharZero k]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}
variable {V : Type w} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Comodule k H V]

/-- Over a field of characteristic zero, a finite-dimensional representation of a geometrically
connected finite-type affine algebraic group has zero differentiated Lie algebra action if and
only if it is trivial. -/
theorem differential_eq_zero_iff_eq_trivial
    (hconn : geometricallyConnectedCommHopfAlgProperty k H.obj) :
    differential (R := k) (H := H) (M := V) = 0 ↔
      ‹Comodule k H V› = Comodule.trivial (R := k) (C := H) (M := V) := by
  let K := AlgebraicClosure k
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let HK : FiniteTypeCommHopfAlgCat.{u, u} K := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  let _ : ConnectedSpace (PrimeSpectrum HK) := hconn.connectedSpace_algebraicClosureBaseChange
  let _ : Comodule K HK (K ⊗[k] V) := Comodule.baseChange (R := k) (H := H) (M := V) K
  rw [← differential_baseChange_eq_zero_iff (k := k) (K := K) (H := H) (M := V),
    ← baseChange_eq_trivial_iff (k := k) (K := K) (H := H) (M := V)]
  exact differential_eq_zero_iff_eq_trivial_of_isAlgClosed (k := K) (H := HK) (V := K ⊗[k] V)

/-- Over a field of characteristic zero, the differentiated Lie module of a finite-dimensional
representation of a geometrically connected finite-type affine algebraic group is trivial if and
only if the comodule itself is trivial. -/
theorem isTrivial_lieModule_iff_eq_trivial
    (hconn : geometricallyConnectedCommHopfAlgProperty k H.obj) :
    let _ : LieRingModule (Derivation k H (Bialgebra.CounitAlgebra k H k)) V :=
      LieRingModule.compLieHom V (differential (R := k) (H := H) (M := V))
    LieModule.IsTrivial (Derivation k H (Bialgebra.CounitAlgebra k H k)) V ↔
      ‹Comodule k H V› = Comodule.trivial (R := k) (C := H) (M := V) :=
  (isTrivial_lieModule_iff_differential_eq_zero (R := k) (H := H) (M := V)).trans
    (differential_eq_zero_iff_eq_trivial hconn)

/-- Over a field of characteristic zero, a nontrivial finite-dimensional representation of a
geometrically connected finite-type affine algebraic group induces a nontrivial Lie module via
`LieRingModule.compLieHom` and `LieModule.compLieHom` applied to `differential`. -/
theorem not_isTrivial_lieModule_of_ne_trivial
    (hconn : geometricallyConnectedCommHopfAlgProperty k H.obj)
    (h : ‹Comodule k H V› ≠ Comodule.trivial (R := k) (C := H) (M := V)) :
    let _ : LieRingModule (Derivation k H (Bialgebra.CounitAlgebra k H k)) V :=
      LieRingModule.compLieHom V (differential (R := k) (H := H) (M := V))
    ¬ LieModule.IsTrivial (Derivation k H (Bialgebra.CounitAlgebra k H k)) V := by
  let _ : LieRingModule (Derivation k H (Bialgebra.CounitAlgebra k H k)) V :=
    LieRingModule.compLieHom V (differential (R := k) (H := H) (M := V))
  exact mt (isTrivial_lieModule_iff_eq_trivial hconn).mp h

/-- Specialization of `differential_eq_zero_iff_eq_trivial` to semisimple affine algebraic groups
over a field of characteristic zero. -/
theorem differential_eq_zero_iff_eq_trivial_of_semisimple
    (hH : semisimpleCommHopfAlgProperty k H) :
    differential (R := k) (H := H) (M := V) = 0 ↔
      ‹Comodule k H V› = Comodule.trivial (R := k) (C := H) (M := V) :=
  differential_eq_zero_iff_eq_trivial hH.geometricallyConnected

/-- Specialization of `not_isTrivial_lieModule_of_ne_trivial` to semisimple affine algebraic
groups over a field of characteristic zero. -/
theorem not_isTrivial_lieModule_of_ne_trivial_of_semisimple
    (hH : semisimpleCommHopfAlgProperty k H)
    (h : ‹Comodule k H V› ≠ Comodule.trivial (R := k) (C := H) (M := V)) :
    let _ : LieRingModule (Derivation k H (Bialgebra.CounitAlgebra k H k)) V :=
      LieRingModule.compLieHom V (differential (R := k) (H := H) (M := V))
    ¬ LieModule.IsTrivial (Derivation k H (Bialgebra.CounitAlgebra k H k)) V :=
  not_isTrivial_lieModule_of_ne_trivial hH.geometricallyConnected h

end CharZero

section Witness

/-- The coordinate Hopf algebra of `SL₂` over `ℚ` packaged as a finite-type commutative Hopf
algebra with carrier definitionally equal to `SpecialLinear.coordinateHopfAlgebra ℚ 2`. -/
private noncomputable def sl2RatFiniteType : FiniteTypeCommHopfAlgCat ℚ :=
  ⟨SpecialLinear.coordinateHopfAlgebra ℚ 2, by
    rw [← SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj ℚ 2]
    exact (SpecialLinear.finiteTypeCoordinateHopfAlgebra ℚ 2).property⟩

private theorem sl2RatFiniteType_eq :
    sl2RatFiniteType = SpecialLinear.finiteTypeCoordinateHopfAlgebra ℚ 2 :=
  CategoryTheory.ObjectProperty.FullSubcategory.ext
    (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj ℚ 2).symm

/-- The standard two-dimensional representation of `SL₂` over `ℚ` is nontrivial as a comodule. -/
theorem standardComodule_sl2_rat_ne_trivial :
    SpecialLinear.standardComodule ℚ 2 ≠
      Comodule.trivial (R := ℚ) (C := SpecialLinear.coordinateHopfAlgebra ℚ 2)
        (M := Fin 2 → ℚ) := by
  intro h
  let g : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
    ⟨-(1 : Matrix (Fin 2) (Fin 2) ℚ), by
      rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin]
      norm_num⟩
  let p := (SpecialLinear.pointsMulEquiv (R := ℚ) (A := ℚ) 2).symm g
  have hstd :
      p.ofConv
          (let _ := SpecialLinear.standardComodule ℚ 2
          coefficientMatrix (C := SpecialLinear.coordinateHopfAlgebra ℚ 2)
            (Pi.basisFun ℚ (Fin 2)) 0 0) = -1 := by
    rw [SpecialLinear.ofConv_coefficientMatrix p 0 0, MulEquiv.apply_symm_apply]
    simp [g]
  have htriv :
      p.ofConv
          (let _ := Comodule.trivial (R := ℚ) (C := SpecialLinear.coordinateHopfAlgebra ℚ 2)
            (M := Fin 2 → ℚ)
          coefficientMatrix (C := SpecialLinear.coordinateHopfAlgebra ℚ 2)
            (Pi.basisFun ℚ (Fin 2)) 0 0) = 1 := by
    let _ := Comodule.trivial (R := ℚ) (C := SpecialLinear.coordinateHopfAlgebra ℚ 2)
      (M := Fin 2 → ℚ)
    have hcoeff :
        coefficientMatrix (C := SpecialLinear.coordinateHopfAlgebra ℚ 2)
          (Pi.basisFun ℚ (Fin 2)) 0 0 = 1 := by
      rw [coefficientMatrix_apply, matrixCoefficient_def, trivial_coact_apply]
      simp
    rw [hcoeff, map_one]
  have heq :
      (let _ := SpecialLinear.standardComodule ℚ 2
      coefficientMatrix (C := SpecialLinear.coordinateHopfAlgebra ℚ 2)
        (Pi.basisFun ℚ (Fin 2)) 0 0) =
      (let _ := Comodule.trivial (R := ℚ) (C := SpecialLinear.coordinateHopfAlgebra ℚ 2)
        (M := Fin 2 → ℚ)
      coefficientMatrix (C := SpecialLinear.coordinateHopfAlgebra ℚ 2)
        (Pi.basisFun ℚ (Fin 2)) 0 0) := by
    rw [h]
  have hcontr : (-1 : ℚ) = 1 := hstd.symm.trans ((congrArg p.ofConv heq).trans htriv)
  norm_num at hcontr

/-- The differentiated representation of `SL₂` over `ℚ` on its standard two-dimensional comodule
is nonzero. -/
theorem differential_standardComodule_sl2_rat_ne_zero :
    let _ : Comodule ℚ (SpecialLinear.coordinateHopfAlgebra ℚ 2) (Fin 2 → ℚ) :=
      SpecialLinear.standardComodule ℚ 2
    differential (R := ℚ) (H := SpecialLinear.coordinateHopfAlgebra ℚ 2)
        (M := Fin 2 → ℚ) ≠ 0 := by
  let _ : Comodule ℚ sl2RatFiniteType (Fin 2 → ℚ) := SpecialLinear.standardComodule ℚ 2
  have hss : semisimpleCommHopfAlgProperty ℚ sl2RatFiniteType := by
    rw [sl2RatFiniteType_eq]
    exact SpecialLinear.semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra ℚ 2
  exact mt (differential_eq_zero_iff_eq_trivial_of_semisimple (H := sl2RatFiniteType) hss).mp
    standardComodule_sl2_rat_ne_trivial

/-- The differentiated Lie module of `SL₂` over `ℚ` on its standard two-dimensional representation
is nontrivial. -/
theorem not_isTrivial_lieModule_standardComodule_sl2_rat :
    let _ : Comodule ℚ (SpecialLinear.coordinateHopfAlgebra ℚ 2) (Fin 2 → ℚ) :=
      SpecialLinear.standardComodule ℚ 2
    let _ : LieRingModule
        (Derivation ℚ (SpecialLinear.coordinateHopfAlgebra ℚ 2)
          (Bialgebra.CounitAlgebra ℚ (SpecialLinear.coordinateHopfAlgebra ℚ 2) ℚ))
        (Fin 2 → ℚ) :=
      LieRingModule.compLieHom (Fin 2 → ℚ)
        (differential (R := ℚ) (H := SpecialLinear.coordinateHopfAlgebra ℚ 2)
          (M := Fin 2 → ℚ))
    ¬ LieModule.IsTrivial
      (Derivation ℚ (SpecialLinear.coordinateHopfAlgebra ℚ 2)
        (Bialgebra.CounitAlgebra ℚ (SpecialLinear.coordinateHopfAlgebra ℚ 2) ℚ))
      (Fin 2 → ℚ) := by
  let _ : Comodule ℚ sl2RatFiniteType (Fin 2 → ℚ) := SpecialLinear.standardComodule ℚ 2
  have hss : semisimpleCommHopfAlgProperty ℚ sl2RatFiniteType := by
    rw [sl2RatFiniteType_eq]
    exact SpecialLinear.semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra ℚ 2
  exact not_isTrivial_lieModule_of_ne_trivial_of_semisimple (H := sl2RatFiniteType) hss
    standardComodule_sl2_rat_ne_trivial

end Witness

end PaperLib.Comodule
