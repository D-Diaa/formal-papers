module

public import PaperLib.Algebra.Algebra.CyclicQuotient
public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import TauCeti.Algebra.Algebra.Frobenius.Basic
public import TauCeti.RingTheory.Semisimple.Trace.Form

import TauCeti.Algebra.Algebra.Frobenius.Matrix
import TauCeti.Algebra.Algebra.Subalgebra.MaximalCommutative
import TauCeti.Algebra.CentralSimple.Centralizer.Simple
import TauCeti.Algebra.CentralSimple.MaximalSubfield.Separable
import TauCeti.FieldTheory.Galois.Hilbert90
import TauCeti.FieldTheory.Separable.Adjoin
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Characteristic-Free Reduced Trace Duality, Commutators, and Reduced Whitehead Groups

For a finite-dimensional central simple `K`-algebra `A` of degree `d = TauCeti.Algebra.deg K A ≥ 1`,
this module establishes:
1. The reduced trace bilinear form `reducedTraceForm K A`, the reduced norm-one subgroup
   `reducedNormOneSubgroup K A = SL₁(K, A)`, and the commutative reduced Whitehead group
   `ReducedWhiteheadGroup K A = SK₁(K, A) = SL₁(K, A) ⧸ [Aˣ, Aˣ]`.
2. Unconditional symmetric Frobenius duality of `reducedTrace K A` in arbitrary characteristic
   (contrasted with `Algebra.regularTraceForm K A = d • reducedTraceForm K A`), together with the
   exact commutator-kernel identity `TauCeti.commutatorSubmodule K A = ker (reducedTrace K A)` and
   canonical `K`-linear cyclic-quotient equivalence `TauCeti.cyclicQuotient K A ≃ₗ[K] K`.
3. Isomorphism and scalar-extension functoriality of `SL₁` and `SK₁`, vanishing of `SK₁(K, A)` for
   split algebras whenever `deg K A ≠ 2` or `|K| > 2`, the sharp `SK₁(𝔽₂, M₂(𝔽₂)) ≃* ℤˣ`
   obstruction, and Hilbert-90 commutator generation on degree-`2` central division algebras.

## Main declarations

* `PaperLib.Algebra.reducedTraceForm`, `PaperLib.Algebra.reducedNormOneSubgroup`,
  `PaperLib.Algebra.ReducedWhiteheadGroup`, `PaperLib.Algebra.reducedWhiteheadMk`:
  reduced trace bilinear form, norm-one subgroup `SL₁(K, A)`, and reduced Whitehead group `SK₁`.
* `PaperLib.Algebra.isSymmetricFrobeniusFunctional_reducedTrace`,
  `PaperLib.Algebra.nondegenerate_reducedTraceForm`, `PaperLib.Algebra.reducedTraceDualEquiv`,
  `PaperLib.Algebra.regularTraceForm_eq_deg_smul_reducedTraceForm`,
  `PaperLib.Algebra.nondegenerate_regularTraceForm_iff`: characteristic-free Frobenius duality.
* `PaperLib.Algebra.commutatorSubmodule_eq_ker_reducedTrace`,
  `PaperLib.Algebra.finrank_commutatorSubmodule_eq_deg_sq_sub_one`,
  `PaperLib.Algebra.reducedTraceCyclicQuotientEquiv`: exact additive commutator kernel and `HH₀`.
* `PaperLib.Algebra.reducedNormOneSubgroupCongr`, `PaperLib.Algebra.reducedWhiteheadGroupCongr`,
  `PaperLib.Algebra.reducedNormOneSubgroupBaseChange`,
  `PaperLib.Algebra.reducedWhiteheadGroupBaseChange`,
  `PaperLib.Algebra.reducedNormOneSubgroup_eq_commutator_of_isSplittingField`,
  `PaperLib.Algebra.reducedWhiteheadGroupMatrixF2Equiv`,
  `PaperLib.Algebra.skolemNoether_of_isCentral_target`,
  `PaperLib.Algebra.exists_commutator_eq_of_normOne_quadratic`,
  `PaperLib.Algebra.reducedNormOneSubgroup_eq_commutator_of_deg_eq_two`: functoriality, split
  dichotomy, small-field obstruction, and Hilbert-90 quaternion commutators.
-/

public section

open Polynomial Matrix
open scoped TensorProduct MatrixGroups commutatorElement IsMulCommutative _root_.Quaternion

namespace PaperLib.Algebra

open TauCeti TauCeti.Algebra

section Defs

variable (K A : Type*) [Field K] [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- The **reduced trace bilinear form** $T_{A/K}(x, y) = \mathrm{Trd}_{A/K}(x y)$ on `A`. -/
noncomputable def reducedTraceForm : LinearMap.BilinForm K A :=
  (LinearMap.mul K A).compr₂ (reducedTrace K A)

/-- Definitional formula for `PaperLib.Algebra.reducedTraceForm`. -/
theorem reducedTraceForm_def :
    reducedTraceForm K A = (LinearMap.mul K A).compr₂ (reducedTrace K A) := (rfl)

/-- Evaluation of `reducedTraceForm K A`: `reducedTraceForm K A x y = reducedTrace K A (x * y)`. -/
@[simp, grind =] theorem reducedTraceForm_apply (x y : A) :
    reducedTraceForm K A x y = reducedTrace K A (x * y) := by
  rw [reducedTraceForm_def]; rfl

/-- Symmetry of `reducedTraceForm`: `T(x, y) = T(y, x)`. -/
theorem reducedTraceForm_comm (x y : A) :
    reducedTraceForm K A x y = reducedTraceForm K A y x := by
  rw [reducedTraceForm_apply, reducedTraceForm_apply, reducedTrace_mul_comm]

/-- `reducedTraceForm K A` is a symmetric `K`-bilinear form. -/
theorem isSymm_reducedTraceForm : (reducedTraceForm K A).IsSymm := ⟨reducedTraceForm_comm K A⟩

/-- Associativity (invariance) of `reducedTraceForm`: `T(x * y, z) = T(x, y * z)`. -/
theorem reducedTraceForm_mul_left (x y z : A) :
    reducedTraceForm K A (x * y) z = reducedTraceForm K A x (y * z) := by simp [mul_assoc]

/-- The **reduced norm-one subgroup** $\mathrm{SL}_1(K, A) = \ker(\mathrm{Nrd}_{A/K}^\times)$ of
`Aˣ`. -/
noncomputable def reducedNormOneSubgroup : Subgroup Aˣ := (reducedNormUnits K A).ker

/-- Definitional formula for `PaperLib.Algebra.reducedNormOneSubgroup`. -/
theorem reducedNormOneSubgroup_def :
    reducedNormOneSubgroup K A = (reducedNormUnits K A).ker := (rfl)

/-- `reducedNormOneSubgroup K A` is a normal subgroup of `Aˣ`. -/
instance instNormalReducedNormOneSubgroup : (reducedNormOneSubgroup K A).Normal := by
  rw [reducedNormOneSubgroup_def]; infer_instance

variable {K A} in
/-- Membership characterization of `reducedNormOneSubgroup K A`: `u ∈ SL₁(K, A)` iff
`reducedNorm K A u = 1`. -/
@[simp, grind =] theorem mem_reducedNormOneSubgroup_iff {u : Aˣ} :
    u ∈ reducedNormOneSubgroup K A ↔ reducedNorm K A (u : A) = 1 := by
  rw [reducedNormOneSubgroup_def, MonoidHom.mem_ker, Units.ext_iff, val_reducedNormUnits,
    Units.val_one]

/-- Every multiplicative commutator in `Aˣ` has reduced norm `1`, so `[Aˣ, Aˣ] ≤ SL₁(K, A)`. -/
theorem commutator_units_le_reducedNormOneSubgroup :
    commutator Aˣ ≤ reducedNormOneSubgroup K A := by
  rw [reducedNormOneSubgroup_def]
  exact Group.Abelianization.commutator_le_ker (reducedNormUnits K A)

/-- **Reduced Whitehead group** $\mathrm{SK}_1(K, A)$ of `A`. -/
abbrev ReducedWhiteheadGroup : Type _ :=
  reducedNormOneSubgroup K A ⧸ (commutator Aˣ).comap (reducedNormOneSubgroup K A).subtype

/-- The pulled-back commutator subgroup is normal in `reducedNormOneSubgroup K A`. -/
instance instNormalComapCommutatorReducedNormOneSubgroup :
    ((commutator Aˣ).comap (reducedNormOneSubgroup K A).subtype).Normal :=
  Subgroup.Normal.comap inferInstance (reducedNormOneSubgroup K A).subtype

/-- `ReducedWhiteheadGroup K A` is a commutative group. -/
noncomputable instance instCommGroupReducedWhiteheadGroup :
    CommGroup (ReducedWhiteheadGroup K A) :=
  { (inferInstance : Group (ReducedWhiteheadGroup K A)) with
    mul_comm := by
      have : IsMulCommutative (ReducedWhiteheadGroup K A) :=
        Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr <| by
          rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_subtype_commutator]
          exact Subgroup.commutator_mono le_top le_top
      exact mul_comm' }

/-- The canonical surjective group homomorphism $\mathrm{SL}_1(K, A) \to \mathrm{SK}_1(K, A)$. -/
noncomputable def reducedWhiteheadMk :
    reducedNormOneSubgroup K A →* ReducedWhiteheadGroup K A :=
  QuotientGroup.mk' ((commutator Aˣ).comap (reducedNormOneSubgroup K A).subtype)

/-- Definitional formula for `PaperLib.Algebra.reducedWhiteheadMk`. -/
theorem reducedWhiteheadMk_def :
    reducedWhiteheadMk K A =
      QuotientGroup.mk' ((commutator Aˣ).comap (reducedNormOneSubgroup K A).subtype) := (rfl)

/-- `reducedWhiteheadMk K A` is surjective. -/
theorem reducedWhiteheadMk_surjective : Function.Surjective (reducedWhiteheadMk K A) := by
  rw [reducedWhiteheadMk_def]; exact QuotientGroup.mk'_surjective _

/-- The kernel of `reducedWhiteheadMk K A` is the preimage of `commutator Aˣ` in
`reducedNormOneSubgroup K A`. -/
@[simp, grind =] theorem ker_reducedWhiteheadMk :
    (reducedWhiteheadMk K A).ker =
      (commutator Aˣ).comap (reducedNormOneSubgroup K A).subtype := by
  rw [reducedWhiteheadMk_def, QuotientGroup.ker_mk']

variable {K A} in
/-- `reducedWhiteheadMk K A u = 1` iff `(u : Aˣ)` lies in `commutator Aˣ`. -/
@[simp, grind =] theorem reducedWhiteheadMk_eq_one_iff {u : reducedNormOneSubgroup K A} :
    reducedWhiteheadMk K A u = 1 ↔ (u : Aˣ) ∈ commutator Aˣ := by
  rw [← MonoidHom.mem_ker, ker_reducedWhiteheadMk, Subgroup.mem_comap, Subgroup.coe_subtype]

end Defs

section DualityAndCommutator

private lemma le_baseChange_commutatorSubmodule (K E A : Type*) [Field K] [Field E] [Algebra K E]
    [Ring A] [Algebra K A] :
    TauCeti.commutatorSubmodule E (E ⊗[K] A) ≤
      (TauCeti.commutatorSubmodule K A).baseChange E := by
  rw [← Submodule.ker_mkQ ((TauCeti.commutatorSubmodule K A).baseChange E),
    TauCeti.commutatorSubmodule_le_ker_iff]
  intro u v; rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  induction u using TensorProduct.inductionOn with
  | tmul e₁ x =>
    induction v using TensorProduct.inductionOn with
    | tmul e₂ y =>
      have h : (e₁ ⊗ₜ[K] x) * (e₂ ⊗ₜ[K] y) - (e₂ ⊗ₜ[K] y) * (e₁ ⊗ₜ[K] x) =
          (e₁ * e₂) ⊗ₜ[K] (x * y - y * x) := by
        rw [TensorProduct.tmul_sub, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_comm e₂ e₁]
      rw [h]
      exact Submodule.tmul_mem_baseChange_of_mem (e₁ * e₂)
        (TauCeti.mul_sub_mul_mem_commutatorSubmodule K A x y)
    | add v₁ v₂ hv₁ hv₂ => rw [mul_add, add_mul, add_sub_add_comm]; exact add_mem hv₁ hv₂
  | add u₁ u₂ hu₁ hu₂ => rw [add_mul, mul_add, add_sub_add_comm]; exact add_mem hu₁ hu₂

variable (K A : Type*) [Field K] [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- **Unconditional Frobenius functional property of `reducedTrace`.** -/
theorem isFrobeniusFunctional_reducedTrace :
    (reducedTrace K A).IsFrobeniusFunctional := by
  let E := SeparableClosure K
  obtain ⟨Φ⟩ := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed K E A
  have : Nonempty (Fin (deg K A)) := ⟨⟨0, deg_pos K A⟩⟩
  refine LinearMap.IsFrobeniusFunctional.of_left fun x hx ↦ ?_
  have hΦx : Φ ((1 : E) ⊗ₜ[K] x) = 0 := by
    refine (Matrix.isSymmetricFrobeniusFunctional_traceLinearMap (k := E)
      (Fin (deg K A))).isFrobeniusFunctional.eq_zero_of_forall_left fun M ↦ ?_
    obtain ⟨z, rfl⟩ := Φ.surjective M
    change (Φ ((1 : E) ⊗ₜ[K] x) * Φ z).trace = 0
    rw [← map_mul]
    have hz : ∀ t : E ⊗[K] A, (Φ (((1 : E) ⊗ₜ[K] x) * t)).trace = 0 := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul e y =>
        have htmul : ((1 : E) ⊗ₜ[K] x) * (e ⊗ₜ[K] y) = e • ((1 : E) ⊗ₜ[K] (x * y)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul',
            smul_eq_mul, mul_one]
        rw [htmul, map_smul, Matrix.trace_smul,
          ← algebraMap_reducedTrace_eq_trace K Φ (x * y), hx y, map_zero, smul_zero]
      | add u v hu hv => rw [mul_add, map_add, Matrix.trace_add, hu, hv, add_zero]
    exact hz z
  have hinj : Function.Injective ((Φ.restrictScalars K).toAlgHom.comp
      (Algebra.TensorProduct.includeRight : A →ₐ[K] E ⊗[K] A)) := RingHom.injective _
  exact hinj (by simpa using hΦx)

/-- **Unconditional symmetric Frobenius functional property of `reducedTrace`.** -/
theorem isSymmetricFrobeniusFunctional_reducedTrace :
    (reducedTrace K A).IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := isFrobeniusFunctional_reducedTrace K A
  apply_mul_comm := reducedTrace_mul_comm K

/-- `reducedTraceForm K A` is nondegenerate in every characteristic. -/
theorem nondegenerate_reducedTraceForm : (reducedTraceForm K A).Nondegenerate :=
  ⟨fun _ hx ↦ (isFrobeniusFunctional_reducedTrace K A).eq_zero_of_forall_left hx,
    fun _ hy ↦ (isFrobeniusFunctional_reducedTrace K A).eq_zero_of_forall_right hy⟩

/-- Canonical `K`-linear self-duality `A ≃ₗ[K] Module.Dual K A` via `reducedTraceForm K A`. -/
noncomputable def reducedTraceDualEquiv : A ≃ₗ[K] Module.Dual K A :=
  (isFrobeniusFunctional_reducedTrace K A).toDualEquiv

/-- Definitional formula for `PaperLib.Algebra.reducedTraceDualEquiv`. -/
theorem reducedTraceDualEquiv_def :
    reducedTraceDualEquiv K A = (isFrobeniusFunctional_reducedTrace K A).toDualEquiv := (rfl)

/-- Evaluation of `reducedTraceDualEquiv K A x` at `y`: equals `reducedTrace K A (x * y)`. -/
@[simp, grind =] theorem reducedTraceDualEquiv_apply_apply (x y : A) :
    reducedTraceDualEquiv K A x y = reducedTrace K A (x * y) := by
  rw [reducedTraceDualEquiv_def, LinearMap.IsFrobeniusFunctional.toDualEquiv_apply_apply]

/-- `reducedTraceDualEquiv K A x` coincides with `reducedTraceForm K A x`. -/
theorem reducedTraceDualEquiv_apply (x : A) :
    reducedTraceDualEquiv K A x = reducedTraceForm K A x := by ext y; simp

/-- `Algebra.regularTraceForm K A` equals `deg K A • reducedTraceForm K A`. -/
theorem regularTraceForm_eq_deg_smul_reducedTraceForm :
    _root_.Algebra.regularTraceForm K A = deg K A • reducedTraceForm K A := by
  ext x y
  rw [_root_.Algebra.regularTraceForm_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    reducedTraceForm_apply, trace_lmul_eq_deg_smul_reducedTrace]

/-- The regular trace form on `A` is nondegenerate if and only if `(deg K A : K) ≠ 0`. -/
theorem nondegenerate_regularTraceForm_iff :
    (_root_.Algebra.regularTraceForm K A).Nondegenerate ↔ (deg K A : K) ≠ 0 := by
  rw [regularTraceForm_eq_deg_smul_reducedTraceForm]
  have hsmul : (deg K A • reducedTraceForm K A) = (deg K A : K) • reducedTraceForm K A := by
    ext x y; simp [nsmul_eq_mul]
  rw [hsmul]
  have hnd := nondegenerate_reducedTraceForm K A
  refine ⟨fun h hd0 ↦ ?_, fun hd ↦ ?_⟩
  · rw [hd0, zero_smul] at h; exact one_ne_zero (h.1 (1 : A) fun _ ↦ rfl)
  · refine ⟨fun x hx ↦ hnd.1 x fun y ↦ ?_, fun y hy ↦ hnd.2 y fun x ↦ ?_⟩
    · exact (mul_eq_zero.mp (by simpa using hx y)).resolve_left hd
    · exact (mul_eq_zero.mp (by simpa using hy x)).resolve_left hd

/-- Over `ZMod p`, `M_p(𝔽_p)` has zero `regularTraceForm` and nondegenerate `reducedTraceForm`. -/
theorem regularTraceForm_matrix_zmod_prime_eq_zero (p : ℕ) [Fact p.Prime] :
    _root_.Algebra.regularTraceForm (ZMod p) (Matrix (Fin p) (Fin p) (ZMod p)) = 0 ∧
      (reducedTraceForm (ZMod p) (Matrix (Fin p) (Fin p) (ZMod p))).Nondegenerate := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨?_, nondegenerate_reducedTraceForm (ZMod p) (Matrix (Fin p) (Fin p) (ZMod p))⟩
  ext X Y
  rw [regularTraceForm_eq_deg_smul_reducedTraceForm, deg_matrix, deg_self, mul_one]
  simp [nsmul_eq_mul, CharP.cast_eq_zero]

/-- **Exact commutator kernel of the reduced trace.** `[A, A]_K = ker (reducedTrace K A)`. -/
theorem commutatorSubmodule_eq_ker_reducedTrace :
    TauCeti.commutatorSubmodule K A = LinearMap.ker (reducedTrace K A) := by
  refine le_antisymm
    ((TauCeti.commutatorSubmodule_le_ker_iff _).mpr (reducedTrace_mul_comm K)) ?_
  let E := SeparableClosure K
  obtain ⟨Φ⟩ := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed K E A
  rw [← Submodule.baseChange_le_iff (A := E)]
  refine (Submodule.baseChange_eq_span E _).trans_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, hx : reducedTrace K A x = 0, rfl⟩
  apply le_baseChange_commutatorSubmodule K E A
  have hΦmem : Φ ((1 : E) ⊗ₜ[K] x) ∈
      TauCeti.commutatorSubmodule E (Matrix (Fin (deg K A)) (Fin (deg K A)) E) := by
    rw [Matrix.mem_commutatorSubmodule_iff_trace_eq_zero,
      ← algebraMap_reducedTrace_eq_trace K Φ x, hx, map_zero]
  simpa using TauCeti.map_mem_commutatorSubmodule Φ.symm hΦmem

variable {K A} in
/-- An element of `A` lies in `TauCeti.commutatorSubmodule K A` iff its reduced trace is zero. -/
theorem mem_commutatorSubmodule_iff_reducedTrace_eq_zero {x : A} :
    x ∈ TauCeti.commutatorSubmodule K A ↔ reducedTrace K A x = 0 := by
  rw [commutatorSubmodule_eq_ker_reducedTrace, LinearMap.mem_ker]

/-- `reducedTrace K A : A →ₗ[K] K` is surjective in every characteristic. -/
theorem reducedTrace_surjective : Function.Surjective (reducedTrace K A) := by
  have hne : reducedTrace K A ≠ 0 := fun h0 ↦
    one_ne_zero <| (nondegenerate_reducedTraceForm K A).1 (1 : A) fun y ↦ by
      rw [reducedTraceForm_apply, one_mul, h0, LinearMap.zero_apply]
  obtain ⟨x, hx⟩ : ∃ x : A, reducedTrace K A x ≠ 0 := by
    by_contra! hall; exact hne (LinearMap.ext hall)
  exact fun k ↦ ⟨(k * (reducedTrace K A x)⁻¹) • x, by
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]⟩

/-- The `K`-dimension of `TauCeti.commutatorSubmodule K A` equals `deg K A ^ 2 - 1`. -/
theorem finrank_commutatorSubmodule_eq_deg_sq_sub_one :
    Module.finrank K (TauCeti.commutatorSubmodule K A) = deg K A ^ 2 - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (reducedTrace K A)
  rw [LinearMap.range_eq_top.mpr (reducedTrace_surjective K A), finrank_top, Module.finrank_self,
    ← commutatorSubmodule_eq_ker_reducedTrace, ← deg_sq K A] at h
  omega

/-- **Cyclic quotient isomorphism for central simple algebras.** -/
noncomputable def reducedTraceCyclicQuotientEquiv : TauCeti.cyclicQuotient K A ≃ₗ[K] K :=
  (Submodule.quotEquivOfEq _ _ (commutatorSubmodule_eq_ker_reducedTrace K A)).trans <|
    (reducedTrace K A).quotKerEquivOfSurjective (reducedTrace_surjective K A)

/-- The underlying linear map of `reducedTraceCyclicQuotientEquiv K A` is
`TauCeti.cyclicQuotientLift (reducedTrace K A) (reducedTrace_mul_comm K)`. -/
theorem reducedTraceCyclicQuotientEquiv_def :
    (reducedTraceCyclicQuotientEquiv K A : TauCeti.cyclicQuotient K A →ₗ[K] K) =
      TauCeti.cyclicQuotientLift (reducedTrace K A) (reducedTrace_mul_comm K) :=
  TauCeti.cyclicQuotient_hom_ext fun x ↦ by
    rw [TauCeti.cyclicQuotientLift_mk, TauCeti.cyclicQuotientMk_def]; rfl

/-- Evaluation of `reducedTraceCyclicQuotientEquiv K A` on quotient classes `cyclicQuotientMk`. -/
@[simp, grind =] theorem reducedTraceCyclicQuotientEquiv_mk (x : A) :
    reducedTraceCyclicQuotientEquiv K A (TauCeti.cyclicQuotientMk K A x) =
      reducedTrace K A x := by
  change (reducedTraceCyclicQuotientEquiv K A : TauCeti.cyclicQuotient K A →ₗ[K] K)
      (TauCeti.cyclicQuotientMk K A x) = reducedTrace K A x
  rw [reducedTraceCyclicQuotientEquiv_def, TauCeti.cyclicQuotientLift_mk]

/-- `1 : A` is a sum of commutators in `A` if and only if `(deg K A : K) = 0`. -/
theorem one_mem_commutatorSubmodule_iff_deg_cast_eq_zero :
    (1 : A) ∈ TauCeti.commutatorSubmodule K A ↔ (deg K A : K) = 0 := by
  rw [mem_commutatorSubmodule_iff_reducedTrace_eq_zero, reducedTrace_one]

end DualityAndCommutator

section Functoriality

variable {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A]
  [IsSimpleRing A] [FiniteDimensional K A] [Ring B] [Algebra K B] [Algebra.IsCentral K B]
  [IsSimpleRing B] [FiniteDimensional K B]

/-- Multiplicative equivalence `SL₁(K, A) ≃* SL₁(K, B)` induced by `e : A ≃ₐ[K] B`. -/
noncomputable def reducedNormOneSubgroupCongr (e : A ≃ₐ[K] B) :
    reducedNormOneSubgroup K A ≃* reducedNormOneSubgroup K B where
  toFun u := ⟨Units.map e.toMonoidHom u.1, by
    rw [mem_reducedNormOneSubgroup_iff]
    change reducedNorm K B (e (u.1 : A)) = 1
    rw [reducedNorm_algEquiv K e, mem_reducedNormOneSubgroup_iff.mp u.2]⟩
  invFun u := ⟨Units.map e.symm.toMonoidHom u.1, by
    rw [mem_reducedNormOneSubgroup_iff]
    change reducedNorm K A (e.symm (u.1 : B)) = 1
    rw [reducedNorm_algEquiv K e.symm, mem_reducedNormOneSubgroup_iff.mp u.2]⟩
  left_inv u := by ext; simp
  right_inv u := by ext; simp
  map_mul' u v := by ext; simp

/-- Underlying unit action of `reducedNormOneSubgroupCongr e`. -/
@[simp, grind =] theorem coe_reducedNormOneSubgroupCongr_apply (e : A ≃ₐ[K] B)
    (u : reducedNormOneSubgroup K A) :
    ((reducedNormOneSubgroupCongr e u : reducedNormOneSubgroup K B) : Bˣ) =
      Units.map e.toMonoidHom (u : Aˣ) := (rfl)

/-- The inverse of `reducedNormOneSubgroupCongr e` is `reducedNormOneSubgroupCongr e.symm`. -/
@[simp, grind =] theorem reducedNormOneSubgroupCongr_symm (e : A ≃ₐ[K] B) :
    (reducedNormOneSubgroupCongr e).symm = reducedNormOneSubgroupCongr e.symm := (rfl)

/-- `reducedNormOneSubgroupCongr` sends `AlgEquiv.refl` to `MulEquiv.refl`. -/
@[simp] theorem reducedNormOneSubgroupCongr_refl :
    reducedNormOneSubgroupCongr (AlgEquiv.refl : A ≃ₐ[K] A) = MulEquiv.refl _ := by ext; simp

/-- `reducedNormOneSubgroupCongr` respects composition of `K`-algebra isomorphisms. -/
theorem reducedNormOneSubgroupCongr_trans {C : Type*} [Ring C] [Algebra K C]
    [Algebra.IsCentral K C] [IsSimpleRing C] [FiniteDimensional K C]
    (e₁ : A ≃ₐ[K] B) (e₂ : B ≃ₐ[K] C) :
    reducedNormOneSubgroupCongr (e₁.trans e₂) =
      (reducedNormOneSubgroupCongr e₁).trans (reducedNormOneSubgroupCongr e₂) := by ext; simp

/-- Group isomorphism `SK₁(K, A) ≃* SK₁(K, B)` induced by `e : A ≃ₐ[K] B`. -/
noncomputable def reducedWhiteheadGroupCongr (e : A ≃ₐ[K] B) :
    ReducedWhiteheadGroup K A ≃* ReducedWhiteheadGroup K B :=
  QuotientGroup.congr
    ((commutator Aˣ).comap (reducedNormOneSubgroup K A).subtype)
    ((commutator Bˣ).comap (reducedNormOneSubgroup K B).subtype)
    (reducedNormOneSubgroupCongr e) <| by
      ext u
      simp only [Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype]
      refine ⟨?_, ?_⟩
      · rintro ⟨v, hv, rfl⟩
        change ((reducedNormOneSubgroupCongr e v : reducedNormOneSubgroup K B) : Bˣ) ∈ _
        rw [coe_reducedNormOneSubgroupCongr_apply]
        have h := Subgroup.mem_map_of_mem (Units.map e.toMonoidHom) hv
        rw [map_commutator_eq] at h
        exact Subgroup.commutator_mono le_top le_top h
      · intro hu
        refine ⟨(reducedNormOneSubgroupCongr e).symm u, ?_,
          (reducedNormOneSubgroupCongr e).apply_symm_apply u⟩
        rw [reducedNormOneSubgroupCongr_symm, coe_reducedNormOneSubgroupCongr_apply]
        have h := Subgroup.mem_map_of_mem (Units.map e.symm.toMonoidHom) hu
        rw [map_commutator_eq] at h
        exact Subgroup.commutator_mono le_top le_top h

/-- Action of `reducedWhiteheadGroupCongr e` on classes `reducedWhiteheadMk K A u`. -/
@[simp, grind =] theorem reducedWhiteheadGroupCongr_mk (e : A ≃ₐ[K] B)
    (u : reducedNormOneSubgroup K A) :
    reducedWhiteheadGroupCongr e (reducedWhiteheadMk K A u) =
      reducedWhiteheadMk K B (reducedNormOneSubgroupCongr e u) := by
  rw [reducedWhiteheadMk_def, reducedWhiteheadMk_def]; rfl

/-- The inverse of `reducedWhiteheadGroupCongr e` is `reducedWhiteheadGroupCongr e.symm`. -/
@[simp, grind =] theorem reducedWhiteheadGroupCongr_symm (e : A ≃ₐ[K] B) :
    (reducedWhiteheadGroupCongr e).symm = reducedWhiteheadGroupCongr e.symm := by
  refine MulEquiv.ext fun x ↦ ?_
  obtain ⟨u, rfl⟩ := reducedWhiteheadMk_surjective K B x
  apply (reducedWhiteheadGroupCongr e).injective
  rw [MulEquiv.apply_symm_apply, reducedWhiteheadGroupCongr_mk, reducedWhiteheadGroupCongr_mk,
    ← reducedNormOneSubgroupCongr_symm, MulEquiv.apply_symm_apply]

/-- `reducedWhiteheadGroupCongr` sends `AlgEquiv.refl` to `MulEquiv.refl`. -/
@[simp] theorem reducedWhiteheadGroupCongr_refl :
    reducedWhiteheadGroupCongr (AlgEquiv.refl : A ≃ₐ[K] A) = MulEquiv.refl _ := by
  refine MulEquiv.ext fun x ↦ ?_
  obtain ⟨u, rfl⟩ := reducedWhiteheadMk_surjective K A x; simp

/-- `reducedWhiteheadGroupCongr` respects composition of `K`-algebra isomorphisms. -/
theorem reducedWhiteheadGroupCongr_trans {C : Type*} [Ring C] [Algebra K C]
    [Algebra.IsCentral K C] [IsSimpleRing C] [FiniteDimensional K C]
    (e₁ : A ≃ₐ[K] B) (e₂ : B ≃ₐ[K] C) :
    reducedWhiteheadGroupCongr (e₁.trans e₂) =
      (reducedWhiteheadGroupCongr e₁).trans (reducedWhiteheadGroupCongr e₂) := by
  refine MulEquiv.ext fun x ↦ ?_
  obtain ⟨u, rfl⟩ := reducedWhiteheadMk_surjective K A x
  simp [reducedNormOneSubgroupCongr_trans]

variable (K A) in
/-- Scalar extension `SL₁(K, A) →* SL₁(F, F ⊗[K] A)` along a field extension `F / K`. -/
noncomputable def reducedNormOneSubgroupBaseChange (F : Type*) [Field F] [Algebra K F] :
    reducedNormOneSubgroup K A →* reducedNormOneSubgroup F (F ⊗[K] A) where
  toFun u := ⟨Units.map
      (Algebra.TensorProduct.includeRight : A →ₐ[K] F ⊗[K] A).toMonoidHom u.1, by
    rw [mem_reducedNormOneSubgroup_iff]
    change reducedNorm F (F ⊗[K] A) ((1 : F) ⊗ₜ[K] (u.1 : A)) = 1
    rw [reducedNorm_includeRight, mem_reducedNormOneSubgroup_iff.mp u.2, map_one]⟩
  map_one' := by ext; simp
  map_mul' u v := by ext; simp

/-- Underlying unit action of `reducedNormOneSubgroupBaseChange K A F`. -/
@[simp, grind =] theorem coe_reducedNormOneSubgroupBaseChange_apply (F : Type*) [Field F]
    [Algebra K F] (u : reducedNormOneSubgroup K A) :
    ((reducedNormOneSubgroupBaseChange K A F u : reducedNormOneSubgroup F (F ⊗[K] A)) :
      (F ⊗[K] A)ˣ) =
      Units.map (Algebra.TensorProduct.includeRight : A →ₐ[K] F ⊗[K] A).toMonoidHom (u : Aˣ) :=
  (rfl)

variable (K A) in
/-- Scalar extension `SK₁(K, A) →* SK₁(F, F ⊗[K] A)` along a field extension `F / K`. -/
noncomputable def reducedWhiteheadGroupBaseChange (F : Type*) [Field F] [Algebra K F] :
    ReducedWhiteheadGroup K A →* ReducedWhiteheadGroup F (F ⊗[K] A) :=
  QuotientGroup.map
    ((commutator Aˣ).comap (reducedNormOneSubgroup K A).subtype)
    ((commutator (F ⊗[K] A)ˣ).comap (reducedNormOneSubgroup F (F ⊗[K] A)).subtype)
    (reducedNormOneSubgroupBaseChange K A F) fun u hu ↦ by
      simp only [Subgroup.mem_comap, Subgroup.coe_subtype,
        coe_reducedNormOneSubgroupBaseChange_apply] at hu ⊢
      have h := Subgroup.mem_map_of_mem
        (Units.map (Algebra.TensorProduct.includeRight : A →ₐ[K] F ⊗[K] A).toMonoidHom) hu
      rw [map_commutator_eq] at h
      exact Subgroup.commutator_mono le_top le_top h

/-- Action of `reducedWhiteheadGroupBaseChange K A F` on classes `reducedWhiteheadMk K A u`. -/
@[simp, grind =] theorem reducedWhiteheadGroupBaseChange_mk (F : Type*) [Field F] [Algebra K F]
    (u : reducedNormOneSubgroup K A) :
    reducedWhiteheadGroupBaseChange K A F (reducedWhiteheadMk K A u) =
      reducedWhiteheadMk F (F ⊗[K] A) (reducedNormOneSubgroupBaseChange K A F u) := by
  rw [reducedWhiteheadMk_def, reducedWhiteheadMk_def]; rfl

end Functoriality

section SplitAndObstruction

private def diagMatrixUnit {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (i₀ : ι) {a : K} (ha : a ≠ 0) : (Matrix ι ι K)ˣ where
  val := Matrix.diagonal fun k ↦ if k = i₀ then a else 1
  inv := Matrix.diagonal fun k ↦ if k = i₀ then a⁻¹ else 1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext k; split_ifs
    · exact mul_inv_cancel₀ ha
    · exact one_mul 1
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext k; split_ifs
    · exact inv_mul_cancel₀ ha
    · exact one_mul 1

private lemma one_add_single_mul_apply {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (i j : ι) (c : K) (M : Matrix ι ι K) (r s : ι) :
    ((1 + Matrix.single i j c) * M) r s = M r s + if r = i then c * M j s else 0 := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply, add_right_inj]
  split_ifs with hri
  · subst hri
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hri]

private lemma transvection_toGL_mem_commutator_ge_three {K : Type*} [Field K] {d : ℕ} (hd : 3 ≤ d)
    (i j : Fin d) (hij : i ≠ j) (c : K) :
    Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hij c) ∈
      commutator (Matrix (Fin d) (Fin d) K)ˣ := by
  have hcard : ({i, j} : Finset (Fin d)).card < (Finset.univ : Finset (Fin d)).card := by
    calc ({i, j} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
      _ < 3 := by norm_num
      _ ≤ d := hd
      _ = (Finset.univ : Finset (Fin d)).card := (Fintype.card_fin d).symm
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hki : k ≠ i := hk.1
  have hkj : k ≠ j := hk.2
  have hik : i ≠ k := hki.symm
  have hcomm : ⁅Matrix.SpecialLinearGroup.transvection hik c,
      Matrix.SpecialLinearGroup.transvection hkj (1 : K)⁆ =
      Matrix.SpecialLinearGroup.transvection hij c := by
    rw [commutatorElement_def, Matrix.SpecialLinearGroup.transvection_inv,
      Matrix.SpecialLinearGroup.transvection_inv]
    refine Subtype.ext <| Matrix.ext fun r s ↦ ?_
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
      mul_assoc, one_add_single_mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases hri : r = i <;> by_cases hrk : r = k <;> by_cases hsj : s = j <;> by_cases hsk : s = k
    all_goals simp_all [eq_comm]
  rw [← hcomm, map_commutatorElement]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma transvection_toGL_mem_commutator_of_ne_one {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {a : K} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (i j : ι) (hij : i ≠ j) (c : K) :
    Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hij c) ∈
      commutator (Matrix ι ι K)ˣ := by
  set b := c / (a - 1)
  have hb : b * (a - 1) = c := div_mul_cancel₀ c (sub_ne_zero.mpr ha1)
  have hcomm : ⁅diagMatrixUnit i ha0,
      Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hij b)⁆ =
      Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hij c) := by
    rw [commutatorElement_def, ← map_inv, Matrix.SpecialLinearGroup.transvection_inv]
    refine Units.ext <| Matrix.ext fun r s ↦ ?_
    simp only [Units.val_mul, mul_assoc, diagMatrixUnit, Units.inv_mk,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.diagonal_mul, one_add_single_mul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
    by_cases hri : r = i <;> by_cases hsj : s = j <;> by_cases hsi : s = i
    all_goals try (exfalso; exact hij (hsi.symm.trans hsj))
    all_goals try (simp_all [eq_comm]; done)
    subst hri hsj
    suffices a * (-(a⁻¹ * b) + b) = c by simpa [hij, hsi] using this
    rw [mul_add, mul_neg, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul, ← hb]; ring
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma diag2n_eq_prod_transvections {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) {c : K} (hc : c ≠ 0) :
    Matrix.SpecialLinearGroup.diag2n hij c hc =
      Matrix.SpecialLinearGroup.transvection hij c *
      Matrix.SpecialLinearGroup.transvection hij.symm (-c⁻¹) *
      Matrix.SpecialLinearGroup.transvection hij c *
      Matrix.SpecialLinearGroup.transvection hij (-1) *
      Matrix.SpecialLinearGroup.transvection hij.symm 1 *
      Matrix.SpecialLinearGroup.transvection hij (-1) := by
  refine Subtype.ext <| Matrix.ext fun r s ↦ ?_
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.SpecialLinearGroup.diag2n_coe, mul_assoc, one_add_single_mul_apply,
    Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hri : r = i <;> by_cases hrj : r = j <;> by_cases hsi : s = i <;> by_cases hsj : s = j
  all_goals try (exfalso; exact hij (hri.symm.trans hrj))
  all_goals try (exfalso; exact hij (hsi.symm.trans hsj))
  all_goals simp_all [eq_comm]

/-- On `Matrix (Fin d) (Fin d) K` (`d ≥ 1`), if `d ≠ 2` or `K` contains an element `a ∉ {0, 1}`
(i.e. `|K| > 2`), then `SL₁(K, M_d(K)) = [GL_d(K), GL_d(K)]`. -/
theorem reducedNormOneSubgroup_matrix_eq_commutator (K : Type*) [Field K] (d : ℕ) [NeZero d]
    (h : d ≠ 2 ∨ ∃ a : K, a ≠ 0 ∧ a ≠ 1) :
    reducedNormOneSubgroup K (Matrix (Fin d) (Fin d) K) =
      commutator (Matrix (Fin d) (Fin d) K)ˣ := by
  refine le_antisymm (fun u hu ↦ ?_)
    (commutator_units_le_reducedNormOneSubgroup K (Matrix (Fin d) (Fin d) K))
  rw [mem_reducedNormOneSubgroup_iff, reducedNorm_matrix] at hu
  by_cases hd1 : d = 1
  · subst hd1
    have hu1 : u = 1 := by ext i j; fin_cases i; fin_cases j; simpa [Matrix.det_fin_one] using hu
    rw [hu1]; exact one_mem _
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
    let g : SL(d, K) := ⟨(u : Matrix (Fin d) (Fin d) K), hu⟩
    have hg : Matrix.SpecialLinearGroup.toGL g = u := by ext; rfl
    rw [← hg]
    have htr : ∀ (i j : Fin d) (hij : i ≠ j) (c : K),
        Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hij c) ∈
          commutator (Matrix (Fin d) (Fin d) K)ˣ := by
      rcases h with hd2 | ⟨a, ha0, ha1⟩
      · exact transvection_toGL_mem_commutator_ge_three (by omega)
      · exact transvection_toGL_mem_commutator_of_ne_one ha0 ha1
    refine Matrix.SpecialLinearGroup.diagonal_transvection_induction'
      (fun x ↦ Matrix.SpecialLinearGroup.toGL x ∈ commutator (Matrix (Fin d) (Fin d) K)ˣ) g
      (fun i j hij c hc ↦ ?_) htr
      (fun x y hx hy ↦ by rw [map_mul]; exact mul_mem hx hy)
    rw [diag2n_eq_prod_transvections hij hc]
    simp only [map_mul]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (htr _ _ _ _) (htr _ _ _ _)) (htr _ _ _ _))
      (htr _ _ _ _)) (htr _ _ _ _)) (htr _ _ _ _)

/-- Under `d ≠ 2 ∨ ∃ a : K, a ≠ 0 ∧ a ≠ 1`, `SK₁(K, M_d(K))` is trivial. -/
theorem subsingleton_reducedWhiteheadGroup_matrix (K : Type*) [Field K] (d : ℕ) [NeZero d]
    (h : d ≠ 2 ∨ ∃ a : K, a ≠ 0 ∧ a ≠ 1) :
    Subsingleton (ReducedWhiteheadGroup K (Matrix (Fin d) (Fin d) K)) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨u, rfl⟩ := reducedWhiteheadMk_surjective K (Matrix (Fin d) (Fin d) K) x
  obtain ⟨v, rfl⟩ := reducedWhiteheadMk_surjective K (Matrix (Fin d) (Fin d) K) y
  rw [← div_eq_one, ← _root_.map_div, reducedWhiteheadMk_eq_one_iff,
    ← reducedNormOneSubgroup_matrix_eq_commutator K d h]
  exact (u / v).2

/-- **Split vanishing of `SK₁`.** If `A` splits over `K` (`IsSplittingField K A K`) and either
`deg K A ≠ 2` or `K` has more than `2` elements, then `SL₁(K, A) = [Aˣ, Aˣ]`. -/
theorem reducedNormOneSubgroup_eq_commutator_of_isSplittingField (K A : Type*) [Field K] [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (hsplit : IsSplittingField K A K) (h : deg K A ≠ 2 ∨ ∃ a : K, a ≠ 0 ∧ a ≠ 1) :
    reducedNormOneSubgroup K A = commutator Aˣ := by
  refine le_antisymm (fun u hu ↦ ?_) (commutator_units_le_reducedNormOneSubgroup K A)
  obtain ⟨n, ⟨e⟩⟩ := (isSplittingField_self_iff K A).mp hsplit
  have hn : deg K A = n := by
    have hdeg := deg_eq_mul_deg_of_algEquiv_matrix e; rwa [deg_self, mul_one] at hdeg
  subst hn
  have : NeZero (deg K A) := ⟨deg_ne_zero K A⟩
  let uM := reducedNormOneSubgroupCongr e ⟨u, hu⟩
  have himg : (uM : (Matrix (Fin (deg K A)) (Fin (deg K A)) K)ˣ) ∈
      commutator (Matrix (Fin (deg K A)) (Fin (deg K A)) K)ˣ := by
    rw [← reducedNormOneSubgroup_matrix_eq_commutator K (deg K A) h]; exact uM.2
  have hback := Subgroup.mem_map_of_mem (Units.map e.symm.toMonoidHom) himg
  rw [map_commutator_eq] at hback
  have hcomm : Units.map e.symm.toMonoidHom (Units.map e.toMonoidHom u) ∈ commutator Aˣ :=
    Subgroup.commutator_mono le_top le_top hback
  have heq : Units.map e.symm.toMonoidHom (Units.map e.toMonoidHom u) = u := by ext; simp
  rwa [heq] at hcomm

/-- **Split vanishing of `ReducedWhiteheadGroup`.** Under `IsSplittingField K A K` and
`deg K A ≠ 2 ∨ ∃ a : K, a ≠ 0 ∧ a ≠ 1`, `ReducedWhiteheadGroup K A` is trivial. -/
theorem subsingleton_reducedWhiteheadGroup_of_isSplittingField (K A : Type*) [Field K] [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (hsplit : IsSplittingField K A K) (h : deg K A ≠ 2 ∨ ∃ a : K, a ≠ 0 ∧ a ≠ 1) :
    Subsingleton (ReducedWhiteheadGroup K A) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨u, rfl⟩ := reducedWhiteheadMk_surjective K A x
  obtain ⟨v, rfl⟩ := reducedWhiteheadMk_surjective K A y
  rw [← div_eq_one, ← _root_.map_div, reducedWhiteheadMk_eq_one_iff,
    ← reducedNormOneSubgroup_eq_commutator_of_isSplittingField K A hsplit h]
  exact (u / v).2

private def gl2F2ToPerm : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ →* Equiv.Perm (Fin 2 → ZMod 2) where
  toFun u :=
    { toFun := u.val.mulVec
      invFun := u.inv.mulVec
      left_inv := fun v ↦ by rw [Matrix.mulVec_mulVec, u.inv_val, Matrix.one_mulVec]
      right_inv := fun v ↦ by rw [Matrix.mulVec_mulVec, u.val_inv, Matrix.one_mulVec] }
  map_one' := by ext v i; simp
  map_mul' u w := by ext v i; simp [Matrix.mulVec_mulVec]

private def gl2F2Sign : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ →* ℤˣ :=
  Equiv.Perm.sign.comp gl2F2ToPerm

private def e01UnitF2 : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ where
  val := 1 + Matrix.single 0 1 1
  inv := 1 + Matrix.single 0 1 1
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> decide

private def e10UnitF2 : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ where
  val := 1 + Matrix.single 1 0 1
  inv := 1 + Matrix.single 1 0 1
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem gl2F2Sign_e01UnitF2 : gl2F2Sign e01UnitF2 = -1 := by
  have hswap : gl2F2ToPerm e01UnitF2 = Equiv.swap ![0, 1] ![1, 1] := by
    refine Equiv.ext ?_
    change ∀ v : Fin 2 → ZMod 2, e01UnitF2.val.mulVec v = Equiv.swap ![0, 1] ![1, 1] v
    decide
  rw [gl2F2Sign, MonoidHom.comp_apply, hswap, Equiv.Perm.sign_swap (by decide)]

private theorem det_one_cases_f2 :
    ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M.det = 1 →
      (M = 1 ∨ M = (⁅e01UnitF2, e10UnitF2⁆ : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ).val ∨
        M = (⁅e10UnitF2, e01UnitF2⁆ : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ).val ∨
        M = e01UnitF2.val ∨ M = (e01UnitF2 * ⁅e01UnitF2, e10UnitF2⁆).val ∨
        M = (e01UnitF2 * ⁅e10UnitF2, e01UnitF2⁆).val) := by
  decide

private theorem ker_gl2F2Sign_eq_commutator :
    gl2F2Sign.ker = commutator (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ := by
  refine le_antisymm (fun u hu ↦ ?_) (Group.Abelianization.commutator_le_ker gl2F2Sign)
  rw [MonoidHom.mem_ker] at hu
  have hdet : u.val.det = 1 := by
    have hd : IsUnit u.val.det := (Matrix.isUnit_iff_isUnit_det u.val).mp u.isUnit
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) u.val.det with h0 | h1
    · exfalso; rw [h0] at hd; exact not_isUnit_zero hd
    · exact h1
  have hc1 : ⁅e01UnitF2, e10UnitF2⁆ ∈ commutator (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hc2 : ⁅e10UnitF2, e01UnitF2⁆ ∈ commutator (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rcases det_one_cases_f2 u.val hdet with h | h | h | h | h | h
  · rw [show u = 1 from Units.ext h]; exact one_mem _
  · rw [show u = ⁅e01UnitF2, e10UnitF2⁆ from Units.ext h]; exact hc1
  · rw [show u = ⁅e10UnitF2, e01UnitF2⁆ from Units.ext h]; exact hc2
  · exfalso; rw [show u = e01UnitF2 from Units.ext h, gl2F2Sign_e01UnitF2] at hu
    exact absurd hu (by decide)
  · exfalso
    rw [show u = e01UnitF2 * ⁅e01UnitF2, e10UnitF2⁆ from Units.ext h, map_mul, gl2F2Sign_e01UnitF2,
      MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker gl2F2Sign hc1), mul_one] at hu
    exact absurd hu (by decide)
  · exfalso
    rw [show u = e01UnitF2 * ⁅e10UnitF2, e01UnitF2⁆ from Units.ext h, map_mul, gl2F2Sign_e01UnitF2,
      MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker gl2F2Sign hc2), mul_one] at hu
    exact absurd hu (by decide)

/-- **Small-field `(2, 2)` obstruction isomorphism:** `SK₁(𝔽₂, M₂(𝔽₂)) ≃* ℤˣ`. -/
noncomputable def reducedWhiteheadGroupMatrixF2Equiv :
    ReducedWhiteheadGroup (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) ≃* ℤˣ := by
  let f : reducedNormOneSubgroup (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) →* ℤˣ :=
    gl2F2Sign.comp (reducedNormOneSubgroup (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))).subtype
  have hker : f.ker =
      (commutator (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ).comap
        (reducedNormOneSubgroup (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))).subtype := by
    rw [← ker_gl2F2Sign_eq_commutator]; rfl
  have hsurj : Function.Surjective f := fun ε ↦ by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨1, map_one f⟩
    · refine ⟨⟨e01UnitF2, ?_⟩, gl2F2Sign_e01UnitF2⟩
      rw [mem_reducedNormOneSubgroup_iff, reducedNorm_matrix]; decide
  exact (QuotientGroup.congr _ _ (MulEquiv.refl _) (by simpa using hker.symm)).trans <|
    QuotientGroup.quotientKerEquivOfSurjective f hsurj

/-- `SK₁(𝔽₂, M₂(𝔽₂))` is nontrivial (`(deg, |K|) = (2, 2)` obstruction). -/
theorem nontrivial_reducedWhiteheadGroup_matrix_fin_two_zmod_two :
    Nontrivial (ReducedWhiteheadGroup (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))) :=
  ⟨⟨reducedWhiteheadGroupMatrixF2Equiv.symm 1, reducedWhiteheadGroupMatrixF2Equiv.symm (-1),
    fun h ↦ absurd (reducedWhiteheadGroupMatrixF2Equiv.symm.injective h) (by decide)⟩⟩

/-- `SK₁(𝔽₂, M₂(𝔽₂))` has cardinality `2`. -/
theorem card_reducedWhiteheadGroup_matrix_fin_two_zmod_two :
    Nat.card (ReducedWhiteheadGroup (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))) = 2 := by
  rw [Nat.card_congr reducedWhiteheadGroupMatrixF2Equiv.toEquiv, Nat.card_eq_fintype_card]; decide

end SplitAndObstruction

section Hilbert90Quaternions

/-- **Skolem–Noether for simple subalgebras of a central simple algebra.** Any two `K`-algebra
homomorphisms `f, g : B →ₐ[K] A` from a simple `K`-algebra `B` (not assumed central) into a
finite-dimensional central simple `K`-algebra `A` are conjugate by a unit of `A`. -/
theorem skolemNoether_of_isCentral_target (K : Type*) [Field K]
    {B A : Type*} [Ring B] [Algebra K B] [IsSimpleRing B]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (f g : B →ₐ[K] A) :
    ∃ u : Aˣ, ∀ x : B, g x = (u : A) * f x * (↑u⁻¹ : A) := by
  have hf : Function.Injective f := f.toRingHom.injective
  have : FiniteDimensional K B := FiniteDimensional.of_injective f.toLinearMap hf
  have : FiniteDimensional K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  have : IsSimpleRing (B ⊗[K] Aᵐᵒᵖ) := IsSimpleRing.tensorProduct_of_isCentral_right K B Aᵐᵒᵖ
  have hrank : Module.finrank K (TauCeti.Bimodule f) = Module.finrank K (TauCeti.Bimodule g) :=
    ((TauCeti.Bimodule.of f).symm.trans (TauCeti.Bimodule.of g)).finrank_eq
  obtain ⟨φ⟩ := IsSimpleRing.nonempty_linearEquiv_of_finrank_eq (R := B ⊗[K] Aᵐᵒᵖ) K hrank
  set ψ : TauCeti.Bimodule f →ₗ[B ⊗[K] Aᵐᵒᵖ] TauCeti.Bimodule g := φ.toLinearMap with hψ
  have hψsurj : Function.Surjective ψ := by rw [hψ]; simpa using φ.surjective
  obtain ⟨v, huv⟩ := TauCeti.Bimodule.exists_symm_apply_one_mul_eq_one ψ (hψsurj _)
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  set u : A := (TauCeti.Bimodule.of g).symm (ψ (TauCeti.Bimodule.of f 1))
  have hUval : ((Units.mkOfMulEqOne u v huv : Aˣ) : A) = u := Units.val_mkOfMulEqOne huv
  have hUinv : (↑(Units.mkOfMulEqOne u v huv)⁻¹ : A) = v :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hUval]; exact huv)
  have hb : ∀ b : B, u * f b = g b * u :=
    TauCeti.Bimodule.symm_apply_one_mul_eq_mul_symm_apply_one ψ
  refine ⟨Units.mkOfMulEqOne u v huv, fun x ↦ ?_⟩
  rw [hUval, hUinv, hb x, mul_assoc, huv, mul_one]

/-- **Hilbert-90 commutator theorem on separable quadratic subfields.** In a central division
`K`-algebra `D` of degree `2`, every norm-one unit lying in a separable quadratic subfield
`ι : L →ₐ[K] D` is a single multiplicative commutator `⁅v, w⁆` in `Dˣ`. -/
theorem exists_commutator_eq_of_normOne_quadratic (K : Type*) [Field K]
    {D L : Type*} [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (hdeg : deg K D = 2) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (hL : Module.finrank K L = 2) (ι : L →ₐ[K] D) {u : Lˣ}
    (hu : reducedNorm K D (ι u) = 1) :
    ∃ v w : Dˣ, Units.map ι.toMonoidHom u = ⁅v, w⁆ := by
  have : _root_.Algebra.IsQuadraticExtension K L := ⟨hL⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  have hnorm : _root_.Algebra.norm K (u : L) = 1 := by
    rw [← reducedNorm_algHom_maximalSubfield K ι (hL.trans hdeg.symm) u, hu]
  obtain ⟨y, hy⟩ := (TauCeti.exists_smul_div_eq_iff_norm_eq_one hg).mpr hnorm
  obtain ⟨w, hw⟩ := skolemNoether_of_isCentral_target K ι (ι.comp g.toAlgHom)
  let v : Dˣ := Units.map ι.toMonoidHom y
  refine ⟨w, v, Units.ext ?_⟩
  have hgy : ι ((g • y : Lˣ) : L) = (w : D) * (v : D) * (↑w⁻¹ : D) := hw y
  have hy_val : ((g • y : Lˣ) : L) * (↑y⁻¹ : L) = (u : L) := by
    simpa [div_eq_mul_inv] using congrArg Units.val hy
  change ι (u : L) = (w : D) * (v : D) * (↑w⁻¹ : D) * (↑v⁻¹ : D)
  rw [← hy_val, map_mul, hgy]
  have hvinv : ι (↑y⁻¹ : L) = (↑v⁻¹ : D) := by
    change (Units.map ι.toMonoidHom y⁻¹ : D) = (↑(Units.map ι.toMonoidHom y)⁻¹ : D); rw [map_inv]
  rw [hvinv]

/-- When `(2 : K) ≠ 0` and `D` is a central division `K`-algebra of degree `2`, every norm-one unit
`u ∈ SL₁(K, D)` is a single multiplicative commutator `⁅v, w⁆` in `Dˣ`. -/
theorem exists_commutator_eq_of_normOne_deg_eq_two (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    {D : Type*} [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (hdeg : deg K D = 2) {u : Dˣ} (hu : reducedNorm K D (u : D) = 1) :
    ∃ v w : Dˣ, u = ⁅v, w⁆ := by
  have hint : IsIntegral K (u : D) := _root_.Algebra.IsIntegral.isIntegral (u : D)
  have hsep : IsSeparable K (u : D) := by
    have hirr : Irreducible (minpoly K (u : D)) := minpoly.irreducible hint
    rw [IsSeparable, Polynomial.separable_iff_derivative_ne_zero hirr]
    intro hderiv
    have hle : (minpoly K (u : D)).natDegree ≤ 2 := by
      have hdvd := minpoly_dvd_reducedCharpoly K (u : D)
      exact (Polynomial.natDegree_le_of_dvd hdvd (monic_reducedCharpoly K (u : D)).ne_zero).trans
        (by rw [natDegree_reducedCharpoly, hdeg])
    have hpos : 0 < (minpoly K (u : D)).natDegree := minpoly.natDegree_pos hint
    have hc2 := congrArg (fun p : K[X] ↦ p.coeff ((minpoly K (u : D)).natDegree - 1)) hderiv
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hpos,
      Polynomial.coeff_natDegree, (minpoly.monic hint).leadingCoeff, one_mul] at hc2
    have hd : (minpoly K (u : D)).natDegree = 1 ∨ (minpoly K (u : D)).natDegree = 2 := by omega
    rcases hd with hd1 | hd2
    · rw [hd1] at hc2; simp at hc2
    · rw [hd2] at hc2; exact h2 (by simpa [one_add_one_eq_two] using hc2)
  let S : Subalgebra K D := _root_.Algebra.adjoin K {(u : D)}
  have hcommS : IsMulCommutative S :=
    _root_.Algebra.isMulCommutative_adjoin K (Set.pairwise_singleton (u : D) Commute)
  have hsepS : _root_.Algebra.IsSeparable K S :=
    (Set.pairwise_singleton (u : D) Commute).isSeparable_adjoin_iff.mpr
      fun x hx ↦ by rwa [Set.mem_singleton_iff.mp hx]
  obtain ⟨L, ⟨hLLe, hLcomm, hLsep⟩, hLmax⟩ :=
    TauCeti.exists_forall_finrank_le K D
      (fun M : Subalgebra K D ↦ S ≤ M ∧ IsMulCommutative M ∧ _root_.Algebra.IsSeparable K M)
      ⟨S, le_rfl, hcommS, hsepS⟩
  have hfieldL : IsField L := IsField.of_isDomain_of_finite K L
  let _ : Field L := hfieldL.toField
  have hcentL : Subalgebra.centralizer K (L : Set D) = L :=
    L.centralizer_eq_self_of_isSeparable_forall_finrank_le fun M hML hMc hMs ↦
      hLmax M ⟨hLLe.trans hML, hMc, hMs⟩
  have hL2 : Module.finrank K L = 2 := by
    have hdim := TauCeti.finrank_mul_finrank_centralizer_of_isField L hfieldL
    rw [hcentL] at hdim
    have hsq : Module.finrank K L ^ 2 = 2 ^ 2 := by rw [sq, hdim, ← deg_sq K D, hdeg]
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
  have : _root_.Algebra.IsQuadraticExtension K L := ⟨hL2⟩
  have : IsGalois K L := _root_.Algebra.IsQuadraticExtension.isGalois K L
  have huL : (u : D) ∈ L := hLLe (_root_.Algebra.subset_adjoin (Set.mem_singleton _))
  have huinvL : (↑u⁻¹ : D) ∈ L := by
    let uL0 : L := ⟨(u : D), huL⟩
    have huL0_ne : uL0 ≠ 0 := fun h0 ↦ u.ne_zero (congrArg Subtype.val h0)
    have hmul1 : ((uL0⁻¹ : L) : D) * (u : D) = 1 := congrArg Subtype.val (inv_mul_cancel₀ huL0_ne)
    have heq : (↑u⁻¹ : D) = ((uL0⁻¹ : L) : D) := by
      calc (↑u⁻¹ : D) = 1 * (↑u⁻¹ : D) := (one_mul _).symm
        _ = (((uL0⁻¹ : L) : D) * (u : D)) * (↑u⁻¹ : D) := by rw [hmul1]
        _ = ((uL0⁻¹ : L) : D) := by rw [mul_assoc, u.mul_inv, mul_one]
    rw [heq]; exact (uL0⁻¹ : L).2
  let uL : Lˣ := ⟨⟨(u : D), huL⟩, ⟨(↑u⁻¹ : D), huinvL⟩,
    Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
  have hmap : Units.map L.val.toMonoidHom uL = u := by ext; rfl
  obtain ⟨v, w, hvw⟩ := exists_commutator_eq_of_normOne_quadratic K hdeg hL2 L.val (u := uL) hu
  exact ⟨v, w, hmap ▸ hvw⟩

/-- **Wang's theorem in degree `2` (`char K ≠ 2`):** `SL₁(K, D) = [Dˣ, Dˣ]`. -/
theorem reducedNormOneSubgroup_eq_commutator_of_deg_eq_two (K D : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (hdeg : deg K D = 2) :
    reducedNormOneSubgroup K D = commutator Dˣ := by
  refine le_antisymm (fun u hu ↦ ?_) (commutator_units_le_reducedNormOneSubgroup K D)
  obtain ⟨v, w, rfl⟩ := exists_commutator_eq_of_normOne_deg_eq_two K h2 hdeg
    (mem_reducedNormOneSubgroup_iff.mp hu)
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top v) (Subgroup.mem_top w)

/-- When `(2 : K) ≠ 0`, `SK₁(K, D)` vanishes on any central division `K`-algebra of degree `2`. -/
theorem subsingleton_reducedWhiteheadGroup_of_deg_eq_two (K D : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (hdeg : deg K D = 2) :
    Subsingleton (ReducedWhiteheadGroup K D) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨u, rfl⟩ := reducedWhiteheadMk_surjective K D x
  obtain ⟨v, rfl⟩ := reducedWhiteheadMk_surjective K D y
  rw [← div_eq_one, ← _root_.map_div, reducedWhiteheadMk_eq_one_iff,
    ← reducedNormOneSubgroup_eq_commutator_of_deg_eq_two K D h2 hdeg]
  exact (u / v).2

end Hilbert90Quaternions

section Witnesses

/-- Active `[Nontrivial]` witness on Hamilton's real quaternions `ℍ[ℝ]`. -/
theorem exists_nontrivial_reducedTrace_and_sk1_quaternion_real :
    (∃ u : ℍ[ℝ]ˣ, u ≠ 1 ∧ u ∈ reducedNormOneSubgroup ℝ ℍ[ℝ] ∧ u ∈ commutator ℍ[ℝ]ˣ) ∧
    (∃ u : ℍ[ℝ]ˣ, u ∉ reducedNormOneSubgroup ℝ ℍ[ℝ]) ∧
    Subsingleton (ReducedWhiteheadGroup ℝ ℍ[ℝ]) ∧
    (∃ x : ℍ[ℝ], x ≠ 0 ∧ x ∈ TauCeti.commutatorSubmodule ℝ ℍ[ℝ]) ∧
    (1 : ℍ[ℝ]) ∉ TauCeti.commutatorSubmodule ℝ ℍ[ℝ] := by
  have hdeg : deg ℝ ℍ[ℝ] = 2 :=
    deg_eq_of_finrank_eq_sq (by rw [_root_.QuaternionAlgebra.finrank_eq_four]; norm_num)
  let qi : ℍ[ℝ]ˣ := ⟨⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩, by ext <;> norm_num, by ext <;> norm_num⟩
  have hqi_norm : qi ∈ reducedNormOneSubgroup ℝ ℍ[ℝ] := by
    rw [mem_reducedNormOneSubgroup_iff, reducedNorm_quaternionAlgebra]
    norm_num [QuaternionAlgebra.normForm_apply_coordinates]
  let q1i : ℍ[ℝ]ˣ :=
    ⟨⟨1, 1, 0, 0⟩, ⟨1 / 2, -(1 / 2), 0, 0⟩, by ext <;> norm_num, by ext <;> norm_num⟩
  refine ⟨⟨qi, ?_, hqi_norm, ?_⟩, ⟨q1i, ?_⟩,
    subsingleton_reducedWhiteheadGroup_of_deg_eq_two ℝ ℍ[ℝ] two_ne_zero hdeg,
    ⟨⟨0, 1, 0, 0⟩, ?_, ?_⟩, ?_⟩
  · intro h; have h1 := congrArg (fun x : ℍ[ℝ]ˣ ↦ x.val.imI) h; norm_num [qi] at h1
  · rw [← reducedNormOneSubgroup_eq_commutator_of_deg_eq_two ℝ ℍ[ℝ] two_ne_zero hdeg]
    exact hqi_norm
  · rw [mem_reducedNormOneSubgroup_iff, reducedNorm_quaternionAlgebra]
    norm_num [q1i, QuaternionAlgebra.normForm_apply_coordinates]
  · intro h; have h1 := congrArg QuaternionAlgebra.imI h; norm_num at h1
  · rw [mem_commutatorSubmodule_iff_reducedTrace_eq_zero, reducedTrace_quaternionAlgebra]; norm_num
  · rw [one_mem_commutatorSubmodule_iff_deg_cast_eq_zero, hdeg]; norm_num

end Witnesses

end PaperLib.Algebra
