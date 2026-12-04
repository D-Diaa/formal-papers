module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.WeylGlueing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.Lie.HighestWeight.Casimir
public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Isomorphism
public import TauCeti.Algebra.Lie.HighestWeight.Weight.Verma

import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation

/-!
# General Deformed Verma Modules Over Commutative Algebras

For a finite-dimensional semisimple Lie algebra `L` with non-degenerate Killing form over a field
`K` of characteristic zero, a splitting Cartan subalgebra `H`, and a base `b` of
`RS := LieAlgebra.IsKilling.rootSystem H`, this module develops the general theory of deformed
Verma modules `LieModule.DeformedVerma b A μ` over any commutative `K`-algebra `A` with a
`K`-linear weight `μ : H →ₗ[K] A`:

- Universal property (`existsUnique_deformedVermaHom`).
- PBW freeness `A ⊗[K] U(n⁻) ≃ₗ[A] DeformedVerma b A μ` (`deformedVermaEquiv`) and PBW `A`-basis
  (`deformedVermaBasis`).
- Weight-space decomposition (`lie_deformedVermaBasis`, `repr_deformedVermaBasis_eq_zero_of_ne`,
  `eq_smul_deformedVermaGenerator_of_weight`).
- Endomorphism algebra `Module.End (A ⊗[K] U(L)) (DeformedVerma b A μ) ≃ₐ[A] A`
  (`deformedVermaEndEquiv`).
- Deformed Harish-Chandra central character action (`deformedCentralCharacter`,
  `center_smul_deformedVerma`).
- Base change (`deformedVermaBaseChange`) and specialization to `TauCeti.VermaModule`
  (`deformedVermaEquivVermaModule`).
- Casimir difference identity (`hcProjection_casimir_sub_translation`,
  `deformedCentralCharacter_casimir_sub`) and singular vectors in nonzero submodules over fields
  (`exists_singular_vector_of_ne_bot`, `casimir_eq_zero_of_singular_vector`).
-/

public section

open LieAlgebra Module TauCeti TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace LieModule

universe u v

/-- The Casimir element bundled in the center `Z(U(L))`. -/
noncomputable def casimirCenter (K : Type) (L : Type v) [Field K]
    [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] :
    Subalgebra.center K (_root_.UniversalEnvelopingAlgebra K L) :=
  ⟨casimirElement K L, casimirElement_mem_center K L⟩

/-! ### 1. General Deformed Verma Modules Over a Commutative `K`-Algebra `A` -/

section GeneralDeformedVerma

variable {K : Type} {L : Type v} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

local notation "U" => _root_.UniversalEnvelopingAlgebra K L

variable (b : (IsKilling.rootSystem H).Base)
  (A : Type u) [CommRing A] [Algebra K A] (μ : H →ₗ[K] A)

/-- The generating relations of the deformed Verma ideal in `A ⊗[K] U(L)` for weight `μ`. -/
noncomputable def deformedVermaRelations : Set (A ⊗[K] U) :=
  Set.range (fun x : H ↦ (1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K (x : L) : U) -
      (μ x) ⊗ₜ[K] (1 : U)) ∪
    (fun x : L ↦ (1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x : U)) ''
      (positiveNilradical H b : Set L)

/-- The left ideal of `A ⊗[K] U(L)` defining the deformed Verma module of weight `μ`. -/
noncomputable def deformedVermaIdeal : Submodule (A ⊗[K] U) (A ⊗[K] U) :=
  Submodule.span (A ⊗[K] U) (deformedVermaRelations b A μ)

/-- **The deformed Verma module** `M_A(μ) := (A ⊗[K] U(L)) ⧸ deformedVermaIdeal b A μ`. -/
def DeformedVerma : Type max u v :=
  (A ⊗[K] U) ⧸ deformedVermaIdeal b A μ

noncomputable instance : AddCommGroup (DeformedVerma b A μ) :=
  inferInstanceAs (AddCommGroup ((A ⊗[K] U) ⧸ deformedVermaIdeal b A μ))

noncomputable instance : Module (A ⊗[K] U) (DeformedVerma b A μ) :=
  inferInstanceAs (Module (A ⊗[K] U) ((A ⊗[K] U) ⧸ deformedVermaIdeal b A μ))

noncomputable instance : Module A (DeformedVerma b A μ) :=
  inferInstanceAs (Module A ((A ⊗[K] U) ⧸ deformedVermaIdeal b A μ))

noncomputable instance : Module K (DeformedVerma b A μ) :=
  inferInstanceAs (Module K ((A ⊗[K] U) ⧸ deformedVermaIdeal b A μ))

instance : IsScalarTower A (A ⊗[K] U) (DeformedVerma b A μ) :=
  inferInstanceAs (IsScalarTower A (A ⊗[K] U) ((A ⊗[K] U) ⧸ deformedVermaIdeal b A μ))

instance : IsScalarTower K A (DeformedVerma b A μ) :=
  inferInstanceAs (IsScalarTower K A ((A ⊗[K] U) ⧸ deformedVermaIdeal b A μ))

instance : IsScalarTower K (A ⊗[K] U) (DeformedVerma b A μ) :=
  inferInstanceAs (IsScalarTower K (A ⊗[K] U) ((A ⊗[K] U) ⧸ deformedVermaIdeal b A μ))

instance : SMulCommClass A (A ⊗[K] U) (DeformedVerma b A μ) where
  smul_comm a r m := by
    rw [← algebraMap_smul (A ⊗[K] U) a m, ← algebraMap_smul (A ⊗[K] U) a (r • m),
      smul_smul, smul_smul, Algebra.commutes]

instance : SMulCommClass (A ⊗[K] U) A (DeformedVerma b A μ) :=
  SMulCommClass.symm _ _ _

/-- The `L`-action on `DeformedVerma b A μ` via `x ↦ (1 ⊗ₜ ι x) • m`. -/
noncomputable instance : LieRingModule L (DeformedVerma b A μ) where
  bracket x m := ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x : U)) • m
  add_lie x y m := by simp [map_add, TensorProduct.tmul_add, add_smul]
  lie_add x m n := smul_add _ m n
  leibniz_lie x y m := by
    change ((1 : A) ⊗ₜ[K] _root_.UniversalEnvelopingAlgebra.ι K x) •
        (((1 : A) ⊗ₜ[K] _root_.UniversalEnvelopingAlgebra.ι K y) • m) =
      ((1 : A) ⊗ₜ[K] _root_.UniversalEnvelopingAlgebra.ι K ⁅x, y⁆) • m +
      ((1 : A) ⊗ₜ[K] _root_.UniversalEnvelopingAlgebra.ι K y) •
        (((1 : A) ⊗ₜ[K] _root_.UniversalEnvelopingAlgebra.ι K x) • m)
    have hlie : (_root_.UniversalEnvelopingAlgebra.ι K ⁅x, y⁆ : U) =
        _root_.UniversalEnvelopingAlgebra.ι K x * _root_.UniversalEnvelopingAlgebra.ι K y -
          _root_.UniversalEnvelopingAlgebra.ι K y * _root_.UniversalEnvelopingAlgebra.ι K x := by
      simp [LieHom.map_lie, Ring.lie_def]
    rw [hlie, TensorProduct.tmul_sub, sub_smul]
    have hmul (u₁ u₂ : U) : ((1 : A) ⊗ₜ[K] (u₁ * u₂)) • m =
        ((1 : A) ⊗ₜ[K] u₁) • (((1 : A) ⊗ₜ[K] u₂) • m) := by
      rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hmul, hmul]; abel

noncomputable instance : LieModule K L (DeformedVerma b A μ) where
  smul_lie c x m := by
    change ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K (c • x) : U)) • m =
      c • (((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x : U)) • m)
    rw [map_smul, TensorProduct.tmul_smul, smul_assoc]
  lie_smul c x m := by
    change ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x : U)) • (c • m) =
      c • (((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x : U)) • m)
    rw [← algebraMap_smul A c m, ← algebraMap_smul A c (_ • m), smul_comm]

theorem deformedVerma_lie_def (x : L) (m : DeformedVerma b A μ) :
    ⁅x, m⁆ = ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x : U)) • m := by rfl

theorem deformedVerma_lie_smul (a : A) (x : L) (m : DeformedVerma b A μ) :
    ⁅x, a • m⁆ = a • ⁅x, m⁆ := by
  rw [deformedVerma_lie_def, deformedVerma_lie_def, smul_comm]

theorem deformedVerma_tmul_smul (a : A) (u : U) (m : DeformedVerma b A μ) :
    (a ⊗ₜ[K] u) • m = a • (((1 : A) ⊗ₜ[K] u) • m) := by
  rw [← algebraMap_smul (A ⊗[K] U) a, smul_smul, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul]

/-- The canonical projection `A ⊗[K] U(L) → DeformedVerma b A μ`. -/
noncomputable def deformedVermaMk : (A ⊗[K] U) →ₗ[A ⊗[K] U] DeformedVerma b A μ :=
  Submodule.mkQ (deformedVermaIdeal b A μ)

theorem deformedVermaMk_surjective : Function.Surjective (deformedVermaMk b A μ) :=
  Submodule.mkQ_surjective _

theorem deformedVermaMk_eq_iff {r s : A ⊗[K] U} :
    deformedVermaMk b A μ r = deformedVermaMk b A μ s ↔ r - s ∈ deformedVermaIdeal b A μ :=
  Submodule.Quotient.eq _

@[simp]
theorem deformedVermaMk_eq_zero_iff {r : A ⊗[K] U} :
    deformedVermaMk b A μ r = 0 ↔ r ∈ deformedVermaIdeal b A μ :=
  Submodule.Quotient.mk_eq_zero _

@[simp]
theorem smul_deformedVermaMk (r s : A ⊗[K] U) :
    r • deformedVermaMk b A μ s = deformedVermaMk b A μ (r * s) :=
  (Submodule.Quotient.mk_smul _ r s).symm

/-- The canonical generator `v_μ` of `DeformedVerma b A μ`. -/
noncomputable def deformedVermaGenerator : DeformedVerma b A μ := deformedVermaMk b A μ 1

@[simp]
theorem smul_deformedVermaGenerator (r : A ⊗[K] U) :
    r • deformedVermaGenerator b A μ = deformedVermaMk b A μ r := by
  rw [deformedVermaGenerator, smul_deformedVermaMk, mul_one]

@[simp]
theorem smul_deformedVermaGenerator_eq_mk (a : A) :
    a • deformedVermaGenerator b A μ = deformedVermaMk b A μ (a ⊗ₜ[K] (1 : U)) := by
  rw [← algebraMap_smul (A ⊗[K] U) a, smul_deformedVermaGenerator,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

@[simp]
theorem lie_deformedVermaGenerator_eq_smul (x : H) :
    ⁅(x : L), deformedVermaGenerator b A μ⁆ = μ x • deformedVermaGenerator b A μ := by
  rw [deformedVerma_lie_def, smul_deformedVermaGenerator, smul_deformedVermaGenerator_eq_mk,
    deformedVermaMk_eq_iff]
  exact Submodule.subset_span (Or.inl ⟨x, rfl⟩)

theorem lie_deformedVermaGenerator_eq_zero_of_mem_positiveNilradical {x : L}
    (hx : x ∈ positiveNilradical H b) : ⁅x, deformedVermaGenerator b A μ⁆ = 0 := by
  rw [deformedVerma_lie_def, smul_deformedVermaGenerator, deformedVermaMk_eq_zero_iff]
  exact Submodule.subset_span (Or.inr ⟨x, hx, rfl⟩)

theorem span_deformedVermaGenerator_eq_top :
    Submodule.span (A ⊗[K] U) {deformedVermaGenerator b A μ} = ⊤ := by
  refine top_le_iff.mp fun m _ ↦ ?_
  obtain ⟨r, rfl⟩ := deformedVermaMk_surjective b A μ m
  rw [← smul_deformedVermaGenerator]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **Universal property of `DeformedVerma b A μ`**. -/
theorem existsUnique_deformedVermaHom {N : Type*} [AddCommGroup N] [Module (A ⊗[K] U) N]
    (v : N)
    (hcartan : ∀ x : H,
      ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K (x : L) : U)) • v =
        ((μ x) ⊗ₜ[K] (1 : U)) • v)
    (hpos : ∀ x ∈ positiveNilradical H b,
      ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x : U)) • v = 0) :
    ∃! φ : DeformedVerma b A μ →ₗ[A ⊗[K] U] N, φ (deformedVermaGenerator b A μ) = v := by
  let f : (A ⊗[K] U) →ₗ[A ⊗[K] U] N := LinearMap.toSpanSingleton (A ⊗[K] U) N v
  have hker : deformedVermaIdeal b A μ ≤ LinearMap.ker f := by
    rw [deformedVermaIdeal, Submodule.span_le]
    rintro r (⟨x, rfl⟩ | ⟨x, hx, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, f, LinearMap.toSpanSingleton_apply, sub_smul,
        hcartan x, sub_self]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, f, LinearMap.toSpanSingleton_apply, hpos x hx]
  let g := Submodule.liftQ (deformedVermaIdeal b A μ) f hker
  refine ⟨g, by change f 1 = v; simp [f],
    fun ψ hψ ↦ LinearMap.ext_on (span_deformedVermaGenerator_eq_top b A μ) fun _ hm ↦ ?_⟩
  rcases hm with rfl; rw [hψ]; change v = f 1; simp [f]

theorem map_smul_algebra_deformedVermaHom {μ₁ μ₂ : H →ₗ[K] A}
    (φ : DeformedVerma b A μ₁ →ₗ[A ⊗[K] U] DeformedVerma b A μ₂) (a : A)
    (m : DeformedVerma b A μ₁) : φ (a • m) = a • φ m := by
  rw [← algebraMap_smul (A ⊗[K] U) a m, ← algebraMap_smul (A ⊗[K] U) a (φ m), map_smul]

theorem map_lie_deformedVermaHom {μ₁ μ₂ : H →ₗ[K] A}
    (φ : DeformedVerma b A μ₁ →ₗ[A ⊗[K] U] DeformedVerma b A μ₂) (x : L)
    (m : DeformedVerma b A μ₁) : φ ⁅x, m⁆ = ⁅x, φ m⁆ := by
  rw [deformedVerma_lie_def, deformedVerma_lie_def, map_smul]

/-! #### PBW Freeness `A ⊗[K] U(n⁻) ≃ₗ[A] DeformedVerma b A μ` -/

/-- Evaluation `U(H) →ₐ[K] A` induced by `μ : H →ₗ[K] A`. -/
noncomputable def cartanEvalAlg : _root_.UniversalEnvelopingAlgebra K H →ₐ[K] A :=
  (SymmetricAlgebra.lift μ).comp
    (UniversalEnvelopingAlgebra.symmetricAlgebraEquiv K H).symm.toAlgHom

omit [CharZero K] [IsTriangularizable K H L] in
theorem cartanEvalAlg_ι (h : H) :
    cartanEvalAlg A μ (_root_.UniversalEnvelopingAlgebra.ι K h) = μ h := by
  change SymmetricAlgebra.lift μ ((UniversalEnvelopingAlgebra.symmetricAlgebraEquiv K H).symm
    (_root_.UniversalEnvelopingAlgebra.ι K h)) = μ h
  rw [UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_symm_ι, SymmetricAlgebra.lift_ι_apply]

private lemma exists_counit_eq_zero_mul_ι_eq (h : H)
    (e : _root_.UniversalEnvelopingAlgebra K (positiveNilradical H b)) :
    ∃ e' : _root_.UniversalEnvelopingAlgebra K (positiveNilradical H b),
      Coalgebra.counit (R := K) e' = 0 ∧
      UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl e *
          _root_.UniversalEnvelopingAlgebra.ι K (h : L) =
        _root_.UniversalEnvelopingAlgebra.ι K (h : L) *
          UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl e +
          UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl e' := by
  induction e using UniversalEnvelopingAlgebra.induction_ι with
  | ι y =>
    have hy : ⁅(y : L), (h : L)⁆ ∈ positiveNilradical H b := by
      rw [← lie_skew]
      exact neg_mem (lie_mem_positiveNilradical_of_mem_borelSubalgebra H b
        (le_borelSubalgebra H b h.2) y.2)
    refine ⟨_root_.UniversalEnvelopingAlgebra.ι K (⟨_, hy⟩ : positiveNilradical H b),
      UniversalEnvelopingAlgebra.counit_ι K _ _, ?_⟩
    rw [UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.map_ι]
    simp only [LieSubalgebra.coe_incl, LieHom.map_lie, Ring.lie_def]; abel
  | algebraMap r => exact ⟨0, map_zero _, by simp [Algebra.commutes]⟩
  | add e₁ e₂ h₁ h₂ =>
    obtain ⟨e₁', he₁', hm₁⟩ := h₁; obtain ⟨e₂', he₂', hm₂⟩ := h₂
    refine ⟨e₁' + e₂', by simp [he₁', he₂'], ?_⟩
    simp only [map_add, add_mul, mul_add, hm₁, hm₂]; abel
  | mul e₁ e₂ h₁ h₂ =>
    obtain ⟨e₁', he₁', hm₁⟩ := h₁; obtain ⟨e₂', he₂', hm₂⟩ := h₂
    refine ⟨e₁' * e₂ + e₁ * e₂', by simp [he₁', he₂'], ?_⟩
    rw [map_mul, mul_assoc, hm₂, mul_add, ← mul_assoc, hm₁, add_mul]
    simp only [map_add, map_mul]; noncomm_ring

private noncomputable def deformedVermaSplitRaw :
    (A ⊗[K] U) →ₗ[A] (A ⊗[K] _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)) :=
  let evalHE : _root_.UniversalEnvelopingAlgebra K H ⊗[K]
      _root_.UniversalEnvelopingAlgebra K (positiveNilradical H b) →ₗ[K] A :=
    TensorProduct.lift
      { toFun := fun k ↦
          { toFun := fun e ↦ Coalgebra.counit (R := K) e • cartanEvalAlg A μ k
            map_add' := fun _ _ ↦ by rw [map_add, add_smul]
            map_smul' := fun _ _ ↦ by
              simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_smul] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, smul_add]
        map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
            RingHom.id_apply]; exact smul_comm _ c _ }
  let projU := (TensorProduct.comm K _ A).toLinearMap ∘ₗ
    (TensorProduct.map LinearMap.id evalHE) ∘ₗ
      (UniversalEnvelopingAlgebra.triangularMulEquiv H b).symm.toLinearMap
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a ↦
        { toFun := fun u ↦ a • projU u
          map_add' := fun _ _ ↦ by rw [map_add, smul_add]
          map_smul' := fun c _ ↦ by
            simp only [map_smul, RingHom.id_apply]; exact smul_comm a c _ }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_smul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_smul] }

private lemma deformedVermaSplitRaw_tmul_triangular (a : A)
    (f : _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b))
    (k : _root_.UniversalEnvelopingAlgebra K H)
    (e : _root_.UniversalEnvelopingAlgebra K (positiveNilradical H b)) :
    deformedVermaSplitRaw b A μ
      (a ⊗ₜ[K] (UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl f *
        UniversalEnvelopingAlgebra.map K H.incl k *
        UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl e)) =
      (a * (Coalgebra.counit (R := K) e • cartanEvalAlg A μ k)) ⊗ₜ[K] f := by
  change a • ((TensorProduct.comm K _ A) ((TensorProduct.map LinearMap.id _)
    ((UniversalEnvelopingAlgebra.triangularMulEquiv H b).symm
      (UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl f *
        UniversalEnvelopingAlgebra.map K H.incl k *
        UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl e)))) = _
  rw [UniversalEnvelopingAlgebra.triangularMulEquiv_symm_mul_mul, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.lift.tmul]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.comm_tmul, TensorProduct.smul_tmul',
    smul_eq_mul]

private lemma deformedVermaSplitRaw_eq_zero_of_mem (r : A ⊗[K] U)
    (hr : r ∈ deformedVermaIdeal b A μ) : deformedVermaSplitRaw b A μ r = 0 := by
  let J : Submodule (A ⊗[K] U) (A ⊗[K] U) :=
    { carrier := {x | ∀ s : A ⊗[K] U, deformedVermaSplitRaw b A μ (s * x) = 0}
      add_mem' := fun hx hy s ↦ by rw [mul_add, map_add, hx s, hy s, add_zero]
      zero_mem' := fun s ↦ by rw [mul_zero, map_zero]
      smul_mem' := fun t x hx s ↦ by
        change deformedVermaSplitRaw b A μ (s * (t * x)) = 0; rw [← mul_assoc]; exact hx (s * t) }
  have hle : deformedVermaIdeal b A μ ≤ J := by
    rw [deformedVermaIdeal, Submodule.span_le]
    rintro _ (⟨h, rfl⟩ | ⟨x, hx, rfl⟩) s
    · rw [mul_sub, map_sub, sub_eq_zero]
      induction s using TensorProduct.inductionOn with
      | add s₁ s₂ h₁ h₂ => rw [add_mul, add_mul, map_add, map_add, h₁, h₂]
      | tmul a u =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          mul_one]
        let g₁ := (deformedVermaSplitRaw b A μ).restrictScalars K ∘ₗ (TensorProduct.mk K A U a) ∘ₗ
          LinearMap.mulRight K (_root_.UniversalEnvelopingAlgebra.ι K (h : L) : U)
        let g₂ := (deformedVermaSplitRaw b A μ).restrictScalars K ∘ₗ
          (TensorProduct.mk K A U (a * μ h))
        suffices g₁ = g₂ from LinearMap.congr_fun this u
        refine UniversalEnvelopingAlgebra.linearMap_ext_triangular b fun f k e ↦ ?_
        obtain ⟨e', he', heq⟩ := exists_counit_eq_zero_mul_ι_eq b h e
        have hι : (_root_.UniversalEnvelopingAlgebra.ι K (h : L) : U) =
            UniversalEnvelopingAlgebra.map K H.incl (_root_.UniversalEnvelopingAlgebra.ι K h) := by
          rw [UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl]
        change deformedVermaSplitRaw b A μ (a ⊗ₜ[K] ((_ * _ * _) * _)) =
          deformedVermaSplitRaw b A μ ((a * μ h) ⊗ₜ[K] (_ * _ * _))
        have hsplit : (UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl f *
            UniversalEnvelopingAlgebra.map K H.incl k *
            UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl e) *
            _root_.UniversalEnvelopingAlgebra.ι K (h : L) =
          UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl f *
            UniversalEnvelopingAlgebra.map K H.incl (k * _root_.UniversalEnvelopingAlgebra.ι K h) *
            UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl e +
          UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl f *
            UniversalEnvelopingAlgebra.map K H.incl k *
            UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl e' := by
          rw [mul_assoc, heq, mul_add, hι]; simp only [map_mul, mul_assoc]
        rw [hsplit, TensorProduct.tmul_add, map_add, deformedVermaSplitRaw_tmul_triangular,
          deformedVermaSplitRaw_tmul_triangular, deformedVermaSplitRaw_tmul_triangular, he',
          zero_smul, mul_zero, TensorProduct.zero_tmul, add_zero, map_mul, cartanEvalAlg_ι]
        congr 1; rw [Algebra.smul_def, Algebra.smul_def]; ring
    · induction s using TensorProduct.inductionOn with
      | add s₁ s₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, add_zero]
      | tmul a u =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        let g := (deformedVermaSplitRaw b A μ).restrictScalars K ∘ₗ (TensorProduct.mk K A U a) ∘ₗ
          LinearMap.mulRight K (_root_.UniversalEnvelopingAlgebra.ι K x : U)
        suffices g = 0 from LinearMap.congr_fun this u
        refine UniversalEnvelopingAlgebra.linearMap_ext_triangular b fun f k e ↦ ?_
        have hι : (_root_.UniversalEnvelopingAlgebra.ι K x : U) =
            UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl
              (_root_.UniversalEnvelopingAlgebra.ι K (⟨x, hx⟩ : positiveNilradical H b)) := by
          rw [UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl]
        change deformedVermaSplitRaw b A μ (a ⊗ₜ[K] ((_ * _ * _) * _)) = 0
        rw [mul_assoc, hι, ← map_mul, deformedVermaSplitRaw_tmul_triangular]; simp
  simpa using hle hr 1

private lemma deformedVermaMk_map_cartan (k : _root_.UniversalEnvelopingAlgebra K H) :
    deformedVermaMk b A μ ((1 : A) ⊗ₜ[K] UniversalEnvelopingAlgebra.map K H.incl k) =
      cartanEvalAlg A μ k • deformedVermaGenerator b A μ := by
  induction k using UniversalEnvelopingAlgebra.induction_ι with
  | ι h =>
    rw [UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl, cartanEvalAlg_ι,
      ← smul_deformedVermaGenerator, ← deformedVerma_lie_def, lie_deformedVermaGenerator_eq_smul]
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, algebraMap_smul, ← smul_deformedVermaGenerator]
    have h1 : (1 : A) ⊗ₜ[K] algebraMap K U c = c • (1 : A ⊗[K] U) := by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]; rfl
    rw [h1, smul_assoc, one_smul]
  | add k₁ k₂ h₁ h₂ => rw [map_add, TensorProduct.tmul_add, map_add, map_add, add_smul, h₁, h₂]
  | mul k₁ k₂ h₁ h₂ =>
    rw [map_mul, map_mul, mul_smul]
    have hm : (1 : A) ⊗ₜ[K] (UniversalEnvelopingAlgebra.map K H.incl k₁ *
        UniversalEnvelopingAlgebra.map K H.incl k₂) =
      ((1 : A) ⊗ₜ[K] UniversalEnvelopingAlgebra.map K H.incl k₁) *
        ((1 : A) ⊗ₜ[K] UniversalEnvelopingAlgebra.map K H.incl k₂) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hm, ← smul_deformedVermaMk, h₂, smul_comm, smul_deformedVermaGenerator, h₁, smul_comm]

private lemma deformedVermaMk_map_pos
    (e : _root_.UniversalEnvelopingAlgebra K (positiveNilradical H b)) :
    deformedVermaMk b A μ
        ((1 : A) ⊗ₜ[K] UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl e) =
      Coalgebra.counit (R := K) e • deformedVermaGenerator b A μ := by
  induction e using UniversalEnvelopingAlgebra.induction_ι with
  | ι x =>
    rw [UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl,
      UniversalEnvelopingAlgebra.counit_ι, zero_smul, ← smul_deformedVermaGenerator,
      ← deformedVerma_lie_def,
      lie_deformedVermaGenerator_eq_zero_of_mem_positiveNilradical b A μ x.2]
  | algebraMap c =>
    rw [AlgHom.commutes, ← Bialgebra.counitAlgHom_apply, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, ← smul_deformedVermaGenerator]
    have h1 : (1 : A) ⊗ₜ[K] algebraMap K U c = c • (1 : A ⊗[K] U) := by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]; rfl
    rw [h1, smul_assoc, one_smul]
  | add e₁ e₂ h₁ h₂ => rw [map_add, TensorProduct.tmul_add, map_add, map_add, add_smul, h₁, h₂]
  | mul e₁ e₂ h₁ h₂ =>
    rw [map_mul, ← Bialgebra.counitAlgHom_apply, map_mul, Bialgebra.counitAlgHom_apply,
      Bialgebra.counitAlgHom_apply, mul_smul]
    have hm : (1 : A) ⊗ₜ[K] (UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl e₁ *
        UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl e₂) =
      ((1 : A) ⊗ₜ[K] UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl e₁) *
        ((1 : A) ⊗ₜ[K] UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl e₂) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hm, ← smul_deformedVermaMk, h₂, smul_comm, smul_deformedVermaGenerator, h₁, smul_comm]

/-- **PBW freeness of `DeformedVerma b A μ`**: `A ⊗[K] U(n⁻) ≃ₗ[A] DeformedVerma b A μ`. -/
noncomputable def deformedVermaEquiv :
    (A ⊗[K] _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)) ≃ₗ[A]
      DeformedVerma b A μ :=
  let fwd : (A ⊗[K] _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)) →ₗ[A]
      DeformedVerma b A μ :=
    ((deformedVermaMk b A μ).restrictScalars A).comp
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A)
        (UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl).toLinearMap)
  let back : DeformedVerma b A μ →ₗ[A]
      (A ⊗[K] _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)) :=
    Submodule.liftQ ((deformedVermaIdeal b A μ).restrictScalars A)
      (deformedVermaSplitRaw b A μ) (deformedVermaSplitRaw_eq_zero_of_mem b A μ)
  LinearEquiv.ofLinearMap fwd back
    (LinearMap.ext fun m ↦ by
      obtain ⟨r, rfl⟩ := deformedVermaMk_surjective b A μ m
      change fwd (deformedVermaSplitRaw b A μ r) = deformedVermaMk b A μ r
      induction r using TensorProduct.inductionOn with
      | add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | tmul a u =>
        let g₁ := fwd.restrictScalars K ∘ₗ (deformedVermaSplitRaw b A μ).restrictScalars K ∘ₗ
          (TensorProduct.mk K A U a)
        let g₂ := (deformedVermaMk b A μ).restrictScalars K ∘ₗ (TensorProduct.mk K A U a)
        suffices g₁ = g₂ from LinearMap.congr_fun this u
        refine UniversalEnvelopingAlgebra.linearMap_ext_triangular b fun f k e ↦ ?_
        change fwd (deformedVermaSplitRaw b A μ (a ⊗ₜ[K] (_ * _ * _))) =
          deformedVermaMk b A μ (a ⊗ₜ[K] (_ * _ * _))
        rw [deformedVermaSplitRaw_tmul_triangular]
        have hstep : a ⊗ₜ[K] (UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl f *
            UniversalEnvelopingAlgebra.map K H.incl k *
            UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl e) =
          (a ⊗ₜ[K] UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl f) *
            (((1 : A) ⊗ₜ[K] UniversalEnvelopingAlgebra.map K H.incl k) *
              ((1 : A) ⊗ₜ[K]
                UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl e)) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
        rw [hstep, ← smul_deformedVermaMk, ← smul_deformedVermaMk, deformedVermaMk_map_pos,
          ← algebraMap_smul A (Coalgebra.counit (R := K) e),
          smul_comm ((1 : A) ⊗ₜ[K] UniversalEnvelopingAlgebra.map K H.incl k)]
        conv_rhs => rw [smul_deformedVermaGenerator, deformedVermaMk_map_cartan]
        rw [smul_comm
            (a ⊗ₜ[K] UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl f),
          smul_comm
            (a ⊗ₜ[K] UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl f)]
        change deformedVermaMk b A μ (_ ⊗ₜ[K] _) = _
        rw [← smul_deformedVermaGenerator]
        conv_lhs => rw [deformedVerma_tmul_smul]
        conv_rhs => rw [deformedVerma_tmul_smul]
        dsimp only [LinearMap.id_apply, AlgHom.toLinearMap_apply]
        rw [smul_eq_mul, ← algebraMap_smul A (Coalgebra.counit (R := K) e), smul_smul, smul_smul]
        congr 1; ring)
    (LinearMap.ext fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | tmul a f =>
        change deformedVermaSplitRaw b A μ
            (a ⊗ₜ[K] UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl f) = a ⊗ₜ[K] f
        simpa using deformedVermaSplitRaw_tmul_triangular b A μ a f 1 1)

@[simp]
theorem deformedVermaEquiv_tmul (a : A)
    (f : _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)) :
    deformedVermaEquiv b A μ (a ⊗ₜ[K] f) =
      (a ⊗ₜ[K] UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl f) •
        deformedVermaGenerator b A μ := by
  rw [smul_deformedVermaGenerator]; rfl

theorem deformedVermaEquiv_one_tmul_one :
    deformedVermaEquiv b A μ (1 ⊗ₜ[K] 1) = deformedVermaGenerator b A μ := by
  rw [deformedVermaEquiv_tmul, map_one, deformedVerma_tmul_smul, one_smul]
  exact one_smul (A ⊗[K] U) _

theorem deformedVermaGenerator_ne_zero [Nontrivial A] :
    deformedVermaGenerator b A μ ≠ 0 := by
  intro h0
  have h1 : deformedVermaEquiv b A μ (1 ⊗ₜ[K] 1) = deformedVermaEquiv b A μ 0 := by
    rw [deformedVermaEquiv_one_tmul_one, map_zero, h0]
  have h2 := (deformedVermaEquiv b A μ).injective h1
  have h3 := congrArg ((TensorProduct.rid K A).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (Coalgebra.counit (R := K))) h2
  simp at h3

/-! #### PBW `A`-Basis, Weight Spaces, Endomorphisms, Central Character, and Specialization -/

@[instance_reducible]
private noncomputable def posRootsLinearOrder (b : (IsKilling.rootSystem H).Base) :
    LinearOrder (posRoots (IsKilling.rootSystem H) b) :=
  let _ : Fintype (posRoots (IsKilling.rootSystem H) b) := Fintype.ofFinite _
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

/-- The PBW `A`-basis of `DeformedVerma b A μ` indexed by exponents `posRoots RS b →₀ ℕ`. -/
noncomputable def deformedVermaBasis :
    Module.Basis (posRoots (IsKilling.rootSystem H) b →₀ ℕ) A (DeformedVerma b A μ) :=
  let _ := posRootsLinearOrder b
  ((negativeNilradicalBasis H b).pbwBasis.baseChange A).map (deformedVermaEquiv b A μ)

/-- The root-cone weight shift `∑ α, n α • root α` attached to a PBW exponent `n`. -/
noncomputable def pbwWeightShift (n : posRoots (IsKilling.rootSystem H) b →₀ ℕ) : Dual K H :=
  n.sum fun α k ↦ k • (IsKilling.rootSystem H).root α.1

theorem pbwWeightShift_mem_posRootCone (n : posRoots (IsKilling.rootSystem H) b →₀ ℕ) :
    pbwWeightShift b n ∈ posRootCone (IsKilling.rootSystem H) b := by
  rw [pbwWeightShift, Finsupp.sum]
  exact sum_mem fun α _ ↦ nsmul_mem (root_mem_posRootCone_of_mem_posRoots _ b α.2) _

theorem pbwWeightShift_eq_zero_iff (n : posRoots (IsKilling.rootSystem H) b →₀ ℕ) :
    pbwWeightShift b n = 0 ↔ n = 0 := by
  classical
  refine ⟨fun h0 ↦ Finsupp.ext fun α ↦ ?_, fun h ↦ by simp [h, pbwWeightShift]⟩
  by_contra hne
  have hpos : 0 < n α := Nat.pos_of_ne_zero hne
  have hn : n = Finsupp.single α 1 + (n - Finsupp.single α 1) := by
    ext β; rw [Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hβα : β = α
    · subst hβα; simp [Nat.add_sub_cancel' hpos]
    · rw [Finsupp.single_eq_of_ne hβα]; simp
  have hsplit : pbwWeightShift b n = (IsKilling.rootSystem H).root α.1 +
      pbwWeightShift b (n - Finsupp.single α 1) := by
    conv_lhs => rw [pbwWeightShift, hn]
    rw [Finsupp.sum_add_index (fun β _ ↦ zero_nsmul ((IsKilling.rootSystem H).root β.1))
        (fun β _ k₁ k₂ ↦ add_nsmul ((IsKilling.rootSystem H).root β.1) k₁ k₂),
      Finsupp.sum_single_index (zero_nsmul ((IsKilling.rootSystem H).root α.1)), one_nsmul]
    rfl
  exact (IsKilling.rootSystem H).ne_zero α.1
    (eq_zero_of_add_eq_zero_of_mem_posRootCone (IsKilling.rootSystem H) b
      (root_mem_posRootCone_of_mem_posRoots _ b α.2)
      (pbwWeightShift_mem_posRootCone b _) (hsplit.symm.trans h0))

theorem lie_deformedVermaBasis (n : posRoots (IsKilling.rootSystem H) b →₀ ℕ) (h : H) :
    ⁅(h : L), deformedVermaBasis b A μ n⁆ =
      (μ h - algebraMap K A (pbwWeightShift b n h)) • deformedVermaBasis b A μ n := by
  let _ := posRootsLinearOrder b
  have hword : ∀ (word : List (posRoots (IsKilling.rootSystem H) b)),
      ⁅(h : L), ((1 : A) ⊗ₜ[K] (word.map fun α ↦
        (_root_.UniversalEnvelopingAlgebra.ι K (negativeNilradicalBasis H b α : L) : U)).prod) •
        deformedVermaGenerator b A μ⁆ =
      (μ h - algebraMap K A ((word.map fun α ↦ (IsKilling.rootSystem H).root α.1).sum h)) •
        (((1 : A) ⊗ₜ[K] (word.map fun α ↦
          (_root_.UniversalEnvelopingAlgebra.ι K (negativeNilradicalBasis H b α : L) : U)).prod) •
          deformedVermaGenerator b A μ) := by
    intro word
    induction word with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, LinearMap.zero_apply, map_zero,
        sub_zero]
      rw [show ((1 : A) ⊗ₜ[K] (1 : U)) • deformedVermaGenerator b A μ =
        deformedVermaGenerator b A μ from one_smul _ _, lie_deformedVermaGenerator_eq_smul]
    | cons α ws ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, LinearMap.add_apply, map_add]
      set v := ((1 : A) ⊗ₜ[K] (ws.map fun β ↦
        (_root_.UniversalEnvelopingAlgebra.ι K (negativeNilradicalBasis H b β : L) : U)).prod) •
        deformedVermaGenerator b A μ
      have hstep : ((1 : A) ⊗ₜ[K]
          (_root_.UniversalEnvelopingAlgebra.ι K (negativeNilradicalBasis H b α : L) *
            (ws.map fun β ↦ (_root_.UniversalEnvelopingAlgebra.ι K
              (negativeNilradicalBasis H b β : L) : U)).prod)) •
          deformedVermaGenerator b A μ = ⁅(negativeNilradicalBasis H b α : L), v⁆ := by
        rw [deformedVerma_lie_def, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hstep, leibniz_lie, lie_negativeNilradicalBasis b α h, neg_smul, neg_lie, smul_lie,
        ih, deformedVerma_lie_smul,
        ← algebraMap_smul A (((IsKilling.rootSystem H).root α.1) h), ← neg_smul, ← add_smul]
      congr 1; ring
  have hsum : ((n.toMultiset.sort (· ≤ ·)).map fun α ↦ (IsKilling.rootSystem H).root α.1).sum =
      pbwWeightShift b n := by
    rw [pbwWeightShift, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq,
      Finsupp.toMultiset_map, Finsupp.sum_toMultiset,
      Finsupp.sum_mapDomain_index (h := fun a k ↦ k • a) (fun _ ↦ zero_nsmul _)
        fun _ _ _ ↦ add_nsmul _ _ _]
  have hbas : deformedVermaBasis b A μ n =
      ((1 : A) ⊗ₜ[K] ((n.toMultiset.sort (· ≤ ·)).map fun α ↦
        (_root_.UniversalEnvelopingAlgebra.ι K (negativeNilradicalBasis H b α : L) : U)).prod) •
        deformedVermaGenerator b A μ := by
    simp only [deformedVermaBasis, Basis.map_apply, Basis.baseChange_apply,
      deformedVermaEquiv_tmul, Basis.pbwBasis_apply, UniversalEnvelopingAlgebra.pbwMonomial_def,
      map_list_prod, List.map_map]
    congr 3; refine List.map_congr_left fun α _ ↦ by simp [Function.comp_def]
  rw [hbas, ← hsum]; exact hword _

private lemma repr_lie_cartan_deformedVermaBasis (h : H) (v : DeformedVerma b A μ)
    (n : posRoots (IsKilling.rootSystem H) b →₀ ℕ) :
    (deformedVermaBasis b A μ).repr ⁅(h : L), v⁆ n =
      (μ h - algebraMap K A (pbwWeightShift b n h)) * (deformedVermaBasis b A μ).repr v n := by
  classical
  set B := deformedVermaBasis b A μ
  have hv_exp : v = ∑ m ∈ (B.repr v).support, B.repr v m • B m := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (B.linearCombination_repr v).symm
  conv_lhs => rw [hv_exp, lie_sum]
  rw [map_sum, show (∑ m ∈ (B.repr v).support, B.repr ⁅(h : L), B.repr v m • B m⁆) n =
      ∑ m ∈ (B.repr v).support, B.repr ⁅(h : L), B.repr v m • B m⁆ n from
    map_sum (Finsupp.applyAddHom n) _ _]
  have hterm (m : posRoots (IsKilling.rootSystem H) b →₀ ℕ) :
      B.repr ⁅(h : L), B.repr v m • B m⁆ n =
        if m = n then (μ h - algebraMap K A (pbwWeightShift b m h)) * B.repr v m else 0 := by
    rw [deformedVerma_lie_smul, lie_deformedVermaBasis, smul_comm, map_smul, map_smul,
      Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply, B.repr_self,
      Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
    split_ifs <;> simp [mul_comm]
  simp_rw [hterm]
  by_cases hmem : n ∈ (B.repr v).support
  · rw [Finset.sum_ite_eq' _ n]; simp [hmem]
  · rw [Finset.sum_ite_eq' _ n]; simp [hmem, Finsupp.notMem_support_iff.mp hmem]

theorem repr_deformedVermaBasis_eq_zero_of_ne {γ : Dual K H} {v : DeformedVerma b A μ}
    (hv : ∀ h : H, ⁅(h : L), v⁆ = (μ h - algebraMap K A (γ h)) • v)
    {n : posRoots (IsKilling.rootSystem H) b →₀ ℕ} (hne : pbwWeightShift b n ≠ γ) :
    (deformedVermaBasis b A μ).repr v n = 0 := by
  obtain ⟨h, hh⟩ : ∃ h : H, pbwWeightShift b n h ≠ γ h := by
    by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
  have h1 : (deformedVermaBasis b A μ).repr ⁅(h : L), v⁆ n =
      (μ h - algebraMap K A (γ h)) * (deformedVermaBasis b A μ).repr v n := by
    rw [hv h, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have h2 := repr_lie_cartan_deformedVermaBasis b A μ h v n
  have hdiff : algebraMap K A (pbwWeightShift b n h - γ h) *
      (deformedVermaBasis b A μ).repr v n = 0 := by
    rw [map_sub, sub_mul]; linear_combination h2 - h1
  have hmul := congrArg (algebraMap K A (pbwWeightShift b n h - γ h)⁻¹ * ·) hdiff
  rw [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hh), map_one,
    one_mul] at hmul
  exact hmul

/-- The `(μ - γ)`-weight space of `DeformedVerma b A μ`. -/
def deformedVermaWeightSpace (γ : Dual K H) : Submodule A (DeformedVerma b A μ) where
  carrier := {v | ∀ h : H, ⁅(h : L), v⁆ = (μ h - algebraMap K A (γ h)) • v}
  add_mem' := fun hv hw h ↦ by rw [lie_add, hv h, hw h, smul_add]
  zero_mem' := fun h ↦ by simp
  smul_mem' := fun a _ hv h ↦ by rw [deformedVerma_lie_smul, hv h, smul_comm]

theorem deformedVermaBasis_zero : deformedVermaBasis b A μ 0 = deformedVermaGenerator b A μ := by
  let _ := posRootsLinearOrder b
  simp only [deformedVermaBasis, Basis.map_apply, Basis.baseChange_apply, Basis.pbwBasis_zero,
    deformedVermaEquiv_one_tmul_one]

theorem eq_smul_deformedVermaGenerator_of_weight {v : DeformedVerma b A μ}
    (hv : ∀ h : H, ⁅(h : L), v⁆ = μ h • v) : ∃ a : A, v = a • deformedVermaGenerator b A μ := by
  classical
  set B := deformedVermaBasis b A μ
  have hzero : ∀ n ≠ 0, B.repr v n = 0 := fun n hn ↦
    repr_deformedVermaBasis_eq_zero_of_ne b A μ (fun h ↦ by simpa using hv h)
      (mt (pbwWeightShift_eq_zero_iff b n).mp hn)
  have hv_exp : v = ∑ m ∈ (B.repr v).support, B.repr v m • B m := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (B.linearCombination_repr v).symm
  have hsum : ∑ m ∈ (B.repr v).support, B.repr v m • B m = B.repr v 0 • B 0 := by
    by_cases h0 : (0 : posRoots (IsKilling.rootSystem H) b →₀ ℕ) ∈ (B.repr v).support
    · exact Finset.sum_eq_single 0 (fun n _ hn ↦ by rw [hzero n hn, zero_smul])
        (fun h ↦ absurd h0 h)
    · rw [Finset.sum_eq_zero (fun n hn ↦ by
        rw [hzero n (fun heq ↦ h0 (heq ▸ hn)), zero_smul]),
        Finsupp.notMem_support_iff.mp h0, zero_smul]
  refine ⟨B.repr v 0, ?_⟩
  conv_lhs => rw [hv_exp, hsum, deformedVermaBasis_zero b A μ]

/-- **Endomorphism algebra**: `Module.End (A ⊗[K] U(L)) (DeformedVerma b A μ) ≃ₐ[A] A`. -/
noncomputable def deformedVermaEndEquiv :
    Module.End (A ⊗[K] U) (DeformedVerma b A μ) ≃ₐ[A] A :=
  let scalarEnd : A →ₐ[A] Module.End (A ⊗[K] U) (DeformedVerma b A μ) :=
    Algebra.ofId A (Module.End (A ⊗[K] U) (DeformedVerma b A μ))
  (AlgEquiv.ofBijective scalarEnd ⟨fun a₁ a₂ h ↦ by
      have hval : a₁ • deformedVermaGenerator b A μ = a₂ • deformedVermaGenerator b A μ :=
        LinearMap.congr_fun h (deformedVermaGenerator b A μ)
      have h1 : deformedVermaEquiv b A μ (a₁ ⊗ₜ[K] 1) = deformedVermaEquiv b A μ (a₂ ⊗ₜ[K] 1) := by
        simpa [deformedVermaEquiv_tmul, smul_deformedVermaGenerator_eq_mk] using hval
      simpa using congrArg ((TensorProduct.rid K A).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (Coalgebra.counit (R := K)))
          ((deformedVermaEquiv b A μ).injective h1),
    fun φ ↦ by
      obtain ⟨a, ha⟩ := eq_smul_deformedVermaGenerator_of_weight b A μ fun h ↦ by
        rw [← map_lie_deformedVermaHom, lie_deformedVermaGenerator_eq_smul,
          map_smul_algebra_deformedVermaHom]
      exact ⟨a, LinearMap.ext_on (span_deformedVermaGenerator_eq_top b A μ) fun _ hm ↦ by
        rcases hm with rfl; exact ha.symm⟩⟩).symm

@[simp]
theorem deformedVermaEndEquiv_symm_apply (a : A) (m : DeformedVerma b A μ) :
    (deformedVermaEndEquiv b A μ).symm a m = a • m := by
  rw [deformedVermaEndEquiv, AlgEquiv.symm_symm]; rfl

theorem deformedVermaEndEquiv_apply_smul (φ : Module.End (A ⊗[K] U) (DeformedVerma b A μ))
    (m : DeformedVerma b A μ) : φ m = deformedVermaEndEquiv b A μ φ • m := by
  conv_lhs => rw [← (deformedVermaEndEquiv b A μ).symm_apply_apply φ]
  rw [deformedVermaEndEquiv_symm_apply]

/-- **The deformed Harish-Chandra central character** `Z(U(L)) →ₐ[K] A` for weight `μ`. -/
noncomputable def deformedCentralCharacter : Subalgebra.center K U →ₐ[K] A :=
  (SymmetricAlgebra.lift μ).comp (hcProjection b)

theorem deformedCentralCharacter_apply (z : Subalgebra.center K U) :
    deformedCentralCharacter b A μ z = SymmetricAlgebra.lift μ (hcProjection b z) := by rfl

/-- **Central action on `DeformedVerma b A μ`**: `z ∈ Z(U(L))` acts by scalar
`deformedCentralCharacter b A μ z`. -/
theorem center_smul_deformedVerma (z : Subalgebra.center K U) (m : DeformedVerma b A μ) :
    ((1 : A) ⊗ₜ[K] (z : U)) • m = deformedCentralCharacter b A μ z • m := by
  have hcent : ∀ r : A ⊗[K] U,
      ((1 : A) ⊗ₜ[K] (z : U)) * r = r * ((1 : A) ⊗ₜ[K] (z : U)) := fun r ↦ by
    induction r using TensorProduct.inductionOn with
    | add r₁ r₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
    | tmul a u =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, (Subalgebra.mem_center_iff.mp z.2 u).symm]
  have hgen : ((1 : A) ⊗ₜ[K] (z : U)) • deformedVermaGenerator b A μ =
      deformedCentralCharacter b A μ z • deformedVermaGenerator b A μ := by
    obtain ⟨a, ha⟩ := eq_smul_deformedVermaGenerator_of_weight b A μ fun h ↦ by
      rw [deformedVerma_lie_def, smul_smul, ← hcent, ← smul_smul, ← deformedVerma_lie_def,
        lie_deformedVermaGenerator_eq_smul, smul_comm]
    let counitA : (A ⊗[K] _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)) →ₗ[A] A :=
      (TensorProduct.AlgebraTensorModule.rid K A A).toLinearMap ∘ₗ
        TensorProduct.AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A)
          (Coalgebra.counit (R := K))
    have hL : counitA ((deformedVermaEquiv b A μ).symm (a • deformedVermaGenerator b A μ)) = a := by
      rw [show a • deformedVermaGenerator b A μ = deformedVermaEquiv b A μ (a ⊗ₜ[K] 1) by
        rw [deformedVermaEquiv_tmul, map_one, smul_deformedVermaGenerator,
          smul_deformedVermaGenerator_eq_mk], LinearEquiv.symm_apply_apply]
      simp [counitA]
    have hR : counitA ((deformedVermaEquiv b A μ).symm
        (((1 : A) ⊗ₜ[K] (z : U)) • deformedVermaGenerator b A μ)) =
        cartanEvalAlg A μ (cartanProjection b (z : U)) := by
      rw [smul_deformedVermaGenerator]
      change counitA (deformedVermaSplitRaw b A μ ((1 : A) ⊗ₜ[K] (z : U))) = _
      let g₁ := counitA.restrictScalars K ∘ₗ (deformedVermaSplitRaw b A μ).restrictScalars K ∘ₗ
        (TensorProduct.mk K A U 1)
      let g₂ := (cartanEvalAlg A μ).toLinearMap ∘ₗ cartanProjection b
      suffices g₁ = g₂ from LinearMap.congr_fun this (z : U)
      refine UniversalEnvelopingAlgebra.linearMap_ext_triangular b fun f k e ↦ ?_
      change counitA (deformedVermaSplitRaw b A μ ((1 : A) ⊗ₜ[K] (_ * _ * _))) =
        cartanEvalAlg A μ (cartanProjection b (_ * _ * _))
      rw [deformedVermaSplitRaw_tmul_triangular, cartanProjection_mul_mul, one_mul, map_smul]
      simp only [counitA, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
        TensorProduct.AlgebraTensorModule.rid_tmul, mul_smul]
    have heq : a = deformedCentralCharacter b A μ z := by
      rw [← hL, ← ha, hR, deformedCentralCharacter_apply, hcProjection_apply]; rfl
    rwa [heq] at ha
  obtain ⟨r, rfl⟩ := deformedVermaMk_surjective b A μ m
  rw [← smul_deformedVermaGenerator, smul_smul, hcent, ← smul_smul, hgen, smul_comm]

/-- Base change homomorphism along a `K`-algebra homomorphism `φ : A →ₐ[K] B`. -/
noncomputable def deformedVermaBaseChange {B : Type*} [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) : DeformedVerma b A μ →ₗ[K] DeformedVerma b B (φ.toLinearMap.comp μ) :=
  let raw := ((deformedVermaMk b B (φ.toLinearMap.comp μ)).restrictScalars K).comp
    (Algebra.TensorProduct.map φ (AlgHom.id K U)).toLinearMap
  Submodule.liftQ ((deformedVermaIdeal b A μ).restrictScalars K) raw (by
    let J : Submodule (A ⊗[K] U) (A ⊗[K] U) :=
      { carrier := {r | raw r = 0}
        add_mem' := fun {x y} hx hy ↦ by change raw (x + y) = 0; rw [map_add, hx, hy, add_zero]
        zero_mem' := by change raw 0 = 0; exact map_zero raw
        smul_mem' := fun s x hx ↦ by
          change deformedVermaMk b B _ (Algebra.TensorProduct.map φ (AlgHom.id K U) (s * x)) = 0
          rw [map_mul, ← smul_deformedVermaMk]
          have hx' : deformedVermaMk b B _ (Algebra.TensorProduct.map φ (AlgHom.id K U) x) = 0 := hx
          rw [hx', smul_zero] }
    have hle : deformedVermaIdeal b A μ ≤ J := by
      rw [deformedVermaIdeal, Submodule.span_le]
      rintro _ (⟨h, rfl⟩ | ⟨x, hx, rfl⟩)
      · change deformedVermaMk b B _ (Algebra.TensorProduct.map φ (AlgHom.id K U)
          ((1 : A) ⊗ₜ[K] _root_.UniversalEnvelopingAlgebra.ι K (h : L) - (μ h) ⊗ₜ[K] 1)) = 0
        rw [map_sub, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          map_one, AlgHom.id_apply, AlgHom.id_apply, deformedVermaMk_eq_zero_iff]
        exact Submodule.subset_span (Or.inl ⟨h, rfl⟩)
      · change deformedVermaMk b B _ (Algebra.TensorProduct.map φ (AlgHom.id K U)
          ((1 : A) ⊗ₜ[K] _root_.UniversalEnvelopingAlgebra.ι K x)) = 0
        rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, deformedVermaMk_eq_zero_iff]
        exact Submodule.subset_span (Or.inr ⟨x, hx, rfl⟩)
    exact fun r hr ↦ hle hr)

@[simp]
theorem deformedVermaBaseChange_generator {B : Type*} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) :
    deformedVermaBaseChange b A μ φ (deformedVermaGenerator b A μ) =
      deformedVermaGenerator b B (φ.toLinearMap.comp μ) := by
  change deformedVermaMk b B _ (Algebra.TensorProduct.map φ (AlgHom.id K U) 1) = _
  rw [map_one]; rfl

theorem deformedVermaBaseChange_smul {B : Type*} [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (a : A) (m : DeformedVerma b A μ) :
    deformedVermaBaseChange b A μ φ (a • m) = φ a • deformedVermaBaseChange b A μ φ m := by
  obtain ⟨r, rfl⟩ := deformedVermaMk_surjective b A μ m
  change deformedVermaMk b B _ (Algebra.TensorProduct.map φ (AlgHom.id K U) (a • r)) =
    φ a • deformedVermaMk b B _ (Algebra.TensorProduct.map φ (AlgHom.id K U) r)
  rw [← algebraMap_smul (A ⊗[K] U) a r, smul_eq_mul, map_mul,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← smul_deformedVermaMk,
    ← algebraMap_smul (B ⊗[K] U) (φ a), Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

theorem deformedVermaBaseChange_lie {B : Type*} [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (x : L) (m : DeformedVerma b A μ) :
    deformedVermaBaseChange b A μ φ ⁅x, m⁆ = ⁅x, deformedVermaBaseChange b A μ φ m⁆ := by
  obtain ⟨r, rfl⟩ := deformedVermaMk_surjective b A μ m
  rw [deformedVerma_lie_def, deformedVerma_lie_def, smul_deformedVermaMk]
  change deformedVermaMk b B _ (Algebra.TensorProduct.map φ (AlgHom.id K U)
      (((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x : U)) * r)) =
    ((1 : B) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x : U)) •
      deformedVermaMk b B _ (Algebra.TensorProduct.map φ (AlgHom.id K U) r)
  rw [map_mul, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, smul_deformedVermaMk]

/-- Specialization of `DeformedVerma b K lam` agrees with `TauCeti.VermaModule b lam`. -/
noncomputable def deformedVermaEquivVermaModule (lam : Dual K H) :
    DeformedVerma b K lam ≃ₗ⁅K,L⁆ VermaModule b lam := by
  let lid : (K ⊗[K] U) ≃ₐ[K] U := Algebra.TensorProduct.lid K U
  let raw := (LinearMap.toSpanSingleton U (VermaModule b lam)
    (vermaGenerator b lam)).restrictScalars K ∘ₗ lid.toLinearMap
  have hker : (deformedVermaIdeal b K lam).restrictScalars K ≤ LinearMap.ker raw := by
    let J : Submodule (K ⊗[K] U) (K ⊗[K] U) :=
      { carrier := {r | raw r = 0}
        add_mem' := fun {x y} hx hy ↦ by change raw (x + y) = 0; rw [map_add, hx, hy, add_zero]
        zero_mem' := by change raw 0 = 0; exact map_zero raw
        smul_mem' := fun s x hx ↦ by
          change lid (s * x) • vermaGenerator b lam = 0
          rw [map_mul, mul_smul, show lid x • vermaGenerator b lam = 0 from hx, smul_zero] }
    exact fun r hr ↦ (show deformedVermaIdeal b K lam ≤ J by
      rw [deformedVermaIdeal, Submodule.span_le]
      rintro _ (⟨h, rfl⟩ | ⟨x, hx, rfl⟩)
      · change lid _ • vermaGenerator b lam = 0
        rw [map_sub, Algebra.TensorProduct.lid_tmul, Algebra.TensorProduct.lid_tmul, one_smul,
          sub_smul, vermaModule_ι_smul, lie_vermaGenerator_eq_smul, smul_one_smul, sub_self]
      · change lid _ • vermaGenerator b lam = 0
        rw [Algebra.TensorProduct.lid_tmul, one_smul, vermaModule_ι_smul,
          lie_vermaGenerator_eq_zero_of_mem_positiveNilradical b lam hx]) hr
  let fwd : DeformedVerma b K lam →ₗ⁅K,L⁆ VermaModule b lam :=
    { toLinearMap := Submodule.liftQ ((deformedVermaIdeal b K lam).restrictScalars K) raw hker
      map_lie' := fun {x m} ↦ by
        obtain ⟨r, rfl⟩ := deformedVermaMk_surjective b K lam m
        rw [deformedVerma_lie_def, smul_deformedVermaMk]
        change lid (((1 : K) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x : U)) * r) •
            vermaGenerator b lam = ⁅x, lid r • vermaGenerator b lam⁆
        rw [map_mul, Algebra.TensorProduct.lid_tmul, one_smul, mul_smul, vermaModule_ι_smul] }
  have hex := existsUnique_lieModuleHom_apply_vermaGenerator b lam (deformedVermaGenerator b K lam)
    (lie_deformedVermaGenerator_eq_smul b K lam)
    (fun _ hx ↦ lie_deformedVermaGenerator_eq_zero_of_mem_positiveNilradical b K lam hx)
  let bwd := hex.exists.choose
  have hbwd : bwd (vermaGenerator b lam) = deformedVermaGenerator b K lam := hex.exists.choose_spec
  have hfwd_gen : fwd (deformedVermaGenerator b K lam) = vermaGenerator b lam := by
    change lid 1 • vermaGenerator b lam = vermaGenerator b lam; rw [map_one, one_smul]
  have hfb : fwd.comp bwd = LieModuleHom.id :=
    (existsUnique_lieModuleHom_apply_vermaGenerator b lam (vermaGenerator b lam)
      (lie_vermaGenerator_eq_smul b lam)
      (fun _ hx ↦ lie_vermaGenerator_eq_zero_of_mem_positiveNilradical b lam hx)).unique
      (by simp [hbwd, hfwd_gen]) rfl
  have hbf : bwd.comp fwd = LieModuleHom.id := by
    have hstep (v : U) : ∀ w, (bwd.comp fwd) (((1 : K) ⊗ₜ[K] v) • w) =
        ((1 : K) ⊗ₜ[K] v) • ((bwd.comp fwd) w) := by
      induction v using UniversalEnvelopingAlgebra.induction_ι with
      | ι x => intro w; rw [← deformedVerma_lie_def, LieModuleHom.map_lie, deformedVerma_lie_def]
      | algebraMap d =>
        intro w
        rw [show (1 : K) ⊗ₜ[K] algebraMap K U d = d • (1 : K ⊗[K] U) by
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]; rfl,
          smul_assoc, one_smul, map_smul, smul_assoc, one_smul]
      | add _ _ h₁ h₂ => intro w; rw [TensorProduct.tmul_add, add_smul, add_smul, map_add, h₁, h₂]
      | mul v₁ v₂ h₁ h₂ =>
        intro w
        rw [show (1 : K) ⊗ₜ[K] (v₁ * v₂) = ((1 : K) ⊗ₜ[K] v₁) * ((1 : K) ⊗ₜ[K] v₂) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], mul_smul, mul_smul, h₁, h₂]
    refine LieModuleHom.ext fun m ↦ ?_
    obtain ⟨r, rfl⟩ := deformedVermaMk_surjective b K lam m
    induction r using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | tmul c u =>
      rw [← smul_deformedVermaGenerator, deformedVerma_tmul_smul, map_smul, hstep,
        LieModuleHom.id_apply]
      change c • ((1 : K) ⊗ₜ[K] u) • bwd (fwd (deformedVermaGenerator b K lam)) =
        c • ((1 : K) ⊗ₜ[K] u) • deformedVermaGenerator b K lam
      rw [hfwd_gen, hbwd]
  exact
    { fwd with
      invFun := bwd
      left_inv := fun m ↦ LieModuleHom.congr_fun hbf m
      right_inv := fun m ↦ LieModuleHom.congr_fun hfb m }

/-! #### Casimir Difference Identity and Singular Vectors Over a Field -/

private lemma vermaCentralCharacter_casimirCenter (η : Dual K H) :
    vermaCentralCharacter b η (casimirCenter K L) = casimirScalar b η := by
  have h1 := (isHighestWeightVector_vermaGenerator b η
    ).representation_eq_vermaCentralCharacter_smul_of_lieSpan_eq_top
    (lieSpan_vermaGenerator_eq_top b η) (casimirCenter K L) (vermaGenerator b η)
  have h2 := casimir_smul_of_isHighestWeightVector (isHighestWeightVector_vermaGenerator b η)
  exact smul_left_injective K (isHighestWeightVector_vermaGenerator b η).ne_zero (h1.symm.trans h2)

/-- **Casimir polynomial difference identity in `S(H)`**. -/
theorem hcProjection_casimir_sub_translation (γ : Dual K H) :
    hcProjection b (casimirCenter K L) -
        SymmetricAlgebra.translation (-γ) (hcProjection b (casimirCenter K L)) =
      (2 : K) • SymmetricAlgebra.ι K H ((IsKilling.cartanEquivDual H).symm γ) +
        algebraMap K (SymmetricAlgebra K H)
          (invForm ((2 : K) • weylVector (IsKilling.rootSystem H) b - γ) γ) := by
  have _ : Infinite K := Infinite.of_injective _ Nat.cast_injective
  refine SymmetricAlgebra.eq_of_forall_lift_apply_eq fun lam ↦ ?_
  rw [map_sub, map_add, map_smul, SymmetricAlgebra.lift_ι_apply, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, SymmetricAlgebra.lift_translation,
    Algebra.linearMap_self, LinearMap.id_comp, lift_hcProjection, lift_hcProjection,
    vermaCentralCharacter_casimirCenter, vermaCentralCharacter_casimirCenter, casimirScalar_def,
    casimirScalar_def, ← invForm_apply_apply]
  have hs (x y : Dual K H) : invForm x y = invForm y x := (invForm_isSymm (H := H)).eq x y
  simp only [map_add, map_sub, map_neg, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hs γ lam, hs (weylVector (IsKilling.rootSystem H) b) lam,
    hs γ (weylVector (IsKilling.rootSystem H) b)]
  ring

/-- **Deformed Casimir difference**:
`χ_μ(Ω) - χ_{μ - γ}(Ω) = 2 μ(h_γ) + ⟨2ρ - γ, γ⟩`. -/
theorem deformedCentralCharacter_casimir_sub (γ : Dual K H) :
    deformedCentralCharacter b A μ (casimirCenter K L) -
        deformedCentralCharacter b A (μ - (Algebra.linearMap K A).comp γ) (casimirCenter K L) =
      (2 : A) * μ ((IsKilling.cartanEquivDual H).symm γ) +
        algebraMap K A (invForm ((2 : K) • weylVector (IsKilling.rootSystem H) b - γ) γ) := by
  have hcomp : SymmetricAlgebra.lift (μ - (Algebra.linearMap K A).comp γ) =
      (SymmetricAlgebra.lift μ).comp (SymmetricAlgebra.translation (-γ)).toAlgHom :=
    SymmetricAlgebra.algHom_ext <| LinearMap.ext fun h ↦ by simp [sub_eq_add_neg]
  have hlift : SymmetricAlgebra.lift (μ - (Algebra.linearMap K A).comp γ)
      (hcProjection b (casimirCenter K L)) =
      SymmetricAlgebra.lift μ
        (SymmetricAlgebra.translation (-γ) (hcProjection b (casimirCenter K L))) :=
    AlgHom.congr_fun hcomp _
  rw [deformedCentralCharacter_apply, deformedCentralCharacter_apply, hlift, ← map_sub,
    hcProjection_casimir_sub_translation, map_add, map_smul, SymmetricAlgebra.lift_ι_apply,
    AlgHom.commutes, Algebra.smul_def, map_ofNat]

/-- Over a field `F`, any nonzero `(F ⊗[K] U(L))`-submodule `N` of `DeformedVerma b F μ` contains a
nonzero singular vector of some weight `μ - γ` with `γ ∈ posRootCone`. -/
theorem exists_singular_vector_of_ne_bot {F : Type u} [Field F] [Algebra K F]
    {μF : H →ₗ[K] F} {N : Submodule (F ⊗[K] U) (DeformedVerma b F μF)} (hN : N ≠ ⊥) :
    ∃ (γ : Dual K H) (v : DeformedVerma b F μF),
      γ ∈ posRootCone (IsKilling.rootSystem H) b ∧ v ∈ N ∧ v ≠ 0 ∧
      (∀ h : H, ⁅(h : L), v⁆ = (μF h - algebraMap K F (γ h)) • v) ∧
      (∀ x ∈ positiveNilradical H b, ⁅x, v⁆ = 0) := by
  classical
  set B := deformedVermaBasis b F μF
  have hex_wt : ∃ (n₀ : posRoots (IsKilling.rootSystem H) b →₀ ℕ) (v : DeformedVerma b F μF),
      v ∈ N ∧ v ≠ 0 ∧ ∀ h : H, ⁅(h : L), v⁆ =
        (μF h - algebraMap K F (pbwWeightShift b n₀ h)) • v := by
    have hgen : ∀ (k : ℕ) (v : DeformedVerma b F μF), v ∈ N → v ≠ 0 →
        ((B.repr v).support.image (pbwWeightShift b)).card ≤ k →
        ∃ (n₀ : posRoots (IsKilling.rootSystem H) b →₀ ℕ) (w : DeformedVerma b F μF),
          w ∈ N ∧ w ≠ 0 ∧ ∀ h : H, ⁅(h : L), w⁆ =
            (μF h - algebraMap K F (pbwWeightShift b n₀ h)) • w := by
      intro k
      induction k with
      | zero =>
        intro v _ hv hc
        have hemp : (B.repr v).support = ∅ := by
          simpa [Finset.image_eq_empty] using Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
        exact absurd (B.repr.injective (by
          rw [map_zero, ← Finsupp.support_eq_empty]; exact hemp)) hv
      | succ k ih =>
        intro v hvN hv hc
        set S := (B.repr v).support
        set Γ := S.image (pbwWeightShift b)
        by_cases hle1 : Γ.card ≤ 1
        · obtain ⟨n₀, hn₀⟩ : S.Nonempty := by
            by_contra h0
            rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h0
            exact hv (B.repr.injective (by simp [h0]))
          refine ⟨n₀, v, hvN, hv, fun h ↦ ?_⟩
          have hv_exp : v = ∑ m ∈ S, B.repr v m • B m := by
            simpa [S, Finsupp.linearCombination_apply, Finsupp.sum] using
              (B.linearCombination_repr v).symm
          conv_lhs => rw [hv_exp, lie_sum]
          conv_rhs => rw [hv_exp, Finset.smul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hshift_eq : pbwWeightShift b m = pbwWeightShift b n₀ :=
            Finset.card_le_one.mp hle1 _ (Finset.mem_image_of_mem (pbwWeightShift b) hm)
              _ (Finset.mem_image_of_mem (pbwWeightShift b) hn₀)
          rw [deformedVerma_lie_smul, lie_deformedVermaBasis, hshift_eq, smul_comm]
        · obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hle1)
          obtain ⟨h, hh⟩ : ∃ h : H, γ₁ h ≠ γ₂ h := by
            by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
          let w := ⁅(h : L), v⁆ - (μF h - algebraMap K F (γ₁ h)) • v
          have hwN : w ∈ N := N.sub_mem (by rw [deformedVerma_lie_def]; exact N.smul_mem _ hvN)
            (by rw [← algebraMap_smul (F ⊗[K] U)]; exact N.smul_mem _ hvN)
          have hw_repr (n : posRoots (IsKilling.rootSystem H) b →₀ ℕ) :
              B.repr w n = algebraMap K F (γ₁ h - pbwWeightShift b n h) * B.repr v n := by
            have hlie : B.repr ⁅(h : L), v⁆ n =
                (μF h - algebraMap K F (pbwWeightShift b n h)) * B.repr v n :=
              repr_lie_cartan_deformedVermaBasis b F μF h v n
            simp only [w, map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul, hlie]
            ring
          have hw0 : w ≠ 0 := by
            obtain ⟨n₂, hn₂S, hn₂eq⟩ := Finset.mem_image.mp hγ₂
            intro hwz
            have h0 := hw_repr n₂
            rw [hwz, map_zero, Finsupp.zero_apply, hn₂eq] at h0
            exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap K F).injective).mpr
              (sub_ne_zero.mpr hh)) (Finsupp.mem_support_iff.mp hn₂S) h0.symm
          have hsub : ((B.repr w).support.image (pbwWeightShift b)) ⊆ Γ.erase γ₁ := by
            intro γ hγ
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hγ
            have hnz : B.repr w n ≠ 0 := Finsupp.mem_support_iff.mp hn
            rw [hw_repr n] at hnz
            refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
              Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hnz))⟩
            rw [heq, sub_self, map_zero, zero_mul] at hnz; exact hnz rfl
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hγ₁] at h1
          exact ih w hwN hw0 (by omega)
    obtain ⟨v₀, hv₀N, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    exact hgen _ v₀ hv₀N hv₀ne le_rfl
  let P : ℕ → Prop := fun d ↦ ∃ (n : posRoots (IsKilling.rootSystem H) b →₀ ℕ)
      (v : DeformedVerma b F μF),
      (n.sum fun α k ↦ k * (b.height α.1).toNat) = d ∧ v ∈ N ∧ v ≠ 0 ∧
      ∀ h : H, ⁅(h : L), v⁆ = (μF h - algebraMap K F (pbwWeightShift b n h)) • v
  have hP : ∃ d, P d := by obtain ⟨n₀, v₀, h1, h2, h3⟩ := hex_wt; exact ⟨_, n₀, v₀, rfl, h1, h2, h3⟩
  let d₀ := Nat.find hP
  obtain ⟨n₀, v₀, hd₀, hv₀N, hv₀ne, hwt₀⟩ := Nat.find_spec hP
  have hht_eq (n : posRoots (IsKilling.rootSystem H) b →₀ ℕ) :
      heightLinearMap (IsKilling.rootSystem H) b (pbwWeightShift b n) =
        ((n.sum fun α k ↦ k * (b.height α.1).toNat : ℕ) : K) := by
    rw [pbwWeightShift, map_finsuppSum, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hpos : 0 < b.height α.1 := (mem_posRoots _ b _).mp α.2
    rw [map_nsmul, heightLinearMap_root, nsmul_eq_mul, Nat.cast_mul]
    congr 1
    exact_mod_cast (Int.natCast_toNat_eq_self.mpr (le_of_lt hpos)).symm
  refine ⟨pbwWeightShift b n₀, v₀, pbwWeightShift_mem_posRootCone b n₀, hv₀N, hv₀ne, hwt₀, ?_⟩
  let stab : LieSubalgebra K L :=
    { carrier := {x | ⁅x, v₀⁆ = 0}
      add_mem' := fun {x y} hx hy ↦ by
        change ⁅x + y, v₀⁆ = 0; rw [add_lie, show ⁅x, v₀⁆ = 0 from hx,
          show ⁅y, v₀⁆ = 0 from hy, add_zero]
      zero_mem' := by change ⁅(0 : L), v₀⁆ = 0; exact zero_lie v₀
      smul_mem' := fun c {x} hx ↦ by
        change ⁅c • x, v₀⁆ = 0; rw [smul_lie, show ⁅x, v₀⁆ = 0 from hx, smul_zero]
      lie_mem' := fun {x y} hx hy ↦ by
        change ⁅⁅x, y⁆, v₀⁆ = 0
        rw [lie_lie, show ⁅x, v₀⁆ = 0 from hx, show ⁅y, v₀⁆ = 0 from hy,
          lie_zero, lie_zero, sub_self] }
  have hpos_le : positiveNilradical H b ≤ stab := by
    rw [positiveNilradical_le_iff]
    intro α hα x hx
    change ⁅x, v₀⁆ = 0
    by_contra hxz
    have hxv_wt (h : H) : ⁅(h : L), ⁅x, v₀⁆⁆ =
        (μF h - algebraMap K F ((pbwWeightShift b n₀ - (IsKilling.rootSystem H).root α) h)) •
          ⁅x, v₀⁆ := by
      rw [leibniz_lie, show ⁅(h : L), x⁆ = ((IsKilling.rootSystem H).root α) h • x from
          IsKilling.lie_eq_smul_of_mem_rootSpace hx h, smul_lie, hwt₀ h,
        deformedVerma_lie_smul, ← algebraMap_smul F (((IsKilling.rootSystem H).root α) h),
        ← add_smul]
      congr 1; simp only [LinearMap.sub_apply, map_sub]; ring
    obtain ⟨n₁, hn₁⟩ : ∃ n₁, B.repr ⁅x, v₀⁆ n₁ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hxz (B.repr.injective (by ext n; simpa using hall n))
    have hshift : pbwWeightShift b n₁ = pbwWeightShift b n₀ - (IsKilling.rootSystem H).root α := by
      by_contra hne; exact hn₁ (repr_deformedVermaBasis_eq_zero_of_ne b F μF hxv_wt hne)
    have hlt : (n₁.sum fun β k ↦ k * (b.height β.1).toNat) < d₀ := by
      have h1 := congrArg (heightLinearMap (IsKilling.rootSystem H) b) hshift
      rw [map_sub, hht_eq, hht_eq, hd₀, heightLinearMap_root] at h1
      have hposα : 0 < b.height α := (mem_posRoots _ b _).mp hα
      have hz : ((n₁.sum fun β k ↦ k * (b.height β.1).toNat : ℕ) : ℤ) = (d₀ : ℤ) - b.height α := by
        exact_mod_cast h1
      omega
    exact Nat.find_min hP hlt ⟨n₁, ⁅x, v₀⁆, rfl,
      by rw [deformedVerma_lie_def]; exact N.smul_mem _ hv₀N, hxz,
      fun h ↦ by rw [hshift]; exact hxv_wt h⟩
  exact fun x hx ↦ hpos_le hx

/-- **Casimir vanishing for singular vectors**: if `DeformedVerma b F μF` over a field `F` has a
nonzero singular vector of weight `μF - γ`, then `2 μF(h_γ) + ⟨2ρ - γ, γ⟩ = 0`. -/
theorem casimir_eq_zero_of_singular_vector {F : Type u} [Field F] [Algebra K F]
    {μF : H →ₗ[K] F} {γ : Dual K H} {v : DeformedVerma b F μF} (hv : v ≠ 0)
    (hwt : ∀ h : H, ⁅(h : L), v⁆ = (μF h - algebraMap K F (γ h)) • v)
    (hpos : ∀ x ∈ positiveNilradical H b, ⁅x, v⁆ = 0) :
    (2 : F) * μF ((IsKilling.cartanEquivDual H).symm γ) +
      algebraMap K F (invForm ((2 : K) • weylVector (IsKilling.rootSystem H) b - γ) γ) = 0 := by
  let μ' : H →ₗ[K] F := μF - (Algebra.linearMap K F).comp γ
  obtain ⟨φ, hφ, -⟩ := existsUnique_deformedVermaHom b F μ' v
    (fun h ↦ by
      rw [← deformedVerma_lie_def, hwt h, ← algebraMap_smul (F ⊗[K] U),
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]; rfl)
    (fun x hx ↦ by rw [← deformedVerma_lie_def]; exact hpos x hx)
  have h1 := center_smul_deformedVerma b F μF (casimirCenter K L) v
  have h2 : ((1 : F) ⊗ₜ[K] (casimirCenter K L : U)) • v =
      deformedCentralCharacter b F μ' (casimirCenter K L) • v := by
    rw [← hφ, ← φ.map_smul, center_smul_deformedVerma, map_smul_algebra_deformedVermaHom]
  have hchar : deformedCentralCharacter b F μF (casimirCenter K L) =
      deformedCentralCharacter b F μ' (casimirCenter K L) :=
    smul_left_injective F hv (h1.symm.trans h2)
  rw [← deformedCentralCharacter_casimir_sub b F μF γ, hchar, sub_self]

end GeneralDeformedVerma

end LieModule
