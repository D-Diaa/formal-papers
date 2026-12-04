module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.Category.GradedModuleCat.Coproducts.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Head
public import TauCeti.Algebra.Category.GradedModuleCat.Ideal
public import TauCeti.Algebra.CentralSimple.Bimodule
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.Algebra.Module.GradedModule.Opposite
public import TauCeti.LinearAlgebra.Graded.ExtendByZero
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.GradedSimple
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.PathsInto
public import TauCeti.RingTheory.GradedAlgebra.Trivial

/-! # Twisted Calabi–Yau Algebras, Graded Dualization, Standardness, and Balanced 2-tCY Quivers
Foundational homological theory for twisted (graded) Calabi–Yau algebras, graded projective summand
dualization, minimal deleted 2-tCY and 3-tCY graded projective resolutions, the (Lean with standard
axioms) 3-tCY
standardness theorem, and the (under standard Lean axioms) balanced-quiver criterion for 2-tCY
algebras.

## Main declarations
- `TauCeti.envelopingSwap`, `TauCeti.envelopingRightMulEnd`, `TauCeti.envelopingExtModule`,
  `TauCeti.HasFiniteFGProjectiveResolution`, `TauCeti.twistedBimodule`,
  `TauCeti.IsTwistedCalabiYau`, `TauCeti.IsGradedAlgEquiv`, `TauCeti.IsTwistedGradedCY`.
- `TauCeti.oppositeGrading`, `TauCeti.gradedProjSummand`, `TauCeti.gradedRightProjSummand`,
  `TauCeti.gradedLeftMatrixHom`, `TauCeti.gradedRightMatrixHom`,
  `TauCeti.gradedProjSummandHomRegularEquiv`, `TauCeti.gradedDirectSumDualEquiv`,
  `TauCeti.gradedDirectSumDualEquiv_comp_gradedLeftMatrixHom`.
- `TauCeti.HasDeletedThreeTCYResln`, `TauCeti.HasDeletedRightThreeTCYResln`,
  `TauCeti.HasDeletedTwoTCYResln`, `TauCeti.HasDeletedRightTwoTCYResln`.
- `TauCeti.exists_invertible_scalar_matrices_of_deletedRightThreeTCYResln`,
  `TauCeti.exists_invertible_scalar_matrix_canonical_of_deletedRightThreeTCYResln`.
- `TauCeti.IsBalancedQuiver`, `TauCeti.isBalancedQuiver_of_deletedTwoTCYResln`.
- `TauCeti.isTwistedCalabiYau_zero_self`, `TauCeti.hasDeletedTwoTCYResln_mvPolynomial_fin_two`,
  `TauCeti.not_hasDeletedTwoTCYResln_arrowQuiver`. -/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MulOpposite
open scoped TensorProduct DirectSum Pointwise

namespace TauCeti

/-! ### Twisted Calabi–Yau Algebras -/

section TwistedCY
universe uk uA
variable (k : Type uk) (A : Type uA) [CommRing k] [Ring A] [Algebra k A]

/-- Canonical `k`-algebra map `Aᵉ →ₐ[k] (Aᵉ)ᵐᵒᵖ` sending `b ⊗ₜ op a ↦ op (a ⊗ₜ op b)`. -/
noncomputable def envelopingSwap : (A ⊗[k] Aᵐᵒᵖ) →ₐ[k] (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ :=
  Algebra.TensorProduct.lift
    { toFun := fun b ↦ op ((1 : A) ⊗ₜ[k] op b)
      map_one' := by simp [Algebra.TensorProduct.one_def]
      map_mul' := fun _ _ ↦ by rw [← op_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← op_mul]
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [TensorProduct.tmul_add]
      commutes' := fun c ↦ by
        change op ((1 : A) ⊗ₜ[k] op (algebraMap k A c)) = op (algebraMap k (A ⊗[k] Aᵐᵒᵖ) c)
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one, op_smul,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', op_one] }
    { toFun := fun a ↦ op (a.unop ⊗ₜ[k] (1 : Aᵐᵒᵖ))
      map_one' := by simp [Algebra.TensorProduct.one_def]
      map_mul' := fun _ _ ↦ by rw [← op_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, unop_mul]
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [TensorProduct.add_tmul]
      commutes' := fun c ↦ by
        change op (algebraMap k A c ⊗ₜ[k] (1 : Aᵐᵒᵖ)) = op (algebraMap k (A ⊗[k] Aᵐᵒᵖ) c)
        rw [Algebra.TensorProduct.algebraMap_apply] }
    (fun _ _ ↦ by
      rw [Commute, SemiconjBy]
      simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ← op_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one])

@[simp, grind =] theorem envelopingSwap_tmul (b : A) (a : Aᵐᵒᵖ) :
    envelopingSwap k A (b ⊗ₜ[k] a) = op (a.unop ⊗ₜ[k] op b) := by
  rw [envelopingSwap, Algebra.TensorProduct.lift_tmul]
  simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ← op_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Left `Aᵉ`-endomorphism of `Aᵉ` given by right multiplication via `envelopingSwap`. -/
noncomputable def envelopingRightMulEnd (r : A ⊗[k] Aᵐᵒᵖ) :
    ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (A ⊗[k] Aᵐᵒᵖ) ⟶ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (A ⊗[k] Aᵐᵒᵖ) :=
  ModuleCat.ofHom
    { toFun := fun w ↦ w * (envelopingSwap k A r).unop
      map_add' := fun w₁ w₂ ↦ add_mul w₁ w₂ _
      map_smul' := fun _ _ ↦ by simp only [smul_eq_mul, RingHom.id_apply, mul_assoc] }

@[simp, grind =] theorem envelopingRightMulEnd_apply (r w : A ⊗[k] Aᵐᵒᵖ) :
    (envelopingRightMulEnd k A r).hom w = w * (envelopingSwap k A r).unop := (rfl)
@[simp] theorem envelopingRightMulEnd_one :
    envelopingRightMulEnd k A 1 = 𝟙 (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (A ⊗[k] Aᵐᵒᵖ)) :=
  ModuleCat.hom_ext <| LinearMap.ext fun w ↦ by
    change w * (envelopingSwap k A 1).unop = w; rw [map_one, unop_one, mul_one]
@[simp] theorem envelopingRightMulEnd_zero : envelopingRightMulEnd k A 0 = 0 :=
  ModuleCat.hom_ext <| LinearMap.ext fun w ↦ by
    change w * (envelopingSwap k A 0).unop = 0; rw [map_zero, MulOpposite.unop_zero, mul_zero]
theorem envelopingRightMulEnd_add (r₁ r₂ : A ⊗[k] Aᵐᵒᵖ) :
    envelopingRightMulEnd k A (r₁ + r₂) =
      envelopingRightMulEnd k A r₁ + envelopingRightMulEnd k A r₂ :=
  ModuleCat.hom_ext <| LinearMap.ext fun w ↦ by
    change w * (envelopingSwap k A (r₁ + r₂)).unop =
      w * (envelopingSwap k A r₁).unop + w * (envelopingSwap k A r₂).unop
    rw [map_add, MulOpposite.unop_add, mul_add]
theorem envelopingRightMulEnd_mul (r₁ r₂ : A ⊗[k] Aᵐᵒᵖ) :
    envelopingRightMulEnd k A (r₁ * r₂) =
      envelopingRightMulEnd k A r₂ ≫ envelopingRightMulEnd k A r₁ :=
  ModuleCat.hom_ext <| LinearMap.ext fun w ↦ by
    change w * (envelopingSwap k A (r₁ * r₂)).unop =
      (w * (envelopingSwap k A r₂).unop) * (envelopingSwap k A r₁).unop
    rw [map_mul, unop_mul, mul_assoc]

/-- The underlying `Ext` carrier of `TauCeti.envelopingExtModule`. -/
abbrev EnvelopingExtCarrier (i : ℕ) : Type uA :=
  Ext.{uA} (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (Bimodule (AlgHom.id k A)))
    (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (A ⊗[k] Aᵐᵒᵖ)) i

/-- `Ext^i_{Aᵉ}(A, Aᵉ)` equipped with the inner left `Aᵉ`-action via `envelopingSwap`. -/
@[expose] noncomputable def envelopingExtModule (i : ℕ) : ModuleCat.{uA} (A ⊗[k] Aᵐᵒᵖ) where
  carrier := EnvelopingExtCarrier k A i
  isAddCommGroup := inferInstance
  isModule :=
    { smul := fun r α ↦ α.comp (Ext.mk₀ (envelopingRightMulEnd k A r)) (add_zero i)
      one_smul := fun α ↦ by change α.comp _ _ = α; rw [envelopingRightMulEnd_one, Ext.comp_mk₀_id]
      mul_smul := fun _ _ α ↦ by
        change α.comp _ _ = (α.comp _ _).comp _ _
        rw [envelopingRightMulEnd_mul, ← Ext.mk₀_comp_mk₀,
          Ext.comp_assoc _ _ _ (add_zero i) (zero_add 0) (add_zero i)]
      smul_zero := fun r ↦ Ext.zero_comp (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (Bimodule (AlgHom.id k A))) i
        (Ext.mk₀ (envelopingRightMulEnd k A r)) i (add_zero i)
      smul_add := fun r α β ↦ Ext.add_comp α β (Ext.mk₀ (envelopingRightMulEnd k A r)) (add_zero i)
      add_smul := fun r₁ r₂ α ↦ by
        change α.comp _ _ = α.comp _ _ + α.comp _ _
        rw [envelopingRightMulEnd_add, Ext.mk₀_add (envelopingRightMulEnd k A r₁)
          (envelopingRightMulEnd k A r₂), Ext.comp_add α]
      zero_smul := fun α ↦ by
        change α.comp _ _ = 0; rw [envelopingRightMulEnd_zero, Ext.mk₀_zero, Ext.comp_zero α] }

/-- Canonical additive equivalence `envelopingExtModule k A i ≃+ EnvelopingExtCarrier k A i`. -/
@[expose] noncomputable def envelopingExtAddEquiv (i : ℕ) :
    envelopingExtModule k A i ≃+ EnvelopingExtCarrier k A i := AddEquiv.refl _
@[simp, grind =] theorem envelopingExtAddEquiv_smul (i : ℕ) (r : A ⊗[k] Aᵐᵒᵖ)
    (α : envelopingExtModule k A i) :
    envelopingExtAddEquiv k A i (r • α) =
      (envelopingExtAddEquiv k A i α).comp (Ext.mk₀ (envelopingRightMulEnd k A r)) (add_zero i) :=
  (rfl)

/-- Homological smoothness: `A` admits a finite projective resolution by fg projective
`Aᵉ`-modules. -/
def HasFiniteFGProjectiveResolution : Prop :=
  ∃ (P : ProjectiveResolution (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (Bimodule (AlgHom.id k A)))) (N : ℕ),
    (∀ n, Module.Finite (A ⊗[k] Aᵐᵒᵖ) (P.complex.X n)) ∧
    (∀ n, N ≤ n → Subsingleton (P.complex.X n))
theorem hasFiniteFGProjectiveResolution_def :
    HasFiniteFGProjectiveResolution k A ↔
      ∃ (P : ProjectiveResolution (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (Bimodule (AlgHom.id k A)))) (N : ℕ),
        (∀ n, Module.Finite (A ⊗[k] Aᵐᵒᵖ) (P.complex.X n)) ∧
        (∀ n, N ≤ n → Subsingleton (P.complex.X n)) := Iff.rfl

variable {k A}

/-- The twisted `(A, A)`-bimodule `{}^μ A^1` where `a ⊗ₜ op b` acts by `x ↦ μ a * x * b`. -/
abbrev twistedBimodule (μ : A ≃ₐ[k] A) : Type uA := Bimodule (μ : A →ₐ[k] A)

variable (k A) in
/-- **Twisted Calabi–Yau algebra of dimension `d`** with Nakayama automorphism `μ : A ≃ₐ[k] A`. -/
def IsTwistedCalabiYau (d : ℕ) (μ : A ≃ₐ[k] A) : Prop :=
  HasFiniteFGProjectiveResolution k A ∧
    (∀ i, i ≠ d → Subsingleton (envelopingExtModule k A i)) ∧
    Nonempty (envelopingExtModule k A d ≅ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (twistedBimodule μ))
theorem isTwistedCalabiYau_def (d : ℕ) (μ : A ≃ₐ[k] A) :
    IsTwistedCalabiYau k A d μ ↔ HasFiniteFGProjectiveResolution k A ∧
      (∀ i, i ≠ d → Subsingleton (envelopingExtModule k A i)) ∧
      Nonempty (envelopingExtModule k A d ≅ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (twistedBimodule μ)) :=
  Iff.rfl
@[grind =] theorem isTwistedCalabiYau_iff (d : ℕ) (μ : A ≃ₐ[k] A) :
    IsTwistedCalabiYau k A d μ ↔ HasFiniteFGProjectiveResolution k A ∧
      (∀ i, i ≠ d → Subsingleton (envelopingExtModule k A i)) ∧
      Nonempty (envelopingExtModule k A d ≅ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (twistedBimodule μ)) :=
  Iff.rfl

/-- A `k`-algebra automorphism `μ : A ≃ₐ[k] A` is **graded** for `𝒜` if `μ(𝒜 p) ⊆ 𝒜 p`. -/
def IsGradedAlgEquiv (𝒜 : ℤ → Submodule k A) (μ : A ≃ₐ[k] A) : Prop :=
  ∀ (p : ℤ) {x : A}, x ∈ 𝒜 p → μ x ∈ 𝒜 p
theorem isGradedAlgEquiv_def (𝒜 : ℤ → Submodule k A) (μ : A ≃ₐ[k] A) :
    IsGradedAlgEquiv 𝒜 μ ↔ ∀ (p : ℤ) {x : A}, x ∈ 𝒜 p → μ x ∈ 𝒜 p := Iff.rfl
@[simp] theorem isGradedAlgEquiv_refl (𝒜 : ℤ → Submodule k A) :
    IsGradedAlgEquiv 𝒜 (AlgEquiv.refl : A ≃ₐ[k] A) := fun _ _ hx ↦ hx
theorem IsGradedAlgEquiv.trans {𝒜 : ℤ → Submodule k A} {μ₁ μ₂ : A ≃ₐ[k] A}
    (h₁ : IsGradedAlgEquiv 𝒜 μ₁) (h₂ : IsGradedAlgEquiv 𝒜 μ₂) :
    IsGradedAlgEquiv 𝒜 (μ₁.trans μ₂) := fun p _ hx ↦ h₂ p (h₁ p hx)

/-- Over a `ℤ`-graded algebra `𝒜`, a graded algebra automorphism reflects homogeneous pieces. -/
theorem IsGradedAlgEquiv.map_mem_iff {𝒜 : ℤ → Submodule k A} [DirectSum.Decomposition 𝒜]
    {μ : A ≃ₐ[k] A} (hμ : IsGradedAlgEquiv 𝒜 μ) (p : ℤ) (x : A) : μ x ∈ 𝒜 p ↔ x ∈ 𝒜 p := by
  refine ⟨fun hmx ↦ ?_, hμ p⟩
  classical
  let d := DirectSum.decompose 𝒜 x
  have hdec : ∀ q, q ≠ p → (d q : A) = 0 := fun q hqp ↦ μ.injective <| by
    rw [map_zero]
    have hc : (DirectSum.decompose 𝒜 (μ x) q : A) = 0 :=
      DirectSum.decompose_of_mem_ne 𝒜 hmx hqp.symm
    have hs : DirectSum.decompose 𝒜 (μ x) = ∑ r ∈ d.support, DirectSum.decompose 𝒜 (μ (d r)) := by
      change DirectSum.decomposeAddEquiv 𝒜 (μ x) =
        ∑ r ∈ d.support, DirectSum.decomposeAddEquiv 𝒜 (μ (d r : A))
      rw [← map_sum, ← map_sum, DirectSum.sum_support_decompose 𝒜 x]
    rw [hs, DirectSum.sum_apply, Submodule.coe_sum] at hc
    by_cases hq : q ∈ d.support
    · rw [Finset.sum_eq_single q (fun r _ hrq ↦ DirectSum.decompose_of_mem_ne 𝒜 (hμ r (d r).2) hrq)
        (fun h ↦ absurd hq h), DirectSum.decompose_of_mem_same 𝒜 (hμ q (d q).2)] at hc
      exact hc
    · rw [DFinsupp.notMem_support_iff.mp hq, ZeroMemClass.coe_zero, map_zero]
  have hx_eq : x = (d p : A) := by
    rw [← DirectSum.sum_support_decompose 𝒜 x]
    by_cases hp : p ∈ d.support
    · exact Finset.sum_eq_single p (fun q _ hqp ↦ hdec q hqp) (fun h ↦ absurd hp h)
    · rw [DFinsupp.notMem_support_iff.mp hp, ZeroMemClass.coe_zero]
      exact Finset.sum_eq_zero fun q hq ↦ hdec q fun h ↦ hp (h ▸ hq)
  exact hx_eq ▸ (d p).2

theorem IsGradedAlgEquiv.symm {𝒜 : ℤ → Submodule k A} [DirectSum.Decomposition 𝒜]
    {μ : A ≃ₐ[k] A} (hμ : IsGradedAlgEquiv 𝒜 μ) : IsGradedAlgEquiv 𝒜 μ.symm :=
  fun p x hx ↦ (hμ.map_mem_iff p (μ.symm x)).1 (by simpa using hx)

/-- **Twisted graded Calabi–Yau algebra of dimension `d`** with graded Nakayama automorphism `μ`. -/
def IsTwistedGradedCY (d : ℕ) (𝒜 : ℤ → Submodule k A) (μ : A ≃ₐ[k] A) : Prop :=
  IsTwistedCalabiYau k A d μ ∧ IsGradedAlgEquiv 𝒜 μ
theorem isTwistedGradedCY_def (d : ℕ) (𝒜 : ℤ → Submodule k A) (μ : A ≃ₐ[k] A) :
    IsTwistedGradedCY d 𝒜 μ ↔ IsTwistedCalabiYau k A d μ ∧ IsGradedAlgEquiv 𝒜 μ := Iff.rfl
@[grind =] theorem isTwistedGradedCY_iff (d : ℕ) (𝒜 : ℤ → Submodule k A) (μ : A ≃ₐ[k] A) :
    IsTwistedGradedCY d 𝒜 μ ↔ IsTwistedCalabiYau k A d μ ∧ IsGradedAlgEquiv 𝒜 μ := Iff.rfl
end TwistedCY

/-! ### Graded Projective Summands, Matrix Maps, and Dualization -/

section GradedDualization

universe uk uA

private lemma directSum_symm_apply {R : Type*} [Semiring R] {ι : Type*} [Fintype ι]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (f : ∀ i, M i) (i : ι) :
    ((DirectSum.linearEquivFunOnFintype R ι M).symm f) i = f i := by
  classical
  simpa [DirectSum.linearEquivFunOnFintype_apply] using
    congrFun ((DirectSum.linearEquivFunOnFintype R ι M).apply_symm_apply f) i

private lemma op_sum_mul_unop {A : Type*} [Ring A] {ι : Type*} [Fintype ι]
    (f : ι → A) (g : ι → Aᵐᵒᵖ) : (∑ i : ι, g i * op (f i)) = op (∑ i : ι, f i * (g i).unop) := by
  have hop : op (∑ i : ι, f i * (g i).unop) = ∑ i : ι, op (f i * (g i).unop) :=
    map_sum (opAddEquiv (α := A)) _ Finset.univ
  rw [hop]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← op_unop (g i), ← op_mul, unop_op]

section GenericSpanMaps
variable {k : Type uk} {R : Type uA} [CommRing k] [Ring R] [Algebra k R]
variable {ℬ : ℤ → Submodule k R} [GradedAlgebra ℬ]

private noncomputable abbrev spObj {e : R} (he : e ∈ ℬ 0) : GradedModuleCat.{uA} ℬ :=
  GradedModuleCat.ofIdeal ℬ (Ideal.span {e}) (Ideal.isHomogeneous_span_singleton ℬ ⟨0, he⟩)

private noncomputable def spanEntryMap {e₁ e₂ : R} (a : R) (ha : a * e₂ = a) :
    (Ideal.span {e₁} : Ideal R) →ₗ[R] (Ideal.span {e₂} : Ideal R) :=
  LinearMap.codRestrict (Ideal.span {e₂})
    ((LinearMap.toSpanSingleton R R a).comp (Ideal.span {e₁}).subtype) fun x ↦
      Ideal.mem_span_singleton'.2 ⟨(x : R) * a, by
        change (x : R) * a * e₂ = (x : R) • a; rw [mul_assoc, ha, smul_eq_mul]⟩

private lemma coe_spanEntryMap {e₁ e₂ : R} (a : R) (ha : a * e₂ = a)
    (x : (Ideal.span {e₁} : Ideal R)) : (spanEntryMap a ha x : R) = (x : R) * a := by
  simp [spanEntryMap, smul_eq_mul]

private lemma spanEntryMap_mem {e₁ e₂ : R} (he₁ : e₁ ∈ ℬ 0) (he₂ : e₂ ∈ ℬ 0) {m₁ m₂ p : ℤ}
    {a : R} (ha_r : a * e₂ = a) (ha_d : a ∈ ℬ (m₁ - m₂))
    {x : (spObj he₁).shiftObj m₁} (hx : x ∈ ((spObj he₁).shiftObj m₁).grading.piece p) :
    spanEntryMap a ha_r x ∈ ((spObj he₂).shiftObj m₂).grading.piece p := by
  rw [GradedModuleCat.mem_shiftObj_piece_iff, GradedModuleCat.mem_ofIdeal_piece_iff] at hx ⊢
  rw [coe_spanEntryMap]
  have hmul := SetLike.GradedMul.mul_mem hx ha_d
  rwa [show (p - m₁) + (m₁ - m₂) = p - m₂ by omega] at hmul

variable {Q I J : Type} [Fintype I] [Fintype J] {e : Q → R} (he₀ : ∀ q, e q ∈ ℬ 0)

private noncomputable def spanMatrixHom (u : J → Q) (w : I → Q) (m₁ m₂ : ℤ) (M : Matrix J I R)
    (hM_r : ∀ j i, M j i * e (w i) = M j i) (hM_d : ∀ j i, M j i ∈ ℬ (m₁ - m₂)) :
    GradedModuleCat.directSumObj (fun j : J ↦ (spObj (he₀ (u j))).shiftObj m₁) ⟶
      GradedModuleCat.directSumObj (fun i : I ↦ (spObj (he₀ (w i))).shiftObj m₂) := by
  classical
  let MI : I → Type uA := fun i ↦ (Ideal.span {e (w i)} : Ideal R)
  refine GradedModuleCat.ofHom
    (DirectSum.toModule R J _ fun j ↦
      (DirectSum.linearEquivFunOnFintype R I MI).symm.toLinearMap.comp
        (LinearMap.pi fun i ↦ spanEntryMap (M j i) (hM_r j i)))
    (TauCeti.LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
      rw [add_zero]
      refine InternalGrading.toModule_mem_of_mem_directSumPiece _ _ _ (fun j y hy ↦ ?_)
        (by simpa only [InternalGrading.directSum_piece] using hx)
      rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff]; intro i
      change ((DirectSum.linearEquivFunOnFintype R I MI).symm _ i) ∈ _
      rw [directSum_symm_apply]
      exact spanEntryMap_mem (he₀ (u j)) (he₀ (w i)) (hM_r j i) (hM_d j i) hy)

private theorem coe_spanMatrixHom_apply (u : J → Q) (w : I → Q) (m₁ m₂ : ℤ) (M : Matrix J I R)
    (hM_r : ∀ j i, M j i * e (w i) = M j i) (hM_d : ∀ j i, M j i ∈ ℬ (m₁ - m₂)) (x) (i : I) :
    (((spanMatrixHom he₀ u w m₁ m₂ M hM_r hM_d).hom x i : Ideal.span {e (w i)}) : R) =
      ∑ j : J, ((x j : Ideal.span {e (u j)}) : R) * M j i := by
  classical
  let MI : I → Type uA := fun i ↦ (Ideal.span {e (w i)} : Ideal R)
  let MJ : J → Type uA := fun j ↦ (Ideal.span {e (u j)} : Ideal R)
  conv_lhs => rw [← DirectSum.sum_univ_of x]
  rw [map_sum, DirectSum.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (((DirectSum.toModule R J (⨁ i, MI i)
    (fun j' ↦ (DirectSum.linearEquivFunOnFintype R I MI).symm.toLinearMap.comp
      (LinearMap.pi fun i' ↦ spanEntryMap (M j' i') (hM_r j' i')))
    (DirectSum.lof R J MJ j (x j))) i : MI i) : R) = _
  rw [DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe, directSum_symm_apply]
  exact coe_spanEntryMap (M j i) (hM_r j i) (x j)

private noncomputable def spanRowHom (v : Q) (s : J → Q) (m₁ m₂ : ℤ) (y : J → R)
    (hy_r : ∀ j, y j * e (s j) = y j) (hy_d : ∀ j, y j ∈ ℬ (m₁ - m₂)) :
    (spObj (he₀ v)).shiftObj m₁ ⟶
      GradedModuleCat.directSumObj (fun j : J ↦ (spObj (he₀ (s j))).shiftObj m₂) := by
  classical
  refine GradedModuleCat.ofHom ((DirectSum.linearEquivFunOnFintype R J
      (fun j ↦ (Ideal.span {e (s j)} : Ideal R))).symm.toLinearMap.comp
      (LinearMap.pi fun j ↦ spanEntryMap (y j) (hy_r j)))
    (TauCeti.LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
      rw [add_zero, InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff]
      intro j; dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [directSum_symm_apply]; exact spanEntryMap_mem (he₀ v) (he₀ (s j)) (hy_r j) (hy_d j) hx)

private theorem coe_spanRowHom_apply (v : Q) (s : J → Q) (m₁ m₂ : ℤ) (y : J → R)
    (hy_r : ∀ j, y j * e (s j) = y j) (hy_d : ∀ j, y j ∈ ℬ (m₁ - m₂)) (x) (j : J) :
    (((spanRowHom he₀ v s m₁ m₂ y hy_r hy_d).hom x j : Ideal.span {e (s j)}) : R) =
      (x : R) * y j := by
  classical
  let MJ : J → Type uA := fun j ↦ (Ideal.span {e (s j)} : Ideal R)
  change ((((DirectSum.linearEquivFunOnFintype R J MJ).symm
    (fun j' ↦ spanEntryMap (y j') (hy_r j') x)) j : MJ j) : R) = _
  rw [directSum_symm_apply, coe_spanEntryMap]

private noncomputable def spanColHom₀ (t : I → Q) (v : Q) (m₁ : ℤ) (z : I → R)
    (hz_r : ∀ i, z i * e v = z i) (hz_d : ∀ i, z i ∈ ℬ m₁) :
    GradedModuleCat.directSumObj (fun i : I ↦ (spObj (he₀ (t i))).shiftObj m₁) ⟶ spObj (he₀ v) := by
  classical
  refine GradedModuleCat.ofHom (DirectSum.toModule R I _ fun i ↦ spanEntryMap (z i) (hz_r i))
    (TauCeti.LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
      rw [add_zero]
      refine InternalGrading.toModule_mem_of_mem_directSumPiece _ _ _ (fun i y hy ↦ ?_)
        (by simpa only [InternalGrading.directSum_piece] using hx)
      have h := spanEntryMap_mem (he₀ (t i)) (he₀ v) (m₂ := 0) (hz_r i) (by simpa using hz_d i) hy
      rwa [GradedModuleCat.mem_shiftObj_piece_iff, sub_zero] at h)

private theorem coe_spanColHom₀_apply (t : I → Q) (v : Q) (m₁ : ℤ) (z : I → R)
    (hz_r : ∀ i, z i * e v = z i) (hz_d : ∀ i, z i ∈ ℬ m₁) (x) :
    (((spanColHom₀ he₀ t v m₁ z hz_r hz_d).hom x : Ideal.span {e v}) : R) =
      ∑ i : I, ((x i : Ideal.span {e (t i)}) : R) * z i := by
  classical
  let MI : I → Type uA := fun i ↦ (Ideal.span {e (t i)} : Ideal R)
  conv_lhs => rw [← DirectSum.sum_univ_of x]
  rw [map_sum, Submodule.coe_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ((DirectSum.toModule R I (Ideal.span {e v}) _
    (DirectSum.lof R I MI i (x i)) : Ideal.span {e v}) : R) = _
  rw [DirectSum.toModule_lof, coe_spanEntryMap]
end GenericSpanMaps

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
variable (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]

/-- The opposite `ℤ`-grading on `Aᵐᵒᵖ` induced by `𝒜`. -/
noncomputable abbrev oppositeGrading : ℤ → Submodule k Aᵐᵒᵖ :=
  (InternalGrading.ofDecomposition 𝒜).opposite.piece

noncomputable instance instGradedAlgebraOppositeGrading : GradedAlgebra (oppositeGrading 𝒜) :=
  let _ : SetLike.GradedMonoid (InternalGrading.ofDecomposition 𝒜).piece :=
    { one_mem := by rw [InternalGrading.ofDecomposition_piece]; exact SetLike.GradedOne.one_mem
      mul_mem := fun {_ _} _ _ ha hb ↦ by
        rw [InternalGrading.ofDecomposition_piece] at ha hb ⊢
        exact SetLike.GradedMul.mul_mem ha hb }
  InternalGrading.oppositeGradedAlgebra (InternalGrading.ofDecomposition 𝒜)

@[grind =]
theorem mem_oppositeGrading_iff (p : ℤ) (x : Aᵐᵒᵖ) : x ∈ oppositeGrading 𝒜 p ↔ x.unop ∈ 𝒜 p := by
  rw [(InternalGrading.ofDecomposition 𝒜).mem_opposite_piece_iff,
    InternalGrading.ofDecomposition_piece]

/-- The graded left projective summand `A e` for `e ∈ 𝒜 0`. -/
noncomputable abbrev gradedProjSummand {e : A} (he₀ : e ∈ 𝒜 0) : GradedModuleCat.{uA} 𝒜 :=
  GradedModuleCat.ofIdeal 𝒜 (Ideal.span {e}) (Ideal.isHomogeneous_span_singleton 𝒜 ⟨0, he₀⟩)

/-- The graded right projective summand `e A` as the graded left `Aᵐᵒᵖ`-module `Aᵐᵒᵖ (op e)`. -/
noncomputable abbrev gradedRightProjSummand {e : A} (he₀ : e ∈ 𝒜 0) :
    GradedModuleCat.{uA} (oppositeGrading 𝒜) :=
  GradedModuleCat.ofIdeal (oppositeGrading 𝒜) (Ideal.span {op e})
    (Ideal.isHomogeneous_span_singleton (oppositeGrading 𝒜)
      ⟨0, (mem_oppositeGrading_iff 𝒜 0 (op e)).2 he₀⟩)

/-- Finite direct sum `⨁_i (A e_{u i}).shiftObj m`. -/
noncomputable abbrev gradedLeftProjSum {Q I : Type} {e : Q → A} (he₀ : ∀ q, e q ∈ 𝒜 0)
    (u : I → Q) (m : ℤ) : GradedModuleCat.{uA} 𝒜 :=
  GradedModuleCat.directSumObj fun i : I ↦ (gradedProjSummand 𝒜 (he₀ (u i))).shiftObj m

/-- Finite direct sum `⨁_i (e_{u i} A).shiftObj m`. -/
noncomputable abbrev gradedRightProjSum {Q I : Type} {e : Q → A} (he₀ : ∀ q, e q ∈ 𝒜 0)
    (u : I → Q) (m : ℤ) : GradedModuleCat.{uA} (oppositeGrading 𝒜) :=
  GradedModuleCat.directSumObj fun i : I ↦ (gradedRightProjSummand 𝒜 (he₀ (u i))).shiftObj m

variable {𝒜}

/-- **Single-summand graded `Hom_A(-, A)` dualizing equivalence:** degree-0 graded morphisms
`(A e).shiftObj m ⟶ A.shiftObj n` correspond `k`-linearly to `(e A)_{m - n}`. -/
noncomputable def gradedProjSummandHomRegularEquiv {e : A} (he : IsIdempotentElem e)
    (he₀ : e ∈ 𝒜 0) (m n : ℤ) :
    ((gradedProjSummand 𝒜 he₀).shiftObj m ⟶ (GradedModuleCat.regular (𝒜 := 𝒜)).shiftObj n) ≃ₗ[k]
      (gradedRightProjSummand 𝒜 he₀).grading.piece (m - n) where
  toFun φ :=
    ⟨⟨op (φ.hom (spanSingletonGenerator e)), Ideal.mem_span_singleton'.2
      ⟨op (φ.hom (spanSingletonGenerator e)), by
        have hfix : e * φ.hom (spanSingletonGenerator e) = φ.hom (spanSingletonGenerator e) := by
          simpa [smul_eq_mul] using congrArg φ.hom
            (by simpa using smul_spanSingletonGenerator he (spanSingletonGenerator e) :
              e • spanSingletonGenerator e = spanSingletonGenerator e)
        rw [← op_mul, hfix]⟩⟩, by
      rw [GradedModuleCat.mem_ofIdeal_piece_iff, mem_oppositeGrading_iff]
      have hgen : spanSingletonGenerator e ∈
          ((gradedProjSummand 𝒜 he₀).shiftObj m).grading.piece m := by
        rw [GradedModuleCat.mem_shiftObj_piece_iff, sub_self,
          GradedModuleCat.mem_ofIdeal_piece_iff]; simpa using he₀
      have hmap := GradedModuleCat.map_mem φ hgen
      rwa [GradedModuleCat.mem_shiftObj_piece_iff, InternalGrading.ofDecomposition_piece] at hmap⟩
  map_add' _ _ := Subtype.ext <| Subtype.ext <| by simp
  map_smul' _ _ := Subtype.ext <| Subtype.ext <| by simp
  invFun r :=
    GradedModuleCat.ofHom
      ((LinearMap.toSpanSingleton A A (r.1 : Aᵐᵒᵖ).unop).comp (Ideal.span {e}).subtype)
      (TauCeti.LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
        rw [GradedModuleCat.mem_shiftObj_piece_iff, GradedModuleCat.mem_ofIdeal_piece_iff] at hx
        rw [add_zero, GradedModuleCat.mem_shiftObj_piece_iff, InternalGrading.ofDecomposition_piece]
        have hr : (r.1 : Aᵐᵒᵖ).unop ∈ 𝒜 (m - n) := by
          have := r.2; rwa [GradedModuleCat.mem_ofIdeal_piece_iff, mem_oppositeGrading_iff] at this
        have hmul := SetLike.GradedMul.mul_mem hx hr
        rw [show (p - m) + (m - n) = p - n by omega] at hmul
        simpa [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul] using hmul)
  left_inv φ := GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    change (x : A) * φ.hom (spanSingletonGenerator e) = φ.hom x
    rw [← smul_eq_mul, ← map_smul, smul_spanSingletonGenerator he]
  right_inv r := Subtype.ext <| Subtype.ext <| by
    dsimp only; rw [LinearMap.comp_apply, Submodule.subtype_apply, coe_spanSingletonGenerator,
      LinearMap.toSpanSingleton_apply, smul_eq_mul]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 r.1.2
    rw [← ha, unop_mul, unop_op, ← mul_assoc, he.eq, op_mul, op_unop]

@[simp, grind =]
theorem coe_gradedProjSummandHomRegularEquiv_apply {e : A} (he : IsIdempotentElem e)
    (he₀ : e ∈ 𝒜 0) (m n : ℤ)
    (φ : (gradedProjSummand 𝒜 he₀).shiftObj m ⟶ (GradedModuleCat.regular (𝒜 := 𝒜)).shiftObj n) :
    ((gradedProjSummandHomRegularEquiv he he₀ m n φ : gradedRightProjSummand 𝒜 he₀) : Aᵐᵒᵖ) =
      op (φ.hom (spanSingletonGenerator e)) := (rfl)

@[simp, grind =]
theorem hom_gradedProjSummandHomRegularEquiv_symm_apply {e : A} (he : IsIdempotentElem e)
    (he₀ : e ∈ 𝒜 0) (m n : ℤ) (r : (gradedRightProjSummand 𝒜 he₀).grading.piece (m - n))
    (x : gradedProjSummand 𝒜 he₀) :
    ((gradedProjSummandHomRegularEquiv he he₀ m n).symm r).hom x =
      (x : A) * (r.1 : Aᵐᵒᵖ).unop := (rfl)

section MatrixMaps
variable {Q I J : Type} [Fintype I] [Fintype J] {e : Q → A} (he₀ : ∀ q, e q ∈ 𝒜 0)

private lemma op_he₀ (he₀ : ∀ q, e q ∈ 𝒜 0) : ∀ q, op (e q) ∈ oppositeGrading 𝒜 0 :=
  fun q ↦ (mem_oppositeGrading_iff 𝒜 0 (op (e q))).2 (he₀ q)

/-- Homogeneous right-multiplication matrix morphism `(x_j)_j ↦ (∑_j x_j * M j i)_i`. -/
noncomputable def gradedLeftMatrixHom (u : J → Q) (w : I → Q) (m₁ m₂ : ℤ) (M : Matrix J I A)
    (hM_r : ∀ j i, M j i * e (w i) = M j i) (hM_d : ∀ j i, M j i ∈ 𝒜 (m₁ - m₂)) :
    gradedLeftProjSum 𝒜 he₀ u m₁ ⟶ gradedLeftProjSum 𝒜 he₀ w m₂ :=
  spanMatrixHom he₀ u w m₁ m₂ M hM_r hM_d

@[simp, grind =]
theorem coe_gradedLeftMatrixHom_apply (u : J → Q) (w : I → Q) (m₁ m₂ : ℤ) (M : Matrix J I A)
    (hM_r : ∀ j i, M j i * e (w i) = M j i) (hM_d : ∀ j i, M j i ∈ 𝒜 (m₁ - m₂))
    (x : gradedLeftProjSum 𝒜 he₀ u m₁) (i : I) :
    (((gradedLeftMatrixHom he₀ u w m₁ m₂ M hM_r hM_d).hom x i : Ideal.span {e (w i)}) : A) =
      ∑ j : J, ((x j : Ideal.span {e (u j)}) : A) * M j i :=
  coe_spanMatrixHom_apply he₀ u w m₁ m₂ M hM_r hM_d x i

/-- Homogeneous left-multiplication matrix morphism `(op r_i)_i ↦ (op (∑_i M j i * r_i))_j`. -/
noncomputable def gradedRightMatrixHom (u : J → Q) (w : I → Q) (n₁ n₂ : ℤ) (M : Matrix J I A)
    (hM_l : ∀ j i, e (u j) * M j i = M j i) (hM_d : ∀ j i, M j i ∈ 𝒜 (n₁ - n₂)) :
    gradedRightProjSum 𝒜 he₀ w n₁ ⟶ gradedRightProjSum 𝒜 he₀ u n₂ :=
  spanMatrixHom (ℬ := oppositeGrading 𝒜) (e := fun q ↦ op (e q)) (op_he₀ he₀) w u n₁ n₂
    (M.transpose.map op)
    (fun i j ↦ by rw [Matrix.map_apply, Matrix.transpose_apply, ← op_mul, hM_l j i])
    (fun i j ↦ by
      rw [Matrix.map_apply, Matrix.transpose_apply, mem_oppositeGrading_iff]; exact hM_d j i)
@[simp, grind =] theorem coe_gradedRightMatrixHom_apply (u : J → Q) (w : I → Q) (n₁ n₂ : ℤ)
    (M : Matrix J I A) (hM_l : ∀ j i, e (u j) * M j i = M j i) (hM_d : ∀ j i, M j i ∈ 𝒜 (n₁ - n₂))
    (r : gradedRightProjSum 𝒜 he₀ w n₁) (j : J) :
    (((gradedRightMatrixHom he₀ u w n₁ n₂ M hM_l hM_d).hom r j :
        Ideal.span {op (e (u j))}) : Aᵐᵒᵖ) =
      op (∑ i : I, M j i * ((r i : Ideal.span {op (e (w i))}) : Aᵐᵒᵖ).unop) := by
  rw [gradedRightMatrixHom, coe_spanMatrixHom_apply]
  simp only [Matrix.map_apply, Matrix.transpose_apply]
  exact op_sum_mul_unop (fun i ↦ M j i) fun i ↦ (r i : Aᵐᵒᵖ)

/-- Right-multiplication row morphism `(A e_v).shiftObj m₁ ⟶ ⨁_j (A e_{s j}).shiftObj m₂`. -/
noncomputable def gradedLeftRowHom (v : Q) (s : J → Q) (m₁ m₂ : ℤ) (y : J → A)
    (hy_r : ∀ j, y j * e (s j) = y j) (hy_d : ∀ j, y j ∈ 𝒜 (m₁ - m₂)) :
    (gradedProjSummand 𝒜 (he₀ v)).shiftObj m₁ ⟶ gradedLeftProjSum 𝒜 he₀ s m₂ :=
  spanRowHom he₀ v s m₁ m₂ y hy_r hy_d
@[simp, grind =] theorem coe_gradedLeftRowHom_apply (v : Q) (s : J → Q) (m₁ m₂ : ℤ) (y : J → A)
    (hy_r : ∀ j, y j * e (s j) = y j) (hy_d : ∀ j, y j ∈ 𝒜 (m₁ - m₂))
    (x : (gradedProjSummand 𝒜 (he₀ v)).shiftObj m₁) (j : J) :
    (((gradedLeftRowHom he₀ v s m₁ m₂ y hy_r hy_d).hom x j : Ideal.span {e (s j)}) : A) =
      (x : A) * y j := coe_spanRowHom_apply he₀ v s m₁ m₂ y hy_r hy_d x j

/-- Right-multiplication column morphism `⨁_i (A e_{t i}).shiftObj m₁ ⟶ A e_v`. -/
noncomputable def gradedLeftColHom₀ (t : I → Q) (v : Q) (m₁ : ℤ) (x_arr : I → A)
    (hx_r : ∀ i, x_arr i * e v = x_arr i) (hx_d : ∀ i, x_arr i ∈ 𝒜 m₁) :
    gradedLeftProjSum 𝒜 he₀ t m₁ ⟶ gradedProjSummand 𝒜 (he₀ v) :=
  spanColHom₀ he₀ t v m₁ x_arr hx_r hx_d
@[simp, grind =] theorem coe_gradedLeftColHom₀_apply (t : I → Q) (v : Q) (m₁ : ℤ) (x_arr : I → A)
    (hx_r : ∀ i, x_arr i * e v = x_arr i) (hx_d : ∀ i, x_arr i ∈ 𝒜 m₁)
    (x : gradedLeftProjSum 𝒜 he₀ t m₁) :
    (((gradedLeftColHom₀ he₀ t v m₁ x_arr hx_r hx_d).hom x : Ideal.span {e v}) : A) =
      ∑ i : I, ((x i : Ideal.span {e (t i)}) : A) * x_arr i :=
  coe_spanColHom₀_apply he₀ t v m₁ x_arr hx_r hx_d x

/-- Left-multiplication column morphism `(e_v A).shiftObj n₁ ⟶ ⨁_ℓ (e_{t ℓ} A).shiftObj n₂`. -/
noncomputable def gradedRightColHom (v : Q) (t : J → Q) (n₁ n₂ : ℤ) (w : J → A)
    (hw_l : ∀ ℓ, e (t ℓ) * w ℓ = w ℓ) (hw_d : ∀ ℓ, w ℓ ∈ 𝒜 (n₁ - n₂)) :
    (gradedRightProjSummand 𝒜 (he₀ v)).shiftObj n₁ ⟶ gradedRightProjSum 𝒜 he₀ t n₂ :=
  spanRowHom (ℬ := oppositeGrading 𝒜) (e := fun q ↦ op (e q)) (op_he₀ he₀) v t n₁ n₂
    (fun ℓ ↦ op (w ℓ)) (fun ℓ ↦ by rw [← op_mul, hw_l ℓ])
    (fun ℓ ↦ (mem_oppositeGrading_iff 𝒜 _ _).2 (hw_d ℓ))
@[simp, grind =] theorem coe_gradedRightColHom_apply (v : Q) (t : J → Q) (n₁ n₂ : ℤ) (w : J → A)
    (hw_l : ∀ ℓ, e (t ℓ) * w ℓ = w ℓ) (hw_d : ∀ ℓ, w ℓ ∈ 𝒜 (n₁ - n₂))
    (r : (gradedRightProjSummand 𝒜 (he₀ v)).shiftObj n₁) (ℓ : J) :
    (((gradedRightColHom he₀ v t n₁ n₂ w hw_l hw_d).hom r ℓ :
        Ideal.span {op (e (t ℓ))}) : Aᵐᵒᵖ) = op (w ℓ * (r : Aᵐᵒᵖ).unop) := by
  rw [gradedRightColHom, coe_spanRowHom_apply, ← op_unop (r : Aᵐᵒᵖ), ← op_mul, unop_op]

/-- Left-multiplication row morphism `⨁_k (e_{s k} A).shiftObj n₁ ⟶ e_v A`. -/
noncomputable def gradedRightRowHom₀ (s : I → Q) (v : Q) (n₁ : ℤ) (z : I → A)
    (hz_l : ∀ j, e v * z j = z j) (hz_d : ∀ j, z j ∈ 𝒜 n₁) :
    gradedRightProjSum 𝒜 he₀ s n₁ ⟶ gradedRightProjSummand 𝒜 (he₀ v) :=
  spanColHom₀ (ℬ := oppositeGrading 𝒜) (e := fun q ↦ op (e q)) (op_he₀ he₀) s v n₁
    (fun j ↦ op (z j)) (fun j ↦ by rw [← op_mul, hz_l j])
    (fun j ↦ (mem_oppositeGrading_iff 𝒜 _ _).2 (hz_d j))
@[simp, grind =] theorem coe_gradedRightRowHom₀_apply (s : I → Q) (v : Q) (n₁ : ℤ) (z : I → A)
    (hz_l : ∀ j, e v * z j = z j) (hz_d : ∀ j, z j ∈ 𝒜 n₁)
    (r : gradedRightProjSum 𝒜 he₀ s n₁) :
    (((gradedRightRowHom₀ he₀ s v n₁ z hz_l hz_d).hom r : Ideal.span {op (e v)}) : Aᵐᵒᵖ) =
      op (∑ j : I, z j * ((r j : Ideal.span {op (e (s j))}) : Aᵐᵒᵖ).unop) := by
  rw [gradedRightRowHom₀, coe_spanColHom₀_apply]
  exact op_sum_mul_unop z fun j ↦ (r j : Aᵐᵒᵖ)

/-- **Direct-sum graded `Hom_A(-, A)(-d)` dualizing equivalence.** Degree-0 morphisms
`⨁_i (A e_{w i}).shiftObj m ⟶ A.shiftObj (d - p)` correspond to `(⨁_i (e_{w i} A)(d - m))_p`. -/
noncomputable def gradedDirectSumDualEquiv (he : ∀ q, IsIdempotentElem (e q))
    (w : I → Q) (m d p : ℤ) :
    (gradedLeftProjSum 𝒜 he₀ w m ⟶ (GradedModuleCat.regular (𝒜 := 𝒜)).shiftObj (d - p)) ≃ₗ[k]
      (gradedRightProjSum 𝒜 he₀ w (d - m)).grading.piece p := by
  classical
  have hdeg : p - (d - m) = m - (d - p) := by omega
  let fam : I → GradedModuleCat.{uA} 𝒜 := fun i ↦ (gradedProjSummand 𝒜 (he₀ (w i))).shiftObj m
  let MI : I → Type uA := fun i ↦ (Ideal.span {op (e (w i))} : Ideal Aᵐᵒᵖ)
  let toF : (gradedLeftProjSum 𝒜 he₀ w m ⟶ (GradedModuleCat.regular (𝒜 := 𝒜)).shiftObj (d - p)) →
      gradedRightProjSum 𝒜 he₀ w (d - m) := fun φ ↦
    (DirectSum.linearEquivFunOnFintype Aᵐᵒᵖ I MI).symm fun i ↦
      (gradedProjSummandHomRegularEquiv (he (w i)) (he₀ (w i)) m (d - p)
        ((GradedModuleCat.coproductCofan fam).inj i ≫ φ)).1
  have hmem : ∀ φ, toF φ ∈ (gradedRightProjSum 𝒜 he₀ w (d - m)).grading.piece p := fun φ ↦ by
    rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff]; intro i
    change ((DirectSum.linearEquivFunOnFintype Aᵐᵒᵖ I MI).symm _ i) ∈
      ((gradedRightProjSummand 𝒜 (he₀ (w i))).shiftObj (d - m)).grading.piece p
    rw [directSum_symm_apply, GradedModuleCat.mem_shiftObj_piece_iff, hdeg]
    exact (gradedProjSummandHomRegularEquiv (he (w i)) (he₀ (w i)) m (d - p)
      ((GradedModuleCat.coproductCofan fam).inj i ≫ φ)).2
  exact
    { toFun := fun φ ↦ ⟨toF φ, hmem φ⟩
      map_add' := fun _ _ ↦ Subtype.ext <| DFinsupp.ext fun _ ↦ by simp [toF, directSum_symm_apply]
      map_smul' := fun c φ ↦ Subtype.ext <| DFinsupp.ext fun i ↦ by
        change ((toF (c • φ)) i : MI i) = (c • (toF φ)) i
        rw [DirectSum.smul_apply]; dsimp only [toF]
        rw [directSum_symm_apply, directSum_symm_apply]; simp
      invFun := fun r ↦ GradedModuleCat.coproductDesc fam
        (Cofan.mk ((GradedModuleCat.regular (𝒜 := 𝒜)).shiftObj (d - p)) fun i ↦
          (gradedProjSummandHomRegularEquiv (he (w i)) (he₀ (w i)) m (d - p)).symm
            ⟨r.1 i, by
              have hri := (GradedModuleCat.mem_coproductCofan_pt_piece_iff
                (M := fun i ↦ (gradedRightProjSummand 𝒜 (he₀ (w i))).shiftObj (d - m))).1 r.2 i
              rwa [GradedModuleCat.mem_shiftObj_piece_iff, hdeg] at hri⟩)
      left_inv := fun φ ↦ (GradedModuleCat.coproductCofanIsColimit fam).hom_ext fun j ↦ by
        change (GradedModuleCat.coproductCofan fam).inj j.as ≫ _ =
          (GradedModuleCat.coproductCofan fam).inj j.as ≫ φ
        rw [GradedModuleCat.coproductCofan_inj_desc]
        refine GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
        change (x : A) * ((toF φ j.as : MI j.as) : Aᵐᵒᵖ).unop =
          ((GradedModuleCat.coproductCofan fam).inj j.as ≫ φ).hom x
        rw [directSum_symm_apply, coe_gradedProjSummandHomRegularEquiv_apply, unop_op,
          ← smul_eq_mul, ← map_smul, smul_spanSingletonGenerator (he (w j.as))]
      right_inv := fun r ↦ Subtype.ext <| DFinsupp.ext fun i ↦ Subtype.ext <| by
        dsimp only [toF]
        rw [directSum_symm_apply, coe_gradedProjSummandHomRegularEquiv_apply,
          GradedModuleCat.coproductCofan_inj_desc]
        dsimp [Cofan.mk, Cofan.inj]
        rw [hom_gradedProjSummandHomRegularEquiv_symm_apply, coe_spanSingletonGenerator]
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (r.1 i).2
        rw [← ha, unop_mul, unop_op, ← mul_assoc, (he (w i)).eq, op_mul, op_unop] }

@[simp, grind =]
theorem coe_gradedDirectSumDualEquiv_apply (he : ∀ q, IsIdempotentElem (e q))
    (w : I → Q) (m d p : ℤ)
    (φ : gradedLeftProjSum 𝒜 he₀ w m ⟶ (GradedModuleCat.regular (𝒜 := 𝒜)).shiftObj (d - p))
    (i : I) :
    (((gradedDirectSumDualEquiv he₀ he w m d p φ).1 i : Ideal.span {op (e (w i))}) : Aᵐᵒᵖ) =
      op (φ.hom (((GradedModuleCat.coproductCofan
        (fun i : I ↦ (gradedProjSummand 𝒜 (he₀ (w i))).shiftObj m)).inj i).hom
        (spanSingletonGenerator (e (w i))))) := by
  classical
  let MI : I → Type uA := fun i ↦ (Ideal.span {op (e (w i))} : Ideal Aᵐᵒᵖ)
  change ((((DirectSum.linearEquivFunOnFintype Aᵐᵒᵖ I MI).symm _) i : MI i) : Aᵐᵒᵖ) = _
  rw [directSum_symm_apply]; rfl

/-- **Matrix dualization under `Hom_A(-, A)(-d)`.** Precomposing with `gradedLeftMatrixHom M`
corresponds under `gradedDirectSumDualEquiv` to applying `gradedRightMatrixHom M`. -/
theorem gradedDirectSumDualEquiv_comp_gradedLeftMatrixHom (he : ∀ q, IsIdempotentElem (e q))
    (u : J → Q) (w : I → Q) (m₁ m₂ d p : ℤ) (M : Matrix J I A)
    (hM_l : ∀ j i, e (u j) * M j i = M j i) (hM_r : ∀ j i, M j i * e (w i) = M j i)
    (hM_d : ∀ j i, M j i ∈ 𝒜 (m₁ - m₂))
    (φ : gradedLeftProjSum 𝒜 he₀ w m₂ ⟶ (GradedModuleCat.regular (𝒜 := 𝒜)).shiftObj (d - p)) :
    (gradedDirectSumDualEquiv he₀ he u m₁ d p
      (gradedLeftMatrixHom he₀ u w m₁ m₂ M hM_r hM_d ≫ φ)).1 =
      (gradedRightMatrixHom he₀ u w (d - m₂) (d - m₁) M hM_l
        (fun j i ↦ by convert hM_d j i using 2; omega)).hom
        (gradedDirectSumDualEquiv he₀ he w m₂ d p φ).1 := by
  classical
  refine DFinsupp.ext fun j ↦ Subtype.ext ?_
  rw [coe_gradedDirectSumDualEquiv_apply, coe_gradedRightMatrixHom_apply]
  congr 1; rw [GradedModuleCat.hom_comp, LinearMap.comp_apply]
  set x := (gradedLeftMatrixHom he₀ u w m₁ m₂ M hM_r hM_d).hom
    (((GradedModuleCat.coproductCofan
      (fun j' : J ↦ (gradedProjSummand 𝒜 (he₀ (u j'))).shiftObj m₁)).inj j).hom
      (spanSingletonGenerator (e (u j))))
  conv_lhs => rw [← DirectSum.sum_univ_of x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hxi : (x i : A) = M j i := by
    change (((gradedLeftMatrixHom he₀ u w m₁ m₂ M hM_r hM_d).hom
      (((GradedModuleCat.coproductCofan
        (fun j' : J ↦ (gradedProjSummand 𝒜 (he₀ (u j'))).shiftObj m₁)).inj j).hom
        (spanSingletonGenerator (e (u j)))) i : Ideal.span {e (w i)}) : A) = M j i
    rw [coe_gradedLeftMatrixHom_apply, Finset.sum_eq_single j]
    · rw [GradedModuleCat.hom_coproductCofan_inj, DirectSum.lof_eq_of, DirectSum.of_eq_same,
        coe_spanSingletonGenerator, hM_l j i]
    · intro j' _ hj'j
      rw [GradedModuleCat.hom_coproductCofan_inj, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne j j' _ hj'j, ZeroMemClass.coe_zero, zero_mul]
    · simp
  rw [coe_gradedDirectSumDualEquiv_apply, unop_op, ← DirectSum.lof_eq_of A,
    ← GradedModuleCat.hom_coproductCofan_inj,
    (smul_spanSingletonGenerator (he (w i)) (x i)).symm, map_smul, map_smul, smul_eq_mul, hxi]
end MatrixMaps
end GradedDualization

/-! ### Minimal Deleted 3-tCY and 2-tCY Graded Projective Resolutions -/

section DeletedResolutions

universe uk uA
variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
variable (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
variable {Q I J : Type} [Fintype I] [Fintype J] {e : Q → A} (he₀ : ∀ q, e q ∈ 𝒜 0)

/-- Deleted 3-tCY graded projective resolution of the left simple `S e_v = A e_v / A₊ e_v`. -/
def HasDeletedThreeTCYResln (v μv : Q) (e_deg : ℤ)
    (t : I → Q) (x : I → A) (hx_r : ∀ i, x i * e v = x i) (hx_d : ∀ i, x i ∈ 𝒜 1)
    (s : J → Q) (y : J → A) (hy_r : ∀ j, y j * e (s j) = y j) (hy_d : ∀ j, y j ∈ 𝒜 1)
    (M : Matrix J I A) (hM_r : ∀ j i, M j i * e (t i) = M j i)
    (hM_d : ∀ j i, M j i ∈ 𝒜 (e_deg - 2)) : Prop :=
  let d₃ := gradedLeftRowHom he₀ μv s e_deg (e_deg - 1) y hy_r
    (fun j ↦ by convert hy_d j using 2; omega)
  let d₂ := gradedLeftMatrixHom he₀ s t (e_deg - 1) 1 M hM_r
    (fun j i ↦ by convert hM_d j i using 2; omega)
  let d₁ := gradedLeftColHom₀ he₀ t v 1 x hx_r hx_d
  Function.Injective d₃.hom ∧ Function.Exact d₃.hom d₂.hom ∧
    Function.Exact d₂.hom d₁.hom ∧ Function.Exact d₁.hom (gradedPositiveMulQuotientπ (he₀ v)).hom
theorem hasDeletedThreeTCYResln_def (v μv : Q) (e_deg : ℤ) (t : I → Q) (x : I → A)
    (hx_r : ∀ i, x i * e v = x i) (hx_d : ∀ i, x i ∈ 𝒜 1) (s : J → Q) (y : J → A)
    (hy_r : ∀ j, y j * e (s j) = y j) (hy_d : ∀ j, y j ∈ 𝒜 1) (M : Matrix J I A)
    (hM_r : ∀ j i, M j i * e (t i) = M j i) (hM_d : ∀ j i, M j i ∈ 𝒜 (e_deg - 2)) :
    HasDeletedThreeTCYResln 𝒜 he₀ v μv e_deg t x hx_r hx_d s y hy_r hy_d M hM_r hM_d ↔
      let d₃ := gradedLeftRowHom he₀ μv s e_deg (e_deg - 1) y hy_r
        (fun j ↦ by convert hy_d j using 2; omega)
      let d₂ := gradedLeftMatrixHom he₀ s t (e_deg - 1) 1 M hM_r
        (fun j i ↦ by convert hM_d j i using 2; omega)
      let d₁ := gradedLeftColHom₀ he₀ t v 1 x hx_r hx_d
      Function.Injective d₃.hom ∧ Function.Exact d₃.hom d₂.hom ∧ Function.Exact d₂.hom d₁.hom ∧
        Function.Exact d₁.hom (gradedPositiveMulQuotientπ (he₀ v)).hom := Iff.rfl

/-- Deleted right 3-tCY graded projective resolution of `e_v S = e_v A / e_v A₊`. -/
def HasDeletedRightThreeTCYResln (v v' : Q) (e_deg : ℤ)
    (s : I → Q) (z : I → A) (hz_l : ∀ i, e v * z i = z i) (hz_d : ∀ i, z i ∈ 𝒜 1)
    (t : J → Q) (w : J → A) (hw_l : ∀ ℓ, e (t ℓ) * w ℓ = w ℓ) (hw_d : ∀ ℓ, w ℓ ∈ 𝒜 1)
    (N : Matrix I J A) (hN_l : ∀ i ℓ, e (s i) * N i ℓ = N i ℓ)
    (hN_d : ∀ i ℓ, N i ℓ ∈ 𝒜 (e_deg - 2)) : Prop :=
  let d₃ := gradedRightColHom he₀ v' t e_deg (e_deg - 1) w hw_l
    (fun ℓ ↦ by convert hw_d ℓ using 2; omega)
  let d₂ := gradedRightMatrixHom he₀ s t (e_deg - 1) 1 N hN_l
    (fun i ℓ ↦ by convert hN_d i ℓ using 2; omega)
  let d₁ := gradedRightRowHom₀ he₀ s v 1 z hz_l hz_d
  Function.Injective d₃.hom ∧ Function.Exact d₃.hom d₂.hom ∧ Function.Exact d₂.hom d₁.hom ∧
    Function.Exact d₁.hom
      (gradedPositiveMulQuotientπ ((mem_oppositeGrading_iff 𝒜 0 (op (e v))).2 (he₀ v))).hom
theorem hasDeletedRightThreeTCYResln_def (v v' : Q) (e_deg : ℤ) (s : I → Q) (z : I → A)
    (hz_l : ∀ i, e v * z i = z i) (hz_d : ∀ i, z i ∈ 𝒜 1) (t : J → Q) (w : J → A)
    (hw_l : ∀ ℓ, e (t ℓ) * w ℓ = w ℓ) (hw_d : ∀ ℓ, w ℓ ∈ 𝒜 1) (N : Matrix I J A)
    (hN_l : ∀ i ℓ, e (s i) * N i ℓ = N i ℓ) (hN_d : ∀ i ℓ, N i ℓ ∈ 𝒜 (e_deg - 2)) :
    HasDeletedRightThreeTCYResln 𝒜 he₀ v v' e_deg s z hz_l hz_d t w hw_l hw_d N hN_l hN_d ↔
      let d₃ := gradedRightColHom he₀ v' t e_deg (e_deg - 1) w hw_l
        (fun ℓ ↦ by convert hw_d ℓ using 2; omega)
      let d₂ := gradedRightMatrixHom he₀ s t (e_deg - 1) 1 N hN_l
        (fun i ℓ ↦ by convert hN_d i ℓ using 2; omega)
      let d₁ := gradedRightRowHom₀ he₀ s v 1 z hz_l hz_d
      Function.Injective d₃.hom ∧ Function.Exact d₃.hom d₂.hom ∧ Function.Exact d₂.hom d₁.hom ∧
        Function.Exact d₁.hom
          (gradedPositiveMulQuotientπ ((mem_oppositeGrading_iff 𝒜 0 (op (e v))).2 (he₀ v))).hom :=
  Iff.rfl

/-- Deleted 2-tCY graded projective resolution of the left simple `S e_v`. -/
def HasDeletedTwoTCYResln (v μv : Q) (t : I → Q)
    (x : I → A) (hx_r : ∀ i, x i * e v = x i) (hx_d : ∀ i, x i ∈ 𝒜 1)
    (y : I → A) (hy_r : ∀ i, y i * e (t i) = y i) (hy_d : ∀ i, y i ∈ 𝒜 1) : Prop :=
  let d₂ := gradedLeftRowHom he₀ μv t 2 1 y hy_r (fun i ↦ by simpa using hy_d i)
  let d₁ := gradedLeftColHom₀ he₀ t v 1 x hx_r hx_d
  Function.Injective d₂.hom ∧ Function.Exact d₂.hom d₁.hom ∧
    Function.Exact d₁.hom (gradedPositiveMulQuotientπ (he₀ v)).hom
theorem hasDeletedTwoTCYResln_def (v μv : Q) (t : I → Q) (x : I → A)
    (hx_r : ∀ i, x i * e v = x i) (hx_d : ∀ i, x i ∈ 𝒜 1) (y : I → A)
    (hy_r : ∀ i, y i * e (t i) = y i) (hy_d : ∀ i, y i ∈ 𝒜 1) :
    HasDeletedTwoTCYResln 𝒜 he₀ v μv t x hx_r hx_d y hy_r hy_d ↔
      let d₂ := gradedLeftRowHom he₀ μv t 2 1 y hy_r (fun i ↦ by simpa using hy_d i)
      let d₁ := gradedLeftColHom₀ he₀ t v 1 x hx_r hx_d
      Function.Injective d₂.hom ∧ Function.Exact d₂.hom d₁.hom ∧
        Function.Exact d₁.hom (gradedPositiveMulQuotientπ (he₀ v)).hom := Iff.rfl

/-- Deleted right 2-tCY graded projective resolution of the right simple `e_v S`. -/
def HasDeletedRightTwoTCYResln (v v' : Q) (s : I → Q)
    (z : I → A) (hz_l : ∀ i, e v * z i = z i) (hz_d : ∀ i, z i ∈ 𝒜 1)
    (w : I → A) (hw_l : ∀ i, e (s i) * w i = w i) (hw_d : ∀ i, w i ∈ 𝒜 1) : Prop :=
  let d₂ := gradedRightColHom he₀ v' s 2 1 w hw_l (fun i ↦ by simpa using hw_d i)
  let d₁ := gradedRightRowHom₀ he₀ s v 1 z hz_l hz_d
  Function.Injective d₂.hom ∧ Function.Exact d₂.hom d₁.hom ∧
    Function.Exact d₁.hom
      (gradedPositiveMulQuotientπ ((mem_oppositeGrading_iff 𝒜 0 (op (e v))).2 (he₀ v))).hom
theorem hasDeletedRightTwoTCYResln_def (v v' : Q) (s : I → Q) (z : I → A)
    (hz_l : ∀ i, e v * z i = z i) (hz_d : ∀ i, z i ∈ 𝒜 1) (w : I → A)
    (hw_l : ∀ i, e (s i) * w i = w i) (hw_d : ∀ i, w i ∈ 𝒜 1) :
    HasDeletedRightTwoTCYResln 𝒜 he₀ v v' s z hz_l hz_d w hw_l hw_d ↔
      let d₂ := gradedRightColHom he₀ v' s 2 1 w hw_l (fun i ↦ by simpa using hw_d i)
      let d₁ := gradedRightRowHom₀ he₀ s v 1 z hz_l hz_d
      Function.Injective d₂.hom ∧ Function.Exact d₂.hom d₁.hom ∧
        Function.Exact d₁.hom
          (gradedPositiveMulQuotientπ ((mem_oppositeGrading_iff 𝒜 0 (op (e v))).2 (he₀ v))).hom :=
  Iff.rfl

end DeletedResolutions

/-! ### standard Lean axioms Standardness Theorem for 3-tCY Resolutions -/

section Standardness

universe uk uA
variable {k : Type uk} {A : Type uA} [Field k] [Ring A] [Algebra k A]
variable {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

private lemma op_idem {x : A} (hx : IsIdempotentElem x) : IsIdempotentElem (op x) := by
  rw [IsIdempotentElem, ← op_mul, hx.eq]

section StandardnessHelpers
variable {Q : Type} {e : Q → A} (he₀ : ∀ q, e q ∈ 𝒜 0)

private noncomputable def rGen {I : Type} [DecidableEq I] (u : I → Q) (s : ℤ) (i : I) :
    gradedRightProjSum 𝒜 he₀ u s :=
  DirectSum.lof Aᵐᵒᵖ I (fun i ↦ (Ideal.span {op (e (u i))} : Ideal Aᵐᵒᵖ)) i
    (spanSingletonGenerator (op (e (u i))))

private theorem rGen_mem_piece {I : Type} [DecidableEq I] (u : I → Q) (s : ℤ) (i : I) :
    rGen he₀ u s i ∈ (gradedRightProjSum 𝒜 he₀ u s).grading.piece s := by
  rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff]; intro j
  rw [GradedModuleCat.mem_shiftObj_piece_iff, sub_self, GradedModuleCat.mem_ofIdeal_piece_iff,
    mem_oppositeGrading_iff]
  by_cases hji : j = i
  · subst hji; simpa [rGen, DirectSum.lof_eq_of] using he₀ (u j)
  · simp [rGen, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j _ hji]

private theorem rProjSum_hom_zero {I : Type} (he : OrthogonalIdempotents e) (u : I → Q) {s₁ : ℤ}
    {N : GradedModuleCat.{uA} (oppositeGrading 𝒜)} (hN : N.grading.piece s₁ = ⊥)
    (Φ : gradedRightProjSum 𝒜 he₀ u s₁ ⟶ N) : Φ = 0 := by
  classical
  refine GradedModuleCat.hom_ext <| DirectSum.linearMap_ext Aᵐᵒᵖ fun i ↦ LinearMap.ext fun r ↦ ?_
  have hr : DirectSum.lof Aᵐᵒᵖ I (fun i ↦ (Ideal.span {op (e (u i))} : Ideal Aᵐᵒᵖ)) i r =
      (r : Aᵐᵒᵖ) • rGen he₀ u s₁ i := by
    rw [rGen, ← map_smul]; congr 1; exact (smul_spanSingletonGenerator (op_idem (he.idem _)) r).symm
  have hzero : Φ.hom (rGen he₀ u s₁ i) = 0 := by
    have hmem := GradedModuleCat.map_mem Φ (rGen_mem_piece he₀ u s₁ i)
    rwa [hN, Submodule.mem_bot] at hmem
  change Φ.hom (DirectSum.lof Aᵐᵒᵖ I _ i r) = 0; rw [hr, map_smul, hzero, smul_zero]

private theorem rProjSum_piece_bot {J : Type} (hneg : ∀ p < 0, 𝒜 p = ⊥) (w : J → Q) {s₁ s₂ : ℤ}
    (hs : s₁ < s₂) : (gradedRightProjSum 𝒜 he₀ w s₂).grading.piece s₁ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ DFinsupp.ext fun j ↦ Subtype.ext ?_
  rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff] at hx
  have hj := hx j
  rw [GradedModuleCat.mem_shiftObj_piece_iff, GradedModuleCat.mem_ofIdeal_piece_iff,
    mem_oppositeGrading_iff, hneg (s₁ - s₂) (by omega), Submodule.mem_bot] at hj
  exact unop_injective (by simpa using hj)

private theorem rProjSummand_piece_bot (hneg : ∀ p < 0, 𝒜 p = ⊥) (q : Q) {s₁ s₂ : ℤ}
    (hs : s₁ < s₂) : ((gradedRightProjSummand 𝒜 (he₀ q)).shiftObj s₂).grading.piece s₁ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ Subtype.ext ?_
  rw [GradedModuleCat.mem_shiftObj_piece_iff, GradedModuleCat.mem_ofIdeal_piece_iff,
    mem_oppositeGrading_iff, hneg (s₁ - s₂) (by omega), Submodule.mem_bot] at hx
  exact unop_injective (by simpa using hx)

private theorem lift_of_exact {P X Y Z : GradedModuleCat.{uA} (oppositeGrading 𝒜)} [Projective P]
    (f : P ⟶ Y) (g : X ⟶ Y) (h : Y ⟶ Z) (hex : Function.Exact g.hom h.hom) (hfh : f ≫ h = 0) :
    ∃ ℓ : P ⟶ X, ℓ ≫ g = f := by
  let f' : P ⟶ GradedModuleCat.kernelObj h := GradedModuleCat.ofHom
    (LinearMap.codRestrict (LinearMap.ker h.hom) f.hom fun x ↦ by
      simpa using LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom hfh) x)
    (TauCeti.LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
      rw [add_zero, InternalGrading.mem_ker_piece]; exact GradedModuleCat.map_mem f hx)
  let g' : X ⟶ GradedModuleCat.kernelObj h := GradedModuleCat.ofHom
    (LinearMap.codRestrict (LinearMap.ker h.hom) g.hom fun x ↦ (hex (g.hom x)).2 ⟨x, rfl⟩)
    (TauCeti.LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
      rw [add_zero, InternalGrading.mem_ker_piece]; exact GradedModuleCat.map_mem g hx)
  have : Epi g' := (GradedModuleCat.epi_iff_surjective g').2 fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx⟩ := (hex y).1 hy; exact ⟨x, Subtype.ext hx⟩
  exact ⟨Projective.factorThru f' g', GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦
    congrArg Subtype.val (LinearMap.congr_fun
      (congrArg GradedModuleCat.Hom.hom (Projective.factorThru_comp f' g')) x)⟩

private theorem comp_eq_id_of_exact_bot {I : Type} (he : OrthogonalIdempotents e) (u : I → Q)
    {s : ℤ} [Projective (gradedRightProjSum 𝒜 he₀ u s)]
    {P' X Y : GradedModuleCat.{uA} (oppositeGrading 𝒜)} (d₂ : X ⟶ gradedRightProjSum 𝒜 he₀ u s)
    (d₁ : gradedRightProjSum 𝒜 he₀ u s ⟶ Y) (hex : Function.Exact d₂.hom d₁.hom)
    (hX : X.grading.piece s = ⊥) (Φ : gradedRightProjSum 𝒜 he₀ u s ⟶ P')
    (Ψ : P' ⟶ gradedRightProjSum 𝒜 he₀ u s) (hcomm : (Φ ≫ Ψ) ≫ d₁ = d₁) : Φ ≫ Ψ = 𝟙 _ := by
  obtain ⟨h, hh⟩ := lift_of_exact (Φ ≫ Ψ - 𝟙 _) d₂ d₁ hex
    (by rw [Preadditive.sub_comp, hcomm, Category.id_comp, sub_self])
  rw [rProjSum_hom_zero he₀ he u hX h, Limits.zero_comp] at hh
  exact sub_eq_zero.1 hh.symm

private theorem exists_scalarMatrix {I J : Type} [DecidableEq I] (he : OrthogonalIdempotents e)
    (hspan : 𝒜 0 ≤ Submodule.span k (Set.range e)) (u : I → Q) (w : J → Q) (s : ℤ)
    (Φ : gradedRightProjSum 𝒜 he₀ u s ⟶ gradedRightProjSum 𝒜 he₀ w s) :
    ∃ C : Matrix J I k, (∀ j i, w j ≠ u i → C j i = 0) ∧ (∀ j i,
      ((Φ.hom (rGen he₀ u s i) j : Ideal.span {op (e (w j))}) : Aᵐᵒᵖ).unop = C j i • e (u i)) := by
  have hcoord : ∀ j i, ∃ c : k, (w j ≠ u i → c = 0) ∧
      ((Φ.hom (rGen he₀ u s i) j : Ideal.span {op (e (w j))}) : Aᵐᵒᵖ).unop = c • e (u i) := by
    intro j i
    set x := ((Φ.hom (rGen he₀ u s i) j : Ideal.span {op (e (w j))}) : Aᵐᵒᵖ).unop
    have hx₀ : x ∈ 𝒜 0 := by
      have hmem := GradedModuleCat.map_mem Φ (rGen_mem_piece he₀ u s i)
      rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff] at hmem
      have hj := hmem j
      rwa [GradedModuleCat.mem_shiftObj_piece_iff, sub_self,
        GradedModuleCat.mem_ofIdeal_piece_iff, mem_oppositeGrading_iff] at hj
    have hx_l : e (w j) * x = x := by
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Φ.hom (rGen he₀ u s i) j).2
      have h1 : x = e (w j) * a.unop := by simpa [x, unop_mul] using (congrArg unop ha).symm
      rw [h1, ← mul_assoc, (he.idem (w j)).eq]
    have hx_r : x * e (u i) = x := by
      have hgen : op (e (u i)) • rGen he₀ u s i = rGen he₀ u s i := by
        rw [rGen, ← map_smul]; congr 1
        simpa using smul_spanSingletonGenerator (op_idem (he.idem (u i)))
          (spanSingletonGenerator (op (e (u i))))
      have hmap := congrArg (fun z : gradedRightProjSum 𝒜 he₀ w s ↦ (z j : Aᵐᵒᵖ).unop)
        ((map_smul Φ.hom (op (e (u i))) (rGen he₀ u s i)).symm.trans (congrArg Φ.hom hgen))
      change (op (e (u i)) * (Φ.hom (rGen he₀ u s i) j : Aᵐᵒᵖ)).unop = x at hmap
      rwa [unop_mul, unop_op] at hmap
    obtain ⟨c, hc⟩ :=
      exists_eq_smul_of_mem_zero he hspan hx₀ (Ideal.mem_span_singleton'.2 ⟨x, hx_r⟩)
    by_cases hwu : w j = u i
    · exact ⟨c, fun h ↦ absurd hwu h, hc⟩
    · exact ⟨0, fun _ ↦ rfl, by rw [zero_smul, ← hx_l, hc, mul_smul_comm, he.ortho hwu, smul_zero]⟩
  choose C hC_zero hC_eq using hcoord; exact ⟨C, hC_zero, hC_eq⟩

private theorem scalarMatrix_apply {I J : Type} [DecidableEq I] (he : OrthogonalIdempotents e)
    {u : I → Q} {w : J → Q} {s : ℤ}
    {Φ : gradedRightProjSum 𝒜 he₀ u s ⟶ gradedRightProjSum 𝒜 he₀ w s} {C : Matrix J I k}
    (hC : ∀ j i, ((Φ.hom (rGen he₀ u s i) j : Ideal.span {op (e (w j))}) : Aᵐᵒᵖ).unop =
      C j i • e (u i)) (i : I) (r : (Ideal.span {op (e (u i))} : Ideal Aᵐᵒᵖ)) (j : J) :
    ((Φ.hom (DirectSum.lof Aᵐᵒᵖ I
      (fun i' ↦ (Ideal.span {op (e (u i'))} : Ideal Aᵐᵒᵖ)) i r) j :
      Ideal.span {op (e (w j))}) : Aᵐᵒᵖ).unop = C j i • (r : Aᵐᵒᵖ).unop := by
  have hr : DirectSum.lof Aᵐᵒᵖ I (fun i' ↦ (Ideal.span {op (e (u i'))} : Ideal Aᵐᵒᵖ)) i r =
      (r : Aᵐᵒᵖ) • rGen he₀ u s i := by
    rw [rGen, ← map_smul]; congr 1; exact (smul_spanSingletonGenerator (op_idem (he.idem _)) r).symm
  rw [hr, map_smul]
  change ((r : Aᵐᵒᵖ) * (Φ.hom (rGen he₀ u s i) j : Aᵐᵒᵖ)).unop = _
  rw [unop_mul, hC j i, smul_mul_assoc]
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 r.2
  rw [← ha, unop_mul, unop_op, ← mul_assoc, (he.idem (u i)).eq]

private theorem scalarMatrix_id {J : Type} [DecidableEq J] (u : J → Q) (s : ℤ) (j i : J) :
    ((GradedModuleCat.Hom.hom (𝟙 (gradedRightProjSum 𝒜 he₀ u s)) (rGen he₀ u s i) j :
      Ideal.span {op (e (u j))}) : Aᵐᵒᵖ).unop = (1 : Matrix J J k) j i • e (u i) := by
  rw [GradedModuleCat.hom_id, LinearMap.id_apply]
  by_cases hji : j = i
  · subst hji; simp [rGen, DirectSum.lof_eq_of]
  · simp [rGen, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j _ hji, hji]

private theorem rEntry_sum {I J : Type} [Fintype I] [DecidableEq I] {u : I → Q} {w : J → Q} {s : ℤ}
    (Φ : gradedRightProjSum 𝒜 he₀ u s ⟶ gradedRightProjSum 𝒜 he₀ w s)
    (y : gradedRightProjSum 𝒜 he₀ u s) (j : J) :
    ((Φ.hom y j : Ideal.span {op (e (w j))}) : Aᵐᵒᵖ).unop =
      ∑ i : I, ((Φ.hom (DirectSum.lof Aᵐᵒᵖ I _ i (y i)) j :
        Ideal.span {op (e (w j))}) : Aᵐᵒᵖ).unop := by
  conv_lhs => rw [← DirectSum.sum_univ_of y]
  simp only [map_sum, DirectSum.sum_apply, Submodule.coe_sum, DirectSum.lof_eq_of]
  exact map_sum (opAddEquiv (α := A)).symm _ Finset.univ

private theorem scalarMatrix_mul_eq_one {I J : Type} [Fintype J] [DecidableEq I] [DecidableEq J]
    (he : OrthogonalIdempotents e) (he_ne : ∀ q, e q ≠ 0) {u : I → Q} {v : J → Q} {s : ℤ}
    {Φ₁ : gradedRightProjSum 𝒜 he₀ u s ⟶ gradedRightProjSum 𝒜 he₀ v s}
    {Φ₂ : gradedRightProjSum 𝒜 he₀ v s ⟶ gradedRightProjSum 𝒜 he₀ u s}
    (hcomp : Φ₁ ≫ Φ₂ = 𝟙 _) {C₁ : Matrix J I k} {C₂ : Matrix I J k}
    (hC₁ : ∀ j i, ((Φ₁.hom (rGen he₀ u s i) j : Ideal.span {op (e (v j))}) : Aᵐᵒᵖ).unop =
      C₁ j i • e (u i))
    (hC₂ : ∀ ℓ j, ((Φ₂.hom (rGen he₀ v s j) ℓ : Ideal.span {op (e (u ℓ))}) : Aᵐᵒᵖ).unop =
      C₂ ℓ j • e (v j)) : C₂ * C₁ = 1 := by
  ext ℓ i
  have h1 : ((Φ₂.hom (Φ₁.hom (rGen he₀ u s i)) ℓ : Ideal.span {op (e (u ℓ))}) : Aᵐᵒᵖ).unop =
      (1 : Matrix I I k) ℓ i • e (u i) := by
    have := scalarMatrix_id he₀ u s ℓ i; rw [← hcomp] at this; exact this
  have hy : ((Φ₂.hom (Φ₁.hom (rGen he₀ u s i)) ℓ : Ideal.span {op (e (u ℓ))}) : Aᵐᵒᵖ).unop =
      (C₂ * C₁) ℓ i • e (u i) := by
    rw [rEntry_sum he₀ Φ₂ _ ℓ, Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [scalarMatrix_apply he₀ he hC₂ j _ ℓ, hC₁ j i, smul_smul]
  have hsub : ((C₂ * C₁) ℓ i - (1 : Matrix I I k) ℓ i) • e (u i) = 0 := by
    rw [sub_smul, ← hy, ← h1, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right (he_ne (u i)))

end StandardnessHelpers

section StandardnessMain

variable {Q : Type} {e : Q → A} (he : OrthogonalIdempotents e) (he₀ : ∀ q, e q ∈ 𝒜 0)
variable (hspan : 𝒜 0 ≤ Submodule.span k (Set.range e)) (he_ne : ∀ q, e q ≠ 0)
variable (hneg : ∀ p < 0, 𝒜 p = ⊥)
include he hspan he_ne hneg

private theorem lift_step2 {K K' I L : Type} [Fintype K] [Fintype K'] [Fintype I] [Fintype L]
    [DecidableEq K] [DecidableEq I] [DecidableEq L] {v v₁ v₂ : Q} {e_deg : ℤ}
    {s : K → Q} {z : K → A} (hz_l : ∀ j, e v * z j = z j) (hz_d : ∀ j, z j ∈ 𝒜 1)
    {t : I → Q} {x : I → A} (hx_l : ∀ i, e (t i) * x i = x i) (hx_d : ∀ i, x i ∈ 𝒜 1)
    {M : Matrix K I A} (hM_l : ∀ j i, e (s j) * M j i = M j i)
    (hM_r : ∀ j i, M j i * e (t i) = M j i) (hM_d : ∀ j i, M j i ∈ 𝒜 (e_deg - 2))
    (hresM : HasDeletedRightThreeTCYResln 𝒜 he₀ v v₁ e_deg s z hz_l hz_d t x hx_l hx_d M hM_l hM_d)
    {s' : K' → Q} {z' : K' → A} (hz'_l : ∀ j, e v * z' j = z' j) (hz'_d : ∀ j, z' j ∈ 𝒜 1)
    {t' : L → Q} {w : L → A} (hw_l : ∀ ℓ, e (t' ℓ) * w ℓ = w ℓ) (hw_d : ∀ ℓ, w ℓ ∈ 𝒜 1)
    {N : Matrix K' L A} (hN_l : ∀ k' ℓ, e (s' k') * N k' ℓ = N k' ℓ)
    (hN_r : ∀ k' ℓ, N k' ℓ * e (t' ℓ) = N k' ℓ) (hN_d : ∀ k' ℓ, N k' ℓ ∈ 𝒜 (e_deg - 2))
    (hresN : HasDeletedRightThreeTCYResln 𝒜 he₀ v v₂ e_deg s' z' hz'_l hz'_d t' w hw_l hw_d
      N hN_l hN_d)
    (Φ₁ : gradedRightProjSum 𝒜 he₀ s 1 ⟶ gradedRightProjSum 𝒜 he₀ s' 1)
    (Ψ₁ : gradedRightProjSum 𝒜 he₀ s' 1 ⟶ gradedRightProjSum 𝒜 he₀ s 1)
    (hΦ₁ : Φ₁ ≫ gradedRightRowHom₀ he₀ s' v 1 z' hz'_l hz'_d =
      gradedRightRowHom₀ he₀ s v 1 z hz_l hz_d)
    (hΨ₁ : Ψ₁ ≫ gradedRightRowHom₀ he₀ s v 1 z hz_l hz_d =
      gradedRightRowHom₀ he₀ s' v 1 z' hz'_l hz'_d)
    (hΦΨ₁ : Φ₁ ≫ Ψ₁ = 𝟙 _) (hΨΦ₁ : Ψ₁ ≫ Φ₁ = 𝟙 _) (C₁ : Matrix K' K k)
    (hC₁ : ∀ k' j, ((Φ₁.hom (rGen he₀ s 1 j) k' : Ideal.span {op (e (s' k'))}) : Aᵐᵒᵖ).unop =
      C₁ k' j • e (s j)) :
    ∃ (C₂ : Matrix L I k) (D₂ : Matrix I L k),
      C₂ * D₂ = 1 ∧ D₂ * C₂ = 1 ∧ C₁.map (algebraMap k A) * M = N * C₂.map (algebraMap k A) := by
  have hproj (q : Q) : Projective (gradedRightProjSummand 𝒜 (he₀ q)) :=
    GradedModuleCat.projective_ofIdeal_span_singleton (op_idem (he.idem q)) _
  let _ : ∀ i : I, Projective ((gradedRightProjSummand 𝒜 (he₀ (t i))).shiftObj (e_deg - 1)) :=
    fun i ↦ @GradedModuleCat.projective_shiftObj _ _ _ _ _ _ _ (hproj (t i)) (e_deg - 1)
  let _ : ∀ ℓ : L, Projective ((gradedRightProjSummand 𝒜 (he₀ (t' ℓ))).shiftObj (e_deg - 1)) :=
    fun ℓ ↦ @GradedModuleCat.projective_shiftObj _ _ _ _ _ _ _ (hproj (t' ℓ)) (e_deg - 1)
  let dM₃ := gradedRightColHom he₀ v₁ t e_deg (e_deg - 1) x hx_l
    (fun i ↦ by convert hx_d i using 2; omega)
  let dM₂ := gradedRightMatrixHom he₀ s t (e_deg - 1) 1 M hM_l
    (fun j i ↦ by convert hM_d j i using 2; omega)
  let dM₁ := gradedRightRowHom₀ he₀ s v 1 z hz_l hz_d
  let dN₃ := gradedRightColHom he₀ v₂ t' e_deg (e_deg - 1) w hw_l
    (fun ℓ ↦ by convert hw_d ℓ using 2; omega)
  let dN₂ := gradedRightMatrixHom he₀ s' t' (e_deg - 1) 1 N hN_l
    (fun k' ℓ ↦ by convert hN_d k' ℓ using 2; omega)
  let dN₁ := gradedRightRowHom₀ he₀ s' v 1 z' hz'_l hz'_d
  obtain ⟨Φ₂, hΦ₂⟩ := lift_of_exact (dM₂ ≫ Φ₁) dN₂ dN₁ hresN.2.2.1
    (by rw [Category.assoc, hΦ₁]; exact GradedModuleCat.hom_ext hresM.2.2.1.linearMap_comp_eq_zero)
  obtain ⟨Ψ₂, hΨ₂⟩ := lift_of_exact (dN₂ ≫ Ψ₁) dM₂ dM₁ hresM.2.2.1
    (by rw [Category.assoc, hΨ₁]; exact GradedModuleCat.hom_ext hresN.2.2.1.linearMap_comp_eq_zero)
  have hΦΨ₂ : Φ₂ ≫ Ψ₂ = 𝟙 _ := comp_eq_id_of_exact_bot he₀ he t dM₃ dM₂ hresM.2.1
    (rProjSummand_piece_bot he₀ hneg v₁ (by omega : e_deg - 1 < e_deg)) Φ₂ Ψ₂
    (by rw [Category.assoc, hΨ₂, ← Category.assoc, hΦ₂, Category.assoc, hΦΨ₁, Category.comp_id])
  have hΨΦ₂ : Ψ₂ ≫ Φ₂ = 𝟙 _ := comp_eq_id_of_exact_bot he₀ he t' dN₃ dN₂ hresN.2.1
    (rProjSummand_piece_bot he₀ hneg v₂ (by omega : e_deg - 1 < e_deg)) Ψ₂ Φ₂
    (by rw [Category.assoc, hΦ₂, ← Category.assoc, hΨ₂, Category.assoc, hΨΦ₁, Category.comp_id])
  obtain ⟨C₂, hC₂_zero, hC₂⟩ := exists_scalarMatrix he₀ he hspan t t' (e_deg - 1) Φ₂
  obtain ⟨D₂, _, hD₂⟩ := exists_scalarMatrix he₀ he hspan t' t (e_deg - 1) Ψ₂
  refine ⟨C₂, D₂, scalarMatrix_mul_eq_one he₀ he he_ne hΨΦ₂ hD₂ hC₂,
    scalarMatrix_mul_eq_one he₀ he he_ne hΦΨ₂ hC₂ hD₂, Matrix.ext fun k' i ↦ ?_⟩
  have hval := congrArg
    (fun φ : gradedRightProjSum 𝒜 he₀ t (e_deg - 1) ⟶ gradedRightProjSum 𝒜 he₀ s' 1 ↦
      ((φ.hom (rGen he₀ t (e_deg - 1) i) k' : Ideal.span {op (e (s' k'))}) : Aᵐᵒᵖ).unop) hΦ₂
  have hlhs : (((Φ₂ ≫ dN₂).hom (rGen he₀ t (e_deg - 1) i) k' :
      Ideal.span {op (e (s' k'))}) : Aᵐᵒᵖ).unop = (N * C₂.map (algebraMap k A)) k' i := by
    rw [GradedModuleCat.hom_comp, LinearMap.comp_apply, coe_gradedRightMatrixHom_apply, unop_op,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [hC₂ ℓ i, Matrix.map_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_smul_comm,
      mul_one]
    by_cases htl : t' ℓ = t i
    · rw [← htl, hN_r k' ℓ]
    · rw [hC₂_zero ℓ i htl, zero_smul, zero_smul]
  have hrhs : (((dM₂ ≫ Φ₁).hom (rGen he₀ t (e_deg - 1) i) k' :
      Ideal.span {op (e (s' k'))}) : Aᵐᵒᵖ).unop = (C₁.map (algebraMap k A) * M) k' i := by
    rw [GradedModuleCat.hom_comp, LinearMap.comp_apply, Matrix.mul_apply, rEntry_sum he₀ Φ₁ _ k']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [scalarMatrix_apply he₀ he hC₁ j _ k', Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    have hyj : ((dM₂.hom (rGen he₀ t (e_deg - 1) i) j :
        Ideal.span {op (e (s j))}) : Aᵐᵒᵖ).unop = M j i := by
      rw [coe_gradedRightMatrixHom_apply, unop_op, Finset.sum_eq_single i]
      · simp [rGen, DirectSum.lof_eq_of, hM_r j i]
      · intro i' _ hi'i; simp [rGen, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i i' _ hi'i]
      · simp
    rw [hyj]
  exact hrhs.symm.trans (hval.symm.trans hlhs)

/-- **standard Lean axioms General Standardness Theorem for 3-tCY resolutions.** Given two
minimal deleted
right 3-tCY resolutions of `e_v S` (`e_deg ≥ 3`), their relation matrices satisfy `M = Q' * N * Q`
for two-sided invertible scalar matrices `Q'` and `Q`. -/
theorem exists_invertible_scalar_matrices_of_deletedRightThreeTCYResln {K K' I L : Type}
    [Fintype K] [Fintype K'] [Fintype I] [Fintype L]
    [DecidableEq K] [DecidableEq K'] [DecidableEq I] [DecidableEq L]
    {v v₁ v₂ : Q} {e_deg : ℤ} (he_deg : 3 ≤ e_deg)
    {s : K → Q} {z : K → A} (hz_l : ∀ j, e v * z j = z j) (hz_d : ∀ j, z j ∈ 𝒜 1)
    {t : I → Q} {x : I → A} (hx_l : ∀ i, e (t i) * x i = x i) (hx_d : ∀ i, x i ∈ 𝒜 1)
    {M : Matrix K I A} (hM_l : ∀ j i, e (s j) * M j i = M j i)
    (hM_r : ∀ j i, M j i * e (t i) = M j i) (hM_d : ∀ j i, M j i ∈ 𝒜 (e_deg - 2))
    (hresM : HasDeletedRightThreeTCYResln 𝒜 he₀ v v₁ e_deg s z hz_l hz_d t x hx_l hx_d M hM_l hM_d)
    {s' : K' → Q} {z' : K' → A} (hz'_l : ∀ j, e v * z' j = z' j) (hz'_d : ∀ j, z' j ∈ 𝒜 1)
    {t' : L → Q} {w : L → A} (hw_l : ∀ ℓ, e (t' ℓ) * w ℓ = w ℓ) (hw_d : ∀ ℓ, w ℓ ∈ 𝒜 1)
    {N : Matrix K' L A} (hN_l : ∀ k' ℓ, e (s' k') * N k' ℓ = N k' ℓ)
    (hN_r : ∀ k' ℓ, N k' ℓ * e (t' ℓ) = N k' ℓ) (hN_d : ∀ k' ℓ, N k' ℓ ∈ 𝒜 (e_deg - 2))
    (hresN : HasDeletedRightThreeTCYResln 𝒜 he₀ v v₂ e_deg s' z' hz'_l hz'_d t' w hw_l hw_d
      N hN_l hN_d) :
    ∃ (Q' : Matrix K K' k) (Q'_inv : Matrix K' K k) (Q_mat : Matrix L I k) (Q_inv : Matrix I L k),
      Q' * Q'_inv = 1 ∧ Q'_inv * Q' = 1 ∧ Q_mat * Q_inv = 1 ∧ Q_inv * Q_mat = 1 ∧
      M = Q'.map (algebraMap k A) * N * Q_mat.map (algebraMap k A) := by
  have hproj (q : Q) : Projective (gradedRightProjSummand 𝒜 (he₀ q)) :=
    GradedModuleCat.projective_ofIdeal_span_singleton (op_idem (he.idem q)) _
  let _ : ∀ j : K, Projective ((gradedRightProjSummand 𝒜 (he₀ (s j))).shiftObj 1) :=
    fun j ↦ @GradedModuleCat.projective_shiftObj _ _ _ _ _ _ _ (hproj (s j)) 1
  let _ : ∀ j : K', Projective ((gradedRightProjSummand 𝒜 (he₀ (s' j))).shiftObj 1) :=
    fun j ↦ @GradedModuleCat.projective_shiftObj _ _ _ _ _ _ _ (hproj (s' j)) 1
  let dM₂ := gradedRightMatrixHom he₀ s t (e_deg - 1) 1 M hM_l
    (fun j i ↦ by convert hM_d j i using 2; omega)
  let dM₁ := gradedRightRowHom₀ he₀ s v 1 z hz_l hz_d
  let dN₂ := gradedRightMatrixHom he₀ s' t' (e_deg - 1) 1 N hN_l
    (fun k' ℓ ↦ by convert hN_d k' ℓ using 2; omega)
  let dN₁ := gradedRightRowHom₀ he₀ s' v 1 z' hz'_l hz'_d
  let π := gradedPositiveMulQuotientπ ((mem_oppositeGrading_iff 𝒜 0 (op (e v))).2 (he₀ v))
  obtain ⟨Φ₁, hΦ₁⟩ := lift_of_exact dM₁ dN₁ π hresN.2.2.2
    (GradedModuleCat.hom_ext hresM.2.2.2.linearMap_comp_eq_zero)
  obtain ⟨Ψ₁, hΨ₁⟩ := lift_of_exact dN₁ dM₁ π hresM.2.2.2
    (GradedModuleCat.hom_ext hresN.2.2.2.linearMap_comp_eq_zero)
  have hΦΨ₁ : Φ₁ ≫ Ψ₁ = 𝟙 _ := comp_eq_id_of_exact_bot he₀ he s dM₂ dM₁ hresM.2.2.1
    (rProjSum_piece_bot he₀ hneg t (by omega : (1 : ℤ) < e_deg - 1)) Φ₁ Ψ₁
    (by rw [Category.assoc, hΨ₁, hΦ₁])
  have hΨΦ₁ : Ψ₁ ≫ Φ₁ = 𝟙 _ := comp_eq_id_of_exact_bot he₀ he s' dN₂ dN₁ hresN.2.2.1
    (rProjSum_piece_bot he₀ hneg t' (by omega : (1 : ℤ) < e_deg - 1)) Ψ₁ Φ₁
    (by rw [Category.assoc, hΦ₁, hΨ₁])
  obtain ⟨C₁, _, hC₁⟩ := exists_scalarMatrix he₀ he hspan s s' 1 Φ₁
  obtain ⟨D₁, _, hD₁⟩ := exists_scalarMatrix he₀ he hspan s' s 1 Ψ₁
  have hDC₁ : D₁ * C₁ = 1 := scalarMatrix_mul_eq_one he₀ he he_ne hΦΨ₁ hC₁ hD₁
  have hCD₁ : C₁ * D₁ = 1 := scalarMatrix_mul_eq_one he₀ he he_ne hΨΦ₁ hD₁ hC₁
  obtain ⟨C₂, D₂, hCD₂, hDC₂, hsq⟩ := lift_step2 he he₀ hspan he_ne hneg hz_l hz_d hx_l hx_d
    hM_l hM_r hM_d hresM hz'_l hz'_d hw_l hw_d hN_l hN_r hN_d hresN
    Φ₁ Ψ₁ hΦ₁ hΨ₁ hΦΨ₁ hΨΦ₁ C₁ hC₁
  refine ⟨D₁, C₁, C₂, D₂, hDC₁, hCD₁, hCD₂, hDC₂, ?_⟩
  calc M = (1 : Matrix K K A) * M := (Matrix.one_mul M).symm
    _ = ((D₁ * C₁).map (algebraMap k A)) * M := by
        rw [hDC₁, Matrix.map_one _ (map_zero _) (map_one _)]
    _ = D₁.map (algebraMap k A) * N * C₂.map (algebraMap k A) := by
        rw [Matrix.map_mul, Matrix.mul_assoc, hsq, Matrix.mul_assoc]

/-- **standard Lean axioms Canonical Standardness Theorem for 3-tCY resolutions.** When two
deleted right
3-tCY resolutions of `e_v S` share the same degree-1 generators `(s, z)`, their relation matrices
satisfy `M = N * Q` for a two-sided invertible scalar matrix `Q`. -/
theorem exists_invertible_scalar_matrix_canonical_of_deletedRightThreeTCYResln {K I L : Type}
    [Finite K] [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
    {v v₁ v₂ : Q} {e_deg : ℤ}
    {s : K → Q} {z : K → A} (hz_l : ∀ j, e v * z j = z j) (hz_d : ∀ j, z j ∈ 𝒜 1)
    {t : I → Q} {x : I → A} (hx_l : ∀ i, e (t i) * x i = x i) (hx_d : ∀ i, x i ∈ 𝒜 1)
    {M : Matrix K I A} (hM_l : ∀ j i, e (s j) * M j i = M j i)
    (hM_r : ∀ j i, M j i * e (t i) = M j i) (hM_d : ∀ j i, M j i ∈ 𝒜 (e_deg - 2))
    {t' : L → Q} {w : L → A} (hw_l : ∀ ℓ, e (t' ℓ) * w ℓ = w ℓ) (hw_d : ∀ ℓ, w ℓ ∈ 𝒜 1)
    {N : Matrix K L A} (hN_l : ∀ k' ℓ, e (s k') * N k' ℓ = N k' ℓ)
    (hN_r : ∀ k' ℓ, N k' ℓ * e (t' ℓ) = N k' ℓ) (hN_d : ∀ k' ℓ, N k' ℓ ∈ 𝒜 (e_deg - 2))
    (hresM : let _ := Fintype.ofFinite K
      HasDeletedRightThreeTCYResln 𝒜 he₀ v v₁ e_deg s z hz_l hz_d t x hx_l hx_d M hM_l hM_d)
    (hresN : let _ := Fintype.ofFinite K
      HasDeletedRightThreeTCYResln 𝒜 he₀ v v₂ e_deg s z hz_l hz_d t' w hw_l hw_d N hN_l hN_d) :
    ∃ (Q_mat : Matrix L I k) (Q_inv : Matrix I L k),
      Q_mat * Q_inv = 1 ∧ Q_inv * Q_mat = 1 ∧ M = N * Q_mat.map (algebraMap k A) := by
  classical
  let _ := Fintype.ofFinite K
  obtain ⟨C₂, D₂, hCD₂, hDC₂, hsq⟩ := lift_step2 he he₀ hspan he_ne hneg hz_l hz_d hx_l hx_d
    hM_l hM_r hM_d hresM hz_l hz_d hw_l hw_d hN_l hN_r hN_d hresN
    (𝟙 _) (𝟙 _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
    (Category.id_comp _) (1 : Matrix K K k) (scalarMatrix_id he₀ s 1)
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul] at hsq
  exact ⟨C₂, D₂, hCD₂, hDC₂, hsq⟩

end StandardnessMain
end Standardness

/-! ### standard Lean axioms Balanced Quiver Corollary for 2-tCY Algebras -/

section BalancedQuiver
universe uk uA

/-- A finite quiver `Q` is **balanced** if every vertex has equal in-degree and out-degree. -/
def IsBalancedQuiver (Q : Type) [Quiver.{0} Q]
    [∀ v : Q, Fintype ((w : Q) × (w ⟶ v))] [∀ v : Q, Fintype ((w : Q) × (v ⟶ w))] : Prop :=
  ∀ v : Q, Fintype.card ((w : Q) × (w ⟶ v)) = Fintype.card ((w : Q) × (v ⟶ w))
theorem isBalancedQuiver_def (Q : Type) [Quiver.{0} Q]
    [∀ v : Q, Fintype ((w : Q) × (w ⟶ v))] [∀ v : Q, Fintype ((w : Q) × (v ⟶ w))] :
    IsBalancedQuiver Q ↔
      ∀ v : Q, Fintype.card ((w : Q) × (w ⟶ v)) = Fintype.card ((w : Q) × (v ⟶ w)) := Iff.rfl
@[grind =] theorem isBalancedQuiver_iff (Q : Type) [Quiver.{0} Q]
    [∀ v : Q, Fintype ((w : Q) × (w ⟶ v))] [∀ v : Q, Fintype ((w : Q) × (v ⟶ w))] :
    IsBalancedQuiver Q ↔
      ∀ v : Q, Fintype.card ((w : Q) × (w ⟶ v)) = Fintype.card ((w : Q) × (v ⟶ w)) := Iff.rfl

/-- A graded algebra automorphism `μ` sending `e v` to `e (σ v)` preserves `dim_k(e_v A_1)`. -/
theorem finrank_smul_grade_one_eq_of_isGradedAlgEquiv {k : Type uk} {A : Type uA}
    [Field k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
    {Q : Type} {e : Q → A} {μ : A ≃ₐ[k] A} (hμ : IsGradedAlgEquiv 𝒜 μ)
    {σ : Q ≃ Q} (hσ : ∀ v, μ (e v) = e (σ v)) (v : Q) :
    Module.finrank k ↥(e v • 𝒜 1) = Module.finrank k ↥(e (σ v) • 𝒜 1) :=
  LinearEquiv.finrank_eq
    { toFun := fun x ↦ ⟨μ x.1, by
        obtain ⟨a, ha, hx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 x.2
        exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨μ a, hμ 1 ha, by
          rw [smul_eq_mul, ← hx, smul_eq_mul, map_mul, hσ v]⟩⟩
      invFun := fun y ↦ ⟨μ.symm y.1, by
        obtain ⟨a, ha, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 y.2
        exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨μ.symm a, hμ.symm 1 ha, by
          rw [smul_eq_mul, ← hy, smul_eq_mul, map_mul, ← hσ v, AlgEquiv.symm_apply_apply]⟩⟩
      left_inv := fun x ↦ Subtype.ext (μ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (μ.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add μ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul μ c x.1) }

/-- **standard Lean axioms 2-tCY Balanced Quiver Theorem.** If `dim_k(e_u A_1) = d_in(u)`, a
graded
automorphism `μ` permutes the vertices via `σ`, and every vertex `v` admits a deleted 2-tCY
resolution whose degree-2 map indexes a `k`-basis of `e_{σ v} A_1`, then `Q` is balanced. -/
theorem isBalancedQuiver_of_deletedTwoTCYResln {k : Type uk} {A : Type uA}
    [Field k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
    {Q : Type} [Quiver.{0} Q]
    [∀ v : Q, Fintype ((w : Q) × (w ⟶ v))] [∀ v : Q, Fintype ((w : Q) × (v ⟶ w))]
    {e : Q → A} (he₀ : ∀ q, e q ∈ 𝒜 0)
    (hin : ∀ u : Q, Module.finrank k ↥(e u • 𝒜 1) = Fintype.card ((w : Q) × (w ⟶ u)))
    {μ : A ≃ₐ[k] A} (hμ : IsGradedAlgEquiv 𝒜 μ) {σ : Q ≃ Q} (hσ : ∀ v, μ (e v) = e (σ v))
    (hres : ∀ v : Q, ∃ (x y : ((w : Q) × (v ⟶ w)) → A)
      (hx_r : ∀ a, x a * e v = x a) (hx_d : ∀ a, x a ∈ 𝒜 1)
      (hy_r : ∀ a, y a * e a.1 = y a) (hy_d : ∀ a, y a ∈ 𝒜 1),
      HasDeletedTwoTCYResln 𝒜 he₀ v (σ v) Sigma.fst x hx_r hx_d y hy_r hy_d ∧
        Nonempty (Module.Basis ((w : Q) × (v ⟶ w)) k ↥(e (σ v) • 𝒜 1))) :
    IsBalancedQuiver Q := fun v ↦ by
  obtain ⟨_, _, _, _, _, _, -, ⟨b⟩⟩ := hres v
  rw [← hin v, finrank_smul_grade_one_eq_of_isGradedAlgEquiv hμ hσ v,
    Module.finrank_eq_card_basis b]
end BalancedQuiver

/-! ### Non-Vacuity `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses
universe u

private noncomputable def selfEnvEquiv (k : Type u) [CommRing k] :
    (k ⊗[k] kᵐᵒᵖ) ≃ₗ[k ⊗[k] kᵐᵒᵖ] Bimodule (AlgHom.id k k) where
  toFun r := r • Bimodule.of (AlgHom.id k k) 1
  invFun x := (Bimodule.of (AlgHom.id k k)).symm x ⊗ₜ[k] (1 : kᵐᵒᵖ)
  map_add' r₁ r₂ := add_smul r₁ r₂ _
  map_smul' r₁ r₂ := mul_smul r₁ r₂ _
  left_inv r := by
    induction r using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Bimodule.smul_of, AlgHom.id_apply, mul_one, LinearEquiv.symm_apply_apply]
      rw [mul_comm, ← smul_eq_mul, TensorProduct.smul_tmul, ← op_one, ← op_smul, smul_eq_mul,
        mul_one, op_unop]
    | add _ _ hr₁ hr₂ => simp [add_smul, TensorProduct.add_tmul, hr₁, hr₂]
  right_inv _ := by simp

private theorem selfEnv_mul_swap (k : Type u) [CommRing k] (w r : k ⊗[k] kᵐᵒᵖ) :
    selfEnvEquiv k (w * (envelopingSwap k k r).unop) = r • selfEnvEquiv k w := by
  induction r using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => rw [map_add, MulOpposite.unop_add, mul_add, map_add, h₁, h₂, add_smul]
  | tmul b a =>
    induction w using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, smul_add]
    | tmul c d =>
      simp only [envelopingSwap_tmul, unop_op, Algebra.TensorProduct.tmul_mul_tmul, selfEnvEquiv,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Bimodule.smul_of, AlgHom.id_apply,
        mul_one, unop_mul]
      congr 1; ring

/-- **Positive witness (0-tCY).** Every commutative ring `k` is `0`-tCY over itself with Nakayama
automorphism `AlgEquiv.refl`. -/
theorem isTwistedCalabiYau_zero_self (k : Type u) [CommRing k] :
    IsTwistedCalabiYau k k 0 (AlgEquiv.refl : k ≃ₐ[k] k) := by
  let P₀ : ModuleCat.{u} (k ⊗[k] kᵐᵒᵖ) := ModuleCat.of (k ⊗[k] kᵐᵒᵖ) (Bimodule (AlgHom.id k k))
  let Y : ModuleCat.{u} (k ⊗[k] kᵐᵒᵖ) := ModuleCat.of (k ⊗[k] kᵐᵒᵖ) (k ⊗[k] kᵐᵒᵖ)
  have : Module.Projective (k ⊗[k] kᵐᵒᵖ) (Bimodule (AlgHom.id k k)) :=
    Module.Projective.of_equiv (selfEnvEquiv k)
  have : Projective P₀ := ModuleCat.projective_of_categoryTheory_projective P₀
  have hfin : Module.Finite (k ⊗[k] kᵐᵒᵖ) P₀ := Module.Finite.equiv (selfEnvEquiv k)
  have hzero (n : ℕ) : IsZero ((ProjectiveResolution.self P₀).complex.X (n + 1)) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 P₀ (n + 1) (Nat.succ_ne_zero n)
  refine ⟨⟨ProjectiveResolution.self P₀, 1, fun n ↦ ?_, fun n hn ↦ ?_⟩, fun i hi ↦ ?_, ⟨?_⟩⟩
  · cases n with
    | zero => exact hfin
    | succ n => have := ModuleCat.subsingleton_of_isZero (hzero n); infer_instance
  · cases n with | zero => omega | succ n => exact ModuleCat.subsingleton_of_isZero (hzero n)
  · cases i with
    | zero => exact absurd rfl hi
    | succ n =>
      have := Ext.subsingleton_of_projective P₀ Y n
      exact (envelopingExtAddEquiv k k (n + 1)).toEquiv.subsingleton
  · exact LinearEquiv.toModuleIso
      ({ toFun := fun α ↦ selfEnvEquiv k
          ((Ext.addEquiv₀ (envelopingExtAddEquiv k k 0 α)).hom (Bimodule.of (AlgHom.id k k) 1))
         invFun := fun x ↦ (envelopingExtAddEquiv k k 0).symm <| Ext.addEquiv₀.symm <|
          ModuleCat.ofHom ((LinearMap.mulRight (k ⊗[k] kᵐᵒᵖ) ((selfEnvEquiv k).symm x)).comp
            (selfEnvEquiv k).symm.toLinearMap)
         map_add' := fun _ _ ↦ by
          dsimp only; rw [map_add, map_add, ModuleCat.hom_add, LinearMap.add_apply, map_add]
         map_smul' := fun r α ↦ by
          dsimp only; rw [envelopingExtAddEquiv_smul, ext_addEquiv₀_comp_mk₀, ModuleCat.hom_comp,
            LinearMap.comp_apply, envelopingRightMulEnd_apply, selfEnv_mul_swap]; rfl
         left_inv := fun α ↦ by
          apply (envelopingExtAddEquiv k k 0).injective; rw [AddEquiv.apply_symm_apply]
          apply Ext.addEquiv₀.injective; rw [AddEquiv.apply_symm_apply]
          refine ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
          change (selfEnvEquiv k).symm y * (selfEnvEquiv k).symm (selfEnvEquiv k
            ((Ext.addEquiv₀ (envelopingExtAddEquiv k k 0 α)).hom
              (Bimodule.of (AlgHom.id k k) 1))) =
            (Ext.addEquiv₀ (envelopingExtAddEquiv k k 0 α)).hom y
          rw [LinearEquiv.symm_apply_apply]
          conv_rhs => rw [← (selfEnvEquiv k).apply_symm_apply y]
          change _ = (Ext.addEquiv₀ (envelopingExtAddEquiv k k 0 α)).hom
            ((selfEnvEquiv k).symm y • Bimodule.of (AlgHom.id k k) 1)
          rw [map_smul, smul_eq_mul]
         right_inv := fun x ↦ by
          dsimp only; rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
          have h1 : (selfEnvEquiv k).symm (Bimodule.of (AlgHom.id k k) 1) = 1 :=
            (selfEnvEquiv k).injective (by simp [selfEnvEquiv])
          change selfEnvEquiv k
            ((selfEnvEquiv k).symm (Bimodule.of (AlgHom.id k k) 1) * (selfEnvEquiv k).symm x) = x
          rw [h1, one_mul, LinearEquiv.apply_symm_apply] } :
        envelopingExtModule k k 0 ≃ₗ[k ⊗[k] kᵐᵒᵖ] Bimodule (AlgHom.id k k))

/-- **Positive graded witness (0-tCY).** Every commutative ring `k` with trivial `ℤ`-grading is
twisted graded `0`-Calabi–Yau with Nakayama automorphism `AlgEquiv.refl`. -/
theorem isTwistedGradedCY_zero_self (k : Type u) [CommRing k] :
    IsTwistedGradedCY 0 (trivialGrading k k) (AlgEquiv.refl : k ≃ₐ[k] k) :=
  ⟨isTwistedCalabiYau_zero_self k, isGradedAlgEquiv_refl _⟩

/-- **Negative witness for `IsTwistedCalabiYau`.** A nontrivial commutative ring `k` is never
`d`-tCY over itself for `d ≠ 0`. -/
theorem not_isTwistedCalabiYau_self_of_ne_zero (k : Type u) [CommRing k] [Nontrivial k]
    {d : ℕ} (hd : d ≠ 0) (μ : k ≃ₐ[k] k) : ¬ IsTwistedCalabiYau k k d μ := fun h ↦ by
  have : Subsingleton (envelopingExtModule k k 0) := h.2.1 0 hd.symm
  obtain ⟨iso⟩ := (isTwistedCalabiYau_zero_self k).2.2
  have : Subsingleton (Bimodule (AlgHom.id k k)) := iso.toLinearEquiv.symm.toEquiv.subsingleton
  exact not_subsingleton k (Bimodule.of (AlgHom.id k k)).toEquiv.subsingleton

/-- Total-degree `ℤ`-grading on `MvPolynomial (Fin 2) k`, extended by zero to negative degrees. -/
noncomputable abbrev mvPolyFinTwoGrading (k : Type u) [CommRing k] :
    ℤ → Submodule k (MvPolynomial (Fin 2) k) :=
  Graded.extendByZero (MvPolynomial.homogeneousSubmodule (Fin 2) k)
noncomputable instance instGradedAlgebraMvPolyFinTwo (k : Type u) [CommRing k] :
    GradedAlgebra (mvPolyFinTwoGrading k) :=
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  Graded.gradedAlgebraExtendByZero (MvPolynomial.homogeneousSubmodule (Fin 2) k)
private lemma X_mem_mvPolyFinTwoGrading (k : Type u) [CommRing k] (i : Fin 2) :
    MvPolynomial.X i ∈ mvPolyFinTwoGrading k 1 := by
  change MvPolynomial.X i ∈
    Graded.extendByZero (MvPolynomial.homogeneousSubmodule (Fin 2) k) (1 : ℕ)
  rw [Graded.extendByZero_natCast]; exact MvPolynomial.isHomogeneous_X k i

/-- **Positive 2-tCY Koszul resolution witness.** Over any field `k`, `k[X₀, X₁]` admits the
canonical 1-vertex deleted 2-tCY graded projective resolution
`0 → A(-2) →[(X₁, -X₀)] A(-1) ⊕ A(-1) →[(X₀, X₁)^T] A → k → 0`. -/
theorem hasDeletedTwoTCYResln_mvPolynomial_fin_two (k : Type u) [Field k] :
    let 𝒜 := mvPolyFinTwoGrading k
    let e : PUnit → MvPolynomial (Fin 2) k := fun _ ↦ 1
    let he₀ : ∀ q : PUnit, e q ∈ 𝒜 0 := fun _ ↦ SetLike.GradedOne.one_mem
    let x : Fin 2 → MvPolynomial (Fin 2) k := ![MvPolynomial.X 0, MvPolynomial.X 1]
    let y : Fin 2 → MvPolynomial (Fin 2) k := ![MvPolynomial.X 1, -MvPolynomial.X 0]
    HasDeletedTwoTCYResln 𝒜 he₀ () () (fun _ ↦ ()) x (fun _ ↦ mul_one _)
      (fun i ↦ by fin_cases i <;> exact X_mem_mvPolyFinTwoGrading k _) y (fun _ ↦ mul_one _)
      (fun i ↦ by
        fin_cases i
        · exact X_mem_mvPolyFinTwoGrading k 1
        · exact neg_mem (X_mem_mvPolyFinTwoGrading k 0)) := by
  intro 𝒜 e he₀ x y
  let hx_d : ∀ i, x i ∈ 𝒜 1 := fun i ↦ by fin_cases i <;> exact X_mem_mvPolyFinTwoGrading k _
  have hX0_ne : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hX1_ne : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ≠ 0 := MvPolynomial.X_ne_zero 1
  refine ⟨fun a b hab ↦ Subtype.ext ?_, fun z ↦ ?_, fun p ↦ ?_⟩
  · have h0 := congrArg (fun z ↦ (z 0 : MvPolynomial (Fin 2) k)) hab
    rw [coe_gradedLeftRowHom_apply, coe_gradedLeftRowHom_apply] at h0
    exact mul_right_cancel₀ hX1_ne (by simpa [y] using h0)
  · have hval : ((gradedLeftColHom₀ he₀ (fun _ ↦ ()) () 1 x (fun _ ↦ mul_one _) hx_d).hom z :
        MvPolynomial (Fin 2) k) = (z 0 : MvPolynomial (Fin 2) k) * MvPolynomial.X 0 +
          (z 1 : MvPolynomial (Fin 2) k) * MvPolynomial.X 1 := by
      rw [coe_gradedLeftColHom₀_apply, Fin.sum_univ_two]; rfl
    refine ⟨fun hz ↦ ?_, ?_⟩
    · have h0 : (z 0 : MvPolynomial (Fin 2) k) * MvPolynomial.X 0 +
          (z 1 : MvPolynomial (Fin 2) k) * MvPolynomial.X 1 = 0 := by
        rw [← hval, hz, ZeroMemClass.coe_zero]
      let φ := MvPolynomial.finSuccEquiv k 1
      have hφX0 : φ (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
      have hφX1 : φ (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) :=
        MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
      have hφ0 : φ (z 0 : MvPolynomial (Fin 2) k) * Polynomial.X +
          φ (z 1 : MvPolynomial (Fin 2) k) * Polynomial.C (MvPolynomial.X 0) = 0 := by
        simpa [map_add, map_mul, hφX0, hφX1] using congrArg φ h0
      have hc0 : (φ (z 1 : MvPolynomial (Fin 2) k)).coeff 0 = 0 := by
        have h := congrArg (fun p ↦ p.coeff 0) hφ0
        simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X_zero, zero_add,
          Polynomial.coeff_mul_C, Polynomial.coeff_zero] at h
        exact mul_right_cancel₀ (MvPolynomial.X_ne_zero 0) (by simpa using h)
      let a : MvPolynomial (Fin 2) k := φ.symm (-(φ (z 1 : MvPolynomial (Fin 2) k)).divX)
      have ha1 : a * (-MvPolynomial.X 0) = (z 1 : MvPolynomial (Fin 2) k) := by
        apply φ.injective
        simp only [a, map_mul, map_neg, AlgEquiv.apply_symm_apply, hφX0, neg_mul, mul_neg, neg_neg]
        have hdiv := Polynomial.X_mul_divX_add (φ (z 1 : MvPolynomial (Fin 2) k))
        rw [hc0, map_zero, add_zero, mul_comm] at hdiv; exact hdiv
      have ha0 : a * MvPolynomial.X 1 = (z 0 : MvPolynomial (Fin 2) k) := by
        apply mul_right_cancel₀ hX0_ne
        have : a * MvPolynomial.X 1 * MvPolynomial.X 0 +
            (z 1 : MvPolynomial (Fin 2) k) * MvPolynomial.X 1 = 0 := by rw [← ha1]; ring
        linear_combination this - h0
      refine ⟨⟨a, Ideal.mem_span_singleton'.2 ⟨a, mul_one a⟩⟩, DFinsupp.ext fun i ↦ Subtype.ext ?_⟩
      rw [coe_gradedLeftRowHom_apply]; fin_cases i <;> assumption
    · rintro ⟨a, rfl⟩; apply Subtype.ext
      rw [hval, coe_gradedLeftRowHom_apply, coe_gradedLeftRowHom_apply, ZeroMemClass.coe_zero]
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · rw [gradedPositiveMulQuotientπ_hom, gradedPositiveMulQuotientMk_eq_zero_iff]
    refine ⟨fun hp ↦ ?_, ?_⟩
    · have hle : gradedPositiveMulIdeal 𝒜 (e ()) ≤
          Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) k)) := by
        refine (gradedPositiveMulIdeal_le_iff 𝒜).2 fun q hq r hr ↦ ?_
        rw [mul_one]
        have hr' : r ∈ Graded.extendByZero (MvPolynomial.homogeneousSubmodule (Fin 2) k)
            (q.toNat : ℤ) := (Int.toNat_of_nonneg hq.le).symm ▸ hr
        rw [Graded.extendByZero_natCast] at hr'; rw [MvPolynomial.as_sum r]
        refine Ideal.sum_mem _ fun m hm ↦ ?_
        have hm0 : m ≠ 0 := fun h ↦ MvPolynomial.mem_support_iff.1 hm <|
          h ▸ MvPolynomial.IsHomogeneous.coeff_eq_zero hr' (by simp; omega)
        have ⟨i, hi⟩ : ∃ i : Fin 2, 1 ≤ m i := by
          by_contra h; push Not at h
          exact hm0 (Finsupp.ext fun i ↦ Nat.lt_one_iff.1 (h i))
        have hmul : MvPolynomial.monomial m (r.coeff m) =
            MvPolynomial.monomial (m - Finsupp.single i 1) (r.coeff m) * MvPolynomial.X i := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
            tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi)]
        rw [hmul]; refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_); fin_cases i <;> simp
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (hle hp)
      let M2 : Fin 2 → Type u := fun _ ↦ (Ideal.span {(1 : MvPolynomial (Fin 2) k)} : Ideal _)
      refine ⟨(DirectSum.linearEquivFunOnFintype (MvPolynomial (Fin 2) k) (Fin 2) M2).symm
        ![⟨a, Ideal.mem_span_singleton'.2 ⟨a, mul_one a⟩⟩,
          ⟨b, Ideal.mem_span_singleton'.2 ⟨b, mul_one b⟩⟩], Subtype.ext ?_⟩
      rw [coe_gradedLeftColHom₀_apply, Fin.sum_univ_two]
      change ((_ : M2 0) : MvPolynomial (Fin 2) k) * MvPolynomial.X 0 +
        ((_ : M2 1) : MvPolynomial (Fin 2) k) * MvPolynomial.X 1 = (p : MvPolynomial (Fin 2) k)
      rw [directSum_symm_apply, directSum_symm_apply]; exact hab
    · rintro ⟨z, rfl⟩
      rw [coe_gradedLeftColHom₀_apply]; refine Ideal.sum_mem _ fun i _ ↦ ?_
      have hmul := mul_mem_gradedPositiveMulIdeal 𝒜 (e := e ()) zero_lt_one (hx_d i)
      rw [mul_one] at hmul; exact Ideal.mul_mem_left _ _ hmul

/-- For any finite quiver `Q` over a field `k`, `dim_k(e_u A_1)` equals the in-degree of `u`. -/
theorem finrank_vertexIdempotent_smul_integerGrade_one (k : Type u) [Field k]
    (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ u v : Q, Fintype (u ⟶ v)] (u : Q) :
    Module.finrank k ↥(PathAlgebra.vertexIdempotent k u • PathAlgebra.integerGrade k Q 1) =
      Fintype.card ((w : Q) × (w ⟶ u)) := by
  have heq : PathAlgebra.vertexIdempotent k u • PathAlgebra.integerGrade k Q 1 =
      PathAlgebra.pathsInto k 1 u := by
    ext x; rw [Submodule.mem_smul_pointwise_iff_exists, PathAlgebra.mem_pathsInto_iff]
    refine ⟨fun ⟨y, hy, hx⟩ ↦ ?_, fun ⟨hx, hux⟩ ↦
      ⟨x, by rwa [← Nat.cast_one, PathAlgebra.integerGrade_ofNat], hux⟩⟩
    rw [← hx]; rw [← Nat.cast_one, PathAlgebra.integerGrade_ofNat] at hy
    exact ⟨PathAlgebra.pathsInto_le_grade 1 u (PathAlgebra.vertexIdempotent_mul_mem_pathsInto u hy),
      by rw [smul_eq_mul, ← mul_assoc, PathAlgebra.vertexIdempotent_mul_self]⟩
  rw [heq, PathAlgebra.finrank_pathsInto k 1 u]
  let e_path : {p : Σ s : Q, Quiver.Path s u // p.2.length = 1} ≃ ((w : Q) × (w ⟶ u)) :=
    { toFun := fun ⟨⟨s, p⟩, hp⟩ ↦ match p, hp with | .cons .nil a, _ => ⟨s, a⟩
      invFun := fun ⟨w, a⟩ ↦ ⟨⟨w, a.toPath⟩, Quiver.Path.length_toPath a⟩
      left_inv := fun ⟨⟨s, p⟩, hp⟩ ↦ by
        cases p with
        | nil => simp at hp
        | cons q a => cases q with | nil => rfl | cons _ _ => simp at hp
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr e_path, Nat.card_eq_fintype_card]

/-- The 2-vertex unbalanced quiver `0 ⟶ 1` with a single arrow. -/
abbrev ArrowQuiver : Type := Fin 2
instance instQuiverArrowQuiver : Quiver.{0} ArrowQuiver where
  Hom i j := match i, j with | 0, 1 => PUnit | _, _ => PEmpty
instance instFintypeArrowQuiverHom (i j : ArrowQuiver) : Fintype (i ⟶ j) :=
  match i, j with
  | ⟨0, _⟩, ⟨1, _⟩ => inferInstanceAs (Fintype PUnit)
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => inferInstanceAs (Fintype PEmpty)

/-- `ArrowQuiver` is not balanced: vertex `0` has in-degree `0` and out-degree `1`. -/
theorem not_isBalancedQuiver_arrowQuiver : ¬ IsBalancedQuiver ArrowQuiver := fun h ↦ by
  have h0 := h 0
  have hin : Fintype.card ((w : ArrowQuiver) × (w ⟶ (0 : ArrowQuiver))) = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun ⟨w, a⟩ ↦ by fin_cases w <;> exact a.elim⟩
  have hout : 0 < Fintype.card ((w : ArrowQuiver) × ((0 : ArrowQuiver) ⟶ w)) :=
    Fintype.card_pos_iff.2 ⟨⟨1, PUnit.unit⟩⟩
  omega

/-- **Negative witness for 2-tCY resolutions.** Over any field `k`, the path algebra of the
unbalanced quiver `0 ⟶ 1` admits no vertex-permuting graded automorphism with deleted 2-tCY
resolutions whose degree-2 maps form bases of `e_{σ v} A_1`. -/
theorem not_hasDeletedTwoTCYResln_arrowQuiver (k : Type u) [Field k] :
    let _ := PathAlgebra.integerGradedAlgebra k ArrowQuiver
    ¬ ∃ (μ : pathAlgebra k ArrowQuiver ≃ₐ[k] pathAlgebra k ArrowQuiver)
        (σ : ArrowQuiver ≃ ArrowQuiver),
      IsGradedAlgEquiv (PathAlgebra.integerGrade k ArrowQuiver) μ ∧
      (∀ v, μ (PathAlgebra.vertexIdempotent k v) = PathAlgebra.vertexIdempotent k (σ v)) ∧
      (∀ v : ArrowQuiver,
        ∃ (x y : ((w : ArrowQuiver) × (v ⟶ w)) → pathAlgebra k ArrowQuiver)
          (hx_r : ∀ a, x a * PathAlgebra.vertexIdempotent k v = x a)
          (hx_d : ∀ a, x a ∈ PathAlgebra.integerGrade k ArrowQuiver 1)
          (hy_r : ∀ a, y a * PathAlgebra.vertexIdempotent k a.1 = y a)
          (hy_d : ∀ a, y a ∈ PathAlgebra.integerGrade k ArrowQuiver 1),
          HasDeletedTwoTCYResln (PathAlgebra.integerGrade k ArrowQuiver)
            (PathAlgebra.vertexIdempotent_mem_integerGrade_zero k ArrowQuiver) v (σ v)
            Sigma.fst x hx_r hx_d y hy_r hy_d ∧
          Nonempty (Module.Basis ((w : ArrowQuiver) × (v ⟶ w)) k
            ↥(PathAlgebra.vertexIdempotent k (σ v) •
              PathAlgebra.integerGrade k ArrowQuiver 1))) := by
  intro _ ⟨μ, σ, hμ, hσ, hres⟩
  exact not_isBalancedQuiver_arrowQuiver
    (isBalancedQuiver_of_deletedTwoTCYResln
      (PathAlgebra.vertexIdempotent_mem_integerGrade_zero k ArrowQuiver)
      (finrank_vertexIdempotent_smul_integerGrade_one k ArrowQuiver) hμ hσ hres)
end Witnesses
end TauCeti
