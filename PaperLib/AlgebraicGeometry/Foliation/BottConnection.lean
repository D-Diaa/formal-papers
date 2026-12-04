module

public import PaperLib.LinearAlgebra.Submodule.Saturation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Derivation.Lie

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.Localization

/-!
# Saturated Submodules, Involutive Derivations, and Bott's Partial Connection

This module develops the module-theoretic and Lie-algebraic foundations of algebraic foliations
on commutative algebras, extending `PaperLib.LinearAlgebra.Submodule.Saturation`:

1. **Quotient torsion-freeness, kernel saturation, and closure operator**: over an arbitrary ring
   `R`, a submodule `F : Submodule R E` is saturated (`F.IsSaturated`) if and only if the quotient
   `E ⧸ F` satisfies `Module.IsTorsionFree R (E ⧸ F)`, and the kernel of any linear map into a
   torsion-free module is saturated. Over a commutative semiring, `Submodule.saturation` packages
   as a bundled `ClosureOperator (Submodule R E)` whose closed elements are the saturated
   submodules.
2. **Reflexivity of saturated submodules over integral domains**: if `E` is a finitely generated
   reflexive module over an integral domain `R`, then every saturated submodule `F ≤ E` is
   reflexive (`Module.IsReflexive R F`), proved via base change to `FractionRing R` and denominator
   clearing; conversely, `(X) ≤ ℚ[X]` is free of rank one (hence reflexive) yet not saturated.
3. **Involutive derivation submodules, algebraic foliations, and Bott's partial connection**: for a
   commutative `k`-algebra `A`, we establish the `A`-scalar Leibniz-bracket identities on
   `Derivation k A A`, define involutive submodules (`Derivation.IsInvolutive`) and algebraic
   foliations (`Derivation.IsAlgebraicFoliation`), prove intersection closure and automatic
   rank-one involutivity, separate involutivity and saturation on `MvPolynomial (Fin 3) ℚ`, and
   construct Bott's flat partial connection `Derivation.bottConnection` on `Derivation k A A ⧸ F`.

## Main declarations

* `Submodule.isSaturated_iff_moduleIsTorsionFree_quotient`: over any ring `R`, `F.IsSaturated`
  holds if and only if `Module.IsTorsionFree R (E ⧸ F)`.
* `LinearMap.isSaturated_ker`: the kernel of a linear map into a torsion-free module is saturated.
* `Submodule.saturationClosureOperator`: `Submodule.saturation` bundled as a `ClosureOperator` on
  `Submodule R E`.
* `Submodule.IsSaturated.isReflexive`: every saturated submodule of a finitely generated reflexive
  module over an integral domain is reflexive.
* `Derivation.IsInvolutive`: predicate that an `A`-submodule `F` of `Derivation k A A` is closed
  under the commutator Lie bracket.
* `Derivation.IsAlgebraicFoliation`: predicate that `F` is both saturated and involutive.
* `Derivation.bottConnection`: Bott's `A`-linear flat partial connection along an involutive
  submodule `F` acting by `k`-linear endomorphisms on `Derivation k A A ⧸ F`.
-/

public section

open scoped nonZeroDivisors TensorProduct

/-! ### Quotient torsion-freeness, kernel saturation, closure operator, and reflexivity -/

namespace Submodule

section Ring

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- Over an arbitrary ring `R`, a submodule `F` of an `R`-module `E` is saturated (`F.IsSaturated`)
if and only if the quotient `R`-module `E ⧸ F` is torsion-free (`Module.IsTorsionFree R (E ⧸ F)`),
meaning scalar multiplication by every two-sided regular element of `R` is injective on `E ⧸ F`. -/
theorem isSaturated_iff_moduleIsTorsionFree_quotient {F : Submodule R E} :
    F.IsSaturated ↔ Module.IsTorsionFree R (E ⧸ F) := by
  rw [isSaturated_def, isSaturatedBy_def]
  refine ⟨fun hF ↦ ⟨fun r hr q₁ q₂ hq ↦ ?_⟩, fun htf r hr x hrx ↦ ?_⟩
  · revert hq
    refine Quotient.induction_on _ q₁ fun x₁ ↦ Quotient.induction_on _ q₂ fun x₂ hq ↦ ?_
    have hq' : r • (Quotient.mk x₁ : E ⧸ F) = r • (Quotient.mk x₂ : E ⧸ F) := hq
    have hmem : r • (x₁ - x₂) ∈ F := by
      rw [← Quotient.mk_eq_zero, Quotient.mk_smul, Quotient.mk_sub, smul_sub, sub_eq_zero]
      exact hq'
    have hx : x₁ - x₂ ∈ F := hF (isRegular_iff_mem_nonZeroDivisors.mp hr) hmem
    exact (Quotient.eq F).mpr hx
  · have hr' : IsRegular r := isRegular_iff_mem_nonZeroDivisors.mpr hr
    have hq : r • F.mkQ x = 0 := by
      rw [← map_smul, mkQ_apply, Quotient.mk_eq_zero]
      exact hrx
    have hx0 : F.mkQ x = 0 := hr'.smul_eq_zero_iff_right.mp hq
    rwa [mkQ_apply, Quotient.mk_eq_zero] at hx0

/-- Over an arbitrary ring `R`, the zero submodule `⊥` of `E` is saturated if and only if `E` is
torsion-free over `R`. -/
@[simp, grind =]
theorem isSaturated_bot_iff_isTorsionFree :
    (⊥ : Submodule R E).IsSaturated ↔ Module.IsTorsionFree R E := by
  rw [isSaturated_iff_moduleIsTorsionFree_quotient]
  let e : (E ⧸ (⊥ : Submodule R E)) ≃ₗ[R] E := quotEquivOfEqBot ⊥ rfl
  exact ⟨fun _ ↦ Function.Injective.moduleIsTorsionFree e.symm e.symm.injective
      (fun r x ↦ e.symm.map_smul r x),
    fun _ ↦ Function.Injective.moduleIsTorsionFree e e.injective (fun r x ↦ e.map_smul r x)⟩

end Ring

section CommSemiring

variable {R E : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]

/-- Scalar saturation with respect to `R⁰` bundled as a `ClosureOperator` on `Submodule R E`, whose
closed elements are precisely the saturated submodules. -/
def saturationClosureOperator : ClosureOperator (Submodule R E) where
  toFun := saturation
  monotone' _ _ h := saturation_mono h
  le_closure' := le_saturation
  idempotent' := saturation_saturation
  IsClosed F := F.IsSaturated
  isClosed_iff := isSaturated_iff_saturation_eq_self

/-- Definitional unfolding of `Submodule.saturationClosureOperator`. -/
theorem saturationClosureOperator_def :
    (saturationClosureOperator : ClosureOperator (Submodule R E)) =
      { toFun := saturation
        monotone' := fun _ _ h ↦ saturation_mono h
        le_closure' := le_saturation
        idempotent' := saturation_saturation
        IsClosed := fun F ↦ F.IsSaturated
        isClosed_iff := isSaturated_iff_saturation_eq_self } := by
  rfl

/-- Applying `Submodule.saturationClosureOperator` to `F` returns `F.saturation`. -/
@[simp, grind =]
theorem saturationClosureOperator_apply (F : Submodule R E) :
    saturationClosureOperator F = F.saturation := by
  rfl

/-- A submodule `F` is closed for `Submodule.saturationClosureOperator` if and only if
`F.IsSaturated`. -/
@[simp, grind =]
theorem saturationClosureOperator_isClosed_iff {F : Submodule R E} :
    saturationClosureOperator.IsClosed F ↔ F.IsSaturated := by
  rfl

end CommSemiring

section Reflexive

/-- Clear denominators for an `R`-linear map from a finitely generated `R`-module into
`FractionRing R` over an integral domain `R`. -/
private lemma exists_ne_zero_and_dual_of_linearMap_fractionRing
    {R E : Type*} [CommRing R] [IsDomain R] [AddCommGroup E] [Module R E] [Module.Finite R E]
    (α : E →ₗ[R] FractionRing R) :
    ∃ s : R, s ≠ 0 ∧ ∃ μ : Module.Dual R E,
      ∀ z : E, algebraMap R (FractionRing R) (μ z) = s • α z := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := E)
  obtain ⟨⟨s, hs⟩, hg⟩ := IsLocalization.exist_integer_multiples R⁰ S (fun e ↦ α e)
  have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
  have hmem : ∀ z : E, (s • α) z ∈ LinearMap.range (Algebra.linearMap R (FractionRing R)) := by
    intro z
    have hz : z ∈ Submodule.span R (S : Set E) := by
      rw [hS]
      trivial
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun r x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) hz
    obtain ⟨r, hr⟩ := hg x hx
    exact ⟨r, hr⟩
  let e := LinearEquiv.ofInjective (Algebra.linearMap R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R))
  refine ⟨s, hs0, e.symm.toLinearMap ∘ₗ (s • α).codRestrict _ hmem, fun z ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨(s • α) z, hmem z⟩)

/-- Every saturated submodule `F` of a finitely generated reflexive module `E` over an integral
domain `R` is itself reflexive (`Module.IsReflexive R F`). -/
theorem IsSaturated.isReflexive {R E : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup E] [Module R E] [Module.Finite R E] [Module.IsReflexive R E]
    {F : Submodule R E} (hF : F.IsSaturated) : Module.IsReflexive R F where
  bijective_dual_eval' := by
    let i : F →ₗ[R] E := F.subtype
    refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_, fun Φ ↦ ?_⟩
    · have hev : Module.Dual.eval R E (i y) = 0 := by
        ext μ
        exact LinearMap.congr_fun hy (μ ∘ₗ i)
      exact F.injective_subtype ((Module.bijective_dual_eval R E).injective
        (hev.trans (map_zero _).symm))
    · obtain ⟨x, hx⟩ := (Module.bijective_dual_eval R E).surjective (Φ ∘ₗ i.dualMap)
      have hx_apply : ∀ μ : Module.Dual R E, μ x = Φ (μ ∘ₗ i) := fun μ ↦
        LinearMap.congr_fun hx μ
      let K := FractionRing R
      have : Module.Flat R K := IsLocalization.flat K R⁰
      let W : Submodule K (K ⊗[R] E) := F.baseChange K
      have hxW : (1 : K) ⊗ₜ[R] x ∈ W := by
        by_contra hxW
        obtain ⟨ψ, hψx, hWker⟩ := Submodule.exists_le_ker_of_notMem hxW
        obtain ⟨s, hs0, μ, hμ⟩ := exists_ne_zero_and_dual_of_linearMap_fractionRing
          (ψ.restrictScalars R ∘ₗ TensorProduct.mk R K E 1)
        have hμi : μ ∘ₗ i = 0 := by
          ext w
          apply IsFractionRing.injective R K
          rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, hμ (i w)]
          have hwW : (1 : K) ⊗ₜ[R] (w : E) ∈ W := Submodule.tmul_mem_baseChange_of_mem 1 w.2
          have hψw : ψ ((1 : K) ⊗ₜ[R] (w : E)) = 0 := hWker hwW
          simp [i, hψw]
        have hμx : μ x = 0 := by rw [hx_apply, hμi, map_zero]
        have hsψ : s • ψ ((1 : K) ⊗ₜ[R] x) = 0 := by
          have := hμ x
          simpa [hμx] using this.symm
        rw [Algebra.smul_def, mul_eq_zero] at hsψ
        rcases hsψ with hsK | hψ0
        · exact hs0 ((map_eq_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mp hsK)
        · exact hψx hψ0
      obtain ⟨v, hv⟩ : ∃ v : K ⊗[R] F, F.toBaseChange K v = ⟨(1 : K) ⊗ₜ[R] x, hxW⟩ :=
        F.toBaseChange_surjective K ⟨(1 : K) ⊗ₜ[R] x, hxW⟩
      obtain ⟨⟨y₀, t⟩, htv⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K F 1) v
      have htx : (1 : K) ⊗ₜ[R] ((t : R) • x) = (1 : K) ⊗ₜ[R] (y₀ : E) := by
        have h1 : (F.toBaseChange K v : K ⊗[R] E) = (1 : K) ⊗ₜ[R] x :=
          congrArg Subtype.val hv
        have htv' : (t : R) • v = (1 : K) ⊗ₜ[R] y₀ := htv
        calc
          (1 : K) ⊗ₜ[R] ((t : R) • x) = (t : R) • ((1 : K) ⊗ₜ[R] x) :=
            (TensorProduct.mk R K E 1).map_smul (t : R) x
          _ = (t : R) • (F.toBaseChange K v : K ⊗[R] E) := by rw [h1]
          _ = ((t : R) • F.toBaseChange K v : W) := rfl
          _ = (F.toBaseChange K ((t : R) • v) : K ⊗[R] E) := by
            rw [LinearMap.map_smul_of_tower]
          _ = (F.toBaseChange K ((1 : K) ⊗ₜ[R] y₀) : K ⊗[R] E) := by rw [htv']
          _ = (1 : K) ⊗ₜ[R] (y₀ : E) := rfl
      obtain ⟨u, hux⟩ :=
        IsLocalizedModule.exists_of_eq (S := R⁰) (f := TensorProduct.mk R K E 1) htx
      have hxF : x ∈ F := by
        have hut : ((u * t : R⁰) : R) ∈ R⁰ := (u * t).2
        have hmem : ((u * t : R⁰) : R) • x ∈ F := by
          change ((u : R) * (t : R)) • x ∈ F
          rw [mul_smul]
          have hux' : (u : R) • ((t : R) • x) = (u : R) • (y₀ : E) := hux
          rw [hux']
          exact F.smul_mem (u : R) y₀.2
        exact ((isSaturatedBy_def F R⁰).mp ((isSaturated_def F).mp hF)) hut hmem
      let y : F := ⟨x, hxF⟩
      refine ⟨y, ?_⟩
      ext φ
      let φR : F →ₗ[R] K := (Algebra.linearMap R K).comp φ
      let φK : W →ₗ[K] K :=
        (LinearMap.liftBaseChange K φR) ∘ₗ
          (Submodule.toBaseChange.toLinearEquiv K F).symm.toLinearMap
      obtain ⟨φtilde, hφtilde⟩ := LinearMap.exists_extend φK
      obtain ⟨s', hs'0, μ', hμ'⟩ := exists_ne_zero_and_dual_of_linearMap_fractionRing
        (φtilde.restrictScalars R ∘ₗ TensorProduct.mk R K E 1)
      have hμ'i : μ' ∘ₗ i = s' • φ := by
        ext w
        apply IsFractionRing.injective R K
        have hw1 := hμ' (i w)
        simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars,
          TensorProduct.mk_apply] at hw1
        have hw2 : φtilde ((1 : K) ⊗ₜ[R] (i w)) = algebraMap R K (φ w) := by
          change φtilde ((1 : K) ⊗ₜ[R] (w : E)) = algebraMap R K (φ w)
          have hw0 := LinearMap.congr_fun hφtilde ⟨(1 : K) ⊗ₜ[R] (w : E),
            Submodule.tmul_mem_baseChange_of_mem 1 w.2⟩
          simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hw0
          rw [hw0]
          change LinearMap.liftBaseChange K φR
            ((Submodule.toBaseChange.toLinearEquiv K F).symm
              ⟨(1 : K) ⊗ₜ[R] (w : E), Submodule.tmul_mem_baseChange_of_mem 1 w.2⟩) =
            algebraMap R K (φ w)
          rw [Submodule.toBaseChange.toLinearEquiv_symm_apply,
            LinearMap.liftBaseChange_tmul, one_smul]
          rfl
        rw [LinearMap.comp_apply, hw1, hw2, LinearMap.smul_apply, smul_eq_mul, map_mul,
          Algebra.smul_def]
      have hs'eq : s' * φ y = s' * Φ φ := by
        calc
          s' * φ y = (s' • φ) y := rfl
          _ = (μ' ∘ₗ i) y := by rw [← hμ'i]
          _ = μ' x := rfl
          _ = Φ (μ' ∘ₗ i) := hx_apply μ'
          _ = Φ (s' • φ) := by rw [hμ'i]
          _ = s' * Φ φ := by rw [map_smul, smul_eq_mul]
      exact mul_left_cancel₀ hs'0 hs'eq

/-- A reflexive submodule of a finitely generated free module over an integral domain need not be
saturated: the principal ideal `(X)` in `ℚ[X]` is free of rank one (hence reflexive) over `ℚ[X]`
yet not saturated. -/
theorem isReflexive_and_not_isSaturated_span_X :
    Module.IsReflexive (Polynomial ℚ)
      (Ideal.span {Polynomial.X} : Submodule (Polynomial ℚ) (Polynomial ℚ)) ∧
    ¬ (Ideal.span {Polynomial.X} : Submodule (Polynomial ℚ) (Polynomial ℚ)).IsSaturated := by
  let F : Submodule (Polynomial ℚ) (Polynomial ℚ) := Ideal.span {Polynomial.X}
  refine ⟨?_, ?_⟩
  · let f : Polynomial ℚ →ₗ[Polynomial ℚ] Polynomial ℚ :=
      LinearMap.toSpanSingleton (Polynomial ℚ) (Polynomial ℚ) Polynomial.X
    have hf_inj : Function.Injective f := fun p q hpq ↦
      mul_right_cancel₀ Polynomial.X_ne_zero (by simpa [f] using hpq)
    have hf_range : LinearMap.range f = F :=
      (LinearMap.span_singleton_eq_range (Polynomial ℚ) (Polynomial ℚ) Polynomial.X).symm
    exact Module.equiv (LinearEquiv.ofInjective f hf_inj ≪≫ₗ LinearEquiv.ofEq _ _ hf_range)
  · intro hsat
    have hmem : (Polynomial.X : Polynomial ℚ) • (1 : Polynomial ℚ) ∈ F := by
      rw [smul_eq_mul, mul_one]
      exact Ideal.subset_span rfl
    have h1 : (1 : Polynomial ℚ) ∈ F :=
      isSaturated_iff_forall_ne_zero.mp hsat Polynomial.X_ne_zero hmem
    rw [Ideal.mem_span_singleton] at h1
    exact Polynomial.not_isUnit_X (isUnit_of_dvd_one h1)

end Reflexive

end Submodule

namespace LinearMap

/-- For any ring `R` and any `R`-linear map `φ : E →ₗ[R] N` into a torsion-free `R`-module `N`,
the kernel `LinearMap.ker φ` is a saturated submodule of `E`. -/
theorem isSaturated_ker {R E N : Type*} [Ring R] [AddCommMonoid E] [Module R E]
    [AddCommMonoid N] [Module R N] [Module.IsTorsionFree R N] (φ : E →ₗ[R] N) :
    (LinearMap.ker φ).IsSaturated := by
  rw [Submodule.isSaturated_def, Submodule.isSaturatedBy_def]
  intro r hr x hrx
  have hr' : IsRegular r := isRegular_iff_mem_nonZeroDivisors.mpr hr
  rw [mem_ker, map_smul] at hrx
  exact mem_ker.mpr (hr'.smul_eq_zero_iff_right.mp hrx)

end LinearMap

/-! ### Involutive derivation submodules, algebraic foliations, and Bott's partial connection -/

namespace Derivation

section Algebra

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The `A`-module `Derivation k A A` of `k`-derivations on a commutative `k`-algebra `A` is
always torsion-free over `A`. -/
instance instModuleIsTorsionFree : Module.IsTorsionFree A (Derivation k A A) :=
  Function.Injective.moduleIsTorsionFree (DFunLike.coe : Derivation k A A → A → A)
    DFunLike.coe_injective (fun _ _ ↦ rfl)

/-- Left `A`-scalar Leibniz rule for the commutator Lie bracket of `k`-derivations on `A`:
`⁅a • v, w⁆ = a • ⁅v, w⁆ - w a • v`. -/
theorem smul_lie_derivation (a : A) (v w : Derivation k A A) :
    ⁅a • v, w⁆ = a • ⁅v, w⁆ - w a • v := by
  ext b
  simp only [commutator_apply, smul_apply, sub_apply, leibniz, smul_eq_mul]
  ring

/-- Right `A`-scalar Leibniz rule for the commutator Lie bracket of `k`-derivations on `A`:
`⁅v, a • w⁆ = a • ⁅v, w⁆ + v a • w`. -/
theorem lie_smul_derivation (v w : Derivation k A A) (a : A) :
    ⁅v, a • w⁆ = a • ⁅v, w⁆ + v a • w := by
  ext b
  simp only [commutator_apply, smul_apply, add_apply, leibniz, smul_eq_mul]
  ring

/-- An `A`-submodule `F` of `Derivation k A A` is involutive if it is closed under the commutator
Lie bracket `⁅v, w⁆` of `k`-derivations. -/
def IsInvolutive (F : Submodule A (Derivation k A A)) : Prop :=
  ∀ ⦃v : Derivation k A A⦄, v ∈ F → ∀ ⦃w : Derivation k A A⦄, w ∈ F → ⁅v, w⁆ ∈ F

/-- Definitional unfolding of `Derivation.IsInvolutive`. -/
theorem isInvolutive_def (F : Submodule A (Derivation k A A)) :
    IsInvolutive F =
      (∀ ⦃v : Derivation k A A⦄, v ∈ F → ∀ ⦃w : Derivation k A A⦄, w ∈ F → ⁅v, w⁆ ∈ F) := by
  rfl

/-- Characterization of `Derivation.IsInvolutive F` as closure under the commutator Lie bracket. -/
@[grind =]
theorem isInvolutive_iff {F : Submodule A (Derivation k A A)} :
    IsInvolutive F ↔
      ∀ ⦃v : Derivation k A A⦄, v ∈ F → ∀ ⦃w : Derivation k A A⦄, w ∈ F → ⁅v, w⁆ ∈ F := by
  rfl

/-- An `A`-submodule `F` of `Derivation k A A` is an algebraic foliation on `A` over `k` if `F` is
both saturated in `Derivation k A A` and involutive under the commutator Lie bracket. -/
def IsAlgebraicFoliation (F : Submodule A (Derivation k A A)) : Prop :=
  F.IsSaturated ∧ IsInvolutive F

/-- Definitional unfolding of `Derivation.IsAlgebraicFoliation`. -/
theorem isAlgebraicFoliation_def (F : Submodule A (Derivation k A A)) :
    IsAlgebraicFoliation F = (F.IsSaturated ∧ IsInvolutive F) := by
  rfl

/-- An `A`-submodule `F` of `Derivation k A A` is an algebraic foliation if and only if it is
saturated and involutive. -/
@[simp, grind =]
theorem isAlgebraicFoliation_iff {F : Submodule A (Derivation k A A)} :
    IsAlgebraicFoliation F ↔ F.IsSaturated ∧ IsInvolutive F := by
  rfl

/-- Every algebraic foliation is a saturated `A`-submodule of `Derivation k A A`. -/
theorem IsAlgebraicFoliation.isSaturated {F : Submodule A (Derivation k A A)}
    (hF : IsAlgebraicFoliation F) : F.IsSaturated :=
  hF.1

/-- Every algebraic foliation is involutive under the commutator Lie bracket. -/
theorem IsAlgebraicFoliation.isInvolutive {F : Submodule A (Derivation k A A)}
    (hF : IsAlgebraicFoliation F) : IsInvolutive F :=
  hF.2

/-- The zero `A`-submodule `⊥` of `Derivation k A A` is involutive. -/
theorem isInvolutive_bot : IsInvolutive (⊥ : Submodule A (Derivation k A A)) := by
  intro v hv w _
  rw [(Submodule.mem_bot A).mp hv, zero_lie]
  exact Submodule.zero_mem ⊥

/-- The ambient `A`-submodule `⊤` of `Derivation k A A` is involutive. -/
theorem isInvolutive_top : IsInvolutive (⊤ : Submodule A (Derivation k A A)) :=
  fun _ _ _ _ ↦ trivial

/-- Binary intersections of involutive `A`-submodules of `Derivation k A A` are involutive. -/
theorem IsInvolutive.inf {F₁ F₂ : Submodule A (Derivation k A A)}
    (h₁ : IsInvolutive F₁) (h₂ : IsInvolutive F₂) : IsInvolutive (F₁ ⊓ F₂) :=
  fun _ hv _ hw ↦ ⟨h₁ hv.1 hw.1, h₂ hv.2 hw.2⟩

/-- Arbitrary `sInf` intersections of involutive `A`-submodules of `Derivation k A A` are
involutive. -/
theorem isInvolutive_sInf {𝒮 : Set (Submodule A (Derivation k A A))}
    (h𝒮 : ∀ F ∈ 𝒮, IsInvolutive F) : IsInvolutive (sInf 𝒮) :=
  fun _ hv _ hw ↦ Submodule.mem_sInf.mpr fun F hF ↦
    h𝒮 F hF (Submodule.mem_sInf.mp hv F hF) (Submodule.mem_sInf.mp hw F hF)

/-- Arbitrary indexed `iInf` intersections of involutive `A`-submodules of `Derivation k A A` are
involutive. -/
theorem isInvolutive_iInf {ι : Sort*} {F : ι → Submodule A (Derivation k A A)}
    (hF : ∀ i, IsInvolutive (F i)) : IsInvolutive (⨅ i, F i) :=
  fun _ hv _ hw ↦ (Submodule.mem_iInf F).mpr fun i ↦
    hF i ((Submodule.mem_iInf F).mp hv i) ((Submodule.mem_iInf F).mp hw i)

/-- The zero `A`-submodule `⊥` of `Derivation k A A` is an algebraic foliation. -/
theorem isAlgebraicFoliation_bot :
    IsAlgebraicFoliation (⊥ : Submodule A (Derivation k A A)) :=
  ⟨Submodule.isSaturated_bot_iff_isTorsionFree.mpr inferInstance, isInvolutive_bot⟩

/-- The ambient `A`-submodule `⊤` of `Derivation k A A` is an algebraic foliation. -/
theorem isAlgebraicFoliation_top :
    IsAlgebraicFoliation (⊤ : Submodule A (Derivation k A A)) :=
  ⟨Submodule.isSaturated_top, isInvolutive_top⟩

/-- Binary intersections of algebraic foliations in `Derivation k A A` are algebraic foliations. -/
theorem IsAlgebraicFoliation.inf {F₁ F₂ : Submodule A (Derivation k A A)}
    (h₁ : IsAlgebraicFoliation F₁) (h₂ : IsAlgebraicFoliation F₂) :
    IsAlgebraicFoliation (F₁ ⊓ F₂) :=
  ⟨h₁.1.inf h₂.1, h₁.2.inf h₂.2⟩

/-- Arbitrary `sInf` intersections of algebraic foliations in `Derivation k A A` are algebraic
foliations. -/
theorem isAlgebraicFoliation_sInf {𝒮 : Set (Submodule A (Derivation k A A))}
    (h𝒮 : ∀ F ∈ 𝒮, IsAlgebraicFoliation F) : IsAlgebraicFoliation (sInf 𝒮) :=
  ⟨Submodule.isSaturated_sInf (fun F hF ↦ (h𝒮 F hF).1),
    isInvolutive_sInf (fun F hF ↦ (h𝒮 F hF).2)⟩

/-- Arbitrary indexed `iInf` intersections of algebraic foliations in `Derivation k A A` are
algebraic foliations. -/
theorem isAlgebraicFoliation_iInf {ι : Sort*} {F : ι → Submodule A (Derivation k A A)}
    (hF : ∀ i, IsAlgebraicFoliation (F i)) : IsAlgebraicFoliation (⨅ i, F i) :=
  ⟨Submodule.isSaturated_iInf (fun i ↦ (hF i).1),
    isInvolutive_iInf (fun i ↦ (hF i).2)⟩

/-- Every cyclic `A`-submodule `Submodule.span A {v}` generated by a single derivation
`v : Derivation k A A` is automatically involutive. -/
theorem isInvolutive_span_singleton (v : Derivation k A A) :
    IsInvolutive (Submodule.span A {v}) := by
  intro u₁ hu₁ u₂ hu₂
  rw [Submodule.mem_span_singleton] at hu₁ hu₂ ⊢
  obtain ⟨a, rfl⟩ := hu₁
  obtain ⟨b, rfl⟩ := hu₂
  refine ⟨a * v b - b * v a, ?_⟩
  rw [lie_smul_derivation, smul_lie_derivation, lie_self, smul_zero, zero_sub, smul_neg,
    smul_apply, smul_eq_mul, smul_smul, sub_smul, mul_comm b (v a)]
  abel

/-- Bott's partial connection along an involutive `A`-submodule `F` of `Derivation k A A`:
for `v : F` and `u : Derivation k A A`, `bottConnection hF v` acts on the normal quotient
`Derivation k A A ⧸ F` by `u mod F ↦ ⁅v, u⁆ mod F`, `k`-linearly in the normal class and
`A`-linearly in `v`. -/
def bottConnection {F : Submodule A (Derivation k A A)} (hF : IsInvolutive F) :
    F →ₗ[A] (Derivation k A A ⧸ F) →ₗ[k] (Derivation k A A ⧸ F) where
  toFun v :=
    { toFun := fun q ↦
        Quotient.liftOn' q (fun u ↦ Submodule.Quotient.mk ⁅(v : Derivation k A A), u⁆)
          fun u₁ u₂ h ↦ by
            rw [Submodule.Quotient.eq]
            simpa only [← lie_sub] using hF v.2 ((Submodule.quotientRel_def F).mp h)
      map_add' := fun q₁ q₂ ↦
        Submodule.Quotient.induction_on _ q₁ fun u₁ ↦
          Submodule.Quotient.induction_on _ q₂ fun u₂ ↦ by
            change Submodule.Quotient.mk ⁅(v : Derivation k A A), u₁ + u₂⁆ =
              Submodule.Quotient.mk ⁅(v : Derivation k A A), u₁⁆ +
                Submodule.Quotient.mk ⁅(v : Derivation k A A), u₂⁆
            rw [lie_add, Submodule.Quotient.mk_add]
      map_smul' := fun r q ↦
        Submodule.Quotient.induction_on _ q fun u ↦ by
          change Submodule.Quotient.mk ⁅(v : Derivation k A A), r • u⁆ =
            r • Submodule.Quotient.mk ⁅(v : Derivation k A A), u⁆
          rw [lie_smul, Submodule.Quotient.mk_smul] }
  map_add' v₁ v₂ := LinearMap.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun u ↦ by
      change (Submodule.Quotient.mk ⁅(v₁ : Derivation k A A) + (v₂ : Derivation k A A), u⁆ :
          Derivation k A A ⧸ F) =
        Submodule.Quotient.mk ⁅(v₁ : Derivation k A A), u⁆ +
          Submodule.Quotient.mk ⁅(v₂ : Derivation k A A), u⁆
      rw [add_lie, Submodule.Quotient.mk_add]
  map_smul' a v := by
    refine LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun u ↦ ?_
    simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
    change (Submodule.Quotient.mk ⁅a • (v : Derivation k A A), u⁆ : Derivation k A A ⧸ F) =
      a • Submodule.Quotient.mk ⁅(v : Derivation k A A), u⁆
    rw [smul_lie_derivation, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
      (Submodule.Quotient.mk_eq_zero F).mpr (F.smul_mem (u a) v.2), sub_zero]

/-- Definitional unfolding of `Derivation.bottConnection`. -/
theorem bottConnection_def {F : Submodule A (Derivation k A A)} (hF : IsInvolutive F)
    (v : F) (q : Derivation k A A ⧸ F) :
    bottConnection hF v q =
      Quotient.liftOn' q (fun u ↦ Submodule.Quotient.mk ⁅(v : Derivation k A A), u⁆)
        (fun u₁ u₂ h ↦ (Submodule.Quotient.eq F).mpr
          (by simpa only [← lie_sub] using
            isInvolutive_iff.mp hF v.2 ((Submodule.quotientRel_def F).mp h))) := by
  rfl

/-- Evaluation of `Derivation.bottConnection` on a quotient class `Submodule.Quotient.mk u`. -/
@[simp, grind =]
theorem bottConnection_mk {F : Submodule A (Derivation k A A)} (hF : IsInvolutive F) (v : F)
    (u : Derivation k A A) :
    bottConnection hF v (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk ⁅(v : Derivation k A A), u⁆ := by
  rfl

/-- Evaluation of `Derivation.bottConnection` on a quotient projection `F.mkQ u`. -/
@[grind =]
theorem bottConnection_mkQ {F : Submodule A (Derivation k A A)} (hF : IsInvolutive F) (v : F)
    (u : Derivation k A A) :
    bottConnection hF v (F.mkQ u) = F.mkQ ⁅(v : Derivation k A A), u⁆ := by
  rfl

/-- Leibniz connection rule for Bott's partial connection on the normal module
`Derivation k A A ⧸ F`: `∇_v (a • q) = a • ∇_v q + v(a) • q`. -/
theorem bottConnection_smul_right {F : Submodule A (Derivation k A A)} (hF : IsInvolutive F)
    (v : F) (a : A) (q : Derivation k A A ⧸ F) :
    bottConnection hF v (a • q) =
      a • bottConnection hF v q + (v : Derivation k A A) a • q :=
  Submodule.Quotient.induction_on _ q fun u ↦ by
    rw [← Submodule.Quotient.mk_smul, bottConnection_mk, lie_smul_derivation,
      Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
      bottConnection_mk]

/-- Flatness of Bott's partial connection along an involutive derivation submodule `F`:
`∇_{⁅v₁, v₂⁆} q = ∇_{v₁} (∇_{v₂} q) - ∇_{v₂} (∇_{v₁} q)`. -/
theorem bottConnection_lie {F : Submodule A (Derivation k A A)} (hF : IsInvolutive F)
    (v₁ v₂ : F) (q : Derivation k A A ⧸ F) :
    bottConnection hF
      ⟨⁅(v₁ : Derivation k A A), (v₂ : Derivation k A A)⁆, isInvolutive_iff.mp hF v₁.2 v₂.2⟩ q =
      bottConnection hF v₁ (bottConnection hF v₂ q) -
        bottConnection hF v₂ (bottConnection hF v₁ q) :=
  Submodule.Quotient.induction_on _ q fun u ↦ by
    simp only [bottConnection_mk, lie_lie, Submodule.Quotient.mk_sub]

end Algebra

/-! ### Non-vacuity and non-tautology witnesses on `MvPolynomial (Fin 3) ℚ` -/

section Witnesses

/-- On `MvPolynomial (Fin 3) ℚ`, the rank-two distribution spanned by `∂_{X₀}` and
`∂_{X₁} + X₀ ∂_{X₂}` is not involutive because `⁅∂_{X₀}, ∂_{X₁} + X₀ ∂_{X₂}⁆ = ∂_{X₂}` does not
lie in the span. -/
theorem not_isInvolutive_span_contact :
    ¬ IsInvolutive (k := ℚ) (Submodule.span (MvPolynomial (Fin 3) ℚ)
      ({MvPolynomial.pderiv (R := ℚ) (0 : Fin 3),
        MvPolynomial.pderiv (R := ℚ) (1 : Fin 3) +
          MvPolynomial.X (R := ℚ) (0 : Fin 3) • MvPolynomial.pderiv (R := ℚ) (2 : Fin 3)} :
        Set (Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)))) := by
  let v₀ : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    MvPolynomial.pderiv 0
  let v₁₂ : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    MvPolynomial.pderiv 1 + (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) • MvPolynomial.pderiv 2
  intro hinv
  have hv₀ : v₀ ∈ Submodule.span (MvPolynomial (Fin 3) ℚ) {v₀, v₁₂} :=
    Submodule.subset_span (by simp)
  have hv₁₂ : v₁₂ ∈ Submodule.span (MvPolynomial (Fin 3) ℚ) {v₀, v₁₂} :=
    Submodule.subset_span (by simp)
  have hlie : ⁅v₀, v₁₂⁆ ∈ Submodule.span (MvPolynomial (Fin 3) ℚ) {v₀, v₁₂} :=
    isInvolutive_iff.mp hinv hv₀ hv₁₂
  rw [Submodule.mem_span_pair] at hlie
  obtain ⟨f₀, f₁, hf⟩ := hlie
  have hf1 := congrArg (fun d : Derivation ℚ (MvPolynomial (Fin 3) ℚ) _ ↦
    d (MvPolynomial.X 1)) hf
  have hf2 := congrArg (fun d : Derivation ℚ (MvPolynomial (Fin 3) ℚ) _ ↦
    d (MvPolynomial.X 2)) hf
  have hx10 : (1 : Fin 3) ≠ 0 := by decide
  have hx21 : (2 : Fin 3) ≠ 1 := by decide
  have hx12 : (1 : Fin 3) ≠ 2 := by decide
  have hx20 : (2 : Fin 3) ≠ 0 := by decide
  simp only [v₀, v₁₂, add_apply, smul_apply, commutator_apply, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne hx10, MvPolynomial.pderiv_X_of_ne hx21,
    MvPolynomial.pderiv_X_of_ne hx12, MvPolynomial.pderiv_X_of_ne hx20, smul_eq_mul, mul_zero,
    add_zero, zero_add, mul_one, map_one_eq_zero, map_zero, sub_zero] at hf1 hf2
  have h01 : (0 : MvPolynomial (Fin 3) ℚ) = 1 := by
    calc
      (0 : MvPolynomial (Fin 3) ℚ) = f₁ * MvPolynomial.X 0 := by rw [hf1, zero_mul]
      _ = 1 := hf2
  exact zero_ne_one h01

/-- On `MvPolynomial (Fin 3) ℚ`, the rank-two contact distribution spanned by `∂_{X₀}` and
`∂_{X₁} + X₀ ∂_{X₂}` is not an algebraic foliation. -/
theorem not_isAlgebraicFoliation_span_contact :
    ¬ IsAlgebraicFoliation (k := ℚ) (Submodule.span (MvPolynomial (Fin 3) ℚ)
      ({MvPolynomial.pderiv (R := ℚ) (0 : Fin 3),
        MvPolynomial.pderiv (R := ℚ) (1 : Fin 3) +
          MvPolynomial.X (R := ℚ) (0 : Fin 3) • MvPolynomial.pderiv (R := ℚ) (2 : Fin 3)} :
        Set (Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)))) :=
  fun h ↦ not_isInvolutive_span_contact h.isInvolutive

/-- Positive non-vacuity witness on `MvPolynomial (Fin 3) ℚ`: the rank-one submodule spanned by
`∂_{X₀}` is a nontrivial proper algebraic foliation (`F ≠ ⊥`, `F ≠ ⊤`, `IsAlgebraicFoliation F`). -/
theorem isAlgebraicFoliation_span_pderiv_zero :
    let F := Submodule.span (MvPolynomial (Fin 3) ℚ)
      ({MvPolynomial.pderiv (R := ℚ) (0 : Fin 3)} :
        Set (Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)))
    IsAlgebraicFoliation (k := ℚ) F ∧ F ≠ ⊥ ∧ F ≠ ⊤ := by
  let v₀ : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    MvPolynomial.pderiv 0
  dsimp only
  refine ⟨⟨Submodule.isSaturated_iff_forall_ne_zero.mpr fun c hc u hcu ↦ ?_,
    isInvolutive_span_singleton v₀⟩, ?_, ?_⟩
  · rw [Submodule.mem_span_singleton] at hcu ⊢
    obtain ⟨f, hf⟩ := hcu
    refine ⟨u (MvPolynomial.X 0), ?_⟩
    have hf0 := congrArg (fun d : Derivation ℚ (MvPolynomial (Fin 3) ℚ) _ ↦
      d (MvPolynomial.X 0)) hf
    simp only [smul_apply, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one] at hf0
    apply smul_right_injective
      (Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)) hc
    change c • (u (MvPolynomial.X 0) • v₀) = c • u
    rw [smul_smul, ← hf0, hf]
  · intro hbot
    have hv₀ : v₀ ∈ Submodule.span (MvPolynomial (Fin 3) ℚ) {v₀} := Submodule.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hv₀
    have h0 := congrArg (fun d : Derivation ℚ (MvPolynomial (Fin 3) ℚ) _ ↦
      d (MvPolynomial.X 0)) hv₀
    simp only [v₀, MvPolynomial.pderiv_X_self, zero_apply] at h0
    exact one_ne_zero h0
  · intro htop
    have hv₁ : (MvPolynomial.pderiv (R := ℚ) (1 : Fin 3)) ∈
        Submodule.span (MvPolynomial (Fin 3) ℚ) {v₀} := by
      rw [htop]
      trivial
    rw [Submodule.mem_span_singleton] at hv₁
    obtain ⟨f, hf⟩ := hv₁
    have hf1 := congrArg (fun d : Derivation ℚ (MvPolynomial (Fin 3) ℚ) _ ↦
      d (MvPolynomial.X 1)) hf
    have hx10 : (1 : Fin 3) ≠ 0 := by decide
    simp only [v₀, smul_apply, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hx10,
      smul_eq_mul, mul_zero] at hf1
    exact zero_ne_one hf1

/-- Separating witness on `MvPolynomial (Fin 3) ℚ`: the cyclic submodule spanned by `X₀ • ∂_{X₀}`
is involutive yet not saturated, hence not an algebraic foliation. -/
theorem isInvolutive_not_isAlgebraicFoliation_span_smul_pderiv :
    let F := Submodule.span (MvPolynomial (Fin 3) ℚ)
      ({MvPolynomial.X (R := ℚ) (0 : Fin 3) • MvPolynomial.pderiv (R := ℚ) (0 : Fin 3)} :
        Set (Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)))
    IsInvolutive (k := ℚ) F ∧ ¬ IsAlgebraicFoliation (k := ℚ) F := by
  let v : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) • MvPolynomial.pderiv 0
  dsimp only
  refine ⟨isInvolutive_span_singleton v, fun hfol ↦ ?_⟩
  have hmem : MvPolynomial.X (R := ℚ) (0 : Fin 3) • MvPolynomial.pderiv (R := ℚ) (0 : Fin 3) ∈
      Submodule.span (MvPolynomial (Fin 3) ℚ) {v} := Submodule.subset_span rfl
  have hx0 : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hp : MvPolynomial.pderiv (R := ℚ) (0 : Fin 3) ∈
      Submodule.span (MvPolynomial (Fin 3) ℚ) {v} :=
    Submodule.isSaturated_iff_forall_ne_zero.mp hfol.isSaturated hx0 hmem
  rw [Submodule.mem_span_singleton] at hp
  obtain ⟨f, hf⟩ := hp
  have hf0 := congrArg (fun d : Derivation ℚ (MvPolynomial (Fin 3) ℚ) _ ↦
    MvPolynomial.eval (0 : Fin 3 → ℚ) (d (MvPolynomial.X 0))) hf
  simp only [v, smul_apply, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one, map_mul,
    MvPolynomial.eval_X, Pi.zero_apply, mul_zero, map_one] at hf0
  exact zero_ne_one hf0

end Witnesses

end Derivation
