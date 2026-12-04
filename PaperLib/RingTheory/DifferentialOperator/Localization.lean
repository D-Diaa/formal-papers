module

public import PaperLib.RingTheory.Etale.DifferentialOperator
public import PaperLib.RingTheory.MvPowerSeries.DifferentialOperator
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Localization of Grothendieck Differential Operators and Localized Module Actions

Let `R → A` be a commutative algebra and `M : Submonoid A`. Because any localization `A → B` at
`M` is formally étale (`Algebra.FormallyEtale.of_isLocalization`), Grothendieck's filtered lifting
(`DifferentialOperator.liftEndOfFormallyEtale`) and `Derivation.restrictOfFormallyEtaleEquiv`
induce canonical `R`-algebra homomorphisms on `DifferentialOperator.endSubalgebra` and
`DifferentialOperator.derivationMulSubalgebra`, as well as an action on `LocalizedModule M A`.

## Main declarations

* `DifferentialOperator.endSubalgebraLocalizationAlgHom`: `R`-algebra homomorphism
  `endSubalgebra R A →ₐ[R] endSubalgebra R B` for `(M : Submonoid A) [IsLocalization M B]`, with
  defining, evaluation, filtration, `lsmulEndSubalgebraAlgHom`, derivation, uniqueness, and
  naturality APIs.
* `DifferentialOperator.derivationMulSubalgebraLocalizationAlgHom`: `R`-algebra homomorphism
  `derivationMulSubalgebra R A →ₐ[R] derivationMulSubalgebra R B` intertwining
  `endSubalgebraLocalizationAlgHom`, `lsmulAlgHom`, and extended derivations.
* `DifferentialOperator.localizedModuleEnd`: `R`-algebra homomorphism
  `endSubalgebra R A →ₐ[R] Module.End R (LocalizedModule M A)` with `mkLinearMap` and
  `lsmulEndSubalgebraAlgHom` formulas.
* `DifferentialOperator.localizedModuleMapOfUnit`, `DifferentialOperator.localizedModuleMapOfLE`,
  and their naturality theorems `localizedModuleMapOfUnit_localizedModuleEnd`,
  `map_localizedModuleEnd_of_map_mk_one`, `localizedModuleMapOfLE_localizedModuleEnd`.
* Non-degenerate witnesses on `ℚ[X]` localized at `Submonoid.powers Polynomial.X`.
-/

public section

open TauCeti

namespace DifferentialOperator

/-! ### 1. Lifting `endSubalgebra` along ring localizations -/

section EndSubalgebraLocalization

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  (M : Submonoid A) [IsLocalization M B]

include M in
/-- Two finite-order differential operators in `endSubalgebra R B` over `R` that agree on the
image of `algebraMap A B` are equal. -/
theorem eq_of_mem_endSubalgebra {P₁ P₂ : endSubalgebra R B}
    (h : ∀ a : A, (P₁ : Module.End R B) (algebraMap A B a) =
      (P₂ : Module.End R B) (algebraMap A B a)) :
    P₁ = P₂ := by
  let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
  obtain ⟨m₁, hm₁⟩ := (mem_endSubalgebra_iff R B).mp P₁.2
  obtain ⟨m₂, hm₂⟩ := (mem_endSubalgebra_iff R B).mp P₂.2
  exact Subtype.ext <| ext_of_formallyUnramified (A := A) (m := max m₁ m₂)
    (differentialOperators_mono (le_max_left m₁ m₂) hm₁)
    (differentialOperators_mono (le_max_right m₁ m₂) hm₂) h

variable (R A B) in
/-- Canonical `R`-algebra homomorphism `endSubalgebra R A →ₐ[R] endSubalgebra R B` lifting each
finite-order differential operator on `A` along a localization `A → B` via
`DifferentialOperator.liftEndOfFormallyEtale`. -/
noncomputable def endSubalgebraLocalizationAlgHom :
    endSubalgebra R A →ₐ[R] endSubalgebra R B :=
  let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
  { toFun := fun P ↦
      let hP := (mem_endSubalgebra_iff R A).mp P.2
      let D := liftEndOfFormallyEtale B ⟨(P : Module.End R A), hP.choose_spec⟩
      ⟨(D : Module.End R B), (mem_endSubalgebra_iff R B).mpr ⟨hP.choose, D.2⟩⟩
    map_one' := by
      let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
      let h1 := (mem_endSubalgebra_iff R A).mp (1 : endSubalgebra R A).2
      have h1B : ((1 : endSubalgebra R B) : Module.End R B) ∈
          differentialOperators R B B B h1.choose :=
        differentialOperators_mono (Nat.zero_le _)
          (LinearMap.id : B →ₗ[B] B).restrictScalars_mem_differentialOperators_zero
      refine Subtype.ext <| ext_of_formallyUnramified (A := A) (m := h1.choose)
        (liftEndOfFormallyEtale B ⟨_, h1.choose_spec⟩).2 h1B fun a ↦ by
          change (liftEndOfFormallyEtale B ⟨_, h1.choose_spec⟩ : B →ₗ[R] B)
            (algebraMap A B a) = algebraMap A B a
          rw [liftEndOfFormallyEtale_algebraMap]; rfl
    map_mul' := fun P Q ↦ by
      let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
      let hP := (mem_endSubalgebra_iff R A).mp P.2
      let hQ := (mem_endSubalgebra_iff R A).mp Q.2
      let hPQ := (mem_endSubalgebra_iff R A).mp (P * Q).2
      refine Subtype.ext <| ext_of_formallyUnramified (A := A)
        (m := max hPQ.choose (hP.choose + hQ.choose))
        (differentialOperators_mono (le_max_left _ _)
          (liftEndOfFormallyEtale B ⟨_, hPQ.choose_spec⟩).2)
        (differentialOperators_mono (le_max_right _ _)
          (comp_mem_differentialOperators (liftEndOfFormallyEtale B ⟨_, hP.choose_spec⟩).2
            (liftEndOfFormallyEtale B ⟨_, hQ.choose_spec⟩).2)) fun a ↦ by
          change (liftEndOfFormallyEtale B ⟨_, hPQ.choose_spec⟩ : B →ₗ[R] B) (algebraMap A B a) =
            (liftEndOfFormallyEtale B ⟨_, hP.choose_spec⟩ : B →ₗ[R] B)
              ((liftEndOfFormallyEtale B ⟨_, hQ.choose_spec⟩ : B →ₗ[R] B) (algebraMap A B a))
          simp only [liftEndOfFormallyEtale_algebraMap]; rfl
    map_zero' := by
      let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
      let h0 := (mem_endSubalgebra_iff R A).mp (0 : endSubalgebra R A).2
      exact Subtype.ext <| ext_of_formallyUnramified (A := A) (m := h0.choose)
        (liftEndOfFormallyEtale B ⟨_, h0.choose_spec⟩).2 (zero_mem _) fun a ↦ by simp
    map_add' := fun P Q ↦ by
      let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
      let hP := (mem_endSubalgebra_iff R A).mp P.2
      let hQ := (mem_endSubalgebra_iff R A).mp Q.2
      let hPQ := (mem_endSubalgebra_iff R A).mp (P + Q).2
      refine Subtype.ext <| ext_of_formallyUnramified (A := A)
        (m := max hPQ.choose (max hP.choose hQ.choose))
        (differentialOperators_mono (le_max_left _ _)
          (liftEndOfFormallyEtale B ⟨_, hPQ.choose_spec⟩).2)
        (differentialOperators_mono (le_max_right _ _)
          (add_mem (differentialOperators_mono (le_max_left _ _)
              (liftEndOfFormallyEtale B ⟨_, hP.choose_spec⟩).2)
            (differentialOperators_mono (le_max_right _ _)
              (liftEndOfFormallyEtale B ⟨_, hQ.choose_spec⟩).2))) fun a ↦ by
          change (liftEndOfFormallyEtale B ⟨_, hPQ.choose_spec⟩ : B →ₗ[R] B) (algebraMap A B a) =
            (liftEndOfFormallyEtale B ⟨_, hP.choose_spec⟩ : B →ₗ[R] B) (algebraMap A B a) +
              (liftEndOfFormallyEtale B ⟨_, hQ.choose_spec⟩ : B →ₗ[R] B) (algebraMap A B a)
          simp only [liftEndOfFormallyEtale_algebraMap]; simp
    commutes' := fun r ↦ by
      let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
      let hr := (mem_endSubalgebra_iff R A).mp (algebraMap R (endSubalgebra R A) r).2
      have halg : (algebraMap R (endSubalgebra R B) r : Module.End R B) ∈
          differentialOperators R B B B hr.choose :=
        differentialOperators_mono (Nat.zero_le _)
          (Algebra.Filtration.algebraMap_mem_zero (TauCeti.differentialOperators R B B B) r)
      refine Subtype.ext <| ext_of_formallyUnramified (A := A) (m := hr.choose)
        (liftEndOfFormallyEtale B ⟨_, hr.choose_spec⟩).2 halg fun a ↦ by
          change (liftEndOfFormallyEtale B ⟨_, hr.choose_spec⟩ : B →ₗ[R] B) (algebraMap A B a) =
            (algebraMap R (endSubalgebra R B) r : Module.End R B) (algebraMap A B a)
          rw [liftEndOfFormallyEtale_algebraMap]
          change algebraMap A B (r • a) = r • algebraMap A B a
          exact map_smul (IsScalarTower.toAlgHom R A B) r a }

/-- Defining equation for `DifferentialOperator.endSubalgebraLocalizationAlgHom`. -/
theorem endSubalgebraLocalizationAlgHom_def (P : endSubalgebra R A) :
    let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
    let hP := (mem_endSubalgebra_iff R A).mp P.2
    let D := liftEndOfFormallyEtale B ⟨(P : Module.End R A), hP.choose_spec⟩
    endSubalgebraLocalizationAlgHom R A B M P =
      ⟨(D : Module.End R B), (mem_endSubalgebra_iff R B).mpr ⟨hP.choose, D.2⟩⟩ := by rfl

/-- Applying `endSubalgebraLocalizationAlgHom R A B M P` to `algebraMap A B a` equals
`algebraMap A B ((P : Module.End R A) a)`. -/
@[simp, grind =]
theorem endSubalgebraLocalizationAlgHom_algebraMap (P : endSubalgebra R A) (a : A) :
    (endSubalgebraLocalizationAlgHom R A B M P : Module.End R B) (algebraMap A B a) =
      algebraMap A B ((P : Module.End R A) a) := by
  let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
  rw [endSubalgebraLocalizationAlgHom_def]
  exact liftEndOfFormallyEtale_algebraMap (B := B) _ a

/-- For `hP : (P : Module.End R A) ∈ differentialOperators R A A A m`, the underlying
endomorphism of `endSubalgebraLocalizationAlgHom R A B M P` is `liftEndOfFormallyEtale`. -/
theorem coe_endSubalgebraLocalizationAlgHom_of_mem (P : endSubalgebra R A) {m : ℕ}
    (hP : (P : Module.End R A) ∈ differentialOperators R A A A m) :
    let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
    (endSubalgebraLocalizationAlgHom R A B M P : Module.End R B) =
      liftEndOfFormallyEtale B ⟨(P : Module.End R A), hP⟩ := by
  let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
  obtain ⟨m', hm'⟩ := (mem_endSubalgebra_iff R B).mp (endSubalgebraLocalizationAlgHom R A B M P).2
  refine ext_of_formallyUnramified (A := A) (m := max m' m)
    (differentialOperators_mono (le_max_left m' m) hm')
    (differentialOperators_mono (le_max_right m' m) (liftEndOfFormallyEtale B ⟨_, hP⟩).2)
    fun a ↦ by simp

/-- `endSubalgebraLocalizationAlgHom` preserves `endFiltration`. -/
theorem endSubalgebraLocalizationAlgHom_mem_endFiltration {P : endSubalgebra R A} {m : ℕ}
    (hP : P ∈ endFiltration R A m) :
    endSubalgebraLocalizationAlgHom R A B M P ∈ endFiltration R B m := by
  let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
  rw [mem_endFiltration_iff,
    coe_endSubalgebraLocalizationAlgHom_of_mem M P ((mem_endFiltration_iff R A).mp hP)]
  exact (liftEndOfFormallyEtale B ⟨(P : Module.End R A), (mem_endFiltration_iff R A).mp hP⟩).2

/-- `endSubalgebraLocalizationAlgHom` is a filtered `R`-algebra homomorphism for
`endFiltration`. -/
theorem isFilteredAlgHom_endSubalgebraLocalizationAlgHom :
    Algebra.Filtration.IsFilteredAlgHom (A := endSubalgebra R A) (B := endSubalgebra R B)
      (endFiltration R A) (endFiltration R B) (endSubalgebraLocalizationAlgHom R A B M) :=
  (Algebra.Filtration.isFilteredAlgHom_iff _ _ _).mpr fun _ _ hP ↦
    endSubalgebraLocalizationAlgHom_mem_endFiltration M hP

include M in
/-- Uniqueness of `endSubalgebraLocalizationAlgHom R A B M P`. -/
theorem eq_endSubalgebraLocalizationAlgHom (P : endSubalgebra R A) {Q : endSubalgebra R B}
    (h : ∀ a : A, (Q : Module.End R B) (algebraMap A B a) =
      algebraMap A B ((P : Module.End R A) a)) :
    Q = endSubalgebraLocalizationAlgHom R A B M P :=
  eq_of_mem_endSubalgebra M fun a ↦ by rw [h a, endSubalgebraLocalizationAlgHom_algebraMap]

include M in
/-- Pointwise intertwining characterization of `endSubalgebraLocalizationAlgHom R A B M P`. -/
theorem eq_endSubalgebraLocalizationAlgHom_iff (P : endSubalgebra R A) (Q : endSubalgebra R B) :
    Q = endSubalgebraLocalizationAlgHom R A B M P ↔
      ∀ a : A, (Q : Module.End R B) (algebraMap A B a) =
        algebraMap A B ((P : Module.End R A) a) :=
  ⟨fun h a ↦ h ▸ endSubalgebraLocalizationAlgHom_algebraMap M P a,
    eq_endSubalgebraLocalizationAlgHom M P⟩

include M in
/-- Extensionality for `R`-algebra homomorphisms `endSubalgebra R A →ₐ[R] endSubalgebra R B`. -/
theorem endSubalgebraLocalizationAlgHom_algHom_ext
    {φ ψ : endSubalgebra R A →ₐ[R] endSubalgebra R B}
    (h : ∀ (P : endSubalgebra R A) (a : A),
      (φ P : Module.End R B) (algebraMap A B a) = (ψ P : Module.End R B) (algebraMap A B a)) :
    φ = ψ :=
  AlgHom.ext fun P ↦ eq_of_mem_endSubalgebra M (h P)

/-- Compatibility of `endSubalgebraLocalizationAlgHom` with `lsmulEndSubalgebraAlgHom`. -/
@[simp, grind =]
theorem endSubalgebraLocalizationAlgHom_lsmulEndSubalgebraAlgHom (a : A) :
    endSubalgebraLocalizationAlgHom R A B M (lsmulEndSubalgebraAlgHom R A a) =
      lsmulEndSubalgebraAlgHom R B (algebraMap A B a) :=
  (eq_endSubalgebraLocalizationAlgHom M (lsmulEndSubalgebraAlgHom R A a) fun x ↦ by
    simp [map_mul]).symm

/-- Composition compatibility of `endSubalgebraLocalizationAlgHom` with
`lsmulEndSubalgebraAlgHom`. -/
theorem endSubalgebraLocalizationAlgHom_comp_lsmulEndSubalgebraAlgHom :
    (endSubalgebraLocalizationAlgHom R A B M).comp (lsmulEndSubalgebraAlgHom R A) =
      (lsmulEndSubalgebraAlgHom R B).comp (IsScalarTower.toAlgHom R A B) :=
  AlgHom.ext fun a ↦ endSubalgebraLocalizationAlgHom_lsmulEndSubalgebraAlgHom M a

/-- Action of `endSubalgebraLocalizationAlgHom` on an `R`-derivation `D : Derivation R A A`. -/
theorem endSubalgebraLocalizationAlgHom_derivation (D : Derivation R A A) :
    let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
    endSubalgebraLocalizationAlgHom R A B M
        ⟨(D : Module.End R A), derivation_mem_endSubalgebra D⟩ =
      ⟨((Derivation.restrictOfFormallyEtaleEquiv R A B B).symm
          ((Algebra.linearMap A B).compDer D) : Module.End R B),
        derivation_mem_endSubalgebra _⟩ := by
  let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
  refine (eq_endSubalgebraLocalizationAlgHom M _ fun a ↦ ?_).symm
  simp only [Derivation.restrictOfFormallyEtaleEquiv_symm_apply, Derivation.coeFn_coe,
    Derivation.extendOfFormallyEtale_algebraMap, Derivation.coe_comp]
  rfl

/-- When `M ≤ nonZeroDivisors A`, `endSubalgebraLocalizationAlgHom R A B M` is injective. -/
theorem endSubalgebraLocalizationAlgHom_injective_of_le_nonZeroDivisors
    (hM : M ≤ nonZeroDivisors A) :
    Function.Injective (endSubalgebraLocalizationAlgHom R A B M) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  refine Subtype.ext <| LinearMap.ext fun a ↦ ?_
  have ha : algebraMap A B ((P : Module.End R A) a) = 0 := by
    rw [← endSubalgebraLocalizationAlgHom_algebraMap (B := B) M P a, hP]; rfl
  exact IsLocalization.injective B hM (ha.trans (map_zero (algebraMap A B)).symm)

end EndSubalgebraLocalization

section EndSubalgebraNaturality

variable {R A B₁ B₂ : Type*} [CommRing R] [CommRing A] [CommRing B₁] [CommRing B₂]
  [Algebra R A] [Algebra R B₁] [Algebra A B₁] [IsScalarTower R A B₁]
  [Algebra R B₂] [Algebra A B₂] [IsScalarTower R A B₂]
  (M₁ M₂ : Submonoid A) [IsLocalization M₁ B₁] [IsLocalization M₂ B₂]

/-- Naturality of `endSubalgebraLocalizationAlgHom` along any `A`-algebra homomorphism
`φ : B₁ →ₐ[A] B₂` between two localizations of `A`. -/
theorem natural_endSubalgebraLocalizationAlgHom (φ : B₁ →ₐ[A] B₂) (P : endSubalgebra R A) :
    φ.toLinearMap.restrictScalars R ∘ₗ
        (endSubalgebraLocalizationAlgHom R A B₁ M₁ P : Module.End R B₁) =
      (endSubalgebraLocalizationAlgHom R A B₂ M₂ P : Module.End R B₂) ∘ₗ
        φ.toLinearMap.restrictScalars R := by
  let : Algebra.FormallyEtale A B₁ := Algebra.FormallyEtale.of_isLocalization M₁
  let : Algebra B₁ B₂ := φ.toRingHom.toAlgebra
  have : IsScalarTower A B₁ B₂ := IsScalarTower.of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  have : IsScalarTower R B₁ B₂ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R A B₁, IsScalarTower.algebraMap_apply R A B₂]
    exact (φ.commutes (algebraMap R A r)).symm
  obtain ⟨m, hm⟩ := (mem_endSubalgebra_iff R A).mp P.2
  have h₁ : (endSubalgebraLocalizationAlgHom R A B₁ M₁ P : Module.End R B₁) ∈
      differentialOperators R B₁ B₁ B₁ m :=
    (mem_endFiltration_iff R B₁).mp <| endSubalgebraLocalizationAlgHom_mem_endFiltration
      (B := B₁) M₁ ((mem_endFiltration_iff R A).mpr hm)
  have h₂ : (endSubalgebraLocalizationAlgHom R A B₂ M₂ P : Module.End R B₂) ∈
      differentialOperators R B₂ B₂ B₂ m :=
    (mem_endFiltration_iff R B₂).mp <| endSubalgebraLocalizationAlgHom_mem_endFiltration
      (B := B₂) M₂ ((mem_endFiltration_iff R A).mpr hm)
  have hφ : φ.toLinearMap.restrictScalars R = (Algebra.linearMap B₁ B₂).restrictScalars R :=
    LinearMap.ext fun _ ↦ rfl
  have hφ' : φ.toLinearMap.restrictScalars R = (IsScalarTower.toAlgHom R B₁ B₂).toLinearMap :=
    LinearMap.ext fun _ ↦ rfl
  refine ext_of_formallyUnramified (A := A) (B := B₁) (N := B₂) (m := m) ?_ ?_ fun a ↦ ?_
  · rw [hφ]; exact restrictScalars_comp_mem (Algebra.linearMap B₁ B₂) h₁
  · rw [hφ']; exact comp_algebraMap_mem (A := B₁) (B := B₂) h₂
  · simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, AlgHom.toLinearMap_apply,
      endSubalgebraLocalizationAlgHom_algebraMap, φ.commutes]

/-- Naturality of `endSubalgebraLocalizationAlgHom` under any `Localization M₁`-linear map
`φ : Localization M₁ →ₗ[Localization M₁] Localization M₂` with `φ 1 = 1` when
`[Algebra (Localization M₁) (Localization M₂)]` and `[IsScalarTower A (Localization M₁)
(Localization M₂)]` hold. -/
theorem linearMap_endSubalgebraLocalizationAlgHom_of_map_one (M₁ M₂ : Submonoid A)
    [Algebra (Localization M₁) (Localization M₂)]
    [IsScalarTower A (Localization M₁) (Localization M₂)]
    (φ : Localization M₁ →ₗ[Localization M₁] Localization M₂) (hφ : φ 1 = 1)
    (P : endSubalgebra R A) (x : Localization M₁) :
    φ ((endSubalgebraLocalizationAlgHom R A (Localization M₁) M₁ P :
        Module.End R (Localization M₁)) x) =
      (endSubalgebraLocalizationAlgHom R A (Localization M₂) M₂ P :
        Module.End R (Localization M₂)) (φ x) := by
  have hφ_eq : ∀ y : Localization M₁, φ y =
      IsScalarTower.toAlgHom A (Localization M₁) (Localization M₂) y := fun y ↦ by
    calc φ y = φ (y • (1 : Localization M₁)) := by rw [smul_eq_mul, mul_one]
      _ = y • φ 1 := φ.map_smul y 1
      _ = y • (1 : Localization M₂) := by rw [hφ]
      _ = algebraMap (Localization M₁) (Localization M₂) y :=
          (Algebra.smul_def y (1 : Localization M₂)).trans (mul_one _)
  have hnat := LinearMap.congr_fun
    (natural_endSubalgebraLocalizationAlgHom M₁ M₂
      (IsScalarTower.toAlgHom A (Localization M₁) (Localization M₂)) P) x
  simpa only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, AlgHom.toLinearMap_apply,
    ← hφ_eq] using hnat

end EndSubalgebraNaturality

/-! ### 2. Lifting `derivationMulSubalgebra` along ring localizations -/

section DerivationMulSubalgebraLocalization

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  (M : Submonoid A) [IsLocalization M B]

/-- Under `endSubalgebraLocalizationAlgHom`, every element of `derivationMulSubalgebra R A` lifts
into `derivationMulSubalgebra R B`. -/
theorem endSubalgebraLocalizationAlgHom_mem_derivationMulSubalgebra
    (P : derivationMulSubalgebra R A) :
    (endSubalgebraLocalizationAlgHom R A B M
        (Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra R A) P) :
      Module.End R B) ∈ derivationMulSubalgebra R B := by
  let f : endSubalgebra R A →ₐ[R] Module.End R B :=
    (endSubalgebra R B).val.comp (endSubalgebraLocalizationAlgHom R A B M)
  let S : Subalgebra R (Module.End R A) :=
    ((derivationMulSubalgebra R B).comap f).map (endSubalgebra R A).val
  have hle : derivationMulSubalgebra R A ≤ S := by
    rw [derivationMulSubalgebra_def, Algebra.adjoin_le_iff]
    rintro Q (⟨a, rfl⟩ | ⟨D, rfl⟩)
    · refine ⟨lsmulEndSubalgebraAlgHom R A a, ?_, coe_lsmulEndSubalgebraAlgHom_apply a⟩
      change f (lsmulEndSubalgebraAlgHom R A a) ∈ derivationMulSubalgebra R B
      simp only [f, AlgHom.coe_comp, Function.comp_apply, Subalgebra.coe_val,
        endSubalgebraLocalizationAlgHom_lsmulEndSubalgebraAlgHom,
        coe_lsmulEndSubalgebraAlgHom_apply]
      exact lsmul_mem_derivationMulSubalgebra (algebraMap A B a)
    · refine ⟨⟨(D : Module.End R A), derivation_mem_endSubalgebra D⟩, ?_, rfl⟩
      change f ⟨(D : Module.End R A), derivation_mem_endSubalgebra D⟩ ∈
        derivationMulSubalgebra R B
      let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
      simp only [f, AlgHom.coe_comp, Function.comp_apply, Subalgebra.coe_val,
        endSubalgebraLocalizationAlgHom_derivation]
      exact derivation_mem_derivationMulSubalgebra _
  obtain ⟨Q, hQ, hQeq⟩ := hle P.2
  exact (Subtype.ext hQeq : Q = Subalgebra.inclusion _ P) ▸ hQ

variable (R A B) in
/-- Canonical `R`-algebra homomorphism `derivationMulSubalgebra R A →ₐ[R]
derivationMulSubalgebra R B` induced by `endSubalgebraLocalizationAlgHom`. -/
noncomputable def derivationMulSubalgebraLocalizationAlgHom :
    derivationMulSubalgebra R A →ₐ[R] derivationMulSubalgebra R B :=
  ((endSubalgebra R B).val.comp
    ((endSubalgebraLocalizationAlgHom R A B M).comp
      (Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra R A)))).codRestrict
    (derivationMulSubalgebra R B)
    (endSubalgebraLocalizationAlgHom_mem_derivationMulSubalgebra M)

/-- Defining equation for `DifferentialOperator.derivationMulSubalgebraLocalizationAlgHom`. -/
theorem derivationMulSubalgebraLocalizationAlgHom_def :
    derivationMulSubalgebraLocalizationAlgHom R A B M =
      ((endSubalgebra R B).val.comp
        ((endSubalgebraLocalizationAlgHom R A B M).comp
          (Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra R A)))).codRestrict
        (derivationMulSubalgebra R B)
        (endSubalgebraLocalizationAlgHom_mem_derivationMulSubalgebra M) := by rfl

/-- Inclusion into `endSubalgebra` intertwines `derivationMulSubalgebraLocalizationAlgHom` with
`endSubalgebraLocalizationAlgHom`. -/
@[simp, grind =]
theorem inclusion_comp_derivationMulSubalgebraLocalizationAlgHom :
    (Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra R B)).comp
        (derivationMulSubalgebraLocalizationAlgHom R A B M) =
      (endSubalgebraLocalizationAlgHom R A B M).comp
        (Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra R A)) := by
  ext P x; rfl

/-- Pointwise intertwining of `derivationMulSubalgebraLocalizationAlgHom` with
`endSubalgebraLocalizationAlgHom` under `Subalgebra.inclusion`. -/
@[simp, grind =]
theorem inclusion_derivationMulSubalgebraLocalizationAlgHom_apply
    (P : derivationMulSubalgebra R A) :
    Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra R B)
        (derivationMulSubalgebraLocalizationAlgHom R A B M P) =
      endSubalgebraLocalizationAlgHom R A B M
        (Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra R A) P) := by rfl

/-- Underlying `Module.End R B` of `derivationMulSubalgebraLocalizationAlgHom R A B M P`. -/
@[simp, grind =]
theorem coe_derivationMulSubalgebraLocalizationAlgHom_apply
    (P : derivationMulSubalgebra R A) :
    (derivationMulSubalgebraLocalizationAlgHom R A B M P : Module.End R B) =
      (endSubalgebraLocalizationAlgHom R A B M
        (Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra R A) P) :
        Module.End R B) := by rfl

/-- Applying `derivationMulSubalgebraLocalizationAlgHom R A B M P` to `algebraMap A B a` yields
`algebraMap A B ((P : Module.End R A) a)`. -/
@[grind =]
theorem derivationMulSubalgebraLocalizationAlgHom_algebraMap (P : derivationMulSubalgebra R A)
    (a : A) :
    (derivationMulSubalgebraLocalizationAlgHom R A B M P : Module.End R B)
        (algebraMap A B a) =
      algebraMap A B ((P : Module.End R A) a) := by
  rw [coe_derivationMulSubalgebraLocalizationAlgHom_apply,
    endSubalgebraLocalizationAlgHom_algebraMap]; rfl

/-- `derivationMulSubalgebraLocalizationAlgHom` sends `lsmulAlgHom R A a` to
`lsmulAlgHom R B (algebraMap A B a)`. -/
@[simp, grind =]
theorem derivationMulSubalgebraLocalizationAlgHom_lsmulAlgHom (a : A) :
    derivationMulSubalgebraLocalizationAlgHom R A B M (lsmulAlgHom R A a) =
      lsmulAlgHom R B (algebraMap A B a) := by
  refine Subtype.ext ?_
  have hinc : Subalgebra.inclusion (derivationMulSubalgebra_le_endSubalgebra R A)
      (lsmulAlgHom R A a) = lsmulEndSubalgebraAlgHom R A a :=
    DFunLike.congr_fun (inclusion_comp_lsmulAlgHom R A) a
  rw [coe_derivationMulSubalgebraLocalizationAlgHom_apply, hinc,
    endSubalgebraLocalizationAlgHom_lsmulEndSubalgebraAlgHom,
    coe_lsmulEndSubalgebraAlgHom_apply, coe_lsmulAlgHom_apply]

/-- Composition compatibility of `derivationMulSubalgebraLocalizationAlgHom` with `lsmulAlgHom`. -/
theorem derivationMulSubalgebraLocalizationAlgHom_comp_lsmulAlgHom :
    (derivationMulSubalgebraLocalizationAlgHom R A B M).comp (lsmulAlgHom R A) =
      (lsmulAlgHom R B).comp (IsScalarTower.toAlgHom R A B) :=
  AlgHom.ext fun a ↦ derivationMulSubalgebraLocalizationAlgHom_lsmulAlgHom M a

/-- `derivationMulSubalgebraLocalizationAlgHom` sends each `R`-derivation `D : Derivation R A A`
to `(Derivation.restrictOfFormallyEtaleEquiv R A B B).symm ((Algebra.linearMap A B).compDer D)`. -/
theorem derivationMulSubalgebraLocalizationAlgHom_derivation (D : Derivation R A A) :
    let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
    derivationMulSubalgebraLocalizationAlgHom R A B M
        ⟨(D : Module.End R A), derivation_mem_derivationMulSubalgebra D⟩ =
      ⟨((Derivation.restrictOfFormallyEtaleEquiv R A B B).symm
          ((Algebra.linearMap A B).compDer D) : Module.End R B),
        derivation_mem_derivationMulSubalgebra _⟩ := by
  let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
  refine Subtype.ext ?_
  rw [coe_derivationMulSubalgebraLocalizationAlgHom_apply]
  change (endSubalgebraLocalizationAlgHom R A B M
    ⟨(D : Module.End R A), derivation_mem_endSubalgebra D⟩ : Module.End R B) = _
  rw [endSubalgebraLocalizationAlgHom_derivation]

omit [Algebra A B] [IsScalarTower R A B] in
/-- Uniqueness of `R`-algebra homomorphisms `derivationMulSubalgebra R A →ₐ[R]
derivationMulSubalgebra R B` determined on left multiplications and derivations. -/
theorem derivationMulSubalgebraLocalizationAlgHom_algHom_ext
    {φ ψ : derivationMulSubalgebra R A →ₐ[R] derivationMulSubalgebra R B}
    (hlsmul : ∀ a : A, φ (lsmulAlgHom R A a) = ψ (lsmulAlgHom R A a))
    (hder : ∀ D : Derivation R A A,
      φ ⟨(D : Module.End R A), derivation_mem_derivationMulSubalgebra D⟩ =
        ψ ⟨(D : Module.End R A), derivation_mem_derivationMulSubalgebra D⟩) :
    φ = ψ := by
  refine AlgHom.ext fun P ↦ ?_
  let T : Subalgebra R (derivationMulSubalgebra R A) :=
    { carrier := {Q | φ Q = ψ Q}
      mul_mem' := fun {x y} hx hy ↦ by
        change φ (x * y) = ψ (x * y); change φ x = ψ x at hx; change φ y = ψ y at hy; simp [hx, hy]
      one_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        change φ (x + y) = ψ (x + y); change φ x = ψ x at hx; change φ y = ψ y at hy; simp [hx, hy]
      zero_mem' := by simp
      algebraMap_mem' := fun r ↦ by simp }
  have hle : derivationMulSubalgebra R A ≤ Subalgebra.map (derivationMulSubalgebra R A).val T := by
    conv_lhs => rw [derivationMulSubalgebra_def]
    rw [Algebra.adjoin_le_iff]
    rintro Q (⟨a, rfl⟩ | ⟨D, rfl⟩)
    · exact ⟨lsmulAlgHom R A a, hlsmul a, coe_lsmulAlgHom_apply a⟩
    · exact ⟨⟨(D : Module.End R A), derivation_mem_derivationMulSubalgebra D⟩, hder D, rfl⟩
  obtain ⟨Q, hQ, hQeq⟩ := hle P.2
  exact (Subtype.ext hQeq : Q = P) ▸ hQ

end DerivationMulSubalgebraLocalization

/-! ### 3. Induced action on `LocalizedModule` and naturality under localization maps -/

section LocalizedModuleAction

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- Scalar tower compatibility `R → A → LocalizedModule M A`. -/
theorem isScalarTower_localizedModule (M : Submonoid A) :
    IsScalarTower R A (LocalizedModule M A) :=
  ⟨fun r a x ↦ by
    induction x with | _ b s
    rw [LocalizedModule.smul'_mk, LocalizedModule.smul'_mk, LocalizedModule.smul'_mk, smul_assoc]⟩

variable {R A} in
/-- Commuting `A`- and `R`-scalar actions on `LocalizedModule M A`. -/
theorem smulCommClass_localizedModule (M : Submonoid A) [IsScalarTower R A (LocalizedModule M A)] :
    SMulCommClass A R (LocalizedModule M A) :=
  ⟨fun x r m ↦ by
    rw [← algebraMap_smul A r m, ← algebraMap_smul A r (x • m), smul_smul, smul_smul, mul_comm]⟩

/-- Canonical `R`-algebra homomorphism `endSubalgebra R A →ₐ[R] Module.End R (LocalizedModule M A)`
induced by `IsLocalizedModule.linearEquiv` and `endSubalgebraLocalizationAlgHom`. -/
noncomputable def localizedModuleEnd (M : Submonoid A) :
    endSubalgebra R A →ₐ[R] Module.End R (LocalizedModule M A) :=
  let : IsScalarTower R A (LocalizedModule M A) := isScalarTower_localizedModule R A M
  let e : LocalizedModule M A ≃ₗ[R] Localization M :=
    (IsLocalizedModule.linearEquiv M (LocalizedModule.mkLinearMap M A)
      (Algebra.linearMap A (Localization M))).restrictScalars R
  { toRingHom := e.symm.conjRingEquiv.toRingHom.comp
      ((endSubalgebra R (Localization M)).val.comp
        (endSubalgebraLocalizationAlgHom R A (Localization M) M)).toRingHom
    commutes' := fun r ↦ by
      ext x
      change e.symm (((endSubalgebraLocalizationAlgHom R A (Localization M) M
        (algebraMap R (endSubalgebra R A) r) : endSubalgebra R (Localization M)) :
          Module.End R (Localization M)) (e x)) = r • x
      rw [AlgHom.commutes]
      change e.symm ((algebraMap R (Module.End R (Localization M)) r) (e x)) = r • x
      simp only [Module.algebraMap_end_apply, map_smul, LinearEquiv.symm_apply_apply] }

/-- Defining equation for `DifferentialOperator.localizedModuleEnd`. -/
theorem localizedModuleEnd_def (M : Submonoid A) (P : endSubalgebra R A) :
    let : IsScalarTower R A (LocalizedModule M A) := isScalarTower_localizedModule R A M
    let e : LocalizedModule M A ≃ₗ[R] Localization M :=
      (IsLocalizedModule.linearEquiv M (LocalizedModule.mkLinearMap M A)
        (Algebra.linearMap A (Localization M))).restrictScalars R
    localizedModuleEnd R A M P =
      e.symm.conj (endSubalgebraLocalizationAlgHom R A (Localization M) M P :
        Module.End R (Localization M)) := by rfl

variable {R A} in
/-- Pointwise evaluation formula for `DifferentialOperator.localizedModuleEnd`. -/
theorem localizedModuleEnd_apply (M : Submonoid A) (P : endSubalgebra R A)
    (x : LocalizedModule M A) :
    let e := IsLocalizedModule.linearEquiv M (LocalizedModule.mkLinearMap M A)
      (Algebra.linearMap A (Localization M))
    localizedModuleEnd R A M P x =
      e.symm ((endSubalgebraLocalizationAlgHom R A (Localization M) M P :
        Module.End R (Localization M)) (e x)) := by rfl

variable {R A} in
/-- `localizedModuleEnd` intertwines `LocalizedModule.mkLinearMap M A` with `P` on `A`. -/
theorem localizedModuleEnd_mkLinearMap (M : Submonoid A) (P : endSubalgebra R A) (a : A) :
    localizedModuleEnd R A M P (LocalizedModule.mkLinearMap M A a) =
      LocalizedModule.mkLinearMap M A ((P : Module.End R A) a) := by
  rw [localizedModuleEnd_apply, IsLocalizedModule.linearEquiv_apply, Algebra.linearMap_apply,
    endSubalgebraLocalizationAlgHom_algebraMap]
  exact IsLocalizedModule.linearEquiv_symm_apply M (LocalizedModule.mkLinearMap M A)
    (Algebra.linearMap A (Localization M)) ((P : Module.End R A) a)

variable {R A} in
/-- `localizedModuleEnd` sends `LocalizedModule.mk a 1` to
`LocalizedModule.mk ((P : Module.End R A) a) 1`. -/
@[simp, grind =]
theorem localizedModuleEnd_mk_one (M : Submonoid A) (P : endSubalgebra R A) (a : A) :
    localizedModuleEnd R A M P (LocalizedModule.mk a 1) =
      LocalizedModule.mk ((P : Module.End R A) a) 1 :=
  localizedModuleEnd_mkLinearMap M P a

/-- `localizedModuleEnd R A M` sends `lsmulEndSubalgebraAlgHom R A a` to left scalar
multiplication `Algebra.lsmul R R (LocalizedModule M A) a`. -/
theorem localizedModuleEnd_lsmulEndSubalgebraAlgHom (M : Submonoid A) (a : A) :
    let : IsScalarTower R A (LocalizedModule M A) := isScalarTower_localizedModule R A M
    have : SMulCommClass A R (LocalizedModule M A) := smulCommClass_localizedModule M
    localizedModuleEnd R A M (lsmulEndSubalgebraAlgHom R A a) =
      Algebra.lsmul R R (LocalizedModule M A) a := by
  let : IsScalarTower R A (LocalizedModule M A) := isScalarTower_localizedModule R A M
  have : SMulCommClass A R (LocalizedModule M A) := smulCommClass_localizedModule M
  ext x; rw [localizedModuleEnd_apply]
  set e := IsLocalizedModule.linearEquiv M (LocalizedModule.mkLinearMap M A)
    (Algebra.linearMap A (Localization M))
  rw [endSubalgebraLocalizationAlgHom_lsmulEndSubalgebraAlgHom,
    coe_lsmulEndSubalgebraAlgHom_apply, Algebra.lsmul_coe, Algebra.lsmul_coe]
  dsimp only; rw [algebraMap_smul, ← map_smul, LinearEquiv.symm_apply_apply]

variable {R A} in
/-- Pointwise action of `localizedModuleEnd R A M (lsmulEndSubalgebraAlgHom R A a)` on
`x : LocalizedModule M A`. -/
@[simp, grind =]
theorem localizedModuleEnd_lsmulEndSubalgebraAlgHom_apply (M : Submonoid A) (a : A)
    (x : LocalizedModule M A) :
    localizedModuleEnd R A M (lsmulEndSubalgebraAlgHom R A a) x = a • x := by
  let : IsScalarTower R A (LocalizedModule M A) := isScalarTower_localizedModule R A M
  have : SMulCommClass A R (LocalizedModule M A) := smulCommClass_localizedModule M
  rw [localizedModuleEnd_lsmulEndSubalgebraAlgHom, Algebra.lsmul_coe]

end LocalizedModuleAction

section LocalizedModuleTransition

/-- Canonical `A`-linear transition map `LocalizedModule M A →ₗ[A] LocalizedModule N A` whenever
every element of `M` maps to a unit in `Localization N`. -/
noncomputable def localizedModuleMapOfUnit {A : Type*} [CommRing A] {M N : Submonoid A}
    (hM : ∀ s ∈ M, IsUnit (algebraMap A (Localization N) s)) :
    LocalizedModule M A →ₗ[A] LocalizedModule N A :=
  let eM := IsLocalizedModule.linearEquiv M (LocalizedModule.mkLinearMap M A)
    (Algebra.linearMap A (Localization M))
  let eN := IsLocalizedModule.linearEquiv N (LocalizedModule.mkLinearMap N A)
    (Algebra.linearMap A (Localization N))
  let φ : Localization M →ₐ[A] Localization N :=
    { toRingHom := IsLocalization.lift (M := M) (S := Localization M) (P := Localization N)
        fun s ↦ hM s.1 s.2
      commutes' := fun a ↦ IsLocalization.lift_eq _ a }
  eN.symm.toLinearMap ∘ₗ φ.toLinearMap ∘ₗ eM.toLinearMap

/-- Defining equation for `DifferentialOperator.localizedModuleMapOfUnit`. -/
theorem localizedModuleMapOfUnit_def {A : Type*} [CommRing A] {M N : Submonoid A}
    (hM : ∀ s ∈ M, IsUnit (algebraMap A (Localization N) s)) :
    localizedModuleMapOfUnit hM =
      (IsLocalizedModule.linearEquiv N (LocalizedModule.mkLinearMap N A)
        (Algebra.linearMap A (Localization N))).symm.toLinearMap ∘ₗ
        ({ toRingHom := IsLocalization.lift (M := M) (S := Localization M) (P := Localization N)
             fun s ↦ hM s.1 s.2
           commutes' := fun a ↦ IsLocalization.lift_eq _ a } :
          Localization M →ₐ[A] Localization N).toLinearMap ∘ₗ
        (IsLocalizedModule.linearEquiv M (LocalizedModule.mkLinearMap M A)
          (Algebra.linearMap A (Localization M))).toLinearMap := by rfl

/-- Pointwise evaluation formula for `DifferentialOperator.localizedModuleMapOfUnit`. -/
theorem localizedModuleMapOfUnit_apply {A : Type*} [CommRing A] {M N : Submonoid A}
    (hM : ∀ s ∈ M, IsUnit (algebraMap A (Localization N) s)) (x : LocalizedModule M A) :
    let eM := IsLocalizedModule.linearEquiv M (LocalizedModule.mkLinearMap M A)
      (Algebra.linearMap A (Localization M))
    let eN := IsLocalizedModule.linearEquiv N (LocalizedModule.mkLinearMap N A)
      (Algebra.linearMap A (Localization N))
    localizedModuleMapOfUnit hM x =
      eN.symm (IsLocalization.lift (M := M) (S := Localization M) (P := Localization N)
        (fun s ↦ hM s.1 s.2) (eM x)) := by rfl

/-- `localizedModuleMapOfUnit` intertwines `LocalizedModule.mkLinearMap M A` and
`LocalizedModule.mkLinearMap N A`. -/
theorem localizedModuleMapOfUnit_mkLinearMap {A : Type*} [CommRing A] {M N : Submonoid A}
    (hM : ∀ s ∈ M, IsUnit (algebraMap A (Localization N) s)) (a : A) :
    localizedModuleMapOfUnit hM (LocalizedModule.mkLinearMap M A a) =
      LocalizedModule.mkLinearMap N A a := by
  rw [localizedModuleMapOfUnit_apply, IsLocalizedModule.linearEquiv_apply,
    Algebra.linearMap_apply, IsLocalization.lift_eq]
  exact IsLocalizedModule.linearEquiv_symm_apply N (LocalizedModule.mkLinearMap N A)
    (Algebra.linearMap A (Localization N)) a

/-- `localizedModuleMapOfUnit` maps `LocalizedModule.mk a 1` to `LocalizedModule.mk a 1`. -/
@[simp, grind =]
theorem localizedModuleMapOfUnit_mk_one {A : Type*} [CommRing A] {M N : Submonoid A}
    (hM : ∀ s ∈ M, IsUnit (algebraMap A (Localization N) s)) (a : A) :
    localizedModuleMapOfUnit hM (LocalizedModule.mk a 1 : LocalizedModule M A) =
      (LocalizedModule.mk a 1 : LocalizedModule N A) :=
  localizedModuleMapOfUnit_mkLinearMap hM a

/-- Every `s ∈ M` acts as an `A`-linear unit on `LocalizedModule N A` whenever `algebraMap A
(Localization N) s` is a unit. -/
theorem isUnit_algebraMap_end_localizedModule {A : Type*} [CommRing A] {M N : Submonoid A}
    (hM : ∀ s ∈ M, IsUnit (algebraMap A (Localization N) s)) (s : M) :
    IsUnit (algebraMap A (Module.End A (LocalizedModule N A)) s) := by
  let eN := IsLocalizedModule.linearEquiv N (LocalizedModule.mkLinearMap N A)
    (Algebra.linearMap A (Localization N))
  have hconj : algebraMap A (Module.End A (LocalizedModule N A)) s =
      eN.symm.conjRingEquiv (Algebra.lmul A (Localization N) (algebraMap A (Localization N) s)) :=
    LinearMap.ext fun x ↦ by
      change (s : A) • x = eN.symm (algebraMap A (Localization N) s * eN x)
      rw [← Algebra.smul_def, ← map_smul, eN.symm_apply_apply]
  rw [hconj]
  exact ((hM s.1 s.2).map (Algebra.lmul A (Localization N)).toRingHom).map
    eN.symm.conjRingEquiv.toRingHom

/-- Uniqueness of `localizedModuleMapOfUnit`: any `A`-linear map `ψ : LocalizedModule M A →ₗ[A]
LocalizedModule N A` sending `mkLinearMap M A` to `mkLinearMap N A` equals
`localizedModuleMapOfUnit hM`. -/
theorem eq_localizedModuleMapOfUnit {A : Type*} [CommRing A] {M N : Submonoid A}
    (hM : ∀ s ∈ M, IsUnit (algebraMap A (Localization N) s))
    (ψ : LocalizedModule M A →ₗ[A] LocalizedModule N A)
    (hψ : ∀ a : A, ψ (LocalizedModule.mkLinearMap M A a) = LocalizedModule.mkLinearMap N A a) :
    ψ = localizedModuleMapOfUnit hM :=
  IsLocalizedModule.ext M (LocalizedModule.mkLinearMap M A)
    (isUnit_algebraMap_end_localizedModule hM) <| LinearMap.ext fun a ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, hψ a,
        localizedModuleMapOfUnit_mkLinearMap]

/-- If an `A`-linear map `ψ : LocalizedModule M A →ₗ[A] LocalizedModule N A` maps `mk 1 1` to
`mk 1 1`, then every element of `M` becomes a unit in `Localization N`. -/
theorem isUnit_algebraMap_of_map_mk_one {A : Type*} [CommRing A] {M N : Submonoid A}
    (ψ : LocalizedModule M A →ₗ[A] LocalizedModule N A)
    (hψ : ψ (LocalizedModule.mk (1 : A) 1) = LocalizedModule.mk 1 1) :
    ∀ s ∈ M, IsUnit (algebraMap A (Localization N) s) := by
  intro s hs
  let eN := IsLocalizedModule.linearEquiv N (LocalizedModule.mkLinearMap N A)
    (Algebra.linearMap A (Localization N))
  have h1 : (s : A) • (LocalizedModule.mk (1 : A) ⟨s, hs⟩ : LocalizedModule M A) =
      LocalizedModule.mk 1 1 := by
    rw [LocalizedModule.smul'_mk, smul_eq_mul, mul_one]
    simpa [Submonoid.smul_def] using LocalizedModule.mk_cancel ⟨s, hs⟩ (1 : A)
  have hprod : algebraMap A (Localization N) s *
      eN (ψ (LocalizedModule.mk (1 : A) ⟨s, hs⟩)) = 1 := by
    calc algebraMap A (Localization N) s * eN (ψ (LocalizedModule.mk (1 : A) ⟨s, hs⟩))
        = s • eN (ψ (LocalizedModule.mk (1 : A) ⟨s, hs⟩)) := (Algebra.smul_def _ _).symm
      _ = eN (ψ ((s : A) • LocalizedModule.mk (1 : A) ⟨s, hs⟩)) := by
          rw [← eN.map_smul, ← ψ.map_smul]
      _ = eN (LocalizedModule.mkLinearMap N A 1) := by rw [h1, hψ]; rfl
      _ = 1 := by rw [IsLocalizedModule.linearEquiv_apply, Algebra.linearMap_apply, map_one]
  exact ⟨⟨algebraMap A (Localization N) s, eN (ψ (LocalizedModule.mk (1 : A) ⟨s, hs⟩)),
    hprod, (mul_comm _ _).trans hprod⟩, rfl⟩

/-- **Naturality of `localizedModuleEnd` under `localizedModuleMapOfUnit`**: for any submonoids
`M, N` of `A` such that `M` maps into units of `Localization N`, `localizedModuleMapOfUnit hM`
intertwines `localizedModuleEnd R A M P` and `localizedModuleEnd R A N P`. -/
theorem localizedModuleMapOfUnit_localizedModuleEnd (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] {M N : Submonoid A}
    (hM : ∀ s ∈ M, IsUnit (algebraMap A (Localization N) s))
    (P : endSubalgebra R A) (x : LocalizedModule M A) :
    localizedModuleMapOfUnit hM (localizedModuleEnd R A M P x) =
      localizedModuleEnd R A N P (localizedModuleMapOfUnit hM x) := by
  let φ : Localization M →ₐ[A] Localization N :=
    { toRingHom := IsLocalization.lift (M := M) (S := Localization M) (P := Localization N)
        fun s ↦ hM s.1 s.2
      commutes' := fun a ↦ IsLocalization.lift_eq _ a }
  have hnat := DFunLike.congr_fun (natural_endSubalgebraLocalizationAlgHom M N φ P)
  set eM := IsLocalizedModule.linearEquiv M (LocalizedModule.mkLinearMap M A)
    (Algebra.linearMap A (Localization M))
  set eN := IsLocalizedModule.linearEquiv N (LocalizedModule.mkLinearMap N A)
    (Algebra.linearMap A (Localization N))
  simpa [localizedModuleMapOfUnit_def, localizedModuleEnd_apply, φ] using
    congrArg eN.symm (hnat (eM x))

/-- **Naturality for arbitrary `A`-linear transition maps sending `mk 1 1` to `mk 1 1`**: any
`A`-linear map `ψ : LocalizedModule M A →ₗ[A] LocalizedModule N A` with `ψ (mk 1 1) = mk 1 1`
equals `localizedModuleMapOfUnit` and intertwines `localizedModuleEnd`. -/
theorem map_localizedModuleEnd_of_map_mk_one (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    {M N : Submonoid A} (ψ : LocalizedModule M A →ₗ[A] LocalizedModule N A)
    (hψ : ψ (LocalizedModule.mk (1 : A) 1) = LocalizedModule.mk 1 1)
    (P : endSubalgebra R A) (x : LocalizedModule M A) :
    ψ (localizedModuleEnd R A M P x) = localizedModuleEnd R A N P (ψ x) := by
  have hM := isUnit_algebraMap_of_map_mk_one ψ hψ
  have hψ' : ∀ a : A, ψ (LocalizedModule.mkLinearMap M A a) = LocalizedModule.mkLinearMap N A a :=
    fun a ↦ by
      have ha : LocalizedModule.mkLinearMap M A a = a • LocalizedModule.mk (1 : A) 1 := by
        simp [LocalizedModule.mkLinearMap_apply, LocalizedModule.smul'_mk]
      rw [ha, ψ.map_smul, hψ]
      simp [LocalizedModule.mkLinearMap_apply, LocalizedModule.smul'_mk]
  rw [eq_localizedModuleMapOfUnit hM ψ hψ']
  exact localizedModuleMapOfUnit_localizedModuleEnd R A hM P x

/-- Divisibility `a ∣ b` guarantees that every power of `a` becomes a unit in
`Localization.Away b`. -/
theorem isUnit_powers_of_dvd {A : Type*} [CommRing A] {a b : A} (hab : a ∣ b) :
    ∀ s ∈ Submonoid.powers a, IsUnit (algebraMap A (Localization.Away b) s) := by
  rintro s ⟨n, rfl⟩; rw [map_pow]; exact (IsLocalization.Away.isUnit_of_dvd b hab).pow n

/-- Canonical `A`-linear transition map `LocalizedModule M A →ₗ[A] LocalizedModule N A` induced
by an inclusion `hMN : M ≤ N` of submonoids of `A`. -/
noncomputable def localizedModuleMapOfLE {A : Type*} [CommRing A] {M N : Submonoid A}
    (hMN : M ≤ N) : LocalizedModule M A →ₗ[A] LocalizedModule N A :=
  localizedModuleMapOfUnit fun s hs ↦ IsLocalization.map_units (Localization N) ⟨s, hMN hs⟩

/-- Defining equation for `DifferentialOperator.localizedModuleMapOfLE`. -/
theorem localizedModuleMapOfLE_def {A : Type*} [CommRing A] {M N : Submonoid A} (hMN : M ≤ N) :
    localizedModuleMapOfLE hMN = localizedModuleMapOfUnit
      (fun s hs ↦ IsLocalization.map_units (Localization N) ⟨s, hMN hs⟩) := by rfl

/-- `localizedModuleMapOfLE hMN` agrees with Mathlib's `LocalizedModule.liftOfLE M N hMN`. -/
theorem localizedModuleMapOfLE_eq_liftOfLE {A : Type*} [CommRing A] {M N : Submonoid A}
    (hMN : M ≤ N) :
    localizedModuleMapOfLE hMN = LocalizedModule.liftOfLE M N hMN :=
  (eq_localizedModuleMapOfUnit _ _ fun a ↦ IsLocalizedModule.liftOfLE_apply M N hMN
    (LocalizedModule.mkLinearMap M A) (LocalizedModule.mkLinearMap N A) a).symm

/-- `localizedModuleMapOfLE hMN` sends `LocalizedModule.mk a 1` to `LocalizedModule.mk a 1`. -/
@[simp, grind =]
theorem localizedModuleMapOfLE_mk_one {A : Type*} [CommRing A] {M N : Submonoid A}
    (hMN : M ≤ N) (a : A) :
    localizedModuleMapOfLE hMN (LocalizedModule.mk a 1 : LocalizedModule M A) =
      (LocalizedModule.mk a 1 : LocalizedModule N A) :=
  localizedModuleMapOfUnit_mk_one _ a

/-- Naturality of `localizedModuleEnd` under `localizedModuleMapOfLE`. -/
theorem localizedModuleMapOfLE_localizedModuleEnd (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] {M N : Submonoid A} (hMN : M ≤ N) (P : endSubalgebra R A)
    (x : LocalizedModule M A) :
    localizedModuleMapOfLE hMN (localizedModuleEnd R A M P x) =
      localizedModuleEnd R A N P (localizedModuleMapOfLE hMN x) :=
  localizedModuleMapOfUnit_localizedModuleEnd R A _ P x

end LocalizedModuleTransition

/-! ### 4. Concrete non-degenerate positive witnesses on `ℚ[X]` localized at `X` -/

section Witnesses

open Polynomial

private noncomputable def evalOneRatAwayX : Localization.Away (X : ℚ[X]) →+* ℚ :=
  IsLocalization.Away.lift (S := Localization.Away (X : ℚ[X])) (X : ℚ[X])
    (g := Polynomial.evalRingHom (1 : ℚ))
    (by simp : IsUnit ((Polynomial.evalRingHom (1 : ℚ)) X))

/-- The Laurent polynomial ring `Localization.Away (Polynomial.X : ℚ[X])` is nontrivial. -/
theorem nontrivial_localizationAway_X_ratPolynomial : Nontrivial (Localization.Away (X : ℚ[X])) :=
  evalOneRatAwayX.domain_nontrivial

/-- Positive lifted derivative witness: lifting `Polynomial.derivative` to
`Localization.Away (Polynomial.X : ℚ[X])` via `endSubalgebraLocalizationAlgHom` sends
`IsLocalization.Away.invSelf X` to `-(IsLocalization.Away.invSelf X) ^ 2 ≠ 0`. -/
theorem endSubalgebraLocalizationAlgHom_derivative_invSelf_ratPolynomial :
    let B := Localization.Away (X : ℚ[X])
    let dX : endSubalgebra ℚ ℚ[X] :=
      ⟨(derivative : Module.End ℚ ℚ[X]),
        (mem_endSubalgebra_iff ℚ ℚ[X]).mpr ⟨1, derivative_mem_one_polynomial ℚ⟩⟩
    let P := endSubalgebraLocalizationAlgHom ℚ ℚ[X] B (Submonoid.powers (X : ℚ[X])) dX
    (P : Module.End ℚ B) (IsLocalization.Away.invSelf (S := B) (X : ℚ[X])) =
      -(IsLocalization.Away.invSelf (S := B) (X : ℚ[X]) ^ 2) ∧
      -(IsLocalization.Away.invSelf (S := B) (X : ℚ[X]) ^ 2) ≠ 0 := by
  intro B dX P
  let : Algebra.FormallyEtale ℚ[X] B := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers X)
  let δ : Derivation ℚ ℚ[X] ℚ[X] := Polynomial.derivative' (R := ℚ)
  have hdX : dX = ⟨(δ : Module.End ℚ ℚ[X]), derivation_mem_endSubalgebra δ⟩ :=
    Subtype.ext <| LinearMap.ext fun p ↦ by simp [dX, δ]
  let δB : Derivation ℚ B B :=
    (Derivation.restrictOfFormallyEtaleEquiv ℚ ℚ[X] B B).symm ((Algebra.linearMap ℚ[X] B).compDer δ)
  have hP : (P : Module.End ℚ B) = (δB : Module.End ℚ B) := by
    change (endSubalgebraLocalizationAlgHom ℚ ℚ[X] B (Submonoid.powers (X : ℚ[X])) dX :
      Module.End ℚ B) = _
    rw [hdX, endSubalgebraLocalizationAlgHom_derivation]
  let x : B := algebraMap ℚ[X] B X
  let y : B := IsLocalization.Away.invSelf (S := B) (X : ℚ[X])
  have hxy : x * y = 1 := IsLocalization.Away.mul_invSelf (X : ℚ[X])
  have hδx : δB x = 1 := by
    change (δB : B →ₗ[ℚ] B) (algebraMap ℚ[X] B X) = 1
    rw [← hP, endSubalgebraLocalizationAlgHom_algebraMap]; simp [dX]
  have hleib : x * δB y + y * δB x = 0 := by
    have h1 := δB.leibniz x y
    rw [hxy, δB.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h1; exact h1.symm
  have hval : δB y = -(y ^ 2) := by
    have hxdy : x * δB y = -y := eq_neg_of_add_eq_zero_left (by simpa [hδx] using hleib)
    calc δB y = (y * x) * δB y := by rw [mul_comm y x, hxy, one_mul]
      _ = y * (x * δB y) := mul_assoc y x (δB y)
      _ = -(y ^ 2) := by rw [hxdy]; ring
  have hne : -(y ^ 2) ≠ 0 := fun h0 ↦ by
    have hsq0 : y ^ 2 = 0 := neg_eq_zero.mp h0
    have h1 : (1 : B) = 0 := by
      calc (1 : B) = (x * y) ^ 2 := by rw [hxy, one_pow]
        _ = x ^ 2 * y ^ 2 := mul_pow x y 2
        _ = 0 := by rw [hsq0, mul_zero]
    have : Nontrivial B := nontrivial_localizationAway_X_ratPolynomial
    exact one_ne_zero h1
  exact ⟨hP.symm ▸ hval, by simpa [y] using hne⟩

/-- Positive witness on `LocalizedModule`: under `localizedModuleEnd`, the lifted derivative
on `LocalizedModule (Submonoid.powers Polynomial.X) ℚ[X]` maps `1 / X` to `-1 / X ^ 2 ≠ 0`. -/
theorem localizedModuleEnd_derivative_invX_ratPolynomial :
    let M : Submonoid ℚ[X] := Submonoid.powers (X : ℚ[X])
    let dX : endSubalgebra ℚ ℚ[X] :=
      ⟨(derivative : Module.End ℚ ℚ[X]),
        (mem_endSubalgebra_iff ℚ ℚ[X]).mpr ⟨1, derivative_mem_one_polynomial ℚ⟩⟩
    let xInv : LocalizedModule M ℚ[X] :=
      LocalizedModule.mk (1 : ℚ[X]) ⟨(X : ℚ[X]), Submonoid.mem_powers (X : ℚ[X])⟩
    let xSqInv : LocalizedModule M ℚ[X] :=
      LocalizedModule.mk (-1 : ℚ[X]) ⟨(X : ℚ[X]) ^ 2, ⟨2, rfl⟩⟩
    localizedModuleEnd ℚ ℚ[X] M dX xInv = xSqInv ∧ xSqInv ≠ 0 := by
  intro M dX xInv xSqInv
  let e := IsLocalizedModule.linearEquiv M (LocalizedModule.mkLinearMap M ℚ[X])
    (Algebra.linearMap ℚ[X] (Localization M))
  have hx : e xInv = IsLocalization.Away.invSelf (S := Localization M) (X : ℚ[X]) := by
    apply (IsLocalization.Away.algebraMap_isUnit (X : ℚ[X])).mul_left_cancel
    change algebraMap ℚ[X] (Localization M) X * e xInv =
      algebraMap ℚ[X] (Localization M) X *
        IsLocalization.Away.invSelf (S := Localization M) (X : ℚ[X])
    rw [IsLocalization.Away.mul_invSelf, ← Algebra.smul_def, ← map_smul]
    have hsm : (X : ℚ[X]) • xInv = LocalizedModule.mkLinearMap M ℚ[X] 1 := by
      simp only [xInv, LocalizedModule.smul'_mk, LocalizedModule.mkLinearMap_apply]
      exact LocalizedModule.mk_cancel (S := M) ⟨X, Submonoid.mem_powers X⟩ (1 : ℚ[X])
    rw [hsm, IsLocalizedModule.linearEquiv_apply, Algebra.linearMap_apply, map_one]
  have hxsq :
      e xSqInv = -(IsLocalization.Away.invSelf (S := Localization M) (X : ℚ[X]) ^ 2) := by
    apply ((IsLocalization.Away.algebraMap_isUnit (X : ℚ[X])).pow 2).mul_left_cancel
    have hprod : algebraMap ℚ[X] (Localization M) X ^ 2 *
        (-(IsLocalization.Away.invSelf (S := Localization M) (X : ℚ[X]) ^ 2)) = -1 := by
      rw [mul_neg, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
    rw [hprod, ← map_pow, ← Algebra.smul_def, ← map_smul]
    have hsm : (X ^ 2 : ℚ[X]) • xSqInv = LocalizedModule.mkLinearMap M ℚ[X] (-1) := by
      simp only [xSqInv, LocalizedModule.smul'_mk, LocalizedModule.mkLinearMap_apply]
      exact LocalizedModule.mk_cancel (S := M) ⟨X ^ 2, ⟨2, rfl⟩⟩ (-1 : ℚ[X])
    rw [hsm, IsLocalizedModule.linearEquiv_apply, Algebra.linearMap_apply, map_neg, map_one]
  obtain ⟨hderiv, hne⟩ := endSubalgebraLocalizationAlgHom_derivative_invSelf_ratPolynomial
  refine ⟨e.injective ?_, fun h0 ↦ hne ?_⟩
  · rw [localizedModuleEnd_apply]
    change e (e.symm ((endSubalgebraLocalizationAlgHom ℚ ℚ[X] (Localization M) M dX :
      Module.End ℚ (Localization M)) (e xInv))) = e xSqInv
    rw [e.apply_symm_apply, hx, hxsq]
    exact hderiv
  · rw [← hxsq, h0, map_zero]

end Witnesses

end DifferentialOperator
