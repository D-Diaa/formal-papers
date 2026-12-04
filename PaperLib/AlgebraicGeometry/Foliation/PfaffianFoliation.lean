module

public import PaperLib.AlgebraicGeometry.Foliation.BottConnection
public import PaperLib.AlgebraicGeometry.Foliation.FrobeniusPfaffian
public import PaperLib.AlgebraicGeometry.Foliation.KaehlerExterior
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Pfaffian Foliations, Conormal–Derivation Galois Duality, and Point-Tangent Pairing

This module develops the dual Pfaffian theory on Kähler `1`-forms `Ω[A⁄k]` and `k`-derivations
`Derivation k A A` over an arbitrary commutative `k`-algebra `A`, building on
`PaperLib.AlgebraicGeometry.Foliation.KaehlerExterior`,
`PaperLib.AlgebraicGeometry.Foliation.BottConnection`, and
`PaperLib.AlgebraicGeometry.Foliation.FrobeniusPfaffian`:

1. **Annihilator derivations and conormal–derivation Galois connection**:
   - `KaehlerDifferential.annihilatorDerivations Ω`: the `A`-submodule of `Derivation k A A`
     annihilating every `1`-form in `Ω : Submodule A Ω[A⁄k]`, automatically saturated over any
     commutative ring `A` (`KaehlerDifferential.isSaturated_annihilatorDerivations`).
   - Antitone Galois connection between `KaehlerDifferential.conormalSubmodule` and
     `KaehlerDifferential.annihilatorDerivations`
     (`KaehlerDifferential.le_conormalSubmodule_iff_le_annihilatorDerivations`), together with
     triple-application absorption identities.
   - `KaehlerDifferential.pfaffianSaturation Ω`: the closure operator
     `conormalSubmodule (annihilatorDerivations Ω)`
     (`KaehlerDifferential.pfaffianSaturationClosureOperator`), contrasted with the non-saturated
     rank-one Pfaffian module `Span(X • dY)` on `k[X, Y]`.
2. **Pfaffian Frobenius integrability and algebraic foliations**:
   - `KaehlerDifferential.IsIntegrablePfaffian Ω`: Frobenius condition
     `∀ ω ∈ Ω, extDeriv k A ω ∈ wedgeOneSubmodule Ω`.
   - `KaehlerDifferential.isInvolutive_annihilatorDerivations` and
     `KaehlerDifferential.isAlgebraicFoliation_annihilatorDerivations`: every integrable Pfaffian
     submodule cuts out an involutive algebraic foliation `annihilatorDerivations Ω`.
3. **Point-tangent evaluation pairing at an `R`-point**:
   - `KaehlerDifferential.IsPointDerivation t` and
     `KaehlerDifferential.pointDerivationSubmodule t`:
     the `R`-submodule of `R`-linear point derivations `A →ₗ[R] R` at an `R`-algebra morphism
     `t : A →ₐ[R] R`.
   - `KaehlerDifferential.evalAtPoint t : Ω[A⁄R] →ₗ[R] (pointDerivationSubmodule t →ₗ[R] R)`:
     canonical `R`-bilinear pairing descending across `KaehlerDifferential.kerTotal R A` via the
     Leibniz kernel relation, together with `KaehlerDifferential.annihilatorPointDerivations`.
4. **Polynomial witnesses**:
   - Integrability of the exact hyperbola `1`-form `X₀ dX₁ + X₁ dX₀ = d(X₀ X₁)` on
     `MvPolynomial (Fin 2) k` versus non-integrability of the contact `1`-form `dX₂ - X₀ dX₁`
     on `MvPolynomial (Fin 3) ℚ`.

## Main declarations

* `KaehlerDifferential.annihilatorDerivations`: `A`-submodule of derivations annihilating `Ω`.
* `KaehlerDifferential.le_conormalSubmodule_iff_le_annihilatorDerivations`: conormal–derivation
  Galois connection.
* `KaehlerDifferential.pfaffianSaturation`,
  `KaehlerDifferential.pfaffianSaturationClosureOperator`: Pfaffian saturation closure operator.
* `KaehlerDifferential.IsIntegrablePfaffian`: differential-ideal Frobenius integrability of `Ω`.
* `KaehlerDifferential.isInvolutive_annihilatorDerivations`,
  `KaehlerDifferential.isAlgebraicFoliation_annihilatorDerivations`: involutivity and algebraic
  foliation structure of `annihilatorDerivations Ω`.
* `KaehlerDifferential.IsPointDerivation`, `KaehlerDifferential.pointDerivationSubmodule`,
  `KaehlerDifferential.evalAtPoint`, `KaehlerDifferential.annihilatorPointDerivations`:
  point-tangent spaces at `R`-points and canonical evaluation pairing with `Ω[A⁄R]`.
* `KaehlerDifferential.not_pfaffianSaturation_eq_self_X_smul_D_Y`,
  `KaehlerDifferential.isAlgebraicFoliation_annihilatorDerivations_hyperbola`,
  `KaehlerDifferential.not_isIntegrablePfaffian_span_contactForm`: polynomial witnesses.
-/

public section

namespace KaehlerDifferential

/-! ### 1. Annihilator derivations, Galois duality, and Pfaffian saturation -/

section AnnihilatorAndSaturation

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The `A`-submodule of `Derivation k A A` consisting of all `k`-derivations annihilating
every Kähler `1`-form in `Ω : Submodule A Ω[A⁄k]`. -/
noncomputable def annihilatorDerivations (Ω : Submodule A Ω[A⁄k]) :
    Submodule A (Derivation k A A) where
  carrier := {v : Derivation k A A | ∀ ω ∈ Ω, v.liftKaehlerDifferential ω = 0}
  zero_mem' ω _ := by
    have hz : (0 : Derivation k A A).liftKaehlerDifferential = 0 :=
      (linearMapEquivDerivation k A).symm.map_zero
    rw [hz, LinearMap.zero_apply]
  add_mem' {v₁ v₂} hv₁ hv₂ ω hω := by
    have hadd : (v₁ + v₂).liftKaehlerDifferential =
        v₁.liftKaehlerDifferential + v₂.liftKaehlerDifferential :=
      (linearMapEquivDerivation k A).symm.map_add v₁ v₂
    rw [hadd, LinearMap.add_apply, hv₁ ω hω, hv₂ ω hω, add_zero]
  smul_mem' a {v} hv ω hω := by
    have hsmul : (a • v).liftKaehlerDifferential = a • v.liftKaehlerDifferential :=
      (linearMapEquivDerivation k A).symm.map_smul a v
    rw [hsmul, LinearMap.smul_apply, hv ω hω, smul_zero]

/-- Definitional unfolding of the carrier set of `KaehlerDifferential.annihilatorDerivations`. -/
theorem annihilatorDerivations_def (Ω : Submodule A Ω[A⁄k]) :
    (annihilatorDerivations Ω : Set (Derivation k A A)) =
      {v : Derivation k A A | ∀ ω ∈ Ω, v.liftKaehlerDifferential ω = 0} := by
  rfl

/-- Membership characterization for `KaehlerDifferential.annihilatorDerivations`. -/
@[simp, grind =]
theorem mem_annihilatorDerivations_iff {Ω : Submodule A Ω[A⁄k]} {v : Derivation k A A} :
    v ∈ annihilatorDerivations Ω ↔ ∀ ω ∈ Ω, v.liftKaehlerDifferential ω = 0 := by
  rfl

/-- `annihilatorDerivations` is antitone with respect to inclusion of Pfaffian submodules. -/
theorem annihilatorDerivations_anti {Ω₁ Ω₂ : Submodule A Ω[A⁄k]} (h : Ω₁ ≤ Ω₂) :
    annihilatorDerivations Ω₂ ≤ annihilatorDerivations Ω₁ :=
  fun _ hv ω hω ↦ hv ω (h hω)

/-- The annihilator derivations of the zero submodule `⊥ ≤ Ω[A⁄k]` form the entire module
`⊤ : Submodule A (Derivation k A A)`. -/
@[simp]
theorem annihilatorDerivations_bot :
    annihilatorDerivations (⊥ : Submodule A Ω[A⁄k]) = ⊤ := by
  ext v
  simp

/-- The annihilator derivations of the whole module `⊤ ≤ Ω[A⁄k]` reduce to `⊥`. -/
@[simp]
theorem annihilatorDerivations_top :
    annihilatorDerivations (⊤ : Submodule A Ω[A⁄k]) = ⊥ := by
  ext v
  simp only [mem_annihilatorDerivations_iff, Submodule.mem_top, forall_const, Submodule.mem_bot]
  refine ⟨fun hv ↦ Derivation.ext fun a ↦ ?_, fun hv ω ↦ ?_⟩
  · have h := hv (D k A a)
    simp only [Derivation.liftKaehlerDifferential_comp_D] at h
    simpa only [zero_apply] using h
  · subst hv
    have hz : (0 : Derivation k A A).liftKaehlerDifferential = 0 :=
      (linearMapEquivDerivation k A).symm.map_zero
    rw [hz, LinearMap.zero_apply]

/-- `annihilatorDerivations` converts binary suprema into binary infima. -/
theorem annihilatorDerivations_sup (Ω₁ Ω₂ : Submodule A Ω[A⁄k]) :
    annihilatorDerivations (Ω₁ ⊔ Ω₂) =
      annihilatorDerivations Ω₁ ⊓ annihilatorDerivations Ω₂ := by
  ext v
  simp only [mem_annihilatorDerivations_iff, Submodule.mem_inf]
  refine ⟨fun h ↦ ⟨fun ω hω ↦ h ω (Submodule.mem_sup_left hω),
    fun ω hω ↦ h ω (Submodule.mem_sup_right hω)⟩, fun ⟨h₁, h₂⟩ ω hω ↦ ?_⟩
  rcases Submodule.mem_sup.mp hω with ⟨ω₁, hω₁, ω₂, hω₂, rfl⟩
  rw [map_add, h₁ ω₁ hω₁, h₂ ω₂ hω₂, add_zero]

/-- Membership in `annihilatorDerivations (Submodule.span A S)` reduces to annihilation of
the generators `S`. -/
theorem mem_annihilatorDerivations_span_iff {S : Set Ω[A⁄k]} {v : Derivation k A A} :
    v ∈ annihilatorDerivations (Submodule.span A S) ↔
      ∀ ω ∈ S, v.liftKaehlerDifferential ω = 0 := by
  refine ⟨fun hv ω hω ↦ hv ω (Submodule.subset_span hω), fun h ω hω ↦ ?_⟩
  refine Submodule.span_induction (fun η hη ↦ h η hη) (map_zero _)
    (fun η₁ η₂ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
    (fun a η _ hη ↦ by rw [map_smul, hη, smul_zero]) hω

/-- The annihilator derivations of a cyclic Pfaffian submodule `Submodule.span A {ω}` coincide
with `KaehlerDifferential.kerForm ω`. -/
@[simp]
theorem annihilatorDerivations_span_singleton (ω : Ω[A⁄k]) :
    annihilatorDerivations (Submodule.span A {ω}) = kerForm ω := by
  ext v
  rw [mem_annihilatorDerivations_span_iff]
  simp

/-- Over an arbitrary commutative `k`-algebra `A`, `annihilatorDerivations Ω` is always a
saturated `A`-submodule of `Derivation k A A`. -/
theorem isSaturated_annihilatorDerivations (Ω : Submodule A Ω[A⁄k]) :
    (annihilatorDerivations Ω).IsSaturated := by
  rw [Submodule.isSaturated_def, Submodule.isSaturatedBy_def]
  intro s hs v hsv ω hω
  have hsmul : (s • v).liftKaehlerDifferential = s • v.liftKaehlerDifferential :=
    (linearMapEquivDerivation k A).symm.map_smul s v
  have h0 : s • v.liftKaehlerDifferential ω = 0 := by
    have := mem_annihilatorDerivations_iff.mp hsv ω hω
    rwa [hsmul, LinearMap.smul_apply] at this
  exact (isRegular_iff_mem_nonZeroDivisors.mpr hs).smul_eq_zero_iff_right.mp h0

/-- Fundamental Galois duality between `KaehlerDifferential.conormalSubmodule` and
`KaehlerDifferential.annihilatorDerivations`. -/
theorem le_conormalSubmodule_iff_le_annihilatorDerivations
    {Ω : Submodule A Ω[A⁄k]} {F : Submodule A (Derivation k A A)} :
    Ω ≤ conormalSubmodule F ↔ F ≤ annihilatorDerivations Ω := by
  constructor
  · intro h v hv ω hω
    exact mem_conormalSubmodule_iff.mp (h hω) hv
  · intro h ω hω
    exact mem_conormalSubmodule_iff.mpr fun v hv ↦ h hv ω hω

/-- Bundled antitone `GaloisConnection` between `conormalSubmodule` and `annihilatorDerivations`
via `OrderDual`. -/
theorem galoisConnection_conormalSubmodule_annihilatorDerivations :
    GaloisConnection
      (OrderDual.toDual ∘ (conormalSubmodule (k := k) (A := A)))
      (annihilatorDerivations ∘ OrderDual.ofDual) :=
  fun _ _ ↦ le_conormalSubmodule_iff_le_annihilatorDerivations

/-- Every Pfaffian submodule `Ω` is contained in the conormal submodule of its annihilator
derivations. -/
theorem le_conormalSubmodule_annihilatorDerivations (Ω : Submodule A Ω[A⁄k]) :
    Ω ≤ conormalSubmodule (annihilatorDerivations Ω) :=
  le_conormalSubmodule_iff_le_annihilatorDerivations.mpr le_rfl

/-- Every derivation submodule `F` is contained in the annihilator derivations of its conormal
submodule. -/
theorem le_annihilatorDerivations_conormalSubmodule (F : Submodule A (Derivation k A A)) :
    F ≤ annihilatorDerivations (conormalSubmodule F) :=
  le_conormalSubmodule_iff_le_annihilatorDerivations.mp le_rfl

/-- Triple-application Galois absorption for `annihilatorDerivations`. -/
@[simp]
theorem annihilatorDerivations_conormalSubmodule_annihilatorDerivations
    (Ω : Submodule A Ω[A⁄k]) :
    annihilatorDerivations (conormalSubmodule (annihilatorDerivations Ω)) =
      annihilatorDerivations Ω :=
  le_antisymm
    (annihilatorDerivations_anti (le_conormalSubmodule_annihilatorDerivations Ω))
    (le_annihilatorDerivations_conormalSubmodule (annihilatorDerivations Ω))

/-- Triple-application Galois absorption for `conormalSubmodule`. -/
@[simp]
theorem conormalSubmodule_annihilatorDerivations_conormalSubmodule
    (F : Submodule A (Derivation k A A)) :
    conormalSubmodule (annihilatorDerivations (conormalSubmodule F)) =
      conormalSubmodule F :=
  le_antisymm
    (conormalSubmodule_anti (le_annihilatorDerivations_conormalSubmodule F))
    (le_conormalSubmodule_annihilatorDerivations (conormalSubmodule F))

/-- The Pfaffian saturation `conormalSubmodule (annihilatorDerivations Ω)` of a submodule
`Ω : Submodule A Ω[A⁄k]`. -/
noncomputable def pfaffianSaturation (Ω : Submodule A Ω[A⁄k]) : Submodule A Ω[A⁄k] :=
  conormalSubmodule (annihilatorDerivations Ω)

/-- Definitional unfolding of `KaehlerDifferential.pfaffianSaturation`. -/
theorem pfaffianSaturation_def (Ω : Submodule A Ω[A⁄k]) :
    pfaffianSaturation Ω = conormalSubmodule (annihilatorDerivations Ω) := by
  rfl

/-- Membership characterization for `KaehlerDifferential.pfaffianSaturation`. -/
@[simp, grind =]
theorem mem_pfaffianSaturation_iff {Ω : Submodule A Ω[A⁄k]} {ω : Ω[A⁄k]} :
    ω ∈ pfaffianSaturation Ω ↔
      ∀ ⦃v : Derivation k A A⦄, (∀ η ∈ Ω, v.liftKaehlerDifferential η = 0) →
        v.liftKaehlerDifferential ω = 0 := by
  rw [pfaffianSaturation_def, mem_conormalSubmodule_iff]
  simp only [mem_annihilatorDerivations_iff]

/-- Every Pfaffian submodule is contained in its Pfaffian saturation. -/
theorem le_pfaffianSaturation (Ω : Submodule A Ω[A⁄k]) :
    Ω ≤ pfaffianSaturation Ω :=
  le_conormalSubmodule_annihilatorDerivations Ω

/-- `KaehlerDifferential.pfaffianSaturation` is monotone. -/
theorem pfaffianSaturation_mono {Ω₁ Ω₂ : Submodule A Ω[A⁄k]} (h : Ω₁ ≤ Ω₂) :
    pfaffianSaturation Ω₁ ≤ pfaffianSaturation Ω₂ :=
  conormalSubmodule_anti (annihilatorDerivations_anti h)

/-- Idempotence of `KaehlerDifferential.pfaffianSaturation`. -/
@[simp]
theorem pfaffianSaturation_pfaffianSaturation (Ω : Submodule A Ω[A⁄k]) :
    pfaffianSaturation (pfaffianSaturation Ω) = pfaffianSaturation Ω :=
  conormalSubmodule_annihilatorDerivations_conormalSubmodule (annihilatorDerivations Ω)

/-- Adjunction equivalence `pfaffianSaturation Ω₁ ≤ pfaffianSaturation Ω₂ ↔
Ω₁ ≤ pfaffianSaturation Ω₂`. -/
theorem pfaffianSaturation_le_iff {Ω₁ Ω₂ : Submodule A Ω[A⁄k]} :
    pfaffianSaturation Ω₁ ≤ pfaffianSaturation Ω₂ ↔ Ω₁ ≤ pfaffianSaturation Ω₂ :=
  ⟨fun h ↦ (le_pfaffianSaturation Ω₁).trans h,
    fun h ↦ (pfaffianSaturation_mono h).trans (pfaffianSaturation_pfaffianSaturation Ω₂).le⟩

/-- Passing to `pfaffianSaturation Ω` leaves `annihilatorDerivations` unchanged. -/
@[simp]
theorem annihilatorDerivations_pfaffianSaturation (Ω : Submodule A Ω[A⁄k]) :
    annihilatorDerivations (pfaffianSaturation Ω) = annihilatorDerivations Ω :=
  annihilatorDerivations_conormalSubmodule_annihilatorDerivations Ω

/-- The Pfaffian saturation of `⊤` is `⊤`. -/
@[simp]
theorem pfaffianSaturation_top :
    pfaffianSaturation (⊤ : Submodule A Ω[A⁄k]) = ⊤ :=
  top_le_iff.mp (le_pfaffianSaturation ⊤)

/-- A Pfaffian submodule equals its Pfaffian saturation if and only if it is the conormal
submodule of some `A`-submodule of derivations. -/
theorem pfaffianSaturation_eq_self_iff {Ω : Submodule A Ω[A⁄k]} :
    pfaffianSaturation Ω = Ω ↔ ∃ F : Submodule A (Derivation k A A), Ω = conormalSubmodule F := by
  refine ⟨fun h ↦ ⟨annihilatorDerivations Ω, h.symm⟩, ?_⟩
  rintro ⟨F, rfl⟩
  exact conormalSubmodule_annihilatorDerivations_conormalSubmodule F

/-- `KaehlerDifferential.pfaffianSaturation` bundled as a `ClosureOperator` on
`Submodule A Ω[A⁄k]`. -/
noncomputable def pfaffianSaturationClosureOperator : ClosureOperator (Submodule A Ω[A⁄k]) :=
  ClosureOperator.mk' pfaffianSaturation
    (fun _ _ h ↦ pfaffianSaturation_mono h)
    le_pfaffianSaturation
    (fun Ω ↦ (pfaffianSaturation_pfaffianSaturation Ω).le)

/-- Definitional unfolding of `KaehlerDifferential.pfaffianSaturationClosureOperator`. -/
theorem pfaffianSaturationClosureOperator_def :
    (pfaffianSaturationClosureOperator : ClosureOperator (Submodule A Ω[A⁄k])) =
      ClosureOperator.mk' pfaffianSaturation
        (fun _ _ h ↦ pfaffianSaturation_mono h)
        le_pfaffianSaturation
        (fun Ω ↦ (pfaffianSaturation_pfaffianSaturation Ω).le) := by
  rfl

/-- Applying `KaehlerDifferential.pfaffianSaturationClosureOperator` yields
`KaehlerDifferential.pfaffianSaturation`. -/
@[simp, grind =]
theorem pfaffianSaturationClosureOperator_apply (Ω : Submodule A Ω[A⁄k]) :
    pfaffianSaturationClosureOperator Ω = pfaffianSaturation Ω := by
  rfl

/-- Closed elements of `pfaffianSaturationClosureOperator` are submodules satisfying
`pfaffianSaturation Ω = Ω`. -/
@[simp, grind =]
theorem pfaffianSaturationClosureOperator_isClosed_iff {Ω : Submodule A Ω[A⁄k]} :
    pfaffianSaturationClosureOperator.IsClosed Ω ↔ pfaffianSaturation Ω = Ω := by
  rw [ClosureOperator.isClosed_iff]
  change pfaffianSaturationClosureOperator Ω = Ω ↔ pfaffianSaturation Ω = Ω
  rw [pfaffianSaturationClosureOperator_apply]

end AnnihilatorAndSaturation

/-! ### 2. Integrable Pfaffian systems and algebraic foliations -/

section IntegrablePfaffian

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Monotonicity of `KaehlerDifferential.wedgeOneSubmodule` with respect to submodule
inclusion. -/
theorem wedgeOneSubmodule_mono {M₁ M₂ : Submodule A Ω[A⁄k]} (h : M₁ ≤ M₂) :
    wedgeOneSubmodule M₁ ≤ wedgeOneSubmodule M₂ := by
  rw [wedgeOneSubmodule_def, wedgeOneSubmodule_def, Submodule.span_le]
  rintro ξ ⟨η, hη, θ, rfl⟩
  exact Submodule.subset_span ⟨η, h hη, θ, rfl⟩

/-- A Pfaffian `A`-submodule `Ω ≤ Ω[A⁄k]` satisfies the Frobenius–Pfaffian integrability
condition if `extDeriv k A ω ∈ wedgeOneSubmodule Ω` for every `ω ∈ Ω`. -/
def IsIntegrablePfaffian (Ω : Submodule A Ω[A⁄k]) : Prop :=
  ∀ ω ∈ Ω, extDeriv k A ω ∈ wedgeOneSubmodule Ω

/-- Definitional unfolding of `KaehlerDifferential.IsIntegrablePfaffian`. -/
theorem isIntegrablePfaffian_def (Ω : Submodule A Ω[A⁄k]) :
    IsIntegrablePfaffian Ω = (∀ ω ∈ Ω, extDeriv k A ω ∈ wedgeOneSubmodule Ω) := by
  rfl

/-- Characterization of `KaehlerDifferential.IsIntegrablePfaffian` by differential-ideal
closure `extDeriv k A ω ∈ wedgeOneSubmodule Ω`. -/
@[simp, grind =]
theorem isIntegrablePfaffian_iff {Ω : Submodule A Ω[A⁄k]} :
    IsIntegrablePfaffian Ω ↔ ∀ ω ∈ Ω, extDeriv k A ω ∈ wedgeOneSubmodule Ω := by
  rfl

/-- The zero Pfaffian submodule `⊥ ≤ Ω[A⁄k]` is integrable. -/
theorem isIntegrablePfaffian_bot :
    IsIntegrablePfaffian (⊥ : Submodule A Ω[A⁄k]) := by
  rintro ω rfl
  simp

/-- The full module `⊤ : Submodule A Ω[A⁄k]` is integrable. -/
theorem isIntegrablePfaffian_top :
    IsIntegrablePfaffian (⊤ : Submodule A Ω[A⁄k]) := by
  have htop : ∀ ω : Ω[A⁄k],
      extDeriv k A ω ∈ wedgeOneSubmodule (⊤ : Submodule A Ω[A⁄k]) := by
    intro ω
    obtain ⟨f, rfl⟩ := linearCombination_surjective k A ω
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact add_mem h₁ h₂
    | single b a =>
      rw [Finsupp.linearCombination_single, extDeriv_smul_D]
      exact ι_mul_ι_mem_wedgeOneSubmodule Submodule.mem_top (D k A b)
  exact fun ω _ ↦ htop ω

/-- A spanned Pfaffian submodule `Submodule.span A S` is integrable if and only if the
differential-ideal condition holds on every generator `ω ∈ S`. -/
theorem isIntegrablePfaffian_span_iff {S : Set Ω[A⁄k]} :
    IsIntegrablePfaffian (Submodule.span A S) ↔
      ∀ ω ∈ S, extDeriv k A ω ∈ wedgeOneSubmodule (Submodule.span A S) := by
  refine ⟨fun h ω hω ↦ h ω (Submodule.subset_span hω), fun h ω hω ↦ ?_⟩
  refine Submodule.span_induction (fun η hη ↦ h η hη) (by simp)
    (fun η₁ η₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun a η hη_mem hη ↦ ?_) hω
  rw [extDeriv_smul]
  exact add_mem (ι_mul_ι_mem_wedgeOneSubmodule_right (D k A a) hη_mem)
    (Submodule.smul_mem _ a hη)

/-- Every Pfaffian submodule generated by exact Kähler `1`-forms `D k A '' S` is integrable. -/
theorem isIntegrablePfaffian_span_D (S : Set A) :
    IsIntegrablePfaffian (Submodule.span A (D k A '' S)) := by
  rw [isIntegrablePfaffian_span_iff]
  rintro _ ⟨f, _, rfl⟩
  rw [extDeriv_D]
  exact Submodule.zero_mem _

/-- A cyclic Pfaffian submodule `Submodule.span A {ω}` is integrable whenever
`extDeriv k A ω = ι θ * ι ω` for some `θ : Ω[A⁄k]` (in particular when `ω` is closed). -/
theorem isIntegrablePfaffian_span_singleton_of_extDeriv_eq_ι_mul_ι {ω : Ω[A⁄k]}
    (hω : ∃ θ : Ω[A⁄k], extDeriv k A ω = ExteriorAlgebra.ι A θ * ExteriorAlgebra.ι A ω) :
    IsIntegrablePfaffian (Submodule.span A {ω}) := by
  rw [isIntegrablePfaffian_span_iff]
  rintro _ rfl
  obtain ⟨θ, hθ⟩ := hω
  rw [hθ]
  exact ι_mul_ι_mem_wedgeOneSubmodule_right θ (Submodule.subset_span rfl)

/-- If a Pfaffian submodule `Ω ≤ Ω[A⁄k]` is integrable, then its annihilator derivation
submodule `annihilatorDerivations Ω` is Lie-involutive. -/
theorem isInvolutive_annihilatorDerivations {Ω : Submodule A Ω[A⁄k]}
    (hΩ : IsIntegrablePfaffian Ω) :
    Derivation.IsInvolutive (annihilatorDerivations Ω) := by
  rw [Derivation.isInvolutive_iff]
  intro v hv w hw ω hω
  have hmem : extDeriv k A ω ∈ wedgeOneSubmodule (conormalSubmodule (annihilatorDerivations Ω)) :=
    wedgeOneSubmodule_mono (le_conormalSubmodule_annihilatorDerivations Ω) (hΩ ω hω)
  have hpair := bivectorPair_eq_zero_of_mem_wedgeOneSubmodule hmem hv hw
  rw [bivectorPair_extDeriv, mem_annihilatorDerivations_iff.mp hw ω hω,
    mem_annihilatorDerivations_iff.mp hv ω hω, map_zero, map_zero, sub_self, zero_sub,
    neg_eq_zero] at hpair
  exact hpair

/-- Every integrable Pfaffian submodule `Ω ≤ Ω[A⁄k]` defines an algebraic foliation
`annihilatorDerivations Ω` over any commutative `k`-algebra `A`. -/
theorem isAlgebraicFoliation_annihilatorDerivations {Ω : Submodule A Ω[A⁄k]}
    (hΩ : IsIntegrablePfaffian Ω) :
    Derivation.IsAlgebraicFoliation (annihilatorDerivations Ω) :=
  Derivation.isAlgebraicFoliation_iff.mpr
    ⟨isSaturated_annihilatorDerivations Ω, isInvolutive_annihilatorDerivations hΩ⟩

end IntegrablePfaffian

/-! ### 3. Point-tangent spaces and evaluation pairing at an `R`-point -/

section PointTangent

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- An `R`-linear functional `v : A →ₗ[R] R` is a point derivation at an `R`-point
`t : A →ₐ[R] R` if it satisfies the pointed Leibniz law `v (a * b) = t a * v b + t b * v a`. -/
def IsPointDerivation (t : A →ₐ[R] R) (v : A →ₗ[R] R) : Prop :=
  ∀ a b : A, v (a * b) = t a * v b + t b * v a

/-- Definitional unfolding of `KaehlerDifferential.IsPointDerivation`. -/
theorem isPointDerivation_def (t : A →ₐ[R] R) (v : A →ₗ[R] R) :
    IsPointDerivation t v = (∀ a b : A, v (a * b) = t a * v b + t b * v a) := by
  rfl

/-- Characterization of `KaehlerDifferential.IsPointDerivation` via the pointed Leibniz rule. -/
@[simp, grind =]
theorem isPointDerivation_iff {t : A →ₐ[R] R} {v : A →ₗ[R] R} :
    IsPointDerivation t v ↔ ∀ a b : A, v (a * b) = t a * v b + t b * v a := by
  rfl

/-- Every point derivation at `t : A →ₐ[R] R` vanishes at `1 : A`. -/
theorem IsPointDerivation.map_one {t : A →ₐ[R] R} {v : A →ₗ[R] R}
    (hv : IsPointDerivation t v) : v 1 = 0 :=
  add_left_cancel (a := v 1) (by simpa [t.map_one] using (hv 1 1).symm)

/-- Every point derivation at `t : A →ₐ[R] R` vanishes on scalars `algebraMap R A r`. -/
theorem IsPointDerivation.map_algebraMap {t : A →ₐ[R] R} {v : A →ₗ[R] R}
    (hv : IsPointDerivation t v) (r : R) : v (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hv.map_one, smul_zero]

/-- The Zariski tangent space `pointDerivationSubmodule t` at an `R`-point `t : A →ₐ[R] R`,
realized as the `R`-submodule of point derivations inside `A →ₗ[R] R`. -/
def pointDerivationSubmodule (t : A →ₐ[R] R) : Submodule R (A →ₗ[R] R) where
  carrier := {v : A →ₗ[R] R | IsPointDerivation t v}
  zero_mem' a b := by simp
  add_mem' {v₁ v₂} h₁ h₂ a b := by
    simp only [LinearMap.add_apply, h₁ a b, h₂ a b]
    ring
  smul_mem' r {v} hv a b := by
    simp only [LinearMap.smul_apply, smul_eq_mul, hv a b]
    ring

/-- Definitional unfolding of the carrier of `KaehlerDifferential.pointDerivationSubmodule`. -/
theorem pointDerivationSubmodule_def (t : A →ₐ[R] R) :
    (pointDerivationSubmodule t : Set (A →ₗ[R] R)) =
      {v : A →ₗ[R] R | IsPointDerivation t v} := by
  rfl

/-- Membership characterization for `KaehlerDifferential.pointDerivationSubmodule`. -/
@[simp, grind =]
theorem mem_pointDerivationSubmodule_iff {t : A →ₐ[R] R} {v : A →ₗ[R] R} :
    v ∈ pointDerivationSubmodule t ↔ ∀ a b : A, v (a * b) = t a * v b + t b * v a := by
  rfl

/-- Postcomposition with `t : A →ₐ[R] R` maps any global derivation `d : Derivation R A A`
`R`-linearly into the point-tangent space `pointDerivationSubmodule t`. -/
def compPointDerivation (t : A →ₐ[R] R) :
    Derivation R A A →ₗ[R] pointDerivationSubmodule t where
  toFun d :=
    ⟨t.toLinearMap.comp (d : A →ₗ[R] A), fun a b ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Derivation.coeFn_coe,
        d.leibniz, map_add, smul_eq_mul, map_mul]⟩
  map_add' d₁ d₂ := by
    ext a
    simp
  map_smul' r d := by
    ext a
    simp

/-- Evaluation formula for `KaehlerDifferential.compPointDerivation`. -/
@[simp, grind =]
theorem compPointDerivation_apply (t : A →ₐ[R] R) (d : Derivation R A A) (a : A) :
    (compPointDerivation t d).1 a = t (d a) := by
  rfl

/-- Pre-quotient `R`-bilinear evaluation pairing
`(A →₀ A) →ₗ[R] (pointDerivationSubmodule t →ₗ[R] R)` sending `Finsupp.single b a` and `v` to
`t a * v.1 b`. -/
noncomputable def evalAtPointTotal (t : A →ₐ[R] R) :
    (A →₀ A) →ₗ[R] (pointDerivationSubmodule t →ₗ[R] R) :=
  Finsupp.lsum R fun b : A ↦
    { toFun := fun a ↦
        { toFun := fun v ↦ t a * v.1 b
          map_add' := fun v₁ v₂ ↦ by simp [mul_add]
          map_smul' := fun r v ↦ by simp [smul_eq_mul, mul_left_comm] }
      map_add' := fun a₁ a₂ ↦ by
        ext v
        simp [map_add, add_mul]
      map_smul' := fun r a ↦ by
        ext v
        simp [map_smul, smul_eq_mul, mul_assoc] }

/-- Definitional unfolding of `KaehlerDifferential.evalAtPointTotal`. -/
theorem evalAtPointTotal_def (t : A →ₐ[R] R) :
    evalAtPointTotal t =
      Finsupp.lsum R fun b : A ↦
        { toFun := fun a ↦
            { toFun := fun v ↦ t a * v.1 b
              map_add' := fun v₁ v₂ ↦ by simp [mul_add]
              map_smul' := fun r v ↦ by simp [smul_eq_mul, mul_left_comm] }
          map_add' := fun a₁ a₂ ↦ by
            ext v
            simp [map_add, add_mul]
          map_smul' := fun r a ↦ by
            ext v
            simp [map_smul, smul_eq_mul, mul_assoc] } := by
  rfl

/-- Evaluation of `evalAtPointTotal t` on a single generator `Finsupp.single b a`. -/
@[simp, grind =]
theorem evalAtPointTotal_single (t : A →ₐ[R] R) (b a : A)
    (v : pointDerivationSubmodule t) :
    evalAtPointTotal t (Finsupp.single b a) v = t a * v.1 b := by
  simp [evalAtPointTotal]

/-- Well-definedness of `evalAtPointTotal t` on `kerTotal R A` via the pointed Leibniz kernel
relation at `t`. -/
theorem evalAtPointTotal_eq_zero_of_mem_kerTotal (t : A →ₐ[R] R) {f : A →₀ A}
    (hf : f ∈ kerTotal R A) (v : pointDerivationSubmodule t) :
    evalAtPointTotal t f v = 0 := by
  suffices h : ∀ s : A, evalAtPointTotal t (s • f) v = 0 by simpa only [one_smul] using h 1
  refine Submodule.span_induction (fun g hg s ↦ ?_) (fun s ↦ by simp)
    (fun g₁ g₂ _ _ h₁ h₂ s ↦ by rw [smul_add, map_add, LinearMap.add_apply, h₁ s, h₂ s, add_zero])
    (fun c g _ hg s ↦ by simpa only [mul_smul] using hg (s * c)) hf
  rcases hg with (⟨⟨x, y⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩) | ⟨r, rfl⟩
  · simp only [smul_sub, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one, map_sub, map_add,
      LinearMap.sub_apply, LinearMap.add_apply, evalAtPointTotal_single]
    ring
  · simp only [smul_sub, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one, map_sub, map_add,
      LinearMap.sub_apply, LinearMap.add_apply, evalAtPointTotal_single, map_mul, v.2 x y]
    ring
  · simp only [Finsupp.smul_single, smul_eq_mul, mul_one, evalAtPointTotal_single,
      v.2.map_algebraMap r, mul_zero]

private noncomputable def evalAtPointQuot (t : A →ₐ[R] R) :
    ((A →₀ A) ⧸ kerTotal R A) →ₗ[R] (pointDerivationSubmodule t →ₗ[R] R) where
  toFun q := Quotient.liftOn' q (evalAtPointTotal t) fun f₁ f₂ h ↦ by
    rw [← sub_eq_zero, ← map_sub]
    ext v
    exact evalAtPointTotal_eq_zero_of_mem_kerTotal t
      ((Submodule.quotientRel_def (kerTotal R A)).mp h) v
  map_add' q₁ q₂ := Submodule.Quotient.induction_on _ q₁ fun f₁ ↦
    Submodule.Quotient.induction_on _ q₂ fun f₂ ↦ map_add (evalAtPointTotal t) f₁ f₂
  map_smul' r q := Submodule.Quotient.induction_on _ q fun f ↦ by
    change evalAtPointTotal t (r • f) = r • evalAtPointTotal t f
    exact map_smul (evalAtPointTotal t) r f

/-- Canonical `R`-bilinear pairing `Ω[A⁄R] →ₗ[R] (pointDerivationSubmodule t →ₗ[R] R)` at an
`R`-point `t : A →ₐ[R] R`, sending `a • D R A b` and `v` to `t a * v.1 b`. -/
noncomputable def evalAtPoint (t : A →ₐ[R] R) :
    Ω[A⁄R] →ₗ[R] (pointDerivationSubmodule t →ₗ[R] R) :=
  evalAtPointQuot t ∘ₗ (quotKerTotalEquiv R A).symm.toLinearMap.restrictScalars R

/-- Definitional unfolding of `KaehlerDifferential.evalAtPoint`. -/
theorem evalAtPoint_def (t : A →ₐ[R] R) (ω : Ω[A⁄R]) :
    evalAtPoint t ω =
      Quotient.liftOn' ((quotKerTotalEquiv R A).symm ω) (evalAtPointTotal t)
        (fun f₁ f₂ h ↦ by
          rw [← sub_eq_zero, ← map_sub]
          ext v
          exact evalAtPointTotal_eq_zero_of_mem_kerTotal t
            ((Submodule.quotientRel_def (kerTotal R A)).mp h) v) := by
  rfl

/-- Evaluation of `KaehlerDifferential.evalAtPoint` on a rank-one `1`-form `a • D R A b`. -/
@[grind =]
theorem evalAtPoint_smul_D (t : A →ₐ[R] R) (a b : A) (v : pointDerivationSubmodule t) :
    evalAtPoint t (a • D R A b) v = t a * v.1 b := by
  have hsymm : (quotKerTotalEquiv R A).symm (a • D R A b) =
      (kerTotal R A).mkQ (Finsupp.single b a) := by
    rw [LinearEquiv.map_smul]
    have hd : (quotKerTotalEquiv R A).symm (D R A b) =
        (kerTotal R A).mkQ (Finsupp.single b 1) :=
      congr($(quotKerTotalEquiv_symm_comp_D R A) b)
    rw [hd, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  change evalAtPointQuot t ((quotKerTotalEquiv R A).symm (a • D R A b)) v = _
  rw [hsymm]
  exact evalAtPointTotal_single t b a v

/-- Evaluation of `KaehlerDifferential.evalAtPoint` on an exact generator `D R A b`. -/
@[simp, grind =]
theorem evalAtPoint_D (t : A →ₐ[R] R) (b : A) (v : pointDerivationSubmodule t) :
    evalAtPoint t (D R A b) v = v.1 b := by
  have h := evalAtPoint_smul_D t 1 b v
  rwa [one_smul, map_one, one_mul] at h

/-- `A`-scalar compatibility of `KaehlerDifferential.evalAtPoint`:
`evalAtPoint t (a • ω) v = t a * evalAtPoint t ω v`. -/
@[simp]
theorem evalAtPoint_smul (t : A →ₐ[R] R) (a : A) (ω : Ω[A⁄R])
    (v : pointDerivationSubmodule t) :
    evalAtPoint t (a • ω) v = t a * evalAtPoint t ω v := by
  obtain ⟨f, rfl⟩ := linearCombination_surjective R A ω
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [smul_add, h₁, h₂, mul_add]
  | single b c => simp [evalAtPoint_smul_D, smul_smul, map_mul, mul_assoc]

/-- Leibniz kernel compatibility of `KaehlerDifferential.evalAtPoint`:
`evalAtPoint t (D R A (a * b)) v = t a * evalAtPoint t (D R A b) v +
t b * evalAtPoint t (D R A a) v`. -/
theorem evalAtPoint_leibniz (t : A →ₐ[R] R) (a b : A) (v : pointDerivationSubmodule t) :
    evalAtPoint t (D R A (a * b)) v =
      t a * evalAtPoint t (D R A b) v + t b * evalAtPoint t (D R A a) v := by
  simp [Derivation.leibniz]

/-- `KaehlerDifferential.evalAtPoint t` vanishes identically on
`(RingHom.ker t.toRingHom) • ⊤`. -/
theorem evalAtPoint_eq_zero_of_mem_ker_smul_top (t : A →ₐ[R] R) {ω : Ω[A⁄R]}
    (hω : ω ∈ (RingHom.ker t.toRingHom) • (⊤ : Submodule A Ω[A⁄R]))
    (v : pointDerivationSubmodule t) :
    evalAtPoint t ω v = 0 := by
  refine Submodule.smul_induction_on hω (fun f hf θ _ ↦ ?_) (fun ω₁ ω₂ h₁ h₂ ↦ ?_)
  · rw [evalAtPoint_smul, show t f = 0 from RingHom.mem_ker.mp hf, zero_mul]
  · rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]

/-- Compatibility of `evalAtPoint t` with global derivations pushed forward along `t`. -/
theorem evalAtPoint_compPointDerivation (t : A →ₐ[R] R) (ω : Ω[A⁄R]) (d : Derivation R A A) :
    evalAtPoint t ω (compPointDerivation t d) = t (d.liftKaehlerDifferential ω) := by
  obtain ⟨f, rfl⟩ := linearCombination_surjective R A ω
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | single b a => simp [map_mul]

/-- The `R`-subspace of point derivations at `t : A →ₐ[R] R` annihilated by a Pfaffian
submodule `Ω : Submodule A Ω[A⁄R]`. -/
noncomputable def annihilatorPointDerivations (t : A →ₐ[R] R) (Ω : Submodule A Ω[A⁄R]) :
    Submodule R (pointDerivationSubmodule t) where
  carrier := {v : pointDerivationSubmodule t | ∀ ω ∈ Ω, evalAtPoint t ω v = 0}
  zero_mem' ω _ := map_zero _
  add_mem' {v₁ v₂} h₁ h₂ ω hω := by
    rw [map_add, h₁ ω hω, h₂ ω hω, add_zero]
  smul_mem' r {v} hv ω hω := by
    rw [map_smul, hv ω hω, smul_zero]

/-- Definitional unfolding of `KaehlerDifferential.annihilatorPointDerivations`. -/
theorem annihilatorPointDerivations_def (t : A →ₐ[R] R) (Ω : Submodule A Ω[A⁄R]) :
    (annihilatorPointDerivations t Ω : Set (pointDerivationSubmodule t)) =
      {v : pointDerivationSubmodule t | ∀ ω ∈ Ω, evalAtPoint t ω v = 0} := by
  rfl

/-- Membership characterization for `KaehlerDifferential.annihilatorPointDerivations`. -/
@[simp, grind =]
theorem mem_annihilatorPointDerivations_iff {t : A →ₐ[R] R} {Ω : Submodule A Ω[A⁄R]}
    {v : pointDerivationSubmodule t} :
    v ∈ annihilatorPointDerivations t Ω ↔ ∀ ω ∈ Ω, evalAtPoint t ω v = 0 := by
  rfl

/-- Membership in `annihilatorPointDerivations t (Submodule.span A S)` reduces to the
generators `S`. -/
theorem mem_annihilatorPointDerivations_span_iff {t : A →ₐ[R] R} {S : Set Ω[A⁄R]}
    {v : pointDerivationSubmodule t} :
    v ∈ annihilatorPointDerivations t (Submodule.span A S) ↔
      ∀ ω ∈ S, evalAtPoint t ω v = 0 := by
  refine ⟨fun hv ω hω ↦ hv ω (Submodule.subset_span hω), fun h ω hω ↦ ?_⟩
  refine Submodule.span_induction (fun η hη ↦ h η hη) (by simp)
    (fun η₁ η₂ _ _ h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero])
    (fun a η _ hη ↦ by rw [evalAtPoint_smul, hη, mul_zero]) hω

/-- `annihilatorPointDerivations t` is antitone in the Pfaffian submodule. -/
theorem annihilatorPointDerivations_anti (t : A →ₐ[R] R) {Ω₁ Ω₂ : Submodule A Ω[A⁄R]}
    (h : Ω₁ ≤ Ω₂) :
    annihilatorPointDerivations t Ω₂ ≤ annihilatorPointDerivations t Ω₁ :=
  fun _ hv ω hω ↦ hv ω (h hω)

/-- `annihilatorPointDerivations t ⊥ = ⊤`. -/
@[simp]
theorem annihilatorPointDerivations_bot (t : A →ₐ[R] R) :
    annihilatorPointDerivations t (⊥ : Submodule A Ω[A⁄R]) = ⊤ := by
  ext v
  simp

/-- `annihilatorPointDerivations t ⊤ = ⊥`. -/
@[simp]
theorem annihilatorPointDerivations_top (t : A →ₐ[R] R) :
    annihilatorPointDerivations t (⊤ : Submodule A Ω[A⁄R]) = ⊥ := by
  ext v
  simp only [mem_annihilatorPointDerivations_iff, Submodule.mem_top, forall_const,
    Submodule.mem_bot]
  refine ⟨fun hv ↦ Subtype.ext (LinearMap.ext fun b ↦ ?_), fun hv ω ↦ ?_⟩
  · simpa only [evalAtPoint_D, Submodule.coe_zero, LinearMap.zero_apply] using hv (D R A b)
  · subst hv
    simp

/-- `annihilatorPointDerivations t` turns binary suprema into binary infima. -/
theorem annihilatorPointDerivations_sup (t : A →ₐ[R] R) (Ω₁ Ω₂ : Submodule A Ω[A⁄R]) :
    annihilatorPointDerivations t (Ω₁ ⊔ Ω₂) =
      annihilatorPointDerivations t Ω₁ ⊓ annihilatorPointDerivations t Ω₂ := by
  ext v
  simp only [mem_annihilatorPointDerivations_iff, Submodule.mem_inf]
  refine ⟨fun h ↦ ⟨fun ω hω ↦ h ω (Submodule.mem_sup_left hω),
    fun ω hω ↦ h ω (Submodule.mem_sup_right hω)⟩, fun ⟨h₁, h₂⟩ ω hω ↦ ?_⟩
  rcases Submodule.mem_sup.mp hω with ⟨ω₁, hω₁, ω₂, hω₂, rfl⟩
  rw [map_add, LinearMap.add_apply, h₁ ω₁ hω₁, h₂ ω₂ hω₂, add_zero]

/-- Any global derivation in `annihilatorDerivations Ω` pushes forward under `t` into
`annihilatorPointDerivations t Ω`. -/
theorem compPointDerivation_mem_annihilatorPointDerivations (t : A →ₐ[R] R)
    {Ω : Submodule A Ω[A⁄R]} {d : Derivation R A A} (hd : d ∈ annihilatorDerivations Ω) :
    compPointDerivation t d ∈ annihilatorPointDerivations t Ω := by
  intro ω hω
  rw [evalAtPoint_compPointDerivation, mem_annihilatorDerivations_iff.mp hd ω hω, map_zero]

end PointTangent

/-! ### 4. Polynomial witnesses -/

section Witnesses

/-- Non-saturation witness on `MvPolynomial (Fin 2) k` over any integral domain `k`: the
rank-one Pfaffian module `Ω = Span(X₀ • dX₁)` is strictly smaller than its Pfaffian saturation,
because `dX₁ ∈ pfaffianSaturation Ω \ Ω`. -/
theorem not_pfaffianSaturation_eq_self_X_smul_D_Y (k : Type*) [CommRing k] [IsDomain k] :
    let A := MvPolynomial (Fin 2) k
    let Ω : Submodule A Ω[A⁄k] :=
      Submodule.span A {(MvPolynomial.X (0 : Fin 2) : A) • D k A (MvPolynomial.X 1)}
    D k A (MvPolynomial.X 1) ∈ pfaffianSaturation Ω ∧
      D k A (MvPolynomial.X 1) ∉ Ω ∧
      pfaffianSaturation Ω ≠ Ω := by
  dsimp only
  let Ω : Submodule (MvPolynomial (Fin 2) k) Ω[MvPolynomial (Fin 2) k⁄k] :=
    Submodule.span (MvPolynomial (Fin 2) k)
      {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) •
        D k (MvPolynomial (Fin 2) k) (MvPolynomial.X 1)}
  have hmem : D k (MvPolynomial (Fin 2) k) (MvPolynomial.X 1) ∈ pfaffianSaturation Ω := by
    rw [mem_pfaffianSaturation_iff]
    intro v hv
    have hx : v.liftKaehlerDifferential
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) •
          D k (MvPolynomial (Fin 2) k) (MvPolynomial.X 1)) = 0 :=
      hv _ (Submodule.subset_span (Set.mem_singleton _))
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, mul_eq_zero] at hx
    rcases hx with hx0 | hv1
    · exact absurd hx0 (MvPolynomial.X_ne_zero 0)
    · simpa only [Derivation.liftKaehlerDifferential_comp_D] using hv1
  have hnot : D k (MvPolynomial (Fin 2) k) (MvPolynomial.X 1) ∉ Ω := by
    intro h
    rw [Submodule.mem_span_singleton] at h
    obtain ⟨f, hf⟩ := h
    have hcoeff := congrArg
      (fun ω : Ω[MvPolynomial (Fin 2) k⁄k] ↦ MvPolynomial.eval (0 : Fin 2 → k)
        ((MvPolynomial.pderiv (R := k) (1 : Fin 2)).liftKaehlerDifferential ω)) hf
    simp only [map_smul, Derivation.liftKaehlerDifferential_comp_D, MvPolynomial.pderiv_X_self,
      smul_eq_mul, mul_one, map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero,
      map_one] at hcoeff
    exact zero_ne_one hcoeff
  refine ⟨hmem, hnot, fun heq ↦ ?_⟩
  have heq' : pfaffianSaturation Ω = Ω := heq
  exact hnot (heq' ▸ hmem)

/-- Positive non-vacuity witness on `MvPolynomial (Fin 2) k`: the exact `1`-form
`ω = X₀ dX₁ + X₁ dX₀ = d(X₀ X₁)` generates an integrable Pfaffian submodule whose annihilator
foliation is a proper nontrivial algebraic foliation (`F ≠ ⊥`, `F ≠ ⊤`). -/
theorem isAlgebraicFoliation_annihilatorDerivations_hyperbola
    (k : Type*) [CommRing k] [Nontrivial k] :
    let A := MvPolynomial (Fin 2) k
    let ω : Ω[A⁄k] :=
      (MvPolynomial.X (0 : Fin 2) : A) • D k A (MvPolynomial.X 1) +
        (MvPolynomial.X (1 : Fin 2) : A) • D k A (MvPolynomial.X 0)
    let Ω : Submodule A Ω[A⁄k] := Submodule.span A {ω}
    IsIntegrablePfaffian Ω ∧
      Derivation.IsAlgebraicFoliation (annihilatorDerivations Ω) ∧
      annihilatorDerivations Ω ≠ ⊥ ∧
      annihilatorDerivations Ω ≠ ⊤ := by
  dsimp only
  let ω : Ω[MvPolynomial (Fin 2) k⁄k] :=
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) •
        D k (MvPolynomial (Fin 2) k) (MvPolynomial.X 1) +
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) •
        D k (MvPolynomial (Fin 2) k) (MvPolynomial.X 0)
  let Ω : Submodule (MvPolynomial (Fin 2) k) Ω[MvPolynomial (Fin 2) k⁄k] :=
    Submodule.span (MvPolynomial (Fin 2) k) {ω}
  have hω_eq : ω = D k (MvPolynomial (Fin 2) k) (MvPolynomial.X 0 * MvPolynomial.X 1) := by
    simp [ω, Derivation.leibniz]
  have hint : IsIntegrablePfaffian Ω := by
    rw [show Ω = Submodule.span (MvPolynomial (Fin 2) k)
        (D k (MvPolynomial (Fin 2) k) '' {MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1}) by
      simp [Ω, hω_eq, Set.image_singleton]]
    exact isIntegrablePfaffian_span_D _
  refine ⟨hint, isAlgebraicFoliation_annihilatorDerivations hint, ?_, ?_⟩
  · intro hbot
    let d : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) • MvPolynomial.pderiv 0 -
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) • MvPolynomial.pderiv 1
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hd_mem : d ∈ annihilatorDerivations Ω := by
      rw [mem_annihilatorDerivations_span_iff]
      rintro _ rfl
      have hlin : d.liftKaehlerDifferential =
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) •
              (MvPolynomial.pderiv (R := k) (0 : Fin 2)).liftKaehlerDifferential -
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) •
              (MvPolynomial.pderiv (R := k) (1 : Fin 2)).liftKaehlerDifferential := by
        refine ((linearMapEquivDerivation k (MvPolynomial (Fin 2) k)).symm.map_sub _ _).trans ?_
        congr 1 <;>
          exact (linearMapEquivDerivation k (MvPolynomial (Fin 2) k)).symm.map_smul _ _
      rw [hlin, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul]
      simp only [ω, map_add, map_smul, Derivation.liftKaehlerDifferential_comp_D,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne h10,
        MvPolynomial.pderiv_X_of_ne h01, smul_eq_mul, mul_zero, zero_add, add_zero, mul_one]
      ring
    rw [hbot, Submodule.mem_bot] at hd_mem
    have hx0 := congrArg (fun u : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) ↦
      MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : k)) (u (MvPolynomial.X 0))) hd_mem
    simp only [d, sub_apply, smul_apply, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne h01, smul_eq_mul, mul_one, mul_zero, sub_zero,
      MvPolynomial.eval_X, zero_apply, map_zero] at hx0
    exact one_ne_zero hx0
  · intro htop
    have hp0 : (MvPolynomial.pderiv (R := k) (0 : Fin 2)) ∈ annihilatorDerivations Ω := by
      rw [htop]
      exact Submodule.mem_top
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hval := mem_annihilatorDerivations_span_iff.mp hp0 ω (Set.mem_singleton ω)
    simp only [ω, map_add, map_smul, Derivation.liftKaehlerDifferential_comp_D,
      MvPolynomial.pderiv_X_of_ne h10, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_zero,
      mul_one, zero_add] at hval
    have hx1 := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : k))) hval
    simp only [MvPolynomial.eval_X, map_zero] at hx1
    exact one_ne_zero hx1

/-- Non-integrability witness on `MvPolynomial (Fin 3) ℚ`: the Pfaffian submodule generated
by the contact `1`-form `dX₂ - X₀ dX₁` is not integrable. -/
theorem not_isIntegrablePfaffian_span_contactForm :
    let A := MvPolynomial (Fin 3) ℚ
    let α : Ω[A⁄ℚ] :=
      D ℚ A (MvPolynomial.X 2) -
        (MvPolynomial.X 0 : A) • D ℚ A (MvPolynomial.X 1)
    ¬ IsIntegrablePfaffian (Submodule.span A {α}) := by
  dsimp only
  intro hint
  have hinv := isInvolutive_annihilatorDerivations hint
  rw [annihilatorDerivations_span_singleton] at hinv
  exact not_isInvolutive_kerForm_contactForm hinv

end Witnesses

end KaehlerDifferential
