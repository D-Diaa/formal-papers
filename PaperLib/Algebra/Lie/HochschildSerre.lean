module

public import PaperLib.Algebra.Lie.CentralExtension.Extension
public import PaperLib.Algebra.Lie.TwoLocalDerivation
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Cohomology.LowDegree
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Algebra.Lie.Quotient

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Functoriality of `H¹` and the Five-Term Hochschild--Serre Exact Sequence

This module develops functoriality of discrete first Lie algebra cohomology
`TauCeti.LieModule.Cohomology.firstCohomology` and establishes the low-degree Hochschild--Serre
(inflation-restriction-transgression) exact sequence for a Lie ideal `I : LieIdeal R L` and an
`L`-module `M`:

1. **Functoriality and transport of `H¹`** (`firstCohomologyPullback`, `firstCohomologyPushforward`,
   `firstCohomologyCongr`).
2. **`I`-invariants and `(L ⧸ I)`-actions** (`LieIdeal.invariants`,
   `LieIdeal.quotientActionOnFirstCohomology`, `LieIdeal.firstCohomologyInvariants`,
   `LieIdeal.mem_firstCohomologyInvariants_of_isCompl`).
3. **Inflation-restriction exactness over commutative rings** (`LieIdeal.inflation`,
   `LieIdeal.restriction`, `LieIdeal.inflation_injective`,
   `LieIdeal.range_inflation_eq_ker_restriction`, `LieIdeal.complInflation`,
   `LieIdeal.finrank_firstCohomology_eq_add`, `LieIdeal.finrank_firstCohomology_eq_add_range`,
   `LieIdeal.finrank_firstCohomology_eq_add_range_of_isCompl`,
   `LieIdeal.finrank_firstCohomology_eq_add_of_isCompl`).
4. **Five-term sequence through `H²` over fields** (`LieIdeal.transgression`,
   `LieIdeal.inflationTwo`, `LieIdeal.range_restriction_eq_ker_transgression`,
   `LieIdeal.range_transgression_eq_ker_inflationTwo`).
5. **Non-abelian witnesses** on `TauCeti.LieAlgebra.AffineLine` and `TauCeti.heisenberg`.

## Main declarations

* `LieModule.Cohomology.oneCocyclePullback`,
  `LieModule.Cohomology.firstCohomologyPullback`,
  `LieModule.Cohomology.oneCocyclePushforward`,
  `LieModule.Cohomology.firstCohomologyPushforward`,
  `LieModule.Cohomology.oneCocycleCongr`,
  `LieModule.Cohomology.firstCohomologyCongr`.
* `LieIdeal.invariants`, `LieIdeal.instLieRingModuleQuotientInvariants`,
  `LieIdeal.instLieModuleQuotientInvariants`, `LieIdeal.oneCocycleAction`,
  `LieIdeal.firstCohomologyLAction`, `LieIdeal.quotientActionOnFirstCohomology`,
  `LieIdeal.firstCohomologyInvariants`, `LieIdeal.mem_firstCohomologyInvariants_of_isCompl`.
* `LieIdeal.inflationCocycle`, `LieIdeal.inflation`, `LieIdeal.restrictionCocycle`,
  `LieIdeal.restriction`, `LieIdeal.inflation_injective`, `LieIdeal.restriction_comp_inflation`,
  `LieIdeal.range_inflation_eq_ker_restriction`, `LieIdeal.exact_inflation_restriction`,
  `LieIdeal.complInflation`, `LieIdeal.complInflation_injective`,
  `LieIdeal.range_complInflation_eq_ker_restriction`, `LieIdeal.finrank_firstCohomology_eq_add`,
  `LieIdeal.finrank_firstCohomology_eq_add_range`,
  `LieIdeal.finrank_firstCohomology_eq_add_range_of_isCompl`,
  `LieIdeal.finrank_firstCohomology_eq_add_of_isCompl`.
* `LieIdeal.inflationTwoCocycle`, `LieIdeal.inflationTwo`,
  `LieIdeal.exists_extension_d₁₂_eq_zero_of_mem_firstCohomologyInvariants`,
  `LieIdeal.transgression`, `LieIdeal.transgression_mk_eq_of_extension`,
  `LieIdeal.transgression_comp_restriction`, `LieIdeal.range_restriction_eq_ker_transgression`,
  `LieIdeal.exact_restriction_transgression`, `LieIdeal.inflationTwo_comp_transgression`,
  `LieIdeal.range_transgression_eq_ker_inflationTwo`, `LieIdeal.exact_transgression_inflationTwo`.
* `LieIdeal.dilationSubalgebra`, `LieIdeal.isCompl_translationIdeal_dilationSubalgebra`,
  `LieIdeal.invariants_translationIdeal_affineLine`,
  `LieIdeal.exists_ne_zero_inflation_affineLine`,
  `LieIdeal.exists_ne_zero_restriction_affineLine`,
  `LieIdeal.exists_ne_zero_transgression_heisenberg`.
-/

public section

/-! ### 1. Functoriality and isomorphism transport for `firstCohomology` -/

namespace LieModule.Cohomology

open TauCeti.LieModule.Cohomology

section Pullback

variable {R L L' M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L'] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

/-- Pull a `1`-cocycle on `L` back along a Lie algebra homomorphism `f : L' →ₗ⁅R⁆ L`. -/
def oneCocyclePullback (f : L' →ₗ⁅R⁆ L) :
    let _ : LieRingModule L' M := LieRingModule.compLieHom M f
    let _ : LieModule R L' M := LieModule.compLieHom M f
    oneCocycle R L M →ₗ[R] oneCocycle R L' M :=
  let _ : LieRingModule L' M := LieRingModule.compLieHom M f
  let _ : LieModule R L' M := LieModule.compLieHom M f
  { toFun := fun φ ↦
      ⟨φ.1.comp f.toLinearMap, (mem_oneCocycle_iff R L' M).mpr fun x y ↦ by
        simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieHom.map_lie]
        exact oneCocycle_apply_lie R L M φ (f x) (f y)⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem oneCocyclePullback_apply (f : L' →ₗ⁅R⁆ L) (φ : oneCocycle R L M) (x : L') :
    let _ : LieRingModule L' M := LieRingModule.compLieHom M f
    let _ : LieModule R L' M := LieModule.compLieHom M f
    (oneCocyclePullback f φ).1 x = φ.1 (f x) := by rfl

@[simp]
theorem oneCocyclePullback_d₀₁Cocycle (f : L' →ₗ⁅R⁆ L) (m : M) :
    let _ : LieRingModule L' M := LieRingModule.compLieHom M f
    let _ : LieModule R L' M := LieModule.compLieHom M f
    oneCocyclePullback f (d₀₁Cocycle R L M m) = d₀₁Cocycle R L' M m := by
  let _ : LieRingModule L' M := LieRingModule.compLieHom M f
  let _ : LieModule R L' M := LieModule.compLieHom M f
  apply Subtype.ext; ext x
  rw [oneCocyclePullback_apply, d₀₁Cocycle_coe, d₀₁Cocycle_coe, d₀₁_apply, d₀₁_apply]
  rfl

/-- Contravariant pullback on first cohomology induced by a Lie algebra homomorphism
`f : L' →ₗ⁅R⁆ L`. -/
def firstCohomologyPullback (f : L' →ₗ⁅R⁆ L) :
    let _ : LieRingModule L' M := LieRingModule.compLieHom M f
    let _ : LieModule R L' M := LieModule.compLieHom M f
    firstCohomology R L M →ₗ[R] firstCohomology R L' M :=
  let _ : LieRingModule L' M := LieRingModule.compLieHom M f
  let _ : LieModule R L' M := LieModule.compLieHom M f
  firstCohomologyLift R L M
    ((firstCohomologyMk R L' M).comp (oneCocyclePullback f)) fun m ↦ by
      rw [LinearMap.comp_apply, oneCocyclePullback_d₀₁Cocycle, firstCohomologyMk_d₀₁Cocycle]

@[simp]
theorem firstCohomologyPullback_mk (f : L' →ₗ⁅R⁆ L) (φ : oneCocycle R L M) :
    let _ : LieRingModule L' M := LieRingModule.compLieHom M f
    let _ : LieModule R L' M := LieModule.compLieHom M f
    firstCohomologyPullback f (firstCohomologyMk R L M φ) =
      firstCohomologyMk R L' M (oneCocyclePullback f φ) := by
  let _ : LieRingModule L' M := LieRingModule.compLieHom M f
  let _ : LieModule R L' M := LieModule.compLieHom M f
  exact firstCohomologyLift_mk R L M _ _ φ

end Pullback

section Pushforward

variable {R L M N P : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]

/-- Push a `1`-cocycle on `L` forward along an `L`-module homomorphism `g : M →ₗ⁅R,L⁆ N`. -/
def oneCocyclePushforward (g : M →ₗ⁅R,L⁆ N) :
    oneCocycle R L M →ₗ[R] oneCocycle R L N where
  toFun φ :=
    ⟨g.toLinearMap.comp φ.1, (mem_oneCocycle_iff R L N).mpr fun x y ↦ by
      simp only [LinearMap.comp_apply, LieModuleHom.coe_toLinearMap,
        oneCocycle_apply_lie R L M φ x y, map_sub, LieModuleHom.map_lie]⟩
  map_add' _ _ := by apply Subtype.ext; ext x; exact map_add g _ _
  map_smul' r _ := by apply Subtype.ext; ext x; exact map_smul g r _

@[simp, grind =]
theorem oneCocyclePushforward_apply (g : M →ₗ⁅R,L⁆ N) (φ : oneCocycle R L M) (x : L) :
    (oneCocyclePushforward g φ).1 x = g (φ.1 x) := by rfl

@[simp]
theorem oneCocyclePushforward_d₀₁Cocycle (g : M →ₗ⁅R,L⁆ N) (m : M) :
    oneCocyclePushforward g (d₀₁Cocycle R L M m) = d₀₁Cocycle R L N (g m) := by
  apply Subtype.ext; ext x; simp [LieModuleHom.map_lie]

/-- Covariant pushforward on first cohomology induced by an `L`-module homomorphism
`g : M →ₗ⁅R,L⁆ N`. -/
def firstCohomologyPushforward (g : M →ₗ⁅R,L⁆ N) :
    firstCohomology R L M →ₗ[R] firstCohomology R L N :=
  firstCohomologyLift R L M
    ((firstCohomologyMk R L N).comp (oneCocyclePushforward g)) fun m ↦ by
      rw [LinearMap.comp_apply, oneCocyclePushforward_d₀₁Cocycle, firstCohomologyMk_d₀₁Cocycle]

@[simp]
theorem firstCohomologyPushforward_mk (g : M →ₗ⁅R,L⁆ N) (φ : oneCocycle R L M) :
    firstCohomologyPushforward g (firstCohomologyMk R L M φ) =
      firstCohomologyMk R L N (oneCocyclePushforward g φ) :=
  firstCohomologyLift_mk R L M _ _ φ

/-- Functoriality on identity morphisms for `firstCohomologyPushforward`. -/
@[simp]
theorem firstCohomologyPushforward_id :
    firstCohomologyPushforward (LieModuleHom.id : M →ₗ⁅R,L⁆ M) = LinearMap.id :=
  LinearMap.ext fun c ↦ by
    obtain ⟨φ, rfl⟩ := firstCohomologyMk_surjective R L M c
    simp only [firstCohomologyPushforward_mk, LinearMap.id_apply]; congr 1

/-- Functoriality on composition of `L`-module morphisms for `firstCohomologyPushforward`. -/
theorem firstCohomologyPushforward_comp (h : N →ₗ⁅R,L⁆ P) (g : M →ₗ⁅R,L⁆ N) :
    firstCohomologyPushforward (h.comp g) =
      (firstCohomologyPushforward h).comp (firstCohomologyPushforward g) :=
  LinearMap.ext fun c ↦ by
    obtain ⟨φ, rfl⟩ := firstCohomologyMk_surjective R L M c
    simp only [firstCohomologyPushforward_mk, LinearMap.comp_apply]; congr 1

/-- Any `L`-module homomorphism `g : M →ₗ⁅R,L⁆ N` possessing a left inverse `L`-module
homomorphism induces an injective pushforward on `H¹(L, -)`. -/
theorem firstCohomologyPushforward_injective_of_leftInverse {g : M →ₗ⁅R,L⁆ N}
    {r : N →ₗ⁅R,L⁆ M} (hrg : r.comp g = LieModuleHom.id) :
    Function.Injective (firstCohomologyPushforward g) := fun c₁ c₂ h ↦ by
  have hr : (firstCohomologyPushforward r).comp (firstCohomologyPushforward g) = LinearMap.id := by
    rw [← firstCohomologyPushforward_comp, hrg, firstCohomologyPushforward_id]
  have h1 := DFunLike.congr_fun hr c₁; have h2 := DFunLike.congr_fun hr c₂
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
  rw [← h1, ← h2, h]

end Pushforward

section Congr

variable {R L L' M N : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L' N] [LieModule R L' N]

/-- Transport of `1`-cocycles along compatible isomorphisms of Lie algebras `eL : L ≃ₗ⁅R⁆ L'`
and underlying `R`-modules `eM : M ≃ₗ[R] N`. -/
def oneCocycleCongr (eL : L ≃ₗ⁅R⁆ L') (eM : M ≃ₗ[R] N)
    (hcompat : ∀ (x : L) (m : M), eM ⁅x, m⁆ = ⁅eL x, eM m⁆) :
    oneCocycle R L M →ₗ[R] oneCocycle R L' N where
  toFun φ :=
    ⟨eM.toLinearMap ∘ₗ φ.1 ∘ₗ eL.symm.toLinearEquiv.toLinearMap,
      (mem_oneCocycle_iff R L' N).mpr fun x y ↦ by
        change eM (φ.1 (eL.symm ⁅x, y⁆)) =
          ⁅x, eM (φ.1 (eL.symm y))⁆ - ⁅y, eM (φ.1 (eL.symm x))⁆
        rw [eL.symm.map_lie, oneCocycle_apply_lie R L M φ (eL.symm x) (eL.symm y), map_sub,
          hcompat, hcompat, eL.apply_symm_apply, eL.apply_symm_apply]⟩
  map_add' _ _ := by apply Subtype.ext; ext x; exact map_add eM _ _
  map_smul' r _ := by apply Subtype.ext; ext x; exact map_smul eM r _

@[simp, grind =]
theorem oneCocycleCongr_apply (eL : L ≃ₗ⁅R⁆ L') (eM : M ≃ₗ[R] N)
    (hcompat : ∀ (x : L) (m : M), eM ⁅x, m⁆ = ⁅eL x, eM m⁆)
    (φ : oneCocycle R L M) (y : L') :
    (oneCocycleCongr eL eM hcompat φ).1 y = eM (φ.1 (eL.symm y)) := by rfl

private lemma oneCocycleCongr_d₀₁Cocycle (eL : L ≃ₗ⁅R⁆ L') (eM : M ≃ₗ[R] N)
    (hcompat : ∀ (x : L) (m : M), eM ⁅x, m⁆ = ⁅eL x, eM m⁆) (m : M) :
    oneCocycleCongr eL eM hcompat (d₀₁Cocycle R L M m) = d₀₁Cocycle R L' N (eM m) := by
  apply Subtype.ext; ext y
  simp only [oneCocycleCongr_apply, d₀₁Cocycle_coe, d₀₁_apply, hcompat, eL.apply_symm_apply]

omit [LieModule R L M] [LieModule R L' N] in
private lemma hcompatSymm (eL : L ≃ₗ⁅R⁆ L') (eM : M ≃ₗ[R] N)
    (hcompat : ∀ (x : L) (m : M), eM ⁅x, m⁆ = ⁅eL x, eM m⁆) (y : L') (n : N) :
    eM.symm ⁅y, n⁆ = ⁅eL.symm y, eM.symm n⁆ := by
  apply eM.injective
  rw [eM.apply_symm_apply, hcompat, eL.apply_symm_apply, eM.apply_symm_apply]

/-- Transport of first Lie algebra cohomology along compatible isomorphisms of Lie algebras
`eL : L ≃ₗ⁅R⁆ L'` and underlying modules `eM : M ≃ₗ[R] N`. -/
def firstCohomologyCongr (eL : L ≃ₗ⁅R⁆ L') (eM : M ≃ₗ[R] N)
    (hcompat : ∀ (x : L) (m : M), eM ⁅x, m⁆ = ⁅eL x, eM m⁆) :
    firstCohomology R L M ≃ₗ[R] firstCohomology R L' N :=
  let fwd : firstCohomology R L M →ₗ[R] firstCohomology R L' N :=
    firstCohomologyLift R L M
      ((firstCohomologyMk R L' N).comp (oneCocycleCongr eL eM hcompat)) fun m ↦ by
        rw [LinearMap.comp_apply, oneCocycleCongr_d₀₁Cocycle, firstCohomologyMk_d₀₁Cocycle]
  let bwd : firstCohomology R L' N →ₗ[R] firstCohomology R L M :=
    firstCohomologyLift R L' N
      ((firstCohomologyMk R L M).comp (oneCocycleCongr eL.symm eM.symm
        (hcompatSymm eL eM hcompat))) fun n ↦ by
        rw [LinearMap.comp_apply, oneCocycleCongr_d₀₁Cocycle, firstCohomologyMk_d₀₁Cocycle]
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun c ↦ by
      obtain ⟨φ, rfl⟩ := firstCohomologyMk_surjective R L' N c
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, firstCohomologyLift_mk]
      congr 1; apply Subtype.ext; ext y
      simp only [oneCocycleCongr_apply, LieEquiv.symm_symm, eL.apply_symm_apply,
        eM.apply_symm_apply])
    (LinearMap.ext fun c ↦ by
      obtain ⟨φ, rfl⟩ := firstCohomologyMk_surjective R L M c
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, firstCohomologyLift_mk]
      congr 1; apply Subtype.ext; ext x
      simp only [oneCocycleCongr_apply, LieEquiv.symm_symm, eL.symm_apply_apply,
        eM.symm_apply_apply])

@[simp]
theorem firstCohomologyCongr_mk (eL : L ≃ₗ⁅R⁆ L') (eM : M ≃ₗ[R] N)
    (hcompat : ∀ (x : L) (m : M), eM ⁅x, m⁆ = ⁅eL x, eM m⁆) (φ : oneCocycle R L M) :
    firstCohomologyCongr eL eM hcompat (firstCohomologyMk R L M φ) =
      firstCohomologyMk R L' N (oneCocycleCongr eL eM hcompat φ) :=
  firstCohomologyLift_mk R L M _ _ φ

end Congr

end LieModule.Cohomology

/-! ### 2. `I`-invariants and `(L ⧸ I)`-action on `H¹(I, M)` -/

namespace LieIdeal

open TauCeti.LieModule.Cohomology LieModule.Cohomology

section Invariants

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  (I : LieIdeal R L) (M : Type*) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

/-- The `I`-invariant submodule `M^I = { m ∈ M | ∀ x ∈ I, ⁅x, m⁆ = 0 }`, regarded as an
`L`-submodule of `M`. -/
def invariants : LieSubmodule R L M where
  toSubmodule :=
    { carrier := { m : M | ∀ x ∈ I, ⁅x, m⁆ = 0 }
      zero_mem' := fun x _ ↦ lie_zero x
      add_mem' := fun hm hn x hx ↦ by rw [lie_add, hm x hx, hn x hx, add_zero]
      smul_mem' := fun r m hm x hx ↦ by rw [lie_smul, hm x hx, smul_zero] }
  lie_mem := by
    intro y m hm x hx
    have h := leibniz_lie y x m
    rw [hm x hx, lie_zero, hm ⁅y, x⁆ (I.lie_mem hx), zero_add] at h
    exact h.symm

variable {I M}

theorem mem_invariants_iff {m : M} : m ∈ I.invariants M ↔ ∀ x ∈ I, ⁅x, m⁆ = 0 :=
  Iff.rfl

/-- An ideal `I` acts trivially on `I.invariants M`. -/
theorem lie_invariants_eq_zero (x : L) (hx : x ∈ I) (m : I.invariants M) : ⁅x, m⁆ = 0 :=
  Subtype.ext ((mem_invariants_iff.mp m.2) x hx)

/-- Canonical `LieRingModule (L ⧸ I)` action on `I.invariants M`. -/
instance instLieRingModuleQuotientInvariants :
    LieRingModule (L ⧸ I) ↥(I.invariants M) :=
  LieModule.quotientLieRingModule I fun z hz m ↦ lie_invariants_eq_zero z hz m

/-- Canonical `LieModule R (L ⧸ I)` action on `I.invariants M`. -/
instance instLieModuleQuotientInvariants :
    LieModule R (L ⧸ I) ↥(I.invariants M) :=
  LieModule.quotientLieModule I fun z hz m ↦ lie_invariants_eq_zero z hz m

/-- Evaluating the `(L ⧸ I)`-action on `I.invariants M` at `I.mkQ x` recovers `⁅x, m⁆`. -/
theorem invariants_quotient_bracket_mk (x : L) (m : I.invariants M) :
    ((⁅I.mkQ x, m⁆ : I.invariants M) : M) = ⁅x, (m : M)⁆ :=
  congrArg Subtype.val (LieModule.quotientLieRingModule_bracket_mk I
    (fun z hz (n : I.invariants M) ↦ lie_invariants_eq_zero z hz n) x m)

end Invariants

section IdealCohomologyAction

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  (I : LieIdeal R L)

/-- The canonical action of `x : L` on `1`-cocycles on `I`, sending `f` to
`y ↦ ⁅x, f y⁆ - f ⁅x, y⁆`. -/
def oneCocycleAction (x : L) :
    oneCocycle R I M →ₗ[R] oneCocycle R I M where
  toFun f :=
    ⟨{ toFun := fun y ↦ ⁅x, f.1 y⁆ - f.1 ⁅x, y⁆
       map_add' := fun y z ↦ by rw [map_add, lie_add, lie_add, map_add]; abel
       map_smul' := fun r y ↦ by simp only [RingHom.id_apply, map_smul, lie_smul, smul_sub] },
      (mem_oneCocycle_iff R I M).mpr fun y z ↦ by
        change ⁅x, f.1 ⁅y, z⁆⁆ - f.1 ⁅x, ⁅y, z⁆⁆ =
          ⁅(y : L), ⁅x, f.1 z⁆ - f.1 ⁅x, z⁆⁆ - ⁅(z : L), ⁅x, f.1 y⁆ - f.1 ⁅x, y⁆⁆
        have hbr : (⁅x, ⁅y, z⁆⁆ : I) = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ :=
          Subtype.ext (leibniz_lie x (y : L) (z : L))
        rw [oneCocycle_apply_lie R I M f y z, hbr, map_add,
          oneCocycle_apply_lie R I M f ⁅x, y⁆ z, oneCocycle_apply_lie R I M f y ⁅x, z⁆]
        change ⁅x, ⁅(y : L), f.1 z⁆ - ⁅(z : L), f.1 y⁆⁆ -
            (⁅⁅x, (y : L)⁆, f.1 z⁆ - ⁅(z : L), f.1 ⁅x, y⁆⁆ +
              (⁅(y : L), f.1 ⁅x, z⁆⁆ - ⁅⁅x, (z : L)⁆, f.1 y⁆)) =
          ⁅(y : L), ⁅x, f.1 z⁆ - f.1 ⁅x, z⁆⁆ - ⁅(z : L), ⁅x, f.1 y⁆ - f.1 ⁅x, y⁆⁆
        rw [lie_sub, lie_sub, lie_sub, leibniz_lie x (y : L) (f.1 z),
          leibniz_lie x (z : L) (f.1 y)]
        abel⟩
  map_add' f g := by
    apply Subtype.ext; ext y
    change ⁅x, f.1 y + g.1 y⁆ - (f.1 ⁅x, y⁆ + g.1 ⁅x, y⁆) =
      (⁅x, f.1 y⁆ - f.1 ⁅x, y⁆) + (⁅x, g.1 y⁆ - g.1 ⁅x, y⁆)
    rw [lie_add]; abel
  map_smul' r f := by
    apply Subtype.ext; ext y
    change ⁅x, r • f.1 y⁆ - r • f.1 ⁅x, y⁆ = r • (⁅x, f.1 y⁆ - f.1 ⁅x, y⁆)
    rw [lie_smul, smul_sub]

@[simp, grind =]
theorem oneCocycleAction_apply (x : L) (f : oneCocycle R I M) (y : I) :
    (oneCocycleAction I x f).1 y = ⁅x, f.1 y⁆ - f.1 ⁅x, y⁆ := by rfl

private lemma oneCocycleAction_d₀₁ (x : L) (m : M) :
    oneCocycleAction I x (d₀₁Cocycle R I M m) = d₀₁Cocycle R I M ⁅x, m⁆ := by
  apply Subtype.ext; ext y
  simp only [oneCocycleAction_apply, d₀₁Cocycle_coe, d₀₁_apply]
  change ⁅x, ⁅(y : L), m⁆⁆ - ⁅⁅x, (y : L)⁆, m⁆ = ⁅(y : L), ⁅x, m⁆⁆
  rw [leibniz_lie x (y : L) m, add_sub_cancel_left]

private lemma oneCocycleAction_mem_coboundary_of_mem {x : L} (hx : x ∈ I)
    (f : oneCocycle R I M) :
    oneCocycleAction I x f = d₀₁Cocycle R I M (f.1 ⟨x, hx⟩) := by
  apply Subtype.ext; ext y
  simp only [oneCocycleAction_apply, d₀₁Cocycle_coe, d₀₁_apply]
  have hbr : (⁅x, y⁆ : I) = ⁅(⟨x, hx⟩ : I), y⁆ := Subtype.ext rfl
  rw [hbr, oneCocycle_apply_lie R I M f ⟨x, hx⟩ y]
  change ⁅x, f.1 y⁆ - (⁅x, f.1 y⁆ - ⁅(y : L), f.1 ⟨x, hx⟩⁆) = ⁅(y : L), f.1 ⟨x, hx⟩⁆
  abel

private lemma oneCocycleAction_add_left (x₁ x₂ : L) (f : oneCocycle R I M) :
    oneCocycleAction I (x₁ + x₂) f = oneCocycleAction I x₁ f + oneCocycleAction I x₂ f := by
  apply Subtype.ext; ext y
  change ⁅x₁ + x₂, f.1 y⁆ - f.1 ⁅x₁ + x₂, y⁆ =
    (⁅x₁, f.1 y⁆ - f.1 ⁅x₁, y⁆) + (⁅x₂, f.1 y⁆ - f.1 ⁅x₂, y⁆)
  rw [add_lie, add_lie, map_add]; abel

private lemma oneCocycleAction_smul_left (r : R) (x : L) (f : oneCocycle R I M) :
    oneCocycleAction I (r • x) f = r • oneCocycleAction I x f := by
  apply Subtype.ext; ext y
  change ⁅r • x, f.1 y⁆ - f.1 ⁅r • x, y⁆ = r • (⁅x, f.1 y⁆ - f.1 ⁅x, y⁆)
  rw [smul_lie, smul_lie, map_smul, smul_sub]

private lemma oneCocycleAction_lie_left (x₁ x₂ : L) (f : oneCocycle R I M) :
    oneCocycleAction I ⁅x₁, x₂⁆ f =
      oneCocycleAction I x₁ (oneCocycleAction I x₂ f) -
        oneCocycleAction I x₂ (oneCocycleAction I x₁ f) := by
  apply Subtype.ext; ext y
  change ⁅⁅x₁, x₂⁆, f.1 y⁆ - f.1 ⁅⁅x₁, x₂⁆, y⁆ =
    (⁅x₁, ⁅x₂, f.1 y⁆ - f.1 ⁅x₂, y⁆⁆ - (⁅x₂, f.1 ⁅x₁, y⁆⁆ - f.1 ⁅x₂, ⁅x₁, y⁆⁆)) -
      (⁅x₂, ⁅x₁, f.1 y⁆ - f.1 ⁅x₁, y⁆⁆ - (⁅x₁, f.1 ⁅x₂, y⁆⁆ - f.1 ⁅x₁, ⁅x₂, y⁆⁆))
  rw [lie_lie, lie_lie, map_sub, lie_sub, lie_sub]; abel

/-- The canonical action of `L` on `H¹(I, M)`, descending the `L`-action on `1`-cocycles
`x • f : y ↦ ⁅x, f y⁆ - f ⁅x, y⁆`. -/
def firstCohomologyLAction (x : L) :
    firstCohomology R I M →ₗ[R] firstCohomology R I M :=
  firstCohomologyLift R I M
    ((firstCohomologyMk R I M).comp (oneCocycleAction I x)) fun m ↦ by
      rw [LinearMap.comp_apply, oneCocycleAction_d₀₁, firstCohomologyMk_d₀₁Cocycle]

@[simp]
theorem firstCohomologyLAction_mk (x : L) (f : oneCocycle R I M) :
    firstCohomologyLAction I x (firstCohomologyMk R I M f) =
      firstCohomologyMk R I M (oneCocycleAction I x f) :=
  firstCohomologyLift_mk R I M _ _ f

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- Representation homomorphism `L ⧸ I →ₗ⁅R⁆ Module.End R (firstCohomology R I M)` induced by the
`L`-action on `H¹(I, M)` (which vanishes on `I`). -/
def quotientActionOnFirstCohomology :
    L ⧸ I →ₗ⁅R⁆ Module.End R (firstCohomology R I M) :=
  I.liftQ
    { toFun := firstCohomologyLAction I
      map_add' := fun x₁ x₂ ↦ by
        apply LinearMap.ext; intro c
        obtain ⟨f, rfl⟩ := firstCohomologyMk_surjective R I M c
        simp only [LinearMap.add_apply, firstCohomologyLAction_mk, ← map_add,
          oneCocycleAction_add_left]
      map_smul' := fun r x ↦ by
        apply LinearMap.ext; intro c
        obtain ⟨f, rfl⟩ := firstCohomologyMk_surjective R I M c
        simp only [RingHom.id_apply, LinearMap.smul_apply, firstCohomologyLAction_mk,
          oneCocycleAction_smul_left, map_smul]
      map_lie' := fun {x₁ x₂} ↦ by
        apply LinearMap.ext; intro c
        obtain ⟨f, rfl⟩ := firstCohomologyMk_surjective R I M c
        simp only [firstCohomologyLAction_mk, Ring.lie_def, LinearMap.sub_apply,
          mul_apply_eq_comp, ← map_sub, oneCocycleAction_lie_left] }
    fun z hz ↦ by
      rw [LieHom.mem_ker]
      apply LinearMap.ext; intro c
      obtain ⟨f, rfl⟩ := firstCohomologyMk_surjective R I M c
      change firstCohomologyLAction I z (firstCohomologyMk R I M f) = 0
      rw [firstCohomologyLAction_mk, oneCocycleAction_mem_coboundary_of_mem I hz f,
        firstCohomologyMk_d₀₁Cocycle]

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- Evaluating `quotientActionOnFirstCohomology I` on `I.mkQ x` and `[f]` gives `[x • f]`. -/
theorem quotientActionOnFirstCohomology_mk_mk (x : L) (f : oneCocycle R I M) :
    quotientActionOnFirstCohomology I (I.mkQ x) (firstCohomologyMk R I M f) =
      firstCohomologyMk R I M (oneCocycleAction I x f) := by
  rw [quotientActionOnFirstCohomology, LieIdeal.mkQ_apply, I.liftQ_apply]
  exact firstCohomologyLAction_mk I x f

/-- The `(L ⧸ I)`-invariant submodule `H¹(I, M)^{L ⧸ I} ⊆ H¹(I, M)`. -/
def firstCohomologyInvariants : Submodule R (firstCohomology R I M) where
  carrier := { c | ∀ x : L, quotientActionOnFirstCohomology I (I.mkQ x) c = 0 }
  zero_mem' _ := map_zero _
  add_mem' hc hd x := by rw [map_add, hc x, hd x, add_zero]
  smul_mem' r _ hc x := by rw [map_smul, hc x, smul_zero]

theorem mem_firstCohomologyInvariants_iff {c : firstCohomology R I M} :
    c ∈ firstCohomologyInvariants I ↔
      ∀ x : L, quotientActionOnFirstCohomology I (I.mkQ x) c = 0 :=
  Iff.rfl

/-- Concrete cocycle criterion for a class `[f] ∈ H¹(I, M)` to lie in `H¹(I, M)^{L ⧸ I}`:
for every `x ∈ L`, the `I`-cocycle `y ↦ ⁅x, f y⁆ - f ⁅x, y⁆` is a coboundary on `I`. -/
theorem firstCohomologyMk_mem_firstCohomologyInvariants_iff (f : oneCocycle R I M) :
    firstCohomologyMk R I M f ∈ firstCohomologyInvariants I ↔
      ∀ x : L, ∃ m : M, ∀ y : I, ⁅x, f.1 y⁆ - f.1 ⁅x, y⁆ = ⁅(y : L), m⁆ := by
  simp only [mem_firstCohomologyInvariants_iff, quotientActionOnFirstCohomology_mk_mk,
    firstCohomologyMk_eq_zero_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨m, hm⟩ := h x
    exact ⟨m, fun y ↦ by
      have hy := LinearMap.congr_fun (congrArg Subtype.val hm) y
      simpa [oneCocycleAction_apply] using hy.symm⟩
  · obtain ⟨m, hm⟩ := h x
    refine ⟨m, Subtype.ext (LinearMap.ext fun y ↦ ?_)⟩
    rw [d₀₁Cocycle_coe, d₀₁_apply, oneCocycleAction_apply]
    exact (hm y).symm

/-- When a Lie subalgebra `S` complements the ideal `I` in `L`, invariance of a class
`c ∈ H¹(I, M)` under `L ⧸ I` is checked solely on elements of `S`. -/
theorem mem_firstCohomologyInvariants_of_isCompl {S : LieSubalgebra R L}
    (hcompl : IsCompl I.toSubmodule S.toSubmodule) {c : firstCohomology R I M} :
    c ∈ firstCohomologyInvariants I ↔
      ∀ s : S, quotientActionOnFirstCohomology I (I.mkQ (s : L)) c = 0 := by
  refine ⟨fun hc s ↦ hc (s : L), fun hs x ↦ ?_⟩
  obtain ⟨s, hsx⟩ := (LieIdeal.mkQ_comp_incl_surjective_iff I).2 hcompl.codisjoint (I.mkQ x)
  rw [← hsx]
  exact hs s

end IdealCohomologyAction

/-! ### 3. Three-term inflation-restriction exactness over arbitrary commutative rings -/

section InflationRestriction

open TauCeti.LieModule.Cohomology

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  (I : LieIdeal R L) (M : Type*) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

/-- Lift a `1`-cocycle on `L ⧸ I` with values in `M^I` to a `1`-cocycle on `L` with values in
`M` by precomposing with `I.mkQ` and postcomposing with `(I.invariants M).incl`. -/
def inflationCocycle :
    oneCocycle R (L ⧸ I) ↥(I.invariants M) →ₗ[R] oneCocycle R L M where
  toFun ψ :=
    ⟨(I.invariants M).incl.toLinearMap.comp (ψ.1.comp I.mkQ.toLinearMap),
      (mem_oneCocycle_iff R L M).mpr fun x y ↦ by
        change (ψ.1 (I.mkQ ⁅x, y⁆) : M) = ⁅x, (ψ.1 (I.mkQ y) : M)⁆ - ⁅y, (ψ.1 (I.mkQ x) : M)⁆
        rw [I.mkQ.map_lie, oneCocycle_apply_lie R (L ⧸ I) ↥(I.invariants M) ψ (I.mkQ x) (I.mkQ y),
          Submodule.coe_sub, invariants_quotient_bracket_mk, invariants_quotient_bracket_mk]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem inflationCocycle_apply (ψ : oneCocycle R (L ⧸ I) ↥(I.invariants M)) (x : L) :
    (inflationCocycle I M ψ).1 x = (ψ.1 (I.mkQ x) : M) := by rfl

/-- The inflation homomorphism `H¹(L ⧸ I, M^I) →ₗ[R] H¹(L, M)`. -/
def inflation :
    firstCohomology R (L ⧸ I) ↥(I.invariants M) →ₗ[R] firstCohomology R L M :=
  firstCohomologyLift R (L ⧸ I) ↥(I.invariants M)
    ((firstCohomologyMk R L M).comp (inflationCocycle I M)) fun m ↦ by
      rw [LinearMap.comp_apply, ← firstCohomologyMk_d₀₁Cocycle (R := R) (L := L) (M := M) m.1]
      congr 1; apply Subtype.ext; ext x
      rw [inflationCocycle_apply, d₀₁Cocycle_coe, d₀₁_apply, d₀₁Cocycle_coe, d₀₁_apply,
        invariants_quotient_bracket_mk]

@[simp]
theorem inflation_mk (ψ : oneCocycle R (L ⧸ I) ↥(I.invariants M)) :
    inflation I M (firstCohomologyMk R (L ⧸ I) ↥(I.invariants M) ψ) =
      firstCohomologyMk R L M (inflationCocycle I M ψ) :=
  firstCohomologyLift_mk R (L ⧸ I) ↥(I.invariants M) _ _ ψ

/-- **Injectivity of inflation**: `0 → H¹(L ⧸ I, M^I) → H¹(L, M)` is exact at `H¹(L ⧸ I, M^I)`. -/
theorem inflation_injective : Function.Injective (inflation I M) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  obtain ⟨ψ, rfl⟩ := firstCohomologyMk_surjective R (L ⧸ I) ↥(I.invariants M) c
  rw [LinearMap.mem_ker, inflation_mk, firstCohomologyMk_eq_zero_iff] at hc
  obtain ⟨m, hm⟩ := hc
  have hmI : m ∈ I.invariants M := fun z hz ↦ by
    have hzx := LinearMap.congr_fun (congrArg Subtype.val hm) z
    have hmk : I.mkQ z = 0 := I.mkQ_eq_zero.mpr hz
    simpa only [d₀₁Cocycle_coe, d₀₁_apply, inflationCocycle_apply, hmk, map_zero,
      ZeroMemClass.coe_zero] using hzx
  rw [firstCohomologyMk_eq_zero_iff]
  refine ⟨⟨m, hmI⟩, Subtype.ext (LinearMap.ext fun q ↦ ?_)⟩
  obtain ⟨x, rfl⟩ := I.surjective_mkQ q
  have hzx := LinearMap.congr_fun (congrArg Subtype.val hm) x
  rw [d₀₁Cocycle_coe, d₀₁_apply, inflationCocycle_apply] at hzx
  exact Subtype.ext (by rw [d₀₁Cocycle_coe, d₀₁_apply, invariants_quotient_bracket_mk]; exact hzx)

/-- Restrict a `1`-cocycle on `L` to a `1`-cocycle on the ideal `I`. -/
def restrictionCocycle : oneCocycle R L M →ₗ[R] oneCocycle R I M where
  toFun φ :=
    ⟨φ.1.comp I.incl.toLinearMap, (mem_oneCocycle_iff R I M).mpr fun x y ↦
      oneCocycle_apply_lie R L M φ (x : L) (y : L)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem restrictionCocycle_apply (φ : oneCocycle R L M) (y : I) :
    (restrictionCocycle I M φ).1 y = φ.1 y := by rfl

private lemma restrictionCocycle_invariant (φ : oneCocycle R L M) :
    firstCohomologyMk R I M (restrictionCocycle I M φ) ∈ firstCohomologyInvariants I := by
  rw [firstCohomologyMk_mem_firstCohomologyInvariants_iff]
  refine fun x ↦ ⟨φ.1 x, fun y ↦ ?_⟩
  rw [restrictionCocycle_apply, restrictionCocycle_apply]
  change ⁅x, φ.1 (y : L)⁆ - φ.1 ⁅x, (y : L)⁆ = ⁅(y : L), φ.1 x⁆
  rw [oneCocycle_apply_lie R L M φ x (y : L)]; abel

/-- The restriction homomorphism `H¹(L, M) →ₗ[R] H¹(I, M)^{L ⧸ I}`. -/
def restriction :
    firstCohomology R L M →ₗ[R] firstCohomologyInvariants (R := R) (L := L) (M := M) I :=
  (firstCohomologyLift R L M ((firstCohomologyMk R I M).comp (restrictionCocycle I M)) fun m ↦ by
    rw [LinearMap.comp_apply, ← firstCohomologyMk_d₀₁Cocycle (R := R) (L := I) (M := M) m]
    congr 1; apply Subtype.ext; ext y
    rw [restrictionCocycle_apply, d₀₁Cocycle_coe, d₀₁_apply, d₀₁Cocycle_coe, d₀₁_apply]
    rfl).codRestrict (firstCohomologyInvariants I) fun c ↦ by
      obtain ⟨φ, rfl⟩ := firstCohomologyMk_surjective R L M c
      rw [firstCohomologyLift_mk]; exact restrictionCocycle_invariant I M φ

@[simp]
theorem coe_restriction_mk (φ : oneCocycle R L M) :
    ((restriction I M (firstCohomologyMk R L M φ) : firstCohomologyInvariants I) :
      firstCohomology R I M) = firstCohomologyMk R I M (restrictionCocycle I M φ) :=
  firstCohomologyLift_mk R L M _ _ φ

/-- The composite `H¹(L ⧸ I, M^I) → H¹(L, M) → H¹(I, M)^{L ⧸ I}` is zero. -/
theorem restriction_comp_inflation :
    (restriction I M).comp (inflation I M) = 0 :=
  LinearMap.ext fun c ↦ by
    obtain ⟨ψ, rfl⟩ := firstCohomologyMk_surjective R (L ⧸ I) ↥(I.invariants M) c
    rw [LinearMap.comp_apply, LinearMap.zero_apply, Subtype.ext_iff, Submodule.coe_zero,
      inflation_mk, coe_restriction_mk]
    have hzero : restrictionCocycle I M (inflationCocycle I M ψ) = 0 := Subtype.ext (LinearMap.ext
      fun y ↦ by rw [restrictionCocycle_apply, inflationCocycle_apply, I.mkQ_eq_zero.mpr y.2,
        map_zero]; rfl)
    rw [hzero, map_zero]

/-- **Exactness at `H¹(L, M)`**: `range (inflation I M) = ker (restriction I M)`. -/
theorem range_inflation_eq_ker_restriction :
    LinearMap.range (inflation I M) = LinearMap.ker (restriction I M) := by
  refine le_antisymm (by rintro _ ⟨c, rfl⟩; rw [LinearMap.mem_ker, ← LinearMap.comp_apply,
    restriction_comp_inflation, LinearMap.zero_apply]) fun c hc ↦ ?_
  obtain ⟨φ, rfl⟩ := firstCohomologyMk_surjective R L M c
  rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero, coe_restriction_mk,
    firstCohomologyMk_eq_zero_iff] at hc
  obtain ⟨m, hm⟩ := hc
  let φ' : oneCocycle R L M := φ - d₀₁Cocycle R L M m
  have hφ'_eq : firstCohomologyMk R L M φ' = firstCohomologyMk R L M φ := by
    rw [firstCohomologyMk_eq_iff]; exact ⟨-m, by simp [φ']⟩
  have hφ'_I : ∀ z ∈ I, φ'.1 z = 0 := fun z hz ↦ by
    have hz' := LinearMap.congr_fun (congrArg Subtype.val hm) ⟨z, hz⟩
    rw [d₀₁Cocycle_coe, d₀₁_apply, restrictionCocycle_apply] at hz'
    have hz'' : ⁅z, m⁆ = φ.1 z := hz'
    change φ.1 z - (d₀₁Cocycle R L M m).1 z = 0
    rw [d₀₁Cocycle_coe, d₀₁_apply, hz'', sub_self]
  have hφ'_inv : ∀ x : L, φ'.1 x ∈ I.invariants M := fun x z hz ↦ by
    have hxz : ⁅z, x⁆ ∈ I := by have h := I.neg_mem (I.lie_mem (x := x) hz); rwa [lie_skew] at h
    have hc1 := oneCocycle_apply_lie R L M φ' z x
    rw [hφ'_I z hz, lie_zero, sub_zero, hφ'_I ⁅z, x⁆ hxz] at hc1; exact hc1.symm
  let ψlin : (L ⧸ I) →ₗ[R] ↥(I.invariants M) :=
    I.toSubmodule.liftQ
      { toFun := fun x ↦ ⟨φ'.1 x, hφ'_inv x⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add φ'.1 x₁ x₂)
        map_smul' := fun r x ↦ Subtype.ext (map_smul φ'.1 r x) }
      fun z hz ↦ LinearMap.mem_ker.mpr (Subtype.ext (hφ'_I z hz))
  let ψ : oneCocycle R (L ⧸ I) ↥(I.invariants M) :=
    ⟨ψlin, (mem_oneCocycle_iff R (L ⧸ I) ↥(I.invariants M)).mpr fun q₁ q₂ ↦ by
      obtain ⟨x, rfl⟩ := I.surjective_mkQ q₁; obtain ⟨y, rfl⟩ := I.surjective_mkQ q₂
      apply Subtype.ext
      rw [AddSubgroupClass.coe_sub, invariants_quotient_bracket_mk,
        invariants_quotient_bracket_mk, ← I.mkQ.map_lie]
      exact oneCocycle_apply_lie R L M φ' x y⟩
  refine ⟨firstCohomologyMk R (L ⧸ I) ↥(I.invariants M) ψ, ?_⟩
  rw [← hφ'_eq, inflation_mk]; congr 1

/-- Exactness of `0 → H¹(L ⧸ I, M^I) → H¹(L, M) → H¹(I, M)^{L ⧸ I}` expressed via
`Function.Exact`. -/
theorem exact_inflation_restriction :
    Function.Exact (inflation I M) (restriction I M) :=
  (LinearMap.exact_iff).mpr (range_inflation_eq_ker_restriction I M).symm

private noncomputable def complCohomologyEquiv (S : LieSubalgebra R L)
    (hcompl : IsCompl I.toSubmodule S.toSubmodule) :
    firstCohomology R S ↥(I.invariants M) ≃ₗ[R] firstCohomology R (L ⧸ I) ↥(I.invariants M) :=
  let e : (L ⧸ I) ≃ₗ⁅R⁆ S := I.quotientEquivOfIsCompl S hcompl
  firstCohomologyCongr e.symm (LinearEquiv.refl R ↥(I.invariants M)) fun s m ↦ by
    have hinv := invariants_quotient_bracket_mk (s : L) m
    have hmk : e.symm s = I.mkQ (s : L) := I.quotientEquivOfIsCompl_symm_apply S hcompl s
    rw [← hmk] at hinv
    apply Subtype.ext
    change ⁅(s : L), (m : M)⁆ = ((⁅e.symm s, m⁆ : I.invariants M) : M)
    exact hinv.symm

/-- When a Lie subalgebra `S : LieSubalgebra R L` complements `I`, the isomorphism
`(L ⧸ I) ≃ₗ⁅R⁆ S` transports `inflation` to an injective map `H¹(S, M^I) →ₗ[R] H¹(L, M)`. -/
noncomputable def complInflation (S : LieSubalgebra R L)
    (hcompl : IsCompl I.toSubmodule S.toSubmodule) :
    firstCohomology R S ↥(I.invariants M) →ₗ[R] firstCohomology R L M :=
  (inflation I M).comp (complCohomologyEquiv I M S hcompl).toLinearMap

/-- Injectivity of the complement-specialized inflation map `complInflation`. -/
theorem complInflation_injective (S : LieSubalgebra R L)
    (hcompl : IsCompl I.toSubmodule S.toSubmodule) :
    Function.Injective (complInflation I M S hcompl) :=
  (inflation_injective I M).comp (LinearEquiv.injective _)

/-- Exactness at `H¹(L, M)` for the complement-specialized inflation map:
`range (complInflation I M S hcompl) = ker (restriction I M)`. -/
theorem range_complInflation_eq_ker_restriction (S : LieSubalgebra R L)
    (hcompl : IsCompl I.toSubmodule S.toSubmodule) :
    LinearMap.range (complInflation I M S hcompl) = LinearMap.ker (restriction I M) := by
  rw [← range_inflation_eq_ker_restriction I M]
  ext c
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨_, hx⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  refine ⟨(complCohomologyEquiv I M S hcompl).symm y, ?_⟩
  change inflation I M ((complCohomologyEquiv I M S hcompl)
    ((complCohomologyEquiv I M S hcompl).symm y)) = c
  rw [LinearEquiv.apply_symm_apply, hy]

end InflationRestriction

section FieldDimension

open TauCeti.LieModule.Cohomology

private lemma finrank_eq_add_of_exact {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C)
    (hf : Function.Injective f) (hex : LinearMap.range f = LinearMap.ker g)
    [FiniteDimensional K A] [FiniteDimensional K (LinearMap.range g)] :
    FiniteDimensional K B ∧
      Module.finrank K B = Module.finrank K A + Module.finrank K (LinearMap.range g) := by
  have _ : FiniteDimensional K (LinearMap.ker g) := by
    rw [← hex]; exact (LinearEquiv.ofInjective f hf).finiteDimensional
  have _ : FiniteDimensional K (B ⧸ LinearMap.ker g) :=
    g.quotKerEquivRange.symm.finiteDimensional
  have hfinB : FiniteDimensional K B := Module.Finite.of_submodule_quotient (LinearMap.ker g)
  have hrk := LinearMap.finrank_range_add_finrank_ker g
  have hker : Module.finrank K (LinearMap.ker g) = Module.finrank K A := by
    rw [← hex]; exact (LinearEquiv.ofInjective f hf).symm.finrank_eq
  rw [hker, add_comm] at hrk
  exact ⟨hfinB, hrk.symm⟩

private lemma finrank_eq_add_of_exact_surjective {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C)
    (hf : Function.Injective f) (hex : LinearMap.range f = LinearMap.ker g)
    (hg : Function.Surjective g) [FiniteDimensional K A] [FiniteDimensional K C] :
    FiniteDimensional K B ∧ Module.finrank K B = Module.finrank K A + Module.finrank K C := by
  have htop : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hg
  have _ : FiniteDimensional K (LinearMap.range g) :=
    (LinearEquiv.ofTop (LinearMap.range g) htop).symm.finiteDimensional
  obtain ⟨hfin, hdim⟩ := finrank_eq_add_of_exact f g hf hex
  rw [(LinearEquiv.ofTop (LinearMap.range g) htop).finrank_eq] at hdim
  exact ⟨hfin, hdim⟩

/-- Over a field `K`, whenever `H¹(L ⧸ I, M^I)` and `LinearMap.range (restriction I M)` are
finite-dimensional, `H¹(L, M)` is finite-dimensional of dimension
`finrank K H¹(L ⧸ I, M^I) + finrank K (range (restriction I M))`. -/
theorem finrank_firstCohomology_eq_add_range {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (M : Type*) [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K (firstCohomology K (L ⧸ I) ↥(I.invariants M))]
    [FiniteDimensional K (LinearMap.range (restriction I M))] :
    FiniteDimensional K (firstCohomology K L M) ∧
      Module.finrank K (firstCohomology K L M) =
        Module.finrank K (firstCohomology K (L ⧸ I) ↥(I.invariants M)) +
          Module.finrank K (LinearMap.range (restriction I M)) :=
  finrank_eq_add_of_exact (inflation I M) (restriction I M)
    (inflation_injective I M) (range_inflation_eq_ker_restriction I M)

/-- Over a field `K`, whenever `restriction I M` is surjective onto `H¹(I, M)^{L ⧸ I}` and both
`H¹(L ⧸ I, M^I)` and `H¹(I, M)^{L ⧸ I}` are finite-dimensional, `H¹(L, M)` is finite-dimensional
of dimension `finrank K H¹(L ⧸ I, M^I) + finrank K H¹(I, M)^{L ⧸ I}`. -/
theorem finrank_firstCohomology_eq_add {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (M : Type*) [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M]
    (hsurj : Function.Surjective (restriction I M))
    [FiniteDimensional K (firstCohomology K (L ⧸ I) ↥(I.invariants M))]
    [FiniteDimensional K ↥(firstCohomologyInvariants (R := K) (L := L) (M := M) I)] :
    FiniteDimensional K (firstCohomology K L M) ∧
      Module.finrank K (firstCohomology K L M) =
        Module.finrank K (firstCohomology K (L ⧸ I) ↥(I.invariants M)) +
          Module.finrank K ↥(firstCohomologyInvariants (R := K) (L := L) (M := M) I) :=
  finrank_eq_add_of_exact_surjective (inflation I M) (restriction I M)
    (inflation_injective I M) (range_inflation_eq_ker_restriction I M) hsurj

/-- Over a field `K`, given a complementary Lie subalgebra `S`
(`IsCompl I.toSubmodule S.toSubmodule`), whenever `H¹(S, M^I)` and
`LinearMap.range (restriction I M)` are finite-dimensional, `H¹(L, M)` is finite-dimensional of
dimension `finrank K H¹(S, M^I) + finrank K (range (restriction I M))`. -/
theorem finrank_firstCohomology_eq_add_range_of_isCompl {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] (I : LieIdeal K L) (M : Type*)
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (S : LieSubalgebra K L) (hcompl : IsCompl I.toSubmodule S.toSubmodule)
    [FiniteDimensional K (firstCohomology K S ↥(I.invariants M))]
    [FiniteDimensional K (LinearMap.range (restriction I M))] :
    FiniteDimensional K (firstCohomology K L M) ∧
      Module.finrank K (firstCohomology K L M) =
        Module.finrank K (firstCohomology K S ↥(I.invariants M)) +
          Module.finrank K (LinearMap.range (restriction I M)) :=
  finrank_eq_add_of_exact (complInflation I M S hcompl) (restriction I M)
    (complInflation_injective I M S hcompl) (range_complInflation_eq_ker_restriction I M S hcompl)

/-- Over a field `K`, given a complementary Lie subalgebra `S`
(`IsCompl I.toSubmodule S.toSubmodule`), if `restriction I M` is surjective onto
`H¹(I, M)^{L ⧸ I}` and both `H¹(S, M^I)` and `H¹(I, M)^{L ⧸ I}` are finite-dimensional, then
`H¹(L, M)` is finite-dimensional of dimension
`finrank K H¹(S, M^I) + finrank K H¹(I, M)^{L ⧸ I}`. -/
theorem finrank_firstCohomology_eq_add_of_isCompl {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] (I : LieIdeal K L) (M : Type*)
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (S : LieSubalgebra K L) (hcompl : IsCompl I.toSubmodule S.toSubmodule)
    (hsurj : Function.Surjective (restriction I M))
    [FiniteDimensional K (firstCohomology K S ↥(I.invariants M))]
    [FiniteDimensional K ↥(firstCohomologyInvariants (R := K) (L := L) (M := M) I)] :
    FiniteDimensional K (firstCohomology K L M) ∧
      Module.finrank K (firstCohomology K L M) =
        Module.finrank K (firstCohomology K S ↥(I.invariants M)) +
          Module.finrank K ↥(firstCohomologyInvariants (R := K) (L := L) (M := M) I) :=
  finrank_eq_add_of_exact_surjective (complInflation I M S hcompl) (restriction I M)
    (complInflation_injective I M S hcompl) (range_complInflation_eq_ker_restriction I M S hcompl)
    hsurj

end FieldDimension

/-! ### 4. Transgression and the five-term sequence through `H²` over fields -/

section FiveTerm

open _root_.LieModule.Cohomology TauCeti.LieModule.Cohomology

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  (I : LieIdeal K L) (M : Type*) [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M]

/-- Lift a `2`-cocycle on `L ⧸ I` with values in `M^I` to a `2`-cocycle on `L` with values in
`M` by pulling back along `I.mkQ` and pushing forward along `(I.invariants M).incl`. -/
def inflationTwoCocycle :
    twoCocycle K (L ⧸ I) ↥(I.invariants M) →ₗ[K] twoCocycle K L M where
  toFun c :=
    ⟨twoCochainMap (I.invariants M).incl.toLinearMap I.mkQ c.1, by
      rw [mem_twoCocycle_iff]; ext x y z
      have hc0 := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun
        ((mem_twoCocycle_iff K (L ⧸ I) ↥(I.invariants M) c.1).mp c.2)
          (I.mkQ x)) (I.mkQ y)) (I.mkQ z)
      have h0 := congrArg (fun u : I.invariants M ↦ (u : M)) hc0
      simp only [d₂₃_apply, LinearMap.zero_apply, AddMemClass.coe_add,
        AddSubgroupClass.coe_sub, ZeroMemClass.coe_zero, invariants_quotient_bracket_mk] at h0
      simp only [d₂₃_apply, LinearMap.zero_apply, twoCochainMap_apply_apply,
        LieModuleHom.coe_toLinearMap, LieHom.map_lie]
      exact h0⟩
  map_add' _ _ := by apply Subtype.ext; ext x y; simp
  map_smul' _ _ := by apply Subtype.ext; ext x y; simp

@[simp, grind =]
theorem inflationTwoCocycle_apply (c : twoCocycle K (L ⧸ I) ↥(I.invariants M)) (x y : L) :
    (inflationTwoCocycle I M c).1 x y = (c.1 (I.mkQ x) (I.mkQ y) : M) :=
  twoCochainMap_apply_apply (I.invariants M).incl.toLinearMap I.mkQ c.1 x y

/-- Inflation homomorphism on second cohomology `H²(L ⧸ I, M^I) →ₗ[K] H²(L, M)`. -/
def inflationTwo :
    secondCohomology K (L ⧸ I) ↥(I.invariants M) →ₗ[K] secondCohomology K L M :=
  secondCohomologyLift K (L ⧸ I) ↥(I.invariants M)
    ((secondCohomologyMk K L M).comp (inflationTwoCocycle I M)) fun f ↦ by
      rw [LinearMap.comp_apply, ← secondCohomologyMk_d₁₂Cocycle (R := K) (L := L) (M := M)
        ((I.invariants M).incl.toLinearMap ∘ₗ f ∘ₗ I.mkQ.toLinearMap)]
      congr 1; apply Subtype.ext; ext x y
      simp only [twoCochain_val_apply, inflationTwoCocycle_apply, coe_d₁₂Cocycle, d₁₂_apply_apply,
        AddSubgroupClass.coe_sub, invariants_quotient_bracket_mk, LinearMap.comp_apply,
        LieModuleHom.coe_toLinearMap, LieHom.coe_toLinearMap, LieHom.map_lie]
      rfl

@[simp]
theorem inflationTwo_mk (c : twoCocycle K (L ⧸ I) ↥(I.invariants M)) :
    inflationTwo I M (secondCohomologyMk K (L ⧸ I) ↥(I.invariants M) c) =
      secondCohomologyMk K L M (inflationTwoCocycle I M c) :=
  secondCohomologyLift_mk K (L ⧸ I) ↥(I.invariants M) _ _ c

/-- Every `I`-invariant cocycle `[f] ∈ H¹(I, M)^{L ⧸ I}` extends to a linear map `F : L → M` whose
differential `d₁₂ F` vanishes whenever either argument lies in `I`. -/
theorem exists_extension_d₁₂_eq_zero_of_mem_firstCohomologyInvariants {f : oneCocycle K I M}
    (hf : firstCohomologyMk K I M f ∈ firstCohomologyInvariants I) :
    ∃ F : L →ₗ[K] M, (∀ z : I, F z = f.1 z) ∧ ∀ (x : L) (z : I), d₁₂ K L M F x z = 0 := by
  classical
  obtain ⟨sL, hsL⟩ := I.mkQ.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr I.surjective_mkQ)
  have hsL_apply : ∀ q : L ⧸ I, I.mkQ (sL q) = q := LinearMap.congr_fun hsL
  let b := Module.Basis.ofVectorSpace K (L ⧸ I)
  choose g hg using fun i ↦ (firstCohomologyMk_mem_firstCohomologyInvariants_iff I f).mp hf
    (sL (b i))
  let gLin : (L ⧸ I) →ₗ[K] M := b.constr K g
  have hgLin : ∀ (q : L ⧸ I) (y : I), ⁅sL q, f.1 y⁆ - f.1 ⁅sL q, y⁆ = ⁅(y : L), gLin q⁆ :=
    fun q y ↦ LinearMap.congr_fun (b.ext
      (f₁ := ({ toFun := fun q' ↦ ⁅sL q', f.1 y⁆ - f.1 ⁅sL q', y⁆
                map_add' := fun _ _ ↦ by rw [map_add, add_lie, add_lie, map_add]; abel
                map_smul' := fun _ _ ↦ by
                  simp only [RingHom.id_apply, map_smul, smul_lie, smul_sub] } :
        (L ⧸ I) →ₗ[K] M))
      (f₂ := ({ toFun := fun q' ↦ ⁅(y : L), gLin q'⁆
                map_add' := fun _ _ ↦ by rw [map_add, lie_add]
                map_smul' := fun _ _ ↦ by
                  simp only [RingHom.id_apply, map_smul, lie_smul] } :
        (L ⧸ I) →ₗ[K] M)) fun i ↦ by
      change ⁅sL (b i), f.1 y⁆ - f.1 ⁅sL (b i), y⁆ = ⁅(y : L), gLin (b i)⁆
      simp only [gLin, Module.Basis.constr_basis]; exact hg i y) q
  let projI : L →ₗ[K] I :=
    { toFun := fun x ↦ ⟨x - sL (I.mkQ x), by rw [← I.mkQ_eq_zero, map_sub, hsL_apply, sub_self]⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (by
        change (x₁ + x₂) - sL (I.mkQ (x₁ + x₂)) = (x₁ - sL (I.mkQ x₁)) + (x₂ - sL (I.mkQ x₂))
        rw [map_add, map_add]; abel)
      map_smul' := fun r x ↦ Subtype.ext (by
        change r • x - sL (I.mkQ (r • x)) = r • (x - sL (I.mkQ x))
        rw [map_smul, map_smul, smul_sub]) }
  let F : L →ₗ[K] M := f.1.comp projI + gLin.comp I.mkQ.toLinearMap
  have hF_I : ∀ z : I, F z = f.1 z := fun z ↦ by
    have hzk : I.mkQ (z : L) = 0 := I.mkQ_eq_zero.mpr z.2
    have hp : projI (z : L) = z := Subtype.ext (by
      change (z : L) - sL (I.mkQ (z : L)) = (z : L); rw [hzk, map_zero, sub_zero])
    change f.1 (projI (z : L)) + gLin (I.mkQ (z : L)) = f.1 z
    rw [hp, hzk, map_zero, add_zero]
  refine ⟨F, hF_I, fun x z ↦ ?_⟩
  have hx_decomp : x = (projI x : L) + sL (I.mkQ x) := by
    change x = (x - sL (I.mkQ x)) + sL (I.mkQ x); abel
  have hF_sec : F (sL (I.mkQ x)) = gLin (I.mkQ x) := by
    have hp : projI (sL (I.mkQ x)) = 0 := Subtype.ext (by
      change sL (I.mkQ x) - sL (I.mkQ (sL (I.mkQ x))) = 0; rw [hsL_apply, sub_self])
    change f.1 (projI (sL (I.mkQ x))) + gLin (I.mkQ (sL (I.mkQ x))) = gLin (I.mkQ x)
    rw [hp, map_zero, zero_add, hsL_apply]
  have hbr : F ⁅x, (z : L)⁆ = f.1 ⁅projI x, z⁆ + f.1 ⁅sL (I.mkQ x), z⁆ := by
    have hbr_eq : (⁅x, z⁆ : I) = ⁅projI x, z⁆ + ⁅sL (I.mkQ x), z⁆ := Subtype.ext (by
      change ⁅x, (z : L)⁆ = ⁅(projI x : L), (z : L)⁆ + ⁅sL (I.mkQ x), (z : L)⁆
      conv_lhs => rw [hx_decomp]; exact add_lie _ _ _)
    have hFbr : F ⁅x, (z : L)⁆ = f.1 ⁅x, z⁆ := hF_I ⁅x, z⁆
    rw [hFbr, hbr_eq, map_add]
  have hFx : F x = f.1 (projI x) + gLin (I.mkQ x) := by
    conv_lhs => rw [hx_decomp]; rw [map_add, hF_I (projI x), hF_sec]
  rw [d₁₂_apply_apply, hF_I z, hbr, hFx, lie_add]
  conv_lhs => arg 1; arg 1; arg 1; rw [hx_decomp]
  rw [add_lie, oneCocycle_apply_lie K I M f (projI x) z]
  change (⁅(projI x : L), f.1 z⁆ + ⁅sL (I.mkQ x), f.1 z⁆) -
      (⁅(z : L), f.1 (projI x)⁆ + ⁅(z : L), gLin (I.mkQ x)⁆) -
      ((⁅(projI x : L), f.1 z⁆ - ⁅(z : L), f.1 (projI x)⁆) + f.1 ⁅sL (I.mkQ x), z⁆) = 0
  rw [← hgLin (I.mkQ x) z]; abel

private lemma d₁₂_eq_zero_left_of_right {F : L →ₗ[K] M}
    (hF : ∀ (x : L) (z : I), d₁₂ K L M F x z = 0) {z : L} (hz : z ∈ I) (x : L) :
    d₁₂ K L M F z x = 0 := by
  have hskew := twoCochain_skew (d₁₂ K L M F) x z
  rw [hF x ⟨z, hz⟩, neg_zero] at hskew; exact hskew.symm

private lemma d₂₃_d₁₂_eq_zero (F : L →ₗ[K] M) (x y z : L) :
    d₂₃ K L M (d₁₂ K L M F) x y z = 0 := by
  have hcomp := LinearMap.comp_apply (d₂₃ K L M) (d₁₂ K L M) F
  rw [d₂₃_comp_d₁₂, LinearMap.zero_apply] at hcomp
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hcomp.symm x) y) z

private lemma d₁₂_mem_invariants_of_right {F : L →ₗ[K] M}
    (hF : ∀ (x : L) (z : I), d₁₂ K L M F x z = 0) (x y : L) :
    d₁₂ K L M F x y ∈ I.invariants M := fun z hz ↦ by
  have h0 := d₂₃_d₁₂_eq_zero M F x y z
  rw [d₂₃_apply, hF y ⟨z, hz⟩, hF x ⟨z, hz⟩, lie_zero, lie_zero, hF ⁅x, y⁆ ⟨z, hz⟩,
    d₁₂_eq_zero_left_of_right I M hF (I.lie_mem hz) y,
    d₁₂_eq_zero_left_of_right I M hF (I.lie_mem hz) x] at h0
  simpa only [sub_zero, zero_add, add_zero] using h0

private def descendTwoCocycle (F : L →ₗ[K] M)
    (hF : ∀ (x : L) (z : I), d₁₂ K L M F x z = 0) :
    twoCocycle K (L ⧸ I) ↥(I.invariants M) :=
  let B : L →ₗ[K] L →ₗ[K] ↥(I.invariants M) :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨d₁₂ K L M F x y, d₁₂_mem_invariants_of_right I M hF x y⟩
          map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add (d₁₂ K L M F x) y₁ y₂)
          map_smul' := fun r y ↦ Subtype.ext (map_smul (d₁₂ K L M F x) r y) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp) }
  let B₁ : L →ₗ[K] (L ⧸ I) →ₗ[K] ↥(I.invariants M) :=
    { toFun := fun x ↦ I.toSubmodule.liftQ (B x) fun z hz ↦
        LinearMap.mem_ker.mpr (Subtype.ext (hF x ⟨z, hz⟩))
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := I.surjective_mkQ q; apply Subtype.ext
        change d₁₂ K L M F (x₁ + x₂) y = d₁₂ K L M F x₁ y + d₁₂ K L M F x₂ y; simp
      map_smul' := fun r x ↦ LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := I.surjective_mkQ q; apply Subtype.ext
        change d₁₂ K L M F (r • x) y = r • d₁₂ K L M F x y; simp }
  let B₂ : (L ⧸ I) →ₗ[K] (L ⧸ I) →ₗ[K] ↥(I.invariants M) :=
    I.toSubmodule.liftQ B₁ fun z hz ↦ LinearMap.mem_ker.mpr (LinearMap.ext fun q ↦ by
      obtain ⟨y, rfl⟩ := I.surjective_mkQ q
      exact Subtype.ext (d₁₂_eq_zero_left_of_right I M hF hz y))
  ⟨⟨B₂, fun q ↦ by obtain ⟨x, rfl⟩ := I.surjective_mkQ q; exact Subtype.ext (twoCochain_alt _ x)⟩,
    by
      rw [mem_twoCocycle_iff]; ext q₁ q₂ q₃
      obtain ⟨x, rfl⟩ := I.surjective_mkQ q₁; obtain ⟨y, rfl⟩ := I.surjective_mkQ q₂
      obtain ⟨z, rfl⟩ := I.surjective_mkQ q₃
      simp only [d₂₃_apply, LinearMap.zero_apply, AddMemClass.coe_add, AddSubgroupClass.coe_sub,
        ZeroMemClass.coe_zero, invariants_quotient_bracket_mk, ← I.mkQ.map_lie]
      exact d₂₃_d₁₂_eq_zero M F x y z⟩

private lemma descendTwoCocycle_apply (F : L →ₗ[K] M)
    (hF : ∀ (x : L) (z : I), d₁₂ K L M F x z = 0) (x y : L) :
    ((descendTwoCocycle I M F hF).1 (I.mkQ x) (I.mkQ y) : M) = d₁₂ K L M F x y := by rfl

private lemma descendTwoCocycle_add (F₁ F₂ : L →ₗ[K] M)
    (hF₁ : ∀ (x : L) (z : I), d₁₂ K L M F₁ x z = 0)
    (hF₂ : ∀ (x : L) (z : I), d₁₂ K L M F₂ x z = 0)
    (hF12 : ∀ (x : L) (z : I), d₁₂ K L M (F₁ + F₂) x z = 0) :
    descendTwoCocycle I M (F₁ + F₂) hF12 =
      descendTwoCocycle I M F₁ hF₁ + descendTwoCocycle I M F₂ hF₂ :=
  Subtype.ext (Subtype.ext (LinearMap.ext fun q₁ ↦ LinearMap.ext fun q₂ ↦ Subtype.ext (by
    obtain ⟨x, rfl⟩ := I.surjective_mkQ q₁; obtain ⟨y, rfl⟩ := I.surjective_mkQ q₂
    simp only [LinearMap.add_apply, twoCochain_val_apply, AddMemClass.coe_add,
      descendTwoCocycle_apply, map_add, add_apply_apply])))

private lemma descendTwoCocycle_smul (r : K) (F : L →ₗ[K] M)
    (hF : ∀ (x : L) (z : I), d₁₂ K L M F x z = 0)
    (hrF : ∀ (x : L) (z : I), d₁₂ K L M (r • F) x z = 0) :
    descendTwoCocycle I M (r • F) hrF = r • descendTwoCocycle I M F hF :=
  Subtype.ext (Subtype.ext (LinearMap.ext fun q₁ ↦ LinearMap.ext fun q₂ ↦ Subtype.ext (by
    obtain ⟨x, rfl⟩ := I.surjective_mkQ q₁; obtain ⟨y, rfl⟩ := I.surjective_mkQ q₂
    simp only [SetLike.val_smul, LinearMap.smul_apply, twoCochain_val_apply,
      descendTwoCocycle_apply, map_smul, smul_apply_apply])))

private lemma secondCohomologyMk_descendTwoCocycle_eq {f₁ f₂ : oneCocycle K I M}
    (hfeq : firstCohomologyMk K I M f₁ = firstCohomologyMk K I M f₂) {F₁ F₂ : L →ₗ[K] M}
    (hF₁z : ∀ z : I, F₁ z = f₁.1 z) (hF₁ : ∀ (x : L) (z : I), d₁₂ K L M F₁ x z = 0)
    (hF₂z : ∀ z : I, F₂ z = f₂.1 z) (hF₂ : ∀ (x : L) (z : I), d₁₂ K L M F₂ x z = 0) :
    secondCohomologyMk K (L ⧸ I) ↥(I.invariants M) (descendTwoCocycle I M F₁ hF₁) =
      secondCohomologyMk K (L ⧸ I) ↥(I.invariants M) (descendTwoCocycle I M F₂ hF₂) := by
  obtain ⟨m, hm⟩ := (firstCohomologyMk_eq_iff K I M f₁ f₂).mp hfeq
  let H : L →ₗ[K] M := F₁ - F₂ - d₀₁ K L M m
  have hH_I : ∀ z ∈ I, H z = 0 := fun z hz ↦ by
    have hmz := LinearMap.congr_fun (congrArg Subtype.val hm) ⟨z, hz⟩
    rw [d₀₁Cocycle_coe, d₀₁_apply] at hmz
    change ⁅z, m⁆ = f₁.1 ⟨z, hz⟩ - f₂.1 ⟨z, hz⟩ at hmz
    simp only [H, LinearMap.sub_apply, d₀₁_apply, hF₁z ⟨z, hz⟩, hF₂z ⟨z, hz⟩, hmz, sub_self]
  have hdH : d₁₂ K L M H = d₁₂ K L M F₁ - d₁₂ K L M F₂ := by
    have hd0 : d₁₂ K L M (d₀₁ K L M m) = 0 := by
      rw [← LinearMap.comp_apply, d₁₂_comp_d₀₁, LinearMap.zero_apply]
    ext x y
    change (d₁₂ K L M (F₁ - F₂ - d₀₁ K L M m)) x y = (d₁₂ K L M F₁ - d₁₂ K L M F₂) x y
    rw [map_sub, map_sub, hd0, sub_apply_apply, sub_apply_apply]
    change (d₁₂ K L M F₁ x y - d₁₂ K L M F₂ x y) - 0 = d₁₂ K L M F₁ x y - d₁₂ K L M F₂ x y
    rw [sub_zero]
  have hH_inv : ∀ x : L, H x ∈ I.invariants M := fun x z hz ↦ by
    have h0 : d₁₂ K L M H x z = 0 := by
      rw [hdH, sub_apply_apply, hF₁ x ⟨z, hz⟩, hF₂ x ⟨z, hz⟩, sub_self]
    rw [d₁₂_apply_apply, hH_I z hz, lie_zero, zero_sub, hH_I ⁅x, z⁆ (I.lie_mem hz),
      sub_zero, neg_eq_zero] at h0; exact h0
  let h : oneCochain K (L ⧸ I) ↥(I.invariants M) :=
    I.toSubmodule.liftQ
      { toFun := fun x ↦ ⟨H x, hH_inv x⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add H x₁ x₂)
        map_smul' := fun r x ↦ Subtype.ext (map_smul H r x) }
      fun z hz ↦ LinearMap.mem_ker.mpr (Subtype.ext (hH_I z hz))
  rw [secondCohomologyMk_eq_iff]
  refine ⟨h, Subtype.ext (Subtype.ext (LinearMap.ext fun q₁ ↦ LinearMap.ext fun q₂ ↦ ?_))⟩
  obtain ⟨x, rfl⟩ := I.surjective_mkQ q₁
  obtain ⟨y, rfl⟩ := I.surjective_mkQ q₂
  apply Subtype.ext
  have hdHxy : d₁₂ K L M H x y = d₁₂ K L M F₁ x y - d₁₂ K L M F₂ x y := by
    rw [hdH, sub_apply_apply]
  simp only [twoCochain_val_apply, coe_d₁₂Cocycle, AddSubgroupClass.coe_sub, d₁₂_apply_apply,
    invariants_quotient_bracket_mk, ← I.mkQ.map_lie]
  exact hdHxy.symm

private noncomputable def transgressionFun
    (u : firstCohomologyInvariants (R := K) (L := L) (M := M) I) :
    secondCohomology K (L ⧸ I) ↥(I.invariants M) :=
  let f := Classical.choose (firstCohomologyMk_surjective K I M u.1)
  have hf : firstCohomologyMk K I M f ∈ firstCohomologyInvariants I := by
    rw [Classical.choose_spec (firstCohomologyMk_surjective K I M u.1)]; exact u.2
  let hF := exists_extension_d₁₂_eq_zero_of_mem_firstCohomologyInvariants I M hf
  secondCohomologyMk K (L ⧸ I) ↥(I.invariants M)
    (descendTwoCocycle I M (Classical.choose hF) (Classical.choose_spec hF).2)

private lemma transgressionFun_eq {f : oneCocycle K I M}
    (hf : firstCohomologyMk K I M f ∈ firstCohomologyInvariants I)
    {F : L →ₗ[K] M} (hFz : ∀ z : I, F z = f.1 z)
    (hF : ∀ (x : L) (z : I), d₁₂ K L M F x z = 0) :
    transgressionFun I M ⟨firstCohomologyMk K I M f, hf⟩ =
      secondCohomologyMk K (L ⧸ I) ↥(I.invariants M) (descendTwoCocycle I M F hF) := by
  dsimp only [transgressionFun]
  have hf₀_eq := Classical.choose_spec (firstCohomologyMk_surjective K I M
    (firstCohomologyMk K I M f))
  have hf₀ : firstCohomologyMk K I M
      (Classical.choose (firstCohomologyMk_surjective K I M (firstCohomologyMk K I M f))) ∈
      firstCohomologyInvariants I := by rw [hf₀_eq]; exact hf
  have hspec := Classical.choose_spec
    (exists_extension_d₁₂_eq_zero_of_mem_firstCohomologyInvariants I M hf₀)
  exact secondCohomologyMk_descendTwoCocycle_eq I M hf₀_eq hspec.1 hspec.2 hFz hF

private lemma transgressionFun_add
    (u₁ u₂ : firstCohomologyInvariants (R := K) (L := L) (M := M) I) :
    transgressionFun I M (u₁ + u₂) = transgressionFun I M u₁ + transgressionFun I M u₂ := by
  rcases u₁ with ⟨c₁, hc₁⟩; rcases u₂ with ⟨c₂, hc₂⟩
  obtain ⟨f₁, rfl⟩ := firstCohomologyMk_surjective K I M c₁
  obtain ⟨f₂, rfl⟩ := firstCohomologyMk_surjective K I M c₂
  have hc12 : firstCohomologyMk K I M (f₁ + f₂) ∈ firstCohomologyInvariants I := by
    rw [map_add]; exact Submodule.add_mem _ hc₁ hc₂
  have hadd : (⟨firstCohomologyMk K I M f₁, hc₁⟩ : firstCohomologyInvariants I) +
      ⟨firstCohomologyMk K I M f₂, hc₂⟩ = ⟨firstCohomologyMk K I M (f₁ + f₂), hc12⟩ :=
    Subtype.ext ((firstCohomologyMk K I M).map_add f₁ f₂).symm
  obtain ⟨F₁, hF₁z, hF₁⟩ := exists_extension_d₁₂_eq_zero_of_mem_firstCohomologyInvariants I M hc₁
  obtain ⟨F₂, hF₂z, hF₂⟩ := exists_extension_d₁₂_eq_zero_of_mem_firstCohomologyInvariants I M hc₂
  have hF12 : ∀ (x : L) (z : I), d₁₂ K L M (F₁ + F₂) x z = 0 := fun x z ↦ by
    rw [map_add, add_apply_apply, hF₁ x z, hF₂ x z, add_zero]
  rw [hadd, transgressionFun_eq I M hc12 (fun z ↦ by simp [hF₁z z, hF₂z z]) hF12,
    transgressionFun_eq I M hc₁ hF₁z hF₁, transgressionFun_eq I M hc₂ hF₂z hF₂,
    descendTwoCocycle_add I M F₁ F₂ hF₁ hF₂ hF12,
    (secondCohomologyMk K (L ⧸ I) ↥(I.invariants M)).map_add]

private lemma transgressionFun_smul (r : K)
    (u : firstCohomologyInvariants (R := K) (L := L) (M := M) I) :
    transgressionFun I M (r • u) = r • transgressionFun I M u := by
  rcases u with ⟨c, hc⟩; obtain ⟨f, rfl⟩ := firstCohomologyMk_surjective K I M c
  have hrc : firstCohomologyMk K I M (r • f) ∈ firstCohomologyInvariants I := by
    rw [(firstCohomologyMk K I M).map_smul]; exact Submodule.smul_mem _ r hc
  have hsmul : r • (⟨firstCohomologyMk K I M f, hc⟩ : firstCohomologyInvariants I) =
      ⟨firstCohomologyMk K I M (r • f), hrc⟩ :=
    Subtype.ext ((firstCohomologyMk K I M).map_smul r f).symm
  obtain ⟨F, hFz, hF⟩ := exists_extension_d₁₂_eq_zero_of_mem_firstCohomologyInvariants I M hc
  have hrF : ∀ (x : L) (z : I), d₁₂ K L M (r • F) x z = 0 := fun x z ↦ by
    rw [map_smul, smul_apply_apply, hF x z, smul_zero]
  calc transgressionFun I M (r • ⟨firstCohomologyMk K I M f, hc⟩)
      = transgressionFun I M ⟨firstCohomologyMk K I M (r • f), hrc⟩ := by rw [hsmul]
    _ = secondCohomologyMk K (L ⧸ I) ↥(I.invariants M) (descendTwoCocycle I M (r • F) hrF) :=
        transgressionFun_eq I M hrc (fun z ↦ by rw [LinearMap.smul_apply, hFz z]; rfl) hrF
    _ = secondCohomologyMk K (L ⧸ I) ↥(I.invariants M) (r • descendTwoCocycle I M F hF) := by
        rw [descendTwoCocycle_smul I M r F hF hrF]
    _ = r • secondCohomologyMk K (L ⧸ I) ↥(I.invariants M) (descendTwoCocycle I M F hF) :=
        (secondCohomologyMk K (L ⧸ I) ↥(I.invariants M)).map_smul r _
    _ = r • transgressionFun I M ⟨firstCohomologyMk K I M f, hc⟩ := by
        rw [transgressionFun_eq I M hc hFz hF]

/-- The Hochschild--Serre transgression homomorphism
`H¹(I, M)^{L ⧸ I} →ₗ[K] H²(L ⧸ I, M^I)` over a field `K`. -/
noncomputable def transgression :
    firstCohomologyInvariants (R := K) (L := L) (M := M) I →ₗ[K]
      secondCohomology K (L ⧸ I) ↥(I.invariants M) where
  toFun := transgressionFun I M
  map_add' := transgressionFun_add I M
  map_smul' := transgressionFun_smul I M

/-- Explicit characterization of `transgression` via any linear extension `F : L → M` of a cocycle
representative `f` whose differential `d₁₂ F` descends to a `2`-cocycle `c` on `L ⧸ I`. -/
theorem transgression_mk_eq_of_extension {f : oneCocycle K I M}
    (hf : firstCohomologyMk K I M f ∈ firstCohomologyInvariants I)
    (F : L →ₗ[K] M) (hFz : ∀ z : I, F z = f.1 z)
    (c : twoCocycle K (L ⧸ I) ↥(I.invariants M))
    (hc : ∀ x y : L, (c.1 (I.mkQ x) (I.mkQ y) : M) = d₁₂ K L M F x y) :
    transgression I M ⟨firstCohomologyMk K I M f, hf⟩ =
      secondCohomologyMk K (L ⧸ I) ↥(I.invariants M) c := by
  have hF : ∀ (x : L) (z : I), d₁₂ K L M F x z = 0 := fun x z ↦ by
    rw [← hc x (z : L), I.mkQ_eq_zero.mpr z.2, map_zero, ZeroMemClass.coe_zero]
  change transgressionFun I M ⟨firstCohomologyMk K I M f, hf⟩ = _
  rw [transgressionFun_eq I M hf hFz hF]; congr 1
  refine Subtype.ext (Subtype.ext (LinearMap.ext fun q₁ ↦ LinearMap.ext fun q₂ ↦ Subtype.ext ?_))
  obtain ⟨x, rfl⟩ := I.surjective_mkQ q₁; obtain ⟨y, rfl⟩ := I.surjective_mkQ q₂
  rw [twoCochain_val_apply, twoCochain_val_apply, descendTwoCocycle_apply]; exact (hc x y).symm

/-- The composite `H¹(L, M) → H¹(I, M)^{L ⧸ I} → H²(L ⧸ I, M^I)` is zero. -/
theorem transgression_comp_restriction :
    (transgression I M).comp (restriction I M) = 0 :=
  LinearMap.ext fun c ↦ by
    obtain ⟨φ, rfl⟩ := firstCohomologyMk_surjective K L M c
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    have hd0 : ∀ x y : L, d₁₂ K L M φ.1 x y = 0 := fun x y ↦ by
      rw [d₁₂_apply_apply, oneCocycle_apply_lie K L M φ x y, sub_self]
    have hres : restriction I M (firstCohomologyMk K L M φ) =
        ⟨firstCohomologyMk K I M (restrictionCocycle I M φ),
          restrictionCocycle_invariant I M φ⟩ := Subtype.ext (coe_restriction_mk I M φ)
    rw [hres, transgression_mk_eq_of_extension I M _ φ.1 (fun _ ↦ rfl) 0 fun x y ↦ by
      rw [hd0]; rfl, map_zero]

/-- **Exactness at `H¹(I, M)^{L ⧸ I}`**: `range (restriction I M) = ker (transgression I M)`. -/
theorem range_restriction_eq_ker_transgression :
    LinearMap.range (restriction I M) = LinearMap.ker (transgression I M) := by
  refine le_antisymm (by rintro _ ⟨c, rfl⟩; rw [LinearMap.mem_ker, ← LinearMap.comp_apply,
    transgression_comp_restriction, LinearMap.zero_apply]) fun u hu ↦ ?_
  rcases u with ⟨c, hc⟩; obtain ⟨f, rfl⟩ := firstCohomologyMk_surjective K I M c
  obtain ⟨F, hFz, hF⟩ := exists_extension_d₁₂_eq_zero_of_mem_firstCohomologyInvariants I M hc
  rw [LinearMap.mem_ker] at hu
  change transgressionFun I M ⟨firstCohomologyMk K I M f, hc⟩ = 0 at hu
  rw [transgressionFun_eq I M hc hFz hF, secondCohomologyMk_eq_zero_iff] at hu
  obtain ⟨h, hh⟩ := hu
  let φLin : L →ₗ[K] M := F - (I.invariants M).incl.toLinearMap ∘ₗ h ∘ₗ I.mkQ.toLinearMap
  have hφ_coc : φLin ∈ oneCocycle K L M := (mem_oneCocycle_iff K L M).mpr fun x y ↦ by
    have hxy := congrArg (fun a : twoCocycle K (L ⧸ I) ↥(I.invariants M) ↦
      (a.1 (I.mkQ x) (I.mkQ y) : M)) hh
    simp only [coe_d₁₂Cocycle, d₁₂_apply_apply, AddSubgroupClass.coe_sub,
      invariants_quotient_bracket_mk, descendTwoCocycle_apply, ← I.mkQ.map_lie] at hxy
    change F ⁅x, y⁆ - (h (I.mkQ ⁅x, y⁆) : M) =
      ⁅x, F y - (h (I.mkQ y) : M)⁆ - ⁅y, F x - (h (I.mkQ x) : M)⁆
    rw [lie_sub, lie_sub, ← sub_eq_zero]
    have hsub : (F ⁅x, y⁆ - (h (I.mkQ ⁅x, y⁆) : M)) -
        ((⁅x, F y⁆ - ⁅x, (h (I.mkQ y) : M)⁆) - (⁅y, F x⁆ - ⁅y, (h (I.mkQ x) : M)⁆)) =
        (⁅x, (h (I.mkQ y) : M)⁆ - ⁅y, (h (I.mkQ x) : M)⁆ - (h (I.mkQ ⁅x, y⁆) : M)) -
        (⁅x, F y⁆ - ⁅y, F x⁆ - F ⁅x, y⁆) := by abel
    rw [hsub, hxy, sub_self]
  refine ⟨firstCohomologyMk K L M ⟨φLin, hφ_coc⟩, Subtype.ext ?_⟩
  rw [coe_restriction_mk]; congr 1; apply Subtype.ext; ext z
  change F (z : L) - (h (I.mkQ (z : L)) : M) = f.1 z
  rw [hFz z, I.mkQ_eq_zero.mpr z.2, map_zero, ZeroMemClass.coe_zero, sub_zero]

/-- Exactness of `H¹(L, M) → H¹(I, M)^{L ⧸ I} → H²(L ⧸ I, M^I)` expressed via
`Function.Exact`. -/
theorem exact_restriction_transgression :
    Function.Exact (restriction I M) (transgression I M) :=
  (LinearMap.exact_iff).mpr (range_restriction_eq_ker_transgression I M).symm

/-- The composite `H¹(I, M)^{L ⧸ I} → H²(L ⧸ I, M^I) → H²(L, M)` is zero. -/
theorem inflationTwo_comp_transgression :
    (inflationTwo I M).comp (transgression I M) = 0 :=
  LinearMap.ext fun u ↦ by
    rcases u with ⟨c, hc⟩; obtain ⟨f, rfl⟩ := firstCohomologyMk_surjective K I M c
    obtain ⟨F, hFz, hF⟩ := exists_extension_d₁₂_eq_zero_of_mem_firstCohomologyInvariants I M hc
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    change inflationTwo I M (transgressionFun I M ⟨firstCohomologyMk K I M f, hc⟩) = 0
    have hinf : inflationTwoCocycle I M (descendTwoCocycle I M F hF) = d₁₂Cocycle K L M F :=
      Subtype.ext (Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
        simp only [twoCochain_val_apply, inflationTwoCocycle_apply, descendTwoCocycle_apply,
          coe_d₁₂Cocycle]))
    rw [transgressionFun_eq I M hc hFz hF, inflationTwo_mk, hinf, secondCohomologyMk_d₁₂Cocycle]

/-- **Exactness at `H²(L ⧸ I, M^I)`**: `range (transgression I M) = ker (inflationTwo I M)`. -/
theorem range_transgression_eq_ker_inflationTwo :
    LinearMap.range (transgression I M) = LinearMap.ker (inflationTwo I M) := by
  refine le_antisymm (by rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker, ← LinearMap.comp_apply,
    inflationTwo_comp_transgression, LinearMap.zero_apply]) fun v hv ↦ ?_
  obtain ⟨c, rfl⟩ := secondCohomologyMk_surjective K (L ⧸ I) ↥(I.invariants M) v
  rw [LinearMap.mem_ker, inflationTwo_mk, secondCohomologyMk_eq_zero_iff] at hv
  obtain ⟨F, hF⟩ := hv
  have hFxy : ∀ x y : L, d₁₂ K L M F x y = (c.1 (I.mkQ x) (I.mkQ y) : M) := fun x y ↦ by
    simpa [coe_d₁₂Cocycle, inflationTwoCocycle_apply] using
      congrArg (fun a : twoCocycle K L M ↦ a.1 x y) hF
  have hFxz : ∀ (x : L) (z : I), d₁₂ K L M F x z = 0 := fun x z ↦ by
    rw [hFxy x (z : L), I.mkQ_eq_zero.mpr z.2, map_zero, ZeroMemClass.coe_zero]
  let f : oneCocycle K I M :=
    ⟨F.comp I.incl.toLinearMap, (mem_oneCocycle_iff K I M).mpr fun y z ↦ by
      have h0 := hFxz (y : L) z; rw [d₁₂_apply_apply] at h0; exact (sub_eq_zero.mp h0).symm⟩
  have hf_inv : firstCohomologyMk K I M f ∈ firstCohomologyInvariants I := by
    rw [firstCohomologyMk_mem_firstCohomologyInvariants_iff]
    refine fun x ↦ ⟨F x, fun y ↦ ?_⟩
    have h0 := hFxz x y; rw [d₁₂_apply_apply] at h0
    change ⁅x, F (y : L)⁆ - F ⁅x, (y : L)⁆ = ⁅(y : L), F x⁆
    exact sub_eq_of_eq_add' (by
      have h1 := eq_add_of_sub_eq h0; rw [zero_add] at h1; exact eq_add_of_sub_eq h1)
  exact ⟨⟨firstCohomologyMk K I M f, hf_inv⟩,
    transgression_mk_eq_of_extension I M hf_inv F (fun _ ↦ rfl) c fun x y ↦ (hFxy x y).symm⟩

/-- Exactness of `H¹(I, M)^{L ⧸ I} → H²(L ⧸ I, M^I) → H²(L, M)` expressed via
`Function.Exact`. -/
theorem exact_transgression_inflationTwo :
    Function.Exact (transgression I M) (inflationTwo I M) :=
  (LinearMap.exact_iff).mpr (range_transgression_eq_ker_inflationTwo I M).symm

end FiveTerm

/-! ### 5. Non-vacuity witnesses on non-abelian Lie algebras -/

section Witnesses

open TauCeti.LieAlgebra TauCeti.LieAlgebra.AffineLine TauCeti.LieModule.Cohomology
  _root_.LieModule.Cohomology

/-- The one-dimensional dilation subalgebra `K · dilation K` inside `AffineLine K`. -/
def dilationSubalgebra (K : Type*) [CommRing K] : LieSubalgebra K (AffineLine K) where
  carrier := { u | u.2 = 0 }
  add_mem' {u v} hu hv := by change u.2 + v.2 = 0; rw [hu, hv, add_zero]
  zero_mem' := rfl
  smul_mem' c {u} hu := by change c * u.2 = 0; rw [hu, mul_zero]
  lie_mem' {u v} hu hv := by
    change u.1 * v.2 - u.2 * v.1 = 0
    rw [hu, hv, mul_zero, zero_mul, sub_self]

/-- In `AffineLine K`, the dilation subalgebra complements `translationIdeal K`, witnessing
`IsCompl I.toSubmodule S.toSubmodule` on a non-abelian Lie algebra. -/
theorem isCompl_translationIdeal_dilationSubalgebra (K : Type*) [CommRing K] :
    IsCompl (translationIdeal K).toSubmodule (dilationSubalgebra K).toSubmodule :=
  ⟨Submodule.disjoint_def.mpr fun _ h1 h2 ↦ AffineLine.ext (mem_translationIdeal.mp h1) h2,
    codisjoint_iff.mpr (eq_top_iff.mpr fun u _ ↦ Submodule.mem_sup.mpr
      ⟨((0 : K), u.2), mem_translationIdeal.mpr rfl, (u.1, (0 : K)), rfl, by ext <;> simp⟩)⟩

/-- For the adjoint representation of `AffineLine K`, the `translationIdeal K`-invariants equal
`translationIdeal K`, giving a proper nontrivial invariant submodule over any nontrivial ring. -/
theorem invariants_translationIdeal_affineLine (K : Type*) [CommRing K] :
    (translationIdeal K).invariants (AffineLine K) = translationIdeal K := by
  ext u
  rw [mem_invariants_iff, mem_translationIdeal]
  refine ⟨fun h ↦ ?_, fun hu z hz ↦ by rw [mem_translationIdeal] at hz; ext <;> simp [hu, hz]⟩
  simpa [snd_lie, neg_eq_zero] using
    congrArg Prod.snd (h (translation K) (mem_translationIdeal.mpr fst_translation))

/-- On `AffineLine K` with its translation ideal `I` and quotient module `M = AffineLine K ⧸ I`
(over any nontrivial commutative ring `K`), `inflation I M` is nonzero (and injective), while
`restriction I M ∘ inflation I M = 0`. -/
theorem exists_ne_zero_inflation_affineLine (K : Type*) [CommRing K] [Nontrivial K] :
    let I := translationIdeal K
    let M := AffineLine K ⧸ I
    ∃ c : firstCohomology K (AffineLine K ⧸ I) ↥(I.invariants M),
      c ≠ 0 ∧ inflation I M c ≠ 0 ∧ restriction I M (inflation I M c) = 0 := by
  intro I M
  have htriv : ∀ (u : AffineLine K) (m : M), ⁅u, m⁆ = 0 := fun u m ↦ by
    obtain ⟨v, rfl⟩ := I.surjective_mkQ m
    exact I.mkQ_eq_zero.mpr (mem_translationIdeal.mpr (fst_lie u v))
  let ψ : oneCocycle K (AffineLine K ⧸ I) ↥(I.invariants M) :=
    ⟨{ toFun := fun q ↦ ⟨q, fun z _ ↦ htriv z q⟩
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
      (mem_oneCocycle_iff K (AffineLine K ⧸ I) ↥(I.invariants M)).mpr fun q₁ q₂ ↦ by
        obtain ⟨u, rfl⟩ := I.surjective_mkQ q₁; obtain ⟨v, rfl⟩ := I.surjective_mkQ q₂
        apply Subtype.ext
        rw [AddSubgroupClass.coe_sub, invariants_quotient_bracket_mk,
          invariants_quotient_bracket_mk, htriv, htriv, sub_self, ← I.mkQ.map_lie]
        exact I.mkQ_eq_zero.mpr (mem_translationIdeal.mpr (fst_lie u v))⟩
  have hne : firstCohomologyMk K (AffineLine K ⧸ I) ↥(I.invariants M) ψ ≠ 0 := fun h0 ↦ by
    obtain ⟨m, hm⟩ := (firstCohomologyMk_eq_zero_iff K _ _ ψ).mp h0
    have hd := congrArg (fun u : I.invariants M ↦ (u : M))
      (LinearMap.congr_fun (congrArg Subtype.val hm) (I.mkQ (dilation K)))
    simp only [d₀₁Cocycle_coe, d₀₁_apply, invariants_quotient_bracket_mk, htriv] at hd
    have h1 := mem_translationIdeal.mp (I.mkQ_eq_zero.mp hd.symm)
    rw [fst_dilation] at h1; exact one_ne_zero h1
  exact ⟨firstCohomologyMk K (AffineLine K ⧸ I) ↥(I.invariants M) ψ, hne,
    fun h0 ↦ hne (inflation_injective I M (h0.trans (map_zero _).symm)),
    by rw [← LinearMap.comp_apply, restriction_comp_inflation, LinearMap.zero_apply]⟩

/-- On `AffineLine K` with its translation ideal `I` and module `M = ↥I` (over any nontrivial
commutative ring `K`), `restriction I M` is nonzero, witnessing nontriviality of `H¹(I, M)^{L ⧸ I}`
and the restriction map. -/
theorem exists_ne_zero_restriction_affineLine (K : Type*) [CommRing K] [Nontrivial K] :
    let I := translationIdeal K
    ∃ c : firstCohomology K (AffineLine K) ↥I, restriction I ↥I c ≠ 0 := by
  intro I
  let φ : oneCocycle K (AffineLine K) ↥I :=
    ⟨{ toFun := fun u ↦ ⟨((0 : K), u.2), mem_translationIdeal.mpr rfl⟩
       map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
       map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) },
      (mem_oneCocycle_iff K (AffineLine K) ↥I).mpr fun _ _ ↦
        Subtype.ext (by ext <;> simp; ring)⟩
  refine ⟨firstCohomologyMk K (AffineLine K) ↥I φ, fun h0 ↦ ?_⟩
  rw [Subtype.ext_iff, Submodule.coe_zero, coe_restriction_mk, firstCohomologyMk_eq_zero_iff] at h0
  obtain ⟨m, hm⟩ := h0
  have hy := congrArg (fun u : ↥I ↦ (u : AffineLine K).2) (LinearMap.congr_fun (congrArg Subtype.val
    hm) ⟨translation K, mem_translationIdeal.mpr fst_translation⟩)
  have hm1 : (m : AffineLine K).1 = 0 := mem_translationIdeal.mp m.2
  simp [φ, d₀₁Cocycle_coe, d₀₁_apply, restrictionCocycle_apply, snd_lie, hm1] at hy

private lemma exists_ne_zero_transgression_of_central {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (I : LieIdeal K L) (hcentral : ∀ (a : L) (z : I), ⁅a, (z : L)⁆ = 0)
    (hcomm : ∀ a b : L, ⁅a, b⁆ ∈ I) {x y : L} (hxy : ⁅x, y⁆ ≠ 0) :
    ∃ u : firstCohomologyInvariants (R := K) (L := L) (M := L ⧸ I) I,
      transgression I (L ⧸ I) u ≠ 0 ∧
        inflationTwo I (L ⧸ I) (transgression I (L ⧸ I) u) = 0 := by
  have htriv : ∀ (a : L) (m : L ⧸ I), ⁅a, m⁆ = 0 := fun a m ↦ by
    obtain ⟨b, rfl⟩ := I.surjective_mkQ m
    exact I.mkQ_eq_zero.mpr (hcomm a b)
  have hdual : ¬ ∀ α : Module.Dual K L, α ⁅x, y⁆ = 0 := fun h ↦
    hxy ((Module.forall_dual_apply_eq_zero_iff K ⁅x, y⁆).mp h)
  push Not at hdual; obtain ⟨α, hα⟩ := hdual
  let F : L →ₗ[K] (L ⧸ I) := α.smulRight (I.mkQ x)
  let f : oneCocycle K I (L ⧸ I) :=
    ⟨F.comp I.incl.toLinearMap, (mem_oneCocycle_iff K I (L ⧸ I)).mpr fun a b ↦ by
      change F ⁅(a : L), (b : L)⁆ = ⁅(a : L), F (b : L)⁆ - ⁅(b : L), F (a : L)⁆
      rw [hcentral (a : L) b, map_zero, htriv, htriv, sub_self]⟩
  have hf_inv : firstCohomologyMk K I (L ⧸ I) f ∈ firstCohomologyInvariants I := by
    rw [firstCohomologyMk_mem_firstCohomologyInvariants_iff]
    refine fun a ↦ ⟨0, fun z ↦ ?_⟩
    rw [lie_zero, htriv, zero_sub, neg_eq_zero]
    change F ⁅a, (z : L)⁆ = 0; rw [hcentral a z, map_zero]
  have hFxz : ∀ (a : L) (z : I), d₁₂ K L (L ⧸ I) F a z = 0 := fun a z ↦ by
    rw [d₁₂_apply_apply, htriv, htriv, sub_self, zero_sub, hcentral a z, map_zero, neg_zero]
  let u : firstCohomologyInvariants (R := K) (L := L) (M := L ⧸ I) I :=
    ⟨firstCohomologyMk K I (L ⧸ I) f, hf_inv⟩
  refine ⟨u, fun h0 ↦ ?_, ?_⟩
  swap
  · simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (inflationTwo_comp_transgression I (L ⧸ I)) u
  change transgressionFun I (L ⧸ I) ⟨firstCohomologyMk K I (L ⧸ I) f, hf_inv⟩ = 0 at h0
  rw [transgressionFun_eq I (L ⧸ I) hf_inv (fun _ ↦ rfl) hFxz,
    secondCohomologyMk_eq_zero_iff] at h0
  obtain ⟨h, hh⟩ := h0
  have hev := congrArg (fun c : twoCocycle K (L ⧸ I) ↥(I.invariants (L ⧸ I)) ↦
    (c.1 (I.mkQ x) (I.mkQ y) : L ⧸ I)) hh
  simp only [coe_d₁₂Cocycle, d₁₂_apply_apply, AddSubgroupClass.coe_sub,
    invariants_quotient_bracket_mk, htriv, sub_self, zero_sub, descendTwoCocycle_apply,
    ← I.mkQ.map_lie] at hev
  rw [I.mkQ_eq_zero.mpr (hcomm x y), map_zero, ZeroMemClass.coe_zero, neg_zero] at hev
  have hsmul : α ⁅x, y⁆ • I.mkQ x = 0 := neg_eq_zero.mp hev.symm
  have hzero : ⁅y, x⁆ = 0 :=
    hcentral y ⟨x, I.mkQ_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hα)⟩
  exact hxy (by rw [← lie_skew, hzero, neg_zero])

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Over any field `K`, for the three-dimensional Heisenberg Lie algebra `L = TauCeti.heisenberg K`,
its central ideal `I = LieAlgebra.center K L`, and the quotient `L`-module `M = L ⧸ I`, the
transgression map `H¹(I, M)^{L ⧸ I} → H²(L ⧸ I, M^I)` is nonzero while
`inflationTwo ∘ transgression = 0`. -/
theorem exists_ne_zero_transgression_heisenberg (K : Type*) [Field K] :
    ∃ u : firstCohomologyInvariants (R := K) (L := TauCeti.heisenberg K)
        (M := TauCeti.heisenberg K ⧸ LieAlgebra.center K (TauCeti.heisenberg K))
        (LieAlgebra.center K (TauCeti.heisenberg K)),
      transgression (LieAlgebra.center K (TauCeti.heisenberg K))
        (TauCeti.heisenberg K ⧸ LieAlgebra.center K (TauCeti.heisenberg K)) u ≠ 0 ∧
      inflationTwo (LieAlgebra.center K (TauCeti.heisenberg K))
        (TauCeti.heisenberg K ⧸ LieAlgebra.center K (TauCeti.heisenberg K))
        (transgression (LieAlgebra.center K (TauCeti.heisenberg K))
          (TauCeti.heisenberg K ⧸ LieAlgebra.center K (TauCeti.heisenberg K)) u) = 0 :=
  exists_ne_zero_transgression_of_central (LieAlgebra.center K (TauCeti.heisenberg K))
    (fun A z ↦ (LieModule.mem_maxTrivSubmodule K _ _ z.1).mp z.2 A)
    TauCeti.lie_mem_center_heisenberg (x := TauCeti.heisenbergX K) (y := TauCeti.heisenbergY K)
    (by rw [TauCeti.lie_heisenbergX_heisenbergY]; exact TauCeti.heisenbergZ_ne_zero)

end Witnesses

end LieIdeal
