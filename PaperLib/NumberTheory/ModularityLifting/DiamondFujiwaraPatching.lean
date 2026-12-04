module

public import PaperLib.NumberTheory.ModularityLifting.AdequateSubgroupSupply
public import PaperLib.NumberTheory.ModularityLifting.DiamondPatching.AuslanderBuchsbaumFreeness
public import PaperLib.NumberTheory.ModularityLifting.DiamondPatching.ModularityIsoDeduction
public import PaperLib.NumberTheory.ModularityLifting.DiamondPatching.PowerSeriesAugmentation
public import PaperLib.NumberTheory.ModularityLifting.DiamondPatching.UltrafilterLimit
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import Mathlib.RingTheory.MvPowerSeries.Equiv

/-!
# Diamond–Fujiwara Ultraproduct Patching and $R[1/p] \xrightarrow{\sim} \mathbb{T}[1/p]$

Under standard Lean axioms, this module synthesizes the four sub-pillars of
Diamond–Fujiwara–Taylor–Wiles–Thorne patching over `MvPowerSeries (Fin g) O`:
1. **Open patching towers**: monomial/cyclotomic open quotients and functorial `InverseLimitRing`
   actions on `InverseLimitMod`.
2. **Smooth & coinvariant freeness**: Noetherianity of `MvPowerSeries (Fin g) O`, Jacobson
   membership of `X i`, regular-local freeness, and Diamond's PID/DVR coinvariant criterion.
3. **Integral $R_\emptyset \simeq \mathbb{T}$ & Multiplicity One**: $S_\infty \simeq_{+\ast}
   R_\infty$, $(R_\infty / J) \simeq_{+\ast} \mathbb{T}$, and Hecke freeness.
4. **Framed Krull support & $R_\emptyset[1/p] \simeq \mathbb{T}[1/p]$**: nilradical Cayley–Hamilton
   descent across domain and multi-component regimes, arithmetic witnesses, and sharpness.
-/

@[expose] public section

open scoped Pointwise nonZeroDivisors

namespace NumberTheory.ModularityLifting.DiamondFujiwaraPatching

open NumberTheory.ModularityLifting
open PowerSeriesAugmentation UltrafilterLimit AuslanderBuchsbaumFreeness ModularityIsoDeduction

/-! ### 1. Open Patching Quotient Towers and Ultrafilter Stabilization over $S_\infty$ -/

section OpenTowersAndUltrafilter
section OpenQuotients
variable (O : Type*) [CommRing O] (g : ℕ) (ϖ : O)
/-- Stage-`m` monomial open quotient ring $S_\infty / \mathfrak{a}_{m+1}(\varpi)$. -/
abbrev OpenPatchingQuotient (m : ℕ) : Type _ :=
  MvPowerSeries (Fin g) O ⧸ openPatchingIdeal O g ϖ (m + 1)
/-- Transition ring homomorphism between monomial open quotients for `m ≤ m'`. -/
noncomputable def openPatchingTransitionRingHom ⦃m m' : ℕ⦄ (h : m ≤ m') :
    OpenPatchingQuotient O g ϖ m' →+* OpenPatchingQuotient O g ϖ m :=
  Ideal.Quotient.factor (openPatchingIdeal_antitone O g ϖ (Nat.add_le_add_right h 1))
@[simp] theorem openPatchingTransitionRingHom_mk {m m' : ℕ} (h : m ≤ m')
    (f : MvPowerSeries (Fin g) O) :
    openPatchingTransitionRingHom O g ϖ h (Ideal.Quotient.mk (openPatchingIdeal O g ϖ (m' + 1)) f) =
      Ideal.Quotient.mk (openPatchingIdeal O g ϖ (m + 1)) f := rfl
@[simp] theorem openPatchingTransitionRingHom_refl (m : ℕ) :
    openPatchingTransitionRingHom O g ϖ (le_refl m) = RingHom.id _ :=
  RingHom.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl
/-- Functorial composition of `openPatchingTransitionRingHom`. -/
theorem openPatchingTransitionRingHom_comp {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) :
    (openPatchingTransitionRingHom O g ϖ h₁₂).comp (openPatchingTransitionRingHom O g ϖ h₂₃) =
      openPatchingTransitionRingHom O g ϖ (h₁₂.trans h₂₃) :=
  RingHom.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl
/-- Surjectivity of `openPatchingTransitionRingHom`. -/
theorem openPatchingTransitionRingHom_surjective {m m' : ℕ} (h : m ≤ m') :
    Function.Surjective (openPatchingTransitionRingHom O g ϖ h) :=
  Ideal.Quotient.factor_surjective (openPatchingIdeal_antitone O g ϖ (Nat.add_le_add_right h 1))
/-- $S_\infty$-linear transition map on `OpenPatchingQuotient` for `m ≤ m'`. -/
noncomputable def openPatchingTransitionLinearMap ⦃m m' : ℕ⦄ (h : m ≤ m') :
    OpenPatchingQuotient O g ϖ m' →ₗ[MvPowerSeries (Fin g) O] OpenPatchingQuotient O g ϖ m :=
  Submodule.factor (openPatchingIdeal_antitone O g ϖ (Nat.add_le_add_right h 1))
@[simp] theorem openPatchingTransitionLinearMap_mk {m m' : ℕ} (h : m ≤ m')
    (f : MvPowerSeries (Fin g) O) :
    openPatchingTransitionLinearMap O g ϖ h
        (Ideal.Quotient.mk (openPatchingIdeal O g ϖ (m' + 1)) f) =
      Ideal.Quotient.mk (openPatchingIdeal O g ϖ (m + 1)) f := rfl
/-- Surjectivity of `openPatchingTransitionLinearMap`. -/
theorem openPatchingTransitionLinearMap_surjective {m m' : ℕ} (h : m ≤ m') :
    Function.Surjective (openPatchingTransitionLinearMap O g ϖ h) :=
  Submodule.factor_surjective (openPatchingIdeal_antitone O g ϖ (Nat.add_le_add_right h 1))
/-- Stage-`m` cyclotomic Diamond–Fujiwara open quotient $S_\infty / \mathfrak{b}_{p,m+1}$. -/
abbrev DiamondOpenQuotient (p m : ℕ) : Type _ :=
  MvPowerSeries (Fin g) O ⧸ diamondOpenIdeal O g ϖ p (m + 1)
/-- Transition ring homomorphism between Diamond group-ring open quotients for `m ≤ m'`. -/
noncomputable def diamondOpenTransitionRingHom (p : ℕ) ⦃m m' : ℕ⦄ (h : m ≤ m') :
    DiamondOpenQuotient O g ϖ p m' →+* DiamondOpenQuotient O g ϖ p m :=
  Ideal.Quotient.factor (diamondOpenIdeal_antitone O g ϖ p (Nat.add_le_add_right h 1))
@[simp] theorem diamondOpenTransitionRingHom_mk (p : ℕ) {m m' : ℕ} (h : m ≤ m')
    (f : MvPowerSeries (Fin g) O) :
    diamondOpenTransitionRingHom O g ϖ p h
        (Ideal.Quotient.mk (diamondOpenIdeal O g ϖ p (m' + 1)) f) =
      Ideal.Quotient.mk (diamondOpenIdeal O g ϖ p (m + 1)) f := rfl
/-- Functorial composition of `diamondOpenTransitionRingHom`. -/
theorem diamondOpenTransitionRingHom_comp (p : ℕ) {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) :
    (diamondOpenTransitionRingHom O g ϖ p h₁₂).comp (diamondOpenTransitionRingHom O g ϖ p h₂₃) =
      diamondOpenTransitionRingHom O g ϖ p (h₁₂.trans h₂₃) :=
  RingHom.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl
/-- Surjectivity of `diamondOpenTransitionRingHom`. -/
theorem diamondOpenTransitionRingHom_surjective (p : ℕ) {m m' : ℕ} (h : m ≤ m') :
    Function.Surjective (diamondOpenTransitionRingHom O g ϖ p h) :=
  Ideal.Quotient.factor_surjective (diamondOpenIdeal_antitone O g ϖ p (Nat.add_le_add_right h 1))
/-- $S_\infty$-linear transition map on `DiamondOpenQuotient` for `m ≤ m'`. -/
noncomputable def diamondOpenTransitionLinearMap (p : ℕ) ⦃m m' : ℕ⦄ (h : m ≤ m') :
    DiamondOpenQuotient O g ϖ p m' →ₗ[MvPowerSeries (Fin g) O] DiamondOpenQuotient O g ϖ p m :=
  Submodule.factor (diamondOpenIdeal_antitone O g ϖ p (Nat.add_le_add_right h 1))
@[simp] theorem diamondOpenTransitionLinearMap_mk (p : ℕ) {m m' : ℕ} (h : m ≤ m')
    (f : MvPowerSeries (Fin g) O) :
    diamondOpenTransitionLinearMap O g ϖ p h
        (Ideal.Quotient.mk (diamondOpenIdeal O g ϖ p (m' + 1)) f) =
      Ideal.Quotient.mk (diamondOpenIdeal O g ϖ p (m + 1)) f := rfl
/-- Surjectivity of `diamondOpenTransitionLinearMap`. -/
theorem diamondOpenTransitionLinearMap_surjective (p : ℕ) {m m' : ℕ} (h : m ≤ m') :
    Function.Surjective (diamondOpenTransitionLinearMap O g ϖ p h) :=
  Submodule.factor_surjective (diamondOpenIdeal_antitone O g ϖ p (Nat.add_le_add_right h 1))
end OpenQuotients
/-- When `maximalIdeal O = span {ϖ}`, `openPatchingIdeal O g ϖ 1` equals `maximalIdeal S_∞`. -/
theorem openPatchingIdeal_one_eq_maximalIdeal (O : Type*) [CommRing O] [IsLocalRing O] (g : ℕ)
    {ϖ : O} (hmax : IsLocalRing.maximalIdeal O = Ideal.span {ϖ}) :
    openPatchingIdeal O g ϖ 1 = IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O) := by
  rw [openPatchingIdeal_one, maximalIdeal_eq_aug_sup_map_C, hmax, Ideal.map_span,
    Set.image_singleton, sup_comm]
/-- Stage-$0$ residue equivalence `OpenPatchingQuotient O g ϖ 0 ≃+* (O ⧸ maximalIdeal O)`. -/
noncomputable def openPatchingStageZeroEquiv (O : Type*) [CommRing O] [IsLocalRing O] (g : ℕ)
    {ϖ : O} (hmax : IsLocalRing.maximalIdeal O = Ideal.span {ϖ}) :
    OpenPatchingQuotient O g ϖ 0 ≃+* (O ⧸ IsLocalRing.maximalIdeal O) :=
  (Ideal.quotEquivOfEq (openPatchingIdeal_one_eq_maximalIdeal O g hmax)).trans
    (quotMaximalIdealEquiv O g)
@[simp] theorem openPatchingStageZeroEquiv_mk (O : Type*) [CommRing O] [IsLocalRing O] (g : ℕ)
    {ϖ : O} (hmax : IsLocalRing.maximalIdeal O = Ideal.span {ϖ}) (f : MvPowerSeries (Fin g) O) :
    openPatchingStageZeroEquiv O g hmax (Ideal.Quotient.mk (openPatchingIdeal O g ϖ 1) f) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) (MvPowerSeries.constantCoeff f) := rfl
@[simp] theorem openPatchingStageZeroEquiv_symm_mk (O : Type*) [CommRing O] [IsLocalRing O] (g : ℕ)
    {ϖ : O} (hmax : IsLocalRing.maximalIdeal O = Ideal.span {ϖ}) (r : O) :
    (openPatchingStageZeroEquiv O g hmax).symm (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) r) =
      Ideal.Quotient.mk (openPatchingIdeal O g ϖ 1) (MvPowerSeries.C r) := by
  apply (openPatchingStageZeroEquiv O g hmax).injective
  rw [RingEquiv.apply_symm_apply, openPatchingStageZeroEquiv_mk, MvPowerSeries.constantCoeff_C]
/-- Canonical cone lift `diamondVarsRing O g →+* InverseLimitRing ρ`. -/
noncomputable def powerSeriesToPatchedRing {O : Type*} [CommRing O] {g : ℕ} {R : ℕ → Type*}
    [∀ m, Ring (R m)] (ρ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → R m' →+* R m)
    (σ : ∀ m : ℕ, diamondVarsRing O g →+* R m)
    (hσ : ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), (ρ h).comp (σ m') = σ m) :
    diamondVarsRing O g →+* InverseLimitRing ρ :=
  ringLimitLift ρ σ hσ
/-- Level-`m` projection of `powerSeriesToPatchedRing`. -/
theorem ringLimitProj_powerSeriesToPatchedRing {O : Type*} [CommRing O] {g : ℕ}
    {R : ℕ → Type*} [∀ m, Ring (R m)] (ρ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → R m' →+* R m)
    (σ : ∀ m : ℕ, diamondVarsRing O g →+* R m)
    (hσ : ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), (ρ h).comp (σ m') = σ m) (f : diamondVarsRing O g) (m : ℕ) :
    ringLimitProj ρ m (powerSeriesToPatchedRing ρ σ hσ f) = σ m f := rfl

section PatchedModuleTower

variable {O : Type*} [CommRing O] {g : ℕ} {M : ℕ → Type*} [∀ m, AddCommMonoid (M m)]
  [∀ m, Module (diamondVarsRing O g) (M m)] [∀ m, Finite (M m)]

/-- Surjectivity of every level-`m` projection on a patched $S_\infty$-module tower. -/
theorem surjective_powerSeries_limitProj
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[diamondVarsRing O g] M m)
    (h_comp : ∀ ⦃m₁ m₂ m₃ : ℕ⦄ (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃),
      (π h₁₂).comp (π h₂₃) = π (h₁₂.trans h₂₃))
    (hsurj : ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), Function.Surjective (π h)) (m : ℕ) :
    Function.Surjective (limitProj π m) :=
  surjective_limitProj_of_surjective_transitions π h_comp hsurj m

/-- Stage-$0$ specialization surjectivity `limitProj π 0` on patched $S_\infty$-modules. -/
theorem surjective_powerSeries_limitProj_zero
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[diamondVarsRing O g] M m)
    (h_comp : ∀ ⦃m₁ m₂ m₃ : ℕ⦄ (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃),
      (π h₁₂).comp (π h₂₃) = π (h₁₂.trans h₂₃))
    (hsurj : ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), Function.Surjective (π h)) :
    Function.Surjective (limitProj π 0) :=
  surjective_powerSeries_limitProj π h_comp hsurj 0

/-- **Ultrafilter Patching of Compatible Stage-$N$ Taylor–Wiles Quotient Approximations**. -/
theorem exists_patched_section_of_tw_approximations (U : Ultrafilter ℕ)
    (hU : IsNonPrincipalUltrafilter U)
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[diamondVarsRing O g] M m) (x : ℕ → ∀ m : ℕ, M m)
    (hcompat : ∀ ⦃N m m' : ℕ⦄ (h : m ≤ m'), m' ≤ N → π h (x N m') = x N m) {v₀ : M 0} (hv₀ : v₀ ≠ 0)
    (hbase : ∃ N₀ : ℕ, ∀ N ≥ N₀, x N 0 = v₀) :
    (∃ x_inf : InverseLimitMod π,
      (∀ m : ℕ, limitProj π m x_inf = ultrafilterStabilize U (fun N ↦ x N m)) ∧
      limitProj π 0 x_inf = v₀ ∧ x_inf ≠ 0) ∧ Nontrivial (InverseLimitMod π) := by
  let x_inf := ultrafilterSection U hU π x hcompat
  have hzero : limitProj π 0 x_inf = v₀ :=
    limitProj_zero_ultrafilterSection_of_atTop U hU π x hcompat hbase
  have hne : x_inf ≠ 0 := fun h0 ↦ hv₀ (by rw [← hzero, h0, map_zero])
  exact ⟨⟨x_inf, fun m ↦ limitProj_ultrafilterSection U hU π x hcompat m, hzero, hne⟩,
    nontrivial_inverseLimitMod_of_base_approximations π x hcompat hv₀ hbase⟩

/-- Hyperfilter specialization of `exists_patched_section_of_tw_approximations`. -/
theorem hyperfilter_patched_section_zero_and_nontrivial
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[diamondVarsRing O g] M m) (x : ℕ → ∀ m : ℕ, M m)
    (hcompat : ∀ ⦃N m m' : ℕ⦄ (h : m ≤ m'), m' ≤ N → π h (x N m') = x N m)
    {v₀ : M 0} (hv₀ : v₀ ≠ 0) (hbase : ∃ N₀ : ℕ, ∀ N ≥ N₀, x N 0 = v₀) :
    limitProj π 0 (ultrafilterSection (Filter.hyperfilter ℕ) isNonPrincipalUltrafilter_hyperfilter
        π x hcompat) = v₀ ∧ Nontrivial (InverseLimitMod π) :=
  ⟨limitProj_zero_ultrafilterSection_of_atTop (Filter.hyperfilter ℕ)
      isNonPrincipalUltrafilter_hyperfilter π x hcompat hbase,
    nontrivial_inverseLimitMod_of_base_approximations π x hcompat hv₀ hbase⟩

end PatchedModuleTower

/-- Stage-`N` pullback of a bilinear module action `α` along stage-`N` ring maps `φ`. -/
def patchedPullbackAction {R₁ R₂ M : ℕ → Type*} (φ : ℕ → ∀ m : ℕ, R₁ m → R₂ m)
    (α : ℕ → ∀ m : ℕ, R₂ m → M m → M m) (N m : ℕ) (r : R₁ m) (v : M m) : M m :=
  α N m (φ N m r) v

@[simp] theorem patchedPullbackAction_apply {R₁ R₂ M : ℕ → Type*} (φ : ℕ → ∀ m : ℕ, R₁ m → R₂ m)
    (α : ℕ → ∀ m : ℕ, R₂ m → M m → M m) (N m : ℕ) (r : R₁ m) (v : M m) :
    patchedPullbackAction φ α N m r v = α N m (φ N m r) v := rfl

/-- **Functoriality of Ultrafilter-Patched $R_\infty$-Actions**. -/
theorem patchedEndRingHom_comp_patchedRingHom (U : Ultrafilter ℕ)
    (hU : IsNonPrincipalUltrafilter U) {S : Type*} [Semiring S] {R₁ R₂ M : ℕ → Type*}
    [∀ m, Ring (R₁ m)] [∀ m, Ring (R₂ m)] [∀ m, AddCommGroup (M m)] [∀ m, Module S (M m)]
    [∀ m, Finite (R₁ m)] [∀ m, Finite (R₂ m)] [∀ m, Finite (M m)]
    (ρ₁ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → R₁ m' →+* R₁ m) (ρ₂ : ∀ ⦃m m' : ℕ⦄, m ≤ m' → R₂ m' →+* R₂ m)
    (π : ∀ ⦃m m' : ℕ⦄, m ≤ m' → M m' →ₗ[S] M m) (φ : ℕ → ∀ m : ℕ, R₁ m → R₂ m)
    (hφ_one : ∀ ⦃N m : ℕ⦄, m ≤ N → φ N m 1 = 1)
    (hφ_mul : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ a b : R₁ m, φ N m (a * b) = φ N m a * φ N m b)
    (hφ_zero : ∀ ⦃N m : ℕ⦄, m ≤ N → φ N m 0 = 0)
    (hφ_add : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ a b : R₁ m, φ N m (a + b) = φ N m a + φ N m b)
    (hφ_comm : ∀ ⦃N m m' : ℕ⦄ (h : m ≤ m'), m' ≤ N → ∀ r' : R₁ m',
      ρ₂ h (φ N m' r') = φ N m (ρ₁ h r')) (α : ℕ → ∀ m : ℕ, R₂ m → M m → M m)
    (hα_one : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ v : M m, α N m 1 v = v)
    (hα_mul : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ (r₁ r₂ : R₂ m) (v : M m),
      α N m (r₁ * r₂) v = α N m r₁ (α N m r₂ v))
    (hα_add_l : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ (r₁ r₂ : R₂ m) (v : M m),
      α N m (r₁ + r₂) v = α N m r₁ v + α N m r₂ v)
    (hα_add_r : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ (r : R₂ m) (v₁ v₂ : M m),
      α N m r (v₁ + v₂) = α N m r v₁ + α N m r v₂)
    (hα_smul : ∀ ⦃N m : ℕ⦄, m ≤ N → ∀ (s : S) (r : R₂ m) (v : M m), α N m r (s • v) = s • α N m r v)
    (hα_compat : ∀ ⦃N m m' : ℕ⦄ (h : m ≤ m'), m' ≤ N → ∀ (r' : R₂ m') (v' : M m'),
      π h (α N m' r' v') = α N m (ρ₂ h r') (π h v')) :
    (ultrafilterPatchedEndRingHom U hU ρ₂ π α
        hα_one hα_mul hα_add_l hα_add_r hα_smul hα_compat).comp
      (ultrafilterPatchedRingHom U hU ρ₁ ρ₂ φ hφ_one hφ_mul hφ_zero hφ_add hφ_comm) =
      ultrafilterPatchedEndRingHom U hU ρ₁ π (patchedPullbackAction φ α)
        (fun _ _ hm v ↦ by rw [patchedPullbackAction_apply, hφ_one hm, hα_one hm])
        (fun _ _ hm a b v ↦ (congrArg (α _ _ · v) (hφ_mul hm a b)).trans (hα_mul hm _ _ v))
        (fun _ _ hm a b v ↦ (congrArg (α _ _ · v) (hφ_add hm a b)).trans (hα_add_l hm _ _ v))
        (fun _ _ hm a v₁ v₂ ↦ hα_add_r hm (φ _ _ a) v₁ v₂)
        (fun _ _ hm s a v ↦ hα_smul hm s (φ _ _ a) v)
        (fun _ _ _ h hm' r' v' ↦
          (hα_compat h hm' _ v').trans (congrArg (α _ _ · (π h v')) (hφ_comm h hm' r'))) :=
  RingHom.ext fun r₁ ↦ LinearMap.ext fun x ↦ InverseLimitMod.ext fun m ↦ by
    have hlhs := limitProj_ultrafilterPatchedEndRingHom U hU α
      hα_one hα_mul hα_add_l hα_add_r hα_smul hα_compat
      (ultrafilterPatchedRingHom U hU ρ₁ ρ₂ φ hφ_one hφ_mul hφ_zero hφ_add hφ_comm r₁) x m
    have hrhs := limitProj_ultrafilterPatchedEndRingHom U hU (patchedPullbackAction φ α)
      (fun _ _ hm v ↦ by rw [patchedPullbackAction_apply, hφ_one hm, hα_one hm])
      (fun _ _ hm a b v ↦ (congrArg (α _ _ · v) (hφ_mul hm a b)).trans (hα_mul hm _ _ v))
      (fun _ _ hm a b v ↦ (congrArg (α _ _ · v) (hφ_add hm a b)).trans (hα_add_l hm _ _ v))
      (fun _ _ hm a v₁ v₂ ↦ hα_add_r hm (φ _ _ a) v₁ v₂)
      (fun _ _ hm s a v ↦ hα_smul hm s (φ _ _ a) v)
      (fun _ _ _ h hm' r' v' ↦ (hα_compat h hm' _ v').trans
        (congrArg (α _ _ · (π h v')) (hφ_comm h hm' r'))) r₁ x m
    have hproj := ringLimitProj_ultrafilterPatchedRingHom U hU φ
      hφ_one hφ_mul hφ_zero hφ_add hφ_comm r₁ m
    have hmid : ultrafilterStabilizeAction U α m (ringLimitProj ρ₂ m
        (ultrafilterPatchedRingHom U hU ρ₁ ρ₂ φ hφ_one hφ_mul hφ_zero hφ_add hφ_comm r₁)) (x m) =
        ultrafilterStabilizeAction U (patchedPullbackAction φ α) m (r₁ m) (x m) := by
      rw [hproj, ultrafilterStabilizeAction_apply, ultrafilterStabilizeAction_apply]
      have hcur := ultrafilterStabilize_comp₂ U
        (fun (F : R₂ m → M m → M m) (c : R₂ m) ↦ F c (x m)) (fun N ↦ α N m) (fun N ↦ φ N m (r₁ m))
      have houter := ultrafilterStabilize_comp U
        (fun F : R₂ m → M m → M m ↦ F (ultrafilterStabilize U (fun N ↦ φ N m (r₁ m))) (x m))
        (fun N ↦ α N m)
      dsimp only [Function.comp_def] at hcur houter
      exact houter.trans hcur.symm
    exact hlhs.trans (hmid.trans hrhs.symm)

end OpenTowersAndUltrafilter

/-! ### 2. Power-Series Noetherianity, Smooth Auslander–Buchsbaum Freeness, and DVR Coinvariants -/

section PowerSeriesAuslanderBuchsbaum
/-- **Multivariate Formal Power-Series Hilbert–Cohen Noetherianity Theorem**. -/
theorem isNoetherianRing_mvPowerSeries_fin (O : Type*) [CommRing O] [IsNoetherianRing O]
    (g : ℕ) : IsNoetherianRing (MvPowerSeries (Fin g) O) := by
  induction g with
  | zero => exact isNoetherianRing_of_ringEquiv O (finZeroRingEquiv O).symm
  | succ g ih =>
    have _ : IsNoetherianRing (MvPowerSeries (Fin g) O) := ih
    exact isNoetherianRing_of_ringEquiv (PowerSeries (MvPowerSeries (Fin g) O))
      (MvPowerSeries.finSuccEquiv O g).symm.toRingEquiv
attribute [local instance] isNoetherianRing_mvPowerSeries_fin
/-- Over any commutative ring `O`, every coordinate variable `X i` lies in `Ring.jacobson`. -/
theorem X_mem_jacobson_mvPowerSeries (O : Type*) [CommRing O] {g : ℕ} (i : Fin g) :
    (MvPowerSeries.X i : MvPowerSeries (Fin g) O) ∈ Ring.jacobson (MvPowerSeries (Fin g) O) := by
  rw [Ring.mem_jacobson_iff]
  intro y
  rw [isUnit_iff_augmentationHom, map_add, map_mul, augmentationHom_X, zero_mul, zero_add, map_one]
  exact isUnit_one
/-- Every element of `coordVarList O g` belongs to `Ring.jacobson (MvPowerSeries (Fin g) O)`. -/
theorem mem_jacobson_of_mem_coordVarList (O : Type*) [CommRing O] {g : ℕ}
    {f : MvPowerSeries (Fin g) O} (hf : f ∈ coordVarList O g) :
    f ∈ Ring.jacobson (MvPowerSeries (Fin g) O) := by
  obtain ⟨i, rfl⟩ := mem_coordVarList_iff.mp hf
  exact X_mem_jacobson_mvPowerSeries O i
/-- Over any commutative ring `O`, `augmentationIdeal O g` lies in `Ring.jacobson`. -/
theorem augmentationIdeal_le_jacobson_mvPowerSeries (O : Type*) [CommRing O] (g : ℕ) :
    augmentationIdeal O g ≤ Ring.jacobson (MvPowerSeries (Fin g) O) := by
  rw [augmentationIdeal_eq_ofList_X, Ideal.span_le]
  exact fun _ hf ↦ mem_jacobson_of_mem_coordVarList O hf
/-- Krull dimension formula `ringKrullDim (MvPowerSeries (Fin g) O) = g + os.length`. -/
theorem ringKrullDim_mvPowerSeries_of_maximalIdeal_eq_ofList (O : Type*) [CommRing O]
    [IsLocalRing O] [IsNoetherianRing O] (g : ℕ) {os : List O}
    (hmax : IsLocalRing.maximalIdeal O = Ideal.ofList os)
    (hreg : RingTheory.Sequence.IsRegular O os) :
    ringKrullDim (MvPowerSeries (Fin g) O) = ((g + os.length : ℕ) : WithBot ℕ∞) := by
  have hdim := ringKrullDim_eq_length_of_maximalIdeal_eq_ofList_of_isRegular
    (maximalIdeal_eq_ofList_coord_append O g hmax) (isRegular_coordVarList_append_map_C O g hreg)
  rwa [length_coordVarList_append_map_C] at hdim
section DVRBase
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
/-- Over a DVR `O`, any irreducible uniformizer `ϖ` generates `maximalIdeal O` as `[ϖ]`. -/
theorem maximalIdeal_dvr_eq_ofList_uniformizer {ϖ : O} (hϖ : Irreducible ϖ) :
    IsLocalRing.maximalIdeal O = Ideal.ofList [ϖ] :=
  hϖ.maximalIdeal_eq.trans (Ideal.ofList_singleton ϖ).symm
/-- Over a DVR `O`, `[ϖ]` is an `O`-regular sequence for every uniformizer `ϖ`. -/
theorem isRegular_dvr_singleton_uniformizer {ϖ : O} (hϖ : Irreducible ϖ) :
    RingTheory.Sequence.IsRegular O [ϖ] := by
  have hw := (RingTheory.Sequence.isWeaklyRegular_singleton_iff O ϖ).mpr
    (mul_right_injective₀ hϖ.ne_zero)
  refine (isRegular_iff_isWeaklyRegular_of_nontrivial (fun x hx ↦ ?_)).mpr hw
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, maximalIdeal_dvr_eq_ofList_uniformizer hϖ]
  exact Ideal.subset_span hx
/-- Over a DVR `O`, `maximalIdeal S_∞` is generated by `coordVarList O g ++ [C ϖ]`. -/
theorem maximalIdeal_mvPowerSeries_dvr_eq_ofList (g : ℕ) {ϖ : O} (hϖ : Irreducible ϖ) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) O) =
      Ideal.ofList (coordVarList O g ++ [MvPowerSeries.C ϖ]) :=
  maximalIdeal_eq_ofList_coord_append O g (maximalIdeal_dvr_eq_ofList_uniformizer hϖ)
end DVRBase
/-- Over an integral domain `O`, `coordVarList O g ++ [C ϖ]` is regular for irreducible `ϖ`. -/
theorem isRegular_mvPowerSeries_dvr_uniformizer {O : Type*} [CommRing O] [IsDomain O] (g : ℕ)
    {ϖ : O} (hϖ : Irreducible ϖ) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin g) O)
      (coordVarList O g ++ [MvPowerSeries.C ϖ]) :=
  isRegular_coord_append_singleton_C O g hϖ.ne_zero hϖ.not_isUnit
/-- Over any DVR `O`, `MvPowerSeries (Fin g) O` has Krull dimension `g + 1`. -/
theorem ringKrullDim_mvPowerSeries_dvr (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (g : ℕ) :
    ringKrullDim (MvPowerSeries (Fin g) O) = ((g + 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  exact ringKrullDim_mvPowerSeries_of_maximalIdeal_eq_ofList O g
    (maximalIdeal_dvr_eq_ofList_uniformizer hϖ) (isRegular_dvr_singleton_uniformizer hϖ)
section SmoothLocalAB
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {g : ℕ} {M_inf : Type*}
  [AddCommGroup M_inf] [Module (MvPowerSeries (Fin g) O) M_inf]
  [Module.Finite (MvPowerSeries (Fin g) O) M_inf]
/-- **Diamond–Fujiwara Smooth Power-Series Auslander–Buchsbaum Freeness**. -/
theorem free_mvPowerSeries_of_maximalIdeal_eq_ofList {os : List O}
    (hmax : IsLocalRing.maximalIdeal O = Ideal.ofList os)
    (hr : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g ++ os.map MvPowerSeries.C)) :
    Module.Free (MvPowerSeries (Fin g) O) M_inf :=
  free_of_maximalIdeal_eq_ofList_of_isWeaklyRegular
    (maximalIdeal_eq_ofList_coord_append O g hmax) hr
/-- Projective dimension `0` under smooth power-series Auslander–Buchsbaum hypotheses. -/
theorem projectiveDimension_mvPowerSeries_eq_zero [Nontrivial M_inf] {os : List O}
    (hmax : IsLocalRing.maximalIdeal O = Ideal.ofList os)
    (hr : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g ++ os.map MvPowerSeries.C)) :
    CategoryTheory.projectiveDimension (ModuleCat.of (MvPowerSeries (Fin g) O) M_inf) = 0 :=
  projectiveDimension_eq_zero_of_maximalIdeal_eq_ofList_of_isWeaklyRegular
    (maximalIdeal_eq_ofList_coord_append O g hmax) hr
/-- Triviality of `(⊤ : Submodule _ M_inf).annihilator` and `Module.annihilator`. -/
theorem annihilator_mvPowerSeries_eq_bot [Nontrivial M_inf] {os : List O}
    (hmax : IsLocalRing.maximalIdeal O = Ideal.ofList os)
    (hr : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g ++ os.map MvPowerSeries.C)) :
    (⊤ : Submodule (MvPowerSeries (Fin g) O) M_inf).annihilator = ⊥ ∧
      Module.annihilator (MvPowerSeries (Fin g) O) M_inf = ⊥ := by
  have hann := annihilator_eq_bot_of_maximalIdeal_eq_ofList_of_isWeaklyRegular
    (maximalIdeal_eq_ofList_coord_append O g hmax) hr
  exact ⟨Submodule.annihilator_top.trans hann, hann⟩
/-- Support Krull dimension `g + os.length` under smooth Auslander–Buchsbaum hypotheses. -/
theorem supportDim_mvPowerSeries_eq_add_length [Nontrivial M_inf] {os : List O}
    (hmax : IsLocalRing.maximalIdeal O = Ideal.ofList os)
    (hr : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g ++ os.map MvPowerSeries.C)) :
    Module.supportDim (MvPowerSeries (Fin g) O) M_inf = ((g + os.length : ℕ) : WithBot ℕ∞) := by
  have hsupp := supportDim_eq_length_of_maximalIdeal_eq_ofList_of_isWeaklyRegular
    (maximalIdeal_eq_ofList_coord_append O g hmax) hr
  rwa [length_coordVarList_append_map_C] at hsupp
/-- Synthesized Auslander–Buchsbaum theorem over `MvPowerSeries (Fin g) O`. -/
theorem smooth_auslander_buchsbaum_mvPowerSeries [Nontrivial M_inf] {os : List O}
    (hmax : IsLocalRing.maximalIdeal O = Ideal.ofList os)
    (hr : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g ++ os.map MvPowerSeries.C)) :
    Module.Free (MvPowerSeries (Fin g) O) M_inf ∧
      CategoryTheory.projectiveDimension (ModuleCat.of (MvPowerSeries (Fin g) O) M_inf) = 0 ∧
      (⊤ : Submodule (MvPowerSeries (Fin g) O) M_inf).annihilator = ⊥ ∧
      Module.annihilator (MvPowerSeries (Fin g) O) M_inf = ⊥ ∧
      Module.supportDim (MvPowerSeries (Fin g) O) M_inf = ((g + os.length : ℕ) : WithBot ℕ∞) := by
  obtain ⟨htop, hmod⟩ := annihilator_mvPowerSeries_eq_bot hmax hr
  exact ⟨free_mvPowerSeries_of_maximalIdeal_eq_ofList hmax hr,
    projectiveDimension_mvPowerSeries_eq_zero hmax hr, htop, hmod,
    supportDim_mvPowerSeries_eq_add_length hmax hr⟩
end SmoothLocalAB

section SmoothDVR

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {g : ℕ} {M_inf : Type*}
  [AddCommGroup M_inf] [Module (MvPowerSeries (Fin g) O) M_inf]
  [Module.Finite (MvPowerSeries (Fin g) O) M_inf]

/-- **DVR Smooth Power-Series Freeness** along an irreducible uniformizer `ϖ : O`. -/
theorem free_mvPowerSeries_dvr_of_isWeaklyRegular {ϖ : O} (hϖ : Irreducible ϖ)
    (hreg : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g ++ [MvPowerSeries.C ϖ])) :
    Module.Free (MvPowerSeries (Fin g) O) M_inf :=
  free_mvPowerSeries_of_maximalIdeal_eq_ofList (maximalIdeal_dvr_eq_ofList_uniformizer hϖ) hreg

/-- Variant of `free_mvPowerSeries_dvr_of_isWeaklyRegular` under `maximalIdeal O = span {ϖ}`. -/
theorem free_mvPowerSeries_dvr_of_maximalIdeal_eq_span {ϖ : O}
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span {ϖ})
    (hreg : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g ++ [MvPowerSeries.C ϖ])) :
    Module.Free (MvPowerSeries (Fin g) O) M_inf :=
  free_mvPowerSeries_dvr_of_isWeaklyRegular
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mpr hmax) hreg

/-- Complete DVR Auslander–Buchsbaum theorem over `MvPowerSeries (Fin g) O`. -/
theorem smooth_auslander_buchsbaum_mvPowerSeries_dvr [Nontrivial M_inf] {ϖ : O} (hϖ : Irreducible ϖ)
    (hreg : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g ++ [MvPowerSeries.C ϖ])) :
    Module.Free (MvPowerSeries (Fin g) O) M_inf ∧
      CategoryTheory.projectiveDimension (ModuleCat.of (MvPowerSeries (Fin g) O) M_inf) = 0 ∧
      (⊤ : Submodule (MvPowerSeries (Fin g) O) M_inf).annihilator = ⊥ ∧
      Module.annihilator (MvPowerSeries (Fin g) O) M_inf = ⊥ ∧
      Module.supportDim (MvPowerSeries (Fin g) O) M_inf = ((g + 1 : ℕ) : WithBot ℕ∞) :=
  smooth_auslander_buchsbaum_mvPowerSeries (maximalIdeal_dvr_eq_ofList_uniformizer hϖ) hreg

end SmoothDVR

section PIDCoinvariants

variable {O : Type*} [CommRing O] [IsDomain O] {g : ℕ} {M_inf : Type*} [AddCommGroup M_inf]
  [Module O M_inf] [Module (MvPowerSeries (Fin g) O) M_inf]
  [IsScalarTower O (MvPowerSeries (Fin g) O) M_inf]

/-- Transporting `O`-torsion-freeness of augmentation coinvariants along `quotOfListCoordEquiv`. -/
theorem isTorsionFree_coordQuotient_of_isTorsionFree_base
    [Module.IsTorsionFree O (Coinvariants (augmentationIdeal O g) M_inf)] :
    Module.IsTorsionFree (MvPowerSeries (Fin g) O ⧸ Ideal.ofList (coordVarList O g))
      (M_inf ⧸ (Ideal.ofList (coordVarList O g) •
        (⊤ : Submodule (MvPowerSeries (Fin g) O) M_inf))) := by
  let I := Ideal.ofList (coordVarList O g)
  let I_aug := augmentationIdeal O g
  have hI_eq : I_aug = I := augmentationIdeal_eq_ofList_X O g
  let eR : (MvPowerSeries (Fin g) O ⧸ I) ≃+* O := quotOfListCoordEquiv O g
  have _ : IsDomain (MvPowerSeries (Fin g) O ⧸ I) := eR.toMulEquiv.isDomain
  refine ⟨fun {q} hq ↦ ?_⟩
  let r : O := eR q
  have hr_ne : r ≠ 0 := fun hr0 ↦
    (isRegular_iff_ne_zero.mp hq) (eR.injective (hr0.trans (map_zero eR).symm))
  have htfO : IsSMulRegular (M_inf ⧸ (I_aug • (⊤ : Submodule (MvPowerSeries (Fin g) O) M_inf))) r :=
    Module.IsTorsionFree.isSMulRegular (isRegular_iff_ne_zero.mpr hr_ne)
  have hq_eq : q = Ideal.Quotient.mk I (MvPowerSeries.C r) := by
    have hsymm := eR.symm_apply_apply q
    rw [quotOfListCoordEquiv_symm_apply] at hsymm
    exact hsymm.symm
  intro x y hxy
  obtain ⟨m₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨m₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  dsimp only at hxy
  rw [hq_eq] at hxy
  have hsmul (m : M_inf) : Ideal.Quotient.mk I (MvPowerSeries.C r) •
      Submodule.Quotient.mk (p := I • (⊤ : Submodule (MvPowerSeries (Fin g) O) M_inf)) m =
      Submodule.Quotient.mk (p := I • (⊤ : Submodule (MvPowerSeries (Fin g) O) M_inf)) (r • m) :=
    congrArg Submodule.Quotient.mk (algebraMap_smul (MvPowerSeries (Fin g) O) r m)
  rw [hsmul m₁, hsmul m₂, Submodule.Quotient.eq, ← smul_sub, ← hI_eq] at hxy
  have haug_eq :
      r • Submodule.Quotient.mk (p := I_aug • (⊤ : Submodule (MvPowerSeries (Fin g) O) M_inf)) m₁ =
        r • Submodule.Quotient.mk
          (p := I_aug • (⊤ : Submodule (MvPowerSeries (Fin g) O) M_inf)) m₂ := by
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      ← smul_sub]
    exact hxy
  have hmk_eq := htfO haug_eq
  rw [Submodule.Quotient.eq, hI_eq] at hmk_eq
  rw [Submodule.Quotient.eq]
  exact hmk_eq

/-- **Diamond's PID Coinvariant Torsion-Freeness Criterion** (Diamond 1997, Theorem 2.1). -/
theorem free_mvPowerSeries_of_pid_torsionFree_coinvariants [IsPrincipalIdealRing O]
    [Module.Finite (MvPowerSeries (Fin g) O) M_inf]
    (hreg : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g))
    [Module.IsTorsionFree O (Coinvariants (augmentationIdeal O g) M_inf)] :
    Module.Free (MvPowerSeries (Fin g) O) M_inf := by
  have _ := isTorsionFree_coordQuotient_of_isTorsionFree_base (O := O) (g := g) (M_inf := M_inf)
  exact free_of_ringEquiv_pid_torsionFree_coinvariants
    (fun _ hf ↦ mem_jacobson_of_mem_coordVarList O hf) hreg (quotOfListCoordEquiv O g)

/-- **DVR Coinvariant Torsion-Freeness Criterion**. -/
theorem free_mvPowerSeries_of_dvr_torsionFree_coinvariants [IsDiscreteValuationRing O]
    [Module.Finite (MvPowerSeries (Fin g) O) M_inf]
    (hreg : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g))
    [Module.IsTorsionFree O (Coinvariants (augmentationIdeal O g) M_inf)] :
    Module.Free (MvPowerSeries (Fin g) O) M_inf :=
  free_mvPowerSeries_of_pid_torsionFree_coinvariants hreg

/-- Faithfulness corollary of `free_mvPowerSeries_of_pid_torsionFree_coinvariants`. -/
theorem annihilator_mvPowerSeries_of_pid_torsionFree_coinvariants [IsPrincipalIdealRing O]
    [Nontrivial M_inf] [Module.Finite (MvPowerSeries (Fin g) O) M_inf]
    (hreg : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g))
    [Module.IsTorsionFree O (Coinvariants (augmentationIdeal O g) M_inf)] :
    (⊤ : Submodule (MvPowerSeries (Fin g) O) M_inf).annihilator = ⊥ ∧
      Module.annihilator (MvPowerSeries (Fin g) O) M_inf = ⊥ := by
  have _ := free_mvPowerSeries_of_pid_torsionFree_coinvariants hreg
  have hann := AuslanderBuchsbaumFreeness.annihilator_eq_bot_of_free_nontrivial
    (S := MvPowerSeries (Fin g) O) (M := M_inf)
  exact ⟨Submodule.annihilator_top.trans hann, hann⟩

end PIDCoinvariants

end PowerSeriesAuslanderBuchsbaum

/-! ### 3. Unified Integral $R_\emptyset \xrightarrow{\sim} \mathbb{T}$ & Multiplicity One -/

section UnifiedIntegralModularity

/-- Pushed-forward augmentation ideal cutting out $R_\emptyset = R_\infty / J$ from $R_\infty$. -/
noncomputable def patchedAugmentationIdeal (O : Type*) [CommRing O] (g : ℕ) (R_inf : Type*)
    [CommRing R_inf] [Algebra (MvPowerSeries (Fin g) O) R_inf] : Ideal R_inf :=
  Ideal.map (algebraMap (MvPowerSeries (Fin g) O) R_inf) (augmentationIdeal O g)

/-- Image membership in `patchedAugmentationIdeal`. -/
theorem mem_patchedAugmentationIdeal_algebraMap {O : Type*} [CommRing O] {g : ℕ} {R_inf : Type*}
    [CommRing R_inf] [Algebra (MvPowerSeries (Fin g) O) R_inf] {f : MvPowerSeries (Fin g) O}
    (hf : f ∈ augmentationIdeal O g) :
    algebraMap (MvPowerSeries (Fin g) O) R_inf f ∈ patchedAugmentationIdeal O g R_inf :=
  Ideal.mem_map_of_mem (algebraMap (MvPowerSeries (Fin g) O) R_inf) hf

/-- Properness (`≠ ⊤`) of `patchedAugmentationIdeal O g R_inf` under smooth patching. -/
theorem patchedAugmentationIdeal_ne_top_of_free {O : Type*} [CommRing O] [Nontrivial O] {g : ℕ}
    {R_inf M_inf : Type*} [CommRing R_inf] [Algebra (MvPowerSeries (Fin g) O) R_inf]
    [AddCommGroup M_inf] [Module (MvPowerSeries (Fin g) O) M_inf] [Module R_inf M_inf]
    [IsScalarTower (MvPowerSeries (Fin g) O) R_inf M_inf]
    [Module.Free (MvPowerSeries (Fin g) O) M_inf] [Nontrivial M_inf]
    (h_surj : Function.Surjective (algebraMap (MvPowerSeries (Fin g) O) R_inf)) :
    patchedAugmentationIdeal O g R_inf ≠ ⊤ := by
  let e : MvPowerSeries (Fin g) O ≃+* R_inf := patchedRingEquiv (M_inf := M_inf) h_surj
  let augR : R_inf →+* O := (augmentationHom O g).comp e.symm.toRingHom
  have hle : patchedAugmentationIdeal O g R_inf ≤ RingHom.ker augR := by
    change Ideal.map _ _ ≤ RingHom.ker augR
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change augmentationHom O g (e.symm (algebraMap (MvPowerSeries (Fin g) O) R_inf f)) = 0
    rw [patchedRingEquiv_symm_apply_algebraMap (M_inf := M_inf) h_surj f, augmentationHom_apply]
    exact mem_augmentationIdeal_iff.mp hf
  intro htop
  have h1 : (1 : R_inf) ∈ RingHom.ker augR := hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

/-- Automatic nontriviality of `R_inf ⧸ patchedAugmentationIdeal O g R_inf`. -/
theorem nontrivial_quotient_patchedAugmentationIdeal_of_free {O : Type*} [CommRing O]
    [Nontrivial O] {g : ℕ} {R_inf M_inf : Type*} [CommRing R_inf]
    [Algebra (MvPowerSeries (Fin g) O) R_inf] [AddCommGroup M_inf]
    [Module (MvPowerSeries (Fin g) O) M_inf] [Module R_inf M_inf]
    [IsScalarTower (MvPowerSeries (Fin g) O) R_inf M_inf]
    [Module.Free (MvPowerSeries (Fin g) O) M_inf] [Nontrivial M_inf]
    (h_surj : Function.Surjective (algebraMap (MvPowerSeries (Fin g) O) R_inf)) :
    Nontrivial (R_inf ⧸ patchedAugmentationIdeal O g R_inf) :=
  Ideal.Quotient.nontrivial_iff.mpr
    (patchedAugmentationIdeal_ne_top_of_free (M_inf := M_inf) h_surj)

section RegularSequenceIntegral

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {g : ℕ}
  {R_inf M_inf HeckeT : Type*} [CommRing R_inf] [CommRing HeckeT]
  [Algebra (MvPowerSeries (Fin g) O) R_inf] [AddCommGroup M_inf]
  [Module (MvPowerSeries (Fin g) O) M_inf] [Module R_inf M_inf]
  [IsScalarTower (MvPowerSeries (Fin g) O) R_inf M_inf]
  [Nontrivial M_inf] [Module.Finite (MvPowerSeries (Fin g) O) M_inf]

/-- Patched power-series ring isomorphism `MvPowerSeries (Fin g) O ≃+* R_inf`. -/
noncomputable def patchedPowerSeriesRingEquiv {os : List O}
    (hmax : IsLocalRing.maximalIdeal O = Ideal.ofList os)
    (hreg : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g ++ os.map MvPowerSeries.C))
    (h_surj : Function.Surjective (algebraMap (MvPowerSeries (Fin g) O) R_inf)) :
    MvPowerSeries (Fin g) O ≃+* R_inf := by
  have _ := free_mvPowerSeries_of_maximalIdeal_eq_ofList hmax hreg
  exact patchedRingEquiv (M_inf := M_inf) h_surj

@[simp] theorem patchedPowerSeriesRingEquiv_apply {os : List O}
    (hmax : IsLocalRing.maximalIdeal O = Ideal.ofList os)
    (hreg : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g ++ os.map MvPowerSeries.C))
    (h_surj : Function.Surjective (algebraMap (MvPowerSeries (Fin g) O) R_inf))
    (f : MvPowerSeries (Fin g) O) :
    patchedPowerSeriesRingEquiv hmax hreg h_surj f =
      algebraMap (MvPowerSeries (Fin g) O) R_inf f := rfl

/-- Integral modularity isomorphism `(R_inf ⧸ patchedAugmentationIdeal O g R_inf) ≃+* HeckeT`. -/
noncomputable def integralModularityEquivOfRegularSequence {os : List O}
    (hmax : IsLocalRing.maximalIdeal O = Ideal.ofList os)
    (hreg : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g ++ os.map MvPowerSeries.C))
    (h_surj : Function.Surjective (algebraMap (MvPowerSeries (Fin g) O) R_inf))
    (φ : (R_inf ⧸ patchedAugmentationIdeal O g R_inf) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ Module.annihilator (R_inf ⧸ patchedAugmentationIdeal O g R_inf)
      (Coinvariants (patchedAugmentationIdeal O g R_inf) M_inf)) :
    (R_inf ⧸ patchedAugmentationIdeal O g R_inf) ≃+* HeckeT := by
  have _ := free_mvPowerSeries_of_maximalIdeal_eq_ofList hmax hreg
  have _ := nontrivial_quotient_patchedAugmentationIdeal_of_free (M_inf := M_inf) h_surj
  exact integralDeformationHeckeEquiv h_surj (patchedAugmentationIdeal O g R_inf) φ hφ h_ker

@[simp] theorem integralModularityEquivOfRegularSequence_apply {os : List O}
    (hmax : IsLocalRing.maximalIdeal O = Ideal.ofList os)
    (hreg : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g ++ os.map MvPowerSeries.C))
    (h_surj : Function.Surjective (algebraMap (MvPowerSeries (Fin g) O) R_inf))
    (φ : (R_inf ⧸ patchedAugmentationIdeal O g R_inf) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ Module.annihilator (R_inf ⧸ patchedAugmentationIdeal O g R_inf)
      (Coinvariants (patchedAugmentationIdeal O g R_inf) M_inf))
    (q : R_inf ⧸ patchedAugmentationIdeal O g R_inf) :
    integralModularityEquivOfRegularSequence hmax hreg h_surj φ hφ h_ker q = φ q := rfl

/-- **Unified Integral Diamond–Taylor–Wiles $R = \mathbb{T}$ and Multiplicity One Theorem**. -/
theorem integral_modularity_and_multiplicity_one_of_regularSequence
    [Algebra (R_inf ⧸ patchedAugmentationIdeal O g R_inf) HeckeT]
    [Module HeckeT (Coinvariants (patchedAugmentationIdeal O g R_inf) M_inf)]
    [IsScalarTower (R_inf ⧸ patchedAugmentationIdeal O g R_inf) HeckeT
      (Coinvariants (patchedAugmentationIdeal O g R_inf) M_inf)]
    {os : List O} (hmax : IsLocalRing.maximalIdeal O = Ideal.ofList os)
    (hreg : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g ++ os.map MvPowerSeries.C))
    (h_surj : Function.Surjective (algebraMap (MvPowerSeries (Fin g) O) R_inf))
    (hφ : Function.Surjective (algebraMap (R_inf ⧸ patchedAugmentationIdeal O g R_inf) HeckeT)) :
    Nonempty (MvPowerSeries (Fin g) O ≃+* R_inf) ∧ Module.Free R_inf M_inf ∧
      (⊤ : Submodule R_inf M_inf).annihilator = ⊥ ∧
      Nonempty ((R_inf ⧸ patchedAugmentationIdeal O g R_inf) ≃+* HeckeT) ∧
      Module.Free HeckeT (Coinvariants (patchedAugmentationIdeal O g R_inf) M_inf) := by
  have _ := free_mvPowerSeries_of_maximalIdeal_eq_ofList hmax hreg
  have _ := nontrivial_quotient_patchedAugmentationIdeal_of_free (M_inf := M_inf) h_surj
  have hann := annihilator_patched_eq_bot (M_inf := M_inf) h_surj
  exact ⟨⟨patchedPowerSeriesRingEquiv hmax hreg h_surj⟩,
    free_patched_of_surjective (M_inf := M_inf) h_surj, Submodule.annihilator_top.trans hann,
    ⟨integralModularityEquivOfRegularSequence hmax hreg h_surj
      (algebraMap (R_inf ⧸ patchedAugmentationIdeal O g R_inf) HeckeT) hφ
      ker_algebraMap_le_annihilator⟩,
    free_hecke_coinvariants_of_patched (patchedAugmentationIdeal O g R_inf) h_surj hφ⟩

end RegularSequenceIntegral

/-- DVR uniformizer form of `integral_modularity_and_multiplicity_one_of_regularSequence`. -/
theorem integral_modularity_and_multiplicity_one_dvr {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {g : ℕ} {R_inf M_inf HeckeT : Type*} [CommRing R_inf]
    [CommRing HeckeT] [Algebra (MvPowerSeries (Fin g) O) R_inf] [AddCommGroup M_inf]
    [Module (MvPowerSeries (Fin g) O) M_inf] [Module R_inf M_inf]
    [IsScalarTower (MvPowerSeries (Fin g) O) R_inf M_inf]
    [Algebra (R_inf ⧸ patchedAugmentationIdeal O g R_inf) HeckeT]
    [Module HeckeT (Coinvariants (patchedAugmentationIdeal O g R_inf) M_inf)]
    [IsScalarTower (R_inf ⧸ patchedAugmentationIdeal O g R_inf) HeckeT
      (Coinvariants (patchedAugmentationIdeal O g R_inf) M_inf)]
    [Nontrivial M_inf] [Module.Finite (MvPowerSeries (Fin g) O) M_inf] {ϖ : O} (hϖ : Irreducible ϖ)
    (hreg : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g ++ [MvPowerSeries.C ϖ]))
    (h_surj : Function.Surjective (algebraMap (MvPowerSeries (Fin g) O) R_inf))
    (hφ : Function.Surjective (algebraMap (R_inf ⧸ patchedAugmentationIdeal O g R_inf) HeckeT)) :
    Nonempty (MvPowerSeries (Fin g) O ≃+* R_inf) ∧ Module.Free R_inf M_inf ∧
      (⊤ : Submodule R_inf M_inf).annihilator = ⊥ ∧
      Nonempty ((R_inf ⧸ patchedAugmentationIdeal O g R_inf) ≃+* HeckeT) ∧
      Module.Free HeckeT (Coinvariants (patchedAugmentationIdeal O g R_inf) M_inf) :=
  integral_modularity_and_multiplicity_one_of_regularSequence
    (maximalIdeal_dvr_eq_ofList_uniformizer hϖ) hreg h_surj hφ

section PIDCoinvariantIntegral

variable {O : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] {g : ℕ}
  {R_inf M_inf HeckeT : Type*} [CommRing R_inf] [CommRing HeckeT]
  [Algebra (MvPowerSeries (Fin g) O) R_inf] [AddCommGroup M_inf] [Module O M_inf]
  [Module (MvPowerSeries (Fin g) O) M_inf] [Module R_inf M_inf]
  [IsScalarTower O (MvPowerSeries (Fin g) O) M_inf]
  [IsScalarTower (MvPowerSeries (Fin g) O) R_inf M_inf]
  [Nontrivial M_inf] [Module.Finite (MvPowerSeries (Fin g) O) M_inf]

/-- Integral modularity isomorphism deduced from PID/DVR coinvariant torsion-freeness. -/
noncomputable def integralModularityEquivOfPIDCoinvariants
    (hreg : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g))
    [Module.IsTorsionFree O (Coinvariants (augmentationIdeal O g) M_inf)]
    (h_surj : Function.Surjective (algebraMap (MvPowerSeries (Fin g) O) R_inf))
    (φ : (R_inf ⧸ patchedAugmentationIdeal O g R_inf) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ Module.annihilator (R_inf ⧸ patchedAugmentationIdeal O g R_inf)
      (Coinvariants (patchedAugmentationIdeal O g R_inf) M_inf)) :
    (R_inf ⧸ patchedAugmentationIdeal O g R_inf) ≃+* HeckeT := by
  have _ := free_mvPowerSeries_of_pid_torsionFree_coinvariants hreg
  have _ := nontrivial_quotient_patchedAugmentationIdeal_of_free (M_inf := M_inf) h_surj
  exact integralDeformationHeckeEquiv h_surj (patchedAugmentationIdeal O g R_inf) φ hφ h_ker

/-- **Unified Integral Diamond–Taylor–Wiles $R = \mathbb{T}$ and Multiplicity One Theorem**
(PID/DVR coinvariant torsion-freeness form). -/
theorem integral_modularity_and_multiplicity_one_of_pid_coinvariants
    [Algebra (R_inf ⧸ patchedAugmentationIdeal O g R_inf) HeckeT]
    [Module HeckeT (Coinvariants (patchedAugmentationIdeal O g R_inf) M_inf)]
    [IsScalarTower (R_inf ⧸ patchedAugmentationIdeal O g R_inf) HeckeT
      (Coinvariants (patchedAugmentationIdeal O g R_inf) M_inf)]
    (hreg : RingTheory.Sequence.IsWeaklyRegular M_inf (coordVarList O g))
    [Module.IsTorsionFree O (Coinvariants (augmentationIdeal O g) M_inf)]
    (h_surj : Function.Surjective (algebraMap (MvPowerSeries (Fin g) O) R_inf))
    (hφ : Function.Surjective (algebraMap (R_inf ⧸ patchedAugmentationIdeal O g R_inf) HeckeT)) :
    Nonempty (MvPowerSeries (Fin g) O ≃+* R_inf) ∧ Module.Free R_inf M_inf ∧
      (⊤ : Submodule R_inf M_inf).annihilator = ⊥ ∧
      Nonempty ((R_inf ⧸ patchedAugmentationIdeal O g R_inf) ≃+* HeckeT) ∧
      Module.Free HeckeT (Coinvariants (patchedAugmentationIdeal O g R_inf) M_inf) := by
  have _ := free_mvPowerSeries_of_pid_torsionFree_coinvariants hreg
  have _ := nontrivial_quotient_patchedAugmentationIdeal_of_free (M_inf := M_inf) h_surj
  have hann := annihilator_patched_eq_bot (M_inf := M_inf) h_surj
  exact ⟨⟨patchedRingEquiv (M_inf := M_inf) h_surj⟩,
    free_patched_of_surjective (M_inf := M_inf) h_surj, Submodule.annihilator_top.trans hann,
    ⟨integralModularityEquivOfPIDCoinvariants hreg h_surj
      (algebraMap (R_inf ⧸ patchedAugmentationIdeal O g R_inf) HeckeT) hφ
      ker_algebraMap_le_annihilator⟩,
    free_hecke_coinvariants_of_patched (patchedAugmentationIdeal O g R_inf) h_surj hφ⟩

end PIDCoinvariantIntegral

end UnifiedIntegralModularity

/-! ### 4. Framed Krull-Dimension Support and Generic-Fiber $R[1/p] \simeq \mathbb{T}[1/p]$ -/

section FramedKrullGenericFiber

section TowerSupport

variable {S_inf R_inf M_inf : Type*} [CommRing S_inf] [CommRing R_inf] [Algebra S_inf R_inf]
  [AddCommGroup M_inf] [Module S_inf M_inf] [Module R_inf M_inf] [IsScalarTower S_inf R_inf M_inf]

/-- Preimage identity `ann_{S_inf}(M_inf) = (ann_{R_inf}(M_inf)).comap (algebraMap S_inf R_inf)`. -/
theorem annihilator_restrictScalars_eq_comap :
    Module.annihilator S_inf M_inf =
      (Module.annihilator R_inf M_inf).comap (algebraMap S_inf R_inf) := by
  ext s
  rw [Module.mem_annihilator, Ideal.mem_comap, Module.mem_annihilator]
  refine forall_congr' fun m ↦ ?_
  rw [algebraMap_smul]

/-- Canonical homomorphism on support quotients along `S_inf → R_inf`. -/
noncomputable def quotientAnnihilatorTowerHom :
    (S_inf ⧸ Module.annihilator S_inf M_inf) →+* (R_inf ⧸ Module.annihilator R_inf M_inf) :=
  Ideal.quotientMap (Module.annihilator R_inf M_inf) (algebraMap S_inf R_inf)
    (annihilator_restrictScalars_eq_comap (S_inf := S_inf) (R_inf := R_inf) (M_inf := M_inf)).le

@[simp] theorem quotientAnnihilatorTowerHom_mk (s : S_inf) :
    quotientAnnihilatorTowerHom (M_inf := M_inf)
        (Ideal.Quotient.mk (Module.annihilator S_inf M_inf) s) =
      Ideal.Quotient.mk (Module.annihilator R_inf M_inf) (algebraMap S_inf R_inf s) := rfl

/-- `quotientAnnihilatorTowerHom` is injective. -/
theorem injective_quotientAnnihilatorTowerHom :
    Function.Injective
      (quotientAnnihilatorTowerHom (S_inf := S_inf) (R_inf := R_inf) (M_inf := M_inf)) :=
  Ideal.quotientMap_injective'
    (annihilator_restrictScalars_eq_comap (S_inf := S_inf) (R_inf := R_inf) (M_inf := M_inf)).ge

end TowerSupport

/-- **Nilradical Cayley–Hamilton Quotient Annihilator Theorem**. -/
theorem pow_mem_ideal_of_smul_top_le_of_annihilator_le_nilradical {R_inf M_inf : Type*}
    [CommRing R_inf] [AddCommGroup M_inf] [Module R_inf M_inf] [Module.Finite R_inf M_inf]
    (h_ann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) {J : Ideal R_inf} {r : R_inf}
    (hr : ∀ m : M_inf, r • m ∈ J • (⊤ : Submodule R_inf M_inf)) :
    ∃ n : ℕ, 1 ≤ n ∧ r ^ n ∈ J := by
  let I := Module.annihilator R_inf M_inf
  let Rbar := R_inf ⧸ I
  let Mbar := M_inf ⧸ (I • (⊤ : Submodule R_inf M_inf))
  have hI_smul_bot : I • (⊤ : Submodule R_inf M_inf) = ⊥ := by
    rw [eq_bot_iff, Submodule.smul_le]
    exact fun a ha m _ ↦ (Submodule.mem_bot R_inf).mpr (Module.mem_annihilator.mp ha m)
  have _ : Module.Finite Rbar Mbar := Module.Finite.of_restrictScalars_finite R_inf Rbar Mbar
  have hfaith_bar : Module.annihilator Rbar Mbar = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Module.mem_annihilator] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
    intro m
    have hm := hq (Submodule.Quotient.mk (p := I • (⊤ : Submodule R_inf M_inf)) m)
    rw [Module.Quotient.mk_smul_mk, Submodule.Quotient.mk_eq_zero, hI_smul_bot] at hm
    exact (Submodule.mem_bot R_inf).mp hm
  let Jbar : Ideal Rbar := Ideal.map (Ideal.Quotient.mk I) J
  have hr_bar : ∀ y : Mbar, Ideal.Quotient.mk I r • y ∈ Jbar • (⊤ : Submodule Rbar Mbar) := by
    intro y
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Module.Quotient.mk_smul_mk]
    have hsmul_eq : (Jbar • (⊤ : Submodule Rbar Mbar)).restrictScalars R_inf =
        J • (⊤ : Submodule R_inf Mbar) := by
      change (Ideal.map (algebraMap R_inf Rbar) J • (⊤ : Submodule Rbar Mbar)).restrictScalars R_inf
        = _
      rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
    change Submodule.Quotient.mk (r • m) ∈ (Jbar • (⊤ : Submodule Rbar Mbar)).restrictScalars R_inf
    rw [hsmul_eq]
    have htop_mk : (⊤ : Submodule R_inf Mbar) =
        Submodule.map (Submodule.mkQ (I • (⊤ : Submodule R_inf M_inf))) ⊤ := by
      rw [Submodule.map_top, Submodule.range_mkQ]
    rw [htop_mk, ← Submodule.map_smul'']
    exact Submodule.mem_map_of_mem (hr m)
  obtain ⟨k, hk_pos, hk_mem⟩ := pow_mem_ideal_of_smul_top_le_of_annihilator_eq_bot hfaith_bar hr_bar
  rw [← map_pow] at hk_mem
  have hsup : r ^ k ∈ J ⊔ I := by
    have hcomap : (Ideal.map (Ideal.Quotient.mk I) J).comap (Ideal.Quotient.mk I) = J ⊔ I := by
      rw [Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact hcomap ▸ hk_mem
  obtain ⟨j, hj, i, hi, hji⟩ := Submodule.mem_sup.mp hsup
  obtain ⟨t, ht⟩ := h_ann hi
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · rw [pow_zero] at ht
    have _ : Subsingleton R_inf := subsingleton_of_zero_eq_one ht.symm
    exact ⟨1, le_rfl, Subsingleton.elim (r ^ 1) 0 ▸ J.zero_mem⟩
  · refine ⟨k * t, Nat.mul_pos hk_pos ht_pos, ?_⟩
    have hpow_zero : (r ^ k - j) ^ t = 0 := by
      have hdiff : r ^ k - j = i := by rw [← hji, add_sub_cancel_left]
      rw [hdiff, ht]
    have hquot : Ideal.Quotient.mk J ((r ^ k) ^ t) = 0 := by
      have hmk_j : Ideal.Quotient.mk J j = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj
      calc Ideal.Quotient.mk J ((r ^ k) ^ t)
          = (Ideal.Quotient.mk J (r ^ k) - Ideal.Quotient.mk J j) ^ t := by
            rw [hmk_j, sub_zero, map_pow]
        _ = Ideal.Quotient.mk J ((r ^ k - j) ^ t) := by rw [← map_sub, ← map_pow]
        _ = 0 := by rw [hpow_zero, map_zero]
    rw [pow_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hquot

section NilradicalFramed

variable {R_inf M_inf HeckeT : Type*} [CommRing R_inf] [CommRing HeckeT] [AddCommGroup M_inf]
  [Module R_inf M_inf] [Module.Finite R_inf M_inf]

/-- Nilradical kernel bound assuming only `Module.annihilator R_inf M_inf ≤ nilradical R_inf`. -/
theorem ker_deformationHecke_le_nilradical_of_annihilator_le_nilradical
    (h_ann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) (J : Ideal R_inf)
    (φ : (R_inf ⧸ J) →+* HeckeT)
    (h_ker : RingHom.ker φ ≤ Module.annihilator (R_inf ⧸ J) (Coinvariants J M_inf)) :
    RingHom.ker φ ≤ nilradical (R_inf ⧸ J) := by
  intro q hq
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hann_q := Module.mem_annihilator.mp (h_ker hq)
  have hr : ∀ m : M_inf, r • m ∈ J • (⊤ : Submodule R_inf M_inf) := fun m ↦ by
    have hm := hann_q (Submodule.Quotient.mk (p := J • (⊤ : Submodule R_inf M_inf)) m)
    rwa [Module.Quotient.mk_smul_mk, Submodule.Quotient.mk_eq_zero] at hm
  obtain ⟨n, _, hn⟩ := pow_mem_ideal_of_smul_top_le_of_annihilator_le_nilradical h_ann hr
  exact ⟨n, (map_pow (Ideal.Quotient.mk J) r n).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hn)⟩

/-- Reduced equivalence `(R_∅)_red ≃+* 𝕋_red` under `ann R_inf M_inf ≤ nilradical R_inf`. -/
noncomputable def nilradicalFramedReducedHeckeEquiv
    (h_ann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) (J : Ideal R_inf)
    (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ Module.annihilator (R_inf ⧸ J) (Coinvariants J M_inf)) :
    ((R_inf ⧸ J) ⧸ nilradical (R_inf ⧸ J)) ≃+* (HeckeT ⧸ nilradical HeckeT) :=
  quotientNilradicalEquivOfSurjective φ hφ
    (ker_deformationHecke_le_nilradical_of_annihilator_le_nilradical h_ann J φ h_ker)

/-- Generic-fiber isomorphism `Localization.Away p ≃+* Localization.Away (φ p)` under
`ann R_inf M_inf ≤ nilradical R_inf`. -/
noncomputable def nilradicalFramedGenericFiberEquiv
    (h_ann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) (J : Ideal R_inf)
    (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ Module.annihilator (R_inf ⧸ J) (Coinvariants J M_inf))
    (p : R_inf ⧸ J) [IsReduced (Localization.Away p)] :
    Localization.Away p ≃+* Localization.Away (φ p) :=
  genericFiberLocalizationEquiv φ hφ
    (ker_deformationHecke_le_nilradical_of_annihilator_le_nilradical h_ann J φ h_ker) p

@[simp] theorem nilradicalFramedGenericFiberEquiv_algebraMap
    (h_ann : Module.annihilator R_inf M_inf ≤ nilradical R_inf) (J : Ideal R_inf)
    (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ Module.annihilator (R_inf ⧸ J) (Coinvariants J M_inf))
    (p r : R_inf ⧸ J) [IsReduced (Localization.Away p)] :
    nilradicalFramedGenericFiberEquiv h_ann J φ hφ h_ker p
        (algebraMap (R_inf ⧸ J) (Localization.Away p) r) =
      algebraMap HeckeT (Localization.Away (φ p)) (φ r) :=
  awayMap_algebraMap φ p r

end NilradicalFramed

section DomainFramed

variable {R_inf M_inf HeckeT : Type*} [CommRing R_inf] [IsDomain R_inf] [CommRing HeckeT]
  [AddCommGroup M_inf] [Module R_inf M_inf] [Module.Finite R_inf M_inf]

/-- Reduced deformation-to-Hecke equivalence on an integral domain `R_inf`. -/
noncomputable def domainFramedReducedHeckeEquiv {d : ℕ}
    (hdim : ringKrullDim R_inf ≤ (d : WithBot ℕ∞))
    (hquot : (d : WithBot ℕ∞) ≤ ringKrullDim (R_inf ⧸ Module.annihilator R_inf M_inf))
    (J : Ideal R_inf) (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ Module.annihilator (R_inf ⧸ J) (Coinvariants J M_inf)) :
    ((R_inf ⧸ J) ⧸ nilradical (R_inf ⧸ J)) ≃+* (HeckeT ⧸ nilradical HeckeT) :=
  reducedDeformationHeckeEquiv
    (annihilator_eq_bot_of_domain_ringKrullDim_quotient_ge hdim hquot) J φ hφ h_ker

/-- Generic-fiber modularity isomorphism deduced from the domain Krull-dimension bound. -/
noncomputable def domainFramedGenericFiberEquiv {d : ℕ}
    (hdim : ringKrullDim R_inf ≤ (d : WithBot ℕ∞))
    (hquot : (d : WithBot ℕ∞) ≤ ringKrullDim (R_inf ⧸ Module.annihilator R_inf M_inf))
    (J : Ideal R_inf) (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ Module.annihilator (R_inf ⧸ J) (Coinvariants J M_inf))
    (p : R_inf ⧸ J) [IsReduced (Localization.Away p)] :
    Localization.Away p ≃+* Localization.Away (φ p) :=
  patchedGenericFiberLocalizationEquiv
    (annihilator_eq_bot_of_domain_ringKrullDim_quotient_ge hdim hquot) J φ hφ h_ker p

@[simp] theorem domainFramedGenericFiberEquiv_algebraMap {d : ℕ}
    (hdim : ringKrullDim R_inf ≤ (d : WithBot ℕ∞))
    (hquot : (d : WithBot ℕ∞) ≤ ringKrullDim (R_inf ⧸ Module.annihilator R_inf M_inf))
    (J : Ideal R_inf) (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ Module.annihilator (R_inf ⧸ J) (Coinvariants J M_inf))
    (p r : R_inf ⧸ J) [IsReduced (Localization.Away p)] :
    domainFramedGenericFiberEquiv hdim hquot J φ hφ h_ker p
        (algebraMap (R_inf ⧸ J) (Localization.Away p) r) =
      algebraMap HeckeT (Localization.Away (φ p)) (φ r) :=
  awayMap_algebraMap φ p r

/-- **End-to-End Framed Patching Generic-Fiber Isomorphism Master Theorem (Domain Form)**. -/
theorem framed_domain_krullDim_genericFiber_master {d : ℕ}
    (hdim : ringKrullDim R_inf ≤ (d : WithBot ℕ∞))
    (hquot : (d : WithBot ℕ∞) ≤ ringKrullDim (R_inf ⧸ Module.annihilator R_inf M_inf))
    (J : Ideal R_inf) (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ Module.annihilator (R_inf ⧸ J) (Coinvariants J M_inf))
    (p : R_inf ⧸ J) [IsReduced (Localization.Away p)] :
    Module.annihilator R_inf M_inf = ⊥ ∧ Nontrivial M_inf ∧ RingHom.ker φ ≤ nilradical (R_inf ⧸ J) ∧
      Nonempty (((R_inf ⧸ J) ⧸ nilradical (R_inf ⧸ J)) ≃+* (HeckeT ⧸ nilradical HeckeT)) ∧
      Function.Bijective (awayMap φ p) ∧
      Nonempty (Localization.Away p ≃+* Localization.Away (φ p)) ∧
      IsReduced (Localization.Away (φ p)) := by
  have hann := annihilator_eq_bot_of_domain_ringKrullDim_quotient_ge hdim hquot
  obtain ⟨_, hntr⟩ := faithfulSMul_and_nontrivial_of_domain_ringKrullDim_quotient_ge hdim hquot
  have hnil := ker_deformationHecke_le_nilradical hann J φ h_ker
  exact ⟨hann, hntr, hnil, ⟨domainFramedReducedHeckeEquiv hdim hquot J φ hφ h_ker⟩,
    patchedGenericFiber_bijective hann J φ hφ h_ker p,
    ⟨domainFramedGenericFiberEquiv hdim hquot J φ hφ h_ker p⟩,
    isReduced_hecke_genericFiber φ hφ hnil p⟩

end DomainFramed

section MultiComponentFramed

variable {R_inf M_inf HeckeT : Type*} [CommRing R_inf] [CommRing HeckeT] [AddCommGroup M_inf]
  [Module R_inf M_inf] [Module.Finite R_inf M_inf]

/-- Reduced deformation-to-Hecke equivalence under minimal-prime support. -/
noncomputable def multiComponentFramedReducedHeckeEquiv
    (hmin : ∀ q ∈ minimalPrimes R_inf, Module.annihilator R_inf M_inf ≤ q) (J : Ideal R_inf)
    (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ Module.annihilator (R_inf ⧸ J) (Coinvariants J M_inf)) :
    ((R_inf ⧸ J) ⧸ nilradical (R_inf ⧸ J)) ≃+* (HeckeT ⧸ nilradical HeckeT) :=
  nilradicalFramedReducedHeckeEquiv
    (annihilator_le_nilradical_of_forall_minimalPrimes hmin) J φ hφ h_ker

/-- Generic-fiber modularity isomorphism under minimal-prime support. -/
noncomputable def multiComponentFramedGenericFiberEquiv
    (hmin : ∀ q ∈ minimalPrimes R_inf, Module.annihilator R_inf M_inf ≤ q) (J : Ideal R_inf)
    (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ Module.annihilator (R_inf ⧸ J) (Coinvariants J M_inf))
    (p : R_inf ⧸ J) [IsReduced (Localization.Away p)] :
    Localization.Away p ≃+* Localization.Away (φ p) :=
  nilradicalFramedGenericFiberEquiv
    (annihilator_le_nilradical_of_forall_minimalPrimes hmin) J φ hφ h_ker p

/-- **Multi-Component Minimal-Prime Generic-Fiber Master Theorem** over reduced `R_inf`. -/
theorem framed_minimalPrimes_genericFiber_master [IsReduced R_inf]
    (hmin : ∀ q ∈ minimalPrimes R_inf, Module.annihilator R_inf M_inf ≤ q) (J : Ideal R_inf)
    (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ Module.annihilator (R_inf ⧸ J) (Coinvariants J M_inf))
    (p : R_inf ⧸ J) [IsReduced (Localization.Away p)] :
    Module.annihilator R_inf M_inf = ⊥ ∧ RingHom.ker φ ≤ nilradical (R_inf ⧸ J) ∧
      Nonempty (((R_inf ⧸ J) ⧸ nilradical (R_inf ⧸ J)) ≃+* (HeckeT ⧸ nilradical HeckeT)) ∧
      Function.Bijective (awayMap φ p) ∧
      Nonempty (Localization.Away p ≃+* Localization.Away (φ p)) ∧
      IsReduced (Localization.Away (φ p)) := by
  have hann := annihilator_eq_bot_of_isReduced_of_forall_minimalPrimes hmin
  have hnil := ker_deformationHecke_le_nilradical hann J φ h_ker
  exact ⟨hann, hnil, ⟨multiComponentFramedReducedHeckeEquiv hmin J φ hφ h_ker⟩,
    patchedGenericFiber_bijective hann J φ hφ h_ker p,
    ⟨multiComponentFramedGenericFiberEquiv hmin J φ hφ h_ker p⟩,
    isReduced_hecke_genericFiber φ hφ hnil p⟩

/-- **Componentwise Krull-Dimension Multi-Component Generic-Fiber Master Theorem**
(Thorne, *J. Inst. Math. Jussieu* 11, 2012, §6–§7). -/
theorem framed_component_krullDim_genericFiber_master
    (hcomp : ∀ q ∈ minimalPrimes R_inf, ∃ d : ℕ, ringKrullDim (R_inf ⧸ q) = (d : WithBot ℕ∞) ∧
      ringKrullDim (R_inf ⧸ (Module.annihilator R_inf M_inf ⊔ q)) = (d : WithBot ℕ∞))
    (J : Ideal R_inf) (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ Module.annihilator (R_inf ⧸ J) (Coinvariants J M_inf))
    (p : R_inf ⧸ J) [IsReduced (Localization.Away p)] :
    Module.annihilator R_inf M_inf ≤ nilradical R_inf ∧ RingHom.ker φ ≤ nilradical (R_inf ⧸ J) ∧
      Nonempty (((R_inf ⧸ J) ⧸ nilradical (R_inf ⧸ J)) ≃+* (HeckeT ⧸ nilradical HeckeT)) ∧
      Function.Bijective (awayMap φ p) ∧
      Nonempty (Localization.Away p ≃+* Localization.Away (φ p)) ∧
      IsReduced (Localization.Away (φ p)) := by
  have hann_nil := annihilator_le_nilradical_of_component_ringKrullDim_eq hcomp
  have hnil := ker_deformationHecke_le_nilradical_of_annihilator_le_nilradical hann_nil J φ h_ker
  exact ⟨hann_nil, hnil, ⟨nilradicalFramedReducedHeckeEquiv hann_nil J φ hφ h_ker⟩,
    awayMap_bijective_of_isReduced φ hφ hnil p,
    ⟨nilradicalFramedGenericFiberEquiv hann_nil J φ hφ h_ker p⟩,
    isReduced_hecke_genericFiber φ hφ hnil p⟩

end MultiComponentFramed

end FramedKrullGenericFiber

/-! ### 5. Concrete Unconditional Arithmetic Realizations and Sharpness Counterexamples -/

section ConcreteArithmeticWitnesses

attribute [local instance] isPrime_span_five_int isPrime_span_three_int instAlgebraMvPolyBranched

/-- Localization $\mathbb{Z}_{(5)}$ at the prime ideal $(5)$. -/
abbrev ZLocFive : Type := Localization.AtPrime (Ideal.span {(5 : ℤ)})

/-- Canonical uniformizer `5` in `ZLocFive = ℤ_(5)`. -/
noncomputable def fiveZLocFive : ZLocFive := algebraMap ℤ ZLocFive 5

/-- `fiveZLocFive` is nonzero. -/
theorem fiveZLocFive_ne_zero : fiveZLocFive ≠ 0 := fun h0 ↦ by
  have h50 : (5 : ℤ) = 0 := (FaithfulSMul.algebraMap_injective ℤ ZLocFive)
    (h0.trans (map_zero (algebraMap ℤ ZLocFive)).symm)
  omega

private lemma isPrincipalIdealRing_atPrime_int (p : ℤ) [(Ideal.span {p}).IsPrime] :
    IsPrincipalIdealRing (Localization.AtPrime (Ideal.span {p})) :=
  ⟨fun I ↦ by
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (I.under ℤ)).principal
    refine ⟨algebraMap ℤ (Localization.AtPrime (Ideal.span {p})) a, ?_⟩
    have hmap := IsLocalization.map_under (Ideal.span {p}).primeCompl
      (Localization.AtPrime (Ideal.span {p})) I
    rw [← hmap, ha, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton,
      Ideal.submodule_span_eq]⟩

/-- Unconditional proof that $\mathbb{Z}_{(5)}$ is a discrete valuation ring. -/
theorem isDiscreteValuationRing_zloc_five : IsDiscreteValuationRing ZLocFive := by
  have _ : IsPrincipalIdealRing ZLocFive := isPrincipalIdealRing_atPrime_int 5
  refine { not_a_field' := fun hbot ↦ fiveZLocFive_ne_zero ?_ }
  rw [← Submodule.mem_bot ZLocFive, ← hbot, maximalIdeal_zloc_five_eq_ofList]
  exact Ideal.subset_span List.mem_cons_self

attribute [local instance] isDiscreteValuationRing_zloc_five

/-- `fiveZLocFive` is an irreducible uniformizer of `ZLocFive`. -/
theorem irreducible_fiveZLocFive : Irreducible fiveZLocFive := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, maximalIdeal_zloc_five_eq_ofList,
    Ideal.ofList_singleton]
  rfl

/-- Concrete `Filter.hyperfilter ℕ` $5$-adic inverse-limit tower witness. -/
theorem zlocFive_hyperfilter_tower_witness (m₀ : ℕ) :
    IsNonPrincipalUltrafilter (Filter.hyperfilter ℕ) ∧ zmodPowUnitSection 5 ≠ 0 ∧
      Function.Surjective (limitProj (zmodPowLinearTransition 5) m₀) ∧
      zmodPowFivePatchedMulEndHom 1 (zmodPowUnitSection 5) = zmodPowUnitSection 5 :=
  ⟨isNonPrincipalUltrafilter_hyperfilter, (zmodPow_five_nontrivial_and_surjective m₀).1,
    (zmodPow_five_nontrivial_and_surjective m₀).2, by
      rw [map_one]
      rfl⟩

/-- Smooth DVR freeness, projective dimension $0$, faithfulness, and dimension `g + 1` on
$\mathbb{Z}_{(5)}\llbracket Y_0, \dots, Y_{g-1}\rrbracket$. -/
theorem zlocFive_powerSeries_freeness_and_dim (g : ℕ) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin g) ZLocFive)
        (coordVarList ZLocFive g ++ [MvPowerSeries.C fiveZLocFive]) ∧
      ringKrullDim (MvPowerSeries (Fin g) ZLocFive) = ((g + 1 : ℕ) : WithBot ℕ∞) ∧
      Module.Free (MvPowerSeries (Fin g) ZLocFive) (MvPowerSeries (Fin g) ZLocFive) ∧
      CategoryTheory.projectiveDimension
        (ModuleCat.of (MvPowerSeries (Fin g) ZLocFive) (MvPowerSeries (Fin g) ZLocFive)) = 0 ∧
      (⊤ : Submodule (MvPowerSeries (Fin g) ZLocFive)
        (MvPowerSeries (Fin g) ZLocFive)).annihilator = ⊥ := by
  have hreg := isRegular_zloc_five_coord_append_five g
  obtain ⟨hfree, hpd, hann, _, _⟩ := smooth_auslander_buchsbaum_mvPowerSeries_dvr
    (M_inf := MvPowerSeries (Fin g) ZLocFive) irreducible_fiveZLocFive hreg.toIsWeaklyRegular
  exact ⟨hreg, ringKrullDim_mvPowerSeries_dvr ZLocFive g, hfree, hpd, hann⟩

/-- Base Hecke specialization `(MvPowerSeries (Fin g) ZLocFive ⧸ J) →+* ZLocFive`. -/
noncomputable def zlocFiveHeckeHom (g : ℕ) :
    (MvPowerSeries (Fin g) ZLocFive ⧸
      patchedAugmentationIdeal ZLocFive g (MvPowerSeries (Fin g) ZLocFive)) →+* ZLocFive :=
  Ideal.Quotient.lift (patchedAugmentationIdeal ZLocFive g (MvPowerSeries (Fin g) ZLocFive))
    (augmentationHom ZLocFive g) fun f hf ↦ by
      have hid : patchedAugmentationIdeal ZLocFive g (MvPowerSeries (Fin g) ZLocFive) =
          augmentationIdeal ZLocFive g := Ideal.map_id (augmentationIdeal ZLocFive g)
      rw [hid] at hf
      exact mem_augmentationIdeal_iff.mp hf
@[simp] theorem zlocFiveHeckeHom_mk (g : ℕ) (f : MvPowerSeries (Fin g) ZLocFive) :
    zlocFiveHeckeHom g (Ideal.Quotient.mk
      (patchedAugmentationIdeal ZLocFive g (MvPowerSeries (Fin g) ZLocFive)) f) =
      MvPowerSeries.constantCoeff f := rfl
/-- Surjectivity of `zlocFiveHeckeHom g`. -/
theorem surjective_zlocFiveHeckeHom (g : ℕ) : Function.Surjective (zlocFiveHeckeHom g) :=
  fun r ↦ ⟨Ideal.Quotient.mk _ (MvPowerSeries.C r),
    by rw [zlocFiveHeckeHom_mk, MvPowerSeries.constantCoeff_C]⟩
/-- Kernel containment of `zlocFiveHeckeHom g`. -/
theorem ker_zlocFiveHeckeHom_le_annihilator (g : ℕ) :
    RingHom.ker (zlocFiveHeckeHom g) ≤
      Module.annihilator (MvPowerSeries (Fin g) ZLocFive ⧸
          patchedAugmentationIdeal ZLocFive g (MvPowerSeries (Fin g) ZLocFive))
        (Coinvariants (patchedAugmentationIdeal ZLocFive g (MvPowerSeries (Fin g) ZLocFive))
          (MvPowerSeries (Fin g) ZLocFive)) := by
  intro q hq
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [RingHom.mem_ker, zlocFiveHeckeHom_mk] at hq
  have hf_map : f ∈ patchedAugmentationIdeal ZLocFive g (MvPowerSeries (Fin g) ZLocFive) := by
    simpa using mem_patchedAugmentationIdeal_algebraMap
      (R_inf := MvPowerSeries (Fin g) ZLocFive) (mem_augmentationIdeal_iff.mpr hq)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf_map]
  exact Submodule.zero_mem _
/-- Explicit integral $R_\emptyset \simeq_{+\ast} \mathbb{Z}_{(5)}$ ring isomorphism. -/
noncomputable def zlocFiveModularityEquiv (g : ℕ) :
    (MvPowerSeries (Fin g) ZLocFive ⧸
      patchedAugmentationIdeal ZLocFive g (MvPowerSeries (Fin g) ZLocFive)) ≃+* ZLocFive :=
  integralModularityEquivOfRegularSequence (M_inf := MvPowerSeries (Fin g) ZLocFive)
    (maximalIdeal_dvr_eq_ofList_uniformizer irreducible_fiveZLocFive)
    (isRegular_zloc_five_coord_append_five g).toIsWeaklyRegular Function.surjective_id
    (zlocFiveHeckeHom g) (surjective_zlocFiveHeckeHom g) (ker_zlocFiveHeckeHom_le_annihilator g)
/-- End-to-end $g = 1$ DVR witness over $\mathbb{Z}_{(5)}\llbracket Y_0 \rrbracket$. -/
theorem zlocFive_fin_one_modularity_witness :
    ringKrullDim (MvPowerSeries (Fin 1) ZLocFive) = 2 ∧ Function.Bijective (zlocFiveHeckeHom 1) ∧
      Nonempty ((MvPowerSeries (Fin 1) ZLocFive ⧸
        patchedAugmentationIdeal ZLocFive 1 (MvPowerSeries (Fin 1) ZLocFive)) ≃+* ZLocFive) ∧
      Module.Free (MvPowerSeries (Fin 1) ZLocFive ⧸
          patchedAugmentationIdeal ZLocFive 1 (MvPowerSeries (Fin 1) ZLocFive))
        (Coinvariants (patchedAugmentationIdeal ZLocFive 1 (MvPowerSeries (Fin 1) ZLocFive))
          (MvPowerSeries (Fin 1) ZLocFive)) :=
  ⟨ringKrullDim_mvPowerSeries_dvr ZLocFive 1, (zlocFiveModularityEquiv 1).bijective,
    ⟨zlocFiveModularityEquiv 1⟩,
    free_coinvariants_of_patched (S_inf := MvPowerSeries (Fin 1) ZLocFive)
      (R_inf := MvPowerSeries (Fin 1) ZLocFive) (M_inf := MvPowerSeries (Fin 1) ZLocFive)
      Function.surjective_id (patchedAugmentationIdeal ZLocFive 1 (MvPowerSeries (Fin 1) ZLocFive))⟩
/-- End-to-end $g = 2$ DVR witness over $\mathbb{Z}_{(5)}\llbracket Y_0, Y_1 \rrbracket$. -/
theorem zlocFive_fin_two_modularity_witness :
    ringKrullDim (MvPowerSeries (Fin 2) ZLocFive) = 3 ∧ Function.Bijective (zlocFiveHeckeHom 2) ∧
      Nonempty ((MvPowerSeries (Fin 2) ZLocFive ⧸
        patchedAugmentationIdeal ZLocFive 2 (MvPowerSeries (Fin 2) ZLocFive)) ≃+* ZLocFive) ∧
      Module.Free (MvPowerSeries (Fin 2) ZLocFive ⧸
          patchedAugmentationIdeal ZLocFive 2 (MvPowerSeries (Fin 2) ZLocFive))
        (Coinvariants (patchedAugmentationIdeal ZLocFive 2 (MvPowerSeries (Fin 2) ZLocFive))
          (MvPowerSeries (Fin 2) ZLocFive)) :=
  ⟨ringKrullDim_mvPowerSeries_dvr ZLocFive 2, (zlocFiveModularityEquiv 2).bijective,
    ⟨zlocFiveModularityEquiv 2⟩,
    free_coinvariants_of_patched (S_inf := MvPowerSeries (Fin 2) ZLocFive)
      (R_inf := MvPowerSeries (Fin 2) ZLocFive) (M_inf := MvPowerSeries (Fin 2) ZLocFive)
      Function.surjective_id (patchedAugmentationIdeal ZLocFive 2 (MvPowerSeries (Fin 2) ZLocFive))⟩
/-- Canonical reduced isomorphism `((ℤ[X] ⧸ (3X, X²)) ⧸ nilradical _) ≃+* ℤ`. -/
noncomputable def torsionNilpotentReducedToIntEquiv :
    (TorsionNilpotentQuotient ⧸ nilradical TorsionNilpotentQuotient) ≃+* ℤ :=
  (quotientNilradicalEquivOfSurjective torsionNilpotentHeckeHom
    surjective_torsionNilpotentHeckeHom ker_torsionNilpotentHeckeHom_le_nilradical).trans
    ((Ideal.quotEquivOfEq (nilradical_eq_bot_iff.mpr (inferInstance : IsReduced ℤ))).trans
      (RingEquiv.quotientBot ℤ))
@[simp] theorem torsionNilpotentReducedToIntEquiv_mk (f : Polynomial ℤ) :
    torsionNilpotentReducedToIntEquiv (Ideal.Quotient.mk (nilradical TorsionNilpotentQuotient)
      (Ideal.Quotient.mk torsionNilpotentIdeal f)) = f.eval 0 := rfl
/-- Generic-fiber ring isomorphism on `ℤ[X] ⧸ (3X, X²)` after inverting `3`. -/
noncomputable def torsionNilpotentEndToEndGenericFiberEquiv :
    Localization.Away (3 : TorsionNilpotentQuotient) ≃+*
      Localization.Away (torsionNilpotentHeckeHom 3) :=
  torsionNilpotentGenericFiberEquiv

/-- **End-to-End Framed $3$-Torsion Nilpotent Master Witness**. -/
theorem framedTorsionNilpotent_master_witness :
    RingHom.ker torsionNilpotentHeckeHom ≠ ⊥ ∧ ¬ IsReduced TorsionNilpotentQuotient ∧
      RingHom.ker torsionNilpotentHeckeHom ≤ nilradical TorsionNilpotentQuotient ∧
      Nonempty ((TorsionNilpotentQuotient ⧸ nilradical TorsionNilpotentQuotient) ≃+* ℤ) ∧
      IsReduced (Localization.Away (3 : TorsionNilpotentQuotient)) ∧
      Function.Bijective (awayMap torsionNilpotentHeckeHom 3) ∧
      Nonempty (Localization.Away (3 : TorsionNilpotentQuotient) ≃+*
        Localization.Away (torsionNilpotentHeckeHom 3)) := by
  have hker_ne_bot : RingHom.ker torsionNilpotentHeckeHom ≠ ⊥ := fun hbot ↦ by
    apply torsionNilpotentGen_ne_zero
    rw [← Submodule.mem_bot TorsionNilpotentQuotient, ← hbot, RingHom.mem_ker]
    have hgen : torsionNilpotentGen = Ideal.Quotient.mk torsionNilpotentIdeal Polynomial.X := rfl
    rw [hgen, torsionNilpotentHeckeHom_mk, Polynomial.eval_X]
  exact ⟨hker_ne_bot, not_isReduced_torsionNilpotentQuotient,
    ker_torsionNilpotentHeckeHom_le_nilradical, ⟨torsionNilpotentReducedToIntEquiv⟩,
    isReduced_away_three_torsionNilpotentQuotient,
    torsionNilpotent_not_injective_yet_away_bijective.2,
    ⟨torsionNilpotentEndToEndGenericFiberEquiv⟩⟩

/-- Localization $\mathbb{Z}_{(3)}$ at the prime ideal $(3)$. -/
abbrev ZLocThree : Type := Localization.AtPrime (Ideal.span {(3 : ℤ)})

/-- Unconditional proof that $\mathbb{Z}_{(3)}$ is a discrete valuation ring. -/
theorem isDiscreteValuationRing_zloc_three : IsDiscreteValuationRing ZLocThree := by
  have _ : IsPrincipalIdealRing ZLocThree := isPrincipalIdealRing_atPrime_int 3
  refine { not_a_field' := fun hbot ↦ uniformizer_three_ne_zero ?_ }
  rw [← Submodule.mem_bot ZLocThree, ← hbot, maximalIdeal_atPrime_three_eq_ofList]
  exact Ideal.subset_span List.mem_cons_self

attribute [local instance] isDiscreteValuationRing_zloc_three

/-- **Sharpness Counterexample (a1)**: residue module over $\mathbb{Z}_{(3)}$. -/
theorem sharpness_residue_dvr_three :
    ¬ RingTheory.Sequence.IsWeaklyRegular
        (ZLocThree ⧸ IsLocalRing.maximalIdeal ZLocThree) [algebraMap ℤ ZLocThree 3] ∧
      ¬ Module.Free ZLocThree (ZLocThree ⧸ IsLocalRing.maximalIdeal ZLocThree) ∧
      Module.annihilator ZLocThree (ZLocThree ⧸ IsLocalRing.maximalIdeal ZLocThree) ≠ ⊥ :=
  ⟨not_isWeaklyRegular_residue_quotient_dvr,
    not_free_residue_quotient_dvr.1, not_free_residue_quotient_dvr.2.2⟩

/-- **Sharpness Counterexample (a2)**: residue module over `MvPowerSeries (Fin 1) ZLocThree`. -/
theorem sharpness_residue_mvPowerSeries_dvr_three :
    let S := MvPowerSeries (Fin 1) ZLocThree
    ¬ RingTheory.Sequence.IsWeaklyRegular (S ⧸ IsLocalRing.maximalIdeal S)
        (coordVarList ZLocThree 1 ++ [MvPowerSeries.C (algebraMap ℤ ZLocThree 3)]) ∧
      ¬ Module.Free S (S ⧸ IsLocalRing.maximalIdeal S) ∧
      Module.annihilator S (S ⧸ IsLocalRing.maximalIdeal S) ≠ ⊥ := by
  let S := MvPowerSeries (Fin 1) ZLocThree
  let M := S ⧸ IsLocalRing.maximalIdeal S
  have hann_ne : Module.annihilator S M ≠ ⊥ := by
    rw [Ideal.annihilator_quotient]
    intro hbot
    have hX : (MvPowerSeries.X (0 : Fin 1) : S) ∈ IsLocalRing.maximalIdeal S :=
      X_mem_maximalIdeal_mvPowerSeries ZLocThree (0 : Fin 1)
    rw [hbot, Submodule.mem_bot] at hX
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1)) hX
    simp at hc
  have hnot_free : ¬ Module.Free S M := fun _ ↦
    hann_ne (AuslanderBuchsbaumFreeness.annihilator_eq_bot_of_free_nontrivial (S := S) (M := M))
  have hnot_reg : ¬ RingTheory.Sequence.IsWeaklyRegular M
      (coordVarList ZLocThree 1 ++ [MvPowerSeries.C (algebraMap ℤ ZLocThree 3)]) := fun hr ↦
    hnot_free (free_mvPowerSeries_of_maximalIdeal_eq_ofList maximalIdeal_atPrime_three_eq_ofList hr)
  exact ⟨hnot_reg, hnot_free, hann_ne⟩

/-- **Sharpness Counterexample (b)**: principal ultrafilter `pure N₀` versus `hyperfilter ℕ`. -/
theorem sharpness_principal_ultrafilter_vs_hyperfilter (N₀ m : ℕ) :
    ¬ IsNonPrincipalUltrafilter (pure N₀) ∧
      (¬ ∀ ⦃m₁ m₂ : ℕ⦄ (h : m₁ ≤ m₂), constZModTwoTransition h
        (ultrafilterStabilize (pure N₀) (fun N ↦ truncatedDiagApprox N m₂)) =
        ultrafilterStabilize (pure N₀) (fun N ↦ truncatedDiagApprox N m₁)) ∧
      limitProj constZModTwoTransition m
        (truncatedDiagPatchedSection (Filter.hyperfilter ℕ)
          isNonPrincipalUltrafilter_hyperfilter) = 1 :=
  ⟨not_isNonPrincipalUltrafilter_pure N₀, not_compatible_ultrafilterStabilize_pure N₀,
    limitProj_truncatedDiagPatchedSection (Filter.hyperfilter ℕ)
      isNonPrincipalUltrafilter_hyperfilter m⟩

/-- **Sharpness Counterexample (c)**: `ZMod 4` base-sequence regularity failure in both orders. -/
theorem sharpness_zmod_four_base_sequence :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin 1) (ZMod 4))
        ([MvPowerSeries.X (0 : Fin 1)] : List (MvPowerSeries (Fin 1) (ZMod 4))) ∧
      ¬ RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin 1) (ZMod 4))
        ([MvPowerSeries.C (2 : ZMod 4), MvPowerSeries.X (0 : Fin 1)] :
          List (MvPowerSeries (Fin 1) (ZMod 4))) ∧
      ¬ RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin 1) (ZMod 4))
        ([MvPowerSeries.X (0 : Fin 1), MvPowerSeries.C (2 : ZMod 4)] :
          List (MvPowerSeries (Fin 1) (ZMod 4))) :=
  ⟨isRegular_singleton_X_zero_zmod_four,
    not_isWeaklyRegular_C_two_X_zmod_four, not_isWeaklyRegular_X_C_two_zmod_four⟩

/-- **Sharpness Counterexample (d)**: quadratic branched cover $\mathbb{Q}[Y] \to \mathbb{Q}[X]$
($Y \mapsto X^2$). -/
theorem sharpness_branched_cover_surjectivity_and_reducedness :
    ¬ Function.Surjective branchedCoverRingHom ∧
      Nonempty (Module.Basis (Fin 2) (MvPolynomial Unit ℚ) (Polynomial ℚ)) ∧
      Module.annihilator (Polynomial ℚ) (Polynomial ℚ) = ⊥ ∧
      Function.Surjective branchedHeckeHom ∧
      RingHom.ker branchedHeckeHom ≤ nilradical BranchedSpecialFiber ∧
      ∀ p : ℕ, Nat.Prime p →
        ¬ IsReduced (Localization.Away (p : BranchedSpecialFiber)) ∧
          ¬ Function.Injective (awayMap branchedHeckeHom (p : BranchedSpecialFiber)) := by
  obtain ⟨_, hann, hsurj, hnil, haway⟩ := branchedDoubleCover_counterexample
  exact ⟨not_surjective_branchedCoverRingHom,
    exists_basis_fin_two_branchedDoubleCover, hann, hsurj, hnil, haway⟩

end ConcreteArithmeticWitnesses

/-! ### 5. Full Taylor–Wiles Auxiliary Prime and Diamond–Fujiwara Patching Synthesis -/

section TaylorWilesDiamondFujiwaraSynthesis
open NumberTheory GaloisDeformation SelmerAnnihilation
open TauCeti.Deformation (SatisfiesH4)
attribute [local instance] ThorneAdequacy.fact_prime_five

/-- **Unified Taylor–Wiles Auxiliary Prime Supply and Diamond–Fujiwara Integral Modularity Theorem**
(`\label{thm:dfp-taylor-wiles-diamond-fujiwara-master}`): combines `IsThorneAdequate k ρ₀.range`,
level-$N$ Taylor–Wiles dual Selmer annihilation (`exists_level_taylorWiles_prime_family`) preserving
the exact primal tangent rank `g = dim_k S(L)`, and smooth DVR patching over
`MvPowerSeries (Fin (Module.finrank k (selmerModule loc L))) O` (`R_inf ≃+* O⟦Y_0, …, Y_{g-1}⟧`,
`R_∅ ≃+* HeckeT`, and Multiplicity One). -/
theorem taylorWiles_diamondFujiwara_integral_modularity
    {k Λ G V : Type*} {Hloc HlocDual : V → Type*} {Hglob HglobDual : Type*} [Field k]
    [CommRing Λ] [Algebra Λ k] [Group G] {n : ℕ} {ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) k}
    [∀ v, AddCommGroup (Hloc v)] [∀ v, Module k (Hloc v)]
    [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module k (HlocDual v)]
    [AddCommGroup Hglob] [Module k Hglob] [AddCommGroup HglobDual] [Module k HglobDual]
    (hρ₀ : ThorneAdequacy.IsThorneAdequate k ρ₀.range) (hn : (n : k) ≠ 0)
    (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k) (loc : ∀ v : V, Hglob →ₗ[k] Hloc v)
    (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (L : LinearSelmerStructure k Hloc) (twLine : ∀ v : V, Submodule k (Hloc v))
    [FiniteDimensional k (selmerModule locDual (dualSelmerStructure B L))]
    (hfdLine : ∀ q : V, FiniteDimensional k (twLine q))
    (hLine : ∀ q : V, Module.finrank k (twLine q) ≤ 1) {normAt : V → ℕ} {p : ℕ} (S_bad : Finset V)
    (hSupply : AdmitsLevelAuxiliaryPlace B locDual L twLine normAt p)
    (hGW : ∀ (N : ℕ) (Q : Finset V), Disjoint Q S_bad →
      (∀ q ∈ Q, IsLevelTaylorWilesPlace normAt p N q) →
      Module.finrank k (selmerModule loc (twAugmentedSelmer L twLine Q)) +
        Module.finrank k (selmerModule locDual (dualSelmerStructure B L)) =
      Module.finrank k (selmerModule loc L) +
        Module.finrank k
          (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer L twLine Q))) + Q.card)
    {O R_inf M_inf HeckeT : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing R_inf] [CommRing HeckeT]
    [Algebra (MvPowerSeries (Fin (Module.finrank k (selmerModule loc L))) O) R_inf]
    [AddCommGroup M_inf]
    [Module (MvPowerSeries (Fin (Module.finrank k (selmerModule loc L))) O) M_inf]
    [Module R_inf M_inf]
    [IsScalarTower (MvPowerSeries (Fin (Module.finrank k (selmerModule loc L))) O) R_inf M_inf]
    [Algebra (R_inf ⧸ patchedAugmentationIdeal O
      (Module.finrank k (selmerModule loc L)) R_inf) HeckeT]
    [Module HeckeT (Coinvariants (patchedAugmentationIdeal O
      (Module.finrank k (selmerModule loc L)) R_inf) M_inf)]
    [IsScalarTower (R_inf ⧸ patchedAugmentationIdeal O
      (Module.finrank k (selmerModule loc L)) R_inf) HeckeT
      (Coinvariants (patchedAugmentationIdeal O
        (Module.finrank k (selmerModule loc L)) R_inf) M_inf)]
    [Nontrivial M_inf]
    [Module.Finite (MvPowerSeries (Fin (Module.finrank k (selmerModule loc L))) O) M_inf]
    {ϖ : O} (hϖ : Irreducible ϖ)
    (hreg : RingTheory.Sequence.IsWeaklyRegular M_inf
      (coordVarList O (Module.finrank k (selmerModule loc L)) ++ [MvPowerSeries.C ϖ]))
    (h_surj : Function.Surjective (algebraMap
      (MvPowerSeries (Fin (Module.finrank k (selmerModule loc L))) O) R_inf))
    (hφ : Function.Surjective (algebraMap (R_inf ⧸ patchedAugmentationIdeal O
      (Module.finrank k (selmerModule loc L)) R_inf) HeckeT)) :
    (HasScalarCentralizer ρ₀ ∧ SatisfiesH4 (deformationFunctor (Λ := Λ) ρ₀) ∧
      fixedPointsSubmodule k G (tracelessAdjointSubmodule ρ₀) = ⊥) ∧
    (∃ Q : ℕ → Finset V, ∀ N : ℕ,
      Disjoint (Q N) S_bad ∧
      (Q N).card = Module.finrank k (selmerModule locDual (dualSelmerStructure B L)) ∧
      (∀ q ∈ Q N, IsLevelTaylorWilesPlace normAt p N q) ∧
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer L twLine (Q N))) = ⊥ ∧
      Module.finrank k (selmerModule loc (twAugmentedSelmer L twLine (Q N))) =
        Module.finrank k (selmerModule loc L)) ∧
    (Nonempty (MvPowerSeries (Fin (Module.finrank k (selmerModule loc L))) O ≃+* R_inf) ∧
      Module.Free R_inf M_inf) ∧
    (Nonempty ((R_inf ⧸ patchedAugmentationIdeal O
        (Module.finrank k (selmerModule loc L)) R_inf) ≃+* HeckeT) ∧
      Module.Free HeckeT (Coinvariants (patchedAugmentationIdeal O
        (Module.finrank k (selmerModule loc L)) R_inf) M_inf)) := by
  obtain ⟨⟨hscal, _, hh4, _, hfix⟩, _, _⟩ :=
    AdequateSubgroupSupply.taylorWiles_level_supply_and_balanced_tangent_of_isThorneAdequate
      (Λ := Λ) hρ₀ hn B loc locDual L twLine hfdLine hLine hSupply
  obtain ⟨Q, hQ⟩ := AdequateSubgroupSupply.exists_level_taylorWiles_prime_family
    B loc locDual L twLine hfdLine hLine S_bad hSupply hGW
  obtain ⟨hR, hFreeR, _, hT, hFreeT⟩ :=
    integral_modularity_and_multiplicity_one_dvr hϖ hreg h_surj hφ
  exact ⟨⟨hscal, hh4, hfix⟩, ⟨Q, hQ⟩, ⟨hR, hFreeR⟩, ⟨hT, hFreeT⟩⟩

/-- **Concrete End-to-End Dihedral $D_8(\mathbb{F}_5)$ and $\mathbb{Z}_{(5)}\llbracket Y_0, Y_1
\rrbracket$ Master Witness** (`\label{ex:dfp-dihedral-eight-zloc-five-witness}`): unconditionally
realizes Thorne adequacy on $D_8 \le \mathrm{GL}_2(\mathbb{F}_5)$, level-$N$ Taylor–Wiles prime
supply killing the rank-$2$ mod-$5$ dual Selmer group, and integral DVR modularity + Multiplicity
One over $\mathbb{Z}_{(5)}\llbracket Y_0, Y_1 \rrbracket$. -/
theorem dihedralEight_zlocFive_taylorWiles_patching_witness :
    ThorneAdequacy.IsThorneAdequate (ZMod 5) (ThorneAdequacy.dihedralEightSubgroup (ZMod 5)) ∧
    RegularSemisimpleProjector.IsSplitRegularSemisimple (ZMod 5)
      RegularSemisimpleProjector.frobModFive ∧
    (∀ (N : ℕ) (S_bad : Finset ℕ), ∃ Q_N : Finset ℕ,
      Disjoint Q_N S_bad ∧ Q_N.card = 2 ∧ (∀ q ∈ Q_N, IsLevelTaylorWilesPlace id 5 N q) ∧
      selmerModule zmodFiveSplitLocDual
        (dualSelmerStructure zmodFivePrimePairing
          (twAugmentedSelmer (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ZMod 5))
            zmodFivePrimeLine Q_N)) = ⊥) ∧
    ringKrullDim (MvPowerSeries (Fin 2) ZLocFive) = 3 ∧
    Function.Bijective (zlocFiveHeckeHom 2) ∧
    Module.Free (MvPowerSeries (Fin 2) ZLocFive ⧸
        patchedAugmentationIdeal ZLocFive 2 (MvPowerSeries (Fin 2) ZLocFive))
      (Coinvariants (patchedAugmentationIdeal ZLocFive 2 (MvPowerSeries (Fin 2) ZLocFive))
        (MvPowerSeries (Fin 2) ZLocFive)) := by
  obtain ⟨⟨hadq, _, _, _, _⟩, _, ⟨hfrob, _, _⟩, ⟨_, _, hQ⟩, _⟩ :=
    AdequateSubgroupSupply.dihedralEight_zmod_five_endToEnd_witness
  obtain ⟨hdim, hbij, _, hfree⟩ := zlocFive_fin_two_modularity_witness
  exact ⟨hadq, hfrob, hQ, hdim, hbij, hfree⟩

end TaylorWilesDiamondFujiwaraSynthesis

end NumberTheory.ModularityLifting.DiamondFujiwaraPatching

end
