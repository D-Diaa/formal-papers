/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Building.UnitaryTree
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import PaperLib.RepresentationTheory.EndoscopicOrbitalStabilization.KottwitzTamagawaRatio
public import PaperLib.RepresentationTheory.EndoscopicOrbitalStabilization.UnitaryDualCenter
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pre-Stabilization Adelic Kappa Sum and Kottwitz Obstruction Orthogonality

Develops the abstract harmonic-analysis and finite-abelian character-orthogonality engine
underlying Kottwitz's pre-stabilization formula for the elliptic regular semisimple part of
the Arthur–Selberg trace formula, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Conjugacy orbits and Bochner orbital integrals**: defines the right-coset conjugation orbit
   map `groupConjOrbEval`, Borel orbit measures `GroupOrbitMeasure`, rational Bochner orbital
   integrals `groupOrbitalIntegral`, `groupKappaOrbitalIntegral`, and
   `groupStableOrbitalIntegral`, together with specializations to `BruhatTits.unitaryGroup`.
2. **Kottwitz obstruction group and adelic character orthogonality**: proves
   `adelicKappaAverage_eq_indicator`, defines `localKappaOrbital`, `adelicKappaOrbital`, and
   `adelicCoherentRationalSum`, and proves both the uncancelled intermediate pre-stabilization
   form and the exact cancelled Kottwitz identity `prestabilization_kappa_identity_of_tamagawa`.
3. **Unitary and twisted elliptic tori realizations**: constructs `unitaryObstructionGroup r` of
   cardinality `2 ^ (r - 1)`, proves `kottwitzTamagawaIdentity_unitary` and
   `unitaryPrestabilization_kappa_sum` for $U_{E/F}(n)$, and proves
   `twistedPrestabilization_kappa_sum` for twisted base change $(\mathrm{Res}_{E/F}\mathrm{GL}_n,
   \theta)$ with obstruction group $(\mathbb{Z}^\times)^r$ of cardinality $2^r$.
4. **Concrete positive and negative witnesses**: proves exact two-place identities for unitary
   $r = 2$ ($28 = 28$) and twisted $r = 1$ ($14 = 14$), along with negative sharpness witnesses
   when the global invariant product is nontrivial or a local place invariant is omitted.

## Main declarations

* `AutomorphicForm.groupConjOrbEval`, `AutomorphicForm.GroupOrbitMeasure`,
  `AutomorphicForm.groupOrbitalIntegral`, `AutomorphicForm.groupKappaOrbitalIntegral`,
  `AutomorphicForm.groupStableOrbitalIntegral`, `AutomorphicForm.unitaryGroupConjOrbEval`,
  `AutomorphicForm.unitaryGroupOrbitalIntegral`,
  `AutomorphicForm.unitaryGroup_orbitalIntegral_witness`.
* `AutomorphicForm.adelicKappaAverage`, `AutomorphicForm.adelicKappaAverage_eq_indicator`,
  `AutomorphicForm.localKappaOrbital`, `AutomorphicForm.adelicKappaOrbital`,
  `AutomorphicForm.adelicCoherentRationalSum`,
  `AutomorphicForm.adelicKappaOrbital_sum_eq_card_mul_coherent`,
  `AutomorphicForm.prestabilization_kappa_uncancelled_of_tamagawa`,
  `AutomorphicForm.prestabilization_kappa_identity_of_tamagawa`.
* `AutomorphicForm.unitaryObstructionProdHom`, `AutomorphicForm.unitaryObstructionGroup`,
  `AutomorphicForm.unitaryObstructionGroupMulEquivFin`,
  `AutomorphicForm.natCard_unitaryObstructionGroup`,
  `AutomorphicForm.natCard_dual_unitaryObstructionGroup`,
  `AutomorphicForm.natCard_twistedObstructionGroup`,
  `AutomorphicForm.natCard_dual_twistedObstructionGroup`,
  `AutomorphicForm.kottwitzTamagawaIdentity_unitary`,
  `AutomorphicForm.unitaryPrestabilization_kappa_sum`,
  `AutomorphicForm.kottwitzTamagawaIdentity_twistedResGL`,
  `AutomorphicForm.twistedPrestabilization_kappa_sum`.
* `AutomorphicForm.unitaryPrestabilization_r2_twoPlace_witness`,
  `AutomorphicForm.twistedPrestabilization_r1_twoPlace_witness`,
  `AutomorphicForm.prestabilization_positive_witness`,
  `AutomorphicForm.adelicKappaAverage_negative_and_missing_place_witness`.
-/

public section

open scoped BigOperators Matrix MeasureTheory
open MeasureTheory

namespace AutomorphicForm

universe u v

/-! ### 1. Conjugacy Orbits and Bochner Orbital Integrals -/

section ConjugacyOrbitalIntegrals

/-- Conjugation orbit map $Z_\Gamma(\gamma) \backslash \Gamma \to \Gamma$ sending a right coset
$Z_\Gamma(\gamma) g$ to $g^{-1} \gamma g$. -/
def groupConjOrbEval {Γ : Type u} [Group Γ] (γ : Γ) :
    RightCosetQuotient (Subgroup.centralizer {γ}) → Γ :=
  Quotient.lift (fun g : Γ ↦ g⁻¹ * γ * g) fun a b hab ↦ by
    have hcomm : γ * (b * a⁻¹) = (b * a⁻¹) * γ :=
      (Subgroup.mem_centralizer_iff.mp (QuotientGroup.rightRel_apply.mp hab)) γ
        (Set.mem_singleton γ)
    exact (calc
      b⁻¹ * γ * b = b⁻¹ * (γ * (b * a⁻¹)) * a := by group
      _ = b⁻¹ * ((b * a⁻¹) * γ) * a := by rw [hcomm]
      _ = a⁻¹ * γ * a := by group).symm

theorem groupConjOrbEval_def {Γ : Type u} [Group Γ] (γ : Γ) :
    groupConjOrbEval γ =
      Quotient.lift (fun g : Γ ↦ g⁻¹ * γ * g) fun a b hab ↦ by
        have hcomm : γ * (b * a⁻¹) = (b * a⁻¹) * γ :=
          (Subgroup.mem_centralizer_iff.mp (QuotientGroup.rightRel_apply.mp hab)) γ
            (Set.mem_singleton γ)
        exact (calc
          b⁻¹ * γ * b = b⁻¹ * (γ * (b * a⁻¹)) * a := by group
          _ = b⁻¹ * ((b * a⁻¹) * γ) * a := by rw [hcomm]
          _ = a⁻¹ * γ * a := by group).symm := (rfl)

@[simp, grind =]
theorem groupConjOrbEval_mk {Γ : Type u} [Group Γ] (γ g : Γ) :
    groupConjOrbEval γ
        (Quotient.mk (QuotientGroup.rightRel (Subgroup.centralizer {γ})) g) =
      g⁻¹ * γ * g := (rfl)

/-- The conjugation orbit evaluation map $Z_\Gamma(\gamma) \backslash \Gamma \to \Gamma$ is
injective onto the conjugacy class of $\gamma$. -/
theorem groupConjOrbEval_injective {Γ : Type u} [Group Γ] (γ : Γ) :
    Function.Injective (groupConjOrbEval γ) := by
  intro q₁ q₂ hq
  refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦ ?_) hq
  apply Quotient.sound
  change QuotientGroup.rightRel (Subgroup.centralizer {γ}) a b
  rw [QuotientGroup.rightRel_apply, Subgroup.mem_centralizer_iff]
  intro z hz
  rw [Set.mem_singleton_iff.mp hz]
  simp only [groupConjOrbEval_mk] at hab
  calc
    γ * (b * a⁻¹) = b * (b⁻¹ * γ * b) * a⁻¹ := by group
    _ = b * (a⁻¹ * γ * a) * a⁻¹ := by rw [← hab]
    _ = b * a⁻¹ * γ := by group

@[simp]
theorem groupConjOrbEval_one {Γ : Type u} [Group Γ]
    (q : RightCosetQuotient (Subgroup.centralizer {(1 : Γ)})) :
    groupConjOrbEval (1 : Γ) q = 1 :=
  Quotient.inductionOn q fun g ↦ by simp

theorem groupConjOrbEval_eq_self_of_mem_center {Γ : Type u} [Group Γ] {γ : Γ}
    (hγ : γ ∈ Subgroup.center Γ) (q : RightCosetQuotient (Subgroup.centralizer {γ})) :
    groupConjOrbEval γ q = γ :=
  Quotient.inductionOn q fun g ↦ by
    have hcomm : γ * g = g * γ := (Subgroup.mem_center_iff.mp hγ g).symm
    calc
      g⁻¹ * γ * g = g⁻¹ * (γ * g) := mul_assoc _ _ _
      _ = g⁻¹ * (g * γ) := by rw [hcomm]
      _ = γ := inv_mul_cancel_left g γ

/-- Borel measure on the conjugation orbit quotient $Z_\Gamma(\gamma) \backslash \Gamma$. -/
abbrev GroupOrbitMeasure {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (γ : Γ) : Type u :=
  @Measure (RightCosetQuotient (Subgroup.centralizer {γ})) (borel _)

/-- Rational orbital integral
$O_\gamma(f, \mu) = \int_{Z_\Gamma(\gamma) \backslash \Gamma} f(g^{-1}\gamma g)\,\mathrm{d}\mu$
as a Borel Bochner integral. -/
noncomputable def groupOrbitalIntegral {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (γ : Γ) (f : Γ → ℂ) (μ : GroupOrbitMeasure γ) : ℂ :=
  @MeasureTheory.integral _ ℂ _ _ (borel _) μ (fun q ↦ f (groupConjOrbEval γ q))

theorem groupOrbitalIntegral_def {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (γ : Γ) (f : Γ → ℂ) (μ : GroupOrbitMeasure γ) :
    groupOrbitalIntegral γ f μ =
      @MeasureTheory.integral _ ℂ _ _ (borel _) μ (fun q ↦ f (groupConjOrbEval γ q)) := (rfl)

/-- Vanishing of the rational orbital integral of $0$. -/
@[simp]
theorem groupOrbitalIntegral_zero {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (γ : Γ) (μ : GroupOrbitMeasure γ) :
    groupOrbitalIntegral γ 0 μ = 0 :=
  let _ : MeasurableSpace (RightCosetQuotient (Subgroup.centralizer {γ})) := borel _
  MeasureTheory.integral_zero _ _

/-- Complex scalar linearity of rational orbital integrals. -/
@[simp]
theorem groupOrbitalIntegral_smul {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (γ : Γ) (c : ℂ) (f : Γ → ℂ) (μ : GroupOrbitMeasure γ) :
    groupOrbitalIntegral γ (c • f) μ = c * groupOrbitalIntegral γ f μ := by
  let _ : MeasurableSpace (RightCosetQuotient (Subgroup.centralizer {γ})) := borel _
  simpa [groupOrbitalIntegral_def, smul_eq_mul] using
    MeasureTheory.integral_smul c (fun q ↦ f (groupConjOrbEval γ q)) (μ := μ)

/-- Additivity of rational orbital integrals on integrable test functions. -/
@[simp]
theorem groupOrbitalIntegral_add {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (γ : Γ) {f₁ f₂ : Γ → ℂ} {μ : GroupOrbitMeasure γ}
    (h₁ : Integrable[borel _] (fun q ↦ f₁ (groupConjOrbEval γ q)) μ)
    (h₂ : Integrable[borel _] (fun q ↦ f₂ (groupConjOrbEval γ q)) μ) :
    groupOrbitalIntegral γ (f₁ + f₂) μ =
      groupOrbitalIntegral γ f₁ μ + groupOrbitalIntegral γ f₂ μ :=
  let _ : MeasurableSpace (RightCosetQuotient (Subgroup.centralizer {γ})) := borel _
  MeasureTheory.integral_add h₁ h₂

/-- Negation linearity of rational orbital integrals. -/
theorem groupOrbitalIntegral_neg {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (γ : Γ) (f : Γ → ℂ) (μ : GroupOrbitMeasure γ) :
    groupOrbitalIntegral γ (-f) μ = -groupOrbitalIntegral γ f μ :=
  let _ : MeasurableSpace (RightCosetQuotient (Subgroup.centralizer {γ})) := borel _
  MeasureTheory.integral_neg (fun q ↦ f (groupConjOrbEval γ q))

/-- Subtraction linearity of rational orbital integrals on integrable test functions. -/
theorem groupOrbitalIntegral_sub {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (γ : Γ) {f₁ f₂ : Γ → ℂ} {μ : GroupOrbitMeasure γ}
    (h₁ : Integrable[borel _] (fun q ↦ f₁ (groupConjOrbEval γ q)) μ)
    (h₂ : Integrable[borel _] (fun q ↦ f₂ (groupConjOrbEval γ q)) μ) :
    groupOrbitalIntegral γ (f₁ - f₂) μ =
      groupOrbitalIntegral γ f₁ μ - groupOrbitalIntegral γ f₂ μ :=
  let _ : MeasurableSpace (RightCosetQuotient (Subgroup.centralizer {γ})) := borel _
  MeasureTheory.integral_sub h₁ h₂

/-- If $f$ vanishes on the entire rational conjugacy class of $\gamma$, then
$O_\gamma(f, \mu) = 0$. -/
theorem groupOrbitalIntegral_eq_zero_of_disjoint {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (γ : Γ) (f : Γ → ℂ) (μ : GroupOrbitMeasure γ) (h : ∀ g : Γ, f (g⁻¹ * γ * g) = 0) :
    groupOrbitalIntegral γ f μ = 0 := by
  let _ : MeasurableSpace (RightCosetQuotient (Subgroup.centralizer {γ})) := borel _
  rw [groupOrbitalIntegral_def, show (fun q ↦ f (groupConjOrbEval γ q)) = 0 from
    funext fun q ↦ Quotient.inductionOn q fun g ↦ h g]
  exact MeasureTheory.integral_zero _ _

/-- Evaluation of a rational orbital integral against a Dirac orbit measure at a representative
$g \in \Gamma$ when the descended integrand is Borel strongly measurable. -/
theorem groupOrbitalIntegral_dirac_mk {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (γ g : Γ) {f : Γ → ℂ}
    (hf : @MeasureTheory.StronglyMeasurable _ _ _ (borel _)
      (fun q ↦ f (groupConjOrbEval γ q))) :
    groupOrbitalIntegral γ f
        (@Measure.dirac _ (borel _)
          (Quotient.mk (QuotientGroup.rightRel (Subgroup.centralizer {γ})) g)) =
      f (g⁻¹ * γ * g) := by
  let _ : MeasurableSpace (RightCosetQuotient (Subgroup.centralizer {γ})) := borel _
  rw [groupOrbitalIntegral_def, MeasureTheory.integral_dirac' _ _ hf, groupConjOrbEval_mk]

/-- Abstract $\kappa$-orbital integral
$O_\gamma^\kappa(f, \mu) = \sum_i \kappa(i)\, O_{\gamma_i}(f, \mu_i)$ over an indexed family
of representatives inside a stable conjugacy class. -/
noncomputable def groupKappaOrbitalIntegral {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {I : Type v} (rep : I → Γ) (κ : I → ℂ) (f : Γ → ℂ)
    (μ : ∀ i : I, GroupOrbitMeasure (rep i)) : ℂ :=
  ∑' i : I, κ i * groupOrbitalIntegral (rep i) f (μ i)

theorem groupKappaOrbitalIntegral_def {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {I : Type v} (rep : I → Γ) (κ : I → ℂ) (f : Γ → ℂ)
    (μ : ∀ i : I, GroupOrbitMeasure (rep i)) :
    groupKappaOrbitalIntegral rep κ f μ =
      ∑' i : I, κ i * groupOrbitalIntegral (rep i) f (μ i) := (rfl)

@[simp]
theorem groupKappaOrbitalIntegral_zero {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {I : Type v} (rep : I → Γ) (κ : I → ℂ) (μ : ∀ i : I, GroupOrbitMeasure (rep i)) :
    groupKappaOrbitalIntegral rep κ 0 μ = 0 := by
  simp [groupKappaOrbitalIntegral_def]

@[simp]
theorem groupKappaOrbitalIntegral_smul {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {I : Type v} (rep : I → Γ) (κ : I → ℂ) (a : ℂ) (f : Γ → ℂ)
    (μ : ∀ i : I, GroupOrbitMeasure (rep i)) :
    groupKappaOrbitalIntegral rep κ (a • f) μ = a * groupKappaOrbitalIntegral rep κ f μ := by
  simp only [groupKappaOrbitalIntegral_def, groupOrbitalIntegral_smul]
  rw [← tsum_mul_left]
  congr 1; ext i; ring

theorem groupKappaOrbitalIntegral_eq_sum {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {I : Type v} [Fintype I] (rep : I → Γ) (κ : I → ℂ) (f : Γ → ℂ)
    (μ : ∀ i : I, GroupOrbitMeasure (rep i)) :
    groupKappaOrbitalIntegral rep κ f μ =
      ∑ i : I, κ i * groupOrbitalIntegral (rep i) f (μ i) :=
  tsum_eq_sum fun _ h ↦ absurd (Finset.mem_univ _) h

theorem groupKappaOrbitalIntegral_eq_zero_of_disjoint {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {I : Type v} (rep : I → Γ) (κ : I → ℂ) (f : Γ → ℂ)
    (μ : ∀ i : I, GroupOrbitMeasure (rep i))
    (h : ∀ (i : I) (g : Γ), f (g⁻¹ * rep i * g) = 0) :
    groupKappaOrbitalIntegral rep κ f μ = 0 := by
  rw [groupKappaOrbitalIntegral_def]
  simp_rw [fun i ↦ groupOrbitalIntegral_eq_zero_of_disjoint (rep i) f (μ i) (h i), mul_zero,
    tsum_zero]

/-- Abstract stable orbital integral
$SO_\gamma(f, \mu) = O_\gamma^1(f, \mu) = \sum_i O_{\gamma_i}(f, \mu_i)$. -/
noncomputable def groupStableOrbitalIntegral {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {I : Type v} (rep : I → Γ) (f : Γ → ℂ)
    (μ : ∀ i : I, GroupOrbitMeasure (rep i)) : ℂ :=
  groupKappaOrbitalIntegral rep (fun _ ↦ 1) f μ

theorem groupStableOrbitalIntegral_def {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {I : Type v} (rep : I → Γ) (f : Γ → ℂ) (μ : ∀ i : I, GroupOrbitMeasure (rep i)) :
    groupStableOrbitalIntegral rep f μ = groupKappaOrbitalIntegral rep (fun _ ↦ 1) f μ := (rfl)

@[simp]
theorem groupStableOrbitalIntegral_zero {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {I : Type v} (rep : I → Γ) (μ : ∀ i : I, GroupOrbitMeasure (rep i)) :
    groupStableOrbitalIntegral rep 0 μ = 0 := by
  simp [groupStableOrbitalIntegral_def]

@[simp]
theorem groupStableOrbitalIntegral_smul {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {I : Type v} (rep : I → Γ) (a : ℂ) (f : Γ → ℂ)
    (μ : ∀ i : I, GroupOrbitMeasure (rep i)) :
    groupStableOrbitalIntegral rep (a • f) μ = a * groupStableOrbitalIntegral rep f μ :=
  groupKappaOrbitalIntegral_smul rep (fun _ ↦ 1) a f μ

theorem groupStableOrbitalIntegral_eq_sum {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {I : Type v} [Fintype I] (rep : I → Γ) (f : Γ → ℂ)
    (μ : ∀ i : I, GroupOrbitMeasure (rep i)) :
    groupStableOrbitalIntegral rep f μ =
      ∑ i : I, groupOrbitalIntegral (rep i) f (μ i) := by
  rw [groupStableOrbitalIntegral_def, groupKappaOrbitalIntegral_eq_sum]
  simp

theorem groupStableOrbitalIntegral_eq_orbitalIntegral_of_subsingleton
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {I : Type v} [Subsingleton I]
    (i₀ : I) (rep : I → Γ) (f : Γ → ℂ) (μ : ∀ i : I, GroupOrbitMeasure (rep i)) :
    groupStableOrbitalIntegral rep f μ = groupOrbitalIntegral (rep i₀) f (μ i₀) := by
  rw [groupStableOrbitalIntegral_def, groupKappaOrbitalIntegral_def]
  simpa using tsum_eq_single i₀ fun i hi ↦ absurd (Subsingleton.elim i i₀) hi

theorem groupStableOrbitalIntegral_eq_zero_of_disjoint
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {I : Type v} (rep : I → Γ) (f : Γ → ℂ)
    (μ : ∀ i : I, GroupOrbitMeasure (rep i))
    (h : ∀ (i : I) (g : Γ), f (g⁻¹ * rep i * g) = 0) :
    groupStableOrbitalIntegral rep f μ = 0 :=
  groupKappaOrbitalIntegral_eq_zero_of_disjoint rep (fun _ ↦ 1) f μ h

/-! #### Specialization to `BruhatTits.unitaryGroup` -/

/-- Conjugation orbit evaluation map specialized to a Bruhat–Tits unitary group
`BruhatTits.unitaryGroup σ H`. -/
def unitaryGroupConjOrbEval {K : Type u} [CommRing K] {n : ℕ} (σ : K →+* K)
    (H : Matrix (Fin n) (Fin n) K) (γ : BruhatTits.unitaryGroup σ H) :
    RightCosetQuotient (Subgroup.centralizer {γ}) → BruhatTits.unitaryGroup σ H :=
  groupConjOrbEval γ

theorem unitaryGroupConjOrbEval_def {K : Type u} [CommRing K] {n : ℕ} (σ : K →+* K)
    (H : Matrix (Fin n) (Fin n) K) (γ : BruhatTits.unitaryGroup σ H) :
    unitaryGroupConjOrbEval σ H γ = groupConjOrbEval γ := (rfl)

/-- Rational orbital integral specialized to a Bruhat–Tits unitary group
`BruhatTits.unitaryGroup σ H` over a topological ring `K`. -/
noncomputable def unitaryGroupOrbitalIntegral {K : Type u} [CommRing K] [TopologicalSpace K]
    {n : ℕ} (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K)
    (γ : BruhatTits.unitaryGroup σ H) (f : BruhatTits.unitaryGroup σ H → ℂ)
    (μ : GroupOrbitMeasure γ) : ℂ :=
  groupOrbitalIntegral γ f μ

theorem unitaryGroupOrbitalIntegral_def {K : Type u} [CommRing K] [TopologicalSpace K]
    {n : ℕ} (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K)
    (γ : BruhatTits.unitaryGroup σ H) (f : BruhatTits.unitaryGroup σ H → ℂ)
    (μ : GroupOrbitMeasure γ) :
    unitaryGroupOrbitalIntegral σ H γ f μ = groupOrbitalIntegral γ f μ := (rfl)

/-- Concrete specialization witness on `BruhatTits.unitaryGroup (starRingEnd ℂ) 1` (compact
$U(2)$) and on `BruhatTits.unitaryGroup (RingHom.id ℚ) 1` ($O(3, \mathbb{Q})$):
conjugation orbit evaluation preserves central elements, acts nontrivially on a diagonal half-turn
conjugated by a cyclic permutation in $O(3, \mathbb{Q})$, and evaluates constant test functions
against a Dirac orbit measure. -/
theorem unitaryGroup_orbitalIntegral_witness :
    (∀ (γ : BruhatTits.unitaryGroup (starRingEnd ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)),
      γ ∈ Subgroup.center (BruhatTits.unitaryGroup (starRingEnd ℂ) 1) →
      ∀ q : RightCosetQuotient (Subgroup.centralizer {γ}),
        unitaryGroupConjOrbEval (starRingEnd ℂ) 1 γ q = γ) ∧
    (∃ (γ g : BruhatTits.unitaryGroup (RingHom.id ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ)),
      unitaryGroupConjOrbEval (RingHom.id ℚ) 1 γ
          (Quotient.mk (QuotientGroup.rightRel _) g) ≠ γ) ∧
    (let U := BruhatTits.unitaryGroup (starRingEnd ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)
     let γ : U := 1
     let μ : GroupOrbitMeasure γ :=
       @Measure.dirac _ (borel _) (Quotient.mk (QuotientGroup.rightRel _) (1 : U))
     unitaryGroupOrbitalIntegral (starRingEnd ℂ) 1 γ (fun _ ↦ (7 : ℂ)) μ = 7) ∧
    (let O3 := BruhatTits.unitaryGroup (RingHom.id ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ)
     let γ : O3 := 1
     let μ : GroupOrbitMeasure γ :=
       @Measure.dirac _ (borel _) (Quotient.mk (QuotientGroup.rightRel _) (1 : O3))
     unitaryGroupOrbitalIntegral (RingHom.id ℚ) 1 γ (fun _ ↦ (5 : ℂ)) μ = 5) := by
  refine ⟨fun γ hγ q ↦ groupConjOrbEval_eq_self_of_mem_center hγ q, ?_, ?_, ?_⟩
  · let γ : BruhatTits.unitaryGroup (RingHom.id ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ) :=
      ⟨⟨Matrix.diagonal ![(-1 : ℚ), -1, 1], Matrix.diagonal ![(-1 : ℚ), -1, 1], by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j; fin_cases i <;> fin_cases j <;> norm_num, by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j; fin_cases i <;> fin_cases j <;> norm_num⟩, by
        rw [BruhatTits.mem_unitaryGroup_iff]
        change (Matrix.diagonal ![(-1 : ℚ), -1, 1])ᵀ * 1 *
            Matrix.diagonal ![(-1 : ℚ), -1, 1] = 1
        rw [Matrix.diagonal_transpose, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        ext i j; fin_cases i <;> fin_cases j <;> norm_num⟩
    let g : BruhatTits.unitaryGroup (RingHom.id ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ) :=
      ⟨⟨Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]],
          Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], by
          ext i j; fin_cases i <;> fin_cases j <;>
            norm_num [Matrix.mul_apply, Fin.sum_univ_three], by
          ext i j; fin_cases i <;> fin_cases j <;>
            norm_num [Matrix.mul_apply, Fin.sum_univ_three]⟩, by
        rw [BruhatTits.mem_unitaryGroup_iff]
        change (Matrix.of ![![(0 : ℚ), 1, 0], ![0, 0, 1], ![1, 0, 0]])ᵀ * 1 *
            Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] = 1
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.mul_apply, Fin.sum_univ_three]⟩
    refine ⟨γ, g, fun h ↦ ?_⟩
    rw [unitaryGroupConjOrbEval_def, groupConjOrbEval_mk] at h
    have h00 := congrFun (congrFun (congrArg
      (fun x : BruhatTits.unitaryGroup (RingHom.id ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ) ↦
        (x.1 : Matrix (Fin 3) (Fin 3) ℚ)) h) 0) 0
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul,
      γ, g, Matrix.mul_apply, Fin.sum_univ_three] at h00
    norm_num at h00
  · intro U γ μ
    have hmeas : @MeasureTheory.StronglyMeasurable _ _ _ (borel _)
        (fun _ : RightCosetQuotient (Subgroup.centralizer {γ}) ↦ (7 : ℂ)) :=
      @stronglyMeasurable_const _ _ (borel _) _ _
    simpa [unitaryGroupOrbitalIntegral_def] using
      groupOrbitalIntegral_dirac_mk γ (1 : U) (f := fun _ ↦ (7 : ℂ)) hmeas
  · intro O3 γ μ
    have hmeas : @MeasureTheory.StronglyMeasurable _ _ _ (borel _)
        (fun _ : RightCosetQuotient (Subgroup.centralizer {γ}) ↦ (5 : ℂ)) :=
      @stronglyMeasurable_const _ _ (borel _) _ _
    simpa [unitaryGroupOrbitalIntegral_def] using
      groupOrbitalIntegral_dirac_mk γ (1 : O3) (f := fun _ ↦ (5 : ℂ)) hmeas

end ConjugacyOrbitalIntegrals

/-! ### 2. Kottwitz Obstruction Group and Adelic Character Orthogonality -/

section AdelicKappaOrthogonality

private lemma hasEnoughRootsOfUnity_complex_exponent (G : Type*) [Group G] [Finite G] :
    HasEnoughRootsOfUnity ℂ (Monoid.exponent G) := by
  have hne : Monoid.exponent G ≠ 0 := by
    have hfin := Fintype.ofFinite G
    intro h
    have hdvd : Monoid.exponent G ∣ Fintype.card G :=
      Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ pow_card_eq_one
    rw [h, zero_dvd_iff] at hdvd
    exact Fintype.card_ne_zero hdvd
  exact ⟨⟨_, Complex.isPrimitiveRoot_exp (Monoid.exponent G) hne⟩,
    rootsOfUnity.isCyclic ℂ (Monoid.exponent G)⟩

/-- Adelic $\kappa$-character average
$|\mathfrak{K}|^{-1} \sum_{\kappa \in \widehat{\mathfrak{K}}} \prod_{v \in S}
\kappa(\mathrm{inv}_v)$
attached to a finite abelian obstruction group $\mathfrak{K}$ and a finite set of places $S$. -/
noncomputable def adelicKappaAverage {V : Type*} {Obs : Type u}
    [CommGroup Obs] [Fintype Obs] (S : Finset V) (inv : V → Obs) : ℂ :=
  (Nat.card Obs : ℂ)⁻¹ * ∑ κ : Obs →* ℂˣ, ∏ v ∈ S, (κ (inv v) : ℂ)

theorem adelicKappaAverage_def {V : Type*} {Obs : Type u}
    [CommGroup Obs] [Fintype Obs] (S : Finset V) (inv : V → Obs) :
    adelicKappaAverage S inv =
      (Nat.card Obs : ℂ)⁻¹ * ∑ κ : Obs →* ℂˣ, ∏ v ∈ S, (κ (inv v) : ℂ) := (rfl)

@[simp]
theorem adelicKappaAverage_empty {V : Type*} {Obs : Type u}
    [CommGroup Obs] [Fintype Obs] (inv : V → Obs) :
    adelicKappaAverage (∅ : Finset V) inv = 1 := by
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Obs) :=
    hasEnoughRootsOfUnity_complex_exponent Obs
  have hcard_dual : Fintype.card (Obs →* ℂˣ) = Nat.card Obs := by
    simpa [Nat.card_eq_fintype_card] using CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Obs ℂ
  simp [adelicKappaAverage_def, hcard_dual]

/-- **Adelic character orthogonality indicator**: averaging $\prod_{v \in S} \kappa(\mathrm{inv}_v)$
over all $\kappa \in \widehat{\mathfrak{K}}$ gives $1$ if $\prod_{v \in S} \mathrm{inv}_v = 1$ and
$0$ otherwise. -/
theorem adelicKappaAverage_eq_indicator {V : Type*} {Obs : Type u}
    [CommGroup Obs] [Fintype Obs] [DecidableEq Obs] (S : Finset V) (inv : V → Obs) :
    adelicKappaAverage S inv = if (∏ v ∈ S, inv v) = 1 then 1 else 0 := by
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Obs) :=
    hasEnoughRootsOfUnity_complex_exponent Obs
  rw [adelicKappaAverage_def]
  have hprod (κ : Obs →* ℂˣ) :
      ∏ v ∈ S, (κ (inv v) : ℂ) = (κ (∏ v ∈ S, inv v) : ℂ) := by
    simp
  simp_rw [hprod]
  rw [CommGroup.sum_monoidHom_apply_eq_ite (∏ v ∈ S, inv v)]
  split_ifs with h
  · simp
  · simp

theorem adelicKappaAverage_eq_one_of_prod_eq_one {V : Type*} {Obs : Type u}
    [CommGroup Obs] [Fintype Obs] (S : Finset V) (inv : V → Obs)
    (h : ∏ v ∈ S, inv v = 1) :
    adelicKappaAverage S inv = 1 := by
  classical
  rw [adelicKappaAverage_eq_indicator]
  simp [h]

theorem adelicKappaAverage_eq_zero_of_prod_ne_one {V : Type*} {Obs : Type u}
    [CommGroup Obs] [Fintype Obs] (S : Finset V) (inv : V → Obs)
    (h : ∏ v ∈ S, inv v ≠ 1) :
    adelicKappaAverage S inv = 0 := by
  classical
  rw [adelicKappaAverage_eq_indicator]
  simp [h]

/-- Local $\kappa$-orbital integral $\sum_{c \in C_v} \kappa(\mathrm{inv}_v(c))\, O_c(f_v)$
at a single place $v$. -/
def localKappaOrbital {C : Type*} [Fintype C] {Obs : Type u} [CommGroup Obs]
    (inv : C → Obs) (orb : C → ℂ) (κ : Obs →* ℂˣ) : ℂ :=
  ∑ c : C, (κ (inv c) : ℂ) * orb c

theorem localKappaOrbital_def {C : Type*} [Fintype C] {Obs : Type u} [CommGroup Obs]
    (inv : C → Obs) (orb : C → ℂ) (κ : Obs →* ℂˣ) :
    localKappaOrbital inv orb κ = ∑ c : C, (κ (inv c) : ℂ) * orb c := (rfl)

@[simp]
theorem localKappaOrbital_one {C : Type*} [Fintype C] {Obs : Type u} [CommGroup Obs]
    (inv : C → Obs) (orb : C → ℂ) :
    localKappaOrbital inv orb (1 : Obs →* ℂˣ) = ∑ c : C, orb c := by
  simp [localKappaOrbital_def]

@[simp]
theorem localKappaOrbital_zero {C : Type*} [Fintype C] {Obs : Type u} [CommGroup Obs]
    (inv : C → Obs) (κ : Obs →* ℂˣ) :
    localKappaOrbital inv (0 : C → ℂ) κ = 0 := by
  simp [localKappaOrbital_def]

/-- Adelic $\kappa$-orbital product over places $v \in S$:
$O_{\gamma}^{\kappa, S}(f) = \prod_{v \in S} \sum_{c_v \in C_v} \kappa(\mathrm{inv}_v(c_v))\,
O_{c_v}(f_v)$. -/
def adelicKappaOrbital {V : Type*} {C : V → Type*} [∀ v, Fintype (C v)]
    {Obs : Type u} [CommGroup Obs] (S : Finset V)
    (inv : ∀ v : V, C v → Obs) (orb : ∀ v : V, C v → ℂ) (κ : Obs →* ℂˣ) : ℂ :=
  ∏ v ∈ S, localKappaOrbital (inv v) (orb v) κ

theorem adelicKappaOrbital_def {V : Type*} {C : V → Type*} [∀ v, Fintype (C v)]
    {Obs : Type u} [CommGroup Obs] (S : Finset V)
    (inv : ∀ v : V, C v → Obs) (orb : ∀ v : V, C v → ℂ) (κ : Obs →* ℂˣ) :
    adelicKappaOrbital S inv orb κ = ∏ v ∈ S, localKappaOrbital (inv v) (orb v) κ := (rfl)

@[simp]
theorem adelicKappaOrbital_empty {V : Type*} {C : V → Type*} [∀ v, Fintype (C v)]
    {Obs : Type u} [CommGroup Obs] (inv : ∀ v : V, C v → Obs) (orb : ∀ v : V, C v → ℂ)
    (κ : Obs →* ℂˣ) :
    adelicKappaOrbital (∅ : Finset V) inv orb κ = 1 := by
  simp [adelicKappaOrbital_def]

@[simp]
theorem adelicKappaOrbital_one {V : Type*} {C : V → Type*} [∀ v, Fintype (C v)]
    {Obs : Type u} [CommGroup Obs] (S : Finset V)
    (inv : ∀ v : V, C v → Obs) (orb : ∀ v : V, C v → ℂ) :
    adelicKappaOrbital S inv orb (1 : Obs →* ℂˣ) = ∏ v ∈ S, ∑ c : C v, orb v c := by
  simp [adelicKappaOrbital_def]

/-- Global coherent rational orbital sum over tuples $(c_v)_{v \in S} \in \prod_{v \in S} C_v$
satisfying the Kottwitz coherence condition $\prod_{v \in S} \mathrm{inv}_v(c_v) = 1$. -/
noncomputable def adelicCoherentRationalSum {V : Type*} {C : V → Type*} [∀ v, Fintype (C v)]
    {Obs : Type u} [CommGroup Obs] [DecidableEq Obs] (S : Finset V)
    (inv : ∀ v : V, C v → Obs) (orb : ∀ v : V, C v → ℂ) : ℂ :=
  let _ : DecidableEq S := Classical.decEq S
  ∑ c ∈ Finset.univ.filter (fun c : ∀ v : S, C v.1 ↦ (∏ v : S, inv v.1 (c v)) = 1),
    ∏ v : S, orb v.1 (c v)

theorem adelicCoherentRationalSum_def {V : Type*} {C : V → Type*} [∀ v, Fintype (C v)]
    {Obs : Type u} [CommGroup Obs] [DecidableEq Obs] (S : Finset V)
    (inv : ∀ v : V, C v → Obs) (orb : ∀ v : V, C v → ℂ) :
    adelicCoherentRationalSum S inv orb =
      let _ : DecidableEq S := Classical.decEq S
      ∑ c ∈ Finset.univ.filter (fun c : ∀ v : S, C v.1 ↦ (∏ v : S, inv v.1 (c v)) = 1),
        ∏ v : S, orb v.1 (c v) := (rfl)

theorem adelicCoherentRationalSum_eq_sum_ite {V : Type*} [DecidableEq V] {C : V → Type*}
    [∀ v, Fintype (C v)] {Obs : Type u} [CommGroup Obs] [DecidableEq Obs] (S : Finset V)
    (inv : ∀ v : V, C v → Obs) (orb : ∀ v : V, C v → ℂ) :
    adelicCoherentRationalSum S inv orb =
      ∑ c : ∀ v : S, C v.1,
        if (∏ v : S, inv v.1 (c v)) = 1 then ∏ v : S, orb v.1 (c v) else 0 := by
  rw [adelicCoherentRationalSum_def]
  dsimp only
  rw [Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext c
  simp

/-- **Kottwitz Fourier inversion identity**: summing the adelic $\kappa$-orbital product over all
$\kappa \in \widehat{\mathfrak{K}}$ recovers $|\mathfrak{K}|$ times the coherent rational
orbital sum. -/
theorem adelicKappaOrbital_sum_eq_card_mul_coherent {V : Type*} {C : V → Type*}
    [∀ v, Fintype (C v)] {Obs : Type u} [CommGroup Obs] [Finite Obs] [DecidableEq Obs]
    (S : Finset V) (inv : ∀ v : V, C v → Obs) (orb : ∀ v : V, C v → ℂ) :
    ∑ κ : Obs →* ℂˣ, adelicKappaOrbital S inv orb κ =
      (Nat.card Obs : ℂ) * adelicCoherentRationalSum S inv orb := by
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Obs) :=
    hasEnoughRootsOfUnity_complex_exponent Obs
  let _ : DecidableEq V := Classical.decEq V
  have hexp (κ : Obs →* ℂˣ) :
      adelicKappaOrbital S inv orb κ =
        ∑ c : ∀ v : S, C v.1,
          (κ (∏ v : S, inv v.1 (c v)) : ℂ) * (∏ v : S, orb v.1 (c v)) := by
    rw [adelicKappaOrbital_def, ← Finset.prod_coe_sort S]
    simp_rw [localKappaOrbital_def]
    rw [Fintype.prod_sum (fun (v : S) (c : C v.1) ↦ (κ (inv v.1 c) : ℂ) * orb v.1 c)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    simp
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, CommGroup.sum_monoidHom_apply_eq_ite]
  rw [adelicCoherentRationalSum_eq_sum_ite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs <;> simp

/-- Dividing out $|\mathfrak{K}|$, the coherent rational orbital sum equals the character-group
average of the adelic $\kappa$-orbital integrals. -/
theorem adelicCoherentRationalSum_eq_card_inv_mul_sum {V : Type*} {C : V → Type*}
    [∀ v, Fintype (C v)] {Obs : Type u} [CommGroup Obs] [Finite Obs] [DecidableEq Obs]
    (S : Finset V) (inv : ∀ v : V, C v → Obs) (orb : ∀ v : V, C v → ℂ) :
    adelicCoherentRationalSum S inv orb =
      (Nat.card Obs : ℂ)⁻¹ * ∑ κ : Obs →* ℂˣ, adelicKappaOrbital S inv orb κ := by
  have hcard : (Nat.card Obs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [adelicKappaOrbital_sum_eq_card_mul_coherent, inv_mul_cancel_left₀ hcard]

/-- **Uncancelled Kottwitz pre-stabilization identity**: given the rational Tamagawa relation
$m_{\mathrm{rat}} \cdot \tau(T_0) = \tau(G) \cdot |\mathfrak{K}|$, multiplying the coherent
rational sum yields $(\tau(G) |\mathfrak{K}|) \cdot (|\mathfrak{K}|^{-1} \sum_\kappa O^\kappa)$.
-/
theorem prestabilization_kappa_uncancelled_of_tamagawa {V : Type*} {C : V → Type*}
    [∀ v, Fintype (C v)] {Obs : Type u} [CommGroup Obs] [Finite Obs] [DecidableEq Obs]
    (S : Finset V) (inv : ∀ v : V, C v → Obs) (orb : ∀ v : V, C v → ℂ)
    {multRat : ℕ} {tauT0 tauG : ℚ}
    (hTam : (multRat : ℚ) * tauT0 = tauG * (Nat.card Obs : ℚ)) :
    ((multRat : ℚ) * tauT0 : ℂ) * adelicCoherentRationalSum S inv orb =
      ((tauG : ℂ) * (Nat.card Obs : ℂ)) *
        ((Nat.card Obs : ℂ)⁻¹ * ∑ κ : Obs →* ℂˣ, adelicKappaOrbital S inv orb κ) := by
  have hTamC : ((multRat : ℚ) * tauT0 : ℂ) = (tauG : ℂ) * (Nat.card Obs : ℂ) := by
    calc
      ((multRat : ℚ) * tauT0 : ℂ) = (((multRat : ℚ) * tauT0 : ℚ) : ℂ) := by norm_cast
      _ = ((tauG * (Nat.card Obs : ℚ) : ℚ) : ℂ) := by rw [hTam]
      _ = (tauG : ℂ) * (Nat.card Obs : ℂ) := by push_cast; rfl
  rw [hTamC, adelicCoherentRationalSum_eq_card_inv_mul_sum]

/-- **Exact cancelled Kottwitz pre-stabilization identity**:
given $m_{\mathrm{rat}} \cdot \tau(T_0) = \tau(G) \cdot |\mathfrak{K}|$,
$$(m_{\mathrm{rat}} \cdot \tau(T_0)) \sum_{\prod_v \mathrm{inv}_v(c_v) = 1} \prod_{v \in S} O_{c_v}
= \tau(G) \sum_{\kappa \in \widehat{\mathfrak{K}}} O_\gamma^{\kappa, S}.$$ -/
theorem prestabilization_kappa_identity_of_tamagawa {V : Type*} {C : V → Type*}
    [∀ v, Fintype (C v)] {Obs : Type u} [CommGroup Obs] [Finite Obs] [DecidableEq Obs]
    (S : Finset V) (inv : ∀ v : V, C v → Obs) (orb : ∀ v : V, C v → ℂ)
    {multRat : ℕ} {tauT0 tauG : ℚ}
    (hTam : (multRat : ℚ) * tauT0 = tauG * (Nat.card Obs : ℚ)) :
    ((multRat : ℚ) * tauT0 : ℂ) * adelicCoherentRationalSum S inv orb =
      (tauG : ℂ) * ∑ κ : Obs →* ℂˣ, adelicKappaOrbital S inv orb κ := by
  have hcard : (Nat.card Obs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [prestabilization_kappa_uncancelled_of_tamagawa S inv orb hTam,
    mul_assoc (tauG : ℂ) (Nat.card Obs : ℂ), mul_inv_cancel_left₀ hcard]

end AdelicKappaOrthogonality

/-! ### 3. Unitary and Twisted Elliptic Tori Realizations -/

section UnitaryAndTwistedRealizations

/-- Coordinate-product homomorphism $(\mathbb{Z}^\times)^r \to \mathbb{Z}^\times$ sending a sign
vector $s$ to $\prod_{i=0}^{r-1} s_i$. -/
def unitaryObstructionProdHom (r : ℕ) : (Fin r → ℤˣ) →* ℤˣ where
  toFun x := ∏ i : Fin r, x i
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]

@[simp, grind =]
theorem unitaryObstructionProdHom_apply (r : ℕ) (x : Fin r → ℤˣ) :
    unitaryObstructionProdHom r x = ∏ i : Fin r, x i := (rfl)

/-- Kottwitz obstruction group
$\mathfrak{K}(T/U_{E/F}(n)) = \ker\bigl(\prod : (\{\pm 1\})^r \to \{\pm 1\}\bigr)$ for an
$r$-block elliptic maximal torus $T \simeq (E^1)^r$ in $U_{E/F}(n)$. -/
def unitaryObstructionGroup (r : ℕ) : Subgroup (Fin r → ℤˣ) :=
  (unitaryObstructionProdHom r).ker

theorem unitaryObstructionGroup_def (r : ℕ) :
    unitaryObstructionGroup r = (unitaryObstructionProdHom r).ker := (rfl)

@[simp, grind =]
theorem mem_unitaryObstructionGroup_iff {r : ℕ} {x : Fin r → ℤˣ} :
    x ∈ unitaryObstructionGroup r ↔ ∏ i : Fin r, x i = 1 := Iff.rfl

instance instDecidableMemUnitaryObstructionGroup (r : ℕ) :
    DecidablePred (· ∈ unitaryObstructionGroup r) :=
  fun x ↦ inferInstanceAs (Decidable (∏ i : Fin r, x i = 1))

/-- Group isomorphism $\mathfrak{K}(T/U_{E/F}(n)) \simeq^* (\mathbb{Z}^\times)^{m}$ when
$r = m + 1 \ge 1$, dropping the $0$-th sign coordinate determined by the product constraint. -/
def unitaryObstructionGroupMulEquivFin (m : ℕ) :
    unitaryObstructionGroup (m + 1) ≃* (Fin m → ℤˣ) where
  toFun x i := x.1 i.succ
  invFun y :=
    ⟨Fin.cons (∏ i : Fin m, y i)⁻¹ y, by
      rw [mem_unitaryObstructionGroup_iff, Fin.prod_univ_succ]
      simp⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun i ↦ rfl) j
    have hx : x.1 0 * ∏ i : Fin m, x.1 i.succ = 1 := by
      simpa [Fin.prod_univ_succ] using (mem_unitaryObstructionGroup_iff.mp x.2)
    simpa [Fin.cons_zero] using (eq_inv_of_mul_eq_one_left hx).symm
  right_inv y := by
    funext i
    simp
  map_mul' a b := by
    funext i
    rfl

@[simp]
theorem unitaryObstructionGroupMulEquivFin_apply (m : ℕ)
    (x : unitaryObstructionGroup (m + 1)) (i : Fin m) :
    unitaryObstructionGroupMulEquivFin m x i = x.1 i.succ := (rfl)

@[simp]
theorem unitaryObstructionGroupMulEquivFin_symm_apply (m : ℕ) (y : Fin m → ℤˣ) :
    (unitaryObstructionGroupMulEquivFin m).symm y =
      ⟨Fin.cons (∏ i : Fin m, y i)⁻¹ y, by
        rw [mem_unitaryObstructionGroup_iff, Fin.prod_univ_succ]; simp⟩ := (rfl)

private lemma natCard_intUnits_eq_two : Nat.card ℤˣ = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- Cardinality of the unitary obstruction group: $|\mathfrak{K}(T/U_{E/F}(n))| = 2^{r-1}$ for
all $r \ge 1$. -/
theorem natCard_unitaryObstructionGroup {r : ℕ} (hr : 1 ≤ r) :
    Nat.card (unitaryObstructionGroup r) = 2 ^ (r - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, Nat.card_congr (unitaryObstructionGroupMulEquivFin m).toEquiv,
    Nat.card_fun, natCard_intUnits_eq_two, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Pontryagin dual cardinality $|\widehat{\mathfrak{K}}(T/U_{E/F}(n))| = 2^{r-1}$ for $r \ge 1$.
-/
theorem natCard_dual_unitaryObstructionGroup {r : ℕ} (hr : 1 ≤ r) :
    Nat.card (unitaryObstructionGroup r →* ℂˣ) = 2 ^ (r - 1) := by
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (unitaryObstructionGroup r)) :=
    hasEnoughRootsOfUnity_complex_exponent (unitaryObstructionGroup r)
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, natCard_unitaryObstructionGroup hr]

/-- Twisted obstruction group cardinality $|(\mathbb{Z}^\times)^r| = 2^r$. -/
theorem natCard_twistedObstructionGroup (r : ℕ) :
    Nat.card (Fin r → ℤˣ) = 2 ^ r := by
  rw [Nat.card_fun, natCard_intUnits_eq_two, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Pontryagin dual cardinality $|((\mathbb{Z}^\times)^r)^\wedge| = 2^r$. -/
theorem natCard_dual_twistedObstructionGroup (r : ℕ) :
    Nat.card ((Fin r → ℤˣ) →* ℂˣ) = 2 ^ r := by
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Fin r → ℤˣ)) :=
    hasEnoughRootsOfUnity_complex_exponent (Fin r → ℤˣ)
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, natCard_twistedObstructionGroup r]

/-- **Kottwitz Tamagawa identity for unitary elliptic tori**:
$1 \cdot 2^r = \tau(U_{E/F}(n)) \cdot |\mathfrak{K}(T/U_{E/F}(n))|$ for $r \ge 1$ and $n \ge 1$.
-/
theorem kottwitzTamagawaIdentity_unitary (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (1 : ℚ) * ((2 : ℚ) ^ r) =
      unitaryTamagawa F E hdeg ιE n * (Nat.card (unitaryObstructionGroup r) : ℚ) := by
  rw [unitaryTamagawa_eq_two F E hdeg ιE hn, natCard_unitaryObstructionGroup hr]
  push_cast
  have hr1 : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  conv_lhs => rw [hr1, pow_succ', one_mul]

/-- **Unitary pre-stabilization $\kappa$-sum identity**:
for any $r$-block elliptic torus $T \simeq (E^1)^r$ in $U_{E/F}(n)$ ($n, r \ge 1$),
$$2^r \sum_{\prod_v \mathrm{inv}_v(c_v) = 1} \prod_{v \in S} O_{c_v}
= \tau(U_{E/F}(n)) \sum_{\kappa \in \widehat{\mathfrak{K}}} O_\gamma^{\kappa, S}.$$ -/
theorem unitaryPrestabilization_kappa_sum (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {V : Type*} (S : Finset V) {C : V → Type*} [∀ v, Fintype (C v)]
    (inv : ∀ v : V, C v → unitaryObstructionGroup r) (orb : ∀ v : V, C v → ℂ) :
    ((1 : ℚ) * ((2 : ℚ) ^ r) : ℂ) * adelicCoherentRationalSum S inv orb =
      (unitaryTamagawa F E hdeg ιE n : ℂ) *
        ∑ κ : unitaryObstructionGroup r →* ℂˣ, adelicKappaOrbital S inv orb κ := by
  simpa [Rat.cast_mul, Rat.cast_pow] using prestabilization_kappa_identity_of_tamagawa S inv orb
    (kottwitzTamagawaIdentity_unitary F E hdeg ιE hn hr)

/-- **Kottwitz Tamagawa identity for twisted elliptic tori**:
$1 \cdot 2^r = \tau(\mathrm{Res}_{E/F}\mathrm{GL}_n) \cdot |(\mathbb{Z}^\times)^r|$ for
$n \ge 1$. -/
theorem kottwitzTamagawaIdentity_twistedResGL (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (1 : ℚ) * ((2 : ℚ) ^ r) =
      twistedResGLTamagawa F E hdeg ιE n * (Nat.card (Fin r → ℤˣ) : ℚ) := by
  rw [twistedResGLTamagawa_eq_one F E hdeg ιE hn, natCard_twistedObstructionGroup r]
  push_cast
  ring

/-- **Twisted pre-stabilization $\kappa$-sum identity** for $(\mathrm{Res}_{E/F}\mathrm{GL}_n,
\theta)$ ($n \ge 1$) with obstruction group $(\mathbb{Z}^\times)^r$ of cardinality $2^r$:
$$2^r \sum_{\prod_v \mathrm{inv}_v(c_v) = 1} \prod_{v \in S} O_{c_v}
= \tau(\mathrm{Res}_{E/F}\mathrm{GL}_n) \sum_{\kappa \in ((\mathbb{Z}^\times)^r)^\wedge}
O_\gamma^{\kappa, S}.$$ -/
theorem twistedPrestabilization_kappa_sum (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    {V : Type*} (S : Finset V) {C : V → Type*} [∀ v, Fintype (C v)]
    (inv : ∀ v : V, C v → (Fin r → ℤˣ)) (orb : ∀ v : V, C v → ℂ) :
    ((1 : ℚ) * ((2 : ℚ) ^ r) : ℂ) * adelicCoherentRationalSum S inv orb =
      (twistedResGLTamagawa F E hdeg ιE n : ℂ) *
        ∑ κ : (Fin r → ℤˣ) →* ℂˣ, adelicKappaOrbital S inv orb κ := by
  simpa [Rat.cast_mul, Rat.cast_pow] using prestabilization_kappa_identity_of_tamagawa S inv orb
    (kottwitzTamagawaIdentity_twistedResGL F E hdeg ιE hn r)

end UnitaryAndTwistedRealizations

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Two-place invariant map sending `true ↦ 1` and `false ↦ σ` for a sign element `σ`. -/
def twoPlaceFlipInv {Obs : Type*} [CommGroup Obs] (σ : Obs) : Fin 2 → Bool → Obs
  | _, true => 1
  | _, false => σ

@[simp]
theorem twoPlaceFlipInv_true {Obs : Type*} [CommGroup Obs] (σ : Obs) (v : Fin 2) :
    twoPlaceFlipInv σ v true = 1 := by
  fin_cases v <;> rfl

@[simp]
theorem twoPlaceFlipInv_false {Obs : Type*} [CommGroup Obs] (σ : Obs) (v : Fin 2) :
    twoPlaceFlipInv σ v false = σ := by
  fin_cases v <;> rfl

/-- Local orbital integral test values at two places: `(a_+, a_-)` at place `0` and
`(b_+, b_-)` at place `1`. -/
def twoPlaceOrbitalValues (aPos aNeg bPos bNeg : ℂ) : Fin 2 → Bool → ℂ
  | 0, true => aPos
  | 0, false => aNeg
  | 1, true => bPos
  | 1, false => bNeg

@[simp]
theorem twoPlaceOrbitalValues_zero_true (aPos aNeg bPos bNeg : ℂ) :
    twoPlaceOrbitalValues aPos aNeg bPos bNeg 0 true = aPos := (rfl)

@[simp]
theorem twoPlaceOrbitalValues_zero_false (aPos aNeg bPos bNeg : ℂ) :
    twoPlaceOrbitalValues aPos aNeg bPos bNeg 0 false = aNeg := (rfl)

@[simp]
theorem twoPlaceOrbitalValues_one_true (aPos aNeg bPos bNeg : ℂ) :
    twoPlaceOrbitalValues aPos aNeg bPos bNeg 1 true = bPos := (rfl)

@[simp]
theorem twoPlaceOrbitalValues_one_false (aPos aNeg bPos bNeg : ℂ) :
    twoPlaceOrbitalValues aPos aNeg bPos bNeg 1 false = bNeg := (rfl)

private lemma twoPlaceCoherent_of_flip {Obs : Type*} [CommGroup Obs] [DecidableEq Obs]
    {σ : Obs} (hne : σ ≠ 1) (hsq : σ * σ = 1) (aPos aNeg bPos bNeg : ℂ) :
    adelicCoherentRationalSum (Finset.univ : Finset (Fin 2)) (twoPlaceFlipInv σ)
        (twoPlaceOrbitalValues aPos aNeg bPos bNeg) =
      aPos * bPos + aNeg * bNeg := by
  rw [adelicCoherentRationalSum_eq_sum_ite]
  let e : (∀ v : (Finset.univ : Finset (Fin 2)), Bool) ≃ Bool × Bool :=
    { toFun := fun c ↦ (c ⟨0, Finset.mem_univ _⟩, c ⟨1, Finset.mem_univ _⟩)
      invFun := fun p v ↦ if v.1 = 0 then p.1 else p.2
      left_inv := fun c ↦ by funext ⟨v, hv⟩; fin_cases v <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hprod (p₁ p₂ : Bool) :
      (∏ v : (Finset.univ : Finset (Fin 2)), twoPlaceFlipInv σ v.1 (e.symm (p₁, p₂) v)) =
        twoPlaceFlipInv σ 0 p₁ * twoPlaceFlipInv σ 1 p₂ := by
    rw [Finset.prod_coe_sort (Finset.univ : Finset (Fin 2))
        (fun i ↦ twoPlaceFlipInv σ i (e.symm (p₁, p₂) ⟨i, Finset.mem_univ i⟩)),
      Fin.prod_univ_two]
    rfl
  have horb (p₁ p₂ : Bool) :
      (∏ v : (Finset.univ : Finset (Fin 2)),
          twoPlaceOrbitalValues aPos aNeg bPos bNeg v.1 (e.symm (p₁, p₂) v)) =
        twoPlaceOrbitalValues aPos aNeg bPos bNeg 0 p₁ *
          twoPlaceOrbitalValues aPos aNeg bPos bNeg 1 p₂ := by
    rw [Finset.prod_coe_sort (Finset.univ : Finset (Fin 2))
        (fun i ↦ twoPlaceOrbitalValues aPos aNeg bPos bNeg i
          (e.symm (p₁, p₂) ⟨i, Finset.mem_univ i⟩)),
      Fin.prod_univ_two]
    rfl
  simp_rw [hprod, horb]
  simp [hsq, hne]

private lemma twoPlaceKappaSum_of_flip {Obs : Type*} [CommGroup Obs] [Finite Obs]
    (σ : Obs) (χ : Obs →* ℂˣ) (hχ : χ σ = -1) (hdual : ∀ κ : Obs →* ℂˣ, κ = 1 ∨ κ = χ)
    (aPos aNeg bPos bNeg : ℂ) :
    ∑ κ : Obs →* ℂˣ,
        adelicKappaOrbital (Finset.univ : Finset (Fin 2)) (twoPlaceFlipInv σ)
          (twoPlaceOrbitalValues aPos aNeg bPos bNeg) κ =
      (aPos + aNeg) * (bPos + bNeg) + (aPos - aNeg) * (bPos - bNeg) := by
  let _ : DecidableEq (Obs →* ℂˣ) := Classical.decEq _
  have hne : (1 : Obs →* ℂˣ) ≠ χ := by
    intro h
    have h0 := congrArg (fun κ : Obs →* ℂˣ ↦ (κ σ : ℂ)) h
    simp [hχ] at h0
    norm_num at h0
  have huniv : (Finset.univ : Finset (Obs →* ℂˣ)) = {1, χ} := by
    ext κ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hdual κ
  rw [huniv, Finset.sum_pair hne]
  have h1 :
      adelicKappaOrbital (Finset.univ : Finset (Fin 2)) (twoPlaceFlipInv σ)
          (twoPlaceOrbitalValues aPos aNeg bPos bNeg) 1 =
        (aPos + aNeg) * (bPos + bNeg) := by
    simp [adelicKappaOrbital_def, localKappaOrbital_def, Fin.prod_univ_two]
  have h2 :
      adelicKappaOrbital (Finset.univ : Finset (Fin 2)) (twoPlaceFlipInv σ)
          (twoPlaceOrbitalValues aPos aNeg bPos bNeg) χ =
        (aPos - aNeg) * (bPos - bNeg) := by
    simp [adelicKappaOrbital_def, localKappaOrbital_def, Fin.prod_univ_two, hχ]
    ring
  rw [h1, h2]

/-- Nontrivial sign element $(-1, -1)$ in `unitaryObstructionGroup 2`. -/
def unitaryObstructionR2Flip : unitaryObstructionGroup 2 :=
  ⟨![(-1 : ℤˣ), -1], by
    rw [mem_unitaryObstructionGroup_iff, Fin.prod_univ_two]
    decide⟩

theorem unitaryObstructionR2Flip_ne_one : unitaryObstructionR2Flip ≠ 1 := by
  intro h
  have h0 := congrArg (fun x : unitaryObstructionGroup 2 ↦ x.1 0) h
  norm_num [unitaryObstructionR2Flip] at h0

@[simp]
theorem unitaryObstructionR2Flip_sq :
    unitaryObstructionR2Flip * unitaryObstructionR2Flip = 1 := by
  apply Subtype.ext; funext i; fin_cases i <;> decide

private def unitaryObsR2SignChar : unitaryObstructionGroup 2 →* ℂˣ where
  toFun x := Units.map (Int.castRingHom ℂ).toMonoidHom (x.1 0)
  map_one' := by simp
  map_mul' a b := by simp

private lemma unitaryObsR2_dual_eq_one_or_sign (κ : unitaryObstructionGroup 2 →* ℂˣ) :
    κ = 1 ∨ κ = unitaryObsR2SignChar := by
  have hsq : (κ unitaryObstructionR2Flip : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, sq, unitaryObstructionR2Flip_sq, map_one,
      Units.val_one]
  have hmem (x : unitaryObstructionGroup 2) : x = 1 ∨ x = unitaryObstructionR2Flip := by
    have hx := mem_unitaryObstructionGroup_iff.mp x.2
    rw [Fin.prod_univ_two] at hx
    rcases Int.units_eq_one_or (x.1 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (x.1 1) with h1 | h1
    · left; apply Subtype.ext; funext i; fin_cases i <;> assumption
    · exfalso; rw [h0, h1] at hx; revert hx; decide
    · exfalso; rw [h0, h1] at hx; revert hx; decide
    · right; apply Subtype.ext; funext i; fin_cases i <;> simpa [unitaryObstructionR2Flip]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · left; refine MonoidHom.ext fun x ↦ ?_
    rcases hmem x with rfl | rfl
    · simp
    · exact Units.ext (by simpa using h1)
  · right; refine MonoidHom.ext fun x ↦ ?_
    rcases hmem x with rfl | rfl
    · simp
    · exact Units.ext (by simpa [unitaryObsR2SignChar, unitaryObstructionR2Flip] using hm1)

/-- Local Kottwitz invariant map for a two-place $r = 2$ unitary test family (`true ↦ 1`,
`false ↦ (-1, -1)`). -/
def twoPlaceUnitaryInv : Fin 2 → Bool → unitaryObstructionGroup 2 :=
  twoPlaceFlipInv unitaryObstructionR2Flip

theorem twoPlaceUnitaryInv_def :
    twoPlaceUnitaryInv = twoPlaceFlipInv unitaryObstructionR2Flip := (rfl)

@[simp]
theorem twoPlaceUnitaryInv_true (v : Fin 2) : twoPlaceUnitaryInv v true = 1 := by
  rw [twoPlaceUnitaryInv_def, twoPlaceFlipInv_true]

@[simp]
theorem twoPlaceUnitaryInv_false (v : Fin 2) :
    twoPlaceUnitaryInv v false = unitaryObstructionR2Flip := by
  rw [twoPlaceUnitaryInv_def, twoPlaceFlipInv_false]

/-- **Positive $r = 2$ two-place unitary pre-stabilization witness**:
for any quadratic number field extension $E/F$, $n \ge 1$, and complex local orbital values
$a_+, a_-, b_+, b_- \in \mathbb{C}$, `unitaryPrestabilization_kappa_sum` specializes to
$$4(a_+ b_+ + a_- b_-) = 2\bigl((a_+ + a_-)(b_+ + b_-) + (a_+ - a_-)(b_+ - b_-)\bigr),$$
and at $a_+ = 2, a_- = 1, b_+ = 3, b_- = 1$ both sides equal $28$. -/
theorem unitaryPrestabilization_r2_twoPlace_witness (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} (hn : 1 ≤ n) (aPos aNeg bPos bNeg : ℂ) :
    ((1 : ℚ) * ((2 : ℚ) ^ 2) : ℂ) *
        adelicCoherentRationalSum (Finset.univ : Finset (Fin 2)) twoPlaceUnitaryInv
          (twoPlaceOrbitalValues aPos aNeg bPos bNeg) =
      (unitaryTamagawa F E hdeg ιE n : ℂ) *
        ∑ κ : unitaryObstructionGroup 2 →* ℂˣ,
          adelicKappaOrbital (Finset.univ : Finset (Fin 2)) twoPlaceUnitaryInv
            (twoPlaceOrbitalValues aPos aNeg bPos bNeg) κ ∧
      (4 : ℂ) * (aPos * bPos + aNeg * bNeg) =
        (2 : ℂ) * ((aPos + aNeg) * (bPos + bNeg) + (aPos - aNeg) * (bPos - bNeg)) ∧
      ((1 : ℚ) * ((2 : ℚ) ^ 2) : ℂ) *
          adelicCoherentRationalSum (Finset.univ : Finset (Fin 2)) twoPlaceUnitaryInv
            (twoPlaceOrbitalValues 2 1 3 1) = (28 : ℂ) ∧
      (unitaryTamagawa F E hdeg ιE n : ℂ) *
          ∑ κ : unitaryObstructionGroup 2 →* ℂˣ,
            adelicKappaOrbital (Finset.univ : Finset (Fin 2)) twoPlaceUnitaryInv
              (twoPlaceOrbitalValues 2 1 3 1) κ = (28 : ℂ) := by
  have hmain := unitaryPrestabilization_kappa_sum F E hdeg ιE hn (by norm_num : 1 ≤ 2)
    (Finset.univ : Finset (Fin 2)) twoPlaceUnitaryInv
    (twoPlaceOrbitalValues aPos aNeg bPos bNeg)
  have hcoh (x₁ x₂ y₁ y₂ : ℂ) :
      adelicCoherentRationalSum (Finset.univ : Finset (Fin 2)) twoPlaceUnitaryInv
          (twoPlaceOrbitalValues x₁ x₂ y₁ y₂) = x₁ * y₁ + x₂ * y₂ := by
    rw [twoPlaceUnitaryInv_def]
    exact twoPlaceCoherent_of_flip unitaryObstructionR2Flip_ne_one
      unitaryObstructionR2Flip_sq x₁ x₂ y₁ y₂
  have hkap (x₁ x₂ y₁ y₂ : ℂ) :
      ∑ κ : unitaryObstructionGroup 2 →* ℂˣ,
          adelicKappaOrbital (Finset.univ : Finset (Fin 2)) twoPlaceUnitaryInv
            (twoPlaceOrbitalValues x₁ x₂ y₁ y₂) κ =
        (x₁ + x₂) * (y₁ + y₂) + (x₁ - x₂) * (y₁ - y₂) := by
    rw [twoPlaceUnitaryInv_def]
    exact twoPlaceKappaSum_of_flip unitaryObstructionR2Flip unitaryObsR2SignChar
      (Units.ext (by simp [unitaryObsR2SignChar, unitaryObstructionR2Flip]))
      unitaryObsR2_dual_eq_one_or_sign x₁ x₂ y₁ y₂
  have htam : (unitaryTamagawa F E hdeg ιE n : ℂ) = 2 := by
    exact_mod_cast unitaryTamagawa_eq_two F E hdeg ιE hn
  refine ⟨hmain, ?_, ?_, ?_⟩
  · rw [hcoh, hkap, htam] at hmain
    have h4 : ((1 : ℚ) * ((2 : ℚ) ^ 2) : ℂ) = 4 := by norm_num
    rw [h4] at hmain
    exact hmain
  · rw [hcoh]; norm_num
  · rw [hkap, htam]; norm_num

/-- Nontrivial sign element `(-1)` in the twisted rank-1 obstruction group `Fin 1 → ℤˣ`. -/
def twistedObstructionR1Flip : Fin 1 → ℤˣ := fun _ ↦ -1

theorem twistedObstructionR1Flip_ne_one : twistedObstructionR1Flip ≠ 1 := by
  intro h
  have h0 := congrFun h 0
  norm_num [twistedObstructionR1Flip] at h0

@[simp]
theorem twistedObstructionR1Flip_sq :
    twistedObstructionR1Flip * twistedObstructionR1Flip = 1 := by
  funext i; fin_cases i; decide

private def twistedObsR1SignChar : (Fin 1 → ℤˣ) →* ℂˣ where
  toFun x := Units.map (Int.castRingHom ℂ).toMonoidHom (x 0)
  map_one' := by simp
  map_mul' a b := by simp

private lemma twistedObsR1_dual_eq_one_or_sign (κ : (Fin 1 → ℤˣ) →* ℂˣ) :
    κ = 1 ∨ κ = twistedObsR1SignChar := by
  have hsq : (κ twistedObstructionR1Flip : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, sq, twistedObstructionR1Flip_sq, map_one,
      Units.val_one]
  have hmem (x : Fin 1 → ℤˣ) : x = 1 ∨ x = twistedObstructionR1Flip := by
    rcases Int.units_eq_one_or (x 0) with h0 | h0
    · left; funext i; fin_cases i; exact h0
    · right; funext i; fin_cases i; exact h0
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · left; refine MonoidHom.ext fun x ↦ ?_
    rcases hmem x with rfl | rfl
    · simp
    · exact Units.ext (by simpa using h1)
  · right; refine MonoidHom.ext fun x ↦ ?_
    rcases hmem x with rfl | rfl
    · simp
    · exact Units.ext (by simpa [twistedObsR1SignChar, twistedObstructionR1Flip] using hm1)

/-- Local Kottwitz invariant map for a two-place $r = 1$ twisted test family (`true ↦ 1`,
`false ↦ (-1)`). -/
def twoPlaceTwistedInv : Fin 2 → Bool → (Fin 1 → ℤˣ) :=
  twoPlaceFlipInv twistedObstructionR1Flip

theorem twoPlaceTwistedInv_def :
    twoPlaceTwistedInv = twoPlaceFlipInv twistedObstructionR1Flip := (rfl)

@[simp]
theorem twoPlaceTwistedInv_true (v : Fin 2) : twoPlaceTwistedInv v true = 1 := by
  rw [twoPlaceTwistedInv_def, twoPlaceFlipInv_true]

@[simp]
theorem twoPlaceTwistedInv_false (v : Fin 2) :
    twoPlaceTwistedInv v false = twistedObstructionR1Flip := by
  rw [twoPlaceTwistedInv_def, twoPlaceFlipInv_false]

/-- **Positive $r = 1$ two-place twisted pre-stabilization witness**:
for any quadratic number field extension $E/F$, $n \ge 1$, and $a_+ = 2, a_- = 1, b_+ = 3,
b_- = 1$, `twistedPrestabilization_kappa_sum` evaluates both sides to $14$. -/
theorem twistedPrestabilization_r1_twoPlace_witness (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (hdeg : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} (hn : 1 ≤ n) (aPos aNeg bPos bNeg : ℂ) :
    ((1 : ℚ) * ((2 : ℚ) ^ 1) : ℂ) *
        adelicCoherentRationalSum (Finset.univ : Finset (Fin 2)) twoPlaceTwistedInv
          (twoPlaceOrbitalValues aPos aNeg bPos bNeg) =
      (twistedResGLTamagawa F E hdeg ιE n : ℂ) *
        ∑ κ : (Fin 1 → ℤˣ) →* ℂˣ,
          adelicKappaOrbital (Finset.univ : Finset (Fin 2)) twoPlaceTwistedInv
            (twoPlaceOrbitalValues aPos aNeg bPos bNeg) κ ∧
      (2 : ℂ) * (aPos * bPos + aNeg * bNeg) =
        (1 : ℂ) * ((aPos + aNeg) * (bPos + bNeg) + (aPos - aNeg) * (bPos - bNeg)) ∧
      ((1 : ℚ) * ((2 : ℚ) ^ 1) : ℂ) *
          adelicCoherentRationalSum (Finset.univ : Finset (Fin 2)) twoPlaceTwistedInv
            (twoPlaceOrbitalValues 2 1 3 1) = (14 : ℂ) ∧
      (twistedResGLTamagawa F E hdeg ιE n : ℂ) *
          ∑ κ : (Fin 1 → ℤˣ) →* ℂˣ,
            adelicKappaOrbital (Finset.univ : Finset (Fin 2)) twoPlaceTwistedInv
              (twoPlaceOrbitalValues 2 1 3 1) κ = (14 : ℂ) := by
  have hmain := twistedPrestabilization_kappa_sum F E hdeg ιE hn 1
    (Finset.univ : Finset (Fin 2)) twoPlaceTwistedInv
    (twoPlaceOrbitalValues aPos aNeg bPos bNeg)
  have hcoh (x₁ x₂ y₁ y₂ : ℂ) :
      adelicCoherentRationalSum (Finset.univ : Finset (Fin 2)) twoPlaceTwistedInv
          (twoPlaceOrbitalValues x₁ x₂ y₁ y₂) = x₁ * y₁ + x₂ * y₂ := by
    rw [twoPlaceTwistedInv_def]
    exact twoPlaceCoherent_of_flip twistedObstructionR1Flip_ne_one
      twistedObstructionR1Flip_sq x₁ x₂ y₁ y₂
  have hkap (x₁ x₂ y₁ y₂ : ℂ) :
      ∑ κ : (Fin 1 → ℤˣ) →* ℂˣ,
          adelicKappaOrbital (Finset.univ : Finset (Fin 2)) twoPlaceTwistedInv
            (twoPlaceOrbitalValues x₁ x₂ y₁ y₂) κ =
        (x₁ + x₂) * (y₁ + y₂) + (x₁ - x₂) * (y₁ - y₂) := by
    rw [twoPlaceTwistedInv_def]
    exact twoPlaceKappaSum_of_flip twistedObstructionR1Flip twistedObsR1SignChar
      (Units.ext (by simp [twistedObsR1SignChar, twistedObstructionR1Flip]))
      twistedObsR1_dual_eq_one_or_sign x₁ x₂ y₁ y₂
  have htam : (twistedResGLTamagawa F E hdeg ιE n : ℂ) = 1 := by
    exact_mod_cast twistedResGLTamagawa_eq_one F E hdeg ιE hn
  refine ⟨hmain, ?_, ?_, ?_⟩
  · rw [hcoh, hkap, htam] at hmain
    have h2 : ((1 : ℚ) * ((2 : ℚ) ^ 1) : ℂ) = 2 := by norm_num
    rw [h2] at hmain
    exact hmain
  · rw [hcoh]; norm_num
  · rw [hkap, htam]; norm_num

/-- **Unconditional $0$-hypothesis arithmetic witness** of the $r = 2$ unitary ($28 = 28$) and
$r = 1$ twisted ($14 = 14$) pre-stabilization identities via
`prestabilization_kappa_identity_of_tamagawa`. -/
theorem prestabilization_positive_witness :
    ((1 : ℚ) * ((2 : ℚ) ^ 2) : ℂ) *
        adelicCoherentRationalSum (Finset.univ : Finset (Fin 2)) twoPlaceUnitaryInv
          (twoPlaceOrbitalValues 2 1 3 1) = (28 : ℂ) ∧
    (2 : ℂ) * ∑ κ : unitaryObstructionGroup 2 →* ℂˣ,
        adelicKappaOrbital (Finset.univ : Finset (Fin 2)) twoPlaceUnitaryInv
          (twoPlaceOrbitalValues 2 1 3 1) κ = (28 : ℂ) ∧
    ((1 : ℚ) * ((2 : ℚ) ^ 1) : ℂ) *
        adelicCoherentRationalSum (Finset.univ : Finset (Fin 2)) twoPlaceTwistedInv
          (twoPlaceOrbitalValues 2 1 3 1) = (14 : ℂ) ∧
    (1 : ℂ) * ∑ κ : (Fin 1 → ℤˣ) →* ℂˣ,
        adelicKappaOrbital (Finset.univ : Finset (Fin 2)) twoPlaceTwistedInv
          (twoPlaceOrbitalValues 2 1 3 1) κ = (14 : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [twoPlaceUnitaryInv_def, twoPlaceCoherent_of_flip unitaryObstructionR2Flip_ne_one
      unitaryObstructionR2Flip_sq]
    norm_num
  · rw [twoPlaceUnitaryInv_def, twoPlaceKappaSum_of_flip unitaryObstructionR2Flip
      unitaryObsR2SignChar (Units.ext (by simp [unitaryObsR2SignChar, unitaryObstructionR2Flip]))
      unitaryObsR2_dual_eq_one_or_sign]
    norm_num
  · rw [twoPlaceTwistedInv_def, twoPlaceCoherent_of_flip twistedObstructionR1Flip_ne_one
      twistedObstructionR1Flip_sq]
    norm_num
  · rw [twoPlaceTwistedInv_def, twoPlaceKappaSum_of_flip twistedObstructionR1Flip
      twistedObsR1SignChar (Units.ext (by simp [twistedObsR1SignChar, twistedObstructionR1Flip]))
      twistedObsR1_dual_eq_one_or_sign]
    norm_num

/-- **Negative sharpness witness**:
1. When $\prod_{v \in S} \mathrm{inv}_v \ne 1$, `adelicKappaAverage S inv = 0` (distinct from $1$).
2. Omitting even a single place with nontrivial invariant from $S$ violates indicator soundness in
   both directions (turning a globally coherent family into `0`, and a globally incoherent family
   into a false positive `1`). -/
theorem adelicKappaAverage_negative_and_missing_place_witness :
    (let invBad : Fin 2 → unitaryObstructionGroup 2 := ![1, unitaryObstructionR2Flip]
     (∏ v ∈ (Finset.univ : Finset (Fin 2)), invBad v) ≠ 1 ∧
       adelicKappaAverage (Finset.univ : Finset (Fin 2)) invBad = 0) ∧
    (let invCoh : Fin 2 → unitaryObstructionGroup 2 :=
       ![unitaryObstructionR2Flip, unitaryObstructionR2Flip]
     adelicKappaAverage (Finset.univ : Finset (Fin 2)) invCoh = 1 ∧
       adelicKappaAverage ({1} : Finset (Fin 2)) invCoh = 0) ∧
    (let invIncoh : Fin 2 → unitaryObstructionGroup 2 := ![unitaryObstructionR2Flip, 1]
     adelicKappaAverage (Finset.univ : Finset (Fin 2)) invIncoh = 0 ∧
       adelicKappaAverage ({1} : Finset (Fin 2)) invIncoh = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro invBad
    have hprod : ∏ v ∈ (Finset.univ : Finset (Fin 2)), invBad v ≠ 1 := by
      rw [Fin.prod_univ_two]
      simpa [invBad] using unitaryObstructionR2Flip_ne_one
    exact ⟨hprod, adelicKappaAverage_eq_zero_of_prod_ne_one _ invBad hprod⟩
  · intro invCoh
    have hfull : ∏ v ∈ (Finset.univ : Finset (Fin 2)), invCoh v = 1 := by
      rw [Fin.prod_univ_two]
      simp [invCoh]
    have htrunc : ∏ v ∈ ({1} : Finset (Fin 2)), invCoh v ≠ 1 := by
      rw [Finset.prod_singleton]
      simpa [invCoh] using unitaryObstructionR2Flip_ne_one
    exact ⟨adelicKappaAverage_eq_one_of_prod_eq_one _ invCoh hfull,
      adelicKappaAverage_eq_zero_of_prod_ne_one _ invCoh htrunc⟩
  · intro invIncoh
    have hfull : ∏ v ∈ (Finset.univ : Finset (Fin 2)), invIncoh v ≠ 1 := by
      rw [Fin.prod_univ_two]
      simpa [invIncoh] using unitaryObstructionR2Flip_ne_one
    have htrunc : ∏ v ∈ ({1} : Finset (Fin 2)), invIncoh v = 1 := by
      rw [Finset.prod_singleton]
      simp [invIncoh]
    exact ⟨adelicKappaAverage_eq_zero_of_prod_ne_one _ invIncoh hfull,
      adelicKappaAverage_eq_one_of_prod_eq_one _ invIncoh htrunc⟩

end Witnesses

end AutomorphicForm
