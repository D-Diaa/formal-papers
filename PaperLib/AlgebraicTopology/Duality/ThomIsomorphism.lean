module

public import PaperLib.AlgebraicTopology.Duality.ZeroSection

import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# Thom Isomorphism Classes and the Gysin Long Exact Sequence

Building on the zero-section deformation retraction, nowhere-vanishing section obstructions, and
Thom–Euler cup-product identity in `PaperLib.AlgebraicTopology.Duality.ZeroSection`, this module
introduces Thom isomorphism classes (`TauCeti.IsThomIsoClass`), constructs the three morphisms of
the Gysin long exact sequence (`TauCeti.gysinCupEuler`, `TauCeti.gysinSlitPullback`,
`TauCeti.gysinConnecting`) with exactness proved at all three positions, and establishes rank-zero
Thom isomorphism and non-vanishing Euler class witnesses contrasted against positive-rank trivial
bundles over `Circle`.

## Main declarations

- `TauCeti.IsThomIsoClass`, `TauCeti.IsThomIsoClass.thomLinearEquiv`: Thom isomorphism classes for a
  `K`-module `M` and their bundled $K$-linear equivalences $H^p(B; M) \simeq_K H^m(E, E^\times; M)$.
- `TauCeti.gysinCupEuler`, `TauCeti.gysinSlitPullback`, `TauCeti.gysinConnecting`: the three Gysin
  sequence morphisms in `ModuleCat K`.
- `TauCeti.gysin_exact_base`, `TauCeti.gysin_exact_slit`, `TauCeti.gysin_exact_connecting`:
  exactness of the Gysin long exact sequence at $H^m(B; M)$, $H^n(E^\times; M)$, and $H^q(B; M)$.
- `TauCeti.trivialRankZeroThomClass`, `TauCeti.isThomIsoClass_trivialRankZeroThomClass`,
  `TauCeti.eulerClass_trivialRankZeroThomClass_ne_zero`,
  `TauCeti.eulerClass_trivialRankZeroThomClass_circle_int_ne_zero`,
  `TauCeti.eulerClass_trivial_circle_fin_one_eq_zero`: rank-zero Thom isomorphism and non-vanishing
  Euler class witnesses alongside positive-rank vanishing on `Circle`.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory Limits MonoidalCategory Set
open scoped unitInterval ContinuousMap

universe w v u

namespace TauCeti

/-! ### Thom isomorphism classes and the Gysin long exact sequence -/

section ThomIsoClass

variable {B : Type w} [TopologicalSpace B] (F : Type*) [TopologicalSpace F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {K : Type w} [CommRing K] (M : ModuleCat.{w} K)

/-- A relative cohomology class `u ∈ Hʳ(E, E^\times; K)` is a *Thom isomorphism class* for a
`K`-module `M` if for all degrees `p, m : ℕ` with `p + r = m`, the Thom map
`thomMap F E M r p m h u : Hᵖ(B; M) →ₗ[K] Hᵐ(E, E^\times; M)` is bijective. -/
def IsThomIsoClass {r : ℕ}
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r) : Prop :=
  ∀ p m : ℕ, ∀ h : p + r = m, Function.Bijective (thomMap F E M r p m h u)

/-- Definitional unfolding of `TauCeti.IsThomIsoClass`. -/
theorem isThomIsoClass_def {r : ℕ}
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r) :
    IsThomIsoClass F E M u =
      (∀ p m : ℕ, ∀ h : p + r = m, Function.Bijective (thomMap F E M r p m h u)) :=
  rfl

/-- Unfolding characterization of `TauCeti.IsThomIsoClass`. -/
@[grind =]
theorem isThomIsoClass_iff {r : ℕ}
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r} :
    IsThomIsoClass F E M u ↔
      ∀ p m : ℕ, ∀ h : p + r = m, Function.Bijective (thomMap F E M r p m h u) :=
  Iff.rfl

variable {F E M} in
/-- Unpacks bijectivity of `thomMap` from `IsThomIsoClass`. -/
theorem IsThomIsoClass.bijective_thomMap {r : ℕ}
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u) {p m : ℕ} (h : p + r = m) :
    Function.Bijective (thomMap F E M r p m h u) :=
  hu p m h

variable {F E M} in
/-- The bundled `K`-linear Thom isomorphism `Hᵖ(B; M) ≃ₗ[K] Hᵐ(E, E^\times; M)` associated to
a Thom isomorphism class `hu : IsThomIsoClass F E M u` for `p + r = m`. -/
def IsThomIsoClass.thomLinearEquiv {r : ℕ}
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u) {p m : ℕ} (h : p + r = m) :
    (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p ≃ₗ[K]
      (thomPair F E).singularCohomology (ModuleCat.of K K) K M m :=
  LinearEquiv.ofBijective (thomMap F E M r p m h u) (hu.bijective_thomMap h)

variable {F E M} in
/-- Definitional unfolding of `IsThomIsoClass.thomLinearEquiv`. -/
theorem IsThomIsoClass.thomLinearEquiv_def {r : ℕ}
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u) {p m : ℕ} (h : p + r = m) :
    hu.thomLinearEquiv h =
      LinearEquiv.ofBijective (thomMap F E M r p m h u) (hu.bijective_thomMap h) :=
  rfl

variable {F E M} in
/-- Evaluating `hu.thomLinearEquiv h` applies `thomMap F E M r p m h u`. -/
@[simp, grind =]
theorem IsThomIsoClass.thomLinearEquiv_apply {r : ℕ}
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u) {p m : ℕ} (h : p + r = m)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    hu.thomLinearEquiv h a = thomMap F E M r p m h u a :=
  rfl

variable {F E M} in
/-- Applying `thomMap` to the inverse of `hu.thomLinearEquiv h` recovers the original class. -/
@[simp, grind =]
theorem IsThomIsoClass.thomMap_thomLinearEquiv_symm_apply {r : ℕ}
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u) {p m : ℕ} (h : p + r = m)
    (y : (thomPair F E).singularCohomology (ModuleCat.of K K) K M m) :
    thomMap F E M r p m h u ((hu.thomLinearEquiv h).symm y) = y :=
  (hu.thomLinearEquiv h).apply_symm_apply y

variable {F E M} in
/-- Applying the inverse of `hu.thomLinearEquiv h` to `thomMap` recovers the original class. -/
@[simp, grind =]
theorem IsThomIsoClass.thomLinearEquiv_symm_thomMap_apply {r : ℕ}
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u) {p m : ℕ} (h : p + r = m)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    (hu.thomLinearEquiv h).symm (thomMap F E M r p m h u a) = a :=
  (hu.thomLinearEquiv h).symm_apply_apply a

/-- Pullback along the restricted projection `π₀ = π|_{E^\times} : E^\times ⟶ B` in the Gysin
sequence (`Hᵐ(B; M) ⟶ Hᵐ(E^\times; M)`). -/
def gysinSlitPullback (m : ℕ) :
    (TopCat.of B).singularCohomology (ModuleCat.of K K) K M m ⟶
      (thomPair F E).snd.singularCohomology (ModuleCat.of K K) K M m :=
  TopCat.singularCohomologyMap ((thomPair F E).map ≫ thomPairProj F E) m

/-- Definitional unfolding of `TauCeti.gysinSlitPullback`. -/
theorem gysinSlitPullback_def (m : ℕ) :
    gysinSlitPullback F E M m =
      TopCat.singularCohomologyMap ((thomPair F E).map ≫ thomPairProj F E) m :=
  rfl

/-- Evaluating `gysinSlitPullback` pulls back along `thomPairProj` and restricts along the
inclusion of the deleted total space. -/
@[simp, grind =]
theorem gysinSlitPullback_apply (m : ℕ)
    (b : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M m) :
    gysinSlitPullback F E M m b =
      TopCat.singularCohomologyMap (thomPair F E).map m
        (TopCat.singularCohomologyMap (thomPairProj F E) m b) := by
  rw [gysinSlitPullback_def, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]

/-- The Gysin connecting morphism
`δ_Gysin = Φ_u⁻¹ ∘ δ_{(E, E^\times)} : Hⁿ(E^\times; M) ⟶ H^q(B; M)` for `n + 1 = q + r` and a
Thom isomorphism class `u ∈ Hʳ(E, E^\times; K)`. -/
def gysinConnecting {r : ℕ} (n q : ℕ) (h : n + 1 = q + r)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u) :
    (thomPair F E).snd.singularCohomology (ModuleCat.of K K) K M n ⟶
      (TopCat.of B).singularCohomology (ModuleCat.of K K) K M q :=
  (thomPair F E).singularCohomologyδ (ModuleCat.of K K) K M n (q + r) h ≫
    ModuleCat.ofHom (hu.thomLinearEquiv (rfl : q + r = q + r)).symm.toLinearMap

/-- Definitional unfolding of `TauCeti.gysinConnecting`. -/
theorem gysinConnecting_def {r : ℕ} (n q : ℕ) (h : n + 1 = q + r)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u) :
    gysinConnecting F E M n q h hu =
      (thomPair F E).singularCohomologyδ (ModuleCat.of K K) K M n (q + r) h ≫
        ModuleCat.ofHom (hu.thomLinearEquiv (rfl : q + r = q + r)).symm.toLinearMap :=
  rfl

/-- Evaluating `gysinConnecting` applies the pair connecting morphism `singularCohomologyδ`
followed by the inverse Thom isomorphism. -/
@[simp, grind =]
theorem gysinConnecting_apply {r : ℕ} (n q : ℕ) (h : n + 1 = q + r)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u)
    (x : (thomPair F E).snd.singularCohomology (ModuleCat.of K K) K M n) :
    gysinConnecting F E M n q h hu x =
      (hu.thomLinearEquiv (rfl : q + r = q + r)).symm
        ((thomPair F E).singularCohomologyδ (ModuleCat.of K K) K M n (q + r) h x) :=
  rfl

/-- Pullback to the deleted total space followed by the Gysin connecting morphism vanishes:
`gysinSlitPullback ≫ gysinConnecting = 0`. -/
@[reassoc (attr := simp)]
theorem gysinSlitPullback_comp_gysinConnecting {r n q : ℕ} (h : n + 1 = q + r)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u) :
    gysinSlitPullback F E M n ≫ gysinConnecting F E M n q h hu = 0 := by
  ext b
  change gysinConnecting F E M n q h hu (gysinSlitPullback F E M n b) = 0
  rw [gysinSlitPullback_apply, gysinConnecting_apply]
  have hδ : (thomPair F E).singularCohomologyδ (ModuleCat.of K K) K M n (q + r) h
      (TopCat.singularCohomologyMap (thomPair F E).map n
        (TopCat.singularCohomologyMap (thomPairProj F E) n b)) = 0 := by
    have hcomp := ConcreteCategory.congr_hom
      ((thomPair F E).singularCohomologyMap_comp_singularCohomologyδ
        (ModuleCat.of K K) K M n (q + r) h)
      (TopCat.singularCohomologyMap (thomPairProj F E) n b)
    simpa only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using hcomp
  rw [hδ, map_zero]

end ThomIsoClass

section GysinSequence

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {K : Type w} [CommRing K] (M : ModuleCat.{w} K)

/-- Cup product on the right with the Euler class `e(u) ∈ Hʳ(B; K)` in the Gysin sequence
(`Hᵖ(B; M) ⟶ Hᵐ(B; M)` for `p + r = m`), sending `a ↦ a ⌣ e(u)`. -/
def gysinCupEuler {r : ℕ} (p m : ℕ) (h : p + r = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r) :
    (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p ⟶
      (TopCat.of B).singularCohomology (ModuleCat.of K K) K M m :=
  ModuleCat.ofHom (((TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom
    p r m h).flip (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E r u))

/-- Definitional unfolding of `TauCeti.gysinCupEuler`. -/
theorem gysinCupEuler_def {r : ℕ} (p m : ℕ) (h : p + r = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r) :
    gysinCupEuler F E M p m h u =
      ModuleCat.ofHom (((TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom
        p r m h).flip (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E r u)) :=
  rfl

/-- Evaluating `gysinCupEuler` takes the singular cup product on the right with the Euler class
of `u`. -/
@[simp, grind =]
theorem gysinCupEuler_apply {r : ℕ} (p m : ℕ) (h : p + r = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    gysinCupEuler F E M p m h u a =
      (TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom p r m h a
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E r u) :=
  rfl

/-- By the Thom–Euler cup-product identity, `gysinCupEuler` equals the Thom map followed by the
Euler operator `ζ^* ∘ j^*`. -/
theorem gysinCupEuler_apply_eq_eulerClass_thomMap {r p m : ℕ} (h : p + r = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    gysinCupEuler F E M p m h u a =
      eulerClass (ModuleCat.of K K) K M F E m (thomMap F E M r p m h u a) :=
  (eulerClass_thomMap_eq_singularCup F E M h u a).symm

/-- Cupping with `e(u)` followed by pullback to `E^\times` vanishes:
`gysinCupEuler ≫ gysinSlitPullback = 0`. -/
@[reassoc (attr := simp)]
theorem gysinCupEuler_comp_gysinSlitPullback {r p m : ℕ} (h : p + r = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r) :
    gysinCupEuler F E M p m h u ≫ gysinSlitPullback F E M m = 0 := by
  ext a
  change gysinSlitPullback F E M m (gysinCupEuler F E M p m h u a) = 0
  rw [gysinCupEuler_apply_eq_eulerClass_thomMap, eulerClass_def, ConcreteCategory.comp_apply,
    gysinSlitPullback_apply]
  have h1 : TopCat.singularCohomologyMap (thomPairProj F E) m
      (TopCat.singularCohomologyMap (zeroSectionHom F E) m
        ((thomPair F E).singularCohomologyπ (ModuleCat.of K K) K M m
          (thomMap F E M r p m h u a))) =
      (thomPair F E).singularCohomologyπ (ModuleCat.of K K) K M m
        (thomMap F E M r p m h u a) :=
    (thomPairProjCohomologyEquiv F E (ModuleCat.of K K) K M m).apply_symm_apply _
  rw [h1]
  have h2 := ConcreteCategory.congr_hom
    ((thomPair F E).singularCohomologyπ_comp_singularCohomologyMap (ModuleCat.of K K) K M m)
    (thomMap F E M r p m h u a)
  simpa only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using h2

/-- The Gysin connecting morphism followed by cupping with `e(u)` vanishes:
`gysinConnecting ≫ gysinCupEuler = 0`. -/
@[reassoc (attr := simp)]
theorem gysinConnecting_comp_gysinCupEuler {r n q m : ℕ} (hn : n + 1 = q + r) (hq : q + r = m)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u) :
    gysinConnecting F E M n q hn hu ≫ gysinCupEuler F E M q m hq u = 0 := by
  subst hq
  ext x
  change gysinCupEuler F E M q (q + r) rfl u (gysinConnecting F E M n q hn hu x) = 0
  rw [gysinConnecting_apply, gysinCupEuler_apply_eq_eulerClass_thomMap,
    hu.thomMap_thomLinearEquiv_symm_apply, eulerClass_def, ConcreteCategory.comp_apply]
  have hδπ : (thomPair F E).singularCohomologyπ (ModuleCat.of K K) K M (q + r)
      ((thomPair F E).singularCohomologyδ (ModuleCat.of K K) K M n (q + r) hn x) = 0 := by
    have hcomp := ConcreteCategory.congr_hom
      (((thomPair F E).shortExact_singularCochainComplexShortComplex
        (ModuleCat.of K K) K M).δ_comp n (q + r) (by simpa using hn)) x
    simpa only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using hcomp
  rw [hδπ, map_zero]

/-- **Exactness of the Gysin sequence at `Hᵐ(B; M)`.** For `p + r = m` and a Thom isomorphism
class `u ∈ Hʳ(E, E^\times; K)` for `M`, the sequence
`Hᵖ(B; M) ⟶[- ⌣ e(u)] Hᵐ(B; M) ⟶[π₀^*] Hᵐ(E^\times; M)` is exact. -/
theorem gysin_exact_base {r p m : ℕ} (h : p + r = m)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u) :
    (ShortComplex.mk (gysinCupEuler F E M p m h u) (gysinSlitPullback F E M m)
      (gysinCupEuler_comp_gysinSlitPullback F E M h u)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro b hb
  change gysinSlitPullback F E M m b = 0 at hb
  rw [gysinSlitPullback_apply] at hb
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((thomPair F E).singularCohomology_exact_space (ModuleCat.of K K) K M m)
    (TopCat.singularCohomologyMap (thomPairProj F E) m b) hb
  change (thomPair F E).singularCohomologyπ (ModuleCat.of K K) K M m y =
    TopCat.singularCohomologyMap (thomPairProj F E) m b at hy
  refine ⟨(hu.thomLinearEquiv h).symm y, ?_⟩
  change gysinCupEuler F E M p m h u ((hu.thomLinearEquiv h).symm y) = b
  rw [gysinCupEuler_apply_eq_eulerClass_thomMap, hu.thomMap_thomLinearEquiv_symm_apply,
    eulerClass_def, ConcreteCategory.comp_apply, hy]
  exact (thomPairProjCohomologyEquiv F E (ModuleCat.of K K) K M m).symm_apply_apply b

/-- **Exactness of the Gysin sequence at `Hⁿ(E^\times; M)`.** For `n + 1 = q + r` and a Thom
isomorphism class `u ∈ Hʳ(E, E^\times; K)` for `M`, the sequence
`Hⁿ(B; M) ⟶[π₀^*] Hⁿ(E^\times; M) ⟶[δ_Gysin] H^q(B; M)` is exact. -/
theorem gysin_exact_slit {r n q : ℕ} (h : n + 1 = q + r)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u) :
    (ShortComplex.mk (gysinSlitPullback F E M n) (gysinConnecting F E M n q h hu)
      (gysinSlitPullback_comp_gysinConnecting F E M h hu)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  change gysinConnecting F E M n q h hu x = 0 at hx
  rw [gysinConnecting_apply] at hx
  have hδ : (thomPair F E).singularCohomologyδ (ModuleCat.of K K) K M n (q + r) h x = 0 :=
    (hu.thomLinearEquiv (rfl : q + r = q + r)).symm.injective (hx.trans (map_zero _).symm)
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((thomPair F E).singularCohomology_exact_subspace (ModuleCat.of K K) K M n (q + r) h)
    x hδ
  change TopCat.singularCohomologyMap (thomPair F E).map n z = x at hz
  refine ⟨TopCat.singularCohomologyMap (zeroSectionHom F E) n z, ?_⟩
  change gysinSlitPullback F E M n (TopCat.singularCohomologyMap (zeroSectionHom F E) n z) = x
  rw [gysinSlitPullback_apply]
  have hz' : TopCat.singularCohomologyMap (thomPairProj F E) n
      (TopCat.singularCohomologyMap (zeroSectionHom F E) n z) = z :=
    (thomPairProjCohomologyEquiv F E (ModuleCat.of K K) K M n).apply_symm_apply z
  rw [hz', hz]

/-- **Exactness of the Gysin sequence at `H^q(B; M)`.** For `n + 1 = q + r` and `q + r = m` and a
Thom isomorphism class `u ∈ Hʳ(E, E^\times; K)` for `M`, the sequence
`Hⁿ(E^\times; M) ⟶[δ_Gysin] H^q(B; M) ⟶[- ⌣ e(u)] Hᵐ(B; M)` is exact. -/
theorem gysin_exact_connecting {r n q m : ℕ} (hn : n + 1 = q + r) (hq : q + r = m)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u) :
    (ShortComplex.mk (gysinConnecting F E M n q hn hu) (gysinCupEuler F E M q m hq u)
      (gysinConnecting_comp_gysinCupEuler F E M hn hq hu)).Exact := by
  subst hq
  rw [ShortComplex.moduleCat_exact_iff]
  intro a ha
  change gysinCupEuler F E M q (q + r) rfl u a = 0 at ha
  rw [gysinCupEuler_apply_eq_eulerClass_thomMap, eulerClass_def, ConcreteCategory.comp_apply] at ha
  have hπ : (thomPair F E).singularCohomologyπ (ModuleCat.of K K) K M (q + r)
      (thomMap F E M r q (q + r) rfl u a) = 0 := by
    have h0 := congrArg (TopCat.singularCohomologyMap (thomPairProj F E) (q + r)) ha
    rw [map_zero] at h0
    exact ((thomPairProjCohomologyEquiv F E (ModuleCat.of K K) K M (q + r)).apply_symm_apply
      _).symm.trans h0
  obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((thomPair F E).singularCohomology_exact_relative (ModuleCat.of K K) K M n (q + r) hn)
    (thomMap F E M r q (q + r) rfl u a) hπ
  change (thomPair F E).singularCohomologyδ (ModuleCat.of K K) K M n (q + r) hn x =
    thomMap F E M r q (q + r) rfl u a at hx
  refine ⟨x, ?_⟩
  change gysinConnecting F E M n q hn hu x = a
  rw [gysinConnecting_apply, hx]
  exact hu.thomLinearEquiv_symm_thomMap_apply rfl a

end GysinSequence

/-! ### Rank-zero Thom isomorphism witnesses versus positive-rank trivialization -/

section RankZeroWitnesses

/-- When every fiber `E b` of a bundle is a subsingleton, its deleted total space
`zeroSectionCompl F E` is empty. -/
theorem isEmpty_zeroSectionCompl_of_subsingleton_fiber {B : Type w} (F : Type*) (E : B → Type w)
    [∀ b, Zero (E b)] [∀ b, Subsingleton (E b)] :
    IsEmpty (zeroSectionCompl F E) :=
  ⟨fun v ↦ (mem_zeroSectionCompl.1 v.2) (Subsingleton.elim _ _)⟩

/-- The deleted total space of the rank-zero trivial bundle
`Bundle.Trivial B (EuclideanSpace ℝ (Fin 0))` is empty. -/
scoped instance instIsEmptyZeroSectionComplTrivialFinZero (B : Type) :
    IsEmpty (zeroSectionCompl (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0)))) :=
  isEmpty_zeroSectionCompl_of_subsingleton_fiber (EuclideanSpace ℝ (Fin 0))
    (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0)))

/-- The subspace component of the rank-zero trivial bundle's Thom pair
`thomPair (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0)))` is empty. -/
scoped instance instIsEmptyThomPairSndTrivialFinZero (B : Type) [TopologicalSpace B] :
    IsEmpty (thomPair (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0)))).snd :=
  inferInstanceAs (IsEmpty (zeroSectionCompl (EuclideanSpace ℝ (Fin 0))
    (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0)))))

/-- The canonical degree-zero Thom isomorphism class `u₀ = (j^*)⁻¹(1_{E₀}) ∈ H⁰(E₀, ∅; K)` on
the rank-zero trivial real vector bundle `E₀ = Bundle.Trivial B (EuclideanSpace ℝ (Fin 0))`. -/
def trivialRankZeroThomClass (B : Type) [TopologicalSpace B] (K : Type) [CommRing K] :
    (thomPair (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0)))).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) 0 :=
  inv ((thomPair (EuclideanSpace ℝ (Fin 0))
    (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0)))).singularCohomologyπ
      (ModuleCat.of K K) K (ModuleCat.of K K) 0)
    (((thomPair (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0)))).fst.singularCochainComplex
        (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
      ((thomPair (EuclideanSpace ℝ (Fin 0))
        (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0)))).fst.constSingularCocycle K
          (𝟙 (ModuleCat.of K K))))

/-- Definitional unfolding of `TauCeti.trivialRankZeroThomClass`. -/
theorem trivialRankZeroThomClass_def (B : Type) [TopologicalSpace B] (K : Type) [CommRing K] :
    trivialRankZeroThomClass B K =
      inv ((thomPair (EuclideanSpace ℝ (Fin 0))
        (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0)))).singularCohomologyπ
          (ModuleCat.of K K) K (ModuleCat.of K K) 0)
        (((thomPair (EuclideanSpace ℝ (Fin 0))
          (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0)))).fst.singularCochainComplex
            (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
          ((thomPair (EuclideanSpace ℝ (Fin 0))
            (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0)))).fst.constSingularCocycle K
              (𝟙 (ModuleCat.of K K)))) :=
  rfl

/-- Ambient restriction `j^*` carries `trivialRankZeroThomClass B K` to the multiplicative identity
cocycle class `1_{E₀} ∈ H⁰(E₀; K)`. -/
@[simp, grind =]
theorem singularCohomologyπ_trivialRankZeroThomClass (B : Type) [TopologicalSpace B]
    (K : Type) [CommRing K] :
    (thomPair (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0)))).singularCohomologyπ
      (ModuleCat.of K K) K (ModuleCat.of K K) 0 (trivialRankZeroThomClass B K) =
      ((thomPair (EuclideanSpace ℝ (Fin 0))
        (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0)))).fst.singularCochainComplex
          (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
        ((thomPair (EuclideanSpace ℝ (Fin 0))
          (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0)))).fst.constSingularCocycle K
            (𝟙 (ModuleCat.of K K))) := by
  simpa only [trivialRankZeroThomClass_def, ConcreteCategory.comp_apply,
    ConcreteCategory.id_apply] using
    ConcreteCategory.congr_hom (IsIso.inv_hom_id
      ((thomPair (EuclideanSpace ℝ (Fin 0))
        (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0)))).singularCohomologyπ
          (ModuleCat.of K K) K (ModuleCat.of K K) 0)) _

/-- `trivialRankZeroThomClass B K` is a genuine Thom isomorphism class (`IsThomIsoClass`) in all
degrees for every topological space `B`, commutative ring `K`, and `K`-module `M`. -/
theorem isThomIsoClass_trivialRankZeroThomClass (B : Type) [TopologicalSpace B]
    (K : Type) [CommRing K] (M : ModuleCat.{0} K) :
    IsThomIsoClass (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0))) M
      (trivialRankZeroThomClass B K) := by
  intro p m h
  have hpm : p = m := by omega
  subst hpm
  let E₀ := Bundle.Trivial B (EuclideanSpace ℝ (Fin 0))
  let πMap := (thomPair (EuclideanSpace ℝ (Fin 0)) E₀).singularCohomologyπ
    (ModuleCat.of K K) K M p
  have hcomp : ∀ a, πMap (thomMap (EuclideanSpace ℝ (Fin 0)) E₀ M 0 p p h
      (trivialRankZeroThomClass B K) a) =
      TopCat.singularCohomologyMap (thomPairProj (EuclideanSpace ℝ (Fin 0)) E₀) p a := by
    intro a
    dsimp only [πMap]
    rw [thomMap_apply, TopPair.singularCohomologyπ_singularCup]
    have hu₀ : (thomPair (EuclideanSpace ℝ (Fin 0)) E₀).singularCohomologyπ
        (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) 0 (trivialRankZeroThomClass B K) =
        ((thomPair (EuclideanSpace ℝ (Fin 0)) E₀).fst.singularCochainComplex
          (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K))).homologyπ 0
          ((thomPair (EuclideanSpace ℝ (Fin 0)) E₀).fst.constSingularCocycle K
            (𝟙 (𝟙_ (ModuleCat.{0} K)))) :=
      singularCohomologyπ_trivialRankZeroThomClass B K
    rw [hu₀]
    exact TopCat.singularCup_constSingularCocycle_right
      (thomPair (EuclideanSpace ℝ (Fin 0)) E₀).fst K
      (η := 𝟙 (𝟙_ (ModuleCat.{0} K))) (by monoidal) (by monoidal) h _
  have hπInj : Function.Injective πMap := fun x y hxy ↦ by
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
      (ConcreteCategory.congr_hom (IsIso.hom_inv_id πMap) x).symm.trans
        ((congrArg (inv πMap) hxy).trans (ConcreteCategory.congr_hom (IsIso.hom_inv_id πMap) y))
  have hprojBij : Function.Bijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
        (thomPairProj (EuclideanSpace ℝ (Fin 0)) E₀) p) :=
    (thomPairProjCohomologyEquiv
      (EuclideanSpace ℝ (Fin 0)) E₀ (ModuleCat.of K K) K M p).bijective
  refine ⟨fun a₁ a₂ ha ↦ hprojBij.1 ?_, fun y ↦ ?_⟩
  · rw [← hcomp a₁, ← hcomp a₂, ha]
  · obtain ⟨a, ha⟩ := hprojBij.2 (πMap y)
    exact ⟨a, hπInj ((hcomp a).trans ha)⟩

/-- The Euler class of `trivialRankZeroThomClass B K` equals the multiplicative identity cocycle
class `1_B ∈ H⁰(B; K)`. -/
@[simp, grind =]
theorem eulerClass_trivialRankZeroThomClass (B : Type) [TopologicalSpace B]
    (K : Type) [CommRing K] :
    eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0))) 0 (trivialRankZeroThomClass B K) =
      ((TopCat.of B).singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
        ((TopCat.of B).constSingularCocycle K (𝟙 (ModuleCat.of K K))) := by
  rw [eulerClass_def, ConcreteCategory.comp_apply, singularCohomologyπ_trivialRankZeroThomClass,
    TopCat.singularCohomologyMap_homologyπ_constSingularCocycle]

/-- Over every nonempty base `B` and every nontrivial commutative ring `K`, the Euler class of the
rank-zero Thom isomorphism class `trivialRankZeroThomClass B K` is nonzero (`e(u₀) ≠ 0`). -/
theorem eulerClass_trivialRankZeroThomClass_ne_zero (B : Type) [TopologicalSpace B] [Nonempty B]
    (K : Type) [CommRing K] [Nontrivial K] :
    eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial B (EuclideanSpace ℝ (Fin 0))) 0 (trivialRankZeroThomClass B K) ≠ 0 := by
  intro h0
  rw [eulerClass_trivialRankZeroThomClass] at h0
  obtain ⟨b₀⟩ := ‹Nonempty B›
  let ι : TopCat.of PUnit.{1} ⟶ TopCat.of B := TopCat.ofHom (ContinuousMap.const PUnit.{1} b₀)
  have hpt := congrArg (TopCat.singularCohomologyMap ι 0) h0
  rw [map_zero, TopCat.singularCohomologyMap_homologyπ_constSingularCocycle] at hpt
  have hid := congrArg (singularCohomologyPointZeroIso
      (ModuleCat.of K K) K (ModuleCat.of K K) (TopCat.of PUnit.{1})).hom hpt
  rw [map_zero, singularCohomologyPointZeroIso_hom_constSingularCocycle] at hid
  have h10 : (1 : K) = 0 := by
    simpa using ConcreteCategory.congr_hom hid (1 : K)
  exact one_ne_zero h10

attribute [local instance high] ModuleCat.instLinear in
/-- Concrete integral Circle witness: on `Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 0))` with
coefficients in `ℤ`, the Euler class of `trivialRankZeroThomClass Circle ℤ` is nonzero. -/
theorem eulerClass_trivialRankZeroThomClass_circle_int_ne_zero :
    eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 0))) 0
      (trivialRankZeroThomClass Circle ℤ) ≠ 0 :=
  eulerClass_trivialRankZeroThomClass_ne_zero Circle ℤ

/-- Negative witness for `IsThomIsoClass`: over any nonempty base `B` (such as `Circle`) and any
nontrivial commutative ring `K` (such as `ℤ`), the zero class `0 ∈ Hʳ(E, E^\times; K)` is never a
Thom isomorphism class for `K`. -/
theorem not_isThomIsoClass_zero {B : Type w} [TopologicalSpace B] [Nonempty B]
    (F : Type*) [TopologicalSpace F] (E : B → Type w) [TopologicalSpace (TotalSpace F E)]
    [∀ b, Zero (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    (K : Type w) [CommRing K] [Nontrivial K] (r : ℕ) :
    ¬ IsThomIsoClass F E (ModuleCat.of K K)
        (0 : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r) := by
  intro hu
  have hinj := (hu 0 r (Nat.zero_add r)).1
  let oneB : (TopCat.of B).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 0 :=
    ((TopCat.of B).singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
      ((TopCat.of B).constSingularCocycle K (𝟙 (ModuleCat.of K K)))
  have hEq : thomMap F E (ModuleCat.of K K) r 0 r (Nat.zero_add r) 0 oneB =
      thomMap F E (ModuleCat.of K K) r 0 r (Nat.zero_add r) 0 0 := by
    simp
  have honeZero : oneB = 0 := hinj hEq
  obtain ⟨b₀⟩ := ‹Nonempty B›
  let ι : TopCat.of PUnit.{w + 1} ⟶ TopCat.of B :=
    TopCat.ofHom (ContinuousMap.const PUnit.{w + 1} b₀)
  have hpt := congrArg (TopCat.singularCohomologyMap ι 0) honeZero
  rw [map_zero] at hpt
  dsimp only [oneB] at hpt
  rw [TopCat.singularCohomologyMap_homologyπ_constSingularCocycle] at hpt
  have hid := congrArg (singularCohomologyPointZeroIso
      (ModuleCat.of K K) K (ModuleCat.of K K) (TopCat.of PUnit.{w + 1})).hom hpt
  rw [map_zero, singularCohomologyPointZeroIso_hom_constSingularCocycle] at hid
  have h10 : (1 : K) = 0 := by
    simpa using ConcreteCategory.congr_hom hid (1 : K)
  exact one_ne_zero h10

/-- Contrast witness on `Circle`: on the positive-rank trivial real line bundle
`Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 1))`, the Euler class operator vanishes in every
degree and for arbitrary coefficients. -/
theorem eulerClass_trivial_circle_fin_one_eq_zero
    {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    eulerClass R k M (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 1))) n = 0 :=
  eulerClass_eq_zero_of_hasNowhereVanishingSection R k M
    Bundle.hasNowhereVanishingSection_trivial_circle_fin_one n

end RankZeroWitnesses

end TauCeti
