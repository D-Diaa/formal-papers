module

public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import TauCeti.Topology.VectorBundle.Smul
public import TauCeti.Topology.VectorBundle.Thom.Isomorphism

/-!
# Zero-Section Retraction, Nowhere-Vanishing Sections, and the Thom–Euler Cup Identity

For a real vector bundle $\pi : E \to B$ with model fiber $F$, zero section $\zeta : B \to E$, and
Thom pair $(E, E^\times)$ (`TauCeti.thomPair F E`), this module constructs the fiberwise radial
zero-section homotopy equivalence $B \simeq_{\mathrm{h}} E$ (`Bundle.zeroSectionHomotopyEquiv`),
the induced mutual-inverse singular cohomology isomorphisms `TauCeti.thomPairProjCohomologyEquiv`,
nowhere-vanishing continuous sections (`Bundle.HasNowhereVanishingSection`) on trivial and
direct-sum stabilized bundles, the Thom–Euler cup-product identity
$\zeta^*(j^*(\Phi_u(a))) = a \smile e(u)$ (`TauCeti.eulerClass_thomMap_eq_singularCup`), and the
resulting primary Euler obstruction and stabilization vanishing theorems.

## Main declarations

- `Bundle.zeroSectionHomotopyEquiv`: homotopy equivalence $B \simeq_{\mathrm{h}} E$ via the zero
  section and bundle projection.
- `TauCeti.thomPairProjCohomologyEquiv`: $k$-linear singular cohomology equivalence
  $H^n(B; R, M) \simeq_k H^n(E; R, M)$ with forward map $\pi^*$ and inverse $\zeta^*$.
- `Bundle.HasNowhereVanishingSection`: existence of a continuous nowhere-vanishing section, with
  `Bundle.hasNowhereVanishingSection_trivial`, `Bundle.hasNowhereVanishingSection_prod_trivial`,
  `Bundle.not_hasNowhereVanishingSection_rankZero`, and positive/negative `Circle` witnesses.
- `TauCeti.eulerClass_thomMap_eq_singularCup`: the Thom–Euler cup-product identity
  $\zeta^*(j^*(\Phi_u(a))) = a \smile e(u)$.
- `TauCeti.eulerClass_eq_zero_of_hasNowhereVanishingSection`,
  `TauCeti.not_hasNowhereVanishingSection_of_eulerClass_ne_zero`,
  `TauCeti.eulerClass_prod_trivial_eq_zero`: primary Euler obstruction and stabilization vanishing.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory Limits MonoidalCategory Set
open scoped unitInterval ContinuousMap

universe w v u

/-! ### Zero-section homotopy equivalence and nowhere-vanishing sections -/

namespace Bundle

section ZeroSectionHomotopyEquiv

variable {B : Type*} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Fiberwise radial contraction `(t, v) ↦ (1 - t) • v` exhibits the zero section
`zeroSection F E` and the bundle projection `π F E` as mutual homotopy inverses. -/
def zeroSectionHomotopyEquiv : B ≃ₕ TotalSpace F E where
  toFun := ⟨zeroSection F E, Trivialization.continuous_zeroSection ℝ⟩
  invFun := ⟨π F E, FiberBundle.continuous_proj F E⟩
  left_inv := ContinuousMap.Homotopic.refl (ContinuousMap.id B)
  right_inv := ⟨ContinuousMap.Homotopy.symm
    { toFun := fun p ↦ TotalSpace.mk' F p.2.proj ((1 - (p.1 : ℝ)) • p.2.2)
      continuous_toFun :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul_totalSpace
          continuous_snd
      map_zero_left := fun v ↦ by simp
      map_one_left := fun v ↦ by simp [zeroSection] }⟩

/-- Definitional expansion of `Bundle.zeroSectionHomotopyEquiv`. -/
theorem zeroSectionHomotopyEquiv_def :
    zeroSectionHomotopyEquiv F E =
      { toFun := ⟨zeroSection F E, Trivialization.continuous_zeroSection ℝ⟩
        invFun := ⟨π F E, FiberBundle.continuous_proj F E⟩
        left_inv := ContinuousMap.Homotopic.refl (ContinuousMap.id B)
        right_inv := ⟨ContinuousMap.Homotopy.symm
          { toFun := fun p ↦ TotalSpace.mk' F p.2.proj ((1 - (p.1 : ℝ)) • p.2.2)
            continuous_toFun :=
              (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul_totalSpace
                continuous_snd
            map_zero_left := fun v ↦ by simp
            map_one_left := fun v ↦ by simp [zeroSection] }⟩ } :=
  rfl

/-- The forward map of `Bundle.zeroSectionHomotopyEquiv` is the zero section
`Bundle.zeroSection F E`. -/
@[simp, grind =]
theorem coe_zeroSectionHomotopyEquiv (b : B) :
    zeroSectionHomotopyEquiv F E b = zeroSection F E b :=
  rfl

/-- The inverse map of `Bundle.zeroSectionHomotopyEquiv` is the bundle projection
`TotalSpace.proj`. -/
@[simp, grind =]
theorem coe_zeroSectionHomotopyEquiv_symm (v : TotalSpace F E) :
    (zeroSectionHomotopyEquiv F E).symm v = v.proj :=
  rfl

end ZeroSectionHomotopyEquiv

section NowhereVanishingSection

private lemma totalSpace_mk_cast_snd {B : Type*} {F : Type*} {E : B → Type*}
    (p : TotalSpace F E) {b : B} (h : p.proj = b) :
    TotalSpace.mk' F b (h ▸ p.2) = p := by
  rcases p with ⟨b', x⟩
  dsimp at h
  subst h
  rfl

private lemma totalSpace_cast_snd_ne_zero {B : Type*} {F : Type*} {E : B → Type*}
    [∀ b, Zero (E b)] (p : TotalSpace F E) {b : B} (h : p.proj = b) (hp : p.2 ≠ 0) :
    (h ▸ p.2 : E b) ≠ 0 := by
  rcases p with ⟨b', x⟩
  dsimp at h hp
  subst h
  exact hp

variable {B : Type*} [TopologicalSpace B] (F : Type*) (E : B → Type*)
  [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)]

/-- A bundle `E → B` with model fiber `F` admits a *nowhere-vanishing continuous section* if there
exists a section `s : ∀ b, E b` whose total-space graph `b ↦ ⟨b, s b⟩` is continuous and which
satisfies `s b ≠ 0` at every point `b : B`. -/
def HasNowhereVanishingSection : Prop :=
  ∃ s : ∀ b, E b, Continuous (fun b ↦ TotalSpace.mk' F b (s b)) ∧ ∀ b, s b ≠ 0

/-- Definitional unfolding of `Bundle.HasNowhereVanishingSection`. -/
theorem hasNowhereVanishingSection_def :
    HasNowhereVanishingSection F E =
      (∃ s : ∀ b, E b, Continuous (fun b ↦ TotalSpace.mk' F b (s b)) ∧ ∀ b, s b ≠ 0) :=
  rfl

/-- Unfolding equivalence for `Bundle.HasNowhereVanishingSection`. -/
@[grind =]
theorem hasNowhereVanishingSection_iff :
    HasNowhereVanishingSection F E ↔
      ∃ s : ∀ b, E b, Continuous (fun b ↦ TotalSpace.mk' F b (s b)) ∧ ∀ b, s b ≠ 0 :=
  Iff.rfl

/-- Characterization of `Bundle.HasNowhereVanishingSection` in terms of bundled continuous maps
`f : C(B, TotalSpace F E)` right-inverse to `TotalSpace.proj` with nonzero fiber coordinates. -/
theorem hasNowhereVanishingSection_iff_continuousMap :
    HasNowhereVanishingSection F E ↔
      ∃ f : C(B, TotalSpace F E), (∀ b, (f b).proj = b) ∧ ∀ b, (f b).2 ≠ 0 := by
  rw [hasNowhereVanishingSection_iff]
  constructor
  · rintro ⟨s, hs, hs₀⟩
    exact ⟨⟨fun b ↦ TotalSpace.mk' F b (s b), hs⟩, fun _ ↦ rfl, hs₀⟩
  · rintro ⟨f, hproj, hne⟩
    refine ⟨fun b ↦ hproj b ▸ (f b).2, ?_, fun b ↦
      totalSpace_cast_snd_ne_zero (f b) (hproj b) (hne b)⟩
    have hEq : (fun b ↦ TotalSpace.mk' F b (hproj b ▸ (f b).2)) = ⇑f :=
      funext fun b ↦ totalSpace_mk_cast_snd (f b) (hproj b)
    rw [hEq]
    exact f.continuous

end NowhereVanishingSection

section NowhereVanishingSectionCompl

variable {B : Type w} [TopologicalSpace B] (F : Type*) (E : B → Type w)
  [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)]

/-- Characterization of `Bundle.HasNowhereVanishingSection` as a continuous section whose image lies
in the deleted total space `TauCeti.zeroSectionCompl F E`. -/
theorem hasNowhereVanishingSection_iff_range_subset_zeroSectionCompl :
    HasNowhereVanishingSection F E ↔
      ∃ s : ∀ b, E b, Continuous (fun b ↦ TotalSpace.mk' F b (s b)) ∧
        range (fun b ↦ TotalSpace.mk' F b (s b)) ⊆ TauCeti.zeroSectionCompl F E := by
  rw [hasNowhereVanishingSection_iff]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  simp [Set.range_subset_iff]

end NowhereVanishingSectionCompl

section TrivialAndStabilizedSections

/-- Every trivial bundle `Bundle.Trivial B V` over a topological space `B` with nontrivial fiber `V`
admits a constant nowhere-vanishing continuous section `b ↦ (b, v₀)`. -/
theorem hasNowhereVanishingSection_trivial (B : Type*) [TopologicalSpace B]
    (V : Type*) [TopologicalSpace V] [Zero V] [Nontrivial V] :
    HasNowhereVanishingSection V (Bundle.Trivial B V) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  refine ⟨fun _ ↦ v₀, ?_, fun _ ↦ hv₀⟩
  exact (Bundle.Trivial.homeomorphProd B V).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

/-- Stabilizing any real vector bundle `E → B` by taking its direct sum `E ×ᵇ Bundle.Trivial B V`
with a trivial bundle of nontrivial fiber `V` produces a canonical nowhere-vanishing continuous
section `b ↦ (0, v₀)`. -/
theorem hasNowhereVanishingSection_prod_trivial {B : Type*} [TopologicalSpace B]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    (V : Type*) [TopologicalSpace V] [Zero V] [Nontrivial V] :
    HasNowhereVanishingSection (F × V) (E ×ᵇ Bundle.Trivial B V) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  refine ⟨fun b ↦ ((0 : E b), v₀), ?_, fun _ h ↦ hv₀ (congrArg Prod.snd h)⟩
  rw [(FiberBundle.Prod.isInducing_diag F E V (Bundle.Trivial B V)).continuous_iff]
  refine Continuous.prodMk (Trivialization.continuous_zeroSection ℝ) ?_
  exact (Bundle.Trivial.homeomorphProd B V).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

/-- Specialization of `Bundle.hasNowhereVanishingSection_prod_trivial` to stabilization by a trivial
real line summand `Bundle.Trivial B (EuclideanSpace ℝ (Fin 1))`. -/
theorem hasNowhereVanishingSection_prod_trivial_euclideanSpace_fin_one
    {B : Type*} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] :
    HasNowhereVanishingSection (F × EuclideanSpace ℝ (Fin 1))
      (E ×ᵇ Bundle.Trivial B (EuclideanSpace ℝ (Fin 1))) :=
  hasNowhereVanishingSection_prod_trivial F E (EuclideanSpace ℝ (Fin 1))

end TrivialAndStabilizedSections

section RankZeroObstruction

/-- If the model fiber `F` of a fiber bundle `E → B` is a subsingleton, then every fiber `E b` is
a subsingleton. -/
theorem subsingleton_fiber_of_subsingleton {B : Type*} [TopologicalSpace B]
    (F : Type*) [TopologicalSpace F] [Subsingleton F]
    (E : B → Type*) [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] (b : B) :
    Subsingleton (E b) := by
  refine ⟨fun x y ↦ ?_⟩
  let e := trivializationAt F E b
  have hx : (⟨b, x⟩ : TotalSpace F E) ∈ e.source :=
    e.mem_source.2 (FiberBundle.mem_baseSet_trivializationAt F E b)
  have hy : (⟨b, y⟩ : TotalSpace F E) ∈ e.source :=
    e.mem_source.2 (FiberBundle.mem_baseSet_trivializationAt F E b)
  have heq : e ⟨b, x⟩ = e ⟨b, y⟩ := by
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    rw [e.coe_fst hx, e.coe_fst hy]
  exact TotalSpace.mk_inj.1 (e.injOn hx hy heq)

/-- A rank-zero fiber bundle (`[Subsingleton F]`) over a nonempty base `B` admits no
nowhere-vanishing continuous section. -/
theorem not_hasNowhereVanishingSection_rankZero {B : Type*} [TopologicalSpace B] [Nonempty B]
    (F : Type*) [TopologicalSpace F] [Subsingleton F]
    (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] :
    ¬ HasNowhereVanishingSection F E := by
  rintro ⟨s, _, hs₀⟩
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have hsub : Subsingleton (E b₀) := subsingleton_fiber_of_subsingleton F E b₀
  exact hs₀ b₀ (Subsingleton.elim (s b₀) 0)

/-- Negative witness on the nontrivial base `Circle`: the rank-zero trivial bundle
`Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 0))` admits no nowhere-vanishing section. -/
theorem not_hasNowhereVanishingSection_trivial_circle_fin_zero :
    ¬ HasNowhereVanishingSection (EuclideanSpace ℝ (Fin 0))
        (Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 0))) :=
  not_hasNowhereVanishingSection_rankZero (EuclideanSpace ℝ (Fin 0))
    (Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 0)))

/-- Positive witness on the nontrivial base `Circle`: the rank-one trivial real line bundle
`Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 1))` admits a nowhere-vanishing section. -/
theorem hasNowhereVanishingSection_trivial_circle_fin_one :
    HasNowhereVanishingSection (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 1))) :=
  hasNowhereVanishingSection_trivial Circle (EuclideanSpace ℝ (Fin 1))

end RankZeroObstruction

end Bundle

/-! ### Cohomology equivalence of the zero section, Thom–Euler cup identity, and Gysin sequence -/

namespace TauCeti

section ZeroSectionCohomology

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Following the zero section `B ⟶ E` by the bundle projection `E ⟶ B` is strictly the identity
on `TopCat.of B`. -/
@[reassoc (attr := simp)]
theorem zeroSectionHom_comp_thomPairProj :
    zeroSectionHom F E ≫ thomPairProj F E = 𝟙 (TopCat.of B) :=
  TopCat.ext fun b ↦ (thomPairProj_apply F E _).trans
    (congrArg TotalSpace.proj (zeroSectionHom_apply F E b))

/-- Following the bundle projection `E ⟶ B` by the zero section `B ⟶ E` is homotopic to the
identity on `(thomPair F E).fst` via fiberwise radial contraction. -/
theorem thomPairProj_comp_zeroSectionHom_homotopic :
    Nonempty (TopCat.Homotopy (thomPairProj F E ≫ zeroSectionHom F E)
      (𝟙 (thomPair F E).fst)) := by
  have heq : thomPairProj F E ≫ zeroSectionHom F E =
      TopCat.ofHom ((Bundle.zeroSectionHomotopyEquiv F E).toFun.comp
        (Bundle.zeroSectionHomotopyEquiv F E).invFun) :=
    TopCat.ext fun v ↦ (zeroSectionHom_apply F E _).trans
      (congrArg (zeroSection F E) (thomPairProj_apply F E v))
  rw [heq]
  exact (Bundle.zeroSectionHomotopyEquiv F E).right_inv

section ArbitraryCoefficients

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- On singular cohomology in any degree `n`, pullback along `π : E ⟶ B` followed by pullback
along the zero section `ζ : B ⟶ E` is the identity on `Hⁿ(B; R, M)`. -/
@[reassoc (attr := simp)]
theorem singularCohomologyMap_thomPairProj_comp_zeroSectionHom (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (thomPairProj F E) n ≫
      TopCat.singularCohomologyMap (zeroSectionHom F E) n = 𝟙 _ := by
  rw [← TopCat.singularCohomologyMap_comp, zeroSectionHom_comp_thomPairProj,
    TopCat.singularCohomologyMap_id]

/-- On singular cohomology in any degree `n`, pullback along the zero section `ζ : B ⟶ E`
followed by pullback along `π : E ⟶ B` is the identity on `Hⁿ(E; R, M)`. -/
@[reassoc (attr := simp)]
theorem singularCohomologyMap_zeroSectionHom_comp_thomPairProj (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (zeroSectionHom F E) n ≫
      TopCat.singularCohomologyMap (thomPairProj F E) n = 𝟙 _ := by
  obtain ⟨H⟩ := thomPairProj_comp_zeroSectionHom_homotopic F E
  rw [← TopCat.singularCohomologyMap_comp, H.congr_singularCohomologyMap R k M n,
    TopCat.singularCohomologyMap_id]

/-- Pullback along the bundle projection `thomPairProj F E` is an isomorphism on singular
cohomology in every degree and for arbitrary coefficients. -/
instance isIso_singularCohomologyMap_thomPairProj (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (thomPairProj F E) n) :=
  ⟨TopCat.singularCohomologyMap (zeroSectionHom F E) n,
    singularCohomologyMap_thomPairProj_comp_zeroSectionHom F E R k M n,
    singularCohomologyMap_zeroSectionHom_comp_thomPairProj F E R k M n⟩

/-- Pullback along the zero section `zeroSectionHom F E` is an isomorphism on singular cohomology
in every degree and for arbitrary coefficients. -/
instance isIso_singularCohomologyMap_zeroSectionHom (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (zeroSectionHom F E) n) :=
  ⟨TopCat.singularCohomologyMap (thomPairProj F E) n,
    singularCohomologyMap_zeroSectionHom_comp_thomPairProj F E R k M n,
    singularCohomologyMap_thomPairProj_comp_zeroSectionHom F E R k M n⟩

/-- The `k`-linear singular cohomology equivalence `Hⁿ(B; R, M) ≃ₗ[k] Hⁿ(E; R, M)` with forward
map pullback `π^*` along the bundle projection and inverse pullback `ζ^*` along the zero section. -/
def thomPairProjCohomologyEquiv (n : ℕ) :
    (TopCat.of B).singularCohomology R k M n ≃ₗ[k]
      (thomPair F E).fst.singularCohomology R k M n :=
  LinearEquiv.ofLinearMap
    (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (thomPairProj F E) n).hom
    (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (zeroSectionHom F E) n).hom
    (ModuleCat.hom_ext_iff.mp
      (singularCohomologyMap_zeroSectionHom_comp_thomPairProj F E R k M n))
    (ModuleCat.hom_ext_iff.mp
      (singularCohomologyMap_thomPairProj_comp_zeroSectionHom F E R k M n))

/-- Definitional expansion of `TauCeti.thomPairProjCohomologyEquiv`. -/
theorem thomPairProjCohomologyEquiv_def (n : ℕ) :
    thomPairProjCohomologyEquiv F E R k M n =
      LinearEquiv.ofLinearMap
        (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (thomPairProj F E) n).hom
        (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (zeroSectionHom F E) n).hom
        (ModuleCat.hom_ext_iff.mp
          (singularCohomologyMap_zeroSectionHom_comp_thomPairProj F E R k M n))
        (ModuleCat.hom_ext_iff.mp
          (singularCohomologyMap_thomPairProj_comp_zeroSectionHom F E R k M n)) :=
  rfl

/-- Evaluating `TauCeti.thomPairProjCohomologyEquiv` applies singular cohomology pullback along
`TauCeti.thomPairProj F E`. -/
@[simp, grind =]
theorem thomPairProjCohomologyEquiv_apply (n : ℕ)
    (a : (TopCat.of B).singularCohomology R k M n) :
    thomPairProjCohomologyEquiv F E R k M n a =
      TopCat.singularCohomologyMap (thomPairProj F E) n a :=
  rfl

/-- Evaluating the inverse of `TauCeti.thomPairProjCohomologyEquiv` applies singular cohomology
pullback along `TauCeti.zeroSectionHom F E`. -/
@[simp, grind =]
theorem thomPairProjCohomologyEquiv_symm_apply (n : ℕ)
    (x : (thomPair F E).fst.singularCohomology R k M n) :
    (thomPairProjCohomologyEquiv F E R k M n).symm x =
      TopCat.singularCohomologyMap (zeroSectionHom F E) n x :=
  rfl

end ArbitraryCoefficients

end ZeroSectionCohomology

/-! ### Thom–Euler cup-product identity, primary obstruction, and stabilization vanishing -/

section ThomEulerCupAndObstruction

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **The Thom–Euler cup-product identity.** For any commutative ring `K`, `K`-module `M`, degrees
`p + r = m`, relative class `u ∈ Hʳ(E, E^\times; K)`, and base class `a ∈ Hᵖ(B; M)`, applying the
Euler operator `ζ^* ∘ j^*` to the Thom image `Φ_u(a) = π^*(a) ⌣ u` equals `a ⌣ e(u)` on `B`. -/
theorem eulerClass_thomMap_eq_singularCup {K : Type w} [CommRing K] (M : ModuleCat.{w} K)
    {r p m : ℕ} (h : p + r = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    eulerClass (ModuleCat.of K K) K M F E m (thomMap F E M r p m h u a) =
      (TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom p r m h a
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E r u) := by
  rw [eulerClass_def, ConcreteCategory.comp_apply, thomMap_apply,
    TopPair.singularCohomologyπ_singularCup, ← TopCat.singularCup_naturality]
  have ha : TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} K)) (k := K) (M := M)
      (zeroSectionHom F E) p (TopCat.singularCohomologyMap (thomPairProj F E) p a) = a :=
    (thomPairProjCohomologyEquiv F E (𝟙_ (ModuleCat.{w} K)) K M p).symm_apply_apply a
  have hu : TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} K)) (k := K)
      (M := 𝟙_ (ModuleCat.{w} K)) (zeroSectionHom F E) r
      ((thomPair F E).singularCohomologyπ (𝟙_ (ModuleCat.{w} K)) K
        (𝟙_ (ModuleCat.{w} K)) r u) =
      eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E r u := by
    rw [eulerClass_def, ConcreteCategory.comp_apply]
    rfl
  exact congrArg₂
    (fun x y ↦
      (TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom p r m h x y)
    ha hu

section Obstruction

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

variable {F E} in
/-- **Primary Euler obstruction.** If a real vector bundle `E → B` admits a nowhere-vanishing
continuous section, its Euler class operator `Hⁿ(E, E^\times; R, M) ⟶ Hⁿ(B; R, M)` vanishes
identically in every degree `n`. -/
theorem eulerClass_eq_zero_of_hasNowhereVanishingSection
    (h : Bundle.HasNowhereVanishingSection F E) (n : ℕ) :
    eulerClass R k M F E n = 0 := by
  obtain ⟨s, hs, hs₀⟩ := h
  exact eulerClass_eq_zero_of_forall_ne_zero F E hs hs₀ n

variable {R k M F E} in
/-- Evaluating `TauCeti.eulerClass` at any relative class `u` yields `0` whenever `E → B` admits a
nowhere-vanishing continuous section. -/
theorem eulerClass_apply_eq_zero_of_hasNowhereVanishingSection
    (h : Bundle.HasNowhereVanishingSection F E) {n : ℕ}
    (u : (thomPair F E).singularCohomology R k M n) :
    eulerClass R k M F E n u = 0 := by
  rw [eulerClass_eq_zero_of_hasNowhereVanishingSection R k M h n]
  rfl

variable {R k M F E} in
/-- Contrapositive primary obstruction: if `eulerClass R k M F E n u ≠ 0` for some relative class
`u`, then `E → B` admits no nowhere-vanishing continuous section. -/
theorem not_hasNowhereVanishingSection_of_eulerClass_ne_zero {n : ℕ}
    {u : (thomPair F E).singularCohomology R k M n}
    (hu : eulerClass R k M F E n u ≠ 0) :
    ¬ Bundle.HasNowhereVanishingSection F E :=
  fun h ↦ hu (eulerClass_apply_eq_zero_of_hasNowhereVanishingSection h u)

variable {R k M F E} in
/-- If `eulerClass R k M F E n u ≠ 0` for some relative class `u`, then every continuous section
of `E → B` vanishes at some point of `B`. -/
theorem exists_section_eq_zero_of_eulerClass_ne_zero {n : ℕ}
    {u : (thomPair F E).singularCohomology R k M n}
    (hu : eulerClass R k M F E n u ≠ 0) {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) :
    ∃ b : B, s b = 0 := by
  by_contra! hne
  exact not_hasNowhereVanishingSection_of_eulerClass_ne_zero hu ⟨s, hs, hne⟩

/-- **Stabilization vanishing of the Euler class.** Taking the direct sum
`E ×ᵇ Bundle.Trivial B V` of any real vector bundle `E → B` with a trivial bundle of nontrivial
normed real fiber `V` forces the Euler class operator to vanish identically in every degree. -/
theorem eulerClass_prod_trivial_eq_zero
    (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] (n : ℕ) :
    eulerClass R k M (F × V) (E ×ᵇ Bundle.Trivial B V) n = 0 :=
  eulerClass_eq_zero_of_hasNowhereVanishingSection R k M
    (Bundle.hasNowhereVanishingSection_prod_trivial F E V) n

end Obstruction

/-- Specialization of `TauCeti.eulerClass_prod_trivial_eq_zero` to stabilization by the trivial
real line bundle `Bundle.Trivial B₀ (EuclideanSpace ℝ (Fin 1))` (over `B₀ : Type`). -/
theorem eulerClass_prod_trivial_euclideanSpace_fin_one_eq_zero
    {B₀ : Type} [TopologicalSpace B₀] (F₀ : Type*) [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (E₀ : B₀ → Type) [TopologicalSpace (TotalSpace F₀ E₀)] [∀ b, AddCommMonoid (E₀ b)]
    [∀ b, Module ℝ (E₀ b)] [∀ b, TopologicalSpace (E₀ b)] [FiberBundle F₀ E₀]
    [VectorBundle ℝ F₀ E₀]
    {C₀ : Type u} [Category.{v} C₀] [HasCoproducts.{0} C₀] [Abelian C₀]
    (R₀ : C₀) (k₀ : Type*) [Ring k₀] [Linear k₀ C₀] (M₀ : C₀) (n : ℕ) :
    eulerClass R₀ k₀ M₀ (F₀ × EuclideanSpace ℝ (Fin 1))
      (E₀ ×ᵇ Bundle.Trivial B₀ (EuclideanSpace ℝ (Fin 1))) n = 0 :=
  eulerClass_prod_trivial_eq_zero F₀ E₀ R₀ k₀ M₀ (EuclideanSpace ℝ (Fin 1)) n

end ThomEulerCupAndObstruction

namespace VectorBundleOrientation

/-- **Oriented primary Euler obstruction.** If an oriented real vector bundle `E → B` of rank
`n + 1` admits a nowhere-vanishing continuous section, its integral Euler class `o.eulerClass hF`
vanishes. -/
theorem eulerClass_eq_zero_of_hasNowhereVanishingSection
    {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {n : ℕ} (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : Module.finrank ℝ F = n + 1)
    (h : Bundle.HasNowhereVanishingSection F E) :
    o.eulerClass hF = 0 := by
  obtain ⟨s, hs, hs₀⟩ := h
  exact o.eulerClass_eq_zero_of_forall_ne_zero hF hs hs₀

end VectorBundleOrientation

end TauCeti

end

end
